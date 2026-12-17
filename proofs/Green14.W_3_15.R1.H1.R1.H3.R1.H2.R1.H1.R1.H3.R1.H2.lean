import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
import Mathlib
/-! The bit-parallel progression checker and finite-domain bridge are adapted from the landed W(3,15) proofs by Michael Siebert and contributors. Each disjunct is certified by an independent complete branching tree. -/
namespace OMA.W315FirstRed

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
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
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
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
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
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
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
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
      let p := Nat.land (Nat.shiftRight code 1) 255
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
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
def reject0 (N g r0 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land s0.1 s0.2) M0
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active0) active0
lemma reject0_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : reject0 N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject0 at hchk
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
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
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

lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | h217 | hxm
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma packet (g rounds height code : Nat) {s : Nat × Nat}
    (ok : reject0 218 g rounds height code s = true := by decide +kernel) : ClosedState 218 s :=
  reject0_sound (by decide) ok

private def rr0 : Nat := 0x2000000000000000000200000800100000000000000000000000000
private def bb0 : Nat := 0x20000007ff400000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem closed0 : ClosedState 218 (rr0,bb0) :=
(br 124
(br 91
(br 81
(br 137
(packet 8 7 12 0x13321e5f442a36af2904bb34855dc54216be2e6228fa6697bf445499c3d6b1d1330c587cc5fa2f4f392843e72c5145afcce3a2f52f25f391f6afc762a10f9991f16a62c3e62fd25f1518a5165e516671dbc9142948d0ab4e652bd928bd093668931f7715eaec489f7398a90f26651497d25f6cd094dd499a5357a1bc63a7122a4cd9a0bdafe348f867c6d4c3c55fc6b3576293159c8fd4e5291f71f79825f5b4cd9b5f1575a8bd8abc63b4d23e9491547e7247e1ef5)
(br 77
(br 122
(packet 7 7 10 0x47c19a892ed2f2d18e40480afc1cc89968aac2e62226730f66a340858f98d8e588bd4c442cb576a11393e8a708931aec761842fa248a554798fb494c4968fb1512d3585d3ec044b44291339afa9a4e52d7987d5ec7c92b5)
(packet 8 7 12 0x3dd0afd1eebd0b18797a1628098d6aaf08d4497a142891633721e92c7dfa1165d0c67d2f478a441f6855eaee2b090735d8f72f40933387a256a29c8baecbd929330bd17b4d8faec4ab3c25ef74292a0a7a6aed6b791425aac425d76879e6296bb26ef343e3e897ecc499867cb44c65a57a252a234f1528cf1e33914a94a025d62a735e85daf50113797c556b1d0a5378589f56a2ec8916a4488d948b523603454282c53331ad55e56d3f0ce5f880a14b20b5236670f4a662a706f4890125d0a2d40ab29989cd1abb5e84b95e890359cd1a2d4ee2d425281318d69742aee5a2c44a84aaf56b3129a16a12e9142de57612e8544cb45d833912b51622ed7a97b1c563ecd))
(br 87
(packet 8 7 13 0xb52842acfa528690ee7bd141f733288bd0a474f111d404eeab4ab1410b0f62885508850633e84294566d5cee815aac44a4f721e9cd7e3e0f6330f13d9564f0f5475422d4a1259010f71d5597eb615f0cf378aa8456dea404735ac7c763343362b330ce66c7df68918a314952d8c518acd9b85f1019faa6470672391744822a62c5c765f1016691cfb375a8730fa5f11d7ed6d564cc424cdc1cddf69309f8f847d6b3354cb618af1112b50b61254ab156a9fa593912d4fd2c2f4a13dccdf612b294549fc05566b)
(br 57
(br 102
(packet 8 8 14 0x272717aa34535ea6110f4683d4c542ad4eebb10f514a291d1a08e1654ab542896a3e3b133a490b9b84565a2d5eabb16b0ba18f310fa1d7e3e473481450a0d2bba686918c5d94682b53ba2411285315e204e2f96c4f97a202858b8404760b65fad9f5e7375a8a191c80a2e3b4b9092ae40444b16b6f35fa4c57e668e8650f594a457e4042ee9a11cd2895aa9c5d9e64cc99ad51f23ef3af810ab562d7cb63d47998a2d6027d096d15262d4d2894b814dc1d26032d046bd6a616e3a4fc628b6235eb5779ca57e6b)
(packet 8 8 10 0xc5b1bc442d132d1ee21f2d3c57a244857eae422afd4884557a911e2a5ba8c516a528bb878c526f2d7eccd01acc7424d1a06b99a358a4a57a1e23157b590bdbaca63a0aba5cc431477370d7337e88ea4a2448ba4e6ebf10a3684fad4fa2ec679f49c90a6b5ed2e2b0913e52e1627e2a57c2389c98d2d8fa244751222672a787850c548d11a8916b2d048af51d9c846d648fd7f170f5d862d2c3ecdc5dcb582f5))
(br 47
(br 177
(packet 8 7 11 0x10a8d4b43dcfa27cf70d689215fab904acb533455223c54b1d202555192b7334c445477374991711d127179bc0515107359f733a48890a5d6d130b0fb24d13150a48b755a694128349293554dde701968893c458c64799122734d80cb457cbaa488096e9a292a69a513158fb34a684cb166223e2ee2ab5a589347c49a3e3b2222865e14598b3451662938bd6e6e11f97c0433449c562f5b0c716b57809158b9ae5af5)
(packet 8 7 12 0x47d2d2023dc22458d563f317eae45087ecde22514b50d6a596c744a6329885363b010df5b16a4b901379ac4de02fb9692d11226e1969b553cdfb318fb348a830460a84b579d6c24eb649466ce63f739b81435342aec1275580e1e5af51e296847d3e2fde6fd5c867a2a9122a9b9e2a58e91f17642d3944cb499a3e2168996cc408549cde024065a22b5f22a80cbcc6554bb2336b94d1497897d56524b6671d08ec066e1378ec06ae8f8ab8aba4e3b0196bcd9b8b))
(br 177
(packet 8 7 14 0x4cd1d0b14fc5433c8aa863a4545dc757a9125e47cbd928852f52d98878d6d33101969acbd8ea944fa5a3c63a224857e85390135a157ab919a2d48bb358a8f8a0a8b011ea4669b1f97867cb48bcdc09e933d5163dcde2f033c7c8c9be5e5f88ecce1ea7ad8f712633cdf1721e9296f96c2c5c91717a8fd7d9aa71ee5591d03ead6b2f512d2671732b360205ac74cdc3c5c3363f5f1ea3d62e6799d1231f1731f7723e678b917ecd53837a44cd5d9ef5f8a91e8617f151125a847ee6474988a9948fa252e6303d59a895d89bcbc224fa978f99c7610146afc4567220285639ee6f0f2272bd202cd22a256032d4288eb14f719a79943bbc04fa9705c9e76f5f87b9ea66dbd2f4ba4c889258592f1ea66ce62a2e44557acda091522abd7895b085b3513312eeafd0e5b8f133669e24bc2ec44b362b5f96c7cd64b)
(packet 8 8 13 0x3c58a8d29c1a4c21ee3dd1a613e8c5459012e4f11ef53498f116a78a148ca868b5396c5a8a726e3d4cd8fa2429c3d65abb22b1daf85acb51f4a4cfb88bb2248f8bd2e6ea7ba4ea743238892d431c2f5222d4fb3723a4c24cca50c66d0512971d98c5c891678469153d57a915d84059ab53c423b4378a354e6f142a5896a3b5f07aa14495ad0cde14b113d413efd5c880c7d9b1928a4c6961eeaad36a608ec56bf79a1cb52e63c84c7c4491d5ccb48a9011131596bd5566b)))))))
(br 121
(br 102
(packet 8 7 12 0xe68d2de8584acb4b10d64ab151ab511d29f2d80bec25df629efb3d419e9f2da287dce4a082d98541afcb56a25c9b92e8f1419689526e9699d7afb21e4de5b0b0accb56a04f3706f0f398afcb41256b4d025d34c617a5d2b1f4487947c5abd5629b04daaf01468a594b46ce48591d08546d06032d5a89b2528fa3c1e53e4b4794d9844d89f23c5ea6cde27c7a933a2a6ce68d1338ea5a03b39a7c4b6529b469de1e4c40b54da9f335ec742935953e6604aa8a574dd3e032d7daec4066e4051a2161ad4f13946d06032d12d859454b43cc760253423e031d309392ab7110b96a134d504406aa6288fcfc751b375a829b2d316af012529b046d5cd694a5d7e05756b1d137459b82ba369f0147cb784fa7ccdf693)
(packet 7 7 12 0x9ca5af512d99c740cf37ac8c539826e6e67d666647e26fd0b1a6a720e6a58f5accde4a25ca4ac6670913316a2d445a56f2cf212c57e93912d5fc0445b15eac10889ea3905a9097a92e6e3f572935889318a8e9eb2989b1c92829f335ebeca7cb63a4245f7a8fd16a4cd2e574d9292522fbd69624a235ea43d337e9332736d5aa6d6221efd21e7ace4929fb1f18a7aca626bb))
(br 73
(br 102
(packet 8 6 13 0x20294d148e88548bc44b6022830123e9fbfd7615f2d85ad417a4f8fa9b25b435a8406322f3854e6aa8f84c91e872db996c8a847286678b8aabc496af61dee24555a23f739c898aab6f2bca199e2e26c3b8ade7d36730c2af5ead61737085328a1cb4f14482fad417d1278b16a62251a0965710a46915266c69897c8484c6ae852f8852e69f1722e455323f51502f4b512bd22b175ad4d96972624543ca7c4beab01b087d0738bd55298483ba129f2629185827a634f09e734dafc8f8952828517942d360245c4b5170eebd5ac043153213612d6a891534dc057b338e817a4b69b4f5dccc214c18b77757833a6cc626e2f01a296b45c4dd044deb64ce9f910898cf53a78a6dbc8bce5ff4328a53e5a9bdde2afb)
(br 90
(packet 8 7 14 0x7b976fd0f5b4cb49b9ea3f66215ef79698496896bde561fb1f3dd923f47acb5768926e2bc859293126e2ee17097aac47e8f598a4ac512f7f9372ec9bcbe1226f2f2fdea1f73989c548088fa6caf1f6bba98fb12e475f753588af7b84566ecb1ee1a52ebb1338e89cc4e2afba698c4d9393c55e5d8973ec4b9fa3f707375884899c9712e42497249092eec64b1ea5f1f69b9785f0849ccfb06b849f6498aa5d7e29f2d2bdef1718e3c8789657e454a49378a92c0e65d48afe124c4cb7f83ba4423f398abee26cf12a17e910ee1dd2a9b7e84de671d17e91026cce952fe6f0924a96bdd128089b9f423884e0d2e730bb508fa26e674dcbcf712e25cd7138aaf4789015797631cc52724e49735c7c578f22bcbe35c5626ab)
(packet 7 7 12 0xbd1fa850910855c9ad7a0e31356c54c51f67e91d3f5e23ecfd58894892b263e3c58aab16ba7bee26324977babc4a9e21258faf414239c957af748810afd899ea6925a5e8f75698aaf0cf1423daf6260a1a2bf430f5389c55ee914b836abc3b86d06d62bc44abf4bf135584a89114f1ff6f4acce131d033aa71f0af2f6934f89c55f6bb1ee3de4a226c9428b111521563371372d7a855cdd8ac7)))
(br 137
(br 93
(packet 8 8 13 0x57d0f0ee47442a235f458a7cbc17d2a3d4ce334d75f29a336be794b92c3b82b62a511dd16234bbce4b535aac53ca7d34a7b37411454a8474b99dfe97887bd42b6d225cb4a5493151564bbf46491a508953f52e6721e2670f668215424748d0ebe7b21e2969b0cd9494f4bcbc9629e4a455d2a4b9a4ceff1579491fb992f2f3d88ace44556a45632cf10fad9314963e2831f1e3438aaf48a84557a912af4d78a1f29a990c638af4f87111f449ad2e08d30c7d363d47ecc4a786068315516bf33252a9c3c7a9413ee2b3914d3362a2beaf1ea4cca9a262a97358953d4afa73153de6ca212aa122c23a5c22e9a64bd44654542846a5deacd133af8c512a890ae854b8629ac970fd28a84f6af3389723a92d7c3f59e2257a9b1398fbd6b233)
(packet 8 7 12 0x5a8cd62c742675f57c5419c58c3c14ac13dafc87a5e3d653795090f17e87e3e621159c8fd64a5c7ec3e3e57c1fb4d648fd87c7c668b54b8fd081358c92b9f55eb1087a7373a793943e3e4ccad43ebef70c922aad63b3c6610fb58afaf887dac97d3e93331f6508a14744bb36927aca49c96b11d50de69e57d5f151fa12bbcdae9e3c50fafbdc98925998929fac93c6e23f61e21e536963d65f6b21e8ad6e731f31a6c8e87b0f553a2d8a15ac72bc78c74f59488919243dfa610f524ac944abc52e727ea5e3e3c45a94e1e29cc74679f4c69116a63ab62aab))
(br 57
(br 102
(packet 8 7 11 0x13313799bc4449eb0f10a47d1229c44a3498a5b5b8b8a729a895ead4455360e28d5284b56a5f8b50fa46af52f013585ea9447e1e992ae43ebf331e226d6a6316f9989bc3c87abeb626ea516aaf16a50dea97af92c50e6e4c4529372d87c2c859011be5a47e9611f4dad5e24057e12d8a9c52f5344b2c0a29b0514dca50a314aa9338e89108953af68a712ab0b1ea062d0e16774f8389ea4663f534da361e315e223c4e4c6217313789142cf587a9c538ee2351743dea2150f12d879de169f11257c3e2170f99887d6c87a3456d966f0351dd1a1650a511314485d22415e56852c98c4691503e4348898d1512bda9a6d6abb)
(packet 6 7 11 0x2f45dad4495767e83f6b6424af55c7c96c2d6a890b5849097e976c517615eb57f8f113e488a1d3516b584c544ad1d4043ea12cf5a867a4446c0556bf2620978a8a12968aaf658648c550abd76f7))
(br 49
(br 169
(br 93
(packet 8 7 12 0x4543da54454f21dd2a4b26625c879dc2e257633ee5f1d0559dd2a0f6952fbd487878a250f53894a144492c47c44d8c966b044cb6c63ec22515b1c7cd24048cbf4536032d4297d2ecd0a705f19e96a13d915101a687635cbc8086b5e82169a1dad63ecd4bbfc4b68a358ad4887eac49121e43d8a56d424a55b55a54ee0dc315153c91c18a85668ec254c53c8b7c6466cb50a6b4babc2251f4b82f6671d7d844a5c7d8fb84ab43c87dcad12b5588bd3d44262e2bebf150a0a572f1fa588912e851628e91f8aab4448895086b2252ebd1018e91d15ec625b1f23f15a6ad65e454f111247e1e13980a542489522682857d9e4454815797a3ec164fb80ce45ea250a9702f06a1f5e84e4b2454888f92424b2cf232c2f09cdd492f5448bd2822f54114198dbc931f0bc9168a4b5eb0142ad59a9b)
(packet 7 7 10 0x304b518e4056b1d11fa5c545e843e5b6f80853e5b011629716e6612a894563ecd16a3dd8e23e9522ab11012971f5ab348a91f23ecd5ab1d3623eb53245ce8af757b2c4c61215f098a822a4c63e9b5aa5c87abd2aab))
(packet 8 8 12 0x196b52ed6222a25e52bb6692d19acb7bd7c5588ea444bb3577170b18e8972aebb8b888c54212b54aaac4752abbaf8b92522571588866aee5b5f0cd65865b357717a78dc678bbb35962d43c5010f58ad2d6a955590922f4b11f1dc56e3b594a9ee910ee45545272b5af8fbbbb35764b0638b517a9167ce62a0b53ed12cb66bfc66880cbe5a454ff080d270f2f19a3363f5f4d9090ee45c8bcc65a8fa6c87897286be0a13bc3c9740abc5356a22b5f8f95eb125a8f86b16a4b69e8fa6d2e25b1d7dcbc2bd2a2d68625b5f0adabc8fa6cf27187847ebe9b17a8f8a4e1e5e977db357733))
(packet 6 6 9 0xf74b419b5996cdc7b8b1cc59b0f1ee2b29707bc3eb69b6686699e4769e979790119f6319a4bec633e6e9bc18ad11526e5be5b314dad42df314db3616cb)))))))
(br 103
(br 126
(br 77
(packet 8 6 11 0x42d245be933523b2d1e28c8c916228d7f1d9b9192932f0c9a4cd52d11a648c917e579a8c71624557ea38ecdef27d1157891d968f12ac78e2e4a454ff8c8b13cc588f151c766e8f25e2968525e75a4828e23090b151c766e28c23af1accdc4a825b2d46254ea58a5e662234f266ff093147119bc762b550a3788ab63851d8c978f1c1c74f39b8969969702557af1accde6627c968a5e0e32bb7bcc478a9651878a8d4e2ac97a26c9639314b489b2496bcc1535dcc546cb03795aa3aa977799cd2f1f)
(br 92
(packet 8 7 12 0x8fa5cbf12613a9364b1c47444e764ec644bcdd26b5126035a5d2a9f6088abdc569020fb1d5f89ba4c2872d9db25ee975ab2c2b582122569cc4bc7c0eead4b89722aad39d2c56c4d6aab0c924f133788f3c447b241bd3ab5a5832d2ab12861dd269d5f8478bf8ba4cac82569b27888dc4a8aaa87579a963989dd5610aafb2497c6422217692635a8b10de88a76333109d989492ae276a7314994d10a4eca6de5495ab26872d7b8204cb4791958a26979994346444d2f332232f0bfa48abd0de3358a837d8c49bfc1cd56771629688f11e67a5c9ca5b1c798895882d5433598ca6bcd2a13b4c56b4b89a5e3ebb)
(br 72
(packet 8 7 13 0x3ed145fcd425a1ae93792271f49ad449982568126bf8ea5d6acb23e6591f16a6b06acb39824f1f4b86901b9846a4bb2ce6b54a865b04935f847d5ab589aac23435b253e24c4792689bdcde0e244d926b22a96ab41de265e52a11ec935ad52e1fe47eb269127135586b0f679cb4cb089cd6862d44ca7662935faec2f22f3739bd664e2f4a989dacc9e3225c4ea2a13a9593af5e244c6925a49aec8eb2d5632cbd1968926e4d64e2557a09f3549a74464a984ed66e32d93bdc4d48a659555ec557ea3)
(packet 8 7 12 0x5da4c55a634b0ad5a91f04bd356b315dc4c658ad55883cd5312c71f15a8f8891118ea3f2706e3ceb74b5acdd46137628a35aa242f5468d1e64758a9d5f8a19354a992ab2769aa62bb0c15589d5dafdfe7317e17e9313749d256a1264bad59624c5697e731631f559353cc93c7c79afc2b41838ec9c6f11ad8972b63f3751856ad4324c15f8c909d3b99273a5aadfe24c5a8f31e7118ca8c27e3223ec764aae267d))))
(br 90
(br 92
(packet 8 8 10 0x2b4104eb452262febe0f756a04a7a4e2b62693a9d24526da3053a09340a555b3511e44493182ab0da24e9ecb95840a5c9d5d823d7626f4949bdc1a49340a555b4d0ad1e2bb3b8799245fc26221f65fc242ec2fbee5e8f0bb84ab526176092934bcbc0fb1549afd971d08f5d92624cd65a408199a5d96c14a823596c15f899a5c10a5344686bb0772926f47883cec184734da189dd0c09a468c43e9869a9765a4def2d)
(br 72
(packet 7 7 11 0xb4ab242d7e24dee2ac4283bab53abb89c9423cad3986598c1fe6e93978cb12f5ea4d7e15a26b49a5aee4e57c9ca6a2ec9abc4e695196bf7f8ad15aab15a9389c544a95926a85042d266a730f756a4d764bde72d0c77d913139499765fc24ba274285e6292f35dcbd1e0d2ab0473fa269356823cc62ea97175272f08a9749749afd971d)
(packet 8 7 15 0x2ec49afc12ec15584cd5b155dc4c15a8f8a80dabba2c552a32d7e13e47c5406728a4d124d40d2656288d24c4688e11d264757a9d4789308fadc751337ac88509391c678fc94272bd4786923e8156c5696a3088cd462cde3a1265912679126818aafe12730a1926cb5f8cb15a4aaac32c4aaae2a73a58fb23e8a91560aac4b9e645632a38984fbcc898b13baac52eae42a8caaa9227cc9ada4c5b56293849b2de227ce649c8bbc54615751cdc58d56671d085a5a6623c5fa5d961ccb144d5612f3704b9bcac1fc979bcbd13498bca731f14b39873339338b94b93d249ca9a223830394bd7caaa9363259275685165e25c47c194d3f3751c56127d)))
(br 98
(packet 6 7 9 0x11331c2fd8217e9d17a12646cd53ea31e227c79a357ec1849cc28c45889c7d56fb638a3113a68bf88851cdc7f9de6aab6089f0c15f9fe10a9f51cd5e27d)
(br 94
(packet 8 6 11 0x50a6c4662a24b5950e5a45626a3146147594aa52192b917224536954e92928c13b5951865d0dfe958e88e91d3a9229b097839afe3a9365a5ca48690a69f6929f84855523378ea8e2af10910e69b08f488939bd4613e614da864a3fc789fe3ee269b232244f184a26a38ab0422a978988f1470939878a8c51d2c4568afb28af71f61469578931968969fc31a5a858aa5d363ec324ff4abc419327428892741ed3ac94acb41457ba741bd3b2d5083da8593251fe3dc8e7d8a33dcfb378934b4499471712689bdd4224c37a8c4d9424b45f634bc5522bb)
(packet 8 7 14 0x9b0a389afc49ae44997109fa4943092871d518bf0853aa6c935cbc47d8a344d562ac51cb428562fb8eb1c4d9135585faacea2fcb94f8ab2329696c4e66a28cf62fcea1ecbaa148b04a1848a552f44e3e2e45885318d368b84dc4d8efb428a1c745fae49391f191463dd22f122efb49849a3c514c63aa141bd02a30479d47b1ba4542bb01f563091f6968fb4b496ce6b7356384b522a10c98f8ff5090a2852d48b1c44d365dc2426d1e137130654ea8d424050944d56c1928ff32c5c9227ba4c24dee1269a922bb93897aee3b2d097aee3a126ff27e31e6a31e9a31c48aec2bf357b98e9ba4c4e3232c8489193a8e6ea124e425468981c6e6a4a9b2723a5ccb5762841a522a344d8eab0fe244e647e2614f31ac48fc4c7f91348ddca192d11139bfe97175d8b914f4da3f1363bee2aad)))))
(br 93
(br 85
(br 137
(packet 8 8 12 0x29c63cc45acd429e563066a0a2c1cc74ecd4a9ce4bef5060cd60eaf2720eea192856bfc7f927255e8f11fe60abd8a4244c8a2a74a2d37aca457817ac1ababc1bea60dead5398e919284ba763fe734b15d9ac3dea2973b0c79dc947883feaf4b4f96b310a61ad4e5bc2e6bf4318f5387cd5fb1f07928cbf488af18f8f408af47e6a17341122c70be08f7725862d5d871737729a5d262869123f352862be6a97af8bbd2c9f977a5e6c7da9eaba4c47d72a709d4c95a274ad7db1dff15)
(br 95
(packet 7 7 11 0x8ba8c5184c91d26912bc49873508af12251a8493d0d3afd23a405159692909924d232d15553e5309468459265f011e4f2d3784995d1a29f4b3aa442458211d46734ebd49d88e9fa9541ebe08d60847499cdfe1826d26438a344982390938a34e69d7a92724f5304783a4d5ec5)
(br 88
(packet 6 5 8 0x8aad45161e9d1ea2b62a2329a926465554d4ef1f7eae4225fa23efd1ec2ba3d7a28539142d324d3aaf)
(br 81
(packet 8 6 10 0x8baf4838b52f62e1f6ad22485a2e8d239fc49d1f7e845127295689329642d1dc1a053a254ad8a2935e9dc26aad8a9fa22b172c6975e8569bc2b52e93126bd5663a24c508958fbf424d2e47ab43789f1bc8e0e26f47af64e9103ba4e978f9290d31510219494a54ee73568809dc3588f499013ba0447d2e25d264b5413ba256ab909ad0c31ab6893b8acce48fcd6ee2d44689d8aa4c4a96a4ed665a57cc725b1713980ddcbb8bbc2e5b350abcc450e2f275ac44284915e8914e9be96f5)
(packet 8 7 12 0xc5569dc839154b892c7c50e2f1593a4412f1569bfc5081ce4f1f5e91511ebd2758aaf112135699fe0e24413a5f449ed8e45434ebf3905f4e98a894b8f308d69c1c5e91a2348aaf512974788d11a9d304698892d4a68f3bbd4388fd23d5e4945acb426b4387bd61610f7ace493a3a275eb458092521ef515387cb44c4af4ed2e5393b2a72d93bf63e31496a643f5321cc454d6478b90b25b5b83a7c0bed34f896b4c424a1c54ea53239270af80b4e0e3d47ac9cada4ef38ba3c8f91f568ad5c95e1ea93a3c7a98c3d9152392d3d56329d7e863d4fd2763d5fe7b1fe0f548af6728f6987ac05e69711f7e88fa052956855ebe39bf5722728f5791f16a8f20eafcd48b96b117a9de9695)))))
(br 79
(br 133
(packet 7 6 12 0xb520e41d6a24c7985f49cd6aecd20e0ee793dc78b352208d29d8d460cdabbcc8ba8c8f4b12d7a82e74d8ad5c52e86479e658d4717010d2651cb572f75a89328c28c8fd5e6af11361dd4655ca30e6a742ad59a6f1ea25af350d9a0df175a83ba5e45c83a2e4ba1d8d46bf0b7a9f17989599c943277171437a9439dd5e5a50c4ee86f728650dea0af439dd5e6b0f)
(br 139
(packet 8 7 12 0x425275fbd4af087a149321ef59890f8eb344c52e2fc2d65ab9518fd18a26e6325b18fd2e498b3686f711aa690f7a862afc608af62b4c11e914e9eab5928cb0b5ceeaacd8ec043f5421426f2feae10942a047a95ba4d8d464e49cb34f50b9a59f649c9711a189595f5f1fe61f462131195d2c2d65a197397f8fb4aed74f698aa9772d36ba7b4c28afbad85fc9d5babe0c4aeaa4ad2e2b6a35fd8cc38cd14d4b8535fc9e824744eae5f74349c5415f5b1985796f39d6404dd665b49b7d6e1e6986294cc9042cb4a622496a15264b1263052f2c410a779888106e77aab34a60e2c935cec4b59a0ee95508216aacd628c935abc14c6baa8a0d8c35d241d881298d75566bfd2f33)
(br 121
(packet 7 7 11 0x47c9792d8fddc3d52f6988fa6cbf17e4051f4dcbf0ea71018e843e3efd5c84057ed323f0f0bf80cb5ea2830f00a74d989dda733135878a09de5b1f01889524a4d4daa9551022052a24c42a04ef7996c059b570478e2bd4892d7a94123ad32aea7cb59a2771912eb9ac72d3ee3f27)
(br 157
(packet 8 7 10 0x5cc10b554bd5c588932d4c7c3d9b431ea091aaa4d9a298cd066d258a5393b4c53632a5c7c898660c6299dda619a931262f8cc3fd35199ac2ff01aa8afbf6625314d98a3b134b8cd12d66d8c3f6623365a2c3559ad5ca68c29aeaa5665b4f43e0f3312583862d25fa25d1f0fd8fdcc47dfa5fa6d263f52d10f4b5fab90939686326a5387b368621e57c29c3d9b3517a5ac942bf356481deea532933587bf626f7)
(br 151
(br 94
(packet 6 7 9 0x19d2a53056eae5369dac7d856d2b4d6998c95a6214e4bbfc78c4e3e0d3adc9c28e4e2346f34c6e9d47b3444e3e454c94b9ee157a4c044065b5b2831593a4423dee9b)
(packet 8 6 13 0x11d1558c9573de92fd28a4ce929d071358293577ec4ca62f277102b52754625a854d869d2c4b9a75925a4ce3f3523e1964563e4b51d8c1a7354b50a9d6685fbf42af133ba74ea34c2d666b923a5c98a710ee0973bae4428eecd2fa747b94b8f88fa5e676331d7c1e28d29c45527276282d543692c7331271f7e847a4c09318e3e654e84d65a9709acb52e5f9452afd13329897498c611a3aa4d1e1dc0cf1549a049d51ad57247cf723e429eeb54d9354c421526c50935a858d7751a664b0b5316ae934bc7c55d1f898896980ec86299a442905260dc69d1478ccd3a7526a989333dc429013b87fa15a757628a31ee0f293214deb50b18ffabccd0a5dc298bf6351a5e3e6366d34429138f834cfec1628b922234c9b50c54244b9abccc7fa271f7e82c8abccda696a14cb13a275e225a894bc7d9a99))
(packet 7 8 12 0x5048acd64f4b03f64f1550afc05adce334d2c6536332723e42a5d9a0f74f55d071fb2703da5e2a755fa4c2657e13146aab4d9aa023354b0fba7c552e19b411498ad2ca29458e89d2666a464abd2e9b5b93b4c52d2e2973583852e3f31abc4c3f47dc748f8765551f298f15cb352e50478d3e0e29a3f4f71326a06b3acd424de2b9668b4d354189a5eaf33))))))
(br 94
(br 127
(packet 8 8 12 0x788b12156a973ec539cc538852736f4b8693fc4c4d84287950ce52e162992843a9558ba6cfe55c1ae4f8522a4a4ce2748580b351ed31398a87da7411eb5a9a9d9a1631701234980a764e8f08f66962976991525252c5add63f8511f8aa9e266f23e8a8d324e839fc49e2a216522d49cc56a6974a92729c224a64d88a9a4299334d99c4c8766bc288cc5602979781e5825150a3ed129711a23632a76698c5a95e12fb9b352719a8bbc4de2bc4dcbc49d1ecd6988adcc16acd15d1f5b22a66c5df6112af14256a452e93)
(br 73
(packet 7 8 12 0x80bed461b562771620f2b593a3c7d8a316afb47832ac4214fb5aa252e4b1a63ed171f6a3848f72a63c68654c96d6df7171f628d3a77669cc568795086f3ec96a2aad2762b6c61ecaea14b89d03d95d4225319379a7253d424ad4ee91115b1aa64cc4ea5498858cc44e7f699530a2c7652777d847cbd3b7ba6c48907226c51a61ee854b95e7631462b4c488cda2bee2eaf)
(packet 8 7 14 0x1133dc64a5c6993b44cdecd0f721ea7258f513a21e9da984c6a77d53b343c59a13acd19b5347bdce608928a9d66a5c92844dae521fe2a9b6989c9f7012aab5c555b22a9490f7aab3430f5808b5424f58a89cc055bac8f549c234963ba6ed75351c5c3d51a2bd929787b9cc669eb0f2bc2c34e624244db4e4a012d1e7998c3cd37a89b22e8f669271094a99a4d9dc3d61ea70fd4b6ae7b0b508f4eb4e021a67755e66571332d46687547a5ebe23e97bb9252763eeef1f9390116fa49a62252f330a134e66758b92eb242c3161dc3ca9eb6a38792745e96f520225d4e8ba6e2212a3da8452c9612e4e8f1362271f7e90911eb57aa5c44e1224b093991325e974da9d921eaa312210afb518969ea8f5ab349291324b599391329d3643dea09787cc4b1ab32d66c7cdef3)))
(br 88
(br 102
(packet 8 8 13 0x479bc11f1737a6c0de897a86f3b87f9bc3d5126342a5c32c8f1de9623c4d9dc51b2c1e4c6933789b0ee935a849a8a639e52f1928631cde1bc7a87728e62051cc6b64e68a7714638a5eb2638b847b1c8f9029712e47426cba8dad84dd2559a29dde70f0854b8224f6ff5783ba348a92e710af4d8a2ce52e6baa844a143cd17aa9454e91724e527798b4c32e66126cb5a933126ff9a8af24c9589b32caf9cc5e2afb)
(packet 8 7 12 0x4dc2426e12fb4944c5ee4cc32e67178ead4848cb1974536849997178e8a110ab922e24c65c5d72fb56856a5d170fb8ba4c25df68c8fb1f71949ae434e2e45e660ff8ca64daaf4ec548f82b9d5424cde67b846d1511277258b91926a8aa7465865ccc9a24c34dfe559aa341b61e1ec3dc9b194b87fcc5a64c57e952aa0f6f3468f7169aaa363245c972ab316993512f5564a157234c698449d68a5551f9dbfc3dd5595a7643c8ea1e42d56671757bf418e8d8493a4cc63a3592444514ae9753b0987847a76ff20249e2243e3af31e623c49cad3121f338ba6d6af5))
(packet 8 8 12 0x97a44c50a11195ccbe661319793589d263efd089a9e1e14e47e6a9d6088ba6b4b22e4d51a53d3abf96bd43ee2e0de4d957253490af4f49c5d7e14996cd444a146291293638f51ea4ed639ad25550ad9aaaa4b5137aca41ea9a9461e5de5b1f4bb344263e1a453889a158e9b46847a4d3a0e695099a5e5ecb8e88f0f742a5c4a93309a0c64d42a4d2eb909363898a5f338ba6e5a41c49a965fa745097ea717e2d488c263aff12678945425420f731d14932128e8c67b4eabd8a11f1729a244f6af21211f1724d6a2848f12d80a5e9695050a365a0a5a9ef385a3612bf088d14a5ce5fe2133523f4d79c4dea45d270ae53cbc53cff0f67fa5e9229c55e5e930513dbfe27331fe798f32e93b1e631e772507b1e6a7afcd6271f05aae49792d37ced2609da2ae45c847d25272d8bbddfac9)))))
(br 101
(br 73
(br 102
(packet 8 7 13 0x7708547bdc6703e42d17399ee11f173387d0f5249ac404fa4dc5668b172585162e4939a252eb50a1a5e2e04ba449cc06ef1739a8c808ff379376992e11d9ba248ba6e2ab1510b2d80845d1f551f7018e9840d4de3ba456a22f15096984ba0e71738c045262a31cda1c4494b917399d429f17988739a91708f5709bceec6f73780e26ba0871aa9d4216473ba658e915f838823c5532122244ee479d88abee2e9756a944784dc5cce2b4569be3219c514b5aac05a622b177dac445c85a2e5f5188bc54ab8798aaf48b9170852bcdcfab16989aa6f0b22b17338215462b4ea5f07d8a85fd54a7c54bf170850ea4980ced2e9f)
(packet 8 7 12 0x7bcec5ecbc8a897c563a4744ceae4be6e4be3b155e91f01ce6f1d8ac5dfa101a2ae5eea3092c257a4ec8ec5dfa277552442fe0ef52d22af1d789394b50a06b4bcbc83a2e3d52ebf48af65217f2d12d5fbd60205fa94bda7cbc4da9f3725e4dc5099d6223a5ecbd2e4744bd4c1cc0bf2f36a952f4f5fc5e2ad301f57eb17a812ebf48cb45f84bdeb2d80c544065a4a6121b4a317eff29e3d6aa9bcbe2b1d52b1c5be7645cab85896c7c80dd41dd560eeabacc2c45501bbc5d4642c55e2b1713725626f618ec5e2a3d602bd5f83d5929c9178e98445d4a45c80cef06851fe8b93514633c5f0715588a345c519a75712d42c2593626d7b159b9fc454ea1378e9f562c725a808752f62a979781931796842a03250721851e80cb676a510196919063428309f498c5d2f2d64ae5eeb5))
(br 85
(packet 7 6 11 0x16ac716a213534bc544b56a11b4d4b425d8263d0deb0104bd0c3995f1f04b46a735a8af16a7ea5e3f5944a5445c2354b0139afc0a563c1ea68b856dd43d60f0116a4d48acde1241d377ac2cfe1395ac5c8e8af23aa58bc5417d6a63c7c43d6a4d5390e73718f2d7ac2d12a308aad4fd578f52bd8e11e7f1eac7a193931c2d5ea5f1fa3d58f6322a10b40c5c4d5391ea256aaf5187f4046396f8bc55a6b1)
(br 79
(packet 7 6 11 0x1ea7eabc4957a23b177eb4c05bd03558b9dda6cd0af28dfa26a87cdc9da5d9a15e66cdd631f056c6e2f4fed308fb357234d7a07d2b5324b3fa5e5e2fcaf15ea30fd0f2bd3eec2d315e51818e6f6f4cda6b18bc5414a9799896bd517518bf2764e5febd69917117879170d73b06b9d94d2f3312e2fe2ea313bab9152722df5999d562ed366c044bcfe668cd2983c4ce55e0f630cd78abd470b)
(packet 8 9 11 0x28c4d8b151d6c648c94b8cd19a97a19434c546f7097ad4f7136b15185a8c116acd808c12d5eea506750d6a1c51d1424556a7ba6d46b1478c914210afd64bdc7b9922849bad5460cd809dda6b15798c18ecd29ef70b5336df370f73f9cd360c99b8f73361ea55783dd1e73066c04d611acd4dc45deb0f58a8cdf0b11f1fc52b34bf3989b69844845d4aaf5f9cc5e99a13626e2f538a8b11629b80b4cae31c4754b150c79787d857d8d6aa566c04c6ff))))
(br 105
(br 138
(br 79
(packet 8 7 12 0x18a89a5c89a9c3f866d26663eca6cce9e44c3fa6b4bbb84768b5b93bfc0fa930767b07f7a92e9e1fc2f47693bb8535eb4f22226cff7753983126971260fea35a92c17eb64744b49d3c1eb552aab13f8b516a571fc4756a04e5b5ea4cce9b9ba4f2f023a9b9bcbc214b0cce6f5fa28474cdb5cac978b5abc51b159b37a693725a7fa58ff0a6ac6d36b19ab98cdb5cdcb98ff4b052c770653d7e920969b0cda6dcca59fc14aa1a4a9c6691db98fb18b2f42a4e9e1473752c15ea33ec245aafe2bc57dad3225b37266af51c74a596b99bfc205820b5409333c96efe25424c767d51b36ab17)
(br 85
(packet 7 6 10 0xbd0fe6394d12e8baf6ab4b44c25cfa8b89d589358991712e57cfa1fe2f4b14f133acac2be15e579be0d6209953d7e271d1ea2264e146bd0a357b156245c13b3926f1157d142bcd72717a56e4eff24e57d2e63bd69701)
(br 139
(packet 8 7 11 0x29333139bad4c4e9bc5081474935a055e2e41fe562d44ed1672af8898ca294f4c853e73738e8a7a74a2d34579494cc749baaacd808c51735794f29eaf358b519a794dd54ce9303fd2e5a4cc66a9c42abcc62934f25e854993752425b37aa8a3a4a663aa500cdaace6d74999975a980751c6ee9baa9fcde4ad0126f6b0b5d26664e495d144be9a4be8b1d9bd841099cdd692273735244bee7692128ea5f6195d4cb0969958a0bf48e9fd2f4c92f42d3c5be662736ba29492927107f4b8e69926e57a8e3a5a49ca5f73a7d5526bd)
(packet 7 7 11 0x4448889b9baf48998e26e6f1d0cd0f54daf66e5545349631c5e52f73a78750b93398e990bd9fccebd4dcde3a3d4588b129a99259693d69f770f5536ee0fd4cd5536a70962f45e8bd4799d363d69f3795a4c076bd1ee6629e7b3f847066a654a0b271588ed2644c4e5334f17a085a7aaabd9c9d458c06ee1265ec064e13a992025084c87d0ea6b4e9ed5e23a314769949ac58eff))))
(br 128
(br 102
(packet 8 7 11 0x12e0eb5508f2ba2eb54d86f1174da4e6b51bcc2152e1553aa3c42939139aaccd1e6357bfc7a9190ae28e4f8b47899d34a4ad45acb5f62444b4c2b526e42abc3595ea3aaa4c1ddf614e8d17aa7a5c17d465d56a93aa87fa5c2beb693628a33fc4b936f34ec3fcaa9ad2e53a144b8b55183da5dfeaf0abbcc216529cc5eaa146773e9290855396c9c9c42d4ee9ccdd8a93a2ac425d3728e9a9d826e93dad0a23d833b2765048d4994d57cafc5c3d66e63ebf5999927adce68a0bab50953ba8c9d8525e6932f66e8f0afa682c6e34dab849d5e764ec2e9572af5b0615aa6d26f39bd563a2d42569a2f5137d1552aa955e9792af415aa4c93885abcee5a9f)
(packet 8 7 11 0x3fc4f92b3b2762fd1b550d6579fe2454610ab517effaaaf42776f16a935f847ad4499929d57b142fe762973b3ee4e0afa5d14a9c9c2e3373f9375fced6b2d0abac8aaa565a27c610f3b981235949bce6e2e37596c9c588b12e91e09b79985475d5ac7457846ce42743fa36b2c55589cbfc14d35aae5b7906116a27ede739294d16a13a715ea3e73594a85545f83ce496a972707f9b939127372f825a6ebd4d95752e4ef35188eaf44766e968a689da2cdd1d62a7d7ef5))
(br 148
(packet 8 6 12 0x3d45f89724d72cd093468934b52212d52d3951a758e5348491d57a8c8e90f474a31362aac476121843cd2f3b09cb143ceae6b4b94953a1440855532771558e9edfeaf0519746d109a69948ba7279a16aa9366ac41c4f106d50b051a43c79a4d3a1267b18a24d22879cc5389149d152d15e4988524e8a3ce5a9d668336929302cafd262eb552e848cb4f14cde4798799cd261cc97969452bcabcee123ed55789c42fe5a5245fbc497aeb2d49a763a1e6bf2152d7aa942742763aa54b91d4b5562574b13651878cc4fe6f8b88b857c9563392721fc3b92e4ddac4d9bc4b98d3219d1f1d7f8bf13b52cb466bd47a9223fd1792a5e66ce42149b9795510b258bcac5f8a7a5f2d3343893152917aabc532132cd479074bca98911dee71751c7526bd)
(br 153
(br 88
(packet 8 7 11 0x8d1135a90941cc7429f4578bd848af1e6b509b5ec24c24242f50962a4c326baa542c949b92e2aea35a89b2b2aa9fc514e26281b52671316aa9784831ebf3b05add62e09b8ba4e6ebd9cc749b824eae9f14e25526b91552ab599ba769b1269b85ca4eaf5d3081fe9a8eeae9f01aeaa9353ae49a93b928ff89abd0a09fb0cd48c9315ed144ec7faf66250a544ad4f4de3ac525e9d8774fd552efd28a5162e51893538524f73510a4dcac3fd7a4ed271d13b989f615f8bcc68a4e6aaf34b88ebfca493912e49a6f1daac5d5e26c7b131aaa6a85042a9cb77f0ca3ea8c2156a2bf17a293515f988b5c5e6f453e95b2775f2b73762842a9cab85f5262e5b032a4e3a5262f37aa9dd3ecd)
(br 98
(packet 7 6 10 0x12f28c5192f25ea55382954f3b14aaf8b8bd15ec97f98c08e9ae9ea54b8973cd461fac9579ec2be2e23b175181c63a53a959a1ff490fb8ea734f97a4c29e9e2f478982a52bd2f4a88eabd464c433c951d898f529c518c63d85b538af2b65b0f3a48ecef570ab8ecbf3713b98a5626345a4c5d9a9f)
(packet 8 8 12 0xcd4c47e99aaf0855c9ea16a7acbd9223b2f52bcc16b5523afd23acd8b81faf3a4de48e8eb550d61493ad5536b597a4c26dfa0c2791dc8f6689b1372f123130752c9172625b4991ecd5aa7c1315ea5c25e26af35852c4d36335e611d57a9432492d7d5e2635f3ed2eff0f5a789729e76f3318b91ea1e6f56095ea50977e95ec90774d866a6d2e474c997af4f623d1715ea304d9dc5ca5d7a4655ecd053cd6b94b98f2f498a31fecd3ec9d9377a8a31135184aa44b644ebb5730ad41ed9a4a8ff1ea49b34ee4ddf63fd3747af43362e0a29ab34f67dabd3e9d)))
(packet 8 7 11 0x9a8f59c8932b849c3fc1e577715e3d95eb20f59c9dc1f672c715e8995c44d4a39a9ebeab14614aa70ce5f0cd3d6728ec9d2617c476af130518ed27274fcbc2c484b366a3d6624c50749d922275d2aecd0c77ecc46698f2f49e3aff0498933bd5d9a1262958f31222445eb37bb87ecc47ac240c749cbeba0ee24d8e7d9c83ba4d9b1da785f8f566a7c27e222ae6a770953b84d4ef0903b3d56acd4f80ee93848a5d1449c26229f5fcdc09abd5029f5fa9ce6f3)))))
(br 99
(br 85
(packet 8 7 14 0x49c316b626af5859398fbfc7f83fbd44e5ff43809313d49cbfe3e63062c040a759bbc2deaf309d3d8b57990b47c498ad3be0c52cee49bfc38bd4fa0fa7b264454c938a4d5eb11013f44a63a3f64e15548bfc556a71d8aa65261eb4b202948adbd6974f79afc17e161eaf31222965a79a4e4e24c2fc2d5e1027709d28671238ee406b256de6932121125f7ac2c09d9c8a517d12f5358579c44895e892024b9f52627bb88aa741229d13af59cd6c3d51522a914e87d52a4c849397ac2cde15f390aee0e3b2913a22457913838ec540fac54b887bd4be4e427522f557c7ebea321ea593f52e6a939412826b0f53ebce722842961f1d21e21f0915f394e83ece582c53d65252c3fd4c3f5121399a8994e6bb0f9d95c648f59cbfe3e4740faa124ee629257bee9f3915e4c9498e91f56bfe2b13)
(br 121
(br 73
(packet 7 7 11 0xfd64ae47ea320f5a6b24326023d4cd85ddc4e4cd80a172f9bac43e8915390b25cd689880a6e4b2164b9ad1311ecd5288c9f499a5c20419502202653c92d1e2844bcfe8f528530c20c64b3295b2da3cfb3758ad44dcba809fa1257ac2d6a227294dc94d3c9e16b2f1eb294b89491362a8c27677628a79ae5a11ca79dc4a6766faaa959abf)
(packet 8 7 11 0xcd11a9c92f42d3c52a1e3d50f998b112d7acbcaba9e173b029deb2f85829d6af58087db3466ae532252f54749393b85cb4808de6b0de7ac4c7d90b5ab354a29d2f14f29053abccc28450ad61657c7a86750ad70625c87880a5d6aa55392c0f5998e4fa6695c42a6632453ca47dcce9e0fd43d1a4cd923b9d9ed628b19a5384b66acd4e8cd6295b5545f8bf0f68d62d24378fb62dec216cd5fa254a3ec53ca4669574294243deb5b1572fcccaf9ec3d466ce61e1ea7d5092d62a3))
(packet 7 7 11 0x50d628995cbfa667b14f529158898c1f6494fd8fc4dfe85830456c542763a47d926389bfc16acd87c2d4a9b12e0d7015f887afc5fcbc5c99a7a8969eb29529be16a30995f91912e19a1be2abf4ca95462646682e88ecd4cd5466c042d602b12ba4b50a4b5ea17ef53ab261693)))
(br 81
(br 79
(packet 7 8 13 0x889f493c24275eac10ab84bc41762e4c8469333107d46cd5ea24f1749b342269b94d93d6c33493a267d4b9275ea4e5e12e6b0a4dcc5fe936350e4e5cd430bf91e4ea1a6f634ba4e2f1504dce6f525b276089bbcc2358b35849b166e8b9cc52d5b8bc9d9b010a6cdd9a17c4b4ee3724a19e5b07b1c2cb1896cc4043bfd26824b6b63f515a1c9e2ef7)
(packet 8 9 13 0x404809ef0b0f13f88ec5445522cd498672c6809be16991ee0869d2163dd01939acee202c17a8669ee8a9ac336524de2b550aab34aabc65225b4924f434dc998ac741bd9b0149c5c539437887f8a8a1c54f748829eaacd8094b50c29cba89cbcf62d4157ad9ce52554514e76125a58555a1a6e4b8ac5c4b49d858ad9cc66d565212723cbca4ac65146faac5e2a911611bc97bed9b0149af429e2639898c5c58ccf3725839bf4554733bb35264b5091174ddeac1044a6e6ecd8588b849c4eae25a772aa9352b36520aacb54af501c6aa9ba4e3a55d37969370a6a4eab2d5eb3602f30f1a9a6e23af123b1524f01202f342cde078ca60e6baf92725a1278aa4d1d7891c43c49e2b1d7892723b157ea243cd021e74b3f850e3af149a022048e9fc478a9ce2eab))
(packet 8 8 13 0x7fc9c8b8ff29c66a1ef789a6c1ff157e9134c84de3a84a2afd1ec3d88ebc6528ac4d5e18a454c545a7c22d3e948afcae2b13046cd5fe2be7fcd6563fe522943fb223aa740dc814ea7c54dea3229d29692918a87ad642453a46bfc234ee496b2a518a275ea3d54b53809cd82ab2527b8af26ac578817c2726e575789104de3b172babe2aab7e883858b1485af4ae252c50eaa57fabc7bb34f62ac85bdc948a6c5c97c4e2a55c3f55f158e8ae89bc2aaabd0fe3de6aa548bc41b4ea26c4ba9522cd4ca4c25a67858809cd263f49b9174dc4d984fe0aaa5d4b2d80bd413e735384d5ea309fc9aa520af377a9cd56c56086b0c509735d5e0219e169f05e95cfb12e6b808262f54b4cf3785a6c15e6e9482bcdc9682bcdd8a4dd2d1eca5aad5e021aca5073489c45554b294ba4d9af3))))))))
(br 120
(br 127
(br 100
(br 142
(packet 7 6 11 0x48456c94b520284a944f6724e53db08954f70225c4baac5a89b11e3ca5d2abb5baf416ab79894155c98d741fe9a55e6257543c2a94536ae5fc9497a8255e875594c0ca6847cf59e4966256c22d7ecf9389ed4c26d6a8917a27a955ab3d6ecb14d5da86989554065e14f6105da369b298985ad3498d6c16e6d2f66229c5396ebba6d4c44d6e4c44cd55762aebb69cfe7af5)
(packet 8 7 12 0x10a9710b4d1a634d7a9d8b52440f6851ad2ed3a9c242bd5707d4b87d3dc4d5614f47d2f8505495e7b4895798e6da7291324bd2e54ee24bca989f35da733a68c5097a66a75d25e17b61266a73d17669a664cc538a72dd77539ed36621a72f1761b51a0d33fdd469aae7b97d3456d0b558a72ac1523e9eeeebb89836a5c8d4bda73d94bd42833d27a5d5a8cf03eabe7a97d3429e7b41aa96955455cf4216834d62bf45d85da7d8a4e9fa29b3b2831f1ae234a5a6cce420bb5b94f55d3f7d1ea0d74fb4d1b4d0a72eed22b68229cb71eabb46ca414f49176b5276631f898d306bbd6e3531437a90914e42bd4f74d16e9494dbb8b716ebba9b3e7b25))
(br 94
(br 142
(packet 8 8 12 0x2264bcaacc56f151555f92f5bc044b99a4ce7a19e752662fccda6c0434e669a8d397c54679338acf6c22de62b92864cc2de66cd052d86032fa68a1dd4b9d340a28f33d6a3ee2b619ec2425e6632c132bb4bade7aafce47a95b9e84f5235b30e67d5eea50d390f5abcf6da2633f26289d3eba29eadcbc3fc4c44cff7515e62455c93754b834d325ba5c26626bb36bd515a6899d3c1beea09da6cc45592743ab8a7a6e66bf093528bb11e7509949a969acd19eabcf6ab29)
(br 154
(packet 8 7 11 0x14e2467a9b0ab99c97998735592f25e85a444ba7d26bf10b216676782e4ea674f9150cf31956730674f99e939389383b2c9798a2fd2f4e9292529d9c83344648f288ce3e9d314ada4f154fb4c29c8ac5ce6275a654c455a67f19e83a44f223315232678456e70b479d40e70b47a9cbb84f9ad32979e8a71699e8339a42d6627da68750ea674ea5e5e4cca7267070fd4cd8227494bd5324e41a4a73347a5d9abb)
(packet 8 7 12 0x19e9daabf499c54678a4a3297048c663f15a9cf44b93366897d253998844d762571399cc5fa04dad672b71322d632bb256465773133c8c84ce02d3428bb5a98a5544085db351e4cc05ea979e8233713aa7c0bb34bed6e12eb73087ddc626069a15362deab95d269f5fccc6587d5d9191725ce322eed353aa8bb80cbe2b4d05dd5c97d552e34c5694e5baeccf0e64889197a5d8a2b74d25f550cd4990785a5e674ac2fd262dd566584aa35a70116e264b74b8528bf83c2c34d4a132d34bcbeaa9108d2d33d9f88f0931fd1b1383831a643688f9c913122cd4ca352ebb7a89144c24d7f0b133ae899d3c5de9f5daacbe2b29)))
(br 82
(packet 8 7 13 0x42d32bf0bf809af6d0d7062a9f5d38ab6260bf48a759b25026526bf4e85bbd5ae2bd2f42d5b1519a1a6cd38a42808ab2fccd09353d5a71948d716e6d25e10ad789a16ad8ad045f90718ad769835e57132ae35da6cd9489dc86024048597f311ae34cda1b56e4cd7f297a9331f63e92624d5799a7c2d2aba7e6613ed31564cdf6a16bc4c405363d5a72f8ad344cd7e2fcce3146996a2657e9d01d9f64ca4d7ecd4887312e930c18f8cd4258a19ac111599afee2d34f9492ac13e9d6084fb058ad36bcd43356a34c4ce2af540d7224c6734c2471335067aba6d7e12f0312240e4289aac25f095aa6d6f1d)
(br 85
(br 142
(packet 7 9 10 0x24f57093c56862073128715abbd432e860cb283273ad0e2afd1574990385a0224c9fa54f594c845d9397a9430b99fcc62b13132426ae4544fd2b21038ca67e0933ad5643575694f56c2de862deb62e34f56f1a912d653eb721187a6a6a262bb90d5dea40c5dadc679ae2a56e35c5dade265d2aeb9889be8932e42f99689a0832ee24e6f2892f30940821a12b734a556b3d)
(br 148
(packet 8 7 10 0x1ae48c4c89883afcbb858a0c4d5b1513544eda2aebb44e9a2dc4b93ad72b44e95b699e83bd5c226bb3507d262b711ed712613d2eadabcf4ea0fe69243350975d839a5e5612e5b0d2274b7576bcf51ac529a25c89aee7a1dc13a355da6434e421695dce6260995db4c5b977139eddcf62d248afc5d8915b8bbabcf61635c6badc12e6b9e84ba4413c2a9ad327f898a72dc9c83e8c44f4ca5c9ca6b0790aed1af5)
(packet 8 7 10 0x13149427e4f152628a8bf0a6359aebb9e91305ddde573d46bd42ee622be2a13d5dc9449997155687d1760bb98a256afd1318f85a9a67b2546d0419f0732d3a22ab51969d3f52a315572457e2d2c5212b516acb079a4bf67a42c35d773d27a23e4c4bb8ae25fa9507d5da8614ebb0f2d34f943143b4bd6169d4c8cb0a184b14a1c2c4959e2d6720c5509eb5b2af1f5dc8416acf488b1b2e560c5699adae0997a8b4932f56bb4c935dcf51b35)))
(br 91
(br 142
(packet 8 7 12 0x8993f90848527739e93f13f4c6435f5d9012ed2ef5089cc62a2ee664a53f09326d321265da66c33115f94ce425cc62fc3696d3244c90d6cb9af35794cf5ea950bb3a9251767502a5427536d34f6266fb8a83a913578aacf606bb0ea89a4d2ead10b65831aed2e206bb0abd0c8e939f81e4eaad0ea24ccb3f1764a47d9d52697aa92917e99094a3d7640529afcfe4acd19e19b4d4084d99649afcea11624526771cc89849b3e7a690cf4587349850e068b5f9d5522553d206752166796418d0266a26724ccaa933a6b352f0ea20657de5025ccb7c0cd267cf612b5)
(packet 8 8 12 0x11542bf48592f8aa021ac97039cf4dabb46bd492a162430b206448933d52ebb9eb345d93d4884bae485926918a91512ebb7e85dd54fd23f256696329b010475db1429703039a256abb9ebf498a020629a576334f7739ec951b412264bca6c4e2a2bc5fa45011220925d1b69a9e849cf4ea46aed8a18a972173f09990826643554298b4d1ae23c935da662034d2dc959a2ec5b1ae5d9b48187bb997e24d2f4bcf42e3395554d3a8bf1762ed2632c939788985cf532cd09f921b4a4e0224c4da5e72097499b46683891c49a5e7a915da35eb29))
(packet 7 9 11 0xcb09322a5d5dbf44cd7e29c8d62ca432d7e6b8bf1022a6934ca457612e25c46b2c2fd3223572934eaedfa6293d4e45d4938cafc5dc2c2e5262e52a8d5acd465849a657e40c99aeca18cb486621034ccc53abf7e9031268f04f4ce939097e126bf93b2d6b1d))))))
(br 103
(br 142
(br 82
(packet 7 7 11 0x2aca909b9fd2681cbc26e5e0db0114f030fb498369ad2eb99083fc0c9b24d7e99103207214b838a449d8911de8606b96d0e0281c84e612d361cc978a1c047d9de432d1319793b03bdd6534390c0d16b724a495372fe024dcaac043594d80ade5a53c4b96e05bd7ce7295fd0d098197aa3)
(br 90
(packet 8 7 13 0x1525cd84a195681c8481d645e99c558915e873499570a739a4c38a175981849c0c40d7605b9d89d3aae5265d979030abcf676b92f440526c94aa3cab979a997e28445c0dae010aa526a1021a3c775d84f4d30345a5410b34cfe0627e25e7b0349afd22b71264b89325c479265d9781a69a2ea4d7e0c9a9a5d271560fac94bd5c4e88934afce6152b728424e4e2a4479c56f2f25e12c9ec0e9e1bc6720224e5e154499ea5eae0ab25ec73d939ac1562dcdf0b6493d2c29eb255934a5485893d649eade061527527a2122cadd2e693995913d34c2526bf48823cba7510b3acd49da023f4fe17f3b39a4c2fcea67046a551e2127f0bf7e9dd273713b1d51e2773d5589ea027f19d272727a4f6ae4a903242acbf4d227b0125480ced1a975cb2c4f6aa4f4abc94bd47845543371031a52e49d173d3e84c6fa5bc0daea3)
(packet 8 8 13 0xb90935ca12cb19622ebf7da64325765ca4a50c7d8c920675027a4687359086ba6546bb26a4ceb2206c91439688d6594399cd642b91264b51640c93488991969b3a899a2c499571275b65cd52564afd3a1269b09b5b824d7e9b5da649892640c1f886691464fe06d75baa43b84cd0e425c481a2a69044a072134a5d6e0ce999aae4a784ed566e26e4c6ea7526e69067499375bae59613a9acb44d8b73483badd72cb9982e6870380d652afd1925f93b2846590940e76b917e8183389547ae4ea73498cb1fa7da55361d41d4e6fb11e2556e9b17248a060929f9e89d1fa751093e8ea1d56f152127ecd57e27b030b756572fd4ab2d2e55cb70fb998972dd227916e818f32f1424e66a12f3b649595b85bbec5ba5d36955d90b22b0909b10950936918a83490b3c91c1a6629b4aadd46bd)))
(br 148
(packet 8 6 10 0x9b126915f90909b35d46a15da044b451893d4d26bf488f76ba942727f659355554616e914cc2dd4652cc92da670b4d93b276f72772f09764a6c80a8d4a216bf139bea8c276622a6a195c5612bd12611b399e84f60680a3546146712072b10b47b24276c196c054a55c9d8c955d4c16f59122939ecbc978939993d81afc4e8731265ba4416e919eaf67280a8e124ccb71694f67f0312180aa6ab12d34844d4e0616f2d24a2a73d8fc244f6ae25ea62629ed5e970346a8daec5)
(packet 8 8 12 0x25ab91318ad4c96a2a9321241e5a1932d1af357e94d0a1c8676fd80849d4abf4d62aab050a466a0a11729347cd56a2429acec2366ad77e897899cbe6b095eaec1aefd2024bd498a90796a969a26252c24265aefd24a215322129352a7c4b5ae4956a09150c258a8d9a931142524b1cc44e89b2465ea19ac257aa319228c1cca551c242854626e739d8a4afc26cbb9e9cc29667ab84dd262e20542a384af66a14660d654d0c955cec5b8bf14aa3a69374d44dd5539a6cbb9daf65a1ee731965e91732c8bd26c73114628450ad453692a59a89b22e2dd7ea30a14d91751a7c26d6ebb5ec262b0b)))
(br 133
(br 91
(br 142
(packet 8 8 13 0x22a5b0bd988459d6aa13d1e8accf4d2750cb33a256a9b22a177155e85488d136895aaacd61d4ac912b5112277310471dc9e15f6135d0d56a59089106596cda244f67508d4d94309b65d6c6944ad42f6b6a5669cc2ab3da69592869ed5ca18aea266261d6b262899ead67f031ea50eb68a890aacbf98816cbcad67b4d456ae155a9ab6243772be86ab11626d6abf9f85acccbf12aaacf42d52a2d417a95286753dd548ecd9ba4c5a887d0d3d7a894af4409372ae6b073baa251af50f50e61ac9b9cd2681bcad69a0898ba064f57a95206b5112224e61329530f4da7853f0e9ba36b230ebdd3e7af598812e87754f42f3572ae7ab51763594f5f8bf9baf62a11a4cc8bd0ec74d0770ce9b1213b8f517e952ac8f4315e6bbca254aa3)
(br 122
(packet 8 7 13 0x8acf53927a08d49c1e5a1270920f2d0a72552210a9510a8d548895acc6fac915236a5a4c59652d640abb1d3e7255dee1368d262996689b3dc4c9317baec132c12dc06061766d0bb84840cf672b50bb36a6526112c512d4c6c66b4044c5094e51a2633d07b9cc0502bd09b2968906d4697e6211a449ad3e28698a357608dbcce455ef32d80a65474d012247a7aaebb7b99a156a91435cd76f705b4d89913148a6cbecda98aaa4427f3d27f6d0cd98d55222973fb493fab92419a5b8089b09bab9b5774d8184c92aaf1922eed26d0bfa1a5e2acbfad8b9bdc98afea665a45263345097449af4449075eaec1574383c045585eaae0f3929e26483a728d5d8a50e6a7873a1aac97a9ebf80d354729)
(packet 8 7 12 0x1290579ac55d6435cc5921ec519cc87982af94c24a6a02119368466635542d353255484939139a6c66aa7b286c12b616a9bb18bfa7a83315e93f21f31157a18489d51298a1449851d3d0a26449a1e852f64992f819d663551554989ca4cea4e69ac594b34838b941eaa2026b529075342b556a5628bb2a73d17a2f522c598907113631229ccc48394198941c2a541030794849a1531147075ed544493945d4624ca6ab48d94b144895513335c0536099a0aaa80de546a566cb456835a8d7a286ada68ad0ad25ebba6af455eab2984808951a465aa5049a45462d435a8c26d4691b1976bd296176bdaaca66315)))
(br 94
(packet 8 7 12 0x33497a4c4de3a4dd3e3dc8e85a9d4a33749c544793e23deec10f54989f2ad470712a53cea192732528e9d6ae30507668731297aa3c252f583a4dee53c1cd9aa3177538bba9ca629c29eee73a188aa6b77519ee96474cd053539ecb593e8bcc47a933136a39ab061e14e3b92a730f612a7353cf41dce60ee7329a8d56bb20e40d5623b3711d9b9fc33a7c7b13e0cf830cf6b9ba2f312624f8a57b90caa84295d4b034d9172d420e917b8f72d84ca9484ad4ff3b14e0595ac5cfe27dee9b07f8387f0fe9905735a154a1747abdcf6af49898887d0d5e29487cc69f1709ad0c4f8b91d0d6a557a4c7b8f74d8f7a7849cdcf71f8a7c065e7b1311ee334d67d25835a6ea5a7a7d46bf)
(packet 7 8 10 0x10324c24e5a1079da4d0ac5107558a54d841dee9357bd47a91d0957a9cd4e156930e68b96352c46d0deef517e06d39a554e21e7314f0327a4d5228794dee999892d1432769aa44a1d5d3396bd60ebb0af7a897ad407347926a97abde6204fccc3dd229396bd60ecb)))
(br 100
(br 139
(packet 8 6 11 0xaf8ec044c50a14b1d578256531d5ba4c3d447cd6862bc2255ebf4988eafc126953ee3b430975b8499ea9941d7f5394857d044ba42b70fe5796e0fda0abd26bf80aac2f4fb8e9ea23a47a4cc511d9989ac76b6fd14346a9a4b54d7bbd51213384af52d0b74a9090b75ec056b1d08da197e0b546d0deef50bf28721808b53d490cee66fd4b857bf4f52420e69f2657e276a0c06c693252405fa23ca5a35eb4325a7aa4203ebd4e69f5fcce0ebb25e8392141dfa2f415e9352c748ec2496a4307949374ed2547602d3)
(packet 8 7 11 0x2d4bd55c2412f753d5570f05d61e974a87324ccb13b87a12b75a855a775709fdf686b7023adea70f7aaec5d8bb4b8bb538a6cf45857f132133b4984baaebf29a87cf46b8a79ae8ba6cbcaaa626bced3e1fa25e12126b505e98d6a974daed6f3309769903538915d84c555819ea97053a6d2a2fd137a94d4c4bf52cbd2612e27440d4e9756a545f853d5e26f524284a2644dae0fe6f5fa955612a930970e2914aaf45f861e63594a84b9b449d0e26f55bca45e8bd12eabccd7e1eb4d9e93f2d493afc5e8d77aa7f3d16a2ef43908f553d7d565547aa6e485af4d9d84aaac5daf42b4bd3288d7ad347a92a1573d2be955aa24102bf5e8afd6d6a40c48426d7b5331d6d2a975b95b1767b16e432aa2ed6f0305a92f3dad856f17590b75ad567e2740dacb4bbd4a5a6a4e5f01))
(br 105
(packet 6 8 9 0x1313f40eb55a6a129b26214a6b2ec98851d363a937d857cd60f29129267598ec0497a8252d019384fafc5cc1e620eab9147298e9355854929650d361315)
(packet 8 8 12 0x24e1cd2928627eb7274292725e97127a0a3aaf4ca4c5c8af83aac999ee5062a4bcc50a122a4eaa4a61e22a49cbc8ad060210f5294e14a4b9cd272928224eab0116184c563a5249ac2439cccf71598ec047a93184c553ea316a25d5e29c5fa4d564747a84ba4e3b2925a4a5eac514f09746d0dea2826b1437ad3440a963b010ce4c52612731b1898a4c3d4e2254d7634f92f2128510b418080e66740a9c8495e5d4e6938ec5546b708ebd61e4eccd1eaf7133330f57b8b70fa9966a4ca78c52b301b18b1cd49b202cda689b13e24e673118b35136a7ca5eaa34b92915e3f59b55262525fa0a1a4cce133509bac8526669f9abd5823f457a4d3310157d2c4a49a83fdde524b7aa8c51825ccd3ecd83851a531d0266d2f74ce9a037d4e86f794bd498a6a4a44fcd6964d5610fb4d97c262abb))))))
(br 122
(br 100
(br 90
(br 136
(packet 8 8 12 0xb74489f23aab4bc4c55ac44bc4bda74bae95d9c8a5cc458d74297534bd12bda284492eab0a75d8b15b8b708f31ac5574b15654d6eafc4e9b1f17a8e8b11e74b089989630faec2c7ea5e23423a89aeac52fa484ba368b0124e13e5347d5b98e622625b98d964bc44cc4535973749bdc4f86146861588a724cab2944f91a58a5e1235c29d1a23d266d06153a95a62a64b8a7bb84baee2e630975dbcc07944aed4e1a52eab0a73dcda4e5120e679a342ecc679ac52eb7a584a8b165a4c25e1208f4bac56ef308fa24f2d39b9712eab186daecec2dd7645d362dd562acd3528b79fd4e1f3d)
(br 142
(packet 6 6 9 0xb0bf50b4f4266b187858dd6164bea696cc42b33f5890396933049d560f610f3594bdfb0116e43ccb998b729e162b216f3fa9c3e7b39)
(packet 8 8 12 0x808979eda44067b712020d7019ee246393d4b9259fac44f489ce42ee7b094684f52f0958d348484b52f014253625b01638fd425a72f06bd4e7a9c85c55da9c7c2ba26e9ad38fcbc0c79da16bab1055a3d8a49d773d98bfc4f45597d35a9ac52a665bde5a3f456455430a352efdad82148d4bbf6d33d808c540443eb21157db48539ac49ac69a1acacac54b3d8485bcf443e7a7bb2c2c6667b85f66709171ba95999c3e7abb98c5c4b53db4854cf612143b4c952da496907d528cb41cbb750a5da56325155b193727b4bb48b1226ba12d44a462e859892d4f4928f796d2496885b4cc44ace492a723de5b07b893d0b753cc45f6ba272a79ea5a8909363a2e55896b1de61568f65a96b30b)))
(br 84
(br 82
(packet 7 6 9 0x58b1cbf20222e521e67f42929404db4d058c5d0b6588f24d0f69cf442e3a47469bfc6598f0b9889e98f0b848f71e68eac434cda3dcd3ab8d32ac36cee1f3d88d7465885a457e4a5070f64bcf335b15a642c558a7cbc1c69f3b49ca485a5e3ce9f0163824ccb9d85fa66b21273d157b4ac34394c2def2d)
(br 131
(packet 6 7 9 0x1293f4057ac6ab29a692d7ec5c2533918a55e7655d491274394bde5b0b01ec9f5da357e1562ee7729898d32bec7253139c8aa88db088d5fc05fb1d)
(br 75
(packet 7 7 11 0x930e6ab0912691e244a6857cf6226d3db4c5b83d8d701968888d39e9d43a8cb97844492751ccf74d3687b0d32ae5b012c63a9513d5581ece251492754a87b2232f0a1c5dfa69cf4d60f2ab0ab0aeff4c84467aff3db4d8a25ecb7b9f42de527e9261eda605fbf602245eeb765931534b11631f0e617efd888bf96c042a873a289c92c7d1ce9a1a70196ca5e68d)
(br 152
(packet 8 6 11 0x21642d9623c85aeea6f713785a4c14b7fc9d7627c35a3d8ad329a2762458b2d8592d8ec0c3161611ed310b63a724f622958e8bb2fc69cdc81adc252954e57658b1c0eb0b5dbdcfa2fc2927581adc7b8b7398fe0faf748aec7992f267450bf4d3a84eeeb5525e3cdfe17e91a787da6d1652c7469ec14b4abfe9a216958e91117e8f9ef4d3a92d12652d113dd1f4d628a58d324e134d94847926cb1698593387aec31493aed1e53b4e7a6d)
(packet 8 7 12 0x39abca705ba034d1fe5bcf6222353d9489ece63abb2262aab79e8b7254e640c8eaecc79ca4c4468a44509588afd165212b1113916f113a9f6ba0eb0b2522de167faecd39e91125e23d8ef37e880d2442e925d6035d06d9e90394ce63a133bca6e4be5b0118e18f2d94c0c11abf18f2f80bf44a6264a45ae0739a592927b0131da6ff0b731d5631c16eb12fdfa47c5f63dcd764dcc769c4426d7e31423602bf9b933095a786d39aed4e1113ac044791a7d63bce9a7b)))))
(br 126
(br 136
(packet 8 7 11 0x15e53b4c638b92bda60c539aac42b1c55a260734caac55d0a9babe7ad30fa468a127d0a296f75e895c044ee271f04fe06ae16e5fa5cf6e6bba69ec978d3808b1b48ab156d729c9b9379e87bd4c9aac6d257d1727a58aacf2af2565a66a6067abbad858aac3de87371ee3cd0ac70991b44c8da311ef6914e2b7795098696bb09dc7e2629d379eb4e9a891622bf2b5d92f69897981a2935226a59e49a96381a6a263e234ab26e79afc29a855d8852ad2679ac52f80845e87554dc449559a85f08558a4c3cef22c4bf4ba6aec4f91a4bc922352f3a89f9db4e7a1438b85891f699daedee97)
(packet 7 8 11 0x12f25ab0c7453917578535e613e9712f2d8bafd773314d5d98b3d09154ca1a5d76f705d8bb9ed34f64b9331633d04f9633319650ed22c5273d4baee2f090f258a7e2c65e29c5dac49725f7911b2d053a35725dcf69a10b3d10a55ac495a4a534a192ba68fa155a698436da51a979eaee2e18a46afc5591a156793eac63b01))
(br 132
(packet 8 7 11 0x29489962b71621275336aac80a524a69a25e7a08f52ac597170bf4989eadcf64f455845d0b4f49afd4b0b155296163cd2e4049c9399894a0754ace4db0bae8ab2271f14faf9622c65225f032074f80bce9ac702b7454bb1626262a2c7d299785ea7cab14aa72769ba4e7a2027b09731556534bea354f4b0c552897315562943593b2958aa746cf4628a527a8f06b52b154f2f79b4c1cc1ce7abd29a8d3c89512a899f49ec3c87c2d6e122175627d14f58a358e16216263ca56f5f0c7898b1949319ececaa9274fe7a27b772269ea3672f314f5f879d2d7a11aa59fe9a29f693cc4288506b42a451b550a19c4a7a16d2adc3e7b174b87d2354b2441f48da6cce0ebb)
(br 150
(packet 8 8 11 0x858a6bce02ab22e8598aaf202202aba99019d863a55e62661e699132c5ad8993ce630f8b8f72ac639ec63c1e16bb101638a12261ee53775d84f4a998b5b2673187aee2e26a41e9241e52f7089988a5799071079c8a5a5dde52c72964ec55def073daee168525e2e33d176f78b8d38e863afc09e42a258f5b0f7b8c1e1620f0b2b6156c70bb7bc1e173522685c76724f457e67170899d8f752c55d4d770b0f78b84a956890bf4693d43cbabb85dc44cc766252c3cd8f1316e285e681a5c8587bc2e064bd13698f310b032d25de970b63a94a18c71755dd86768585bd240f6bbb0cee260afbb97743177577bc1e5291)
(packet 7 7 11 0x97846df53d8b93d0ab8f8bd315a627b535ddf5ff3116e176a13d8a74b8d39e897bfd7b2912e1274d6388fa169b5b8d3296ff27b0b578638afab74387c443fd0731cf629eff09b63d2e2618b5f7bd34879fea6879d141ed6f0f8884bb4e533d5d89ebfc9ea4b0b217351763de1616f7fb4e7b292062a75b89856d6f5321ed39ec752339))))))
(br 121
(br 105
(br 79
(packet 8 8 12 0x10909bc44bea307fcbc7fcd6925a4a6a850f9882a6224d612739bafc4266acd17e21f312223ab5d8213584c9c26a88a66aa2d222377879e663575d9313f44c66b0f1322666e35d4711073528853066a35d3b88c258b3d26a0d7abcd69a57c4dd344b85d97eb31d98857663378793b276a509b52d3429d36182c56bcd61214962b5c9889a99ac5a4d5c177219ada5ff332f21579aa644c839d7c336bf555ed666227255e633587890cd49ace5fe16a6095c5a84bd7d832104e6b6c52fa8e231f095044b5e7ac19d89bd6ca2afc4e444aaac19bcf6222fc5d97e3a1e43157ea909bafd5217e8560c4444a120736ba55822346907d46afa8966af69b01)
(br 142
(packet 7 7 11 0x4f4359cd390c540480a56b29ed342733d5d8549a53d62cc44e9375f97618aa917e62cdcd73d84f5562a57ec52ec24c7ea9e9e0fda7a9d766d98835a74bf13d9caed2e99202a487313aacccc5193b0e7371473f3d8bf4bc05fa2226ba744cd3a979caf487862c3e6618b0f968b943c266ab3313a81ca642a5)
(br 151
(packet 6 7 8 0x2e452d4e25c4ba9c66ae512fd18223f219a94d2633d8193d26ac584a9424ea36283f6b23fe73318faf45fa7e1214bafcaaae5fe5b452e5b034254b29)
(br 70
(br 187
(packet 6 6 8 0x10107944890aed2e2fcf48f901a5939516435f22227311272cd8f8bd33602334fd20288ce453c267b4d10962863aa417d8aa3a584bae4246964a9d67a29c9714e24d2ebb0bac79084bbfd9b29)
(packet 8 7 12 0x1ae7b25c4eed25b6728f94b55d3f9ec4490a7e4c4abc863e424bd16984c9c989093f45d93b7ea66d3579ecd4a5a764ecb7d2c1067b5713d84d3d4a4f4cd98831cdf6127a90da67f2910947d4249d462034b1ae17caf3d5592d444a79332af3d53c254b4d27a9892105fa6c5fadcf44055650bfc2133d98cee22484316133d14b099b4913579ecc45fa7217e9d90890c7c4c8bd2ba25fa0a12958a7384866af4c71763358a1e4cd44d5dff5b9a866aa4336ae2169f0917e849ff4b0cd3fc5f99a73ab825cde732134f29e484cdabbfe975b01acbb9ed2e4e31521226ae13d52c245fbfe9f69948931fea911f7ecd49c8cd7f9317e828e72cd8092712e24cdb0184af453ca784a969b89))
(packet 8 8 14 0x47e6247d4b4d2ba4fe422431f52c442ee12127019693f66ca46287f9b49c8ea9d948b4d654b03ecd663571121d52e0f29b9b9af5b8894f2d2176ff66d5c47eae09d9099b577f8abc7c2af5bb9ad2897ecd53252c98d5c4b91f18b5bc7cdca7866cf5312626fab884a848f889146509fd021377320284d6d278f9bd346b9092bb1f9b89726c5f8cd1e67a1e63e73abcd4296b4dce6e2ed0126b33abced7a3fc7fa224d53d84b1460a431f17e55e13295284e63e4c69612f39909370a39cc042ba4bcfe620ee4baf6724e44ecfc9fa96431f27e87851ce66f3dacc442133d2224c5fb1f27a304cd9cc057a4f51f52d34334975c8cd13a66bfd765344498a0bec74ea04536b690921177019ebfd56314aaa5ac752ca6ee7b)))))
(br 95
(br 152
(packet 8 6 13 0x5d98266974a6911a5828dfa995494d475774f25e878588bb8ebf42edfa27d8311a797c63976a5bfc609115487ed34b49099bcd71214e2a6b2fd8e9cc2c496d262e7e8cd08d84a94175762a5fab1a681335996c3cae8b112e2766ea3ac952fd8eccc588c560896d5c58a6b693c8c127629d3618266a6eb77b0cd1833b4b6ae3fcabc3eb69f0cd87a5a1fb110b8daf13554b4d74f4c95753cae9573166b0f17b9d91716357a691719b579ad56133d2ba5766a21335668add8c31d273bbd826e6e6730e26d5b9bc3d3e17709137ae95d8895da6b040a349c257acda7c2c2948499a8dab855bfd0908d5bb369e1cc58a7431eae18ebba7c2426c62a8d1a22f0b4cb36ab29)
(br 96
(packet 7 6 10 0xf613f555e6124064213ec50d627d8b0b9686d09f99899a9ef3092f2628c52dc4b96ea980cb69aa52164f44b6930b1cd4a42c51a165d27b214c855eab3d18a4e84cd3b5540c245d853d54d61024ccb58b494fcd44f54a4dc2158b0126e0e6a73123169b57aacf53e31c3d8c762cde1711)
(br 82
(packet 7 7 10 0x10b51d3c4b63a4fcaad5e52730539ae921fe1604b4b9ae020ff0b0b14849ec46b69b8792149445c674cd634d08b93ba6cceab3d84ad4378424968d1dd8a2022450125d3cd629f290adcb69f1d42d560de576134f10b88a422534f1032ecee13552924ed4f94cb52614985d74576124ee5b7b26611b4d5761224b0196d3cf6c7)
(packet 8 8 12 0x142c5266a7062c460299aa446abe4f4b111142a7eaebb0bd4f90b202bd9bb342f92a42424d8a4a442a1293aad3d62c72aa202572163f63b375e8c523a94c2d6e1624059a26577550c55193526b0b66cdc53d26c73dcfc2c6029e8a482a4e6b780a34ada665a4a427e924b6535b176096a7d7749adde4fa29a474dd422129317a27d213a90958d249684c9f6b72915b13e9d6685cc444cd63095a87fad44d4adc46ae9f5dcf45e8bd1597e89b9fc756a0a73b3fd3e23a9f09d5caf4e64fc5e85e9969b8b0c73d8810be8d5a866bfd3b29dcc8e4ec5b9574fd3488adf3f16e9d92d1fe9f07eadd1a73a6e2c588bd468ff4f87fd5c152fd46adce75b35c06aa97))))
(br 135
(packet 8 7 12 0x28c9cc748e897136cd02ba6eaeb5588c12b6b553cf4988b1ac89b2c49c8a716ab1aca8e231f09ca6c11d39a8e735b44847136b15295966816b3d88a2d830b1494e54623aa323ab1998a314628d4a23b374c56377116519624e49cd2d565f14e45cee16c71092169ecc6760e6aba7c4c44c6b69f9ec5c4f52584a422243f52eb714245cf25d98ac6b225b49050d6462ade9f392169095b1335929e5667a316b6b79ccfc2b3399f8acce69e55431e9f599988b917accceb656cadce67b318e8aacf42861244c9b2169eda532c112e4ccfc2ae99908aba66b252e1655e7b319a95f29c3b94229d1b3104aade721e49ccfe9209b5bcfc1f479c5ab34f52e630b04cbf6620bd4bd6e7229ca2df55d909394ec4b96f3facc7caa9565dcf252d4f11a304f35798813759bba5c55d6aacade7e11798dc44e66359adcf622bb)
(br 150
(packet 8 7 13 0x8eaac405561ac8ea8d4ab512e13b5918aa12029752b044de1644c28e6f0b243018e823a8989d5c536274f94811dab8a9177a59ae9eab94c4c5592f296aba684bc848b8ec04518a39b8acad65f0b52b1c4052e53d35045d269a4a69f59558cd12644e6a97113a795b948fd296adc4e6aab4688bcc415d83354a49a8adbf62eab093bb95b8e92123f139aa5d32bb0ab628ab1465ad261626f0b156c521701a68bb29a31d4aab0bb406ae97031ef313ab82455713a7a3431d570b949131562b6bbaba072926e4dd470b057e935b90c063ab7)
(br 155
(packet 8 8 14 0x1118f87f85b043358a8b266235120cd5ea2466a75820ba6725d629b11162845e670958a8c6094a1741fc24a5ca6892894a88f9bd9abd0fea5109a6a225284912d2eb14d8c122281a9444a064454d2224ce9a9784ac546b510ba68b14b85251d44ad4a6a3a2b71d2b71151b15faab2026284451a8ed6d122250b4055217c44c2d8222449cc4c129a4e606485fb1f029a7344a8d830b5091119a9ec2c2233919b013ea5c88851d663a2734d1362225f51dde3e116d73344da8e168900ca897e90ba591b1151b148f90b84833a8c15ede8b4484da3c84cf42049bacc7d2eb15aadc2252655855cd61235e662d2b125e2b33f07daac855d8ea4c495620fda6ac62258d5d15baac863aab808b10bea327257676931620b15292ca62d33b49ad49c8ac959279ec6f6baae16c7)
(packet 6 7 9 0x13d4bcec2daa50bb9d92f51ac60229617590588b716ea736cf6134d0974689e98d6214f5b11a975592b42d8e4e4524a6c251a0479ad2f0958cf428d7a1822f67e6b39c2d6f11))))))
(br 127
(br 105
(br 94
(packet 8 8 11 0x15ecd809dc4991f0709994866ca5014e51a26450c4e3a9709146aee5260e0fe4e5298fa6c23d1aab6b847d37530912d6728d808a2ca447847c9cce4f51f6bd4c988fd2b735a4897516522d448a5d079ca35774b2624e4a9c463e08f5dd4e2a25225e727522229a979c9e67a1ae9b1159c89cc54f29f0c51327d19cd69722a4553e067244d6994ba4e5e2661c653452621433199bf44f9264760e126994bc557e4544ce2b490b53e92680a6b3924e1768f83846c045d926994bca59b5505dd4e2a1af2526a7926a9f9e8c54a446c042a715938994ba7d7f69)
(packet 8 9 12 0x23577314e49cc4c0ea978a855577317ecf412e6ba6642025f1b554cc863e1af4906b169abd6d33219ecd4a5890b144492ebbab89d2621767baddac4f6633b13d98e6d1a4ed35135ada3f2144d3f111522a53d152c504caee7a2fa9990a74549012a67a1dc4f576994eddcf65544ac0417d8e31d3a4f5233918e2ec278d6994b80d739b6d3e0f2146ca4a78abc867a2524e6b721afc749891f484be9779eca49faa8ab2d4243334eb041b55612e6b9787b12eab27e42c56b8a9a664a6271527e29e979994994c842525acbc4a49d6396abf8a827532c509ea652f2990d563aa5))
(packet 8 8 12 0x41e2a26cab85ce454eaa16f0b2be7a40ca598d344e4b15b915658a518eab80853d4c4b94d338e631adc5b87f0be29a5e26ab5dc44216ab9a8c58084ba0e7b058a2c4d60e7b89aad762a690cd454d01399012024c62abb49c446084ed3ebb998cd05d7e956bb4985dcc6069926a3045367a4be2a9388866cf53b22a8ecce02b918e4f8935da164ec5365e66a4e021262ae9b43206a9cc62a3f452c553599d2493845526cb0936589b11d48a4e2aa503a91d2cb2d3a287151758e85f46b2d22ab63883dcd03083a7515b98b497666b15d8cb2060758aa4526b766ca6aabf))
(br 133
(br 91
(br 135
(packet 6 8 11 0x2a52d2942a623310a1ce67e29e62cd2726085acf4990a9928a9988899693255a96b24f4c115b44aacbb8ada34468f660af67353888ab08955ad450e632d055a26b64fc9f9ec56d5689a1ce63aa3)
(packet 8 7 11 0x32c51815d373f81ad42f66241c136a3baa4652cd053d46cd9482c4b645b5c224426a69b6b844846d36729b669cc2057a0bd239cc3786d39a6d76a35ad2c2d50129a9cb1c2d69acd02a556c723a4e46699512b5acd0d2619b312022d42e73d5ac054b590cd2c48b5a8b515e5a532959c863aae034d8189f24a9e8aba6c042c6b24069a16d370316a182890bd5a9dce64e51d0eeb502056b01acaad5f4351cdc2fc6b519ae2c6a335c112a951c048089cc542ad8ac12d860b5c9c9eebb3685f156bb182ad957391522fd830151a669a4dd030abd6cb8aaf435593915b44aacb5aca8cbf8e850d8e93296296c3d0deebb2865de96a31076687ba6d46bf1222441269157a8d8e40c49947435daae532d))
(packet 8 7 10 0x4fd170af49849976858bc248a8939fa5ec720626251d2483d3428d766baad6b4b15e66824d6abfb88928a9a6aac62afe020b5a6d644cc55a8f07158e881ad4ab6bcdc6587b3342185aa94df1727a18e5f98aad470f16a53451923311074090748ca59a10166a8c8b8d75aaae9623a475119cad41ee5781833dad035a8af55b5c3356b4d8ab2029b8188ead42db347b866a64aeaf4984fda47bc544ea02cd2030951afe6e19a5ab5c3066acb2724f539183499a83dd82274ab6baee865319a3d9562d43baad96135ab95c2bb3545e87315d9cc3066a16aa53b8579fc5fa953e4fd4f0ef4319abf3da8e1ebd))
(br 136
(br 91
(packet 8 8 14 0x32c2062a978a73151b390734489b1129758855c546d27611551915a9df662fd07da4836a1428e2a449cc8b3d031caeee0da9518a36a14b48c50da3dbca26a74d348ab157448694ba8c27626ca6aaea73d448aba25467346aec183532029322a2e48a95f39b153e08d2f442a65fb2f80a8eaabf05886749ad62a2545f9cc202955496a405151fb3b8ea4d5629afd1ae2660211269628c52d22258ad70a997c05fb5b13e35c26cc6b597c7c17e5e0654b9438aad53e4f4a1c563a2c662854d8e5efd80a4d473701ea9562255562e33d1ee08e9757d7c5aa7a285823dc8ea552f3b5d87bb044dad45daaea62bf5b16abf04d94598a3576f739856e7b310b19b93d98d641ccee2354e50c3f58b317b839ac7318fd7c213732d67e0b5adc745aa7e8d0b59e9014f582bd9cd4d470f)
(packet 8 7 11 0x27225c47cec3bac576ab14625f012a654e4e2e65f15aaafc0ce935a87b07b5fbf425d62405099dad4c15587eb140b2735fa7ca151cdc2a6f70c180b2c57c7bda42b8e73ba181dcf2c1a9aed3e32c2edae0956bd6ce75307bad845d975b5a9822bc579aeb12b2183532b76d9e9e577431622bc529cc39aecee2ed2ea355c3c4057e49c93afc87cf48f8aad5c84cde7b3b4f86b86b94d773d44c8f93b1469f4b9138ed7c5d8e64d94b93898a3daf53559150fe1367f136a34bce44bb5c4d9294564e9313a14709ad8d71af391ae978f82e99d272aad78aa7e5ed3))
(packet 8 8 11 0x10122a80d4c84a02a31ee8084fa8c24d2e4f52951c0425e664ce2a4cc526671580bf6aabf22a2748e91d3352e4ad1d33a4d6a23a2fe027316257825e03597ea4d562668a8b7c5531aaa7d1d0849f52e474cd0b77eb157f0151cdc084da67b3505a67a895584babd3f595d89712ecd19a3352ebb9987ec251d13d8489ec266b692660f3694cd773139969287250c19e9631833d9ac247eab62d54a4941de8647a7d834902b2bbb4d0e7a1767399cc5470f))))))
(br 126
(br 121
(br 103
(br 90
(br 142
(packet 6 8 9 0x96cdc90a760e6fb5ec245365a1cc0ea979baf6124fc4b96f51cde2231497bec6392e24cbe55d6f2da4d6c16e739f9f611b499681e6b3112225ea8c548e6638bf4ba4e6f01)
(packet 8 7 14 0x14b24248822d720d735d25233db89330f33dc4845a7a7d5884b6929197b242452626f3d5888f06b3aa5c4b8bb9e8693aa2c19cea931099eac4969aebd97d642f5ae09eb5d4e6925e22d3b46ae4b19092d24c9ebfc9eb5c0d69734847e7b2146ae6320933acbca4ccc29c6b49a764ed633d84d34554aaccc24d16556773d848a71222968b53ae6922e40e72748814e6f3d1264de7a815cd247d93726f49127579ec253e2961f6b4d6e2693d24ab89ea0455e7a4f51a8b06b49893ac8973e9ae75a4c265f350acd567e2435530b4d075aa84a862b5d4759a69966e212c59e80c5348fb579e946d713752eaf0914e0a59aeaf3da4ae53e109a68bb147379e9f56311))
(br 100
(packet 7 6 12 0xff2e42dd7293028ab188a157301122498b14593614e4bcd68b0d6930d73fa6e9e29c4bdae29e668b2125664a42a6cba2127b0acddd5b212227fafce6a928a9e8bf12e9d3d89111f89dc454893cf51f3792f89109276b94e94948449e33453a884cf484c8484d150b4d0bf4ecd51a31d2713a979785cc0c92903a7a7412eb93d93d48425eab117fa1562bb)
(br 95
(packet 7 8 11 0x24c4d9267527c9a828ccf31a793597893062d569333c3a9c152736284f8464fab93baecbe12f1151429b1154d5454c748e84dabf3147562ff3ad5c12e7b8891153ca6a3a4c41ceaa5f662758884c4eb114ba6d5251cdc548849cc18b2d4893f4b45e834a458b3739c7546b7)
(packet 8 9 11 0x14d04ad5c2f52ad788ddc136a35bc741135b91b4dbb8bd29335979792925ecd426d5b989ae958ea2444c9a9ad22123352f5ae9f09dc4582254a35e851d34a59462e4bd4a8a3254d311bb8b11723aa4c226254a655cd73b5c93b6bc453e44c256025b8bdcc424e628fd14ea1365ca55634d46c644b8bb5e84ba6c23497a5d36bb05ca5e3eb1a6899adc8085da4c90adef229e951554ac86b32d0a99792fa2824e5ea962d263a23e63aee6a0f69b1724f5376ba7c35cea22d6ea911ec70a5cdd3e35c45add5222d8e6528a07bbb9ce7e35c5ea6c9f172739ba5e22fb))))
(br 128
(br 96
(packet 6 6 10 0x21255484a56b24bcb796af43ecb50993d93b0bb4aa653e2ecbf4f51b5505bddd1b455c82658b3713e950acbed2a2929f5acf5af11)
(br 75
(packet 8 7 14 0x2e51a4b57a5642f66e04b5ed6df74d8e87dadc3ed36b11ae12b56c974d0bd362829b5baf6ea950b988897ae59210ac9046b4d731f5882de5a8f0bbcdeb6fb8ed146b911147450bb88a544282f10d26bbb342f5a62f755abcec444d6222a34a8cd5eb5e9a9f1264c9112fc4863ab7468a33357a2dc5e96e6b16ebf16e5eb34ea1928eae455e3a64afc5199ab7a28bf222ab222069aac7434d0469c66b2bd4a9cca592f05cda51b3b2c5921d4a7044c859ab1276bdac8acb5c46ae6223348893e19b375e95964b5e8257454d045b92625e5b5ed245b8ab6b854c44bd1722dcfa93aacfe3ab5)
(br 68
(packet 7 7 10 0x14527b2f02d6b2d79e8b9a2c4417ab5acc748891d5d69257e4a7d828cabacc745e993756bd042c464a7b2fac94525a28cb59eb5e222224be5a99a92d7a09412eaa0bec5f8a78a39baddf7451374feb2566822af7da4ad63b5b0848b75c8bd66bec5b97a6993d25b5b55b5c23b3734dae445090798897b597de152a26ed317230285589f42b6b988bec88c7e8b4d)
(packet 8 7 14 0xcd058c46aa444a0849ac6b2cd4766e771265bc84b166ebf14623f774445ec7556d71262ab1da488eb5e22c70c523e3a13b5cd54b98b9a4eef373b866d5413711c194f62cdd7e23b1123a88d3d8e0d351ae4176b23991fbbaadae3240ec5ea6d3e19a58a6c66885588615da7ceed309f66842a7c25e8535a6ccebf0cd3b955255620bbaf59a775187355909162cd4f98312ac55fcdc325724743a977575fa9c698be222b105f5c99b772e84eae42157266ac69ec7053b25720d29f13ecd5e9592de47e7e7355b5e9a7b))))
(br 143
(br 107
(packet 7 7 10 0x12e12f314f84493ed313a9797d642ab2f90a7ec90b59e93b16a62d666e4c53b0d360cf41335951b16ab110b54b839a7d82304c926f314e84f957590c9aca6458d3619b6398d24adcb51335062a8e6e2d444c4556274889772ae8998cdc25e89a4cb5195e8559ec3598a8904da34f225e469ad2eb56495911b49292b52e49ba5a334accb4336aed398a32bd2ae1ce320b7a8d8b599bc453f4d)
(br 91
(packet 7 6 11 0x1219f84bd66633b26e0b15cdd5139885d92e9544c519520bbcde8a892c52eb9ac860a42732ecae9629ba5e77110ab11297aca3216b21649191928913f89ad6221466687fc65767319ab5066dde624452a3356a894687d92d1cd2f314642aeff4b9f62e66f114f87dcc47da24908a35c8950cd564eab54da5d634d)
(br 93
(packet 8 7 12 0x89866d253f4d2333108cd142253effa68c5a7e62d326a444a2cd58246489aac4859ad3a6919172ab1622aa9b2aacda695f9ab4c4e9369ac3e62770cd7d8226ab3ba3428e32559f69f608ab232558bd0914fcd5f76398c9c4d68a2e45c93b3fe327ba689922688c3c2ac954fc65821325592a9f2762769f4db4d0f98a9c5e93d11a669734dba8adabf3111aa4c468a53457e2666d2444ccda49ff8904b69313af92dabcbe6a0bbc851a3351917935b265e335634d5a9190955cc4449f0b3513bb5977af9590d71121f35abcc455e92465fe11253669195cd353e97)
(packet 7 7 10 0x4444c959abcd456d12ab844a5d3a25eacdde6ebd15b44a322253d08544ac6224d4b112e5f058d16be29d5f9ac3e6229e76b90bea2431512b198813f3739a5c56d3ba48b92ae57e6ebd98a266a0b544af444932136895ea7c2d5124b8a30f29f25e62b1acb345a9622f45ed353e15f98cd427b73558b92f5274d3b8992f4588b129a7ca4aee58a252eff))))
(br 153
(br 152
(packet 8 7 13 0x34c58b340d69734d3e43cd358d64ab8bf9b82feaa1cebf7514faaa6f8946835c9b4ad6451afc44b353e4dc9be3d3b26e0a95f9a69faad5d634d17a5b85e8b7aba6d7e56caed7cae93daad5d765d579152a28972ec5faa52a9b0a2a15a64ed6ecd58835eea35d9aa11622ae9f6b8b17fb4c15d4cd5dfebf62d0412da6959a7aed122b2bd4e8a7e3cafa1f3b13e1629f0399d4a611a934dafe835717a2bea7adc5491b575dcb6ea17625d6ea90ff5f8d7ac93b5ca74ac85dae4a94aac6aa555594ee4a1269f17eb75e4879a626ea35fe0c5d99a4b54619b5769d658b1d)
(packet 8 7 14 0xa2af52126a4b65f49146548a316ea95f97626b497f8771573baec6297a45c3bd5d26bf2ae55e42b766826546c56bd045ea424d42b3759acbe922f48e9febb25b45a08bf0bd5fa9ce612d90c74accf4476af410d71af2facd256a970b7d56921925898a3fd7666afc5269e4f94105db353f493bb4eae19abd2c45498abf9b8fb17a58cdcaba7b210ffaf9579ba7b4107fd0496b4cfb5d8c962d2512256276b154c742db57959554ee7b21027f03579e985605579bc2435d6aa0896cd425a6bc5a7c84a76b55dd252f4d16e27ab726e4d51daaafc9b8bf07fadd6ab1aac848ed06ae35cbf2de933f0975d8a4b4dae4247f84bd266a335455baed1a2ec5bb149e8bc8973e8cd50aee93354c897b5c4bdaea713528afb8483ad550966aed7ac1))
(br 158
(br 88
(packet 7 6 11 0x977f99b5b0b7668b7aecc42dd9a1a6b9334da62d3462a329887f99b5b0cdbdcc6822124256b75233310b55b9092d59b5519ac5a6a4c14f1a7574dcc68246469b369b032aa5ecc5a68879592252ebb04f9f5590b69babb4e633b0b57f96d429763ec213554dad52e1fed309784d667e314aa8b59b8604db553ec24181429b6aab9a693f11b4f23253ebabb13f43eee26c4f98b3babb4e6311)
(br 93
(packet 8 7 11 0xb54242c7277dd242c621f69a5de493bee922d4c11fe4869a58d7598c6416acda4a26828d2ae0d76924efba484a90a554eb579886292f5b26a62a06c12ae2fccd17e19b1cc6829914e26a1d65f492ae7fd047da434d448a4a1417285a4de4524a49a4d6b54bb249a921bb957242ffa0935226fb2ee15eaeb54b9572ae9f04bddd09aac869a3ec316ae7d09ad251b0910f468994aae58210f5bd3c8784dbee9f7704d56b2fa7d7e26444cbe9f4b85bbfc4bae5562aa256eb192f2b1a6458d32b946d5e6311)
(packet 8 8 11 0x131234b516ac10754b84fad58216a97132c12227f92f2dd726baa8a7a6413a99a7c44255335798afc87840d32956082aa9ba6d5c4f8e7113261232464cec9a88f4c6768d5cb4c2dcc18c88d0954cb05a6214a092e8d1561e5824bc456a25c3a8468d2975ac4592d705fb34bcb4e624b5820d71e682ab12653b4d9216a56e96b727643d7e27d6e4fc5bad469cece70929669bfc5bd462aca36988b1029f156895ab5e22c5)))
(packet 8 8 12 0xc7146d712634e7e4bc559022452644c51d656f2d44c7431c4b44854a4d5914624d5228caba4d9a899b8acadc28d6e09951adcfb1305aa2592132a35bb5e5b412b24dc959599ba263b090a7a8d6e44dae2268bafc39982b7156d7958a28565131d39afc558b751b5e6f1111d5b8526834b11d5b9770f0936394b5bcdd42444bb29c4e946bd14e1fe8533526b16989ba8c1ad4e0c73ea8c962227fd3cf6992c45d99a3343999a779b95d2c58e2447353a4c3347319a398cd44c7546b75f8bf1765f9521325bd24a6a829bc44fa2a5ae5d2964b42de27413e8a96ba24a694dbb851952d7a09598e9cd5731))))))
(br 127
(br 105
(br 100
(packet 7 7 9 0x25c1ed2f2f2e6a9913485ae554aad242e4bbc86ab4d97c7c25e4220f090a6c1d761d52f21aa89708daac868333282112afa68c58b8b527c8faadae14d9d82acd6893aabc9997618d122bcb14fa152f3d)
(br 88
(packet 7 6 11 0xec771565f283150f633442a4c7647c5f9eca6971694662a26a506675798dc48a88f9dc0ff4b8ab2d5640d154d9114f82652619b3d90d041c62a9f4bab49ea829a8992bf21988496d3418b84c9698ad044c52a1d5429f071a290927b219a8af28531a085de7b21c6a252e263414d49aa833383aeca0a124fc314b9abcc6664c62b1d)
(packet 8 7 11 0xb6d051d14b6bcc46b9318e9112224466213e9da4cd697152421773ba7cd79884fd2c90cee225dc5dd76aac866b1f18a35c3aa357655425d5ebb4f8891aebb292255329f0935da366a35c6b898ced768d22a45c9dc7cf29f8889094b4cb143146b448bc86b90a76894b8974edaebba0cf44745352ed7a48d7039aeca5b5e9aa198898c242653a4c466b0693559993514b4fcc426289a699c13b97a6c4da7d822244f8bad2ca29d98b5ca28a2c64add242ea516b8734fcc53a2df3126aa59ae8908ca54a61cc44b34769fa6a5e3e4bc3c942839696bcc428576142cd19ad714b9ac5d3e4d63b492625dcd7a6c662abd)))
(br 85
(br 158
(packet 7 6 12 0xb10af9a95788aec2d458c4686c925618a9fa68cb11139b15924444faee6923e18ac988c4d764245dc4481ac42c622c55ad2c1ae81cc455e633b888bb3242d5937713b55e269fa6c644a8d78a839b5d8a123150a4d6d124f83ea249764b155e162970918aabc586223256ec55a89597c3ea5c1a58a35eb62b65f4991124e2b6306280df2129dfcfa972fe88b5eaf1314d4c64e5ccb716a97abc0d7741)
(packet 8 9 12 0xd712644687272aa2c6228ecc424d7613139962b5a5cd42ef31a6825ebeb18892b24224c735fd563a14b89c441af690b7959ae5dc46273111195ac6324a5c462721a0b14536421af1398890c4c515622273b67c4488a264ee434d6494b0b149cec818989d4c990d36331f0a4d364e57e620bd4fcd4a19439ac444f84fd25439acc69627e3215b13131a5a64a19764d55ab114ba18bb50e6311063afeae2925f92773b18a913eaf52c24f36152734f922bfa1c9e8315))
(br 100
(packet 7 6 10 0x12f9089d266679f499ad4a10cf9ec7e269b14b8f8536961ce7a8f023553a5cf4e6a967b2c2fc97d4c15d2e22229e932b3dc4d8a25f03297138f94d29b41121bbb3caa8b7a583150a894b84962ebf39d4ca691f09ba68cd6e18b4d538b529b1f14d3e95ec54bc4e7a1ed570a6c850b490b14f61215e5350a3b90a5c11a216ae7ba6a0e44d4d091aa95b9ec852f4122e536ae163092aa47eb7214bd7e66bb)
(br 140
(packet 7 6 11 0x131b8cf44c6e31514b9894d9f9624459e17a57d274d8f9554c54d13d49963418ac0c2757a5362a222ad678cf4ac4fa0e8aa4d62cb14b98a762273109dd4e5e15598d4e971f16e4686794f315f931162cf4bcf6220b512a979ed4cbca4225d0a4be2a4bc9f89a6444e623344f96a5252e2e72f4e90e3e19b2f8aaf69a1214bd345a897a6cc42a74f4b84c6065c56aa958c5682bb)
(packet 8 7 12 0xa9c242ee634d0b133d9644c98c1d773519e212b74d8cf0b78f8cf569059609b5ba5433d2a7316e14d5bcc4cf33c4c5c89b848b989a5d771118a8a85d92b0eabb4b8cb08d66aeebf794484993188c541f47319aed524cc9e93e24d776908aa2d6e45596225310672c8be11e6f219f576a958d04658cb4f893cf656445072c6889cc4f622b15d9110a7cc63b1511114949af447572b18a84263a1cd26b567b2c4c4ba19625d268d099a4d4e6a888b5212266629d8e8af2124262e2225d4ca4d62bbaa82d73181cf4c50196a998c74ea24d33150a94c8b5cc4a9c56064c48bc55965e4b4a4c49c5c107bc9d4fa98aa45793120e5e571ab9ee264c5158181f4a26d21526995dac682bf)))))
(br 136
(br 103
(br 77
(packet 6 7 8 0x3041d4f21f7215db244a982ab0ab14ec9549836387bafd769312a404bd9684b4c6bb4756e40460e6f1d5fa8c5d92da79494f65e4b425d771998a3e1d4a7adc9fa971f12da7bddf713)
(br 107
(packet 7 7 12 0x4863a4756a4f4f74fd0c5388ac75522431d5ac0c4bd1e25e7554889bdc56e5e0c6758ead52ebb12a628850bf370e23e91d3c8d222b370850395491534a2e6ec532a7c4591522b499ba056aa3062a55461cd131494ee8689ad405faca873762a8d3e3ec0e697908175175905f34ad547374ee3aab)
(br 92
(packet 8 7 12 0x16b1d4b8c7b18b129e9707bc556a9f318f711d4bddce7430b5808b525f158ec0c80992548554c935cbc47c756a3249f09d2563aa912e5565e22a9fa4845a5e3ab57da4c6495a5891526e4ba4cbb937c1a028aad63a13a934fb2c047cdc971d5489744c9e8819a8ba4568689d244d59229ebe80a2b1d5aaaca7858ceca6a5632095a7c844f9821a6433b9688b9278c8909531d96a5556116992269f22a9309aa4cbe206b12422a69a6945a54588bcd7e5a855f87d0f60aa99227093ecd44989758819d3cc725cf6856492d2aa556932f18e1f52f1d26a26a930fa40a7c4f4bba4e9a690d2aaa031d459431051d9dd5c1534b34c556abb)
(packet 7 10 11 0x23abf13d648f64de3b8313e4ec7d89f55cde423244994eb509bd5d567da7e7b6322e4766e4de3e4756ea31579e8bf0bb97834a5d579ead52649c8eadd460fe2b52e3242dd2f1d32ad43f8b527d2eab2eea304d5635f7b9275585bbeca7895bc8f79dcb44ac652e24c4d52e7b0f79aa159224c466bb5b5aaee267d))))
(br 91
(br 138
(packet 6 8 9 0x16b63133550b53a8b54f818df7635dd4c4de5f1d13d9ba3aaf1462d65ed72be2064c66e7917a214d62c4fb555f8bf24caa955afcc41467958cddf6b9)
(br 128
(packet 7 6 11 0x9512aa31464a9370fb5b5aa24818a29e52d3ec9d8bd97d56a69714125d2620658cdebe206b18e8c106b55a4c4a8a6cdd63039dabc26efb1f64f54d969ac9f87d3ee9f754a88190a79156a9146548bf4ed0b4d1461cc2563aa33588d215269708d35b06aa1e43ca5c23aa34ba069515e0b164abd2647c9bbee9a8523a60a368ab90ab5d8b51ace64ec9b9f6958188914d96d4c608fb4ccbd46d7)
(br 123
(packet 6 6 9 0x10fb1cec27b53968cb21e32ea67324e76af0972b50f4a90f2bc97126fb2c64c4bd87a8e8ab915f0ea7d2858a049a69f56a12f2d12a4d97731b883d95357cd61699da5c023afa5e5a573eaed9313)
(br 143
(packet 7 7 11 0x3ee9a89262c72bc4ad121928955a5ca28a5cec64a133da68b514d95a546bd6e62bb2322eb0915719a982a61e54d56893c9cc5d8e62a5722ad5e538b9153989315da6ca69629593da9abdf69312e578fb848731f6b9989531f7095d858ae55387887d4daea328a4eca9cc418b4d9e8b0d3676c9a589f177314bdf713)
(br 158
(packet 8 7 12 0x11305cc3d0aa30894d851d550aaf21209740e629b2b8fb40c08f319d53649a5d5eb517e26d8243d4643c8f0a387b5c224d22aceac15aa9ca68a6a255644c6489b27eaa85232848cb22432cd229b19249b53640ca7c4d5e954b97551458e8a24eaa43ce70912f7d8aad36121f76312e7dd36629b084aad121475539b5d1a1f74d1493ea129707524a123ec119abc0d36972bcc56abb0894b92d049a5d12b59585592fadaed921762ec49a5d6a75098d2e767384853512282895daac28d820d2bb1cc39a82a344ad5ae22696a24a9c2450512ab1594481ad827584ad45d8559ace61129756e265140d23b3ed353f27656e428949b255ec5)
(packet 6 7 10 0x2251624d2eb528c1465f5a823a5f49a243aad52e55aec0e6ab5a90f112b52a6ab5d87da6f4d2a6ab142284b242a6546d717639858cdca9c75264dc2263b6f5194f085968972929395d7e26af))))))
(br 94
(packet 8 7 13 0x12e8ab4c23b1569a6c5d89712f1f262506b6aac55a6d745c8f810142a257eb522ebb1151159b99e5e8bb4d364544db4c405a73b5c8bb404809775b1ee17ec5ada5c26f55a2c542252e23e9b69ced5e931ae2d535608975c8d726ac12e71a214d713a4b8d7132978ed34aab0434e6e474d70eb27a9857aecd39ddbe022e50926e35da62ec6bb4cf626f092e52f3b0afaa8afa2959514898a3a2d2612c10d3a597210fabaec2c66ed34d897b4daf318f84ccbc97c743aabc69b5cb98aa7ca9889aedae16309057e3a735f8b48f5622748ecde128957835e4e44d64255131d11a4aae60229cb922626f4d58abc989132b8b91ae35d76951af13468734c469d2d134f81ec974fd34699733158cec2ee62515314b8b92be4e44daf538f91d35c35e622fe92892e62aab)
(br 159
(packet 6 6 7 0x13d40c9eb4c698c7808d39e91f9da4c63825e272728b3d2b828a5757cdc60d629d83898ab18ec06beab)
(br 166
(packet 8 7 12 0x1371a6578bb1858a35c2ecc6695150a47d3d0c557b5ca2bdcf60a2bdd0a5c85fa4ca1226993eaec58b4d2e2bc62aec6bb4c3dd7644da67b0ab9267d0f61ecfa9d2e57605342ac5a6979da7c44c51626af8f9132c41ce127b3a9132c427e773d07d58857cee7a895a84fa3e9717e939212271f0dab14babc5489f4b913a9b5d8aab1562c4f7318cb13b4f86b2e4c6bba185d9739dd547b8f75aae41ee851f576af4993b18a26a750733ad56133d6987b8c0d067a24e4e126f71ee5067b3b3e901a2abc2acb534e7ad71ee1a6934296a14b5dbdc5256b3d9dae51317)
(packet 7 8 11 0x3365bd3f3b28a1ed8aaf32c2aa4de8a145a1bde76455792f6bc04539a634cbb4985ab2c5caec2e57628a850bf42aed5e938b92747449cae29cf74512724e57578c0abdaec50a7898b193853d7e3ab5558d315f18a4496b13132b95da4ca79ee3dd5e2be8618a5c88957aed27170ae23b2144ebe27aaf16309163278baad2f5b))))))
(br 139
(br 103
(packet 8 9 13 0xb99bd345c93735e9a35c85172b564cf45f8bd6bc9424e5e50d2f4ed927d85beb2a34ee6f1d143a6a7632428d5664cb5ae2869dcdc5d99250ca1ccd97551559b93760d260b7aacdd4630eb799cb63b2125a0ab5aa4a27cab0bb39a3ee32d648a34b465ec697d566a22abb2f45569a28a8d53455ad65ac91924f67624f3d16346afd3e1769397cd572152732a64d696214bd25f357daeca989ed4c9a9dce6ab046ad66aa36b826eb693136628aaa456a16a2d4c549cb6b7211352f32d26a16ab796a2a7d1639abece61614bb2c4ca5a4bd2d7daed26bf24e9a92f4d8972f4b1c566e35c558915f97c5a88962ade5aa38ed249a88eccd6e4f49a8a99d67a04b9d5373d99b2c24e35a4cbfcce7b3b6493d1559da6aa99cc35e6a5ba8e964ec469218ea4c8e87d4b85f9ce66cb18a35d1a5e8bd5ba8e6f09)
(br 100
(br 131
(packet 6 6 8 0x5fa4284abc4863abb05d8af58857ac55790d56133326e9d8cb4de425c9252e42aa62c7526bf2661ccd39bc855f01)
(packet 8 10 14 0x484398bf26afb49abca285faee3a57e4235e933324e9d8b918a34daf3b90cf417ebba2c041cc202389cd56d707bd251d47b2d6a1ee23ab5559cc9388eb145150a93c05f693578b11269125ab909aa869327292588c518a915f92d18a5bd7e431d5dd6ca2857e8735578a2ae5962fca1cecaac8602286b51495c893172cb5aa3443e125cc60eaf439dcd67a48448686af1215cb2c5161212fa2c250a2158b01058842a4c7b8d69f3e8a1ad4d33b5793b10165d54a4ad57232c579960e68d49d5415e93aaa140ab35d5526b584cf45c93d0b8d5eaab99d94527c4986b4faec4fb2d5e2ec968855a98d3733a691d3144863a13709282af0af999ac57893aaafe0212da2ae5277bb2c969ee18af7578f70f7939275798e860a18e8855a98e6618a8908957ac42bcaebf49aeeb697))
(br 128
(packet 7 7 9 0xcd29212f5bae6d34f27619ad34dd4360c942369a2dab5a4849c5ba8e5efb2c6605254696b37ac91525e4dc4b9959b492869b84cd6e61a68c0cde0f59aac749282de2abf22acd24862a5c146bb8ec1c93866d8c1cd6f8d0ab93dd693154888aabc8ab5ed341)
(packet 8 8 13 0x15524af71aec52c649cbac76ab150a2849a5d7689578b715f45143579af258ada46b816e933c8b748a5e3a50ca1c95ee63c15e9749cdc34d770799d64578af44848a4c2bd26898e89b35c5ca5e25e822769725e2c6bb66b045797f074fcd6660e62e5269d15ec526653526892832514d3a8af4e8a1aed8224c66927a0b2ca194d49aed13357b893b345c89b66cac3dd7249d9a9f0b52859a2c6fba28a32c6fb93cd42fcd705faae6a28546196f72c6bf49a464e10249c9c1bcb55d81bcb534aed462ed276366d040a349cdec60a348a84afaae56d57b9ac693c18646aa24e6e9b093b9865a4e6e6f0e63ed121227322542102163399a46aa1c2cd59b1d8ad244deb223b4549833692adc3cb6849ad69a30643eb297a2cde6709))))
(br 103
(br 125
(packet 7 8 10 0x89ccc81b1c0bb5bc4e92525218095319681c566232c16eb52da135399d3ca9a8a26e9205ca5d262e49381de69e30f2d998d7135968630c6d75eaec5ce9e0b94bd356e93adcbc5497790852603591359699721a18255965ad641cd9721998732dc9725a13c2e52f7760e4297aa52737)
(br 150
(packet 8 8 13 0x534628a3196bb97718e4be0d265dc4de0d4779aacdc5dc9ba2d92226556ee931724ccd6f34305f9562656ec516e48913314d2b5bc93709762d3eb33116a35cc76296f12748aecc50deb192fab95757c4be4f3548ad6f3491ae19289aaf5fa19630975c8593989751d7e6e24c54cdc54adcbe8c5498c50864da556e9717e33a6e2fca34b8a95b8d71121128db0aa454e9ebbacad6633311a17ea94a96a0d24cde44b8b53164297d2463a6c5a97eb9499552d5370a9aa881aa52ab9014777aac866e25ca340e5f7925f495b8c52072f08daa9ae62c859301)
(packet 8 8 15 0x48497a6b4904bb2e8684ccc9793b398bb12facad57301097ab9331525ac05960b581c065e4fc97d2425e66cb40e421cc4d6aebb04ccc450ebf215d82653a7d13a1162fa74c548a8c24f3f51ad69293127488915baf409749dc535ab898d3c80c9ea626a7340413a73abccebecb1492e6624fc5667e97a4603035fd540b7d7687219d8bf18b2149852592bf0bf99d641cc6f4ac841a52258899a5c166ae526c7835f839e0c25ebf3390ad5961178307d0d2c55fa440b545c2515838ad2352ecb01a523594257e17e735baf54737)))
(packet 8 8 11 0x4bb4c5d82faed2e425229315e2ef2d4bc7dc8576b72264b439c247d9135b85b92d2eafaf893d64a4c4ea6ab2ae55d262c2aad7c629535e9130c5bca26bf415b9552833b9f89bc24424f75527644d215b8358cb3ea4d2eb51f690b169b3317641d9625c4bc1d4d5b8b918a639819babc9392581d4d560aaabe0f610979f8ab20e9f57d067609d15ec555d7c4feaa49537535f85a98a9340c9f95522d6a2bd8a16b5504b9e55ec55bd7c5358b3b908adaec5b94918b4d5da4c2deaaa6c0e5f01))))))
(br 128
(br 142
(br 105
(br 121
(packet 8 7 11 0x38b3427d9a1d41aeaecdbfd144084eae5095ea544244b546cda7825b5b559274f6392d25a4b6b74528a9682065a9f66b145e8a79dcff66d56ae24aa317a2f67a5f9cc49aa418a9f2185f19d262ae932aabdacb366e1f4fb1f6cd0bf09f49ac4bd66d54588b16685897acdaa9d44f866af6b2425fe954bd34ac99a336be12ecd4445a84bac59b416b848d1449b358a312a48b188ad452559136b15ad152112e524524ca62a4cee07725d26b9147495eb36ab3f)
(packet 8 8 12 0x2d42beb955c5425546849373360e2ab3d1093aa82a4a04586822e4cdaaa4e2b172065a9078493f0bd4a92f099e9031f70928a41e12c520eb55882fb1462a0f1727f3b90b2455596025d9b5583ac6ae2d6326a62eb29add564e2d5150b583a2abf1558ab368256d4d282a6d5c669558aaf66657549133551ae326ab7515a524e2292526aa8f5eb340e6c5a48c90ee99aac867e1af150bd5152e4ccbd8abec4c8f62f52e212b517b338ad567aff))
(br 102
(br 125
(packet 7 8 10 0x1815185aa24e3591558aa9b49286294b7578b707347af5764f5454543992735a959624e4b97abb06715b33d0e4ecb15e266af28b4d44a2a45c8bd242d612bd4badd26ff25a4992f1121dc349c497d254b2d16a16e6716ea3528b52ea494baf6b631449a940ca16ea331cd2a5a4cb42fcbb05b212494aa5e664b42ed2e9522e2056ea551af69af3)
(packet 8 7 12 0x16f4510217734a826b5ba54177572deaa15594add2b4d093638695ba9454832d2f2b0ff4bd76b616e5ebcd0b9f85c89365bfe2a2f4498a516144844b5d2f49adbce5a20e5e84da9492a256f0b15513f8496144b5d7a23c47a9444add26f39bad42d438848d6c6aa5799290a585adc55e8aa6bce8210b4992d51adc548a9ab8519dc2354639a4c2fb4f2be73b08a9a6cb54af36281a41a6ae7349b2c4989340c9ba06a385adc1d4655c881965360733aa6c972ae4ba4d965242469381127750f694c2d46bd2522f67a24ce217224c5e9d56e730f23a92a0f2b91aa7c24d46604255ff574f9ee9a3035917a49ade7e023ccd2e7b11a2f5369d07307334a3546c50774087722e524ca154b8847a69ceae69469ac1b4e61b445c4b22e47519ccd29352bceaabf))
(br 99
(br 90
(packet 7 6 10 0x4bc1d4b2bf19624dfeb11fec904d92f5b456be1f6cb12624e235f3aadc40d6e24d6240c81a9483b2c8190364ab642ab25a564295562c57677a1848adcb1090d7d6eab8182e9f440e5e8f49b3c33c22e6f3f19e5596e2233e061743ea8240a4488ae42c51e968484eab908e40cb3090eaa9aaa9526f3)
(packet 8 8 12 0x133266fb095678cf4bc26c7b67a556e4544b458c54fa5045bcb5234355847a6c1f686ab64840e9f210cf81a5b75206444ff15b3aadd2e5dd030b79695f81a559f4514158c55f6ad0a3678f322a3fd2eb70b145b3df615eb15f903049d74baa915228d5ebf0af2b467a065d84d64556923ee07212432d55b140d6a3678a3798a49498aa42ff28a90a221534f4865af309098cf345b3df640c81c244dd22065a4cde1249d410974890b54cb6eaa328a40e5615f67d266e2069129e2645197ca68cfaf84cde6eeb71eaa65b21558cb01dca98b31565d5526ff206155559d552f35f888a6c15f21a1aac485569313617c1365d3f8ab4ec853215f90aad2f3dc0d92a5))
(br 129
(br 90
(packet 7 6 13 0x12119651a435916f45147410b7d656e0e2f312eb7326aa16f8b1e664d545e98b1926be0e9216ebfaad76833f13d2ab2f5bc54286ab90c1ca487d5b8951ad2e1466b1467119627e9d9cd6e212b7aca444b8cb84839a5cb2a5045c9c9765ae4276d75b8458b94bcbd96c9aa85bcac2b69e5dd6f2f7d86b91e6b2e22e6c25292b64d14bc851326434312256d265acf)
(packet 8 6 13 0x2ac8aadc16f5f8489920eab5f815a7962add3b90b242fe9a9fc2c50c3c8479a4b9678b92874f55d165a242122b7a2b3df6122951f7095e84267ec927e212c9a7a5c84a4307628b71f62dd2d56b3e2abb1460cf628a33cc1cd9e28d1a590a36589dc1c97bf89dd5de66b52d557e4bd0b0b717e5ba969af324212b615c8bf1269962865a9f2f1332105bd342ca6642ab1272dc7f5594f51afd4acf9691512b9084b6437735e9e5dc2fade5ecf7d943494abd349dd542dcf72d0974eebe2dd7e53c9b196a597d14b08cfa29071aecf628aab2c65974af943aa8bf26e929952c8592a9))
(packet 8 7 14 0xb1162cf0b52c6ab7f8bd2fe674112f5b8bf4bd9f2d17a33d7e5247fc9c5eccd6258c990ff4e8b554e2493d267afb1963cd8a41c1252abd5559222ac515acb097998c95baf5f612651c2c5e899bfeaabf2be28ab7a1a66fb0bf4e95a18448556972b22feab076292122f33116b1126bf52b255e121b0d1424d7607d67add2f590b74ed564ec4badd2655c4ccbb210cf5d97954ac5964fc2de2eff196518a300e5227365a9526cf0494bbcd7f55055a956e6790b578f320e2b52e8aadc2b53b9092149c977987324aa551b3d260f36bd857b370b77f82248aa042dd121aca38a9267b615e92f22a25ecf12e7d49adc4f5ff2765897b3c4dc4bd6497a6ea535c9b9cd9f61a4bed6b09)))))
(br 138
(br 136
(packet 8 7 13 0x2fd26f71a634e6e97b5c558d35c85a94b493ac9c5ea5a1f679273550c7af825d4b7997cb4a597925b5597ad52716a2d45aab6be3ecb536d1572294ab0d214ab597cb41164bd3e065a686fb6bb3c12f2d3ec96b05464bc3dea651bed8e2834f4dc7bd7caf8fb56ae68a176a32ac448a0cf52f3ead5aeb712e15b27b19436393d079318a29cd762834355d2d6a5042f553aacbd7e1539e89358ce5f622e27cbd9e88bad22e58e9d06062f55a9cf4bb9552ae2e63d2d63390559493aac68a0eaada0c9da6ff)
(packet 8 9 13 0x176b1051d5582a50fb668cd554698d35cda69e2fc4dd3d3eb4c5b97e1af3769da6123ec112b55d8fb5b8b9286aace546cd1a63ec9cb4d722e428efa448a369ce59b4f16969866a8d4a3345cd8419b735fd8c33572336929114b6949c9e82bd0d3929491f641da7759985aaab339e89eaac4ce7afb13331d26bf27ad313d55897b2d7e1536684998f495fccdf6a519a05d8cd24d6f534bccdf61af3d2a7391694bcbe324f42d33d3fce41fe2e3045a71f4f4b9095a53f3369af69a16e7d1f6069699e556ad1565f5a61f56a2be7a08b7d9561f41b526fb5d8690ea7d699c55a1f7330fa7d8cb3ee2e931ae8b865c5d264bb4d9ab12322fc5fa1449aa69a24c525224945aa4d52cb66a9682ff))
(br 146
(br 127
(packet 8 7 11 0x2ae5a43cd270999d342eccd3ce760bb83cee672911f568af29b215284ee0ebb13ab514d908bb16ef358d7e12c914d9e93f14d46d7c2a76dafb2d9a3cf162f42f4a6b2ea64fc9fd3526cdaa94d0bb9e99abd1e73b6bc645f8cb0b19faec498f39fad4bf66d0454c9f5e9450c1a9af4668cdc48c72d2d758ca424d9b419f89fb243351a514a2a7266d55632917f418385eb146bcf43258b210aba3caf1129f5eb369ad3)
(br 133
(packet 8 7 11 0x2fcac8bf0bf2baded2b5107a59075592a5fb040d6ab5b82d56f3781abc19e8b64852b1d5619ebb0734db057a32458d64c1103b4858c0e821e74b0fe45c0eb2a55ab5c1933d94851cdd3dac8c70c7accdca589ec3e523173726f3daca3ed240d3d4a49eaf58216b4b29655c4a696bd6bcf4aa94e40c81d2eaf3b27651cdd9e18f1f4644dc9eb5ed206bda55f375597ebda6c248c9295e9192765aac45d86b51af60e32cbd2ae83adc2c4dad7051a0e8d5b9295e894add8abfa688b32c2766faa92987adc3ceb2b51295196f2e74f0a3b7921a79ae9a252f362afd4acd)
(packet 8 7 12 0x1cd5671a9b0464b5c0c19dc0d8a2b4bb31d9309051a957e2956a32c83b4d9229447d64c92521574328d53acb043055e0e6c16b860aac3052ab514683b4d233928210751d8c24d1a89c090794869d6469c1e72cd5ec5c69858cdcbf6689baf426f095eb5c1461944f9e563599b8c75fb34f63344ee97292422f6122f449b4d9b4d2966b85a9371aed358dac8fadd9b419f85ab5c948ad2ec58ad67632439ad57b09678aca7c2154eb11565f85a6b2b15ac0c2ad2da685fd3562c72b218e4fc84d3cd74d1292a69ac55fb354af3)))
(br 150
(br 136
(packet 8 7 12 0x97304819037bb242dd0a19ea39784f946cf7bb5c3dd922774d0abbc8ca216a32fcd3296084ba4cab116a31569dbcc1ed2a3f9eec954a9412ec957867bdc2769f678f70f3add0593956b84b8505ee9764abe8a23497049cbcafa7cbacf5c93d0f7a292f9dda45792f506ea89182b92764ede628d0b05197bbbda4cb2f67aa431cd6276cb7bb254ab506784ba8d6e857b92934c54d834f1765a92960a542d59ef71772f6b85cd4d2f93885927030af64835cfe550b4abcae7d4baec3152ed315e528315eea5a6a747b99e46497865b25ef6952ad435d362ab1917681cbcd6264a54ab0676bd)
(packet 8 7 13 0x48aec256aa29a9752b0417f03498a99ccc725e55946c1528a325e51b05aec509b2329314d8c8b59cadd7a03351ac59492f0b54db357ab719a55897da682a514d5b84a822682b75aa6d7a052ad57a9b6494d1cd57636b8bf107156d74aaec52b046099207355b054a17ebd20ec957b148c9795a49edc59241e82b51079484dd170321e5a9cd4a20f5515ebf2d57acd9dc2c4990b5b839a5c4bafc484e6b7608cf17b410c794a964e1a6c9097b0652156a9a6a944ed2a0a597d3582bd1199e94b42d2f648bd3245e99297a0ad5ae2fc5e68a5169a972722569a0a92da552eb718253415b137772bd5e8a8d4bca4a0851a9e85a689753672bd0c701a4f74f51afc4bc0f6c597afe9f49a69772dc73012757a7d365ebf94a959af3))
(br 158
(packet 8 8 11 0x25238b2c2fd4a5050abad6c254699554aa36b2c10a0ccca0dd52a1f7595054a2678118339aad342fe524cc4ee670f146bf075acad54a267550cb51c3c84a7224ad56202456f193dd5429b4f3d92952afca0ad57b0b16a0abd6eab1915558b4e520a95ab2c99a535ba085fca44feaa23469a735599af4242bf658a0a145bc2424f13217da969aff28229abd24f416994104fccd7a95026d1339aca82b56b8215625ea5ca5094bfc25d0a932f73b588998494ba4c0ffb7cce9b395eb4c3065226f5914dabca4acccd4a2545186b4b88536ae57abfaa8a096ab10c12fc35ade9aa504ad5702234b5a48b511b4d84af5f6f3)
(packet 7 8 11 0x47c46b2e5719176535261a73f5891f0ea1c5260bfa99ac9348b2d4a54cb1a4c7dccca99a6b19cd04488b7a68b14b85558ea55f83babc4e8c5568ad9dcf69769ca49d8b0a256a2c4c725ebf52858d669a11f4bb4c2bf5b8f8bbc7d2eb717b25e8247e9ab19c9551129fa9b410814d865498abd551f4bb4e52f3))))))
(br 142
(br 125
(br 103
(packet 7 7 12 0x12f0a9cf52f4f2666b8b706ba3cb79e8d758ccc126ee53e5e4a53d5bd157a53d6f266a2cbc65ac435cca4bc3ccf5033ac855abb2669789e8935fb2e9e2b72f14ab1bb93317b5312e4695679d3c799335dcbdae197332a654ede9788b25cf324219d220d6973ea4e9f3d5b888bcc5b92e1e67f1e679a7a4c739bad479a224ad4f8195b4ce42c7)
(br 138
(packet 6 8 9 0x1ae9baac09bbcad67a5d6beb70c7aea9226755ba850e4ecb2dd7e534a4cd424d6f3916e2dd7b33669330bba9d3c5addc5a9335eb5c5a9262a6bd99adc555225ac9e7aff)
(packet 8 9 12 0x12723a4c5eabc5ea5c57adc34de6b10c75598331c9eb4dfe1437fb2d033594329e65a5d272922225caf4a8c916e79d554a2dcc926e2f4974abcd6a24e2dc19d6f737fad4a7853e43554a8a997724af4a997aff5aa5d7616eaf287030a7c85fe9705dd7cb9d3e8abd097a9e934b851686ff5794363a96521712ea5adb45dadc2dde7375ee3c7f95f4f464e1457d552a3cc6387fabeaa9d52e06674d26e9792f9e92955463a5434e5e4f64e63a959218e9d05867b7319a2ad6ad74789e8b5c8c9d96890759e9753033daa8a1b2d8ea518a34c69aed1e4a466abc978bb2c66b9d67b11163c8af55a977f8c7155588c718eab0c5a4862ce69ea34482d5632f4bb5c5a8c5698c518ad388cdde75b)))
(br 155
(br 133
(packet 8 7 12 0x28c5195715276bf24a5de9a137575dcc226c2ad4acb5492531673590c99e89eadc29562c92fd264fcbf16ea114a09fabc5706ab51abc5cd4d093a4dac63edb5b0935899e8884aa2488a8ce7599c85297958d3414b4d44563552f24fe922af25a6879dbc14777c193f5c6df11aad641cd4624d221af6b29b73abcf5524cc33a8c9fa92446aa28e9abf2d65acbcdcd265ac33caf45e0d473d8aad431d4224ca16584488950b2d4616a932845aac22fd42a35e85ecfc518a349afc55451d36ae27b578aad56e27eb713b4993f2f56e6bad462afca687b4f84d99ca35f8459275763a85e6cd)
(br 103
(packet 8 8 12 0xad916f32b62c4588633e8dead31542a30793b88f15b21498296aabf07f4565e0e63fc542584b29b152ca5d7e930961552cafce733659551cc54cbc2a58e4f48e7912ebf0e6548a9588d716a2de653c49d5c1628f8898304b45aa462a5cfa39850a5e2f5b2e655caba3d52224349f418a4b3eadd2e4e42f48f250c535ee6b739cf438845cf51e2c4161bd92d53116b88f2dce6444b98aad8eef3d2be5e6ae5b49ade6c72f06bd254235d17833ec5546b5)
(packet 8 7 12 0x478935faac23ca3558616b34529f2f69af463945063a86b33917f1144851a4c33488afce6d331d4af32221e75947957a68a316af30f613b69b2424da6f3529f6aa12ed3097698929575912f115abcdae0f38897ad301cd26bf16f398b749ad5e73f17a28e2e2d466afc39b4de75b62cf42be24eb6cb2c22db5914781a6af62e272d316fc5d345f835d434d928c5535a781066cf67e534c0cfc3369a5b458dc67e93aad5de73312f498afaac5165ed30d797897a4d6eb50616d739a4869cf69a2acd32845346a34e7ab5b0c5d7b15)))
(br 135
(packet 7 8 11 0x56465aa5350cbaa8d3a98d308f2aaa385b2eaf3d06bc2c32eb25ecce86088b25aeab14a50d96176c9176ad5ec5c2ef115e8a3181ba8cd556aecb52c2c5657a1777788bce7b5b27a4f543648518c95dcf5335b96d524c38abcd57a2f45aadc2af355e9eee343859330b5adcc785d24669765dcaadcd6f3d79cfc2a69fd665307)
(br 170
(br 100
(packet 8 7 11 0x42c2ea06c528a2ed9628b4381ca42bcfa10354aac57b2e520ab3dabc83aed8abf12b49888cfe16181aba2ecb99933050f035b3dc44698d38b869d6d5624d9ead62856ccf56d144688bb2d4a23452a2c54a555b4394c844455e515a618ea16788ba7f438594f1a75711752b2c578abab9974317b83cee5248495de53b27e2eccba1e0666b101ccdb3b4a8cf01e5767d498444ae2d1455e970978881ec9255a5d5e9d6281567d4eb2c12777a2a4e2a4589960d717499b6fa14e2c5266d9db4d4a0e6ab11749d96a515616eab8881ad6e7311ebb4989d0930ce8f8b85e4d673abaa52765b3c3489388858abc388b1368ad18a733ec4456a4d562ec3993a6b65a5d6b3d)
(packet 8 11 13 0x15b290a7aecc54ba2b3d28a53c33643579e893a2f3d8a8444923027533466a34e33d27a4f6232162a948b8adbc854f033dad87b27a718a9574d60eb11622c59a13f5b14228562cd4b92b277330bbc8503a2a772914e8183d1b458b341d4d61f562b549cf54af308ac5d964ec126cd22315a793b5be7f0b5b85d95793a4c5594a1a62af2949a360e7b04a4fab18a840b4c1de062ace69d077638b519b2939a4d4acb1964989345d6ab77f888a74b1066d5e7a4ae92a526622f4f1794ed6a29452a759b579ed345285d92eb55889db1c3996ea5628cd2e6b79ecfde6146c51464884b9c435c953bbfa9458aec81915256935b81f455e7a735ba4de60e622a12c919e9cd4a970d258a2c3fa661749106b399a67a0e6a58aa4d96445152744953aa508d38849974fa4cd6e55e4a7351ad59ebf))
(packet 8 9 12 0x31c7fa5d0703da869b330a2d3e0e0b12368b077fca45254225c58a8407da7a4d42a38b93529abd273497fc549793527307498af0a2c848f4b83da42a183aec4e60ed36296119e3d93f62c94c082fd2e9365d0e662fc2c297514915d849b4c63d0d5a952b20a755d66862b3432562bc8b18f4da1dd6f22df43065a4e8775b0a940f63ec855a50d5dbc8bf28785b0b145b8af2956229452d0c4fe0ec55fc9652c9)))))
(br 138
(br 136
(br 105
(packet 7 7 9 0xad117a5cf48b855d6dae22f555a89e93dc8d555ab113122f3daa8b156a94a288bd7c93d4e920a31e6fb539e8a9d24a992b526bf1712fadb5cb6153baa73492a65f6973da683f89b2b5262c2a59fc9ea4d3f172726bcbe6ebd)
(br 125
(packet 7 7 11 0x57aec1cea6ab0a78b1a98b1bba4d76157436b8b163bfc25d3e8182f4eb45163bbad45497a40d6ad70bbd15761cc4fb5d6a799e89f5f8b5d3cc729ed758b3c8193d0a6dbd77a1a4dfe28c28cc5a5ddc2d4c53e8c756ac6be4e4136b50fabb31d2c0f3630bbb1a3eaba2807d25d777731d8c2acc6534bcd55276f5acf6a6b7)
(br 155
(packet 8 7 13 0x2b4d71aeaf0b14e56e1ed9f4b095a6d9e0c756adc2b546cfb697b2f0974984995e164bdae04bd3e5e931022e87d13dabcbdae27a8b4fa8d9e11e7511647b2c2df0b3aa6c9c89b97a4c3160617a5e69b3d49a548592f6b8934fa8d6e0afac72f3ece43e9af6918d958a36bd241461f6c739becf442d262dc4e8fa9f067e0e9ad751d5562b512f818a6d0d3ebf2d61827328d5f0cb51b3d3e2b4d704dadc5babe962c35535e7b4d8594315e2bd469f2b451b5d62ab)
(packet 8 8 11 0x45c22eb13aaac45c97589172c65364e4b9f48593e42c49ee29fa49cd7abb216217493c8bba2c97962978185d8974f9cc4c6e24bc27e7b774b89ccf62e525555364e7d51b3cbba9a2ac1d8fa2be494daeea610b559f40fab13aa6c4593d5895a638196316fc499726361be836aaef3530fa14d3ac2d5a27d7a79399632c7795c4534fa29a7d38aec5e8fa9f51adc4f8afa7c678b797c0e562c43d89d6782b8c72ea4d62bb15fa1a7eaabf))))
(br 127
(packet 8 8 12 0x7d99a4e4b0b0b31a5d4c24c9eb4cb8c652a29c4cda693668fb32c6589749afc9983fabd33aab4d3e50d2f1395acf49e933b893d9c89ea5f696bb4c99a9654e925a4a9ad42eea7639ebec2e6bb52e7e52e722b6abe246ba4f699e8499a66d97c657b4d0b1a7ce62635311765d0d6a5242be7aab0af4f8c74f55aa52d235e862eebba9824d0a970bbb1c9d3ebd29231cd7a185dd6c5da5d26b17d885d2455d5c13ebd33d9614ebd5d85697acb2ece753176bb97353953838b107158aed8e5cd63aba4e321434b149a5927ad95b56a9419d263f86bcf50a2b73913e852dac49c8b4a935b6b95320f5b2a73d19b49a6af5a7350c7858ab1454ceaab15d87b2fc2be86266bb49ac5f619a97a9466a5ebd29631ebd20ecba788515b73aaac5a729)
(br 133
(packet 8 8 12 0x14f4fccc19e66a5286a7ca44a6062f4b729317518928bd9c89fce55f4d146147435796328c6bd5e93355ad2c40ccd0cb51b3c4f67233440d6eb52adaebd00cea3b6a86725ed33156af2675715f49aa90316e2de06b52adaeb1a685a8af4fa8c58b5e6b372964bd550af2b6ae2ad37a485ceab3d2e6286c72f498d70b56bcdc35e7b3981ac4978abcf4b1ae6c5ad51e58c36ce5422e73d0b54dc0daebda685f89b51a846597e176c716a2bd8e3f15aab499490ab56d5d46b113e33d422ad310e6a1538a39b9336baf66b19)
(packet 7 8 10 0x83aed2f05eaeca98ad6397b4f898c710a5e8d731d3abb58bec2ed6213ea309cb2e7a292a39aad69628c51a7c35d46b10a1b186ba8c2c693635acd66e4ac4e67a2929f9a8a4aec588b1c7ce546b516f2c6922c66bad6d24f4d7a6cdc12b4996d424aca28428ad4dac6935f9a8a125e2c6922ac58a6cb0a7e7ad7a6b4d7b17))))
(br 146
(br 133
(br 155
(packet 7 7 10 0x2af6117f5d18a11ec5988c5678cfb8b2415f6f4eeaa3cca3146afa58c194ba1da6af3517d2ab3b19250e1eab13d5a82acef0331eeef35281cd6acb18e2d676f31965c63ea367d6428d4a2d4af9a8b114639af42fc895e962cdb88cf19aacac42acf623ea367dc55a23e8d2af3316e29e7b58c0dae26cb98678f6a1b7cec3695d52c0c5ae662df71316b985ba2607695aaf5e74d)
(packet 8 9 11 0x2ec40c81ab58ea513358b3c668a52773116266d34a6894d359ab7a7afc4ec9de86b2276f328e5215f0309db3eb24f53117b85a6ad63e2d34d17a40d9ed710367b26af4b073a68cf4d53d2ab73a99595344ceb21e76fa6adc9d899d659ea6d544f481a67596797b40e9ad7a78638aaaad5f3517b6906baf66ac12769e89dac6e24f4588a151ab6b24cc19ce6a39ab3c5c6aa142526aaad156d79a8b1a06d79ed36af1912a5198e1521471facadc63cd6ee1d499ca44d5699e99a286b751af58235ca4855b5d7b4311fa5ca6630f))
(packet 8 8 13 0x8d48d545684dadd7626d8ec9127192cf6292705a53f4b93867cee6ec514967b5e6a0b567c9c9b8d32d4da4dc539b434e9eb18182d69f19a4b5e9a5242debe2634f5bc1cd7e69e066e556934d14d5fabe13fcbd7d6e0575fd3c9a9635f63cee6653c63cfcbb9af030c95b866d558e9fcee52f319e33de62ec9da693b063df67619f7d5dd7d9217b07090da66ac518e2f6622f4aacd60eb169844a434d099abf4d90b263e4d54d1579a879ddcc4dce9a15367cd454d9e19ebda7d35af199e8b118e1cd768d29acd045976bf468af142ad58b246393b27b4f2764f69e24cababe6d1a31c64cc4aba9f0758b4e52ff))
(br 154
(br 94
(br 133
(packet 7 7 11 0x16a57b5c5db145a98b3116a578b55d8b1afd47430d72c64e54635de7170ab6bd5d6b492d25d6a655c6bb06da55ca19695757ea509b6b86ba36d2c19e81fe2ec1a496f0d7a1d7450daf4b98c3c479821cc79d2d9e28cbb126518e6a121f31538ab182cd21e5d99f3318297bcdaf19073558cd15ec94984a8a14db5c1ae9b4294b39ad42d5365fb35e64c457b34ab8c1d2d7f0f29267bcd4737)
(br 148
(packet 6 7 9 0x1af4315634eeb3d0d3588fb34dfe1470f34e2e67e3c9889728df62eeff263173edae44e734d051c5e1e3fc126977f8b167aedf69d0d38b842aec14313679eeee14e44caeab33ea6c9)
(br 158
(packet 8 8 12 0xcb19e57ad4579316585aa5d7719049a156a4fd760ad49aeeee2ec5ceb69393899a5c85334b489d2d6a64fe66bb6bbec25e9ad31ae34cb49a6c92d25a5a72ba58d3182d79b9430a55697760d6465852a7546315a75787c5c538bb2d52e17697568bb60893aec998a73aa2430692b5a689b87593dac9bd8c133b6b5e9a35ed36f05ab5d4e62d5d3e266b51765aa141d4855ab3c99b043166e35eae33462cdc336ea6b8ab62d5ce67b09bd36de33c33d0ac5a5937ad842dd45a99ad710ac5aba7f120bbb4a935b1a60d32d4d6d74b8fb5ddf46b8b1b5d6a698fb5d9d45db365ef315b6284dd3ef326f63518d31a6f309f57b24678d362cdeae2b656e5e09f67cc697750b1a5e6e2c458e6efb3ad256a3cc69862b4e2e1a73179d5c698bb79d746b8d72b8c14fd4e1f11)
(packet 7 8 12 0x8f2fc2153a4bcff4b88ba269741c88cc592bb2ae4bc294e6f39b9131aef364b4c1229d51825d42f3097799d63225c48d2d191226bbed7625c46a5ef30e649b2c3cd3e0f34b9ac48a765e2162644c899f562bb0732c69650a8d6acf0b12ec5f9629fa494928612f5ba4b5df655c60a5e515574ec6443d4dba89735c8cd5d3e5a48cd5e5f497980d7c5d3563492875f065d7e8614763a4c3e2f33))))
(br 102
(packet 7 7 10 0xc728c518d79bad46393b146a13dc644c498c5d470f149998973ed262142b66690a5c4852f076985fd5463bec5aa521271985b2c6289711ec5090d54929356b4d4aff17e2d4bf85887887c5e67495d8a4a735b17e266d35dd34155a690b495da5c6990b146c55f818b3369d2576c14681ec3d8e7374fb145ab1c2769d1f613a9f0e2349ceaa9399839b04a304f518ab9dce69362afd4af3)
(br 103
(packet 7 8 9 0x79c2c4583eab556fb08b7989f122a15189d1f451a94399221473779a357ec1058a8d0a28d5a10b571462167b11208f310a2b48546a4d221114fbcc27e26ab2ae3289f2c622a304592f2f64828cb2972773946a4cfa24c215263cd160a39bc2e9242c9bbce768d051d2efa568a5d5e7a2aeab13ea385c44e6b5)
(packet 8 8 12 0xd714a44a72c727251abc7d9212764464355698fb10a214976b89f24d5ad35885fb044f8c718ead7d8b5a5d0c7da4c2b4abaab4b0d7a5c86b607d294ba35cb68f0939094aad9eb4d56ff09d888399af1185850b5c638e73709fc467a52cd71ce168903bc44fa4dc772fce6c1468690fabb0d6ad8394882fe765d0e4e62fc1cd7ea11a65fcec214bb4934b044f4399273eaee620959bcf4ad91356a7a6903bd6e9658c4adbcb7a6f579e9cd83114f87f27c4e95b9b9cc556ba44b1c56e9224e7a52cc727b27bc849cf66ed352bcc11116285bea34798b1428971cca509f5292e7d88cf42c54a29442c452ead699070e69d12e83cec2261ec8996b7dad85a93b4fa167a973ec45761569d1575b04bb5d569dcf45d94a2b60f170e652c2d5ec9))))
(br 158
(br 98
(br 136
(br 90
(packet 8 7 12 0x3cc46aa6ab1261cde611b5355adc1568f64851ac42a51eab6b8ab43c0d6ab9dd2d6f310ea3cd1a3cc3feb657b4c518a955b5d6254c5de575927687cc56e890b15595310abb6492f2a6ab0894687507564944fb315ba5c2141a6b2734f8027a9aac4bbecd6751460ae8b0a33496cfa28c9739a356ec112612e27ca92ea2c44a8dae10a9f146691575190349827daf2b1314ecb69b93ba5d5d165d025d83034590325d26753e89ba2c7526e1e7574fcece6cf)
(br 100
(packet 6 6 9 0x4b95344e7eab097429535ba4c2768a9789fd55215b81ad0a9d17da2824a4eaa879f52ebb137a280d6af5ea14922bc733a88d2144291a7322e2a52e7d988539cc538a72bd1e6110f47aa44fa5d4ad3)
(packet 8 7 13 0x4f83da8c9f3ebcc5e856cfaf34fb4c0896b88979aad462bc9d860a7ce6f35fcdc34d3e2dcf34989bbce8a2dc3053ef351bec4f844add5351c3c1f5462ec5de52b707560b3df61d4c11525299e6097416e754a83a9cd5206b1d55eb7529b425d7654ca99eca9cfd5e1ad823d06b3a8ba1270b5284fb3d3a1535babc3daed2a515588519e5d176678a324d4b0b0f398839975829f152216ab0abcece69f2e8935882a52aab24d4a3d5f84bac445d3ea50c14f9624dc1ea4d4af369d54798f3aa8b71562f4fa977d89d16e146bda98ce1e0e61ae6d26e1b4712ef217f9d52e52d6c2af4bbccc5a62fc45ed6ab26e35ed69f087a94ae0ee691167d558771e6bf39add828d)))
(br 148
(packet 8 8 11 0x157162f3044bcd62d3081cad9e79becab8a32b6ab85c3c3cd264e90f3fc8790b8187dcad0b57a947b69131305562bc1ae977fb4d62162cf216608ad67aac1467724e1624caf15e5d3047abf071498a7a5cb17fb4d4b55103be8770b742867d5e077d798275e6cd1762aef3bdcec6090b4ae6303aa84bbfc16e6bc0d9ec17d828e164ede6b7878277314993b0e30352bcc3356235d562b493926f352bfda68d0915b8852452e15236d84850ad5e90a970914b848bcd26a5698ab216a99ec930b169a2e9715356a955ec9)
(packet 8 9 12 0x3fc4c5a6bd0d352abc498935585292ed37f8cf069af4933e95e97052ddd5eab9ae2f531171f6cf4997622e9729e9307b3e85d4f86b52af5a72f1a64b8586a68f0ff5aadc0d342dd6ab1798846a4c24cfa42ce6ab67cec2f5f656c5eb3c668d325a4e6e49c07352da64ed3049afccfb9cde762b4a51933b17e305a61e6a5272bd5195b0b15adbc57ce557378b8a30bb8f93f27e9357b241475b558f313e3353b79afd4a33c5cd26af64cde1759)))
(packet 8 9 14 0x46b042363e2b6aa1367328e1e29438ad5630b04792e715a835e72b55e87dccc40ce2b521699d554af306bad6729b842b5c4e6aa2af53baadc518a35eafc2154e2ec57a2ea30a5aa9af3713627cbb518d79b925620b7a5cc40e69b28d6e4dd264dd13395ead6164cc99a5435c99aeec21b45d9a74b9cad465865c653e25cd319669a7eaaa57f8fb30252d1a9502928d5dd2efb5dad435835a7eaa554aaaf2bf85a9414a8da489309f45c9342d544ba95a627efb0b736cdc0b6d79bc5c16ea31ae9736d2d6ab179d343fda63cc8fc3d4a0c1879b45e87f9e6d3ab88594a4c6b68587dd51a0b12af3b5bbcc498a7cc6163cc87c2d4abf090d6d6212e214eeb179b4eab29))
(packet 0 3 0 0x0)))))))))))
private def rr1 : Nat := 0x2000000000000002000000000800100000000000000000000000000
private def bb1 : Nat := 0x20000007ff400000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem closed1 : ClosedState 218 (rr1,bb1) :=
(br 120
(br 103
(br 129
(br 142
(packet 8 7 13 0x559bc51e87214bc639311af43192b90a3bd686ab12aa9909ec31e8e2ecc79285f6aeb510912739a4d6b259e8772bec724a63a965e8f18e908c74a8955e8ab025cb2935ca741aefd37aedea24e03bd947f55a76aebf12724d7f1b156c752a643d423d52b5106a513d5e9e65e1579895fa1bd4a18afa25161169128448aa4bab5022d526f2e831c9e7720c1124f37a2e86a59089704348aacb3a2c0f6914b926097378f6230f61bece0df674790d5613c59c868f25ca388fb39bd174328e529213f5162729163bec1a52255c5590d7605748d852e2632d2864be5a9163a0d2a020d2239a4d7a52a5c464224a134c25261946f2121d5526945ad57eb7)
(packet 7 7 10 0x46d191217e855d3b2192b248c898bf64218b213d86b88ca0d773da9d343264a2f63211a13b5713b497eb26436505b982a52f65a7ac2c84897a4d4a305393ec84c1c31e1690d0c6b96e2acd760cf42b845a9460a551a2a67a15695106648498e75783afd3b25629212f45dc941eebb0935da764b0715621743968a19ee8d08d5592d63a55764b411e868d4baddeb29))
(br 73
(packet 8 7 13 0x92c5c2dd224852980a345fbe44860216f099ec745b91d979ee16e9b4a8b922e495fe95172f71098eadd6a45cf71177ba3c7bc1c7f88b87b27afe0f337a89711d6b86b92b5713d061dd2e9d0978bcb445c5ba348e96e5d908838ee3e5feab4ac6dfabb1fa17a9716a16b1d4badcfd99896c5deefb07308b5aa343f89cad51b1b236bb9a9272367f08ebb12746e7a8d5e9091221766550cd44cd3a1f4bd17a9d84bd65246cbb2122132d5daf446dfa46c39c264ab57c8b716ebb0de4f5562d45ac257e3f45dd5d6e5566f1b0b54b4fe1735f8bf39ad61327096c045ac244f57a4853d5ac6cd623646d6b010493283e8699e9256b095fa5e3acb)
(br 65
(packet 8 8 11 0x2c731a6bddeac111d5baac9982554a4cd7b2d6092121225d4a5ecb44b89563c756e12f99c75fafb1fe5b82feaa9d1fcb77a88e90927e4e7f04266b1d93a5d7a4244f5654e9cc8b2128cbe47bc2c4b97e1930117e64c264f1d5ab2c20e9d7f91d2548b931132d79091d3e52a9d99841e173526b171fe42d6f3d05bd16124dcbc8b8b78584ec1c8cbf5fe3f49932415d36b78ea557a32c4648bc85fefd0bf7f8ff46834bfd922fd097cc942851e25d096590912b0b5bc756a2345fc1cff1ee25b07998f71fb33a9c5c3f62f1d1ee50c9ca8646bdd6e4ccbf2aef7838b78e8bd12d2b97b351339a8c91921feb29996c1c4b5eeb78bc2deabb)
(br 57
(packet 8 10 12 0x243011278fa7a2af3d8ead4809298488d27ac97fb1490a3a2c6f98fa7afd2363dc0f72dcd53ec15e83dd018bb05ea23ab725a4a5ea8eb1c2de864856a41c2dd935762c6d570b0bd96899c75fafb03de9735136b75e90714b4a60e9526a4c49b5b84cade52f77a88b91f22f4346c848f89ad2d1a4f51f55a5441cb734885a34f927a2ad6f1d3bad426d6e2034b8b9eebd8d8c746c90bfc45d2a23c5eadd374b04fbd60ebf99aec5d82a56f1b648bb236ab7c85593a4ac863a192bf0fa4e85da760f2906f5dc2c2ee171d7a88ebd48da5c648958e885bdd6e9b1925f91b11b3dd1ec985877216f75da757a23c42457b1c9c8d864a548fc86c68d10f531eb0b2ae4647ec6d2ef91f642448c6d56157179abd8e131b4b846e173d4a85bc2c8d8558ab0e29735a36c7019084bc0425d6f095fc756acb)
(packet 8 9 12 0x49c3feded71ae778d81ae77628ff5a862b5c34b246492ab57ec6d2eab1fa27afd5c9573dd071ee1575796c2deabb1ee7a8bd17a5abe48d9218e8f784a5d960b762c2c7ec647e8b52956f1d07fb39ee2dc7baf4fd7da6c3dd1616a8b0fe9f7d82a5928e9fc4263a8b5f8bd08faf4f584b2412d2a4257e425924256f1d4bb2c8d92f849217f81ea994e93113b1f46bf47f8ff7a9e426b1b23f177e93d45dfe954b91d2168b89d27e0ef55faeca733)))))
(br 124
(br 93
(br 79
(br 73
(packet 6 6 8 0x2ae2fe4ac523e6289b18a3d4abf434eae0cacd4b83b8b932a5c62afe0e7b045ae60a234fd4a89ea457a2551f2343bc2d9acb0f7b981dd9b573dda68f)
(packet 8 7 12 0x45c314b70b22e495ef1b0f7a58712857f0722e3fd2e1727fa5c2652f178d94702e4671b35a5cf61e45091c7756c7f9173f8ff0ee4eb352e6b838772ae8b8330666b83d2c8b95b83c3ce62ae772ae19a92d5e0e5241dcff078bd2c60a0a838fd20b498bc3caa98a3fcc59e89911ab9828fd17a7ea44609fab94a83bd8c8f96c628779aa759a9729ccc3ba3612e6b12a45e4b1f15ec52995923e4ed1c4beb2973d892bfc45c57c94a7474c91f3f49e86b66d143ba2f2525e92866a04ea25d1f9ec1412aaf198299a4af40b15822625156599bf4ac851e977598c14b389d5fc960f130692991b464095989a4a7132322be273d0c9564c1899deae4242fe32ff0e3131317e9de8e31492c4dee49457b145566615f25a3a645e93a3f54214c14ceecd62b062ed3))
(br 85
(packet 8 7 14 0x27249c4c2547112e6b7ea6441572c10ff11762a3eaf4a862cf422f6fbfc7e2645c1129d6b889a74958fbf53244c4e91f46c5c5e88d8298a97608b9127572529e972246269703791e0a1dc92ce626d75694c50cd39e823cf6263f4ad1137eabcee4158e10fa1892ce626ad08d2269d07fcc626899e85bd4b4ec4e3efd6b9ec35c6bd5c9e88ecf6ae2e61653a19051af5725b0b4991920ad70bd8cbfda68f1722fc92c4e528bc6c15f13958bf41413b57498af82c4e522bd2d14b8bc161707)
(packet 7 7 11 0xfd0937eabc4152e1bc9347ad457835a5c979ddfa1ccd31a67715e24b2f7e9ec3c8955a9fa9347a7496913ac99a4b4af25a0ff433dd1e160f74788f25f552b5222759a58c96a0af74d9be2e089a36972bdbc47c9991f37ce5fb177f89134d1741c28af78489d6683a96af74da3c698b52847bab5226688f9bc69c5d367710634e361a7177e89120e0eaf15a2d47708aa108a3fab52232c991967766a5d26bd)))
(br 101
(packet 7 6 12 0x12eb52bc9f05ad8d5e63aac4de3a2652e20b09568416aed331d5602b4eb5584a5c82b1c12ecd7ec6e3e9317a46cb526621f6357a7d9a20cc74cc15673a1c3e0b0b11f09301ec9338de67b094bab44babe0a10b1f2d48dcb409ec2526ad3263e87c157af7)
(packet 8 7 12 0x8da4af71398fb1c8d88327d8246c3f91b15548cb55e711ee17b079f8a54d636994988290f999ec89cbc25aa583a4d8f0b17e1338ea74c518ac75692d12d5fa744fb1582fb0bd5f8958a527532bf132c7498c146c24a715790f1fd8221e8b25ca5bf5ae252c12530763c4d8a27218a5313a7b7ec3c57d2c3161e3db1e3e12d8bb044fd164fc82a455f0725a414f6253054b60ec785aac9a8fd2328dcd5720a189bf57a12557a9447626b2af48e882c757a2fe4a19a8ed5e3693948bd4944d54a11e9f5e827d5995a3d1782b05ee3fc57cf41ed3a0f7254f843a7c975e835e627b558af227338bbf423cbf2261c60a8b88bcdd9a9f08ba364aa152895a3493a1d172723fc4d56c10a526a3ba2e9f99c6d8ad3)))
(br 100
(br 131
(br 93
(packet 8 6 12 0x13344c3d4fafd13f8988d94a664be022757f25089cb6ae44d4b098d5e269fa395718aa5c6e022740974f9c4b0a458b2d12a848c523d3f350b09fe964d712a08730d64712d3592d104e2974fbd667170f23d93a3dd7a4d494db44193e46d56bd7a8912bc27ca5a44f624d5ec510624d5231c1de275755811e73b0a345caac66f596c2c2662e17562a7c4fe270b98a524cd1316b25a6857c5c4fac6091b2c4e7f3115e4d5222bd33295e892abdfa0266b216e91b0c2ec614d7acc667172c32515e20c25662774885ca54566164f9f53229642eaf7b0fa585233f3dc4e5b05)
(packet 7 6 10 0x7aa0dee4b55e2667f2362c69196abd7e0a97bca42be5305037a9579949591eea97acb58f0b103a387fc6e0244cf5416521cc122715e929828418933fafe5aaf024e533f82839a267796b1e16ab0578ff25808932667f15aaf09f99c3e0a15ef74cc3d66a11af596c6e16cb))
(br 152
(br 101
(packet 7 6 11 0x8daec51d569d1767abfc8d85d68f0f3b84aadd761394e9378dc756a1130f1333b9fc5d63a43d6ebb12a2ca0ea7d4cd748d91bbe91b87cf52d54bddeb0b049d8c5eb4e3e16354c3e165850f55c585a64850faba5c20c791b532089b1c752f5a8634aadd7621ef527a43deaa91ea24248526692432f4bad5ef05)
(br 91
(packet 8 8 12 0x20a2d41b5562358ef5859d440d0a40c4bcab85b1dea236971394baacf708ece5370b5aa241b58e09fc765303236368834892d2ad8f0b7a9035e89720af70ab3991d215130b5aa4c584da2c3439692d4d82041de72914ac74157b3d952205d94a465f055e846bfc9e85d4f848d0e170510f8d86524a690488d4d29b44c756a3fc46cb3a3616f710f55896c2c3bc76070523aa992610739063aaec221eab20d23438588d1ec46a0c3a9dc22c771ee7b1a6862af293dd064781a55eabb20a2357608b3488d3985523522bb4f81746936a249ea54224e6254f6970ba3fd4136ad556c5)
(packet 7 6 11 0x26c42d3617b0b49afc4d8f54ba2ed320a7f9050c527552ff6987f896c2d2f8b81276f85bd5eebb13d18ad77fb4e368f15581885afcd37a885afc40cfe27e7ba9526c71121298eaa47bae526d307b63a7a5eaee0a0d781ca48bc2c42d2611e9d699175daf43fda63dc49a5d7e27a9f17e2fe171710f8593ef75dbd6362530509d94afc206c74a93a34c9d8faacaba5a7aaee4a99)))
(br 159
(packet 8 6 13 0x2531b11316d3eb4d8afd0bb97869b5e421767b0b762cce27250d312623d56c57eaa64842464216159642d38fbf442961968d30a95591f57b15fa4045bb141fda663a9463c255b253d85b9772516e24a9901f47ba4a5d26ad69c842dcb4a92c599c4e5f051ae8089731d7610540e4b2916589c7c6b8d73d8d3479fa495558dc055614189ccc7e9139cc7c8f8a51af030a91ae47a96bb0592ca48f9056b8bfa09fa5563612ebb97c0526167819398fa4c4996717e4ad5607011ea28301aa91b479134e63ebb5bc748e8bb09b8992d49b1e5e8d93917ab6ca452653051762dac589cb4aa9139cc756f0b)
(br 166
(br 142
(packet 7 6 10 0xa54b440e5e40d7e2fe135516d3e84d8f53ec4ef2496aa20b032e62356f132068985bad60a89a391b16b091095ac167abb028b6197a427b328157bccb52f2f2fdea4b445da6ad829032431b12e40d1b3fafd4b01)
(packet 8 8 13 0x26c55572d31a65fc9412e7d07d5ac85fa2d64abb09f6996e296360ad2dd3e0fafd2dcf6af1faa5c0c10a979ec6e42c512f3d8b4bd418abb3d9216bc96370112f2868765a4a3dc3dd96851a61a6c59992b15ad380853e06af295ee40cc5b29ec1f58a3f452ab5a612ead65a7c69852b166624cc1d0c5cd25ee0c2972ee032f908b525e14b6992a5ac589c1410157bf5f61217eabc57d1c52d218dc055614a9f20a2e5fa0854bb1627331357e92146d2f0120a0c597a5d5af76990109d80c947aa6426d1a25ac53492d7aadc2bcd647913406ce46e86414969a4af62bf44ce26237434cd1e41427cfaf54c84256a691ea4cd368d5ba5d7717))
(br 173
(br 75
(packet 8 7 13 0x2746384761f1f7e916ab20a41480a5a31a6c82bfc7a93d8286b2be3a09b5ec1409e31cd68dabbd49cb165b135b8930ff4ea5b3316a4988ba3a53558979ac7a94d323fcf623e9b062a265a4b6666b5bc4dfabb23a3fc4791f1d87ba949e224bb29c148e87b03eaf4f6c50be49c769382ab65e47c1ed8b2107fab58a2ee26156898fc144e63e80c75fad30935f84f9333da752a1f4a1c861e1335eafe021094fa5a2b45cadc56aae9f21ccc5b9ee731ee0df1f5580fb018ebd53ed305e5098ed5cfa0b58ec04aaa7a55d3e7d939270b0d161249da6b98fa4e0acb)
(packet 7 7 12 0x4147baec8f9561ccf710f226ab7ab1c9c92d62abe162bc24d5f1d7d87b82be3a9694d56090c74a74387c4d76b72022acaf8582553763242af5b897a1f1d1ef0b7a88fae41365d16e994aaec4dad60acb2825964215f2144c2af41898ab90aee2e09d808fb32d6b211398f85bad49cbd577138e845aac11ed755b4c479133b8c55baee0afd18e2268b2fc24e16c7049c158e4747b9270556b4e5ea5))
(packet 7 8 12 0x2075d9487b89394b4d5b2f0f70bd8b9437bc2e6b1b0d34ea0a15ed327505948ad40e032524284909213298d8bea531b7a862d95fa236f53f62e48403b55cf6930f6f781ab421dee1ef438784f9f42ae55eda7d809eead90b2c93bf47b97d3f4585ef5d908bd22684ab65232c849a7139ecbe0a97))))))
(br 127
(br 94
(br 93
(packet 8 8 11 0x8ca52b72268b8f546d6e465130f59fadcbf31047b36328981a6573f84c4fe954f94c4fa668f8b8464b69f20a16d0546a6c1054c9ccb61458ca2e5b46a3d6ec10c1948fd9789aca53d8c93527b691359ec643d69f298d882ab44d6724fb048f101a6c6e2e05151b058bccc2192626cc618cd71b20a4e5297a93315e2fa4e9b135ba5c23d1a9f919b18304fe9f08d0ae1fd3f1729a5c9a9058ba0e664bd051579aa5e8290548a35260fa9720a3f6724154523682a4e52611064f84ce2e3e9ad2e2647ece5293fa362707)
(packet 8 7 11 0x2ca7526970a525d014989392e9342c6c42d570709b253037a8fb07355c6e0214a2b52eab628ab1298ca6303216af23646c4691b97ca6067da5d26b718240447d1aab39880b0480c9d0710149d82738db2c4b8cb12f2f12e9f988cb2728d015d36a50914c95a97aacbe5222e4c626fd1658c87ec66b64d49aa7e631f1139c87ace51a236236f549d565f294e889bf426b494a6ab1b628264536ab3d8da5c8f87f11e959a92982b0602d3))
(br 82
(packet 8 7 11 0x14d7dadd190935692f69ca40eaab8385f9d427e12d3608fb18a35d3347e36d366cd447c5f8d7a6c6e6223f1b908c72dc638b742db455885216995fa7652f516e639012032106bca63713558bf05ba0cad388d74e819a91b4afcc749ca6062a4bf1825f88331cb4afd27292631f07166929569ae35c89ab55635c57b34a3aa44255a9313ebf3db15a72523e2528fd2d5617e63c9463cbc5683fab44a55a8d55b160655443c949892131c638c16ba6e5f1f1ae608496128d5688712584ab44f89f5f952c13db15a705)
(br 85
(br 130
(packet 8 6 12 0x35c4acd74a8cb56d046596e25d5a8d0d37e8485fad34487eb4cb0d2e631f1825788fb042cf4d90b2da701063b5dfa51cafa5847a0c2558e7b1825ba36064249fab43a8a922e93a7e9a0d284a7c4a4d3014695ac11214f851d3e126976ba2692fd69b1489a42253130a5d5e6250447a362f4d60813da0d5e9b311493066b172631f149a681edaed3ad9030fad398c85fa11ab714790cc41a44cd1e4251e134d069b2847b14adb483db1c80add1b3f9285a6033f262a2a7ea5c4e0ebb)
(packet 8 6 12 0x12513d9891b8082fe0f1b8590b1258986d3caed1af513d489697e84c67abb10b60889cf5767d7a82c87da6c6c52e7252e622735b90bd48da42fd1a61a4d75d93d80a3f2546d049e860a74a5ce5ea2361f45da7583496293d27b1f7e8bb2544f483a55769f1012ecfa4853a17763236d34f91b85bd532202cb11ebb10b639211ae2d33d4bc6ca5c1d76f514b8b8d79e9318fbf41fda61766bcf6362ee0e202d360b151b3520e9e8a11419cb062609d5fc1c5fb045795a15a8d4c6373d15a9e93120f574fc9ed04ea34d3d2368f8c163c4d1b256283e9131575dcf51b1b1975b2962dcbb27ad78dcc4939274e89d177138dc1deb29))
(br 130
(packet 8 7 12 0x47e8b0157b2c6b93f568d74684255a23c3b579ed8b031014b8730d6974f921266adb344852f4d3d8970e640a7c2258a4855a7b081224e62258a244990af3da259a1fb48cd28494ab45099a25d5b8915d908cd8082b4be8315a9749cbc5a9497e840a3c23a259a9f3085355f1347e7a07949dd44192147ce76313111e4db04b6494e624458e2e735083f13f92d7c48a5d273307b4185b20e4303106306f2126cd18245f1a9ba693f7ac4d1abb)
(packet 8 10 12 0x1213f44f59b25036a363685839c6e02f51075d9074888fc959a2d33d7e90b25d0327a52d1f66aedea46c9e9392362ec97b1cf642cd23e47e622c75b4fe42f529298898c4c4c52f1b9ebf480a3e4f4c747c8da0e9fdcc5b202835dc951b410839790e24cbb838af09156aec4395b57cf58a56c5d81c9d51616c90a2640e827557d144985dc1d5a24cbb4cc959a31d4b2630314b85cfc5566241d9a404d715f81926bb46c6deb29)))))
(br 130
(br 85
(br 133
(packet 8 8 14 0x1032be4222c135123b9ceb64242249e912cf6f12d5d6422db1d2432db3c0c5fca614124289b1c74930f9894b057aee272d202564a5628b956c842af798482294a4f55d324b41dc63a365a15e77c4a641d54aa915eb9a0c769ab705b9ce8616f4316f315a921578426c73125a9363b2c8784f94ca1a3d761fc6d20687d0ccb439034b440e627527f0123e23ef5398a12f55ebb05eda51fa1c3d6e2b4a6aaf2b15795c0cabc4d8ec1089b1ca18c70ff6189aeeae2ec3ea5b13a5880d4c22c2ff69a3aee6256463aaf2b96c4e7f07)
(br 93
(packet 8 7 13 0x10312637a5c6b82fb5e621fcc70f6d746881bd46bcfc81a2f4d4789692d89b5c6b92d3dcfd5b25047d1e47c47c5ec6069d5daf2b90a26b623f632068f91f25658607473dc866227a1731da3cac6393d17222daf473dc4c23e8f17a6bf44a53f0abd0dea0f6834693d625298ecc522314a69ec90a9b43578adde40ba89adbd412d3cd5c8ecfdae57d3626b7081898a940c9893f13a3840c4c54d4395a27574b887abc3d8a69ed5f135b9570894b94c5163f410af4491e9f28623c269dd728d8bb048790f21f7928f4d5795743dea4fcabab32d141abca498a7e43d3f2c931a5d1e2707)
(packet 8 7 12 0x4db4d2724e262b781d0c15b09aba6216f039fc9489c1c9f8b7a592721f316588f28e4fb042bd3ecb698cb12f271fad319634e43311a634dfb3f49c7ca396a47d8223ec13f8c187943093b0a87274b9074755e12193a3ea6b2c3d5832569c042b484b04a39ed8e14a3d5268d5b89fa967120e1134915e7b6bbf447d2e2950763ab496a1247d292d494c1d8ec111f3d821d06879b47925c8b46ade2642424ce2a52628fa3c0de47d5e4e8b91714a2fc4cfe2963ec112e4f90e224a6a7d5e0da3ca5489a2e1ee3e896bbf5a6c5)))
(br 91
(br 93
(br 133
(packet 7 6 12 0x14944c12b21418b1866d9dee426de83099b4c3e86121b189b5567e8352e5f31066ab446aa4f616af516a9b16f98b35120ad578994c59a55c2f99b678ea0e062d458d1b31098a6d322b4f620c3b9324d87d12cd97d341ee912273f19b334193315e8312b13a5c1c2af3311f39dccb63788fd0e1e19a9ecbc17e7e424a6a6e2f3126217c4d9b6272d14b97a862bccdabca506c1)
(packet 8 6 12 0x121334126976690998c7c4744c99a57c86870f041d8d47a5a1f0729a15bb1c7cb4a4b094891f4946096d4d1572da1e494bc897a6c5d0f46cc4039a35326d25cb71d4d811ebd299269743ca594b92a1f072b684a7e494929cd831f66ccc1364f468cd0b68d608910afa6a0cf687857d0c335063349ba48ad51e874d1751ef433d841b34ab95759dee9b46cc642107470afbca133d2533f01b4a19567b794c81d5fa4c86f2eb12915493f94cc63b030b49dd824cc99cb60e4b4c10774f932cd11f60a0eafbc81b4f2a111a9909720d1a55e7a9b099418224ca9703f11e66834994b13f473bb348e9579eabe9a2934709755e7b2d10f609419fc7c8190725d1b2921e4b69a9fc75eb13))
(br 101
(packet 7 6 11 0x1314cd0f08ea5ec620f455788fa5c41e8aaf35c0415b21c7d2e534b1c1d5e07346c8424273a1c2cb1832854a34cd3c9ceb71f87a249282364297308af4850ba38f52671f12e2b4f60b954a24a6a869746c86021373109707346a26434341e1ef70adc7d2e20c8f89799c758e2429724285d1c46a9a83c05ee93)
(packet 8 7 13 0x21e9715e9310196901948c12b6556cf3f31c8bbde5e27ab996c6f1ee2bc48662f7b1a0c5f93f3dd07332664fd338ec4e9a5bc1b4eb3f24229b3108d98c86c6f720e9bb1c4b60eaf49c2c4fcb393190d35062622f33190d8c4869a486636fa189e8a911e628311d43ede0a58790ec74344816f46a0e43437b9630a3d0e4251e267b09756848c254a8d1635350651d0f59c5a64294dbe870b628aacc48ed342fd3d8ea1e892622fe4af74d8252ada1c849687ba6e7b928cd0af628ac99a83b3d2485a8f439096755c1cecf438ed348990905b41bdc15d36d9e3b2992cfc908c724b554192528641d1c25c8bd182fa364b63489296b94712db3d3455e7f298ecc52703)))
(packet 8 8 14 0x21c3f8594ba4c57c1c2024053f173f87b13e23f3f57b15fa47c45d372b22e12ead3db1425d3e093c7652a54c818a949fce2a50f69756a4e5ed307bcaed23dc2d3457b8b4c247ba4526971ee1223ea4c1032ac75132d9bd2e999795b2c7317e84a51f0b23e0f2954b8aba6cee9f073a28735084a94d014fc5d8212e2bc4ca5d2717266a582bd268394c2c51e161333f0be4fcef8b499593153f1383aec4f450ca53614280a1d2e23e2669f93a5cf73588fb4c94a1ec108fa029743bdc50e1e21ec141e670b3f8509bc50c2c8e93523ed34ba0e9f5d92f01f5a75713f278e92724e438fd6c8f8aba5d7647e673141d26cb)))
(br 133
(br 91
(br 142
(packet 8 7 12 0x530af2430f3aaac272b55581d56aabab80eea5aed0c0ab52a46872d0f5559f73963814b4390857d0d9a7387a24406aa334b68835b513139ccfc99831d2b67968486df2d1671576f96b1cb28baa954114a67eca26463dd5132db3c0c5947a96552a64668cd22d3289b185ca945a94a22d3289bac3e865547aaaa99099d3c9e486df6116355a07758d8255222456b130ea132954495321f5b0894093295b2b367331133172936681b4f65d15ebd15a272ad3d8af15e9919512cd15e56856a6c99a7e9927e7b66d54ea1b4abaec55b1dea075b7c6cb2cfc57834a6c45abe2658c2bd0631caf55d04d60d28b5f93d27a55cea9b66a256a4842bcc21566b334e6484cd242ab45a242a481b34e64dc89aad8e242ab5793f20680903a1b3407a652a71321459d54b4d)
(br 122
(packet 7 6 10 0x2d34d27e8794d8dce41438dd3423f659f8a7c6e9b395ec2431d262ed0f8b82f56b4d8dcc41ee44d77570c53698ea5a6898aec2aef731e72564a6ce4164da995dc4e832d2064f4aacb60241c7b87365ce44feae23f3f4c5229b668a53344693f3ace58e46ca5cfc9fc1d7729)
(packet 8 7 11 0x12121f2923243e520d729b2b0443d7a1758dca440e5e2fd0f8daf53621f2908dca4eb5521e90d95333124226519aa89f08dc053646c8ca6d3ebd2ea2be42994288d2256b4d1226697a21ec12b460abe52c508998880ae4224f2954d95b1744986b4ad944ad5435a365224c4198e2ae83b2a2441c8e22cd615bb2a2682954c84a494cce026b13e22f314a5224a602895289ca6c7b82da6d5e6b049428f74f89157a4c668c12623356541ccc9487b98a0e914aaed7a244ababc1267756b348389557883ab59b650ad488896693f27f0720f3394a34848499e483a455ebd0c712141abd5653559424608813355b2945a958b2d)))
(packet 8 8 11 0x14a2cf33499fc3dc7bc0d3615f173dc1013fa962e7ba15271b04b696835794704e808b5999fc047b1a465aaf49c1c3b847d1e1e0e7430939ba0f1b20e8ea1e29b47237075fcccfe08f8797f3309aca582730f583a4deecb2263363244dee4b43cc7441b2e8e23a771ea8f22697895a3dee4768e7b9f850e1f47133179892d5944188495e5a1fc8f0af317ad1c87884a969504aa7ca6cd8b88b96d0f7bcd5822bc51c89aae96811133dd26f525245e967b8835793315e1fcae8366cd60ebb))
(packet 8 7 12 0x10146c4055f0717e18aaf3de26106a5abd0f3ddf6b71ee80935528fd18b130cd7e8bf8dc044b65ef71ee8da969a266623f49abdc9ac0582d321e237350f78dbd489889a6c809ee53378f749ab459e0237a3c9988ecce6214c7ac4eb61ef132260ea9b66cce9ab74b92d1590eacd7ed54968cd7e91384d147b92a43e62f50f78499a334652af1223efd08fbd48f897aab34a73309b077b1a54a6d34fcd58255c52e26297134fd1c669ea9ac040666b0770f94d3e16e6b24c5b8951f4774f94d2e2344bc9e2ba44b741cce0ebb)))))))
(br 122
(br 93
(br 100
(br 126
(packet 8 8 16 0x14e11eb54bc6cff157958a9d2e37111334b8add065a2934d8dc5c8b98a43c53b4c2fb5731e832d126798f66394145c4892d9cc755655ca0ce5fe97ad85393e6113e852820ab3697e721567706932956b735d5c5591f538ff0a134aad6e4f23ec7296284ab5b94b5052dab9ec27b094e69623b991fed3a093396a5e9a28eab28f1d3fe0e4cc4d89155d2c31e732d67c4c8e879c459e27e0e474a69253fed34118e287574b91343e3a33c67d1c4bd6e4f114588fd3410a97a691d83c063624a7b09b2794b838b528b2b4bc5c1075567849d9f47b4c4612b119e5363e4d48f2274d8d889d2c23d4e4f9a45cd6c4788525aa691350ed28d5ca5c9a89f96b3e2ef7)
(br 132
(br 131
(packet 7 7 9 0x45d650aa2c50b3514b79c942c84badc25d627b2a9333fca41ec7c926362d4691eea5a451e273132274b55af446ca93e8c74688518e8d9f56211b58c0547173330b946aca46d62b5a5d342e52e07194b1d1a18ef33d97931df32d)
(br 124
(packet 7 6 11 0x2e4c7172536368511a23ebd45e9614b3fa1f4745e7a29c33ea72725ac72162c3474f64e8323e415264f65b339293315599a34a598abd8da3c2964ccd3275151e12b3d5c95f49e364b496a358ef314d4b41cd2b3d20c96835ae44897a8f9ecce2ecb)
(packet 8 7 11 0x206b72663fa534723e47ea694bdc2cb393e899aa4b14b51ac717a244c75b88f31d1b85858a4c3998e8d0e653af62256d7b5fc3e91a2be8d58b1de73f23e23c73928a2d1ca3ccde65148fbdc8388d3411e7b10a7db491fa684fae5962accb0aaad3439e831d56671b8b8b90f634d1e44d8e8d0c7988ea2f58a4ac2eb178dcc67b891721275f46ac62231d1b24e2e51b9e87d16e8d949041631bafccde69710b2356212d898b192c2c8997a2f43992263a364b295b858ca4a985c8bd47cf66613e58cce9b17658bccf45e849a3c2d67aab3e904508f7858214ba6911e7d58a0e2244c9388d58848a3448a5ac750904638c79294b93ccde6cf)))
(br 150
(packet 8 7 13 0xf9658f979c3c50cb9c1def291312dc99c1e1e08793f6f98c2def1b0978d92b82842883a876980a630515955e62185f33d878a9c1454e63171264ad31a990f107070a148b3e870b7ba3c878978d8cb2c25d1e425d07878991f33d48a353e1f29729a7ca3c1ee8f4fc1c3b86f11a934bb2d6ab90f944e3646c97094d863b0709e04f85cc60a5852ab781889a5c4a90537adca390580c1e1eab10f42882ade3a2271d1224a94b989312af073ec2e72244857c94116e89c74f90ba1bd0a46cb74d84aadd570b4491b0a15b8831ec81c1d565d1562dd421c8ab38881a0e5d3dc5b84f2ec4e727d0ba06f89881a0cbab750a344747104f9c9f4398489b6728d83aa4839ee8d87ba7e549b41ed7f0785a1652c7)
(br 156
(packet 7 8 10 0x85c6c4a4fa46e1643c878b785a256a15616f2927f5f8ec0ece5348fc3e9695083ca68214d8fd2e361478383b916c746d6f1d87c4cb790b2160e6b720e8f50af6522367303a9cc8d9f6baa10fa29ac539a7cae94ba6aa622f7)
(packet 8 7 12 0x11d8091f88c6c1ee87c44fa46c8e88fd36a71136cfc888c718f0b0f7ab8f763c463646cf307bc2d1d8da649e9ee799a71187cc48e93f3e60a1f2ab09fa6c162213119e82aae3ab78188ecc4cb3cc5591f2c5f22de7e34e6311879051494789f8fc45ee2c48e90b126b188cfc8f8c758be415248a16160df4b10ba58f6a634ca5c2c53bde221ef0b10b36c467b318d90129b052620cf85add0792c0c24e8f82a62292256c32731e22f707bd754d8890108d80962f950e4a3fca5c2c29e22f72173d98c6ed2b522e8d8b0a935b828a09f289058bce7e67880c6df28d9289f8b713e8f7b93f8dc7c50ed2368b7ae31f50e9a017d567947a257b278891110f8891121e73468aec44db3f548f32ce9ec95410f789a37290a1bce1e8dbe52345)))))
(br 130
(br 85
(packet 8 6 13 0x4b48fc8453c0c7ca5a2af0b25b3181842e634713d7cc9e128f00da535ad351e0f6d32d61e03e9b52ed308fb4eb67b9094722ec51a69707f43cc7a39ee131114789c1cab842d1dbed0c1bd332d87848ca4908b0d0e5b311124b5534d818730ba17a9192a9b0b29a35a5c50e1e40c27d368e7b84adc2ba992074d2e8aea8488a0687a42893689f09a369a65a2827c93d84a441bd318191f0bf311539584acb34128269a186d98da4a0d161e1cc9184a257ac1)
(br 91
(packet 8 7 12 0x1368908d08d95d0512f712d4fd521427b235130f0f627c95af5830925621646e348394527f2149dadee4b41f687214c492cfe064fc2668641e8af70f6a2c24e7290cd06d92b0420d828ec0d322548d2d4988bd1ec72918495740c40e172d1259f92e1ed23099493f45c25dee21389504abcb61f2b4a45ce7e7ba131fa2a3cad826512f39f98212e9fca606ff081b3483cb427f2b0f39f9252f2194888a433f4b40be834a94d81bdd5222244e3e8d0fa1f420e9a8d549ee12c7)
(br 88
(packet 8 7 11 0x88cfcf7047de71187d1420e7d11624deecb6393f0de23ef388d148ea4b030889f42fa0d2611b2537bdd1eb504fd267b9289f8ff4bbcc65c5d0793879cc479cfe1e5a47b11e24cf6cb13f077bb34668c78884fd7277047d9a935c89fb35fe97025d9b3f3db1de61dc25499a4d8f3165c8431cf609f4ba4c46849ae68e57c4ad1d8e7b7987ca4c24d0a53424e866f66ae44a9311f526c76586f19a11d0a9309399a4f4d13d93bcc0ef334481843b99526cd3dc948ba564b8f72d7473dc451f09)
(packet 8 7 13 0x3fc29a3cf921f070cd7f921242cd94a5c172d3908b960a9c2f32d879176082d64b2724e32c4cd0ac187d151e25b0f11784b2c9a9434b61e1d4a0a459ac15c869c9ca721f07034d6af99390f1f327a2a3c4848fcd64e4440cd44974f37512147d9ac18789ec9e12b912e12e6158341668264fa97060d5d2ecd90bfde69f19684865c246588f9ee220afc263e93a7c5093f1760d14e62229f252cd40dfe29243df23e4a09f29301e5ee9344c468a40c3c86f44bded2b51ee8783e64f1f7990f838a491224e53750f783da64acd0f61544c6a6893786f141378f689508d328af71a637888b4cf30f4fb043dd121e66f4b849c4494c94f35091124af35390f16a92be44a912c14fc251ebd))))
(br 135
(br 124
(packet 8 7 13 0x9717e23cf2571699e96966ae42fd4f1b13d475e60acd6cf27327a973183d83d9cd4e1ed1f11a992b4468a1e6cd22f5916d23f594ac4636bd0de1bc4ce36638b863a3c5726359263470fe49e12a2c45e6b113d50cba9684d57ed38888f91f39a9d277988edd48884379d747991e11daed1e87490be444a4a351e49e876f5c8cd15795a5b5925b4725650e5b3515b93c468a4cca7c5ca1a03578da7c479822c51327ac137863d0c89c7d0704187548afd3ac19a89d0f627506b109d60afc8f9ae47e3631cd73d90b4f51e79216589455b455e168fd76b25156f9ed0c306ae6bb4e22ab)
(br 121
(packet 8 7 11 0xf21c52e6f26283cd4988ad8e2793784ea9d3141cbb1d23e172474f3579e95b47e4218c182b99ed5d075fc448f92115b1cd132d63825e868d18e4c51f2633d8da56224849ec6e3ab709f609692b68fc452e3048fc449cc744f837df52e29c978fc85722625310b4f4b4cd5822435798a9c26d2a4c63ab78da643989f6083cc452e335110506b29588c7e8a15f84cc49e97598d5c4c59a4e5318f8c14c67ab78daf42de7a31c8896e97ad8a2c44a0a931d23f219f91d838bac742d3574dc6e62b1)
(packet 8 7 13 0x286cb23afd2664247bcd533b4a5ca19694ce37311452ff6926b1b0799ea0e8699b040fec107bb04f28f0f769a74699cd3e1ec1f67ac128e28b09236b1ac842662609e67b430ee0432b9f51ed355895b1c56e7a2635d23f4515d8fc8446d45becf52a31c63c2498c6d6218f211424b88d39c6def431823dc738dd4d6f112364456229e8fd4d6e2dc588474e6c75bd0cb496faec442deb739a671b988ab0839ec442dd067b89f3c87b0ae834e888ad33d558444f2538daf5830b)))
(br 105
(packet 8 8 13 0x51c3d9578dcf4ab87d4b88dd5d3f1302bda51e8f87b23e9d23e8f4fbdc1573dc6c98c85ae09ca34a71b4f44a63695253131ae13d113d83da3434a021e4fa9929c852e11f1112f131821cc3059a574783fa6429a7e8f137536b866a728f16929a7d2f1b5ebfc2025257f119394715651cf71315624a9ea7c2467aab47c9e120a644d5624b1319a29c053f570576974980c9e36f903e59a57939272671b2364064e9d3b91b2367fc7c3d91d3c83e4931b66a752e4442b8a616c2b94e7f272523363e11e23cf632d265718c808de49e22131aba35fe534ea5c8f9278889b8181bc57abcc42feaeafc74f98da9d320ada5e3f6713d1359ea62538dd5c425218090913584da4f99e909b3c9d3ef3)
(br 150
(packet 8 6 14 0x1131824a4da40d5699044b1c83ca5ee20f294a9131ee63d056a20684a55568d12909794c856e49c203578da5c84c1c2a58e90889a4242d8e89a089b52c244ae9794add1a16f1b08941d9b2909383afc44c81c753a476362f70394a5d32f316e16eab2d54d81890a55fa10784c5c84c2c3f5215c9031fb139cc74424f62fca17996e226a132c44d42f318e48848a8613071e6286f312307819330ff0784d84ba44c2ceb789bdc20e9189c26720935c85d194b29d020e5748974b72ca850b294687bc2c8588bdbd537ecd45c848522b7559214e53a48489ce5fb1d1538985b9b491858f3113484ca8506d83a7417f1d838899f42ea0d6e9181ca532cf1452753d094bcd1a3053abf0bf8394332c50d8279a76de41ca6c5e8a9f18283aae1249c4b97e55d01155127314bccd9a9f0e260aae36f9)
(br 160
(packet 7 7 12 0x6087fb0643032427ba7c4b8235e69742ac45ca0e7c88b91d42e067e91707949d27117ba3d7a10b378f7498859bc7ba4ed28911142dee3ce06790cb37890ccde6c720e08d9f9251fa83378cd08a853f5276944bfd621fe1068985c949cc74988838390731cff45bf43feb6444ff9fc844961649420d12c788bdd6eb52224a460c842dd6a60c2e064045893d89c4489881a268b9ebfdfaab)
(br 165
(packet 8 7 12 0x42d4f1b094c4e3609d39b043d8c14ec25f2ab12979913262ff909ee44c46cf70b1114bbce12b113a2227d41a2620c1ee27116085cac4508ab589f48383ea0cf358a742acfe25de68d84b3c84a364251b106f7a990920e14d9ea5484c2d6e695590723c9e93d548f71ef071e6973488311e3993c1319ec6eae6b44add1a2adf24947f8f33fd1a2de164c5f31b24a2dc6388bdc9c8894c4d245ca6c4488cc44ece51afd14e18c8d9bd9651ccf2ac49ea654df249de66f47885a2442e4a0df2579a3c8ba16ab08590b53b3512735bc257a11311196f904eb3e22485fe19f278b823e132585a0c7c87e96f84c945bc868f130848fd13b092ea0d9e3f5ff331216383f622142cf90b1cfe0b741cbb2510923c9d1e1ff270ca236892f9494f4d3214bbcd62b5)
(packet 6 8 9 0x23b03033ecef399841d63338b8cb20f294464f0918210b5aa12935892911a4f9cc5a88d8499a937c8a7b044b8ff4a4d653d261274f3db1c4a4d60f6c125d32404b54fd5de71b))))))))
(br 105
(br 121
(br 83
(packet 8 7 13 0x1f3452132f26217240eb25d52899295832109fab852d76422522432952d5d47818c714d8fd164f0513e2965e3043053e433c84a612afafc3e493da4877349890a94f90f25fa7ce71b16a314917c93113d848c55abe4ba0c19093d0f152629f225f1b6089c2e51a974c9052d33d11b88a1ec123a2351d82834d761f2111b9e897d34d21733d7c8a13151b095292c9890f20a127099ec9df221e3e6ba236429798c4248e870533688f348fd4a43d3e1264fc9c11ca593a5e18a34a947e4bd3e83157888abcf51111a4fc86d22f6abc2446c849e93db5c9e0b2bc9921096c1324574ba2c948a64a89d13aa91a813f579ec6d820ff1b12f8db05ae242a50ba20b67278fda6ae446e7a4a92f528734fb063e9b)
(br 98
(packet 7 7 10 0x47983051f21ed528723633487a1c4450646cf6a94c88187384b1c878f68752afc43c26a5399c6eae475114b5090771b19a2fc7c9f67b0f9b91d4452d13566c6dae0f949b352f08e222415f2b52fa2c54884a0ab57c96e4e9f)
(packet 8 8 13 0x2bf217fc6c63a7a31e7217ec798c3c4384cd16972728f5c8819af215283da3421d124151e474b08e32d4aa9440d9a4244beb24b6ab0352afca79114e84dc24adc867a2a431d1a8514a9d14a47aa84396c5493ac747ae5272903b8fd6bce57a0aebd14a295724457a7b4b887cc425cf27b2d44ab053e0a3c3d9abd2360aeb53fb5c548889fabd4da5c46c88d144c6b2fd0d73d937395ea7d1212c88c6c4e65e4e44bcc53efd27e1524f3b93f2b67b4bae4224aeb549c7c47cee4791d19a7b4b890a1c90afd324744992f1b126a3a3c4bc7d3611baacfc3e93ac1325520de3e50e9b17e26e8f2fc46cded74daf56a1fe9703abfe0a88b048f86b985398d9099e91fb3a0a5f92724e26e731f2722af3725e9a7cc6d9abd20a2557a0feb7c6c59d27277cad53f01)))
(br 124
(packet 7 7 12 0x829054c8bf25f5b0b55fc0623271963040c1acd5e7a4f5252523067b6993a3d4e2ac4dd3e4f5572709bcae7b1162c243146294e8f062da66a96a74c618b3d55847927a2a7c80aae7255d96292a2a02bf2573d88c3c3153e0cd4f8cd3db152e226a5639550b69f538a711355ce51d9483faac27e6e26e5347a5414f5725c5a982c54fafc9c92d4fb36031b)
(br 127
(packet 8 8 13 0x24a9c9494e637351960d752c86223345ece63635c908d72a4f6ab065afd1a5153997af53b29111ae87d9086bc8536226575e8afce44fc6c445827b55864a5c16ad79088db5c8995d7a1ed929b015cfe9b5ea7ca68f657e36242971273f51e609b427d829929aad12243252425ec4431eab1b49c7c9091314755c8582485fa51482aac8fa5efd27a6b8d708fa5ca69f55c862219b2926293a7c4f9291e52ec907b4b9213353e1214bc7d56d78db144158216a0895ac15575d0c18285a60ac165af62232c1dd2782b064227d6909f5ea5c2fe229f8bfb4c9c5a84fb357a23e9755b5e3701)
(br 100
(packet 8 7 12 0x12d81cbc505fa18afd53c4c2e65a4b49685e8b553a96128f9292714d96a1f0114a5352687bdd97051fa4f83d9e55621ea688dd3696ab1458f89f93c148785ad764e87808410f68721244e36414e62373d20b4720b1f47a7c7e84f8f7098287b0f6970f6a943aad8a0615aa943685c9e56a25dfaab25e2a53216a43ca6c9cda5b47a1d4e2c62628f8fc251b27e4a64e46c84ab71f3ccbc4beba1128f2034513f4d5a95d16f478f71f11eaea9b2784c152650493a3c5ab2c56d319ccbc50487478c709683978b516a6366f4d4bd969325e458e616a5f23e2d6625b47a7c56d4224d4a1cca6a7dfa1b4c7549edef11)
(packet 8 7 13 0x35c3c9fa4e58a970731ae9752d1214ba39dc4e4f69789aac35d2725e5e404a296b275fa4c1fcf67e9273f5394ea020fe4bc4c3d912798fa7ca288f84887ce455839a7e8efd0f7096290f0b565c9e02870e632d2e25d411396bcbd361ae9b25e8f202cb49887c241ae97ad8849d5292753649412e9b6bcbed6a13d84e92e47d8253097b04b68f08fa3c43e3e9dae8b3c7e727b4fbdc4254a334b5182978f61ed8aa543888cfc3da9440824af72ca6d1eb5498c10794982db344959a9144a3d3e23e42427e131f4056a8f0c5908a918a23f4d5ac9c224752630f468c54fc251e47d2123f0f3dc44a3a4e43cae92f2780b2c4f88f28b4725ca69270ea4f47a9e3e29c49d12bd8092128e10993a7eaf3d0b4c464f4d04ca7eaf2d62b055705)))))
(br 101
(br 99
(packet 8 7 11 0x424236bf488bf87c2c82a16ff07b84a1e4b488a7425d524ec265224c0dea949ad42c75d49afc82c3e16f310982873088cdd12b546c23662335130f8590f1214c61f111364984acc43da5ea941c15eeb71fe3fc84c155220d3a26f1b105aba1e7385aac10f7cd0cc620b2149c859fa416431d498a902f985eeb520eff12b7b846c84335ee336127b989330cd98bde0f050cd84be50613398c84a689293341a4d9b091fa116a5909374ce12b51317f9252427d08752a7612bf13341899c751e4754745c3de6b1)
(br 123
(br 100
(packet 7 6 10 0x20c8b2228f03cc9e220653fc9e0e57662932228d9111849e86f96a157244458d2645888b3c24e235d21cbd1ea5126878a1830a051e83050e9b4540941141b4d0d72938b883089235729388a5c5b9434c52653488c6c1f60f293283489194adce622e594c2b725a94a942dc9bc9e221cc4bc4f5aa4c2792f30a5e2f4d2521b5063f834a2246a0d6225a832373749cc51ea9)
(packet 8 6 11 0x13741ad42a488cc5070f0c24681c92795d344994521a351e24c8f03da0d1e7d5483fa1c3f9ec0de993190f3da3c3d93398a029366c148794b43d6a11b49cdc19a9348afc8d85747c3e1612f0152c25e02bf0df0f8b837a5c499073fac4399334bb04498934b94540431b051eb582af443d2e5a810d6b2d0e64c6370f8588dc3c23e4a8088f20e1eb58884bc5ca29b44b4e64b68b0f19a07539c3d1a48652a92562029329a834b92f12ba6d151eb582adc04f9b91139a941111fd06b1a3a757e4dc4992f41824ab125d1e83a5c5ca588f3288f80c456acf))
(br 102
(packet 7 7 10 0x80ad441e0285adc2169b2757a4142665a25b4346e630b5bc3c41c83bccf9588f95f9210c14f89341d632782a2c41de64994741e0a3ce96242f35f883bcc1069f80841a7c8741d63059389893183ac45c93758be496c2c5e84ccde1628f2158bce1e7f21e17b091279ac3de6212f324f0594882c9c8dbe4305098b8f9267178793929b178daf415ba1cb60a8dade0297)
(br 96
(packet 7 6 11 0x10f1278492787bcc23d4a5f956414bf20a416a6ab9384ea7c2b9f282a1ea545887a7c82843a6d6abd21e93aacfe10f88a0abd28a4b4fe4452d8dbe404f8f7214ea9612f34bc041fd378d8f92373787c2c8b9175e92788852afc1cd4a27ca55f8889cd572722e25eb1a0cb28a596bce4e49c45d4abf99a5e12cf)
(packet 8 7 13 0x5b9172227964c048791d6490f2b8f332516b12023fe0e10e8f153a58aeab679018d8ab41c4752655b3c8ea9733101889ff1b3f883c043fc809931b44a0eb1046c74b193b3d161e65e91b649174b50f012224752d8bb3d2e11f17216b71f24f617570f38094b54d9f2719221de623e02192870ae43bce662970714a58a232767a2c41c98afc79d2e4a42c326173741e36444b9a23070b14ea22cf939fc2f5e645c3262f3319225b6197c9d9e17a2366b64cbe02978491d29493812e7fa1aae0a13a738b94b0aba2c160e20aab7cc044788bd0c8f14355add122ac5766f3117a55be4ff0b0f941de649c2e8f92ba0d560862a6228320ef345ac61eb5)))))
(br 85
(br 99
(packet 8 7 11 0x11f33c89822e26c91fa36ff2063e6b65544e858d56137d1f32d9493985c1c8489cd0c7c937a1c7e3623b470b125acf94c1e067b10f829f21d505a383e61ea590f8dc4e3e28e96c4d9e25b57095d4e0a7310e0ea629ee0b0385b044b6063263644c8da4e3e50428f4b89c448494d81c158a25b1d12996c84b392da5c4d9e4151b26208d3a9270539a27092120ef3146d094a8752134d828528c13aa1c219124b59e9537c0e16b7)
(packet 8 7 12 0x39c463613d399ae02b708b26e52c6d074c8974040db4d14b4ace4ea255130b5bc0c58a161168925dfa23cfd2425563a838aba5b0b4751f036788fa12c90ab9ace64051d4b8c911b0144439c2e131b2264c4e644c46a0e732269762847e7222e0b1312a4190912da1a1ce70b44c3c909215067a4242eb160a44c2254d62c1489890c065acf8e87310e8309e09e8744a9413c9a21e4d5398a21c47436c94864f44cc447516cf85c0d6eb51f20296d29d4b5f3018d853c160625a25b4341c3c8dc0e162830f087c7d018882fce711a9c6c242c582c0c4dcb3ade5f8892af2b82c9606112a920c55e0a4153996c0e1f0b5b9270bf85c0d9ec1))
(br 121
(br 99
(br 73
(br 95
(packet 7 6 10 0x10b474516529d23a296162aaa594cb4428f62754b2114f29f55949314b53f25b3785c6c2c48e25aa56282348e4a4e6a5488730e66b5381f6baf90e63141d8da1fc6f27c2eba2ce85c952981a94ba23417b8dc2ebaa507daeac4f709)
(packet 8 8 11 0x7e92922612b11473c8891f2449e4613b97424612b70719488590b3163a12aa90ba9194a856f2d10b2125dac8cf217398e885cbc56e5ecf7c90b12e25d16215073cac6824acadb14909275be12cf167818495f35d8dc2e6eb509718a94cb6060459ecb558ccc9686b35c6bcae7f299089f92f2926f0b0714b86d2a58a4b6525bc6f2df3785a9449e9a16b0b20c92ccd1a0e29724240e4a7b66ac6130510b9289bc2e5a25b2915d4b65e5766f0b8d89cc2c4bd2e2d59f4d16244c99ac69a7d2ca33e8a89892ccc92ad4a958858cde9a8d16e0e21c54a4e51aa994cb61229b1112f3591353b3dfac9))
(br 69
(packet 7 6 12 0x2256aa714e44495893cb65f09223215ab3c8eadc9994b26296cbe1649d0b19e32482dce164a4a399f73939bc49e521cd6f85cdc538879988767a5e124154b13b2925a25b0946b3e4249d2d4cd0b87a948da427e95784890ccca390985cdc53a8246e220bf474ce434b5a9254cc5364e4b83ea0e6f0912724f11a3bf59212e51d6b21071b79271c4fa25d9b0982921266a3d7447667410fda3a9e1eb1)
(packet 8 8 13 0x4cc4346c244b6125968eb712b90921242bf4e88f0879ba74928b782b36124dc8187ca753fa59ac29df24ba384ec0c4c6064fe0b2112e938ae43c24839522152e43e7e29c978492e66b113a12cab96e122071d96889c241f612b164889be4818873593f42496b10b1476061f32d84ccc44e4a8e84eac64212eb184d956acf11a5343aa52a917e54a354e29d9e32464d0c8488792996c2d1a64aa40da46c260aa712d4e8a794a5c2a4fe1858a0dac108e25ebb0953afd4a152b2c243e9fa08e16d3746c24fd54b24476670f08d2a8a984881c24a96482a6928f10a3f5533110e1ea7095848a510e7d2369093784a3552bf2364748ea0e6642490843d9a839fa13332390f0cd7fc849d10f5299309b2a5d627b)))
(br 95
(packet 8 7 13 0x4942b92616e53a94f939c6c4b62652c4d90b2f9095526e938da5c4b439cdc9629c438b12b9fc99a5d370f101226cf0b527d024bc7ca6d4a9d4b890cf41322053e5b62cb42d90b4da761e27c972dc4c488c0497cf6aaa7035a5e0214b0142e6e27c970da55caacbd4a7f539ee36c109b9889f3e53a132b762815e0337126b718b0f3992109d4cc3cfe46c8dadc9097a24e529d06b8287f8d61ad27558dc052ecd137508839e450e6f0920f1d26f1b137a194190a36852362872546e12b75a8428ae258b60ae2c49d2d884ca497654b82590aa514eb739aa492a3a2c49ba9435b3e42b528227642c141885adc5b953310a714e4f14e7f5aa944e890cf47353b042b86b29c25a6352ccc8e8d7015a84865ea560a5d3703)
(br 91
(br 69
(packet 7 6 11 0x2344ba4c90c0444c2c28a8f82a1eb1049a5e02fd2023150b87887c2e0ac108da0e8d809210931feb190cfc6296206d9fca6170382b346787fc047fbf429ab1a2c267e26f4d27e83c0423e96cf052da6df0b202678cf58c848399f1d8192d20f378785bd2e21357a6ac4a5a1ea711d968588ec6095c939bc0455cd6c99492f7559fc2e36b5)
(packet 8 8 11 0x46cc509962b044dd6a1128d30442d1eb54d8c11522a66260c2c5ab3c2d4c185a6c27f29548cf5aa4cb7030c12028fad6424fd9a27e931679fa1c85a0ac108d84a1642d1d8284dd4b0114acf90ad424e520bfcc67f2985826f0b44a6d6acd81862a1622536b51412b88311b47c8dcc536898598acd879cc95884b36525be021ff3f23b032424ad63093059e46c46ce23591b8fac49093f8f88f2af1b35c0487a82141878c51a47d1b809052128fc3c87c6d62cd236334ae47e0267b053610c47c86fd20294c24213215a82c66eb525c0c5899a8992d35c6d2697))
(packet 8 7 12 0x9b85cdc4f829cd2a545ad4888a527d2d80a5c82858a5d0b8d847e0b2716a25b014bc6d3ecd19a5e92144582648c127c3357a2f5829b5a84fb14c913eb545888a7c64af44cc8fc6d3625f1b21d922049d4fad52efd12e6089d42c4388321d4a8b5a83f87982b3485a0abd09d52885cde36c126e2763a1624ea964255d3d16f85cde36b54dc0c84893cdd4213f1124e7f23a4f6229709b9ce4e4b52e9324e28f2788a2ca59374f89bc9cfe11ec92028124e163279b92c49d1e6b4b890ccc29b619693d9bc9d264bc95a5c25e5b3311e908a54bd2c25e96b788d29b2d09e2354f4bb093d9bc9d170904f4869632427563214752e09e0fe434b2c21feb190a3a974585ccbc23e5e23e3b2d49c0d6acf))))
(br 129
(br 77
(packet 8 6 12 0x1627b0cd5e825b0b54a956a8f1fefd2ae2f4c90b147ad66e27ab57fc6c2d6163fc4e64a0aeb58dc2d7ac11924bc7bc6c48b353260afc12ed7608fd64b1c4056a2c51b4a5fe2d445a124254e60cf44fd9b2918e9588d51c97863a0eaf2b90bde0a43d2d082a84db091121072b9f8d7155a5ca446d2948afd0f98b34a485e9341651a61988b4d2446d63095288b11e4dcae4321e257259b93c2f43ea359a7344ad48288323682a1ed753839a8413d0f50827a1d6abd12d57495d5e6f0544b0616b7)
(packet 8 8 12 0xc11fec91fe8389964afc17f29968a56087fc2c7ea5b1d5ab3c8590b0e641a245f86ba2506a7828244835fc2c538831af3725b0f85c158225b29029d1ac994bfc47652a39294748d5384a657217bc148289ccfc82d5cb612d52def3119a8e93996cfd222ff434e61f0b548cf0c546841c2487a3a8f58c145399eff080963259b8ab937b7d0e370b5aadc2c60a21646e6e3347ba960ab120e09554cb4fd3d90b42b258e1fe64a0e8519a995f92916218f2d4aaa42373f80ad4506428d8bf94bfc2df3125a5acfcb62535523ab55f9094b51b02d6cf6f45cc66f0b2127b8c9b394910b92cb47bc866242ca4a8b290cd94c967e4b4a3c4c63c74a3a4b09a6c156e4742fcfd8ed545f836add8e41c48adc4065e31d6eb58ecb59e93))
(packet 8 8 12 0x8db34c13dc949620f7117ba845f92d4b92d7bb3c8ba222528343c8623b574a50f3dc3de9767458b91934b20b0f25f1b0ff5aac4a5b3c8ba22f74badc52e428d90f60846d268564860cb59e296879271f3dc52e5acf5bb1c2d56e2de262fe6619a738d91b0cd8d85eb0506d70c1668a9a36cd39ade1e43c3da0c99a36bf2222fd82cf20a0da6f609064a626b77b864c6c295825bc4c3d854c45926785b2730f5b9cd8e13f8dadc4dc27f295bafe36cd0cd5e92d13eb53357e20c4893151cdabf11ea912b2da36b55bbdc6b93927259c5cd535996c1d9241d6e0dac920a5886d13346c95928f14d5be6eb78496325f730cd3d8c942afc97cb40757cd76e7378db1d270b)))))))
(br 126
(br 103
(br 125
(packet 8 8 13 0xb14644ec4c47c5c8162b990dbcb7134bcfc9a9720b55c93c13abdb3a5e333309acfc4c9634b89b1c65a264e426ca69d25a58cb590ae5ef1709c9ee26213377982c473798b796e264bdae979f94728e8716797827ade8eb935e0644c5bd2d14545ae68624e2e13a7b0b99096e269f1094189726a9b89ac46b90616a5ca2d272f7b8f340c799478988b5cac58f1113a11f4735cfe17a799965bd9d2e1ae5b93c899ae7f1725ba5d5244c47b5c1eece971674b86525516b71ae2c6b79de8e979474792f242ab5bad606485130f3909cc1cd36106b184d8ca38b751d565cc0d8f1d)
(br 100
(br 93
(br 62
(packet 8 6 10 0x25b1747c798f35b9438bc6c12ec78c91d8194b1e6978d88eb1c23d0613eb58ed4c19c6cbb2f09f20e9613eb988bdc3ce3e16cb7106f7889398e88ba7a8327af3a588b23b1b04ecce2f3909396de641c440ee8d9992779c26aa2344e88f27672751064591e22c8f11e8d84ad632b10f71ef1b888f74f612107332dd1b0b7849118dc7e960b2a370b391ee20c79a5ede2cb6fb6a23439689d11b46d144f91b4b91b5bad4a28b59681ed2e5b4ed9e3313)
(packet 8 7 12 0x3dc4b9dc4b87b9bc9729ae441858c9427507217f9210ff90c2463a5a25d3b134d9172273522f2d08d5a8b537c85722d4428864851b4b4a697a185665a88ae413b174d91727572b1aa9644b824c9e8913a2749e774889717c798a5c4e12214639ed3a775c84cd1b4507fa356355037c6e274b4dc7c8d94b4d9332744ead57205d96c5c7c84b4deb55cc6dee20c4bc242d8799dc14e66754ea6c1dd3a1bc226669742ae5628f04bc4d36224898aa914f823d522a5fe730734fa442a84c9553eb906e5b9572de44a5de6063d965b6789a6d1a0dab926442427b25479a5fe4f48f48aa422e89c6e9644d329b4293d11e23d3e0ea8f4b89f4748f55a447b877af8775586f11e23a3d37a24851e63cc80c0c4607291216268d4bae56a6b))
(br 90
(br 101
(packet 7 6 9 0x2dc5267aab1171fe8d9ea3c5591e23d0f270938d843cdc58aac39a3e4e7f0a98d8b121e4e8b13559c8ba4e8f8482227fa19114ea4d72f723e47c4768654e7b1b3590921288c9d0e0b3091179988b835a46374349ae5ee97)
(packet 8 7 12 0x1c4690fa4f4d297242314524d7539e9cc4783f23cd6930933e94b14b8fc6d2f1303ec4c18e7d89ade3a2c5471625bc7490921468a750c7d58bfd162421f562ff0a1d7e4257c90a3216f6750e5b6589c75570316e1f27310939b1d4e0ea4f2c4639fe6ba1c88a261f2871a65a1f473162698492c10e09cd313639ad2e21c9b94e11997a3d8e236531ad2eb91f24657310e21d1f612d853cf49e9ae362cac725c5b12e6b97c2447c8f9ae3650d8f134993d2360d7194383ec9c7fc6455cd71b9e8b91ad4390a3453897a5be435c49ae6324653d31c9ecde1212f3314e4bcf6372f14e1a44f3e8484b2692722a6327d7fac516f3))
(packet 8 8 13 0xb111e11ab94bc5c1ccfa22c9306b4b9cd8a0349ee96ad0712362d9f58aab89849c2425c4f68a4f6aa7384c5c58c74558b78dbfd9609762c74b28a1d14691f562ff25e12120b14d78ea4c44c899ecfa25c4c92eff62aae061cc8ddc4aa9095c64ab709e424ea073a5a9d8a4951b44c4264b2146e24424e63d82b4eb19a5846bfc7f93aad90a276529e4deca4dd8b2f11e628232ff45adcfa25c4cdfe8b4393725d36b179aa42f72f2f6a5add1f02d9f6720b6475327d4eaae262ab1d09d7faac4e8b98ed96060b78ca2c485fe7b226f91fe9b9274588c9f44ea1d06b11458ca275b0458fa9d0654eae6321215499439c940ca8f25e7b8ca761216c2c46b439194b4fa8389d95e6c7)))
(br 140
(br 90
(packet 8 7 13 0x1f2932968d87ca3a7d63c4c888ad7c88faac46a3a8f93893a4c8eccd1644456be51d4bb2c3fd1e23e954981ce3e952c6a63e47c93d7fa4e3609d7c88146e3e952b2b1998474f94e93c1f497b5d3a35e36712a68484bcf636b789aec276ca0fa4e517655893d2eaff8885ea7496896b1d6f13156b18ec0c1ac4796535be52e1265b182970e61029724cb649c204fa975da76de59425d0623d760fa2fd9516b17f88b524b29fe831092580b1acc26ce832d96f09ec24b767399495653d1f258d9517279b889be43fd1640c539a506b10b67f8aaa4eaf5b12d899137c8459a5636563837a3c23ca60fb4d2227135a5c48913889274cdf2930b188897998ff26e5d6af119ea2e36f3)
(br 93
(packet 8 7 12 0x4b86bc9435e5b654687707b35ceeab09963a0c6ba8a974e823b6792ce47f89b4e84ec74fa1fe0de7fa0e4a9d6bd949f1312e1cc40a7c3e8ab489d5211e6a28990e63eb040d2b7236993eaa4eb4d469ac44d3a0b94ece45691e27573914b9391360de7747a751a2f444e96379069b9284bab4378ab95dfe0389dd3a59419592dc4ece52e9b0b2a76262750611eb73fd1a7d3aac415d623fd8e1727b1e66b11e7317223dfe33a5821a3d2107d4d9634d1961dc7e3d87b3e892858cf64eff47a750623b2d167a383ea7627391629f2968f9cd560e35525a474bd4ece44b4712e51e1961ad7a9b0813ba3ab912e44308358cb34a6d6e4e5fe8d0ea23c55429d66671f7c89b5eb052e95)
(packet 8 7 13 0x4744756e1f5628b11d45b2c498b103eac476b745c0c2231b3991d23a4aadc11a753eac606ab06b8992faa844e3a32d5ab703da6d3ab13a82e6221a45ca356f1d0f3438690d27b4dac52a971455388d2ad9626e9b16f4dbccab8d899b2c9384abe51af34584fc4c4a895266ad7ca22cb133a5a5e1ccff3a87523ebd2342e6229f0faf9a28751729f1723e93349e3ef907b9b9363fd671375939af52a0ad15a75acbe4bdb2bcd2e5941fe955ebcc4e89d4ac4606c11652dc41cc441a622b4f9474faab8989d0837faac0b73ec4e3b6581889be4568ad4e84ea55628328a39d6c7c962274ca1627d16216cb13ea75062271d24ab146d95e6c7)))
(br 90
(br 155
(packet 7 7 12 0x2b94c25ca6932e62c52e23b01c1d0c3dc2425946cd47bbe48b83ea366a46df27348888a364b9437ba4c2b8ff2e51a8891b7c9cd5a3dc84a232741856e2259643278eb2c8898e4444f4734bc244465a15958cf6125b087b18b7be53d484b69312623ce64252ecb0b3a7e6a2c62259e3a2c6ca1f448a7cacac67a8b9385312f2f0b18892f5ce3a2ae53123739ea2e36f3)
(packet 8 7 12 0x11345c4e91379a341969d849091af1379af43de2627a44d56d72e636404406fa242978daee5f110b9275962c2b94e60642539979090d2b990911222b918e65576b2ce6271d08bae52a45c8bd4d965bde6564262a1ae576f78dbe44f4b9888ad3147c91749ec66b13d88c0c7ca3e6b8c52233116ec7a3c4d560f941ee6951498b91749c5baaec66b22e25b1708f588b11f92f3fc9f0941ccc1fe8e275f27f93147cd78d83fc861fa0d6f135d85c909a9898a728d2f5fe888ab2c65d89144a544ba1df2732a608792be44789d5d83787f53398f909e811a52f1784917058c267b277fa0d9616135a5c4791313e6b0ff9392788a3cb61628f046ae6122af3d8d9ad2ebb1252c27fc9e1226b3d8d9012367fcf6228b2221cc7f13d93a742c64eff848ff4b4928969a6cac789a0de74b))
(packet 8 8 12 0x9d2229aacb3918f1d0b78ecc4568b3df6022e42dc80a55721e46b165a7b1526a98ec0c4f62e286b93e6222563acb089d955a3e46b96e22359236f94255a65262448bd1315ea26b246df2956090944497d542dc694ce3a9554bcc4e4f94a81726b4f9942862e4c31b7b909264b989a141026518572204309a43051ab94da569a26c6b994c72222153212b1d46ae64227223a0f76f9ccd49f1322e3e442a4e360533ec4626f70b93d87ca6d02954eaec8b9112231d222c19386b8b14fa5c476423151d04f4da7a18b1190b06c67323a63a4e3623a88c9c50e3a9ec6c31cb0c045cc863b03296888bb2df39273658ec4e5aab)))))
(br 124
(br 93
(br 100
(br 123
(packet 7 6 9 0xa71424ea0c32c83a3d429312b62a7ca2a3645d1f13b3d84842d144d63e9d46e269107720c97a9885021a150218a534ec4d3e1068f49abc538a2835d2e92854b9493781dd6a8f4f82751e4f50b2d09ed854942c1526b9)
(br 88
(packet 6 6 8 0x1bc4f90c13d1e1268f4e89d2668f8b9dc3cd1e9720e2861e479554d47f86349c241dc5f5089347d150aaf0972a9430f7354e847b1c378f6771129705f8f86f47a4d0ab9)
(packet 8 8 13 0x79c7c8d877274a73d88b9fe534fccc45d3a7fcf43ce3e2ce971222e45ccb53a539ecab8b53152e9f998a2d7d2d13a611fe2447fc953a25d0b1912e47c11a71b1d7d4f0909765a861364b98c9f99c5e7a6b18e46d4e55c8da9cc7378611fe55a440ff46d226f538654fa340ab9cabd12c5388771426f22e84a7c46d2e13b17379ad0a2362713a5cabc13eb91228790fa1a768e24c92d0eae770a126a3e9e8931025962a5c6289da1a9cf7130c216139986121562ad1f65488610ab928ab0ab57a3e9291449251561b51eaf628a704ba2572cb0a76984b4c2b94486f27cab48a3d6a0eaa1084a84d6911a66393384a6c5086b212a14091eaf25a45c63a4d3611e9357ae50b05)))
(br 85
(packet 7 6 9 0x23ad324e26469a25af0522e34caf8e8c74e49c9ee631323253450daf638285ce972723263ac6361435266a575312df39acc3d4b89c7c12784a565a2c7432c71f161abc5e0a222a2aaf538790f45c878af8bb14b11197f8a735e1e8ba55a643c2b61f4309d296896b9ec2bd263142bd8a9f9284e8ee7b0f65f2821dc8297cf68998d5e273d)
(br 79
(br 78
(packet 6 8 10 0x488ab3d123250779a9497bc3c968958c88d2868c9ac96cd44b4d6650f6955ca5c8f94e1d4999dc498433bae424c2da44ba7347ad425a8f16a96cc49692d47a55223155ed3)
(br 56
(packet 6 6 7 0x15d22750c2951ef0f1223290a0927f9ad2a0a71b62a5c2c50245dfe1feb1aa8f713d2d8be954782ea5425d2aff0ff2271b4aabd8ad3)
(br 45
(packet 7 7 12 0xf72ae79c1495b4c99862cf50a45d2722e93ccca18859ebdc358f7a18d362dbca62ce971a64ae26f73d92b12b172868524ef30d37b9ece64ad3308ca34a4c167a49e678f47d14224ca3dc4488932a5e0a14c7b4a847c2423e8a15428b0487cad2a1744c9825323e0b3d4683dcc28f5aae44793d8c9a6ff)
(packet 8 6 12 0x46c1ae367307bc6ce74b0cb2360a46517a2895c65fe2331f8d9bc45d9a488cd428f3399177fb4c266a18d89e9cc1ef1b39a86960d73d1eea113da2c14de45cf33fda62f11f8d94527a13dabae60a8d0ff99a8696254c53344a89344d0a66c6c112cd3288d06b9eb052ab94b8a2c6c99bfda64cc7fcf44d87fa54e6a10f6304fe2f881212851824d9727f998f70bf33398cc1849ea360a11b3dcc28f5a8ff46c99429bc6694258842a3e7a08d9dd2acd15e799fc7f9cc8b95e5cd9a8562b4c628853141948562b36360be951adfe2d48d1963b8f614d02955ca5c334d))))
(br 88
(packet 8 7 13 0x4146385b47a6407b23ceaf325847c5cde0de8f1e685086414a6414c62878f25e6379855414f6774085b232717fa5c224369dd2e1dda646c20c8f42c644b8ee1bc836388d4c498bdd1f0520a4c4095543c87a3c4790f799de8e17347c15ee2329d46c879fc8d919978ff46d5a971268f8ba6c51c98b1ca3895516867725de623c24ed23129e978c88f0c67f0c6498853d9dc3cc7b4088949a5c2662e23485499be0a22e22f3d46d542329d4b95951c82a4cef3169ae48289d698d3b188309726c42a84aed37f89711f0534d26af)
(packet 8 6 14 0xa713a1a76f539052252eb914e43e3f1b1053368ec70f620d4e5090551553266446a67b14941612a2bcc7b81ce1327039c265a47e0af737857d148490557ccd0628f2b222f769a4d1e43c8bb4c879176991725d648b8cd4ba4c4664f1f15e92857a265af78d85392e97843eb333227472bbcc8791b44da62be227b1198f887c7ca589ba2d1e2634c1cd2244d37177b9bc0d3ac8d3a3a5413646cdf2548a12f7968a115e958ca4d3a236972626f2228d93110657898aacce2ed329649d9a52c5ad5e262c625ede6319a938fc65febd)))))
(br 105
(br 123
(packet 7 7 11 0x1d447865cdc3aa3d26a12c42f4739b8b490ebd28e55e576116195cdd1e9f13d2e5929c89bb15af1107d06ba75372d478109aba3e6f2b4fc3c01c458a14bf6f2da753e13e4c47d58a74f71313e52d25b58a72758a514c5978589f42574543a859717)
(br 98
(packet 7 7 11 0x35c89cbc6b889aacfa4bd272b0a779887c141ecc31355829d9b2b49c7416357c091766849cac4fc4d1614ef325849ac4a492557c4cf7470a7066dfcb69f29a3613e53c6e622aaff2aa53c6e4a46c4395f10e4b4b8972ceafcbd3f7f89ccc6687b226857f8cd226ff4b88722f612560f2854399b455384ea1cb10e612d0a9f08795a3ca3a267b57845cc255ce725093abcad573d)
(br 153
(packet 8 7 11 0x4f4f69707d2bf4589a14232874784a895ab96d3eb503dc4c8ba264f5658ca1d92b91130f74b4d83d92a770f68707b9892d6ba7cc22276525ab916747d148d91392cc50a23731131afc4cb2967a2c652ebd097232855c9610b71b1422d85b4790c46423cb68726ede46d9ac14f8970af47a740b69347ad592a711924a8cd66264653d8b90f46c8c95725e369323317aa89c94ba2d9c19b558bcf49e959a285cb36ab193e86066b5f14b4e87b555ff2503d90a79a2c654214eb90b54f8b93dc4c2aaf32be9fabc6c57e264fbfe62b1)
(packet 8 7 10 0x464578cb1177fa6cc325032d3717a588b9e59b551134e63a55656296593cc51555879ee327d24a2148731c92a32ff6591913b1304da364aff3da8429eae27c4f9ee2631c52cee9b296870b29f7f9595d49bd561f312c64451345eae45c8ba5f5525e95a3e8a0ab92a63131af17b791119a52d37171175c91766d54336568c94552e2e0af7fc6497c5ece7d26aa5885aa95752d0589853d5e3255ccb87cc5633d))))
(packet 8 8 12 0xb790f3dc7c49e3e4dc4cd3e8b17a4653e9760bcc2bc93588a5c6c43e3a333390aecd61f1b8faae2616c4dd271d20a4c61e0baabd2ca5c9c539163dc3d634779b1c8792e414878799bd2e9f5e98e1fc87a369b10e8da5c4bb24638c7a18532969102bd8e6f0f39aad6a4ac4dd2b6321e43d5f64ccd5e2ab0909766c6c82b1d260ea2b52e7313647c56c452e87095cdccd5aa4c5c88f0872869396ae52e106750730e699a5e2e4ce3e8757b25ee2ad1b12643ccc46e668b137498a690e43e968f84bdc11f05262b54d821e5621c1526474126f78fc1451d362e441cdd3f0f3f91b11b99c6516cd0ff1fe875095647c8fc648fa8f3749b1c558ab8d8870f70f9986b07b8788cbfec74724a24a8f8bbdc8799a21d1f3341abd62cb)))
(br 121
(br 96
(br 79
(packet 8 7 11 0x11b236b723621e22d316a3991b1068b6b84dc6c8d91b39c45a6a711b2364da9da60813ab3411b98a04ae954b88dcc455cee26d6e8289d2e52e6b46aec5d87fc16421495dc9e1e504aa89ed56635705326da6d78d845adc30b4c4689b262814aaec39a7633330e62373725dae21f2709d1ae4e4148199a5d9629c9bbfcb792ed713144b35a659c66935566270f24e4b94d12f594ac648c8a70434082fa06de975c8b749c977fc15771f069c7e6a23284a5447dae47da73705d2aa958cc6d7a04bcf636d71ae5a88b9397624e5710e994bae62301)
(packet 8 6 11 0x1354eb4cc709718b03829056391b2748d92c97ae497a6da6a707fa864e0735cb4ca15383eae46693a894baec47e1e3344e9dda64649b8cd275a71f25f016b84665e95135a48cb5a8cb232d74ec7c4bccb5ac052e282829fc465054d8f69753919165a2d1c4168e4a9270aeff509fc1cd42a70cd448225fea1a69132553a975daf45e8bd348419cc5acf43ba7abb16a82911508ff44c63c3c50c6d32c5a083ea5c3357a2e45ccf623010e63e9323fd2e23243d3227b0922502951ff054daed1ab7))
(br 152
(br 143
(packet 7 7 10 0x41417d5ecde1ecb026d127387841573330b982cfd1b4badc8c858e6f0f25d9621e7306527f0549a5d6ea911b3791b4ba0a28e9d87aec29cb3a7d761dca70a4a366a12f2182a242ecba9d5c91b0895cd8c5f6bb3709fac93997a757a4dc9ba6c566c69f172555394d89f13f639b9dc21572a70acae6ce9ba5d62d3)
(packet 8 6 13 0x11d2ec3986f5dc144e96f0f14e29d76d31a643c2553ad31fe485a687a357610f81952b714287aec4e4a5d56325fd632274b7d8a5d561e242ab8669e6ea43ec6cb82b1c485fe4866e3fc43d72bb21e494ba24b393da6cee0b9669259ca6d0e2154e20aa5b2c445324450a890762149d2b890bfd267b63b4d6347087add6225eb92422af19485fe14e4dd5e36b16992120b130b7aba9655d2e4260a4849087d4fa5da6ff16e5050f2fe65d7f4db4c4d5325fc63cbe994fa5eaf1b5dcf4878b903c8534bc15728dadd6231458b2c39882c3d1221f1b242ff58add5223ab92366b84fa1e954eaf421c4163b5f5c84d8c5ac89b49d5e36484a0c6dfeb16990f236772962761e8d11e1595897c4da4d473b89953b4c5649faface16e892367fa7eea3fc8dd342f52a27d629daa95f27c55d12ff82a5d7733))
(br 159
(packet 8 7 12 0x2f43f89d2368f6484ea1d2eb506684eae4ef4713ad78f91f4848d91d5cb36023fc495212727ba39dc2432b22355a3a1d625246691b48490c7572554fb58c041f63dc05722f426e22b12bc7d2ed3242173114865648443c264a222732227daa444d262232b21325a3ac58ac708b43c41aa495b1d621630505b4950f5887350b1d8a1cc326028b18a325164251363a0c22d8a8fc3d1223a95864d56370120a24305236b54dc7d2eb7)
(br 166
(br 75
(packet 7 7 9 0x2d41ae1246d9a69ac44264e21327b7919213277f97555e36bb24e2eca0c6c7dc867a20a415ff212df1ba4ccc5d8b72cf2f848b935d6719a4ad7247563376985eb5d4526e5eeaf558dc0413eb96585bc16660e6cb1f73304ac9e32bb4e85bcdc32f758c8d79bdcc4f96e13f6b8cdbe3627d332ce4157213f59137a4a72cd5e8cd2149f58dbda71f)
(packet 8 8 13 0x47c47d6abd04e916835aa9c5e882ae5169f1f611e2d49e94782b3516b11f71f93b2c26e9b5a91d16a9b4b42decd9bc6ce64cc2933382b349b9210c5abc6e7a3ee66b545adc8e89b92b7dac68ec71573b98e44c5394925b1d5bad447e362e5499088fc6cc789b245b93da5c14debb26e4f435eaeb99585ca1c5c9747fa7c4a98eb19086bc0429c9f6bcf63628efb27aac911a2cde3ed317a51d9610e8508742a74479422731f334954d8cd19a5be3ed74faf4425362b64f51c26c938dd5cee2e50eb169858b4c274de275a6236cd11baaae6ae7711a51d67648732375737a9d762962572112b36a131958d1d8e7b))
(packet 8 8 12 0x4851b1f6932ce7db4c46cac890b5d26b969a9c3264e185b28ff82c66aa43c90ae686484192a75cc9ecebb17a4b5762d56509d065a3482b95ab264234c84ad421573650d3589554aaf6322b2d78885bcdcaca7b550b5648955eb5e370111f2c44266e8f1522931f66ade1e4848783ba4e3ac5638c71057fa3a8faae6f084ce63a2dcc796a930f5d8878d729e571120a4153213d6a136cd588a75dc84878a2a3e6e3b8b56b84149e41692b953c7da623a7f95959cb3ce63ed31fe274b78faec58890c4cff5d92f80d5c5165a8fc3c8e890a252d5b91f07b64a7596119409fe43c1dd93195ca74b3c257619282ae482bfc80c7497c642c41ecae3187b21ae6cf1f69ccd2f5b)))))
(br 127
(br 93
(br 100
(packet 8 7 11 0x90a2ed315757c4ca08a72dd1790890d8c5bd7cd3889171a71126669c860a0f6165a0c86af130829f642d3057a24a6227393d8a0c8490a930531ccd2f5b0af23eb92d2469f62613da0c4e222968516eb525e14b29a153ec59088bc445385b9f65e2153f21828559f48d890dbd5f73041dcd5e20d1b34a9c40e428fb1cf61ecb51659c91f5a8979f58a0fa5f23eb527c4c249655553a4481ee273313da0a250a4842bd3e7d629ac2bcfa15e2bc4f9f46689429095ac152f4d0b1c968e5042c62e92d54a0a5c84d2e6707)
(br 85
(packet 8 6 11 0x1211213dc144164244c44c8623412624c60e5a4c11578991ed76989520e23626bd0a6cc627110af83ac632232c10f61ac920fa69298532128c9a48a24f19b2d34568c729d1a4c5620c18bb4ca6103639f4f72182d1c4b91ba68a48b7a6c142de0ac1b191b297058989712e8d8973db5da71f11e316821aed39a86994c5b828abc4c6b92b24f6382858d8b21a0a26b6234c50c5898494ca7c18a999088d106b5a59494260a48462e045a84516e73629f682892324669651cd7b78955482d92e8d3e9ee9a141b7c6ca0941899052d633572421a7416b9415b97c34dae16a425128d5ba4e633d)
(br 88
(packet 6 6 9 0x233031358ba4e4148d8cd541bcb7829a60f6abc4c82ccc50b4d2f5b26612ed3266849a70590888c648cb1c4e5195ca5d3b3129652c574188312784d2c98c166707)
(packet 8 8 12 0x1094c498cf483a62236899e846e633d88d04468a5a56221528d0b65a90941cc4988458890344c5563773a6a5e7b19133399332667b09b999cd1a5cd310ea0e7096285493184ccd1ac12d85260e426628d07b578898490998cf506098d5d131315f0313d8b91f98a422feafa493112198a4613334bc1409f4aa269d9c96105399c1c97cc61244c8991f9ca2244d25227116094b08f8d92f89a7662d72264c42bc4e660cd44d245965f398fa5c9aa92526aa47c4e59b55a6ad317699090adc2513491494c6665b11228a27e4ac1848a141e936382838a9a9f069a553e9d10782d94297554e86f0de5253e8d20a4f96f5311e4fb4d8212f11ecd3ad3435e5e9d4bc7e32bd))))
(br 105
(br 88
(packet 7 7 10 0x2429bb14ae9419c9394449cc7c3d8b59cc859246462d3c1bd3618a892991f0ec316434f3db248fce52f5b242486662d3610c5c2d949cc94aa8ba55492ce44e4cd92964f719a3cfc55e32242979985724215c8765a4c5a87b3b83d93d0e9ba38772de872ae4de3e2147ba3c453f31)
(packet 8 7 13 0x52c27e2731227391139c89ed2e42c911a236975e890913a494d9ccd44687d4c53f110b7ab7394d9494658212f4db5c65a7e62bd1ae2ac2be8a2acfa7ba6b253a14927d94a6ce44ba448d8c73db5c525829f2c614ba6a7e8a28a4269b61888cd1969f2c74711b9ab5e9214b41536d7988cd167a6d2e72bd13916b21a58b9242b58290525d3915699c86b6c944c7c13ed7a68416629f2d8b50874490512539a1cf6af0a09e4c603b9095456e42730827d2668fabcf69764884c94828414c2896b92504e9f68e10d0912e7dadc84adc7d9235cad2129284ed1c3992f5b90b26ca7b2420f297a68979884c99255d2f21add04578773f843b04308e67b1fe8e4143e8e74d0ff3112a978fa7d56c5))
(packet 8 7 12 0x99d2caf0af64814cd2b558a5ca594b64b1c2c74d8c962a5829b73a0a4c29e82d79e8c529657c7c1a4a5b141ee624c6371f4bb5c6b86127f4ba38989825ba374b8fb1e26ab105558bad2d62082b152620a932dea7a6882a9cab8a5aa458c66ea35e36b598ade7a3249e9059890552d362629b13158a2e26b799c0c64a62041a4e62c708cd8d06afa38b1cdc9ba974d3043069622556732965356f1b0c9183639b843d0d56af0b7a5849c14ad55b1e3ecb)))
(br 130
(br 85
(br 143
(packet 7 6 12 0xa4a870f2a624343a6c9c8b96e23cb7ad8b7608c72de6363073b1bec3190f23a06f84c3e86971530a49d4e763a6abd12212971094bb1d26cb031e935b4c61e1ee7e5745243dd368b6f5d8c7087a252e2cebb3dade97131455388bd8c4c6b245ec76107760d15761dc9fb79454fc449194fdbd2e2ec87b5cf6053b1aec26ec24fee74b0de970762caad1128d5ca9d1e31cb78c944a5d96d3)
(br 158
(packet 7 8 12 0x1af4925cc1132097ab94dae40cabcad1ed321242552213275792b21f3169ac411369578af3d844a2c96a5c5852eaf6b8426af2b29b1715b87a2f53117a0a124264a30b1398dbda6c52564ac2d4fb096495711ec910935c4c96f62c4e5a2d37f55d6395a4e89ad8b708d479092132b628b7b196d822e4c54b5092576398869dbc2df5789cc52b23284c9e9abb)
(packet 8 8 14 0x11f0f2ab2712755d26d711d638d74264efb087988c71af3f0de23a7384d5e56d318e35c4bb1d1625cb792ea76986f0b72fb1c2635737b5d77132426093e41ca6cc63a29b6f2d47315e90a7c2d69b1d2aa5a8e646457c853e46507233318ee34ea1cc1758bc269240d1398dbc98a4a2e643610af6989587d98d362645c92a6313cda7c25b4d98909a4898c0cb7ac773b0c751240c5860ec91138486b98284a36334d06b818bda8469b5e5721b284fe13252072109fc96126915e0a6af263135d8af2ec8f2627b08984b05a69f02bd136164a62103908c79f9ec2bec289a488984c758a18ead226531216984398f112572120615295b4c669a7b13551426c9397f95abed361889694dd2523a5cd86428941c22421d3e7b6983dc2423ceeb95d8c721ed365cc56347)))
(br 91
(br 93
(packet 8 6 14 0xa5c7cb9aae47c58a7a83b1cac25c8e915130314d304658975a492af8c88f8afb0d340d6954f84da36cac18484d97a97648a112ec5e0c89da43586b4aabca4b341851a7d4496329284bdc4ae9acb12b41d06931072f445c5ba5a1e9f28241e92892990732d073329b03478a4c748fd348ec1cb188fd8d0fb9cac468c129b09a590787ccce74509325c8388d3252f133e84be967525d3613623533311330710989a5d9ac7)
(packet 8 6 11 0x13311f87abc508c98fa5c6095e192bd09557ac52eb931c57852e62830c141b158e24c49abc2bd2625caf58ae6665152112b22e8f31ec68329a2e65b4784fabc97257315ca4deefb022a3eb6578474d69721e73293459981cd73092c64bb1d262323ed733311e23e8e41e66af25621f6398a3ec758884a544c61e1521ee12834ab1c44931998ad4992121f3158ae4ad90f9694d8f9172c71f95d15eecb09babc1728b0c6af95ac52629b57172c15387b3044de420f6c78eb142bd8e485124667e2e4486d28b2a44751eb598ac68e2928ccfc60823517318793158ae66703))
(br 88
(br 99
(packet 7 6 9 0x40c8f906d303dcf6837d8213317ba0d963dc658f7471ee4c47ba39f420cf69925da6872622bd312132f23e97192324762bd067b6984866234e3f1d10e19b31a3a0d961bc0fb1f3dc248396398bdd7693)
(packet 8 6 12 0x4c4988874d842702556d2714bcbc498934b8cd7b9ec8baaa21c3dabcfa465098fd1415eb4a0e9f4288f909a184fc64fb4d3d82aa772bd2e850afa694d19a9f4b909325ee7ba9aec578cd2bdee22e5da6c988429ee12cd0851e446667074fabcee03fa25ee0fe8984b3466a62d30da2788ca0e0eaf43b2c7b9196695e425332bc84a675b4488b25643bde6225c7b99a7b084b26669f0ee0de8941c446af317ba4d768f0939884c4f29f24cfe2669f0fb999ee934589f3255e10a9319289064d1d0e7b0c63250e3dc8fded261f66321ca615f99d3cf6976989095f4d13f312868faae124850f649d6d1234c69ccc448de4fd1c69bde627728a98c1ca183ba14242c942a24849ee6f8b88d2624853137bdc1a50a89498954fa5d76b9))
(br 94
(packet 8 7 12 0x40c2872d7bbec0b999c252e4244252f3111d8488798ad48793ec1448a109b47a0eb51334db0456a865a52687992977bb2c4b898ae4f61473dcfeca25cb52bc9f44811f2b8794527f498fd949796a4fa25ee2bc11f3dcfd5e4fa3d8ad30f65388d2828960883a4c608f68923e0a697ad8771af310af4c8af64a5d2656cf7534083d8979893112f0910248b26c2c50af498914f9431229f2d284a4f1e1ae931ee9f0506c2adcadee4c6678f2d856d234964a251ebb)
(packet 8 9 13 0x4fabc4b88726669a3d36b51f60b999a5d962d41ae895c9175ad34638af2b4f73f17256a5da69320623eaf126976990325e47b4d6aa71215787b63834ad424c439110fb21499a52eb91070a639a5c0ea73569ed0eaf65829f2b3989325daead14e0cb49ab52eb969bdc23d1640d5e2b48e9ec25d5a25d5e2249715f1fb0a3da6c52122bd1e4857223c45d0ab9057a1573099e84da04a4a3c29d6ab911310a638b814d722868fae596b549a5eb60cb26ea64788f1f4855c9bc5798e0533e90ab55ca4c17d0a264fa5ca7c5ca3a23b21378279a4478af7b82163eb94b8cd262153e89073848815797211eaf629ee9a52d3313e57c660ebb)))))
(br 136
(br 91
(br 137
(packet 8 6 11 0xb52bc7db1c516324c696bb11b5a9f62ac0d7abcc56b035385aaac46eaf315dcf41923da5c3252eab1315aaee9631df71f10a4b96a29e40a5c106896391b3ead42d27d4b98ec95d8c713163a0cb38c79094798a2df6f711b5a8c7a3827b53a698e8323612d29d4c254963dcd71b3ea5d7652c40d5e43d147b96751d06c77d847cfabb03d9b542af0348fd5e2bc55d4741aecada5cd643a24535126484a98e611828b34ad556c5)
(br 129
(packet 7 6 9 0x55c849b87dd9e3ac51375792b9f8879757da2418d36b598ac45a976628a0c8429c7da6e895ab5e9a3144b4a5dd52a62a2420d4e2a68dc6536b598cf49bace35c8daec4b6ce8e8c51f68925d62afa68831732f2c447486ac92b58abc95a5a8e843a4d2eb59f8b508d26d6a8726e5ca558301)
(packet 8 8 13 0x10112e63c7c4b8972bd2a2369780844840a552eb58faac2b63e57b2c6384d8b687c7c57bdd4221e63a256a0f6955592b14c8d9ac4a835ad4b796223b4d4aa26369b4baec4051f3c90147cd6044b15572123e08d9e9ad571b5d8b511d46887c048ec7d6a8965880c7c3267a6b26e809017bb2cab88d5588d90f50abdeebba99cc97a8e4c455cd7539e8af18e57d1c95a624c67abb0afa6c042a6452a74d8bbdd9621e80dbc97862a5d5ef715ea38af0ae35b058a182af809317bd8df6832020975ab25319e89b55c11f2fa555647c84cf484ac6636312f1b5d88f9ccb52ec4de3ec73dc4258e16a5ccf6362d4b97ba5d965cc5ca2df693)))
(br 94
(br 93
(packet 7 6 10 0x4b44c63f4b14211e3053f1f69bdc3dc34e8f314981dc699fc469a67360c6c8f9627ba3d3e9b15611e812252e07aab1a68cd34a18a6c6eaa2334d8fa5d624b557233471931f8988923e4989f24c9699263a189d13a1ed8b2d89a5deeaf0d34994f57d2f3d84a9ee93478699ee362321844b63a7144c4d56d7)
(packet 8 8 13 0x81a369b12eab0f740d36c12061e4b9ac88d956c58987da4deeaf08708f21e3e7344864a1d014b88494b439cd01608439cc5c9934d212b5136c104d480cb6a673438732e526977bb2c2ae2611297588c94ac3d8e6ab0a63da5d0e2bc25a7b4fa1c6592b13643cc45cb2d1224c50a629b232af0754d95e7721cf6b1a384eae44e8976b97522f554dcbc46d3e46d5651cd73dc4c2acae9179ca6c3fa7c9ca364dcf6af2b843e631b29624e8e7b3b8b7a7c8bce52eb18f88bcd5590972ac449554bc6c232854e6aa629ed5e25c2151b355cac6021f713084d340973db5df7539b89f09f4e9ee272d13e2de9ba4d9657ca2909a6a7cf71f2b65c95b47dae4dc8fa73454dcbdeed3))
(br 159
(packet 7 7 10 0x31c7bb4c5c8899ee8fbed8e2bca707b58d1c1732fa4bdc5065a95c05a6871135c98e47d2f0a712e9d23ec7578855cac447d72f769a4c89858cad13698792ceb1808d3226878f91322669ac458a3c6384dac4184873ea3e9d0e6c5699ee8eab)
(br 166
(packet 8 8 11 0x5bd438d8b946da62751b34c5cb2d2632c578af62d044796ab155c5c81855962d3298ab0b97bad596870ab2e5762acbb0931cc1850eab3e9c58a0faaf0fad315e1f5769d42a7c5797232d1a0f765a768a18e872ecea34c25d72bb141578b922e31c7eaf58a4c26d7634ca2a755e9f42847e2658b4c2753ebb07b9a51e4e8b10ba34cca9f42abd8a26c26ae45391b4d9a41a58e2c48b9a55e25d962c51e930e244c604d33da091f121b0d1e3a1a632d5e6915e0f51e7d58aac5c8af256d3478298d2af062b965a1d6a8915203cd15531f0fb57bdd3a0fabb0c758a1c162c78487d0bba3c26e69d3a847d3620d62d3069c7d72c710181839bdd037d8abcf44f63627e3eb169abc31d622750912eaf4faed0a09d5d835aed2e2ad0f132aea089d44858a5c4b6268769abc226492368557b5d8a7b)
(packet 8 9 12 0x1430fa07daf9ed3b1309d4981eea69d43b2c9b83e9ee26d30c532c62927a2ac55e235af0113623d56157135783dd728ead458c3dbdce6af6585c9ec3ba4c5391716a58d5e26ab5d8d70b99096235e5e9311f9087b8991f29d62ab17225eb923d6a14ef79c810d8aab19647ad4c21f7350f690abce68769845d6255d2612f3ed5c3dcfa7b2ae55cf6b922e316aeab89aec9a90f9e826b4339a1deecb0874e6260f72fab8d7172877bb4d2f5b)))))
(br 139
(br 100
(br 131
(packet 5 6 7 0x11b0a5a5caf8094b0af11a9d43a5e66cb099d544ea36af2e562161a5d1c5ccce26bb)
(br 75
(packet 8 8 12 0x163092276f09f4e92b3e99632da735226525721a4a1a4d96b50835d91b32da642a43010b95d8a0d256a172d3292bb11b2866b5da7c2d612b19acf48f8695593d3dcb7c6c93849d3e374318a8f841addef131618484288562abe82968bacbc13eb2b1aaccd761a48d0b93dd761a44ea7d5e8512655434cf6668f88d1099e972697bad5962bc710af1ab2c1631f4092f5c817cf2b946a142ad0e0ab3894d5ec569d349989d062d055e156c50c52de272196a242e50a2ad6e47ad42de26f75d85da4c4391d84941578b7d4d357b9cc2bd1e3986b282f7808bf9ac5cc85262329d2aa25d4c2d4e74143ccd975b)
(packet 7 7 10 0xf75b8f765ad40739ec6d56404b77d94511f55ad4349454fa1596af13e628651395cad4c53889d12134ad439abd9615e9f126b91ee7342b4c486ea5096716f619685163eb916e5b67313a59452ac23d6a9b2265858a34d0aafa0aec5c8ab1eeb713339b2d6a0e649bec998a0c044ebdce6cb57889cb40c557c4e82ab12d7bc3d775b)))
(br 131
(packet 6 7 11 0x404af2964248cb345ca7666cb029a7e661270113a167b0c244ec64a62bd27334b89d2322766745232af4191b059d1b4ba3c4d56bb)
(br 96
(packet 7 7 12 0x3dc8fb4c8f8cd5d899b2c32e3e32deed32963361ebbc4889a44b1a6ecd1336597647c4492da7894fcd45657604de8e574fd84968891a7378f8cb14987aed1f59a2866aec50dee4ce929f9ac242675513f4519a11f4aa7e8b4d5d84da3f4504bccd9647da635c955dd653b191195d8d37bd0412abb0cb93d6d69a9869d2c66d569a2ac2ee32cb236336a6d39294919635da7892de658f769a7e6b01)
(packet 8 7 11 0xf77db348f8a5b2e6611e9b256cb7bad444d563dd017dabc47e723dcaba082de671396aec4e541669353dc9ca93332669cc7c160b56bce42766a9913966b2d1a196fb1971f39b4c2ae5a07357aadf64cc20327ac99a2849d7b9cd96084c4d572d28699c3d775b139a18516c32b4e68252465b4d439a9412a69cd560234c96909292695d8c59ce341974bb9919b4846d6f5318ad3b7c0434e322ded39c832da71909969ce6971f2724e68296865d4d1b2e45feaa8d69cce9a4ccfb12619b0112da9bdce62028723c7b90980b3449a7666cb0cd4994932e66089dbe1319232226132da688923c9b4eaeeb697))))
(packet 8 9 12 0x32e4e0b739c855e49c5aadd770118e2dcc71f616efb498c516d56af9c957286a731c0c529aad5e156c596add771313a5a87b699279081eea62e5273334e5e293391262e56f330b79caa624d3a524a2aaf4115337ce556c589a5c84a024648ca74a0a262646501aa941226aac7c65889d1d561a4b11266528222e927d5ba256a2ec4ce82971563d834d3a46d5721133a0c4d2ed712e9c8d3a08fb52499d06262243b9035bdf67b90abd8b4d11f162975b8a4b1480941292c5898b54e4b3d0562b78192106f62a3f1355858d1447a5c909212a72f4ba4c316263165e40c24b139cd1c62a5c8fb1d627b69cfc44d762bd032c2bb20621f395dc4e8e15ecb15e16a974f89f55d63b3aec5dcbe0307))))))))
(br 130
(br 132
(br 91
(br 96
(br 133
(packet 8 7 11 0x1292bc4295e1074713fb193720eaf2b81a2c9994d4f463c943eed287ca4c243c66ae54e40c9eae4469cc2851f590af4fa1e55d0681206aca1f2944a6c5e80ee066d3a8891218195e83031ac9d68e06b39b1c2ae5d41abca18449b6af039581068d54d0e1eab27a2bd022f52210625a9147cbe522244889139af4418e68d55aec8788b2ae9b1f75914b7d29629d8a4b5420a13a8509758b03419ce520e70311a27e668b5c98ef3)
(packet 8 7 10 0x55e57031f6f7266819292af3d95b14a68cd19b4d22aec51492ccc8a47d2b266837d8a713190d1c55d4e51c41d5def2b092a3c8abb81d943ec2e529ab8aba6def039584788340af447881968771bc40d8d7a9105b47894a0536cd5dcbc538c523e23d06f77d845ccc7fb15e60509cd7b4517a10235ccd2eff5da7c4b86120623ca6b1d06fb7b863bec4b58e0c2c745bcc22cba3090e39aad8a12599bfc1de660d73340a6c20d0220d56911e623e47dfe5b9985d28a559451ad063723e4cc4e47c47cce7e5bb19cd768d))
(br 152
(br 102
(packet 7 6 10 0x65c3dee3cc87dbe66b9172589571e70f4195721f5599ca431cbba6c645d85395283b28c72c2c518f333dc79863d9eaab2ca51a2c347297292c34329631d37aac94b798f4d858538a73aa145dc94a393763d3563032165d48f98f635d94958455e525ed57b0d9424cf7abdd6572f)
(packet 8 7 12 0x13d046a4df643d96b903da0c559b67a1b43a9627da68164559751623cab10a8339c2c36ac54a15742aab3d1564dd55418ff79d351b03036d8dee25ef77d851d1b1181858c0c87c7ca3c2e6e4cccb257037f821e8f031114bc7c44b1425b6f87925536070b55ad4216f3162b501852658dd6aa8d1ee1ec4abce1655c3d94a8d589b69a40c28b1492a9b0b96b1c11a550f3a5c2e5229a8352dfe14c6b1cc3e8469cc244a67dbac2d56102bd2c47f88f8ba5a8d17a4f92d46a449e93e1e70f0b6b50895ad351a7d4b855d0c8cccc469262f4a3cb64a17b691675bec32da1a44a69692a8ff4294d15485458a1cb455af44cd534dba9f4f6bb))
(br 159
(packet 8 7 12 0x474629473d925b1a0c279252387322e4214c4a4fb114b89709e51d1123dccf69311fa68832be7b92ccc8c85dcce921562ace68ea3e1cc24d8e6d8cd8d33a6c2c5882bec34d5d8a3a3e0ef1f57a6d7224b6505ad35771f15e5dc2d56314bb1674bcbcb106d55c2d8f131299591da4855c4c85c669a4acf712fbeca6221767b15faaccc1537fab957b0862d84abd9ebb2992c0c24a8f5d857dff2599866a4cb2c965224b298e92518f2b04ad564b3315d92ca56210331ec32b17281d2616f3)
(br 166
(br 61
(packet 7 7 11 0x4ce8a7f851eb275558516ce4dedf4339c0c24a6d8592f3fe667bb3481842e071d5294528e2436f8588f7bc0e863dc4dc0c4d91e509570b39abc4750b4990b106fb998aaa6e7524af71063ddf6b181b1c5151e23c99a848f8c785a66ad39851eb225cab1cc75baab43fe4244d1f2068fc668a25441a068d63aa45cdfe853e8479e41651e8118eac9d43e89346ac59abb)
(packet 8 6 12 0x40c798ff81ad44f6064fbdc41837ab4c22d54e2e4166aeab334798279dd56b50732ae839b95723a4f55abc4748eaac9e55525abb1ceb0b09b20dee1bccd0fa20e6e102351f51eb54586322c40cc68303aad63a41a3d5e216f3137aba2d8eb12924765e3fd6a216a5137859cc99a16cd0a741892ac50b798b0e6e3ab5818859065245ef330b24c9f477b8b140c499564f6af0b16706d49dbdf655aaf1d57837c74a18738f91f2bc8f9cec3450b7d0c9e0f47d5a87346aac4f53e20d3346bfd76890b59b87f8ff3ead57644c79a26b199858ab449976ff8f9431768d0cb8f8cb5ce0dee97))
(packet 8 7 13 0x26c9295a4784854e8324b337fa2c7985258a8d81a167303eac68a02ace33d46a16a711641ac60640c9ea8a81a3deeb5081a34c21ec45a341646146a16ab6285ab2c3ceba2b59a8b58b1c4f8c518a9f10394c2c668c618d0a3fca292b7f924dab1418244c220c48a24bb0b55abc4ad6243d2b2c55e21f4322f614acb1cbd76286f31f644c9ebcd626b023517132beae2c4556568d2ceaf81a4cb29654686b44466d0d6250d2b52e5ebb94811e915d86b19a8324d62f313d64ac622f3d05346d25772f998a4c447d84b61f45659214a49492990d7e074327a22f45b194f95cbdee97)))))
(br 101
(br 88
(br 124
(packet 7 7 9 0x43c87b3494b4c85abc6691f579a68709aa7d9a15d85a0d5f370934289f21e664f54d578af21eb90b99ed15771710f3e85ea3d6a5355e2b57609b87cc40c28321e6fbcca59af7024cda24a6d474c35d5295a076a523e8ea4d9ac7)
(br 82
(packet 7 8 9 0x41a3c47ad44988347aa45a854b2526106a9106cd4790c3dc41ccd9a3fc18de68f5aa2c4ce2e43dee3fc3fd0b174f8b50aaca666cd09e29b17998a6cc5ef7b43b4c18ce242d0a3690f51418c868f043b7bfe7a27c3fca21fe8ba1a0d9a10e42d066d087369278ea046490b10d0645c4399a3e9aaf0af4393307b54bcd1e34c43bdc3d8d343ccd161331fd340ee4f549334581f5a73336bcd26c7)
(packet 8 7 11 0x2d4194ffa4b344782e6926f7b8549f4ee850d32ec855e88bcd449ca59b7509f3c96a1f55207d5ed257711156428ab3685d937479564f11f1e73723a8f2ac9e3f5a814cfe8111dbccdc27cfeb9668d355d371114848fde592f711d4988e9b52a0fa1bd3732a4cad0f32a4da951fb1cf74d16a2acc736894a148baec439698b8ff11769aacdab59e90f042c5e1ed307fa162ebb5e87f22ebb0933b98c45cf75d83fdd61e6f10faba6e4ad0f7b893639ec24dee43893639b59b31)))
(br 123
(packet 8 6 12 0x63c9420eae179abcf6c22d52e4b70254c94da494d859b2b26245e870f10a4b8a1309615149bc94da1a61bce6c11a624ec6975694542e1e26c1cd428f040d16f23d85a9f526975daf45a81cca949ab427aa69cd53313d90f26aad07350abdf2534a1d145696b530ad399b45796a4c4d35c8bd2b4e6870595a8b49f2ad398534c32f0deb55ca4c5497a4cc87569ed2e17216a8322f331b51f3d15329085cf56a1cd2e11747cf47cd155e75043ae48f69818e7a8f10f45579843e5722f51e1f2b94b952214999f442e7a8f5aa4d4ac9)
(br 93
(packet 7 7 9 0x99c9c8f82ed662ef924e22e45d02b97cb340ee50842cf53f177c8b911e694b9170f337837ae526975ab241a69f0319fd423fd3ec19383e68a9306f4487350a3c60837a1485a251e9f8b8cd0353f86f248691e66f5aa043d8f33786f0de9b64a3d2ebd)
(packet 8 7 11 0x25d4b270fe3e54a4cd2e1ec988ad1253195a5eae14b3d93b4c25ef32564ddf31d52b1c1fe69ad51e1ec87578870b58ea1e8f10e975e9270f9a1c3c1bd2f1d55866a1c29a5c99abc8b85eaad2ed34f85c84fae4b57ca5c8e8fe27c54d0eb54bc9c8e93e8b83795ab913e97945b0af48baad2ed304bcbe3a47556c749c7c5eaae1534306f528ea8f13e55c55d0e6e7f878b4a671700862398502834f850e2e7355d5d5e136ad2ae26c95b19d47ca4c2d5e62ac5496355d1e6f167b1a662aede87398ab9bc2a6af1d26e1b57e15367075b3d8cbc91d39d5cdef349a958f0b))))
(br 121
(br 99
(br 88
(packet 8 7 12 0x4ccf907d308b99fd26a519a4bd9447492b3692475190eaa7a6ad445881d349610ca692d2642c528a525e666314a3f14a094d75f2613e8c524b3366a4c8e0a525b344b94b4d5a9c422d9a22c43883a6a8406352985174fb7845be40ee6145a94faad0a3c669a4bc2932fb3892d56bf330abd9eab29125ae898bfeaa125a48cdaa9c54d998496e72f85dec8e47492a3a32547a6a54819257f87d49a3425dfe1c43686546c9526cdb289509e43aa4549470da7146a9c29ede66a2c3e91a0ca30a947d1e88ea9aa51f4da1ff2911eba0629b4ee8366a4e9e7b)
(packet 8 7 13 0x34aec4b6166d24a4957642d4d3a8c2cfd2d94836892ccce74d539ec47a1624b33a6ad41ccea0e66d3e5162529724af953ab43364a4c446d5492afcda4840e761adcde3a5345fd55310764be9a8e9d44688c9855a8ede45681ac7bae88d17e7baa9c4da4863b29539371f643c87470ee8719a334ea6f064a3cd22fd4e0daaeb24ea7b25e494b3d24152978ecba2a4f77b3796f2520ba6f8ed5e6e5ec7b0ba488db2904b2385eebb2b097792e9857e938586940c4891e439cc17e61468cd15234cd25d1039b86f349cd1e34c3b8e6bf439ec0e22176992d74da08d929b45d03892c389ecfecd1f28e8473e4e207e0648e713d9cd7e1ec494da939bd529310f858913349f9842859b2f56809329568358bb29ae8ec42ce72d60a2d8aa5))
(br 93
(packet 7 7 10 0x1f4a9142f928abd13187921a283d91caacce52b125e29ab51f3458e88c89f5ca46661924cd12b194a5c5350fad8b9af8b90d6ffb788f3fc24b3d7fdbece12a2e5f25d64864d148c992ff5ea9c0ff9ecce9a24a94d0c949335ccf5f227a9f608326ca8ed0c2d69a1acff99cf52f27)
(packet 8 7 13 0x9695766ca419a873d8cd1ed020854f983372d93723aa739c3c4dc85a1d4a1fe29d0a890fe3fc2c4d6858591726b9eda54ea55a8890e6a514e42cde851720e74d53a6d520e6a760c0c40838c0d4e1cd821264d8f6a7998c10e6cd94a5c56825e66b9011ce2734bafd4a1673987b7fa9424e4e49460c9dfe9f6288b0c523a7d9e9290f6ff98a4e24c99a6e8e770fe1fd3649cc5b784d9c47b05b5becf5b0859ecc5fe871724c449c9dfe49c3fdf68d9992b0ad3e6cefb4c65297588f914a14a3f9ea2c4be7a3e44cd0a9f23a73aa84f516b547d149888d0968511e93a4e663e456ac449d0a2161e1168f5aa967ab92ba8e8852babf0e21c4c536a4df2081d74dac50961fc7624526bf468ad64824d4aad3e4c510f3158ca54ed3)))
(br 96
(br 85
(packet 8 9 11 0x23c818569ed8e0754fab45288f5688f7c9b5a6a70833f8419fd1a15aa112d568a3cc6067b63c2c3988f408359434b90347abd124f444a5d254884b9ac8f0e67729a948738b88f45c399de8f750772991f630ee11f0b8ba0d1a29c539742454e730ba39a0d5abb2164ac95a8e839490b1a44494a831271988f438a5639d64a0d28908769a94216875286994357a7d125d9e88915212cc7509b4ada1e1ce16a596896a86730f60f68b63a943da1d5a1fc3f87f3b98f5d0fe2864ba788b0c27f2ea94a18534f92e0ad69d5c81977433b87b639cc458e61ed8e5bc34d1c27e5b1169a1d1ac5)
(packet 7 8 11 0xf73ec928a7a2b4c287350269567a4bd4396a5429a5e8d5c88125e8da2aec63856b1e1631df633447bdc4f92966b144794e85698ad22c4a52e31c973db15fea508f4f83dab439a529b27c27d128f7b90b13e47c85a9cf6516867321614f0b3da044cd4e8ba5eff04fc94af448ff9488b9bc7b14e3fe669f2d87328643dee7b85a3d76bd))
(br 86
(br 93
(packet 7 7 8 0x998f749ac4b0c2c638770fac7308c70faf758d349483da3dee4f494d0c698f610ab949bdd6213d299f5430d254d17a1ad556972162167a1cc379a4b4a46521ee3de86b92524a487bde86cd588c749cb193d93d0d56f9)
(packet 8 7 13 0x42d424ba6c7d9035392f85b244396f45ac48984685a4fe8d88b154a2175312b4965242e9b033daac31c737b83eb1c1b87dab9ee2ad8e3f588b113f1f11f64bdc9586d399ef690932ac7f9ece61f4731621cd8a534fd6c62a2e252cd2e52627c8c9ec4798a3b2526293e2e5ee6f6495752455ec33d25a3166624c8f7b88f24eff9e92b94da57b2f4b92d1b42929f7f98eb13dc4ad26428b124d2d36ca449849ca6aa29d1e55d2718e64dbc55cb43486d53a4d8b25063cb58a515623fc5c893a5dfeb111ea79e83f9ecaba9e9312f2b9493d27b6322e23d272b7bcbc25c3f89455cb58a5250a0f74b9ecb1368f725263b14938f73165b610c73dd247b864a2e4e18aff23d2f3d97d6c0f6732392e1a422e4e8f91e6123a1a4daab5383d9b45cc7b8f893a3e7b2f7b829d0ab9076c758d354ad3))
(br 136
(br 61
(packet 8 6 11 0x1ee51e26af07b9cea611b2b12b4b592a54c452bdc5294d58d1e06c715b6295baa8628c55eb252e27c27d635b0a9aaa4c27ab1162c564a5eae06d64a953129b1f638a507314a612a58a9f29a29493238932a43c952874485eaacaebfd3eb1a3898ac48fa6223f5b5ec3c2a4969554a11ea55eb25eed30b146a3e16f4fa3c17b6f4f9cca1a5f037b863a42ab24243d7b98a9a9f27a9088328a44d728da6ac68ebb)
(packet 8 7 12 0x4a44a5267bbec15f29958b13dd930304197eb113626c588ed2757528bd1fe3249743ac49694d8f8556bab17fa7ca64f4bd26255c98ae67a27b5794cac27d4a2e52ec997b4c4f5fe4bc735e85aaf44f5622c526b90bd0c69fbf92797bfd2ebb16224e0624c56d0f8b95b9396c11b4724e5b55c0c5a493c0d56975d8a92f42d51aab0692ae5d4f8750b92d68f490fa43b151a27ca3a1c438875583ea153f5b5ea241768d55a5c325265584d84f0da3349b265e08787aad1a224538eab5116c54fa95a68f))
(packet 7 7 10 0x2945891d64a4c0cacd41c0c5e848af4b3a8f2d8594725b339f873234cda68a1292b128eab1ef3125a29c2aeeb475ec2c2d5574d4489f1539389f24e66c92e62aede54e9620e670b7caec4a8bb5a8bb64834b14a3aec51d0ebd25a6297ac99884da7c8317ac9091558832445ea7d0e29c62af593691560349763a1c56aa764d354a30347181abcac29d920a76496cbb49862d5c62ad53e18b6f55c9df2d3)))))))
(br 144
(br 85
(br 96
(packet 7 6 10 0x1134d404818fb579730b202a08c72523ac0e16a506d27d31a687b1436d04f8fb85d669a5d5786998f2b081bee56809ec4c9f70b52b14858d342cfe47c2463ed35389712eb924e2867f2ea45764a4a562ab41dda650c4cb1c638755bc0e1612e32e2ed380850d323cd741a52e1ac6981bfc34e3e0d6974cae5762027317681cc4a1a958a8d)
(packet 8 7 13 0x85a3e98b2c116752256f5b81c512734c59603ba2444ad56f6b95eb72b5774308d0a93aa96166581f6567b418cb054c2d96a549b1c538379ed8e55d430b11627ba6d1e22085d34f27b29abb569612bc0a1224f74d57b1415ea51768da1ca462844ad4afa19472c3672c36f2b226e5b259882256a9b11245a944c8bfd8746afa6c2d6f030a74a94a15e9515e89294a608da3bfc46c7cf6404d71fe6b8690d29129880bfcf73f07b8fa955a18a46a943e9726294a29494a3e975694c5483fe7f29103a68589f6bb47a4857d1c4fec2d78f9ee2214988895d269a7d0ff54cc5292b622e9712e25d528d3ec042ce93a5eb651c80b0b6718f6311327a6c7d96d3))
(br 99
(br 121
(packet 8 9 12 0x15240d327b083a693f66866cc4498a1458d30cd34a2e92a5658cd0876988549834a1517495aac44c898a64f624409635cfd234908db2cc52e2b412c25a452e60a649881f98252cba6b4588b1169369a954e14d52c944299a3367e2e49fb345fe5e774b849aa47d9a68b0e269a8eb552d24235fe12eb942897669973158ccc6096b08b6bab660d5c21ac209766b5d273f9587da942dd42085b699aa5498cd58835d9a9313cfe9329058a2d322ec734a828f2dbf94bb3cc41ad720d28b335f62c6633f3d846a6582073539ec2d57e55d314a65a93017ecf4b35a565252bb983a9bd6f09f9d693677da2d4b0b)
(packet 8 6 12 0xf649c0c245321ae1f55a7b62b4ccb14a264ad0ad698d31270b94a965e14e0ea7d54847da72952cbc96c44978d75393f85ab4f6c90ad5284ca4cb1c0c35d8a56b4c22d5aa5979031eed31a6ff19a930ff1f57625da6ad13f668cd56c94818ad7bc44f63fc3fd063fd168d0bb51e662a5a6214cd4987f849a15728d336627b08722da615245c7526a565ac414a612ed9621e8ca94c185931262f73ec4ba6227f7395aed0610620d62cb10625496d2c833d93110a634baec4dab22b34f41bee664743348e8342c4fd9a1069154aec3e9334191f65a5d264cca51ee1627ba0c3cb1459deefb3d92f4d18ac129a2c4bb99839d2e167bcc606b7))
(br 127
(br 105
(packet 8 6 11 0x21c49976a91761f64705323aed2ead24e25ca6c9e3e334ad05da5eaf5b15a2ae4b9a5534d0975d91f9995d4cb06029f0b5ad84cb14b50c55485db2d6a6da6812f1faeaec4bd96b529a12f3daa532c53e8af25c3d92e7f13e0da7d4bb155ac90d7a48d727c3dabc6b8b5798f665a4e3e04bc7ca71123e35d272f15e2be8e4b87d2b68f8fa97036a5cb2936b9ed8aa514747cfa0fe5da251a17644a342934766a632512e19a975d86d11f24d2ecd6bcbd3216a3da944c8b5ae9f41dd121dc874c83da5cb5aea341335b4f8531013dd251f4bb35e62cf471573b85349d0e28e8752d6c46cc5961aebb0cd3fa948f85256d349ec3499b851ae2787666a4e5e4049f03491d9a9379a5d5ab1)
(packet 7 7 11 0x12f09357880d3666b712e0a6979f8d79289308949906112934bd8ca48af6282251ac18fccd6ebb101a6926106296028b23e29602af0835baeec6cb094a02cb2dc35e929729212eb780d351617e5b82fcd69723f334fc045b8b706f448b716f93a7cd6978faed8212624d628b12625d42bb9fbcc335622c4f35d85dda44bcc55fd34a3947a6d247994755d7653416ab12ea83b6d5d6f319994714795b065303))
(br 92
(br 121
(packet 8 6 13 0xcb15ac115b11ac1a193f3063e474aba8e8d98aec2ee9225e86039d0e529756885adc8e842a4d4746aee6216e5da3583030734d823427d965bd6e3e892c52e2ec3789f2dc85e669a8913129b01b1a5d1616e8b0eebb17e5d9ec8f84b1a56226c4d9ac22cca11b6122cd6935ba5e7e0ea8d1129b10112ebbaf93112f1f99a7c5b8d706f42adc39c7d125da6582cd16a1f449ab65e2b42584d12939a4d5a9717647c94a4d2e44b345d88746b0532038ca52e5aa4c5aa3aa752824c7b3ba2c11ce23487b23e7132a5c4392e1dc9749897569e562d3)
(packet 8 8 15 0x34c206bb16ad397c44819260f649cbda6ad057c2e862c22b52697022d4a1f4850278d4853ea252eb549cbc14ab549c2dee14a10f2f44ad5a6cb09307749aed9634c8b91769a5d5a13f3d81ee4d88a5d1a126d70f649893238a6a4dee9756aed0a2ec8fb4c25d7669a4c062939f9a60498c50abb0d21c526d34bab457887698459bc69a1d12cb66ac41bd9a2258217ecd9985fa240cb3f5fb35262df4d044cbe669726649abc16f4b94d3345857a241c4a646a5d26f77d8970a62928d021a352f5b3988911214d2e8d49aa44595e2648b2bd120994b51a8925a934bb35963244b9f72b12b4b8ad0578ed5b2949d0cac88525a42c6545a259b3105fb34ea538399f6894db0606b7))
(br 57
(packet 8 6 11 0xc10cd60aec5d8b3d3449cdec169c04625a62fe02a52321960f6fb56b4e020fa7b14acb15ead7bb248f8a6c059a7b91f19b0f7991d0c10c18fd3632144a69828d44b357681adc798cd30457bdd962870f21ef30c146c0d6f3722242c2b5a75b65852cb42952ec10b3cfd9a23582bf1677d85394ac18fb4c182a74caede63cc52bdc21f2dad8bec7e7ecd18a14156a968703035c2d4a1ad1a25a50d9b0bbeb056f29)
(packet 8 8 14 0xd70afb6856b4d9ab10ad819624ad2f66adc22d6e163435782ddf62c6074332c2bc95c0d6e4452b12e45d0d96a97b832d5f611e665ab59a1932f29e29c58a4c58b16ae1275709936d74659e6cdb0cada6a505f90f2cab0c756f2d66853a948e866a4c19a934bd3d5a1b62224c8765ac4669671af574b86ba4ca72ae9752bcda75b0d75d85baed9a47449cac1f72b49ab5a60ad58b4e2204ba4d7623e9301ad0b1f4baec95a2d6ecd0f63ed7e47d76d379cfc6b91f174cb528bb0abda6db0308981cb435a342254e1770b798c521644d0e06cd5bb04126cb16365bcd9a3ccb717e23ef340d6ecd9888328f0312780bcd8337))))))
(br 150
(br 123
(packet 8 7 13 0x66afc49ae4d30995caec63a5e334bf1256bb1d26495a61599bc9498a4a09366d5e57170b92488597cc30f65a940af7cc2d2644440e2283a4d7e4942e6b623d6b11699430af3da86732060994ba4c579ecb62be168122233483a2279bc92f2b7112238f2d8933e52985a3d7610f52be4bb044a3d4ab5047ad57641d438790f80b3596bd12f15307949430c73da5f118184f82951e9f9e95398c45a62e42be170705aa4c9f5cc457610e7f11eb515e42d522bca9117a29114065eb547a9457887be457c2d0a4042262ef91270b5aae596c91438790f9893fa089316980c45f614530c3c638106591526166c3eca8d15e95911808a1a242df5b479c61f4105cef71180cbd9627f2b2870f08790f63a56662e6873120e5da1f298592b4c52915e648c7a3c4606b7)
(br 105
(packet 8 7 12 0x4bd110c1479271562e57a1568721d6c5153f478884fa8f2b2b66baaf0f3f95749c49e8a2b652f312e11f3f0995cd6e4f1149c0447893ca49e93d93a7de60f99ea527327a4c6a61319ec5c799dcb6812d24471e2233da2848cf6520ad378f94fc9c22526d72da3d7a1e6889f5290af2d59679a040ee37b2d6ab9222446ae3cd2e15e9327e4e8f648951aead23c3b91e044a35ae8f5ac4456a6247847a3572c155aec4744bab65292897ca49284393eb588a3d9223c47aa411a89478a5a3c899ec3da1d53110fe2af0f0fe4787394ab54ac15582d526535772714a4f5772911d548a94452952b1de6c5)
(br 129
(packet 8 8 12 0xa698eb71592c2b760cf42acbcc3e7b111e64954d5b9679e850e3a88dbe8f3110f6093723ac779892a3458431e8f4dbcc756e54c54eb2c118e52d1e22c50b4d9cb96b8a6c958e4fc50c2ad8325b2a7abb087d0ede4749fa46c2895b86b8c93158e18ec99bc949b93751d8ef3165586862cf79a689bd64b1d0e1e5a4bb0c94daac62b1c799933792ade630b1672dc54d932f898ad2fe32576b715e24d5311a18b72a7670c764cbc97cf45b857c452635ea74352a7e35c6b92f9ba86b70a55f92f21e2da1325b48a0de70b5b90f0ad39a9556c5179888d7858ab25eb78990b0ab3485bd7cb62de1769a1aed8329)
(packet 8 9 14 0x40413e7f80b2c3068a04ca5d26810f949a3d7abb02edf379584b093752ca63af30afa19434f8cb1474dd974304fb366e4dd7ef385899a3cad95db4d0c6b996152c115e15666adce6cba18abcdde70b44885a9460cdc6084c96d9ab70c194848b05320d27345b1c4c454b068620e7f89aad8a44c24eaba9c4435d825b95a2fb3d98d0c6393d94bcca1883c0483a2220eab18eb7a0b16d254c55a253dac8adc1c89a7af394914a0a2255cafadc998c70ef29899160e3e4b92dc4c4f9ab94189aae8613ef922656e0e20f1d5bca415a97668576b6cd4cb1de7790accc5e62dc5bd045ca8e6bbe531a1c2c4a531489315a85cc1c44de61e75b83ca441e2641d8e5ccc53250d3d20e2e45cda687011137993f83ca47994341d733142845eb75388b25770f))))
(br 102
(br 129
(br 91
(packet 8 8 13 0xc7a6c743ee267b8a1c7463c96174124a2167bb1d524dc859eec74c899c4d7209b8589320c498754dad420d524d9ecf27bb1c0e6898e879a6e1eb9ba84dc944ccc7bcc4ed33114508fa2852b1d6ab1a685b4966618f25093126b163d36171910622c83588b143d0e3dc59e968b8592f0b757256f72562de35cf74b45dd6625545bc2dd5e965642dd5e1f312175d2ca17e9b17655d166514e62a0e1615795c2e5f696096943c073c5a0e561e74b98c2e7f29)
(packet 8 6 10 0x283330b4a4e4a89ca489a62126d314ebb94931262b4a249f857c2ed3291124fc49da6528f92885b5caf29c26d5e1bc5b3fd4e3fd1ebb60af48e91d638f7262c75d82bd31499ec94bfc5d94a4a494a4e3a8f928c71e5494643fd4e252d7498a71eebb9787baec7ba53253dcfc4d8a76998ea556ac413f3baec47662c7998c724b591765fa6e24c4cd8d8f31858d31a62ec1335787b4eeb3117635e16c10bf85cfe52f3))
(br 135
(packet 8 7 10 0x44c949312de26bb13137895a3d3ed31ee081a0a8abd6096f430c1a296e2934528a57e52b7bcc1c95a6e256b73986f2029f69898c742f67b99ca480a669f838266628eadc5b91d7ccdcad9f280d1686cb23e8e81459fade3f1da490b27e4fd6f5b49c7ca6e176c14fd6f1fa0858adcd323ec1085a24b15bdf44fd758eb1c1971fb1cde6217f56d6f310e618a735b8295627b63a1c2c68e93858d1d0ed30bb5c90b5284d9070b5bb0652f3)
(br 147
(packet 8 7 11 0x4bd4318e8325e931fe11e5f860a5d03434f8970a623d13254989498c97a4c7f89749ac492855d2e536091983a7e66bb11e5292b14e23d3f19ab8a514a53060c04895ea3e4a4942c6d294c665ed30af24e3e58c4fabe020fe28576631062960287101698a5b4a4c1ad2e3f9195d83fc947fb4e029f5e84cc86930d394d6c20c9f549478c869ca469a9a34e8b19ad8f715f0115e106af478ad63c66d2a51294050e13357c053f0758b2c5d87c89faec7cb4e8b0126e69852dd60e9fca63a18209f3f94535b052ecb14516d3e50449d743fe833329a18edf454bb4c27da65341bcfe5351e6d9f828a6fa0a7d8213e16d1f737c83e6c31d1734127f2926a0deb929affa093f94dd45e45cd9e9b454baee3ef3)
(packet 7 8 11 0x27f3150c60b5d2b0a0d344ce9a935b84993f16d6f450932de8a975d84794549cbda62d5632dc80ccc58ec25b82dd7341a6d15971f1762cf3365a624bd33147a6cc572063e9b018f8b1e3c69cbe5741a2c5c659a632e6e16598d8c107631776998897b2e92b16393f17e5dc1c99c2e5325))))
(br 96
(br 123
(packet 8 8 12 0x35c8385151f46ae686bb28ad311e97894c948fc0428487a5d5a22f459e9d494aba51447c04a1c3e7a6165865c5da6a512b21729578c74cc125a5d8ec222e7324b339890f94c2ca392995c0d364a45068a2ba839498aaf5dadc9e844dd68240488895b5cb6a46b34109f5292f88cf451ca55a67a4d469c96021f2a5091369174cda42d7693486d1764507b5bda52289a0d851e32e6e0cb2ec73bcd648f91fac8af1a7618ba242bd13110bb4785d8bb47cf62ef9a290b40c0874b9854acb16e50e16bb08f43b4e52bd)
(br 135
(packet 8 8 13 0x5cab511155998f330a226a6bd8fd04ab8c5639722ec4d922895ecc498852c0d8a172ab5d82aa8b63bcccb2262ee0e65aad5a41c8f855d5e636f0f61368d265765943da4513595eca4b6a662ec5b656ad62827d5af99a893be4b7d0c4ce4e1772bbeae67a0b955aecab98ec514e79845e16a55bc314b75755cf45d8f244af662216a531442d4a14ac55586b9ec559035bc2efb5717642c5c96e89478b76b8ab206a562842d4a31557579ea343cd0e0349754ac555ab42b240d569b1a8a7216bb41c52b2c5b8695790748a251e2dc34d0e7b0b785d5daebd94da4a19119e855d0c5b8a5559b44f88f91ed355ab4bd538a5127a1aac49d56d380850af48fa7c286bd448bd4f9142dcad022a251ebd57816d1a9f5cde57745)
(br 129
(packet 8 9 12 0x5ec644ad2f888a0aac55c66d33d2226b8b90c70ba7ba0a955a0d73dd5d2f0b65287b6baf435c479cd4a50d56adb48bd31c2acf33d92b979b44beaea39af13aeca45b947558d72dc20cbac79485b9572918e2acad94da622c5252236323cc28bfd7a3fc25cd73d9192dca56e18aaf17217ea711162abcdb6912e4a4948ee8d5cd5c2deae236329155aec2ced713d6bd5ed25642256e2257b69988ac94b4d1573d06bd5ecabb17e63863d3463d5d561d4aba634d5bdd6320ad63d2c2dd764c5e73312b5bd5cab94a0bb5bd5d560a76b85daac3997f6ba0d6f579e850d6ebb017d06b7abb5d7b6905bd5c22c9b9cd6e63bcd4a2dc6385bd96ae3b6bd76530b)
(packet 7 8 10 0x53c7c43cf49e9190e71f7f82067b457ca7c9e89e93d6bc651f79831eba6908f89b75a6c458aa515a9e8a51774d2b42026d43c451e534a6d14cb0888a5a69b68a29d6a8f8f8a6aba69116438e6a562aac08f92a7c47aaed22ae3e4a427d1e7335c7991e3cc8fb1a4576bd))))
(br 90
(br 123
(packet 8 6 11 0x64ab4588af25d4acb052a62cb8b92f07da1c9d318889894d2254b11065a950614acb93c5ec28f15a0a5858a546adc35d1ab192b1c01be5f3d64b2e2eb90c952843df2a5658a55b92f14d12e4991197cf592cb5c85dc7c878f94f44cd6e4dd27418fb2c5669228eaf295f32511f2deb227c49abcfa2932f5c893106a92e48f8d39aa7ac952c451f5d176659434fc2de574d8f85dadca69f2404a0d64f9528a69f2af2025a54d99a951e2d2c95cb2e2e24e2b69a83abc203692d28f4482c5964f5a68f64a9465a5e4f89356ae62345)
(br 129
(packet 7 8 11 0xab52c2c2f689a38b0d1f231d217410b0cad63111e6929132930ba08a4ac6233f05bde63299858c64a4a33339fd14495564bc63c942bdfe99d04a394746a7b315b852bcc7985ba951b3d1e62b29b27a975baec6b89ea945168f4d5b82fe8b3d0d3a6a6623c23d26ff9ea95e6b18c847a24c5286584b0d365698ac622116f30bb35c63ade6212b55adc44a7a4595e8f52c961769)
(packet 8 8 12 0x5047cc04928f3a0c7c5869a2ac44a3e4a1727984d5568d47cfe0229c9f11249b2c55a824fa3e3f112320c98fa96220559e7798fd042a63f19a682c6231f23e53563190a0a3eba79c067e29a5350b197cd144f5016592517a535e6f912f9e93d58a963214a2969a29ab18cd1c3cc2a51a8fae865855a351f5d44c0623691498e9492af411728ebe59618b1d27f4108fdd6828ebe5e655d270a513eb9a4c7c14ed33ce3f3f88941202f92927cd0c9f93fa4847af4857cbcca4858d972b80c1c34e4e34d490a7479e73f8fc468b0f)))
(br 84
(packet 8 8 12 0x2c447e322ab3f8ebcc2331dad8b39571f00e7794ac763f19a6b2c29c9314e49a5d92ad11d5882ac730e77957c1c88cfd760adca692f30bb29d5594a3f1169c3c9e91a2dc1bc7b94a9d5a2343e894c453d44ac54a4448e9e7332322b4b3bcc21efb11a4ca67e061b28af0ab3691d63194ce9b0314d6594d2538579823f3f79d0409352b2eb7298e9454944fc7cb92aa94847b1e3ea58881deb6a1b2c698c59f8c4ad68fcfe820c758b4c5d85ddae933f94bcc9f93f5d8d34fd1a08fb1da6b152c461e0b78883e96e95a6abc4988790f4ba3596b921e47d6e43c95cbd2524b3f948934bc6492987b2c24d8e2527b4f592d388a95ef5d)
(packet 7 8 10 0x4f47c85ea7ca50bb9e97af98c8ad8fbcc193497989394f1f699070f97996e8520ead03ea15e6c95dc3c4bc59d77199e8f32be5225f3d15e11ef369ca54a16f291675dbce7f032524a5764a55b27f2f5ba0ef7))))))))
(br 124
(br 102
(br 105
(packet 8 8 15 0x8cc9c8cc74295378bcb445c3dcb5ae28b194788b1ec3dc1ae9b8ba167a45e5b2f528464ef551172eeae22ebbaad8c4b62e14f578cb5c43e6a7f895d5d1345e8ac503baecd78c9eca29179eaaa4b5ae62cbc4f666203278c949257450f35787a3d3ec129a163378487da4e320b95dcf44fcb45292d5c8589f68af78b89b26e9f87b2c5d957177457f8ab9195568aff4984d5764c52d8e8ffaad5c554264ee13e9342cb663179989b92d5aa3c7fa9226e8f4b527550931261fe9712e53a4d8a85a2ac45545acdd1e11eb55565a2ab5705750b73a4c9c215022d68549cde8a9f80c6c26f4d498b512eb111e9f93849d54a2c9c968b9b156b2f32d49cde3613d93a3616b274dd1b62a7c988bf10e3fa4d8aa515549d378eac61227c52ca45285b4fb144a4fe43a8e4cc215033d4fac44f53e11e9d13a58ca68e11f3d93aee1ef3)
(br 101
(packet 8 7 12 0x13ebb0c785976bf2664ccaac763efb14b8b8bb8589ba4e3eb51768f899a83452565a87324d2f52cb62ef70b14993e294e613f075d849aed8e4049301aef280ccd3e3dc5e88548c05272d4b81acf7529cc2af5542d3e10b48b1c7b9cc94a029752a4d7e25c7ba168e88515f2d80a944586347831c5d36b1077528c710196bdc7bdccde0e6a55f863c2cf79b842a443587323f3744af52e935ac6c9b92e2c4c69984d8fe3dccc4d896abd4a732ae50e6e838589b25c4dd370b25a0c796ab532bb02d4ae7f4d89bc251eb17985c9fca19e645e370b1e62867f858474fe8358cdd3f0f)
(br 93
(br 79
(packet 8 6 12 0xf30c18bd144c91760ae4093a1d160213224d0b3126a6b99c6c4f5459993303a8d4ee4c82d1d4a2c050a9123e4d4608970799a5e37190a0c9d721dc84bfcf325a3fe6a47d792c49ab169a08e932e655e973585c6d0a1e74b23e799bc5b47ad423684d352a489071ec536ab1b798f30b67f8918d9a53211b4511b32a444884ad348da292708d2046f450d650ca6914e9dc8b92b7b96d82bf15715795d0e8a079a2c9de63ccac9579ac6e1628b0709aa8a533ccee8d091a296f26b45a189a88546d0e0e46457e8a0637b9de6a8d8dd24479072143989ec9de68fa283ba441de86738d9e53b0f)
(packet 7 6 10 0x49a16bf09717f479481bcd36b8e842d1e5a12925b65349693cab49d9ac3c4f58222465499452aaa2c6e324050b11e2e825b3d47d14def387822519a2a144b6024b496a46f2213272d83c9d4a38f33783549a269a8f5aaf41bc9aa152e5d507049a168b1b8c851636631070b079a39020ae77286818e929a2bce1eb1))
(packet 7 7 10 0x1ee1f0b09b87becf308dad45a91b49cb61642df624e1ec3dccd06fb58835d1b3510f62862c3e6a10642cb69d96ab44758a5aa94525553d9331333dc3c938eac5e6c71828d8539ef1b9891b15ec10c715563cd63693858c17d94b157bc8e21271d3db1c528a507352d1d8a26c63a949b98f2d85c3c498aaa4d4a127370298d693aaa5e0226c52a6ec785c6de6bf))))
(br 90
(br 150
(br 123
(packet 8 7 12 0x4cc3250a5fa4c63a3646d3624c24e36cf5c91b2a68310749ae55a27c222971bd9e4fae42059e83037c96e62748d9bd729347aec9784d89152a249789b4389d025e573ea6e6e614fc451ed321e54c2ee2217725aca251e4dc4dd22590bb88888a5cbaa4d5ab96788f10eaf15a14d2e0de8507da691746a5d26b96490f2234b0872689388a5c43da60c988a1cc624a6f22280cbcb7d1526612f21270111e6146a154acb)
(packet 8 7 13 0x12ef30c77988710f4393ec121e8f30b4c79865a6c3989b97c25260c792bcc34d2a936488baae87a3c84a153e1268f0851268f4ad14478f311e32c8f69a4d2ac91074a841ce6308489dc1276f2e9cd3a9547a7e8ebb25e041c1e5f3308f4be22fb16f20f655d844cbc8799b2c4965e496de25f792ab1113b25a295b9bbce12cf1e612b258b94b8389b9132f0bf5caed8e0de9b2ac5caec79a1c20d96185e6bf87879a5ec71e69bd2c19f795c8a533d1285057aac49892a6ec779863d9d3765a1eb23ce967302fe4a5707388ae68e4c62e167acc94bf63aee130b15e27cab5c879afd4a1f64fb061e24f1124a3263612725b3a54658c14fafda701))
(br 142
(packet 7 8 11 0x12f2668f2aa23c32d7f5d80c6c0f35da3c514ab64b2eea32d7e18f391562ae72ad89c3c2debf398bb17f656795518efb998798954943ce664ad7755baac47d9a6939768f83ed7e672f4781f693679772f569332ec9b897679764dd132f12ebf0c9929175dac59709)
(packet 8 8 12 0x275824295b0f18e699567b8ab34e367d26e34cad0ad34aee36ff0ab8789f23da611342b4c47aae36af159399393dd1e28489aad823ccf7237131ee46e279d56c2480901284c5609117985ec042ee9615955a1e0311478122ab56c4d33037a95623cd7f0b18e2d29f898a717b370b142b1493848af52a8f80b4c5784f87355abc57a569618b015f852d3b3989b06364dc6391b89a6c2368a57483d166e21c21e0e8ba0e96cb09d8da262768a23cbd2274b4daec11e9f52a2e27e26d37b83ce4f371eead1767b88fc6cab10e46e168fa591f564698d37bd166e2c45d850d1ebb4e83268ebb3dda75fceaf4215622ec7515e5dac6aa23e1e75985dbc34caf58a148fc9e6e1a7470d347bdc13d3a2fc47b4d1a8716234e8eaf19ea39070bb33d1f473cd1242c47aec5f9075dbcd3a73a5d361325)))
(br 98
(br 132
(br 105
(packet 8 6 12 0x49c93bcc98c6c21d1e5881c48747a950624c5f83d498b12fd42a57989f05b4fa3c3fd3e79864aed1f470bf398ab6090b2946c94398f70e6f33d8af15624f47579e51e08728f3749abcb78c9a5887b49455be6e9f42af44b8aebcd7e25c31eb6b11114b95d30a965f1d08d126954f864a9cab438890753caf4c95789352897aaeff0ab25effab84287d39ac2c90e642a368a7b097a7dee52d0e8f888469cc08f9bc450eab295821765388b52a3c438abd142357b374f8c924e9329485539cde73d)
(packet 8 8 11 0x559337d839a851b49446ec679846a7e4b5d0f3528ab927a1c3d573d5fb048e855c44f6142ab60abc558ab4182fd1aa5798aab0444c39afd4af3ae858aac44d570f24efb56885bcc7b856c2c1dd4af3aecde4a2fc444f6fb25e5fbce3ac727a2fc516233d648a2c6c4e8951447ba368a9f0a2cf5e62b5563cc5fd253f0f23626311236854e94b2661de964d92895c44f39e8879453dafc88cf63ac93989d22e41d1b4f92b445570f1264467a508495073c9ec3d926854eb255ebb))
(packet 8 8 13 0x1371562ac9f5dc3c8b82d91e87888bf0a59ebce1e4044055f692fc44d5e47602798db4c222c94f89287b52c45a6f7113113a2af5a634c7d91b6995a1f669ac446da6c9579f66a0f6f715e11355b1cfa132ab15ebb8ec3c46d5e46e262371710e8dc4e4a21f138eb4d3b390ab07f5d83fa95e6bf8d89bad32744c8991399c6da61f455a945285263f1355ab42ad5e22c22cf78d984975288da7d4729e9cca6276d8787303fc2967746a9602735f89ca3f4189aac2fc5f9a5762353a44d56143132360c313aea347ba754ad3929450a2c4ca569bdc948f3156af52879cdc2fd56295e729b4911a2c3e7ac1))
(br 94
(br 150
(br 105
(packet 7 7 11 0x215092d246e1e45c978d787842a7e2e9509ec5e5e92a1e669d2124f64a136f30d74dd6425273509474f52947c242868a8d84f4e6852752655c5d2abb10f21f114289d4464a4957e048c9d1f2523a4766ef311eaac6d2b0112f24a4f572cb8b848d653d0911b5133713949542257754954acb8485c90f1af5352a8b3d13d848c935cacaaf0fca93d27b09a2cdc4789b5d8859b8a54ec9622f7)
(packet 8 7 12 0x10b4d901658929fc42a5d1b67b044055eac9111ae852864d879a459235c4ea6e2213a6ba6eb2958783cd3a8524f2525225e8a9292927b451674f6b32548cbc24f5392883a8f2510f496d33da29e4b39259989ec3c977995649cb493dbac5ea620f2524b4716744442c5cd61929d47cf68a1429394a5612bb24a16c4cafc255795fabd266588d93d8483db255e7323613f0f24612445af432122bc9d15e8f0399e51e35cda27522a1b982455a854ba4d76f7))
(packet 8 8 11 0xb122232626951363cca1c4d234508bd54479c5763ecf327a43d2a8f4e889c3e72d300e69f4789ca44f69513615b43287119ec3d7626ecb02a8f33d47aec9b8a18883fa8596b169c246584da3d76296cb2b2bb5087fc4d56514ff4cc5153ef304753a935d8874e6028f0ff948c12728f80c6da6196c113abf14a2949b60843b2c50a762e1362edae35c27daf4b3da7626d37b8a28a19ec3985b3ca3d4e83aec08f93a0f595d8af5fd2c5f8ab6095f371762bc9ba7d124dc8713ef74d8872ec21d634b253379889b89b9cdeecb26ea38737b9ec5d8399fc4a522771ee873da35422bb3716993926bb1699583aa1c4acda93509690852bcdd3ef747b4e1325))
(packet 8 7 11 0x4a458887ac4f69d0a1afd3b2d08f53849afc589ec8f4e8bf0f35fa765ad31f62c596324798cb3cce6bf0936587dd7de6b16392f0c70e29779afc1c53d5f92f47a9c4b90fa383ee5e930baa17984998596b169c24226d758a5a09aa76270f4b58e04b99455aaa7d04f25de6a558b1c26d624be5abb84844d36c94b45592a2ec9ca3eab89b04295962ec67c2c236935da765af718212f48bcd8e3dc52abc58b1d969691319685a5ac727abb5583987342cf23cca55884cde68726d3ac764c264aad)))))
(br 132
(br 142
(br 103
(br 90
(br 57
(packet 7 6 9 0x2ed03207112ae9bc6c818a723bcc42e36af90314579d5c79c9e327d9ac8d961968f33166e32c2b58ef37dc848188d1264b27b1b5b88d07ea5049c0e0e03b81a4d4e5d025d064b81835a5e36b77989711b3485567b1b4badc4883944889348591753a930350592b9c53a09be4eaa978d8b0a4c41937258b091d269793a9596bf)
(br 129
(packet 6 6 12 0x2ac49ab43eadc106a714a712dd7f550a2a0de629424d72f33584f11e8b15608b41d9d1e7984592b2da3d6e7d588f309379ae57f1916e2dd7e5954d15b4f97cb427b47478b14bc48b1c90aad6efb)
(packet 8 7 12 0x11e46c1dd7225d1e8d3eaec0b75f9f68b17e13abf2ca5ca6cb025ec6b712e25d6f337d85fa5c11d9258e6e325222951654c648aad8537529652f2765817ba7cbec3a1097d4d1e32d3a2ad1a7d5da0c9b86b0a7379e8b77d8979741e4d220cba08363cbcfab705b978468bd9e9e4fa8f5d81be36a949c2365d548bf1212aabf329373491e4e7f2422757e49c648ba911faec06a56c84b18b9999018dafcb29765a4c9b85bd639ecde4e1a4589f43e9653582da735f4dcba26e6590a4d8e3ec27ac41f51e29e422965ea9053a4e020de1bd4b19b2c9d16266fb1f6065b287180a965e46e7a6b2664985c96596bf0861a516b14b824ceb19093a4965aa91b162c7c882c51ebd469f441eb64be9e2fcb78ca4576f3)))
(packet 8 7 11 0x8c9f69315a116772ce973d82ace2bfaa9472b5f620e909ecad96b145f84b9ac39aace22fc1f4772ea2d6e1f62e67a6b232b147a9429f5f9682a450cdcba17516a5798fb12e50adc3ec88cb56ec50f39b84e98b2b969110e6f37dab642023df6831195d606ab3eab4284fb25de6a558b1c909454bc5c83bcd53a0de41e6a7d6383ddd465e0c8b883175afce4fa4fa2ac6324942de8b2f4b42c51e24b2f0b19ca4b33a992505b3c93ab1a2c657abb))
(br 131
(packet 8 6 11 0x40c818cd6592d28f115daf45f8aaafe52236b525aaab1c38afc1fcaf2dd7eab818b116257c0596252910a1a5a6b48cbc43c27d269127e7b5f8bd97bb0a465ec511e63901b08b0c065e40562b55db2426e5fa4d8e19b0f5d83352eb50cd81adc12ca29ac2c8b39ccba9381afc59d6a0d62d6c74514597cb52e2e432cd662d157ebb80839d9c234de1753797607574dc66856d2ec716e25d8ecd2ae81afd4b2d2aa2ed7e29f652ea2eef75566c3e52f3)
(br 159
(packet 7 6 12 0x25ebb1675d831c5568f113daed262b4bf15b2155b248c8b8d56362930f17e51d635588c2c81a3e2ab011114184acfb2120d26122952ac97af4f6bb12b97894c94a2c66cf03649494b418f67a6c64b8a22334c7b3d5616b718e4ad215b9218785bb1480cb41ed8e4b84bad4ae2029708e42cde42cf6c7528b10c539a9446e02975bd557ef3)
(br 166
(br 82
(packet 8 7 12 0x40c469575a94f3d1f71f099a5c4e91f39ad59669a22bd08f1f64ce067b63854cbcaa92f47a9c4dd3e26f5d22e195266d56ac5a616a931a657ac4498ee0d6934b93357a7596c916a32d7e26e8bb2c4989337b1d622aeab119458e6cd11b458b3dbd574b43ad5606b509b9cc7da2d6a55c96c8556465371f6ab9ad06af26e55b1d6f0b1339387db3446ede538fb9991b85ad56e53cabd54ab8b59bc6ca293daaa5b035f8938fc2f71baaa9c8d85cc9d4f336995508b9b855eab672cf3737c2d8ef3)
(packet 8 7 13 0xf31e78150c959a093bcef33d24f1f171039b2d2659d6f79abc2d6b37063c2d570a1d9e16abad56e2ec5d8bb26655abd6e9526e0d4b74a8b746ac2b55ecb44b449b4d5a177450bb4087307d232731ca4c6ab565869cdc4dd6b3d888bb32c6385587337a9cb169ab42ad765682e53d3ea4c1ad269d65ad59217e2b5a70112d93aec1d59a31c9b5aac44cd9612b01699195d919266cb5aaf5e608caeec6b54cc40e7a4dccd80d5c9b9458c84cd9b0113396aed2a4cc20632bb5aaf56e972068fa7a2a52117654a5481976b185827b376991163ac5e624218423cfa81b1d62650328da932c5a60e72563a559218f4717f8c8ab8c796a32691528d4a937266fb3aadc968bf9b9555892d1a7371819b95532ac526f36682ec9d0b766c052b2d1a62bd25ab91fa2c645f91b16345578abc94575634569cdd7a7b))
(packet 8 8 14 0x1270a597b4c42e865d8a51574baf5a67b25e9c85cac5a62c462c853923e62cbd9212b0b18e2ba8b9392e1565d172b188b4d4aad18e87ac61fc99888c3c8bc9ce6b522e1bd6a45e1ebb0935f99a69a944dec26692d43d76254bb88a5d7a2bc0b09653a49d272139848a7418d1eb1579dc55c55ad4d615750e7a7327c4ce427b4e93313e952d5762942f4d6b549a5d92cb1f629c7b26ecb87847a9d76514409f739638a70a7398bf65c3c2fce64db4c2fcf608d3dac43ecf6cd2672f478cd0730e6915f9ec26f615c9242fc1a6a9aba365a42c08dc7de57dabb166e4bd33119abc2eea5d49b1d4a29493155809ec1029d294122fbb3a4c7daaecd99b2c4642f4e6405972bab89a8fb4fc047dac66ed31262c3214bc5389bcaeae6f528b115a4e5631999b1c9e967998c787aed2ef3)))))
(br 102
(br 121
(br 154
(packet 7 7 10 0x28493a5c929ec9291abf1373f89b9fd7f0b11b4b8974951b5089712e8dc3d3abb18e554204d6ff5f80b28342afc4cd7e9394820c25a347b3983992b2ea34639ecfebf6289bafc9289322d8ac785a9449e1e4de1630435982838c121ea5629cc1ad8216d0a975f839b049395b9ba95a60a16092e43c4b982d39ec9c24eff99c1d769f)
(br 150
(packet 7 7 11 0x55d250fe90c045f8b79b87f3ed8f0b1214b98e5557e31c6984eafcfe0713dafd8f25628bf21f3724a62b1e1759080aee0e2cb0193893a1e7f21e9712e26707b0afc9992725e1ebb4e8a1a9b2516e87c2e6ebd1824fd070c56089b4bd5d1a0933db1cbc93317f0718a3d926c22dd0a41c5fa745bb1583650934b8c569849a5c6282e8f6f27f5f95b2b4458f76163cbc40d7e55d6e0f6c563c2d4b29)
(packet 8 7 12 0x2ed3b130fb0fb34d0affb4c9c5289325d7234c5bbec5d89769c9dfeb10956095b5885a86d4b88f69c9c62aab1b52d647d91b12769a7c1a72746d950a2364fa352a46c59e4e975a8b723640b4c5b9372ab1b69a146588f25e36b55885a92f27035d5e3646d62242977dadc2752e15799c6ef2bf236d352d3442d4a25d765bc8d0734192f575b83050a8d2ae18b03b493795a957e56c49cc44c57e10f315889362a95a729085a532b63841d76bd16f1b13dac8a5ad28917ab1a6cdd6a2a441d3a14d85c0e6ebd10b419264dc3592609336ca51b0339894c1c80adf373f8c50c53dd544a4da25369628712528d133a3acf0baaa4d8ea55f844a7c44a84a3a36b12529ba8f3113e0ff99a7e4e0fe49b14949feb143a95a725)))
(br 127
(packet 8 6 11 0x16a24ed3589270bf34e4f6952b2c528cb699030af52b2c29596d3b4ca4236ca2ed6a16abb0b55da1446576b74b856b4c2171941899a5c42e428b7dadc2be16808fb232a99096acb52d3420231e52cb528a697f0325247e4ecb9b85dc1c658c15d820d3b0b0af65c054b4d8c90110147da42ec11f4d22c053ec12c4658af07f23a9a9356831727b4d949bd353ea569c947d88f6994941d671a6c111b495a612eb58ca3d7634d0b16abb658ad3ec20d7e126c70e6af85b2c0d325419255681a48db4c94aac6d8ad3528fb20e31c9741e32bb2ae7d828516ad16f42d5e832875b52a0ecb27a27c4fab64a1d44a6aecbadb4d6335)
(packet 8 8 15 0x3dd7523243cd352cf46991934e02236d316b195d8f7133a9aee5b4d0c16988f21f1b5d80d6974eccc34c9342a0eb165cd4236a6aed5a29457bec4dd070f02ee9a9340ad420d4253633252567da1e43c8315741abd4a43c87aec87a9b333dcd59640c4fa4c43e2ebb0fe11b99cd63213e5328e8387b049285fa6c5acb6fa2fc1fd7626e55e1e7f2fd36571ee8709bc3cfe9f9a873528f70833baec9b9fd26cb5e857bec46c3cb90fb267191370f2af6952d64aa84f3ded220e1f291374294a4cdf62e45d6af1b8c85dd2cb4aaf370a5aaac71b5ad3416f39d363656420d6244d366e2df372aa22d064fa057e16952d6463863a96ab4d8cc94254215368d608830b544a4c16caf5ca7c408af4a887dd45c8b2570f6bf0fa224e6834294d5aa6d7a24b695344969a106af21e73a9a0439a1e9fa9ac721f2952cb56f0b)))
(br 98
(br 150
(br 136
(packet 8 8 14 0x2eeb735057976a14785da858e2bc448832b50e731f68540c155424ad6abbbeadc23d3e40cc71262ae16ad27efacf0a11769d4790b10e8f09385a767a17e931a69f0af3684fb4dee8f1694c45dcf4fa9d228d315b1a7854bd4c3dd9f0b9ab2421da65d81cd2ed316a41ce6bb648ab0d6c1040ce2972dad425cb55598e8727a27b2b798bf818c70ab5a9ac2b55687859cd6e8d0f31ec4b956cf54873073858971e68b4fb3c8191a558ab27d2e3cd0339add821f642c81bed56b7578ad01650e7340d56b70bf17ea91f67385bcd8e0f68f061156289b51e8717ef369a942ac9f10e47cc44788913e27d0e613da940bf9ba253e850f75691e2fc27e8a9ba1c23cb8cdeb6f73da5da623c2c8952b47b30aac7b89516ef7449cd763ec55c4c43b4c4a9ee9f8ab09d2da5c47b4eb75317e5867eadc2d5ebd)
(packet 8 7 12 0x18eab9cc2c2ee0e0bb83d145fcdd8244d9ef30bb0693e8e6ab608c117e9179843922b707343ab411631d6e9150897568abadc5f9cd56c167ca42af2b5582ae4b69638c727c439cd8240c39abc1ce02c194855c9448adcad10321d1642c39afd56c16789396e20c735fb044384dce6875fb4caf9f61a72f1823054223da7594a92f09337aa43ee16734383d9cc4947338a4d7ec779a940bb5b8d320ebb56d662e0ab4fd6eaf0ab0f2735b8b72733f3daee1624e8f14a4966ebf10f24f614781ed1e914eaede6bd20e046cce0e8f20ea9aae2e2ecad156578ab2bcf64e455aee622ad9eb7858bf226276ca23e5e07939a356eb534c92893a3c468f72983aede6c9))
(br 158
(br 103
(packet 7 7 10 0x1927b88bec12f1674b9ee22fb81aa43cc7993f550e60e68355a941cde612981a0d568d5f8f32072914baac45f6c110b9281ad2e2b4e6ab8d81fc8e937988da2cab0fe29d16f35889323c85c941267d0ff349cd571b0879388506953c9d162971b069b2c9ce6f3648931ee870a955879d5d167b92e52cb14be067d079d5e362366b859ce22b5)
(br 96
(packet 7 7 9 0xaf0e7033ec55e5687ca47d96a10ea5558752a6a514abe94425e973aad4fa16b4b1070f08b528e612e890d643ad48d8839b9cd579346c442fe6e17f57246361378d9ce2214f1b17f295b87309f53b4c3f9030f71b39afd4af3)
(packet 8 7 12 0x12f2dc5e9622ec58b4e522ecabb4d931b055adc3ec8784396421a0cdaab5bc2d5e21c468af64849a5d62ad08d5389f5e8590b1539b526f369a9434e5e24c87a5c7b9ec1454eb250f17a43cf7649f52ebb09f4488f10a23cda97468aad5cabcbc4b8f7217f87b90e7308f43aa49083d9f5563992f7ba5d92d3888222854f911126959cd4ad32ede75b10f8b8c96989f34cae9a6bd0bb13ed38bb250a09755b24948911fe8509206f28a14fa9764aed6e07353b250f1622c50a14f578db4de62ec55b4c5d57969d5cab87334ec62ecab957adb4eeb0f0bb87887aec21d0a3ccdad346887aec0a29f3f97b36b4d921fe4fc6c7f8c969a3c1cc7d5d842cea7d0d28d55add6b4b011aab39a0640d2eb75a85aadc7b5d846952870853e90e27c7fa1702b169d562331)))
(br 154
(br 94
(packet 7 6 8 0xfb8887da4d0aaf113a288da267b7991b23c8dc1c839ee14ef33c9ee9646c7ba3c93bcc3de22971e70787aec5f9e6649113ccc21ef114b8f326e939572af2b42c46b624a88a3ca3bcc8797d4fa1662d3)
(br 86
(packet 6 7 8 0x12eb11437faac1cd0ef32ec588850ff5b6483ceba484f3ad9854a3cd82d325212e7d8883fad4c718e7b79913266fb498c116225cc7899f423763909cd56cf)
(packet 8 8 12 0x13117663c2c0eaff34d4ac10c70775fb054af320e3cc55aece22ed221769f1e6a52262fdfeab608a71a62ee0eab0bb294f6910730e6bb4f839afc4f9e6d352839afd56c11e839b3c898ff5d89f799c4445ee2ad624389f39a3c3cd3e44d56c15a88b926b50fb07139bcd6abf10e64962d30839cd7e20e7364aed0a2ecd30bb428c785c6c10190b4c18e735f9a5560fe39afd9ec117e29c5bd0e184735fa95a60d34584949abf4886930a958e27d76f3aea341cd7e4dcbf558611ee5f9cd9e19e8717e2fd562fcf7216b5679cefa3042fd76730c1122bb5fbcc4dcbf7985abcc7b305221f6859e6b539b3d1a07360afc4787760b3c1cd7e3ecbf63bcd4a21cf709f83aec20ef30af3cc94184e641cbebdcfb115d9ec57883cac798f71e6fa7b5da15929d)))
(br 94
(packet 6 7 7 0x20e42d9232483992b755abca58b7488f39f9592034b83aecae8f34888f17ea136855d268f0da0e69f42c44a3bce62d3)
(packet 8 8 15 0xb9da6573718e2fcd3b4bcc1e6c767863bcecab10b12fa31e5f2b85897962c77990b10185d2d5631caf28418303418146d22e9553db1de6a55f8b12ab6910e31c3d9cd4af369ca49b8b9cad8e58879a9439aed9219232526bb14a558a71373fcc5e6d30aabcd4a2ac952eabf398cf2948997eab608d31e6bf48b1e522fc1fc3fe06735faac19ea7798911cd262071155ad43ce062acf301278bb4cae164a5e7039bb1c3cd7e1cc0febf39c1d92bb016652f3368bf6081ed7e5d992ff192162930f69bafe52f398b4efa8d17e1fec121d561e62d4e6cf13e5f4f6ab1560c15faace68d888871560e683608c779afd4a2142fce60ba8f5ab3c48839a9e7e2fc57df60ebb64a745b8ab6785bc0c56452a458ef316e216f367ad4679822175963aae6e163292524a562f3305a620eaf24e94b4c4983990f7d5ab3d92ad)))))
(br 94
(br 154
(br 93
(br 133
(packet 6 5 9 0x3dc8b8c1b3c4c2df4d8b913a38b1dcecf191178d833d6b490cf8ba0cb7acf334791b79d2c46cf3988ad3dd830f)
(br 88
(packet 6 5 9 0xab23cfa2bc558f73d9f5a6274a385b3eaae1f1126265a3632c99a3ca6b4e9632c1559e6593383d163250d3187c5c32d07418cf4950720e938c8cb25da6ff)
(packet 8 7 14 0x46d1eb511e399fc3c92741cfe44d3d4b8e6ab06091314d2ead23d571710f44cae24f3d8dbcc25d199e825e7af31a6aba5bfc23e2e07b89c441ce9a888609cde69db791717f8bcf63627b192626085383d2dfe9f13624427a5735a6d2e3fc8b919a69e6570f2cf29b07568d30b59ebcd330f24ce96cf0751e4fb07478ff1ef6912225473191ef0f608b3cf44ccb59e88f0fa853c8c110ab1a5d2b191177b84ea1479c1cf30f2366085332c79b3c8c8734eb066623c1e5229d83d2d3e0af28a7da593d3de1f1113329747a2a36f33de245e60e1ee8f1ee195427b6488c91992a0e957f825d3e952328795c41e32216274512e49cb1a0f194abfde76519211eb549c96abe50d274fbde221638ccf493d2dff53)))
(br 105
(packet 7 6 9 0x12e8d12b5fc449c8bf7988cbfc65c5e9a23c558a6d2dfe8760c0432c9312e21d1e8d28a43c4dea6a1439ec25a7b9b8939d43e90a8947a7e22f72625687d0573ea15960f21f50acb11b56a5dfe1ee7901fcca7d4fa1427cfe1fd5a971139c8a2c4e8e2ae7f879ee22b1)
(packet 8 7 14 0x2949b050c4536cf0c64dc192bf3ec9e2952f334990b12e5721e45c64c46b6a139b2c2744f9cd4a0b14fbeca18938dc2c5392e25e0211b2bc2d12f342805d93a7cfe27d2ef30730e68526e2fd2e2fce69f79a4d9e52c24d928793c7f8f3b28d221c41bfd620ae85858f721c691feb1839391074b0bf859659e7f14b7f867bfea621e43f033d859cc274aea9a5d96b508ca5e263cc44d2f2d08bc4d2f194d8cf1570b02ba1d572705727d0b4a8ab4cd0e7f2320f6734a8ac901969cc8b99f4b22f3343a5c216730c6b59b847c2e1ef765b047d91b858324ca10ac93f8ab87c44f6af)))
(br 146
(br 105
(packet 6 6 9 0x9b9ef2912713ef74784fd2cac8b19bd163f4d17621c428e69ba7deec129651ca5cde3e2ecc994cc48093d406d247d4a162872af6923ea3cde6221c5dcbd82ff0ff0f73313344a028fa689bd1e62f3)
(br 93
(packet 8 6 11 0x39841ade160de8f11a859cde68906b4788f4e8b7858e6cf129488731220ee914e94ef33d85bd8c35847add372f142286522eab74dc4d9e4043b8aca6d6ecf20307a5b244da4e83943a282b923272cb074e8a2d1d3d8882d6def70b2a9a256a68f5bd9c55d1e172d02d59ef39e87b4f4f233c34c1d6233d0719e83d2c49dff2fc592f20e27435a459ef31825b8cf3049f0b5082de575bd4c678b1a2bcc4884eac59e29a9560bfecf19)
(packet 8 7 12 0x47a6c95b2c5293624596bf083858733dd4210646626a167885a85960a72df0b43c0c9387343b2d56c104fa94e6106a526707819111378dc2c98a6ca1bcd0a14f032842fce6850fe39a3c469194789f09f2ea445f9cde69367827edef327b0b136f727a33dfe50c8f1368d7989b86d4d848a1d564f0691d5826796cab821ede83a59ce17035b90b0f721cae3de1646c58c9e6e11ef3a59fc23cff93893bfea646e167365ad4a59563de0640dfe266449262ae87691475a90155d3616024ed30b3dd0d7eaf)))
(br 133
(packet 7 7 11 0x4f89b5ba0c5ba344f95387aec1ee7b2dd1205d5ba0d82af11a13364975761eebb4f8f70e6bb4e841add5f6514721ef70574c522b75d82ae62bb055d356eaf4488baec5d8c235add82950649cd962dc5b9cc7f6084488955add5ea51e64e47b8735dd359632d8232c9fa9ab727b5726289dbd5630459d762edeecb0c1a18c18c85da1f431773144a022ceabd967ab7a9840cf3449579ec44b393e79d366eb5)
(packet 8 9 14 0x41c0fe8397937a9b2c1394ba6d822744e92f6720f455dc4c9796127c7b9a632cd34b80d73342a5d772f9e841d768f27a586ea5d19e9c9614f597531333dd966984e96e4f51eb52c29ed15772fac8cb266099cbd6a9765b3c5bbdc4c411f614c667854a8b0ccc10a954bec2bcc4c1cd8319a287308fb08b746a256abba6c5c4f8a54ba025b893cbd136792f2c2bf26e4be4f0128a13abf4ba264bc2cb3db0a6f7993b3d6a4dda641c4f64e10748c9ec29d12a0c14ac668e4649d23223ef27d83d1576f31315152a2f24ab0443d2a10347a35535acc67a25c93ad42756aa2aec3ea262ee7b2f67869e14a981f50ad34f85aa0483a3d768913e1769fa2a741cd9621c7d91e9f699764bd9f3d7b8608b4a5caa951a641d76192bbb4cbc81857b24bb8986997657a14a59edd440cf71435dc4ea656c7ddd52f9ed165311))))
(br 90
(br 150
(br 100
(packet 8 7 11 0x33c266bbb3ab32f15a584b49cc29487419272f65a7425d762e53e035ae6c2f797889a5ecf1265d92f65bdd3a34c23576971a65dcc4898bb97b3e7b1104bade0223c9e922975d87d26e9ed548f6784b99ec7071808d319e49e573d4789711ecf4e91363a36ca25c25cd6c712f011194f435a7a914baec9e93705d41b1c8f30a6bbcb3e5ef313a5556e2dc6596f2b9889325e8f15e24deecb5283e91a8f2b49f2aeab09d4588b23d566d1773322eab91755c47ab2496ae9db792555ea69ba0d9f0b)
(packet 8 7 14 0x45d76608bb3dd970b11e22ebb0e6c185a3444d8e9b85690acf0fa25ce62ec1cd06cf2da753e25cd307183aec49e560832e85d3e95b7948b3d1af30f74bd962ac31d1640d56c132c33ce660a5e12b44895a260769928aad5c9fa6ade160e687126971214bb2c1ae422329797b1c0389351a975fc0490aae10a8320f330d7274f8b098f252675b0c7999039ed665e07da3aaf794844bcd62450e8f2c224cfe11e9346a745092f4792721c484d26b45b1ecacf081d642fe06839b9250724e8fb24a4d276b26d63c2de6a5040d7f3731e1622416d1b3d25e2a68f9e8aba0cbb44bdc24c569b58e2a7319e8bb0ab0ab359cd075716398a7e31c9fa06832eed32b44c2d6e3ec3de0f131579ebcc3ecbb44eb658e7b2f0f74f95740c21d8e9bbccae0814eaac31d16f3369570a1207672cf314edbd3741c2d9f11))
(br 136
(packet 8 8 12 0x11e0b7558ab53d2e630b05ba26631f0bed845f53e2dcf346dbe96216f7c683ce970b14b5b90b41839add7642de68d448cf079a4e6e0e27f63a94478f70ea51de6894385d1c54a8d085c0831d37c0d1d0631c26ec7c0d1de66d58d348f86044b4ba691f19ef7c6ab46594a3034d063c9d62f310727ce6bba394b25e2bcbb58b2e3e55c81cdc60cb988fb7e069a3ccbb0f34588739b3efb4b85a742de2ae3f8106d8fd869642c58f034b608734dc4dc58c0d1e8fd2d9f3d)
(br 121
(packet 8 9 12 0x2ec9b93a4386b39863d9ca5cde162444f9cc8c88f1ace69346b3c53501978c708f23aed1a22c2761673046b1d4e6b11b5509e9765e3988d43a3d9ec906b23c7fa9c1959e49c32b3d969d11f3d19e274fe4cd4e69d350e4dc5f94d5bcfd36b10c72249e31cd62070108b1ad0ab1aa9032032f0fe1fd8eb14790344c5f8c76595531c2aaa72e91ecf81df53a24e31d27b7c6432d3b4b15552c90a2d1a18ea734d634724e24eb1aa8bea5f61a5ccc9b8b791a936394b103b4cdc40ed2c732881b1d4f0ba68d3206b716e9b15f52c52d9f274584d841975628f14553afc7f89e22d1e35b3e0623da76750e7aa5)
(packet 8 8 11 0xd317633e329d28667cf4c68cf0736590780a746990183841adc58aed9e8dbe8cb17632c54aeefacf9eb245d90169819eb165afc5da6f7d4e8cf569430abc651ecf9ecd49e82fd768d678a3a0c47a7d4a2ec32d3aa5242cf64d3447881c054b5b88f32d3a46cabcde7a08f80c0c438a54691b4de7acf588c127a4f50aa501fe7a8552ac43988f1cd764648dcdd96cf9a89d15ecb103488bec84e62ee6616ebb0ad5bc0d06cf6493d12111f5910e8139b3c2dd062ed37448cb67ac42ad6e26eb714b5789d5f8a5abd63554181d50a1d46b39adc934fa969b0b))))
(packet 8 9 12 0xb152bcc579e631d62cb15e14ab163adc3dd9658d26245e6cf09bc842e8979750e9d88cb4678cf2af0b638c717667c465aab18e24d7679846b1c2451abb67821ce6cf065a0dfeaf31d4a28479a06a5013eb2a14daed63192029e982252a110a93528b112f5389318ea158a95e6d30cb578ab4cd8e1cc49abc2c5e6c7099b2d5e162a74cd8f072022c47f08f21536776991f1a7336389ba971f1a690bfd5f4d3d84a83fd3e47588479266153b4c22c2cca54e34c8b58822e5e22d1a5d42c69916b130b1d4a04296d0e930a9438734189d55839c2c41953134db1d9ec9))))))
(br 102
(br 121
(packet 8 8 13 0x2def22dc32d4aad94c74296522dd39a6c6c4588b4b91b4d89711e3f91d4b52f27659370718e839a17375291d83c0c22ce24bc6d6e11c8f05e9bd6e89297072428d8b98ea5d76b516213a97658a6dbc7fa5d6e22c8e91d52a5e4efb14a5d8a50a560a7f29858157aa9fd0707089294e6b78e92d25a27e975bc743b9473ecfe4cd2ea59083daec39a4c24ce73700fd4a235826b24ce6b70ae9ecbb0c5d36ae4713fab9aeaa978dafc5d91b4b89317656854a4e9a978e8aa92d25b554fa7e1ae2e51a9d2ae9fa6c6c535731d5e95b1292b8a392c1751a573b90e9b1039084dd5c153573ba7e361473aa6e7e7b23646c3f94d4fc7e8a2369fc7e4a8923a3fe4247415e9b1baa88dd549393659c9bd34971fa2a5d62d3)
(packet 8 8 14 0x43cd39984da344fb4e36c12962aad38dd3499aab694745a8f72731b6580489648b594fb05a72514d2b5075d841abc57bed1b1070f6588328626cbb96894d5c528b9a3cb5970f17e1ed5e2fd4a2fd3f49c6d7a4ccaf4a455e6e060da6af374196925b375a860a2d7f032ae2434d0d781b0439a94ae83a660e7075a849a2d7f1b15e46c21506af5294346d822728911210a9b46ca420d823ecb51f68544af4314e6a596c3d6f0b1074648caf5762330709f8c8febd232464a1d155ea56589732c031b2d3ec192af5a6065c646596e524b1c655efba6a94196d3b2ac6422fc29452adce65a81ac93aa9cd7ecb0b1a097e12e9312eb10912d64abd8caec15e14d1f3f11a4fb064a24c3b92f4558b4e36ff))
(br 142
(br 105
(packet 5 7 7 0xa28cb96c443ee42f309d2fe8a314f39687d98ac990d345a8ada28b53cd7e3ce433f)
(packet 8 9 12 0x3245b89309383a657f2d16e16ec596c84678c94ea42094add229505cb3cf32ce8f4aab483883a465227592c596aec2fcb152852adc5554a5bafde60a5b3d045facb3f648bf2327d8fb3cab45f8fb458953ed1e07f37aace2a5678a4a94fb908b719e55057a4d6e2ecb967a542acbf67825cbf48b3d32484d764b141f64ba4cb79792f5364213655a641ccb2b716ef35fa965aa9024556b74585cafc548f247852aa4c938d16aa8c8b74845e51f2f968b717f5d2be23eaf45047a184796f45aa9f7630b0c9d5daac6c7995a2dc5bc86c32dc982dd7f5529216ebfaad042de92a0888d9e3219e8f0c9c0a5e302b89c57eb7aad141e6bf88a5f2d9f83cd03192f215e71a0ac52f14a2959e282915bafc5b85e516b70812e6c2bb97871126b75fcb60eb5))
(br 98
(packet 8 8 12 0x304fb10764aec3253988976f7242064a768b114b9211114fbcd82d30ff04a51abf39a95562f5ee2bc57a22b510b578af156a908d39b054abf16a2429d528b142d5ec9818f3242ff0d77991b485fe2acaf242ff3dcfc4cb05a72517e46c5dcbde612154c0c5bbcc6789f034ca56e5da65830b0b547a5e4dc47ad440d9ea97bc45ae0bd7dbdcd310a9c953410bf5e90764c2d5e14764c2c24c731568f678f32657ea907394a2224273156889212f248d5653036788dafde6c10b7978a97dbdd4b2d)
(br 94
(br 150
(packet 8 7 15 0x8ca448db045296505fd966ed38c82dd82a5052a5c97a6d8252da6d78dbcc26c3fa4e064bd0f10f4b992f75d9411ae9f08987beda61a6af1ee1f68710f43d55a6b909f21ecb7ba953a25e2bc97a650a144494a8a5d4e6a7d06596e97ca53240d0f8ca958213f1912a4eb2427c40d3669881a6c4fb4cbba9a3c11257cac6c9eaadae22464a0e9f579f44092f44897c0c12e8f65bdd92a55ac441374bd4b6ba6d6a558c107355d0c60aba55d7695222bf87829506b72ac5f96e232a5a6daeb52cebb125106a1b067a5fabe070b)
(packet 7 8 11 0x1ef1133c7f86188a2488849da7117bb04588bb60917ac86586bb06174b878cb0856ba2ed37bce40e70b2542ae162ad0e20ca50b31142c0e3256449eb226def113fda62329112a24e9369c6c698a588bdc9b867b5ca58d88929622112910bf8d849cdd5ea585c0d6a10b48a245656a127aca1cff69b06ba34c1a71b8bad442e061565050b5ac0c3d8ff60b4d2a7ba467325))
(packet 8 8 14 0x33cf71567b8c12ec294afb3a0c60aae06304f31fec969a3c64890bfc64cfcc169c7c11eff469112c4f33682c55f0383811b035bc45823fc7b8f33251181b5d9e19ef70b19e9591598dd2c8d92fac8b7326fa14babc6c6bcde7b698582dd1623637692b226eb717e7f58d15e70352840d12a54d42b4cba1943908ad19eb781b242068dd051a242485a6d764867c0d4af32961a6874e8d74680893cb2682afa28194d30d364d4d1e0cf4fe56361a73d55b5c5f469a7c9ec2d92af3e87bb2d2b34c469ee7910e7ba5c40e5e24cd347cfca092f126f75dc1c4f8bb2beb09614fa4dee0d761194aac2e06cf5c92f2e45b97f0f16985a5e4f65619369a0c0c2e432ad2a99784dc0c41aa56e0a949b2d92f752c465ab5)))))))))))
end OMA.W315FirstRed
open OMA.W315FirstRed
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro r h108 hp hmid ex0 ex1 ex2 ex3 h3 h15
  rcases ex3 with ec | ec
  · refine closed_to 119 (by decide) [104, 141] [106, 145] (by decide) (r_init := rr0) (b_init := bb0) ?_ ?_ closed0 r h108 hp hmid ?_ ?_ h3 h15
    · dsimp only [Bit]; decide +kernel
    · dsimp only [Bit]; decide +kernel
    · intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact ex1
      · exact ec
    · intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact ex0
      · exact ex2
  · refine closed_to 119 (by decide) [104, 157] [106, 145] (by decide) (r_init := rr1) (b_init := bb1) ?_ ?_ closed1 r h108 hp hmid ?_ ?_ h3 h15
    · dsimp only [Bit]; decide +kernel
    · dsimp only [Bit]; decide +kernel
    · intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact ex1
      · exact ec
    · intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact ex0
      · exact ex2

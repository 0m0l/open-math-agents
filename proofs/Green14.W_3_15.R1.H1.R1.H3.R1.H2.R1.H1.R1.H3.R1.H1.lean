import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
import Mathlib
/-! The bit-parallel progression checker and finite-domain bridge are adapted from the landed W(3,15) proofs by Michael Siebert and contributors. The packet soundness specialization, search tree and closure rounds here are new. -/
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

def rr : Nat := 0x2000000000000000002000000800100000000000000000000000000
def bb : Nat := 0x7ff400000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem closedNew : ClosedState 218 (rr,bb) :=
(br 120
(br 103
(br 81
(br 142
(packet 7 8 11 0xa91528d28a42ec71f0a98290b4a92f2166952cb453846b0c97658c718e9b0bdac8c354b2e0a05e94a9b5bd34276a73985ccc50882af480cb6b62867abf5564e49caf4b392d80a444c845a35fa14354a360ac365c9c187394f49893b4716e3d49d9c9452a739c5a45564e61630c970b8d369e0b5acd9c7ad3ec32765c0c8190140d4a32c53daf035a90b04d94b855bd657b1b)
(br 107
(packet 7 7 12 0x2c652c6c8f8b1aa48d86952b165a0468992054a6b33d2c61a4eab7ac044b5ea0c34c85f46ce44a583253597327b4f8dc0c4b64a25a93cbc1428d97814a677a94996cbc94c94d74b1823692f279ee9b61892cb55705)
(br 97
(br 128
(packet 7 7 11 0x22a990cb9a92724ecb828a714e6d7aa34a692241c7aa9d1ac512519419d33157a862c852715b7bbd65aa51676588f2ce2728f21b2c4e6f2272f527335b39ae961941ca3c135249acce1bc4c99d4a7d24e82a358252c358bc9f596b3c9e5a2724e4be8d05f46812532672d891379f42f86f3ea6deebd)
(packet 8 8 11 0x7d4c8812168d53bd45bc3de1610e10d1b6765c1deabd1071ef25948fd22acb5e865c1c2065b4eb141244dbdd0a52d0b62af672052b161645dfb350cb1ae0e41dfa2d32f3f62abd09ec9449dfb59969495e931116524d7072972550c16c6911ea8a8448fa9d1fa195ea99099b2dfa7aa366a41d0b21410cca2166544bd54a0852966952a3c6590a529f41125b24e27afdac9a65ac512762835a4483d24d2112a57a844aa50a11aa965d8e0a0f72f87d29c2c1e441e9a41e72673e85f1153c9151c9190939766a794e99d1ecb0fd233473392d3f456e0e499380e65f46846ce4fb5b7b9ad7a9f))
(packet 8 7 14 0x1fabd243050fd5ece420f2d083b165a65349055e86912596c1485a0a4caf52241425f4d165a6cb50703a3a944be0618b2d4f91b4b60220aab13529636c50b2895969394044ecb66b0725a7ec55963153545636bd48c9c5256e41c97a0f0b5e90720a2466a454456cebd65c9c7e85322a454bef7858838798a883a0b272faf597634f89149c5a80fa679387d43d9c469793c8834e97d7acb29a0b299ececb5e821e96bd9785385597d6f2905f3588713a5f65af51b0326a14e19d6f2946843a2cb6885a6add3256c9793d4cd940d7537bca57b0b9c887073216679c865a1e5b5310b9ea5b4f1821cc6f17a5f0bd2f91e0e17a4b5384e52d2fc1ca70cbb3a1c17a5f8394e1fb783ea649691534a944f4a782ad43989ac1d0e41ccbb1af4cf4b08d9696a14a3ea649ec15821a40da9965b057b273de02f5))))
(br 101
(br 75
(packet 8 7 11 0x9cc745863b1509d8e853e431d8abf43f4a6d8d7212f5abd41f442bf6da3f57ab9648b90b745a5a9b8ec144bc61e3ab58085e8a7cf592b9133a795f03ee66694ad3e431d7ec6c53dfa09d43d95455e85e9fa97b260a16b3d5144e4979c56a9117a5851b5a8751bc219c52a254a2a026b5cd3e3a4bd670d640539b3a1c999614bef22d4bd988c940416b6335864ad4471db3d3deb031152d482835a1ec2161b3c54b0c153ebd7a85353f0516535c744160213a26517618ec540cd0e5143cbf4d6bd5c84bd7a431ea4e4359639ed863b031569681ad1b3d8dbf52327)
(packet 7 8 12 0x9aa7aff0a926ab59ec7411e6393935115489fb275ca7c24f394e8835b94b11d24552b712db38b5b1c9c0a5bf572bd4e882ae552674783b88f2451b5aadc5ac9c2456e9393d57032024153e193331fa4553264a1d3a5b8ff0aca42b74a9654f49164bf4618754f8c9136754a83f40dceb335bae447666098a7a373599e4ec346c15523241b88193cbc3ac748d88dc863a2348d837d8e071d48add6a8b))
(br 97
(packet 8 9 12 0x12f14a1ee4ad168582c1c2990513f673591d18b054587da1cab2968b81bf422e06286f70bd2da061337ac2c295eb0345cbd3242c81aac246069a885968833dc21e526d7aa2e0e2ac4e65e2e5ea8b0fb5e845cbe3b037ea7425a2a6c72b838339347d9570317254a15fa53c81c74459ee4151f2525242ca296342a2e9223e5b0752b1c439013dd4a4d5037e8a7045ccc45a6d0a4cd073de6a990454ce8b99827a6deea57a83f62b4b0a54784ae6240672f553c0c514d64d850cd435c553ef75e92b2e4639293689b20c4058e4a4da8f145939338390163a2e5aa518e2573124e6b458d7818b2cb4891af2910e22cce08b32ccd3ea950a3411ea52caa112b509e6b21ef4394af60ac1)
(br 85
(br 130
(packet 7 6 11 0x14318e3d5170712227eb59286940c7e9dd071ea49606b545864c752e8f24a18f5b968809ae5c9c67e0e2590eab945880a2c9291f809af3fc490329ac78582969b2d40c4963e50e4247cfd2074daccfe3ab70969b5ea0b98584bcacd2895a883206638c780c2d4a31c11e6941a949688b4f9033aae480bfd1ac1)
(packet 8 8 12 0xe6f508f2758a7ab24262fd8d846bf5163158f351ea5158a46c8189b4bd4dfa474938c162893ced6b1b16a938c13145cad51f0316a7a8468f560a64c97e91d5b86bb143f67681ad6369735cf47a87ad0e3a40c49d3a2ca62a3516f58382a98f352743263aa53d5322947a896d9e77034fc22b4d529a45a8a562c2c7e8a562894c0dea8d1ea2629fdb49fd0d1b5290127b0315998bd56b1d5bc846388cac2ac9a63a31c52c0c5abd60e46c52d4a83b1d3247449d92571eab51032073d8e8286f55cc75fa97478c9048d65218e9fa3d446cfb27f4334c756a8b23a7e8fd3493b8d821a4446cc64781a5c325fe4051552864a2d25136fd1233913626c9e4e5235907fcc5fa4ee87218eb1d6e95))
(br 77
(packet 7 6 11 0xc74bc96c6c528f75b8f78dc548e8a28909a4b1b1d2b1d5b8951928512e254e69145572fd27a25b3b7b8f71eeb72b2fd27a12b598ec6c9fa364750152cbd2ebd18e11ef5097c14f54fccc13e5b13e8f25e9cccdeaf720ac7608f54041d63a08d8ed360ac75b9211fe8ec544c67a7baf6370b)
(packet 8 7 12 0x8ea5cfd03dd0a9752b047b90333842a942ca071d4b848c758eb72ca45453e5afd5c8c5145429217fc554a12d5cbf42965ab7012137a969eb796c6c12aa54ed6ec78e882b04415fa2d63a8f18a405fa13d47ad63b1b29e8e91d2963695cbc3594f23b1b41ce2414c52e50a3f41656b1d16a8109d629055aa951e0b4cbe570510525f2536a9582a7051d6397cc60a192fd415fe0c59f90520e96a711e3049198a65ea1073149420e5a4842d4ba8da688797d1c928b57ac054a0975aa0c2e90552880ab243021d9e766f4aa3cb18f51cc37a969a20e8f3114a16a9129676fb8eade068b))))))
(br 97
(br 83
(br 133
(packet 8 7 13 0x13f0999ae8e29769b38a3cfc829ef33bf99c80a0a998b3c158e8f20a297677a90556a8c568b3cfcb64c4999e499cfd9a4058252d2118b3f7b858d1a6726658d1b0151adc2de3a19abd9a93d19aac9b58a43c5e85ea3e02c128deb39041692416b213d82b069f690af568990d24cabcbd51d761e18e7717725abc29f0f6085fe2b5d1778ae055a5b9f80d701a7e1c41692202a30c143c3d7b670bd6285eb066a8a8af28d6782dde974303d6c63b988c13587a94b82cc4c5ace4ae0a6b33864a66f527f052d8ad22a989319ce2dee45498c158e1ef4109d202c5202f546d344d59a4e5ea991ea568265ea6780af42674f80c15472f0f782856deef59c93151c27d3e6707)
(br 149
(packet 8 7 12 0xb6d0ca1cf44a59a45492a873dc0dcc41ec6455872589296da1c54c0cf71e54c4a59a27b3fc09cc8aa7b63b999c669298290510782dcc4154b1550b1c8389e90766be414547ab67a8ac150a4f44151f250a2cf60b2f28a90c1c19e02fd7ab4c83883069a5a3c509065dd4b4793e0a132a12241a5428327e22494a947aa84ce8f6688f21c829218a8fd9e8fd4394328687879cc4953d87887a0b2918b3d9fdec45456b16874b3d88aabe8f27ea5a8b471fea3b04c397fb193d7abf433521a3b0e5fc90c06c70735abc909592ef0551cc3d2e5211ac525e47c760228f310d79fa8e7b10f0de15cd6675667ea3a3ca28c582cbe7b03)
(br 85
(packet 6 7 8 0xa11eb0f28ea592183c0c5097a21d431ee1e0ad9ec1606c11073054a40d5ac715a415ea15a9107e93dea41606794792728e49eb7131037e9eb211217ac160ed3)
(br 77
(packet 8 8 12 0x19c214cef728c8e82dc3719a3f2d9d67a19c1d5525b0ceb98289ed3c144b66f10599a522de966792c0c8a9ea8290511abd3d66641497bd5a64144e54641582bd18280a72f57b842bf4f50b619c7b7e9d60620af510a475eaa31214953e1eb139cbdc9e94620b4911b2552ccf03b39ac4cc46bde2e19a8582833bf442a8d7a2dcfd2148ea5ea52666496d10f594f61f05105999ee21f05a5c96060856991d8193987cf40f6fd0f2c1338b3c7452c870f51ccc2d34b82bddeb3114a45df227af914b4d8a83cab60a29452ca5ca4f723b3d56c9452e7a4fc48a972918fa5cf64b0581833a5ed32dc4c89ec14a690592a94da2953ac11321e53a0a634c9e6d22e9d46a8dead7)
(br 165
(br 61
(packet 7 7 10 0x19ac720256abc3f435bd51a40d8e4e89d24aad57b249e8c76493d6b92521ea911ec79f901262a1c3c878f52dcda56aa44c65ec77b80daf77ab5c92a870f19a2870f5e93d1af0109ea16d30f7a99c494db036090121e16c715255b4320257d01c0c955f05)
(packet 8 7 13 0x59cc707aa648793d3caf58339129878ad64810b697ab0494b1caf82c9444d0e2f52521ea14c83cc05131355e880c95ea67468c50d243b060aa304a4c987a0b25a48d7182f7272415070f7aa06b71ae15b057b8d78a8a380cbc3365228d0f8284ca74225824cb344c85143ab443d9b8157860cd44a5ef254547b94659d5b05a4843dfa9d28c5691541546511178790e2270f42b057b43036bd60a5155e81852abcb38829b5aef509cda55f431057a95e81a3c29a6d7a905698f54553b2f4c847b34f515f1504a54a6d6b8bd17a5b1326d80c158218a66d2464bd56e04091af592c04335224951a2143d64a8d6bc15464148c8a15ec82e058240546bd066e836351bd4989468290160c0dfa6b))
(packet 8 7 12 0xaf5bc11d5099c56b05473322a6b82159b079c8f51eb076485151b49132c912f90b5e0af723a21483a348127881102f520a285ea8d23abd338fd17a83a7427e0ac103f4e9821fb1d5e84e99a5ebe692a393915226fd09999dfb1d20a4160f490a3dee5e06d46b260e08d64c1ede266519fa1933383a348533bd5a63f44a68f0720f6f272464609333d7e93983d8c3fd823360e28a9ec542057a4c85b304eb657ec9d5e16ea18cd3d673131f3151ae3256ea18d797c147a85150acd1eac99a8c982c1dee6b))))))
(br 123
(br 133
(br 131
(packet 6 7 11 0x17158e930501ad3f31b194da3bd45244ce936382c84137a6ca5eb390b8d26660acdeef3051934118ab395b4d17a534629eaa3b7ce6b631457b24b8ab61068b28eef39a1821d8b5914d99bd68f2d)
(packet 8 7 13 0x27c2b50e0d7334f99c8a88a9ad3ea30f54b6ce41418b139699515569153d48c8f598a968eb713118f2d668cd9a896adcb7853439357c97aa36284f65287adc4c69ab185b84293b6f4fa64bdada8deb3907aaa441487bd5526743815cb6870ee8b14b82d655a1ac142752d84ca44ad152f52983d5333935a1c2955e7a8c91925bd5f2135a2c628a6b165a51e2a2bc60cc60a2948aaa44c96c82915c0c3dea835b8c505ec5494cb4a6acab42f58a1354ca525edbdeb392b20de5d7a8bd20a5bd0ef529c3d47430a0cb68e526665189e94ba6d1ca6ce662314f54d43a8a37aa649c92d272f532d36b226aa11055045b8bd51b143f3d272146f5adcc6c72f))
(br 125
(packet 5 7 7 0x5bc845162a28aaf15e315472d5b93512d5b946c59c93515ea2c568717)
(br 165
(packet 8 8 12 0x1a69b13644c8b56ce489ace0a63d49d11d7c27a7582d9d363d43ba9443ace41666c135c942bebe4d49698aad9c833c4c5256962eee284f50a92bed38bafc164a7b10f7a94a053b488bb3c3d5e202671ec5096c31e0210f5f87abd8214c50902831dc6287c94e4e8720a1debe1223a9c50e7b0de4b40c2afb8d148e28b053ba2d5b4313131caeb04ad58c495ea0f54cd6c63d865aa4c060b2f0a1c155a4c53e3d5055089f13283286ad20aa13a896a7c0e2274190550922af6284b55e3155a9110f82a944390f82a84f6057d150f82d0c2a5ea15a52abcf523896a5f0562a0d16142ad29a7c898d360a262cd3a96d3641464aa41ea999c85b4fb34668cd13ea11064653ea5a2abcd6b7)
(br 173
(packet 8 8 14 0x25b07066a2490a656e4860e73105998b641499cbd8229aaf3347a8a9218a6c855e89105508c12da356e504828274cebdbf86099cbd9accc6299a5e924828675e85ecd5054ca460e9f18a4c84890b2d4557a22a3d6034d8b92f11212d46bd56f012923d56397a9a1eaa51ea8d0fa27a9997af4ce9f08ad354912dbda2a5f97b5e0aa309d569324b57a02c8fdae5f25e224be25b2f6b87ca455a7782856cb4a2a273912d3d60ec9578a31ea751222b4a12dc156e7b22a9c93515a4ccb60e2dcf56485353f2d1eb014bc1eb01838809932d2de97bd56e6b24e48549143b7a4f2d8384f54396c9d45569de0a8b17a3b84fcce0a15b2d202f5096c04d698c156e9c9210a6de6660ea77bdc05311339ed8e5e9b)
(packet 8 8 11 0x25b3f1eaa2c14898519a60b250f582cbc51d5e92856d244c59b479693724296c0498a6e27e6697d2457e5b4582c1c1dd4635c35e62f5829313d44f6ce98c156e1aead26210596cfdae7b25a4151a27b63b39172930f98adc82a02568876ba8e4a0fb4907751a62d70a3a4c044c69a2b68b63978673d46b8ae9835f98d245b9f345135a48afd1466ade2f390d714701a4cbc998f53356e2dc3eab43d6bf0118e6095a24a494ee14a6744d7d46d782d37169b)))))
(br 133
(br 131
(packet 7 7 12 0x1333920a099acd6d461335b90cb43a88b12b33d365a5260ac714d9694d335ea524b1d3ca49d60a2930529a51eb2524829dec72d1521dcdaf53584fc1433bd45ea740cf67416925b8314f580d34416c6bd2922668e2936380cb4ee2634d1355e9357ad3c32e9e415ea53c4d443b3a757a674f9ad464b58f33)
(br 151
(packet 7 6 10 0x629dc4caee8720a14ac5969eab715953e9a21ece414accb56f33062d665a10e4f16780ccdea262b71695750f2b13d22d0e53448cf56f6382c0c4b602a78969ae8e2b3670a6a6b87c5d3e665dc62d6d0126347a580fd3c21d7b670c7d1eb74bb1a8c9593566856c548994b98c14eac7)
(br 156
(packet 7 6 11 0x994488799d3715a87132899eb349897a50d5e14327ec789ab42255e2f4a6cd8e9d450d9a63cd4908910db479687c92d5ed1d375187ca8ca1abca6a532d5bb1443e7a6684cc3d5e2823366e43c4eae50e990cd13227e63473390143af58211ac52066d19b0f5b826686b72b281cdd46f5)
(br 161
(packet 7 7 10 0x4748e91356c544754622d9b2d15a24224512c95b96708e3d6cf01518ad4558f4b121569699b86296d6e1562ae42ad0d2b491d90add163348a9658e9d58f3f13d82859662f52ca2f67b0519a28cab7a9495ecd58228c5ce7aaf18a7a85ce9f3d8aa1e8e0af8eab58e5043d68f5d15d7aa3b712ba4f6e2171b4cf47ad7559c3c156f0f)
(packet 8 8 12 0x7706b1494ea3ece3baf44ea1c4f54f5b915a3abc8ea5a11e43ccc59e02a37a89bd249ba634f82c0c04f7ac0d1e11e57cfc828f580c0ed21ac82959a3a1ca5822e0b6f9ba3e66296f52022028799cdc8ad1d4615b1313147c158e19c8adbc8ad1caf2424f6024152b9b875266f5a3c0d9625aa525a82ccc4c54640c2972d46a8dea3d5051ea2668541a659a4845195e9f19a28d4196c041469b0af284cec74cc754a8920620a4c59b031159f8a0d3df6af9093d4143363a82c0e6640c9099b651334fd3132c148e8af5255b15639d452a0640c35846a265a9f5190115a44c149b8d2a557b156f4d)))))
(br 98
(br 153
(packet 7 6 10 0x45692f904dd3ea313f07a6c143d88b478730ee2951e5ba2d0629f2f0d752a3c8b869404ee2f48bcb53e45daea304fd2482cb546b735d2c47815a4383907294d68f69877048c1cd33b9ec838fd09f7a94127e5b078b87714f8392da6c049f829ad4612d7e96397c144b53526b4d82c1d175b)
(br 163
(packet 8 7 11 0x21d560f6854e83da75f2730963d8871074391ec955b4c5b85bdee1e1faf58991543ca17ca2c1dc8f4588f5584fd0b1315b89be4f6af13a5788715ea4ca5162528b51903156d316e3250e8b19a16ec990abc7d8ee3ed277ca8c818ab23da641d03459031f7275185ec212221d3a73156d31ea3b96e8b055a1d7a43cbd7ca8c28d5628d074583f6273f40cf6af2c8772bd2f1258b845bf52587a3c40c7ac4d5e4b516b725a227657ca8e961b2061d4a92dd1613aab10f0708583a3da65147c90190adc969132527cb368a294c990c1cac8911164e964908f6274be856493944df2fd5787dd243ed1aa5cb42bcbd4fbe5466b)
(br 173
(packet 8 8 11 0x459dc17d6e45cef6f16e25e4f6b880bf62e6b12d4f8fd41d3a41c1fa56cb60a7720e15aa182a3d161bc5e8a145a3c20269459dc4e8f9a483b852de529c2c165a6b51c9c5183d85f35b5e5e7e8ad0d6ab2de244d6a314549c9ca8a6b5e882b265a8f83b4c07322e8657568242969ae2f4d113b3a724b43d69b1735d2d6e2dc11ef92bc9ca2959091518c947d06c7177e8a32722b68a4b6de7b11e45c9c45d8c4e6feb79354b4799394d29a5ece456451d062f2db19ae0eaf)
(packet 8 8 11 0x41c23cb7a5a2c595f63f45ea7c8bce44ea0a7ab5e96a30a943883a951e20a8f20a414f56ba8e9641c64bf47aa8d56d30a928e0a4950794c0c5155a43d6e83864c8421e0e5955840cf6af7d94d22682cfc4153d43857bf5259f8518a321e8783d3f16ab22e15eab29857a1c22f674396c16d250bd7cce50f135182454624a915796d6f4b2191711e13aab6989d13d4390c45d92fb57bf420b0112180abd570709ebec8a92182d2d5eb709c925a5cb62e41cb714b7ac5e023d43e5fa45e73854fa8cd76f))))
(br 128
(br 53
(br 153
(packet 7 7 11 0x3033560af45491e29537030f5479364947aa968754b4c20a9f468c94e830493b2e970523a4762a9d08d2964160f7910f6733bd552183053356e1827707796a0620ac17aa3cb752a2c7a8895284b54ad72888aa74a512f6bbd53219451d9632ece671dd7a0a5d9e6a8aaf431e6783bd62e11b2d45d2513d93cbc968adbd4cba6823edf5b9ac1e0aa3)
(packet 8 7 12 0x1150f583abcb3851c1d673397914fbcc1c90b1f1759d5f6301ea96e3e5ea36ba2f4b065cf63a4b54a4f49eaf62a58d9f20e58dfb71097a2ea32c2acbf6c77f9a8d327ac128c485525fd46cb13dbdcb60b2724208f7ab2ece22abd2425199c0ef7b7e84551efd2b763b0abda61eafd242486c22945199e5e09990acef57ec76062b217afdb28b29159ee06c31d9384557a7ac5e9747107bd8cd14354c15962724d447c95eb171438287d0e28f1dd7a4f4486c34365c9d46474244a346c142ad1eb38ab28d3983bd413a488b68710748a3d561026720a7751af5a64844e9ea8724b1d818c5d3c205ea52d6c2657a474c94e841512a325b215289caf45e9929d044a8e82a521d844f62a4849ca05ea0a340a759a272f54557a590a3a7893a75964f4a1c8445d463d64245dfb67adcd417a66da60aa380a566d9e4aa38bd2d5f6f))
(br 78
(packet 8 9 11 0x2ac21dea8b09f9ab2c7e996102a3578c9439f47a903a6917a5a3c7e9a617a19d969f1968f9392114a40a8d5f5b11e2bda64543995647abc4862acb939432872133465865a7c8f3c847abca566d9c4959687b795c8e90f11d9e91d51abe4a2f49e893b2e431d8a8af1fa2b2fd0cbb0a66431d7ad1c7a88ec943a9465ecd5960574587533b2cfa3d4a332c65a2a7a9f50e21ca314a14a6751a6dae52c4a5ea8b08eae451a95ea21c5199d7a9b08b5c8bd51b2d1f33)
(packet 8 7 13 0xfaa308f51b2c157076988f51d6c11ea3968c111ea365ccc83929287255489493392aa546484c12a460832cae874cabc608c1ad8c199a8cfaf526640c8391d1618ecb65ec72e8f51ea40e3a8b23aaf29a5365e494a6d6c47cce0b2d51a948284ccd294c158223d030c74869a8394b51e4aaf52b347a88795ead9e8f529e5ba86af9091d3d4a566883aac5b9968b065a2ece1fa3f521a6d3d4b439f45ee6e234b3cf6968f218af1ea57c848e9ea52b34152cb4587ea6c9f17a8f6998e1f43f4ca8f5790eb62a47ea2c81b1c296067ac8419ca6aa5ea23aaf15f15569e4928bd1faafa681555a92bf452d522be1ef564a1c5788ca963acda392f0c717ad3479ec47a0629421cfaa97aa2c2072f569fa0a933bd4b76b881b1c7a97ad347a6c608c1338a919a9f1055683bc15527d19a8f45b2e6675)))
(br 78
(br 153
(packet 8 7 12 0x2066b0a5c96060897aa35469b2b6083d6cae853d51645c45bd428c51d2ccebd3590f08c99d465c61f1d65a7c25f3583a963248ad24a11fe33a2e26b3983af451c3a9ead78a8fd8bd2cd61925119228a948a99a7528494bd503458670ea0fd2f52b5c1fa8d51c5d3625e5180be8d5199d7b1d65a3c509ea2f9593d47641cd61ec455a68f1aea31033384d525a4d9e1e206c945e2d3616c33a5e8b060c3cb68320687a2e45a6c9286708f5ec9dfa819ae9612556c0d9687)
(packet 8 6 12 0xa510f518ff1470735cd410f569434e50f42cf6ca272ff2730720f0f9ab349c8a3c853983bd49f8d71eb17a58f522e48889ce546af2ce3593f40ca7c3cae87b78f520e91296a315665c3e8f2526e21e26534a6a3e7a24b17a580fdb1a8e97170cb339421468b47c9c97b5eb608fb0c9c8713d93c4c5794332d57212f63e5fa287278983dbf493b2e435b2b87ed2c28e9a1973d7e8cb1f2a326a32e7afd25e1973d7ea46c62872116165cf63b270c1698f53e546d73594d24b4b0f537921242fdb0c7449d467ea4a496960ea6f2bcbd9ebe68f15))
(packet 6 7 9 0x21f43a08af146b7a6a6487a528e941978af304a9a69f47a835a655e3d65a1acc706735a8cb194750e9658df6afa686b25b051a651bd65e3fc7ccb64aa5)))))))
(br 91
(br 133
(br 122
(br 81
(packet 8 6 13 0x22b631054c6870f28650d7b39094a850643c8dc755280894a0426cda9933a9c5054b96880a6452ec705979298d91d042d3ee2526628e94b0f739a643dede87a0c3e862845a8e69488310685282f74c926724049ccc45be720be8d4747aa116a2ce3f4696fa58404d299429669a892020acdbd0f3910ef796880aad4a203395e843c72898291b12220d1b3994b14b78524b7d6d1b4d96a3617b4d17b1520b2db189ec6e3a13da7a5f1b80856d7ba69015ecbc1f91a11a1b1eebdb18b8de51f23e5d23a45579312fdbe726b)
(packet 8 7 11 0xf717a98c6c2655ec904dd367e2873d8dc042657a25427e6b4aaf55e264f766ce427b1b0879cb05560a9a6c0cf70f766ce42531b9eb26d26d0ea46d560ea64d848ea944ca351626481b2c97a3e0ea994e6629b668cb13d8d8f79ca2623055cb60e2ae8625b294742d956bd9c90c968a514a10cbb434498a8357a442ae86193672b298bdc2f6624c60b03978a7cf4a4af63627ea72c73114a4f4f7a4c544c6369f27a5497944d0544c769a4f4bd0cdb692f13d57d957b012b22ad1344c7672b511d9e93d1594dd2c65d3e62304579827520a2d3715767a49082cf42cd755ecba18cd28609b3ad959abd0bdb2cc457c76730f))
(br 142
(packet 8 7 11 0x16b4312d468a3242af52d344b54a5ac6ca79599f833af53f0a5a389ead67f03a683cb34335322ac2067abd5a9b6720b528e7abd27f038da9c27b0319a57a04695a8898af58643430a341d349e9414f6865b454cf69a19627a8157d0e72b55580f64207363aac33883bca8e86484cd10333883bca8e9aa54c8ae9219fd0c5186696352cc606294b557d360a89141456c6999210c39ccafaec3c5c67a16a52e06b33fa185e53665b1cb3899a2f0e4f4576cf31b18566cf3d9fc0c8a9439f9594656a27afb27f4390abe9a0bdaeabc31e3e65841a255ecd049c2913368955793d5e846cfc8b13620df625686af66d945653626d9a057dc59b3d44ad67219abd09b33b2c8a8cd14266ad6e67327a9fc0e3675)
(br 130
(packet 7 6 11 0x52450d5a50e9b2113f4ce9a5cd4b4fe873d206628cba18cb15b43948893e43160f5996b342878725ac728ea3a58ab136c7286a3a2e7f131167b90750e5a187819ef4d23e16741d36074b18240c81a969b330a3999eea195b15b519cc87a6cb68e31c08329cb54a65c1ca792117b69a5cbc528a4a07993a816e5a654fd36c659442d261f31)
(packet 8 7 13 0x404a1a64a1a724cd394cbe47c8a74c9719caf49793f43e8623f291462bca335af672089a6a644e57b01272f92029c94b4fe87294290f27321202a189fc7e73293ad9444834c657ab523e0af55b264246c51a7ebfd0c89ce652c50a1ce54616751c4cd62444e6026b132891393590114689a0851a25f23e529139809ac57a52147394a72689b2a544a5122b3477ba959a534a6a7c910a5ac93994b343dd1631d5629a5ece5471362cb42bd5a43ca35e87ccf49eaf47c8a5a689eabd7a9f136399165358e18e3ee427557ab5fe13f50deeb8ab42f68652d3fa6d1e2715))))
(br 83
(packet 8 7 12 0x1ff3f125a490f989051399482359b679ebfd074b15f47e1e272f97b87fa3b251ff3d27a8e93352e0a235933124a496022529ecfc677f94b2973d82b5c4167e7b80e26746cfd9a35c97c15831f81a6c19a8526e361835b060c3d1f3dd2ca380769b3db044da2e970382823e5eb04e35b2862f672f71fa6688aaf63b1b7ca8c9288fb2606087a1e047fc0e7e27a958d9131018e882d2dff032de82853662692031d64bd5161fe80c6c82c0c3e60a23ef97e85b5ec3d82ab)
(br 98
(packet 8 8 13 0x968f74babc1651a28ea51d83ca4a8d9dc147b87fcccf74b91522aff6385286942c54f757889c541ad012455ec945bec4e6960a6a7ec6af7d8af8d814798ccd074b21e2bc579ac2cb47579ee9713828af236cd1ee12557d2e8e28eaf4f8af87c4c51d1f125579ae96455f6d77ca8c87841a94296de871ea52d05464e443e52691393c8fd534d3415788920257af4448b52029731d1b411016388dab52e57ca5fe12a2bdae22d5b290ea6ba247f94bad8accfe3e2065198e1fb2d5786e8f770f22bdae80e2421e6b9c4da0a592b1d8225c8b3d4b225c6ba8cc1448d71af313ca360a22c22e7a950f21747a90d121022ed056aaf0569edfe1c42d4873d0ae897a8b50f2282f522a255e97648519ac878ad3fc87638d751a843c8d629546bd041a557a20c9eb25faaf1136384e5faaf648a594d31878af6bc7df2ab)
(br 123
(packet 6 9 9 0xf525e236770525e28a7b14d3d97b17363979855a0ad15a8792be6269b13646cd61470d7438ac4df282a8c4ee9a5052d51992fb)
(br 128
(packet 8 7 11 0x23452c548d84ac6d56f5121528f247c57a3eab4ac748e89f65b342e50a21c4ac3dea3f44da347a8ab14138a6e3a955ab245192d5284a914536433f8e90f468a189eae51a13eaf58d9b0f16a25d7223c9766ccd9705236565560aa2f4d3654944fd0e0974a9973d87bd5924cc8da671d2429ec547a96a4f68631d3d1ea6bc86b68faac3356a08f66ad6364558ecb7f845bd48eabc50e7a2871d5790c4767e50c8e91daecfe4b1f18e27b63066a36875d8788b11663ae48eb3666cb829d4908bd648c92b9171ea7fc56822d5250a590d34fd8e8fd20b2d1fb1f20a2727e90d2a52af441482ceeca566824147e8b592dee3aaf9f82f62a45516ff1726685359a29ab93365b054bb2e663d43d47ad3546cd27a22b4999865c74a793d8ebd642ff1fa4f49ebf5ea07117b719ebd4ad8f5b7af31d5ab26366b)
(br 143
(packet 8 8 12 0x1251ec9cbec2bd3e0fd4b4b8996274b3dc1425c9fc3cc7bd89cc3d463240be57ded93252c2ad8fd0cda0c9463cb6cf39a5896a2b6322b337d8d70aeaf24a4b65e2be962d496d2cc6c91fe1af4b3dc16069b05788ed74e7059f89ec74a4c161e20aaf20b0fa593d25a5789723aaf7fbd67243c21d2287a8c438ff52b1c3a826a1d223256a414a5969430aa998eabe4a131829d4828957ca449e8879cb25faab12f8298e1458ec16062929b137030877cb1c455f25860a97b18f94144e53d7c9450b0a7cce3d82a5482864cf5397e90550e3ab528258cd63fd0529b355ecb)
(packet 7 9 10 0x7e8f5a694a9f156d70a6c8446c9edbef38157846e7aab7a89e90c2d67b1b65c7451835d472d5293d2266ba8d0a2ad1b1415a889d0702fd5784f55e951fa8ead596f928653d470d7afa8e6ba588e9ad360f99f94da5abd5626c145728b09b8ea5c474951421d51e43a394709f4767b6335abd9705)))))))
(br 100
(br 101
(packet 8 8 14 0x854bae427d2e5590557bf426d0e21d2e12eab27a58dfa8757ad4828ab2368f5a90f21f0524282ad443e0a7557c2c0fa9f4b95603dcf60a855784b8ce24a5757a1d6a4f4057a3e7b0f7a8f508f2babdfa791334b8971faaf8fa1c2e3439e8972bd5a172ad9995d1724bcfb3d5ac14ea13ea9156b509f082ccd3e34d574f26617a69cd5fa4ce0a5ad9d724cc2d69eab266871294b6f307087818bd17a5aa1e67677aa5c21e7627afd7a94710e975aabcd7010879ed3e4d90f2671d92843e731d09da452a4e63b650d34889720e871724385ca5e769f998476729587cd57a2e49f14f5ca0e8710f1f10e13b4b9e446d2e3ca7c29a1d720f72121c9ec7d5e49cb3c7443c7d5735057a467b257e8408eaff23e6304f81877127112778ec855e15c15d371d4baac1ad1a4ce0e4d44c64b038fa1d6a9d)
(br 105
(br 126
(packet 8 6 11 0x7b4dab4107b3a5e6ab90f59ea9c218b3a77355ca3a1569e9e4a5a1deb0107b0f28d033a7c89a0a7b42abcab44896ae4489d497cd41dd5644d5f254e89f1454d91eab53c7c44d0a10d2225c1053e9ed2eff5689706ba5a1c9da7a8fbfc20e25e273944bd5563d54e0b69f28e51e76872ac2274756cd655c1c29d379ec6c4b60a2771b9ea3c8fa764ee8e57c9dd1c5f8990751cd651c8dcf489a3721ad9ed5ec5)
(packet 8 6 11 0x4b440d3b1d075829031ee53bd41adee53c15722757a2072d14f1d0a73153e09752b14f70556cbc578f58093a23a52c1455bd54e1ea8ec044cd4e295013165a2ac55c0457b14bb054793314a81a9c81a66156ff44e8ac51337f91f8ec055b2524a7f892bfe6640d4e29292c0c94a4a4a456956d72421ae52979ebfd8a4754b02fbd6d214b264daab6bcf462c86031b095a5ca73192d2bc57a9c2bd4e872588710e3152256e66bd1eaa712d62a42af35890905152f5ada5c4792180856cbe6b28e4b6b72162abcf62b492a745e93515f2149c93cb60a24f294b5eb012625b493931a5d35ea3d65a4b42bcea7b90b155707))
(packet 8 7 12 0x9991d09d56882abcf72515a80c6e069b11e2745a85aa1e5d62a3d5e43c50c8fc752587a741ee3e43d4e43d8a29c87c7e8697568f54b47aa43290a77a82774147b14a787cf425c29d719ec3dea0f59ea5c4fcd6af47c0636ab0af7e8fd4587ec0d0b16a4740793da157226a9ca1d6b1f7ea242960a2072f1453dc148f852e3e7b81c955a163a294589c7dfaa74d853c1447e4aad202fd2261132271d8fa9d5a2248ec05fb4312d2be022bd2d85c1d56c7)))
(br 94
(br 101
(packet 7 7 9 0x43a45a6ab27c13f3d2d64e1329f0c14fcbe6697099c1dea51c96c1d9a23cb097c2e65a9f9387729e8da7e16a31076996a20e9f0ce156f543c0c4f8ef0f859d41fa51048cf64e434f83f63e87818ab2028f08d80a1c488ee8fa7da63343bc3c43c0c3343d4ce8797d3e43a8e169d)
(packet 8 8 13 0x5cc547e84dccd0f351074882da7c8da6e66ff1fa8b8ff20e7ea5c26aff12982bd60e7ea45561ea0ea871ee0e913f55e179b2cb454e6af5135456824688dc9d5717519ac41cad9591314cf629444cf647ca6c14f9051339c9053d65ec14d91313989a6d4641d1509f60c5cea15341d0e41c43cbd4b2b09cbe5829b2be4bcde49c93cbc25e9c9bd22f9ada8cd6f729a27a978d855ce60e2cafd1321fa7547c7423cb69f2893519b4d27a1719ed6e4f1b26b078092d29b151ee8f8a324e87cda348f9351e52a9f8b91d10748cb4ac93efd20e8ea9447626465fa12b2d83d9428d729691d8d9fb157ca744e5fa3f49f8d8a9abc898ad96aae0e26220eaf1fb13a5aac35c6d4615b491354b6b228ead94c1c2bd2298bf60a1018dd242ad1b80ca5fe25c83abc7e9d49ca36266437ea7df2c5))
(br 85
(br 130
(packet 8 7 13 0x12560b4c4c890b4ca3468af5ab2c31d43608a918f299283d4dad383927474568b96095f0f15eb56590343c98898b2e9a2634b83b1e167504a91b2d3f4478750ef258fb05a61159394d69aa41dd2aa32b64b53e97101698974d85b1e480a5d72c10978f90f24e87d0c11b3d5cc0582b513242c5848ed0e2a6b13e3f50f1f4a9150962188741d0c8ec041dc7a7d5aabd96891435a91f23ead41c8fa8e11f1f56b05a61830324b1f0c150c1d8ea711a3d87acf6d213ef5518ad1ec80a5aa314f039284c69690bd4a5a8e2b6cb2d8389ed64969f247d129f2b5fa14aff25b3111a1d54a1f2a556c942d32b7fbf489a6221f317e887cc64aa32ca49d5e9d895a970b96c1d8e25a9725aa314a43cb5478a4a3f4b23f2d51c95aec5)
(packet 8 7 13 0x5a91d3d49d8b57acf52f1b22a1dc8ea0ef5809014548fbf41ee3f13608a5c041ed0e9f1fa35e36242f583d6c3d6969091b6b9aca29fb1f62b4c85862bf64214ea12bc42e7f13050ab62a47dfb4ba18fd4e5210c550a9ca5c2e0ec71ea13e3e21e1645483836a34d656c048e8ee43a75a610748a6435a16890ee439d458d1d23efd44a5420d121de3ab50b53f485a2a999a885bd65249e3a9d5794b0878f885a1c8f91d57a556a8963b2c29e5213f13a9fc3e8625465ad6731d2262d55e1471363c944b85a9133aa258efd8fa163f42853ac135c2250e51b1c9e847ec6af28a9707ed054b57ad512cb8a90720f1320e1ee26fd22647a0f2b2264e889b068a276877e93951a7c8f856c3c7fa727b4382931587b04ad0af7ec1e264551f1393f61e4555b8551b1c25e2a11f51a1f3d9c88fcfca31471792b5d8af9))
(packet 8 8 11 0x62a5efb24e18b25a591522ac57da8c19a8fa4846c7b7e95b51b155e19b2d08bb3692a760b4c3361e43d5e22b332c296a8c28e3efd087bf4ce96843a8e16cd0b0c7c8fbf52a10f9c9fb1f66abd12cb10f3d88ac7c62c969618b2f7d90b10b97a6c2beba2bd12092a1d5a772bd8aa3639251ee8a92d2371542ae424a9f62a5a5151513b3b4b50a09f46c9496c5542c10f662895b34c58391d8dabda62361253393b0360a6c227151159fc2e86227250a12173f56882ab5832f4db1c31e4a35e2a11b6bae41b5362a53ec14e8d71ae9f125478c16b9ac9295a115609f5ae7b62b4dfea5)))))))
(br 126
(br 103
(br 81
(br 97
(packet 8 6 13 0xad18ea920e31d075693f8ec64a593112a2b5634520e5f162b0a0e8b4782f936ad639e43488b136bd2653abf15a5e8671229d53833a3c13580d8e2e23f6353c9419d1f5b3586f1229d22e8f14ec74d86723227c2c85f2ac041e56247602675ea3c14d0e0e29f2f82c9c440d7a8f33a75962c42ca74c745a342066f4a91e23c4d5ea1cd5a5f18a3711f278b8cb1622f8b137c0e0e1165f08ac74bf0108d2f87d37ab58eab)
(br 122
(packet 8 8 12 0x16e8110e59eb611a9d0bd4ece62628aa9c9c45d1f251e6b7418bd17a8d2029c85ece49cadd1a810e62c5e68f35d2c4de22202b181a2c2356e4753a12e5bcfde69b09d588b1445074f8b18088ead447ac51220f55474b7a2e4d6034b20253e3b03ac881102107aca353a11e8711e5f3caf672cb11d9c839adea60f31705fb7adc46a445885f8392f01a589f06f2983f35a648b2b69688d2c446915589e44d52240696991397e4eab)
(packet 8 7 13 0xb75ec6c888b716f3d4c89bc14bd0f24e8975eac666f31055e89727596831396593252c9cb2d7a272cb12d5598b05119a584f93546a7596bd2f846b2caca070545c9c20a809f4c55b95b16eab0734a98a12a62d3d6f1b348ab8f880c6c9fa0e106735baae0611a5bc6d7a2b4202655485597d5a8d01397d0625d1ebd6584e96f1f25a4eaf4cb16f3f05ea356e2c4b74bc6c88b1d371d16e182a9adc912324b67221e4a17a8d1627d17a445395a8f31065f46a1d3a08d5697c5b58a96a0c4e52d2f9f58e5ba588313147d824e65a9fd4c4951a8e93f10f4b41a74828792363a2152d1f506c74d91d4e459e731f1674f82753f4b32c449c939a594b8fa455713)))
(br 99
(packet 8 8 14 0x1f4ff09fc4c8989d7f96ecb3b0b396c047679fa1e26fb046ac432d944c89558879a38274b265b2c45721a43eac5fe16529e9cc765a064a750e65132690994ac744a8c94550ab188ae5f68b077838773192d418b62c45892134d941ea370311db1a871f7faac14556c7496a3f39bd8b2a628fdec1de3e3187d41d2d6e08ad3e231b0419852a0d3654283359496911a3c749e40488c744cce62ab77d88fcfc4f12d8e9e447dfe8d0f28f879a98419a47909f638ea5488858e231d9bc6d569b08d11f46a9c5694e8397811e952151541ac5162c6694747516353a3452d4e8311a8f4d888d0c21cca2c41d68a9fab60a8f7d81d4f24691f2032d4a9cc1473ba56228b29a2737bb693959d3181c1d56c3)
(br 84
(br 69
(br 136
(packet 6 7 7 0x4aa643393a12a2bc9d56c313e1e7651014a8f35a95cd2b922a243154a93f2b633c9c93aad8627ebf12e12e7d9fa55371d)
(packet 8 8 12 0x9087d933b29a632c923614bb2bcdfeb120299a7e59d624fc62a671b90c748d9920c54f889107b8b0e8b31829312033f09dd9e032714fac94f2dc53d6f5b9092f12a5a98b2180c6e3b2d09f5c90506e47825cea9d4dc742c4ce46b0c4a91a13e690728d82ae6661feb126eac937ada022749517248ad6431d8d85716a9109f5c9077fc145f864dc458caf657fac45889f16a69388465fec317e913a895404fb1d93b2c828597166927a8d5c9190578cb24b09059e8a5a429cd9eca8d08535a6223365232c9349454c429719b2ce4fab17f8ff0ae234ce19dfe55ac433c158625e8cd1427f5580c6c23e4e51e0e0e75f51c47cfd6eab0ea46956c30953494551c0cb5580adc269011c92a6746ae44e63298bfe3b03))
(packet 8 8 12 0x21c46bdc978f74bc8190e2e5034699cd74b0858884293a6711139bdd0efb1fe938b94f88d023573633fd6e2e4a9ac64e5b81828b4f24e11b21a790e371d13e4749f3486524ebf1129524f0546ae52ecb1019684f8a679888326032d8392518b211933d1922deb78ecb44fc46361012451f270914788f46adc358c94754783809fc757e914688d6e7381860d2c27f038e87d1a592ff08d4f81bc9223d2a6916e8d8eae4478730b723e3a439681ae431d8da452eab11d3242781f57f1d2bc466e13e7913e2e414456222e60a790e68dafdee2c443c141e656c151d3481de36f358a5408669588774e87995d5a11d99a742fe3b1b659d52e9b))
(br 90
(br 85
(packet 8 7 12 0xf523a6f0ae3f25a475eb070c59e8838b78edbc17d23279691d88c6c1cd151b9653fc88858d96728ac767e3d48dc44444c5539c4588b9888222c958bd47a8f93a2c4e9056086098c90a2644ea658906be1cd8a4448f3fc29c4c2348a9a55a244359a56e3fc8296d1f1d9f83791653162a5858a2cb68f32e4e1969123a475733b3fe36971920fb64c85053482466305a98233657fa0d1a4fc3b9f49899280bd5622028d12d98a32691014685bd1cd35914798c14989394ec65d1ec3211967f9270419e51e8b3eac63b03)
(packet 8 7 12 0xf51134b89744c1a52f27b08977f96c3054e29e0610f5518221d3b671629b92c489ad2f3b04bade0627425d3af789bec49e3a17301093cf6371912134c767614e8e849cd2a74fae6220b993c0425e7e202a7202a1d853793c45ea4b51b096cccf74f94f4ec9dc448884ee426999c752eb97d91b07d41bfc43a745ba7a3fd622444091ab9808f511ab9ac8b120e9fae49fbfe960ec27f018ea444f51ab98da9c23dea2050514f97b24b2c757207d5b8b1478ec58a96837fa5e068b07593841a543a9629d02328343c9d1e5b818f52329cbfc206649f562234b15fa7516235330d283192444d22f51af5065409111928b3490510ec9a99010869146ae48d8ae8246f35d90c6c17e9198848a364333a7848a347593c752ecb))
(br 96
(br 136
(packet 7 6 9 0x909372ad32f50994e95ab909729c93aadea2b57269103458a3bdc41a5d134dcbc1e7277a85ebdd361cc2b9e439a7415d2e0f2734da55729f13e2b427d2a20b6756ae4f2045d1e323dd374541856c0c4ea2d56c3)
(packet 8 7 12 0x30c7a986ab0939cd563d66e1eab712739916abaaa0c62832ae65a12e8fae63247c4dc6cc53d6629f1564a855c0d8640c4b53d81aadeb011ea32d722755625c4592eb912e11f32cc53aab4c9012671f2763fd5646c22a447985548a5d727711222e4e2448926627e3648ae52ecb46cd409fd54ad34d658640dfe1bc7da2a43ab49689f448fbb2a357227d032ac40d4e29c9f448c323e65a7d729525a1972710703558cb12222d3f335ca366252c46a633311a09f13ead23666b94bb2c5580eb5599ab5862e424f3d47eaaa3aad1b038cc149287aa3d3230c65a5d25ac84fc1449e6a992364168f691e6112974d8c35388d9cc65a5d3f5998846a440974fd6522cb1ee12240cbc99a352e9b07dd15ee23ca781b0e32bd))
(packet 6 7 10 0x4f85b58864a14649154fc451617ab908f88827ce515a3ac536fb1394182e6724455a53262a19454bcb69f2265854588962837d85b0adce4872dcbd364653904299d322151946ae516c3))))))
(br 97
(br 78
(br 124
(br 85
(packet 6 7 9 0xa28af9cb2418b65889271463db155f3d18e5e8c73d857cf43e94226aa156d6c27e2e6b51c54578c7a190f29c07d30ce6b2a5b1cf604e696adada1d471f)
(br 94
(packet 7 8 10 0x968751be8a910a3488d347c741bd4613347c1c47a0e8769ce404f9cd15ee0f79ca45a67b10650c56cbea343827def4313969a3c3793e23ccea335814d223390602f93d4339ada1cf74b0832fd5e23c8391e6b69cac2868a08f99a1da621487245695188710e3dccdee9b)
(br 80
(packet 7 6 11 0x16c578b147867519ac998514cf4ba39310613386751d15ee8b20e44ca328af7579ec0f6af2968fa985b14e7b3087b2968f14e1ec4d8eccf4fb89d4c0841d7142d965a06b83d6c3dc4e7252c910aa8aac3959a892bdcc50754ad84929223aa9f7198825771b2d1c959190ce3dac6cb1518a2b6a399d2c4588b26cce26d461cc288725b22c4195e4f3dbde8a8725a21c49cd6959c8f70674e5037d1d68b17)
(packet 8 7 15 0xd307335d0c2c50e4f62a6722a15a511e42b6f62b69631c7bd2e8771439ec56992297590a5d650ec93dc7c5393d8a88329e2e14e19c52e1e19d926d143b2a0def450c9ad8fac527b15438a2c5c8787d56bde5a2e34b00a731eb661aca1cf6c98f96c9891753c3ca667a14f953148c9719ec5e8a4c44f69657d8ec98f8438c9289f40f70d62dde4928764ae65a85132489813a93d474915f83aa3c21d1e730873e88fa2a15921d41d43ca1ce61d4a296f89a1e72c93d8a3d1483d8c47a8f3f107879ee56af))))
(br 136
(br 76
(packet 8 6 12 0x830e67d1061ee83b68a3146f73ea9e5f0b7cf68e234831720bd5ec9899ec2875b938731b6724e49cd652f639710d72725e45e7359a58accfcac9573902d9577dacd2e3e19c209ec1ecce29edf3d0a229d3f1f42d5428f6f988ab5be7a2ab471573d9092b9f88fcc42ae1e19ea73da58559e4b699c5b68e2363e8708d338f6a7106235725bd4e14e8dadbde72f511e10a9f055ce53e65518418ad4e4ca87192a73d8830a335855c9c7dbdce69f23c2b6d21cd521ac5f94c358a32fd6ede8728b1452eda3def21e56d0a59ef43b4bd6729e96f17d90d2d2f22f3d0ba22f1f1c9e42df21a1a5f6910f53ce6ab15)
(br 67
(packet 8 7 14 0x9cc654f0f753f16570e627b4f3dabc2a5064c4b7d3d0a14f6f9e88788d19d663e172bd2b27b25e968c71035c957599c996035503db249cdb5420c2a114bb6a7e5f8c86720e6221f170daa79e86d0ae792342aa0cb683dab50ac90338f6c90459ed9343139adc64ab69131a394328683a5835c5eb628f397d995ee464579e48d0579ed0ac90ad16f63b24da4e451579963f451963990f1b483a59474c426def45b48570f67905d2ba15720ce1ee6741a35520dabd0671651a3dd065f2d24f6a615653c051faa85d2b8a11ee67ad9e672f507da689ba287b21e671755229a6d0dabd5c859696aaab76f0f7bcd4c2ae8645eaa9ed16731505f50859285522ac55d344d1ee198afa7db4b489c8513ed941eefb28a148f19d1592c5)
(packet 8 6 13 0x2bc4188f32a347b8339ed025706732d5e20c5184199d7e479951a06739abc4d8a941992c73dd1c578af3391593862d2c31546fb7ba7c5788f9e58e29d457b927296f71ee2fb253e47c639ef450a2bdd0685468fc32d3e11a419ad1e0b28d173151724e5ea0f2af5889ca862b473385086b3ca043ca345c8673c9ed4e26c468f7011ea28b433699c515f69f7baf423f0f4f87332d5e18a9f1965795e4e20ca3095454ae1531510c87895b395e8e28a12a79acab63e7b638c930463d0c2621fd2d8e7b53aac4f61e4f6962bc29e029ec3c2aca5c7e7265ac854c15781b7d9e73019389f2974328c7b87bd2e868323d8a0519e4539068da5cf5ea16193d3443c43edf4f3ccf5398a8c911e5192758d1c4e687150b7d2eab1f2b68789f3396156d4630e9f30ead9acfba1bdc27d465b4c4dc423edecb87cf68b17)))
(br 100
(br 128
(packet 6 6 9 0x5c463c740f73552eb254c7c4764acb1352c83daac4f5353ad6ede5bc8c98a7d4755223b554d4a793abc5791d53863c84908a78e87b57ccc3dcb6aa2cecb52e4b03)
(br 140
(packet 7 6 10 0x5f3fc4cae42a83ed4d32afce47b88f8ed734d1279e8aca973d0aa2bd2339a99d41ae3e51c5ccce9e1eca38cb99d3c57a3eff3a863cbc15e87a9ccccb552b25b672565679e94b2cb4741e672522e0cec71022a4eaafa38af18e22e7557a3e3e7b8f710aaf28e3dcca6716506b57c7d0e1d5628f288f715e2bd4e2bdee6b08fb1cafddca215cf73aac410318d1cea3dd1fa690331c9c95559b2a1cf745)
(br 156
(packet 8 8 13 0x21c21e5ad324e2ac50a1e0eaf0aa50d0e0ce21cf6a1a282be276d1728507b50d14ac959a2c946211ea1156af0872bcbe226873da158b47042a1e26658add1c7dc9c5594f0f11e51cbe28b0f2b865d1e4f1757cf46594511db3c0e4a0d6af093d655ecb83ccca198a087adc4d0a0d63da9c9a90708333c4eca875087b073ac839d64d70724e89bed5ef708731cbe1032da9c1f4b68714ba292f8eb1cf61eca2a1c29cf6f70ab4391e2974514db3c74f6c71186387b538c707b14cb6f743c4eb618eab13e4389f18e87a28652c66b5794c2068757b2c22e6b57a3c34c7dabe264f45c68b5f15665d661e3fc21d9759819ecaf1f)
(packet 7 7 10 0x44d0ea107b4c83b43ae444cf653eda2674f2676da6a7a7d27e99899c0ec29e9d441d5e81899c1c40cff999734d42d545beb65bc566b7617b889abc89d867b350f620e87091439eeca10b075be5a1cc55c1c56d0a10a7d475527b5783dabc3da9e06c5))))
(br 142
(packet 8 6 13 0x10f2fc5bdea3d91ed30cb2ae72162ab1612c55739a9abc28d5e267614696351501588a1152284b265a688b10f65a7c35aa6af3a8bf1ec9ca4a4649cc96ce2730f27325aca8d7a08346bd4bd2bc5f87b57ac532670bd2aeaa22a4c99c53686af4e4ac8a1aac5c875acaf6ab01368a6ac3434e4ac865af667190bd316b222cacac2afaac04a32728a2be4222c658753d956af0af92a66724b52106f55ce41a6bd0f655abe735b628af25f0328e266f32d181ad9539ac9e0307139359395581025926d46bd242ab218d3102a111f4c9d4265a62043aa3e9935cac5ea6c4caacda12f95c0caf0f2ada8cf6a70759c87920c41aad5e28c8f8181d507271532d155a3c0e0220c0753da66ab2115590c0c25e51d9455d0e72a18a811a593c8b1d6cea8f08f588409e5562c5324c42d8fb2bab7393a9ee3ec7)
(packet 8 7 13 0x4f5332de63c7caa9565566a0fa81a669b212068fa2a11a284b92ed7c418a147d8eab58863c7c2858f159a855abd7b3908fb1ebe4f48391f63d15562e3550c133a9d1f5e85fa9d1f16318f4b8f8a98aa669b1907bce50a2fd150d6855788aae496a962ad8b598f893d546583a9f55e50927a1c548f8cb47e73450832e899b2cf5046d167399278af69d6562093d1d1fa2c64958d35cce451c64e8b338c8a70ea699ac4691e9b11acb18a2463eab1014cd97279cd657a29628ede56667550af15646bd4e60bd3d51b6fbc8651e4478ba8d5c87324f6103d6962bd56734c85c9cd1a4cc6997cf36facc0499819d4733297152191f2ab332668f9ee2351e3ecab579c4698aca3d5e572fce66b17)))))
(br 98
(br 85
(packet 8 7 14 0xb393c8388f02a8c2b1569dcf74717a4c8f628b3910f9cbd456477a3c0e0e10c9ea96f527280c0c829924e49f1f479e44a93221c4f932738787b07b3ba660610c83817cef3f09ea42779f95cf74745aa4a3835a3ea94f87311da39dc54a1c5883c9dca343021c862b22f90edf3949eb617e8f074a83a8772bd1ca38a943906a13d8751f2a12b256c27275adbe4863e42b8433a8712c67925ce63e9528e0eaa29699ebe40e23d7cce4aa05fa3a2c4768245cbf63273033cac51eaf043458809e51e1f47c82be7af917b393ca3e2e15e0b13c9ad1f6f03791e589e4998ed1c5be7228a6f93d6e0e4742f0f92994745ab41848fbe52a4ca7cee07d88a7c348ad80a57a7128672f92a80e60b1f15b2180fc392ace63ebd3cab50ea3)
(packet 8 8 13 0xa90a928a7e9a2ca877c9a4143549ef11a6895d943ed5e214a9a6c450ec914b9c850c1df22062555f5920622c9557b363a7513e3dc348790f4e295578911eea125b4b222fb51af48f9624f8f70b70f5b816d0ab127da62845b09cd6cd70722a9c88aa8488a54d6b71f2489ed5e2b49f0879ca840c950ac50e4bd3e083ce488be50a6b53b4c1391f2a1429ac50a2e0e09cd6d426b1228b049564d6564f7334b6fb5b8bd3dabe8a810a14143590395cfce61327aa85163e4489e448a840b193d6e0a8b518c91927524e4e59a2233d24e2c6735964d6c4387c9e4a2b267a3e60b2b5790729c48891518872ce514b0d8e8e2b3391932d83d6d5e20a911033d46a75122c91920911ad64eb45539ac488cd3255a444cd19a48d655e7b0ee8b69a3c8187913f3dc0d522b49f699213d483907999ec81921ad93f3dcad5eff))
(br 88
(br 99
(br 143
(packet 7 7 9 0x46896a73eca5946ab1f62ad390a355d162a12fb194e56871113c879139b197c964c55922a51c3c8972bb197df68f2725182a875aca64a2a068f3c90f4c434e62994285b2a4d34a91d297450b628a8ecfcbf19172309ee29c8f3ccc42b50a2551d9f85f0f2ab6982d86493d0e777bce51a7b)
(packet 8 8 12 0x2a43ab3423e4a23d4f0314355c44418579ed561ec864e5270ad51b4c55847ce54223e4eafad883157430af41a3c23d2a4ad0aa153c5455925215167c84b0aafb146ab119334aa21ccd8a833b4c19cae2be5528b250a8bb284187d429ec4188ea8d4264a2cab5783a9ec1e5f62637b486571d818508a164a141ed06950859889fd56561467711e235465f7d8508671ed06851165088b41a569a9910e4862a468459ed2aab88d1c415063e5392732f2dd0a106b728df61924660b4527224a51a18afa1c8cc168b65458326b68b202a0a72fb5787da1427efb41a5408da6bed2a8aa6498c1622f7))
(br 87
(packet 8 7 13 0x1ac790f741a54428b7418429dc4aa0e2e0d40ea6709a853590d0ea105910a79518834a81ad0b3908b1a87d10a6721a1c0ea51d6cd665c5d4345069429635381dc9655232515f285055516321025521672cd508a2a159214ccb057338751c50a3ed7a4b0b23a83892c2597d7a1ea5f429ac669ec7d865bd50a272a166d844ad7a1d4233337c8f995c150a1eca166d14f28f12a25450ce5322541554299538c9478c90ee7523c3b883b4e72993d847d8c818b7b1cf44f6067b958478b1a3e3ea10ee4e506956593d27a9927a4cc9c41cd641eb73345bfc6496911f033c84385f3da2d5204b2728f8692731fac9d4aa0831d6b3470ea25c7cf28f5e83aa1c45d0c49eb617e8f0707520236d0c49eb60d739a3c1cee990da152a39d4ee21d4741b2ca38219f45708f9dca39c63a4b2aa3d2aab)
(br 81
(packet 8 7 15 0x85509dc2848a9e53610a19a5e95a9b9990c6d2da1c3b85b32cce0de2c88535a349ca84509dd7a0aaa12970f0b241d42ad43d141f51d27ef98289c954010cb3639ca04aabd1021550ead1f2855082f4cf6317a45065a1c37a0ebdb195451e4a47c6b10f3f28e2a99d7a22ead2664cd7a21d966711da3cfe8b194693914538be451d1707027878d60d68d2f4b22068756881a347aa6c1445d5e83d4bebd46b2cce2f43e64f0525ccc53606828fb5ec74f28f07d0fa988711ef4356a160a4151f06143af40fa7756a15a622e4762a47d3d087c4d1481c851182ab4263051149c9c4b221ecb3ed1ebd0bd2f89617d11025ccd3d08b3ed1632556430556a14f2b911a8390712c8787847a3515081a3c41c7a7d3cbd60241c3c8aa0ab47459dc219034593f0da9f9a427f1f0cbe4aa47c8aa22433ca1d5aab)
(packet 8 8 11 0x20647e2e40cfb439e451672a109e99d4e20c6b45bfc41c5668b47105219f4f22347cd1ca389b1973d16365d1e8a2328390e06793381e6670510a7aa85168f0cb5b864d2d4e2561aca59ed32a726cce12765cf55b16e7accd160773dc0c41c40d0e27e772b9ee8e8b55aa446a0e1035c90755a354e1ec284f6ab4385cc143bab45382c90cf620ab933c0c558f71f4d819cd6a112b3592ab922e05a6735825cac4c9ad72a742883bfc41ceeab04699c214ce3da65721dd571122a12a870f6ab25745a3c0d16d3))))
(br 83
(br 85
(packet 7 7 10 0x444a5d663f0f13d82c0c11e798190339af40f27b4c83c9ed1a222273438fcfc1d4f623b1f809e52ac711a7a9671e482b063e4860e08090521c0d2a9127e9e8a5c541ae073d27a4fb78f540c3089f1fac8317477ac3c1ae0637809e51ed3)
(br 149
(packet 7 7 11 0x872230530458df29e9051f23e6c6cd39d14455013c8809ee3208fddcf73f20a455724c5fe67548b93fd83031478191d8094d0eb3d414761f27541483afd17a291f22682c3c40e1e8d11119e2a223154f61e7ca1572d31058e9051054783dbe46a4649f88f7cc1497151f33da29052ee81ac6415033dcf5feaf10620d32a1866d354347882a14214ce4b50826279979ec2234b3dd0e3e23f3533469a5602c7)
(br 77
(packet 7 7 10 0x52c8323e0eb5997b4c23f17698bd46a8c8287907b99c150a44434c15824451f23435a5e2630f3e4ce856983cc444386982c7c5faf41d9051e87b5f843e0b333ca1546b90359d53f3385699d82ff2022035588830d2e62304495a6a313f468c91d43f3c9ee3ec7)
(br 165
(packet 8 7 12 0x21d331392ddee20763206a97f8a35c885234649d44290643d1a43e630508d12cee11197a34ce99639b423ea94a903488c7262818b913e958885bcc42652b7912b718fc14f250cff31d4231d06c11025e9fe20482b4e662068f1329cbfc3fe067baa44c90222e1e6028f46a8c468ea648753268a5cb4cda10347eab0522210399d560a4ca542e29f20e8a4cdfebd609ac2e546124989d58e3fc9e9fea921e5fa8c8fb1e7e099a190f9883ca6299111a1a363ec77b84393231d062f543110a2a548f56847c7b3187c15827b)
(packet 7 7 11 0x4442f542c120a17b6117a8bccec6a319210244ceaa13268a24441e6648490c564ea1325feaf23e82933ac9119e8b29928723f0523e1436533a0e5649eab3652b31f479d68a0f933a1572d30839d6726491f0bdc2ce4c94088d20a46a44c95cbdc2ce82c7ede0c91d6deb3abe660cea1204325398fb1dee7b)))))
(br 123
(br 53
(packet 7 8 9 0x64afc1badc5b82356f4b60a7c47d2a254c919339a1842b2495adabc27c46a86c61228dada8c3d44aa7c4cb356e285011427751939132142f542b2458e2a44d599cbed5e3347c888a7d82b717a2f5223ed3ea3142142c9ad9391ec4aab2b713ea37dabe8a8125e20a36a3417e72853388091a9b1118285b9cd1146a7d8211a6d13f05548446022653e9521442837a5a917caf546b9)
(packet 8 8 11 0x5b9f69f28c5e95a465422b4a19437da7d824e49cbed463e44195a233154fb0426d1a7da8d034525a648f909b87cc428df64dc7e0a23e9b06f8f9f6a35eae47c88cd160a3242159287119a2c16ca15a3b9f6a30c97d846a8cf687098c3e0a9b8f850a142dd06951154052a5189554d34515199fa630588b1c57a72458ad3044f942b7a588cb04325424aabdf623e30506b718216f3957bec4f84dc7ccd17b195689b50820d6efb57d1502152871593d9525ba6c20d6e16c837d92f2dd36a10a19dd16106a187b4e532c97dabd8e75))
(packet 8 7 12 0x1e426d5ad30adb18bd60864ab5a60d35ea7c669a6ad09cbeeb264abec28f0f58788781887bd5161cc77608872df07116f50f71f1ea8ea3da617ebd15241c8f40907047dbcaf270a9b0d1e3a9557aac3ed1f4a81566d2488f47cf2954c897a6c8f8ab4955e955491f4d492a6a8764b1c5b8b734d461829f1395ea8c107594892aaf16e1020dc6f38af4096370e27a9258c99d7a8d51d4d1e127aaa34256224751aa91478197a1ed2ad30b70eed34a8955ea8d7212b2d3043b8649ce5a455830320e1de8e1ea47c26682f5b1c5e962564ea302068f3ad1c6e2b3070799c8759e8a3a59dc87b7b4c0ea774c8a317e1a6b2232bf3aa457a0f33922a4553951d8c9ac9c564d21eb398fc445be0e2876f93854d868f1d4aabd566b))))))
(br 91
(br 98
(br 85
(packet 8 7 12 0xde4b911458a5c451f5195b2768b14e51cfc34982324bd4b888d1d1f63829d1d1f51d2d0f1312e48606282f36095b1f31f63bfc3488e9031166564ce50225d120e64ba24898229ad2e2832139a65823043cc79b06228921e3983991d2fbccaa9951bd43062241482d64f2414b78795ed049e96f07a254299a58f474191d58c8edbc51e43593ac451250444d1d4087b0922aa049e98e2563e7544c467223b1f22a837c84f4868908b8f51ea267b3902fa056a0b59e9ac2997cada3e7944a5c8991d90a8592af)
(packet 8 7 11 0x46c58bd49bb3412a83a38accde0a1dc9764abc4cd2e40d5e3dc999137ba5c3dc92444b216682af40857c458e4cc7bb1c2149ca063ea455ec90a3b1e262366b2375b11528b39afbdd5f1145bec2236f9d94b87852e665b43ce6474899f747638890997ab0410a87a3b1c58933404d27a90181b3516f30af45882b3499848a725f8fabdf63344893221417a66227c97c0d68988abe362227cd2c5053207a9acd2898e889089348a14cbd622112af7cc6ce61e63cd0e21d17130fb8fb349ca0a509017d8fb41abd8ea3))
(br 88
(br 81
(packet 7 7 11 0x899f435abc4287d5ad3451626236b57a8f546c5c4288b3ed6a8722646d5e515138b88b43be48c94727e43c4e8b051f63d44693d3656c3d6966b0f5538cda3a668b0f94682da34aa3ca6e8a103929ea9b8dbcc438f722c80906af4288d11f469f42be8e8366b1c0993ec14f51ea976686f0f3013cd0ab9)
(br 101
(packet 8 7 12 0x5b81bfc225ea22d1b7fa5447479819470ef330ae47667374588b7f88090caec7440e7a4762a5722b338da6c4ec7d17e3623c8b27a8f9f43267b1b7faa416c9b23c20a9b2dae6c6267053fc478790cea3c1537638189f22a9b8d8ff047c6458d373182d1c232759e9f31b04f91f871b9051361f7639bad49f3345b34021a2e8e1e66d46a557210610698c151ea9668a10a71f7fb1c3fd1622c634f8f909b23e330566888a3cff27217d1e505fe3fc23e7b0521dbc81905668956381d50a4347d1c9c9056682da551f334191108f88aa47f87d2b8829ac9c9451e47c18cae7d4fa159206b4486b21a0c4e5f22060a46dea47dfe6703e4c68a9f4ae2a7037f8324f9319f4649e431881d643fe7255219d51e9b5a847be488ce42789cc55fe20c484ae419f63ab51927d955505392731f7f8b491922a82be4c635a2a1542af)
(br 77
(packet 8 7 11 0x25c7b96c4fd1b20d2ef517211f253c8b92662e68f3126617331a3a2e0b030ea99a3a4448087564c0c22359334ea19c9ed04faf32b88b46c44662f7044bd51646c754bbcc3e83ecc42d8f2f32c82b91121cdc973ac0d1e266f326622b3f7aa2c3d67b1b08d9d459e7e8b2b9332782b95399944b623c4e6673121c0dfeb509dbdef628e6b1fe7d4587520c20a4de765347ad490b35f61fe25572232cea393c648b39722fa3840b263e6316a508b50591dd6a754790c4ed6a2844f5533aad5fe0633e8eab56495e06af)
(packet 8 7 13 0x998d6206671fe9d8ff9996c8093d7f9ae7e19b0328ec719af708296e662d4b21ee256835947888ce4256cf4163abdf68302cb1d0e11e19d0b475c8a74fc7f91b66cf459c7d6392b5c86966d1c1f5fe10598bfd524e49e91b5a9a59b339d846c6c41ad4358a78dc049fac7477a89ca0af71055cccc3dd0e4549dbdc0c6859cd1d7311047aa50a2e51b1632995c4e5721152995e6e8dd6c9c9679dbde224f4f72333382abdf6090cf4d20fb0164bd43e841a9e7a52e66ff08f1f4877a87d08753cf44c697337faa44690647852ecf3309da3e325145ce1c7dd8e6347828a0a3c0ea8f53cf4c5ccdfecd07525737888430aeb3bee6611f2ba3abe068b))))
(br 83
(packet 8 7 12 0x334609924f60ab927aff1057fd9c5c9fe59c46c4446a5f059ecc499a220e6590917f96e0a8f23e4fd1620c3e59ab97b93f27e469593cae49882b8e6897fad42d6621e60a4adfec181a6c3584488939c6c1337fc0cce0898dad4e6c14d8399d40f28f44ad43fd6ac145bcc3587ca3b1f8783fd1d8a90c8e88ec7ce6898189ea3d1601ad074134c4447e7ef91050eaa0a1e064051b39af582ab122438bd10347d2a7920c7997a8d4d869040af536f33989fa149faf41ee0a0f6855e9e4819050b24cc450a0d63da157abf5c8a1334214d6b927a4fc88cf4762227ad6e620f579a14d623af5509cc4467a1a47b809154040b78b8ec445c88d4cbd4d64453329e264a7bce233d98a6e36a3)
(br 123
(packet 8 6 11 0x51e9651d5f113e488889234877cae44c61e438a5ce4a5d1c50a8f4188b1c273114583e5724558f5b4d831e228b2b65c98e9b30854e73111539cbd44fae4d62f417e22f50adc3e8aa6a6c98931b193d4c622891117a95eb193d809ae36a30af4f8a3ac745a0840d054628a1d545a0abc2cf39428216731313e44eca4e68b5f57a2d9258c4e58e31e8b4718e4544acf49ca7a8913d419d68aaf10a4553613f31459152bc4ed5e8b057a7e8aa335ae454d476389ca249cd957209ba3a2c9c844e2d73a3a8e8b138893119a4ed313ab1c12e9f98827e5b31a388913e8b9dae49e9720b9a3d742bc83b1cae3258c99ae4cd98d160afb)
(br 128
(br 53
(packet 8 8 11 0x27a66bec255397dae459e823244493d24d05ea5048aa55594863aab05e9a592668b1b363a476a6276f3085648bd1925ea34b1c75e7554557333095ac99a1173b5c895242155acd0622af2421551ea554633355484bdd9d5f1d55cfc428e62ba5dcb8cf6df111334f6ab3b5c9212429513f88a8c5e8308695ca56225645eb256a9b1414ba42af8e8a0d6422c979dbcd9a14fb7cec2df59aa8909598ed55e73f01847bacc44578f6c9aacf5eb1b)
(packet 8 7 13 0x3d4cd79a2c2a58ecb04594d4dc0e5e26f391471d0ada6e5ef5ac818e7357aac9b82be3ab53d5565318e17d5e998c717279334aecbb39f42d51d3c855abc2bc86f54387a8e64957a26eb58ebcd9a8f10e0d29b4a857a549692d88aca4462b4f5c8bd668c4d344466e99d64506cf152ba4cc578955ecdeb2b58ebec16a4ac748eb36c225e32d9abd0ab4bdeb119c82d4af5e8b515e1ed46f588ce4798af64c945366612aab9fc76b31f15625d2a2ba9b1a4b1916a09372acf687648504f33d2b22c741438add052b5588959157112229910f17f1b8893f27abf64aa42acc93d8b1c452aaf7a87d952106fb27e13f8f9e62aab5655e95152bf15663ab21f69b156a95f8f51533b90bce3a32c9c97a3ec418e6970c223f371554bccdf7598ebcd9a75))
(br 143
(packet 8 8 12 0x1134742bd7266cf496a4a21f474fe3b590b1c75f252cb1a3aa3156a2c3e0a13db1be4ae5344ce0b4514db08bcc168b2d26e0cd4d99e065161f6379cc43384d8ab7fc0d8e156f95188e89ec3c8ea5d56b523a7ca8c2265ca6d92c79685aaac44d56f920644cc95595c12ecd28d3647556f39f85e832cabadd363aff0358f67a2ae26c9136335965653d55be55f3925631d2ba582ad53b7cf5458789b079559527310e55936c71ea10eab3ecca19cf54762aa3b18c72b2f310e0431ea54876382bd15132271d4baac559322ae3a79a8e7e0f31506b8a8cc5ee7f1320a43d2a25443843a558e53b1b2c3c92a1ac951e86d23aa90f24a9f2065ac9d63a3db1821ca61e4ae753993d16a870f5474ea9521aac8a8a112a5a99e7243c8aa7f1d0d623b678a8f7391ea8d5f11)
(packet 8 7 10 0x65a9b1d28e32e9e1732ba6c1455855abdea818cb0f59fc4e3a226af2def52271d0ab57d6d7b3919a296ab7a8a9ce444c578cecba9c75ff411564757a2b6a3122ab0b5226a1519412b71355e055e474c7097439390868f9bb341068766a0a115059eabd96f926e272fb9e89f4f425cbd4f8fa4adf74f5c863dbc4869b2b0f246c8d8fd36254a3855d6e832157cde3a47412aaf4b91b236695ab2c9e8c113d3592aaf4d94112f2ba5aadeb11)))))))
(br 101
(br 88
(br 87
(br 127
(packet 7 6 10 0x15550c555674e4a0a0b19a9939a1dbc7c8ab9cd6c439f20f61dc6499d3e27c5ce2ec92b9f6de0f943ce49c9d44788f44b26b622e466cb3907b428a2c953ac92c616c64c6c3075db3d8ede9f35cf427ec64f44f557458c869956b91f22c687b2cf6731f)
(packet 8 8 12 0x2f27d4f45c8aa2e53d23f4544a544dc335729fb789f998a924e40ca98eaac25479339271e53eb9a3c849b89290a9f9e93b0f34523aa2aae3e21c9f998ab27a938c711e855a68b7710a4aa3e254a163812525aa4da95558871ed1f5da3c642ae2223ca3a06ab3c88dcf423d563dc45524e5271e41d47d23e4f063a3a3f0355a6d6a10e3e810263a397e8aa1031d04ae1ed029f4291f2ce5150f332221d67b7707d3aaa44963a1dc0d4ea871ee8b0305f318633d83d8b198d0f5b9d9174668a8523228b4d1074f99c9d3ac905923f599c9394563a4cc8eddc4ce3a5567a3d055ce63a1b4aace68b154a8928c927317aa9394f4fa5ccec45e4a20c479e46388b90f692ba862a5bc5566e11f698cd1c5e4798ccce0a45c7d19243a3e7b454291b0579b9ec9c8b52668343a8c448813e9054181d68a813ca7d9af9))
(br 105
(packet 8 7 12 0x1372ba7c232854fc7c2b86f1dd5610a4595d3e7d14710a5763877063c168e359bd2a5588510a7751ae414740c74ce2241f5f22731f7fa147fa2caecd05b2b827ccd460f35fa741474ce62bf33a543ca02a35c84f95c559ac2b96f4fc55fe870ff0f3473389ebfc9d2b86713351cae8b4f94713c27d0f13a5908b82c0e8f3108ecce6e16a3ccc443e6303a39f4ee2634705cd1c2768f31179b4a385ac45150cd8acdd47b188abfc3249e9db795c518793249e4e90520a4062a595cccd0e9b)
(br 99
(packet 6 9 12 0x14d3a06d06f21c168e95458219bca3a751e115829bd46b9031d1c41a1d460da08e90e62a321e8f630c29bc3790e8e8b8288f106285174779b344650610e9d5589ca875b4585f11a56a1e3eff)
(br 81
(packet 7 7 9 0x4c68e51d366713618e4f172821368f087d1d7ab93785697ab9559dc4ccf20fa4ea6715082cccf2bd5c91520d9a9f11f2f95b1eb33267274e93149c0b2b98a9b62208fc651ecd17a22c8a9e55ab9828b947c669562ad736310222d9a5cccdf287)
(packet 8 7 12 0x4f47a9424cd36790ff4788f1dd36139799925143a742142b961439e51ecd16379816b637995e4e26c9e8f34daa4ee0f313379c7d36791272b85726c5591e893cad44e5e664a750e0f64f9dc1ec93aacfa5704e95e2e9b02b9e53e1f24f53f1b8bb361e5b09c95512112a14f84da3c10c83d8e8a0c6570632bdbe369f3c84a82de5731c5d371b5a83cd5f9995f1be068f066a347995c51ca3cc60a6f1e70f47d8c4288bd0413ec98bcf5ff1b54818cfa8f23646cc69b21c21e57272c93e840de6bf1ed36a94e99c0be5779840e6e5728e829bd361929d4390305793d6dfe0fa9f09395d1e49cd2f30de10f0ef3328bccae9b09f9388326e8d93b9395e7aff5490515c40ccc1ff1551e4e3cc4c5730599a7c416661acce2367f9e7372764cde7272ba3d9a8b)))))
(br 128
(packet 8 7 12 0x1529d03363b339391d52c59e3b334bae41dd036990306d43d2d2e297110f53cd064e50cbf8eaacac93526b596086b6990349c3d5a61565c9ad2f4b888438894ba744f91d4e831888a350e9d5cb4d7e0d2f52e4235ea476320ee9f5ca754625c9f12e8eae42251e26d72566371766af42fe3a2ac23d560b6ab43846d5643a5cd6b517e096d2d2eab0bf32c6cd6a97a89b13513a55cf4f28f1362153a871ea2ac3da766a1ec7aaacd61ac2fcec35bd50e9712e23c4bbcd1a01acee6169a3c97559351a73d11669d948184d4ba350eb55c88509743ad44b88f2b91b2ae822ad0e5f9d42a50a08a43a5d6a6b2069a82150f339d93b49d3e11367112bf8ea755ec9)
(br 78
(packet 8 8 10 0x34c5c8242655caa63b331678e92123f3923f1d7faac9b869bfc34dff4b9c852e72f507b36ae44e5465157f1d8885199c8ea7c1ed36971724c54681a1e3e5553924e8ca7c26cbf8e8953d84e4c2912e53ef399af44f4f228b3d09aabeb3074388babc4fafcaa892d3e7a24b3d2feca24f63aca1e322e44b91d0fd5e7b048d866a15f270fb8c8a7bee06b9b2a1c52ece556329f9084f99c974446993e1a66b4b9397f8a39338b917444f34557cf48188c889b1d1448a7640e735957a1e3ec9)
(packet 8 7 11 0x9514323d9ab91fe5cabc63827e4e28eaf8e9a41a55e1475793f4393c460a23a2c73d579ac9c93750e3ab57caac18317182872d89ca849f282c111d4788ec6d36b53389b28411f394387aa3d3f336991b34c830b94fccc66c752ebd19a1826b43d7228c2452e0a19bd8e8eaf7c89740c8ebfc8ec1425e3a475ff3912e12eb969827e8aaf82c444b91d518a310eb563827d6421ec69557be55610a558ab4bae434d1e0aed321d364bad44e44bc155607c94e764f438a2ce50aaf64866d144e5421366743c0c4d9314fb4c20b31698ac89f69ce44393f319989b8ea5d7b1f))))
(br 105
(br 100
(br 98
(packet 8 8 14 0x8723c8994121e5e7b07b7fac45041f6427b7fab43d4ba11e4ace6f57b81ee534ad1e5b2267b438732365f25e8da1447dfe21c14e7645bddea8f5a9453fd5a10b1323625cf6ff58a7c516261a44f9cc8722248d144f6231b7aa9c45c9720e25d4b3da1e264f49dd044eeb7217f91114e17d2f132b64ba1c809132828edbc4782ba652e7d07383843c4c9e07583d6c3dc7d2f599c9e5eaab27a1ad3a2266b7f88907944a5d56087a384bd0487ad9ac9caae0e242730792981e4a6b155a5c4452e29c979e84462f3d429ae36504416c23c869214d6871f207944cf6720d61acf2894baad1e23e5168e41e3621c8fd9e765327e3d67aa393f0eb3d267078d9ac4b6269e8e64f448c86ba22651c7721cfb7b22644e0f6f9c883dbc8083bcdd67bd967166de134bd6cf6af)
(br 143
(br 156
(packet 8 7 11 0x4bae42be8a3ce764b07bbd51e29c89a7c8f9d96c979620c6f3067468673cd0ab15c846ae54e2ceff579ac2be9a4c85151ab90b57f81acaf675ccbc25ac5e60ce19d5e8916ab14fa6c5794e15e893b8f509d2c6df3b4b825dfeb17989f29d1eab08f4f842b1d721e55621459e8f1357847ae49715e7fcf42b71d4d8aaae5ff2f16115d5b3b93f56d2f134e84fbd44bab5ee10a9f09d9dc1da152eb9055954309d53a2767709a4ccee754ba6c55ab61dca12b73b42abd627b)
(packet 8 8 12 0x25cf67bcd42d5357bbd49f87b4bc7411f3b0bfced721edea44c3dcf6f5b8cfe9a0b155ae4a5c4c5393e5787b5c8891f556f59e85593e4d9e423a9b3c81ed124f51e7957855bd49ba593c3d53e2e5361369f0f24e8fa7b57a14589365588bac6762e2216c37b56c588358f6854e89d10ab11de04922e34b0ab7a88f0ce7b579d4559e64796f3dcecf297a2c4427ede0f6b9588b12de26c9758c163a0c79793d58d2dfe0af3aa75053dc0ce7b57ac68b19))
(br 123
(packet 6 6 9 0x4ec35a5c828973e8a7478a79da1c2e52e1625ca5cc743895dfd3e07d4ea5cf7130479d4f604f47ad54e0b6610e647af53ef5)
(br 128
(packet 7 7 11 0x26e872c43dd9c43887243373da367d0f61ec8543a3c25ca7121819169baa843a5c2c4f6af3e93d4b490a5b03358479174b863539e44296f222f310a8f468af214f68710ab19dae45787d496064ec4fad44ba0625d0345d56431d15e23459d0a7b5c956046d552f778d8a727c4d94eb911b3593eaf04495cfa4baac4ed4e5a8a723c9755d2cf22e44dad44baac5c8ab3e89989ba594cab479e50ef5)
(packet 8 8 12 0x21ca6ff25e2427b3b82329ebe50ab943a6c9087b4d83da6d7a1549aaf426d0e464d6855ca5c4b91706b42c6459eb7399e907077ad9ec1d4d63da5e42af0b99d93b11e8757883ce5ea0b55cc448d89d0ae3ca3d0eaf04bae51a25c5590eb547bd67aa722e1dcfa52c45c4944d0ab9888970974e84fd7297429ac0ceb59c815ca27b429f55e0d64954218ea1428a1085a2a7c1ed3e03f6f30aacfb1310a55888a354eb9222275132b8ab13a7b8ea6c4289d2ae0e26cce5141ae8b030fa5087d9da14f6afa3883bfc838f619d3646c35bfc4dd8f02af043ae6de2727f9f6aa29c9714e1dd3687798978d8aa9dc25d73673dcee66b1)))))
(br 94
(br 123
(packet 7 6 12 0x14d074b93f2b09d26e53066a251e23d8b2b4f96c25c4e5f2a337833a850e6b047a7df24ed454e5371475b7a821d3e245f29d899ec444f60f66da29390f625c6f8fd150228c28d42870da2450f7c9ed3a47c8f8d69912b33a1d7221e9cbd4429120db114e8516b67cc542ea24ce444ea8708cae5f26f13344a7d1e9b)
(br 143
(packet 8 7 12 0x1cc964da7c0e72b4f87b22f2b5788f0f68b9ac5cac43d91e2cea5ce44ca3d3e894d99c9d919ae9454c456d17a3ce62613628d57172764966f5d28a2c5e62deab56e6e2c4a2dec5c95eab4ee2f39ac9250ab5c84e9ed37110b11631351c5e967723a4ec99c76c2274a28b12771d3cd86225144deaab11e69d9894d23a0ff97a2543312968ec06f21464897caac744b53379cc44ed31a582e5621e6329ed3a79a2c46b2474cd13f8e9ac558ab7f93b0965597c6b5cac48e895d2e8a514ffad89b0b9acd15e69d8c828d635f1724d8afabc8ea6c7a1559bdec2bebf6fad9ec224f2156b157a7c668afd14ce515590c589d2d471715b898ce2cb4b4795b26e5eff0a6a55ea256b21ad9a1ac9b19a994482e4f7590ff359372f4e86b09592cbe09dbbd155535ae44bcf64be3a9b58bce7297)
(br 153
(packet 8 9 11 0x4f8cd19aff4b98c4face162537989ba7c314a6a38d92c4151e8b84fd642beb3178d96caca7627c974ec861729717227df2871378dabca61422f89d1052cae50ea327643a5cac89cd666e4eeceafad9ec5c8854e88b8fc8f172775194f13983bfcad84ec1c3fe0f5b11a1d2e1397fc1c7fa2f1b579ac928f5a08ff08f66cde7228e6b19a8f19a35c5e0245c4b851d1c9ba5cf6098954b2a343a044b8af1dc9ba5cf620a5906780a5d0eb90ee13733a2f3943bfd621dc52e8e2332f4b9ec1f30f2c8f53aa1d3a9b)
(br 163
(packet 8 7 12 0x9f1029b07b0b93d99d5e6b0f627c4fbd4cea106b15e9b33a3c5c81d4d6bf43a742053623a6f11a874e857887299eece1ea873340e6537a99a8907b43a7408d7aa1e22434792d07b1720f6298aa1e22f51598bb34acc74d7010af3d8771ec1ecda874d8a2822a1e2b551460da8719d37315c8770c243c3c0ee7b4da85562bc5790e9b15e0da874da74518774d8aac550e1eca310e9b98ae45793143aac861ec4da1c1ecee1ed5e15ebf43a740de774d8339ed5e2bc3dc044291a6743ae41ed3645c3a9dd5e2bc7b43aacd6b1055d2cee11ea30f69f488a10d627ca3a28a31127955c4d0e4ac4085323d1214ca358aac81859438770f227d12ab179ec3b90eb1832a1e5627489146b1559ad5ec5)
(packet 8 8 12 0x5fcac55c3c88ab29ca5c2df3943d0f672822be730715e4e4ea488446574b0758ed641d50f394b857a4497b394115f39839acaa94ba78a7d043d6830f18b39b38a5ce457c64a5a374f4b82ae8b418b887afc2757e750679cd9ca08af8c847bfe7244ece972260cf394393903dc444dbe57f550f64b81cccf3943a866e2fad85799d2b1328983dc4e3a19c4be975b95a5c19e571735c541ee7e4b4669ee9621ca7c5d3616c3d94ece13a9da1c8ebcd1e47421deb39628c52c44eece5566e7b07b589590f7671134113ac57aa1c3b846d67179ec8f4bbceb62ab3f04e6b7774b855ab73916747d050ef505567f1d0aacfeeeb3bd52ef308766c5cd701)))))
(br 88
(br 127
(packet 8 7 12 0x90a844b9e73b23213e4d9d44e52f2ba1cce25c2ba1cf61366710e7b2b61ec3da6eaa136672b67b50889ab73935e055e2cf411164e536572726b81c541ed2e5bcee0b3bccae9b1e66b8195b0b3ceede9f57cf49b89ca5e0e41c4d8f61ec9ba6d422be334b33935e055e46e773326625de62653e4f49ed749e8c797d2c338f615a972bd1d3cd163222e9f16f52d2e6b1e61bcce5aa6c1dc9779aac19d5e52c670ed2e2acaf639ee731f)
(br 121
(packet 8 7 12 0xa3a0612a9712e9d13e53ad63a9b09b8fa0627c9740c28c979cc7e8a25e36cd097ac88b0798fa5e221dc2b8f6974e93914b98a3e40c4e6be0975f3ba5e7b11468c725c3593da2a3b0307b13bac9dc19cbe4e493454bc7d2a29c438776394e8b13199a5c0f28d4bc44a2a622667b0314653863232511674d99d2f1f829192fc43a8c9c9679e8a385391712d2e8dbbcf6226b09d92d4e12c3dced2f1f27a29c7d9d887d1428ca7258a343d1e2229c978fcc50ab9)
(br 124
(packet 8 7 12 0xf69d28e0cf39b6851a7433a168a870ab9c885a29f48a8b54dc744397227d0a27e3625c66a7ca10b94b96f3dcbe2e58e773dcec1dd5627c85a293d16a639310c53ad150b4726222e8e5a88ba858b394389d0ae2ae3ab54d9152962ab3187a1573110ee4acd628f2b0679596c20672081a2c1c5097267959ad0e28c9d1559b93799c6d3e1473910e4b93951cf48e95b1ad47155590f1139cdbc4de364748d966df150b0cde2a314638c7aedbe724f61f5b13741eb64e51d087838a107d56ebf559bd17029dccc1e59a18e7518eaece49cc3eb615cc79dd1cf6af)
(packet 7 7 10 0x11328b3115f19111439471ed5ec723e8c8778887b07ba3c450e4d8a327ac513ba3c8428d6b1957aacaa9458f8958e8a313baaa8ab8c7d5a2566728f0307b3ecee421ec971e423f4587a14518f2ad8890325c4b89744503339e410e33d1e0619d2e950a781b3440d0e08b33a1c45ab67b87a1662b9))))
(br 85
(packet 8 8 12 0x1eaf32b4b7a0ab513225c87bcd1a7cae49c9393d80f7139ace51228a2643cc45eb3d112539fe29e3ab528a266721ea7711a978888d53ae5e62e4b50735c8b94bcc44756a304a2bcd365156f0ad46ade8f5ca9e0b1f089c7e7223f395344fd05328e91129e0a08f5a8c74eabc8ec45f31505aa3c0da1f3586b39a9c87b793d06b39a642251ab94b9411eb37103aaa3f3f27e9b937ad93f35c863b01039a64ad8504e73da39dc1e4e6a70b395b2fa249e877a825c8adbdeb41475fe23b2b09f4483dcfc13f4d34d2e2711056edf2d06943d2e2611f4fd2dff3182811db79139c9d6b73b0970a3a5a1e271112e4762a0534fcf6de4f44a907479f4aea7275adabdf2c5)
(packet 8 7 12 0x136b917e2fc475ea975c851ae63e9d04e9ad7e5687ace45663f3508d7a84ed2e8d9a84bcd48192f558ea744b843a15362cf7d459ad73010855f8873343586b25afd46c51035f8c526e3a52c4b92f6098b1b7a8398973e4d69d088c0cda4ed2e8d0e628c9619c4c57e5721d3625cf935a1572a704bc745abd43989d96d6b1f4e8f52fc8e88cc74eab58088f84f637110f246d32737ab054e0aec6cc31d282cd1115fa244594f390ff1ed7e5694e9962850afc57816cc2b599a7488846c2da3edf3b999153358211b4dc457ea714266889c443da857e33451a7466cdd6af71fe5781474ba2c4ca3abe221169d10e7b95e5f14e16d5e29de7639db15f29f)))))
(br 99
(br 85
(packet 8 7 11 0x1e6a1045c45e651a1c0ea7d3d87b82abc4b479a1e261e677286799cc4855b3b7f89d8750ea7d9cbe55e263131331d15e7b0459a45788bce8ec50af8e88ea22c55191d23644d46a12de46c87a8eb6af7c94356c53a370315a2b48e8e6a7a1a85ff1513216a3e8bf1627b57b263b0109b8796207757ac5927f87f963190eb3182858abc4383e90f392dc4c1dc2734b29a1e26f92724e696ffa18872b447662c5139ad86289cc555b1343be5471f)
(packet 8 7 14 0x29ca30a322d0e4bcf92cb4166d1c27223a9daac457301042c64cd2071d80829d0a8d20a29d0a793368e3344ec9fd2c962859b4705f7b857bdcf679bed06131669ec14e975c85d4ac2e9192ba84469424443ecad0a8702ba154e4ac2f84b15d4e17df68546ae423e0a41542cda3bcd1647c2cb1543a2c578df1b22a1163ee8f1966a06115a3a2ca39154d55afb438a395a4c63afb3dc14438b940e02234b910566a8421e22fb206669ee8ef351ac414547abc09c977a2c46caf72c4516226da1a2c5c91f20a2768af7579edf63ec508ae214494aea143a2c8290a4450513a8545ae42754e53517017992f0799c9ec3c8994295e4e4875aa244e65e4bcf640c7f95d0e9d040cae7b7d8558ec0536c9))
(br 85
(packet 8 8 13 0x20a26f1d3260211b8888764bd4819078dbfd8a7306296287938c52c43d8c527e7b43b268e8b0f57988098b113fc2862af922282c0c3160a4f462d8df327398871f23160e4050e4318b4718a81a9d16c122246450be53a3d4234939ea9135af60224f110ee5ebd58aa31273e893a2e863263643d323d835c9d4341c549ee8e444fb08ed06863daf454829a1d1649e36116873dac42c4f28c9197f87306ea37ca762a0890898ea749135af602145509cc3268e8b0c910f07388f61f31d51a24474c92b864a2c1c5069d192a91473da0620b47419922747b242a38ea245b6113f49d0e1ec64a1cae32464c04326038bb78a30f98ac3c17e0e2226920ef943c9eb643086152430ae7720ea3a2d2a10c45a2aa13dac58aaf)
(br 121
(packet 8 9 12 0x12b07d5893353a6c538b1a9c4c68e99a75360ffb39ac1629d99901183339b9333054e9b818b4bd42b93354a6c0cd2bc042a5eb334dcde366714199823637017a835833c05364cd4eb55e89b0b7c04274ce5ecce6f1b4f9cc4c8f513a83588b3cf4438afbfd4e7b17a2f53a0af1b59d03098a76cf7b58a6e6613626d2d9989b223378d9559fc744dd1b3d83a87a5707b5e9622f4d95b52ca59334fd36b946cd6f580a5c358b905f9bc6e020d6f59980bec57ac6c464d646d4eb90b97d88522e5f35a753246c40e3a4dd3e4dc3ecbeb90511fa6e329d09b4e885475f62071d2831b07b29e852fae4d7012620f29dac8910f6997ab157aa3)
(packet 8 8 13 0x43bfc97a66c9046dee288f62750ea91457b8b943abd92fb1ee4049087f99d0e9d07b809210ce634eabd922bc21e329d073a086723b1b5a87b5784cd54429ad4e10f113e53b1510e3589d15eb97dc042bc9d13e33ae51b7dbdd7a262ff02bc0dfe952063fc678dad47f8f75e8f71eea10de3d50f0333a7426e677f81b4975caf4f6af58a6caf846deeb98882bd8a266031b061315f627c808c53cd651909129e2a62be636731224450a12d48be44f9f26b7b86d202551013da154eb90266028d12228b154dbe4de2660a27335c6c0953cae4befb4fa757aa3)))))))))
(br 122
(br 105
(br 100
(br 150
(packet 7 6 11 0x4151f2513921f4155bcc5c855a5492a1d6a23611b3d92532af10e125229266646c8ed842f907828cbb3d34daa909b479074388723c47abd56b535c048289783bdc23ea621c54c15417988715e7b12e1dd5e12e1dd5f7b3dca4534da5aaae0e2bc97a5e36c5)
(packet 8 7 14 0x11d4142674d8d853c6e1f311ef112364f51d9983a8f73d8791b47446cd642c44db0120a4167a4c455c458a22223e4a46cd6bd06ba6ca727e373d80893a6f4d41dee20af327a0ab47cc58a13f3d80c6c4f51b14987a3d4e32d1b02bcf44dd66a60ba798da3e0325049d1eab1ae0224e8704048dcf4a2792e88709eab36a3d4e08b4fa3def11aead44d88f55892a7af3489ee13d43c4427b115abcc1ac4f622b5338872a51e8d538ff29c27a8f989e44a55243d4ef322613e8f7ba7a25c89d348985f46e7a7d54c458b4504ba6c4baade65651328b3d8789ec74a9083bcd228d0f3aca0e11af38f91b2568dc444688d88bce7ab55383d93e44d5e4743c8ed4e91083a1d4e10e8f11e7146d3e3cca58871f43ec467a8f55ad425d0f41c8984bc6e7b113e843d1eab1078d9567b1223da663aa96282a52e1228d53c1c54c45ef39))
(br 97
(br 131
(packet 8 7 13 0x87bdcb78535530135ccc7b8771d854d143aca4d7470a3808578af3ab142655f019081f5523fd5f019984eaa44e602a37b94507751ce413a275024cabc1be52a380cb43a89cc755f4e9017f90115ea3977336737b94c84d60a39a835a8ccf012522fd294e811b7b94aa4cf211214b602264214ce879cbdd175b09d9092115b90c7490c3d8a05553b8b0534ed9e1f391463995b82cb4a7a8e0753ba66b72180aac5164215f2140e8e13a0579ad0e594cc865215f47c3c3e97ba3c86032b)
(br 136
(packet 8 8 14 0x14b09f4ed741ed3a4fc215025c89f4ed6d4739292214a34fd1411f8ba3947172f70aed9e3e28b1fa987b23e8f8b4d8d729c23d0f475580c0cf70e8fa9a9e570f0f653444af41953a5350a9fa2835a3ca708f80a1c55867439370f9aa8f34747a8b3d14e1367b6bbdc2651e35d0ea2cbcda0f747147bd96308f53d4e573d07b51d36f78789b56caaa3e2036f13d3e99eb737156ada5ed716fad901a5a9c10f3f1af7b4d8b913ebd1393393e990204fa679c9696b89d314316df3780a1eb6f751c5428eab3e855a354e43c235729b17282d6dee28e7309e59d46ab628a394eab1460faa34fa1c13e1ad0e8d2ca653b21)
(packet 8 7 13 0x13e6bc546b94e7b86bcb60305296227152d9359085388f19c9ea9e671515621cab4e94519c55a3d4f0f7c853c3c09d2dcccab878c5067ad93318b5b9ecdc55833d7e96d70ce4da9e2af951ce48f8bd6b94517321828f745482a2b331155c8d77fc85321730551cbc8a8f74553e2075d2032d14f151af693688086b4a9ed2f9983daae1e10554a54559acf711f9b8f782a246b8870d78a9edf29d27a82a9d821f25ec54416024752b4a51f4060635ca3a7af98a9b48293d27ad7147a5be62b3327a22455a9e0b0f478d73dc8aa0a8911ea7062e6e2acafd2daf157ca754725)))
(br 94
(br 78
(br 124
(packet 7 6 10 0xf320e4062210eaf09ca44eea3ad9ac27a6b7982fd6c379ad46ab1318393d2ba9ec062207721d576f15dad8c511f3db7c043ccf6146874dcce730f1112b3393ba5227ca49acc5808af20e7706b318a2924f69799c6c8d8af28cd69b86b1ee8e297694cc47b05ae1d43dccc406361ee226d4b847c050f15)
(packet 8 7 11 0x10341c27a9f8dda44962a35e6632c35a657f492372911d8382fd33494a6370111b32d3e25cd716b1f13f332892980ce4a285fa7d070993bc3ed243c87d76b26140f73328d9481a1e4fd64596672510f9e90343eb31d9c8971473919a9ca342d33d8da7d1d80bcc12f3d9c8971363f46835b2c8a851cf4878f3599cc75560a387d142648921e51966033905fd14eb2f43897097ad9ee26c3cc7c26def3987d64448f710ea31ee56d0f0f9c8f71123d8ac04f6146590ada8cee3c893a1c1ed0f0f4490c4ba1f1f0a33dbdd3f11))
(br 98
(packet 6 5 8 0x1c40be8f51ce4558a39786b8f28f10135a6e147392652ef98d8a3087478b4a027b4b901519b62315)
(br 68
(packet 8 6 11 0x1e6a5d0425d0e49e0a21e872bb054fb0423d0e2726f11e874d88f20627a6b93da41cd1a35d2a1cd0f3955ad44e44e4de4950eb54d847a1c7b5790f139a4c6d3ecd24a4a497ce5fe2d45592f45798f32bb1115e1dde73987c7c83a4a0f69b09b47a7c33ad622f709b0f25b4fa5216b3d27b252d34d80865a1c56d6599cbc4d83395f5b2cb332da7e7226480c6c1716051f473385ab2c5aa7a8f43c946696315647e04f22ac3790e8f5ace5f20f28f0a13c89b23d6a8702da3cf29f087368d727cf201999d1e875a9c62315)
(packet 8 7 11 0x23c2e4f9b3a542553ec11023052b1510e07b9cc1d5e3e51508d488b3394fb34a08ab146f34691b7c86924ef90f94b8f993a8d8212ef312a1c48147abcbb9398396146c83a36ad9be4ea36685051a59d3d88ce4526c22b73955939273278dbe56a25c36aac4a88f46e66af13611e957cad44a8fa4464ea38a9ac3360e609014a4a2cbc1ee9694c94d61826b28ca08616096a9b142518a2a6c1373940a8d827b0ac9ecf22726530a7e22f7))))
(br 121
(br 98
(packet 8 6 11 0x96a6e0f67721cbf4e83d9de36a313a23b1b23a7ca76ba2351d27a1cd3af90978f9359953ac19ca9c5f88b5390e14f0341443e62a9ae873252878adca60ea396a940739bc6ede19a5bece532ceb796c27b6f1dc6e4e03b53a2d1b87a7c35eb63fca7a58ff9e88e91d35cf45aabb058190721c1af778293e5a53c29c949ad4782e2c4145ac054e304969f23e49345177968d71427c9df06a320a516227cad4d74b938ae94996c1423a2229ca1e8f7b298a2a9d5d16f3e50f39adcf61eab)
(br 83
(packet 8 7 12 0x11b5144d82751b29528a94f49791dafc6c35a7533210d60d68d428a30a26b4e8057469d4da6b90835ce5215588b08d88846c453a6b52ae441666294222909d490c053220a889a4f952d74da0e69f0b4be60a8d9110e70510f4dc6d3e8513e43df2a59e88915b35a644854b2f09acc61e4f52188a7c83a0243e7af94eb043c91b3989993d28a3d1646d3611d5cd2482be44167b6920e2e67b21529392730f2ce23e1e4750f2b73911b39c46df3d13d28303b7852c768f167a594c4749259df26b93c0556b5)
(packet 8 7 12 0x21f4527a335333907b5192d4f896a5d56c113935d56b52420bf4cc85398e89ea7c4f9dc988b529eb97ca1e1e2fcb914b5cbe43d8f93121eeb32143a960e43c25cb58ece43bc463e12e8d24299090a1d1a10ecb12e0ae49439ad32bf94a748287cc6c9d5189b2744765a07fd6d2e8d909ac26cd6a35f87ccf42451a1119ea353b391461b51a08b4ba348e824a5efa6b4ec85724450519a3e4994ea8c26f2128eaabf1113c94f7cad53e27a46ce49ea3a1326d46c84486ca49e221226b7c821d3f1107d43843d2d3d35be53ac101acae8f25a87b785067a5714f2f843dbece23df26b93ad55701)))
(br 124
(br 85
(packet 8 7 10 0x11ec113b2914551a0e28ca2c1e1e077ada8e364f483947132971b11a898a314660dbe7b0f9cb1493893a3eba4dd2543c9aa7b2760843c8dd74fac114b43d1ab52ba43ece11aa35a83da1c46a8d8a9d9c8952d40fa8760a7452ece9c8adc9e36091a58bed2d3ac10e6b5839ae5b011678890f60824a6d35d2c35d8a10e7d60cf51e10135a5e3616a8707d2d50e2552e896584fcdc62a5c62a1c1f4a62745e6bd6c2bf1d4b9396b9ad4715)
(packet 8 7 11 0x8721ea72d292887a7487cf54e43d1b20a8dd758ac1087a1d2983cb41b5326b91b32cd7318a31af5b0cb4d8cb47d1c6096a5fa9cde0fa5fcdd0f065abcbf2b8cf47182d73d82fcae9f6920db552fe7b110da4b6566bc9499a5602326e66c16bcbd0f150573e83fd3339668cd0f2669d60246c22d46bf11e1af5b1ae56d0f3351b0421d4615c99a1d1eb54e89e8adafd8315085a29459394721d2b05b4392f2bd6e2b110f63046695943a3d6a0434ed6d473922a4e49cc56de335379985730727adc6d8a2222233bb0c9d2f18a09d88b146699c93cbd834527624f3b2d893d1c8891193ced168f1820b7159781ccc68f11ec110a39b159a5fc6d4e9f))
(packet 8 8 15 0x96c942d6bb110b516b25ae95d9387d908c12d3250c121c1e5a24b0f182a3c84ea2235d097468a5cd54783c842d51a59cc1a694b11a6d1534f1495ac760e5a64b2d35c044884f6064464e8f5a90f27b3121e9ed649ec0582a7099809270b3218890f23b21101a582648aa9a38a6aa63b2d83b1435e2a4cc83c845fa921164ccca9990c746bca53a0a924245492994bcbc132978ec1c45492455210db4d6091d839ec8a82453e2652f5d98a5227c6b89ea663a35e529790c6d8a2730120ac113ecb0d74860232cd78a890c6c8732c273271274392e08da5cd51d3ec860228b2711a8ec858b0721d6c25d1d35e2a41ca5a9ed76293941c2e67b1b065d04db152363134b8385964ecb097bba3b1b099c488d9cc1eb721809ac52d8227b393151e12e8f8ac7d56ff))))))
(br 102
(br 97
(packet 8 7 14 0x133330991326d65abc3e602a309fcae5213729c6d4cabc9ba8e72a12729a8b794883c0429ea9839ce0a41c52e03050cb83a754626494883bfd32a113383899a570739c155f2111f08f9288797a0e4549bc2c9ba0f2933a842a429a7322ceab729c1219ebfc92ca54e6736a365616e205472910e5b89d12da6a4b2951a36030304493b439c84ece505609395b9374a460c042f4999c899272b794da4da13b2f2b626f4785c1e6611ab70b74da7c39c168af7087519254d88717a264bd98c94a390f39858bd07947c5d9641c406b24542c5368fa09671332c4a7b4c060b2509ba388f5393311ea73cce6a61ef250b75bdee51c62ade7211f4192d2c9c9259ea3f2b17a28c92a3d6217b254eb2e8b0f)
(br 91
(br 121
(packet 8 7 10 0x28c59652a09cd1a9b096df6830f06b29826d6a51a3446a42758186bd24478f9235365709b909d446949272f95a89fa9f49519ae370121e43c8796c305228b4c90f0b57c835ca49f9cd1b1b51b1451835a5cff459471161af0f059f89b0a34dcfca392128d1a3fc54a3d6a8b8193f14390ae61e09b51ca41fe99aacf4486025667ab51fe28aff3585b1f2164af9ac7c95d2e234d89493c1f25b2f8d66551a3636b1)
(br 101
(packet 7 6 10 0xff17a488af5a94387be44d88d26d0f1371b3384dad55e1371b2728dc3ceb0b2421293ea6caf819393e52112e4b44d8c625d7b397cad63615e2dd0d39216525397cc6e1f01094a8f059082bd6b0b020d6a8b2c2afa3c16060f94dad6364944168aaf1327cc6e1eb1)
(packet 8 7 12 0x484aac548da57292623fe9a3689929692ca522152b15ac2c516621ef2b92885caca4d1cff97c148a8af4e6967b8f72730f21e9cd2e3e243495351f097a451e51662f74a6061ae4a52544c0c4e652f72964a44b6534d2965cbdd1a5b0b913294c96064a5ee5547c93f94a36369114d81815e739caf636b50d7a08aa9d45663eb99c92d17b3d1715ece49e846a6697318dc3e169b28643d4e11f4fe7250e1f151399489f089358895ace457e9248c5e2a4fca1cb416cd7390b6aaa8d9cca6031b7c949094a6e3f038283f27218b399bad4808c525f5541c0c359360819caf56a26c2f9120fcd67346c6c8aa5a5064a9c85fd0d72262f9262bd8dc3e16a3)))
(br 101
(packet 8 8 12 0x4b88b25d732901732182c9e022bc5195e21eaf3ac2c183438785560f2d15f398dc05f29f10f4f819c978da7c3e6361231b4f84bc6c8dd8c5f07d4fc9d466b80822f1b5aa6c1828aa170f33a7c608b52729f8da2a974488709cca51a6722e11a911e685c3cce9f13e21e16a30994f90f405e6974eaf48a9610fa27663878184ec0546117271337982b9e62e20d46494a291b4289b0f3c4c9cb67933c3d3e1f2a30ff82899c1547271330cf4782c0c26d462e3175ac6c263337987c95c2ab6fb896f287152df33a290e2e2df43159a2c968f0f479030a3d260a46df30f09f21543090c1e8a28b27a19ac549027d1528f82a0c7c9014387ca3c574dad55eb1)
(packet 8 9 11 0x9488f58c9443c9ca842bd022369f39a657a43d630b1f2a302c6027b4b80899cad57a23435a669758c6c236895e84ccf25a93cafa3e6758c0d3646c142c52758299094c16421ee064a4484ca4856a46c0636b151bcc11a6b5188b93aa36291b18a858c50d7178da8c146993590f628aab051b80bcd3e46ca713e2b31b80bcc83894906364fc8d206ce0d701236879ec4ca0d4e1cc799f29b1e611b1b4f84a51b1b7c9ad0b4ea8d7abf))))
(br 123
(br 97
(br 78
(packet 7 8 11 0x9cca62a2536d4e60e8b14628e2a9b12921e5b0a5339469b92c5c968a3928992d2979835d1332d98a52046a8d336f14346887087a1a8d42bd0b7a8d43299cc2c266421949ec054651c22d3f4507a19c51a7ece28c5ca1d1739468a59ec52cf61468706b1250e0d5376933ce5425bd3f10e458c5ce55d514f74b139a18a5cc49c88b13242a7c45a1ebb43b7c2c5194e5ec176bb8b51d4b43a6e1f11)
(packet 8 7 12 0x28425b2950adc284e62841d542b707550a662a6d04a9cc509ee0e4544462b374c9e4326724843a888a8593453983cc3c64a9b391538789964cb5020b7a5a0c96ce44c933838a19cb26528509ca55025c86b2944e68a4dcf673908d72e442e1e6bcb44c86ba64815089929d1b3942885c44409378591642e1e2234131602bf28a4a5ae2532d087858a71ad02bd9ca862aa320e4842fce44e60f333da160da1b6ba99272a32221b6724e5467b20e415468b328b714e7b4cc648a722e730b0f644496a8501326f60db2d143158595c35cda11b4d9c94700fcd6835b9b485a8e5a659489088552a22bf4140d73953873033a9e726b21e8b5ba3572a9041cf62217b4ba28875c94542c6ba16a29cc13335a87019eae60a2731109f08e872dc2c0da830a3a196e164e43e9114e57b5ba29cd42c1))
(br 81
(packet 8 7 12 0x809491ac9d4f91127501b483dc3c21f118da7e8a0e69f13f0b2021ec794fc462abd008d35a8a5cd6e731189915287014a446a8611b3d3586bb1839d7426cc61cd1b3d8793d11a57d0e020be6517aa113639a3673118d82857b150992e65a1cc57d0e3617a6b0bd35c56c69f16f4b6862fd722a49ec4488af6370f1320faa0a642a654e865d96ca4132678a82e9cd22bd508bd27a5e963131addbe9b1b28650ea72946ce616b70919c9162f5364549b8b5968b3d7497a0ca4c56c69f1325b88710e675e848ca426ce60a19a99d3abd46ce616cf)
(packet 7 7 11 0x3249597e41d6acf14b24b05325222de2321d6a16f41d2c42e934757adc59d1122b1b85854a657e028ce4a0a72c15084e91f495ac2c5a4914cafd7a4bc588bd50a3c2e499cbc0da4350a3e16c16782cf1189a5c82a221865a4e4a2c44faa106b5e888d068a4446b222971119ec157213150c2e36c1262888bd44692444ae1499789143e368947ad56e9b)))
(br 129
(br 87
(br 97
(packet 7 6 11 0x28c4ae3e7b0a945b24416564f4a380b0496901a6887aad7a23e7b3256e1566b51ce45b88b1019baad1e08f9b88f8faac2b3399bc2ee616f0b23e5623e6d28c4e6663254f6735c949093907755c868e14755cb59307087559371574d1373ea7b39147999d6161521466b4caac9083b91e6b55a960229a7d0ab47c54256c3215881ad46bf0f641c8735aad3acb)
(packet 8 7 13 0x4744756a2c56f4d14e99a532524a8d858a6c9489b20cab9edbc10d12254b14dc7d6e26f15163291559edbd96ff0f60f72d2d45fca63683862c1414d3ea6d6ab15b88ea66b511d5a85cd0499afe5b0165b244f68e25ac9276aa2ad1e35caa8b52c68ecb25a1052e8b289b489ba0d464548ada4307159bd256ab7a693f4dc2c45aaf4acd767a96c049fca636504cb26e2de9bd05424b63eb712d23f4b3d85aac56ed792820c55c7c879d52a4a49bd4d46b716a1e45bad57a2a618b739b887a3add573d19247ca31d44f70e835bd2e730b))
(br 96
(br 130
(packet 5 8 7 0xf2cf2242ac53a66c33d0aba98ab42d33679471aea9d358b2d0cf798ff9792f3165b21)
(br 94
(packet 7 7 11 0xb7b7a244bec62ae9f15055d9d5992844da67b011422dea11c88da9ccfac820d326ba9c449fecfb4cc43c8e629c730f2978a8978ff8aa5c859fe10b47d2d861477167a84ce0d70b14229b4b7fb3c448ff67c54fa0d653a648d9574d8086b9ec35cf7010cbb093a0ce8f61b3eb339)
(packet 8 7 12 0x1150835bcf43fd6e9c855c94f39e8ab095ce4bab73ce5a8925e90855d8490bce7aa726e558c5156226d26d2023156f41a8d6e52499cc5157f8b711647a8436aac49c732028a9f556a367d340daabb49e6036b3e5b794c86d18b2d2a66225b010b5988691af25b492f2a76796c2c5f96a33d4715a4853aac2d46d9285aadf5d988a396adc2362366551d7662146ab23e9d9683da745b4aa9ed3b0190bcc4064a0d7328695ad766228c51aa669146a9d265a0c34ec1c4b82ab4b2ca5d172f90b3eb222b4d27a54e4a35e9a1232f14797a9b153ac2e82a5)))
(br 90
(br 101
(packet 8 6 11 0x559162e4ab4bbcc2832d4bb24294ae11e43dbc2ac97b3b2602192559dc4dadc5ea5a8785a244b93109780bcd4a5644b90b43ce57a9d08da6d6e1dc9e8c98dadc8093a87b7887087b3a3e4e10f0b5189b03ea1d36792929d27851e0a7708e936f34795c1c4379651e1e73d7fadc989928745ac4274be23c8b5b8b710ea3043528a32751a0aeff21d628b0578388b5b87ede13158843d953b071222ae5a13152bfd16b7278ab1564f11db38a9ce57aa30be32491438ae8b938b0d9c2729dc38b7276be116b9b3a1ca6845cc6c225a8553417e232c82365ab935d86cf4f11622ec623a2757b61b3c9d2ecf)
(br 91
(packet 8 6 13 0xb089eda64a14bb2b253b48672ab25e1ccc92c6c210b27da64a13c2ac9ea79ca6c52c82b3cb61399b8e70b519254542c51f0128a5151f4914746847a1c8653ce5373f08eb3cb633d0b51882a3d361930110e1e673b7c7c14641cc4b3a9725b7c2c5360a23546c509e4867612251a0ce6cf55cb44688f4a90b51851c043cc4051a972bac44fdaea716211331b7a7f0b4dc6c6491d8a86929439aac2934d39c161626c474837fa8e3fc8dda617311fe27aff1374d2b9f42e8894d94d1fe573ea3d6229a7fa370b1398e9073d1621126db49053fca49ce7a8f538a725cb788c79992234326934d829cd8a1cc21c90a0d6229b3164d14a38b3c75219daac536629cbfd9e8b)
(packet 8 8 12 0x9d09d5e87fcfc21cf24f588c917a42d628f8d9331bc588b143cfc1bd3f5e9cc5381e6928f588b14e53a4f1fe1248d9ae0246d4e2353a0c67158a5de69b11b2664ea9629d3d8dac5e6a308dac50a42d4627441cd73b17a29e36a312e13b675389d0ae4bac66625c6b80a6de6bf11216f45a9d562429d1210fa8f2634d589494e49ca3e3a8b83897514c396c4bcac538b14752f3b0d61f45c9ace2474b147853697250e70513a14a46ae4d7211014e5219dc754e8b7989c88f6b825a1d1610ea7090bcd62d722d060d2a70e69727e58939a9b5cd74b13927b3f53c2c25b0183aad46cf)))
(br 97
(packet 7 7 12 0x13aa71475392917e51e430155c1c438873d88785adc979964fc0ee7eb10286730b9fa9d6e5b133978a38c9406de77658a3c860e52c570b164d1c87c2d6e8b087b383ca6dae09d8e9e51553887272a704e51a6b4eccc4ce3a29d3b219792b8394b07b53cac5888736a1f0b5b83c97e9b28e2c4bf9994728abf35a2d966714d808a70d653a667282883aae3aa3)
(packet 8 8 12 0x51b14324379928b42826f0b8d9fe6713a3fcc9358871925f85a2d325189ba749da7f4527f2d11ba4937aa84ca5c24b4b4ecd70796c044b51a41d0e41c979d825a67528fc1b4ce13ab14b95d373379afc25c418b911a9d79afd4a234a3035a35128f0f335a5cbf55825cae55c05920ff2b916275366727a193799484e9ec9ebfe6213a87916f327aff909dc7f8a3bccb1c168a8f58b2c2aa8d47642649291222f88b43ce61603eda443e1642e9b2d55a9435c7b33855bcd0e42d468d29a4965a5361705448b790b33b2c8da8c8d82b9f68a438a4c841f4af457fa2d6221635e36a30c98e843a149490e48545245ff3146a2d4eb7)))))
(br 96
(br 135
(br 78
(packet 7 6 9 0x132153310a79ec453ebf10e22420d3ea365af408a9f536a51169f0ee1f48745aad7ef911153a26438a90ce3da9cb632c478ce9941d164e421d46f910e455f226d159caf542116570f6a704f40a1d56c3)
(packet 8 7 16 0x28650d867c81f546b70429e54ec38881e54ec30f2f99c8a73e48283e54e5ac447cc15e6b70a788b0e8a2dc29cf22262ac3079256a761d151e22abf50c53bcc888a55188fa9de6b71054e453c44f2c35c829c29cc6b551c441ed4e14653c456ef38d87d20a3cd0c1f50e446c69cc2c34a0a2640f56a3cc44fa8922a4b90b1a56aa722a4e5150a334a0ab55bb15573d2162e42daad7d187354c892a1731069b4c060a2ad3901f532aba0bcc4c490dbc4c5336955c158b2d18655843aac10eaba5ce61626c6189b30e3f4510e6581e62a6761a3c2de171b0ee43841a7d5e4551f4baad120a59e587111af3909b519310f67961d1407933cac95d15868f0d74d9471b07b61aad4ebd))
(br 141
(packet 8 7 12 0x55adc35eb62d545a7bcc2fccb4b812ebf7fbcd4f3309fa68972d67a7c9530f939a7d5617eff28a17e4f518b5292bf16b399ec45e6c517e25ebd9c851a7cd701f56ad751ade2224465cbc28aa4aad3a1469d4fafdf31500d67d51be56e2e43cc9d51be54a3e4cb27223c26d6e7d7ca8d7a27a909ac4bd7a244a529cf6d7035a6d6ea313e1229f1f2a35eb2d2e13d25b4d79a9428d3e5bc441bd254e8798a3295326b96be57e17e5193daca941ad46bd13d9b85f946b7a98bd4fc4425cd62744b539b7a4e6b51893a7449d224ecb57ef955c044bdae51835e22b702de7a734d89f51af56a0a34c93ef913251add7e28d070af839019bafc7c8a39c8bf0449ace6a380add570b)
(br 124
(packet 7 7 10 0x55a2c4be56970cb4b8a75796c5e8b789852abc2e55e756586b0bd3a8759cabd2755a444f8a75b94b55821d56af65ad417b396182c2b94bd9c7565ccc2d57a5c83ead55611ebd5383993752880d0d39559f58a284bf35d3aa3)
(packet 8 8 13 0x196bf1433930c1cd3e3e84dd430b9c825d56cf80a8c7f82ace6cf51865afc8595526e559a59ea30518a3899a59eb5a4a942ae16535fe30c999d57209f518af0915589f137a6ce4ba2de4de9b393ea8d6f0b15630e9aff4cd0415f0ba080b735a2556af15665a5c808b5264794f94daaa8e922ac65b3c5598616eb585abc5385ba044cd9450dc59ea39caf4558c3525061865ea7f3d2922dcbd156979cd2cb613a9724e0eb4b5baac2ad5ec39085eabc25e965eb2c5ba4e15e83a5aad6a08934ad4408991a501559f44f55627c4dcde9227a9be5672cf09ed2c9f8b89d35d42c313a167aa9e6922acb5504b713252d06a19caf54711))))
(packet 8 10 13 0x13b1219d853dce373d45adc29c19e36b1798438b192a3d1b6b81f5622c6168f14e5dca4cf53985c6d6e9b1e618c31a757a22f1b42d3e6b853a2a4dd142f67a25a8b97b01316b6273010d7888d7ac8d744cf54e85c6d6ea32360af0b57827ab1aec45460e61cd5e870b235c86a30af28df2051298aeaf88c542bd0e21c41936730e677b7c2c928a38887305351829a8ce76f9681cca68757c7c8d93927b4b23d16a7192504c394b579e62431d8dd24e24f49ec5521888c908764a249ea26810594587d1ce368d9cb156eab0ab3c82df397caad4612eab12ab7156bd8a857d1c82ade16145ac84baae921468d42e72bd4e842cee4555eab2bb1b2224e8675e9311565711e46d362635b5c56f8b90e7a22e8f9989d16e7d127888be8f2c64ea6c0af114793a8b24a0c9318ab2b9f622afa3d1562cb))))))
(br 130
(br 138
(br 136
(br 162
(packet 8 8 12 0x87d263eb918e27a4a4eaafa388f8cba1abca197752b0c52a933d879b46193d578b930c61a8eaf7b8b8cf47d94920d176d28e5490f44abc215121f63ee8e87db546f7021f12a99e82a63e47e1f3da4b4d4a2eeb884fb3d733d5a9f49498215eaa9e4698d3156af3cd243ed46b94f8c12c53d11722e89698a5b0def4987af41e41e56e6129d5e50c31cd253aa4a18a718287aaca41a663a9429d36850f7578a163984d21cc53abc58b4cf229d5349618c10c134edb8b14eaf10a2c7611a622def6d3c84d996cf54d2572ad)
(packet 8 7 12 0x1371462b453a9556594a343e52c1021d5aa30608a934a1d5a676788325641a854ec70b13c856d255243c8094a87cb45387567ab5822bc1172f81b3d6a16faa96f16ecf7dab58eb91822bd2d5584ad735d5a6065842ac55ac56a63d2460ca67e1473e96e574a3cb583031430f64dd46b17d9372b69ba8d86f70f77d94f6192d55b1c2beb99e895d7e92253690a3bdaae8ed3b689f93f47b4c536d22d69215b49147ada2461a3d576105ba6c23c9ea8df6f7a4cdc12e47b4e561124ddeea37d8ad13eb509f5aabd56b9b1b5c4f863880a1c9f284d74b051d366e1ef43a5860d0c5ee9b37ada2d865c459573792b7470aaca41aef233d5ab960d0c2f6aa5e460d569b376594713e5a57951d3c5e8c7172cfa6cdc5e6ba2537960d0d5727))
(br 151
(packet 8 7 12 0x5144ada6b92872d1a62674566b2c7b98e51851656d30f7518a369ae57a8f851a3a47b4ca5b1d976119a09551de451bdd72638f731e3e172a35e893a8c99a5b690a5172979385cc9d4609796ae666c10a69854a5358252d6958b1d9701028aad6183ab0d32c7bc8a3a6c5a54514e8ea658e29e15b1da2de42b456b3cd229ea74cd55732b818698d6ff066add1634c4cd1669e1c6e19aa3169a38cd80a2e4e4744cd852eb902ab34294b23eae516c765c84518f728d9e2b453b34f76189fd554d14d958a36bd758e31c2b58f550679f58f4db28b9266c309969bfe3e3dcc322619ac3479553dd72a31ae0997f856a65736958b4d7a534aaccc23d0e5a54d1ff5545ac419eb94b84bae66617a66d545cb3e4ec110e49dfed31552b45b696556d2cd45b1d9719)
(br 161
(packet 8 7 12 0x35d2d0af2e5972116d55aa62accba2d24628fb5889bc2c4385ba4c7c9f83dd241ed1e8357a9d864a50f0a4d2d471f085cfd46bd216524f2145a4a534b519f6af5b9170404d6b9a7a5c21cb922eff3492ba2abc264b4962af5cc3c5aad22e64215f5594c9d96cd0d77d828652fb129a59214a5f7270a9abe525fe93456192b29287b0d6ef7093d1e7a5a87bcae8a15e4b69e264f993a8c579f2b51fea58ff5e94fa682964eab0b535ae65b798094524eab156af14b5c834b3e8a5745559f4d93b2e423121f6d7c6cfc2f4c3a5d54a5861b5e7f610126c2756199632d9b2106bcfeda4844b696d7b0866d84a7d2eaaa3186aa893d557a15ea708330d42cf56d1652c1)
(br 166
(br 91
(packet 8 8 12 0x29e27f638f89bbecab57a8c7f8a56185c55ea7da59b3323a476f24ac8eaaccb5493f27e96d3c30857986f31d5cb1c32c5cbeeaa5969e9f881c7435d7217361b2cfc5cd16572118e226c71873de8f4517337b289f93d7dd8c9f85e6976558e57458f96330e61bfc9b8162afbfd1e574581c649b92111f96ad63a4cc32d5aa97f9ee25b6927e596663dc1466540cb53fb0ae499bfc2e34f99cdd9a1873f1479fc4c33e7f4f17b4deba05dbdb3e5a574c50af58ae42ad52cf9fc758f49)
(packet 8 7 12 0x99132c70c3b19337f866cfd332de99bfe3f8904cd732da7823d8733266af7fde44af125cc843fd6a47c57ab5722be8a07bb0cea53abc63989b1979a2c7c7fa1623c4d9165191e512658703528819ec5795a11fa29d4a1289554cb0d9b19135b0ad2aa853eab47958c3893a0d82cf08fcae8e2964e172c75696d145a3da4a2d8c133874794710f6f639659ab18c8ff316aeac4639532acc78e895a8f4fb48ff0616396b1daec0c336e2317475c843d1d8f3311d698b9669fe3febb63a4899ae4ff162d311e9691722eb999b344d5561f421e66cd2671d58b1e02cb))
(packet 8 7 12 0x4865327052c9c8951a645c8b9969453a86b0d2b544abc47d124ddfe12d35d251e28a90adc3cac57206b47d6e4a68eaf25a21cb727d1297a58b91459ba24aaca50193b342e68e51ca3ac66e94833d722ac57ade3ab526e23c995b92113750921c399d62cda4c0c478a32645aaacd64f494aac8fcac2acb55ec044785ed163e9f448809ac9e81728580cf4d628af94a493c841259a36a1e8f5526a28b17a4c7d62d311f2df358087fd240df474593214b4936c74218a30595ca2da6ad14a3e51e4c85556f3756c7d855508479c4874745b3562c7)))))
(br 144
(br 99
(br 151
(packet 8 8 13 0x534a6a3662b714d85a02c3056d2cc33b84dc0c80949adb0dee262293315ba6c4c5362973181931a4b0e16750999d4f6116f31e7015282b516f31015681d55a9b549ed9256c2b67526eab332961834b98c2d0161a9c4385914952887b2a8516030a351691116a55194b05b3aa3b8b11aa30a346856cb6a156a1c5696395a0c1dd4a0eea550a2d8626230495a1496a56ad12d56d9542c34db3c998853b834d16a7cce9229c14653ab586cf13f3354e7b19a61a223cc3fcef330fb01a4a2e9651c12d16a134c4fd6367b0c7b883a3c0e56262a3095d36064c692c38584ca026f19a33532871727914743b4c49c52b34b23342c66f8ea949390e8e1ec29a1e668b65ac40a966c2d4607b81ac5a6c5)
(br 131
(packet 7 6 11 0xb3ccd2d25a5794f4b26616f7fccc3fd06cf798b116799a5a2b4cf19e9150b0eb68b08b678a71bda62bea733d872b07d57896c04c5ad911252a15386088b30952a103cab587110c539a972d67aac18698ccede58cad95767a495b0c596cc6970b14f9493519a69ca6b6263638585c99a11b313bade66cb)
(br 136
(packet 6 6 8 0xc50a1a28f39d84ed0a8d95a9c9583daac46a958a2a4b91495c8d742ab563470f35c8b95887dab450a8d86cf061d647dd155a1aec31aefb08d5bcee92f7)
(br 166
(br 101
(packet 7 6 11 0x4d443c2c2df31438b721e9e55443cc4216aa2e66277afccc8c969267493e819d9b190792664b0f24cd5243a49f4214464be51185163c91914666aa43cae4cf3146828d1b311e45a846ae4ccad31966a2cb347)
(packet 8 7 12 0xa733c678873ac0c5ca02216ab0f781b0cea2bc96a958a7b1014a9016793125aa562a8c3eca264a0202565a798ec044c51a14aa114b038e9859e564ff2e45489b508a581c7461861b252b7dbdc4292b266fb57c045792b15ecdac933256a4cfe3a59cb2d1e630b3a87f96d0f7598e9e45291d3c90b40d9a99628f72bc2bf6353d0a4ccf79d89557a2c51d9a15ecd808aed24a4d3caf8ea8c9990313f8588b99a36da262f72b7333d90b95b0d62b71313d94a4fc3da152d80845bfc173493a8a9050a2dfe69b2a347d8b92cab545c759e4fc41858e3b4945b3c9f92b1639dd7693472aa58cb2d1d5f98947a4ccd62f3))
(packet 7 7 12 0x1012035b42c10699468b92941ed16cd2c91d14aad2c694b35434714711b494054e32c9fca45c8b9568a30d2508f68b66d1d620ff41ab441ac47f851516ffa4a343ee8a56cfba4c759e0d2cd474a281f6bab1d26b62325b6634b0aed9e767f8b3a7e4366d2666b11ae524459497fccd1a4ce3aa71fe20d621ff4b0ffa5c0c2db3f7fd251a40c9b95b498eb3f12f3)))))
(br 85
(packet 8 7 12 0x1492bccb2030706ba268615e476177dc49c46ba0262ab462c448588d4494e234af62b044684aabd6212eb911a41b059e30460946c308ecc6cf0b09399428562af658af14b0b09bac9521d4c557c756f47a694915ac3145a58b79d9559bca4628b912a1935d3eabd634788860ca5e70303d3895a0893c8889799d90cda7d131a6aa68a07746ae4d7127a6c5ec211146aa4838a4ab507aca9e523fc51cb6ca6931122223b5b51e5b07628277474696412e5f469ac9d87f84b97cd68d65d3416ad79692751d96f311da38add2c8ed1d9623b2ba494b28f1d96c1e02d3)
(br 92
(packet 8 7 13 0x42c85842d872d448c353b046496212b4bad59e51d6315da3b046792b5ad85e614715f4953ca44b98696b3e2229e58ccc14e5b5685b29d8225a1a48db2a5d9628f4f0715ac74aa8b1a3aca8d45b3c988b6cc46f0b97c0c619071319dbcf1620e2a5e68d94848cec5696ac91ae83b0e0240c41ce2a7222971964ce9241e8aad58b4c2de5e33c578a1abedeb77d84c65ecf06b2151a2b55eb74d8ad099988819954ab7518ad15a9715ab16988510145c1d1112dacab44894a29d5aa305691b6d88b04838d615f51e2d3625b4d0a956d26b6d361bdc6b834a241f46b34a2d9609932ca3c0caf448af3ac2c42d0a4b48b43d9657c056e206a313f5185b184554588b81adc29e06d30fba18d383abc0ce6f0fad35182656e8d1a66f458448fad357b2d62cd)
(br 127
(packet 7 7 10 0xaf057d3666b708b5b87b22c5f88b5bcee02f313328516266b70a4cccd695c1d5ec315e4ec5bd6135abe02cb13145846a2c4c5174d5494f609372926693760bce52262b72972f09b5b88b67bce670313f798cb83865ac4af809311e73b15241c9dc9e02cbad861c1c79cec3dabe66d3)
(br 57
(packet 7 9 11 0x4cc7dabc5ba76266c357a2456d86c540c7d9116781eeb22b311a1bed86f714ba38c115e34d5ac9256b715a446c6048a8d07b7d8eb6c37bd14206af09db1622d33d90b40d9e35c2bd5b3b234a1c2d6e4b45fb4c5394a4de06c11829f96ecd799674b453cfcac857a5aad7dbdc669ee1eead3355e19b3725745b28a29eea90af53b36924050f96c1c4dc95d2e0652c56a9da6146d77bc458729)
(packet 8 8 11 0x40d9e8d1a632eba16ef70a72df12c118ad39da943cda614e29cf6a514e51b3c4ae06b760b5c10b032235d0d33690aad3d8838cb14a40c867b889f56228af70433de230314a2062a6baa53eac50b5babc25d7e25d963cc4ba0ed308914a50a1c225428557b2d62286a3162f302bf12a544962cb5bb3435c21abd6e222af58933276f3206c5081adcaf41899bed4613343a8ca1821d4747b0abd96b16687b4bc50d5e5188b67bedef37))))))
(br 150
(br 123
(packet 8 8 14 0x494638c792b5ca38c792cc46399e51c0b69142ae56ea3095a942cb4795a6e6252462b1e4a2e65e18ed716e4ed5a4edaf3d063a6d6e6b8b964cc623030b58894620c41a3c4bd36ad6785c94394943a4d14536b64da5617240d3640d0f1114a518b2a0d0e173654dd368f3114d5c894d0c5845cd7686a6a2ede0c716a9f45c44a296a63d368f3b5bbeca487115ba2a160e9281ad7256a5c5251e16a3154a8f88a7d9211ea2d2425d27358f7072932524ea289f5b51214b2930844a3d6b115eb4c14285d260e297270c345a195941c52e4f431920cdb8d2c19b71045e1e974930ab68683850e96af27a34c8964a162345399070ad459314bd36850d21857a2b43e4c2bd48898c3c2f9f6d742a8c44a025362210c41eb26156aa57241c24653594058ec3)
(br 98
(br 105
(packet 8 6 12 0x444a4cbc4b925122c32222bd6f92b24d64bc4f48711ad8a5c44a3c96564ec3d8b75b0b62775b48b244bc7c4c54916ac91465ac069620e4ba44b517a1226961a8eb66bb0a3c122c15191d5481c4d349262c111e438f656c86a952b1c31d4a35ccd066d6eeea551861523355a4add1e0e0879ea94adaa623291123cc5651d30a3d922b48888930a8cd20699294d93b5d1a0d7070be295e74d18e1014a91e6936c9421ea63d847b2452a8c478a6872635b219130fa6910ea5b0cd7115486b1e698931a9a9582ab)
(packet 8 6 11 0x4a445931a3b1c28eb60caad94b0c4c54385866adc474a3c9d16c77990b61898c9492aa46b8b6d0ef2888a94466215b4349692b52622a55e54ca3aa646a176952b05570f13b52d4fb08ab16554b1c5588363adc35e1618ed7bcb069a216d729655adc3cf1616f3341b1e4a19ed72571f16f0b10b6b89797d4c2cf258590bb08f335aaca391f1af0b9291d979477985ba8ca3bcca2c7a48c3025e9eabbc8f3182d7accf4a98a32f32b14b3163d1e2216f3b14b6b91f66d8435eb29dc465303))
(br 103
(packet 7 7 11 0x1ae32e3b610f2112b75a96126759608cb2a663c75534d2caa78c799c94a99539286156953494585131d27a10e4bb2e5eb9146d75a91d30c85cbd8f490b55c8b9978ab1573d61c440d760d6527b08d730e2329)
(br 68
(packet 8 8 12 0x5ead68771182252c348860b2c61abd7b69094b0d46252c34885ab2c61abd7b610fa888c92e311193435c94f14f83ccd8635d4915324f4747969a1b0556514ab1454d956b72022ac4cc74c3d1693431494c557258f8ab47460866adf5b5ccc451e62a9c96170f12524b671472de9b1d35e9216a4768f4d11e5b99287c966225e091b1b0e4b5306196ea3668ab1ae8eadc55bcd6b61161156976591d4bd615bd1451de7290c311e25d56cb28ab7a6843b0cb79296379cc63f0316a5c5722d34f111adc9d564a441eb62d6c3270af61b3422283d6e4f8b4796913b47c945c94b93c4449d562ac29727559ad5f070bd21e5aaad7205b4faf59acbb38949492d556f3129a39470a336d76b7116b8ab27c98c5c25d564cc55cc5834d1aea2cbc4c68e2965be631755c9466897d1477a38ab6bbce3ed3)
(packet 7 7 11 0x51d942d6877120e106bd252c3a1da4618af28e525cd84445462a456dae61c445a6c7250c9b49463256b6147832c6ba8ec34f18632d5e51c9e522f4255874d16b115c85ca4e8d20e5a483c769a928772e51d46aa45857a524b3d3e0e17ad792a441728d6b8f92e64e28f078ead556d3)))))
(br 162
(br 123
(packet 8 7 12 0x2f32b058d1d3666cc495828e9ba5ac658d4d3eade632f047adc5bd2d160ad47add37110c98898e08d4db0430536b967894abca492957a2ca306d2de26e8f0398d345293e2949b0854d95e5ca7d831122250c6685eeca7d81d1e632f5bbec4c52b2621632ba49f65e146326623251e8707547a7c52b062219ab10f611e9135af60ed3052ca55a15afb5196320749978ad2c75b83843ce743534adc1ca196208b50c1e3250e52ad6688882f492730e25ba1d2c1ce22fb20e2e4838831ae9628df6734fd8c2e67a509071f6222fb39dfe322850703adc55e2df79a5d0e52ad143a5c3d82c3)
(br 129
(packet 8 8 14 0x1590cf3128e5bd3458e632f066cde92525632c71d5b81573136d1da6f30f30fa47ade7a2fc31cfb2f1934d9889727b8923e22d4a8510e2dcfa2d2a50bce4c45a956e7da3d36324c45b9a6464b4a9f313ed1e22172a6883536df3108f5ccb4dbc6397faeade8f1908b518d356ca59a1f466e244293d98cbc2c9650afb2de63e58ca3a661950a8d98d3434c55d3e631154ac423d1f9f895cf4a39a7319794727a52e522ca58c6445cc68ed37985c95e98cf409dc66aaad9493b9eaa622a725e1618ed7d471e68885ba0e63631e628f2b8c8fb88cfd6a32c4fd312b51a4fe3b890c39f94998cbc5e68e2ae7e58e634d25e29421d86ada485390ec336c4552cf)
(packet 8 9 14 0x12fa594b41e52c308b7996508b83ca58651c5a69b1910e5555f2965ac408baaab62256d3d9d854d9483d6c2baf38c9192331d0a965bccd77923220f294455355022cdb47888a6aa44fb35973158b4c156cbbb93f252c15b8d314966adf122baafade864f425cb76588d55ad43ce7ac18894905b4fd6ecd08543b4c9e863ca6b60cdb8cc45b9632e43db358f4999834e52cd8fe24988b4d2458e9331998578d343b3653070b78fd0c30c61a342beba2358ed38f80ab3eabebb49010d4a57b2d1e0fab1abd573d5ac45621f2c109892e3e47d569db4c2b6d342860dfc42a3e7634e3f89262297494c66615ead095aa692d318669b345590e1872b66895b0d7ac194c1cc3855af430d83319ed0c6189f1868d6982e34955c7c4c447ceda60e6d355cf56a0ace37031f0c394af4558b9618c315e618f26d2b50f3d60c454f0f)))
(br 174
(br 129
(br 96
(packet 7 6 10 0x4ac7bc9453853bcd7235c55a9ea73d26646a222163dd1a750f79bd964a1ef370eacd0c79596f9b87bcdef359a686b94f53085cddaf2511af39ec649387d867a1e8f190bcd1eb29dcac51cf6224fd3b2764edaf5927e9d93bacaf49ba764dc5b9ef3b46b1e4a2aca728e9b8ab29cf628e2466ec546b1de729)
(packet 8 8 12 0x4bc2c677610b15b8b147879b1daf2524a5c84791a34ca38cbc1e64fb4d2168fc958e51ec31d0692c50a4cc3fda73dc48ff1633728e7f9279bbcc7f8ff8eade9a11f3d27e31e671d14b9ea16acb5e4b1914aa48d74bc25d73656784dceca48a4bed3b6ba3c64ae5ee2a6d7162ab15667ae67b11052ac69a18e31cceb1b085894daccac6385c98e9b33cbe3e2c71f2568f94f99b1c3ce66ff9283aadca39479b91d5bac423cc71af0b18f3358c9632051d06b163abc22d6e27e63d8428f6d33d2562f30f79f8890b785b166e28420d628514e9912ba5bdd8e564acaf63deee87a4c9652cd))
(br 135
(packet 8 8 10 0x5cd249dcf4579011495891f2db3572cb26a3153566812eb15cc7d3da482967629d1ad30b609b69d2562cd94bcc42eb22bd5256461c7c85986196a958b1d9a152a1c7c62e3a2b2ab4694747c85a3eab5491f35d9ac7a4853abca4b4c69a342bd2a34cf746d64a3947558a5d1d8f1311a798f3c78c311e61cac8f9ae9b438a7abc5795963cd616cd94c945883bc7c5ca9d1a0529ee3eb118630d1aa76389e9ec4488746b0dee2b3431624ee3e2ac7b91f58ced8e224f75cd245c89b15b28daeaba9cf56b11)
(packet 8 7 12 0x2524ce32f31ff2f2aa4655594a03110b0aacb14ede609ea3d5611f3db0c059631e22b5222629352e40b546ae59616b619dbcc94c4602c10f31976180a6a0aab2e8f2f8c82c55f011961628b63bce52cd1259999207b63c44292c788b4e761862528b51c464e4ecb716e69888b4e4e52434e972513b14afb43a4f116ba3c14ed388ae56a2dc136a547b4c23d7a8084db3df60bdb399c0d6b55eb4e96d7051af4d67dc9c13725999334457207392a242e6968d2867dc9e022f4446526d04699df63ee4ea325e1421851a679fb1daec360826e7f4d08fc669ac105c98e998ccbc63a522d289163296988fa970161c959af7)))
(br 180
(br 102
(packet 8 7 12 0x4cc31e661f661596b19785beaacba6c6451d6558834ecb4765cc479857ac5964d54314f1a75558bccb62b76508b61c1c63bcc2be86aa94315569d8562cb43ca49d907a4a1642c32da61976319653b4d0ab119662858d8e0ec798869ac4cb28e4ad3b43c1e521a68929f490c52c6921867932e02c729e21d8653e6652d4f858af2c40b24c6f6c3539157a4c4306634f65ca64b0f0af548cba98a7cedfe53419747a6ac63207963bcc2665eb0ac4538b16385b98eb179ccc978cb35cc792c2e6251c9f8b1a386396e5b28eb198bccaa862eef3157c79ade63c69e266367a58b7d84a5a9e7f2594c0c495a6494b7266fb20e117079994b2974394b0d5e41c2c2d347cd434e0f29202296c309b23e96d394c957a2c4a5cbc58a920614dd2d8e2574b94c9606f7)
(br 90
(packet 8 6 12 0x99cd48cd34588acd9c58c65e6203337f8cb15f01b0cf44b8d70a735c9da642d462bca31112f4d6d31ae93827d1130d2c8897b2769d851e1373b16e6bcfc5b847a1da74b638a34c469cec64abd72f70b0d1e561aef79286088d538a5bfd623fe4b3d1591feb709aa5538f335c32e7aff67863d1c79c9c63b5d634d8c879cf43ccb746863992b73cd633b0ad4f64a27ab12e67ed7a494733cbec4435e962de834cd7b251479e8c70c711f97b6bdc31e5747a5cbe6303)
(br 129
(packet 7 9 11 0x28f2b1ae7bc945649da969a494528a567ab4236b24ed4b4d308c32dea714eb99ec645868e2ac52e166d1e733448ab2958a494a9897a4a3d44c2ca582065e92d4d0649666cf5e8a74bca399b51d6fa5d867b31083678d727f2b27635ca73dcf4a3931a593d2aa9e9b58a8d7996d053a66b3190a79388d29e77550bea9d7b31888a735caaccd3f0aad96762fabd98d2e4b29)
(packet 8 7 12 0xbd157550b92ade73d29a534429f33d9da9c2467a53622c50a5698b710652d5a2b64ec3578c300b74ba1b0e52ad030e4b3f63d362201b67b01b0a3c3ec61dbe7e11f3ba586b0a361bee4f295ebdc14b98b0e22569439e9295e857adc2777da1ae498a5230d961af2928f31888f3051a3d865cb2e7a8d26a1439ec05562ac26325a58f4852628395e4594af512494157439da9450c7b61879cf479ca67640430cab1868534ca622ad1860de42d4b0de6747b0e52112c355af54e2622a652f307ca9686ab29650d56af0ab948a546c458b0f))))
(packet 7 8 12 0x63d355252d6f310c798919060b0ceb318f9199f8306634d232b2c9666a70c7b0823c8316db19e69ac7549724954d999254fc9b98f6324a9f9b547125b3cce92b115b0d399d54aab1e62524b2cc4163b8cc666b14060e2034b4fc9895f51d33a4ac64b0f1615266a5b430d8eb19893126abd13754e66c38385b826ceb036390b99cc69a292b5058c0cc337206234b161b1e4af7)))))))
(br 124
(br 138
(br 105
(br 101
(packet 8 7 11 0x870ff43af44d93ecd10e2648ea8c668a35ca5d7a6b10e2c301358214faa52f43e93d52abe8a0f236af45e843aae02b57f93905aa942d6724f6c2bda2a3c14ab50b943859b1ccec21febd9cd9d9a890d6214fa5e90f08710f17368855ed544d88521d4a2ad421395587543ad4faafa2826f393ead45153e1ad0ebd7f8af07552a2c9ba5e4de222d6727d8e8a31373da642ba6c7f8266579b9f6aa9f09fb486b0d64066755b0828b33519945153eff9ca1d9ab1)
(br 136
(packet 8 7 11 0x28cab3ece49e89bd26d218f4796a942942f537374282c4faab1361ad56a551d8c2d4a335a969b85591b3e9014e89d2367d52d74a5835a8d5627e36bda4c9c5596f528c13145289f24ea5aed24fa1424fdb4a58c54fc9430e1e3153f494e8afe2c7bb14315ef6114758d54a58aad2d3f25177adb0621c9f2e45ca6def495e89ca742bd3ec50af5e9e4529391e57b559ed14579461ae56d5f373d84debe4deb6a360d7e2ab5b28a7b4ae5e21e2bd8a9d0a35297b5509d5e9e67b1d)
(br 141
(packet 7 6 11 0x8ed15550aac7532bf26e2c67226f554cb340a57fe0c52e035d3e83155e9f16d57c053a264af1554c942bf8e87b294ada7c4deaa9966d243353e00cd47dc6b727a4a7d3a29e11f49adc9c93aae032d133a794928a1ee674f4e8a5ce4526ab450d74f8b854d5bb8c745c65a14bb49ae83019385799c5863a2aa7b66cce6ebd)
(packet 8 7 14 0x13d0cd4ecb4968ab4ea844d89b4e94516aff3395b13b453d866ccca489d9ed151ebd2928e93d1af5b668a2a752d428f713a07b21cfa9d6ba3b4923a5253b13508a39363343da748bb0cd74b18e0f7454387b28e6b61817d3a7b4fd6c3582dad452d8e2975f6ba76b6ab578474de6b0d60f687ad83790e594da749e8adcf55e21e268eaad7aa314a6b860a967a0eb452953a11ea535c28caa9d5085ac0451666a3d2c0db6952cf43d94b2951e404a28a56bd2d469d5786701ed46c74eb5e5a44ca7da4a322644dff812267f8ff3393344cf647946a51422750e028a758a9f518519199ed1cf747d157b2505ca1dae4f88719a9f09f99a5ac107b4fa8c4d835cad2e51ae425cd64cc4dccf5b4dbfc439ee27446496961ec4e939474b69b1378ea8eb62c34595a3d7b2f))))
(br 99
(br 85
(packet 8 7 14 0x13b4312da199632d5e15e59e92ff85a3e43c9d2b45794a2b51f62ade268711d4884e55e7d0c1938c189ab450c758a4442bcaa222a12be3a511ae35d1f3e91f8e8c12973921e6b860d0c52c1dd6e27393e9398e945422727d1393e9398e94485cfc4952244e734b57e453aa321e304fa96853a64918e87d4758a15ea30912bd47914eafc5089cabcfa0faa33696a35c6067f65050cfe727d2aa9c8a147e6f1d568c30fa1f63b1f050cde8b35c184aa87089946727d51a841f4f620c526727d51abd3ab1)
(br 97
(packet 7 7 11 0xb11472df5b51a75431324b4af9cb34297115791158893963332867dc4ca1bdd5a2b4274fb57ce59a8324a304ea22cf74c8a1c4cf71061551622c9c94b4b42ac55a292899f6ad2a72528b1101da1cb63dc58ca48745d0c4d8a2a2d628f1393387d139a289cd16975f2885899c526221166f569ae552441d85b6b71308b1cac6727d43a8d3aa1)
(packet 8 7 12 0x44c1f56acd0f731814d5ecb2269b438a1bec44d371f16aaf0b54d8874b8834cb2d9a8911f6688333428e8b41c4c509331d51b14889114e95e2842de27390a117a6650c578a18ed27071b0af8ec45163ec6b93215a4e9950f111493e91b2523dd0f135691335c4e4fa834ea147dabc6ba3a4a4d7113b2a1d5a1f6631ae35eda4bc89ce4fa22e8a874ea85462727d3fc4e58357c743fd421fe8b8dab43ed460ba3aa0d32cd65ac4508578da2215f1b668a4d1e2653c8da269704499d6e0ce853a91f2243aa150eb51ae3ec8e985124bd1b11e613aa85362246f25c93a36236ad4ba1422444c74f6af5190110f2d0873288dbed7e5ab349b9331d23a116ad948cd2b50eb1116438609f68a57426d42ad7f85f8186c37158cde3a061b0bec4490e5aabc5856a2453742eab1b669d596a5)))
(br 102
(packet 8 7 11 0x2fc5791b0892896226636af45adc5e8b15696323f130c157bed6e47c4baf65e3ec19c897d8995faf42dd6a15ab77dabe369b13e58d2d5b87b27c1c5123ee3eb73483ec6c4aa9c2765e14e7b1f636bf5e89f0892c502b706b40ad49c881224e65fc6d5ea30a343a5243cb64ae3e28c5393b0f5e84f53abd033a055a12a815b92b47abcb4816d5f13a98f74acbda29e41322dcb62de8a51d8d5efb9cb0c16d0e3ee8a2956a2d49912e5aa1d72264b59c8c110f6328e2dc5ca1d6a10e5ba3e72af0b0ae4d621c4ca7c4792b24572b744a5e9658c2e6d28b112970659b88b11eaf2c68ab1ce42656e5188f57857a1d6a294750b94f88f5ba252f619982f43cac51f4507b5cd0e1e05e99eb66f2aa9f0bfaa88951945272b54793f1713611eb5578b929e24532fb45adc8b89f3a8b086ba9886b729e9f44a5e36cb)
(br 96
(packet 8 7 13 0x9f1570f1574549c0e6245469d558ab52a8410e24636ab1021f556a352abc4f887a944e8f750af42767afb4d8319ecaf13a3149d7da7d46d709ba291335a5a2bc89a6c4f89f106af518b528e026b23e43d56a75291f0ba8d89742889a72ab8f8ab35e227d629131fe44dee6b1135a90f55946a75eadc2ad6a7f8ab1562b53e435144e4ad57bfceacb15624eab5e85094387ab45599585af4ea13e22d1e83048a851606750d24b6ce48fadf4387a1c1f50e1af431ae05f5b4399542a34e8ab12755af48790f5e88f0875eaad5e4cd61859d4478a2c3d0643d56a714622c5ea5b0f41843cf6870faa355a767a2bc2f68a5194387a9c175422845b69343878bd0a73d8539ec87a4a85469d8982bc4e9539ec44a5d0e1e8315a2b4ca49c5ea8c5ed14e607548a9c50e1e32a1c488a7a29ec1f4f615b3d96d4391692a34ea85eec3)
(packet 8 6 13 0x2ae26b70b9bcb2c65a3a0a7b2ab6ab89ce4558ab16755c74b1d1597110810815bc96260f6af1139289f14337c9e36bd04fd7d5e2045768e8fd0c5ece626b7272d75182b502a29ec0a13ece5021f44f8f6a113d28622c5a2adc22d7e1436914291091898913d8a5c4e1f3916f8983ea1e48a1d4343569432d3490875094920ca1c3cf74588a748595b49426e8a3164abd5f84388758ab403d5ece68a35a16732042394588835ed25507b229492ea464a28f0b17a2f45114e4df224543d6e729d50a8d86f7)))))
(br 102
(br 150
(br 78
(packet 7 6 11 0x8f95b350bf51835d2ac1236af69a7c2d30f5688708343885c3e6a43d0aad095256838795b51abe722b420c9aa3cf64d4d335abe0ec3061d0cc29319ece61e1a78583887d0c69c1c4c60e4c442d073d878a9b0c41e02d3c2ce52a43c69b0b0720e41da6c1a2af44055e08f698a35f8bf4be7abd129a490f8dabd3212f9eb4c698d38dabca4b0d0a12e21e6741d8621c83a3da6bd038a0d861370f69a1582a5)
(packet 8 7 13 0x187070a383b4ca7832d4b4915f6593e147635ed560e16ad3939772675f17d99d3d6f1b2722932983a3628ab7286252c383a368530bdc1438dadd2a1a463b2c42d0f2f202f329256cb1d26031b529290f728b4913e5b87a17434bc524e285c1c4f91b47d0b2e2715b824a0c292698d4de419c54b9d428b908385a148793185842cd3850bf6393702a519615f357b84a56e8306b2bd46bf85925322169912987af416f0b16f4315e5bd6e362dc43d5e5bca6ca951464f8d34ccd432d0b8d91f17b0b5bad67289))
(br 162
(packet 8 8 13 0x4a55e2757a8bce42732989a32c1252047af6735b69933129a492945d6d870708b44d6230f0769bcc45cb7ada762dd9652c628d394d6c9e84eca58f3b09ea7e62cbc4869ca430e529d92c999310d32629d94e750a7b2c6554e2cb8389d9962dccb98cf6864f4ada97331a73b0c12567961899883ccd1e9d69af43d9361ec1eeb6a3699472ab2b61abc3793631cb61e469a8ce2cb9cc3c28d8e4f8f35b89f0fb13963d26bf1d5793910f4e5625396c3cd0a1e669a1562272d35ea765218a9f31c638455b9e67d09bb1c5c45da73b13e4dcaca629d4b88d5baf42ddf645cbd1fe21f073dac49ba7da6af0d34fb2e671b0bd4bc5383da3d7b07699430798795eb712957919adc1d86f7)
(br 154
(packet 8 6 11 0x12f227272764e93b32e870f252556161d49f0479e58eb16590f9dc6c2cf59838c332cf38f8cb858b1d24b18ea58d5426e9f658bf18e519374fb2d330b8d91b12b83b4c31e1e83b0def8115e3cc315e70793834e76c50c395a7665c1c9d9974387da43dc3156a2d487b1692236c557b4c85b2d3e2870f13320e4ce1ea73c90f8fa14cb12934c7a1830f13a9913347e1f5f3cabd861470f2361ed4621ea36b98606b93e7d99d25a6852921fe94b4e0e4a44083ea74a2d32d546af1fe5560e87b2d6339)
(packet 8 8 11 0x13313a94a33270d33149d948cb196854c6870f25e44c6997b2f14669bce4e2fccb1734387da49baca618bd698af046d6e531393843a6c3cb0c4ed4cbe88d62aab2987ce4a18c30b6b1292286b1aaa658e5644dd6355292095578b75ecdeab018d92f17af311f4e8c5c493b32e870f057996c74de665640b13cd255ec516e4ed37b0d56031bae8a330c6baf42370f1468d5ea9d1f13b650af2f54e2f4cb58ad457b16731d))))
(br 150
(packet 8 9 13 0x49c2ae7693ad45184f64f391af254891b236af222b94289523a49e36bd24e49eceab5ab4c03538d94b3c9435d2a855e84dadcbf093aaece196acce63e2b610f67a19655668f114e6170f010d0e8fa58bd11e51aaeced35aa24244a580897a86156b5adc045265f3342d8e13da287b50d2a26cab51b0c4e63ec71319c90b5fad61e16d87a364e4ad939c2c3e0e4f483c960245d074bc97c6c15f4b83c9666bd149494c212747911bcd2c12327358a355d9e02b569a74b79ae2862761e1be4ea317e24439afc88a72615185145164a9135afc8884968a8751a853ac32729295b2e60e27c3d911a2a6c41d726120e40546147074468a6b42851c950f1459e94592c4413948d6e4e3dc1d3ad35e8b70631729f24ebd3088dcc56ea30bd21e0e20ea592849e0292945326628713a9f88b4d6af7)
(br 90
(packet 8 7 10 0x7bb4c43d56c70ab639072933969a1c4eda6ff0458a3559f61e34c4eaae0e146b11469f0a3304faab8dabcaeab250c658ae97aaf69cee0214b55b1e162971310b0c29b9889fadf4731e275d13a2369f51823d4a9593c5289b23d1a5ea15a7457bc9427eb12861574953d660232e6613326f0130d7499ce48d8f34bec21593ec062241c62c468a525599cc9da63144ce3644d5a5244d8cb558cb51c7e235d19616228d3b31ac8af277471571f89ce61f1d)
(br 96
(packet 8 7 12 0x8985b87752d142ad5f39878d70a569d141a68d2be8b0f8896935c6b8d75190f0b7a1e731369a7c1a73b8d90f4e89d2761a69f8d9e68da2885bdc9bc6ebaa520e4ec5fbfcaf8d85b6267d5143e8a54ea8a8187aae6ac51a62ad7e18aab18b4557880aadfe29419dae0ced750af45e9ae2bc5e98626a31116b9110f73b528898478f7376ba7c478d7308a51227714a871ae6f4ea6d7ad30c71694388751a75421ec43a6c21c3d8f6521ad0b3989121d3aa15eb0def25)
(br 156
(packet 8 7 13 0x2c4167a4c7d3b3513bacc945156211f15f6d3eaad3a2b656e26ab8e8b1146ab8db1435c2627b87d1c8d86bcf61f334e81ad230120f3392889a4e870a350b0c43e7a9d8566caa35091310f3d88aac147130a355c3e7a43c478f6c38eaf4618815583ea1d1e3d87b27c3caf421e4e2846b9aeb6ab51abc21c7b57a7a21e88cf66221f3d1179eabcb28a387c4e8a8562b4c2458e18f1335ca309128e1642daec350899b4c698a5b0d3b4514630c27586a35094b41c51c4da6915e863a1d5d4f46b8d7468a39ecc42863611a5edbc7d69888cf4bd15f4b61d146b82d9928724a1eca3a29256baf5a61355160e11164abcf60b6531427b568a11430b51a1c8893d42a642864abd61a758af7)
(packet 7 7 11 0xaf38b4c28ce634d1ebd0af998f343c7987187aad8a236af20e888accce4abd20e41de688849e773d10b070859ec461e3cc4bebb331278ed6e36c56988da8c28e26d3296c310f528bd4f827e4a28cc988a1c4957aa569887c1c3246542828a7d46324f71161b15ee9d)))))))
(br 138
(br 127
(packet 8 8 14 0x2b414db0ccd5e0a93ac7421ca49d6c2b145adc458485f6ad1217dadd5ec30adad4b8c9d1e2deb5058ad6e327458b549ca1a822974d908895aa9410f617d88b4656ab157b2c2ad3a1869da68ab15ecb0bf7d93332c99abe434d52949465331964aa5eb55eb045b8b7236bf5291b58816e534582c6868b1168dd6c9f8b19c845ac6876f2b8b129b5b52666fb16e16e8d8beb6ab578c316e50d621ee96ab8f89917e2fe3aab25e2865aa2e4e1415f9eca09415aa2ede50455c7e96a5149458a9b885aa2c9d43841a753223a9d55ac596c70c7a59255781972135a3e9919649e431d5587b1538fc943351d57c6c2d66a31c4fb341f536b5a08cd4d42d4faab9cb2d6225d370cb669251874d9e93d36da421c3aa4a674d89b2734b4788ea5c8b95b6ba7e373324a496322c4cd9cad57ad3)
(br 103
(packet 8 8 12 0x29d570303ea8d56444a1a5f2d56b1c12e5842965a8545cbd6a15b21222b5608b524222d62fb63ae4b68b57d97212f4f8d89b1368f097c4636a323626d1e46d476d7b851ad49b936106f76184da3c444fb1b51a943496abd60b5c296224445fd2d860a55685b96c4556116b914a56d845ac4412eb5069a4a8d1ebd65c9c28d2f25e28e7ea5aa91b146ad3c92f292b0a44bc862d9cb6a396858d8488aacc49616267b1b2221af3f27f3d8dd241d49eaad1e25d96b95a8aaa94b528612b6788cfc45a0640e5f1b08b7d95629aab5191b97cb58f1d)
(br 97
(packet 8 9 12 0x335474d15a669399a939149b1d3e9aaf2969389d66b2c139a9b34518a369d3e9a34c92a72cda0af45492d528a9304558f762a8ec621cab28e51e5aa314e2aa9d439570f21e4f58b52d46af156274ab14353d2e1ec10aba5b1e9e0b0ae69652d572d2b65f95b296d34c8a3d2d568b09d54e970f93c44888b75f9564445ba8f615782b55e32d3a7524ea192124229ea703a6d259a53457c84ab638a394726ea3b7cf5a71d)
(packet 8 8 13 0x568ad7db1c54946106a543d822252d1568d826e07370b19ea5f1bb19f56ad70fba382c6c7491495888b27a9b3c9d43c8950ea799eaad6a116b509686155a254aa312d2e48fabdf62a445abd569525b2f63c744f9395a8a3146d30a366ac4b78a4b4ed34fa68d31498d9a646cb91a73951b344959a494b7c6ca3855b2d12172cb46cd76969d3c0d649438cba1891123493363727a082e562608b15a56a1ac4b85894a895aa6c4db4cabb1b5c29627e367d10eb9698a4b04a0ae59652cb916a5cac557271725a89909758946b969c7622bd))))
(br 102
(br 142
(packet 8 10 13 0x585190f32dec2584af2c22beaa9d388aadbc4eadf3d92d6479aa73f11aa688d13f81bceaa0f3aadecbdac6c232c1968da6adc9e9559f825e668f5ebceb2122b70bd9f85ea4451bcce355a4c6c2e6aa2e2cb17ac3a18b7b4caab2ca4af5e631cbd2dc0a0b1ceab7a688d92b0c2c58e16b6731e926249da83615cbce060c76586596b59858525ae63c0de6b1266586aa10346d34f3acadcb0925ac8b5a4af6375d14179811b614aaf5722f40bd6bdeeb618ad324f1b31f06f3a4cb45788d0a34a903236b946846c0ceab7a680cb4d5bbec9e8a4a969acb7f822e0e578a36119619e064b55e29ede2bdfe2258f4d6185557e6932c4a94d44865a27124ed333a88d11a96a54469ff5534adc31e0627eaa3fc31d97615aac414363b2eb205bd7e366ba4a95e721)
(br 150
(packet 7 7 12 0x12909796d36bd13328c875b8a918e31d6f4d5281cd6f5315f391464d8cb28d0eb95ed8c1af4d292b78d941103b298a8d9488dac74912e2dc41cd6bfb286b2eebf3d821c6951b044eb2cbbafc486eeb746ca54a283391a6528cb0e28d5aa249ca74127519a499830a6d6a89a4c6d7af3)
(br 146
(packet 8 8 11 0xa33155ebf0a35fadc8790b30e06196c30f78f91b65ade7243c2fd3acb05f51c0c53829eb303b491b2b3032fade528d23610379c6d1a11a43e2ec316a8dbceb20af94820e172909d94b2d870f18e32c37a8e522a4a9d342cf33acca56e79c0ed2a51360854f94ed31a6af22e9492985b2e3613acb15e32d3953e530b879690a35ba346b93709d46dc6b21334ea369a8708bacca42d536948518db4d09ea6cf359c0863d2ed2f381ac43fc9db886bc3cff94ab228c47dc559b1899cdcaa91b1b21e8d9e6890b5ae91baaab319c094323c51828d1ac10a39babe17032b211e23ec689a994f52d5f29f4106bd969f0b94c3ed234caa8a72da4546869abe824ccbda345891b63acc6c858304dac334ccbacc3e72bd)
(br 94
(packet 7 9 11 0x50cf32b22e3194a6aa505495656b1b10a2d6921ff558c8468a33eeab1b04792e2fc399829799d5636f3ace044b894c9cbec3e861730b9784a61703a6ac369035d1b33b18d7236b243eca25f6321f65065a364f29083288715382b36f99c6cd6951336586d097a5ec634d17accce362364cd9759879d6aa43c6597d8d91b79d656b39)
(packet 8 8 12 0xa18ff8dadc93972f317214d3cd6f034a881add6b6910f85921504ea43ca69e7034689dc0c57c6eaa272af2422bc87a3672752063050310b87b2ceb5561ca4878f3428f3061c3c25dff215babc5064e2a53987b2c8d933798d30b741c2d5e21e8dac70b2ca59642ff65a16aa1468713665c6c47847c0e36f311b459a62dd5e23d96ff5aac43fc11e693fe3749a68a69e70343c40de71bac94d0a7d34acca6070b0b0abd96ff196f3b48798cbb094f3ce3646c8d91b11bb09a56e85041addf6af11621c8ca0d5ecb7fd34106cbaa87fd3479d956914e196857fd54a253d61028b2ca49a4d6c101aafcb7358f32dcb28546ca642a5)))))
(br 150
(br 142
(br 105
(packet 5 6 6 0x1962e4b2bd0b51725f5e9ac27de661b14548a951d322d5e614f2fc1c5de9e554c5afc6d9321)
(packet 8 8 13 0xab53cc91520a5adde4a9a68cf08b528a3bdd6e932f18a264526c25255a69488a1dbcad5a89d03cab4d215a794cb3c4e8f2c94b80ba77529a426d9ec90339dd4a0eea54e98a9954c841461567dd1d8ecf1722e522bd4a82755620ebf64dbd1b14922522222a6d9d3ac717e524c9d560e5541375fa4c863631c31ef35523e25cd618e90e06ab499794125ec7216a3888c7149518cb63d9c18f5fc28bf1eef32f11ba4c869aa95291b03da7642c90f251d220b3a6522a30b7488b740851b3c97bcd3279a4b1c5597908b51dc511528ad1567b648910519ae0f6729230c2459f1b31ef32f30a31c63c6d8da48978918db3ef3214caa58a524bd2925cb3c518a493bb0b3e0e2dc5ba82c72aaa0d86236702959f492894946c1ad965256f6164c8418ecfa78bcc46aab08f314acfa4cbd6b03))
(br 94
(packet 8 7 12 0x4f428d9f27094cf424cbd36d71259e849d86a31225252952cf53a22339196c90d75592a5fa256b0f0d72fc3d9ad3649d464890b14f88b0d3a2749e855d9e4b6913233e22224abb29233913b49d9e294529ac93a76cfaaca5822cf41097659572711b9eb5c33e4e0a9c467a9b6bce41e6d7a5a5ec95ac0c2760e41c46daeb524e87a589389d2ee6b6bc6e7a2cb614f4ad81ae834f9eb5de616a530cbaac9c27e7649d6a0875cc9cb50d7b6b14875b0d75a87da589b1369d2d57e56d474724a2ad6a2b6aad2c61aee2d50f67939ae22d323613ed38888793a5ac4413e9b1ee22d39d82d6b71114b35922c323617d1b88a8e4ef7)
(br 98
(packet 8 8 14 0x46da6c9152252691567946863bccb70f2ab14b40de64a59ea34c8ab1218db4d92d70af3c852e22c907734d469954b0c24365648ab0a355c4456e0ed361833cab478cf21d46a90b23c8ab0f23cccf60a8cd28d07955843caa8719ef71e487a43655494133c8d90a3ed0f1151a644be42c96bdb424e1ed32d379893a6493b3c67b0e6a17e5bbcc468a38185fc0c46a8e4ecf24e69b0e529112e12ed72d311093a8e9633e43298d94b1e727638a6b3c4ed9efb08b93b0dee1874f15279cec1cd8e14f3d847b1f222767b4ada5531107b1214c8f6ab54888a427b4eb243cd115188dd264e20f659dca606a5)
(packet 8 8 12 0x64abd1f3b1562ad4a22455c0de60d746b4c7bb3e6a2dc93833e369f0a99eaac79a35ae7d15e4acf7129612c33b0a18dacf2eda552a513e40d4a0b0cbe9f036584aa170355ae62233cd30ab3eab42ada62ac5065e52e225844ba831135a1e06cb19632ccf5c883ae6ca34d3e21c819e469bdc7b9ae833b1e627d56254cb05c95d5679a08889f48391165956b969c9c40d6e79879c0c40c52c6d3643d5689a081ad1e27def1107d52d571b11b485361f556f369b5d92b5))))
(br 142
(br 144
(packet 8 7 13 0xb53142d5e73b0f61ce5628e56e6f7b5590718a9db2636af13a152b10ab3bb256acb0a322caad8caacfd4a2b49faf2991632375d4cd558a1365d192ad5a85adbc64986ad039d6ca1c2d320734cdbd57070755b9925549fd25531b18a18aad14a64a74c255452b25534d5789d155549352937d116264fa028c7a772ca6703554ea942e962b565b1cae8c9a68fbb28468a91f6c764d34a6cf4325ae31c8d98ecf7dd245355e5c8979558f6520e8d832d3ab1b1e5e12f8d9b4266b24cd929da6d554a31d0718f2f0a3678b7d3e771b6282374954b3c46d6ec909ebcd564ed3d8d9c433ca22374964ab49e858b5e9209dd3e361e465d1eb2912e59e46c55b2c978aba3a76b764d856b03)
(packet 7 8 12 0x15658b148889fa76c58db4c52457c45622b458c46b20cbacbcc28d56acc445e865aa56219349acc6da6232bd15e0fb49888c992ac4a08464b946e249d9736179864d84b7cfc248c70b757aac9d8af55d84f341888af31d3b4fe4b6727ea78917982ceaf589e463a8e59e7f65888f392d6606b5))
(br 146
(br 156
(packet 7 7 11 0x81ad43fd5b351fe2747fab481a6a1416bc0d62b52adb440d3240d1a2828d5a894c0c52e1681a1cf710b52d41819ef635e8a0af42f5a633e074b19ef79d9fe911a61569d23e296cf81a3433d1a13a33d1a5b0cf519b4275e67958ad469887b4cf34e88f5a90f1e703182255e6d33dd22bd6b88bd2c6051e658c18f8478f57b0f11a4e8715ec0d8759)
(packet 8 8 12 0x23d86ad081a3d9e2dcff62a344ed0f55823cda8d8189db3c619466956a942769606da59cda635c51aac7fb4e3628759252d78796526e0d20d63d44d64dac3091294da11b35c66c6d781af450d3d141a5b5c6485b71662dbeb231454b5cf7a0cee362f45eb245588daa8b14447bb3d1ea50a5a089b08f28eb2b13c89dd648d90741b6826e36a510b9b879d3ca7d6636b19e8d326e566369b12ac95eb5e06b527648862b4c62c3cf75688db3c94bfc7f8a1d2d0361ab434d2a5184cece5ec4decf7dacb0c565221224ca56fad781852eb2c312961b4deebd60881d6481b248c9114696219335b68bd4884f62264c3ca7c6c638bd9e8bd9b851ac4f22c4b764c0eb2d71629ebfd6b5d))
(packet 7 7 11 0x879e63dd8219f2719e79b5c2bd3a275eec39c8c329442ac430e0ec91a619eab60cee4243cf31eec113b8b843b2d5b15999c5ece4ec93d9c2975594860b0edf5942e1e0ca0a346a052252d3ac37bce57b35)))))))))))
end OMA.W315FirstRed
open OMA.W315FirstRed
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro r h108 hp hmid ex0 ex1 ex2 h3 h15
  refine closed_to 119 (by decide) [104, 145] [106] (by decide) (r_init := rr) (b_init := bb) ?_ ?_ closedNew r h108 hp hmid ?_ ?_ h3 h15
  · dsimp only [Bit]; decide +kernel
  · dsimp only [Bit]; decide +kernel
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl
    · exact ex1
    · exact ex2
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl
    · exact ex0

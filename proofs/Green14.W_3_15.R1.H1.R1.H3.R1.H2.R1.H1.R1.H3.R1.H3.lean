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

def rr : Nat := 0x2000000000000000000002000800100000000000000000000000000
def bb : Nat := 0x20022000007ff400000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem closedNew : ClosedState 218 (rr,bb) :=
(br 120
(br 101
(br 138
(br 94
(packet 8 6 12 0x9ea4cce83a0c59e625845cc168e5344767a9d49cdc4391d0594da0e12b9897d0e93126618f50b23aae50f474eafc6189f187470a161a4e6e42547109b3bec988ad49931a3cdd0e2633713e30e8e27deabf8386727cab10919d8627b1d9a827c4784b0d2737aba8c5b93d23af5419354158630c187354f99d46186187319bcd428cce1cc19ce69d4785cd3c5f89891d46c33fd1cb7a1c3c27dea7f8b4a54abbfc4a8b1cf5fe67a384bdfe8383856c247d89b0d29141891123432124dcce7a951370504f6c6ff0911bc25072f5baec518a115a5b25e2466a9b25e4be8e1fc43a466aa361893283470b5a689ba4cac5196e5fca5ea26b2f09b3f89351ab44991e97aec50e6a55cbf0e73749cae12f7)
(br 124
(packet 6 6 9 0x1f42cb439689aa7cb79ec243de124beba25eff17709a6ad45b8b73989f28eaf0afab9ee4ce8e7f6189f12a50e52b717618737518a343a4c5d8af15e9fb59d6124a45dcbdfead)
(packet 8 8 12 0x4dd5556adc21ebf3dd3a212f756b0c33d2a22484aac28e12cf5a82ed9e2af434cc84b1d6e176cf1095d95eb79ea54618ab2dec62dc51d869d99afceb1d04d95eb7a085d95e570555d95eb78e8b7504518579ee75618af5bd350a146534f75db3c43cf75487f28ef70eb3d5790f24d46c33e83dcfe0b67f57b0c5792b1d1762427357bfd5a05dae66a7fb3c24251d1d5e1734728e66107477b85fcdc9eabc17d5e2627f49bdcea51c15c5f4f4fa313315a6873587b0d3a991ee8e8bb1bd7228c51cbaaf1093ab1d562664cd769b13363ae4113438eabd6e284870c78491d2133557aac2be3a5349ba7b1d84add6a146b924c1373315f438e94312abb176930c79994253529a19d612b70af3a851a1c993f82a536f710f3fa8cde106579d56e0daf7050c266ea349b0d5b05)))
(br 122
(packet 8 8 13 0x27a676189ea87355eb04073a1a3def3129a40c63ab664dee5e19f67051b3ecef7202ad843a44a367dbe862ac678a1b366f6f25e2bca39bc0c2be56192af9ba86f79c81ad1ab7176bd02659ac3578ab5185ba34578b766a669a8915630d5e0c351d566f0702fa0c4ed0d760cf431ef3751b3eae41c1ee7f61aa44e59e4acc954cdc17b4d98887146c383818707aaa8d9ebf99ca46390526ea3ab93d9c851ce61e2a42a56f2d152af06716ab78282fb0d4689a68bd1473917b0f0b75a8b716e4f5d889878b0aad8e2dca68a387c149caf4cf6302f68f6387815d33610bf0be774caf666255379ca742de86161b3cce6e15682c0c828955baec22556c7a3cb6621bc9c85187341d0eaebb04e837a8ccf570735aade870302b2a333a0eae9bccd9f1d)
(br 130
(br 142
(packet 7 6 10 0x1092ac5190958e870f1476385dd5ca1c0c9b856b3613335b93711b6b2ac5d937287336684cef2355aadd134d0a94689958481a9ea38a3d366616e898799ec616381d1c668a3d8cde990c78fa869bd8463937618bb172c75b82656e8d66d365b312ce2de062cf630a92d56f4d9989b94381aa4a1aec28d6a0baa96199c2e5525dadeaecf)
(packet 8 7 12 0x15641cfa1567f56857ade9b2126a30451983339485baa451ab64225683aa433899cac37c3e52c113d60899b06524ce4224c24e0e7d96ab6b2c326a2dc60b0c568735b8619fc5fa1d8333949072de42113352c2a3a6b1f0a326aaf4489911f4d9415c87312dbc96532895bc86c61471f26a908871559aa6450a86c194b0c9091f9693394adeb2cd19229f2b6093d1535dd065a159a3cb4a185ba6e9ab529e25ebb18f2ba689f2ed724ad868d1594c84fa242265a995bb36421ee2ad1a618b766c861f31047b06ae2f45a99a2873d60d5e6a1936125e44d24b29925bd0ca4cc4b396e256ba17687adec626f530a36782b4cea309f51abdf271abcf63e14699d3c3dd4659c60afcaacde674302dd5e95146bd15630cfe186a34985590249a8e7aad7c88f0ad37b0cab608a367d5e5309))
(br 142
(packet 8 8 12 0x50cd6aeaf15e1ce1e126c72bd2ab7087cf6724850f084a833d38d5c179abd0e4217187d0e7b3955ad4668ab89d99b357a2fc4e8932356ecd3a836adc5b44d9038489b57cf56eb544d343a84cd8c4ca556e10f0b9a6ccd7e10f5bd8c9f094cce9a9ca759a7525a087cf68f394ea557a2f4612723356e751722f69a2acbd9ca744ce9a4e43ba7556895acc49aa0619c5bd5c23c835bd9d764dd46286b7013d23435bc0cb38a6c266f3313313aab073a1a12b78188316e7fa557651d5d6acf)
(br 102
(br 154
(packet 7 7 9 0x2668717658e6620c96a8d12992324990f21ebb999d48790f10f9484c9f53ac112d4ca154628c1132940a7422652a105b94a5a9084acfaf987a655ec320e50d470ef630ee94a5b575d848a8430543297b9071075fca6660b6d5e52233574fb061ebd)
(packet 8 7 12 0x30457c869a991122bd832903fcc14cca55e752422bc4869b314c87515ebaa2487cc652b71ee8790f57820eae5da664e61f554f88c849d5e52ad132af0879d55a4651f57a7c2af297b894a261eb742939133572af3328e266af0f1261ef338c85d95f5743e52b74abe4849034cd0a464518a394a0582049d8e67551ee87ca42dc87a7ca34291f147294ac25f220c5bc245b899aec0d331659cc3e62bd16e5e8ad4a5f2095d368e994a45ca5253507106894cadc16343a4d5a2655e28cb1abd3e023a4526c7262f75bbe42de064adee2628cd1c43a4d46bd4293306f51a642bdf213d99be53255d5994adc9c8bb7c89d8c93994af52b2d))
(packet 7 7 11 0xa38c8f71078cccc4a4ff0f619fe9890f3dcbb15751847a74a3272a17b85d8a17ba74a394b3c518a17b87ba677d948aba6c1fccea314628d1ef787b06120c94e82fd1d47030c98187cd1d4626ea9ce53695093518326ce9d0bf49a8eca3045d83dade52f94a833d472f050a759ef726e30687299ac265abd))))))
(br 131
(br 122
(br 138
(packet 7 7 10 0x16ea32eb47085122b7bca64518930dab7548c3257693e95514627d720a3419b5536115e2dd4628d3e2fe6695d254b4d1335f896a94b751813b6d5fccd0606395f4d89b0e561874d0a6da557a1833ecf4d0a33dd9e5d2ca65772916a2fc60b0dee0bf2ad232957894a842fa94b717e97965988932964714acf2deaa9125e17e5f99a7d462274914fa5ccc4ccb1d054651e97311ee5591341ca576bd)
(br 148
(packet 8 8 12 0x2ad6d2ab430abad937578ab16eaccdedec71356192b5d8c90812659a51b0c518c789aad5f57064a0d53958a6c4e9e186af9b98d5c5690b726ebd24d945794617a64d5c936da1bdc28e92ad9ee2b33915561decb9bde6e146156a3618ab89b1c64bde8615e51b0c31d5633cc95d857afb6d26abb06f80976a361d0eaf2d0a795cb7419870bd5d8bb29a855bda42fd5e7fb1c2bd6e5358f53498af2ec9c91617f49da5766d1054e482caf0e116f73366ec761cfc638f714a8b202a325a159b5a2e56696189c8a945b0c3369e4b449a771a3fc66b0c518c366e1e6abb418bd28c45946830a35e859cd6a361c0461b243e8ff67aed7f33)
(packet 8 8 11 0x62a672b27e2ec890c7aca969a2ec5d93fad899296ae892662aca551b168227228d774d15652d46156bb63d056e1575049998f5961cacb094b5b9672de8252c5089f3ede42dd1a4fb16b2bb82848abc55b1c1deae2cf574c84c8c27d11ac5acaed932d03985b70e7355aec156735d8992f43059e5ee3602a39a8bb30ca48a0b0c28d7f63276aa176cf0bbb7b0c18667828a35fd8e9b3109f5d8c351887146c34e8bb30d8335998898bf49986af16e52541555220bfb1ccd574fa8c526ae17f63a38a313561a84bf998830c989aac077b8c4d221dd46b7a5aee5b17)))
(br 150
(br 137
(packet 8 8 11 0x3249fa2c5bd7f3314b0bda185eb1697395ba8c31431e57059f9575183fab42f58b3920a6298ec9a5aac536f620d39272a37b893106af0c59cd0eae2bc2bd7e43282ac8c7b88c59c862d64a0d6e568b9f8a32568b08b5285692b52a2d0a8399b0c3349496150ecb5728211ca1b2d2d7a29b7f29a5694b5ba6452c962dc3fa0546bd8a93355c33499a7f5952d6e8d14b5b8ab55d26bd0fa5942aecaabab37938b258a29ab3ccc99d0c324b7b083b96eab63cfc1223ea4ca1b24c34184f9ec24c8e7f1dc9597d57570c6976b217c41a6592334176e264c9a915bd2e0abb)
(br 152
(packet 8 6 12 0x13e532fd1cb751af40e733157432662ae8e8d5d8bb18e21d7f3309f5fd8d262b34b2c74717743165a3af5470518e1fcb1864d0c95d8ce6c74994b05bd2ce73309f17a2fc44add0a8399a97630bdb194b4cc27c675ed8cbe2df4b1324650af75bd1d46a516e107335e8bb2148c841d1d76bd1671136399a961cc5d8df2620c3ba241dd12c5bcadd46cd165565222644aeb3059093f1434fe0a910ab82c85760a3d962a91286a3c85ee1157bac7472725dd0d4622a9b96395c14a1a6ecd6395953543126334ac8d305458a3d0d46bf22a3054a4145359a29a5bd8e0a8b42a0e66c3)
(packet 8 9 11 0x5798f2b06fbc9844cca49f81f546694f8c79593f0a4de5432b5da34378ab1770aba4d5ef32b5d8519bd26ad1764dc27cd2a505dd841c6c29f34a3546294498a32acad469e42355ac9908b8a73372675594b14998915e947082c84e74b10590a0d6e5544ec645daf42be96534b2d554313943121979718bd2cb2d1ef2b7519394847c8a506f51a769b196191704ad55769f0c5a5a6613259418414b2830919494b34b1546b728e122ad9494715e835d8a31475508d9aa853a1bc40ce4579e40c2a3a68e26962b0eb2cd)))
(br 138
(br 94
(packet 7 6 9 0x8709db2c4c27c9d24586f7252899134988f61abc17c4faad8629a20d83334a6262ce14ac15ba0c61a8e466c6bf2ab4b98a8c266cf41867a540fa83b4cbdfe46420e674114b99d2428eaf2989882882ccd9e51a0c3e87dba9822c6c134d2e62bb)
(packet 8 8 12 0xaf15e4c656a5033c83aba958613e5dbfd2631445bfd5f3527e28e26146a561828c8334b0d0a2571309f28d4ac357c14948b6c4e0a17f190b789c156a44c3393f20d1631ca320eaec308b63a8422ca36188b31dfe930ab20e424ae2627c9bd4dfe09f30bfc63946c33eabd4b4d256156c34ac6195e4ad0a811869591699b6861d3d2b085a7d544c8c31872b4292b2655f6d948c30a3618ff15f293ea046195e187215ca6408345c84a361845946c3498909867557a969a9d15e524a4851a1c5b94b8d948a5a6a8422ca4bdca39488390abd862dd432524bd298cd344a55f411864a54e282c33e895c1455ca44ce0a08599d96528350d26262bc90d5cb912157a94498af4cd0461857adc524eac330ca5fead))
(br 130
(packet 8 6 13 0x19b350c19a99a2fc58d475318b555266333176a38c59594727f4d29259d7b6d998c128e60afc2cf475da934b0a3db692117472fea3aeecb3f98c4c63957668b4d3c59eff5910a2b4acdd442db5222eaad11b3163d24304ad63d5d8613f42d242dd822f576cd1765257f130c9a78334adc6a86b22b4a7a5e2ab31cca16920a560a0eaec399ca451857a643a8a322caf8082beaaa962d3428d26143575269a8d2b64fca1a7ea155ab4458f7a69572ad461074d13217480a969aab57d3d865341865651a5d2ca85b68b917f4292bbea269b4998828ec656499cbc2953231434d0eb36316b13359b2cfd420a141cfcb1852a0eaf4357b0d9b21)
(packet 8 7 13 0x13b21176242c712139aacbb94bfc5789d266bf26614339aba8e52112a510a8d02254aafba90b4d11224c0b339aca851a64a7642c3020d76914cc99a8d8652c97879a5aec5fca5fe4a421d474b98af45797a1464cd062ae1ecea8394af576173a1ca48cbdc0dec50bb418df4315f559495528e9d8cd5c4e89dab8452dac716d5dd5e533f17a10b5514f57159abc65073314628cbb294176839fa65422ecbf00e27534d554a8357c8586cd)))))
(br 91
(br 166
(br 142
(br 90
(packet 8 6 13 0x7514269020527819e905127579bc241269b3a8a740d160a3ab82f7033d99c262a22c931564592624d42690a123d760eb034583d6b255613431566b499cc1a5424e4566cf3d468aca3355103accf4ea9b9f9b445884a8ca9468a32423d5468d2867aa2cd2cf0694588f146830d28b6780a9a1cc6068b11e2bd064850345d54eaa51ea3d54a4cc40e6731bc96d0d626681bccf6124f426ccef506b9e9d41ae7a56c498ab89824ef259518f55e1f6af66a067289)
(br 82
(packet 7 7 9 0x44907310699993181a2c9988b1167523e06a9226416121560ee7541855d0d124390abc1cd124dd1e20b3726ea14d8679127725a89bd47dabd164c53f40c98a7e818ad116750ea89a1c851355b1cab884957bcd1e5a42455eab2d9988b2122065d4c881a2cd2836788498f2d15b96d5c559377d8ab58e86af0bfa1c0d12a3)
(packet 8 7 12 0x1032c8369d58e2245d9b536990751039e9b4166828961aa409926cb58eb9176131b7aecda27f37157136389bce498839a2686225579bcb546f5103117653a9652b33d8282be262072104dca4bb65369d4459362bca1aee5b053d847b1c999139faae4854244e5abb18e90abe2aad1098a93327e6d1e6261248a9e513578af1379cbd4848af25a9b09a9ec25021029b4cc5546bd094ab5024e412526b906d4d8bb468af5c8338af24a24459b5333d2864e42cca4f6ad099c0d32126ad27e4cd3f81a64da40c2da4cf7553a92d081d0cf7090930651d5268d3dae4267033a898c0c26731819d4da990a349851d0d5e0772bc81cc6c6354ca260acd)))
(br 138
(packet 8 7 13 0x13d08f619424dd5e554daa515ebd2c2f50af26749528a527f2f060a95473389839db53d2daf92ca5a6324b482cce92a513351af6125243de132f7a87aad42154a58c4b66f6f1099692fb1d5deaa3129146f55e8bd12121ad4484eaa52eabeaa83133112a3528690f9b6967524f984ad451bd4429464b5ee44c212833490aa3ab8225473757a94ba2d496abc499064250aa35ea7c4bdf2448508a139c242861297be56a1069b3fc1b532f502da6c4ce7a8f40844d373327d43095eaec7c881948a10f742c4c89a42af5289307542b1c9689990abd724cc4de67490816392957d5c2bd261ee2ea04795dcb612ad)
(br 150
(packet 8 7 13 0x4255e2e5092273151a14578830d70151a9451849be55a2629f2724cca3809ac202bd15b293d8aade5297ca4c075328942899ab41a48c929aac26026b109a392980a254acd133ac828eaf09a48bb163a3a8cb1cce625645c889668296b261c6cc64214699a2457ab44253114252e629b4688907746de59abb89c1428d4a052a8caaca66f59668a5061d1c529121136141ccd46266c35dc5e622b26910acd14aad2620da8d3495e4a59abb19a98ce626c51762bc4151abbab8c5153ab957b1a7c4ca96bb518f718a0a3aba253339142145124c8a318a6d46aee2606666f7bb7a8c51d5ca598530b7319a5bd46839bce431b492cf4346aec66861a958e40d5b55c26462a96ab370bea26df4351c0652f5)
(packet 8 8 12 0x15e612f40e70336a6436893101b3aab579492911236a664365146596622729927e98d5632203032035713f80a7365137a59092beaf559488d1128186daaa664285034c657ab50cd90846c8429d9b3f0cd90ab4126cd56d5489ab22bc55caf40a4d9b3994b14285764fe8e52e6229333267318b9032933f2b2214a4a8caf52851a14af5cd3c4fd1211303a1b349985de6c4296336d56924bca1a5ebb013eee6f2ac5498a615128352d1e073190c149c8538895dcc62e25f030996685b57867a6498af42398aa551d2c4c48bd0c4c99b55a586d286cd046b167a26687879faec4d93715263cbc59e5e59e6ea384826d9b0326e236d25b14a66b1e7f0117bab8aba7850b1ca5a8e5e31ca318a8b07a508cd44abe6e296176a762cf46399b379fce652f5))))
(br 151
(br 130
(packet 8 6 14 0x297612874114a2b6a5c7cae97996d0d13211297b866da5152973751d3c28e5a183410936390151cb63e4fc2b6a3ab8c79fc05550c7968c74067f6794bd4028d834bbcc7ca1851d2c6394626d77798fd7451a6e28e8761055df3478fd265a2674f94840ed35d0915d8bb33e071f146498abde42eca3619682da44bf5ec567b091290b19299fa0d4b4daec8aa8d7a04da0e2b6322b3f9e84fe434717a47ec20c7a5c7eea0514493321b2d8cb184cc8529a5a7f5566cc45257627ec708350c2867741cfebabbbf89ec54459315dcfc27f652935da0cce8f13)
(br 150
(packet 8 6 11 0x22ea1d049c851c7d1210a5dc66f2f90914a54a24c52a645d94a2958b171199fa72aaca59b59051c5d8a648272a38fc5c56a7b157c89e89ed9673570c59cd749cd665226c57653031494daec5d6ae4e6ba2936714b5d27b637c85da6d8bb2a8d7b0927e56ca1ccc32532639432f5773fbf860d5c5ecfe731319e31c4dd3ea5ac880a9422d821135723e1f51a6451c5e8214775177639572f33951d6c296ef5509ba8d4a136c7649030c352b1c5560630eaea380d9e52f5)
(packet 8 8 11 0x11f4cbe42cb095d84dd465dc263e2aa958caf415d39aeaae55d0a40cb4cfca1c0539b2903aaca42ec4397aa3848438a35ec26261ff03106bb0acb344e59b879fab412339aba8e52c50a35ea2e14689af467889d957b3d8493929703103ae84e50ea3a5b1d17988bd1873d13d848a1b3445cf67f010cda5d54a593f6693f2b6a39ece652f518a94929509ea10aa33e67a4f449d052912630f7f94d955a24c89a6e26cc54dc53e96316c6bf4889e95558e96672c6aad5d06a31094c6964f43c93f5862684a44596c613f2ecc5429b41aed7b15)))
(br 156
(br 142
(packet 8 7 12 0x43caf0af1f6933a86f4ca54518abc4c2bca3559ad2af50a1abe7a147632260eb4353c7aaf55ad42ed7a176bd9e866d0c669265209295176bd7a8a195e66c3c2b495a1b1cea3d45aab33d0bd47d9a908bd176ab8997d20640cbb38c7cbf8abbed0e7b6536937132af2b71f04deca9313649c7cea9509315f434a8639ac36a6626f50d655ad5133f0bd668155225f0992fa8c5388fdd62e264a31ed7acd4a827f0f3d05f4ca8dea17a61049409d421f4f55a256b3107926d461593692263a54358832f492a37a8ab10946a8c819030de834aa456acf)
(br 122
(packet 7 7 10 0x9f8a34fe832d27e2022275728d1299968a0ab2126bb9ea544fe5b1364941262334a594b67c2493655ec7c31d5e2970367849b34a1cf67e19aaf0638c7abc4c55a8ef32d1362876d518a35d4a1db52a1ac215465f9e87b8b6a35eb3c52d763dcad943b8ada95968addd4264bda1db49ba3e64e8765669032065f0b8ddea6939ecfc9329)
(packet 8 8 12 0x1331f2ca8c823613658faf4a1a3e27e950a5e3e868fc4eca53eaa11f7cabc55586a1d2c52ecb3f7fca42ae7e5e8cd049abdf25942f4abb2be493098f848cc642286af122093abbe55f130669cc48824eae8344abe7e12aaf2f5f30994b142455e23ecf51851b045d83592546f94a852d2abb28e62126af28c4893151a56263e52918e4c9464a5311295c492f949824a6512852261acb28b693578f95d84097abb488fb4fd29638204995db0494be48b8a19336524a2546956688bb3433d22c919ebd19219f095e9258b2d)))
(br 161
(br 150
(br 142
(packet 8 7 10 0x157518ab638c79fa945ea0a17b654c85e95b659f828d2abd2c25c499d967f053d8b92bc2455ead0e610d5ebd8aa4c426ca94929368b0c14668993260b65988898af4aab44ad562abb10352837a45760a5bcc0d4659422d4a12abb17a52a8c9779b1854c1451af41577790946a539b3cb1aae8f8a3153052522bd56951462b6a382b34bc95d22b418288318e55ef34155851d5c55ef36594a96ea15eb3d04518d2cf0cd818a5505469091522aaf156254a0a9492a3abc16c228c50546f514657a54908950774599d8e0ce4d0ca156c7b68f546a5262498a0de431d1620d464d52837ddd414ab353289)
(packet 8 8 11 0xb0c4c2262644d7b7127a8abe45e866d8ca4c55f2147630a324d5c5d4998a37bdb6631517598c860b47063aeca30af122a35e8489260aab8485caf4558b0a4433aee0a2444aaed7b098a8418a384898de4b0c260abb0b0c267e4ccb0a673f98b26276520a29657d6c245562ec52a4533157a862912a32ecb28c7bad1e621122b689b8971998932b6997bd9c1478fa58bfaee2b5789d046793f1129fd6c33d4757808a5aa851c045197d61d5cbab1c2459f77b38518c8cfd5f572f36713f80901202bbd9eea4cc63aaf0160d9456856b35f20519ceeec552d561230ead852e66c1b8d9c8a992146cd0a9a0eff155dd5e2729))
(br 142
(br 159
(packet 7 7 10 0x2ac548754161267a7b71187ab85ae06ab21103b2881a94cd20a7aa065dba9775b4448c7a9d742275219ac7c4d9533310a98bbdd6af8729e53eaf7d9e8af4cc5f94f55857d3c5fb35037d30a55f1337b2ca42ad8e15ab5132c749893242bbab8997a8cd2c639c15572cab5818a514a4f5635ab3c1e556ad19e5954a99c08bb0bed9d0536a4c30d8f5740e6759)
(packet 8 8 11 0xb555d5c04351abe830f159878818c7242af28eaf29bba949480e6a594c0e422f45d9465ed8c7fa2e66cf1052f4226ea26482a26c6f5878414e69913365998b0ccc266cf5d161099b3d74e78714a294e659467d9c63bfebb750ee418b0c170e56416acfbe8831d4a3a260b21b384496a5648b528c710ce6ab87d8e07312c62522561305998ad212b5ab8ad2c298d8c82a53095085d5561a55243d3331095ba8bbabca5ea03cccec29493384aec4c847126b93c96184a8d7a2ad374a55f15))
(br 138
(packet 7 7 11 0xcf41448d05210f54ccc4429f282cf4a49498289504345a4e820af29627419082be2681057a062691424a493f55c99beecb7f1fe416135594ab42134722651cbb84d96922ee822ca4f09520cba266de67107470c15587929d470f02060b093990920a1465d4182ec252b8948aee6210613341d9612050d2deef542484ccf1abb1fe57d5652bd)
(br 130
(packet 8 6 12 0x5b4aeab252c60a7ef52c627eafb0c249f8c14fd417a84aa8c5eb0428df29fd8612499ec7c292b2d1e660ab5fd77659f98717a526db47112226faa48c328249b1c3ca4cce2f312928199e292524dac3133b6a3ecd9f95921e51c4cd8d9b0398c84a4901245ea0a53e55ac37b8c98194b1eaa5da49fc844fdea5658689d5d7617148c4c28d0af5109aba4c5d8519774b14b5dcfdea84af45292118253eab4b519552135749b34848bb177577c857dfd4aad2494922684af44267ead10a40d4a17ac1518912aa85265262cb3f56b366729)
(packet 8 6 11 0x59576bd10f28c5da1f655ec7c4cc847f810709abd4c922243aab50a2b45f90b6952ca090980d5eca52eab290a35e8ab2f559146acbe63e908518cf48857d3eab4b29ec3a4229ebbb4842a46e33f1124fd7515ec15d81228366cfd5a4247cd3eab5794b1427ebcaf5599ea621ff693dd090e60735eb3f1a2f4b8cf592146af33eab4b15e2fed215f3dc396d2f4565273db89575a42a7759ee1c2f4924cdc576334c3db461ed33d80cfe52f5)))))
(packet 7 7 10 0x43d19042547498accc8085dc566610fb182358aa37cc242e68e7a851c3f07058fcf45d8a0c4c4dd9ab6c3c4fd33a7c060a3149fb358d09b6698b0f0cdb3c067b2919a524cd51841a54c31ea44d1f82844e828d08d84c158aa34f88331c94b0c4263e18b3794a8e0209b828c534c4c23489146958f844c1451ca58acd0834a95982bd5772d)))))
(br 96
(br 97
(br 122
(packet 8 7 13 0x1351354cd654320a14382da66b570b9cbd7a4ac55e56a1cf60a27a4ea64276b281067536aea596c4c0eb4d5290f33458c26451a971b5999d3662286a30519015ecde9a634274bd51c06874b2e6b388323ec619a89b4c3c52cb7d36923348f11f6358428d124eda6873317a6694317a6348f4ed261229484932bd03f975469d80d5e6a1063e8bb2672b30971504b1cad134d07d5d89f13ea5a49490da14a7d3fd66575796c5c174fe50d4d17487875537127da092d1460a184d8549a3a574d5293112fa095443e8243ca3d96638912f9894710250cce9b0908fa68294eb4126f4d9994b98d257b15)
(br 130
(packet 8 7 11 0x42450e565e65f4128655e273d10f43cc4214a194884ca55a23c9894355e52a114b2575794c0ed66f10650c962ca994b4a1ca5421d463a3caba841bd1e3fcb55a4a4b293355e52a125613395c5cc227ca126e6fabcb51b5921e3a8284c3570a1ab90b29b683a9815661255e52a11124054394cb51a0bb155a48a841cf50a4f51b09262ada9e2342344c8cf468e6db4fabca57b3518e28c53d067f5e92b819634065a133a7c052b0c7b08b0cd49584d9bedb2933a84959294aeb28fab84de12ad07f4c9312e4c240c55e67793a89fb1e2b2b4069a22a84cd443e2b410a5abcfe2b31787dcc203174566a053db4e72b40653570a0a535733cb686a5)
(br 138
(packet 8 7 12 0x4c44c62ebb143ab84caa42d85d419fe660a72dd5e1e8521e10f0f0faa37ca84849fe28644edb094089d1468f11e51a8421c9e9d50a21c949d54343085288286af13252f73a83c9d437949409fc51abc439133aa868e267137fd35f2ad1334594d14d50cacad6393314e2be8e7f25e1574d9583f9755ac78986b2bc19f352af2918f5d3ea85ee07f8b9943e87d2b4feaf51a9444e9615a7d7b84c9f48fbd9130fa29f3d33879479fe664f42b5030905d3f9635d9f43e914a55188bd2c56bdc1e54e478a715a5b27a4f51e833fccc4f6630f081338fe58c19ec74747887568a7acb3187a8e8651c16d4ebb0a72d841974ce22e8351cff33098d1e96a39789ec4c20497bff02691463f906284a356a944f81d54e9da183fcf4a34788350c244d94628d5e4ad35092a4a94fe28c97883529fe260fead19ebb7f9f6aebd)
(packet 8 8 14 0x2b43fd1c3f8999fe262b41fd3e0fe9f9b91c0a3d94728f8499cab51a949ca622d24041d55681a48d450c50cd3014c69a276d211b0120692658487ba74978757b89eaec29cce10a9f84bdcb75709cd2def33131aea5a11e438e53a0fa84d9e020fb0152a8e3229699a1c5dbdc0faa5426020bf4b5da8e522971916b28cfb4f2321feee1029b28445cfea384d5c293098bd0e1f350ad4e8449bd4e2535705b40895d5e527f25655e530f0d7654284c9fd652524e8196528322ead3fa965a27a2533da1a9c3f97650c5b51cb452946438164fe850d68d15787a0d3e0ea872647b93150e1e85132790ce4a6868353af44dcb65192d4a686af17a0a744e162e11a9d8c85da65312724b686146990554189942a9eaf6d94a866acd))))
(br 103
(packet 8 7 16 0x8a9cd0322a10355cac27cba25b1746aee0a11f4b51b050fe1fc5da0666106bb51af5364cc1071734a8c31e7e3dd0626e6653431d570581cad4b3110315640d473994843a8443845e97337b8f75d880d2ca54a4204ca419361065d3992908db3c04fb1751af66a10e9b2ec2ae7321ece15741c054aa32722ae50a8e6a11610f4b51c0451d5d4ac59689bcb47c97b33097a0dee10e9d1a441af547631577ba672b102508a5a8cf75eaee2a26b1547c4f5ee45c46af4abc7d476310214d98c5d1abb2e653e0627b0314241a6eaf2b82c24296bb5e8958abfc52905558735d93912d4f60aab8184fcf5350a584a6a2ae9faccb40cf579ace54608951d341ef2b28cbba6ccc4bd4613aa3ab8bd29e4045e8eb8da1aee96177494ae67350abd8d46159a6a65772d8b85dcc57110228481848ff4c899d252b52d362af5)
(br 85
(packet 7 7 12 0x41a1d5e7b296a3103959054c43e93b3587d0c7aa26096a8e1315023ec71513af551a26bd1ea23c98a8e5a25b2b07f96c4eae5042f5eb350f5b1cc687058b8ff1fe40af450cabbd60a7311f82ae54ebb12da1a3e8981f48da19d49abd456c55fe25a51c4c4b44dc4d5a44d3511a6b95d5e0ac7)
(packet 8 7 14 0xa112d23e4f4a189a360a0739abfc1035789abd8a464af0b64f62625b1751c7d9abb1362bd467f93514956c5482cb4136a14155b131295690145536ff63a942333526af515f4710f3d51ef728652c87d0d4225457d0c4c9093352a4b9a847abd02a73d80fb2940a54336ae3343fc268f2d0165a3a0d2b338492f7f841a9c419fe271513d43e2a43ca6c5e62f52ae2848fb192f3d4cd9996325ea1d5ee61eb5714e57d0e1f352b8a314609891e967f89847bece74711e117a596ce643c2134b3994d473527252d339a9314bc2d9f7338abfd3ebd))))
(br 151
(br 81
(br 97
(packet 8 7 11 0x4b5ea990a5d8e2f35203291264f53e52e030510a23d8a296bb19b018293928226e9394c05eb4d1296283948490a266a27dea2d64a6975529a536436382cc440480cd44088180ca5ea2346291b3582806794c05ea811092489d1c85b40532284a5a13014089d296bb213018ccd57acf22e45d9a13b195e93119a4a51755828bd0bd8cd8c8c8cdacd565a18b5913a96af44866209d9aaf633632968c9572af05908f519e19b4b8bd665b554f9092ab29286ac9553ec94a0a6f499594247daab293f83b8714fc258b2d56842693172121029d8caf452c94af69f0526626b4b2f94b13b7d0bbd2eeb4d94bd48c8244eebd179a6ca6120c7b391c536cf557acb602a522e0a79ad7a67a385696b0c5a697b7b7bd1e6e4c417d4094a9d948266529d5ed3c8ca634708b99f1e4c43d687170fd8e9715)
(packet 8 7 13 0x2b4a58aad2ca1d8e5abf066d8cabc4d769f26e26e6780a8e115a790989d1e661dc911fd2629eb19dd1707c94a914e9330fb638a99d3e1f54f0b6cd44c44df69309da794b14e8384853a0e267b5daf45548fd8e0a26b4b5e88b40c8fd8d4a4a427b635ec542f67a52577051294b58b5914f13d5ed8e2a14b536622f51f9ed8e0a810b53149ec550a58c62ce5424f498c5c45e96abd3c27c59cce81a7a44358f609c2dbdc41a9d029b1024f6ea875ecd48f845eaebd17b2d80a961210e8d20227d1552ad458e2e117a5c04fe13a8112ccebf0ce52d0e8a91782833d9433d5d390870f65f4ed5652524989019ca2b652969c9432927a4a6aa4a50980df5023dc4197c21d069b5285553b179aaf5eacf))
(br 76
(br 93
(packet 7 6 10 0x24c3dd261f542ad081b0d1a234c325ac989c14206552064999ed246427d431510553817ccf05b4cc58627c8a95c4da9e260950f2a72d85f41c55febd2261ec9695c418f6a70b689a7d7a4148188352e0b311219a9132073182a2586cd)
(packet 8 7 13 0x2f43d4a7b353617a9d498f51eac928f33458ff067d5666f5262262bd4fe56cd20b2181afc498bf106f71ee7d5281927f3eab41067740e9a96a960a3dc26277a684069a7d968f70f9fc4fcd620c949f5ef5717e4b54a22d298accdea1ef352aa24cea2f5317b8a6ae52d45c54949292c91525b592b6b292dacca4fe3deae565352ca16b41b3eab2999bd53a2f419cf753882ab4a79f9b41dc8299d163dc4ae06670f59a8f57f9fd4e8910658c50c0cce2851640c22cce833fa959ac309899d862624b49895c4e9a96861a855a052a9b736184b516a549c4e0a26c4b526bf04c4ce89538499126752b0d9ac7))
(packet 7 8 11 0x4dd42415929b0931dcfa22a5720a774884889149be43e5227b848f9109122f99ec55febb0c5948c92f65a29264c4c499612ea53098283f830d3442ca4a2cd1559490944d8f0552850d3409345d96fe152a12bb093a847a854b29129509095295727a4f6c70949c14282759eaf62ac3)))
(br 86
(br 161
(br 97
(packet 8 7 13 0x4a49088755e52c50bd252c962cb49c99a56521aac749487ba7a6fac929a494d2db299691d2fe1166f8eca6cb0507f5052607f425271d29a23c938eca4ea14623aa4d9626535657bca5021f621cb6930f763a85321644b6923de5228612a35e89322cadd044790f57847ae546bd0af3e8de49c147f8ff0c211d468bb6ca445845a4c9babcb2146933783aabd8f1d28c544fcbd10a334a362d5e522669ecaca49499f8a33deae2af0949ca60a4f4a6a7a14641af441a4c4097a353fccc899052de49bdefe42547298a80a3a4af68e94c265af91ee156755092d117138e845cba4b1053987f22e50c849667578a0a535718e24d5e3fc7448526099a39deb60de8b3fcb44994d9a2af091173fccc8a915a488b9dcababca41dd560eeabbb8bd07784aae8e3dc309dc94a0a9337cb546a5)
(packet 7 7 10 0x1432915f1d25af928cc9023a862a1cc8992aa5226ff8eaac968a7091899b67e29e2a4a51505b408a124c1b8b629a04e70910595a5ab97c83fc54828958aabc3b8572727c9dd221ed5f1308f7b9465ad4d0f258543153d91513d8288b9fe2a917cc257abb))
(packet 7 10 10 0x2128eaf447447e3b13559134f44b6268eaf57625365242102cd94b14324bd62cb49ec758618a8e862cb48ed1e26bd192c73dcfc2ca24c3aabeaf2961857d6455c7c8495643d650cd408cd49d5d8729628950fb2535561b365af9))
(packet 8 8 12 0x3148f877a38958bb342873562aac9987d17d063d62645c968cda68671e4b58ed1e621c48fb144252b2d7caf49aa3a1378ebd5323d49adde522149b9370fa19d428194a6af525224e82c5a68f51564dd331d113a6a3a4dc9ba4c9698b472faf66226248a14949291232d429299ab345e9370df57949579ab15f2c3022e7b09142252a1a78a4c5e133522e0e71f4d612f9628284429f6973525b312522fa8f96852e92a7c5e6b095e85e9032f4fab58e87b8bd2fa0c338a17b84b6ae8d63d0c274b8bded7370abd0d37033d5d3761a66b31d17626a795e83595b2dd654217b652ae2c74b5edad3524c7deacf)))))))
(br 132
(br 96
(br 130
(br 85
(br 54
(br 163
(packet 6 5 9 0xa1043b7c3c20d8aaf15e4841850e224e72d1881cd46a108725a7318c0c2794d22abeb215e40d2b9eda502b703ad36622d43a9ce4a3cc35b165ac7)
(packet 8 7 12 0x8340c6ec503fcb4e64dc62cb606ad18e1fc56926ee29cc7a9881a46ca22f3d08941cb43f90ebd1f6adbea0432c50b1448696ad34839a84911124893c40de647996873a8c512287a344fce64b4cfa5ab4ba0835191e3904ae068765a2423d03419228d0c21cc4d984d2ad40d6495ac249463d866243d613165a45d031462bceacb9e8aea96470c227d3c7990e2bb3f639265204732ce77d12979833eaf374fe575d1e631e7e1f67f31479dbe6f2d27e29d17ab8f355d63ae9570ff0f54895a9e073dac8639cc53c0c9293f3aa7b631199e9212333d3abce9aa5232030a0eaeaf226c713dab9594a6870395820e96aba8cacd0e1e484a7cc47ccb49693d8cd644fe5a143378c93f90d34528a550ca5e6b7))
(packet 8 7 14 0xc317a29cbd948ea910c7358bb31cf631c26e0663adce68d050e525d568bd25a5eca522196ad3a8b70c79acb45baf431e8e2ec755bc0d1b7511621c40e2a3a9cc2de7a91039c0cea4ac239fe5a10fa5bd43ab2c1d66221cd7039ea94ba21cfb16f030872e96e2de4aa1468cf2ec21d1f032067db2c1d48e13e4721cbaa15685b9cc39a9c2e9967f12da383fa9c39ade86bb5ea0c123150919e9d4418125073d3aa94ba24420d22bb12d5b8b7928870bab7a189ac5c3086b4a4bab71ea257aaf11223d4a1ea2dd16a50a34391555d5e892e88b0c7459cc0d32d39a1d5a22c5b98e4f0a35092d28cc28710e3cd8e7307131c4b5e647d2d519850e26ea5a8f2539e051ac5))
(br 99
(packet 7 6 11 0x137137568910a19aab536cf0ad519864aeba26e0e6a10da6f61cac47c50a6d9e23447cdc509bd86adab9292a4959cc2db294c51b653d4286525858a4a42950ec554cb5e73f226051cdcdb5d92915969590db5d18b2d7980db2539a060a350c96ba8d0874a8379cd4a0d67346cb56f471ae26e50b0d5a14798bec1d4a156867af2ad8acde6612a19e8cab6f24d12f4de3229525569848f8cb15ac3929d4db4d)
(br 92
(packet 7 7 11 0x2334d28f2d19650d873508f4d55a25a10abba69bd865356e3dc96aed3e136f716f0329aa3aed1b8b19e32d3e21c29d16cf5a92d0b3cbefa2dd9b4f1e616e81116f532d3f4d5f847b0c4787535adc3f93d5d8a1cd4b72dcb430d1e33cc3438f3224755bc0d1b3316eaf)
(br 148
(br 91
(packet 7 7 11 0x36a241d522bb2961872dab86b9b4bda1924a1aae43e973311622d4e08545bcc79c0d36206f35192d1225654a1768f4da366626c9e94a4686ba6c5da8d9b03206518a30cf4b5daf50653c6bd2c51d5c518954b5f74357a04819334de56146b3d84a5d96862970318aa1020d8aa39b881b145190352a0e7b57020e0650bce7f671575e95955c4c5e74b41ccefa73)
(br 82
(packet 7 6 9 0x8381d5c9f99b590a31eec39fd84566662fb598184cd9e9b14f99b2dee2bc6f0834db3c1cd4e27ecf2066f33b0eaf2b07bd2d8628c9aa7ac3abc3c33d461964dafc106a367d5cce285030999fe5a81afc4ceb2cb4383999f572862ce739ec0d4ef3)
(packet 8 8 11 0x7f2bc658d75d9461ae83578a317619d4e83bea04a7aae0bb53a0cafbbcd4818ad65a1c53853a0c8f568ea15ad7468af14229d7a23cab8ed5a832ae750a19cd5a43d1e8d066ab496a36b22bca1cb6962b42b65a8d1ca1e6a3dc2daad53cfc55dee2148d2b2ada5dd49b969a188d1439bcb67e3cd0f14346d94a19772da58a70cb878a17bab6ae8315a1fd462251e4c4a5855cd2739eab6fa14450e42730a240d1e206f339d9eb26d37b0c22d42143035387325a8751851a0c438999966aa15e8c33ccbb0874588b619335d86f47a8422c438dea179a8d1a4549f8ce969bc214de5bd068104888f11e8534df4de2148340cf465a5a52e4a4f4b7db6af3515224487398509532d03fcb4e66d348a114692aa51a23f2540d655acf)))
(br 155
(br 64
(packet 7 6 10 0x11623d96a510f7988981a6c9695a28a8c2f455d3651add121969f206b73a823d96f72962af2d8a9e6a367a0c33ea617967d4e7a55d2d1035b96767c96b207f4fb2c4b56a32d2d569e6cf157968f381ade9b332c23d83aa0d3e20d7a1f68314635cfb41a256eaf)
(packet 8 8 14 0x206cb27a0c2835babc33c36add16d71460de8b3a86f44b0c22ac3529fc16d0633d46030ab5168306141abd87351462bd120af3da8c2bceacb5286bbcc8795ecb0896595ea34f865a1ca68a541bdc99a2c798c51b8ad3cd0ea36788f21c8b1354686f529fcb8841946ad67828cba9508b9aab4a53fc5492a6a4d67e4fcb89598cd5c92cce9a4d47d9af4d8a9d447e6237857dc66a2346691b251f61f65d668a33ed1b2daca2586651473d95e50d57286f74f8f72b210eaf3aa959627a5194b4d1465355729a2f2adab9848996889928ade353303f9bc95a7d5b579ed64286af3f9461ee8313eafabcd58611aa3146ab974309254b4de18aa39aab4d717af3678b09618ad1c6688d2265a2af3d25a4ae7b25bed647991211a8f28435e7a40e2a833ad356e73))
(packet 8 7 13 0x28c1ad06af0fe1ae83578bb53841b2d0ebd1362b5461373152cfb999032ec22ea549662a341b3c3a844a6c3f93ecb08343e8e4f88928e9f92aed7a4ac2b63335206a596335d073d2324c62e2ec96a963e45d3199d3421e6640ee658e9725678b70915baec2c74b67a8c968a550abc4b6e64b6962b495b0c29eaf03147a5a8e3e029cad819be7aa3dcc28d2fb18a3a3d2e4a6d0a1a8f6398857cad4b9e8ab87bd5ee73d14a488c317a52dceaf2b2973117a0a230a556e256af09eb3ec6a352cb62a2dc95903b18b3d8e9a58e972f1474792a0ec28f))))))
(br 150
(br 94
(br 85
(packet 6 6 9 0x2dc4796eaf08914a835b94327280d2c5ac3c54e6e2de8f0343cf42a75709f56d2cfe06547aec419fe2e20c659fd0e08339aed6ea32ae5b856a1cb751851add7713)
(br 155
(packet 7 6 10 0x658cb43ad46598632cc342861a1c618a9a0cb7399e83fb0d3316e26b7daba0d9b0f07310f116b8735b843c44b75084f10647b2c21d42c34ec0c6696a2d454c4abed9a8344abc9a84f9cd6a13c5354a5a9cd0630820e9673222a12b6cb30cfe272871064d93943b3c11133a3d354688750b0d3aa3)
(packet 8 7 12 0x2eca516efb0b75a9f627c5b8b2a54190332d0e1fc2bca20e4cabb4a8bb023a0d4acf14a875187f13619cb506721ece8351b3c59ccd2ba2ebb2ce1769b12a255128366add035314a087998a6c0e8e9b226cf099a1e862849f66b2c4460651ca3b361ec30f627d9a28447a0d2abbb789b14226e9629506a308716a5d4db5c16c6781827c1ba1d4a8351b2c284e66b8cf23c6689539a7c7a14223d076713ecd44caebba9a742af398f8859e9534190f05728d2a54c6bd2c578a35dd0d06b77d8a51864ccc343812b799aaedae2ed6f431462f3355dc4d4329)))
(br 82
(packet 8 7 13 0xf311f5599b4d27f2910651887a1c4d63855a1c51832d064c5373733afc2a50e2b2f536b1de611ab91168325232d468f09b26b1d869d0aba190f51899a934725255c5c998b78f73343cdde62ac4550ead152484e6f3638cd1599ba2e94a0c57a2a949e6fb0830baad8a811d066d1e641975eaab619fc81858507174dd4617e87a8c50a1c5090e8b6385958ef3163b4889da6a61cc870da1b4e683116438873e966caab22e142c77987322c81835cace6831162850ef355d644f431e8765286334519b9cde654c818e74380ca56ec517e61879afc47a85362442ad6e83256c310e314834deaef31065ba6e43ccd162fc5a8735588710e7341ade064fd170ad5588baae9b612ae8aca441a024056a53448add575308e54823d2d57398734c4c579cdd462d44d916a10913989b89bec48a561ce7e89848c04ad51aad8ecf)
(br 124
(packet 8 6 12 0x35c3355e7990e4cdaf3719a08ad352acd7db0c8a9155a89ac5432ce6a356aac2e52a4a4ab5691714d8bae45bca59abb10e1cd766b839a8c4dafc8a91f4558e87558bb1464a62afb0515185d292a343a8405091e6e6f2047a9b54650c196865b0de20ca2a143aad869d10e5f96708328a85460a14ea8c1a4a151897946a12ec555a2aeab0838aa849ba142ad0227216536a12ea75ea3cd632fc9b996870839b81075309fb3cdcb69d399532cf4929659d0f378aa8d6acf)
(br 136
(packet 8 7 11 0x13d0a39b90e830ae55d0620d02c3102106439754205d50a0d9e13a8709d32aac53542cf92ab435e6e044d0d0ec7558519b428cceaf14610e51d94da690ae10e349b49e10620cd2ab106a339a356e2732f1574b055cf4da1f5073f1319fdbc18e87798b71062ce83a5a1d473767ad4a585093e8b10e4fa8c5192b63d959e07344a8c4fc51cdeb2a1063a25461b543655b9370a9a24da146893eadc5f98e31d0f35106438518a357adc5ba1cfb65558a5cdc31ce617ec743aac63851d46c7798a59a421c739b957a1db439a8e521477d06945c4c3695330a1c5d8a63588708ea3418fa7355add1ac5)
(packet 7 7 10 0x4dc5193a28d6aab26e146f50b6ad55b0c5357e59d5a27c9d13aab7a8a314b9bde410f151579b9cd47675ab3c2ecb628cd79b87310e43cd2c55584ecdd861ac7d14655ece732145591610e398e44e46143a8546c567a3444df63ed862ad5a0955fadd9a26a870d64aadc2b6c7438ad0e6a31421cd5644c7351cd59e20639a0c398d2bb2868193759ce6a3034a2c289ccfaab5bb151b29)))))
(br 140
(packet 8 7 14 0x23f3719e2accb4796550c9447e6e2068510a51d6a8f26ea19292f25f6326e08381cdf13478ad349894b4be725f44692a2954630c9b14683146a54e92f7f8a3559447f92f2cf532cf4bc28136d7a5ce6de819284dca2a505eef283284d710627a7581ad4142674ea8e6f152ae97880cded325a6af433cab56855abe2a30c66a851a106c319a3a93331e2aa115a58cc7095b3d06f78a8ff66b2c047ab4eaa12ad86af528851f475051a942bceb372ca0c2d4e6a10654384cd0e732c847ace7326675091398af3aaac8788702ed9ce6a32da4f61e91073529d4b283c48e43e89b28c519cd1e13a9b0e61cd46cf1427f93328d1ebb4691311ea35589d55c3353b330bb0aed766c3c2743eb3d4aa34194423d3623d46073338cf9ba8d6a27a8f176af55861d2c23ceaaf0f34959ea312a254aebb41a057b35)
(br 125
(packet 8 7 11 0x1372dc1ee9a79a94958b746af45789d2bc879471f7c833ce73708358d6e9baae22215690a35b8d729ea5ade228d94b1451e7e2d57a1635acf622142a307bb0cba0cf3aa74bd508cf2f53d5ac466258d4713d4f99e3fd3751ccf16ab7a6be429365a184de7b811ae51ad4b18cd28ec2a1a6af6662949c93765a745594a4dc61947114e99489a66226c75586f1ee7f9d43aab5865b8f71ef2b5287bd84b0ccca35ea865315)
(br 135
(br 146
(packet 8 6 12 0x11a66a1c9eaac988a30a59850eab62847a1cab9ec444cca3bea7a66ca49e8a355856a3450885469d4205460eaa156aae6a2744eab4284654e8bb56aae222d33710a17dbbd66722859b5711f46ab223e8d14aa166d2e52c315a558cb1ae35d768d0a1439024a56e6590e6611e7521c2753e13a9f3f9372750e0a68747a342876fa5aad862fb650ce13ac3b78ab30d2c53d96619475d8b2ce67a59427435cb6656197767a5a545c46bd4ec6cd418b4cdc5dd4c1953a1957620c4ea34c29f09d9b822cdcc22e3376694546bd)
(packet 8 7 12 0x111ac8335f23dd7b53b294331e3f3905d285865bd7b310c395ab211f529574e4a523f117ad666e50d1115647c2dd4655b151af916a05ba3e81b2a359abda98852945e8c3b294a79da42157a8d0a788f21e96ab88851adcabab82156e55d5ed210eab0a388add1ac594cf44f887558abaae5255c5d95719af540c5c2e67a668854e84fa759663a942fe9e4450e52d3d7aaade6139ac8832062e9d252468a5aaf2950b35864dc35cf75dd4c3de922874b09ea3e96a3558a1d2450e97699bc5ca98f70cec3a583dedb4f9c8cb2a69eb34a311a4aeda5de7ac3abca57b35))
(br 155
(br 90
(packet 8 7 11 0xa30cfabcbc9fa072b15740c95939acc467a22e8fb3c5b8f72557a89a6bd4a593d9585ea8e2f350a3147c0d2e6a44495cd6d24e47b94735b889f0a318b03be83ac0e7ab729608346add46ab10e28e9620256a8ce6cfac8519cc19f67abab4519732665b54781a5d1c2f536d7a6c949c84bd476d2ae54edb497c9792a749051d5c40eaf2bbccf622296ab96da19cc9f9432e311a58bd1eecfaba0caba8ea39a847946cf14633d1e9f2067b971a5a67472f29e8a32ae8397ce413356e7abd4db5e9b15)
(br 80
(packet 8 7 11 0xa34bdf23dedb3914b0a35ece63e566234d0c3a5a560bd79a8e2e4ac428c739bcc6588761946bd27e4acf3b49461aebdabb36533505bccd3652c3aa5437856d6686f7618aeb0ccdc69590b4df6b3332662b33366d4e5615955b1c5754d419474b29b33a38b69ee316b2f91ee186f7ab8b5bdeba3dc5eb36c22dc5ba36b3299cc94106a33023fef2a5ccc3a529492af2b18651af66a2b4bd1eecf0cf4beba2dc7bb3c7bd4ec32b16e6185bdbd7b399494331d3317a3de73952962f5ef5308b3dd063dd86cf07b9c820d3b3928a8df255c296ab4ac67957394e89f18e7b9d44f9755b6d13994d362315)
(packet 8 6 10 0x4447bbe443a563cca37a8a362b3c62851b14f5b4adc6284cd9e83958f510341b15e640c639ec4cde6cb111338f31b95ea33287bb2d0314692bd441832a0c7b51b16d2a50b79287b22c88a8d8a8d103929037a83ccdac523f039e847c0c47abc6292546ade964ac81a869d1433f9153e888b1d3af515e7992516e79ca606c55f89d0834793abd27a2764a23c818f388a0efac522223d7a5f51f7a8c54e5918a84188352a7406f57acab43faf64a6505bbce522f66a20c4eaf44450e20ce6c592a3546ab)))
(packet 7 8 11 0xff146ab2227f8a355a34438874288750a744399e4054755c9429487949032bd573d16e40c94a8c81bcd4acd1115d8f944488ac77d328f90f9b0d1d431510233c45efa51bcd4a29b2f13a28d4b355c8a19434ec94a3cc556f51e64559e33cd726c999064f8f35f86b8f343a2d9e9db788f10eb709fa0d0e19d17494539ace65ba8ea629b4322a9b7f97d11ea72628a82233998df67a1655ece54792add56b5)))))))
(br 101
(br 138
(br 155
(br 123
(packet 6 5 9 0x51b3ca985ed365afb093129ab9cccf16abdbccac30cb17d855d8658ca45e820eaeb15be529314fb6c454339)
(br 129
(packet 6 7 9 0x2528885ecb69a7d20a414759490515b1155866ca4584b994c156e2fcaba0c3365216b67a69575360a7552d545ce9a55cb6d34abad65f390a9ab882d56532b)
(packet 8 7 12 0x1566f30c1cd6a30c6191eb13793e671620e6334cea16197314341ac55614643156a1a0c5099d3e11ec307361b34ae1532da0c335055a82956acd09f053a9cd6eaf058a6d6a30c7c8a15e95c56a1c19c7e438cd21c4f69a275ead5261867f1069f07fb594a8711d52819d7a73498bd24ca543ad54623a21e0ac30834f8b527a3d33ac4a992925361bc8bcd345ad2b618e87b20c20ccf1716b8288f589a45090620c41a3d6295aaa94a69f6294fb669712e34d8291d0b58ea52cd10653427d5ce6293572e34d08f4ad5487053a82d71d2589e90d068f58add5f330cd3a8569573a957475270555823b4d5ab3497a4450882a1ca647447a9b05399d45081d4ce9b21c8ea0a735aa4d6e24c51abc998368eacd9c8a356a1d62c7)))
(br 125
(packet 6 8 9 0x572ad6310e828b729a9cdbe5a534274b72f6d2bb0b1a7ce652f717218ea518eb723a9a91d94d0ecf33)
(packet 8 7 15 0x103a7cacb28ab5364a18f6f94d0c5d98e5b88bd34b38b7a7ca54b331ee4bd9e31c50d2a2e59abf26614343b1d6eb508ba8eaeab7c8496a6a1a552f08794b34498a9ce54916e1236f43d0cb6f70ae4f4f7b98731ee7f05b4890341a1d3ab507f0f749a8d7245d033dd3abf2ad7a094d0deeaf039adcdec70e631d26474f937817b4381d4d06b50a1a0ec23de223dc8ba8d724765263afc51a5628e2eab52cb49a8f7a9850cd43dd4353ab85b9075799828e9f313fc24e9ac797c64a4896abc52a8e860afab94d99c5ea615752abc1772da1857d5e5753b982a6f795a674f2ce4cd6e28c5295e2f4955dda5ee1bc24caf95bdcb7abd0e5224c52ad42d666136cd2bd6e5b17625ea1aed2b09395d25ee6f2662de3a4f9175dafd7247495895aa56f0305d0e6750b595cd44a4eab7ababd564bc15753a4cad8f05)))
(br 103
(packet 8 7 12 0x2fc4f6aeab0915bab44788f3b88923d6f0510e1cd1e45c2948e4e4ad43cdca98999cccf5751897a3c9794611f0525e08399c96a72db3a1c21d1e47ce64adfe4f4abcad56b781ad4948326668f0379cd36ad82843adc4192b81a3d6a17aa109ab24e68f15a2457e9b015cb69b2d64a2d5ea834e894aa654e732d26694c14286733751bdc09b96e1e2e54e9e10d4f22ea7a0e5628c5260aa7c0c828a6c9505b0d8e5e24a23df6b709d4189d07aa749e8313abf4dc5e66bb)
(br 124
(br 102
(packet 7 6 10 0xbb15e872f49c89328e9a9ebec18f4dbc831ec74d98c149c93182837c14bf5c81635557ad66f1715a4d94f50c21ece9bccc5787f499475741879a9428e863cd43a6cb57f2925a9ea6a147436393d53c5ad365ad3e15e9f26d635511faba5a2d458c5c5567a759cd642265b359b83129b9bd5426d6e52d3c12ab7aace42bcc307d4a9473741d5e530f)
(br 93
(packet 7 6 10 0x9f11799a14b191799cf4a98b7a6cb42c60a122267175ccf59226687cf4a6a86326a72d4abd49296254c478e60792eb1d36b796ad41bc9b8292515594c156ead20a25a95dccfba988795c3de0a7da4c8792541542b7949febd)
(packet 8 7 14 0x50849ce4bf43e5abd129125a6937a4ac50a30c9bd0e1f0503de6e755092b2ab3726e8bb248bccc215722732d0ea21563559bc3dea4dd2b43c52894cdc1468f52d74c220c4fa8d0a12b9ea529bb0c3b93d8baac95852c3d12b739d5c3265a15b570a53a9936f398aacdc5c66e8bd34555299bd5d0b3382abc4944dcdb0511282848a8c79c14e72d5284144de0aab3a9cd5ac724a5689bb1cb39259bcce5a43c4465a895184d8c749934a694da99d60a21c2bc3c1133792857aac1133763892cde668796d648f864cb55e26f259984aaacb787c16de11ea6c145254d829551e74d9bc942b64b352ca4d5132d42887aac3e92b26e55d5689969252ae2aaab8f8af23e3eaad132d39d649b8c796cbc92ac672b5)))
(br 82
(br 99
(packet 8 8 15 0x2ae734cc8290557a6620a416bb778e882c9466a0b1d2ae99ca42bb1d4a824de71d668476c21b64b770e7574ce0a7512999a740eef3929258e8a357892ccd0eb1aacdc0f3bb9c6b21e72d08750ab64a21c9b92f5fd743ceb32d7a8958bfbbaac9bbce3a4748e9d421de68e95ab182d2417e8779895a1d5e1573743c87d75ea5dcbb8acccde73708f3982b4e76355c3e4a4d56343c7daaf778e843c042865255a2433494acb0343847556890b549b34e6f396d0c4164a26f05589050dab1669190e62ad37053088faac96a66bf8088ccdc30cbc0b143c0c3a9ce6e14343c0d6311e54c665e6d16e184c298592cdd0f3379905163aa96796d0d3316eae8f3126626ce0cd49c16f26fab8b599cde3b4d)
(br 87
(packet 8 8 14 0x25b291299b8909ce86c925a21ca1b36d220d37484e72b09ed3e5256c61946a1d74275562ab2966da66f0f0a9ddd0622f4d137aeda4aed0c20a6155b0c861057bb2445d925705359b37448b4d0d4211c0b23333a245de866b41adc4151e0eb4343cb4cdd421174e89d4d143238ef7741b0c20c1dcbb214e81f63a87c844749f054483d1d52aab398cd30c4e88ea1e77aeaad47572562dc4a64305129648b78fcb6865545564b59113695344a48faab7792a9b5d9bc0c257559b93d0f517ecd38d65358b881afc5566e5f94f87b365249416e8366ca60a2dd0522ebf0b7a7bec4a482c94ea4949497b92a0d62334950d3810569a7036b8ecde9b33)
(br 123
(packet 8 7 12 0xb739c3c1ce1ea910f5f88f64a746485eb2526b524a82a9a17b57047a4d9211e9395d843265a55e57539e8496df0f0b0cacb4cc52547c1464aa621ebdb2a9b2da1882a4c2f6d32b105acc3e6e6d2ca10f94d969e326a61929d043cdd6b0317e129a7a6e1ecdb48a3a6ccc4156a1cd3a19c39adc1432594c3d9a4dc325ea3360b6119221d174e95d19b3394d3c64a564cd0521cf7539884a6ba54e6b4f2c64165614f11f5739dce5220b2ba9cf458e0a4141cd932996d0eee2147db369a83)
(packet 8 7 12 0x1334dcdc2dd562ad3a11f3d02aedf35a489e8eeabaca260a7310620c41d3e522aac33cd439b856441ca512b739b344dc499dc875e8aba3c49af50a2250f0abcdd1eb1549171069f09f13e61d566e771259b8b520d7a8714f06558d5419c6f61d0e6f0f186186653788117aa6a0d3f5766a8c0ab4ed5c4dd57253b844c156e01be3b052ae4b575192925247c141e737828b71e7375fd34ce4c52909babcdca110e162875193108939c156e83137418774e813b2141d0d373393751afd9a106bf12f378416ef25559250eb559b9dc448895589bb349bc144189bcf60a7539adc9b896c043a90625705080d4c79cdd132dbb9cc6e2b2a7977a1aac2aeee8309120c79a265b3727a1d6b03))))
(br 68
(br 166
(packet 8 8 11 0x495e68eb341b5eaab04cd3e79c959aa10b897b259985bb3431d9a519cc126b1c0cce3a47cf50b79e824eaf7966c7672b5099ca57605bcf6c64de66b58e8c747c26f331fe9bcf56b1d66bec176146509958618e955bb341776f0e7370cd57c756eb54087b87b8febf24aa199b347b8cd3dc43a6e26c735bc0c72b525e4cdf612a7324d6abb5ecb42fc9b9fe6647c3ee6e4de87335796f19a4dd6a90c0de61f6af0b799a06b520654e665e454d57b8cce6ecd8e80f4b540832a1450cca37b3572b12dd7705)
(packet 8 8 11 0x12d5bc44b12ba96858cd41eeba2c6571187bd46190f9490f2eb3558b344966e4de0627426d0226d6e3cc9ba0e6b4f8789bc0c5f9254d69f0f5a84ea0c96bec3ba530f5daf45d92966929206bd092cce521e7655cb369e176b1a0c4fccea62ac58a14a9cb42161e49576bda4c1430c9f8e9562ac8ea6b37578f52731d1438ea6eb163939256b1222bd7b85cc7412b1d5a97582aac3367a3344dad63a334ab51ac43984d9373fbcc3ba22735a89bbcc9f66af61f5b))
(br 61
(packet 8 7 12 0xa9cb4a9b1c39aec5596229eb15d8ab1935d26621ec9ae9f52d5484dac463aad3af5096a0aa15baf42e60a43c29e9354c156e4144396f0309ccdea624b372de9f330b7a1937136b7a7c3d7a4944961f2918e878f743d073513631e421274f54e670558b345b88f16ea996d061214156f435d83366f191023ce6f0505dc9542bd2e60db3782882d5caf0ff90aed42b70955b89d57aae064a456d0c41686495399bac45faf5ee15f5713e5c907051eebf09cd3deefb17a335ea0cd58c142060a19aaf58d542c59af3929715ac3356eaf8ecde6612a12aad3cc144a8cd7d82dcda9524e0ab10a9c0c4b60b375680db599b82de3b37829d52a10f254eaad8f4d)
(packet 7 8 9 0x17292b342dcab8794d1d487ac49e8ea87aad6b110879cd560f788aa5eac921e12599a73374669a4dc7f25a5b9399bc0c928b7b2c3d6abd079d348f16eab548c921f3725687aad6a1e74d0f3a68b1a9a059a5545aa4b4913792d358f05)))))))
(br 91
(br 99
(br 130
(packet 8 7 12 0x2ae4cd5739ca51d2067c90399aaf251595599e43e660cf39d5c67d866e16933eaf2b26333928c32e6bb0439270320640d4b5db58c35a4cfabcae5f492562c26d559615084ace6ab22693ab84dec3297a895d64b6d5c62d865a1bc9693767dc44758a586caaba48c312bae9be5f3f0a4c852d529f22072d33466d866222b0323258662a32bb3797846956f318aa312658c2aca936d965a66cc497a5a2ab335bd5d9bbe64b471790db252e68ad24968466db6336cc68e306af00e6c6ab5ad248eac218355d262b2d9f8a3dcc26cc3569b65e51e665742862b3320640c3a9ccf61d450ccd038aab4ae8735b6660e7578cbcc1f6b54b462edab8d5e662bc96ccc52450d5d62c3bdc766f4d)
(br 150
(br 98
(packet 7 6 10 0x284ab33cad06d4486d4a8449cc55889399b5421b44990ea110e955ac442267206d2ace743948369ce220a1399b6624e473272284a348ca59e8d129a18a33ed1a5088b10e2223d449cc50cb24562651d0310e73ac9b556a5)
(packet 8 7 13 0x2acf90fb94957150871562ac89a6d425d8ab3c7c8224449a52b4d3e5f6252475129546b343cd42286ab089d35e626ea9953b9d36726d468892ac9c8399b44e4db2946a85f2564badf415567ca5225d1361b44db3e528d1361872936a5592f50cd1434a937aba934d448a1de450ef2cd8a94d67824cda4d0e62a42364273339768906d438e650c21e86f71435569a2b50e9534c56224e44d0724589155b3d9224ccd09b4692f48aec5353621d423dd221369123e7d1cd942acf3398f75d8534a29b66a243dea64be661222b51687a1c55f2b50cd2d443aae021cc3984350a6ca30ad9fa064054689aad9e30c8b051bcc5352a676684da8ca18d27387a343dce64da84398f366899a1d36b502cc84e60f428d2b1d2a86f1cc39abc898393994729b83279dd522264a8f43d8509bc5e5d48aad12a5))
(br 142
(packet 7 6 11 0x12133c2d67e19f2b29b3f3784fe575955c641874da396351e564e452d8e8628caf99bec47c3ce43491117984e6dab1d6557439fc3c9f845a958604d9a51aa55181bd4ac32522d69a9b4a8952d41e66d4a8895a98b3f0a151b3c45861618894a81cc8e88a3546a5ac8aaad426c44a4d6b4d0aaa2aa6a4d6b570b5a6c7d9b37)
(packet 8 8 13 0xcf2b453458ad59e0ad678aba3d6450d354b19093156af1cd421cc39a8cab4692f1268190399d6481db479d356a2ac508af1426da6a9439962f926639b3d5a0b1a6ad59b3728e5666e2535d336d250c399470ec88d0d8a8d336630f2520c52a67f114948892b1b64a3e494cbe736d0c99c8f992d744688911a4a9d4da0a5ac9d479897ce49e6d508f35ad34499f2cd9b95d2b266ce40e68d8896515961cfe732b292286ba0735becb4351e632587bd497939176b55884ae523e83692f529d69a2c55aa12922a6cd9ca223348892f9c9d43aab69ab59b8ad2cb3925244e674d129a1a6e5be66af272958b510ec356c45f715))))
(br 87
(br 138
(br 85
(packet 7 6 12 0xa6c166e4ac27a5b60b4396a5769a3c0c968bb9f60a4f6724149ca9b3d5a85b20d473f045d0ca385e98686839698350d539e8448d60ea5b1845e4741d54b290da4f0ea5b388bd1aea3cb440c7417b6995ca4bb4382895c1495b072d106a389d5c54e9a51c51e9a6d28e35e32bd928489ae18a6d0c5519742557a6141cde520bbaae0e5b4b)
(br 90
(packet 7 7 11 0x4f9ac5347a4ad337da4c498498f443358a682674d499b5f63d2da0c7d83aa6e968f24a50ca6a86fb99bfca68aa8d714b55a6c0d1615c1d56215e068f028c151154cea734d8670861a4a1942432da0c41a244186720d12735188ed545e8814aa3a55c4cf0b53b8ce4a1d344aa222f35754c4fd3340dae9b3d0418e647d5c519f6a182d8f51f6ba6c152737)
(packet 8 7 12 0x296b92aa4b6c22aed7a4cdc1ae5112b335c8c32aa5cccc40a8e6f4d14d4adee4b69654c52e5a4b6a62048fa4a874d99bec2d3431294acb75302dca65a8f7b93723c9c94f51943b4ca6960a5a6d554306194d3c52e9a60ca6e1e867b99852d1e11f5359672bd0a494b2da981af57b5cf454ef34b9bd3632147968abb5e93370615695708b2ed951e6b87bdbd6b2d239dde07291832d67dccc8e96239a8e6f4d82a0c55d4ba68fb22e2b436a969b4b4794b7f84cca3aad348b887888752c436a969b4b9b8810abbdd06554c1d8565a5d0c05b7ba0ede28c529b457a7bec5569a25429a834ace426d6252d5697379489695a476c33725a1855a28ec3290a59bd360aa1)))
(br 124
(packet 8 6 12 0xbd0c95e8a5e0d5643d5795cf49592b4489ba7b535ecb4284b50ababcf63e15655daef59485a87a986af490735a8a32ac93abc7c254b5ac8abde60a1332d6b3472664cd9ad744cde5b4d0bda98794a94d7d9171732eca445ea6793ec5eb241e52aab628c90d787b3423ea616587a059a9511f1c8ab157730e666d4d12b5968334e70f16dac8c92ae7b370a316a939b91355c7c5a849aa695439572d25a4b543297ace41b69a21d5a21e5a0936291e8511e49a45922c49b93749a1c24d12bd5a95714bab94b99ca499946498930dac32e33347889171b997199a4cd739cde0a1394a86123f2d0893dcdd7a4f52d256a9955c1cdcdb570914e57a554d736d2d5725)
(br 82
(br 85
(packet 7 7 10 0x2bb05256ac9f73d20a94cb45d65a4b6ae595592b2596ab899fc74b293d8ea5a26f1da4929087a24519ccfb62cb6d3110da4886d0d6595483a96b430592186d23a0ce650d4652ca5a5b432ba4b6b33781830c3c4de068f143ababa4de072bb4c94968a925a7d8a3175071d147014488f1472e8fb8ec8482840c1537a38175074f8e9b42e873a39038ead4eb4d)
(packet 8 8 12 0xd282a44ee8f147a59ac429437b87522494a160a730a6cde060ee10c7344cdd46b513daca0a25a85949290a1a6e7362cb6221ccbd4144ad8a43d9a414a5c3efb29929291298796b3d4743157a15562cde532d11e40d3d9588fa383991ca32ba3161e246ab4b2a61d6ab039bc94968bd5a92d25a94d2df62a494c0e0b43bb89ed651d4a44a607051297aa3a06b289cc2f48a8996c467e0b5219d40b11dcfe6e465fec31374159a119239ace6a325a3fd0a0f71d03ac7666ff66bee9a83))
(br 159
(br 68
(packet 7 6 9 0x2cb3d4849c91f5a894ce45363eb57a8c5284b7ad63b370bd9c85ea53390bd5a855ad58b119e85ea542a7433cb14888558de72b58ec3c7a8c5156b58e8a10daab27ab588849ad45a89548a26ab21e226ab628f57b2d106175564a50a0b2925572bb092120c55aec50d565b5855242d687719bc769b05)
(packet 8 7 12 0x2b441b344f59220d9a8525a2f441834cdd273d13d4786b94cb5924b556c525a4b529253035093d27abd13d58ca592f50b64a50620c933884a4ba8f26e4df0e931e80eec994cdc127292ea0e0611e913155647c35906cd2420f4b6ada6c148285acf435c147a14daaad426e3a1f48fa1c166e3d423e070517a2056a4f49ea3e0a3d4184767ab516fb2a9b055581074d5ab3419b1da6c156223d0f1ea23d6a9b16aab29a9495527a27b4daaad63a252a1126c97a91d27b2911fa385a92b378ed360a3d2222ae3a8c847aae868b3a89eb241573d64d9440d1e5855955c1482a572913d64855b257a32455cf52d94ce42caab12b1d6cab513749b267a4f421e575914394850b2557652d2bd96c458a6d))
(packet 8 6 11 0x7b370a14b4da4b43ca5a6d5eaac2563a11d49907335ebec668b90d736aad2a26e47666b9254a107a11cfb35cba1d4daab27c149693317a839b896a6c4586d222829cd373709e0ea6d25abda5aadae051cdd9b1f0a9dd57b2d9c87fbeca9cb43ee67378ead43c84dceaa1928474eafb66841a144788955c957a147371525eaadea26656ae4ab1428e8465634b5187710693156a3ab8b7c0c47942731f71d99cde0a7b)))))
(br 93
(br 127
(packet 6 8 8 0x33d1d1219e93392b1447d6a223318ad2ca699a272b54959e010ec68397af62b191f24cd8a4cc2f666cf8ea2afb)
(br 85
(br 57
(packet 8 7 12 0x28e4f05ec552218b2d54d6b3f0f9a9c3cb78f922a4557a54d6b4911ac52988916a2857a3f41d2c928bbd2c88a3b3f2969683f23a4f44dbd6a2342349e8962c8420ccf4685d0fa890c28d62827288d654d96cfc47d1233c8941d2c8ad4d6a0f67d1dc454a2835ea8c9fb1623f4b51e4a20c5684f1eedf470a1a48a196a3f3fa698712d8e8485134727d8c2b69b3f056dde7f292522d69a122473d83f29a4f44dbe8705)
(packet 8 7 11 0x9ccb41a441af5134729a23cb620d7a4c56fa39f44c61e115a6c642bc3cfa0432ba4c8799e8321e50c8e7b488519ec0c2910f6a341af46f4f16a4c49687b5e8dcfa19ef517727d241315e8df0e8348823a8c458de273493bad44552d5ad4c12da1af62a82a467f1312d7c95309e799e8cf90850c8348d860a47c62ca43d813d12b511fa4a44a713049522bd1ba0e9652d532e698d1ca3a4c5a84756b4d9094d29a893e60b43b784ace412b537cd0e1ed7))
(br 148
(packet 8 7 12 0xc514b999332bc4c2b84291ce6254f5a68c54bd123d5337c92f3dc3491d2ea44bfccca38ad0c7a9253d6961cc41d2e7e0a5d965e92a6c4d91326d22f567b24978f39f87aa5a731121eb3f399bd731697bade15a739fa42b9a0e8609b5ea44969715ea0c4bd373317a0dec5115a1986834889b99a3c4ce4a55499ab68673a5c1447e964b69a1432b94342cb44ce864cc6f13648a0697057c841a6c3ce97056784ce262cb336bd0c2857a122f72bd3e2afb125a792518b11a591119a8288d62a2439ab67e27f2d17a96ce5f30f)
(packet 8 7 12 0xcf26633df687d3c8e8f78a88ea5b398b8a59333ec547dd3e9a1aea111541a8d9eb51158e92d8b91505acb62afba6b34988fba690f21e898e89b136519dc44a5420d4644ad65a4653121e1cd6a89146cf9287ba8450a328307d5a83d50d2c4b46715d064dbee2abd1176498a4944fc969507396bdd7a0cf0f2bd92dbcfb99856b3cfb07dc552b1d11733deac91151f325a5820c6e7b29617506434a92d297397baf5222971f1622c52da5dbc20e973f22252c1e4a72d25bdd6a4747ba7abd12d9c92d2673d5ebe61e314415ae9518a3160a8d0c925439c150a174a69ccf2bd079a592d09ba5af5921153caf5f7331655e88aaf5f60c596af426d7acf6493f50c20d7a4fe5f691499793114289142568fb5ec56864982a46c28f))))
(br 102
(br 92
(packet 8 6 12 0xf61ee0a3dd0f5e829b3321bdc4a4da0ea5998c0d1a25af71314b60b033c87522410b4d829e43ce0a53482cc4ea4642dcccd68d39a6c22b432d8a196d1a5557e17f3304e69a798a96dee93093a6811b4d99cb5f60f546829cb28d42ca4908da11b2d99d357e4bc35e872927f1d23a4fd5722b03aa95a2fcf914e79cc50a26f57171a1a6f2da6cce0a8b1628288940425844c15158e81765a894fd0c49881c1512f313e27c448279ed032d22a09e7b96af6661f49314e599fd357ea3)
(br 127
(packet 5 5 7 0xfb1062ab4d5ad5c9b8730d79ba0e9a0a941c54a55f8bd5544663b4d23a2871da6a2d6b03)
(br 148
(packet 7 8 11 0x21428d8a315f33905b1ce7a4957a07362cdc3167f3996a0c498934d84d9b4831262154b690b1959268d45849a342872558a0d4626c87a2428e071510f55e6e9f88ba1ab454862c0d4a4fcc556a4a2f4548aaa8eef030810da6145ab686831259987da1ae614649667719ba34e70521e0a69651abd4d8f709099d370352844b0d521ec8b0d6a50f34984dc0c41869338d72d44a8d02bf)
(packet 8 7 14 0x670e65b0b62250621c4f8bd419ae96a305b49bec4e65a23a7ca4a734d91722e8951c3c10ea5418a56186bbe4b629455c3ba1d26534894dc1422a5b49ad60608749ad4414da35d6b030d75a8ad136899684d95a2b6db4d08a8f76fa6c960733458c30ce61a34338798da7d43ad41b50e27c43ad4ee07ad545e8d4d843c542d64b0341ac4178da418830fd362358689518536ae7508d08db8d5e6650c4667f590a5448750da8946d360614349a34819128351c1422b4dc9847ab85565b1d0ea475274d9f9254144954b5915a27a9b1365694b1905d41937153a8d7494b385ea6daf1544d36062b3053e43ba4c3ce6613d0a8951ad42a7394d9059889b2ae8352851be420cd2a56290513d3d5362351d51ce42b2a5418f32544c3ce737))))
(br 90
(br 127
(packet 7 7 10 0x9326311111aa937a1c74115aa9d493abccc2ae2233cb4d4c4de23552324f444d5e6f4d92852ecabd2a64c6964c6ab1115a4dc8b6b888cdc99d2d2f27a0aea5aada5074d8a93927b3f12650d5650d3f18d563b03)
(br 85
(br 129
(packet 8 7 11 0xcc6f0679f51e5b27a4f495c167e0da34d0ca6a233122250e5b3fb7a2c4c67e0b26d4986f23d1227b3f13f9ea4c750a9a0a7d498eb152da6c2b4833688acfc9fd4d4e4143b88f27a944c6229ec54ea20c3a8753693d128714d0939ecaeae12b18b2d8891fa6e0e7e25a9ccfc9293f96da6a62e74728f31088d1d4d9694da58449dc4558a44da60b4312da594d50e0b3fb79150fa15d36419d44167e4162ac512d4f6224b43ba96b20eb49a6892d64495e74db7a266e73)
(packet 8 6 10 0x23a5360a9327aa5c44989394458b2d1318291d121a1c16924762229b63159b1dfc414c543844c1521bbd0e5b6f020c7e3bd2c49c14e644496b14a1943aca4d0f3703ba255260c4b6636fa18969a4877989ed8c4950f5313192852cf57a75131414f946b1450cee888469dc4467abd3c81f8ee8d0a6bd43850d31b7dd52582a24e70f038b1443a24731ade6294498fa29512a90f39f94d08e9323a1b49e77449ccb24fc89d5c44eae5d08744aa40fcda0fd9e0d23f35836c441551a798fc77449cd06a3))
(br 155
(packet 8 9 12 0x16752d3631421d27152dc0c2942265a16e3b3f79842ccc50e0b036b81d4b1a692d8290cf320aa5c0d368b1ae8183696d2624c4fb5c1b4a53e829a4d5a8745824cce0fb572aecf41c541130f1788a9127d3388916207da5ac6ab1541a1d46810bd448c511a8996840e228b8a849d341d62303116445368933e7a4f444d6444c0c3b87556a2c0db1181a4d0e494798968f95692e936755c6791947712a19033e4cf92d6450e3a8c88ad5c53998aba6cf303f4d89b469d429427c951545915448b7a2b434992e074d8285310a08d2d85b2984467e4734d54728311aa1834c4422269679f206923b3ce23941b141f477a1a4c528d211c06946ccc9e9b0ce04ea6cb6665328a254673)
(packet 6 7 10 0x8749858a6e065b2e6a590e879cc1112dc55ee1cc2dbdd2614c53e2e22a8343ac48089fa2a872aa7341b3c44e2a13e0cf8cce50673c39312ab25a59ad4681))))
(packet 8 7 13 0x12d25b0f1f64950587ca41ad7e28e9f1474fbee2a253437a881a9abf1155ed260ab929a28d7e0c5561724840dd467355cb42fc51aacba39c663a14d3da54438a13999f250690e67550c555a2fc559934b131929299e8ab2c4234e6a30a3224b9ce6526da6cdc3d99228ca544cb5ea1265d22c2357e2fd122fd4652446d944399e5d2dae41d4b625a59686a68c50eab1579b8754c499cfd064c411365bfaaf3f9588915699b3c96cc64a1dc456aab29651571db7ae4aaab3371599fa2a5555b29a188315a3cd121e66d2ae833acde9a738285fd0c6491348bd50f08ad0e5a87898ccc9e9594555b43829cc50c734586d49a3c2fd4a0da87a35ea12645a34519bc9e8b3cb69343242295474d82ae5eea9))))))
(br 121
(br 99
(br 82
(br 57
(br 155
(packet 7 7 11 0x3154d14288c74ad9f6a312d7a892947b7bd4da4941c5572d628a12df2d0a1bbc463a56c4ce3a3165afb51840cdb2512562cb41b499c969a2c35b2b76f96bd50f592b62ab259988ed9c8e96196dde7e40c64e7f5bae829aacaa925ac8c2c969b3314d96d6ede0ef55284093bc99f4d8ee2eaf050a688d50c74de050d0eb24ce9b25819571262350f6f0c2d35122ef4d49c743788b56b165acd)
(packet 8 7 12 0x12dabd0c22ca396cfc4b68641424e5a50ec72525ac5a3862a1e7f8723a08d8edde0a0badde3b2da18a480ef77a1c76432d12d958c5a4c167e2931906294c2ea841deef25ac85ad36432d0ea1d69262c168eab10e9991904aeb2c588cb68e3150520a116c5888b1a1ca6d26432d9fbec1599694d0e2acc1814d1196b150e779f9210ab628ad29c940ef75a4888dd4adc158b2da39590752ec748ea4249488c76b2953342b3873ba1e870f))
(br 129
(packet 6 6 9 0x12d9283dc16932f10f4310e1877396d1c0ec5265e4b49afc4ac62cb68eab1265555d126b525b494cd0e1427723c55a258737)
(br 102
(packet 6 6 9 0xde8d0f6890629be7ea39ac8b037a8d7e10e44a8d522248b619dc19c4384b23cad16a10b50ca4fc94d5e2705378b513396a1e6e1b49fa8e4ad0f65013cf64b519333fcb57e93)
(packet 8 7 13 0x50d56a3cb496a870f25e0bfa4a4cab898a4cbd436191c258a3c3d1e21cf63147f0f63f9a451ec67755862d1d3751858a3418b4725afc1dcc543aad265d1ea143251428f56899c149b850e4a7f5fbd69a5dd3f4dc7d8255228f61a84938e88ebec5f94751c3c4bd165193f2332fb191908b2935797a7f0589895a5f49262f526e4de9b1d6191c94929aa9ea286f528ea1a6e9311aa19290f24af512fbcc16924ac97895a2d43256293f08b5092c22cee50b0e3a5dae9841ee6e44421cf7297a82925d8285aa1e6e9326e2434d828c38eaacea1ea149accfd43969c421d565189bc74f711878a311ea195d4b6922cb4725b499888f1ec99a5a9b88e9af5046a1cf60f6bf5193751d567725ea38a3c16c65585aa66879ba4e4aa9))))
(br 103
(packet 7 7 11 0x1054cc292ad478f61474d0a146481850cb6b26da692d2a45aa8693732dcbc4ac2856b2144e5a4c496c4c2992d89ad65bc38226bb5acb42eca9968ad22ca9046c8692bb50c15f73f0a92e8a17a90512273568f510539ab45bd1192aa44e84b60a7356b0d1e0a68710e3b8b530d1ea14595756d4737)
(br 124
(packet 6 6 8 0x8293597c4c4399a1266f0c3abcfe0a414335624e557377aca42fe8e093a4cbc21c46d757f47829392b2a6cce6f2515a2d53a19a9d11e414a1ca5764953aad6189496b3f0b52767216a8939cdd572d)
(packet 8 7 13 0x10eb14b458b342bb0f889654b592f5097c969258458c968e162b2999a3d8ca3cce9b0521e2a59225619b6150839a8439cdeae7aca60a5245acdc56856d26b24de235518615b5595858ab693058e8569555a98a2acb0ca456b160a7318617556244519cd262ac82b161ea996cfc9c9051f7474de9a2235515305222f59f825e9323c14fb6b9114e50e4b44693720a7354962f5036aa5ea39cfd921ccadcdc7a892cb60b4707512a1d55a23a75829ce6e1cc92bd422d5a0d64f0c25d4693725b2536c168f4d08b2392d07396c150f3f559ec1b51a28e6e4b51187837a74a110ea966846873087109b6232d28626eaba7e8d28ea19119bdb66a0e73f0adce66a51c39cfe228d96b1444d2996836d366ef51579ba72222739f96b1d55894d350f19a0a143d366f252660c59fd261e534c39bc756289))))
(br 93
(packet 7 6 12 0x416622fc879de664b455d3496be47d8b15f99ede2631320b2120a415125543d6cf4b988a5a8d337cc96c3472669493320a375c8ab3994f2e42536751e1e298a7d2d0fa19ce6251ca5a67050bd87887ae494a8f3382cc5124cd0543df2a7169a7a5a0f5c3d0c4cd1316abd50cb69a43d4921e4cd0f988ab94bd452e7aa4cb5f317)
(br 102
(br 95
(packet 8 7 12 0xbd06b43a9452c5c2e8a15e91763cb4985b7cb54b370a14389b2757a2e417a85448f7374f892cd47cd1d2925220c5293e9dc485ed2c2d36b2d8814a6973192cdcce08352d1c1371752ca416d3626c439ed4a494aca2587373fc3c5097a2344150ea12f512267250a199d0f2909b24d3320e9a3143f93a5d10667ac842da443887419334d976533752c0c17aa517a672e68e26abd29652e5b298b94b2061ed032ba2534d99e2c474f29a3b8890cec54feb6c3266224bd17aa533a6e6ea3)
(packet 7 7 12 0x2f4a39299b84966eb198c0c3f9f29f0877d8fb083339f30fb7845a9452839d0cee2066f43c14ab92d43c3e5255cab9fc348695088d11227d4a653fccc459360ca775289b21d430307756cca2c43ba25427da8c574928839ada54a3d423cb5f20f9c493592bd47ccb50e050c8f577c8832154b2d13149562f510657662bd3fc3e6ec3))
(packet 8 8 12 0x18b31051c465a297297a9294de0a4dd1d4b42636594c167e23446cb45c929536b3054489d1725ce6e28e55e6e5d0d6a3559dd4ac3082df66210f052e8b117214d9baaeb3054484e99c2ad0e25b5908932d366f2552afc2fd2d0c350992ad92899c6451afe3a4c42b64b4b0bf52ae60acf10e819030f552a8d7226610e67a5c3c4951252c0c14324b773fa1e069321e16c5781a6c9983f92c52a9e83a5852aa4cea39b82c66e9b26f036b8494bad740c7aa2c53ae435e965f8d721d161cc52c9629f3307e1fd7a2dd2ce68304666644555a593d068751cdd9eb5))))
(br 86
(br 103
(br 93
(packet 7 6 11 0x1492268fbeca6a3a162a1051bdea6bd9ac642d43ccd51a4d55926a4188ac4cae8150953067a991747d2cf72a69f94b8fa8df32d04f6571529f1d7d83ee7a4ad5563cfe5b1105ec662a4d450c545266a0b1a3d737d40ad65a58423d72b092d9ad3431ece27a81b0d260b2f08db3899b5cc7588c77b8850a12ea7af90509753b594465a58d2b2c64b6932f18f33828f708f1cd13a487f2ce8f99b5e9725)
(packet 8 7 13 0x10509d33a1c53a8c2727d11e39a9d562ae0cf5729ce61f315438a7103c393547e968792d4c204960e2473991f096c467f5b43cdd46b50fa9689bc456a0fb3fcdc234a6872224bc8894d0e16788beca141a758620ab90b6186a1ab830cb6a192a753624a56e72a14644a65f050889c64a2f4a19ccdd46f724a1bc54a360a1434900aea18a96e7e6714d0e1373ca8458bec4be9240d152e87539c151e2273f14d82a272f12d509136492f8a8a92932f82dcc3b95b0fe612d87ba8450ce66625aabc14e73726e9f889c5672fb4d84fe3b1914d97c149a8a1969bc9295722a495532d8289f847984b75b50cdd460e689a6c0a1a4d5e561861363bc14e7579bc9414d864dd4626ca389ce556c7))
(br 82
(packet 8 8 13 0x772528d1373160a6f28610f39947439b84999c428333994b30a3d9221425a3c0da8f2eb14f750823a542586d0db1523974454912e99d06af157418af8b85548ed862b4311d287591634d16ba1d5526164a1459960a3edfe0d222cf70a72ab57a19ccdf050ce266ff0690d26d33d5ceea194b344951a22d9223c97a2d421472d43c28e86fb13628ca1bb87337cdc3611145994588c311e5d4da8445b24ea25a25b15889944952281a34a187f4da850e18a30875b79cc2c542cd26e4de9b0328e11628cb1b0cde6da6895976932f828113459dca65d0ee51818743909471d28650c94bb5d22250c54494a3243432ec0c62946508aacb4928c596d66221d48712a24496a548729c84a3a19cd56c7)
(br 124
(br 93
(packet 8 6 11 0x2231543c6b8938f88f26c3d8651ee6f5ca16930522e25b1708bd2eab298791f25a9f92da1ca5f652c4a6966f0b98b83dd0ab9147293783dc9137ae41ee9137ca44f4382b0c998a5a8e0a21e3dc88cf65a5724a7da4ea615c54e0a35df6939483ccf5febd14629e5627e579686bcb54b9281bc7761cfc6bd4c35e5a7b1ae22f4b61a3c4b67e4b48a87337d2e2ea39c90528c5b622ac858b5e6b0f21e0ee8196b1c95a5a21ad686ab)
(packet 8 7 12 0x64a4c4d92d4fb344f84e61ec91924fccd363dd0549abc64896a22675089495b43cdc9aa5b0f26e26f15a1c1546325050f282882c9592c525a21e22fb0d220c874e894a0c274ba88a1d8aa1045696479b89d50a8c8785d21e5a55e0a64862a8c3a9a542454829058a9fc9d0ba4145734b143ee2a369d4f28f57845e7b371032923e12d51cdd0efb26e7d91525a6512624ca337ca60b4366b0c88843a84cd519056482765afb1119b993250870ea43bde6e09d43cb5f7150eb0561913226142b1a18a191d47151256288d5181beaf37829cd56c7))
(br 138
(packet 8 7 12 0x163a3aec445774b1172c7475dc1440c7d94d3ed053fa4d9a3dc2ae72a69291ef43829ed7621c28eaafb08755c0c1fd561f5162ac519168721a858eb1055a3c33a8c4794382848d854235c1bac347559ed76bd111a68819497a31c31d634d0ea58ca42065223eb6a32962c6525ec466e0a7111472d558bd51c3dd2da1ca46394394a5b4d2964a5ef117d93d5344de9252d3d97dae0a26b3718e628c7479bc6b9374b4a363aaca6863a1cd2223352ac9aca5022c2bb5e9358c8a5ca4c782863ac47b98f2f105488756392c43826d0339ada8c558a343821eaac758857d2e9b119ba8486c3)
(packet 8 9 12 0x82a8cc9058d54a31ce3a82aac43cab8e91f1563a8ab137ac9d4e71daa9111e41d55ec910e2ad920fb94abd7b2d628612ac2c3296497f26e94ddeb201be536dabd659a73066db4b0cb652f72524b58f2f82b0c8787bd0e0a253430e6c5464252a1a1c14b693530b1194c3d7a4b49aa5b39105a1a9d5621f1d414414e6c920a445465c52d04ac84e71da1aad8e0eb0518e4b429ce66182aec1370366855c943347ea30ee4bdae7bc157649447cca49607191118ebec8f97381c158eb109483ba84c32d5daf69a7b)))))
(br 81
(br 146
(br 103
(packet 7 6 10 0x670ab63cb6af1f0837b92d80820ec34d18f05b1cbc29f29828675087321d6a087b3867abad45abdd063dc2ee9f295fccc4696a418406ceb5438c520255d06b553d2c4b4e61574f088d545292cfe73a58aaa0caad2d0e30c46a6c50ccd8e62cb3a0cac959ab8a1b5ce5ef37)
(br 97
(packet 8 6 12 0x2af4b157a5c1430219d7b4ba3afc11b57a597e4cc5dc39d9e634b87ca414b4d8c92908d4a9b482a961ec728643d8e27c50d22c7ab84b47752b1e8eab0a1338b12acde3f867115414cec74789314ab115755b14ee14b57202ab87f87852c3caa9577b638a3cc5ee6d298b110e9d0f9456d73914251e62f70fe28e36cc48f284ce43a25362aeb5ae305054d66aeab21e3d6d22f45e9fc8f21e5bb583fccc98c3ca3a1ef7b388adb4574cdc5866cd7076915771ab89caa852cd443e6acdb48336ab832b36d15771ab89acc487a3aa121e215eebfb3e4c80dde8737)
(packet 7 8 10 0x8290594ac452d0f94824e0af914b43e527bbaaf4ab12f52d7a21e40696bd9489f28f1513f4b1155789b508931944fa76622bd8abd9b94b15f3755afc4157e10e6722a26ecd2969b1909b9bd4a5dc14a1c3d620b1c1663531620c5829cc4394ea73718a09136cc462a960b4717626e917cd0d56c7)))
(br 136
(packet 8 7 15 0x1471865599f3f17627cbd5c8bb949562ac51e3f535ad2c53497db58617d25eaddb53a5eb0e2a5a8bd2accf4184752c43ad49ccbc5f8cf5ac553e0671154faad862ad9f570bdbb8558e68331d9f3f8ecdc2ee52177290bb46af53a1773f558c72ac61a7f2914752af66a2b6c326e63aac5daf430e720a33f5dca62a4dc2ad8f638ebec5795718f37558ab52855aed6a31cab1425f8c75d8af4f89f2fcab52c544f8bb948bb55b15860b59ecbcb0a7a4754a47441a958a5acfc5f91d5288362883106875acdd9e294a588343b3c4f87ca555626f475fabc14afb26e4de8ebf4fbdc9f8f9a3aed7b2d2aebb8b1112234da08f34cdd8ac3438bb21c275ea628629cd76c755896be455a9414b4396bdc4a4c229e7b13e252f73dcb50abf0ab3b8a1a9ce64f44f6a72d7caed7b0f)
(br 156
(br 103
(packet 7 6 10 0x3d41fe2a4551d63a8452d7652441a93355e8c70a11ad8ef5315572d14226aa15887bcd57b19039d2e5a29e89c5ca588ca054e4b5598b9cc19c8c915aaa0e7e87a984cc5acf511a0c8f4f17a1eb597c9cc4cd3e25a2f6d71541a1e6eb5)
(packet 8 7 15 0x454e6ab1ee7d88bc549b5a91d66ac49a915a991711528a843e4a49f3638baae5a8c9434c4a3be61ebd08d23e89a75ea2ed8a15e670fb9a8466aea18ab342ae3a7d91d87b1562c717a3142358a7aca51d26ebd9f89d28450b34508ab23a6562ac45363a969265b66a43c4fd5c56d3e4b50e6562850ca5ea8d449190bba06534b13a013757a6b34a22742f651abb36d6675888f5ecdc01ad3f2d448bb50a75022ed7aab26ebe8339ad4221d9a31d62fb8a8f528ebd21e2466e52c7a94d4a62b37ada849b93794929628894dc33a1d9afb18a4d44dc8ea12b69aabc43b144fbd53a5eaadf2c3))
(packet 7 7 10 0x33ca4ac4bd3ec3ed15618b567894dd57b2d27e53529a1c142fd3e2d517415761155ecb429641aed1f05b08cf153050cf9694d82aed8f630b16185f8c75885294586cd14a2fdf24dd1958c569a2fc4fdf76107bd3587375e84fae4107155e81bc6e772c572bb162c782d1c638f51ea55c94cb59aa5618949767b07db357ea55e896a6ebf135a5ad59f01))))
(br 136
(br 61
(packet 8 6 11 0x22a64ac4326520ab81b159ea90ab5887dac4c922a284daab6287bcdc5891396aac49bec3dce6a1c3d7a14e325ee931ee4868f135fabc275623254a35c4ea1d56252c92ac1927505332a1d4a4952155d0ce625a22ab19baae064744e652c949b1c9f8a1aad8a28eab156c5a5855c842fd3d9fbd4a1a4a3dd254858a5dc539fdeb4b648c70ab90b1450dee2bcd73faf65a24a2be86c92c495985a1aac1ee7335e864ac4acb4a1a7b3fa9af61ebb)
(br 71
(packet 8 7 16 0x9b0c92ad8a40d9ea916224c27a6d7c915a1aad8a43c7d9cc878fb7bd0d035e8156a3a9506295934b14b8a99252ca5559fc3150e13a1754b3f0fb18a45e067f7b0c514a7f55d5e7a3ec55e5a29b69129bbdee6e5ec18b37bdcb67226f2da3a0c94b26966d14b27b3f9489cd6443a7a5a57b4b9bc3d86af12f6b8a1b240e7435ebedee51ca38a592555d1e5abd3f855d0c52d7a58b0c9e8ab7a94b057a9cf52d5ebe61ebb0a53698a64867a6c4a48758a4c2bdea4754ac306d7ab266e0671624f1cdeac3878cf0cf7bc55f6c71160f714d8aac66f034d898c3d560c9968b15c4475634d9ba4d8e1ef531ef4b2961ef532c67bbed4b5e9441537da4d7a35c6bac556890ea1ef734d8a9a54e6f95d8a5aec52d7629cf71aebb41d8c979639f92f15683a5c0d9eb5)
(packet 8 7 14 0xc9136bd10345936cf192324d633cc9ab8cf9092916d96a4abd87b0c6489f5f89b6792d10e9d19229b3736a1ef51421f77d3fc55862fc5f8bf3258612d90a2d9ec581aa44f8bd2af3d3fd3608b43ac4439367faf57e1061d52d3fe068b67ad4295923ec5e992bf498fb26e7da7cc914b0f618948c99eb1494bd44585ad352643cc5618bf07da1e6594cd45ac94418b555d272d5ea2430c9fa58c3ab94d0d792af56b151f84f8bf5ea6c64a4c32464a0c90afe8e32464a0eae142b11fe6e2963faf418b3d9fca61ec333abc628f55884ec3cb55e8b509ebd61e5a9d4879257faf5f229c5e9fc3fd62296ff5ead62a0a15abec5abdd9ebb)))
(br 93
(packet 8 7 12 0x11ac912f25b4b64b143258a2c51b0512243ce628f2d16fa1d2d0f6baf45a446ac60a13b2d5ed34266b1878c30b7c3e92bd4a69640c55cb4a494799899a9cb0d1eeabd828979ef2d16a2d47b05a6a2412f8ca75624bc5c6cf4725e2cf53a3c642065e2d52da3d2d7b150771365e956b5a594752c2b94b29733a3d4cab9689350c2ae86a3dbc13f6f2872fb49475ad2ca3947a5cce0af9266536c6a5897a671904bd06b56bd2d6214b97b5c378e612fa4dcd1ac782841cbdeecf)
(packet 8 8 13 0x40cf9508a149af4142bd4db3c8a855c0d9ea902ba757a26e5d2ac40e6e55af62a0ffabaad9eb51565349d16a55af62a4dc30aac55d2c296bd64ccdf22977709ea960a414829933d9490f52c879053e59241cf4ce0e74352cab3bd5c6488ccf5065351555a1e1dd61a5d1c43c912197310e730bdbb8ab43d2ed22f455e660dac5a5be43a95658a0aa53b864aef7320a174879a506648879b556c59ecdd86af04de66c914acf4d84be9a1ae8d8288714d2bcba4692c2e93a3e48192d1ad79bac420b33549057c88ecdc8ec154ac9499050f2b122a951039ba1e26eb18aa74a1a9a234819929d5886d257379792f40ca6a527382a9586c7)))))))))
(br 122
(br 138
(br 135
(br 136
(packet 7 8 12 0x8354c55857962b75dcf431ca5aae862ce26462d8eabb4d0c2ae87494e8abcdca49435bd4e7a2a61462a7435d9e683691823dd4ba19854f543a9d257b250a91e56a52c7b844d050f43156c363a7a2648751c518a16098e5d547559374cb0d3a35cb18bb156cb08736a8cf2b50c316e51aaede2934b9bb057b310b751d564fc22c59d175d55d0d8e53c16e4daf56b3d9c87328c4d962ab16e2dd3955b1e6f1d)
(br 156
(packet 7 7 11 0xa9bdc4dd6ecd036add322de7b1d0c32a696add0e15f3709d2aa50abe6ec313da98bb96add3228c54e5ab755be4b28b2b0d8219c504f27f5193350c285823dc8719d47652a61b47951a3c4183cb044e8873ca8d8681b585966ec31435da3c23e66184b2cdd86c104fb366e7bb2e8e2e42cb4b8194737142039ad67a9b959712eaa38ed4d6ebd)
(packet 8 8 13 0xa3cb4b7a6f493169bd041539e88bd4d46f9a48a9dd53da0b04a592d8e8b529347099baadc5b84c8a1609657b65988a3cb44dcbad76662dd4796d25f22eb4728f2d14a13ecd5897a2baf716b58abd333731c27ab52b8af63aac15618eabba91742a249ba66622ba892d2112c7baaac668b942a665ab727a28d4b5e8b1a7c9eb0cbd9985cbe45a87f52aac2147bba8b7bca665ac1a0d0c29f69b285ad4c275535ad969258c5798bbad4c558c76689699ab74c8a9d0c53e6f3d528509373ca3c23c7957aad7b69048a254a9e82ed1f535ed268325)))
(br 95
(br 170
(packet 8 7 13 0x2e4f92524a69aa304c953299b91d50529a1c0ca38a9b06264bd819666e474c705e9e5734109b98e7f4e94b29999471264b607371373c8a50eb47a4881a965333a688e8c77ccb4a68c717a57ae6833326618f0345eeb29a1b2c0fe990c33fca66626e670b95ecfd4616b4129699ca6064cca32c58f2f0a323abb4c8b526552a093331e9228624d62c715e6198e59d773394c1c9fa522621d5295da745496f9bc758f11)
(packet 8 6 14 0x4c450e4af90c792850c96221871198d1c7c9fe41e222234329f3128729559612871129b0758aec54e62065be526c70cd98bdc18b4da4cce8e32e3b370bb4c89f1ee152f74f9769914a16e81a68bb4cc7692061cfe0e167a1ccd971d94833d465262f631255798f4724aa1aedf32d0999b8c1172a3286f7060be4ea1ee26d46b712d5bae4608b766bfd3249497ae57a12da1b055691b194320e3e58250ec6ab0f299a529e8991e47fccd293eac57624af70ff92aec2ad7632a992ad0796da42c55e4dc7ba4e2e5ead4668cb5eccc58956c7a38b70b558aec9495658b1e3b41))
(br 90
(br 160
(packet 8 7 12 0x3fc8987d2e50e18e877ca945a4d218e34a25398e8d7112a51424dd3e50d76f9288831f47b9ae691ae3ea94978a9ce69626ca18cd9ba4c49a458ef9438a5be452d46814de2eb706bd36664942dd8f4d6681372ea3e9a593c892a6f3d24b4d093a6c7692b1092dcc4c56f4b47865ac499939819460d73fb042c912af39a6e6ebd27252c106cb3c851d8d83430b18e8a3474c1448a5aecf311989630f3491b423c45ec77d5d8a3608a5a24d757af4b885baf45f6c68fb4cf64a28d1309aa529a2ed4b92967a1be65aab)
(packet 8 7 12 0x55ef313055adc156c75bc4e929cc742dc2aed3255d94d156bb51863add9a97be4588496ca4cd25a9d2451956204bb262b7a98bb30497addff395e837aec18f3955b04438bec5d76a31494e64a287392a74996addf219e5ecc451931263533dd6e83069a18692f41ce8eab98aee234b23a17192af6d20f7a9946c1051add8365474146a560851a94b14593f23aa312614606b15bd36922ca668b74f424d6ecd5783fd0ecb0a5abd12b781840b3cb751af67227aaf12f9ca8c4ae9a534a4ac63ac714d2f68e6bbde22197332bc16f4b9ca8c5884194615e7db4d343155e22547395bb3426c97a4d0e2ac5091e8748b1df337))
(br 85
(packet 8 7 14 0x147132494b71f6ae27aa6da49ea3b571162536957d2d2a2aeb75192516e4a4fb572c627ab7a190707cc967ab7a5a541bd6ea3489131692d34788cc435e7a54c35e871111e83a4d7b253caec8e85dd3451c74da4e4256731d0a38ea455ec728e51ca194b3ca2627c5baed47575e848946bd2c6287614ccf662c1139a5859531a5ce5461461f56e8b1969d10e55e7a18ab751b045cd4141851d62cb3f9294f5221025bce546af81841efa4463a9d29228e6d489ae2dca309b88a763b671ae9c8a394841efa9d98d2d8f370fe09152d5e82295f24e42456e52d044e4fa103534ebe5464dc8715e2254615f430a5a2686a51129548ade060a951a26b728e039519f428857ce50736a556e991462dd2af95d848850e52b767a54608bb1774b5bc4c28777948f99c9765342cf2912254d8539ab85d206df438ea8d8f2d)
(packet 8 8 12 0x22631e3b390bb3694623b5b5a5396391d5a5390da55ca35a6a6995bd04296a3152476fa31d4b07618f7226bb27e898af126c72261b532bba1e1c272a3bc8c72ee274b5bca44e8b18b72dd0ca328294d2d764bc33cda4e696a3139a58a6d9e5f2563be43342dd5e33dee8318e4c45ece4cd60ccc6098e30463a1cb15bc0d361ee8f2dc10e9d58897cb56ec749836abc5c67299a5ec10458592c55f694cb34305ae2a42be729936860b5c4c8c15e860af623392dbdc7c8f99c88511d58ade5233418652b1258d741cb7b48c111d58a3d9e52c15e8733a751d88b1d862f466a0c83983a6c741032907d276228714b57a64ce4459e5352d1f294840a0e9a29a7d132c5add2d6e09d6082f96ed68711e7bb3cb75ece54737)))))
(br 135
(br 96
(br 150
(packet 8 6 11 0x2ac28c85a484fe3f599cb0c3f91211262aaede176890a344916a65245bd7666d5c4aeb3391434ea6ef39aa642fe92316823cc7993ea91e6a4a76b2a52f20aba1d1ed22d34724b59988ab4f45ca7abb055a66d2c528616f4318aabb7aa689a0c1428d7e4f98613ecb2ae5cb0d0a0c351a87372e59a28e30eb3372ae7222eb92ad7656c5096f2ee3f591ae2ec5da8ccd61d5c6190e51d3e4d4bfa4820d8747b8d0c5584aeb3353ece53af9)
(packet 8 7 13 0x82d04988bd92844d6451851c7e6af940cdc9e823e754fbe66ab902e59b2b446822872b157618bba99898fc467a296446deab14ac79889d2a62953a5bc5da6ca98892637db7d2d7b4992dd4287599e829ebba1cf6624f45ae6e19b37a1cc66a1570513d2adf3352a655c296b256557059e8829055dc5cc798861d657d1f387055cf5f3579ad0c43a83119584294152cdccd1ee264a352a743f8b719a9f44830d134b027cf2bb44d4d1e0d79a8bb33596834e8a51e409e8716f05b7a2556bd92da420d6e27b376184f622b716d33542c3b889d079a9cf5565953d083669564447bcd441add77535e85099b5914252d7a66d943ccf63e2742766a5ba64206ca2866a0a1d950f4b5594116a52d6e3dd3da3d966e06be159b35a9af64b39))
(br 156
(packet 8 7 12 0x2dc4b56eab0b712d5b8b7639cd574325a3353215f1d0ac959299cedf2d55a8c2dcc78e855ad451a6eb70a38e992c796bcc1439eaf6a63cd8e2ec5ea8c2871d79b1c8e8f33de23371ee518a33cd8e4749ec466e896185666f0308761c445957a08951cdcc788c7c5d9ee3ceb21e6c754e832d27a0af8fa24a35cc756f3f0f78885dd2c50d47b2b357a297432b22f696bb558bd05b9956b590b7b2b3461bde6e30ca1d745585bb0c28d86f31861ee8651aaeb31d02ad6e4b5e7594a9eec963cc4b68c56685de7abb13d57adea62d45a8d75da7457546578c30895ba8d9b3715610e9d6182356e275568751b1e3e044d0d6f534f4235562a6ab5d8f311a3cca2895a831e6eab17626ec363bcd3b591865b8ac98e89275e654c2de6e891769d4cb365af9)
(br 150
(packet 8 7 13 0x28c399467ba9430e8e559599bbe4378ade2e8e295ee4c66e5a42d4c744d04f92de2bcee63dd55651cf710a3e66a30c61b2673a3dbc988af1ef4944cdd322eb311715a60a3dcadc16923167358e6231c4cb34bb7cd1ca485590ea31469eaedf3530ab265f22958a56d6319a3358f692142a76f5196382863dbc3e6deb555dd4a98cdada6513415bd0c2ed71a182ee8357141ab85ad06eb432822d54a1cca1aedf36f558f9105a4ad416ef966a666e52498cfc558b766d0c504859f95b5668e31451a2692061a75f347506877563bcc2df5911305206416a6d7a48a4c155915e18f6f18e8544d06d220b47055b1ece30cc098fbad8e8f410a92eb6fa3a6e153474ed666325)
(packet 8 7 13 0x4948e8d792d243c813aab63d0e4a149acb1e571111d3cd3203ccee07b55b1ed2a5aca741de864e855ab34363c764a286c31436baac61887a187ba494b27e7bd949f965a1adf593687b13b8316e12a7379cfe3ac788cc49ea568e82ad0ec71571d988a0a9463cc413b37528b731e631d6587cd0452c75e617b3f17752a7f2b10e6392b16e7318e2ded7478b1a256f430895ba8d57318893d0d795d24588c929e28cb1a1c74458b13cd65565ecc64ab505af024fd86f38f8b99582e56f2b9e89b8bb8fbe66a10eb72d3170c3ae8aa8c30bf4ccd53b698bbce625a453eb2b114b29735b4af411a89519694156e2b33358b1ca585c56359ae8bf2f463ac44c89958bdcb28799325dac8bd2644cd64588bf4cd2e6a9db4cde4acd))))
(br 129
(br 150
(br 148
(packet 8 7 11 0x13729226ef3556972f175aad0c2ce4056f53a1da4a58f3998556ef4b978d72a697842d4ecf6d1463dc3dcdeb720ad75d98f77a1b3c2ef6156461a8e5e286bf1615497f37798b0d2c80cbcbb82a4a3c3cdea7392a628d4bb38b898bb4d4c1265d15e67df49361c3d0d6f3f16e16ea3679013cd4a3cca518e28d76b750879b0cb766831e6e5fa9480976b70398a1da72a8d5b851add1216ea31eebf5299418f375584a8da51a3450d76ab5b9ed534d)
(packet 8 7 13 0x3cd2f05ba8d334d1614deb251c33c62a958e51d6454d7628ec795adc51bce9b311460955bd6593391670af5dadd569e8a5808a6a876f26259e9ac729b5344d0433c67dc6a6224448c797d260a1ae4cecf4929659e6659e6e3cd3b31ac854ecf6915319363b79538fcc682295491334deb259e8259c2bcf3a1dbe928901466f6752c069b2502d60b47658c779898a544c54d4ab1c9f8419ce86a3039d0ece0cfb08895cd0e0a9129a5f828d31506eb4315932855d0c65a49055e6834db7ad56f1d))
(br 156
(packet 7 7 9 0xaeaf45057b252b218e97adc2556e28cb4add1aa9a6ca42dd8206d57ca4a6ab3311464f57a2f64ac19baac495125363a24b4b1821cd6e2cb3d92cdd7ab50f31523dd4b48ade520b592d2d9e12f5bad43dc97ad66f5d47662c9)
(br 174
(packet 6 7 9 0x146c2b0450c9bcfd835982d0453479aac6b94d58ad6b264cc45f866e9ac7829674fc2deb744d36831d0bd5a99217ac19b86bd64c908755e862958f05a494d16279993592ca2d458bceb264cde6325)
(packet 8 9 12 0x1311ae55d04518b74493f5e94b53663050b5ac8bda0a0b2505c9654cb0682155828c32de9b4b9895929b3729b4129a063aa56f4da5cc64a4c45c9314951341141989551e74b0a1995e6a0cfe52bf15760a7e928a5aa66259c2ddae1536779d2c518b79582a4dec3286bf10620cda4c546b779cfe5305bab341134d5882ebcca18b2cfde7315f8f30b779d2c518834896149837b0ca1afc52e6210639a4e86b779cfe0a122ab0a59b8b7282992822fe02a5a69b416f415582ad6f4182af450e9240441b5c6396e2f45ea948743a08c7079cf6b22f66337998d731cb38a4d96ee112b7b78f363d0cac95980cde96b5162828f318e5e96eb5415121ff41608a7bcc162f3accdc4158e2dcb3bce534b98b364b69))))
(br 150
(packet 8 10 13 0x14d0b7d0e6a31d93070c9ad82ed8eb5a6864a245db1e0f410c75b89913acf9a8c70bb5ca65933917254e562ec5aa269217f53989532b73d05aade9a1936767d249581cd321529164d4ec3316594997c5c30e8e2269a10e176b546986c7a08c70b8d65133118f4982c944c8ce083a1c1d762a5ae4e465a0e09155d42264c351cd686bb678678af4798d1537139d0c2644189942d8686a122654c1b51ac7a1ce56e284b70cb52abc16f1350aec5286d09131e8631c0cf4ad0d075783a85760246e36f5de862ecc3abc1d5e851435b82467a2ee49a1b2d4a25461a9428771b3d241fd321fd1a2667330e7f5918650d775783aa59329)
(packet 7 10 12 0x25f111435b82de0f055dca466a52504257414c5975349455c41da56329828aed654d51c41e57299bccc1ce4a1ecc71599292598ade8e19e23ccf17ab599c95ae2632519311262cd26a888c782b05864c4b48b7418cf0bab54e8b5414cf63c9417ed250d6f295dd2c335112ca5959ab6ca5861829b252cf25249582222c151b0d7a0c797c44508af9e85eabc50eda4f696bb4894354ca59339)))))
(br 130
(br 138
(br 131
(br 152
(packet 7 7 11 0x5faecaab1c42ad44dd6a0d224553cead50b4914651d7654ca9a958ecb1725267e2933715349955a4cfd8f1d29e9481bd32b70de5bae4c765b347b9675d8c1a66c758e92176b7a587b89351ae45daae8f2d1962643fae46181ad06b740956c15193f0a161a968f0b79faad76bd)
(packet 8 8 12 0x65c84658bd1969bd1c90a524a537a4ab5ee23224275a083aa8652ad12f1233707341891b8ca55af7618b8957a6cdc65c8465855cd2c3b8857adeca1434cd06afaaca59b4f27e2e34b05c5434bb9abcbd9a855af45ccb42b4b3cb572bb25e2ad61968ab2bc458a737c655ac7a0845822d225d5095715655d3fa693f55e5aa195b1e92286c3156c1156c7056d5e932b133a4895aac57a4eaebb94c4c4dc61abd3f94855e82a4ae4aba922e54995d842ac93a1856d267f295d84b557570afab8aadbc4b58657d5e5225b6f0936195f57a4cdc49aaa56c54d568216e1575b61d965216b2d6ad619bc30e6e44d56b7a4cfd8f1d))
(br 151
(packet 8 7 11 0x20e7a27b577caec17abbb4a97312ae142838c8186d77bc64aa849b5eae81a78aac0e63371ee2b495b0450e56f7668b4c0cbb94f7b95b9fcacaaa96bb98933286bb89861b0448569a1aaea5aedaf29065a4e3244e5224c53d265b283030a789aef1610aa309366946cb066bdd62bb0a3668123555bb360629d76bf4c8aac645de2c21d9eb552c8c96589881a2c949fe9ebf99ae4618a5996a5206618aaca4da850b7519869916e28e0665828d42492e6c206d61a4ccb28ea594b7bc0d32cd988b70d7a0a669fa843069a2c341a3d5c1fc5baecd7a0cb626c7)
(br 101
(br 152
(packet 7 7 11 0xb3ccc5b965a3dbc2ed822ec0b74ca0ed2cd7bca46185b90f7b87bac506a91ee43ca99ef0342ad45eb054a8f1821523050ea581aac3dd5227c3cac59a2f41e9767d16a5dccd0a1bcbb0fe1ee7f37b353251c9699a9960ae4a38bd132b70995bae59a28c5b8755cb35ee4ad4733433532b95d93711d5cd1d8f61)
(packet 8 7 13 0x133b38a0ac343a3a1ca09039594d09321dbe66b715e7b843ab4fb6096f29333257610f7378af33d5ce60b6906a156d5c870294df572af4356bde5220687559334648c8c199ac23e519ab9cc5283f8a952a0dee10ea52dd5e5a45a5ef4312630d5e2bd6f5739ca59a0cf5a85bd059a791461332cab50ec10d63987515a4b26735438735babc9b90f94849d242fe534395bdd734f2c218eaf18ecd4c96128f2d2489e96b9b99aafc08c72a6af16f2d2662aabcadeaf37548c728e5c857d1d8f2b9085dcacb0a6e2dec614aa9cac50d6f37ababc54a8e2f57658c2e55b571565bd356a264b72958f2da482dc6f30eaf43024c9b63d5e6e4cc5197757a1cb413763ddd4a0256aa6199d5c53e662aeaf435babe531d))
(br 96
(packet 8 8 13 0x5cc849986bd9e5a4b6c258521a793389d040af7bdbec24ce261aeaf2ca21d5ead2965e6ca083b7b5ec2bda7ca42e8ab266b909955974449619482d8ca8b5cb36060ab586ce58ecb7996855c3d330c3478a311ec32a6bbbca64999ae2dc99d9d77295ecc4037d0ec2b75c9432562e6876126a2e53d26f2d7c82be7a838c8b719ebb30e536d6b861cd42be6b19173211192c2b99a9799bd042f5ae28666558ad518b714a37a8429cd258428eef6d52850a0cdead0d21075d5854abd61ca69e4646385c6976196d045e98631d562445eaac578bd51a0d6f2989d5c30cabaecababeda30d9a11358d5f2bb08abc4c4fc52ecf7989cb6822ac2dd5eb9909371862b55eb9063b0d5e20c41b0c63a849ba266babeae4dc1076d9bb5e06a516e1ae759bb36334d)
(br 91
(br 166
(packet 7 7 11 0x2b5272b26e4656a232ab5db5c524a49772d13f55cad8f131f64984855795a5a2fca798f8799a4ca79464cd193cabd724649f8a3ab8a0a335757d3e6ecd18e5ac0eb79639555e667579b93f50e5a14699152c72ca638cd57ae642484484f2ad0af0a396dbd57031722af2b578932d423cba574ca264faa996849cdc0a33ee2e26ab9fb1e931d)
(packet 8 9 13 0x968abd263a112d7167b4a4662bb112578b4c3c21d1c4485b54852aa4e629290dbd6157c76064c498d941551223c892422931dab9ccf216d5e141449315eda456d2523615daaca4957157498e854903116d742ad42cb3f28f0351b3663370ea11e438e88924c2c26155c755e4841bc489f54951cc5ee2bc2445ba0843133615fc0c5e8bdada06a30f7a0838afe66282795882be82790754cafec29366ae455437811e5dab9bd4a738e85cdbd1d5785952698cadee2bc27f5b8ea8c5787bd857e9315a55d0616945b5e622c28905199516bf175b0aae838ec0d9a2671d296d7103669678ecfc5097f25aa3898a11cc10d22a38ed5d7729))
(packet 8 7 11 0x4d5ae495dcac27cb52bd7255d862af2d2ae99c4c1566f96c7577410a0d5c55a83035cc842ad6a0b77528ea5aaf615d855ad41228f0b61e43c9bca6b95dd86c655d338982bdaf0322e2f2b0cb6ae9faee3b491ae15e93093ab9659f89f9bc585659f8932955f4f39b0d9a06f39a4c2ec4c618de55e26a72eaa58cf0b949c845c8cfb6a46aed75d857dbc90d246199e19ebb37d5c2bf2230e28e6b77b08c35bd4bb2d3def29))))))
(br 144
(br 99
(br 152
(packet 8 6 12 0x2c72b0f31e646d94875fccd2f099aaa923242ace62ec5bb34c1b2d6455d260e1d44299a2341d532cdb0d95e73f1650b3a46c725968cb20632c65d86c687adc998771ec518f70f07517ecabf4cbcd9b47097a6e063356128e5663f2508d0bb62cb6b30739d2c14a2ad961f77f5b8b92a4bf83d8e5656c26cc31325960e932caf3c3d8e5e2c2b5c0c40ec3631e6bf1615fe0630e7330f99b1aae8e043b2c19a8765bce8ebf999070b78f9d4295520bb66add32c50a962a66304d781ad6974d)
(br 142
(packet 6 7 10 0x2fc15f07294a68b70d2a5bba3461b3d575729b3315e55895aad6e4acab2c64ccaacae9acb52d1c12755958aba4955093aacac5bce61f576252ad24c4f4979857adc5559a2b6a325787399be0f3f)
(packet 8 7 12 0x14dabcac2eea6dceae14a8b30e972f05d968c35684ca2c37a4e5e2d52d0754588549cbde60a54cb0d8214630e9a5f4a39f9bc1469f9be9a314afa5adca0a9a23eaad36fa09fabe9b011264cc43abd96b18c893093379d481b1532a566d8c79903116f3528996088d266f3080975224b443a85e6ad14296901929250eef324af754a944582354373aba6612215673549be7f07132458489365a2841bcba1bcd73ccff2d4a8aba6647e7e4ce9673087348953aaa55a27e4d0a93aab50f27e2829f9d4e72b46b05864ac1f7333169ab70de32c6f5b8556ca6f61c1c1be0e1bd6e1bc56a85e624a772bc92bcd6a2669365a959b59)))
(br 92
(packet 8 7 12 0x2acf307765a9479853bce62bb196197592bd5a1598fb0c2ee8298d0e5ac12923042a57f079f88d11a37ab46086f56aee86176176cfa1ab461b05ae63426d9e26cc3a6e2ca087dd267f6fa7943524a1883a5ebba4a345942152667aed96a4d349594da1895d34a3d0d9650c4ccbe61afe0f2d98bdc1965b92d4757f75548525e665dd56a32d4b0bb4692b79a5f490ada788b05addd5a5556eab8ed0d9e2d41ef2fa4a14a1824d7685a4a34526872d1e611b592643c92b61a1c766250c3cd0e4c56f3314fa0ab497867976d7a1cb583030cb2ecde20ea35f851a248b1ae65b053e2bc3b9968d045a657641d966f588c1099449cc0e743968235129b60c0c4b66641cde1bd3f589290852f8aa891626f4ca8c608894c82aa265a4fca7ccc5fa25265843aa24448a7264eac181a2c49abd6ecd)
(br 85
(packet 7 7 10 0x225aea519628f2d92cc49288927e528b744d668650c92cc5477d1438e8d714796c94f398aec52843ab450d0e8dac8c5286a3a8c52d8651e868d98b043cd57a59579592ba7858d475bcac152732bd6e185a4adc2656eafa684a4e6b70ba2dd52a567d0e3a29ab753c4b64aa6d2c5be9a29c54889488a6dbcb539ade3b4325ab48a5a691db0d1e6303)
(packet 8 7 13 0x5bc0c1234356aeca59435d94b067ab6db4381b0415f430d7a1b3e071d19640cb0cfd7e20eaf5882beae2b4c181d0c554226de5deaf61a1a7f1d056d9460db5619f8c38a3306fa89a1d644fd2641c99a875751d3d6ecd0aeaa50f7b867a970314f83856aee86f7206c1ac8bb12d4a81a686cf56b05ae0afa18aad0d9f038e883982cb2ec06f9fa1de614a7732c4054ec1ab837d5c1a54242926890a737a949a820cdea713f37a1eb2c1a1855d5f430abd0d4f9a94a8311d9f9be0ec315b55e82a5907127672c31f9f973122538bb4488b27f7f569bc818b0c74568a960d66fa83a1add9a73))))
(br 135
(br 96
(packet 8 9 13 0x1692a6b4d5c66c7c0c3abaee573d1ae42820eb33717379668a9d0c4fd1f12aa9cf6af595dcb495861d64bcaf66a5a447c46aed8666d664a137ab861ae563a1b5e5b0124a9e9030b95dab6ea2248fdbe5a494b92a692da69e54d591769ba0c449764dd6f0307fab9572f906c36b8a3112bd0c32ca810ca75accdc1d68679879a6c44a8d6eb966d0418737ab94b01be068f4fe7a47c8fcfeea23f3f05baee7b5796b0c47d8647de652d6992b36b2186d7a7ca41962ec55a265b59a3832e5369a795916994b340b7448b7c7da652bda58bd15981ae45e853c0d4a16f035cda49b86b96f6fa08adadc5cd8e8f2da193702de07599fa9602dd9a899fa9703b4ca4aca866395b9bcb5e731)
(br 102
(packet 8 7 14 0x2c74108fcb546f928329057d3df3371765051d1f2596632d9b82c741207314b56ea305bd065a4b44293228c9f0e6b71aa26624d4989ef7509f2dec72d7cb2d73431379691f31c5acb5b0c5baae1871fb5c767f37a081e56f1d0079aaab6b739e267e56e5b371374fd321334703bd1d32c596b1e6252d2d16e81a5a52cad85fd6f5981dd6633f94bcc9b94b18652d8e0c55f92c2fa0e6f5d948a30c5a0b1c0afaad2eb232c6292b17d06afa7ca6d2314a5aa416f71accb44deaa31559a38acdd44dc0e96c7028e3e1e66199ecf4bbaca66325)
(packet 7 8 12 0xf307dab865ca42bceac7aca942dd324fc9fd2457c958f1d24a0f39fa4b498ead4089a4d6e3a31c998c79faec56e829b95b4dc5a98e2eeaf3fa4c745d9472eac563cc5e609137be47c85ddbe82b716b631122253fa4c74b2965b785056e891479b98a99548b91722dcb36f064ae596855a9495dcc6864dc57952890c5a48ab31ed2d7143a48041d8edeab44ad454b1c63ac69ba3cc64b2d)))
(br 129
(br 150
(packet 8 7 12 0x12fb1ab32506b82c379a1dbd6f4d44c74a69e60ab5da2455b1463a964a172b73ccb398f256b85be7ef32c62ac5ad9d9e2eeb79fd0ca38b7d0d4751844a82b754d6a256a3b158f4d8ed240cf56a442dec2c1a19370cd1aec59b8b74dc9bb367ef3ac89fc7c292a9679499fd0e3b2916fa3858522112a52d4e6ab11254ae68616b4329b47659e64dd5328e35cb1caeb230c8eaad9652c95a97795bd3416f3f51d569bbce3e2965c6a621c6bd4e876710e3158e2fb59324d7a5c7c16f4b3ceb25645483fad5975364cde4b31)
(br 102
(packet 8 7 11 0x27f2b27e13779cfeb31f0b1a686bb1ed32526e6094118337928a3cac32d624ac329d6b337a6c64929474de9a172f39f9550b74cd351918e16f551e6c754c969610ecb286b7044ade3a3ce66bf11f5bd2c35cf3a5b1eea2661e697d2d8f25b4cc4554dea58a58d757cdeba50c16f57a1d66d24dc29cb7a1d5c28d939b8a52d2b7a1d658212b2c258527435b943186146c55bb04519336179d667e59c5193317e5ad335bbceb33f25e31dae4fc266835b98f6779d2c50ece28631c19d06b779d9c63aab2fa58bbadd5925ebb0bf439772cf59282bed2d6ef39fda66329)
(packet 8 8 12 0x29a26f19799375264a27f1914933c3cd358f2b0cf31c67d0e93258e85be2c79ccd310c75286bd2cbd98c96d2b5031daf85ae89593d6bda64a1729b93d26f5d09bbce7aa50c795a6e8dacb0c92941958619410914696b595b9d66ed78c85b98f370b79b8ad12a5e88352da6875724a47837a967a2ae1bcb79fcad1a50c4a94a5ce573d52c57973958c716f579bd75af599491f1324654ac723227f59948b7ace8cb1e9a8d15652e52bd06bd2e4a54cac9595bcfe5216b10f43ac8d74fe97299e82dd132513fa9a97295eda662c1)))
(packet 8 9 13 0x6498f1912f52925acca46593147892cc58e32c32d9f195c943aead448851beeea2b46384de3294a851a2872932d5b596185eda44d85ecdd86f926e4dd0614aaccdd8719052b0eae186bdb48afacca5ae152a3b2e62c126698933137315c8c313799cc64a2c4186ae1d71a731313a85bd5d263053199ae452e0e988b715ac315b3330856b2c56b0c9fa4d62c78c898aec305062f686d705fa4d6e0e74315941cc4ad619072b4b71874fabcfc2fc98887a7b2c24e9e4fd4f5fade573394b34176f933d2255cb4d0e5e18ef99294915366b2c9b8ad4cc2927d15a2b4d2a161cfe0f29035e965abe499b158e35e6f25ac8bb17614b5395899ae56f4d05fccd8e19e2a5874d16ad70aca956b479bc96632d)))))
(br 124
(br 138
(br 137
(packet 8 8 12 0x28f2529259463d267252450d233992ad45e843bfd6e2961bd0eb76385da8f2527f2f5f8af59c6295a50d764e583572ce1699cd0eaf2555d04a0953958418579f657491af419489f8ababcaca58d7ab94b28f499a82acfb5795b069a126c714728f3349aec31e8e6b296244c141b5c05dd4e935795848ca47bd5e8231c2de9e31b655c69231d4b2999a864a5345347fd7576bd0d76394629aa11464192a935dd5e5f190d71435685ea456ebb2ca9c856a7549a1b1e5235ca4d1c2ec5757dc1abe9eb72925268e2de9f3908b5b845b5c45add8209356a8ed72ceb75d8a3274b505745946a163d0e66fb)
(br 127
(packet 7 7 11 0x9cd0c5bb0c19c7f61abcab96a7dccc5b9373ee662ae20df7330cbb989313765a0eaf1957b342d69a0b6d5e7b19282bf92866d5c18babc64fb61ca67e0cd2f4cf5717a143195bd8c27a6735e32133410d7bfc66c69397829339a386724d6efb99aec4bd4b4956a29b35129a6cfc4ecbe3204e8cb56ac687290cdc0ccdf624a5568697a4d7ec7)
(br 167
(packet 8 7 13 0x932bc19e91286fb143b6841a5522b79481e487c46867b27a4a4934aadd56bb09d509294dc19ebba1bece616e07d4e96e51509574bc528e74b5eca467a1e306b2a7ab799cdd06c11960bba1996950ad60aac65ad4e6274b51114e87f2ad5abb49ae44e61e08795a57509ce6e43c4450f465322530f4655a674e84e972990f79499c12cfb56add764cc99c3c0fb3fab4f2672dc275562af0f15787b5cfb9bcf4488a4a849b93741d5e324d420eaf2987bdd82c31337d9291337d9375ad356e2dcbb16eb5ab8949f6c31063ed8620ca53db042d25154e66267375a824e52832d6aeb7578bf0732741ce82a541b042ed065c95713941c3c9cad4e6b75e8c109f9cc3cf70a55785796f3915eb53e857ccdf6730d615e5b9f61e43c5295f695fca42dce6136bf49ae596cd)
(packet 8 7 10 0x2328790f9bb04157376382c556bb3dd5a930a5638cf5d82dd2b5715ac75592d0ab968e6c77d88badc15b354a98eab87d0c26d421429d252b721ea39192530faba96ad5d89d1f6285627bab58e43c20e972d13a13a87a48a19119b99deea160b0c43d3a0911234b5e812686834aadc4cc26d5a4eac5f7615d83dd86a158419f2da1ae5823ecbf25a4b67a1f73925a7dd3656b725e4f61e146af7d92f8c94317e9cd4e5a9d0bba1857a1d9622c96a8d6e5a8bd0f76587ba456e9312f8b849cb56ea35fae59b63))))
(br 135
(br 150
(packet 8 7 12 0x2ec30c446a6bb4acf45da22f758c2cf475189555cc4448ab65887428b79c82deb273172136c1d666e13abda3a8c44839d954b4388ad46b8af5184ea0d8658d961af371135313e5b889a9a8caa8b7a389babc9bc5eb2c39c84caec4cab618bbaa8e8e0a344adc9baf42746196efb9b8a563a66cb311065e8731714385363b0c4e8c72d50e06763d049d4ca8edf63a1820d869cd64ad8b5aca252913151843a9410b47988bfada8d12c70a1a0d7e27d761773d26b432d8a1dc48fd64518a1d966f3161a75e6cd)
(packet 7 9 10 0x4a4b6b5d31094add064a576c1095d8d31216ea28d4325739a988cd5c95ce66e19632c60add874f2969f860adccba7bcc083abb141f586659bc20caf62ade9f3994b343e89d305ae988a31064dd3294b0c5663f430a1b1e3e53e53391374f8619cc4fc66ae1dca1b1cabcdd322734f94b2c3059626e9f2ec4dcf2c38fbcd9b35))
(packet 8 8 12 0x2624453ac919652e52266abad2a503aa4cbf5c94b2275794dd632cd1ae31d4b898c7296bf296658c32c649d9c608c141b5eaf1966cd414b5dac8831599bd749baf632067ccc99af632d70bd09fb797e9d89aec0cecf08733af542c3a585dd2c5d826d774b63c4d6a19e5e8bd49b5c4e809394dc5234f0a3b888167d655a13b4f5eb0e732502764a8f142995e8bb067a7687253355a33c21c8a33c39cde329d186d72d42b483a94b5438bf2d62ecdac85660f190bb518b729b174d86591131d6f4716e54d972b43ad6632d)))
(br 129
(packet 8 8 13 0x29b2127e5e937a6c640b72958369acca4232c15353aaa8cf628ab4e6b230454b24106871064a5394ac3d82bd09b22ed20799ba349caf58267ad5ae4dcbf08c889b4d656e4a494c657ac10a90d6bda094118e62da49ba4319a686bcdd2126ebf119658894ad6e8726e2257ef3ac88c8c120c579af0f05d62afed35994a959b2510f5b8638c78cd354a14765a74b95e94b17aa68b4a96834305ed363220e862dea74711119a4e866a150628e9b5aaf5820cf45d0ca1c3c88d1d4b6d6bcb4196cf90879cfd7e094bce7ebf055ad67f5da089fb3c9f851cfc92d769acd8c94706bd9ccd2dd0631c2452a2ce4d51add5743256014a9158d56c7bbd9e86cf0a5a199a2ac5185baa58f43b38c70c7b3a42aba3d34a39332d4528a1d4d6a2ef43b3a8caa96abf17250e52cd5bcfe5b1d)
(br 135
(packet 7 8 10 0x53a7223577592862ac50e97399aaf582c30c921d115a816e8796ad54a15946c9494cb4c311e2d64a08da9a167a61899272949292964b4f4aaf582d711750d4a173631179c997595892b257434e57a2946bb045baab39948a1adc52953173435ed8e5a0cb8bd65290b751937197598b9415e95917a4f5969d18a2dd2b41abe536913a5c57a10646adc20e9ebd94b064acd)
(packet 8 9 13 0x3ed32ff0609feb54e9193fd5b25045b256b2d09315eab0af24d573f838498a579cfc65ccd7e4cc0e6a5b1d0df619f430995bd4aab15626b433155a7919233d5ab52ae9984d52a4d5225ab3c61c1e86156993267ebb18a33d6a2ac649437d9470735bd0c94aeb3f559742ace6658775ba654aa996c748c8f3638a92aaff1554b5e6c712b96ab2fb0af2fd8e31c32cfb9eabdff19a6863c645c9067dd35620a565ccca6cfc4f463d0d4a266b9a6bec2a5e72d8e89ed549fcb652cd))))))))
end OMA.W315FirstRed
open OMA.W315FirstRed
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro r h108 hp hmid ex0 ex1 ex2 ex3 ex4 ex5 h3 h15
  refine closed_to 119 (by decide) [104, 133] [106, 145, 141, 157] (by decide) (r_init := rr) (b_init := bb) ?_ ?_ closedNew r h108 hp hmid ?_ ?_ h3 h15
  · dsimp only [Bit]; decide +kernel
  · dsimp only [Bit]; decide +kernel
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl
    · exact ex1
    · exact ex5
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact ex0
    · exact ex2
    · exact ex3
    · exact ex4

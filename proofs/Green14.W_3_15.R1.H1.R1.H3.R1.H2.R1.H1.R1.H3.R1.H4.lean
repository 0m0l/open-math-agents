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

def rr : Nat := 0x2000000000000000000000000800100000000000000000000000000
def bb : Nat := 0x20022020007ff400000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem closedNew : ClosedState 218 (rr,bb) :=
(br 124
(br 121
(br 126
(br 143
(br 155
(packet 7 7 11 0x6ba8c16333b3512016d652e17d4689488828b5ab305998978ea8d9e0976796ea31558bccdae9b27e0e70f1121dc316d65f9fa8e3a16b5bcfdaeab23a668c14c51d4b8950b727ec6cd1630fe9b66ac61ecb)
(packet 8 8 13 0x1272561872b9fc14519194b8c91370f619270955aa7c4d5594f89cc745ad654f0f25d7614ebbb0a7444e6a44d555d84beaebb093a367b6f1bc4f52b9385ad653d99a5e3228c0c140d8d3e3b89aa7ca189fab99e4ebb0a75189f0468ed3e6711a60a9c53c9d766f058577439388d2d6660cf4acd402fa5502bbb7cf5820894dadc4db3e7e978284152289182a70a34db0c13f6366962cb2aa2566a05f4fa5e7a2d5351599acf53abb87ae40e70f44d6e44c20a6bb19192870539c9d821cd2d4e417daf2710e41482a1dae1230522482b156f3f518b720a44cb453a7513082cb69225b49a19352762627c96a869793dbc4b4fe4d53d119358734652a9d53882a54c1095abcb4eec3056d5cee25c4167a8d60ae576ab))
(br 153
(br 135
(packet 7 7 10 0x8704f97ed68b0bd5891d1315ece53a9b0a35889b5385ea9d721652eaf4b7cb53ac305ed158a4b51607351972a74dadc8c88ece57a4f49ed665a28c971868f22e27f16775c92719b1708d3362e8522e293094788d3253abd13e5655b4a89751cb68abb047dbd2e4b51a26c69b353e14f46a7d722d4cd075aa87f66a6c08d5da6da61173bb4c45cee3ca7d9b4523a1fd9a234cda2a3c235762629b69ae562cb)
(packet 8 7 12 0x2d4aa9275668698a5c1269795b4c25d7a176970d3a7caef3452b33716e0a7af94ba3a3da610ed397896d1428aaac152e04bae53749d559b2b8e85da5c5266a27ac9b0d2c4f9592d68b67cde4f090b2d1c45841af586159a592e915dc9e8a514d708b67c9e6e10ad3274b109d358c3959491ae934588e96c8ea5d77271494b955526fb2f5cc648491d297095a88ead44995996cf46485db0eae13d61d5e97614e89ec648ead45d864c252e25c42a9c65ab33d12e4250ab169d55723144d95926d46d715f5ad1d9585e96a9d4db4c4f8a6c250ecb9b89eaec5387330d4613ab90d64d96c35936975dc649c92d9e962c90b1aa98a30cb9c08bd0c39eaee5a29c51902c5a480af6b27d362150eb165b4e8b17))
(br 158
(packet 8 7 13 0x14384cb452ca3aee4b131a632e962ac8f14b4ac265b1726a23d9250c23d3ac98786b283434b9431412f8c523d769355c9ca3835ceb5718b4b888d71572508d2af4188cc626296254c584b4c565a65b697258b83162f4b0bb898c518abb82a4e4f6112d93913af8a5c9c2ee4e16e8b2e698aeeaf132965d8bb6590996c3e8e34cb1aec5a4a4ae60b139796b25e8cde40e72b69a329316b698d342869da579109a5a3d763258b4905deab2b69976cb046d56b72d8b8b6d1c2ed1a17bb6d2e33131314da8612a46d562f2d88d145c8428c27d05de235595c25a643d9a2ae2e5ae25aa3a5c9d9e44487b349392724f2ba485ad56d388c258b37)
(br 163
(br 93
(packet 7 8 11 0x96d1455d73190b0a86620c71dc48a3ecb8b8c92513182d8428e8b1937c9c275a60d361d165a28c92d2e4f1709d508c59c85658b730c5b9ab7571421929da2d2cde26a98ae49884d9bd422635749a757f1326a9693508d88cc5724c44d44ed95864c4b188909a4c9c5095a5a9872d63896c643991a96cc68b0f)
(packet 8 6 10 0xbd51d2c35e971909da594b63c4c17b6551882dac416d683232519195ad2d172725e49c4eacb2518e31d4713a58a344cf62972f18ea58c352e2231e1f271924150f04ccc56f4b63c4d1628ab71872729652e2e1874b88b4e56c513784a4e32c65c1430ccb98c3d9a2f410b3188972b70bd2861ec351897cc4465972b19a28b3922ecd4dcdc87917087a5cad869d111958a5cac24cc27d8c8abc650f98ae5a632c65cc48ccbc4fe9643c1f5424e6af4b45c4cab87d4645094f0f2222628c87eaf4b45c9d8eb1))
(packet 7 7 11 0x25d77430c792d2c31e973f0b10b19bc642d45aae52705b5823e8b1905ca5e87055d8bd2c30928a96c641627da28a2c652e2e4bb6480ca51a2693614dd6b11a5c9c4dd8e55cc75d853d77571774b8c8276634b16ebb27e27e6f52e92c78986691355c3c4461f3714b1575fa1f45296282879f941abb1e2731149828bf898d39bcbc668438872ae134b88cad8b5b)))))
(br 132
(br 148
(br 122
(packet 6 6 10 0x14b5b8aaa1563050c34fc4ed2d46bf14715717a5828d9abed2cb2a7b27829332eb4b49e5abb139157279b8176268d11a58b360a2ae5ac706d4a92b5594b4f54a52c9e8bba5aae4ed3)
(br 150
(packet 6 7 8 0x2aa952b60bfa1dd58ea518e1f6ad27a56b059e24f435dc14698bf4e85549b4689b4baed6e22ebf0bf60a754acd)
(packet 8 7 12 0x113458f461a1443a7430d0a6397656c946290f12ac55dc745584fc92af34f46d758e1476155462a7ea196d77050a7cac9ec9da649c4f5625db15f624eb12664f64e5da542157214f93a1562cd82858b1c30d7653e1e2f287186bba589d9296728687a763ac51438e8a1aec6d62c1543650a59b84ace75526ea1698b6a841391cd431d9bb1c528a58e8a51cd2627ac342b4d8a30c93986b125627ab927aab93a4c4588b2e8aa9b55a16b9bc9ca2a8f1349b1c50c359c54e4dc67a3467ab542c18281ad2eb114a1dd46c320ab7073628959ceaa25673137aa893a14a59eac5a60c73d89795afcad94f6998eb1089a5e56b782a4d9b570bf4b9624bcb1638556664ce1ebb4955a11d58b4c145b3cce3abb10e6392f4ccaeb1d26a50b799982ad8294b4148283998ebf52a4c1fe1e20a9b087998fe9369ac59acb)))
(br 153
(br 142
(packet 8 7 12 0xd727a336aa63c1458469cf45a8399af7166d5657370cd5c84bae49e89163c9e0a0b766b5c50ede2ec2ed3eb9a7c9c16ecd19eb55c8d74ed9df76518e2b32b9b849a8c33d6a9d21e05d58d3df6c7b2a84529458284e68abb2caac8bba2cf61e2e4a68a316acdb2d8459cb75ad15f628c932dc829ae5bb343c9395189727263e9a9358b4e6ebd02b66e97828b514d639052d41f68356d566ecd588b92870509f5c85ed167b0f012e8697b38c7398b7162c7a7bed76cb105569371cd6a18f4f16e15acd63d0d76564b88c312ebb2b2b5bcd353b2d)
(br 146
(packet 7 7 11 0x16d3a073a5a7441d3b2d5e8af8a1a5a3deac94145d8cb9b829ab146bd5921ea9bc9e0ac724e5b85dd3c7316ebe49c1cd9e9cd1465b1d0612733e9a7319e871473994d4b50f450b3a1cb65da76964b4c714d29aa14b51620a932b221e5a8b95b3c2974d67b2e6eb517a2bf2b25e14b499e8c32357ac52963d4bd6193626e8abb4789ca4e8b32d8ed3)
(packet 8 8 12 0xa13342b59ac729ea38acc1c55547470b751d0b05a2882adc4e86956b0d8ebb0bb87a964dcb0d2e9a31c66aae6396b9bd360a023d76d33eed34d29aa58a5315f761055ef34b292fba6cde7a52d4f19b491f63ee92c720a034ed34d7acf43361f495ddbe6b270c92ae9d052df57a32caa9e6b252424eaab969b367a324a594226d9ac319acb05892e52d7b4515f137454794b11a975ccf5922b33d060af4961ccbd64d161ebb7a8c929a951928d03267b5f536620f28547af4a4ad4649ea284cd61931060af68b3d5da765b17)))
(br 158
(br 93
(packet 8 7 11 0xa5c4d1711d9aa0b2f0bd989059f85bcfd4b87862c3d4b8baac3159250d562972d8b81a6b2bd4b411ebd828acd8d7b96a447d89aaad8b69938a1c74a3947a1cb4a383fd1e2607fc7d1e872787dbc41525978b5a7c3153a18a9d47af64e34c7dab452e2e11d82af64eab3f88bd2c2364efb0b99796314b3c956c593c1547610afd0d6ea388d8e90528f2589853d7cd33145e9634b905b3c7513978b3c3ca5cb411b755f6b64c54b96bd421f3161b162f45)
(packet 8 6 11 0x24f0f21e2ae4f050aba5e563ed4b898459730593b3c4d64e33c4bd46bf4e895afd56c510f146bf4e88bafc7dc3e6e49c30e4f370a5cdccb3fc3d62cd12b4989394542cae0a4bd2728b2b7a842c146588791dabd559b37256939271f53135d7aab1555291d49e0a22e46a159ab9588a3cac4692b2f45fa4d4b37127518bd528a2cad4e8f01fe9e6bce54b8b81ae235752e564740d769b5dbc5e9263066b3793aad8ad3))
(br 163
(packet 8 6 12 0x226a320b27042a1e56089d2d13452aa92a2d4623c8310545cac63e4b4b93ad423c8393a2644df6c712b1275c8b74dd9a63cc60a26e43e8ab525e43e4ec77a8b717a9ba8d270d75eb4c0d35298516c792ac41ccb75a895c9428d7a3d451af49327699352972526252e4b614e9174949a8a3574bd92b4d0f9b8b71eabf1264e446bd6dab50b146aba294a35eb4e8a43d2f22725050c95318296b2c61e4d5f72763b149a8bf50e5a12624e0ebf9291729628e0b2724e2d697250a5ad64a9db094d293312963ee4e19b49b7cd5724b4496e618b3f5f9f71324a0ee919684c60aa14b5f727272162f529335938a12b461ab6336866396c3d8e3149891392bd430d8a2fc98c3dea9d10f8ba5e44c97d2e4abd0bf43ce62f5464bc83d2d3a4bcbca9e2f66317a6cb68abb)
(packet 7 6 13 0x20a1774b31e4b130b716e87226ab91d21d139fa5d6b2b26a536c231e5a2d498ae429b6b2ee7ec782c9c9ba5652c97aec4be0ac78992f25e3ee6ec710731e5ebb8e897ce4889378bcc431e270517e95d141577da594552c53aec3d67e7db1e273527e17666c3e7227482b1e5e5165617e73334559450e7395e8ab0cd4f9568d19a39a4eae2727f0f6bf28e22d309ccbd26c79bc758b5b)))))
(br 135
(br 102
(br 93
(packet 8 7 11 0x972f413e954088fa3cb44792e0ae796185f1e48fa5d3f350a3c166223f758e92705b82cc4998978fc743d8d350d1e13ac14bcd5321031f02fdbe3f3523a11b1f9aa753eb912e3b8f52764e32e3a2aaa314613b754cd6c2649d47d0c51e62a79431c54f5b88f61cce5ac715b3c85ed1d3a26c1bd0af509b99b4c1bdea0e66f5ea762e2041a69fa4cd53d1314784eaf5474793933069cceb232c2de66bdc49c423d7a56d4913f3d6993b398e89d0ca4aadc399120bf470ee9d308a1cd44e9314fa0412cee27ce6b7c1a145b93e2567a28f4f50d3ac196d1445d3647c9b1138fa058253c8f88f9bd6f5b9692d34c7b2c44796213647e6a9960821547ada665b792284ba6411b45a4adc0ee9b58b4ca794f22e810a323e0d6929b46adeb72d2d898a5c3b837d5d2f1f0854ccb53b29)
(packet 8 7 12 0x9b8ec17533ae44ce822f4a833a8c14c378ee6e4ddea73ada6c3c93526a96d8df6c316e27c4b858cce9f2ddd57227c172999ad8c564a55e9395a9395256f2d9bb2c1f6a3969721ec9f0ae9b5e8969ed8e20c7b0f58b82bcc48f15a8796a6d8630c296b72d94858e8efb8fa7447c34c26cf2cba28468813cb2e7b170cb3d58e265059b89ca6c4db2e8b47988d3272bd1639bb2c479a609f3fcdc3f9394fb4d973313605b9b9fd8626c9b99d971f8e8699842deae30d5b3da151f13651da6cb94ac45b933129ada8c4a56361860ca56e85a48b72b699a8dea28cadc7406f51ac73761c7df6c5))
(br 90
(packet 7 6 12 0x157137ace49a8fb012ebab145b1c7a90517a58bd6ba53e8abb9394304dc156ef596d1c2f4a4cd64e2f427d772d7a88c822d4ac7162cb286f52edd42ecc55bab42ed3f398eccc4d84e51d96a5c28e5a28e3a735589526eb1658970e69f1134fd0c2dce650e4e0de538992d25b410512f8b739ce5eaab09f4eae5771f)
(br 96
(packet 7 9 11 0x5d94a1fc222fb4fa55869d0ab9e85cd063e23ead9489f24e23ead61aac30e4e47e272913d9399624f798fae57705058d571f9e83fc7c8f84ba650ab95d8286731f23f3517e177479e821da64b977331565dc7eb32d4ebd49aa7a0835ba149e96994c145b6524f4baca6928fcd62611f9c91f9aa744585dda53a2748fa4f3755cf5eac5)
(br 93
(packet 8 7 11 0x93a868503250b319e9354c51af523a1a73d4280f28f99c74e2bd2fa3c93d889112231d5e8a7cd4a3a860e71115b9e839d6e237d8bcc5ea9d13a0f21e67a8fa281e57b4510a0bb312fa799e8bd0df1317a7911e51a26a18ea758a44ca3cf446a8a44d45a184a91b1db7a4426aa39e64e25c75133539cc25d425f13d8f9132b31f9a913223755663a79b788eb0d8e9d7ace428f05a184e6b2950b7d652aad292a195b50cb7058e873085adcf45bc1410594adeb645ca2ade671d4d933266a3266145bacceb20574a9576f1474294388d167abd09b5b98e20eaba1c15862fc55cf44c9e4478a0cf42de3f5b55a545b88f518a363a149ea6a2668e0e29513e5daca75eb2d)
(packet 7 7 11 0x42c1455bd45e8998a59ec74f5389470c5ad9cd278887db14f542a744cd3a47461a9dea1f73d3d47a8fb3d6ce3ec8eaae7a9d62ce40a7a7b6fbaaf6672d133829ea1112ae4ef54e8ab4742ad8af59c8a508551cce5ac7)))))
(br 105
(br 147
(packet 8 7 12 0x1229d2d42e5770525a17649696bd4b68b1724a589762c65651460a8ac513a47aee971111d11d4ed145e8852ec5db068b058c88cdac2f6e660d84abad6314a3af697458bcf44f58a4b60a4743360a416336523a669198b860cf45299a9382d5cf5b585dcf4a284b9ad2d157529774966c5e972929e13f4f6694fa28bd19249bd5392963d69b458382f68b1d0b928b1d5a93d18eb5ab8b95ec16322974918b3d4762f3310a7a8c3043d2e22f54e888a742ae22f5048c5e4a5667abd9c8a5c447acf482af58244451bd42e4a087da2a4e0a0aba5bd6235d11e8283ec45eabd2b29aa929f9259b83a92293a2c756a51d1d28e5d90535d569bd8c82cac17b19519354444f547473585aaaf455dd2e5a14b94dd427e965a45d5034ba4d145d94996838d657a27c5ad1ebb08f4fcac9ba9efb49c759b01)
(packet 7 8 11 0xb525ebd1ea618c38cc1c2b34595852b04a6aea15f42cc68abd2d537170e6083c76b6a53357e27ebf2ac5fc6452d9b174eca415794c765e1874512f8eca411e9d92cce0e25cab085488ab0d69d4ad14b512e2629d13f3d13e4c53b33a294f94b362ebb0c78e8b54766e2f49bc749b94b92bd49bb360e474a599a474853368ab520a7a8978eaae5701))
(packet 8 8 11 0xbd23f05094c4d4b828b109d5894752572937da8c4de0a96856cb5f652cfb20a7dac45883792f6b49ca626c7047af63a8f90123e47d5a52d1e7f20223d378f93144c5263b01105b096b9bc7ccaa37db0c2b6864a63e50e0e4f62e1ea9ad048098f2d5a85152e2e45cec34580825ecab0a4e53430c7a5899378459bc45a4c2c4cef594c4c0b5a0bd67e50686282991354fb04ac89198a82075a0a7d83755c851d849315a3d456d05326f037dd6d69f957a1a5e531f828bd1629684ed85262757b01051d16925165b170bd4e8b9a8cbd1453ba4e8f1329a1944fc2c69b6b82a3ec224c498de975cc7df6bb)))))
(br 125
(br 138
(br 136
(br 149
(packet 7 6 10 0x45d764dd6f63087a3c47a75762e5a77528e30e1e2ee1ee8f099fafc9f830e6e67b19630b7b1963b0aec8b823dae9316b51d4a7f9bb4ef62c73787cf42d433cc6bba190f16ebb618bb28ed309db6857cde6b6919e2f32d0af2eea68f5bad6134b)
(packet 8 7 12 0x7f1aea2aec61d1c559862845bd7e8f3902de7ac3476a613a5d98ec31764eaaa5ec768f2d0578c32761ec12a652d72bba7c5c2a70f0c761d2c698c7a18a3a0ca3a8ec651e7ad715e24d63519539e94714751a742e2a3619fc32d6acfa5c265a18ea301fcf65761b4c06131d258f4315e34c116573eabd962ad476310f5796f28d8f67058d544794627451a8a935e9e5a73d8ecdc1874d18739a593d27b4b5d939638b728e9c85b87f99e8f639eaec26ea9a758651d46c78e96309f5e9638ed249f82dd46b5a5d3458c5b98ea3b394da5ce42bca3aecfe15aab13f5594452e6e7951cf6131f))
(br 156
(br 102
(packet 8 7 11 0x22ebb2bc274a19957621c32b5cb7c5d469311e23e2e132d347c579a7177fb2c4dd5a2b4a38b89b98ead26e21d8ea38f8670952649fa1e8e34e2ea349887a2e24c439be6ea3658ad92623f7daf8266c66995ed658d1f7fcdc1ad02297372a6a5bfcf31757b0c22e2eb4f87d4d7645c63a6c5d9fe31c63a6d862c484b1d465b8f88912ead2c43c93345841a5c8b44845b1cff5da659647c96d3461c5ca6abf331335d932c126e4cc8fa66c7afa2e0b11125141ccc20cb647aeea70f57851916a98a6a3e9714d4bc242c6ca8b0b6af7fccd26b7)
(br 86
(packet 8 7 13 0xb5a2e7f28f0f067252b796aec58b1c43e522dc63d1e5a27cc32eec60ba5892ba594352ecaa1063cde8f2d16eafb6b5c61a2e155a5d96660fe5d98f4b29632c555dd8c5d85baecab338fbfc8b893a39561e447e2ea15889d13aab11f4eac58e26616f2d4da3ebb0795b8936b98eb118e177438b8d731c9fa3a8ece9ec7431e3e4cc4cd76b728ece13347eab4d09bd56a72da588fd342de3e16f5318675579e52d9e8cb47c6586d50b1d630923a2eca5aa633c33aec26d8651b1e8f290a98bba3a763a067a768f1db6d954252c1fcb64a56f532664756d29729b2bfd5e16ec714da5bfc519fe23aa163d1c7fa9616ac7a3a7a52c8ebfc51a9747b094e3f13)
(packet 8 8 13 0x226ab156af126508c758929424ba31c9318f1f18e24d56af3e834d262ad5e7918e31cc32ea863aa302e982799ea9a21e7931e3a31d0918f1d8f887a5220d828126621d42c718221e1e1273d44d02ab57adc4b53e2ad962ec47576895b87d2bc176932be3a890c73fcfa31c41abe3acb589330934f96f0913e1956e55c754629ab714632d9e1f52d2056f0916547e9affa588fd34a323a2bc99b069ab789ad451e5a1febb11f7fb3c6b88142942c34a851e52a10c31567da6c7e2627ec70d38e8c737cdc21d8e17dae0473eb1c8fcd55e50cd74dc4758f1f61d7c5d8d718ebb6188105d97dae0ce811bd8e510a5c7d8e6321d421ae35d0ed31866baed274729230c49aeedaa2824e8ed32c651686bb8ec5d469d)))
(br 161
(br 101
(packet 6 6 8 0x176c1078c2652b188763cdc16f3718f4f9680b766d8e8f378ec3ca7a3a1265a96166d3c61ec2b1c768f33)
(br 96
(packet 8 6 12 0x67d1e6609fa3c9c7fa8f33a6c4ca28aed064e2574531c5da8e5227499861a7482ab6c34d1fe53430d46ad93d043e8ab146c34e8a356ca6ca226c516e1576d529f44ce263fd560baa361a7692a118649c7fadcd60a3d261e28e8f51b0d3a6795343c5bd14292aaa445bd1697290478a10768fb99bd864a68f270ce4f889a0cf123d6f335daf406952c9d460b69d638d74a59e31cbb2834fa98d74dc4a499b5ccd5dadc6bb3c0ff638790f09d5084799d7b2751b0e8f2d)
(br 91
(packet 7 6 10 0xa518f1d1335d8f1256bb33d8c2ee560a5afca54d99c241e23fd9a8b19a336de5368f0999a4c6696325667d2c58c84a4dff334b851e133309399c4d4610f55b5caf90978ccc4ac23c83afcce13295daf4639132968b9490f21ecd28a30e96516c6bb9586394d66bfc5a4bad9e26b1d1e67491535d8cf1464399ec79b84751f47998cd29ec754c11ecda9aee1f2d)
(packet 8 8 12 0x335864a5762ed1619b691e3294ec9c669760955ca759f330cf5aa669a8f194cfc518a361839a8d7649d8e1762ee0a67156a31d92916a1cc6bb0d772b2122ee83274788789d9392708f67ccd296baec44e8213b3313f89d3541c0855a2c3ea76d2c723a156c722651b0e52f1b2a8419d2620c93a3c9e93f94861a3c2c4a361ca64e6f10649d1f4727e2445a6528584a4d76bd14b638c79a85364ea3499275d8bb1761fcbb63b0ea624ebb27c2f57658c63aec93a4d9a23b0f1261e293439694a53b2751b0e8e29f3331d9f2d))))
(br 166
(br 91
(packet 8 8 11 0x61862d1d473703363aa39bdbc30576177b7a8d3d8f9532aca2b0ca28af55aee5763051cdd1394a5635d371762ed5f2bb292b19f0996913226c713784976a38fd2c19ebe5268e3c43cabecda789322680d7e3a0af66c0416aaf8f8cda7a4dfe4b4c0abc51e2615f5f8eb1c26e3af10fa1c48b6683cc7cc622c9babc22ecb4f49bfc4a25b4b1058e91378849c4dfebb17232d1620b1d968b128c809855ec7ae862a8c3c55ac70ba99d2d3c63a2b42f5368584aec5695f215762b5552975384abe522e4bd09b4ab346b91335d06cf0993e99a8f851b1c8157b141758a1324aa0ca29e47f91e855e8ff1fe9525a8166aed8333)
(br 101
(packet 7 7 11 0x17230b4ca2b04172d3a7cb44f4ffa594728ea30ff9aad6c71f03fc87a385abfc978ea4c8e8878bac48e9fe9f698ff057b0e127fa7c28cde2527f7fd547fd1e97370a7ae42ee9e9316b37678b0a8a34c31ed305a7ae429e7f58b368f33)
(packet 8 8 11 0x13330c93a7ca598e172cf999ec1f56a20c3cb0d5a66a3c9ba2e4dc568c72dc7c5695f2761a8c958cd26ea35e867aa73745e5a2ec99e0422e3dd3ef32d40df430c61a8ca2c5c6bc4e5233c6bb0c6b9172d4cf6320b4595828d7a3027f57b0e4e2ac9f026cbaad63b0c63a2e24f3731d86a38fdac519631771309b3d91f336791f0f151c9ca499f3311f4ce129b26651b5c5d8ad34ae53e07d8caf43365a8f9fcc715a039944de9d5084ea3d7aa361d1c618b2b0cbf176a585eb4d4ba3c4e5217617b454fb4c3388f9fd1e15e7f66b0e4e47c2b537132aa8f8d789a7c6b8790ae7d4b89b3384257695176cd47af666ff)))
(packet 7 7 9 0xa319e157535783fa8f632127fd2e7b1f0cda9851ca5a64245194f4255b29a58a32a6afb18b705eb368ad319a47c7f0c32dd9b8557d8e3b3723a4749323a4750994adea617b4512634ca558c745145bd3c8749b368f33)))))
(br 132
(br 142
(br 136
(packet 6 7 9 0x2ac8fadc4e67a4e63eaf15f062ce56337a38c3156a318628ec7398fb1c25d4a4bcbd16a5ea8e8e4bc28eadce66ea362b4c54d459e8a32f4c317ab7a38ff14728ec73d8f847d6f63958bd2d65ebb)
(br 101
(packet 6 7 9 0x2ed2f27267852a4cc743e533714630e1e12f3d4e49ccdec71f0b15782bcf6b12ec9612658576bda982ea38d9d269712e106bd5dade5e0e62455abb0751ce0a58ad59f33)
(packet 8 8 12 0x11f23e276521bd56c526e3163e2853718f1f55d7c1cd6a1ce9a25432a52c5252a161893ad52949d1c24dae35e664b418e8e96af4788a514abdb09614f6529393cbc4a55e51c61ca65a5d47fe14ac85dd1eea1575962cf63e30cbb16193ca424487a4eab21e43ce6c35daf430cab4e8c331ca3a66bb94cb68606549a8c1277b5eaec17a939699e2c2bd1729312647c5acf5dcce5ead0a1a7296d1ca98c39cc7d8e33c316731f13d4e63ebbb184a66ec3129a3dcca39775305daf68f438785eb34b0827c96bb5ed7c498935ebfc2b29eaf5761febb6687fa555525a5ed656a57caf9ee0b4d15f18b3db285ad363f390f1ac8ffc08bcab3679695f2a7678fcbe66b7)))
(br 130
(packet 7 7 10 0x4ccafa97472662662f6cabb94d0c28f295157a28ebb5245268eb99f945526672f13d4b54d5d825aab9ea52bb6184b69a2ad2961aed82266b917a2bb470915eaed272997c9c17666d2e6258c51d2e7a13367de44dd9f3d18e2d6962a69731ec60b59bb3e66cb18e31c2d59e49a5d5a52cafcccf6b7a68bb176a3292a9cce5f1f)
(br 150
(packet 7 7 11 0x95a18c7a696ebb0b7978c72de9b1f04469b4729ab72ad762dc2de8f4d16e09144add0f2f8f815acb43d3499cbc107634394f51e5656e5f1167ad452aa61869d16abba382d5774705dadea658cad2ec2ee52b2d1d462dc2ad6ebb5ac7e9a4cc99aec069cf5469394c9e5e254a9a5f4516a4be8b471455db3e22bd)
(packet 8 7 13 0x176b79c85eadc528a33c57b2f898ad2c2bb1465e878a8d27473fc52851d1d7b2f938ff25ebd1fecb1463feaa21ecb3cb0c25456a5e6651a1e23c49bfc7fa9a1e57a955dade3e16e23479156b75daf42dd5e0f71fa3893a8c28d2621ef15babc51cb7498b7879472967b51c7e533917649869a8cb778887938d32eca317617ef151c9d7a2bf398fcbc28d5652c28d56c3578ab07351af4ff5d8d31865babc58c55a36d62aef67f2be2dcbba9c3e560ff5dcfe5f1162cf42b57624f2f2b4cb588ab1560cb6d61ca45da4f2f28e0b29d94a862d65e4cd2957ab4a382ee970f9e94b1aebb2da52dfed397c458b35))))
(br 120
(packet 8 7 12 0x5bc4d17464c516e17aa323eb7898aa8bb5bcbe3225f2728f4523e2dd5357ce46196d5bc3d8b3d1564a5866699613b2f8ccd4a2a4e49c4cd3a2f54f5db365e4a467a148fa4f2f13a9c8b1ce63ecd8bcb48b894af68a44e660ff45ccd6a266cf25a4cd6a4b5330de915eaec51a662acc34e831d6f334b576ada1849d1c2bd46498999631333d8fa5576b715e1768113695b291f284954489d1368fadd46b523e998c930d3a53d3d1479ec7cb513d8f8c30af4aade1e1335bbfc61a9b4789d9576ad9c853526a2af496aec34d7b271a634d36277022f29b4d65a09b44ecebb2de3f3397853e672f16a47d9a1772fa2bfc99899a86b75dc3d971d)
(br 135
(packet 8 7 12 0xb4a74cb1973166cf495cd4558c52c56e2ec4e9c68a58cbd16e33b2d9b1d1869e8b7668d719a9eb0c66add7618631e4e4dcc72c6b766c045c96e17a8519a5e8992f53a2761aee8f2d28a5166a4dd3d0ab9a937a2ad63a27451e8ab50a3adc55ae56a26c61a8c1376f136646b3534a8a9abc8bb0e8b3d5eaee5b1108fcd48faad3a17596a7a910af35c54d5e95618a350d569d5d8a3c9c58857ac451aed3e2c458d7d175b9571d5a844d5a47d46ab0fa28c7d4eb0c08160add5e5b54588cf45b55e0ab30e26ad15e2875f5588934d86a34ec758a32c4dd4665cf48081fed6ad2bea38f95326a28d1796d1ca3abf1f429371628f6595f297171532ed033d2bf1f57b0c8baa60858bc068a23e792be3a47c0a7cf62e4c9c6a6bb96add9b39)
(packet 8 7 12 0x99d1d3909794cbc0c35dd168e17ad74744e93ebb13a09752b5cbdc757b2997c649784fb2e8e0b96591d2ec9397af6531726245e8a27cb95a84757b3780c4413ac389843d1c51d3ac58b8c51055d98b4d6084cc744a62651c9cd6e3b4923a6085dc142767b1da2af453c8cd1c8ba3a51d1d15d8ed6d26a594cb65e3fc2bc9927482a328f09d32a8d76c31458b8588bb20ac33feeb1d1872d56d0c11f615191f7f8ff8b91d13db2a3e286bb1325a69aa3a3c4ca39fea2c5d87390c569851a4d7e4cc3fd0abb113b0a8d629688e962d31614e858d1da6a313a24e8a475febb5ecbd9b27)))))
(br 137
(br 93
(br 120
(br 94
(br 91
(packet 7 8 11 0x1fa43c9ed14af8ece415d072f115608879de1333122979451230999de420d364c830ad4c5468c515f153cd344fc1856a9b468691e52a26212b659cc7442531b2c143ca0b3d48b243167a1ac26e664cec221e439ca52958e84ca0c79054e9389a1a462a71)
(packet 8 8 15 0xc3186c11868e91522a71252c3a19414f461d1c55d2a55e2aff6084e58b2b13b31077a39458bccc1dc594e29d8f89cb165624e6627663570c34ed0dfa53192265862446f1fa174489fa6fac8f749b0ea608a9118a4551da1b0c133a1c5586c115e2bd26539791a71d2862be3f3913b313bbf68e7b1398f848b0e864a462ce62e0f2ab1394dc5c1dd22c3ac87709c9dcf737d4c4e98648c5d2613ec12744e53e911338a89d629152763ac3a3a8c999171298ba7f533785306f538699fd36334f8274df4728f4328e913d8b995c3358bab8ad419dc3b8b51469f48a5d272f0a727c967f813e69d1e8b3325ea3848a76673918a2ea61d1d3b317e891127293260b07))
(br 143
(packet 8 9 12 0xb645d26122753da744e8aba765e45c4ec944b8931269dabcbd464bd1513b252aea3cf582267491fe4149edcd27571398bd2cb984e716778784c4f677131ba9fe67a5d1dfa9f1323f44c973578b9414e53f132275395684ea6424cdead48d0c2453a2729d569820ef3d30449ab4621544ea442453a6f24c9c915a5bfd3357298496fe6f1821be4a4c46bcf5fb5f09cc76aeff3d8ab9dc55d2e6f1314b83ba05af5f2aea5c5d46ab28627b09998fd22f1d9c8cd19ac12133319a2bc4cb341dd5efd4acf6f20af62cf42ad6b1d3f592273292664a6121bc3d8de3748c9425d3255c54272999eb34a488d2bcabaac84ca67a1570992b14e2b7)
(br 87
(packet 7 6 13 0x117b0d1c1056689f62d343358655d5d8219d0f019c5749cf6a68b89fa3d5dfa3f50583cac28acd83851e72c50ff3a91540a855a275564540bb399eb1462d356f2913d7e8d73889327a30f3914357a3bf53a0eaa11ae50add5a29aa11029d0ff1a74733a2e9f20e45dfeab0557e8fd4eb244f6ae2b456cf4b241e12930557eadd8b25)
(br 80
(packet 8 7 10 0x25f1d14394a2a1154e6eab78ee3c415824bc97a2e45d83337e8991fe3f4ff6b9ec425aea3558989a6fd11592917998b2ccf1ead6196c2dd6a3043daac60add8a15fa19ec84a8c1b60a1b55a20c9f9b4989e58ab76b93322e6720a1b55a1756ab74d9051295bc944d8a3ccc8eaca671bc5434c8b7e8829a4ad3c83db4c8a8b792cfcdac561d34126ad0eafd338611fa339d4f622e675187b0f645546810ce3d9d54e4c41eca30be4e4eead92ca43d8a36bc55569d)
(br 73
(packet 8 7 12 0x14719a4cd6ab714d5b99a275fa4fca3cce0b3119a4548abf53a2ce91414a39fb1556b5ca18cd6382da2451e4a979c6124fc6f2f855adc49612a334b14b782b533259f84bdbc8384f482ab5bcfdfe0ab2bdbc6ba6235c55ade4b3fa99314cc1229d928fd1fa9d266ada69d44257e9fa670509d418835ba668f6508acbd2e1ae950b214d4097586ad208b52b456840ab5ae4316a56964be19a9118b1512a668690e2a362e1cf22ac8281a58a7955adc66a648a925a18ab25e5b6b8929599e9058aad9f84a51748ab45b8d756c545bb35ee1ec9916a7529a49455bf70e1561bca2d78e8629bd9a5f22e17efd3a84f8ef2513294c54b22d44a4b26bc545f93f2537a453b57)
(packet 6 6 8 0xa3489174f894c5d6f451ae25e75139a2c5e6616e55ad662fd1ae6489f45cab4e83de2e55cc56a22e912dc84aad5b250a32dc99a62fd4889f2dd1a21eb71094f93113e915bd1d6a129b2b5d5b05))))))
(br 135
(br 91
(packet 6 6 9 0x13114b98c1c5591f17a57b165339145988ab4cd317e84a63f4754e7228ec70f753cd944828fd639394c43f4a31f55d64214cd8289ecc55610715a38bd0dc4c90955c7ea743)
(br 97
(packet 8 8 11 0x4a482d6435ea6566ae26b3f257532b3575688eab44a502284de5117a47c66ca44e8a194ab4a3473d8559fc25315289bc40956bb850944df5313a5e8c70f637a75434751ce4af91fa986ba622447f8fd66ae1fc8297a214f7289bd460ea9d23e53a54579ee2ac6f27247e7b536b944f6fd13e4a498a527b27ebe4c44fae42e4ea5ed148e8a126b6957ca68f070ab9a9357e9074f8454454f74915d3dc7e6b8b5386095c0c19ad7e3e7b23e47e4e49cae7f07b5093a23f3d4548fa745089d3de3e7b568c711c8297aa7519bea623a1b8a7b7a747eae44e942568834cb1e8f43)
(packet 7 7 10 0x1430f250d9a7b0f6314e2304839ed3b451490ef354f6864c549838af0f71f7eae42922d63f35306862871d256a1a7a1ecd78fcd5fa26b29838958d7306ae1426b944f635c1ddea27145473923e35cacc7eae26b1f1358f89ca54a2d73d82862b270816b8913066b1f51bf41bc7acd47ac9c4b86bd7cee2d4fd37c7ca626a4d4ef5f1ea47d2e2e4ee6f51d0ea6ab)))
(br 126
(br 165
(br 127
(packet 6 8 10 0x13923ed72fc2467234ca11ee6629a9f0674f8f69d14d2fb4c5582553e673d833d1d42bf98d5c3053e3244c6aed3122a13d8959353fd6d57072628f94523f3132542445164cd82b7)
(packet 8 7 12 0x13f07272b7266142a3a385091a9b33d8e22a47e2e9f13e3387783b3d724b0d73253a23f0513a4b88d725b8911229d03be2d154fae68e7b095071aba7da613e8564842d7c51862b256e106c533c5d421074706f3db4cc94e8a1a142549dabb4c4eb2572324939317b83de8aa10ce9d64d1d8ec30914e88fae4ce12a2f53a1dc678ba0d864f51f18e204b2a7542c327a4e97a204b58fb3d463dc33d6a23eb5a689b27247e2ea164a056f53035e6b5f3d84255a4253ad79e84d51a4252b3d0a1a544fb162ec3888950de891ae5bc557a4c5170dec32a650d8e0df5f6b96f1550884cf5312124251216b0998d4c2e4919e8ac954912c3099cc5e3eab))
(br 130
(packet 8 7 13 0x1422bd2a66a2455e5e4cc32b34afa68b164a7c4d95e16b092bd9228625ca38fc9d9f53131b789f4f6ae1094f8c3699ae661ec64b0c4d8974cd9e32450d4e6f175874942947102ad112b51128d0d7aba8e8b24e4c44bcce93094984aa7cd75784f99c7b18613e676796755e5e5b0accccabcbd262ceafccd9e0969909525a8c0776f9999c7b4fa5c9795393a126f8fae40b949d5e8e29b15050905275797817e93adcbc49d1d1624ecf2ca8fd4ca4a3f2f09393d1e12c704c68745b783bd6c516b707109a6a2e4d4c1a9a8c2a709b29095645664b538fd0e4e1bc60d4c8f84ad5e899ec5eaeab)
(br 140
(packet 8 6 14 0x3fc92a8b17133534a3a4f454eaf45164e27666af153ab945939571577faf65e11742ae457842b0c429ed929d999412b2a39334e92b7bd143fe822b2a3a7e8aaf1333fd3a28f274cd7b650f64887521586514c33798e7f93d55d5c978ab156c393c46f26b13d928938a855a44ad2569989351a747f8bd24e99a75062a727558c6ca31d2b0a3a3aa7277bb5c49c0489bd3af7a9d5e92534aec941a69b15978535fe3264b570a3a8ea727a091799915020d3ac306ea3a3c9cb294745d3b3306b579ee3dc5f156bf3d9572af4728e2af47a69d4a48c3abc5ccf2ba2a84a393315fa3d153a54d470afadaa6bde8f4588834cb6983bca768e16d3aa9b477bd143a875baad6af31)
(packet 8 8 13 0xa1a74a1c94f713e9793d958b0cae3a1424ea4456523750c59eabe4b570ce29d861dc5e882a73d8b908513a6b4f9ed2e17a57d145c64aff41ccc45e4a28f172ae564555745c27c35e72ab9edfe999791715e0d6955387b1314299d42c317f998cd97b169f03155e534f92f3d9452575714206f5735c1c6b9827b61a744456255e2e08b9954e8561ae49a95715761a0cab850cd55e7ba3828586670a13392e7b99bfcabafb4c4462e18b176182be72c518a756482bd862ae9ec962ec9a984565e4cadcc363917131a3b0c9892f8adec1ae8b49864a849317e9918ba9a7b179294798d5c9a975ab82455ed39eccdfe15f3068698d5ca18afa99439ec9d5741))))
(br 138
(br 91
(packet 7 7 10 0xbd3d42f64b53256ab9395e63f4d25e12f3f4e69a5e85ed0c5ea874b15fa1a7e50e97252a62bebe30493aba7f1f55d04049a457ad7928cd2529309fd75febd978a28419b55e0f2ad5099cae8ab0f2a1aba4e9b190cd2ae8619b57136c797855d0c5158f2f0afcce8624c41b1e5f8f228cd2bc9faaca389b97b1e9b05)
(br 96
(packet 7 6 11 0x34c55c7c61956af20a19a7b1575357df48f8579ae275426750d86214568831ed3aa1678a11429d55cd46981ed3aa10a1a6c1427542bf67819d3aa10f633b4d861a69d0d3284ce2857f454fd1c4b85ea5e5e34c69cbc12f7f99e6ca235c28ac34ea8466b4cce2bc4ea857eff)
(packet 8 7 12 0xd302e9e69ac31fe51ca0bfcda3fd0af51a6465febd2863fc7b698918ca740934eaf427455cdeff5e9ac7fa863219a890894b98e9327e0a2527faf5a72f119a99574a49fd044e956466535f14e3148ca758f53be8bf17e2f6334d17e19ea12f42fd22938ca768e33cab0bd55d067208fa04bb0516a8f92c9f0b98f881275425e9ec5e85cad632334792c2284d72dcfc31d8b0982a4e5ea3146a18ff558498919c89324e9a9e686aba08a6a846b94d50bfc4287109da3d95229319e5e8972843fd2ed749cbe3226ac311f9a9292e5272f19e0b52cae5261aeab10a2ad6ab9a1d360aad)))
(br 132
(packet 8 7 11 0x12f45c28f0761ca4ab0b79e8f516b119a8244f69d0bdb296aab92a6617a2bd3a7b17ab7a283da5f450a7285864f87b55b04558ab25d7b0769d7c33d7e2d4698c39ab350216a9f0c96184bc450767bd57228c5a8f69f1eaa98f6cf30d3a193394446ba2241d5f3527a9488fadea60b564adcd7afc942758213acf839294e546244b52356ef555d2c13e55bd66a3d44fc7e7a2973114763ccd6e30cab25255adc5c8b79496aada182d55a51b3c7aca44886761861ab467a354612299d1d6ec729a29a56cfc56b0eee4f4ad11f93a8ea6ab9285b2b456e7ea2a3e516928101dc6558b3458ab692b906724d9e5355a2d4a4b34915bb1e5f05)
(packet 8 8 13 0xc109fa3c4460860c162e3044453ac561d5c61860c1455d833d8b99c3bc1c4fcbc145a9a8e8e27a9acbc2fc416ae29ac5a299d8251d1d3e14e4d6ce83b4d056188c92982ab451d6a8c84c6eb5782cbd26cd04f9ee8e1298c9194fd1e0e22f4d24c55c498af2f52a5cc2549341d5d0b4d94c656e25240b04b72724468a0a2b2587114eb167a13ac3041e8a9d4f90707783b4d86cd9a8b50489434534d7b2916a2b4b5a3b1c5a8bd45ca289f5eb0da60f6a130cbd12648ad43034706fa38913da857b458ca764af7))))))
(br 85
(br 138
(br 81
(packet 7 7 11 0x13509f9a8c7379f47f21e56e6b8521e509418fa040fb4d2c20c123d3543059f8b7272c73d696cf21e304f14e45b8b76092741ab859e3a9ac3e862724a6df571fc7ab3c9ea7231cb7a0c7e961bc47c8e9f0d7a5b3e4f6b1ae50e5216f1d125a5b5cd61af4b67826a876bd0ca088ebc67b57057a26834b8fd7c31c4a6aef18e8439fc16f9ad25fa49c44d06871f878b730a3f83fb06ae9fd045796e3fc3e7353)
(packet 8 7 12 0x10f18ad707d4eb1c8790f22d8e990c7a595387b044b8d7638ff57862b5c54d121f53ac7a184eb144eb1cd318e499feafb5852abcd331c63916272c709d6396e3e3fc939273e8c78fdad5efd4c8c3126972d47f90e21c43a04b6c756853c3c4e52f4b14d7ac9c4e61e31e971f16a49d2b12e25cb71f408977fd5c31e820872a7352dc7e1f436094c1fac3878fd4b847e96970a761c3d8212ec109735cb6fd5790f272ff13f7ea5c9a8ff9fb5da67b19e21ec18f847e1e67b058e0be7d0519c9ae6b1ae35d0f29c7c57ca9ce4d735a3ec55794b23b0f0573e89e9f58aaf18e9fa4d16b7))
(br 120
(packet 8 7 11 0x5356d05328ea72721e53428d26896bcc4a694d0936b96afd98c140eaad498c15e89722c93a8c5b8a98f3392d72751af4608a393851a764aaf62cf45368a2dc35d2aad9c8af12663ab64a22c56d0c2b484a8ea69382817b0fa0c1c53d5b430fa49851a4d5a6090f15f4b5bcf43d8b71433fab58e1fd46116c7498295469d57c958b29125a18c59c887d7cf625d5a49460bf41fb577f94d8e2bc7fb1c7e853628bd57ade9627aa1c3c7e8d792c9c4a6868ea7a35ca1c264b5716e22f438284493b317e89d92d2c24b4b8bce5471f)
(br 126
(packet 8 7 11 0xaf5ed4c4387fc1cfe55d539ccac879052bf0f3090f35e96296b75a90f9ccc41473987917a5c9c52d8e20a9151845e96a388892d2c8289392cfca19462744260aa349c9ecacf24e6b95309167c9d26139a5a8c4acd71ecea4ad8ad3889272569388bc9c9758b155f3d063d5c0f697a9cfc0c9a9b1cb5abca7278289c9354e6876b26b5f1356388744d4e1e13da18d7a9c9c2447d1798612e25e3a5ba9cfc18f43b589ab5ebe4f4ae86fb5a9335a9c3d461fc272b75aa5c2ded6ab9397fb1c4f89f0f64fb14314b6896b85bd4d318794d13f179ca8e971f)
(packet 8 7 13 0xc520ac117a4165256437d158b6b0c1272a39ec5c0629c53b29838ad13556c7d6a1fcc714b55d3a8f96f6b2525ad4e723d45ea7a273358fa9c23e83d4e8255d399492947d5f9ab15830f08fd5cb75793d256c52575f699391475324ef514341d8b35878518ab9fe522d59e272b58fc942de5225616f2bbcad59e2d487cf44b8895bce63ef505bd9445e0f4595a529c8c12533924f1115fadc1e6a0d769ca45ac7e4a1179ca8cab9395191f5babc43d4a43ca221e6946b067ac5a58127656289f46b5c47c92b156aad18e47d434b91f23eafa5adc948ad9e856a849ec7d9e5652915b352564695b3d62b060b09))))
(br 77
(br 143
(packet 8 7 11 0x15f4d05bb1e2b41033d5b7eae46792ec79f84f6132f292524226936b4bbf45bb1e6705266a98ce4e48aad733978f724b3f064887258c9b5a252f335bbc40c7a9cd451ccd862676b51c44d4d6e4748ab1c475e294d6c63b0c5195b94d1e730f1ee67915338f733c8a9fa3244c986ff29b1ed60a3bf421d3ac787b0c2b58ecf518a322ac70b54b90f519093355eb12724e58e51cb584897192c77e843ce457b25e225347109bcbf61e892524a55f789392736763bdd6f4b)
(br 80
(packet 8 8 13 0xced310f518bf10e1dcf6d37ea7434dfe146870af648875e9ec97b1c1b87ec3cce2b50f518a363b0d3b3328e1a7251a6f518f05848b724a9d78ca44e846adcad63b3c304ad2044655ac70ad8bbc4618912b4f627ec30dd469d9288714643ca5d1d6ec70a38b89cc5c5166252e4b473073561a75faf713e28e15ed6d331dfe43c3d4fd7fb4ca39e25ad4b1fb351faa5d1d3af70a985d8ca755ac7618c314b67a5c4b881182572768ed31ee9313eaf3d8a3bdc569ee2b4b9a768e8713a51c43c3d5ac71258c8f75fb3d460fa9d03dcad2e28e8ebf0960879f95c146879fd1ee6d30ad11956b3ee6c79789c9f4bf1630f21ef52577905aa269a31d0f7aabc63a4d6f15)
(br 152
(packet 7 7 13 0x1414fef61e2cd7badc51e661865356ecd9c8a3c14f1978639e3050f731d6eb50f182878add6a359280ce2e46a851e29d53b0c5ae1eb7296a3bdc82b3dfb490cf7e8b74b85b89da3bf61e10ab7162fd21ef116a2d5197e89cb0de228efd87a75461dc871fefd14616a1ecef477eac5a6bd0a2ac5a62d69613d16b479fc64bb8699dcbda38a3c659f4b7e8b729650431d6f4ba3bf5ef11)
(br 179
(br 62
(packet 6 6 9 0x1154447ec7417b45a38a5d1e2a78ca47885b8b751d155f3314121ea5d1c2e3497ec5e6618ec33c63a0bda2bc6533922a12f2999860ccd9e3f45ba4c5ba0af56383d53b3309f5a84e50eff5ec55a72f)
(packet 8 7 13 0x3dc578af9984ce33477bd7c2de661fb330cf978b799c746385bccde339bda5c3dd7a3f4cd22e30cce853a8ff02665b7ea9d0a7ab0c7e8f1a0af6723f45e95f3364b4c22f33648c714621cced3146445a62f5ef8f1a63256eafa38cf0af3d8f14f857add925124a2dcf59499c7e8af146bd92c5e734b1e22d5ee2dd8e09d9284968eff267177eb4c568f166892bdd6ab75789d13af122b410f75bd15291296993378887c76db390b9678b912eb7998fd272b1455a72f1a60878ab4dfe454578b57b887296fd6994c8c8c321da6a34ec957a1356991967bf4514d392bde2218e64b3c69ca413e97d1c5057b3969c548ac3dea59))
(packet 8 7 12 0x1932f0476532f256a3bf68a4bd2b8ab4c4a68e28e5b8d37ed1656f70af5b92f29e57cff57add2e28e5ac8cdbe2e505fefd28e325ea51d7b2f69ccc8888aadc5b91764a8efd99a5233c579feb795d2c679ee2be562971511511994a2b4595bdc1feb58a863ad44558f0541ccd6e25709888788a9bc62a3c511a58930b7879eeafa2cac2bd9219349b78c37894116f497fccdfa22b1d2125044baf62ad30975b8f1698d318f5b7a878bf547a4cce5e7d)))))
(br 105
(br 61
(br 151
(packet 6 6 9 0x2535720f332e617b391625197f290ff4f862ce52f330674f8572c57f47abdac31557a389121c4563a285626722a2526745562d75184cdeaff0c1ab9576bbc53f5b)
(packet 8 7 12 0x45433b1460d3458c1455c2bc7eaf64b4b6b88ab142c4ee3f62a7da28af2221de1e7d52ede9d1313157a31450afe4a0a192b144958a597e8c527455d8b3360bc4495ae25292bdd335087bd1498cfc3ddfb33ad80a2f792817a8eded7a58f1262476bb3f141988f14e6535715e1dcafad8589df1608e8b12933abeae142d719a2bd8a6751d2e8e41cf713a839bc4a4f7ab817b5cf7afd2c3dcee0cd589dc276aeaf2bccc5883348f570fd589dd160672185fa8492af48f571fa2f5ee77518a1272630cd838af290a30a313c958af10b13588ece4fa9d57d1ed6c31296690720e284afa3a6725628c92bc988a3c955ec513955e7a0978ed7e663344f85fb0eae3344fd755e79a3ac5fa51c52972c10b113558da5420b233d1c4768f5b57bf62aff))
(br 69
(packet 8 7 12 0x1394ac64947aca9c35e2a4fe661ae5898eb6c722a3f47ec54ce215465bc21f6f62bd4628fa2c4c68528d3a30443a85e2454bd8a72be75b59112aebdd7d3b450a76288ab0443b1542f197a7c13efd1ea6341e662844295b338cc5083e9d4676b58860bd4305ea2d46093e7f10eb15099e2aff0d66698a4f8ff26a7b931a3b1cf50fd5fb15423047b93311528f518a7ba845153aa52123fc953b899508c5274cd13a10e7d50bf50ab18389f4fc35cff4b1257b883c76b607735b5e9655e675f1156b8fe56c0474e98b694fdbe4e0bed71ea9f99dac0fd6b89f0a2d7b5d250a0b142bf4c588862a1c2790e9d50d1d46c3)
(br 149
(packet 8 9 12 0x1fb3d17f159f95c0fa57062d5dfaf13183f57a33bc4960bd78a8b3d0fe35cb71504299de235ca72dd5e5e9f0de21d4e3dd5f2d8a70495e2f717a7e878bf4cf334f96ed620c4cd4a97060ccde29f13e5ebdc9982676b62bc53e4a53350a22a72595f1fa415626b31452829666b135d5c589e219c99858bf68e3baba7c515e294a3a0f1abccc5389f33d1dfaa104fd2dfa3f67b112722af39b58b10f14fb14763144f85cbf5623b3384a6ae6b2673983abcc71728e1fca7b5857a1c51e4e1fa0fd42cf6f717aba9cd60dc22347938f1aba7c7628478b14a71221fa871faa72b9ac1e2c54f8ecce2c4a38276d278d1cd6af13a0ce855894757a1c3150a05742a85064e499abe9d4a45090a4ce72f135a9e0ec3)
(packet 8 8 12 0x2b209cd1e3a9993333bf49990f077f84a68e6719a215fa77131a39119385ca64628c77ea84ce51c5eca464a729d83a1c55e8e4753927f47839471fa294669fa752ba4410ad714af12ba64cea72ee1fb1d0d77eccebe564314fd42a22d71fa29ce20fd1babc6f4ea441dd9a288af4c99e8ea3618fd12958ce418b392670731abc12531652bd9c8c6a31393190757bfc22a9ca655e18a495394cabcce2bc57898b344cb14cf39082d5d0ad751b0e966b))))
(br 97
(br 69
(br 120
(packet 8 7 10 0x51ca3a7e49d8b732621c4a1a8d3a28c9d62afc9391d27f4d8a9ee294b5ce65231462a1c5193fa6892a1cba9da38ad037a4d5aa314351d46091929028756a76caa124ea3893887a3a8cb78a810b4d94b35257b90715ca7adc5bd7c41e5641d4d9494524efd0e2a392d1d8aaf1197e94d52e4a334ad24a9d948932869fa96d716e56b35ee2943f86b96d26ad0b97e8d7569190b97e9550a09aad14743975429d8a8af15e19c40a85296bab43892957adca187fa5899a530fb5892bdc6bd2ebe49c9983dcbe4b11cc76ba3a8d8b49)
(packet 8 7 13 0xc710a52b343f50a0a52ea14ce9d15f83826223aba14ad0cd9498eb7a5bdc2529d14b33b1c3e8bac18a849c5463bdc19d8e8729a4c4c629747165a3d150e9d7ea8413ac57b8af28e0cea18a8f70f733a86969d7e90713a94a8c7b9fe127153de52b766afc6385be229d7b842b14ff0a599d427bb1c4e4853394549dee9d7eb2466893305722132916e24e6f266b7b5c558f0509d35c4cebb438a89d628c5132c728e9d7e8c11294ebdeae18329094ab62a1758228e877ea742b4fd7b84655a2b50f155884d5eefd16b3384728e94dad47154eb1d4251c50a748a96b99b1dea2147a9fa7d0875bb142855a628ad2bca48385ba0f6b3eb1d5f0f))
(br 149
(packet 7 6 11 0x336525ac7b21a9c14ef560ccc3fdfa35c538f70f608a3ccc51cf6bd2964cc933dd5de27f10643c1e30743afc8621ea121e7f93a8320a87c1e662670f20e7eafc4569616e9310e9d99a0c266fd414a5bc5063f421e0ef152d7ec510f9488492578d1e9613a832122761f6999a84f620b150fd8c9194e9fe831923253a0fac1789155bd2cd6af)
(br 165
(br 61
(packet 8 6 11 0x28e262b7669471ea5095351cba9d60c3c284f15688fa956e0a5abadd9a51c5261e3f593434ebdc5f8c928e5bc544a6730f0c1496be1931fa98ad17ecd94bdd021473ebdc50d3462ce45682da858b2578878bfc4a53d445074721c4a68e51e4a32622f74eabc5f84ea858235cbf8489d414bf7e8d751c66a24669fab106735dfa21c47dfad750a761e4a45b84f653395bea7572ae35d7c448fd2531515e50c953a35c21d426762d1de2a3)
(packet 8 6 13 0x9f18e0bd789fd3e18b4713ac95794c325623f5423c4142c10fbdd3e51d113055e671fa132f166819d0a0f77ea1506a163824a7c45492bc68e28ac59ca0c42542c957adc35e0a35c8909f5790ac517a103179c9251155ea7c0ff255799e8e6ba75e2a303f83f6bec943d3a2758e8706bab5e210e7f47e1e0851453aad1e2c1042bf59213b2578dbdee9f0f760859de29f1987722aff13a3dde29fb5abca607bd7e8687062ab5e249d3357e1e18fa4d7c5c87756d5c98a4b6f7ba7c3c53a6687d608496ce9d13e43c438813fbc53ac556abcce10e3b97449d3a13a62ccde29f18e7e8b931e0a10e215029d10ec578b5c7e9339286ba1499a1d8b39078a1e521af5f9984e95340a1c6f8fc3d465b))
(br 61
(packet 8 8 13 0x1faaf1057ea6657898bc410a9d7eb25ef5f0456bf059f87e9e2a3056a74b65b8fd3c5475f7b9bc3fd295788ad5c78bdc788fd9fc7546bf0fd1faf1219153c478afc82c7cb64146bc242f54e29c316723164a93b98a713d94e1cde18b255fbc5461e31d2ae2f357578af1dc4e582414c97ea9f0e5b2321fb194e95f7fa0e66454496525b1258a9159a94799a740a7afbf53ac919a94afc0a72da149cd14af85268f5fa695f15f5696e871594851ebe9d085518d74eb14a38a32922be9a5bafab64af17b8a30c2d1c7e9bd3b15143539ee09d5095ea3a3cd427547310c10a353abafd9aa731f1418a82dca142d3e8a8394f47ca3db67329143182b90ce47e862f44ea868ea3538518a742d251f5b8419073f5429d0fa525432957cce1f6b)
(packet 5 7 7 0xf724e5311d7e89497a4fc9de2a30f11923254efd2d83249999dfa5b5791527f050bd99bc5475f)))))
(br 165
(packet 8 8 12 0x15e9d41424ac18f862a2a3164a6b1ed5ef10bd62afc20a15ec51fa3164b1f78a7daf1705aa868e4e4a6d6cb0d1e5216b5716aa11ae358f6af998b51ae5ac242953935ce2f1272970b97e846c1433bf5e27b8f93920a4e56acd0fa29b314a59a5156b0905093163a0e8e9cbf49484b50e2a3d42be6694b345cbf4f70f5890f142c114787b1caf831d1d5e2bf332725ac92d7daf1f10e5e8835798510e678fd1cf6334d71390d22ed350620e4aaf35bc58ab701f69af5408a12ee6b96d3a2b456c158e51c3d503051530f5a29f4a9a7672b5849390b58fd4c2b60ac71112d4bf2da75facf)
(br 69
(packet 7 8 10 0x415626f2fc57de215ef14185cbdc9383c56b4d7ba4d7e9f19a4cde241493bc53e127275f86f0de415629363cbc8a91d8285fa0b15ab8f74cc266d74292ebe1dc4567e7bafc516865783f50b312ae2be7329a3c3eb621f05172fd2ae5788587c542c6664ce8e2531522b054ceaf4d0af78878a4d1a21ec721e57bc58a11597d5c18e7891d0733669c44e6ae87bd6d6b7)
(packet 8 9 14 0x1331eecf0fd18f270bda3bde3216ec77888aa7c3f56f3faf9bc78a7e3dd05679053dc3f67e22af17badcde0fd9fc74948c517997c1612182b7141c7cbe2a3167e4c5ef475f847c53ccdfa4ccb917544866b164b53bc6860fd98d1414b1f448cd53bc4839159cca68e2864a672a7a9ade1e4bc97c144f91f5bb049783357f2f0bf5cade8f0925227ca7a38306832f0c123822a478fd7e5e9f6b84168e8ecbc19d4e4a466afd2615ecd15e3b62d343163e5f8971221228d3361247499c56ef128e14e9d7e894d1e0a304fd1294185cbf63b050a5212934b91f19a33a9c66a4c3ef15bccc25cb72663f50a19e478ad1e322fc5fa7c27d8a253155eadde2f70bd47c8fcc45c8a747de22e5fa2f44163e29d7b4338ccc8a8a74e4e3295bc3ed67b))))))))
(br 105
(br 149
(br 151
(br 138
(packet 8 7 12 0xcb1af1116a4f62265a945285da0c5286b5ca5c2e6a61fd4a1974512f53b5a6d7a6f1098885c9f4cd6589ebd47aa7b1128e58cae27a5b68a7d7bb2d4a12e2225b0a13fb2d7e6319a0a5338c184a5cd61427f0a12c96c836583fc5cad8753fa945a9eb11043c3d1d37535ea1c6ba2210e8eaf51e53c4b1ae5e91d88bf42f4f53091d23b5588ad44d87f658afcd53d8482daf5af699b8fd0bd84da5e22c3471ea6f196a51e21367f3e8cb8bdac7a87f6592e8a9f1ea4244dd157a4e45c8cd43d849cbd42c37fa691d9e9b453d9b694c8d723a5a59a35d4555572bd7e8be8b5a9d8c4d613690bd7e9ea2d63b55888f113d9ba727f09eaf6120fab111e26652bd6693d11ecd36da4335760facd5885ca145f9b54a27c790f13ea5c21d1e6d2d221c3ded69b7891e165727f5ed144387f21d63aa972514b4a8abd47ad59693)
(packet 8 7 13 0x94a6494d15070c1a291d5ec5c538abb5e3a0a4cfc4fd5d271d2ae52d5758c64ab8a5d4d7b11a38abd149b97298c467afd26a21c43cd51e55e3a5142c6af252da4dd6192aae11ebb0bb47c968abda3858a2f7b09bb5947ac8499475eaec43b1553c3d14929531ae62cde236314e1faa71e205b78a9d1e9f6bd5e7a2af3d11d5289b5ed147a8cba2866b2d6229442ac57a8708753e8a2c4d7aba4e530902af3d78c14abca410a93949572ec43d2d1ebd8482f5aec10935c96924e52cd17a35d3e05f668b92edaf5749bf6324945059a848b97e894b34529720ae82a1d9acb0c924cbd84bf68b790b4d268aa989fabcf62ef7))
(br 139
(br 101
(packet 8 7 15 0x73aba4d7209358956fd14b157579ec26a70529e10549da499cf6a60b949da449c769b1516214d5fea68799891052c54e2970b15ca1526294b17bd14439365789b5c84d99c43a96af8a8cd4dc27345c3a1e6633466842d15fb3d15343ccc2c59b292d653c0b9c8dde9e870b14399c3357a334bf529051052c9f57297bd84ddac4bd4d1d12519b69a9ad745c3c55260b5848b15c89f6696577550b17e8a58a8a2bdc0b1a9a0666fd0a596855dac438a99cccf615ec56124cc8a976bf28a579758aac63aa1019b559e8afa1e6709589291cc43e8a2f73d9689f99a6d7629a8914acd0a9d5c4f68b61408b5584398bf575cc15ef31)
(br 131
(packet 7 7 11 0xaba154acda294584ca47e85792c30d625d9157a1ce5a0a131a9c8297e930e63c4315e2932b88ec2439926fd53b0c1d8a2dec3718c33a4cd6afab8bda1cbb0c52585d9ccc6afa5d1c5e844a9e0a273452c652e8b097e8971792c685a29ac24d5e61aee5b33)
(br 51
(packet 8 6 11 0x4548aca451d76f114b8a88a851d5f535a85856b1584d2c9687f1155caf4c584cf50b111ee19a6319a4b538874d8a714ecd618cd0813c59abb19aa70a766a22c5115a691596a853e40426c4da7d42f704a8c350bc53ebb5eb043dd422c461a86a630ccd78829e97499ad720bb498935cde45ca3b33057ac6a6a2cf44f449ac43989d8747ab82e62a7ba6c515495c844c559a7ba4c0be93668bb29c3586b62a4d5e4cd3d2af450bd3788d2ae6b49d5572b12125259a579554f66e78a7ed6fd)
(packet 8 7 11 0x8ab144f672d725a8a884d2c9688aaf53784cf50b111490f764d16c62acb64543dec7453e899d7c1e34951466bdeef636287bd14579452f74761945559ac618af5885798e6615f459ed542ad5e52d3d61b16ae2ac4b19a27e6629c3368a9f7bd8ca68559ae92156bda289ec44998970ae7f8aaf6aa9b17a51e0a4467ad722299905a3855c2484cdc556af459eabed6fd2c65368a4458a0a566a7d11156aa89f6baf6d63dc27e8a13d42b0d4f550ab93b16aec1))))
(br 97
(br 131
(packet 7 7 11 0x14528afd26a9cc44aba8a4d545bcc9c0f547c76be28b6b2d22f60b531055e92d23d9b79043abe8a66b164e3d4cd28a0b97ad7d1ebb87c045145f99b578490515f25976cd87ca40bd93a3d9a2752706b6691e571e224b5919abce3e4e87a9ccc78849aec18b4578afeea4b42f68a17a8f96aecf1ac88f1fa96abd9b47)
(br 71
(packet 8 7 13 0xcd2ec5097a17b05abc64999779e97a2ec42a9d9a27a8299aa704ecd5294f466bbabc3c43c29dea81a98a19a85ec9cf124e3d503330ab9b881a39fe9b1523a2ed271278e8bb5ecce120434a4b696193d1d7b09127a99735b4b9c9e8f15a587a9470c9288429c4db576289bd4c52d7e67091ea4dea625a7f5168f159e93315f6bcfc14b4b848a508eccd4b5f78d5c78933a9c9e0b251565d90515c2ee1f3dab85dcf49fc56ee22a8722a2f58a26b2d5db5c3362aa7af8bd45459433aee320a133d162b4b0515162b3da3bf49f8c593a1e425010fe9387ad34bda3c542b7773589d26e8e18b477ea1e961772d09bd36ee5368f1512dab9152af2da384e87d5ec54f27f26e15c87a9c3cab89da38d72974715757a9bf67b11)
(packet 8 7 12 0x454445159fa1c88c9c878c13f54f5f111b49fa27afda288acf5e3470bb6b9195393d7e83f54eb9888bb037c3d827ea9ebe212c12968cbf47ec468f570fe809094540999b9fe2b3d8887f1153f89d5db5c0febb2226baba9d821fc8a9ae7d7edac878f5af93d266c122a3c57a4c57b9ebf44f5fa4464f5ba3842a9c2b9ac7e853b04fd8c8c525b3d88aec2edfb5f066c258233525163197e82f6129689329dfab988d1eae27b153c49e93d848b90556c6266f67f9bcf62b1122226e7f8a8f52f60a27c216aaa766b04668a115e99a988a8d7086a782a157219b1928e53e0b1578bf6d667)))
(br 85
(packet 8 7 13 0x41423a93378a69c50f2721282ca44e5ea1eaa29c4c193c0428612808bc90e21e97378aab611558a0e2849bc449bc550e7f0bd4381f62b4f55e0a9749b2c8e85dbd44957b278091522a6b096c564ebba589ac9d2921e4752593c0493c560a07f49c254b0bb57a225fc5390f872125ddde730f057b147a815cf24aabd8a3d9c8af29d2e25b1143d77579ea3c94a2a476024fc2ed397ac06b24546b884a1e0f5b07ac548ab5d1e23e0ebba58c522a455fa4b5153f6229912e3150e21c8a98aa74ddeac1159629151098acdc5e81f6731162b5eb62349ca2a4550ef55387ac541fa6b88abc88a5ad75da3c43b2e7b5f)
(br 79
(packet 8 7 12 0x5ebc435d7ac12229b8873f5e34924ea28af7889b955a29e33d1aef7b5c546288ab14e621c4395f4d1cdfa2e32511d8a89384c44579376b9b88a85dcb55784b048a92d2be3afd7899c49e8a4f466a5b278a817727a2c66ae4747aa8b1525a18ab5468bd1262af615e9267b092ae4568a0bb498bb5e9245290eb5b0c9e4a2d484a84509ae19c5eb5c766317a29c7baece64cc4299b4526eb519a10deebd4da4dfa3f4b521c9ea973788a3c8a847b345a4b17ec6424cce43c568a55417e29acd58996ab159b8af052eaa9557c55e2cb)
(packet 8 8 12 0xf124f1513d8a8b925b3d42c4420a6b5788aae53620aaf21cb488d1055791a6baa91155e62b958bf49388d848af2d60a4148a89eabe12c51ee5860ab55292d24e5167b1506b5788d13d8a9b49e91a854dc257a3dc21d5e2d54f0522a11a9b136d71368782873084d842e4634521a6deebd7e893af44b64eb512d8acf6228f07ba0a8f2123c67ea717ea5398a9c25114385d91c3392d10b09239ac2ee8a7e9e33f11e5dccd5f0707bcb4c3943153f8a114a2032d3f63b571fa2962af7399151fc2e56267a791119a28a23a61aaded7b152224547a88966af51e671452b8cd4b45ed151e0ae50d162af74d87e85cbf4f10b1a6b35ef1902e5fb197bcb43f633331335c806d24cf6c35517a20ab17eae68a2d45a94b557ac550ecb))))))
(br 153
(br 139
(br 101
(packet 7 6 11 0x855ea5c1e50220b555ca6c19a85588b12ed364144f562fd0b6cd5785255eb19ba7c58a6e404b15c85cd24b38a6de5733d13d589398acdc325722e49c8952958d56122f45894acd0b19b8529635514d58cdd9a6516a3f5620857eac55e2944d93e554b2b166a042c3152468e29acd808588bd13a1480a5d92b9a2858572f717266ac66287)
(packet 8 7 13 0x872aeff4bbf4162fd7f92d57c1c4e55e174a4840d16cf3961a8c58ac620493938c30292774094d9a19a537fa7d8225b595145a93f550afa2aaf3d2120774f94d9a4f4579fe6330cd7497e882ae4b124c13a5cbf56231526af052eab397ebfc4150608566a0a6b5393105daaac2584acd56de4c6af8b3bb0e0ebb25a274ff5e8bb0b1aaaf5497e8cd0d74faf42c4af9b82059a9fa4bf6d62e4ff0ff5edac163554f4ffbd822a2368a5758cdc042d151ab94984fcf5ff49b5bf4ce1e296d545645e5774596cf459e5a0eb557e852cf45cbf61259c554af6b13ec1a2d265e272b120242672bd04ea0d7b7b1fa2b2bd9c87f043a75fb2dbdb0d469b))
(br 127
(packet 8 6 11 0xbd08b15ebbaabf4555165a423d7b495dcbca682ed82cda4a7a2ec2ec4faf58b690d75dcf44397a2bc215868b26e9b0af83aedfab192c24af89babc9baf6d63c65e1725d97af14c92f0bb5792e6045dd5d31aa824d8a7b1264de0e6eb17ec7411f535e8f51ea5ecde9a24e9f15547af59a2740bb2f5eb6b47cf64a0aa9ed633719a075aaa733758d942969b9baf4438b99e87b20cbb0c129a7d9b497e8bb17624ebbb4c944e6960b93da8e99aabd65f15)
(br 151
(packet 7 7 11 0x52d6b584315e36309f6294b4a57ad714f58d9a495af1927a8a8f5829498c892d1e964f45ed2c7ac542ecf58ad1431516f14f8aebd57f2324f60a35d324549ea2a8291d8ca8cd75b1154caed272714a2ed2e31c66a5d9629a7ac942e5774f2b62ed7b2749858e8f252b292d2ca68d6554c98cd6c668f192b2d0f07)
(br 97
(packet 8 8 12 0x4daf4fd17a182589de8e7b0d6315e2a326a27e0a4164a13f451653b8285360ce8735af68b470a335842a1cf7537ec6456e1213f052922ee7b0928e4ded611ebbc7c55822ec0ae275da3c63c8ad1e9623cbfd1ed66b92c9c668a3a3d3d7a847aec51e2a9b5e88a8a110ebda38a10cebd57ed69b5185da3c7b27a1aebba9a0c17a672b813b19b3a1ea6204b919205d43a754296dc423ea698896bda3a6dfb0f1e2325fa4059a1e2325fa4059b193588cbf45e916f71352951e26a2eaed4ecdb58f107baf68b1916228b1966a0c1fa66ac4ee19b490a135a1ef68b0ee3d51e0ef2535851632fd5892926a4b6522f68b1966aee8f07)
(packet 7 7 10 0x9bac410a8f4daf4928bd334136bd478d75cd75fb1904151ebb92c9c78896aee9e3d50e414bb5792d08f5d87765ae417b455dabe330717a17a75184309ed1e789250bd6b99a11ecda2bf6320772988294d1ebb938bb1ec65a6345065d657a17aa2d9e2b37047af44ea5b31a287b0f77b1624557acb15e22acb5ece40ee7b579376b9bbf61e9f)))))
(br 139
(br 101
(packet 7 7 10 0x1564dd3e1fe57aacd739125a2d1c1dd5e559154f83fe73150bd8a8cd9cca4d6494949ff15a3ac5011fe3355e25c4bd292a72daaa6cde0cf2d3fd3ebb17e2944b572970fa9b3781ad72a51625ca6d0ef7)
(br 53
(packet 7 10 13 0x49c2f556fd16793c442be4aaa85d5feb6cf43f67b791324f5fb552288092562c4412e859ebf6cf57024a4267a143458ad4e22af438a514a4cc44508a52655f576199cb18d78a92d22ab949e532f25a80c1c2f49616a8508342ac4849394892780af6a624f01319110c57891515e9135d3b251e2159929753a5548acb503396183b93957b5c2be2293c0556a3)
(packet 8 8 11 0x18a9721d0706294d2e43b040690c534a7d0e53a28a16ba8c1d9fc445fa948d7928306526f1ee7fa7cce554446ab153de5e40458b5c4050e3f5aec306761827a1c6f4e87718614281588834ea1c874702cce45cd5497de57a40458b5d0e4049c89d96b5d867f51a6c2be4a06f6bc969215ec58887727caf3fc49e7a30e4ac513e579fe09f42b064f67ab8f11fe25b555a98b11061af542095a2c9c619fd3ec10c313e41c96aefd3386bc54319154dd3e5e12d31d1e0ebb)))
(br 147
(packet 8 10 13 0x2035722b1141c35e2b2f12d8c88ab1c2862a30d8ea39289f20235e2a9d1454fb158262c7aa2b5b8892514af51ea8a8871874d62c44374708f516225865e18b1161bdc41c203155ea3dfeab18604eb04dec36b85e96b9292d31496af622c314909d9a862cd51f5b889355160eff8084452d52b1c8a88ac65824044051e8788bfc2aecd8c93d8a8146c5b0c24a28b5d96c31592892d8462a3c62c0622c3a39ac5e965a28618a3d153ecd13f05ab94722a55dac5ad7a4568e1153c848af4d75355945212a2d1d3e8f928c50ee2d53f3117a4f9317f99c7a8999898a31461a7c4c5eaff33d5c0a299d7ac3a39017a9ee8f888a49155e9bc8a931a29152228ad6dfe9f9785e88f17b0155bfe0ebb)
(packet 8 8 14 0x4397b477ec645a9960675883eac713477e84d99c0c6bd33b2e531520226efd7fc1c3fe6a2edfa2f2aa98a13e26d0ebd98bf404aa7cb5bc99c13e43af6aab17ec6417b5dbf5117f85edcc28d7b112227eac50f07a3a520d74f850a95e209f21c36a6d1b4747c242748f668a7d5e6223d291295eb042f6a6fd6bc645e8bd9c87ea6c26d7b094f828ebd0cb839b92d0b1cdd6b35bc89f23d8b0921251e4a28b3916a9f7ecc50f117b94f18a0cd62ac6728717a23c968bd88cde129f10e26efd5ea5ad71ae132975e8c71761ad0ebd05ea6c32eaab1a38fd1434717ad75ddce3217ad727c5f8b13d87b1ae5ccce9b32d0e5a5114fd1c4d821d367d8883dd571e27c4193ebd10e222bd4f9f5967f9bbfe2b2f)))))
(br 101
(br 153
(br 135
(br 97
(packet 7 6 9 0xf3177ea3c2f68e1155ed1cf27f079479ee3dc9689ba8e2b473fb0426d6e099a3a3c22b373fa7c137053d89939adcf228e571628f1373fa7c26562224e6b741b342babe3368e23e0a23c28c51a3d62fd8b8cd1cc454f24562f399b8cd09566c1c9ca8652af)
(br 91
(packet 8 8 13 0x132792bb35074f05320e0eaf14a839792bb2da7853e5b07578cc26e624c54347852c1482abc9ba621ce86cd448a1c15622ec57a0c15f2d828992459a738392c516aa53e7226c4d9cc66aed7a3dcbb2bca2dd4668cd262bb96c1c66d0e0a7b18e2584bc147b825ad60a1324b66a248489966aece65144a9459ec7672083b192ca2abc82850d15ee2bc50c1576737ed7caf857d129704ca259b43399292b61cebf4519a4c5437b811f3da2ce43de8b43af823d364555efdada2426466abce6bb25c5c4b89729863ac50623cf74549ba631d1767b9552e62e2c54513733976f109766ae60afd4d9495045ca0b5920b0919a2045cbf62e15540bf60b45137a284166eb1aac755f6b)
(packet 6 7 9 0x172578c13c4b93f8b91722e55ecd8082168a5cabc3d457cdcf2cd58883c145ea8d760b16696c1e59a5da6c476d615558bf68a176975cabe2e9f)))
(br 139
(br 123
(packet 8 6 11 0x10500c52eb78288f25a21e0b4b27a96a0a97a9b342d59214a97324668973251e94dd4b596864d3456d244bcf4448975667b5382c242e69a2a62d5232d668b8cb464d34649533252eb982cc40adcae634d5a92b15b95c641cd0627a4b4bb25fa2bcbd17fa98afb5cad0118259d5f7e8c320c8ca635f4287d2feb5cad014be044694221d4a26c875a95f4b829592c498843d2e562c458850ce75f5ba36030510147926b512610a9352854ce649cac82a33015ba5d9b45)
(br 132
(packet 8 8 11 0x126224a2ac50efd10a2c55a2c51d508bd2c456b05070519e19c8922a13d06b143ad449854e96b750816127adce74b15a5e84b54e0a5a85b9cd925b0675b8732b59e834daec528b75a830ea72b4760a0a59cd6eb5171a4a9b058a84a99282add763f4a6827a0c41ade6eb50b95b94513ef540c144753dc88a6cf5eac958abc2e440abd3e2544a8b966c14b509f6696b155b812a66a6d02b75d82ce4b0c93a8cd6b0515a2e4818288160860a05469b678abd4c2d63a29411e6e6956b3412f3885cc560aad668b906939d4c2c371b389cd9ea7155aa1d2697)
(packet 8 8 12 0xbb2944394a29b2d49896a3c60a5c52abf16b508f57841512b729b2d4b94d2e447e9b2d5dc741265b9cd7605bce56acd5790517b4b4dc3360aa560d1457858abcba82ef0f75182b9aac6423576a0c159a29b530bd9b889059eb33730a8d2e14da9a6d772d0975c8cd23c4a92d4488158adea62dc2f34d5bc54aa85ad862ab19babe3a27c60b3430d9e234811e562a319e50846c6411f79468975ccb44b902c14daec4156e1cc4aa7a8112e9f5d8b5cdc5958abe8afd)))
(br 143
(br 132
(br 155
(packet 7 6 9 0x2e2870b52af05ac85adc557a6a5c3f8c92b89327b4d11db8c156e23c3069a9767dac25e7a4e51d398c75888f21cc90b63dd461ec449cd5f056185aab2871fa21d6a55cbc8c1c2d360a9767d7c3987ba1c12a578eabd421ed9225d1d15eb10875a8cd0bdb0a9a874ba4d6e16a60814d5a91ce69332a5d9f53)
(packet 8 7 13 0x41482cbc7888918e53172938280b539d5e9b0508e9ceaef10a6a6e0b6b679394545862b3d163a6a93052ae2fb49b394d2b2f1b1cb65e1155ecf4a68fd67d54a4849d8e7a4f4fd0ad39d5d9f052fe21ece4f6c60e64be7abd2aa39d356e2ff63163398bfcbd0f6767cb6a6970c1a68649734db5a5e16743b0c3252e25eaecf0cfaa839cad9ab7a9d2c5d8cf2dd2e14a8720ab7638556729713e67897112675ba6c19d6e63860cf52e877888927ab110e9f040a6d2e2d4a9d9d0ecf5188715a40a5c4b925789535a856cf425dc60ab7398a6e045cc1447b25875f))
(packet 8 7 11 0x2024f6335f0b7a9cdc29444a8c78a7c8aa0a172bd438b93c48e939788cc1424ca6a24a9a4573155ba5c2b42b50ec18285cc15fa55501153618f70f3191ee5365a3f6335f5bc159b591762c75d5aaaa3246682dccf6b16a27d2f5f5c84baeea6fd0bb12eb96796b1764d89b39d7d6ef182cc454c63dc45365ea9cb52e41457aa6cd9b8678af5bd7c25a4b60acf5c84dcb4b7a9a5c112af5b8a367cddfa2dc9f1764156e4159e97095136afc156e57c1c52a82a5d9e670b7a18cf2af37a9cb5e31d))
(br 131
(packet 8 6 10 0xa28cf15ac360c149a85b94b01a294598b3419b4f9794b2d337a3cb42ed29969454c44f8a3cb56ebb66bc45c8bb33c61d06d617ab714620d5eb1262cfa9825a8798d2c2c74598cde8efd0c13f60a2cf4731e5a4bc97ab4c378896d142d56ec715af1c3828d9f091ea212b5a68fd0b567d4ce74531c56bc69630c2b45aa8d9e2d563090f7a3896a15393c58629b6b2b35384a847e9e2638f72dc28c9354e12cf5acc66f25)
(packet 8 8 13 0x1766705ad349b67a5c51c5dadd62fd0a5a7c5968e336a6b71475d8bb49ac5fb192a6252af2a694aeebe162c315a5096acf12957adeae0b1bed64acd8416aad678af58d566e0cfaa8cf252a9aeebeb71e216acd5b8a7b3d2f570b0d559a16b5558892962b567cde3b091535b82de0a9720b29186f1082a0d5e1870552c976794b5bd4eae1834d0c14d815c9766a6c5a9062d48358abd6e20acd1e27f05747abd876b182788a5578930b582a5d9e52d6f539b85d6aab0c745560b4511966e1c8e8116969fd26cd171a691db5c16ab372ab4ba3c5419ead9b93752d6a50c50d8c26ea167cae0a2d4af96ead7884056ecd20a51dfac320a4149bbf68e978196ca92d1e8a8f1fa0c90af3a97b47a2bf586a10b74ac58e8b477ecc632f7)))))
(br 161
(br 135
(packet 8 7 14 0x4748f9ee3debe082c742c423e8ec15fa6751b366e9fa392c0bb8ebc44cb1d6e3dcbb8b87f55819b3daf8335771d789310995d95f7bcb58eb71ee5dc5cb78feab31d3c8498e31e020b58299b1f27a112cd96bdc474c61057bc2542112cd3d532bb25a0bf52ad447e6e3dd32cd4484cb342659af15dd1d6e5d5010a3a2aeca7a6229f8327a66cc68af78b9cc45d62789050b194715a39fd82163371471f08f8f90523c51d1e2a0f151d1cce7f66825aa53c56ecd25a3391225b473fa8deec3)
(br 123
(packet 8 8 13 0x14fa98153b4cb5274f6782d42644ca4e9abf5cda68f1514b438f1b18aea8ab90bccb56a12e64a1d7b098884050ea541451bc47896a0575aa5d274f0b9b48b9127631724ac43a028f52d160a53c5296326f45499b42e88741492835ab345b8b7162a343897106b75d84f452ca6d227a83a2c14f19590510f3709106d49ab56ef1b1c262b2f22a25f4d1873582905192304cd82b0eb21054bd8c27af14dd262f458937b1ab5468711e0f133ad448b1d0e2d52618f5f39adc8aa5a126cd1263fa8e0a64b0e131f1390cdb4897da57315a088aad48a91584ca44adfa2d62ab90739599203356227ddcc6875ad169613d649310db3d95c242132b27b31abd4c519499590927b2b19331ab92f04f438fd39cae96b917633602146334e6bb9884192f4f12ea5a1ca98609b54a7395d160b17)
(packet 8 7 11 0x33c67c5c088aae135f8f8172b584c7c7a9facf03c9facf60aae2e7305aaae121fb5908797c266e2bb1d28e25cf18ec5412f1da995f61c26ae1eac113182c242aaf560861c7dfa16b3915a2e33743ac6134b8ba8c978b728e5b98c84a5233de223a783356a82850d7e12b739882cb43c47e8f1a399d736312e115b1c153e4b5155bb3449897a4eee2f454ce6b55bc263e19ac12522e6821722fdeb410932e6570539c542de123d49f318e74b8baec84841a0315a59630ab16ecd968fdb1c744dcab398b119b53056a8d563c448cb65f6343c2478a9622b4b55bfe3ec7)))
(br 123
(br 169
(packet 8 7 13 0x1151774bc5c4ba3224c49c6439a5e8acd040480a156f4566909023eaf0584d2c2c6320e6a52ec4184aac441a94c6af8282950f4b232972fd9b458b8a484b9ce9b6916e47b3426a6347839ab4bd26ab59b88b9bc9ea929311ecf26a2be7aa58293d14950b3de3090b95a8b519b195b8a15e847906af23215f77829cc24e0b2f52d162b7914da284396ab77e94d05dd14a6cb56b0511e5f93914b454bb362f310e6293092ff4d20a1e28ca4e2b634b95704c5fb195b9ce971f)
(packet 7 9 12 0xb7087a3d6e14d2fc655f45157bb8a114b159793d52d298bc246096a22a4b4b839d156e07d56c259f630b2cc5370cd9bd1e5a4dc4553621d162e576058a3e334d5859b4705cc162a5096198d3e8a45c3e89797851e0a8f0aba168f1966d144da6eabc26e64148fae43c56a3c4b98ab3c2ec2d60b1528a47e2a975c91514d22b455aa1c8f82857b458aa5de24f45ad144556aa19bcbec693))
(br 135
(packet 6 7 8 0x55545252bb1578f9150cd9ec7cb15bd8c117a2c55fa41d9a19b631296691120a4d59b6b8acdcfe2be3ec3)
(packet 8 9 14 0x5bb3425a2de92b544c26a71f05e95a22a875ac259e8311f0ab7e8ab84852aacb71fe2a73a98cd0cd47cf455c7c47956fd3c41069ba3d1616e890bf2b9fce7156182e7559e92d25a2dc8bc167b5704707344c5eaec38fc24a2892d141cd6f1f10e7fa9855a1c3997e11ea555c5c5568b4747c438aaa1eee3c68e7f61c56964141cc43aae3efd0ab23e4466f7761821cfaab16e4152d55c7ea715b1abc2de8e23d099785ebf49ec25fe1fabd33c67a5c212ff04f612284cebd479ccde3f4848ce9b1928aabcc71711f7fa5a2bcf58a8812847e92a2544aa6d7ac911f7f84db34e6b584adea6454732bc8a8cd9691539a4c6783365b155b82849347c5c66adce620c5091eb757d4eae049ae62acf0f14d84565e5f49a5c0bf8ebfcf167c1c57e3e0ce7333e1227b0914b8a915669ce8a46493193097fadec6bb)))))
(br 97
(br 149
(br 93
(br 135
(br 139
(packet 7 6 11 0x63157c7895889cc31e27a1882b1e4f57b39a9c4490a2745739a7c5655a27ac94f9feae53272183431fa714095f2a73d64915159ab93d566964f5153cdf407a9e539bbd2e2a1923d4f3779ed4e228f0f223d0650ca9a7b573989518a792964f6ae94847a9a0c50aa64153d2b4cdab9cc4eb7)
(packet 8 7 11 0x11153c28b059ad5c1af055cd7ca491e2656e55c9cada1e4829beef3d6bd4ca4a6a2dd5f28b6b478cd2a7271eab79c855ae417a8f938b77ad4e22105a289f1458299a8fbbd5c5cd7e0f0126a41496a6b538fa7a23caf9e44a93a6b8955bbd43c4ba4f55abd9c88489e982ab5e8a11e53af5888a2dac505397ad7c509059fcce0f5909ea55ae8388f2c437c141fa95558fd14e6f82df57241453af5e216f450f56ba4f150a295c9f838950b12ba3dae5b88c0ed731fb58ab0e68f09d3783fe3d879eb5c1bd824150a1bc5ec44f6a708f4cadc5262a11f3d6b873105c3a3c5262a2b2bd5167a7b53e7ea743))
(br 120
(packet 7 8 11 0x464aa91e92c5ca9c5413a56c96121fa9d13abd047a453a6091d17b55569e62b3d20e41c4569afd50850a0c7ec5c41c1c4c8997ea0e455e89997b43047cce2f5914e35d426f011520d4ccf57379338ba4d5b0503ac5d8251e0e2f493328a3bf42ab477ec6506cd)
(br 126
(packet 8 7 11 0x1172dc4788530818a3d3ab117a8a88f49b3422e8f2dc5b91f53968989475968a670753096562a114e16e859684da142967547a762e45c8ba4c2144d9d51e9d58b24498a74892a49c2164f15508939536bd2ca98b72a65d1da0c308b1429bcaba4ea289392667a994511dabd7c5255b5337914308a9c2493a2f4542b251e26c35ca714f5f429bd730517a9aa4e9e8abc142b4ded78f86f24f3d96847e8606940a551f4b414888ff20cab86b4fa04a6035ddd5e8147cf62eab)
(packet 8 7 11 0x10713a0c8b05125a2892d16962f48f8ad9e9e420522955584788b9fd0b3d092d2d3a21488a767ac564847a84a2d8c4a494a448bccc8aad28a2671d47adc948b7998ab4a67e4f499d4e4f2582c24999493d6ae23d394a88f35c536ae2b522951578b957a9cf55627493b34b699a334b7a2d3454c96d1e97258c8ab13524e93b4d344f447cff4d28a2ac5394245abaf4de35d272668fd0c6682bf0f61b1991a6d5e6ac111dab836d3457b368a94ade0b15))))
(br 87
(br 120
(packet 7 7 10 0x8f4951d09cd651f0f22e424275fa23d09a5c968e0569e44ed5cff25057d1ec97ec3e7ac52b610766d368a24b47a58cd41e1e24a1168342cfd4ba48c114e29ebf05107a3b344e9350bd38d160ebfabca48794520a2ac19e8e6ba5d5cfe1fcb0d1c275223fa3c0ff4724d8b3d03fd2d4abf92850cd4628ce93087a394d51e4f3d073a38733dafdfb15)
(br 126
(packet 8 7 11 0x58c96ac65264f1f13a4f5274784f53a3b27293a3cf24d50550ccc2156254c9a8b78bc542dea62dec61f6d7333c905165c187382ccd43451274656207347b3453c3c5b89a9cd1f058a84668e8f09d35883a045ba2e8f25d4c5ad53879458c847d160b27999112af1708f8bc9c5b9451cd1f0505bccea70f9ea0c324f64a83146b33c9dfe21c21ccec5119454439ccce6b4eafcaa88f9391711f2724e0f6bf39d6d8a10f2722e738f9115ac7b23e2aab)
(br 132
(packet 8 7 12 0x2ac11e8382a9c19a8f2854e554c523e18b539e9e44e8c543a8408f8b9e67ac95692d08bcf58ac916245d8b0f5bce45383cb1413a49d5d8ac918a0dac533a855a0dac508562b2458839cdc36d658aa15b899d648acb4ab2964b434d7e663d42c49dacb167ac9177aba9694849d0f532975f99c151f2519221e6e5ad562fc47aacfe23a17e7f8acde4e2ac5fcb42ac8a88aaae7a57b5cdeae192c524a2ae2b6922e0f26d559fc5e915193538b847c5d5757a589b8bbb16a622e8f15645d1ec547e973d87c443357e2fc21d5624f594791d5157e439b8a2afc66d5e8e17ecd94845eb3371ea4b66e58b249a8aa9e45d6fe87a9c3e6707)
(packet 7 7 12 0x4dd5f22e7f1397a9e422e8f3faac1539ebd499c151ea712a1ed375687f1117ace51e23e0a2042673909b9e4ff4b8794d5160a8f4194210e35a3c14abd479fd5715028ab7a6c551e23c1cca61cd1e112b70fe2656e8f2584cea64b6aa8f3dce408f9ad4e67078784cd6e2b452b051f150a53594e4569b19039a9c538138ed5f4787b5bcce7223c9497fa9cce0f0f41894c3d7ecd))))
(br 102
(packet 8 7 11 0x9bc5d1e418fd0499e51f1778899a0cbf08f5e87ec5d8af10a57884ec242951f054197e6b939fc3f50a2b41ad6e731625ba3c3f8b115793a951e4cd6e838290718a4dd26ad788935fa2c5560e16e7b2d623d07a990c2e93678d8d4e2530720e3d93e3156f3316f1f16e50c961faf10792f5e27baf95745494c1c16f433d9298399ea6a73988310f4328a94834ab421cf6a73c84788f5392d06c104b41a3e5ebf4ff0f)
(br 96
(packet 8 8 12 0xbd047a9506559ac1064cd42bdac811d0ea108f5ea0cd623e83a1d569d24a17a4d47ed1e2af19e86b1faa11fa536a71f22a27af1acaf60aa722a0c7c5c968f4189e95b06b84d5e0a85145a59798294514a838aaf5e215b1517113a5e94b4b8a9ac2f5e215a5ea0d1e2f4a723e2a715968f14557aa535c149e93a244a49cd7a52c11e96bd47aae4e7f07ad2d422ad05678a1415e27e88725af103fcb5e221d562668733d434b15fab90a50c162a8b0832a63d535aca853a3c4710bd47bd49495311e428f757218f123c83e3e670553843a7516202a9bd49490e14af58091750c2b4ab3cd5e2b4b117478bd0f6ab4388a91534ab455bd41459cd4e2abd3ccf44557a8f87aa2c8b94eabab87b12d93c045697b15a1c14ff0f)
(packet 6 7 10 0x135127568c54557a4950f10f45e664b456a05358ad0d0f4b0498164fe8592ab612204931473f89149c942e64e10eb949bf62a3f5572f61f3d08b0628c5a6d1e2a26a60c8ba3c5542677e92743e0ebf)))))
(br 65
(br 93
(packet 8 8 13 0x13d1fb1d09d2f67a2dd9af1082a849d6082756319415fa3f450c159e3f4145a1a124567c148aa4a2cb472cf537ec651f27082bc68622af1415824f5050a2a849da1d2c4c93acf7e878d0c4a902c10c9399051591631db0d5e86093a9c269258496d15599ebf51e3150518af12a6a1a7b15292565459ebf4a49459e88cbf52a3f5050fd50bc58a275bc5c0bacd5398e2f4f528e9d292ad1ea56abd1e18b1723aa1117a48a7d4e7aaf5b8a70859e81bd4d5e8f22e3c67a0af8f16ea6b77e91d31c51c49d42ad23893dacae8f28a2b51d50a5ab7a1c3c3f68a43d6184887af44652d4ebf6ce3f5190f53f6d70f58839bf4aa95af182894927b5c3cac96b5bc659b07)
(br 165
(packet 7 9 11 0x3dc2755e2843fb1d3610a3bb1d16ad0875698355deefd19e5653a33d1609d8a9057be4d360bd4384f2735b047895f26e7ed1e1e2c4cf16267a8423abe4e07a9294750e2a4060a24b471fab5d9e332745cd68f1e213a78d1c828a3d9e4a54dfb197b8c70578bd4eb062b390f717a9d43bf61e7b14a50d9a22c2861ec70a58a99aaf5890f21e45d2584abd8a51d0f24a19b457ec647e90557c5deeb7)
(packet 8 10 12 0x33478c1c82a326688493d8eb25feaf09d53817a5766d9c3c686b72d8aa8fd13980b368ea757c3c829097b8b11477ebdefe28e7ec3d1e43d6e3f4668cf84a460e10ac93c43f59278c7478c54415820ce2bcdc3044618337aba8423abd1f2713a2bd622de0b0f1fa21f091fefd588f133e0a129abc659b07b5a2c4547ebdd3a27442942ad638b10f17ec3ed622a53b043b93a1fa9d33bdc60866a155ac73d8fd29c969197bb34232f766b1d6e9b)))
(br 100
(packet 8 8 12 0x58896cdc35d2d5e4140471e9ee3f5f5d847ebec54ec248784f4d7091e212b1d84aed8ab724a25abb87c1c4950a4950e23f357b89d56c8294b9293d476b709578788b184a3c92a742c6128e92582a2c4392582a6d8ead126244c67f90f1ad1647c73ad91d4242dd174d848c24284e7452e60a0f67f85147a8562855d91722f1908ca2f5b338f75f27a9283dbde3e1434506b4790f538c86b13e09fab9ae86670bb42a3e2f4b0bb4784668f71232a9a1cf62928b22f4b2ee8621d4711f174dc3d3afd)
(br 80
(br 165
(packet 8 7 13 0xad60c1404ed669b2d8bbc4828c128c8f9293905689b67ce5ef25be860ab49c982f524af10af9ba2f05a685ed345baab1f2aa15b477bc965b092a626f4d54e121615d94626c5a46b5da3f170909cb057a3d69b458b8c6d246095b57cddfe3fca6947929ac116cfb5d0e4f1511747898d1d463d4304a7a762abd4d845d768f1278a9155bd76870f28e43c2b50e8f11e78b15463fc8ba622632d8fd34938855b92d7892d0f709409fe5b5d822ea34099caf8a2c6487cc68e7fa3c3389b519152930f9a84da8c26e630fa3a1d3afd)
(br 135
(packet 7 8 11 0xa716e5b0b14e8b7429593eabc538fd5ba8c4389fb5a2c8ba0e094a556e7b51aec2eeb22c4f6293472936b518bb14e7b0bba390ea37e8ec538ce23aa74e82f5e24ea9d4623c9f13e5b4584d6b3451162f48b1074e9ed1eb111e78c143c49d538b71452d8239ec165fa814ea9ce647a8d77430a7c555a28c60c557a18e43a8dea10ea323cf11498a8851ec9a40a75fa9b)
(packet 8 10 12 0xf750c7b9fe8b1ee3f445dfa8ca75469b2b2a18a19ce0a15339c162a102a323226d0367415fabb0286f10b78ebf4b63034557d6c3b9314788fa182de133120b43c9945534515fa3c6865badaee2e274fd2bcc702563afd1fab757821d194ebf4849197eabcb75b1fa54c84ab2a196f59dfaa396884b1e0abb8f92512d3c6129b1e28f8fd26e336b20a50e2e8cd6def5f13a077095784268f2510992d0dee454f1023b398fd6612af20a8cbdeb63fc8384ec95ef6b0ec8291d849058a9257bd0c83907829057bd6d1628c51a75151154e546f122ac70a39ecbd1e30592bdd3737)))
(br 120
(br 45
(packet 8 8 12 0x16b21c5da9c21e53cf4454875cd2dfa1ef2d1ee935684f62a9d14baca1e495eead035a7e9645cb5c3cf74daf58252c5655a24e0b175d99c5d8f721c7bd6cbe119ac85ae872584bdd5a15a87bdd4e7b025b5b82a1ead5d8f725a5152da589b12255e5b4b5dc5c4dc3d9ab712dafa3227c27ed66bd2e4e09d43bf43f56f6b143af89fb5af61e05bcde9b2d04dcb6bebb1225365a2f66f5b212304ad112c517d84a1692274c55e9571ae35eb74d96d2e2ea3)
(packet 8 8 11 0x46492a2c4257abb11c1fd9a50dee4954622aad476b63dc56c147fb3482a2b4924a3de0f2d45cdc4e9054588f13abb5ec3c668c55194a50cbb22ec55690524e1753afd1461469d35d5d0a4640ee8fad8fd35c5e5a1faa1c3c3f90f1595693b1747aec21d3e5188bbf53a6b5ed2c1474b146146ad9b9ed0a27c8bb144951762ab43156e3147f8f69d56a143156e4144ec54629dd5b3713a538a32b5161314ebf5370fa4826d2241d76cd27442ab65a13a51d2c0c52fa8e6e14e29d315188c14ea3b5d0e1e7b27a28e2e0ee29a4b1463347c5e9629d0714e4251f4387aed7a79))
(packet 8 9 12 0x14307ba8c9615b8bcb56f5f1faa19019a848c5d6f4b0b75da3e2f47e8bb5bc5c39d4e968f15956826e3ead7b809b8fd655af7a5b1c5c6127b884ab59e15ecd0af0c55ea8e13250c550e124b54366ab48499a23ccd4884d8cda1c255a5dac85796b51c25074994318e4ac7c4da86182a38fc556f3714e568bb2f443ab51e2ec57b35175b8b5915a3af54628d530ad29cf69d1168f7e82ee8abd1772d8383059abb2d67b149a38c51ea4ea64bdb5a8c53916fd1455e8bb96c1c7613b1516e31ebf1f0a74088fa9c539762ed3aa3afbd44b62e2c51e21428a85a4c5d3afd4d8f51ea524f58a9370a37ab1e3e7b0875191641430546f523831e3e7b47d2cb592da3883a3c8fa9e6a08e9f2be8b8bd4fa3c8b97aa725ab7a284b4f61ed1ecd146f563aee870f))))))
(br 153
(br 135
(br 91
(packet 8 9 14 0x1438495d7a9525a23b4308184cb52a6312d0773cd1c4625a244e24b6be2341b34a19538f80b5aacb706a9a8cb7a8e51e870525b4f848a315fa1cb45d54e29d092872dc5e3c968a2d242f68b754267229f2d23af10855e94745a19c45185ec5c4288f5ed4c14f455ee1c42c26720774fa5b4530e5157b17a196d9a731531834511e8f9c59a2f51f8e94f5ac47873adc5c609498bbc4469152d840a8e3a45c47af613537ea6c8e91d3891515f8fc76860a60eec178de5fad722e8a9178e86498c424a28ba0c66a7a45e3a20eb28f7e91d213079481c59b6b0c64752a23c47a557a31422e8f3c9c59b39062b24c6334e62a683187a9abe5b162c947bf68aaf)
(packet 6 7 10 0x1493b9396b8774da8c29b245c91508ecc5493ba8e722e48d14982b245a96217ab551a75fa2cafd19b4504ed9e8b2d838acd14648cd24ea3a4ce496967a495e5242555e534bbf62e9f))
(br 65
(br 91
(packet 8 8 13 0x23b170af5899a10b192331d8bd4c105b2c668e2d7198382160aaf8bd144be3a19c2bd62c98bbfc1ae7a2cb3f58d574985ae8abd28f2d4960e3fd052ae4c5371d0956b898c1498a55372d8bbc42f5e24b50550e561febd19e8292a414829ccff628690ba935a83fd2ac94157b650b52b4cf78a0b49145a3a5e564c38bdc5d4e572d9291d23a82af47881cd0a1cdfb4582d2426e0a5e9052b4252af2ea54b540883abd1e11a6754c5ac1ca4d34e72d8bc2423b059496b20a49d1e8a4653d28b4ba99490e74515e78a5b1d0f15e90517aa6bc69220b4d96c262e494979571224269e1e69abd9ebc5ff15)
(packet 8 8 12 0x2f4cd1153d53613afd578f124e142674d858a755efd64c5c5e88492f2f41c4a9366710733a2e27b1545d2e577885ec243c64b0709ea4f65848b18e9572c62efd64bfc26cfe2bcce23282a3e4e17caf83882a448c90547abc15cce9b8b8cd7f8d70cd4297c4b60e3fd0a911ae15cff33a6e5e2bc3c52257c1c19d3623d5efd64857bf44be2a26caf7ec64978cd2f9360cd23a2e8f57c1562931466b9257f87fa8499136a38e85189d4788ca8e8b2726c2f5e258bfc5262e8cb5dfa4d49b29224e3224c8582c9c28cba24e5af5232525e2d705ebf5e2ff8a8ff0ad3ca44568a9c9d46732ca163077ab24498a35a81425d60c557af114612ea34d8a3c9529167929653f6635393c141ae5667afd2a635e932f8b87383cb612cf))
(br 75
(br 73
(packet 8 8 12 0x33431e3e5319a5f10540abc3c52751943050ca633ae5fb2782b3c4c60a044c7dfaa36b8af19a57cad6f5305cab6868382f4ad78a44b9518425e33928a78d0d9a23282ab48493afd93833479389125357c5c4556e1fa18a4263e535bb35e2ff2ae3369e25a9123eb9334be49c55562712929c92da7ab462c1c35cf247cd79691f2936b84a8c7649c7fd549e917a4b1478905848a6c1517668f17fc7c4e889969158cb5ca6096b347678c7d4f22a82c9c96b5e872f)
(br 49
(packet 8 7 13 0xcd02da8e9a07778b34969638fae4b18b1c7d9a2c71f5c92e6a9f18215a1e31f51ce4828812b63f2f848b513ac116a1729d6085b1d48e9224663e968e55b358a9052f45c853a9884dac84884a0547674d840a8daf1f7eb3c3c53e136a3082c2536fd09b212cd518b926caf7eac5021eb0915e2bd27272bec250a16aa71e221573832c4cefd64c5c1e3638f8b527231cf1a1ab44a97a41463d0e3e538488ba3ef10d611d3c8aa7a22b53ab8a9cb478d8e3e5f66833503532535f25a3352d40c5c4a884c558e5044a9c5e31f4d823e959589523ecd4da055eb705bc54ab9392363efda588fc24ad17a212538fadd9a41c5162efd64835c747ec7c8f8bd47f0b2f16e3f52f23a4267ab78fb35e2ff)
(packet 8 8 14 0x19a8384cd264e0cd4c877172950eecd6092c326927ac9c4a84ebf592af8ba7c22a2b60a45456c1497175c8454f582ae64e14d4bc98af4f52c8b11e51f1709d198b122a7947c7d36204b16bb3c2169623e9e842abd1f58bf59223c47b3447672790fd9ea5f1f78bfc3c63e848c5115a9c7c2f51f7892d9a2042052a979177e9a4bd0f24a83cc24a096a82bc51a0b6cd40c7d3652c455e2790671a502425925552f15fb1cf5e31f7f845e8a8e92d22f458a8448893c9149584a3c62bfd5eb702f8bd8483bd8d9af118b8f847e0a81328775a88ec7d2ab91721dc3b96ab90fecd2932740c5d3e1fcc712a26d7af11ea6b90593cd44a92f4d96a05b216129b0f18fb5dfa8167842b341c5e22f8429ac7897d9b6312d4a91a408952825a85b82a3466b1c818fa6d6ea3)))
(br 165
(br 49
(br 45
(packet 7 7 9 0x579157f8cf2bcef5709f0671da8d9e0cefd7fc9c26e5e3fc7ea7c60abc97a6cce3d44f89f3bc9c3ba6d471722e3fc4c909509ce5645c45ce7090af8bd6cee2635f3fc2570929acd968425fb4908184cb5431719a4c45692b09788fd7fc7d36b7)
(packet 8 7 13 0x1552632d18f1f19ef51324d85193628e12cf39896ae53e0ee4fbf6328d08d1c53e41d7a17aa7cbc96c5cee10951b3c424e2b78fbc4789fe4b420484add5b151fefd178af22eff17a5951f8282dce71722f4796c269a2bcbd07b2f936cf4e84eb3d157aa8445d3e3d467c9496c5e1226c6291f5ec256e11f67896a7e2eb90b74d89d4b45bc7d17bec24ff7eb2416a41c67509fc83b25fe0677eb2464abe2e089469cc28cff509fc3d5425197c51a6d9e4bc8b9cc285faff0a61fe5794e2e371425c95e2bca6674f88a97c3362eff1fa2b32d669fe19e131f07350835a8426d7ac984abd6e3307ad0d9e122cd2d45aa7441e9ef120eff4f9453fc146b5284e7090ad399172131f6691f7fbc56e47))
(br 81
(packet 7 9 10 0x5e9dc83a8e24b2d04eb36b317398a3af4a2c14a399a47d72b593a7c3f4b616e0a4d854ce60b71f78bf5156b9ea4a4b5046d4ca3aa6b5939cca99e2d707317a7f8ba6e12cf12d7e847e0af108d5ed148fa2a47c3bcbd372d6684b4c578c5d316b81de0a9b0ee0f6cd38bc41fb2d167a4a6e2e0e2f18f9ce12b7)
(br 41
(packet 7 7 12 0x325fe7b12f8b95e51c929fac922e57d164e23e2c62efd0bd4aa0eb5025583458b9178fbc5fe9f062c5de247d1904db04aacb62e26c97cb63ef166811e8d60af4afa281e3058fa6e6214578c5c5ac55fe0734f83ddbe3eff08d8f8478e71f0812a71f2d8735edd44e9b0bd64abe12b7)
(packet 8 9 11 0x7b0f54e83aad55a2f49a8ad468ff5abf42f53a2056b154a825a3c1d4939751f09064bf62e9b82b3c41d172581bc5c7b2d84e90584bf455d9f172122f58242445f06ff1317fd5dfa6719a45dfe1faff508cd57c1c669f132212bd64845e8afd066066bd4dc251a2f4c514d2d65a0b72b92c247f85688f5ebc422cd2b5848a98a111e9fc7af68b153c88fcc44968e8f94d28650c97458bc260a2344fad423d5a23d3216a468cd3645084c7ca2c5de2712523c63e22b571331fa98b57f84f9dc28277a9a6c2d6a60afa292eb68f8b96d9ab7))))
(br 175
(br 25
(packet 8 8 11 0x4754512f8e9eb1513e4a56e16f1751856d371f97c24a291f2c4d728a23eb76b92d47d728d7ec647f8a31fe8f679090738ba8c47d72fd4f88b3fc979fe1e51f4b59b1514fa687931d3628ce7095bad45b94da2847d372f8e8b716f1f05bd363f2f2a654e3f258491715e9ed144f84fd8d1ab97ec1412aa326d6e35c4d9315bc5cb61aecf13626c3144dc169b315bc5cff508424e64d82728d39cc56f1708eade7aff5e9171fea71fe2d58e28daecf22e19ccdab8734da7c426723fcd71ae5652d13f63669aeae3fc3592a2544493d46b1546d733ade3ef1)
(br 45
(packet 8 9 11 0x6bb3c4259223c9e9cea614384c1652b70a70c6672af634f83bd5c11af151b5d9e212c911d8a88f0af27a7347cb613532628e9156b99b3348ab5ec612a235366784bc56f1f11e539ae010abdb2a3f3d84b242de954544cc7e7af15bbfc2bca31464b4f88f11eaf12a7887726c4f5304dd4d0233425a5ad7027a9a6de2a322a19aafad91f425671933d08f0f86e0b54091a7713b36a6735b8578c94d897bc53e670aba04ee1cd3ea30e61cd2b08fbc59a1e2674b56a9b138fd22a57c7c215ae262bfd35372dadadcc717)
(packet 7 8 9 0x12514792a7c53c519cd6ab7039c959e23eb94f8af28647e9a735bc147f8ff398ff1fe5794c2d485829cd6ec928a2c463c14731ae5b839ade2ea350851ac4215469f20a414829ce1247d9a7fadd6b150cd958c12dd051cca1a8d4233c45d469f2861ce1217d9ab70951431dd9aa35bb5c494b79ebfe3ef1)))
(packet 8 9 12 0x45c9ec6497c142e4af26c33a5f1f8284dae4b7146478cd5bd4ca48a4c7d732f8c882b3450abc50a6c66a5a2dd5f45136579ae5646bd25458ca7415eb7a989b35c9f51819ea69b2ded72bd268f136a0bfe2efd08bb156e1feb715f177e92f2b24f6a6040dd537535195927b5358e5e19b6f0a15ea6353a6c5e5a29b272dc0937aa3e4b5329293cbc9892b508af19211d26cf4793d4c42d50a225fb4911257a3c58e8673a2c5e0b09093a3e5e5345eb068a2c52f22e22f0997cb49394d30493bf68a52449caea7055087f84fc1572671221275cc1526ad0816796b4f8cf45c415724d99d268f20aa989b153669ce2e7fadd6b15))))))
(br 73
(br 123
(packet 8 8 12 0xcd11f0508f4159b151ae083a3abcd728e416e70947c943c42872735ea6cf9683345a52ed7a6c546bc963227ea3c24d715711537d1dae4f467ae496d4e4f43094ac7156b85252e912929b84cbe0aad083828bd5792517a9cd4c2791e5797339c1612097a9cb44a42e65ced68547d169b1922a55e521371750c2148a5ccb68fa2c159ab7041abc24612a192c1c8b909109b98af41d1e0a08dabd34b196335eaf0508ad0d7f47093d3484d260a96c5d7220b2f1699697e19c5c919414368cd362bd068fb9d1c5f867a7867b1873a1c5e8a16e23d7a4251f23e2f2d17e1ae5f1ae14e2e97408af15e4c4beb15c8d715e9396c6ba4e324e616293c54bf7347c14145b9a3d9a47c37a3d7223d5e123656bc66a6fd)
(br 147
(packet 7 7 10 0x54c96a7a51ca3d4e4b052a654e5a54ca385aae69b6182c5482b34a08a2a62b95887f8853fcce3fd532bd1f196689741d7e28b152873d0649ce120af2299d062fd7223cb999e8b47047c7d7213556ae4de28b158b858d841bd722c48347de461d1ec9a3d4e0afd)
(br 177
(packet 7 7 12 0x9ea732f12d25b058f897c167aad25b0725a3fc3f888cfc96a0b1f23b5c287054b63f175695b838828ff20aab5ac7c54e5a5160b3d5bc248ba224bc54d57119e86bbc4ff22e7fe1c3fe2e415ae6f15e15737c15ae4156eab8fbf4a982fae65e33d114bd2e2b4829e24bcbdae25e990bfa9cb4514d797bc429225cf133d0d5a2ac35cde677ec162e4f5191431ce0b4523e2bc5ae3b1f0e70982aad6f15)
(packet 8 10 12 0x16e7320b2f056a463aa7ae482a9e4155a25b535bb3441482d16a6af20a2e4ab25a2553acf09796e0b1d446e6d709d39845caeb935e8e27b4523e4568a6bcbc0c982c76c22e44b53f7708ec1d7e7317eafa2d1ee612eb91475ccb57713a20a45d7eb9969cc8c847d572d82b5c5f85f9cd918c8ab1726717e559ce0aafa9bf44e8b52ef1d5c84ecbd9a33419e3eb9a98379075fd1c23c4eafe87173990512a11f96d4e0aab6b90520ebf15a4551f35dfb5357bc4928aacbe3a26d1f828ff8392f05856f05b59077f8a2cf46bd6e5e2ab252aa83a5e9125a9785ba6e0ab5a3dcc9787fd560e16f650cf4168f55928bf1572d1922fe5ab588e0e1225c78a0ad712e414f114d4e55a976bcbc7aa223c6aa5f8b92329b19cd70cf849eb2525b11b9d1c35e0a4a45960b45c1ade2b3f))))
(br 161
(br 57
(packet 8 7 14 0x142fd21e2b42f82847c25eebd14e630fd23d922d43d4de5fae42fd8264d14c649c3dd5c3ddfa49c45573575fd868e9f0f626484915ab98e5253c5398e8a0cd53c3c2f65a23d9af7a9adc8491f6b96e454b90789fb0537b5cb7ab89914e5fb041be0a539389d24484adc455ae213155b856c2488829ab4ded702257a56b5e2a5a612b79e9e4454fd22a13b3587b5c2067b0953a54aba0ebfaf858e228f9119ebf4285023d53d88a643f884a56221227937ab47a848af481828fd2129d5fb040f34b4162a4f447ec70584ade2eab)
(br 49
(packet 8 8 11 0x22b1715af122a1094aade8a27aab33de31d1154ba0e4550a3c488a2aabaf89f19f119791f109a59154ba162eb90b796a223dc5b8f7a9cb452e2b112d8b904ba157243d9b17ab855d2cab892da4a3cb61225dea911474f8f58b9295bb34474f19a2b59e28e9f0c18b8a7a9a453a4447e882c5d822cb05a9a45561eb0504ba15fac92223d4bfa3a7c2744bab496c462acf27a15396c462a1058fd4dfaab5cc9c67aae2de1e19f57948568ad67c157278884882ade2b6920afd22a415fb2715a415fa2b55f8ad5c55ea6af893c162a30f533075f9ec3d56d7)
(packet 8 9 12 0x55d2c67860a128f55c9c2ad2d2ae96c7419e57040c559e973d92f3dd6e23a79532d625af7a9b3c2971747905a9aae4e9112907bd4e5a375bb349e856d7c45d2b115c83df0eab9057ad4ca390fb5a7c4b44b62a975cb3c64aa630425b8f0f563eeb1f82d4d2254c64bd4a5963115caae4e49cf143d53047af6127e9e27b22a0978aab60a7890522a97abb3c1eb0994a1eb725a5362a2f44697a8f2b4512267a2f436aae48ab42462a2de127ed94879fa898290958aadae53)))
(br 169
(br 49
(packet 8 10 12 0x9392d84893dcc6bd5d82cf2ee1af778791f15b59938afbf88fc3c2be3e1131f0ad37cf5af2dabaac7e8ab12ef75787ed8efe262b90ab7ea632712e13a4bbf59255abeaf171363dc57bf63223e6f0af7ea060a4f4d749ca3d2dfe1ae9cc245c9ae4e884bfc3fb5d42c16799c6ba9635cbfab8274e61ad5f572b91d424a79576bb059e51dfe7b1ee55dae0fd4ba6e2e10950c148e84dd2e12ad67883067849ae5d06778a227b1ae51e96ff5ecbc4b67a47d3d23e9ecb61227b2d8a80e71d8fc646bcb447d9a4f65b15ab88cb3447e2eff1192d59a1394acb5eb151255e8857e8fd968ff1cc1ce8e4b63f755ac26964b4539cc5a84b6ef1f4bb3439847d2e95334c540abdee284d716a2bc96b5d2a425031117a27b2d849ae18a3152e816686baadeb391ae27a9b4b8815782855ef796bf61eb7)
(packet 8 9 12 0x4254f3d11966c9c11f274885fc9d097f9bc11ecd2f9477f9ec8485ac55ea2ae7b9ec7b9fe1ef3922b2593a3d2209c4b94d36cf1054784565a8f2f9171010814aa0b1547c9d2223c0dd1f1757aac4f61227b2d8a8cd27aaf19a4f65b15ab8cd3fc4f5fe19a81102a14d94557c2457a2e4244a91ef596c569645c25a8f8cb344a453c56e1cb71740abdee334949429b07ad5e2e14f61e2e817babe1eb704d885285eefd478a70c17ad5c879090f5bec569649435cc9bbbf60a04ed25fb097ba3d7a1fa8f13d52de252d1ebd7f8c14f460a1f591322652aaf1e21bd3d96b5c3d6ae0de4467b2d6b9ed564951f2131521255d5645462c3cf33d157a588aa0dfa1066714f5711e19d374b5a8aba3c8b9151012651ef5c0ce61ecd18a4b462c3c969458bbf61222a2534542a0c23e730f66bdd6e73))
(packet 8 9 14 0xbf22e3de0e9f0a5a12ff19adc286962848537a0e2fc8fbc480c1dfe2848a89b66e1c6491f7ebfd6e631159e87e8818ac162e22484a344b67a0ad27c5d3d8a9e47ea2b055baac6690920a80884c765e29b1923212aaf96bf42f64b09a3d1480ca56e3c4f50671228fa2c9c848813dd429b67907115bbd5cf50b7849153d6ae73052d2b095babc4551f2755817e2ff034788bf43157f092328e85ebc6133f19a2fe8e20307a5c9dfe07eabe8a3dd9263050c2507a290708baf65e9b78b3c1fb314d94245462c5d5e3dc8d39adc5f8bf9e90780bfc7f857c562e3154e02f5233f9ec242be2e9e909095a2abe0b155baaec683)))))))))))
(br 130
(br 121
(br 126
(br 103
(br 99
(packet 7 7 9 0x4dc89bec41a972f045c9e3226293c469e40ca6c456ab115216b494c4a4c645cc765e24c98a5e7926297c2497cfc5188724d8b2d89d6c18b2d9f96b119a2aec9692d466234b938459217dae66e4dca5a0c2d4fa2a57220cd29313fa4822cfb195c92d84b265f65)
(br 127
(packet 8 7 11 0x12123f332064866622e4ea714e4d8a19ed2ead16223c49c9d9624e83126970cb9292744493c667ab145ad48e89b9b8137a596d1ecb93890d2c47a4ecb8180b75b399ec2da6d2e29c9bac42433f9b94d137b1a871d93d945264a2af318e98b2d74916dab966433345aa416e4bcc69626c127575499c2e4c1aba5e3e524a4cc42fe434708f26cb6b713190898b063e979988f11e5cd3137aa41675ce33454c552670d645a5e4ebb)
(br 92
(packet 8 7 12 0x7934821ec7672dc1bc4bcccd28b4a98448426759176631d4a8fb029ccccecb46a248191f26a494b92118422e0609f269ec8fb2d2f5f0fb40e320f27313e2b3673da5e3f334a89ec64b2c841c840a2e324c6062de3f3346b0442489cfdf610f0311d24a5d96234486932f0fb1a642484acc7513330539a52609ba4d1b19049a34d32126d948c90993cf516b523244e5e2fd6224c8fa7eae47c8b1199786f8f917573b8425932f23e1a4ab9de669b0b3cc697134b89f0de8b09f55cb63799c648de32499a046f0e89345a5e4ebb)
(packet 8 8 12 0x11d4c6064c67f1f17a88851e961974b9ec256a475772708b30841a7e4e29c9f4b83eac48f93147d62b75185bcb49788d89c2425e7a9125e293318f91f99a6d762670927e466671d1972728e938b145a8c59c65d1e32978c30b796ccc5b8cf638f86f2329193aed1e103b3a8e103b3c663b3313f4cd2e5e4b3c663a29cfb61c7c32d2e22251cc5ace6b60c66972739d1439883222424c2734f927087849ae2226949c20c24e697568fb14b7d8486969745b5c27d162b64869647666fb4bc248492d2d7094b848a7c4bdad1607d4b91f0965c9d6a49c659369726623b2d489362464e8b0ea3d91623a5ba2d226518a07b31333acc264212f598e89fc763e59459eb2cb939cd524b422e8f090a4dacb5ab22de3b334dc7c968bd92911060d94cb6b45c9d4737))))
(br 143
(br 152
(br 68
(packet 8 6 13 0x2b609960a6d7b3719a56d46b90c593aac13750a341730fb1a7c795e84699c5c9e56211a9714d4699c478ff33ac5522ac2053f3360b2c4d821e928d09b46b34e632c60a6c19655aa69a3363a738183985165a345366657e8a4767ecd1451364d46b052e11a48a6c43ac6afbec488549951aab51adc12f57235722678757e8a2af3d0c4bfeae2beff99d349985ca355345608a6d84af95bbbd165a14d9396cbeae44f8ee06746addf60bd33a6c9f37d145baaec6bb17a0de9735d565242053e58b368a51c57e8aabd6cafccdfe25c1e51aab090dd490df6920aa7baca641feb1afccd72d3)
(packet 8 7 13 0x7b34c29e92bb0f628cb71ae53b4d265dae45488d23ac55194729da64743da9c469dd76ab1475ae0649d46152315471d5b8abd2421c5ad0ea955cfc9995260a9d862b73f6984bd774916e26cd76987b53976b90ff176628a3c0cf759bb8a912dabaed3f8eaaef65d09bd666643c5bccebe2ac4b9453fcb611a771494bd3716bb0a6bfd77331562ad2e2ada72bab8d32acfb17247927bbaec267455db06c69f028b574fde5a6256cd28e55b4d722a51d156a315619cd6975b830d2ac10c34ab4d4e28cd31277fcacad895265a66087754aad8a29c5e68b0f1565b8d349b2a25b4d25b47bcd5c7d9453febf330b76183b9b4b9b089f28e77156b7a2d8d767309f5e8975c8b749d522e45ca5da63fc7f84dd14ff46adc5ca4e57c3dae6669f5d85c8b933aec5b8ff33aa45cb4d62cb))
(br 96
(packet 7 6 10 0x55cf4bca7a49e6e27a99c09a430e7a136d79bd645d9129a85da7c2ed1a999eae412ac3176b99ed14938ad5c94d7f9590ac9d686c319a54bfc50eba51ecab95d9611734d16e35c4fb34ca5584aa65615cd6513210ab9e9477f8c32dc7f98675a2893ae4a6bfc938c31875999d157719)
(br 159
(packet 7 7 9 0x4bb5c8994561aa42e446e255649c21d56c56195b5ba8c618ab565aed31ae089ac8b54bb5c61c9d56066d652f6512eb158573210e6a392e09751ae45192eab6b8cd2a497054aad464bc756e0a36baac1528755b0c1aeab6986b95b43aad467b628bba5c4b94746b3428d720be8710e9755b5c26d9a89a8a0a355851a6e6f6b8eadd1349)
(packet 8 7 13 0x5146999a7f8cdacc8451817ab78ecb61e11346bec99d8c2dd562ac48957bcade3b2d5d9352c6a28eecd156ff15648572d769d2426b132aeffa4957a290f28a65cccf20738e9590b7b7c75562eeab35c2f416f77b7aaef31d44d265a4b5330b9bea5e96c745dd5797a66ff26a4d4ffab92dbbd15a6971278c85ba5dfe09f44e928916a4842256ea946a5d7249c7faecfb1964cd765cc8413ebb5c8a9133c3aedff49b188ec0c99a8c32e4e47446ab3218189f1fe5c99c8eadd524cd9a0bf2713799add4689099add5266828d72890cd5cb2f0e973c8d71764743e91aab4b8bb186a9628ab2af13176565562af795bc751349968ff2e408d61aeeae770abadb5caca8a2e499bfe42156b93344f93d55bfe92890ab1ff335d8cd588526af350ababcac3fe43335ca5da74d))))
(br 98
(br 152
(packet 7 7 14 0x8995c4442576ff1764dd4644d37176ff4c90f3fc84982730d7519a623c775da255626e4dcff4cc45133d855c9c3054e31d525d94b49d56ff19b0f11313a085dbfc7fc4e5e0f61ee06c719a5f888bfda68958d1c43c39a2d6e2ed270c3549771d7fccc0aba4d5c87d8c24d52a4cfc54a1f2d8e8bb18212667abbfc2dd4649b1e2628c95b4c44d4669d2c87986a9030696ff89aee235b)
(packet 8 7 12 0x30c24aa35586963c4c6695b152ff89d04939470a1b0d94488a9288ab34d264a44cb0c9c55986a90d2c796c242acd210eab618c718ea99582132b55b1e4f1125e968ff063aa65b498e8c71ae89cb6222b461a8461aa4a331c25aa355c4c9581ce6f89256acc2495851b5ce349adc74848d781a2630c84b1e57119f9ec6b82a4e72b5f8931ac4ce6e8b5b80d2b595d9489a4f590ff44e563fcb0c264a5064f475592d504ff25b1d26e1fe7d95858aae4f11a682b284a832d55c4c2dc89b5c55c265b1126e9f96196855cfc35d572da485666ebf2ec9b9aeab84c76b68905ba7c16587d1d566996863c9c97a8e21e5b13a0852e82c727e63b5c156c7a5bfd09155348aad0557270d26384f9a4ad8cb5931dae27c30a36d95566984cb622c1))
(br 93
(packet 8 7 12 0x262b9af931608ab96c4c6195789d0c989631312b6978cd5dff2f103609fe584ff15687cc460a8a58dff1936c9c90890bfe5e2872748444e5f491fe3fe322932f899ee9a4b417aff8ccbc3fc8a3fd322443695a690b93ba35572725e11aaba1c8582464b0c9c89a5e225634d16229c772f25a6068d0eeb1558bf31c1bd4e5a512ff97c86634715b2bf3149e1e0bd84d6e3a046d957ac1103b3abea3cc6322b24be93210a4cbd369727a4b825e872724ecb8e89392f4312f44d26434d0266b227d1343908cb8cb0493ab28e82ae9393d34ab92766d653e59d57af92123290b2e8f315c9250b2a242fc970ce4ba85134d90d2493811a67a6d5e3a51c3385cdb5135728f4990cc5ff33)
(br 88
(packet 8 8 14 0x88a6e5cadc9f8ab1ae124ad3f07fcad6f094bad4928abc665e1731195b4c31e2244c34cc797c263231e42282c718eff18e438c77f9ec1fec79594192895b1c4ad8eff90869aac93a8284b1cdb652d67e2564ad279eda469913a6a4f1125624e3ee57699fd0484972495ff2144821d8e93c441a72b63c0c879218195240cb95197e484a5c44888ff90c0da68909b87889137372ac20cce1f64eff54840d4b43c64bac8420d1727087a347954b3449ae58e13667121464da8743da6cb98d1c6591da08d3908ff1ff09232b70895c9fed34b85baa46582349549897b8ae466cde3b09143b68a3334216ca97aac869a2fc2de3a9723b411fe0d3aabfecb219f8b7087a2552cb0d38ca0426c8487916d12cd658cd29acb40cdc8188b21e79658b7519570ee2334743b2da6b911db696d53e062435769bfe6333)
(packet 7 7 10 0x1672134d186c124e30cbd8ccc45251e1ec4dc24d34b842a872121349a68acc858230c34d128d097bcaf662b912e30c93c25215269a48430ed703988bf25d6a1471873181c8582ff0975a92716f4506955855b5d2eb5848c328a4ad56445728912f8ca5da6464a2c45833d))))))
(br 132
(br 103
(br 99
(packet 8 7 13 0x299279989728e9b93325d37a6c9ed68b096a5e7e14697979490a39b8499d5522352f2f3dd6c9f8b19383a91d48a3c7f87548a84a49492e92f24f1927f13a69f56a12da6cfc9a9134bcbc4fe3b270b54bccd1a07da4873929fca30fe0fa7f30a84a392194a4437899c0ca3a9b2522858eb72f49cb68f090d266623444cfa755aa5d5abb28e2342daa1b2cb67e13f286b6a6cb49fac7119b846c84b2854d3e3b2d04b1d8b54b825a5d0647456cfeff5da8666fb08d5388e8b145b14608692ea35422348f24c9f957a78445f6979768e8b5285394b7b2795f55c5665221d5b5a88d162445f6b5b2cfd2e23446a1c252ad889ec968afc963a28448c951a935496b15741d3c0a962cb492c767f650a72b453d945392d56a34b141d1e4e15dafd94abd1411e674f12629c554faad0674394f25ab53592f2c496a141d1e072b)
(br 93
(packet 7 7 10 0x12916f250ff5b9254f6c71d12629ab12cf291311eb674bae6962e67f13226226fb3b844e7b452964fe9240d639e8b5326cab92b6a5ca52f2f2324742f5129bb384dd7c234b639c745887346ca4053afc951a4f45095b558ebfd6e3fc7fcc45e89b56c647fc968f332ce4a6962ab4b24b73a38aad1c7fd3716173b1cfc566e62e4a6bfec73d8e8970bd1ff4dc5d2e6727)
(br 90
(br 127
(packet 7 7 9 0x971218185de96972dcac4ad331625bd772dd2d2efb28e2b4873f89ed7ca293dafc74a78979fa4f652d95b0978eccdf69316e23a52d1f3d93b2c222979e89392599d343e90653cf6ca12e479113ecf5624841f6ca9310635e57034689bd353d13d9394f29f3f958a7cacfb99d963a8b)
(packet 8 7 12 0x8725df62dcfb8eccc25e6653459e9b3da589f0ad20a672112f1d7dcdc16303163338c87da5c4b5474b8985881f5628799a2c49696a30724f92d2c2a5cf656536329729a179abd34b393f599ec9e6e8109fcad2e28c52d0f2f04be7b3f43cae064fd4b51ca5a8f2b19651e564b4959fe973d938398569d481a1e33330979ecbc9f90f2ba284bab72b15b51897c652f4b2573329a13f5917aa6d2e7b279ba3c4b9274f87d2243e897448e63a40cea23c2d8d69714a498a54bc75961f4a59113ea7c909191267aa6727a69030713ec9e7a8d14a5940b4ce4949c7516b9))
(packet 8 8 16 0x4745ba1c15b19999ccaa875569491260f647a39d42ed951ab923a24e92cfc5263b2b46927131516db2ba383b11d23a8db2abf2b99bfc46856d2e4a17dbbd2caccfca5d1c4694f5795ca448529ad8cb1721727f88d45caeca658e64110e4a6260e6fb9b92997a0c90a8e949020c52869f2989a8e9618656e8afb1867d92f2b15b4442b72996bee6e1fe8d08db29069795c840f65b5cc4e7e14b9eca52f27a2353d2093f51dfe10e6d12e61d5c20e8f2194cae064ac3ee52b911622d52ab88d28f2b81bfc55c5f6af29aa8438e6adaccdc3ed7a9b8ad07b46a63035cc66663fc4ba2215796a94924b54329103285872b0acccd3e27aad2f43993d2b492830755697b334bb2c359334b832eb33d9b89727b2997a2e4ec1))))
(br 98
(br 96
(packet 8 7 11 0x444aea9c3d9fe2447da34889ee52bf25a4b5164ac4b64e8b979294b4f61cca3129ae95588817d1c585f651e567396a2d1ac711318e9ec46620731ae8ec7968ae8fb96b1e52b721e6b927399117fa7c4494a18f2b43887898113119e9753e2845a88794ab4448895fcf422456a1e1e21c449b542224a50a1639b5172d3491149c52e224f64f352222ec5dafe8e9ecc44f57588a06284b6c45ff292969a843c468e26e4dd0e43c43adce253d772228734ca481a1f4717cb51aab)
(br 82
(br 99
(packet 8 6 11 0x12b2deb48cd98d3c3fc23a91a7abb27b58abb34abd76573f1ea9292f969254be922c4afad7259890f5ac30892b351a21d7f2b3ee7f33035cbc2ecfc4988d2ae6b51d3e265243983d8ef6196cde3b5b19a40eba2b447917119692b4b5253d93119a17ecdaa903aeca4888a12575d5fc94a492b33503a789bd8d5b11688a4b2b39cb51a1a68b08b6695b9688b1eebb4f092d85496695b24b2bae9765e19b250929dd9b550fa22c7b1ad9aaed3d6347)
(packet 7 7 12 0x49c96a6677156bf093ccdfe40e5212b819fd5b08e2d68b3bcce6e494959ec28cf643881cace7293fd7e21f470e67fccc9987345c0d6ecd2964f5479594b0f535dac97d1e4e08ecf6aea3cac5391db0853a2c989a68f275593d49492ccca38fb9ec9dfe0cac30f695afc49a5f471574be063d40d27395c0c7aa2cda256730e70348a9c7a92b88a1c3d69e3d42c6d6939e93dbb9031273d98c9e52d3))
(br 152
(packet 7 7 11 0x4b42365224a549adfe55d0f27a21e51dae8f2755b4c9392751d5649c5b7f9111573d23652bb146267259b8235461166550b0c52d4692ac652cd18624b370a9618b15bca59a296a712654bfc2448d539524949ec45632927a49eca12749cf65243d2711703a3aada640c51e5a09f4725ab746aac498cd92a22b1639b4ab95617da5c0c9f92da5d1c7fcce4a34c89aec0c28d95b1e227b)
(packet 8 7 11 0xbf2ac879371872951b3409f21e972b88b4c43ceebb0ab618ff1ff472063d4d645ca59a2fc24d62b70d28896eab5a869087889110b2b36572549ac450858d95265591124c2a6daab9485691aab969158e2ac7f9252235994b0c5f8931ac8b5b86924f1110309e7346add56b51495843fe4aa90adcdcbaa36188b28d6ecd12d4785b252776187f9fc9ed8c2f64e7755892bfcf55baed121dc948870dea913345a844cd5b9ba8d86cd1fe3baec24e4a4ae2228e51e232b55b1cf73f))))
(br 93
(br 153
(packet 8 7 12 0x18f4714d5390f63b0c234818bf92d354e40cbf63bfc5254e3354514b51d9a46ca6624a451cffa4c842f54f5b0ff9086924eb1a386189358b365331428f5131a4bfe4a292ff30ec312523afb7fadc7f8ffa4a4b470674988f2869f1393124d037fc9e9a890854f8811029f978b718e2e5972f25864ae4659190eb674792f948b15c92c9688ecb51e55652b74d93d253434c4b58cda198f4d129a1a7a98a464e2f493cf5497fa5c28f658c8a726a2059a49dea9f5c82369b3108d98c85fe50c46ade52c1)
(packet 8 8 11 0x5cc4c4b68b4325a92cfc8ca8b2f26225ebd09b5ea16d24c489cbd727f8545ca1e21f592cf259f8a6a9c89a5e5f49028b674bd8e5e1675aa5e4e2cf491ec5a87fad69a979fc7444c5e626c119b31a58b2d2cb48c1aac9e8622616f1360850b36634b29652e5e0915699b6912d61b064f43ba92f24a566433f8eca43fcf61ff25089d14ff44cc5621eab12ee730c997bfc4bcba2aecb131fe5b89116e22c733ba3556c12084bd8eb10c7ad9cc97bfc55c4c5be1e24b3f899131ff2197a269347))
(br 88
(br 148
(packet 8 7 13 0x8907d50d31abd14928b7a1a6365111468a58d7abcac36849b5d2fadcf52e030a2d4e4ad2ead24e2b6577726630ca7a9c25eef8b9584917938c74a79b67a6b10e88bed4a214889b44968e21f119ea3662d3095c451a4455d0fa3d51146aa67e55456d2b2233f46d952e196a2ab492a8a2b454b2eab1d52893d544fd31ab937aa91c989111af252367f650872364a15b895096d3124ae7f5d88d3cdac7147197379282de875726ecbaa92529e0d234d0b3365d54aa9ea24e8697b4834d975507742a2450eca97ad9570b70da1468916e499b5068792d967e1ea65c9c4b92624d6e24cc3106b7448b714a49c9d968514f9f8cb40e6614b69a5c9662cd)
(br 163
(packet 8 7 11 0x2d45ad14ff0aad364e24d9a524a4c956ac71634af0e2074dc68a4b36ea116438957fb4ccd23cc414b9ba8d9a4bc9294b19b3323cc5a649481a674d2224ae4a4dc486b72f24b33a68c58e7b1036693d5354513745a3d6a1fd7e27a21cfab502b4c2a74587d25e536664742ae4ae90e55d5d4cd7eff6994552445c9429325668a31ec9999a93a2e9a5a492d24634f24a3ec93a2e9ab563a942f33d24b4d16f4508b5ba3c5fbfcab5a89ba8c98a9a10f3ccc572b76684ae9219b211272798adeb92564450f98d1493a2217b3392bfda689)
(packet 8 7 13 0x4ad2f025c93579591d97a4eb9097476560d736d364eab2aeb184bd5d1dad82953e2ac5c9ad2f5793bfc25c859789323aa50a36b90e6e2dc4994908695a959628c3392731a5daf374782dd061a54a2914b95925979034963a437f8286879289bd36060933688edbef34d93a249755ad4097a2ad45155ac78c812ecd5c85b92ecd7f8ad63d56420c7aacfc2f5ff319285f4e2c70d36694a0adbea958e3ec63cfc34ccdbed6dff2113f63c9449dff3d5165e0eecb28b750cb2859a4bab44f60631d5a18f8192cfe3a26ecb40c9be04a298e31c9b98ecb7d8c781de44b8d32dd9a0b54b8c5ad54b492bf3163c84af98b041a1d970363c9424ca7698ab8cdb7ad6cb9b97b3ec1268716f69c954acb63c9e9b33)))
(br 83
(packet 8 7 11 0x10f12755d3481895c0d7ea521e95834b2493aadae9716e3984ba574b43d7244d2b2b487a565664e6d55b0452e4e11d5cd6e5e23a27d1d55d5c2aeae2aec38194749c0db3145d5d27612af4595b4c0ada5c9c989254c69627a752ae6badcbc23662193574b8bf2aec317e55d866d2071d52cada628e98dec51c5768f7752a632b15a1aca343cda8ed6d8e155a2b0c50888d5656a51869790312f81a1cdb3d1a61ed562567361ab5832918614bb2bfe9a073ad9ac499722e4d69b11a116ffa6add6a4f49ecbc9f116b70737f8959cd06c36092f3d41ad868f1694c6ae7aca449cf527a4988b27b0f42a34184eb1d5282a51af511226c6b52a1586b969893d34535eaa529e11b497f87543cf75b0a5468a18ecad8f33)
(packet 7 7 10 0x12b137398ff9fa3421c34a5e6640c474e73310e55d2f2b5f84ce625acb2cae7e8d5bb349e94f12e8d28a4ae8e49e9f2f5284b856a5daf5727b2f29f33ad92f3345ca3662d319a4acab46846adc46aae7e3d8cd09fcad6e8d4b8bf28b2f12566a34a784debb894695d256bf979b453eae039d5ec34f9b9259fc754ac7))))))
(br 129
(br 143
(br 96
(packet 8 9 10 0x137a68ab4de7b5d17258c559ff471525ae674dba89fd6451cb0d65133796cc42eeb91972f19b59a1846a64a1aacb1cdc0ce75aa9191765399ebaffa3852c9d3119a4c5124c632ffa6c84568b730dfe5bc4f4f359265562b291264564ee55846a5d32b912e0d66f25e4e0ea9746bfd762347fe154d17a10e8d5cdd4586b32d44d04554da11b5566849e86a5159ab82dd5d1216c5baed461950ecdba96128e9fd665a2ac26576315562ad1a5f12f29e8226c9799e8eff186156912af771ecaba7ec32fd66bb29)
(br 150
(packet 7 7 13 0x2d53f0bbaccc44756f49098d1c25d12b7bd8b530c25c9393a8ed31124bade562a49390ea50b1cc61e11a734badc5252e16e9754b3d9625c44b344b96e9b28658e8e30d6e8f5dd145cd1221d4d1865347b54cc597370a1c769256421eb22de3b499f893aa416eb58ed2521a695912ed317bb2d1c4dd964952224a6b5d92751da76398aac1567ba3aba5cc123615dd0d9e34c9399bb9aee7f29)
(br 144
(packet 7 8 10 0x65a35ff4d03ebfcb946aec09767d756a0b94dcc59a0ffa6b2c5b8b113626d62b765b3467897d35febb33d8c2e43fcb946ad6ba28eff2bf4556a62098d5c4490ea961aac5a8b52638944bfe9a7915d5392f0c34ccae9225ca7a2828e995cb366228f2b196ff05d9889751e5655d6393aae9ad3)
(packet 8 7 12 0x1372e45c81e69a2de7eab2e63b492923fd9e4ad37a6c649882f6c2899f838a9c4bcfc59d6314f6542cc5a64fc6785bcae7f1d0fa698b0d667f411a634e9a57d9f195a819f19528d333ca4cfce31d15f8c8a4cae7ead15a3fda64dc07593b4eaf2b8c9672ce792aed31a76398d35534526e69a52574aec745e454b4e8b41a6835da72b2b2516925d652173410de49ca4b0d1512bb9f82af6365cdc4cae428e8e9f8932ae21e9234ec2895c869b2c16ecb878b72ecde24c6b8589def69b69d5c95cfe5375196282794d963428cb9b852a3c2368e3ba6c0b9ab86da399d369369d1662cd))))
(br 148
(packet 8 7 13 0x1928ecfc569499f93d466ce43e62d31439393f5261e27f49161a1c75232d0acd2da649e864b4a382b54f4551eee1132b35e92d35294b147b5cac1fea199825d1727a1aed9f2128623a8d67943294c311da1b3ca3a9211af50a567c7687754587ada5496989f919baa151119e267758c93f13f5dcc61e88a34bcaaa4fc9fa94e31d1266785b87b6797639d267eada295927ebad24b2d0e5aa916e6588710f49699376285568e2dd2da1c86d202fce693a1d5ca58b1a385890f4769c3e6204dd9e629bc3e7ecd12da1861cf49ecc67e1ae5b55b690c35286d53d765635e6e05d8a562da64f3d05b4694e0b79996d764fd4705b5db36eb3187898ccd5752c2da8d29e8e2ae5da367b691474ddfe61893a66cf46d763214aff35cad1fe5668ecf4dc29dae2e4cd93d0e42c1)
(br 153
(packet 8 8 13 0x2b32d286176c193d043359628b475da4a18ebb96cc45b8ff3c95f50d529f8b70b1bab1c536b32d98c742eab909ea3573695a8974c44bab48e931468cf568a50b10b71d3eb3d6b75a28c32b452986c7186bb07b10ec39584bab4a7a3446cc572cf60c6415b7d12e2b56a15a971333133f0e8b14156856553550b549d1a555598ed0d9e236637508d30d762628d67b05722948e8a5c5a346794798a14a68afcae3a33c0fab17aa0c65a5eea792624c52b6789bde531b2cb45286b6182350651cf72b67b058e1364baecaf9472f35f54cac4c4cfbe9312d289a68a4b3d4d28ea6cc6ea790ee66898ac56e12ea5cc4b5678975da2c51c2e6aacf958226af4d98b05ff21)
(br 158
(packet 6 7 9 0x46442cc48e9318caec12730e1e8f18693aad772d29a4b4959672de7f1da493f1ff2b19f2d888ab2ec58b4d378cad450d4e28662aae5a18a9b8c54deb32d888cf4de32c1)
(packet 8 8 14 0xa91724fc2eeb79fcae8b4916a5165a2d40ff34ad6bb434c498d1461cb64e2a4152694c5fe5cb043e8b9049cfe9aff34ad6571129a1268ba28468970bbbfcfa47d156a8b29ec195c647f931a294b08ba4ae65e08d5aa2cc1182afbfc4693152d8296b1e57210cb10b4598898a86bb96855d34678ab60d7453583311492c21ae629a5ff4d041a2dfe2e69249cff58d756a1ec5de9645bfc35d37156ffa6b15832b18eb290f5d851b1c31e56d762cb62257432c989b5a74505d2356a1ec4a916ff6086d063b4d4ab558cac4c54da2cde3249c08d93aae86c11fe5161e4b496d947b12d4486bb2a35573102d58f2b4180ce937f89315a8363caeca14b41b1e5ecf179a2869caccb2320e2d363ad6ba5147f9724acdb5d67895a92c7a68d331c1a6995c98ecd98ac64347)))))
(br 135
(br 93
(br 148
(packet 7 7 12 0xaba0e64aa451e0f2119a2344db36621865259b3315a2c59b4783b4c3163a0da1cd1a85a281b50b456481bed6132cd1321576b5695966c754349066daeb31f90cfcac9078987b2dc9f82def3578fc741dd6e0baa2693774bc4eb72d14e4d88d5c84bae59a5b8a127a89ab40ef1f46ae55611ca72dd86c1)
(packet 8 7 15 0x2631d11350e5b3d02af1da4cb6b616a48c4cc39fc7c1ce5a484a18179bbc4e923d6831fadcb52e24296a274783890c9c93a3ec30adcb6821427918650d1fa0a257af560dbc7a88384fb347acf583419394119a3352f3f09aa7cbc89f66dd682c18f88d12e588972db366229c83a4e306638b2b651da649c4d53ecd608b125e7f1f90ae41eb3f9892d1ea30e5b491ea56d5f96cc66644c658cd2ca2647aa36b72dc5cc68ec70f59992dada264cc96d6e3e15999cb411dbbcb6b71fa49272b71f8882aef27d5540ab7acb6b71f9087a97258b343265a57c5d6bf5b8f8b5a7eb72ce2dcc996d7e66152b1163211523d962c9a3a14648f547d531127a27c1359a89bc8a1a2444a355611f40b344f9528d5cb066345))
(br 98
(packet 7 6 8 0x15b1432998b3463b047a98261896aa49396ec19484451ac101da366651e4f2d63a2c2828e9ceb6252a528e47eb72d0a5a3b1d5215b0daa9a08b723b3fa4cb56a141adcb49692d9492746a942a54196bd582ab)
(br 88
(packet 8 7 11 0x11d0a5b19474ce7f5d28a8e99608b52b2e8f2123a21d1d07b63a96ba49c49ebb4714755931adc7e42d30a592927a0892c4d1da484760f7923b4924f11a288b0f58faae42b502e6eb1d989272de82172d32825066e19e8ab716e0cf49528672e44ddee62cb8f8c717247cce112b969a6c1fcb94d94118e1ec4966e7f3c84498ccf3147b2e8e47c4c5974716e4c68f5b28a1fc61a2452b2e634b087ad9862dd373f087518814db4e52cd)
(packet 8 8 14 0x4bb0490a5227eb208dba88d94d6e920f2c125a3cd6e820e628d822f54133d6e8acd04394d2e23a533987725d82ab14626cab60b0c25abac76b609baf51e4dd3e25aa0af44dd7a6f1729f4b853137b199c9b9635251a735bd6c14996cdd7a5143993729a8a8d5b84c879baa342da7d7331668334b94f99c559722644c9bc24f3729a7d9a9760b2c4f96328c5047bada6e8e172ab3b89f2ae4ed311da288b949075a8ab131a4d1c839314dccc948912d63e4a44a54b1f15290cc5375b6992913626cab61c7c504add1556bd156988719482ad874ba2cf582a7))))
(br 144
(br 99
(br 153
(br 101
(packet 6 6 8 0x9910e21d2797a3aa512e51cf62656ebb20e41c4b52ecd4c825d172f47434e4f2952a4c19a28e8d4c97e623d5272de0e0ce93a4c19d0a871471ecbe4bc69d1d0e52c69d1d4d93a2d4ab1)
(br 178
(packet 8 8 12 0x4752717256b240adaa4f6ff469a62b582c316e142cd4c8b74b464afe0e25b4b0ff64afcf60ee4b3fc8b16e62e632d4baec1ed062ae7b4b8cd508852b43360eb727e34c973589720e0fc8e854592514babe2d7f3dbfcee1fe7ba3ac47a85508b5c853a34304f6ad7fa16aa25a95042ae44baa5fe8d9882a5fe8d4b5f615a8ea4494bd427efb4191d03f34a3516ff08356834a0c777f91923aa90837f9a45489156d64bac350b3c469ea938214fab17f92d1633f25a24448b4d2dad9ac3b9fe96aec4c96a42a2d2e2925ca5a6909b9756b1d24e0ee975d83b45a359e3d52b08d5488527ecd58bfcf693)
(packet 8 7 16 0x60d04469822359e4ad4b5529b2d26e618c349e5607fa34cd83d5577573163176b7f82ff074fdff41b1d24b593f95861bd461d24ab93fafcad0629424d532d0a5aebd5a6525f60cd2ec52c06aaff0cf459a65766f27116282fbb1d244a63b2d0bb127699ad72284a594bd7225d28e0836191b550a946cc4a3de4ea26f2794a020d6c30bf83aed422fc2fdff5b11a57e3b2b4989fb34a6bfc3b8bb66d04988cf24ca3de47daaf297fa344592b9b8abcad06c3a48a920ebb29c5652a53b3c15b42ca51a09795cfe3aa57a87db3c5d9f72910614af53e94d8ec065a732924dd49498971168ea947a8fb46a3acfbc8ff2951d8091d169aea9b273fc214d3490cfa3a8223422d4a7da4bd562b5)))
(br 128
(packet 8 9 11 0xb114a25c4ba2d62f515b7f8ffa686f5ae3a9314d3e8b16695b8ed542b6ada287b15f45d5ef22642c516cdaa8cf15a4754a4754b58cff2d7dcdc13258b2d5a20eb158c20f6558cfd9a3ec3d6ab3f20e15b07a2a7f6b8ec9c1fe0e4b8a6a4c9909712e37a2cd60cd3792e8b49a9596534a30d7499473f23a19b4d65d8c28e8e1522959b2da484cd1ec779ad86bcb435e5a7a9f44b6f2ad08b0f69758b342c52e2c5763352d0fab145ad44c841d166b52b2e972f29251d9a0c35491d23a9752d5c5494b4b9688b0aba6a94a582169aa5a39ac5c957a6a4c4b42ef1d39a9697ad861d5cad896a15274505aa951655d2e0f793e89fbfc9fcb5f72b)
(br 148
(packet 8 8 11 0xb114a52c1aecd968cbaec76b74923a2ae8a03eaedff491261fe7d12e6b5dd9e7e186152ab0ab3982fa44babb8e8971564baec2ac549bdfe93b3cfeb70703e8ad889fc83a3b5b9f99627f2727f5b499273ec4fe3b5b0f515b2741d2d9f3715d3068e1eacf1498e9267319e1ce920e685a2b0c6095da388b23b5ba4b5eae1536508b56a9c60b3e962a450b3430d5a2a63a2b5f6cf07fa35526685c942cd6ba4e7f2b)
(packet 8 7 12 0x4fc4cd2dfe7b1fe1073f6682e42fa656366cc495869a4c8519a8ba4a959633495d256ab1127b595f1fe2844964e6b5aa0e961077724e9692f2c542b59587fcfcfb2c69f8c125f6323b3f3ae449792e05d8ea5b7949ad43ee6e73ad854cfc4aae52d172175522e44aca1498ea5d5ac74b5861a8656173551925c92efb192a1188851a47b1525c9d58230e5aad12221443853bfd86510857fac5525c820e4f470c3958a99388b10727a39bc0855ca2e4e93098dac83d2e4e304508a145cfe56ff34a36cacf))))
(br 105
(br 148
(br 102
(packet 7 8 11 0x16225d26777fd6d270a512f5749cac28ecb839490b4ccd970735d9c54841d5a995d852b2d6215795d6d275516249d46226b6056d5d729395b5c6b849d5d2e55c44936d71479f861a8c37a6ca2a4eae771762b2993787335c3fe8b5749a5eb71f)
(packet 8 6 15 0x28a2cec360c7c41eb628a1566d2fd6e3f2d1625160e9fc7435e5625ebf2c52656c8895b306ab4505de235b3ad1e3e24e5a197550b12e6ae1975b97d253f8ea944cc5d9273f838476cab1294529452831d83aa6aa24d490e6751274b602c123a3982edea992b64aeaf1d8385d5285ca5c49a9441ce675548ff24f0160d5432e4e3fe920997ad6d2f17333b6d9cd62933f12f3fd2f771ff67197277d85392b608772ee973123126d526af45add763e8d065a5c618ff49953070c395830e66bb24e0e47aa87722249d963fd2749a5df624ca5d244fd272b6b927097a2cac4b8770e697ab861cfeb2186bb0a539a9c24cbe235fe97a2d6e3ead))
(br 127
(packet 8 8 12 0x19c2ac266aaad839fc93824cd23ec1cfe2b621d972fae8a4a4d9ab115a9884bab692263574f854a64526ae9f7a97f15a5559b571374720e41e7e49531a39554c6ae2b4abb34bd957b6cbcae99b47a4a4d63330a4a3449ac6aa4fc28a9356cd411b5d55d1e4e5345c9635503ecd6b62e6aaf5152568cda3d26670124e4bc5589f09f5dcbe8ac1093a7d974db184b93f4d57c1de9a53577579989b2e6336f6bb13611a66ac5764445496a22426512cd5da353f572f62253504dd355275336ae7709313335ae99ad707b978b9a0935b181ee5ea287ba0deeee14d99df4369362944f9f499ab6fa5f12f4d4bbd06ba5149b5686b13ebb182772ae9a75044a34a64d4d6cdaba5eb71f)
(br 92
(packet 8 7 11 0x1dc49cbc4c913270ee0ee8b4990756843b2c22c8d44a4d9ab10adad9ea41cb59eb3f1820fb6b83d164e25c60893838c1a3de425e7efb95c04536ae12e24d4f2baf89723a933d65e162cd438336af4d29a2aa22ccba6dae4e0a4a26d7412d759b3a1c6695d162cd43865dad4d196336cb3193d1f1733089528b517d549dd2a28b5b077519334a877498c92952f4d3e9411016092fa4d14a2961b194e2022c4f2972f8a90cea73ad351a24c54875609dc60a9c2689359c6f93864c0458d268a975681dd468907d1a52644a5c5187d2241c51a9749ac59b1f)
(packet 7 7 12 0x57507938adaaf595dd4795c04608a7bb8336b70112e565827514a98d253e27cada9d871f0f593893b5d6228e2b70751cfb2b08da3a7e23b0732cf5a2c9e0235cbba5c576b2a693fbed5c0d727538696bd1c9fa6a4fd49a686bac68e159bbcfefa2ed472629fa5e8b630254549d68ac30a95dbd6ae4c5575394d1829b182f54b84d4eb5d27e526ba1ed2f7d6bd6e3eab))))
(br 93
(packet 8 8 12 0x5fa8c9f096d26bf1f12608d4bc7d6e41ce7291074c94712650cbc9aa9b1f44897129aad2caa9071dcbc50829ccd2e25f4b2669783d8d160a147e669f16f2914747d1228f615044b8bf83d554299608ad3ec19c37a4e474ca847a926b70fbadaaa039498fb34ac47d92692979fbfc2033f09f9a42f74db187fd7e7e314281f68b34a1512934b84d99c98933458af92c3dbfca4a872906b37c7e7e60a5d3209944a3425e668b25e1744d686f59981766a891fe8d8fb053eb9)
(br 128
(packet 8 9 12 0xa514abf13f499462a46ba2516b7060a5d964fc65b057e588519173f4cd6f2923e9592b1524ae3ab79f861b12a91f630cd3490ad1065fa94d2186b70fb1f761a48c38fa9513599b8c10851aeb695afc5291f4cd4b51b0c5dc49c767e47666b7949cc13ecb30cfe15760afc60a7eb74b80fe3baa5eac30b1498a692929d2666b70a5c1e8aa3b2d16ff03fe9a6965899d342ed658214d4990a9720ecb5888f839cad26475462c49345cfc06b49a5e7e1974d01cb2e9a534591f60ccd6eb9)
(packet 8 9 11 0x25a93d0c99d6c26c132874bcad7e2868d5bcfc4fd2b4b8b2cb5963ec4a65a1ac35a367e975b827d2ea326c6089f13ec15c8126b94fa5e4ecb1720ffa6d8d3f4687d849d6ce68d51adc0b1cddf6a339b0d131f1495b99623e975c8c325dfe32c499375ba4f1f338948975ca8cc31724d88f9ac10cd68511f11fb08c4d6934bade7e2dc97ccc52c509a6661ad3f09329ccd6e658b449835807a53499c666975bae516b1)))))
(br 147
(br 102
(packet 8 8 13 0x162c704cae5eabb2af330d335d622e545256ff5ad1212ed308fb584bddc47dcda6fb2d6a28990de975caee7e10e1ad3ecb032aa4fec3186a3314bc84fa65fe0d699a7d72bb60c7c2c58e5d9379994758cb1cb46992e2d92227e60aed4653666b94dc23d525cd163f310ffb489baf6b25e55912b69977418f85152ecb05652ebba19792f25db2e8b0725a31e562b5595dcfe3b010989626b5184fe6f6b2966194f29498a4c24e627adac58d2d8f134589bc1c25d82a1c7d9606f51907305437909f924c15090769846cc4b2cfcde50c349025a5265a4de3056922de4b4a5a5b28689bd52e9929683a7e13141cc375509316984b112b4a7e934bac57729)
(br 150
(packet 6 7 10 0x13d018379958a992b1e8ec5256514ab97c4feb36398c7ca78a7aaec213e8ecae8a324be4aca0a7f1d45848d94b4d04446830792c048fa9729)
(packet 8 7 12 0x8f888d558e75223252668c91647463a642ae3f4d3aa5c6393f8f828f2563ac6324cd3f2328b28e47e7e7594a942c31164ab24942c34d95c7c2c67a47e9b19528559eb010f546844bd6822968f1113d29a9eac54b19b4ad488a3e2674d4451213d53963195284984aef2938ec060e20e9314e4c5764c456d952627b675ec6408fbb9b67e998abcc4448754bcfe571f4888d11a465115a562a52233f0b18ca66232464eb2b8fd345d92629c95ad6934b91183ab48093fb28aa8aaa4e030707194a959655c4ae9a9f9d63f1d54d140a53a9ac4fa2d4e1fec327d7613ebb65827ecebb5e846aac55a9c1a4aba6b14aeca44d57a5152b17a1465150e6b46d56bb01888914cc2657644af44cdfe235335cd344b8734f8a5122ab18a8d1227fa7cbe294a7266a0a7c5a8f548aaceb5d13e13ea70e62ae8e6d9596799d163ec1)))
(packet 8 8 13 0x99a3c4ce62c519a141b69332834bc5bd51f01094b158618e8b30c60b5d0195c4404994b16b631c0d7314cbab863b16f749adca65e29266d842b45f52e99a495b20e63a4d53019584a52e4c4295274f54b1e671d0449769f2f85aa6cbb39a524a45da445169294924224acb05762a444d26b626ac394b34ee1eacd0892959b45a389b14a7323b7d17a5d949304e623a6f9489f5597ca48c144854a345ea6c9f2935f398a29ea6f94b34325ea4482455681156c9294be2642597a14d76812959b774b8972aead27ea318a1cd120de292bd2f9cc324be9748aadaf1f)))))))
(br 125
(br 126
(br 85
(br 103
(packet 6 6 9 0x25b430b796c5c2de5a0ee4f8fd8c0e64d96f638f85bd8c2dec7099bb1c08dbaadcc1a38cb44c98b1c2798f478fc0c459ae0824256aad0e689b5d2e2261dd061cc9b226975694c23e9b399ed8f3f)
(br 138
(packet 7 7 11 0x4ac60cdc2be6f6f098d4e3e9b9134745b96f9b97522d0f31a3c0c23d5223b475b92b35c16f1fa49119a983175d829aec43c7c5b89a847dde3f498bcac5b8ff3757d8c959ae31cd70af15aa3bac7eee464638b525d2331a9859626c7256d7a3cfc2bc7f21c549bcc1b5832ed743093a1d062e147610cba1a1c17b69b0d8c4388bb4d0465ae235cbbb5c668f27)
(packet 8 8 12 0x10305195e8761cfc648a0abe2f2701e54727659314248886d89a1d8f4722e30496c5e4e1174d25a5f1134592b8481bec7179693112b29b618ec264e892128988946446ae41dd1a1dd070993b068ebb27e54e268b89fc449fc2656287174264e25b174dc899ae90cfc4754284c9eb64242662227e9b9a6132d18e29b2d40d131d1821473d25a51a2496b061327a3b144d4478a33b96f2d5d80bba4d4e5b6f49d2e16f0328c58d0e5babc5c88f2dd5e2de12bb0e623a96b1caf819ec54d769388ed4e0697a689f206b713e4dc7384b1493a5a2dd2b49e8a49c2f9eaed822dd370fe4bd4c5bd1c61c9c32ceac718640e8e23cb7cb6a630436b0c51b1c8eadec6bb9887b0758491358d1c84851c84da07b579468762b0e7f1f)))
(br 99
(packet 7 9 12 0xa5c7c15ec58fcdc81cac8e84c962a39b85dc0e575f18a4251d22ab19b826d158ec0e561134769abb23e47ec689820d967981ac663472be485621278e87d15ea9959ad1f2229a91f9581755ea910e990ba9bb59fcbb8a9350f64d6d73f046add5398aec1ee7ec97bb0c1472ed6b3127e23b4f5bcb6262cb1d1118492d8ea0c4b63b539b858ce68f0a613539ab51ec325a176c322b132e81eea6b939a6e3ecf)
(br 92
(br 103
(packet 8 7 11 0xe622d029f065ccd3e951ee26c24a5c8225c96a6e66ad039c7c98c0e3a42849931818934fa251a09306f90d9cd2612665b911a2c555aa911e1a48d4752e234484d297a068ea5c888b1d0e2a9f45897a2c4591d4bc0c29a5f45845d1d0e1a48ea2c1cd97374bccca38a9c250e17cc92b69ef749ad48b917b1842c7e622428d131a9a864c68f1d0854686921427cce8d44d265a25d471aec3081127134bc0c8ca224851920849c248d1522453685a4bde5e11649aa422d262636365a7c8fa2625a5325f13b3a5e66bb)
(br 88
(packet 7 7 10 0x99893c7c578c295bcd3451c9793cd4bca5622b4b28e42a2a8722a979ac442668751e2a22f7b4b8a3cac49d0a52e3f2fa6c642ecfa2ed2a428d32672f0a32be2a99adcf626b695e4126858bd851226e2be6b1714f536f72f4bc8451da62ddee20640cf2b78e93e13e9713e0fb114cbdd7731)
(br 138
(packet 7 7 10 0x11912b4fd242bc95b4e924fa2413f451a7498b8bf29235cf62648acda3a4c2934b40c5268f2b29333103bb88fa8c45947474f9498ecc51223a9b83da2c79a3c0c4655e428146935da3ccd26b709f8889b4d44fc44fe3dc56b4d263dd355d8910fe608932ec4c9fc92951ae85be85dbdc69c5d3f22e34d265dcacbe1ef1f4ad6ec3)
(packet 8 7 11 0x2352d34c699865b984a385f2bd035b9ec8b95b659335ba5c0972295e91698af0af8bb4d9230449aa4819264ce3a97133a6abc3289897d3e1e457933989963aa35ba242be2e5a8478ff1761aec49849cad6e11ac36085dc7c51adca284694f97a4d6e970794a84f97d1a2228d5bb044be3212b97a4d6e1364fa3430d1ab760d949a4b5492560be794fadcc1095c7d6f310818c840c244ae5eb74bd94c24bd1115e2be232d0916995e4fd244f84fcbe42c914d4991f4ac8fccd3e484a310929f49a6a629397add12f7))))
(br 71
(br 169
(packet 8 6 15 0x2bcd31966b95ef723abb12633451da6930f74f866aeb498baee2a22e22f41669152be3a304d713ed32ee6209b98a123d23a52612492126b88ea125b5da84456920bb1f988af8eb370a3519a0ce98a4d7610ad32ed3e24d5e6544af47b8fe578cd2129f22e2bdee935dac445e3e45e2a0a188888cae2b175db0c5491d5a8d74763226a9711997a3ebb8488ead4a91767bc64be0a93288baed7a47d1d5aa2426cf79891d47e12b104acc63315be9091ae24612b50d75a92f4ce321966251c266938ccbc2b4cb1f84aeceacf)
(packet 8 7 12 0x4542925bc56be27c5e9154fb4c2d31549aec1eebb49ade8f2b22a146cb1ee84aec455ae4563a9fa3c9c5244ae9a0db4d93d8d7625c9fddd9e52ebe16e8ed24a58b519abd2deb33127e938cf28ec627da709a3c7c2b6962bc61861d8e561874b96aedae2dcbb2b72d8e857bdc44c5424d5eb122ac393c5c5795a24c19a938c9498bc543362e24d764f95e895e92b23e2e69b7ba4c28f2f5d88ec5497cc63f030872bc40d1291af91923315a3ccd6e24f5b4fc254959198b91582bb15ebb9115262f15618b712e4cce661ab425a732593313339ab61224c9788cb268f334d8a491a9f61aec24ca3a3f33849494bc84cce3aa967d142bd264552f7b87bb3517658af28e8fccc818af51e66b122a9682134d99d7d5e935b850eef3f28656e5e293478abdc8aa122dd098eccd9f37))
(br 64
(br 169
(packet 7 6 9 0xb50853da7eaf2268eaec25da65d89722a56d42bb15b4ba2a878b87bb2c1dd5ad322664aecaf49af46689f5792b2331d22a26e33310cb4489f266773d92f09698c904dcc6d31909f4bc2576b110926d5a097c65ae970978189712e47e667584a4d6a4bc96c4cad891454924647b96ceb312664be262269f8fc2576cf)
(packet 8 8 12 0xbb2b425d4723aa3c55264488745d963248a8c949c5d76bd2562f6920c6972bc5263aa38f8a3a3e890afaf8a3c662b334992f30495d0457b2c518c9898acccd269f19a4c4c91875ac3f634d93357a25762b71f09b53d7349caca48a4c26e72f262979478cccdeeb70ad84825d06b71eead4d8b1c7d2f18313131a39638f84fd96661658fa6d1397c2576cf0f74d8af498af64899b35176588911f23eb151d2c35e8e2c7478a8cd28f318fc0c47d1d98851c74849094388ec255f5fa6ccd6e23f3123f0909f8889fc450658d1f84ad59f37))
(packet 8 7 14 0x2668ba7eaf1ee146cd65af498933c4933a48cd292af09fb18af8ea8e3e28a35e8f1514d57a8f3349897081d6546d7242a4b34999498fabd8ab71060d74bab6124b44bd270954b3c5d8bb2bdee2c6bb14621cbb50833c64a366a4e8e256f7037c6576c111d6597647d5e8926a8884fcd693158b8af1492be2ebb64893b048b9175191749c7c9393526b4926b118bc545795b27f6317656857b2c2bc9f29dfc9b5326a146bb98d7e3e13f272224d693158bbdd864cc0f734a14a623499c24cebb0a9c7e122671928e19e3f095dab443825e5b5310e40d2f771635dd1e3e32421267bfd1e66033d25772d8baa59e32c8babc629ee19c8aabd260cda3a4d96bd2628484ba2309568a4a5d1d12ecb5a847e663dc9765c24a192f1d54b3e6e73))))))
(br 136
(br 132
(br 151
(packet 8 8 11 0xcf10f471294859e058a5d0ed7116cf5acfc679292d5922e4aecf4a582de96cf60ca6564c447ad4c108745945087a2ad526cfa3c0c958a991fa5cad2e4f5ae098a4d362537b0c54fd2dfe6714a3fd8a5b43a8b49fd4b5d58a1e8ed319211ecf4d8cf324ce4f4949291e8933fe433f6b8a3a6ca28b68f13661851a6e8f4b5b867c0d3f1537fcacbb943b58cf90b5d2ebb08b5c91e15293a78a90a5a2b4cb4ac225303a2ab45b93e47898d145c96b47d253661aeefe2629b15b3aa1c26d3ebb0bb1525ddcd262f6872ee06cf2d22d37ba28b52e745478a35cade8e25b3712651ae45ea5a9e8cf45e0425369a1890b4ca3adaa6971534b97a28d862d52167aec17b69478a35cd75aef7)
(br 143
(packet 8 7 13 0x33d535dc5d8d3b3d6c5def611a56ef37bae95ba5d1c34ef6a5858d6abd28e5b8d333e4230c8d63d76932b058e428ab1eaa5ecb1d868a0f72bec3455e945324159b1b1d9eadbe863b0d4518651d2e9b3704fad4a334ca4946171a4d8e8abb5e857edf530a34f9476381ccb524a7da61868d0b54fb4d776307fad6a74ba6cc444810ead298f6c71820f6750533aaa58f475597724d13678bb0a93d95a8715a2b50e1dc1b546877b8c929a951768d29ab0ab58f6b17615a87578a92ed477761cfc13eb52ed9e54c2ed96b57f844a8cbd1a6192ad579b45784fd8da6851467bad428d1228d7a067ddd2ebb12667b241f52e2ed9e9f5a926fa186f70c3aaabc3fcce3fd96d3b38b1ad42bcf7a98f7b1b2c4b91e27ccf11eab09fb188f4bbfc7abb13e0a527ec67f1618ad15fed33a8f71832ad47630bb6194751d2d6f3d)
(br 149
(packet 8 8 12 0x63cb4a7ad433e6e1373fd7db5cfcfe2be69867d7d776316e0bb7fadebe33e6f4b0ab26e8f6785da34a1d95ff3f5acf4a18afcf6ba26ec312e9bb3c20cc357903678c357d76b7a58a1bfc25c5db5e06cf1525d98e2f49217663d8542c39fca4a58b55de060ad3dc0d8e31c5a8c363b3c438b0a5c5d96ad7186c767dae7e2c75327e9316b9f98ecf9b8bb16a5d8498b547b5e0640d8ecf1295d89e8b9a4ac6065258eb7afc545b85b99e9bc0d82698c119e64aec5893ed33f98725b0317640d9e26f035bd2c43a073f5a88334c2aaa5236ba23c628f6b796c0d8f47)
(packet 8 6 11 0x5dd4cb0dac6b85dd8542bd0976785da7ac3a98b9acf3da3cb429658542bd98856946d70a343d1e7b2915f5d8bb5583dabf3f6787b28c5bd2c14aab24e06cf16e52e9abba382ecc7a9b1431eeecf9685bc0c2ed6e12ecfb3d2c10ecf638c764d3c5d86993d5860689ae83dade974794c4c5196e33c679036b96eb55e96d2c6cf15a30c25d976367bde4218e09f4b98f63bbb3c49ab61867f24c57a7e2a13e6bb0def5316a5598e24c63b156e58d9f4796860d5431ea651ef72d0cf90921186a3dee065556b63dbc186a39e89331c54d8e2eec351b5ec2153638c351b5c56e2aac81869357e36c2adb8cfc518a3a38c133c2c5473daad2e5337))))
(br 138
(br 127
(packet 7 6 10 0x1490a11e51ec3a59630fe21c9f65d2da73500cb4fdbe7a27c5f5ed4da7310cf2be9633c25343679ccc39fcdc0fec30c356d8d5e4c4b1296c3638988c72dd874b13e19c61a3e2e4b8972de7b635d8479534b9865e5494fd8c4fcc42df534f84fd2d964b949a3cf5a71f)
(br 152
(packet 8 7 11 0x8318628e8ef70c38baec16f479b82de8ea37b8b91728769a9411e87a98a9caec62576d4c854e576d36917c48b554c1b6c6ab1563dd863054a99bccf42e5862ecda29f1728e51ecb375182ed8753b4867cad4b13781d1c2ed87536389f0daa95a834ea76914f8bde48b895b1e8e20ea6872a651c63d4edb3752cb432cb7418f21ae81a258235c27ea71723e35d8609f8f94549d4e2e5f6991727c4f8cf2dd022dca9c5d1f6303ca3d62d701e543638bb0d76bd)
(packet 8 7 13 0xaf2ac33c569fe6f2912b9bc0c1cd019bbdc40455652ad9b856db4338b73d8fea595b1cb082f27fa09617bcb62e2d49f067de65b010a3a393f3a96ead9b94b19ead09751d9e305870320661b1e56b9186a3a520c3033b0c6342d8686bb25ad38b93f2df6b17996deca48b9968bdadcc319e61bdcc7b7db4558f75287bc869228c5ed245b956af5cd8e6e28ed305cc84bb0675db3ebe252bb058b3d767f31e8f0307f6385ab3c1fd8ec381d3c8b9212d572067aeed73f09b0e61fd868f5dc5ec233e6f6395b5c2ec27ec6898b94126e4dd13615b827e3f530bbb1c5d562ec45adc47d56af23eb6d24b681e6db213a96e24d5ead0f63c93ebd5c82bc5ed266b170da27c28dee5daf6931f0fa24c695697218ea5a4cdd8745)))
(br 144
(packet 8 7 10 0x16d1495c856d3e5e187371fe2b5872b63b3c33d8619ec3a585d8ad9fb0e5628a2344ba97557fcbda64dc67d0ca18c39bd642b4bb67d16072912b7f9464ad591768d16227f5967ab58618ea312f8b8891768d0daad61d1424eaa25e6a56e5eff69c7c50d6e0eaad14356b3c528cf56b246796e4dec622c9314b6d64d3d725aca2d6d4326e2b68ac918e5de7e15b6b9bd8d860afd0d9f371439494950c4babb4f5ccbdaef7)
(br 129
(packet 8 8 11 0x3268f310ad51d3d97b3c568cfafa8e234a3a2ca3b4e5e33c56d9c9ed1e7f2907b867cfd7654ca9c4e8f459884c6c34705cb3daf5d958cf173134c40ad67ae5ee2e4bb17a47972cfa3d165eb52525565e17261b3e561aec353467ad67e4ad3126256ca46194755a533fb48ab18e5cb3c5ccbc97959a5913a38b733c5db0cb729aeb049b8a37b8c52ec60889ca542304c76b88f5db0ea624c30e9ef714389aee5e16ebb2561773130532b91760b6a8d8b375bb5e8e44c5cd1c458d70b85caa4c73dddca7a7e35cc795b0c25e9e50d76a3cbd9f2d)
(packet 8 8 12 0x147060a06a6a3c5c2ee272f27e95894a7ad797a2ec325e4c56a1cc2bb2980937acb0c97ad33160897b0c4c5264bd9eb512f678bb4dd2f61b067e27aa513e5363e9babc215269793e5693715b2f67ae408d8bd8d6e4a54a23eb757873235720b946aec4a4db1f4bc97cdd86c1a285dea745186a3d3c5c9862eea7312022645a953015c8a7ae68a23cb90a35cd3daf2f0b56b8c39af43678a331c51a1419eadaca02a961cde5af7)))))
(br 151
(br 123
(br 92
(packet 8 6 11 0x29f294cc4c64e101afb2d49a294996c5ca5899d365a989012a64ae824ad5380d3457ea695cc68b1f093b2c5bb36ea52c297655ad342f59e9fd261219731058ab50165d343356349b48b52f62d59f49ae8326bb4f5045768f4999c643054a1d56a26c49ad44daec6ba02a34285da64972d45769a4ae0629b0165a94fa33cb71322b6852a602a5968c3264534535268b80b2cb7468af92781dd4b2d3c5868633c69a969f2d07584ac216309133610f85db0c328bb6794f4ba4f174d0cf819a6294cf49d155b21)
(packet 8 8 12 0xc3109678a36bc846196d17b690bd52d75824c63e5745d8adb2a5ad79082a54ac90b16b961a3a8c5b51a294a35eb042d34fb694b21433e0696a0c294936999e5fd866db0ab6132927e093ca57a24d6b19b4927969492be64cc4b09924ad31406d21435bb369317a29534ccb2d2cbdaa654e574509fa4cbb568d760c6415b695945ed85272784a042eea62f441ad696405492931fa28b4a3f4b292a99538fd166228b012d22f6c2bb0c1aec664e098d2e569b12b5ba1c2d59616369083a5ad5af192ca5ceba19651d266db0c9e128f))
(br 129
(br 148
(packet 8 7 12 0x2c48e91d90a6419d4a2c4aaa4d2ead1a62d313049a5cb7474b691968a1896ab68acf908c32dc4896250d6e970649f56e28e5d56b3e12bb19e19ec989849b3c4b63ab7488a309767b2c4491633e5ab7528a5d942b526474e34523b2d618ad0cea5025c9323d9d5acf25a25c43a2d9e08d4499c46a5d26b75c84b59f4528b1d19e5bc251ea90675b84dade8e44d8a11f2722651e12b75d8a5a8e61c24b48bba3c4d9ec1)
(packet 8 6 11 0x439315b94561c7c5163e28f6905bda68e8fd166219233d765bd14a3c4ca2c769247ccb12e60b3c30626bb14b5bcdc25da624d6e12713678c9226cf131a692229a894dadd774584a044b42d6c2cf0895b96267c25318e96b4b4a4d1408766d1eea183a3dd68b3117625d6e19f474393761c263e8f26228aa92d63a2a497152b79085885bb3662a2c4c988b54b4a7d159f1da394122617b13a2a930923a25c8729e526cecfc5c866621c971215056ec1147bc84bad42d49a1536756de68a2ce2b6bf459088ea5c49ade92cf2fa554a3d8696a2cc63eb9))
(br 132
(packet 8 7 12 0x3045b88367cac9483163eb7a3a8c5f99e35c44d82cf4b94712958b5d473f13d7f8c362a532718a60893ac44b894a4e4f1d6589311d4bb2c22e8ec1678cf2923363a8925247572a314d8ea5d6f330bda395d5ec9724e8e8d723abd5192717a9756ca52612ead296a3a8c4f8bd4b982ff6286bca44f852ded0ecb14a23e934bab562d30cd2154d0ee3fd3ebd9381ddae931219f856e3a934a64ec351921136479337fd356e27e28b4d3b823c2ea4ebf3f6bab4122932529b9985270f3347add9e27c5195a931129495ab1089ccc5ca4d5acf2cea5add2e1334b98c34d457fa7c4193320d022273322699d368ecf24e050a26526f3fdaec3083479fe4865244c89ca4ff99add82bb)
(packet 8 7 11 0x15b11f5ba8c20287658d79f9335bae4618c39f8a4982b799bfc11298de4c34068a08b5d84388749a2596b15c89330c30eca4657abb23229461b0602cb7fc9c2e6263fc8baee6233449ad41b56a574a6da68ebb8c89323a12e9365aa45eb06522e44ce3ea3d14448995d98a23e8f61d24898978e91d61ca65a2ec49d4a6bac410e93b2c56952939494b132978fae40de33562d7ada661ec0eeb697569276595b8fbfe42d3))))
(br 161
(br 96
(packet 8 7 14 0x1475d947252bb5b9471765d45bcb5132967c0ca282034561c9c4f64f737bc5c2ae5230ca3aac55add761695daacff2522ac5eca6d614b290af28e536b7bb0e4f0924e16eaf132a9cb5724cc9991757d152dbc8c3266ff02e53eb799d7d530b7afa8ea28658b557d364e1775396d861254d472a7030cb61b344dc99a9cb4106a12dca9a6576106b52443fd3e2456f3344af66213761b3444a5ab70b781a4419aa32a4207639ba66638d1634dd6e7fcce8233d272dc5d99ed751c658bb559330e34512e4dd427b679271fe96cdd86ad1764aec22eeaa15633cb73d93761d845dd571a51c5b986bb5184bb3c224f6b79982ed577917755a2af6531509f399036b84fb2c5dd2f035c9032bc6bca4819036783355e8951ae56e2bea52e75925b370af5da5aafca4455274fa5ab961849d77290cb56c5467c0d5721)
(br 91
(packet 8 8 13 0x1014cc99ae432c242af959ae9657d41149459963fd5eb19993145c579874522729057e8b498bd8caf88eabe53335dc5411557cae9616594a8f2b5d85dcc42ee3acb0b897313a288e97aaf94d95471655262aff99c241772996867d16d628a44c84a42af3dccc57962a5044d53298e86baec474ceb990b3c5166e4745dc2442490c7526b99588ed04a291dbcc26662c4425133dab41268b89c7489909489ae35d62bb044994f612d7631b090da8f07b5692104b38ac63a6549abe5315af95d4cc94c4c16a262b1b4caec21af4916309020d9ad7b088bb1cc66e5a5130ce872ee5315a3c0c17781da529a38afa56b990858e6252642b926210b31a4d162ef7)
(br 101
(packet 8 6 10 0x1330c309345bfeb70112967c0c5160249c19b499a8c998d15ef1719e30d9a162b90b15cb3c40546152a2c5ce6c37bc8415af7619338e87f15aa311287146147297bddc94bfe4f0905dca68e47499abc7f8b1abd86cd075a3c0c2c731a3bde6e0fe485017b88ea3d9b6b126558cd08b8eae6c221e53470fe4756a29b0915e18649ac4ff4166bfe4e4049aaec7f8b95157727176202a593857c9d7230caf20349a2bde2f15)
(packet 8 8 12 0x25ac52bd0310958b344853ef71299fa2a0e687039a96528ac9d262432d15e93c048b92d9b88f25a7f93899424a90a6c264e9357c559a4b48a80c24739abd4a0b2e162b29146b9b5c9d177bb0c1eec39091711ec30d711727b4aac558f724e7ba4d872922e08f37c9c949ee0ea4fcf737dae4e93619462a4250345d2ebb22e9089099e5221467049c4ccea912e4a5ae99c860626e4b5722ee53152ee126b981c85eecf))))
(br 166
(br 96
(br 103
(packet 7 6 11 0x1458fa5b150c72671f81cc423f2b8a861cad3181c64958acc7ce64b463c7c52d8f2b6185b8c363cae062cab90639a6caff99c8429614b618acb6262a7619b854ce74b13f56b1c6188da2aec11ead36aa64c58f038f805d40c54e69f172172b73fe4216ebb8fa3425ccb5c84f92412f1581a3e75398bccb536ad1360c719ab62a242834683323e7528e53e6f154fa966709)
(br 97
(packet 8 9 13 0x12724f090cd359270af93d1419e4e35e7f215d8ff19aaf4b45cc849b851abc6f26eff93c24ff1514552e5653e424de5b011318b95b2e64e147159bbdc4c8b99092708f3aa5aad848295467312a46ae4464a2163514a3194254a31c8dacab5ee2bc8f22b17242b71fe265721fd1a9f4487f1dcb911e6f0d31be8a07746aaed60de65518a2c9d1f592421fd4593bfc8490911a4dc85feb75d8b74545e68b370b9a2cb6031f)
(packet 8 7 13 0x2e44cd0427da657c2447e664ce43013142660208334839c7c90c9c8346aee1232c4fabc80b149094128220e125d3f93715f3f1726980a94658a3cb61262ab62a2ec63c7c2ee121770996d1e06ab25a45446aecf7959311772d1098acdc12ab9334afb7884abcbba5866994255729fb1c7d4623e8aa5b4b8990922a4245cc86caaf09b98e9b29840abc3dae4bb51c7c4262b47176318bb15f15084abcbb29c7d12ff9985db344dd9a5d8cc56656629314249bb35127b12b7b8ab5d875136bb8fa3606b7)))
(br 91
(br 132
(packet 7 6 12 0x52ca7cb42c62ee5ac781857e0d31147a2a3c96ae4ffa5c7c0cfa5cb62a20651d2e3f3726e5c88d11f46d658e5ec4d95e2c62a26cc0abe3b37115476068f0f75191ab916240cf60f765146b190a2a162a310367d663ac7af91323c98aec4765a2071dacb1c8e91d469ee8e22c57aec236ca93046aed3e19b4f2e31f8ea25ff33)
(packet 8 7 13 0x51c7c6595f330c3579638f94912e47d12af99bfc64842b3cc380858d9abb07b578f2c38f8b908b31bfc1968b528b951832f031dacd7e66c714530e5647ccb0c395a3eafa5849a2cbc9feaf0eab90b1459693fd5e3f99896c7c5263a515872b1fe30e8b4b101448990af8fa25ff335d8579871d15f2b1135d8c333d732d06d8e896a5d7215f1d173212934751ccd8f1518e5168e262c72625145da932d63d1e3e45467b1c2d4af55857dde8a0cf6b0c3ac862e935d8ed7d8f1f08ea2d6a2ef19a289b23a1ed9a7923a4748eaee632d63d1e5628f3111322731a388ac742b3558ec86bec7999454b4a4c566f0322e0c936cc52d8fa3247c96cc48f91709b49a074795a67454780b166c0d15a3cac33464cc6bf1f6392118651cb440546a58c998c7c16d9b2b04c50b5f90ccd72f7))
(br 102
(packet 6 7 9 0x2bc69a4c578ad49d27154049b8a4c56664664e26f1515f2149e2eb120225aad7b85691e870a556bde3e1458ec54578569fe2aff938b5c743fa9215aa309332893569fe13153de6ec3)
(br 90
(packet 7 7 9 0x4743dd1eb124e126b97b88aa3d631717634c69a4c127098ec554aff212a3824f633ac24c1c0e3e12f09293471374b6924dd2784c762aab0ea45dfe11f4bc7606098d4d269ba66b97b8438e6971ef370b9a78e67b9150e71d9bcce12cf)
(packet 8 9 13 0x1eec30c37bc5c618ad7b8c38b9e415e4b8a342ae5ee0ab7fb1c61bdc8b8c798d2e3e09369bfc0c3adae62ef793a672118615eab5a4da15ec33c933267559094528b278c8ab3fc6187f7f93315e63d044ce436936a6428a58e3e799aa661fe79a08d347d2722e42b928a1e461d164f195682e4c351bdc51b4cc723ac0a02b48931d4698b1639a69228f278c9b461861abdee3fda63fd8e6152c5426e99a15627f92718e31ceb1f5587f9270eb378aabd861eeaf1622971f4cd5e9f0c79b8a331e3e2bccf99c7458899b4eaa3fcd364a1457858abd920c7a9cb5371ff274ce3a6d528cf2c3531473d15e0d336cf5ff2707322a54ce6f75798f3715e67ccd5b09)))))
(br 147
(packet 8 8 10 0x55b04cd19b1d172162870b143d6c4fa3a1768f58dcd26182a358d571514f7b89ebdee64743dd4b4b0873188edad26b969c5c66833c557613284af444a943062a30602ab10166831b34bb8aa0ec622a66ac458a944c8a2af53e20d4a630b52cb450a5a28875ad1eb69369bfc2b273568369d420cbb9cdeea55788ec2415e6d438a0a8eee8f1413c95a106264ff1557bfd9a056bfcff15106f71159e959a2c0582c3)
(br 143
(packet 8 7 13 0x2535919b311418b8ad15ec161d144a5823354598c0c056a8def5bbb861d6cd38b866d642e5773119b1da9cb4ac88bcb431d9b5fa29032075515e19b6bacd8e6e0cfaa96bb1cdc8bcb42e586afcc697211770bb476ef4952cb387b996935396836d2e6258c7b8fe2acff1fd6b539e9532bc57a7c187451875925b533695ead2c71d9bc2415eff5d9418e91d23b319e84d6422943f976cda0bfca0c74b7a9658ea62f7539ecc418ea50ada0b35fe8e8c727a668cd60a2663894c9453fc2c7357f8cd17a2dd9a4d98a644b68228f6398c757225a4b51d6381865bd8e3b37669947f8156b544d8e3b3da48b1cdc5c54aa4a620933a9fc4751e2acd23fad67a15ead18f1d9bd4e1315)
(packet 7 8 11 0xcf1822b5ee16356bdd9f2117a30c9366a1294929a386193257b053e484578f7619fe4b43fabe13295685bb1e3b1525a4b47faec2b44988751af5722f457a94a9a4ca2a429f7fb4e2a28b351772d0c952cc5ef17))))))))
(br 129
(br 103
(br 93
(br 86
(br 144
(packet 7 6 10 0x609a5ff3308fc265e0aba8506ff9988fbfcd72124bd737595d2495830e532f12fb18c3abcad4225eabcac7fb2e3f4526624c7a9384ae4eab156418f6ff25f294883b256ab5c92b6bd1c1ef29938afdb5ae35c3baac24a5d7343)
(br 132
(packet 7 6 10 0x49d331279e8c3a4cbca2927888a124e9720e5e2bf11c79144cebe9f9112ea22769afcbe8a5ac5a5251ed7c618c3bccbe920ec97c4d27a996c4b92715f9ecae221ef3f2a73d92947083a9cf48a8839e8cb8fd165f6327e31c9799892ccc65cf64e04b5aa4e8f27eff6b8494ba1fdfe8d24c8f8f28f6188998f2f04be928350865c7c97c552f7725a3fe660f6b797a34fb4d)
(packet 8 7 10 0x12b2565e65a3d49c7f8a2b1c4952b23bfcdaa925e28b2f12b2fcb6beb91fe93a7e44cff15799e3cb4c9e7a266fd4fc93bde8a1ae49cfb692571513f7f9861f4a993d169b192d699a5e4552da6825e871fb184997c88d8c3ea9b132664aec64567eff2567e92b8a8a1ae65ad71e91525f4514d8c8a6c4cff8a9f48c93351e2ab9bad2496911a283ea34f70815c913b4b041527f23a2ea86872d228a1c54187458abdca28a99e91da48d7a1cb435ca1da4d210a975cb06f329)))
(br 90
(packet 8 6 13 0xc7122b90698a9fe8b035d2ab11f8498634bae65f1126235d1649c30c765a1641763a6b96c4690958bd64a27a204b6b905b3eac6228f1fe23c47916ff05d27aff46ae55249c20e8eff50893cc48f86940ddc78bd422d02b94bb2c4b51212e41d8d131068d12e4983ad1c226ef43558ff24a7f98c4c68e58686ab189470f19fc944bcbc448de1bcee2255647d0c971d48849c4c3d42dc26c68f1472268d12b47ac69a4c4a2a92a6c265ec70778989fa574d11598d0cb7993478eaac266b4d5e7a4468a20447e324ce131da6bfcfa11e3fc25a3e3aa16badc97878cbe629394754ca39478aaae26213270b78fa4eab1eef17a87f24a25957938928e6a68f3c5aea3)
(br 74
(packet 8 6 13 0x11132c5b982659e40f6913ab241eec7ae8a6bfd8319061287218886bd0cf723b8f5b945658999224512235e872160ca42f8b1a3d8e25313252ff0b1a3d72c73384792c25b4795888d967e44c4468aff30c7a7b0618f5261d48994d515fe618f4f75f23812c863fd1a8b5faa46088eb5e424842de872d7a8fd2449491541b5d022a4619275163230c6be3e524511d3c92d94bd51e12e2fbd4ab8fda38566ba47a1b5de23c423879186a9a6a8f2d3dd8ea32521f62246511af8ff5f8ff0833eadc349064a4db118a820dfe692e4958855ca2c36bde42266ff14790ae45f907637eac43fc9fb0cda286a3cb5fa30c54c9c54c4493bf51e13193927a1a8f2d12f3f518968919fc4c9587d9fbfc8d0a2d5e562467e0f641a46862b27e9f458dfa91a392b29b3f7fc756eab)
(br 70
(packet 8 7 14 0x2c41eb297881869b2784a845364ea911623c45a5d6211f25099b0cee8b08c933a497516e62ff3e8359167d6187fa3c8b5c99d52fd06b338c33b84c5feb9478424d68f0d63fd1e97116619dd5647d211af2923e949bc23ec75915623daf472524868e30c909a69aff50b0451d5203f97552b99388f92134d1c536432723e1452da3c7f93aa5fecb13118ea3c4c16d26c3979090f12ea24a39551234722ca582213270639be4e912524fdee06b4cde267448c71572713363bd51ec3143af84267e5b479431099fdad06d792a8c2930954830c2431e267faa69a26689aa5fa1bc41929425eb1314228506ff4888493f50de223ef1a3848a4e52a10ca78a8daeb7)
(packet 7 7 11 0x32c2dd634d044cb52124b0925b295087d5884bac4478b917289968b9266ff45aa5fa85252849fa1029110a22309212426225b409e27d18654d471eb2593a3d46252f70c1449923c444b065375092a451e3dd472725e22acbb08489ec1b4de8f11e836084c612b111e8388d1c4b55947848cb448aab1594865c75e3430bc9f61209397c26c2263093fcc388d1542bd)))))
(br 101
(br 81
(packet 7 7 11 0x25c528cf57129ba8a5608a584c9c5e8674588c97c33a2e4f4718223ec1948439337bd14444b655c9d862a69712da9a1c94825ce6a50ce43a06a733092d56a69ec9c4192f2f84ab4528c317ea599a8e2ac6f109388a792c2a47adde5b432135724a952e51c17c2f8cf5754a964f1d)
(br 84
(packet 8 7 11 0x909cd1ab90ce3269695bfc29b1d529274a87f14d96c74233277f8735b9d51aab0a3aacfe49cb63393114b2d0732956b0901cec6375b8a59392c0cd1a16d62678ea3c08d3f8d43f9f46188f7b8ff5b9645891a3d92728e486beff1985cd5d8667958732945364eff648c30c321223e937314a94cceae7714a1437f91a335f86f256ff0dea56199c7f8ff468733dade3a8b0ab3481ace2ab3a83accc648750ea7da6c74e60752de3e47e5273568a7ab47e856d2622690ad39a357223467156c911e0fb452485249203321966127d38c754a97)
(br 90
(packet 8 6 13 0x8b4bd1ea507f93aaca99ea22cf597845c64ab93a0c3fd0e47847a2d4a23d2e23484a3c84a5d560ff45a944681bc9d1eab0de2d8961b48d14b4d55a5cb212ef112f258b19390e0b13ec250a8f1093f96eab24e2125baaeca22e8eff41cac22dfe25a39a55562e42a85c90955d9656242f11fab923353999315745ed1478a634d939a4848534fb097891f4444587d21c672d5ccbd2ec91fe2e48c9495ca35561a43eaac1a50e1a622b94bab47f91e1fe7f2123fcb68f5583fd1aab2323fe128f238478a523e67573b82348f3e96c52a2c529cd6e4843c6868fdd561039d0c5ca578319a2c0b34d528a5235732d13d5294d0abcae8a256aba4ddcfa49c54e7a4f69b3339c252f1d)
(packet 7 8 10 0x87064a5b1d4a825c741a52ac95caac2350e30c9714794a1c835e88cbfc83559192ac4788d9088ca4f3d3688cd4c4388593ca68e830674b95611b477f88710f311fe23d866794cad4a2e41dd1aab13d556521cc38cf4ab84854ce6a55ca5d5ac1))))
(br 85
(br 96
(packet 8 7 11 0x7b1cc3da2c93a3c84a4e50e6250e428d125848a514a8d9388d08f93bd44a54e226b746a968e83129468a52322de7a50ca1d1e528d4193d4a428729909a4284ea49d099e943106a1d1e528d36a4422c3aa3d8a14e8b25c4bcb44588314e8b528feee31cf623d860d250e8eff2dc948b71ecda91084cf489ca5228346cac9393d495299f811f0993cf4478a9c264a94cfede173114a44569a47ea65368f09968b9173210369a436a45fe2452739ca686ad)
(br 81
(packet 7 6 10 0x4258f270b79f85a9f42c56b118485f52d1c4a44593f84a364a187277e84251346ade8e910fd939134a65a14996c4c8887e9f633273c8a118f2584ab49f97b938bdadd2753c4b88fa53735bcfc27f7d4b9571298acfd6e4a452a5c9fadf3743bb97d0bf9ae3ec724a4954b27a9889bf44852993d0c7edee8f1d)
(br 91
(packet 8 7 12 0xff8fd0c52dfe3fe56c71fe44cdaa92960bf6312d63ab63e0b6424e6ad2c694a467e17ca696c928a50f25fa6ad44a6920bf1fa6b1e561e51f262122a98f9cc212a19ce3f630ee1dd0963c4e8e8d163988458792fd5e564b43791639aa495a3eb5a19430de8987ea4477112a52587708e195228d39aa489892a86910fb2b29aa1c5496b59f96327b7311fa6cac3d957515522af315ad0c64a5252464cc454ca4633f7f92b58c7ea86730f17e91309327cacc62564f0fd488c592b52262b32d95b1e8f1d)
(packet 8 7 11 0x62c9c109b2c9e563fc9fa9c8c8a6cf613278ead429b275a83fd9212d649f52ec512ac73dc445cac6286c3c9c2e6868b24a2e49153cfc7e1cc59547458734baa417dfe96b1cf6122a902c662ff11727a385ce3327262ff0ffa18ff9fe2e3ab547bf49589184a5a2132d12596cacf608d9392584884c94494fe2e45b53c9e7e2132724b3fab9274b44b5732125a1ce3a29e2749a18fc8f90993909163a4ae51a126425ff718ea3d6aad))))
(br 69
(br 149
(packet 8 6 11 0xff14a49cc6b5157424fa22a7d5c94d525fe1f49ecbc849628f5ac444752f2591d21e521d4a5235720fa5b121af99dfe0b13ea1c6b92f4768a8f2be21288d953d9f8c608ea5eca3b12f77111534fb5f27bfd6ab70979683fe9a2e6aea71f8a91fe35d579ea2aa7b282eaa41fe5b2e84296cdaa73d87888794c247ad34789093685cd5ec73d978a91fe53ca937a9586494a6a8e0eaa9b2bfc5963216f6590ae4b2ca51ac1)
(packet 8 7 12 0x51c5a8b97e883a3c5445582524305af3d88ca41a4fd648c1292b514661d7c5188f258f116e5196d1a836bc943fc929fab12124a6ae3f4abd36cb55c58bf28effa1ccc6186bbc5461fe106ff58ad4548ff11eb15ad362250c418a915363b2d353d29a3c67ac317294841c267a3fe9a8d6085cd94b108d488c95c8fc588b1bfcaaacaa3bc552670c351de2a37ec9c4182a5728d05ca36cabf0fd7892960a0eaa0b9889f4292b55cbf59223c2dd1eb5067848a793a8e8f2f0a3bfdfa0ff7ed1e2a2e464c465a19311948c11ae5b8b1ad69af10c16bca47a95558e1228c5ad947b16e94a35ae819283b0c1538c146a0c8c9fe1feb15bb2441d1e6607ebc4b9a7d547e9114b8789724b076875bb247e963d1d1e5f4b))
(br 149
(packet 8 8 10 0x1ec444f6a702164a8d3d87b4391525a596132514956a971147b1c0c7549ae5e3d81226729ac7979ac2f5121d58e7b5385691c56d2c3795f1be9a29444d2cd64cca512723ab4966747b041bd4a2943790ec7548870c720d4a8d0c752c756a1726725c259fe2bf3d97843c251eb516a30e9a51e5ac78883fcb90bf5733d7c7f82c8ed72970b99787f2be5b47ad55a1fe43cfc7f972671fe424762e51a970be4265e57d1e4fcaf88ed7e7e5b7fad443949292ff29a87af85b0e359088d7d57516123b4bb1d6e93)
(br 165
(packet 8 9 12 0xd61e2a12a4465b1521e2a115aa9118ad09ec1239ec31eaa88cbc898b39af1333933ab9119792f09e33aaed7358c7125174ff46aa4ac88989a7ed73da9c538ad638891ae529ccc735a3c8f8a12062647e1223f4523f092ee4092d63c4cb64bc94d141cd8623f5323f2960c2490a7a24b539f898d6461c644ce632960854e66b291f94c96129112e7a8496a73f84a0eaa2623c441add0f0914d5082456e813dc4e8e4c45aecb250be7e8a509fd95824256a8192892b04f7531099e8ac9ecb796860d4e62f116e27a1c51b250815693f27e7355d1a5b1221744544896d65314a9095685d2040ed132fadd1a7b60ca5aea3)
(packet 7 7 10 0x2a49f93f23e9f96d4ed7008cb6b94391e0de2e4b68d0232da1d5214528b5597dcd8ead18e18e4bae42b5731302dae55ac354a4c46a1230431d6e5e8a12dcfb09a3909204998b797b1c0ce38a0e5e89d1d223dca2b1c608a740c4c8990220499b1e4b0956892b049e93dabbc4a389eb0451d835d8f8b10ad3888491c3692546a1ccac19fca5aea3)))))))
(br 97
(br 138
(br 151
(packet 8 7 12 0x18e5b12918ea1bda6c5bb2c5ba522bf4d8f94507fa9c47adc7b099e861cb75398aec658d35c91e26c3f90ecb173218f8a2d2c3dd0e116a93fb2e6e10e6b11e3dcd74b16e2dd1e9b488f72dd776326e3044990e24d6e8bb592916998d3e9614fb99176b1297fa9f4b26e54b2d5a262638997f97577552d626d261ff31242266625915b295497b11f6b5185b129479bd7648454e1c1d869ab5729b04c70e997f88f224debb5385c91f3d4849fcc49fca56e1367d57c44d766f262b5b4d8f1d22234c2dd26cd4de5255ca68cdaba4c698d384d145397543ca44a59b37478bb0faa914e294febf042a944854a7553b4d721826b176499372199c52e629494f608ad849bc9892a4844992d4a29729173213ab4d8f2b)
(br 136
(packet 7 9 11 0x17756ca41feef3115d94853dac34cd6d712a2dec6bb98cfc63896ddcaf3f83dd429b6b8aad043f909a9cb424eaa5dd163fd572956cdc18eababa7e053b4daf3f0c755d3d0e2634b21f3f27e1a7314c8a915253932fd0f2ada4ae450b1c194a965cdeef2b)
(packet 8 8 11 0x26e671768f0de1bcb6a7094cc5124ac655393726f6f47b344fd37949211ff33a0ab455852cc533a98b716f1911e6fafcf43dea62de5607f7fab66e152ff0de7f99cf70754a8674488e8fa752b5160e71f3dd9ab7abb2c4258e31c47b349b904de155137bcc2667537f84dcdc90a6695a9d4a4cc95a1cf70997fa57376581ff3da5c7c96cfc28d8e18e5da6c9ea93137fccc4668a1bd8f2b2121534b7f947375bd3457e8a35cb77f94d2ef459594554e662a7331615c98e1725fd7d6e21c4390ab931ed72ba49451819ebfe822eac7161af96eb923a23a5fae5ff33908a908ba48a743e9f6b18e9f89fa1ca7b1ed635c2af339e96dff4105faa63a5d96b4391f63d4e62fd)))
(br 96
(br 93
(packet 8 6 14 0x1217f8469bc1bcda891593baac49e422a6aeff98c7c4844ae4244de2b7afccc979310aca26a6f52ae2bb57a98ad08dab9dc2b69b27b5aacaeab2b914d14f2f908d70f6b7abbfe3e14eb92af59226b723e11f46adebeff9992f15aa9262224996695597adc3352f2d9552572f90bfe534124a44e9a234b9263531093786f449315c8ad11a7755dae3e4c453a3e98a2652136234b6b911af17bcfc1dd1a14f1f11b592e88d8886f2136116e214def54787b10937ab435d0fac87b1dc98a6c8f5ba35e223456a9c5654e938479126d37dad573d)
(packet 8 9 14 0x9b16e2deb26d2bc3fd1e14dbbd650e1fe1eeae735bcac4a56e4b466a5a8f2aeb22deaf0f1363fe9a1965ad72562af2b98863c84ac8cd1af4d44cc696464669fa336a7319f94d1563d8cd399d43d9754acda890529769ac72572f0daada0898a4f572572f0bd2d8ad55855c3c1da26d60cf5d17b592b28795cfc2885665673528446564c61e675e92f12f369232b26221e4b0f6684ae5f650ff959cd5b4b948ad0b610e7b0f29b5694d95d2c78a822522dade4b0f9990f15756a1eab06b21f575290f88d2c2dcf21ac7b479e24ac4a5221b51ead55dac4daaa2e488a3c78aa6572f9ea9c4bcd62dcc74d8a71ec2555e25450a1ceacb27a9492f8891f53a6d5a31d3f0d64a413facdacd63dc7d4f4b13763a6daef7))
(br 82
(br 123
(packet 6 7 9 0xa69374bd924dc3ba5ec935ee68b0a6c7d9218e78b5e4a4fc4c5a697b26226b1299f8c718f25af850945a5d8e5e484f16ba6c516324de525195e1378493726f4d39abd92cb)
(br 143
(packet 6 6 10 0x6ba274b18e9b1526395f2b2428483fd6ea94490f1cc449ae960c7849d45ba25362a423d22a714e518d67312254a2557250519be1231e564756b29b2bc889b2a4a3256d344cbc109a6b34a6abd6ecb)
(packet 8 7 13 0x32c29cce65bfc88aac9681acfeb912b47b1423d5b27047cae5ea784b4c1fcce4963a444ff21288aad8aa91729888ea3c7f863cae2618eb12fe3ab7a689b1fe4dafc1aea74b047cfc31e6259292a1668ff9089bd4d5f19615acd4798f4d84ac442656066d56133721e84a351e14d9095f84cadfe17f4d14d96d2ca5969afc25e2c59294b23a65afe5f330c90ec89a4c3361ea73d83dcbc6395749c4429cf6b79589baac878c935d2caf893ab899848cdd275f9f8a7bbcac1ecad5590f1ac87a9e961533f0ad27f0953dde571139819b6ba48bad5e631d24229d9a5bcac26f5d055abed33d476121470f01c6eb415767f1d7895d27f0f66c944c4a7428514b5095789099c33c3d53114484ae970924247a2c989318486b45aa46486bbbabd9729)))
(br 152
(br 61
(packet 8 7 11 0x43d9a4fc5e90f66d2e4a26e5ec26232902dd535795c7c2ef3f9592b14f4d064aa6232918e55d9661cd37ec7e964dcc3d2d25296fd99bfc9ba7e52e661763d0ab6486b5dcb63e17713297330e71f7e84a55225aa962b2489aee220fe47d56a965d4c7e8f1959119f864a2432d9a45c3c88cac359098883b90e6b2131144cfe5232c535934b27e4fde22dc2ea1dfb0f998548a75598f4d2669f85ca9d3f54996fd2962f41ed364a65c263f6b29a34d135d9291a71faa87ed5ccb09e9e45da2eae1fb6b9f9bc23f5763b4e3a2dcabaecc70a98fd2e572f)
(br 68
(packet 8 8 12 0x2671319a9b2ec47e8a296a97fcac5d8a70a769aede20476af2978a4d9a24c95a3a8b23e8e824ccf2995b3455e522af1d78aed6e5ac4a4f1aba431d51cbc215921370f6690f0b1358b14db351e4741959aa90ce4891e9b5b91f1e266dac78c7546157270fe33a9c1dd56a3212998a9c7cff7aa3c4cd3f87add77250c92edee256d3050d4d8abb8492927a96c3c5598a2dd1abb54c44878672dc4b63f0f23f1d5491f1ee47d645488b4cadd9acb)
(br 47
(packet 7 7 11 0x34c69cac099abc741531d46c95e204d99eaf2f2dcabcad9b290d7518d7358a309994a6ea9458519dd56c51a61a62dde32f9e90f9984a89f97552a327e990c754c442a5a628cef2f0deb7b2aec25e5bd2ccb649532a73f4bd76f7)
(packet 8 7 15 0x11f14e648d35dc444b41acfe1ac94cad0f11548a934d115392124c55976ff4442edfe1ce3e2167afd18e9f93f8f84fd4ef194a2214e5d47d3d7edac4997618f1d0d363cad622ec9f89369bc45d9945d8b6c753cbd323f0a7848f7549291e221e536b23a5da52ff1771114e27e326aef19483c537637bcbd3253c314abd3d52ff29e29ea978cf5fa671562236b125699ac48a1eab538991e2f55da3c87843dae662aca59ce3e1772d1af0914e8793f5d8a9cb5293deb37721e4263e26610ecd9fd96536b92855d4d3f13fb5a6ed72d70f8891f22631cb6bb13f0f12e82daed2757c3c765ea312f4fd762c49313f2af2f37aee261273714e266f13fd765d18e1bd76f74d88fd145fca429ce6a9126c725222d6b87aee56b723a8f893a3ea9559eecb))))
(br 159
(br 68
(packet 7 7 11 0x2bf33078afe671d28a9bc7c3124cdac66854977575bcaca289994d263a2ec78cf6272f11f1574996847c7c7fd249b9eb2966866a9c538cd4dadc4a63a6b26657652a1129b58ab99b298ea3c21eaf5bb15e221c5da4c06f33d5c5bd5727b589bcac4de56af14ebb7fa3c1176b8e836ca433652a72aeafcce561bd76b784c94325ee2e5763dcf24f4878ab5dcb5524f4af2d69bb5c628a755aee1311)
(br 61
(packet 8 8 14 0x47447a2c7ed3c2ac849af119685bc4cb5c242de96d7928549476b8e8b726ea995b14579093c5522bc568de4aeaa3f495bc58aa938a9c1b69a1b4f5152152b72b5e22ac911563b96e123d2eaec0aac26bf259b8a714ea4c961f3316e2dece177093344791d35d9c78b5e4a0dac921254a36224ac2ad36358f16b816d6f0962c94468c925ac554c443614f4b2663341bd8aa95384df075f49cac29e96314a118aa995c44e72926eb58a4cb42ad761766f326a61bc5da3c5d88755976d709929532a75914e7325647429e3aabb5d25fb1f0a9648c9a5892dad7678936f7)
(packet 8 8 13 0xa0cac95a5e7fc4c5b858bf68284c7462895d9456a57698492f3fe93252aa6286299cd24bcb2aed3218afdac9450bb96d66220d6a709354b143585bcad8abf06b5389121ea9628a92ad7e27a494b25f2b1aeb125611655ab4d726e54cae4a15aab88b16133d096aae9228c931576b84851aac51dadfa1cd6b5bc7c88a5e444bb222ab518469374b10e3351b2b5b85dc74c488ea65e252c57cae13250c984c44623fc5bd2c0d7afa4d1e5bcac5190f212a7a58bb9530995c44e729045936ad35e4a06bc2653258f84a5934b1ce22f7)))
(packet 8 9 12 0x84cdcafcac9592f18a97b4de223c97a9e13570d711964b2e6ef70b144c63a263dcc77887898f2b9092544e1247af816ec5afcae965566f331533a857cae3212b62d265a2571d18b2d28a9ec65fa15f812560b7999d58f592574590873031ef2c9368ea1567532c23d761b47963adc7a950c72ec2c4e2a39293335cb9aed6e8d2d61422356e610cb7f8e626d8e75548cb31c5088f5b9865aad84c7c959ae2dd8a2a63a2ae29e4f1d0a393aee124845d997271af377b921125062bc626b7afaec7896e32c5bbfe432b29e24aff212f1ab895996bf9392b1e357226486575f5bc766612b8eaeacd0bb3295399cb45d8953c94515e2dcf31d16e1247947aed9a23acd23a4ac5bc752b4554d0432d5615eb751449cb75db35ff2105115759548ab4685bb2d9a6b82668f93c94999feb75dc263e89))))))
(br 91
(br 151
(br 93
(br 127
(packet 7 7 10 0x293251824ae7f291fab4cf49f87d2d67b152524fca6c7d8247c9ed3495a7b3f3ddcc55e7a5acabcf6622d7312d630284d9ec73d8a894889a28325139bab99cb4915888b1dae7a5f9fa0c41863234ea2c65f4986718d365151510622b3f48a2623e98a931dbdd5c2d955213491d91f08b1dc8656102b541dac2133d95d8cfa97)
(packet 8 7 12 0x5344bd244b9061124b92d1e63d8c1ecde28cb5848449ec6e42442662c9948831069763c4c25c761ec97638c118947d0c1e3434b91e31d0637b193f0750626f4b8ec9f92d4ff165f1098a93d0f137a2e63638e86f27e1ed060c7a4a523d4bb2626910b60ecde3b8992e62e72d78a8c28e628f8a31312dca63b8b2f80ed129931c10cde454b68f044ad2f14c97ec614e6f14663a0c4262a28315bc91424d1206f4778849a0d8f4d89b34848de2668322a5265a5b3185f0a22f96d2617c6f115224fa6301667e5f41a4e8a28b09109292b59686fa2914a2ae626446d16c65b11527a8ad8c55e5729c3a4d1e3051327e60c245153fbf92128b1fb1cc45163e516420df83a684c6cb254f4a2c7ec68d2ae55e7a4a67e534aacfe631d788b1a0c98a5626507151291d496212b531a5d8e9b))
(br 101
(packet 7 7 11 0x1431724dd1c25c7c2961247c4c847a6687153c899a4226eaf474588f84dd1c868f3fd6a47c7fa2d52163438ad424f71f11d98866cc4f34763ac44b8a4d3494c559a7a88325c4ba6c4186f4b98f6303d90e3ad0d2ec90639bc8325ed2106b0d2c5ccf431cfb458acae120df1515258d1e52d8e831061f53628b6355c334c22c7433ac551e2c64b1472586f3d963096bd9ed067d63caca6b2662f7)
(br 77
(packet 8 7 12 0x8fb344244b47ad4338594184ab057e085338b6b90b695bfcba47cff5aa9c33884a2a8363833cac8a84f19e637b1098ab1cba11d9996c4267a8fcc423c47cfe13155aa4c5c9422d48620cb923e2a1f43fd6aa127b15998672fc338635f833cf4ab8abcae7abf2ccc54e19cb54991d23a08dbaa6f313c59a1bd2b6099c304be234468ecce4acc6304f125a5e3e89016d8f4daf8a4a3f7ba288fd1449506c7183928a2c24b0a62918fd2ec61464c58e83041c46db4ba381f506cd2628fd146688a9825b25e3eb912584897213154a4fa49a3c1f44999d06304bbd2c932db1e56f7)
(br 69
(packet 8 8 11 0x1ff33094a2aff53d556304fbb90e2d212ec68398d1c2e686588c51522f1d9ee45422a8f3c68747b193124214ea3d0e2a3b4384f5438eac420e3a22b552522a62b6733a9dfe28b154c425e2a22a4753a66b90b1224abaa4de0a994d5d062e49310a5cac43f4789dac41a2644d8a4c5133145a972b11793128a516af290b623992304b2454c687060c854b3385b20e7e4fe7aff538ff10e3b12e5911a4391c3fcf614e6d5f85cc54bf44b343190e7fad526334b914b98a1def2b)
(packet 7 7 13 0x5386f084b36422c53f31d0e08e3b19e2683a391f2128f92c988893cc4e3a48414d22acd44cc5061622c49ba26628343d1e967b28e23a41c540ce6491d72970f8b10f6791159bad45c93f7f93711c96314ff0a92392d9a6703b989294243b8a88a8ec50e12949098a915b2cfd5218784cf44f67f3121247c556a5b0419b454943151db1c1ed724243b56909212ff5a87d28b6563a5e5693)))))
(br 163
(br 61
(br 166
(packet 7 7 11 0x23b2b4c5fa112af10e4755f4355d8452e622968ecc6664c457c742ecc510eb19892d1e63b9995b1c89884cb63e47c2c4669ce7e20dee2e6832e68f1577f57c66560c7958899f576ab09b232cd1eec758d2e63450a5988d7266bb8e85de973189bc41af31969621974b21232d5f458c8cb2e6c1d2e3e232fd233450835197b58c262b37)
(br 161
(packet 7 7 11 0x314b12564764296ddc849092ae90859b4ca59aad25690855b1478aee5a4ac95a43592bb133cb04129b5c4e66324d744eae0ab62927659692d1618edd6433121e558668af8ecac0ab84da6560cdb4a0e62870b998c86c25a4b4c4ca4aaa5ac51aad5f1d106146226d37755a1c14b752ad1620cab57c865242466b2e6f15)
(packet 8 6 12 0x47c66c845784db34af9b80df1f4d8af5099e571517647c5e59af7399312564ae62454f2263197bb353620c558ab5388d176832fcac52e5627b1f08b53caca2d725231d299592b2b3295392944a6c3365227aa9a0c4d835709bc644b5378fb5eb2257418992b2c4bac7c3c62623b491631957b267e119a2cccaa913a4cac4668b3716195c862a2270f0a93aaac3998a2f759ba854cf57530682450559d6b25885ccad160c74da36eb210b5a363e2eb69586820ec8b25673538b918ecb58a1c45915b0cde62fd2622ed2905dd362acf741a1e634b9f898a1315137939b8a2d2c576ef298987e9098aabc6b86d579521767d176426f6152a7399b484c86ef2912d57896c86133717624d1e11a7362843bf52d98b1e5711)))
(br 88
(br 82
(packet 6 6 8 0x7b9375aa6c242cd37847a0c94ab5ee0c67d4dc18e6e8f5aa2c19d5e2d4af4581955e832588728a50e5222d06cd08f4591963ad45151e4747619a4994abcc6cb)
(packet 8 7 12 0x2d695a528117621c9b2ec438c93ead45d90617683498934db350219c5359abb10ecb63cc4106af6584b2ee52106bb16a286a323a2c9b40849caccb15284887248af0af65ddc9683638a6cfc27823a0d5e3b1136386f47aec0fda2abd1e8b1093f56a9b05aa6c20d324db3662cb288832e420d5e8f10620caf47d2c478af8789341aec52d6a9b08f6688313731a3d5e19c2be6e634db2c8715111a68af65841abc5495e4b0af8aaec66b2e523f498a92b508351b349589b0837eb366206d41b365369066a2ce2234469795acf6224c44dcde9b09408af32c13c9613d9a57a6c1bc31ad53657a2c35cee0dc9b2624c68a9492cdebb4787928c1fa45a4c338c69b3cb357289))
(br 142
(packet 8 8 12 0x1e255c96d26534329253941525133f2ae2aeb1d857629c2c644aede26f1579492919a096f137a25777525658d127897590d86865d45dd8c2c37553855c8577792f6157215d8ab6297c5dd562c77908b6d7897958d21b0a25fb3127a0a133d85120ab98ae458643497e8ab121c3838cae122422457aab5cd84a4aaa4cca3146ab578bba2cb7886af90ca687152564ad6a4842eee719a2895c54c505197d064b62abb638d704cb35060996ba2cda585211ae66cc512bb78898aab1f084d265b3f0afb08c894b19a2cad574d)
(br 70
(packet 8 7 15 0xa2c2622a4cb455945a6c7c848cda694da2cac84ca4418a9538cd5d95914f090ba2a4cb65308a91268f1265d95942536c70e65daacea33435c7395c258a50c4d8be521064a536f713655aec336ca5aa9c3c85d44612c545911226445369308b2ad0e2ad36a714326deabba08a94448888892d36750f2c50cd20d3616a4355a4cbf3102ac7d9607e53526734d82793709336b34e69b256629090eb1f39aad6a19a4451f39b2c0be758faad521cc43a12ab5182ae3e1b436a65ea2ae43311e2226f11464b669453e86f23d374d5da240e72b94825a0c54a6e78c7d1222c55916b55382127363aac5359a8b62a940be7355873172674d8446529b7b839932204733ca2c4c50952aad8a106ab11e20d46cd0ee23ca13796341b5c94a6d76c1)
(packet 8 9 14 0x4ad1f2227525a7ea24446321069b2ad262ac1e68a9b538730ab1569b2791f39ad47b9fa55a8d133108fa6e894d844af5565848fbc576c126e5d92d4dd9a899694dc2a512cb06d29d22106935493d3aaae622ed112c2cd1818cbf68b150a514ac15585497498a965119a5c8872e48ab34f2c119a1656aa54591f4a419cab41841aacbf3110a28aaf2b5571549888cfc2228aa0e62456260b935ec715163a1c8498899d0e5313b58a1ddd112531395a2c3687ec4cb5d0e1e3d452cc45296506ab05296a20d9a730838aa2eee47d1557b2d122662aab0c568aaf2523f5e2d72c222a7914e8925689a6299b4883106d751b3423ec1abbd57633)))))
(br 181
(br 153
(br 101
(packet 6 5 7 0xf71774112f1d2be2d49744847c2495b349590941b1d62871765156211d58b1e9a31c63c7487850d1f1d4490e2aaf)
(packet 8 8 13 0x31c2e52f3f23a15f439488ed358f5f1621733f17258a1e565b26257818b34f131c50e5263abd0612eb9172588c11e2fd060bc6867144c3e2625c31d8a15a5d47a0c04b3cae546257096685f57c4d267b129a290f9893f13f87a9c53a3422b435cac71651418a8fa19eca6a5643c879de8ab1125b394d4fe564fc59d2e31420e5315afc24418832e51eb1a1c755e11b6719233456d043348e8540ca4b394af10c97e91d22b0f23ac9a1ae498ab225ece504a4ae6af8b8988328709316a18c5e1e7ea7242988cd16ca4cc64a1152388ea533f3bd7e86b17fa2c465065351f8e909018d067b84a3b4309712942a2686a6d155e23446a5ca684fe9a7d4b93f09ec743ddee834dafcac2dafe5353f121ab94114d84c76be5d19a0dfebb))
(br 143
(br 61
(packet 7 7 13 0x504a4b1ebb4d2125e555ba8d70cdd36eb31a4915179525e3311465c9e4f721e11a8951976c1a0851b5e7b5714d9291321355076d79e835d471310ecb98d2c3d6ee2aca0c56de28c486136fa5890d3490a924f61315aed0c18223e13292ae43e86f15d86bb046bc244483b4bae54617651c7495a12870861dcba22418a5d4790c519fa5f8eabd573f)
(packet 8 8 11 0xb10b99fb5c4242e45c9c6931d8a85c97c5c98e4b212578ed2e9312e12a4ae2a875889596a3255e63ac416d6a29731638b121f1557a3cc6cb0cd4687fa5e9a35cff9e85f29a534c212e5b46d2457a527fcf65615f093c529a18848f48e84ba461242592425eb291226b8b9d74acd0e3af19f95d2ba306df43173112f151844a3aa3c58c10a360bc5ae11a5b27a977fd5c6b9297aa9b3fa0aec2e57a22715578bd60a7e3042875d87a245a95a931579eaec661fa4ae9b310f13f662a6d8ca1a622ee9b0902973143c3d125db047e895a250e0934896c8784cfd1a1fb49097bbd341dede02d6129795d8eef4305a8b989cc682293311e33db1a135703e9bc5d9deee3f541578abbc54d12b57898a2572fd2fcfe3aab))
(br 149
(packet 8 8 12 0x27e8716c9e82e67e872db04bb860ca4948c95ccc49e8c194b5eae2523fc60ca5ae4a4ab19a1c56b49438ce7e8b252a6863d34b192984d0c31cfda48b0a52af35e871d8a8a2a9b152265acf6ae28b1d14d579452e562292b94263b1515e589458e8a90b143b364b299fa4ca2831e935fb48506d35f1aea2d5c7f884a35ae51492c2592213257acfe5228b1d08496e7e05b9fc2652d725220c4184f3da3cab9fabc2133f8ebfe7abb126524f61ec19ab143a2c2f9434ba4e7ef7)
(packet 8 9 12 0xb910ea710e262d753ca49488acc42964b2927a94bfd1655c4c3048e8bed16528bb3894c5404b9c4f71594d7d2661cbb19a8edbe1f4323a0935cc74878a8538b55dbfc21c3c4f6d7499872c4579634d5dc242245adbe131d08b21c5da3c29aadb49ede2f7928d74f49e9c415ab1b49310ab48bfc62d16d7539ee1af5f2ac0d748abcf68349841bfcd70918eb24aba12f55dc94b49262ec2d97657d46d717619ad751ac62a066d15fea704b87119d067b212ab57a4c5785154944d7edebb8ed0e533f))))
(br 175
(br 93
(packet 8 8 13 0x1628ecf41ef73a687f913b99ed834113d5365a47d1e03051a44cf76992cf423546146d73dc7de212e51a8a236d22c51549c4e5343129a0860d040d72db06527fcf6d23fc639497fa353da6858d25094744868729212c78acac51513a1889d0c3c6262ae8d7fd05823fc505fefd253438a84252ec721224a8f4dbc49296d47461d7b44d0656ffa6ccc9ea664cc95895c264a2132b8ad851e44416b19b48911ee13251559294da0ccdfe26d430a1cce272d1365a484dbe7a44c4dc266725789251af4323a5071635cff3dcac3155e3fc95c26ee1f5622bc244f7258eb241bde255d0992bd6533f)
(br 73
(packet 8 8 12 0x23a31d373dccc5a93d21337a6c56f69b13d628162af94c8686226474ff90ccc19a672bdfe0e63b15e25b1dac9ed8f1fa68244f7092128ead411eb5a48b50b592da612b10aac95fe1ff1358cccc186d5891d08edc686915488e9222c43176d9ba34589eb6936c959b299f9132269729252490abdae4a6264f45cd2494d0e12b1292133496383e903492c2179669ce9215f6190d0d721aecd12111f0eaf94c762b2b)
(packet 8 7 11 0xa1d04959794dc7408d84ca42870944cf74b45b1445889a2c89a6c899372b3189fc9432d8f4d1961dd73432591321e2e4ee418c595a2c509371373ec269a9b26ea1b2c36b11125162a29a44d120ed627b6b8d72b27b25a2530f60c947aa565163a2567312d1a2b32b2bcf74d05aa3e9ab14d8c72bc338476127b57a941beae58e1e1847357857bfcc915f1da6a25971f11f92826d2f0908b0969b66ac48c9291e55e24b331971f1974324a5353365dfe127b5682534384a2c08fd361333659ed92f7)))
(br 142
(packet 7 7 10 0x534bdac64da5c2d57b98ac684aac2fe1fb7fa4d363f2b2ae53a5632c456ae5bd6a0f6474b8ae974b7d055eab8fd0c1faa6aeede29a9eaeeaf331734cc939588322a2af4394a4ca7558abdcd332af3d2129ed35773f)
(br 160
(packet 6 7 11 0x1314cc50e571f23e19a7935c5de3f2b3dac41ed822872b252252609edae5de574b4592b11f95b0556a70456ab4358d562ae9bbd96395a4c9885b1227b60a7a9587aca67e1076f29a486aa9ed5e66bb)
(br 148
(packet 8 9 11 0x182a712b65aec6693f568241574353a948f8a5d0d4e27f2b4993d4fd765d28a21c549c438b1c454ba915691329665a0d9b712665ce6e26f7bab8abda453c56964ac5bed25be2b4ba183168653d2c44488aeee72b9fd9425c898f8c13354e4ac9291195cfd777711619d7614ead14f2b2ed561579bcc45b66f3f499432ea4cd5750e133118a5db04304bb88cfeca14360c7c9f93f52ca19532b45a9c9585b9faeeee8d033abd364dcbf25c649762234b958cd1626c99a7ebb27f2b49899a6f7b26ecb177a18a2aec5ddde7f2b14e08d5499b65a191f65d2cf6b1)
(packet 7 8 10 0x5dc2452e127ecac84cc4bda631526e2577f8f8c3d2cb7dee66213699e9372571fbb895da49bc5495921305095d6971f2f6257213c69733b28b516a4ae96a7256bb1094855a4865626d762ec9fc4c5da565fd2b28c86cb33266262c53c93d12e33caec62ac98aed822acbb1574b84c7d1b4d))))))))
(br 85
(br 163
(br 101
(packet 7 8 11 0x8d2d4a316a7f0fd08a4b3aabc304a34ac6e0d65149675578ff2bc15a54c75364cb1c1e4ea1467956a1cff1523a49e2249e4234caf3d88931c3b84dc3c1a9b56a5187e9b58e7912ab387f0da9b87b4e6231c28cf269a1c8c8f2448473e90f14d444fa612326d4aabe2ab1)
(br 99
(packet 7 6 9 0xa6a95311091dab457a62fd152c10fe4c5fa608c12fd5c20e1221e62314be10946b154a1cc6297d157e89babc418692fa3582a308d628628fa60bfc292aacae9b1d0bb7f84d9d4e7317e864d8b3729a22a7584cac52909468c52c439bf458a35522ecc596cc6227b)
(packet 8 7 12 0x53a943b87d06d53a9516ad1318a8a506db2b14d216aa716ac546a3c9898a2f421f313eac50e7b14e3fca70c53b94f6b3688718a15ec52e9b45263e2e65623e9198a251e2268b162873dbf43b81a4ef1f4786b1ea399dd8a3144f4ad93a3d4ec10ff7e909518a1bf42fa8e621127d08c9d41ae8689609151e07d5495a4248997d46578579b51f111162248b153378675706f22a8d1ec12382bcda2872726289a8d1244cf71107b57890ae662fd11f2d284c9cd21a4849ed5e4b55a47cf146b04ee0c560a2c256892a61acf5a0b064e8f13f1223f51327478ec468c94887ea24488d2c193d0d4ebb)))
(br 127
(packet 8 7 13 0x11d2bc93a3ad324e27f11959098eac4a7078d364a29e56264fd2124267e58dfa8f93aec50c5d90f3f988ad24e6f152564f41a6fda4cc6aea1898c94476621a6ad8ab2cc2a8650d5ac1a093115a55d2f4b29632462ab6ae4c54b4acf6c7127959274c409734c9c4bcc5836babaec34d5a32512cba6c7c4dc6389ba3e63571e223d773f928548a909fa54dabb58915115589b55a3f018b0934cfd768f0bb4de2a31cbb8492b2ed527b88863a3453a448f94ead0adab88f55e7ebb60860c7c4251554ac4848af8a9fd9729)
(packet 8 7 14 0x12d14e55d77131761bc97ab88710ec123278a132553cfc3164a28d27370c7928a1ab54e43ca2c9cb3866e5b6793d0ed232c9b8c92ee2265c266205d94ef18ea132510f54c467e49c6b17a44e1e49d4356a9c84a264fc2464e236274322aed8329113a690988887aec87a19134fc8e8bb89d0e523042ee5b5d9115388343cfe6215b11050ab612cb18e939bc54304ee0c14dc954e26c26cde973d8b190f14e212a593c97166f4781ad6224d46870b184a3a47662455317e8ad15aa7608fd8e1fc8f05f1dc40a9e264fca6a7f6b262a6e3e4e3f0ad28cfe0f649d47591463048491240a8e4f6b3b87b4b87b50c2b3251fc9d4f77051ddd2e25cbe097519ae2616a9712d98896cc5232512d98bf498a8212d3691522c1939bd7618e8aac44de1210e6d98852abc3c6629744b2426d8e0c935a24be9126f4bc75971f)))
(br 127
(br 88
(br 61
(packet 7 8 10 0x14f4b8889fb4f98b1c4748ec549893143d1e5e1fa6ba263e0879fabc13e5e3f4fe97b58ad2274724298bf48f931a3cbe96d3226358fd3344c572471faafa391f484b2cc58e19b3f27e8aa43116b8ad0d6b90692393f2432b33c44fd4baec2be8e6392b0d7292325752b90d1ed20ce7f07f3391d20d1ea931c698a3a0d8ebb98843d1d1d10f3d1a663cbc22c3fb34418a161cceafa3cde2acb)
(packet 8 9 12 0x673f52f28606735899cae62bfb5a2c6b84c511a3cbda69b06ba388fad4a3b4e620d62bc6741d1e2a4ad15153454b71f0838a898a0c458cccf47c9b2c2fd1619cd723e9792fa5b4c6b898c7c8fc9447c98d1ef72f69d4d364fc9f84c9a64e8924e8a88f28e8998bf49e897569214c847d944c88f3ea248ab1c35a5ed62b5491697e93331a9cbd761f4236926716a8723a2a643a6e3e24220cfabb04969a6e8e6d18e22c8cd4e8e26e3ea511e1a7534d866d1d0e1a74723ac797826ea7479bc55966f03395b154cc6b8d39789288aab52597b4ccf7b4d820e8f112b4638d7a18ce970c7a38fd4ce9f314fe5631c8fa7ed722a15a2d8ec694bcbc9282dcfdae8f0ad9f88fd944c65f1128e4bc86fd8a8d70f24291d2e26c2151f2511e35c6942c4447d3d8a86926e62fd4499d7693))
(br 82
(packet 8 6 13 0x50c63cbc4b93f88897978c718e6711e4fe3aaf499ac53c93339a68b0b5305ae1a693638bf094b1de31d18ead0c7498c746c4437b04ce183151118a89325e3ed34783054e6709721e2a1726749b4c25d4b3188eb4d26c797a6c6689712e9b60897ccc60a5c2bc4bc465693638c727e4267a242afa3825e531328f2fa5b144c62221c2431d126ada7a5cc797c5463849ab4fe4c44b9132fa5c7da67b090abc5a95e87a388e8cda291d5aa3c4dd4d29b213dabe3ecb)
(br 94
(packet 8 8 14 0x98afcd311112e43cbda6304d323a3f51d6bc55123052f16a60c954e2bc9f89899c43cbef6d349a6c10ed34d8988c133a84699829b23b1544b2c34e8e12b97a5c8623c2b497979f53d0ad33cfc664bc1559495598cbd4e6926229e5e4967f851154c68e25f314967f751317e835d1d8228f0997c9ed610997d1497a4b3f4f4928a3cff0a09935c7e4f31a984bcbd152632711225f1142825f6733c555a49d974525e4a58232c34d96c998d1cc627ed72620b61b64b3f6ba3c849272362226289263477e99c8a844c75474d8992c6ad1325955a7d4bcbd26bb)
(packet 7 7 10 0x34d36b52bc568c7978ad45a9c57b142fd162666229b1114999bf4ce143270d33fcc5962432f12b2432fa6bf4cb37aec4855e23ead088ca67eaf628fd05da68a591f99d355ac7538c50f144cbc27e973e8992ba4c490cae9a95a3c44cb0691127d04b9f6eac5a6bf5767b))))
(br 151
(br 100
(packet 8 7 12 0x4ba2c54ca4c71217e89994931262997bb4c47d6a1095a85ec243aab5e22d45e9ac30a2d72f74bb2c11395ca532129438a553a6c13256a6d4e15a5f2c63b4bcada61fa8512e1ee4b52a645aa6d8e5345c890d35fa8512222536112675ca657693056bc52e0bd988b98f824cc68e43a6c7891326e3e106a50d6b91728726c96a8b1394a5da650c5c87c7e8b94b94f135d94909735aec3dd274f21c988fd5480ecea9753a6d8e7b)
(br 88
(packet 8 7 11 0x11531c22c2649ea6311a9a6da6146f734c518c7888c71a6b98addd974716a23c3e91ecd6585fcc5a61ac4b8fd9892c454b62fc96cb63cac144fe1fc874788ea3d52079a3a42670b2870fd0b93586b89dae3a976991d23a7ba8c3e9338ea5628e8f4f051a0e8e876383bb344bae41f69232e62c712e212812e4ef135d9ec1ecad033ab4feb904cc74d76b1155688794897224516431f10a21433b3533315ccada622b1d21214a594391d5354f28442506cd29b2525cad8e23c23c23c7b316688523c20cee16d1ecd17e4bae687270513b91563884b1cfa12f790ce4b96d7313037a3dee2241e5128f33a6d7693)
(packet 7 8 11 0x16a5b424958a749a6c438959ac8e9ec3dab52e09756867448ad7b9ec3390e2533111f4721c8f8a2ab4ab90d1ef795a4d36d311e13626d5af74b8970b64ba2422acd509fc831114552ead43b2c444a3a9e26142cd2129b094a84be0432da3d366725210998de62617c264bef148a5d26bb)))
(packet 8 7 11 0x949ec57cac2262526f6bac62abb0ad339372e4c73d82632d33aec4fe52988bb969eea6176b51731513f5dd4c699762ed3798a34418835d849699ed7a1316ba2645dac263151158495798ca5a64555d11ea163cac578bd6b92b4843d91e8350842ae516bb58c4433833aee3a35c908c588abd1d3d8419ec95b4e7e29c20e2aaf2564ac2626795c7d9ad312b47a62bb5e92b22a8ccc49f9159588998ae447869a26622e4578775c91e8933aec19b2b5789085aabe332b8a83dcacb598b1d62fd)))))))
(br 137
(br 85
(br 126
(br 90
(packet 8 6 13 0x4fd272af31292938a9aecd798c44a4a3aa085d94c6ba8ea72d0bb5b845d760bebb6ba8c4b696212bb46add121aca70ea43d46bb1262bd8ab74b85be2257b15833d1760faa91166916279518bb0a952e823164a2f49fade62358383164ad311d459095dadc15e5f6b96209e695da8d120c7348c757b15834702dd5d16116b79f91d10f60cc498c645188969d257a053112a3a3c9ca396e49cad5f15027d2235cd33da483e92d34cd235cf2a3988af09ed868ed312d5dadc34cee1dd76222d34d5aea344884864cd54b3894c426a66ba8c474d6b74b8c5137532349f60c7c125a1cb57635c6b94c84aeca39380d6b76ba8e7e35c4c5ff1113e42692234bb28c631f0976485baecc948cb696cf)
(br 68
(br 98
(packet 8 7 13 0xaf2f25664e2af6d5e42df3facc7e7a5665b11019ed7acddcadd4e5a1a624c5d9a4de22b53a5db65610e4b52ea38796bd663e15f2b2de1578bdbe3f2d19e1af7751cfe3b4915e15f473e8526574734887a1ca30a3d2d46d72b6155ae57aeea62d3570bba5cadff410b7149a3a1e4a54c8b85d946d7a99a65a0eb1724f470a36b8b7d6d77539ec245d8a3c4496c1c5d8b6972dcfa08b3db4c4591d5b88b3daeca591f286a5d26d65242fdbe8e25a4fc7e5fa9a8dae14787b045ba5c87847e976b6ba8ca3b4d0f31)
(packet 8 7 12 0x1fc87b0447d8233cb6970d7678c11ae7b8fa8c58817277a3b063ed318242425da6114aa996b8c111fa4cb447e92a3c3d720772daa4611461dcb62dc7b308c43b895a8317bc9543f8f6d30f65bc24fabb21e5794667891077969ed761771109fc759f2d9888a976af19e28eaf5dc44bc888aed9f2d35857c549695eb716e25a992be6a534af84aedae03bb4cf62627751ae451d4b4fd46b704bd4e621eda65355e84aee3e9509ad255e26315097ad86125eae3dc7da635c2455f4721255d5eb723e2d87f9451fd3eafbcb0576bd))
(br 79
(packet 8 7 11 0x314c59ec28d2e28e2e59e8626345a3aec22b1f05305b51ddd2ebba9898a2c454f6d31256092583992bba3c3c45c88b3e86141454a6bb23e47e1ea3a9877031582535dd0c5ea4a22c5058ac1222cfc5a8e8f271621eda61ec3fc9798b4e3e29ca9c546095e69d1e561bd070d662a5c4b6624c68e4b457d1e567b17a628812e6c206b46de43b8c53de2e3ec15dd5c51d4625aa30a19fd4ec1618c5454a726227ac18bc7c628c5ab8b114643b14f7476990718a34cfa971772fa12a312d4b8bbb4dfe0ee7da39ec488912e4770778f9151a62b057641c5dcf6970f6bb0314b66996888b04234f2444d32d2fa8d9f4b)
(br 46
(packet 8 7 13 0x1aea318e69a9c4fc6bc9d46cf0af256c111635da731ab84958e31e928fbc428d8e43aa67e32421ea3b7b0c6793151d4ca3d064ec50c722eae14669cc63e35d5e146935e86bd0422eae8fcc46395e27f31519174962c54496d250ca691750ef31f117b7cf65a50c17a7760c24a3915a9d064e4ad2d12757c549688d9e93d888b0c9e82c1abaec9fa2a1531f0a36b927183575dcf51a21c9927e2a73f8fc94142f16181f576a9a0c9d8b9124a0a384c963e5262a031d4e6d9fc7c1f5525c94b4960ebb04f612bb54b3d1a0a39f85dd259252612a126445867a4d8e27e7b43aa58b65)
(packet 8 7 12 0x2c46994631c6396c3c532d309135a8d1b1f1a65496e51cd751b14698b7257475d92b2ef2d25696d5d8a152b113228e961aea3308a1788c951d52c59f9eca08f114195aee8f070ada2a322c347a086995f45296a3a7f4995c549685d9ae4fd6e8d84b3c51cf65661e50ca990930a19a3a8c5055b150938ac1c28e12cf9383158e610a9589767b0a3aee83070d32be8a24e931595907192c5146628f75311a88b3e5a31)))))
(br 138
(packet 8 7 13 0xc530c1d63e67ad45dd499f9099385392f532daec98851ce357948bb15e5dd2c5ea3eb5c3e8255c578abbc546718e94b55c3e8af1773fa4cac2eeee84cb69ab70bb98893d1e122ee5251ca3c242ee4e5ae97418f8b743e5a17a17ab7a78bb34ddc7fb0c7f96b8796b49ee34127a5484b55ac70a7c7aed0221ea352d4ca18bd15e8ccf4e347ab8a1a7d2b23e4b450c6656a5176c52328f852c265aada6b045c83faecf2176ff2824fd774745860ab41f57631ca324ebb9f92745d35424a4948b5a4cd44666a0ff0f94a643e8bb938c558454eaf4995d349faae2824cb1c629c6531d578af18209f35b0ea6252b7a3a8c94a4e3fef2bb10f27f1d0fe43d1ede5e5311771915a8ed24fad35e828cd621e9f5d943286bb2934b67dde5b07)
(br 120
(br 143
(packet 7 6 9 0x13d27ad30ef0f27aad1fea3a7c2e5173fcb64f5eabb12e5185667e5b5d8bba2f592af476096b1475deae87a8c55e8ebb5bd0c52c94d1c5dd4c94d043d577776091d0c7192bb1aea3a9cb6622bcbb07b54b4ca18f62ae5b192bb24d4e7f25)
(packet 8 6 13 0x97a1ab49f91d44adc565435eb0429d8255cd7929257f8968bd98b04a09af25a99570bade6970707707bbaaf60e52e9b312922be122d592424a5c1cc17ac968ebb13f15f579e83d5174b060a9af5a5a7f5b838c112e28255d3ef560cf64e192bd5349f947146bdbaa9ab728e51e9ac1988a9d0c83851d0ea652c505474d12e304b75d947578bd6e5a15e2bcd34d15ec10daa6992182695c443cc6124c498c24498b55bcfe934792b14508ff6284255ec5448bb14e5dd2c4bab45d95a2ee96c1a194727a28e865de8f5713dab8a3142a7a782ed1357a3c3c15b49575163d6d29896b11a8960d2e4a28e5dd5c28eca2876556c9c468595e8d353d5b454b60f29))
(br 132
(br 96
(packet 7 6 11 0x27c699535661e16ebd579144593d5a93d28ea6a7aa536824e893fb0d7a43ca695992a7a2d4db1f56a9c23ead6388896e97a58ad088d1e962234793a0d46cf10220d223d42dc458f8a3d4cc3a1abd124945cd351a1fc8356aec4389f96bab9777d10ead3d844444512af9e9753e4945dcf44494a55d5343cdb2d10ead3487123e4b51f92828ea6c788a1d1ac5)
(packet 8 7 12 0xa5d4c62a9747027ebab111f13f31abd268ed32a65168ebb18a6793f49c1f697175d825ea7574fc9a953968cfa6c9dae49c43ac4988cf93a7c27d8a20d628b0bb4688943a868e2ec3f898c3e3f6b1ae31ca99489fc3c184dad78f8895dd4c11abb939aecf19e27e7719f5d388a5cc454cfd0e2341779b9fa9761a6d1e4aa326a31462a941bd46cf938c5a7862a9422c459b54a25d3f1169893d4c1d63e4458a97048c964e25ca649546cf5a95954c51d34488c388b3c0de53a988d1d59eb55dab4309476293f2c227e496ea45b2d1d7621ea314e19e4f51d2c6786b8fa5ca39476299ec7117a588f9f67e0ee7d1ea4fe9a7b0989f69acfa3aed1ab7))
(packet 8 7 11 0x2c54628f11062c968ea3aeaa413e4591992a8e8eb51761de3e8b87a9d45ecc4538b93bc7c505ea29cd64450ec5a3b042ae775d8bb839112df57125abaeca69594c418bbfd06b2c1abc7e2f2d0a4cb55a27e9728eb75a96b27f4723f2913f5bad44fd7627f1f2eea72d928a995217654ca531a3d152d8384b63f5923e5ed1c24a565eb475d947147b4a5b5362896d6449eeb4325a2a68a04bd657777a9d5e3f4112d6282f32dabc7c566ae2ed4209b2bef3578faf49695ec544ca5830f)))))
(br 93
(br 100
(br 126
(packet 8 7 12 0x97d245c8ff2af2f3e8b9a1ad4979fec506f3e9361f43e8cc933fcce0ea9b1fe7d5b8b91453e8d37f89712e23e6749ad57349099cf56af144d6c3e8770af50bfd0a2042e4de4f9f43fcfab72665265a84a156a4acb912bab92f4cdfe23e930de4989334a15734911d3398af144884a8495a66ff1324bae44cc95c45fe2bd2d78b14f74d0c5969338c895d5c214879f57333a4c1c449113e8b90b7489126389f136855cd265a10a9b17a05cd2ecb67969ac4f93607799a15731f04993eb9126c75a9f612cf)
(packet 8 7 11 0x14520e30d2f5ccb4638c3838299ec83b1c96ca56f0f12e3d867af44bcf65d01f53e7baf9692c33f97824d6a7da6d1412b3f9694712f33a6b1d6f0913e94836b169a27d295e8af12299cbe5a133accb4979077a86d0db3f498c72669f96a544fea629e7a28e7b12e0ebd4c92d2bc09b2d92a444f8175232f9e899a2c9e89398cfe3ab51311133f3b93f24ca1bd67a15797a6c3da4a09a7b2ea465a950834b8913d87b4a42969f48cb60e25c265264b4f69197af56ef1))
(br 122
(packet 7 7 11 0x20eb91295899f27107619072dd8e30c5bb1e930f0c30b56792b19f1f0b5679767a1867b46c457211acf0b2b3e7e24a8da3add8f092829e89f4ac7fca60e23414f3f7fa6450ca0bfe66c125a1ff459489f31e6707618c12829f93f044a367f09a393f2820d75fb4d0e7b250c1448c50a0d0d2f5f9e957182abd7e3f2d175a592e83ca56ef1)
(br 166
(br 97
(packet 8 7 11 0x444304eaa70c13f88b99cb460a22222c146888b5c9ea5a5d56c244f9074989356c542e8a726258a926f1465c6121eda65d428852c4afa7a8b46bf4b793123f2fab9351832b2ae16f1f4fcc6964f41da7aa92af311a7499997f173332973d27e5fe5f1927e99d262aff13283897aa52d2cb1f7e850a8c508752eab612049deeff2f11c2dd528cd2c146a149949429bc1f493a2d3f8c9574fe922de12838ab1ca58a91529f16e89968524db3f27e1828d7ed5e7a0a97edb450836add264beca1531d25f092eab62a22e5e4ba2b42a5128d5bcb4af94b2af5f2e8c1525fe55cacd7cab95760a0cac931a5d6d6ea118ecd83bc5c2f88eb7afa4e66f1)
(br 103
(packet 7 8 10 0x4d6969facaa12669f97b56d244c63e5c8ff18e25dfe7d0fa24ae56a22499a344fc45822245a9f42d4d254b1c3d90a2144d9a5125e4b7d26ceb996bf460d1a56849adcb53e9170b57e9f42d52e2d54225d4920c5a8a1339f546d7a9841ab420d47568b57e841cfca3ccd6e7d6388d4444093e097428ce662349fc999c4091a4288fa358223e9b0b69325d5b2f12e0fda3aa51a24c5d569ed7309)
(packet 8 7 11 0x16d99a236908a9697ea7e8f1907b0fa67a3851a262f091197e88cabe2a0caa30ca9715b151674f9ee13530af4f897a5d2615b4915e9f13f4982da4e332f8a8499946f10a13133d1cf7110f6ad848699098f9ec98897578596667b84a4c2bd2a9f7eae48a83ea156a1bc2af198acfc51c265ec72625a51225f694662a4ccafe0c5b666af15f99ae24fc98d2e8e7d8484c498d6d2f1f23e47d834b0af2f3571833152513330a4cced252e7b157f94b22c2af493ecb43347dbc92d548b128e921f41467dabcbe33152664ce8f096395728e51e5f3f4cc2348966cb48493f8e8ab946c53d86725a6d4692d13e30419d6d1b334da8497a5a0b2419b67e4b44967f4713184ccd9a142834da4c96abde2b7)))
(br 45
(br 103
(packet 6 7 10 0x60a534518e2e5199ad4c5688aab43e97a515535098e51583799783dd2d4505a9d55ab931e23091fe4bc7fcce924bd272ce5251259cb8a5d498f96798cce8a4b52f25b6f26b27a98d712d63a8e96fd)
(br 97
(br 199
(packet 7 7 10 0xd3213112220ee63cb428cc79697c10b5733a7dfb3115778927262282c7bfa6435d26ad9788305f4185f3aa4c53b4c55dfeaf7ec547e899d5e5a35c7e88accd0fa0c7e6a4f6220ee4b43ae362f337887f0fe9784fcc6af1525e26341abccdfec1)
(packet 8 7 12 0x1314a44febf5b12d7e9314a5835925e11ebe55c2fcfc4255b2f6ba2e93222088d5d828d4f88abf4de0ef2d45459e5aabb04608a31bc7710a46a9cf6fdaf88fa5a2131f4b55b4325a9a91598bf427ed3bec46eeb910925f65988ab84cd86a628a2b67f7fb9cbe2ac727e4fe5e608c72635714e35d7ac18a8a5b144f9aed315e1432f266c533c549894b55e2ac17ebfc35de249c93c2662474abd7e2a49cc718e455ff1d4c844c26221dcb93fc2e6be979337f8c4428ee9f1496986ba4de21432f638c714e7b09ed5e661432f6699dff157e81d4ee9513621e88d5d3e8d13228477045eaf33969751af114bab898a8357998d70cf578a8950992553e7f0fe19d3e8d7ebfd8379))
(packet 7 8 11 0x40c548883da54817ec24446127e93da9c5c49d531fab94f84d51184ae488a04f64544ccfc7e95b0949cbc639416684fcc51713325e2aaf7ebfc7e829c4fa5de225cd7409ec949e24a62a2667e849ae9397844d6c28e1225eb6931fa1094ba4e66f18b88bd144bccc8a9113f5275709fa5ea61329749cbdfebd)))
(br 34
(br 188
(br 96
(packet 6 7 10 0xb97ea542e6128d2126689b468445fb417f92f23f4107ba58a5a82955787766cb5e2b712d4a896bc59a444157accb52950bc4b946b0c4b5296189fa383ca544cb356e23294d15febd)
(packet 8 7 13 0x45c4266626631451a562b5f96bc43c49aa8315ba8a0b1c8aac2f1968a1c9ca2935a1aa77f05ea859f478484f5fe4b58f41115ba96196bc451e67095b8931a6f1019ab7a0bc4c7adcb408196ca68617af19e8bdade83154ccbc968b90bdada5c9e97acf84c447f8ff5b88d2e4ff25ab71095c87b7fa26b60c54ca4c3c5862f5fed301f6a72b789572af337fabe2a2928d4b4a2846d1d061f48511a7b5cc259efd21e2f5e22c34517b41133498a85e9731517a97bc4516324d692cd1497e83c51a47126252cd50a0d8667ba87b0b953b0da629655cabbf666ff2524a5e2504b93c5fb47578cf28267986c707d4984cb356e1fb451074361bc65b07))
(packet 8 7 12 0xfd2672f1863f4f15bcb46186530d47092924b54125b49788bd30c30c61cb50651da6990bd4b506b79782a5069314e47cced30ce19c33a7cb7a0849cac5ccce92af7ec544b5153fd3e09fb0d2c3f6664cc4cb35e34121e26c9995f50a7c6625d156e564a59115ccd447c99d6d3e4251f449094662b4561b0412e8e0793b95ef1499154cc57d15fe28e9f01728599d1cfd57a4d6225b0f14359d07335b8f1232466674512da19151fe850ee7fcd6674961c1c949451424186749ca4b3d260e29735107274b49ec645966696d25fa24f4757c5ed2c1dc67a597e16e51d2d2737bf612cf))
(packet 8 9 13 0x10707b5184a9eed315133a1c245884ba4c9985bb0682bd8a899d0e132f25a5e94b84b3c4262e23b670c123ab78ad5e5f450bd8aa1288d4c83a1e0f651c46124244fcc454c88aaf5f98cf5fa25e9522a6f2227e8fd12621692a98381fda72f60a358641c88c244690a2d493338bf25d4b3dbf59eb91fa8492f223650a937a5f1516741c1d8652c8a9062927d0deb54bcbd6e09797d9c1fb2f4b9334becf491157ed4c4b5fb4b67b1c5f89ed045ba4c6096ebd9794b26693292bd83897dec34ef634eb611267a9d1457e622b74997d5caf85b99cafa0971a4ccc468a9a366255c3065620c9ea3662b788d2dfaff))))))
(br 77
(br 99
(packet 7 6 11 0xad23e7e852a165656b0c29f334554a4a460a668a933b39ac88a2b31115a58c14251543cbb1f61a9c7ea563f52b5396e4cd4a16c16ccefd142b78aa4c5965e2932f968a4d944bd6e7e5951f16ec951e962a423f3f5497450a0c4be66978484fe5e5b2942d8ad50a5c4a8691094a65ea156a0e2acf)
(br 120
(packet 7 6 11 0x30434d0ebd0ad2d90ec30a36188e9ac4769aa15b857b241934b5784fc971d4b8a5c949883da36922af25a0dae1eb78fa2407d0645d7e2dd5e9312f94a6655c69cac30eae34e5f3d0d397ca42dd3f33129648b78ed9cd616e49d5c9587eb0c2161eb71ad249f9fa1870f60af66227cab88db589284699ed70f51ade3ea7)
(br 127
(packet 7 6 12 0x21c4bab48c898a7d7a34c67a842e4ff1f56b043c9824c59e0b78ab0c30d4209f33b0cb7988c3a4ccd1652531098ccd1f5aadc60b3d2e2c499a844567e5e44bd2666b75784c94ba4b2421d7b1505ae8f3133827e8f31308878a8894bac5a6fd)
(packet 8 7 13 0x444c11154391f29afd21e2e29c8a8a4ab59ab14fb4c2672f60b3c29f0fa588f934a1448f522a9f29ab112e4662afd5789f33c46a2a43d2e896089691f6087db48135837998a243f5134966adc4548aac56e10620d12b722a99b3d8210647533979eab76688769ca43062a115518a3a8e96c167d4c608c125d6e25d9e0fd88a9c4b87da62bc578cf6096e16f578a92d4adfb4b0a72ae9f60ccc4b846a9d86d316e2bc67b04b78491533d337e9a76735896b04618b54b888cad47a48abb06670912b51e9633ca3a1e7e2af6b51e66fd0bf538a761899a8eb72d6c37ec3cab92e3250e4f5338b9111745ea668a8d68961b4e6243ca314629e1ec133c5ad8206787b352e1bc25dfb1d07b4483ca25fb0f518fd4fc7925d5eb7262a591525cf61dc28c3ea761b4e3eb9))))
(br 105
(br 97
(packet 8 7 13 0x1e24b6227e84d44558e5d42a9c8f9fa5964aa36b915324a920e6383fd341fcba3f18a19c7744df429452cbde25f6ba8c4c9fa47c639763a444948fd304ea312221d63e47d8e5d6ba9eb66b0ee3fc8764855ede4a43bdbc2fc7ebea36b896cbc4a52f8ec1c8fabe4565e2be97bc4bed71925184bd1558b5d7287ad8b91114be13290af7f897d5c92d2de2c504a6deaf8396f4bdaf151723fc649fa1feaf6299eae19254a1c62941525feaf83cced67b10f052a8e5ed71ae979fe5a098b266635a1452c45625250717784c442b592294939aea3349077abc58a8b0bd6088b21caf838b5a5ec73f88735c3f43390e8545ae484907998af8ab1d624551141c4b5165295e2bdfa2bd5af16294d22ad70c792c4478bd460a2a13fafc1c306ae470854687de20ce850f5609d57210af110a6f1153addc84a2b2f639ad4f2b)
(packet 8 7 13 0xcd4491f3d87b88ac43155a315fa3157af113f53814a4fe574788ac58e4ac2b58a14f3d4555795bc53e4cc4b81fb79a3afc9758dac64a92a388aa8e6ba8c9740825cff1523a454ad22ad75191f4bac57225ca3b146292ec978d6cf72f1ae648838a344d1ca39fab9588fd15ea70973594eb90bd6282e5fa6317241d5e6b58d1c5ad62162635c8bd29de33395c5c5798215e609ac4a55e2bd5a4a44bc7c92abd4a7b628af27c4f95e1ad7ac5097359194c4a3c4516214af2969f0abd2d3e973dac5fa51c524f6af25e2665ed2f2f3dc7c5768247dfa2b4113473dabe0eb104bd0e9735af62aff))
(br 97
(br 99
(packet 7 7 11 0x10f60a3e1fc9aab4518d73f87fcfc41b054efd8a88a99c7ea8d9e3f423efd538b151b5cd74b19e19e83ccd0620e6f0af27ccd2625e2b48537883a85061074694b429bccea70b741a4c960b716f07b5ccc456ee4556f4b35cac1bc51cbd07b9897c2443e13335893123a839fa1f443ccd5aa125e579fc2c5fa25e6bbf4b611c239fad7b9a4e2a8b)
(br 120
(br 98
(packet 7 6 11 0x4ac21293569fc5b95a133a6c1e568b14d4b5161272b43c24e978ed0e4b60e8b7e8c9116a10f621c9997d169356aa425693d367a4fd43286b7848a514a1ed4f432de96af26635d331ae1fca1a933387a2ed64cc99837d365b0707b2dab493b5eb63f429686ad133439153784745c3c2d8b7084a34f6a750b5e96a3)
(packet 8 7 12 0x10712fada8c41d2f45c9caf82b6b743848bf2862875bb2d7d173321e3f45043e6bc945ecc4b628c5bb04d616ec1286af23a496964c61ea33d8ad098d2e12838a11422dd5d830f21e498b73042b48960994c6a315a55d8243c6b83abe522d6609ec60ad65b0bd609090959ad06c1528831293d5834b7f9fc8e82254b60dae1ea399a9c57895abef220ea30d67f0995790f51a9d7a4fc95abc4b5824ad5e16f1d25ad7518c12bc49a8c51a9220e7d54a2c32a515e296af142a33d8368de9345ab69a24c3794b579ac2b4fe2b56e7b1ae0ce49cde9356a2d0e1af274fc24e4e4750f53af4939ae538a129cd71ae8b49ab4b715))
(packet 8 7 11 0x12d2b51508d4491f878a106bc44c289143151162164b0f43b04cd041ccd4b5789f850d2667072aea4c751622c56a32af29645a858206554d5d3115a12279538834ad53492561ae5b8a93d16554a62b199a2c4f464d26664543ba93334589ea933395abdfaff27e0d6cfb383da9e1e10a254a29345887887a154e16b87a9e6652d3f43e3e7b10a0a7a5d261e1ae9345c55460d2ad08f9452a11f3ad055b1527a4b62a4f4175127b8f89598c3c1525b8793367a3582b9)))
(br 69
(packet 7 8 13 0x1068ecbc18b2d35d3f1630fad8d7444879ec8a855e1f4b94e2d4e21e62cb443e96af9993f14d9988eae67f7b4984ccf616315498772ae9fafeb71d97853d2cab9572beaf99c7494842cc442ca54e57c216634999c3ed624c24e2b3f0abcc50b0f129ae92942929578b5063abf0b6510614e1f49999314a4428e2a6c249ea92a6c56af6b063ac4fa4a478a52c522a31d293eac55e4c45898efd88d2e8eb7)
(br 61
(packet 8 8 14 0x968a5cb56ec130a43c3c35e5e28e6bd2d9f0925209149b357e3f433512a4c3c8493347c98d261f4b4bc7e8a4cce1f6b2624cc44cc6969fd1c455062242bd1271608d743c58d2cf566ca56e4cc56a8e2b5af4b15a5ec545bbf59e8101952ea3b352643d4e25ecd6b8a515e10c33a5d26cd1ae9991f35c3cd1e970905ae62bf998d70a737d1e96fd15e2563e12942b3498bf562334a18bf7ea154f0f5bae49993e424a3d5e5e4b4284c15fd1c476bf330778f86092c215734753c3c115afc7c8e4a45295f158e94927a45692712634da393111d23929aec7c468873c8bd47d82a78786082fd5d074704291d1f53c3c43e3e10ab9538914987e676b23e08d1dc7caba9e1e1ac55dae3164711a3b87c7c24a4d6bb14a0aca12c3e4a51f6ba9ebe4244fb1492929b9971142a9ab93d3f63e89a3d2d6ef1)
(packet 7 8 13 0x45c3f5022842534f1c9a47d6393e6bb3c678b737829b3378adc3f43351218c2f57293abbc56e63c744265e67b5d2e2948f87eac4f111f3392ebeb700ce2464ac1849fa8127ec76787d2bc5ea346392c294895c8abc7c57b15e29f5bd1c0c13f63e81678f12345c9e225a46bc50a4b5bb5e966b))))))))
(br 149
(br 97
(br 105
(br 131
(packet 8 8 12 0xfd4447ea42ab12749bc42f64e78a5a2b62a6bf2da0866c3c4765a2642b5e226493639f64379a4860a34ad8b1498af24d5a7d093939532ee1e8fa2c044695f10ecd2be64aee1e15fa4dec4c96ba2d5c2ee73177ab91e922368b551ea132f512656db67ec590ca488866da64e12962d85559f92d4045c95f2110ebbc469a0a7529271d1125d8cd5384854a6949cc6922b456a9434912112a752abc23d1211e8935976bd04a52aaf2951e5252914a2f91e2f4da8907519ea6734292122d5a93a2c541ade22349322d8e43cb2c9d1e24e931599f93f24eaf479ad0e14e4551e6b11e12563a4e6bd38fc0ba3c6f38f93a1ea619c870a7a489321ec624ca7abbc62f33)
(br 151
(packet 7 7 11 0xa4c2456bc42ec29d4a938482154ea5304fd5c86b94f1d78cf49f97b0f5539635751429e2229d534b8483699a891ae5398ea513f49ab4a5b06432922e2af49ada623358213f317e85f0933aa9c608933fb1e431f15a1d50a2b4215733f6b898cfcfd6384c9fc49849a7c7fbebc447b5c1735b24c265727f4da1d7a35c3f50a484eaa723ca5b1e3e14e29d0e8f0fd4cae49889345b1e2315)
(br 71
(packet 8 7 12 0x8aa238709b63c7c101b4c9487c44cf2718a94844a533560880a932d3f69a14ac198d5c21e43d7643e026fab8c7042a4e13572665867b2713393d343c5273f9292742449e9b1524e87a1e236b0c78f8bb47eae29cbb0a799c7453c7c14f319a8d70c78fcc4add2527157e8bb24c5d97d4d0f19e91d24e533f92d7c31e2a0eb278f90f0e32921f010a5a28cd53c7eae4f51f10f151769b7e88f8a58acfc14e89ab8628c15dd5e5a315fa0a798cfe2b7d0fe15b275da2c3f8ab9ead75dc3e2377)
(br 51
(packet 7 9 11 0x1497ec545262a31e661fb338b91187d4c7e87eccebf5b26635d824649ec469a9886ba4c2c526fd176c1af8c1098a6cbb21ea75ccf426d825383aa62c178cce2f5729e888a93d6ae454a753c92c9c24d4a2954eaf860974895d89ea025d182894dd5de221ea714ef51366095f0d7a4d3e2afd08b93949ab845c9d0f115c9094455b4c456b0501169ab8a714f5760ccc2622e499a4a15fa88c558f6b)
(br 41
(packet 8 8 12 0x47d112226386b43d8c8894d8a855a9e3f3f0fe3c5455362a1fa7f8fc5c35931538870fd8aa9de229b151fa29ce71f63d7c4f82fc7d8e43cf114a60ca54e4c42ecfe2529914e29d7289bec444f95647e025144db5d7612a792227f0fe851217a87f4291f269d4948738fb354ec1bb8c11822ec8787f1ad0aa75c860a7ca755cf47e94a183093f5571f8bd5c21e8705ea1d727f4d8889fc9f9110fec1aba9d7627e4db5c8788d0de855c885234471828978a9c3e176d718288a02a70bd60a1d56222a91e23c6b215ac154a9d010995793188c558f6b)
(packet 8 8 10 0x11f24263c44252d7498a731dfb5f12d428a9c44888c729e9a857ecc46298e9e81ce7f5f948968a784cf4a9c7c2bb2111709bbca622a518e18e9b8f83994523e3c48f4d3fc5cac936d75d879122429bc5581a5e2434d9fc26de2830751b6b206d7ab1d2a3c59a1750a6b53b046b83154e2c58f332aea786bd3e7f29529270c752c245753f94c845364e17a42cc67f15888d7156c527a4f50b3109b6b86b63875136d715ec73e85ccfc2b572d72f62e4999fb1d27157e8d71274398f0109b6baec31cb97a88524f2588a9d836b))))))
(br 99
(br 57
(packet 8 6 13 0x7b41c486ae2aa7b92d7c57cafcfe4a83aec55a1e438b716355dfdfe109292a5de662fd16e4b4c17ed36bf1f07556857d5484ddc84b04429424255f25cfe4a4247f92152ab62243c7f95ef121e15e4b3fd06cd838a910915b219fc44af8f1157bbc85164841fb242b74908333dce42ff9fc1d7642417347c26bf3f036a3613111494febe24a8d78c1d272921e295560a7abb045d82854ec1abd2cde1ec93438abaa4136fb2d26afd44421552a712d9a8a15b847ab44c8a92b4d2a188aeeee29b35142b70a9428509334d9a94aa712d2520df3f4ac760e116a1116293319f9bdfa93afc5422d4a20d2a0df1526624cab3589906f52a4ef3073e90f09337c542964e454888d656cb4d257ddc8e8a741e1e1332d2be2b5f478a6b043daae3f01)
(br 46
(br 138
(packet 7 6 12 0x11f11ef124f212aa0ce4bcfe49d569f6908343823cfe8b52eee54c4b5e34d8e829e224992d3ea0c49a869f790931075290749cb6022854f8887ea3a950fa2bed34d093378af5082642a926a7e8ad1214deaf4f9782bcb70cf45cbeaf4f08b52c9e9b192222a442926a1142568a152c4424e9ab7a7850a4452a4cbf883afaa6998ed245543fcb66e9792d15396a543fab62309)
(packet 8 8 11 0x4247aa5a3d6aa2af192bf2150b044dc58ef34990c1c1d511a58ad11a5511a85aa841d2ca90694888754ab454a154212150b06136524211622ccea1678508aca859e24d6f21a68554f643d5f5dcfccf2425267e48456c259e75928f11770f0cfb193f55ed69bc860f330cfa48fda6899d34b5cff1a2132f29ac12124fe92fd3a90f093c852da690f9faec1838da6ccf4e10aa112fa5b3c7ea5a3d5834d0ab888bb0bb88d241ed76abb5cfecb1f060aac9322d4a3052a054a96432f14a49822d7649d7c4587949de65b073e85694acd15a12596a4c92bd54af1479491575b1563cd363f01))
(br 167
(packet 8 6 11 0x57caba4a7b08cb352192ac49f94e25f577884995d88a943ab064329042934307319685499d428d608850cea1569e2cf052c865e2dc4592ac1121979f6f30107f216f24b437d5d5a10f490a7509bc22d0a937e856a1c2855a838889a88bb5d5c0d6a526285bccb420e9222cde1166f49bf42559e52d07113d8988fda5c4449a96142ad6086790667142242b1499bd175797826695579aca4895578672668350ac43593341a4d6f15)
(br 178
(br 35
(packet 7 6 10 0x5dc1c4454ec1125678ad06996aee0e4b45bcc429d5acf548678699389554ab48d60c84608cf1834546c24468548834cade620ff99ac44c942bb83b342dd119b94b978c106d41c464e15eb730484c444c4da994588b1524cadd9a2ec45adc1428393c455b15)
(br 13
(packet 8 6 12 0x15284a5483ab45b87513c674988aa3c3a9ac0e4d28b0339ad0e19e67458ce963348886749c566e23c1f5768b21e1ea108b20e08b8a9b6227b4a85d9b48f9fc438693fb042ed428b56aac548609344c9f44767e1772599c248388b5b8a59099f9b623154a9590feaf0bb9683f8d31557a3c22c7ea2a675d99ea1568990a1838f6ff1522a55eb70999796e22ab73f4da264673da4d9a8320e28436c7c3384f3daed6e304306ef2142498a5f1f888368fd25f0930a3ca98a99799c66cdc479fa1b43f13c4be7e675bd7d268d)
(packet 8 7 13 0x4fc56b0487c1c4869a4860eb108d1113051b0954847ac443d1e494d6a726229e0e8324a214992c60ea166ca4a6893b193f0fd2ad82564f6a7a5c7c2b5821832790853c1d9b0108b4b64224ecd0cd849216b8b78f9ee7e08d26506b708d84c466257c87b34fd2664a68221f752bf63a485b8be20ccea19fc860ebb11d4a8bb14e50a1455b051a122ab106a1568c184b3c4a8679b93f41c5dbf50621c35a4c133759f89fdd48a835b84388b3da5411e98cb52a56a0e225248b1725b85cc1d0a60a54df15)))
(br 35
(packet 8 7 13 0x11f630609d6434d1112bc5d9330724e41e1f8347883a232720f0f049d8e5f21163bbcb6f25363f011168388b0bb90c1eaf2928a5ae4e25abb037a85762dd268babc54a980eaa990a2ac1a694957cab957a4da47895f90d364a3fc20e9a26f55535ea121b19a6936b21f5355e0f330f129a2660e7dbc91d1770f28b099483c69b251fe10f7aa2c87abed707998a4dac4c92d183454a91433d424983fab6233723a264526be93aa65a26488a5582127191261b5429945d362b7b)
(packet 8 8 10 0x109b0ca4968ab98d6c304305e33194d64b084462b319796194898d5eb34b2b2b59153d65e4bc8aa0f793e8306af299883a9acac91594c1c8acbd4345029dfe96bc66680849c640fb7954cb511232a18ad3407550b061229b252b307998879f60218309106f11f478c744c506175a4c3e0ecd9495f11198cbcabd14b5d249788ba49496b8a4a2c304decf24d433712d4a8a4adc499bcfa1bdae5251950d362a09))))))
(br 93
(br 135
(packet 8 7 13 0x4944cd2992d7c9292988b5caf9171fa9eae52988cc4524525ae5255f797e850ddc4a973432973108fbcc9e23150834d6aeb586f1fc8fa994355d8f2aef528a66c5447d5a50d57112f55edac3d48f378a1174f75f538b913d78846c457247d645c8a178d0dae28a4f5eaa1a7c3d54e831114c6aea19fc969158896927b5726c9ec45ea8f8bb047e9432ef579688abf4e649419299234e71194adc8aa52293153d68a5155527f590f6174a29ea2747ddc06157d94a294542d2652b7b58f54540f29f29dea8abc464935acca6bf07)
(br 85
(packet 8 7 12 0x47c4542f58377a1d5c5ea2228b15115a6dde873f21227f6b8a92908f9fc264a48422ed66d42622143b1c7c4588b3e93126b7796d5dfad707f14e7360827ac1456ee1fa8aabec7431fa292579d5118ad5ca61252ee473fa24cf1eaa2ab61220ccff1f849fa3f4cf4462b631fa115118ad5d1f1719e8887f23d5a50c8308abd106ad60811f909b6c25d08f5097ac113247833e876b45aa7118a845a642e9538888ca3c87151424f55a0dd1ac17ec9c2d7118a890d16b628b17121bbca4fd292524a4d366a4c62315ab88aa9c94bfe7f07)
(br 65
(packet 8 7 13 0x6f11593a2efd0ea4688aa148d1383337b042bcd30722a2849ea128d8badc9fa2a24226619cb88fe7f43afadcbb9118ad5c9f9118ac1ce7292b26094d4c4839494c6a7337e89fadc99b04998ad54e4ecf848939a499133610cd4cb0433562445423f5118b857bf5115396312950b3d11838abc750927b455b91922284d8488d4e4e458aa3c9f8af2533f5b857d8c94cfe0e22480c1e4e27eb724211119e433f5ba242b4ce242ad88b3e124c49885055f6383ccdfaff29a3f456aeaa18a82a64a6f19f732423065233e2b75b58a123a33d425d9782865f7507acf5ff3f1431132fbb8304df15abd2d4e5345651e4555f5724a5a49a8bcd671f57998cf8ad2e2e14d4a4c2af17a454abca51e590abd0e425dd3f948938adce0ef1)
(br 55
(packet 8 8 10 0x4fc4a59ead25e4a4225228f9fadc22d5a29cbd4893f4a53d046c85532f13d5c9654fe534320b04468339435727a3994f3f56982f124e539452aa91509295b839a4c25ef16ba2cb71e25248b3f9192331fa289346428bc4b90cd34949e25cc855b152328f85b94950cb4a2a2eae0ff50c853d1525ca131f988195195088f56847a8450b5c54add1b1f609190b7b1d2445893d4e328f15350829a4ca754bc42a4b11628b42ae62afd)
(br 165
(br 35
(packet 6 6 11 0xc12bf2914e1ea7f8bbc412960c551139828489235833578d5c9a91708d78a4f4d13378834d362b571e2ff609091278491778cd64a234608a13cc56228f1110999151ac184857d1494a862ab7)
(packet 8 8 14 0x1fa7b0235094ed71ae1ec789427313e35860a7ce64d53ddc182f13f93e22315067538445fb4d29b04e717111339093c4fe3fc0ff7e99d428b6bcbc4264a1fa97b5c4954da9c9c398c14486b67c5e6a2f48d142fd889928f0ea4bc19c8ae1e2e73a2884e1c4570f5f5de5223e88c24284509cd823dbf5feb71ae1e2791826b538789746794f173389f35c3f54e216be67398d726c808678ba7c3c8790ba853591133a9c444ce424f13f9ae1f0fd1fcf16085399daeff978889ae10a9f93a34359171fe8ac9ce63fc7fa221451ac111af133a8428a3051a850f2a280de2e6b44a866a2123c69ac123efd7f846c24fd889148894d22f2578bd41eb17789fac94791508553c5c26442a9ce72926609936a8a458a884c5c508c146d15fa8f11f446124248d0509cd1ac17ebfd6e33))
(packet 8 7 15 0x1451e28ac1c47e422de12ff26a50c8a909a1d4d453251e505537fc9c789118a96e145a6c56a6484525299a8a188c544a64217b358abc6ef570e61cc495121828d399151e22a115a6cd6ae8f838f10789b55b3f060c56ae2842862b577ea3dae4cc3f5725d0851ce7eff5393311e4cd4e7319ea68fd5c8485aea120e304509121fa5f4ccd6ae9f1ea5684769b152af3350a3de25d0d7508fd11abd266a14782248560ccd4eff05097dfa2af07678908f136ab445542fd6b80d62a99924455426d0da2348afd47a4cce1498ad5c84835c851b2914e3061247d3310999a85faff5b824d6e4f612ff04999dae484a4c560ef10c1a19532a7298a91d4f494c843066a1ed0749c55e35715a4d5e247d431824a6eb5753a2e50d5729aff5bccc8f5f))))))
(br 87
(br 138
(packet 8 7 15 0xcd2131114a42622629094983d9965260f5399cdca7a0e24357af8a18b76093f55e124dbb87ea9cbb8694a6a7071fa3913e2b4569d542670855fa4c10a89658509a55a06b3fa0d82a50a5a0ec2b7a282be47aba0e5356f3315784a4e6e7314b49c87222a7129afccc8e20e3f489a2d25298785251752d4e6e0e66595f49d072591c88949a2c3c998731ee1e871095b81d44b4ab2cfe33527373c8c13f47ea52391fa296922449313d9ba968a3f64e691623f89b8c59accc88a9ce6792962de6652cb5ccd0e45c932bf339bc25068f10621cfe2643f94329e1ebd3166a1332721ea714e1534d3fb0490a8a53c1d4a1ec8b29a458bd152ada2c1c1525f41bf526f10c123ec62d6c141f06196870fd446c7172c60eac193e0cfe27c609d4426961fcc1b1c5c8c9279a96b88a1e3eab)
(br 131
(packet 7 6 9 0x93823e8b2743d4ecd28615b45aca1e2936118a2f6c293b18bd91739a9c8ba4eaef10837faae4853f7895387ca447945808a4d142ab219397f243275fbfdfa2c44dc4788f58d4e1f49041da5ff2116b7f843d155387ca59b33)
(br 159
(packet 7 7 13 0x1b47eb73595610a8947c247f8b72d61fe6e8f10eab24e24d6eff84843cba8978b142bf0943d1e01da3ce7097f91d28662c94acc3de2a7047c266e1fa27b5f84a0dff330bba0e8611ec187873025a9d5a24d6f4305f9937753849a3d6e55c7fa3c5749e548478e6832acdac59ec949e93dac853d84b2a7b77a58529926d286bb1184839983430a79ec95e329084c46520c97eddd571f)
(packet 8 8 12 0xcb2425baae3fc7fc064e830733255a658ab3fe4a43cb71255396f579488f16e0f68356d0c4796e4a6ae54e4f2599c24948ad2af2992bc4515274192194887b2e3e23cc508f92a9c296835b8ad222a1d2d4f2921e11ce71f84894929a5a9c52d4e2b4a7a96ab9fe032578ddc7f91e45d4522f4b025c5e97433f9213c4d61e2470d64249147a0ca29579483991e8399b3421d437884347c3d4e55d272ac516c70f0e63587307384cf5061cc3c5073d9388f3c450c9b29a5a9c564839387f23de252d1f87c06eec11774188b9ff794851f9388f953999edfa22e51521ab86095b17a5c05e34d))))
(br 102
(packet 8 8 13 0x20f5352c838a5a5bc4a596f2912511e43c1c11ea565add1220e5b92d8a089a2ade3e4cc99d1483a6627f0794d7c99a2a4cc3d545ba99e0f53539cc9baa611f0114f1fac931183291493c8a72fce7159a88f26c23d834317a55e532552821ed6536a73710e5341eeae8780fcd75741b06a6294c11edfea714e11a4b55c87bf51e3068717998a7294a1a028fbfc1155e99c6614a5d41a3c8090196820cd253b0453a249284064a5d41a951e4b22a2b5e224d1e304536f31f7fb2e4e7f0f19091d0f53fc24aba0e2256f21949072923eadc2954221c5f8cab7499862a1e307093438a1a82cb7fc0421ed60cb3fcdd1f1593841e6e8f24e2b4569966e8726e47adc55ccb5b818ab792cfd4d9bd7c938b183827a7e935bbfe668b)
(br 96
(br 135
(packet 7 7 11 0x11ecb17a32cbda1a2a8907891e857a9fa1bc21c455a0c63794b25a3c4f86f12d1ef15ea9c23d96255128b0ab938559b552444bd1722af4b55aa73d2971f0963dccd4e22437aa629f4b8bd0c446962af4b789458fdde0228b7926aa2d0d2117aa19578bcc46597b2902eaad324dc2caac8f41c462a7f)
(packet 8 8 11 0xa12ad3317b150d623d1f3ac045ea023c4bd9e8378ec7e9592b35706dbbd0c9b1f3a87f877330675e8a2a5488c5dfb1550a9c23c5391eab8f91f1564066b156593f11e788f153cf5019291f1fe2f51e11d972715a2f38f5388ae3c8f570894788f4dc5c5285e94af121252c56ab3707e2951e22acb23e6e32c2f54a8f939535385299c1cd1e4b8ba0e667f05d4445ccb56e35c175521bc3c6125d56b2c5c85d5295a0ad106a5bcd364f113f865c5423d11b5c9e022a42e8af9bc94a0e2aa50ba8714ad714a5ca0e21e6f331523fc84bc51a11e4b53d33c244b66a4b4a94669b1552c9d9e8b))
(packet 8 8 12 0x22a850855154e21c83bfc9312641dfea7939cc0a7a4d149e8c553bfc438b93fd4e7b9f91f11fa28cb7fc9c24d7223ea77fcce620de28ae44caae2a7f0b74cdfe62888aac888939bd26b98aa2c4388726cea1eccb4493f4cd4e29c4f8de35a4c80cb483893998ad8aa84cb1123f58a3f4ad53c3ce6094cfc80a9687250593da2a0c59fa873349ab49e841a4d8a5ac99a4e2afd1319990f11584d566e04749c5492b3e4ecb3f91533c8a8c518a4fd26679a4629fe4a97cdc8aa5a127150cecf65c9c24e528a8c540449a5b1593a1e253491ea21c9bb3d0b6b99c1d16f1)))))))
(br 105
(br 85
(br 163
(br 146
(packet 6 5 9 0xad5388d25a6962c248096510f1162c9cb0a3296852959b0c9e425247aa7d1d78d3414b2135c8c94c5aa3e4e3c4789c478a963b3f25a5263b07)
(packet 8 8 13 0x24f1510e314475ae9336bf421e02c10af09362b5dfa5284fb1583571624f8bb4b48b98a449cdfa404870919390e9f6094c1eac54064e22449c5449a1dfa8f2423060213621d2b3158831c874991d3fd547e89f43cc62acb096c75320f17a8a5989fd0e1634525b1d57c1c49c5864f4d90a2a08d938d27356945454449f5fa10f27011ce66993c7c27b1f78bd5821b493bd41135d5a92712749d5e122d62b110af44884a1c44a2ad749bf51e47c8ebf43053e1b51e1830143c9c161a5abe8a31e3a27c8f2328793c559621ccb039ae69a7eabc90bd42ae931fce62a55357c760e75087888f50da7ea4d4e14e6b853b050f11298528a760c9c608c15394eae3d45a901b0c440da7e9a622d74787ad2c55ce21b9cc4c62a4569625b319fa1e0e8b))
(packet 8 8 13 0x639af0f10926b158885e9bc1ad8a53a1d832712a253250911fc639cce2ad52835b1c56a4ea760d5c539151eaa714e5db5e1e18493262bb212a717a8891f9686f096dde3e897ea5eae4d5310a58f8a09b5eb4d22a47c499767d5a82be6ab53a82ee2b3587c452593a3c404c3c55573f898949a6c5484a2a37b1c2630994d5c0be87ad94d18e3f17a17b3136a1e2b274994529a47484ddceb5731c2bc5792e752fc9e3ecb24e43e520a9a2c3c3d64a788f19a8389971da2c9e0214b9888915a479fccb2be8b772c20eb4d406f22b4568ad65c068a24e63278ac1c5d8978f9110978aaeed649caf1094da9c60a9a536fb1fab8af0809c424ce349a2852dde971583901098dee3a0be8701994da29cd2f87a9c542bc54ec309a5884a248e87325e1275abc7d9717))
(br 79
(br 169
(packet 8 7 13 0xbb098a2a9333bf42ec33a6e3e23e62a2a677e8791f44561223f01669fc49e2a3352e936593109b84cf47eb1423a7f4c87d179a29261315978514fead0abb5c5152e3fa955a5d9314d85c23f3d4052e2bd12cb64bc421419b6997c555a262476324c6132f0892d8af15f192f99dfa0b769112fd14b09658ad0d7a6bf4255122ed2ecb64a04968b50f74994f3d122c55287a922bb4481cc5f1119396e2a1366f60849e231511a3d4dec121aec212853154a3dc88c9e2a9324e24c2f90e5b3c8874d84ced247e6216dee5f26216d9a3d68e9b0792184366a1c6590f88899da64b2733a257a8f)
(packet 8 8 11 0x47e6210e89a49631065debb579ec2424d6b150fd4990e24e0d2a7122c516a9384a95934719619c4c6aecb4988a992fd3980cdb09264e22493a4d1ecb262096cd60858c662afda38ad22a1f63eb12624482b62a9b292456d2cd58a4c22af72128a9157ba6d268f97d14659158e8c16686091d8abf62e079989444263f3d212c508e9fd3210a3e9441f68a26e7a4984c565e24a8924a47525abc5c849123f44254aad6288ed145d8a29f55b099ecbd92f1))
(br 139
(br 88
(packet 7 6 9 0x65a947e9969b20e8714e113498391f2bdfa21d9663107578ad232fd2d4852f9491961fa893395b6966a4c4256a26c5a65f15568cd4541da5dfa19a24caf1126ba4c560e2bc4c50a5364e4c424ccf4766a1d975320e65865bdcc632d2623ea514acb27a43e631184866cc421e630717bb1a1f1108549824ccf3343b2e2a47d11425fab9)
(packet 8 7 12 0x40b055abb1ee8f83f9ccbb228196f75c8bd4a97176455fa304ad22a1fd5b534084565f7d789152b47bb2c0ff498abf5729b11a1315ca6c4bd04ce15ef18384b8f76592ce62943dcd6970d641d8aaf1722047e86744996b98aa6ea6870f12e5550f7a2aaacb4b85cc445c90ecb98866a8b4944416ba2d25fb1d29e53d53b490915af10ad78ae68b2f8a8af262f10a4d15318aae60e9317225d965160232cb187f25eae638f8fd12e1fab949b2c96c1e3a2631f097b5cf455e125249ea8b098f87e931a2d25eeb92624c63ef19794d4c484a8b3d1197e89998c7c3dd0e0bb23efd26296924de1fa932fae42c3797b9cd2ecb1fa99c1ea6c9))
(br 73
(br 151
(br 88
(packet 8 7 11 0x25ccb0c556b348499a8715a22a5b6433f4bb5c4c59a26c98d15fa10b31464428cd35d5b298a8428ad66d5c3f66221e2a4b9355253166d4c4393145d1612810439f442cc4568abcf46bc7d0a49848ad1ee41cfe8512ea38429f6628b12a4257a35d21569262a21c4c69e971361ad0f4712a4c50a4c68a8b14f5150a10b31516f65f7e88714e17d2f1f19625d761129933cc49089756b5d9ab92625363e11537a948a9169292e9e32c445fab94250e265aec7)
(packet 8 9 9 0x1191298e894c768af113f5693f16a56d263a4651123aa6c7d72fd1e21fc529f572474f131c2254ab94c825daef108f9fc7d4bae55b2113d1af295686bcf6b61975d15747cf46292929ec556a7b69528b52c635d5788cf6630919aa289fc75e21366bab425cabcc63eb97e83c51ef71961ae3356a5c33887529574bd6c6b8b1c7d9b31848b91728488194b3433884a256a450cb4395a12eb905998a1e0e4254f0ad948b978d15ee2b4fd6b8ce2abd))
(packet 8 8 12 0x11541c26e2a2be0f530ce19d36236c22244c9498ec55facd25211d57a3e0f2510e28afd1fa424ea6d47890ae60e494fd14a98b2c99c1c2a6622be0e45a98cb1e2568f11e33f47996a514e57c1e3ac918e16942c2436c9c4788857b1c63866d55315cc55fa24ad72bc848b956a96ae49c93a2c4390915a47c26cc512b966bf525338989fc37b1c2e4cd9899c4c4fe254cd33a6c33c9c31e4207d63a96aa3f419d8e8b11533b3662876588507ea2d733124aa2abe0eb1))
(packet 7 8 10 0x7bad4a70cb5a98a7d036a3d8a3d5eea91e22d425cceb90b233a3cc50a526cce7f8a844a6c1128f8a9f5eebd0852f69fca6222fd96334b513644572fd12e4c4444ce977e9970919a25c9b0ce84c45022f47d147a799c4c899444cf315cc56a621214a6b14a8ba3c441093ea562a1ee8b52b2d8eb1)))))
(br 93
(br 73
(br 103
(packet 8 7 13 0x852c707348afc1e3a2bf0746bfc9b0576533f8e9632c6ff839073fc9b65bc458e0e0755a8ad2dd5cabac7075c8ad1564b54d12ecb0a1d360f115a8559a55ab9938c70798eadd3614255a5494956b727e0d349b091d4fe52ad6bc541bd5a0dead47a627a8ad24af512fa3890b2ec7314d94515a9108d2b68683ae64e07b2532f8a92f90ab5aef724e49d723dd3619615b6947c9c568b750a44638c72de7e09eb70de8fa3a6c4fd5a0a1b2cfebed7928d70cb5ad94afa7e220b627adc15a3cda51e41bdc5bb1ca486723e7e1215699ebe292ad4bb5e5f09)
(br 85
(packet 7 7 10 0x41d2af10d25c8474daaf3160f150d72f86b97d160bed741d5e22d8afd01b563278a92727eff838b11218a97dae11622c8b9fe333e94c7fc1d2ead02dc462a11d8aae4af1153e91e2e21258e2e5b06d8ad5c368456c7172dbf5ae49ca3abc2d67e8a91e0e8f0c77e87fbf42d52f094682251afd2ae292afb1c549fc263ab7)
(br 91
(packet 8 7 13 0x22a4dcc41322dd5cf258dfb1d1fa58c3c8329e563698ab34b982dc56c60e6b59fc241859a55c98bdd73112232f72fa0d3645c8f9093ea5c17dee83578466e64bec67abdc4bc5fb1ae69b2121157bdacb64542d8bef741abd1e23b15121a6a0f7339d145795f4be7e16257d14978d726d3f2dcc51d8a85f1069b2ae106b1a3abdee4bc5cd074728f3325e26d923242bcf65b4786ba3b5f39cfe132918320f63af86708d419732e72f57cb66d4db1c23e57abf4d08fa269a97b186bd7ca091b4d12f2f9f85d69b5f15f238794bd8c0e7732384a6e6473d8309f4244b2a9a7db191d2f3f6384582169b4111731afccc8e8af4188383d8dfa25f632673124257c90dccf64a6220b7732c73d97cfe12ff)
(br 88
(br 127
(packet 6 8 9 0x4944beb649cd712f2f9f93f222970d210cfb0763c8425d5a1ee4a10a692425a99c9f9ecb182499d5358c869788c2449c0cf0944a5eb642432e12c714754e4e51e6667988b2d1e0efd)
(packet 8 8 11 0xbf31037a3d3657c5484844abdfa9712ef71722f8cd428bf658fd08211cf72f96c8adcd1f270976696915e977e87ea5e123f450c462a25c2fd969b0cd7eabe8a4f493d355f111a6c54578cb41c8a8de43c3d14112af7e81e536a18ad851e06342bf4d70ce0a6fd4bb357317083ab62a12e515ef7b7e96320cb1a5caba7ea2ac6f7668791bc3782196e2a8f11e8484796a0de8f33d8e2b170424a6a8b15b996d1ef74d8948b988c544fe5213f2da3d8f0915a2547d6387b9bc2155a975cc85af2f11e19c61e62f75c9091254799c4f9724943347bdd363dc851ee8f21220e5f3eafc83909145a6c551e4757818f119fc242e43cc469b152860deb90dec7b9c85ae3f48a8fd64d4cb0a2a494fd378a6c55068f08b7e845b2c378cb2fa157eb90a6212fd37b1e4f47))
(packet 8 8 14 0x1ae35ccefd037a6ccf0922246509445fe11ed71aef71ae4f5ef6397cfc25a997892713e2d543118483dc2449dfe4ccb647c4d9af2fb199dfb3111d7e8b0c9c525fa88a7e2e4245785f47c9c21311b1a8e4748eabc0d5facdab8af08c96d1ecd9399c32e120cd47bf4b62929fb9bdea611f5728af70a2a3c489bdee1fc10a4307cb68f33a6cb48a194b5e5f1509f3d4be4ccfd7f8f13fc92a0d5f0721219caf19a264fd6bcbd022c72f0670f22b4fa538babde24fc2bccefd13d2b6122c7099fcbc999fb077fa5c32c57ad2fd4b88cd35ee11e938f6c72a649dfaf70474797e474be3c51d57c1e8e2bc25e4f5b0af938976587ea251e692122af4925c2bd2f4d41dfb1d1e27e8f1838cb4ba7e2e41c3f52e47c4f56b317bae463a6e5ec9)))))
(br 65
(br 85
(packet 8 7 13 0xfd05fa3851d43bad5c5b94356cfd432107ec562e5bd8c8788fb1992304839198a9928f5e87ed1ca9c5543270cf0ad15a8f50860a3d7a91938a1b0460adce7092224269641c1ee230916e2cb073e87d88c867e31c444fd93a3c19f099fadec6ff07322d6e19e8f30417c92d1e965deaf07788c1848a99ce1e20e84a3c14f5334b064ef522a454bd6088f8b93f3f48a94b30d1c4762a4768f438391121e888f49ec744fd4306f473dc256eaf)
(br 103
(packet 7 6 10 0x18f072dc4a62aad1ee17490bdc6083d87b2edde0ef150bd42b5225ac8c9ef451223062a16548c961353478ad15b070a1446128f63c9c284d28088b93358e0e28e6765a85e224ea127aa397f2515a5a893ac6ad34c4612ff08d609090c784cbc1fa855a42440a5c849e2f7659151113e92fa2c244bbfc2fb1d6e9b)
(br 91
(packet 8 8 13 0x1faaf23a25f638ab3405d48d0cf70912e12ebd4884bb34be0fa44af44c6aacb285362c40bf475898c588d76b21e0f8a1a39ed5e14758a3a4f62a5f08aac6d62325f47465dacf6af478b1931c78892b68e8d39d148792f8490915ecd9092143e0e3d50f1823dc24234e7219f820e8aac4c648416e2a2454584a044247bbd4a63dcb68f3dabe8616347057dae1e8498416c734da3667291476587a91b990ce1bd9688cbec60a2a3542484bef511acd1012fa6c6632cf5080d8e426104699c5f6583097c669bb58cd13f7addcf6c7109bb87b335010a12423d4f4f7099f8970c2c7088a5e133db1895424b18afbf931afbf666ff)
(packet 7 8 11 0x58b3443d7a3d64eb59154bc8adaec63d49b2120d2f560893c25638aaf43dce64d8cb98b26a6197533c432d3657ac4c71724a7e9964cc88857d35fa5313193b2c7ec1cc65345792183dcc3c6eb3f18e4860e41dfb333d884cfc51e12486e618f219f8bfc1c7e857c857f83d1e667b58884cfc3384b88932d4309988f1142fd8398d7aff))))
(br 57
(br 85
(packet 8 7 11 0x1f4c70fd0c14fc56af172128a860c245dc9e45d82fd7fadc3d6968784256e89212c19e87ea12c18f96326357222b1d351d1825251d40899182568b9839a66b778a84755a534b9c858361149458ad2bc98b045695e4c58249b08d7475e249cbb9758ec862b57a3d0c0bf2d7e81bdae47d5efd448bca872715efd8a92d475435682b488d34a74311a2bca63d5155383708b1593d5d82222f52bc6b8fd8ac3c2b4c17884b69ad77e8a78ad5cf753)
(packet 8 8 13 0x6f0ce42622525311366f028ad613118a85912a254ce5d0674d9ea0f7a1906126f60d4c608f105ac26221fd83532e88f11da4c55250c17ad0c1457ed6d122137d8a8286f2b4bd45e6ae92d646b8fd848f1425eb7d60d4cdf170cb378a70a199b04cb319270fd2227ea861331061228a2d2ca294ba39be2e4d602c1a9bfc4c63a19623b497ea26a629c4d84b5e31d4c996891e307318cb0fd479975307f2be4e15efd8398c7e8fd888c73f45fe4307999edfe109889fa7b9ec405e21fab93c68e15f4d15efd7fc1d3ec9147a29092bf634687ad0c94d7e1e30e5068f4b29a7fd7c839fe28b170cf5fc7d8c663f4cd1faff137631123f5fe4520e09ba28cd124567b1d0a12fe9b42922a38608be61e674b7fa7cc62bc64aaf5f2960fd50d94a6c7ebeff0456ae6f9488491d2d25096e2b29afd0cf6b7))
(br 49
(br 169
(packet 8 8 12 0x2aed7112264fe4452e224425969b15e4450a97408a715e112fd4b8a72bd325332d9317032d43099882868b47405822678749c78c052e32c3d9970922e1ed2efd64bfc456ae0f2c17b87d0fa5f14e9b3788ebf4cb6486f1fa65b257252c4253360a9c0ecce970674490160c9c7e9093f4f61fb2765b25fe9f13626cb635c47ec72f849572132721278a7caba6d9612e65ae44bc2455dae7f846a67091177f9aef13fa842851a55dae204894ba6c4d85fc5d729f60b3c7a92e21f2d0b946b064e056bc4fdabb5c448f23f51a08a9114e7f568a728e2b62b5760c9c7e0af8ac444f86d03495512979695efd12ead0be50d113d64e1e55ec129827cd6af24a29aaf7e88987b5cf6ab)
(packet 8 7 12 0xb70975bc245899f2721e32e2eaf0cf045a849767c56ae01f509ec239ee9757ca48b855daea167bc427e4e25cd625c9f1d85aa2c7e87ea152e3c4b13ac5d92122ad24e08d60c9d7e9f182568c145a5d9eb916e10988c562e43c1fb078ed1c454c14fc5d5e25c8ac5d0f16e2b4fd056dd64315a3d5dae3f41b55f61037a44da8387f679114bab412e69568a1222b946b064eab0fd649e222426c9fa3ae4172857eb262e49d090be25d3613eb993b049389f5fc1d9e23b1716a9103f4710955d361ac0d6973dda55f295b84badc28f09406be2d727183475fc948b9492be9a2bea15e91d292a0c5d6efd149536fe292fd8b83f50a3f6caa1242af5f98728f21a5c1dff33))
(br 153
(packet 7 9 11 0xf11faaf1fa12f2183ac4afa1e2bc83907a5bfd2e4550719693d1c838bda5bfc6611fa59074bbfcf61e3311e3151934d30460c943fe2e1fe2d97cce32464c9c9891722f9362bfd2efda9a7c9889f78a8e23d8e24ecb066205574dcb52ecf12e32d362445b1fa9b2d61136b3dabd1e0c947c94cb0f6212c947abe5212ecb11d65a6d8e52498a4b0909f4b897b58849094b9f4f6af11211dcba5c7b7ec7dfeb7)
(packet 8 8 13 0x2f443d1eb70f54fc9c456c69389712f276789fa1e8f5bdac0b147bd64e3244b9118a993274f84bc9d9f5305b3f54e22a84a3d2158856a5d9e03cc54b613f2dc26528f5b89712e55ca29ea16c2dc267e87dad1eb7579ec4262e4948795364a8e6908ad4d231f2d2182995cc441826f08e8fa9bd64e046addea34a2c4885a8f2975688925a974c9bc54e1e4b4569fa8ad1c568bd12245ab62a243477eddeae42446b3e7e7b08aaf48a2124462b172d8f111198c25ea8f6b8349f45b8fd3053e6b1099f91508f27a3a2c2ef178aa7e0eb15938b722abd1a61e24e69212b70d220e9128efd3e9763a8f089138a2af61e11143d3e97a98f522b1da39ed5eab))))))
(br 73
(br 99
(packet 8 7 13 0x23f01b1c84516530907ba2a6fc197b43822d4b2114b09b18cd090a2d4a6f19a1ee6f5299c909ee3392c418670def75286d334f70ceb9a2e2a8711727a38a7a3f0923e84a0f6317e41d07277fac4808978f89b22a909cd53968a554e1205914e627fc7ec6ab2661cd564cd0619c4cd7233447a34e6a90f223e999e5729b26641cc4f603ec85ee473fe0e25e235098fd8c2034d96ad7334b91d2334704fa78ee2ab7)
(br 123
(packet 8 7 11 0x11f6496984ab45b8b14d8b77a94a2343f821c9e8625e62cf5caa42144bd0d0e29b271438ba6e977a90910997b2450843cbcfa485eacf7891719f370f52f87d6788d33841cbc9f630f51452fa965e4d90d1e12f5304393c8b3784292134d8c8b4bcbc8a834c54fa0faa4c5497c868609ebf0693e9169798b3d72b50e647819e2f434b949097a999e2a11f1522b37137b185a90d1e454fe23c47c568e8358873267291065691922e2c5133142d144d8734bae56ecd)
(packet 8 8 10 0x1633733417f5708784cdd6acf1e245458cc48ecdcf15a88766d1c678b9a394766866adc4c56f293c6be0fab704559b555b9cc589422c59a879ba2c5c8b90730ceb98e873a9c256a22a43c5c282fd3c8a1a6f5f96add9a53443b3de2970298ad3397519cbeb91612484fc555b09a981066758bfcb915a25c4baad72f154847d56b908b07f3499d62ff0a9d8d9e12e25e3acf45bc42873d8b96550dfe1b49bccc99a5c2ae2a73a9c256a09f8a9332a7174baf41724c4f3478a8ff45ac59b27)))
(br 153
(br 103
(packet 7 7 10 0x9ba3c12f5393d5c2329f52898a5c4a55ab290d724dc1029b3d8830a54da5ea75784b049882951a43478ad286ca15a23c9752a0ea64645fac4425433709741d4c53425cdca6d4d068f0a7a5eca29ae56a11f292122128fbccdc9b94d52f707ba6d42234469155e9fd3e4756a26cac846cded621245cde3a43548b505ab251653153ab8afa369b2d0accde9a3248db590d2ef1)
(packet 8 9 11 0x3dc535eeaf2a654cc1296f7145a096da9a5d12bd19a2e49b947a9a0d5eb115f5795b19c2e57a972bc96131a6b34116cd2bd62fd1077e8a4ae62b371153fbc68e1e2c920e58b3421de2c120e84abc17a898fa5c5081f502b1579151155ebc4fe83a9a7c31d362a59a47ca2d1cf641c4f94531e3b151725ac12e63474683f633473dbdcea05f4b85f66a0412f095c8cd07925d9ab998a3e5304bd6c96252cd23b1faf84b28af7a39cd12083d566f6b14d5798f5f0af0facd4093757d8e8309b4584b578b92bcc7299311319494d41e8a837bd1d62b7))
(br 161
(packet 8 9 13 0x117271277f9567f05596303333a2d6b2778b3c4b8c122ab525d0e23c3264e16ab147a1e2e03f2904b5a82d92d6211c4bad4c28f5b9210d29712e9484ba3d6aa567bdc609fe47427e2ac1678ab33c3fd3ecd1568a856c559ec13f91f87852b3cb708745d6222d6e21c2344690d9ea560819a6799d0ea1172324da1630941a956a8f7b83354a2ae2b1f055973159387ed3443c84c5d1e11d57158fac4608ab8a9fc09e8f5883d81f3084254acd58a3d6ef75798c2d64e0ab57c5455c9d0f8f82ae2b270af8490f10e975e94b0369fa7557a1c9394b8ba5d5633425abd0f5bc7d1220327050c54585e31f9392eab3f88f28a609614ba1c5c8a1a289ec24a9a9b24a09152aecda3addee73)
(br 169
(packet 8 8 12 0x2c40cd50c5562af10749d0109778c553e08ac1c8ac9cbe3d52722aafa3d2d567f08f8489f60815a5b4396b0910208f8aa9582455e3274bb3c0b5334b6b125d0e1422d52e16ab147a1e2e0da8f05f14a1bd0a6716d1eb50875a9270815a91d4a9767bdc33d1e33d560ad55c54173358a91522b09a5b3d8208fd2e028a9629f668a50fe16c7f5886706d67a9582058697276799c19e33d06875096d6a8f7b8a39077ea122ac94d1cae91755c7e2ab114d2931558bdd5e63063a4eab8f89715f4710e55d5608ba5cb1a1ceaab5784c95f792ae4f1f44893c04306020695c91184c9c848c12230956b1caf8aaacfe23c669614ba1c1428757b25ee73)
(packet 8 8 12 0x8916e8b1150f17f9ec405e2aba582be2ab16387fac40713a942af55c564e4311578823d6aaf22b27558486030749dfe7f23a05baba3c55d2e1227c52a2d82cf22e18eb15b8f167947304a08b59784312d62a504be12b552b3c588b18b88b5b821897c256aa567de51e18452e4f1720eb70434785650f095ab3d42f7093c05fe05b47ad45a85b0a547ad4c75892c5151e0cd8392d8eb77b8566ee27b779b93d7f847c241a6122b269b5cdd8229a4f6d69778c9c2b44b92f84a95824240fb2f4bbc40972f84a3d6af7678c70ab93863c7c31e3f2123e47d572780bfce763))))))))
(br 153
(br 101
(br 103
(br 120
(packet 7 6 11 0x64c8498849aec4aa7e2a2ec2ed1a9f054ec6a398c95ea05eafd469f61c1c5d8c94b89312d7ea5e50eb2176fd98a5d722ec25d3e2ec9797af6131f0c12f54620e8e07d3aa7aa9648b908da6c944ba1253433b0d835712b151065650951821cbd2ebd4fc9c566c6534a1d64a3a2cb22b24f52549ad6124f41c6ae4ddfb592b32d1255ac263f1d)
(br 123
(packet 7 7 11 0x4941ce2f310295828fae9fb1914a49d6228c948aec66a6a5609272928ca3d6a830b8a5d824642858224d532915226f43519cd864dca2937b19f492a5221c42a8d02a18489b1362420fe59aca4d1aa9059acad445cfa48686975cab40ea978491949d1e098a1ca69709e242699b92f0b2449a52e935c8651633114d9b87b126a5479651275339c2552c9)
(br 126
(packet 8 7 12 0x5a91713f275d883518bd07564ad52f0912e25eae474618c332c262e30c51cc4418a32d4a5aa4bb0993a3c5695203cd655a24f59609cc4d8a5a3aa361a3e322a4a9a6e622dc23a73b395f10e39d9e5a9712e16c5ea5d1e61849aa49b08934a8c2a63a9739c5e1345121116a91594bcc53609ead23a1cd6b21a5c29ab58e81d63a974dc5c09739c74bcd3555a9c9e13370814b845c9c40a5c4b9951a2427f2ce4266a975685ba5c44a3422d269f08d3f87b121b39a424a4c1cd1ab74bab55223284d4c9b8931a48d4bab41c9590779baa4449093ea5d271d5a91713e2348b27d7e1952f272a608b338cd1a1525fc1cf67306126d7e4ba4d76b9)
(packet 8 8 12 0x4a494cc40394aafe8e21493a5d26b90a55c896ae66228a26b4583dfc0759392f43d4d4b5502e6ab2728d1e3230c4c506a50aaa3d4a30c5ca1c61a955b2794b041464564f4d116c35285c84b99c47c567a2048a9965aa524a47af53e1467307f43a843a8b94bc960cc8752a5d5a01d4b29339d5c47d2628d02691465ccbc0fe33ae429b27a99cd260ff2f0b6b147824e73127398ceaf5310e47ec72f4bb244de4e14da9c9d4a116a50fa4dcea935c82b66f5926ea9cf423f599bc948ba3f4d39c756a57c5c9369716797aa625d1e1dd7208f3ad4ce71709329675a6a520bd39c9492a2b4da9c9d7709))))
(br 97
(br 120
(packet 6 6 9 0x11d25b0719a60a1e17b5521e555473583c045c8935487f10f3f8339433749a8d7a09921e4e7f2dc08e7f9b90922ca151a4d5b1513d5689b8c184ab64a17f0119241cc5d3602a99088b16eafc961ef7)
(br 92
(packet 6 7 8 0x22f0f0ad15a872e926790938a849a7c83a2a2ec3cf2fd12615a52d1a11aa55fc041ce2e5b8ff0f7baa47b8f7af8478fe9587843d5243ab4ba09f54c0443bdd1ac1)
(br 71
(packet 6 6 11 0x21f1502ec752a474b152887c55faaf16e4249f2be2e29445a7e960e629a499cc96a11169f9b8af04745a95061153fcdc41adca2d7ca1c5e1ecd0a5cd445e6b0f4490f11b3512735a9602c1)
(packet 8 8 12 0x14a8cc54224fe43d6212651d562a306b210e3faa715a4857ac51f8cb34a087b1828747e32f7155668a2bdd8254d438a857c748e917b8d0c28f029396b09351c5e2b5515e1125b438498c943dacff1fa6c242b62a15f4321ea9153077b82dd5b1516f070a30c28b56a959a50d3720256a1d83290b3adc57cde3e2e3094841534390b2421f098fa334524a486862a4cd988a92943b87752ab583297b860a3451935608af1dc809934d52bdc1468723aaf0c97b9de8656cc919a8ac069a89056b35ee1eea35fa4c8a927378b901294418529431557c2449bf424e6e1dcad4048fabe2e26b1583b34af907ac9072e830abd4a20f374985fa94c117ea32a602212a5284263578ca52a964bdea673))))
(br 91
(br 73
(packet 7 6 12 0x106c70f13c906bb0ce4dd8f1d22a8e8f710cad95b97cb63e51c98bdc1cc56bdc1198e9ce3efd46a5d524748ea358eb90e65a87320d76324afc7cf60c729b3d8fd7c2ed6317989178a8aba9b1f1578ec5c60ec72f22e2d4e6434bc2455cc7af87358c2f90c5669a4050e4047898b5c97e5f2d4b839886849452137102269b1f39c765a978b9090a2d0e2e101a2a5e3f4d17f8c8c741cc5eecd)
(br 181
(packet 8 7 11 0x18e8fa5c15acd458f74b9013dd8e871125a88d1e284a05762ee8e25c7d12f1f2c66e1d43a8f24baed8e9b28a58a6e1ac7b88984895589f5722430711584ad58eaf07ec3d360ce45a6e3a18f0f12e17c4b92e0f63668bb058cc5370f848a69fa8ad148aa6f1d24a2531d2d3478ac3c639375881c61f292cf4121e1f62ab1a2c1d5e8326e87847b1d060d6cd08f66835a3572f74b880bdc668757ba5cbe23e9523453612f70b18487ba0285a288ea2498a3a7578ad48a9160bf1f4b812eb92fc7c8790f80a3deecd10f3dceac74d8a2b3431dee83d64668cd143a2ab5ef6522aac9190a92e4eb15a2d048089b86b47972898ac7443e6e43d063250f84883c6447907535031707e91f0f3d86511e892e4eb15a29372530f8eac55e43)
(br 61
(packet 7 6 10 0x49457ac457aec4b8c74d8c7578f10fd57a24bb39c7c43e5a424a1a4acd19b319484ba6c848ad669cde24c498c9447e034d63bdc1cd9a5d8bb1633757852b34bb0e66387366d3c63a6c58a3a29907a2abe1e464528c754cc420f4587907252c2cc632cd7bd1c0836392f4f6684bc746392f098f9190874b86392f6956c25ef2f)
(br 37
(packet 8 7 15 0x335633714116a66ac66212b438a8af15e830afa09ce0f0f12e02035ba6a352ecd21e1d52e9b0ea8eabc861d4a511e43d1256d4d4b88aa254d52c743dd4a2a43c9129766a34e6334af28eadc566e45456d12132cd2be870f0afa69417b94311dadbf410166a36de3f4f7add3512975cc5c0b157a0c5161e97a18549cc7b88eae65a9728a8ed0eb616d449414bd1458e3ef10e62c573750a0bdce74307bd3c7bd0c4f25988224e6bb097639314754139c7c9891fa0841b1d62f7a6d7c20cbb31ebe4f478d148a915669e45cbdc3363e10e6b63884bdc78a25072d08ac24ea2154a1942c8b616d1a756690d2f2f)
(packet 8 8 11 0x12f22e22d7e2342fcbd2e9b23e2190727c0fa894fa5c4ab1d5e12e6399d36531ee3dd3618f4f2942ed0263a6e122a49b2c49f21e7709b5d947119369295490dee45a359a5149f1458bac55e831014b8cd4188b0b5528458c77ba347766a0e9e087aa512b9044bdd064c576cd0b544823552895c91723e41a24bb66d04e62029711a23c735dc5c18e39a366223446a5cb1568972f20e75fa6b3602f74d94d0cb3710922acd44ae429a81a2d042e68e0c7a6d7e121731529a81a2ac55e33)))))
(br 79
(packet 8 8 12 0x109304668a3b044565e0cf1fa9b4d1222b37017ea72733b4d261824b06769a4c454f249819d272769d4d768f0794983ea8c47c8fcd51206b3cbf5269722a4988392697a993711521c3e8e7f66ae426582183354b90720f5323a60cbca98b9a3c54fe25c84cbcb1d1d762635725a9792fb1a5c8a8fd21242cbd2f2717e1f52f0749bc4295a60fad349d2e0ced31faaf4492d514838896991d15a4757b2f4bbc60243c87bc447a1426da69087b14d5c936124947a9368978a541e51247c9b78af576c9045ca330d354a1fc20d5ea5107b18830ee4b57d1d9a54c5da2420ea615a850a31fd4da6a507b849198389b0f70998bf40f3171a60fcf353b4917a48929a61a6af22ea3528f75384b3502212a31ea22f09499151273bc26a6bb0795d832a954645b351e4548a89398af44aabc42449bf52abb0259fe8e24e4749b3572b1)
(br 73
(br 88
(packet 8 7 10 0x18f257ba94848775d8a1495ee41d8e831095d9074550963afc11e4e41cfe09ea9b250e12593c758ed30cd808b969945172d30ee23ccebb4d8d3262cd080a15a61dd76bf23e4e10667334648ce32572d30cd56a8d0f1718e26cb97e854946fd31c639275db34f226efd08aae57610f1563c9d1619c33a1c21c2f62b675cc1c536f249420d9b15aa85cd342eceecd98c9da6465430a7a86b990d34549730729a34c2f98e851fa63aa4cd41cc5ef47)
(packet 8 7 12 0x10b27172f71fa3dcfd8cd4d1d0b53997626da61cc4256ab94b94d28af712e93bf423d4a1cd2f09348970734bc24d38ec5c25d76215ee17307047e5a852b5729704f5ca1c4384a49ea593a3da624f4d1eb07058e9a855a91f27b2707793ae48756a5de32f0bb3397e495a67b8bb0fe51cdc3f946bf07f15a675ca4ad38387b82b50ab969d9c4b8a1ae602cd1764b439c252e9883e90947dac4c973418ac744b8acc266e12f094568a3f53710166ae6824545262afd11569c1c212775c81e6b6fd39a5ea6451727b8b97e8bb4c480a5d9a8d8b8bb3dc839075da0c8499a40546bf23a173073f91e10a56d1ec943b4c66a123dcb190f092124269294899b4b3502404568ad06b64a165ad3335724747a8474faad5cd8c4262a8726a20cc9428b94255b2778a5e5ebd))
(packet 8 7 12 0x17e404f70f17bb252f4f081324fe638a10cd4bc046691eb17ba6c448a0b355380898bdd0915b7bbf5920579af16d31a6a30ad84864c255f370a529a7ea0d5e10a6b26c16a835293681699311fb5522a66c043354aad51d14324556127ea0d5e15e6b20e20d4a4da05a6224454be66a94465fb4751d4d6212ead19a146cd2a8a36089712ea37bc046698e52c20f29668b6ad5188f11eb521249deea322ac7418cd23315051b368e8369ac41d55a17a5c91ef717af15a81ae12b92d4b169b265e87))))))
(br 93
(br 127
(br 146
(packet 8 7 11 0x41d6929b313f49494d839314a4a6c1eae3134d4a54229c8f16da38bde1d69a6c1dea4c63ef1101b6957594c9aa867b268e2deb1e244c98b6918b33eae98b269b212aa2de9a30d825e81ed26b724f530c1908bd98d1c33e4e5c68e2aa8b5b850b35834db28a995fb5d363f09262539a634c4cb34539a418f8b9fcbc3f66226d1a142672fd9f479093153447a9cb7147908c5ade9a7b16e0a12b4d2672fe8ecf848fd15566ac43f5425882fd9a85a6d8ca69e27ecc60f49)
(br 131
(packet 8 7 12 0x224adde4a4d043068ea68b7a09691697ad6c69d266af10b9a085154379948c3ab9451454bca57a53480a829917a14550b1ef329aa94b9880bb7142d555b067db4bb7919a11cbd172fd0bf7e9cd0b630cd6395519e61ab50b4da4c544894d4a58a4a4a0de5424044898a93282a1ab84fd9a316db35313417a9472cb4d9888d15ead057b0d5a6907d4295ab102c55e3bab86d28ecd7a8cd1a658d5c58bd6d29918614e588ed1a34e8f2910a28485a68a114249d5e857eb26aa0baa6a342867ecd0750d36341ab4234578a1419a6cd4c8a156ac44695a698a0d5d5f4b1833faeac0849ac45894db6da4ba8b1b1a34468754bcfeaa51c46dd53f98a169321)
(br 126
(packet 8 7 12 0x15b2c6b5979abc54b2a2f092aa61c5b99b5fbc8b2de68a5e4a5a4f4d9e897d5449eca33cb7448939f58a10a4699c648d3cc98a3baad36431f21222b45bc8671a65b2c4608c1282a9976f31528e6269b21ab89e9452d52e53861b05095bd7c16e4f5316b52e4e5394b5b8d3304a962d363f310c3ad909b795b2b72f5b8892ab4110b4dab8cfa39411224d4214a77f4fa5c2a50a6299c152cf33d1e2a2624c6965d29a0a67bb5a96a72dc15725f6b54c7aaddfd120ce3b0cdbf8c5334fa53053489ad3e978f85b89c4fa5cb192f5b0ba99c25e3ecda9852d1e7315217f39d4d4251618974f56f1515215a7530c5696e8d84b3e2f49)
(packet 8 7 12 0x5ecd48a8c390d54556425e4bc9735ba0c7c22ef12f3155ecc44a91a8f9171eb310abc8410a9f26eaf17988939fc35a9c849ee3e5d61949262426922b6aacc542f108f4c6ae50a131d057b26aa1e357988c518b5ba4c84adad21798e98b579e8aea5e93150e6648406f31d2f3092634b2e95b27b1510919921426965d44c7d6f4d27e2df160b72ec850a4557a5a4176ab210c54ba4c5562abdad82f6131d2d22c741429634045bc257b159e8c70899fb344b8834fd86ad1094481629346a5e7eb7a48a7109a690929aaaae62a2dd834b2b6d305f4991d293092988d6685c9099ec542c6535b9412eb49abd6d22514add0549bda5e3f2f))))
(br 97
(br 135
(packet 7 6 9 0x12d11f1f0b7a4c5411f60d654e1e25b5bcc411e23cf75f538b58f5afcfd8e3c43db256f25046bc56e5943063f8723e969e2b7af84d69315078975eac18bd0c638a2d2463d651e2b21072957d94a2d256f07)
(br 131
(packet 6 7 9 0xc725ec91e20ad49b3e2a0aca852f2eb1e436b18e568a4a84ba292c75b8f5183358be6c7a9e24fc2ea151e0bab1a3e5e2ae7715a53bc62ed3)
(br 139
(packet 8 9 12 0x29c8fcd49895b2b75f8fadc4c5498a8890bd0b78fa3546c184d0c236b68a8a4d0c848b760d56965244699c46add06fd0fd32696305150a1338c939bf506534a18e6830f56099e16f1f21343a691f0d21851a45325fa33c3bb0496d34c94f9490c133d0c96d35134ba2a3c4251225a55d1e8d6088925b1519efd12d5651ac1a5823536c10d63fcbda6b917a2f5820bd9ab06b62dc2ae5d4d8c1282c5ab72d5bd366256d0915b84cbc1f65a58e2afda484c54e3d6b65b2121529a99c84dfca0a6b57cda0c67a12141bcd649ad5ca08a19abd582524f544d2e86f1)
(packet 7 8 11 0x1355395b5bd7ca58a72ceadadebe1fa30536d30c984a9ea68f0cf7e8850c1978c17ed9c848ad9785d2b5827553ae40f34d2e846adcd629a0f74d4aadc8e24a97a2b2da5b1cac8fd18fa5b048fcd4b38989838f47a0c4ead8d356ed61a62862a55494d0e96272524a5a75b978566874b047568a13390947929a1a0d9f27))))
(br 91
(packet 8 8 13 0x25e4b4af96ce64c48ad0c0ada66b34378a5ec71f11e6384198e6312e12ef1a192d2211a1428da688367c5c4c68e474236934d19e52559a191fa6d162f8b39c244bd2e4565a3c4a2cbe3e564a196c4c58227d752868fb068b17041eb30f228c130e5261e79055ef2c1228c12dbc62f8b39897a5c978ef0718217b4bc7e2b4524227d2d1124b52f098b93123a978c12fa5e3ef1b1b3420c9744844af42da4d1e14d84bf4e62f45ed54448236c74d84d2418cb60b699212b51263ba920e64d2ae3596a369b317894b2b75f0ce23d2efd0894b89747cbc98a12103098a846cc69618ca108531ad52ec728a90830683572d8c12d73125f09a5844a3afd2c68e94984cbd2ef18f8a4d6d475ac306d6f11932587a6c64a0e11db5c3c4f8ef1727a505474f62afd15f8fd348c919102526d315b5827d23158bc1e8aaf)
(br 103
(packet 8 7 13 0x8388b49ae43f48f9eac18b88522f4b22e4fbd60e4c4212ad1ea236129f6091d08f85ba4d2d1f097ec5c24eca13ef17ac1f16731318f90709f095acc7d8229a9f24a46a0e0ef17a8398734fb0411a9f60a5c97897a1c7c788f521493908938ac1d722ce28c4bab58e5305d8fa2a20d671068f47dfa5165f1784d8c11f2f25f4b63847d9c8485b608b588fb392dfa894b878c740b68f292f12e8372e55b0921225a8fc265e2a678cc6aec1097479198e82728ca4a3ea9a0429ae43f8372d8bd4ba3e12fd8ba6c5360e45854cc45688160c642f58329131408c18f8ad49ae62a1833111f8cd144596398819d2e8b49847d9e3eb97e87323eb90a5a3e3e25c4d57a2f6ea8fb391f5cbf40e68fa38a6bd45a51f4b08f28d2262dea83a9c944953db2cbe1327)
(br 79
(packet 8 8 11 0x1493d483879669fa0cd449dea73509bafa4c66898a92cd83898c25fa212cd07b8492766c941ec3dcc612fda9a041098f9024ca5d9a1174bb360e102102af4aa5dfab90a3cc460c55fa20e21f07a392c839074285b7ea4c24c4996e2a49e4a49d317e889169565eb2560d4d1e2f3590617a9371711d4c91f27b0960cbca491f98bf428317b1c1de2bd13693898a3c47bc487a12789ee4a2147b03ba155e977e8fd10f0e7177abc60ec9)
(packet 8 8 12 0x11d23e7e99ab129247e3a4b44dad52e292674769a838334fd19c4d91fa9c25468912e1dc7ea14649eb271fa9b44ae56317131418af14557b4e0e25c4b8a2d262afd15f078b84bb346984a45ada52e856692984c9c3b833c562e9b9793115f0710925a84d6cac92e47e9b1d7ec5c2331f8ea1223c8e99d363f4849724ca5ca6c1e4f2f6487731c3b87766869ae4be9741c44877025d0d42976693d19a4f44bd0d13655cc9c4d919113097e851a268a14c8a99cc91dd1e0fd4bdec2bd0a25d9a19d217ea2573171157e9431fa31e422af29a1c5484819eae897ecc64e1fa3f4d3b1ae44668aaf83d1d6293))))))
(br 97
(br 77
(br 151
(packet 7 7 10 0x2ab4b18223cbf5197b69ae4448fe56cb1a8eaa213692135ba4bc48b94b519a615ac1112a314ed35c94b126d329623b5b699758f1f182305152ab5b3386096d4e202c11dcb74595b163556991529f010a7067909f4f68aa0c23f1d49b4d8eff14aa282869319292a2c7d8e45de247c53e42f124a596325363ec7b18c12a490bc429b4f90883639f4a294b63c7e02f7)
(br 126
(packet 6 6 11 0x11708ac5e1e47da7531318c94954e1e1eead1ee8d2a47ba8cd38f80fe9f34e3ec1293158bae4538a34562ef10b619c9217a5b60841aa45899cb7458b119cabc5da6ff)
(packet 8 7 13 0x10115a06750ab58f191a61fe6e3dc3dd9c7badd724b496c041fd4bacab58f1f0952b48d13133b4d722ab3178c5c679154f84858ecf5691523f2180bfc14b0178820298bde2ef16692114315093115498ccbb1f14b8fbdd8e202ff2aa50c5419a7f7a89698baba7e625087f47c5c5b91e0ba7929caac843f846a95ee2e48ab1cbb09568f75643fef2acab4cd1ee8d0ff4699ad380c7d834d26e19b37518ad27da6304b71121fd9b378794b0ac89fcdec76b908d3336125d0f553c3c678a5adc5690f5ba363e10ac1508932b36b1314c8ad1c9093aa037d1ea98842b054329afbdd8e15f7aa9c6096e27cd627e69252c15085b94b87d7e62f7788809dc34eae62ed6c7112698ad15ac754c243396e0b6a9663373f856c0477698c114283202d363bc5ff25)))
(br 69
(br 181
(br 178
(packet 7 7 12 0x14322b4120e29315a1ab478a5e454f15b8b17fd5444c3c49c9398e7fc869ac915a31d924c4a328aada4887a8dea33c64a1c33c90a932f2ebc41759e8f19eff19e58b1d4211cc732441d06b73fd5e631092c51e192b1292ad43d8e50c63a0f55679451ea33434d8749bc64f5522b1d9787f152cf19a83867325fa10ac7252cd56ac5fe09)
(packet 8 7 13 0x83b1c4060e6b1279b890a134d21ec19286399b591159bd360e4718ef725e494608a18acddfe143154860e49c49d9a8f12f106cf93b1c9b860a84a967a02ff2e893c9480b0441d7242b4c2de6e24f3747892c75017fb35124a4b9172639ac1731964c25ef5725e3f47e9fc336032f908fd2de2a11507130b35622a441c54bb551a61a61dd9a4758ab40ad3bb34c790824d5b698ac060e2525cc6490c05ee20e8f31c788f77e82ec568687252b787d2480858c1c4bd466088d3360f0190863bc63a47458a1e1ef5))
(packet 8 8 14 0x4dc7b22a0951f52715a6a4ab714faaa9b0726e4dcf629f551ea1eb0134d360e3b2922d37da797f2f27ea78a48f5a7c0434d4f80d360e12563bdebe45478a5b6918f6757c69abf1d12da78a7d354583d8e5e6b0c7092b1deeb7af8852ce33d0af116ec797a0c20e4eaa87ec64456870faf927129abd565e2cb432624bc60b3eaa55c63ad32f80c842be8650e9230450c8e1ad6eaf0b757a0c9b8cfaaa86af157fd2c3f478d0d0196a3234cf72978b1a62956593ca4405635f9ee17e9393bc423a6b2c67be3da6c79792f098bf460ab6e3571fa126ad25e2460e9ba86c61a707142cf15ab1aa8c729ad329a52e5f490cd4d60e18f4b97bd6032115a485295b8772fc7eb4eae2c4fd19a7ed5d427ac745686b20ed320ec717eb749860d5cc7129b885fe4c9bdeecb2750c55ff5b))
(br 61
(br 173
(packet 7 7 11 0x2e48f9e2f711f7b8bdaaec77f8ff1470197878bdc7bcbcff2dd2c8a9ee7f8143090ff8ac063ec1a682ddacff14690bde862d6c728a90bde0f3706725f015187ed4c2dc5bc05e3217bafc4063e47dee3feae0499ddff573ddfa46423d8ead1fe2ed542c44aaaa9323e7563c765e19afd10e978ad29aa97fc84478ff29e9380c560ed3)
(br 181
(packet 8 7 13 0x20ceed3125a4848562775bb1c3f5921933f628a1a9b098e87ed24aa880d5cc13bc9460cde422871d26e16f37ab8fd109a1ab6925d0435ba262aaf11524256cfd062fc3ba0c41b1c0bac741c542427741bf55e3fc2794597a4c7f92a22ac749867126470c778b254a126439242eb1d5240447a1c5559a5562a1fa6992bfd5e6b69c1c4049bd0d824547eae54621250cb6ff0770ef4329a8984cdd5e30464909202c1239ad8f1f20e63823d4e33512af1827ec7d0e41c41c5191c86b10c1b291f2e8af1823048e431725d43a9c4622403ef12d8334ba8f57a9d0623cf11e22e63e8705ca1cfe085a4c545cc7d12910ce3f8238cd43a2546478a4c7d72525e25da1c3c5f9498790f23307203259b92f2433714325788f123ec70c1b3925182296b31f638a4c85e30135856613254a42fca495b09928f590bc686f7)
(packet 7 7 11 0xf70f77e90f928f767d4c55d5eff053b1c5694ef780cbc6287bc7c2bdff5707898ef7afc941e58e23ec17bcbe022bc7e8c792b4d926b1a65794915f578a897aae4966e4bc669835763c65ee08f11e42529b3b047acc6bf2587a0c7b94523ef70b4bc5ef0faf8f7978a6c24ab86096f5757c55ff43)))
(br 53
(br 165
(packet 8 7 14 0x10952c5c50c55e131f8bd341ff578a9451fea2c5496a9b3116f098fb048f8a7dd62a4545645b9fe5b98c7d82fd14e9292f1faff8a8a325f255280731c9d490a94da1d5fa23ca9c7cff66a9d823f47ebfc3c64a4256ea51a63fc53b4dfa22eaf5bc543354a0479785d1fe4d4ec14187e8bd3391f3fb043c492c254ac505eaa727608af5b8b70662f4fec12bdff154fd5463892b4d121a663c954ac912d78896bc5463dcac88fb4a964a18f572b2bd1291e3155ec9c5e857d5e42ff07bd154a0f3792baa6c85fe18f2118f25acc7d8301)
(packet 7 8 10 0x16e4851f60c045b83c4b74fc05820baa7084bc62f1d11f5b9ee9f5196c3fdfa0cefd3f8b716ef17b8f710ab7668f71ef07034a4526fd20f2905f7eae409e4fc5e5a24452c7612215077bbc546bf0c7519fe29cffab8a7192f73fdfa3044664e5d23e24c8f3ad8c3dd4a47d4e7eb249398e122549d54f1d97866d547faab2111549846a4d5251c041e29990b260ed3))
(packet 8 8 12 0x97bdd8214ec15799c5ca1e97a8c7f9171ff57053d662ea31177bade9a55c5cadc78846a9c39cd55aa37e8a31ff1f0ff60d565f5b0b714978a9e1e28c5ba1c1e56e404ba1e28716e7336a9e2a2bc0bacd808f187a8d12078c3d0e4fa244f95e7f13e5788711f5c9fe9f448acc5c8abfcff930ff4f8ff2df6980878c04c5bdeb6770acc7c80c5d29398acc7d72135abc5de257dfea760d0c56a5a2dcff455fa3dc3f912224449750e424f7538fc7badd9a10962add5e164285ee3dd6e7309faaa8645dee2dc45e865d87bc58283)))))
(br 127
(packet 8 8 13 0x4b8c957829f5597840562bd83a5c33642a4abd0e25c4be4e1630117a90a5e0e8712e25cea25dfa135455630183a4eb66b09292ec55494947c4b8d2c55692118b071214258b25578a4abc182838fe4219b0915590c1d5ec518e2ab2183a4c4f8c1ad8c3ab72f4b849d6d8f1f5288fc84638851a4cd4bab457c94b2a3e5968e14f4bd6d31abbf42b4aaabc5555e878a88d334be95a9313210166d24b2d56d6af90c1d627b1ea149978b92b448c1eb6935292512e31e4a15b1542d244968e9791d2ab2f26a56c1eb69358a2c406ae292a509756ac5152b64b89363c7e5e48498a4d1522a8484beab218f91f55e62b17e81a42d23c8623cd78b054ac716772ba4251e162a998d1c5691d52b1e4a9b)
(packet 8 9 12 0x23d9a98c64262c758c9527119a28b945c1c17b317e88b788aba3ead9ec4951e29c1ecee19d1e5c4b3e2e63578fa6ea69f14943825c42abd0f45838989848a91528ea622b1f78858d4c5262a935cbf5371713e3d8a3c269252424f1d358ad112b94ddac4a45ac6b51d964f5b4984f8970fe935ca6e3e11d49825d4a91439ac476b607bca64b47439ec4b9477b8f71153fbc53e11e9f438f1084cf62b1711e9fbdd269b5e82947ab15e28b11e44a6c4954d41c84a435b358c7459094da1c43825c78ab6b72745856e3eb91e214e63d6e3ea54da4c628978387abdd0e4244b98f5b4d9ed932f)))))
(br 105
(br 139
(br 85
(packet 8 8 13 0x24a49c88bf47eac67a890c13aa4a25a84ab425ceefd1275d98ac19e8ff5141b67b098fd5c80915628d71aec59690135e4a27c08929a1d8a6bc968e405151358097c80c94848ecfe24ad724b01358acd357d12dacc963ea301fd763f562ff07f5e8514d2a357a430115a2b5fe1722be9301a7c566a4565b0704fcf68e42435c549a88acd5fe4564f47588ff15b4529aa2c842ab15a3c9e023fc404e6af22a84a5e3ecb)
(br 127
(packet 6 7 8 0xc0c244f8b3a7d97152024442029f60d5d764049eac4aaa7c18d3ebb65c9c888b129a535fb3d15526d8301ab848602b10c6af2ee0e28e9f4048387ea7f06b11571671999c634faed9735)
(packet 8 8 12 0xbb04faed835710ecb2ce24f4dab90149c4064f5365b24888d603a91d06c10c9529fa6babb0c4492f5d89b388f743880a4e4fb2c8fcbd9247c8fcbccb11f7e9969f08528cd665884b2d0f6b107578cd518af112975d843a8c93abd9663588ab89709292465450c9a6c263e2c3098acbc5263e38949439932d080af54d8cc9ea68125a809274b6a610953c7e5e1cc6b202a31ee528979fe2a9b5e9153f4449274baec2a71f97a6c41e6acb5890125a24e85b589adadfa4565e6b24e24f473dd920bd8acd42f6c32780b2d0e4b5010cb93a5b531fa28d121fa93a25761154aabc56a8d96b1318182ad3994c9ea927f1323f45ec462a22aa3529ac4bc3fc7d1247c8099f169b61ae427c8fcbd4a839532ec455fa97a6c96915405368725e3048acbcfe3f4565098fb05769f5e8b1c945ec5492c0586f1)))
(br 151
(br 143
(packet 8 8 14 0x2f266d1c2988f66bdcd705f1fea63dca9b25e222408998a66a747112f747a6c8489798827e62b1aa9454c42e9d4c7a38519295882c5934da9c246284869ab11fabd2887edf4a318e9b33cc5ae7b1ee4b451ae5ae3241ec444ff634dbdd8ec3058a6ca49e2326bb90a7eaa1d43d921bda648f17aa98f654c589ecea9b17a3a83f70a1fa99bca24fa04cde5123b6680fa69628ecf624299132754da7e8e30d8e1f4224de33898bf4754ca6dae35c8914a0d9ac4daaf530fd29a7c455635d98c2ba53c3884a435b0fb87b28484ead7bd9ed2eff)
(br 123
(packet 7 7 9 0x88cc432e3287262426327b04bc441ad1ecb6493123c23ca61128f4daf53e4c47abc44c622c761d8c21ec221e2220e1d54b7325263de6323164a24f4d0c70fafd88863a1d96b198d1c98856bc494a3e4a8a87b524a697998a935329e2926ba9af632d7)
(packet 8 8 12 0x4c4a7987212125541ed2e6b0c3479274f89f4baedff1124e1fa4c6226741dfe1557fc648cb3458513255e90924f531eaf116192af49089f1d622ff628b908765c8465865d758e54d3f270cb9091104f90f117ea2e6221c2ed9b530ad3364213f117e9ee32ff58d1cae86b2b6b1182a7aa866b2e8e4b429e9f556195d212bd2a42b6227b0cd8c8bd8495532e42b10c18c832e332742521adaedff290a95883f6aaff0ffaab349489f2aa457faed7a31d4733427cbb93af44f9477fc46622b4cb1765555a1febb04c9f5ff5565ac4988ff12e7faa87b568ff5daf60f15)))
(br 143
(br 127
(packet 8 9 13 0xd74841b4b547c9c51d018ca822ac669455e9146297a1d480a4e5fae9c430d9a2025faec84294c3a2e4e521e2f52e221371b3d36635702256347ad94755e7a534a6d5c536ae975f426d3f67988c315da3d6e421874f971c99414bcf62a12e27d7614d569f5575714d60854aaece2625f15da0aad6a0da890c3809acc78eabba2a3e4f1109747864ae51917709a6851d6357167a383da25ae450b3d568f2113e11a9f12e5d9f5574d98bf45c87ed4c2b5627b4d8529ed5e1fb5314a634788cc544847ebc6cf314f8a507b4d8f147d6c84cf43d91e1367f5d8a9bc44f6a6a6d9d3f31ab8ad3c53163829a7555abc809568f0aba28bb0f237319414c42ec8931d14224c72133a7e4ecb)
(br 97
(packet 7 8 10 0x101454aba7c1fc6f5195949c93c553e0ee39a3d763ddcc14ac792911519573f43ddfb49379ac9691e23cde35d1223d3e9b0b96b92118f2dac9310d626deea5ab8c14f4968c5accc5fa252f756455e122032d63d34848a7478295aef763cc64b5f)
(packet 8 9 13 0x8490993b240dc2265a8f4d92730458d3449d4a2f53d84c44824445657993d355f451fa19b573f4ce24b3164bc47e87ea251e27b7913dbc94522c27260e63125e6c71184cf4528a551623278a8cb18184cf414b2747b269a2ae51cbcd5c64a3d763b0f1044a668e8f33892b24609e22c5fb79aba6c788a51e29bab92e2c47898e4ecb98d4c29dea939276592518e6b92593d3493c547e1232728a2be4e4b58b16aaf84d34848a2c464f150a3b18d7b789bb396f09b64d9eaf314f87ed9c9694a2d64b2707718a8f92a8ccb0d7a0a121fa96d9e6357378cb28a07dc1c9eb6534f62bca6a020f5534666d17257ad6232747827c8f23c9d9675159938ac9ed61a683251f279f84d8fd47d8435dfb592a4b1acf2d98c968eab)))
(br 147
(br 127
(packet 8 7 12 0x8098c27cc38084fc44cb58a2caba0e25c8f11e9f8882f6029f0534be794faad96430b12b6404c69f889010ad404a60b5809d51f115585853f312ba21c8f8a8446b68f44c044194a988ab21ac597472aa2ac3ac44988af22aab58b2e8e16251d1555b2c155a29b51a4557b110bccd57b07809ac1455ec66ae25caea9a1f41565f19eb69745d5c22eb617ac12d63228f4d98a3e22182304afa288d2627d90a7d9617aaf0c10ad97d5b654b9351355ec044469b1547aae0ebb)
(packet 8 9 13 0x109176bd098a2e22225974511565bc460911408911cc88a4a12325648ed1e404b12ed97531ae8a90105aa3cad80c454e55c8c9ea2324f97e223d64a49488bd4d68f5d92d07554a5b5714611e75ae846a3eb62944fb06320fa9f25a23cb158d2dada2e6311043b044fa26021ac87588adb0480c644f86b4787d43c54eacb11a78931a9909b092d1316493184dd7160c55191947cfee725a3aac4f490aec90c06ae06b57d841ad5ef154e4a2026b14e19c2f5830135d9c3dc516b731bba2c406c2a9c9622c3))
(packet 6 7 9 0x12d16248a1e8f31047aad6a456621ea9702c59aaf35a1c18ab14b96753452b368e2bc3e95eb15d9ec2029928e596034d578656aa7d88aae42ff)))))
(br 135
(packet 8 10 12 0x668cd25ac42931503fd262a14933a8d62cd258526c71557cdc3f849d82f116a578af51ac4eeab05aa3c964555e334bb418f71ef31262224bb968992bde2631413c5457b8a2cc57673af8f11627bd8c2ae2aaf1765254a2659a0f14cc555e632622ea96e2e925d45ccb4f614f1771d4cc542db159ba947a4944551f5aa255673a3adc80822a63b5d164e2bd37a3811ab739cc49897a4553158d15ee27c5ba3a13f355782bd926393d1577170a59bd278a88f2dc93b063e28caf15f5f22b3711645c8a9fd46b91152635f2ebc5eec3)
(br 147
(br 138
(br 127
(packet 8 8 11 0x2acad093126c333bf4338ab14d8ea4e12b50bd47856ad4fd43b04568a0d8c18741b199dfa15741053527638ec256a4a449a0c30d4ba09e42ea47a0d8ca6821ac6ab0966880a3c4dcc69f0ea56932ab609fc8e98627c3f99ec30fa61861afd9e677e849ac45a683856685298c7888e33c239fe6ec3608b11628eb3c33e3a4757e935aa2c41a0218cab218b50ccbf4d2b104721aae8e30cabd2c10f6b614eaab8f8ab0636129522ccd23b0cfeaf)
(br 163
(packet 7 7 10 0xcda09e36927a334f1b48b1a0a42b909083add50f5510e90d85432919e19a9321e521cc21ce75322e22ca5679114f98c668757b8b145a4d72bf0a53342c59b533c6d22c56919a19d76930b0b054acf94a0c608608eab9b187f0f2b50fe2950ec13988715a52b04a1518295072907f3f44e1fcb5239d55eab)
(packet 8 8 13 0x7f51a1ccf11d51a8207f57946cd478af23aa307f56c85e2c310e30c873f83fc755eab11d1eeb9b0884da69a30c4fa8c5caec2c2b967ad4b096120d62cd9782e4833fd4c17761a085191c5ca5e5e147414045caeea6790864ba2c0e2187613fc742183ec74d6979791d0972aeea0bb79187618ea8c4baeea709c78a30589fe5e430a378b3c1e2a34399f3726e19e8f5da0c438ad5c8ad67a5c16a9728e12abb5a4c478871cd7a2a6835585a5fb1722eab57849ab44047555abc995c8af3045195e9f0da106a160af4419825195e2e458929849738545ab587111464f48bd856a12f2f54c2e67a7514580906cf608c3187290c38e838da60220ca2c5eaa8f6694510f2f30c90d8c28b1712f532c2a9a1d1e116975cc05eea5)))
(br 103
(packet 7 8 11 0x832a4970a695ac12a6224dd292532f0a541ac6426527a12f96a8a6d88af42b2c329a117478eae64228b652c4549866d15a7fa0e22fd1265587525d7251c64d364219c0ea8d5c8472348f0b533a4ce6a90ab648bd19d269728e1869351ccea30fd30d5226ea97fa2e3af1)
(br 96
(packet 6 8 9 0x1fe3dc5a8734b9291fd4701438aca5b012ed3ebd13e3fe02ab0af358a30fe10a65579111d50e732eeb18ca837b828d7af72ee3c48f3fe9641b3602c3)
(packet 8 9 13 0xff19b47192f7064a3c40afd26bb212a39475d87fabd21093a0b342ac8eb0cca15e9f7fc263e1dc41a4c90d1c57b24c37b909041d1dfa51d9ab127a06d58afd264faec1fb1130e82f7988a327cae85db262e2d5fe631e2252ff66b0c23acd3dd864248eca5ff371461098ead56230dee24c84992655dafc1d4e6202735a8f128546abada2419b017b90120e5e1fb114f8b9202426b63de8b171e21ef638484f2d26566cbd264242e526426a69f25e4f8849ef170b58484378cbd26bd648087229255b0940439c7d1755a5c4987fc763e57890a0c20d1628d5a22c0ca778ea8d272909f51851cdd120cf5325d271f0a9cb5461ff63578a325eb625caf486d3016685884ba0c45a8e5e8711a534a3588a322c21a0c5ea5e5e25aa31465cad422d7321a3a4c48436b34a33b9410459855a6557b0deea5))))
(br 123
(br 139
(packet 7 7 10 0xf526297c2451e62424454e731abd4c51a622ec46cc6422c3091762ed9331ab92fa5ae4146b1067b0cea739a88aa8c23420e2ac39a9cefe173314bcbd0a547856cd55f4b6485ea8c19f3119267ddcd24d444adc5cb3d1a731625babd7611a0c6af588a311ac161cd4668a329451a1d1e1775f5ccbe0345)
(packet 8 8 14 0x2523dc2453612073bbcb68b5f28a16c42a8e124555fb1858612a2b065214aa307543b05720c137a1c60836a8cde7f0af528af177948ea876089ad15538a91ce612960a43590e62bd4a51d160214aaf64b0c19309968648cd80d268a28cb7222909113a8cd22a7f1156688321a3d6222a8f242f511e0b578c552149ae59e47c49ae48a96119b155a884a2345aea3d6e4bb191519266da452e228105bc85ea66bc45189328c96b9a78a51721731566884b349e078ab66f614b8ad28a16a6b11f170112ec945a4c16ab113223d6ab72d866a970126f6316a5b8b5a5cb52e831151625b6c709568f115b90bd602a34391528ac122aa311522b215c9151272178d8c1ecfec916954a8aa5851c545694d54c85722b453d16455472178c05872f))
(packet 8 11 13 0x29255ca4961526af1d3fc542c5720cd6086357aedfa2be1228e47577310cf60a122d347578b92bd77358a8b90ff30e6a4967afd424182a39794512ecf33602031cd55f455dc5697170fd678cd808cf2ac3358625e875899e2c72f4fcdc7e8b8bf515a280db3743d56131719e12e45e2a9312eab33ce64543062a84c5d87575182ae3a890975c839a1dfa2e4558a344c26974d084b0d3e3c602c116e4066a45c45d6f7926f498e8585798ed4c8bade1208bde4eb3d183327798ecddfe51501a58ab2233710e4dd6f6b16e52557472229a85e66b112d63f6ef499bbfec715578b717213ecd19e33eee9714566adc97631098b94b1574999d9e24c3dc256e731154f94528b155babd771f)))))))))))
(br 136
(br 126
(br 121
(br 103
(br 147
(packet 8 7 12 0xa72caa30b14e8b14ab1ccb16211eb14aa2c59d3a32d674a8b1255162c4bb4dc2cf45b2d2cea52c54a2e5a97167c38899065f069b2d865a2c44f8a3484d23fd6365177b196b4b890bfecacb9b8b12ab472129b97250d8b041a5d0ec7146196459950f370cb22d0eff3487ad8537242ff58d9696b52d641a6e8982b4eb5544ca3d2c5699629c53aa5162ee2622c2a5173790d94d2514cb05b4792ebb0a7a285398e83a39370c25f14e1a47aa0e86c7b2a2d62c9)
(packet 8 9 12 0x14b11d5a83d8b75b0fa20d1626a3ad6c8cd94f74b4b89086956d0f090f6297772b65ad5b84c852f3f2124745bce6a59ed72c77dcdc4868e4b43ee5b4f1f7476382deb72d15b16b651314e9d496b1cb6fb9f84e863d95920a7419726b5a88707b4bae49fb1df7212be30cbba389f84bbfeef5b177475f8ff2b6a3d16333101f4f6974e8a3041a75f6c363cb6971328a26e6e28ab90b7137d9460b5a3bec136ff649194bd5d771f))
(br 143
(br 105
(packet 8 7 12 0x30d47451473f1967d81139b2baac1dd86fb9f82beb946d144d8b97da8c5c98a0bea2ae50ab1988ab07755a342fb0c4f94e7909f5dc845bcc2a360d8c98a7a12eb990cac9b8972f4c3a28aed1e7e194b52f44dc3c2adea3d987679c8c32aa9b1394dcdc4ddfe671124e6b27709b44a9c2726ba282495c9c9d5364dd397fa5d620ea9a89713eca2ad6ad729205d9277bbba5eaa2f3392c6b99a855aaf6512f559bbfcc582e672ffaa8b91393b92eab9bbd6435b)
(packet 8 7 11 0x62d6d562ad655b854a849c85f368f6877d815955dad0f3709b7a965474aca6e6eb74bcfc32d2e163518a360aac65a5e322d44fa5c2fa8cbb8871555ca5ed607f55b06c6cb9bc9c4852e27aff27b131fe90d8ebe12a57e8b310beaae635904bbfeae57c1d556c1b1cf63245c2366347262bd7daec22446a1c1dd4621ca928ce76355808d98d6d4ea317a53b05362c7370f2515833116a27c60a5d2a13e954e962b9658b52b251559adcc427d3a27d722b74551b057628ca3a7453952153454ed8c5b898a8a9d1ed0e0bb8ecda2aed68751cfc24f352af3db78a1aec5190e9da2b05870f))
(br 128
(packet 8 9 11 0x1650ada8e8b1d0d7968d74b66f030d3a29ae17669a7c5dd6c55c4ed2dea9717230e8a514f530e96c19ac5c3058e40c9f8851f6bfa6b1d7255d3f10396aae9fafe3a14163cfd3d0874b88707960a9cabdf42aecb3769844ac4548875ab243166baf8c5a3aad8f4b7acaca2858a2eca32c5f14546a2e822adae0575a946ab29622444a1d6a2e456a1c25697a0ac5920ac9a51d4ab5d56c79f84fad44f89f6b8a2a0d871913e618b5c643f98e61d2d0e292bb2cec351aad8327)
(br 158
(packet 8 7 12 0x1592268784cd6458547099f95b425836502d6eeb79b8ff819090ab7aa133769cac5154634d2d0c1a5d0557311a630cffa58a1d2c698699ae971790861d1c28e97139886ba5c628469d61218a8b98b4c81bfe56a72064dd0395838c24ff095c266e7fadd2e2ac4fe2687cc42971998835a5d72b7518ff0b5554554fb3f7fc84aacac95cc5a6b128e28f092b6a1d165a232a723347141a18ab466622fd4396d5c4254d18212e7d4edbcff90855adca2b065a28f4518f8cbfe634b898a1c845d6963ee422ad0996d6c0fbb7c4cffa590f25a3ecb7ad62623c897fd2eb6970734f91a43d7230c464eb135588da2b062ebb)
(br 163
(br 88
(packet 8 7 13 0x55d95272ea44cb9b28c73feab2b26e052ef245b25eac79583d6965fd94b09610c97fd558f2b9f9ec0c7b3cfc9fd36262d66e5364e2c33f226254d35c85e58f4b4ddeb4d95a2443e8a21e4adff7b2e887d14bd8c795d2d9656cb3a1f4b0c551977139c887b0c959637db1c8790f50aec628ff0eeab5485c942559dd764dcc5699749390343d4b21ea5c9e8a2345cb1c4e956a94ab2c46537c2889c66da43cbd85cb1ece6162719a2ce4da29687b0c95a4e4ad27659130f3599cb1c4e844e8b3955852dff2710f93e1542bb2f821e96296c789b1455ebe3d4b9a594bb0a6f4d2965064e2e6c3751ea6161e176bf89d151331)
(br 98
(packet 8 7 12 0xc952d0f22652d13349492933fa094961aac9fa26031d56ff60d2cb0855b1ca5a85ff3fa088b34c45adc6397e7b0c70509a556ffa5863d2e276515240cf6c3a6cac5e895ab269b285966f596b8acd54959ed872d05fa851244d5631c87aec51b4c638d37fafc5190f5d8a35fadc9b9a64dd7e7bbb851afca10bf2e92aab0bd305420ba174d220451974ab690ea2fcba51b0556890c7938ff5d8519cf0231c69a5b694289bda42ed7e2ed565f188d74dc2fcbb5087355bfd829905dbfd7e0e66926e1ed0e750d743a6e5d55aa6821fea111351afcaca2649d0f5183f90e5d2067b54aac95b4d8731)
(packet 7 8 10 0x13525a614f546869c8527a4941084d2e27214b6b6892960aba09d4a5a870f1561fc39afdfea18b84ac3c5152ac39683bc3c7fa84283492f9131026b5388d2ab453baae4ec1055a8c26d7e8d0c72852ac34e858716a118631ca346c3c5049d4aaae4e4649ad2c61a762731)))
(packet 6 7 9 0x27f1317e16f0f5189fb4cf73710935d4630cbb8b817a895fc261e30c30e2eab16f3f13a8b8ab5baee272d07fafc21e7e25aa0d5d76ab8984dd571d87cc430c9ba1e972b))))))
(br 125
(br 103
(br 99
(packet 6 6 9 0x478b5cfc2729b3d86547d2d871f0ca4244dc75060e63251d29ae687371864d94b4c453edb39b585d96f2d1ef43c1830d073107598dbc2d73998c0c26e62163315bd2e8f13)
(br 93
(packet 7 8 12 0x2dc4992dc1824d72274ea2e642f7afd0c5c8ce17296d0dee5bd3c4e63a0ce95296b50cea1a7663471635c8b97b89d9e844efa44e8a9d0fa61bdc14c4adf57207b7d61d8e6a2274b11e61d6cb796c5ca39176191330e971f05adee925956d9ca9656c5abdc2052a0be935a93c7b94b155b2ce50b6dbe825d3a5ea144052e4189d61d2c13a4ddce1253cc90c942a4d722d29d61bde8b2f)
(packet 8 8 12 0x4065e32d1739d0c4f83ddae731326284a5e25f458085c96a3dddd2f6b8d750c3da5f133a86b8d7bed0c1218ab5e87770d716a935ccbd173f14305ca5e3b4f9694f9e84e89d3398223a4f5acc68e35c33b0c24eca25cb2a02a93dddc35ed644cb1a2e8f319f88730c4e69e4e49cdf6aaa289d09732aa412d2e13c42a5d26b5b291da3ae65f0325a2a420d962e4ce26abda2a75861524fd2651cb74dae42989cb0c7b07bbbcfcb616b6199c5de62969ee969d89859673730b2d2cbec3042ad5ae202b531829e9db2a14a7a92b54989d61df461849986ad042a4d92b94ed165e28e658cb90d8c398c38c9c194d16b18afa4ca498a4bcafa7d6a8b6bd0e6ef7)))
(br 97
(br 96
(packet 7 6 9 0x18f31051d2e5f0108d4e91713ef713ebb97897c044788318ea926245e3f7546a74cb450990f2b9988a2a067a0d73fae42da8b3d5d95925ac725e5365ab911fadd16021069f1768113e27e8a1069f84af53a9509d4fe422e431e434f9581fc8a9915631cf74c9429d2926baf66315)
(br 138
(packet 8 8 13 0x9eb5cc1949a3a7221c5c5ef4b2ea31e976b1ee5149cad2b116ba29fd0e2ac2e4a93fd16c6149b1a84b794fa2da4149b7dd6d60f2bda5d553b4798c3c63a722a69cbdc0ae79a3cf68a2c42ab470f2a92d62a6c69d87a1c51adc34e969cb1cad84adc4bba9bde631f10f3989369903578ab172d329ebb6b8b913d578af296815dd4d6e0e6274ce870a14eaec47b4e8e21c2750f3129a23a951e942b1103a794fbbc858f2b256486c614b19e560af9cdbcfa9d0bb9583cd8e6ab9a794b2a73d2923deb617b49a5cd68b17)
(br 61
(packet 8 6 12 0x2dc4e93942d1c8e88493b4b87c7ca28255630f638a34ebdc0fed3a3947484a5cb58a2bca310664a75ee0b1a3c0e5613da9a8ed30c94e901a9bdc077699f592516034b8fd34565534392b25e98ce68e2c4ac8ac8959ca1c98a758f6b054a750f770acd2d8e4f5a610ea113a2636b43c3d47478f8aca5e14251c7eee87146d7156274a2a85a635c4e99c6b97c84a8aa151d1d8a4c45e95a21d7143d4745159b585ad0eb187b1c4c8993f8832b43e95a21552c92a654eee47ed70f43a75ef3f)
(packet 8 8 12 0x4e4a3047b1d069d25a28c8c97a4ad42854eaec519a62749913a955dcf44e4f269827d46872d6c74ec7c5187913232a766a58cb1a6428d3b45428638c74ca8c5489cae5332f4abdc54d0e15343cbe8e23c519dc4785e8caad51a1c556724e562c78f88708728daf771539ec3c6bc846385eab4a643c8721f7751c7cac9495ca8b2f7b8af09d84af42bca32a68a29632552671392ca8d3a870ee4395e47c8fd1d46ab628aace4f717628cd358a8a8506ba8c35e9ac77b820deec75893d0992e51fa6bdd763dcbb4ea56626d))))
(br 91
(br 137
(packet 6 6 9 0x12f28b31a3c0ca38adcb58a31c112b94fa8e3e23f4d28ec75dd2c4b85ed3576272a314f5da629cd368a2628311620c9ba5d1d8e18544994b29132d2a64fcc572f7)
(packet 8 7 12 0xb6c13dc47e969725a9b9630755acc63ec71566b8588b7a552e814daec31e569b91da393715e48576d78b8af12b57c548bdbc2542c6628763d1c9696227a958b9092133d09b84d2e5697aec9795ef7a9a0c4b5ae8f92f2e4988879788ac7d5e2bc9716d73537ba4c5145155f39058ce5734b8f822aaf1ed8e6e0b960cb4162b943846bdcb1b1cc421e1e42531a588ace4b0889a2cc6c71f2964746bb04438b92fac4338ee23a5f10f5b8fa26c737a393727c24e6ed712e6091f127378a93958ae62e101adae45d8a3c266e4e4b15cd2e5ea3022ec7159b849ae4b6cf4127218ac765613d96cdea623b01978ba88b306c68916ab129abb05aac6625d62b1d0795892b5562ab90a326228d8a4f9bb5e8f03))
(br 94
(packet 8 7 13 0x2fc5fad45f88750a8c84a3a21c3dcf62256a9b35d42d307ba3d3623daebb1728e8474b94bcad378a85d9a6972c7671a634e97378f8af1092e6272d182073b4a5daf377b8cb25a6bbdc4557221eb95fa8c479374d91527454e1e4566e7b438f735c7bb04439377b9ece6d312a1ee8f4daee8e9f13613f3dae54612f1f1ee9327e1274509f98d2e3e514a2d1dee9b137212c5a38326b7097ba1da602ea26a69f5d8c51014bcfc49976293532b73769bddaf2f1ee26af7456823043cc553e0af15e9d5dcb4699ee34d0ea3d16262ed0f455ae2bc5155e52c2bccb4569d344ae967ba021eecb24eb697057a253e1a72baa858e6b4f049a8e6b453cc5573171962fc878188735d2e4244983cc5562b9172bf5191545c0f6899687380a2ad7578519dc44e2eaf12d89b5d76ab)
(packet 7 7 11 0x9311eab15e15f1f698c711d44d62d3a384758f03558bf34c8f8909ce120c5afabe26ab4be7e7b29a4066a3de724be4222eaf1eeb90af4f8c555d8dae2ac4fd566913ea9881abcbb559f497834c97d263f659c8bb27f1f9aae6261a7471135d8f757d6c5d8c72ec4db4d722b71727a34cf35357c7d2fa289317635c90cdd5eab18e156af62858aec47cca48656ab5ad363a89)))))
(br 129
(br 138
(packet 8 8 13 0x10f07b2fca08b52868ecb126b701f682b74983eb2e8eab7fc8416f535587f9876b16b58d0616f638eaae82083c4d1c589a739a582e6c69b21c4394b516c6b70a7dd6d61fd6ba5813b3dbd96fa5a6c518fe0bd3c99d3acba3b0e1e29659e73531365842aec66d658d31531a66758b2c305361623aa6d6ab70837f89d1a6b14daaece1562f458b0e8765bfc4dade97479bcc49b834d0eb11555cc7556127374749bd1d6e2e4b5842b1ca5a3e8ed3053eeb31b5c3d872b17e15d449d56a2aad30aeb4ed208569da68a1a7399ba24698c134e6e995e8bd8e8aa8554cf315b9625eafc9b93998aaad35c84757e0fb312833d69a645f89b14b41ce5a68714b989639b8bbc1adc2fca5b4c5f945131a9ce55569cdd3651d76bd7f8792751d10e3fd32a91322ec2ed325d0875e9692d27b4cce66229c4c532c795b4d872f)
(br 128
(packet 7 7 10 0xf72b1a78325a17f3f8e93f93aac9fcbc2c5a62e42fe7f1d5589b21cbb97af427e5ee8f2d5789fa6f2d6b97509b55a573f8eadc5594b4bc265724b446cf61e9560b0c52e5a30ca790e2145150a6b5f8bb64896aec42a2d6ab99785dae49f8c5a2afcb5847aae7e0e2bd85dac6d695a2c6432eee53ca7afeca2ae8e28abb97cb64ecf)
(br 158
(packet 8 6 12 0x4844698a196695a937a0cad3f18a28ebb46895aee833125e106b528e959e4106895ad042ee8e9fc6662b12562d66e8987fc848985dd7dff2ba692d25b4b15644c4e56affcacae7e2574128a5a945419630b146ae61e136b5314bb55d1ca5831697472ee27532832f98adc69a561ff2b4b495895c3d1a25ac569889a8aad559ee7e1728d6090f21e6d21e34cda43c9cb4d77550a78790f09da3aad76951619595396b1662c316faa9392d441a76d614761d2e5a0c5a3ad414f475acc49f8b5a0e8f190d72debf2d898aaafe5ecf)
(br 163
(br 103
(packet 6 5 8 0x4b4988cb7f91364d2c63913a58bb176c71277f8bb89a759252c2eef727145a59395dc4e328325a20c96d8e6218f2d2e616373acc664e2634b24e13a9523ab598c6626ab)
(packet 8 7 13 0xff44c95b4c95cb42aa2aaff42b2442a3313959ec44d6e2adfe1069b4ab0469861a8c5ac4e9a23249af469853aad2ac34ecc42ed422bda62ec89890abd129315e44c5dbfe9a7b649374ac9592b9bb5c64c4d6e4c498c3c2667ec911e5e92f142a5c4cf6d3618a3257211fe29d874b1824dd132272b448d37fb1d56c52c24e6322836195863cdd0f0c787dd455942c506199c2de6f639c90f10fc1c6597459892b233391459c91929662d86569bd344fc31ca5b2e6e4fd07458c88708d4ab0e1e274659e461b1d562753921450b15a7313d9614ac52cd38982bd8ec9476569bd3444d7541843dd4baac62d4639d50eaba089b31e6e2ecb78789b21c21e8aff69cc512b1))
(packet 6 7 9 0x2d6cf4b0bba18c909751dde972d089d2e5b3f1962fdfe0ff8eafe8628d439685ad634528b4f8cc9c6188eafc5d90ec9a294b08b42aec21576bf022ca19ed3a855db2410ac94581ad8e4f5dad5732f)))))
(br 137
(br 103
(packet 8 7 12 0x7b842ae642bb0bb7b819d074709b2ae8ec73de7231c55ad463cbc16d5626c8ea5c8ea8eb7319f83aaec31c5897d46ab93c643de9e56410a97b2d9e7e4fd435584bc7b0c93da752e9b25e2ae4e26dee5b0bf4e8d749d56a3ad8adcbc5b9723ed3d435dcb4638a95f84e92d3241927554ce52e7b0ff63add362ce9cc6410e7d3d96a20c5a93e6196c08d0e7b2fa7412b478cb1d461feb70c96397a4b30c13a959885bcb52e262b95f82152eb903ad0cfa9d649ed76192c718625d3e2ec4b6ca61b1c7f431219fa5ab70fa5b87fce52e7b0c7a3809e7b5d9a56e20c9f0b7988b8c5e5b6d1767b2fa8d574b)
(br 123
(packet 8 7 13 0x698af5d8975ca7c13e9b698971269d5dc5c1ecfa172978b98b50c0ee85a682a6531eca34d3e8895ca7c2986624cfa1ac33849d3492975cc5d76c912dad828ac7a5d1d364b4629318c88fa5c1858a4c6320be935a9f6a74d25a98b1d76b708b0c7a6d2d92324d751da60c56b85dda433d2e8ed32965d94b6384ea734b142bba9852d074514b45afe8e5f988b2a624e68b19131a3b4c2a71941939147a2c64bb93f43b269613f64a1da69d3d829683a3a542ee8b270bb90931a282ed3b6922f4b9ab4d82c3)
(br 143
(packet 7 8 10 0x27a2b735a2aaebb0977f84ea7c97897325fe7b5d9315bc1dd775755b4c4e55626c4b95aab5b82f6a731212b71122dc9784aad76272970bb4bd342c34da3cfd924c44f531a28ad9f4a355850a8c1f5427b61d1c2c33da6c5c4b861c5cb2899a6ce40f6975d8bcd353f31abbfda74b)
(br 158
(packet 8 8 13 0x13108ca7662bb27e22c09f3da2e8e8798b4c9893f8c8464f74d0f645cc4314f73f6989898ad328e31531abaee96ab25a14b55b15a612655a2c274cec55d88b956bb25e1ec97b4dfe54c3dd2cabb4d56c512f69b5d2e2872128ed3034cbb3ebfd8a13abb95d5c156752565f5d92b1fe7d1fec569d2e9a097b15fed31a64594316284b14f6ab9fb245d947a288bd6c97aee5a4c498d148b976ffa58a3d2c0f6aba3aec16d8ccc68f4513998830d1d5635caba97315dbfd16c30ab6294d02bd2ec5649318cbfcab5d84e663191572d9f8ff18a971725398aa329a304c526216aabcc6a67d559312628b7faee96b7)
(br 163
(packet 8 9 11 0x558ab51d045096955941514176d25ecc52b4289f2f4a0aac56e8a559ee72d327ea6a4e31c7fd36562dcd318e13cb55b94eab0ab4fb0e634b07b26d7e2574d262c7187270b75f84eafd8624c531527b55cfd161739faac639272d55719518c31867f87b558ab5aa2c31556514b95ba8c1b58611251cc53f55b1e9629a851924ad0b652da2ac9f13e67a589f116ff42a244655e29698bfcce4bcb0a62584eb351fec530821eb72f0bf4195726b4b4fcc50a7b69ac455869bfcaba0a4e3fcb72c2274beaba592b16190a575f16e2dc96584c717d574b03aac6325866a2cb192332bab9351927fcae967ba6861d14bf0ff509ae27d86d314129ac5a58618c551d2e4e504359429f0f63d57a899aaad822935728a34e725ac646998a4256a2e4b0aacc701d2c526ae09953b0ed218eff30e9617b458ca7662bb)
(packet 7 7 9 0x25cd30508b74baee5b531a62bd760fa3daed9215a87087a5b24bf03db250ed361a7425f410f61ecc398d2d76097a5cc4a0a7f2f69bfc4febe0971eecac9112bd9689fd0425c4bd7e7ed3589672dc324c39687f25e571726295bfe96ab))))))
(br 149
(br 97
(br 138
(packet 7 6 10 0x17285033d1d16a9c9c2c92723b57398a3c7556af2622e55393d2c9089fbaaf6478b916bc3ac73913e4c672b1d4e5e13e90af7472a72fb49773161f663472f663931a9cbe96d314e4d62e1e4aedf44e5563cdad7214253c9cd56d6b16383c94b93c7c9ca7a274f558aeea70f)
(packet 8 6 13 0x90d1c9ed4d76121a3b1ca3a3296aed565fd5c33851cf2c9638b709d8fb1dff4b1a649c47bfd562423fe5f550ab57909b0b168e34d0f109b0d2e3e34c55c2445bfe7a0e71f0fa23aab62a2c0a3b155651d7f09b08ab7fabcaa90f52e3ec73dcfc35cbb5597e2970969893aac93afc549a649cd35fdd45f955698bf9fcbc7f99606750af5762a42ad767b62d2e8e04cd565ed30bbb5c3c34cfa54d2e3e18abf1576baec0dab942b4d0f9ecc42cb4b63863d2da629687878ab34d0f4f54e2a72f0ab90bd44f61e0faff14e9d5089d4f506955d94d27b0f1275ccd451c3cd5e965dc794d53d87bd602c1))
(br 105
(packet 7 6 11 0x23a97a4c8eaac4be3e54c55ae67a24255b16da2028718a09c95ceb4da9cf429c5ca1eb72f7aa2447c4267a8f18a56e124863a4f5eb5f55a2e1329311758a1e5e9723a54e1228f155c9172121731d8ad1d7e0c1a3c24af823d1b0143aac8fc5e962624ba4c21e96aac5456cbe849d76f3318f89f13ed7131a5a1e8e474a3cc62b5328e18112f777aa3b558acde5ebd)
(br 93
(packet 8 7 12 0x1369f14e1cdeaab067a984f8894262f534d9172a69708fa0a1222706ab57ac4989318c9af2f15e24c96d4e4e5389d17e4b58e932a64e9729f18a2e64e2c5eaab23a2bdea7ba6893927c1a4c93855bd6d34323a2bc65afe4e27ab184d4d2ec90d7426e652ec62127aa3b2128e3588917c8eabd2b615581634d7aac683055a24e62132f4da4d8e20c1935752c7a95e8347896d5cab95f6355cf49893111f42557630ab7aa130f9e896a044dc2455936f5a5a5433884a053620c87a055eb1a9adc9c83068f7306332d7f539383d9574d13a988b5262638f8aa97e9d3068f53a594b1415586b64cf45584a98caba5d6c55b06c6ff)
(packet 7 6 10 0x43c93c844a965263535a8a6d0c93d4c54e4ec90c654cab3998eff4ed2c25c54d2e8718247d2ebda597f0124e27c2e64f53a5823f4ba9a24935bc544c5fe1ff3108355916895a83d66e838782ad068921f155785790f470a12d50e9314ba3bfd8eb1))))
(br 105
(br 127
(packet 8 7 12 0x156606ab5b13206db4d16634715b157473db145868e2aa7dc1865a7c975589f2b73917e1fd3e17a59c99b5ac4cf4798c543066e3167a30c5568f370b1b58b165cf417b4909fa4a8f6765cd62b170f62929923c975d8bbaf456d33392b6c197b378a898a6422431542142454ea7b58e55320d62c4b4c5536a15e99c4d8bfaa86b6285ecce9b043338bf35d4c3e97e7b58a1e8f2f1559792f2734726c8f165ab82c6caab9b9dc1ee5e157659ba5eb61ec9f0c33cce44b842ae4f616a7d4f9860fa4b9d5573da6854cf23135558ab453532a4a7c3391e4b8992e3454fcf44caaaa2cbc588b1af95f596920c33ede5552ab7d4cce62a2aab11620fb390ab9c963574baec196bd13a993c851ca6124ce9958a7e631f)
(packet 7 8 11 0x7a9ec849377aa1c5c88f3d46b43945143374daf4a49832b2a9a6662c32125d43ad643f99d7a2c41ee735ec253e4dd5f0eb472be9728ea684dd361209b3dd35eac95584fbdc7bcc4808589ec156b13ea84ee565311154cce58f472fa5ecbd871f055cdd1247c43c557a4e462cdc5e539a6c7c8f8859eb261227b3511faa91fa4a029ed1411fa4ce54697c558717))
(packet 8 8 14 0x5c85792f459a884cf45c8bb7ac54406b630d9e0c92ad0f5b33d2e32509192b95d8398c34eb25ef35a5c5c7f84baec579762ed275f1ee61d2d920ff1828aaad5f633dc8b897849ff4b9bc7c2ad6a57a823dd2e2ac51d0155c5c8bc24499152032d51ae451828d6367558a5c54a5bde2e3de8e875e8a69831f156275261798ed6cb4858d8d5741b385a8bc9fd5763a5c55fe3dc40556c10bd083476aa9d5fc55861feac85cd1c28b49bbc54ff45afc5951656430d074d0ab41daec222b5517ac9a28ad1524eb25ff4b0b11cc59d7e59d6a8bb291d3242cf1d2ead44754b8ae1eee2c49f22b210ccd967367b5cdc47427cca8b12e18e3b67bbcb59f2722e1ccaf25d17ad947213170b10710fe798aa7d46b95e83dd1cf70a3a38b947d3a2bdeec11ee5747b83995d576fa39358bc55870f)))))))
(br 122
(br 105
(br 121
(packet 8 8 13 0x17f2928e16ab6b169651c21d5653d2c558c112eab4a54f579ecac9ea6e17747928aeaac07e9bada8e3f0f0848a93151b4d09f60c06d628abd10e52aca2965213f36851a658301ae9a42ae022534d84859e62a94045c66347a2a36972708d1876b83aba2af2b27ebb9e89b89ea96aa5d9272962a493aacacd627ea926f6d50a3420e51619070bf43a4f3746893a1cc30ae4c86d4f54a51cc3afb3783a36aa49c55a7e0abd6eaab946852d4b5561cacd631c3db0d429d9489d304b92ac4f945aaa7ebb27a609299fcac24d7229d6a27f550af4554813d37471562ad2f371454489faed2f7d4e9351fe5553b390c2ce4fb41aed6e3f21)
(br 149
(packet 8 9 12 0x54c43847d768eb544c54d570f0fa51e26131aec7c49ca65e14e628abca6eea5047aaea655e53319ec242a7159e860860c3c9bc541ccfe23e1e879ed4d3e4f494c248ec5441c9f8494b8ad1c35d1e262879378a9316bcf4f243d4b24e7343d4d5626e9f0fe5aa4c4f9374989b08f33a1d375ac565ebd063c1c4a58f7d468c547c43ca45db057a14a94a2c55e520a545cc51e10a51609fe7a4dc9bd4cc4937b4d1c5384eb1e8e8710e51d1e2aa4dd4717b533ca3cff3d1659b9474dcfe1529d1553591f2963cbe2a3049b821d828f04dcfa7947c56a73d87855e8eab1554eca44de2a41e8ec12ae11f36a35722a4629424bc4edaeab159b82851a6d0a221d169d94a6642c3)
(br 137
(packet 8 8 11 0x12e0bba59ee8e2764eab24f2f0a2c265e0a3aecf70955b2456c314ce22494da4f6a918f4ba39571822ec1dcf6a9abd1c8f8c7a38a3c1d774b55bfc2768e27410b679cd2e524e63e18e8d192b3836b245087f28d1339bb9570bba6c945a41b4cf67a693d2d2b3d34f729a3d2e1256c475333f07d1fe9fa34949769d9cd2c1e6722aeff1073eaad760873da347fd76d22ac3ca645d90e7b27ab4a5267a5d1e42c3)
(packet 8 8 12 0x51ce4454ce23c3fce5ee9b0b58a8b52128a84d94315a29d68e28c54cfb15292f79ca1c18ea97b847b142a58e31e72f743b2415f15a383dd1cbb1394bc563e10e5ac044386da3a364e09726cf71f069a3811e6d34d1d0f2764aac20d3a2f60212ebd5d8a3b14658b55ec050e16ac90a935a8f0114d8fa0208f5da0345469e55626f6916a29aa9cded24bca6ca4eb4715e3f91e20c98c9d0e11ecb2c2ae95b9c8b5aaa1e5ebd101939010bb16b01aec9e824041e52f1f3daae2a2d4c52ba22e7a5743dcf4eb4713dada3e077609f48f9ed07a397d0b5a0e7d4bc9d76ab90bfc0db471fcce0671427ba3a0e424a45e8c7121338ff3741c5408d43b1d5218ea964937136bd9cbde5e0f7368a74beaf090c72bc53a3ca38ac047f8c12b28f0f21ee4277a3aee3ec3))))
(br 121
(br 135
(packet 8 7 11 0xbfa2aed1d186b697e41c4960f4517b370a513f92a627b4eb1d6249caec84c70a7908a1916ab275836f127a793f928b59e42c4f28d09d3ca96bd98d157747090d2e6e28e4d98ab79f9370ab3ec86b628b31485824c55b14b45cabd0e42b9177908a1c86b76f09cd6d439095f08dafafb5b98d15773d1560ce8910eab0794d84edaca955b0d820ea156975eb053f0b79fd0ca289d9c855a3a51d3b39ac84d84ba7cbe9d2fb3f90d6d771f)
(packet 8 7 12 0x1629d0a18ead405f41cdc0cf41c4d2ba5d753b4727e4fd6d9b94b0cfaa82c50e61cad421576b1174325655a860f374eca42ee529fa2e49c58e2e93aec2872725649d2b94a3562c7113263175d92b63d7d920a33ed149e9ec398b18b83dac494aae262ac1ed1b29129938732ae0e7f14794a2f4564aecb2a4e45c90a56ab9e89724ec51139e90792a4ebb46889cf483c9422f3d5daac898cf41e4b4558ad6962acbf051d6c28d869d50b3c9598aa395505895f49adc07d43a2d62cf9fcae7ab50cb177b788b618b12cf4d93dac33eaf2b94b1e6f09))
(br 137
(packet 7 7 11 0xab33cc314a41d568d11da3d0416d5e4fd76186af13a1ecfabb19e0ab9ecac55d1d062c4b71461ac4f656695baad76b50b75587b30c3d87b58aad5e33c7b0a39ee8a2dd6aab5db2697090c7928b12dc5cd05761165dd1c4a4f64a4a2a85361ed774b5f8849520a9a6ca58f4b01f4929325ccfa290924eb55c82a69b2963aed92f7)
(br 149
(br 93
(packet 8 7 11 0x107107558ff05f18e6918d62cf0c78aa12b708e49e861f509479154256eaba5ad449d5627f7d4691727ea98cf4febeb59e8adaacbeca4162ab2fb29b49fc5c93d55ad696c9039883212d70b18aabc8a8b7839cd575f22a5cc5e864548ac1d2113d60a2b171574560e4562eb90f6c76185394c6b9ecb708f4188bcf49e956bd3cb040fa795e8bd1778b847c5d7a790b75ece6961813cb0c5e70220c5e6ae7961c5c2ad2ab79ec56a70f)
(packet 8 7 13 0x15333c49cfe4bd9f37137939530fac914a45c838a93767ad69709101297155b92129715252ff55b1c41d5b8095b8b90156d6f0f19e2841e4fa21e967f13f52cda18a6d2b611e87a5aaca3957ada866f095784fc566db3994cdc24c9d948856791f28e52d9f3755c8407b41a76aa0b499d1267d2d1d1062534733a7543156393f1929fcf48b88f0fa79bb855c5d538a809ce2eaf53a5c54a589d07921a3ea73d5384394e22abd2acff538fb041ee2a54e3e008cae7b4ec5452cf71f55b1e1ec3))
(packet 8 10 12 0xc725e51a0206992ad5762d4c916ebb84c5c225764b931a08b114594b2480ad69657410687a5c044f55d12f455ab265ef72126796b0eb554762a0bd60c568223a23b554eb1cbd17252d3a0fa4bd3b55609477bb3d7e126bf112872c441aac5d9622ee962ecf2504bb7b91584af44069606958d2d761762931541d2deecf5a81168fa69172f68a4bc51c9749d06bab516a2ed7b0964c9c5d88f162ab5a846c5ce62ec4b8b11ce8e28d82ab0399deb6608bb4fc5d7a2bd0115ebb18ef70735d858d15ef1726224af7399395a82a562a5908af14ab526eb123ac78ad1d6e14b4d62e2754b8ab0413a4dd16575788b11ab911608ada53a8b3f96d57cde8e147458bbdd870f)))))
(br 132
(br 138
(br 125
(br 149
(packet 7 6 10 0x14ba9a8f6911e14b9bb4c2eec61768fa5d4d3e1768f55ad418e9d4784f53b55b58bb2f45d98e9d24847b4caf31d42c30c316b4b926b59f847ad461d1c1868fb0962d75d8970f64795f9eb5c2d67a152b194d1e0630d8ecf0ce52425283afd2c13f53a5aeed22bf3d1562c66f032a64dc8f95e5dd4d1f4b5a8b550d8eb7)
(br 143
(packet 8 7 11 0xb158c27d7a163c2ac63b4914ba385ba8e3b4516f4fece14656b0dee0c327d5f71556974d1ee10e3ad545ddf53a0b528e969f07da5aed7b3103db4d6228f635b833d8d9e1464394d7ba742a696ad61ce45587d4fa3a26eab4e8a31469f5e85d9d457adc5599e52d535ba5c58986d3aa8cf30c6794533cea30d6ead1a62bc0c344a7ec6d3a29375d546bd3c93f176ab28e07969a3c629f0a9a5d7627cb169bfcb5a9625d76cf0abb194bc1add6b3d)
(packet 8 7 13 0x33ca5a7b4713d479875313da394b3dd86297470d7bea976b67cc452e632907d6997baa87b31c69d555a061a4ed6d340dae2db4716da38c78ed24bda934d11669d56de186d3b185a99657af440d8e2d254e5b032b8af0b5a9cb526b713e07b81d1d6ea31690d3b4d1c2754339b6867a0cd3aa867b1e3ab1b3819763589860933ea7c2b457a3cf2755eb4c34eda15eb72f6a72d9e8af0ad43b0c19d0e18abd4f88188f5199d862a426c9eb50c3314cea35bd1c27cb1698a310e2bd3e41a75867f04b4b15aa0d2ecfa5858946d32a69f065a76c6cf05eb5ed2274a3968d713ebd13e54d069dbe841d1ca983d99f6da3cb45a6a651ec32950b0def37)))
(br 105
(br 94
(br 165
(packet 8 6 13 0xc32baa6d1c3c87995a1c4dd31a3850d1c4790e6b95da4273374d8f74f8c32ac55a7cf230cab16192a948b98697a6c55a7e5a196ab09ba3a5e7b0677f8e69f2ba13eadde4ada2f759c8a3aae5687508bb25f2b1ee9f0ab3e89bb2c3eaad3e30c7d479e41969f9b93511f319792925e4dcf731a393711f4745c4f90f2f95a86d27f0bb10a9f2624f67211ef74fdf4a21ec30e6eab1538f83aab6c623f7127b7d9ca5c8b88598857a24339967d8f8419645d99d1e9f3c839a5c58863979fc27d96492c28f09b589862c3175d8cb18b7d4f99c1b48fb48794bec3470791ece5434504f9f5561f43eab40ab3ece50ea158843cbc27cfb1f1564f89f2868e292a158c4fd9e73173fa8c136877f8a5136205063aa1e5e14687136ff146ab588850f2832845d8e6519f40f2675da3d3eb5)
(packet 7 7 11 0x568875acf459f0216350cc6d34707b4d89743843a845d85d8bb49a3ec725049a3d7731b4d14a982726797a4c51d0e214cf9313da387f51e5e7bbd83fab41d51f3d55831d8d4d09b2849e9ef393fd4d973714715749b493724b475f810ec3d8543690a106b24d1e87193bcd8ed3539792d0ab479e456c65ea6add8cf254e5a7f12db0963a980ce3aa4ec7530c14d91ed79bad67b2b))
(packet 8 7 11 0x2fcab1363d95365ac456947988a9b2e6e2b53752cbc1f53e27d6a27d5a28e7b0ab3da7c8f89ba2e9baaad4154f24b8da27c8b8239f66eab3fab56225e7f093ac6aa6d1799ba8eaad3451e3e2c447a7d6b3d1293f8972d29f58ab54b4b24a43845eaa5d4b50a1474b2b6a98ab28e972d4486d28d1d50893a2e45c8bd345565a2848fa6cde8e1fca6a2d3f4b2c68ea5a1167f9ecad4a0da9b4bc4be6f2b0f6399561fc3f87f3cd351f4b1479792f958c51027b8793166e7f1760ba1fcdcfe8fa5a2c949ee97863cde562a51711e6d08f2e962a3a5a855ac3))
(br 129
(br 155
(packet 7 6 13 0x2fc5f93965ac457d4758aac16ab14d97e23c7ba5c1fe5654c3ed1672870feff659532fd56bd026d6a2bc26c25f639ea2ebeb595e0cae17a58a6c15e8327a968b157cad1618f2f2c536b513da9aae8e18e15a3aded6a9b2ac9e8c18b59eac6be55e5f2b49adc4bcfe4f463ab556163be92928e87b6a74bd17e9796118f69a3cac7bb5ca586392d5197451b14b1a39262f427596877bab542c3)
(packet 8 8 12 0xa6a86b719f5508f1539eade7e16216d6f3f41cc458cac106bd4385387d3aaf56e2e52b1313e89ca8d0e8f67cbc2d59e33c679733118329978cb55d860c34ea628ecfc498ab90e9d2af1d6795761caeaabf28e52cbb157475b85faec9eaac5b85ba5cbf5d8a3b0c94b3e9611dafb06b72629ed1d56a31565848ea3d9e23aab0ab419ee15c2ed439eaac97535bad67e16a41d7f6513f52d9f7713d16b4b679434f45ad2d6f5f51e562ec9ea6c26d76510a5a1ca49c95a8724a5fb0ca38c7172cb1394e8a15ddee9e58525a5b3c4e5464e52e4e5825856a53c5093d5ba6cc35daf65f2d))
(packet 8 8 12 0x11dad91dbbc9c7fa2e2ac8badc4e62e49dfeb11ff2f5ad2c5e8b75d82e70b61097d863b5323a2f6ee3dea6c393cb4b183f8a161a8c58a5eb52da23f17aaabe96296c32d229b552cf1d5abfe4e272c37bcdc6388bafe4e2bc1fea625e874b8732bd6e26f2767ad696172b50b70e65c98c29f5fa189f39aac9393604347a7ce626c735bd4d6b4b2c2a984f9cc5955669a584ea6c5a85aa757e936780e6794fad4a984dd4d6b3d5ecb57615f5725e117b4d2d5e0cfabcbd8f3728e22ea39fc57d5e96296ab8b4d2c23d8a8b3fabcc79baac5de9645afd872b))))
(br 98
(br 158
(br 90
(packet 8 6 12 0x28cab0439568f64b4c2ae06b71fe798a344cf354d560eb0308f11f2da589322e56f32061cd1aa9aad6f3f0af24c49b4dfe2c42c4d747813e56d34381cd46d79fbcd5628c1b4d21b51aab1161599ba4e565d91d071afa355355cfd6e890757d881a3d5608f13e559c656bb6481272b3ac0c3fceabb12b23706ab0e61cd1a1d48187faee56513ecc56e9712b3987311239a1d56256f323c3587d348399b43986b1cc72510f3278e644e066946aad6ec10a352d56274a3798b7137958979d52f3f3ddf62ac3a8ff2acd2495628ecfcb094b7fcac7dcbe06cf)
(br 100
(packet 8 8 13 0x22c152c322697b3d3afb0274f7659f8852964dd4bb09167f157131562cb292ae566d21e22c54c96ae22c45d2e26a56184eb0c4986b4e9ec08739cfc9fa574b3da95f6af09d5e92b29c4a8af4e889a7527210b72cb5f89d167e43c3d90f024df68b1342a747fa1e2ad29156051b29ed3b45899f52ebb22655e5606b5e9f65e3cc4bbfc879e68f29643d1ea912b4b8977f879cdc79cace64dd4b1162a47335cad1e6d1379083ea3d2f486ea12f3f8ab87e0445d865a23d5222cab256af15639a9c2f4d687116559133da5c87a5e12e6b21e568f36d6d4a1ec43d1e25d6223d526d16221e5154a1662d3)
(br 70
(packet 8 6 12 0x186fb23c09fadaf5869d12e43c3ce1e8f0977dbfc6b8f3449491213ea5c6b9215ba267e16f0398aacc21e655a2423d12c34eaec43ce23fcb23cc45dbcc22b4a30ab5ea248790fb7a947f8ff43a14479461cc2ad7ad74b87311693529b6b60559747228c87aad126d1e643d567f98662d307343d7e2573721e5da753e4ad170ef0310e10f4b5fcdd563ec8f1035f9cc3686b30897184819cc721f47310e6d0e677448a343c95a2639aec21c7379cdc9b8970334aad6ec1)
(br 150
(packet 8 8 11 0x8761cac30ccf39bec5489f39afc155460dac11172dcaabb448c354843aa43686d0b75d98512549f6caab25610e9d16e7b7d8fb2067da564bcdacf4b8fb1f63ccf61e6c11e9cc799f630d6195a757e2570320747256cf0d2f310e4acfb57d4c57b0d5623c2a9c4398713f8ab479b455e568b85fb0c21ce69f9bbcda6a5073438ab5192f1ed2e4e89703da4d5e2ad4628d2e6d3e8bb092af146732750a43c4b8973e92b3710e34c5b8b73da5c9f3e9534aaac618975d8a50f639aee9e9d30836aac114f6a504aaacc2bb156156a53d88f3683d8c334eb73742abc2ed393087bb0c1cd0a5928a7512bd)
(packet 8 7 12 0x4badc9f05b5f83da8ccf39af44b85fbfc4768a87aad763cd4626e7d1febb0d330e6e2dcc39fabc2ea8d0a891a626f1d55cf620649bed9e20c34dfe146895597586a915e51898b0e1e3044f90ecf1ee2bd12c35f8872aec33ec5790351cdc2ede70f55887aec5d8bb6184ba155e595ea74798c130e0613f5293155b0c13e43b0556f387852b0c5590f5dbcc9f85ba95870329613f4b8b90f5d8c32ee564fc7f957be96f2b819457e33c34b0406994add8240d9e4f0b718721a5867cfe3e4fe067b27e5dbfc5b90367828779a5c850fbb8cf30cafcdca39e6ab176ff9fcadf6304750ad4bac42a9290ba7f15b45252186ab95d6ce211743bfc578879c4fec336a94608c13a83fd0a3ecc5622ac93092af25c8f1e63591e7528a2c66e0754b985fe7d528f5a755)))))
(br 150
(br 148
(packet 8 6 12 0x45c5d85dafe7e2fcbb878bba8c2fd4255a1ed39b8bba1846aaac10cf9bc9e96f327e28ec35d92f51ef6147618c716ea3a9aac56555bbd2e6e2dc9797a4bd6ebb242a994bb2aae8703064552a516e304a579d3e1e15bbb8a9cfeb22b6c31e6d3a5a1c31de6294af31c49d4d6e16eaf61a54798a5bceee1265a68ea50a969d6d86a39b8c32065bb0414a7f61b4c5b986bb97bec1f767a99452a73916e5594b690c949ed22ecc7b7d96862a7690c77999365a782beb7652734f1579c8afb5cabbccbbd3ed205baee07692b757b2d0c438cf3d8bb618cf2af5b55d2ef20c9819535d830da75b9ccbc7995e4e4bdbcd8e1436f5dd3c3ccc32857616ebb594b4d4e061e75babd0edb13)
(br 173
(br 85
(packet 6 6 9 0x23c7b20e1ee42d32fa34d5a2ec9fb5d533dc4c2a67b8987b28c3f943135d94b26f4754da6bd16589b3c1ce567d94712ba38a38ba2489c1d762574769b0c5a9a634d4223441ce660afe1ef3)
(packet 8 6 14 0x1a6f30fb5e87dafde70f19e097a14c63ed469f0a37da4c97851a7cf77d9eda634c16da6bf17e10a9f28696a379813e877d9575fabc27cee13e3daf4f35f89f07b2da850ed30f36983dcce3fa343ba1c44a14a97da8d8633c0f6874f8bf0fb338f69f5eb4c518abafc3dd7afb5781ed4abf07b5faf4838f68769b0c564a58b6284f6bf698fb1f6b551bcce7372a61434b2ed864bc4de5ebd26ec3186a5cada627e34c5dc5e96146d39ba850f79a3c28df60c13984952a8de6126fb0f6f3678878851267d4b9131ee5b3db2489a1e1ece6bd5d85da545da3c15e879f9ac9b83da1cd62ed1ea119222deebf26e5d9532eea9c4d377bbed869d))
(packet 8 8 12 0x9fa26ab25e3cc509527b9fbec1a64e7d8a32732f818c328c7b2ae274b054c0cd22fc4867eb5b08a91993584bc84879fa958f2b2be28ab725ecf0e62ae56843b24f7134eb0c839316193707b97a3d92d3a5844ebe9f45c57a26b709f4eb0c25f03478c318630cf7134eaf57621e54d0ec32862765e5b42768625c4f9ee6f8da9af420e5e52c9cd3e264be6ecf7dbdc60a6215737156c9838ab1768d26f5910f5dd0c3175583a8a30cbf08d45a2ea39bd2de62623cc2f546979ee6f4b1e62857a2bcc34e98ebb17383857ade9613b3150c23697375182b5873790aae062ec555a6871315ad2c0ab83d542ab71c9d2da6554b68abaaa56073702ad5e9581869a942950f6514a29552bf79841a1d9ec7958699873717e9bdbc6998f0326e3cd8e2dcf3aaddc5592b13752ddde6c11564ade73f25e958f79bb3df747)))
(br 142
(packet 8 7 11 0x12b16eb50bf8185aafe57552c697bec7d85f946d35e830c5faac7f9eeab2b9f855a7e12155b4eaf2b1a61872baac0e0e2562c32baac0c9796363bed9f470d30d358d5656097947374f8a34bb4ccf7dc7c5f890c9d579b84fd7f555d93743c87aede658c9bc3df62af4716a1cd860ff2155cdc2723bac41ccf6bf9bbcc49e6a08d23cc3599b8196ab3725e8f2a80f3c4d555337a2a94a292126f457f827e6e5595a5da75b)
(br 146
(br 94
(packet 6 6 8 0x8d1eca327e17f03b489d40d92af08d3dd121cd92bb2520ab46d1c528f3559466d1460e74b193474fa166212b42a8b2915e55856aacc22bc4790e8d42d1e0ed3)
(br 86
(packet 7 6 11 0xb10f4207371a747aaaac3dce62ec11f3761b4d0a8d29643e52c93043cd4264b3c8198652d9e296cf8f825f2babcdc81a27450b1a78b14de0695cfc0c9549eec26090367d2e537d22609fd8469d5657210d32ed5713a390f34def8d)
(packet 8 7 13 0x10f1a65d844c7ec755913156d33dd1c28869bfe5e850f343d8e10e44ac454e8eab699b42ad8e296a311e61a9c40e6ea38c2ab698649a44ace6615dc1c5f9132969bc0d6ec1051698c95d91fa5864aee7e30c58a8a43ca33257729839031e687b1c30cab9ba9613781a96b126ea5aae62d33682ae271f5a88992913794a84ab81add837d0f613f4b13ebf11363a1de6297030b579a1d9e1eebf28eab15e0f36796ca3cad7e20eaf559447992b3ce6e1e6ab87a858610360afc256a5c1d7ef3089b1de68710e11e895db0d1a18689aac44afc618c3878799c42ac7e895fa354a27e7302c9ccff292d420d0761abc44d61a394520f213daed929d)))
(br 78
(packet 7 7 11 0x49d2f21e27c7b3e85ea7c5aaace74b21e0a1ada26965db0c27c309ec498513d9f5760f6cf07d4faec21caf4f8bb3daac7b8579ee7b64b0e971321e93ab62ee260e644e7ea10735dc3d7e21e28d1abf07367ad449ce611e8961aee96f303ce964e42f53ef76192f17af75dd6d1209f578f6bd4b8972527baf54a4fcc726e97bdd9efb)
(br 94
(packet 7 8 12 0x3f9eca312b3d9475b176ff11355a5611352b4d5e5d9134dd462acbb2564dd7e89b4c9ba8eb78d15e58c3db2577451f60879957ec33ed5e25eff0f757b247ba530f5d82ae9328e0f4721ea2aae4aea72928aa592f095a4d5e0ca7d4f8651feaf4be4c924dd453ad6da63ed1712b57844e8ac95d8a5aaf2b07b4f843da4fe51cbda75b2262fc2266e65619135d94522e28e634b69ca6fa85)
(packet 8 8 12 0x21e515daac33ed28915e69ac40973a8d26555b04679921f6af1fed358a1489a1e3d8bb839374ac51a42bbad827dfe2b76355b4c55b1eea156c7087c5de6648fb20f0f61aee8a1cc2fd4221d4610ea7186a383819562874bb4c2859243c1cd427b61aed0a4ac69863cac39ca5e6ab608bb1cc69865252510e63d79aac438bb648bb0bb60a7de61645d946a104f9775b51c1d86850d3162ab1a64bb245da56f3adad6fa8d0fb908d331e2644c7b833d2f5b90bee8a44c89c846994b2528d79d15822bd132c447a2ea31f68bbdc619071a546898c358ca44ad86648519a451ac43fb25a60fac94b9823059f6d4282ada75b192971a644d56c11464dc1f626ab4f824cea8750b3d6aad)))))))
(br 94
(br 146
(br 148
(packet 6 8 9 0x12b25635c52ed260cae07370aba9713a981ccf74509d1ccf74b5db2452eb208761d2d825dc3c5ee6e28e8910f2f89881c1c9bda656137b4cac9b90e59d6198961a6d1e96d3)
(packet 8 7 14 0x4b46981372fb1a857650e1f4510fa18a135e07371438185dcfc508bb5ac4d9e43c57cdc34d7650e1e2870f9ba245da1e9d61dbc5785a83d8bf4fa8cc34e8af55d2e26136b17983d89f44d2c93a6e0aba5a860e0c25a89f4288662b1698a2b4c4be8a2274564844a56735ad2ca996a4be8a41d2b4ecb44c5074ec3d77470acc9e6e5369630e1e14726e89b0d344d8a4d8c3fa7d1331698bb15744b4cb09615668f4b89c7c648f30e6cb5a8b793781d5ca182956b1fb0d2e9a30c5fa8ca18c916f30aae262fe06af10a35de63cc53adc4db5e06b514596a1e7994344aee7e32440d9635d76146b1a5ad59e2ac55a7469a1435c42965772d0ab69847b4dee35c69d8c69a1e575da3425ecb0699ce3eab3aad5833d))
(br 154
(br 123
(packet 7 6 9 0x29621ec3a2c5c5a8a3324bb50cbc9e91722e4fa1e9230c3d84dad6f32f9bb4c2a74594830c5fa8d3b5b16a1477950aee5a27496a9345a5c4c0c3b4d4e8654e260af472da274af1ae97b4d4e6e35ca30c367852d1d471314b9bc3e5210e528d74bad4a594bb4cdc25d76a3d165efb)
(packet 8 7 13 0xcb4bc4e8f328e6ea123a939276588ebcd46b52265165a28ac91133fcfab5a591335df6bb16a44d37518a33ec2d626af2562ac51a1e961f4851a82599457a4d121467dcbc51931a2c4cf6d35884ae97791920f28f1cd3a2c4a3324898fb51a74aa28c58d3439a756aa10324fb133eca592f7dcc68a162649f56a7514b4ec3d77470d3b18af26246b4eae1f73708d9bd9c699763cd0b7d51815398d7e56bb1a7574fca3869a7c69d1c398bb4fbce2e2f23feea9f13154eea4dc58aa75fbc9d4b1865976cfbb949ad95f98df6574b5a89596f5acc4305e6a72be52ede4aea6bb87cf419e962574b43d9652e2652c879fefb21e21ea57d85690f7d9865a3ec4ae1f6d32b0d5e255130a9a8aa189cb47f8cfa3a7efb22e25cc37dc3d760a3b0e8b130f612f5d5683f90f070ea41e72972a87b22e9742ac45a44c50b5795a4da729))
(br 150
(br 148
(packet 7 6 11 0x10f03fcdc87a8dee551123ed8610f61bec56a1ea37b92f0fb40a8c41caa50ca1864da60e5597a850f5da545dd1714651e072f9e8af35c518d32bca342ce414281518a342aee277510fa7816ebba7bec5c5f634d93678982bdf6f7206c90aa25415c7b3e9556ebba1897bec2ee5f430577b8cf6492f2b7535dc4eda28f032b697d0ca98b3cbe8e27eadd1c30dee255775387bee7b45)
(packet 8 8 14 0x43d129502ad6e9544ad48394b98d145191345e8a2b71708946a5d6a2549f8234a99653639a14b1956634504544ad56e57ca395fa1dbcadab3452862dc9712e957dd4e1f3d13d5288b8859ea5e8a4f444d129e92f5b94708150a742ddf73d2ad157626f2f0873e8747d8fb98a7444d465d8fb1f65dc0e5f3d5ab3c28d4a25d0313735d0fa9bec528a50579ba7d0ad312a2dc7309f47a168abb19669869a3dae23d76b544887a5c51b3c2a70f4b851d4e7e95167af887beeb3451a6206cf3c953136d72ed123ecbcaed02b514634c4bab47dc3caaa59e89f43c1e53eb51922ed4232867bec50d96c91f70f1f650e1e4bca1da542bbb69599ed153af7))
(packet 7 7 10 0xfb43c7d879ce4a9cf61ebb0fb8f86d28da6a5137a390f1a697bee3e3ec58b4c6492f7d8a1d6e1ebb9ed14146f39b9f61772b2570328afba393743c5dcac33d599b8a34be8afb8f92b34c678cf8f8b703aa5d771fb1bec33ce6058cae7ef33ed2f3715b7d93f12f3779c3e7ab5))))
(br 90
(br 142
(packet 8 7 12 0x14d0eab70731fe7590aac27f2b5ba2434c8f20e31adcea3ec930fb81ade9a2247f8af69c1d56b10cb3eebe21e977989716169a4c2af2b4baac4ad7669bfc9b96712f3787bceb6a685b9ff5540c26d2e26f2b5b855a5dae21e975dbce7f3d26e93a1e13f9ed54d3958a31a7631454e5ff5b04baee7a3fc7fa5e734d7dc7ca48bf9b9550b1d55fe7d04f4f28f5c9273fcfa935d92b13f95cb42ab77958a3adcdde617795d8c14ab1b1b1df64b45247fd55773f0fa53e5a53df72f2c64b5559fcac9585bcaeaa4ae5a29f2f7dd1c9592b7dcf606cf)
(br 150
(packet 8 9 13 0x55dbc55a56b713a1a4d3b2bcc31d2f2a72b5ba24161468ab9fcad6e09fbcd1ac91561e67d2badc8b8e254c9b5bcad2f3d13e1769381843cbd961270719623e7aa569843aaf3d21e5da255310f32cbba192f81aae8f1f65d8a3e0e06c75bbdc25c41a947995b9ba8c5b8a5cdd4639448a58977dcde7a1e66560c79c9c9f887b193d11f3f53e060195069d9f841cfd8e8779cac41913448958bb89b1c9a14a1068750b1de644c44aad461f42858e4d549a6ca24ef324e276971324f571e63ce4e23d135dcad3e2b6c1aec58696324275936515b3d659131453ee0d7703087227394096513f6bd84ca1ef4526f47c1bee5ecf)
(packet 8 8 12 0x11314b4fe271f14627f550b147d2e06399ee8f85dd1c09b5dbce8ebf44cf7c6a748394b678cf8f91f19ef7c6839a7c33e3f7d4eab48991320755206b0d2e7e41c9ba9652ca59a5763fca5c9eca296874dcaca972758bcc5d8ad69981053a7d9f61a5c4e8e51c8f226cf7b8b73fc55b4c5d9a62ac16eabc0d1e97138fd34226bb5b9377985dbcc398ab287033cc908959ce96bb46adc798b15583cd63370a75592b819e74b5b9b67e4bc818a5c3c9fc0de64ad032570f10fb7d2f3a8f21e0a779e06974310f6594b69c7d4a28eab14f0360839aec4ade73712b478a38fd2d9f3d)))
(br 86
(br 146
(packet 8 7 17 0x4a4f3103162f35b929162f361a84ab1ee0a3949eec39b929252c3063b0d76f38791f27a35c95d1e5abb558832060ba9d4a586af2524a5e6c76494314b64821d861b5622acc92c4fe34d27293de6f03052e52af6494735da71314264a261874b69c7e9a7b18653422745aca845ade695d557643c40d42c37b869a2ccb0f3878f7699921a68bb3a3c40e6e4dd5795d54a98bbaa8aab248195595cdefa26f031a713a6a8653070c3186a10c2c9578f312a2c889ca4c2c9196458f32861e30c8b1166164ac430d42f763851ca4398c325e51caac92ea9c40d4b94bdc7f8ff9494b8f88513e7f07f30b1d42b169a94698ab055aed1b3d13a2a4878787325e89a96f769ca586c10b4914a592ba39753a31cf39b8c713d61cb55621d2f0f64be0689b1d92cf)
(packet 7 7 11 0x12b3ec95a9a30c958879d642ab83840e9a7b206535f6a520ebb1455560e0ab792575552b4d622ec5592b96c0c515764ad8efb67d1c31e6e878acd565626ea504ba94cf9bd5425f614ed15f71f0a75782ab3c156554bc3d761d425caab16987da5ca91a61e63edfe4fd56975d9551a43c34eae3ed2a43e7e7b242242bb558bb79887aed6e9704847fd14eabb7db3cf22941166d52b4d933d))
(packet 7 7 10 0x40cfb20e40cfba698c31df61eda6751864bc3ceef2b698959f62566364abc7d92b12efb4684b9637dcdc79caeaad358cf48798e27b559593731df651c9e9474512e51e5e9bac4a3aef2b69c7c9281fd3abfaa92b969494adf640c51e5a9bcacb188b58bed8ecf))))))
(br 138
(br 125
(packet 8 8 15 0xf743c1ee0654dee638932d3475184e67a7bd4c4d4e626d526084da753751827506f763d1e1f2d0ce579761ec5d9034edf4fe22e7f16ebb8789d2ef4b63caca58beaeec62b430d8f4d29739958f712643d46b712658e6e16b6581b3c5b98e28c51bde6e58cbf15da3aa6f787b0e5ab921e43ca32d6c64dc9bb3c40c9ed8e6f4796b5c294ad0f29d618c752c519639cadcb8a9245e72525397bb0e3f450630f2c3a596313e65d2da631c638b1cd456ce5a6b11862c5a634c58e2ec39cd2e3eff15351ec62929edec67903a38a4cf56eb516a5fb1e5615ec31434a94667d9c2b8a3b182645497d3ac3292bd9eb4e6f1d)
(br 129
(packet 7 9 11 0x25ebf0bf9787b07bd0d6b65167176c74b8ad2956b2f96b3caeaf22e44c9f53a0f29d2a43dd3acb25e3166ea35f93718a51e6f2d1964e6d72b55b0c31c61cdd520a55aadc5cb3c51da6c396b5c2754a50c2fe6ec3b489d296b597d142e57997863aac2acb99fa8c2dcb99fafc18e5aae6f258cb5b0cbe5b1d)
(packet 8 8 11 0x25e5dd9f2712763aac8ea4e4bdfe0bbd859f279685cb3c2ad8effa5ad45c9455b8791322bd3a28e9d41bdd870f07d5c8c508762a8c4e4795697d2fb394ec7c23e9211737518bd11e4ea2d7227423d16ada2c9d862934513eb8ad4a09355a8b55c8524ea9d0ea52562ada2c9c6186915b4115ac3a287b02f8feab1ee72cb58c7dfed329616b4b43e862872d5d88bd2cbf17231c439e42da799ac5e965fc3d86147b0d2c5aac45cd4c0bfb2cb576cf28e4de6a4dc9bda64a0f33513714b53b4d261e1827f31cd32fe5ac393831d8b2d16a4f52d61b4e3b2b)))
(br 129
(br 142
(packet 8 9 12 0x23cf32b0b7a9823d26cf5c8f328c57ac5573f18633cc93ed2a9e8fb9795512f3db258a12f64d7c25f8164d5411e51e064f1916e192ab93d054a1e73f107558bf52854e0eab16b5660ef38cc9c1ed932f4e85bcbc97816b4ec66eb2779c1c23d6e504a0dade6324a984da56beb70d379c9d573f25e11e8b15a793a8fb4fc64a2d4acf5ad140cf55c9ec249d8e19f4f29f4729e33caaadee73f2a64fd436793fa3d9d4654c798b5afcacc19072a6b7c5a573f5f82d6aa1ed4363b245a85a94b4363de4a19860bb4a96ab967d865f2d)
(packet 8 9 14 0x2a6a514a67b5d6a2ac5eb3c9fa6e67b5c09d8c904acb4cb3a6eab5eb0d8215e61ab430d1e192a525e5484ad3592c362a742dd5eb5a2c944281f682cb438cb559434acb08cb2f678af25e9d5e82ae0e07f5fde54a13a8d12543aad82bd156295325356164887946ab19f6d1e655a9552c56189f861beecea319ef70b7579535d92905dd4e1f3d60af44582557ab73ce7a136f3a7ad5ae0bb26f1961a3c558fb5956e07ba6b2428c52cca28f228b0773da54d217e22d4665192559ed4aa961b144aa8216f4164842cfc658529965ecf5cad68a19e61a3c5d95e53cbdd1455b3d861e6a79535faad2b52b1432d0e559e64ac2ef072f67ad4a3855a1f47618f30f355ad682182c305951aceaba98c12d4bb97af64f2d))
(packet 8 9 13 0x9c9934518658ab46083eb054632464842ac5127d5aaf42caf35a967a28a995b458384dd7b4b60c940ab1aeb179ad67e2b307a2c7430e8a23af317a62b0d464754b838f330c79a5e5651c62b0c9f88924abda3828d7ac161d2ca5bce4f2d1a634d8a34cadc5c29f3d9692d1a73fa2aad6a2c52b0d71aec596bed6e0c12e59626b5369c9c4d42ee7b2d7db5d7a12d95c1c959590aba5da6864aca1da4a5851db449d4608d559850e7d9ccd4176fb4a85dbed472d5eb05870f0c16185a65e4964f2d3057a25ab725e67ae4a2897af497b3e5b275a927056583255e98ac36982767214ac3a2cd42f65e16b2f26ecf0939792f21e4bd46855eae49a8bf52852a6467aa58ac3a78165b0cbd9eb5a2cb5f6f7))))))
(br 121
(br 126
(br 103
(br 142
(packet 8 7 11 0xcebb5ccbc19c4eb2c276aeff98a1333196518484486b30993b2d6b3709554826d3abb4593f0cbacc7d135b9370bb2fa757e23f5908997c165168db0a741f57644eb642425e275b34b1c65cdd6b2d272196b997358d14acd3e4e4be2626e1269797b1c12eb18f89d31e5f57ad9030d7a7a4c5a8b50bb4e96abfa7ae4a7cdc5f8a32c458d7d6e2cf030b14dcb74ba3c2b675bac7eb34599c64b782ee5b4f25b376382dd734f2ce2ed6f450cb59eaa35cb7a785ab2c39a5b219bc2666fb)
(br 140
(br 166
(packet 7 6 11 0x4bd16a90bb5c844d1b27a2a7403ed95fe8b0e7095490323e93a5ebb4e9d49392790831e12931279ea2c7fa5a9b93754d94d2297372125c8cb12e8b43c9c93a5b134688b27537116c797ad451444d0964d953a2ec93a068b12e41a752a4256ab120214b93a5e5f4e87dab264a768a40c39a5c304b1a2931594b14eaecea1369d0974eaec7d8ff9892d47d3708361c9e8ac14a81ce13271af370979bbfd6abd)
(packet 8 8 13 0x89c9d339293d24e9ea3420dfeb15a85dbfc99a5a4b56a4cc26279998ff9397eaa2ceaadbe4a9d5e826e8ba4ad49285da74ea7b137518a31929b899c0d3b893d826673bc88f4ed1586bd20632e4a1d45157626e4a9d24e81a2f0e11f2584ac6b21ae31d0e89a74638a7212931528b5a9a452e064dd161970326e7fa2d6a24e19dff212fc27527135d92d24f210bb49c4d8e8d03ba7626425370de4d8f69d51af454a0640d6a28e1226cb90b965a06c926e5f88b31d06ff4eac6cb4705ca4d7a4cc12f4b9baf6b20970d68b49ad422ecb3716a24e1212ebb89b1d932f))
(br 137
(packet 7 8 11 0xa3aec4ba4e325761314ba6d2712593aed3a50c26b3f4b92f5bd775b63cb456c49d945ad35352d826b659fb0d8e25b6f5dbec08390ad492b241769d92a62bda3825cbf98af44e825dae9d5ecb69a2eca312e51d944961298851c25ea56e921394ea8c909d46b98f25b2a3435cb9b2a7c1dcc77db0e6b4b)
(packet 8 8 17 0x1fe274ff5aac44b83da75ae11614e4ed96ab337fb24ac87da366a2c46ba753516255592ff998b1176c912dadb1cb18c916941cd697379785f864d56ca9accc4b5335d8c92b22f68f37a5cbe4a26b3725e9a8de2af4d27b3514d58b2e6e3fc26f5992af4409fe20c17a5b41a7e6f35a5ad47f8f510e0839ed34a5a9cd20a697296a746a5eb525a7f94d9baa431deab145843a5ca69a4b129aa96592f12547a744591eb15db264f090b2cde6a514adcdd462dc96d5d7612e4b5773593835d2ebd0976589315590a5a975db26071f))))
(br 96
(br 94
(packet 8 8 11 0xfb131a28fb09dbaa8e5b0f095969431134119b499ac5c43e6a3ecab98c4c939fe43c89cc443d4653c9e8b19039b0e327f8b71478cbec6189b44a04ff5d95926e2865a4d64e28a98b0c29c775da8e1f090a29453ba8e8e4252f2aaa2c9c69986a3acc653b3315944887aec43d763c9d41a93732a266a2d6336c7350fb4dd134d26e0cd65cd61e670abc4e9b2d25a4d444c0e6f59988205fe9509b131ad9cd2b4528a3fe5f650c3a2820432a5587455d8939af3712761d153b598cc7c4be3e4dc6b8d7699561af4b9bc5c12ef5155b7d65a655851d64d79bc7e6a564ab2126bcde3301)
(br 76
(packet 7 7 12 0x3fc51cea56d1703f9762f217a93110390d5493bd490ccdfebb18e3fc8751e265f4bec5d130a389b1e5ac50a122698a754e14b5fd1c0febf0aba09f5ea0b4bd68233692ff50c5c2e4a1a494798c3d760bb5fbd602292ab1fe3fc7fb36922b27adbe02d308da488db7c3c4d828f135b69cde3f35)
(packet 8 8 14 0xd31a6bb0b513d84a92d38b8aa9661f3309bd661e34c5d95569b34b5a4c7c538f53c85da5b1707919a9fa4c7da6c32923d4bb9e8bb0ea5ad263eab093a63473a8ab0819d643337f845d132691344cb68a2e46b8a161c247f90f5c82e59b2701dd570fa3c4c2acff3aa7a5c8a10899dcfa50aad1317a484fae48ba4eab28e1f61f2d1177f8aba3a8612bb127969371a6ab093aacfacb8bc0449d5628b0f988ab156d30893ec3d7249c979a43b881194ff4f89f2267755972bb25a195966992d19a5cc3d764f51311387a055689a4c7e6a8d)))
(br 152
(br 143
(packet 8 8 12 0x30c9c956b11622356e4fd86a30f50774eb4d6221f5b5190f899ec58eaa2b6d39b96112db1cdc2ee322ab19558b1cdc87b348798aa324ad33cac68f59157968559472d8183febe950c34ea8e3255c4e6ab631451b53b19698fb0975c842c0ca33c8cb4ec642746d04b97c6d5ca1632d358d345d8a2aec5c9865ddac5ca4e2ac66af4668a284896d72cd4fb2d136387cd444cadb16920b7ac86bd658b2d12e2456f0f9f869c653513f9a82249d87cfd2b7d5c92d26644e5b4db082eabb4ad5d390556af5b97b4dfe16e32d6333162156955bc3c22596cd00ca89acc3d6ea32be2c458b2ec613997d7535adb4e6f1d)
(br 153
(packet 7 8 13 0x13a4e68b0f28a466f22ab19109a2c3d3a7b18655632137aac3caac6563591625d465ac5f611a3ed0ab990d34b392d548b5b366e17a0cebb3a854b2d63458cd0454a5a2340bebf81a4c12e59d1aa7c3d9616f0f81859d4f0b7acc0efb0f157acc66ea2ec17f5749a76aa955c8629623d57e2f4bf08b19d63b58f5acac5965656f0f9b85d85caaa62d5d62d31ea8189d2e57655c5dd3cb969afdff1d)
(packet 8 7 13 0x2b24b69a18f57051976ab31d132da0c4c4bda634e7e2a427eab63cb6262872d02fecf377aaae1f1d0b9286925255644c525870f224515eb41468f507aa761f354c92702fd169697c64072c30eea34ec3ca5887b0c44936774ec4d7a18e55a2455a5a9bc3c506262ec519774187af58a5145dbd48c8778994587a749c893d563213b5507965a725fd161e5f0bd8992526e7a92765d561e0cba5d56335907aa2c7a9e6ea5c68a2c6a92f759928aba26260d30c342aa597458cd0449e1252e2624ecb26f0318eabd5481957297039c831e578365d16334d58d1c1e42ea103ba96d32bb8cbfe821a689bfe6a2274d1197fd05633d)))
(br 75
(br 128
(br 142
(packet 8 6 13 0xcd32cb10d75c9335da7c31c6399ad7a194517a75ab94328a0fb4fb4e6e55c65b4d725f1f6d7c7a4caba8a50e6e0fb5c8f5589e434d37af89f3d434cc2bdb7d56675926e40c466eb57958a90e6b926e752bf452ae968fb4da5666b70565268fcde8616f1fbd91f2be8fade573f25e4844b68b1f69869cdc968cd69c7ede16e734bc8c9194e92f96aec58893145bac7e56d3ab8d71375ec245c8955057b3517634c4daec5ab345da8d7a424d358a049b99a274d35c8276c29bafce626ab96ba4c7d91932e8a5048ca6e5ab7998b3cdc2046f6991f5ba6c97b5e7f5b)
(packet 8 7 12 0x31ca5cd4a68c712d5ab2432464b1e5f4d17249d56031eaf5b5acbd933584c8417293b28d72e57a2b2b52ecc7ada820c92f69626f4b84cbcabcae9b192665d93312d5d8acce5a6f55149b94515da73f9a8c92f4163559cb344fd6e192465629d5d8c90be103394aac5a666d145d8730f35969823572564a308d5cb357ad39c8c996bd69b1f28a2e45bbd56208d65c9ca1a7a65c244f54193bd5920cd9cd65415e89ebd45893d4d5ea9d17a0c94d8e73352cd612fa58aaccd36b55d99709ad91f55c5da742571f58b4c34d6211f58b4e8acd2eaf52aea18bd0ab65a1c659355e9ce9616355040a6d1ad3196c999c269b17))
(br 143
(packet 8 8 13 0x4842671da2c641571d6592125e9a8516af1928a89ab30f8e87fcbf33395da745c51a979139a85eb2c51889d2512b712f048a255713a4889dbe72bb8ecb4978bb25f379c8a4a72ff27228cb1a2939b79391397fcbeae163459bc7632d31a65bd3726ef5226136b744d263b3f24e8985c9e469bfc93c4e6a4fc9f83c952cd3ad5496ad63a44cd31135595534d72b11122750a4b45d9969d5ab26422f4c919acb2062d59249d1d6582e4cafb5da749b9375bcfc26f0356eb22b6bb0519765fb7aae272d2ce4cc57e67456689bcce3a3d4136bd325ea6bdce0625f5b7fb4e722ef5b09d2c5a7374ac4ded6d71a655d7aff0659e4ac8cb2ed729db5c9c0ff3aaf5a617b650bb96ad54625e4bda696aec3a875558b926d7a9d4a939069ce4969b58c76334d)
(br 153
(packet 8 8 13 0x12f4d47fac50f064d961319212425fe10e504e67fa4cd63fcc94d96e5052d28223e5b49212ff13a5c9557fad5764d49ad154165c5c34d720499ce12bf5e8b3973192ce5ba6cff5d87faec7fafca2824d7e7335d45849594be72bd4e8d32e434d025ba6c5d9414257e1427b69bfd631d11d5f8bf4764216f211a65b93734dff1d58cfc2f53e27d965857615521435d3b2b64bfcaa897a74596aa7fcf59226c42ae5630990835ebf6101776f93bec6bcb6862fc93ac66f09109aa8b7a0a6eff8e884a742750e24c9d3989d7f9ac7f9929b2dc4ac95ce4d62f450ac44d6ae894db4c5e8b927e6acb0b9b09922b284d5484973494d9497faee2f4d)
(packet 7 8 11 0x234b51a644cff5fa644bc1d5271769b247f9613fd1a0ff8bc845cc9c50e272f6487fc5c2df4b8bc4c7f9495c8ff84c9e6a135a1c4c968a0d2e6b174beb649c3fe4f090ff909271732111749edf099aa3425f0926cff8b92f2974389a4ec9a6aec7f81171364ae4a1bfcd62735524e1ff2f49e32177433ee276507dc4e7e93844d945db36aeb549927232ff818a6c5d2f066aaaffa0c85eab1))))
(br 68
(br 166
(br 142
(packet 7 7 10 0x12f176117b7aec55d6ec789cb449d3f9b8bb28c5191355ad65a1571314737044ede3370a655dbee731f1fe3fc7fafe56584b0ad435d3a8313abf968cd0cd126b16584da8d6eb527e28e12bf9b8a2cb490d842ed2b857dccc4fc90ade5a2573f9b9375f85ba542dd2acd26ec721247d2d4aaedf701)
(br 143
(packet 7 5 11 0xab1727f9130deb94eaec8089b13f6b0cd99b2c2f53628d5640d969d2d73f9ccdc9396e2f49c866a36036309c9f626325729d5dbec234ab32cb75a9462ae14950dbcfb13192f55dcb4b1a662ae5a0ffafccc669f7639092b0ffafccc7d8ffa4d8e7219a7fc844ddea7fce60608558ce41cd564d6b2d707917b39acbd44f82168b3958b3602d3)
(packet 8 6 12 0xab0ab5ebecb116f585f6162cb9bccc2548d5585acdd633d0ff9e85ab5c95bfd92335624f42ec2ddf6855c94363ac613210c9968bb0c1d264efb2721765ad86434ba382c592b714e55c9ca5a4e336dea30fb909495be4ebb9ec4c27c9b418b13357e29cab32e4e2d4285335f8a2ccd6e8d172b1518ff2c74b0ff5093629c90a5e5d37b245e8b9a4bec235925ea74a197f0922616abd849ea192f5157135bcb57652490ac4958d714bb78ea8d9ac04172b12ceab6589abfeaf3d13e16337668336929f7f8cd3fc5ccbc9b972b1058d753945292ff175a4ad61d6f27d292a12122f4bed746ccda717)))
(br 173
(br 142
(packet 8 7 11 0x5aac66ecb19a274babf05496a8f5892d5263e283335f89b18a26d9a735bc3c5c8ab9f8c52657e12da4c7ca287dc7ec650490cde5b3323e359134041f9231f55cfd6ea304e542b11f6b7518a34dc27f2ba0ad439afd2644ca0cac4b6133721e4fe2739558bf4acfb80b1c4ce2e23f6f17a4e63f63047d8d6f337d81f6bda2c245e54e14f3384ce61e2fc44d56770aba08aba494987c5c1f62697b1c2d4ab16a55a8eb29082ae931f89ade5abb)
(packet 8 7 12 0x2932f0b92932f5ac84968698f58790f89ce63e44c89a7ab19085dc7c96a923ee731397d947a94b9093710f649634dd0fb2ce52d8f85dc7c31e7f139790921f2d1465dcbc1970f9e97590ac62f5904b696bb8985a8286968d5fa8c2d357909634243f998a5d8d2d050d2d5709a48a4aea4ed2f125265ebb8b855a8c2e4b7aadea484a36bb4c69866d8df644e5abb8fcd416eab31d760bf51855bd5332d3495dcd4518ab09e9cd56bb7acb62e484c50519175daac5d946c762cb62741))
(packet 7 8 11 0x13989b24928a5c962741097d967208363d9e42506560c789a1f390c552e274192ac42ae264248996984a434724f5958cf44d57e2b2b19082de132d8789b13795afc9088b4ae6eb78eccc0a2da65631e5eb10fb668bd93d6493927accd61250c516ee5bd244ad8e1af270b7b3c0d57410acb5d5695cde3b012c219afbac851aac335f6d39a851aac2aeb337156524ab878a3146ab9bade3b1f)))
(br 61
(br 166
(packet 8 7 13 0x30d935927a1773364bfc10ab1324c7808fb07da15622748564ae464bfe67090d30bf31e5618f5712dbcd165e34d3f9ba4c3ee5e3ee6f59808b93fc34d727fd5c19a931015e89f32d63593fda63fd7f3799c7435e0628e1924963853b1c53d727faeeaf5b212285fe425622f496b1c6bcde034b97812b4561c0429e8b42845a158625455e8ab947602c795c6418b476194727a62d2d464bd2d296316af3d062ecb578c921a5d1d771318614f2b186cb818b915b55a327db0d462347f8c33fd13af85152fabd6e329d0c9898276aeab1ea89a84ef2d5d8ab09cd168efb0476b29bb79372e4ffabccc136b113667058a6eae7715651b5e02242778cd6da71f)
(packet 7 7 12 0x23ac555a8c23e89b242acef1d5485e8d78eaad4643c4d88b3b881c7d56a917247d212064e63e8755a8d6226c7d88564d1c25a8fa06c9a3a1c40c4ccd50e23eab3edaea34eb0c5093743d5223abd26ec50be4758a7751afc282b18795b1934504dcd7add6603358f97b2fa7f8ff2e55918b391655cd9a31672779b949405af5b8eb4c5564a878558ab7fc758a59454b2428ec995c9495c7602c7))
(packet 8 8 12 0x9c8ab34d92a2d9454866ce57b4d1375b9379cc74325521d41a6d761c7642324519561567f1328710ea361ce63e9d21e22621f2d84afc23e9d4389d55b0d5243c8987ad0513a4855b0e720d6c34be12a35eb144de3a24f4d095a4e939ea4b6524e44eae5157b598491f02de1355aba3e5d1925597e28546698a0a8c5f9470922d96422f4ff06b93aac7f87f28d567712b8fa1c6691f2e546b712f8992710fb2c968ec79cac449c638ab31e4f650c963cbc5fd3612146ab28aac921a6b4e3e5ac4de3f592aabf05f9cca99b8a0c9d8e29215349b2cdd41b58d340c5258f27acaae3b01)))))))
(br 132
(br 142
(br 103
(packet 8 7 12 0x1872b0bf6594f516572d19617ecb998bf95c6429f5795852cac14b2fad84fcd6a595a865a08328b0358cac4584bd5c4dd16b195a963225b634ac29aa520d6296ccdf6c71294d54249c2de9e2068daf8cb4bcce3216e4b92f96ccdf62849389712f4599c645147fac666fb5eaec0e6cb9987fa5ca79ff03959570bb3fe7b2718e938abc0e8b2b1275d85fb2c5f8bfc5a4d7216549d3c50ac58e1033ed3e8b338c88f0a597b2c32e5f7b25e49ca7cbe036309da7ccc2ec525436197d6c4fcd790cae5a4bcb7873b381a5262fd7aff5b8a7a858e2aab3a5c53e5a8b6bccdf62c64b666fb1337f85b9384cc96c71337fa5c5de432749897127498acd5e662d45cac5dec625c3fd3c58c9c15a9316e5daa97e7399b2e6eb5)
(br 131
(packet 8 6 12 0xa125ed343cac9395e81cc399eeab83abcdc50ec209c97763b0a865e09b9a546ad4e6b24dcb0a6a8d0bf0739bb4cf6584d6a566cb440c48439c0d1ad3958cd176ab87381a36861251775bb2cfe1e116c3272d332c234b0a858a2fa31c4eb2d5b212564ad16294b165b36ab579b85f98e11693242b75dd0c6389f9cd4f5d8ac9a58a4fc63863a8576816189717ea30a90d6cd518b7cdcad16f50a4ce6c716f9b855ce73749b4d4b5b96ca42eec64d5272432b698bb49c2eec72f8c983028d568b52851ab56a49c34cea7b1275a8b569a2eae93066d6d461574f19ab569af66e18aab0a349ab43e9271467d0a3499cd02b50a3146735adf407349ad4618ab0d69763a964216a1ad4acb2ee5e8b095c0d7e4fca2cac958b55dd0e42b726e0d66389bd6d469517ab5408b54ad6e50c4b92b5f9fc4feb60c7a1d86566b52b365b01)
(br 159
(packet 7 8 10 0x2ec31c2ea7666334c72073d62cac2f4ab27a22e66b75a89493db1973b5aae4e16b3d09735d5b5716abd1599995794a8657370c52ee7a4ccb99655764b29508468b792aec9993366cdd7b0f156236724bcf64dc66b1d4a514c718e5baec2755b2b15595cde6618b5b14aad85bb16db439484bd4a8b14d29ac752b346692195ade032d)
(br 166
(br 153
(packet 8 8 12 0xc70b2a367a9714223ca153a94336ae2ca94b352e24e3feae930c758b2d4a16e9512a509ec22f613fe7ab50ff6694231cf629ca113b034d863a74274934bc5d96a55fd543fd6e1a6c75292714a61d1a2c45fa96aacd12e12ebb93ad52649cb8b1f4f1455a8b719aa563d7c14ac7a7894a964f55658d72c2c785bdc58fa7e1d7afb1a62b7711f6516b6d33b80f793acd6c5ab0f6d0bf24eb15adc5964e450a4acd27ab0ad45a97e1ec7da94a16698509bafd5493ad493d0d62cbc0824d4a0eceecdabcdc18e814589d26e4deb24bb36aa2844e97a2f52e12e7de1512cd0975dd641ed9a2257a930bd5d84baf512b74a94317e2fd269d19a4694f5b9590bd1aadec2895a8cd31c45d9abf0974d89730cc7458a7b1c197435f8bf4bdf78518626c564eecb3ed7f5566a7425d8e2a56e197551969717e5b8bcd3d8efb66c054b2d)
(packet 7 7 11 0xd355c2af197fcbc6585889566d8da65a829ec6d35282ad62d317abb0bb5abfe332716a939272b68dabcdc968abd6c96b1e6e18e9528a3ab2d2e49d431214acb44b557aacdd9a49c15749b4e4e49e875525e04f63c9e872d0a1b9897e165aabcdd4b291579486384ba96af192c22b6b0b345f97663a4d2a31cab8cb2fd8ecd52cb65e0bdb7b4c0f6ffadd5e6f01))
(br 173
(br 82
(packet 8 6 11 0x10f0974d824af4a112e9339ccc588049359cd27334bb2c998fb13b371622b53d94c3d960629ee6f2f18b0f129ba8cb2c23feab570f7373b8179cc196719ec040e69338a752f335fb3443c99a7b75588979ac39cad8a18a930fb0652857e7b62d866e4cc9b9cc3593750ac52e2ae731573989b979d42ea92a153b4c514ba94590d5e56464a494211e58d2f012f67b66cb65e2ae8092d62ab44b6024bc558b7b34f72d62d866e5847fd54aaa3365155358fb53ecaa107b8789325d423ec35cac30e86234bfa79ed9b2d0e61ac9d4b81de9f2f49b2e66c7)
(packet 8 7 11 0x292cd5fcbcb0aec5591a97b1c6b8cd45cc75fccc146d71fe65b1e66fb05fb14b59980927362aad8e18a2f4cb5acccab8b12b32d7db1e7337058b2d6a0eebb628acd0c5acf6ea2d427b375aac450c1e49b5ed654ebb0e6c79cc3c0eb01638956593e588bf32c5c95b011febb069832b5d5a9faaac59a25ebb32c2ad02659172568bd5d2701093399ae5d93919a9358ccd6a4bd4326e4dec61af37ab93787cf44b66a9e92da29374b49bcf4a297196926c21fea29d4bb5685dc3cb7a8b1919669a8a32d6b379cccd7a97))
(packet 7 8 10 0x16acd4bc9c5b84968b2b5fc0c97921958aba5a7dcae8a1274ad2ecd2c6fba18b52b43f895b36c32d9bb1c3ee5e40cfb04991b57aab4e565cd2d25b559b8aba5b032ae9b8cb7d81572749b2cfb96b1e872921e43d9643d7e43c53adc24c9793b2d6a32c3f865d8e5e29c29eab5795865d8e6e0b5479554bcdc29d5665d8c29cb9a5eab5793a4da73d))))))
(br 154
(br 94
(br 93
(packet 8 7 12 0x4f51327b3f21e4f62656c9ea0483e242d6b61cca29f10260b0e2f4b20e20f179989f3044fc9cb613346a6d2e26c4f850e7acd4bb044b8a3b0d1f078788bd6c41e1e53c4bd6cad9e62f4b0e6a1856e9e534c161d2e2e43e4f3d0f63047b4f94b50d2e4b483c3cff1355dbc29f335196b20f4b0ea43d8251d07a58671223ed2b65b3cce324b444d2c41e9656d4b61d1c564951a72f448a3609194bc97a6d2f338b8fb28641e7e41c61844c5d56c5a5d6c5cdf614f19b78469d56522ec3a59074c61f4789d148394f27b3329a2b68d5ad2e2e12f3d27a1ae93332924ce9a14d9ed8d2efb1679e84b96e934b939634f44b88d83d2ca485aad34b83cbe32ff)
(packet 8 7 12 0x43cff046d2d2ed710a7f9ae174294e7251364bb5c4b89739a5ecb4eccc49e7e10abf27d4a2fca3838cb0ea8525e4bdae494bc0451893a26933a851d2e4a2334524e51cdd3e32c89d14ffb2851cde5ecf1424bc359ed2e25d3e2329b6b91913f0f61899c641369d2ae1ec3538d71473725a2ae6f2712f4ccd651c660212e4ed2c96a6f270ff3589d0f6276973751c659ec11f612f0f04b9ec3c92e9f87dbd960834f90747c3d860d612e73c59ff1720e7fc957ecd1750b69f092b0cf2ab1ee621177f892da55b9b9fc49d1e13e952fce6915284be8e8f26ea314b56cf2ab8387b0f6a3133249ac27caea452a7511a10a8d4b963136ff28d821d455b0e0f171fe9b8ad122ab296a383c9c2ac4de96a383c9602d3))
(br 102
(packet 8 8 13 0x28cd6bf182305a61ad7ec5044a5eda0e65d087bd62f6d5c907494a5c9cb4d25febb0d3b494b8794b1ff271ff67a490f0f63bd248bbfc25abb878ff5fa7666810a1878a15f81ae0ebf4685f87b2fd428117e305428d948879371129d51a358a0f23ecd39683b9ec525a68950a044f828d8f0f7a88f07aa253ac72aa5553b29968c7112479f6ff155838b2035b4d0f83a3c8a41d8f2950a3576c307b09faacb52e19683618fb0d645eab5710fb7cb44b98ecb5f84d996c312b428115023088d2ca1586bf0968b2da657335fa4e522b67fa7c03db4d1e699690f22d42c3099cad0f39846a4d3abf1423ec4947195a4c7b5fb1d8aa5)
(br 98
(br 70
(packet 8 8 11 0x14b22421cff051939cd0a1172713a9124e7349b3c93a5625aad494c2ad957093daecb252166256c97cac4b456a454b4b096a84792d696ab83b4c4b52224e89a4d6a7d92724a87851ab64e24abf39a442b5426152898c9c9497592afc9f845d1e1e56e5b1355b1c0c9a3a867e13b4b29e262b7172b6c70730fb136387fcfe4f650d29f0d22acf21f6674eb0d1224487946c31920e6ab4e87309d5fb2455b4d2765117a597e1574b43e26f522631c4e9334299d422877544e1f2d83aec5d95693816c43a2e6e17ebb7f8bfaba7d0a4bc94d2d130bf44d570f96843c156874ed2eaa10e93bfc1accea50c9447f95624f5d0739bcb4ca690d25f8a32fd9e21c1ce973755ca542c1)
(packet 7 7 10 0x20e5db0c0faab2b60e2ac1f645a4e5ecf5a853c4c16aab9685fa5e931567b4ec1d76c91422b65a4b4ad4892d1267b1a6ada4f2f6390f0d631cfa8b24e43e5a7717e13ed32fe6e4b487afd8e1ed56f5116438399946393e3d96a8582a5))
(br 122
(packet 8 7 13 0x594215725fa3494894a54215722e442b0cbaa59e825cd6b90855c927b7cf495a4e4aefb2946a9ca6852d1aa70b946922ab83c042aca596820f2180aacfa4ac2fe6e9695b3092b49c5f8ab5553ca43092f5cb3d1a30c97887ce586810ba518bf99a9449c89389279292d9ca353ac717e2fb3d10f9e90faaa754e2fd9e0a21cd573d0ba44d7e96b3c3a97e31cab96c0461ab2678aed2c1474b808bf43e7b7d418c70928712f0f04bb2d3ebf99a754ac10950a11427b4acb41312ba0e91286ca7d6481e4dec31ec92cf487851d352f1721e4b69a92c4c214cf25b3f8992d55496b3e4e2df3d8795c5364f490d343d1222e4f54ec94b99f3321e5190f5f8b7d0c286ab3349c509a687b0e4209d39a4ecf127b5aae9649d4b07fa589d87d1cada9f2989c1d1abb)
(packet 8 8 12 0xa699e4fe0ebb18e28d77290cf63899c1c28d1acf5dd24808a563976cb08f46844d268d3fc274aab2d93330e62b59701838216ca8d17e65a7446c0469a9224f2f65cf54a21c5d94b9bcbc9ba7c127959194888939d95268d6788d0bf468d74f9cc204a59793e29aa57d89346a5c43d1a5be9e4489709b4bb2666bb1194e85dd6c9390a4692740a247d9764666614b4bcdeb69d9794513a9f02b9f53ac913a31cfa8db2b3c67927978b6893a5ef32f648a5867a4f4b40a7c67a0e33e4e16539c1e428d163a28c79b9378ca4f2f45c065ab5)))))
(br 148
(br 122
(br 105
(packet 7 6 9 0x33441cba2866e071a3c1d868d29651e5a08daacae7aa5050d3452d3e66334a68a6aa587339b92f33430e5f4d17e1ac979b586a5a5c9409745976954694b978a69a49e8934ba9a8d5594b0ab3694b969a418eab5085c9aca5a9cc545a354b27)
(packet 8 7 12 0x2b22ee8f33028d02cd99c5c4954a4fd3146829d1a6da68bec4c44d33a6917bea357628440a8c1dd467b2dd9b4b04dac6660184fac7a6ac64e0e6bf0e67b18a11a9131517beaee96c916109da5c96fa142c32c4b0aaa9fa36da52c52d1a6d19727a682c5969cd545ad1a1522b3334ed3e4b7d0ba2ac58a864a2845aec32546db44696b49cdb4d638932744da3418f47379021744492f3da8c564c686540d3512c3256c758a859b3718e2ee2616e1429555b1c56c54aad8ea534863b245354a31d4266afe5e27450b34638851563da5576c90a113a36aad8ea56185ba4c5f9865bd84081519ed7e25d6ecd0a553e264dc45d0d7b558bf226ab336b6c722633533448c9127a1ddd2e284286269395d33678a3861c868689a8497286ab286bf83aed1b2d))
(br 102
(br 150
(packet 7 9 10 0x142142bb2034d4a80a142ab43b4daab0c41d762858a56d4d55422b168e0d649a5463b156e8d20693826d1abf10f33b0d3a2fd262866b155adafc30c619eeb61ad969d83880d6d432f2a1d9463893b289d61d56662fcd3077448c1468bf2c2c322d2c7b18e69a2d8aa5)
(packet 8 8 12 0xc3085abd5424d4695835a06a361a3432e9618a61d5d464ac46a0e06a5146206062ab4d25c4c6d2089b4cc6ea1ec49eae97aaa1451b15620d70320642a0c3f8b1248b136a4c0a324a2526c552b4c30cfe2fcc33d8c34d83fa0c52d6d970f14a4c452a3d62112a327428c4dade068d01ee66c76592b0b39acca0fec595d2c1272b469875581a957e13652e064cc99cc526b10b99fe6e0c33fcde9665832a1c81cdc5950f3349a95a61766529a43e7e2ec9747133699339bbfc3d8a32257e4fd768125e06bd66d32fa68a7887aacce0e51d3f08a32d027f8790f41c3fccca5a0e31e7f732ba1976924e9a03544da6b3039bac424e66a596920f4d20e2fc58b2e66876984da1e1e116c329a25643b4b4cc70935f9336198f03043c0e664cd26cb9ba954325))
(br 98
(packet 8 7 13 0xa90ad83b4c4e8f61929d83aecae92b1a61cd0a176bf4ecceaa52c4acbbae8da14f83b4c69cbd0a8d0ab5d85d41d929d50d945ee5e20e1768d5fccd43aa8acd0c9fcae6e30c3ba9464ab49795d9b92f98b4e97031f62d727698b714a39839a95221cc32662c342b4eae2fc97a6e2ec5588bb4dae4ed381cf4558ab6985f887a158629f0f3e8711394ed9523075d8ad9570706d0da38a4d56273135bb1c30d123249d2ab0383aec096aba39330a7a977989ddd6ec146821c9150830cdb550c936cf493d849249d0f3894b23d5ad308b2fd13bb8f651cbf44d1a56e5ec71463d8ab2dd450a222c73794685b90f1947351a4439863adef28d0c7358fb20e6e8b34b054b2d)
(packet 6 7 9 0x1636f2a414a7f31c3fa1562d321ebb0a59993329499c1da64aca5d0c6990e59087cdeba2dc87a5a86e6cb093162c750899d3499d545358621d9f4b29aaab1d9229a1627fa5cdca5945b3cbda703))))
(br 166
(br 146
(br 153
(packet 8 7 12 0x81a1ca1d1409da5a1c9b5aafc618875ab4c34ed62636b50ee228454ad423d6a50b3543c785a85d20eb566e15ea0b4dbc932d35966a842dcd7a58a10874365ad607370bdd8483a0440a353a32c39b0c32cfeb19b82866e32e0e9d5f84da244d9ae9d11265cdc1a6c26b88d33ce74b5a8b11462252706b50c1d768f03486947a2576ff69af465937639311fe32c4b465d560e6b4eb341cc97a1d96c75f89d162cb0ac8c746c0d3b2d13656481e0d973713a4dd621969ba1efa0cbc5d865f4b5a89321c508b7c9d962851ac716a4598ea769a942c66e196cf1861dd967b568cb3fc568f553a3da612f7aa2d8e57c3d9cc9b0a5c1d1e57d8ef55d8236ca13a5da369632d63550f55387ac9d8e04f4eac458a3d96a516252c08d0e69d41966cb212c6aa14e8b6bb3d6ac9)
(packet 8 8 13 0x31c97946bd2c20d2bb206b0d2e7e4b430ac947d2cc797ad490aca468a2a8c9391a127529ae8397a2e964858e574aac9c31e262875593dbc698c77ad14698b5a5cdd6252ca5c4c5ce3225f45a5861a76be2d4b1a4b3c4b692892de5ae7e4b4968ffb9cbec644c2d6c2cd1ce97075dd1c59c909ed763fc7fad7276992f2f6559677fc9e320b0a1d9e33daeb514e6bc4c6056b27a596b28e67d2c9f8cf7a867a0683a5b5e6f3d1691ae2ed9361514a18c1aaf160b169da434ed27fa5cde0652c81d5418ec9b3aab3f838c72fc276c26389b5db265f01))
(br 122
(packet 7 6 12 0xa163cb49e94b29701518c30e666afc518735f8cd16235a8d874b01fd9ab19b8a3618b5284cd5fa6c64b2e6617e0965ca5d93334b5771714b649551772d2c34ba39370b163a962c66f3199866992bb1a6116b534d561762942ad4e6d2356ac9b0d545a8699b450d16b546d2c08d64a2d6a0ab6b8c4d9d96b558cde7b27)
(packet 8 9 12 0x8d156484e626d2ebb0bb63aca11e3ea2d3acf11644c89a334b232fb1f644cfb46adc63a844de5e5ec9bd2e4e3ec4ed56428b67a9450850d856a07b39a74b522e27e66b75d816b4b97a742d543270d72853b136794b4be02bd04cd2a9d5da020fb28e14618f630f0b5525e5fc5c61897a5cfb63c054a1371764dcff99b4d2a5ac5c2d44e92a5abec25dff4b5dc9c9387fc5d7e2af331fe296ffaa9f72180a94658a593893a15720fe6985aa6d1b33157a588f2df497d869a94a5ddd97279bac67acd)))
(br 172
(br 163
(packet 8 7 12 0x33c09192a4c2b65a6967ad45a9276789d33e4a0ef2510792d965ac513d8985dcb60e31cb567bd440c49d26d30fbb092b9bb367a1875526f5d2573d7a861b1c13347a859b0712734850b0c87afd9a2baab24f2b63dde4a4bc92afc2fdeac318e30516928b2a4ec113795c94d22852561b3c519a60c77ddbe4e2673726ed312bbbb1e4ac596a942ac49df76123287cde7a0fe87887d956ebb27a4f43f915829d16a62cde5a2d42d499a7576cf1868094b0c362cdda608fbda74a5d8577079292f087cb576ad0a72acca1cd6a2ec1f6955dc3e5ac10c309d4889d2ce4b6f67961aee0e13a5aaed9f25a2af403ea267281ad445e6ecd9e8ae89da28bb14ab543e7a55487b1d3d19e4ed173a717a8a10cd5bad42fe56c724e2f6964cc7ad157612750cad8ecf0bd55843d3a087a3cf2bda2b0d762573766c1e4ab1)
(packet 8 9 12 0x16230c9bac6660c351af68af514a2f57613ac112b32d3aa51453157a23c66a754ac399cb45883aad4568ad4faf426e6e1694dccdeab14b8b50d79b95635d3a9f21e515a655b0d824cd2d127bbd8462b4c56b34879961ccd326ccb4f87334c53aad86c152cf42973344cae880cdd63217a8b518e46441e976145a9489af44dd7a52cc75282f5771762d6c8c8c55094528b494657a292c72c2a4c5d1952cce5a0b55e8b52945a90765b253b4b020f0ab51930717e67cde962d4c7b2c04b394f0875f9a6cb638afacf4525a63d3cc28d7c5d2d9e0bb69d1432465b4d8f4f05db254217ad3176c947a8b4b83cce4a25cbb0c96b8a5176c962cb47d9259692724e65ad493b4d4a56c9298abb24a0cb45cb64eb564a3c608b4ccc699d62e053c0da76792d142c5a61a68f81cde7b2f))
(br 178
(br 163
(br 94
(packet 7 6 11 0x4eaae4e0c952c9da60854ec4c4e87da15fe21e9d28d1a3fd6b2766cf42ee26296a72c2bb26252d82ab93bd4a59271770f9e83364e5a61f3d4e8cf2dc9eaeb0fa2cb441d762273f41d6a17f3320e5fc3ca58cf49ad419a8f8399ebb4e93f4cc6485dcbd6a2d5562ec97ad53b4bb08cf34c838d320ebb5ac65ff25)
(packet 8 7 12 0xae9d0b211ecf4e8912958e8d20208b97b1d4a0499cd76ab8389d31c22d3a8318e97a3d9f2d0bb176295562d6c32749855a2c2aca59ec3e5a16a8d2acff11a44d2d1227b5da764ac527216467b1e4a4e525ae8a724eb0a9443e4a93aec1728d5292714b45a9d9eb59ebd43fe4e4ac2adff275a90f177271f65d8d390bfd9a33498a8433662930574c2c72d463b354231caacfc4ec1d276f1a62d449a74cdaa883a4e32ff92849eaa56c11a7b66cc61ec721e525551762756b3d9094b20f0f92dbc4ad2138d15eab1))
(packet 8 8 12 0x125464929015c8539195dcf53a5104ecf5f68c89d5144f59ab90d74d86ba6d3a335737d28a4c668b53d64ea285ac94fb46449e7a2d64a33cfb19e9796a8a514e972a500971dd0acdb4bed199e94f1771992bfc7a88cc958ea2834e4ac75154a099d25f68ccf4a793d8cc95feb105dbfe4e0cfa5c9c18abb13f33d16b5b0a7412ebb45b1e5a49dea2f418a912a5772d1965e91ab512d9983daec0ce835a88f5db3e969d232ff12ba792da1b1e4ac9))
(packet 8 8 13 0x25693bd4938adaee1e464cd1455d8ab2ed8b0f61cb4263379984db0c4dac61e1018399e8d20e67ac56a2ac9bac46688d0a342b0d8a3fcab58c1da625a891a70716f87bd49693187a75772504bcf5a64b49ca5d762945b89ea5d315dbd6d614b3d2ed862674518e2d53a2ed8a18b4b53d199992180cb481867c0e8a2ee962ec31e5a41d7617e43b3e0616b0120f7b0878390781a76976118a40ecf4599c9467867cfd1644d2e16252a147aa5da61372512eb514ec55dcf65e4c430e672d19e9ca62176cf1767b177771765860e2ed9e2d57af5928bb18f7516a93845a95874b96d1ee2c9)))))))
(br 122
(br 135
(br 160
(packet 8 7 13 0xa31823350e0bb5b2665f6b6cd066af6622e6b667698b596b13296d6efacd2d628c8ac15ba6c9c85c8909ccef5b699211332d2f582ab060d1662262d33063e2d44c556c19ea9c17b2518e1c50755c856a4f4970978fcfc8fc945a64a28e67a2925638659fd321029b514a38514b7890674dd1e6ecb28ec73ccc59ab105ac7496d1458b1d162735b25a9c889cb60eb5017c9f2d4cb0556c50b79682fd6d2e4b49087f2fe5b478397707f3ecb4bd6095b23e792868f83e8c58ea66b6112972ae1f6b73d48cb496a0eb507d9684852d3ea667ac1be84c4f2cd0893c8699593cd1e4abd085a38c5379254488919a799ca348f8214fa952babf98889a265ac9a28cd26a2b611d8343becf44b88dad8999fc7c4aa6a9093d27d6b1d5c91d066a356f2d1398e851b0e5b3313946a7e2c42151b2d98d1d8ebb)
(br 142
(packet 6 8 9 0x588c752ccca1a6e99266ba84ce6e99accb444e5b490a4ac56a2b69fdf5772127e4fe3e2b2c7999671a6564d33cc7c5bb1c698c51a71f55853dd42869f592b2b75ddbc5ac69d651f4e93d62cdeb739)
(packet 8 7 13 0xabad8bb62cb5210a2d3d764b448577431715dab7459e8c30cd4ea5b5999cc42ec62cf65a44d3d26f2d20ebd9c85da449ecb49285d99b392aac1a2af66227f5d13a275769f85dc1d9339044dd59a272cd9b83351b5b2d727a2cc420eb555850b358e13133a942ecbe994ec86ca0e66187b1316695da69b16a6093d0e67769aac24b39988c748490b0d4a9d24298a9c9889cd6c2258e5d13d4ab0e5a0774ece5315eaec669379884c937aea744da7e20d3acd90ac6b3470acccc60b165a30c5953a2ec176bd469869d99dbc2ecab8fcb6720ee899870712d0feb2b06de9913f060d0ed29f8b4b06de995dcf45d8ab09b2ad865bd769960c7e4215745334668649836ba2aec52e433d051b34bbb5c7e6335)))
(br 129
(br 142
(packet 7 7 10 0x10104eb2e5e2e54399c849f81b6af294f6424049ec849fa3f39afb4c55ca19a66d9088fce50716280cfd6b4127e9792f4feb219f5f09fd653ad7141af9315494dacb1e664fd610b7a694a5041770755d0d33790ab2bf2b908b531e5f498093f25e908bbaac90996a9242bbb0d0e532d)
(br 144
(packet 8 7 12 0x45cac4953a0bb795acbc5a99a8f8a920eb5a3cdc5a91f9b822c6996b7da5a7413ab58082d53a83d2e66c72aa8fcdd4a20f3712d5a97730c5893b5d23f2d9ba968f5913750e7a17733838ff1fe1febb46cf42ad770714269956172751573d5393d27a1d17e669279eae49995d8fbfd76c14c96d10a2ad6b3d042db54746c1d634120e186a5052db66697a36aa1b42c449add1a66cdd164cc39d0c67d2cb2899aa96517e272c755d560f374e89b89b9b6aa8d13226e3d86f61d5449eaa994e86b2849592614f2bb585db368f5546c1cba94b133554e8499b67aa5698aac1c50ec22ec931435d976ab77147678aacdc61955bdd1e0f5909bc1ca19375bddcbb8bb67d1eaa50c83e2ca1ddec28d1754bd470b72eddeaa25f4713a2dd5299aca965b29)
(packet 8 7 12 0x4e419a96cc69b330d32ac9797d1228b4d2722acbd5ad04d625a69d3452c48aada6234b10bb469e5395ad051f01061aa67e4e6824fd399bca4979454e6be272ac9455359a97cc455e72264bb66ca429b3980d7da659545252406725be674d1821fd864a46993960d3716ab9b8929e46696a95b4c9785db4d9b310b517369b365608f0de9735dac9293933653735dcfc9b855dd55d4cb068228a97d644deb22d49caad2f64d345b899a657616ac9a293d28f5955d0450d76bd93f17743b09472ef7bacca65b1f)))
(br 144
(br 105
(packet 8 7 13 0x97a7e9bd6c0bfabd6e6e2724ccc44fed64e45c9eeb7372522fc5ca5d335599a749f84bd7e625564ebb07560a5a27ebb1725d8249ed2f5b4e8132975c9775b4683351a28a8d3357261d6e52173374ac172ffaacfe3b0107f4c87faec29e725dcd4335fe16735da47fd2c2fd0e619ff554e8b9a0a642ab2f4e825eaa264b9a5a766aa59987d07361a7449d562745f972554ca349582fd33559b8bb9fc76025a49692da4d5c51eaf2b2836b0619417fd5e675b1863349fdb40d73fb6a36b624c6da0d9c4e51a17e4cd475d9b4cd4c8bf186a7528a50614695752aa45a557a3a644dd569784cd5e3a2acbb17629596bf468832723f619653b55093975562647b5f89cc741473946a75864fc498fe12425d9a9935ccc61817bfeae0cd2ba667f5b5da865307)
(packet 8 8 14 0x2fc96aec27eb7172bb89d042269d96865c1c8384fc4d3a13ec17faed7e089b057effa0a644e90721442adc2aebb4b84baee0e999685bc1c4e851add1a8504ed2e260fecb11a96aee0e995fca40176667745c1d862dc65c1c2a525448a10f682ff5aac44ad33a093f14a54a572d16b56ec3378085284e93fb2ac507474a45889794d042ac12eb744aec296ef4b94cb626296476568b1132d045cde3ab507ba582765aa5ac8b92d21835952cb66a0aadd4428bf5dd8c42db51ab1a0ccc1129d4b66a335595893f057cd343b0cb41176b08b5ad0ec3378ec04528a9468ff4e82875755c7485a0893893a2d3aab0187392caad3b5502f975565acaacad16a19b9330b7873b0aae8d5dd0c5e4548ab619cd3352812e895d98f39d0c2ecc19ce87571873f4cd1b5b96ca60ec7))
(packet 7 7 10 0x9a8abca5074ccb441e024e447ecb015e8bb092aedff1718f13a0ad44de7217f2d0ab9a92b9f92950461a049ca52cd96c7e02514536633329a1934ba0c04488265472f9c89bafe022aebf0955d83da8d8b3f0c5bdcbe531d1399a866cc69a16a52e5b418092f8ec9e0ed3))))
(br 129
(br 142
(packet 8 9 12 0x52ca69b21176295974513209752d144094a9d65d8c5484ea964333066d65773f15919b6b93a7e05ac860f2b28b3fafb4c4fca9167b5a56136932dcb95667eb5a28d325234c3897eb7a2cfd9b41093a5629abb8fa544593aa3126b12ea2eb6783ad422d6a58c4a64b7554895d34999772cf5993c953aa5a2c6495a86256c32660e2ecbcd148c91961d349794966df50235c9b19f7d15626d7649d075a97c50d2f839ae8b33526524afccc5a8bb66d0c5268a94cfd6e5d453e5699b1c9f8c55f832d9f434ce42b716e25c90aad322ac95d142dd565da68a95aa2c2dce2266cb29e63abf2b5fb354b2d)
(packet 7 8 11 0x9f94d0ad93ca434c52d652983894b4e9b4590b3461a5e0b7b0d04a51825eb4d9a1464deca35e9abd8c829a52d1652cd90cb432d922b22f6cf07a08a6a524a54d8cd1432e8b1f2c65065a5353abd15667855d169a53d4d4e4564a9a68d394d160ec56192917b4d6b86397f5925669d34ac93f69c7c296b228c276b2a509d58b4e9a0a599d544fe8ad394c1d9b25))
(br 144
(br 102
(packet 8 8 11 0x52465949aaafc3fc639a692fb2aa31d6a30cc718e5b994328658f669aaafc31d12b5a2d6431e6e07fa2a2507698a90cba5d165e31cd318e2250745da745ac851552083d9d1f32d1572d3a6ac43044bd8355a28b12aa8f8838eb5558d15a61495ba0e50c65c7d4b4596ca434df650ca294afb468ff27e34e534daa8b94fc448add858e5fcdc2c5ae534534cab1aab4c4dda616ad3a4bed2629b6302ca969b330a6cceaad325e58d3d99933266a5a6bed961c45113f5bca49b8b0aaa50e5265252955b9a431d520a6afce64acbf3ed8e69a48ad29abf94a965b1d)
(packet 7 9 12 0xc914a9695b25065aa465a754a156a513a17565558528b933ca52ed856a939b9272be93b2df63ec25d079aa64b5143558bbd85f62256a0ad48ca45b93a994b83ecba890771f6892e9ad52a596c749f9351962e527452569b82b67724e6f4583de44b66e4ce9afb8e828eff65c1d2d1262c4289629383c756ad3))
(packet 8 8 13 0x2fccd1375e9af191ae2734d09754a534566c7c998a91af3f25e3e26e4ba4c83df45a98626ebd4897d7e4dc9309749aa52966c7425c2d4a39ad8d2b16a4b55609ba3eef59958bdb592d2b32b4bc767e05d957358fb142eca317651c7e6abd6085666a3142b33948af464cb68325048a4eb22d49d19759b5a5b1d8392f2524fe4a5052996c7c32c14b697fbecaa97a4a582d39e8d32534912e295f6305a6cba2c5c25e5a7d8b19430cb4996a5d9625d6b11fac92d63cac25da63fd7abb9f9454dc958975d822d2ec732d4b2d83c759b27))))))
(br 127
(br 126
(br 129
(br 142
(packet 8 6 13 0x97b244acf721226274459f489aade212195aac89b24979452ab2195a34f6bb12faaa72336331f0c59089daa8f516eb5192554ea9d1762ab2195e1de21876b5bc3264e89aee8333156698b3c64b392bb6d056244d5599cfc4657a272f11135daf45b632b1c38899199caec227798cac506132bb226bd282b16982eb57a0ac45da9c4e626c7558aa82d71355d5e72f10de5593958c663e2e42eeae089a6add6b411865356e187a6ade4215733a742653abd2dd7ef199cc44fe269085a9f5219c899afeaa0de5d93113a5dec73955c7c5d68699afc2ec5dcc667217889cd1c2c6ae9cc7ca982ce6b58dec5fb2e8b274fe32cf2724fc2d6bd98cbc9893199afeaa16b13227394ce8315)
(br 160
(packet 8 7 11 0x13229d57214c4516321574514fa2c6662b12ae2c4a6a36620d7b2d2429d1a32464abf2b3ad5643331626b8aa9554cc84554aaa6642bba6855d6eb505dd5d6a0b55ddd64f1998cf44d94731cb1976b79785b34cbf057a4d365dadea64bcbf26e5fadca3a6eab9e92f25e2d4b212f5d97543251564bd77311379295a3518e2e3193a8b4c949bc655a4cd76465259cd4c659a632c97a62d3a3834ec72f16b335dcf56315)
(br 166
(packet 8 9 13 0x296f50d35d469b1697311562eda607b2ed56d39cc7c0bb0eeab8fb4d2a0bb55b4d8a4ad1f19e29cbf4e8d3628bf2661ecfb393ab0c2fd4e34d7647d6f2faac849b93799897d542ed873d90897a4c0eac761b4e731516b988c327ecfaa9390ab216629d17612761cac13a7d61ce6aa758f8bb23e4a85d93f539ed0ac304ab3d6e0cea7152cf61d2e7a0bba993d13d8fce5867d17623f3d61b362b1905b947bcd2c6b86da585db4d331f988296d397bd4339379784cb4e971f0b7a5c4e72227312ce44d4b98b3c2acea263395d9450f2304ea5bc674ecc69666c7c19a939bc5632bd28e52e662ab2f163c28b1e14bce54fa5e455d8cd37ad2e3e33c5153b1f8c85a89762ccc11f339d6aa428b7116cf05bc7f0a895a9a4a484eb1cf64bc2be567b629914bc2cb559ce563e57c97d545b86ba74ef6d999f642c9)
(packet 8 6 12 0x1692574b2d22ac8b67d1c0b28f90b151153eda5a627ed346833e2b4b0bb4b99e5519e26e830cfa5a6f6d8a9f56b3909bce62a4f447e7a49e729d67967106ab23e1377b10f6bb3ce41d4f61f5561f50645b3e8f190f104cc7e97159c9152265a48ab0542d3988bb0b15ab3c34caaa7663158c8aa8972fe97310d38ace492849c5672554a5c7ca5a7e89c566319a987884e9674bca2d325e4bd22b58a895a0cd33c627391279c91f9b8a299f390cf4e9824ac2c70a67ce4e34b44e8f19b2af44e5199f847d77250cb93a3f1915f1574b8f9278c88b1773390d1d9ec9))))
(br 137
(br 105
(br 88
(packet 8 6 13 0x51d4b4fc9fcf49f9792cf69a38a5de441c15aabb9d868f69509478fcd42974747e6a23e5ad1e3b3126a496ae4bcadd1c2be8eabb29311331f2660faab83d95170ab5ecd697391659e93d0496736d5763b5703eaac438eea19c82bece0d6550c27d50ce62b65a3c64629193e8b8aee623149e98b4960f5711dad8b69dcfb3f02cb57adde4ee56e7b3357864da42f72510f2f2634bb4c5421e2a156324f7739f9310f622b21b2c1e961573945cb2a4b21abd1c5f93656d652cb573b96546ccd4341)
(br 94
(packet 7 7 11 0x2be30e966b272988c3a5a6c52d2e4e54b4d9392735755898aac2ac59e9a9f9cd2d2f44c7c8ca72465360a5aae0f4926283ce4c226cad12e55b5d731525e18662c52624c63225ca686fa3c66724c44d6974920e4b89745d07a5ce4c224a0ff079ad2427d320559a58289a4cc4558ad4b89745d07a5ce51abb)
(packet 8 7 12 0x671731d0f64c4ce47c8b63a642e62a14945ad35b52e6a1eaf147c6b87b22ebf158ea744cb145093e9c883ce483c5c5c8d73da0e8d9a9191eab98e85a62a7f1163f8674fa34334ce368536ae6735cf73d4caec8e89735c568b98ec1e2a4c46288d5dd041762fc1e2b35a5883a649c9731d0618eb141f46b1351434b359fe0e6baee8e56c6b9ec18b4b988bb9c825ebf318ed5e3eab2722d41ef164cce69a16b4d17228697390d756a974913d4e6962cb2105c9ee9b39adc7d3a2426b07d4b9252d2adcf55e7b047d12f192830cfc57cf642ab628671ec19c4cc1426ba4d5cce7ba685bcf7394ce0eaf14f8b92f4cf062731f55847e72459f49e8af27a0c56d5e2143e9d48a6b3da5d76c9)))
(br 93
(packet 8 7 13 0x15711f55e7a56c8fafb4d99c84579397a933060dbe66306bf3123e2653b395e9330a3862d1eaf3d57c84929455e883e1dea29af53ea3f396493318799d84adce42763e29a9d2db87abcc63af10b18a89ed3c536429887b54c534f6af07bb295eab9cd1ede1879ccbcb295da68bd0f6594e231eb6ab9c91d28b4d98d1cada9b3dabc6454e2a1315fd1c9890756d1660a343162a4c6a6263772beb73dab898931cdd7cb895f5b2be5343d9275f2ae55e0e26449aa66267ba9828d99d044cdea1334d2628cb0cc9508f5192509157ae1d16192a71ae324fa972722a68ace531b893d2e2a9ce6ca4cc5ecc69b5708d7a84f9f4d61399aac4be535353dc1d3a26647e62263195ed348a8a3d151b4111a33ca15fcd5834b)
(br 85
(packet 7 6 11 0x8ed0c456828f9251e31f57d5c6b9314644c58b41ad88ebc6862bcf73f035d264c6b715a083bac4988b15062ac7a394100a75b3ece58f5729258cf45c941ab919506b7159fa2c8aa9231453b5c9a9397ab3c9c8c1a6c7d2e0d7a08ada389d1862aa127251e56f51659cc7d8f4b)
(packet 8 8 11 0x20c358bd50c35d825b29a7b53d2c0cf4c464d0d4f4b35833e7264d2cb6c726647c57cb122b3da0ccc55de255ca76480ef57a0ccd7f5b3d97b03dafe833395abc1935735e961ea2974db299d072cad7789412bcb28a93ab244c6ae5968f1958850d34908a1b2ac4a5947a693f20c2e6675f8ebc40f14e99c49ade66bf8aa2c56d3f588972c415f5babafe2a15e4badc55e2a4548d5085896e4bd5e62bf9982bd1c55d8633d2e4555f3f1261069367b1e32171a092f5e92f14d9098798cfe3b150c963c7c157989fd0623e975b8a717a64a5d7f337887a8c15eb0ca38c611522b4dab99d864cc53d356e8b1924e59e0b199a3eb55ba5c4e4a3a85323263e09fade72c967b1e969b))))
(br 105
(br 153
(br 88
(packet 7 6 10 0x9bc7c1268b16b2cb39af9ee6f1d2833f11f4e49baf455d76177573d92e998ecc498a822cb554c5724dd552e2aa92fc0af45ae6f652be57ec29b9558bc7e7315282594a5976bd9c88b1712d68784a7355928a089719a84a828daaaee2e26b5507b3bd045866a1355dd562f5714b5dd964307)
(packet 8 8 12 0x83c5ca4a2e2fe0f1513241e2e45d074f62b41125608bb8b857aee0e23f390f266a974928e56e0e998acd48f8b99f8d747e2a55c7a87755d332198c742ee0e0b99cd363e47c578975dc5e7a1eb1d14ba6c7e5e22ead0f662862a5c5341eccb073fa3576a1107ad92e25d8a41c45e7ac55dabc29717a6c7e42c90979af152ab1d22e17f0712f1f27252539a9c55434b359392731d2625348ed6e5f1f23a266aa4c421a3e9653ca9d565f154d8a3c5483c5c0936b95b4bc7e7247e932f044c5d25047d4eab15a488f27c8acbc8b91725e2b5312e0ff1783a367223c9723f4b84b3576bd))
(packet 8 9 12 0xa3cd44c68f2f2825883b9ecbb2ad921413258aab17615a7755850aad96b1a3c1c2833110e32d654196555c1e8e2bb4d2ca3269aa1041a86cabd5dc645366e10eb12ec9b81427f1dd1ab19aaae0e21465d367b1708b8ad55da54225f4d26f3554c988ab9ad242ae82f54c94146410e55c1e724e443cbe33651398c8c9da5319a89c93db4cd62ecb5889c84fb2e933526f31087278ce262d7263472184cce5313f856e721aeb98cd94d6139c28cd8ca63695dcbd7b1525e9c9194e62a0b13d6a73123246484d265e25d159cd957a0bdb2cbd921aebb0bbaaa2e25d1eab25e27c12ebbc2cbe322b69d12a44c26625e45d986999caf49e85ca145dcbe322acc52d42d5732f9087b1875f0ea3d9ea999cb269b1f))
(br 101
(packet 7 7 10 0x4c48ca964c64f47060dce4e41c3063353a59353243251f179eaec988f118ec1b183048cd36c6ab938a6893af6635330e971f156157378a860c7c5f95605b8bd056315ab91f23eb16393123a52e9a60c7c9c88b52419c8b5fbc63acf147a496919b49a685591716a27d5eabb4d05620b92a4a2bf0cf5557f491621fd57418ec564f43)
(br 97
(packet 8 9 13 0x1214fc45e96bb29a5160f270b12ae8a0f5a0941b28a915e54b25192eac67e47531057c8632c19384fc5c59460af417ac1b9d357719060d96332fa5d1c1ed928bcf435c4eb1c1715d53b4da5cc452c5d873276aa99a6b06331f2aa5063a2435f282486bf1d0a752e3e4be3b4d3d8b12729786990aec5564341838cd02f99d27211218ea2c608f59e8bb1eb5b9096c8393f0f219e754ea6cfe09910a5154a74cf45883a2b2f20ecd1ea132d74e8494f52cc1ccfb1c8576831394853a2df496089d09d429417aa64304608b93f9acf2bd8ad2de229c838c9a5aa44c8c93d41de8e8eb3d522ab15284aac1ca589941c83cbde2674ea2c908c904d4d62653b2783a2b490a6c9e0f09aa8a72430723b15a0abd7f33)
(br 153
(packet 8 9 14 0xb10204ce27ce2955e83ecd562142b145ce5751628f8a699f1f24f354c57b09033a4d1a284989398ad7c41c4da4ccf1758d0411b499a931484a48b2a4e1248533351317ac76aa4c44c5ea8311d045a3476b990867d9613552628b9155488905daaa7a98d5c429172abd5334158afc2debe18b218b89ca644257e57c44c5e42634b897c749e91f3dc2427d8a57e3a2dc27c4f8cd0a2bd8a5316a4250a6298d2e424f721a691f13914546d253a47e134b212425621094dc7e4355678979495fc9497a9a4249d109a6a842144fc9e9aafb2c8490d2c20c3ea841d6aaaf90d060ec909990a2a3d63a133150cf7ac770e2431d2b6c911d9caf45ea7a52447d495ed965e474c95fe1d3a17b15033a4e42cf27a19c35d9e939096c5b93d8a8bd2424945bc84b28d8386bc859e8313241d92bfb194117ecf023e2ecda4af582f1)
(packet 6 9 7 0x21307a3d2c848a2c77064c460e335b93a4c5f9060b18cb351e23246663470c1a694d98c7e9753141909418e8f1505269e8ab52ca5d345363255b063f63)))))))
(br 120
(br 142
(br 101
(packet 8 8 13 0x454d333433ec73922a1ed1569cdc5ee6f2f025556b5ad8ad0935faf45aa424267b4d8ac9c8f9378a91f63847e6e17f378aabeae2d455e533753425f094e89510949afc13a63086934a9fd7a2eea09d431d3227423abceabf07f4e87f57d9d57150fe2b845d96c22ac2ace7739e8a9274b196333a2d7ecf93d0c23ec7b191f534908126bfb1ad516cf93cac3d866d1c639734f56f2f5d95728e2dc5baf65ebb13a4a96b1f98811eb993a742852a0c68f2fd3abd14795844839aa67b61193390de44a2c55a752a50c22e4f3d5fad59f03)
(br 91
(packet 8 8 13 0x22d9a9327a4bd3d5a9094fc84cf59a5b46b9315a99caa9e6ae53521508aacbc47822a99339ad71b0cf57a2133d1579ea5e978faec4d89b4988b47cbda4d8e09b218b92bca1bd517159f856a2c6391f4ba6e6624c56e8a27aad8a85ec544867a2a62b753c88ac7d5f57131c3ccca69314da2a17b319ecfd771313780a3e4853947c8fd8d7647d8e29b2125f0919e4b8b9212b5212cd45a4ca694d33d065844bea709498b7cf5132132f5daf456ec697c7e66fb1134c5564fc9b25f7b17babc7d2647c5acc422e5e9e84d96b45e1e674d19a1176b9e96b99cfd4e1579e8834f67eab6793127a98d5c9e9879898b44e9b3327a54c2855a49492dcd1b294f69b2f11319b099996b2632f17392b365225c449392da64535022d59b099ecfd7703)
(br 86
(br 138
(packet 6 6 7 0x18e4ce7afb2664ce822cb8594c4c31c2f6d73361856d371f11fb0c4da6226d7284a7a129e92989af5772f)
(packet 8 8 14 0x5eccc506ae8fc4c2f5f7431a62662ab334e48abb5ecbc142bb898bb14ec95a89b0f2bb286ab3a81b49d899092669966b0c898a78189d20679266a2c4c80a52cd619942ee0625ed30a936a53330239fc1dda75b99d5c4e890b5d76a125651d5789abc4bd1a55e7a4bc3348f2b94a6703619d4f74d09caed7a08f39a4c49a2c2432f99a529b2524f67235e4abb6189ecac55d4329a8f9ec0c31d7713559031132324f6732f5daf489913a1aad2e34c9994f0305567abb81aac0bb2f958a1899095c4426aa9d596661af2517628739b290957853aae06759e92b0de495421de86cd94b0cf73f05ecbda62f4898aa984459bd9ac3948579ec50d8e20d9b0308b9488b40dae2be3f13538cd0fb4cca19f6af66b0e02a5))
(packet 8 7 13 0x3364e19b291eb3d9f8cf13d067a4eab47b99297acfd772b0cd12969845d34596132966a95863343d69b3d2aecf5dccc5a85acf556049d359b2901d6ae9d9fcf586041b5d769567c0c13f5dd5e52133a69339fb0c273579fa5629b6199aee7a17614e9b61cfe2619f0319e2ee63335f89fca4ae8c709dab9de529f8af9de671325655e0626d2b99afd4a4f53313a57a24538c75dcfc8f8c31de52a56690334c22a7f09d4591547cd6976984dc0c1155cded26d3638fb09b94c0c4b8aaca526d35fa9426e062849d0674d9337da4da615581d5c6d14e29d3d99c54999574ce6a2862a975daf40f69fc0d4e40c498673da85764cd355e8abcc5334fc4fd164ce6a9d0d74eb4dea34cc724f0118e2fcd34dccd4a19c9d18ea109d22e664cd3769bd4285a629d76bd8ab0e5e99))))
(br 154
(br 101
(packet 6 6 8 0x1277da8699109a19434685da7493a359eb5256f512b2250757b3433e122762a2a64f54badc24fe47c83cad7624ea2c544be3213e4c65e7f8ad2da6bd)
(packet 8 8 12 0x33c47e5e9905e8bd8b9ce8ac10a3af5828bd2c5f850d960e127075a84688d243654ec1dea23eb4c5427e2e55c5a53f17a5a5ec10b4a7e962b7692d34b8ac1d7b3313d4e9695e8afaee4a1768bb342865db362e2743caf62b4b6088b06166aee0e2f463a7a0a566a3e4e99c944657a4665e4bc3fca42ee2f3366b042f4cdad943116bf99c1e56c32422028f92f8ab04509155e89d52c1eb622a9911766b0466c1c0a71722b2f6087f2d32f83af5761695ec54559019985593a2f603578b82a74d5daf632232bd2324c57b2f8ab04628a9a1c629ec1d5658aabe8e0d2872caaf0febb5e846af42457b0112784b148c8992f602274bd5dc555707a5b4c8f85d9699fc657afb))
(br 146
(br 100
(packet 8 7 11 0xaf202a508f8390367ad434caf4f94ac511f8988faec33e86cb5a85dc4c5d8af33e12c523e42596b52ecf4539135b899b0c1ed86a75493d16e83a3f135d841d4ebb6291f11f4dc0c40d366788fccd1e44e0ebb17647e06cb5aa3428f2127f13578af34c99aed1e202426860a9d96631f81b2d6a9d06ba9c57b16264bcaec0e1224240d8a9d0c589d149990332e5f09a6895abccb15e65c260e1034aa9c4ad1361abc55b4d4aad)
(br 148
(br 137
(packet 8 6 12 0x18248a2c4555a9b29e263574cebe15f574cd06bb0af6285da859a15e3069f4d5682bd77572af03083d96d3334e8699b47aa7a9d1a6ad139ab89cd5ed24e48a4ac4aed333a6b35324f49eb145d9ea9ea74a6ab4ea2ec4ac3d68abb83dd42857656b045686f1fd76d346b0c3367f838aedae8e51cc723e7ace43d6d745b789cd0e06182d315a5bc0c35d8e306061fc1bc7f61d1da76b15a41d3a5746f2631fc5aeeaeab0579a74d56897b1c978c7a3b4cc230c5694f95b1ca3b4e8a50c34eae5d286d72bf2b8190313a2fda68507f305872b0b716ec34296b63a2c98a6e66a5)
(packet 8 8 12 0xcd4555f57212142cd618ab19e932d69e8214e6a111f492bb091170766b0e7f2b17e5ad1617e554bf30c5536534cd13acf5d841d1b6b2d2d30a540477699074eafc23da69585fa751634d7618249aecb8d5e12cd61ccc668aba4e6e1873d14e26ec395976cd9f895afc27ea595cbc169afcae7f3d14a0c39f9ee7a30ca6a965ead1765545d9274d56823e9abb468ad1768d5b845ab44deab2b52b36124f450eaaafd1426cbb5565f5d2624e59e5967a2b4a5978a566d5e3f03))
(packet 8 7 14 0xad137368a1c544558733c4899c548acf6d229cb72026984f6d3135d9b51af50899fa562c2bb045926a15d8854eda6661af1309fc0d77199eb341a7219980f7499f8569862b135589fc4c89a6e050ab4d7618c130c55a644d3718e6bb4c4fafd3733bd880c2433c7f42abf212fc908c55fb4c6b816e8390a2e670322a524699572b4d761da66713b5833e7e2c34993b0c242afb1c042fe9217f498986bda46193b2181cce56a511f0afd5e3ebb898bb1831f8189fc4c227073d577172273d20f016189ecac8fc0c3d5769e8c18fc4d562871508fc4c80a9a6d5da348acf40f27b57a0641c89c5522ad2268f92b2af139eb35322bc3364f0134c156c7242d38f8d72b62b130ada4c0d4b41)))
(br 138
(br 94
(packet 8 7 14 0x4cc5166e4f49ed2e4ecb0bb99c1c898d34dd276593332e0f5314b60889cc452d77338388cd2c69cc4a4a9727659274c44ce0e49d96bf03fb4e9213ecb9390799d2c5bc4ea76509d2d4a5a8e7f28ea2b4c6090916a69a4d96fb938b70bf2123490944d0642526b74bbec44d82c31274789f8994b83b4c848136fba9c267a52626bb99d34a1869b2e960fabb20ed3898fb28634e66bf1a641d77130cb34e964cd135d9a6ca4ccab122cb0a7608af2ee0f1361ca4101a59015393630460d54b7336194b6588384cd3a75a39ac174874ceaa9b1061f45a53f473fb2da61436941c9e945bfc4cb09692d22dc5d80a7b09a68a7a5c25e9f6994ccd772f)
(br 148
(packet 8 6 11 0x11315e44d07528cb14b2fae9f44c8152d383b0e8e0d2c32ec61aa4a39135da64fa182d70699b542bb62857bec83b4c83889b047acbcaa907304fac33ad1c3ed82d752d347d8c15285dccccb1972117655d83133d87ab4e5e24229347899ec15552c868e850915fb2c99aae28626c10a39972f35893b2d7e106979975590a65869d121509960498e281b4aee260af5d9133ad95f62eccb0bb899967b5584592431d425598444e0e24e5ed30fe24eca52c2858e49d9686fb52814b55b2845a9693332aafb1163ed76578209d43ac8440a754222cfb18ea1a7c4d86ad)
(packet 8 9 12 0x2ec579567d0d39794365cf42ed6e34c30cbb33d5d2624275242b75782f87f489745c9d596ad099aed26659793a85db2c4288b65b0d7249c658921965d3a897aed42c315e30d9643ae55a11334f132f1552aa50f13615a5873314365a5e16954b0e667d7ad34b193323ed7608898f51ead34cae65e24c698c37dabc609a61a6474291325ed349ae55a182a1d2c4c95226543212fc1fe6e2bd654dd278385d2fcaadcc1fec2f5978f513ebf063d264220ca39ed7f0717e498548752ed85eb2f99b4cb0a9622cd351e5e0ad2dd1669da450e8e2dc8b6bae6671315e8989f5044f84fa8666bf6084b91345856a5d43335bbee9aa5)))
(br 122
(packet 8 7 13 0xb7a0c7ca0a720c14dadc1929b5eb4e5e4ce2f3113626cbb2bd6e0bb99c1e2e0c3459a74d15b18a57d368a5369652d760afb2a7b4b1562ae236cebba5d3456d2653d76979cadc116a12ad8e2f491698abd1cbd97b59edb4f5d895956c70f655b4c30cc25e9570da3f96e5929ec746aee8a17e8b1654eaec9c9476294f5db4e670789ca440d6e15642a676d838316db075295d16d83ccc97c7d3d4c8c30aba5c9ed2eb62d33d4be06b712b4eb2c2dac39f82353abb27214e990bf42a76aa14a8509daaa66dac39982dcabb6d3d4718f2b2724c8a3dd43fb4d1abb89c1e5321)
(packet 8 8 14 0x47c2de725254b211823ee03191762664bcc20e48f46aed82305960af24e9b1332c8988c9d55a9fc0d6e296b70f66087b56b4d4a29c57ab415ead47b044058220c7b56a94112a76096c4e445ab44091a305422358abb147b9cac6995e294af5b88960de62625646a9c1651e2ec92ad18229c60aed1aa1103a3a5649a02a58cd342454e568a746901257072b54b2161ca4484858c921a08a70754e89944b2c849430eb4d3dab65225e42c640af89d3643410af14d5dd2e26132908ad42d3607295b816a8d8caec991a62129323e9992989aed6e975e8a592f1348430c2f52f2f94c242ee8a578bb176c912f81ca61290857b2424d764b9575355f2989add8b3d))))))
(br 132
(br 125
(br 101
(packet 8 7 12 0x939ed4d76b70b169aa6c71a72f23e2d5298a91d23b292960a699d26a58ec7c47423ab533d35265348e85ac769a935e92958c55a7370b4d6d6a2969a1762ecb5a6af480a9aa59a89aa845867ab50bb2ad6b4d26e23f61a49291ce8624cb1c7e9a16b3d04a6eb3d69cbc0b5b8d560231e534318e8fd36b6a58e861d2caa8b55ae7b1d031c93bb9cd5615b554745863b6794d0c6193d19ac38e856da42fd3d8ead41ce86c75284faec699b42fe3ab55ed362b27)
(packet 8 7 14 0x3248a80e6a1b1aec2c6b6d30b18a8bb679563b1f24e5e8a527e4f64e24e7fa5b0d5f4318631529699762ec56e3a2b71d94899c769ad38f842a4c588d749a5ca2a66bb5ecbc97897a9425e3e2670152d359a555290b2cce53430af4f4b1a6ebd8f86391627d12a519a202892a68320293578cd2965867a67d4d295daf6674d8a8b1a5697aec95b1c9e94f15e53d275f668af0afafa868653c5acf59e2945296a8915e485432bc44a4d6a2d42256a9366d945d95f44c7c24d9a24c24ea73d5796127b5f5daf69b338eadc52c42866b0cff270d366850a7d7f3326616b4b49c40450a7ef333142cda6af46185297b6517ac3508a55fca62ac1))
(br 105
(br 165
(packet 8 8 12 0x16247cb1162a565b34285824bc9c84fd5d4acb0834381ed42afa3c1d621ecab15a5264f2f0f61ed5e15a7b5888d2b5570762841d772f0cba6949978bb2c50183c9c55d8218301658b1035a5e023316a11aada3aae0f175ecd45255a0fead558ad03fab43fc0e6ec39491915b4713756c1c40e5f2928e23ec113357c1cff4d529292532f26e2d62e49c9ca1e5ecb19a1567f56939272cd438aa92e2728750b36cb0758879162970a13f88cd35772f1371474dd1f33a991f16a4106b47cce9a1af3397b044b84ce72972beca2c44ba850e1fc9398597a5d765a45ac9cb155c1c808a110a3c9069f0834f89f42ac48baee8a20c4dc04bb5a883cbc27ee24a67229b71153bdce4fb373fb2d7b15)
(br 153
(packet 8 8 12 0x5348a976bd052d348a976bdb5cf449d765e88b52b342969a1622ab5b8ea5eae214971025297a4dd2558a5f154d84f672bd5d88ac942c63a23f1d2c62a4564b5f0cd928aac76b729080c74a4c54764849e98baba3c90849a959aa147e4b4d3dab446a2a55c52577356683dd5408d94a84f6c5529251420c69724a7f24a9f5db357ac1252669155e8a6c5480b36aa1922af29628336af2958c94618a512966ac55f1519a4a4aaa949aa52b18ad6cf62848a8cd94ab45562aa526a19b5515592d5e52b1458cd2b44d542af29ac9252b11252284b88f50c5429b6347c965e23c31a5d9abd1424a55e648ad1173f92ecd58d557707)
(packet 7 8 10 0x14729a5355a262b165cf48a94d19a55ebe8f9293929a9cc958211da6a3c9c93158d5c9888f9ed4d971f2721574d23f53929210b1162ad948bf1294e4ceb18aa6ef64e49e898c9652b111e9485e9fe9b1565cdc534a6c967a24abd0cb5d89756849ab54b4d8a89ed1e5229a9cc54b1b2e6f2f)))
(br 129
(br 142
(packet 7 7 9 0x48455ac45899e47d3f256234bf92b3c62b7067ac63ecb29a9fa4226c67cac95b34c1a2a5d8a513d5acad9ecb5fd5495a8e4ac32d63398f93927216acbabd34658ad2c6cba6c9c19e5bad6722dc2eed6d72d68f92cfe7b19)
(packet 8 8 15 0x16a2fe522fc95ca48ccfc528bb094a2d4f4b5b8ad17abb65d359b3d1165593332d060cdaaa849bc655a1439cad49cc65621395b95608343ce596b5065ce6a614ba9a5e9b2ac9cb2c6b9471fe9665d845b9973da6cdc9ea6e6094b5967252c5acf42dd2737a6c657a52d430cd6197b52d6e1fd962c461996cdb497e2fca3d2d573794c546594314a3356f339488fb2c47c196cdb4c56aa16ad75ed346596297895b0cb4b2d9a32d2b5f8bf2573d55ca66e59d6505eb3435d27378a92759cd79ed36320fe9993325e15ecb8f8afc86669da6ab4234952c58e2742c55f1f65a9457e3e2ee661762b6535f588bb5fb3d9325))
(br 101
(packet 7 7 11 0x4951d0a2d560e11f52c658f6311d4de9227b3523e8384f6c6b567c76aa23b1923a9bb36a727093a0eb55d8b525e5acd59b4b23e2acbf8a8931267f08994afd9a534a6a6f252aa126a5a6c542fd4a29b159bc756a294b125292b24336d25563a3363e2933526b298acdc588adc5420e2ab15f8a547c5745ad9e3b159bc9c2c56a17f299a880d34adcd42feab298ad2d5e3344992958c558f43)
(packet 8 8 11 0x2333f17e2ab471013db267f2524a4feaa20335a5c1c335625089a94f92c0412eb764cf57a1259ab048ec1ce76325e2b7350c19acbc4057a67c963213d67a96b764d4c476c63344fe3b2f0bf67c9632930cf58a3e0a133a0c29a3d8aadd7a09d58846a742529d8aac6ab075f813d5ad36bf1d14d9097e2f42ded27baf867d7e3f2564ccc2dd2f3367a31c4be3225f19335834b13783c9e6a27aaf27f2f27e2ec93a42af0af93afeaa116a10734064eaf9bc1e3a51c41d42c9202465776323250e029e8c91824855d67c668f272520cf4e92f47c76321772924250c479ce7aaf09e89d55abd8b6564cfe4a22a08f8ad34494ef2966a2c486522dc4a59aad8eabc252a1152b7459292034d1254e89d085358f6a566d555ebf0af5b9214f42bf653daec8f94d07ba6c855ead92859652242afa69ec2bd5aa58eb2666c3)))))
(br 122
(br 129
(br 144
(packet 7 7 9 0x958b0d1e6ecb08aa648a99ecbaac74aa9558a8a594b57cdd6e272af19e97a6ebf09d52b4d972913292835e4aa5b493d19b2f1639ea7297adc4e4559627f9bb2e2a1762ad1245455a24fa1a6c366a658341)
(packet 8 7 14 0xc94e54112bb493d5367212ba08af0bba6aa5934519e53683395bca432539a08c916f4525e4bd922de9b39155b29372720da4cce5425ad2e9a57682c1988192af5bd140c757adc18eaf5baa69b3994c7c32e821773f27f3d1299f88fade27419cc74548cb24a304914cd4cb4d957a34e3a2873727e556674d476922ac4bcfed319632e5e29a9b0b74d815d3a7f65ad4ab9b847cdcc10fe2bb2c5a94b2d69b2f69af51d9c8336d2c315eb713a57aac8e845adc31e5ecbaaafc5a64a5542f4ff3765b4e5233492ac46b865b356234cbb176cd4c87c6593334d322fc5fadca5a685dad499869aee4a996684e56ab78ed4c32d2f4c8932c59a2accb8eae45a6c61225daac8e97945ad56e2c4a3aab37658cb196af266bb12249576ab24ad34ccf68315))
(br 138
(br 105
(packet 8 8 12 0x27b474bc2e682c1242948618aba3ca6d24fe830705c8b93ac1e521827b226285362bcf66729a2034d92cdc15ebdb36d2a088f11e6d17e85a6c1d322e46bd24948a3a66832f1ae35e53250af2f68ba3c1d4a12f4bb048094daac1c9392914d93da51e25c2869b55608a4c9c23d876983aec9e850c95324bd829b5eccc9c8cb25d07a089d9482bc809fe9a5352f09ccbe9b3733a658624f2908b65a0e50432e9b293ad1cd752811e43ccea7390a69a4fe2625d880aad0e6993b2c2fc9cabcd65243f9773134c1c173559484ba843fb2c2654220d6a9b9ccbd7b4b)
(packet 7 6 10 0x2832712260b1c505823355e23a24d4a13a832831d58c9d8ebf26240562a6a3a112a524e33506b1a0ad45888f2655e17b396088b116995f850563070a9d351d4c84a53b0758afd7733242949395a8bf08ea256ec70af4cb0c2dd8e30539a5aac2a6b78e9075890720e1f6aeab4caee8313))
(packet 8 7 13 0x41c8ba0f331412fe2ecb09ca663a29abb83a96d322e5056265894abc94858a655f330458afaaca666bf61830e5e44e6a94d2c41ccb4990e25307559079992911f11a915b982ab89d058e09d1014ea722027f4ca366a51d4b0723a6089aa64579395488b0a95f899579ed9a5dca60e2aaa0893d56530752ccca38bba08276d33918a3357652d058252c53e72a3ca4668add063ac51324a43fd1c0359e4fe8d9ad2d56bb83c4da721)))
(br 138
(packet 8 9 12 0xa557893956af6385c8cd44d04978cf93ac696b516e0513e93d19b61499398fac4bd132bf5dccc1ee0e24e7d2e408f5cd363ec34c91f13a07bb3a74cd57c1c27b679a8ab0cdb2d864e2cb398fb2d6224f0726f4d058ce63e7f030d967232d9ab55e883a648e83dc1d254cabc4858e52d2747c7c8fa4a5260eb109f6694b17266d367212747b364a534b48a4d4eaab114d66aee0ebd99b4c4dd5e1212e69a59e829903db4c7eb18f8af186c7a193750c8faecc719a506862f44c9e48eb1c4582945e8d5136157b369b335b87d47c625338fa749b91f17e34d2666a504bb369abd608c34d4bb13526b3958b4c34ec6534a6a82ad18645da6b19cc7cb28bf3345acf63a34c9eaeac8d6c4f56b639a821d322e5626d29452854ac433a96e2cda08558bd66c745291645d9b41a1c9d96fb)
(packet 8 7 11 0x8394b1631f41d7b3513583c944ba0f1d13932e8246415a8fa594b58b4e52282fb126529433ec5aa9597179e91920f65119169a1b2d4b419293f1a6232b15d8a57dab469c1ca291950ca0a3222e8afb52a0ecb8eb347d830d93339293316f5526665bee3a232b11198fb2c20eaf5fb0c5f8aaadd873314911fb1a7e9ec669a4bc4bc31d4ab7a4d363afb668c123e3064ecb08fb0432e52b166d2c4955a335821934d296139b6d56af3583ccda721))))))
(br 139
(br 97
(br 126
(br 96
(br 154
(packet 8 8 12 0x4249d1ee4553a50ca1a7423e968aa6c11b434faec59e921069f4eb2e6627a8d03cc569245480a348aaf6974595c3c338a128e7f0cf8b13f335d8b91429d14e53c1a54349a28775caee9623e4549d50d148aa02b995b4c1fd4643e8651465c0456e8a2f602874f65624e4f696bb1428fa7e26ab06ba8e2a2f6025242f69315079a4a5f019583d682992b6a193621ea30fa1dceacd5dd64455465084689db3d2ce62843c901348809a4ca8d13a814fd2666f1)
(packet 8 7 13 0x9d07d1e2cd8c8ab909d48c91f5ca543c65af523e48466d25f63d5e3150f17a815e95156f55dd4e7a2ac1655e4953d7aaecf73a82ab6393bec66956a110278bd62a5143dc6bcf64a254a39d5424f65abb46d042565a12b094e87a99b498a88c9d515be8a29457bc641f65daa847c9d33a4c56820cd3de93152b62d34595c644a884a553b2d0f24a8aa94ba2c64ea24f5524e136cd99d262b41a3850e1f330202f1a5cbc52cea29673146bb4e85da74a59d5e333aa81d5eefb23e47c255768f3a8cb0832ca053b33a2c6443d2a31a20d335528a84a553b2d1195da86504794669602cd168f194e94380c96b2bd))
(br 103
(packet 8 7 11 0x3dc27e96a3147518c51075d8adc9c9ad2d46ab9684da7435a4a2fd4ba294b55a8c28e964bc670fb4509333a75062972d55aee3313167a28515463ad669602ba3d2a19c58a3e8abb4181323d4b3215da0c519493d4939194e6b2bd4e9351ae23c9ad9d775b96d2de228c9ad547b84897448a75469b04e97dee2324893e9d51b2d7f3305e945a38b19cd342f5224e68b354e9454d44cac6548652f449c741725da5cd53a214bd1454ecd5ef4911e1599ca3ec71f0b9978338e7354e94d17a810ab065399069d4ccd4a3a5e2353d274ce33b3cb576fb)
(br 131
(packet 8 7 12 0xab8985f9cc8ad4e5608a9cd26bfb1abc558f10a12be7357a3866bc478a2a8314744de244d0628f1355d5e56bb01deaf8b9c9391413bd5d7654c272af62d8c53839afd275709ca4ea60cd5dabc5263aa717a5263a93b1c545797e3c509bdd1e56d3058d4d962a4b0b243265a90bc41cc7a8952c68a3d52daca3d1a24ca13b945760853589d46b2c6582b2cb4ec66a6af5f94726a96a825d10e89ce4234ab89cd5d1a6b53896d345c974ac9e217a58d14a3393baeda733)
(br 154
(packet 7 9 10 0xada1e78a7256ca2d2c3c68287945a5af693330a5da5a62af3903ca3c33502a1a2d261e17ab924e2051e5fd25e32b27a28e9255d4b28acb23a2929d78d6e660b9a4c3c4e61ecd169a29e2af272d3958a7c3d2b28b5b146ad85a57b49a2d2c52433656af478bd0f1a3d24b984c9f49fa4d3ca2afb1f51d8df65f)
(packet 8 8 13 0x1e32bb4885a4a720d3494e4ba10ab910af10b24e4f13c8950f1be9e5725149834e03690f199a5749095668955cce5022acb90b09e5724bc2bdf669caed301067958a2d2c97850d14cf2b40a8e2e74f7dce5622e4274ba57caca4949a7b4c9c85cc869e93bec9783ad564e2bd337abc5334d2862c3277d8cb5495553c99d1672161a1c9c69c9423e4e998f7a394b175335f72729665cccf34924aa194399ce57a26cfb27a62e92699f681149b19eaab16315f557d891a7826cf2a37abc5334128e24eafa0a1e13aa0afc20d361469b172cb5f8bd69d542657e3c5765050f65d0c9cc7e66292d325ef195851602514bfa4d8ca0a92141b0d0d5b4994917a50d84b0dd68f2711fb1aa62dd4390ce5f71d)))))
(br 122
(br 153
(packet 8 8 13 0x22a56cd69d80bc4535e2f70f12d97e1ae8eaf6f103fbc6024fafeb60a514b6178c0696a314a2966e57c2e4972b17abb879432853113b2d25a8ad0496a2a4ac832635922a455425d11e51a057a0249fd069b52d341ee834bc4dd5d2b1762ec20d7a5b4ed0e1214a7d1594ca7484869a48b79dc8787d2da8eb2bd80cd5e2c113e1930957896c2450cde5626496b2428612284ee25a9990bc577070a558852abdee324204a54ec0420e9d4f894a7440abe02cd15e1262356139d9e02f75f93508f66cc5150bd4f91e19caf41b061ecb)
(packet 8 7 13 0x2fd4b0c9848c90c9849ae96af15e2a592f728e15f457bc3c8f95b8e841cc578aac928c155892bc5934b5783050796c24a5a0e2835752e8e0a29ac8352e9ab71925168e0ce89326af0794bc57626c4a478c96974732406d4689f20c634da6b96d35e2282999299e60aedef131560ab5290764d5e121834b08389901306975724a2ef69a1852da489aaeae7f78883c24898b4d5e961934b4787f44ca5880d2e8644eaebd6089699b5783bc5763c426ea1d664a177579ab046585dd0e6255d4314b478ab4c6aea716e5a66a1565d5eaed833d4561f2b))
(br 132
(br 138
(packet 8 8 12 0x23eaf049e9a28e52a5aaafc65935609430f12fc5fa74e757032ed3730c1528cb4ed5e520a1b4d0c65850b2d3b579ad2d5e20eab08352e5ef15dcac528cb8e8b0a974d348839cd02948672c22a6cb8e8555974ba6abe6e0ff4d08765ca480a56106224e6a565abd7e2dc4d68614b2d051b0602bda6d2c047af69b01ada872f78ccc14595a4c47e9623e7f95a965e2f49489f252a15e94ba699c8f91fa583c57b4595cbd824b49cd1c29d0226cbd47cfe0a5b0c7e5e47d350871fd56bd050d4d9a1fc6b5e87f17a6bc7a06734b5194d58c12daad1ef64be8a5ed632535399cae0ed3)
(br 142
(packet 7 7 10 0xada842af5b5790f2aebf51a94a2896afc9b89bb357ecbad97b2dc26ea35f8c92aebf2b33757b2c142af658a69ac27d461ac2b9cd5ecb5fd6d4a097c655abb67ccc5d824ea517f5757b2eb64b4a2aec9498a2a7452526299b57578cd126a756b4e0f2b)
(br 102
(packet 8 7 12 0x3044ad825f860cada6a517e1469b23f4b2973769d3429eae256855f94b2b44ac9bab8296af558fb05a729142608c10ad69d352a1a6c1aa860d2d0f29a2269512b3d555824ce0ebb468890d35d9139cca422441ca3902c15dca6ea955e897860a7c28536ad998c141e57590cb56ca44a86599512196654e8d34a55b4d52cb45d9139c94310f94afc21f2995a859612926d42ad10f94823ce61cd5f2950b2d4a256d30d395d5c4f88715551ceebb69cce0e14f550f14d929538894a576d31364cc5b06747a6d3a224771e29f09d2a887a76568f5da3444839a353a0e656de45d94b5594a858335)
(br 98
(packet 6 7 8 0x2944ac97d6d4a67d6434e5e9cca42feb65d8c912b5eb3e7217617759a3cacac843b4e562b2775dcce0f2d2922b6f1a58f15da7215f4333d5a55c99abc2aaaba1656d3256b795599aee0f35)
(packet 8 7 12 0x52c7c2563e891465d9ee17652b04a58bb4ea8e3f130d64c485294a2a76fa296d30c1448c14aaed433318244860a854a23e650a14e8a123447a0576950a5508bb9eab68b5914a2ed82534658835dc1e6647caca5420e10a6b15aa140dfd77452962729133404698afa1ab421e9d5fb2d4a17e56de2a32662328f226a3a59133c65ebb6782fe66af0aba1656d3256b799b2ce3bb4e66bb838a72ec2d8679592b55c514cb434ac3c3a89d4094307f43cae1e8d2969489b7b9314a576d31079590fa19435195f50e26ab13350c27363ac846c0426d029da4e746a08553d0c047d9eb6a399aec29d0f2b32bc4274ea4bca314339bdca690fa485525a7321e61a281650e2ea75e333ac8f114617666bb1e2f734839de49ba861ee69bcab435c75a6aeb7d94a858335)))))
(br 128
(br 138
(packet 8 7 13 0xbf1722dd764ad3717b9cad27966bec1fd2611f66a049351b4c58d579582de73217da6432c65abcf75f91f2922926566abcf77d8f71f6a3256af78a94698931e48fb4d5a32c9bbec47d46d36687d9a62447593ab5321f6a324e5fb3447df6f715699858687277dabd4b410b12c2a2ab67214a7d048ce5329dbe8ada0828e722ad327d292516722fa3ecafa28d50217d329d1767d85f1471f69945143abb2e1ead3c853692a52924c95e9d78cd42dcaab2e66535277d816eafa1bed762b497a7497cac49c56c8686af788af69c7447e721a739a785f94466e26d23041033969b347dd3c66c76aa1f655aeccd20e66b4e82304568d326b6126a3ed4b4d51ae4a689a976c241d2fa0a65e2bd)
(packet 8 7 14 0x59eaf4b2870f20e41d3a04ed2deed32561294e95691a793308795933aaca6b30f60ce4ab8999fd4a17e49df6a55192b0a369cce0e4ac95c9cab94621e879592b136555476f59e675960bc44690f19ef7569074e9079c869aac83a7642292a5157958bb1a6bd99c1de2c5026eae4d64ebd609473de860bd05d90f595ea3d830f17e0f2ad57bc6572502766651a9429afb52abc1373397af5e31d16e2de7a1f743a28485f6b711a328f10f78fbed6e3ed97451a6909e325a68bf34c5d82b68b2b5797af18388f23ed30fe10f65a8e8e47d6e8d24e4e41a7391ca56b24a41b61e0974b69d664abd6094b1274994b08f92c3d5f2b0a1c9e3afb07f9987da8d261f6a30fba2bde3e0c19991c7b94593bec306862249d92c3d968d2565b90752c9b09397bed4629a1cc939ae66a30fb44abca69f6f765afd4acd))
(br 125
(packet 8 7 11 0x4647bd245e85258a891eea551cd42965267c74678a3253455d99a19abb14af708da088920c0ce6544a8d4ac55b87bb3428d1a67b167255427eaabb033476a551c9c8e852a164e16e091aaa9546c5a5ca4a987f1466bad8cf9cbde5f2d17a514a4ca5ee24e55696811ee2bcfea551852d247b842912a551cb56e534a6ab424c7b8a194a955a2751dc0abc4e8c116e4d61ea352d2494a964a5ee3dc2ed1ea360af68715)
(packet 8 9 13 0x25b254bcab82ed822ec9b1365dadc52d36ada6d5e521766b296648a5a2576c529616e8952d8b399682de5255e8f4b08966899146c5a08ad52c4496e1dd8256d5e52bb92c4c47662a48454c15eaee864d49a89ab367213a276d2cd0295434f66b064b2926a50d0e5fc56570f04e93c9f5f815ec5a3b4d56454a38b9c4c334c34594a2b5725a4b6ae4d489d5c2fc1ad4ecdabd165255c4186743cb6665142f68a6b26424e8b2f8ab4e5628a5162a4b4948067c5cd6af2953b4d9b2b053b4e5215694b165a0b6e2e9aa0d5c1022bd265919213a8155ce6af2992c4c9a9218a8930accd542a769ccd7707))))))
(br 103
(br 93
(br 126
(br 125
(packet 7 6 10 0x1cc4bdee9326acb1639acb44687bce4b1cd59345153968a2af4aac7c8fce44784da556f2db1c7442a3a58e6a4bd7a2344f4d64e52b5396b5c4e63e2729ad2c5c9459abde9254d4b09cd4d2fbe94b9a833bdc676707bd4e9a55ade5b13)
(br 137
(packet 7 7 11 0x193334d49ac8450c5bc25931f16a4689abdc50e3e27cfa9d64d2435d3a20c9b1369d64af49796e6b8b735d264e458d1492897a0dae9d5ec64234855c8d715b33c7cab44837a6ca5b5d3a47e4a54ca9aad6e10a9b18319a5c1f69227c8da5aac2dcc9a9826cde4b8cd7214da58b5246935b55a2409e7d29807d648cd2e5333893aa653136a337864d4d3341a76cf2d)
(packet 8 7 15 0x1629d24a90afc5f84eafceb2706364927193457a8635cd2c41841a76422732703e93e124ea6d620b926af52ca749ad2411a9d196b1b3c257e3d4a2d2458c24135a4c9c292835eb5d3a25f49146bd2c612b500ea91a4c9d3a3d53d47e12c9a582f54652e431f09d4b8a347851a35af491454dae24252f9aa3a2fc0bd4293ac984827afc23d1297ada6c5eb5c67670a309b2eb26128eade5a0b193858d54a2df612c90a9d5545648d75e86b85f9cd929dbe8d75b89f2c484aea35d09aad4c84d14eb5916d5a82c4ea9d2aebfaa8b59c828ccab7d545fd6c84a5a25e3f67a2c763223425abfa6864cb6b211239a744b8a49f57e9f9abd44e824d7f63a184ea5e3f1d1494be6a25a838eb5de333)))
(br 132
(packet 8 7 13 0x29f2f49c8a92d4bcc62c5074bc4641d2f49d8c7ba961595ecb67258d4b97d4c4e483dbe8aa58b707d2366b077a8b72961574b46c1c9784ed9d1a2dd92b502dd134da98a34d45ba5f4594826e8ac11424da8d3abd96c4c25f35408cb5892f12f4d8a2cbc5165e8d8ecb55a0d7a5ac4b18276fb2f4685bc4d932d2aa4b86bcbe5a54c59ec3552a6556ce7365c756a4e49cab335175a69631674dd4e5f2d1464e42b693358c91d29b530d7a9959057a2e0d53b3cbe5a8309ca449b51939273358c85feea4d96f89d342ff5b898a34dcbe5a9729a949592c34d5a947a289eac34d8a8330399e7029f2721f56ab14be6b4b5e85e842a7d9209b64d4c589d69acb2964d4a33993e58c1deb33)
(packet 7 7 9 0x17b252e41355ccae9647cb1cd45eb5ca1c75f71516a24ab595929899259693317a948d2292b558d2c525334ccb62af514d2632f4c8b917af560892ac71d17a11af792bd6028391514b27ce6f59988ead49792f8eaf5f6f1)))
(br 125
(packet 6 8 9 0x32ce625a8389bf445417a9396ae5e226c969cc4b4e69325b4501229fa4a766a4d53916f4b1275396c4dfaf7)
(br 101
(packet 8 7 14 0x17ab5a5c045f8b5a580e63e902bd039cb44fdc492a54b942a312f52afc8e841d857e4744b88e4551d33d4d4622aa326e2a71993c74e6b599c242343987351bd6962747332420c4bafce67529a496b2063469cd934b938bf17f191473251f4b16e7a819d26759394305b5fd55194f909a986925a0e71f8ca548c8b7109328aa8bcb2933998354afe3a9708d4d84faf4b125a25e6f1d29623d361ea4e63a8d398cece524a4d55190bda4bd456c8f937538cc74bea399bf42d6122a7099992725b091355e8b92c40e78b84d4dfb338c81fb1947a6c5364e202b5a198c4b81522e52efd64d0d1a2f4970c928f19c5bf6a67313d528a55a9537e894c5424f537ecce1217e9d101a18a6c9d1eb57aa0e96f7)
(packet 7 8 11 0x4b4a312f9692d1eb4b4b8c12ddee1a5275587b87b9aeb654d5b55cb40ff2da98f50c546903392d8a53d5564d4d72a64e9564d5af395ad2d470911917a2c56a47cb75309f2f9199c9ae9da589714d4b88ea5eb72d1395e851d3e5af716e4645e97e9d51d2d3606bd6e5aa30c94b92d3d4b11eb3551d2d56fd))))
(br 100
(br 105
(br 126
(packet 8 8 12 0x4cc42ac4bc9351ef397d87919c7ba668fce45793649a168ab92662673915e42cf6d6202fb14f4b33826c9fa5c7ca5cce5ed72ce4cc9631462a64579365147897d3e852982ee66f114e16aa7b3ae4cf132262f4cb95a0213b1326f3d9a9674050a1620e7095e99c28612cb0809013ea3eb9a28b909b5ca36122664ce72b925a4d52d999398fd1626850f12ac429567d8984b2266757b169a970a710eaba5878a9cbb10e1435753aae264240732c66a9784d2e022ab39197370fab914e0d6a71579ca5e5629c979e26b43c4e6707)
(packet 7 7 13 0x47e3a56bec5e85dccc5dca40abd352f3389b165a0af89b14abca64b07090b2e9a4760f0115633894a3e9b9789323e4b11f3f92e9b528214a2aec2af3d9ada43681d68af72ee6b4b09eda66a4d94d1272d43ccd7a97094a5dee10f3325e0d6571272f4bbde5a252a12662a506b18ea95963c4aba349489355ab42ed1a21e5ebd085267292d57614795976f12ad8b2d2522b357a3c760f09))
(br 93
(br 131
(packet 8 6 12 0x14e5798e96f504f94db189f969cdeb330a588d506af479282dd23291222ce9f99bd499a4a2bd6ec596c4c20363958a5af4f5033a7e9694cb62609fc0af4a6a26314330a6c4d6a2cf1346a5d3e17b4d97cb45f8b54b894d35621e2974fbd667090a591da3d0c4750980d8e562434d2972d504558418575fa4c0dc7757aaeae09f3587d3baae9747898b91e32d0af58921b08a6cb54b5cc242e42e4ce332fc35896974f8b7983ab8506fe670eeb5ada5c55caebf49c4e66fd)
(br 75
(br 126
(packet 8 7 13 0x13a12d417ba4c9394b49c28b35172f515f837b90f9eda68649c9ead418d3a9b27a53deeaf0b97bda4578b5d15ee0f7a4dde4f5ba9cac4e96a28465d5526085968674e85899d6a634d85ca4ccb5789d2ab090818484ea14b71626731a6c7a8bfbe8b90b742ac4bf49abe9b3305cad65a03396ae49d4295727c9caacabcbc2153a4e58a1c47aa2485296242515e289adc7cc519df4154d6b78559f4897a8a99f40b67da99bd8a0f17aa3440956c53887109d8f9354e5ee6f42d9ca62a73d157a5c7c2185c9ac962e447ece7d19a7c578b93b8a1bda4ca78a12e4f5a1a7b691721d8f7298284767d14e42ae4660af789728949d6cce2575b0ce9327a8fad2516b75323e31666f11122d447d5e8935aad6f13)
(packet 7 7 11 0x4048e80955ec063a9b0af62c4de213397cb42365ac510a4891396ad22d45a8b596cce9abd84943212ab1574b5e3137aadca19430b97abde022d253e8a24d6b5315e12c5fc9d274317a3d53e1eb5549cce12cb))
(packet 8 7 14 0x8eadc1e686f521e44ccb26604fb2cf798d16870f7a89907dc7e3a25aaf62894a5b4d7aadde25151d1390b97bc9e928fd8c3de3e2931f4f4a28737a841add5ef7a9cac7b8cb5c878cd4b1c849e93da0c9d5f4307326c2e6425bd8c4e2e4f5968b94749f4e9211451625fa4c4f4116e2dd275f57ccc14b8fae54e55d3625a67284428fb3383ea743e99e5e334f88f8af7bd4c99bc56e3dc3ee734515e31666f11f6b94996f1735727455ca65babd57131265787ba5f4913b1d23aa288fd8e6ab90ee3992749abdf60c6f7023deea0cb61e1ef2d93d4c49d7e9395887c7417e73508b92fd4e2dc4eafd366309b2bd7e939995315e26e5af1172172f72586755d366f04e9bc5b9dca6ab055adc50afe5a1d47d99d5e9389d6dfa89)))
(br 101
(packet 8 8 12 0x131143adc0450c0a525e86515272833347da56b017abdc879014b823eb70f0a5a1e0297a189343c25e873592f4e86b0358db0197a1d26979983eccc528a599c749985a94b4306b52cce3a9d26611f3d4754ab15792f14397a5c5355b4b84cd2e932ee126974ead6a72d09323c4f52f47ad420ea6af5288f0a1933becf56b2f4bbd5ef090875c84ebdc2ad3a404b1879ef5b5a87b8e7530f793d0c4f8b9274a62d4d21ef3909fc99e68b3310f49e6613af715699c04e75b5794709f4e8a9d5414eab375889f7acce0e23d1f12623eb5087568735c87357d16a6f710f087adc9c21ca0aace74b80893d4c2a7452a6a0abd0e73135504e6937bd0c9a939a99ea27c5790923f5f1eaa1d05ee4b11a5b8a92bceb01a683abdc578af8ec0454d3a1eb4110980d4ce68706b3985ca4f21212a0a1d6a93adccd2efd)
(packet 7 7 9 0x1331e2b723e5ec5fd6c5cab7337e87e962b74babc47dfa093938adb155729bf44b56e1ae0e2de134b57aac2ddee21e404a557c75e23dc7bad44e48fd1526484f747ec650d6f28af793abc17f1d2c4755784ec9cb18e6af55d6dfafb))))
(br 125
(br 126
(br 138
(packet 8 9 12 0x24e9313524e935cda46685bd8e6e2a6cd474b4a9737a681e3635cd866b0103dd7266d8e560935ca7e4e1e2bb1ee2ac8fb19cc3dd76a30f7b0b4c6b8b98479cc2fa8ec761938448d33c9368a9f9a9632c7351459ac9c34e6a14735b182acf2a324e4ebf0509374d89151d8cde5bc9149b363b491a6146b7b18a2bdca2d2c516d2606f23c42ac44abe863c4ce2acbb5193693639a88f15678d0c2ed1e2f38f60cf1a1a0c1a6922ec66163359e556a314619aa338a9e055d252361a1a4e4f41)
(packet 8 7 12 0x52eb335176156bb628579135dcb40af62cb527278e8f7126af0f7399564b526bb9ad247b87bcd448cb576515351772d57d044b576257457b87bcd48f9ee1a65dc7c5cbdcca18457c758b2da4a034d0cd19b8d24e49c8cd16f32b405ee153b7c7495d14516334b8f893d3495d1424e4e54e8b2d143b0834849caf0745a4cd454d2797c06d2176a2c9c28ca18af62a4e4f1d078c064e28c4ba5cd41470f7b893122a3629270abbcc4c89abd772dada5c6691f14f5dcbc80c9eaa47c69bdc1bd135dc9e8a1ae4da54a2889acc7e5ac1))
(packet 7 8 11 0xcd26b0f11d669832723a2d5351a741938bb1af35282146bbb1c768629e4de3aa316f69a6c54335ee4553e19a4a68b2d45576514476531512e5d857b1449bdc25e5262aee8a3dc5daaca3a4d472d5b93521e93c74182af5d887cc44c6c71d5bc5686080a7c4765280a4e4ea312d7badca2901a5aec54e5a15960cb4498c54fd163e24c2f74d96851a4e8b1d94b4e5ef1))
(br 137
(br 120
(packet 8 8 11 0xfd20eab1338ea8c272c5578ab23aa70ab9cb154626deeb725247dfa4b5ee2976729aad253072b228f079cbf58ad3049a5e3de9aad1fa272f73787bd4eb2204409dc7aa447b9ea7d49a8c7e9ea4a4a28c596bdc84cce9ab74b84a56f2d25253497ca612143197ed1499bd58209faccb498d1c276725165a7a8fd4b6824c462cb4a29eb09a6ccc133a0e1484b1b450569f52e2acfe53e72c596933283457aca60ebb)
(packet 8 7 13 0x177411760c1a2c9682f70c1ab85dd366a28e97cd68a25295bd4608b71822d56ecda6cf49995a34c9f176ab60843b4cbb16f5168eab83cd6962e44bd2e4e54551828d76ab12f5da7582156d303bd1458a76debb0245269d5dcce0f358c849aec10755b15a62ac061c2ca69a975dab45593a20eab5db045594b2ae7227c27e67070932a649d350255a5d76a30af24cf74d825e3f4b5592f25e3dea74d2a6ab5dade5b090894d94915e8914224d63195d862a3f4d0a35898a87698a3182424a495f2d4669abba989b099a365635c9fa58acccc535628ed163223b6b9cb4c54c9fa58970ee91097ad9bc4ba4e5a1bc83a4e32bb4e8f707badd2e9b1ae83b4d72504296b75dcb418b4b51835c1c9cb15a6504426974d2324645864b41ab81acfe91a5c1c50b05774705d95b51dbc2dc48a25395dd5e5a56c316734da5c7d56fd))
(br 105
(br 149
(packet 8 7 14 0xd72f282506664c44699b45948b925f318ac1c24acd3c69a13ecd60a0e49c3c432ef369a7d3483c762b0113d136a525258c9bd868a26aa1b4c565e55c515261452ba4d0ef72af1f1ee26b3326b2950da44cef2286d217e4ce52a1b0c5453e2a21cbb9acc5962a7150cd0734aaee5b591ee15653bb899a2aa14f84fbdeae2ec78bde5f35608a58ab9b9fc4b8bf49d8c2fc7549abc9694554e2a1574b9aa1e0f090297459ade5ee4bd4512f6b91fa2ae44d4286668fd1672cd0c5ab8c57b8b9314a096b9ccccb0c7e8a2af1f0cb49cce3a97a694b0734ea7cbb0b4a834729278cd53ecd0ab3dd4309608a5cd484b142ae964743c5275757d1c2c55e8485ae6a52e73454250f3383897ae4556a6cd19a5c8cda4d3c5c850da6734529252d496b8cd1aeb9a78a4b34a4a3eb9a2cd4536022c6cda4c762afd)
(br 165
(packet 8 7 13 0x12f17650533969458ac1c5359649d822b32949e4a35d3920ef19a927282cd135a694f32d07a0ae62b0126a8a91535825c9b43ce44b9226b29b1fa29014d49a9ac26d459c94dacc7c205461cd424e41d6028ad54a14d8a122a9b1355ca5cd6871573989aaede29f66813543a74bb608ab1569f8adac0de9d4d9772f6bbf447e5aa28b14bcb39e2bb9a8c523f4504bef32d8f9399eca48a28e3c603190cb5c8a34d6533d0c11cd2e5185865e808a2a3672974dc7e9a2ae7314a5347f11a2f3594aaed82f14f840d3480902c120228562a32a626c80a5dfa6b09ea0eb199854d42977b8418a635d9e02cb438a523e97304808771627f56c1c3f8c51ac358809a49f3fdf49221c7f50a8c47d3e41c37c556212e6b22b1f80b2d5709)
(packet 8 9 12 0xcda68cd8a9592b2cd60c0445672294975684f4ff1512f409352a715103492bdac254fe9f60c24aa84e9af6ba48d7ac8d7139aa8cd1ee67c5d240b5acb5d49b5cdc33c7e9a1379ca9255572cd1415184befb398fa93451399b897a4e3f1d8abf4578964243392e3345799b538abf42c55f0749aecaa9594d5159385cc563a2b33907bce4bf5312241cb287083ce66e41d7212f3927c40a6c30632456aa41d159ca1e8acd23e4d8b98ac75fa5348ec64474ae3ba6c9f2628c893112b19b84f6d36780a1e12cb)))
(br 101
(br 153
(packet 8 8 12 0x24d2e873dca0c3c25297aa8a58c9822742e6aabf8a85ca7e1e54ca0cd45f96af57bc0449849afc4649f49a5d4621e7bce51926e45672306334112e16a9b101ada5dee0bb8ca7d83596683366f4909b0f293a4d043dc9d4b89d87cd5ea4549a9154fd2c9ca92acc3c13a166a75560c64060ad6928f8ad064e5042ee5a4b49d49a5c4b576505394bd344e53b158ebf459d2e1592b74d66a5d2612d66a5c5096a3352eb7a988ec645cc3c8ea4e4e0ea970ea54ce6b5039ad5120a654cb6814baec609769f17e112835da4d36464608a59696af709b89d60ce5422c449962670b1a5c056aa3172106a54e894b349695e5e22a6722a2d5159ccdc3f603192572da9a5d0f09)
(packet 8 7 13 0x7ed1c136b75d95f28e21e032714b5baec0897ea851e45496c24508de5bbf52ef739d4c335fa2127322a07d2ba5d77539384daec4554210d6b7314115d9a2849d39afc51515a788c84b6eefda29cea6977ba4c16b47a08b928b312832705bb36825d9417b9ce1e055d2e2a2d222b6193a3d4b7bad41ea8abdd730f8082e66a4d6028f89c9ac55c0419a87acc7d465dd2c5c8adc049ca831539c3c43e8a49487cd5ea4e572f717228f0f8e90f3dc87c06b224c304a3a3aac7ba8e157478ad4e83277e849d7616287405462d4ab39d2ca28a2d3e6a8ec3e1343))
(br 153
(br 73
(packet 7 8 10 0xa4bf65a8912fa984dadd6b1514d12b968afadbf51253423ce64dad497bc62a12d15f5b7ea24a68479cc84a6d6a4bde3152dd7c2bc57bf512136b53c62a83a0c1f6121f5e22dd9a2127ec664e41cfd139848cd7ec655e97)
(packet 8 9 12 0x730e70f28614d2e25c25d9b0f3c4a3b584b5fa4b613450c14d884ac2c139bc467350a99cd075a87ed4e1e3d50941c212953987f4db05e25d142334879430941d1e52c51a5c3bc1de24b1598793916a535ae29a8909b2da5e3a3044d92b1d0af4b8c12d4e6cd47d4c39897225360e719668772725e63266a5d5f457e92d12fc1d144b82852a1ae2b694194d2bc338b52da5eeb530ad4686b06996a252e12212f533cabc25d5e6b1824b96d068f0fd53466534608c5cb69b75a98a2b04a6c744e738481e52e5320c2d86b23d2ecd0a5c56121faa2b059a730e61cd31418469cc4b2d92d09566b06b60ce83202102951d6724256a5b4ba6de2b7))
(packet 8 7 12 0xaba0d847abc42c55652e4f1520222a3796f4b7e94b2dd5673073a5860bdde25a5411e3598784568b0fb5883bc487c2487ac44242dcc17adf61f3d20235dfa30460bc49abf458c55ea183591073051a304b51424f976ee41cad58cd6134b55d0c3c484a7a8ac3d5e2bc52dea57a3c939362972726eae6f060bd61e4bdfa28e94da4a5c5411e9560a2b7584add0603fbc5825d1820c1ac9748129aac8aa1223c60a2b09182f57b9bc4250f9e847bf48aabe45696b522b0f6691922b0f7badce7531ee11e894e4ab7e87b92f848912bdfa978c91554d0712efd9692f1facd08a99e5e25d9b631364bbdde293)))))))))
(br 142
(br 97
(br 126
(br 103
(packet 8 6 13 0x19733037c9d57030a3ccd964fc99b2e06a90e62655210132aa59630713063c7c6391f31eb3478185f8997428c5192e3e31e8e18b3f1773589a65572d2ca4952d0bda3a8e7e093a9d142f7450aba29275393d94a999612ab124e24e7527e5da9d65571f0cba285dd4cbd8cb11ebbb9d14de254488ea13a7537d4c5889513a45ac4df4555d1e0625432d6247d2745172226652275f4996c2c57a2269d49a0c5c89b24ecb4eafe67190675188f1525199e8e2fc518464ea9d0eb475fb2e6612f5da4c8c8a7cbe022ec1d55251b2e675914628cde2ab2755d1e06f107b033cbe8e9354897b5c898b197d1d762872d40c4b51e26c328ee8fb1c7d8efb)
(br 138
(br 76
(packet 8 6 13 0x484b1136b92aca4aa64848fcc48390728ce6fa29f312a663d248398e41cf7395094912f8194fb5851994a9bd68f311732127e4865e999eeaad31762862653d470b751d733328f430b999a87832ae0a34faacb9afc4e6207b2dc81b1e9eab8a1a396518e286877914349a9c4e730f26a2745261f639887f9c935149b1cc450ce4ce48549939490f331057c4ea7391725f5b88fcc4a7aa73929247e621572b40e435515e5da858efb14349ed63ec5566303a3883d0efa5244cd27bcdd49c84fd470755c4ea612757becab8ada4c4ca3c0d8f4126a9389ad1d2715e34d7b2b0f504e964fe2f4cf31a3e0d7e53429dea2e6ab319785ecc62651d3526a9316e5087549ab4a08b995bd642f1)
(br 92
(packet 6 7 9 0x1969512a2566224ccb90d549c8b77d8a712703699e4272a4a8d561e5f6262a4d5498949569e4af8d72b4f33969a04878fb41c13b75989e229c559fcf30f5184c6ab0f09347c1c274933cb5da6bd)
(packet 8 8 13 0x9b21ea722690ab4879f624247cac5be273569a745795a16b5be6b0f1aefb4e856a44a11f6569d59a8112628d564d449df6a34e8a7142812567da3d9a4d47d9469d1469f89af4a185093f519e62656c31e5f0320e31cb0d1e274169931197431654e96555829d3a62d3c0a33c9ed3abd2aeabb58285365dd3c284f683af42ec519e686aba9c4e1e51c63a8f1f286206c7a785089d57b1ea618ea15368f137dce47d81752a514e9550bb310cb4ad047d8a0d1e27395591349c51cb7a98a499e4e4cc49e8eaba0afc6592716231c9731c18a48b5dc672a115e54cb74189c3c35d560b74aabd8e40d2b10337b1ca2c9c44e925bd1318e1ec6781dd6629cd1d3afb012765dd6c3474e8fb2aa56c9e4214231deb2b979311f4a2a66ad29af589bc4eaa9)))
(br 131
(packet 8 7 12 0xa337cb42a67f411458493fa0caca0a720e74142656d31a640c5794589b4cf627240ceb45458734fc64c0c479095792128b091ab4e56152af14713226d312d2a5212a6bdce4df035589ce2c54cac55a8c8c97e10644ceea955abc22c57946ab89c3c669455043b95eab9ca56d32be516322bc8b2832b698b3b2d31878586832b0f53ccc4b08afb3af614f13b9ce55703588a2a84649615be268313a2628f5889a9ec45ae44657b4589c3c4796297957514b99584687540906a71425c9de26d320655c0c9b9d86af21958508c92ba74506ae9f07d2636f699dca0abe26ab5dd1c8c8c72ae824641ad5741a98bb2fe5ea18bf1ea52606c72ae90aec26b75ab9610997ad2642d305fd8463d4e4f410c7a1a8e49d4524ec55fcb65701)
(br 152
(br 153
(packet 8 8 12 0x4b49d1e32504eb2c4edad7f031ea0b14ca557215d551af5f0cb33937474ec3c32cac8466269fb584fc4ebe67ab85dd644e85da8e3f5f0ce21e9951dadae5843c62683045a7626bf05ca75962c43c5324d8f165a74cf0fa38bf2a45f936a3062a665abb5b97c34c58afc2a6beb5850aed02555532275f499deae18778a1f391e219c33a1ea33c887c7d3b5f538c5116314f2b121e555e2755b89d1a6466731340c2c52a3d5e212ab913667136a74ec3e8e7b)
(packet 8 8 14 0x149157412732d242264b969810f189b58e9996878a65ea2f47a9ec5e90f7ade4c244c6f3ec4c854aacf68b3a92b0bddaeaa5565f03103ac89cb1d470f21e2f45ec9673134e921119509ea43d1921e2a683753d6065d21ecb13a879632cf038c90f92ce56243c87c0ca08b09ad2d819ed8b47196518a9d1d562a64eaac2ed56c5898bad5cc70ea1bc6393fbaaad2b038c83d9599c9976b09db5a729f89c9ecc7a3c4e1e40c4b6067721e5185da565ab71639cb1df612ab10b0d1d5981a744c99a730c75197c0e759a98b928f39899eda71f))
(br 159
(packet 7 7 11 0x484555252ed042e70f89ce48492121f09b28f54844ad53094e921505633321e2ab675956ba4855c4c53dae731f02aebea30b79cd4e2650490d9490a8250656506065d16756c286e78b89ce4526065249cd0626c5a3881a2749257192e62aed7398f85bc3c43e3f5925a5cc8489d045b9455388f11f452e56223ea721f034ec6429d354ebc6667b)
(packet 8 11 12 0x5bd5315337cb45b6ae3c4589ead3b9d1c56c2a6c537aeeae7d949145b9bec55de218f795265a5141fd472d7dc06072f25a2bd2d8087885951346aee33471e225632968c513a96a0d7657c06ae29e3eebec755c4a9195097a468c518e8d5582c5453cb34a2a75f74781cac3eca2c660640c84d14aaa3269909466cb579797344c61da656d8efb9c88990922749a9dbc526275712baf85663345a3831692fba9c0e5b1f1e254c5dbc5ea628b9aa85d8aaaeda6b9176f13b8556ae571e32f0af4989d7892f2bd935f53884a9c772bc2a572405e2bf2d6d3a3864942c517e950a9789d56f33))))))
(br 132
(br 131
(packet 8 6 13 0x2724644668abb119146bfc1929acaae7e22c9328abb0bb49b244054a19ecb17b949a6bbb0cb65f0328e40c50a0729639215d881839ca4315263351f61abd1c508abb351f496993f17654d5f47046dd457d5e8f29292a285af23290a1b9d142064b5788f2be8b7b0af588ab0cd39ca64357a3b4ca38af558a3d5e520afabd1e8abfaa9270cd2be55d5d42c70c54781ceb28f5096349c9097e7349b4c8aa4ea98aba7eb6a3abe6e063d6d434908ad260645423e034969862c857629543454cf63d7c47a6e0e22ed9f2115b59a2d1e5b2b)
(br 86
(br 103
(packet 6 6 9 0xbb4dc4e5362731f5dc6426f2f5092f5dcac8fa4232d4209ec951a52a8c51d761e49d47ac6330325e4bd7647d8efb)
(br 82
(packet 8 6 13 0x285626d14e3c48f458fb29a5899ca73fcbc458a731850b4c80bc4ea40c64c064212d3f8ee29cab39c7c1869b034a87b3ec1ed926d09bc549585da1985428b58b1c638d33249e0ff4334c48a0d2aaf1f624ed32068a88b092fb49bc4de0c68b24a45b4c58c2cf27a192797926b62067f1293f9269afb328c70c214d30bc47e930fba6c0d1a2867f55a8c23ed38188f06530bc458a8666195151c45ee4e15f7b9ba4c28e6e63ac5f656c8ac9ca1ccc28733add7c4089b5387db1ccb58d34c60fe63becd311f699557d9949bc6438881d3602f13a89ba5639b4c536aa53502f11166284949a8652cd)
(packet 8 6 12 0x12b29116b10e692af49588b8789d05d92cbccd789d463a06ab0739b95547cb5d0e1e2bf250c77893d9b8bb55974998afcf64a73958ab256734bc12d51aeee623278dced7398189b892b1d922735b69ccc1fe5e8f896b1c2b75963c7edefb13d51ee64e6d627a57e4b7b3ee5e147a2bec31df665d4c58a3231df76b8f84f6aa25ec98fd7e6703a69ec2ecf2508579a6789e42aac77db340a149cdda6197432ae24cc79bcade32f3a92d50c5b82ed6efb23e9bb4cf215f39d0c28e878178cf46983a9b5f6cd2869b84dd26a123f2d6992d17a2f67b2b78cbd0207e4ad8ea126e94863c0e72d31036390334c3fa8c20d42c736bed6315)))
(br 101
(packet 8 7 11 0x24efb24ef10a1c9de32f0a19b9264de72b113d9394d5f9030a193c5546bd2ae2ac8922d9e22c44afc93aae9a11fb0cdc95d5c4deae5d6a7271539392dab82ae7b619bc54819571471f14753938bf4b45fd7c50a4f3799d355ea51339b9373c6ae26ebf0eaf117afb9382fe673726e5fd5c519295092f5fc9d4a11f328bf52c9c1471f93bec146fb8fc0c146811ccb5c9e6e4a5375f8b724a8978cce9a020ea72750cb44f64efb0518a594d8454e674d509277dcde2acd)
(packet 8 8 13 0x589579b869d7c4dcde3f330c7afa4e998bb2e65cd4af197c0cb592919a29d76af19a5daf61e17655cf4948a566bc60626f290f194cbc55d5f9b9e33d95cfc4ae32275761472ecade2cf062a866e2c73749df62671f266266bb8f91295a691f4667e3c4c518b0367869ccd03019ca2cd9bbee2a0b2af45ea875f879371a71fa68bb67ccc93835de35f999274cd9e28a2fb5f54c6b94b6b9ec667f0392833e322b75f14b1906bcb69ad38fccca3857d8ebb8f8b98b9d354b2578c0c9b89e943969615ea964e19a950ce13d33d1e062cf2993a969afb97a8c5090f5d95f3da2a4e45c64b290b111294a36063c440cf7553a85fc0c28cf6fb4ad3428c96b1df715668a10a1b093794cbc5c561af97411999abd0620d37af92f1e25766f2594cfc57878a2c5197e9b81831e3f030af28e3f157dd354ab7))))
(br 120
(br 129
(br 103
(packet 6 8 8 0x51d72cb25e6595f4bd468d0a365833a765e19c6b9262ae8e9d2ca64274f5499964bc939191be8ecb51af451a5ea5)
(br 166
(packet 8 8 14 0x4a41f74729d46bd07da8ccd3dab425b291769932d7a46466ca55a095d5d333394f2f4ed54338aaa9c4eb2c29cda2669f9b6aab7669394a41e489aec2ab2125e8f289768e3ecc3aab2f499332674109e66ca56e7b569d49493f1296bc4c4a6ab2f3d89ec642de7e2dcb20dab74c8abcfc5b995032966c94192cb5484bd47011961de5e9b4c8cb0949ed4ea35e8a932c79094aecc75bc4c5b8969ae0226c6986bc39b54f2f09eca433d5c94cb65e14f96d7e66a346bd414e5ba6d7e55d331652d76766cfcb70b3bec34d8f7b4997b13afb0c74ccad132f9485fccc53aae29d7e14f4fbd823cde6731e56089ba99c9b7dcbe02a5)
(packet 7 7 11 0x4ac0ce29d3b87abcbc0754da653997bd40a77ae1e5f290cb5f9670a55be1c878cb2ba76d73319a2adea55c1768f29c2f779ba8bbb09beaf879785b996f59cd1c2b67a7a8bd2560b62b4de755dcf4c5ccc0df67b584da666227b7595ca65e2d7671af1904edc55f8cccc57e5e2dd7e136895942454aa766ca64b3f)))
(br 125
(packet 7 8 11 0x24ed30bd379313a92d49d4a9d0ca5beb643d2d2f662bb2c628ccd32e4e09493abd26a60d3b2d51a965e4bc26ec752cb428d5a08963abd4b45a6c0463b3c8989babd4a0d6af12757850c9c5ec3d464a62630221e7b2ec93afabe42ada181fe4227433a8e8f0f07f2764224d4613abf12643d3aa3a3c9d9715)
(packet 8 8 11 0x1674dcfc28e8b999a72f0a1a96662ae7216b4be533914a63cce9a1329499cc78aa8c968abcb69a0ada868ebb9f82bcc728d131552adc28d7a1522aa9d4c8bf2657b156595b12f11657c862a67b2e862f4c702bd9a4f4f599a3e9b250cd49466a969a15f2117b2f8aab45f8bf5788acce8e33c5fc564ecb95c041fe425d43fa8c4e84ca75473102bafd3a164ff21a385dd1cbd2627a8a19297b0d7568f55baee7b3f04cabd5a98c5626264bb4e44a67f25272bd2d615f51cc64af50ea7a87ad668e132bf8ab2e670f)))
(br 128
(br 138
(packet 6 7 10 0x25b2b25b0319616ec5958abb2c83caca784ca9cb716ecbaacbe06bf2062a547938338af30857a3f032be8faecf2b7a68af83fabd8f370bd668c7a3c9e86fb0cd31ca39274516b2935f3cc8656d3)
(packet 8 8 13 0x4b483841e872b52b2414a96ab686fb083abe5657d2f0b795d35f61457db2c1552cb2d7e147b0b2c96cbdf6a513795c1e4ecd049d146299b2d1ea12745292f53e94515e4b6af4762c860ed30bf528256a98cd164a0a2d1d52fb978ae9471a753a2ca432e8a176639463ed4166adea72d145ab84855266d1d9625a1ec7966b1c46431d9afba3d143d8c77dc856f2b02dd52b116f21af84ad9ab72aa5559b575fccc4e89d6592918e9d18a63c859219a4ed15f61f62f76794d1c94866ca4f6b72cec796cbe9a5042ad96196bf11a4594f35b4c6984eac521a7aaed74518e2ec5db1e425146686b4b546cb5fcbc2b51e3d54718ac9908acd1e820f5a4d7d4796cae0f03))
(packet 8 8 13 0x1562e89bd1c54ca49969c849685d89aaeebf0725e6389d25f2983cb5a7130908b150a5ac718e94a42d39594716f2d09c8c3d4e52b72ae5ac712f518a3a7f21147586429927e2735b97a8e0ed389c544945b84e8b7a3aeea73917618f6b18eb79cc545dade2debb9c9494b42ee8f398ac1e2624b3118e31c35d7663d7d474e854ed6a38ace6670f063c1c31d264a44fe52bb4ab248f8a341d8e41ea70f1ae31e0e28c2e73da9cfd0787a76724bd0f33c57d412932f94858abd0f1762af4108dbaaf75594b4e8f079089cc1d1f20e2dc3fa943f96e9954907a0afc5388f25ec725e2e5332183b4c28f31838b757ca7a8e486bec727a1e4b5a8627539cc3e2a28e4a4bf028d775351e52a95bd348f82de2715a98cba3ce432e8e127295b9a64a469c558f2f29e4fd2baf8d397865cbe5224329a3c1e5b03)))))
(br 103
(br 129
(br 120
(br 101
(packet 8 6 11 0xa30a9ac85bccc2ad536334a54a38bf64a744e825c873308a4ec7d2ab912a17e273634aa454212ac94e8950df4751af41d51e09f275587519238d84a79434f497394b863458559fc774e88f11e750218e29764a2d724cd27266bf25613339a5d27ac96f3d0710a13e974ea6488f27a4b5bcbe12b52aea382acbf579096755c5a9574ed3c53eae5f325479985a9dc2d4969705ad8d2eb7978b516148522ab0955ab264ef5)
(br 126
(packet 8 7 12 0xde5f89d28ea32b217bacd568e8f242649770b548d642454765063a56b290d1f3743939470eab709655cbe23ece3a8f55bd64a1922a38faaca392e28f2d13339ac8d71ae9d0be51ca3d65af2d51860d4798d3c4e92a27546d7097ac83eb5d471f9987725c3bafc5f92e4316e4bc7c5a89512a676386716a5b25e3eb997aec2dc2ed1f63a396751cb70934b96eb90196aa93338b75a92ad799849c7c96aba5655daaa8b7723e2dc266862669e97bbae65efb)
(packet 8 7 13 0x212b50c70d2bbafa544256a5dcbc3244ab5d7631c0fe9d55afd4a25425d7245bd44b9f663a965e9909c94ac716a424a1a964b275585acbc910be30f4f99bd4274e21c525848af89746ce63ed75da8c16a52a8cb1a8695157b197e1a56b3f558750712383c8474b92e7295041cbcba08f1dc83b195455a2d2a08b34a54a36bad40cf57b98d7a1846b5d2d5187716ad79fbd57602554745ad5af3328e22d4a5149ce1c24ef7772fcbdf6b7)))
(br 126
(br 125
(packet 7 7 12 0x49ce49c8c3acf398ad0c5a8ab156c71ae5ca7673472c62b3450b7a4c4e5a4b42ad6f630c7558b79cd9c9cac409eab9cc4e8f1f17e2c51e4844999c4aac424e424a88b242672551aa90cb44926b55c8d70039d86872133d7dae931622624e6c29389d1d3b3312e0a7d5467a3a75222dc4848b46a4c968aca5e3ebb12e1e49ca763e950934bad5732f)
(br 140
(packet 7 7 12 0x2a7570abb9ce4a2967a9cb41577ba28bd8bba7d170629e9ca7451cb412da2d6522ab0b164b2ea613a5a9794a9791894edce8b59a3c9c5bece2e727a9864c9ca9c7f173f0a9a8cb15d89709d46a8ca9afc5f962b965cccb3a664cc35d0741ce68e0fa98d1d5713)
(packet 8 7 13 0x548bf4eb2c16a8b5c86f0cab91395cc7ca2a727d4eaec276929f9219caac1f46f4c8990774ea4d7228aa9c9c5bccd9628650eb3272622745b9bd473f559774fc55c3ec9d3b2f27e97c046585aae65e02febf6145a76672164d542dc2b31f9c92751dcc31d0649d475328e2caa3d9d4628e4343153a1863d0cb78fc4cb39475188f28eb3a8e4f7b558a296a2d5936728a47ea6b711a203614a8950deb54eb5c5a85de0f4320f47107326cf275582bc9c4c87b6497d3a911321a5462dc34a8d8e2644ca5459cb5a1c04a19472dede49d13a9a25561398f8a3d4cde994ebd43d9322d493aac5f9275597cba26290aae8e0d79097f430f713498b564ae5764e49cd64b90a3448ac8b755aa52252455d1c5f92ab75ca348084cec2b990b25972d)))
(br 132
(packet 8 8 12 0xab16a95c1c55854ab64a6280967d5db1cab5aadc25c8b529761f497a445ba2c90a5d6acb14795a662cb3f4cc16b4595c1c2d656b716a1072b0e73352b2d7f550a3945b1c1e560175236195a66cb5f8ab5ec2744a68f7b8fce5070939174d52b2d460a1568a7af62a16e7712746a3c4794f3ea0c519ad6abb16a2dd7a0fb4508b44d3425c2ea2e9aa952b2e5f2d24aa2892c9cd74e8bb05e68f455dac42731f24c5dd1e8a24e4aa35692b17e2dd46ab24a1c5561ad1628cab47b2c24e7d55b1d4a052ac64a8f273071562cb7795adc2ae9e5ece64e45bb5c2dce655e4eaba9a8c55c99d3e8a4f439ccc23d4a58c9ea6cb5ac6414f3eb1d6227b630bb5bd6b3327a2ae3f395b93d097a7ccd9615b452ec5a897a2a8eb9035a952e1dc9314a9756d3e5efb)
(br 122
(packet 8 8 12 0x27ebb4bc9f9960e2ab9cad4658cb20e9924e13350c8e710de994ec8414ab965ad57f5516e1934324ea191f9ca8c349434e522b75592f25650d594848fc4d56b7143069a4c1d3955a8c808a39fc80c9ea61730112ac9b0b2d6a3245d546898694a6425d1299087d48a64227495ad343786f4c929a6927b0b2caf96793913a791331c518bf0f2474c8a12659244d6f77a1929a3c1ca7a8e3256a50cb76391fac893ca449e0e4ea654653c1425bde6c34322b5389ce5772d)
(packet 8 9 13 0x7948a32ad22a04196f5fa1bee42c71290ab45a654a4bc2ac55b2d4ac9aa85bd7ca19615ccbdf64bc16f63a1bee2a3ec5d6324bc797dab48c8478a34b8c9b1b2c19d96fb232ab388c9146658bab2d1f1992a968aa92b204b97e73a2b2d4a2dc5bbeca2a57071f6ac8935ccbcf21078cc9c5b91965a0f2b0b0b2d732f458b717255d542aea60e2a5a2c667eb519217eb7488a912b256cb54a969a14b83514a28a5122c590cae0e2c2b52f239b1cfb192568d75baec25c4494d54aad4a1cc6baeecea30bbadc5bb1ebea38afd8c2e56abb29e192b54aeeeab83c868618aa328aa1ac6b72b4b087db165263a64a98bf1f65ed96999498ea50a2d3c94d0e423ec2ed2a31d4a2956b4305da555b45bc88aab464ad43255b45b0ae65f2d)))))
(br 125
(br 99
(packet 6 6 8 0x14a296c2739bc850928616396d0e4250d3312da1a55e24dc8fa433308fd8c8fcccfb3984adc2dec628721968559369d0672de9f2d8984dc4c39d8e3efd)
(br 93
(packet 8 6 12 0xafadca6c7c4d89512fa394f05fae6c36717f478accd96116910632a92f3c92f4daf56ef119632ce69582c56a22a8f2f42ded747ad69ab7078d3d6e0e6b52fd39b3b2e6625c23d6ab726a2dc514c32da785acb5aead97c240939ca752da1896adc339cec62a72f17225a631624b9a865afd274f17218c4b26c96c4e6b670479212132f33a74ba26a9d5e884a6b2f96b5c8988f5e895968cb09384889a3418d63654e9d44bc9d49a2cee2269684fafd96b917f0933d1c4a89b589211369578ade66fd)
(packet 8 8 11 0x97a4c4badc4b8971373f92e93a78bf39b2c8488f0be674dd261628f26e936589d4b41cc6749b2d162f4cb2c2426a73511eb7226116695ca6e934b89926e5165e46537a38bf39a2d1f162458327168b25ce6cb1473996e2cb4f12b4728e733391308b5c99d3729e898950cac596b5cfe35ca7a5f21173134ba4d52fd0bf7e85fd1c4dd6b0965835dfa5ba4c7e84ebf57e2956f2d12a51c2fe8eb94e8a38a399ce6935ab2d162554f0b0ae66a49bf409b5bbf52a2dccb0933985ba6dfb675fd4c2aab712d5bd4d362dc5e9354aa0e9e165a78a525a5ed3eceb784cbd2ef1)))
(br 137
(packet 7 7 11 0x2870717b091a4a0d6e5340fab75ad248396e995dc542429d5d8c9156c71573f06ba76720eab535e7e4cc35cc79c89735e669db2a4c26d464cc99b5d76bd8c80d2b74bb1c25d3a47cbdd6d8e9b07b18e1a52e56d6ea39faac516ce4e6b6272a9a5e3e50cb2d4c59cc73e97ede35c1324b1ed2f67145b39ae35cbe9d99aee5afd)
(packet 8 8 13 0x11912e25d2a9796724eafd16331f1fa0196a68d51a4c07d51d96a6bd8c84b4f12d65e3f4b3cbd1a9716e2dc4ea8dae146bd4d832b5c9688f5ea6d1a2dc4998e2d56ea339d7e3f0922a177a1cb5150f592bc60224d1927ead15624d1e56858c657b2512d93c1e132b0b9978a31563d57a25c4b9466712e8b5ac9de212f57172a4a424845ca42f1a38b11562f546f128f2d80c9dfa5541264bafcb0cf6c73754c5f83ecf612f125a0bf33d5de22dd0716aa9c9e12bb9595f28c4e9593996751a5c5f847d221cc8fa453b19a9c9caf87f0458971fd43835fd866e54eae0e623c739ba8c1cd7a16a5e9cd2624d4a978f8b3cf54f0bdd65e31923226e7f17683588bd097398a541c645a961528fd494a52aab5accdd475393c2666cb))))
(br 91
(br 129
(packet 8 8 12 0x41c8992a5abc45787d5a91383bf43b936107559e33989bd4265fa4268a424f52263d4be3d512b510990abd56c503dc642247b3e92b57b1e9ab1232225e214584cac9b1e2bb5e826d76bd98895d1431d2a162975ac245a844ad576f1a6ccc9c889273594bde24e65a26c1129578aec4d89b1e2bbac84e5e2bb89af4225e22bc54ecaf189aae7e4e42ec9b6391355ad431d364b496ce62631d1958bf431cbd4a858a5d6b09a6c7c26d761529512a5892d5a2bd8a1944b87148a542bc9549ab5e24c42eeaf3f107152245773f4a8f189ce444d7622697ded8e4bc499770748cb5eb290c5908ad15ec53c84d98d6231ca94a84dbc47944896cbc28a7957b145d952954b8c52f45daac5d8ab5aa242c52626d762acbba992b136bb97a5e7e31c4acab7ecfc6397e18ebb97cb45c94795857b143995eb5a1c860f01)
(packet 8 8 11 0xf52be9a22e5e31e42fd0a1aacbd3d8c751c39cfe0f090795e84bbc60243c4d95e9718b4d7e8b2af54d04ad7c97cb69a9784ccc2a56228b4d48576849091762ec2bd76f1adc3e862ed010b54bc24224b5a6bf666cb1e217ab57e8ab15f99bf61e42425562c71fa89a68a1aee62fb1562ee3e29cab15355aee7227eab0c52a5174715616b2d4b88790e731f29a4b973332be15e65a694da989963896d6c4ae8e2beb75755aedfa25c4ba54b52ac25e663d652930f545a9ca6849aad6a11a40a5c4a89ca56620ef439fa4432abd7a2872d15335ce457d2dabd345963e2647b1335357cd73f7aaede313))
(br 85
(br 163
(packet 8 9 11 0x52c3c21f1352bc469a3c1268b78903058d3607090a581c058e4244254b2569ab449cd3808a1bc61e404951eab181b2c63921116fb938b124e524e6fb879410bb57c3e2631c2be7231643030a4d7eae9cc4c4055e5d846673134e881abcd3206899f5ea1f71322657c0d8a7ba69210f70310344862a2c6b97308fa74aab13bb4cf7139fbf4898cb5785cc8457c24224ee0ee7d2deaf7ec4d76484212a1909cc6287718b390f63baedfb13698589fc8792b90a9e18afd89b4c908b0bf6262134f3f85f44c44dfa1b5ea7b3baec7e8316aa5d16796c04b0bf6423149c926b558abe0707)
(packet 8 7 12 0x10789c3c89a5a8fc0c83a5a145929ec93b2d0781c042fc63c4d4a14380a069510363c4d5a47c49d7f0165bc434d5a13b29658c71268098ad38393f0d35695f0720e40c41e56d356dd56234c69ab45363e25da6cb9ec243ed7e21ebb8992b34cf514193b2c9fa4f0318a4eafe0240c698d39fd649f90f4b693138fbf49c813b295f93189a95e213f84cad1e13b0334c40d8e4ada70923e2871f6b835d2ad34991353bc55a04eabe133712b84a1e1ad0113b1f81a5d9621e18f0394cb469850c49d5d3f39caca193f18f4339c0e53090c7206bf9689fa4cc550c25c528eec7a1c0e43018389bbec9fcac5061e959539fc4c63a0e17f3f8195d2833f1f62bd8abf27ea198b2195c0450e724dc81ce69a5140b596dbeb74989c7dfb5f))
(br 151
(br 73
(packet 8 8 13 0x9584e52dbdb4d3303018b2d4caec9692d4cb1e07010bb3d5322646b8bf93bec5a8b5266f54b88b3d69acb80829d37290bb4a895569292fdea1b48952a6606f115f698628472f54a25b5b12a1367f52bee9ad3568c7256d325650c5ad7e06bb838bb34c23c47c9da6a541c0d7295286b5aa5d97090c78191f0ad4bb15a631c4b573075d869ab41a67d5c85f5da4a53cca9d31434d5a12eb92ec5f20f25266839953a1a65dd4d8b5f4c84bafc6b850a5cd6d313a4daed7a18ebb2729d0fb2eeb3011a62ed7355033b1e0647da6f5044aed7247ad42a6d37a8d36bb169afd)
(packet 8 8 11 0x6b88393bec0bd536029799b2c8989992507849133141f66662a5c89c1dfabb1767a8c57e8fd2f43c66632ca25ea9612d307d8971164bc0597337898e0fd425072b4cc18b4d26a4e69b337ec4d761dc275e29712a988ad4bb1c4a6121e2915e8c718b4d7eaee0611f2d2665d84da3e972ee06f11964cc63c0c155362852f2956883a857625c8f41d8b0923e47d7225d8a27c97589075d8f5176c51767a98a3fa68d71aec50cab90819ae9e28626bb4c86b0bb2735b8f89b25e669d26e35ea6c55ebf5a67b))
(packet 8 8 12 0x96ca5770307d9ec90c1da641e070115a3ec17f33a6b2e0234caf81bc4959a615e7b0da52b4d5a0afd5c92abe56d30c5818b995f3f95aee0f091f65062640c58862a2e26bb078c4dea62abc19d764cccb45ad48092b9092b17713a293340c99c4dea243033ed8a7ba6890cac95c0c63a07139f9032062bd62d31198982fd235f23ec257c486ae5f5caee0efd05ad35332fdf613aaf41c49d3380bc59611378c3d09078bd61ecb033a4ebe4ac8c933afc4cf6fd1195f9138784eafd63426c3075d8f10b7cdc4dccdf6176f11455bee62c666fd89d3487a1265a95a60af7ebec999620afa6ac5fa12a970bf4bc05e2cb2129885fccc25d2b09658b5266bf44dfabb09d4057a4948788f97aad176cb84a567a197093f414acb849fb4d58b4ea69f))))))
(br 122
(br 120
(packet 8 8 12 0xbb16b2ec122bd51b2e1220c25ea541a2c2a6915fb2c4b44ca76421cd7ebb83ccc0a59ed96bb8a88d27a43b0c55b2e12090a3490a958ec31ee28441a7586bb83cac57d579585dafe6605edae7b390ab2feab070815e956cb097c054a4ac95cbc50aeca58bb99a8d1a4cd2f04ae7b7d61d5c6bd2d3b25848a1d553d25e0d73d97d7624d869d18697943159a5cbe5aa520262a7a20ea19589ec9cbb0cb1163ddad0eb7a1a3642274639454f5772512e2555608d1eee62bed7a1a5576b7286ab8acaf53d9c92d16e915592f0bd97c040ceb797ce45bb5c6bcc696515390ac99c46a5daf435da8e3f03)
(br 93
(packet 8 9 14 0x133287131154264e024d1b6b93c0c8a87384841ac439a353b3383d540af5f8987ba260f67ba26a142c0e721634d05b91e9150af48985098f13a69960f6a108550ac60e7d1334d852e4a9b40c63c4d6e0c730922a183a3612c9055a4450cab48ade2607b14f2ba4626b7a98a18518bf368d34f52c15d425bd0eee0aeb7a9c4c9985a6ef072960aef7a9ade27152b2a39561ef472733f083aae8f7b0ae0fe4728ccb3dd0eee454939875bc4ea7034c850ccc519076194719683a464f031ee29e6d02cd4cde91638570f750d0c2f7671263da869e09348823c0cf6a1a1dde0e156a30577b9b42169ec707bd3d4b9c9033de869105199e0615dee2458f535bc4d1b2d)
(packet 6 8 10 0x5ccb44d91565afc6585fb2e5aa310709cc251f2b5083de7229aab15646ade13036482aa8fadd462eeb72729395349e86a355c0c40d4b5b86184d5429146a8c5597b978852a655a451ab79cc4e5ac7)))
(br 132
(br 98
(packet 7 7 10 0x2fd17071172b12752e5a2734b5589caad8f13162162c75b896c4d8212e45b065efb16eaa9f624f55055a3582fb24e28c49d46919c8b71279788b9ca8d1af19e9470326cf5389889927bd93fa5a35473929630c9cc4df72f96820c39a35834b15ac9061a754a4bc266d7b5897c045bb5e96a346bc64b03)
(br 94
(packet 8 8 11 0x187071375084966ea19593564b2c5091325e99b2e5aa307b61939658fb14526b3950b2d2e4e4cb1014e63f0351bc425cf7958a36194b139a5a6d03051d4e3e99b2c47e0626cd722b3989a865a20d2b012e7d8acad42cb0a38fc0de22dc35c99cbe269712e285ef157db048384191e16f130f65d50a44a384bcba912264bcba855ba6e4a12fa785ccfb2f95c55e2113a6c55f61872f27a28c61d163f031473312e3293a12e572742058225c8156876ce2452f26ac125e9986535a8c0f657bcc1d42136850f65509ba7842b25224be66575bc4e5abb)
(packet 8 9 12 0x4dbdd2b12b7bb2cab08749889c0d8ec9061cad7e5582865a8309197afd762fc5fa5abb02ee72a196c4c3e8c317713508bb5fc0d461e36d1863eecf550fb428718192d24975821f7031f63ed763dcbacb10643a9a186852aa5d102aada64a16d959af373ec92a1589132aa1617b96189d4c4ddee176b789d365afb146146136fb89d344da758e30cb0820ccf6da6c4c4d85d4ecb576a115750996041d3edaa11960fac750aab4d7dac55a4dc5f8fb32e5b331f649c175465fccd8283103ae881c1e5a55c7dcb4555830341d1c50847b1e4a26ecb060afcf1bccbcfa3043dd06cb055d870749883d54fb8182af4b819eebf65df53b2b0f75083dd42c165903143139687b8aac0c89a858f4d7dab54b15)))
(packet 7 9 13 0xfb60c657af714549c09752b0428ca1a46cebb93af65a3047b88b54d148cb5e4b031538184e9464bc26d46a54c945083a8d7759146a560b0c7d8fb17f0761cd632045a56bf99c1c4ce621ae2dd569514a4f498d2daea38f8c320e6bcb643036285257b271ae65cac938091295069d9094717acb5fccc97a8b2b61c1c608c16b8f729f2b182c31764cd82d7a1bee2af1))))))))))
end OMA.W315FirstRed
open OMA.W315FirstRed
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro r h108 hp hmid ex0 ex1 ex2 ex3 ex4 ex5 h3 h15
  refine closed_to 119 (by decide) [104] [106, 145, 141, 157, 133] (by decide) (r_init := rr) (b_init := bb) ?_ ?_ closedNew r h108 hp hmid ?_ ?_ h3 h15
  · dsimp only [Bit]; decide +kernel
  · dsimp only [Bit]; decide +kernel
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl
    · exact ex1
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact ex0
    · exact ex2
    · exact ex3
    · exact ex4
    · exact ex5

import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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

def rr : Nat := 0x2000000000000000200000000800400000000000000000000000000
def bb : Nat := 0x17ff000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem closedNew : ClosedState 218 (rr,bb) :=
(br 126
(br 105
(br 124
(br 92
(br 72
(packet 7 7 11 0x434a490590a9c5788526305538cd126cf08cf44b6629e8499659e28e9dcc42631b12b438d6aa2ab2182a4c90a62a15398429e9243c41526a798a248b89b2e34f8688db3449a9c9194e43d26a1149a2c166329)
(packet 8 7 12 0x14f22657ca78a4a8627478ab0cb091560a27172c21055391347c558644c29d83458b9645163218a850a7618a5438949652661b8866ced8224c658cb669bc24d2d20a7b94724d4f3b3096b1132311665d1c7b88753cef028598c3c25cc2478a1484439052c3199da9e6114928b19a3c552622a45d5e672c298889c08b0cf49dcc4c260a1d8a23c22c98a150e1bd2e9b67882905abcc440961a791b2575798a4c51a9ea110225687a7abc466422de2629b27c650f4386050b312332182ced4ef30898938c986c2232850c53390b8125a22e32615093d0d650a5c8c8a146466d56ca3343355f559ea9c196a52849ea587d276a74bb1642c9))
(br 87
(packet 7 6 10 0x1029d02cb35324f48ac8502a70cd4c93a2645668290cf54e71107498a507d5a93d52a049d84dc5e269153c344e52b0554b27590b354e139464d6c34ea5413e9b5a92d16a2431561c653a44c89ad412e56c353a844b89712f215283ccf442c1c2967a22b3d2cc844aa0e456563254f61408630d212d0a8707b8391395b0d42c5)
(br 94
(packet 7 6 12 0x2461a2453144a6c19ac18c93121a3352ac104ecc52a914da8c3342c9c4079aab352a4eb06320de3094160b344dd494da461a11261d058a2743fd0ec513a9119a33672334913797532c1652a91334c28998a7c5a89109b4f8a31466122a4b43d1e2653ca32276108312f439852f4b1155aa6dfe1ee6704da8cce83a3c5044da8e8a988f749a1d86a1)
(br 90
(packet 8 6 11 0x5393a911231967f926594d91319f4923621e273b53a24183154d81f4c24c512cd26240a14898814288966ced4f190f752963183154d8a7b348bc4c66866a450b49122464c23dc8790b132822938150522cd44ced4f0d0f341d0e505210c2f79d90d7f88b9615398cc314e185ee9f08f22ec213d364bc97a9c9625ea714e2da7cc246445e72a3d2546878988548465946539841850e21d4e890a39c93b2c8931268730a7662a1)
(packet 7 6 11 0x850a3cc432a050a192611461474725a15428714149883a77410d645cc542a512a1f44e9c50a1364c51e99498316564d99c62a3d421e64f65632a0486a448c8b5c4c19522cd95d5c233074d866a649119b4795a4c43946454af833a14971395a854ec308aa94526caaaa9cc534851b147f8439f4b1b0d4e27cc50d6436baa7529848b8f31934f26e1a8c8c57fa5c4854e7f94b296ff1fe27e8f13a4c5542c1)))))
(br 128
(br 145
(br 157
(packet 7 8 10 0x46c2e4336aaa7bf94c15d1e2e4162b92ba2c298cb2b92d2e2e4588b912af529a2ca3a6d4ef304db351e59d5e136af338b17b8b11624f4cb18a535786111e5705358d7d73674b9ec3044b9eebd7a82da5414d62cb5793d3dd363dc9ea2448582c92c223ece08fb3d563e22ebdb6c642bc2f5967f46967bfce59a9f)
(br 122
(packet 8 6 11 0x18411ef34dae466850b349eace993dabc4d8c308f8ca6d722fccd32d5f4717227ab911b4cafd0a2362fc7ea30bf8da7cc230c65a7c4694b5090a9b10aafa399ca59296689b19ac350861b355f070be284519ac5c835c7d475b61826542bf14211f3966af447cfe47d5b37ae536f72ce41cf323e51b0e96037a8c9630e6f35d3e3620f4b1325ca1464a52224eacd4da9c2845e90a2f5969f0a76089512aa35e95b32c659ad726fa782df377995c5c9875e91fad9bd3659c65a7c0b3d7d721ad7f5b4c9ed5e97)
(packet 8 6 12 0x8ba6c2343dae41927d4dac59b590a31474d9b8cda3c7459ec623b5526f5b5790708f35d2d8619a37c1c54d3f3715f171198e931508619ac2c93e7f1ec98aaa6f66d1d364e452ca5a6ef34f04ba6ef28cc771ebd22a838bd1465e9bd2e2fca329e9728e12e6f83a6e622c65785f85fde69f5d454cf478e88cabc4a5724a6329b1364855e17f989fcdf0745c5095e1179cd357a102570d67b0894d9bd729766b2c0dea37b8af4b8c326eaf3d853a326ba589f2bd176594d4e4a9937aa83deba7919361a6c742737b9b8bda5aa613258e73852b662e6f5da6cc49b8f72f8a7a5a2a3cc658a5e1d7a6f4b91d2ba29c7f4d0246726f7baf41bd2ef366d65371f)))
(br 139
(packet 7 7 11 0x1551134919a3363f4512e26ca14391b10d6494c8fa6d9b3b0873091f13ea166810aa7a5cec5889ccaca0d254252c51a063ecd448cb14b9cc7c2bd931d13dbf9614f592172cba58abd2c5ccf6ab3b4bd34526aa52632143491722c41be96b92bd0ecba2c1ca092b26e72a48c29864f55f3909ab0e974912b2969b8f843d2d96b9a28b523e9bae63b15)
(br 121
(packet 8 8 14 0x11d23a2635730afd63262126bf428adac75904fd363f832376b66a6c5244799a19b494dbee2b471375c89f1eb1f09b8f96f27e3b3751c28537429378fa269a2326160957159ae89f09f17e9bb5a16af1b2be5645f6b34d9bc7e6257d4b17e17ecb5cbee2a6709fd9d728c8a12e42d59a0b5a4a8450ae597478a8c123246693159593119a4c5eb4d8da1c215722524c8bf5c9845f88da3f555ca1423572899887ac643d6364ee3e47ca3a8662616085793551d874929a57e42b3c7e2aa70b3becb16684aeae9312b9b916b15c845b353e2fccb2e413f4d8dbd50e087b7e1c2b62045c97a4ba6e3edf3705c902a72328b2b812a6baaae4df574d92b2be8d9ec21b572ba6c204eacb5784dd5c10f5b8c81eeb7190b9ad93e2e43d6b2cd2bd542bca6584f75f8fd9e7697)
(packet 7 8 12 0xa7a7e196cd98c3c8cc1c162a73dc7b88f1b54ecd1ee8da5e7e2bf1b19b0f988a156cb790f46457a3361478adc3ed6576373f16b87a373143ceca299a4c5ee2bc8b87828aa18cb360ec312e5554fab8afcfd317b8cd04dd05ef3f0ce2844dac4bf7b9ec5c89b7dc568e17e8509b9bbdc2aac99da5c1ef474293b4bcc451caf4cc553e3dc5ca3e2859b3111f53c55871d))))
(br 100
(br 156
(packet 8 9 11 0x21c2c5029b044e77615c82da1c8b66a9c2bd9608f79abc50bfcf629c23ecd5c9bd360af479ec2e5fe6b3183fd121fe6150ac4978857fae5169713a62937508c50674da856251c82a4267142c51264dac5720c590862c85021ff7f50abc43542b108d5388558895c854210ab121a468a13ec851619b3d3d43d67618b05257172aa9d02b94b85ad0444d8a3367a44e1ab144d3432e2e1555c887a05eb8111740d863e22c8fa256123e19b1f4491f0539f562b9c0ac2814867a2d457a745c93b2bd2ea711d0a612ccf3b53ac49dc863323)
(br 144
(packet 8 6 11 0x8bd255f18aa39ec4ed4e4f58a435432315f5c95f26f5b5289f13d9da9e46610a14393d2e44ed9622d428716a4ad624f4d83ea6ca1314658b1509853e1f4295e70d22e4ee5f1f0979ad86116232f31da967641e26a153d2ca390d438579d448e7a4f5558c9f40f6814dae44f83ea6cfe0fd5ea158847d622d4c29e9f441ca79419ddfe5e4ee470d25e9188783ae430a3f418868fcfe2769492d8258c4392345cc66b83a854ecd069538a74655e24c49a9c5383ecf6b607d20ceca6af6291d05d8694f8ccec529848e81d632a79d9ff7f50879a4c14cc35d12b8e8c515f3d7f8933fc5796323a79ac9b29e1f516174b098652a123a48e9e0ce93096434a6639da9d7297)
(br 160
(packet 8 8 11 0xcd2bc8689f30d42f71422849e1170d116a130913031a769748cf55ec510d13f5721d9a19a4bc355e0c31909f21d4b0d6591d23a428cb91a7c8e93b49a5c4f64612e6b838faaf628869f43f8a51192aa25163108b41e1a4914a4f89da952e6150ac44fe764744351952cecc211b86a952e27f1909b2db19978464db2fadc359a0c4126c558a5c1b411f6391c34e2cd578cd04f8c6cd60c3494913a4cac5295e102af4b897112cd041ced9b0d60c65075094b142278c44346a4ba442772386984919e6af19a0c2a53fb0c8c89f0c319979074643ccd623d9b0d91b05eaa7)
(packet 8 7 11 0x33517137c090755ee24b517a4917b0ae42c5728390745ee245ec2c50619e6c252636f514b26d725795b1872f50861a9cafb097120e41e4629de761a787d9ee871625c5722e41c542b145a5c5882d99b5b498b7adb5b2c33f43a9e770d053ae52e45e0e16a8927424d72252a5083a1eaa8153986c229c4bd2e1849da5d4eb9094b354eaf5089d93e123aa90d28652b94b81f526a513b668a1142cd52a2c48d3b5ca5d4e615889d19ab128444df69e913246f510d509597ad2cc209d92de6f54b841cecf51429ea530d27a3eefa8ba534966a9d8319))))
(br 96
(br 148
(packet 7 6 10 0x4dae498c142958a294b93092f2d0f76188ccc51509548b352b4daf452e9229d864eca7cd61e22a66a6c43b0c4388729d869518612c454974f2765d43a2e8e52421d4f3b17e2950e10f0d184a58b9b2c554f4f14e6199a9d8cd2928798a2c4e8c353a55e6a1)
(br 140
(packet 8 7 12 0x8ba8c9f07a9d6aa3d6cb47043a8deaf300cf559da6d7ab127630c619d49188321e7765509231164bd06f37aa9c9d821d869d12a5061aa750853c8c438956785b6830d53bcdea14287282a50a329de6b913e28c9f19e872462b76735a9de6f5b798413b40bcd722e479a954248c895e89f48c08ca0a6e5e505459184b12a8fd64ab82b94ecf4b9dbcdea97246246a72d84fc8c98bcd4230c5092f89813f4526964a3bce629b5ec540873693e895e8bd2da2644ca9c5e94eb1aaa0c4384ab3d2e55c8b53a7e5e09f44a6ca147e2e2f42847612b3b58ca6163449b4794da7e46cd)
(br 152
(packet 8 8 11 0x5ac96d1c10f5ed1ef29904aa7c4fa1e898f88991f67a24d208aa6d3e895ed6433e5a43e3eb910e1f5622c52e2849d1418aa244ecb6143154d89b0b6873d8a15e52e994fbfc83907a38acd8cb11050bd4d9bec6896685898a992e52e33466d8c6199a3353626e36994f93b1ec8393b7b93b53b361f230a791949868b91730d0b9566375d30822cbe9f2461428919eb18da6d471628766859e765ec8c44844a05731f2b229ca14c869142a75c9494f4a094210d7acd44c6c285722f34144c352e505470a1a387fa86834913dacc7e2af3)
(packet 7 7 12 0x19e9b83826d72cf2b9594f820d3669136f51e645e0e910815c8f5aca2d4f5703e916a734949116b9172c550829d9f077a99c9585090d0812ea9d72f39d84ed7269172a17f8f33143a91f62c6c2e5e629d2b83d2dea970f35c91729a29682ffa49132924fbfe3f1509f4f40fb552854ef54c8539a4978aaa654ef51fe58de627ca553a86921ea2648126922cf13d48a9d72cd))))
(br 92
(br 144
(br 72
(packet 7 6 11 0x53c8c588a153c1c45936cf1fe4150e91853a4cf50be414de9b67ce433d4e26433d4f1f14e29deb392d843a8d964ec22d4ecf0ca29d9f39498838f729509843d887415621077aa6c93678a10877a9b4379ea46d26cf53b34272a74688f9b53228c9b408871ec8283cc8ebab108131a9d5e45c3d91743b159617c19b558da563b0f313337ad9ac3086695cfa184be814987b1265398d4297)
(br 121
(packet 7 7 11 0xb522aaf22a671198aa1c079adbfc9ba1cd6184cb409192be27e8795a8516971264648a99c4dc5d5e284ac9477fd948ccec8bb2d0e256a14344da7641479578bf498bf254096554da2d435d4bac45f9162b6874991522b394348c90d1324095dea8b4d88c9ea531023d49a45a6d2ecf0930939e99e76285464555e26d314ec359f495a764da052e284f52775f4ad16a7)
(packet 8 7 13 0x4dcecff1872309ba689307648eb6a3309ec4988122d4ecf2464c5192ba0d6937fd3e0a33ca4a333b8ba5c9b85863f4bbe91722eaf0b14db2ece0ca6b11acb4588ba04a4d3c8b9321950e15c3f92d169b2471950c54336621275f61965115a3d3e532b1592475da79392475d7a923314ab923a39378ba86c20b1335367f26f5d1239da9e620a7918f56798429d62cd19e15dbcd3e468ba5eaa3d49dcc448ccf7ad54585319d9550a1a7a767a9e52e262970faa11ea1e52e1967f49a54162cb3d6aa45d428b30d74ad8c5246a1b0891a85ea20a9b09b58cee63392468bc54ce1554c5262467f508cf7a9843ca46136b198ce4285362855e6788b53b344168e8bc54b31d)))
(br 152
(br 72
(packet 8 6 12 0xafc6d472762962d6ab478993b8fbfc2165a05fac50ebd1622768153a1626186f719ea725e3f0525a51e5629c4b4caa3146956289b32c6585396d371ed54499392dc15631d0a3276a719a9b8f8cf2644b9ef5316d9ec14ad8894dc7c4492e33d4f3b428c5508b11844dc1c4691b2366e975e84ba8e7b20e3152e6f65c8c48e3686886d242c8d54e2769529e9da1e9313b43af60a21f471e7230ca2e8f72f52e116650f66166a4d4329)
(br 121
(packet 8 7 10 0x33c32d8a24d9e670938a8465629b9d82fa4d96872be21c43b3d2621d42a72464545fc3e8e19b1b14782c569224c618dea78fa8c4789b5f845536bfa38932fc4168e8f339471bc8d882d1e2b49232b3ced0e28f052be13723b3c7c509175720a4588b47ced4e8511ba68b12267624e524dc50a775f13d4da77679184354eb129315112224e24ed4f812488d17a4391a8922aa110dab90e8a8bd10c20b4d2595512810ce4ec9a59cbe2990dae88553ac672116b12ce870bfababaff2ceafcecc297)
(packet 8 7 12 0x20e53b0d29115618c3948cf29c51e931528e9dc4c2934b293058a858a6c616974789bfc9e94e2c4cb0a7a694d58cee0b239c99c53d964ad6b61849a9e761ee2ba85538aea150f3b2761874da3e06520bf589ec56d46538a3659be470f22a0b2a712a9723f152487ba85150a750b14828811054a9253629e32b19c92d4ec5087b99d263dd2e24ccf538a12f52d519943feae1ee76105abca52632c67ceca74f14729d872b19e4ed572552614e5b58c64c31d)))
(br 148
(packet 8 8 13 0x1150a49e62a185158cbcc3cc7424de625c93087539854a43d1912b43d0e8c9867e5160e45414a878a88749bcca6a2b1d22a22a8723293798cd3de3a6122b39b088ca770f0a78c91909330c35eaf3c0a84b687d907869854245d0720e45e576d0f3a7c34f213b1e5f7598c88bbcc1e7658aa762575f2af378ea8412f1d5e821d429530c66c2276a1c0ac4237491e64366f232361eaa18690d9c88987d6ca2949a3c1f0252d3b256a4cfc46d7a46e92cf25a12b42b0e1f07b897545ec291)
(packet 7 7 11 0x79b3c43c9d99ef39e826975632768730a9c8e86d14953a24369ea797982cb3bb386b8ba3a6713b6789713b43a9d1229c45d1e2af340d843392e4be2a45c8abcc0ba6379c344bcf38aa054ea112e1366795e572721c676a2a5de6184136714bcec91a8a26e72a1339550f3a2c541b48fd663a097206b771799841f59e8684b867dc47af3067dc48a6740ce54e5155947c8399a9cdc61eb1))))
(br 88
(br 140
(packet 8 9 13 0xbf116a725e8ba84678cf53cec4bc5fe3d7a4c467a9e76871239893b3c91f4ec9e4bc82cc62a27669142794b87914797c544be4623e7d67c749191d51eae25c9d05aa9c87348b53396e77319ca6c8b850a5e3a22ecb9d89eacb4b263159080fa938783f21487508599da9c22d2acf0a3bcc8bc4eaebf1e62af314ed3e28ef34ed0ecb30a943a8bd32c40a84f20a18eafd2e0fa3cd162a1e71528a9d94f239cabc164a324d0e0b2894f825d7a890ae28d0e591154f8cf0fce245ccb22eaf2cc841f44fc347e21c8b89f0968765dc4b2794d91712f41a5c8b85912f49af71e25e839da1c9887b91a7d420cf9ddc42774197c346792f22f638692f8f88b29413e53418498ecace14b66d9d984a3a5e8b8accbe3e5f4cf12386a7a759dc854ecd)
(packet 8 8 12 0x11f0938ead491a3ac519a4b91f143796283ed044ade67a3fccd07d4dcec959591ef3b4dc7c91b12a198a6413b67a9c2569f989f48f8af65a54659051e55ec529867cec67cbc8a8334a228cf65913b10e8b5a9a6627d06f3d8aac7d9e952aa5552321a4be2a2d663952584b1fe870f6812463cc879896546a14dce4105a7b3c4997a972764ec90a869ea58e94514179a0e51a9d5e21e79a847b8a50a743a243cd169b5096148c43d6d44ac35ba0cee1a137231e75720e2466f4d8f343b2c43d122cf0d475373b20e4390f448cd22a9b044b2e2a87a38cb1e76d91c144a822d4acb7d8839fc4a8b2a51261654a8730a866329))
(packet 8 7 11 0x8721a3cc79d1e92bf139668cd3c89b21d6abd252186439e4970874b90761cbd7a4c53714197c556a51d2f0972488729e991478ab0cf20957abcc25dea7514a618f522d0e5930ca57e9305922a3cd2e935f89725e875e82fd269b106af07534857a0d02875a91517e6145c28f298ac1c4a662838595e694d1e2a8761a7445d0e2943584ba94c6f31169f236930b2224b6458a57da1d7e21c439e715025a050e21d9a892764ec924564225f497d92324286d04c2a55a84286b4388729ef340c546683392c248c26b42a9586a7)))))))
(br 97
(br 101
(br 84
(br 145
(packet 6 6 8 0x12124f0d13e27a7aabe2e121458c93dabe0ec5232578579ad3e19c45adc688831ee42afa7893c84fe9d0fe4d91719d4624486c648cb44a788d48c8463e4e123630cf4f83cc516cf)
(br 135
(packet 7 6 11 0x27b41257291295063245d0568c54534b3a9f4794c1cac99a05097ebed7519ee41c5bd7c7bb460a13b1994850a7de73117235d070df4749894907a2aab7112ba2d0441d1731629310accb6634f2b22f26f98841cc63e8bcf5eef9)
(packet 8 7 12 0x1051177cb2482827e4e5bc16629d23211993d64b782c542048d8c8468459c64f5982b3ca088b8c8f7a185cad4c919f198e81db5de607f8a99e592dd072a6f7829bc7c8d723acf5a91d1f2428f74999c98ade0a2629d08d33b3e3245c64b5c5ba629d1196b840c64cecf2d86784c6571d19f1945d5c62850c84cf8199c326524853d82bdcdf5f046a8cce3987cc5c4eadc8b8ae9f0ce1c56a82b3d1622c3e4ca9f16e1ec9f18a74829f226d058a9fc829194588ba2ce24db3cb62e48a845b25aec512a8ca3ecf098ca61af737d2c359ae0f964b5d8a45c94a0b0703e5938d8bb155e474f93f83d59329253071927cc5c8ea428393d7c87f23a6f98c15ee83)))
(br 87
(packet 8 7 12 0x51c94c54418751026751c8c4f62a8382cc54a55557e4a61e2b2b745ca7967818819e4b32991907135253412cafc29e53e0e5994c3c22c5296481ba91790c6429f3529e5994881486332350c045091522b170ea2be792867215cb6c5e33234eb441f41568a832030f4e8274e6bf045a075f8090f4e8af8f739a0c7bc3d8b4d5288d24e234e6f70d1284e69d0911033ea74f639c3c284d6285ee4e89d42a0e0e1d45289f3cc0c1e6828293d0a13dc1e42c513d40c9113cd61a22949e8541921404d1206629a2793da7646c9122334688c99ed7c4360e68848b267a8311f6889545e7b0f7b890b248388ac3c91d8521a7a858af9)
(br 81
(packet 8 6 13 0x11f0f14a1ccad83c99e472945cb2bf1195a922f910f9485fc5e2a4c5171172fafe4647ca3a74b6a4e8b811e758b8dc2f68e4799d3b2312321e4e13b29a3c56323dc8b8751ee6f24d0ebd7ca844a88f87882b3c514a2c662e19e4ea3ccf234682c8f29d1228750867c8c43cce7909f8bd249189d1431533e4e0d7238bc657ed11158c837a2d7e22c948e494c9c3d51717918b52525e8bd93c8c43a0a4150a41493c8cf3153f927094d3e8e4c5af0f4988ba5301263050f91f28732a858a2fc948bf8ba141be3b052024f5f24a55f98c3deeb9)
(packet 8 8 11 0x2530f3441f487c1d6e107012fd4ac90b222e46246794f894c3c165eebf52848adc7ba95f222c0b2bf3c82cafdee243190a49746f3583dca526bf45c0542cd06b4891e33d2619e8f408c91ee0f2cf40891b3e42b90b90de1f9e423cb29135c05161ef0d0fe1e4ea1e412cb27f28c040fe45c0e02c90910f782964feb94d8791ae3f921297492890f35ca5ac96452d0748e02c94e90720b31034cc60a9308b82923123a997c8ba0b074ec6443e0a4843a8851847537cc5eef910e246cd2763216c8799c98a0e734084988ac651e7317e2fe1e6726283bdcb2204930a58b85143c9c0df551c926b945c0542b5))))
(br 149
(br 87
(packet 8 7 12 0x4853b2d0f98b91d41e423e48389ea989850935a082a9eebea766b24798f923626182b728e46a9d9b1929e23aa7ab85ba0ed108d50a742a5a21527b50a9d0a183191ff218fc14a0883d9527898064d970f71a2d4e7a4065216ef91f2a11f2a0b14538a7a0b460a0a6e1ec63d6be8f272505eb438bc3c79835a94939272c9ed4e0faa506b1ed4ea111749e8220a41f0f2790b159227b3f0ff93c1ca4a33156886714193b1443916514ab91979d3d1a2833593a8602bf)
(br 69
(packet 8 7 12 0x4748ea0eb514a0c28f20ebf5085250394c658229249e97570878aa0f035a9ac508b75f8416620de48c164280ae44050e0be8733a856a1aea52524c49542c3c0fcc215f98c1482ca57221c43c1482ca5426f54a4c0d6434f8a590721a84c92970f43821e2af341c948d764a947b37b141f5ae0fa4ac0d6e24c242d74158247603030f98988cbe4a49317c944438a4a44dec193a856a26c8d052869829ad8a47416f7916f714f65b314a9bc68a0c4a837c84ce0b26718294a0a1ccc2262f326305939bca59554c60b0f43a85529d)
(packet 8 10 14 0x2fc3ca844653f8a88ac653ab5082c54d6a589b1054a62a14f82c550790a84de4a44651a26c8710f4f50a758229c23d3ab5163153074e837c154e8314e2f811f0550a9d8224d6a4b16e538b916e49a8482a9d527b8799ca3919ab86ba3c87082b04ceab9ac439011aec1478b73d9bebe28f190ff8fd3455c873594547c569657d075f94109f182a08f38ca84772110e2854e5a843a8450ad47b4e86b1192d443a84d69d0ea648338cc245e64151e55eb64b095379ed42a760d2c5c94213e6735afe4e35c66adc66c1c58d4f1717e3e5414c60a41c83c15520a7b1c5d9a3b31e3340dd4eb7af9ee1e73)))
(br 77
(br 165
(packet 8 7 13 0x334978a7a84cec116a750955b8b71ae1fea15bc56ae2849e21c465922dd1a2332323231a3542c133a74142a5206b508797a46c13581a315abbfd230b54794dabc5c648b719d828d4e91548c548f59791f1767a2c346ae1ff2110e48cff53cc6aa2061e572a99c97e29c4eaa43d53d538f554b05921f25c8bd60c54ac972818c12657b015a9fc3e4ea22ed14e8a711598a745090d285f2142371525099e3275a38b53448a8a7c54cea1079678d10a17f9228b4ee1e7213ac109e09eb78ca84182a14ead5ae0d78fcbc50a062f48d53c8c17a5926646336da294bfa2c5e02a30b9808c15090d45d6a0f70114268882be49e9d20ac10f882c7c2d65f0d060d256e25f017ac5f16f7)
(br 145
(packet 8 8 13 0x6499ca7c0419ea64053ab70f566a5e25a6719f072de9e304488a12a49e9db3a2c3a9154e810375509d4608815090380a756e27e7b132f52028d53a8c5f91e454ce2e42e61a4be3ec953880a3e2e7f2622525666347b3bdc838a91529d968cd13a671824ea03077a88ac042844f478ce33ecf1725ab71015f8d146858e028d7aa9d462cf3d0acc1deb317b8a11475ba0e79028ccf55a39ac5ba0e2dd0720e14755a399e029d81dec202a183854a74ce2028f19c15946dbe9a29a793a91f142854eadc4688d152f533a9d4647cbf060aa5eac90b5478f523d923d603173f898d053d2631d2633913966c05ef5b)
(br 95
(packet 7 6 11 0x23b538191d263052b21fe628cc55720672c91741159a0a0f0380ad40b2678a882bdc3d879c850a48a9d7222e85454276328e88c9648a99cf233c9d455225d14eb76891940e02a31310f355079a08a320e8b8c8f749a86024047f22d92cd)
(br 65
(packet 6 8 8 0x592026716a1ec9e99c25e2d532d1312dd0a52531c5c145a95222a674e99e8b12f8683cc56023de5a1831722ef36490d404868c1aab24688d153c16d67f)
(packet 8 8 13 0x8ca2e25b17a99139f93123b554668f7f19e2b2cf97d9c8f8a721aa9608c11f2808339827f8aad68244c33ca78988729e3ea38c8cf19f5705be5eaf310cf43aa7671467bc7e0b6b09d1ff21608c1292988acc5602b5a090328ef72623e62e23ec181a765a2f2d122a3fe424554219e8aaa5a3490b714ea37f9ef31828f933c4bd0ea31054ea2b038ce2c7b90d24ca0aaaa10a951c66ca1ee8987bc35528ad04252a94557225f21455430513a44d4719a48cf28cf79690720e6b24213c678aa4c339ae35c4f35a76060f71f22c8aa0222b011ee75508f74987f64d04a491daa85c9fe624c526146a73de3e22cf750c146786713aa10f82868f1320b1f51c66d60f3aca7a7f474404fe81c84335f2434a18a91d8087f40d93410a4a768e3244e9eea12a75b54cb44a68e19e51e53074595553c3e6274751c67366f)))))
(br 69
(br 173
(packet 8 7 12 0x20f4112993c64a0bfc689178c890a730514f90868c8626c9466ca23b611bc4647b6487c995ae0c989b4519c0a1467850d85ae25ed745cb635c8d172474f932bdcdea996d7c3262e45dea0f7afd0c60cbd0e1b44eb256e32427592851fe2332f93829603198ba851e1eb17050994a55488bc0582c90fa4b4a132ad5af4b2324a60e3dc64b1424e8b9ac4ad860225483a85ef81578c527af745c5a9421ad5307968519426719b070ae8ba5e47445ece50c04bef77ac8c508a1908935190520b1515f2320f5568833a745b91993b444b546b98e92716f570f751bd43588ba8c3362f079190749abc37abe24f079785d41e2e1177b89d33bd646a180843a8436a749187b43abd92bf)
(br 165
(br 53
(packet 8 6 12 0x3e4b3a745f8f335e33150304668fab9cc232a14e90380ad42fe2ef720a4847ac0494cc54a0d14892d4f4d1aba748bbddf20f9ab953130b70f537b5eaf1910e93c05822943ce4e594c3c5e9223257aba862b930a122ef5b087ab267a2fc5a8f750a9662324f71a28c8c97bcb4518874e9eea17c843c0c5b8b56bc4c11ed7abc64938b56bc058215268a744792724f4943a8460cb96bc0e2a430a3c56324f48bd5486d1e5a13a673dc47947177a833e5e0723)
(packet 7 7 11 0x416466719a4544fb3d6a4b546bf25e3d62e2e59e34468a8487b5c508c97ac5d1e28c67946b93257f430ce0cf5f5189d7f89528c45e5b9317898bfd7e1f2c522e7aa751f1313d2b8571e6a9202b56b9ee0663d49e284aea90a996adc1fdae5b894cc5ee8d16a5b9ee152f91525aa947a8f56bb062f3dc98f722e86cb4274ce23e2e4bdeef59186bbd48cad59e83))
(br 181
(br 95
(packet 6 7 9 0xf70f7a18a386887bdcf73f0b90ce7fa4ea1378c52750b312322429f5cb3c87821e4eaf68887ca6024854941480aca86ca63307)
(packet 8 7 13 0x12150b04f907caa58a226f930542126a15ad044e57249c87898a4a276510e0cf1535974f768c146b867d9d0e1428735c1430543a7626094c0e02c11a224d7219c1e6978ee8e8750c54d71923a908951ea8390735a868212950c1e323e4b90c17aa8424d92525033d50750d044e5723147ca62b9898a183c142853a35cd61266b04be2a874e86088abce4e8735a847719c39bc898c968a321058acf51913d0f964a15a227a9d8cc4eae454d120b3d28294901ac9472b2d78ac6434682456331381d7c286023d51d0f962c4d92344b713a2862a19b21aac1e0a253071136ba74cf8ca0c809075b543688938c894a8424d4319105548216830557b46ca5548e89fa76b3192728cc4e060ce28dae7bc75eb0f))
(br 65
(packet 7 7 10 0xa9152710d717d52d11136889d839414644ea3692a116a275422945099eb54293d1430710a1af212fb443584f182d16ba749794ac554cb40cec152897bdc9789d79b5d52f51235b8b3c8e0e41c7ac5cd641c7ca7a6b7b8b3cf4f719268add8aaf)
(br 53
(packet 8 9 11 0x96cbc4be334722ea39159797c44eca2165a2843051e6521868a32a322a3e62619313689158cd943fcc1b086b97c7bbe50b2d2dd7c09f93a862a4647b8f796d7c51a4cca091315532d101978914668ea1839bc8ca0a7f9191ff498a92f25e7fd8c45eaa406334783afc9e95f17e64d860241c64b148c96328b4783a86ca3448bcf415321b18a1a3c1c6484fc1d52c527a476624f4a3cc552f7968c529b0111e4bcce83d1c5062e1ef411722be834742d9deb23)
(packet 8 8 12 0xacca60e47d1c2a4a1a395e10b4713b6747c8c13e8e53c8a8cf472f94f0be33d1cf64bc8b890d6652344a126d1ca3a2b4f218b3c8d17b0846946d12e49192f48e7ec942afca38f58b883d9c508f5aa8c525e8f42d1e4620f058784ea848521d1716a57c1d7e3b25e4be7e41c8ccbcde879154fd7e1f2c51155499235e42345f2456336505cd8642475199f919146b9988305ae3b0d16b8ff60a1e5f54cb6bf13))))))
(br 61
(br 173
(packet 8 6 13 0x23aa38fadc4760af7047d471d508f723f1d829131fe8d272f764a9c2dd1e274a113a3d4a160b254e518ff3dc7fb24b74b1ee1015b80cf5f8e9e6a153a8e3229c2851f5b91d7bd7e0a0a950adc8f2be57e0a47de6a7649bc5384688fbd592a73f93d1a250d7c2a5a31f23a47d0764a9dee1054abdc9686889cbdd425f8fadc234a1339ee13a7ba863aa7518346a62654e23c94c1eb20fc8fa3cf2c90a74c8853dc7b96e6b1198ea9cb2a157c8c29cfe405ee246994fc91adc404488912ca84cf27093c8e02f7518f32da590a78eb4414eff89839d0529282acc8e0e0469659a93a9e32c92be7990791c055ebf)
(br 165
(packet 8 7 12 0x28592b7050c8e0223f2364a9c4054a508a512364a9c91a85eecd0a15b8898a15bbdd062f435a34a1192414c93f8d148c468af3187a748fa5298939131c5c3e46f753aa4284675b85d04150d1cb73dc5b8f75099d061927f4790f047cbd30a761e1eb0f33a0c9ea320d68f061aca65eac910654839c9d2a19c4a4b68a984338e7275ea854ec11154b5133390511a14750c557e672dcd63d431a8444da28d0d1468690d71950a7447d2a247192470111935bcc898a7dbe2b0f50b054ea3)
(packet 8 8 13 0x23b131ee4f48ca16723dd39afc143260a161b2a8d1d13128673051fe439f2c98981f2f78fb244c4f78e817552af64c4ebea714247407d7a6b51992454539ef1f16e0cea751c644e8f719d525b93916f19518555431d126c953e1e0a6f1a28f8a72151d10b1f6489d2848a99aa78c905466728314e4149fd048ec05ee44ca722651eca67202f751851e330702859aa764d946891d8c9746890557d9283bdd5ebf0f55094e304f72bc868a18cd9453bd44630443a749310e5b84eaa44d4c2c15396c554276ce858cabd064e53122a98c744654e98820d5f19057d0632a1346caf9898f72bc8694768d94f5a19311f25666247672d11398ec663f0f)))
(br 53
(br 165
(br 96
(packet 7 7 11 0xff11a464b516a9d4794ebd2024387121c8cc053e0274ea3c3fc6625a9c875ea84284ce232f36b8b514248e02674787996c648c92853a2e489a84b66743c0c5a96e2342ca84ce10391a3c5ab5e020633a87a9478c9d51e464633ea854ea312986a264f52f48c98c163ef71a214f0d2930122ad15e84069b2322af9093be60a4c6473d0ff4fb463e47dea7f)
(packet 8 6 13 0x51c044f546206b5142a380c8c338b5478d120268c7cff1511e2d45aa3e0629468aa452ad4fe142525a27cb148192750c05462944157227c8bb258a2847a9b54ea90d18b9052fe2a48e064642a4b74917a40848c062a513e542285eaa333dd419ce6438a522e2fe8f2351cb427b158089940d7e21c2050f275088d14743a8443c0c4f60a1f290cf4d1649fd52122bf0bf489d491b444e5a23cc3cc9d478c8204b2672dc478815b840964cf2328a8425479a863268be5469d20a4a43d55b8b90d94b243d62e4be3f015284063f2f1a28bade46113ab99c5a8b52d82da5489a2e83abaddf2f7))
(packet 8 8 13 0x4b4539fc8c95393a8c1a31f5b94e18a53aa444ecb15338de272b70b98e9bc50a5a8287caa4508a16096d928723a09d8f8cd6096d92a77b93d16e1025bc65461158ca056a27aa710e2a4cef96496d5f5f25e4048cad57a16c47d924f60a1eac983bdd4e2424690564cbc66a7a8f3f860af458d4247e03170f52e63a23e7aa36027f25a4648c9d43469b018fadc8f86d3451a1ee204ce4330447468a44866096d42a75188c90724254ecf172590723c2ad964e1678c9d49105b97c7e8514e3debe1eb018b8855ba5419ca28151a844e98a07f07508fe27a1fc1d4e2bf3d20e66d651ec957c8c4384cad4fe19266a9dee17b2322af32524b6427985148ae448d324986d489e6d122e22f4122b19a483fc5deb0151824727839238a9274563ad123222ea59e9233391709d8ba1e0ec91eeaf8b3c1ca38b89191c055ebf))
(packet 8 7 11 0x5096a89a7c23450d6ccea312a19ca921f6f508f34f83a89d40a841525d13a8150a1d462313a0fa67518a10feb51420c533a4547750bd05948a8d429d8a88ba8c44d3eb967afc918d14685948832a347f548c97b8d10d22ca8482aa482848e1ed1469926d08d51b3d3a4649ea321fc9e9f5eac914668919232953e8b916f0f16f87a8d0ea160a9c4653a1529d11f5ba9d820ae0f2b56ba7c19291cf47ea73f8cf2266750c48da32f1177c89ec7d824f465e7b1f91addee83)))))))
(br 101
(br 84
(br 124
(packet 8 7 13 0x10d141878f7504b0c8592c528a09f9eb140c9b0cf58b4545abc52e2e1ee5048bd8676c986917112b787845b3c44a941863f598cb5c7b8b1d0512504147615ad8e1a10f479af4112e5e9054856e938cb34868a2c16324a52222e2dc9387cf4aa9058ca86e248c2866e514f391c545191628c79a2d2667c66c226e9335c3cd266bd6491923b0849adc1bc379958a9f828c535d9f4f12d9e86bb3e333b90ae4828f31729f29ab7b184156f79105b1a1e79d654d96839ade3641443e9af354d3b087c6d9a5d60b29498b910512a8b5ca340c2b98c89b4665a55636972d59e23e51e1e6728e0ba9f83a8424e1e46c8b4fa5c21f3b4ba9487b5d8a14787c14448ea9dad48296acf11a20a87905b1a54878cf48ae4de2571b2bf0f44addef31)
(br 148
(br 55
(packet 7 6 14 0x12f5720a3eec28cb3c7b9128cadc86a2a4659f171726780a14899a39e0cf74714a12a670fb7b97d72cf498b38c5afc75234b88cb3446e3331039a2c29bed9e57c96d4c87a2deeb95bd3c8d9470f591a8ccf58867c652d02e9c66305126a15ca6c43d8a46464b15e63ec3f9317bd1d26232cd5b8afc8453d2a59deefb4659ed7)
(br 48
(packet 7 6 10 0x9dd1c326eb2713a9703d64f755892ef316208ca5a5d3d88b08b6b9e54a975cb3c1ef61242790f77d87b9c61e3de6ea114f9d919232cfb09e6975c87ba0c7a9e43d4f2255067f58a4c3dd424b4fb1eea1b083dd42b998895079a5a249bae41cd1643e36cd19e28f1566b5e32b7)
(packet 8 6 12 0x87a46af1129711d4bb3c4352e578836badc43d1e48d0f578a54b88ca959e4513a4b88cac497798d71ef3b1610f738ced729767867d7d614c4b09946b8794ba242e68e4b9af190ce3dc9887167ae4fe276cf4b898bddae5349835cf24b8f7031627ba0ca59ee122b94b94d6efb04664eb14795e3384ea343264eb12b91951c5c95c58abc972ce324b92b8c54b8b91628f172c557c8cf62949192152ae452ac59e43d5f07bd1df65f02e62b477d9311475cc1e1e7f137082d1cce245eefb5cb3c57ec27992d01ae43229e4cab938a5d2616241c7dac50619ed732c349da622c632951f61f7312c632891129088d48ae56e8b)))
(br 144
(br 145
(packet 7 5 11 0x13d24f0d0418f6d157a7415ef38689515ed1ae81075557b4413775988af336ab1914d98a4e4c5e62dc5bc648cc9e770d2c87b7aac46484edeb5f4b897378414ca8b45c14d5e2e5053fc1c155289adea974fb144b88ea5d2a2d4954880fe5346a7c23b4f0f31529a5c23b15a788d29e6f4a8c52b3153ca2d722e53125d36cf)
(packet 8 7 13 0x25a57d6f4d2633b1362fa95a1819526b95ab3c47d2e0b983cde8e2e41bd72474a4ae62a2349b9899c2e4ce26cfe20d5f0729298ced3e474cd0c24549726e47d2f5949ae56e47457e9e0de5906f4bb163a1948d00962dac994c2794fae59f051052d4fe0de33e6e7f498832e53e2e458cc458a94a585c99e0a49ca3b5e3315082cde4ecf45893ac55e12733829a6132c149d9e572232b98aa4c0d732a2c328566cb3b8cdd572cf2752ef30f34ba0e0af41b44f52823152e315618a99f378e89f33c12219a2d3f4b052a549633d4697938a4a7a8318a414adc645353ec5c6a5e7717))
(br 140
(packet 8 7 13 0x3346691d8b9e6564a58a9c76b26791d843363a2e60a47505409232c71d3ceb331159918a38b6d1c5cbceb30598851d6ecd081b357b230756bbce831512d0a3338674bdd63a1729782828ccf1d0895cc16620a0add9a51d595cc162a9316e35c6bade9607b57d65179e8af82a744756a4153627611e658bd848ea8dae07145bccd11e771071b8cf41be6215979a5e6e950e24693d13ed13c84a94f51df6d112a4551b3145c1572cf131307611ee4628e45e46832f88ba8c5b8a2c749eac33b8f89320e6217d3b43c8792d1e6706f348f52dc1e86e5b9a50616e6929e6f4a8fb106a08bb1d28a45d3ba08f33d6625944a2d4a08922e91a3cb6790ae8b81ba0d3e2256e8b668a313e33c91a7c4762e6f1b89f4f4cf2ba2c3799222ca33d51e674d88b23ca284b38c14459178388f16e3ccae8b91b24458cd5667a25a0d5eb1)
(br 104
(packet 7 6 11 0x9b8c913b7113ef596c5c8a8cf09f9ec7c4993f155cc148e81fe6e1925d47ac5364148bbdc8291d565061b592b157d04878b72c4a31e6a699f598e85c95f4d14643e8b158b833d169113758a6c8b80f759259e63e1e59eb90f60c93ad6562af91ce4498cf5b828f232fd55ea27c9bad5361ec3d9b44760ab524613e87c167a44a357331)
(packet 8 7 12 0x5bbdc4592e25cb57bb3c678cd9bc5414628d7b470937bcee9f0f10f33516f304888b4f90f37a5d8a2344b936165166f67c8c4f96e2be91a7c4ad2f1d2189f09f44c7430b145b88dac8b6c1cb7a3c551620ecf16a4b8de23e8d67cf4459264f50a1453d46c5423ecf4b85d254de174970534f92e6f87b1430915288850de5d8ea24ce20e43e7a2349712a6744a4c43e7a0df1d44addef0523a828b115ea1a6845d5ec53d64608b94ab19dc34798978b87b45cd706f8ba969a14a57c5c8ba4f3d9184fa2f3b83b1682c9))))))
(br 90
(br 104
(packet 8 7 11 0x5bc6c338f7a3c1458c8c45425a250e49847b3c79a1c934e867c5cf74bc9c4d52e20c8f89d39a5e760d60d6c97ba5c1acb19ec8d6eaf040c052e24479a2c7ba059e1ac1931f455129b28c48919116739d8f74ee2e53467a2de6974393120a1050f99df33720aa3122232c923f059d84ee328b79a5d26b90bf39881a6858a3e4617e574b8bf0bd8a9fc4d85cc54fe670e6a69059da5d260752c5364555e5f0ea2fd269712654ce648cbf4145fd4d36895b8bf20a7d01952e9390a459f1d)
(br 128
(packet 8 7 13 0x2f4a0c5498cec4c51225d319d825e828ca257ab7087a8d7215e7328e32524399bcb243d3b4591d52d4927b190f78e8739dd0512465530f7a0aa71d096484f7219414650f3b4b94b1559e8c91431943a5e0e4e42e50e22e4f4b0f28ed062b1723e5289d13a4ed0e66a052e2fc9c8d7466b29d0fe2829b6b82fcae732967f4e893049a45427f338565634157964a783f26a87c39210892e6c2b6d663214966ab221e1c44a5e8210f2708d3790f87a5a2e2af309b2bcce22e814b85f88d2055e671f8939fc51d36af0b94689b136af58a2c6692e25c8c92e8b57a04ae1fc2f5466741c518b90cd409d466af52f4f0fe22ea1339473cd174587f24419cb2b12622c4ce895ea6cde22e25c4592f199da942252ecd0ce26289112cd5e83aa448ba9f3d45a6c506763351a2442d87d2bac420e76819eabd6f23)
(br 92
(packet 7 6 9 0x7f0a1828fb1211ca5de6931171350e2848710e4bced26f70de35c46c84e247479c854acf1ee23d9e27648be4679058acc44566e4c5153cd7e4759f21499643cc7990e734b94625c10f194852ef34989b890d2444cc60a93243177b8448612773d48848677192428b799216ba5d9e81)
(packet 8 8 15 0xd2bd1ae4150e8120a3cc3349abda0c54829058e8cd2770598866c162a9322a35c7212e8709b4496d4150ebd0b744926593488396d91abcd740a748e826c48d365b966627d0339a428d060d4673f8f2594da867226c518a157a042855e17c7995e1a0ae93a86428b16e17b473ce2a0cd57a0e0e2bc798f28b5293110693c5d1d19e52bcce229433af5123f22e0835ba054a29483a055f0f16e2049d9e5215293108b2b8a333a3c1e60645add3641c45ea72312791a2af35796632b11176b891c9cd7a08295ee10ea558cec49c9e1a25c8927426d5e26d122425952ac632c9087449ee4355e10e146750259d53691b1c359a26ca104dd74fa04d5bbdd43791364990e21ca99cc2724d5ea5d6e2571b2765bc3dee67a2662f9))))
(br 87
(br 104
(packet 8 8 10 0x979dae415e8eb11199ea745c9475888c8388752b9e52f3d4ed64465064148c9058f9cd2e13a731053268af920a12e8b1510164945404404aac93a841a0449caac94ea5e2e87041d1d42048cfa9735ae602246a311742a0c0f27d42b244a879106810fa35b262e1c48ca543a9e646974e9050fa8c8c993c1c45e1e5ca33152320b3374654249c338f685649392b24f673452b3193cc8d629f13d8b8a164842a5e0215ba095ba294982bdcea06b2e60b070b982906465431507da29362b33d41819cfa85276164f69b6488ca6d5350c8d62b7)
(br 69
(br 88
(packet 7 6 11 0xe2c917ea1129878a12bf2108549ca67922f5b648798ca9426e2e2de0a45e1e5f82de0b470a193a8ef38cc5420e0a09f82ae68e07b42c3e760539bae62f0702f9e53e0a6b3a7c6e24e215724043ccf452bd49b3eb245c92715632a12b890c640a27d64a1f3d21e09b2bc0c8564ae56f23)
(packet 8 7 13 0x284094b35425791ae40d6c94b89ed7c2826b64a5e2e122c912eb95bbdc439053d8b711740a8440c14244f62853f239083c8b94ba042057221c90a7e0ea17c8b712f171420712aa04a14b8a152d3490a8a0818b9ac719e87129be48b893a46820a67b12e13d22b727a5b90c8d92c504b92121d426b8c85184bbdd6f178790f23a06b5b90c438873594e76972be8791716b35d7e4212181a940d62faf86b28843b14a61f4ae973cd35920337174f2b36719b478392e7b19a336ce59c6e1d428972509ad2e9f07d5c9422845c9ac3e8815ccf4f2234a38d6a16695c2e58a6682152eb935ade4701))
(br 62
(packet 8 7 12 0xd29b50ce421a5fd04b3290f650879285622528bcdc41c81338c50f2b14fc1425d8a122bf13ea158c8e42b92be9b8f6274e6504da1ea62d044e98b2110e10dee814b83de8349062a5e8279102508a13dce44752e18b3d9d826eaa9d50c869a2c4a3a2f211219b858a9683298384f5633909f20e7ad6563410b9589076292786a7b2191b24438b92853e27a4f49ed0676870a164addee1034113e8285ccf5932162be4277074181e67b1706d43bcd2e10627d2e79a085c88740a5c3cd36be41c529e49e92b19a5312ba2c553f17878b11920d6975c9ec3c823e4eb16487f469640f721648addbc3d6df5527b6d9c8cd19a324eab712ef3aca0414e9e53ca7de6424f490ac44860679648f5127aacf6724f4b111ab93247989d9b4fe79aca7e4701)
(packet 7 7 9 0x2750e27e1e16e5927e470110e13e978088713e4150e9762ae49089d106915b862a9480a74b210e4890ac51069d4fb24439076485ba6c873c9531194fa8d06b118a106798784ea1d7e28a95315f22032328a83093afe832958827e030f09143afc8084394d8a975c8c512780a7423e46b1107589014e88f20d223145c88362a052eb70f54b8a0bd54591a7d9245))))
(br 81
(br 92
(packet 8 7 11 0x28536bd232a78a14d88b136a19bac4808879315eb144091b5ec069e9714a0793386d371722a4dcf9508f749c62912914052e8722a43df243c3e542f71f32d948164bf3106f2fe630f21c08b8c9854221f153c8f93799e0a93067448bd5752e1a3152c693cc60a2f444afcf90bd989f23449c9445f98498a2490949689e62b05a3832c147f0512f8fe79087cc4a7c069a1e57a262890f2b18299cb392117a2f52290b145ec069e404809e64e979185158a9735c5fa462c4b3ac323c3c9e2e9f)
(packet 8 8 12 0x24c294a18b929252a54988ba94226468ba453f011ea0b25f488919e403b9199c3e97d9e914f91d49b44454de1311fe4645d9a6f22e8711d4568e4a493c562e22e1a52e6f91a4602335f207991a7417cf2910a148a4c4e6464e63a45dea1cc810918a9a536cf1f22762e8768af43d481479191ba9e4648ea84284b24e663474d929033d1647198b8a514a674982fc8c1227ac8cf26745d3e1172f99c8ca630567879284cf23317106273191428b66c150eb1))
(br 102
(br 88
(packet 8 7 10 0x2dc9b13691c648a9012324fc9e462b3230b791c670e119449e48d917464f29f8796c418893ca2e20b2916d0e4a494a0cfb263055bbdc13eb982891ae49193748cfb3950820ca198a4dee2244d9072b27d4fc8c41e1e26e4641def293c9fc06f234f830964895b92709f93c648c84c5029f37ae60a0f3191195ba2443915464f2937d8931e64995428f292ba2e2247b24e4de8e226465779a3c498b226de687089113279c85f0d4839f5721e4154f2598ca7d428b)
(br 92
(packet 8 7 10 0x41e027937c8c2451e0e622c53919e66f98a243f9057ba4c20a7d4b88cd8446637314491d0a4d1d17050594591b2122e3c90f2467f46a462a2b3230b78b83fce55991e1c45d234bc6c14e2e2363257c4651297127c38fe8d91a2e029f105a392991923123aa8975ec644392e45afc4f81ed163790e467f80845d2e877b86b9ee731027f242798e28b252459ec4a4de0615ed1cfe4a5051f6f345c541e53e2026520a9f3e90546441656f345a5d26a1)
(packet 7 7 10 0x25cd67927c1ccd6590b2890b227d261293ca2e8712e45c973ca7c94843974399be2e57e468b80a844a9191194c52f1b4481ae6f4ba260246c918f26f12e931233f8499cc2335f37a5e362931741def0150af48789149821f63a0cf41862b19087bdc8b418a54687bce4914bcc5121cc249ee971022325939848e9afb45a942c82d9e458e469b3a9294985926c8744a4602b7)))
(packet 6 7 8 0x19241d429322e839a2bd09b5f84da1c45cf282b3d0643c50c744e5430520243e0e286633b49ac494887ca662284c90c97dc063ab7))))))
(br 91
(br 125
(br 81
(br 145
(packet 7 7 12 0x1192632d23e232a6c7d4a25a2896c59cd71f5cd8c9c90544a022c481c054a46d9a262f706f4886f42d8cb3c0c9c96fa6882dec4486e6bb1c7d725f14e10a6b8085c8476cf1906b80a626914eb9c0af4b393b2d2d901119a2af42eb5d80d349cd9c2bb4d80a329cd8e3e2df0109da3d148c87946430e79a6d66deb3c76069b)
(packet 8 8 10 0x9cae42e6c71f058ae45cd5663131825c49f5c93110360d56271923e534bcc548fce458e3f316891f23f318cc749885f5969e05918e9ea11824351252e33036bca4a4a324c49535c80a6e524a468c748c919948854b63b310b12853b15499491496894998c54a7a631918fa78c7a6c53e2b4998ca4a7a0627662344689738f4b489c0e9b1d3dd1c808b14043e972853186323af714249a3e24c24e82875499d12404cd29f1d4b88eac48e9492273944b448e88dd269e23b8114f8dd251fadc069a1ac6ba9e37080b353619dae3323259d4f808cd6b98d832f))
(br 69
(br 157
(packet 8 7 11 0x2bf312ce2c59360a631927227267ad8c11a260e1464880d6539c2842e06cf5b8ccbc9895b4c69e3061a2e498b5c5c9671af5f64e06c18cca40b6b18c96316d9cd3e9a252b9272d10855285aa1464b35123dd2f010b94995f2836744c66b644cb1d1c2c59a2e40bd12a9328cf2256b5f0bebdeba17297bad3e631d20a5663258d5510d989598cdb4948cd8cd8706233615d6fe14a336b21f089549192754a30ac9668debe25298c344a70a4f6ba85a790d193294e44b9418ec04a3ac2ba8cd2a6c615363acc66cf23)
(packet 7 7 10 0x44c3e973192b69c8cf8ccbc5cca48c88ca14172a949ca68e464809a26319268c4cad99e0cf68d3d5b42a4e5f49091cc4cf6891333c899845c92b4da5d8223241663470936791d126d7adcbc2769f2354cb49788999f2f23b23b38296c1475aecf0c111c8e8e147172c1476331308caa6b2534cf8eb5ebf03))
(br 73
(packet 8 8 12 0xbf471a32f2331d0b18cb3466961524b544889b459e1532913b5cc7662f70a96788eb344a6b251e3b8723a9d8a8b12771d879011a2cf10f2c2acc768e04ecbceebf317b96c14331808a112f68844c04d18ea44979ee0f4be9b5a88ec6c32a325649cae4d7227052731d68b3c8991f8e90594c545bd5f6b91d6888ec6c225ef755ccc5526711b688d1548896689d9142fa047b94f4ee3a2633b1ee5f8faa57297)
(br 65
(packet 7 6 11 0x46425582d712a33ca9202cd3cc745484dc74a91012c6eacd3c89b12ad760dbc60a3b0f1018e9821236489160a9c2471f80a6d9af7048e62d113b91c05ee254898c2f70956b94d89c0d822950329c918d198bdd526712d8c87bc8e622c47bc0496b463a2c4a554847d2b010b3c7d2af76682563eb112980a244093b31542a51198f881112bd4db358297)
(packet 8 7 11 0x25e1e646631879192361d620598cac49e54c9d101b7c8c5096211568a32634493d6a0f3010fb192742267b2467d8c93b8081ee0b132333b1199da26634499d830311360898a024e98d0a47d6712f6099e6309d4288fcc41837fa6a8f0166c8cb6276b9226d127bdc4e9676091d3046091d4ed9c4640468a3480b048e8cf4663e13b2da9881202879d96c8ca3a4051d8f89147460c0676690d18e868c752230434a349d07bd7460d649248cb7cec12a54ce8980af4a6345150898e88ea26022449d89591c059b5d203290b1225224dd3b2de5769f2329f2f80b04c697)))))
(br 129
(br 77
(br 78
(packet 6 7 8 0x90a5437a720ff31b0692a123a5151a4a6961f42857f1da991d9186741cc1a5c556ce46b07239dc643263a5153b2b31d8ca6e147590a151d349ecee4701)
(br 88
(packet 8 7 15 0x3eb248684d2d929464166465b3e9e421a16e763f3c8b9828b90f2434628964a2c7f9294e4a3d960a475478c87d0f206cb2474ce23aa1318dc4b9424f21a4b88099ca68de3e5b91a8c2470d6493732602476320ea891192024d44c341f880a4422a24de07e66944188de0c4ae1147e893a964344d20c51255c0f4af2f2c91d1ff151f9f51645412c63136833f09e05bacc8d21149211ad749d9157f8d12028c9f63a3f11d2268ed05124640c9b6c4d1da0a32899f941838432765b0de2193e46593cad483886cfd0764947829218c846507b3cec68a33534b9154a4a9bfe6e172c959c94d4c9e937a6939828570573ad34b213e537b2320a1b090d729ecee46af1292964a6a6c98689dc8e024a5130c98691e4341f9656a27b233ecee32c1)
(packet 7 6 12 0x13b4dc1e5423360f192ab2f159a0a331d0909651a0ca79489534663a0c957d853d9dc8c82a7214260c8e321e4a0ad4b0ae44e4476f341509390ea226633ea3b415ab4435e8248e32116d794b062a13b9fdb515474ba8cd0973ea1eda8ec653701ccfb6f26e1f6df3fc594d8e822d9b614f6772380a240e73f648414f2d10c93191568a0d5e2033f41c476024bcff2831d68c556a93)))
(packet 8 8 12 0x23ad129a1a2af82c4c478f633410da2af08ca3ad15792c3452da690d23ab59f96d073b27e4668e19c87a8e506be7b8982be7ea3d144fe8a61949572322528ce2e0b3f2422bd074719a2e33f184f75f8e83db453f7fcac439193e9196b92d7f82335f89832e1dfe4a44483ec4da30519a18347898cd94a3b19b5a0cf6a319a7f81ce7f1912f674791927f3b296ff037ac45aa76328f13a0b94f8cec141ed6bf8996b2be18d1f1316ba2ca435e7e1ae6fa3830d346b9715ccfebf1d2422728f58bfe5626ed72766b8a368b3c35c6911525abda202bcca79acc84526772960b14316d652c82dad2f89862a244f55ed124222847abda3199d99ab115f8e852c7487a322263ad7b58b0aab570cd1b8af5f1932f1922bc4654ab14b8cd29431abe47679dc05068b))
(br 81
(br 141
(packet 8 8 14 0x8c9193465e4b23b3729cb5a3a53e5e7fafc5f9552332fa79192fc535f30fb5849afc1428fc3df243c5cafe3a7bafc4c4f62e4a494d4c80c5e1e2324ac051d23a283218bcdc4a81a32d8ed7c475a323509ec35e2e58d019195f07d5acdc33d1d96c8da24bd238c96cbe4745ec8c8c95f48eca8fc3d4e0b26f2428e8688d15ec771e7b23a97ac65b5fd6c12ed196a32172ff5f83e4faff17ecd2bc2c43ca4d2eb9aa9191eec1344b51a224d72bfb19192332f17e26f49a2c5c10ab96695f2380868a8468afc2ab2117f315c9a32d8e84062f376b9ac8c87ca847f92d68e436f16acd2d88930e97c648ecb52e4c5411a25393b552aa2a73196c74122cd2c8aae04276aa915ec057e1131d2423e682101a2dac9086bc568363a4c5e6e25ca719e4e8bc14355909219e92d98d8c565a229f2d98c744a69a1433757c06469b)
(packet 8 8 11 0x1ff4b2965f88bd2c415a283258d72e445eab4b22e4b9686b02fb598d5e214466cb6b04f4489162da2bf49a2cb38bfad89cc168e33caf47ed620cbf08be1e96637fa6cb88a7af857a0e8e23e8905caf6d6a78788a92d5cafc57cbd68c3c20da2286ce4e89d96c663a4c55547cc582be33652334911957898b461e24d7f8bb5d1c5e443e3e19d733117a57853c3e3ef919a1f53b190fd7e0a20a8329a262b9afafdfe7b))
(packet 6 8 11 0xbf1424ed0645d7e45e5a28ef9a5bdc2c5822782749f17968a71920d3311442732f273319ea25a2b52750a8b16222a0bf477ca4c8c9059eac43eaf))))
(br 95
(br 125
(br 73
(packet 7 8 10 0x4bd3f067a1d16518476a64769f2f122988f34650166a1d2f87115233135184f0b627c4d162f6731e61e73f669fcae2628a9fc97a2c3f92f45b350f470f650d0e5052923a596335b97c9c3991d4a4d1678cf2534308ec069a44d2798a8e8ef7)
(packet 8 7 12 0x4b94ea114eb910150880a1d2ecd0f61475cd25194a45ca071d678a713e53b3c67a1c3063249d1980868b3e3a639791933451d295ccb4585190cf6793c0e468b25e2972f0a65b431b3e5e16d6f79a5f0e3cc7994ec1232cd2520bd91a5e331db39312cf237b80fd3e730c1678bd9194c438202734f99e462532d227493fcbc8a88aa859af3a3a6c40468c54b95e880c75ee2e44bc0481b065e30a3dd2d8e896cc47bc069b472523de623de038f1ee13b1d12948b04988a748ae40fe8e81c04e66f0ac97d011eeb95e90181a7e462244ea9611950972bd8acc44f96711db3af60297172042885508bcf6b939931172bd4da9de6a3))
(br 121
(br 77
(packet 8 7 14 0x4bc648da42ff23225d4e0de6725c9fc0e02b90fe1eb572aea714e29dea7f398b51ec464b97aa545291714f0d7a8892e542634b8135c59accf011194e93d58bd4a083189f33d5e42ff81b042f8566f723a382e50a7b3054e48e2e3247ad044867b231628a84cbd64719b3828210358d9e47219ebd46085922ab13ac64fa10191a9c28e91132c1539410f2b958bd455c48d927590bfe1a1622ba647f92e13a8d8b98d42af0ff1a23f8182849d2623de2e327326227444965420feaf0fa3fc5c568e30444ae4529131d0a518d0a2ceaf203418a89e2e3fc0a18bd6e02631a2cf4b81ed3237c842bc6f4c9127553a8c9b87f4384ca845052950a2449a46b98a89709990b059e505234dc3fa1c2835731a5c9b87f439bc3d5821d55e58cb1cdc60d570e50448d2248d72505131b0eaafb6c5e02cd)
(br 61
(packet 8 7 11 0x3982c93e6112e0e63b53ae66225dfea111b08787d2cc215753c6ce629d1b1378da1c8dbfd2ef5061808b94a8509cc7f438a119e183217fa652ecd12d989fe52c91891986365f3fe6e33c67bfd2e46c4a967ad8a10ceb91d9cc8d8a48b25243396642a160bfd4ea322a2c4ce2c50e8688710a6714fab9231ff57ad98d4246497192c5121ab9814647fc8572b13e886d7cafd3c1dd5c8e8a19084bae582484a2c662b2b12343e521731d19250d72359084b8c1b69f4a48b2a18cd6d4eaf)
(packet 8 7 12 0x8711dab88ca955ea72028b83fcea3f1129353a8c6288bb155e11d539cc62abd272b1ea242b57f868a62ff23228b179eabe5622aaf11557a1c9b8b926f217f87d57a5c40541438ff4dd570431a3417fa6f5b10e9b94d2f1b4980df17adc6d465b09e8eaf560852c04c1668296af31474ff0ff9b91dabc0e5621c4f10e539cc464b9398ff1fe5049f3feae9bc6d9a9749859d2e9f091bd54f4f22a30ea790bfc29c7e3d44bd9e5e8bd6c304498c11f897c3a854e27c979b8ff1a206e5e9be03638bc6d466b)))
(br 129
(packet 7 7 12 0x3fc4ddfe27cd6974ac3389ac54ff15717241d0f01979410ce4bd2e67c85fe6320f23a59132832724e8990d58893d550d80a1c43cfc13321aac1c4642e50e21dea2869193c86aacf2820c9aaa92c1282b1146cf90bfed68b0abb06328e91345433c1c44d536495522b6d80a1c83a4e5e4548ad04a694d6488749c85fe10151cdc3d6024fc1e469b)
(packet 8 8 13 0x15f05182a110a8a88d5088512286b35934102e69a67d568e0a1838b1455828b0aac1d0a8aabdfe2b7412b62969d83a846699e524c983d562f2120e58853b35821ea8b22eaf08b6693a5884f54ecd60d54fa15f050b122a8745cbc57c5d431923a1ee3dd275719a45c168e063ab844c55828b7fcc44c68e1bc638b8cf1ee56e2e634d89f0c18b9177f98c28eb928e6d29243cc643c98d1cb68953a4d1629d1d131b58988c167dae0b470c5c5542292c153bfcf608510b012f96b53d272f0d14db3c6789b98bfc898734b826dea6f918937f8a4a3acf050ae6aa1735598bff0ea709f17c67a6c26c98d6e023d53e22a9b3799e473711d678b1d7c909791be020d685b1cde46f71a24843dcaac8e42911231ea91d5536242f519b49b1c04de1557ac85011fe19b87346c7494fc5e36a3))))
(br 103
(br 125
(br 96
(packet 7 7 11 0x4bb5e3689cbc8a9592c44bb36364b4a68adbceb31f828cd41451e5a8b14f51de628ef354e0a3352d8da6e4731083978b9b38830834daf54e2f40f62d97b3bb3a5de60b94599e8e4ecac9592b2975ecbdaf1911514e834d92d798a709621a795294e8b0a59691b465475ea6daf29)
(br 104
(packet 7 6 11 0x226b104bc6491c7d3622a45526d708ea4cf3396289da5c4a90e919234fa2c465150bb59439234ba6c4ee32565390e31997832c548fa2b310ca19e8f19828650fe458ce4ecf2d713782a5e3a935caa48983cb5cfe46458c752e246b922a850f722a875c88aa1dae97458a3cbc8c94798c14f708b969374bc741d4fe20cce7bc4d26b5)
(packet 8 7 13 0x31498c14126d7ac91b29e2f47ba4e37711ef614893b33422b4f8287ba267615d44bdc47d13055a91523620b498ad3c46de63de3a8966a4c2d676b082c4a625a9d94d0a9723a4b6362eb598aa4e9e8b23625b051e6874588f46dee23c8dc8c8d9ef1d0654592ef366a6e62b911219c389268b53821e3608a40a3c20512976ba4c978cd13a4112f6ba052e9b5e845a7cf304ed16877987909744cce19c49a5cf221d16a906baa481a2e3acd38d8447d3b1aecd4b97f33421d5266d1d2d45cc57213f538cca9e8e81a2c4be9623e0626c41b357a23ecd103a7c749497556de61069b17525bcec33bb3a5d6319)))
(br 121
(br 90
(packet 8 6 10 0x14f190485ae97689238682f582978ca0c6b88a94756632d74188c9a2d72ce24256632d16ba5c03babae632939d96c8c88cae64229c9768868912d71aea751c6c08390b5e1a21a5862af91438a9152994326e539ec857229493043a5c16c4bced029329ae43c887548972a49dc0d02087b2a06b990825e770360b5e320b225c6ba0e07211fe4dc9bd25af1b2864de731d043a5c8f5c8549e413c43a5e7669027a8d07036bc65a28b)
(br 130
(packet 7 7 11 0x1fe8312e6688caf64e4c460c85fe0b39cd195ca5c182d14bbfeb67b091548254c551c0d821a29ea330358849a7cc103b8189b965a1c9c14e937b49aa5728b0898f9625c8c122d4e48c7f8174b6a9336631f060a266212e32b10669e43d8730f9409bc9a1026f2db063eb91a23e460c663e09d398c144d64276cf2398af52e9b)
(packet 8 7 14 0xd1116116a5869a221a14e36d744822daf2111622c41d5e770d1ae5ec6d2a2f45666289102564accc512d1252026c85535745c3536c10950a64db357211731081a2ccea326d821828313b4196c0a586ced821677adec556cf3b29a2c8fade46c4844f61acd60d6e6e47c2e67694a630db3a6d2f2304bb453629c9b14a22dea2747a9e53683588484b624cf605b4994d16b914a2375914f1f4d89893a9b5e8225024b1ec14d267928a515f2137579dc6cb395f49d6716b9ba4ca68b5ca5d5207d6ba8c5e8d739a6c6b89b29458a9d1619c30a6ef52ce4d83e99d16d751a0c4bc528973b24e04a9cd027b0fa8b9da9dea14d72121295033b0a34196c54840a9cba21cb68b6b9594bcf925e4be3e5b262bd28a2265ef52de4c4b092fb68fb0dab80f64b8f934254ca39af45490e5896ecf3b4da5d8319)))
(packet 8 7 12 0x4642553e4bdaec10d123a9b98826da2bd1364f8ff1fe756bb065a3342d65b97b5e3297045d25a225a3fe628cb5d1235d4eb50164deb91a237aa45eb060a35c1f3314483ebe5a34b1524491f14b60cf45ea6df251ca3d241494c57a83a3be5a30522e45c2976b8bbd5821af1b5a88ba5410e593d88f27266964b6a71173788d07b2ca0c7a9b5ec65471304baa60a1af210d18ec667605563313a389eb164f05097628871fe974187fa5cb3b4447d196096ad72dd2d46242d725290ae41ff5535c6bcee42c11a25c83b3052f231a25564213958bfc27d2eb9a5c1409ed0cca48e0eb99087fa47390d74b8d741c85a2b5059e462c63a97478b3c8c55d2f1d0acad6c194b5c7619aa38a36bb0491852a5e76b141c651703)))
(br 121
(br 81
(packet 8 7 12 0x12621cf99b8d17db1424eb624c46cd6978c88ca8429d0e29d4245450c6527497dae498921163a4c5c4bc6c4a50e45e8e485ff375089d2927d0d61f5312da241125b43843a6e8ea116b0894fd2cd6284874da5c0dcbe2588b10e9d10e12e4b40a9d3607e19c97819acb6a2ea38b7a92754deb25ba5a0e3245418aa58da332d7db0452c5394950b04b9909590fb43d1c10f4711f2da062a10f47059a3d940b2813ed653a2054ec18c8811029711a40887206b29d096097174390347d028968883089688835793522c9908aa0512cd50d24566925666f1f09f418a7a1d474d91909f25d8315a5c0e02b5)
(br 77
(packet 8 8 13 0x8b9174192ec92327d92a46c44bed9abd0a124217424aae6f4ba765a274f511225ea72252e4b10166a342766e5786f25c378869752f4153cf59213b210276af9345825c870e6f13d81cdc9e93d4e95e2a443a7457a9f26830aba9e82274a705b9ed5e5e1429d2250e978c896cbc96a7a6694f97c6c59c33aa44ea5e5f190a5a484ba257b157db045045054f0d6489d94164cf44ea86422740c75b3592143a5c5252e3ee7a234f25651743a25a21933b08b53d24b7a074703ea5d4e27607592761bc31a5d4e165594ee4ca085267a2bd175960c5632242a092f8ca5ca08aca266e2252f9522a58e5e8d09dc6d2e276acb06322b2972b315a09419bcf456497c645668f15a49199dbee02b5)
(packet 8 9 13 0xa909760c645651960ad46288a9857a16d56602c123266c556b4b08cad582304fe464b525a2d4a58cb052e2d45a9212771960c0c68a32345192aaf6966b0c18a89aaf41ad3a8ab052efb02f2325b22a66cacfb54a4c439f64647db14cd5c857e771912ef510e5c96c448a58088762a858234413b32c84afc66070113d0c12e4874b4660650c556a8b1f61f6b907a6b4b88fb0430697211f60c6b50ea2327dcbcc6c135a5d063e4498877dae404b57e430d6485d25c2b8573590ec97a87a92c7da7c107192593f212548750b04a58a5c858234452e43154284b90c1a51960c848750ad516a72564ac964f864b16be1f2c9498a70b945895b2419a7d6483ec85195ca2ebe934b84b1923f8c9629212db3d8ba2d06af)))
(br 125
(packet 8 7 11 0x1ee8f29c8089697ca15ca8c7b8ce1ee8f53cec7b915399464042a57a3dc8b5aa3c2e526a32f880a62f7a987f1477ba3e769f0aca6d5211e7baa410e2d92d2fa2c8ca8572a30bacc6322e5ef3b49ca4142a545880c648c91b2773f448acc6cacc652ebd4d901232d10d1a494ac511934692464d196ae5462d45192ed10bdc08a7d26370112da7a262fb01868acaf632c14f85293f68aa41597bc04a94490d4652ebd14640468aa44051932a8d1213b80c35194bae5272f)
(packet 8 8 12 0x14f969158c844d24a782958b21adcb46091f26d131943cbc5a8a4d8d825ac28363a4ad66e1eb014a47aa1e1f171319685358b2d4bbfc5c91230517688a10f953ae44b65e2936b16b50d2e2ec18c94145c439175acc75f096830a49496096d0e305ff4b5aa1f13242554838c8578fd922029fabe76146c54044ad3b1fb25154f847b04518af9591915ecd9da4e5250447d6a648b58ace41fd6a338c117221d82a113ab551c85ff03)))))))))
(br 122
(br 105
(br 144
(br 84
(br 98
(packet 8 6 12 0x3e44f5f257c4e6d729adb0c46d4e3e53f3b129a3959197559788b1221ad2e459bc4a55e7b91c1c56ebe9d9399484395b50d7d2d97837a9c2c35f8e82f9452937a5c9f91c340f35b3d93bb195d41e8e0f697123bc9d44ba663aff13e5655a3fd23869310bf558e89f29283c8ca63dc9f84ff176937dac8693e49d273b24e1ec939bd2e83c8c474d62bb1d3dbfeb63fc9f086ce6767fa1d8228c874ec918de8b02652365358378ed169315a06f2fa5d264fb2e5f05)
(br 83
(packet 8 6 12 0x3049d84fdae8ef91867b824ef36089b61d56470708d618abce423b579cbcd47c58b3bcc4753979a04979f24bc66be6729309d60987230a38ad79cac8e09d9cbcc2748d37b0c61a9656d39c5c8cd621aa92f47c49895a0d87319f897a4cf91172318e29e938e92b18691d559a6b94c14a5a3a24f5b2ab4b2373f978c141c83ace26eaef30c12dcbed60db2f20ef3026a7e5e79b041ae5ec34089fb0c5543586b3ad6e5e56c4bc96c779a5c79826d8f5597c1d260b9799ac6093e8b0a5b0d1a1226b0c12685ca5c6d13f2a9b409be470d)
(packet 8 7 11 0x4bcff1599fc1425e56526ce49d2f12f5cbe6aa12765d54a394f3cd4765cb60e59c4ecc35b15597c9ca494f18e61daeab0786ca44f8c3948b4b0ca3cbc56c8e0e1363dd7c31cf73b16b61ca456d3fafcbe1a0756086f276875c96b61e2c26d0e14f518f69526d864fc97c1d26c782bdc24c7b4c8419ac799ec1ee465b30891a5c1ae463ce0eaf658870ea6f1fea127c798368d50e9b608284ae12a6b15a7b83abc20e3f30897835a2c7ba3c1d424f53687618a509e26ce21ad1ac3043438f6569bc4987fa5d0e11a43897499ad421fe7b568aabcc3d92705659858e9d)))
(br 96
(br 102
(packet 7 6 10 0x4d97d4ac8c1c887246a34aae445923319474ec0fb5579d64fea113221d3621a974a88720a20a8186bcc41e7a915c942cf0fa07b20c9c0df3f2c8ff50a1d469d035c14ea122244da8f9d59e06f4a9d43a9fc3f8da83618117553ac9c8da561b5364ad173f4389d28432be43a8989fc9a89a653ea7)
(br 75
(packet 7 6 11 0x254f30117d918a0a9c538b3d2cdf2383cf41d60a244aaa658b2d0a79d8f329e4633c4aa7c2e52a0574d8458559dde4968153bcc9a1bc9f0b940ce58b0d11640434b3c35936f35381ac4d9bc0f4d66379c1d4a9d)
(packet 8 7 12 0x9f116a714e1e53f0d048d4e7d4c95448867244f61ac25882bccd69153831a64868ff3ccfa7b519050fa7545d7410e8b10e2570767a6d722fc7ca7430d0620d36041a6ef30745b3d4a4147fa1c4158e3fd2f43a743788b41b3c828874ebccaca4701518406477d1015089b22ca34ed645958e102c751845946f386c644390713b79c35024f440c3516b9538a52d628e9d979ac9586f3da7c405fe798cf1e66b246799f4f6a30674ac960eb4b21c2cf233a90795bccd6a7105a387c9735d12a3cc8c9f48cd554e9d3aa2e4e13d67a6c628693a90e9e82049acf25ec58681650e9b18f190ea22d9e0beff1559ad750ea10c518b55638c5556bb054ea8c136c7408a17c889913aaa0aa33483aa8421d4269123aaa267daea7a244978812460b6b86a9e723d)))
(br 92
(br 102
(packet 7 7 11 0x2aaf91e6206b63cc911230d94a5c9e8ac9f29198eba11bac9f22528d4bbcca3bfc28d162b8469ad2f23aac043f8869ed2e25c488914998486a0e8b50886a1c03d26a061a9712212da39fcea3ce1a4a543074db3c4c9051fc8d31822eb72f0d6f94990d0d6f941d0e12f31a443aa2d9ea7)
(br 54
(packet 8 6 13 0x18a7114e3d8f7264fe15c678cf48cdef714aa745826f5544d32f91e6a54398422d4a57483b3d3615d8099c1fdf287519552275d0f391c354e2bc40456a64fe2027f4591c4595c8090757a1c47c9645913ae92310e45bce1aa73096b226cf226f914e29d8b0727d2c3dd160d69921d5e0d7233dc265fe7b1bc86a1d4611a28d0e5b10e6b0d66790e8b53c9c9789db15fe4eccf0c52f8a79da443da82136cf1ee52ad07bb2a521ad4ef3868aac740459aa66aa1e64de47593cd760297)
(br 72
(packet 8 6 11 0x33c5192a33d166f094d6cb233d2a7b0ad1d8941d4c53d9f22b59f5d0ae28df22fc3fa4c51a1cbe41c838ae9b67849e52931f2a319e33e0e9b3788b0811ad2c46be41172f8288b52e0ecf538f43d853d043da84ea0ea930f386a9c7ca8c7a0d6af0f91f3411e90d829050f502a70cf498f6438874aa84ba504cf2647b8f34160e20a9367a04149ed5a610d60d65d074de132ff20e934ac29d1a3c9230a73b3f92c19e711d8c5299ec7c87b0de872e91a6b3184165a202a746c7cc514e17d8a4ec5f30c350297)
(packet 8 7 11 0xa32522859e8b11da383ce0e9308bb5b3e4e1429315a7f2a8c5113acb3eba4f04db0cfe15a8b27a62d2e0e5052923ac552895a4c83862c75428b0539c80c6725310d27bcd0e4f60e9b678f42954629479c350e434a514a1bdee14b0d43a8c2ba6f7bab516504528a167c7429497b3e3a26f5d79c3526611024767a48e020cf94ab435c06ce14c6b24901314be5044a5421ed9f0d1029d8f3404498f5431d10d2593b31ab4c215d7bc348684dc359ef3143012b51697))))
(br 124
(packet 7 6 12 0x13e414fa20b2f43a744c84da7696184899059ca7483b354ec30f353830a74f3508a5a5426a6b4c89d0d74b4a80d65d4389aa1cf69d509858615d919859605e4c32d4aa744e94e99669051fe83cf4184c34ea858aaf)
(packet 8 7 13 0x25e91acb0d25219a30bcc91ca448d9a3cc66a4c379172394a9d7e0d62cca4839fe4e4794a646c5579231a4458c51a4f64e502792c225d2729568ad15e2bcad3d8b0abe0e7915e4c48ed557e6d11a20b5d3689d13b07082c8eba52d866d5392320e9520ea78839ae46bf2aa1fc6b91b2d5e0f60f25660a7b3fb155a6106b9189f5692303cced22ad628bec8c9db147f90791d2c2fa45d86469dcd41d4da32e6248cd6f35fa5d322b4c523b2924649c5fa5e3a11b4e6b65648dd7462ce4f7232b30711618a634c93e97569e429d8a21c17d2643a2d7e48c91ce58646420f799a9a44e441d865d798c31ee475920e30e4729308948f2c50439acc23fd16bf4ba744ee7217f47057bceab23ac8b5907bcafc2bc4eb0cbf6994b354301)))))
(br 96
(br 128
(packet 8 7 12 0xcd29c3d1b0cd95b0c5167621429e76cd19b2b28f2787a369f10f538acc7c4589d08f53ce6570f6192b4ecb4d1c6693b1e6b31f2563364a29c47d1e730f4fc149d8bd51e322b2a32aa29cc2e1cdf392ab3d09ed76af3b8dbcc4d4ba9ee3e13f4d272cd8dbfc2fc5e91656c6b26a8dbfcc612d273da5d423341fd9a232cd13166df42da3d2abd4f87fa5ca686b9cbdcb089fadc9d461874b11f3b0619ae9620a630da9f9d99d4e0df0709fb7a7ea70f61bd7a971462f60e4fc29ca392a638b13e52cde8f82bdd3723)
(br 140
(packet 8 7 13 0x1272fa545e89ad5de70d2eb05097a5de6898a325ea10a3a290544b349cc364ecf0cf20c419553a9274fcbc5f68a2a5130513e11e9f2d93b8dc3d9a49c97a76276f387879c8d05276a4dd6ca4d1864bd0f43846df23ce475516d43ac735b496527682d56ea10f43a54979027d12f9ae36726121e5d5e610f66cd71a24ea4dd592504b3cd49dc1493cbe728986a9c13f45a38419274fd55399797d145556fa8714527d4ecd8293b0cd01659b5947a7e8b6b0a554853d1d594a939518875fbce1e9d)
(br 152
(packet 8 8 11 0xaf93da6c344f88b0bf63ced3a2fc52a82a362843a771b22d4f0f13b4f89729ea77993d49d9229c53bcd1b165678b3c9de68b1ee5e9e62929167879a74b7b3c7e9b839070c62a5e6a759c564f79d9877b87c8c628a32369d09d8da657e25c8b2df2d43696ff13a4c9392734526d122969d0da49d3a62a644f9277992787a2413a62dae4e49d7b91ce54623c448871129b47bdc0be7b1c9234da744f847b1cd20c7408df0f43b155224ac32733b27627b679cc8c3ccd610d34b3c48a7c92a1d172723e47cb62a56b9589f1e68745c3d4f05)
(packet 8 8 13 0x9d8cd87a9c8687b1e6a32e489a1a436d2a193854a6b6910749e7a59d595e68b0512e51cb446c41de72396a6c44d1b92843d0ea3043aa61f5996a853a0bb69147410aead29f898f327e3629a49e7a42da61f351167984f5e64392721d3f6987c358a46c4fa4f1314d4f427e264ee7a85b4841d868dde59b0f13db485487d64da6272513a0ba851c67aa092b256cd085b4cf61f051e69d9692768f93844d0a66d26370d53be40fac51429d8994d59c1f58a293694ec4d4e05ad9f354eed31343e4a2bb67167ad8b2d9e4f3d045dae5ea3c4c4952b47895a3d3a5353d62861b1ca6a7ac527630e568f53c3e0a14e2833b30def1f155978a31eea63fc14f059799e8b19e7bb5a772712fa6881628f3181277796489da049f17930a1eab2f53c6e1b39))))
(br 128
(br 102
(packet 8 7 11 0x1694142f53e61c7c2b4f60a73b1729b4789d8b94da3e3e58c45b0c3796356f1e9b83c8c4c63e32c5143253f059dd6c11eb9a2be6322e45ece4988add4d5d06b29d73559cc1498a522f4aaca42bd7b3db4c1e47270f615a4fb2e8e20f2b61853c7e7651c9ecec9daab1908f61cadf227c83abc2989f3dcec2755e28cde2b7274fb2e470f0498f29f1728713e136bf0afdecf6af2bc8e6e0ad9ed5f238386d0ff081284f72324abc1029b4ede64e5fe0a1aa9ae46bd06b4a5224491947d5a3fcaf93d3feae6b5c9bd2e2627ccec27e556be9b37c8d4f1b)
(br 156
(packet 8 7 13 0x48c3cc65c8ece3160a9e8593151aaf20a2aa8191827b2340a5d1ab908dbfeb647c0513c9eecf5d32c4590249c9710247bdcf6c591ab498851d3f3113b28e8f93be61e54d3d8d89f1d43593e0eb27519844d93b23d3ef711e4f63682a5e46bd27659e1e2be0a9e86f5e8bd0579ed8a5e8f71ef5924e5d5ee7b17a43d875d50c8c5e863a9c95a8450a7b75043a8d435d878a10a750d6636f91e8ff1869f13ebd017c7b43af60b3118632c992f53e1968f27c57578c353c8cae97a30cc70f6af10e518f6bd8785e98f598dbe4c226abd26aff11b6287b0c2995ecec568f713305628af1ec478d6991bd7b234ba74919677c8a118a97236f90a7518910fa35a659723578f720a2ab0532b5f91cf41ee79a0a8146d357285)
(packet 6 7 8 0xc30493e986af17e12ebf498f97f986a10f332c9756a242827cc3c94c6d0a2531b4b8988b97cc3c79c1e4e91)))
(br 152
(packet 8 7 13 0x9ca74968b3ce53af312966c3430d4e5651d878f32f60aa910f4153a1ac25a8c2353982a4d4e12351c3c21e1e4f5059ca740ae9a5430d5187fab31b27b0f4390d82aa58a09fa547aa905190ea94584154f6b95c3d8633d391421271e9bd22087256c350c3c23cc787c16729d21e33c874889d4fb34416ea51e8a0c2a14e843c3c50851c3eab45123aa90f50ce58aa95ebe47b882ce447b354e0c74ab0c2087b10e7126c94a85869311d8283699e761ac86c15e64a50f61a9c3287a2be6f43c83c8dee23c47cb60a4f426836c15270f0a7368d23cc36a9caa1ac38a2cdf0d43b1552c9)
(br 160
(packet 7 8 11 0x97d75051ee4be272905362686b15f248c89b241ff13a6a1af9578a6a3447cc53d9054bc741d5ef0d5c91343444e3a14e2e52f5b86b248697af948ce4a384ba6c0d64350ec530abd927c91d3e4358f75090f10e4dc4c26e461371327c1d720e25096330b155ec942cb48792321e892263de1b295c89192e2dab487a4cf712944a1e4fcadcbd2386a9d9243489816d1f2b87a9df2cd)
(br 176
(packet 7 7 12 0x11daf91db4c35231e610761bdc26d222465a14e29c8391e6f4da459acf898f72932d043a55863354f130c25a5221ee498f73da859a24420f2f3dcc2a996c35932914b798cf52e2618ac9192cd2d73986be419f23aa8cf3265219f2f9c89fc7ccf968adcbc5294227df29d1293d8c796b3e2719)
(packet 8 7 13 0x4bd13a6aa41d4614b8ad66c34898cf43672435e629b5b2b68db3496897cb587132ce4b6b625d2d30821d86f766c3593291292768a43cad955a69555ec4c1860b75b538f72a24ca5a3c3147a7b308ff30c30b150b0d9c886aa430e0e9d96be49a8cf9789aa259a26af30c233eab2f968cd3e49c9869d28e31e5acf898f311d5499aa787c64869fe4348ec1489ad85254f059180cda4a6e8f0714b678b3b3e8f1315b9cc3456c4db360e41e261e626e5f2d2b73986b26522a4cd26a969843097a9d1723354e4b496b34bd448bd4ed245565e44d0d57882a757b391724b60e8692541d13a38b3c4d0d9cca5f291)))))))
(br 102
(br 97
(br 144
(packet 8 7 13 0x4f89f42a9c4d8875688b4e84eab460ce54ea90fe5384f93a4bd32a7608638af1d54e4b13a8390731d5a15f5553985520a757b041d42bcf661538829853aa98ca0c48d0725424627f6515f5582a0c82a754a34bf0f611957a0d4e22cc1678ff2530710e10e5b07b469bd52f3057c53dacba0925dacc16321443d86f1eca26104392328c15071f8f68d54a0c1bc8b1ecc248c4150e3db3e32ad4e845b0445c21eb26145a34af891c16321eeb29d2be25f558c8c118283c16b26318e0b27b5787b458af91ca602a1)
(br 135
(packet 8 7 11 0x8946429d2b14e7b6492b08357864abe56a77cd041476b858a713f53aa40f6a927a464c2a74ea0df212aa912b8387b7ba9d9331057a0cb6274f614341abca38593103cc2c9f2d88751a2416c85a8d0e9d5091309aa3cc623c972b42c92a462848f95822ce42dcc40b6838cbe6d67b53b045195d3e517a195d564f90a75e8af41c8c285ee2858229d557cdacf615a578a3a1e2f43105378f93050e45e86a385883ab441d1ea710750a16c70c96088f7ca0eaf9580f27d56a259701)
(packet 8 9 12 0x8903da4d432912364923a08c9112871619bc8c18f3556842e6aadb0b3d421e495a3c42d92572d64ae168760c648f8c9465824a60e23ccb2161ecaf370a114329458cb57c1e470113e48e720a191ce60a25ec14141ee1a919370df0b8392341ec3291298987b4fc4bd4ec186d0424e520d72917594a0e2527f85a555224707107919ed4f31648acc1415ea10c6a70a9b055b509ac9b82c7c5f85fd6c29d134b64c5c9c89b8f8b6a2c17cf22b5169b83837d9c29e96add7c22cafbdab7073dc8e02f7)))
(br 101
(packet 8 7 13 0x15f0b044a5e36071aaa653a1bc554c22366194a4d8f3120a1075789363c148387b63a349787b9183ceaa712360a974ec848d89baaa9726e21c48a5d7b3125a0972258ea998c3e16f9096a452e4860a23696ca494d86161618592d83a45eeb91218283f8c29d0f9828971234f9e4faad4492925c27d1f0f21ead0f248c4ba4cad94afd222bc37a2e9f27226c9fae8555028b22f0f136f737c144791b22d3e2324095591a2d5e8d0a39485195f233585789f938af8bc8eaabf04f9aca624d164848bc3c8f1174f9acde975cc040af6bd549b8792bdaf039182f6d32346448e4a8c9e61e21e28f297bcc4578a4c850307027cfe2a55f2183c8c2475db4889a083dc8e3221c9307f2bc9723949e427e0e233472830f3c88713648e8e41ec721458b489b8bc0441e8f297b9be0ab1)
(br 95
(br 121
(packet 7 7 9 0x126af1266146c4b93f67c8433c27636a34c8a128c3d93625d46991329d90b048d812f3f49a843fa533185b244d929858ab8c13da84245834903dabcc32913baea7a22e6f27e61aaae64211b312632324228cc998cdc1ad2e11b5722ea3146c7379314a42858f5930d563701)
(packet 8 6 12 0x87c5d829d093488526ab237fa1ea729a0975ea9b559789b4de4655523948b91826f8bc046787b5c8cf09f45c5c318f687a9d8213e86c849484fc5e43550c153b2537130935684dac2a701366f3dcfd26a16484992964a1ea121ec18c843d4621f5912b199fb041fcca4d88b07b63cec8ba7e9b53b2662263250f6a315e58d2e184a718e6f5193112e4fd8e4712950aaa2ab599f92998d3d271b80c2c6789b24c519843de4683809190cbd9e87aaa2d7228c51c642328745b3d0f60891ca491bdc4395e936489f24c07f83cbc839ef234d863cbc63a8e166f20e2ab0797887858484eb072cef791a2e0303))
(br 99
(packet 8 7 12 0x1625085082c6ab7d43a5e03191f2ff0f97f99e1f2cf4dc4c326524be02838a32c59f030b11628904a5933154a544fd928293b4652e1eed746c80a627b87a9c548879ba1e5a52ea149858a02ad10f7ca348c8a70a754cc48cac422633018da5cc08cf43e321bc1ae369710e8980a85463dc8091a46c43c05422bc2bcfa7b64cdc326024688751a5d370b042d26a910d49ac5922bc037cc5270b64aa52a242f92830f0974a5625044887d4ec85f22b32180c140fa970613ca028f3d880c6d16c956890ca424c6b9082257a9325243a8e6f01126c910794a1e5788933d462a4cf499845191b5e89309c9ad3b21549bc205218095e26f1b12b12b34d96532158a2d42f3)
(br 103
(packet 8 9 12 0x2c24e947031e6f9047a6d039484da0679ca5421364b90b40c81bcd432904fa2e0719b082469f45c0c26d2e48c4dc167e41c9711a408811030d4dc1427cc24144150f8794a8516f390ae44348584dc1c35e06a33cd43231e6136f7c0c165221b2911622c5193f4c8ff45bcd4323116146610b21c572554b2ca5428b79c164223c9b0d7818d744e42a38cac4509238c81fcf645a84459232c45cc1642977985ca5d0702049ab945c151320a17aa144e72f74d8a714e1af038ca0c4ca0a85a5c8c8799ee7235e060f61ec799032ca2cd29d90a8546c1)
(packet 8 8 11 0x21e7f821f4d2da2443e2e7fb050ea1044a1e32919014b5fe48cff58a5c4c5921ee538792313191b04b79573796f2ae6f4b846dbc648874bdae6e54e471b4dc2c80a5216b4ee32933fe7e28c465370b608f71ee399bc4da8e470309b3f91b4b87d4a44bc856246c5663685cc521608f921a85851c8542c1968afcec1ac2be2e4ba5857a8458a5e36a30b18692181827c978daf4224fe4bac427f1b2993d234faaf80a6e462b4b10869e5122c583030f93a88d129469d60213f91a069b5890349abd92f3))))))
(br 96
(br 97
(br 135
(br 133
(packet 7 7 11 0x974f10e4145c89d50a1d464954e20a4b47d6423cb5a1eb23b1594e51e1055099c9ca3d172b28e15e3ca3cfe2542a6fe52ca9b3825a5d50995e6872d8a94c44c50a4b49fcc5525bc9e9e6725f4588722eb911e0ba5b43a846f51d0c9e8a7b496f3089ad2c1b54f314650a4b4acc6425487798538ccf713f4ea1ccf31548b7a3c43a0b6b0b62f5521fc47ad675579e67283)
(packet 8 8 13 0x9d09d89a9c4354e27444eaaa79cc7c4e64a207418fc1448e72536d621c79923b6a0c7c8f39aa0b6b4ea2c13a875184ea8c175462249d0f313a61b69754287238a90bd4aabd0610689e4c89a8d4e28c4314741c8c4166248eda9d45823d7a48e0b393cc9c93718ef98fd0caf9f3130af7b89897498bdd4e15f010a157bdcf212aa915f82a9d8e833dd2c9c8286a68722d3a09665cf633ce54e4c4a1d2e2e15e57ca6dae730114210f391ec33916a937a740868f9c857a3c5e96b3799c962722e90eaf3da9e0b2b))
(br 129
(packet 8 7 11 0x3cd131f4641ee96a54eb21179141bca2463979579135d368c75ece422c63a3e7221c27546c70875484eb1cb5bdd47393585ad0ea99583dd3e890a38ca729d4d9bc5288b10ea94a82522536c9043af50d8290d1e65866b2d8c9ee2db4b047439053d88ca426795b3c5664a5b427e95accb6330b3a913096bcd471f0f32f66aba8a5ab2f396c643e88528e1a23c19d0e0cec7479ac338b69f5ece5122729a91f217370f723ae9f4928670a333a3e465542db35a5ce632bd809234d4ab8633d95321063cd4d751879df42a66f82a4755288bd1752e9ae24231e6a6379a8eb31928e42eb22da2257b358c9592af5d2be1beb34f8283da5e6791ce53aa1)
(packet 7 7 12 0xcf29c679529d0a714e8386885152155239ec349466b539bd3b0512d3aa020ea43a8c8cce435a14a94ea84a39599c833a6ca38b3d76630b0f301918404a2a728280907919ac7b12398c2d922632320e9b0919cca953b2448e7a48c61ae9234c41eed325a5c04576b209b1366f051cdcde9daea1b6b908a127b6791ce60af7)))
(br 81
(br 95
(packet 7 6 12 0x7f8f6f3216f707b798579ee170f14e07b79a6442d23acc06ba08cd7c4ad75e67b3dc2766227b55808f727ebb173994f1e75f0faff22e1760262a7d2f1b1e63cdfe3fd010ff90863a7632f335891827642cf0ff46513aaa4e9fb599d161e7011013791979a75360639bde7190c737c061703)
(packet 8 10 12 0x24682ce455c3a93aa1909578c8ab94b4a9432101f4cf574190b16743d2d43197989720c4347d4b92317a29667abcd54319049cf6a1aa883121abd2d0b3784bf175721d17059cc0c33c4393590a84abad6286960fab1a0c6418a4ec8542ff097b38afb3d063fcd657c31bfd372381917063ae93743cff43a840b143c36321d64618c812c45897c8c890ac66327e47017987d2432d7fa5e36d70b5a3253e728381903089818970de2db014bc663687978819bc62a5c0359bd3b3981c15fe06f50c644a8875083ea5caca5a86d2e324c458c3417d2a21d0650a760b210afc654e14f19ad850a1c8345c3c137359bc87a6e8750856429e332f25d6c1af2f8c8d79b9ad2f1b7993923337163359bc43a3233c879b86b37a845e9e617a79c652d8da5c1e4f614c7e37825a84a18c525ca76f43c3e16c7))
(br 77
(packet 8 7 13 0xcf2741479b8a1050a3daecf9192b17f4782cc45664a17a4bd9ea19189bc944acdecf82ce616f70879b8872332f4b93125e4e67b0d2ba1635d9ec0490890da602a12764b519978b1246a79e858d244b643697f86f0bd8c85b6b72f9192cae86f91cf60297232918f79b92f26e96d6491a6f3d6496f55c379ee21eb3692ae5266f3d4bc2dae27c9d3242666222e976489bd36030b05721a4353210ea79dcf4fe2741795737895204ae15c556ba4c61b579da9ce6404328fa5b61a952628584ee433d86a052ef35fc6c929198593e163210b1648b12b2a9a1e330b085d9cde2a437a74379758ca42b1bfc8cce0df0b2772310e21d3aa147848d2ea512a2335954a249ea74232c93eac5e624a44b2417b574bc6413a8750a0ad1638919e6a69219ec041f455603491e63ec654a9d2328086743416e4219e767d79ac57f03)
(br 121
(br 69
(packet 7 7 10 0x50c8427643192328598aaf13a96a6e29d92404af25e8ca9d2f1b24635d0625e06b9354b19aba0d2ecf061508284c3599b919043cdcd62335780d652f4b886ac42961a96a5c2c52a1630d53c144054aa1908504869433962abc4352aa7127988a78cac61ec7)
(packet 8 7 13 0x86a9d6921b3b20e10e9d82cac10f193088cac496317191625b09a2af19588bd5092d9e464aba644caae157acc64b6d74f90b2166157814a8735c844395e75119ab8990c28125c30b1d62464b73b0c30b5fc0c538af4ec4c853cc6330b5fc3c9394b4ac9da0d2e29c106b4a9e765665b3125a5884bc354f1900a5a6ab2613fa1e6e10e8511942abcaeabe0770dab9cd4e1ad0d2ae436bea742c5567b014bc6d7e14a4044eaa4b14aa5c46c406362330d58a5cc2bf04ad6592276615f809dbfcd69782a743fd3b4bc364213b98d642952a2722fd067d9d95f19119aa94759e632787a9d8e7b))
(packet 6 8 10 0x10f47c2c918d741886ce4978b98292f91c844b49d509ae284f62e458a945896d1f194bb3c48e424e94309d90a859e4661e07d8cac59248497c2c122b1379074fc8e02bf)))))
(br 99
(br 144
(br 95
(packet 7 7 11 0x4054acb113a3829597471612276994c75273b2022c501408cb52865d6c8192927602a50a0ca5970749cbca388ec0ebe40e76206d12c692ff0185630d4988d1039d9fe18a744c5630d12d68825cf293509ccd62b4518839cd4ad11293e8972326186ac4f610e9d12621d3ad1206346d2206a515f0730ac596f3)
(br 130
(packet 8 7 11 0x6296293162ff0b5a0d62cf0ad2c50e1bd0720e25e76234f9a3aa526cb0f9418f95084e96748be433c962ca9d45a855a14297292286b72d2b6aa8df0d11a1ed5ea7037a8526254f60a1439ac4a9ee7215e1ad2e6165a75522b4568ff418a3a526150a745049383b2c9899e26f0714e97498a711622d4f497fc3562f30f202771a61acc1c4e89d56b3c5689bd6e0ef95084da744acd64dc1c2853a4e536f912624c8e2b47f8954991d1a2d69fa4c53ebeff41824e524ea54929f2a7379ed52c3)
(packet 7 8 10 0x1e63cc4ee536981862a8c48b2c51bfc4ebccdea909d5784595b61c1df221c83a4c3e5261fe799ad466f1474d8f94a52626c41cd68d4eb0d5233c809077c90d40c1166fb5c1e52c31274ea722c61af39ba84618a7548cb58865a5e0212b50b3cb28499355220c98a144b93b679e5630d09aa5d3b01798b2d1c19e61a853aad1860c35092e9d56c05f319)))
(br 150
(packet 8 7 12 0x11b87cc440d4a548c36796915a7910e3592637aa5121529319ea312e25d7e8b10b81b0d3aa1024c5185842d2ac37baa6623dc3dd0b54cc4ea1870304d942c381a4c142a9858a5458529e424e16a914b4120e54a8586f794841ecf030f725e2fa9a14ad44b2415944a841d451a25533185882aa53a4a456cbc5188545a844d88951cc636f914144844e9a9b15f4a4d6f764847b261e4e885a6c3991b4ba4c6293a46c8e824d236985c0e52a5035ca5221ee1643d1b42de6a35f84aa523e50f4eb0c82992275f24742454aa1103b687b24d22c994c2d5e12f4d42c8dbcd050f387a0a1477bcdc5a68e496b30f85cc4126c98591353507818978dca552d1)
(br 156
(packet 8 9 12 0x1a2c51e63dd86a10c910b539138da85f2af1474d632159859862f6630f7c83d91ac32bda243c42ed297085c3d7b310af30e1ed126a14b79da52e29682af66242d9f190a342c8b87be5429d1e685a0a2630b878af6883c86150a1a42d5a13af31974719642c89c6d42935ec3df210b3ac3592910897c89312642c79d7e32970a6a4c9ba8e36f9508f9b090b11d819034bb248ec3da247485aba8741421c498934390b51c3eb31b21e4ec9d9ecc364bde62a9)
(packet 8 8 14 0x414f90f78589bc2c9b90d79c6d924753b1463393b9f81ad3ccb4e94d56636f304b21c25a8c935080a6754a9b5930b87cc4aa9030419857a938287fcc52968879a16565298dafcacc3c87c16021e661a0214282986630f7c88595b79ab44044c61e8153be442e062c6acc2e36a12368286113f8ddeccb858bf106cf102255169779ac63242d1b20f030cf81c145252957834d240819651b6d49ca57ed110b50505b491b4169209383d5441cdead41653010a7cd4216a398af61ef92364155e29ca09057cabc3ce62b13e824d2ea72527cabd1ac948853593292c31910b2169326d9226f0b8cc6c17b0b0bd79ac63228c4ad8705105a391ba6bcc4990546905b2a9b0b98c3d5345))))
(br 123
(br 84
(packet 8 6 13 0x87192192939489b91c0c6884ba629364c2c1933126290a5e2e4dc37a9b3914d9b8d12942be0ec996ca41226b378399ae6f4783db2563318590711d94ae44e52f25b29869294b616c92630f129688a3c1e4298c1526cb12350891a0f2906d4c860e1613d3232cc27f286536110b27a22d8aa5ae842d073f0491450642d179e88b62a965b316490510f29b2385cc46ba0a18a6d648bec3ca6a165362e5660a3d10e45d062567a2168322e6b62b26622b2d70239fd2a35d065096910b529fcb4adab39b4d6c994cb48593164a1e52d0f2c658d4f0b91ce5a256c1372983969474f612d83ca66e20e7b91a8432c9fc74a713faf9ed2641c1eeb75f11d9fdacde2734991c1642c3)
(br 78
(packet 8 7 11 0x51c9199705083b2e8ebf08b11705818499649888167a0d9614f8ec0c8290549b2d7f2112181828ed6cf85894a43475f90328e26caed1e07211860f6a1578a719e28f255ea86173991815f41b0e47398781cd2944a344f64645e9235e52af1965661687afe5ad110e45c48c8d7e1372313e91afe0643cb597a3d8590f649e0eb149c159620a94cc494c1c918992bf233992381c84988a106b4be96a712f56cd656c674daf4a588d688adabcf27b91ce58701)
(packet 8 8 13 0x859ec51e0e9322ecb0d132497a6868b0e4632446c8d23390634d8a3c1d2651d9616945a44535233c9421170332d23611474594b1c4215326b14ac5285861c436a951765d059222e91ae44a8cb5c9e48ba473d0f2c527a12e64935322473d27ab94292331523490933095329a536f229b7f5d6c221707b69859225ca3c1c54e932348ca5a32d19632d038384bb2e2e202d111656cf6a1103a3a0b0761883a6cad95b83b0e4721098c3da22e65245c87b2e02246c510f61861c8d5ed11864169a142a791ae4658af12367af5a25ca46722831d0bf5061ed19690d10161c7422e975ccb44de5206b52c76be679418bafc22d9e15a525418ba5c2b562cf6591d1a33133d870527226c82d6e0218b4dd9e065244f62f5b8dc8e42a3)))
(br 84
(packet 8 8 12 0x1469323226ca5a4652c908ea859268847592d1a694b1929b28e4739096bfd2e91c849192312ac99485565b230af918971294b9e58ac903092a9d91c66c23245ec656224a792c458bcc20b4757846a3c1e66eaf2bc2da23cc3ce5f070419acf610da4c156249c13b55b0abe27c8b244de49d4f3da5d8b2390b2c49a460933da0ec99488904e99e73238c8a123a18a1ed432d94b2451433a764719b09050f38281b4f248cd6c564cb464907918d71aea38d749a46a10fe20e93b686b24cf6c996ca44759228c22cea1acf6af91ce5a229e17ba3ca66f071ae2bc19cd6234fe9d3dc8e42c3)
(packet 8 7 13 0x1292464aca3c8d87190f24657e3cc65c64c2b124648e52d1216838a5ca646415412170127e8390791ca57e911923159642c64b2d2219701192d1a690b2024e9929b11652c85cdcd6c31a2628a316da5a7a7980880d7d4b18a1e4f7674882b9e446823a64f29112e3cb453acb91ce44fe1642e4627f0b0c34ea863220e22ccba1a44184439e41b4ea24cc245a46536129a5ee53416490b29a2fd3b23504475861ec9d918b0a9b3785ca5a32d16218ac3508c31e6cb5f85c8bf58bcd2e2574701cd0ecb5fbce0e07b4190735d2c20ef35fa6c2452e4f8aface7b4e9194e4554f72915f0d68b4f857c57cdb6735a5cf6992ce2de990f69d3cbce0257c83a2c419ec1eece20d16f358b2e4721)))))))
(br 124
(br 105
(br 83
(br 157
(br 77
(packet 6 5 9 0x16a9f4bc0dab9ae99a2ce9762cfa5349398c84898c166853d9b0129292a337918240672406ba4649cc059b553e9132ab4d988c12d74115f43c4c10a87cbb361b1b)
(br 45
(packet 7 6 12 0x9d4346790f132722168211f4980a62cd15b499019a843e829342ae4304c943849d928757a1a56ca3d543068a306aa590c224d721498688fa2883aaa7d828513e90cd59b1910e49847a1c49eb693218c14866a10e43d26b9066a7dee1db050b3d25e11947a1c142c934c855e193135c880a3d3513f13182af91993c359b61)
(packet 8 8 12 0xb521e6711e79879cbc233615aa1e4e6313e16a4bd9b194995b8795d4bc4fb345559a938d8ec3e90e27c3fa1d6a2368707d2ea1b394890d5648c890d3486a96c317348b394c46cfe875790d2332119e0c166a7d0a21d5e5321e4655ef34185569f1b11987a0c336322def387bed264b1e686887898a6c4c52c36c214ab54490d8c89094b6124221aa5979212b8b920a2e4a72325bcc8ca42cf0c9b09e61645aa445aa043cd13b7b24a6873485292ccf16a3054a3059a9f14a798a52d497cfca6874285554197c34416b679c3c8688566c65268b)))
(br 87
(packet 7 6 10 0x4648cabf1341c8ca0f231e645e0e21e9f1b080c162a1f6422031566883d4c4e6ae638b88319caf90166a3c418c53392c408afc56b6244a38db154785668f21839ad8618a908c5acd3493aaf3d2ae93849d1ca7d7e0a3b79cac1fe8a2b8571e683d1d269b)
(br 80
(packet 8 7 12 0x49444e374f20e0c7a3ad44e6628589d348384396e261e71911935cad869d29e21f138a91b29aa9c9d830d042a1c83847ad61a9193883a3486ad43ce1ac10f3608f351c5572244435ee852b31513b2b6188d4e48c8279359cd34ce2248f86ad43a9198a852d861ac126a1869f2084b2e51a16c912728986a1416d9e31446582c943892895c9e326b61a76274924219e97d3d722323253997d6c8c94d90cae4e232536432b6192b0c64590d4892b22cfa9f10710b4d95b0e2757)
(br 73
(packet 8 7 11 0xa9cac7991b97d3c20ea995b0c97941c589cb3c8c96186cbeb64648c97d536430595c9c415863146193d50573154288dd152220ac0c548da4428e37310455f6b4a057208997c3523275a84560289021d12638da4451b0c22ce224f0d48ae59b4916a46c82ad536112b516a919389121e896690727a46d9a26d27b5cac8a895c869a141b0c559b470a38d8828c3418a8a9082cc6572790bcd725ad0720e9b26254a4249c852a67a66cad8765)
(packet 8 8 11 0x98a04528a540827d9b01066a6e0244c3522b50653cd020cb0d48927334a0e3e565044e6632310d40c5536c30751e7151e769389692c23cf03154088127a4f6a682d1412b9492d0e12c5b087258b75336b3522b929e1bcf393879c9e5e53d2728293cf50e137237b96b1728cb0c97a2ea3e3497a8f3f8994507186d0421e0249d2386994a28a51f66f93c659ac11134f9861414f44653f5bb5a2c9a9179ea324653d2eb3182cae4e44e3757)))))
(br 92
(br 103
(packet 8 7 11 0x22641d13509ec3da3c23e5a21b2d549073cc10e6796cad428b11e465e62457a0fb8cbcc1365a23cc72b50a5c2c91923d9a1f648656871f62ba8779890c5656b512783a45424543b20e2436b29f291272da3ccf2b20e2ab05379558da4494853d0e49cdf2921b3b2386712b9396d1ef354a4c33447c55162623de92cd2372d29f1542921214aaaa4152a196a2a334a190d1cea43537093286cb210712845654fa3d250e59d2f15799314f458d2983c5c66a0e1ec6f4bc6c8d8cd4992d50c85229b)
(br 128
(packet 8 6 12 0x50a4c48d17b18bd6189ec548dd5dfea30996090d5a85ee062a3dc41c83af4df232631766a6c4c62e4354611a9b27aa38a91b1ee8db367622aa13022370d4550a1024d0fe5922f0d66a6c7b889161a3913458ba8d96871424347b851a264f5d5a8c34ed8221c24eaf272469b668a32b3810a34381b50f47a2b2e2a8f1fe3fd2610d9b9ad1b13daec557a28b1765905242691021bd12cb24645cb1c8cde0cd46e062abd4d92114faec543fcf65350d9db05429708765831c5c51a4cfa26b5d2830d5a86d4f4254fa3fc6b36a5c10e9ed74fa1934d36986421b43d8ff14643bcd1f8f0b54c91a16b2120b454da33818a87fa2f3d0b69526c479191fe534388710e5b4a85745d36750ae4b93d7f84098c8da1e2e6b11a4ad020d663204869414648e95308f310a21c86af4922f3ea4d9aaf)
(br 98
(packet 7 7 10 0x8d22f5557d3451d0e908658cb9ed061e27a28e93271414288565a1c519411b4509850eaf79c544869a1465051287ae84392137927299587b21c57a1b2922a0a687a7d75e628e93102263451e90d51d42871464388f2768782bcc519966f87aa45152ec1)
(packet 8 8 14 0x10f20a90828e1f555e9559693b86a448289798643d3110faaa44df455e90fa690f23290d565a18637c3cf386aa4908f38693b08986a44465473187b34596d61fe2269b50e04c1a489ba928d1372274946d34464fb38942284c2bd09b2be4624df6224609351ecdb08c311e24223d9b61a3a4e5653c32e833d051ccd49c67036b8787d94547b2c136b1a5d7a1842a52f6351597412921f68a5647dd149ea9e3ed210492b261448a94dd059a87b392b0af668336d36134d24284cf19a38286c32b2825069221c5ea8ec2fb93a4de71509b9ea2e4f491927318286b45e1a11ecd08ba6d9b2d28a2470796cc490811e9b66c14a7cb69275a388bb2c20f2da592d42a8483a4241d429764907262b0961105a2dad2f17958a314f29f3b49b2e1ef7))))
(br 87
(br 98
(packet 7 6 11 0x20443e0ea122e24a8729a0f010c340886b0d4210580a045162e23d862366b43a853b39083c96e2534127455ecac4290d38cf68245c64a730db0aa41973da096110502061a76932b50c544e880d360e1428d05a69e14c509053e6146d34184d60c2875095d8280f6a1469845a9dac8585932504fc4e9f5d1920c2c94e8389851b3d5289d2544e91a2d32557414d3b3d2cb24fb21)
(packet 8 7 12 0x3c9c50d2363cd8e6585ac341e53e7d4da8418e409f453d32718a8f32328f10ac325a5e99a994aa4c1ecd6122c71021e526593e88da1c41cb381054c1e56c306b3082e9ad8645c8b9aec22441465940b36433d1266186b40c652a1f42050eb522644c4ae4e6b83b0c7981edfe8995d3618628a219750e6b054c85927b83c9443821e87969859228c875a88f16c949469588f649ac878f3516527b61c65429d0fa1f6420fa875a85750eb5a299a45c358bd234fa97079147814cc5451d0713f172c8469f502cd4d86108ca8c4391f2735a743e8870d73d4acaca6d22bd0fa45e7a5061a1f48ba6e76cd4a851d741072ca1d968d1470d10e13b3da1d9223235a1d6a24645d466b1027b087939213dc1c23cd72b61a754301))
(br 94
(br 80
(packet 8 6 14 0x91a2e83cc425693b4c9424ed25d497a4e730d09c9753a13b5954854b3c9d51a6c4788f04f3ea6d9e2449b1365b4f8fb27249d3f2f09cbde76cf0a349d074ed9e4bac83da7c33e6205b47b3c2da7e4a9103c96e7611ecf3d8a325a1c30209ecfbcd2e4a28c5b8aa6e8f1312611951a4e3d47883d4c83a4d0e20c49a3c47854c6515aca4619f2749d6cf6232454f248a3c26e1618cd168f152462b889d868f274785868f27439ae960ce9f28e113a29832703c8de4f1535a3c0dc9193927838244b28f52cce879589d0f68394651ca5c4c49c35eea92b251d595182dd1e27154db0c4542769283e048ad865e27c438c744c562618d131471521a9681f4ce1a51e898a9ae962a52510e97a27391464ecb421b75519259787da934789c5536ff)
(br 77
(packet 8 7 11 0x66bdc710a32528567cc44c672302ff8ac044353121a8ac059a3dc8d87d86ce42da3c8b9ef13428f34c4ac9fe4c50a45461cb63fce59b015aa24678f74791740489bdd3e20b015a8cf06f1f59f314b88bcf45562e0e2cf276373127a8dc0425e021bc2c66f2ca7def0d66a445a8cd0deff0fab58092508bb353f0d0b53e88586c542b2b53e94b7f84ee1a9f66c04fe1326512e950f38a9f44350a27a954359a9f678cd254b54eb040f69f67842b3e625853110d48a6329023c6e9f678834eb04e246425c86bdd9a1f72938d04969130aecbc6a6b0899751e44df7719292986a4427e261bc9f12e916691796cc512a9)
(packet 8 7 14 0x3e9fc61cb422e6f67b349e87b1ee6b619194043fc5c3d94d4f49e926029766b04275f63fcd615993c052e67a44678fa9686130d120c3593fc2db0d8233c44cf651430d6c67bec833d0f32dcac9c8612c8374b5f6890ea16e568f13d2d8873de26534883de765346c1d4a24c880d3447a74de7b08f8c86125a91988464b230a1c1467a910c245e7a4f54186a260208f9ec04a093b9ec35ee5b66a7c43901428a09f62a05b21e629d08730e83154486544c9ec554628c27e8a06d44a7c71ac93b155a2d1e624c5fe872ba4acac87b38a1e824ac6b43e62c354b149883ccde7da241ee939da3d5258d1724c48a1d4611e890fa16b3e91f4d28e8744c053ecb)))
(br 90
(br 80
(packet 8 7 12 0x67b0c31cba930ba22cce9f24a3aa02525358aa1c879498a9041ad8630d4631d260963398d0e89226808acd24a4c4e2a9b2262272560830627498ad3421483a1e621170720eff678acc962a10721045d2e42c31ff15262059a3cc60e51e1ef726cb463879a95360b6cf19e793dd3e1d43abdc899fe26d4b152363fd3701438911fe93cbc33d8f131364ed4af724e206267f8ff48901988610c31552a1d1e22c6190198a3c33e267f9fc0eb3989893989fe8751c34174ae18d264654610230c91499365d6384da8cfe26c15d0726e4a75479010f225b312688393d5d929744d913226433584331a3c20cb644d271172d8c87d4da8d0e9d)
(packet 7 7 9 0xf709d989528a87bc343352219af798a24b72d08722749608a3a5a892c70d7b90d0c94f90ecd16b7bcee028510d4487d9091b4950d4888dcc4478f74fb34335ef3b80a4c4790d8081861a21a8745e62f7529073cc3e936931012b90f7ba3c4490d7b88f102a380a1d9acb))
(br 84
(packet 8 8 13 0x1f73b1418690d98a532d1263dc435273b52b2c2759e3fccf08d93d363ccd69d43851c340ae9386a441e65d35a32096839da1cc2a113e3cd3a46441a765a10e854a9190ea4ebfc27d9e0d2874ea6d42c1242435ee22b293383ff163498325183194c43dcd251929838cf79c365a21b2d126471265f10f26267bcc86aaa2574749c1e5a874a82e85d4382ba6cf322664a1cf69d0873d83cc279d4d6c71268751c3417cc74ed5c5184e9ef070eaa34d8f74f8879ec4da8c2b3190c3314ebcc7989d13a374d8aca62f330c1d0e41c48891518918395979a6c2aa87accad9f2d50b0c8a9924acff24c484f65751245e7a13986a249ea14c789ced0e10e95c3ca7c348692b87a4c339172f93d08945d753f576184353bae90d21a4f61f6521e86cece222b5d4f6429321a4f479c3517ae91721f3d2c30d9db2d4ac5)
(packet 7 7 12 0x13a8aa6c3dc98a265a8525621e7f12a20d9a8f4ca4c5262a868486529310f4350af796a844359a1178cb352a34834bfc86b0c43879b3c4785d43a7587190d20ceff3e91a4e8459f6ca12c63b3c7f0392e9b50886c5447b1415ce24b4f786a142350e51e2613f5d41c4d830a7ebb0d7b843a2c338c2195169f1e64b8a49953f0d62a854ac1)))))))
(br 123
(br 101
(br 90
(packet 8 7 12 0x43d5d202611372430592aa4a694a21ed1968406d32524a80c85874f147b3a1e21b2d679411375d23f4b17a68a5c1923093ca5aea0d0e4b44150da090d9692d52a5ca7c3d273b2564b57243c96c5da222f5d80821e774b92d148099225a8914d90c1d2625aa925a89619014d88b917aea5a8922e809452a68e9b47845d0245d0e47d2697085858898ba6da22162262f4521f5d434a3a8a1a2c93586d142852a6ca24c45da24343c43cacc245c610838b90e21c43d14de4d44cb54b311172b445e5a91a494114130de4a4a836386883c3c8693b8795b8ba3c1848793410e2f4544a96626040da9dc7d121124dbad04a593ba0a630d22e46c959371798d1602cd)
(br 102
(packet 7 6 10 0x86b5c86d048b93d4352371112216d75ccc445cb1c36821163789795ae45d65222506a99893908725e2e2831f2631737ae425d6eaf1179ca52ad80c14a095b9d89bcb4b1a77419e84b88149ab4a2a7aa58082166f4b8a39bd261129363986a90449ce2e1127325c449bc4491a910612be534492a8354ade630f)
(br 84
(packet 7 6 11 0x9cc350f092cb44965acf8592d19e4965b0b43c9e8ad0ad34a864b0561d649e8aec2d059285664b0bb093d1432d42c92c16434f1179e94b06b986bb41868b982864d0408bac99f4750c9435e4225d5fb8cf65a2b70d14da0cf61f3b27a9ba0a1370d21a879368f9c90d21a11ec59eb246ba9e35ca59ec3eba1350710f5c8d7958d7245368f0974c92b2253d8ba965b31)
(packet 8 6 11 0x1253245ea7b0f16e518629013ed3c324fa524b5c069a26e1b3b101628d14a8d11ec80a35434557818e931ec950d142c91266190d22f3d57c3d233910107b80d3442e9e9dcf59215a98a8c28436ab64a2b443ceca695faed3e02af82c84928a55b885b5d5a27a4150f39b0c43da227b0f5cd1425cd15ccc5460916890f5695b50b0c1ada241483a1ea161d3c4f52a50425d0e915c91b1870f27a4f4d7176891752485c95434527a4f4f6121a7b2448a9f4743ced5f2d))))
(br 97
(br 77
(packet 8 8 12 0x122b713a56d9d2d0a92dca3acc7c152539a6464995f23f233d84fc8c3355b0b838c112260b356e830bd247499c824e9f0d17b2347d9a1471f20e23f59b5a4c2464a5ad638f96386af5526f15241d9a09b3116f0d11f5ca1b634f92d15325107969492ccc444d37a4883cc65b0da395d0fe4ea455a47d0780ad49694b2ca2de972948834d756a4145ba2f230f682ce444e6a59d139299f4b4e894d2451ce451a74a2a632d25a9c8cf60c350a089d74d21af2333d3a20e692457b251373d9370ea6f51c3420b4f92cb552a1)
(br 133
(packet 8 7 11 0x16c43e8e8724c49c1c9b93187a8c2ae85969292632d3789cade9628450ab456aa5299b82bad198cb61f43193130de4f4c529e62eae6f9c8915a848ec2a32461be6e48cabcdccf3914e4c4c234546262869860e91509374b42ceb791c142de8b17649aca395da790f49885a4a5a4f54b142aca53372cf2dab8c92530f28b2314253ca1a58de2534f34433662612473d42c141426fac8d198cb56e28a60a84a3abc22d424b5a28528e0df05ab95996aa4435319690d57b360e83)
(br 69
(packet 7 6 11 0x4e44eb24b528e8b89086b9eb2627570b543e8e43493a1b3726ec926e21ab92b4df0543ed69308383854b2487c1d8a0c587ce5a220ac519ab528ea7921326b64716e8356abc8ba0e43e863450735eb243c83c869e28f0d43c8b90fa1cf420e1f070c982a1ed198cb4909012256a41c9890792aa53a14b8994f87cd46bc955a15b65069a4ad424e44a4693398690f20aad21a87d3c56485a3c1e5aa1)
(br 61
(packet 8 7 12 0x87ab4226a92ea842b2ad82a1e47e26b716791a0212344d3ab718aaf6486711313a3764adc44da2af509ac44d594e99a47d9247c89a8552244a50d642aa4868ad54a856e0899ad2243d3ad105b4e89134ab48fa5a48e4aa157a0c869075784d4c35d49c93c1c53c3447e9a284c65786f23f5f53c4d9214356c8430501ae8a190c7d451268f94e26f0135c9e0a21b1326a29b398095f182146899cc36271f87dac12156d663e139acade4629c4f646bd1470124227522ad379212b32d0a4c8e0a23f3786ce43061a47cafade0a4164701508508ceb70876288720e9150abc4a8a98f839a74a95093110c968a98fd7d0e47089c849cc7ebe23f0591a9d935b)
(packet 7 7 13 0xab99c056a86bf5b4388298506b716b8fa5a20b2109f51c7c51a3f539b90d4b480ad421b1f5392d3391f05b4f82a61aa143d0421a5b8fa9d6ec90c9a2a42345318fc16be05ecf4f3051458bd843254e4144f602bd4fc1e4645cb59fc24aa18982cf2382af45162e89a853e6714212a50c167221a5162ea114245ee3054f93148d0d0cd21e8219b5f98c4c5068b1764ade966b)))))
(packet 8 7 15 0x4c487abc9592e25c4ba150e0a72572d42cc61e4f450d3c59090ae69e5c68a51d630975cd96628582adc6ba0a16b312bc19662d79b92d87b1cb3947928870b5a2d1e6e16746d1c669479895e46494a282c74948d157b2327a24448b05723059a4e4a289d508a3a4466a0d276598c1451e8a095336ca19a2ea892752305b3d1e632d5b9312764eecf2d0a15494f66825e56b9106252b2a1438a8aa148ade6305678a7ce4a58bd17a8fb3cb4928af25e49582a12bc8dae10da3adc15e33a38b763d2e269b2925265a4045093787b455e2152d0855ba94a6a5a16f2d87b4467848ec7172735f5ba6e624f49ec3c92a6e43e7aaf16e272a3a6d42273371295bc8e922bab708509542b456f4796cc6160689ee3607ba6c36d6a3c3e26a3)))
(br 102
(br 101
(br 138
(br 128
(packet 7 6 11 0x1810ad7d845a1d6a6048f4b9f45655e4144dd348c93745c085947a349188752856bec3a86552ad5162dcad0b721d16b53ca4425d5a294b22dc65686a7ab53e2dcad16e56d66ea4646bbec3ed6f0515aa6d3c16a8f3eec22932316efbac8ad5369f87459592a7193eca7c8e3617ad70569e4fe870829bd16b7302116ad3ca5ec689)
(packet 8 7 13 0x1691128d14a16e8f4586badc4b8fead3cbec1e43796e8b448792d68b49c641fd6a3ec87a5a899e81650f53139b3a9347868b511b91a5a9b0f3968a9cb43fc8ec6ad08710e9356c37029116a1e643a267a2e446d0e898c8b51e6971e69b12e3f8b543ab48796755e5b3d48896cbc5ec8c91c3c3ee9258633471492bd724f56b0a93f9e55af3389672c22be1f19a290f0e25683a84bbcce30d5488712e9f5c9344ba1e15cc321c9f569e41e52e4be364f48c9e61e9309a0f2fb56821d5a91a4843d6efb15a87916d78c8a910ea51f65ad2e8b09727d7a25c87a7d5a25d0f5b9e67a89b1d04a784bc649b8f34ba2ec62d53d08d579050b54ca0a4db1ae4ff21))
(packet 8 9 11 0x4141ee46af20e0b5a3c1e629ecb41bd462aab94b8b505ba152eb95789dc8c1176b5684ba045a93eaf17983a2d73053fc042af3d8c84fae60a079a5e570545831cd73795727a6bae4ad4bc2e5a9309dcf52da093d534a6cb6623cd3b2329693d9dd049ea9a96cc45289196ca52605c9bcb79edc452aba4670250d192ab3d1473cd4a8996cc61614652cc452cf40fba2add4a24d6a0da9708cb0cb69f569e482a3e28c9eab4ea1ec469d572af80c3c5cae226c8706f5496a979889dc3c25a5aa445152f0f98c2d1213143a5cb1cbc87ced2918e31e6e15b2d4652e5c425cc75ecc61f0b49849ad4499499dab44e50228c9f4494f4ed262ddf74d0879f68922e7da456e27c50512973ec11ab7aac65720c7ac955136c7499d444955112b7a0c5c225222b71709baad7e82875ad16031b))
(br 97
(br 135
(packet 7 6 8 0x2dcaf16e8316e49d3a0ff4157ab44055e182a7232af12786883a766365b59ec4297a2dd262de3e0794acf4a0c64504b1d363f0157cac28e7a5b90116e8357896d0c9e96e832d90156842cc4bd2bd4f0b)
(packet 8 8 13 0x2bc44adc6140423d5ec123e49971348ad47cc18c851c7c37af43e92224582a701a693598f816eb31f44ab603052b62dd228088f23f012c82872d4588ba489ba4c03d45964feafb0a0450e5a1262c6f32d9fe92911574983c9cd5f0156ad427602306320c148c042a4549ed5f194189d11909ec64f6af4e9f5924b48096e202b551c7d3620f2d16e1d582af08bbcc961ee7a2aa34926a9098cb53a49add16c94a88fd5423f5980a4457a0241c8faa63283202136b74987510123a054623f3f0549d6ab2d67ad4b08a6abe022176308149a2ca787524c28a9eaa4ae3eaf9eb255b2113998a021fd8223f011168f9bd5a2bc49cac8094349a2d6a1ec23eae8b143458479ec436bb015785b8fab4246af3da9d9327))
(br 107
(packet 8 7 10 0xa5c5457a0d0f2325794d27b5996896b2496cbc648c957ade424645c897a5e32143aacb5932111963843a156f0f49c2c14fa4d2c1f55e9b8a90d127a491f0bd37d65371515e4f55a524892b4488c19ed662b2d4b9171314d93d1579ecb4498ad96895ab55f55858b9136ababe032164bcc5192f28d2618e8f42cb728c29ab785a76938788b1e62dca345ae42b51627f415cd94a4ae22dc535fe93a0851ae48c8a35c96d832d11916e895488cb054e1cc1be8679a5d2623c479e6974daf62afb)
(br 103
(packet 8 7 11 0x4c4ad054c855ab515b190bd4188cb1e0a04f906c15ec6448a322b64f0551c4c4657a4652a244a18b5aac844096d5a09146d6ebd232aa8c1868aad351b98cb5370b2925e90d2f52a5684895590a2c8a8a3ab2a5c552210bb1d5642ad5a8bd09345893cac90a6d2eb92e290ab60af32e207999516b92b456c7c5caca4657a1e4c78f9c6c2026a0d2eb71478ca9c5b9363ce3eb960844d2454e5b7102dd732d45858d5979a5d3711548add36c10912b29ba9cc636fb)
(br 99
(packet 8 7 12 0x11b98a2464a1f191122031b2030b8ca8c45842a2ca317a49e767b449452031546e32fb113388a09f7138685bab2bd8089dc6449a3280c2e4220424d6a892830d07b112b75e92696858d46973ee1a910c6498499d56a1269106342926b74489d116898c9413ee1ac91632d57a2f54614da7a3e0b52498c915eaddf7018da6c276c222ab74d88ac7c5c62b2d2765554f13b3b3dbcc1fe897d840a7448a265aa33485b8c93d83c9ecff0b28c24e8f80845b24471172320cfe193014ebcd5ead)
(packet 8 8 13 0x15b652328dc342f6336104586ba6c052e1ad92106af4a91b1658dc3d4e85091246535552452f1b5e88911b649ad0d09da69552aaa9b263731969812029d0813ea4d5e10213d90b253aaf89a6c4885ea9d060b920eaf19908932e42f6d6a7878a712d9ea4412a4dcb67a41827b638cd5e03212329e8a7aa8ac92db1cf68627e8caf44492b2d98c3e1613ac111f87a9c2ab0135ae44063e12e43c7d262d50a8912e1ac8948c1f57a5c912972d6029b8da8c224536a7638f83eb04892457a13b5331896a8689418ad47d2629c5389d449729104ec7cc65343e98d7b01518ad224a3a4d162749794f5e92f8fc0456a4c8089d4384895a9d9690114f97a1d268b1494e8630c6654496f2c69b1634daf497c7e02a38d8a99e45b08e51e624ba3e93018d4ebdaf846636a743a8e1efb))))))
(br 99
(br 144
(br 86
(packet 8 7 12 0x33d2c56426eb2793db0c5a8b5aa91b518c90f28310651a6d864d48984ecd6329b9d88dbfc26dfea1c2c4ec665a6924aaa84f5a96e48e1627418d1a4ea45461062a49d8ccec08c95cf767a5c9de61160fa7b4eb241fd16b509d22cfa8361abc618ff2867fa270b518793140cd0e4ba751630c258e22d4af0b2167f09b8873aa8d86cf0ce4b80cfb3c9561a5c4c838a3a5a3ec327a7536a110b6b843c1485b5d8acb)
(packet 8 7 12 0x1231434b11b91b2c3aa6216b150ea2d62a8392861c7c43926cb80a6c899e64dd198a91522a214c1629944564a2bcc150a6eba8d091a9cc5b0891abcc50a5c96ca20ac313761bcefaa1838a7494578af508c30d646d467d53cd46bdf63227251a840c3508a73ecd71b191fe8fc045a94b648c341882abce22262dd874b18671508830cea154c95369d09b1314dc15426289b061a6d42c929e26d59928a114651e169b98c153a4147999641450ad4ea32435906a161c1c9da624e59229f010c34e8e68ac945196a30d3b314187fc044e8c95acc52e9b3ed34858b509b8599e4d0d74da7632414858a3c2c85c6e624150b92a6c8594f535fe42c26d52cf016b6f4d9d616ffaa91b13fb2c2c3253635a7663070398399a6f2b51e6a90a961b3c9a3cc2b2c3b385a936630b4ec65432d))
(br 138
(br 137
(packet 8 8 12 0x22c2b5170504ea861621651a855b190a6a0b6b6188fcbca68b3a8f4982dad3683041ab60a5056a096b4957a39ac3094711e0ba3533ab53a8b50831aa1b2d1c85a72a3c15461fe0faa15babc2dcff5790b9cd249c9ff1f4dd2c68a8e2d76561c3c4d8c14194d043d95420a16092d7b4729aa3a6d9e29aa3a6c5b8874594b4d8cc6ba822dc15a6750a2c46535412deadce63e637f8b5272a385bc56dfcce2350a2c2468e10e2313d42142875ea8e16fb)
(br 130
(packet 6 6 11 0x101142d108d388fb19202285a28c84da845363f5b2b71911f5689b2b4246a380a7456a454349ac8246025c4af689f491a869ec315e187415689bd060215a79b0e3327)
(br 81
(packet 8 7 11 0xad1252d3494d85267e9104edd5238156a848f90bb093fa4c8c2a6c230456a457a184915095f16142a9696fb037a451615a6f56c466026ba594909da5c65e62eaa10bd0ad48a86ea9d17a1fe6f50b05f72718a2bd06136689f47fb152e30465a251a2f457d9e3215f67026d7a5d4e8ff09b5e85d4e9193eb0d820ea7d18a8d23226e169d57d2d434515e24691a488915ec1628d717afb92824d970f1965ebee02274612a48d93a968974988d57a044687d5eb06321d443c64358877dc9c4388310efb79b5c87923ad94948d3622456a7413a63a5a469b1b85e86912da5a75e71935b0d4359)
(packet 7 8 10 0x27243561af8b7c5bec52672405e630e534f15a28435a3d860a530d16a115eaed25e727087a844ebec79c66ca54c26f0b5ece4f3a4997450a18c8286967dbce4e1424b5264b5970b12e2b5f6f36b94b43c11eaf47d5ab513687847a6c6e232610a3a3e972735a85875929a50d617f81ae9e8b10b2966bab91953e5ad779812325accb5972f))))
(packet 8 8 14 0xb708b5289d21ac557bcc459ae3155ecb101c0a3ec30689ede6405f6514689f6a6cb61623c9da2c49d4f9d91957bcc4588fd0c2329d57a3e833db0e9687186075aa896a74465e6a1c2d42c3ac9351870d9393f061c7e9a68ce468861adc536b2a944cb662404c2cc430d3a5799696b443055e68c668aa30bd989370a753e1af31013d98acb578ad29c25a9d45856a3e163b13a4c51fb5850a75168361c14578285276561824ed7653ee8e2728b9dc4c46887add4243e720a946a24678fb9f90dafa6e625547d92f0127225d5596ab5fe21f3b048a865a25a9716b391f6a94dcc44651a2dc8cb05421532d25a17a652344ea86729b98a8eb25048c9491274186a5c26e92292ad48d46ff9790f098a734d2b7357fbee271b)))
(br 96
(br 141
(packet 7 7 10 0x4ad352f590accdd0e8b22e4b4f34b93b9087dd348392f2daca6caabfc51c4c4be262e65a4dd2f292ff0a4c052e25d2339d3c53c80a5e5efb13e7dc4d362bc87c4c18aaf2c93943e26d125a5387311a50c953a2bcff80a6d46b7)
(br 135
(packet 8 7 12 0x45c4c57821d4ebd14eb5c7e26a30acabe5b22d6e3ed46d729aa291304fa0d7ad13f82862b1909aa1d42d14e843af4a3106af27a15d1e7f2326882ea1d1950a7447d4228b472b25d5e889a9c2168a51a3e9d8cdacf6344b5abca688cd2eab010a5d163246454cf65a9d4584b6b24a69ed129e4b6b24d4b3d1496d645152b6b41c648c97a9692da1cf6164654d15953850a750e03da1d4253d671ebd0d110ea14ecb48c8a91424f5529d96a2c5651e47e024f43da848980eccf152e9071ed0e8353abe56c3)
(br 97
(packet 8 7 12 0xab8a56bcf53a850ea10e8f53abc27457cac28e3e9b808a2a3c0bb3d489232dd0a83688accb573051464661a1365a2f41f5469d2927f85c99c5ea8e6e4342f6d6672d851c5e3e7f4dad49192129b05958479ec2751e1750e6ba585b9f45352d859d43ea1aa757833d5cb921b270464af4b3c8549750e1760acf0ba3485d438339a5529d4590d03ea2dae44d370f63929cba8ba9d48b4410e75aca1a085d1cea8f21d7a4043a85b439553a33c31a9c2f64a8710e2748e8b3ec645b83797421dae4367833a4a690aa7d4ea6d46a1)
(packet 8 8 12 0x9d15f1315e245fe27c2858b4b17a508a162a0e26a31fe4f4a3c4d2d458af84533c4c4fa0229b014dbfd46fb0979582866f397f823f3d4b90510d50c650eb97992d139b0bfdf610e9b15f68a3e136bd8c93951e96a389b3ca796516ebd919492c2486cb4f08b67d66322934b25f630a167d665a116a1519494f4a5ab2a113e53c9ea8e961fc4f51b0114628cfea14dc8c62c40c2c85abeb20a7a48a733c5e9033daca5d360fa295068514a3c95943a843cabd1613a9b25b5914eaf04ed650e1f51aa151c65e61e7410b0c8d2ebd1e72d16e3fe8242eb253ca3d665a29f4d294bd282accb67a7913e3fca3a7cb745c4c5b8b6136ff1521f4c6b750a8df6d7))))
(packet 8 8 11 0x8b25aa30d151abc22e62a388904b449f444825a24fb31232a123e53b45471324e4c62606793a748fc060a4049615b2d12d28b6b50c645697b011462aa8547896adc184ce87286a350cc61624eaaab43f8914981470b43a4c246629d50d945185490b3182cb516c310161901578b70acce54580845dac2de568f98b0c8a84d07344a3cde1128f6185699d0725c4acce8f49ae60a0feb9039a5d475ca4c3f9194c48ca2b3733880a25318bb0d46cb))))))
(br 128
(br 102
(br 101
(br 68
(br 94
(packet 8 6 12 0x46426c978ad0448d361cd4248d3d4bce412643a84e62473947432a333d4b95b08bd352f0f25f1913e16c2fe43ad9bd2f231be042fd3624c499cd4224650d352f2908bcf51d4b89e88eda682b527245c25a3ed3054d89cd6c438873fc94618932b74112656e824db4c7542f71622d2379fc37ad41233790e593f9f4488573dd6a8f4d89196c23c87b4a4479a467f0872d92e51d233fc54184ff4d5091749c4b9318bd34938538ba1d3ed311e48c6e3088f1ee39a1d86184309ec1ec9a5111e06f25414fe5d4f87310f39a3447cd67da5d6e9d)
(br 64
(packet 8 8 13 0x91a3a8288727d1e5068a474a08b79889f2d51f052824149a2950546d16b26105fd8e4e21f2b4e887087057b810f454f663176991d0fa10e4bc9df7050e6a094b5164aa106bcf54616d5a2e33d0faa2c153a6123a1f60a47487c95420fe43a8cad0fa2dc2ca1e0a9d30dac9a0865d2c4a10f79e8651563ab5069ad546614785a9945a82ba2cca550510fce6458860a2bf0cab52a87322ea3469854b691a6415ee34c9d8789ea4a82bec4590520b2356a8437dac87923928ad5d45687d248e60bad2691710f050a6da62ef70d39dc3d1f39)
(br 54
(packet 8 7 10 0x4d91b11f0f4fae4ac88d478930d725a1d461f698a4c37a3d2eb516b8a9053080e4f3412d672079a087b9be96877dab42d7023ec49c54f227c63a0a9387ac48e91a15a5abdc8bb4c1a6b14d8d34f8ded634c8d0ea05b20a6cde49ad51e48c588c791d645a81fe0a5558ce41be2e117b4ac60b413cd74565051a7150fa795a81e62b050f7b589727cf31f2461a7411a71748e2a1bc4f9e60a7d5691516a21c8f926f782821cb31569dac1bc1f496874d8874981bc6a5b4f9e56349)
(br 44
(packet 8 7 12 0x5bc1487a0e41f03250a13d8b782c742aec3828b528ea78c716a8b52bec7d8a117ea530d2de715162a580bf30a866345878b720e7982ca48a88ed6d15acc64295578e929184a1e764a1347d16a3edd5259885b94a29ea12dc52ad43a4d0f7878b169c968a53c1e6a5a7c5443e9f25a6da49c90f21eb79485f62e8eda48ed645161e2dd8f299888d994879f622c7937ac4828fb43cf221e5fcad3ab7a6892b4c62e9f594e40cb4d50885d3d6211b1b2756f2991d7425317a59f641d178c91b063adc5f96e438dc8e9a3ed4d0de0bb71a5c5c5d64e3cec616ab1bceb245c50afc3c82adb542b1a6c8e2a1160df4732831147439e4fab120eb51318bbde0b49)
(packet 8 7 11 0xf712f2345c4a63a930515f88bd6e0a13b1bc75f640e46b7043e9b398b9451e49cd6e0a5f4274d32fa3c536b24f5ae7991a7c5365e0f74d919e634c45da61f4249bc45e462c5a665c08dca54f8650d20d4693796c588b1509174a4ca5722a1f60a529171422862f1548974246b7296d29c9551622a919e43a9bc5fa8c22f238d82fadc6f3ca5c1f55a22e1e6475d58b4c4665206f8dc8e9a13b238ab1c61897498d73782b53e751626f2d87b24c9727c4b9157dadca61626916a94994ae2dc5ba3c48c3cdf715509175a92345633812aa2c6349)))))
(br 92
(br 138
(packet 7 7 10 0x4bca0c8ca0a1c2b741bc834e626f43c5c122bf2d4ea27c4f9ad1af31698b94b2b67248c918878bda67a45c2b90e0ea9b79879a1cdb63a0c342475982843d8c48de65354782d67020b71bd17050de57d2c29a12669a3a1de621e2ed3b5c843f84b9f49a1f45192e6f4788c84bd6647818d92322e2631743a8c46a5da6bd)
(br 145
(packet 8 7 10 0x9c9814e61f4d1179e89f1fe725a44c67b3987a044b83ea5e7a2dc6f478a312937a5e361364b9ec4d92e6f69af48daaa51d29ba8bd17ef3b4c3422caf8b89f23e4e0d3274b858653472aa3ce1b4128e4f64f8f2d86b9052f52e6f1838dadec61af5b53cc2ab61e69f1ba6d744f869df4b22cf594353d082d2efaa68b3c16b237c0825da634d62f316e10217d3e6508dac9ed5e26c9769c16aa0fed3085234be284f6af21a0b7c0d6d4fa69690f653f065faaa2e5321)
(br 131
(packet 6 6 8 0x48490a52d343c909a6878d317a45ed38198cf48ba9a5094b43ee34504d9643faf65226d8113626c8b2297b299895907fb5d364305)
(packet 8 7 13 0xb7155a3afcd3073252af5bc3c1b48127e761395061af727e5e3cd171619d9e75907d1e53eb73591b237530bd8288fa85a73b141459418291b5e843c6c8f2f1a6f34984fcec1bdee4fcbc3cc2c9088cced0b242f3ac845c856e6b10f228f31a432ad5161f494a448ea847b5e92143c69d54509e50293b487d12197a166f07937a047d88baf49f3789f5b9ac2147d4087d11721146813281f542bd94840c3cf293a6a5ca2aba4848dceeaa06169d548b879a2f5baa97c6988bc3cd32f8d322f0f04942869c8424e36bd3e84d1f503554b94e7a11ea11169f25e5627c3cd224a4b742a5c0bd42a4d4622d3e5f10221c853583089394b4cf607bca5266f2d608bbaca68f0d0878b8938d842c5d17552fa857e25c3fa2caba8e8bb4c49a820b75f9d45ba4eab1b12982849ad31da386d9d86f17e4e60a758bbdd3731))))
(br 88
(br 60
(packet 8 8 13 0x37c3c9488b9e894c648bc3e8a116c72530fa691715e285167d92981c64948c7499070fb4a941c6c25a64a16e9b9ca3211e4353f3d1021f53ead878b6d3451e9b752db0d9485ba74508419153e6511b2dd1624f0307d939fd3ead1035b86f6ba6ebb230d33e82dd261a1f449cd71272dc5c8665229170e251eb2f31f65052715b477994b59e2f49117a4c3486d0d1626c6ba4c1274596d5a534fa9f0b6568529266520aad1fa1cda14da3852d3426da67dd65e65162f7107dd34439054dd1de61a72b8b879d6445cca22e374dd3647492cc5445ee22d34715f176994515540c94a3d260a1b41c49f36d5422f45a4a863227c9ead3238788b12745d265228aac90f29b69928aaa6d0f94892a84b4d56337114d9191752c27cdf058a94507b34e8b558cd24b307)
(br 140
(packet 7 8 10 0x291a64e871142419a516450d34288f11e694eaf4568ad1c9b4285164752508b52d54b214642b4c23cd231ce29d5e841a945a9c4bd36864939052c8874140b3638297a8f8ace42c705418710dea145836917554548aa2ea51f949050cbd0f15083d65421554b2525e2469d82d54b321)
(br 148
(packet 6 6 9 0x2455a509bc6987f50af457907508a7a0af73789d28d7a20f0514a2ab2183a85166920e15e4e9f6d241c45e4654e0e1ee91b4a6da6246a3116519f45ba760a14a8b2ab0707f379954259)
(packet 8 7 12 0xa51a70724628c936989317a52a8c52a45f66517a17b4d1465795a22e0f2508b7997b1db4845bcc22de72390a84838adae89195e37699232d33d247157d8b591f1514f1bc860a11593bcca385a6d71515f078bb4c8a915a7beca996dbe9211a62956b7db096d1e7611e65b56b598a83796353ed321a6c8c869075a62a2769b09d838b721c989bc378dd376b09d2476383d5643052cd242750236828e0a811b53606f4da05423ed0f2630510f4e84f9d5a76b8a8f3106ad0d732a6e4614269c847da1e8290f416d61951f1521e13b0f2687d14251996aa081579951f23349210da418b74d9a112745a1f931168f95cc497882cbd173794f29645e0a9ba3c548b96e23e7f6b88aad57db0c8cb339))))
(br 80
(br 140
(packet 8 6 14 0x6391d45d640ba8b5fca461a2e8a887107619bcc70f29f82d245649a51d238a82be0b5992813e4b13f2357c16ab2123a15f2583a2a23a2fe4f6920b07aa91502d68b26c162a2950592d6482d564241d174142d60b15a4964829238a887698878daf4235862f4f60e25b4d2c315e7ba383cb1c0d28b618639144be2a5943afc496d2bd2ea7455e76504bd039b1d16479791db491d52445c854a564bd10e4b88f63c162a93)
(br 148
(packet 8 6 12 0x47984988294d6615fa1c1cc359e54a930468f641d4b235790d1e55a20e690fe7b06b4397417d1a48cfe2471b20ef7309bc3dcf631d2e935fa2c515550a3984f652c3c468f65269a29f695260f235787f21c3dd1a6f145b488d05f359748d9beab070fe1feb22e845bdcde7b0ae3788d0de8b61857a0e7f3dc8c21cd6a55f9646989d918690875fb4cf73d8499ee7d1ee4d9bd2e48cb4c940f7759194fb4d340fe8730821cc29db4d560ebd)
(br 60
(packet 7 8 11 0x14d28b1714fa696453483c2ee3250f3a0c3451cb8a8a42ed2a530227c7baec8c85b0243c591e610caa81b4c1e4a15e2c83ecb34d79dc62b590c325a460798e4ae7b25d020b3155a8414730d2da127919fcf68156ce415a9708156c8e7245cad22f690f33fc8e1a1bca50de919fc79a4c5685fa4c569fc7e9f29a0bb4b8ba0a52d050a3d36db23ac9662b49)
(br 156
(packet 6 7 8 0x115121a6d5482ad620b5b18e4bad5272b07d9196a5656948c4e89b155e83dd7a5a9fcb29b13e27e2a2049a204d2ad)
(packet 8 7 12 0xc090bb4a946bc8c8585e9870216422d7e48c3fbcd5e8117ebdb4c1c416561e68156848a2c244f6591e6815f8a791b37c8c4b8d3919ed7b1d0f357882b0cb212f075ec5457d2b1021475beaa3f918a3a2c26a060b075784ea1c9194a815684990e611255568e124a556a0447482c949a0f747aa92348a2c8394f8e8a353e9a13ac312f8383791a2eaa595fc84409170811fec7235f8f348c57a2c13b0583af62a22c4e87a13a5f45afc48c0bcdebf458dc206aa1868b91a96421f691c54a694b4162a28b1b15e82c86ab0713e263552f822d1a22e8b3797c6e10f1b0878babd4abf22a4ee429790d17f2107dc16b21a769a3c55e62fd0718e1ed7e2fb2183d543da3e467f0fb2fcbe131aac5d0501ba2d7e4555f2361a74b349)))))
(packet 8 8 13 0x9f3293a5685326d7a3716a28cd6204b74e88ba8c0a3aac5d7e18637ad516a513e7f14a2468daca7692591551168d38835afc3a9954613b2322e45d3abf16e79d654a2944e8da52da55a6906524693c367a14b171678bc8c6985fc5ed20fe49cb68191c36922b45ac542b493d267b239c8752d4ad22a45eba15b6386da4918529ae2e237232c76986856dd42b5e7638ad268246c1c526a541d1510e83c2c83a361ae4a27ab73ac8c494d65a891c1e4e15a1d46b5ad262af3ac9e448da64b8919657e2467507d878735fa756e21e2747b86f5190e6b5f9654a2742fd3aa091469a2d5b29)))))
(br 105
(br 157
(br 61
(packet 7 5 10 0x2fc4dabc91c3c2530fa3a1c4389cc153e086298a11ba7d8215a56d62076bd1ba7cb08a6af91c9c7d8bd4790e4940a6895ec8c64c753e2247dab44da857ef715a2b5620dc08e3758d6d42102af06e1b486a42ad649735d172c13e84e9191ff39ad91db4c9df697)
(packet 8 8 13 0x17e4fc5c2153ea746c93bcc24d4e09394a9cb95f81fc96b1163290bd43ae53617e9326c47bdc2323f5887d8435847e6364a9c57841ca54e2364912942ae536879f89f1364fc5c2153ea746c0a69f93bcc4f864a9cb64da3e466d11e23cb7c6d0e21cf35f85b22c116795080dcb68f01b984b65364ab426e362b4a6b107f4d88d96cc21371711ef729af53e13f2310e42dac1925b4382dbed268f24621f174393149c6d4e890ad916875087b8b7dad1b8ba1d3645c418611ee8b94cb61fc8b9b536bd0318f32da24f23fa853e292b116b3f88f2160a2148f2369b91a7c22c2e61a2ca16d62ab1726e3622429a2c2da85920ca5351c8da84968753b0429d5e1628b34949554b3d148e8fb1ff4531d864e27215b0d4598d1e2b49b2ce8b0b916269459697dc9de6077572aa87117539172998e3697))
(br 143
(packet 8 6 11 0x12726c8ab0c4ae4e4d8f72960d68f95a9c23d4f5f61c149b88f7b861a3e962e42e51e9729c2bab914dada7d1ef74dc8ca68b1abe2b6c28f2b8a4dd54193828ec26b2a62de526c289a6bed2eff0bd2c64b4d89b13731ab89c9ff4b51c5c26e365bd2b9382725cd7e2a9b8b889504abcac586b649e566b2ce59e4e56dfe58d614e69a59d6314582a7327acbec3242f4d68d1123fa062e2347daf457a04ae30422572bd37a6d2ef3)
(br 164
(br 80
(packet 8 6 11 0x8694583b0cada36536420893ed4143ac4a0d2e2aff04bc557a56c5883f4dc551ba6c8c3f9169184b90ea326efb8d92923622d2f23868bac8c2d6ff83d34468f3410594384de2e463ec47ad66903fdecf61647f087519a51371b484903e96eea79a0d1e2af30f34583b10e5b8d8a317e5f0bf43955245fe20f5520f53a2c6c79a461e6b590e2a5160f4b358b18afb5a8f1515383857c1ed745958a3a1c7ba044b8c0d4d55438f4438e2c11e6456d67f20e1fc4695c13713c568e87b5d8c4f82be2b7140d153717)
(packet 8 8 14 0x13e44992b51ee1b5e610f474a43f8249b50ef358a4c468b24f9291170fa9ec8dee59489690e41e8ea434ca43652490f7918609be2e4152345d3e086a8ed620b3140c5d0e595887d88729a5c328393e9fc48c713782d925174389120ef305b37c8d1eb514d0ff313e90545d23868f747a7d12bd22e1ec3da064241c0fcf628f232b9f42b93f1758abc0409a5466513e5188b87b91cf49192948cf70d5e965221ed314343cd0d5e8fb3889342ad44f89391d26a344afc498de16315a990709358c568e4648912260912c39488751c41d92af8b91b11e9f23661962af91a9c318813d87b4f87b4b89f4d923478ff0ea97283238691b13f53c1427f37aebcc8aa3c828ffa095b94c3526ad))
(br 171
(packet 8 7 12 0x4f9272517161ca430c58947648b92fa4e621369f142c33dc7427e57172628398b22f3127b07358ff45c86942233755a4f63b20e0bd8cb0ed26ba589ec5c79a5d074c656474ffadc9c0faf3103174d835bfc4092ef321a25dfe7b5c897136a7c1c25d5a4d9ed922e42b4569a5e64fd4e6d105939eca68471726b1724fcfb2b79a5d264944ac9b27ef34b95598c74b58a79a6d20f69fa3d35432109b0284f34daca7c5766226c9fa68ad1729b37a5de6094d54a0b2537318b89ed045085369e975cd55ff1b)
(br 94
(br 192
(packet 8 6 11 0x971599ea329f0fe1653a2153e9b17e153becf448cfa3dd172ca6e720debf256529122a3cd230871fe63172c90d06f9196652b112541e4645c46c8c48cca599c88710e28d867b03dc8e9b0707b61a6e5248c25c9d91d651d8ca84838978d82da6d07a389b126c394835afc57e629b098c5537478b861a7c58cd69711b3dcb69b918fb237397fa248a90f9489741cacc6de610e9b06b5185aca7314d9be2e1bc2729737d8c25cc625cf6af0ea4c563075489145b37a6e464f45093d46c55feb9)
(packet 7 8 12 0x1710876950486886a7d8212eaf28e5f67aa35c89746ca32467b5090558d373929a41c3dc97a7c76b224eff48c7f89791a867213e910f67dafc7d89325cff579231f72751ae43d9fe2334113e4bce64641ca6a5de6a1cb98c7d9191ac4bbee4f552f241eb246559608f712350c645793683ae4086c33fca6bcd4248d3689b492b5652724ef30a5a262aff2c67ba964dc8e728f21e41e2e53e4729))
(packet 7 8 11 0x2471b1473c8794f83ce0f4721a15c7b3ec8cb29b1e62964deb7599181ee0ef3272ff11a2c48d252839ecb20f75b22e9b4fc8ef641c4fa6c15983a32612c9ee8ea101eeb32146de626e2e08b95cea9b0ad097909f4f759918a6d6c12a53358a13dc84af897aac6dfeb910d94a4629b235ac4dbcc50937070ad91850ab63a2b4aaa85fe7b908b7d550d0ff8386b8bdee36c9))))))
(br 97
(br 80
(br 123
(packet 7 6 11 0xc128655c91cbd068920e105ab8fe966b0ad20b230a1ab53e8997845d4a91d2c7e28a48ed32583a2c4e4c0d664a10db49458390d1170737dac418af29f694c61b4b948c5d2c4dd5bac81a6ce6fa4c164648c57d6c2b76b5f9be3a7b10d9487b8e835a7c9d12983a2d1a9b)
(br 87
(packet 7 7 10 0xa7957aaa0e0f0b05f9641455a818a96c52c20f4d90bcd027b23210ea310e41d07218588323c399474192e564ac7f939b589cdae96593da9c93a1607ea3919571829ba3c10e599b88298515a59ee5612b29415150f622e45ce65947a945260a2564b238c8a51ec4390c205463dd2d7e21c91d2494dec243596488b1ec9f9190c7fb1e0e6b)
(br 69
(packet 8 8 12 0x63a8c931674be462b2710b29d83c141829d2c90709daaafcd34d14d51d6b22f4b239695646e41483bfc9b971a5c5ede41cf33fca6c8d8f15060e52898b92917e6b0a1df62e5d652898692345cf38ac9c2ab5b8e8c122f5d82823a95073042d60e0fc348691f9ad4ac70f62040fcd66f83afe42022d3e0b590f3412db47035b1e724163321137a69e616db8d2e2e1a60b498ad5c7986f358c11e68f257272385a9828f2b892bccb594d9b97f2929f238383712b83c9d0f03)
(packet 8 6 13 0x1418291d44b1c858a59592b879cc4789b8a89b11e6b44a8c21c8abcc9391543dd6060879588aa1f0f0339835a2482c1cad136a5639e421ca78788720e4790e6b3986b0f626c7b31a1c859432966344894a5632a751b044d90e50c819ee1e23c872564ad238fc3ce629c4654e6f045d13154088953a1c60889a1c2c22e590bd918b2a78c817cde8d2042048e895f9ac829230bd4e7b11e1ec8a9bd0e9b518931270b01d4662a1760e1741f87512107190df07539ac4090748c414d7155ea6d8e9d))))
(br 100
(packet 8 7 11 0x49d1910534c842953a2542948ead45863cac97d6e4e255ef570539b495936c39e4359369d6384488960a9c6b16b60a6cfe2b458702b5a9c8e8b7449adef1f020443964d7074e893093358fc499ed4a41c8398c42c909ae0e5912b8384192c3de527b2c890d34da8d11a1072b1f839cad1e53d4b10d7f8838e98cf6a5538879f48f23e274f620ab79ed1f2308321621e633d9f53a21f69246879ed1f0701f9b52608e869951643c399233ccf66947a955aaf13e41c894e90b1ee839ad4a116c11172b01f9e439a7c0fdee7f35a952a42c91a2c458ec3cd0e3cc8e8fcad5a18f1d2461ae3b7516e21ab74494a8b2468385bab86b3d816cb2b746a7411a9d5bb053703)
(br 68
(packet 8 6 12 0x31c829315fa2d15262f724e117058a894c9e334910f26cfe1cc4d9fc1fe1e835387f037afed21fd1a1cc3fa6c234924147e5b2c88d47a9d3a0bf35a7c52e0aa716a16e0a2d47b86a6deebd23209f3c8f721d06ad20a246f741a9c8c9ae961198eb1e5614e5a9fc102872da8c8289af74dc7c11f2995828d8227e466b1459485b91f7bd66469b4688b20f2b18e4f491c76ea11e5728a48efeb7459074748fc8dee9b5a88b14a519ac9396e7bc357f03)
(packet 8 7 11 0x252bf16a41d7f0311f878ad82891c0cbd94923091ca57f0306f4d9154a57ebd2c8ad23422e0e1654abf34a748ba462f60a4145ec8e72414a514e52c8cd207b4dcc448c4dc1d7f032f652f703d9ad7e15a4dc8c20cb64dc563e13a5289d56c3c41c2c94536b520e0b64da74b245507021a7c7ea535afe067909240caf3c88192b42d5e7912b81ca61e2466065248e7b030e61ad46bd28a35abe32232bd20e592448ca5605b879657a48d5e8353840cf26b06b518439ae07192324e416672f75ec1536c1))))
(br 95
(br 129
(packet 8 7 12 0x42c85d549d93785c346087321d4a1fc614e9ac1ccab96e560fe53e6e2bd8e3b8593b18e4553af335a4c63857b1cb785a8c488b91073cd54d61265b9e491ae43de9e4de8248e925a523a5a261a0aea527c52a1c8a87314a792ea4d4228b070f22b2c12c89192f5eed34f86cf44fd3aa337a6c48e4e7b94b29691a7e0e41c436ce41e4e2b48aa84764dcbd0e4748312a41c91b0407f234da74b35510b4d923306770d5ba2c14b3b1175f5b848c9c57c7bced16b7918b70c1a4c9c459261365f5bc765efb)
(br 125
(packet 8 6 12 0x51c544e9ef69115518894e91d48dee6355428e4a4951b8c8a34891922a8dcc57213a465598d9237ba6c4bd2e25f3f8d9ee9344e049182f61b23045da61b2f938792f448c8c5083da86460a751a8460a244e94a3ca05ff4d0794988121c3fe9a5d6ce9731d42f38a853d46c70de048a8cde214f775a7c8c53c49c569a63bfc29b4fb6cbe374903fec20c6a73d96997a2e4e0b0da69e2c369afc74b0c8c51e3a12e2ce97499171db088b2be9b92addef3b)
(br 121
(packet 8 7 12 0x13f51ae437b24204d6304f63043d9027f1469d4da84ad84b9cd3a1ec9b9fa4c82855d43054d87b1261fd429b9f8349fc0b2a337a8583490c92d68e4fd2f3b0f642c13ac93089b5a966aa0f6abae424cc2c9868610b6ab95b564f67f50abc45c49ae5362e4add045c6da5c69a56d0da08a7d2c60caeb2a11428689b24d72afab89b1369d12e11b814d89b9f90d57ae57a2bc6094b22ea3c8cfea115e2d542790a14689b1e56a89a4c54a4955ab95f13e13aa1378c92ab3d2bd5cb188d2ba5c2853aaf2924c6b64a682035d5cdeb906f35d26aaa38b8af15e61037b26aaa08af2b74115764d54c2931413585f3d941102a137a8d8e10e9313a5aa5c17cc2524508a69ae92c737a8e6f1b)
(packet 8 7 13 0xff45ca08a0a44a194897a4694a449ba321239b92f2dcf442a634daaae702bd0b52f93126217c7b2b64a9bcc2254aed6d22b90f656e5e89a082f9ecff29b2f067170b78ba9f29aa8aacbe33570975e955a6850d55fe1041ad22bd2aa16f63358b1a261a7591850d54a7c8caad16521228508942a7c14a6bbf84dd56d6ad8add56ae6f8bd249191a28f233d89f8aac8e8ea75188dd549fc3435ae5261ec63cc40f723c0a8c9486b1ec448949ee469b2628688ca9d1293c0c6d7a4348b94c2c697aac6c4fd4e4fcf65352e4fc9f9ee3221a4dd56362373187a4e770b))))
(br 91
(br 129
(br 77
(packet 8 6 12 0x224224e66f0b23a881448a5458893ed64224fb3b07d44a8a30437a26162249296fc5d644484ed55173b9184584f945a4964f2b108b6ba2507191124e83dd1c204ae8d5783046e13b55ac81f9241658237b6c8ce613ac12d89f881469ccde0eb830919232d9f562c108eb5cb494918c346e8945b242b2753c84f6772307d45c644747e22d070b623c87232c9e5624ed076481f8c68b2160ae0fd173f64a0c92cdc28c3c8793a90c649ccb205721a3ca4c351610c859cd7a2bb1d2a6c931c8d12b514d8f8891123cc546487b7b845da4639e5134d8e8f701f98c753cd643d85fb7a8c0a223af8ae0f79dd7cc68b0793a864d7d3b289592db4d0af3b2769d6096e46fb)
(packet 7 7 10 0x1cc96890be43d1e0bd8ccfc579922567f293e9ec87820e3220d5e9585a8c9b8ae91f67918569e4475ae8912a4351d4490b2255ac9a1844b2464a548f9583f2bc4492323c865a4c958cec464b3923239da5413f196091d324474b31944b5d068b14d8f95f4ec3d8a31ae8b44d341175f6bc563a28c51b5c12b677b8aedbc586cef745cee46fb))
(br 125
(packet 8 7 13 0x48c9792f43860ce429c8951dee9b1b22a46dee4ba4c48c56961648568a7649ec59d921611b99458a4ed289458b3d84a7d752f1d7bcec63a1e30448d02ad2824e522957b8236adae902974981834dbfc8c53646255835f044bdebe4560a2bef791b1c29a957b8811824d29848def5d31a5d3616158d134d4bc4489b275032351c7c172435829b7b80f729a4418e368544a6d8e20c48e2a3dc851ee8d5c8919ee5323212398c6c6e244926344a6d2e26c53d2a48ca4c6536c10818a891a6d198dae546bd)
(packet 8 8 12 0xa70595ec8c0d6bd4d88c984494ab0487835985268910a18cd60855c9ad2a08d2e4d6bd4d86b23e44891c64d6b91120eabd91a6cfa971192f9235388b1f53622f4925f1f44ad41653627a586aa9b6484dc8c26e461a52e8b5c842a6d3f27b1904bae69e43422d2f554d84192e9b57822d729749c16ae4645694f4d93d8ca5e7625c0873b55d2e9b0bdc387327a4f60e6b4bc64bd85cdc56b1722d536a35e971536af37155b7af62e44887d46a6d7b238d85c8c153af40f6959d853ae49714e895ea4e1f0b)))
(br 99
(br 121
(packet 8 8 12 0x6517a5791540cca832462d62a1f71541d3c21a5ebed6214a8b5aa2457a544351647841921919ed3a21c1233e9ed3ac981ab45660e0d6870790f2af5892e565249d7d8204d210e7d58ab44386b21a10e558abed62895191b137528b54bcac46c7624e7946cd689498a51ff070762382948f4b3184854a35d2c7e4851512990c1ef2286adaf89bc9cb529a2962b4b95d5c12b7dd363629b0720b2b9085a9fc83ac452a0e0968348d5e691f6898ad2516a1)
(packet 7 7 11 0x21cff14e26ca75ec8c7f8ffbca845a87b418de1bc1852164a1f4d94843ad65e2bc2bd929b91c0c13ab11618caf48b478a12330314fa4a32bd518494a7d355b031361068953af4f64148aa0aa10a151af402869b395698d471f7fbec538a71262747d3da6d9228d4223244a4ca98891367b287031b5e919232a6a4c2b458c65462941cca782a5d2721ab8af21c1432b87d3491a8c0f759919235aa6e070b))
(br 77
(br 129
(packet 7 7 9 0x306166f14a9f23207f58bec9f8e87bad45fd82318e66f91a3ca30a5306b222492a7f375a90d0de2d4fea507390894da61ac164894992b13043044695ce631abc5657a6f29ec3a7e324258ae6d57ad646f3)
(packet 8 8 13 0x28e226771d0bd91c544be7625c3fabc2c4b9822956a2d48ea8432abe462be9727b6315e8f9942d4fe1fc6f6086316a6f4bd5d9223e790f24597a892da58e2e52451ac43cad63e284a4a5d7a56c60d24a788fad9e55f2305ed05230284feb12f69b4f0164feb10fec15097b47a4bee2af310e8583250f558b949464de02e96a6fabbcc56418e3ec979d0485c652e284acad6abc2c5a85b5185ad045096a5349ed657a6f4bbce6e5b4534a7cbe92f37d84f8accbcde730912244937a5c5fec627ef3bdabc6484fd056a5642d81bd2e5b58d354213e0912cb042da24de7314f29f7f37a5d7a0c625ceaf357d24a7cee471b))
(packet 8 8 12 0x44af44bcecb51671032257b4b9196a5b05a99448cc932c867607ec985abc3fe2a3dd2f9d90f5ebec5c850a95155a88aad41aca0c556af3819193fc3de5f3b5390b0ea0caa51d592f357a2c20c4788f52abe760b643516c97984bc3c8b12eaf85897a5c4ec8913bb4c765ef722df6930c14584bc7c27a5ba4d2e465249ec546b1155c84b44a2d6a16af3115b691f29aa38f3a79ad3f231269484557244ad5e68b81919246af1724663e971fe2e5e61f489a4852a46852e55e08ad05e67fa263eb5091a2e1748143d6d192da86362844e81646344a8491a762a12e6313f9793f7fa1e36b10c6c116291c0df6a3))))))))
(br 96
(br 129
(br 107
(br 133
(packet 7 7 9 0x51c3246b2b8acc3c486de8364d6e8b06f2750e14a6f19c5aa1c5e8679189e94b4b297595aa3cd6c306fab84e443ad6b3259b8b6d841b6da90d64b6cd45fe9e16eacda6af3d8c92917fa6d1c1e6ba5e8a1a6d3e469b)
(packet 8 8 13 0x23c4d8a37d91926ca9a32fbac8b11063eec28b242565f69b9dadc87a320bd8c9ae961928cd6536c306b01af12a59ea0e76112ac86b52cd62a56490d2e6e0a5cee530d12a5a53b4dc85922936d0c49acb3a1ed33d17a564aca8d124f54b564afcecd60df5753c9e95facdac06bb6a2d4b4b8acd632f318627cb3bcd4630ca3a8eb219ca7bcc29b5951c4945a9d7074f4fa8cd62ceaf9d82335957c0debe5b4fa3c27b5959cb6b72ce534454eb61026a5e9b4f4fa8df652c909f66f28c28eeaf314628c9ea8f7b799151474d0f32e9469d50827a6b27a7dac6be8f28e4a17b5317ba6d1c4697a18c677dd7d6f59326518a327a44ac5e61474d1469d5095f1ee58dfc2c45888d35d2ebe8f28e4a0c64ea8c3c886d34b257cc6b15bdb42bf2117fafcf5e60b7470c75f5bced3723))
(br 97
(br 172
(packet 8 7 13 0x15725e87059508592329537887a6e5b4389547c2c97a4643cabd2d3a8b1158ca1e23ca7a1e9ba1e163b16a2bea5cd54d508c92af8b0a6d7e1e8f14d2752a13721d7d4743a865251d0f3073785cac21e1652c3de969f9189f6484bd1a4de7a9f0ba875a820f6b9ac64909478cd7c4f95e2f49095718f2f8ad3c55e2b2b5a94f26a27c875751e334b2ba21c469235d8584386f94c2e9b3715e8ca0f23509ac2de46838a348c2db25a5ad51e2972f16fc596f238f88d045c8d4643a0e7d1257b88c99d0ebd5092306751a3c23c44a1e96b52524391ac910e174324d287468870926f0c67b51a853a10e41cdf192575f092a265231d921ee63cbd6b4b29a233259493d08f5a86f51c9617370f7978bd8394b47c8cd69b)
(packet 6 6 11 0x5ac9acac9189aa1e164849ae2c79a86560aba862b4b04ca84c90c78adf6972f26e43c2ca5c8cd64bc19d923173542e326f2173720e135c59acce051d2d426763c8d374f))
(packet 7 8 11 0x10b035a7d2e0d69b43cbc8593526e6b4dbcc27a12ed124357b49ad4a41c41d3eb9458909698c89099d3f5727b074d93d5345c8a57d8c512295122b111958a95068b2aa185afca5f64a53d8c82c321a6d1c51ec24869b6f10db09555664b5f91a6d6f3b0fb518090dad235597921067b7a446f91a2d7f27)))
(br 105
(br 94
(packet 7 8 10 0x1e69f28c1bd3e7b13a8f0de519ac1467d4c81f5466b9cbfc2d83dd6c2328f939ad46c306b9a84b9ae0e27c8ba1d1214641cb8c54d74b7f88c9f47ba7c489468f0f649c93dacd62ea1d86a105f146879c88f9420a363c8d1f598a85a6773d10e146a14ed2f5917d8b93d82c566220a4dd1e2c505c08348faa3a4c55fe9b)
(br 143
(packet 7 7 9 0xf3105555e62b35d2bb216492511b4d91a6c1b4284f6977989b0f73b91ae4508de31d23478508dea33d91911f2314628e467ba58a70b535a3e5629b2320a3ce735922e5387f1e53e1472363c5536c31464a8a6a8d7228c952984794d4eec34b172456630544890925534cf3708d33851c54ff170a68be7b51b1c4aa5d36ff)
(br 157
(packet 7 7 11 0x9707b24e11327458894bbfd7e15c8721a974dac48683e92d722e44ba6de614c29a2c5ca6d0ea70975c843a9c973fd128c8869ec3ccc61750e10dae984973dae445a9655d2790bfd7e2fc46a1c974da841124b4f8873d89cc8c919699ec6d3625c539352352ef313624f234b9ec538b50aac6cb2a74d89b2333fa385fc3e6a875c82feab172730d46dfe85)
(packet 8 6 11 0x8b22e2473586c9c4f845d557eff045c5c45a6e6245c2c637a2e2eb993845c351b7fd5c3248ad1de63262e46c4687b51d36462cf354364e1179aa750d28e8b8b592745c874b9a822d474d91c558646c18f4d3ac545c62a890f60fa874e92e296b5a2c4e9662a9b10e26d3e1a51622c45a1d3a3ec4de2a5b86afdfe17e1174d90bcc5f8bf4fc5c7992b8bc9c22e4e1ec9b29c49cf69779ae441d4d908348c264a76524ac93a7e2ec322e8694d8d883cd50d2963152f4d90bfeaea1))))
(br 97
(br 138
(packet 8 7 13 0x1591af4b43c52487cd6db1922e25f6dac84c9fc465724da7cb6b509bae93a484242b94690e9b051193e882a454eaf1364789a48823eb25661ea7448a7839a646ba26b31927257d6b9884e88797512a7acc15061126b0d69b4682b323479ac3fa7c224d619cfa1ad461124c934fe9b5aaf48795356c1e69e1f4994dd36465b45d69f3528e2b71f09ba3a9f49a689b5ec8eb213717018e7d51dd69b232fb199094f26a9b29e1336d9a88b157b6986b3199788cd6447a1ca30a290e9a11935b1caec8eb31f2729aae20f227cd72b2daa7cbeb25366e2432f2b2b6cd6335722eac8891e56f0c7a78ffab975939ae6b49a585c95d09a6b90a340b7486b34d26a742249a29f599caf60aa1)
(packet 8 6 12 0x869cca69074653b5721a29a53483ab9f4e6af25e1374da85464d64f1f0bd1a31f8293d27b05131ae94d9cc7e460d1a6c8c1a31f4a88fa254247cacce437c9ed7053d88fc8c86c15362b2bd20a2932f938284d7270baa85934994c3426cafa2c5c24b599784dd34a6cbe4609b46d644dcc54582c7e96f727a536964f48ca1634441c66974530a4e12398a65590aca9e965653130da4556624aeb339232828a750c29cce087538f6b2831435397d4196e9652c439466185e057a2574d51468c8e3f0f))
(br 121
(br 99
(packet 7 7 12 0x9705f5fa943aa9c535f6831621f6ff538689ac1656aa752a2c7f94e418b516ad706b6888cad54ea545d5c0961e4939ac7e43a2c8a891c55128ca8cfa1f6ff8682eb5c9088ca8cfa9914fa6a1aa5aba84518ff0977db5e2abd29a116ff8685f9ec5a92310f193ea2e2a254a7c8c3150d3dafe36af)
(packet 8 8 12 0x9ccbc91a772108516990a5d36273599b850d2425e9228d4253e769b9182f6b253e5f497dd344594dab897d6423703230de975e8a789727f814dc8d5e55c359574dc65239dcf42849f5192f1bc4f4ca9f458b8c5e925640fa8d286928fa8c9e959a49498f9211e4a350a6e462c4a6a8e59ca7a7c50a6ca391d25f6058d26db472af7d0abdb56b4d822d4b6da5cd443850a8e9247d3a26c8b9e8509f457a0d7b598cc5425d6d529fe3a9371fe75ab848e93311f6469fe137aecc4ffabd35423fc57e8b171ff57578aacf457e427b0e614a2b9ccf61ac1a2952ba6d2f579d882cc425d72ff1ff492b21795cd35fe5c5599894b22e2aea3a59477dbfe92a10ff3151a1ff4b868265ff0d2cabe2abf))
(br 125
(packet 8 7 13 0x91c6d270c3d362aff22a2471b187a6a36ff4da1448def3b09b8f89b8d8a593a161175f1054d8a38f91b0faa3a4c55fec714991a5247c428a7d26471b45536246a35c94d11651cbc12f4d5f95f8291614f4de925ed3547157f9390869e486ca52e15f8f8afd764685246a7a5d36f79dadc5890b878b113f919fe54e5f1b0e691bdd3616d12e17b4fa6da65e25ca7a7b4d12fa6ce49f93da7d74a3919ff1b0a3c1a9a026d1b6116ab15ed64a78f2519434d91c569208b5bc3e76d7)
(packet 7 7 12 0xff4c4ab891c36624b27255c979e8a153e8a514a7cf44bd666e5654d0a9cf4b1c0af44869e53ec74991c6c918b1c8dfe27b392f61e22f31121a6bfd371af1906f8b95916f179b8638595bd364645c4d8b2b704d98d6f236b87313925f6d58e9b237fd242b24bc8d6e2dd4f7faf47fc7c0bd9ee6e39d161626eb702fade6f458b9fe2c73909b98ec715137ad835adec78117eff0bcc56934f91abe36a3))))))
(br 90
(br 129
(br 145
(br 157
(packet 6 7 9 0x3dc57cd6163675793d0afafc8536f310779afc1627da3c5283f57a0d1613db0dbc27a752f81c4865758abc23ab1b4cfca3925afbdd36b7)
(br 142
(packet 7 6 11 0x3cb5e9f5913fae8b109fa6dee895eda45d45bdbc6bd3cb78d72b2b7afded3613daf8e651b5c28dae22418d135f4daddf628e9909947b5c4b9bc5eadd97610b731c63d3ca3ded360bd4daddf617ab712e5ba2d972f0bdb5d360b157d042bdaf5f0af6b8af63d3d96f3)
(packet 8 7 13 0x584a0d748c8b19caf44e44e64b354d8b77d89ece458cd5975f02be0d629e82bcaeb16588926b192be96f30c718e8fa585767ab76584f4f28f136c713697bdd323dd7a13db3a8e26c9ea3ebe4f57b15032d233d4c832d629d5ece45753a13651c7e963ec264bd9eb2ece4f4fb1f61e4af4da3c2dd3a57b2ebf252be27aa3ded364f43fa6c4f51e26cae9d10659c9615d62af65bcdaf5912f4b82bde657658c724265c1d861e41bcf257c94242654ca8cba8a357a9603f41abd96f36bd3c28cd77d82ba2c45a3c489fc3faf4a782bdbc4b95f679ebcd9727)))
(br 138
(packet 7 7 12 0xb3db5452db592b259e8b4b2aea285ca853da789ed7c5ce1cb5ac2afac86ba744653a2e557ac8a3a7a8421d7221d865745c86b8c8a344db455e7b4f6ba2e97352f251d0e15ebd4f5ae11f56d845f8ac962cb57d9e8b4127e10f4b45843a2d9627a45d6426d8f4b61cbc566c25ad961e6cb566862d68b1e6afabe7a1ae9f13a1175f3cadc45959a3d0df71d)
(packet 8 8 12 0x52c93c349e82bdaf3d8c94f86bcc15f25ac90dca8c751c57d65e620cb71ae92abe770b11e22d6e3dea61ae9b0449c682c308f61a5e22c459129b5b98ebe07e9f1eebf13622516b79d86f049abd7ec779c740b18cabe764865e2dcd7143a7abe1627c126b95f844a6d6e6306b65bcc35c4dadcc64eebaf70c62ceb79d8b179abe3a9711d9790d2ce26eab1d7988e91d9dbcdae2329dc2ca08b8ceeaa2ab3baf92b12e13689afb26ba18c64a5c8598b24b679d96b9582cc946498c4357ebd4da26d31d5bcfc52cba94b296afb596db3d068a15f3b92a425a493c865f07)))
(br 105
(br 138
(packet 8 6 12 0x56c7c131b4a25f68728e033c14de892da1fcde998b84286547c45964da998e8589254c8a9cf513312c263823efb4b9cc7dfe9b0269ac134da9b5e83f851d84da9b8f89888299c21ccf3103a99d268f4daf44151e51c7d1252c9295bc0d64479471f0838fcfa5753126b45564334950b0c48e3e29cfa32c29d261fe754dcfc4994e632c8368b29313acb20e33a6cf20633c9f51d5088fbfc47d64328393a9431d4cabc234498eaff1fe6d4d823cd65151a571174d92341d174c9bc93826c8659a3a4c17d1a4984926c1e68b1736a1d9645c47d849aab32114153c142d84dbcd4e7f94b103458ba8e3eb9)
(br 66
(packet 7 7 11 0x49cf321a8dbfc828f3a29727f93b5a4f78e91f3ccff44cfc8f9479385f1929f8e9455544db244889910ea728d72276874ddae2e3ecada2ca288ea86ea183aecee7b1b7fcc445e7a24c1b572870595ca343fea73da2c1c5e93d8293d8d879122991fe89059a086d4cae41128f488a31468f5c86b578c73dd375b08eae6c223b531558bcf6367fae8ad95db3c9c93abb051feafcf67323)
(packet 8 6 13 0x9da1c4788f8fbfca3889618add5c47c7dfe21c65d162f3115e466ea23ec22f45ed26b63cc8b23a9ca3e7627a8f65c8c4d5e624d962bc48d5f3d358485e7351972345c1c83a465f4ff2c32313165c1e4220a8bc8424d725f08b23a8fb08f320a8f11e5f488a732e4323232a48c90cb45c8e430793891126b91720de9bb5c5c284509727f2882ca6d62ff02ca6d1a1d5422bcbd488a107f8ba6d6207d4c44c9fefa47a6c4c94ead1973d28c8e723d24e438a9c9d867990511f0d46dfe10e4155e23aaf4c828d324d50eaf5c8ff44d767e21c21d464cae456542285725f093c36725acb59fe2e3ec4ee7b1b7fa266217ac33dc478af3cd2c9cc6c53857a9c29a7c9645ca70a648a7c8f2dcec5751e11751ae4decb919312472511b2cecb4097b3d0cb26b271356055e599ec860e61)))
(br 123
(packet 8 8 12 0x4bd454745b81e56f418b94991d745c8bd519234d84eed31d4998e46c9889dd851b918bdb4a7dae51426e47310c9428a7d752f1d5bbec878974d8a994c8292183851c9c90882c84de97b4cbc58676989312f4ada4e089b4a96634151c5d0e224908a522f45988af1129b294868523a0b4d162e234358c3419dabd92975b8bf21c8686f82a3a97090ae60b0713bae82cced4a54d5724e8f82cc526cb0bd9183262f455285ea248f88ec7e4679262cb1318293d10e898b92f91d2cc21134311748eb62475ba4a2c50923a489eaf42f6d611f44dae3b370bd9e89e9e69323ad88b0a550abd1f112bda59ac45d055f8224b68714a8ba5b2e4ec3)
(br 135
(packet 7 6 12 0x1231455793b2773149c2c9dbec8a87f91a160acc54766727213b3998c2d7a287158fb0c938aec568e4556e2bab70b78ad655f6189dd04a0d145ca73150b1ae8adc1656264aaa72810d7224de295628b9e8b95fcc62e45c4f6aa4ed05acce419daf5d858aad048b9af3d262648acb5cc3250d7acc54578894784595e53167939fc9eb5cf22bc6ba0d621473f9aec351ce646cb)
(br 138
(packet 8 7 12 0x8eadc449054d882a6e3eff1f61ac7f8fb6baf53a10e4b5785791d2be0b2b149a0c6d2635c93a4c909432570514b1923848c9e96a10a16bd2407d9087d389648e8faa158abd16f305d2426b24282d25422649311222536bd0c20b2912e86722c9b438415590e964063accbe96890fb1935a853a09621d169908b4390535a855ec311d82a4e1f6b5c156e49c4652652d2743a74a0c6e5e29e6b9be463ec50b5c528a56be1c12e4394c8c9ae4e15ca59394d5f6876ba744392204b4788b529656215c12e47274cabde6cb)
(packet 8 7 13 0x4c458aab1d23b4525e3263a4748fa9e8a972463263a3ed2306bd5e3a97c184cc744fe3a4fe8b835f92323a93049a4468ac63a97acd745068a42d1fac8d797ce448c489429725817f554ca943feae974991d21a8ea2c4ad2e23aa52573f41d16a10ff4b90d0b4d566f1d52a4c93d242957e4187352d0704cab4a72345abde62949313583abc4d8794be461371d5289aab60ea16189921aa514986c8c828610a55fc3533310a510d4ca5c5f8914ba1e5e41c9aa5de622e472714a798aac2e620cb5591c759721))))))
(br 105
(br 138
(br 92
(br 143
(packet 7 7 9 0x97a09414288948481a6c144fd360f6995791b14d44bcc4c9ed2e3cc48d32499235752e6342ac449cb3a9de629e4652cae921506c3377f8cb0297613f9649a9b8ba8c91890d84aed35fe135b3967a0bce4e57452e9a828892b4c6ff23a1625f3688d40bcd2e1e665a5c65a8c618970b2490ea6737a6e2e79)
(packet 8 7 12 0x1377f8939ee475b1ff1b12146a7a07b5fa3459eb73d918adcf61a5915ba69471373ad36466d051c8e822bc9714f9ca9aa0a8cc23fcaf24e1f6ff43a8c226b2a688d918fb7fa5cc628c1ad4685478891264b89ece533051235657ea11363fd2e235122b74d919b40de1ad333d46a324c4a9cf60a85c0af447931263810b28f162574b2798292729f4729e1053cd3d2e6f918871429710e8b15e02517a1c5fa1a592686f1ac8747a145791953457d1f021174721c4d9649a2bd1e6d09725886a6cde25c59d2e6f4589b14213745a3a4f5d434b2797985fa6c97247810794b92c243314d9bc146a3dae6203797cf2592c22c6d21e6826da2a1e2ecb))
(br 87
(packet 8 7 12 0xfab4a743fe724844ece60a27429d236298ed26914e26cfb19149938cba289d4344e91751cdacb10e4bb14a628c28a9f1cb2cfa7911729ea290caa2e230c5d6db174e956920752053a3ebce3205991a8c28cb114d91d6433690be8f54648eb3394843590e13561c8423c877986b91d64c6613485f8c340d34475e691d6411f40ab58665e54258cb0b2c33dd1c2750e11d3d9843d90ec33194913a23c7b56b0d02c53ca842b49b9c89b036a8d367b9185b4a13c8319ac56cd6a39ef03235f9051233595a614e57a1261427925cac1e491c94a12887f369ac0c2a1358bf15aa1ad9ed861e53545c11e27aed1c1e4f60ae7b478790f28fb0c8ca3947a094720a8f91c759699)
(packet 8 7 12 0xa395951c9fafc29341838a1a3af5e615db4dacbf089a9942bd8b8bd2c4790c78f88b98e6d65a663a9b105112a3639391e56228428546c707d15a9d5087915aa162ac4434933c93111624369359751e5f6555089905f2644ce04aaa112e49855509e536bfa484dce41f49bb4843cf4bf4689d82a246289d27a8d92a645f93646c34a25f628c4cafcc2a15ebfc23ca30a71e66d82946ad8f84155a6d2757a50463c1436836a3c4d8b69f3c879c14a5a8d4f1f0fe5f84d9fd3e06724afc3fa6d46bd4c85f88f18f5b8fa8c1e6839ad4e26c8b04db1cea8f29d460d2bd4388908983d257e9d04d9d5021168924f214f8555f9e542c3)))
(br 144
(br 75
(br 87
(packet 8 8 11 0xc513656a1a3ea3418a635685cb151a250713192a324154a6c55689f3ed744c8c5469290f6adba85698c9195b2926a1e4fa0c6b986a34aa3cc933fc7fa775b0cb4f81aca67b079298f6c531c8eba9106350907358871ed8a1ec816584d95c7b2ba9f27618aad284f60a13dc8cd66364a746589fd563a4762e1293d883ac27ba580fb7d3c905972726e539971d918c90b13cae44ca342a91a757f95752456e930d474ab89fc7ec33523621b67b088dd3ed258569add7448ec648ec2b4d36766d)
(packet 8 8 11 0xa106964ac45699626acb8b856b2e4624cabafc56b2e77271926583d9e5422fc79a8494b2c498c55e6ba9494f29f29b4ced231d0692455a1362fc799dac41ee1a4d41ed934d8fab4568589e45548e995fa4ebaff13b9f91d10f5b236ff0ff3b319961ec8698d422c51724c56b2c8ea1b3b0c64da34534d650856d341855b3b24c338baa1318930b1349273b15a37926cb45d74f229ca6cc429981a6c349a961a689b1f1355348babf551e64ee2e79aeb2cdab9))
(br 48
(packet 8 7 12 0xf6c30ca91246cb09d43652535861a4997fa844ec50b152241d1f61a9c32c5f99723938a124c56d0750a2c48850afcc7349edfe20ea12b71f61ab40fe7b0653fa0e9321a83a1d421268f9ed4629c1fcf683a4c56aaacb23a07faec76b2a148814d16a713f5354f1f08751b2cdab9056a7eba5568e2658e9f83dbfc1ed972783851cb7271328ea4f8f11d8d87f6590706d3fa64d6244af9275669632448ae4bfad9d452cada8d5993d9c1e493afeba4ea84f7810b66583ceba5b32cfe15c532b64e559b38ac9e6c3273dcee46af)
(packet 8 7 11 0x32c65afc65a8c61a7c4c8be16ccb4f85f942993dabc578af9184d5428b56c1c5789f658af2852a55c82bfc9ea9323ad90d246af1e68baaa15e7b27e46cb129590c5d84bed6d5e3ce7615e7b1629f65c8eba9121a41535838a713ecb19618a5b32d3e08114e754891d4ca8cd62b60af67aca4435a64f6af919b447d8626c4d905565725f0a38a343a6d629d9882c536cb17253cee46063c7ca1c0bfc538ff28d42535972314d7fc1c2fd1a2faaac8d962470d50883a9d3d0f6a34e865a8c2fb59a6ae4db31a59470bf65c5c0b943b2de67fc1c1e6a79d88b65c8e4e3d)))
(br 156
(br 66
(packet 8 6 11 0x4349e93b4c61a47ca17fac412f2b06b4b8954fa264e27a9b7faf45089b4f6363153d2764eeb7272768d93b27b1bb4a452e4f4b3a0b3b20a9ec9e46af29a236f313717b588726dfe24eaf236458cb5ea8c7ba6e4628c9b0819184524ebd14787d34ceaf1361ff8151a1cf61ec630f65ea6c1d5468f126a744841676a6bccaa8a3a6c5c938f729a8cc1676934d482a7a4f636ff17a8f93d7f89eb2e4e20b5d1ef4d9dc8d2eb9)
(br 72
(packet 8 7 11 0x2a7270acd7de64f5ff1b24e55502284284d6bd7fc5c4ee1a7f93b828ff23ec308751ae44987fdac5098d3ebd3081eccb4dea7271ff1f0b9799ff1b4bd6ca393d27b1b7f85edac659752a73d5e8c32e4c77d8b8314b986a4cb5a564493b87af60b3109da555e136af08fb0d2aad0f64d89b1ed4626deebd1e83de770f032efb67277558bc9e6a2924dabc1ac8fc2894b142da3d5a4ed36bd829592b6c3051d4c1466fb3d64c24c4aed552ebd17d93b2e7b23)
(packet 8 7 11 0x8fb0c415124f5ff3117a11ebd618659ac508ad639ed5f23079568c503ca3d861027957ab4f64c46188b1ed5b23508bd15b9a8469434d8f8a15eb0d12610ff8f87fb1e3626c46d36b11364f4134d29b5897e62116c717a27a45eab3158a6c4d94b26e3ec320a9e863bfc6595b35c9f0259c4dd643f8fab12f8aca047fb1c32e7a56d8f273dabe463d13d5e856ac45093d4daf5fe5653d18a205965653d8d9255e97)))
(packet 8 8 11 0xc323e47d8731197071864a4c91fe4a54307938f41fe83a1c895f850883d257eff5888cac424b2432cfa3fd430757a14163171e71d4d8ad41c2857e27b5d58c6dfe30679da5071622c424cf5931b57a5c8391f22ea49538fcc49ec1cb5a52a494932e0e3d9389dac49ad244ee1e4c6362fc20ea757b151a4ee3b291968e83d91b43cfe7641c9bc6de65ad078bae50a475170cbb38cb476d24ec8eda6c283c9c4ed2627b495651a2b3692b75f9488f9315fd7d3d26e4ee7f59aec6d2e91))))
(br 99
(br 138
(br 80
(br 78
(packet 8 6 11 0x10515945840b0cfb7fab43593748d469b1864145357efb7f8ff1f661a6e4620af317a9b9c9642434d919313fc918871aea6c3828474a5c9de613621caa4361c146582fa8d3723ac882b0c30cff51ab48293715f23518875b4b29b9c9a435eda30eb235cc33e8a284090c40db6b2552c879c9c65a461350edb5e6d7087165364585665e3d28ab6964d6c334c640d36d9cab230c30d663226a2f6b2c33589b5f8f32dc33986186677989b21ea5b0cc681518c32fc4d4308b3598ccbc06f4b7dbfd0e89)
(packet 8 7 12 0x525817f87fd254a1f6ff98c3428d3246451a256e28d0710f191463fd1689589f4146bf79828cc6b72c6d31d1fe0de93282ac9557a0d66f21c9a8bd4d8c35698ca791b5e966721f69b2f457ab421e961febd82d24518ba1ac7db157a086871fd5b593485eda445afc2fe3b3723632c7fbecc3568ff5ea1d129111d7988cc14828ed8610e52bcc8cb0cd63fc5ba1c48a9a2f50ea37d8d74759610e3fd46fb9f8c30829a519619ac4756e21de6cb578978bf79a4c5e8891267517a872ca8e363fc43bcc8cb0c2b44cc15e64853715b0561d5c498af4391e1ac8752b2d1661))
(br 130
(packet 7 6 11 0x2bc974641464fcf61f4ad45d249fa72fb7f823cd2314daa72fc4eb2d5eb10ca13b1d62857bcc8fb0d5a186931fe316eabd0bd2b445abde620d8669a48af2b420d86bd9ca44a78bf7f8525ff1f2f5f60c2bd6187f9ec525fefb9f8cb0dab12b51617b5905ed3eb31d1165345fd25f6ff15ac34e95e99)
(packet 8 8 13 0xfb798a59615ebedfe2969129b21918af0af5385ea0d3aa324248afef2991fe878819feb17dce46583ecfab19c87dafc29cb1ac92446caf3ece5322ba7d474978fb4be1b3907d918fb8ed652265272908a751879af503588cb27253e9aa38785ebfc2eb47565223fc9d25c6544a8c6584e9aebd116cb7988914b4f2932729e1bd3ad7918bd7fac5f65344891d1971b5292313b3106f48851bcd4b1d29226d7aff28a257f6902f51212281bcd6217a65c6d47234b8ff23a112b742996136995ea8c3fd0a8f8576ea5ea8ccb8d8ff11d49d1ecb45ac5f629452a442456240d3f568ad4354a8911d1ff314d8af15a86a94c22b456a065ec8c52b2c7fc3522995fd04618cb2bcc34c84ec9c6b91b4953b595e82f5aecb15a29d3ac3978990d741ac42fd5ebd15e224c2ad0bf578bd618bd106b16ba75e719)))
(br 144
(br 78
(packet 8 7 13 0x7fc1c98b2c50996a31fe16226d47059889b262cb91ce441d422849ac7d862843dc8c528a543afd9727082d2646295261319cd5de62fc8ebcd056588b0f6af24622d4221d7ecb9386f136ff16e414a7c8dfe5f23a7fa9426e0a7b51a1424e1641cd623283246c93d85fd74829270b272f314a20e83107358f73db255e29b0750b0eae0a53584195b053db0e3e48c48d5e8309383a46a110e29662bf659840bf959ac9b1558e9ed9253c9ac9e0e47426d86a104193755649ee47032ae10f69498ad0d734ce5e62471d49e0621caaa948eab48eadd9697)
(br 66
(packet 7 7 10 0xaaa9f230ff91c144c90726d423fe0a15ef364d34949890d758d34518a34da86462629b829691231334d51d242959632e472720aa68b5989a6c1533315fc346288b5f879cdc58c8d42097142a5aaafc2452f05948a6af2a31e73714f2b6a7a8e9a58450d3c5f8cb41d56f3232aa554a6c2eae15591abd97054c84aed35712e5294f2464b4dc0d931d)
(packet 8 7 12 0x2724e60b2312e22d4a142ff8296353c53e0665142ff91d3425d6209957c8e4e2543dafc2934d5f8b1d26470b7f9550c90c2bfa68ba5552c342474d528a30a53e87b8f88322d4261ac8c50c9528c5c098482c7c9192e12e91957022932352a85fe0c3828f39ac1c32e1a3ce6aa515e186af458579ed972393ab491856b24568ad649eca38adb0c8cc22fd2342ce62dcb10bf4c8324c262d355aaf2aa3cd7e21693a4d92a50d7588bf5293742c4dd5a5fbcd4297ab8a7a9452861da42b49b3dade9ac904dd1e172381c74529279481e58679d5e3a4748e96ecb0c35684dd2529868af9e7598ea86465649908750cd41ff69a5893c8e9248e530d1e63cc79d6465a069991851ab29908d8f54b29aac757e51c1594bcfeaf1d0972fd62474ad5092311db39855ef30af9194983b0e0a91)))
(br 156
(packet 8 7 12 0x1230f791c6c4b832ebf231e698c348d8cb346474d588f321e4bac57ad714d7d8a197bfc8284a9465e9a44d9fe4664e7d91abc94a6a4142b5870f11bac8ff7d88fb0e1e89a687f90b37bec42d362b30b3fd12a121f059886bbecbd40c2be0a2f4cb87837db606830af6b91f40c15a8f57c9cf67f9e428eda938ff568ff116c34487fadc409fea34da864610f136695e8d158849ac491c3e6ad725eff4ba74878ff8d9290ff8dbed0f0ff8da5eb63fc4ae1f0b12b87c16622621971facc3ca5bdc1477da58bd1f66d142c3acc0c7d95357e0642c65b5d2787cd49896926e0fec35ee054956c164691)
(packet 8 7 11 0x25f1f0896183dbed0b1d093ca43d87b5babd970f1fe0f7649ed5e3cc50843a957ecb089508a529cff5fa8c8e9e6475fefb428c926d1d11264a3aff4bc6c22542147591f64ae1f293c90f09b5bc7592232f3061dae1e20cb6d4e332983c0c42cf323b0323a43d961f71d819e6d2196bf2b50723e87cd5052165a4b1beebe40de682c76b24147dcd692186f7097d563749052a1c2863a938d91b7d93115d57add0b87b2c216bf57859ed70f83c0e5291))))
(br 123
(br 78
(packet 8 9 12 0x7b0bf52857c74f6cb08b528ada071d3db0c2aec38ecdc5b8bf30eb5ade5629e970971cd365355f5f3d857cde8f87b659cc83a9f2761c149b8d7a487b1273dd25864749dcf48ea767b81c8c8b89da4df62bf1d819032524a54a3244292f3b40e3afb5b857cacfb15f0512e0c952a156243d1d10748ced7e931224499223b03408afa1f2921f2b206912cadc6490543d623249724eb123e879d864c74815b9ed9647c64c0c25f1f4488fa94d64da9c949054a445d7e47e0b5b4490332c4a5970f5290f83a44131a3d2e1e08fd7435c0ebec98e91d29b1f829ed874509f9197a14d51d5f91bec82a46af5b8d729a8bc3c57c975b81ee9a8157c159611f65a630f050adc6398865c5d1305050936bd2b27b2b32fa58449a34d28426d7b05adc8d8739)
(packet 8 7 13 0x22f4b117a5b2d0308dcec408d71765a5c096978b91761d6c5b61e82c1c9183d91782d35960815bb2c06bac9ed872348ce43985350aa502b4a635cecf697658a7c7453e3b4d818c34766e05ae9a7b9da1c22ca6b723e83b0e0a2dc4756e2debe9b24e41c8e94dac9eeb6c391c848ba6e25eb77d89bad64deb7276191d45c21e5efb1868bc3d961f71d81882cbc22447e82cb20b4f5c9af4d0cb82cc453536535af2320a3ec2e50f1b978cb8b85ba0b2fad8c320b17989052349e98c57b5c17b05adb0e46919c8c30a161c74566ae988535722fb5b8ba5d970514dad93729b5b8d8d707b39b0e924dd6781c8e42a3))
(br 138
(packet 6 9 8 0x2ce1e6b214645d866a1968328a28ca2a1edb4ba389b059eb3072cb2d7ef329e53c79b5e96524f328f4d28e51c79d9daf5909927af3b3c742653e1e657a38419e43592515cf29f6bd3d9723)
(packet 8 8 12 0x28ec92330b16e8581e6bf83965972926e465379f92943e0f2b0cb197298782c653078c8879a258879a5d35927b16b4942b54a83ca61e3cca78f321d96a54fc9d9e7075fa449d9e62b3372b34f85894c2c61e9e28b2b94c3e9a27b5f59c2becb4f9e74b28e42e6e42ccb0ae5ba6cb39a2c34ed6459d972713659d6f3b91ce44f67651e16948aab263a42c79cec2774f64c752e02ba2d9657c346d23c995ae53c8ed7d2b4b8a1c74af93ba5d1cf6c9a694d49c65a4ef38386b1e6149a6ced6e9b14da78a10d75f8eb2c3cd0642cd61679dadd1620ebf162b74d836ac43ce4e5369e410da29b61a782c26b4f9b63b5f65994197679e832ecf49bf9554f60e4f67215c8689b13ecbaea5ca7927aa93b9e89dca61a8db0a4457e9a2c29b9d98659c27b074ca9b4f0284af4735c74b7ace5beb327659ee4721))))))))
(br 130
(br 144
(br 105
(br 92
(br 101
(packet 6 6 8 0x16241cfe262f7246c54b9bc4c44bcec3152ec93cf168728e13b4babd8a3349507f66a6d627b1e649cf649c93cbc21d1e2a53cc924ef30fe54d1e0e129569bc2b63f3b0be0df8b54bcd2e93)
(br 87
(packet 6 6 10 0x3cc47d3608c9f526f3959172fc54525fe45cffb5862a56630ff35a1c9da4cce4ac8726de6971e63fd37071234b90e315fe0d6930d6992350224435a4d527b)
(packet 8 6 14 0x46a9c1ed5a24ef395a5c4b8f30f6c9988971ee760cf170c137a5dfe9b0a926d9e7b87ba6cad88d67a9e3e5b06b256875489b1370d2cb316784ba9c1eeb6ad1e60d6f34bcac1fd4e4b54d98833c5c5f4de977fa6e3e136870874d8ad0a6cd4bac48684598d2ea79d9a4a387fa8cf30b3864d269e9735cbca48cf93947838bf1e69735dad161ec45a32979d89d93b0f6ad8fd9c3d99e5391f0414897e56bfd2f570f60669bd5a7b678568cf4d7f94d5f48cd965e232979dc9c9fa4e7990d535fe4344b65e7fab51707ad8a4c55472d623e7522d4ecf05a9bd165259ea3c1c19c97ab89c8cdb2cc50e14d988cdaadac536622cacf25eab5793bce5619e791223d8870b29167ce4a496b1533483907379153cd0727eff4387519e19e0f8b53aa53693)))
(br 84
(br 98
(packet 6 6 10 0x41c29d9e28d5a3fc19f578ecac4be1b0702fd6cf622d46ad49a44ada3e033d6cf6ad25b070ce1571e99ed72b49b0c838cb1872b0d7074a88322e9da1c919279d9eca6af)
(br 86
(packet 7 6 11 0x2ca41efac30f632d16cd12e0f72719e6f61827e4e9d65891a7c61a9c335e6935789f0cb8e83395b93b3ca7c1d86932cd54618af9d9224fc48c9c62d9e26d46106a7798f705dafb1cf6c3ac84ba7f8b668cf1e49b7fc7c2bd4e15e7b19a6f06d8e9c461a452624cc33fc9dc744ec6f30d4e116c349a446790722d4ecd3089309357cec1ed9eff2760daa757c744b89b6790722c33cc29353b34eb0d)
(packet 8 8 13 0x2c404fc9eaa9d434e2af09304b49a1cda2bd3a09395a0f8b66861abc053b3893aa9d476cd8c81166966c6445c1c33498bce3249cf322e0e7124e9d93b27693638679a4936689fa4d5e6586a9c2e8ff4c460b35620de934e88fd6531107aa8aaac4753296b4952b13a2bceb551263a8a3a626f5899716cd8c8a718e9318f290f7126a71268736ac4b59fe918c72c59e7514e30d261ee6d5891db48ff12961a4d9e7118e458cf14667ac4de276692bc8399e93539961a9b07921c939ed3a15e15767a0f5961e2c61bfcd219f2d4895515593df4aa927bed663225f6549c91cec6489b9d84dd6dff8115ea78c33fd369112f55eaa2f33ba7c7493a7641c7fa6f0216c3aa6d224bd5756cbca774f8ee3e1a554968a751a6c4b496a2d866127e29c9da1cdab120e1ed361173f0f71f0cf9fa4d860fd3b0f31867f2d43a766295)))
(br 88
(packet 8 8 13 0x43b34668cd8c93f929f42457e08b64a1d4e4bca6a933f4b9370d0bf7f88725c7bcfd37311923dd4d4d89f25c4f96c13f3b64a9c4ed4e4bc4bb2464a049a9b6684b9a48b8869a52e9b7fc7c2773125e98c9d224345a8b58acc5362fc629495f8244b25f2928b56d6c9c97e4fd5b3b16a454b5b4a6dfe4ac25e326766d3ec641b54e9b0a492b9f9b54e52422e5ea74bab59a9310d10e1e87d10e9d9c8a39f62b314d87b262f30de409313e9551f64e9f07993c79919a3c9f168766b2c919553360e24d292470d18a20eff3e9791a441e4e7d3353325388869a462a5c1a57e43536ff14e4fc7fc1cfa26d231370786b3692091cee1a7d10624c9f4d89da4c1f6766353b3632af)
(packet 8 9 12 0x13a9b107275360db4d52493a929162abc26cfa19b3125e3e13193847eae3f669b49da5d2649d25123a7886a6e774909d0b7273ec655ea71499186d4b8cb00d25127a74fb49b48c31599195961c64c21a441d26c3125a68299eeaa13b238cabe4e25c4d91928893aaa7d3d92e9d116117573686f06949cbd2e18e0ea766ab416548a9e1a4346689598a74c596866a9c49d2a5559b1913a29b31268989352e8a89709d27d92a766a6e3ec1))))
(br 129
(br 103
(packet 8 7 13 0x4645b93eb90459ecbf17ba3cad0ea1142a58f368879d257e464d16583da4c2f22fe9aa133d5e56c312b5092b48d22037b169aa918e9509d488a322cce27d9631e56a1ac8c71464589d2b55228583556692b0ce2852e9314ba194755e568b1574f8ad4b84bab56acb5cd3ca388baa90ba78af8477996ab9196b7a18a38b90c7acb469f7928e06f548975cdd6af5595c74334de2735517f434586892354b0c48d3e2b34353c0f67111665bad552e5aae5965ad4f4643cad785097aba8e182bf17297b5d5657272aa2deb5a0cf6292d153d160a966d341429318aaa9ed8f5f0bcaab5f49d1e56ff)
(br 96
(packet 7 6 10 0x3fc58abc7fa8c4ea6c4e8aaa75fe19b6721a4ea6e76b710d9d9460b193b244ed5485893d54b17fcad164ec8ca1ab115766a7536bf139346b23269e23295887a7c2cea2b31909151a544e464d65364e42df0b5929b279584684d2ead7598c833d64b7048924439594899d36a31598ca5727aaa853ac3)
(br 138
(packet 6 6 9 0x14f0b9aec7429f1dac82be571d5c8b929ead0b7a1a831d68de46159a16b57b3572565230b965d1e9e13929b57c5a6c9cd2c3168b56dadff492725f4b5b36b319)
(packet 8 7 14 0xa797eb914f59ca1add720e2ad24ed11674ad4357ae6529328650d4f8693ba4bdc8e927a1ac431e4e056d252b3cb1dfe09f54b2d7224ccb12b50ebeb757b146689d638ad3349d5b9272d3491274ea855e53c53d2757850b259b25057dfe77495888ed0c7ba9262cac2dd5a1bc62ab6938129e26c49d4f20861d3d8b5992856bfc284c561d6692790a109563b0eb230c6f9390d8ed5552087618a1c756ea90a98fa9e1f5fe8eb1c8e9851ff55a58cb3dd4f41abda223b4315f8e89d8ff3cc769f0d18a4e91d5495f192ff0a179c9d5f551695ac316d7817fd252f4d024ead4ed567253c2e463da69e5a69ac514f2bebaa6ac61a050abeb29d15593ce63251d6718eff0bfa6d6e05cdf536b73cecf3b04f8f6cba3d3e9323))))
(br 99
(br 97
(br 80
(packet 8 7 12 0x43464c646f0f38ca0f371194e90d0ce8ca75834b0cf3dda20de9119e8383919304cfa5891232b508ac653aadada2c55e3259e4655d072634b35c2c0b754a353a159cbd7c8c843acbcc17ebeb729268dae2a0abbccd69d041aa53a8d608468ff24e93b2dac4dcd685d8c29c8b14e4bb5d5e0e157338968308325a4c1a6628ca2d9f2b20e0ea4e8932749eb7468338872f9d421d5a60a75460873494b3c9524f041ab60e15a7910a755197d9e9b)
(packet 8 6 13 0x12521a55449906715482bccd4893a7d64c1c4e860abe4b2b09320ce210a9d60849d3a7d64c6420d521ee8332692192ff8f825c7c2461a850f212d06a938853c1cb74a44e927693ea6c499314e89d5387f28c4e94e8521617522af60841a1498d6c56cf625b0d25b3135c1c56485df53b1913a2464a214594eb2d0610be7b379069d98cac498289fc7b2591d274f224c4b41a6d529527ea4a521ec3da0e3e47c07b8fd64be8d23e1a4f683578af08357c1c8ea922bccd5380764f288c27d24f1f4e9ed92ad11d5780bb598fb3d5a23a950f745ab4c20cf5495f1d026d9f598fab4ea29c45cbc53927072462aa610fa556b329b49ed9216e9b0ea53e53551fef31265487553cac1ee3ead468a908d548aaa354e850a725aa93da4c244f62b42e9ac4a9227db4abd06d1))
(br 101
(packet 7 6 10 0x1521a2b521aa9498a94e81ed26a98ea6c4c830a0d522b51d6882dda31d8aa0e1fc8e8fe4b1162c506b709d588b1315527b91abc8a92622a3dabc96a4c41893508b71ed5a9d5484ccc4499344381beaa59a785b8df072465fb1a2c8390e21d5a21c9341a74285e620ef32dc86a332341abd62cd)
(br 121
(packet 8 6 13 0x53845b3d43254c42b491ab73b869572d33b98c74524594eb2d5689da5a4b17ea3093a5c9696b0e7319fa1e569312b4e8a49c4631067f2af0724f2b58a2d42cd01426f54b3d260de8509d53a84a3162548b11a2a94ba4cd62b49d292162bf98cec29c9d957b88c91933fb2a566229cbf868b1262a768a144a97e1312393134a55522c41066798aa5a2933d93126214379aa8a1a4ac45254e47562d11621065f3fab457c1fb25424c65a28eb1a4cad16ff23222cff4752a29d5a495494642fca6c1e4a8cac4fa20e5bd493da9c8ec2c6081ecb1b3c8d073b86847429ecf3b25a0c57c4b4184b11d258beb195a2d42af)
(packet 7 8 11 0xa18c85694355b18a198b34aba631d19a438af41c5888aa44c9579ed7e554aacc44667e5f8a350b352e9317e24c92a324ee1ac904e88745d550db19074948393fabc66b2a1669570a1ab957b3c363a04bd26d73f25a9daaa556965545bb269367167969670a13aade4612328d0a7b0f6935fd1e629b))))
(br 102
(br 101
(packet 8 6 12 0x15a8b15a21cb29d25220d5e2bc5184b57ab5318a81955b2949883030d5430a0d5ea10fe5552e15e8330ab53aa92462c646e053e2caaaab61627c98a532d0adb5a528b49ae426e9b3f887126509fd3a27c9387b43a84438b72c87b0c21ecb2ad11556a1c8c86e9f50833136a7ab441cbe4da7cdf8713e3785b1bd0e41c48cdf555bd8d16136f30812322ac8d3ea10a4c1e1a091d3e0e695096316e3f8ca0d5eb1)
(br 97
(packet 8 7 13 0xa5c943255f0714b57cac1f54620ec92a55f190851e64eabcfabf13a3050a30467cdcfe47c7d51a6c21c4da4e7e29d1f16386cb433cfe9d03891d268b3788b2bc4584ebcd5f694191923e48d0757d54a4da44591957c9d92ad07b24e6f2fc568f626cde244ad1366f4e92687122a751883a0c49cf6c906b07baa9850e0a2184f68346aa43091a4192b47c305934b31a9d5e21c93856c550e6f15a6494908d304b256d64569226f15a2fa4c15a7b93b250e9d0be5fa46554b5bccde1ec5f9c45f8f3839bc6e16c9320e2fd226f43b3d16a1)
(packet 8 7 12 0x2b453e3225c8756a845c841e62b99684192e0872cb05466f07e25c3e8b50a6c2bd195c9311824a6ce8b1558c94d556624c4b986a144e919589551d61aaf2ce9488332413d16b94285c9d55e734d9314a427e6d8ca0c0a60c6528b5ca5d26b729ea685b4941fe8f0d9690710e3d90d4229d5e29d471724dabc928214eab998cb5462aa464f622e624bb243d8914b9362cf3f29eaacbd4d29b4345ae526bf1525888393641c38a6d16b105910e194fea94d819536a945b05422573f292b15683da561024d06360a8536971374392e8383943401ccc46e6f60a85368b5c83da524cd549899f0d2929d89b0f6af25e161853ac915e67887102318d61ee7e2055e9749ae57ef3)))
(br 123
(br 97
(packet 8 7 14 0x50c47d49648a900d26f54d363f4356d649bc744be7ea78c9262d141cd6107549bc53662a7a150650cb2a862e4a1ab483a84df5926f1db5a2c29ebe10b315f893a7ca4b260e504910a791b25a22a41cd72549bc4352223a64afd0737a8447531aba151631a26ead8fd651d064a14688869bd5aa9968ad8fd7ca4c8cf75b055e4aa49beb20a9b1c1c4fecaa6a166212255d0a83157c39be9f0b0f6948abae43dc9c28da233c24d9f5706f3f89d349ed5359568b510d56aa63a49d5f21a276930720e68cc592cb043572aed8c98c750a142c19c89315720e51d3ca7cbca4daf0e6f262a4c8c436521826704f97c6f3ac1d7210e2b4cb379fd461ec127572fa8449886ca5960ea5922d426f67cdd529b)
(packet 8 7 12 0x10d16e9729e1bd7f3116e98c74988af418a11162925f162534894f95ae52e0912f8b74bae483907a3abd7e9329a2a44bce61a163a4a5c29285a3afe7633c2deaf4f8e8a920eb92c42e68e51ca3d8e9a4bafc0eab942a7214c5093ac139ade629b0b519e09b9be8ecf94aa42c86f54854d94429534d12654cada3314d8c526c4ed92524d15b92528f49344f74d41d5e17ed116e21c26f4798a4e935a8569bd5307093964ad498399bc9b0791bcc20df3794a4d52cf2d69494f0a167cac98c74ce24c9686f435532929a379855a4ec29adcb564a5d72cb))
(packet 4 6 6 0x4c498bcc8f9a213167a3498a7542c3))))))
(br 140
(br 138
(br 102
(br 156
(packet 6 5 9 0xab9f6a9196328bd5ccc46994f0ca8f6597dab947113a3dc692b10d35eb04619415c5476582cdc42c6cb50506bdc0889dc4a7a277dab8fb2cf2351e92a1)
(packet 8 8 13 0x1712b3851855e847e148965cc4988cb206abd06e259c34d7a30a7165cc6d258c3287d164cb3cdb692b1103548abd657ac114645887152af6596d4bd8ea1157159608cb98db55250459e82112cb98aa6e22c61169b112a9b6ac6927531a5b4bd608a394750dc692152c30c7509531974754db66255c81d1430c6e33c94add634928e51c97aba3f31b5cac15f53618af51d96065dd4cb41282c129263682256c312e57b2eb2a1283130a108b65cc6db47ab8b1b2e5e9f0618e4fa0c52626d9e30ccb024e165dabaa4a38cfb5822cdec30decf0aba0ec3a98790f27d67976eb49b886982ae5b45d1c6991633cde5bdc4f349588ac963b5d242b6abdc45c6d697de71a13ecb10ec3196b715ea718616f673096344ce293baaa682ad))
(br 96
(packet 7 7 12 0x2e53115e4acaca258630c22d42cf5caa42628126a743ee3e5785cabd039c85ae3e40d1f5c95e8179cf41427b419a629d5e0f2d12821e76b9896ba29570f32af2b26e36b2a16193928e2748961d641c702274618e28d15e811868926d1429e55ed6a3966ca1c4a3ce70a1c410347c08c728f6718ea1b289594f79d96fa59081266cb3926883bcd399ecc536bd)
(br 105
(packet 7 7 9 0x67c4c56a7a0b59c6caada2d048f93d4e82c9399ea6d7b312b22caf35e83dd1c5eca42d95ea715238859e4ea930a4d5a4f49caf43e97af398ae49e94708114a9cfa28f490faa487d5ed157247c6514e7d2824a57ab99392f1f62bc4faf6cf478984e44ddad7acf12949bcc5ed1e62b1)
(packet 8 8 11 0x33c974fd4f0872b2b750b0cb593f07da4c9b6893c3e87d68a2d6f131460cf6b5b89c8fb15a8b89adc226935b89fa4d9ed15c8bd2b31f15ad12da5b6b24e66e57d4506795d656ea161aa452d6ea2856692a2ade5659447a2c606da606cf45a396714347799471625f543450b1286e34f9cabc52e269785eabc4c4539f6fa9d1135883edf4bd5099e722274919350d64b6cc44c6a618731afce65614f9c8bd276b2a114508ba29f5622349d50abde61427d142c30a161cfc3cd5e18685abda2a7044cfb49515429d1f64e885a8c8b3eac55ac7))))
(br 129
(packet 8 7 14 0x24cb78eae456b445156e94ac49c8aa8c3b3ce45558ecd4e9a233422e8aaf19a591e6a2b4563231a24492b16f1d588c351c95b1623a83b3ade8a16b61a1c26c614488fa4d522b43d92b45a3c8328a27691d26d29b58add9b3f11d3e87da284390b61ce542167939f6b90d22ea7b3a88e9453a113c0b0cb91271db8a84b10c3568ad234bd9c9625d43d913a5849ab52f6b68d155225c45c9c5c8c72ca845190eb110e1973d3cd7252c8e88745bce8ad15a92718f5714613f5943e041e48bb4947a2ac59acf09d9393d28ecf8984ed37670c3aadd6da186cf085b4586aa8043b0cc2a154d553b75ac93d0a9619399e85fbce1a89256a78f3869139eb3d720b795dd416e8995c9458d043250e5f8755b89d07554ae45ad0ea167d559ac1)
(packet 8 7 14 0x67cf4b10c34fcc42cead548b52e43267a1e6b95eaa6620595eda4b3a629d09ea9c53a555ea958d145cab61e65eae59ea08a70932aea761aa42a4aba154eb99884faf487246af08153ae5633917205498e6b53b0c2a54e86ae50a27435b0d7ac1147b88a0a2c91b1df64acbe8a36085d696a72fa0bb4bbaa85521bcc952c296a75482b59e9d13a45a249297d44ce5425db8d5ca98a5a8ed71f61851ed2324b5a4eea8fcc44297ac112e434c9949715684fa14ada4d1f2d2a0ced4eb1698b5cc4ad88b27e6293075aa88f21cad50a7434d3e2629f9193149ac596cd)))
(br 148
(br 96
(br 129
(packet 8 6 11 0x54a1de650c5bcad16aaae433eba2fc2de975d44c9468a7208d85b45559594b2bad126ea5caca58bdd7c9cd9e469b92b0c031a2516b7091d75e6bf5561a2245bafc5b85bac536af92cec1a323aa8c3116bf86c9c136c743850b258652c6194b51d643454747678a30d141bec618bcd2d462975f9583887da27b17252d8a5f9a2334268e2b90ca1ec6498c8e1743ee76631fa45128b1a23ec3266345c35621f7254ea6d6f13)
(br 150
(packet 5 6 8 0x618b9216c344c3c8990f5cb148aa1e1862dc85b0d130f688b944d8b6d19244c79cee1f0d)
(packet 8 8 13 0x85db4aa915b6b448acc433da679c344d8869ede644c9b6392526229e1af326286a1da643d551eeaeb4428ef76899b3120e4d89b0f6f35f87b02294d4e8714f2369841bed0f5bc350b3b216214a98789592babb0c61ae62a2e4c329e62c56ba43d5522b5d4e8c31759ca4461b24799870f8688abcc859928b2ba41826d6598aa4baaab2779b3c244c922e1a21f2b548a322c92d74a9abb0d9aa11428a8b97b9156284ac1528350a364b0b18b15ae8549ef251e6aaae59a19229e53d42c961bdc79a9651d4f9dc3e1aaf24a2dcaf2b2c395834ecaac87dd7d6e1f6a11f6b7a3cc506494698f75ba2498939495ee951157d8aa82a9a51f2310d7ba2a6f61a844d9866162ad148853b4443b4ca5a0e4c656095cfe626fac94f42e46c0b0e1ebd)))
(br 104
(packet 8 7 14 0xc313f57c0c91bdc44c85abe0653c87d14648c310f3260eaf30db5ee227710adb8bdc79867cbcaf81891abc97287037bdb5232d2169d8a7162cb5788796867adc8708999d9ead06d22eaa9fc749b889a3acfa191322743b694544e932d818c3092a0cd359065c3d728d20e2b692a7a772d7baa430e7e28ecf11657d4b96ade2633d2b25c58ade3a28f455242848b5bc4ca387b296afd151d5bd0d5e03948adc28922c3049ac443a85171313224c914185ba44458659d4726150abcba829e8389b170aa2845c4c5ad06afb689128f270b104943a8517130a13096d489132da2dd22a1b5abcfb5d2272d016f6b57d145b857dad0f134183a887a29a489a8a6105d5b8691750e9150ab49693122703b584b69e5b8b7a0de4858cb42e6e32e636dabc758f15)
(br 88
(br 102
(packet 8 7 13 0x14f5b29234cb6a6e1b3f4540de8f0f36596491a4445596a1a48f72864a48c33e3af786864c354528e3ce2b498395b50420687324459a66d9dd9448e8a515e65d43a1971517fb3c8edb4956e042b62a555270b957883a858ec917212ead45915658a7a858e937990d20ea1206ad1ee49b2e1641c89a06ad24e14ed38989b044a6cb2d340cdf476791517224d15abc2c43e0e8ab2c5683c9653652492a6d122b59e8ac0d6f71083c2cfa09395a0e615080c27f50bcd230bd4d9bd9e216935b8419f5270b20b26150a740a94acc29311654add06152b7054a0d274737bdd9629c9b2924ddd4107259850a0ca8520ebd48ae44d8fe1bc9353879a4cb4a8a29315bad1d0e5d56964a25a731)
(packet 7 7 10 0x4ac436d64764a4364ed312357867a6c33d370d8ebdc6061650e062b44ed222f572d3aa92324703a4889865a470f69af663452aa21a2ae9dc3512d3ad8aba1af71139589d56c0c28f258e9132755b816794791ce45c8c7b8815af35cd14459a62b4cf958d353e8f13a485ea4451eda53e3a7d17a4991d065ae61ebda3b4e6315))
(br 92
(br 102
(packet 8 7 11 0xbd4dc324f391889d1c26d9ef38ad240b69b0f649afc4d94e49ade770d10e379e626c85a2d2621af3698aa943435ef0b13717f4385a93035b8d32076d0ad81d559f711493cd9e3cc3fb2e0e07b216bb0d11579819526a30f33e9ed23495f83d86f85a933f1e70707f83b2c85845afe0617f0379b3ee2a10f386810f0f25d26d3ad93752434cf39dc367e8ad044999e24cb2af44996f0f858cf32c5b8f35099633c244ff470a167bce93154585fa4c30895a1cb72c846adc8ea1e6f54b2dee0fe8d2242a5e64c84990f86a9d0a610a3a1cb25e87b21b5712e43d0ef349a45a731)
(packet 8 8 12 0x12b4fe82850afcad0d498a4d167e91a4489a9252522a0c542db459f823adc8b67828b3f4994967ab70230c28f4567cad4214561cfd15a0aa426d2210f5b97185cb60e14948a6e4648c9fd0450a628514329f0d5b885adc526e289286a4d167e91a62915188edb4a490786e04256cf4b6da5250d2b307c0a8438895c756e30e7e83d053154bdc55eaa55549a28abd6e7244ca3c1e5a083cb539b3883a9c26e7693adc3444cb3971adc1e5b49c08f309ccbeca2730d9da1c86a922aa9ca1ec35e91d659bc2f62632d2779d1cb49493c91d525552b68ec35524b55515b9dc34c241caac74ab84dd6e770d48a4e82524a910f48af48e8659870f5ec5662d3))
(packet 7 9 11 0x136c721acd21a069d6e1a8966a9ca499aa918a4352e3160eaf0af11341e5a718681370366cecc5a4e0430d9a112c324acd9f849ea6c32b32d838c321aaf0a2dad86f7079afe1acd11d0facd8690ba48cdada5ca4c8c565ee56d4966c1f02a11ee26c5395226ca90b59b4fa0cb0d1b512a748a4c525752a7815f9231537be043ea934561a859b31)))))
(br 152
(br 96
(br 105
(packet 8 8 12 0x4dc5c4f6d627c35a9c4899297668c314ecd15253ae5172718a2a53a2244d853a253a275534d09b8bc367210e5fac43353e45d0ea70c623e46f742cec5c843a6cb91029d66a2a30c37c5c9586f3cd1287032a059e13f44a1d3a9b5489b0bf6294b45479a5d12a311587ae45f5895c93a28d8aa934854a241129b5489b107becad72cf06f21d2a9d42cb429eea296a30de9712d4aa7f2e55cc30f391ae67a30d5719af31e696b265613f2312b5c854a553a2a42a59b1705c9350254a5d132d2b3154dc7c5886b4e9321ac3fd27318439ee269f44879aa45492a9d097478876689f19c5b08619c872d8672b28712b479bc6e5954a243cc4f9767a41c9a41c83bccb212e4d9cc5536bd)
(br 97
(br 138
(packet 8 8 11 0x5b6b32d0a38f964799461765a42aa49c867418cd37af49e85ae7a5913a43cb6a98f80fcfe5d2b24e59a57c3f8b76b879bd7aa708f86b2d71f9e822473794fe5a7554ae45e92d5bb442d76d8f9722f466844d957a33417682bdc28d44c86696451b4453af5124d1534496b55c57d1a89aa65668db6f254d6519a659c84b4d220e5bcb512226da334b371043caeda29c6f0ba87083bcd0f2ecfd9a52cc58eab6cfe5aa906a30844aa444874ba21e89107ba88910644e3efa5926af6b2a1)
(packet 7 7 13 0x1922f4d6449fc1ad120a9acd940839646e6f54a7516a108b19266cad3a16b95d1539858871067f07b379232735910f8f50a74438f62163d99c3f92cb59230cf97a596d060892dd2cc7cacdea75e850aa4255532b256a68cd27ea9acc2e5a282a6a245d51214e452dd2c3dad72b8fc3c45c9193948e164e5234dd954248c4490f68d2c4fa6e3ef7))
(packet 8 8 13 0x22c0f33da2542a302a4de9b09f1ed36fb50bdc4b448936bd508334b20de9b5ea867219a2ae9fa85e68b1a234542a30378879fbcc3fa7d429b54866a5c9682a59aa179a2c1965a46832aa447cb68166a6d7315172458a6d8c21b392ca85ee17144d5e2623eabd2c2f68f5f0a58456ea89b5c7cf70f1394d90f96850aa57b0b51851af451d172b4e44e536496765363ef77dadc51d36878fb43c2e5e75742893a44277029b1e70f1752ea49eca59b8891d9464e061acd1a226cf3abc554208185bccb287d95789d04ab8245361e6872ccfd4359b889b2e5a31596afc0955ebcc2731551c4d223ec11afb2728b50bcdfe2dc91cec5bc7c9ca770b15916e0966967cac1a57b3950c5536c7)))
(br 92
(br 105
(br 138
(packet 7 7 10 0x15351c5f6a65fe8e5943ca38cd152bd2c81f4b38714e67b369222ecb879178edac26d7a4aecaa4ce428d7a1bc9324ea31265e97b4091a9766846d244b9072ce979eaf50a47c8d19623d26cd1362352e18a6f47af552f3)
(packet 8 7 12 0x24c67926a719612647aa6aef7049a2d4e87824d02a721e8d448cb5ae7a1628523449e3f3d16203b0aa5f42ac61ebd48848a2495cf414f1f44c3d534511d318a31630f5e8c508162b2c112671126147a4c3d90f62af552087a2526a75a840912a9049a2eae87a9c91917a9851a072e3ecc633c48e7a24d123147bdc5e8bec351228e1e0d28921a3286526a054eb142ce424d4e1268b30a5c7172b6791f14ec90935488524d4e91448196729716424eae8fa9d6222e26e461372383843a9c43a6d1e8510ecb11e937b8892fc22562a3276a70f647d3b44a4e1ecd08ba8c8992b47aa61e33c8999c67a2ecd1fe1ff1f47a5c8988999d228d1ee23c47a6d9e59ab92311645e5651e1ea924645c9167a6e0f2d))
(br 102
(packet 8 7 11 0xa325a21b2d122bd4d89b116c91629749c2c4992d518934588511f2d90a9b11d2788d1225b2f8914ba4deefb096adc50c5450bcd1625c45c9c9591d7bbed26244f307da0440cb6f27f07f50a2c41e5a2dc8ea568f7dbdd36cf1435087b50ca1c2d2614789aaf155185ec3c44e86fb21e2f616a34291d27f0b0fe1fd7aabc5536033d2ebd017ce6914ba4e7f1579afc1473fc560e2dc498961bde697b588aa245bcad1e4e445c514def30b1c289f3fd1e920de751128f54c55160a4d1e2b0722a49a3e5a4e483c3c8e9122dc9395a3deecb)
(packet 8 7 11 0x85a4c95a168fb0c858a7c2c85a252e2251e2d67f1128f6188b20f810a944a3d26cb1122263a57d5b8791d2cb0b06550b0ccb9c92710ba1cb4918c622587394882ce6f65cf43ed2658c95bed9e2dc8bd5c9ecad968f2ce7d88524cfb5b90710b87cfc87b458620f0f09b95a3c43d1ad165cb55223a9306f345270b28647526cf292b489b13707c091d28c64d2cc621b2d11d4daa67ec30c324e1e49cb221e931529b0de061a29f5022348e92d5289478971468723e9368b2d6af7)))
(br 100
(packet 8 7 15 0x162f322691afc539522a516c31e624c4b6569d095498954eaa4516ca5491f4ea9d8630c1fed64e51ecb5a8bf17e2dc4ecf6bf85a4c5a6ca153274e8a2a865ac366c3c2dc2fecb3f66829eb79ca445091f5b8a124e42a4d7ecd7d9962724e4eaa71162fc8911f245122c86593d2b3d5b8a11133953a742744fa8aa15f91f2e241d39a9a8aa153b34b521642e0e1ec85a0e7e12a6d12b3d0dac568aa586f727208949ce522604936689b13626f029512a23f27214fa9121a1126349821cf6cb0f649c6f1fa553a13b32e1e9542ce46049353b356233426d6247d4e711362d26d41d4e7d0594d93947c33a4d4e895a827a935393958c344994e29e7a21c969a434887619ec25a6f3491f4b586514e84e90a6f09b37843cacdb4558a544893d11e4364e3f3d9074fc9ea3c24ce221d1f0f96b1552d3)
(packet 7 8 10 0x5bc4ccb28a10ea99694714224cb19fa6455eea19757b68fb2af3f54c748589344c5bb0eaf2d8ab1c49536091db69291a2842a8c44adc31cd212685093659175bcad12b518ea911722e8354851a1432ebe41eb2a987b0e5af7))))
(br 156
(br 96
(br 158
(packet 7 7 11 0xa71a71312ac322a11653c9da6b90c0b0c9b097a2ed38989d3dc3994e3961a54b234c26da7132b211f0fb2850eb38fb8b0d12bd087de445ae68a5ad0f898566865394528b4b7ba5586af22624e8b5c8b92d72f5b889ab28904ea8e4e3c89d13b67aca54164f22b323153554692786ae58703)
(packet 8 8 13 0x12b57c4c4555d46ae4818f340d5e2569d165276570f2566289115f48d3d3b03508ae8af54b3450a06cf15d46b15735502dd122090b48a560609b81a240c606a11429146893a1ea114257c5b8c2a85875995848dc461822b0cb748d7512142c74dc0d3a1644da2426c4ea4ec3509a44ac29aaa9b4e89b1369d50912915e893af44da4e3dd2761a859b2520640d460ff93d5cadceda652d5b2170361891113a5a16cd1a73b172173135b92744d8703c294745c92cec9da27034d862c0cca8c381a2426e07850fba3c9c57d120f6cf5ce869f0d))
(packet 7 8 10 0x1a73d52424da63eccb11397b4d135b11d81955435a621f131e727206a3c74f640ccd32c25d7266b4d134d2aa24ed39ea063fc23ecb45a4c8c4d99a9382755aa9335422066984ec0d5b50ab4579ee2bda73d4b89d10350ab43349d19ab156d242be1e2bd233d91e048790d9384361eb50a75a83ea1562d333432e1e4364f5b4493d0cd698d30b99eb2ed31711765857b4ccb86c9d2f71))
(br 160
(packet 8 8 14 0x1e72d196618cb798b783aa49f858b1de62dd96b50a95b8b97984b553592dc63a9d86c115fbc96a2a745548b79f84694d439270f3aca1d82c30a98ea7e44c89a575960add125e51d1132f31da682ca4c4d92bb4ade7eb558c0c10787b2ef22571f43c8bdb57220e07344aa5730f9d91f09fc7eb30f619472d33d93bdc9b8a1c0d5a286c318e5cb2e4e0a1abed29114381ae4a1881d0d738d172bd1435b90331c2bd6343a3d762647c5756f4331e3a087ade265363b0318643e26c19e881ab4089af95f45ade1f1302256f6b87a9a5351f16b5366e2be3e4356d14658c325c47d521f47904b8faa512b78188fbfc368932bceaa963c76f22dc2a55a087b5b1ebb4716e1e547579033ec30d22ad63bfe9315)
(packet 8 9 11 0x47d5aa927e2dc67bce4689ad42dc95c4d6b2527e5359227e67aa5e630cc5a78f316730d9e91c7e8a4ad2f89cb49194730e4a2473d08f4d923aeae56a19661cbe8a41d232b68b89b91a9eb91172b723a291723f59b8b0e5af71fe3fd2e3fd6e2d40b74dd355e7912644d6e52c8b26dfea9b8855e274d958ff14629afb5bc4e8e30c28536ff0ff30d0b4883aadc28536ff54dc45ba8a0fb4d89cac7d8b798b2bed6316d2830eafb89d1d8f15)))))))
(br 144
(br 96
(br 121
(br 157
(packet 7 7 12 0x63a5ca3afd4b09b14d2e1336114b3d0d320c9552de409b45d5ec32996850a2c94a0c6bcf4bf28e6ba6e462cab90abc0e7a0731b5164db2a9632cf00c69734ad4ca192659e87d16aa4a963219464cf452c652a1aec90976bc642925b0af5ac0c976bcf48cb3d3610352cc92da8e8731c1fe9932a5d7eb12825251f8ca4657c98d5d7e1934b2de67963230fa41c64bf63852a842c6baaf8b9a59a5a6a7)
(packet 8 9 12 0x2dc2c27d2e09f35a5e36a30a78d91985a2c4f65a29c52b3d1614b190af9194945ad62a9b29217ea1a09432af3d85848e7a950409365a9b1234db4c21536bf06f22c994d9238aa859e0c957a6d62cd29222c9ba394e14283a2c9b0c945864a2d42a7b2869946a129291a6c2929b91b3c52516273612474950a9e2a23e9514e650d316aa745c1c3dafc6999e9b58bfc5951633d362c57e33d69466ae0bfb2d1ca3947b29239eb3e5a4fca3a9c0d651b1c8caa54e26c1ed32cd6793430f19a3c554331))
(br 133
(packet 8 7 11 0x13babadc9dc64969318c923a692d2cb199d8336cb6915ea35f85091b1561d1c9d89d9e6e2277655f96329e32a95299189951c4cb1c4db0c51b165a9125e12f55d4a9b9685ba069eb0c5888b4c89d9643fa654a1fc0ff5bc0e96b13ca6d6a0c797b0c5784192e8552a6e32d701655f3d0a11432f52d3c30cc750cc43f87f0cd35a9d864db28bf0a5ac56e468b3aaeb79ea6e76157b8d2c2c385a5cec4d84becac350d3e52c9)
(packet 8 10 13 0x1a625b4783b0c51c64c1d872702fed696a6d064b4699929b618618a74db24a38a3a8d3651d16bf5bc4c5f8a7648cf2fc58a6e061ec29d42c969cec6792d6b8a1a78cf17eb949c6797e2c5373b8188fa6c08b66a95434f12935c9c25240ce45389b58b250e0594cac953b343dd3620d42a54fceda64b4535371f0a7aa850d963327192af8a7a5869b3d1631cf740d374f61cbc52d6a3149f5f8a39475f95b2fe83154d84c9634b04a8fac958a2c9b8186789b64d941467f5ac558625c26cd2b1142588a962a7c4db25a6ff0b1b18af4f8cf2bdae147491921069941d4220ec909a83a8692a710613e8d106a14db3d8625a93ca49dd8c50a7c0d2a153b25a620c2dd7e8b0a7b5d469b29e45b149db3e0723)))
(br 105
(br 84
(br 142
(packet 7 8 10 0x3cebf1b07bafa3614ead79d6c648cf27cae9ed8a1e75b29d5e0deff1e76b14fbcc6cb599e5ae52a694119e5e6529eda6735b49d5c2c4b08a5b4929aaa4e9a29ab191863ac5e6cb2622634fae94f18d3dd6c22d4acfb08f79e95ba087b12a4d89722d9e1e68b539a6473b)
(br 121
(packet 7 7 9 0x55424d373f1361169b67c8c2c537410539629ba484dd7c4a864d7d36b1a6cc4678c75089314158a5467a860e19f8122d5a0eab52c49f8de30e9acf4dbfc9f95b5065224c9512e9b58848e7e971035709549b1d9e2464b23245ae44b99e13c975ca6d4f3b)
(packet 8 8 12 0x41c4a95ab4d7cbd941ad85a430dfcd24dab59e25ca0ac75b62d34638b10cf56941ad984f73b15e2bd3624e9f13f3b65864abc52a5c528a5c3a7d8a20ec32bd3b538a112e14e814dab59f2319e4b5651269b9fa8212656ae461ccd8d8cf2369352d969e0c533d175b07553939439ac17d4dada4c27d4acb9384db1c838c94da1c56d274d7f84d926a713626c93b34b94585cd069a21c53a4e7e970cb3153e12e830da8764a941029b09b40a4d5a1724ddf672cf9dcbc21c6a4ecbac9e922af3bb09072462f69397da69e2cb492d34f091d2e4e0f7231272fa79239dd871a4bcb2a9aa5c8c67c4c586caba975169c2d965e1eca6d8557b5c9eaa24ecf0cb1976993cbc67cee7329)))
(br 100
(br 75
(packet 7 7 11 0xad172f70da3595ac518a31491b2e7a2846f4d837b14918af20cf49b3d84ed5ec506d4a95eb12992f4ec2765352b140a6a562853285635f0a59dbdc66858c8c34bfcf67556d74578612f69397a3a32c9316323938a124c1ed420a6a50f2b9569867729066cbd261375f1360965d2acede6a7)
(packet 8 8 13 0x6d1ed3e28429abd0ec507fa1d5e0fa7913b368de534fac4918b628516a713e10e9f10e4bcff83a6d621a483a4422cd26d5384ed22b19c850a4c4bd2650a1c988b191a7c8388b91a9e4e3d10707baea95260ff43ac53618aa50a5589f55e41c7b9234ed4f3d0a5498af116a5538295073ecf536b15a832dee43a4e931620d2ad49abc2be9611957a4c579192da1e76a73693c2b4a1142c745841d729128420e7b9190720c0eb4b839edfe0f27b0d70743b155e3fc162cb5686550a9449d63234f8638a129e9d9ec50994ad52d749d83b11943b2d0797c9d260532274b3582b47e79a4d16a524f0705b1ad5f23056d175f52845bce473b539844bd4a2b7279488386143a843d8fe48d5a9f11b9192f438af83a6d6241c57c879f88b52cec4ecaf986510b1329428752a0f2f25e4fc8d4ecd))
(br 92
(packet 8 8 12 0xff25e7fc542849b3d9190f29b97b3c24ed69d8658bf49a5ca0c1e5e276c50750f73b5794121d26b17f8509d50714f5591a4426cd225c3fa6c205365b678ada9b4f197270b5678b14bced2658c65ac457a9c25c8dcecd2cf91829a5c8392e9b136af29e25eb62c51641d36937f8cb27665a945d64f2319e56c9b9796930a336d7559392d506769394ab4aa853c56d6cc6970a69eceaff17e4d825e366f0f29b49b3eae126cf11b49a9cae9429724f23093add06771d0a0bfd5e1c4a0a76592945060eff438a30f75f23250a2d2e0f2a122c5089da1cf29b0ff27e466af3b3487b22d4297678cf13f9d9299ba1c56dff0708ca84489bcd6409072b456d7d1697499232722846d4bc7412d260da4f4d84f458318da554bced4ef3)
(packet 8 9 12 0x538a567cec9388b2d5862831566cbc2bde626c5aa0479a2d9f231419d84bcec838a3438cb0cf56d6e4f559784d93b658d49da441f4f24ed9607967a6c53a5cd2ad9186925c91a9448cc43497e25d2212e2859e8b14b639f4f2ff27641d4228c97568a34ecb189b83c8cb2cd79824e635f33c335024ed1d3289da9d371679dc7d36f323a4769a53e2a33466dad9f2f0f2276b598826d43418a89b2af3b67bfe7226252cec9393b15ba48aab2ec615a3aa5e777d66cbc5288b25d9a2c32729d3e2953179c8e3224f553cd3b0aab3e261b63a2ab273cc9fced2224cbca0f5508322cbaa166dac6792733eaa504b0aab2f12f50b3e3a4ede6a51759396779c8e52b1))))
(br 99
(br 100
(packet 8 7 12 0x9715ebf9d8569d51605692d2f3b0c281891579ec8c95a8b5891b2328b08b7fa841cd163dabd4ef315a4beb611a56abc56a2e161ec5486b83a847990b8388d3dabd4ec31324ee524a6d241c5a9315ba5c98c8c3989dabcf61a52e8d3a8ff12248c4ba34ea690f6af53a6c85a4e1872f3cd0b1a83c8792164f54a540fd86a11162333b79879a2d1b37d7c20f296192979cdc4b5e64ec6133636206794d8b4a450333444eaa6185afd4a3cc252c35491914a4a5524166a548590342e529b15f9d83acc44fe5b3b85afcf6216bf10b48a9c06148a943cc85ca5227d24a852e93)
(br 84
(packet 8 7 12 0x3cd2a56a8c931e698b2c35caa24d9626241d9693418ff56a648399e51c244ff51a5d070a385b3cde18a67c74798936590732cde41c8ea6d87299ba844193615a539ec67a06a326cd21e49923a6b8f6c565867a543d87b122a332a9c348a75796361861abc57a9d22ad46837a16a30cd37b2c39b0c1465f3aa6d43232aa988a59d93f8a8918a79da0d6229f2f33c2bd4f2313b13b53c8caae54d2554aac8cc38109da55e6a5b2820d9ab10a5498a558cee83190b19d8a10ad43c2d863fd0b2852625c2c6cd41a4d964548a8539c4abc548a92630e4675ca92d36b5)
(packet 8 8 12 0xc32aacd13179d9491a4e42e63150a342851ab49da0e0649c65c748e8cd83bcc32d0613b94a4ead4583ad244a59aad51c8d4214953815f234c9c5976104cc8e76132a1498a51072365994668aab349165893d54f3a4c1d6a26379196aa8cb554f32915e3fe62164ad4892327ea510b8ac4e52610872aa9365c9d7e35c668d752b2c35d035183d8cd458cd41965972308b9d8936bc2c1f445a967614a8598bce32b1)))
(br 102
(br 100
(packet 7 7 11 0x53a2c27f3b79897a5e169320622c195e67f528750de58bcd2e9b1624c5031072c8b940abca7206116752167d57ac5364fc42cea7b15a9749adc5792e9f8af5393b2767b097172af3a8651bc968a12055e7b3fa6c5ba068b25a3cd5e22d6e0b0c667eaf5393f2bd2e9385afc2de0620e99578fe2173f12f1fa94b095e9f9ed261fd3f24642c107293da96861070b83abd4ec3)
(br 88
(packet 8 7 10 0x14e4ed035b8b1c8d968b2e29d93b91abc538d7798d79d8f35796348c24e770b8ca5c3cd2e26d234654626c526468ca8e36136f31062525d4dc8c42d0719458839077989f8c894ab441a7e468b23224f613cd0791abd96a10165173f46d46149818ab9d55e594d88511951838c6516a167848e76af123a5923163919f636a32364543eadc2c9321d49951c8d5e9b6b88726e48eaa4ed6e27af343a2c9185253323aa891bcc4ed071952abd96b5)
(br 92
(packet 8 7 10 0x65a5233ca7b2d5453d044ee1667849b5d4f19129658aab2c94ab455d26d785cb44ca2a27e0e4dd194988ca4c4fa328b1e63f8554c8710e28545a6d9ea11e648ca75182475585a6485a1c8a84d4ba4d964b51b0858193d79a2d9eb52464fc51e522c74197c552648c97a467512618d16284f6475371353827d17036794b2977108b4b523692964b68f65129918991d67e26d9f55859550a14db3c8a90e21e6e1228110a3485f40ad41cd027d4ba4de6bf)
(packet 8 7 12 0x15514165961918b1dc617150c348c43c2ec61035b9d4abcf67648e822529315a65adc4f51613279ab52653abd2e22c4a52e9307b30abc2b45697d0e10b43c654e0de4092d3da8c838714da2d9ec35094129628f5dc4c2c5561650b3c286160873fb0d373f085a1ca7518cb246a09352e35c32d266793541969492173d9f954658bcd7d260d756a04a0a1d4614e15aa367cf424d5a4d9d52f1b0a733ce241c5ba9c2cb3cea29c388a59455a819e92325e91df48193d898c332ec7418aa2d6aa9))))
(br 123
(packet 8 8 10 0x6bcec9f8b1ad81975b52aa67b1d1572d7678eafca48b2c1e9e2a4c32725ad8651c5496b5767b2e3b3729e2636555e1641c4ba7ea394929253130a7cbd4a42cada9f2f4bb5cb396598806f83da652c3a7d1d532d09da5d6e51d7e2264ed06b7216bf0bf42d2e2dd3ba6a2e0620e9316e85cf425e3a1bc830de9552856a4daea904bc756e85abd9658485c1c94a166d10b9ead4858f62becb42e7a2060a26f8e9ed5a53c65cbd0b83aa586c9)
(br 87
(packet 7 7 10 0x32c7fa46b914b2fea697f5369f23a38a79478cc54a6961a387ba7c8ceb0b12e6190b2171541d721af0b2169709b94d350764a4c48d160f683b0d4228448e0e8b5c94315f94a5c658ffa5d34a783d9e43da46c32314f91c1d92c513ba585bc4c5b9271daf91944c15d365fbfe2a3ce0e1466b0f37f90b8e86bbce76831e64756e5c827add469b0f68eb2e46b1)
(packet 8 7 12 0x5ccee32cf1ae5b8b96785ba6c2dd362fc13d6e9bae9f56323232918a332d9e1febf32c10ea5106cf32a8c35e2a11d27ade7a246b751a6d638727a2fc754b8972de460ea9eae59e079aaf3d7f83ce7affa0ae62a14a838fc7120e23aa3919648cb3c93b2c8eafd628b14748e161ae3fee2b967cb4315462c5363fcb15b84b9ed961ec91b2d9e46467c8c5b8b7146d726e471d25248ccf5aae6ea2171919f2313b859552de46b915a2b52e53467d54830cab791c746b87fa0d6e24ecb588536469f14d91c7464b0cd76288eb2c93c659f8745879b5cc50f36b9fc57cb77fa5ca58d762c8d0722642dfe35d479db3e5aa9)))))))
(br 140
(br 96
(br 88
(packet 8 7 11 0x1e69390313b81a6c7991b8fa06a36b9f45b57d5ecc47d89dd3e16032a7d0aa769b343083dc0c81b5c919af273ea6234c4eda70f07d45857cabcecb69b043db506a36bc0d9b75091a7d4a146bd2bca488195e83b08af9c8bdb1a6d9a2fc25c79b4d36bd988c72525b1314bc2c4b97c25c98bcd7a81bec7d91b5796d4c421de61e63ce4749b69f4b6a307d5785ec2c5eb352e42c42d5ecd1393283cd248127233692593edb5312da6daf15)
(br 103
(packet 7 8 10 0x25ec34c44a59b0314a4a59a0b79db36075504dcc455d9aa185a073912714a66ceda64553124e5c8b9ba99b559181cd36cd11538a84295a73b09cb4d172797a7c8188b6389b21c8b40d720f70327aa59d89ec6c94967a3c5662f31364ed2e46d4619b4921646cb53112f4eeaa2773d3172fabc6cb619b1b07d21c44b3536975e87984b9e67683020d4ab745b3441a8e06d7)
(br 83
(packet 8 7 11 0x48c51b0c7d8cd4583ea8592d32624f49ecc5e6246b70f34597d2dd7b2f6b85b81e66b9da5daf2f9c8b1843b4e76c91467db5c324d734c9797ce59b1b1f66196b30e2e1865ecc42fc458a7afcf6afbacede70f14f55e16585672174f1f65961731a3866a37631a72f4f866b0e1e2967dd7d290b5cf48dbed3643d86bd6b851d9cab95e8b083578a5a732f42db44be722f4a4c8c2655e5ccd4c65953d14bb694bb2d254a176534f1412ce5fd9542186a35ecc5e715)
(packet 8 11 13 0xcd12f3b14f5fbcc2af4953ca7cf4abadacd4db5c618c7106b79d854b0c8319a26b3d5a88319b6d5ba6daf0309769a4e0d6c327681a6c20421c21f02819e96d9c9f4caa0a8dae1064d50ea31469dadc8b8b1af5174fb4c87a4ec366c7c282a3afde642e722076d13d5ecc443a522dcb692d98a1e9610ec749e5ea16190323e16d86146215fbcc2da7d722fc5eadc2dd7a30d433916d61c3ca086992f6391a7d9a21c5b91611643a0d86a90fb4b85cbcd169f131263412db295489ea63415a846c2c94a2d6e9b094a6eda24694db51f268fb4a4a5a6247ec6f311f97830a0de6872da8daf15))))
(br 102
(br 88
(packet 8 8 13 0x81cd4a7923aa9039ae24659a629f3567dc491ae212369cee522b4458a36b9641af3b48d06285932981d8445da63ec4f92353b4e762af3d2474b65cc434c2bce32319e91d56c24ee624c40f723aad863a0936493f4744db26076194aa449da643d6e26ad309f45c0d9e42c2aab79dca411e5d9dcd60e15b97b4c32efa94c8c18ead4766a0c72dc91b5e768ea0e5303b09e49885f64763a096d10e2bdaf6194898e24a9851d972998db422d9e22c57ca61771091d8e8210b81d3cabd8e6a1ae2bd964fe068334e536130832d5b35069b3c9396e932905b6788b40cd308765d8e6a32c93ab44992ed794d8491d04f31509f9d8af34e1e18f1b24ed30b78d8a769a5e5e2776b12fa7a771b67855e2ed3097a9c6e6234cbaadb1b045df4a7857966af713cc2e2b39)
(br 80
(packet 8 8 12 0x18642c6330cf6a714753ee2606aacf0c3b48d3648b5b0e1e25aa508b6990b4bda42fe064ee1f3f13bbacc526207551616996181c744ec7b818791867b69ab59f290d34f897b4c2a8513990b57b0d062b453e7221621c4cd84c3639aa832f0b0c9d5a30ccb87ca5261170b25a31d1698d1c2474f8da7c3ec85ca434e5371a7ab59f150933c91b4b9032061f546ad146835a8ad27628d37030c991bec64851d855b0b63818616931261ee6ea310b499466b13e64a6c207618e94f0792e8a32ad855a0a7c0a2d92fb5f88bc3c4d97a9f12f24ecf5fab44bb25a624f4908751903858a34dcfca38ad63a0687cb4324d63249f4d854893dacb7293db4c91897ae35b9392928e4bd4783c565a49c93dad0781a2d8689)
(packet 8 10 11 0x4549dc2c91912113236bd24081c8d33753ad5422ef31d14e29d0b3a8c324c4fd5b0b29cc2c90bd1a71f4484dcfd1b34c97a524ec4ee1f299fa4c34ed65b55b2dab1c8e36a7c0891df4be96191aa62b411532eb29216714984487d1a6894b87d17e7551af4cb2ea34d0f0d353d07024550f476d271034e76a7428a3658d305f5f9d4d721621d57949bd26615c8225a75311b6bc8c9191b35ea627b3b64c2c5ec7446d7a8ad04698cb8a93b23acbbaca55331)))
(packet 8 8 13 0x1311524764e4c4a919e44a854ed308ea25421575ca048e93544a859f0311d818a72d57215ea723a8950858c748eb1c2c5723cc79a154ed311b6393b24f2f69a26b614f85c0c4be4ed31722c6071d1722e5a61a6c308769cbd42276d758ad59e1631d0b19da36c71578b854a544d91d5a8b942ac676d398ce40ad9aad59e296a910764db44a45299f3b54b4ec241d0315240e1627c568f35aa959f3b50879b4d0b98cb4246a91f6253613c90b5788727285236890b244a94a487da8cbe7d63ac6da14b3542c83ca44fd463cc91adb036b9294bc69897a1d6a0d6f363db463a95436111b146fb638a32163cbce064e459692d35cac69e14b654bc58947578c32c50f69ca64e24c87965b3b4c5894b96d1c7d8f317f471e6b1458a5987a7bcda7290f325b4ba3c2e6315)))
(br 148
(br 96
(br 135
(packet 7 7 10 0x14f1e6d31a6147136191308769ced7e5b18e5b903618c7226b70bd9890389b0f0a52d2d1e73ba789db4ca78aadd676f35f9ec5f8f330c79abeca56cb2d3ca7a26891e6c5968b5a1ca5bce762fc5fac4418a5941536dab789a26068b12da78c71753dafe764ec29b25af95fadc4c9dafc6b9859cd3d6efb)
(br 100
(packet 7 8 10 0x2bc50b4c21cf6838b70f631c328d6a743b4c5253116597d3cd61064c54f35d2e1629e5122444dacf6c350bdc254a5ced6e07b898af35b0dee0bf1867635df68312712a7d5fa2c18c879d816cfa630712e94b3ecc68b07145c4d6e0872d9f4244ca1f65b3e8974a82d9f59b6d6ba6d6303)
(packet 8 9 14 0xb7a5a6cc30a9898ae961a5ade76fb25e7d84dbee62022f0f495bbee271519e22c7b5b85899b613ed2d9dc0c85881b3c2cea6a6e06b77d889a773569ce426e695285fa945fc4e075516e2be0c62dd2f0a0b1b3822d3767a5e16073b7d88bd5c282a743cec55e2e52e77356984ab4c21ca4b0da6a7aa87b0b7a5a2a9b2c21bc9dadd430314907b519ee2f50e8929d42c30f649c1c6c27b6393b4e445c54b08614f2891c627035bbee8e9117b66845ae491abc18ea5a596d5856591a8404a6f508bf067d850ea166cb62a17f4b28f4128e51e8253d57a5a86620c767a942bd8e2bc4ca9458a6d7f039dbcc52e0642d0352837c0ca327e27703b3bcc16caf518a32249b81a364652c5b94b44cd36111e5b936bd1365ebdc678a3146890b398d629b5bc0df6d7)))
(br 88
(br 102
(packet 8 7 11 0x3cc798cb2d8f3578ad8589b2aef71e62be16c720e41d5ecb9ba844985196ead2d881bcc20e06b73d8f72ab0765c3c2be161ede626c2b5064ec1bcf257d16894dadc9d8f62fe8b5bc8c4dc1e06c91e62b483dd443d86aa144369e498a44438914b824e765b539153cd368913b49ab68225c8520e8315a4d9fc458f3b0824d5b151e723c796c1fcaf24cc21ecf322e7f20e17536cf45cdc4ee1e1e6654983dc3cf352a1d42035a1cca4d9fc2ea5c4da5e194329fe6249eb6930a7b093621c9b83abd92d3)
(packet 8 8 11 0x89246065a952a1263de06a7616489da261ed307da247dadcb089b98b2e821f6d712a32a94af14acb64bdc5688b4492f0c79d93b93a25a647497957b5c4c6491d44869ae50b81a681727b2b4f21124daa4a17bbec29eb942b4d9f391f61613cbeca3abe2622c3ed171307d295161f55e0fa2b54a8b226af30a858e3cc1360db6743bce634115e18cf3529395c867c4ca50bf44f02b93c8174d2af10e41d0a3aae444d5aa530a85a715))
(br 100
(br 102
(packet 8 8 12 0xb0cec5f8f7b09ed232c20f640d169356a942fe061868b11655c79e048198d56d86773f1a75b49a249193648c2c29b5bcfc5f90729452afd86f78187d022c8e351166544a9487a5a2e5a75b17fad92f4d826e073b5f8a7075195129b2061370352676bfc08a7294137035b996c33f49a446054a53c25586655482fde73f216f70cad348cc44592641d3606f44a2c97a6c42dee42d2e3de620c27b3cc22d13039fa4d7e4fc1865a45a940f72757a9c22c7e53e0e12a512d73f3dbdc1edee1ac7d63897bdd03398478df2f40d168961820ec37b9ac7984943897499fc6183f99461499eda6a1)
(packet 8 10 12 0x5c8b950b4c7babc5792f1428969d6c0f6af3dd5a529132c283bdc81849a9626c7a0841d7f3b44c53d2e2073b83bdc7b9134ee06c709b5c91357b4d232d15e30d134983794a97083b0d428710743852a1c1547543a44a6af06b6190e20e8757a9c1367b9884f1c54a0c33b0c1b0361b4c9e5e9369897c749b0ad23a7b50d345044fdaf619da272d8182bd2e83a854115a8188ea774123a4748ea870369ae8cb294a78d79dcfc9dc1e5b612ae5093b0fb9d90461a84cbb0cc5eea9))
(br 102
(packet 8 8 11 0x514d44b52e1129369d6c53ed225cabafe5b0705f9a713b48b72feadced0f35e5b811963cc4397a22d26915f9471a62ddeebf28cc45687b89356b2d2e3cc53ced230a79da4c1153ab2ca21ec53a4d229b03ceb73b49ab5a624622d6e3dd96510cba39135689da4de6610b78994e16b4daddee16ea326cb592f37a2d26915fd0424d9e2447ba4c45b4c79b3d363cc65c3e0e2636912629cf70f12e6986996c398f29549bcc518591750e214f61843d9f49fa625d49a457ea1)
(packet 7 9 9 0xad20f2d14789c54276979690750844ed283cb461845a256f15a0aa44687da4c9ba082af378ea6d424754f24f810d726f4d44d045b99ea19c843d6e9121e41d23712264ee7e83d065af711a50849ab48ebde820d3572d70f3ce622f49da1444a4c678cf4da8432e4e5092f17a1e52689ada467243cc095b41ee291968bf44c97d04506d6169b3a4c659277579cc62ad3)))))
(br 152
(br 96
(br 150
(packet 8 8 15 0x284a909b5482fec6fba4d1c55e26099b89e74151e96ff28ead879afe365f414683a377db184d79d054717e518d24cdc5371721e9f86ba8c102a3c4cfe8e0fb6bc4c5857d1af79a08a9d5c6baaf79b8d2dfe3cd4756c3f946698a0df54779a6ca48b72b77d6695756d532f3719ec6e2e890c222ebf9e8f328ec3132284b910a9948852a65e6bf2ca5268ed78a9670f3a1d95530b5b6828ecf49b885fe26cb472a626ca9b34147718bcf7031b44c2c584524cb712e2a551c45c4dc6ec7234f91742c5188b94f91cf5371b6b90714953d9a55e7b1b27e132bf17efba3c55e6cf0d74f834a957e17ef32a6312bfa3c2d0f2460735fa95e71b5182fe77170abd2dfe54a7c27c52aa6470f09f10ea3a58a952bcda6c5)
(br 94
(packet 7 9 11 0x22565b4c8c58b4c50a8216433d423ccd3a0a26921aeb7b488bb4e731b1064e5a66b8f3054b356ea3041c8cf6c353c3c27d123ec39a253626c7da97611374dc5ca99679b89cad771a5c2d6a2c22ae69030d2dfe2973785a26e33919d9b89ba96ff2970bb8d254234c619a69b0c34c8d71629b5482d9aeb1097699aecd44bce8315)
(packet 8 8 13 0x6994f7dbdc79c3c4f64629efb45def5d0b7a388922b475f88b1368dc5da652c66c6c66b4de606badd73411f68b8c48f341a6434e46b987dd48b879d049ec8e375d14b699f63ce1f399d9232468b8bf162894fb4c13e89a0a7214ed31a6aeac448d3e50452da4cd79aff0689c6c52e265762ef70f35f8999ba9659cb3a977145d6a3cc4dadc59de765a0c5692850c248d692477517591d8469c1c518f35c866b24d30738dbcc72bf5385742e702cd79c6d9e5a51b7b85c8bf34a450f17e8dbcc5c85cd754a294b9919fed362833ecb23123478a5bfeaed3079b3d0a2936d57434d3e64a739f66a271b16948866c8c34d9b3b53c3c9d851d6f414d9532d3471137dcee16f744937505651e61330b9b85fbfc59e1646ecb3752ee23cc59de765a0d262aa1)))
(br 100
(packet 8 8 13 0x1eeb70fb448afa9d26b113622ec50a18ba254e32c1a52f3b58b4c529ee28437a5da72d12a5885294e9344e361e7654f4af8de89897126a71e6658f345e5a6f4a93b069a7a7b5d1e61be2f2d43b14b3a26136ea07f3b0fb52bcccb1964ec4ba969e4d9a6bab16989eb2c07d9b562936bcec6193b07da4e76d758d749d986658cb9ec5c65a2e52e7645c9dc76ba35d070b3ceca9d95233d96c2deea91134f434e7a85a4d4e24c65c3c21d4e29d2629596d312632e1e69ce56234c2267644d3b85a4c28ec385cb483848a3c34847aa4d6a59eb2deeb518630cbf09b3aade16186f718e34cc3268fb85a9c8590b5387ba9ce61362e8f6910c621cf67f5fa24458329fc0f37d994fe4ed2f3969ac54215d8dd7c21ea72c2f7698ae94757ec2f77dcec25cc78dbcc4b53253d2d9d9378dc2d26cd)
(br 102
(packet 8 7 12 0x4ec4ba4c968f31ac859e6534bcf43cc42a8c79a5a934b842a8d6a891e696879a5a91a6d425a8b511b289429b13b79d3df6cf1815e90b9696921e46df7410fb87cb52eb71235088a9ee755a89348c4ed172691f2d1177b9238590b49ad67a45cf343c58c8c8588bc55176b83b2c509620bd44ce6fa87853c3e46272b49414e5629b067a4d6a9c957b4cf63a25c9e83792e5122aa14db3c30341438bece450d752eb11378e887456829379b4c5389b8990f6999618e464552d27e0f7b4a5b65a3a46162d55d0cbabda63a0cf50c6c40a8e2049329c55e6bf)
(packet 7 9 11 0x19715032e16fb2852221eabc5e5a4f432d2e50c7429b176589dc75f650ce4a3865c3e2f2d5494728f2d052a15121861bd970f9ec5c9e8cf32eae1d4498939da26bb1d5abdcb592d91844d3db585ea253dbec5e7229b0729caf8cb27b39a6c5e1e26c55e7ab5058a6e77398e89b22e276a74f6373909b1621529b25d7a6594d5ba0c55e6d3))))
(br 156
(br 96
(br 77
(packet 8 7 11 0x9d9130a6a0cee2ed328e97bec7d852e172522657c31d862bf4d5bd2dff1f448a9bfca58a68ddf71314b3fe4ad758c0c7d90b1f72f15e45d37a49378fd8dae2161736997d269e56c69dae2634c4bda74157e771b1861e616147717f9670f3adac2ff16141c4c45e7b3721630cb8c2e9e30c2ddae1bc5b9e563037f8ab8b6ff89d2d6a283172b7130d2ff22e3fe6f492be22ef37fc7da629aa3c2c54c89d3542ff40df715)
(br 68
(packet 8 7 12 0x33c9d9fe4be26b729a5361629f1b978b78190f18f279d8b71af154bd06fb13726ecd8d850d2d8e2967dc549da2a81a2daef314b43d1b1aef35a8097a5c54a5bfdaeb53ee0610f133fc7fb3c43d0e45d220fb31c55feb750a8c47ca7c569611e23e872ea8d9a7b82266b63a844dd4b8fa8c21c8b5c81bd1e6b122875092751c0d6a24e39bdc52d177bc7c5bc0d9245e1ec30b94d69e2374f2b610e31a9e37132b67dc9e5e49c45c4e2e4bc3254e296a79850e14ef35cd347991787820e5e4b1ee9610a9f25ea72e4324c610ea127ca72eb3683859d84b8c7d2d42154cd4fc55fed3)
(packet 8 8 12 0xa5bccc90f79dbec1164ac4e2e7f8950c63cccd1168734a9e76d3041d2cc9066a0e764bd036bbec24e913354ed35888b90ed36288b12fb6d2c3fe96d322651dfe81bee2a650594a8b914b8abcc8d94b8ac2e9221f1b9d84be263ea9c34d425254f1520622a790fb8ad85061652a43c87a8ca484b9db4d4eb1081bedae8984edf6d744c8789dbedae89e54d23ec85dc522c53289710625d155c8adb4eae46e768522a1e66e43d1b79abc42e2a3cc7da8cfa33c44d06b14a8cf5c87da8d8b0311b67852d377fb4c9b885c4df6cf8a8af1e77162a84834f2361f77d0d7a4c6e9e29e9b94d7dc561634c3dd9222da7138b9133244591baa9137de04205572f5a653d67227037ddf65f3d)))
(packet 8 10 12 0xff97ab48923a5a813512b92bd9a8119634d8a49c49e2f812c31d11765927a4dc67a14c7bc0d12910b7448c55499aa10a0b363612f54bdd964ec7fd044d87b9dc743fcea26d420f6f79da445564e142f715537ac6ba2b54ecd6987dadc45926b109f25d6246c5093ba0cbd4ed323e3ce1e29c16d4e6169ad4ab8fb3cc458ba18d5ad317193a96c35091d1ef5f05bbee3b419d89b06b7bb0c9a93b2e682d38fb35135b15a4f469a6d6215ac55094b3fc7b895589431d3d840e5f412c447e7a1a65b65e34e271fa088735c2de069b58a256b4d))
(br 150
(packet 6 8 9 0x44d3f1e6a5a5e4bcb0d2dfe0d345d9b5b89a248388394d2e0c6469ac9fa0e8730883abd0248cad12e1c54b3d41d52c527612e61d6e2ef7)
(packet 8 11 12 0x4be7658a6c1ef2fb2a844ed4e8189f11bafcbe3e891a647de630c69986a14f5ee26d2f45c4dbce375b13602decf03abcee3a9793b057eab3b49cbc55536f38dcfc69887e2562978c71ae4dabc2cb3b69a9e3723089898c32271b579137b9131273d2274922612f3d206898ebdd6a59429652d5ec38b8b0c0c9eab7578ebdd9b6912f8d93d25e9ea3b1b6993b14b170cb8b8cb3ee7650c749dcf5ee4bd1d2368921e4eda6a711f07565c5e7630e3a13b52cf4699868930bdc2760827d69a967a2a7034d8136b79fc0d12b15a8f710344c74798f369828676d3142116a144b0dee3cd1d8dd6c9d8c316f0302de776781d5e3a2ab2f476373f1a60d350c6d4e1ec9786bcf55f1b16e1376157c0d6323668af1621534dac6aa069c7f0a5b9ecec30e3e0b73b30e2ef71ae3cc4d89f26d12ff8fc0d835d))))))))))))
end OMA.W315FirstRed
open OMA.W315FirstRed
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro r h108 hp hmid ex0 ex1 ex2 h3 h15
  refine closed_to 119 (by decide) [106, 153] [120] (by decide) (r_init := rr) (b_init := bb) ?_ ?_ closedNew r h108 hp hmid ?_ ?_ h3 h15
  · dsimp only [Bit]; decide +kernel
  · dsimp only [Bit]; decide +kernel
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl
    · exact ex0
    · exact ex2
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl
    · exact ex1

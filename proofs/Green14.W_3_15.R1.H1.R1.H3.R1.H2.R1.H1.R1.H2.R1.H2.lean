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

def rr : Nat := 0x2000000000000002000000000800400000000000000000000000000
def bb : Nat := 0x2000000017ff000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem closedNew : ClosedState 218 (rr,bb) :=
(br 126
(br 103
(br 125
(br 129
(packet 8 6 11 0x49858a271da3ce45b85cac458b340f28966d163b010b18e93f3065e08b5bae45b98e30b395895518b6989c745669e29f598684eb46ab2da39450c12cf63acc8c608971ad532d9ec445a452a0e8e51d45162b927ecd918b09622c3458984189513d16b7b3d1e3b1921a35d1da49014b54312f88d25120b724d52d70d754a3ab9b0860a23471822a622d79e8c114b2ced35cc0458c745b93d498b396f4b60b5e3329)
(br 123
(packet 8 6 13 0x2dc69ae4305ae80a6f0d2722263b1316a16e9b196b99c9351722fb4923b6944d142dc4dac59b3980c5c689490834aa03296089b24c4d98aab5491d1122029ba2ae49888929691808b98ed242a4b70d344ae6df390b768852ca5822728e9cc23a899898aab54da4a230460a9498aa409b60cc5af7d26a406622a498c4c2266280a96d34b3284a54a2c6730d05154b2952583012722db398e8b0939b6c8e52b92524a60260c8ea035da292f17301a584eadc344daa923aac901346dab12521129b69ae67391052b060248cd768da4f235d3528e97cc4698d141d2d6a2dc106976bad486a3a26e8b25cab62aa4245a651424537591528ed8512564329a76d62ae65b11)
(packet 8 7 12 0xcd030436675396623d371314a3cece669cc26c58937231594a84ea6e731f88d8c80a52476320588a75cd1e3b139c8a522eb90c163a2f139689b4742c49cb3603170a59e84f91751d365358c46c6d312d202a58b8a516d97c6480c5d06615e61664194b112ce9c826e6283a38a72cde7136394744c19e03171e659d17b5879b1eb2529173ce8f19182575621ec3da7451cf6b18991931497ac54a4bca4cdd4723e1ee03935cc45a74b159202a5b38c11828b6b860ca4a6ab2535594bc063206bd571b732324e6ce22daf2908b6b9664e5a75b888465834731c19e8e4a52e4a5e767080a530d2031945972b102c54e8b0b145c0632cd9184dd1c334e6a712334c52906f3b3a5c33506254a588b1e3e16641a3c59bcc539664d96c2b73953863c7c63ace29eb7390892e51f4788b4e273f)))
(br 105
(br 139
(packet 8 8 13 0x62886ce62228e8b0b651d4a28e8b66a9c8facc9c92eb79475bed64e54b978668feae9b8cac414b49628226264353662d262233466a971f1551f466c7d4e2ae3f2ae9f4dd1e32c121a629110a7608cd52d67559e819b193157a9f232a7a3be4112815396629347458b128f218e840a9c58a2cab2aa58a3e9b48ae4599621ef494884484496c8c9d58224423a6933867919392ab192ea2d62a70515e8aa836d56329c9743ca728158a6c4653e1fd364e45714d8c9b54944acd9a12e4ca9c3facc299210ce1a47ab153881445668b0ee1dc4f68a90a5efe4853d8daac86ad20652b9fc2de7359dfca60feb327b0d8da6d7301)
(br 167
(packet 8 6 14 0x11b137192cc0ed2619d66b911d23a9b8089ec6c10a518eda66210e474ceb30ee9b8cac44647ac0446e033110eb14f8f929489ac44747fa5d627b6287b24d722f43fac411221e02275e8668f7989dc875c8438f5625907f1dd627d4d80dd3e87139259211631bab87ca158e6759a644f5660ec5cacc96b50836296627f011e691ca43fcb99c92380c861a103126cd3dd7240d63018e9011735516231de70d10eb304b8973ba6d621624c99d66758ca2c52e3208c96190c067f7f3ce464852f25e9b898669dc5c98224440922b9908489a49329757669cc294ce4382476f29e5ce64b06e33442880922c11e90c5c8b9232b125a5cee1020bd265d10227cba204d2c139a6e36a7)
(br 174
(br 83
(packet 7 6 10 0x57c86901a384a6f6692228fb3c8c479832467999e0258c2e6aa4dbcc334b68fb38b111258c458f1f28e4e53f9781d4a68f5588510a31c4f41cbd36091ce63f6723a4c44451f239cdbcad8910b28747cfcb713089af955173aacfc9492924293446035fcb880911afe5d55222aacf6af1b)
(packet 8 8 12 0x31480acc27ac518a94c3494c454ac10564f32113652ca61a13694c063a24697a6e22b1101599230a604b29a5d4a4a44695d36f3868b10ee4389b58a441e4b191c062231703067a3c8c80bde3ab92622ac63ace264c42253e27d8aab08362a523ce62a56091d224336433d11d1e73db4aab3158913043a6c29a5e36f32522b90e26c289dd62910c5909231629b98c75724f49b821ccab949c6c2e52a2e44dac5e71f1494de427bc742b6774f57215665242f7166797a91f4dcf74dc8e02991114051208543a648e88f0ca484b28f9dd329323e7b83c9ef013baad72b5))
(packet 7 8 12 0x57c2c58a55d673d09fa385a68f319c9391721eac5b4d1e43130c509baba7b3179931aa89b1373780c6c608ff5883c85b15ca393dfeb109e28e9f66b05361567d5c88199ca59019ca6e45a1d67190ee1dd5622666be4b940566b50466736f1671199cdbcb6674be2626229666c06bf971554d8b4c0555c5d5e36a7))))
(br 90
(br 101
(packet 7 7 11 0xd11c48722f2d0b9908a3c46964742426b4bbcc91bfe324f45c922d19690d247111570126f6b1e610f374984389e9345888aace6d1b1c9c4de922933d6893111fa5d26aa8e827a8b52852e7a8b54acdae24f594f43b92e295674b08ca2d4a173214bc8e031b107474b5a8e025cc512b98ecdd2610152c5d06f7)
(br 89
(packet 8 7 13 0x13d45b5c4ddae44e3a8988824cf240840a2e7a24c27a2cea6510e4793d459c479843bcc2db5d0223ed747622898caa452e2622519243658dbe4a5881c66c249c14b6b99e371f44809f40c0e336120624c818d78da06320f381d849b21b2898a4288c6d03131485118d91181b5c93852e064f90bce7ab924614e8b19a2e539b1c8e4e19b232423ce336b818556bf191179ec1c2976d9e96d8ca641e54a52eae48c87539110cd53cc4918a755cf49219b498ca263701)
(br 85
(packet 7 7 11 0x58c9c1a3219ba5c244d62b26b0d6696882f89f3b9572931735cf48ba87215c9cc29c6b6888ec042f89735a45729310125a246433d4757303101608894e5220d223e07276889093147cd19ea7c908734491f3467a911a227288ab2913c846b4642131b6d75ef015cc8c52c4c5131d222d77b8a39dca3a3ad181858883609f407e9d9c9198eb458f13)
(br 121
(packet 8 8 12 0x93c6c232b2d558ed10358298d7218dae40fb27298d6d18ca5c908c2c84d625cc71731b68cdc464b62971906b4cc052e0ff8cb1d4e3fd1d1fe29e26c71263043fe33650ff8ccf52f0368a0c4861a20693d64538d74ec84b5d2e3234490c6c608a9588c12c45cc86d6206870d281974438d6b90699086958bfda319b285386bd25a226446ca646c8dcdc4bc8cd65b0d70ca9781d7d73210d7818c135c2d9822070d90ae6d614e6912e7d12e47893102a727cd6b906b8188da9cd2d768c667a112d705ca66ba3453e650b991a9c5264e12ed19ba4c49c908838cb5d3e072b910e24cd6d14bc0e028b)
(packet 7 7 10 0xab9ac5b043c6c764b4d69718e23cb60b65920d3a1ad2e06b4ba448396b4486a02292972376b8c88c8d790d941adae4fcf421d431ae0ae35329ad3e19491921a79ad2f015c83b0ee438774ea4c106ff8c8a4b5e7a2e4b11728780a5da28b)))))
(br 85
(packet 8 8 15 0x1131261ae40607298ca643dcaa926f92023ddf28b8d8b111b908c50b788a449e8652452a4449f3cae516a921a2e64246d55988b91d40fce63dcb63c994908734d9b47b87b9cc79329de0207990bd42de0211e5748ae516404246424468e24e4b9ae02652621ad735553b06475d046cbab94f9136b91b11b4d881d1f472d20689c663a2371d1272363ca5d3eb923625c8bac84aa5c8b1cd6e9191913202202b939a0651e271123212fa380848a5c8da076324e20c9e489e67a46c81a8e939ac4cb164289c8d8212d89b147aac426e467522648d13a3a0d8ed11224e6460ea2ce5a731724f5232393921247118d880a3c9096214c1a51648ac51f2744c918b99081e5729f0b49e647019ec6d8254c2a6231311e908c59c9119e88f11f3d80c8def17)
(br 75
(packet 8 8 13 0x2e435e7ad10b9a78c768c6435c1ad7319088cb5af3da78d71733d688d71116bd3c1675cd754f80c8c6b8809af4b688b92470117288b5e9f1960a2c2232723b1b28652e474f090c74a5a37235cb443e4a5c64e62364f697114e6471754b2c136b1236b9538438a535ae4a5a0c4d88d9dd16a760863936a710d90860c867a2631b4365213d1cae4132655c86953b06028bae88d926a91654688da6d624f531207216093163c8c438ff0f2236cab91362ca6926dfeb154835936265aea7075b2a4628b65265fea90af87bacc6e3e1ad032d813359809595267b1b132594f74b1feb5d5ceeb960c65a2f3)
(packet 8 6 13 0x2c69e35c8b2dd830316e13af35889d44eca41c68adc3fe964e43d5834b53bcd0307d4e89949ace9ec701aeb9a7ace3653e061e6d1166294b9345e68b02cacdae137b2a2c98d3cd179c6c1674ba786badda30354845936f313e1728b79c0d8209d4da06831522a5662a54ef316e81824dfea979b458e32c45994659169511614e9b1214c6368b66ae40e6b94d93d434242b99ec0d16c109f5c936136b92cca766c04799311319bbcc66c063622cb38184db058f4f0cb8c8cb152b39088b46cc180c5c31c608a95ca2de649d9609e46ce6c1106c74db46468d))))))
(br 123
(br 105
(br 139
(packet 8 8 12 0xa119a2732f7dac48e8ce29afb29ae427a9927aa509ca3e894f65eb93982e52e5322757113ab96cfbb7a9c4ad7216f9cd3cce1162e6734f27b2b97850ae5961635ccbd4e2034d304508fba685cce501b499c95cbc172973e5420f9b7ce61acb4da1c1f67714e8b1222859a5b101a68b57c844d25829b1498698a315695888ec04c51f686a6d7a53b5895a7ac92d23167ac10f9139b4c065614ac59e99eae4ac9cc3464a3b490c564cf65e9f21a44c3e5160eec94bae58a31464be464a94628c97c9dc7c8a564862dccb9acf3d5bd1f5ca5d96ab)
(br 125
(packet 7 7 12 0x9f84484f5926352c4444c056a4a48ec044e65e19a7765cc56226c4da3c3f8730cb311930d94864ca622a50333385f25ec947a2423e5765973256445318e97e5e975ca4c3267e1ecb987a264e4226b6b927f290595295b9ccbc5a4406d2614492f32d622c480a6c80a7260c6d48a25733188a1c113115288911d5894ac54069a266620b1988e69b0c518aa188a95829f)
(br 160
(packet 8 7 13 0x971629b10f52a3c4056a1629721e43e573f3e5421f3291f23e6720968364cbe1a3e48ec044bd1229f0f94ac662930adce422d424854ec98689e9eac94e6229592b3d45bd1ea7879214e44ad1ef989a1c5897a4353110d7cad422757989214be1a1cc2468998a1acd2db054e2c443466e3582a70cd23ceeb525e335125aa2c17a60a26267b509230989f50a958859ec4c2154ef50ae9128b509eaa562923246bd162266629184be1a757cad42c662399134359ac14da7c0c947cfe3a2f60da910c952d6c27d6a9b88a3e460cb42cf447597370a5aecac14e734ac538c942cf54a1119c844b1592857ad6e1e0c996db495863cc61e2663b5d12364d2c86848d127d62ce626ab)
(br 167
(packet 6 7 11 0x2c66228497cc63a4a41ed060c21e91d3eac4afad59731878486732f86a4c60962067c5cad72137aec84bece61a8987b29e1e87)
(br 174
(br 83
(packet 7 7 11 0x14a3f0b75f096415364f51fb992195cbc7a890b254a14af914ac95a8c910166a2444592a55888312f41b343b9cc4c898c4d1f4359a5b0952c87719a4b4c88296d129b60a7c2575b10f89dbd1e192a5c343995f9c845b26b71197a1c2963a416564851d2530d29847d732303eae4da27a27c454ac90c91925b36a1c2251643a7d1eab)
(packet 8 8 11 0x2c47c91d808cd58a7c2e52623b012c48e88758b153e4b08ec043e626a15e8cd2627d19a89589ec2848ec057a183315891308982a4d729b0899f44f98e9b3d889b142428e9dc9762daca632426e26c10649e6021371f263136094d1eab142294225ea776491d24652be4528a512e858eb258a48466c044e65e43e530d021cee9532ed2224668c35b123adce43352b30ca5433158829b252b20229480a1a6d58a6c4352b9791d15f2fc3d969326257c22656c521c972981cc045286114cda2943f8c26d1fb251eab5ca2c4495612164c3488a254a21c66a7c428889953e8b0f95290ecb5087c88752a4c3f88b08945b251e30460c0447d323e5926110a4048fc4592893baad7248c5c90d589133110d58c845c8ea1e56244c4413f118f81e93e8f91c0536b5))
(packet 7 8 9 0x182588b1305362ad727d0b9498a4c4cf61497cc4d36a12421ee3a20244d629f21e908978eaaca6c508ec0421c7755ae4fa23a52e2349508b1cbe1ab511d2de434f91d2530d21ab3a7c9092986a1ca64ae5ea7))))))
(br 101
(br 73
(packet 8 6 13 0x41c325633712e20d625cc1498972404275433158c3c4a5620aea11ea41d3194ac58f4117282819ca154ae4475421dd4d64ac66e2c43d4a158b1c98898a0f295c8b74290d1ea7958aa61e2a4328435491b25a21aa69eb94ba2c4b47cb2622106a92e60ad10549dd4a4754d5e84b93138aa57225a2bb4f87e0c1f92ea6dcd16fb28290895c84afc3e6229321021e352e5060f0116310225cd2b944cc63a294489015c8b9548c2abb0f14fc1854cdd574112e0d6ab54a4513318892b47c9b87f11f5ca1d931b21a2ac48ae4a7abb3798c3df2b5)
(br 65
(packet 8 7 12 0x1290d126c9e9d262c712bb192168abc1e461b1840549889f31fa5ad43269a4adf28398e089989f30f41c435f22631d080994446624fb1c7d135d5a82963b637daac3ee1a8891f0c9a09ce3a256445eaa6c3c4063a4b4a2d065307b991f4843ee631126241ca6a0f8da08a51012463e897dc76c6b715e113735b890aa4326433d064abce63252f015296715e4e56e8089d152588ab80a94a088fabd0e9764d4c7a85ab4490aa43a9ea34b252e21f01296242b555b254b73a68b523e18d649d4e627b2d242c5b9abdf317)
(packet 8 8 12 0x478fb0ce27d2caf43845e96fb5b88ec6c9e93d24f078dabc435927c91d27b1b4488f27aaf9012fb318ea26bab523efb15f1755887a2c2af0164abc8d8af16ad70b0a955ec99b88b7da1e866315e116a109d68d2c689720c917a2c4a942404c935b455e53c8fdbc0d650b255ed1a9a5c4b972fb438c91118b8adc5d4b64a5c82864abc5495ed187d8d6e31c88a02244476924054a9d0a142abc0a767a5a5d931723a4063efb1f26498e17221eb71149c2a5122a4ee2258f1d7dd8d5673)))
(br 125
(packet 8 10 15 0x8985a96d064da1c4b49888f8ec4d16222a912e44662b5305069f2220a3ce5924fca988c4d16ab08ec053a04e975c84485594c6754ae5169313632451e629b88858ca458d139f88922641ac41ec8f41aa6631143826ce67b55b1c4749894dc295d8ee9c4789ec44336ba19b5dc298598ce468d9d37632ce8b1393342a6c2b94596723a5144c58536ce72e5b22227673634d94e462d298c442c2892c3239c94b2975f988d1029289adce63ac91926888d0a05aa145494d122e53996d6ca3cc454a7257cb3ce5932388a2e26094cf61ea51925a4afa8f3188c4ca7abe3349ed7d6791a2c6682bb314d90166dbe465b101222c18f901202a58e89ec442259b3991889123110b795e462a5018fce48ec3e63634194f21f4d0aed3f073112e2631fb785fb996d26b7)
(br 85
(packet 8 8 12 0x2bf4b20f4145c052512b513a5f1e531928b8c535d3da0dcc2862e14e9e8a998d0517b19cc4c51f35880d053614229d926b26e9b63a4c888a5c7df20b544823d17317cc3eba08962b245493117345cfd0b1102b88529b15164855ef9a085250b1d2624c56a8bd2c2e6621850a5045cc862e0899c8959891ea910a2267ec988a2d6e47c7cc3c6ba1f5d29621c9b5b88ec1c45adece0fc8ec1c325318ed6c988c98ed86af4163c4c8d90723b6da089b46c43d4a475374198820d4aa9192c52023142ba3cf2b90c9628b988a622e6031d202a7060a26621129b80ad432626808b54f4aecc6de2b33d2233907a9375b88c743154b89a7ac913942c06cf411522e6723142a44a93e8f3d909471929cc7c548b920cf33d889392cf3d27a5c8649d42552e6b57d74485823242988535ae55f4d80c5d6f23)
(packet 5 7 8 0x41d072d0b5a5a1c22447682a5ad5062ce5cc74aea962164252e63471126894b50ce646b7)))))
(br 128
(br 105
(br 139
(br 102
(packet 7 7 11 0xa11662467f4aabc5788f9dc3ba85621624546c448852e94d66970a158895ce495d8c4b9160b667b1ac6461828906d45912b129248d1f1668fd353d90a3592a7196b78af284298fb17aa14d91b53a269a0a695a9c9b609551366d242810fe90b256687192162c90da5ea269a29c90a3f4708b23e89a4b25822244e49c8a2aab698c974af6b089a491916d69a0b256630465c649094b8c9b48d91965abe469f)
(packet 8 8 10 0x2d2970b4e0d2f2127a8f8cb0c986cf6de29c58996a1b489f12c326d255d2f210b7a1d933d598b4dbc659544bc845ea544f54f8d81f67a3ba1596b191abc4a87f1972357891a3459ac54e27a4b29a4f4fba28a75a6ae670775384314f4b25c6d2e116a718277242429213b95528b6f4bdfc5bc893b93d2431f4bb2c88a422ccaf9ec6d562ab3527b11272307559aaf415e8a1b5195e99689222435120a6abc9b04a2a425792b2bda43152e4f46593942905661354bd2d7a0dab30774c8614095d0d44d350eb9))
(br 67
(packet 7 7 11 0x1675ae072105ccde0695c64a596907f4ddac2989d4ddbe6f1b090cac9b05db39673face062b36b878b327f192b6a3c3d1b4c847c3c3696652ca4d7ed71b5384c6969f96728f4b159b6cfe3214f5987ae5f729256297498d92b46d4e296afc6c4f61e95d1cafd9eba46d2b17a46d1331a09371372bb6794919ad95952e622fea5d1d679fae5f711)
(br 83
(packet 7 7 9 0xcbc6c6089749d3c609ea252c14883ba5c8daac0ecee935cd7424d5e2475d04cbd4e69f60a541166d5ca722bc3688ddad5649ae50a0aa18c7693172ab136578691b4b3bed72574bac4325661828f14b47d9c506969ce5e4611f8d86d47cfc5ccc4588afc6c50a37574bc7526cd)
(br 75
(packet 7 6 12 0x12359bd4af15e0ae535cac424367223232475b2b879890a6e474c5a6321afae6af2b49a2caf83da375f4987d2f44cac4162993fc8d3f4f18a14b91bd5662655e15e792f52a46d232cc8b668af0284af2366a2d6341057162cd8f85cd148fd2e6efb)
(br 59
(packet 8 7 11 0x99103589fc3d91b4cabc8e88db041376f8dcc4fe9f0b12d5361329b5c8792e48b2d59a9308fd75722bcb92465cac60630440e46af2e67a236ab247039085cad6ab27e964851f0f69316a9f66cdc8790f29f2347eba335f656d31060a6e07191570f155aec8e7a40c26293bdd3c314bdc7d825ee475d9083356243d1f55ca45889cd753f231f64c4fb878b9136c14c6222bc2bd3f5d91cf416b55d7d3240e3a574bda7e472119826ec190a4627cab8fd744fbee9747)
(packet 8 9 13 0x608ab5a9fc315ea2d6ab08b55a3d7224659c0d5e790b35c91f40d3626d3e04c9eebb2357ac424d1f4d83cdf69b47893578890aec8cfb41166b54fb346290f2bc9f5884fb056a196ab2aa1627d2b7639194b8fa6c22d562245aa6d9a8f03689b3dac532af1822727932e469fae88e87b3cd629b08923a9b66a3c8ea7df7470b50fc5a9035889347d9a574d82d59a93478b12421629baea6493578f52962c4a5bee3e8515f030938da3e236b58e816653b7c6c14edf5d47e46cd4f898c6caf090a669a1367f98a4c5a91d2d5661627d07d4da06265671da690f236891629998a7eae132af19a4653606d256ba58c8d5ef307da6caf3d866bed12932621034dac521243318e8bfda46491e32cf35d91a7e8e67))))))
(br 87
(br 101
(packet 8 7 13 0x8bd5c83aac49c6b9ea5c8fa9e5991b4bd7c0d6795292e4aeb65260e2de45d0a830791ae7a9764841e4f3d20eb155d04106b11666b458f30166ae8358da479a5cb1c1c798ad9ad0eb35a96368c64b18fe32468a750a2d31712942a0d621631766c3c22e51cd13ecf6d29c92922f694e59a45e4e1fc27210c9e98ed35b42ac4b98a39eeb7274597f29e50c9ed664e2d34f8bdbe36274489ac46893ac5221a23bd1d275589ea144f5921a3679c9456f5d20eb395d93d06c723)
(br 89
(packet 7 7 11 0x8fa0c9ed7c8d8f31329f93866c6c1edaf03af90341c649093d88cdc1ec90ad446846ae4c9b3a9e46475230f7374d81e5730f236c906b2653e264f626466b256353c8e7b5d18a4e4c9ac91b236870f38d89f919e67a48c91c644fe328d91b79827e6e6b24e7f29e46c966d044da422aac99e96f2dea726c4796c27b4db7c6cb9a424648c91f53d345bd374166d8ccface27b4db7a7e4717)
(packet 8 8 12 0xa547c20cfe668d64dd3620c26e7b4594d90b244aa530f01acf6c990a5d270324e2bec96695f27a24d9b414b88ca0c4bc9ecef31173588525d265bc25c778b9a3210d646e1a1ada2314a6c5c4d90a4de375d909e41a258cbf5d8f81d4f2d1ac86917c1a243489d44d86b22ca6794b81acfb4108659cc71742a564619a58a6c649629321a4ac58b043d8ca936489fca61e59c0e69bc1d1e4612eb112a93a0a2c509370f210c5758c8c66891cfd6f58d0536b509eb06364f6562c5218e88f04355936951221e451cf28b4ab14a380b27521a3d36b191b4606b7)))
(br 96
(br 89
(packet 8 8 12 0x538bd9bc9c16e5b0aaa1e4eab538b514b4f56a613fc6c484439e7193584fb5c875ac0c26f278f852c5bcde1b2916727b57a593526e6f218185cc444f56b3716e1cc8b3d88b173a59eb1f53b263627e8b0b98f87996f1f9f8b781d9c5e85719e07371165e8ab16a50a7d4f2791d74b082f69b61b78bebd4bdb3a0e27b698784595c8caf45566a9ea9c55a764e5253d2aa9e888d257a7f242446aa0f53348764d2e92193499ea9e371727e1129f2345b89f15cf679103233273da557211f4bbcc4fd27919ec81add9afb)
(packet 7 7 10 0x117939366313e9fa1e83232949192333d4fc0c25e3249df64640d6b58cc0d062367f459571927dc9c4591b3195f3da5d4e46c8f8632324b0a764d26369711b16f9ec866e10f5927b4f8cc0d36f321e0d64dc8c9095f35a3e48536738d8336c6837d89b11e4db4455d16575364a55d7d8831a29b13648c9b2dbeede57041a6d9259d8160e4648d6a48491a6da24a44365219e475d7dd1e06b7))
(br 102
(br 89
(br 141
(packet 7 7 11 0x7d225929304bb2498ca45b4da2dc50a5caf23b787914297498648c95b93d2333f4ba4d17411361ad1f15d2e5052f4384dd368ca3e6b4f849f0a6726e8704494eba9749ad45053d26e4de9b49b7c5c4588ca4d2e20e7d1268510e0b72f49a256a4a494c1c97aba06b41a4a241265bb5c654241ca0b1b552822428da5d2452e933d0468fa5b45adc4bc7d92a7)
(packet 8 7 11 0x358873fd9c5a5275f12641d5c3cd2e21c7f10e930a7b3ab6317d8284f65791853919b3ab6fb053c64af239cc9c29d263250e14efb48e720b58ebcc45cc7231179188753becfe464475922de46475690ae5bc8e828b1261365726e933f92743ad44756efb819412464650f1787d8c8e88696d8cca48e8285ae938ca2e8221d6a25f4111f4191f23b414bad5e622d2714e7b046a9d16b723a142970fe2854e7b2b846c0c21516a75bd06465ccb9c8c7992f8cd9c4e61a2b32f8cc9df73f))
(packet 7 7 10 0xa712e27e8953bec8188b8d823b2745a4d4eb913645d0e8187d8c93f91f46d1247d1b4ba6de6b502451b23112930891132316d36b511b4a66e2950612a60d374791a2c51e460f2a548ec6fb81adc57646465075086d23283a856224c7da468b43ec641c8b93f4b1270f11723eb73992949a5c60d164653e15f35ae4b7822dbcd6b74bc8e36cb))
(br 89
(packet 8 9 12 0x9b119a08a74fb2427caba4c7da9d02b90971fca76488c86b5727e4f636a75cc84498bd4e85ca9c8b9567f0ab3fc0ec64c414e67c2c644de33211ae1f415673a4aa6a564849db5733d8d9ac22c7f6b921126838933fa944589b338fe1fd3ed764849907819fc798879fd264f53f575c9e4a095f879172825cc9c41e825ec0ec649c556232f08b53826f0b11097b6c665efb282f39f883926b913d889075c91787a9c5669215d88a2662bd2324665e0b2a946b492636da58a520ec99ed063687)
(packet 8 8 11 0x1312229098c49d561576324e8b3190f25f3f41bec8d83fa2c8da5d3f0312f40d362069b0fe508a742a2d4a23e142811195098d4f2f11b318b94fab66b1062376f4da1d2ef321e0e6891ae35d0a25d373d2624989b91c86362628b7d86ba2c2432339a6c4191d48d3623a476469bb790c91a5e2ac295128b3c88b03f3e9198ea6d625713fa4a429381adc9a9623ec10e8f7d8fb45a9507157230294c3599184991921516a558c3ec645c45ce76f24e9328621526971ae8ecc49e9270715622d6e0b91dede6b4b9073fc8e36cb))))))
(br 143
(br 125
(br 105
(packet 8 6 12 0xc52e45370256ec28913e19a7f1369f8bacc25c49a9d721833d87ca40574ce8564a970a52c4fec313508538c14fc4c32494b04ba32562a56287b12e5851214f479fa4d73111624e69a08950982791829527e27d3f428a727e9652d2eb1528a6ac44fe8e936689fa4c2c5e619e2e97089339264142c6de12e63add9de6a75cc642e451ec69b25cb1a9de625f11052a744da2696c111942aba2bb11a583dd1e72b14f8566df3728f39175a3cfd2731)
(packet 8 7 11 0x79d9c87026eaac1419963042c6323053f5527f3959d2c043a3e3273b188704f99ccd2d89f20b1d39c656727049d1e4bdd5e651ca3cc43faac9fb1860843d66c6153119ecdc94866ac4c108754dc6332759931183291825d662888418a959c46c66719a49860c64cd5996d6f0f2729f87532c65d8d5626d0f2ea4c44db05061624643dac61f75136c159d2c4493a558a119a894d852c646507944a6d6623258b3507635b888c3c94a9b4b22228f11a599c89913a5a74398cd4183dc642236b3dd2d6626c47d2e273f0b3588b198854a0c20e9620d528912b39844c6444b2566a588d8d0ec7))
(br 139
(packet 8 8 13 0x64a724e48ca73675baccaab2c828446cf3959abc9e9630c564d570a2278527b5d16333ae64606725d9723a58b113e5389f6696f4bb0460853ae42eacd4fb051219a9f136970574d89b4bb056267097b7b2c2c74d3035597832512031a949b3c99d629f65d2e32293632fe13d14ac520b26965749ed2c5fec74960e14b38b91934925e304b166c66c74d9096752466a5f55232335934b1622aa28418d72b186b26961734b284b1c8425d47408835bc59d8d92b18cd34628a2d8458e9a58eaa993383392f4b65c8e72d3)
(br 104
(packet 7 7 11 0x2723e592ffa5a46c720a1371b9b93f0b54dc6d2ef321e242939f8c735e627c83dcfc4e55e1397cd0d8f0f21f1b0fe46d8f4b898a91527321e3167e970959cabc3983d8b71eceeafd1b1e46ab10f5b88da1e573f849a96b92751b4b8a5c9c5bc3c4dcab938ab879fc438918da5d6a12b3a9058ea6c918a5ad5233abfd8e24e7312f4d139b1c8c09f1191ac55ecb)
(br 174
(br 83
(packet 7 8 10 0x48df248d12c712e5b9822c4c150ca1c4c89ae63d6bf1b63aac46d2ef31059396387827b5588c144f4af7cc3e262a49f93f57d9c88939316c221f2911a47cc512c79191113d88973a58435127ab1ebec913d948c2985c9d7cc2dbe6212a3d7275f88c3e36b310564833912a55897357d56324b7c444faac19311b1cbc325364860af3b388891130488912932d85cc1488c4d568f18287bce8ed3)
(packet 8 7 13 0x15eab236f31122733f2c7432e689c6c44e376b55b1c49c1931b21ef533a1c43e36976291b2967988932636976089e95f86b255e242c52a69b0c9a496235d82021df265509848d9828d98a258eb314212aa510f48cce4152eb920a60d242c64646d833d94830a5495a244bae44b84bae6aa12eb950ac66212eb91429eac4166674f9373b8ff2958e46d2ec590b4c88949136f9508b0be41a73950c44c217321b29114c67a0b33927a1c4ac8970eed3a5c85394dc349186397da6a1588b34d4a4ac33921a1a68321e2de47599e91b156d31a7050d3bd849d565bdd6c74ba4c44a592352d8e4dc3fe96d78d83fa1c7c8b758b2c589139f98510ef98daae1e21f3721e24d62c769cc512b5))
(packet 8 7 13 0x284b957aac8dbcca5889c6d56c714b6393f0499054bc9cb6af7992f079b0513311e7210935792726e3fcd6f3112d74bc6418289a58872263231cc590b2636b30c7a5a0a0c944e36c75594b13f52cab156976b9732e74d12f49185a4d7c94a9a58e7a4f53f27b85a4d2c2aec6446975564c6d6646c0fa570a4dbe331b4bacde6a718e236222674396ec7a5831d834b159449f25bc7cd2e271b5581831b8ca6de6296c727e02be9a978c96e4ef3111a489397311aa8aacc44fadf5919a4853dc989ee16de4f5912ab93bdd266e15c98a228713d53a7e962b32757c4452737087448bd8b3374984996d4e671374f85bd833d26f21798ff13f2f17a876ba5e331b5990f1314b927ba8b357dec6b90f4b1372ad6612b98c14448a92968998c444dd26f9638832ccf95789318e31d26f91625b8b731d273187d8d96b5)))))
(br 148
(br 125
(br 105
(packet 7 5 11 0x305360a78684aa9d42c10fe296635392eb152821b592ba5c97a1ea75cbcc2554a5e89fa6c27e8b5388ecbd2ea55888299c26cfe4bccf3725a9721e07364cbe7e22505a3a9d729314258a9610f799cc5080e72f50a9d92b321a263471e6a3c643fa630da58bac64819e70d9f842bcc599ee1eb15289ba634b2b62c6cf3f27e29cf3b394b4fe8f1929657c24cf2c906d53a467f11193b491953c3d7287)
(packet 8 7 13 0x81a6c62bccab24e878a512f2f43c97cfd1681a4c28ef313d2c516938783baac5892ef312e2c35b3094301fac54b730294ef73a3d6d169393b2c8190f3f8649727f93827f2f49ae52e24c79a7f0553849c3c22c45a4c9f926c552b241268b79853d661eb943acc14eb327a47516938792317235cb9b4a4e06b702ebcd72052a2e4e4fe1af36b820cb3a5c3ca593a04ae167b4b87858c3446458c34f74b16243cc944da42c6bb23a3c0d6ec123a10f88d2e6247435e7e35e4f050b35b9112dd7a3cc6095c819acf74b8c855c44469370d156305e7191e648d3705538871073f0515584950a941e70d1169552b058a0c95981e61a13b855d6327b7991981829e1e64acc64c8c47a56f345a9562c7))
(br 160
(br 83
(packet 8 8 11 0x12314a26d2625646c70af18e18ecd578fcb7648cd10d66ade1e23229446b36622de7b0f0b6cfe32528c12a56ed71659099a838ba8b1b2dcc93d2632334af9eb2636b321e106c1438af2cec79190f56d2364bcc2bc9b588c1245560a166b050e4ad0f21e875290f1375b23658aac8d8732d245a9486bd65e876482bca5638a562be425d8a4ac335130fad897b150d9f8870c738a9662b12569e92b0b1335130fad88f43ca4c6c62cbe7ec94991b058a33672bbce46d3)
(br 73
(packet 8 7 13 0x16d62b709707fa4c0e7e192b70f350a5e36b30f59592716d58c0e0e095a0ca7c3d62f39f90f21e3ce32a123a1433187ac441e32c98db1c21b3f10a7110d9fa7a91648c520eb758abc9ea7e4f452c3452b1448592af5984acb646497a7f0d64bcc4be0f0314a192a1a4879cbe32166972ae631b638af17a19a9b58cc44bcf95e84bcc562a10ee7a94ac569a6456cf25b8224c2c90f33c88709736a2592b110346cb6232d746ebea159840d2ab720e25e3609735d8b8387b2c43d1d6b897a5d0305d50a1d9a324165928710f40cc2d752acd522c4c516981b5c3159238acd5e0e2c507d97a2421b3f46d66c9038b5c12cba0ae5d2a82e96c927d236909843391b3091b8cb3566a11314656643c6695f4ad0f52a859621e2852e8710d9fb25e6b1638a501e52ea1668c70c72ca548952ac5a68b)
(packet 8 7 12 0x2ac3cd22c916621ea555b0418ea524679abd421fc48a42af6484babc2ad5f23166b710f3c9a6a560824f233db2c324f6528970e2c943acc529aeab54a2c295a629452a1d661a687a94d72141cc5b4f27752b1d5699063a0c59a85e631c81abc578a16395d561a62cf2ef30d32ccaeab4584fe3234c3c8429e4a145ace1e87529070209fd4260acc52857c3542c7236584f52373d3f86390f0d9f821da70fada2d9232d391a665c3c5798e2bc9145869cdd3f4e457c3c96ab1423352e19a8b6596f09b4bd9da622486a846987722d42af63bce46284284836389ec6d5ecb1823d4a507941a858eb311b43e46246326366b0a587d6d6621e9781a2d6eb1)))
(br 167
(br 105
(packet 8 7 11 0x2c4509374709b9884acc5421ed8a7f242236975891914ac70b13263697508cd19a11236b3536b11424892b4bae66293087ac50e14b0fa392318a86887599d4fe10ea114297052b1e1e464528eec5157b4abb3195ac5268b05ce96a597858cc45ee624a864cbd1b58a9446eba22e96c11f8b9cbc8ccac4c47c982954c94b0fe39a554a272365a696586df2325898d5c5a642988a18ccac12ccf0f2d24bc1cd92526423b5095f2d29b98c6d264644fd728ccac18a9892de70f2962cd6f1677164c6d0ea7)
(packet 8 7 12 0x5bcfc53d2c83845a9d6f0f097908b7116595424bc65ae08b439fc22d6e43a9c163194c6b25a457c4420e873cac67a938785bc8463916b107d439fc5642a5633d87858a2d574ba4c10f4b162f5b28a952c8d25e7a0b14bd8f7b21c9e1263351a8b5ba9d931b10f13187b1e36242a124620cc99eac4193214284aa1562c5578a3aa463d754b064c6d668720e46d0f59854931aec3cc1d2e46b7256192978d8a12c48290a3147958aa61e9345b2c8ca6e126aba0cb9d2e5e2bc2cccd9f85729e96c7918638feb3182a718f238d8236627728eaf0c143acc126b38c82bc83718684ca4c10693bd9eca798b1e1ef3))
(br 174
(br 83
(packet 8 7 13 0x26251d1b91b1c9799a3069633490e16e69e95f2af3d8790f088abe7ac90cd64a62c791acc8685ca5c2be932182860abc8690d57b1e464c53d87bcc9f8a122305b6855d47b0c158a2e4242c582cac79a7e10e19542c9afc6e9248c3261e05910e9182992b988a3c3091221e1eb31922c61e48e0ac59e897d7cb4d5cb48c5d5de71b038a856230b2b162abaf90f0f9882425779c8c16249d7f2e616b6193979ec3e1ad3)
(br 69
(packet 8 8 12 0x12357d84698698f2a1b0cac9b848d5f0f659232965a45bc8e074720af3b39051125cc3c41b25673d2361138527b5b8784acc2d311291b1d43310f36994791844c3c3bbcd422ccadb4c4f61ef3142172ab2dd124dd370328e40d6f2364c3443d1b5988db25051524f68f0f798ab242b7106b11378283dd7cee51e56c928e51e1a2e60ac181821b273db2c40d475bb04a38c99e8b3cfc9fc1428e65b3c0ec2af1429b905958ab21e609e479a854ac7918a38974a93d1fd47258b30792c5567725c868b387a1d92b92464ba1e1629e9fc9781a95a6c5027a7f738d985121c2cae065cc4467f034f42236dabab61af119fcae0a40e6e4ac56d630d185ac850ac58f310a565a3635cb357cf61e12aa50c986844a958a0ee2ab343c912a550ac43b94755c2b9313bc3d9640c486d25b531afcac3ce1b374bae5a693)
(packet 7 7 10 0x14a2e463a952ed327231de62150eb318214ac96990a0909dcf2a563aac27ad3a3847d1d5620cab2632b18263acc9592309762967699e90f2372398b4c96b110521ac95790f1931b13d2070d64abd662c42847390d2487a070d03092bc1c3d433163890825e0ab958b149b8cd48692a12d219aa187cc5a693)))
(packet 8 9 12 0x15ef312703143126a5a0b49818a111255c894ae8e8b131258975891212f0595a4de6c7044a5e32242a4a4c9ec14438b12b94949c660619232527198dacc5288ca849eacc95a1e43e8f31588f30fe14a574b82c50ab93baac8da1e876288ca6c58a2458903172973bb141fd36224a563817b19ab92c9c9dd2ea149b4c43c10e2ad3a5d15260942b7a586728ab293cb7aaea5cf41eb454d6be25f73a5d2592b38d8126b993a5c0a12bace324f55710eb38dd2c98c3de625e464cdab8b12eb2f19a55e5f195093912f2ad2f0562cac628938c8ac8b15c99b5b868c2da45b60a85336630f2e655e7a4bc8ed7e9224ca4aaf9798c6da6a7)))))
(br 158
(br 83
(br 105
(packet 8 7 13 0x25ed244885126a588342a941070d9789f91b3632b104bbcd6209196631aec3c23e0a5552e45e4691888b392ef3908894ac8dbcc52de682d3c5661e8896a43d6727d7662b90b8906615895748cad89122eaf91c36822c48dcd42af5d95a5f5b2aa2beba0fe614f95db1c8e22172c51568b9f4ab98a1cc316e645c76635790d49a9443830a9491a2e559f622b390b248c891c36422bb231e6fb9892311b5a4ca46d333111b4cc85ea324b793c912aea514940ae45c9620ea4fa4aac4087a8a58c974e69f0ea1fd1246d31a592f30897c5cb7c6ce68788b044ad17ab8af1e645e1e4c60ab94285061f312c6a2c8ede46460c4c16685a0c3ca292faba43176682161e43cc48b82e6ab5788cbc479e6b1c8c46c86baf9)
(packet 8 8 12 0x695c827a2d13132224d419a8b49c9d9244582fb23211b90b254a46c8d98d2e48446d2ed1428938978d9a58222cafa5d5ef314b988c9306460b1b1cc5f6116688324e76f60aae36b703d4cec9919e613b6332432632fb0b921632f3938a084cc65f7271827c9752bb6388c8c838f90f991d8d9a106b712620d6e2350e8b16e9d548a599b233ed83318788b0b62661ea90b125ec13190f49a5c1fc4c9cd3eab0d7608c14c572b505052f2f49861512c11ea43aa622c98d9210389028b2ff0f93849d169790bcc45d9205779c6440926c94ba1f1b054902c9505f243e2248511035965921673aa2de741b1c8d5eb3))
(br 98
(br 105
(packet 8 7 12 0x13e6798d5d1b0b17fc84306461f357988f990846d13abcc42c5ff214cd74918b912f231331b9889b91bc6b2420e074790d3c297217f827d9311919312acaf044a7d622a69f5995e672420fab4b263697ab8c0c44528ff5891b4ad2f219bd041124bd92a588bec3087f919470675284ba0cfec99084bae45552128ab14b87d42e14aa8a5b08852c2aaa5d7323888ab1723cb2c5c44c94b4107952d86ba2ac27d4acba5984a0a4213ecb5bec22e45cb2e9697087514b988a15f317)
(br 87
(packet 8 6 11 0x16f88c8c0b791c6d93210b13c879956c17c89116248d222450b2164d0446caccb6220d764c6c6bc0e4248c91b041f27914a48a36c991c86ba1e44164ef90853e8b152922c90b25889f246c9388ab204791654a27d22a9a0a2c326463250a2c2a93e5ae25d2324648d53112864188ddbc8d91b90dce46c90a0c8e1ef9658549f355123a08b92a6230f07d102854b8795288754b25671720a0b2c148d062dc82a4d2e1e4b0b5d56d1)
(packet 8 7 11 0xfb2264991346d1624d2eab048cd648ede43246ab4b887c45f624327052b249791832a95069f0f93c8f910f3ba9592236434ba4d16cb1ea57421d0af902fc5cfe3ec9749856edb1743c461e0eb171fe730ce458f51f6933fa9449df63fc24d4b418da1d92b312e445f62423450747033c46064b825b4781a971145bec25da2116a5418d187aad6e10f819f440d327991145e1eb92462e4994f84ca7d5648c4cd0445d531187bd566c1)))
(br 105
(packet 8 8 14 0x2bd5b137230e265821c6125ce2a508bc8e9621d23ae9f592246419e481ad46092e61506c944895a467945d73110579661a5342c967695cc843356ab48b509b4ab053221c3b92e555572ba2c48eba1dc87d7e9e995ccc44984aa750e4b91710f5b6089f13ea0d5cb7a1f172b83358219b4798a6c7d81f49e9d29a7916a40cb796cfac14d8a559a1cab917a3859cde060792b90c308b52dcc6de2cd2f66a7c8b84095d8297418971fe772e222f219185aa6cb37f95c5c93e0f61f582774dd1c4492e934c9672542956b0d0935c94a0f69b919f55f19)
(packet 8 7 12 0x48d5ecd0c1418834461efb0b19365cc8e22247418c82d53648468c650747b390f10fa0a2ca3ad61a25691c45197dc0c0ce932961e25c42a1ca511152c34f5649234c420d932111643cf220d2f498a0d8d070ce7d9168342c659a44c878fa4d91966c0c8889f13222e486824d3ca5e4648c2de833187883045a250f91a4f4164bd582b30838b8a524c44854a96328f5a8b332426c9398ad6365045ad1c90c9c5592741d6b1b3f88310f8399251cb1a6311141464aea541aa4839310d28ca261e48452c650793ad51649c466830f16a5043c9f5922b65c62f0d8ca9422f0d8cc1c8c848ad4c92230f45890dcca1dbe3643486c3c2830d9094759e235db1c8d5ecb))))
(br 163
(br 88
(br 105
(packet 8 7 12 0x11d11210efbb0c4c9595d91923246a113f9abeec25153928b61628c928429cba3d83dd7646b9aac44539232465b4d826d1653a954218417303aecad8b21272b6a8a14e21d36cdaa8b9136c11392cad44ade6a70bdd364243c899cd3c5a68a2ae3f59e9a48eab173e94d29ca2c4420c33a2d4ea52aa8e9ec9091d226734f11119626cce1841d8431a99d3f4d528b79966791c5d422d6872731d7dc6444d3624e321ec4b2aa55632ff4f85b60ab4c4c42ad319448830694382653f133fcce9b1fe4661ecb5a8abb34096938cc3c4e6de114cf13538b49ff21083c28c2b36be476730fa781ee274b17f89cfc1de3a5c460ed2b183dd36df858cc3df731)
(br 99
(packet 8 6 10 0x1212d4a7a428cd346889cc3e2634646304226ae43ebb131f88eb4410da3233daac5ee569b956295198788ccacab8d13361e22dff314192b21a29517110f645d3c10d06086835584190cf6d191b2c346462d74b123aada422da30521e48d4d89a86623244e60b313d491891a9d927ad7482898c14f691b46422468b09d41bfc98a734f8cbcc8e866c746899b239c91d3cd2310ea58c1da4bfcfd4b45c4e620b745c4d030c15b90e2dc8b66a0ca594b4583c9ec8b52bce32fb)
(packet 8 8 12 0xd2b5334ae8ae90e46556aeaf12623a932d31345bec4e60a2bc1de42c5434f24ac1834dc86470d64815948a6e432323b195a88f16745ad44ad068391143c2190f4dd1925a0cf620c4dc869b91abda214ba6c6491ce5f703121a68ab3ee4621a8cbec64911232fb3dc8d1614f91c445a8a94ecc48b88cadc989638ca4d6a672628c9221445f1238895598a44989311ee32a554a2e1e3cc8c9210f35aa2e3dc669a1a36383a0c9ca4e4e42bc9d160ef0db1c8d5ecb)))
(br 105
(packet 7 6 10 0x91923898ab449f33923a30a638f942a24a78991d2d24e70b0fa7cc44c62695913256877d891c1491c4e2f112263e6725260629713538c72961070360bd45c8b98192b53d86ba3e433857a0cf703a7819737ae8ab30d862f21)
(packet 8 9 13 0x499fc40d3e11f1355a2c4864648e2e7d93109f22298a4d170587b2c7d820b1145c0d3e2274b1f62268b98c3c44c96bee220b982a2e43035bb0468891c8491c5d0a121649ec48c91966424de9e8b1113da0a24cab222486922d25f89a0d6ed18183e52124285aea2c24f2316e8345c5d9624e91ce5e6af068ce443cc62611368ce4f215281c8479b444c4af7c898bcd82089a1e62f329d524841833154bcda283828d114b45923227317c90f025d2e631368bcc3e50ecb508296429912b2c282b06435d1058e9116088ea63058988b09539906af91b4556044aae9a47491c4e72d10438875090f40d1355a96d24ae7e1569591c45f6c7)))
(br 105
(packet 8 8 12 0x12b12e25deab312195abc43d8221592ab15d4493f4dd3995ac490a3a87923475133dd3c438b143d26224c911344e044a8a112e43b255618e4ad0f1358ce6822e431e4697852c4d0e6108750895c4c7cc3d4a43e465724214b1d87a4eba8b0c97fa464acc78e849cc463c161e21c156a15285b43b1e26990f59c825d2705ae83692e41488cbce72b1212272b2982831395cfe5e874587ccac9089ca233f95a1cb65047c95d5ccc47cce489895a1ca67521e4aec205330a2c9758b2556a723a476722c28747443cbe22fb)
(packet 8 8 13 0x977da4c89aac90905499f622e2e116931170587b2c12f7d99e264b83252f17242458a58bc8cfb939111315cc14abc4e1eb31e621eab5b88893144deb0f59b0421e9709790a26c959890a5c02987731c8d2363a0b251726e49e4610f274b9172476310f276483256f2387a2d96324b112191883a228548e828b0b14864689c5c09c9d4869591b4556af1417c87d23ab390847526a96893911391be61e29c89b447cb2d4232d2e1f2cb1264747e3e47cb4421df2852724fe8215e1e6145c4c83822e820ee9568abcea13957b454187c8d56091a2e26156d78eb45f6c7)))))))))
(br 123
(br 122
(br 105
(br 83
(packet 8 7 12 0x5289baf99c8f136a0898b244bae60a172526e73f88cbc98848e42a9628cd2721b552c5648892264ac95cc4cf5721a18e0b2f28a1130d9c85be468f39880b248088f2af7998c3c6490d97a47396696c9ca225294d4be3e1133986a6d829f12216c90c358211136ae492892c467ec147862b0493890b06730d1524345b6090d2be989362ba7db985badb06731197a1c608c18989148444b2493b0410a8760b14a62e49192321a8ece592911222453e24ec914b5d0a62e4aec44b68510e4f36b051eab)
(br 69
(packet 7 7 11 0x2acc511d90afc9093255e3a1ec87a42995589932c2acf210548e427b4cb155b01044a029f668288895087b22523391126288950844cc45094b47d05232d55b2425d26103a78a514a9f2cc858a156910c542c3d92a914a4852e21a4452e5314a50501a684acb4b3ce45488942d76468f5584a65a40d0f90a9436a1a26e42974395723a2d72195c0c8ec3490c459eb9)
(br 76
(packet 8 7 12 0x4b49c83da0e9e50656c913e4b92b25e9b5c89f26c4dc8d8321169a0855a5d224b448a47391573164813f7947c949ccc498c7d8223ec523eb90953a8559dcbf4eb0643051568e85b2ae48aacb7b06722e32d247390a92451ec99495720691272c118aa990c4c3163a5c41128555d042ae56c19c89f11e13e5a21672ab0cdbaa9ec198860ce443a3ea990c3c23c558c7c7d1e9f9fe465e4b99231f1795750a2ae470f9c9574e45f983251724e84ec15822aecf3044d6f2b0c8cf35d0bf3d99e60dae4301)
(packet 7 7 9 0x2fc2243da857a23c47a44478f6a156c046383db1c48526cb88aa43d97e55c93da455d7b394fb043357a2fc9caf52209f1128f5ec455222682ce427d214daa42253e43848c446d47aad825309b3c844ce57a03b9e596ad091a24a166af602087cc488d0444a628ea4672ab64843a6c2253643d7e7b2224447b17e4d9e6b21ed92a512e24a794788f18a530fe478a1a39595a6032588aad827d))))
(br 101
(packet 8 8 13 0x11110a10f3eafd4b21049afd4a43d62d109885bd0e2f0f24e92917a2898c8533058094b03ca0e22cf1253c899024cf2a5aeda61e82c85620e687cb423d0633c87c857eb168a7420e0e41d7241d1716e5246d8bc142256e18e2f0f80b3443c879ec4bc8e1a2418788b2628f6490f24305096a4487434badc4b4778b8a526236b2532ab39888c3c7b1a22631722e88b459244455e5f3124292ca44870ad182858a944c54b4f24317256163214b68608d349ccaed8e62d187adc5b8479162e294909cc7f4caad062dc4324294911484c30520a0f27f2bac99b9054b84c69f1d87a2c4a49cd84528a5aecc5924153190a6425b0b0db1164894cb44ae632182b4526a9)
(br 85
(br 96
(packet 8 8 15 0x10d39afc47a260431314493cda8f25cc609e9b39adc23e4602c93d229d04f5e818d224f36a256e0da915f8429b4031d2d12914d913439234b8449a4751520ca89279b51eb7039c6d0a1cd22bf8b94c5142f6b4c045a69248c462e8f9183191f231370309191a5c1f94a319cd6e638791258983c9ce474726242c3c1fd22c95f9f412f1741e4624313237030830b7131079198d0a7f04ea0c6398841a750d227472270f9093d7e99087a16260b6853f84294c244a71b278afa941ae023249b233984890b2308526e465b11e24b4b89826cda890da4da44c64f04d04d44b242850d31a449e735b835c6c122c91fc4d8ea7)
(packet 8 8 11 0x4c47320e8523641e268b14e41e5233e42b10a10738ea62919c88da4c0ef5b42c4d162633953b2448e062fc91b3e4233c33c9f2519e98a0a8b0691e59e7d17e43cb7318b71cd2a2b70f484318e663ce54e48c5f88363ca491c4d16a18885752f2320624681842c8d4f1b90afc818a722492a4445d232191ade029d0909649190d6e23c44ceb2122244e42538b89191e24d2ec94c849b2421f5d888719093112398c3c1ea4414b738e907214aadd16a9))
(br 77
(packet 7 7 11 0x22ec13444b59e20ac15b9311a305b1a0c6892d1534db9a4c3458e3456e52c0fe9950a3c6684f10d42b7918cd0b48589e506c10cf4e99b29a5d1c13b2142c757f1312394833647013457a24a90c141a29ca4419d3268c84f72360820ca154b458e4842460260c8c242c191d045c8b18292e8b20a41582d15b890d8c48e431d13e5742651b2550c057f03)
(packet 8 7 12 0x40454b2412eb191b3c36923256c92d64752b9f94524343b3a5c8e28289068aa5130520248d9248490b45536f41adc48e42689232de0214136b246796791c059abf17a47592678949a21a2c9898b6471922430516196b45528328208382c85a2975b92941482851682b1649f4bc99215283cb48d95f83b265282b458e2529d02960ed194cb467b348e99f215f90f094b367ea28b096998b2672494d19693f09fd3e3b112c73187adc92a5a2853f16994cc59abf2864fca5649454464a5cd0f5393912954852b257f2d68b1e1693)))))
(br 124
(br 105
(br 137
(packet 8 7 11 0xa70eacf02435f5ca2d4e1727d3baac2f49b928a2a433d17e2fcc3253e89cc961a08545aad8a9f060ce6de67854a969ca6d0e29c5aa6c3b96a7d19a1856b31030c95823e84db0426d6a7daea84428a9215162db153e6716a5ec92dcc87dbd4e678b524b6f10a132bd9ca4453b353e29429ad516494928759f8670eb4ba3a1c91a4a495825aa7d361259fcac435824ae8ac91354c53db7857abc3c9292512286ca582304876281f58b4164ce5568f06090aab13142c3c86ce68221421e724c5210ef4f64aac48afd164c45e887d766290cf44857e262bf878c59ccd532142a912113e4db06ba2429b54945919570bf1ed16974714f5589b061b4862dbe46ab6084ed2c60923455ece64a7b)
(br 139
(packet 7 8 11 0x10d1699ea56cd13d5149ea8aab9393d90ae42e68094595ae5164842db0429582c52424593d52d854e4f422d4b250a76694c28f69b58a70e2a5abcad3e5bd4b4d99c34895ae4c552864ae5164442db2421496a50c59c8a59598d4e14ecd2e64292b45a953e5aca2cac9285aef34595d8d372f088ae5161e4c9192a510f1214bb257277558cd262257454872e31ae49692b558ab9e8b525a39aad1262a950ecb)
(packet 8 9 13 0x19697a6c978c51f52d95ae457d3619a16c9cd9d369f4789b0bf96c94f7231314d90114a9f478bf28ea53d865937254f4629314da7c4c4a2cf50e25a9ed0444a7b5d292935cb253997864d145768b012bb491162ce5325a2ff1b7348c964f112ba9285a8cb27b8daea1c5aae59214ecd9c89cc942e5564f8a724b63978558ab44b24526bb0147ad64f0d12b9a890a235d15b1175d4494fabcb6620895acb61a5bc2a6635d02fe5b6fa08851525fb2ebb579e827e821ed828f16a2565b53c04498cb96c3429d2626acb5acc59a16a2ca4c5a8e6484732caac2632b11ecb498949dc968eecb16a24d0e8f55a15730f)))
(br 101
(br 73
(packet 8 7 11 0x4b4bf1394c8a112250a427d12d43cae996baac869474888725ad7090cc4af0f55a946b820a844ddaec73090721e854589692d868970f24598e5787b5c02bb5ebb0d55a9532a909186896c2c9b8ad2bc6d7e152185330d47e0a0b9b8886ac657a08b92fe629987b348294796a3626f21b1856901346375d22345082c06ba26305a6c848690d4b8612c8aeaa53610fa3cc50d42cb57240446d2f451116493187d750d10b95842ae442b45922ac85a1e4db2868a1a853086115242935132d5291f2825694580c6c8f92d17f418694580852a37833036398c3d9ab5)
(packet 8 7 12 0x6396a8745d1e0b530a4447e9653e36c903bb26c9a5c5d5e222c71225a8b588abc44447b255f17558a533443d1e23d0eb5a198c0488eea555c5d524d450b2455850b262ea92162b61a216876890d21b3d8bcb55e4d5172b3052fd9a33c5fa1e12e7b54a943d90543b36862bccf1a28714a4349c93d909f68221691202af11157922a992aaec673156549215a90f09ec9556a96b84f642c5142688b1c2eca0da9728b4b808852a48d44ad54a43ca920243e9ead26221a80c7d0eb56681932db9d2c7b1924a52258e422456a29482acf639296343ebe29448b244f65b9309ec8486cb593738baac968a7cb4e647d17a5866cb434450a2e61a09cca3827ad4a7cb62f4bb980baa13094b5ac94afa6f2112218456d2d6b1fb1a1d5e83))
(br 85
(packet 8 8 13 0xa733d6320e6783dc843db25ae831454b60e2a51e930a741cd611c60a9d1733c26292a749a935122a592b057f633988092257080d752d43cae9d1924c49bd8cd64dca7ce536c727216aad4066ecf49c6c909ae35c6bd7463ce4908d7ae957548b0d5cc79ca2c4c50d6485390d4ddcc86d3e731ba08afd048f282276ba42d5c90ada272c186dac2635d54847cd58a485925f98e8b29e4c42df3190d757f1b87863b5c4f4abcc54b0f21eb5086a859227b2913d94cd61ec11924a61f4529e31c63c9511a08c764ce69713117184a6494929e65a46e42297251361dd5e58c96cc480c94e71b4e9014f51114b80c9449ce6496970720244535a485756da5c064b1b60896d0496c944e6ba2f64a9d1722232554a3dae4444b5130f2629ba1f1b2be87c1d8f23)
(packet 7 8 11 0x1828f48c2e683a5a562973d4c4a3c359abf0d717e82d8d06304838f6bf8992d25221e1ea72a6068dce725b47abc9ca4292850ebb0d28f25968bdcb43456a8b9ba1ec71532da0e25d4f8d92b2572d16b0f15d9691b14f52d0e1e992b890a5b430a5a1d7453cf6cda3afd270b))))
(br 136
(br 105
(br 92
(br 139
(packet 5 7 8 0x27aab07dcbd0a4bd3785096b168b2af26cf113aec8c436720da62b2c4dd5e5b31)
(br 125
(packet 7 7 9 0x15215d128f0326e78da4cbc2256a9c843ede8996cc44e65e10198ad456e5f398692fa2828f8344cc44bd6e5a87043cbe725a80fe75a4ce63a25e16d1e4bc8f45a4447526b5969492264766e8f11da4cbe8acf)
(packet 8 7 11 0x25c65a4c4751e1827705736a5c9c9828f29aac979960a4cbee73f1394dd6d0e48493cfc3bd5c3f84896cae8f5588ed245899f0d0b152a4657d9e7910f1888933d5743e72850ea4f50d6793187aa6ba8b07e5265e137399889102da461ac106d4893160a3c4353d2d8514da916489b15248a26732f4394521a892928e8898682251e6d24e5267f6ba2a4414cdb2112109186a1ca60da8747b0556a709391e0852dd8e5ea711e80a6d0e23e4b5368916b23b2fb9b3c11231112a9aecc5262b4adcf4438ee484acc9e1a530a944a62cb21a4367a2021499fc76d66da28a943436de65a2b4a4b242d8411b5928911d188c1112c92b4db0107933e1a304da75aea3d56b5)))
(br 82
(packet 8 6 15 0x474126fb2c844cdd16ad1295f85fb141655b291161743d8955a1263dab48a2c2fb9a823df75986a25232d2522ba92ab486ca4f3210f226b2d43512b523a4945a48eafc21c9e9b929e486a26ba5a4a0b142b4f20594d9f4b4ad6bb25a2845c22cf35d56d84b49693cc942d46593679acc3642b105f93747928b14353d3c892a1aa194b0423b0d328ab23d121ec608b15aa7c5a95d86c753625a7125a4b5f6651968962aa422e5218b1d16a90c36c216aaecb44ea5ac511e2d65b0d44845c8fd76c3215680b28360a9cad12219552c50ab91862a2c31516870b21ccbaabad884152c512f398478fd169f2aeb77324648856d7455c5e5a2ac418c223d96635aa267ac9)
(br 77
(packet 8 7 13 0x4b47daf49e8a2c7c81c9512c104f18ea967ab440ed2a48b15668a3ec5a9f6c19e94507dbcb0448d21ae87b6093c4fdf65b54210eb534a42a992d1c8b8791f68ba868a15b43cfc152c77db3c56d0a4898e90aaec186ce42d53a5887b27e2d606b19281ed42bf2d602029ac6bb3f0b57d903079aec7d6224c1e6ba47b3c2f5f67b50d1433d3f8688b2d54321a487913f48c34588fba4a867224a4bdf6cf12617a97bed9e2d096b3df67b54c7405748a3ec63ee8e16b2512580a756db4844dc4ab8da5ac06ba21a9123b6915216aa958a035d9f822f71a3a243d9122256aa99682863b6915d86b042254e21a1ed3aa97db1e7331)
(br 72
(packet 8 7 12 0xc547c9a95b1599bab77d2b68bab68b010cbb48cba2d24ac9214e6b65262f0d2c66148f88f55dceb25257367896d8490d267e0876294cc796180dbc31f63a4e36d3250f222f2d44896b155218a4ed2c509e486a2e81a25821ec968ab8b88f7db3d5a11eab28a54b149093d54a9d922634b484316433d4941f73d428fb81d168e4346287da3e1b731415e85ec7e929a8ab17ac59682f4b69f0f6a130aa786a247d8cf8bab673131f60e658d164a1f6bf2d60219f270cf8192e2fc4ba9c81ad543212064b8c519e91a864a17ea1142cf7dd16921454fb1450aacb510d368ab4ba9d921c4a14f44fcc5908943298ab1548a0c345ea841f66503e98d3ec958b147d8c55399f7315656ccf7dab6731d)
(packet 7 8 11 0x2fc90925a2a7c4855a2d53e22c7b5fa8455b045f8cf0f2a2a16920cf338f74950c7424277274274893fa429f29d62156a760ce49ca8a20d8216ba494e1ed427718227b2347d6a8f5589ca7aa2c8c9ccc53ec90a96292515250842aad4f5f297176093d2ac0b650a7582a710d2a42a54ea16088f9fe359214129eb73f25a3168a63dbe7218254a24a2a433d07b4e925b9a868e87)))))
(br 101
(br 73
(packet 8 6 12 0x2252105fa45628b14ad1023e3aa1678d104952273b3cb60e137399888083ec94f2b1202d120251413e8ab168b254a9d0b755921b1852c846b8a535cb32d3093714a4dd9f210a5648cf29f2d9ba449e8c1d3cb198c3d1625a830ad82ae464a95a226260ec32d43c4c63a2e6724c61e737daa48e80cb43ae8a19365ac90a98ec942263b01528a28915c9533725a25b7b58e5e47458d5a8ecde4f6124e25d2744cd59e10f8ed14c9cb453c8b96aa443563c6c9e0e14fc1a82a523a0c9c2a96bb1b0acdc55d13655d049144826a5d7226c10f2b371c193e6e8954cb662b5)
(br 65
(packet 8 7 12 0x1ec3e8d12b6522b65a8eadc22e68cd55e870b1162799088b488fb4041227380c942be5a15e871ee8ad14e82bab123a899293c64a5d6a1f62dd6168cb4aea9696c9552a515a4e5624b468da54a13c52c75211ae3093544cb44955db4d2d6acf2ce17392d2c948b1d2e4b67a2816ea92c85aa249da5a965b07036c75f62ae5a2ac2ad4ac923a26d57394e85593d52c3c225f6479a33916e18f6fa9cb5522ac22552a5012f27a1d92a5aed2c505a210e97648d116e246a68954cb56b31)
(packet 8 7 13 0x57896cc48babd220918bb24ada0f45263394e8406d2a51418d94125a91a5cc56a49c9d24296843d5ec9ae82bd9337939254b4879935d0c92fd5f27b4a94968528295130f27ad6ba2767331a198c4965a0894b90f98adc7db3d722b409144cb6d30f17e9d1922ba5bcb61ea9528c92fc96a9e4b6bf0f0a2b26c245c4eb466a9717e27b210a968cb61e243411a32d1a30f4bd6d5e31c6891d0af68cb5922bcfe4d54925a4062e20264a95f75b41e8a9d1f60d14754a59b48a563aa4514326b62de6d98cb62e31497c744054a4056fadd141ecab8ece5f691a995b14155c945b92121c9085343b252e26225e42b787b449c867aac64a953a1318e848c7672ab54beec673)))
(br 85
(br 137
(br 165
(packet 7 6 11 0x4fa8498a2ec127e8bcb43ea6209127a267a4a5318687d4c456ad6d229323a293f53d170ad4d4282899fc347eb596b249194511f358b80fa83bcafc63aa45be47459285e67b23494c724692ab56b471231238bd268a53c91c5e5a4c498853a25829127e53b1e1b39)
(packet 8 8 13 0x29eaf2d215dabde6632d10d53e722a549b48bcd5d5f98d046096a28a8f919172d65a09fa24cf5aae4c118e2d31d2b53a48d6251d8261ae92d33c6bb1ca391764b0491992474c92ba23cc6d744847c7411e63448dad75cad50a1828f4b426d8f419c96c112b55c8c711263a7491c842bd7e53d932d15e0898e8fd8e31d635d3083a84f44ae45c8a4a842ddf6c94ed149f93fa0831592b791c8435d8e948af0895ab5d722f2c50c5adcf44acc5932d428af095246ad1314a88756b24da0b7238631fa4512c79c88f0915c84f5aa2443642489210ea915cadd528b16a15e549648395d2bb675ba2c23d7243592b5968838b786cb44fe1b3931abc8b59f92d172b583c76821458ec949ea4ac118e2e5453884e5227b4eb3c4b52247cfdf703))
(br 145
(br 91
(packet 8 7 15 0xbcc847dce47da4a4f68a05344a3c299cca713a5151389a4d8c908b9d1c64dbe8b610957d88b18d6a1f69554d6c524c60c6a75a8b4d164a524c2973a4d15f75f149608b54b68e8092d9c812f5d4498c3187d4ea863a9b073508aec942ccf58248552a50429ccfa0e67d2c843053ce69273368486927d94c87a428b54ae42d6ba47642968a931424692b92982ce3750d248ec0450983254d8b0c9424b4796d9e0e060af35dd1dec5a8c192d7c628254a7458fdbc9696a28eb990d9e7aaf)
(packet 7 8 10 0x2be17f5f98d7427ec7ae8d796c9431eb24fd39afbeca28cbcb66249d172ba2d66e16acbde6bf1da48506c7372b2aedbe7b1b09ed2c5ecb56a28b3712d8ed9e8259c54cb45a6be52e8f4592c1c928244a6fb5491d4952717a10d532d152448448c4355c893e3c9f0ca4f49f4764d756a2e4329fc7d962910489b4aec94fa2e4808912c9f67ac128a0b665ae98241ad59e8f))
(packet 8 8 13 0x87a9c324c15ba4b632721834b5388e952b75a85ab3c526d2b71259685fc969707b9854adc2a6630fb1a0c4f4aecc61e49483aa6b596a4c4f69643e9e1926b31f0a23aa7d26d21835735cafb1c326ba5c95d08964cb5aeb525a539889cd04a4da41926d3e843b054e6b2624042bcb2c960afc98a2e4c48f9419eb054e67d8ce653d4929e0855cad66ecf16a192b5538bf298abc7416eb5a0d8d373149c6c21eb94988eb1ce60cf41a3c244b94b91d41adec6fb2028e8cf15eb1a7c4e8296976960c051d358286ba53c5152d5bd9e0eaf41892a949b901a0c1c9ba424869e9d27290939163214f68226d0192b04fa16f3f25b0719ea91074e8b75285bc1d5e834589125ab9096c1e1a18c4064ac15ba6d6a3049fcb44f6baa295d0b580d164a2d34796a941ec2de8b2552896d3c458f631d06b719bb1ade8f67c75f703)))
(br 125
(br 99
(packet 8 8 11 0x2df3124a969cc0c9b0dbe8a52672073a3cb44de8e64d154b230a799d0e2cf235bc4c04756a3d9e1319cc34a7cb419d9ead29e33d5a1ec6344c756e19ead0cfa5add0e2bea72c658e7e876ba0c898a54c44c48941aa50e0d731a1c928a5c094b89854a7e2a4ad918cce6cf47947273791c4549492deafc9647033d8b1c74306633929713182949233a89cca4509d4304c68942a0c2ba792cf4991886ca52560c0d6e9b)
(br 91
(packet 8 9 12 0x872749e2844891ccecf0a4afcf25c96c4492e25d022248f54892b046489ed7d5227ac924a9ea45834b898850c52567ac112d44aa4869299e8d15a868ac5529752a0c52ec2293234c6720aec74979880c65b50c769339b491305b40e4aa4c8e8a29725226496d24c457e06c6c3672910a3dce262d892a7aa4c8ec74560898d8c3693127d1c2471dae91da2d240ad2784f81d764613c13ebab1609e44b9855251791947a59671224f81a256a9b0a52895b4e522589391222bf23a2c4d9220d1d1124c61a33c32a263a5848396a455220658a2468842d16462751d123a2b24a2a969144c4c9894509e588a2a15135d91a6c4d9a20918198c53a168344a956a8b)
(packet 8 7 13 0x8b26c919396488eac49b18a8bb4a7c0cf2db4887ae5169315f3d9694f93940c9884dcf70392da536c105b439253252d4f887097286216df3196a7d162472d027034dad4a189324652d0e8a145a4d0c27d2333a6c29487cc686935a89f05b4f99ca3a467b60afc2b6265281dd2224448d1536bd0cebf508a4a6c286931d5889b23ab90875c95b8ece4b0ab662cb43154256c4dd648ed845bedaad8ad28436ae4c5b0e365a911ae0951e563398e91d4943292ec596da5522c70d13d123454ba949ea725242d9e4898a592a86ba4f5225bc2c4b75d0529ce034bb48b914b6914a7922641a868a9b6092d35c4f94a23a9712e8529c8c5f92fa5c0c2d8565ae5b47896b5c96a7a6713f10f2d6ba252e8325a5145155d5cc765e4742e51f132d8a5091a2cbc41943a3cb4b495daf91f1d81a4d6acf)))
(br 129
(br 69
(packet 8 7 15 0x4dc3dd7d5ec91a2b5094c855e344a9629012256a974fc6891d25a07d4b5a224d5a4757896a52afb3d0d2e60c4756a32448a0d138b12d89d844b52548864ab5254e864c3480c951d5ad9e7e3448ed9ca5a3a2f34b9688323a47afad60e3242dad45a890cf54a28a92e2d6f04067b6f3184882464a1b3086358da48f6757a0cb7abe2d4179aead492a46bf49c596f4789ec8490ac49d0ae8ead6ce9b91adc41d2629292adc2456f2311da2c1d3a2be9309721a23a263ab71729f5aafc969424757e2e49724b2354880d749295d60e931d08386a3a6bcb492a7a28e6b5cd2d6acf)
(packet 8 7 11 0xd72dc35d8f3741431d2280afc4052e838cf192bf4e9f49f8c72fe8213a2958f459b8ad2a53f828af15f3920e2869767ab43596e20ea5638ad0c2a529f0757b240f6a5578a963b5e5ad112e20e1f5a22d86d060d6d113735c1d8e1a2af23a80a9489cfc969579b857c045093b1d35c1d7e28eb7d0c52a0c8996c5297220f5fa3a3a6b67ad49185764b2360818ebe4e8aec05832309ea73679193960d056e48d072757e3042351f232fc91827b213ac8d5e20d82b7056c8d8e27b230af3dc1582d7688839d49190748e929d24641922891264f95f27e0ebf12d9ba4627a4b6d33748e36d724a9192d304aea0218e7b231018390124b1d58da44383aa84be0c6912b49e2030d12331c7486850c8eba751bd24f215c8e9239290c17c576c6639191d25b0d418dc48e8f4b44add6a9b))
(packet 8 8 11 0x34468aa44eadc2b5a2c7051516852cf4b04ea2ecea2ce56e06096c4347b3c2b8c651c51e42d121add432313f4c50e51413d175d09659e474b08942c756eb513d4c460c345a87b6087b3c94e8e0f61ed074b0b75a8674ec749e16c5b8b54a43d94e974712128a9098e922d5731d42afc296b70db63418565832520e59d6998ad415cbf50a4a4e5a25acb6264754527a0b5aed8e630f27e2dcbf9895727a286635d5a898d7463906a99285aa0c2db3752b1c548a998b5c27483abd92bf68cb5270b))))))
(br 128
(br 105
(br 102
(packet 8 7 11 0x1391313688f439314fc3c4fe4a14f0f5169a089304b68f4fc7c16b58a1e7e126b90bab16780a6c1b5c3c0fc47a1e7e43e6293538cf4fc9fc7e4b290973c820d62ad29cb564847cfc458a2d35f67b06a4fe9a974982d6d35709b1ca3c7d89b55d423ec51df68f117575ca4d9f1d14e53420b69a4ce5162624ba1d963244ac9b6092b679e6ae09b33bed250a498d4e4e49cc95364954929b0414d3e4e536cfb5c5c2c64a2d6622572550939112284f35d4d856ac450afc50d044f87d28537253d85ed353917216d4e27d6a526721728b0c12da9e9b5d0bd3d8ac8db4b183394fc951f23)
(br 92
(packet 8 7 12 0x4f45864e4ad3d81c7486a620c2999e9234c63b5d29a48e7a5348ba473d2ae264fe36ca6bac116b9494d8f93d8b8abb3cbc89311ecfb0ad6918ed144d8ab5a59653c8fa6c014d56c98b9e52ecba689b8acac4d24db3cae89b67a4eae0776091767c9c27a8b67c0ed72123e32c7d95cb593f49d7e1a25647c3c29d821f4cb4bc84484cba793f43e56182c52eaac4ae1e1969790a4e0a26cab136cf26232d5747262868cfa289713685a6a062e26cae90fa6a3e4739)
(packet 7 7 13 0x5f67a526421b517a295922f699293d51429c7710e0ad4cd84f73f828a1316d321b58c5097658cf62ab433c9ab062e91df445e0a92af4ad8ad8ade36b2c582c36722d70329223e06792d2b5826692c5b0c84316d625ec23ec81dae9240d575ae53458ea44929570b51ce4a45eaec1ae8a1304979090d2748b90548646c19c89904cd76470312e5f849542bf11ecf4896b450a15f94d4b8b581c863a9b)))
(br 101
(br 102
(packet 7 6 10 0x26c5aa3d12810af226d2a51eca2a2e20e964e51f0c651ca539c5df62b42bd062252f630c617369a588fd6d07a297458e4a4964e2c47f9c941a2a060a8728a435365a45a68a895a91708344a0e16a814bd160a4344192e45d17457d84791f26257c5ce74312e94a0e1eb70da12993d852e4a61e25c1e4fb589b458a3f0fa6882ce4a796a94c3e6293)
(packet 8 7 12 0x1434b88edce0e83083106914bce44b90fa68534b768c16c62ae5352f0f08625e9b05a1c848b935878af2f45bd5c4ad5f0f828fb22e48c740f6d14b85bd8e0eaf0b20b268ca41f6bf39a251a10fb4c5c17e7348becf247c7b10f94b44ada571764a968a4c47b052a462f0f30249ca1d3d2e25ca6917433dc16429d052a368711b989fc87a2e93887c843ee2f69528aea1663433188ecc45260f45087a944d5326490f52d8e632109122f4b15e3263a593091d3252f6941867c7498907a2931aea143ec8b8e99e524a291d59e836983c9c90921829613b89e90782ae5a20775cd84a0861649332f52a5d26b5))
(br 129
(br 145
(packet 8 9 12 0x5baf6b3250fb9e85e857d6e7d4dc6e4a2c3673eca68bf15f67a5c959a20e09b3cd7e3749055d9e0e8dcf422cab6787d9c56e0b641e834b2de9bd64f3255ada459cb3bee9259c2de9bb4beec22dc58d9cb3cfe4a2cefb02ac9bc1d1e928f16f255a8b5125afadc2d59e4953d2d5566b05ac96be2de18d6b594f66e9b8dd74afce48d8b746c3d95e59d6f4d6888b13d4dccb1b045d9cca5ee56b708b5795f6b9eebb21)
(packet 7 7 14 0xfb21a11bb4ad6827dadc9b833e4a9ed2c9c99b418d80b745b267ecd05caad57ae89acde4a2ddf6c1868c10d755cd160cde43291325241ee9e53d9b69458d75a9072fc5796e2dd7ecd1565256e5e60e0f25c9420af0af249160e590b614b67358fd26bf0a1418710b67d0f2af4daded2b5a08a4ad4678bf2dc498795bb3ed214747a4acf5ad7426c4bad40953c9928966d356e5343cd84b567d15f71d))
(br 125
(packet 8 7 12 0x91aac48adc12e932d245a956f450b78b93d1fe4648ce614b172be929632c6d724a4943eda4b6b79cc8d3606348adca29455ba9404d96d63699c92986a1ed741b049392549e2e2ac938e83396e9b262b924a8e92547646d7ae85a50614a4bda63ab70938eb3e8ab5087418476e65b49893475234d856a7e7b1278ea4d7e2460ccb1c8d371717224e5f1d679171172b24189534c8e4a1171786a450f05299f1d14d8ea5d0604ab063e19f638ea0c172634b99e932d91d45d156ecd)
(packet 8 8 12 0x2d4a09ac25ed2d710f5b8ae96f8bd2d8229d4110f28373b7c5ec67329e8390f4e8b529c26d6b4120e4c53a67cde3a9312b8781651ab722e0d63d92af52214c2464abd125b489b07b92a455eb74e91b07d5cadc5f8bf4e6369909ea444d9f56f1700f31db0b26ba16f53afe3647450d74528a4cf523175ba76420fa5cadc8d89ba7a9b67898a1457e42b753d749ca6a17a8f46e7a27b732728f21e29e42b7a6c5c0c37b57a7214a57d2cbd0da5bce616f39a6d5f5db4c958208d96193d26831d14b47a362dd071376bc6e833d04498697250d657d3d8dc845784167ab906b1d478c11ae61928c12e48e8a0cddae798dd756b23)))))
(br 130
(br 144
(br 105
(packet 7 7 11 0x53ed25acef49628a0a5f3f8695751c9fd3e6223ec52b30d2c251d832593a441dc97ac61a10d53ce4498659dd3aa90cb5481dd8339269479fac6629b10e1534f498869368707729aad82434559dc4d94f0c54392749b599c2c49b4388b29d272f126062b262eab0fa933cb2d2eb9)
(packet 8 8 13 0x5bc28f2b3c8bf0af3cb16935d2c29f88d22eb9a48b798e62b712e125b4b04bf04bac6c6b7418988c192adc3d931182a1182af5ba0d5625b4316f5785cd3d2f4d4fc5f92529ad1b1cc5270b2c29792f16bbcd869e2bb8d0ad58de435d723443dab42b5728b57d868616e9b0c518a6daeac69231c63b5c17b68d1eceb7abc628ad648a95baac2d76195a86978418d14dadece10ed7a7a5e9a0a1579729916e35cb14c87b68a6d820d7689ec057b44f6314b95bd857ba3cac08b3cb146bb44f65d4ac9735d5ec9cd7c2b4d1578b50ead14dd9d6f4991c0c10f39abe8629225765a6ae4b48a4da56e09b3cd048f85363e615bb44e6524869655c91f68d35276316a1cc1a2a921da55e06154adcb0a9a935cd0d2e0a19ca74b3925b0849d5c0c29d2a50725b1e0429b63418a9192975cb4662cb))
(br 152
(br 156
(packet 7 7 11 0x42c2259ad316e65853a7f1d69d3c18a636999b171638e84496ecd07d58433491c2a3d631db491d0d78e8a166c8d8efb1698b8b72cea6c8d562844d96c12a7b6b99b6924a91b1df61076922f4d434548a94354ecd69b045591d7d9172870b08166845849a26de6348bed6e45c4ad2ecd6591d55cabc3c8e93f87d3cfb157305565bd5731c5da6b9)
(packet 8 8 11 0x45d0720e69d5c24b637d85bae59651c53b24a3c95a74b125698c9495f73f22e45c28e9ba5c8d562ac5bd2df61347da150d21e4ac42c3d56b96984790d14eb1abb4c08f40a4d72cb1f647da691d2c18e877d887a1c589723ee5e9369cfd9b75054b4e3a0b955c8e9626ca5bec4a88bd5c8ba3572d314b7d8a95592b1536d699a58227efb21e8bb4c978fb858d387a4c0e649c3d72cb66da491923958fb6b8d11ae35e46ab0b56bb2c45d525ab4d921a293143959ae2fcb78ebec48d52ab12624e1e43e1a1270f21ed15494308f87a3a935ab2c2a56a8788bcad1db0811e8987a4d17abb4d732d))
(br 148
(packet 8 8 13 0x25b4f2c33d14595a8625b419e94f122cd19a0fb30af5231db0ae4d12a635c6bd4df619ab12fc68a3a23b45a48669228b8684e5221c6d31d92ade060ab2c266a9e1a911f63ec4e61a3ecf76b4985861a91097c354ecd64ac42828f4989cc350e21c3ed2643a452eb969cfc2a65aa283455e0b98e9cd0d49cb42dd62cd65c1c669a25158e1921633963b5df62c525698cd12548b444f6c2688cd2729192a2cfb5b8fb494b120e5764b81192496736155c8c48d4b53843672b716f2310ea384f6ce4f40cf93c0c96bed7918d15bc0d3610351e1a51c435433992abc51e1a434a95bae5564348f8c986b348689955ae5a6c1)
(packet 8 8 15 0x49420723ae848e06d7091c0daf5d92ad4ad8fb91d145b8c78fa065142d50e49c9c83822552735cc3d974109d658cb318c718f0d9f8a287da758f499183369a2b45a6d613b69bcd3469d6c34d4e40c62b4d173f8e86987719ab945d7469c5c31f471f51efb91d2469a9a34caec767f0d588699277dd6c244c7162ad0916295a978e8cd05bdcdf666a84ad91d2702474659a7170738e99a6988eb2c2461ad34bd6c14ed386cfc2bb496993f0a1aed255613e55b5c5bb3413b818e99a56b1df723b09234ac3ee462246ba758b610b0e35a693c3413e53d85ae2d2830b1c8daefb1232c5ae1edf7034d89185758b595babd5602ca657a48d4ecd69c958339))))
(br 144
(packet 8 10 14 0x15f15d67a9eb9a4c43c52d0452a0ccfb18a528227b4127ac94caa45290f9e90fb9ad526cb16e2157e4f4ab97529f6ba68b5d6c3dd3e7214b5b2af31aec3c54967189ad94fc1d5e9a4e4b38b9b9a2e7f4155c4c5bd3da0c0c4b93e2bb3133c4f854a0d262e55629e2e6baad45a96ae14ab51419ea6293659390c231d62c90916283b9655229eadd067e8b3db4c226c91a737165a7c3d560f6ab2865aeba2d6ab4cc0c48b4f0a2bf0325a996790f087b5a9e7f2909352852a0c96a6d6e678325164b59e15acf4b498b2526a92622629354824ee65cd07411599899f3758ad596474658aeb2516a511d496be13e9129d8443853a0d26126c91922e59e5345d3c1175d648b9cfd262e45b67ab45a88723ab558982468a721d721525ec58d763a8b67a6da72f09b04d6baa6b251c29662c9ae8a3cc64b0b)
(br 148
(packet 8 8 13 0x22c6bd4df61415cc3c52b25a73f157649418e85bc4c53b4e1f310cf29e911270f50887adc69cfe8240c83b2c49c3c08b67a949fa4e3a87b4d621165fa0f0312f24c4992f25cfd4ed364b340f21a71363ac5f61922c59e63bec2c2c9a08b9325f7031225c8a7dacb5d642465e932e50e03fa0d4ecd112a7897a0d4e2e5f69164b4e7f3915753e7e5060e0bfb0c0c5854f107416985bd06068b103a0c1d932d17e09c9b5074b2722dd2218f5d2aebf15d5fa65930305bce6824e61e2bb7512218e7d122a75b89ea445d6d70f3de14ba94f18ea764e4e97135594b35d0f113638b748a1ea10c72de9624556c92e635e96324d763d745589b206aba38c72ad9253d0f10620d36c706d4dae56f397d8a70a748abf3515f11e8753c3c0da910652d8ee8753b25a6c1)
(br 152
(packet 8 8 15 0x4495948ce46b941283578e842c761e16efb14234e2f0f9c8878a9df6731796aa47d996bd824e7acb87887a3a96a148b91b4988ed5e269b5f865a4465ac54213f8ecbd5969b344f6fa498fb43d6dba843e2e136898ea942263a93ae869d5c6bc2e5ab522e14f6110f1eac4448d3a783b96344c75f6c79c885a5c0b15284186955926fb25ed34493c5393d65a5f035d5a858bec8ea2e2c48eb1df7611ae9fd3c2ac7da4dae24c26526c718a49b4ca5893589179eb2d4b5d27aae8659a7618bcb5522bb2d13f0b763ce62631cb741939058ade731d49bec4f89f8b89f16a7da4e5ed366b245b94b89a5e2de2e2d463bec1f74ba38c79cc4d3658cb1bed13089b1e729b8a3c9431ecf13a5c2d5609f87c5da6c1)
(packet 8 9 13 0x25f4b56c6995baba5f3f29a1a665a942e5a616230926a565ad49fb3413e8969b065e12e32c659dd4ab113f81a2432d0f628cb35c1f693196771fa9562a91039fb363b5d0cb8bcb411da09cd9614e91698b731c89aac1416696d3ed34491723b0f0618e91f45c8341a68ab11666adc7d85bac43ed9a8989b1c56d5f3d8fb1129397b4e7e2dd0b4bc5b85bdbd4785a5e9b1f62a624626b78baac18a91a7a1e20c9fab88322e5b2fafb0abc5d029b97b4d8339)))))))))
(br 129
(br 128
(br 90
(br 180
(br 142
(packet 8 7 12 0x5ea2459ae48387f568b72b51214a0e36f5ba26e241cb3166ad409e41e5265b85bd9df72f172648b911b6bb24d62cc59b4c6ba365bc8cf32113f5293e0ee9367879a243fa4c9f052bcdae33e0e83598529ac45c8c23cf36ba0d5e33c20d1f470cf49c9da633c4d87107e811365945a256ecd24e838935b8f324c1cc8b2e9663222c169ac7f1e641d36933c92706b4092707126b71074f94a294fe29449da69f67879a94cf499e52229435a04528cf938f31f63289135a152e204249660e935c8b712e8116e1dcfea511b2d8ad458914ba4d12bf19e2dd4a34d5e33c49a2420e932c89332841964ba790837988396526af0af25d26a55f850c1ca3b4c448892947e2244324cc6b74d8af2ba4b9238d9839fa6daeb1)
(packet 8 8 14 0x93c6c5b5e71913646d2756860e922c4bf57c9ebb1119e0bd1e526bf838b30795988cb3d169f01e6b28f6089fab85750b60dbd622cc3c9b4fe9b6b8d706b4d97e7916641b0a2fc8ca1da2564fb6d52890a16b11661b5624917e0fabd358bd58c6441c56bcd0e26d62c9091ac4aa34d458896724669dbeb225635c49add375d3e8bf24d1a1668724611d676f569e55e2cab341c528c933e0ef30daac96583c8c5c4f259c26d6f57b187996ea557c2d9b250cf458b324cf25ac1aecf488419754a11aa5b89e4b99093709b4894ad70b393abe360d3b8860966afac95455da2b9171a49210d790b05061955ea58c9412827946e5e2ff4f2fa33447a96ce25c1e5162ae8f2ca95822aea5c96c6830a5c868e14a8f2f71b9babe1614fc4a4ef30af489ae3135d79c849b97f26dae1667f1ae6b57c6caf8b9a782cf068fa0c1e473d))
(br 162
(packet 8 7 12 0x12714939cbc528a0bcc4591e931a68766a244f95e4b9190d366a240fe79a0ab50ec926e44935336329eae41deae23ad31f43b91d49d7eb9aa91d7d893c6c34e4e29449b4eae3f8c845cbd3d116cd27a2b28992825de74b908d38cd9c8ca2347111699118cc9f0acf2e2958b759c5563acd12e103414391d5bcbd924aeb22cf1d2ba575838ed569215e5855b110cdc0c76333f05e63a912f295cdc8dd2e9214293236cf23ab6acd722973519a24d7e052a0471cca2d9f5708ede45b457c757f6749d063307)
(br 156
(packet 6 6 9 0x12748cb596d9fa474b123aec849f868a32d767957858cb8a5db49b58b5e472521e97890ae59e42c90d1c4bdf6cf15593a8eb3c291b1672f23618bb6c6eb22ccb797a1c6b8afa4b6d4dac67f0d)
(br 144
(packet 7 7 11 0x10b09d79cd42957e4d8d70bfaecdcd70d2ae879372d71979cf4ab8cd4d4459673d8cb3c23485d664aae82e516575e6d79e8a515d7997e6b86812ef3b383587941bcdaf4b079906d79ec659e4bcd359e1415e91419476b812283b3d761a1af3d26e0af5f9a759869678ede46996f318bf136d76893712f675bc68d1ec35d7994f16fac8acdbeba2c7499ecde3723)
(packet 8 7 13 0x247190c9aa95f9fc742af712aeb0a263248d3723357acc94496ae23acd11dabafeaa35c6bc75f60b7d667b1b1116bc95822227da4e504ac95959cde373d1599b8b7d7e222dac90f33c9374d92744d65663ed4b1ae9967c970a4d4335932519259e922e29b1e65bb06bfaa9672d62af07490b3498b3a0d6ecd18d2d657498b3a4d6ebfa0c767e504c1867a0ecf4913e3334758acf1d1599b89b6bc9458d72156cf5882e59e34c68aacaf4749c4db5cf31129e5253d9383163ba6e4a2cd599edbe6f1b1662e459e3a2ce7b2751cae0b9b3b3d2e14f35a7ca3abc3facc9ea6daef308bb384d9119e88b26e4b59062e4b599b90ede3351d136ac93d1125758c468e25cab19a8b67ade475d)))))
(br 102
(br 125
(packet 7 6 9 0x4fc2dc2ccf67fc68b308fa6b3cb7b4c8c24d66167271475b947116b767a440d4246ceb7b085859f4769da6ba1275f87f13b2759a4c5868ecf0245136f4589d0b3122cfb19746496758d060dcf28933ade8b1d)
(br 69
(br 174
(packet 8 6 11 0xbac10795687f44acc67a1633d0b16743a3b6b2e8910b323c6d2633c9bc2c4499f1d5bafc2cd5924e520cf50ac467ae49ea6e2ced32990895a4c33d272719e33d6259d1e3ad303dd063a2dc2cf695ba243d9fc2fd5e6d9f842e4b572526d2d62de5321608af4dc5794b12a9b8fcfef308e57cce932528724220e52096950e2938eadd66c92c62cc2b9ecb491e9fb796727b6f0cfb3941b7d851b9383dd9c2cda76116657859a1b6194c868e09b46a44b0937598b7949324a4ca4eb61b3c856f23)
(packet 8 7 14 0x2aa2bd23a6c6424ccf12667afeaf1d09e97f0b608d311d50afd9e4669a5bcb7cde47211270c99fd563a0895bc741278d9f8b5c9f0a6d8c824d66c9142498b3abb4c49afc1128127ede832ce2fd26b7b4d0444848e972905fc1e9759488b31268eb4c4f8774989b5bafc33cdb19ab82dd2b1916e678bf2de16830cf0cf5989b5fa26af1d085abd23508b1698a15f8af13e34c75927f1022fcb74aa4416289c4927a08449a485e0eb22cc3dc8c59a4c8ca952a6db490b08912aa1598955bc64af92a0694aa0d1208735883448dc57a3a7f59b24162cfab8b12cc58967278eb4c358cf19e2e89b40c1d421cc409743f926c91262556e8959afe8a2ccd30cfa5afc33c9a2846796e8352c64858b7598b35286bd7d0b57b264325))
(br 62
(packet 8 7 12 0x48c91cf4838cf2bca6c8e33691699184da7da721119a68d71293dabc526528cacc8789b2bd26b79f86bda44f96e3176fbdc6e474118224d59598237035d16e41cb3d76f75915f59da64607959d642dadc19e5bab836d7e7e930cf2bc5166e19eaeb3ac83c982835bc2c09f589b6d3238c83d84396d829b242af05b49adc2dce620d0b2d283895419acce41c56a4d5e15a8341cfeb36493728b3f0b1acb3c2b36faec8da725)
(packet 8 7 12 0x12341abc4de1abf0a18c82dadd922bcb721a1715e9bbcd7e9309f2fd4213779a4c91b255a48c0f67f50b255ed31234a93a1fc3f9e4369232d8b71ec4f96f5741c64a095741cab8bd83d2c5a60ef3b6afc56ab227c7f91b4d120b4976975924c1e69f24cf233c93ab96c4666e10f192c8a507b21e6e83d6697450875fa332117e16e46499fd4223a7916c3d90e15e438dd4a2bc3cdbd3e6b0ad57a4c4487b5096741eda3cc9f419fd92b3))))
(br 96
(br 144
(packet 8 7 13 0xb70d71365bd5e330b03cda6322d34d919a74f1ae29765869239e8d724695a969a0cfacafcc90676494f16e579f435cdaa58cc2e4a0a167bcca39595a42dceed764d7c2d6ab92d722164b5f94f29f5964d2c34cb33c9610b7b7d5e53370b0c3458707499483b147bc85995edef346c59eb2b73cc8eba8b0b5d967a25337ae85c95c53e6e6b09f9b8b9468e66a0d6d76494f12f0d5292514a3166a9d17e6b85cdad673d13d9b8b916b9ea96970d14b0b379cde8e64d770a23243d19ac8c8c64b797b5be334f52c2e9a11b9b94767dbc5861a2cef30b3bdcf6922bcc18830f6b3b795c2bcf62b2915f8976b9ac7a9aecf3cd764699097059e7a6b79a32cf0d616735bcce6bf52887a467b236bf5787524662a949b5b91b28e93b3c6286284d95cfb23aeadd56d1)
(br 180
(packet 8 8 10 0x1f41a2bda591b2daaec8eb33923651e462547a8d7529b4ac88dac6467d1472d94752bec46836d64fa0735f944679561cd7e5952b46334d25e26cb3aae4626f1b21f5f0b79b93716e375d4590f7d848adc20d9ea526e46ebaab246af68cf427dae13ed74d9372dccf1562fc9badd070b1162cd3621d424445bc2d2a10b4d9f562d72d85285f9ad56d10ab2dcf234cab588588795bd752a7d041912951567d9acb1aeaf522162cf42c27cfb6b96c599375593741d5e2bc9f33daf231a6232b309f7dac5ae16246c64ab57c444a9a20d2d1b69570d359157678919acf295a6a94db25)
(packet 8 7 11 0x33d4b19e92c8c92858b3d4b8cd5c88a8e28f0d7d8fb27f2591a4453e1629ed7a5c3c8d8bf17eab68939173294c911137b7c8e4a1665ba54495ea5b8929255ba5459936b16bb2433d722e44fa6cdad31ea2dc86a641b59e8b5cafeae17ea3845cdc2bb26fb5bca4a4ab22af4b16f5594c6c24b594f66f0b067d545f93695a4ed3458b716292b5df7110bf22cfb94835cf627f835bca64a35d4f1aefb28e93858abd6e8b8896f27b37136d70ab93a6f7b8dc8d235d)))
(br 105
(packet 8 7 15 0x1679fb248e911474622c44667e5d1199fa4c21e7ec992a2c2ccf6fb1117d845ac49591d4ad16445f6b91e6bf9f85fc9c55d7f1d17e58c948ebed9e911326294733c2567d629f686ac44ae4e874888cb3c7dd1e960feaf2221730d948cf91a1494a1a91b3ce425ed251d1b918bf0ab628cf5fa846782d74755ed32b123a3d263ab1136c91261ec36a1d662562cf5f5a4db2906db491d57d26796781fcf3474e646b917919f47b4833d86474f45893dac26f613d83d95ed7470b355ebe59cb5d7cf34770acf53459c7f24ecf1669489b1667b15ef33cd1ebb234c893b3e4b21)
(packet 8 7 12 0x2dcc91923698483b441f52a49415b6992c466e0acdaecb2987868a94b3967b2cfc22cfe34415a8ed06ce4749c1d7e9114d5a459d1632918929fc4c9a30f0fa2570f9f94791a46b246547041bcd628794791b5e97392d6142574f28b1421b592993d82beb72ceba8b08ca154ad12d651e9f1d1922333d52c96d2193670f653e1719183a7c3e9a0f2b316f9bc6c3f8c9a3bcc2b4f65f891192b114d1ee8e795ba2c3d8d78dd3c3d8a6d1c1228ba3a0c51dae9b5bb464721)))))
(br 136
(br 133
(br 90
(packet 8 7 11 0xbd947aea1c59aac6b8649ae899686bd666e9b147b1aae35d479696f9ba2c55d162b556cf2ce53e362e51b679395163228e90cf490ace1e9be1459cb19674ed565a2735515996aab0d05fa6d3aa5d26ba2eb57a7cfc4dcbf688bf16652cbe4a1928c9f48c88eacc8ea9526a1055a96aad107935cfa5565a4dbc9451832524b5d19e102a4e456e33c7f1d5894549492d74a3a322b33710647adc48b1e4b2d0b7419ae2cf195fc751369)
(packet 8 6 11 0xb4b5cb4c844853d879359fad2c10b3a3821ab15bd1e7e4f451e7b2d609472bab4c845a642a927e2733f8690f9eb069e8b1215593a0bf30cb496c844b66e48592b357937096a9556cf23a35caccdc59ce6295125996da4628895b88e96796da5660b752aad9e8b5492d2b33726f851572af37958896494f6bda583251472aa859683165ab79f82fc9342cb490b3d8e12ac916f0f16e830649ec324f7a363aac4665b3f11d16796ae556cf54937232d724258c5baae1f3d26e2b2aba388f112872b28b878cf2dcaf4190f2bc9b6bcb582d1))
(br 148
(br 125
(packet 8 9 12 0x13a870f629345b3864a1d4717e5ccb54a930aaa168a21a56ce65e2cc0ce875ca3e8ecf19e48d3a19e5b6d2614cb922cfb3c4e72244246ce0ad3ca8420d5a9189b3c556cf2396b1c5c95518ecf4fe1a10e4ba4c4b8873f847a4c87a3acc5593ac716949adc4f52221cb956b3e8a2948cac22f46889744aded29328e56561b7843ab48c891569846baead1b3b3c5996117a35d6f6949a0c63961498d72559e31cd768b165aa912e59857638972fc1f8c552b1d565754b1624f61f6f27a5e61a9c85bebab10f6c79192d2c6d3475b841a94d717a112b735eba9e93d2cf5552e5a9112d448ab52b1d9ec1)
(br 104
(packet 7 7 12 0x9b0b7126a542cb44d90f246c952a742b52650ca59690525ac5918a3acf5d16ec503e91d2e25d7e4e6d6934292310fa2c1c2ae8a91b1d3aaf27a9c8ad21e5b6469d0589ed26b733e8a5d4274f65ba1e16949db5af590bdacf69498d767d54043a747b52aac83a4d8e09749b5d9fa396aa42956e2433d08396b1d564ac4daac52936c74e8465235285b839ade96a555a0d9ec1)
(packet 8 8 11 0x93cbe92bf126142a567ac415b491270d52b244e61a324da4ad262452b67ae45f95a10a48cfd720a4c8cfa4e61ab758abc25b3d4485fa4549508bf5249ea544d8bf2dd2289588d75246b92217291aacf4aa955ab93dafcad9ec1089112cf0559f4dabd18e6b8951941ae6b489f5922245f992a54e889256a535d9f5d609072bc15e6150ab45c6be2de46c910727ec916f4d98e83c8d5e52d552ab6769a44838c952919126ad14256b255e2742dd3ac908759864a4d6ead45aa68b25)))
(br 158
(br 103
(packet 8 6 11 0x49521256b912d9084b52aa50b3abb4e4a4b448e3a4b5ae8b23295896cacaba431d5caada216335a44a3862a454a28eb3a163b457daa4a5a32554b61aeac818aa52cd6427ae5172d488971234b54a1ae7914f48ef32d5ca2e42c113e6b832b5ca2c65621aeb325aad548b3a5c52aac3fc34a968e936884790b2328e6b96183cb57204faf955476ce1f71da3d146baaa2e49dafd746b8b9166d742827ae60f2d238b905cb46aa5548eac63251caa90a7391d141aeb791c84688d18c8d15497941d720d792aa420e3fbcae6c2294912a4279222cdaeb942cb6fe28e8f106b711eb91562cd4a22c5493eb35cc1e96b5)
(packet 7 7 12 0x14912290ae4d31ae8392120f253ed66a90b9878acc94b1ab2fb1f668c3e5a25a68aa4b990b045c949515521a62decf411475b979afc3c15f475b854ab33792d14b3835ecf215788f0af4596f057c3487474dadd6b5d9185fabd191195fad60e0fa8cc3c448d706b9f66aa58cad48289585bd8e4741489230a4a44f27d2256b5d2fa2fcc52d4504b226cf27da4c8582b1))
(br 88
(packet 8 8 11 0x12321e2bb2186b0419f1d9c8c133e422573f107231231372186b04485722865644c59c1692d3aea2c07d3dabe421791163dd264721292678c72ba1ee434991ce63a2dc5b4fa46491d863aaf0af55b1e8ad10aec8d825a46bb1ca4c8c35cfe1eda604eaaece9163c7672fb2ba1a63ed6e2d1a645b3e3a2f54528a13633d1e26ce39116e26dae3fb4c76322935d041a86c2486cf4529283845aceb7918ab22d9f1d68923123ba923acc844d8b744890a6d824659f390526be9b33e423ee3a22c21a6c60e928f91d761ab5)
(packet 8 7 13 0x242484ab6092d0b990aac242b995b4eba8b18e25ac722d4223296ae4c112a3f912c755b444396606747a1d7216989c74226d32d0344b9aacb4da44e3b45549696085a63b1307f226a9598a2c7444a5a9555a958efb24e35c63a0caa98e8f96841e5b5526a51483d565b19a58a2a8444ab460a752b28a9f9f61567769c762634d2d4345091d688a12455a7904f90d4b49a771fae4525422ada29d90ad487891ad31d909822722ceaa90a9596da41eeea968bccb5820b32e9ed5f2145857adc14b2d63882a42c957a4c474c1089a768a07b54a565ac7529212540f66b255239693ac757aada22cc3baac13e52da65ac11661ed56c725a16e4fb05af052d22d355a2c4df6c5)))))
(br 130
(br 133
(packet 8 7 12 0x2c49594f8e9252c567690b55bcfc9586b89b3d56f5792b049e926167613052f64949284b78a166d844e67e66ac49e8616492b1af3d4356ec1458a12c4226d218e7b64845d2c4ad674bd17695bb064b290975893726ed7609392af3f0af334b5588d760da69e0b55bac42c6d29cacc2dc2d536d7b482f5eb579cb064b1923215ec5aea9e52525057c956e4958e53d2e79a6812f495c93c868c9a4d745656916a79b3c9410e51d5e7b3cd3d66256b74340c53db5cf34f1793261a03dc35ae79a7a642461ab502ded2162870b15aadd06d73cc95832123a3d49092596b1c96853d06292b7bd841aaeff4790abcf61524656ab79f826de759062aad5ec715e4db5c236b25c82eabd8a29b218c93f55d0f136d794add82d1)
(br 148
(br 73
(packet 8 6 12 0x22d522a5633915e1ea9721a4eb1c64972af4c8b9282a945c844653296812bb5a4532c5162fb69838cb40875eae53291161a1c8415f96d0e42d157863b142b4715cd04fb15e12d23d0e42d1548505215788ed05527119a50eeab159da4569411f6a489cbee1a915c89296786ce562045d861a92a4421e85a09615250d48ae41b4fa091b0c344e8b736c9672b125ad1578fb49487087929f6b10fb5cd04515f61f6c958919a0accb3941458af475a2b75487d0dabf10da48a12c45fa66c35d0b3112bf5089b1668b059e061a8310ed358c9417e6d438afa2d660f548ae459a1e1f506b15bd059b3f)
(br 88
(packet 8 7 13 0xc72a49e8245f70db088b4f4226c2b692215e9932c36bac11327d8874f421d82990a943bed6769059d761a21b67145435676b4388f55cfc3ed523ec2bebb2524a0ca9186e158251c60bec90b4460c96d235c978b3ad70d439fc344f64387d8ee7b55d1e7ec9059c750f458c510d48bec60887153697dacc33512869a243a3adc12ed7358b0a6e9ed74ab2c24e459ace12b25a6459a2f0761ae87f35cc77d9ee8e20c18efb0628f35d90a2ec20f2689f7611a2433dd1d6f23)
(packet 8 7 12 0x2bc2475d57b2448848d5e91b08914c9f648caf68cb42656615e2453361256b715ed191c84598b34c8d124268c8cf618e3f24268d1d56a91ae35d6e2bcab1aeb76887b2ac2bd57590af3d9e723358c71a2af16657bcc57aac4885792e96254c77d8d712a48abda2b7a3b04908a2a84a4a4a3ecb0c9542c99f8a2a8431495b080cdae986c3250b763bed42c9147a4c864635c5996e8b10e245f61f6c71af8564955494fb919ac2ad8a2ccbe2cc59956c54c8ab246b72720c5aed8646c77dd1d829d)))
(br 158
(packet 5 5 8 0x2d2b509748d6a62d243448f1a24d1f51d5a891b468b19)
(br 88
(packet 8 8 12 0x4fc5bc8c2d6c221a22c63bee927b0b5a4cfc63952b38e86396efb30a614f35d9182aec30d48d83390b5b594929e1b5f79106d66b04344da0dab706d4db5d120fc893ead69a1738514d7dc8cb5863d344ade6d211ec74e85ba256a31c34efec2c8ec31d9c8116595ba245787d5a92363b468b191494358e2d34918a459e6ba1f4698a1579dc6995e1af933cda69e31c18abda20a4d74d74d81b4f35d57bcc3b9a21e4d110d16b70c715e8b3c8c718e459e69e0daa6abda27b918c50af15ec5b5e342bcf299048a6e1ab5608792743d89f33b4c1f6927a8670a112cf6465a687a7a2c13af560809f0d3ca32c749a656721)
(packet 7 8 10 0x527021671d246afb0843e872748d833918e2967925657b245ada62e566166b9192af13e1e6b2c1b0d3d1612b4fb4c60acc48982c74c83cb1c50952af18e22d5e16145abd6f2316e1e48b25af555b05a321)))))
(br 134
(br 148
(br 96
(packet 8 8 13 0x1565bb252528e2469b798bf17e5ba25221619192d324e64a1226bb1df60b76bbee320b70fcfabf24e890ab229dc0d67714ac71831166b3ba46bb250f60ba9b5b8bf31cd6fb648649f4585935d48c2deae1e5ae2fc79d746bcfc585e723b795c25d221b4651ae4d9f5922fcd752a0e2def3919ae82b102966f930d752c845f8bf5ba46ba09759ae42fc41aaee2a50f35fa45320b7489aec71395bc3df6c50fb3e8b766957117212af55528aba948c852cb42950723aea65e61f68b12390a5daecf)
(packet 8 7 13 0x1a634d6250458d6463a8e34d6361548c71f659d5f58b4d9e504b68afb26ce91161588b3b24496dab3a4d22d3157b38b5adb41122fb14b928b6a4e821ae917db26c2a99fce459d23488b0a46915796131d3259c43cc7afc1e8221e4881135948e054154ae5f72d1499f852d2364d845082d9fc5f96e2dec291a459215f4deaea12be3ccb791b25628bae891d842daf39193f19f57698606973f2c267c8ebab1928b3ac35d1ae5855e21d6622d6e2ccaba6c3faceadc082decf811922bec96be350f0b7c0ac35749cfe82cd2962beba34c2bebe93a0852ac52d678b751c15f4758a6428eaf26e33ece8b58bccaed064721))
(br 133
(packet 6 6 8 0x14f49497cb4a5892d2d822aeb79fb24b0961a3a9e5853d3158251d67a692f51e5b212425655753562294a3937a9cd49cd35824e46b8a558c8427297abcfe9f19)
(packet 8 8 14 0x5ac1d231e666b042fe6e35ede116a934c52b070a1aeb5149a0c769a0fed30794cb5c04fd0693639bc6c25d7e6baba5bc5bcaf67a0bcc26d6a2d45071a8bb7ade472102d7231d13fb3c66721ec63bcc2329963821d4264b35161f4b504dad5ae26566f360e1435d6a2bc5ae663b4d0c722cf208357af27915f6f0c722cf375a782ca6c1dcaca2cf35d5b89b0f656431c8b3de24f35d79c8e43471664fd0f579822362e6bb231661ec6b9ad82991660e6b36087b21e932ad8e0af59c3c1e55e2bd6f2345d1e42c525a0f3abb053902fde6c14e6ae3049ca5a295829963d3c9cbec3365a2c44b6fec19ead6320b979a2cab96b3d14f6b8f3a3cb41a6b33d84b9ec59dad3206ba0d633d5a897106c130a6150655c529736b9ead5e7192ce3068ea786bd3c6089627ac13cbcd3220c59bcca3a9e59d4753eff3d5ac8e42cf)))
(br 148
(packet 8 8 11 0x44d22d323241c8cb3d7ecd01ed2ecf2274b12b6792b49da5a721057d26ad54833e329d0afc653aa9588166a964d7ee22be9323a919c92312b8c8a964ac464dc424d5235c67a7f7113f49b2542465636966c94909679f83eb258e2bec94fd9a4749f8b32de46cd58d044fc64ac44aa3a9b89fa565a935b96926e9d0a511349add222429754849a94498934baa48d9672bf7fa1aaf4624c57c7b49aa412d2632557a383cb58ed1)
(br 133
(packet 7 7 11 0xc1b3da51d24a27e2251627f2d43adda213654956d163895a4b2d60ce419ebf2cd9a2fc9cacc6ba734d2722fcb30bf2cdfe2ce8e7921e36a969b6960822e9ab716eb30bf0ceb33cb343c8a14e8b1a4ca5accc2c70d7a698e9c95726e31cb7abcac2c506d7b4b064b19)
(packet 8 8 13 0x34627390d1638836984caa56613eb3608549fcb791c84166c153e3207949b1c45a9e53e32b310666abac103048b3caccf65b8b379c8e42b118203ca65a61a6a98eda44c8b76885bebb371af4f8dc8c474cd132c1b4831279608d7a79a3691675bd834191ac6433d0ab608c19c84ad3d05936a949e85999e8f4f698c52849e9565fd2c50c559e54fa3cb44b8973ca9f2360a2c9188b5f891ad68d15619d67474f5a63cc9e89d62942d3142295162747979c8c3ce462ae8f2d60a642dcf309155a7a035a967a9779c8c79ab32d60b4642484cd156c10ab6088b4b64263d3c1f53a0b655d06d32d24d6ae90d3c4a8da5e8bf9094b486732560d9632cf)))))))
(br 135
(br 105
(br 128
(br 102
(packet 8 7 12 0x49c8ca362bd3d9389f044af53e9342be52316224c43923a39267b578431122855e8509c9dd963fa46b14fd3c5095726f1b0fe4b4f8c9065d6e8a890af42be526b513afb14f6092b23d122575764895325f216c304732da3d1b9196b0b7474386911e98ca428a6d4791b12b3194a242256a5c8892bcb942be526a7139538cb19628f395999c2ab3933a9c7f4f91b0c6a7139aa8c1ab955196f9a2a7cae04b43accaa8c1192b131a9c2257a29d0a236b315c2cccf4716b42a9cb62ab451131965a7cda53c29a7c5ac43914fa16b299fc11a6364a9cb229c9c9578692ccb42be4439573f87f10f4742acd5f17)
(br 147
(packet 7 7 10 0xb79698bd145ceaaad92356c56e0a8f5ad74b489ebe4a2a435b1455a8bf5c42fd17837ca4eba2d33d5562f5709f2fd05105429b68a4d4ac882d6ebb4528a56ebb217c92921a9ac854560dac9183e6e75d5ad5e2b23e6bb7321a5cd6baed6e4210e8f182c524c21ac153d544381dd62c528e5cd2699aed6e0b39)
(br 87
(packet 7 7 10 0x8fc6c9ec5c486aeb50bcad49e8cb59c5c7ca2e4153d5ae068a850a7649473c8b5c5ca39e424d4e415f2914291f12bb5c448f9118dacc8dbe49ea37235a88bd3ca7a2e7922f1b29f5727a8f85fcded653eae4d51fa6986435d13a1ed624384cd6cb50add768e8b9e447e9a23e579a98642166a748c245f290d3c18af953cae0b39)
(packet 8 7 12 0x15643a9cb4905bcd149e94d4f50a5055914f1fa2dbc2254e47d2222c7ca9d0a55c9baae049a757ef9b5986435d10e10ea72374f6085996b15b7c9e58b5d90860a9c48d4d60a160b390ee1fe2e0a72111f0553926045b055659c5d0e2535910527b1b558f923e7c9dd2623e434db290f62ac87599e6435d1564390d1593c90d94d754d9091710d60a9e0b3930853c7c43a0b391665769aab8439b54e1e62f2122e197173b88953823f0544d7d2629c242b39ccd50eb5398931175991bb6cf44ae830529a82a7ac10a714e6d5f8a723f5f82a7b4521a24ca7af8b30b34ad3429e464a5275d4cce50ab9))))
(br 143
(packet 7 7 12 0x1214444c52182d1c44956c711257d563349328a1ce7282866a25264e5568f12182982f3a3a9c334a798a422c5212b23ce523ce42a78694729c5ce9b2182855c8c2e54a1525b0a97a8ab5ca3e0aa788d745beb68da9a2bb4d7aa2263caedbc8ea0b4d938ab1ea3d63256ebe93638b319a82d342590547a3655b1d4f410113859ba7d4a26e9f1374f9ed62fb)
(br 148
(br 83
(packet 7 8 10 0x12b351055ca146090d4150a7713589c6c4158244c2e9828548a3c4c60a4f4cd2425767a4c59b477c8829f21125b5caa44c457a8ef92db351e8da4c4f4988b93048a7c96c46572fb4790d2329e8f92d90d7da3e4e8728a90973484c19e95d3053182854d754f045ac4bf2bd5e1af3)
(packet 8 7 11 0x15cc721a8718ef3064ce61ab11729b882dae560bf2958f6b09cac4af57ada4c2e60a55e5a0f35ca4c436d6875488e8b9aac1421d8f0d9cd3c20c0dab148b142c58ab98293114248572930875c8a152b15f2242570aef306d296d6870873f8b9272c72bac479a7e1eeb657c7cae4a565a4e1b5d1122ccb914a9d14a79cf58a274aa8b998b3417f55aba332d1721724ad1d5e575210af41abcf5262b4b11561f9fcaea7a2da2fd9b6b98d1c486ae1f3579e8b998a4e0a990a5638bf7c8adbcc31e72b1062ebb475f9479cbe42a4bfa38c725a25a9eacd524f6bb4752c450e29452cf4434eeb10a5798969ec65a962293afd26fb))
(br 158
(packet 8 9 13 0x21c45e5b0d10a549055c9174149aa8ef560cc42bb357ac8456eae32df621452a4642aa62f111315155222f2310e7a97248ede8528aa92d2a0c9d8205496f266732caecd642f916657923ae95d20cba94f55ebb179888b926cd8c8adbcd270a94f83c9ed27579093182845e475d117aebee22b1105439350f9b4a162e3e51723213ec17ca43933385a5f2cd26a15c3e59a9f1f22da1d0ac14791713e3eebe246a9a387ddbd538b92157d17bf99cae9455768e8f888c13e4489824449ab2410a5d88b05ea10b797ca7c2a521262cd7ca4c398b91f2cd2d8f94441828582a2c488f96696d3e5044456a610575a90560a15568fab96f1134fd5c4c6ae574326bb318bc3636105c0cc51917255c64d761b210506df231f7276093190be5e6a7)
(packet 8 8 13 0x96c3429e3a44e1a1274594eb1043cb449d0f6b40a46c182ce422e9e215ea2d73955c43b1e0b31091bd541828b588521e273998be47c9824289ca9e0a4e5313ed631100aecb54dae6e938f5156438c124ccea72188ecc4528933b94f0d588a514d7ca4c398a549b2c3e52614a9365dad8f21096a1662152226b30499175bb5a96bb1d908a7b04306732113213287609394b5e7318289d4d489cc431e9a10e32e9e2a4939bbd6bb217c91d10598c5cfb8893913915d52a4d964e4f71d23a2e45cd349082e6d74f9cc7445eea30429cfe89c283ba4c499ee9ecd98c156347)))))
(br 99
(br 133
(packet 8 7 13 0xc51662c67d4994753cc44858b5d344969218c843acc44a4d9a4842fe32af11a46c8dc6526cd5384e63e4b4ea94a849b9398f98194a42c505982be5d26cd448931275b08759926a55fcc6ba0aecd19ab32321ed7e18b8108996cc50e0b3adcc59af37d94311907b4ecb50ef368be454e561a321a18d165896a254b7d921262b50acd8e635d499212431d2b225aa1aaad45f88b5697b98d742e75d1cc21ca3dce8b4b52bed671104659b552b89ccc49891f6308f59b068e4fc82be44fcb18fc4424cf32bcc4508bf4e6624c42fcdb2d7c850ce6228bae822e7250e5aab05fa765a9c858873539ec2c6868b98bcda2f5)
(br 143
(packet 8 8 13 0x9c87a96c7ac6d26a708f2d898a227b9180d2891ed0ef916b118dd7424ca79c89f8fcb6434b79182fe336bf0d43be63741086d0457b46962d423d6214588c8d5f055b91b098c865646e329911246c29a897cb3632b549b2c2270d226f99c905126f9908f51130d6088294b86c841969386ce4242ad86852ab5f35d4c857b250516246489ce489abb4144c356a1f2226778dbd465c15a228644482be44990721b1b2c7c96e0a0d74eef98dc4ed644c60c3420a9d306467b1f28980c64f7aacebf1b53aac284ab059a3e722cd9b4d4382ace64c444a974559a9622fb)
(br 148
(br 134
(packet 7 7 11 0x96aac4395a182b3166304b3ada2d6e1268bb5c4c5053248c91abc9ca2d6233439cb44854a17eb148a2d26cb083608b31f222eb655848d6d6f139cbec4c8af9c84ca0c2be9e8b60891a2ca7b04598f60ae3250e7b2dd6c4182192c9c94faea2d222bc57516433dd1d6202ddad635b2bc2be734f090aa4e6185192423e59abf2da644395e1de7290a2d263e52127228642af0f653c9cd1d165554fa5b054ef3)
(packet 8 7 12 0xd1166a710613a3d94eb352bec3065a514a57d8b3988f308d95d5679afc79860bcd16558f314a8b15b2baae8b13688aed3c60db4296aa5b422caeab11268a1e27456281cd4aab0e6f3484cd045d1d1a55c4c1cd211062428d45c4de614abf2371355cd54e555192332d4844c632cd19a27355b5939a7890b1531ae89cd042a54e21516c515ba0c668b1349be4122ab5389114f3933562246cd15d45a742fd66838bad05f293156096af79a9d42242b10aec4e8e0b32dac45ebe526991114e8934ae424896d60a2c558c10974779a9d8a2f4ba85d5e73f3eb36622b4a920e89aac2bd1d54ac4a388b79a9da305))
(packet 8 8 13 0x2ea79c3454c14868f510eab2263d5668b82ce4798f31e73182b449c8b3498a96589ca2c45b2c5bc8e1a2cc25d26cb82c8450539918346273998891aac670e60f25749b2e42f9065da64229d454c48c8d1b287908ba1b2ebb21798c1464616265d4bcc4e3b392ba16b9ca2d96159bad74b7ab6a7d36464c498c642e74d2d731ca9844c445a9ed662d3715f5bae9dde721868b4bd4a6c348e8f390921a7ce43ccb5d3642334305e6c9ba8cd03dc85976bb49650c189dac79d3e733182807949a2deacb08b2ce3afb8890d14e44d16a7c1489b44828ab1064e516f33d4346270560cc42870d5588b2bb1d139b4bd626264414f21e5268b09186aa597211396582ded31d7dc44459f62ba5b14acb4993949c5ae273179be58b47))))
(br 102
(br 101
(packet 8 7 12 0xa0a84242af12657a6652b901dcfa9d1635096a67588b511fb591f33d8d2d5ccc4988671e562f511b54919ad84ba62999484a56331a0e0b59ec8646af58c340c225ce72d46d3212f631639ba7c0af6f4b84c555b595ec6265ae1633f95c4c5635a99e8e938f8fb16657d1c2cc4cabe8e7b2c624273578b1a0c7d8ad2266af34b95cab9f61af211af312b89a9cc2b5e6bfa3a4e16f91262de461e46316e7315e2e45df625c0895aa950614ab539820512b523efb4badc25e5655c226b6226630511fa3be56a93b188ba3e45e469f16e930b7499cc2cd234f8735b8b75a8731b4578b8f953c7cad526978d921121a6d0c8da524a6432316625d6e49ca7b5e474116eb50a5398ad98e46284204866359c5d5f01)
(br 89
(br 125
(packet 6 6 11 0xc12dce68eb108b99cc1ba8096ce4ce8998dd48ca0e1624c4388733a0c28f7598ce42745d5136398bce3ef92324c62e16f854650629b31141a6c7c5363ead16e8bc667301)
(br 139
(packet 7 7 10 0x2bc0afa5a9cc7011214c53e282f53e4af9e95d4e42c6895393e6d173a1abe025b0c94f898c354e0c936a7c5b83d4db7f318b727a2344c5926d4498cb6a780c6c2434b296892584e921a5a5ce618331262f50f2296370124246df22874780abd0f0b)
(packet 8 8 12 0x1211070d0871fd422bcb710ef346d27291f227c9325c58a0c8c8b982dd49657c46d2e93126b72dc7c4f8835b87cc7c7ca4e370125228457850a745e49ca4f64c49fc846485ba5c4b90e3d99e32f515e0f6af43be6174f1f206349c6e023e4578534b84333a4c2e66219caf7c89ca36bd80a1e16b5050a1442b053e5b88fa7e964a4f61933d2422628c916f3470c928ef928f1957a4cb623c7a8b95aa0e67080d1c4072f414796c406c64e83388360bd682b713d9893d808afbe857c044358257cf68227e509ce9e7b9189097b1122eb579895790c761b3d10f2913e438b79486bd7647018d8b714f368f5233473388cc055e7b1729f857b26023d52115f01be9cc398af43c6e16a7)))
(packet 8 8 12 0x42c54c12e89a6d8e02b70a585ac868ef911b2374f4c8fb4868e7b85bcc9fa620f73f86827522ad2bdf209dada625b27f0d0768d84c50db5d5c11ed7472dbe53217258adc2c56e484204aef906bca6e701579ec3d44c66e4dde6f91e63e6374f5fa64076978d8485f2f3a385f898cfd13015bad48d8af46df2263014283dabc4b8cf636b85b2c447d312537925880c7ce689262325ea6d5ba9e164044285ce8e79be5015f9015b96df693)))
(br 96
(br 89
(br 122
(packet 8 8 13 0x5d490c145d64648e433d0534afd2e47318085a66290d2c29723afa5e7a6308ba3a3e09e1f4b6b705a662b1bdd1c2637ba392e468f23e1f450a1e36444446969cc1647550b7cd48a8c8afaaf7d9088f916731326243642123b4cc52116998a9e7a29c9714e46d2eab14e5583f19d6e272909e53f43a2d8a10e5bcfc16eacdb6731b85d3c79891ce56e16f13ab93124775133210f32184b9f4fec52624c6ea44e42a79e8d71422c4b6b716e79a5c2da64324da52d139c81fd1248e96bd0b72dd36eaa78fd0450cfe14b5ba2c4854e5b13117b112dac68e2de2dd175b24253da67a2862f69a534db698093129755090dbd8b3d8d8b4c648ccb4b4cc61717)
(br 87
(packet 7 6 11 0x94d3c0f72145df20459e6434f88cf4a390e1533d3d94f88c6425287a7843a2c43a567a7f085db68a27cfe514466af4d2e33d13dab9fe2f01025a1d1648d1107f4450e8ba095b23c9ec6d0b8bb14a38a592c8084bc6e7b1731850c348ca7a4f61b1329e9e94fa3c14f653483c345ca1a80ad462890c3442c467a4e52780df44367a554638dd8d0ea7)
(br 92
(packet 8 7 13 0xab099828b786d04fb25a4c89c9329712f11448871573d14f439b4ff0b085d2e224169a20e2ac45adc9e2247f25cba43ca61a46479a272120e2a50b0512191c444f888ad50f639ea9c29f35a6821d0a970d22ac2fa1d0a8d9e8710e28d16e1850e7911a4e4f26902ed04439c47d92d0a971fc13e538795bd067a5b8684c53945832a2d52690b7a096e0a20e4ba1c10532a5eda8d20b2d10a21c45aa40d28b43a155612a2ed0414cca0fa872ea152f3d88b14a284cc142e74ba6c653d8b81ee3f4d067478a73dd2df701)
(packet 7 8 10 0xc50f74707f62c1c8383faad8a29f358ca7aa703ee5216e589b672891321f7314a6eb3d53c3429e0a4c4f9135a78bd53ca60e08646516a704f6d2466b36f45d3e8e870995d61a44c98a430d10f635388dd3c8690d5b94b21c8aa794819d6e46d0ea727a0b6835b8a5cf51b43d063e0fe4f6371780856632a120a536329ea9c52d5b45845add0f171754a60a5363255d691f34b9ed3e16d7))))
(packet 8 9 13 0x80a22b71115cafc5656e1115bcf5ae632aa2c6b67cc4c42c7b58947227291162c458a5d4b0112a255626bc456e8315e2433d1293fa8f0d5884d4354e2bcf58590d04c4970da3a64af2d8264ae7d21a3ed3cfb10ea78f53e52115e7ac668f0b15e2bd2e07d33d1c98cf44f662948156af7990c3696a73dbcc25a9ec449085b2cae4688c543bd6160af29e7a2431b80d0cc63d4792bd062530d40421a79628a75ac846894d2521170768935724849488b5cb155f05919050a594c2e50a4e5ea576281a4a64844f9ea534b0964a44f11a154e8b898f948c8da9498846e6aa77cc4c1fe472710621a4062e4369e0578f5067d2eab1c367a4d918f951c155badae1b2989d2c869116287aa2e16318a1c5ca1d3d0615c22f4d8092d0fea1cf5ea2cb214a61a4d91921434a3c1428f4b55e1b2989a157eab))
(br 128
(br 144
(packet 7 8 10 0xb70d152827a8b98d0d1b10629d2f236baacae85ccf54e27b172329ec2eaeb326a9e864d14b7aaf3d52858adc9c92e934589741495cc4f91f36b0a55b8a2de52757b195d1f3450d71fe473d8d8a1a8a1ce175b2aef914b8da722442450ab128e7faec8d5ecb)
(packet 8 8 12 0xaca1cbf7cc6ca1c8c3e4265735b65c1452e3648d625fcc435e8648cabacc98ad687a5923123659232869755b5d62262cb093a4d976b197575fcd43263649eb6324b9988af15e9f19203190d92af5bb2c5c97b5788b0e67919230679b6abe86306d72de5beb2798daae473d1198593d1f685d654a46c49bed7e2944ad4b6317e2c686af15649d0549c1ca5a0aaebe5961fc4f636871f68dafcb6885afd42444164823e89f569e49b94e8764abc46eba20e9f1378da0e87a591141e0a46cb6c5e7ab959d144fd23578cb2464baadae236d723656acd0e246ab246cb15627d722f457a3c8bc6d0eb3a589595d2ba9d91aac2f646b30adc8dae3e52357b2e0b39))
(br 133
(packet 8 8 13 0x12109a6064208996b46865655b27e14eb944ace733111d5588923e8723ecb398cb0bccb66eabd549e93d8ea244f68e5fa952624c8c887225a22851949ade7e073449596b8d7054e9cd2b758a0c4f65a2acb12de58b5ebb4325aae85bd76c693988b91e49b8a715e67a3a4c5e952224accb490a36ad86557cf5728759c44989196581fd0eb3196a589d4ba0c5766221cf34ba4d7e1272d484909051123aa1e5ab311623735132485e69749afd722572d0ad4382e4a14bcb430c457f550cb41b4488859942bf9692d2974d90c655ef9)
(packet 8 9 13 0x15d19731098c75f60feab23a20eaf55a0c22d4a9365c4432e7215e49bcc122774597957b2e430d0c9988156b942a2d1b1572300e28b27acd72f390931828a535c5c95f41e968dacc9a952fb8893124646e62126f306ba6432a464622d4acb90c3413a20d17317d898d7483a0c57a0f2310752a4d971158cf429d1126ef95989308798a7228e9f27a19d728788acdf63248d91b39ae48d91b44846e226d3fa1c23c43c6d729709d3b89194d1b4bb5c12ec98682be232382add56294b109790921465630d09790be45589899ca39314792f63498ab6b8b157c15971f)))))))
(br 105
(br 144
(br 128
(br 139
(br 181
(packet 8 6 12 0x14519e19f5d4896943c947c85aabd673d15643867538f92ccfe29c53acca6b3e32167612c2ab961a2c664e0cf4713d53572a70fe55be427a4f4a6d1cce8727a7f5cacc1e4509fd3627ab933b3e963d02bed2b3b0aae33c3169e9ad36722c3691662cccf37ae822d7eff156b9106558a123596af33c21cae0ae792594d4f572b3a59842b54e8d845d2c53c6ee62bc67d9c53cc4a63e5960ae7d10267053579968715a299fc19d9e14f190fe53d250e13a1f543192b4ae8b598cb8508a1a599e8e570c92ce9236a1c3bb3d36cd)
(br 60
(packet 7 8 13 0x7f23e33c679dd1fb1a5c525662ce8f2724e08fd36c6b94b8b949d662d89f58d3627f26672961f34bb08c90c9578c92e52f4d8f82cd0e4f8f90872bacc7357d2c5cd6727a3b2c9e93d474cfa794fa689726c4b8ff730633498a0ee9b7fa463fd9f4faec6cb49699e8a5be4496f369c19611677f0f98c93db488cd87169fa38ff26c9ec6c9e93db49455353d8c8ed9f57)
(packet 8 7 14 0xcd2d466acc8c963246b14d89b59859d243fe9b6329dfca58b1b0859d2e3e41410e66d2d5e9d038cf56657646b1a3b2c4d93db4c6c4f5197f8af27e8e3fd1909959892da5438b67d5ca39252e73d27b4da58b329a4f56a6723ea3b2ec24f4a494ca392547e96cbb388fd345994dbf99ec613d66bfcb4ac64fd1c66a7a11affb48a18cb3eae0f9a2a9b4b23aa29232e6b3a3832545578b343b2e976107f91947246cf33d8f2e4d2ce12f4511f9c91f4bd36c60b3b0d24a6814cd25366aa729b1f4b8872b5676316620c7f0fa50a9d1793338192afb3c7d9648ca5af34f0a69fd937329a0ff8fa58a7a7da6361673d2323fc3e632a7b3e0eae63)))
(br 146
(packet 8 7 11 0xcd1f23e58b050c9af8af536ae064926af30d766e29633d9b3779c6c2d59e33e6e2629fa9c296afa68468ee79ae89fb259b4782c7c33d5726f893e53223e9f649570bcc168e2f30512769ab9e49f898c149ec668e3e4bf88b4da84829614f63299abe04e64fc67aba19f7d13182c34ef57059b060b479c8b330433eae0b345d867f5f16649da4508cf0875999f6b28b3f58c6450982274a6a855e1ec8759b259aff0aed1d324648cd1dfe10ea7b4866a9cc90f619ab3c2d1c19a9f2ce8e2cc8cd1d16ff6089114e33542b51324984ca2c17ed67b59bfd9e064d84b0c659b470a3dacf3b0d2e7e51428a9d57cf42cc62a4c3d6c2a7aec15f327)
(br 167
(packet 8 7 13 0x16b29b474fc3260a5a63a2336b5389883ea6e9aaec149b8ae9b44a71e97b4c7526129b4c759f572ce435672cf4bb0c8c9b9479c947a68a3d36d633c1fed737a5a7e1793c86d4989916a734d84c916ad17e576b6612f241b34f631531659dc9ea9a29a26eba3b3c99c10c8698c869e44dc9a29aa13c8ecbdcfcf697abbfc9e965a6825f1f5db484dbfccfa5855d2c43a5c26e3a5ab3c668b14b83ed75f2939b94b2529b2be2bb71438a6ce467d2ed627f6591e5d4f1b)
(br 174
(br 83
(packet 7 6 10 0x11f2ce2c63e59c8fd864ef355c4393dabc6ca3898bceae5244da7b578d859c14f90cf95da64e51cc5d5c2637da495f4f6af1b1667cc9c436b0c10937acc63618ba5c8ece2c37311767087599f2b3dae4e5a44fa7b1b179cb97982caeae6324e47c8f886dae4f85a591f0c9a4c6ebe1792f38babcaed21e7470a1398b945d9e4729)
(br 69
(packet 7 9 11 0xf333c67d1cb4850972934b8b4d1d9e51c5ca4e0b572b6678cf5866e2b6b0c7426c4dac4b3668b39499e8f23246598b359c6493357ad8a59fc1a6d7370ee1dcfe0ee695c8cf418588ad3cae4af5786bfc5ceb624d965ccadd1456e8acbb08a159de631695da4b28ffb891d0b93263b97be824c9fbee2ed23142aac60b5bab9472cc59da4f90ae21e528ead21dc2657eff15659a1e0b5b06958b3ed727)
(br 90
(packet 8 7 11 0x13749c93a6eb3d6447d3e1de8e2bde62468d0ab16363a39fd961671f04dd1d5ef30b20fe997f8b343b2cab611f2264b332dff5714b6587f9fc3e5e61f3738d9866e2cc91ce449bce4e2bc2beb62ccfeff0569225bad856bfcfe9f0ce2fdf293ab98c798cb4387d49859b2c4da3e48c7cd2c33c7667b0d1c79967beae62b4cbb0c9c2cd5e24c95a84ce13eb313e7533c6f5739817d5e8d26ea39fc7f8935cb3c5091b3ebe4172cbb089f3feae23f378daccc27928e56d05ab866ae65b0599fc57aba8ecb7f93d0613f9261853b378d87c86721d665733c7ca4e4f6b)
(packet 7 8 11 0x15b2b6ff0b982882dede71f1668f91faf8b31e62cec2799196b29a95a3f0509b3ca7279c8ef604fc17263fcac9e69b1fa5d1c48ec62f7231eb1fb0ad624632696610cf23ef5af88e9e4f9b9a5e37372f233e6e13f5b24e0a2e5fe2f2932f34b4f45e63a7ccde3757064d6d3e07959d86460f2f58f828eb3b0c7cb0ad607b7f926b1abd6e0b27))))
(packet 8 8 12 0x33465d2c7990d8d82c51ba29359b3726a08fb3e8b61a58589347cab22e479b3cf926d159a8ed1ca299a1f267b36564c50d2fa46448be59b457fd5c33de68d8b3c34a3c76464e54b14b48e931b10d91997a5d9c4c4f395d5cc619b4728e2470db3bcd1b11d95d5e52a709bab84d8eeb59b95721a9ecdcc24f4cf14d3ba7a4c4cf9ba6c988c8d9e9a4c56a617f82e69b5746ca6919ad8c1a38a3a1d66ff0ff8687fd2ca7a69867209382cc428e9b24e8af933c1dd9e498cf24e6f1b145508f94fbfc0ab4712667d5cce14549d24a5a7b578da9d9a21c3b89d3e55e1f2a14f833a7c875995c2d90d45b3c679f29314b56c7face7a15b658289ad6cadd863a990cf498475432b4588b18ab9be47a8b6b3166cf3393f20ac511610f45668af9eacc1a6970d29a9e4f6b)))))
(br 134
(br 143
(packet 7 6 10 0xc715a5ca5c2b75d9b8ad0ef5d63ac467856972cfbc852a7c49d3e3f126cb0b1877aeb066e9b58ad45040f354d8d9f599b8559dc19363a6a7c0f34d4fb2c29a9f82983a593fb99ee4e294af96a93020dff6359ab45299e9b01ed5ab37f89b678dd8f2528227e0a30b5f8d864a9429593afb3c4e59eb1d9e5e56c162a567dede6a7)
(packet 8 8 14 0x31caec8c9190549c9c0a6ce50f6b93893d8e46a72ae2471d1524d9429fae83cd3997c6479c8d4e25e5cd642ccad7fd5c43923458870a51fa2d42b15a8c11e6a907fab456bcd526124613750ac40d29b589525cd75e68b02ba6da4a95e615997bce3229e4fe36ad2ba22ecef391a9ecacf24e2a4649529f91849877246753fb242d68dcdd57ae8c11ff5b2372366d043f92624763246b5aaecda09232d73755c48cfe4dd06c9aea2c608c123627caf239b84fd6c52d36c1b9ad562474918b12e5e75d1525c814d5aa92c4f31dad59e55c326af1b49c3356227d523cd9233d1b0afbdbcc9f2353cf447452a475b18e91d04ae48cfe2ac18164dce4e871233b8569e54244ca548e82572ba283572ce8789a467f5882e3579bc9d2647491bcd9e19743d2c21e972715b89d5ca5cbcae82ba2ef652d4197bcd4f29))
(br 130
(br 143
(packet 8 6 14 0xb366d1c56b1c3d43e9eac504f98f61a3851ec2c5c2b04b3a8f5b1722e6934d4cd745364e9f9279593f14d49c9de741024d9a9b2cc52e9aaf058a6ccd988b15987960a7c52c6689b54e066252c796082a4f6325e76519a64d867e77a38ff2ce931fe37638a917f29abc12361a3cfc3153ec1156264af3d87d3342c532674face4f2512e27e9193931303274f897066d1cb3c0a7cce24e5e30460c9de6a728e989671822e69b61033a7d9747a589f28a1923fd2e9f097318c54f99e9b7f12e29acd4fcbec717)
(packet 8 7 12 0x163ae858d5c9709756a4d32ff18da0848a4c87638a71ea9f063ec2975ca4eaf2b0ae8975cd86d72706dae8cb669492932514992925939ec9ca9a5e48bb355da4c8cfa22ecd09b66ae43d88719aa7b596b65c64153117f8cd069b0a664f25599172a4a586d549dcb90b54da2e54c745e44fd0e49dae560fa9f8bb36621dc3bb2c9f29e7b1822e45ae7e8754cac10eb313fa48b1a79ed32182649cc3b982a992bfca6854be55e2a523a485cd356198c5c616ba302c8d94acdccac93f48d864b2762d1c0ae9ee8e29de723a487aa5c4fcabda5271d09317379abd765729))
(br 124
(packet 8 7 13 0xb38cf232331744c509324e48753ca445d365a8b4c9519538f522f3d5c8a929c6693a1029d8cafcb511a96913b29172a67ab9989171ea9924a167a5c4deb3910e8ba4e49d3e24a264838cbfd133d866c5c4a9331333d1d662720f725a3c4c496274d0f5488afc952b0ee22cba3d8b52fcc2913ccae3cc7b41a740838cd1dfe8bcb542cf0a789913ad94f45d2513e27d176b071b08f5899ee8e0a5b09610c22fd4b4b92c5cad94f2b6f59c892d2e8f13ae827c971728e9895e2bd5313a69571ff4b0b90e2a52eaa411657dae8e5e6af130a0aa4be14a7914aa902bd3f6b32e963ca368e14a294fe792c22ae969d64c5e7ac5)
(packet 8 8 12 0x11f13915756a8eb5a642e33f595432567c6463a3e2748728e306728b1326110e21d16a96289c815467b5d2e8e99678ad4e4cd2a467a7254c74a3c8d4f130ad5a98a15a2baad58d840a98bd16c3375240b3c2d76be15296cfd8a0c596a92a967c968e5842a54b8ba9345056d16c6af864952ad2f6549935dc2c963e162a90b33145aab55215b1723eb55cb3cae949316835b9e8509a4b927a599427911d4f4b962d044f94213aa98fc9462a5256c8ede43a9a44aed7294e83e89111f3aa853a69608752ba47e82469b44688d5085093fa0aba5d8fa4572172970a1608a39d5668754a9deb11)))))
(br 150
(br 103
(packet 8 8 12 0x18e8b2ae60c944a53263c4c438f39891718ea92d5422b5722a454bcc45d064bc52ad4fb79c644dd4a25e31df6a579ca49aa533960c34928b50c15c53249419d16b541d1c306aa5fcb796f52e9affa398efb8c8ff2634f1ff2517263bec4c59ab5868ff2de5f8cd13166acccf478bbe44f5fe17f5731e1a28498a1a89087549733d08ccd57e9e856ae61a2fca5a84a3ae5f3795a8c53e4938a92fdff47928c155c54955868549225cd55f33d8b94711f3d4fc4dd1f4b22eb3c4c2df47bfafcaaa52a5cbdf711)
(packet 8 8 11 0x41c1511161919613d6274f0586473d3d60a990a579a0a1428788bec10d4bab4888911926d86a83274589123abd0f993afc7c90d444fe5489fc4443a5e554af0d48ae5f69315722d292b64a55bab98f4189891854b262f31272245922b339439f75b12210e91648f3608f331df7298685b29657a449ea2e24415f5d48ca6c2244a39e6a998b2448d173f91348eb65ecc745e8e18f1348c929818bd1e721732351e52c1829572af5b2462fc4c6da24e19aa6b305a3c94aa854a1c54842cc59243b78b910ec93f898996872ae4f69705a3c5c2967a2df47b483dd1e7e0975cc146094748afc9e9962e45fa467e87adbee22c5))
(br 147
(br 128
(br 162
(br 102
(packet 8 7 13 0xb3142876780b67d79b3cf949ad424d9e505ff25292aa9f2a717d9c8ff7d85785749cfe824fd5992c7c506c214e87b5941948b0ab48fdf4369735be7f417f83cd844e94efb0a76789d3d8892d5262d49d4fdadf3192d652ee2232a4a8422c8dd2542cf24a2fb679c971b5acf0a2935d5c5f25254717fb7aaa64c94c5a9651eab6bb4c5c2d52622cf63ed1714e7da4c2853e8bb252e2142d685206d219cb53ca7d665cd690a15396a92a4d9f1d)
(br 72
(packet 8 6 14 0x27ab50936789eda5fe15ea17cc94a4aaa5af16564565f3254f4acd56e6a72c2a083eeb2951f65ac171a2b2cfbe8b12d40a794dceb2c12735b2b22756282cfebb1f1256089a9f2b51f3254e95b1599fd0458c955a29373316a399f6905adcccb08ddcd82a724af9a5a1c2aa6d608af5cc145c8b90b936d54ee24b1f44844dccfa33c67d9ca0c7d5ab114e1655e11b7322c5aa7692bfaec445aefa4f4a5df70a11b3cd2555678b3d2df22cf6f24b835f4be89757cf6d31713744453a4ed215bb5c14bf9f93d0e20e2a76293550afd9f1d)
(packet 8 7 11 0x2c505088b145f8f92254f5d17f257a8cb4fc45d92971174b996b10fbad9f2bf12e5f87d9cc0dd967d4facdfe0f964a1c599f21f2c939c942859618d6618a537cc5d5e9d16626b175c9251624947dd26deadbfd3a9e88b0bf4eacc116875988f55845a1d3e20b112e54e17e2550eb3236ab05143911615eaa7399b6bac118147c49be456c641629f11687147a59cd3b697f88729c23c9340ab42bb114395c21d56111aea1d4e6d0a7828cf24d7f1d5c8a720a8f14e2b592932745385723dfe0ce794f85729d0eb3102509053c8b928505142bf14279aebe55eb5)))
(br 90
(packet 8 7 16 0x1fe21d12132875c8cd132ff13229d12879f85799a5720aa77c89eb06244f353d9e4647d9e47c64c951d0bf92be6e248c1dc57a591143892c444893d5cd860a8f1629f9f24f60b6b20a48c4893d5ca3ec23e6d68502b257b99cc8f9dc4fd4e87a5973589239ec6d5655c48d9a9a8a4c367a172bf0c966d263b61196173555fa0b11ad87d17e4c84391f1111b2c38191cf6929123e9eae5835d1262c45eb34305229d0c1ae8fa2b229d6319669b44652629d663067929c5fa4df2af92814ec3671625f08753acc1f691b0a37499e858aac1f562931052c35baec8c3354eb333e3b690a12cd5e15e7d1122250d53a4457d65622aaff17b196685aebb5b3e416d1e60a9cae926990b38cabe0b39)
(br 180
(packet 8 6 11 0x1250b9dbd23590fa11e952d855c5c478953eaf52228229e469162c145898a4949291baeb142fe2222f239ed252257415648d4f5d94c143feba2234b39c94dac12c29c85996caa9b458a7afb1591124fa9c9336957166af16224e0a6d7fc96321625b14ea09b425cb34f8b3b5cf455d660b69f7f85b579554144fbfcdb258b95524a7da562b453ae51e6d09f1392509367cad4224df62f453ae51e91147678479b43d8a647accba0a13250a409173cacd3e2df6114f419196e3acd)
(packet 8 7 12 0x47929b393f56c43692ffb0a4a2530d476d64943fec24143c853439497ad9e228f0a78fbcc4a6e69f88f446b76b60d74538ada487fcfcc5c8d2a5645895511f6153ca4868b14591b53d24d20fba4d86b656c5395c4ed642be4a4fd263e54e2aeb70507dc36b25541276162c345ebe41f6c586d6e0a879ce34093869a4b392582a6e59b044f4414db110cf36867ca63acd45d6eba2ab7f5f55915dadd9c4945395f614adf22df5dadc167357))))
(br 136
(packet 8 8 12 0x17ef50b70d18d8ca6a10f3986ad443444a2c3d6aa87a48aad257e08b27d6b0d58d749ca1ac524a059d862f450b336c969623a92d14525f2b55f8a4c5ca58f95fc958a183690b35562f192bac1c942c2b303ea7cafb4d563292c15634715531c554ae10f5b49a461a2b4aa818291bad56730d15531caa8b5ac5565550e9186d754f29067d767e0cfbec9465ab75d029d8e32d6b55aec356251454848a2582183a3a3e7e1eb45add760b1f)
(br 124
(packet 7 7 9 0x4148cb34b4a825d58357042bee2e5c61a9120a1f6f38cd1427af3a29612c21833d79c660a29cfb86ca4828a5a8b25282a2cf62e2c2c92e2c12c263ce61ac5145496322325aa7e1a4ac8c8335671933d1e2ecf)
(packet 8 9 13 0x28a89a69475542dce46693960c959f1912b0315236160d1e7222e2df1759d84b288ea0421d8eb3b0ce461443dced61838518317aa82dd554d19aa69b43dc75f7691821698bac68b3d09366824d02b913e4eaea27ccd36b068a2eac14fc499fe24cb3bfe8b4da0c7e322ce51d820b3a259ab10dac153c64244a3a9ec22c3239ed7421d4e4fd2741049aa5722b693053b05e71f48bee53051ea64847d4222422d4ecf58ad59a244cd3ec5c66e5c6aa5554e29cc16385595cad95293065d6d2660becaa95b4395527e875488760a9d235d9484bd6b19122244c15388931df6c524b1f1262455baa843dacba959b5d554e162c77dca6730d))))
(br 128
(br 139
(packet 8 8 11 0x15e6328a9707965c7fae89299798d75824dcb4d568a4945ad54abd144b81b8e731abd7706bf059dbd6a2e45c96650662a48aaa6cb357ad6ba5a45c592b4d568b3d24a9e82bd673d5a84f52e9113d5c9fc48e929292319f550af5cace7ab5ae83e61b4f0f91f29130ab586a4b6f9c95765c12e9bb494927a85b5cde8b4b0634b8b51366d438792d5414f87cd1557246abd74ab9494f6bb6f2b94d0f9a2a9eab90f550ee2d95d28aabd5457d2d9253caedbe466353891a7c34a9c919550bf29dad234f96c556fe27ce6b3051697394096d91a6d9ecd)
(br 171
(packet 7 7 11 0xff30c9426d3ea707392a7a4f696b51fe0b13ba6c7fa5cfa0ff313242c43bafe62ff4c89f0e6cf0975881dd6331798554e7314fa6d4e4953d13632d0ab10933087f9cc53a6d8226c93172cf3fafd6b5d1f21262cd2a73928f915e1cd7f4b5a852cbf39c94ae97e7cd553d53d14a59452332524acf0ae15a589b4ee3cd2e933e8cf1f244a4c7cd156a26c94d647ca7c5f9551d9294da4d4ecd)
(packet 8 8 11 0xa7888cfe964fe72871112464fd26cd0934d867dac60a475f0f592a233fa5ce71a91021e230da59550c25f925a5d7c8e858afd4b88cfebab524a1935d2aabf06d94b36e6185b5d2c948c905b67a4d9b551f24a5263059325afd1442936156794b89f929594f43e55f4b2156a246cf1564d9fc2df239ea6491c940c6877c90a15f4b1665ca1c4995e125acbe50e6330ad6ba4947c99e17ef94890ab5a28679269123e25522a2d0491926247594888f99ef3a2c941229f47ca633cf9a2ad59b37)))
(packet 7 9 10 0x11f232192a705990ea7b4dc65313262297192bf39aa95515567a8b179e859a25395e489c7cae95dabcf5eb1119a9c85ce72c78989b15da7aaea714f63ce652f90c798853be59a09b53d5c4c54ef3608b7c5c5be2ea755caba637518a919552aa91c5d57888f318ac998d767a28213e3fcbd4daecdc4e52627258d7c57c9fd667257cb9cfebab588b1e3f0d)))))
(br 102
(br 141
(br 128
(br 89
(br 90
(packet 8 7 15 0x49a244dd1264cc44490a26e93a0be49e93d525419383e5268fd066e4f4aa9f32717b37b894c6488f91f35b25360a79e99c3fd2331a5d12d70a75c91f4289314f172d8931126d0a12e9c4a4a336d458a0c5c49a7a466db5714a29516295122848949a9cce475170f930ac9aad052e4648ce1429281126a72334133971505074b90ca0af2f9024d1ac9928539f3418ce64921029f21c42847d134105da0a850e232851ad3e0879b9ad2667185bc8a7ac88d27c3e93f64a4ef6126b97cabcc22ae9f2be9fa1c5f8935b50e8b23e42c9f3585fc9c3e6833749abc499794f6a624b4b466da0aeabf37c2c7c93a099cf3450a5a9c9364843c648c9f54229e3f211234657224c67ab4a0c654225c6bd052524e126674383398d4e1f3414bd151339)
(packet 8 7 14 0x8cde49b88946c949292535c50572a7282978cce4938649ec8fd066e24727acd74afa322fc9ec664a465177c8892b48b836b3d16bf262a592529ebe4f55e52d431a4da57c7c895a0abe931317aa7aa72db26bb570cf11293459491b833d664a15ef91268b1832510a36912a712609fbda564a5649396ca08c6dae535f1492ed2d4ea12ae3fc24d72f9a0a5e3226e24d5f3d27a8eadc2b32723355093374993f8fd049f849ade3a14b37141569272da4d5f2521717045cfe4e49cb655c6172e5baf89f0f649d3e5ba5875185a09fe4f62e634ba9d9205b49b24859e66112e157a5b3ce717173858b705d33a859e21c5b49a2d7f4517e33e6e57dfe50c64d2c5f9f337ab855d42bf0d729b577fc64398aba4d5ec99294955e2e57caec5c8ba96c90cbd7ee627f73a6a7a55ef292c654f21))
(packet 8 8 12 0x55c6788b29f194badc4c66e2d4589728b4b82d52e12eb953d553714e9b5fa4c17291137214582864e28490ae52e8b9182594c35a845752e935a897216af0af9194911257b2467c8cfa48d6a9b1722bd9252c14c894bb3d6a8b6b89b06b4dd26b55fbcc1b5262425160ea19289316e83d7c2bc8739d2c0d68fa1c44adce63e526975a889112b516e55d6fb19ac458b54ba4d7e00af31d26e75d8be0c5b9194f88ba6d5e5741f25757c5c2d4aeb74588b94c4596ab74bdbe46cb))
(br 124
(packet 7 7 12 0x242868999692daaafc4842e53f3159ad433c67bccab8a0bcd8e935f8a7196ad83ca4498a7598438c749acc1214b926c759a9d92485312333518e2244489363cbebb0d5ac7c2bc48863d0d0d56a645994b1729f194b86795b55063cb5270d484a5844b2c9ba4d23315a87b14e930ce6394e25d2f49acd9224222d92b304da46aa131aecd66e252436f35514ec963a4c9882d61ab7d754f9bbcd7f0b)
(packet 8 7 14 0x244a7a27210aa94db5c65ff1f053ab40da63a9d66c983ca44b59219296c1e5231c63966b10d717e6d59b06322fcd74dc5d69f1918214ebf12f49add92911394992992abac798c2c3cd429698e4dcbf24a5bd579bbcc9b8a1a7c8e4203e9a4ab96d66b710730536af0916590757ad42d4d62320d23790a2d66971315f89309327d72b514b989315a92390b2566a70972d65a2d63222cab8abbcd16b516aaba5e42cf9e88c96ab3192306320a759d66422b2324c218e61aface8385027e87a0a5d922cc5056667c866ef38f85094b6095d52e7ec922e2fc32566b531e96565810c952d766f312ae2bab2ae6f30b95a88b25d925bd3f57ace97211665f8b1cbd574b83254b312c56a26293262262b59ca42b3a7c66170d)))
(br 147
(br 89
(br 128
(br 125
(packet 8 8 11 0xa7b1ce4538a70ae6db189e8cea711d2b9269d2dda4ac8ff2dd140f2692b82ba042b961539ec308e23c9129308f204af632d80a19fce4aeff25e46672a75a82b4da870a1a595c564da524b3df67215c7ca1c36bfec3190b0a249d093c1a8f69ccc768a8b0b4a264a2c220ce61a145acc948fac647ec3410d249844afa53ad6c7393691f4f43c8bed86730da49632c20ae5b3d9e42cf9945d1419693458f3b1da63a7f)
(packet 8 8 12 0xff3d482c742f73f8fd0441ed24853907949a97698282da96af64c9419c87142579b86715cb61ac8e96cfe2e4f95052e282932828b9f88b0814f87d4996c6488149a5c16cff4b57ad413e7f57843c144668ab4d051628f17117a3a2c41e4a28e7b4588157c142948fad34157ad6960895ead4adc5c21c933688157917b4d052ecb1129c93d2aa9e96caace62e47409f36d6e0b390fe20a9d192af2d8538c94bd8c27ca664abd6a3fc53b3c538ff3f8579087f2d83fc8ac9479ed176114e5cca4a3aa73f8ad0f21936153dbc18d4f7357867dcc4b82848e7b3f9e4678b4b24f68f45d0ebb23))
(packet 7 7 12 0x91c8491c650715d459612c37392925908438f6fb0a93d8872aaa736a2e3211208936d848edd5f7191621ea977984bbcd5f218f853853d84a1aad749f96949d0653052424b8a194856a2c3f916a158854a8633ca794d76460239ed1627e7b11e14e8b3dc658eb17dc343d45056b1f82841ec68d20e2f70db0b2486a8329919450c1a4b248cc7df6f9))
(packet 8 8 12 0x7c9178098c7c85a54e7b8098f23080da5163e414f690569b732476e76145c057e930f9839212432915f1f1259087ca2ca090750d54f594b1e0a1ec5aa5c8ea2c25e0a494f649482c7516af24a2e64625c24e3a8b5ab3e02f324614ab58c923247051f622cfb91c668e4849713a1634ba4e33058f825d2648ebb0d10779886a435b498a58931473dc8d1761aea8305948fb0a67da5c3ed621b52e25efbad8829b42fa6d7dd6e8659c5cc1507798073694853eb913e23d42b191a2c8385abcc2c5f65a98e4624c3cdf6a541c0ff3f99cc62c479ad4af2345848e825a5f60d64b23a575abcca0a4d2f6309741de6484b115d41147b49479cc5c52a72a084e6b68b1fdfeb591abe02cb))
(br 99
(packet 8 7 13 0x23ecb15e91815e9fb5e4a7b7993f22c29d1723599232af2b25691848d673f50d244fe56f5948a595e2d446506f913a97b1b2e3f051165b8cfa182a5071f246106b348d2945ac5964fc9fa464fc22cf62ce0b5f52cb0c8e8eb124626456ad552cf79c3429d525891967891ca45088b918831928b59ac496b3e1a19e16d36671ea67bcdf3132624b496a663225c4bac4509575a8970755fdbc25ccfaed6d3f4ccb48989925c5f925649ede6615674b868f30f9578934c93449a9c59d7415b4b798a959c960b0b)
(br 87
(packet 8 8 11 0x24d0b29a85ab4658c917e64d2e26056aceaec907126517abcb6173d22632e3e5e54527f4d07ba584990779b1d5e17192461434927f257985067ef30a7568b0d7693239482d6c6a0b2c35d663e458ad52e032c9507479fbce3e2874f2ae50e9eb9117b193f59c64598c126c9617050498b32ba97828a4a0c6bd067f1f798f356ca5a3f3f898284f6a1acc2c35d658a3ac6d71af4179ac6463cc0eab379d2c2535dab9578cd6cb2913b0cfe170d058d62b741892d8c7c897aba7f054995752ca1a2f235988bacc3e68a0ff52a864a3e497828b791d8c4388cd5e2e14b470f95aa0dfe07ba3d846bd3c59e9b1791d2d9614785d2cab846d85fe95c14a3c8c1433f13f1feb3509a60a2573f116a5a947facd93252462ccc97f92305759bfc5160a3264b3f0a13f8a57fd2e8e52d236b885d2c9f9f305abad5e701)
(packet 7 8 11 0x21b2916e35cb725f634185c992b721a69026d665e22d6e53a0d670b23e48c9d1736380b2ca48ff5760227ab32bb018693d0bccf6ae1922654ac1b3d7616f320233c8fad41336548e1a35e3f4179882ace16086ca69e46626b320241486ca42beff92c05662470d67bcc2fe2652c24d6f0559c2d173f)))))
(br 99
(br 144
(br 133
(packet 8 8 13 0x2ae0a949b5e8655e56d115250ede316af254fc2d5321fe4993a9917355aa4b99ce4af90c919331ae96f12e55d295296798d75321235911b54cc56b0d0754d8b726e2614f61524c9c95660c58987d274c598d7497a2616a8b0f6af798990eaa1157b7abd67257c84d96f130ad5a83f649733dbccb0855daf79c195715789c96de2d428e7f57c9492d36e6b386d2c2b65a28e2a54b652cb4d2ca1264d9693c5587d295322cc3ccb62ce966114b2eaa55e9d929752af5912655d6625cadabc4ca95e6a786c6425d3632c2bd1a3058ab7558579ecae95715eb51567992832daf5d4bd8d261732597f5d15f254fcb392f25e996b95f4b5989708bb1865c96b30ad59d26961824b296a707786d752ed71635f829ee719a5aae147a6c36ba142f92fc2cee74b92abde705)
(br 134
(br 148
(packet 7 8 10 0x14152c2c4f6aec9ca08aec164f5b296096ab6b757ae877a0bcc3056e22e5a2d618a3eadc5fbcd8385a5c4c3e9561567b5383bac43f94e889edae5bc1eec34f196538b3a4e599ec45b2ec35da384597f6f27e7733cae854abc578f6bfb7a9de723)
(packet 8 8 14 0x29441556b314a4183ca0d1959bfc58ee626205f82d867e612ea29c995490aae9debe4c4aeae677a5bcc598a10b625a0c64acde7131e6658ab106f353a9e5bc6596e15e993d877489e4324f63cd16a5aec8c2b3053fd324fd2d898cb5bc31917639184cacc41532ff44c2a456a94f622d962ba79182a707b41a655723a3b142a6262945aaa45e54a8dcdc2cdfe20c5291baca5d4f1979856a942655256aac8da6c20d664581def28b52bce46cf15a28293538a0ab4d708752b245ac456627eaec6c2de7e7fd2e2614a9b16b191054cb142b48da4d4a23224aa12655a7959ac5971f))
(br 130
(packet 8 9 12 0x98a4e2bd8a1fc275aea7c9d1c51d8ab718a2bcfe4a53f538a3a2d6eb32620f28b49821ec68324b27598418eeab07d68abe460f957932a91f2106ff5983da2c55b5e4679015ab33eac4f254d6d8a4ac35d2b62852d5f61a79a32394852dae35c55c9caf0ff93a755ab3049b5d2e2b46ba4df24642c49d4c8ff5aab567638fb2c9292557893acca4c8eba2d55d1661ea790c2833dc953a12759b2c48853b5cf72356860b447cbd4609612748ea4c68b5e7f2b246b791d9fd2652f3)
(packet 7 7 10 0xb34fe4a3cc3088345acd5a8f8528a192bcd9f19166a3929252a5aae82152c5169296cf68ca65a53c29e8330ab43cd0613af353b3e33130ad064d36831f8d8c5658536371f09cc6d56c51571914e62c8c7a85aa6c559ff1b8f9472ad8a26459ad59f4b89be48992d2cd9652c57c2cd9345a0e163e28a2fe4ac526e15a4dd2c56b2e4b1f7c889d1c3c9f34112965cddeb11))))
(br 133
(packet 8 9 10 0x97accdc9b8a78cd5c2969621c43a965e12f6326e8cd5cd68b1072ba97b197f20e7cd5e86097accdc3e6ba25d4b2fb98ab1734bcbc9f84bc449792f4bbe56abf12e14af35a8ff12f2f9cc654e9314b7a982052d36e72f55e323044c69652896dc6aaf9097d55fe52eaf115a8bfa6e9cd641e6f99baaf4b9282c65f734c49798227f5398bd41938fa5aae5ccabd64296e74b9b9573021e65760dce5ef9064d26e69faae1eaa9539311934b2ae5f8cadce5f555ac46bab3)
(packet 8 9 13 0x79c64ac8a7c6626f91260bf49b465a0ab162b3a7da496c1e262b424d4b798b313af32ae935f854d5417e932b4af572ba636734f55c4df244cd14e6232927255464d745568289e168a19319139988aace44bebac9598aecc5a3110d1368539b673137a8d14d42fe9759a96ff092ad68221c438875aa6e96173aad741dc2bdae960aca4edb25a0ce557137c844c97a829316aad2962d54b2832f59b25f225e15ab3a5ad45594b163552e62e73f55b5d6b4188d74141acaad260b549d04b596f4b2825ce7e2d74b2b2316e6536d7417caae2621c21cea057a4d6a757c83abe4fb412820b1aac45af190a758821e5e7d156f56088744c43d656ac959ce61b1f)))
(br 89
(br 128
(br 174
(packet 7 8 11 0x4c5eb572be496df2309b92cdc35a460972ed5e6e2876f7ac849196a0b5a4c35ae21c6babc111aac5d0a7f10e17a875a90b8ba5d3629c4592e1b436d5cfe1b443dad4ec97ad2c8895724e65eaf4b648564f36f9188717a971160b2b50c6975ed24358f61ed92af9bcf42be6e48c2bcf337359378582be6e5745c24e8b3da1cfebf)
(packet 8 7 10 0x32425f554bbfc9cc34273557a8555ea9d28b4d8ca9c908439ad6a16d4e1fe4f56b6f07b2dcb62c488a1d56a74589ea3e6117e27cbd9b8ab0bd55a1c2be7a63a5ad4ff6b137a289096fb4c8d37a68abd2c52e73970b4bd696a7aa957292556e345091d3692ab923292292633eb254f699ec5c7f81ee474b136acce45667229c4394ec9a5a2c7a0c98fd6415f692ccf445cfe6b845df369578f90f957d15934b308ff05ba6e4226d56c927b2322e1fd0713e4aa9c8764d2c4394bb7afce725))
(packet 8 8 12 0xc94b4ff072623cc3249e7d1ae99908f36282ae825a9933112e91c854f0d15d3e98a2e44bb5c574fa57b254e1179198a7f29e0fb4564a9deb1109abcdf32913116b53c65fe24eff7c8c93e48c89e921b5d7592a7145227557fad62216a2e5af11043a256a27a29e97110ab1ae873ed04fec9156648a5b24fe21c44d9225c4ba1dae895ace46492e628a5b5d4f2186c7c978978c8f553d17a594b0af4f52f572627ccdde610eb53d48c94f88cdc4664294a5dae4942be4b2d25a9ea9e4f457d2ebb11052c7e7f25dae14e7b57c344c9162869ed5d2e13fa5a9c29e7e8b36845d56793fbd5930b))
(br 85
(packet 8 9 13 0x4b496a4457b243254e29e3e21e16f5216227395394b47c9e8a4cf4e6a764c3416453d16321acb781129b5aa5cd663123ae923b79ce7a4dc8c9cc25e6e18a8526ede1cd4e2df4f16b3735c8e430112d488a1c85137c84e5234c9fc8fa2647e7ab9868b91273593d8c9cc524a48b93cd767a12e9b5893d29b1790c8e02cf048c34c521a8b927214494da9135c044a572678c9858429dc1b57248a9e468b2992155c7cca626122f922e324c58885cb3c2c749aea9e1b3d1f3290da294777c8c520e7f20e939ada206e0dd235509edceaa345227f8b91722e1f14a1dc9385d0e530915be964b0aca448552894a15363753927052b3eab17b19172bf7b1075bcae0b29d5393d6785353d8b964fe57d272631736da429aaed3e2f2191c04e6bf)
(br 77
(packet 8 7 11 0x4bc64a591911764d2c968f564a0297b1adc8f99e0cf29e1b11193295fc4c436424040d6d14363297ab886a144365e406422a4fea12024861a295a2979b867c3468c0409967c34133232bc050a2d4d14bcdc28349b7897d54486035fae88c9219ec345282ba552e3241ba94e701aba9d7e46468898d766e5752f0b0b9cde162e7494b8aba5c5052e3bc7c4654ecf9082bd6253b242bd6a850a0dbc324fb5da4a5e7b0d246464ab8a51933d3fcdc5ac8d0a04bab9ac5398caf0d614f2f24721bc9370cf9bc8468cf6bb494bc05aef3)
(packet 8 9 11 0x4047f942a724648e02af2162c4a78689b94f5d09ec84d629e46d180a5c538d725b5d0ff80b452ecf05095c3b9ad2e294678d1808cf42c68c04a6979b821b01afc8412c574b84061a3b39d5d4ebf0978584ba9c52d4f0b868af14e29b6f4f99212aaf2dd2c29b7952cdc294978d6a7a495e978089711952812f6bb2c664229c4857248692979ec345a8a526f0d50893c8c27b2342ad54e2941a54a2d50e531458c891cf6ba3fc4fa95a26b4bc059e8b)))))))))))
end OMA.W315FirstRed
open OMA.W315FirstRed
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro r h108 hp hmid ex0 ex1 ex2 ex3 h3 h15
  refine closed_to 119 (by decide) [106, 157] [120, 153] (by decide) (r_init := rr) (b_init := bb) ?_ ?_ closedNew r h108 hp hmid ?_ ?_ h3 h15
  · dsimp only [Bit]; decide +kernel
  · dsimp only [Bit]; decide +kernel
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl
    · exact ex0
    · exact ex3
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl
    · exact ex1
    · exact ex2

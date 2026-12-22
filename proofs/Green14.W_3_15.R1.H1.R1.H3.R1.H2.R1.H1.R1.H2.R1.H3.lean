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

def rr : Nat := 0x2000000000000000000008000800400000000000000000000000000
def bb : Nat := 0x22000000017ff000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem closedNew : ClosedState 218 (rr,bb) :=
(br 126
(br 148
(br 152
(br 145
(packet 7 6 12 0xa58d3a3c1417345256c727a31ccb3dd165faf81728b5fe0cbba233d17e93d36b63dcb391fc288dd6d9ac7a5d7434c44acd9a34ca38c511b2bb36b65f14745c9d97410acdbd450a5c2da42958e306c750d756231c1725745b2c3f94eb31662358eb788d3c5d68ea58c15394f17e55d1c9ea564f6ce3debb4b8881ef85af8c13decf4b031eeb4bafcae3e284a31528b12b54a7596c3)
(br 121
(packet 7 6 10 0x7729ea70a75c94f66acca7860a9e96c314a34d720af1b1472b8cd4cd6ca38c1a5c554246c53b4d26bf0a7ab8a3ae6b6575571f75b599871f24e49e6e49c5fd5e8e20c58a2c8e8b1a2b4c34d2757a78162a57da7417eb90eeb17db4eb630c5898628ea563dd696cb)
(packet 8 8 11 0xb7d3c29d46bf0bf39873172878a8227028710f75b5b4c32cc7958c78d8adcfc21d8f1b5193f1f63ed0f1b598539cc872ba2aeb99ecada611621c32cbe43d6d46fba3aac35d1615d88d3c6690e0a78ca1d478311f51dae361aea90c1a591fb58165728735f06a312629c8dc7ca5946b943acdf6b72be0a754cfc88d3eb2127a7a753f14fa3b4d7e196a311153cfc51cfe5394f51b045489e919c2d7e3e5145d6325fda6229d043dde22106a965bde960baa86976909d398cd49d5c0a19fa4ebb8514dab88b658b4c4466a0b57a7dac4e8a94987b19abc9cc5489eaa60a1a74d66a4eae0d339d5c5b9834b8fd7e56c3)))
(br 128
(br 147
(packet 7 6 9 0x2a6ab1465ad478c953b38c19eb0c21eb6819731975b498318b35e996a38b879122a32cca78a353e8e9eb0586fb2964355d16959eeb4b9e85755e18ac33fb2e9e1565d5971709132d3dba85dd961ed673d17b22d574757d76b723)
(br 162
(packet 8 8 13 0x11709744bec54d6e2cccb8ba0610ea7c5c2c97e2fce616f73a785943d1df6a305714e897d92b256a75595353ca7c6cabcae2ed3047d4656ca759c6c95c0d6e56c59b4c5194b59b2e2ecd22e56c29ea33eadc69967178d92b2d69596ba3a2e06af1962323360ecba38f70c74ac7c8c86387be06e67323303529834705f9cd4a60d3df628452a8c538b350922294f739a74a3b045993d0574ac66eb03a5953206bf12a5296b5396b07b4aa4d42cd2ee2ae31eef755291f60d2e56c3)
(packet 8 8 11 0x4fc22e7f0327e8b8cd5053da9c6c919194f6360f7a9bec9ba36183377daddae3ed390a519b07658d318ea5206c17dd1c2be8e8f9470deab147aeb2e7b230a330519b9d2d87592a615f738b89ed34cd919571268d8f6cd6988dadc519a7171a61162847d3dd755e5759b2365824d46b7043c5caee0d460cb51c5c51adee6b97d8cd15f5d07f20e8e146a539aba9cbec29c3d926a166cac7ba4614223495a84c33560d2d874f)))
(br 140
(br 88
(packet 7 6 11 0x236a70b8acd0d9e96916757a692b1671b142284898bb2d9b4f17a22e796980fab38d8a754adc698d365c5d9a11ef3257031176996b11f3dd6de6a719a30b157992b819f55f4529e5a66e23f45506b651ca3d06067dc7451e8232ca312632d47477d8a0bec3eee6a5acc22c7db1d4a57b2de727)
(packet 8 7 12 0x51435e063357ac10b76b99b410a32dc5bb0460c9d1d7dc7cb28819f5270b35085916652a0c8725552c38887d87da8d6ed71455087ca85465647d8fba3d3d2ac360a740cd55e9e5ae8ac395835d46b78d8a5c5ca38d32a6228705eace2f270c12dd46d70b32e73f8889fd7c27e7bb3d1ca2d2d421330d21a9560b0df6167b5ab6af1863ee4e12f4522c4bc6d5ec112747682a179a9c46d6606d3eabd9249e7a2cca5186336ae9917e6693f86b2446ede46e7aa9308a507d57afc6b8bdbed863eeb2a903eeb63eea745428a51f6a32bcf246c8fd6552b9888a7946b91e71d20695b0c4ad86cd23a14695103ab95fad8fba9e068a334a98d39f9f36da0dd54293))
(br 134
(packet 7 7 11 0x504c30eefb061904619c54a838fb33448ea6a5b0f0252d0718615e7d14b539b59240c91b0d1b815c869b25635928e51eba0c19ed1d8618265d2c32e8f5b0ab30d82048c5d96c958cf64627a0b165cf6b71716260828d26cbadd1df7271695054b918af55c6386d598a12655ecd07f60d2de612d5ca832315eab843b1586f34589a9351673950dc4305ae152a13058765079a94b760cb5f74f)
(br 158
(br 92
(packet 8 7 13 0x11f1730c2a58632d2ec50f98fa9caf8a9cad864acd71ae2371f40e7e973e6ba46c8db2e9e931e634d1231428d8a898b849b0e0e11f61bdc57a9e478108bc6eee45eb629cc3ac94b48c9323691a9c2dac58d8b315eab91c5c918aec8e96c3a287b2962a596c514e498a93258b1ba7c4434cab296c37b845d3d8a18b1730cbe137458b322e2e61a5428cb38b986a93cb041927dae841ee2452568d88a3cd235783c92369b146592b5ccbbd6e46af45d7488859b4c45658d34385a4a3adc8d5f17a2857bcc5995f2315e65c5e4e34c7987987b91abd967d14634d16246af09345b4d96c51e649879888d365ace9eb1)
(packet 8 7 13 0xaf5fbcca5b2c52895c7ccbc2b0c56c79d5c49b2e9e48e4f4105763eaf6189cb5c9584ec8d06c32cc446b92b6186b94f61cb5f61ae5d53857d4cd330c8fbedeec111729d1e215033e92332e0a2062acb391afc2ad5ecb93ac4838f907f659f6a9a086591721df6a988923192f32468d821592b1aea2c64a9c2a459b24be30429596b13cc5c3eca96481c54ac948b0e8a1f691061aa54b11304153175181265954a945bb05f74f6b8578af32d4b2324648d529112359855b2d4624628f2379b2d5eb11562acb338b064ec515232ca358849b142eaa358b2d2229c1e757166cb7cd048fb0446c3e8a949ded665054f1f596b16692b193530a0cad598194f7d849d0449beea6b70a9a99f629f1b3ee225051165c5dae89))
(br 98
(packet 8 7 12 0xa98bf91abc6096245d2320624f06b1578c952d872b17e5056b0c0d9d12fb9bc741a64155ec39582cd72f310591c1c17e9361cad161868dd2c4aee215f2b88a830520e0919bc9345b4d7228b2357ac5962fc9745428d6ed7166c316b0aedcda73918347b38c1a5ae5f74f22e8fa0e186659664b51129bee9e46c7dd148ba3e51e9f675193f222fb182324c1958c91223e5432b61d151d5f89fa6ea15049b861cfcaed0656d724648d96282cb282c395d3e0b6d)
(packet 8 8 12 0x1a72b3ec7d9fc838f3578f98fa9c12efba78d71ef3919a7dd165646c7d9949ca8b2b8fa4c54e6e2ba226471fa2e04918bf043b0ce74f7d8a99ccd395881cdc34cab7da46f73f8d330c6995761c5434e56fb538fb35c8d9dc6bcdc6686195e8b2b13f7ba5646c165f6a3256c3272f3c8d3d26a128e257396b849a8d37061bddf739a78c924c44c7e8b112461f6a32ac2234f7db0dee1674f448acc7c24705acd1c47cba4ad1f50d154ec1)))))))
(br 128
(br 145
(br 152
(packet 8 8 13 0x56c9f19ac72b6b711b2d54144851a9d7217ab98894b8f8668b1b36828918a60a65eab323e53cf647d9a236a7272305134d13ebd28e5769eb190a3dce6997ab4ca0911265415284f436a9f0b5d14688ad5721a4698a5e0ca7c2d74698d34cd05eaab14dad828562892e4af8897aa2e9e14aab15d66af4ae828e9f36b357b69a08cd0cdae8a52be5eb36b289156b95ab2c275565e8ab6094b1973d0f77aa867223f4d15d88a3eab10769af57214619d7f4b14e275ee52d464ac2858251d2cc2f50f728e9695c7d32c3)
(br 156
(packet 7 7 11 0x19650512b30a365853aac1be8ecb9e8af28cf711a3cb0e9d68b0c68a7a15db7973a3b2e86122ab2e62cd5f5dadc9c51839a64b929c3dabda629a8b16e25cff41296a7598af17acd0d15ea8d9614ed30ee1a33d579e44b96ea30e6172af5bbdd562ac47eceaf15e6715e336beb7296958af22a9c14e9da5bdd86f5)
(br 160
(packet 8 7 11 0x14640d92cb2ea28e2f4b09a9fcd119622d4ac95588aabc59c0d33592065a93d26546324bd20699ac86191759a2c25686ab2d24d556cb528819566582ad976351d65224f4a3b16a1aacb19755668ecb57c9ca78b165859b2eb215b59af459a57030da13e6d5eb2c58c6d57596196835ed65122cd4d40d92cd0972075d5885755eb1558b10fe57562a30d158aac20c1f596af0ab57b45633db48b30f2b11a6bd0922ccf2ab1962dd562f5a6334b7106b39eda5122f75d123892ba50e962575d58d4b55cd53230c56e0e1a36942afc65956b12ea818b116285ae9e45985750aab7bb4caeb3592f5)
(packet 8 8 13 0x14f179a7cac2854e2fca7488a69fc20ebd3fc0d7253d551965794f5f83fb2ece2a72b7bd7408ba9eab635186d53cb30fe7b8a13243d53b0d834b7a8b314ec30f561d0c6383f94ebd61d3c30c1736fa798679a689d2d44eb0d7acb27e65a864fc7ad0eba29caaafd070952c492325822ab4b2875d3cbd6f2abaccd41575d7a857c5c6884a90aaf8be054f5c80fab157d741f5a2f5172668162cbb9d1c30d934f57857a144187d57ac42ae8ed17ac5c59ac64369e304af0c168bd557650b97aa2e1ead332e9f4db48b328ec329f5b04cd7453b355e29ea76995d59c6cca9355a69e4d56915e574b566d7cc630f630f2d11870d04fd3ede656c7672de11a2256acdc1d74eacb21a29da240d270cbb1b0cde20665b0c818a3abd9727c38af15ecb2ce2d457c9d96c316625ecef5aeaaeb33d))))
(br 139
(packet 7 7 12 0x32702f72f25e4bcce69f151739e93d8a8774f6b72734c14ea30b9a1d140fea334d7232ca31fd8628c30e720fea35cc56234f9a8a7cd49a8a3a0af459827d3aa31698ab0e8e11ec32bb2e4efb1a615f3da68b7c46831b13d7a8889cc41addf62d22bc55d5f4522a4bd3def436589eae4a28c164b3455e8a2aea71829f66bdda611eaf5a42be6a2e68b150c111e4b578cd19aa53986715e8f21a9d872b)
(packet 8 7 13 0xbd1170302fa8c4c5a6875cbec172bd22a49e06af658fb699033ec7daccd3a9a7c2731f0a310763a3cc5f60b13ed26225675f8d939087c1cc43ee633d54e56b711b3ec6993d68bd48db5c2fe0727a993149cd314393c0c16f1f518c712a89036d8f0a5fae662fba39351f63ecd11f669d6e731f1a6ad95b6887353cac58982256f59c96d2575d18e575ee5887d8d73eca2c74ada4698f58d91f1aec77dd65122cc2cd0eb50b195b4d7331afaac3ec50d4b8ace63e28cb38b3aa8c1a7c0e4e1ef4307bdde9621c55ce45d50e5fae68e8fbee6222b4f505312aea9cf4bbd2e56c3)))
(br 123
(br 136
(packet 8 7 13 0x82dbe9f3128ec328a2c4977ac5cd315f988bfad8a3cf49ca62152830b796d6f179e898d9e874b6187a987392c6578a97a83da965361cf4ada962dd4e638b752ca58a99ead416f5b4f54a575eb41b18c752d873155c8c56d535b8aed6d414f44fabf43918a785de475b17f5362cf5438b858ce731287176593715ba98c591cf456d0e32ec62b76391cc5571b29e6088ba9f398a855c74a7ce423a89adcb4a28b908bd3d52a59691709f53ccb159cdb58a1cc4f92d5ba8cd725a2a7458fb0da2237530315533f9683056f538fb0e7a0b9a5a1c45463aa469ae42a4b1a9ea1159a7ae62ac34381b4b4c75129ed8d5747126087ada8c65a7f635583391b43a8c14d0e10a54a94a5e4d07635bd7e62fb)
(br 124
(packet 8 8 13 0x145147b89122e25c4c37950cb42e32b045d437195d15418a869caccb11795861c4e46a19cb149b8bd2a6afcd42f64739899174ac2de5ab9658a39fc54e6b130b72f51f1162de5b4fd0e972361b448b896afd8669830ed7398992d0ab89cd6370d1530b7d4e96ab8987b34c3ea96c3113a0aae462831328255e2ed395851a8e8bd0d2b65cf429652e9b578991b32c32ca38d85353d5b9145c96f1f89aac4f686504a12971f89b0ebe146534dec318713a3855d0469956b913daf93d55b0c2dc4156ec3a5c7e4731)
(packet 8 8 12 0x29e9e9ea3ed3d196f5b4cd43d6572d055aa626152ab9b9eb1d0912a56d9682a6272d9e8a7296c32ba4ae6aab7ac8c958a1bd41f7159ab0e2e31cbd46c898b7d0e96c391b4454e563149f8f52c69a18a89112f555c4e3a172d325e2e11f2b0a72a5eac325644c2db4189cad8a9e941152a17aaae46051d3d72cb286c317a2f44ebd44ed15872368ce430e869593753c30c15369c2aaec696d1c30c2bf8b47ebaab9fa8f13196a7c6e3a34ca3956c30a3d7d86d101734db1cada66140dea7689ed862971330c9e8b795ae5571f1564ada629cab618a1afc0a73dd7e96c368bd64731)))
(br 143
(br 136
(packet 8 7 13 0xa59473110eabafc6ca3b4ca59a64142574b988959ed8d5652cd308f69aaebb231318d93d044c653d16331b1841cc646b765846c8d92bafd8d133d23a46ed719069d7e56112aed7e3628f631467391cc556b50a5d7d6e039cc5ea5155f5f17f5795b7a93f6bd4c3b844d8c4aabd6f23558890ab44aa44b8afa2556a309d5594627315a1831d56b107b47863aaf0b4591abd96d123244851563a39450b7a5cf6bf19043d2ebe2c663a1e8f5909316ea334e8e093339a7472dc5196687afae6622735f185ac8698c755ac66b53159b19159a8b6c5672185acd8e63478ebec49d3da18a3a9ccb13f538b79e9970505487fc7cf59632c4ea56ce63860c14b3d2d4eab9188ab449f8b6c568f39159b5959a3815287a3a742e3474ec6697311465388f29d564548ad1c8ad2c315535343cf5f615555eee21cd7a9cf4a9d2e56c3)
(br 124
(packet 8 7 12 0x44c9ca7b7122648e7b311566bdac4c5395b89caded68d8aec6c9cc8d664c455e631b7991313d89b0556a7226226629585ca32c10599471b44ebe13b4b91cc55625628c58d6e58e46cd44cc596b50c704e6b644ade267b16f1b5192735c16b5dbc8a9d2e7a4fc91d2e6207d63c8e7313558a365b44539395193114751ce5a22e4d11462eb539e85bcf6469d1316884eb5d5307b54947479e8b716f3d9196e962d69d0aca1ec657d538995348e973d24e519594c44e9434f84fa7547354e626159a1a9e46d1558b91315492357cf4b735d9654cb8d8c6889d14da9c9ee2534b1c8c4f53b5f989ce56c3)
(br 140
(packet 7 6 10 0x8798d6d6b16b65ad498828d4a36ace4efb030663639396b146fb53b0c2bd5615998ae5f62d6ab1a258d0efb07b146c17da9d86172b12c73d015331b1ae4cf832bd97472724e4d1146c3658c33445ae72b15584e95eab28a3466f591a225d56a32625366e9cac5e656cad84ed9ea65368f2d163a3cc4a6879d6c285874db3ce5f71d)
(br 152
(packet 8 7 11 0xb5a8d6e52c2d50f4755987130a961cac14f477d850a24f519afb598a91527da7d86f309ec4ef218f4b14b63cac5353da594b0cdc3d8e56a761c8cb586baad6a2cc53566f37d857e97130cbb18aed5e36f304a935662ceaeaccc3a58c365c8e7a18ac30699cd875f1962ada629d872395ae452d862dca5b0cb58c72b6b5a8e8eab898619595d56351d1c4fd6e4e4fb6184e53b4727e5b55c4e3a28c9ed8c28ca9b1bec28e8e2a45750f3f27c4753b3955dac4e92daca0a58b2de612d39aac55b1c51828cbf7915251d8cb15cb2c4ac59ca1bcd2d4e31c8995958d56574eb0e46d1)
(packet 7 8 11 0x112c52b6a689aa8556f51599f8d3057ae6e33fa38f5314578d35398ab915e66a8486a7ab1a6bcc2ad4e66844bd414ef561c4d420af53cf563230b5a1d8651cc30cbb59870327ef31f6798ab3ce7f590b7ad93f0bd5bd6cf65acaecfc5acbcd1d475b55c4e3a18e16f13a5a8c2b65351889898a1578898774aabd8eab0a34f431d56b15782c55f598eb2c5b8c5aac254c93db1d3a27f4b0f6ab53b0e46d1)))))
(br 138
(br 140
(packet 7 7 10 0x4f4a7d0455a835316b498b9a8587474dc5592615ec12e6b8a869b2b030d8357a58d32c64eb0c5fd5c6197219cb958b2e8e0af60d9cabcf415ec1b98fb9e85c9424cb0c45b2e63470c73e8bd285864f56757d064ef3)
(br 152
(packet 8 8 12 0x9cd1c618565834755a578f25610ab7a38a9142c116e54b446086f274f62a5272b61d5c287475cb2c4595616ea3132fb5e8bad1c4e68f436581a7692ae8e51e86cb055cfc2255682861d756a8b89d5d731d01f6b366a257a1a6891f6538a714667a3afc53d35598c15fd5c8e8cd14f66a4e6a2c4698cebfa3b2d72f304996314e87a5bec1ec24d46d731c9f8b5458b9518d163d0df64d54b2c656abaf9052dab4a742acaf6334c2d5122dd465f8a926a54a254a5b5751a6c29855ad6572fba384ed0c4986bd3c3f87f0da93a7a1ed6284d12ac2f6b2bf142106d15485d4ff63297595ca1e8efb10e284a7b5cad8711)
(br 136
(packet 7 7 14 0x514438ab14e8bc8d473911d918615434f9c8a792ba5ce6dac5179273479a8d70a2d8d471d40e6e27461d8c2be9ecb196504574cbbccd46b98e58ce55661c752714556d5e2c49c93958abd9651c5be96a761c8e8614f4f1873995b44ae9f62075f10324c54aaebf639588d0bbac5a2cb0ab3c882ac55e4154e2ac57a8705688579c43cace2e296b30fe62a2ecba7ae46894e29e0a574275974f8bb0e473d)
(packet 8 8 14 0x5785a6874765c9c49f1215e99b4c8c7d8af29c32d56891f7179a91d1973d0890af63aaeb630caf53c4e4779057d1686958a32d33d0bdad8a72f5862744ede45baf4b2ada31eb6af55c4e4607d65abc7d947818b6d1d96a324629f795b851e076b2e21fef3532da51d175761851abca3c0c50af35755c4e3b390ab51d3530253e6b0d28230e8f3d0334af59d06aef39389ca82c517251ca761b444e541628b2d2c276ca14e29d7b4117b39ada8c28d3a29d7a56d5eab68c4c32eb256ccb0bd89a9f43a0c346888b858eea8966d05973d918bf0c32273905fb0d53297170c35f95389de54345b8b14b8cf456d5e2f4af8993527a414bf26a4168aa157a9d8665b4656f9))))
(br 98
(br 163
(br 152
(packet 7 7 10 0x1ea28d7ef313f4187cafd46c309910ea114620ef989aa58614aa90b17ab1de644c2e5133969a2c153571721a6b9abc1626162f51a2c31722feaf130bf30da32d7989d1676193d28d732d162f51722a6822c5a258c51d2d871191aac3e506699231e69134d161cc6114aa93e68228d86cb)
(packet 8 7 13 0x1a234457dc64f3d10e48d863d4c37992d44cb38bc9e4a98ec8d5623a61cb5f622c8ba9448e26197239eb0c899e63cc58b2c548b120f6744e3aab91abc44e3ad364857952c3196a549df3410a37d94a283439389ea943455630d97030954f55232c306aaa35cbee5a106cb0c1d9e8216fbcd9e5b430c9618d32dca5b0d162c50352c5b62ea0aa596515573d91c4432e3a8283cd16d189830e22cb9e88288b0af3d5063d516d189c8cda1951d44c49917919170cab951b2c8ea961e6a30fa8b2067aaae263d622c71ea44e46d3448cb196af079b4517130af8993d61c9df339))
(br 173
(br 136
(packet 7 6 10 0x4dcd7256688d77da1c1f71db38856bd7c0539cd47318da561271b3eea6b71961cd4617e2c55ed125615cb1a9ecf4155c8c41496a8c64bd682307411f72d49ca0a8723a28a2a827dcb52b2ee5de8a04bb2edf8919375a7c8e7b17)
(packet 8 7 13 0xd1918cb49ee33d0f316f1b11b5bcb44b8991e4a98ec8d462270548c1e63a518d73d52e891ae3d6469923a6baa556089b4deb231e62a4f21a2855f879aa6272d0af549ea1eaab919235f855aa6271d64852c8c2a627057cd048e86896595be47a91368c76a61137ccac28cb389c756e226c91571d798a68d327aaf58d742be262c45bc4d934108b518f50a363abd56d191ce429e2646d4a226d18e8a32af130f98d87ca16275f5b8cb0c11ea3e6af1b53d3421c51afc2a65ac789d04a78112f5b5aada31d798b9282cb054d054a32ca32dd7228da32d2822cc5ba2e9e28c45946bf68bd64731))
(packet 8 7 11 0x7aa256ec10abb7c8c32cae95ef59191b3ccb7854b2e9f2396b2482832d72b38b92348913246a7a26d30a791abd6215653c8da339061cac95cb461b2ebe24c183575cd3541798c329e53f1232e832d29e21a2970d4cd06c602ab05334168bd647312624c5a61e727262a0941a9cad263cc53c8c89a46ab03458727218d19ccad5e1af410936183fa2e473165be452c9395868d0c5392658cf51a73155caebe3442ac61a1d26fb46c549f32ba99531770a36bdbea71b2a65ddeb2b8b8cb15661adc519556268a32e9f1723616d8baa59630c5bd8d5615ecb196b70d15baaf065714f4b85dd45a98b3a7c6c2ce9e1229d61d2e2e7f0a3a594baf94b192579d4abb1a9e4711)))
(br 158
(br 83
(packet 8 7 12 0x52e0b1310561cac4c4f989d1c8d91b69c5c46da6f325649d3179d8c959130c395d7e6244df224f19236d3798f324f411e695be449de719b2a4c798f3918344f6b1c8eb645c2fdf24e447be5a2c3958a7c5d2346636af1ae44a4634cb4abc2bd1655d8c3069657d6395cd5920af68c8e721579ac6c11a35518aada495d342aed2bcd64418cd69a4e1872b2ad334160c8e62f50a58870c1b1b0e8f317da3656cadd042a4c16b8b94e5a75f9582a5ea57d72b328a2beb33dabc82b0ca58d32beb32bcea23c9555d8e4711)
(packet 8 10 12 0x55ccb1662ae46f50f58b841d82f5196af91c3428cfa12755c8d5e15f237ab4432d122cc49b4c15d163ccaec8cfaaf5c917172132792ac55b2423d575b57c8da33914f9b89315ecb938a7b2c52857b2de7278bc6451da6236d30a0c6da693799412fc5f96616699a09350f32cd3341b18b768c8dea34c52a4ef315614741d555228ca7b4d732365cc48c8fb51d0e20632e475f15646e2ed35c8ab0b725c1565f8b9fe46b324603ed76465f8b8930b1c8eaa8354b2dea28f19065ddd5b8bc6c65cac51996159156b9aea2c2b6cbbbc5c4b82a597773db468a1a28bb2cab7ac8d5f11))
(packet 8 8 12 0x2bc8199735057bd43d5576591c3491a2624681abe3a14391abeaa1571d091c0e3aaf7ab448ea7e91891c76f2475271598ec8eaa2bc8b14a5154191b2deb11031cfa2ad5f139193f01ed57595787d89c8f0a49e1b3905cda456ca1bc9037dd36265cc8ea8c65ae70344c7d945b9853b06aa294aad2d96f3938a2c0c6982557ec1086afd834d0bf60d05eaf39bc6463863aae261120a955d6ca0d2e32f51563d443632c1a5afde61e6c71832868b16f638ec45f61f6b927208983a3aab89d5cb18b921df71169829e9cb4c5496e28d57638ebec9ca9e12c54aacc2a4ec60b9bac164f431a2275560d352becc1927a5a2e32f32ea22c52ad70a06f3ba8c8b5c88b156b968c8d9731))))))))
(br 122
(br 123
(br 133
(packet 8 7 12 0x3352d0d74994e3352db8a440c7a1cfd262873f61a84a38a35e8113715b9873f1962b32361a665ad118648e56021e86b7b7a8c2850e13aa168821d136f3cb0e4ac1143ae92d6184cd0c5b94ec3668ab24c6b89365a944c8596ba736584aaba6561d0c45a4661ce55224ac3246a10c3649b430d520c34ca35460c936aa55913b71aece448d46aeab32d68923041c14bf9e82dc9b05a6a8c29ea7668b728cab16342a9ca60a12da1c50a8e860a72d810f6fa1da6977d14ea185b5bd8d06c360cc42f67a0c0af64743928b7344619062968336a1c15d8647aae62055d2d873d2862ae62146a910e54d0c4c5354389884f9aa0d574b92da5824dd31098a86bb2324615723448ab306b325a283057b535742acf28b15316f4f26a9c28d7ad113f53849a5c518bd9fd4e9e29f3f61c74bb94361830cf33d55c8e7311)
(br 145
(packet 8 7 12 0x344f7394849e86bd4ca629b5d17e15317a6cc49c9312f6ba4c62f3dad8452bc1169fb7afcd7a1c6c89889a8e8251c226a3ae850932bf2e6835b458c112c2ef392636347a7e56d329a53454a0e83a38831a339d9c4e94e3344ab0506b713a5489ce6c2a56f6fa1a2c59e7a1833d88862ece2a485afa9e620e7670ce689bc0ba6768d7c29cfeaf9c882ce4bbc446895d8fcc56e2bc9895f8b1311834d2bb2767a19ee96c3079039b4eb7079693d4d60215d9689e91423c77a6d7552c915261b06624f414b53b0c9ac1141ad821586c12691f4c70b458895d2b64b4c55cd14314314f222c735bc1eb7411722a4d35060f4790873092a3e8e060c7ca677182a3adc4c4e952318b9142632ba52eda8f3155e2b6a32821735b90a2e26b714e276022a41e50b0128321628a964b5c418a654d4b89b0e72ab)
(packet 8 8 12 0x4c42259a54931152d10a968d7e5a2a4b5a5e42b7202152b798b0cd30cda0897a7880d368617b01282c1047b067257423d833980aaea72b156ad8c32b74d050a1512ab9c841c7bb5b0cb58a983aac30d324f5564f60f472b73f9095328453d57310658a39c8adcc5574fafc86371d262a2827ab7afa96426989c873688d129ea70d1a1ce40bd68a86735351adc197634e6be10b5ba99162c75f139add4d4eab8dc444d45fcc488d4c09763a1921ab8a514a735591127a30f3da1c8423825a9d52142892fe87315ba8e364853118b4f4ac2749aa5c25e9a92b360212f458882e422cf2b1ae93d54da41bd35b4a5e4211b210b1ae861a66fa9d334af85188339df4b1146399bed223ebaa998d0d9717)))
(br 133
(br 102
(br 128
(packet 8 7 12 0x42946b717a5352b9c8b72c662cb0f99ca6247d31518b3153639534985ea85673911b7ccc6aa47c47e9a2636b5ed8c9890e2f45ea0d6ea311264ace7ea72622bc7c8bf36cc54614f4759c5cb5879a696b0a1578f34d9b812b69a6c8e7a4ac7c8a3a6c7c48d435508d4aeb248e0a15e59a5449a869a799c844a9c41a84539461469526b04566aa28ea74aed69d98b0c3045789560a9c5386f60a75864985193a830bd419194ab040a35b984c30b34e945068912ac926856b0c4190eb30b3ae8af0f6b3a6944f325)
(br 152
(packet 8 7 13 0x2c506cb16e142c14383e4b69d28e6753b0c132a77c8a73cd9232562930cb58843a74618bf5bdbd8229c49a246597e5f17ec37ca8c29f59061dacc2a14e8b35d4659469906596f63b5a0d620931266753a4445d7e0c338d8d1b53a64126674891b0935989346d4e650da419d55232c1d57ea317e8da9d320b7cd544c8a713a51acd822ccc105eaa4b14994b2374f59a9c2a59653d67170f965a652e061a76ab6b0d732ec6b11664c89958c9d538b1aa44c96b5499c516d69d61be41d4a75b92553d662dc42a9d86c14184e52624d6e9504494b4c99d86a70972b7179e81ed836936acd924d0a30a3499ed7e5649ac65660eea34c8990b73e6aaa311ba7acd4e56443c7cac8aacaecb3918e96d0c5388ca9cce24c113195399c29cde26632a325dad873f)
(packet 8 8 11 0x132930b9a1cfc9294f9facc2dc9fa9d2691029d8659cfd12a1029cea45518a70893cc956608744c94958a128e5b3f12a4482ba54fe7961b049691f9c88bcb6e24ac3c8798f8b34e89911f61cfd4f351660799cc7c4eacd872d60be449535599590c32bcd51212653e6b3f26a96859d3cc39fa746189916b619467e89b883e9d42b24d4fcfab70f62850e3a89ccd67eb303aa9cde06f33a9c16d2ab74191f2842854b41cfc509e50ec36095514f95850abc32c499e5ae839baeb4d22e0a7a6a4e560af3cd34b392d142cd4e2ce2e28c1f57a930ee65a642cd4e182d72ce4a83b4cd56319)))
(br 96
(br 156
(packet 8 8 13 0x2336b1a208763c7ed75b2464b6875353cb78abdbd4221eda26aa316babdbc4045ce44ca173013c9b69a55d3726f3f157b9a625c66f951ae5ce3e988872772ad113ab6c965b590c351850d46c32323da1d8e28c8cb1eda1669720c2856611f4755850b0d8e870b33d96d0eb6f0758c94379228af63a8c929453a8b330c92de461947b69d4246c388a26de795e91923e21ca38ca3c10ea353dac5ac7910620c7aa18f9735e4b5a9c226d251af632c3a6d2c959234b8c314361c8d255e9310a75596b5a5872ba69590bccae9b572a6acc965b050ab819466b96627e8b1bc91821c16568f6184fd2e264ab887a3a3e4ab32565665a5ec5999c16d06879f815f37b9aef590af2b8ab43d1cac87f1328b4a9475747b0cbe10e92acc25b691e65ed1e2cccf57a38a3c8e9aacb0cf33d)
(br 150
(packet 8 7 12 0x61d65370c3a3923a1de42bc61d8d0a48d533d28e27b4726e48d5359619d4618a99e8a51e77b143548b7976aec30b3d0eded1b48caaa443b46b29d189c8854e469a2a525ac8497234505197e5f28e878b8a961da492d653a30c9faccba8b7a6a6aa30ab18e59a1e4b5944c6491861dc455a468e156f30d7b4c8ca3c5eb6153670998290554dfc07b59d9ef26105ba26e212344dbc91aa6cea3a6823d12a3dbeb331)
(br 162
(packet 8 7 12 0x4c4989318c8a73dafc0a99ea2d6e9189712eafc0849686874788531cf2ab262274835088720e3253c4067ab917e4c4829064d5bdbcc2464bf06f63a9c2d7315bc5d2e49429d7a464dab754a8c4c5574783eac53f13f88c8c2a67f31a79570a69e6971911f318b8439e44e9b46485ec44a20f283b79844e8daa992acc4e94e26b114c4da48d190ea7941919284c924615f192866e510dab90519e447888c7d0ea19a8a198dbcc248d3527a91c442546d829933109d09541a269719428889e4989b40ce8350af45092a414da4c44fd0f1110f1941a7552c3)
(packet 8 8 12 0x2c60a39e6971f0f25e57b2388cf442845e334d1561bc8c9324b51a5c186c99ea16c60b18c844dac53912c351d3464cf697310b8a1ca5aad3a087b7984419130305bdbc57accc222607430c39588516e6b9b45eac66f19a688728c91d0d2b0d125644a1d3a174b1186895ec440fb4d3090307959af45d5886b90eb313255a140db4d428851215ca9a1c8b9128525c6471a21ca5b6d2d3b199a8c31ae5fcc5bec8c91cd440cc322e61d0e56079a1b4459d5640d874f918510c94a8f428c0e4b019e96b564595522a4a382d0c4b81628b41d650554d3c21d5211f2382d2c10eb34c94f2fb4b4194f2caa926b4bc48a3a0cb5d2c51943496977db7af4629464185f5534f5994b14fa581a47a294bf4354a771253cb1855c8ca7c5efb430ab09a64acd331b42cf66369))))
(br 99
(br 156
(packet 8 7 13 0x15d5342a711aea44a191f5394361be42bb6b8f9e650ca1d4d56d10519d58656da22cc68cb44489fa9d11156d1368ab112d18ea8c226569288968a1d525b44dcd17981e4bea12de2b65f46b4556a30a16181e6dac37c92b2ae022247d68a1d3b5914747ad61bd462bcac9e4a693a8f2024496b4ea1c2755e44c65862bd1f1e62bd476d688808f357ace4b4b1862449687557a3aa10ea8ecc59214e9330c59c960305)
(packet 8 7 11 0x58abc55a76d34392c4449868d0c36d2d4652cce30c649b461850a8ce71d9f82263aa356436d2e36187112c430d12874ecc4223439a843e0e62105b5959a1c0656445192332b2ba5494d14251d74e731538ab2b2b5a228ca84f90898882ae229513a6d98aa5860af88acc2f5424e95d64836a7455d2d533192d1451d2a51cea2451251c2a5134d14d548aca2543258c89d15ea12441530528e624fd475354350b0df256421d71a190a9d1462fc43aa53a51d5944cc5a32d))
(packet 7 7 10 0x27b2b29b251622744ea865b1909d5085092d1435d48c159225685156911435ba8c9298659a1c5b6b232e9a79808b752c4ed647b0b7a9a8e1569daca972368ce429b2558828d434d0b8d366f25968951222b5430517150c642deb25663a1873d35c9ea9623e3ccf68eab91b4672a9))))
(br 128
(br 102
(br 139
(packet 7 6 11 0x1f33117e6d0f998a9c9e925a09431126d15fadbe4de15f3d063ad95753cc636b3146a182191ea795b0c9889f23c5ba5e462bc1668937a5c4f428df3318d95f49c2c437df51331a186f17240a5c7c9721735529a7e4643ad82375b4f8ad2e52f232b81e51e5b0b74e95e73021da46947c8e8ecb)
(packet 8 8 13 0xa3b2c698cb95d0428c9cd4e36a728641c64abc5b94157c7c5ae6e2de3e930c6478c91ce3ea795b0c5898624e4e16e89929a60ce11273afa4c11ec153b4c638962851f31d2612c8fa966309c9cc10d129fa9abe8f53b0e570515b8d89f2b67b698aad0cac83c8c75f16244af6d33d16e27cb13faab31658b7236d313d15f98a7b758dacc35e7a9891b69d3d4e2bc2447f224a58d3659bca79caf42cd92ae889256bda56d217aa79cd368209c98d4f1b06f53a56d314e112a7368a39fc50a9cf65bc9cd7d3f8dacc1fe721e4574f3695896313e8397d12cb92827506479ec9c91ea71392731f52d4f2b0b70bd4ed1c27d7a7f44b2d8723))
(br 96
(br 145
(packet 8 7 13 0x45d4ba694f18625e9a995ecc42f702166b1b26633d0b340c2ccc3439289289d308ab4b89744af66224e4ba74599e4a7c1c2bca5458c3187052592b29b4f051be8f3173e83d2764a950aba7a4a06f59c5d03beaf42bd4640ca5d0d86224a1a7556d19eda4566aa50c4cd566a46c28dae938b34bd0efa2cc7cd9445eb6a5df429697215f35529e40d8617f4f3450355856e4f7d17d57c6e2f699ec8459a4e14d142993da8dae14f2b1461464d6f38b47d2d860c3a6a5455a4a099aaa9d86a6c148a1a229655d1d873d26a28f0336d34f339)
(packet 7 7 11 0x8f84450e8f538a72d68f847a1d4f392732755888b1c4a91e15e8f8ba9c4458e23c23e0a7b5398452e2234c5ae222844ea3e0b7514d2284ea3e0a3d53ce5872b0a7a28b79c8ac96f39a9869a9c51adc57e6227b4f25e8a54c3ea1c59aa74b4f672ab8894314d9ba7a1699ea4b4b308b74ba8c486622be7ab38bc6d03))
(packet 8 11 14 0x51ca582dd5695296a38fa8f3915f2631b416d27c855da429e631b41457e62f94e861cacac8d129d571b068a8ca9a9e1274f4395351aae36f9187059c8ad46caf90761c1642c72ba30e0a4c461cadf251c20b693e58e22c82a9d72ab48859d4c575129ecac54eb214ec34f656f915631d2630c62be54f05282282af5e862847a7cab5ed760a54c5564f5b5193d0bea30b9aec150a0f6a11273b88f53c142ab5b9394ea34e8b3925828b930cb39ed1c51c315335baec9cf3239c91b1319c939afc149fa9e51ca38c32e69f3d838a3b0c56eaa06fadd1cf35d9cc8e42d3)))
(br 143
(br 85
(packet 8 8 15 0x14d96b0c10ec3508b768ce45992582c84315926883467b4721d86af2724e461c669a324ad8ad9de8f3989931131b5c860a0d18dcc622283210a35bce4898afce5a31b7cb1c1228929c618a7a2c14898c0aaf1312a9196d0410a48a24a74a862d1cb38f6adc8e27396483254ef31e6a38c831d12c308f29e474512351ce62251c172a7adc445cbce42d3091882b4e4e2f90e8912359851ce5a6c52263c8ee1e65f59a644c8bd43421cdab344844d0a7ccf58a7da085e9f489a7420d8e1f44fa250eb39293910e50491cb54689088a1d422748996b1da22842cd06c716b20c28e7216d525f50a1c16ca09fe7244447903247399e92388d1cf228d8e44479c0d0e896187c8a6c9e0b410f348e9b3120a52c43d34c99895b8cd15210adbcd0e0967f2465b89ce425e467989ec4493bce436303bc4ed6226778d8c33db1d4ec1)
(br 61
(packet 8 7 13 0x121112d12cc9689fc7428d6f239c90590b0c9692d8c848dac52d421872368a76722d77790abc2231b12182c0d6e52c688a96493f88cad86c71212436b14e296b5d060b1314e346231b5b86bd2e462734146c9c91192903a0adc9c92d0f339a093916e5d5af412625d6829ca9e97235993114689ce42d887146a79cd05e64845b94753ce4a0c0c1429d81cac8289cdb498a73799198e0ba7926259e8288886dd60a85448d716e0b6b7afa84c74ed2d86c1137495e64c5211922bd7228c599cc4e6471344d06b6d3)
(packet 8 8 11 0x50435d6e1f2cd2626bb042759a5049d15f60a9daeb759c8c21c51e72c77c8b5c86060609bd4ea3042b054e334e630506b791b0c2bb11111b193137c8da60e711081b050f3d039a1e2321090a9da64860631d0314eabb4c5b8c72dce27354c144498e4853110639be439c8d4ecd03e526af5b8a92958e34c6396e3784347b0490a621cdf223e46cd5392d872b1a64e42a73f4e54ea305eb4547115b8a72af35131ab94e2aea7a6b4de71b)))
(br 98
(br 163
(packet 8 7 13 0xc724648d6e0fe6f79accc31217c9394c40a789ce64ef97981e48e1a4a75bc8c9694f4b64e18e439e45794e49d0e283271328737d2d66f36090552c6189cc156e41cb7b5c860620f2111d14a2a4997cc86d7130c383c8c246a782bcda68b152688b320e344caaf90859c849c89cda6431327241662f36384b68241662c944411a6d5c85308b3b90f0754c85a64b450647110d110a93a645892d34d0ea97996921ab191cc48992d818af1fc25a2c45d0d0391c84266064f46894182cb5e62424527a799189e822e9f6ba6c15212432389ce582ab20a2e4828ab4e646a99082a642b13e58e088a62a99c8c996c1420e99558991327f27c2a69e6f91c85a6cb)
(br 173
(packet 8 7 13 0x1214141a250ce63650642f92a64e49cc4c2d29cc6ebf218e893c4c428a998aa71b7caac4e6361533123b3955828ca998c6df2f30f316f230b791a2c4845bce5f2087afade222dcd7918a10994b9533125a4f4f9aac862f1b518f322e2dd4f230b791a2ca782a67b3112dafc862f1b5989093d2ab218b8a98bf2f8a343a74a9cf6231b0b79c94110eb77cc4c9c93996821e1a8518ea998bcc25c8b2b91128a96c844b953311a3392724352142921264794bd049b2355b0482a3646c9ca271d1219c8a788cac28307829112233d8dd4d565051d27a28ca790ea798a3b1b7982ac65a2e72a7c9c9e82a68aab908bfa0c1c1fd562ad0a182ab7990717241582ab37a9e46d3)
(packet 8 7 11 0x1435598320ea991c8441491a4421d224152354cc479d059250457e56257450a7afce647317c82aea9cad87398892b156446575f2ba41cfe46c37d8d4f2390b4c8b8f329d460df231e629e474115f175988722723958f306723155908d7b7c5c131abc5cfe53acc98a9ed38d83c9671b034accde14ed34f96f226a75bc8c1bc9d3f94e48da6f345848d6e2dd128b1174792e236d3439f42256ed124648d6e6990322291b4491a9741c195c8b87cbccd39b9fc4e55f958f989a9d56c1)))
(br 158
(br 83
(br 105
(packet 7 6 10 0x48c9092360bcc91d6c5c931262994e8c94887cc8c91c9d6360aac4c4c1829395583e60f552728889cb0df28fa981bec6186c118731bf99cb18cd3ec1c61ea618731446c64e51118731afa3e472b08788890d5de618290d3e471b)
(packet 8 9 14 0x9893159c6c15f415985bd2d1b30e6230d3908d4c9671b90c8c167218993532656f911e334ce8d86f16e4589f121a79be36b30b7418cd0ce4b95b0c4351e2830d5f91b90aae4615693be42ad6693a373126a459792f3471161fd334155c85e6214a5866d8c11e967b4199c4ad537cc4c1314ca8c4855eb38bc6c2434b5b8d72be361334b02dadc29f5fcb9ee96830c799c5da594f486366f5994b131af89ab36c6197339ec4c6be5b96e96836182427f4c93c225172722246e425890d3e493c84de971694c8c3227792e6420bcace42417ca15572304bc8d277c8c3061936d29925c1334f91d2ca78c921e972798824f6391aacabc6c9883ed07122ac57a5c48cce0b391d8ca285bcd2cada4ef915591ab608b27d5e96b990bcefac1))
(packet 8 9 11 0x1e63cd4a58c65da451e82f38382659747167a0bce4628f6948d532114b5983e87d919178dace62236b3035d969991a0e42cd0a3c9cbf79841bcc324fea3acc4baae46157232b6f346c2af698d8ab192b37997e2e2ac45c135528b0c9a59f646b388859c8c3ce963ccb3a388dace6b1711b8b845d2341acd16a9059d54f38b846ef246ed21567d3cd3e4699908a302ad2cf6f308545818cfa154b3214caac459213e8552c87b0fb07648a3c8c519f48b449211e619cfa22d0f474cace82c1))
(packet 8 7 11 0x12111986afc9196e79acc8c905908c1141282c12dc8c8987f14160a9e474b5991917f31063b0662a715e21b4160d2de67b242608b4cc486c8427464a9d6e7d91941107310fa12d4e0c30d43d2c8ca6224f191073160815d0686d2e42c779919246b75ae068b0a1acc4868713054c644e8bd44cc68a10d41ace42f36388c88c92d2798bcc5061a4c44c93c4850d3ba15e646486c8626bf08722ca6c9de604f34a9c5396e4621b4181acd82ab145909191e69191d4360f21579251311171979d1406f59aae860f6af08b2facd3179c858e13e4981fd329d2bd07214659acb)))))))
(br 124
(br 102
(br 101
(br 128
(packet 8 8 12 0x8bce4093b2ce4fb0526210b4b9d48298e933ed149e8799c8c33f882ad49cc7d26ad22ea505195f0b0a7cc53d83c8cfe0ee48d1ea323657a7cea4ad2915d26b911e27d293f86318630d0b41ca52624c9f216698b1996ea4c4daa33aa4457453eea5662b41919414f445e7b1516e6191756687459594153c499865294b46d6745948519578ba34216822ae52e5235c6752d067a50447ad45a924615466182dd41269f234c250c45eae8d9ed7427e2e17e615285ca7c59a942a41e0a27c3391722e6139a951a22eb32568dc2d6b4598882ab46998647ca7bed5b4d11ba2895c14a19f74f568b530d470b13e1cd2e10b12f17a2ad4823ec33b0c37a8ab541ace7289)
(br 123
(packet 7 7 10 0x5165230d1786849a2f2d18650e2f3d14396a530db8a4450d6e51d264ac5ba8e8bd0e7a2c71b186b1d0e1b41052a642c689418a549ad61625e2e216a90912869352afd860834aaa42570554a4c20c45d4a73a1895ad4a09cec61070b61a256f31)
(br 133
(packet 8 7 12 0x51d554ccb572132aacb49483ed12832665b3db8a445789741457a65295684ab0c398afb1a64a7ca67a286f30abcd44566b1928e294ab3db1a65272112e5187da54ce554a3cf65a102255529711941acc58d299e8b98c986a33a86f15299166798675493295132266367d1e61dca1a5cb54cae52623e2cdaf5b51c3cd4b4f16ac094a0c3d165628e8f6b294cf6312922f45ad88d22ea5a1845d4b45a7c6c4c899b689a50d470c7a3bcd1752cb51331)
(packet 8 8 13 0x265370b35ae82266634f13161cad1b061a332128e1e58625c569cde741ac83cd5a28e998c8f39ec86c6237190ce61cae6225a09996d0e464152d46455e5b3dacd046b84b96efb16eb50977985b9cd6a67b1a3615d91cf4919872b96cc5131f28a968acd0e1a20c3ce5b0db88631e67124c47ae4918fb2cd792877596957ac8fb50c59c8ec68925a1233aae49124625de6713f94348ec70d0a3cd5f719a084bbcc79c8c8ca4e4315))))
(br 125
(br 143
(packet 7 9 11 0x2d873146838593d15a51e7b41095a38a3d8d5b2ca8357d133179acc33858d2f4d4488f21ebe2c66711922731a594d0ce3ca1ec6894193d1122240ee89a6d7cc7311475386944a1d4646c5b14751c4c46e6241a1d26b72824e457e9b419e852e4e894fc5388f51b06320a7afce49b8ad30672b1d36025acb192b4acb4a5858e5a894668e4e4c94acb58e71906f16d4e52d7a89a6a7662c3)
(packet 8 7 13 0x8ad04698678985b87361a1617310c3a091b6488dacc43add0b0103d88f378a38bb064e516160a0a264f3d053b058629e57198a822a42a9e9a0b7b1a9e7b2b2d69ec9e0206730a242353b4322e11a89a6842adc27aa72d4c289246ea166890468c353d351317c0c04a3809333a256b45b2828b474499d19c0c2e62bd15a5649c8f39edc451ca3d0cb628e79d0e7b41448566a6a18a3acde70d18659cf41e61874356682ad8686f18613b4759bce7a5b3f89118659d1cac943a0cd450e821715fd1e1af3498b917e28c44add2a1bd7371286566725c95927632c10bf2dca3acc5b8bf9fa752a2fd7250c59506a914758f2e4d1630bdd6ccf75a382fde64ad3365a1a94618a324d7f3f44cc6172d))
(br 133
(br 97
(packet 8 7 12 0x2a4eb21146538a1cb52a1fc8316e3fa525b608326aeaf28e13283ab85b926ccd569b632ae4195e14e73b1855d5f5515757d8cb69590cf42550653d32257730b5a6c7ed62b49eb244e8ea4ca0eae0874e91c4eacc0de670cf6316d06a760c642ccce19c53c16ae0e6a71559ed8d7a4a4908bf96e799cac74d8f95514725acc4392620d2ab7102a357c044e8a7dae7e1059fdae5219e56123539e609942a9cce831e629cce19d2324d320cea348afd7a192a707353883232a72da763e14a891464985b79afc5b946535ee2da565b31)
(br 89
(packet 7 6 13 0x8083aa5e3345131398a73daf4225313788d9be2f2d16a202b5060ca53dabc5d4f0f63a851d4f1f44cc50a2dcb50f6a75e91b29eb549dd417b1960830af41467b44a74a7946c153843a24809e455e321468998cb56a8310e24345a388726b478c821e3321273015a89ea32878b91b1e626f198da1c4e851ee719539ee9eaf)
(packet 8 7 13 0x14f9ea622bc2be9e993dafc2bc6f5389696a8913db18c1173315e8adcc441a1c4fe7b638fa9d6e1028b93245cb64b0950fe9924496bd099147539f4f6af5fa8c2bcb95b8b71723cd02af3d879232c72424ac90cd46392cfa4d69e46c3e90ec72365960a96bce62bf4c8aaa1cb92367988da1e62bf08125b55465010a34d429b1ec7315f92d6a26a47e52b94f44c94f2e53d1638fc648f99e7e2fcb90879ac66364ac9ac6431eab4526b4f11fa38974c90f6357c84067a7af4d7428af2373927f296393f4a44295e4a5134d8fc041cd126b93f51d8e4fc9f97f8dd0c35d0a1326790837d3e3763b2835cb5d569b638fcc54e93)))
(br 61
(packet 8 7 13 0x17e9f0af4eacc2bd3af323669859cc5e6930b70b78dacc42b4e027b91309742d4c272af5ae27470af94bcd263cc07f59a7d12bd1a6236b3146246894fb4d7b0117af7113a3831cb3adca5e69337d040a3d2e2abf89837915b5d1c2fcb91419ea62bd2beb723698988af31ca3a9e55e62bfada4c21b47898b92522be96bfa7c55e6990af9189d2433f3056e0671264713abd94aded655cc11458c96baac4c276d691cc491c0636304a3982412bc4e98257c8c5eaa691a531b59a9c0a79ac64f71418c8539be6214ea0c650da79454c4608ad57dcc3063298d5e8f29898b303fafd4659af44e9013f87ba657e4048ca029d03d4c901649013c9fd5aafa58bd08f80abc5b885b5a4c4c53d428832155e192af2193f262c939a9e56c3)
(br 141
(packet 7 7 12 0x63d5455d7f3147c1267da09550bfb59552334554d4eb789849844a9e32b70f349afe62122bd044ad56e932478b0935f9b44991753abe021121124b4a844889dacdaafd354eb78fa8c24d4e2fca70bfaba4e6248c4f8ae192af53c5e02d311748d4e29ef3498b727caf24620ebda9a9c93808f32be3e2465ba9ca9a4c2dc9fad92654d235382c66f44af453abe2f011265b84ba2425d135f3795353c7cb6b3)
(packet 8 9 13 0x27c10544c7cce50c5ec5e46b315e988505673d21a07f59c5e7aaf8abcc5987ba7c798673facca39e6bf5e90121a2ae44d7e64a33214ea0347246f7578af3dca32cc276421fe82ad27a15af7a1c8e3ec30a7918aba7c0b685aba9e2e2bc931015782051e4349ab42fd12182832bcb2182af9a860d1531157488abb4d133d4288720c55ea6738fa9c2be022263e0af4796e954984c5a73d202406d62629ea16ae930cebd1079e880b251eaf0e71f5392d872b))))))
(br 96
(br 97
(br 83
(packet 8 7 13 0x9a886c9c57cc73550c548c8950a32549db9cd48550ca49c94d5193568c7c10b1923ea1c148fa1de6287053dd3d91894a149187bab93d8f96e26ab0855e94f2f43ed8d064e49cc045ae9a5344290e0a1ecaf90e2715509010f61ee9aa10859e883a1ec68357824e8f378cf3d1598aa7b11139808a699e2aa169cac509594ad4f808a7ce424543356895904ad3e7f4d1215094f42cd44aa562e6424fcb651d163214542aa4a192baba9f39111ac8a7a14d114f90c66af150834fd5250c48632838ad8e7b0b22625480a8c51e2729a68a2a8d13145a3c9e329585b06f93a8d1113258cfa28f270a39ecb7394ac7e7afb)
(br 78
(packet 8 8 12 0x649651f2521f72996822cde711686f2dcfa850de1c448944f6bd23e2dc7b152832996c0c99ea562212b3945495d3491a2ab492748c95d660b3d5e819d0e8311693c1d43010854a94b07b5bca416f4f8990e2ec55424a45e94313094d154244d6ba59ec2cc3ea85e64f443a86268b27a514a2a86522565afba388f10ea1116950fa9912a2849f96d0e8385843c2c52c9c9590b2b87996d07598fc642f5461fc4a4f742a95062f421e227d5592314fb6ce44e4fa20edb350a348cb4247132b91322c51bee8e8a87b7bd1542d1)
(packet 8 7 13 0x27ab721c16e8329a7c518a3689130878a97ad1509ec43542ab09aca443af5a21bc1f652870b72bd2a839ec2c518a38a1acce62a47c57895a1c8ca8d427da68a5c8e7a1233d2561967b3914737947155e827d7ad10a657cf417aaf688af9e9ec50aadee20c8cabc5663220ca32b28750c549c947a2af48a92929e286b339146509be0215f4515f152f6334d25618154d14a38b954d66332d0565532d458835650e107455651e1069510e33acc466ae2af39aca3d5f3d859d44b44b6da65ab87ba5b158681ed2abd17b1180820e3f4b3ec4554b010fa80acc578f62bc5d6967d98602444bd080d14a2611461e55f3915e159969049aa907da78b32be8a8585a546987b9344795c17e869955ae67a12a4195715f2722b1f2684cc54579115594447d5642d5e793ecf428cf628e1620d56bd1462735985cb5a27f)))
(br 107
(packet 6 7 8 0x2dc8b98d1321629d6e832963151f0d123f1550a9d6e4b52714253addf6a308b5391727aa794fa59ee4622aaccf517252535358c9234a44852a1ecfe799ed3e16b3)
(br 137
(packet 8 7 13 0x8f94aac539562ad72b309d29cfa23c27ac52b8435724f53a2d56b710d938a71478cc540f74794afde629cc92524a61aa52563dd295fdad562ac56e42274a599e52a35b88b01f4f74779a8c21c4595c52d0ec510645a9de6c712118b391f653ca546b729ad3b9a84ad9a21e73d07ba3afeae142185a27b27a0c35386aadee08750a2a9e88d98c50afcf6f3538d113e598bf7996c0c6b748d4629494c1d3d79a2c948f73466a08f7b88f2badeaeab62abc5b8d1488ab3ec5b83ea15572953834d1f3d0ab94c35ee0fe539239ec3421c7996e7d53c642154ed18aaf4345560a562cf43b89d2722862aa73d93913a7b7da8c68868b155e3447751aad6e0872be2ae2a7da5d04a69479cbed671f)
(br 147
(packet 7 6 8 0x129b489ad3e0323051a9e32f32b625b0d25b3d268a3a8c13ea3a3cb5f6bf12d86a7a14e8fcf5e63cc1ed42a37d880a7a7b0a79e812cf2c5a5bcd5eb30bd9e84acf45e943014e88710e7da8c86a22ab13550a958a0ab5cc144e61aa14454ed3)
(packet 8 7 12 0x1ddee2de17531a262c8c4f453c66161377b901a5c6c1ee6e52e32273179ec2cc2a32164a4949352c84bdb4b5a0cfaa78c92922b3d62bcc252c5a5845a2e0a38bb16973d918adb15018d8bf404a38f31ee9e254878bcf4949578b823cdd6a0fb354a54f1985acc1eeab6993d29ab559894bec699f43ed354240491b1442e3627e6a91db448e2f3d8884bafc7d885599d65a22abf0a73dbcc918b51f69a1f67a16b5b3cd238aa8ca58a5cf64624729406362d44391b3d85acd5e0af8aa9c79a2c52d2d2982be22533cd7eab10e22e2a21d4e14e7bd5d56d327a486ae9687d891d2cab9eb16aa29aa7052de715438a73dabc8590b5bd5d2d94ace9eb9)))))
(br 90
(br 138
(br 137
(packet 6 6 9 0x45a723027dcd539509430f7448b7185471fa0c345ac7dab66a5acb2acf27a083e965598a0d95434d90c644582f672b7518af23e53add56d1)
(packet 8 8 14 0x1718bcac2fc8598459c84fa274596434d50c641f596d110b3cd263ed2d699211354452d43a956620359504264972b926bf14396bdcaea9b21659215b490d34ae8af32c6a2bcf74789089395c049a25701b6a344ad5e466b24ad19909f68ab90fb50c8b8a9a1d0549cae0251d374aca0d2d218c82ae724e5f614d452ae22c509e67210e55cd6baada18fb23ca2adca2d5e57010873dc7bb2e3f0d12124279b1c79d5e6a27e29b73a3a865a1428f11f23e87a6adc486f35795c66b207baae5b0d02851743919f6444b58878896baba4e562dd2324763485970125a55c9ac2e962820b795dc5434d1e7575f89fa574d90c669ec31f650c57a84535f77186850687230afa294511fb594557d65872b2b29abee0211f15950a434d61cac2869afb28a28b73a38612968ba0bce3327))
(br 128
(br 162
(packet 8 6 10 0x196891a2af131658ab42ae46992134c559966d5c8cb24e896182734f90c2c9b97329f219cc6d5e156a5cd48d94b83cc4172cb828c3a5caeda7d04286aa769844b2c1cc408a344985976d52882a4c46c55b4d0e34c935fc4441616166978b895bdd56cb5c834e2f2b059ce6be4e469a567d2ce2f1b12b6583ea45062fd262fd46465670b57a344847dc9c20e873396f2b6181bd1620ca385b0c5292b42c8587d95c158693ab92715950843a84fa34c5c66ea126b0e2227317050c9d872b2ac479195985ba22c3232a350c2d5e9d)
(packet 7 7 9 0x48d2710e2b556156c3919233ec4393751aae4f35236296bf6582ad86a310f4f1234cafe6b3116b127a1df6b24deba2ba559874319620ecb55c8c8f898d753253d570b9ac843ec126ab53b4c91abe4e10f59196ab1f634c7da1d470d0a9cad262af5953e1632c37c2d561968910b57996ad3fc158739))
(br 123
(packet 8 7 12 0x12b2b211649d654248c52c6d43a0cb4a1a2612b8bd1596d108dd3e5b0d1a2344c2216559f6ba32c34c30b2c9aa1968813453a1330b196ab0ab8dc343093a1848b861558ab22e4b659f483450bf519a62dcd3459561546119285935972d448a315617954cb656d314628e1628d5629b6353c4b6874749b2d7224c2754216e49d1eae8b11faf972ab8994729b1317e88d2c44d0eab25a29f4350911116a11324b4c2935fc2ca394a0fe89296bfa1b2d8731)
(br 133
(br 152
(packet 8 7 12 0x5942ccfa4e8774489d4c84eb442450e8955d74518a355850824cc2bf484fb6543d145f84ca85262fd3a1327328630afc2fcee51d43b7a1d132d29a1562fcae8db2e8a146d12cc30afc5194d598a35fa265ab90a182a421f482a42a1b284ad1f2d0fa0bf5ecfc4c9072d50d94c24b419cc27d3f8a122c23d432d0c928cfa17b3f2325fcb543653a888afc8c97e2431941a853a2dc11e61ba9044788f4987f24c2692673baa1c36a8c0972d3f94b33afd12c3)
(packet 7 6 12 0x1355349c94d29b199083a8755094d908870da750339a49a3aa84508a13a843934509d552ad96d5451c51957a38a39baa65b19acb0c23cea485064844aceb2d5785ea245eaae23cbd88a42a108988937484478a5c44ce8750a0c2f66e908870a343a744b70228c59946c3909d542af8c94d2336d2e217f115b46055988d54ea159b883acae4355bc9892b3812e36d44cb57345))
(packet 7 8 10 0x2dccb39cac50850cb45bdad46fb274438533f87f21d4621c869fc5ca8cc2414a31722e556535f68739a244b42d74d8cbcd56465f72716e2cca32de3625b6352c969475ca8df6196a3918a329625a8951bec48449e0a89968872dd3b2b61cc41273921a89345465982b775a38adadeba891a2989479ccd5f64e4a9cfc346629d15e1a35363c6c5ba8d5713)))))
(br 99
(br 97
(br 133
(packet 7 6 11 0x14d25b4311f9cd2c4b6876325a24275569430872da794ec7c9ca87218091f13b2d6889fc848a893225532d8cd6416ea12429b8a14fec6a5abe334513a4b5ee132a15192d0a996a8ca589da6c86321421468544cb5a331)
(packet 8 6 13 0x28ef79188acfe2622af322a28a24e732906750c545165213ad18ad969e1a2af09db98b9ca5ee29b0d8aa868f13b5a2c98822516a18aa0243419e7e5b4a345a849cc0405e6715d42444573d9312b494c64b69da382a50e890d1298ad41a74989396b9ee3e21c98a2c47c88cc56e4c4afa2e87237bd2c8a85197e4621ca5c4d2d0838990f15247012b91510791c14698699be2b1353864a1c44e8651c8e3e2724b4a341e63232d65194b98c4deeab131a58a7a0c1429da5a1e2a22a2b696878084b6830d050dce9b190a1a28d31a6a38ac048c853511a2c6488cc50e2848f0a18cc56262b4a115a508bd469da382636b94cfc8ad0c5ce525166228b738cd1c2f68e34c5368ea9c662b13538a6880a24f20a151d1c52e634d4ece48c94b44d3b1523254c6e284acac68951cb63efb))
(br 107
(packet 7 6 10 0x10109956c7c51bec47c2ab299ca8e27530297394c931539ed66224599bd9629f414b4c28aaa0385a08ada8da33923e9692109768a8e2b4355c8c48672a98a9ce646101b9d7482899a6ace6e246ab2ce9623e47eb287126f709aab3732aaadaec86870b)
(br 137
(packet 8 7 15 0x4c4448a9b2d1450636988af91ce42be9a142ab91c844e443d05e67d9311424353142ce42dd5e29f4d1336b49c8517471a214a42a864228e872bd524e443a2c419165716e52cb71213e87db5aacaf650a1559320aeab68abc0a35bd15f6bd4e8a3a3651d1615d5ef30fa4887d4e97aab538f32a6a3014339b5bce9e15ea30a1b9dae8e8b0a0d15e65b4c5053d15525ce72a1a9c6d2729123093a3daca9c6d4613aa126b214353155bdc2754628f294843ed05e614751a7421c4e94b94a0c53a8d42f37d9192d628e462b4a5a9f1911956dcde6a10bf5ad46918835b8a7dade6af4595b464d12e2464a1c8e820c27d284ada4702bd26a4a4a5a86a7cd54229f6b48e822965069ef38c8ad1469d146af68d9557150b5a8c51a8e21c9d8abed6e4e52620c689dc8a94b28e73230d18ad4d571f)
(packet 8 7 12 0x7bb2c4e8a1c2d4faec84628fa3144498a4a57e245eecb46879d3c9194b558d14390baec453b451e6858135ee850a37daa5122fc429528910b55b453b2d1f64a4949ec8389d9692188aae464548a8aecc527652b32d798fb0f6165adc0453ca783a2a2f50d20ea180e155723262f348c9c29e4e6b701139adaae464b48ad05e629ca090b458bf3dc91c860ec5028cfab78d8a30a730afe1701166237213e859c6e82236f328f0b53c643dd4628d5618aab91b468aaf))))
(br 105
(br 97
(packet 8 8 16 0x14745abcc40276e68f50c668f153dc41c3b918f727e455eea18982ba84629ee09d47d1ca7bdd4313b5a2c29ca61fc49e2a53b5829d599ea7e5329e0e6a73de0f8b918873dc47a9c3fabc3f893dacde41e46bd0a714f4f3ded75789aacb5a7a4c4a9029e032714f295953a4c494dce9aa1015289a3dae52bd0a92f68e4c62f11a29134f428e5293129aa90d4c512215119ea9e7251cbf13d93a6e49e02bd26e27c27a1c33a4e9e29ca6d1c5394da3cd4a3893a7c9e32a14462a294a10a1a3833d3ea6931429e89ed1c4651250d8d46146b90565e6619ea328912751e32a15fc565afb27a15f531d84b20b6b338a6c8415e9da2c041d89e8df4594aa60e0de9ca74484afa285795747a7673010af27672548abcc48895f55e633942cf48881434d25a1523339011437324f1147c554f2b)
(br 92
(packet 8 7 13 0xbd13153cf49e9f7011ee498875584adee7d25688cf54e7301dcab9b54f550519beaabd94905808ab257170a9d5e56a79ea14a3849956730adaae6222f3195a15ef2d0f79694f27aa724701ae8aec053d9390129c53cc4a6c9c7b855a3455b2d8a28b1748e035d36c8445947378cb3ec45c15217986f1f6871054844851b4579a4c91a573d5391313d89d0427aa3abcc456ccb989297d86f4c6264c5119ed144f50e15649b2cdf216288ba468b32c47889a2c1133145cb50a17b4124286d3c9e957ae92396cc4deab7baa48094f4ad53558bf2032b8b865c5cc0aaed65049b88ba367b458885fd3c5f893c67034124e9ec85e715)
(packet 8 7 11 0x9108f91bdc53acc4b47b89ed154e73489114b53abf2222475d908f34447990d2af3d37b2d52c507b3ed7e21aa12563cdf6936283ee624989ecae02bd0fb948a112650d1602bf48c9c53eb63242433d3eb155622a9ec5e56454559238ac84a3c044ae02454388f32162d044f53a4dc9ba9e7f4ae022433d2044ae7a51d525362c5c3165253e0245e56a7a2abc485ee454f75e8abcc41be5214b5d98aa495c544395f2162842d5c4662a7b22a0915fa85176b18a0fb194c57afba3855abc51d5ba0af42ad5f2113db282f4fac5a0ce64713)))
(br 97
(br 133
(packet 7 9 9 0x22c45d5d3968d3c0d768986db2d1524b48894550c549aa229db689a86f96a75a34314396923253392aeaccb5a205729aac6bcb6221534328e31557b1971a1d1450e2224eae1573cb155e54d3e433d1452b33d06faccb52258d4d1435d1a250cb50a242bf272a14444a97e2b33f147472bb4368cb53a1974d1969c8c9aecf49f95da1cb55331)
(packet 8 10 12 0x1e65b5f37a2c0df2da793d0de8998adc9093108e459be8e7f0c218c4b5219e9e49aafcbe454793f96b37a8c10710754a0e5b47988bd1312633d5bce42b5165bcb722c23f5f5b9ed3b43a5931131a5a0ca30af0ae7b9e931a594ca2aa70755c8c4f55a21d4251d5e1333514516c28e6a28cde9d50ca49c92954c3427b1f569315b886a14ad21aa154856ce4c29299a96d47e2ad121a0838ad7e3f3d57d2cf64842fcc4436d6932864a55210f294c4634ea844a856cf56b3d93928f29c5abd164848fa433d0c5a967b8f94babcc421ca64f4a145aa452ca617e7b868abd2e7aaf0a0d4f0a4d539b5a8d5713))
(br 101
(packet 6 7 11 0x11708bd0e7b5d2872d08942caec5d63156a1d3ce628e8b49ae4121a7cf53185b5c2ad52126915f93742c8bd0c8b917a195b34617315c9aea3216256b7132135a79ce570bb191742d46af)
(packet 8 8 13 0x2569102de434f5c8b91bc47abdaf3d17e5bcc448d7e224d111257d4247d0ea75b8bf0891bca794adc4556ed1b594716f312bf231212de8f6b4589f26317286514436a73989943142a712296b44bf98ade3618b3d1219e9434f57eb925a22f2d52890d745291748a5d7f3185a8c9e94246c9ec8c50cad8a07391c1c8b91191cf429cac2985349d3d7210651c2c418a739c8c91896a4552b9988919cc24e9e48ce69d24656d2339ae48d88a89d62923247119e9f44ae364f64717a2abd7e2629bd74abd3c1464f4af5ba098515b80d0673236b9392f416d8a5e94c47d3245aa44e61a316562be57eaf419eabc536629e88762a8ca09578a94b91afc539210157bccf62a61a5d055e1bd465753d12986dac53e1a9305e2b93917262d2ca6af45ade26ab))))))))
(br 136
(br 97
(br 133
(br 67
(br 96
(packet 8 6 11 0x59d3d1678ca7b3f27a2d7678c8f7119b3cb53d98925107191522a63e47cf46888aa24a619cb796d0731b1d1c5d6da2346d22a2ce9d456ea83688bc907752fb679e92517a2f6da2f42da0ecf1908fb18b51e42da0ecf3da2d2c2e62a4489509598cfc9a844a3662d14e85f697252629c931bacd44a9124a494dbe4a15e33455e89288ac94f3451421d88cce5156888c9845d60689454f3351ef29b69430678ca0c0ce83baa34466c6b2cfc92a42115a1aac5ca8e6a7916d3cca67b4f0b9172792862a173152248adb51a27f190fb150a18a8891a48cb46fb254e88c8d1bbd1c4a94215d12c7968b51665392a3706e14e5b8fa0e7b59)
(packet 8 8 12 0x28a09d63cb6b35502a58f2d081953675ed16324b4b51061cc671ef432baa67a8925a225223453a129a7d2d3d15d42cb55212a15d429d04aa75a26d1454e84b686275425754a258e2e44e833af542284812566d142bd398389ee52d3f3395d52895acc415ea163844ae44488933a856a20cc729d52b3163a1a9e09db58f3690a7d768b2929690d664a4e4102672ba24564aec704eca69ef79885ae727d07d50834a84568f21166950d3d461f5314ebdc27662c7689311319fa87592d65f50b4f25a9ead57218f2b25a0da35aea240cea144c941161b506f798b444b5a220c5693135d12b50e61cd591f83b33a84ae3145091a5918a5f458bd5315))
(br 85
(packet 7 7 12 0x31cbe286c7539cc32dee7f041cdd3f7b82b489a197c28d127363813122b5936a2686c7062cf5eeaf1967fc78fc5787da62cb3f80d2895197c17528a8d127363841b054f4717e112c73983997d1635c2de794a89512a8945b1c17d16344ff571f8538ad14e9504d3c898d74134f3434aa258e73298af1ee8322a4545ead68e4c5ee7f658368e436b043683297ab5059acb067a7f2551e57)
(br 94
(br 73
(packet 5 7 8 0xad3685cdaeeaa30b3a3844c54b33c8892cd6b3d04495d6abf1525754511d5ccf62af7)
(br 70
(packet 8 6 11 0x2bb432de31e634b1ee50d1f4668a2fca398cd4578bf418a33dcfe182a335ca5b1d1f771559884f6af3fa2a9e2eb3d0a3b3b1ca1bdefa2ab3113d9fd154fb8863d0c63d2c2bcfe2fd064e54735c788f182952963fa8c1fd2ad708947b1c578af3fbdeee3f0a5afc3f8e6a327a9c836a8e6223c36a8c7b97e51dc68a8128857cf4bf3dc2a49c9532328833a3d82344daa31c8aec948a923aecf4aea2b354e45c969aaa4a2e43ca47399e89d17e838cd145f9192a54731138aec948a923aecf460a2b354e4538b95f925448b9247399e839a26334517e464a951cc49747)
(packet 7 7 9 0x2735518ea2d2c55e6ea1dc450d31aa895da515ab833a3331a5cd4578d7418f73f857cf4a318f4b47ddc4a94e50cfe305062b429d82954795c5785a972bf095599e4fe2fc53b05062b463853cf58295478c729c8f0c15380a2478ea853a6716a1154786c6892a4b3c9fd4747)))
(br 43
(packet 7 6 13 0xf28b13d9fa6eaf017e7a8b5495ef714e28516c70837b8a9284f2c10e653d961cca7b2c4191e8b228a58a5bdebb3105fcc4c1cf67e11657ab431ee65de62aad74c18f7bbcf697450fe2a5062dd163dc52e8b3d60d3c5a29c45a844191619cfe792fc3f8592a5062a4b745bdc36a50f7549372f74f8a93d12d4f6b2a7dee7e07bcfebb311319fd145ee2a27b7b9fd3c5a93)
(br 91
(br 73
(packet 4 5 5 0x13f28b5753c9e93d9fae631c909b6563f)
(br 70
(packet 8 7 11 0x27f5da5cc49f9212e75da5d149f96d60d3c989571579ed2e8a1073f10645b069f65091dcc4f45811cc2f741892d14c727a2869e51662f739ddc398c1578f74186896cda344b908b20ef6a923e9fa96c1198d129c60a24961b450a74274a3baa247f5909fa9745296c70a6f739898a9e44bdd060b27d23c51931275ee731315484acf48960a0eca1b48f08f3695e730597ba0c52da2305125392c1b4e628c60a0d1223c659cd3a3fac89c1653a548c7598a98a8af12a44a0d8371)
(packet 7 7 10 0x4b43c9833d1124f5319fd744598a44ddc4594e44d6429c893991e1cd062715527f5d9893f2bb4ba288adb55da788b31454a26ee0f2730e68311e3987341d944e2d09fd76624fc55e7a5cebb4ba288adb450d769e22c7b8f27311283bb87b8f2730e68311e3dce63050765139444489115e7939879478794584f69e4f662a913d7bb050669)))
(packet 8 8 11 0x832ab31059e7b3fabd143cd3c55662a2a9e2ab3113d9fd1450d3ee28d15d98a8aa78aecc54553c31d425149ecc5522d048aecc54553ee29315e3f8cb4191e2bc65a0c51a3c7b9fc5a146c717e57a0c7f18251a3ca22bc5f95e8303ca8dee7f1460f34b63a3cd21eeaf0cb7ba0c32dee7f2966b88963a3d1a242c7262f749836a8ca7abc1fd82d70f2c708b368a941bdc29ea5a8d820fec16b851cfc274a941935ee0a344a3d8e8d1ae7b9372633f63a4c7f77))))))
(br 125
(br 123
(packet 8 8 13 0x52c4fc5c9e82dea73d9689eb4c5f9cca3a2ca416494c055a17394b45014953a31cd196820da32d28650d4b44c95536928a2a65258d530c54e50b2d2b228eee0a9439eea7299e8b4d164b3f1a21a3532974f94841d4c2dd4b41814f4b3da5593299e945112a992b04a18b1dfca9c7c2fd422bb432bb4b44c94a3a9729a289ec7c096aba3855ab53da9cde3a27f1f282a18930bdb9a268f2523a16e56d4e3f3dac9390fe18e32cfeaba3c7421c21f0f4315610ea99ed4ce627e8bdcd472d0a336815d0e21d06a107b43a74b588536a8da329a7c54c181ceff5d8b831ea34f62a21ccb55d1c2ba899a814f7d44cd6fe0bea3a395d15d44cd69f17b186893c2feb24f513714a49ed1e9731)
(br 96
(packet 7 7 10 0x5664b1509fba8b78f82da7caf3d054c5494d2c23e8f1f9e9fc1ec2967b94add3a2f42dcf65b8f8429ec13d94a14f65b5382a4f629d0a26347a5ca49e93da5c5cfe9529e0bda3a7f154b6b205ed668f15a59290fea791331098c568f2d29e51ec6129a3cc6973dba881c9429e44d1d8e2f6972909ca7489a2c7cdaa3)
(br 105
(packet 7 7 9 0x45c8aa3c07364d1d4e0da53aa44f68e2a6571528ec7aca1c958a79f807b94a168b6ba3afc406b247ec647c988ac97c98a9e536b9f88719c94929449b51d145aacc4438ce224da8e85e92543c56b3730ce1fe2e4f46d0b6314a68943d8e8ea3)
(packet 8 7 12 0x52c92a4c92925a5c549ec743f86bcfd46c50ada292d2622a4988deb34710e3388711a2850e6717a8e2a0573d82fd1d46454a917354e8a5543cfc438b9aa7459f9e63e15c8fa1c8f9ec4fc5083daada2404b1cc51375a3a8c143154391511959d13291a25ecc68e3449cd1c4c68f458fd2d3a153470c93da7422aa908dbaca68ea353b1c51836a8d0e296244fe39cfca301cd1e875982b2735ed167e794493110ea309898e96c94e83397ab322ea3a96112a3b18c9113394ecc6024d4aeae41fe6a4e68a9294717d44abb3f1472ba4144a76634b0a399d464ac35cfe59c94f22a426347a599c3687f15e4a79131a3cb50f592b24483ca24224f28354cf62ab5))))
(br 149
(packet 8 7 14 0x4844a54a0ab52a2d52c505093f4f5135911608757a84f64d6d74f81c542253a56413daca1d12b52b2c78ac049c977548b5a1cb5ce602564284f2bf0bf5793f2434f54c47d656a2858e41ca78c727f07acdad168713e50869ae51e152af142c713f33a2ed7058a92117ebd20617c4feb30745a1ca7939ac93769d4c22c5fabeb22fc9e90720e4b21d65a6112a12552163dde52932024a6424fd310aea460b011524e6633d0b5cfeb227b59a9c55a621c98d2c2760a14b98898af6730530c04b5a96909590bd44a760b1514b55e622ae43ac8ab22b53b1cf582a713910f4b8a8a0a634b0aad667f2106bad67a054abe7b599fd74ac95952e6254c6995f599ec560b1f)
(br 129
(packet 8 8 13 0x9fa1c8aa027f07f51883d14a2c051543d1c2b849c1d0e273559492524b299f8556e745083ab4a11da1e8e8b14623c9490e7f45831d431528e454f68f08f8a850c54a315a8b0a14382ba862a07992c551e7b4e98a23b99571372473d4668b4759d2c21e0e6288711ec52b88aa1cfe41c7610e6383fc04c147843dee0f4759aac2dd1248e0227a5fa2445c044553a2558aa905764a9d9488aa2e6f832b853e032715220b4f12992d2e2b373f862a8c449013fad40f6af8388f0793faa48a91e4aabcaeab1074e955156c53f9151074f68ac501e54a83d5483d9e8a1192c9e422a592baaeb29d57ca68ecb)
(packet 8 9 14 0x23e1fd3d27a8b22e2e4895182e56636d748bcd4f3158088b29e9ac5c26a7fa395d0bf9ced2a596d9ad3e2f1505a95d4eafe2f317bd0c3de7e23c98860c1c41cd241cc741bdeb329a382ea959eb045385329d46146c13daf45069e5553d60c5c989312633d5b93d50e2e56450e4aa29ed7af716e4c4d114541cf54e29d8e1a248982830c1469069f2df437b850c9e9a423e7b778b9fc9ea625be86f7458c73dc8f94e2f64d7badcf705a58d708980af42dd164789ec54fe2de3f056583151f1729ec726229ea1c562e7f17a63c7c478f60fe478f6c1a5a9ca39476287b1cd4f070c7c291f4f41ec4ea2546c78a9390834f91e2f4fe4d608648a344a3c1867a7905cd762a4c539828d7519b444af56b011312fcf61834b057a3c1d0618aaf41c9f8af41e8e7b2634b29bdd5723)))))
(br 107
(br 133
(br 67
(packet 7 6 11 0x8ac94a7acc24c83a18a9cf48dd3d56f70accb66e1a3354e6a622af758cb3844aa52b344db3124222e2b59a1b1cb1836d0d034592b26b4f27b53112575650b192d662a26a41cf49cabb5998d0d5650c14eb99ed3c4b66e1126da193d2372d5cd6566b504bcf44b92d50d64ad925a9969a7ca566c1)
(packet 8 7 13 0x4542c56b5d4dcaca4216a07392abd9657162b7aed0c15e9e0f31554857a2c47b2c578794581e5528941add6a2424aeb28b0f2566aeb360cf47b83eeb27bcb66e3dc8ec8495cb6862cd1514f8a8937baa4538a98a82a62a795bad4b18a1a0c5bc0d162428308b5b9e566c19edc47b92545440cf768cb66e068cde5b599c95d2a6af2729ab069e48491a0691093bb92d81aa440d162069509522d06b759b067b290b360825b2959b0468952112a95a83eacd82799e8c709559b045798e2bcc7bba4d6250c26b438aa4deebd24a24e9e4943ed0b3d549370e64dd393d9231fd4c05739b465a1e539ac8498fd62045b46bb1d23b5990d0d8e12e770a9b183bcf4f2730e61ccee13c2c4ba43478fc10e2a0e6854488a9159e9d642b726a112739e91507314e8b8ac86863dc218ee418418a9449e4e73d9195d6aab))
(br 145
(packet 7 10 11 0x1635795b7bc6c10b5f538b58dacc8a8aeac67a1633d1fcfa63880d6c4f4f22f51f08350c151215e8f23e8358add6acb11522ad18f815cf73f46d4e29c2f343ae8af9ec54089b1cf6bb1f0bda08acd8e7a07944ace722242262ab12b29fa73051633e8c92f50a12ec958cf6bb015a892cfca9ab64fd310b52bd6d13410928153533bb256b7b29858d0ab5047ad6fe0f6af29f1f41adcf5eeab)
(packet 8 8 11 0x9ead52b05ca1d4628739043a2e87156387b851bdec73f162808519e4224ae53a2e2b435abec1390c51cd0f3dadbde361cc8da9c4fd62c716a4de3a4de5a32535047a250aa99ebddf7531058096247e5614e8a9174308a93d4aa2c92a8e86c17d86592549d0c9f93f9e92924b15092cfe2aaf49cae06182fb40ea6b7044bed1b988a52373158943236b305193da1beca1c6e6246d675d8082beb75d4ac98898d769e50c9cd3e7afb8a859c6c9e8b74185894e6351bed8317)))
(br 87
(br 162
(br 133
(packet 8 6 13 0x1394a48a8ab24d933d0b7418b704918a47419155f985460ce3da1d66c116ba38a31ec9cb2eef0317e4e55a4a60228f039e8f748c51c0c43d0c2733d2e4ada18c162adc4b9831194a6da0867d0f2599eb050eb3a7a2c5091f0c18c972bda390e2868cb1d260a143d3d66a70598f2874e5425c97115739059a1d5b1f809390b364ab422c25eaa813e8bba1d6650ccb051a9d0eb3c3ae67a2ac9c87560af632b50bfc194b30f5355a5252c40e9729bb8a960963324bbd642caf4acada53ed2ab05ba0ea6a7ca64650c63a9617f71a3929bb9ec9096a6087529d5287598a115a30b439ed6452e9f2918a314cb1976b56aa62b25)
(packet 8 7 11 0x1eead91f55d7cad95f125b48b394fb5ce62a637bc5cd31a627c4e94f41d4e7ba588fb44595a251c92bdf0b8b13d3456213b7d628c92e462cf5ef5b5591f05cc556a8bcf454a5231529ad8a9a3c1d972327e52d6e1a29eb2e4624e4a60eab17f4a60f233f841915a1aad262aa8ca0c0da3daac9e93d62add062827b59d2ca796b142b9123aaa2c8a9239ec153e129bba474b1159b9239ee0d6e2d7073262c70a1df074f0ee404809dcfab511e8083ba544de2a8f5885f22a570a1589ed3ad155b2e8f03069aad39af87f16669b2452efb691a7291662cd4f398b8a1c5cd10b568d744f6a6c115d2bac1b46872308ba8d235f85c87d60b14a6ab0973994f55818ebf438bb2def1b))
(br 142
(packet 8 7 11 0xbd0347072158aae8e2b6ab9ec8c9e85a6828fa4a2be53121b1d6cbf9eaae46f715f9195348e722ac55a2c31d56d1107659190cb91b44f63457a48c26b794f6430755ac68e0ab65d1c6585fb145b68ed155d0c57d47a182a42c6c6d155d1d973d8ac0c9ba864dd3dbb82a4f6cb2b89312628cc73dcfc23e7b1517231cf6b3b889d1d45c9a27b1153e947539195aa4cb35e93922b3d28f03147454b7a7a2d252321dd72b51460eab703aa5686c79f85f15c23c953aadc30f6da1b1e46306a32db4316da396f3d8ab45570b)
(packet 8 7 13 0x45d0327a2b73d908a1a4c5d4faa38ac2c91829a1485c0d823441951aa1040ece8d459a259123488f70a68745881a473d10b9aa536d2c9f62aab1ee48d56146c10b124c8f1585adc4b60e16262cf44f5635d4b6460519fcfaab1462de86f721628e9f828d112e1e4972b9f557038ab2c8187b918a3a7d8a48d4e46d264a44a6db1507e3d83d9f43287b3e94ec10259754e12125974cab543cf616b3031e2aab15ba1c5d9647d1522b17698808cb2ce9e16705a1d1e0650d1528e94d5450e721e4b4b454f8ac064727)))
(br 92
(br 105
(packet 8 7 13 0x398488e67b5e95d7e4648ca242f6d73143bec48889146b15e9010a3809470a3c06b72758d75172327a4c6364648aafc9b96ba3cc5f7171ee41cbe51ca3938ad243070448b3232bd8cfe24e890db2118a7bb04ee1dc3f9645892b1ef072c9e4304ee41c49cacb285115449b50e11eb5d1d2b1ee1467b9dd0a20e572427758c8c9e857163311ee47cf64624e575d45851d1c14e62f7236872367f8b88745c24d0f3105742842a8cda4f66b013dc3dcae3dcfe2ae7315f95e1cef1f5a9271212634583e2c4f6ba166720ae9879e9650f5f8a85750f5393cac43c6d4eab)
(br 90
(packet 8 8 13 0x85c0c45a8c82845a1e8e0972ba1e1693131263157d93d028e2f153f94efb4f91b1f747499194548390743abb01097448733f92153883907a5c56068dcf55629c29ce6ab119969539e828e42196373da7827a241d6332d36a1e16b301a2939e4da8f02f51836a8ce63dc414865197d1e1e4f7217353ba2425ce61e69e5751547e460e70b13539a2b2d29e598a32f859c051593851c54963442ce9f03219e4f7a39fd5647cf708b47cea4743b95e87470b38e84b8ee7355c2d26cb)
(br 96
(packet 8 7 12 0x10b5389ea4f219190708b3e9a28981aac7da16a329681843a9f0b053a7c8d035581dd8b4509614f29e4396556c53ecf41f66d4488b3ed8b2d51adc516023ec919fe2a0b74a89aa2d0f4f858949293ad3c0eb0b4abec2eb0ba78fb2534f8a88a8874ba8c7d923a7885d3d0f4ba29f6da2462b7632474f21ca792382aad8a85a2c2b28b8589f53d46fb9684f92e506c72342c8dd1481825c87559f49190e40c8755a2d8a2ad1b5388504b9f50e28c8712a43a3516c585d3e7ab3)
(packet 8 9 15 0x1154f8a3aaca594bb6c548ec2d674f25a4665214f96a8c36a1e2afb0969fd562ac8f85847a16895bb4429c98897a7bed2624c48e627d94d5610b5766214b98ade86732864c5f6936587dcb450e368592d7dd149888aaf6161f4fb4f8919f67355c742987908744a3a3167a3465b5b04742c8c8e93d9c8a1a28d196cc636284d10369e46294d0e11c23a14e74f8585766256c2169f294c68a50c29d3e5a877dadc50df650c17e5fa7bee8e0a7a5ebe859f447ce6fb55b2d46f7))))
(br 142
(br 72
(packet 8 7 12 0x2363ddf6b70795f91b05492eeefb5b85b97ea317eb517ec716a8f850a5c7ba7a895b93f63aa61617e63d646388928596a90cb588b15fc8c638a35f8af0bc19d44592624ac724c1f73d5a87dbdc56e467dcf58a9f698d310754a4c4f8b11629f2fc8d9614279206370aac8542731ee1ee7b7d827b4345bec6e40c7bb2ce6635bd7c5a8b51694ec94f210b49ad418c9365bdd12139699f498ad2fb065a4d12b5588a13ec49b2cd316a3ed8ab104fb14b227e6150a8d52bd0f269829d8f0b509150afd0d1f159a18b1b1d1d8efb04fce6952fd8f0b123a09f61477d99715b18b1d1cb1c6c5a6c70ba7bde6223e2d6175d23e48e1621691dbdef45928954d44aaa46988fa245156e955492164d8c32c9ab25ee162cb5ad3e7aab)
(packet 7 7 10 0x13d548f727a8b64b4c69b2c4dda66891b16a68bed6e0f74f592d3092b4cc73d90365c8c8f8fb1f7195a8659f6890cb50d65eeb7af98c9088ca14449e58e2751927a47d128cad5a24843dd12c717e29da64c4b6b15ee9d044d75ee243759ead59242cf714629efb7b9dc399314f5eeb70899ea1434489519a61cc54df73d12398d75ef1f0d1314ee3452a1741ecbea310b6890b4ad641ccc2f744b1d52ab))
(br 147
(packet 7 8 10 0x34c29f4594c8c5a95b011565682ae8ad19488b32cb584058ecba7a86aba3c0c4a494cc4a7a2b016385ac042ad6ac78194715691b1c4e60283ad5962ad4723e3043051e5a60eab80a2f2b0adce6022aa20aabc2d1d5b98c8da691)
(br 150
(packet 7 8 10 0x4acc725631cbf1a6638893455287153177dc545f96a0e6226b2a911222458e8e5f68a8c0f6a368afd8e146d12aa20cbf2ceb24650ab528a2a67e2a6865d4112a368d9e8e51c2267f83acb1d0f0b10b8a9a22d448b1c51b444889d68da512246ab286cb34d92083518a34aadc8b8b72cb2c42cfb438b555b1d52f7)
(br 174
(packet 7 7 10 0x2fd43290b14a9b4d3091b46522ac50ed2cb122c7112d364a7428c9d7b9a61eea10d350a26b21470b0a3122b77d93f52e16c7256d394c541a265d7d6e5582ac9edbda2612451222f3d122b111232c92f764ad420d3d8b84f6c6b724ebe2dc59a1c3452a24a950a358b44dac7858ab0897da342c506b7143858a320c6d5bb4422f4322e85d3e4a324a1d7c8fa96839eb2deea9)
(packet 8 9 13 0x4ada6ab0aba5c2ca58ab91843d2e172523231491ca57e6985fbed0b18ac9042cfb94afcfe62b048faa51a31c688d18ca8c55893439a63ec43aad82bf0fb68865b444492368ca51a0fb39afc65b4592f74ed140a261688bf69894a85822a432d7e63b453a4ac9592b699832918e6993a891968baa51b150fb4684ebec2ad470b8c8d3648c11a628cd160a343456a42c85a8cd360c64688b52552234d82c91a234426a256a3eda6a9a285abecab0fbb8a244692b112fbb88cbacaa62b3d)))))))))
(br 128
(br 133
(br 102
(br 65
(br 148
(packet 7 6 10 0xb728c57b2c578af2d94b14b6b8735b99d662dcad51a9c2dd662fc2c92324d7acb14eb34e87b14f9194ab15786d16e950de254f2b360c949b8a11bcce1655e16f4f01e56f458fd5ce61822de63372d85b19c5786f33d5e96c3)
(br 140
(packet 7 6 12 0x9fd5c26e40e5759b5a1c5e9539ccf49b8c1a38b32e25c68eafb99450a558ae359818c15ec945993930ccb498c327eb314f9caf54e2f414b4515eb9a074f2889f94f2cc843aa56b24702854e519bc4a94eb728ce5824dd21514cb28a9ca9c4e63efb06f6586bc84595bd3d622731f26e4de8ec31678fbec2fd4f9b8a720695a2c95134d)
(packet 8 7 11 0x1232062dd5782849ac43ba869b2518616f657d97d29f4d91882d154320b239890317e50d6e5ad83650cb98c145f96e2dca1c8f0229f31b5af40f373a28a12f58229450a7a30c3cade8651b1d364a892ba5a69a50e5632c23f75b5c1416f5d8fd36625ad5750c51a9f3f90858d544e942499e4598538db6b608b799c19d869d06ec14486187b57cdc598b31bd0c52926b73ca1c166715789128582274933c94b50c50ec75d44c164b59166c293f958c14fc9f95e59908b34fe3e16598c8c988c14c6cb255e8b34fd312e7432e74f0b565839965872b155989651435960c9428e496eeaf125a3b2eb3238297323efb12623e895988522451b056ea70e64dd8211fb596c90d2e8e284a7d5d230579e4b32bbdb0e9b39)))
(br 87
(packet 7 6 11 0x129918a3a06a1929ec2943e9ed427317214a7729d0e284509f4a1a9cf6a328e51d4e51c8ca9eb221c9d192125a3dce32a73dacc598b30b74b815ee6b928617b5cf74f3e8bf2e44b9667d5a8b314ac70f659ae451d8eb153a4c9494a0daa70feb34689b8ceb34985994e7321d4204929e329e52a7f21d82c3)
(br 54
(packet 8 7 12 0xa59885c9be3673131a7c8c0fec106744af54ec316255c40cfe7b4a87321c3391b438de89538829f71f1178db2c42a9c874bacc3b8fa14f5ed1d4e1030a78fa07458cacc53e6222f1b9cb2cde1f71f092c0c5393f81d163240d5ab3438a70a3b2cce8906f53b0586a311bc485ae7e29f3f8da9c3cb0c598b34c6372594895cc461ca49286ba26636307d589e429d7e59cfe0a28c82ab48c8a75ea14049329ecde0d73d9bc793e8970766f1ae5b53ac69a93)
(packet 8 8 12 0x25c60b0c98a72b32ba1cc2db054e1972951c944c52e2437117e2dd2b295188cca445e7294b2d0359d1424e8a2c74348e7a46c48e0a25c274a2409e69acb0fba2c7e72105448fb8f95d53440c159739326622cc64adcd70b7518449cc4a9966f59c5c47e96c394dd41e53a2573d1133129f234b8508a50ce164bd4ea24e6a704eaf512608274a68940a1d863ec44b0c618a7c6ca70f2c316ca41862627fb5d8ca630cce13f5ab1e36872364c498cf6c614f639faf45691b1864c58f2b0652e69b1f438b94e44fe573d5e957256c394dd52657))))
(br 96
(br 97
(packet 8 7 13 0x2634d4f450c845363e4a498da57a9d1424c57a4a519a6a7aa727a29aa1135b5abc27b29b4857a2ca3a6d5e9e2425ee574d4f44c94f4acfa9ea9c95a9a50a76b3392b253e8a534a6af45ed3e6247c5edd66a4c494d349195f3d030a6d32cc69a5353d5784ccd448d333120b295edd422c593384a52a9ac655e253198fd16964acacd14b28a1ad7599adb49a95914b53e14b74d053d0ea5cd6da2549a88b4aa0e9aa12522ac872366a08d4394735051a2ab295a692b1594aace7aaf14729b6b9892926b57a7af6726114f11e5993ab6d66720a7aaeb228eeb6d16da58d7a79194ac52d0f6daca766a10f6d2f64845ba5432a1ee759052a2ee74f057a1c4dd1695accae9a12b3953c4588b59b5e7b03)
(packet 7 6 10 0x83163a6c7c5b8b7309390a15f8adc66725151925096a710a929ed66af15e818689214f55e5915e81a2c2be9a2be7aa35b825eee508870db198f88714da39d445e8f3d57d1566b90b75e82d29529b21a197329a169a6cf64b435bc0d16414a6c5c4d6b3192064387940c57d664a8bcf566d7))
(br 90
(packet 8 7 12 0x1995d57120b3905bc8646272ab939057a3d8f771cacc9e8509cc63aae4a4ae4218f4315e32e7b479cc8eb2c30d1ac96607755c8e6a059abcfac923646d632067991d667a04cc8ebb350a5d954a32e46163b2a94b28ab2671323a7cf6425950527a47d135926a9e9050af8dcf6b2b304e95e65c14ad8798f87315d5eabacc8e72d7296172236774ad32cb9e8870674190e99162c908fa1cc20db350da47d653264b0eba1129d29ed71655ec14bea8e2b7816594328ec3b2cf6733112b1973d909030e64e4da1466d98877147175288bc6d2ecb2368c9219e828c8fa1e6b6d36acd7211f172969c8ab9ceee4e44eddcdab30c990889509398f9472732b2729d65cc586464b5abb59126232b79fa5c538a10f2abac855cd4aacf632a507519cf21e5925650549830d2d3f0c2a743acd5f45)
(packet 8 7 13 0x52c52e52619431dcd128e59b0d3b5927e30d2ba6d3c5368629b43296a3b0eb226a9ea95230f74da7c849089bcaca6c854f4582ad4352adc9c959a6cde4a4a54d26ea3acd87450a3558a1a8cda0af5098414e95d34c31f2aa51c0d3a534bbcd46169a790a1c8eba14b9aca42c4ef4d4144dd2e225421d4ed65ae1252ce97852562571f4eb0e6213a1e69aa514eb315b9c8acd34296b2d1a1b5ca6895a6453861d36571f4ecc6425346492965a744a67e2b5660bf36a4ca3acd4e2b2ab4a44eacc5092b3c9036592b466434d92abc598a54884e4c2af0b39c93108744d34c31f166a6947034eb0e8ac7))))
(br 145
(br 102
(br 101
(packet 8 7 13 0x29b2529e8ba9b3d11ea6d0453c8f98852b0c2bc5c41cd34f847b0d3abd9e8b1a9f4da094b29a61d3c4c53a11f63c195c7f92a249e94390846a741ee42a16182bd6f4312246cf64a15d35c7fa1c943a84f9226358cf459d04f2050d769b3109d5e8835a94d2f69e57c41af6bb3d22a4557b4104ea0d7a4f7020b1c0cc6571fed22844c69a57aec951359262a690590875097af90782cc56a0a337d0c5a69e98d362e45c3da2eaf045cf35baec6c58d1eb49635b4f34da0ae4a590722e20e7f92a76d20df4d131a6d06ea52e1a1234745ca683ea467b4f9086f1669729e35c3fa467a162af316a79fe8f2518198947a7d36bb290489fe7a2f49d1464e917a690d12187472b72b17a23c9d619478bcf66207fa390590ad4a08c5ca53b2505793a69af85704eaf5127fa3b0eb20fe1ed5b430f747043619478bcf64f39)
(packet 8 7 13 0x35c45c44a9d3e24a69304496c71f50cb1a4ead08fa3cf4deb30835089eabc4a512bd53857a9c53c7d464e4af11f3cab686c314f0a72da3d3e29e2a6b1c7d1ea7117297291878fa3d4e4b61cac4f8af53827abd37a5c2c667112735e89cac6bd4f4b6a75982e54e17f5b0dea725af453abd471b02be7a27365a0d6c35c20d3ee657a9e3602b95f65a0d6da64c4c71933d0a1948af5c87f44850ca45b55ec90835ea26ca81d045e95e2bc83947579fc35d7a5655ea7a5c95662bebd18eaf0a7609437b856b2464a341654ea128781578a1c94aca833918e4f7032911e5992963d4e895e8b381d2d867b))
(br 97
(packet 8 8 15 0x3dca68c74c907b9d1c23cf7a394793abc31d226093941c0b592cf507a3e05275783fa4ec14542752b395e83face0629e98d751514f90c1caca42455822427328d6b431ee51e622b45557a0f74691e51c968f8540eb339c5aac3d93d8a93d608a340c2bd0347aac9ea06c1079aca9e207699ec564a47c55bdca309d23e57ca381db64b5913d60955c7a3f319c8a71eead16f53d823054e305597baf47b93d938a7a7abc1ef5dacc7e874b18e60ae645433b057a53cafa9e7b57863d2c1cd6e58ca6a735f63d663f2b23e12194d353d0cea3a388b11e670479e516571af1f0ac9e50614cce01bceb3d3cc0d162726751d1c51827a8fac9e4564f2992b88ac1499132264daa36b84b28f39939fd6acb)
(br 107
(packet 8 7 14 0x4c848532c1a68a72dc5deb6538c15ce9e7b57c6c306360f31f0fa8ad04f61827b16a1ed5f1b9eacc4f4a7a644ea9e8f8794cac4f61629924aa7a7447cf2af0972ceb66f63857592af23651d6c3f8ad90d1e4152e6f272a7ac6324adce55eb75ab2c13aa3448a1b444fe9b4f9095b24a23ea744e142763ed19c91f4549283dc7c2b7398fd0513851721222253a535ecf5ee2f24f6b34304b9f5924f4f70da0868f58ab743c097a2c49e89ea3d62af2820b69e637419ed6d96345438fd744f68620c9d28618c779ed6d97211778d93a03921ac57a165aecf55e236b153851d645187328d1b4b8fce56aab)
(packet 8 8 10 0x13f15f3d04b9fd46cb242242cb9ec0c23eab6094d0c95ab2e422722c655b4e571f29a10542dde722ba5d29e4f532a32421dc699b546ab5ab2d73311352073d29e2b34f9a94f9eaad82081a74b9acaafa7cd40b1b2b2e9f3d909210afa0c543057228f3d115c7d2d5eb30af4c853d33595062a24415e633f8579fc9d51aad6acba18bd17b3d32caa8aecf596adb4c504459034ed755655490d6da60ab5a86328ed34ccf5969115653832d673da382cecb5dadabe7327))))
(br 139
(br 101
(packet 8 8 11 0x29ed729f3118615f4b1215cc542c68731c195c28b398aa62057ae6baab0ee55ce62e33d45cc687471318d84351828ed64f6e3270c9ba863ee35d193756bcc6875b1724c54f8da56d316e18e9615e730449bd2eb30948daa38d95f0b757ae68643ad830d1e19c6f51bec27e4e1cc5d4699c9053a1cc3bc9d5f43a389f2568f12b4fb4caecd1355354a8a850e42a52871534ab629b694a429b6922b21a19f73d1218a91ba6ce6e62b71b0ab33656d312e2dc90a8d7212c3448673135648b5ce62a6357d0c224b49358aabe86c3a291b2af2b12b2be95adce63369e61d0e62f7)
(packet 8 8 12 0x14b19aa716e668c16b8cd59c6c53c95b369a29f0d14f60ca453d9b4d9c94328cb30a3a3b0e6afb028ed74f9c821c7f8ad3e6a5365633636d31370a551966d705fa52a5519a659d1636053d0d872b05a69f29529a64dcd759c6ee6af04fb344d62a3054ec3958730bf182a7668c50cdb1afe62a30fe98b4c5aa7a50c5caae622c75366ace361462d6a35cb4c8cad429dae2d33d5354b61b0423ca7619311b566147412362fd4629b4769cc572534b4c9632cd7daf4609350ce4b5786685cd3d8a57adc4f55e14ab59889ea9d9ab38d8a6a629f15e668af31866b046099b3194a9c3067a1fd4da28a71923254ecd98c6da757))
(br 130
(packet 8 8 12 0x8abdc35d6a13a5b6691557adc24297579315a85cc843c913256691f35c98bdd875f0ba9317b893cc4ee935a92757898c9451c9c53c7ab7121928a393a9e9366d1cd307babc4e963498a1c7c224e693afb356e3049caae08949a9c3054e5b47b344e6ca8f91f5caada609f0f659ac99c41ee6c713a09f0f659acb34cec113a2744ea259a4e41ec83ac83da748aa24de6760af40285834b3dd7d92af28a2b22de8b21a6945121a6957a2b3463d2e6253531173450b5c84909ce8655cabdde8b598ac7c908639e67211f36a259a2743db34378bd6386d5aa72142c766dae6250413b8dacd14a2d4e0e2e4992ff591a653557ac81e9ccf75f29e286b20731dad6a67916a63865ad44cabec6698a6ae4579a45c9434510e379e5176b8aa4d872b)
(br 97
(br 129
(packet 8 10 13 0x304509125993741d0d20e616574d9081274d95cdc5ce9a1134d15f0765d1d9a225370b5dccfba595c5d51252cb5a577716b2ad120873d9576b95d36731f2ae2ccfb9c94b2962ac7bbdacc2e6959c89528d12fba6d1d83592aa306720a344b04fb4dca3aa630507b5d566a32cabdce7b2720e568b5b255e4ad6b0af599734ae9aad2d7073c84f4e2af09eaaca3926ad698b5d1d5f0748844a8cbf15e44accb38a3c669625415e7bbca8452cf664ab469a263e2af7795d342ab8db597795890dae8f074e87f51c598abaccf74b20e5082dd3a5944b2c47c93bbcad9b45)
(packet 8 9 11 0x5ae629c8d32cc2ca96cb0f7398225ef531ef4ba6c7c2869a52c28ecea5d363f394e89502da54f651dcc146c7a38a3938a714e5b3dca3a8e96bd2620b986db5e169b599c8a3844a569a61a2c7d82fb2424c5a65dc2635f55d4e18f1f14f5730b06961f650a3e9d23ed315e15f591e84ca55422d7598fb067216ecb26232e7a5de977513a5094aaf0d31215299d42284c913907b2bd36f76b57a9c55ce623da607b2f5434d15e43ddc861432163a4c55eee2852165463825a3d4e43a6c7d9b2b))
(packet 8 8 15 0x2bd076b0b9658aeafd3914f28aa6a2672b969bec8d82be8b1b638d710ec1598a78a7a2ae498cada611f57d2e0618e16b63a8c49d46c1c1bec5341074eb45976b57860a435593c0e8e49c18ebd8db5c69853b4d734529a8190393b06a6ab19a04e9f4e6cd498af131516ae28a8517ecd9f80f721a6d3c1274da7cfc6094f66895116304fa3b9e41dcfaa157d16e6a328a19a73658c110ecd59d7c609ae1ccd704ac7e8a255079294eb366d4e3629eb9146c70b347d7228d396bb05f64dca08933367e54c22e7f6bacb5c256952564ae7f2566824ed73f066d56d74757d1606b7))))))
(br 130
(br 144
(br 133
(packet 8 7 13 0x5769e4563b4316b9fa8651c476ba15f23acd0ef2d112ba79a215ab947495b0d524fc6b89fabe8b2b639791c453e7e25d5e1ec8312e774eaa49494f9c830cc33f046b0d4eaf14e07320a35869d54a8404ca0526971262c4771473ba6449a9e867b29eb357ae59b55015f43a7aa59a142cd0ad54d1c668d73cd0c19aa9b49033c8cd40e734f5994d14d2768696d6496a9a2752dacb5c409474e506286d6cd60c949f8b31224ccfd9a1869d19b3f54895ce41ecc34e823586a9418bf30532cd508c91ae29ec333d8c9d256c71a2f71722e52653c49cad6226477142a94eb35961dc2855256656cd0a15486185aa4cc3b5d8e574d8f8565873f27f2b125a3947a1b465b31)
(br 149
(packet 7 6 9 0x8fd8d9a3dd5e14f94a4c49ac612f6398c7ebe45435e8624eb2b5c7e06b712d558c529ecd29ed7658d353898aadef232be27f45b98a2945aadaeae28b074985cd8e4c582a114568abc57e9e5945cdae62938a9792d6aca7e49c63a4e9d60d54afad655c2e52664d7c0ed3b6ba6cc63ec3)
(br 101
(packet 8 7 12 0x3368eb909927e8ed10bf8a834d5b2922a24ed394ae5e69326219a99126c3186a112761c7c61aab3114d93c95529d2620ad4b926b95b898ae62e4942a5a33114168c5586f71a627c9d2855e51d1d0ad81b0d521a609a6f45a647d2460ee49b4e4e34c9491a2be5b79a79e425d5630d3e498c334cdea95cb144c526126796988193191d3c3ea52a10937993115a9f91b4c2663e2dc20f659883ba8d724da3d8d9a274b514717093d0d31adc8dae47c86a4b4705a68f5da1c5452ca2d1de70713e53c5564f432530da3c8d5eb1)
(packet 8 7 13 0xa1abc495822c66bab56616763182d161c0c49c2bd0659d1d628abcc28b1f051ab53ac326e3468b4718e50d1f24a935b91547d876b8192912986d950329e53d82969a75b918cd29c86b1caca1b2945424da62e4c78e851d622c61b4166d6de67b10729d2d11518f4753abc20ec55cb4c9498a2bcfe7bb0e462e486abc8e8c311d86a96c79b8435821873751e0f6b18286d2eab2923b157986184eaddaec113779a463462a7f51ca5a2a286b7a3dae068b0b924eaf28e476b634493b066e15b9fc761b2923b150b92b6d3569a31f79853b1cd720e41d4e7bb0caa94528f0db2abc0d3bcd3ca1c74595a33162883cc5ef2d9194b24f37139a794368c54b3a6e22ab749e8610eb3182a1dae9f4728e167275691568c7e06ab))))
(br 148
(br 96
(br 97
(packet 8 7 13 0x7fbb850d1429d4357a7a3f130c920ea14e9235acfe8b07f449ee54cde29f1327a40e1b536493f13989af454e1a8714f8693f819bed623c63a0f7b1454fd4e2fe83d4ef66f91aac2263e0898f84c53d3dd7d4ec9112b58a31428fd7d4eb7898579fc21aa137a9de60f33d13d9c89ea9cc0af503b4c96474b1315091223ed327e2bebe5b85e4cf5fabd2d4f2b2ce2d71f98820e7b45ab88d14b8fcc4226972525ad11399f97b4aeae5ccf6b224aaf27292a8450857add063796b1ef692f868dae2b650a2db52550d5e9f0b)
(packet 8 8 12 0x116224d10bd8aa9c1ed5e8b51c4c47e4a1134b6886896db5d1d17031ae1728b6992522d661665b14f40d7240d5e8b5b8c0c4c40dae4f55e14bc0c4e7211259d2d9b253dc8c5786f598a713243453e1aaf53acc5392d508a759859c7c86a9d7217e9966d6cf651cb30a163a445390359ae44b58a28f4b868a928ea729e9ed2d66af45bcc9baaea595929e286b27b31de62fc5bae4929a2284d112a6894506af519314f45785655f3d9cd3c53dae2fc8966c95670b08fa245ea9c6897453b26a629d032831fb59754e5815ac346eb1f1a303a393d2aaa129e48d4f0d18ed121a1fd4210b0d27b1f5385e94ea147da31348845a5a86a8454891a8f4f45b143f8a162b455e34455e822bd4568cf451e8247da32d016e7162c4e821e76b0df2da79133cc69a3e4553c3572ab))
(br 104
(packet 7 8 12 0x7998647d56c73dc4490b7b885b1c85bdcabcf5232d131859452174f28e95c0d5e44c2b5860eb6d11342cc2ad2160a1309d56eafb28a3659474ae076b63c544f562968a3c4c5b9379fd5e2a172cb27ea58a122b4f4c616c37b8ae91f53b0c85bdc3991341a3a29e8a30cb6c542ae4725aeabc83cb58ea9)
(br 88
(packet 8 7 13 0x12312369a445988948da7131a627e7157c743085ea455a2e5a6196ae859a1491cad4ed39e913152d32b653cf663450a7a4d03958a13cc49d22126855cb4eb634c435e77301ae9392dae0685c767e12556b1c40ccba3b4d6609eabea7450aba9c9452e4b8191ce4ab885a276b28ed35ec542cd23a789348c57875425055a28cb32062bd035b8a7d1de6576467b282cb869551bc95a4ca5913a3851c2cd3b5a9c898b379a57411e61f49199634e5765b48539423ccfa7b1e7570f73eb2e8b4f98881b2d0b141958afa5c4c2ce160f39fdc49fd7434c5eacd13693d869acd2365d3c2177129e32cfe89b4cc64acd)
(br 92
(packet 8 7 12 0x314b5a729122a48a642cc4fed72b49d044ac2cdad2642d575dc87096d051213fb5a575f49add86a915d0a14c552c39191526e912733d4c616f7044d570d25622a6155af4cb37886da4791459595b10d83dade6a916b29f5b79a56614993d08954939454c31314541d528abce8e1270723a51d2b5ec566210749883a4d4ec3246819071bcb5bcd268b0a7d6d267b06f12d83a1d2611f2b7b9072151f53aad22d32ba8685b90d25d26a7b8849dc442c57646cb3f8c091530af5269912342d4653d0759a9d42216bd0d3a3a16216a334ed6a72e20cb49bceaf4f988b5c4ccb15b2ce262be06b70cb548d30ad985a6cb49bce82cd)
(packet 7 8 11 0x29c85b14a59570d029d56d34aaba11d9fb4c41d872d869c430c62a0ed39e81f55f4f41e4a22c83aac83abe1b71186548af30c63ce414f852a907968799debaa918612353acc81b0cf6cd868cd12b66cfc918cd1e73fb8ce64aa12d69e8992a442d4e54a4417f134ad275747c618c3c08c3187818694554a859b31)))))
(br 152
(br 96
(br 143
(packet 7 9 15 0xa719221ed6c3125599872314b34c5c855f16616bf4b22b6b51adc324b62da17b4b536ea89b5b0e2652d7b919e67b05393d59ae4346b21a287b5b0de6344c3919230a64f5734727eab891cb6b62ea89616d6a31e655ed6918a6a253da396c92aae21cb9baa462da2deea89b5d2e26ab066cfd4bac892adcd716ea2b0f2e30d4d9e94728e24aa9accb5a30b24648da62bf4b5acb18a7abb4d872b)
(packet 8 8 13 0x33430def230cd8abccac89c932c3a68832a59b0b13a2ac30d9b1589861c55e60b645573472822ae8e2e62af31ee0b955c4e8ed30539533d8a9eec342d5c5982259ab3166d33d93924556244b309991b5c273236b8852bf2b13991d2d86a79e8a70ff071872b34416d66799a628612bbc936af6b29616b37cac5b53855a0cff5961a262a09729d12b3296c0b5c53d0e52d434e431e969991b0e16bd15b29f470c355941ada25e656c61a821e67f9fd6450eb75f89a5628f23122f32264e423cdeb991d6d2b14748c919526f5caad8a146bf24ab314612a89598adacd8ab927ad7256a69372564dde73facb0e172d))
(br 92
(packet 8 8 13 0x11721456d57230598a848d6468d6e5b0b2161572d2b30b61828e2e8f20ed165aa4618061bcd352b237b94d53c48e2e53cf455a56f79c8a727a51d7b0708e8859eb26af39246225572d488c322423c8996a56f712b49a3ea706917a79a04aa51d1f25623e466f96b155257c2f68eab061d665b2b24e10b41a385fd1d964f63ef38ab4c9e8f765947246f78391342e724ac61923658a955a2461a561868b2ae46f7068db63b0b968d322c65c1c32e0e8d1a64593232e0f3d0a3db5521568926cb4688bcd5c5667eab898b6cb6171d8aad459849b4c69d5c4993fa39a655de7153d8939591f22f2d01fd463cd26bd5fa661653c53cde6714649b4c399331f12b4784bbccb711251d3254a4ed71512e96c2c8592b47bdd96cd)
(packet 8 8 12 0x12d858cb24685cb552c30cb2171d8a85190e55aa65ac710b3f84390b5ba8c458a0b5e5aab1961236bcb556610cb2ae3e85d651225aab24552b506bc8d566584acb4cb25a52ed2224a1a96959ccf58642c9f92342e5ac3548b59f44892b618913ea744ad2a4ae9b3947c3dc61c2eca186f71870b3a92510b9292761a553b2d6393d0a73e88511f36c9d2a9d23e9eaa457e561872b11d58a16ae65ce40c34aa74915593d11361a7444d0e1267161b15532d698489f465b445992b368d3ab9961b49ed5c30e16cb44ce42a6466595f536561868b246ab186cb7b848a2422556d185cb56a2ca53cfa539ec61bdc618a2b0e571f08fa9d8614e895a5662dd47081b4d3c618bf16ec3b5a9f3f49c2d9ac9)))
(br 156
(br 96
(packet 8 6 12 0x8192b2ae5ab915b9594f2475b96c4c25713a6d541734fad855d5629eab122b181d1e4f0d1a62245595f71055dc61ac589869b3469d3dee1af2d112cd0b381879618a166d3e172512b6295b51c92925a3adc4b6a656ca5c968e87898a5a8c8194b918226075985acdae29c2f54e28aaca0e1695153a788baf88312341af68a1670b40c95af6b28961853c9c2ef79a2a5645959020de4f34585a54488469564134b155e24e9918a30d4f85c0c53829f034b2b30b0b38baa495918ab95abcaf95228f4f628c385cb5733d)
(packet 7 7 11 0x494658b55c814eb35a9f48b853acd6ab957cf45493ac525a9293d27ab94b89290dad90469b15122b6c5159578c55ccf702912467b845d74a9113470e661a3af762a848e88994d81d1c7b85ac4c2a5165ac0e8f1d86852ecb1319ab319a8ec8c20654ee75d2ce3b0b9284363a8911d4a92b4991d658659f49298b2357b4e7ab1))
(packet 7 8 10 0xf70a1b2dee31c890f3639e58b2d0af4756221c96bcd8a4b4b1818c37baa429d7240cf30b98faae7e3de0e1035ba2c2271f5baac4b63ecb44ad44f42ae266b9452572d61a263e7b84f52748c4d8ac124e49d725e63a28e3fcb41575bb2c638735baae3b1f818bcd5c11687618bd47ca1a7b4755c9c2b6895bcb62715)))))
(br 148
(br 96
(br 125
(packet 7 7 10 0x4548ac4c598f761a4e11ec3146b789ce47ba4e29651a9ca7bdd87651ae5584aa9c28e9ef76189108f44b0e8e20c9135d6ebd18652d6e5545ad8e618b4cf4832c4895bc4e8f032265d68e29e5fd1cfe2e46ba26b73cd8b2d)
(br 85
(packet 8 9 13 0xef5b6294ef34b41eea18a923b48f3a5a5ac30adcfc5f8bf52d5de65a647310c38184f6d34f2ce2cf17a594fadd36472711f5395b23f4d23f571398fa0621412c5b53aceaf47092e06d21738d169428b747d734dbc87f29c988a731ecf6bbad2c3e94e14142d2f021865aedb47819350b3dae9607da0a9eb7398fe15120a79ad4c8ad1c81822a7da0a637914f55abd2d7e15fa5b0ca585de9769a69690c0e3d77b4d2eaf419e8a50294b945a156e04f5385ca2d0ab79cdac5e569adcb69f13)
(packet 8 8 13 0x35cc33cc155abafc1deaf41798579fd3d14e234fe20650dbcc943a2587130a751890d054f919130a3a9e274116628ea3448abce56255d4f4f798112a33e8af850d5e2aa353c4c224a3898b3c4e820bfbc96fc0c4ca7ace4b23053dbe9e4f69a55457da49e889b9d3429e6a29d5e57c458fe162616ea381b0c55cc300aeafa3de6aea789815d7e578a553d5e9ef3a5858821d431553c4c21cb9850dcc96bd135064916973944c7e2628f2728e2a45ba8e3f1381b0ed67b12d12da78a7a9d5eb3146c391857b142cd8a53d5cb2b0ca78b3abcc5e649e064b56b0a7afd2c57d12c314e52957b595718f6ba5bcc9e93db9a5b230c3a58f330c61dad421ec50566b7ab8c30c52256f6b81d1e268b)))
(br 84
(br 144
(packet 7 7 11 0x2be8224f4d15e5364ead1270761c0c5c94b55e7a4b69e52c3de834d055d3dee45dad6e52cbda974d296093b4d969f6b6184f606ab22cabbdc1728b5b8b7ababe8f1315e29d8630c2b74149cfe3a28e3dabc2ce96c789bcc31e265642d2ab96d3e0e40c5054a116af132715895ca09fc3cc7b57a9e9b23)
(br 88
(packet 7 8 12 0x4956522f3d125a59179ed048994152898c6469879cfe623ec3364679a9c49ace9f41b29850d313fb5bee322972532e46b3151a6324ee3ec3cc3db4e9f4112a0d393a567a49c8a9671332e44820daaf206accfcacc54b22961af1dc2a9b4144ce47d95b1e612a7b69cdcee9e96b3cc69a7acb988fb091558a322d6f130f38e93f26ea5b2e6244c6991d53c7d138515b89cf6835d)
(packet 8 9 15 0x9757448d2f3d1ee819447b96b9faba8d1531f7599ccb46192a45cc362865c1c34ed634d2b5d38b241a72512a24ccac33d87b091334f677093acab67245c26ec3acc1d72034ed7271a6953dcb9ae861d2d9b3714b044e16bb6b20e1e75db5d9d863ce3b3f22e23b5353424d875911d7dd6c2ce261873f7b9859339c0a8491881a270a8c94b454335e7572461eefb5ccb69e33466dac7b8f79cbec9c94d28ccd49c0e3a0f7a58f734ed27b142126a159ce4a7849d3e72126b3abcb414eb33d9675ad578194f22c29f6b51957a5aadee5acc314f2369ae6274127ea5849b4ca5bded23dd3d0b7899e75712355e9e5ac53da6f3498f765b26ba113aba2466c1c9f8f369c662b31)))
(br 88
(packet 8 8 13 0x3295e112c73ec4c1134753d8e16ea157c74a7a2640d5e3ccb3113a0a25a6b908b4488569881b5c57863cdde71d9fa44b58ab28e4f64648c3b9ed1644e8303578cb29655abc528af8ed042be3a22d4aa124615e85a0923206aed04b29123a898a115a48a2eba44e9e474b595dad8afa5c4e8279638aba7b1320e9fbcc578a7489131972745c8da72129e35ee629eb78985faac2e74b89c0d5e08b7d9848982492d4a988f70d28b07d45c4c89abcc2a12465acf398947156af14f15f4bb2a2e274163848e2629eb2af0de1475f458f37d83cc9d96a513f1bcea5283f9c526294659d51640cda27229f2330a84a7913aed050a26f2753cf2b969c54578f348d46599031ee5794715e7d81adc2be4b2307f5995e31caf266b6f33d857c0c69892d655ef322e6992757c8d96cd)
(packet 8 9 13 0x24c7997e2fda624c29e96a31535f881cfeb2d3618f357c542d67b24e06cd2061162065d55a254211344aada634c975792312357c4c9b82ad133915961c1e06919685b8916197b49c0c40c1176ba394f59c4d260ab5f90453a54798bf41d56a148b1c899e615ea7918a7a5449916ad0ab29d2a1ed0750a4586d3908af15eb315e698af15ec3539030b31673779d6d267b66b2455cb5d3d9355827f4753d237319629f412862b6b7d814e9eab1262e739458bda4e830357889a2444a4c9a8eea114653c44d575b44a44919234e69e48ca550828c81aad133915961a470748cb4a689fd660e137a6c9d13c093924713a089fe0663150a753e2625b4f1079bc0d8626e53c75e614f83b14a791c85a615eb32621672da08fe2dc59bcc81dad2624713539ec7b8d349b2d9ab9))))
(br 144
(br 145
(packet 8 8 12 0x8dd8c8daa43cec633479d8cb2c90f630cf32be04a78cdb28b9d341ee26f30f363aad5e29f078195d4c450e3b41658b90f6d308e9ed7ef30b5c0aac58d275594f536970331210a6b8d766d8e821f42bd32715ab2e7ab1065a5cadd66825040f75ba0a7aaf8994f2262beb62b765a7d042b6b9c094f818b117258c9d973da68504ab5cae6af1620995794d45d742baaf5a9fe4ecba1c544c65a14f81a376911b206aba7e267a52d3d31343ae8c30a560a645582854b4f98c6eca0b996a2c5a68623659cb5829919220d522b6b1ad2aecb5728eaae825cc2b7134588daa6caaf29f0327a30e4ecb0af648835cd0354c74326cb3114165ae69ac5)
(packet 8 9 12 0x57adc206abc4c81ab615b57ac59743afcf4ab9579f95727a27b73a7ade36f715e126b515d52abd625ac7b1663ded6131b5adcb3458b10bca157ef755d5e262bc1e532ab1960ab9eda4abd35528b18e459270b5a6abd962bc63acd0755ac6074711d045ae5665058313ab84991c7b4755e11babc7425d726488dd5ca183c93d26b98e8af1675789d04ad883b2d5e32ec622cc198957182bf14b0853ba2ecac71733b94b5fabe2747588162b356825e835b659875915956d4729d67138f97327e60ace2bc9eb054e50c49cfd8f132d66588fd0c5495b9f97ecdac91f3044585fd5d82a70accfecac789d049e84995d9650c2955e56e7ecdac88b2822b7599fab4a5afc2e6afa5cf62616b498c32336b50d944998ecb98d1e2af3))
(br 140
(packet 7 9 11 0x1310abae47d9e68740ad446c8dd5e62cd1f64e45297b3179b0493a6254d1766821d265f4c4a59f64c5961e75753c5c29efbb98f3ad8fba9c767224e22e3b732f303262f3a3ac42bf7b061aae7f6b9c85ae9a34cb3abeb71d79c7c4b68e13da3860d2d4e2fb415ccd69e15753a82c125a30ca72cf6560d1e6315)
(br 152
(packet 8 10 12 0x44d473cc22e7233425d9af313948848d227d5ab2e7ab11179c89191796cf552c509caae262734746d9634d2d2362a686cb8bbdc4b6821dd2da78cda395723a8bce491cb449893699415e9176591b45c89a36bd53b345591b8bad67a24c4b94224d7f3f34c7d92d32d9a53cf369c5e2a16e498b54f45fd1d5713236cb17ea785b8b54b54aa38d816aa55fb2e87177bae40df41057d87439ea9c4f702b12b72d7d851bdc9694d16777abcf636139329392268561af4a088bce57a4e466a82bda3ac42cd7215747595422965ac52725c69e53d572ae44d576b2af4b9a83fa2458d86a72b72d2c6aba9735052d86a75eaaf6ba09132fc8397eb2a843f9660fe890a350b0d4ebd0b32fec656e732da3c55e65d453eca35c55b0efa30ccda0da4baac4b482fd6f8dd3c79957470a3a7aca2868b091b4a8e835b96b1646c1)
(packet 8 9 12 0x47469847c8d4eaf1178ebdc1774bace371f14a7b83dc8d571f655e3af766da46682cd9b1f45c6291b7ba3f1d9b88eac462ab53d023d56d758ad48d8799ec69cf5628fb36475d15b59a26166cd44c24b5944d572344854cf513629ef2d058dcd3f4b68e4b67a16a8914159b342cd5f138f866accb894393cf44bbde2e1573f16e61a2e3dc5ae271f55a24448c55499aa1044c0c698ad16a8955c4e3e1571353c30d9a897bd0459857d6c4f67e32c6bbeeb6b7318950fa24d12b5a68d319ab38b88923f350fa35d12b50914aaa556b18e85991262cb48a8ada263e14f3d2361868929d931fa68aac7e6a16b2daae8f131477d869a85551ee30e2a1ef1b57dc45c5e757054efa7f7d87dde5752e58b2da7c5d8339)))))))))))
end OMA.W315FirstRed
open OMA.W315FirstRed
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro r h108 hp hmid ex0 ex1 ex2 ex3 ex4 h3 h15
  refine closed_to 119 (by decide) [106, 135] [120, 153, 157] (by decide) (r_init := rr) (b_init := bb) ?_ ?_ closedNew r h108 hp hmid ?_ ?_ h3 h15
  · dsimp only [Bit]; decide +kernel
  · dsimp only [Bit]; decide +kernel
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl
    · exact ex0
    · exact ex4
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact ex1
    · exact ex2
    · exact ex3

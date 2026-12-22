import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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

def rr : Nat := 0x2000000000000002000000000800200000000000000000000000000
def bb : Nat := 0x7ff500000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem closedNew : ClosedState 218 (rr,bb) :=
(br 100
(br 120
(br 101
(br 130
(br 153
(packet 6 7 11 0x3d5ee0c554bd49b24eb94b85cd1e467b15a49cad7a8ad2631d2631f0774492f4bc9d724da4c4944bcf64e51d4d31492854a3d8b277a9574da7c2633991897c8414cf72326d7226c939ec4dc8d6287)
(packet 8 7 12 0x4f49893197c8495880c864f1d03fa757227480c8523b3929293214ac438f513ab93fc8e8e1525884e9fd732f7b92347c8e901abcb4ad92f9592b8e901919238f9fc44a3e0fa9f2c31d80c85335d12d0a6b142b53f01208c5062aaeb75795c84b392d3f4d7a5c8cfe2f6ad2ac35c5d6b67d558ad2e65f217bd3c7ca1a49c3feaebb15d3ea634747e424a42c3577cd1cff0aeabe8f231af1f7e96f04ebf6df230636baaf918909117fa1ef615f23a5d1ca3859d1dfe8f94759c1838f4fc7e9647eded731e24dae177317fd5cff250b362a3e18a7f062a7cfe1b5264bcaeae09fadb1418b5b9ea4c1f40faadb4b167a8f9b64e18a28a591cd5b61256f512629a9356862c9d1f55cf497cc5ef09))
(br 136
(packet 8 7 12 0x1211f62aafd1af2556ac4495fe48c90cdc4988d9127d3abf48d8fdae909a2848eba7f4864aad58cf47da4a0fb7ed14424a3d14ff2556843d4d2f7aca41af3d4f87eac47dcd44256345ad8a5c96471f054a3c93a5cf628af924f5b4f8d72e445aa4a094d47e4a25c8d15b9b96da5a3e9f9e9f64202364691579ecab07edbd124891f1253fa244d4af31964939663f3ea7c3ecee3387db5e9a07d3fae47db5df2935892304589d31cdca5d9cfa46cf926f23b7cf42c458be67a930b12bdf252df74743b1427a753e8ab29a935690d9a854be49e90996d6c58a1c9e91f84aad8a0ada6a4ca4aac54cbdeaf7)
(packet 8 8 14 0x2bc872f27d9ec958b091ae8dc344d6de1624fccd270d7928fd58c7e024dc6283f50e18a80a1e967fb3a3f410fe35e3f252b6b08b0c9cb38a6d74f96714c4dae46b892ac3674dac50f3386c8c3d97640535908bb1762aa4fccd2315799cc53b0d4a93d0feb30fe2ceae4864f011f29b92355e023bbf49181b4fb3735c4ce4e496469d328d70d799be44953f234ac35622b4489ea2c4ad3e847d6c98d94f554c3427b4d5693128a1ee8f4d808a2cbc54cc4569337ad361a931727a8f5a6a1a2c44f6ae8fabebd0afd152ead84aadef1d28a9093d494a79fc021a7e7ac5a0890e2e4abb23f270634f99705994d0e4f53f6f0ad4d9674f3f9254c63ed78d826d82b12f412a56accf99296724e46d0eb30afab8faf99eb1612ff)))
(br 141
(br 139
(packet 7 8 9 0xbb2b498935a48adac8ec4bc98a1abbb0b2e532623361a21b499a8fd4c45ae5f0daaa6c21c56d04a6c85fa0cf4d9830d19e166b9a159b1daa85784e96536fd2d25a6834b1365685995a4ddc5facd2d24c8b356c864b01)
(br 107
(packet 7 7 12 0x29b3d0588b39ec053e2cc3d84d9650e4f94dff2509f569235784bb14304fb0d5894f132a7a1c27a7b26d5a5992558bfe522152127e27c9b2d37fa7c8c589eaff809fc7aa823d52509ed75eb317fc7c438b7ab5fe08558c742b562476de3b246162ff898b1246ad2996d3e10da7c8c7a95a58bfd3733)
(br 147
(packet 7 7 10 0xf947c47ec2495099e92527b09b9b3c7c89ec242ad2a1fecd1fe8959c959f8d292ac92524aff4267a13d8489580dcd262aab0a7b0909ebfd8b2567da44f55612547dfd3e12eab2029f5992649409f23d2a5316266ace4b6126a21a3559cf59f57)
(br 155
(packet 7 7 11 0x4251102150e7d7e8af869fc1f69a93246c514d5894d9e89d484fe11c4dcc497499252d221b414f6de7f91c051f1fa476025944bd733d23b014c880acc4d9f2879289713532a7ac508f6693d43acc434f626abd43a6e12cf)
(packet 8 9 13 0x7b0a67f23d760a6bb0fe7b4dbfc59829bfd8a2cc59b14fe2422f662ff445762ec90e2c5e85ea6d773104daee6227a7f2ed671d808c51768f034aed2a3144a9a486531622c54a163252425dd35317fa6e669f14d09980cc5369311e23c4aa7ca60cd3e64a48603611fa214658ea534f13e4a9253f509a9cf566cf0f55d80d25399be61a05397ccc1ea4de0d9b0117f18af508f3dab44b5fe9b99c4eaa2433310166a1a89156379fe43466c259e9b1fef598898cbc7abfc7fc04485fe26652bb03ddfe26474ff2437f2987ebfd373317a429014352a2158a5548ecc50d4db3e9e18a7f0993184a98d3ebb0aadee025361a888c518a7aad35d7f8079849ed8a2752abd1099aa159e530fe0de7f55842bf4f57f89792abd13529a159e9b1219984ac8576267214ec4e7a97)))))
(br 151
(br 86
(br 73
(packet 7 6 10 0x33b5c8b8339fd2aa52125260a1f7457b90523e888524cf3382a96b620a84cf41af0d528bfd6c6782a2f3323a106fbb0845d861a4243dc751ef7a6a7c3982fda4ce264164fa998ff5b20cf614a2587d2797c4343ac842b633829cc92474590521293cf481a82073b4b16132921a58d6910d3dd6e0a8bccc7697)
(packet 8 7 12 0x2152e35c3fa3e974d91f13614dee8fa5e2e6f2667b806186c76b6f74791f0b247daeb14d82f521abb15090c5969fc1f53a0f2bd113829f58b332b71f2a6a783cc745eda4a617b0d0fa0fabd47847424e7050fe90c46b6f74b9ec0fb573f9090aed5d213d8ff5b628bd414b4a2e44e0b4d0939ec4b916a582d6c829493ea2eb11ae33445c4bc16927d42a766635c2dc5c35e675b8f8fb08ecaec2416929eda48490d10584cf496d863a58505256a58bd344787a9f61a4f5092baf58889ea3c5251f3382d6dee9f))
(br 77
(packet 8 8 12 0x37a5c7ca2e875cbf421e2615537c362ec10639ea935e831c96a95329354ca484889172fd998829095290544a66621ae266d745cde9d60c7c434a4aaa58e7b112f67f9b81f5eb1103ad153384c7d2e0f594c24929331f61a0b68f2947a9e6131f638515823704e97292868fd0a560c36ab338bb3c2760a3ec439f61a1fc1661a970759e8f99299dfa4149508f99d9a2752a4cc66a24fb25037a54f64cdae4f533439052951f8bc3582b11137f8892273d4f8aac4cabb3d2e06f60c3498c7e2ebb)
(br 92
(packet 8 6 11 0x22c7b4bb14105499f4fe3ecf63dcfb47a740b0d15f28b3ee6e2423ee8a938f8bb2428b23e5d9ec3f92145a4eb6a50be10a8b21a5308b4297d2e4f4bb0853da2e2243790d3d9494294e66974e95928a909653d6b30d0cfad845cdf0d9992b8fd254afd2ca25c21dfa65aa80ccde448852f4a697828fd109b08b0a4dee33c5852665b2849996ab1d09323c53e43317b955089beaab318fc144ce3a1ec22d9e8f4bbd54a99)
(packet 8 9 13 0x1f4445ea1f61af721a11e9f4e90d49aa40891f61a7b5288913a4ccca44a7d82b11059499e19e9f5d895a4c4ad27050f633d3ebd1fe23e2608998c7e2e41484cf5eebb4c8b107b52a3c3d5063d43d61acf4587d17b3d152f53da5c1fc2d8a29d5e93d1172dc35629f13e4f482c7c968fa44c352e435ee8baed8295042cf467cad3e5d8fb0a2be67ab10a2cf484b3d3ea91761527d2b656c76a9c252e3d47ad24299f76147c55e1244c15309b0d15f33d27227b8196aae4853d7d896a7b5384d6d3e7b0914f87b0f69f8487ba7d760fa530f929c943d68a181329c67a0bb3db0c25528f88820cf6970f599a3e9f1134b89707d2ec4d3e0a68fc5ca4a5d4abb0438693e94c438b4d75131f3452273d33a253e10a5310a894bac5fac5))))
(br 71
(br 136
(packet 8 6 12 0x7ab3c92ca47da1a0f64fab64a07ba3c8deb1f0928433db3c2a49192b168e872565ec5d91d67d8c3d59f57848f91769f1f2cf17627d9e67a5891dec67be68a48c95a4a28f230ff92d158af943cf42af092521ae7b27e4a55d09ad90d8a2976728e638c7a2c955b125a3cfe3e25b3d0f99ec945bdea3164b475dc4c8f893c7c55e8e127ad99e1211333d1d7652d278fe6d3f0513f7aa6a2cef5145adcf51fae88fa9449d56156995cbd42155649c868a536cb53e2a41a50a8f9b442a1cb3ad29f3eb16824b45289f4755a4b58b6129a89a3ef525a8fcf6124342b54a67c75f6f7)
(br 146
(br 130
(packet 8 6 13 0xaf31c808918fc9c126bb5489b2255e51c21d8b275987a966951520663d44b155609193aaf6119a335eab99692d29128f099ed742bf23a5856d1e674912a44ed23346ba7466ab4c247c8f97713126152654ea6cee47e4f3f3dd9416c918569de674735ede18333938899ed012eeae0bb3bd5d364cc2b4b71f24c4886945b1412b33a3aaebb33a7c558aed1c91a7d3a1ec9f967475d82cb479f8b4cfe4e7b10d3091f93a95271d28e51e2655c15f4b49ed27d15309093ab8af295fb4762862aa44daee66f9)
(packet 8 7 11 0x504a29230fa33ca648cbb33d9dea9508db285996cbb4ab3491833e4ef54a891abcb315e9d0f2ad15a584ad59a559b1d1f23e6962a433d8aff1671d1525e4fa2ccaf46be67a1668d1665d99eff02555aa5498b367c759b092c291827553270fe59e6631e3f23a589891f52a4c59b3c4cd0e13ed747c4e95b01308b367c8d9b0d28e1fb4731e4626687052be6661f4d756a7c91a3eaf4e899d5c2b666d71330df3f7f8af7cd1d8a1128ea7c7c8f9a39dd7713))
(packet 8 7 11 0x11f48c86a923143de47334fc148f9052670d4e91329a4153b0d7bc746789d4161a3fd4728ebb3de2616980c154113e7a89b43886ab60b33918ad3d4969237ac4c4c6464cc99aee27051334e82b64f3382c367233c13b0599c347b8ff07a99d3f335dc4eaec109ec163e23f058e880c7428f013f93d4759f23458c52571d2ae23b575dc4e82013a9b43c36cf232471f0bd2e221d36b913ead4e87ca7d8a25c4d8ee9f5dc4e6619e89c75f6fd)))
(br 61
(br 136
(br 181
(packet 7 6 12 0x55d270c590b3c31482d26422c25155556ac63a10519ef53eaccb78a49f421c473ea7512c5049a944853e7d58ab64b47121a58b789fa390e261717cd147e95762c85ff3d0fb7ea4a49484916671ae52a4d5a1feadcf44b926ad0aba49268962ca44364e2b6f51eb1d3e89e9f49bc9d8a0996b8faab090c4c628dcfa2fa7d5af7)
(br 171
(packet 7 6 9 0xf5121898f5315ee4847b890dd55b3ec4e7b410c5589ee0c57bcb6264b496c4e7b0920a679790a929d8562585050ad598569f4a6b17f8c7ac43ba244856262a7e2641430ac42b4a958bfd13948c51f2d726eb324213e677cc4e7b25)
(packet 8 8 13 0x15b48c9e8d7828d73d5ee2b63b1f1feada2c33d1fb088faf67a47caeac44f60af75687bc9c6787bd6d2e28b3d4f8939ee9f29c7dea2e3551555163e1ef5b5a64ef50f796d848f9225ee5a5ed37a2cf58b0913f6ba6e5bc7fcde7a14a86ac5210cfb6d2c54ec2416df2727e90b5c294893d566485054d9212c55ac78f82b6f62b6465e43e8af91dee3f5d191556f624391556eab8d7c44eea29727c1814e8ac5b7d868f250b1b79264949295f908a52b5631f6392119e24b538fd2e6e2b44dc9ed7e42c57bbec9f9f6939234867a4fc86c849fc9441521c99619fb1caaab7278f90544cbdcf42c4ad8ebec90a8a14958b14bd9719fab6aa4857528b6f0b3a2a433fb0c968f7f)))
(br 126
(packet 8 7 14 0x47c80c0c599550ad82c94fb8fb1c438c756913292aa9f51f08fc4c49b3447d72b12a9132aa92c142ac9f58c74faad1039098b47d2582b14ef4728e8f92947c89cb6de404a7a024de536981b5c1473ebfc94a8f039084fdae51eaa51e9f038e8629ae4946ba7d074789dac49626057c964689b14a64751f1135dd3c474fa8f98b253b92315d94c7c5be470d19a90c766e55459ca45ca1a29eb98eb3c82852acc90a0a9b929f71f6387fa756f11d818c57f9fc2aacd41606932028293f92c7daf93252137250d780d3e3a4944ce7f057f82bd479290c4867a25ac5a08b31de4abb16d554c54b8f94fcce2757)
(br 96
(packet 8 6 10 0x1eead1ae82c3499a5b1325a0feb38290114a4dcce1b23113968a2c4d9a44c7bc8dea2c45dace0a28a99c9c2df2799c161b3919e2b4fa598cf15b0eef94fcce1a1febb20b311af2989d5c4a6962b42b443acdfecd848939373329699863d2e3f238693307cccd3e5d9dc6690e2ec4fab4ef47010eaeb14fb5e2610eb315b33179b7ad327099a6d3e26cee1367786d5c0b790d629fab853e464fe3e9b27ab33fb5c5289556b1e0b25)
(packet 8 8 12 0x25299c4cf51695d462cce42027d9a3ed6e4f33868bdca53389c14819ee5842cca2c86c2b12c2f7898adc4e3e44c2de9dadd351f27e1f4b7a7eb6f786c7482a3e89c8c5d92312780a133d177137a87f883abaed9a1dcc713622556107575da541218f9f55ed728e5dace0a33499a7e9d21a1af3f4a93314a9520686d353eb10a6bec9fa5499c359a0951f9fc1954a9f58a4c49e66599474cd0321a4cd6190c9e9a0df271fc3ec7c3b89b6ba4e7f0510118f6f3f92731e662cb4715f131fe7e1dc9b1524cc52d1e42c527a1de4301a6bfc4368a267010ff05a38969fdae14747d66b163c8d5b25))))
(br 51
(br 126
(packet 8 8 14 0x92a9f2123b0118a7dd1c3e523a388bd9d9e56e3e13e1f3674d87cd9ca72523afb0c54fa4a056ac53f618f88926c66a7e0317a2848e6b4f1f32545e5b6f24647df62ec59d66cf47e4a26ca4c849084d93f4591c7e2f630c52ee0a27e2627c4fc1427e0b23b38c52b456a6dae5b42140ee3ea55c88fac58b612468f92180a6cad8bccc13ec516227a7d27ac588bfc24df628ead418cf19f6759c0e42404b11f6938e9470f9b3ccc27df24cd4790b16262ecad19ec50cf14af962a0c4d8b14489fb78b127e970109b2b47cb16263e693338bdac406420b367d3e3a24c1631d59b3e4a495051759e867cf533117f89b06929aec4d87cc951251d5a1f4b35d82fa24998ad224b6b162a7e26226c518abb15a62ccc12e535d95a33d8a27cad5984f9f41fc66a153eb34dc062f57)
(br 96
(packet 8 6 12 0x99a5c5891719e4922d2e1dcff0cd8bb3d761123ecfe3b8e64b2025896c8b88bb364a44c2028929c5e623d445d4566c963ebb4fa548baae4491f4042960aff02cc4eae26301202438ba7d7611f1f64a224415719296602cd58a6c21c91a2ecd1c53e0b655d369f4a827d9b1719a226f52724968acd4fc7d124f421d3622e1945392a253ecd5884bb344d90125d9a6f1367a88ba557a24b0512a405131766a7d76b32024b90147c58a6c8f8aac1666973789708fc95629b7f847c8b9173ca6e027f11622eb30b71f66a248489e9b49ca560a22499a6c5250a1fd36b304de4e8b1f92ac53ead)
(br 136
(packet 8 7 13 0x9b29226c9aa264b0508fc267abd08fc257213ecf59bd44b91f4f84883e4ef095ea7dee2a493acc096b34f994245524b9271cd3e53438a6c5c0fa9f3b87d44c943e68a0975723e9f84cf562c511d23b255290512667cf57a09f5da6c678b21367f8fae41f5764759eb37aa6458a3e315fe20a58ca4f71497ba5c51d627bd348291f58d6d262944142467f928e4fb3d07d90921052c5c8bc84fe295634da39271f721adb14628fb52a471f08b5283739bdd3ead)
(packet 8 8 12 0x20a93027d9a894dabc4748bda54a206cd23af567882a2e9f29536bb13e0894aa7d7612af567acc2269f8282bd8a9f8b8f526689c16b629321105a492189ccc49845e268b7b8a4c1482967429497ac4e6769089925175b4b91f03fc158a8fa7d661474cd63050f78bc4c8ec7e462bc2547f81a4c4d8854f90549ccc14d0a405051624fc5cfeb3126416660fb8ba0a9f628316429f15e22d3eff10520b214f96213f2180c5d12404829051f648603173fa7d674d0af318a3a027f29616e8b1f20251c99c143b965637f4fc8e4aad))))
(br 41
(br 171
(packet 8 7 14 0x2bc3155b333dc8e83bb35822bc4b9ef4fb7aec15b334b9334d84db04735d9bc2028d3f9172428bd852e09d2c52e2c4fe9b11717262c4c80b052ebb37bfc25484ac48b9cd2e2941fc778bb042557a1fc978ea657616311222ff21a162c12aa5569efd80c5d36cf062bd456c5d2e294568952b603173f81821f1cd2f2712a66c5d9e226c522644d174ab041b92b60ab5ee2cc18b1342c441de2e598b36bbf407766c5d3a589664cc4e89d58c95aec122e7e8928f7869de261fcf739ab4b633c5295a80b5d363145992a99066c5d6612e3bc4c26a7f5e9353bc5d2ac15da7c45c15a9f4bd6d8a25c12f0945d0a6f588c12641f64a256267718230662304fd95c5d7618a77084b14ef1102c58a7788bfc4a862c252f272571767889304848ad8b9cc4f9826f1175883d513138887d609ddeeab)
(br 181
(br 136
(packet 7 7 11 0x1250c592be427def1d2920f756a7e3a21cd7929254364e251163dd2e26d9e26cad0d73dd0ac54f8f519e71166c543aa41169f93889a7ccf4b8d7060a1c42a7cfe5159f379e8679fc62a2635c3fab5629f2aa678c158a1e8e13ead0ad4fc7456a1b277b9f45995e438cf3153e242c5495f20fe7eae40fd2da7cfec53041ae52c953ead5889ad242cf4593c35ef17)
(packet 8 7 11 0xbb2bc5da945dacc66a2ecf20a8b88b9fc8bb15661bc474def71ee9f22694bfc5150ab485edfcaada667174b86bccc1ff37297173facc13a58a7e3a50489a7dfe2cc58d1e2f4d92ab413ead998678cd1f562879287a87ca5c4fa2e67278684350e4cd2eb13de261373326a4060a26c4da961ab10a4a633366931829451362b49b5ecce1b390faa5a8a49c09b66a1ee34580c962ec102958b477f8c50aba3ac60a1ff374b8a59fc25e27336b8a5c942cd5ebb1354289ad2ede7f33c2bd8a2c4c54382bdf2c56bd1c58886a6c4356361a68516cf0d0c5c8d244f937557ccce2efd))
(br 126
(packet 7 8 9 0x48c6789f91ccc5264a3f8fb6792399a1c6292320ac592862a7e662ac559113ed3ec543d1c9094789a028f84fbfc5cbe666d705dc968e18a56647390ee4bd163e12327c7ec635cab2c23e64a7118b1f4b4096853f8c51238fab4ee24b0143d16de52456d9c56d544345cbe6264342961b411726295b5558d866717)
(br 136
(packet 6 8 10 0x89a7d2724224323b3cf43b85998a60ac50e16c90a0aad2ec2de7f56b1456c753f47093945919dd560ada2ac4056a262717a2c8c4b9273bd6d3f1f0b148d0e3145bd3e87a3842ac62ecf)
(packet 8 8 11 0x9d15e0cd4f96d768923aa522e40466c5d2acf12167976b309f528ab27c62a9414b21a38feb3a680ff1f8bd144fcce4627c3eacc4fa462ad1313eb3a3b142253e2269f1626f4bccc3d5fe3fe471f9cab49a856dee5a2274710d80c5e8a51d459386f21a9f2aa416629b22e25e26d799947067c352f1f086c5e8a22f470ab3bc7ef61564f9dc67a1ede5b082c5e8e21b178f91f1ae8fc5ede7f21a25e2e2ab0d2468be9c868cd15b0d8be46ce21c7aa7c7f85552b0d8ba5e262ec438ad4fc360b339c93924e27c8b8894fa54ee28eb121acf43d14113b7a1d361dc3749d3f3313e28e86c8d0e21c4ce1a4b60a9f6b8bb4044368b1f0b16b99a968a6b368b6f8b9fe4ac1)))))
(br 171
(packet 8 7 13 0x931267bc246289eac5ae3d5ee7d1364ad8b170774d64a2acb337858bfd110b958a6b1d3e8c52cc5b0cd80a6e2e156173174db3c35cc5ae91786a948b8bb89acce2fd1722adfa2ec9b17649411d772b498f74a43fbd5562ed371d528ab20c3f556b921227b1d889fe173018ba6d9e29442a544aaed669914113311558931ae7b89bbde9a9f18a498f73faac13e7f58a6d4a22e9f10ab123a55858a6dfe12126e4b018b9fd66ad03bc5cfe203175983bc94b35581f562ab1fe1fc46cce2e6f222445fe2941fa7d80a1ab18bb3d360ef0d0b184a54185625da6c3f932d707ba15ea3dd5b1110a2ecee405661ee6119a5b569310c30d066cc430c34ef014dc5d3ec1)
(packet 8 7 12 0x5d89b415271d22e45d36cf19eb31ee0cab98285cbdccf7a91313ef727a5141f53f4d28b3d32ac58a3dc07f52ae5ef1d4cc4463827d4a87628ab2525049f62a95ae35c6bca490a2ecf4d87d9fcd70b167b1c42c5d66fd1212e4d75589b22e0fa8ba3a7c4587f45d3ec5156f71215782c53efb45cfe2669f9fdae1fd377ba4d4a45c21ac427e060a3ac4fa80c9480c85fe0b688ac452e4b018b9fd66ad1173f82ed164fa54458f745d3ead2f86b8ad12a56ac62e9f418ff45c5692a51c7d9fc6bab64a0cd0faa2ab4ff478bac4bb5987f9fc444fed705f46b1c588b13f8cd1636f99c5d36c1)))))))))
(br 122
(br 123
(br 136
(br 132
(packet 6 6 8 0x4a454ed26369b270988fa52a7d1e31c59d3e8f3dc7c98aea4de8a2f449847a7eaea99e87b56c478cf5ccf463cc6bb2f)
(packet 8 7 12 0x97a5c0c6ab3ea3c43a5e5349381ce1a559e672ad4fb0421e5e2153e48ca4c9ed2b5272137adc368a4dd4914d5261efd2be3dce63a16b6128b3728b3d1857ea96a295b9cd265f6b1529196911f1f0586ce5347c8c93e6d3e1975b01f54e43478f71fa98b918e0c7a4a3d6a612465591f7e8ab4c56b018e9491735b09f5a88fa7d4ec111f23eb586853a1c65a4d7263d7c2e73fa48a711eb514a60a26634b97d7447d7a868b6c7cbcc34859c810b4d4794955b14adcbc4dcb3c4d1f237e89f10e2ac6352a3c4191ea70bb4794e6712e4bd1e2b69750853a3d0e49d2321447c7d567d60845b1c80a96a725e2f94e224bb47897a3d06295969310a2bb1f214b65da7c9383ec76ae49d9629a14ebb1f042a7ca72347aad6b41))
(packet 8 7 11 0x4b85b5951f1305b849574cea70d3f401ed2e5ed276184ab61b2f24e13d84c7c94a3e28b1f84ab454ec731978978b586c9c96c040f6ab87cc596262a9aac17d1e23e129f02a4f75b9985867a8f84c9c06d849a51e5753108347c253e17347cf453cc65f1f60c142049f2acf643c26735aec05414795d20b3321e19b3182b06724ac0f68f2ae3e9ec044e61f330ab8992b306b3c4d1f417ec8c2ae9e246a918e99a16c24341ec86b3e736120b3197931098d75530d20252886d041af4f96c069a43c80ad6629314d879310c598c3ca6c065a43e722956aab658c54a4b2d8405ad35020f74d48d1e9f1373eadeab62d04a793f2df23a085ccfeba1735d99c05fb1d))
(br 128
(br 102
(packet 8 7 12 0x1ec84a7ca2a467308fcce1e2670f7c93391a3c8cbfc878a2c9d0f7c9ff572462cc4a90599a7dfe41496c8c49d3eff5689f1762aecf41c6433d065063e5756982c9cabc251f251258f89f4dc87141173338ca5c235722ba4f914aea826d47a9e46fd1334b814d8293a7c5a95d8facd1227d2705399a5d7613f252f73311a4fa9e4614f6b4cd310855aa672d7cc6c5c92756892c9e3e11b3699c775d94115a5063e176538dcccab850da44a59e6d93c252e1ec94c8d1f46d36f3)
(br 130
(packet 7 7 13 0x48c988bc9b51fa2b04a292347c48d3eb5aec442ae7a18da9c748ecf56a4f43e40de53a3cfb692dc94ab9619eb0407d53c74f992ad6ba1e66095b88d743686db5911a9ab68b2711eab96727e4643c2de7f4ce462a455a66f928aaba7e1f4d16a099a79fcb591d8596152ff3e5e62de9f0feab16a998f93fa3e4b2d)
(br 74
(packet 7 8 11 0x4747cd148e8cf574f94764eb5132267677ccb509096a649892d46ad5fe514a6cb5f23e509ac896cc67b1b0f947e8a0a78daee965744fe827cd156a26e5dd2e5a26249d767b14e46d76418a7368fe9784bcc9691ba58939cd1b23f2328a9691b2bb1fa5bfcf61762ee4eff4f93d2369ed14167a2de6328dcb5f2c1)
(packet 8 8 12 0x29af917d2fa8d1665246b1d8dad42a654d6b1187888d4e375d2362670f7cd14918a3c8e1e25ca71ae9f54e36fd14179c24494a494156d145d9521f2ab5ad76228192529c7c87f35c79a9d1ab515735dfe2a4977cd74539257cd163629d3326b2522353505fa19e14d2ea0bce134b21e08f5ec95451f254e4b5d8d881c3cae95d798b51fe6f1b6085abce120539a636f30aedbe36b391b504f3237e89285a9832779c2448ed27e8a3d76230f13738973938a6dbc4b94f692cc6a2ba4b6ded7a9c6e7a3f41421b54f6993bcca6a123ccf916a5f96853bcd237ec642df67a0854d7422ca7aed1429e4aa2847be6bab593c445ea124dd6a2d4b31564dcdcfe3f431836aac867d27e938fe8d53c6e9687))))
(br 98
(br 67
(packet 8 6 12 0x15d2831304cd856a0c3232665ac9e1a49e12cb097b3cf94350f49893c250f014d9f278493d8787c85294ce7092ea2d4ef321e44e464be5207b52bce1229c89bfc1222d4c30db390f14a5393dacc34f323a0bf489853d3e523e4979fb291f309b0933055ad4ac95da794daf3d98c6c5264e43486ad6720a92369ea153eb514e9391b9c8a5ae432985397ecbed621ab7bf53da0842cd49485536bf4a2aa624e8e43c9ac9eb6bd1291f32fa291ba5cf61311)
(br 60
(packet 7 7 10 0x21b1b23b292063e61a1f229c99a5ebf0d9792916b2782ce454a4e4b853bcd1a1b482a7a55e535b97852cf51b7c90d12f9ec144c8f346847af50d97ca5230902da65fe8787fc6c6591f4f6375d5a886c3c4bdaf1b9c92b46c2ecce1dd524348dbe54ef311fae8b33398d15267d5d2e46c8b53cbe13310a71e73d87811e8d7cbce1229c89bfd1d0ff4b89ea3cf353c8dfb41)
(br 130
(packet 7 8 10 0x21b390cb1027cc75239cad47c9224a63f0914b8484768e2ac86ccc832d0d786847c765ab54259642484a9c3e4ee53aa5e731079d6cbcc9e720db354a412f5b9ca6a51d7d98af40f697ab8489b425c9136af4a998cf61311)
(packet 8 8 12 0xadc4682fd111599115a93319d41283117ece40ff3719d3e1fc7c9cc2585092c8f399b43e5e667a2d4e2b6732aec288dccdf27b03da84bac344ce1b85948abcf54588b3d2f090bb1ff5b283334f9293f427e1311a38ab102671fa132aba09bc14aab56a2c7e8b5246722444fdbc8b308889f29f5d87ca7d528f5397123614f6b88a44979f21f53913e6d13e9188c245c6724752f426224343d92dabd6c7fcce82fd4b9291faa112984c440a6bf6229ca143e51f094fd5c7c8f945823d3f112128b7e8fd2127cc456aa70812489e85e9f68b11252a09454f6226d84827d43392b627d2f84c44ac923204fb417ea5cbb13))))
(br 103
(br 136
(packet 6 8 8 0x1f4c13e44e6d64e486d76b72f25e2473d14e0672ea9d8f2faebf494a3e4dcf917a5753f1f9e94b0cf4716f47a7c4f4a3d2e4af989853d155b145569612cf455eca4b3aae9bcf65f09)
(br 96
(packet 7 6 10 0x43450b343361a10963a5d5a7b1338c8116a563c66120b2c25334bc661b2f21a21a7e91333dfc4cd9a4c5278689cdbe268f4fc8c5692d4c44e52da7c65121364cd1f0d04dab4f719a990d12b19b2bfc50a5a12b7916a5094953c9e1a8991321cab0fa0812ecf522a708f4390d17ac789847a1c1769b133aa8612f9)
(br 152
(packet 5 5 7 0x424818a597a17a9966ca61325142286122128d25a4247b66a8576f3)
(br 176
(packet 8 8 11 0x16b94c0c6157b0919a8988e8a166ca60614266af61224494b3463c4c1fc915e830a85f30947c94408c24bc7fa5e6166892a672f2672d949134a46692f252cd86c9c2550a167655ac0e7204db1e731319b530cd31c9709730cb61a0da7126e2725d639ef0b2f84ab43d8911ee062d45acb61a0cd94a3492a52830b56688d9e86d142cdb28a7285f32715a25d36464465037919a4ce3293d9d1e08b309749285ec66ca8f4a54231c9cc661b2f84bcc8f91fb288fd9444ecb197f9330874fc664614947ce63a47d0d2135347446a1e5247cb2a471316a4f84bc8e27192664351b29055d2e5309408ab03c9ed2e9b046ae4cea72121ed0e2f52966891d944fd33a4d1e268f09f4389f08cc8d3e6753acd22fd)
(packet 7 7 11 0x1034959b2921a08ec96528581ce45e89ac9c5648763c95e610acd15a6686504399cc28d5ec945959af30acab61a0daad07b4ba657b2f94c245aa2624f0d4259a1134cb354225b132523fe32cd14e19c32a1d660decd44ca3c251e919292d16b0d1222356a66c0c459726259b0979852e322af0d94d3c89c248c88cd9d664a59a4e4594b2ce4f6ff89a45fb71)))))
(br 93
(br 83
(packet 7 6 11 0x11d2127ea644451214d2212529a452a1bc3f4da5b3ea3c3791b3f916288899a4fac12224c511112ab4c8ab24f0d46d111564cc99d5e1b05608a0a7ab30e6514fa424b0d5e271126210f9e9cc4f4a299c867d8888c9b439a5583051694664e19a89a2a6612a730a2919ebe51e9f14788a361115a90d84a3493be67a1f493be60a43465252ad9cc1f31baf92c11e6d348a5468fd2af3)
(br 75
(packet 7 6 9 0xab60c144da3ef31139683febb318d91d050bf5ff4f22643486bf5ff419484fc6c7e8fd4fe264a5318dbfe67571fe4f68244466ca68a5048db34da4f488d74465fe88d0456e5246cf39ec252214c4fb2c4784e4a70d7fb066727)
(packet 8 7 11 0x82aa4888cd349661e49eaa450b34f74d094bfd9a1ed1182cfc8c90592905a3884c967af90f659a224f63627a4f52265658a0cf44f496b35fe8291f88d349290599884a0a919ebe51e9f0958d89ec6c09d3644c98c6d528f7f889c6c89bfc889f2445fe574aec46373d4f899be4599bcb391182847c16664147ca37099ea7e4e1fb1d0fd8fae488bfc98813a6c9890560aa5fe4c45cdf32749a3c49c89be489a7b112121f3098987393d851e24b1322616b398294d24ac166c6493c45fe9fa399c879112547ea6329559133f45aa830f0c186ccd3e1e44951f79a5466a84829f24162260aac266c132e0a3e44260ac120acb9ea7e4e2521bc7b47aa411612ad85cd959aa11421fb1d94866a85722547321e184b527a6c66a851e931111822996af91091f33389a4f6147a7c3da627e889109899ee2260aae8e77)))
(br 83
(br 148
(packet 6 7 11 0x8d12588ab446a448e843acd1a24d5a4744bde659a3523391319788f91b342b42656626305498ce5e21cad836da54a98bcd1b0910e08ba5bcd1133487cd8798cf23a0a3a10e8d50431d5b49c465efd)
(br 158
(packet 8 7 13 0x444cd0b99792f23459a7e2309131848599f309929238d85491f5ad74152b548ebb1b06d9a9524d4b7d741e66a27d522acda3b98889dbc55d5df30988a3c25e1a222f921a8d8490d0c311113415abcca08b3847d9e670d9189ac24ae92339a7c10f6791d052f88bf4398309f50e23e4624e54c251121a8dbce5e2670d11b87cc42d4a99532f84c148688d9e4e64351b08b36dbc46c9a7352c453e28a2c29f47a1b2f145479453ce470f14587847d861248cbaaaf0f86c9df2c1)
(br 153
(packet 8 6 13 0x21298ad448d9a1f2cd2467c87cb3662b52dc6c8e90597a64898a0a1e46fd27219b0d918868cd47c8e82ad1398691e1170d9789b51421c4e61ecd2da3c988adc9e730d4f84e52b4d08b0de5b47b34254a4b345488f66de49a1e44bc76a5334c30d1278691324f0d978879851e44cafa6e36877c82dc3429a3c409f31b0fd8690519a5319a21e1e5b47a369f91b0414b09414870fe212812970d4a860be60a1d98c2052a3f843582954b94c286122ff198690d43863a1ac182a0c9624e3f21e1f8435836f4394c4645325a5c4147e43c479f305434a723458892e44c52a7c90997c6c8284f2bf1b97c3536f3)
(packet 7 8 9 0xf310547b051111193d048691b9891b1272f08fa989f93c16235d19a2be5cebb118d879d648ec4e1f390339568f9192f09397c46bafd0b7a7e261b49f978b2a3c2228f36aac29b2747860a3cc29f28aa5cbe0b09))))
(packet 8 7 12 0x29687cc43da0a8d91b2ad6b110f399a5249622444c705e6ceff4469b27a0d1425eb54c87b638a0bfc505fecd938f32835944e1e16786bcc93bfe67391251ff339c9821e622fd25e26e4dcef0f0d79cbf48c92f4654186a5de65bd312632f888b516b2722345031ea68f98898b1e5e29ab90a94fa628f88c260a3348dd954114f82c748291b7e8871429524f0584a94848fd2c30d99884c145a6131193d6c8da4a18f2f0a17e9ec2a51e6f0cd508a93346bbf536995e886d048dccc43866a852e995c83fb5c888a166a5d5b3f13384cc65293)))))))
(br 124
(br 126
(br 158
(br 98
(packet 8 7 13 0x5c985124244907b1752e7924610e6125e2ecb2569352923065ae4c31740d843c889accac9133eaacc207314d2f09266558cb24ce67921a48e1e3fcab8b9854b412460a61f4fe9f13e77308611b419e2e932122ac678babd2e1f45cc250ab11578b845d568925e7d296a53093755d2f84c44424ee0973cc244b9f55e4993717617d3e266af4bbfcce1271715d8bae4848a3d762f3706f8b947438224fa7f112bb4fbfd9721)
(br 134
(packet 7 6 10 0x117176b3176a74685d94f454e9945989b13679abc1dd367b588911764d54eb311e5dabc29cb89f4aed664626caf18418536cb8bac51a176911646b91e7d4e9d46b848de64b5388730b2f1ae7b9ec7b99a888ab30a3d262e4b889799c5c378372464ce2e4f43ac47b92d8baed96a5)
(packet 8 7 12 0x14a162677fa6c5d909b38af2954e8f0a7578bb5293719e8717658c5d0ab315e2cd9e30489a836f538ab1647f906b3589f4599622c50a29c8f07fc5d7653acd4a29c851821768f48a7435d26a5328af166cf1825bcc266966b108f4e8c14468aa73ec6416f88a9e469292d23357a0941484b122eaf15e33a9c429964447fa447fc856250491c444fa44668cd7fc855e7d0a78c92314f4188a3ece081b0a9c17530a968253aadae10a9103790aff4b881282abbfe2ebb0ab48845a2eff41ac452a8a57a9d668910f9b90988a422cc1ae6d27a9c598931c54ecd0d73da74ca2c60a0d790984b12ec1f48b985ae93529190f765c5c4ce46293050a6416aa599c62f610395c62e87966b106b9b4588fa918b8b12bc57ac24f84c450ab9)))
(br 153
(br 140
(packet 8 6 12 0x24444b3536b9142554a11254496a8f2ce479424f89860a3e0a12f8bc3449a3c41512b966aec868872257222c21e26a11655c9a4c243447aed6a0b0d154b0d112b93045a89316acf3a94114b6144a3d9aa7075668b0a968a434a72150210b55123455cac41dcb390d538c16bd94ca0b596d643dd94fa4942c5e60fa7b43d954227c4f83eb0536870faa71625ca141bd36868a750aecb62276110ec097621d835909e21443d721f4a5609850f49478bb0a1b0d1d17060e86fe29ccf12f7f89d9e8a9d)
(packet 8 7 12 0x9c97126ab14bd724e58b551559c84085ed2c4dd5543398ba374915559e26a9816cf313b095954c539615bebe21c3b9ec526de286c28fa5c4d3a55450c849cd5cb09471f6ab137f95557c0f361af858d86aa177611775553d5e37252264b6b625b7119717aa95f15fb3e0489a97492de335670f7b39ef03414493f2d72f12f92b5c5172e2c4b1ad72faac5c52c3ed562616355506460b1aaa832f0aad1562cb8bd9d3652c8d9670fa5dd54aec8caac4e4b71a78af8d721e971310e13687498cd2274128249a9eaf1b19a2c47988f66a9c14b252bb41b7a1ecf230578b1539d4113454daf42bd1258b1452e8aa0a942768a2744e9a54ac129814d0ec514af714ab165c5ec30d))
(br 123
(packet 7 6 11 0x4d5112571310a07d3dd3d3a20c748ea2223e562574512b5284486536a94cf2112613a84d15425751f1db08892c223d3a30c7692b9073888a7c754589887aad1723e562128bcaec2173111179ccacb4a2245ec31da4b140b555d6d4153c65c5e5a09fa5dcca0d3c52852d04a582d6ba8fb9d246794f5b44c465f0d)
(br 163
(packet 8 8 12 0x45c336320ce4951e5b89a9c48536242a726e2e11db7a9ca4aaa47a6e26b9119908a599e262e41ff2590a262e09b7fc64b2ae6aa113aac241826789c951e14b1904699dff2503b99cf71350aec45ec2516322eccb9284dc945148b93d1ab9aa94547414f133b8427030595d544f9554d93a44d8f25145878476de61335363354f193e8a50438d51622d4f6118e174177451a99caa22d0b550fa53d5530c6421ec6116676383b9ed3b2550ac49c913227119584aec30528a4e62ea7c4e3a22f5d4ae4204fa15637122e27dff2107749852a3e468b830a43177fd864ac5)
(packet 7 7 10 0x13709484495622ce431924233526314b1336ae12f4f16653d374b484b1638b10c543ad5259bc6c25e363392111e5bd4f25b3826e4a8519c429028f63c4c8c88cc85fe4753f8994f23a90cdc1726f958aec866e7705590e8244495c24aec866e8712155857c8448557413e8a12ad16d725e28b2386909087868cf4f899130829cd276195a9d8b5b)))))
(br 101
(br 98
(br 132
(packet 8 7 14 0x1211618ecacef5721a4852f8ecdc45e3a125a5a8215250ce41e62f41c8d861b33117ae8ab28b2b0a92ae6f618e87728b3725f610a54b855d850f1786bdc4b95258423d4aa91e806219c5338a962e97162107173891757aa4da2c48ba1cb9428a514abb05cc74e28507d8b88357aa44a093979b455c947f8b920cbb21ae8afab71114a4788f2824c712715490b57878a2aaf1d5053104be6e7121e61528f754c444994a4a88741c84e73d)
(packet 8 8 11 0xf74cc7bc3c24d6222e679991735dee0ef450a7c7556f727305111a2cf61ea910e24c24d0f178085cc161e10a4ad1eb97bad488a0a3fe4a1ef0f4951a4c45d23651dfe4068a1cd1b25ae9311567923653e1e6d22e0fb39a5573051566b8a951dff25a693707798ac46f1f6aed845595eb58e8bb534ba8bba6ac317057a7c5ca5ed622e895d845edab90c36152c449b82bca5b0cdca5976ff126ab8b9e44454b9b827d5e52c5ec220c957faa67b21))
(br 123
(packet 8 7 10 0x4451e8952cc48b911448879849355ae48ba2245c2254b119e8b944602bd07b28a935090108f9ec241dd27175591106d90d8495cc4266d790897a3e133d52885126404feab0b94987f55cc41850149a3d6b1d043ad502152262a549c751e2630911db0d3c37c3c4f5013e858c249e912a598c5d5629b3127a610a59884be3b6114d87cc612852624b423cc31d55ad573050cb9bc55ce61e27a1dc6f49c3e3a08ba2a942950eb51522a67a424828a99e995271d978652ac4a84b522a51565854b679ea5c126ab5e884aaf3d03aaae13614a9732c2495a9de2f0d)
(packet 8 8 13 0x28b0528a2a6bb0d4841f6ae21e938b88eaa61a27c4f91d3390f5b21a06d32d750e9352c245862e0af9f5ff255a8b98289bad45cc161f4712627cde11749c756a2329ed1430887cf50ab982887126d70952deb521820cbaa54f92343820d52a51ae9337c5e1b3311bab88e8b996c6441502415733104b3b8774f85e8515829b52a5cdf0d8b886a422828f2830d87d5c485722e41ce8a2c5729582896bfd7a55c0713cd854a2669325c9f4ac244fa0a27ca5d5d2b2d86c5e7a27a2d5730f05aa565a670af828af3982d60a775c84acb5ff17a3aec0ea46d0b2d15213f571af2596c157a24c3fd362e5274712d7f9452e52624eae7720a2e47fc94b0c76421569b57c5c1dc82a1536266b949a1d6b01)))
(br 121
(br 98
(packet 7 6 9 0x16311098c153d539494f64f0f16a49d7649d5e2e66508710eafaca5e5353c6c12aa19291b14523e8f25ae825e5353ccc10ea7d9e6725868a522286887479470fa8749abc869721cc439e55e2e40c6714a8da7349a9e7b09)
(br 128
(packet 7 6 11 0x13704cd9aaf86c8c968d73ec7dd1412e5dc58d73eec2b982c842e56a4b4bd8c9190cd5a8a70aa66a0c44abd3b6123213aaf90ae44f6334582c9c9080c6a757ad64a4dcb512e57d2e1a16115f7349d145d8b5b9899a5ca69526d9b1b)
(packet 8 8 13 0x127888c784c942e55e2bd4e16c53a2c60a6d0e13a9b087d3cfaaf3d92143c2764a28b4d8cc9d2705084a0a8f929058c84865b1920b3187aeca293187893ae6123ec24eaa93d7309669374261a424a3c3c15f095c89d47c9d76182b0d14a2c3c3695e5152b0928a91a130d53cf45e9274c4162b993cf41f56296826d428f5ec9612254bd2622df3d93b361e495190b3b067a59e334514f92a32c723228b3d46562426624c642b982812b1b4bd5c57a6225e9b60b5c20e5e82b1c20cd75784dc6d2e494ee25c4b8973da4e5e26cd71061729d3bb1d0eb111b4baec26ece57e5e10f892bb750bbbac661e1372f8da9e1b3304448309928950a18492b255e826e7ab9668589612ee5f090b9426b24259a19a9529cc799c6e1acf)))
(br 96
(br 134
(br 128
(packet 5 6 8 0xb3dccb0d2e8a24a9596bfc4953a24ab313e92a765ad7029cef459397996899cb434d1636cd)
(packet 8 7 15 0x4b4b0a332724e5884d94f1b66d94152cd268b2af54212f30a843d8aa986261959a4aaa53649c9f07f8b8a0a952e14c29b34ee4d13e52a841dc469bc4aa043360a0de97529862e9b5d83ba548db345d52a585496684ba6c669def24d04da1cfa13669529412959a615392529214e43a8672254ee27c8727295236a729d3c918a2c5e9614e29d7e37612ea2eacda489596a8b1925e16c7f8d8309dc8d9674796c2f5138d94d0e2ce8f4bc45d9b1b3780eea932b1cf69b4e8950cdb0c9c49cfb4a9ed63330b096d4e5149ca3c5aa976193852a0c45c8322e5b133ad9ed3a6597bdc4b54a0bb4acb4b609d4d8cd1529d4799422f3384853a1296a7c37c5eae953b8244978f6cd4aa7c97a6c08bccd3a9f4abdc26ccd4ab3c48825a6f4ce5f174d827e5f094aaed7b3d))
(br 130
(packet 6 6 8 0x29ca294e5d453d14ca1ae9d90c644e84d9229d999218c8abd4c93897a3e136112b848a58b884a143797b6197d167a950a71352a832a9cd29d6b84e8794fa9c4783ed3b2132d359b01)
(packet 8 8 13 0x33c2cc8da1cbc9278da55ff0109d4a8a707743a6cfa24484a267d22642a559e16246c77539f4588a72c4fa9683e8c646522774ea566609b5892790bfe03250cf8c846542cf2661f50a26d6b0143917075679334ec645d8d74ea5f3d21e3feae8dc052a28448936950ee3c8ff1fe4e53f0913f174aaec63a660c29f4391709ec713a1847d6384e984ca1f50a874d8911eca12269f13e9b4ab3c8d87f0fe9b9691b14b3ecb493867b1da44dccd0f0192af49092114f5787899cbca2c862e1fc9f09f47aeca7848fb29c8b841cb48b9f745a6d1c22f2da98cf9b917a2cf496a6a4b65e25b2f478a78dcce3245d212ab5721e466ae4ce372d08bae27d14efb908bcc5c53bee3227a24f798ca9c27ca736c5eae45ca78dd1602cd)))
(br 71
(br 141
(packet 7 7 11 0x4249b1254e92584d64494ca2d6329544c525224244361271b0937109b0d5e62cd0af92857c956a4b42ac8757c942bd2d3392d33d0eb5a584da4c4d8b35d9bc5859e0b6cf598868bb24e8b61938cf9bad498a32524348cb1d2be12b1993d16c2a766c0424c76464274a7b08436c27bcb94c4e94e97a3313ab92f0cf4dc4d8f33)
(packet 8 8 13 0x5760b0129a33d7a5848ec052b1902bb83a5d86662c2b5087a5d16030d19e9e93312ab58089509598ccc4ac061a0b3d2d6f91c060b2d14a5a8a59e8a70afb4c9d3d0389e482a4ec24f5ff475d899aa42ea441d522a10fa17522b56789f254a915657952770499cc1ba1ceea125f3162c244064e136b549c145b0c9e4a2d5367dd1d0e212bd2c286a5ab5212c597867af4c58987dd141232543cb410a54c94b92ed7a13e8d03dd5e5e5d1614be8a8762c267a2133d14e13b451132d52c34a2855cf612bd26a439522a68228b1d23a55e5f3d84b146297a292c5149938cb0db98c521aab29442ae6c20cf938a549ebb0d1232d44ad5ef11))
(br 136
(packet 8 8 12 0x589099e9ee9f1eeab2123dc3dd73090cf21e7a7bc5e5a4bc5d90f2d2270992af44b602112cf11b43c056610143824513317bcb572b50879281f55e2ac3299d1b439eeb54969a1374fcbc84a365c84f98d56b113e51612f78e8f72ae27cfe49421ce361a28ab1fe83298bb097570bbb0d165f099eb14b99ee7d9454b64a3dc92d1c508d713b47588a17ba7c7baac28a56e5b417bc354a27aa2bdcfb2622e67b09296a2880a1e5a28a50b3e13255e843c94162438ef2593aa47dce47f857cf5f613544ac29d1163e8931f53b3d92c844bc24e77b9ac4b0bde3a2963feeb2114b55712242fb1ef2fb0d147f9260bd39aa65f579ec258a7b)
(packet 7 7 9 0x4b4316bb251664b8b193c24a7c4c5a827cb5a2abc0dab54acb696554b515e53e821124da4d6b2d0b54a936232933e8791275aa2ebb59d159b0116a25d724749731e2633458942c71d862a7c6692a4c498cb53a9726225f55b0c5ca6101aa88798b3413a8789b1d3733)))))))
(br 130
(br 88
(br 101
(br 107
(packet 7 6 11 0x13a445570f13a55c9c26e1e202aba7e4ec116a4a61e21e7da4def392522b48b9b6c227e1a1e49cbfcae89d06e79b091f88c5c49d26fb12a16536b51e8a58a5e5ebb1f3dc9e26d4f087b0c5c19e9228e9b4390d24a9d49a94c321)
(br 67
(packet 8 6 11 0x16a92c8c1b44ac95ff0912988c845ec9e93027d6df63f42e5fac591ccc2bab7c267a3f44c49e9b14a2326749dbcb7c8e67171722e6ba13ab93f8c50ffaea4a7d309231f7294648cce42754a1ec464cea55c9843ea15fb4712b4354a13b3998894d3c989731755bdc4ceaa2d6022ae4a4042d602ab36840a432b242516326da688cad45596a99c267a0ee8b161529e44cd4ac11261254ab586825517450a592836a2c80b06aa590b952bec92a4624c1b6e68badc3457545889239c90d29b25909f53b27)
(br 59
(packet 7 7 11 0x13d2ac10a6d55cc42a52a3f90914556e4f0124293d1c42891d74f60a2533f9f53eff07b4293a5594749c1e4fa890f20bf394ecc526b903eaac4361e4843ea764e7b4f87eb1445e1a24e531ecfa9d91abc8690d6090f0fa5a87b4eaa6624643fd6a4ecc41fea93d9f68e2029d15255c8c4e84ecc68e2b46f99b062e9b)
(packet 8 8 13 0x1214dbfc5c92612ab90b252642ff4dd1c24d72f710936906086ab48cfa464a2a32b0c848c9190db3d849252c35d90bfc49492c84fa9d528b4a024d21290811932a763a8354a945a5fe55888a953a7d1b898a0c95a467d119a281be7b0915da3c85fe28a909f53aa50954d837d148f93199b04298484caa941a754a0d3470d249c868fa0c51eae6f7f8de2e2b49ea4a2226dae88924a44525ae9f447cf260ab64224b1f06daecf6124648fc45faff33a7c48512112673d851d3eff27506173470fa9f0834f89f33c9c4d89d0534e98d0627ccf17a689b27c1ee6727063021bfcfa674fc5e46af))))
(br 121
(br 67
(packet 7 7 12 0x8cabe662674d4992c48d735ca2c8790f608b933a6c4350614cb614e5345dbc2d92e1fd334dbfc908a516c7da2d720839992c5b1f68b4ab1c5c87d4ccf622d2e172715383d94cc513393a5c2bcb925a9ede10703149528854e83d9de8e99ae58e630895784accc8b4b8629b433a2445a5d2612ecd30536272b50af5a9b454b054e81)
(br 31
(packet 8 7 12 0x9b2bc5c84e9f457d339fc35367709b2955e212b91336084ecc4335f63fcfa7b9ca6cef471723155f271253d8a3c0cfe4852616b4710d6086751c47d47bd877af9ee4a4a5f7214db5c3d89d5c81f68e1de66951213e9472154aad45852a12b91ae1f4f622d4a9549b1c31e120e26d0fead0674983cbf516b9067498ad2574745b1c22c4cc766d90c354a0da95136ad12a26d5a8106945b1c47dae47d4a1375781c3582a7)
(br 73
(packet 7 7 10 0x10d256627713a4244f4968b5ca5c4b81798c2a6624b3891f08fbf54ab933a9c47e42d731c6b8ee988a70cd388af33a04538713b8a733ae5120fe470a75693c6b98e1c54e63172458b94d99d4a043329dc5788b3bae44584f3eb1c4e8af116775c8b935c279f58e510fb9f96d98921afa04f7471ae2e50922d2e22c71052ae5fa6753838a9c52a54a4ae48cccd8f2f)
(packet 8 7 11 0x48d1f1ae35cee2b47ea2d4e2473d2ce4dccc53c7d2eb91362669b3b9334b88b12a5288b25d5b2153c3441b1c35d3663819c43999a54e0855cd7494c2423f451530d348b942ccd2f2f1761aea51ae4e9dd5e2447708999a2d4e11f29ccc5c92a2e55aa7212bb256b0a2d2e0febb1723393aaf0891d80e319638fd5c9a516a7a398c2b4fe1475c9dd761217f8fed72ae07d5493a4fa39dd364cc486673f1ae4cd372313a1dd8a4d890ccd2340bfc4847e93a5392a121734931cfb475781dd2a4345293ab9053b7ab4c333066ae49598c252e7b))))
(br 96
(br 61
(packet 8 8 11 0x93a42654e87ba75f69f086a129f66acc194ee19a651530d52810cee654ea6c429021667f99414b098cb1cda2443eebe998f41dd162952f7d9b61a1220ef334d9bc48a2c4c49ca32914f8774dbed3a9508231d4a10a4d93a691366386531ccea5242436524849da3b364a242a518e9096448427ccb393481b92e4d9a427ccacd3bc36662cc3ba6c4444366739484d20ed4a9f7d89f26c4f8c71dbec204ce63ace12ad)
(br 51
(packet 6 6 7 0x1368716a335124a8a71098fa7d5a810b32329543b1c4a89f4cd5a494a50fe485399987f23f3337ab536ff)
(br 151
(packet 7 6 10 0x22d8e4cd2e12eb326d5247d3d2628f91999d4c4b9334da7420d317bc362e6f1ae19aa79989b2426f0867f2889b17c459331d9be2e22e7f266435ee8321a3b1fa7c819661c4a713342a551627ca72d91113a4a96c4ecf486ccd3687)
(br 41
(packet 8 8 12 0x8f8ad1b556255ff090da8f8ffa386d0ab0974fa0e9b1fb1c842ac850b0d1e2e6f156773681f761a3c5c5d90e3ed3f6f41c9c4a8a6c7e8a5341769fad91929b39b7c9e1a24e9f26286ce4ad26dff331664cd2e14e8b0ee59aeede24e830b38caab450bb93c34418b32ee8a2ec66bde1a1f378811369d29e93c344a88112a16ccb0d5392759dbd0e1dc45d76970955989d44536877f87714e6d55dac5397626d451764dc34de12a9d08b939177bc342b4d74e822cd22ecef2786dbd3e2ec4cd2e9b1194c4458bb90c04da2430d1773199a7dfe26c539b55757)
(packet 7 7 10 0x1dc254feb3045c9e1aa71362ce8a29c9b1764d9de1a6f0ad4588b598774dbfc459222b49136aac4a84a96c45a04ab53825b349e90325a556613a654048126651d337fc5d36871178c8cd80863a94cd19a202774ea6c9e83ba6d3a95988ab11666a7c22c8baecee9508b528459dc2d9566548a9c40d4e3fc4e92aa91ff0145cee9b86890a7c4fc05af57)))))
(br 86
(br 151
(packet 7 7 11 0x6388b4b86ba6cfa05b44a9c266694da5c4363eb38b9bcad87635cc72124250a955988fb5d36139484c3334241a6660ee13854b9ec4267a5250d998c2d84334599e459a167284a043347d3da76a612149e67692664f6122131190d6dfe9f0fe112b9538b922d2e35c36a9c6b8a53361a4343896572971d835cf69d1338b9ee7f22e2e419b0d94e066684a5ea693)
(br 61
(packet 8 8 11 0x52c24f35aa9294d67b0921a3dd9a1ee31d0b1d1474ec84fa27c8e9fcc70b994849d85ef217d82af5b94d55198487704d3ba6c1e5360769d113a4a14fa49c4283b4e9f412c359a9f0c2216ce0d249c34de9799ce48c98594a424e5213e8309dc9f13a16572979989d3dcc77d831d4a47d2f5b27b6984bf4a493319b47908d786838b342c8094c30d4f9e44fa14ca22c6b9e43ea155648430927348fb4fd9a484908fd1ccfcfa7725251e7247e42d74e89d1567d08545a958f25)
(packet 8 7 11 0x4847fbf44593626dfe29d26a50215fe8b6383e9aeff1fe31c5cfeb312629e7d5583fa4c4f8fe9b09f24849a9d7263a2d4b57085458a725c764845992f390fe2152e3b3781a52e9b7f82da144499a35d0a3f6de7f0969713a3361a22dff574f8279dc3c8fd42a24485aeb30fd53a121fa435eeb91697b8fd8f9a62e975594c538855c8b30594bae4de2043f54a2b68b4bae5261662cdfacd4f88510a9f2064e52e45c1e4d2a54fa6dfe67)))
(br 126
(packet 8 8 11 0x23f5d0da21522ab14b290fa3b890964909f4ce14a55d74e20e2932ad4e08990c7c429132959c940ee7523e3e99e42408c72123e9c54e31ccd22e2acc73ea1567191028c8971218fa24ce26c7725cf61ec1de735529b193e863bec9c9f4638fb29a7d8cc853a2c2791662263e1e43c964598b23d9e8459a4fa670a3c0d0e4658e47d2e7b52847e2f191dc2578194877aa8b39e9391264babc8b5d2229c91115f299e8fb2bec33542ae43ff020a6ab888a5426524bc14cab394089727b8121225d7339091ae46db0ca6ba15f29097a68a509a97438892b69749ae4ff33884aac48cab16190a053e61125449473bc0c204af299094191f3ba5cf6c5)
(packet 7 7 11 0x6388955ad4ae90e63acc247171ee22d2f394eae431c87a6d522bb252c27ba4a56d5f1167be6ebb0d9083f8ffa3cf49b2e6122447fa9a1273f56cf78690d92c8455cdb096287d1f6273473e9dc868fa2634718f217dae53a7b))))))
(br 151
(br 123
(br 152
(packet 7 5 9 0x4ac29d2c44a573925622696b51612c33f2c321ad8608b56ba7c449391cd82a7afbec15254f2f398e82e5331d1f62e5269d436434f0fb0abaed32b9b09639cc5c5c8abc5d65a69612cabca52a902e527538fd8e7b09)
(packet 8 7 13 0x12b27f2929e4b54a3ee7e4ac25a25a6966ab61b5b19b3f9c84b94a8f14ab90bd32d2e4f41973d52d6d1ec50974a87340ab6136111f12f495c82949ac51034389591f3eec2a516a8949ae53210ec50b5b0c344e85f29e875292b0e6265269d4bae5965247b08fd84b0c369a266b9a4a4c2e61a53c5353f4993f7313f5b7d9ccc756c8416b5d126fb0a72b5af499f89cae4295970d2ba5765b3d14a22c9ca251e25aa512222d4a8f86a7c5689ca7df64b496a3ec2242fb869eeb7111f6484a2c253e2962e28b1115247c5d91f33a3d3e23c3d893a7df67356c267a4a427d4b2112266ce458672908b5252a7438fb3de6c32e522564214f3966aa49e8cd9cc5e1ac1))
(br 143
(packet 7 6 11 0x1ed675d09799c64928aac5caacce32c1155a5c44516c628b335388ca634d4f4b0d145366216a814c4deb98b8a688f98a4d8f0915db395d59ef6a287b1ae24d8e5162e1671722e9b04cd86ba970ad0972ba89b0a6466935cd8e9a0b6d1463c34dce9b618b9bc20d3a3061a7fa7c4cd362e5256b9ee9721)
(br 153
(packet 7 7 10 0x29286ca4272977ea7f19066ab61a23ca714f25848899f7250de14a439865b0d94812a2951ea93dc9caaa1a1232747aeca78cb048c863972f3a484fde74903da755a26526c73e88cc9c5251294a9df6524ff6285c94d539a45d94d12e935c9ec26d2ea6b2c59e9209b94d94be8b9bad26b656cada5cc713fb2a9e9aad24e0cb54c9d3a224a953b061b21)
(br 148
(packet 8 7 12 0xad4a9bc43a6c10a953d86f0f6ad4ca5c4316621c54873569ed2ec51661ec52ab44b6af094b87dae5491962b4f69715a11e995cb1d3a7f0c5528a94785499e4e0cb909bc2967a7b0ff33848b14484de3dae6ba99127b3c252ebb09bb39571f816cb34c84dc35830318a26e06a943a9c65a3a2b4264ad90b5c1025921245abb16560ad4a8db09056c264a155b5d5e571117ba7c849390909962a467a40d57929ed4a5852118a5ae221335d2c2c590832c8e9784cac8c90921b5db090d8883dd764327ad88f2c28c86bbf521a4a648887ec46920a752c461b5d091539fb250ad6b8911b4528cd4efb9f8a714f5719a07b33a6d2b5ec266293)
(packet 7 6 12 0x43490b5c90aba14e2b527217dcfcb096184a625ac3dc262231e93196ff90d5c037acd6a48ce41f6935685ad85972186c9c8b8add75458895b2b655e2ebb96888d8d170ff339310f6bd24d2f5709f12ac18baec2c35d528ae97d54a3c12a1b55bae9cd4a0de734ba4eaea78487f88109f598732451e9511ea731e246b6c5b0c264f3d)))))
(br 142
(br 101
(packet 8 8 14 0x93c242155a12efd52ca42543f5ae84ab52e08f558ad49c254af728e4e4a57e8a51565aa5612c511f7e8abbf65245c8b82aad58ab348e721729724ebb03f4c2b94bbde12812c24a42755629e9794d84ab82e4de41a94132939490907330ab493ada5ec2c59587bad43ea74a784bb5deead1174b92908ba5def6119b16923dc7bd843debe2bb0fab8ab1f699a7e4f5b86c845152e2c33d16b5d08ba76c34593849cac13f7995d6caea56a7d3495856e5757ae923a7d865a53c37d6c21aa95686ba1a9b4ed34246995a893c8c266ae252c5a7a2e974ed86430114753c549614ebde726157d26653d338bd4c2d65653c2d573177bd865a2ecb521b0121a0e681b0952c529e1ae9351c55c5d3607751e568bb141de2ef7b0a764331)
(packet 8 7 13 0x9321a91bdc5ab145aa46811755841bc694b9753141bdf61377599a74f75b8685a95b30d841ed3af7a4c844e64e24e2cd4e29526958484eb1459a4e8f48a62056a3d676980c949492924659923272a4d6d4e418c847a9c918b3948977b88f0f64d2524162af45761214948ecab97b8a70d75694707347d5d1f52a4e524a54924a247259caf58a7114e126bd3287dce5092461ee854b9848fad259ca57248d5a117a4ce58a81b087bd84528936289fca453d8a24e536156cac3e96645ca645cce51cf635cb5ca55a2d69314a25d172994745cce51cf76162d2642fd))
(br 79
(br 101
(br 128
(packet 7 6 11 0x21aa2abc9293313392da5822249da2c9c4e84e9553243cb4d5c2bd3b113e90fa7957999314cc429767f92cb40ef4d0faff5481fe1aaf08960bfd5a5a435d835d1762ee632510d57d343ed0d57d845787d2694d29a584b0abeba410add5d613b8aed34fa33c094d03ea2e2eff5de253b21)
(packet 8 7 13 0x41c64cac1296af10988a622672124284a055a137450d7608182ffa5c5e22fd03ed5a30d2c5363292c9dfe45cfd55c851243c49e23450976091788bf46b88bd848bc452e0fbb0d6c9981bc65f659e4b4d93c853b1f13106798a6c464ca27b313e8a499c47d3133c5d12ff5e84c67a7d1fa1e642890653c888cf4fb0d5281ff179889b60c241372d9883b8cf31295823fe4223c4cbfe124d033c9433c5dfe894a93d07d90c943e889053449f4c71708913d19834c96427da6abc8b92527a928538bc4414e2f313ea953abb0fe7e8529b44ba561243c87a4b2d1232973d47e2efd1639e852a1f27adc262217687821f4d20a95532d0a9ab88fc5d567fc266215b090af44bf42088bbf5563ed595791f56d4a9d2663ec3ef029d6b8611f75b4cd4b0d1f68492755eba2971729b278f89d2929296492d744c64b65a3bfe42c5))
(br 71
(br 136
(packet 7 6 11 0x52ca5c7c52d74b0873629570a27d5d8177577fc06ba2ecb78ffabc0455dff4792cb4529762df1f1453e830a955b3d5387fd1c4f6634b23f6f24a4b42f4e654cf6635762c241854a0afadea756cf459aa6c584c3c5a96184895b168e4d54528a1ed4a152ad84d363e2eca2d6c6096ad780c9c2958249ca55a82d50d93b5eba5749ed15f63145363f3d11f62cc612f7)
(packet 8 6 13 0x91bdc14f238c92314f1901b69b1f8c98b09b0bf4212b562852ad63e23ea3a4eb327296c8d2229c59aecc530a26c9599cb662157988a3ad4a3cce472d80c94335fa9887dc9c2d50e065464eecd56ccd3a26ccd0bd4d92566a249522757084a452a44d33ab9dc9292566909212914ac9d763f53106737a9a29491b0c2443d336696c1855a15b339c89d989a54e1761cd5b3d2ae19badcce1b390bb9ea1a266cd44cc5ee5152d43c4d92347d9b3312735d3a538d7ae91999d5cb49272672396c9602c1))
(br 61
(packet 8 7 12 0x2469d246f70f77d8baa9b0d99c84808214fa955d9311f45d9358a2ec9889a0eea93eb1556121579f4909019183e9de62c54e84ac2448e5b012024ced247d0d20239bfc55cee939273ca769b2156c944ce3248c8fc64598f75691f62c26c24947bbec292c5a38f78faac18b4da394d8fbfe42fd11f13986ccc8fc255a2133d0a6ad0994d8bd4a89b25c86b355b013f83fccf4735c0cead90c9c3350255bdc569ae49c6566893bfc65136ab268ad156853cc05124349924b090cd2123793acd762724ce4e912ec2733312e41349253dc485393482f0dcef3366ab47e9ee24f258094a47d5ad74eb043e89d808ab45824583272ceab893a74aebfe8e098a75ff5724ebb80cb4315fe5846ba4f938fc864a26c23f3d7bab42c8fa4f5524940db5b4b9f55a58492ab4b395babcf5fec58489cdbc8fbdc81dfdf711)
(br 51
(packet 7 6 11 0x246fd24711066a9d8301066aed822b460a25fa3dc5687355e7a44b048498a47d66fda9a04888c12b64226dfa1b43ed5a21536c12260213310b2729b042184450a7ea244a8f2c1a3888a9480a32c10864454a7d1324b4bd60cc6ae9b5d844ab44488fc855b111122dbf58aff)
(br 41
(br 171
(packet 7 7 10 0x7fc843fe43311092258a2ec84a42c57f84f5fec54e87bb5d0b1124a2c292a425d62890c6490b169afd13362a02528c50c5b0a243dc55b161311ad899c3452c9486c0429d5645e1b11a6ab492a7a3fe0244453c6501ad9452131719b01aa81153aa714e2553b610809dd2aff98880a2c89dbc90bfdae24ea715a1de4211744b361e56e4f0122ef727229642177394645d93721ad88bcb41ddff2198cce1ac1)
(packet 8 7 11 0x9d13196853a76428909092193aedfeb30b384a0211f66a9642224ff15e84886abe42c59cab49091f51dfe101a6a8f2db796916f8fd342956a12ec584d6e4e40491c7c25e1293d6c9690193a17131112a5154e25c9ec5ca796f92c065a1458faec529174bd8e4259caac34ff1214e8b1a63177fa1b4d04b93aff9894d86ce6665151f08b9a5560ddf69d0809ccba839d36df0d258ad11f4ea4556a712e434a511f43512cd5387310d489dd2abb93b043ed17a2899a5e4213d8bacd76224b7aad4e1aea71233eab53a293115842bd09b090929a84c46deab242484b623f212ab0988bfd8afd))
(packet 6 7 9 0x2746ba644e89d7e888a430d56a944653a8ba022024aa766214e836b8ad1ae2b5370104cf17174daec5862ef707756d133688bd8493cf493c05060b6ad26c668cd5d9367799a9e1ac1))))))
(br 169
(br 61
(packet 8 7 13 0x404123397d8fd87ca4585fb1f27a8f93128b1f84833b5c7bc7df71123e2b46bcfe07250a7aaf29879094964e4a493c246ba4f258f812efd49d4a2528f9fd5a18abd13f8fbf5236125a49e4b011ee8f8968c784a943b98ea992cc5266f24e4444cca484c9eb63ed0f3f880d9d0f0c18cc9e663f49ec4486b049ca22a915b84aadee872624b892c244265aadc458a17615a993fc942d2bb92c9e022735b24e2ee1325998a6c4545222fd14d9392762c263eff)
(br 34
(packet 7 7 10 0x14e4bae47e90115a81609bc2667f4d85da6d2e3049731bfcad84262f1198a4c599f624f3324e7ec7c4b859c964ebb3787dc4488cfc8491f92cc5263051f49c7b856b067211960c25fa47d27929bd568f24a24e11f5aa6566ff10945d2e938884b91f4cd366f136ab059e227f9688cbf63eff6081269d9cae4959fe3dd398bcb4254ab9568f15755a5d8a11739d5c548ab2e57a9749c2662cb)
(packet 8 7 11 0x7f9f44d95d3dd12b523e8091f404c626dfe4042d622b920526ad18a3dd1fb08f728b1f88bf41ff31448813fd5a45c4dbfe02c10ce7d86749c93c7c4b859c964ebb37893c7d011fa4048fcc64a42487c0498c7e235f20247e626f49852b0429cf73698b090fd8fc955629c9285b2570f53c0495860aae4ef724a0c153a24b6305373343a3c938496d3178087d8a5d362f11049956978bc2423dff278f814abb4da5c5789d4da1c98a4e6621a2d50943c9c424809bd3149c7c4e549b48c54244ad568721a294de404fa97a684ece50998c5deecb)))
(br 178
(br 61
(br 96
(packet 7 6 10 0x1094a9d47faec939ae2544a88f4ca247f80976b317aab19a1ae771776190818f3354a6e6235c99a6e322ed1211eff2321dcaa1de623ec4183b95667314daa52a9d1364947b9253ed3b2106d7fc04d24944bcccf71364b92547c059aad)
(br 128
(packet 6 6 7 0x15d0af56c8448d5e117217f845bfeaea913dae8ad947a7c8e5a26424d5e49d5afb90bccb4898d5d2709911ecd3fc8e5a24f0d15a4c52aff0ff56b364325)
(br 152
(packet 7 6 9 0x26d5333133c2c242458a5d8952ecc5548629f55635d3a9921e267231af0f968629275714f55e148fd9e123dc54aec368ff54b145d8a7aacbb40a7642cb0fa3b83ba4c0a6e17233390a75724a4254a29d0eebb1573bb1552f3)
(packet 8 6 14 0x4f49ca333313d94a32fd0a5c7dfa49479cb49185ccfdf61233ba464afd9491911940bec628c5207291564b5669548c967231d5b066ae5022cc814ad3613610c55585db153a2a48ca04968da2bcff54b140fb4f24a524873e985565d91f4347da4e8914954b1444a1a6924a2934d869f55e12f5f5ca759643486aec2ed5295133267190d79fc955e4643bc357623efb09cd6e33335ca75e6059aee92b915e1f6af2ee322667d47c6b91f63bed729d16642491d855e13a426c261558d72c31f1ae4b8aeaacc207d7f9850f495cb15fa0b3a3a1f492527b8c53ddfb4f024d3ab9948c729a276c3278f9eefb10d5789d7f88ca1aaf18aff3e9672af0d6687725ccd024cef0d4a4c29d5cccc3ed0d6698a2a49d13a7d8fc955b21))))
(br 121
(packet 8 6 12 0xb9a4a4a7d90a24c12c27fcc42bca7426c22ec2edfea9272a798b1410d53c8e324358209ead2a44658f6718e4953afb157adace1836755d4f0d908b92be1829d54c34315521dc2ec9ba3c853aff98ccc585fa988892e4448ff4bab4c109d4d84ea24b95d84da74b9538891369709b7f972bb21a22572a7229bc25c921fa893393f29b8b56a4e431f24aa283fbfc91c365a2a454a545ca4a12727182a77dab64301)
(packet 8 7 12 0x13942484a3e910ff1533396cc4b48852aea996c0424e51e472d808ff2ac49e02b3908f71f6112633ee67219cab48c91f2242131f8cd353f27323b0826d12b50a74484d88fa4d4e895aae4918ab47c499ff33adab642fd2c247e423fc3fe431f043a6dff3392843a9c53ab42b54e14e4d966660d7539b454ccca69d86803b8caa94dccd3b0d09d8f825c877fa6e66899892515221c43a254ecd19a1b5fead80b0435c1cd72ad0b94e93356a5c26d525a93913b215ccc52649c60bdc4c4c5ab880b5c60bde1e172f71fa90b5e3e6f2420ded7262c506d90bdd6a2467715f2792d1d561771923f0915d6ba02255772108f8fa0247d57277f8c5c8c91d9d271239ca62c524301109938b51729d90bdd0ecb)))
(br 127
(packet 7 7 11 0x1312221525dcc6af21111969574961225b57213275dcf415b0d609579894f12557886b05529b29221a97292af20ab6424858a4f49ec9d773322259e122bad759e4244490d345768a5356157642892225355d90a764f1f125b493f4f6ba22292aec446ce59e9e35e4a7f4ce5a0fa99152cd0fa799829503fd3d33aba4ead29e15b54d3e62a48ad9aec12cef3496ba3ec56eae772ce63a6a764301)
(packet 8 8 16 0x55c1218ca764e2b487a6d8f332ba3f492a758e0ee9d121b092192a4e4f1f0abc844cc3dae275574964f0127eb78a514a84aaec22136f55c55d6d5af7202ad8b93144b8a5262b963a76661ae9b086ccd3a978f8b923c90a6757203275d85d93f5cc649387bc9cb3c7e13610cb8693a12a9d3155219a1ee6152c34938cd30a755b21065c34848c74651f2328f89de64ce4abd52890a4b0d5490f47d73310ad3353a35c49e4acd868cd5cc052610f49d773d24f010658869855b0f909672735b93bdc2036190927848d71332792c7d566f1723053626c4c6df3d262b90af90beece232c11598cc864e2435b111969094feb64c52199d9d8a4fc88c3c56e4221aaf3ce6767111ad8b949667278089ec442548f9eb048698ea9111459272434f84aadee87))))))))
(br 126
(br 145
(br 160
(packet 8 7 13 0x119494b38af86dbc21b6f8d8ff0cd439f41b6df4bb390d21e1364f8d9fe2f3d0b28fa878691912e8d88765c362f3313716f8dc5c32cb33f8449f4928895ad64f2870878d8cbb389b32e2eb15790d1668718b8dcdc99892dbe371766c045bd3e0d24cd1f0d53c8988f2b66114b968970f2afb794e1a8905bca6ac8d61b3d4395b5be6e15625d973d13d8d9fc7f8ff4b93d8d88765cce2ec503f5588f4f94b2eab7c6c406c23351f3f438a5638888ce4345286d66d851e9f133869e60d25310dac8cd8096d1e87b393d02b6ab3386b345654f24aaab360209b86dbcaf9ec6e2ea71136282d59b01222053b7d863a89b151ef7)
(br 88
(br 139
(packet 7 8 11 0x4444f5728689f29c978c961909b4908b99cb14a284bc66aa273559a89d2aab94369b330ad89a3251c90947a29b452919a2ccc9b5c9394cdfe6727a0a586abb6f8889b16fa6b14334859ed5415f7166c96031b0ab3b8a52728899c19d4a612323ba153e156c5136a2ccd0ecb)
(br 146
(packet 6 6 9 0x51d3330dc48f91fac8ab31719a391dae853aac3db1e6b3901de67718c8c78d8b3967b8d3c31c52a1ec34b0c7a5d661b2900fa5331a1c775784dabe0611b53c359b01)
(packet 8 8 13 0xab13ec511f80890cde1a9b04f501b1cdc8185ca1d97673f82998a4dbcd9e18e7b7b887172ab256c7a3a2c22c4354ac729622d8a19c27b5f4592c4598c8752ae5e68da9caa94b594b5869612c2b99a862d74aada63a4f421d4f6f0a7aacfc809719ed2e323cc86d2c5b61b93052d2de615f52dc636a79489b22466ab467a7a59e033528e434d26594750a941dcf6658b980b141699ba7c873f87ba39f4404fa868809f5966299eb50ce0ce43e5e36a790d3c5c83d8ee1a284404d30d458aca6c13c5b799194a4a665c350e0c5b0c74578af5c8b2a85553b90f19a39ee232b919a43880d56cf0d23229572670534d8c657c2e63221c80d7e1b6725bcc43c6d4f33)))
(br 142
(packet 6 6 8 0x4649b92e237612369f53c04147b0ce64b132ba89a22334156c55cd7602f726e2b499a86c253c4d966b5808b6d3c51eba40ca726e97a7d858b21)
(br 178
(packet 8 7 12 0xa726e0ad67bcecf210cd6083cecf0d90cf4348991a4f7059c856a484d2875c9674dd2916b3d66c045bd9e2e2cfa593d434314993f9ec53b365226c94b360218b4721a19a9f21e0213a9f21d8a7f2fe10eb326636cf103bf8670d26690f978da9e434f019d236f17a53d86722c2cf19f190c53f8acb1cacc351b292b301438afc0480d1c8710d2be0294a9d9b250b0c863221c3cd124d82ebcd4e116f30f61ecea9756c844349e43c66ce4f5ef33)
(br 196
(packet 8 8 12 0x1138fa842271f50c947b85c8fc23d4e879e889d14f70a72257257cf47ba1e2f1113367853abcad1fe7d14eb39e815f5d52cf4b3cce1b210e620761ac85a8da4b445d03accd6c6875c857cf423cb22cc8b2566c049291222444d02c550847b3c5399e8715a4353d5390d46c99a3d12cd8c8b798b7f16f2267aaf1ee2be7b5d888f721b33161b38b32cf335a8af32d4b3d2728d8af294a3a668765b164215e15f3d5a8814955acd80a7c908b98089bc846299b0111152bdd1652d5b51c4399b01a78b3c7d19022abd9b01928aa8874ec6419ab927d2e43d9c52bde667b)
(packet 8 7 11 0x2b445e3f352662c3178fd545c4b8a663e99c942cd9e4ce1a32cb34367b211ee0da9cc7c52ece29c4354f75b7cf62f1107910f355392156888d1cb32eb671674f9e8cf4cc295e643a9e1a18e53a9452a1c4394ecd92ca4ae9179a8635667a26a7d15db3d642c385b3d8d0e4f44f50a871ee2767a33caed6642b510e32c65a1e2f355c822eb357cf445e375514e29e672566c0447847b3423d9e53cf45be731fb38a6a66536de33dfca5b2c4f49ec46de19b01a7c6e2e32c88a949c8f71315a3d8af659332bb6f47d868e13347d85ee9f))))))
(br 103
(br 142
(br 144
(packet 7 6 9 0x48ad481a9463a6e22ea5a4ab419aad5ac045a9171ec9b0fe3d865206a533d3d724046383deea7bc9d855afb08bae6929b95b26ea4a955a264b90b49e57237d249bdb69e2e45684b9ed72529e457e92162773da46c2c5)
(packet 8 7 12 0x16aaa92966c643686d668b517442ce430a52cd11ef75c827ceebd629190214dab984d9492a3226623cbd9cd1ecb130b54795a4258af738d844255d8f8b7a74adce62611f452b45145ed25f6c57bc44a48b313e1ed729b428b3032ae4ce1951ea70b29f847c7f069b46824df74509f599f64dc4de3f5b47d748b9175989bc7d1f4956839ab41cd7a8f2af177bc041f41f4d2a504bc05615c855a7d5a851193e894ac2b90e23ec654a156ad1662cdf6b942e14da13701136ad3142955ac7111b0877628771f6f70ad298ab3b8c50ab9ae93903bce6c2b92b6c087dd862209d2a87dae50b619cab44dcfa5cc066ab1))
(br 151
(packet 8 7 13 0x19a2cf4944c5c4f6372907dbcd0e16ab94a59b1923e4364a10225d72859e822d8a47c2b6675540c5c267558bc367225cb52b25ee725b14b4ce2e698c94524b03109c2a1446e7a25ca586e0652b128a92852cf61a14eb529459d0d998aad2e3f178c8ad17a6359b2504387f22a6d7aa594b04ad88cd66ca4ddf64cd1b8f8b5494b3ccc564ba2b4a75ad6c4b95f049a5d4b195384b9a464d4acb96536564494afa9d4a4f3355b6586862ccc525599bc7e2e059ab607492ba7d81b4c36549c348688714a97cdb16532128a2bb8da48b3d248489bd8e2f451638bd545284b868a4a25555cd763e15d9fd24aeaaf552ab372aa9c853ce5f6296bb0dad8c518a990c5a4a8afb28b5d42443496292fb21a14e79a4d748ab5a965255d450b92250a58cb1d154b8512e7d8abd562f0d28b490aaa1572185636535f52d767b11)
(br 88
(br 121
(packet 6 6 9 0x8510aa50fa3baec528831de122148694d729709e12e4b5284f1dc5cc0d16a723646d4a4268a5be4a4951bba8278abc34ee13d2eff14e4bc7d064950d2ce496135511643807ece694b9573bc66669b)
(br 136
(packet 8 6 12 0x27c2963214b5cc862621c2d99e36a716a86886a94a7949554f636236a78fd745144e55b5d8f84d93c314ba970ff628a50ee5d5c99cae8abcd55d8d9f67b0913e4dd365bc90cdd7f2981f66a9b13a9f135a59ee63e4cf6fb0b62eca74193d18a5cd1c59cdd1609e834d9210b9aaa338bab825eab452aa5568b0d0a5869553acd52109d136559d66a4de436b10daaa335729862a5c4b916b9338316c20ceb3a5935aacf63717)
(br 148
(packet 6 7 9 0x4ea6c7d892d2e3e5515a2e63e8512ec524a7d98a166ff4285285cd66bf0d28e25c67b3c66076b03161a777f859e32a716686c96075724a31d0a14e14d2f57628b9b1e3f1b)
(packet 8 10 14 0x5689786a7b1f0ad18a910ee9bb8c9499909569558687104da0ecf5d167afc364b39139a795551420e3f650b59cdc612033a0cfa2949d2cdc64b1912e2b4c53d889122c510d4ba4aad18a19a629ed13852890312f1f314cf2102dab53e16c8b5396f4d90a2ec53a2c9c884c366a2724f13722c368a15a7f3aa6cee0be8b176832ccc5919232999337fd550d3ba6eae5542050daad148cc84139aa93e3f6310d465393feab33135b48971de336f0893dcde4184f3dd162b2a54b82d87d55ab4514aab913e4bb14ee2e4156ad2e66b0918a99ce50b6b24a3e9664d53912545c06aa3344bab4536aa778cd5ca615b090c589a022b6128cd1462bfc14d2e1548c9a44f68a8545ae4ce24a514da62c04314b39e8c580a163717))))
(br 169
(packet 7 6 11 0x23e2cb256684b4ff619ec243d829612972cd9b191370f77dc3424b0166c7d1e4f4a5b1e364642e34b17392b363e3edee8f18f1b228fb11b4c9197da1c5163e23e979e885236b3439ef09081c348da3d5a59b34f72904f96745119a2c7d9a2cc3355a5996eae4063717)
(br 178
(packet 8 8 13 0x2341948934a941dd769b08d52ae42354e0ad49d7c464ca449362371f12e57d4f0d569a54a22c0e6a756a247b18e29c869f693afa341170d528f6615c93c23669538855285a9a46386912f019bc6c3ecb52dc8572870ad86892c063e17280a5c4bcde3603ee6f0d498734bab447e7a21d6ab990b344ccb0c96264944bb361253c52923251723da1e322ecb30a533ae44dab4235663355a10eb319aad3a85ca5c59a1d8a7b13a56843d2536464b91364b8cead8f8ab2e492ab61a6990bfcaf93d4047fc9612334abe2c5392163ace3657d091748090184a4acd8f95f174798fb1851e8714af78682052eb913d5c93c31642215362148da069959a1cf708f24b0d5689b59b34f729)
(br 196
(packet 8 8 11 0xc5056d867a7921a2ad8af71398687d29889314cf13040a268a4f5758d9010ad514cac186b34a3862a447d5a88fa3df61f4554fb0d8b83ccf48f85d9e891b0b16125749d06721e9289236236790e6834dcf447cab86db0cf612293217db154b1113d848a52ccad9093d47c26e36871012031f5cb341dd765383ee125293d5b21798b94345ca442e6aa43491136c19ec245a8cd19e4a3fd5b210b97b86d2434966c062e8d08708cccd2e43a6d7259c909e443642cd5691f49462a7b0928a0ee4592c64598639055a2acb362c85fe0ad3dd1e2271f5cbec5541cc39dccdb3d5685ea144fa444b5eead62c26227b)
(packet 8 7 12 0x22d1b2266694c428ad3164219e2655d1b6696c20eaef721a2958a29a9cb142ab7f8bcf4b7d1e26086a36a59ec848d8ab4bc7cf2294b0b14479578bcb5ef112124f453c06363363e2ec638c752957296faad13daf8fb208535aae64249452e3e2e52339149ada3f217f832699c4ec33923e9291fa4c8490a4b0116919b492675519efe43492c06ae15529a5cad29cb38ddc48da0227b09294c18689ea05010775ac85734d8b847ce24855a3ec53c6e9247cabc6e7a59c90a4e1aa514e59d6614f0166c96528d)))))))
(br 159
(br 121
(packet 7 6 12 0x5065297129878b58d87b3ee968703da86ca1aeada0894a363e4a46bc6c4941f6af929eeca4a45691325a0c3602cd07dd243355a3ed4b0d94a3e1253d8c124a7b4db349780c842830d998576e71b0933157231c971ae9356c36532f0f63fd360fb494f69ba39332669b0f625769555374743852c3412c25a6e668b4b84865711092a8449c35162947f0feaf7dca58eb1)
(br 127
(packet 7 6 11 0x14bb2d3d25243330cd0ef0d1fd1631c63a1a7f928909f49799812519aac92a329b3b9f4286336b232484639213bc664a7ba3ac455a424868e1dc8f6b87d222b32422cc77928486b689a0aad0e50496a267b15625e53e435b3db5d2ec5)
(packet 8 9 12 0x25cae9f7290ada4bdc8da3e47dee0fa42ae56208518aa75cac6d629d013dcb78b18083dcb5ef5fa0aac539f68688f9ec29652a0a5e4217297172c718a07e6352852a5d5aa7589610ae9f72f5cd25ee93242506563ed2b9788c8fb3dac68e15b49cbc24e9286d742b64e5af2f49bee522eb2f15d97e141567b18e3ed732f44d243ecf7617b9892b6f72ce21572b180a1c56d5d49652466667b92b14162c4c5398e28e7dab9558d892d1c9731cf6b10214fa774aed608093a62d6dae773d9114040a5629be574147bdd56294a0c951914e638b5a3e0c53e372112e1b51b0ad36a3d4e4ac4a603476bb344849ca9d5d1632594a672f05cd3b11a491f11f2b80bdd271d)))
(br 166
(br 136
(packet 8 8 12 0x16146c5c0a54fb2e2e2124356b61a9c7c3ed175be028723a28357428b7a7c62c768e52cb7967a5a7d1d8fc4ca08c518b49a38b9027d97618bd2e3f212424d521848fb16f8f89adbd1b539e62e52c849f7212de46cb8dbe2e096892defb52a12794f91f11f4f94b43bec5c63e4396f0cb8f9e53f17a9862dbd2b1750ff43576a54488d9ff4b62c86833d09eae465c362e11f1f1f6d7067529f6c54f835d3f1f11f65c5ea640463a1b21a0901077a3852dcc52d853ec58ebdc10a584aab907da294b1911b1d857d052ec510a4f702849612131f0b98bc668b8509a5ce035d3688fa8445d3b010f606d32cc71746836d854a1127d1b50ab99a88f8299b6c2a50a5c7ec2c52ae0b93162f4bb0cf6420f73e941abc84303379ec6c80c7c4d6022d73555cb78aae066f1b9e8a515ecb8fc5e1ab1)
(br 142
(packet 7 6 11 0x163092428fd2414af7b08b19c8a494711796e16c2a590ae489850a146d588cd2124268a0935ca14b540ac63f19149898b9588812b7130d74b847af54af7a08b146c35d26a39498bd8642c509bd16c221442ae6ba16620542585721a8930b330a848bae6aa8509b5095e116a14f9959a25a2e47da2a14558795a572c51aea28852ad8a7b7b8b129f1b12e08ba5cc2b94091712d5a69e7b4ed864301)
(br 139
(br 128
(packet 7 7 11 0x29e9687142cd214ab93d2c70221b09a593727b1b669d417165d2e3e10ab18c8b111b9b8b1b0a361b451662bcb91726f2de8729843abc274f2b965858cacdbefe52d335bd9687c4855a2cab9970d0612150f894f82255e6586725d725512e9d0fa0faab84899a2d728558cd42c4b94b8d72c642c5)
(packet 8 7 13 0x242fb05cc8692c50b0b2e6b6f121a4890a25721131916190b153e4e5210fa1f5824dcda286431958d1c35ec2274b098a4e57297aa89c875282c14dd545fe8361869550892c2c586d06933313918b213353e48426edf1914b0d58859dbc3fe735508158ac719339393dc52ecf210ce2336f57ac5960b3ae69b86ce4436e6b1c642a74b8cb05212e62e6b94858a9315540921629638c8466feb1232c186a7e5f1f0a55882d4a538983811961828daad861a28e32e3eb121b578c89bc6425e9738933176b319614ef7609f56a6296155c4da4c0e36199b2d4b0da082ad96a516658ae452d62c518a468cb2cca5aaec5a0bfc4f9575994162c6e433d))
(packet 8 8 14 0x119272cd11247d4a438c7232b9a3c844854e404c543d048f901668c516f8dc050e404868a15d9338fa964223e31e8e1125cd1c9ea50b990b34142af8098a87b28a1a09ec9b82835737c6d1f13726e36879e82af551433780c6c80c7d9a56d0d14f3d59c6390350d1cb3c7e428d0abc6429e831b9e8506b70d2f71b998fb1af338fcbc29f012e262cf6364e63e097a15730913a294c8a1573991f612eb92bd0a06753abd6a818c8abc6cc70c744ad431e324ad72a5908a70998a124e12a54b841916a52823a92c9353cbc486025be7a31c62ae5128786ac427b4b90890a6c4364299a263e55490cf48f89f8c919053ef71952c8693472aa0eb218690d4867a975d896c4c19496ccd4a2973353cfa4ceca0779e9f496a96874f91f4cd4f9782be267da0c858aff))))
(br 173
(br 127
(packet 7 8 10 0x5dc642cb3d8484beba5db1683210d78885da3cc71de131f1098c84868311045a845e505771933862d04315759ec444b8c71dd6319052a5c578eeb19e82c6d25fe833d62c84fb57232157316830d848b3c263f6f2265943ea5e1aaa8a0a6daf33)
(br 121
(packet 8 6 12 0x55e1f2921e870d78fb34b3aaf211398f90131c2d6033710e3ed4b0d909334851f3de242e486cccde27a86a951a2af333d87dc7c14f1957ecf332782becf331824a47b9ec3d0e13787ca45ca1b210d7999f626f0146c7d9b652324a459d5e2256a879e821e1f2966919434b590d045392e2671f3d91f485262bc22476a70b8c661e7b10f2787f19c8f93d4a93a38a721a9b04f53921464869f72963a947e2cf334ac7d8a54de1a5c4854e6330f43ac44249ed5c5d87b4b87d8a1b3a9653338c9210a79ec2462d04948a70bb19a93b2ca4da29d8b5704f6b8bb09e935387b10c5fecaa54bcce1b2f)
(packet 8 7 12 0x18b0d0a511e4258aad4bbdc8f91f23eb918554e1e576573d0a75a8975ccbcf20ee19d4eb903393d4ea525e9758a4c23f5d11f4b92d3153d7bc24f64842c2bb96c4c2f444df65af7a081f5362d4429f51277029b1612972de09b3eb047ea758aac5064257c96dbe26062d072f81958bac64f71f61126dc0896d06de4a6bb3d8793708b4bbde5e872ae525ee29c8fa5c35c4e83f45b154b2106f62957a0c4c0c590dad1faf8aec854115a0debd62d854af7558629f72106594830ca5615688f29e32cd1165754e2bab92858eb118a659338fa5d271d)))
(br 180
(br 82
(packet 8 7 11 0x44d3588888ab4d708315a6958a84c590d8423ab2a84889038eb1643492ba45e42504a0cde221432112b62c24476421572156c5c2b4e6908b10f6559862711b0bdc2c63a2567dc0e420fb81ac44465e55e432b21f4f6285887bc742967f58c45f73707f5882ae7f49c7450a36132bb0866a5ea12c45d95d58bfc2974f43859b1d631b033985429795d58c764b290fb588d74863623c56bec58b16121af1b28212538d75630916625c104cebb628bb65c85fe2c458cd46593e5889f2c6e3210ff236a723689ba82ad4e2ad764192d062f3d)
(packet 8 7 11 0x2434908bd566ab10cd0616bc4692f7050c264b292362c4a75684d9ae8d05984cd62f3d0a18d9210e7458b841c944d9174fad453c0dae13e514e71766c04b39ae282850de4c9454faec3351aa78b84d4c53fcdc35e373d059ede8784858cbe3b25948b111bab88d9fe6f1d23a056d159b1d4287f13d46c842b59b1d5a828b4157856d163a732ae4b1780acc223493e8a4cbc4762e43b2d42949111ef1d23a3dedf178096f04ea863a8bd2495ca445e9246c90c5e7a459a858c24b0a7b292822aecd8e888a534b2133d8d895833b363b458bc050a14142c6c3bc8484a6f2925e9491329695c06823de131115724d2f959370b909395c26ae0f293a7c86024ac9babeab2932f7bc758a97))
(br 96
(br 201
(br 139
(packet 7 7 11 0xee4fa848cac49096186935a4bdc2934bb8865cdca4ae34b4fc7c2d8de23ead2cc59866accdebb469212c24668a2b6122059a7508353ad44354e65a95620bb84a4a4266a6514e3987384ad42d74b538651cd5a2b47165a953f3d14e1327725d5629ef73993751453acd0e10e9e95992985ae10d58d159b01)
(packet 8 7 13 0x23f491af3d5146ba3f5513d848f7a981163f539f429cfb0958aac3dc7bd76924a6325246ba267a2ba6580a1caa93526b497b8aed2429c770d8f844a450915ab50538fcc220cb2053a6e61328e63f56a967a4f6029f0b1a387f47d2e2947d8fb58ca41f91b43c041427721e0246443d5563470b1aec7d3626c509091bd37472ba975d823e4fafc8494a7b2f1163184f5a831c9e3f1298698d4ab153bcc2335558826e1b21056a335558c245895f90c963e2c45da9e2c6130d165a7c645d9379790d2eb5f58c9652ff))
(br 127
(packet 6 7 9 0x9f24a16592a8642672428cac458886ac486942bb90ccc12eada2a42464296ab25ebf21b28a2a24aa85dc5e8ab188c7cb28569428d90925149235369d2ee5e0cb8684bc355aa516686c956329)
(packet 8 8 14 0x13d121b1d255509752d14a2847cf5215153efb1559ec243dd012029f5a9558482b67a58a7c58a520a797ca69214e58ab67b5f52d7421d964461a19b014ce361ef4910f3d27a5ac84194c266c07122ec5da049992580c6c2750e27aa57bb2ea613a3349da2ccc9090d668893387965c7c5ac56c268a5bc5d99c33dad1b2d891294ad226233d2b28885aa1e124cd255159b010ad5abdd3e5248ca92465494e955466b333232a290d13a49513594fc7c55666a28a71454694a9f88cf65e485191193e95a9d07d368a2d56fe2b596ab1258080ee4556c266a232a588c3563172024d59a3348dd250d4064219aad089275365d9941f7194ea945d84cd3a46d7721afd94f60b54da2480a429d12e2859abb46886c844b9771921a3ee331f23f3d046a854b29978b50c73e95a0cb94abf4b2234586a9562f3)))
(packet 8 8 12 0x2c49b9625dc845da43711355884fdc4a72b242ac6325754b90c5c428894392f45d6251497abb1b5382c6a7175dc44438871feb184888cf44be3b372223ed8e20640d4b5d4466eb13f976162b92948753ca44de361f68543829e8b29588d70fb3fcde3a2a71b1538dd149b85391d28b6d3fdfca619a2ab45588bba9dfccf632ce3353e2248d538516cf6b46cff4b27a3369216335a585c5619aac45259b1da2dbe2f0106f119b0a7e8a20453a3d9a8994557563978fb18f5d14e484b1aeaac9b8b0d1458d561229caa93d29cf2d7aea7e224849ca42b50b163a6f2507b63c25fe4e4808cb9b8b18cd141bc66a1a7f09113ecda299efe43417fa2a04ce9f97d8c1bc9716252a7d9658ca2a1a6f97d2e2f1f))))))))
(br 128
(br 102
(br 121
(br 88
(packet 6 7 9 0x4d96b2109726eaa10f336bc6c43929849090874d92f653a844a6d6b0d0854990d458975691b2370d47d37450775d84e9ec19d120eefb3da855e2754507f3b840d066533cdc2bf213db5d3725)
(br 160
(packet 6 6 10 0x778692791abc5a55e0c20873ccfe8b1b46a2455d26998ad3f8939dd7635c8d93f86d5c84d544b6368521b4525a8dc955e7b1238686d27b5527f45053569366f8d95727b272ae8dc361297)
(packet 8 7 11 0x12724e25c91abca71b035c9799c6eaa1c4cf5acb4938bb3d92767c944ce362132120d339690d09bab849d5e1299c6eaa5644ded221a7799af43fe8e9ba363fd1b90d364a49c1b4abcceaa33d6b1b2362671baa87133d6b2d0cf848b54cc44abe3626cbb28e6b8bd44abe9b2546e245c8c14d893ae4608a167a0e1235c4b94e360af26df7210579945db3e43258f84d99c972363ee43491f6284adae8a1849b4468a6c2493beceaaf24a4965a1ff2590db449492cb45799f218684d926a90ffa6abe12833d896a545dc94243094baa49392d26e7dc84ee4bab49682b68b217da120ad4783ecca7f509ecb483ba86428992abcd365)))
(br 141
(br 139
(packet 7 6 10 0xaed04b5166678cf19e9bbcd542ccb62675d5a8b32669b12a4d9665baacf45ac949291d678b5cde9b45173a98494de695384f667552a7454b843cd2a70b796d4e2c4556ff534dccd0e5143c912514ba256fb0d4fb0419f0d2cd6a2e2b515f21928a9d744def6176e2791368edae8aad)
(packet 8 6 12 0x125afd1408d479675f9292e51446c954f57049ab68b2731667823d5acf1660de5569f4d29aed2e0da24aa125f42cf03d8975ddce8b3f938c10f69723eb36bbfc9296a16b6f49d9e05baeaff4f9989fc852724e9f197b79272c4929a5828753c8c12ab3307232ae1095ea346a19453a54d2cf298b509bb3eae5794e7a35c92a75364cc5aa6653a7c4795d14f5f9fa4c1a52a0a9a2c94f621279014e5b37d16a612b6142437ac32534aa51ecf569330a64c57693a7c4a91e26e6293049d54e25552e25e6e5e459dcc55eba5393b3d0b1d))
(packet 8 8 12 0x4cc9bd942aa534e921a2c5c242954ce5aff10db296226c224cab153893d56122424aa2c94ccd190da232b3aac25fe434908a6ac4db458bd5c7fa2e16c4f9fc7fa0d9e1f486c74434ee8322eb3ab89b19ea712922e9b67927599bc9199e33c7faced69f2984fbfc96c8cb32d624c59c0e52cf338b326e21a4e9de065144359e652764f1d12d33c8c3f87f06e8329b334f89f29a9d1fd5eff3d91f0a7abc0c96a672314e90c5c1ec84d353e2cebe056c34d7534a69f99bfd825951f283455a45988c83495319bcd144f4a9d84936967c7444877569410baadb0867d5cabd3632136d791cb414e8d958bb176c115a49d6557acc2b506cf7f893acc51c3fcdec65bd699388cd848cde4b08464b761bccaeaecf8ec251f25)))
(br 142
(packet 8 7 12 0xab2c31b2aecb06f12a6d8d91b2aecb5ad742c35751e2217311938a693f32abc25d3a9b8dd1445d965741667992c0c67855e8a6d3ea149756c242ce4a2ab370f34914f988538d567178d9250b567892cdc42c5ed31ba283ea14b519e12a8f49d67252aa1263fcdc2152a97a68434b95a56a79678850a9429695a9e41cc5cd6f8bd4d0a9559c6e133d28a11ec5b48b54b6624b496b1484d169a0a92ad8b2d15d329234784795d309b556b50633c8aead65a12eab0f361a2ae622f71361fdae59884d3c5c9af6162867a8457b1462897169a7b3eae2d62e23048c5849534b3f2f5f538cf067d7612979bc355a5341fc95d3493d6caa167619aab456c8d9f52e0776ba644a5ae8129a8d9f5522ac4b94d4a5ae5d4eb14559322ad6691ad59721)
(br 134
(br 96
(packet 8 8 13 0x2d44a91722f535ac6c3cd2b2d2caa69e721252103a688ab19289e9f414e6d81cc52a2062465b3e816d0f034dac49ea22446fa9f22e27a61b889b88a356a09b27cc2b507f2971b3e94b79a565a2d45f56af390b5c496665a94b04bab4d252c45a54ee52d96b1a2846d8451531ab87b2eece95968fb2664ccee5353b2529a576621f46db283ecdb65a2a544f95d2674bbead642ff0a13f8a17b845e6af7093c5e6a40e4ab156826d1a870ee29c3ba6cfab15a8b8cd53146c4b9760e6ad4f84d8927758d343d87b4b87b137335d89b09b3bc9562ff1762ed1a21d7358bcd2b09)
(br 121
(packet 7 7 11 0x4c42b64613733e7a8d0fab18dad44385acde37451574b9ae2d4af438952340c28746ad67b2d26e59e4a0ef57062c6d4e6d9885aa1c4d90353ac59e59c56d2b570ad3a83fcdd314ac6d2f0912eab93f2d48493f3da571225cb90419ed5229c69172549ec5cab4da95b282a47735cf72504d9dcaba9e064252ead17625d525342067f539094bd94da952d56321)
(packet 8 7 11 0x9b1ef2d08b588fb24ab14ed145a8a0d2e5a28a2672da5a1c515fe84a564a13eb509f5aa8b2723649d4553a1ca2859e82b596cf4968c50a72acdab55cbde228f15ea2a1212734bfd094a909588cf0549ec9f99e9bab9dc9fc9e422464964e7bad427eb1938b17bd145acb6224f429e97452c45a94f90a4e4854f230af3c8579e56a2cd6b172579e68a29669145a6acccf84c5e36ad141a2846ad458613171452d64e49d579092788d6d6622eb13dc7b8f725cf22c5534524a16252ca0a5e8aad8bc2421d57a5c869a2d47bd7c90a2f7f117929175aa6c177172363de5b115acf66216249cf73311ba084da350e49c549c562b52661368d5acb45854d999615ac8646cb)))
(br 98
(packet 7 7 13 0xb15ccc41e49790d34586432327e84bcc58c44256362373307d566365a52a46c91ad27d0f33146865aad62b5ae854a1cb10a958bfe8a0fe732baff07f56acc234e646cf323e961575d10aad58b3e122bc4fa9a02faeebb312d34d658b127d650c254d355aff90c9484923a79251615ac443f867ad69f1b2091b14f51dfecb908ff2c2a58a7bfd2129c6c93a12f34a82c28f4f877a0c45ef2d)
(br 94
(packet 8 7 13 0x3cc49ea64fdef1108ba5488bddaec10ab32e2e2667b49de7092b2565032b31b24e566369f5a93319e3fa66c114b5664e45c938dad6d20b559bfe1248ca5891d2e6227c35c4f90e438da6eb2c10d79191b8b8f3237175ada45a9320fe5b2ed8279c252b2514f429239991b2cb230aaa6e6232ca3a6cfb115a89993324d0a24e919f56b1b0479f44c51f415ac4427dae24733049a14a93ea12b547c967a2132503f99e49429236092399c6c1af338da12f31321e6ff5aa662ec3f976f3849252ae7f17198ad6374b0bb84811e7f2ee12ff92d9d2a09f11eab5ac45ef2d)
(br 90
(packet 8 9 12 0x4848c87732e43571ae2ec9b49c1374b42b5d2a13e7f2636f49d0f1b03fa96d78dc8c9e88da1c5c4fa84cf44d90f2146bcc9a851d1b55aea8233c2e7128d1524c523b3d067a27c4faac234dab97bc445695e15eada289324695968ad304abc84ff24e90a13352fa4267a4d433d528f3e8c111e90cd53a87236939279a8d79192d28b21595fe950ff5d8994444c532ff5999e13b1b2375d19e4acb6465d4f8a915f4523624f17a9d75092d22475d5163684cf42253a4c498ab31b479034266a166ff1cc0ce2dc259e8f54a1c6b91f4d917424e648d1e25a5b0fa84cf5fe951765788733de65a54510939d95ff2146860c24679745392a206954d89526dfe8d0c14d92310b5d8d89b0c1aea5467aa5fe21c772bc4db0449b2d567d1236590360a756325)
(packet 6 8 9 0x24e69a287d19f459e8aeb0499933a2a15621e47d8f2732baa2c9c3d8470ee9b678c14faa642ff2bc9b81fd2b3d485fe15e7f49d660e67f10ab16084dbfc4f8fe2cc9f42ac59f09)))))))
(br 121
(packet 7 8 11 0x28450a945092f5b1354ccc411b434c6a55087f10251e668714781982774d8b902b67a4952c352eb110d9981ee4aff09ed6cf677a38a508f4a85aa54a73d93aec23e7a5892f21a5c8b9c95766124a4352597ca45c81fe4a693287f9a449ca4ef650ee4bac54249c279dc3fa4f2f21a5893524e39cf49ac34f697568850caa108527ae445ac44866e55c92ac656771420e7578d9570969154b2f86a5d36cf)
(br 96
(packet 7 8 11 0x26c23d0a2150212e479eec2ad0fe4951e1844366a26e4a450ca2e63726c8b653d95519453cce450433ba6d1a434bc8a9c6c965ea11572eb2f9e86d136cf09b9ecbe6e0955d8ad13e16d36cf266bb42cf6360fb351769508fab450b3c4f6aef74f93d46c52cbd4e6d11ba9aae2c51baacce1b170778692e495661ec267553dab59e1ec7f21a19e3e9f08c99d428f23221a7faaacd76ff)
(br 141
(packet 7 7 11 0x8baec55e4a8f829c954f89ba828f49c742e741aa843d768559c5e7b4d0599335da167b3107d4d955127352d57246433aed4224c97176a116a1427b36acc2e52e45e669b4293706f2d9032712e14e535553d464b64dd5d1e23c42a5c4867b1724e4974329157aaa522c52f9ec755acf)
(packet 8 9 13 0xb109ac5d624cc8f9fe7fada5caa91f86acc8e87525361408814d442ca54212f5509b5c83a8f25b86cd562cf050b3e528c85d9ec5ab3d198e8852d452a545c847c9dff411538bcc67a2c2cf0adc766633c1c461678aba4e531db089733e1a33c54d698e9c453d04117bd9b43f97b36d750ab19edd43dc52b3c529863a33c486baac94b4ce82a58691721a434e2a511799d067b8556cbc5884a8fe9305d9853e12a7308f339fd26a121ab15289b9fc435629f5987b1661ec4a9668fa6c9c0fe4759ac5fe29c20cceff1625bce62c61a7f819d0a435353fa8652ad059c345aaa63a9885e9531d053c74cb65153999fe1640fe65869531db098499aae4acff2950a3d9f25))))))))))
(br 94
(br 124
(br 123
(br 101
(br 139
(packet 7 7 10 0x48c344ace6a517212facdcd6b59e1a9b27a5092b10a9521e9e8b112ea195d15722a4b911d9e90f21f455f848a6ca2ac4ee450b1a29c61a9312d4045ee8b2b5c849ac49cc061a870c5958918e886a3a145b5de6570923a2692b435fab93b901139a7cad0eab)
(packet 8 6 13 0x9b2a4a50a909750a963b091ae1229b0e224576a937896b5c58612a2c754b0d062c26925161a1af2d5167a514d792c44589423032b5284b5336ba961a4e496b5e2287252294b18b4a46f26fab8a915943a966e1e357048d5cdea58e848cb4868b94f51ea515211a774f6be4dd3d96c44a491d5267218b2b2833dab896e2c9cca69e6f87aac1f5221762ee5769508b127a450f158572711370eb3d5c8246f2f1122b13e92f14f929142b9612d32597cdd430913d51c4b492da6534f99c063a23b4516b4928b3d145b5937516c7258890912d928b0ca53d849941be8a4e6b2272b0d16d609e1b04fa2cdec69b2d64f6ae26ca4c96cf33868abca44ccdc53e0b0126e28652514a28aec456aa18ed2424556405112ae88de51e15c6f6bcf4506ae14507da6c263a579bc361e93))
(br 71
(br 146
(packet 8 8 13 0x8735d42c701bdaec14e877489112d44265691938d71ae48c050a1bc4aeaf1d12667c24e69f0d74e8894890939909549230c14e89128d2c4493aa9899ec4f9821ec935082a482936b842542cf28a8884314c848a6732ea7c6f48aec9b93729814d527d112918883ca446b9f43ea4c6b8d74ac8aa52b90922252cfc446e72709cdbe262a448b5e2253439130918eda46ba27671522461250627572c2306e6424a29836b95c9cdeab027f6920aa6ba09d3dd1c275af6715d9f9015868f1d8291d2d635ecf338688914a294fac125e528732a4b4ad526a18496f59c235825098f47145a3813cf74727edeb3c8c379659fd06260a6a76d223a80da6bb3f07ba3ade97cb4429762863a0c59ccf723a3d1462e8a13d8e80d2e229b)
(packet 7 6 10 0x13d2944f5e29327a27aa527a50a4e3b090a584a0227cbb0b59be524ce47018284daa42eee7270faa586b0444cb550895c3d13a0824e132b44ec242443cceac9bc23ab550a4e924b494a5a6f2521378795e5b0913649cce1afd1528690da298a1373d1fac54c81d63a4758b372724dc5c9424dec2c58ed244bc87ae65a51427e1ec58ecf61249cbb20223b2f86a6d6b11))
(br 61
(packet 8 9 14 0x4f94b1d1424ce1a91b0448d0955bf443d4a2947eb153228497b161311125426224243067a2ae4a7d13e27cab37c352a24a2ec9f97c258a2ec4966e9f12588aadae532522961a1e31d88862d7ca0c8dfa2ec5268210f390c2548d742d7cca1ae794ea7c3046b9e62207d50c468a0de531ae777eaae4b132220c2757e897b04a2c467a48d1180843e12267053794b29097ce456d4f96c3e122833929f0f99bf45165f11868246529b98f470e33920248896c45099b93923b11a284e58309639f42a4571faab276264dc53ed2a5127391262ba5491537328e7478496926e7f13a4b66e910e74588a844de2218e31d830525b1191b5c2bf1da289cccca2c446ba95825bc56696d7267397ec364a9b)
(br 151
(packet 7 6 11 0x23a9917cd74ac8890d4a9429f0de318d7254a628413b258892d86a946294d3e16aa10574ca56d749aec445453c67a4b5095148eb1e4a14a9910e185265253260c943f6921834592c5c8e9392baa2c76922128ede64b11508b112563c45ae564a4a23750b1a4e821ae4fd04b1a7f251394f96349dacb1c5e22851ae4e43ed7e2221c4f62e6f01b061a9b)
(packet 8 8 12 0x1256b982a38849098eb1492b5e229f0d7929820858eb145c9256b9de22ab12e304496ce574d8971fa4ce4a405253e87eca49991b2586a6d9e2ce9b0c57ecac6290d132c588c7435d3a35c911626151748a22850469bd36c186c953e49486c5c48a2e314b50d73bc9622850dec155dac4de4a62852b1493958c524ed605f509ae95a4c668a1315e29f2d87e8f10e6a184cac5092b78c5d764a5231099b9261e33d14b3796c442c7099b89cb1d3791c94928fa0fd8ea4aa1222f14f88ece450c24a4a4b111251049bad40ae353f98542fd49dad3667)))))
(br 128
(br 150
(packet 8 9 13 0x13787bec4295347a23250d79289bc96322cefb15d93c9448cb3ae6ffaaad62224493ad412259dce4e458dd2c4dd0d798c11feb4a464a14f7fb04177577f927157938b51769142bfe4b19b39573cc4cdaf2524a4cdf655dff190ff22c6e96950f314b48c45f62553246c26d0e51d3779c444dde609b989947fd562226e618da656a2bc3495e991120875089ba369b4c98662b511226e621ff5728ef334aa48da6e43449c6c19d36ffaa8f31e70d9fa464abf13787a724ceae43c7fd3427c6f499197fd5d9616b37435e63fc53dfe4526e29a4650acbaba4e36cd2ae799279282e6ba2534f9cc3e8e4353911e5e68e1fd6586c964705)
(packet 8 9 13 0x105117b4cf48691716a994ce0b391495fa1a2c63b110a11ea8c9f6914784deb33d6085fbfc8289113b69889ec2ae962a56182a3eba43486d645661b059cc94496320fb9eb363a2d43ed2e0c17dda4b5b0a7466ae60af3117b4828f379eda69a43495d64b286bca486c5eab059c91743424d7295905336535705562f0d668cd3d49484dc362e132c16b8ce0b396585756a9e85ad757ef588c3c9995909daca1c7f936b19285faab19085a48cb5fc74216aa5f927acc956a4c52507f4cc47ad64b592aa5a84d87fb4a4c3b9664db0426c912284f9f4c526f06a992ac44ba1e1378321f7109b92b3c8a07f2a533311278887f4cc74508cb0c29949c956abfae9250b4dce4b2712392d2e722ab1716a554d35d030693558b8c297353eab179cc344dca69cbd59b1b))
(br 103
(br 136
(packet 8 7 14 0x12f25f094b497adf3709f9581e32d2dcad7e2131d97d5c6289cdadea2d2c526ef584842c347f99c4365e8f5ac9c49dea27f2b1253d80bb731b82cdccb72547c9c3d851561b9c949b0675ce5afb47d2d0e12bab92c4664e7b22efd0b38c89b2d49ba8aa184c956224a3d4f3090c32d0837f9e2672564ae5af31194964e7b5f80b6b5b798f2514b42662fd89d1c4768a4342ed3247bfc8bae65a14bb0cdc9b91f571372cdea7912b62bc417b5be8e8747cb6133d)
(br 127
(packet 7 6 10 0x10926c8baec1a5761232d8c8b1106bf8499c232bb4aa268f07f5d9420994aaed1e3d48bc950d10e8f4db0449917598b11173f90e4ba0c51e268f4d825d1e25d629b0b533858ac27f1062c6aa678ba5576fd093a793626c59d5eca26c59d5e524b44da27259c88f25cb323292c9c98c5d771b)
(br 163
(packet 7 6 10 0x12524b333f431c8711f3392823e4a11f2533d5e561eca4a7af318f2593c246089f2ce58a6dfa3ecb319a315faf12e4cf171ea2667b31c638a131cba0a1218f62ddbd0e8f9289b2e45be62439ec5d85d4d90e2749b63a3dfb13)
(br 73
(packet 7 8 9 0x22e4c4f184cf48b8bf26e63cbe1224f0d095a850f0947c9497bf47e866cb61a25f251375f8bf5ca449292e18f3397a8612f310e2e59a2657e33576172cd132bf19abb21329b984cc7498a1a55572cd2aa2130d66850a4653731d827b34870bfcce5ec72929897faac5d371b)
(br 172
(packet 8 7 11 0xc70c7aac6c27c678b9178dccc5d87dc651b1f6286127b4b8b7a37374dbcc488b13e9170cd8cbc51b4a92d4943b87a9ed2e7510f6550b042750e21d522552231cabcce360c78dd9411e97b384d89733d9e2f337e8868fd8ca74a91fa8692d4ce37311458c957263658da45e613346e2e9b609bc86a26266a18493911363cce360b132d54f525a9511996a858219a8dc34495221374dc9492c34c55890d4b431e5f2550c25e64cc3158b99c6caea7213b334b897ce58f132aa8cc5dfa5d)
(packet 8 7 12 0x3f47d92593c344e4a31325615586b041370d9c89f0a69b8cbf667170919296a30576122096f550a0c7a9fa7b4b93d13dab8f23cd430d182f14f862cf44f64ef304ae5e9150c951e44c194589425792cdc89b1c86886b068b174dc241735529a2625f55226c74d8f34e47e9275d88ce444dcc5e69c91489b1eca3f426d8f2594c6c958c73f62617659d5e36163251833d2e70d938bb2aa172fdbfa369b09b60cf62e6f))))))
(br 98
(br 126
(br 153
(packet 7 7 11 0x1252124954b24a67c0a848d8a586d0489885258d74b9051af135dcc43d843d2e924e44bc8c1850f47226d79894921e4745cc3e8f313be144b814e2ecb22e8dd650e2e45be1a8bd2c4ea82890af5051225d72534a8b924aaf58d843fe4a3fc4184b3ca654223b552723c852c9489c74c2a1b891b554aaac446c92c8cc2a1b0820cc220a612d865429054ea7cbb2468da5e6246c9cc4c86959899bde34f)
(packet 8 7 11 0x2c52e7f21e2c4ff09142424789fd0e46dfe67162294ff84887a4687176ff4cdbc25d621e35715798c3c1772b52cbc4290f43ac4de14369142b90c72db5798c1463895a5d72b14ca4c21eab06730a951210f8ea4c8eacc8888f6baed32039a4e0a1673133d5c43d5616d1e25e7349b1cac87f1dcaf5887b97cdc9588f4de1e8784d6c7f83fe26d74f90f49844d6385ae9394c69e47495d84afa965860b31848ff2be918a131cff2cdfc296a18495715f23829de4a55c529113c55e2710e12c3c6925b4f9113c576530ff4f8b11626f49b2e2f47))
(br 120
(packet 5 6 10 0x14b610fb17602c4ff799bd5e57099ec44959fe43458d2b88cf612cb)
(br 132
(br 136
(packet 6 6 9 0xbf13e31c43d85322967f5894b50c9427cb110e3ecf6a192d1424f4928abf8ed6c87a964beae12e2e50f632c297d5e8223c95a5c1ed1221c39dd5326109f4397258a151b3d)
(br 80
(packet 7 6 9 0x4741fce7390e7252724e63a1ce4a67097a4eba868c718e7392974ae8ac9e61a126879c8bb2941e8c754a1e4a0ee5d474899593c88754c946e8f021ec3452e8b18e824eaf2b18ea90f24e50f3392b2c1a4499fcaa227394c6ba07949b1d4717e24d473ce443c825e6e79528975fd863a31c1fdfe63d1cb089ca1c5f8e61fd0e3dba93924f47ae9e64a99)
(packet 8 8 12 0x54bcc7993e27b61549741f43edae7a8527a2e44b8f2f51733db5a649587a8f35cc145c94b0d99937087a962ecb0994fbce7a611658d8f3099aa6825d4e4ab933a5a1e506ca0874fccf0a858692922e55c21d4b17a0b2cf39e9755741e51e0ffa3a7d328d928b08ab0ab3eaa487ae6d645d2552b2c92bcc8b879d94aa18e614bc8be36ea9982cc453e662529347412f1dc8cf51b0833c90a10a1fcf257106c743c95323fcab0ca930b30bb374f882a7d524f4474ca1fd26631e50a7d07f7fa5624e728765892d1c9f18e13e5742a4cb90c79289fac895a38224f220cce4510a7d49abde6b1)))
(packet 7 7 10 0x45d1b284929f7111e645e4a2533d41482bce1e25e89c743b98f2511d92ca636434f324b1127a798b122f3d88c3c8b9253ec6e8aa90af4951738a221333d985421eb0510587cc443c45320d3410f289c9489888c4e3a9922e4c489c75ae23a6157887a4c27e92653eac50a14182c950d1130afb0c5e671b1e689c3d5339))))
(br 93
(br 163
(packet 8 8 12 0x1fb131ea66c9c49466a3e4e11e7712593acede9d12b8492792849e4ab34e8952a4488f58889121ec1379e51f451094a93389bc44465a5142c30592d5dfa14533a3e121428f4464e162a107794b2c4265250a228f87a4c8c899c668a0e62b891296a1b9a3e4ef311112a25566c116aa13395765857a54305ae2ce8a6f4e88ca542954214b1903aa7e32fd4a99de317266495622c56625a7f1666f1664aa7e2e15c11a837e9bdae4c44cc64419317ea4c29a7c499255888c89996a4e629b12a1fa575887ea6d3ea13392525a27b254fc640ae9f96c5d9627b2527b110f59384465b795a8a2cf64b1926654c4d1eff)
(br 153
(packet 8 6 13 0x12f12afdacc4c12c4659a1de1a938d829cc414d3f1312d5284b4a6c17fc342748fac926770a58d9554c5fe674a90d1271b236ff05f308ef1350d5c27e321ee1a1ea913fc9347849a3c14a7b60d6c608f547a0d432704283bc36c6534f83f4ce8349825efd49a0d422736709560dfc509197e99c3793d554a28c10fe99aa93aa116baa955296ce60c34af2f16b55497d861a53449a16631b4d931041a5c19a91259dd261224da5cdf0d65c5c9783065ea526e1a19a53c588df0d65c3c0decb86c5d26097a6d830d2aa4be5a5262e28457d126f89bf5fed7)
(packet 8 8 12 0x93c24599526f086a5425a9922a852e21b2d6ba940fea112e9552aac18d2d2326723725ab88cbf5ae4650993bfc1dc82b5dfa49e1207121e897eb5cb3844a9525abb2cde08e478a5508a14bd5c2af197e86f23c33632cb87b5c25b2f8cc9d329313225e88a6455e23250c192a2218248c3488bfd9635c306cf0d14b5797c5e5a15260837b2d32d72ae888abc35971787866d84f323243d32254434deb38bb04598106a560c5ec2465fe45e8b259388890d978a2acc7fa5496a1e1dc9f4ac3597170ff4890f868c11fe91478ff1232f0dec159c9e133d)))
(br 88
(br 153
(br 77
(packet 7 7 12 0xfd1ec91bcc096fd899261faf14e6468723646427c6f9ca5e5ad61556370d60897d542868a1592cbc6ab192724e6c2254b08cd9c9c6ab0d7e8372d60b521c3ede9321a21aa938a7c5a833ad6728765c5c8c94d65825c15e63cc3d9ff2584889c9519173550ce1ff2530a84555fe3cc672dcc5fb47037c3596d7)
(packet 8 7 12 0x3cc336aa8684b0962b96c4668e14e467b798115230d7eae4418259dc25d1cc604b7e94d1b43a5430425bceb210e3ccd72992e463fc565e64b4191b3cc379dc1226f979f6950ca43a84f6971fe3f443bc51b2583ba44a3a36873d87f99c3ccc2770f61fe53338f346cc13ba44424c214d0a19d1b2592317f8bd55fe872d878a647f87b45c7f95dfa87509ae45c9e8cd8c94743bc46ba2e3883f94e470d65a7c53e3a1070527a3c6331d46c4a9af254c841abc1deaa8eab6b9172a17e8af21ea109d23a57638972f893d14973bae4d779894c144169229f09928f19eda48da2e35d522af1b1ae1f50da2c5cef550b9988778b9452442168ab9638cd4e5af0f28a6b8d7548b9788d70792448a28b0f389dc8766c659693))
(br 163
(packet 8 8 12 0x3c42e612f31374a61ecb08bb2e33451e242455532f13384da65263c41f4b9b5a14fb28b093d8a2c442e59a09366994c7419319cc3d971d1ae8c85cc8c639730f6581727b4dc3c24c4b57c9de7050913d9fe232d7049a0dae7b6383dc44798963dc668a3ecab87b43ca449cf63cc8750b1c3ed6627d361853210eb3428af17e8713dc9cdcae85760a6cceff84c94949458c89b0ff4d9864a335251e2950935863ab9aa88529e92b2c1ed2a9f20a232ff5aa9e5d6123fc3f8874a9864a9b988610f645cb565a1c3388b8551252b8d6ea9330a6d42fd)
(packet 8 8 12 0x8dd54d70b33389bad84dc35566f27221f4f7e886abd1b92c8c2eb09869fa35c3394528b5f5a6df3992bfc434509366126212b0f86c25fa3fc43c6cfb20a4dc9ca1c919295786c259642417257abc3c98c6c84cbc25662fd06bd5c35eaf0f6591923255d270d9bc4ba4e6b98f6b97c149c8a17e93127221cc2a184c95329325291a8a0ffb49e32f13e2c691598869ec1ed664653f696bb0424e0af39395705552737b49170d754837d3d1766a4eaecb1374c88ecddf6f34461e166b9126950f123b2949c142d337c8c942cd0a10ab3145469f64b11032c94fa21e7d5992b1e248a7d594ab04157c8bfe4a4a63a2af31959112231710d4c5275787b2c929697d9110ae934c5722545e66e8586bce133d)))
(br 148
(br 73
(br 76
(packet 7 6 10 0x98d5dfb2b49c1af6b9f9f693cbc4bde2091a98fb5e6ab2f9692525e596af2b7ec640fb97cf63a244aea72575faa192c2411998b348c8915fcb4426630505735d4a1c6633dab89b23ca485aeb7755b663057ec3c43c8ecbd4219a7ec3e624bc65d5eab1b)
(packet 8 6 12 0x4ae5ea119a4a936476624c426e5e6f47c6c2e50d488b904d99e1e6bc144d90d6b9315c949263092bb2550cbcc20f6d726c6baac4c5364c612b937bf48782ea255278887cc487c35222730d2d325508912c235e5f3343df64c4a90fb96c347fc6c6b947829f70f0abdd61a5c64a47463c945090d96d5ef24adea2852b4382852b1d43e6f093094710f828389e41ce126ba1f05abaceab19a1e4e246c38c3cc218f0907198bf572236214cd8ca1e8925a429c522a521e224224bacd4890f20a89125245120ba915ce3c8a46dea10d63cbc638abd061f0538aa4decb))
(packet 7 6 10 0x2269b0d74da368707ea6e1a1ea8724697509ec3d87b4b84c60a59d0d96bf435e3214ad786b05366f09b6bbec2af13638d7247054bc35d82488d7414c36f7ec945986396c2dccd1e494496323d5225b7f92f12246d7e5b4384b5ae2cc4b4aed797a943f4b3489256bc8cf699))
(packet 8 8 13 0x1e759226c722e9309f9290d1196ba8e52c4f98c50a4e4f254787f89749b5e5e2945298c4f61e35e1a25f2d123458ca4de6fb1f6254c619b194984abcc255e6614889690afd0f21e4cd86bcc389827a9193047a8f332aa4389828592a3c10e8d9e731449191e26f25a3bbcc7f8d7378770ee6f21a3d2243448917669dc2c2a6c5e1a51d1e8710d96b5d82954f96c428c11e260b3417cee91378917d87e91b63a448c8af4889798bcd723d4fb509ec82887435ae44c2861e872c298c5e3648c91a1c43887988a13d81dd6a4f47d1ca4a325093910f495861b1711e2865ed77e823e8e14b9ca1f0d8b852b34956b9bc489ec4784354b498d8509ed063d52f0de8f6ba1d8246498a325160a2bd1c060a967b2d86b5de69b))))))))
(br 120
(br 139
(br 141
(packet 6 6 8 0x3f484cc45f953a494d09b9cdaeaa0b6bf0874f8a55d94c5fa5e9bb0c342455a167592e5fa0b5ae69b0d0cd2fd0a2fcb3b5c76ab01)
(br 151
(packet 6 8 10 0x6f0a5b9e3452a7c95a4c524534f96c0fb794baec0a5bcab63a416923ec2955b0da6a6c5e68a526ba4e6631f0a582a325249c8a514ac1b0c369b33)
(br 51
(packet 8 7 11 0x1ee999550fabb22c14515ef4d0b13cc8c58a0a80acc33c82b153e2cc59c15624163e2469ad25ef1126a2627f6683aa549b7f89f11f37ab60a28acd1f6956789ad25ee212ad09b09b272bb3ec266b19588569662cc4a89faacc5373913610ea12553e2ecb307d46a6d633580b0450827df6956791915a67d54a1588cf62847563199989c8b35cd8c06fb184fd8eb29b58c8e3e1734d2664cd4d8c969232cd8ed5448d2a56491ce40ae6f25536b958cd602fd)
(br 96
(packet 8 8 11 0x12c2c59ebb1550b1a2dfe320febb26687096cf0cd9adae720c2990fe33ce659135b094198c36ae9f08d3f87d559091f452d04b14b9092953ead13e2333523309589390ad58d163e3343fc1484cd602b3105988cf3dc4c4fe9ac053e21b3520a9ac045361ab3ccd624e41029715ab358d144666a2635582949465fa4c69b330b1d666a1554f9fe0b01bf89ac64aaa0b31282a6c344e61af713182858d35319ac06ae9b)
(packet 8 7 11 0x1ee9987fac50122c1444e662670d7bd3458ad2b30c50feb182c8c48d8a2fcad19ec54f8a2c8c1fd66167194ccd56221b39162628772269f56d163e55def112023143172e586df011724dcce9a1733527c6697225536b1678679f648d8b6f12a4ad6266c04a4a321635991859b34b1a6c5868a0ad4dac6b3239cc7c5ca322c44d56361918c5a6ccefe307012665992b62d342e66a4ce1a07966963558cb3eaefd)))))
(br 136
(br 125
(packet 8 7 12 0x51ca127e27dfb1f21a2533751d1f23f3faa95b0f74723e07b8cda68e7d9aac44fcf629a874f8488875ccb4adcbc2bcb32aa977f9554fd0f292b9454fe3ec525a2fe8a2ce2fd2f52ca42c68f4d8192951e7e9323e2fc5f89d4b4eab9a3839a1cbf04b68e7b62c253e514bf8e8c53f44f4b9a3a3a7b5893f4de5ecf02ba468a5143145098b5b48cb53e516c627b2da392d29486cd4498790cf49ae6c29ed163af7)
(br 132
(packet 8 7 11 0x13925656c1eeb691accb423acf3a91d20b1f12d516b64769af75683dc82caeb72d62d849585f55ab12d2beb16b61473eac47b8939ed62a10b12fe4e24f5b95b166b491667b91da68b128abcc759e23b5b1761ee9f4d87fd9cb3adc155a245574dc55e56163812465f631feb325621c7d47c16d1e914f8851232958b3d8b3d25649eb61ed2f8f819e3e7b23e9f5d8b8a9a5e693272f20a54da7eb72f13e4e545adc7dee5152b24e5166e51e5691029c7e8a15248a5d964bc97d5c292919ac9cf75b6291f29a1ec8fa4841cf6568fa7c5267258c9ed5e5658c7baaf5dadcbd9ef5)
(packet 8 7 12 0x12b3d4316469b881c755babcf47a8cb498bdd166e93c7c8281653739a293d4e46593d55c75722e4bf1525ccf58a48c8e9e46289b5d6f3397abdc1634713558c7c8ea0a9ad857215b29105948cf17f1d172b1a3cac3f55a4141fd8eb15cc7eaa26a0b191a460ab99e84fcac26e5ecf1798ebdc3389787b4bcff39bcc7c8dcf428e9f5d89f23b4707995d5d9e23b1309f3fc7dee537a90520ab123af513f126b98294b5edeb1f0f7829eb3da089a8b18ed1d2920a23ab114a58ca6aaad16649cf6257356791d7bae4093a3bf6aa16158d1e6b1925649c26e732f6784d6d32744dee4e495d5652f519e0cf29a5a3626a7ad355b1eacfabcf6d699)))
(br 127
(packet 8 7 15 0x425131654652a2529789bd42c62691c144d82ccb699ce68e4a427deb19b5826d77314a40ee84cd5624044a9dd3f19ab82323fa54b658a7c3e89709fa389faba54a6bb2ae829575d83ed5c8fc15629b33884cd456a030505747d764155a47e03891767d8cd232bb12a66c0613651f64ccfb4e919232675da7d1ec122623e3e2c45899c2c4cf6b8c91f02b5732dabc4e66fd27a314aa9f7292529c98f331324e4fabb899651693eeab298c8bb155aea6c99d6c9c937a5cc63f2f101b3901a79054e4fb8f8bb0a6b8dac4d696a298e162b393bee322325d8872af3580b045890e21c9f10eb193ace12cb27a555352e27ac047aa7a3d6aa4f480cc4b496355ae8bb19f55a7ca5322033d849291ea96d3c2e6e29a87ada65355135b48bb67cf4b29535f89f14d29aee2731998cf1019ec264f1b)
(br 130
(br 151
(packet 8 7 14 0x27f3321af710d9389d899ec2b66647d322b4f5848629f493ccc339fcf709ebde3abbb58c527e43582b143a044358247c89d3c169bf83d55b494fa5eb644e7f330cb1639e93d96ab6b6608bb98c26fa27f3321af70adc4d2e63886d6e4e4349e93f86c75ee7bb59bc4a44f9849d4d84dccc1e55ac52d2adbdcf631462a7576a512915a4ceab3d8e8c749c4c88fc74671336597d72264fa2135721b2756a5eb655499c367e31c8fd0463c266293)
(packet 8 9 13 0x7bd3c63a4f411413d4deb483ca7c84848b16fe1f6d66f0489ee4e93ada5ca3a2642448ac64eb30b2d9e93230c7203234c898c4c2766323998f7176f54c612212ad21a294ad0bb989de269fabb048e95705d9bc404fa93abd6ca3cc6561323ea4cb32575b2730d1ee2644993f579ec264e51493a6437c263e31c406967f0fe4c4bf89bb3d26673991b2c8996d13143c4d1f08f43a3e2cf31919be664b45a63a8fd5414d4a0e293948959229d5ccc532fd))
(packet 7 8 11 0x7dbf420e069782cca5b2a6452bedfb191397a880a85830900b34ca5662fd5d9098093d4049ec264f1b136284ce4cd1e26c33d3c09f43a6d1ea3ccdfa07ed3e03378dc8c31e06466122fc5fc04809014cd3c529733327a27b69ab9359bc263626e80a6cf52d2252cd989674f28f330f651d9a97bedfb1d)))))
(br 122
(br 132
(br 121
(packet 7 6 11 0xa14c51f4707b4ba37272561373d93f354f495d6d4a4ac9ec6e62c51313b9275d893c6c107593f88949cdd3e20d3326b27137acc6d2e0b7a853f3714260c9c5084f92737a695798c6d9a494b5c6d7f0101336541d5d7e928cd959614f42e53750b364e29aa12c731232810534da9418f2508f92d854260d665ecf)
(br 136
(br 41
(packet 7 6 10 0xa3aac25e262ae0a9f0ab44d3ebb13e43889aac5596f4fcf422697558ab4fd6eae47c55a34b0a8a9fa3b148f91f4dc5d91f9ba653e55cb1cde5ecf11e948a6a3c3d85071f4d47a7e3e4e423d369cb3e5ef7)
(packet 8 7 13 0x548f79ca3cab10e5681f55643cc51e05b47a0d3e28a28acf929d498b142ce8b3d1525a52255e8a49eb729089b3c494aef73a898aa58a46e7a7d3de249592b9e9ef412724c55b15b9c9ed8a10e4311e9713c9ca6e5b1299c9ed9e145c2a6ca2ce5ef2f0c78f95b18f1f2b6f79c88910598a3c3f9275a487cc7127b1634b8aecad3998cbd264ac9ccbc95a7a1ee8e25f27adb1426cf615b97d267287bdd0e1ef272b67b9718fa5c9786099c4b9ee7b8f84dbdc1ed221fa974cb166e7326e4de3f1b131a38898f3475d9270f2570f2678f8182369cc669b7ba3d3e176b4a4423f4594a845691fa29f43dd1e24e7324e8f9ba7c13ec628b39a5cbd9e1b))
(packet 8 9 12 0x24466866d4c4883da45774bc4a8446933136126cd479fd4218550ce65e9914223f45a582fd1a9105da28c240cdaa192945145ac927395865ead09147a1a4e4979473383cd9d2f4b8fbf4498b309b13962926adadcbc59c952256c8f8aba5299adcbc59dee0ba529e58a13d93da487d6d32cba0863963a3c7c2f7478f96355e5e9921ecb988ab4bc12fb0a963e2ac4d9562ac95a1d025142ae575337a251ef70269221ef5324f25449bd1e55aed8305)))
(br 136
(br 90
(packet 8 6 12 0x35c79a3a07359a3d3f47097afe4ecf2a627e3649cd75d89f112fd4dc7c27eba13a49a3c59a7e4e49c1fd335d5f89396c7ea6c9386d16f8799d368f29693b2ca589ed4ee71b43c04508c14d95b18e9b338936585da8465867279769912f49aa51ef71459e827d375d80847aac6bc163e2024be3ed78d84bdfe994048fa245bd13417e823f415582b9b48792380a1d368923e19ebb47a64112abaeaa5ee5320a55e7a49c93cbd9e504938938ee99aeafc4e4a94489b2a53e43d2715d87a9689a0a1e0227c4c93e15741a5c9c2649eaa54b1d09f6ba4e24d962254b18ea94dcbdef6b)
(packet 8 7 13 0x23e89044d15ee576033910f8f8224f6a124e8faadeec104f89b3d94ec224c8f9ed8e0a93db1c97d2d822824f4fac1a2855a24a0891ae8f7b4b04488f747d134520a0f701b497931c27def69609864f2514bb4a3e2fd058091f17f018d86bc6ca397e9d87882c0447a748faa70f7b86baec678a0c163f2711fa9bdc6785066f2726f257bda44e97919e7bda45d905808514ea464e0a13fc04acc7e375d609013dc7ba0262ae4978636030548897c7e361232b75380c161e23d0f54dee4149188987bdc8fc6ca75d25e44dee49cf720a44def572d9053de1e27c94cbc23d3a67a527913a599520b3294ba1c8e8975ca52f748dae7219e7912f679138fa24a988f7bc044bdfe12e650c32f448f78094c4ae027b855def6f9bd0419c875987bcbc914d8b7d1c9bbdd3e4e4f71664db3c9e3dc949377b9ed2e5ddadfa99))
(br 128
(br 126
(packet 6 6 10 0x2ceaf25033a56971f4743388ea64598873dd372547c8c92a3e47e32a0846cc217d3a89182918731ca653e4ccbba589f25c4f84fd652f1fb39251733911292c6d9af3)
(packet 8 8 12 0x9f2ae93c6443d6124e4c5532582b2cf31fe46cff2628cc16663fc52d1e93c164ac11598c8a98e882a0719608b28a924a8982c9d962a537126284954f91928466aa45060a8947c9de64c53d2fc4dd7ef38dad48f88e823ab54cc9ec305658ff09f608559ec4fa3e46304306f28f93c1448e0a4fd531d9283056a6692313e9eb0492aa42452eb982c9de6304929252d6ca123494fb348e8999889198a4d9bafc2e2b5668bf9882cd275aa64b48624daa95ad967aff8dd7424a5ad851e9491927e9994fa5c6dfe46c8dd2cb2a668fd9ca088949e36cd79891126b515bab9610bb3051f655aa642e6ab330b54c87fa7e6649459d1f337bc8c9590e2b723b78c118327a9c3e0b39))
(br 96
(packet 8 6 11 0x11b296ff414879fa19b0f0cd87d64ff18f0599a7426c86cce36255fe2ae6bc3e0abb206cf22618f0f25e25cb3cd63f0d79897a6c46e66bb226cf15f52e371f7f8c70aac34f7272269280c29f86c9e66bb24a23d0d9981127b4eb5c2de9f92a3d32f782ce4a99659c87ed650599945416824e47e84ba7d2a09f479ee0b334e81be4e9f0994a9332660af3092826d129933a7e8eff5d85951eff13e07b41a56cb0316a4cc999334f8b597bceb213e87b2bf59f19)
(packet 8 9 12 0xcd1ef3911b7f8cd2b739a0889a82869973910d50bf4c3332062272f46d694887fa849d08d8988d7f94f1ee49d060a919c88e91ba7dc5fa9904ba74165b3a5d1ecf7e893bcd39a0891081b3d220776791e59a453b3919e33e9efd4c92923f3926681929226bb7fd842d482ccce22ec9d4c90547c82cce733154867ce42cebb4a8f2f323e27d1f206cf478bb27449a248194b4be72cf79ad47f8ff66843867bfd9a899c929252bb1e6897ea654319)))))
(br 102
(br 128
(br 121
(packet 8 7 12 0x49672d749c11f6116acf929334945a973397ec7c35e4a48c9cc95fa2cb3748e5b0d24e20624e6e247375864f9f5483eeaa12e49a16bb271374a937cfbf5731d26e2beae15357aa8570ae972b25d1724aa4cabd54157a6a253e4fcabd55526fa084b92d27e755489d6bd56662b3810894fbf5271230f65bca69f26c8ad7928a921a8913f99c8c2982da4c8f938930a68f9bb3d6b1b04fcf64e25e3a21b1d2831b0a1678b9b4c9eca1524e542cf5a94709350cdc3fe8e9ba24a394d9bcc4549374d94d0ff47cdc4dcfeb550b3e4b09)
(br 130
(packet 8 7 11 0x27c3da6c4d8bb93acc49aa41fdee51c57c9d66891318b886bdd179c86f06916d1e9f1121b64eb31479188f2730d0f643ca5ee9b92b04127179392728294a3289ad84a5268bc3e62263176085896b271f65acb6c221a871822de8904faedfec1b4c9c54cb64a282b51314984e9dd3f0f24e87a0c4361f4903ea5cca23c973d84b12e14d3a654f89b12e6514d0e21c9f0ca933b886c5c23d8245d2ef737cce72cb)
(br 127
(packet 8 7 11 0x129232a119ea91f60ae9d1694ebed6689266166a6d5e7a0aedc56b2727e2859e59d5e4a0976b94c3989f25cc62247137acc9199e33d665b1334f88927e9a27d1f598ed0b1b2129c9332667dd5484d965a284379428f10e3684651e9d2bacc4669a2135d0772bd9442a36284bb84d348a9f92b047d84f6fa27e5b578485a52d84a7d0a1b4232b39ec9c7dcb6aa2cc9eac448e3648e5b655a92d167abc248dc8c2b83ed12a12751e21d4d0849fcae5a484d34da454fb041b4919e841a7443a86320875a95c84a4efb44ace4acb)
(packet 8 7 11 0x5a6ae9b0b10f6a92aea13162ce366f2127ed1c8a1b4b4a85272523627c0b68f93c6d6a19c43c6c1fa9b468488a6454fa3e4b231278c91916932c25421ec931ee9b548b91378496a8f2924951f238d8b54a4586af190754dac48f8a3d75f6b97ec74a694b139b6d057624c49ce45996b48d26aa55493a3646cdb251ae5a51baa91b92d358227c812830d2de5563ab90cf498a14b966304b39b857d351d10a8ed55726728212725ac8b993755a4c6dfa0449c53643b5c7e89343cfd5c860a673948e1a262a6db449dce3755077939591833986836d64938dc959717))))
(br 132
(br 103
(packet 8 6 11 0x1351e70d0572d5323ce1a4f4338eb655cd8428f257989acf479a522d5020e62ba9536894c83bbcc79d9446de7355ccc4428ca3f5662e42e9472d33792bcc5c9291f64a994dac44354a292abc345dc6e6a0ca19576899489bc6de6c104649bd863b2f4c86d23a7f23a677982530d4d9fc94a0d824748ea6486bcd6a4643fa624761af321a9486d52b066a1dc25e9b2ecaf2912620d76ff019c8abb94b04106b52384fc9cae3b849bfcce4dcfef302b9b4338fe34996ca2ec19d263d9650372ed64692dbcd121693fcdc25737ab96c2965e372e606749d5e564594a3e4aa1)
(br 88
(packet 8 7 12 0x2d225c26d0e6598ca44b9262629b0ce21f5798a4d9610fb4cc5fab904face7a27a98c6d32435fa1430f21e4f8a6ad5054d5133109acf53eb365844a7c4f5760de8526a26b0d37a253eb308d9f66a9b60c5c2edfa47cbb17647cce9365846532a14b89f608870fd5d8224debb60a5c1fd12089929fca6065928a689609191f41d8bb2988e8942a7d66ff24a2630d24b273b9311830d4b81f4fe931fe434ff41a7c24a7d9b8c186a6c24c99a5d0ab99e89ec9c7fc968ef3)
(packet 8 8 13 0x19c436723f460c353f1724a4e42cd060fea54fa86c20ff3906f1fc5365a7d82ff2725060a51c5bd9741a68cb08f21eb9b1c1662197392b692892aa43f61eb998c16529307323d1245d2a059528f316a8bd05133d4088f3cc65a3717988b3051cb66f44a7c86bcc3f84ce5a8ca553e49c9759bfc204868fd4f52eb33788fc642ce7b1b27aa0c353f1760892c9c92d1c47a32464089bdcb69b253387d0b68915b2d9828f938634bbfc4cd960ee9307e99d4a9f44c5d42bb13e26c3f502975c8cb14d65ae50d284176cb9e94186b062ef7)))
(br 130
(packet 8 7 11 0x65a249d12627536598fd24a27325659bc994489d1339c85ace68ab0a52cb13e45d66fd8cac47e8914e8fd19623e4c99dfa25589233f45984da0449ac4fe23dfa6f13a2c64632c4ea3d2e16c2692f30d041fa9726ac512999483f9e70f0994dbf40c27b10e49cbc49a1e5a69efd4cca47ec7c45e1e10e930934392eb17e91f25de73398ae48f837a7c4fc7d1e45d1f10ea9ccd3a4cc3b84ea65ae7b26687a1e5209d9ca6c4f837a7d7608799cb53a49cb111ef713e7f89b47cce7213a8f26ca3ace52899289d13a4b513790b11029d0de2a7858ba6e67390f7aba660874d9844e65a6f44ca61a1334fbf44965212e6f26623d3249ca099c86c5cde9f44aec9492f2662667765a7c94a667b93a74029a253ecb0dab37f820cde714e92904fcced245e8b2732ac632c1)
(packet 7 7 11 0x24a167257fa2492a843ed1225d621698ea6c1f69779a244766ab16790d1234db3c8d88d67a6652b916226d3e26e992c44aa25e6494b112e33aec434955db3e52c11628f85a56325948a13fd3314d13e0caaca7e8a8960c7c5c94d29b391664d8a6e450b458f85cc8e66b18b91d08933a44948991764dc5d3ec1036917a29299295d365cac59f19))))
(br 126
(br 96
(br 132
(br 93
(packet 7 6 10 0x414f3226263113cc27d1e98c14ee22282c7c2629f4a8954797b53536ff33d1c1131f888478abb1c960af725aa088fbdc7b9352827544a86922853309f2c6b213e95a6c7e324d6025254111211a659a89f4a895404e652d361b17)
(br 75
(packet 6 6 9 0x88ab3454ac4ae3e16705256621e68ba561ab11624dd5acf22223f4995bdc799294a85261a9bc5e6b01)
(packet 8 6 13 0x2c3474049291780bdc7b858a7d362c5e68087c136f74f8ee4796623c29bdd0e162890f74f91e950ee33d1e24b474fcdc80acc3e9109f52865a7cb343937096f7263474044c5feb14d99c14393929e611ea51ee58a6d5a1119b89b8b892a6def633cc23c7f568cf102b1094c95eead4dd1e964f0b1568b14f89f529012033112b0d1eea121a3fd42ab13580acd0e404196029512d67c4c98ac42866a9291733bdc3de52a48891378f99e622b4a3bfc588ab44c164a23e9522ef780d744a9492cd5a1313f8cf1f0ce4955af7b1882c94968b133cc68e0f79ac5e034b4d9845362e0cf4745e0a0fe9f065d2e6a21a4fcd52b178090d21d9e11a40536ad05698455a264b0511297c4447c9aa86928092f26b0186c5dee73)))
(br 148
(packet 7 7 10 0x2842854a8714b5d3ecaba1e2c68e5d81ecc3252ec494e29d5291f4945dc644ea1daf0512a4d41845b37c95621eebb13697a543de1a26c9ba3e4a15c9726e8f7dab54acf09b6b88da9e33cc40ce9b44a9f195d897c6c4b5762edaf0d998d708782aca51d636f0a3ac53623c23e32715d99e4aff)
(br 140
(packet 8 6 11 0x45c8289f7f8a6c5daf4b1f68ba5c4154a13ecb2de2b37397d2e2e4146b90552bce669d2230112e598cb7f88728f031fe97489470ce8722e1ec67a393c3ee8f031178f90551666974dac47f94a0f691296b23fc3ed3eb2a955a494a512a910b15693a4f0832644493b594a9cc79879d9df64be2e974db3c13e95d868e0ceb17f87fa82296670537858bfc52841536897f99c52a5c225fed74c89f4bc24b592834544c141072f678a52653e950ff19e37a068a053b0d143b8df8548ac62ebb)
(packet 8 7 13 0x27cfb2c44ca8435c8b8fb45d37138f91f25ed77b8f713e7b9e49aa255b4911fb79f65554b3de2f0d0d21ae954c84f8299371b4ca559e27c99a1c1af05ac9a4994e8ac9c4955891326c4453e226ff4957610e951fe2aeb233a6d634708dd65e62d5fe44c26d3b5982ccc7d85ac449a8fb88c4e9226a99a4a4451a5a89782a6c99b5eb31f44cc456454d12b58884fbcd2a3cc2256b115889a83fa6ca9a256a871598dbcc5993e19ca59352de2d36f4fc96b26143c5daf01))))
(br 132
(packet 8 7 15 0x11347c47e233716248a03172221fc8727c7b91d12a97ca4f79b830c450e731eebb508b14056604c9ce6f1108750ca5014bda414d0e2e49103b498cb47d8c1d8ad5851f370b9222a132861244a6873984894d7643c94bfcaeac3052a625ef725e87a4c451224511292ff1ff3712b88888bdca6874b91f0975590f43c444de3e94bfd675b11d528979cc874c88b90e9980815dee1254499c889ec2da3d0f2d23a13456a5ec27948819d0a3ca64b4a7c3b844a1d069758b3c2c60243d37798ae90ab147ca3ca5fe44c48ac4ad94b5a68e8714743cb62213e8f28e7714ac72cc9c833d6d8e5d423cce9fa3a1e0b31)
(br 128
(packet 7 6 9 0xb0c44598b3308b94bc5c4444469b175cd2c3da2e3cd535c8972bc9497253b38a0828a453ef32aaa0c5eb2951f68f899292918e845ea65a467cb63a97196ab5cbdc4a40f4a73957829a4425499299fc1fd33030b094c77aaa148e87b8884e623558ba5d72b1)
(packet 8 8 12 0x19e9724c1edf6af19ea3bfc215261230d4b93928482a4442842c752b4bac448d25324ac25d271d23acf7d8ff23b854ac9790fbe84bc4e0a23b29c288ea4e576b0733b89156d2e10ecf59d3c4748549829c747b15335d0f5f4bcce62b926e4be924acabcdeb64ac89c74598b7ce4f61ff055dd6c9b93797bdc959ae4e4f64e45c9233158ca6d62e5491239cc4c9c8cf2453215529c8d6347292a28f719f2f2aab19cc7e2e2944b92b0c22b65948a250f4912b43ca448a9a43e52b10679786721d6635c48a753e1599bbdd5512b4391faacfc8f94b4b4ba641ed5e27f052c52612bc08b3489cc95a150e1ed2b1ae4288e994f6492561cd12914bae5f711))))
(br 132
(packet 7 7 12 0x5a48d8bf929358b85dd3c92ac44de4a3dafde731091aca3a32e6a06f46ac4a3a36bf7facc4356228442ac450da47f8ae839df6aebf94a447f85fca45757effaba64246d2245ee8f9285f859afe532512948c76360e623a5a64a4d48afde6cf)
(packet 8 9 13 0x24636b13dc5a67e2c4b491729afe36475ef25141798939ed2392c141f56252d7245c799a48892ab94e9112540cf4cca445e22b946ac493bdd224cc8d8af5682cd22b109799a1d971786842ac51703ea1562af22e45c578a14fbcd2a0298ee4942a356245dee919287b09365843b2c32d2e99469333dae448cd28784991ecb0498cd969713356cee7b5caa422e9717356e4e7b3b891972f72982556a460b3912329eff8d891888f3099a794f3feae4e52548c6d674a91b0ff8d8910ff338f6fb8883dabc1ed5f9179aa44f90e46c4763627e235513b3f15d53e372948a657e47416147c8eb6152d79284fd22970f69f7dc45ee3ed1112330a721732317357b0a642664a10e4f95b338f6fb1321ed734188891ce5e691037c3c879c8b4d06222621ec8f919a64a21a7b28ebf79aa60b2d)))))))
(br 102
(br 103
(br 124
(br 121
(packet 7 6 11 0x4b5370b923d6b27049d56661325aae66e029a7d0a2d7370879bdcd26b580c6c5d962153313d57e2a48dac58a4744d5036924ef513626dea2a5263527a46c27ac14dcd66e3d49393927a393d730915997893071aa93329a5caba125acde370d)
(br 141
(packet 7 7 10 0x9aaee33572630923a55eaaa727eb589689aa4eab0dab84d697499391d4366f650694981da4e9e126770389dd27558c9312c31914e27c4aaed2f4f2982d42636b4d9c6ff558bccc9386fb59262332d24f3926e46527615a89b26eaa89b86c5c21837d5cb623279aca9d822c45ae6e12a9f2cc9baac5c5c9575148baaf55b5a9c2cc556724b4a92d24f3929844d248ed8539a2ad50b01)
(packet 8 6 13 0x96d549ec5c4c4f19ea5b0921245c7ac248b8789d612939edac252a2b144e91e23d4ef58984acaa94e03458b92945caae3493d14af91778917aacce1a2031712e20d376b1095f9275399c89896d3e327b096a6d724854efb2424849094e2ec504fda5ea89893dacfb8ca3e9a13d95b144f58a29deb2725a9389687d4bd3dff19099aedfe1028b1bc58d2e27d164b5765306e425334b9ee4f0d2323c6aa6293d27b0d04b9f633453144aec75529c5eae45c7ac24479e222c348988314e1e345555368586886a9c53ccdea5d1ea2aa629a62e3d6335997b045d8c58e8bb0b39ec844b9662d4952ce9f197f8409729a8d22676b53d9c8ebdc2c4b93b89f29cce58458697091558c8b91dccd1f47898436aa52438d5633331833d0c53fc58c34b38609d4b1aac666620459a324beaabb9e94c3169214e5dc4e8e305219e99e2efd)))
(br 126
(br 88
(br 77
(packet 6 6 9 0x27a9c9aa5c25de28d9bc8d8538ae6d9296c8690d8b8f142486bec9c9e647d0d949164a1f48d17207e7956cd4aa0a2c5e024d44986ce4aa9553fc2421b578bc64ea77)
(packet 8 7 12 0xfa850ee0ee2ba449941ab446c34bc4a610e5341886a42510a68bbc5124748ea0c8e9553c62e5b3b8409ec3c8ce096772b93548e1a2720f275acc5c5561b094096d5a9f17623e45d76772a88b90186a2c33976711ee8f9012ee1a77428388ff41a1425819e2ef14590147494bc4f6776287fa0c5286d419a4229091b4a68507b8491b48462ca45c90d94cd496434434a6b91727b37886a327b7f9dd5a970ae4951733844844ca517570f133a154a14d3713792c8c214408b2204374496ccf174facc0b6adac9032e319338b09258c9751f48e0224440652908b0cc6ae2df4f45e462535f101aac5caa967572b96e36242694651b21225c8bacc5c0af01afa332986825a14429bc234ce4393107933b1522404670de6d23e9c95709667949dd0a5b091897014284668b171458bc8c4b33a2d72a7))
(br 142
(packet 7 8 11 0x59a342366553879569a4556ae22e69a2c644955a2cd1b2918a991321a4a52328ba652a203172528ca9566f112e10142a9c1f7014aab526242256c298ca45989194c3482da14b35504899d16655383d9648f82cdc6aa0dafba2994954dc051a214952d4908f1aad944aca45384c4bab53bb1532b9)
(packet 8 7 11 0x7d25445d82a72d45a98a11e6723f175dae42ed12232b3315e24c490cf4a3c6469608628c58dc8490a3215b2134b048c96605dc652a7510d32b162ef1aca948b95a4856a45c5293791a2eb37884ca544484b4ac5c0cf319ea944343bc5d3ea703ad5612ad608556131b02bccd5a91d948dd4c8d91b4843c67a99c8eca47ea6990a712e8baec4cd094dbcd1247d2154ca98e478a428baec47e4242712f39ea3573351364351921b2118290a6d7624299202c1539214045388f3490d14b0940b055a4348f06584a4c436661ec47e977d5a6129b2362053508f8fbd6122369111e8f91fa291f7ac054e8d11f2369b2884d4abc6d373d11f90bd51a2ecf58ca657210e56c2478a945d840d2a8708b5c85b20d1ea780a356729)))
(br 132
(br 121
(br 142
(packet 7 7 10 0xb94044f9264a42a527014f4eec51610b7559492b0ad94d752180a84b08b92c497aac3455eaa55e36404526de25f49b9a851e2c44f2ae2d6e7555cc9c5a455cfe77628995a82847677c78c8a866a0b1568835091d4b37)
(br 88
(packet 6 6 8 0x2e45cd95030b9b2c844b95d4dca6205371b26262ca43e9422de7f4d84dcde3651c1fd429b949ff2509e143214b93125355ab852c842ec942aa97abca66f0d)
(packet 8 7 12 0x86886c85264b4b2c954224b3323686d94d249446d8ac10832388dc94cea14f844afcc108f348bb44a869aa5236172ad28412d2cc855a17e8db1542990595682ca0d4a19c832054227b1b4ca7c988c5608bb2fc8db15424dc9ec9d728dc482fdfea11214d942b918a1fc60a0d42a527a2864e55e3699b2cd49ea1a43450a16aa24eb97a85cab44293922a866a2841b54293102ad18a485eb7d18a27b277a8a1929144855a10a36da53953d43354c95712d2daa43d6ae93a8450a42a5b29212432d27a7adf47a98a3d4b3c95435927a868aca84586fab97aa04306f231662494835092526f0d34a965e484a524aa92aa629219b9331fd3113949d566a2ec5f977217a83d936bf28ebb92a851b29)))
(br 142
(packet 8 6 12 0x7531452424d1e69628c594a845c8abcd61ab1062c8552152c5508ad2e4a10a9b0b1532292a12421cc47aa48bb0b1490841b1486861b0ca54245cbcca415dc29fc770d58ab54b2f0f610605736d74ff290b319d4a4a455cf70d499a5424cc295420aa32a85367f0ca1854285588932326916a1a68f0118a3154a152932965222ca907749aecd2a1478c509be0543291765a9272d49a94a6716a36a4d428f0b1252bf28e5f9633550bc53325266406ae55ebe27a5aa671749c54ae357aa85f8a1569a497cf66f1b)
(br 148
(packet 8 7 12 0x14ac558955bea0c10b55869274f51b0111e136a5a98972ab0d58ab4ab9559a89b2aab1868f526a4b5eaaaa042ab2740d4caa98a434acd566ab156ce455537ae89bcd42fcda163012023de56a1229530f73684dcded6b156d76d218bb8d1c7bd9c609475d95554d5a8f998609a460cac24c9b95d4c182b8caea6990a9202a15f96649a341829b2281dd429b1feb356ac6af2524e2aa1664d8bf49a364b01abc6c93862c3425aad40bd67212615a6d52aaf3d0b9bded232f812baaf8c1576d379abc96572f)
(packet 8 8 12 0x12f15560c6caac348ca7a4653d4365e4f636a51424dd5a262894c8b92b454c3aae49bac6aa52b048088504dac4fac1aac6e7b4d09b15599c3562176a12ae436729f10d3c4a609f62bc455666abc34eeb1609552feaa8abd5666c18dcd4598979e98246c50b0423d82ad15a2b456c867a4e40a11d8ceb549ab493906bba9a669a28416abf41846543475da648c89ec9d771b0ea2e45f912a15db049694242831543254c8ada6481176c1a98a10de1fd42b309b9ecee9758ab66aff))))
(br 128
(br 142
(packet 7 8 11 0x3de529112249aa494ac45d824e5b2cad552091d85671923ea10de49d66a934a3c2c2a95a92d5681a52a6715a4b15a3b14e3789542dccaba6d262d52729eb7a4ea791c6c2a6060675ccacb54987dc845ac6c5aa43239b9890b1629736116211e56a4ef2b54964ef3)
(packet 8 8 13 0x25c12729a7ca7a9cb7232aa29c9f2da474d05a502316b317a295718aa703ba6d37a2c5e3646c244b61fc6d4d843536770ba6d5dd6486a37230a159bfe4aad2324dd8a1371b378f1a384dbc429cde29cbb0ca9b3bc6eb2272f119c539371b91886a5dfec124613f259390d5143fd2efb159869ff251fe86ad6421375724f250534fad636f30c5588a10c558c35e621a46481c36aec112342829f232da151a2d685062af26d18aadac84bb5ac68b1b5388f05fa450a17ea905b42a9cb3abc6c48e3629c22d4e23f1b4db044dbcc8a28448d7450c345092286acc50850c0e1a6d56ac64b29))
(packet 8 7 12 0x89b044789523f537fc6454dfe08c9ed32ff3cd722b49f2aa90ccc2ee4289844d4321272abc642ee33537fa658335157b4a5e1ed2115599a050d09cc4d332f13386bcd73290f78b849d7f1d81881a345287dc64819f6a548acc7d88ec0d2a27c4a6071d508297352462e9b5888f20c2cca455d7ef70458c957a38538bbfd7699929251314c85dcc45dc96522532559d5c4ce3a1179aa7c22f335cc750b0d0b11c47621c8f5988bcd4b122eb39c8532528ca4a8f45d76ff8d92d25a33d344ac162898caee5303139163193a91b26aa9963191252c4a7175dbfc4942548ca943b8774dac53f179ac3582f1)))))
(br 121
(br 88
(br 132
(br 75
(packet 6 7 9 0xeb0d0967712627a4f642ff7d88092114a4549d6e1aad06d299310a4ab47749cce0a1272f1fa21aff8094d0ab92b6216ba4347fd9486a9486d5652a1)
(packet 8 8 13 0x14214aa14dca41552ba6e53470f99484758af99e87b24a040996530f2d6b6574dcdc55652536021fc499ff5b9e92127a92bfc152890f9419158a56d43290894985cbe49ea4a891d9294d95e8e4f433bfc368895ca4c4485494cae7b93abc8d91d1360ca7b50c0424f26126f9304af3d9b9254043fd8a15c933fd073d93a7c4c58a3fd8b116933d8811029b25662a4c9f12641642ffad8b93fc9f142bb27a7ca4e4e1598795c879fd2514bb58c5ada7c36a521fe7a2d29ed364a1fc6903fd5e5210eb610d3f9f62a4e6e24b373fc5098a24a9b98ca68e7709e3273d5be6e2964e3fc82ae47fc947cab7291f25357327081509fe284ad91d7347578a1137659942d90d65a049e8a0b1582286b6ff4f8496670d26681ca4b79554965216a4095c868fa2946a7f16a7c94a939ecdc16b214966e24aa194d1d3687))
(br 128
(packet 8 8 13 0x9b24e9f1378d91b98d645dbfc9b84db5e37230fd918d72ec55cee938d88da974523e4f4578c14db5e37551964d93929aad3b92393c166647c9b9393d849d5e6224c6b9ec77136879fc6c508a94d92727b5d4fc8e82484a912132a248d8566ba9b9bcc44d90d26c3b9267b9ccfca38cb438f64f53e27b594e53723929f425d728e93f868c11f31d9382ea6c8687b7fa5c7fa6e5661b2513f1ed5e4b9270d71fcfd262bc498f61eca6977fc1642fb16933f032af3707c95d262852e5149d4fc9e3a56425e672310612392cdd37038684da3426d1b4521b25065bfd7610ecb1de661dc672ae449573bb2c3b92ead498319f43ea6e8f0590a2c20c935785495c874d84583b50a7c86a724351b36a6e4606715d3649abc3189ba6cae7f019d42815782b92ca393751c966d4da1d1220c5164e9f32c9ba6df2b5)
(br 124
(packet 7 7 10 0x1deab334dc948af629270ee4bccc4ba4c26287a78972628799c8ca393398c8573051f628e4fcdc51e6e9b988a2926570fa6709382a8a7715ba3936875c87da945aa3620e6e9f05aa7e6e27b2743a4d8b0f1f653c7dc3e7a24e5204f94c9b1364f43c8c556375735e670d)
(packet 8 8 12 0x2258a25c4b9b445b15733121a5055a1f6895296908943c356a23f3751e4b21087868a12631d18a27f41263373b83aa6d0e4cd5924d2f0d458ad142853153248d4709baecde4b2921a4342b69335c8fd1cee26723439334bae66221c43cc45255aff2921268b4489b438569deaf0d1f60995687da4d73619387fa649f9ff4912eb96bc7c56a8a5246bc95fe1f53318b99a627b5cd1e4210e9b0499dcf6b90933bab415ad781c944c41650f23242144973ba4d7216c7b0973b86d44a4dfe9918a3fcaba7e933b85ca6d0e0594eab47f96f99926b94ba2e5305))))
(br 82
(packet 8 7 13 0x9b0bf86a7423e676592557a244c4286530d4b88dd65296290d21b31043984f656843afd8b2982b049884389598d2ebf50929092a843dafdff472f2306aa252cb50c9d761e47f23aa925223c713d97f54cc449dfe24f35a383f99c929144bcb28707b5fcde5217517f2546ca66227c4de3a6721eb6a126627d273383fafc49ccacb43b058b09136578af0af99c341844aa657e939488dcc45561246e629509b99a7b0d5d9051af0d1279e85fcdc99c9e3b0924e869338da045d88b11e9910f46d3246e127149cc45f8834f887a1a9f65b058af9)
(br 76
(br 124
(packet 7 7 12 0x13182ae411f355c898ae45fbd60a21e23d0f4aabc2427ad040f4b755849414c44a8b4cdd375587890b5c879028f05aeeb3f87cc60ab949ca413d5cc9e122530f46eaa1bc1e9272da4c8da4ef504094e4e49e1f3d4788784b94e37570bf5cd1e62bb26e49c93c8e0a13f272671b8489f2362a652bf2522ee7b2727a49d7211ebb2a65347094a0d7e1035b4f8bf49cde1ec5)
(packet 8 7 13 0xabc844ce47292521729b4a643030b90b9a3aed8223eb9a0c3c25d7646c44c7c62c76621313391b4baec23ad726b312887aa5d4293316523144a8674daed82fd0ad9492523f294e927087a47493d8934ba4421e25d233fa495b1eb3f40d045d93f4a456e3ebb23e9d4b851d7749099a4c3ecc697b18349be7f1f44c841de1e5d88744887cd44383bcccf617e29ccd2f214ecc5722745d898afcbb4ebd427e3e4a48f9dd52c511a35e4247cbf3b8bb4dae58305093bd5421eaa10f550a26b609a9b4ae3509b9ee1eb99884db045cd9450c9c82850ccc5548f9eda64e975d92905fa366a2ed3e4dc5f95329093abc6cf7310772b85720d521fd763fc49ca71b4fb058b09))
(packet 8 9 13 0x5f89756c1482c7c4c4267215dcd5fa21e93c7c8683bc364248e633382b041ec29bfd3d938a0c3c2ea6a82cc49e87324ebb9aa0ac162c248fa3624ebb56d1247c4ac6d2e137b7c6e4649cb516b4924ea4937039afd029784a841ec5aa06ae24c127553b89348e6e939ec5f90d56a5f3ea98e94f3fc8ed5c5a8a92ed4b11333b38b5056cceb6ffabc84aaa462ab3360c9e0b0110d5788d92747bd48dcc43bc3449e1e43e1b3d5d88689ec9d774120a46e1a26f0f06e1848d9dcbb3398aa44f64e07786ccd52c1091d061e4deb621cd729282c9e6681628b526e49c8416a54b163b270a6126b59b94514524d8ab593c6e02f9))))
(br 124
(br 79
(br 101
(packet 8 8 12 0x45c78842a64ee28b2132c643e8f12aa658c8772ce8ba1e1b3310f8b933107098683f6323f62f4b0ff8bd744dd670f449231fb1726e22efd86c3cfb3d10d4b931435198b87fa1f570de11237acdfe0851bc6ab386c5e7a264a7bfd0f08cc85ff17a3aec8691d84967213372127fd5e4243449cde1e14f91c144cc3c9b955183497e93190c5e8e22f453c43ba2f1b0879184baa5ea46d173bc366613791c343c4ffab87f1e224e6f2b41c2422422481a0d25fa5349ba4e43172ae22f5786852ac649d5c476d34d9bc3e7ac51575d828b1749bfe4255c2ce72a6c5d0d87933097378fa9308da4855eff0daa97fa2c5e3701)
(br 96
(br 98
(packet 7 7 11 0x194990ca811667b10987a3c4e6d62669cc344367309938a2ce53709611a9d5d94e2e29c5068a7f94e42772ae7b9099e92309cc16af278693708baba1f2714e4c89929cef212571733d8c26f0f9a87714b2b7e90f2121768f87c9d23095d14a7179c88d29d338dd24959130cb0dad8436c265998a0c350a09941c2486a4e416435b2aa22d5953ccdeb2f)
(packet 8 7 13 0x11e9d0b38bac42ec2750ab38b8ab927b5d154f3d1625554e0a59ea75ae29c52a751f3311e415ee2747b8a58ba6d7626d622733320aa520a2753d594a212f8cccd3d8ba154e139a2c9cb187712353853c6cee5b5892f4e44668a29692a74eccc48eca52cf4cb0d10913d33c5d7609d28a9c9a93a23c14d029d9e814ca33586aed0a0b192414cb68186aecee9511e15729a370d11621f232da3c23e1e8492f86cf54e1458792d86d5c4d8a70a64d88d9bd4e518692d47ccc3fcce29d6624e674b51f475dbd48c8538b90d53847a2c47a9dea58487a2f3d2aa45e8b1922e23e334d095a9e1e8b8b0c9e1b391331eaaaa9e724cc3b84337919aca9e8b1b3c89bc3c8680de53b5d162f3910d8b95528b2753c6e9301))
(br 126
(packet 8 7 12 0x4c5190b609ceb0d122b32621848f86bdc478b32d442828a15365948f32a461a11f4705b99899133338c9d43a90a19d175b5025b5333d4a88b8f18c96c3fe7b210ee8dcc48c81aa447b2dc344ca3c45d5eb344aec10f0d076b32360eaf18c89186a6cfa117a29f459e8b3323731012d0a5b99c34868853fe3259cb378cf512b11760a2bb3b81662ebb298af5293711e12c6942994435ee532da2c31d4851b1385869a4cd0fa4bdc86775a89ebfc8f29c3dca62373126e46e92273bad532214869ec2167a33cac1e33d3e886d85314bd0a531213d816f2653b187d499dd6226290cf5050a6479310c34923761998204ceaf0c23d1fe5d8bfbfd5e519ed049194989a2e2476107729aee6610b139ebc512c5)
(packet 7 7 11 0x12a8511362bd43d462aa51e27b093de6e4f5e36b113998953151325b199ebfc599761eab324c28345b0c9d4e2ab610a0ce4465eb8bb0c9c49cdd6a2c4b51036f166bb246a707db788b9bd7624f451625b48d4e28b395a9e43154e4da4d0a524aea925feaa850a762a322983baeca723a3d6ab2f89d5e671b))))
(br 88
(br 101
(br 73
(packet 8 8 13 0x13321b0f2422671d7b9572af0d8787c4de1e672aa4266e26c40442902b9a6840c266e6527229ef7998869b6ba718e94f4bc26ef218b4735e576912b84cde4229ef70a7cc5ef470e29489bd34ca55c62cde562653657879fc328a286528a579c99e2e19e322671926721ad87f1199b93c7f9218ca3606d3288b2366d179c48c96a898b99f268707f99e6e1328498c90bfeae4dc94d1e1e20c4de1e4b1290f199c163a1fa90cdc4cca61f47242ff3f8a3ccc476aa46ca3c3c876291b10f8d8d61ab52d218b479b90f03ec3ed643aac5e8a46cabccc7ea67290fb2a84495d6a28b0d22f5532c3e323ecf71ef331e282882d5e532102ba665222e45ce33986c3dae77)
(packet 7 7 11 0x1dc3f84caed061dd16ff13d45d3229566172a790f203332b8f110d99d85af234d9bc848993f6323ee4243c879aeaf22c90887d1dfb4f0652c95f33918adc8486bdc8e88ec35ee7f979ec35caea389592b4493341a955e202a7a672342428f21a78d799c651b14a4085cbf480c6e471701b9b48ba2cae3f4fe59c91c5e664cd177bc353687))
(br 126
(packet 8 6 11 0x43acc918bb869391167120d8a4348b1175dcf566970ae99c86c5cb62374f45d6646c2e46f8b94d0ea708691418e2ec54b851c765d11b2d9bc8b85b8da1d4e2663da1d36771175c8a78c8792e6aa10e5b1ec16d72a726cfa29c7fd5c43c6c4d9ee1a0f619c7b43a944f4c6258f69762abc4644dc6d1215584cac99bdc53823a7182a9d16355c8409193da369b098c3e36a73e85554e851764dc6c4d9ee1a2367743c2e656116b93895b17225cacee672428786795a0d8a93)
(packet 7 7 12 0x4b94d722e4849133d2b9bc44976ff1278c8b9316122e4116715cb163a3c44ad124a5330a795bdc4292b0ab2133a24c6b982a4c62a6a31535998af0245e28ccce1a9709994d2ec510e28a6f5dacc808a2c04a7c8cb62465b438a2a323b49a9d0b1b12e20c319fd8a026944fa6f0ca21b093fa5d660ae5b2cc14d1632a1d4e25c1391d98e2ec50972e80b75580c6cde46d0ea721a43c86a031b43a6ceec1)))
(br 101
(packet 8 7 12 0x890e6951176088f09549ac2bf988439946bb048bafe1af722e1ff176b91722e672528d9be621ae933fc121a598e8a2ae49c85ff170734991b8bcc52a12238a8e25d47988656ba4c2ce8e55c9ec844f6432d6bbfc9e8aacb455e433d7fc5e3225a87b5c379412a64b67a9797bdc5f82a6974d9be66304609941bd2e719ec5e1abb12e44886a0aa94788710f54a3c878bb7ea0a8910e0f6a91ae87a251f3130832d8423505b0830db435e7a65415fa891fe4392e9990897087578c62ec8bc3d66891064251e20c4860b1d3d83392f4bc252635c23e6690d750f37aa4e245c415f76112143825ec3217d847aa48ba4297379c44188343d1e22e975da6421e6621a8b123ac9be824f44b90f37d062efd409171066f0532c90d3d8de2ec4cca6870bb909ece248484a1d069721e13d37ccc87c24ca95a3d82c5)
(packet 8 8 13 0x7bafca71765162ec514e29e1a850aa83fa5527295f8732424a490a4e62969311ae939ea243c48bb5d26955d894d041fe120cad86530590a4d8a2fc99a9c2c2f14a60a86b141ce7a3dca709b8baec5384daee5a5986a15832f11d2658a12a995d9264664e21c26e1e9353849b14988bb4dc5c214de26d0e0775526d26a799c6c22ec153853c64252898cb5d7645c949134199c419fc22d8211ec137a9d8a29c29e2ebb0b3233175d9c445c715d8a70f33d59a250a236871663390d46440cf4898baec27a9727a678b84ac95d04f27184b155e08f4354e891323890d44abc4d89b86898a543c53271043124c622c3fe7b2133a25aebb087cf43fce3094c88b99caf44b1526fd))))
(br 127
(br 88
(br 126
(packet 8 7 14 0x1339aae44f6468ba4b6927a182c52d94718b3d20a4d68e2342b567350975694a1658b659ea26d241450a661167b355cc84599358f88bc8cb39281339aab6276143459c96433923e0ada0c851f8685d8894fb056992859da459d6cad921b4d941fe422b6b7419ec24908616ab178f95ba0c642ceae2b70d4b850ab62b70d0deb34bd5d7615b3bc342e4869668943d9e722844199c9e8509ed32af0cb628cb50a4e8f29)
(br 130
(br 101
(packet 8 7 11 0x14514b6bc8c8b8b4ca6af092722cd458092627c9347e2e27420d32274993daec4ca7c11eb6936b95b16629f69bdd24bcad3190a5182991668bb1d842247760c968e11a6f27c8c9014f9262eca3a94f7690fe22cde11c1f6026299c0dcf6774f8d718a6711d275babc843e880a4cee20c4490922eb68f94c2cd062334711692c04f6470f214d82772ae0eec12288918a44a9642674f901117a2919163bcc9643470ce52a4d0f27)
(packet 8 7 13 0x35c62a7d3f0bb1657224d8a9724662c9494829b5e7e1278b8909fd3a6f598a399c998b3484b27b4f89121429acc5d8164d2bb29a5c9f08b4ba4c9384364f33389491020dd3f86c9d3a49d662446519c56dae1fd664f8594b9a409934a4d2e77909ee722435b15b99c9c4989f0de33a4e42d70949a4f6c291903b22eb72949a5e5ead1214b9212027b4f83b877ab8ab9dcce24a773da7d8a0a67f07745869212999dcf6970a627418a373bc84f69f568d721c4f90e1e3019c94c18a6f4b90f2f202242819bdae22c53439ed66c1))
(br 132
(packet 7 7 11 0x4f65f4126e21e424948fcdcfecb03face7a0b35d862d055b27978bb4a44fab45bd3e10143a84b2a7ef22537956ace4b6911f4a6aa55c2ceab274666a12e754a46292956cf65e4f44fc9c5ace49aa324d480c86ba1ec3ba4cb394d5d975b14a31442aec1de52ad4b949554314ee31513414f9571676914a087629dc62a253f65928aaa7c7d28e9484bacd76890754f8299a41d476774bab66ac1)
(packet 8 8 12 0xa0ab46589307789a2d5b294648da322b72f2df1b94cf423eabc5e324855728efb6593d45c9ecce373527255d199a8d715ab394844c0ccb4cc29f572285d96757166d7ae8b35163329b48569aebb0d7b787f10f19a3ace7e0f6a1091438cb3facc33a66524464f3359ea7e47250168ea4348b4bd6c3484f8df2742ace8a27c45c50c84feb39281dcf6971668b167250b30a69f929575152186d9582494a2c7c8c9574e61a47c8bb048b88b43ace8a08e7b28e8723ec192c9c92892a861a94c859610e4fc9462966166c8d06e61aebb10eb392cfca7ade13ed792c8e3701))))
(br 120
(packet 8 8 12 0xbf1254484255a8f12a2b542bf49ca4495f71f12742529aa89f6b9092122cd1325212c17d87e89f9290546c49a8f25bca2448e0a50430bf6422274792d246b8fd44c59c94df2923627c14d3e4a55b6992c24f6c51298c919978bf254948a39ed7ea10de3f9473da264a49445c244d2536286550d2447ca652462da422e696294cce4a43782985340b14cf496ba242ce53197e87f22c3492a5312a4b89712e7b50afd822cc20e674d04ccbe422672fa68a1948d42865224a339667ba388fd062e0de8b0a17e929117b4de64a7f0ad99c46936b9855abb)
(packet 8 8 13 0x5041ed8a019cde8962a7d972121a94865c7e32232121a094e52ad5d89f2644b8ca32d1f2962b048f9711665d9865226456ca4099b4b169208bb094933c865247d298caed82fd0af32d5a0a990b2d3e15acb0a15a8cb56d345084791caaa4aa1568416c255542adadca5261c490b2c3c890a82715685043892f2131ab6b6990fd32d3e495412ab295684861a556529aab6b6a100e26350a5d5a1cc50542349ec9a88790a3ecb4fb058a57c4be435b12a4094138d544bd5a7e84ce820ce739085340ab4498fe95a6c7ca087b5064251c4b966d2c512f232fd496d24bca3bf6b645c2664b4714739a269aa112732847d3f171295698a972982868e670a642ccc948531ee66975fb057709)))
(br 101
(packet 8 8 13 0x7715d5c83f94f90a1e9b6b88b26e2e6f09b7b8fe136afb5c1ae9b3f81bb5c6757d1e467b2424361e484f136824a24810de6d338d726c409944d871434db313f890a1f471210df2987b5c3e86719c9c33895c85e21f438955722ab272ae879bc78a42a2919232bb9395587d1cf74d10fa38fe1734745e322f7210b937a2f0f6bcc4ee9313a0f67d26646233475294759891ace7f17290d1c13e2f3325e45f16f74d84da042d4ce8913a1b4caa549a1c45e424ccb30f34d809171393ec043387d98c26a6404609dc2c9251024ce473980854a9633271678b845c043ba4aadb0c853a2af170a4c7dae3bc849090113340b067228a164c1aacce33278683ec0422e43471216bc7c99933a390126684d55021e48949c9c4e5499983fb5c95a66a7d1ed293c8de29f)
(br 96
(br 61
(packet 7 8 11 0x14a3dcded71326281bcd32f56a5c49e8e7b8994488499424af1434d28910dbe9dd8a3c41025b78b142764ad70768c93307614d3b359cc355a9f2527b9471022426f86a7cee9b1012ee4e48c49e026f6b8fb10e8b035d3a2fc59be8eb3)
(packet 8 8 13 0x4acfead2024eacc999662ccd22ec0773929a04ee971393494aa704dccd2e53894d3c2729b78c94ce2ec9b2028cd142b52e40480a5d6623f252721dcdb014dbc4988abc055229d458c8b31e2530a794d2e53936f70bf94d2f339cc362e6f0d22149196d4e204a38539950a4b599474bc13a59a394e774da1c84917408bb2321172db15e20b653ce61b3323e242849094bc7ec60854bd9c25ec717998eca28872664b9194d12f1f2ed4a131a694d9cc5d0940dbc49c99c5cde0ad34ccd4a13962aa499c5d035729814cdaad22ec523e51d660de5924ab38088fa055a0ee690ca3bc24368de0ed3940a6a8962bc4ce435191520ec45b14ce13986ccd09bea044cc764594e14e4b22d06205034da965e9f))
(br 126
(packet 7 7 11 0x11f94d844aca0d8652c50faaa84d14f33b1653312728f9661f51f22eb344917272812d223f25b0c855a1dc5b6429712e1de8e7b093ad8ada8f2b13f13b499d8af12128c884a5d0229c67059bc545aaa3317378215232f0b65312e599366743824642a715b8f890a666267048512631c47618a8b2b68f91f8b9dcce97498712662165f391239ca1c4b89721e7749d5c4d90e21e933bd1cf6b9)
(br 86
(br 151
(packet 7 8 9 0x1667f0673f9ec998891ef09a9a7c4ba3e25c7b8b348652673d9093c422e69998ed3ea51722663b908b31ee2153e7b3e8f110b33153a6c7e2e6f021bdcfe10dadca52e0b633ae54e4cc476930909fc36536104ca5d060de33b5d36f1a989729c2830d53a2f3308921a6d53835e426d4bca47693)
(packet 8 8 12 0x24775049ca66f59859ca494d241a527213da745264248e530d0a4a7dee12337a6cab949293473da7c3da52936b8599bc5988537c5c1ec960f23f5294991a7c0ca9b3d92152a4cfef10a74484ed1d6621a91ccd2e05348acd0229c26dee176771e36929a5c3f867a3acc8b8aaa9c2ca5e66404b1acf47494cf23378448ee12c379dd2e07f3bd6c37a5eae0972322681b794c9198a31462acd02674f8852ec2edaf5b112259222572990a5d2605937a5c78c942766622691bc496214adc34429943c81bc04d29d3790f504808adc064e214ef332930940a7c4b94d7b86704f868fa77252d7878458de7704f3ba5c4ceaa9f93a4cf739))
(packet 6 9 8 0x1213e9ec51e560da594d83794c9344bc42e51208529ae52e4d83ea748c867164f6b9be844bc40ab21448339c45d82ac84ce8931ae5272f)))))))))
(br 98
(br 124
(br 103
(br 92
(packet 7 7 9 0x44c84a42a71274869a9ec4490a12485172a7096094d24f352433d88cac4851313790a4e36226a713790a4dfa2d4fb1633e87bd244ddef611ac26231d0f786a422d727889212b30d8dc0416d0e3ec7e942b14591b24e871118492743a2d4e21b59127888858d8a184a1c8d91b7ea5526f3)
(br 122
(packet 6 6 8 0xb8c34b48608a3d356abfb5c441ed82297135ae232112f89937938ab1319795588a6416d1e558559f532c19e9273ce1b09)
(br 67
(packet 8 6 11 0x8f93890a4e6723c9f9479395f909ee4a4fd217dc445fc6c2996f4bc97a0c9610a58bf4b794f9cbdc599113f4ca4e89f47d1cf631cfd063a85527edfc29dfa8f46cb7131e64dcaadce365542a51ef109f5894728f55549b431cff94850b1c2da3e8e8d9289311a13e856086096d1f25121a38a2aa5e225eab111296088899562f39e93518257d1f3926646d6f9bbce1a13d88a645bd32a711246c9088398d3c44672104e6894cad44b9113fcae1dc9763ac5fb09)
(packet 8 7 13 0x6088f42c9416b1db48b5a2c444f89ca7d1d5584c4b6a72ac1bcb62629925a158e10b3d2268afd1654758f1b11b2d5324a55209ec4532a723a9489f47aa65e21a27de2a97b8890d222d3ea95f8fd11d54a62f32af1b3c92746c3c5520f19caadee23677588609ccf15fc94aa85a9766244cab156b56095731c5553eab58bf45f9ee549390b327cca55a14b4aaa46d4f1158c74789262c427d6337162f14192b47458c96a73d3ec242a45fc44e62265fc94d2163092131112a5a962fd2422c4bf8491e24c47accb10f633afe2244cb17ed1d0616b0d0935fc6cb6c8602ff))))
(br 79
(br 123
(br 151
(packet 6 6 10 0x7ea943987b52c244391752c3445c478970db9860c5c1064b60c344cc76c214b1704cd863b09959a48e9373c454b5ed68505de34fd078a854b0d448aba8b0d1498490954c76c217b84d5c84d167b11)
(packet 8 8 13 0x3f4a0c4410b454597c2ae221e2ab1fa3c65673b1c24b1842cf6de2229958d56d7078a151630b490f1959a47ea2226416b6f888a0bf52e85a4c4d5622c13b2589dbc49e224752b7eaadaf6b0a560895c4ca4c75fa4f52b39845a9422e223047795c266e2c417d4a4945d90f3d84b05e26713a434929dd82224a11ddfa4747e9133ed04295821cd421fde32588893b5c2d3252ee4f0907ece5458881e27d5bd56859e97f13a484ce4f0d13d92c4c99a1a12d3d89bf43981e24ed16df131717893b5792c44be7b1093b9232131d7e81ecde21ca648cef050ee438a59bc264a28b1d15693d04a58bba2c945dc26220b612b7e995767316a22c85559f429cb5508430615a96d0287a4850ad45ab0408793c35521e36f9e846c4d132511652cc117745928875ac44be8f))
(br 158
(br 120
(packet 7 6 10 0x1af253f47ea4f0d0cb9592b928a296390cddf6112589571f6cb3ec85ae2ae19763b6c8458d6790bec51cfa2f27dab85c71b470a9b8cde8b257fc446baae514d71624e9f50a17192d1451cb8d164a1f65d28e7d909ec51e8a51c588bf573ebf55f13058c95962c47d2362219687608bc92e57897d5d7b9bc445892b5793343b2c49ca3cdd0ec14184bd0ec124e5ee8e1836919693047de6af4733c960b09)
(br 126
(packet 7 6 12 0x26e14188aedfe992425d825cbb7fc845297661a0a246b94ac104e9662684857a0eaa2145da24528e6c114a17629596610a90a81a0a54538970cb4b8659fcc3414493111232cc242d043e9212c9441fe9645d2e429950244c4cc241852e1e89bc5ccaa560a1c51d097f88bbfca283ec4d177fa0eaab1113989232ae204cb55c5ec305)
(packet 8 7 12 0x811174164aa90858b87aaaf5d5161ac122211d58d5cb8c455226616f42a4f4943bd44deaeba8672af1765a95830f021d1a9d0a5bfe827b889451dc9ba2650622f56091710260d148b9112bb1730852c452e45c8ba5d822bc0b4caa554cdc51c7fa58a5c5d762c424e831754bfd97210da5490d6084c9f42a2c465a644dcdb1126e86b0458933693288f26e993051a1829521c54897b04e7451627996b196a560c345a64a15552e8f6b888abd8d96ff15e528574c887549550851fd961fde62bb91979956251c479cc12e7165a958337419350c11323054b5747d860b09)))
(br 163
(br 126
(packet 7 7 12 0x5794af122e0cf17788ff0af298cef18990922444cc44ddfe14b4b8bd86425d09612efe2ec7b0e64b3ba544851115e7778ac46592398905296918cb9bd857392d8c1f4f6204f126eb4c852a22ef12c281828851161ecfaf158a4c45ec245de24dc45ec3050f67f93378c4d0f49)
(packet 8 7 14 0x3dc24476c290a7490858d5612ff2c244de249c82d851d84a3c5864211f614148297efb1e27f9273fe127792878c141cce23b8aabfc21ec23bbc4a64151f2522687db51a2c321292415ae13543c4c49ec3057ace429487468698986b9a4a582c953a28a28a5393c945264b131eb0f089a1e8b21a6b0448407fa5a42a5b0bc64a2643d92123c7b3ea1c242ff4cafe6a4d45ed573125291346d164af1b684aed2a5c9c2262af13c0d2cb894bb0d164af10b9ac74b92c869a49d131373dc863b1126e828aecdca5abaff90857c8c3fd4b1ff2192c45e2cb))
(br 153
(br 122
(packet 6 5 9 0x2431b08f53a1ac123a4e5418691b11b9cb0541898b4c6c7f9698dd76425d1239c9e62633924eb3a82c186c14798966b90db3886d9c60d6e4e87)
(packet 8 7 12 0x49c93a0b0d11b80d54868b7c6e2e2a5af3122e49eb258a0b491e210f17033c4d77317e882a7491bfc65867aba4ef192884bcc898d72baa57885ae275da0bf61a46c58a0a7ed2459dfb310fdb391b3f6630dc2a244264a35c3c6ba30b5fa2860c5e82a5868284d77ecc48dc96424740a6a77ecc47e8ff84a3b25048c78c5d4a53b3835ecf2349c2bcbb2983bd159717a5c352a47478c347f85345e363f4b586abc3c61a14dfa197170a138c3506a558884c948d94b8bbf4af8fd35e461825b1827b7f89d18265c5ca952c350f6116f2997648c5da961a44c899137ebc497891a1de70db3824aa578969b7c4c44c97a271db4c6c8d85880fb4d20da62667928fd0ef6990bfeae12378c35af4f))
(packet 8 8 13 0x82b2c82bd45263a2b3052922d6b30d9c88d14b889371774b6095f0d4768a4dd3516b3923af32b23cc3daad624360a07995d6ab10609051dabc16c226ea2bfd7f25aec9c514b5a485a98349ac87faec5ad652a053b9a1c5482acee29a156aaf58849f0649bfc60932262ff5abd57f1b29613792d143ff2ed72360bb2e97d3af5608ff234508a14b8af5d9b48e94282aa59721044e0b696b83ec4eae22323a292f434978b0caeae2fd2f9bc76122572f11d9791d2828e99ca0a3acb88cdc9b9fe475412db37141899ee224dd05179b4877aebd58242478c14ff65d5e42294b7c444161af31138e865c851da289cc761b571521e71d5f8a2c4422c9354b2e43378789aa0a43e9a23c3d69a4251eb51619ad5c22c7b58d161ac121a9088eac447cd56a0f7374bc8e85f9aafc2ac1ee43378e93786ac6d60bfa4da53784c464f5b)))))
(br 85
(br 101
(packet 8 7 13 0x4248eaa47f91d43cb38ef0a7f2364161e35c87c25fb6f23a257577e90f4c8424424fd82c76af2b43cde931577e858e6eaba4e122c458d5d174863a48c88a568bbf425d27216b8a912681047aa4af370857e9110de9354b5c1dc8549c5e1f3d10e49824e2f058796721eb390f8ba4e43012421fa9c9fc532736f9184395c24cd79082bc7613579586f039c244e9312115eb12bcdc043499be0a24caf58b1c484ae0373c95d3237b5e1f5b26e099c59be9e2a67a25488cf42738b37d3e3a0fa4c9bc6bac34f26e2a6af1d161ab9377e85089752cdc5a6ae6f8ec2403ee066a579bc3e565ac476d67eae44ac96a521e2424b4b84511d5156f25a5d72772565290128b2b4ba1e2ef7)
(br 141
(packet 7 7 10 0x22693aec7ec3c44d4a29c89a96bf1d28a0af259dd6a0f543b06b24de4224273242771ea2ecef4b16aac893d654e2d50a8711890a9d6615e5724b59161a29110774690d4aaeee74b2965fc5c9dd771717253cf543a9ca701)
(br 71
(packet 8 7 11 0x948f79aa7a3d43d66b0d9cc3c4e6121ef570f53ece626227390de3de6b4d079abcf61e750ff44eae2267bae65627b0f1055cc364ebb05aae493a3a9e9f5ee21e5364eb510a48e1a9ed0487c250f112ae5d93d6b9372275715795cf4bb8482a4be2970d3c94d2b0bb8491d5a60b3d93875079b4b5ca50ea528b4d9c4f627576b9bc2d46d3a8549b5ae877bc9444e725950a085b7c8eba3dca5849131ee48e7b0f2c31d1ee213052af3d139a0bdcfa29d272b3a93d21f290f752c744290f94888cfc24e730f95d0495a7a295ef256b8f721e256450456bcf62615937915ee411596b9262af297fa5576fd)
(br 61
(packet 7 6 10 0xf70f782a27390ef211762947b9be3b0921208b43a362610a3dcef270854bc4d763d492c8c4964f0d80b0448e3a2b67b82bd4a570def7aec4dae25c2deabcf5ae0ded77bc4d76fd24a7e8abade8b2f90935c3fa135b086c94af015890924292b5c5164b01438439273bd243f49e91e93130fd3b90e1f46b9dc87a494def11)
(packet 8 8 12 0xee8d2b9095395b9cac44b88b9deaef707727ea72b739588974249c88ed152e23b0f3bbded74910a214849cd4e24f0929c405ae48edef73b84b9392d4eeb11251728ed24ee9e877ab89d24f1db0bde229917645e1e176a7ad8972231d06f4492a1773d8ba06ae079448af4a9dc538ee29cf78ba2c4adee2bc5cbdd7697b58970de69079b78b95391124b6b7b9dd3259c172a7a28d745e1f3d27a29d6245dee3fcf35715e6b88ec4c7f9dede43c9735c3b94137bdcfa1e495cf62f6b42bf42e50a1e4accace61e452c5c528dc42962294f2574585fd17272c4468f2bb0737a88b5ca9c43cfa1cd1a4f4fd0b622f2baba3572f73b8f70a790c04242f5528234ef055caed2e24f0f24e59c426425ac9cea14b0987d6c3d53f9094593c050ec1)))))
(br 82
(br 126
(br 73
(packet 7 6 9 0x4bc8e8a3a1e5721112264a7329c44592f4ad4ea12524dc94cbd05329ae14fb0c84416c30928a41569abcf656970a1222d7b4899285419094108b954fea14a8378b933cac5c9060abb045c86c245c57b5c22dae1bccebb4484599d1145e56f1)
(packet 8 7 12 0x767b123328f713132c15728b0f22585345814cb0da4f24947182bcce6a706f8b91711267419170b6d051238c4c8bc14fe1bc1bd034120af353aec3cd7625cf622ca723a4ae1299a5c53dbc7653cd715b98aec4b9130f69720d76ff1164ac4b538955dbcc0cb5b459134ad2e873389598c95a5c4ac19cba8331aee2ea10f322f2b31829a5c14cce8da1c19ca1848a153bcc9625433a0414d2e14cae14cceff0fe33bcd7635c298f32ed13092a628ef1448979e9f4f6af0ff092d1d826d4784968f2345d16033a1c6b9ed828f18e45d8214763c8d1714763a1eba8b3082be7a95bccb791b24a4de132b33a1ce61bc224957f99c37a2c8493d8babd764ac3894f2573d7b882aee671711795a1d2ecb))
(br 96
(packet 8 7 13 0x41afc46c8dd266a4acbf929a44860af52269590fb585dc3e9e3cc8781bd2f2b90b2e0a485697a91346c516260fabf88d1c6585f9ee2688bde4b6d079cd4ca35d1e09d92c5c82bcd4e3dd0510622d4e6d0ca7f5d88d0274c67f4ca9c1fc6d46a0d7e2fd1318e0dabb5fc954246d210bb9093514cdb612429a8c792d3d9642493a37351fe8d9099b94789c85eb5d0878d8639eb2708f34bc5ae4ccbf08ba491b39a9de6212ff2a47bafc4bd0637832d2f4550667175dc3425e56116a72a4bb878879084154e43d7ef30bf7993324f5d979330faa745a1c62107170f73d88892b849b50e8f2662ed3303d994ba4a9261208143c451790a5d973d)
(br 101
(packet 8 7 11 0x11d45c1332f8ec6c3793d9893d0d7499c5630f23a2233d87d14ad90f12a1ed12bb468f51c4991af25049a261e8dae89b9577f88db0c5e7a2ec5dd6c508975c905388a192d741268d506221af6108db0c462f3d36892bdc1bd262646bc94fb5d22e45c7fd06233d099ae897d760b1d54c847b8f73684b9e4a2945c48a1b0994438b0cc4f2f5868bb142970653e8c74bde622e2e611255560aa98e87307f9ecce43cae8912a257572566e7ba3c889e61b5210f2369c4e6266f330a1c0fa4a9246d5c87b0229c4da9354a5e7b09)
(br 121
(packet 7 6 13 0x2047da364950f11032a4d6243e62434a3c468aa923611b0d348a7c94949273d27a92d741531d5f8c71b50e1b51a2bcae92b8e9cc63c9e0a2644350e43512af053b1ce65d86d54a4cf3613884dce652d0f3d88831cf6a387b43abc8e8b99e8c754a4d624944c5ea929b49ba52252555241ccc7a78c7add765f1d0a5d84a597b97d745bcbb5b3981ecba6930c354309)
(packet 8 7 14 0xf76184a271d1e2959095083dabc37a4d532518e0c72a85d3ca4ca184863c143c99ca19091727b4123ac7129018d753a93829370a787331c38a76b76149c163b2101fcba939e87f2a43fa4caec84a4863a4c4dcf35d0bf31d2655b0a863b09978485769d1262fc4a65f6184825cf6a1137ab969a7a4e431d8da649e865b089e9953a4bcbf0b0aaa3d49cf6121265d22d1e3dcbb14193aa4579255d85dc945dd6eda3ee3a13a8d1417fa4e7b210bb9285d93503e8b324a251b45a3c96da3dcab9eed786bc45d85da364255455dff4749893d1c7ba7b2f8ec24f711)))))
(br 88
(br 87
(packet 8 6 12 0x58c29d264b0c65312614c9325c6c24e1e0969511131896972994710295236973fc254a6871e24ac969333bf4a38fe43c8eccd474192b4cc4a825ccd0a77109258fd5093910f9192d2b47318850615096c428712d9fcae0a6424e2424c24ac95428c74192c63853939525b4391b2128da252b12a19d6b270a72b81b4968714e57388a733aa49592b21c15c86a72589c8da577da1526f3147256871e20ce8744a0d421dd470ee43e8e51e2e630c20bcce2128bae45aa04c62143fbc43f90a30ae4a6874ab2c1b4791e2215023c46efb059788f35f8ee615089cdbcfb1fb334b8f30f32b9f5267b)
(br 67
(packet 8 6 14 0x172a712e22c5396d820b6ff4cc44809093f54e12ef109799a030d9ca141133ece459cf5824843c64b4d2aa44cf62225620e669710a25acdfa0a6c124a4969a5567b1110644454b057e5bc999c9e87f4c8992144f612173097ea4c495ae5167b11258c72225314e3c61229d732b45cbc8094e2037349860a9cb9a270f17f012dc6c284ee28e4b4457e0549c486142613192c868fd0a6855ca2d4e11612d8f091250db3d84c9c14e43258b53385786aa49590d32821a9d39a6a1526f303fa15660549f5325b1527707f308f2a15f8f70ff2e52a852227ea852e7b14251c08129984ea7f18e99598448ca46d8f091164f612f12528b9018d84a8ca6784a1526cb)
(packet 8 7 12 0x26416d528b045cde7f9fd2a0797f95c33857639ed32b30de08b63bce12a709927a31a14ca4749293327638cb789170853dd1d017fa4c608c13786392de63fc3dd327b4b8f323a9ec3c8e87986888da50f42ce42532b0aaa94c84f49b84c956531db4aa597210fa3d90d266444fefb2227d65bc526d71fa0778ec243b912fd4c86711733a141127b45a65660fd3189e8a17ebcd16611fa258fd37a154e0959fd96f10fd4c87f31cc60cea73f46a854985263b090858ec6c1271d848d778c44888a64f40ee4baba4cce1dc950f61bc7b3b984999ee858ebf52eb9)))
(packet 7 7 11 0x13db0d5e3b0544421c575eb4b80c6c4dd477a8a0ae5494c60a2ed3714eb99ec3c12dae4a495052e92a7ca63688a1c4f6520c2a798c1572fd28e2fe6a21d4e51c25a9cfa2224bce6b52eca4849a1c4ea77e90504deae0bb69ad9cd432f8e8730c182ae44287f438c151c879fa9339ca67b09))))))
(br 103
(br 122
(packet 8 7 12 0x48478a7c84bcc869e2262c1405334d11e2648fd4c90d5c809331328f4fc8d8213960c344f64f0979cd43cd722730d4588d3ccfd10d9c8874bdfab95392b44c16bb2bf643014c89890d34bcc2c27948bf42e29189921979374f410b2f50c35e68d0918993d7992197825e971e6971f7ea6613291139c9fa0f24586f4cbf6424dc5854f819eefd80c74a6ad29c91d23aa1908a6a7253421e93694e51e132bf4beab2714b89c856a2be12f219584d6d290a664e9f32e3f5323c67a7b8b3272164b97e93790a5cf6485273dd172fb5929033ab6974712e28450ab4bb1f1422271fa2913aa84bc7dfa3c43c656832431f9ea7c508a4d15fa9ecbe1311)
(br 126
(br 88
(packet 8 7 13 0x46d1142488a5c888254a7314457284a1423b4f988b99c95d1599e9b6122133d888f48e848d66624c48ea148ea5e122448ea141dc854caac52a3a425671375c9de02979492109f3bcc44f85999c4f8aba39dcfe2b494acd8f03077558da4752a8510a474ee97b4944529030ce3e90e99252a5598379013b9f5563ecab08a439234896c2b85d05d1dbccee4345cce443a14a68b53836ab45c90285014c96ab5c9dd2e7921221287212774f829c4c86c254e09f4092a7d55ad49483494c34a254a25c1593ba5e2f010774ba4572f1)
(packet 8 7 12 0x3fc7fcc50114f45e02b929246d721e4b990844a7de229c899733d1e2798f14fa4c0f281608969843cbce1253c86c5de269aca94435012ac4290e3ccf2a75c89ea3e5a4abc0636b9098a035d3c8590ceb343853ecb0190c25321a5472628182e6620f2a760cbcd2f352ca4275723dc972e456a46121a443bc42c887a49174485588fa5dbd1b4cc4c2bf1f9e8264e73d9091309741cf50e1571325b377bc253e4242ed548f9160ba850ceb92b6b59ca249b885848b9aacf486846cce99598a4c25eead97c447b8538b33a83395a73529e61215af70c7899397b8c790c44888aec044068e5ce23497b84be6f4990c253244498c4c26622478a54b88f55bdc1267903ca4e9e675292d22eae93a650b38192648c4b94cef4f4cc85731d))
(br 128
(br 142
(packet 6 7 11 0x8555c24a2c4449ca63dc6c4443dcdc1ec266e6931dc6c424693993779815a1dd323baea4e379148afca284deaf811570a93e9766e8f848fb5143ee5a5268a9188bdc4c9092647615d4ccde4721)
(br 127
(packet 7 8 12 0x12d1565312a5690642420d0f2d3d89555d2c2b52e4a41668796a64f626ea6c941cc4b853399dd56c113248ab51b2112e15a694981e6a94392e7324df64a44b533532d8284730e6911229984cd496a4205748ab448a849695792a6612496372901a522fb96c44f6bf2222345a9e216d0a831322357e2155ab30855685310aad1dcfaab9292551421e4a1528779c2460c861ab1)
(packet 8 8 13 0x1594448b89bd5d390c146ca45885897f2946a66ba54c418832d8813dac55b350991532588cb41f4162f13ece66a17e9f24e21b255fa3426f59aea1ab179848cd45fa432d121558c1568798ad3ce6a2af351663d84d39d764abf4888b2cc49de64792742a9d0e8d24a46a1a0da15ca737d74195820ee1b4cac1ae83bce46556cd522b194c24484a7a431b94a2216a90e5d5b08bc6eb27bdcc79891c84f394d3e1a12a54cba9912155a340ef3958c44ac88d53bce6ab9)))
(packet 8 7 11 0x1fe890ab84ca43dcab44a56a51290fa854890945e731b1090ab3aae51a4265204bca50e2a4fb09588bf2c481897a2e132b06d848a12fe2e830b18688303f95d06698ba7d4ac11665565a2fe4a5c8ff3dc54afe121ee2757f251ee106bf11ea960a94959552957e584b8c95ee1525d9ec253e4940a64595795cf553090a93aa1a2af2b9eae47b85fd565a5861aa59783ec245350d41a941f73d7f87d29a86c5d721166d1067d84a144867a4357227aff9295729347849ed6311))))
(br 121
(br 128
(packet 8 7 13 0x23d2d3f41532d8290e20b275d89988754830a0443aa5232d11b095f9ec48d7e212bf4687ea9c8dafecac1046e9f3123723a09099a893c8c24f6b60dce2216788c8d0946c88a124de366118327ac884cd4918c19aa6449c9924f0929d9c48e72246fd4cd652a3d4888c14c84c682ffabcb44991d152476bb550a711daeaee9e53abc6c4c983095f891ad4263417fd5c5496125aff60c9e0a9f14f7e83c9fa24d52083318d7498ed0aaf24a21a8b7e8b287f8ee530d17e59ecb2584cc4da2451d0e24c91d22c93a1cf216c8754d7492ce453814d0f6757bf6461dd4d2064dc93c8d4d1fa84d9d0a10f5554a7c4ccd749df64242a69a7723a8dd3cfa2362a4fd91a7c6b8ee7f8939dd0e9129abc4c87fd750d84afcf605b84a1c8d89185ac4672d78690d7fa7c489fa8d881906d786a9d82b1)
(br 126
(br 88
(packet 7 7 11 0x8490e8524699895c4486a37090aec6e6333ab9590a541c2488c7e6e9f2461119194d0a0955367a1f4ee85ab83e8a12b9ec11191cf50a87a3abc10b292d5095087dca52a222a50a7cc61e28622444889854a24a6184d1d162228908b94a1494c0d26c703b948610aeca47a851471e4ac8f516b99891b10d41985824c4a10f219d4228450c25114598494a4a4352945c0d4aa7)
(packet 8 7 13 0x27b091fe848ff14e8788b0447e0a21a8da9cf246d332b246e9f2f29e9994f97c757213797a541ece687050a4cbb4585d21d4f690c740d264c45765f1d539e43997609d19e5e6953b065227c4f89f43bee2247422d8218e5a54f2950cbc57897a4c94a858e2533125f1d539e427e621ec82a7e7aa389f9b897912736391d0a1349c54e950ce4bc9ea7e621ec27d97053085792f829ec1071160a7ce68784a948e87b4892f215422374f2528fcbc56e9e2560b1d9885d8bb3dcc41a4c0c75422545a434d76532f98a96123fc44a7c224a7a0a1e222cb470e64dd1f88a7c5656f2b21e6931b30929818c7207294191f283110791dc6ce6a70953391b27b052529553aed8299))
(packet 8 8 11 0x47c4410eb5888ad848675da2482a2211154cc6127b088a0c4e8a096d0a25a5b54a1d7e2ec9892f9ec6c15e6297a754ec125a46c8f8878d9ec8dcbd116083f9271b0c7126bf0fe878d8c713d93a1eca7b1290e3313c896cd46d06d3390363a457e0e6910e67f4c55b43a348da0a14b86cc6532f84a944350e48d0d8291b21a87a1c29c998d8a913a9987afc8f91f7f8a94b61b05988a2cf4aba6e829459ec3d278888dda48dcc44148da66620994390d52a0d0560cf44466e86d6e129f)))
(br 127
(br 88
(br 126
(packet 7 6 12 0x951032dc848887d90882ab4449652955b219e89f1124f53203ea0cf703a7903416bb21a3da445e2211f78cf642097aac1662b910e445314f8ad05705365a1d222455ab315d9885a4e2b3223313f85a60aa09c416cef3160a7cc247c559114fcc4053b1cf4feb34294f27aad07b8f93d47e37554bc2415b86d5cee42427b092887756aac1ed323c481da49ea070537a4e8f29)
(br 120
(packet 8 7 11 0x2932122e8d92145e233508fd05524d501b4c94445ae3060232c14e92a7b5c2ad830192894b0448682cb0fb65a3645e233514712b4f9491325b6a3446d612e88923723928b0c7cab8d74051b292ae8dcd42cd2a1dc95266a3a253e5a4fa10e1fceeab46c95835d048c26ae35c4a6131142909253110874881f5135d4facc48a532365cf45a50225e849b652123299080fb7590cbc5b4db11a484492646d1122256f03214b9542cd090cb10b134fa24fe1dcf27d12611b3b9ec46e52446b6934b83f9ed66919e807b449fe461127b60a7c42831c3c9dcfe8d3eaac4a4da9fa4c23e47c6ec73d83ca94de2153e31c2ba7c1fa94308ae913face4aad)
(packet 7 8 12 0x90a7c26ead12984c364e2a4cba5e427b1318b884d6e4e20b5d082d6e4ead9089496b05252a2c3421d1a24682d745ac364e2d55321b0b2c5a85ac368b11087ae82acee33e0c596bb69609650931265b5fd76622bb3103bc3460d760b215490d2ab094fc2a6fa5cd05aeda64f252ba2535d428a09dc32cee94d75531b)))
(br 82
(br 120
(packet 8 6 12 0x11f0a94a57e2eca6d1d132513e1532121ec22434d2c32d44896a97475fbed0923e848f523f27266d78d92d0a9275221051b9ed3e8992a3c21e121f620a18f2d94934f6976b889ccc4ce5e2fce6234a6fb17e174bf349ed3e1fc4f9ae1bc7a9f52e5f07f2049f89a0a4a94c22e694092945d2ebf5db044f812679a0b5d5626692d1c9091348529a094f92b5cf60df2929e25cf61b493254feb907f1026f0de7b6b8830a69f20a8112198a54ce895dbf4107257d88d49492bec9250457642f54944955f290af1275d9295d2d325909749b8c70c72ad2494da64abf06747d5e47cb4c96420936bbf693054482ba36ca64abf12244492da693058484ce9325061236920bb978bcdd51b4990c144963e293057ad04424f67d881125a4abb9b46ca4f2ad)
(packet 8 8 13 0x54cb499a3e4ce3650622c10cb09f4be0a21a792e682c1379411e488aa4fa32cc112d60a234115a11f3da5daf2f4cc840f56b9e6922ec35e36f54c882899a3da6422b65224c3da3f0512682acb2104bcbd3329133969338292d132a10d744c156590882d6c3389797a6652bb5c8a5aec4ca7b410b7a973da4c5e2210e27ccf8510e27e8f311220224ff41559e55a1427b10e25582cb4f9844387b4f82658e795682bcc71d8a67ba39cc1427956a5c4b8532626745c972e85327aa0c5c974aaee12fd))
(br 130
(packet 8 8 14 0x54c842d4a4a66431125a5062213eb51761753e9990b042ec5daa6d22a44f97689ab88f18e90a342827d3ba255a4a43ba241f49f13f574495729369848add5e828f23e0bbab94da3a264a2935b849ee2222e8d117a388f54892a5a8911e8d84a7c1a62ebb0e6ad608a6c9423493399410ee3fa34faad2b68f9473fa7c4953a47c53683213cb5d96f111f658b4c967e494496d2b59387f4345a69f4d2962a683110209cd6a0de7754c965a264548c124e3b9ed33250d74c8a90fa994f83f87b304ef470c3170b9b0c9d1acb90c0442582225e2264bb132d728e4a5822ee13653d91731c5fce6970892de225267978b5c112f16b93d15e894baee82262496d260a2498a22991473b92e2625322f1f60c253efd)
(packet 8 8 12 0x264c126a505964a6372111f5aa4e1762a53eb523f4190c444f89f909094f6820954c8ad51e127b1766bd06524844ca1222e84d1d0e9f2429ed0622fd22e426c66b8cb084da67b1b23f25b99170c18b91b84921023d3e5144cf64a8d9a89e86bdbd1b252622367b099496747d1713f23e7d44c946b8899294d8b8d747c9f98f2529b172ec4c4fc90d05ae1fca4d1d3e8788bc4264a62645368228e7f43b2c5065b112524a64e5cca7a1e5b1ba5896e241273da664a13e9907f4ca35973511a8dca64301))))
(br 85
(br 101
(packet 8 8 13 0xe6b50598998e83b9cc7f46c856ab92220939c9331d27e42a921e0ff3923d6a1cc7f1233fa5c95a1ef74cb04ab87f31c5be82f7878a993f5b2c23dd833d93c248b90f2b68222e39a244387b9b51ea58488ba7c426633909584985621fc3ba5447e2e9707758c3c1a5128bb5d72fd23e9c9251660be8f21d82b5938f528e25d47919fca39479189393ad65a2832d0b93084c91ef71731754d34b78b7c5e623d566264b960ce61e53ca7a342bc9732d349392792c342e6bb2916216a810609cd6a8d5c829e771e52ed718249ae5336190c0458a4627a4f69b2747c7ba3e6fa092712a31c773cc8c48d5e4c5233cb5e4a55c3f98f1f1ee27eb6162adb4c9e12f1)
(br 71
(packet 8 7 11 0x5ac0486a12f11522134706d568f75d89f54da484913a086d13e52c0d122bc9f54d5de3251274e56a14795a6a992a61212ba0ce42a5799692349c7aace72b580827e6b6913f5713ea926aab8adb4c243ded24b527abd05e3110f7a383dcda9f2b6d242456a96ae0d35d4343f96a8d8093121b391725aa126f21218c5696d4e43539b29a449d764c86d2ec34ab6127b1393496a4044c96b39aea129f256878849b64e4adee43e3f417ab0412b3f1134927c44843a26924a9a5e214ac124629443a264af1ae852b041126f89bc6824744aaec52a920c2a5ad9472b71f8885dda47ba8f4998a648f8a530869264a5aeb0612fd)
(br 61
(packet 8 8 12 0x42445877449f426a95e21234ec043ba1220425ce61bcbe797a923226812b6a6c84faf19cab48f8a3a267f4584a55aa5928639fc348ec368872d94c8f90e7784848e8e93a2c96cc42ee4e89d5c9392724e537b92744d65a3ce5ea1dd270e69907faea4e48c3ba3532b980b044fd2723e47e4e25b13aba7e821532d11f11327227034f92918ea927f49a3bc64a24b2d2aeadcf447e92ad2ae8fa4ef584c4418251de3259195d10e35d775b1113c5af478993f3de3efd)
(br 41
(packet 8 8 12 0x4bc7445e8245e3ef10af9c8b912b6f30939223094bac425c4bcb4848b5a09272d44bc844e92f574fbd6220e6a707353a9435d3e2c495997b7d5c84c7cee8923e0fa6f0fa9f23ed73ba5dfa99097242fd05292f6fa08b51ae2ce12fd4fc444bc05323f56213a6f03ca351211a89ab9dc588a58ba5c0ee7d4491f4b83ea0497aba7de2ad0b90e6f55392705a9cc5da264ef513245d1ab93b8a69bc7ad842e4eefd4b96f24e4048bc3ede4321e4ace62767213b0193a9d0e1722ec17c3c1fc9cd28b1ea970a0c9cd225693d0445d768d5c9dc9088d22efd3a82c64eb511b218084eaa48d1534187a1ed6116a52e44b846ae4eef1045a9c97a0834a9c3ba428914e814fbd6aec1)
(packet 7 8 10 0x40a4e3ab928e4ae1eb103ecadfa090d1e56fd8e8a759a640ff035983fc241fd1af152ab42c45c96d4e2748b3785ca26a73f849cd28b0939fa694591ab93b8a929e4e5530f0a990947878b193c050ec127a13eb109378ab4da3c43c8fead0c23f4de1094abf4d299528959fc56d8e5f127458fe28f130fe38bd6b2a711aad899235724ac9c94e4c9554fa040b25dd6cd28b7a9dd8357)))))
(br 120
(packet 8 7 12 0x1474e445d6c928ada8f219596f14744a7e27690a5a689712ea6c5cde08925844c0d167d2925247ea54f84bb5c44884896454ba44484de2584bcbc3699d16a549ab445d394f84a9069f04fa0d534d529091dc348ee8b0955f899a12674f96d0ec109ec9d4784892a7dae09f34d354a49d3924249e9a9e9f48f89eca490d268e14d3d6bc9455e7b09888b904bd3e273907d5793e47d27477e80db09459f45052512ed7908c759a445f93e4249a07a8b2126d49a955a7b0d71667b1096089c9f646874a927044bf4fb2307d578fed724e2ccde49e23094f84264e7735c1fc793e88b1167b5cd3526cb)
(packet 8 8 12 0x15a32daf39048ebb276095d9c821d8291476424e503291521232760848b0493952cb908b513e4bb04af12649c93d758224aaec9cf6919cc34aaa42b90fb88a72126fb09355e56122938ea5e520a556892ab4af919ec1ed5e19633cad4a9321e255299c8ee4e49795a1d8e08ba2ca737891438254ce8949ce44a895b2d4a539848ea8e14f3f14ea7cc52703093378772989314ce20ef390a62435f254ef1d3d931117b0890cc69f1d07724e633910e29c2aa2d272b33a5d72fd)))))))
(br 96
(br 124
(br 122
(br 103
(packet 7 7 10 0xa785dafe4a55c5fc9602ff25f0d043cf65651c50a5e7d28e97d350d16fa3cf627091722ec7fafc37a6d3a4b5134a87f8ff5dcb44ac5dd6e2289a754321125bc925b4a9a52d6917e29301a5d76222e4539f45da848f8483694d5aa7c96aee1b27)
(br 128
(packet 7 6 12 0x2235d17e9bcb46b8a15ca6f2109712ebba593790c6c4a8b4c3cb0c145860a959e88dce453d14a2cf52d20a4de7a852d4ba17650c9c2aaa139cdc1772d5f85dd5e42ff17e26d431b0a743843d27bcd5caed860a29c28aed2a8f36853176952d6d70a4a1576134f649e36b30be16d0e0be514aa3d3a9f0a7b3853acc2eca720a3e4e43c6d29e46d4e7d3c90f2b31b0a73e9e41b45b53a3d0eab)
(packet 8 7 13 0x5c8874790d10ed74b84b61a3cdae5d0921b5524bcf31530f308d7159969843e8c2a91890a874da9421e1a21c434ef394aa7cae892a1c309e70d11b899555061b5d5291b04396d1e556374d08b21e5b47a748d8414ef6f0ee9d42843a7552149badbd5d2373930897a2e4f0d4f92758421b6f23c93cbd0e0d712c8793dbc84c35e6a508f879130b709b08496de8524e7309145837c14b68fa284dc3c55e1e82c9e1a9f127878914e879868abc3c43cf32747aae7aa713a46d4241447a9d563fc11e69a6d1c5e61a49c8fa3c1421b0f3c90d58447d1e0b3d11e3fd67968b29461a424ff23c7fcb68e4248f0bb0d9ea54244ba1cc7722d7e08f14666614a88f2362564e7320a524a25fa454e9d4f91346c6ba7446d2e6bcb45490596c341af2124b2d7f8d74ed1ca9909b39ae2af2d86cf54abb)))
(br 126
(br 103
(packet 7 7 10 0x4341f68e0ee7d023ede7d2dd1d6b13176244fa1e6b11173baee1a122799f422ebb7fc941dc8c955770d4ea6c26d621ec86a6c4daee269511b0ba554ef173984a9dd2e10e596aa86c6de644c9a9294dc34868869de6a9d1331031786a5576b9)
(br 88
(packet 7 7 10 0xa54947faaa19c9ea1d6695077a593a7884dd1c29c9ba3d547b852964c278b2e4a5bca714e1e3554d9de327d22e9e87d07b9296a9b09f438586de492889f2451b8b88ca6cfa953b88b8775ac244d84cd0ef31199ea7cc25da95970d)
(packet 8 6 14 0x45966b90974354b4f14b250a54f89f7886b879a6e1aa54bccc1cd7227a734a8690d211e09ca65b4391b4ddbc276df3d1cd3e4f5564344d882cd572611055c882ae4cf2904b7991910e8b3084665e484966794a854aa722eb68730b29b9291786815cce2c9841ae614d9ed4245d250d74ad0e61658a51ae950a2282538bc34398f61255298536a14f848ae48792b929f445d3e87c3421335a492b48e4a4e90f4ad4aa155bdc275722554226a772128f08f7ba8429d429d5580d4cb0d14543419e6b257ba847fa748b8a1142998494710584cf53629c479dc3ba744790584cf522954f89b22ed713a22f61525aeb924a22e973de1a2532127a4cd3d37c5daecb0754a92b45dee1952912512cea94a9c24a4f8988d7b8259fd2a613891911b2364b929d52990a854abb)))
(br 134
(br 82
(packet 8 7 14 0x45c4152220a8ca9e8b2709b5d941539970921e2132f93855ef20bdaae8337de6cf2f8bcb43083cd0526a5c1f5366134855541aecbc0967a7911738c143c85714d16874282ba6c2ba9c4d85395cf271226136975e60ab90822cf2db2a842372d4b8105bca6c714b9be2ecb5d87d0a6a718e05f8b9c53e1f4196126143b2d62145b09741c57282a5a1e34925aabcf478d84a62e4a2966320f65d1e646a1d36854eccc2fee217ecb0875fa9c4ba4ebb848bf4bc25e9b38bcc4cc38a049997e45ab84196799a5cd797aee5b2906bc95364a4308bf5d9af253d89f26cb08438de9b1413d9f6bad710a514838baee5e21f09494494fb2f24a87c5d96f7)
(br 103
(packet 7 7 9 0xafc4c968aaff25e44c96a3576b90b10b687539ee17eb97991b163094f8bf0a15fae602b50ff05143a6cfa21c5dbfcaa9fe9ba2840aec204c29b5c8b907b43879a1d733504397cf6ff5091b1e64cc40c5d76b93fcee95)
(br 88
(packet 8 6 12 0x1374509ace60291046a0a774d91919408b052c827c6b9be0a5919576774883c4229950e9b2fc788bf26c4d9ecca7703db5d66853ea744892713ef75f842c24809f408a779384d1bc6542a454e0773dcfa614dad427a9f3fc4085396c2892ccb0943878cf4a73e8650ca410b2c9eeb1948843bdc3da3613e7b7f87b3fc3d9fe414dd147b94e0a27b3cd367d1352089ec9e3226ab55c519a28b9aab019ca447989a9052245c7b252f34d87b46c3dbfc8143c24ee2662fdee2ec7d09f9b86f8ba6cee3fcb1cd50f091ee45e1e10c21de27d99b5d9695)
(packet 8 8 13 0x3dc59936bb1067b899c5c1ee3ba6caa6105b40a73095d84f50a9b0bcc9e8a27a4f57693d14aace666911279ac254e9512a30911136617b882d75493fe02b525a14e854385a96c468952fe8a99bfc2d966d72a8abc14bf016cca8753ccc6b8f6f7348598f75f9a4538f67705b7b816ceea7998f42b8f704d1a8da2d69301939cc929132d90511b273baed229d1177b88b9dd7649c8798446d0e1b60a1722c25347c9def015a89b137052024053646d4e870fa24e915387b4dbdd3aab))))
(br 130
(packet 8 6 15 0x4dac44f89fac8ab48a74469334e8f70c77ba6c36847cf4cea742a942ed3a0bb6ba742943ede7459ea164f191ee2ec78ac47b92152b2d1a2965a1af4d2446b87bb5cde9f4e927136489274fa7632424213610465224d9350b45538f115925f17a2a44428f15988147c25769f12948859c9e8a0d792c8d45788cb09194bee12b10874790f2056245d76a59ea545392146429daf3d4e85da355622ebb4b45593635d7619c7f538d721ebb65cf43c6ba4644c88f99cf50a9d52ae49295707b2aee725ae84953efb28a3ee52859e843d1ab123c24e2ed226f5891724e1a51f614fa75ae15d4ec8423d1a22e8d4caad7301)
(packet 8 8 11 0xc29f7ba94484bf2429b7fc04588cf2c41ee5b4fa3d2a33d434d16624ebf167217f833ce64051e774aa34468ff43893cad017b845d964da56f75281d57e872364242dc4ceaa72ad9e0be2ba2c559dc4d90963826ccf477f93c2fd1a3dd361377ba6cca6114a2ac48c6d4e14e83a6a15627d0917f8b58b345d8c5ce228c9f727a393946427c50a1cb4bfe731399850c444793695c4dee284b1132bf050a1e42236575f962ff80a744f9173fc23e22286122545088499d16bf7fc9420d420535fd1dff190a10fb4c94d7e4785591746ce75516551ce7194892795ae59e4947f89bd56f25e64b110cf93c6c6787f2844d9de3613f57b3a547f9578dc840fb3995d3e2843990eff0c222d42b967afe032d)))))
(br 122
(br 103
(br 136
(packet 8 7 14 0x2b6485132727a284fa1d55b0924e48486c9d6a484abcac478b586c9c9392724f195ae26d655c4784799e8f231495fc9c2acba43413b4986ab4a134ad410e5bd1f3c9cdfa93a9c9392349c9089b7bdf55678a66ba3c428577210b4a3ca17b97f27929451432111356878a0e7b2b06da68f74dd5b2726e89c7e129f121136f12ab379590d554436722d6aa8b938972125ab1c0bb5955490d2d8ea78f82b53e5b24aa2925266b224aad3ea6c1e35d84ce5ee0b9aad149b852a6dee3c53795c267b2f)
(packet 8 9 12 0x1190f1bf88fad51e9f0895d92d47e0204acb6022557719a9bfc4366229f2d3f4819691ff759392f96de42050d9382fcdb6912b40933758194b7ed96322972f25e50c9e12257030a73c6fe44d1947a7c23e754f84c6cb218189f2ca31d432184bceb2a528e1559cab6662eca78953ec049d4c909136ad11f5c87f9f542997984657e46642a509b3dd1f23048717034ebcc4e89d5c9214cdfe7bb289b2ae7b52c59d578cafea649c4b8cf7f1222cf0d999195282da75328f0418b7034e85fc248f95786a9d0243481c6441a1b0952bcd3f35))
(br 121
(br 79
(packet 8 8 11 0x4da2c8da656749c1e63648414d371b6b8850a2a52368908352c261aa70430d71da6e360534a96f3fa6c1dace8b868950a752c3419e4293bfd764650f24259d0f8ccd48ca424e51986810375a7aaf0d98c153b331275d86b96d6a24e49ce6bba087b13216d3ad749e6624e73067b3a6c1bc67b3aed4f1f12d7f835eaf214e91b2464dd5d8dcf45a94ebf88893d742beab9de425746bd5c2e75d36d564e9d16a1535d3684ad74aec84a7cb5322ab2799bfe0b01)
(packet 7 7 13 0x3f6024eae44eaec5c8d74ec140975d8a4bf49e92e5753c6cfa48443d7e571762662073d28c85192bdf53a0d73da760b6512199a3f2f27a4b8bf27ab95d93d53d048da1226c4b90d5fccc8690d5f9598fa9c13e3e43d69acaee421724152e2e454a6d0f3307f7f837a3f214246586f12790bfca7330652989e15929ccd2a3fd7f654baecf625c869598cccc9088490d82c84acc666646c8da1b099ea9e5ea5))
(br 127
(packet 7 7 11 0xec9d93847d052e04ca2683272228c84b9f5127729c7c27e428896f1e2484fe1967f3bd1c13a99494f62c32511e65d753f2782c0492956465360d74bc842e49b9089f98c166624297296908a0d2d213db5c505218985765b13165b490d5cc852e21a53938a0c85af332628ca224e85fc66ca0de42afc45b2c899492227ec664a26d16674fd1d76a5)
(packet 8 8 11 0x262854ca7c49cf613a36d654e2b49f13ea7a3aec9392113a56c9d2e28327089a2d644fdbd4e25c2a64e4b9bcf6514b1c24a2c3c14e9a14d77270de9721e27c1a41a4766d29e164ea747c7c4ba3e2134d15b2506d4fcf51e21e8923e4ad1f47ab429d769d24627b2b27292ab51e2ec2c9454955a8f8f896b20ea4d9b44c9369d54bdc7b849cf6974596a0b68f5388709d34c95e213e7f23f2716a1e4fe87121ac9652ca533496af712723d3e21e93ad65314556a3cd2a73687b96c4e61e246ba5d07f4d89b3b94e6d0f73fad45382cd3e413984b87f3b964b3242a734a753301))))
(br 126
(br 103
(br 136
(packet 7 6 11 0x16c43a7c0cb552ee5e465629b1552ee5eb912220cfa232badbe8e0b140cf439a261220572b504fd261a106b1163478c861039cf53e65079799f458949869a5361ee4f62e9b5ca943aaaa1d4398973ad15f62945a8b59ec24308612925389b1199ea0df63f529e53e5549f2aa14e7313d84a0d6a8128a25b4516b49849d4bf90d2133db1a965e0f23687d3ad148b95584cd4164f226c838ca9562ad)
(br 148
(packet 8 7 12 0x26a1772558a6c8f91eb90f721277808970f1809dd624343bac57646c405f71f11b424e65da0623e65434ef355ca345d90914e799a84521a43613350ef254683b8809dd368d24a11b2586bfd62ad0a705d249eeb13b8ad28a8d091459760a2774dac5fe0f7a9ccc47cee99086a3df63ec8f88b869dd368d5ca5423357c59477d853c34fb1881065b2129c43536710795390d4596909690a5d3647d76b90b0c25f62063e3dc4b6af2125af386ab4d2a5)
(br 154
(packet 7 7 10 0x12123690d5c8344c909fe2b58e44e8e3f1314256208a892c4808c745e3e8d4d89ea269088f54d6a990bb4e9562671f4da35721378fc8489c255a5b15f90890d3e6229c9f13d4dab61212179ae4a9ad4a989b4fa55322d41ce025da6c808448893e93e12ad26245e7a4cd178f8f34e879a6c99c86caa9ae51a263132d2ff1254355a2aa43444cf49e7d8bc256277)
(packet 8 7 10 0x40436a02b913e5ca74752d48f89b2e4fb908c73fc8f976b98c84da7cff98a549892a12b219e89f1e6a78c84fbceb21e69b1769d165a4c3490a6213b2179ae43cd363cd3a13c4ea6e4a48459642f35c8969d44bc855b5934a9440521b492507d92a6ca58c8a52022ee4a52a6e124642367d40c248688ca2cfaa505dc64fa52a548fa3246420c818c9dd2a4354a9ba694723709063a2cfaa52420ee55081469f612079b0c854aad1061195dc5cee9508d46e4a0daad0f27d247251314ca54ee0c3251219283c9f662a534a6eb2b1))))
(br 121
(br 88
(packet 8 7 12 0x9d2362668707e4b9753a0c25b10e3b9f50295043a050151d2a044d9e429ba5c256529b7d85d96a9b16aa710e2ab3d5154e812628cb1cfa1dcc70fa4f56a8186c2422e324f8b0ca44b85b438fb3112e438b7a8e873089f25cef194a84baec848fa7b0fa8b5692947c94c34157828a3c0cb6674acc44aa1a8f881a1e8f194dbfcac853c7e522068110940a567a1a4389610ed1a104a329868266416126765a543c9f662236a7296fb14e2633da7c0c9b98e2674b43b2e32a5)
(packet 8 7 12 0x3b8773dccc4860afb4ba741bc4391b014dad41a52ebb10520b21465720df0597894cc48d8424e66794cbd2aa707da3e99ae49990ecb4b86f0829a66697266874d9111374710d4f6ba2373112d94c3465c666610daeca41bd5f99c7c5c92950a1b2fb3a5d76434b493c8d90d9487550886c8486a631f15a28452642b94370a24305242a133ca4d32f53a9414b574d8994a87320b0910d5296f6bc0c1cdf659d6f439192b48d90d30a94f31153852c64232cb52a5c4648cc343c9371b30a9c21aa584882c24658a656632a514e55cee9b4aaee6614ea510d35d4f5d1055d852d6505988a2c1633338f88483fa3f374ccd42d5ae206b543c46029f))
(br 127
(packet 8 7 12 0x12513e31c65c5e8e097889f4b099717568949dc8ca4265c5d3b1f0530d2ad4baec21d224f88f47c13c7d34a2c8f90530b2c43a324b51924a7194a6dae26d131724c65226e8e670d23ac5c19d3626d424652a9f02ecc48fc5d7247d5a22c45a6d42970b95248a44513464ea2e48c87b3ea2c464de9b4e84b9692e49f21b29314342e61a52d412374f27c8412120a2d97050fe4584cae4f69594b5d76a5119245562631923244c7d3e23244a7d7612e1fcfb1f59897207470e22067152a7c4583e9a4fe1f48d3390d089468d26f4baed362ec4c52e24331a395d0674dd563f0906db08c79898914baac5e3ea0c644d8675dca52a4848294186825cef3322238c7eab0928aaa8484ef653e955077b0aab178fc6451e4a5c566034914ef7186ca55ab1)
(packet 8 8 10 0x1ee6594e7111ab91762954e21e5da351235252b303ba255a08936d042667a9f5392349449647597ba3c4489f538f709f47a9ede176b9147988a590c94494e254c9ea3512494b787bd2f0a6d56c26b22b47715a9f13ecb8bc7c598994c44c53a63c652a23455a2463a5465ace1212a2b5560eebb4ec648ba8a2ed5a1b436a255709488568ad4bd9c789445692a6709997719a291f788b4d144f5121974b56aae13174d89b0fb5386165c64639239484f99ca3b1d96952321ee9f29cc77d863c6419cf7298fab54ab1))))
(br 130
(packet 8 8 15 0x26c6bae412d6b9ec12a97998fe5d5c92547d5abb0bb5c89ed144da7c5c8894fbdc4788b45ceebb0d249c3b9fe4a13e89598894d83b9fc9945d73014687704f965132506980acc45e029b4e89b1370929447e2e25a4dc267a8114a3dc4065a8b9fd730d56aac21d6610eb335e7a1af690899484cb5ed21bcb4a1c836d29431d670914a2f3292a947176b335eba8d0bb54a74ab851e4ab34383783faae674c955af3d4a83b843acd1a0870b277aec940b3aeda64a694ebfc0d27f91853eba11a9b07fa5b2f1f23928b4c95398bb5e021294ad143fd174a91f40c24d729aa55684dd14255362554aa906f6b837b5d362669b2c89ba2ce61ab1)
(packet 7 9 11 0xbba4a348f894c4d425f913255aea5047c30dbcf6b310a1e5173fa7caa23f490fe9d3e88fa7c638c73ea2d4a1dc524f2514ee490ce1f5ae4dcee6d094cdd963b9fd36b1172173354a817f4d99c5c26d622843497e50d362e28ab12fca188a7c7b8a117e2c4aacbd37118baed4b0d)))))
(br 92
(br 122
(br 103
(br 136
(packet 7 7 12 0xf7202fd1490851ed271d349393dd2111ef13aa74788fd8ea94554b325650c8490bc45565339978f725efd12250c847b86d116594e845a756797bc6ba9925e4beba10d2dd6e7225e795acbfc8c8fd2e420b3c7d3d97d75faa717e909391029108147926ad27a4b2721fa4548a2e5e4855d8ead452e7a788b3ca4899e55a26f4d4f5f22932b0b59cbf48f91f95cf494a3e29475aeab65f09)
(packet 8 8 12 0xb54048993346889a42997fcd41ee5a21b533c95511384cb53211353a142ce9989a3e9110d7b8a5dc6270946ca48685751e9189a431d12b84840e432b1214ea5b39948f148422c78a1606a58e84ccc225b139ca13292ba499092ca5d6730d94c855b2f0f15d899c866a2025291999a3c529a451efe99a364628f194248690da7a137129e424b325b0dab8ab9eebb4e6ca57e5f2111959a464863f0194921243651ef0120213219e42a704599d4ac759d3c44c5851e958ccce3afd08fa9d3923ab5808a796b194744063b2b81886d3c8ed84a591d4a8596ce8fb0c648e91d9191d8fc05fa4a52b23211e8d0bed9c5aa04a64f9ec9c59652466c32f8481dd942b4b2a36524f5f309206808156530946894c0d3a2bb018ea842ba16a994ad96031f2322bf5d979674de520f2a518e9348d378ec3642f3))
(br 85
(packet 8 9 14 0x2d488852a5d762ec5da55327b12e243010fe11e535da5d3217643521bcc456a8d24655cee24c90a652e4e5016592723f2188d04202bb3d8a08f75b0f77891980a468f44848a3c43642234ff0ba6f48ca4a0c052e2cc5a9335d09ea949094eb61019c8bac7e12814369a2428092129d6c4c8895a9e34d34d04538a72ced6112f712ebb08559a9ca612e990b3a691f84a9c1ef2747e9a91ad51e8d093a8ebb4590151d327b88893c841fc164fe854c8890feb35ac0493a5610a8f5284cc9d2ef765c14425215392780890c059621c96aed1d1214c8a70fe23d4e6d43c0636f9)
(br 82
(packet 8 8 10 0x48496a431d176cb2124745dc86671b1275f82a567212de49977099ec4488921141309fa851260fe674dc7d5a22248423ab99c88865c844450ab593a4c4584dc4d4247c486bb11a39fc23e99908f1484318f6990a645c449486f86bf6ae975dbfc88850c64476235d5a91f2b33311f23ec224c34a5ea750ca4538b523aa73cc45fa2c33329a9e9612233d2b65a4db2946894c3488cf5f2a708ccceaa14f0f88895252bf50aee122353d0973e67a9d081afeca40e7abb28e4266e28eabcad4e5da8456e2225eaba9e5212f59692aeab6670d0436cb5b9994753c7e42f3)
(packet 7 7 10 0x2352120a849058cccc23c6d849fa504a190ca43f40ce635dc854e21c97c244e9421ee3f214bd6c4d93a445215d83ba4cbf0bf2baecf604ece56a7ea3d1224443bf45da0250888d063f214bcfc7e84dc843f51e898086315cbf2421059cc052199a5d3a06f2e9cc4848d4b921142fd3992c9b53c8c17ebb23b01ae85d88f53cf6122033713b3d16a2ecb2abb0136a8642f9))))
(br 130
(br 88
(packet 8 8 13 0xca9347c3d93a8fd54ad92a23a937ccf424501097a6c5cde49c4cd013bc85fe08d90a5c292ff90a4e7b49851e934d07da4cce4647c8f9ec2fc97429bc4294923f213dbfc4f64e0f78686190a94fe2425f6b93d47c2151622c9e0b27b239331dd6d2e9397ab49ea2e45c468ab8b94c59a2c19cfe489f69215b49cbc8fc5e1a224224cf1f1218fdb448ebb3d17659a75324fca2a9b0928b1723e47e2f0d2825354747e2f215681f6434914791cf46b95a0ad48b5cfb1f3dc44b0853e56f9aa89799917485618f95d16648d2b6125657647699ebf424e1a24e0533ca36427747c3fa42d72421479587f1de428d3ed3512404a3c9c31d331f5991d109498d790cadf231c7f101b386fa3a2c406974f2724dcce46cb)
(packet 8 8 12 0x242a0b5cad94190ab4f71f0d78f8506431f568599fd1f889212929d0319a4ce2bb1f6ba25fabb024e3b317b88b8d749aedfaf9056a5d9622efd1aecb44949089348893d8485af5b242a39ed5a0f64b94c4ba3c4788b94d123d9dd1b1101beaf2b6b81ecef470a62253d6ba66ba2262efd5d92122f0d04ba66424843b90e7f0919e4ff4d0fe9946b2e0223447a5c11f0da088f12321b174494d1b1123e3f8d7a091f0c699469210df577c893a1c2563e6f4bb2deeab))
(br 126
(br 103
(packet 8 8 12 0x8bac4475366520246d0e113610358ec06424851b2671f9e88fce4339348dcf4a78778bc04404ee1dc8fcf4ce4558cd488a3a2c4438ee1fc3bd5d473d8fb47a444c84ba65172e88f9ed62bb9aa7480a224450e4067a0da1f3558ea6e5e1014b94c559339e9dc4389ca24ceb358a14176772e84599e462375306721b175d833c5e028d23646c4599e460ce852aa8fa1a778bac66a46c176ab1707713a538d90d8baedf227498931133019ac84465661bc4ddf6534b88b14ca788b8baccce47ceeb18ea5451e42486ca1f562069a7c8490d9422d66b13384c4a6970fa4c4a65999c8f919434a659c5d76a5)
(packet 7 7 11 0x45c4c5174aaec26698b5e3e4c521243351269a84d6625d4ba7434899a4c98a43356ba2499d9576a514a4853d24333b288bc7c8fd5491867166975dcf66ab111e264950536b88bb5c1ecc2a10be4da4e66a55d8586275d53c554aa94d771710a2cd2e2547d2ccce55d211febba789a956bb3d2324f51986897216aa554aac663a29450aaa6709b50a5c5562e775dccd62f9))
(packet 7 12 10 0xf71134ba2f1b03a9ed624ddef1126618f3181836d86124263623e991453dcea2c6ab0908f6388e484bf399eefb88b3c0918da147b8bb21666cb5889b2ec35d1f115293320255cabc251713d258ee8bcce3a8510a5d87ba42fb45cea0f73abecbb52c459f0d))))
(packet 0 2 0 0x0)))))))
end OMA.W315FirstRed
open OMA.W315FirstRed
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro r h108 hp hmid ex0 ex1 ex2 ex3 h3 h15
  refine closed_to 119 (by decide) [105, 157] [106, 104] (by decide) (r_init := rr) (b_init := bb) ?_ ?_ closedNew r h108 hp hmid ?_ ?_ h3 h15
  · dsimp only [Bit]; decide +kernel
  · dsimp only [Bit]; decide +kernel
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl
    · exact ex2
    · exact ex3
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl
    · exact ex0
    · exact ex1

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

def rr : Nat := 0x2000000000000000080000000800200000000000000000000000000
def bb : Nat := 0x20000000007ff500000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem closedNew : ClosedState 218 (rr,bb) :=
(br 120
(br 100
(br 83
(br 73
(packet 8 7 13 0x1ad4af50cf2251a07345d254ab92b6295f68db141ea31e1b334d863d3412e7eb4cf65623419af5469b449652a52562c87aa7acf22516b908b1b5221293c9f26d52b15fa7120e31c18e6f3cb0c84a3a21305889cc11a792786d2541c652a5399ac398871cd725b958398f521cd6c58d889294b97da3c26d2a47495c947a9b439936b952873112fb2e59a99256949124f4828576b91d47cac8ebecda0b64349ec303b3a9cc9090d4dc1d5215c45c56e4f050b888d6cce8923a958ad99e0a40d0d25639bf49ea54583a99a730ae51488cf43aca4e64b06d1cc960766d93c6c20b5b9987395a2d2ead)
(br 122
(br 103
(packet 7 6 9 0x890d68f23423cb65340a6cb3513275359b4368234ce4789ed661b237ea2c2442968f918b1a943aa46226d358359b488bf516c509f9886d19d2a4cc6d528fd08b369f4258fb2b889330fd358fdad99c4c60f5913d4d60e02dcceb74986945889f646c1)
(packet 8 7 12 0x8d8c10f24899d362541cd1e44ab4b61b421aa56088b26d5a2b48d0fa3fa6c2b61a49e268b1fc8e9a0b66d2242259ac14c89cab42966649d3356d6c296665153d27a9cccd829b05b1ceb651447d835d3f8a99fd3d11e5496c5163e3067a4babcae0a9f09ec351136835a942a47535c1c54a3d8a1b5114aca690d9c882a1b5307d2d83ea1b533fa6e47332b244c54c3454c152a3026d2a44592b1991b22686d3537233ecf582870ea31ce2212a92261f49248cea6d4c92521b111314c89939886ccd1f23a5816c5493c7fbdc8c1f6268e87d59c33c1c278ff0d91ccc5291a40953294d85351b5b07536899548a4a633f132478fcfb3d04491ec7568da1b4af86d56b1c76ac86d54ca656c3))
(br 129
(packet 8 6 12 0x48c9499e89a2428f4f67ae430ccf32a0ec52523de1a08723572cf08d67852ca4cf9284f99e6541d8a6720e0da9141d8a26e3e7d7e9c413a1bd9b05988a51167db344d898d2e0b1f22612acd98ca64a334a52a488bdc67c7e1ac111f9a8878288723acfaa844c1417630d2b2dc151206744a7c4aca536cd988fb29689812acd60a7d371f29a416625363a89ca64a9904d895bde3b4d0e60e74706f4b459534dc153e113290812249afb1ee113259496c234ce9ca6d86ad)
(packet 8 8 14 0x264a4ab455d124e496a9cc44aeee4adae4cc98c94448a2c16f6cd4db044784354a66b062e292fd125b0a62c182886c8c48e3a991120fecd2573560c5c19a89898d79588919460a542c34560ab537052da7c18a82cad0621a6b0999592ec628a8d0cd849fa9913a8484f89e5b66b0536cf28a0eb1310eb99e80ca8f3ecf61a494679830d0a902dd5e7a7d4794908b82cf5fa41424455e0a7d9ea3e1b1319e4cc753a27467c7422626fd1274e8998ec94a491fa2a0e33cc34789b11fa4995830d528912953d11a3f86b1b52213e36a4495a95fa7105393909358cf093a2e47054f88d14a36c158609a36aa50e8f6281e54a15c60cf53725089c14fa1f42b9b43c8a4c14fa6152a2c45d056b8c14d96c2265b3e93d1299fbeece15782cf4576122968b2992b0d5b11))))
(br 86
(br 73
(packet 8 7 13 0x49c23a2445a9488823b3f94b0e0a5f136445f6670ad8d7af99b29959f620e41e67054da3c7d9334260e19c8b91f19d2aa522211f294ce13074d856c1fa4afba69ec7b87bbecce3dc9591d16a5619fc829051ee4ae0a8fa68610369f506b1161116b1a290d21ab1a69443edeebd1f65ec441f70d7ba3f170f7998a499eb635ca6bde570552a7c459072ca4359a0fb0523d6c14b05ada2c8683ec9e0acb99819b3d1d9964b22e5f0cd36c9e36106750cd9ea3e6d01f63aa522ccd368f5334eb771458e881ca6aa22f778f97c166aa629cc8885a4db0982b5e5697)
(br 79
(packet 8 7 12 0x12524b1124a12c5b7aa64334b71727a336c25de920b717a2c144159a22e6f6b8669549694d0f705a49f50a22d96415130b6494f6d711760a46cd8fa7447e1a3f452c36ca43465ccc5292f1f8e865c345559681c769a4cd1f1258fa941ecada6e3e6704722d4a4b8976be1447c7b5281eccf49429474cc3724a17cdad7659f60a04d96ea71f8bac44cd2e1258f976220f552c347ac4c484baffa68970a5848e213da2c44fa5d5e91f8b9471fc8f92c8483f17eb67b109a3909818adccc7f7aa2c8484cd2e7daab2e0ac513d47e0a4762e22f09117bcc159a20acd425172d9270cd42696531ae434a4c159a2fd6cf611162c351d0bd5863a497d92356c9ea9285095d35052fc0c5163a4c94b8b8a4d2c84d6e0b11246584a4d6e0a48d2b0be17d4b5ba6bd516f7)
(packet 8 8 13 0x5248f0aaa15169705d3a8164ff2510232ed72958a6c47811f3342a2d2e0978f934609534b84bc7e0641d96b14d85e9fd3303ea74a9aee7f60c7c26d7a4e4bd8fa5e2e6f14b888d70fa6b94dee109ad92356daef747832e670723ed72928f85661b071052c99cfeb14d8530998e85ca64429f60a9d0a7933adc265242499b2e0a0fa46d5b849cc8fc4d7ac507d4150acd062c9d962c4c52b8446b635c79659b5ee8b10a21442ac6524252327a91c4ca7a7a7f2260d47f848fd3ed6d8a484991578d8aed5eb7098f90920d237b885083a78f5ad8c5ab9138fa94659f4309629b999d52e7b067999337b820b5b6ba1af763882bdd1712d20af70f77acceb6415179591c1ef4b88844696f77aa0cfe1fc165173fa06b14d83aa1488909a38998fef53d8414c2f520b1145b151ec3)))
(br 92
(br 77
(packet 8 7 14 0xf514b1122223e0e99088c1cae46d2e63c244687547a9e44491c1d3212f1b8487ea1df7650ce1ed260fe95658952270725d7608faec8c8883a90abd8dc2484842c450e48e0e9967cf44c889d5c7cc5dfa25a5e848d7b2d83d843e4b241c9d5ecf44b55b82a3625a4e60a9d89d251e524b1a9e2f4604acdee7a5983c8c5260b1320e113516d6fda4c5ece1331d1f255dff1b0974e9771309789c5eaa7d94f1265e9ea7122e14b496788d13abd3dbf433d7a524a291d4eaf4a2555673f65a475268f09d4b90983b2e1b3310a3f8cf5e87ea4c0f6954c95b5e9fc4484ca54bd3d8416ce66a666357339451133106e2444f2bb3e2e17acf0f60cf2ba147b5e9845e93382a2e6f4b90910520b314990967a658f1f)
(br 78
(packet 8 7 13 0x2640ca4f7ea141ad327f05f4287b3681ec99828854cdfa6545a1c4caec4cc1fe222b9ae6512799c1cf63f482cc43f4612f8d73d8610c2476799493c1d0a20b070de41482a2d0e654ca4c14c29a2c4d61a22e0b334392b26649b2c4cc8b81650f79998cca66b1122274929f2d4cca68b428cf10b3d11329a2c35817b79a7bf49388ba7a1acb2987d83cccf6196731fa6d06d1bd16891ee44e6620b33b387ea1d16415126b4ca5c14b118e91127af7828919ec529ff110a57f865cf48ecae0a99ae88ecac7ea1a897d9132220d30545b15864743a94d273056591f22dfa0de3d84588d0a9729cf4868cb628ff45a2456c933dc1e668f)
(packet 8 7 15 0x86b2cfebb11a234d645888b14953d814cd6112fd4599c45c5d0a97044b14d620a415f249658950ca62d3435865c9e67053d94d2233d3349e9177cbf42251632d2b0542a4c1ac678cf30cd63db1d1e33c7bcac17b33a791e45c0da8f5eb140ceb6cf2988706d08730884984da494cb3c424dac57a9ac20f33829050fd3c8a0985f2135adc24b49f33324af58a7b4b88ea64338791d8853f4d641c5f0fd1e5ea6b4baf424f333d82c68e8f8ec30e226b95b1d261ac14e3a990573886b1f5323da5c828968538e9fd32955d886c149690e82d1c4d63a850c36280cceac767a3c368651b4369863a99007d34d3cc21a51267435764448bd3d0d22286bd59e0d7a4c148722e53e42515498899c7aa228f62bf516a5)))
(br 88
(packet 8 7 12 0xa530488a6633cfd2f2c18fa6c7f9338eb2c7e91b1fa49a6d9a0f211f3c916fd5290304f99d831f66a6e4a8911b3dd4a294828894fc7d8247cf92070713a28b258f99f1103ecf622212cf1af050fea9c5e3ec14d826c9f8e88e9233ea7c9b6ba75970d0659229d1f31d026e131f60884a1c2149384b5c083699284e906727d65cf60a40c89a1235c37a2e9b2d89b282a91f606c10914d90926cfe1af054f842536212f949ccc7c92791cf50ecb86a542269724cd6207134589711283c0c43854c344f4fa3f4f92f1103fb0e222b72782a4cf64249324b4d061de6122368486130e226d4884fc243686567c441b4cf888fcfb3d0ff3680f7573ea7c4fbfdf2fd4283e50f0901f37a4ed706bbe6aa42491c154d1ba7d96c5)
(br 84
(br 98
(packet 8 7 13 0x1ac4fd86871262133d2123790949d6cd6970cf0fe4e2f61242427c973e83ea7c9784af67a2260fb3d84a7cca28a9ec25ea21c939132670920a9e927ad9f57a97839ec1166b848918959ae0e87618439f47a867a1eaa21e27114fa147c835c8b10536c24e2931074ce1249d2314d93ccdea7b4b8570975e9f44cc6e3d52f054fb2c8692b21a41dfe2273d3e9b43786f2f91691a09132272b21a7f92b89d1448d13c189a869053ea464a32c88af42f6267b11b11388d14662830d5141975795cf5f26d17633d160e292cc435b3c3646cf69184892c246b8cb93c3486a5b0711641c435974d93bd4658f5a68cf0debd49522197253e91b43cf6668f)
(packet 8 6 13 0x33c8fa945d8994ec144980ccd635e664d19e4e9f5361f43ec7d29096cce0e439969d82c9411e3a995ee0cac14e883aec21df61d61228a82cf4753eb3c5d87d05d3eb046391d9988fb28ea7167a943e887087899258eccd1e1af3f0df5723e06ea5a78970fa8789ccd829d4d85d9097baf425e3a6ba75970d116425113592724f3323d962128f24e1ce1299b2c2657a52899a64c394a6d26f50cb3d52e5941366f21e63054e90d23e9b6780eb258284cd367d86b3c41e4a253073790323a26e63054ca4d8e24c9b0a71d0839ec9382a3d7695))
(br 82
(br 98
(packet 8 6 11 0x9729e889ea8b2e9044197a1e45ed3cca46d117ad241753e890931d8c335893109499fd7612ebb0fb3f8975da7c0ba3b4f89f5daf5fa710d78681fe0b11459290952986b4b9d434a2622689889134460f055d85321307061438fb2c30988a7c2266f3587ac262214c84a7e06f4f44e666b2667d83a5d7a7b1097a85d1270995849c24d60a6910ea973d89304149cea7b12659d29889ac7a81feb70588a2d868f)
(packet 8 7 12 0x7d1117a93512e7d86bdc24d161ea3d5129394891a22f51830d7bb0c6b885112c794886ccc22f491f64a44488d24a4acb357a9231171a4c29f222293337aa2e1acf6091125c113059284c4cf1f8ba7d7608e9fce23053a22e84b048bc443f87f60933424f6618f8c1184185827d2ca1f4fe5651d309c59f0d1293f87f07fa5c243e897247073fccd9ef55ea6c3ed9e4d53104db3e1a7511738ca60e06b67cc426d2633cfe1fdeb294c92519f0d21a434fe7b29e40e3a23b219894f2c2a3a2f1d2067f8ffa3a2e2f60f313fa657640c98c3420a7b98961504eaf503fa6e4a4156598845cb5253a831e064157b3194b3c3d9316787d13e6d8183d89a7f0f70d5eaed8295))
(packet 8 8 13 0x99a743f8849fc1fe12cd45c2641967a7d3fa1d9e9b10d3dcfe32d2610d669ec99c5c8e89198bed3a95226216123d5fa1763627b091f3113f5f64444452210d0e244889f52f130910abc4cfa2f27d48cf623090faf53d8f525a3e6121f229bfcfe0491bc252e7d0a69112e4cc7f3d9330dc389fca68765b141ee0e21a574c536226c5096c4d862464a25b2517b1399c1c7d8fb66bdd1e0d27b0c53ebfc608f6cd06905799a3d9e4cc2260ac137a6d2e04167b093ea5c6084c64acd4484358244866cc4cf1f8ba6c6591e32ca64c40ff2996d32cd22f0d4487d2268f04caf5fe4751382d5c8e84ace68f84bdc20a7d65a5e7a951ee25ca61f44e9125d7e913105222bd7fa261052997aff44eae673dd1e1229765b153ebb)))))))
(br 94
(br 124
(br 98
(packet 8 6 13 0x106a90fb378973da8c519473d96215ce29f13e959477da1c4568e23ca3a1c4465655d473da0c0fe379c47610cf69f06f3daee26282a5a8d0d3f662a50cb8a89ec566628b117dbfc25c9f6589ca8d1514a9cc3428ca922658ce4fb3d2293928e51657150ff2a62209395aa4e73d9b84c545574f622241a8df7471113da3646d1165ce48a9699e84f8a149b2cfe2b249b2e8b2b43c248483f843c24e69327a6583f4d6871fa7333a5e56b9)
(br 92
(br 72
(packet 7 7 10 0x8ea93051458e90d0b69b466aa5248c8938ed568e2665192b4ba15110fa246372463b82a667ab11fa4793d2630522f452628b87da1e33552e95511f474f6223ec5b0be3b033d1df6732aa465f64749b3c9e94550945028d0b1d84a233dbc8b4d14499415150aa5d8e1af7)
(packet 8 6 13 0x51449d5455622a3b3caa8436d21fb55bca5e9e16355b0ccc86bdca2a6e5a425e9f13aac544789351897226a33d899a5c99bdd373d10e28f1d67845cb1a2c14a2c75ee5047bc267a51424e8a2667b7929e33c4b9367f28a938bd562b2b14753c6167b33ad933169aac563653df62133d1264f50e25e9ecf08bc151dbcbdc266c22644ccf6f22c6fd06b43d3eab159599c9e93d51416143d16f245eaa7f8a8a346465a124cd558c90928afb88cb44ad3d849331427f53d9624c7b19687087659fd4715a38672f27dc44639eecb2aa5e4fb888c713d99bdd9693212464da5288a9f73714d84bdd36266fb4ea3c0df851b87f588cb8a85667a466c3337ba8e3a75))
(br 80
(packet 8 8 14 0x9c87fd1e331d1f645d227e8f786dd42264b4b18ea668e08dbfd331d9490d25aff08ba6d267fc76675507d8e841d093d9f64753607f83a444246e9b5dccc32e1a43612f73a826e1b0921a7d58851a4d09292fb94d1426632aa898873aaa663a0631d262617e8a3c743ec35ee464949064cd133d92d434fe4521a1371d4c53226e2e0912b9853e715da9426d8265817537095d824c3fa7ed29b02ba6d3214a998bcac0573fa6d32ff0c13e8638febf4cc4eaa10628ceac10bb8989312ebb7fa663315)
(br 74
(packet 8 7 12 0x99d648acb40c199bec8eb3cea1f6ff14f99c76522669113f4ccb71d5883eccc28d32ff8ad54184ce1f69323b47679050bb22ea3abd545d849d1d474594cc47d87b27c4f9bc4d976a57b884cb48ea830520e0bb60de69e29458a4ec34512624c18582a55d91747563559981373384933aaa7c29460a6e12bb8ac347d8930f62fd96911264252e1fc3d8998dcdf8f83a6c4992b3ef1e24cff65a1d622ec3edfe3fd0eb10fb8987b9bd9a1f6550412d9be12c10855884cdfe675d87310e48e5a3fd13ab94c438f7ad887aaa6cfe994f8fb33c99196499277b99e7d09d1bd063dccf4ca6c93907998476726f48dee67a45473d)
(packet 8 8 13 0x13d20a9ea6c41847498bb07d995772d475364c499c743e8fb8e899cf416cfa45e3a754db3c669520c199aa49911e4ce2e714daec24d9a2671d4d899a3a9b3eac6aa49c1775552a645a435a275d4c849bfd367d8ac6412f3d9989f058cfa8799ac59a3dc39d145dc56120b1aabec52c659f53f155f84ba461139fd5427d525dd15f73d07f8b87f84bdc506c62d7398982d7697bcf63a58d6702bc5cb6524e36b23b23a285496b589bc31e3a93aa82513e117c69fd76c152ccc5ceaa304bb84c55370d)))))
(br 139
(br 138
(packet 7 6 10 0x1075545c852ab6130d056c35618490761883d54534b3b06130d4daec2fd862b43dd3f0d03fd653761d553627c3fb0d774b11daaa62109a08aaa4eb2ad0ad84aee1b1b0fdae883d669a5658fa29350c57bd346298224d1f56d16c229ec3049a85fb1d1fa1438f618fd5cd16aa5142a707a2e06632b)
(br 148
(packet 6 7 8 0xab8a5a7bf44adfaad2562a74d8ec645da3b3125a29a7509ba592a1274ba4d5b2d7dd54a58a58ad28e9efbaa85287fa7cadfac5)
(packet 8 7 12 0xbb135608a54d6320e6ad1765acfec186a6c54e5a53e8a04da7e96c312f4f10dbc949c6d1576514a6c642a66f4bd3e3afb23a62825ccd183099c8ada2c14a2c76f32b039d4c3998a9f1fa2e4e69304e533634b9ae562a71d44d4b1534b9133153e2567349d15f6107530936793e2221c54a9f508c1569cd135d854d76cd1fac687f58a7ca29639587ed6696cf03f68a67a4e560ce277719a4743068b05bc93b314dc7c8d8c35d89a93551c644090b0d21a476324750a9d2b214b538e9c53646c44c33b0d06bb105aa89aa86924d632226a2ce4a0c261a9b609352721634556c1459e6b1909ba4867a6c0e2bb4db0493a828e986f226a9b49c51c753b0db481371d519830d11d04daa54a3f0b156936c186d5421b09a9d269a096d86c6526725aeaa9b0434e27f4d92661aee0f33)))
(br 127
(br 93
(packet 8 7 12 0x3141da84629095094944d5a7f0ad999f64651d4c4c1232444fb15b58569f5268f098a952a305421f4c10baa4a955a2842652a534f94b2d64658699c54186fd3ee3230c619cd5ac147894de5491869f15b8f89aa3e32c1119618a6a3a9aa853331ab99c22b6b8484e69b7b4fc4e6f6378996106b61d6cb0aaa5851a9ec56662134705e4c6a14ca131544cc196116550da4a7cf62b333fc1c133579e8ad2b71f9987d2b44b6121fc83308c13ea841e58a4a499212379e55a13684ccd4219a6860a7c48b14319291331d094cb583493282d3558acce0e304534da998ca845085d4c836a850617c17d260b25d319fc478a62f9bd223142f8934ccf4faad22850ccc314de8f2653a97)
(br 125
(packet 7 5 10 0x5352ec50ad4b8b3a965223335266bf12225e3e99cb53a0b4a7f194bcd56223f491464ccad1231b4bca42e54a25aa2ca4b94bc458b5527e30f1f08891196ae4ea9d0a69d546c55288c93f2d60d1c28e6726e19cada868f2924e465729d528a69321436999a743e92d4cd72266a6a65422a63acf54d2b73756a4d2f1d)
(br 101
(packet 6 7 8 0x11d08727d5b91b143f8ad162a9b4c543d48fb353a41c21c8fa7e7b235883589f23b793fd3c14bbc9fe9ea18aa6446582838a9c9c4dd1f4fd2e2b09)
(packet 8 7 12 0x4558e12250c1c62863e0f335099d1e24c1f5427503fa654224cce3f48f3ac74265ea914b8f517c4544ccceaa1d68e8707a8f552b14ce8f08fcc50714a2fa0eaa4cc91c7e720c533b0c8f8678c909839d68ea3a59acb589f23a6b5290e1ac6297329b5b49c264e4f54f2929ed6c508a14992962d34a7831d5e66f513224dea424126a17ae1e720faf52c22666253c9cac3337aa863a6b4bc6c3d70a102ad6186f4457230c438fa9f0ae4fa85320de9707561b1e3a14297272870b99c841eab2920f393a9bc5fa72c34e91523223e7f48c4a697159b99c33923266378994cc7f553fc1c848de970a19993d3e91517250a645f84a5431583cceaa875893118f1f21243c6c8f98e83ccd269b))))
(br 130
(br 102
(packet 7 6 10 0x33c4dc7c4c99e12967a6d2220e8f1272933e72424991969d4fbd422755a482c64f331ee44e669b9cc34266462fcde33e560997ba6c07d51d1cf624e5647c8fa6536b13389319e5b19e44d0d589ec3d8f73f87b4c90712f1f246f737a6d22b9)
(br 47
(packet 8 7 12 0x7b20e93d2cb584bc4eb68fac4b1a56f712ebb23e95a4c5d96b89d9c48d962563fda62a1274fac49cb16b6115a5a8d9e28dee47c5dc4c4c67a1eeadd8e9647e57a9a09f45142b5733db191320e52e4f29aa91349c939c9451733d2274927a32e4e89ce4fa44d2724e2ef0f6b1ea27e4ecb24e032e2a9356ae6d36309f0b94ba4d9654c616b7279196b89ce6cf3312b8884a6f76743844e664ceb65ee727b10d9995b9c95a9b08fad833d159e1648a99d272b062a751ebb8391d24626e3ab90f65dab44f68a14aad8ec340f5ada8cf65db15eec3)
(br 179
(packet 7 6 13 0x2e46786f0c561a94e224dea9109711399d550612eb130c1fe0e935693e172b10b1ae4de4992358d9e9110e9f09f23e2d9bd620cf0749ab49213e49ab4669b09b12e9356927021d3af599c8d3ecb1638484dc7e0630e26bb)
(br 36
(br 190
(packet 8 8 13 0x9c9239eb3c52e922727b89b149ec547a9722b418a7b48c4c56bd4556929cae48a18a56a944dbd42c493a4d5ab9bc9451733d29e44eab4927a32e4e89ce4fb3322644cfa0b713568166673d0aace563132724e67a456ab4f5c92b2566b266937aa649485562b2b2aa915c8bb1632356844e936507b48ac61a4ccadc9c444e22ec7b22a445560e1ee4e8f62b0c2c2a367a56132264cf2b19e256cf8fa45722949ede4524bb52c7d5a2567d1462b5ea791694b92ba48ad13d519ac7b7aa458b09)
(packet 8 8 10 0x4ac95bdc4aed249c95d5c8ed4ef33d226474a5ca6ca44e73551727a8f52d2873385cda4569155cac6aa5545a49b3dbdc5aed2246a3bcb3c2454628f131226b3db14fb4f083ce6f24e43db1433c4dbde730da7883c4c89c54a5907a9ca6aa0a2ce6cb2317713a4b0c9ca56146cf273650a367d15ea18289d94b598a2b4c595da45d8c14d8bb898b1d4c15a975fd5e57799e895ae43db151f2ea2f297adc4e9309))
(packet 7 7 12 0x25c49a14438456aa6b4ba74678973dcde07d2db3c2664618b09889ad0e2e44f6131149aa410a23e2ab918ec508f678fe1869318ef513248ca68735a96566713a8487d13693274848424b3113e865c9ce2c55484eb2cf21ee9b0e29d4ca7c1ccf61b4814d8c328a44652f523f0949825e267d30c25cf30962ab44d80fb3d99a5e263dc47c1d861142dbde12bb)))))
(br 136
(br 97
(br 80
(packet 8 6 14 0x4fc9c95c1c8ea6a28dea670ce51823a4d7e4f883a449aae452e5b0947b14aba4e4d6aa425397a8634b49cbd6f204798c7b8ecd43d8b6f54e827d4a27ef2675d8176ab452aa4ad0723a7335588cf0cf33bec83aec518675f90e2447aae443831b3e9709479ac7a84891d7e0e69112249478832450e7b62d1c3d84faec33e3afb0614fd6cbe16b7da4cc710748a1cd61942ec9e33b1aadcd430a949f833ce696f54dbdc46483ab6a5d565a51418f2b9c8cfa5d55eb2904fd2e6e1ac23e0e2eccf6910efd05551e7319d2658b1e5715)
(packet 8 7 13 0x31d1e1371522a63aa50e18e6b0d69333cac0fb5b678f74d87d62a7c8384d9fdee3ed8aad04da7dee23e0ebb29258a2a5247f27d8a31515297475f9492320cf397ade41fdef0d22b554d89aac49c8b14dbdc7aca47ac545485fa454612b67a44a49c53ec5be924588bf1fc1458a8f488278ce19cf4554f59cca53628a33d0f5510ebda7f477dd9c1468f4988f6792b20c4ad26ad3f89cb145ad459ea2aad9fc94a2a9327a1eb5b95d5cce27c9f8fe44ed73902ca6cff2b0f5958c59cca40671fd36f595c550e05667b159588f5ddec45433ce6b6a30adb588f5dd160e1471d13e5db145c94b7a8b5c75f61eb5927cbb86a6c4d8ad9ec9b3fab5ee5f))
(br 132
(packet 8 7 12 0x3dca2b3ceb1d23a95c5425af75281fc7b0a14ca4ce63dc7b0ce7ba4d37378aab4a38adb3cf726e51d0eb150d248381fd1b3987f46d36758a9351ef0706b4b945549374ad36cf23a10f5d23f7b95c55733d25a02ecb2a94f9f411e6d549ce7a2269ccb451963548e625c3aa8d7258c4e4f7072c6cf48cf48a23c47d969f2569a8a99e849cad7e047cad266b32ec6739b92b13d95aa4a394b5865a2b31b28afb048d8e57079e9d4a39595865a4ae2aa143b145e536a38f71373dd1d0e28c9c9ec516729b6788f97562983398d86b20e25eb67b898a104c9f53f3d22632d0ec515d5296383827cff3d8aa4c50849decd614b50ce43fa96872baa5a7a5d4db3e56f5)
(packet 8 7 12 0x47d55147a4c9c0ea4b9ed764f58b13051b147b8a362ce4b23dc56a97153cbd4286aa8c8bb09f47eaafd898bf16255526b914a7b92b8a94714b191159f84fc4e8f55aea863a3f4672820ff159ea7c94ab44b89733e564e49ca1c7ba6cce26cf713dbcb3d222f291a09244f93a1373967a27672aa5662a7b8832af2b679391371f0cf47c679ee9b9cde4a3c56baa17aa647b85550f476785850f476294728a56c8c97c9b4fbdc4d5457ba7a9728a515ee25c11f2da3a8ab9398a2cdd36cf8e93f11f318aaa74f69713fa3a1e26fb)))
(br 103
(br 142
(packet 7 7 11 0xcd08e213274bae4358abc264ebf14a0b2b94ba6c4ddf62cb0d0b99acf6128f0ada948d863c8ca54dccc91863ccc3d95924ceaa1adb0e1a2fc9b09bcd4a586c6e12a323e56c4db1d8646ca38b1aca62b914f52933a3c65f6fd047c25724247bbee3256d4f7a89d0919650ab9236296061ee33a95f6956681375995bd420c9b99becaa87b4a6625f94f30e5630deb0314a0f2b18cc254299)
(packet 8 8 12 0x15b5a5474ac2d87ba7c7ece53733256206a12d8330cea1142a33590720e9105b7ea7d3699023e8f1910d5090d0ce4e64f0747d6cd620e41d1e6b9587ba1a9f01ba3c3f6c75b83ce52b4db0c7a8555eb0750919107aaa849e9078cc9c8189519b477ecc499a9640d2252ca1a3a724549b53e56f54c97b3f4aa8aac1d764c441d165715619470fd52b0df628e95c5405d509ed4617454a16561473d9cb14a68a6a65422449b2b68fa86721429995bd61329))
(packet 7 7 10 0xfb49a3c959fc40d1e08f99c36b611949a95f72715a40c4d942a547923588988ad9ec0c478a556d1d760a19bcac5a53150bf62a670aacacf50d6a55086b0ea9b0a12e656938a8429d4ad13251a8562c70f53353627d424550d3eca10919d5424550d3fa6d460bf5b2ec8a87a9d49f508a514d52cce1a9b3ed5af7)))))))
(br 103
(br 98
(br 149
(packet 8 6 11 0x2fca517b45a9c40c6e49888a9c888a75c8dd176312619d16c319a4a516294a77a8a988a1c7c90ea7843cf443cd61210333b0c1b5868b08758939252f55392e0e087539630fe2a6537b0a929c975784cf622852068883de4703444d614254c24a74390514b0920640ccf072b245848a9e7b1161a3c14a5d236cd4b8a522ecd4f8cd0c7a58ecbda9d163344fa9466d344b90553bd50640d11088a9d7240d11849ac8a91f6392ec61ef4524a9ac24576124a4975728f0322af5a79632231b20c294fa294a1849ac338fe284b19ae6e63a2d0ec1)
(br 156
(packet 8 7 11 0x8d11e41a84469f441c22e0a893489ac2542cd11648cd222d3a88bd43d9073d47aa0f5929622eb6435eb1150ae48191f1030311b409f2850849f70b119e88ba228b1337ca3e88c6ca649d4b103446961276521b11ada2e0e49cb1a4e751117ed2c11b219489123c67304b5a9649e46a38287ed2e228b7aa9c2167a2851110a444a7bf4ce9711611125a2d0aa75c81a4a344d7443c3458e0617d7c9f50b3d8496322e4383da7cfa5391745a144354683a859a1170706b42a9c4851122259ad844d2cd62971120ea145a8d86b1)
(br 163
(packet 8 8 10 0xc329c3d482c9d4e7508f2fe4e2949ba8c92d7612494848cf075390940c7ec45874b1272984f64f0911ec381ab61113e64f251259a9794d65a21ebb0920625b2588b0e967b083bd4a610729bd549bd8838fc7aa5a182f58284793ec388d6e460c39ec46064b47e853c860731096c46e625b115fc9454888c25460fd3993d4e14e370764b48c1e968b12984843bf41fb55439254dcfd08554cf587450bdd9d5227aa996c2622fb)
(packet 8 7 12 0x30c25e0b4f14e29d7211a5922e92a226d84853d3cf781d2c91903b58b997f2505793854b0ee715a58971ea90851d3c2fcce1a1273d52e1288c9eb61032f32dacc1d1711e1eb5ba58fd1eaa3a79252b7239ec1428d0792883d2eb656c83c0e7b1148a2c7da9e0a78dc0c35ab7079486b1273d9fb5b23e3f507349eb4b8294b17e93a9c2e68b24ebfa5b0c11e2a57ec30657ea9e968d84f50e47e97457d9ce222ca8b223030cd51866a2d4e14e6940d4a1f31740c93c457e11f51c141a54f117ad2c14a52eb31161bed063352722266a4ebf3d47e985888fb14b98c14939ea3d5fb11a49a43ed278882226932d2e0aa90fd8dbe53f55))))
(br 92
(br 142
(br 76
(packet 8 7 13 0x12b222f90e6276325a67a1c481cf4121b0935f73512d4cdf681d54ea49c9ba6d3f1f681d550a04b5f9b43da3267093479842667f8ba6d2acd25a22cca18619c97a7bed7e26e95222854d91f17f03988958cbf430e463dc5388f7bc8d3612b1f1fb11ad847d6423c25a5eb30313b1195bd4454ce40c36a144e9ea7fa787307f369acbb0f5339319f842914f5a7df492126115359b52e7d04919cd6852369585d92e9e0966d4d9fd420ec9b0ce31ce62427dcd49b3fa5411cd64d8299429b3f8f51ac4b66e9b479b4ea28e8f2063dd424f1ea3d4a62332d47a54328610ea9a8c32126867369ad16a5)
(packet 8 7 10 0x4267a7327a4f6132714a9b2065a55722e2af613aa766a434f908e753341f6f90fbb09d53b354985309b99aa41424bb4896beec26d52a149e89b6187b11ea70f61ed62c33ed3a0fbb0cd47d8fbb0d144ad867dd54959f631d16a293f5142487d98cbb350a24ad4e849377d9b4ea8f52c444c6464c51f23f334d91f263035d84b94e464f54588d1ea594dc8eb645c24d4e81cc63628f031214e84b9692ca74d22d28558d544e8274d26d528934ac65f6fd))
(br 93
(packet 7 7 10 0x1371f20e86949292937ea948a91550926293333f51552d34869264362a4cc95d8e3f3508f4e89dac8fb2d80ea3dcd53b0d5085160f0d1174dbf49a936cd49be4959455543ee8b0d0ce5268afd52c4422c9b6091f47881a2299a2c9a89b49888b054ac320e23e9b60c5e8a2430345e62047d1c9b4694d52b061305)
(br 72
(packet 7 7 9 0x1192065252b45e0f3528e49896c5d0af923e4ae0e1b4a708f5385917e8b4ca7622f52c68b96345d3225c4aa6c8dc0c4aa15621358da14aa9318da4df214936d14538aea6646f588bf43d93622c8f7a89b4c52648d2123e51e9f4920691a3f317e8539fa8508b7aa762305)
(packet 8 7 10 0x15522361246aaa2c20f334588ba5a748190912d7dc65f2cd29696907a685388b1169daed2e22f5049c24a5a9cd629333153093d9232473d14999921bcc1ca489d5167b1145c144c91a17c88a2d620899aa647e94eb1669071fa3f6b6991169ec45ea222971263e8459a50a49d1aa78284ce6a852b711093a694947e6a91b342b7358384dd754b88bd40f65d15b93a4d3a08d7a9ac7a92613b4788a2d4e1e50d2c68f08b4ec4537053ace47ba3e8891f444a79d53a4f4a3cc42fb318193114b098fb051182822d332122b4d4d447d830522a1325d3a8939e89929ca388b4c817d1687619653b117a845e0f4d20e8bcd48b89949be4a29ea45d1f60c159b2b))))
(br 96
(br 122
(packet 7 7 10 0x13927295a9c5762a4e52b9aa644b429eb2fd3595b26d3e22a7f95a9429d020d2a7040d5e7a2f33d4d68e8512b17f47929314969a1d54796a96121372315b9393391a9e73051360ae9f54739ad8a32938d3f43ed745566a26aa77e86d5555b14e1b54aaaa0ebb4715951ce69612e638264ea6d50d749e835b0e8e63a9e5711)
(br 102
(packet 8 7 12 0x98c14295359285b98c2426d1b4fc345289f162112b192883869b44249ac35627c96d4f490fb2d8955288dc348d9365b51cb4869f615795a0d632367d9cd4e20a41506a513252a14515358b856496b12469aa654e5b4dc7c5d89f08794a957e21aa510d45a7c48d167dd1c2533d253253682249e872dcad4f031128485d948554c295246426532512b8392b0b6bb8bcd532435652b31729ea2826e0f552b32b418952134d5dca54aa1)
(packet 8 6 12 0x4a4b1c3494bf42054e45c40a9e3f050349b49cc365a2edfa1530520c3dcbebb1052d895c160656622a71464461aa14eb0c4b5130909a06d13aa98294f29230cda83136bb94c94e2465312324263e2a623153e881a2cfb1554d8fb24f110574d89b11727aa9a4ca9f20644536bb86886854c3448e8e51e52fd98c0d2a4645da5a9518e98973088cae4a7f0fac784d74889092129b099a2e4f554f9115dc3542a5)))
(br 95
(packet 7 7 10 0x257290a184c743e445a154e25729508a11068552c1c23a690ce75538554fb348673eceaa74888540d0d1038ebed4afd127ad92e11d508dd164151d41d3659483d1c3e62e83d5696434f91fa50c7636a309b8d89a9647d848539f422613654990723655632591557c9f40fe9552bee5a26212e7a952560cea54aca606207557a95521212b55137255dca453d031f7652690394c754299)
(packet 8 8 12 0xff1713e891ee931161031da2d3220e63116831f642444ca5166747a84033a264a20c8199d323b9592309f5307d4cbd44ca4d3609ca654251e071d7da9c3ed0651899b1853d172524a99819350d3491160ca7d258f91f41499cb2a9219e6b252da242d91d7d84d4fa5745c350a09627a9c4b8be29cb6a34d92522e19d4e29c8383a14157a782d9e48b2ac666a14e4b13f3506d4d9fc4d90328f091da2e4a991199a91d928838383f90b1d86a8d42b10a6127634787314d321ec49a3d3a2528923a710fe0e66741a654a26423d2f1f02da3dee934d8ad933419eca489b9290742502424849a63a8f14f25283529099a884a2f2544899c2426afb338948fd074f8c84cd86838390926a9891f7dc5c52e5b074da6542bb)))))
(br 97
(br 98
(br 136
(packet 8 7 12 0x44d6b22a3dc7ed1cf609153a3d3735d2ca59fa585598a8a92c7259e93d1626d45cac51c3dd64e6fb1470a9152a1a38d715a59f78313526e566574b8ac5c52e1a2c74b929234269226b2b8a889cfc8992645dac55e26bb2d62e7559f8d727e83a4ec6abcae7a29c9faae93049cacce1fc8f4888f1ea19d12226892fa8dae6b0d71265f568891129f20e9d47aec3dcfe5f86ba8ca9be8548f59cab427626bb11351b5cbe7b22647884ce5ee52c89d544fce64e112ad1faa511238c4dae8badc1455e9210e919f883cb4ab92d8385cecefb9fcf68e15b52d4b2d14b7aa744550252ab4b482f321a5cb54b651f648417f2196a969673aa94508556c4c7aa8a52cb27ec8672195286d35522a4e4f522b594e8a4c94424db0556df4aba0e2a67f3d22a52bf65729)
(br 130
(packet 8 7 11 0x20f231ae7b0d78996391a8c928f7b98a4a94998d735a8e9f4b14a4e60e1ac33ce48688b06b38a9512d751d6c7ea0ebb14e2b72195854a9c53d6c4cd1e7b06f999ee8b568469127511219c89a5b5c3dcfe19c2fa1e7248dae7b15b839ae295ee8b51bd452884cad4e2945da4652a9dfa49c5da9c29d5552ca42434d52bdd5b03047dacd623c33aec23ed66b0426cb3d9384e642f515a9cc9e0f5b998369155282e6b72198bf445c11d12d7b18a4a951584ab4adc1e5693)
(packet 8 9 10 0x20ea320e4961335083aec5187956d051a454908936bd6c8a893ad9ec96bec5c88956856c55ae83aed4b4d24e56e2649e2a2b656e43338387d91ca5850a2546671f6176ad0d6a3339fc52d122447525a49ab4f622444ab5075da3e8e1764b4518a335bd69715096d2543136bca4a68850ad96a95f652c5dc1e6612d83a847e92d83a04839f63f57b1fb5795a4c7e82b65afb1f74faa88b0717ea9ca28fdaba4e56a5948a69fb2b14a5d881116a506ba961aa3a5cb62b17)))
(br 102
(br 83
(packet 7 6 11 0x284a4becaa94ba4ccc256a152833cad272927a9593109998a4c9496224c23cf2755693d2aa91ab5330312594894caca358842afd32a1368569b442656265f69310d262997ba53031f646490ca5fa0f28317e6d4ca854b1d12356d364c5255d8089869d4a5a4a6c86a4c13237ab49186fada7d36f5999313d42c86395afc47a4e5305)
(packet 8 7 12 0x41d5a7b2b6838834754221b1d132b48f59ca930556a2c1830d8b82b5eb0583a6c47444d1d7e08f95a254a146bf508a58475f847d2cf6ff0c13a9bc2668b8387a91cfe8156832922a111223d42a514a07b4091d4207b8ea051ead49ca4265264cd424743ea4c28e7d0fa9b818a519c94c5d26ad3fac43e91d8191d5289f5081e481902a58ebec8b94927f3982c340a530c7542414a594b4da961a9f56bdc819ee4c507132f782899b044ca4e2e126ff12747267171056086d49a0e8f5684ce2ec1067448674da644666a8e852dff4d9491383a3d42bb))
(br 92
(br 130
(packet 8 6 12 0x10e9910e4ec444388945a142c90e7f20e4ad169324e214429d5822b44fe1a750ad91982594d87f2261fd45919d656a712644ca7818a91ae8d14e9d88aec2a49ad865a1af3d27a4f6132b88c5455cb60a7548476d37dadcf486cb44d852c4eaa2744493a69053ab4ceb19cd250a27b6b117a4a1a5ae0e9b23a6383d847a26cb3d9392127245c9e0f5b49844c9e0a34956c1c26d5a0a2adb386b13635dec4dc4ceaa77accc5d891a9f39a488d24248e7b1d2ecd62474924c918a7c853303988870a3459073ace51d0751bc2c9fd3614ac745ab440d5abb86829c8b42d2daef7)
(br 142
(br 82
(packet 7 7 12 0xa126a8512650d3449850bf69a0d67f142a74caec11ea74c90d499552847ec66ae08cded16d71aebb96889936a77accc42532264434ea8551976133bdad66b10d99d6d164dc19d32a14c41d6070d4d8a3145538855187f275366d14e21546637dbdc9097e7e806726b1cbf1619a99532a1b289bd865a4ae2231c95ab65eec34d29aaea3c7e88f638fd26642a11598987395d55eb15)
(packet 8 6 11 0x206751ee53bd41aeb1116adbde465f2223a84ea652b4c5fa10ad70eb0d132564ea1d45d95d54589033a83ac34639ee8b0eb5bb2c8d5a044d3359267233aa9c9fa225661af77a9b4868d70a1a398efd0a6c350a0ff033aab5622b44b4ead75d9ec2fcc7222989b532468fd0f6468853a927652c32d15545c453a137b0cb42c4da32c455a14e6327a2a69b791ee31cf74294d5645662755569d436942121c399e6e7b8aa9426d53a65eb15))
(packet 8 8 12 0x51d474b8acd45e40fe5fa2d5af58a883c84f51075dc566a9909aa6424d3aa55d94b24355152137aea3dea20f5b49ab43591649899919a59ac9352b5c509358393d13396926a56baee2b4d0ad52955524aaa8252e930d9980cea5399272b2aa15a5055952c36972d8ac5c2c67a8a93d7a84fdfb3d11f152453a27afd14ed7c1860d5429d3648c8735d173d0a17bbd4486965d89ede55595c553229495c562f11)))
(packet 8 8 12 0xad0a6c4c2869b197eaeca6853627497e9eb33142818519d552465fb2914a296325682963335045b5d1b2950828e674cd35eb1514b4ce1aab8d7084c34ff1521a0ff0d4d9151af292955b33968ad12b8a94b99cd44d82ebf48a9369f5d839a1419e6694a2a8353a9543170a92263de967d7a8a3886bdcfda5a0d3a51c1ae8f4b35f06179aec949d0a58cbf4226b695895de495d562a35c9cd6c496f34b7bbd5322c74b145a5c34a2aba52eab158b89d13b250a2d2542fd28a2962a112632129ba3484a6ea592ab653111ae2a53a084cf65703538989312d9b496a62d71762a44a5530398a751213334a744e86953aa44ccd227c96b5d1a898684aeae6d2221d656a913953ccc4e53614a676bbddea444949ea29a9eb5e1385042a9e7a3d6aaa912d3d5122ecf554c355b05))))
(br 88
(br 127
(br 130
(packet 8 6 12 0x52d54469414a494a95094a9092138556c9447ca39f596206bb146cb20647d969f29220e4fb2e427b17623e9799a4d5acd0d6a491527b23658519f63e115b5cf42276b9c9fd3306ba9d1d0e27a951965f132752229e9f413aa335976d70950b31189a67551464e94b56c7d90c7cf64f51f0ada48aba935baa95518f5b8fccd26b910e4990311f519334b9343347d56a4ca5a1cf61e43fa1c1fca93daaa9f24d96c5)
(br 148
(packet 7 6 9 0xfe9b1364589d37dac40e6e7b1196b865ab6ab151768fbf49ea4a2063dab42ed0651d0e47555494f6a13386ba2456e3e6bab499a4aa149b3424d4f928cb24e7a32ca58674395d4842846e89519ec998adcf5f693a38cb0933d9966f0939ebeeaac5)
(br 76
(packet 7 6 10 0x11923e44632fd0ea1ec459553d9b52a4d4b4cf48ed54505962aa3d9d622ad8a84ad74456225a66b3d29e4e4f62b435a152e03d99d7ea1215f3557eae44743ebe45c8cb569d6aa246ad15a90d064a4644267a5d909465ae8911f339162aaa31213faecfab913e20cce2322eec2892da866acd)
(packet 8 7 11 0xcb17e830bb1ae1220df6970ad26f1d3fa6c5c87d8fb115694731d968b06b4b8c1125a4ab6064645ca750a4646bc9492a7a8cd8d961830332c6589b6bc8e6a2b442996b98e9bc32eb68aa3a2843366ecb7c83fb2c9b0fa8b918518314ce89609a4a1106474fe55c8e9fcae0df576bb2c369f22241c214d6915c87ca4c4f8a34990750ccc608835190765d1d9a3f47dc94225af490a37d866a147ea84f641d974723646d263ed1b888f965cf58a2ce1427b32d8b4727a137a5d1cf649b5e2a58490d54a7c9492829a8c9366d24214d609351bec3e4fa49b2d9a12642bec91a36cb62cf46591126c27b2dae173652371107da5b2eab15053659163eccb49d1f0687))))
(br 130
(br 98
(packet 8 7 13 0x25c48a7c4b89737a4c2069727cc7130da47d9a43884a94cd56855e269f13d848875389f81b0428f034fab4c6109b1ab5264b09386d84884cad8ec143a0613993a8d266b14b16395c2493c4d3e4ac33b1d0e0a387e569f818a32b443c244e4adadc9d268b296498ad24a86a062cb5b49c9e421343f439ec0faa3438a3a782727d99875a3a1c93a4c31a6693a7d9a0f29310e49843c8cfaa36b81f67a9f24e1e5ae146d74f9144f9153e92b49a1e12cb)
(br 92
(packet 8 6 13 0x2933347c35a9212f2b15abb8fa944ae3e4ad558ac4435933a492b14552ec3158f816d4e7d0a3a8e931f136574a231cfacb919bc22d46089a3a7a998189b2aa4267a3f475a3cac9586763a2e2222b5513383a46454f7959552368e751eed765a1caa84ba7491a1c8e8aec46aa20e8b869fc1171189aee7a0951649a32df221cea6b0bf05fd6c8f1189d545db5e8e025e924adae275717e246873e91d49e1a2feaacb9989d2b69099c282ad52dae7d8f9ec4767a16b9ec367e32ca288f9fe3a234ad13a29c771d2ca6c9e89ca8c8ea143349b37ab61a56e3f6327a2b53d12365ad81ec8ead65c9e665148ecf4439f43e597552c6424a297e2b1f2228b92110a890d61da5d3255d2110a9932e3a32c5f512ad097ab92a265f33d84b5e5693)
(packet 8 7 13 0x4242129b23ed746cf421e2606d4cd75ae253035291f1ae40d0e6d849130874cb5c4dd148f85b6b90343c267a9521210233cf5ae2074d52ab49c88fa6e8a254f952c3465891c4c54d37638f883de509093bc89b13e41eaacb99da44cc53d1e264cc659236bd1e9f493e8a5c7c4cd5b0ed16a711f609469b139a992629333116594d949043c1e67393eb2e1a5251f1498f8d76592514e133bf9b537493e8a4ccc26d4b1f8b9bc3e92e818d70fe9b659ec408224f75b86867a490d51e062467d1af476589b1824b14b92a1251693538fa7c9391f435360a6c9e43252730d213499991f23f6323e2063a5544bd2472d795a4d5acd)))
(br 101
(packet 7 8 10 0x7ba6cde4fd7c4d61226b09215728709faf9290fa754ac9989e98cfe9f43844546755c93d0959f64a99c54acc34498abcdd3e31c7ba8d0f096bb14998c59093d3161212624d0efb8c89ba7c4d8d74fd7c919ee514556336399a1e1acd)
(packet 8 9 13 0x66a9c2666b93d4c315334b98c4dd8a6b91346d2e7b12a10d4666a7d08d92cb6a76681f6268bce4869454f53584cdd8a9f1ae14ad75c80b663519f48d87f51ae45ae2e1125b4f84f865259f50ea76691710227e8f131ae8d8d75191735c9ac253f3714f999464aca6a6a9f32a1d8b49176436b64a51707d35d9a9995862ca5278d849e36850a56b843a142532721d22a71277db5d9a51410f099c8fb6ba258aa3a4a4c08ba1d469d8a8a32161a4648cd1c4984ca5cf653c3da668f737e94f10f1317e10f137e9ec1ed721fa6743a14212890f751d1b734389318c7d889849edaea362a844acaabf4fa1ae43cf61a4d495a7b15042916758e8a75562aa5095a9d0e555134ca2efd5c84292ed70d73d83eb5d0a9f2b69e8abcdcf67522b1709fa5852ccf253f62aa39130afc4d0942cac51a7efb9ea1d8b11))))
(br 124
(br 82
(br 98
(packet 7 8 11 0x2ee4a892ab1b212515fb2b0fd3288bd4ca33c89290d6ba8c4ae2e4c636fd44d24958bb838929b433a1c4cd49928879a8f5824941fe2e3288b97f2536b06ba0a4b062ebb8683aa2f5d04b8989492e9e51656a714f90a524a68b730a78d8a728e87899298bd25faa10b0d1e4a2574128f497e8bb1353ad6e1b11)
(packet 8 9 12 0x4a895d5e62931554c8a4c6494cc44dc3409233a25ae1bc8913533a56629949aec526665062a09b8bc561a4542ab2d2f35d8a9f6224544e84dc565b2501fcc29b4f9191ee53a6daf0d087274f76b8555372d8a9f50a26b4922f2909f1135a64a0757fca6926138aec5dc3492822daec72264968afdb986713e4b8dc436127f96c5542c115d4c43f8f649c753224e0a29f1b08bbf5af491794b63a1bc45a1422e32936ba74ae871a4aaa132474c6ff04ca5cd67b50838c34a4bf45565a9949aee66256934b49592d3792b49c744b5ae2ee970d7b8bb08763b048bbf45866a0bb36c76aa990892ee1a31c609814cd75338ccb42663a476aa4755595c462ab9))
(packet 8 8 14 0x2aa2dc65322544aa3d262669765aec4e853c150a0d7aca7442b36321762ed1532a3455c6553a146b896b5cd2214829959a9d8689eb347d9338baec33466944b685176cb4a8184bb1522626ca7999118abf542c10870e633445a1ccac1538125a3d36268ba364b155549eeae19b1b0cd5da245d88bbf6562aa3fe9b5b8dd5d263dcb392bb1cf4a5a2a6925656e2614f3d849092564ae131522a89a135b34d7c35e2b17888fb1b49295b869d44c48dbee9aff14f23cda7e82ed3552d728e2151a3dd3386822e8ebf7ea1d42424223596b8cd11599b5cca8d19a4cd2ebb20a4f48dd35fe11f0d21b4d08697d46756baa596c5))
(br 98
(packet 8 7 12 0x9f13e9799d5417c1f7066399b5c20f05ad8a320eaa21215588c1ceb4ba38a324b1113599a222227d54bd4936b9aca091b88911425424ccaa94999c6c46e9245493a09152f35599d6e9a0d75ca8c4ceaa4c55521361a39a49995d4947fa3dac2b52e27cd23f50988899a7dea0ad37d55275b8294b4944b4bcd76124c481dac49d6cdf47056a076b0ad93d6cdf55949ec5565229a9f6094f2931f17f2929653e66d7177848a5cb623475190909f24d134d29e1471faa89392ca55afb033a4c909fc7ed6e2220f612374911396a4292896c6df6a140c4ba66454de7da4e9a44c506431f08956ccc92925a69034ce434711249b5c17237a4e6684a5cb3ac24962307829113ec444ae444ce4243ece6ad15a2869e1ec5698d1267213073fd1c52df62669337b5e52bb)
(br 92
(packet 8 8 12 0xaabd45ae0b491168eb5c1f7478e826d5af50fba393b1d4c86ba8c35d2f5b0c7112d75186b95a97ad9ec56a6e0b1f28e56c99a6d8e595260a344d2c50696aa9ec11eaa8b2aa53490d56f2236a318e9b23693b0c74ea11e7b11e8b11f9688fa832d7a87b1329b18e8b11647aa9fc41eb62563693568a78b5a8d12499ac28c93a09ec0c6a34451249a2daf152225554f8e8576433512da788cd750744c548992a0ff472633507da4e8e1ff4f552e814cff4735c1bef297a7c75323ec5863b331ae1fcd715242266617e899132318aa849988dccdfa4662a93a688b1ae9326214d2e22dae7b083c84fe9989918cd7282978f9741f4fe131909fcce2268b6ba260abb)
(packet 8 8 10 0x236a13dca44668e13233d1d5a2644984ca4d2ead8f895224569071f0ad99a4dae0ad2fe8e61296475197d8890c23f9998c1ec1dd3512121b0d1c466974dbca64a492515b492288b15a20d335590ca542bb12d5688f11e8b1ae8e21c9f2322666b7a949147192334d3e8a923f1912538ca536d74e84b8aaca5367104ccc4d247d118a9f42635725e06950458888fa5e06ad1354b84b91522cd53212e8b0c67f30a3357e59555969ec8aa5a267257e9c652212694a43aa2b3517e26c4fc64ce22dae6da6a8576c1)))))))))
(br 122
(br 100
(br 123
(br 149
(packet 6 6 10 0xc1848931579ec25459884a52f6b14d5acc429efa21c29d8f8518ea9a9b063305262143197ec7451428b05a9a9d0e13945cdc82d153f23)
(br 165
(packet 8 7 14 0x1cc9724e1cea6b316a16b0d59c4407ec4532849429722207d52c450a12d32b36782a699099e5ea6c182c642a77998847d4cfd8c84e54e99d4e0f230a10591b532b94b8990e6bd2b78f5986121a6d3e909574213295998e3f54c450e5f4a10e648d8228622a90da2626d8486d31dfa31c82d4d1160a9d866b232127868c719f9b1865699e336116193cc60a5853111f19918671667d1735c8fd599373e8b554a1c50929528873e952c388a2c15cd6222971114bc24445964dd0d4bb043f4bec35287331c4364e29a444a7450a6fd39a5c9391129a3d5a2672722239b0c32d3205eb15338d488b0a3e669711ec75490910947ea693c144151e51683230be1295e95bc7a1cce10eaecfd524349894186848e5e928f3ec45667b)
(packet 7 7 11 0x1191415861a586333f53c98a6e44488d867f2320e41cd63049ac2413f4e6c2ad86ca40c73dace731d81dac33c5cbf63221b3915256810ea7a9c64d6c1829112228b13953854942c318199c1d0e4ccf7531fb3791d6c53c8e94f93dad2e16b0d4388f21b190535533986c7666cb)))
(br 98
(br 126
(packet 7 7 10 0x26f1d166998cf21b4b538a714f1b43ca423a8124656d378ee467208753a1217b1d9cae42130d17a875ce0652a11fe3fe2652c25eb72d15b91dfc2943aa9ce22ccf62bb2345cf61b412ae426365144fd0f494292b2833f0cfb5d145ea925394584c6d2e33d0d48c4b894a5d7b2b9c833c7b4baf4524ce33c52532ff4b8c3539aca495b3ea1e9711)
(br 132
(packet 8 6 12 0x52d1b13d8fc1496867ab436a961a41d532927a51636f906b5e852952931524f52936a9de629635af60a9129649d9e21d2d5285861a3fce5457c80922ea9e970d2b70708b29e6d86891132975eb3e52a126632e4e26652ec327267137cd042f60a52d5313dabca64e14b79ca61a2be2bb4b509b44994e2f53e4dc3e9fcb543be637312ae9e94705eaa4f7579482535f3ddae8a024cff37addeca08606835b9b89ead6a76309f9e9373e95357958b0d1421ea64c68b5f8d93526a4d55b7d135339536d0d61ccf61235b0fe7d2b6a943af69711)
(packet 8 8 12 0x4f4e33386d841f2a71fe918dcc4a0847d33030a927e9a4c94d3fd0f1b98ad432e1a19ea0d2c4a6621ee276b8884ac8b53bcc89ca60617a54cc511252092f39886b21e2221c98bcd22a714d1fe8798854a1e22b58dd144c89ab3d229981f532911294352e4353f33ad8869f31313394899ab61b5b458874450d26621c47a4d6b056584baa49a86b54d148ea3e949fc33c4768e81458cf32c8e89f9ba6662b515d4a60a0f6b3116a73c853a265ac53d4e3b4711353ca4d691818994cc24d4e21d1399aa4868753e8b3166754c9110eab353a4459886aba874cdf2b58dce48d86d1522a5233394886d6c86a1c2656656d6b0521a14b46cd7570fe4591b4cdee9e46d071530d99ca6c223ca5bfc598b3438875ac34adc4e832d)))
(br 103
(br 149
(packet 7 6 11 0x30447d8f3124a5148753ca4a39458f89caaf5329e566ae51d4fae882d6e72c7053a3d8345bc8aba3c60d149c93951526b92da304529f6ba304f35eb1eca26e7f12ebd2ae3068aa72222c71149ae67a2db39614204a29b542ad296a987f12e99606b215a1ad433949af65309)
(br 165
(packet 8 7 11 0x73094c264e335090bd849857218e8353c889cc8892984c9d5a971422227314793a4463d3cfa1cc21e52a1848b9084c9cce40d0f294cacc4456a1fa44612b920623eb90875eca612a14b863c1c88bf41ccce4a50e995984958f314a44a52247d02444a9a8b654a4db0922211a75a291194bf54e6b2624c6c2304b0d7494bf632514b0accb91274951e6123292d9449d67298480ba8f339653ec9e228b23e4960e17a66983192ba2935d4dcfb117e8b30ff1104f53894af55d4bc7e129b)
(packet 8 7 12 0x139a7c6426f19145aec45fb231822325162323ae860c66664344288520ecd30907b08cd18f6156825cc31960cce5a29a8c8c78fccc9c939a28a6a8a4fafc4e129b1254d8aac1e4e12f0914756613390ae31d1e29cb733097848c3c267215b0716e664a453e12b91294e6ab330c1444fb45939ee264d53144c5395b6527e14249ab6122269709caf4aeb34c90d1fab345ca6076b0b34c8cdce44353ec199815e1ac10b586c8d161074c866a6d5b330b58389b253134ca445691626c25ef699c4d3222d6b610fa3593e48d164344347b8cccd36c19693726e13935d957319267290436f2a54d85254d3ec354ec113f89c45fa30415b05939ec8fa6c26d5a2b41cd4e6b1221d45d4cd2e9b8cbcc10f334d84dab4b324e4bc3449d324cd364cd2eb93dc4e135b)))
(br 83
(br 148
(packet 7 6 10 0x8d08f4695aa912e5992a43456a4c4cacc959370754ce44c92798b349892b335322955a2448f20ead256516bea59b62212a36cf413349d6e1b4115a11a955294d03ad6d72615170d36d2de709093205421375b15a9714b05da585da69b542a579852d4ac31659f9498da4e22fd)
(packet 8 7 13 0x990c135cac4c82bd15e631e623049921af39ca6ca6a9621b7915fa2a1aa19c89988bf42735f95a9613753534a6d754b14b478c33ad160b092264c84ca6d264c45544bd7e1b3979c6c183050a55cbcc5044b8c11dbce1afd0c2d96322830d9182e6b65864af384d2cd62462472760d6c93c14ada4c24e27e5730c358287091c36324661221b4d20a5061b23a5bcd161e6b9097a084bd9c4bd6de70d0a2c7d82226c17c82e6b71979c253629256c53e9b5f0870d74fadc661a56c9cd3ca7c6612f30f32a68753e1b23044ebe5b43856d362a69f0d7994d3cc21cb6750d6898f34d8aa9fd0e6160be6373311e2a487ad911079d6c1e77b27d8e4657d2388c35fa11343b0444d83053cc11f5789a2c2cd72226c13ce1b5b2ae2a47cd5cae8a94c4c3abc16a63068b2b849310c15486d2647549c44669fa27ea988c8e373d))
(br 143
(packet 8 7 12 0x61d1452e9aa284c94da5d4ebb31099a58b9ae92b0b94dbce8b4112e12925a5e561842e52ef30fe1fcce994dce45a84f97b33508296ff2d5834d8ca5219cb93fcb588bf45a93330d4212ef321a56ebb396083fa644cc8cf309779a275b21a535ff4ba0cb435dfa4e53e0f711335fe1fe8f0ae79a6d6a466671b0264ce63c0e624444e5634b98f030b18c7aec46630995884909afa5c63a6e36213390b5a0cb46385acb5e7631371b18e505096bcceb693)
(packet 8 8 12 0x9730bf44c9272db39516131106150a224cc3d89165c9e1220699bf431e072d61a94798cd31e7e44488d9c88a3c4398f0d4489c9094cd0a8f1230d8386125a21a710e2616394199c248dbf54a21a5e9841ee1acd09712ec7a0a23090f64257a9150ae49c8d78488f0fe40c252a29a61142974159aad18612e38ce44d9430948841663094468a32c9b24e84a0ea124e84a0f619989121a839852525a88b0c8d879a54e22f449662953d91b47c258ea9))))))
(br 94
(br 136
(br 141
(packet 7 9 12 0x1ad462926ba25fb5b2926b887286732909333a4e19d274b8adaaa972726727d0f15027d82895092b3e44c4b2a5a862b5d049a86ba4c539139439fca2863a1e724e49ccdd36931374da7cacb5e2ab52724e495d2d3d089a7c525fa65a1e566b88909943a8c4c97548a34b6a86735b628a2a5d3709b31e726b91335d8a7b136938f826e3f4528b372ea95d2e2b09)
(br 149
(packet 8 7 12 0x1874b1419b93921d875b049d76a71f09fa1d2e52d3961ca420f6313f57a981ad276355e6e52e8e4e4a5a1c43a5c24d2e52d0e1fc21d329735cdeb60c5a4a7a9701e4fea129735ad9579ecdd9e504c70a5d7663538f8a933cab92e2b2afcf60e136a167ce4acd2e530927a266aa12efd508d732c27c9ba64fe285269b5a86793e35cb6671fa971867f3c83f90963a6c23d524dc4dd7b33a6d32930fe1327f33899498b5049d54b2c735cae95dbd9534dec652d5929624ec7552499d1ec33594b54cadaa73d16b2d69b6194b187bb981a9ce56b5516b9f8b50c394973a99fc2ee6b61b1e97590c7a5959296c7a9d750f15)
(br 165
(br 61
(packet 8 6 12 0x5748fbf441c548f8c720e2ac328a1224dd376b4c88a9378f8bcd25ee9b0addee2a5b450d15ee87848519ac8aa6c339378a8a97b97c1faf733ccea161ce403b48833d22675facc152914c957153453ea3e4e31c3e8991258aa13291ee3ed14ceb30a1848fd1430962863a0e2abf43850860a85ee3f4a09fe2a992ba4a68a5cd618ac942f67f8a84f1fc4a4ba678f883c95377bc253626c31c8aa3d5b2511e4185d50ef733a858747)
(packet 8 7 14 0x14711e3f8f95ac542d62a20c1fe2a7b9f6723143ebdc2fd3a7c8c7274eb15a3a1c585312466728a7d678cf4a433d6afd0b530dfa3e411ea1318992750eb515221cc750b0e2a83aa8264ff30d7e8319e0cea161a3c939618a854d8462c24aac55f20acd55618aad433b1d4248c5aaa46798abf489151f5093aa1e8e4dc4c9ccff12e418833e8975481ef6b50a5c555429495507e99a9accce87132628f733cc55088fa8506c39c9ac2d63e1fc1325d41ad62a0672a67f56e2a524456d6677bce42a49d1fa6383d284fe75173a997356ef6678a8284fe2a4da757bd1d0e47c20d8e172125327f33c54a487f56bdd8630418f4750c5448839df5fa20e2a990fa41b0c838917b841ef6a19c87f20e4789ef70fe87a3c259e9b))
(packet 8 7 11 0xcf9cc2423339678426525168ec50a3d74516cf39848a2d1e4ecf3ddac4e50e2447b4b9574e45d67329848a321c9caba51e127b93d6c2d63e5844bd15ee2345cd04478d74388f4fad42c68f7b8acd168f250a128b2528f413d88f4fc7c57e8a516c3378a833cce4bdecb6861de6a6f712e21d464f6ba4f49bce6f617235c67051339fd36c3b1c54488914e848a1d6b27ad843a4eb194710e992d53a5cc559723))))
(br 96
(br 103
(packet 8 7 11 0x27c50a269721231e2a89867455868309d099424728f4f96c21eb2264619331952846531a5bcc1d5023e6973951825de7094344b884a2a5d7cb1c46461ce64608199d872395a3d426b18e0b3396196b0fb190c782c255a4dd0d21a454fa43612f9508991871919b3911e2fab5027b186266a5c266a18e79c254a0f74cc643e62b39149528a550c242953d848c718f477ce6ca2050d562b391f3250c750c241fdee11e9f439e6c30fe23c734f90979a66b213219a810992ea86720c741a85f2132a318e4bcce3315115508a579c24fa9b)
(packet 8 8 14 0x86d2c82a1a7b46caa87b0d6cb828af9f30d8dce47c9fa3e47c84cb2e0b8193c648284bc0eb218f03548992b2fd8c84bc0cb29334dbfe7211e13667a2c248d84bc6cf2465faf32a67e8575321334d4dbf51b9889998672ff44c7c8d90d4f8a1464a286363c24638c765937414b93151c98899a5cd6a92aa25d4231cb59f8c72866228e33594e8a5ac741142990f231d435904d9435983ce441d462843ec3683093f8a946414b4dad60e52cc0d5666297331467fa6ce5fe25d1318f25059998c72b3338c9bc9914b418a2b5113a08f3a58870d69718e2d81d984f6146f335a845193ecb147799474fa6e6621c4bbcc4a85550a7c519394d91e674c92b1474da5628e96f3419fdf31527a2963e136c7929615046390da0d94a9a2407b4f946ba9d8c899dac919122cca94eb3672f7))
(br 124
(br 138
(br 160
(packet 7 7 10 0xb0d1cf74b0519d49f4d89712f3928b473dc4c586964e5465ec3f91e9f4c84dd128f136b965c8c8690d2b6c7508a1a384dd9c6b85cccd2f6306b51d2c5c98f5b3780fe99b0a3c4bc345192eb9918d709bb390d2e6c6cb21a0e6a163d6d26f3)
(packet 8 8 11 0xc74e92435d9635d3a136124c72a8a418f4f0a6ab1949aa426ccb087519e5526113626c8f6bc949b8f3b389f1275512624cce8f2aa938a93396e6611e7929e0cb3cd1e67553f83cc9c52dfe3164e670fe5ca1d46992b228c9321b599c90d152c7099ce52e0da9363a8cfa126c719c1b53621d9e8f2aa1073943a8d6a31ca6c6c494fe26e667b15d498931ac36a6d6a8f13749a4a424aa923b3cce72a32ba109ada4e9a4e6aa99c08c70c72ed344985d31e1b3318f25139639260bb55272438ff24d8f0d998c792a8c31d06126c73386921d460f287079c9c87a59ac0d45d2ca6d1eb506b51835a3d9e0ce8f17226d1e270f336a944f85727ca20c23b33bfcfe554adbcc16b33cde3a555e71b49a66c2a1))
(packet 8 7 11 0x1291334713946522b0939a0ccc4991d51931147239c9391239ca8c4a67298867b341c53e9db0a64f75b0cf8c947a28aeac2f3167473dd2c988999c9551557f848a5ed7399484e61a9d024eaac79c93955702a10127559caa58e03b2bec79c9849cad5436199c6c436828d91b9589f0fe9929689a1a6110e5289f9c93954846e4ea34ccc44cc94a94938d85707f4ca1c8d92ba0a4cd6264519412835d3686d272a3309748da4e933da858a13e27d228f16a31eba948acc3672184c5067a3ca6c24ac93d1e625d16a18ef34892b9ba4d9f09))
(br 132
(packet 8 7 12 0x586eaa1ac91f14331bdd2c3351a2352229e93267594dca28a7c56c20c35194f8ad85034b50ce49886728a931393cb0c24cfe26f02ad14b3f89baba65432b026d9ead15b33926991362c73d52efa2534b92a46c24a481ddc44e535b17216d44d6e52cda0894c942534b47a44b5a960bdd968e24daf1fa994b2977535cabcae529998c1411e99b2e4e1594d5435b26b318d83ac6493a4a2b693296a5b2a4493a4a2b7374ccc426f4b92818e7961e042ba5e32165c2d864ea16788f264478c359d734d18ea2a333123618f3152a96a3867d2cc705eeeb613390d0973c90d47d869739ac886d6c1ad8e31ef608149ad63230c5a9ac7fa5d869aa113624d9a25c25d36811264dd1d7251c868a31fee610d51d3c40d84d74b097a58be92733c08972e4f35b50d062af3)
(packet 8 9 12 0x456aaff2729917b4ac51ce62a0a7dae724749b94ba7ce6f63f6571533b0c0ff154c8ce297397f847b3441ca5a0b5b9cccd2381033d3699a39332ce0ce4cd266116730b3eaaad2ea14f54f0f5599c762a454aa8a1679844e9220aa6750833caaa12459a99050a6e0e1d53a5546396b18f7b3fd46a18ab0e73612720974ca459b411659c894a4c9d8284909d47b35321d48289948a743a84153a9948b3419a6d4e5322667940c56c23dc26512cd456823dc9c85763f1b7f93944d3a7b93314d28d32ff14d79a062b612520ae9c539b2bfe2b31548f719f5d19e0b54ec761a7fce48f9fe252932253248c273818ea4c7ba629d61bf40d64da6656264acd2ec24cca394b3ca66525942d6cb8114d5ad85fe4ccb52642568f811864ccc559036a4d6b4d21a05c9ad2e63d6d274179c554319)))))
(br 96
(br 103
(br 149
(packet 8 7 11 0x40c889115ac5426acda48538c54bd5e7b09010e5dacd2d424fc25c4d8ed334baac843e47cad62a0fe9b05b439574d8f7c2c16135321252d0918a2d42048ea7aac55f20a766c845392f0982d141875912e157b292f6bacc46420b5a2a75111f2556227d8a95d14a51d1f5912e1ad0ec584cdc2425362a25c87286126b062976128b528ae8aaabb2134a9448632136a584a72511094790945823c8b52c254d5382da3d5a678285390e61d644bab451d5b090539748720e41b0eb212e5d56c5622c7)
(br 165
(br 77
(packet 7 8 10 0x20e43a948fa9c8f8cd53ce431e422436b888aec463f55051c44fa05791c1c7c9f47cacb0907d8888895d16a740911595329120e2a719529254655510996c7e0a26e53863a0c4789e6d61d645566aa4915a29f622ad)
(br 53
(packet 8 6 11 0x9784c14f90a73f4ce4dcfb1120a888c7bc890c463e13788bf6ca484486231f242ae9f31541d544dd7e17263be40ea6daec454215d8ca134d1fa4660b531597ecdd4a18f4d20a574aedb62345049e0b19aed4d4f47084a2b59153aa99ca29f27da684cad430cea19cf9408c363a8e5b3914db0884d6450c666e21220ac7bcc845e6c24c66f19ad890cdc464db050fd908fd8ca96ca05769f5963a94a7be62af3)
(packet 8 6 11 0x75264c304f43879c24994b8a390979ae57ea11113e8f92227d1029941a724247cc547cd644de124de333579a8c8ca1211f191199ab0c2e52e2051f09828a3c2441ab6c388ab424b091351faa579c6492aaa9cc448880eeb2f91618ca95e7151255854e142bf26ab0a9c4747b9896d84538b92c2a79c9d441df24c44e476c58289d4de2291ad80fa31c9711539d4175f215e6e990ba15d3a5185268b111551552ed96225753a04828579ba95068b)))
(br 173
(packet 8 7 12 0x4e52723e5563253e4221b2713693a0449eab359cc1453612888a73e4ae8a4c364f11aa835c9e8e0d70520b610f6889274fc3673131864854e0754debb210b527aa75cc9d222f651b0c20572a79c83cce49689aa8f5d0b982d3e436321a4e60f3326a24305b095586c9d1612f2125a5ec4b6f7799cb0c21e8e4b67225c4e62257b187d7bd744e60e15aa586882bdcb7334dc8c8c905434f912f1996939132264ea264829d4724154b5d9084890e4ba940e6910ea15ce6815392f1984809563a8d8705186186a7cb66b0d0a120aad8cc24f610e53c14828a584884a671927f21beae4619354861337139969f229cf9083b0e5a84cd50225a99c652129b0952c3536f3)
(packet 7 8 10 0x18e14e63c669e8399bcc12d8293788ce488a6f4735c8c8a88ad9e7213986a3f059988fc14990fe7ba7c4e65a16e2215ca747d4aad91882cfc8ca947c92182852c65428fae447e0b4508cccc87919337c93d23284a2b4d52c35e69b03e6ab074584651e4e61a5fc153610941ab42961225e428b818a3c2428d024fc547cccca28f94547ccceaa414a34545560b339c9332222b60b45a39ee276b))))
(br 97
(packet 8 8 14 0x1210d74d86bd36971f29a15b3f94733ce45a93e0b9a399cff414cc548c843632a5ccd4e35c86a9d2b8f8ff07f7fc54a72324654e56e3f354c884b1c2e6424ce321ac9b35eb29d159638c71d8c713d84921aa90d16d99b1c31d0ab98cd6c09eb2081256b31563d2cd619c5362a494da9d4af309bbdc9cd6e46142106c79cbde9652cd7c19532966b94f1f28e27eb614e83a58a3d4caacde57151639b8d7272aea86b62db374e696f74cc443692b2a61218e1e7799688708734aa573211e6478aaaa435b1c4e99a1066954c3642a799884889a5cb4958a50ea35d4a6b1ae7ba5b1c63903486564ae962431154a9e3e13f63212d71ae2761b3909b988a56b99c4655a18f312d70d9caa5ef05)
(br 82
(br 121
(br 83
(packet 8 7 10 0x4544cc851927a13d8a9aeb6f91363f4d655c3b1acc620e8ac844ce7af94590513d21d1621eb6f9b0ae42582e6bb1514f8a8735cd6c408b920f33908a18cd2cd603f35ccc2f64b9580972134d66971545b1c1d88ad34849f33d4d8839cc39915266f9378ec8c915bc8a49f6ae35c3e5ae3b999aeb610eb90b91da8412c768aa2e970d2ba90a324cd3d848aea2b1913334c269a57521115a5afa47c39897193abf446425e66493e98a5354309ac8ae95d99d25f31b)
(packet 7 8 12 0x63de4b0c344252e2850963d642858e2bb2d86be41474b576620875cad64231ca5d7431cd66ba8e53eb32d21a51cf5f209717ebad78f89ec549ad8410e8b2967c9ae0e1168708b5c9bd5213245ae40d62f5cd2d2f211ae31c9721acb26cf643445b5c9b7cc66669d2362aa5189d99d862a49cacbf48d953151164c9151331bacd7662045d669ec718f274346393e09ad76b73743c6e12c5))
(packet 8 8 12 0x11326cd705251727bea1a082d6d17270fb1bae92310daea2c8990dada57099ea9c52482c85ae5251b21b092364ec853e2830522709105aec868e4d48d92182d74a09af0d9990d28e55e57099eb145391b4f91b2367bb985f98f472bad711b998d723d169f11b4f91b1eee75f3a8cb27b2b12d4847fa39ed322376d20c09d5fd87074713a51a66d709daca7b2b43c544b53e5355a27c52d47c1932f90974c86ba64f64dc7c2375d9685ca2c489726b9ac51a6e43334e835a1c8280fd0e1d60b213590505ca5eb60eb4735e966b0a38a88fa5b2e826f06b4ba9a1527b11ba48f9a7b5d0e7d0444c68f2b610324a76aa2fe8e6b4883d9114ccd69723ea36ba658aff))
(br 79
(packet 8 7 12 0x1393f4c50f228c4e6366199c7c8d93645a9c1ae2259b1b5184d87e8ece71b538c509b8f89b32d5b8abfe82992124344367284a9e7a48cff0a790c36663fd1928253947218fc148c87b4a80af2786d6c86a6c44eaf1b10d23e2695886d6e4f3d5388b16ca2a8c93ad40af33ada360ea1ccba57d9b4533a9c32d2a434a110e1750d2da6d6a46c8d8de750ae8759891a57451e70d14daac6d4e7f8a843627330878685f998ff134de4cc7f4cd6c47a2613313b59054dc414a354c36b68b13251890c8c4bccd52cb13d848b58a90929b15a2cac538fe49c39a4e570cb9ba4e870e6a7ad8cb2ab5799c6d8af9)
(packet 7 7 11 0x56dff413f456d2d2ce25eb77d7f8a325c52d46ff3fc546b8cb08c93d7cab33335ae52e1ad1905a9ad0f155fa74358ff8a86b8d923107918b93fe2b4b1ae454d75b0fe2b64712d0f1b51b1421cc6a589d08731d6c9b09a7e94f10f5b11562cacc77d5c9572669ec248f9579ebf4999398abe636a7)))))
(br 92
(br 103
(br 136
(packet 8 7 11 0xc315dadcfc556cf3928e51eba1d4ad9cc24849092d6b7271ee0fe4396d865743de7f1d26f3913630e6f47459492921ee93d26bb214e6b72328a26451492556428b4e8a714945bf6724245396a14e674097d16a8b4cbf4a4a7222d7e9d4881da3c538a70bec3aca6d5b4b11d628ae9b4619269d0a13689d43a5d3230c4992eaec7d5a31c27642aea649f8568cf79a5835d2c35a6d8ea70675084ca1cfe2b6420db4b2735563b0c565162ba854995a27b7d33ad62a292aeac618667abcf43a95d8fab6132b)
(br 144
(br 76
(packet 7 6 9 0x96c1cada073515da58a5d1de6f920e4e6b71d16a4e855657038e895aab159f883cac53bcd3520ef9a5df44baae20f5b918849ac62aaaf9a59551435995cdc8e9494da06554aac0ed641caabceb65f4b5a34a111562cdc0b5dde729781d565622c61cacb58a195ddc19b2bb2c244aef25e54fac94fb097d2b3770cf6baac569729)
(packet 8 7 13 0x11d25b14b0a3a4761a314348a731c8c17d2b82a4d3a4a51d28a4a6ca5aeb32b50a2cbe929187595093986a6c81882d86968e94b30d339c9ec29e8d94840d1a2367329489232469b56e3afd048eb30d298528fd94d2484cde9618610e33ad5264b86721c21c75529cd4e6b212618c34e9eeb6234a3aba27e4b4b9746184ed560b3995893084a04ae4252f5b14e21e7e14f5b10e53a4c6189d53d649e102a74b974528439d51610e8b13d863e4a2ca612165b0e057f2c29fdf4a3905436937b999c536f304ba4c1264b53c7e5624e5d42420e2d66193cceb6933d82738194c1483b0c94c2461d549992630d33acc7ca2849d249f976b627e25eb2a7919390c381139adc74ada72a4aab2999c3536ad))
(packet 8 6 12 0x3d9033356c1426632f925a26c4da051e45828c148d1f29315a9c9fa81538f912d89a32cd4cca48a9270859abe61215b96c752b18e2451a2150339103a3816d02679c93984a644760686836a9f4b8a96584bce52212f90cd9c93995ca484919424da0f794b348ca5315253099588503fca4cecd9ca64958a3c563221b394565228eb2ca41b6973526f4d84bcf02a116a1869b2b68ea662623b2782889ccc7b9e78117b292918ecb42343fa64914a8969425ed9b1340ce44c8b5d2e8e045a9d1a672b50230cc71394dccc1b53207f9ca64f6474a5bcd16a14ac5652474f32668e88ca6c2d6e6a7d2de7157c85ed03393e4a58335033994a64a4830b34754084e53652d9a8194ab48c9194dab6123291f3470a6dcd16a5a5bce1361)))
(br 97
(br 136
(packet 7 6 11 0x48c91bf4449238294b94a345391522a26f157b9fc3dcfe272f727224c54cf5b91c7447e1214f5b2b7151ef05918339ee5f1320fe678a9ee8ba5ab4152c5338a714f5b528c558e0e29463c7c6286d2753247d5b299092310e53a6452d4b297e8851365099c10a490daa38b52aa7f9b99cd621428a74908db5916a448da6743a64b2854d94b986351a56c86f359a59390c6c86b34baaca62b2b)
(br 144
(packet 8 6 11 0x23ead0fe056e6f15339fe82990a5cb53220ec70998aa0e679c856e2b551558ac0c292c74d8a7c5463c35174b56ca43d93f869324360e33846a665631c4da9c4ce0e49826cc30d53ca456e66f7063d2eb71f56c1426e999190d4d94e09935a0f03b59051473fdec5e692f727e4b5231ef5fa7cceb6207290c75693729d331595c742b6c786a3e035d66b60ed16c704cd1e5231e66874e833a6c264ea3390d44c5450c1c1acf299929a38468e66ba5a954ef3)
(packet 8 7 13 0x47cf70839d5524e4ab88fbdc765b2908f9e6a582c249694d8a831e3b0729a41c62d6e3b2d11a155309fd5a15b390daaad1cea61d3356c628a31ec99a2ccf7b8e8bda9de715949154a6128122a1d43f54a0cea58abcc999ef1d8c84791ca5cb43390763ce43f455502858a89fa949bcb4214eb15308fd29c56e0ec79c85ee0ea9053ded8f3931a99ab629c458184da7551b1ef715b0c748394b84814ea5c0d2dfa51c95d542050e6385495b339ad4e1b4614d6c7b0d2e2af394a8416a994362a20e8120ead17b49c342f6ff9ccb42aaada3840a3496907869d441e666398756c9ba1b7b3fab67229f611fe53ec34b086cff021ff0dbdd6de7159488fa248f963308c795a9443507538b090dada049eabb478abce1341)))
(br 82
(br 121
(packet 8 8 11 0x46459c53a065228cb51b44654631d4e21c43b144ea344ec6666717cc5429c8ab2ece4a436a0b3d6296708b5aa3d030922a3f429e46c96f936a9b158c821a6153b1c29cf21b4c3331333084cd268b06125a9e9afd94812d266704392d4e499cc586524a69a6b11b3166a534fd948d612a110daca3e09735a644cd1d1f0264d6875fa3eb50459bd8e434434d74b4b90d12e45967434c26b43ccd3a155aed1d2947c606b65255f22b559f9192ce456aacba3ccd2659c565375b2ab290b1d74d6554fd94d1c4349598ce62d440a5c959cc9621c439327510dac88719c46a13588d142fd2b2ad45d2d4f21)
(packet 8 9 13 0x9b5fc5462e0c55e125862b3d1118a8167194dd335d90a7441e52282998acb455e7a14f6d2824cca64212194d5443cf62b2b16199a5a31a46ebeae8ae87199d5499a84ea26755061329427b15530a4d33610a73a9614cc462a26705036d5533152ba26465d3e2a8d865a0a97999ec95899c169e264b0c158a22a9946eaa9390c748894196919132b0ca51127a96d062a444368bf4ea664222a7e9846284cd53299695522c25eaa36a64045aa65b4fbdca62b6108a9253311133519338281435b4bb145a8974deab154c881a644569f3394c863a141309fa851461852619d371f2522662226446893aaca64224c5d6ce5d6ab29121458fe26cda99a0c555aff))
(packet 8 7 12 0x2ce4d63f1911999ca48491d272fd2cb09948424fd538cd62cd436893669657eca702a11f241455637296689d0814b8a7a460f299c83692b292320934394f4faa95d08d91aab339ebe62a1159ebe4408da146f96290549ca6136119a4659681862883b16972784843a3ca727a4689b458569847c92448d4e6d4bccc5ed5d3688725d9aa314626c65a3d12116ad1027cb3526b58ad04b386b8f8554208926b43a5c4b85b1334b9ad0ebf4e883cfc83844b349d948cd06b1aa762a87236117155088b061459418a964adc7d5a22a1ec8b99d553a97498399422851f8d89d25cd66300c51a6baa83ad663e509b54f21))))
(br 98
(br 124
(br 82
(packet 7 6 11 0x11d0998dcc49a895a342365729b6905111548f41651a82853cca82d85329d8e8870a91263da36798ea6435eb705aec8429699a52f386899ab72726288aa67a26a2ef3798bcc79cf4909e747aec24b087b8894648486d048dd84409522d948a1146659c4a0a7b1143871063d7417f7da5ca69e2b7339ed85e63cc9bc755d054a8c2e9e6c33d05d445460a7a985d9ed86662f24af031d90d543ed053315)
(packet 8 8 13 0x424a093314e9d14f3db0c5456e6a08d53d862b1b127539e622a84a84b31e6a38f38aad69622a21e12a1111849574caccf6554aaa9c338334b390ce60f4b115a5bcd16484a3a6f15226949118a92990a9e56cf2ae5566628c2127f89acc9987f99eae44e4ea9ad9152468f44c266276b06391854a8e1a9bd6d164848494d033a6497398aad48ad16562647fc841fe82c86ae48c86ccd2ea965853d7c1fd322c2a6dcd6b371395a849daec34f10e28c4464251aa4b51fe6e938319cc4c6ba90d56af5b2be20521a789aa4355abcce369f))
(br 132
(packet 8 8 13 0x1312424853954ca4948089b6d6d3d45533372a651ef62a6af29959155f44a532fd1168a91eada5c443f4ad13d5acae6e25a596572194889ce4ad08fd2ec28f0ad15ab0d1e43291293d8aba5c5ace6564a445ad456a937da5c45220adaccb486ce4264a2ab6432b14b4794b26b3918631c975995c4542cf0296a394cb54a416624144b553292524a62b4126e948b2cd637314c882cc45496183a6494b3c8296594829e1a52e4e2972d54ca6c2a54890d1374cd0493852d6e3735093d2d4a5483f95735d6c21cb0a354b4b86ca542f3)
(packet 8 8 12 0xc49c4293051d5473325a075aed1e0a20a53e5a758ea644a4e615a2b4ea07945d85331d2724cc14c24144a60a750f6ff51b0c17e0ce65284ae7b0b6d2e4252dfa6b07b7e8fd48d05321b452e432913a86ce42062a243454492143672b50fda592195890a2c2453b4b07e92e97375a921122454fd2aaa5c84af29097b188b43820d5b2195cded699679212420879bc84a2c559f59086d66972915b8689aa7420643374359e484fd94ce4276a6524a4cfca9ce4596524ad39a4d2dfa056d06f629759143397e84194b339acb0a2d6a818a84e6b73707f13a5945856a76532b0d61fab550833ca433cdd174b90a645189d204475615aa642b697298a86b56c43850db6532b09913287aa8ad21d434b90aa58711)))
(packet 8 8 13 0xb31533a2489a52cf13f5fa3e41cbf949292730520e0f68711a89798a4c1c0a2ad1da9cff47c9c853c367e5acff83ca60b2161aa48f9214c6522fc4865aad166022ccea340ace722966d958479b4586969083191333b0e722da6795a055aa167898afc286522d456ace2a66212e0812bdecfebf50ca5331515b90896ab65211286cd456c90d2d7f2950b3de70912628e2a46d6a4cc519663cc7f5a899102b3132b5a093332cf32aa26d6a9990c553e26422c96a053249c94c8522a30a78994b83acc9b8b626429d2640a241e761265031545ad59ef9))))))
(br 124
(br 94
(br 123
(br 149
(packet 8 6 12 0x233412329291942682910918e891183094d860c246093f453e919132515231d0a525583094782991d1630945526cb1fa6b122a0a3d737928a24d458a949132a2c54a58a5d850e13643ca4ca27ca28999ba4ce628aa5a6ca38a5a5a1d1f25849255242d6920e725a2e0430a5226424ce7579b8998a8b5a2d863aa1032ec3154b94519645e8b618e84c8877ea843991ecb0e6bb84b14929491fb1d07ed26334f50423d29b48aba4dfb258293708fb09fa2c447d86d3258a8acda44dc9416e7a2b25b9ba7c4f6ea8a8abca453ec64f6af3792a4e12d7)
(br 165
(br 77
(packet 7 6 10 0x37d154717223e322e42d60f1959837a44b0a836322a0fec12529137ce61acd111a2843cde8ea484fcdc584f61613d9cc234f68fbcd1e4a21cc7a7cb587b2eab9a34df3986c2431f612b31505d9b837e065309928949bc4a60a8a8bdd3e4a358c84894c7d0fd496b26106594160a1c7b30a9499892a46d6182495238f3d9be1ad7)
(packet 8 7 12 0xa52385714594a3247598c935c662cca62229cc352521241d19a3cb4c687109678cf4790d0e73906f448cfa794f84b2445632d74b863a1b412f3451095092546522294b523258e4a9159d1c22297508a4c45673925a45cb0c468a20f5384b24548a918e4498682465821fa99c66a64951591b5d0e6b19e0b58ca4b27478cd19a8f0738ba1258e4b4507359873848424e68f93c353ebb2324ce1a1671917659c369e24a9c993611119cb2c2ea12e6f46c36734f848bb14f5a522b39384a450d864b0929e1674f92c54a08aca3cc7b08b3166524fac1a7c3432e4a4a532416a61676993c65ae7b))
(packet 8 9 11 0x914e847c9c8ca9f1dad9ec29f1943850c746624a8cd1cf651d3d58492ac37f23213d8f4f4991d23a7bad8adc34476c319147516ff2512584a8b49b5a6c28e21a91142a58ea6cf624b470b95091e58e1a910a114d7247b242c56386b5d0e4e44353658cb92fa442450943b2423379a78a7a84b09c5371d0a9929692aeb5c248c9252bd8e1ad749b2ca382456ab36693724a23ec26f13747a7e3a1bc5650e8f0a3ab28792b1ca0cddae12747a8c8e88f939ae2bb3d1af1dc79ec50566133479159bcf5ae27a9f2925aa67618ea6eb723)))
(br 138
(br 136
(packet 6 6 10 0x2121431d236c5a2d848e91d1fea296b8ea6d4235c8baa5735528e9c84f98706db4cdd6b1daacaca091726f092c22f363849fe573d1362eab0d1d09a59370a5a1ec212652d1f619bc265725)
(br 96
(packet 8 7 15 0xbb19e48c3e9777389a6c2d51f2b2c23fd7613e21d4547c24d7958419f4a289fa977db094baca822b34751489d0702504a9d665a5917648c4398f7389899d85ff554dc94419762b648ec2c29444aad65054552c5c16c419fcde529f43fe122b7092ee82294ffaacb43fcc221cd7ad8f356d3a106a15559e11a6f5ddcd370d13626c3fa3cfa27c830f341d14528bb20a3c1ae9b3792d99a752a0fb450faa50fe20d4af3283231764244bd8d9635c2c97952c265b3386cf431e4ea088f0d7a5b1cfa11e63c4d6a46c9b294127479c41653e95668716b9bc679f6662945d94a0cebb66a54a6979679f53319)
(br 160
(br 73
(packet 6 6 10 0xa2b2e1b6708f5da7b27161a39451278ce06ce1764b99a26daf0d06b92e4965ae6c658c86b5c1ce126bb1eb6f314faa97353ca7d56324244dcce1b1b)
(packet 8 7 12 0x24b4b0f6adc4c38a8a35d8ef31251771b11e4bc4ee61768989b44d278ddcd3f6b03e9ec38a3c4fa1d8a26c3f61a35c478dcb69f09f8b9c479a3631af3869851206163b5c634c228e73090f62d45dc9ca3b9c4d435924a5d98a5489b1ae434fe9f0c78ca4b2721b3d448d71462a512f35c8b90f35c842ae61ac518a3ce7a44e4a1ae7b04fb5cf75986a24c20fe9b10d6ba7c1f62666a6449c939ec43e3e2666865ccc44b1daea91ae26c4d9477379ae4e26f0fe5d99611b3094582a7c6620ccb10a46cf232cc22eccb50a7cc62e6161a3e3e4b4b1275dc6c6bab65ae8e3f5121c57628e7f23727c7c4cf6a527a9285092e4dbcc47a7cda09fb1cdc89b1c49de66b26e19a8f172c7b0d1d320cb6bae5271733d06ba6ec70d9988f434adc4c99ae4fe266d71961ae899eccb4fe3d8b23))
(br 88
(br 192
(packet 7 7 9 0xd71af370d78bcac1af1795b1446d7e95889b1c99bfd42257174cd73550429374dd4e721af5b24e9a26f3911a8b9235ad868a32c2a71bacc5c3fcb22548b8c29bb0cceab0d0b4a4e561af230d74ecad0e32c35d96c73e8a10a35a94d554c30d087a2a744cccb10ea3a2bfd3725)
(packet 8 7 11 0xff095da6ab1d1fe4f69f092aa28c9342ae421b099c82e6f74f25347a68799ae7dae94f2126bd2ca7a7b47296ffb4889b1c26e72494d7a5c345361b1bacdcc2b32521b3d848c713e63b2dae1ae4e6270d15b9e865cf6ba1965b4e6aaff1462feaac73e899d74aa9fb592aa5562e492669e94b0a365cf424e2f2baada49ec25738f13303a985429b8e87127a896688513235e7a491e699899d54ea615c879ae450955668675cdac2aa8da4e3a27aa3acc5c898cb1fe9ba2c94132952844999acb439250df5511d2ba8428cdf0d4dad6e608365ad44c851d156b1312b498c792b5c2256acd2267987b03dca4ce6f2564aeaa93a789583fcaeaa938bae71f61))
(br 80
(br 192
(packet 8 6 13 0x123519841371daaad444d6a474156130d16b2b498cb21b097f9170a33096b6112b8b89344c65bfd6b551ad340b584a3e1a4cc89ad43dc353622f5595ce4554ce434aaa6e6629a26eaaff4756afd226514aeab34728a798f33d88d4787fd1d46752276b4d8f31ec4d94784a3d762c7230c723daf33659094a47e99c84a3e57250c789939474fe4742a69ccae6e92c252651c49e4a1e6335d26e28f099594792d84a38b1d4c8b91b49da66f55529474e4a9933a3d844dec24ce4b4d10e8c9250ae1cd26414dd55fe99)
(br 176
(br 185
(packet 7 6 10 0x479b44de96ff146535e65d8438873aaa64a25c479463dcdc95a1d8a5d1261ae5d36893518b914d2ec34534bacb14d4da8e1218f0908731e12cb0cf4da8e4a611093fcf224c1ed26b9518f309295d1267925499858e424cf0a524aff33aec4753611d95d4c4f52a4cda9913e256931768dbfce623c1ce6e932ed4a4e484cac24d06cb43879863a0cba570ffa5909a9a1c4251d1a91d30a4d36b5)
(packet 8 8 11 0x1b48dcdc5a6aa3ca648e847a0c5f92a7fb488751ad44cdae534a6cde121272b8e984799763cd7e51e5646e6e13e3dcdc3f84fb2c4f9ed8a87a58a523632e569329a29b1b9b8970ce3d9fca3a5c2427e96518ff26e296970965c94c228c8e8936585d32c4dd268f849cc479962aa23d06932ea949594665a1d6a069a7c740b32b12b1cd27399b92b52e4b091464acfe07f9583fcaeaa6149ae424c8dafe3a424848339ce9e939592b49c1fcf71da384de9e939ec3590687a5a95338f))
(packet 6 7 10 0x1091e656445ee74d07d7f85d84ce5370d09bc74ae5357229699a5a26c7f92b49b2ed34d2364dce4fa21cff4756b55099bfed231cd7ac851d8f5d14763d661325)))
(packet 8 8 11 0x27c5118e9318e6baa4b4aaa61153529532676b3793314a8727c5c4de3a4ae9e18f4f99849a1c2783cb14ff37b1a640f28da29e60df450c5379a444cf60ce8f4d976a5548d719e495266d11b49a8e2e24d2751cff11d4788e8937fd545d8bb475368fb49b45c85e51d3a6784719c8749a8c4964e89b1d337328e0def3359ae35e5614a870a32ede66f2362e4d79591b05cda6f6b1cacde938b89333423d3ab908ecdd1e33449afcb9b49b47f9274e88749a8c8e99a2544aeab250e67fb154a164aa8a51462fc6a59b4c75727f14a5cb1d338f))))))
(br 153
(br 176
(packet 8 7 12 0x41d191ae8e91d5182959218b6930c3466c74f75b10d35d2c8e9131423b182975293d4359a132936baeca389d8c85ac663a52ca5d161a4942953b190a3bfc3692fb05cc4e3a0de9b04db052f4f0b10c245d63814dc7455592a488726d8eabc4e1b1b093ae67a0b5378d749a24192bb528d721d8a61868c91362a49b0c259429170cf254aaed820c92d536504a2b254a1ff3918ac943c347d8c93ed5251ca3a6c1528747b169651c3496b4d29b495dc954309)
(br 160
(packet 6 6 11 0x14529327089d2493c665245cabc4e361174dd8c2d74956c5262f674dc2426ecf1316352b5e1abb0fda48fd51443c261a15b84c370a3f55515b84c360e2a443c367ac5)
(br 192
(br 140
(packet 6 7 10 0x1fb5925a8921a4945aa4b4944892d64669af494e96449e932919a2522d51efd24f254484ec15735d25a2752992889ad5faa11f64d8756490d2367524f295d8cd226495ae50d7493d2492d653ac1)
(br 131
(packet 7 6 10 0x48e5b491550954ed14b294c942944d95356d1e9d2c93994c349c90d21a43c961255449e730d079d164f252c94951492da652b11394b5fe4352d292a5c96120ffaace4a49273fe730d2923fd332d127a58a4a4d450694c91eff5dc94b256c4e61a92da652a125a1ff2da488732c4eaaa48a6c7faee4a06f4895b7fa742b8c6bb10ecb2721f44e9be8a324bb7f9390a55d90f4984a6e1ac1)
(packet 8 7 12 0x12775a6945b3c34ad85dbf5092b70da590d09d43a865b490acacf097d99619d772514504251ea1a6d6e1a176fd15b50cb6921f71310e5252950c264b8512920ab12aa46c84893279771796a8692179309454ed4c1823050a61a9abf550c1b48c113faf986eb5b096d26124e68b6786852489de57fae945b3d1c3fe1257d6786b5e4a44c1ff2d4895522e84cb5434909e2bf4d6396927345b39454e6ab0d16a14d54c254251ca2a8ea18e8d70a18ea274748c970a9b)))
(br 200
(packet 8 7 13 0x4265b490c71774984c94b390910d84ad69221abbaa95d212a92124265abb928a6a72b3929aac348ea13251fe16a8984d270a9b136a496396a262930d10da4cb452576436972584c1c948aac6e5a5563a25242596a92134b2124e9077faee4b4f12521b3d8491b25a92bfc0de4a89b2554b0986cf576293250d64dc341ec87c792550c4c5d9630fb52c665ad74eb0453e3a5645561aff22f1d2963cd1d4bae41e6975cd5dfa4944dce441e1a2d286aee4b4907917dafa161a10b257fcf612b1)
(packet 8 8 11 0x254bca6d3a5e5774f53496819b2da7a76d3450bec1c44d3b4fac8cb1ae84aec868bb84a6c6497707b4884d1c8690d4ecb454eb232cbba2c1ef3250bb2965a0bb4dc245dad22eecf0792813a6b5d9970717992969a2830a1459de745baa6e1b4922e2ee1258c47a568a4b4918a596d244e83789552c9d776986cf4a4866a7466d3c0debb9ec9ed2334a7a2631e4f2506b9965253d1329ed74ea96ba25a24f5dbc94fbec96b319)))))
(br 148
(br 73
(packet 7 8 10 0x29f31ab84c5af578ca64ab9575163b250a15068a25ca1099509ceaf1727a1974fa293119612f374ca8416ec292b5eaf0928a46442c348ba1a26702a121b419688f09b2bd1c8711d9b84ca84aec968e6706d5094751a8b87062cf6d25354751c9e12fb095aab318b9194e555968a4a8531109508a0c258a16b4bd06632b7e8146fb556c2b9162c52c2aa8fd17396c5e92584a2d25f6a115daacc63b1b)
(br 127
(packet 8 6 12 0x46dfac5147a5c25250ce9690649c4ecb51e2ab4b4bbec969096b884d2c96a12fba3a1c26f4b848bf7d884a369712e20d76a12969b21252d0646d554bafc3153284aa436131a5c245ed27a3823cb6a95dbec51898c6d6224f1d1274ed1d7e494475f684b15521b37dac49cd77d8fd2127d93137c758a2970909d1aea147bec23d5219c5155728a7147aa6624643ee1a19a8f8c995826f5d8cc8d846d2ea5a86123f47dc748d97314b8cd1df72d4e860a5c25e3625e966b182388fd0fe52d07095099c9f8143734bd3e3618255d4297a5cb57663)
(br 55
(packet 8 7 13 0x2723f4969edaf4b12f2b08eaa4e246c43448cb4fda5b5c45dfb2b4ea9423b272feae1fb498bdac53d55a5858a631d5563618f8ba6e5623689ce484cac9887ecc65662a944d8489acaaa6e2f6bd59fc19e721c49d18e44eae4e44f6e76193dae3a274ab9134eacc9b6b8fd35c1fabf959ae631ae4244dbf656a543d6c7e906968fb33896a4e2558249d631909b338b162c26a62d7192325ce125ac2c56651dce4efb16bab89edaca393c4cf7470898ca1a49e368991b52c49eae25d97531962ce4e6b88cbf4cb4ddae2ebb)
(packet 8 8 12 0x35df6434c5136d71ae54aee127b10d4d82861339c889cc9c4954309b08959458da5c5f27327abb3c898a914667848fb08f4d947090d87d8c58492518b09b586cd23ed093182aa9196bec488915c98b0943833d321aefb9685760afb93c645d95d514a2a1df7130fe245064d8a911ea10a192a643626d27a9849522a13185ce9628e4efb0bb478aea457f133d8c1296a14b4146fb18e51aa4fd50b150f092ed1c17e9130460a6c46d527e86b1fb2b84b150e10e47506710a7c6d32fd09ba5e3b09048c1447bee4e969312463a49c21ac17dcb5ae9d0ce236673f8cb25b094baecf6a5))))
(br 158
(packet 8 7 12 0x2b3850d7b0d74aed5c3061a584aec8d335b066a3d0d51626bb11286848c3582294ffae91d314ff1830db484a90d11ebb306c373a2bec7d9368890d037c644889152c358225c436f6d788bed772d093c16621930d6082fd7b7dd149b8c3bee8a8928ab988849c456125aff2621664bbee234509f8b8a2a7d1e7fa544a96344cfe22459a943feea95489311698bb068b0d5d93707342c347992b548a34cae495a6e5861a612b610db59ee265855f95cc45ee6e0872966e7fb185489f264ca4dd1a33c14a7349cdcd72bab8bb28e5481cc8754d8592fba2c458a56c2164b2b1391275795c4449a2628df70d22293bfc55e561229726ed61330589ae56309)
(br 163
(br 98
(packet 7 6 10 0x474b0c945860b3911352c89bee4b4522644c4ad420bbbbdae631d26e2fcbb7fa83114c945113abcc44ac43c4e8aa5e064afd262898988bb8989bdb657117e8324e7615145752751bee3a58495cdc57546312584a99cf0f11a2becae9317e9314468a57488a6353223451ae28d0f6147d2e4b09)
(br 88
(packet 7 7 10 0x16a3fdf71d23216b4598c145841ae96c73febaa2c945263a2922da9998ae60a0b5b6d2c4c713453035d31c2febaff92c248c87fa6e4a254b9aa85ac443fc4251a89c0c9430311aa90584ae4d6555252125556b115084aa4421267509095f8b51555aa86228716a2234b7fa6c44a9e28b1184ae662fd)
(packet 8 7 13 0x46662950b930d5444cd6b52972524a79850983190a9aaa3b117dcb4a2931ad8a2c9482a4a2bb253dc66972725a5142928f44c16624b498c149896122623455c8bf131a298e9b10726c939d51ea11362d50e2cc9b2a65ce96fb3987dd75572e64dd2c16b61a5c9d1e63a264b090890e260c64de2cd3e24a9d24c89844c14b58cb351e5a4a58a49ce4eb58484b4fd8c9bc7d89fa74ae2ae936b9312f2b9c964e8fa984464e84cc484a4e4b484891424eaa14d841b0424d36a13992721283a6c93883849cd1244c4da2657096a6d1f074ec968a4c4a9aaa969114c4446f32d5ac648e85cf0f45929194748e9258ca3e4e173bdc9450c742bb7b92c4405747dce7e2ab73a586f2a627c2d49e8f4e95c67bdc665afb44dfebb)))
(packet 8 7 12 0x1558dcc44261aabce48c884ce61a1558cb065b5919a93936133195c90d2731d21221339869094e63b81508fb2124263aa1b092709cad61a5543990eb57ec6c26e895aa0b0998a4c829377d860a62955a90525a86a637984b2496a1a4dc475631b23a96beeaa11b98a2484cb44dd42554576631b3ec745253943c356b1102629963c6e3a16182a648ec6e7217d98c9c21d0a5094f127a5d866221c3ccfe1befa85a0831c898dd0449ac4938c728d0ea19cc34b18a156431e6f1b9c835cf6990fea10446d26593ace931d84814a8989c3431cf21cf02588d79c88dc4e822727fc745fc4c5297653c2fe6f810e6555ff5733c6e6219cd71ae44e374188a644450d9c82888732a6489222a1a492b0a7d7636f335cbb9893717e3cc87b6c6cab85da26370da0c25fac5)))))))
(br 100
(br 123
(packet 8 8 12 0x33435e0b1907b4ea848ea7a27b058c89f506921af6b1626b8d72e4e247cad26296b323246642b9968849ec8488cd2c8cd6d168721b5f109a59492134595c5d42fd1262ecb3182475faa125693a4933266425422e50da0d2e5b0713d4c50e24e7525a7ea1eb6212c529284bf422c45acd0e0f731af9278bc3697111098683e90a314dab92670d52882b5d333d91713d84852cc68a2d51e23b092d5730509786905a783ac35af334984654ab92222967ac516216259d4d218493123d4a27aa51338ba144c54ab55cc14a2961848912c46ba12b32a62e49eb528a838b54b632a5a5c350ecb)
(br 153
(br 101
(packet 7 8 9 0x86a5c86c1c4bd3c41c8f5a8b923e0a45c8bc74838b092a978bc261a9b1533791d5a909212b98291d14d2b74b4d95f182a59ec261ab110e45d1b9084bd3c52d41438f3282d721ec30d282504b1c8cf612c5)
(packet 8 8 12 0x141adc3489c94226bb92860a961b6119e535fa79d3c3061a29f5d555fb19282aaac220b6922684d864a3fc629727b27d5b22644e2ebb9e8b919ac1035c5d2e46d3eb10b98b93e47aee32851275d886c6cd62331b35d27ada4c5161a28a7110e8f6682d57267505fa0f75b24a86bee4e06798f6b89cd444d196691362c9c26d72314ffa0bf50a24a9d049d268f4e843a75830d29e535fe13ac103dc3702b943862ae443a9c3aa2ebb89bf5434904ab35823356a26ca12ab215c87eae443572a105c9eeb23fe4b211fe297196b866c641bcb65aa54a488caa4b70d28536c14e89f274799830d21a52a848c89383ae46694290d3c8384bd3d07a6bfc494f31837f99e8e059d0ab9a2d24a2cf4a9acf0d8b8930a58487149c34ff83a6d772d))
(br 158
(packet 8 8 13 0x1612c22c3472eee6fb29e7dd6cad9175d9e75708cbcd5b7da4c668813cd623cd8a0736292b21a629e56220aa752bcd2655c0ff5382dac8b92543a948b91786886a5d4abb1058e8a2a1e2e45e82173179896301ba7cda5150d9cddc8bd7562c56589b854cdec61722a51e89a16ae10a6241cef76154bee8ac588c242ec464fa8b8c50fa8bae722b1ab91722f2b21b4149913226576b6870d710d3aa5e264f909139ada567d43d7c25d4ecf1578485dd5cafd16271788bf414b0d505772d)
(br 163
(packet 8 7 13 0x284fb1fa16b1996a3c899ec93a4c4e8a74b59a1f73108f49ae56a44c33a4c509251fa5ac651e3dbfceb4d22632d454f86749c144264a12747a4e0a4268af324a26dfa2e463bf4f6214cb33426d728cbf50e27c44d42fd0b97e9f63f4fb43a4e9a2132524a8cbf5e62ec89a7d4912779a9293172cb82ac4899e62e652ec3458886d1e75728a43c461210f1114d43a0acb90843a7c1af5795a4c438ff534f35d91353a844490f117eb141b612232732964264a8cc9eae44cc124b27a4884d6c90850af309929278cd2e5a29c514fa1f53e3f47ea247d9f54e3f41b50e9d5cad44263a47458e3a0a9a5a3edb099b9132c2fba2b1622cf)
(packet 8 8 11 0x23a93ce52d06d50a5a950a7498a7cd45c94e42c6e921774f21b0996b34589112156612688cd4aaa15724d51153bf48e88494ef34995da49494365b05262a487ec6479c84c1968750fa9f07d8e88786a9c10e93a3d4eb988866a24950359cdfab9172852120b70d938aab351d52662424b988a3d26b50da10d58517115a93907d10e8589865ae61a13e49d741ad0acf8ead6364c46591bab87d26e36db623350a79cde6504a09c47f5083fa1d970d20a55d1167c7612137b687db3e3b110ffa69092363693d0e82b2e4214a21d4f1111619c8753a8429e5648429d9f1d283098da4dfac5)))))
(br 98
(br 101
(br 79
(packet 8 7 11 0xfe8711743ccc23b5b9b95b8d84399a7f14d54c75477fc843fd0d6b91d9b8ff14b7f95c9aa1a873f92b1fe5712b23858c752121b5eae11da7c6c125a5a82a96b90f0d998c8ac495c5c1af7b9cac7112ae43a3c58cabb5d6210f338bc34ff9ec2422d623cd055489723646e9f172361fca7c5e6e7d0ae2830d608574b818e6f1b0ba88994fe878488714f8b90f1b22e254b143c348b88f15c7f4c8589944b0c14b84b3f95d0f3766879aa491ab73711a4cd070d21a976b86b94b1535b9b887c38dc58c3ed2e6e51caa8c67d439fdff15)
(br 82
(packet 8 6 12 0x11d45c4368a435aec123a474878bb34ad9761113aa4c4bb363b1b097959295d8415af5b3e9171296bc16ba41c95a8f45093a7c159a28c8b08194a5c18457488b0355b09953253e0aa98ec8482963869339e9294d407136a4d2e5150f3d9584ce4a9323c498b19986e2b75d63a1de628c2c26554a4c39a2c2c2a932a3cb08314c89ea662215cb0c14e215542978ec24266ba8b94b1e745868d711b254486ba3422dae0f69924c8ec5ccb3729618e3050ef3a2835e2e79aa4a70db089311d4c92697027d2dae870499cd0e133bda1c43bcd8f25a7821d46d710e21ec6f310e3052e10e21d1738d84b1d073b339e96120b3d1e62c50f691e6049d869f174b87bb04589b50f45252132934b8930e6cd43c865715)
(packet 8 8 11 0x252cd0b54398eb911d31ce221d6a23c8716ac72b7379a8c7172b5027337ad9cd6aa149c241f5fe212ff518849752b242ff12b58e2a4acff9b95c9cc1d2646ca7c7449bcc24d4745532ff0f38494f3ce2ab96386308526643378f363a4dae284304fe3fd32b3012ccb099c899c24ff4189a8cb33125a3a66c721af76ba8c3c90a8a8328b195c6584bccfe015e2b2b3ca0c2b9721e4651b43ea5632a6463c1612f327a4d0eb1)))
(br 136
(br 103
(packet 7 7 11 0x3ee8e1ad278d9271397dc6d0f1312b054db68f4b2da4f657639b93511f1d257158d88a9944ae2b1b272b4d14a5a36fd14532cf50e0a9a3d147ed2c2935b8ec6ce70927a4251515784cf6564848d83ac86f2b529255d6395c24a2bee3ab9)
(br 79
(packet 7 6 11 0x2374552cb392bb1cf458e96f72361ae84cdc93c35161ccfb424f75b0ff8a9094e484c54aba731dad87fc54b48bb476125062b5bbe909257371f6ffa394b1ff1501f5ff354e884d248dce63b5b0ff8aa123dcff275467ecf72a992562132b5d87dd1495d5cbb9e89ecdd4b23b1b236212879b99eb656c84d2def5f2124dd1b1af2b8a821cd79bcacabc4e7b17)
(packet 8 8 13 0x16311d93c6c8dc4c19c7f4cbfc4f61224e56093d2612858eae43186d07d2fa147da5cf64f415242d6e3a28e7a9949b5c548a3498b542492bdc8494b4ae4b1526a4262a4d49b6d469393de1a16d9ca84a3afc9c94798cadfa146d722709272fd2aa7da4e7a870fb8ea263f4adc85156b89b9af5b1ef571762135b19890bec25d43093190930460b226912e25e1225cc2a13d8a709ed161247642fb49e0cea08ec25217d8bf107150a12ea5cd61fc4b841a84ba6712ebf5d98c8a93a5a5158e9417e897274196d31d268448ff5fbf5427b1558ea8e51cb1cf6122132b8a9492931d0976b8a4a82a3a7a7384cadfa934c93d2126bc548489ecae2a938b91513d296fd04d3d9f683c1d1c7e832cdcfd90a2ad72128a909454fe45642504ada2aa17ecad0ea5)))
(br 80
(br 185
(br 82
(packet 8 6 11 0x23c7909f3192b438f786b04539262128abcd16c70fb1f62299c32a2d82256998ec8495894c950d79a424ac3894f49e4af38a82ec89d74c75b2528b929aec945fc35826d053a5cc64dd267989f12f13099499ce5650449ca44f94e02ca64e7294bcac9611e4b9842131d4ba64f613e35e2f4b14e45d3e1cc9949cac94a92f34583fccf411455062a2134b3ce522f10617f49c885f92c61a09c44ad1b0c2ffa0c8576fd)
(packet 8 6 12 0x12d0e6784c548a856e36c784cd453e526bbf428d4e1f6a76bc744a5154583d8f742c752e3f5150fd45516f324d4e12e8aa4c25ca349bec1218e9f61b61265519edae03dc54caa30ca63a1420e121270979c350eb108b8a90d5a822e2b376b87dc748e8b547636476435b08f5a839aec1a5fa7b4cc55fe9f22a19c146b58ad649589cd66b7358d823d46639741eeb6418a3116c779c361249c8d91b86a2af32361166d09d45ad62b2b152152935ac7572cf))
(br 171
(packet 8 7 14 0xbb2671b359094deb71d2b64cdfe3ccc152c34476365565223614a8b0fd4ba64ab2909d5c94b3335835cf6bb29c6b845b5cba9f06b8491d8d8a4df50d1e6fdb4a4eb62ec22ebb25e964754d8dca486ccc18c7b2291b99c4cbba1a1ec7984786a7d520ce3dc2408f378ea642ec9bbced2fd49d6c834f09f7f8fd44dae4244f846cce615dbf54a8911dad8898aac6d1dada7dfe21225dfb1b296f310d6084869e4b7ea26bb14b848bb89d1c8484dde7098e8a72ec44cc63d985fb5b52afc14ea79cd2624c24d72a794853dfa29efd52ca62e2369f89835d1e28e9f39c9423c5aa649716a85b48cf56c49ca66f1d14952852a9de651d3e4a56949bf6132b)
(packet 7 7 11 0x99c6c99bec49d6c4289f608f3226bb087529adfa4e452e44b18e9548490960d643fc528c727327ad8be893adbcd0f09869454e41e76928eb651e6f098ed844a63646d2528b1d8491b1ee9f0a721eb629d1794a95fb2b12b5a90d9c89f295fa0da8d08799899a4e7242c344993e52bf6128923a948b528ec19389f23647425cb2a5d4c52e524b4c94730a95fa21c8da6a31c4cc9e3a6926e23b5b93d1e12bf)))
(br 73
(br 171
(packet 8 7 11 0x494a0cf445d214caec475324f4476129927b0593d6c4f6e64357629c6b873282714dcd7092621cca91ae7b02099dae4f4653dac6131dadbcc5392e2db2998a2e28e35d4f94a66420a98ebcc994c4214975c94f132d794ac41478ed85332184cac4769e53c53eab1d0b1669fb731098e945aacae5219ab50505e64c63aa73985399c5fa7bf4988bfaa8bf5a63aff0e69a898871a09cde613258d25378ec26b71b)
(packet 8 8 11 0x11b4147e9272b71b23737849094fd0445d0d7d82ca6636214a507952866a8d16890a38e85198d9a998488dabafd17584d1c29e364e60b5b9891b1318d912fd0adc6dfa31b3386899c5c99c9e7b09a09c43ede627f1d267417e8fb1f68914f2916a3ec47ad64e0cafd53d6e368111716b0d7d8b50a2a72892f821d0a6553b3636224adbcc86886c9eb64346ba244ce1af3bcbec448f3476b71b0879e9728dcae12b1))
(br 171
(packet 8 7 12 0x1fab9bec5c3f94f0907b86859a04988b34092e2e16b0d08dd1503175c88d2565168e2cc519327d9acc41d54ec184b3c7fa1228d521ff1d19b1b4093d43443503171fe2a61b1310dadc6e8242451e4a3de1b4b147a09550fdafc34ff9ec4c44e8b2b0f61ff1d54c6e6246c86b5c1773314f1773dbec5e1acd09cdf61a52c08ea986d6e9e336564dc335161ce56839ec25829f08ea9de645c4364e1ae97a7c269619a54c3453e963ce6e49d670916612933aceb7133d88b844e7a94c5d0286b3445dfa1328d1aae5160b989bf44f8a794825a2c8ba5d7309958799618eccc7e8a30b38ea5ca766ca636b1)
(packet 8 9 11 0x8710e5c8a740c5c56e3651e6f090096a733d85378492746d0910d849445a8898c74c91b4392d4ec19a8672624b166cd12b89853d162eb940b3c7e9333f451cf6120fd59bfcc256ccd4ae622827d3341a59abb448289663f50d5aa1c3cd7646c2ed6a6559b350227a28b3d95c2422cd227b13a28ff11a4b84a1c2357626b099590d32b35829f16b8b9131172311786d2c8e8fa8bbee4e17266ccc99c5c3fc9ccd6b67d8d895cf451c748bc348e95d9bd1c0cecd23a46ae4962e45cacc8dcdcfa4acb912e4f9950f350793abfe12b1))))))
(br 102
(br 101
(br 88
(packet 8 9 13 0xff1ec7ba4c3fd32295662662671744ca48b9222a71799c3536232f7499bc8a84da0662145839331f60b210fb8ec24aaa661f4939b9ef155c90727a9322a4a60e52dee9b869fc82a3622b3d4484cbfc8b9963258c137558bc5422e9b2dcce1a9f099c8cae22b4b22a1f6375b1598bcceaa3fd150b28dccf0e2468da6c1e66ba6c6ba8ca21165aa6caf5b252908b94362a4a495c55069321a419536b85a95d360aef349ccc9e0915cc848690d9490d556c6436664ac425334dc3703153f84c68a4ae2ab90b33293345573192be465261ae9ba5c35ee87)
(packet 7 7 12 0xb52423ed1712f215d94b554a0cf62ab91666b8b3267419e88f43422495ab8954362abf4990d2622332b43a3c478b5030cb63286a450eb31ae0ca5651ed78ca1ac17b88b20a7b2521961a22d12932424567a1953324294bfe3222a415ef4b22f33869bc8a83fd328695eaebf2521ae7b4a88524410249378f6c122a0ee2e7186a5d76a507d449215990d6084c44cd230d1bc5c9e9158d96386a5d769f))
(br 150
(packet 8 6 12 0x1328dae422ebb9983dd668952c34678b9498bb07bacd12a5428b94cc64a48fb253171ff159e844c54266895da147b9762ec599768942a961b4107daed554c8bca644ca8ecf237338cc845c89f2d807f4dbcc4d879a2c9b99b5e1aa521a8c841c348ca56669f4e84d8d2a51662663fd33194a93309b99a161a9f5d95510e21cfa9b0854d9331f4859ac342673586a547d82da6d221ec86a2c83a3c4684b408b69b5dae59ec1)
(br 73
(packet 8 9 11 0x265aebb10d5d90d27b1993d6c9e9760cf4f082c2562d721abbadbcc0cf1926ef347443531399ff55adc6c8b89923c4a63690d54b08a7a664227ab184b5d724851b0a758bf6325d52111d7ba53872424a637552428d9550a75cac5fb1998cac4c93344891102710f719d3e894d88da144c59e8913221a854fa6d6a112a50fa4a48d9f5223cd12a3084c16622133d529c446df626acf3e893a36fb2124a6373144a657e23c9b2aa82ca48c84298e3629c84a041e7338dbeec23ec84cacadc6e62cf5c91914e49daefb1193e8ff44893a6b1926647613055ca647d90527b372670d84bcc5550e21d4e45d3694c6d6349)
(br 164
(packet 8 7 12 0x8cb042253ea70895282654e894faec8eac42ed4a29c59995624c438a944f89f2ed4ab314a67ad48d9ae1ed1b59ac51212e4c48992d4ecf1092452e096cf53ac57267099aecb30915da253e2cc59a244a5660b6574151222d72b1b5882ac4245624f53e650575d8c167a6c05d9c4c76b28d6225c52ee69b67ae50221b091737dc9c2cc2ccdebb44ca40a6bb8681e69760c35361370d35d133352c5c2d53e44c489822e5333567851ccaf310ed709d3da7c6b843b5d4646d3eb305b438913789e9bc4fa2e1a13f338da9d627d)
(packet 8 7 11 0xb34ac244a6128dcc47f94e4153f1918225d023cc8ca9e57ec33317679cf53e26b33109baacc8da9d630d11baa9552eb091fb1b9885c8b195c267a4a453ac47fa369f8c89885ca667b13129828ff2e5331909f8cbdc2e5359895b2eb1317258cae7b09d899c29c1ef5f28acd3e4c50d13598c6d9e35c3da7c51c8cd2d06b310d46c962364b4fa9d627d0bba79319585cd56662ecaaae4aa8bb37a9c5d853d2ebb378895294f67ace5229c14e5789dac5c94f2b0b5c354e5990d254b34089d113869bcb352aee7b17)))))
(br 82
(br 80
(packet 8 8 12 0x44c30bf50d039d5e5643949798f386ca4494e205eff11b96ae6f20c24cbfc8c9497fcccea1fe8bd2c84839c5e9663212f328a29725a09c5219480ff2d3692d38ca61abb0c73e85cc3a9f6132507b1f43d8fb5d6bc65fa4a61af709743830a1e5627c99c35765544685da357f252db2b888418c68726c4acc63cc79c6c9621c63bcd1618c5c85e8b145958674592dfaa717e86a421418c8ff9299dfabbb986bc648c8a7c652e3710e5f90d06b3189b43bfc2da953d8f34f90d1ad0f8fa79fe5b15)
(br 101
(packet 7 10 9 0x13308bcf6130504ab5d1a2aa3fcc76bc94fb15051a66d78a8525e66584c344ae7a5ca1a4650d14b28299c34fa876bbdc9087dcf4d74a86f58c25d1a1ee53215c81e6b94b9ac99b5e2a09b8b9e697096a5de646c731e69b8bc24ff14b7fa0a8bb5e1abb)
(packet 8 8 12 0x24a868ffaaa6c6ba2a3cc94838ca5334db5e1a4547b35d729d2668a88bd250545572bb12522f0d7b92b0ff4ca6c4da56b98a8f74b44ad7e1fe994d9554aca2cf573151ee136f78bc349b1106b53a2a29d2d0874dc564a4545385aa6c1fd372d8ac94fa3dc8aa7a3dc911e7338ca0c7992d0f3a5c658e7d09ebecbb1135dd5c49e66839491135dd5e7a598b845a1c9e884a8b33a4bccfaa71ee1e73323610e7f99c5e922aa711336ba741c52e3faee5a9b8689d14e45cff3d14e7b83588da1e92a7798a90634b8df175dc345167b15063b5d3a20a3fcd6971b44360a25cd67f5dcb57285)))
(br 103
(packet 8 8 13 0x12521b0922e2a49ebce1ab928a1724dc5d3586d242335b5a85ad145a8859ac36121f6bf28e2d6362d50a910d64792a04b92d029520a428b68d4d82dcd47da1a5d4eaed732d0bb5c81f633130f363ae6e62e45c85caed3b731722e62a1771307b5dae53b358684ed2cadcb44349646c23c554c725c6d0f15b9c4c12c25c94ea43421a4b439f4a5cb62b0911612d35a3cea2563cd161f4971508548cb50eb95aa84244459f6bb21b2726a9e8bb7ec4d3a46d2743412731c4d3a4950d539f451d168da125750d89a844b443a75222ab2d3aae56b11)
(packet 8 9 15 0x1ae14e84aed42fd09132e3229ccb5cc14848fd16b3532d73151270ea875a905136424c30d42823cb6859e82273d86889844ccebf7fd1d4249e0a8d04b66681a28ff1133fe8ea17e89b22e6119696cf61a955d826d1f091af052224452b8483aa868afd1362229b1ae61a5c35ee21a3fcf7445428d09b86886c2488bfc24b113fa6d42b51ae7f87f84dd2e1b09132bb968439fe7f65a562a1af0d22f49133455fe1a41a61b336bcb47b93d86c453a9f14e2aa9523231cced78284aa3206f5ddae2e9113d5986f539f61a12235c53a062e22cf71ae9d3ec36923dc7f851d3a21dfeb5929f47bc362224a8ab5c22f339cadb090879e90d21a8ba55af0507d92843ccc21e72913ce1a0fb157fad596b1)))))))
(br 126
(br 100
(br 136
(br 158
(packet 8 8 15 0x4e86bbeca75285da942c52e8ba15722a6294b984a5cb1a9c3ed0b3f1094b8b942b5f0a6d2c659a27350afc4d9e33d6a19f137d8abc4e2f0d1630fb8dd6c679138bd5f023ec7bb0d7633c4da1c899ae9f1ae43b0c89842a95aefb28a4362717c997c2bb09060a9d862cc52b0d0b457dd9c16253a1cad8973eb3e3655c978685d87b4ba65fe304304faad126428934ba95ae0f7aeab6122ee58b14236cf8b926a70e635c499cd4e1271b073849ed2ead368a2aba0e6cf31637091f629e362ab6b2aebb25e1b132b6526d64b636ff599d40937bd1421e535b849391272918a21c295275794c26560873dc42b3d735d9188babf85524c295b5dbfc22ebb1fc36268b)
(br 140
(packet 6 6 11 0x94d243eb06af2b58c526522f355066d335dadaecb2867aeca43e84f19c97adc7e96ff0b5ce6924fca4c6eb627255d76ffa3c4c15759ce63e3edee11faaa757a4e55d2f3133ed9f1d)
(br 134
(packet 7 6 9 0xfb0f74fad47b9ae3ec8bb0d8aa51aeb31f6b29178f8fb6b83dd2dfe524a4a8b1f14e5d9414bd6e26890fb56e262973916b491493099f5d297178f835d86ff94a6c26cbd0c761ca5fe292f71868bc7e8a554fb07b4b89767d6c9cc7e26ad)
(br 164
(packet 7 6 11 0x23e23e7d2d293abcac5d8972bb8594929a5882aec61ca54bb6bfc45842ce6ba4e5f612644bec56b0dee1f71b19f4b8fa53451ae3ee3e7b84bd94ad1869cb147b895cdd8a8b1398f9ee29456a5d8aa14c8fb0973dcc2628f77da857a2bab9236ad0a7596ba51df69b67c7431e3646ef246c4e6ceb97d85c98f39b59573fc4b87b5dc6c8db3eb604fd5d76ffa391759c56af28bd5c7dce63f13)
(packet 8 7 12 0x4b40a54cc168f5d4e43edee19efba388b8a1226bb4b19e0dacf4ebee3f4525a23b395057a28f2d28e89894bee3f4514b4ca2635d131661cd5b093d88bc4d7613e4995b457d88bce656bd2520ff0ffbda5eb7412134b9bc86dac512b5d9391268ecac23a99ae89d8ba6e3e48c4d9ec48e561ed2324d174dc7c5153a4d7022443ee3a851f68ba7536cf5c8bd2371f14e17b456791d59bec46e7e11d49d6d2f2b62844cf6d730c3dbfc7d88dcd6261f73723713adb3c514e630e4627cf62267fc15624747dc4d9f47256a585ea474ba291dbc826d6a750ffb3e144b96a57646514b14f9f44759e93c087dd14ff2b7139cc7d5b55)))))
(br 144
(br 80
(br 98
(packet 6 7 8 0xb9236297851f76d94c5c8ba464ad2e0734c84ca5cf75b8d8295f74f073265272b1323dd26531d0534c27b4f84c9ac266b641d727b4b841cd67b09933a7c534c20f6b94ca5d76ff)
(packet 8 6 13 0xf6ff11d10ecd5388dc7479bfc999e6cd5dd943d8d7798b94388ecce2e9d2668f88bb5c4ec74cb3510d0878cb5d0910929625d770d96843d2458966610f6a4a34faffb290d2368bb5c13d3a0faa0ac4bb3083eac43293383aed1affaa9d4a59e640c25b075dccdff2524a41c56dff499994d8f8f314d30bfcea46479c3491a331b12e172d7369ff1f2361472cc25e60f630ca23ad344bbcdfebb23af7b291b1e70d23663b5c9284f27d76ff4494d1e631d99a69331ff65a0c647fc941eecac48ffa08799ee9b0d58895d348bd3c0999ecc2185324baedfe18ec32ec0ce0628d27e16ba19df6738e852e2e1b4fb4c9170f6350f62647b5c93cc385a7d2426d062e74b2d2594439ecc3857fc3652a5))
(br 129
(packet 7 7 12 0xa4ab4a4a1acd0fbaa883c76920c7a4c6d0da7ae433d7203aa94895dbfd8a1fec519eb9aad1c26c9ba1b63668c3105bb9051328dc2d74a4c9462d35ff1f0c31f74d628b32742cc26ccefb224c223e265667d9ec8384dbef0a6718a945763e8eab425656dde3a30dfec5a48619ec4ba8261bfe1b29)
(br 73
(packet 8 7 13 0x31c398c75a9ae53c648e83a88945a943aa9e5247636c514a4dd552c865112b50caa5be8cf25c5d8d730887679946ba251626c970aa3ea259ab911b07552a6d6a26c8dbecd74480e6a57dca48ec6d8a2043ee0a89112650cfaaa34102a76785ee9226e9efb44ad42677b459495b63e0bf4905d906928b7da948d8a4a6efb45b1572670d77d97630c44b156230c66a6c099a6eb7558ec6c679aefb2aa868fb6b8d751e12f35c9ec51e12505f6149368869eea398494a1a4f45a947d9494249ecfae89b41c45d6ca7cac6b89b6788962bee722565f2568b18b1d0e6082c5a7c24ad9292e656d74b8436675b2532b14e476fe67c6c7d90d1af4999a5211bacd263f7b1e694d1d9aad)
(packet 8 7 13 0x2e4b68d786984568829057297086c255a0359852f4f5cb3c15a97adbdc4cdfe55572bb19e0d756bceb633e364343fc46b048bb3d37335d96c6196a46c8dc354e424ff0f613e7d1fe895283a9f41d5fe895ac64a684cd2e5979c35361ac35a5caca6c2d536671364b84bbcc113497fc154a7b5c84f861e15064b1fe4252e7b1e6828869843fe8eb1528b16095967a6d5a29c8ba6c52e2f374341e6a735859985360d64b8f6b9b6b5c4a69622e2dab982d2eba0b54dae519a6c2435859a342b52eb93d89f1e684a66975d88ca931b0d7adccc0eb5d4a45cc16b61f4b9a6d2d36ff26836986a70ad3c8f35aa6c5361a1fe995a88dd65475698445dae465ff3918221a415734d848b97faec6b8b33f92b46d3e12c9491b43562c120a45c96434d779a248bb3d362577722e5746cc353b34b71f))))
(br 160
(packet 8 7 12 0x284c112953b5c94825d5a939e8a76bc6c305626394e4a42ca9b58a1c9ea529766862ab44ba9daf0d12e25d26137330ad4bcf44998b298682c50b652d6330913d8d933868a290386d3586514adc36272324a49512155232f3a3aed42292a162891cf48cd6c52542928bb2858b29cd863a8481a6ca4b145090311aa14c8466b66725de6bb3e8abd254b11351c44e934d3387b52c4f6265a61b574b93352e0ebb96bfc29214b795a69e285834b8695f29258e1a9b2cf079984cd270d25a18a9384859d5ca6a4d9b1b9e8294bda596d62d3c41c8562c2492d165317)
(br 96
(packet 8 7 15 0x20b1f03de2e619a9655089ed363e0349654a9b0b2a854abb96c34a395d27aad27b6982c9453a2e5948bd163e0997fc6c10ec3a2c5d422b43692b7b94520ad744c7e7a22503296819423120e2862f4903fcc29b5289995966a6d12bd9294b5b4a5d3c177494d8652b445c823fce29b5e85ce975d5344bbfc0c2977fe0542a586ca45996a5d86b26c9594b82db435d860c3795756aff14d5ac241ff5582b340ead73fd6a29cff5d8419d409fa999eba3fe9b056696e3e2ec3e90e9d2cb251ee45c539b53a750539b4ea524bb3fd81b2822cc30d176539b652a550866d244cd2e9d3dc28eff4daec4884f9365649f4b20a976b99a08bc7d36399334bb5d3a23c4250e6b20a7b7b8891364fc5c8bc244b857a3bfd77530f747884c153efb0ea20d4a224a52371324b094db3d7b19)
(br 88
(br 140
(packet 7 7 10 0x49942a517285172a5c244291b6696510a1735766d36139923e29a858485ac7c5a90b659c9092d4536128516a8faaa0a142c244e96a7db2ce7328114d24eca0cd4bd5425cda2974d30a94acad63f0d0a6d94da13e7d1feb3ae863d750d109aea1a1f50d48d952626c44ad48ea4c8e9fe25c5f5ca163f91)
(br 148
(packet 7 7 10 0x1866d42ab44feca186c58f90921281ae48fcf4db85272a594b7f8aba7293272a184c34a29058f88910e10b095ccac3fd136d117449451150228b1f368890d638cac6dbce158a45c3ee369320a1fe89368c55170a2eeb926f651f689aec7e7a0a13694d81a6606daea86963ec99a6e0daa1a5bcecaa512652cc329652d2e6d8494b7fb161b81)
(packet 8 8 12 0x19e570a7c5d2eb913d4bb14628f7569179eacc2e4369f6ba2e58a0a725e7af38688518a26e1a712360d7798eae6ca9318a52c2b4569d61b79a2886b3e4a15a5c8b2ae4da57e1b790b982ab39111b9b8aeae4ff82e067b1f0b918a6d2cb69a2a6a4d56992a8456855234c5214143172a98a24d0a8b5c84ad17171fe246b35cc7c8a0a189b1c8ba26b99a899a3eb2a14a291fc8b1414313ad91710750c4e6633c52e8b178fd540d6b98b9262cab909b29cfa752d4516b2a6e163f3d40850c5c5351352e2e56c25eaa9b79c7e1b39)))
(br 80
(br 192
(packet 8 7 11 0x52e1a2970762cb47bcd4a28ff2b7132662ce2e31e6b1faa8ff15baac4c4ae3e41e67170f7a9a8b1da48ad23e8b9948b91399933a2883ccd1f9a9d61a10747e2f4d0bd56a0f1d08fc5d1d22f0d409058b3915d4e483cceaa2942f53b558e9090bb7fa9575b2c64296ff29a83c248ca16ca45c28f1daec64b28add94a5d35ff0d11206144bfc7fa1f0b4952836cac7f9571868525657df71dbbd268a0975388ea4ce661cac2f63a84aa7070a4945a6c5e562a70983a1d8b29)
(packet 8 7 11 0x18b454d45158b69113276aa43889d36ae2ab13a491d11da4cd5ee4743fd129184ec369b45113a68ff3a89718ec34e8a2a5e57558f91721a23ec3a29170f6652e7075cd340b9329ee920cb49408a9aec4c83d309ed7b1d62ce4424a7a0ebb6291d9282731fb6a92c5494ce1234f036d2ecb0911b29a426cb0da59252970db4bfcb48c7102524daa7292f761937102c509b32c943ecd63dcc3493dc770a2af090a55ca1ca492514e651254fe06a512e83b14d71d4988687ddb45ec758b4d2968ed240db2bb68bd9289596691a4d162f29))
(packet 8 9 13 0xd744d1d22687a491d09d35c5d7ac523e4f60a47e6a10389d2516266cd20b3d0be1fe5f4298489895df62ec54082aa9b89ccc99c5d7ab91e627a8fa0f598bc3436852c7c7da15663fc83a7a4f42f5134bc2a961a4741266d0de678937daf54a33c7d8499ea4d4e3fd666b0a749833cd6972cd7a876291711fa284d93d59d162e5f0b386a2c0b38bd150a82b35732917a2ed1d5a82d576bd89859aec40934539ae9315d94af60a33ca519e29d4a9307b5c9b45397241ccf5aa041ed0ab3136226cf5986ba942cdaeb5448678973dc1572bd358d71ae3dd0b49166215732d19e3ecb36b89d21572bd4386bd750d04baeeba8511dad84dbed9e27c8b92e27deeb342d243e9122e4da19e7511742a7d671f0aad64ea5c8b544af59b19)))))))
(br 96
(br 94
(br 140
(br 93
(packet 7 7 10 0x14bb4cc44089d5284d99e8f5306f4bbcc418974090d082a2536cd26694906d737c5c23e5213a910ce47b0c61a1230cbe9b4089712e1334d41a5425ca22b85717d029b52b3c6b87dcc498ca60a0eaad252a152c4452cde136674f819c57a9a6451ea70922213267a5b0d1e0cd44a652eff)
(packet 8 7 13 0x1ae9b0d75986b9ec2f9bd367320a22e9b8489f1429b7f84dad5056bd2c5989f4aa0a971fe5760acd262a0ab24c498bfea7151065a4fb6b831d86831174db5e3e45c61d1cab88bace96d722e45daf1f39882b5c7dc7c6bccd2e55451147598aa7451d0e444c3136ff12a7504dd1d0e4fa58accc62a254568fb4aa44438ff37a6d2e07137d542ba6d9ab128235d410c32d2d7a7ca4ce2b4d7888fb2529b8bbdc4b8e619c9741841b0c23d86813d89918f1320e21d06c3358fb24a82c244ccf64f91ec3569112948aa0491a2240841ca5b1d8759267172c8731953355109a5a2a0d639a964a10e9b88394d659b470a54bbcd36cf))
(br 152
(packet 8 7 12 0x50a644dc5dbfc35d7711508f331ca9a569744c7ca994bbba0e9585a696bb6bca4a48c2d1e520b192d1c2c536296a2c16131f09ba0941bcc5428e994d8b14384cd2dfe29f4767ca52a4a45162211fa5de5157f89b071a5bfe52bb50826d621ff255dd1ca5852d670588ca420abb07388c26c6445ae1adfe24616aa1a5bfc2ceba5ac44b18ffa58fba2c15371f0b53feba2c6f3252575634dc0e83154499ca589b20e4c88ab3525a3ca48a91b4dbcd2a33409e954689f32a6c35c8aa6d6b1111f8d9418abcd1359)
(packet 8 9 12 0x990294c29b2742d522a2a263e515ef4919e35c8ab0eb244d453dc2047930b0e92ad1ee47ca2c5e9223f45292b544c34265fe5162245cff22e88b0d5a524969fe3362f4f096ccdfe8bb5e1a0fba2c5c52d8682d1c53e2ed7266ff92ca4b28b588852c5ca2a8f110839fc9735bfd7628aa5c45ee46c9aa2430847a7ceaa3222f75682b489bc947638d70b4caca5a5a8e6794c1441d76ff928a6a92948bb03fc1d772d99bfc4d8d799bcc8d8a0d9d1f296f74a536534b3cd4a5106293334a4fe651293f87ba6d3e7311f5994f149b4b3499d9d366f5dc5e1b09)))
(br 103
(br 136
(packet 8 6 11 0x9bb144dcc4aea073d1039ea964da7c3ed0628afb14b41a6d864348d9f434a069d1322fe92c58989b0ca4d873595374ca2d73550a59485d2953614bb4a0c1069b98cdcfa52d132d51222ca5c25136285398c29df681d9c52c9b0cefb398c581a2d734712e1f4b5a043eb0d360734787345a644b9ed7217f4921a25d3a4d9f43f89b2f90d14b7da6d1945ae54abb0814d8815381b537677d9552923dcbf650831f72194a941e57241a9345618a3d9c3dd2eb189f25c8da9c3d93719a3d63399d6125545dd143acf463d1c968979f86928ebba2a7626ad)
(packet 8 7 12 0x1052ec868bb5cb0c24a0eaad18e9bb1693595292582c242421f6a5a4aed722934b6289786ca42b58615b5b3ee121135699c2fc9aa0d5a4a4b3ccd37175d96c82a32424339314cd3498a324b4a9a266784c149894e33ca68e15a61d6429749ac92524b4782c2417767a698582848d4a7d4144688d52d6537310ad5288dd1496d65e65ec33d2c29d3705a3ca4d21769d0ce4f833aed061ec84a3489a124259a8147ab44a45ee8b477da36a72aa56858cad4097c6e246ad1f6f345c84a4a4c66b572b89f0ae4359ab12369953848d1a42502ad63a6cb71f053c6cc3ac91b4169e46c8dd5418f59a78bbd3e374b16304bd4e968dd648dbccd72327a4485399d7305988bb296a7022de6a55c8799cd2ac320e5aeee59c44d2de652d15a3cc65303))
(br 97
(br 136
(packet 8 6 11 0x14a9b29caca74a284ea0d4a3dc3dd3652d4f174a4cb0d14ea98d7868d7176a5a330d8b89b163671aeff4c9f46b9153f9675391714445832a9e06914e81f54e9d13626cbe434d745a9576b913e2963235d0d4d84668e8735894c64486532b5391506d2aa6c8a8a74c9492572194a957645c3dd034884d93d1541a1d3aa1212909093694b233474ac9f89ea968e486566d30aa2d265228aa9becb1cad15256a9941b1aec8690dbc915aa94514e91a4d2e2ead)
(br 80
(packet 7 6 10 0x26cceff11f3988d33a7c4348f34a9c5388ca428a99dfe9917213ebb7f8524d247d154caec8f8b98abce621fe3de1aa504699692990f722e7faee927584cd48690d8b847b5c1f536232614c845536990da909a51a677fd044650e8a84187320ccea7528256561e49593d06a78b8638d7a5cb419e961d4b3a5449483a551b8547aedff29)
(packet 8 8 12 0x3cc0a7d95af0d94d2c5c95a2672912a9f8b846a6dae415470a7835f1b29a4a9642b90fe479052089b2932927ab4d2bb21a4365211752ae6563cc798f70fea75dae435de62134d4a6970d12922e7d5d894c1697254d90521a1365db5dff2110282a5a41486dcc82875414db79a5ca55a4243ac641364aa0e3206b6bbfd334d07f12da5b5dff0509ba58a7a3ca49a44c31d4635c3fb1d3653d6c5395d28b7f7bbecb71f1fe5550d21aaaae62a41482a9e3e41463d651f1534dac428eff2e4cebb23e1555ca662a1726782a9e622af2b23e21c9526ca798bcc63bfe5303)))
(br 121
(br 88
(packet 6 7 11 0x10d22f292aa5563294bfcac89b7d84aa6d4f3121a4f886ca5fe19b5909714b43afcd6669051f433a55369912e6292b4da2c1e4d64351611ba0a548b4da9e6303)
(br 82
(packet 8 7 11 0x45453c7c53ca45d8c52ee9e1369e9e48a89ed66374f0f28b53cc4292bb7f843bfe5213e45b14bb27a456b20cab912b32ca516a7988c48f91f9489ba3e4aef253d0347f0b29628b94248f86ba6c5194f45b165b29869211725394553c565472d62ca6922ec5662b4f129b48a5a1b2945a9c7d8be29c3ec927d4dc7e626914b292bb8491f18e5cc566222ab91ff490a78f821d72a762cc48688d9a5770911b4544225c3eafc36a557719a685fb14a78a79fcce4c50d4baec8694b17e73988836b949a7a9e52a1)
(packet 7 7 11 0x4f51521a2373d819318f828517314251b3523e4cc8cc7dff0508cbfd760ff94d24d235c27b5d98cd4ac8c5a4855eda19ebb05a3ca63e09abfeaab91497fca4439361154856333a6d761949b53cc606236cd10963d1c4652a10f1b6283ec662aff24217549628399fc9699c2ea1d2a119a0a5421e362fd2ac57fca447ec62ee922bb1f14b506f31598cd54299)))
(br 127
(packet 8 8 13 0x27c92a63470d610ebf26e8e0974a65a6507194a6dae9d04ccc7496b9412970904857ea1a5d1cd7358099aec7d464f9a44ca841a54644d3e0ce6905943a857f473db145f88b1365fd1cce6b84f99c978184da64948a0a64fb251039486bca692ad1162feca20b1f4c4ba5353123729a7ae4359322fd3ec5349494440d68b20e7f318d7141ad8d7213da645c94945862d25325066253e3246424319a599cc69193aa5e134d07f4d8a5852c9f4f96a8e7f3184269e670d6973d92d14f33d2c9707ba5b5d172950aec464d64c5322b44670a34a5c5e6961254ca6e622634b8484a9374b8c99e0a5765214782de5691154c85da2443a6e8f3109ba3ca6061194c90e7d21a136575aa2451ca0a7cd2147439ac4868e7b5fb141ee12252672525745ab622b1)
(packet 6 7 11 0xad26309044c46624463222409533cc53e45d371f84d4c2568733ca427c21e06bf98a742fcf651c25cd72b40d0ec7))))))
(br 98
(br 88
(br 136
(packet 7 7 11 0xff07fa4e7e971099e93194848ae6aa3d1fea11222247da452e5ae8a4f44a5872b8a913186b510ea19ca04a39398e86199d1d958a12734b26f41b682e66f1d03dd2d32ffaac842f91b899097f92b5c8670f69121248e6231cf67d8ffaaafc05c99d2ea135cad0e2567f2fc5ca1d86bd2b24f421d868bb184f6b2506b7130cf56b0e730d)
(br 148
(packet 8 6 13 0x5fc5c4c6062371f1f623b3145c0d9e24c4990952b1c1c47a24cbf50a9de64b2d6798cd5740f2b94299b5725656e662632babc15262fc116a533b1c3391552a9d420fb4ba044752e45c7dc74beb95ed3c18f09958cd0b98d93386a4de60f7394ac6390549c257a8722e14ea57981ecf22b70733ce47da0f1d14e22d4af310a4388745cad7245c4392112153ce4767910a45d0ea140b0c24de652c57569adc744f54fae84ca4eb62af4f2fe96f33588dab7695148dd3c8186166289a5d1c1b54619d7e24d8e43bccf6ff)
(packet 8 7 11 0xa1256c310589853bce3646c25f1a25cbdbccae3b5708d9ade605ecae9e4ae8f698e86712e89071a7cae0b0327a30e571f04769f1b81a0a618a0a644b887b28b946d2651e066b0a12ba286aa40cada86d31d4c8a3c0c93829edff2111d5c91b475fe2d31d4a87fd061a2833d11b9eda44860b311e64e63a19aff82d6c7f90d08766a95e62435b82d9526262f32da8dbfc41e72908c3aec74434a579886d05ff655091723acf0f6ff049cae629e98e52dff058f824e8279c348bb0c4958e8723a20a509ec829426b9ca62b92625153135bfd7b09)))
(br 92
(br 136
(packet 7 6 9 0x44d2424cf425d770928a0815aa65125263a2aa81224117494c8970d6852264140cf522cf042c4f0a52d39a483da14276725f1324254a8b9e833a3ca5a1c6b93f52d4329262a4829d0f3127f4936df656c30d77d8d721219d47393d843a644ea44d74489caaa931237d030d1e0e7394b9747610ec30e619d0e9735a8656bd)
(br 152
(packet 8 7 13 0xd74f14249b5c535424a6d24260abb142236930bb49d5d03a7929286120f29306581a2c3587121c439162f95a854e0c24917d212a1a5ad32929209f5b12bb4969add5d03a7c7429e065ec4a94fa4d6c4591529efb2b49c1532f30a78183d8a741d03054894f08b52a4c1e5595285352d16a77988d91ba491b81d3e3acf0a7a494914f033591d55ca647c53c0e7a4a4b4c760e4a42972953c0c53c7c36833c0d4a8b25255c33a0e8f03389a7940a9e3aa195b0c06747b0c0ce8f61a865635d0923a3ce360678ea848eca6ae24c9730e074f12e154ce11ef350cacd61ae334248e850d1d230723611d50d6eae25cb381d3cf6bd)
(packet 8 6 12 0xc308543966811e63359e991f622f392faf44b5fe14b4912652d3d078e94d11737524a481ecf2a50a29e63abd0c32f63a14f7379db4834f23b070d649883ce443a732b61884a95e641dff8194a84132a135850a5c26542673d87b24dae264970f6184993fa84416b6935d824dae83bfc7d8a6a046ba954240e0e06752a4c2954ea195ca5861294894f8ec0ca7832a65054892d116650e204b965166b4cd65078ea4d9f21)))
(br 132
(br 80
(packet 8 7 12 0x1275b1494b9ec4988725cd612e993dafc88890d1e5228f215044bd2532bb1290b54de92894c95d14f49053e16960e6fbae887131a78a7a59cc1c54ebbb4ca54af306d8887fca4a2c760e1ee0ecff33a7c88824ce2339ce521c61aa7035c1ce28f52b0c8b8bb25c7d9cc8722ec349907604a4a524a507a0c5ca48398d6c7b2bcd4a2364b929a59ac99835c1d45b1aedfe23f4929221c1cdf737257294bda40498f6d72821ee72734bdb66e524a3a574b06744ce50f5b26e4391fc297e4a463d8c1851219d2e8795cc622bd)
(packet 8 8 13 0x94cb48baf4799fe1cc3ce375d49cf48b821c5179d6e374903354b29415263cc1e6a549ca6ba52ccf4163e3fc1ff4b8fc169206bd2e3f052276728e94c957b3120a28c7fb0c948334738dd263acf49c841ff4b9094b14a7fb0c52e6e47636cfa488f0e665065438e6851f7671124dd3959873112a506539acc16673448658e94692495ec4420b4998852e3f0513396c1d8641446c3aa5d27216795d415410ca11b67a9eae1acce46cff1d52e1fe7116576935294b0da29d4b52b0cb1963a294b9088e994a5cdc3a91dbec6e92cf8884fa2413989a2566490566973796de4519663fe0b490bb47efa129a5c164b31222398a586844cdc88acc88d6c52e1b073ad057a91))
(packet 8 11 12 0x176899454a42ee265163b497daf45e8ad99d175291734895c5c9583dab52b2caf672262a4a42b4d1ca2ce45a6632b94b0c4167a2961fc509ed7689a48a14844f55b5da9749a09470fb9b8569ce371d155081accfc9fab612275aad2637136781cd4b52d24aca922854a8ba040ad3d86b52d1c9ece6b214b2b0b4a96567398ca452cbb528f608fabaedaeff618c30ad4bb5cab9132275b2266b8ccf635d134fdf767035e6f2daca721aea3a975911232ce6da0bf3da7c7faceaa35c67b0c5fa441adf62ed12a5a492431e3a1fe7f186735287f9af3713195a1d2e4ac879c8d716da4a941cccb1d23b392488e87d8f6976bcdc35c6ba1eb621d1fa4c6c35986ff30a857a99))))
(br 88
(br 92
(packet 7 7 11 0x40d0e26c98c0d9e24298b3c90bfcab3509ac853253c9cc365226c22d4f0367826d1649a0687242284938ba5de64c57b150ff5089ebfe6a8c93d27a7fcd44991b10f17a2ca70229e14e973c85f2ae534699c45923aabce628511f948fb40ca6c7e423ec7fc7eaa23f218c935097136a795a4c1654e21ca74cc0c8c8939586724d371f0b34b84b8874da64ce0674dd1f0a26c870be9749af66305)
(packet 8 8 12 0xaac7c45d5acf1429891f2b59f1b23e3cc8aa0e99509795a4a0a842076b458f341d768992bfca0845542f39c88f82cc7c504b621d26894dbceb30d09b9891f4c66e1f6f34c6364cc8f9673d7f8710bb5a9433527b4111fa5bfca083fd5cbd4d942f386c2413da0c5e1a11f9091f59c144f93dabd05ff191393cd3621aa3b3c7997a1e70320abd989050dacf24af38f8cf282f386a6c7f89b5e90781a72b34487fa06b320a90c7c4b87fd2f023cc25d26ffa0c355a12e52d4f494cea509721c9299e82ff10d10e45a9451c87aec95e612f572374f21a4362b5b7fa4c46c495332b24af34984da4ed629af352c5d4329))
(br 92
(packet 8 8 13 0x4bc7c4163f3104aa865245482905a4a244a60a5fa5e4225c5260b2909b43c566293044c844291331338574993126315478fb14c3894990bfd2ebb0598a78fd16522241a4e6971e6468a4aab1740a6c1f6995f833a056655438a348753c0c04b94f1b39d6c53a6e3e0995a88982d242ee73adc7c11b1d3493240d95f6939084d5331b26b1d11d26e369302cc745fa8f354c929408aac6c23abf53bec279ee9b49d245989946e7a266321f653a347da0429ce6994dc7c5da3a475324a5051558d9f71d53c0e62cf1ee25c465331549835c8cc1e664ae2f294882ab472c9ec8f91f79a242521445562a1865299a399d360978dbed1579a4c264426b64252ef312ea38aaa1532914db3e62bd)
(packet 8 9 12 0x7b47c9328229721a68a6d2e52bb041c90c569abb7f8ff0bb7fd354a17699176ff8e84391d3da6414e734a84752a73a6a9652c31175294b7f9314548e84d99e564553329498bbd04ff44af43fcadbcd26236f31aeada49052b6ff8c8292cf8dbec5d8a76192967c7e422fc9ec6c47d130517e5e92b299885b21af74a499a53410bb47a524a62ec30d78d91b4981947ea508952c645254a19d12991254668ebd29692ca576ff10e10e954c9254a494c5c4c652975dbcd4309))))))
(br 130
(br 100
(br 144
(br 101
(packet 8 6 13 0xa3a4c27c4fa254b3113e4dc74255622ab1d56892ac4893154ad71ee4e9032631fb38938d725e569312b49d1c4ad2621c4c6569339bdd1622e99933589e4409274c512b511613383a4cfe2643ea2c49e667b4b8935253343a76fab905cd3c5ae4e9d9892b1f7612061729395cc5ee2e42e61245d37318fd147d829b4b20d746b94d93bed16097b1925a5b5e3e21c5ad265cd5b166ad9cd0efb7b95526c4184ed554d2e4f65353e43c9e670d1267d8498a595d5c84d2cde2e48ec1cfe2676728a849bc137334a853d4aa96289d0614ecb5720733cb1422cc29d569ec132b94e84eb144c8f2b952829eb99993353c1ae7395d6d166156a4d2e18295294528fb5ca744b861458c53dc2ca4d4a18a7b599cd0f29058a6cde2529b24abb3f892d1c186aed74f89d1f4a6d9c4a94b5290d4e8599fe5b2903ed756262d1d0eff)
(br 86
(br 73
(packet 7 7 10 0x18a7dc744bb3451d9a3ee4f3f23e534a6db48ed26f642467c0c4263e425af2b14a8f90316a8167beec2b92c2334a56792b1eefb9fd145ae0653c596b7272b68b13f53a6e664fc2958b5b24f3329e514a5b0bddf70d14999849e670db58619655564e14f0d4dcceb628b0920eb5957a7d54424e629d86c529ed79594f514a2cfdf729)
(packet 8 7 13 0xcf19e99d6c869092cd0d67a6c999ee35ccf4d894d3ca7c36b65b26603aa5dfe10d4b9fe6f4dcceb618745161a2c265614e54d15f61ec35e1a9b0f62669b61b1c5c899ae5367dbfc4b8974d98e0c24b9ec4ea6dfe4da5c7c426564fc8f9ee2a6d7457d8cf23ec321a30ca3c94f7270b9b6896ca6c3090fb0673f8fe5212e7b6284f92f5b8fbfe97111274f883538a75c90d554aad14426c2516ab4b0a733ed74994833e9f550599eed631422ed6ffa7d268e1f48b4aca682959eb3a7bedee106ff18628b092dcac275fe3fe4a5154d84a6ca68a7a2bee3f03))
(br 76
(packet 8 6 13 0x29c668cd30c9a892062951647c4888752c949a1945a9ad26c525a2568b498334cf0309b5da4e8e14ec31f69312624d3a8b7b8535776314a6b9d444b343ed8a4e8b32949d3a889668ee3e1578ca92525f625eaa9312e112fb4ad26244524b29d39bdc2ec44a6cfe3349d4b844b344992e9d1dc7efab903ea9459656938f88fd6c438a549cadee1f42da9c4588b4b8931f4f6b94eb1c4e8599ec40cde3da0e40c3d99d3ebba3a6626d5b0c526a7c66844a6e8ef318ec31122254a048aed3e4d6289f173192253a7b8fbfc126a501ed2e4d9686549a748f88fa6e5a25ca78d7b6a2526cd5c895a2c528a51951693172081accd69126cb440ca7cb6ce40c4b8ca9345a758b29)
(br 96
(packet 7 6 11 0xff3341f76141a748f888a1c8fb354e0f21a552b125a47d074ccd29d4d92909153c7c0deb14d94f222818ed4ea50cf11640f0a5118ea94d898c0c41aa54e9d32c343990d4d85dc34a3a530314b2ed3e20465067a59353628a4b21a3b53c7d9a25d3111f989318ba9c7b4ea242ee1a4aca91fe3fd36bb28afb212ae90919e9721a7faee9a3fccfa59363e1ff1f14d938f7a7c343386736cc60695)
(packet 8 8 12 0x92d2d330831765ca764e9323e1e5723ec626ba3ed1fb6d2425eee93d2c8fd161a04b9f552ff1474fd271f76145ae53a27496ca47d8a5cb483a749aff043d24a48c3a5935fe4964f0d62c44058a95fe9b18ea73e8b50a57dcc4a3c9512176ff23e7d1ff2d4a84bc7c4b89122536cd5c81135b49ac454854c3435d26cd0fa9d58a6c24e67893adb1d5220e7f2124ea5d7624c4989d267393ea056295212526525268e25e3e263091aefb15593ccd26b93d826d525dc34539125565617731a390d94c0c58eba92931a286ba6c7fa5c5153aa7a6c7cbaf3)))))
(br 136
(br 132
(packet 7 6 10 0x7faf41371f3fcfb2516d95a5a1e41269919ca57ab926a24a2629949696bdb081ce63530da09f24a5d32244549b51ebd95b142a633e8e89cd545b694b4b545b0894d2cb0d1e4aad1ae56e725ee8a2e48fab8cfd745f6a64e453aa55b457d953129bdd7435d7216ad7a9d8c678a718a989cd2622ccf116a706b49a5d7208b53a7c4db3c399ae9347d5e573d)
(packet 8 8 13 0x13914b86847a241f441cfb0d5a9617dd2ed2434a90ada2e1a434c561a7673311f652d16045c36967dab5861164c53d4393f49d7c0cf4ed74913a93d9cd25734518692a925768e18347087a3cfc2b692434869735594949a3ce62617a86a242961a4356b6912bb287d5497a6161b399885eca4b0c4c3dd1226c949ec7b9f53b491475a5122529b17a897dcc430c897bc34aa99e3de1a2e461bdd29a484fb3caa91367a9cf77dab68b0319e7f9478984955a831ee2459eb328f133d845cc52528e27c9487ba3a3ee7135d843bdd47263236595d2bb3910d9c83161b39b5c4eb62f4aac3498925569312aabcca61a49483ac3315ada4548b0d1e4a1239b048e06b6a907b4890d2a454a751755496335d16198d16972708bd86964a55b898ad845d6d6b4b15b9f8f7a5d75178695d51425d7655e2f139e8b0d2c7fd1c89cf64b2d))
(br 152
(br 132
(packet 8 8 12 0x32c496a6952af6523292ac409299a9b14464da197355a8f72a654d25a5c7d2a12623dee1ec4d9f57654d63182f716abb26a56ca5145a972cb0fa0f38cd6d8e6d58d345884fac5ae49c1b52af304aae495a2de7574984aaed671ae1264bcaeae998f8b51266d3145c90254cadc9cda4959cbd92779849d5e568b65cf4c2816b4b8f8959f6ca8fa9840a657226652cd09ea953609b49d32b9948a58cba9833d1eca0ce7a7d25225ea64a68a9e8b549e4a955d8811e67d2e59e45c479b41b46767296a7c958abd)
(packet 8 7 13 0x14b173392969cc1c5b6a64744fc5e57571659c855cabc5e729995a4c4f98619b17a2c7cb4845d2a9d2970d054e1a9522e9db4df67212b49d248f90d49a2ea5a2b2c7d8a913e22eb6b133c2334d2273d4aaec93ab87998a24cc54c94b5a64a7b3ec25c7d96a5f4a85b59828f6548ad32527efb0fa265074aad51ebb5e91945d3905da14b085dd9e7a9d2d93d1328b9b583692d691a2f4515b478a9d1ca5aa6f72b69343ad5972725622ca2a9e8e334a5ca61a14f458f91d2521129d5383da6c895cb3422e3a4748ed858a5343eccb1d7bce5321ee870f74387921426c82494e89754d148e91d7bce596136c70a5ca61aa717a176bd4a88faf45d54b94b35126719a3dca5a6e1a13ac7253694aaa58303))
(br 96
(br 140
(packet 7 6 11 0x15765a7218e2db5316da99d50a1326b3ed7b4b33b5c6b8a6d8e3e2247dacd7acd1ae35d62266cd458915d839a74678a94e9ec5285f48966bb5e8bb1069d29a2ecb52b733aea9597271fe23dee2a611e755ad2c21536266fb47cf63e0d721cea3dd1f533fd9635c9ea1c13e8f99aec26c1cd1e6d56b3d7b09)
(packet 8 7 13 0x3346199b332261f6cd679177bd842d57a22ebd22f2d1af534a9131962cd7b17a2cf43365a2eccb4b67a51465c5dee0f767334cb99c344b4daa28915e87bd145ed4f96c4d2a5847da73032672d28a52e5b1f569139289744c49d9613b4b44c44d2249e7ea5e6e0651206052c9d964e606414a86794e9510367abaa538aa49396644e9e44c4b85b4dd3e6612aa9112ad206a561cb61b2909f95899e04099d9c9a9bc08c347c7ea623c0f6a530d1f1f2c239c5e8a10e7b0dad723f850a58f97a6708536aa493cb6524b4b0b3447847c7cce1fe679685753e675ea564a1ff4d15733a5b694a44cd361864dc7d1e45c42a5a23e3fa1a284ae3f790a9ab8ad9ccdb8194cf435e3e47e2e4a44da2f1f53866a041ed7a97039a157a29c8340a6c0e6fb3388fd2e5a8f67d855b09))
(br 176
(br 132
(packet 7 7 10 0xc519e59895a641eca529a3c9ec958abd27a18b4b598a70c55ea95e6950c54c8c752852b14948b52948fab69b8536893297251d44b49356ca453836a95273d0cb529662cc599ec59b2dfe2cd1ec54a9c43a8bd16b4d8c8971ec5992ecb12e134a716abb1d566995c89ea3e334c249bdc4facc7d91f6688f94b96b351e1f67323ecd4991f29cc74db3d5a81)
(packet 8 7 13 0xe25c9845e8fb58d2652696cd07da4e4a2f49366c9c5a6962f493938b92646794e4fd26ad818186a518a9948d74c1856c36f62e45cdf42e6277b48a974f96ca42ed7a3ed6b8b821a89adbed2627ead32c31c56a4dae810c76ba8a25463b5e3a31d1d2bb230cf7da4c67c5d728529e2e485172bd4ca440995cd24ce2e57a10db98ad40bed26cd7b95d4ac5e9290817dd1d5b1315789987a4856c4cb58b32b4c5a3d25171d15a4749194c360615b86b148e8ad5c94b66bdc8990d44eb69e913314f70ad669135cca69e4f62e8110dad8bbc8e7a4f62e21a89d6c83862a656729a7a465b39))
(packet 8 8 12 0x4b438c3451c86d265b0717a1356d6689ecb58a9927a40e1a07b4ed242751640859c5d7b3d05ecf52e4f566c54c88b8cd99af52d2264761b4983ce42a6998e9391298ed259a4f42f48299086ae45ca75265ac398bebb5ece64f1905d8a965c9eba152cb2b4868c51970d38866ae50a08ed250d49b355b81948b32569311d21b816686bd5c4f96631daf4942ab4126875c8936bb2c22c0fa7b99d6d5a56cf327a8cd952624ca98fb7fa7c4e9fe8765c9c5c8aed14a3c4c51d5b1da48ad1232986c0e722329723231c97b2a4c4a64b0305da157227c22e9f2d8da21cfe955993d0daa68859ea1d4acb19e2730363842cf5fe47c4b95747d0b3da28c70934aa14639b72226b6d0cf25c7fa2e6632c9736852ca4ff2e50b3dc0ab612b1))))))
(br 88
(br 127
(packet 8 8 11 0x26749848871674781811d5a971ae4bbcd267b1261e6934b83eccc4fc0c12986a5eb69356843c0d668b24e2b642119526d221d6709a389fa1c266422f448a4d7256a5e6624e3efb0894c80debd4b87b434a2c1598fb14d07112995c820699339fc3da5c6b84ceb7294ba4d5abb119ad88c9ee8e119a5d6c8cd1c8e4a4378bb3cef3218382ecf649c8452966499bc3d91f09316eb721aba7dae4a4119909ee4f471e64367245492c868e7f09f13f213f9f413d12a2a4d0ecb)
(br 169
(packet 8 7 12 0x555796294f86ca42674f4e899d3d0d2665cc549975593ca4cb1918a8685163f6d28a5163b4904fd5b038ec36524a467cac12e65cad72c50b36b91f5cd2613810b240a1a30a61573472721665696c6595a934e89910e5b0917da4d72f70b253d4617aa35cc563211f53a9481a9e0b35ed2e4e0f71d22b4fcd99c8a8bb26e069394d841eed74196d14e4fbde562e50722f09a48113495ca652620451d32b92cb2703ea6d021332b1178389726d32675cc557a4ad45454b6ac65f54d1336da5c263e0a721d36b914e29c674db06062ec930937dbdc4d92624dee6f095a4dee7f07d4ea2e51d096ba7c27cfe17335173851f68e7b81fa528349a1d9731)
(br 29
(packet 8 9 13 0x936bc840f620526d790ab424e8e1f630ec6838f835d974f8ac642ab39526425048ac5c32d027d98d14538bd8a90723f499094f1038acc425cad99cf619c974084b9fd3337844a9c35d8a9749c24538d7658a6d24998f88fa5c3ed02d749c86fa264a717a26acb0debd1ae939891f0bd4ccc683151322b49929e06264a707b6bb2f0a17c56df69729d2721b0ae41ae56d6c539973314e5248cd2daf1f90c3429d9e40c6bbcd4a207130b94d91d4e6277b13640cac102b4de6122f69f4b2564d921113035281828998c25039b3381ed66670de970dea75482b60618aad95a9c48425e135795b5d2729)
(br 15
(br 92
(packet 7 7 10 0x1163dd36cf19629f312f60e2cc56b3cfa2643da8cae859af4f69b3388b0a617653b59bc2ed0a638b9fc15a6f3190219c3f902633487b1333792b1225dc34c7174286f18c37a6c4e9ed7a971365e8f645c4c596f72f82265667117959f65f6b88b1165f0f6f324218d3222cbf2b29e939331aea3aebed2e93)
(packet 8 10 11 0x1559c91fa4c84296a328ecb0ca4ae2ec144cc490a924e4a99882c8378f69990ab43dd9e2b53e1ec459c70b191ae1ae3f568d725c938831ae71aebee3293b0a7432c3f93645b3d4a08981a9459a06484b3a59bc2d88b6291333d5a813383dacc5ea6c1bd7a975493309795b14959ae891024fe9240c93a5c20656d790ab527291524cc9987dd3e2ef79c8658cb9cccc14a91a58b5ce6662c224eea91123334ebde3210a45b3c22d2ea90bb26e7eada4e525146bc7c3e89ccce4e1f5aecb196127adab52e56c28d12fb6ba4e430d))
(packet 8 8 11 0x9c917a4c842a59622e9b4accb44cc4a4838b2e6219651d7b1906bd255a3ee3293b0a74958a3a937b1032b32851d06c114a51cde212c140a243d9964ad3340b15524cc6b8a39890289084b2ccac51213689b17cd740ab527290f35487ba66bd9c89cccc32ca9ad8b1cfe66f78c90332d5b27eada4e5210e53c0c939496b87d43b2c3ee7e0ca3edae53a8c35ce2cb29e5964eadada4e430d24232d5a136ad0bd518519f5968705e99d36659be4647ccb04da055acf206266a365a1c9625c9b1ae26cce4b92c45812c5e8ba3881b3d02877985db2cbd15a67083acd3a0bdad8bd467d3d909213490fb48ccc3387f3d92e10af30fead2fa04438875392b18a2b667210ad99a57292fa2d26b9)))))
(br 96
(br 94
(packet 7 11 10 0x45c419453a24ebb106272514a6669d32c643dc7ba669d9c8999334d4a29d8c9330dea994c3451ec228ebb7f80de9b54d1e5235c45dee99929266f761ce61a21b692521532993d748f89933d8424e9f36a5286d06324548ac9c3784a606424fb8f9bd666723f1711e4f88a99e5b2126d4daa66289)
(br 103
(packet 7 7 11 0x13114f4e6670d12b4788314e5b98c247da1a28eb914afb14fad9f70d3488114792d4c53626b98489a9093ed03611870d9c844d02b9116c526652c36532d1728ca5a1876308ba6e9614aa7959f7459092912e53d8419440ab6a74d08f5491333d1e131f25a4b4c5496a614f355c845b145fa1a8321262a06621168109d4594eb9436422ed2b0a5958a998d2c2b51e2568b53d1e5303)
(packet 8 8 10 0x2ee530d1768f9150e3212ed971925a1f647d0d37a5c96a061b5968b5dab4928bb948bb8f8bb8189f21c8f65b148f929425762672117627667298690919621e122ed17296284d0a340ca4275464c451ca506c52620de4d9094647c37aed36b94c90347c849418fab44b6727fb148f81166932d2f2199c353ef307baee0645e3e2ec98a7529928f71ef1f8c8a52533322ebb47c58e06f786955267170674c9299292986c0c2529b869218c91922439c5d7626490c66571f5387ba530311e20f2986cb4548732127f8b88494539c5ca953c7d5ac3)))
(br 92
(packet 8 8 13 0x45462a2b6112ea488fd042dd854940ca48a88ab2ca4ca68e0de9b5d9158f91d1471523e8a9cc26c8aa4ca5273113347d2e07d8aa52cb0634bc7d1219c0de7d65a5d762fc5f84d4391635cf68911f0c68a9cce21cd129749c8414f13949490a309107288932baa794a4426c498b51470ea925b47ab61281b087d1260cf2b26d167d89b84bce6204da052e2a6060877d87145a74ad8877da5295aa49b49bcc8190929d262244b9ec958737d8711ed5293348fb23e9b0fb2384733a4d02ad90b3c26d3923299948f71461ed221125b12e274f69194a6419ef74d8993f84d24d4709b084c9227f07b4c9e68912b9490926729ad894c667e4662a93a0826e069304ca4d362c69384c7c7da1283b3c1e661448891fc425e69307f83946819c88bc1ce21e69d126a322ea384ba1e5626cce7f4cc5662bd)
(br 132
(packet 8 8 12 0x32c33c4fa25028f0ad90a4a18af31e72598ca41271f8c856d258a30c56a4c32d4ac590bfc5a8939318a9472057a892d91f29c6291f61ad4e247c8123e498895e8bb12643a250331a988fc8429642c54941025ea1d133194851d1f44c84485122ec6186bd2e421874ba0a263e49e2b1929a3ed153888caed150a55d8977dc7e821f71f0c344847e8e67528894baee42ad29223ea511f52d24b20e31f0a3a94e349a0823f4bb095b52cc292692a590b15fe99)
(packet 7 8 12 0x129196196f7868454b69d4c94b266533125656a1a197157fd044e879a4ccb4491f039a9e3ec3093206f211740c7e92cf5696347c41c9399a3ec302d94f18b5b1dccd461869b7988924e810fb1ee7e9356b3e1a197391461329361b144984da9d6b0e693618619ec0ce7b22586932059ead948f313ecb14a22c5b4c96609f3d9a55a27d969d12956a4c25c52bed2665b15ff21))))))
(br 121
(br 148
(packet 8 7 13 0x257699893762cf42959e1fe9758c3456e9e0ada8e373d2670da0862d84ad92b1722e52b419885899498a558b3d0629fc9712ed70ae9badc36ae932ba484a685ca4e837bb385865698c568e1fc93256bf1313fa6eae22c92a3c43a4b2b0cf262a543afe97031724c4f24c4adb48ad15315a0825eaea5df4288c560da54a0ae4f13327a4c435364dd267f58b2ca794d024eb75762cdec228f61073296c210f61a5cacb2a8e29f7b56e822c303a5cc62a2ca4dc4da1eb74f26618aa910e4ba4eb74117621cb9a5d62648999845687f41da54b4b8692b161b38bdcce9f6901861fd4b81b9da66e1534da3d2e4aa1043843a55834f296b0983376295b9e80a1b0dee9f3326e6494f5854b4b13d0c143dec83c550217695648c1182874cc3067b0752d6e1b2d)
(br 138
(packet 8 8 13 0x53e6aa6db42f45ea4d625342cf7b5e8bba78b3a64bdaf6b64fa0cf42666a0bba785e9264fadd06f73113d1032ee63414c89b09b2da04a685096cf2935e849c743154a152c54c93d4082f72552d2d435914a2b220f7b52c95422f53d40d34093b18b565d9c65acf7b4c8a3c0c616fab28a5d1e069928ebd98d051f61058b2eda2f4c5b09470b4af45cec617b07b0865af6d37b50d364a06725ec7730b116341b1b2c5845a9af4165d6e7aff29656e7a049d06caa398c6c98ab24cd072c458d6435eb735a78b0cb4438bdc1cbdb0d640bb2965b7914aa360cd69628496a7c53ec61aecbad818d4656a842e95a1fd96819c6b225c6d306cab115b4cdae26c35eb733b1af6830d)
(br 103
(packet 8 8 12 0x52c548add25431d29615293388a4dcc5ce4f4b093e1e9659e933326661d73a5d1d432523a52c596632102d4cec5067629c4b2c85271dbeae49a92b090cb423d6b733fd2e4a4ae7a4b4316af1dadcdca78992e449b1449e9e3166ea1b0893d9692146a126f6d07d14aa160d2455eb7319a89716aae8c5abcde7b1b11b438c12437b46e9220f4f14f528c19ad26660a18390f4f0a123d764d8aba6d2e136a546d0f49ad82154ab112e2af819bc6e7b0d)
(br 98
(packet 7 7 10 0x3fc4f9273d0bf7f9311fe0ee36c14fcd51d095499379a8ff17632e7b61838a32b68d95b9bcd6621973d1338d851c6cc65247fd8d773560a649b9fe27c938da4a8e95b23aff14198a4e1ab116992a360ca87869371429bc945a5179b858a4e373d27b0dac8adcdca4a8e56e62a104fb2d2a4350610d99a7c8721a7f50b066a1fc7911e99cb499aa4339074dcfe99a8445937419371f70d3fac63aa5)
(packet 8 9 11 0x12523a286921835ba0c34b99ff4724e475259b8ad95b49b2cad89793bedfe4c426d2efb16a1fe9f25d0ad78d87120e28241a4eca8509b83ad449903192935688765a961b3d1075a8a4c84536427dc95fe45cb1c9c4b883a3b637f917869fc58ab649c86ac54a23c3f91e812c60eb59e92507b47c9c8d967a494b86c5c284508a16494953e5a3fe970d3f85e89695d436147c1cb08ff167609670c68950cd69256c93d8c24ec3679e94b2435b2c656d36c186a5e66bb)))))
(br 127
(br 88
(packet 8 8 13 0x11d1378189f65cd44655ac0cf49e8fb46cabc666a55cad8ed24869699295b9e885106cb1427b2e48195b5099c41912939a933112285474714227d975b0b693a086ba8c599828b0a628daecbc1a1c126c58d8a92b73d8a82a4e33d18b49127218e83db1499a8ea127a52e0e4d15a628ad8c88cc5449ddd42791f64faee6a9924a08627cb6899a8296a15dc1c9291528f259aa24599722147da6492d95133dc0af48689eda6ae4dd3da3856d06660d744ab73d8d81ae8954c369729)
(br 93
(packet 8 8 13 0x30496a3c5089947838a4289047a2532ad11ea1a399c96c1c498654f9073f9194962a14720cce1fe0e63448930ad90a5c4855a7f9484356132ca44b845ab44b9c4957d84b9c4908fe6550d35820cec524c3891200ecc6891399d062860e7f0ad314a1a7a5d32a5040cfea51329f4a93d2068392f4d207295992509992d3486a4a41e5b2950b244965252525448994563229247cce0e2544aa643f92916a0ff4d92a243f9192dc553219c9709e24cb68947a86c22849f11e1423b4bccc20f0da59fd82bd)
(packet 8 8 12 0x28ea0a2ccb25a28f2d45ccc5045ece61a53441d7b392a747b0d2c4369651e062d646697470674793f5b508cb0b34360665d043d9334f87f0fe9956a854a1618cc6ca6835d6a571fec260b2d7a3ec14ba6d1df665a94a6a523ec9c89f6bb2ec2bd8fa248e85a8e6bd25e9a0975097ba3beccb528adccd1b948cb232bd2b747099dee4b4d15b99a37612b62b4cb1174752d062a93046a868e2424865245683472b71d4c9f6474a0893d068e2929082c8a3549c4a4c86c2998ebec8a9331822b7495093d24349a0d1c9087f50c753240c909612d34f8ea86527b10e5688f8eb2d4ac5)))
(br 103
(br 148
(packet 8 8 15 0x52ec32d1620cac3408b1064a6c64a650258af572144b1126bd44cf454e730d0a5a7b394090db5826ef63f4c4b12c2a164d9496a6226c59aec4d8bd3fcac4484960859c0d02ad9e8853248ea6c968c1a7aee1aa513729f2b40881102bd04dd47734097b96ab6c22f48197a7f14b9594b1324ac3fdd57b69a3a86622b499aa73986c5451a4248450ac55a52ca599d162a48d21a8fac4aea1aa19c95b46e3a58449cf429ea1bc96911a215626d9ed744c8994dcff2195b144ccf7b494f29e40ca7a871ac951ed616b9bda419c9b4782bcdd43579585d70f572ae1361b4e779aed1c3241b5425ed66e604b50e041425704794aa12b9b53779abcae9725)
(br 142
(br 144
(packet 6 7 8 0xad09929ea162d6c0f6a10f6936295f2be1ed4365a4c6c16a62a66c226f2b0714ca4e92b9206b288d9c4568ad49d6e930d)
(packet 8 10 13 0x5111622c8f3485a86933a3d4a14a29cd26507b6294452c6526a918a23e8e2e41b4a9ac8b552a3e3e11ea911e6d49a6451c99d964a10a1b526a513354a1b25308b19371f0da54a4e7ac906494a9b8c8a703b2299c294c29ba48c526c295164555a1ee932f292d74aba4a62d645ee8f4947cae6e526361379a925a49845252620e711f6ad52b161a08524e69a3c942574747a947d8649951e3250a0fb99c954952d9459592069a4c3427d768f9288f10a491166d11e3ee1a7f529841e48f5484ca4d731507dd3e360b9a7a8e8bb1854ce4266924b11f4710d459529302b52f0d24841a5cb2a53887f2c628f493f95babcaca7c6e6ec5b0a841f68526d5a25e36206ad0a4a2eb7198683fa84fb27a285371b1f64f6362eec62b4a7618bd06d38852d24caa14dc3702b1))
(packet 6 8 9 0x1390c13acb44354a54e633d27a4f66e17b3d8da1b592962cd7652e2a25a9b2334ba99159b8accf6374d0a4dae665269652d3d9584f7032b9b81376ba4cce1a52e3735)))
(br 139
(br 100
(packet 6 10 9 0x1830d1732b232297072a6a0b061b3313729660c370b1f02ed7ac186ca48f94e2d32d57d760ad12ac14dd4c5055a54d5760c366615398a6427d2ac12bb1f12960a63579585daf6373d)
(packet 8 7 13 0x139949292830d99dec8a87f5363e10d8fc5420536c19cd2c9e93d8e9159b9152af3d94cac46e6e27a3a9af355c885112b586825ca496e667ba1c1248a9b4ae2732b39a4c454cea31352368999a528aa654224c26c8acce72a317612950aed4a11b5dcf69a8aa6421dae25c598876b93e890debb19886ce44f6be2326f9cccc5a67b2b49b2e824a48d89aac41b5964ca4e562d424cfa24c6f44a148da65773d169a7aa7159887f0a3658949bd66750ce22a9b2a6f743cac1666f1339aac536d722a8f89ecce362945882ca6cfe0de9b2365b44cd61a9f006a4650d24a5d366f998b3037a267b2914b599692a6b5ce499d8d370d3faed82bd))
(packet 8 8 14 0x50a3c9bab450a648c8a112ead2cc2955a204a559986c223c3facc86c849388393361a38b3a787f29a8f3090d20f2594a857641c2850a46c7f4d2064954329589ec26d72569294f52a25361928ad17256a152e2b4510514a8da9921b2112956ac4368bd465324dd2924a9956a854a930bb47856bddf64a462ac4948a3ca55aa10c5a48f79ba5290849cac49652a127afb0733888f50b16c299065628c5588852ae93a84429d55a525210e25382b63e7f408499c41cd5a1ec67498fb53a851f614cd6c4a5424f6b60a136a9c7bd4c103613fcddf74d528ad4f48f9031ef1f5688f4ad3750d862a2f42ed1e4a54ea11474354e29c53976a147c0e0ec3))))))))))
end OMA.W315FirstRed
open OMA.W315FirstRed
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro r h108 hp hmid ex0 ex1 ex2 ex3 ex4 h3 h15
  refine closed_to 119 (by decide) [105, 151] [106, 104, 157] (by decide) (r_init := rr) (b_init := bb) ?_ ?_ closedNew r h108 hp hmid ?_ ?_ h3 h15
  · dsimp only [Bit]; decide +kernel
  · dsimp only [Bit]; decide +kernel
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl
    · exact ex2
    · exact ex4
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact ex0
    · exact ex1
    · exact ex3

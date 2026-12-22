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

def rr : Nat := 0x2000000000000000000000000800200000000000000000000000000
def bb : Nat := 0x20800000007ff500000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem closedNew : ClosedState 218 (rr,bb) :=
(br 102
(br 124
(br 121
(br 98
(br 87
(packet 8 7 12 0x5147928aa923a20a8f93b0c4792b4a95246d0d0672da1a894fd042762a24d3f01127266717d82e96c32d0621a456c25d2d8939dcf73307b29a499c8cb1ec3dc6e827d06720e56256672dad53e4ac45e573923a1c539a2c9c2d74541e4e09d12e8f2b0bb278ad842ed2b22f0d4f8434ee8522e869c52b4161a044698605d8aa4d6a24c61a065256ca5ca41de3a21e5210ecb8bccc45d0e2d51323868424f6890ee8703b3e81c6567d25621e66fb40a4d7227c4ae2f3313925644ad52699d142991d4a477abd6e36b1)
(br 101
(packet 7 7 11 0x39c744c66f29879dc6ba3c5c91e45d02b5043c566628f6353c266527787813e668703bd5666d78b85550f1708bab9332af1d9b89ba9f330fe35cef5794c24438ca5cc5656b1033ac62a4392b35d1ea527a45c919338b97e1e22aa947816243cf667171336ba2f2386886ac44ce2f091092069e8bc3e6e9f)
(br 122
(packet 7 7 9 0x3064ea314643c4ad0f1554b0c2ec94a8e1287929147232464a6574724651e92948a3a0c9e2a051d850f1515598ca423547358da6495967152d743e4623c23c23e831545dac609312651ebb93848e1f5b2661ce6b5710e26493549015acdc91c9e369f)
(br 73
(packet 8 7 12 0x770ae890a35c9298793726f358da645197221e6f54851a3682c245dc3d3331087cde3a26628d730909d5dc3e4e23b3150636710b0d15520194eb1d5aaa6370103bcde3a1dd091377d9964e5146505ad14ca878d90f4345aa4f1b4fac446c9987ab92562666236a94e221c7f09585f8dcdc4ad1f275aa7d023ec5c90e8921e770ee16c11cb6fb439944589c9ec45cca853ea7d63490999485f0a525aee2e0b9239ac16a814faee4e09f5ac044fbf45cc5c549725566258c265653c9aad42f8b13ea7c518732bafc588399741269aa33e9352635516279147414c9de3757)
(packet 7 8 11 0x3f837a0446c5b40a25769f0c344824e7d37ae5324dd62a3162265762243bae44e47f448633ba8eb15185709c906fa5b117868a0cc512bb1820bf17869bc8d8899891b60cd4958275d84064e8d8530ee2ebb3ba053e204b12ec265121123bd05724a48693345e7b2358a8c60844c5e1a1334124ec19a8b516a0f67d32ac64610195ad44e5767740a7e9285)))))
(br 128
(br 141
(packet 8 8 12 0x49d7aa319223a93a14a0a9b155e86b7aa5c28c8e117a2d5d2e4a4abd06ea131abd54a7832d966efb0ceb58e94f21e66930fb242c95d84e92f5f2ab179993f5148b9eb5508f2088aaf5134149abc5a8775d933266bd192a94b85851d93af5461bc33d224ae4ebd04eb50b5968b549aed3e12caa917a0a4c869268902d4925b40a7d5e950a309598a7caaad6ae049c76ab619b8bb0a3ab92b39a4c35838a5526bd8bafc3d67e04eaf4df330575e9f613337af44cd0e266bd3794c182bd999f64bc3cfd2e27c7aa1c5eb3c931ea3ee8a9d0935888d28c5bdeb335e8b17d8bd13f235ace66e2bf332bf2b53c4cd374c69a4e573a784e6664e66f81aaaf41dd622b3332995960987093c3cdd4f3075fa2d262e9b)
(br 138
(packet 8 7 12 0x1c52e1c5aeaf07f49b2c11ea911e9b07149abdae173592b3674baf415f597d8b927f4da795f093acbed2e11f4d033a6c8f27e99a4df7611ea57857b0d1e7dd168f2b15ea78d723ec22835915e5d4af43d3e1a1ae9b53cb5172cb5887aad411f61a0ae43589b9f94916365d9e66970479fe821bc3789f0de9ba7c34b92722e47aaa4de8f99b5d7b23272868a2cac26e66a31361f68926d47391f651c86d253671579331262d73386ac5964f4a388923666b92aaa08a4a6e670d5ec5c9e82f5133d133112fb5ea3ec24b440cf460d142d5ea3d49eaf53a2051f614a94f4f451d04c10fb9595e7a828e966f282fb5ed857327)
(packet 8 7 13 0x4ac5fcdc9b9574de56a94988f20e2537d9bb0d031d29e27b3347a5214f5aa1c15e4f531bad7e661bc4cd7a9f09b99abe9ed786c8c2673d5c92d4c60a25213abd1f6afb7a542bd8ba5859d7942d2d73458b85ad62fb1659eaae1264fcdc4fa0496859baa769e2041276bb2a3c57bee8a9505dd5e6635e7e35e7a55c2d526cfa2ae63b2707dabe0a30dea2972724e20457a56aea39795a867cfdf72b0b5cf4a5afeae0b19ed2d9717a2851d960ca51d37558bac425696a38f5b3917aab0e5209b5885d5ac7430d33a39898ecb45f54761bd66e3d4aa9eb330f5439262bc2575735a4c6ab524e2be7e5163afb3042be5655483aae15f4715f57c5c16664a54515ec98bd357321)))
(br 92
(br 103
(packet 8 7 12 0x12126e59d37908a7d845a92f4912ebd8accc26e668ea4307093ab90520b5720a1474cc26aaf59087dcfc126fb9fa5c028afbbfccec29343d1e2b2b15795845cce2a214a98488499ca488f4ebd5765ac5aa3cb5c8423cf5b8c2453e6248447d84b5cc6570549c9c95833a5c8ea6c4b9594d9de9212f1504bccdfb31097aac757a2ee9712e21aa9abd541fb33988990b2d55335b9a8ab9dc1deaf330329ddfb658ecdd271b)
(br 88
(br 87
(packet 8 7 10 0x21e9e485f73f1ae19ca48b2d3eaa7149cac90a4e213211326b81da4cfb1595d1ca6a8a17485aa9558481de0ad70774568f554cca4919212ab0f127b5c553229727099215af2b8485f2146bc54484ea1f50b458bcf40ee9b23428e774c88ba3537553a8871dc3ba5cc901deab096ba350a4f43ecf7690873a8fa24c4b94c7b55053aa895d570245c9310e9921271a4a362a0818a9f44d90e1f4ef55048e937130c360b33)
(packet 8 7 11 0x9122e45c4cdf65f49a8c16c6b905939ac35d3340927a39ed46244aa861264f75b09e12d17454d8518911f68a6515795895d5e6609998ca4448b5e2ecb2709990cae8f05499dc1dc93d1c3b85b32ccd460ee1dd0a48d332d8891e87dc548bd14caa3a488ad548122e2142b99e560654293e669365a1c949179992919c5553da2c5c8488749e5208da2c5e6749429090da48cf71522e176b20c66b1ee47335e81de66bb2368bdcc44a4e10f378d9ac0ee996b81af33a48d7b2dac849558ba0b5735cac4867e474226df4d99bed2697))
(br 93
(packet 7 7 10 0x57c8457c9c8789d93890d5c90d2e2f3d127242484ef574e8770772162f490def54d9411417aa7b0946c5061b1727a1748daac855f3310fa399627a98c5d261ea3d4d7274b88d9331bd3604f331bc6793bd48788193a4d1e454456671d22a23cb612b091131599a043891b1022567b274792726629e9393c55f74126a9e9f645c47266fbaac855e99)
(packet 8 9 12 0x1eb0943c8b8956bda424f6584a1e49deb4111d908f505b4a8f61209e91eb665a547706a9b87d544784dd6e629386bc86570512e579171ea8b9ad0f1eb21be90f0f593a5705498a3c84414ee20a934bd5c41642af035b05619aa520d70590bd486921ab96157b2417186d153d48849e0a77107378c9174ee9b0de26cf69798af6669d05a9f6815783ecf6422d423e7a07a259844ceb681a4abcb5834d251ef5a089ec840b247c8e7af54e8691499393d4ad33a398ca385aa3cfb20b491e9554aa049f93da39174fc3ad1eab211f64a68e8b94f8d8874a4b0a7b6310ef59987dd3c0897d984d34993d052623c4691e6f1491aa244c8a2946fb9388d35e669303dabc9712e6f998a90f64d98445d3612d5e71918894f48d9f74f21a5183e8f66122e2b9c55e4f52f3349d057b15))))
(br 134
(br 138
(packet 8 6 11 0x3ed1b282137492be9f23049a6ca0bee664cc57a2465a944cd96b191d9c2f6825067e16737af64633cb0d1409d5e8cf7aa6ec35f196182bd7a8b0d05f76799a5c49a6a18215e7f5ed04608a4b044fd057a17a2f4afada6c43b2ec627c525822bec29ba7cce46d70bd9e84ace450646bd252cb2822c67f60cb69604fd06932329329112388bb141b19fd832da78a0af457d246068a146b117ac14b6aa1c4a2dbc57d8c52a82b5ac63068b67a4a6cafa820fabd162cb60865ac4c1a2cf66717)
(br 148
(packet 7 6 10 0x1530914f4d977330a98393712d48983079a93712dad8becb67e4b4a4b047a95596a56670745d02c30bf49893548851fb6140832bf52213365aed82a5030a4c82abd360aacdd333aa6c7ea944284d927918499596b1)
(packet 8 7 14 0x2624dd62424b59ac6c26c3ec4e66e9b58c3e3a4c4b8d2caba1e98ac62e09f65c5c4dcacc5d96fd91cf4608938e887474fb08745d82123b2af6629b1ea5e9615793153c22ebd2bd93454dc6c043d6e469aa5458e7e4dc5960f5ba283790f23a7a6d82052b066f45b891706bc8ebe14f6bc8ecabd98cb53a5254f141abc6cabc74145b8c1c3f94157cf52a59cb4a835d2d2296c6a089eda6d74912a4e5022d6a560d5537175d9171ae22f392ce59d17afd145160b6557838a2e932aa1f47ba29079ec8d7a30424eceb183b95c05f229fcca93b5c5e929b26e1376b8793710a514cb550e2a514b5f09b071aaa4cee1ae7726d3f6b8b8c4a7c294f21fcca9b91b2d6333)))
(br 122
(packet 8 6 13 0x6babe532b17e99c8c2f6662742a4d62bc27a6e662bc9b5db0c4ce62554ad89b99b0d4651d6acf90c1c4cd268d85aafd276791b051d4b554b32112b6b94747a4d32af1364aaa653090fa2f5360f648d36bd9888f12716b5ba393111f0749e674546d770f06b8d860d3e5653c23e825546ba7a66464cc4e94f2753323b389f852d3b6799c8c99abf2b4b899d144785793b6113353d5f294cc8c90982242af94cae8e274579768f2d25c69b2b0ca4e89f12b4cabd034f938c10c14eaf5af15)
(br 74
(packet 8 8 13 0xee4ac3dc3d3ebd02662e264c2a54998729044ccd7a2a4bd83b3c0ff47878714ce2e8da52117a289b8dccd3e12e27e2e49d5c4cd1b12717a2af44ce1e0e2770ef338b9178dcb53abb17626727848cb1c495a062a4cc49e3a28efb8782bd961f09f08d44abe42738baec4850230596246c15ec568a2f66e24c25e2e26498aed26a50239848f4c826d332123d0221e2435722e9b6b92b47a6526af9485b24c3bb048ba6245c3ee1e838c327e2e81968fb1f71749aec18c711876140abc1be664c4988c1535f67787896b062a27c6f177318baf53b3d)
(packet 8 7 13 0x25a55535abacabf8db3ca294513790a376549854c6d7a12399d1596b120a514abcd63620e25649d160b2146eca4245d93b051633703bc5c61c1c8b8935fa95762f482b2d6345a388da948d97622f1b52cb50508f162655e91b16243c3c9690b172d843c3c37c5d2645c1527d82ac59745998b1176850992957e35d6293176515051328d58b2e524b458ccc48c7d579374cd972114a126a59b894ac64f090af30cb1948485633725a7e8b8d2c4ed5eeb29528215763ed4b2d0295974b5dc84ab8bb96cc4a489b1fa7d65ac68b1709092165ac66e32ca7931596135b94899d6c5291e194facb13145d76fba2c3c0a32124ebd1275d8499c446a055e49d7a8fb083ed4a58893bed1b6119721a2c567a89)))))))
(br 141
(br 103
(br 94
(br 74
(packet 7 6 10 0x27e62fd0c1a282cea72d48898bf5334f26e52d37969373044eacb31a2bec2ab319489126e196aaa380c5c1328908f83d966226e96924476622635396a1448ce602b52c2107aad4e322e34f29e8bb048ed861a1ec499dc6496b83c4c4f926870e23d84ea4cee41c99122a337a6e6333)
(packet 8 6 14 0x22b2b1e238d550d08ba7e8a1f4895acc42349151c04515f606e6f32493a784261b390fd514ca3250b312320756494f37d4e1b330c79ac4b7dddd2e1f4c904f9f62b191f7010fb3890a80c766e03e8dcee594df4f16586c241934db59191923269355a9cce0e53c80c544ce1a1473780d545561ac1155998aadad2998d162e9b0fa96a6e4de2a9493945c96893d6e726f136c9868b513e253459383e96b45b2dac8e89b5d9bc2168a5a88910a48a6ecac998826d0a2148d245471708564946b580acc435362447da751e57ca4cb4afa5b5b098b263a4ce5a530938e9374c5e224e5a4cd494b42463b3164d950a122752662466225c9ba491749a16aa24c4dd1b1d08d4bac49bc062a26efb193311364752eb116626d1e5543e864916621369490eab5342a468ab9))
(br 150
(packet 8 7 11 0x4f9948ba8c8385be670d8baec404925193310a98c5c18e0e4c62e485177da757613321081479653250a1bc8ba152731085648a3a9c056a95094c5d4621b173ed821fe7d85abfeab190774acc532bf1465a878c6501a6840d544c6a71726e56d53939f68f2d840c344e5022ca9522e8964cc4a99377dc050ab309b998a2cdc2aeff4e81d69b374dccc24d4b24552b547890c049a88f11e775da7413386a54ee9b60898d3c48bec5d8a4ccde216e629d20e1dc9994e2e525357da6c43ad50a1034912efb149097a9bed76486aaff0c1a49377d8ffaacd532b9)
(br 73
(packet 8 7 13 0x857dcfc988857dd3c3eca79217dae4a79017dad67e514485f65569eb94bddc3261a4acc914542c05f61378726213c6b438994dd4c2d5217dddeaa26290aa73f4ce9ea710d98c9c4c97e574649f42394542bec1deaa995c84858afd10b015acdc7f8c54fe4e26427a6d762045da6424e8f26502c55a878a8a85132770653b9458ba6c4d52256d02b55c89b4cc27dad4f10a2123bad8b53c45a98ea7270a2a6d27a9a9f1753d248b9334f86f0e64c9dc4ae029a94f46662675a84de3b090a7a6a9599c4c84b339deaab56280bcd6a316a4c9dd7e098a43354a99c9a89ac74e67712e076993ba740df4533aa5720ec349494d4760bca3e03458cc9c40442d165246416c852e85b64d56622328f21b1d04c8ef07559a9cc988c5cc535c19494664e08595a326b1353153277bb92d4f57)
(br 66
(packet 8 7 12 0x4dc53eaa9b90db8937516c24ad3f4de031d2aa0972b628a78b353eaa5554f4580ca49495586ac335137a289f258a74ac8a2cca31fa12e2e9f2f84bae45562e5aa545aa2f4564822d945560f6f9acc49889b868c51364bb263a16b374cc89913998c52258584d6c53884d55721dd8ac19a8378b125a9c8492e5984e5029f5a84c92d4ec51094b855c973553ae4ce0b198a449cbfc98b254d157ad83253ab9788a316a9f58864cc453ac68a2c448a9d83353e85dbfc4c6aa326a643531075aad16d69b1555c91d62ca62e4c454d6a8109b64c745382cc9bb5c5ca9ad50228cb37f84ddad531371d64d160349)
(packet 7 8 11 0xc11824e44ca6d627d1761f522468bb78ae43054e3f5720e29b08ba6e66c1588435829d06f11582a722e3047d539314eae421a714d94e0fb1911799c34244dea760ac68a6513e0de714d84e9c49958860ce460a6759132589833553886aaf3526aa2d949a886cd426d1f195d90daaccd727501c5fe975888710e4ccd54ec526247840a7d32b5)))))
(br 139
(br 128
(packet 8 7 13 0x14f31094bfd2e53d4f450aad150a9309ca6e8a26cb5ce45ae72b55184dd14ff60853dcd2602f29a5c3190eb312648e4e5150ea742d24314c651539272b5127370a743927555187f94c629fe2d737555274542abc7f9334d8b529e53eab4549863579310a39c95599c543589baf8c1bfc93aad150ecb18210e9b29f57131aaa922cc9b57c750ac90af999264358221b37137a2cac4d81dd3d2773141a7a565e54514e2f8a0d15274f98d5c5d69e4dc959a63a2575757c9594e599394ddae8b4942895b1499d542e677629394ceab0d0ff9ca9e99c542144b2827718a7f92baca34a788da59bd764ac3ed3d2699d15969f29a5a84aa9f31ba8215766f2ae6052a93085c0cdc658934dcceaa11d9bd5455d4f98dd45f6ea28c2250a955a89312759aace61a2d4b7ccca493710e9baaa8c2aa9b99b062abd)
(br 138
(packet 7 7 11 0xa2cac25c43a8aaf10ecb58d5455562163375192b504a7a576d09f13e49ac541a788727c21d26b195d5596c5112102af32d624e52d25b4f5d94517f5504dac6aacb28a4b69e25499b2d2daab053f0d099266711021328162a7e82554c504692739448999bd36a30c61e44dd4d3ed553e4ccb896f2e375a9ce42d5272b43b2d6216b4b94f2b14e14f869bd2ebb032a950e2950262a7d8349)
(packet 8 7 13 0x95859ac6925145156349aaae45552a55cabc3cab8a6a4d2acb024eaa915e88958a168b31141525fa25c87658a0c252612e25ca7a79390973588d53d155e6312b29e8a8729210b55a2a4d62c523a57ca2a82af9584ed155d868cb24c2c55e439575ad272b1965e8b5d160e2c4306828edbc4e5635f4b5370d20e2c50a2569f1418492b57e8a876592babb16aa2d7452522ee5b552121636ba2b1429575a9843ac4588a5b783aac6d69baa83b90e9b14e65dfc01c4ee6f58d55374ddae8b0da48215629712a65a7c2c49586f9fb88cbc394954c5ccb6de28c951732d256cbafa1c3793a4c864a745bd0e9342824cee57cdebb14ab116f0df5f5d88728ab558e759654c91923bf887a8c2253e85b5d16922fecbd7c4fdbcaca9a24745af864a16a69d96a6e6333)))
(br 127
(packet 8 6 11 0x1eb395d8b94985e9acbb2c25dae6ee97282183455d84fe3aa3a4c9c5da121ec7aa5d1d0b98e9768f12a292b15cd55332920e4e460de69e2eec21eb4f0fb5dd245d8525f64149d545563a25b4f0995dd245d963554bd5c96977075cccc213579a81d9353bd5e660894ccea94abc7d8974ca4c4cd2e2664e9f5d8999c49f15e32c99aa93f2120e4ce9e19c4f8933ba64a2ca6aa20f35516c227d2913e3ba6692b18eb1496831a152e0bccb69e54a5d2a4752d25b4159899d2443ce42aa62d5e671d10e94851926b56296745588b129e9393991ad4ad98722b274b6e253ca7cb69b4129e504a7ab662d36af334f89f0d6975545565a21d5b1625555b4788959d4e72b5093d2e5afb29aa794d3eec214614d0a97aa883d347dd3c5196b6106b0d677aba0f554accd7b01)
(br 145
(br 153
(packet 8 7 13 0xbd14598d7cde9b0c6314f659480cc45cc34df4f0bd53d2e192b913a5326c288324eb014695d5e0f74f0f6af101468b11aa6d3f3712e2034f5781455edfea69b12d80d3cdf071ea53d3ea727e305ea4054903e9367aaff4598d7c62845602bd4d86294d974f27e4369e0791396c2be8f2db25eaa7c39655248783ed957b4526215554d16eb5305ed65ea26a404a74d6ab59a9dbcb897f0c36510d5149371c686492d137315e898986e38b192524b2cc57a2a501b8dfeea4a53130b2db7d3e0e13b0d0c1868af58b24b096f13e86a6cacae44f58d545becaa2a2b39292a79558a8af2c2bd03ce2eba4e6ab6f7ac066e87)
(packet 8 7 13 0x4fe028749c4d927a5d04a083d92f4f8a9014fc23e972705aa1f160875ec067f41c19ac4dd3e17b3980887cb515a790715e5727287a1ca7c55320af37135506c29ca1c1554295e6e5041128f5e9971504fd3c3250b5d98844af672f5282aaa9f2d43c056b6f1017aa8a265019b82cd3e2e54627cbd47c064e2beaf1bc196752182dc04b310e4e9f22a6292d25b212622eb312632d42ad60287a78c510b010579698b0f27205765a7d8a27c8aaf60337a0d6c4fa5221ca7a7e0246501203270a68c94993d04808b621515516934f57847cc44c69e2598756c216634f2da7deaa7))
(packet 0 2 0 0x0)))))
(br 131
(br 97
(br 149
(packet 8 7 12 0x294af25a42a6c29d211372d38c04266421332153bd429d219981e672f50a77a95f450a77a84854ef5a2b06024d4a2a144e92153bd4828c14dc06f27d19e4a54e1c48515e242af539cc10618cd6af5da052b551162a4ee2a50e19ccf132875f842b3c33c6721e2c4ce875e86793a877a88c679760e345589dd36162712642c4993b878a64a5aba144a532f553cc4528cf15f01358349032d103015d8a51ea48ca9c3e02b54d87d03b44d247890525602af0a98ee1ef553a3c264ee47809cf26b13a3b1324b53890cdc9d0339ad0ea910f48532a77a842a74096714a9dc29c5da16ee129abc268e7309d2e842a550287077448bb0f26b40a3d5ec5)
(br 153
(br 77
(packet 8 7 12 0x2ec2ec652ba3c5aa1c4191720c1ca1cb2a71762051e2d50f2d058d9d0623286974be2531304fa98a2a768f19378a90b132d1c1b89f2309d1b883279bc2188c89da29465928b0d1be3d0e404809d433cbabb03715c1b8ae4537a451ebd2ce33e8e0875388f1835580c8d21c792327f21123388a340d141479fa764208786a9e46c111bd47a8526ab6b98894d1c55652f59096f25b8b8b8a2bdc3c6aa28e91a2e3caad248b96958e8f2d8c94f16232693532a652555b5ca4a2ac6a9c5e1a77)
(packet 7 7 11 0x2a44395e9d0714386f5192d47c04938f591890abe02c50af3d6460a51be1b49488f515d531eb2364a9c0dd0157891bd48f19ea324e2be46246af80b16b67b0489bc8511e832035b968b51529d09d90c05ea0909d552f562a2c2751e00dcd6813da755e2ae8312d12d1b86923d5d3a8f1dc215024185f1026b47abd2a1214cbd428a1453cd62148323c899297aa66d24a4ef47157c58af1228535c5d4ebb))
(packet 8 8 12 0x9edac9c8bb27ac9a69499ad6c2bd7615e3baeeaa2f46f272a49dd36242379e26b12978d554e2ec29e42f50f6af62d3cbd921ca823a7b90b15ff3f08cd148788f1fa8babcc422426e32f7a28af26e1f2915e2bc94a2eaf21b5939155b5a72314629ad092d2aac8653574feb606e41abc4a53677131419211069d3c4d64a43c4d6753ba9c55dfa15e1e4c6124255733a3d77470859692d7ba8e17b5532a21af553cf4f751c7b94e19c87252809ac43d1cf75e847c04a388787a9dea231394b6027b8f711e3dcde272651451b9d50ebd0a3a6ec180bd4478b4d8969fa94c344050e3d9eac51ee5e8f78e8c518afd17af79c87b101438c53dabc4354f499389ebdc47837a8e530196e56b723)))
(br 103
(br 149
(packet 7 7 9 0x2e555106bd042a2d3a17c2e5ea5150647c9ed6bb098ae61224e49de26b2c6938ae2e48bbc6ae4b4284392984c8456d6b9aaa7277aa9c203179c96b7b847ae44b968bb2e423c8b92d732d428a5c5c2e68eb5bdc9988584864ce45c9762e7f5e9291765cc85ea9b)
(br 165
(packet 8 6 11 0x13228efd5aaf425a9f2d14f5d947524556a6a3af5373328e556660b93fa6cee2d484a8c1ff55518b905f4ed5d77337ac8409d2e536779a95502e48afda3a93315e9551ff3908a264cf477ac4c5ad09648b58082653a0b54ad9dfe830b92b8338b32bbd6d67fa2c3d5354c8acccd3a8f5dc9c09c9fc774dcce923f42ab19273494dccd7a2aa4eaec3fe8e2aa6b4aa8c134fa1727fb38f127a95aaa6c3493d42ace5b17)
(packet 8 7 12 0x176f71772117a1ed76adce4a28f71735dce6df471761467b16abbadc9c3047ab1413c63a38b5bd4ba51c428486ab633adac96a745894a2eb90c9869191ee86dad622629126245e1ac95c9dc54894c5c775ccb44854648490a44c95cbd45656b4181bcbb550de58c8d16b1b9be2f59489550ba194fe5253137c5ca29821bd22514e319a391920b1720aa964af5362627f23c25aff868751dc8b0ee7b47a742991e22c318f645c96cd61a770ea3da3d3a950be5bcae117198967f045e1abd242f5b595c46434750713f916b13ba6d7733)))
(br 127
(packet 8 7 11 0xc99993220262ccd0eaf19213396af6025f82955f214058b4b2464d48688759a15628b08ec258a484af09ea9aaf99c059228c434c5998c54b87f59a144e87d4291d9a86b4048ec258aaf589ec5ae8e51e32629214e490cf4c527b018b9390fe4e62f3d242c527a96c0646cb25a3d4af9084267b4d93857cf457aaa1fc112999098e7b2d8b8588c523a5ee527f4c9ee261629723c628c50c5bcd5c8698aa54b8b917a4ca555e6312a4b4a62d321a791e25aa5172315329723eae23cc5579ee66bb)
(br 139
(br 49
(packet 7 7 10 0x2cc5793d172af53cac2e490cf65a2bc96ae656172af99aec5f8a5c65762ed0a31462cac2433d968c59590d99aed5e2bc578afa5aed96a51761ad4e12e8b2ec5dacc25cb335933459775742862ce428c2152f57629ac4ce1abb5789c815e8a5c99e968713227251e432351abd96b1)
(packet 8 7 12 0x1010fe4cea6a311321b5799a5c6293326659933aba15628b0a73894b2d73358a5a15394a027f25a4c6c64b6974721a388869152220a774ea03335ea6c1374ba38a503a8cd629b99b2c4b49ca0227a2c68f7bc7af415960b265a2aa37ac4bcb24a6901aa8b1a2901202c1ace2d7b334d91931496cf496862abcd60b39bd7ab14dccd01a5880a6c27a9c266b127899b254e77040ac5012034935abc4055e4057e27a29667a3ac501096304809fea7334daf52d95854e672b40408b4718b399193d14590d1e9651c172fdac93d07db7d568b2304f4d8d75399ac59687))
(br 153
(packet 8 8 12 0x3d44da5c21a75262995892ecb29e6588f4c87aa64ba9965d52d11a1e9f6b2a28de8eaf0c19699625ca71290b20b9b1cc603052922e4526cf0db19d536cb5886b13a9712ecb1ee2e6020b93f9314e8dc7b8f73f91f012c82e4fe2711e5fc658ec929711e0ec7fb1974ea0ea453d45885313ab19644e914467f0a65171e8f48a6d7a6f2de51411b013257218b0147abeb63d4588b18088f64abc40458b155f4b35853ac516182330861732d80b244bbd4648379658256d637b81f4b345086a8ec64347da29d5622c75529f8b80af4608b925b016495954ca77a88f0b20b2c130a74328b9194e21fceab107198875aa86d11a4347c057a234d8252a31365a919316b2146813ebf5627517258c059687)
(packet 7 7 12 0x2f41fe0b39136f71ea3d64e25e9625d1610d5892d809fd36094cb53614587898d149ebf6c628f63252b1d96429b589fd9640480b1490a4ea710157d2c58a2c879019680e30d87ac49492996c058f5ea6c589e29692226c5ccb602cb4395b1216282ca6c3e901a5a1d62cb13a628b98096fa3821e7a43e8eb14cabcf74f))))))
(br 126
(br 101
(br 145
(packet 8 9 11 0xb912a9f0bd998a794f7fa7e421669f0aca3d4b3da0a2410f3aa3e821bd2e4ad0e4f50f4ae2e0feb310e10f3345d2ac11413f81d67a7d57a253ec52524668e26c4fc645795f4fcde661298cd748e83e9fd3f4f13d466ba2bc4c4fa9fa7d1cce51c2b8adcdc8cd1d175d18a988c52e62a3c4b98cd3c9e919a38894888910d2b9f53f334386313d408146893acf67226e561133348a1c9e93d7f88cccd3d86a7e2eb1)
(packet 8 7 13 0x5a848af54a122b958c644785ea6cae26c1f536b13bc3c11e895a86517a4588f5aa254a3148a9f42e5368c9dc2e62a8ca1d632b2323e858d34bd1f66e18b37176f1087629fc1951a931761058ccc4d7448f11131562a2c588b18a9f6569f24251c8ca7d6227c2c50eb58abfc1815668f372d618a671ae5da94176589b4c5bca7dff3d9084652ac10a337a443167a18affa390d4dac48ca7a4f68a10d4da5d761664d9bc33a1daea594849ac427d7613649ae563551292e52614b94a9576d708943858a4ca2a1d4a4f452e8f374fb165628c35e325c8c112249d161a9b0d79e894b5e323045650e816285067abb2fe87d161aa5017eab53176934d95e0a31554090d1ba6ea675172224b9a2a450eb127a3169230416c7762a066e09562b04aaac45285d91958a6ed74586a7e6717))
(br 94
(br 92
(packet 7 6 10 0x2328acdc16319455272b20a2da6b58ca424e0a2ae91c165251d9f3112b948cf98c242c5154d859c64a2ac65219c2c68a456aa6ba4e571712b12342a3a7b4b8959231330f3dac55e2ab1713143c8c3f91767dac28e776798f919ec3f99e64837b3d228f4d8ada4c4287726e1e2328548ac54733)
(packet 8 7 14 0x4f8911868e67849c3e5214767c4d2344cc451428d23553a8998a9620f1a2a9426cbb60ca4ca3c499a8ac128a998675aa446199e515ee07bb04d624d1f4513e24d1f55999d46787516679608bf146c30a33591d59c5d232911e10e990ce7312333a3d83154a8cf22e67cdc67a2f291159b8d794bfc4a62e918abca4b5252a29af179599c48c4dcce524c458ca5327b19e2d70248d33264e248c516b333136b548a3d1319051aeb298ba263dc7ba54305fe11ef78cd4c255fe29e9b43cff49ca4a094116ba2c652a51467d253616248a6d471799802cd16667551a6c26d0e137334fc56470d))
(br 87
(packet 8 9 14 0x7b1368f07b9ba7c29d76c313223e6e3244567a474eeadb14f6149449219ea5d76ff27a55cabac6d651c5c2ede2192a710262aec29de36b0c5788339ac4caed1f4761899d5c33d1c16299062a0c58d5e436ba38c9316667b0b93d9196189799aedfe3153d2d651cce2f1321a21d4e4f4ce21c674784ca9d464342534753c67024f5411335cac44e533370b987d1cf607519cb215cfab113d27a7d435629f4dc8c25458b15862e6b93c431652254c578d5e2e51cb92a6a3b14628b9315620d77b035b1563174987d0eec54f8a717ba3b15876b0aaae4c55891916379113090b958835ac58b17498a3b153e29c12d26c561d5cce1f44c853c151964a4c176814a889929a390e8162b0d1f2b)
(br 73
(packet 7 8 10 0x10f19e8aae53d162172d77f96153e530d1765c8d728e51e1e9b10fa3aed1e2e435dad5b51d24475760ee25d76ff3dd5c5c9479894716342c5d8a2e4948c387b146b8d72d5123c45aa058a5cd26d609914f292bb143bd4c62d1c5c8a2ae5624f6aa3c461ac58b17ab84554f3f119a68a794d5c296af5316114eb98285aa67618a91d16a2d60a2d46bc150b578cd1d1f2b)
(packet 8 8 13 0x9b2565550d998cea711e205325180dea386c4c8ccac9953b0c228b7d1cf645d135a833c4d4ecf27a26c23d12bba3898c4d17a594d51c55505a3c643157651c5e6614e7d08f5da248b822e4b9bad502c595a7c1370f11e5d8b5a9cf761c66662ecf107b266995dbfca38b57b8996283aa449953b0c5c8814d499dacb7d1e62cf899130a3a7d8a12251eb6670a5195228f53b0e5617262cac2cc35e5658c5ca1b8199aed221733378dac5c84fa058a081598cf5ca4451652f1b599c172f126e6612978b1696a38b8414fa1374bac51d7fccc6296111f199994928e62b0e620b1aad1c2c4a708ba6a7e8f313ec4c318ce1626729c58882bc54e7d61cac0b9bc9acc5272b3948a72e42c4a7a3d54618f14fb165613d59862a8b3d171bc8971bd674f5dd2c5d8aaae626282ff9eccc53972162f14f6aa09f58a058b2b29c5eae85)))))
(br 101
(br 145
(packet 8 10 13 0x10527a3149ea8f5da286ba1e66b10999b84fd3cb1d1e0a27b1d25229f63a3c156223a4a60ab180c84a390116647d1d0e10e3153e5acdc35e6a3069f0993f8264fe9f43d8e6eff09958ae69e28c37a3c26cfed711258d522256b011aea508d3f88f5e88f4c8b7a3c95047a8cc28934a7e824dc5548f11e47532af2bd1caa847d9d2e4a494ac4b3936224389eb6747af5ae6f0c24794a1656212e47d65ae146b90b651a3ca990d4dac60287163868991851e4348f34a7e67150e24cd821332651e7144933146ff0875a86b9bc51a1e668f8083fd2ac10b390a245e8bd999177fc049b8c63048ba1e81aa90f11287d0435d533347b153e4c43162a8720a415e287d74988af27e6e45443d154d9bdae4053113726c9f32c550f3308d09ba3cc68a0875193e654062a1458aa1c0ca6346a042268b29153556deff9ec5d6339)
(br 139
(br 156
(packet 8 9 12 0x26626ca31464ba39fe87176122bb86848c3501948609539889bb5c36666f1324056a19417e8a1c5530d99a4c5d93d27a4f5febb9088acde560c115e8162cdc2f52643c36669f23a27e7a1e427dae43b15262428904f48b4ba2c042ab4580877079229958a93948489375313e27dae065c3ccd376b2a626f5328b5510f3d09b995220b590cee653ca6e66938689bc3c86a1251c2d755a2c04556520afb5a368b3d90d2c4f93d0ee4de7a94c3d261365a50f457bcac4d89b28d0e35c4166220b0d516929b136514be9fb581f53643d145190f22b5d27334092127a5545551b3d90d2dfeb1)
(packet 8 7 12 0x53d83451554cbfc2ce8a8483154a2ed333d90ca425c458de2bcc6a517d9ea7d772d0735792d4f821331398a52c48b790b15c8b1a29c5272b101475264f90957ccc35d122257612d5165673252b9498b32ed8255d3312b39aee624a499d5411aacccd731580843ede252afa3a8c18d7209ed7266a340a1c9884dccea6243311464dccd72555451314dcce526f1219890f9b9310ce6bc541f68a0fb454d9376bc3e5621c27b15b78378368ccae4a4bf6b87b5e6693588bb4b53720251c0ce9358c566f2b18a2ed6b98849ac43b98a819bccd3f4d))
(packet 8 9 13 0x5844cac43b8e61de9f0f0fe10f4f08f09dae43d862a5be3213158c046b945b0c65ee525310ef4f09b15e622629b28a26e527758d361f3325a2d63a4656216b4516a53e5a26e671d0339cec2584c3aae7719c8758c860a2660ce874a4ca1320ec633e9fd72b11ae35c2c4fe9908e62ad70e17235c23b15627f99d862b2b29e4c69a2634d3e8b122a991ea6289b98d366e2423ed1424c7da2829f4d62c85e3051333084ccfab1a686bccd1f1595a7c4e41269990b163a21b3909909358ae63b618a89ac84266322ab2928f1990ac43f8a348494ac67235cb5c8453d321fe1329b0c5696ff)))
(br 96
(br 171
(br 149
(packet 7 7 11 0x629fc5c88562a5c64a9c5292e5399c7888b1e31362819e4e8b14e2d98c53953130b7094784f4f15da54a2b162e9f14f5c98a5387d1eaa70a7358a747c1632172f516b62853ae43c6d6c533864a9c62a7d1f278488ca9c3c52a53d735509627c25a9d0ac5078a5440ae6aa12c40a158a538bb3c3f8bb4f8a50771cd3ebb4791913219c3aa3e328521e27b0fa2bd54ec3)
(packet 8 7 12 0x67cf64e49ca685067cde4ef509ca1acf9389e9099bc9dea2eaaea7b278c9ec46428dea0dcf6cf9390d7fd6c3d44fc16321534a897b7b3e1a09f7ac9dfe3c4a0c3486c9c18b6f4350b3d8baec31612266611e299b58c518a23d2153bd51631447c6521233335d8429eb471217aaec7b9337a8a3a748f9e8a38a9aa91f3d94a558609fa3c85fe0ce93a66851864f64e30ef624e8533aee2f130a6c063246484c365213f190528a53da5e9e90bfe662e428e9f628c951d9f0910a172cf7a894b3e9e41411745a3c053f191332f45f8bd80ca5ff0d9382ed338c9e43b894cf5eec3242ff8990d17212d8a33e5a7713e27cda8505c98a4b89824a5c0859e9968a9f5992d04fa16ce4cc2ce8b29aac6414a63949270a53198729a295596d3c5c89f4a831d3d275983f8e69f29eb35e8bd13f5503b40b14ef3d29aee2f4b))
(br 156
(br 122
(packet 8 6 12 0xc351c540a75d94728e8729d36c317a1474d147414abfe2a3fc21a9f33d1627cf76b19e18a86dac4352a7b0768f4faee4f33028e676b5392703ddae4e49e673567933283157f8b33fc598b30fa9da28772cdfe7b19e2eccf93a3e8f130a714e6726e2eca9a9e1e8f6189d22a4566654e128f67cac8289911e26c8f4caf423d8696a762a1361d51f330a34a89d4d80ca9d37a6d1ebd13a21d2ac380895a3d8a20a619469d016e1f5395a3d4f23)
(packet 8 6 12 0x12b09f95c3c2672737878cae6b091234f8b5d143fe8a678bc049a81029f62df62f0d21e16243c34c59384dd145394551c3495840cced6204ce4cd46c58b9dc4ad238a85d8bbb499c2da8e2e0c341a743d8c347aee1e22f1522ecf12945d874b8684dd3c7da1acf2463b8871dd2ac380cb44788ba75761ed3e3fc5dc5d6644ca0a5333037d2666091999bd47174d89187fc347fc551f3345ca5acc08f3ecae2a22a23e56c38787d5245183ec56b3339192309f3f93337dac9499c58e66a38ba6e020bb618bb47847b0d3b0f29e1339194d1e4ec5424f474fc245d8e60b29b166534ec5c949174a6965844f8cf3fd478f99c345a62e53e1e256c3418ff09d28c5448d3e5550d1f5478f99c052abd))
(br 122
(packet 7 7 10 0x61c548c99f2709f4d89f5d828e8f67c264e0a723d36c314b67c9c30e0235d462553eff8accc0a927d1f47998459768f08f4f946cf93c4c53a6e4dc9391562ae59e49c53b0c14f4562a7cce24ea721e4568ac322a8788792767dac29cb747a2a7d1f2b)
(packet 8 7 11 0x43cc51335c98b3522693a663148b9538091394dd61e84813f4789c9c27d5589ccc4fc3e6a851171764ac23e8f332dc540d3338a8fb8bd557251c8f4a44f89f4e84fcacb64aca3c3d0abb08b9f69d1f6256f275a283391f2b2db3e3233c4788cd148fa3cac1f63ed365b61c3c52e2a99bfe032d09d598a91869d47842d55364b44792d7d82768e51d4f94c5d6745328b322acf095a6de2b13e9170fbaa92b4a6eb0f0c387cb48c8ea4cc45d4675aa88f26e99bfcfb158090f127bac5c4dd3e4a5770904ccde8f2771f15129266566576909fa7cb61e53c4fcac23d3f338ac04a289f478cf51830d3a51418bb4cc652abd))))
(br 125
(packet 7 8 10 0x4de2ad713d78c9c49826f6b3fa04378f1318b589cef470f11af37b5a4e93171173f83d927496bbfc2bea79f83163a2062b5f3fe6e047a4ecb6b9388acdc968955792d3fd2e2e43c44a3c6291345c8bb15e24dd6b4927a80cb68ec3)
(br 165
(packet 7 8 10 0x12125a3d6d66bc54908d78accc358ee09b47dad9e0cf7ac85150f6d77f861a1230e433d0b15ecc68f130f52cd0e25cd7359492268511ef522a7a899c5602bdc793d21c4fb5d5f2310d448f133d0a1bc62b0cee25452562c522680896b0e1a31461a2b97a4a245886bac50a099202814ab0d5e11337ac4955ecf4d61bc80858a061ac3186852bc07f37ac44ccde918690d80af53717)
(packet 8 8 13 0x35d172124c4c8921cbcf6ae1fe1feb129c5e924346bbfdea40433c499ae4ebd10527b57618cf41b14f76b10511d9ed5c55e12102f586b3c98a92524f567d4e4f5b2524c68e21d4e10dc0af44c5375e8bd0244e3455e9be936b8ba6c18b3d6194e01acdf3d3148a2d211cf6f567daeb626ccf3fe7e2f4ff0abc9c4da9cde4a5276795735dfe1634926e2f6b99818aaf18a5e8c322bc67a09d4a90f4daf6623c433e6289098a25e2c5a4dac0f144ac42928978b14f62f59e0759ec9c1958b69505875ba3c4c4c48bcf65a29c1ad87377a8990a7429474cc275eaa72db0c588b18a88f4de02bd13398853cc61e102f58a821deac310ebd80e2d362cc87ccc4e88799abc2bcf5a08aab166613af545a7ca08999ed2a264479bc5893380a1d36bd07aa9d2782858a9d472023155e137557acde2a5bc57878b16932789b0eb723)))))))))
(br 130
(br 121
(br 92
(br 88
(packet 8 7 13 0x121256671f647ccea3136cf13a121204d6631333e92149e8e24228d2dfe7b5188b1ec84a04132424ca7b90a3f474d8999af5f147ad890d1c5166327999ec1e43da8cfa1ff2149d1689499dc33d16266cb29f03c59230f6999dd4643c45ca493e2c2493228cfa8912b32e6628c8ba4832a8d031549a1c3e8cb4389990d9ca427d3ecf61f4909479197a7b23e1ed07a39dd3229e2663b329ec43bed4619c3d9dd364cc3ea24438f73f08f99d764d8d729a9f8b0a2683277d89090e712126795c5526af01217dd55ff650aaa62bb298d7579387db3c84b26561172917a511415e917019988b0d645cce4618cff12b31a663e0d75b3ec3eed727131938771ac3890a8b44822ceeff56cccab84cb5ebe55c1dc6b4c9175fc5cad2697)
(br 70
(packet 8 7 11 0x28a5d360ee9b4984d9c425e66fb4ecc499a6216949abe829c82ab5f4bcce2b010bf0ee932de62a2c28f339891f90bed3a40c4851f3b83dce57a970ba24e49e566b3387b22cee9354890cac7ac8ca3a424063efb077abc242786e0ba4f118bd28e47a3e771d891acb31a2842afc9394ccd36cf121438988d57a4c43bc863e1832907d98c439ad7f210c612ebfaacc53a4c58a15e47c1ca387b9399c9493598a4257a5d7699)
(br 142
(packet 7 7 9 0xd725c40c5425e669d1020de49d064e1955924491a16670121249e7224f15149bcca6822568aa7f5527e126978ad26420d73ba4c839269b0de35c999dcf62ae99cfd2e9d98a64429312b51e2675941d362633312b4cdf684af52e1f7332561ad2e4ad092424a663333bd5c8f8a2d5d4f95c9d26cf)
(br 61
(packet 8 6 11 0xa090398c55211410874cca6b621c4cc842ed3329252263294e6b741a3c3c107659312eb41a4a661e15e9929298901b3a5c25caca6663078a87f889abd242b3674b84eabcab9574bb3dfe27455eb2a3a643e88e7583d9643330a7c544062b477d8f5121b2becb2ace41eaf312621276565d3e662ec25e42af252a0955908a3b2e62990519be2abd13a4bb3e972718a80901202c90af2d2608bc6b94a669e4046094998a64aa8c14c44c53b214c9315ed966723)
(packet 8 8 13 0x8503ba45364052e1e47d8aa4c126879888f9dcbb6091f18c2572194a2a2b7212b6ff8fa4d2e990a317afb8a867a0527101aec8e722048fa66522bc971163ed2ecf12e4385791f4bc55122bc3ea5d76999084b9154c89994b049c8a92f62b01087578ad49886913334b88b26643a5c3b84ace2a92b6920bb309dc1767730ab41fe977d90d459c666936786f1159592b4ce92456c2930fa0f599e153a15b15498c44eb0451e669c91f2b36d9484d0d749a3f3f2b347b088fcfc8fe2c1dc459bc9a1dc7a6116a25c632a8253e8c692894cc86ca12e44c54526520fa1dc8a9c5269728e2db3f12ebb0c2d1ed715a48632b6b6bfcb2d5e3e8990a668269)))))
(br 128
(br 147
(packet 7 7 11 0x8fa0eb12b2a79f61936119e4fd663ead282ac9239c9474b4a3ce48ad05122b52d64811264cac72093b2cad52ada2a3c4392523a92da67e4968e058a1e67239c8accfc4964347186a3a4739b0899d644548ba3ac4588a7aa63a23ec3acab68a9d0b199824d52cf1962b4cb40ac51616b549bca7a3ead61ca45895e296c394883c9552494a29477dc7d5a14747aa41ec7da755e49ac4a5a7d96ff)
(packet 8 7 15 0x26d932523aa382a5ff4d83ccc51449aa63b2b0ff0a9a2b3df633c37d043057630cbb568a95f4c94d9dc3790d3fe6697ab8cb16b5b6b860d9426d9e8d5068f1f147192d75a95f136c9047dbe970751e4a27cc91924fd242d69232d6fb498c6bcfc83ca69e1fe46c1e6723192a39239c82c60f633ee7e18615a977dc7c9f812ecf7dcfeee30e0e2c44f90740ad46493ac3ab8b116239ad68f2ba295f2b6a2ab31f13f5a8cb1964ff129799c8e1a48c58ccc95a3ec394861a8f634a44e56b2310d3ed5b3f2b65360e5353e2b67d8bb8fd344b83bdacabc35165b50d3dd255b337fc845a57a30d6a47d2328e2f47b138af4b85a69f2d162cb43cccaca5a9f8accad239cd853a032e8eb183ccc4fc97bb85ae66af838b4ac68f2b2b2152fb0a9a6acf334bc7e8a2f4a4c7c1af2da7c8c1f6a4ab52e2bc2ed5f4d83ccdff15))
(br 132
(packet 7 7 10 0x33d1508d8ad1c67898d045dd1d332728e51d8a16b67d1e4a24ec5044ac68e29a771174790d24a3856b3d632599bfc26e62197313fe6629e55c5890f6b08765d2d122a5eb31938cb15e2bd26d715590d5c2955e18abf46a8218aaf1123155e9358d1e5729)
(br 100
(packet 7 7 11 0x24aaf2571f13a4a61a4bac49192115f5ecc61a21b336790d102af9490710796a744387720f335dca51f61849a0440d0e3b9f494c941de668fa4610361cfc4e69f33152c194c35629b086883d9537253ed9e5354912e57d54fb1555787b4b95b2ae41c59b2d5549b1c366627409f9deeeaf93bec435629b8f90d29ec119f77060c1d3ac303bc348fd867e25ede1dc8b49ac652ad)
(br 96
(packet 8 7 12 0x11f18667aa44e8757d8acc7c5663efb44d84618c35d84eab461a56896781fe89a0a7c7fb0c7fa663ef526661a96a28ff1771fa093f2831f2d6ab95b5567e2c6833354c345553e4d921358c35d84ec859e077071ae20d0e9927c48d4761628162cb99c861b3918630cbd08d7da051247c8f89f26a2440c7a2e89f40b15320f2cf08154a745496223e814f851d772d10e27d964544bcfd7aa94d89f3ed7e89a29232475b2421eb4f12e25d3f6991cce1b3111a28d321b4a96188110e65aa5621eccf25a98ccc2969ec32663498626d62898687b083d3e1acf21a03b9edff0d45ac41615e6ae778f813a9ba7c1e1ac3568c7d6c65a9453c2969f0d51a2c3d898a0d5240d072257622d1f51a658b29)
(packet 8 7 12 0x30c9f8c324eaaad0f54d94113ac356c7c1cd8630c61d555acf23e0fb92ccd7e29b2527f151f6cf1971f56bfc1debe186ada585f90761da67e2d53f12d9fa93336786593e978fc34164934c861ce61a0b225c9fc7d269906967829307869edfe33c45a24dec356ca45689cc9424e7ead4e8a3b2c51e4a27f5508924d05321273f12656c41cfe8b3bcce92ad7f93f15ba0c7c83856e82a903bb1a4b492ce83ce5361262f35520f65b1d255b3386898a0e4cceecb0a52669324897186775494f15d92a9421e46a92ca6c4094f35e1a4fd471274f1fecb92a24958991fec32489922c678519de0f79228af0af448eea3132932d8652050ec519e4b94a35c8fa5c13386c84f6459ddfe49cd71966b9fc8fa5ede0993fb5c7f916970a488fbfe4299ad90d23e86c867e7749ab652b1))))))
(br 97
(br 131
(br 149
(packet 8 6 12 0x48d5d4f010ad5887aa9c569eb556081ad0e3d54ec1988af13167d164254c4394e5d15ec980a74998a7448f51ea4ccbb34ab5239c93129d922f43697a8921f2310fa4b26028f242202a7398ab95bbb845c84b12cab6aa08714e8587a24f59889915aaf6285eb04bb97b0147ca4908bcc869217b1711f239c890d668a0f59cd7c496bf3f0779081dd5b215383251ebb0ad3687a9b50a4fc3d3ba9ebe4859f57948c940423c5db5d5415af590de429deac5ad82250b4910e29c879fbd40be4b11e6344d5c7a82c4ee9b1279ca9eaf5303be1e92052ab6924fb18988acdc672770be0ad5dce4ee9babc5e66f1)
(br 153
(packet 8 8 12 0x80880d4cdebf0854e8c51ba1c8f1232322169f0da48c97aa9c4a4bfc64ff3b82755287078bd55a8f0c91130135abed67b20212354c05ea24455cf537c057e304b11015491ef50a923cde8b8a4ac5fe7756a2c23de22c4af0f12e8f1405fe8f26a1e25d479dd5a21410a6ba48f1abc5d4ebb094cb58226a36d5cb8993497882b53b21037aa53a55d1f011394e8539bd5a0b227b3c5395a6fada8af111e2a65f4382ca744591ead15386aa4dec17a842a0c4e82ca75226f122245e2119389be02bf0a7c34989658253e0213c2752960c3c1bd3b01a9a1c275222ec5d9ac489bd8215337d5e028f5e9310c15da028f24a09153962c9a98ad29262eaf398bbc4a9963b5894b0453e92b19a8912ec30922b164c34ee9b)
(packet 7 7 11 0x24e49e324b58b5b26227f358cc5429ed6516b622c9ca9c879e235a6c9ab169f291e2515131015f9ae5a1539cb3c4a68a4a642f543c4c68af71317b867ce44c5ee94d17164e47aca494898bc672cfa9ded36056ac691788b1d9e0349119608ad78d142f6023c50123f1630501aa8f162ce4938a4c3529a2867c34c596d3eb723)))
(br 126
(packet 7 7 11 0x3c442932122cf3dc48891ccde2a7b2962484f11e2b13ec943054e14ec9949fe19e5a9dcb3a1c245921330360a9d1f19182233030c1399471f94899849b3cf67722a19c52cfe535dc5dfe232c13251e155256a79fd5c9fd24918a4b251f2978ab424d4a45c9f9dd6224c47ab44ae5224e72b122e4e65627f2981890b3c679a438a42a5a4a45e2c5)
(br 146
(br 71
(packet 8 7 12 0x3d484cac182f535ccc4cd770f1ea2ed922ec99cade33f0f62d536115014cc9f913b492954e1e1b4369ae66bb53d9caf8c129b0114a24452b055acf9588fc0c49cfc1b491569ec848f10c9175e34d56a248f97607b64a249aaed5ac105dc7c78891306a72b4f8910dac156b3cee4049ab054d06789901192f58f9332a6c14fc40522cf959ac3c4de648f14f8789a42b3538f9bc9aaa69f6089490f37b049abc4dabb53d5c7889fdad4b3fd823246094b98c263e19331095dc6aef123e2ed1f56b066655c5e9791838595d4d4110db583597b590f6c9a9d2e0327)
(br 81
(packet 6 6 9 0x2971306f87ccc2535f7a8591ae972313a2736b139b5d2c7fc7e263c4168f6ff0916091f4da9e67572423ec566734b80c5c14dbf997ab9ae662c6809ae96282a5c05f727)
(br 86
(packet 8 8 12 0x2534b4ad3301dd167dc0e7e99bdc306ca0f19fbde072725224cbb788bb0bb62bc43cca54a14f29036ca57627d371f6087a9dd6b06f588852531f60a748bbfd9f572464fd7649df6246f195852e2695a9cf749ed647c7faec8f8772428b9cd774b0c578862d7c789de532bab94c2ee7224efb8092b48cc524648e72f77892b48cc53dc2d74b898679664767062da6263d657579499c0c5b4c4c94a263fe6677ab8a5c8433e97011823fe42789533c4ff24224de34dabcce4e27f0324f4b07d29f0d4dccc4dc8dee7b)
(packet 8 7 11 0x4aeaea7099c8499c258aff0c552894a948fa24a63da745f86d53895a9c934482254b1723a9fc0c2c41f4dc8dee3d424d4e1fd4b571ee3dd7e7b99bc42a4ee19c91af50e0f6378cf94bdc358b2874e835a24528a5359b44f93258965e23dc40dee7b8689d1761ad0e1293699523031221fc3693e2ca15e210a590429654a6b10a454ed5c7b88994889a46f17a894d2e3e530ca48c294da2528522da48ba264ad9f577899d4ec1))))
(br 96
(br 86
(packet 7 7 10 0x266f510196becb09fe096a92026da29091fe8951c7c8488fd04da4666a8f2022a6adc9d178684182254733868bb47a9c91bddeb392268c8a71ff330bb7f89ca42ff3c66659aa92b4a49992989dc4879338ccd51e14e7316c20e329493a4d4a59ccff298968d33547aec0b27b9bd3a47a6e3f57)
(packet 8 7 12 0x9d152650ba851ee23e3f192561de3f010d628d1ef50a98088745e1a23d172661ef334ec6491a1e7b83fbc62f0110e4cdee8bc357a24643e022a666870a991bddeb390a93b8809fc8b8593fbdd3a19c9aa03177880de3b5da7c4ae026747d5c7b9218c85165651a740a6895d90136a3e3e036cc646f1099359534cc89864d4e3e6d5da3dea0e228cd69d1930d23c449527908f42932459c85d21447cde2e9e42677d4e91e47c3acac8f0c947a2e90935122528fa0c94ccc41aa4cb191124e91e4cc4a6429101b64f45ae9e6b30126621e9d90a2606bbea74f123e5608936a3c2651e458fbd6aea7))
(packet 8 7 13 0xadc8c899333bd5c0f191af60252448c2c64755a9af6671715b91894c4eae262899ecfb26a919573ed5349d6e4e555130ee2bc7735d2c8abee2ec504cabe2a3c4b12a59e10a9b22e80bed12a726626dee0cf672880a2a79087980aa4b18a822e7f62cac538429fcb25ac2c61a913baec1dd5efb0751fc4ccea499dd160638b9fc809fe777da8c649174ae0248d2b948899f489aec49e02fb7f8f5123a4923486027d093a4eb6c57899c48c93a2c3fe26bb7885d9a50d80a3d1208f34a428685262e7748c0434894c065a4ac33bed26a91fe4a50ab16787fc4c5548b90a2677067c652999862d2646f7090dadf6129379ff5b44eae3ec80aaf5b9687dbfc999767757c9cf6ad)))))
(br 103
(br 131
(br 94
(packet 7 6 10 0x28cf61526b1e28395afc51d761fc8f1ac2764a7ba5acc8992313958d2c9893964a52fd182808c14ea1b2d9285cce52d123236730107f80973158b8b930464861489bc3c4464deb94889d1fc86984a9649ec226623d5e201c964de915ca343c62e13b19aa8f13e8bb8683ece41fd0671172fd98ac6669b)
(br 122
(packet 7 6 11 0x305466b26c2ed1e12359a2cbb4e8b524a5ad2c9994f2b78f91a2d462032917286ce4489331393ac8d1621d7795bc424635c9d0e4aeef21539a453853cac4e5fe2cca794c8d224a4369e4bb20210a9191acde20e28b116a712123e669b5ca34404c992848b2626176f111e0ee8f4e8f10ef214dae6667b)
(packet 8 7 12 0x23c2051e23e0227562ad2261620eab92c4968b3895aa7252436422b57611432a347b0f70d0de1ecc28f5c92110d909c4434165526f24a8c9f6667b58a6c9a892ce62e2532513692bc44064b279590d16264c943c464a3c58cd64a45d5386ce43c4b22a6c113928ac61b2909b4a4b9b88bb86cc66649492c8c26d7f3309b89a520818ba6d2964bf4122bf1632b9289b2674b14e4dcae2e22c9b10159696b314e2734b59ac646f1a4a143d8999ed5a11e751168d121998615c9ed36193130ad6490d5cccc22e46495361169b5ca342b59209d98d25731d4283168f33091b169e99d6c27454c0445ee2f1628a3c848b9215264af11e30159d2c808f162cac2166623c7b9294a48492b050156aecd32d)))
(br 126
(br 92
(packet 7 7 10 0x8aa9c4c54f1311a5266b1726a14e29e629b8f89329e0757056ccc9993389a16920858ea6d7a530fb498931175e9178fac52e47c1f71f49c7491d3c51cb198c4d4e670a4a055a23e934d878b243ed02ad349231130ef1f4daed1a26d230de91266f10fb5e8771f69b46cc63a8f10e2429712efb9984cd367712258965a4a5e267b)
(packet 8 6 13 0xbd9c89b0bd47a252948a4217b39295211fe1fe1351ebd485120b38e99652918c8ff117a491f4a6c281099d26532156b240da894a64a24436a263210ebf12598a7c3b9f6ad0d294a9e064a44a64a8d1458ba7c14b8cd153ea71f6c52322065248449577293484ceae9b4fab63ec11098fac24a58a23e890fa9b13e8fb166223f170a3a264247e52c52061066724414e3e975dab5feb1266297338ba3e207231822ec54d129b99c7e62305232076b266bb22e48e064a4a3a2428e8933a7f638fd2e4af1))
(br 96
(br 171
(br 149
(packet 8 7 13 0x41ab42040ba8d3ba7516bf1e22c4fe2b4b12022131f3c5728d3ba6c1966240408519985e2774d82dc7d5a20445cc66520c259dd8a9f0b93586b27cee0da2d9ad0a1e24b1365b4184fb14b945a9c0969703bbc58a9f8b81ac92970448b6c578a7e1231462a0446ae5161161126d78c9d4e6713629c7ba6d6214e9b08b9fde29f258b90b931a2c568c55892c3c58a9f16b9396b1062e5177725a9c46812cca9740a6c3e1e33328b1f1292589ca5e1228b1f8b84ea7c25c7d4f771d94c1dd021ad4e1d42754a1dc4486d8098d929f8c834897267533189f458a735c9c468204c2774fa6e128f)
(packet 8 7 11 0x23c7a95a2253f092525ca2c2637184a5c1a5eaa711627d39aa98b172428b823e8e93a9cd654c1de13472424864a27e13310ee8bcb5371f17615219c588fd4e8b28e4d64abb938a724abb9fc0c53c15b56c352eff05323cc518a2a55a6f4bc9cf662c4357eff0a75f84fa9deb274587b0f71921a232594353a10b274fafc93890d8cee1218f877869bd2ead5d8ad15a788549de1b2513e27d7b1921a21b8b29b5398c5c78a1a2f30946458eb21bd9331a9c7d3733))
(br 156
(packet 7 7 11 0x1091524ea4a4c4298f737a3d123de1b332628690178c5c1ed3626d7218a592048bc355a44d174891308b62c5d4622e4d4950122f0d1f648ebeb912b93a2e1edf6ad0fb4088b2b6a334b16d32d0874d92751835c9d4e2ec5dab44b891a2e4ea308b9394b22e461e2451732195a9cd20b984c4c49d5309ba99470aaccccf62562148124ef199c2449d468b0f13392747a9d3ef5)
(br 166
(packet 8 7 14 0x4ac9b23c918c91524684fa8f0940996621fe6911a42a6e4a89101202fb176339013dcc4cab91332c31384899c24418674b8f7217dab47fa2e0eaa32e427e62404eaa92d9590a991c04d2c51337f897256a723212efb90ab68a234ff095a7d5a15a977d87353d14ce0d72725afb2a624e9f24e8198ccd1e0a7ad96d471f25a4ac8cd1e6a49492c245691f1936845c9c7b176ff90c0c29ca33a88fc25020bb84a3c0f199a3e4aa715aa3348a323224e54e668f84ab4f611f090c9809940929b6332b47ab462899cacae9a49a853a672b36b251e8913199823e5aad84a053ef5)
(packet 8 7 11 0x7bccc81a636b25299cac919522ba459490d4a51f14e3dc0d6248c909233fe02a91361e28f53b24a7ca6cb3f2124b4a3ac8bd27d924cc53cc42f6622b264d9643614e848cd258da4958f59ac2499b25e21030ce51bc562a70aca3d36f794d2c1624fc7c91af6964249f2131fc691f4acff908f509b84d945ea8c5f93618a9d3fd5a3fdf67b08996896bc53e3c47fc26ca8f99d1c84929232bac9caccb5225ac93d2c81cd410e8f8196593cfed20a74d8a78fa2e314449ae4f4b5187d9ec84a3c3d88f4ad368711e8fa9c849763dc9e6753))))
(br 146
(packet 8 8 11 0xf69327c4667e908f691112202484a277252674987fa449f26c4fdf6933daa48692b21b2d8087d9fe891264ad3e1ff33127273da7642c909b2cd2229c9f07f3ba6e1a3ec214de20c7b48aedfe106bb26c1f6565d937572524664e0ee839094c948f7a491324327819ed3ab124628f272263148308e436267b93cced628eb124e9d1391277a9a43d4459a6c68959859a251f58bc696a304faf6462f45a92bb4d7e5a54c2d26d349690bd8c9b6a74b93891845d8e96b325699aede2246f5233274b44f827e46f74daf418b39968a39595a6a74b939a45d83dcfd4b09fa5c8d66f14885e93e8913f81ca44fcc49194b48d2b969471795a4d34b93c05522568958489a973124695c0411fa99c66309013691a5c8d66f10b33d9762d5310915ed84f1a582d527473c44882ea5b5ad1e035395c9d928f)
(packet 8 9 13 0x16449e1ac902ce2e5ba99490f69b03dc26a6935c92344c8ba4e26e670d22e0b7177bd2592127849ec7d92b4992d49cf62d53ec9b0a044651d133939ed7291081959338b89b054c35fe7b13f2b256fb4992b0b3651edeb210a9958a93a9232562cc93a4c5d021272b08f95a9c4998a4ac24e5753a4c5c96becd252c6288147cad3e3dc042ee2e8693309f2dc5c25d727fc244da2614e7d22e9d2122a6f78ba06561473daae3b0b9276327d17628a6f4d889aeca717999de92b1045c58e8e8f22effa4c8e020d32329228f4945e46b31277a880c5d36bd7891312791d6c4055a6908f62a4c45ce2404fabd54886ab452d1291856c5e13491172763228f230fa1c50248c1c478964911bd4cdf174daf562a3)))))
(br 127
(br 88
(br 101
(packet 7 7 10 0xa7aa7152d659e2aa3919293159ad2c52e5215713ed7a9c0e6b1f28224c16d469ca3287a391f09f133618cd1e0609936919a3abc46501a3a1c5060251d1f568aad1e3223f41b0a7e9727252484b0946d71198a9198fa7e6a08b80d7480c945195b4f90e7323)
(packet 8 7 13 0x11f33c650112e1ed3ec512e13f03459331aec9177033dab42657a14d6655c48e028ad2444e8e5eaccab915a38779993348c3ba676b45899d243b9334b9ac4395e4fcee7ba5844abc8b915a394799d25f6b95188b0aaa1b334e9ec28d16425333d8999ecef4908bd562a0ee55422e1b2923d5eb6267217da4d5b3903bab6662255e40d660c1999dc999269f206b34588307b4facc4993318240e7e61267533fab576484a08b3a3c9c1dd5b3316b28f7393cfdf72522e2068717a978c82cd7a2bcf7391294d5131f009b5d94a467e55e73195c833c0c930a68f91347c933391f24d2ebb2264b84fe8e7d3b9ed5a24a6b044abe4a7b62bf4599291333bd25162cc4b9668b43899d2c358ad99a5c4357225d924943face9285086d26662033362abcf707))
(br 100
(packet 7 7 10 0x23c9712e6327c4fa4a22c1dd5a1ad25579ee522430d09f4581b9dc428693ba5c2ab4b90abcf6ad99a749988b96821b333dab449d16534869ee669fab899a2c99bee4a24a1213eab42df23a5abe667b83c0445dfa49c9760a0e11299266971324cd2e029d255f333dc1d72bb)
(br 82
(packet 8 7 13 0x92ca422a4948fa7e4ecb44d048f85c4f6c5998bf14b3dabe0e52c62c748f83d84968ea099cde8962a7d97211496294792824ecba0a4a890cba08cb24a999ee42c515796947939330af93b2e82196930891263f984c6bb0cb62c7494a8e25e667b90ab5330926626721a0949948af8394147c25e662da7b94d2462c1d5a206c522c838309e490a655a28e8f99c99c1d12bb92bc40bb3dca61a32c9f2ee3247c2152e0c697348999af4d10393c84f6bb5686f15a7b2129f3ec204febb1465dc7c2ed3f0313223f614d61211aa323e521c4ada0b2d8ac1)
(packet 7 8 11 0xc15496613a7eae6966b212fb23a84a46112c18a826a894fc64f104999d4624c8ca253f618fb2c47de223c1bd2eb324e4941bd33194490945d669f60aec45d3a093a3e7efb9289f1279fa72b36094b2ee0e246a3854893d850751a349fa5cb423c44a7cb50d6a316a7f91ce59701))))
(br 88
(br 139
(br 101
(packet 8 9 13 0x23f2105f268fb312f293898d35079990714f05f3bd5d260ce9321ed73195c0427d8a27c7da266247c8fa674923e27e673184843a4c48cbaa24b39cc9e0353028e6b4b9c9251239cc0449a464e667199387710f2302f9dd3e1f50f33988439f48eccc49e671924a24f3310e2ce4f478c8f72ae99c9e033907d4f87d4388cb17273bcc6a6293214c48396610e2a6625f49c04114ee22d3e295261950f19a2a746291626a2bd034b03719d5f235182fa8c3ca6cde27501102f71321072c923459bc4599d3651d1ca2aaa06a8ba681bea7312aaa32c89b147a4aaaa33accd0e485271fb2b1493bccc378d73b8631e50e35c87cad332fcc42fa5635d330cf2b43c5526b90a2a732780931272877b812643dae633941e670d)
(br 131
(packet 7 8 10 0x10d53d5c8094f49059dae928b28e5ae66454465fb470b5d4e6263c7ed4d23335ea6c3155e45478a9e9229e5610aa7133b5d2d1603f3f83fd1cce4cc8a8a3ce6961fc38cc6675380af536871165d88b2ed7248d470aacad2f3314e264d65d9de921fca70814bb145184cbc54e6b11a86aed5e63)
(br 81
(packet 7 7 10 0x24d132fd26676b04c4a2a62599cccd7a48ca3898c8e3e25c7e8979caf6d75337a6c538998ef39a489753c47e33230b31499cae6335303ba464a53c808ef490eaaf9c98cd628e28f3980af4202a3ce5335e9338f9bd374b23e1479cae5264e61afb)
(packet 8 8 12 0x62a2afd0b37e854e8e103319989cc049cd1ca9cccde9b60af4484f702d9fd673956d243144589b378bb22cc653526ad52844cfe1025b22d3ead0b645a9c1534097e3e21a813b9474cd1f37a6d835706395a4a3f4958fd99cd495c8d7a515251e2fd8f8176b97e98c1ee2ee734b4ccdebd025ceebb29613697999bd5b49b589b047eaac15684db044588bb7ab59233025e96bd4d8b9266ad5d93307ed66f15a24ead5d8315e225d72fd176ad10d99b06963dd1f12e47c8fa9476f19598eae531fa5351f1263bd255a2f4c53f416e5624d76ada984b9274d116454c649d2424c91d1e324266a5355516648e8f199cbf5720b64da24a48a6d5e822024bd342d9163244b98cee40527499cab462862a254a91a3efd14e26d7a2ec91a6c9aa829f8fb05e267))))
(br 145
(br 101
(packet 8 7 11 0x1f49b05ca524ca6e8e7f29eaf82a46f331ae9913613a6b1b9f68eaf29e0b2aeae5361017888b5c892a676325a8cb3901b09291f4406664cd7331a3a6e0e11f2528f8f14a69e7fb0929a3a6dae6f26253c58e73257888ca748c899b0d3c2245555a479ccce4e3c440490d25e23c6c34f03cd2c28e8f3978c95ae9f13106790b5e9e13280abcd616fae898ca64b6716f94a02253154858b4f3f8a4cc45d60e29363a6c041393ac1e0214c78a253ec599851a249c939a49459589d132b91724e9ae335d2de28b53958795245a4fa9d28a16d8b90ae6625be534f13978c9455652a4a322243c4967d4f8224fa9f0652d88ea30fe9b80cce8e87)
(packet 8 8 14 0x14f2033324ea721c3c64a1455263e6f1d84b9bc7eaf6b69b11f539ee43cac78a3e576722b45ea1c959499c88b2bd1fa5bc64a1fb4f15e47ca74fcac4e60223f354e64a17a6f5ca6efe6728e93927998fda78bd14f1fa58a74587d0c12675b0f96c4baf4878650b23e90e8e24b3927301c7a1d36a314f80933458092ce4e2592645cbf480ca4fe08a91c7a6d7a14e6b0d643c86d8c4052987d3c4c4e21c60333272a79293170199e3d36bd032a9cd6af43c1c7b843cceb64cc59bf57a1af252662667562c1c41e9e4a64a2644ec968e101948fb0799a6d5e53ca3a9efd2966b94b2969b7bc96067b))
(br 163
(br 73
(packet 8 7 12 0x98a8c53ca7d24f616535dac52572fb51ccc8ea6209b999ed3a2cb2711203fa96aed756cade32507d3d8fb0ef55569296288ecac2b54a2bd131f7890f10e1c54f2b14ea30d64c44c4e22f4d76b9599c7d91f1333129e1de624591f53cacce8904dc0cee7b5cbf42e47793919094a6e62f71259389b121aac9cf60965161e9b0b52a8c2a2a3327989dc8a915a692716a2725906879993111667131218b9338ee9b0628318ceb998a24ef2706d484ee454fed708e0cf15a9a1e56cb)
(packet 8 7 10 0x193214e432d1632cfd3ecc44aca6ccd97012122131f98893c7d9642484cc5fa2930f263279cd4c2d81964f2524a7d3d851c956622c45a8c44e6644e92819ed5a4043d860ccd02ad1213d9f5969d1820fb271131f6591311347d12fd23ec12721172b44a3ecb62889ccca0a724cd1f65c9c60941157b4bf4ce0fb531824b65cad5a28c93b2c8f99632d1f338a5c7f0ac1089d24cb998332aea499c49c96cb95d364af1))
(packet 7 8 10 0xbb202cba5c9c4d89b49c1f47fabb5d9629b190676592752d04424fd033a2612cb40cc6971f176182774d9462b72724e14fa4ce6b6ad26cf604eda64a2258a43486a62810f1a6a62933bc9d97330ad5291f0fea5205821f449982c526a7ec7c4e5fa16d5a813383b901248b7270c599a3e21526f10a9628673e8a4c7c3f4fb3184a05972b))))
(br 100
(br 79
(br 126
(packet 6 6 7 0x12318240d4c4ce32524f723f3509b91ccd5a612920da28b3360c651e2571f123999492c3358fc95e289)
(br 146
(packet 7 7 11 0x18259bc4988c195893d84abbc6268f0c121a9bab893ab4f648c96b04bb0bb1354485b2eea6c17aa9d1f3304cd82297172a655d31a599d12f10c13c5128f4d833bc456696a3889a9b04a5896a4f31a9a3d771f049cf74b448a72969995485788a74e9271e295d1cab90d3dccd5a04dd4d5333133a9933266c195d1c47e6216da9cc65a58498ad35393d2d1f01)
(packet 8 7 11 0x8f78a2422d0d2928f4492e44c879dca9c9cf69d117a491786ac21ec8ba1a892468f78bdc47932041c7d3b19047a9d522668f8fc04ca4848fa9c8f93323ea7479844ccf62033347a755a47c8f937232624b43d68b317899c8ca9e999ec4acda8f90107ac9cdb19ae90114f3199a3d1243486a9c093ccd1f537aaec56a7445e264344ad4ef57b8434f622693aec53cad1ef599a26721e2f524e8b2570911378ccc4191f4e844d76f13391307378cac2dc7d1ea707f2594b23f2b5690111f44a02f123e99c3537171339397645d3309a88998bc4cf1f4d839aec849097b94e5b95d4eaec1)))
(packet 8 7 11 0x2667b11e15a4c4f147c754a09895a9b3bcccf7250f14851247c4aec28fa9845ab4568ad47890ab652a58e90f1ef333dbf4202a74787ed6c8094953c1c3054e8f3591615e99087985372505ec1d3610d26e0f2157ccc2cd162bc5bd5f33838a916947abc3c5ea2a65a41c54d1d5e9b92c0459bdcf72314e6095a14efd304a60a7a2bf43c657578f92b809254c4304f79ca637924b01092acd767d9a44c46b26e6707a9827672ad27230bf480c1e3b17))
(br 139
(packet 8 8 12 0x32c1dd3e9d27309044a2b39a088ec5424e6624c1bc95a4ce3159cb2c07fa9cae2b0798ae426976438469bc9f11319a28f705d9bc5d9969f44cc44cc37a253f194e89cbdc2ec4fa74ee4e422673412ae9f4dcce1ac120e136c141e1a3dc4d89b83a7572f11264ce621594fcc58224f3110fa0c364a098d4e57150f1ac8a30ac9c6922aa3f9c4c198a6ea629331040c569209b959fe635343cce0e25c1fea69b0f13583fd4d368714b5982447e9d13a8723478a7d36c1163598b906f4ea3536a313e2633386907262ac959a0ccd72136892744ea7c11297999ee6f26212f314666693a9b2e7301)
(br 145
(packet 8 8 13 0x51c7c948898cbf407f7ab05ef39112030f4744b2d1f3909ca6d1f0780ad4938cb838306c3198a810f21d46cb17587a6e624a65b0780d3c9884fa263228e10e9dada8c2753e24e434b8f105193af513a4fa26a70143b2c59cde46460a744c68f014387b1678ca928f7ba6e722fc2e6ca9b02345937a6d821ec11eb91723737a6d229d0f723d364e496dc5473d87b152cb07e23d0e1874795b2b7599cc3cde9ba9c060f3304d9bd292969c89b94bdc4d9296b8d72b29ca5235ea69b37899b2c7b8b21945999a6d0e4cc1ee72f74fa758227c8d1294da44a7ab213759a389b20e10f33c59bea69d12954e0e32c87b1a2483851ea771549532c2a9d8e732d08d4d859c1d3a13f2b2ca4a51b4b47bde0325)
(packet 8 8 13 0x369128f8092d4a41af5347c2663251e223a132674dcc48921e999ed72fd028d736193893a8a78a2a450b5988b58aa3656454308de43d363c50f3199b2c27432e66939ca4a24cb0a25258484cb2c265969d7888a9fc1861a11e997aaec8f9194c5399993392a744c8962650d12e6a1ee5dc9c4d9960435d9368facc7c65cccde896089394f49e733301dd768f92847b2d121bc9289b37ccd835924a23c8965a4e023041ea6f608a0c0526495092664ccde92c043d89389b8cccc1ee4f610bb2189b2dd4cdec144a3c32c52e63258084659610e31b2d12990de29452ea66fc2c95829d0cb7a8c180bc68e9f)))))))))
(br 121
(br 128
(br 100
(br 97
(packet 7 6 10 0xc121a07b31d3444d155e9d11f4487b83a3c3046b22e4b64e875483f9dc83a3d5a9512921e1a093b053a8721a41d1ebb4a85da3c95976777a9332668926e93cc451e6e176af12a9d99c1e4aa112d40e4a56d03207479082769b2d1293bc866626707147359313f82ea04ef219587f0abca50d609de3e2664dec72124aa11334de0e21b1f609de2e9b)
(br 88
(packet 8 7 14 0x939ed264fc94a14434ee1ff073fc9542bb03ee7f0d49849cee7b4e8772423b9ec10afd40a4d721c494a147d89587d3d99494c1cc64243dbfd0d3bc9542af08fab4ea155ab94c2e48a6b1574a45cd967b09157a29fa3f6128b42a5c3d82c9255e2467b252cf24245ceec186890a36af27e47c81ca6ae48e430d23e8d93d117290ef4186bf43ec97086cce4291a367b5787d12efd8fd54ea4348f8a98da427d0898fc5c90a9a2eca4dad1b8b9968a2a454c6c9087b46a740fe712b8771c4be1fd1f679142bcf281822d1e422ba9ba1b0928a9ba1b213b851d5e4de067b549964a1f41e4b3254f48f97d070af2ca256a9b)
(br 160
(packet 8 7 12 0x11711f7aa3c0db1f94925869dc5e91b5c91716a87918b9176810ce2366f47af41d56a2e48fa360c48523e7eb55e95d1226e99c3435e5a81c8d1b3da6c0ea77868a12365b26e4604d9f6ae6bc6c928d72b49b8dcfc4d8632a4fa35cff233d850c348691b5c84b11b6b9ec51c761895d36bd14216a46d4d3095d266d0617a856a4d6a8144abc12b2d918bb15e5682b68a575484cd454daa4df2d8f8ad514a2bf62e27a4f6aa256ea1f44c67b7524d5c9eab223e1265a9598ccc56bf45483e9d4369128507d2fa4d5a0da409f55f458d88d8574dabcad2ae176a12e86d46eca850b93590d4b6661acda2564521aad3fa545d8bbb4bd61297)
(br 70
(packet 8 7 13 0x2e4a90b95099c1de8a49446c8dcb4ce20f2d3f895479313bd3422cce45d073f87aa4a4522e93a2cee49c92c1d1f2950aec125455c8f50e69554a5c7a841bf43da764a1124ba7447cee4cd2e0972bcce0f2928a5152f175d867a1355266f50859888da76ab3d29a0d69747e2e23e57b2d157202b9651f2317a2428dcf491cb43f647653383123e062672b9651e895aa6c449258388fcfc26e4b07b28aaa4b078b858e672d2c210a9d8dcf44e94f8dc947e82ca256a09b1368f2ca264b65918f5065aa9717ac2484bf4408a2d54fd2c945425723d4369854285236a5a7f2594896c6c1de42fb42484a149993348c5e85e9d5af1b173219e8b187ba7ccd0996d5496854cb483986664ce12f5036bee42484484fa814dd1410720e8999a6d7a1ed5207b7fa86421fc1edff21b2c969aaf)
(br 61
(packet 8 8 12 0x1ae2bd0f1b05e95f4d8dbec12f559095552e4e27b290ad153314dc6b4d8dc242bc9884dd2d4dcce0f252664de4b21a385a52a99cb43fc83dee67092c29f959266ff92c845792e2e42babdae5ec67a672dab89eae496a66a99bc6e9a4cc1fe4a1fcf507f568fe669b05694c9b2aa61998a913a41d474d9164aaf91e2452e4a20690c960e2972514b929f7219b8fb14719f2984d2e4e1374f0ad3f851cfe9b57c964624e8f24c9ea5c339275d92e06bc85f649e4b3f24b2d579a63765)
(packet 7 7 11 0xb90b9a69f446e9a36a2526af2a44b87dc7c9749ab44b8a5c2495abd0e2129749a849b8a2cae423ee3e3f4a98d90d15d9fc9446eaf099485ac1c41c847d9831fa3886a3e7591a6c556422be5a18317a28176ab210c18bd16b211f9fc8484cb69a212971214b69abb1094baa48d9213b91fa392ead25a27f4d7d883cb61248c95d1c5092310db4a251f3f92abeca69))))))
(br 88
(br 127
(br 142
(packet 7 6 11 0x99bec8aa3e9183bd8e4ecb033d24a920e775184fd5315499154fb149f957109adcdd3faa9294fe8211685a4a84a089ec24ca3a84bcdc25cdb4122ec225c3b8fb0da3595c9b9ed2e532128b42ae45092651883142499fc3d8fb1f71f29a5cda1eccb0cb8494d3e0a612f09ad9eccb09784becee48c32e2afb03f2aa8516ad)
(packet 8 6 13 0x84c9432e4e526671512e224659f53f230fb27b09938b52b4848cbb5a733d196554cbb5c964224b3f14b3ee7f278a88ad3c9c9399ead49f94f8dc96476527a91a3e49e1215dabcf4aa97fa4c8c15ea992cfe3618a790f31f1422ed124923f251760fe810ceaf518a14592e15b330da65c9d2763067518a32ee933f93d2255e24c45ab4a14b9c46583ea7ca62bc40a8424cdacb44a1e2b41196424d7b282046d42ae43b91649b2eaa30c32d5407b4bd5e6629625eb7579bc261a2aaa5c5cad14b61b168a4cc53e469fc6e4b29))
(br 64
(br 138
(packet 8 6 14 0x4ba869b331125ccf42e45da862e11b6ba3428cfaa1a6ce47e91746e720b595a36c51398491b3eae4ce1af1b49cf64e4a0c6c5acac9c91223739328149958a69388b508925daf2709fa6df72b5e82b68327159a6cac8b8af57e362374d95ce543730a0cce2e27f5913dbbd064612762c768a26c4d90e2bc51a1c3da7e9ed716a2b63a0c55ad868216c849c4a29a6b3272b21c56a5556b9985b25c6b90d47178dd24a083ed067e10e46e7b4f13e4dd06465343fa9b07024d8b69a2d1e57030c3a2a92161b1ccd4922e1f76fb1a8b39a692724ec311b26dae4bccc12f2b26d7317097519878dbeeb2176891593fab4a2d3430b4944849a5cb554825d362d513599c9c6831f)
(packet 8 8 15 0x2b50d15a5323a33c6d81a2c1af1ba0a1a28673090977d8fa5c90727d961f44b89751ce46787e25e53090af8e87b2101647dacc7ca0c367233e12fd4d8b91728b13e0eefd5c94d0a2531716b12e2d8a6d31d0fa53451a9a7d9cc6ca684f6362ae9b94d362e4745cd35f72109bd35299c929869750b8d5e6655e6f4d8ec24cb551464f6460af86a8d126588da24958659bc7442a724e54144c3542b511b98a52506724fc22e0e3ecf7278e81e66245d2b57a4ca0867ad6729f2ea4a55a252c33ba85fac513923f33a6847d465b15e1b63ec5a092118a4f8854bc75161e46503fcae0633c3f59e778fa6c2b522c5618486ae8f9948f8574da5c176aa1965ca16822169b3115e52d962bccbaac1e2e41ccf0a983b2d6b45))
(br 73
(br 90
(packet 5 7 6 0xaf2364da1c1477743a249f862abe2e1b42849341439771411434f51c5e1b15)
(packet 8 7 14 0x15e92a245c86b9ac4ce1a475726342a5c25e9a28e364cd1786844a5c715e88721ad754c545c8b92d329149a6969949455cdae2e0b599d372504dccf254dc6c8d9598bc3428ea7c94cf291598d95986cfcda2b445e7a1ae9ab925647cee56d152e4344ce831b10e86843936718dbec1413f9c4a0cce1a2bc99a84234ce9b8d8651e573178a914454439213bd15721fe6e0fe2725568a5d0fe5685d329363f8ad662e1ae8508fa665b6bc540f315228895e842a24da15a44a14568da3cc561a5722a2b444a161a112af5e8553bae6821dc0b5d764b0932cdc4d885578af0ca6d438519547915a1e4ca6d3bc6cae8af908af5e9210c551954793bae69a7d0ad4b8cb4386b32e4e0be7f22e77077659498a8779b8879f95e1a4544b88aa12a53a0f6c510a1467d8aa1c214877ea5d728b))
(br 145
(packet 8 7 13 0x2744dd129f07b434a7c6dae236bd9ba6c4acb622aa14b91b0fd86b2c9595a5b4f846c6ca38b97e8194b6873cc55361968725c4344ccb71b44a7c8d90d11a6d3a85ec6e4a23f7b8aa6ca71713a18c4e96d0e2849d085508e4f646c5e949a78d71ae678d9ac0fe6b46cc619c2fabcf62a45796d0f5b5186bc6c4f61acb0da27431994867b4f92510e6789f95fa4a2457aa457ce4af1b04fb5cfe125aca2e3721cca0652ccf4af0d275367d1399589ec0d3610a142893390ea31ae10e5b50a7c6b93e4391727ed715f392ba6e3627c43835b5d12a30592b88751a6e1ab502dc34a794634ae416e1b4950821e8e13b37c5a6e065bd471728713d86a7d968b)
(br 163
(packet 7 7 11 0xbd9294920e47d6b6590a8c16b5ec961220e2c7075ad96429b050c95362851607b3ba2c0f6751fcee9b619450a122c94ba152a324a9b136450ee1434d57b0c24a454d974cb290f61f42ca1e2a01d9f4f6af0631ec44974fa1ed16770658a87d57a1d4622e8fd5447c8736917451091ed5e16422d966d43c5536b90ad518fb4d850a2c3da6cee9d)
(br 172
(br 46
(packet 8 6 13 0x45c9d21a43481a74ee3faecaa97a253270da419173750844a85ae22444c7c22636cf338359946d2f4fe06344c7c22d8a13384cdd0723f1792a84eea301fc7d464dcbd032a448b9b95d9e0af030592bb2cb593a15d1786af4fe1298383cc0c4e9fe6e079509b42673750c1c8b2503fcdd9ea0894cdc86d041f63f45289d42d8ce3c86099c793e81e58737182678fc1c8392d95cfe653ba6c8f909a68a18e8cf136910ca45542194a622aa1534573ea263623737049637319bd048ac5e1a0cacb23ead4ea7c358b97d8bb26c32becee4343ad5443513155e90d117869330f32b8dc554297)
(packet 8 7 11 0x8fa6715089578890da8751915087369453bcfd3622afb4bc6c9b84db5c4fd3677036a6e7e8727e9ba5e364563f0d1128f8fb28b2125699c557225c1e4ee2bd0e2e4a14bce41b44d92ebd8a8a392a26374d0b54d9654b89b0fbb2a5e362631b21225e37370715acfe1a0f69712b81a2d731d1374d832a5c29a491e4ca4cd3736a6c86a6626c4d9b66e4948aa18481dd5a9129a9b906a12ae15c2b9fc40eca1fed6779ba6d861e433c0c56a1a2ce40e6e5792a851729))
(packet 7 7 10 0x9d093ca5423049395d3a40cfebb24e1adae044a8636cf338bd3f87f089bb92746eae6b3ba8c4544588ba695d9e2567f659150cf1b11b6bd043fc5d7a2564b26641ca2caeae4867e572ae929171093fc957b3724a19f4d15cfb1b3ba6c2d3452d22a69f318e8516361371b98cde820cb6ba7426615d12772d8774dc6e9a9f)))))))
(br 94
(br 92
(br 160
(packet 7 7 12 0x4943424d521ec249b53623c7b2472751d544ad2e09297049a46498e99d36096499249196d5e06b379ec3a92330c75469512e46c46ccd2619c8e8ee474ae5b053aaa34974d84e6375507730c742951a1424e12f50af93857a3c1532344a5c5492345d361ad2e493686f1ae8f1ae4e4932b8f6af04a22444a3e3e0926f7aa5e660fa49a5c3a86f3da5424e6f7a9a54715)
(packet 8 7 13 0xb4a3c5187ea5ca30fd4b9474d8bce44264e06d9b8af262fbacc6e9a9191520e4cc7aa843ed33acd56374dc49ec919339e8af272fd2720978bce5fb5511b9c93984bd425c3d6568fa6c958d4da0972be73177e88107b579474fd174de266715a6a345787725469518a6cc5f64e42bca393d1e13651fa4566624c5198cabbf6625a4a79fb599f9632d24ce2a42a767a4244c4c224c99beed24251a850a130818667757e93784a5447c4ba36661694eb5e7b15a69372373129e46cfd9bbec17d361fe6b4b92735c47c8da6a5df64545193b6911546aa4de04ea4d96771023b90a49cf6af30cceab1d))
(br 84
(br 160
(packet 7 7 9 0x96c3438a1b550e211a8f11f0d44ad448cf62066d4988ddd486a377b2076911e49ad5132510235ce21b5260af631af274488955427e9e16a9b27d12d70499266697868a7b5c5091d9991751d3426eaa9389b6b9c63715)
(packet 8 7 12 0x2aa2d5074c61325133aa9330b2b5b0899d2408fb19f6932d7fc545244fad65a16a27e67498a88f1374ce9e9f92c8c43515a489ca3c96a729f5a8d792846ad53712d8f92d113278abfe8f6513f3e9330b0d8e671f15753e671baa91f13347c6c0af6b95f093554bcce37397a91b4242360e848349b636a326e96da42248f27c499de6e24dae0f658cd6691fe2351f0983cce4a4952b25a95da48b833a85fe1a50947a8c3fc26c8f1fc1cd796816dfe9f509551fe47bd45f8a13d94b47a051b338ad342475510748eab370b59bd2435d23aa8ff0614ed567f750b483dcce5b5532d349229a96c54b5099dad062046b9bd1e1d46549d5409b96a8c1eccc99ad2246499ee5a65aa893d251729a236d7aacce2a1bc47a056b8338891c6c586128da6640e634f1691af335088dcdc3d9af3332d340c2a32d6e22d727b4cfe4b1d))
(br 68
(br 79
(packet 7 7 10 0x2ea929154944566749b8c8c2ecde4966e1fb171fa46dea274a18accc4ae6f2591d644b5170d7acc553a4948bdac3392e93267239b8919239c92396b2c8f93352e2ebb7f8d70ca4796c96a2e0372dcc6135709b98bf4579ae55d37c4cce374d1ae2845d214b62849bb5dfa1f51f0b5a7b4dbaa2ad724842c6d23136596ef37869670df271af4d3d49185b42cdd1f41)
(packet 8 8 13 0x61c5c30eae23c9799d348691e434de2567d8939bd1c6b88f499633d4df412b893024b5cde02db5cdf4148ccf1b03922a92dc68e24c6b9bca392657a0a3d1ab50e6428654a87723e674688f1fe23e36674990d12e49bec13386c5526d7236a3845e363d5034d08fb0d1d1a2d41c67e47eef0d099d36120ea71acc6e829b2b81fc775da55864cc83c94205af1b10243493c6d2741023e671511f25b0d1c13347c1cd74dc8cf6af061cdc61bfed246c0f68f9bb0eb23f56946e823fc3d926bf14d213477d81a53b3361a3c4deca7f86911e8db19fcca25d0d14d47b0c8da9a7b2669c839bfed23491bac897a08d62a2ca566373103fa6c7faeecb251fb411399f9657f877266978d9f4928ee19d1ec37a84793749d1c46cce24e6d2051f411363d449e728147b0d6aa1))
(br 80
(packet 8 7 14 0x918de143b9852b1d26e28e3648d220459bc6f02297371079bc9ed3250f599a1a4cc99cae371511a3f58651d2327c5a63a815a8478f646dc438a1b5917524a062a4b45365ac3060d652e29f2d4ce0f1534d2441e4a11a7f8a95912eacccc4f8772bd048b9fed70ee1ad2e28cff83a5441e4aa08b2bfe2a7f3e81eb1547d048a8cf3ea7d6a1ac93b3c8f840c1e2b5b1073b93e19e770f635c1d1e956193723ccf246b501fe469f5a93713f1761d64b22ec276d27f19612da69fd7645c3fe2a7f22a2edeb334b8ff16d467d20e51d279b91786828d1e6b05dc1e2b4d7fb0cd339282115a0ccd318b84fc54a4c74157afa4c7aa0662262ada9f5f99d34a7899c569b418d847a049311d67ad4a09392ba9ca4e9af520e8e8236d63707349a3e9b259b8a4c744de3a4b41ae0f338a93720f3392d35ff09)
(packet 7 8 10 0x15999a5c4551a0fec30ea45cfe51cf646cff46c252aa323e43442c5c8365845e46854d84ce4759236535ff094aa7c1fa95a093714741929653d446846c8facc8d3eb52367a9413d53e69a4835a8c4dc7c27d6b230fd1fb174a841d3a95b4847c8d6b592464a83d4de6b5187ac8c4350a21b334a9ea9724d067291)))))
(br 142
(br 97
(packet 7 6 10 0x19eb51164ccb5c9cde2fcb58cf7dd155b17e578ad0f7293ba55fea9152153375089d147290734aaa4de0eec51f61dd2aa920e4cc90cdeb60b6678d6774aa85fe8d07fcb66e4acfd45c96cde622bc7fa84569412b543278a84f6c617745b5c9c26c2bd5eb72b09d05ac245ac86ae28e5a6b50cde0e81)
(br 79
(packet 8 7 11 0x15724a4a8a2b3cd2bb11f9b8479e59eb517e2eccf8488b086b50bb939e453e669591a2d507094091b48c2b67b3b9ff4d21295d24ad915bc9090adc273effa6d043d87b3982d8f7095fcdcd2a10751021dcf6c50939ed8a6f9984d942811374d8b88119f755a891b3c4de4612737679a64a2844dc7c678974eafc4cc8196d021d59e4cc8dcdc99a372724e8f3db14ba22c9bc341bd271f18a1067930d04284f6196ff418cf12ecb4981ba4e7b479a4a788fa4f1536893a668f3da055aa9)
(packet 7 8 10 0xad01b92f1b08b328a322d8a5d9ba8421337ad89fc9c7da5e36ff0b99592b257093b91f1f72b4fd2e51492cfc316365cd3e4e2443baa44ac793bafc25df6b99ba4c5a93f2aa24e6f890935ac7c0ee8b4997e695489b8ee49d3f1173754a4c9ba3e9b5c9d45a87729e9fbfc1ff3784afd4219c508fb4bafd521524fd42ff2065ac8c4f63617e561253d939093b87d892654ba4d728d)))
(br 148
(packet 8 8 12 0x14d509ea16c0b48aa105c8dcba0dab942d5493bd4f70924246c8da8483aec81aa64a55495bd460a8c0baf545925484ff17e812287f1726749a8492aa6128d0ce18aa1525462255e12a871ec3d542670359ecee24aa13399552314890449dd52044a865667579cc9609560a8c28c771cd2aa937844982a312aaf0671eaa33588f9dd2aa9155a582675583c85ea92a85fe43415b4796c7c22ea923c486b695c7d134d15a4892d554555ea939bc96bfd53070a3cb50e47d4656b04ea12d254f524a8c4aabc999272970d3d6fa45d2d12d83abe72484f5a688fcc5faa10f54494233d8a3d4c50aa50a8c3d542629ee7211f44d1425a6b2860e8fbd44e88350b1492a908f91d2a47dea23e4a9ea89a6886cdc84c9c1375b96c7d9e284c583ab502c3)
(packet 7 8 10 0x95549039bd1c50a3c0f551512778f88fd162e11249ccf458aa0447d1756d122245fa85270a19399e2aff18a247393e9150fa2ee2b390adccc99887398ac254232ca15482d85b7fabc8a85b19dfebb1ae9523646e6e0a6af6587fb2cc32daa5129f))))))
(br 132
(br 88
(br 148
(packet 8 6 12 0x4bd2c4dd26cb02a59355999559b9574de629b23649921659216b865a96a99284390332e4aa91968aa066214b99c5422b41999039ba6e1a890fe4b87725d2624c499dd96196304ee9b25c92a2a936b832e9717049a0f57aaccc8192e5664a1267710a49d5eab3786ab45067a98933868266433d4345067a24e6286a16ca26c27a9732abc369460a66d4ba141ae81328a34ba4eaa555032962bcad99c362ab90548ee578186d1dd4620e1b512a32f249512a557898aa429f373b87743a2c3b92b1acad0ad9e9954a4ac1fd974f8a91526c50c59894d8a92514b372ab4129e29f2536cc6ba4548acc48aa6355408a083fb2e6f5590828315a5c5c596962af310c5abd6e8255c1950f1522f07aaccc1267f10e16cfe8b0a3ac95b499dd8a57483d664a12757aacde1aa1)
(br 127
(packet 7 6 11 0x15522a2f64a083a8450dae931503ea860f2517392a7b27b2d1ca788ad3ebe1af4f99955126c52ab339b82961acb11627c52a4d9655cb4d24f224369524caad0858683da5dae0ad32c86aab9157bc8b4a7e92c59ec7435e7a2d42d61a4f51b332671d1499995716b210adaaa5e7b1bad8216670d6091b27a58c56dd4a3a4c9c9eaca314930ade16fe51ed6890eaada4cce2b41)
(br 134
(packet 7 7 11 0x5acdd3306067293b3c5424c49b1662594555268510eb52ca2b565428875accc27caf4487721d26c5ad93313e15f3943d3e2b1b2720ad49d5e7a142a5126c51364b95b4092607f32ab4cb0abd555a8552cf66e55c4f54a4bd6e671d146126a3a7a624c48ad6483c767a1579caaaa4dc48a95764d066717)
(br 92
(packet 7 7 11 0x45d31314a391b236c52b646dae971261559394f8d93d0b31a08b299721044b5d46750da28c4ba364e22e9712e43a4e3685a6cf44b84bb5c4bd55021ae8506bcf50a9749c74338a35e83dccd5e1af33b7899534328a34b9143e87d3185b3caf526524266af2795a9cd0456e362d3499381b83dabcb74999d350315)
(packet 8 8 12 0x10e49b2cb5cae2f5906d52d34043dbd978f998ac8b5a6ee2bda3c9449971ab85eda465d34528ad15b71abd5666554bd524aac867b1d24225d42988659941969f23a945284ba4eaea18e8cb196b50304ea5287f38b2eaaad9ea04989398e94109ba954229449aa46bd258b1dad855eaa55e63414942ae26e6f55adc74449252934f509494c43b9af254d94956d366612b5788150d55250872be9b1474fa0cc4146436b840d04b9d2e4e25c5ce9e932562e2939cad426eaa61cc3d36d7338bd262a27c25d7a28e9a0a346d3451d04b540a244dcabcc4fa11787892e066f4d0816b917102d7bdd05129b0934f9553b9f6304aaa8c972da9f6bab4518af5282be835b49b167b1b)))))
(br 103
(br 142
(packet 7 8 10 0x2ec9bafc4f6aaad08d2d69227b032cb143aa061dc9bd5526a918a818990a2a949ae42fe6e1275556824d6b554c89940c2d6aa7d8b54c81deaa993aa4d73212ae0b983aaf4995955155ada575799822c8f35d8d3346c2e49fa7cae4e2b2a69842a6b2c50d24d41a6ab793089323c5869e7f55d8b5b0a7d5e56093acb1455e4355adca66ea1)
(br 148
(br 80
(packet 8 7 13 0x14b14b45df4aa92ba5a647a915242f52e9212434d454f540883d1c96cdd4a1b49c915ac9749ca4c21b2199a96ca6926e4568e24a454846d499217f856ed3551ff4b10b391ff4f13625d966a0cb5521af51258d8852eca999d9592434a690b5501f4c93129f0d22cd45fbd48681d92d1b996aa49e2a49deb77409ec22cada9ebb0ee304ae9b839578d94f17f470c14dd5e562fcaa8bf7ac866e2e42966760a8c999213393347aee4e8d28e48434d1cadcb4c3adeabd560e2434755e562d755155b5a973193899dbc4b697271ea3fc45cd47aa72812bd5e6ec3)
(packet 7 6 11 0x2142148f790b664964aaae4ab9579bc34554c95689b3f572f517221aa956893ab4b98a94a24ead1264d91ab97ad842050a468c35282049342d5d7255d0354cc456a1a2cf3d9a832ae4408993482965a9961ab6aa0baad1324ad1ab97ac8415d7e5284bafd5a116a918a56a96060694bab44d94f99c34a58ada966951b165ac1))
(br 154
(packet 8 7 12 0x24f1b1578dccc0ef578d8ff0c596b05460597fa644db043d64293a055a53c499fe869847f8778db15424c4f50a360b1413dabc6d36b911b62a851a4dc628aba6cc5608abd6d431b4fe2455e36237575c8aba244688d126b518532b99090d0b21deae55d3628d8b1b055e366b46ae58212b177274cb042aa7f92c3483a4e53d2549ca2ff09baf94993aaf1b50d9493896ab64224f3115b7ac866e4344284ad3f5521b2d40ab58251cadc1ca5c9ca4c34c3921adcdd42c3)
(packet 8 7 12 0x1429b925047c954337618a13fcb92c32b07ad851e5cc9c2266e0a361a3c939ea4cdff6550c957a0ad7ac9c909273dd645a8ff099af48d4dcde4a142bb93e240fe9b99a4e10790c95fe2844f527215cd959347149509491125254307928a148572063a4a841f74950af4a485dc1d432514a7d864d948950c85fe2965c6673113e0fb5e9a512a19b81a5421438baaccc448ae0fcd65c850c953d17240d55776b1924cc4b6c2ff4dd422f5734b938bf13ec126644a2aa1165928568b946a4e7ac911522a8d5c982494b2ae45291a899893724f1550af6374d))))
(br 98
(br 82
(packet 8 7 13 0x1370b23991e4dc9bccd531d0c39b8c394cc4948434d707195462528d5f84dd07354f820e6a9f8184f436bfe6a9f65b044362a24b37a389391b95d2427c7f2388f0e69fadcde3a49c99a1c56e921274924f63368fe0473dab4318d71704798ef30711e8799bfc3fa0eb190f0d0e621e8f6184fd5c8e9feb7379a933254aba8e7320e52e1a25a670f223d2b3322e1a68ea79fef24501b6d22b53345b0d1e5fcdc194f2116fd2c833a0c328e6bf46a1e52a1)
(br 76
(packet 8 7 12 0x143291355094912655e933d26f35a0c6c07fc5e6b492565266b470bf439498ed8542292ff46c3fd9646e9317095a782e48f65a567a2d45189f2e47a9528f999ee9327a0c549ea561ff5b9b824aaad1e524a499a6e8ed85fe9514b92933aa824e87b4bfc999eaaaca430ed65a68eadcdf233550c1c15333939279b95717651952938d8a4c55720959eaae5108d24d2aa10f615ca2a994887a1d1b236bb10a5d81dd427b51ae66b31021d43598d849e8e3d48aa35c91b0bf99c5455d271638acce932d7f88d95c45cfebb05b7f92724f1b5da7c18cee3d91522a6b7f877043dae933310f5b8da8e6a26e5725aa905b3faecb084393122cd49550a8e52c1)
(packet 7 8 10 0x47401b4cf15a3ca41b6821ce6e5d1270699399e2a12a56e6b4783bfd1aa12621754f4e62a176ff0534a8a49a5120e6bb3bc6d820adcd4ba890bb1505f8e7358d8bb2365b7fb06820b08939ed5a69a4a863a9f)))
(br 93
(br 153
(br 131
(packet 7 6 11 0x18409a81bca944b52a4d46150b24a38af28450ae66a206529909aae45568f297a85087f5abfcaaa9f29969711734d1492b82bb05217fcd424e577aca7368d03fbfc15cd63da3d42254908c146a6c3b8fe4787f4683729e3feb6453da85922e414d5e2ba3d322530d07f3052a08d3f9ac1c4d2630969fcd67b50bfd4b651172b63d5554b68f293b89b26a949252c3592632da3a644d6b296a851ec3)
(packet 8 8 11 0xf62043fd424d9fd82585293bd1c2b91e30cc13b82257230ceeaf27c50881618534fa3c4e524526de4a567a594ca7929c7b2cf72713657826d86c13b84c93113d4c9ad2a2f4a4a651d509fc9e93d226829327a5258220450b04ae14b3d8e860ac70d1dd869b13c5c4a61a53692af9411424368315b388e8b1b053f5515fa0a9b311965e8a52555e4b496d05ff3d0af448bf32c3fd7e534f8a6dbcb1dfd67a0d262e2c2b9049d86824a5eb311395c84ad95ff3d058415cd7638aa85fe5cd264e97))
(packet 8 7 13 0x524a494186cb6c68d9312931b9e898da51b94c5c9e89ebfdfa027c7f50ad6933521a4356b2d18729135b394914a1f512af13ecb9093525290cb4bd13ecb60cf62f4b0692c29fb18a1050b0c40d05128f5a844ad4535415a89790865c844f8af90a5696ff11f1b15e2d53243e72b99e83bc3c2659657d2e532726a08f9eabc9ecb450a829b24a496e76b948a4d0427b4b9a93d58e5aff25b298b81273194a841d87ba5abc5ccf60b1d25020f634d257aa105b5c56a206629944a3e4f47))
(br 138
(br 63
(packet 7 6 11 0x12921a5ced74f051cb5425045e91a52682a135d2c2f68e030e9950abc7ab0e8f6907ab0e8e4c4b091717e8d52a86d34b94cac2f457c1e8e15f470f540d5428d7f31948b0cf438ab5fe17a50693471659a8bda0c340f551a057e4d4a0a055e2647b0963dabd4b291463eca39ed5e12e6b5ebfd4232c4aa842960e14b558bc344a8fb568955e8a52825ea8cad91a9f50bfd8333)
(br 73
(packet 8 8 11 0x5042844fcc6d74f0d6143394c410ee7418bc6c4c62e28f291ae5968eb9057d1e526db48a3d8451ccea15acac9596b2c32b578af2b45ea84da292b925227b73b4dac0868eae6d62625ce82958dd3d635193d1494491ba089f2e435a54505128fb0a04505322551e46d2b4fa856b2711d4c87b4344fd247d89f6b9472f74dc492735e3b61408b29734729e5cca66213e458793d56a45cd70f834a1c23d7ad7b0dbc5c8a6947654794d3fd3f270a5a4949a6a5d422b425d274091aa121a14920c9d1b22f0d5086f15cada5c15e8947b5d72bd17e5791b8b87dabe4e5855b43843afe52292cb7aa668333)
(br 153
(packet 8 7 12 0xa10f5a5ca45088757a944d95e0ae6b18d2ebd2922e4929eb4b948a10f6bf15250abd4a08d379470dcae9b16a15cda8f2bc9a850d269a975ed945662e0b7cb47fe4692a112d7f8bfcb61ac19a846949b0a847f8ff50b069a9f11e459172d827ebf1721a27c8f21d43871b8a4a8421d8f50d2e4e23c0f5a3ca65656cf6a157b0c939172b686a1cb61527b578c11362be368d4f8fb0cb3d57367102205475f9733124e4687103d57a05728d9870fb57cf5ff494c86b88d9396c2051e45c3588d37a5d360b68f24e7b57ae45269b1b1524f95e3d52e8bc357b41)
(packet 7 7 10 0x2c66b13e2534110e45ad4ae5c4a493d65d04d74b0a39c8af1395eb5eb616b41b78d757c509ac2f6722866a2f682b5a5c6c4394f94857a351b0b4a1e9f29adcac458af5a8a5186b514a61a8c28cc3c7e0cd609fa0dac25b4db08cb53e82b5b7c9c15f6995931b294b15f27a08af0d2b5528505729b0f6586563d682af5e8a14ac52ca6a3e4eff15e4ad25508f598ca58747))))
(packet 7 9 10 0x1dcc21dd72579ec285720e6a156a5c5545c850ab5976b9b81eb5550cdc35e7b57958b9256d71726b15795a8446dea4aca1b288dcf4f5a0a26b60969511b3d8971366d2ba84648b29ed2a2367b9aae662991554c9124755a1133786a621fc4586da6a5c998731ed2a08e4c9fc9795afd42a5))))))
(br 126
(br 100
(packet 8 8 12 0x24625c772d6670d27a9984352f338da4abb05caec1457da04ae9b8f858a6e4626b1f8688fa6c5085167abb28ab15ca5c2869a53492a363e16b3d43562898bce49292b81821c92abeb31b15e2d6830d9985cabe7a0a17fd1d1b27a55e1a183498bccd760569ee369340d9e5348b88ba6e6e86d8c8d90d4d89b4341f73f2bc6d5a2d449913652c5735923622e1135f14e66975dbfe3f2115e1371746840a36b912e4c88da5cf6ad678478d71af3d44a648687aa648dd94f61226f22d1ab90b6cfd4235c8da8443d1b4cddcf6142868ee435af3f14297a0ab5261028921aa513290887a3536b912533ae645c7b4487f22e670c18b9de9e47d1b7aa85762bc8b494a7861a9e593a85952c3425c91a6e3e1dc9749425d26a586ab445d1f42ae44354a92886a94434ff25a7a856329)
(br 96
(packet 8 8 12 0x1722e61b2326a618b90b14d93f3787c7cac8a2a1e81d3cc39a85e8b12f5130da0c543d6b22b28918aa50c544ac69a33c525124fdae6a18ab106f469624557a8926a142978a8a162a66831b0a0a7d125c8892625ccd51a050c5692695282ee3e40d15989639e8cf2ec5dc6deb351421431b5dd053246c991598aa25632111b678c54c93345cc515a43536b165822ab14da2c9e9ae2ed8a2baabab29b14abf98a644a95ac3818b130c6193d8ba363e45c4d82362e7f5d8bb0d2510fe46c5d1661a9409b150daa5a491521c456dabf98818d249562a654329)
(br 92
(packet 8 8 12 0x16424d5a26d1b1d22a23e55ec73d448cf4545ad644689fc7e36f5b285966ecf4548ad263a992564adf62b2a3a1caca5e665553d8bac446d154c9551f69ac557a12b4d17e132951333d11fb3847ec6fba3c553735468fb1af1515599a2acf14247c8fa1467a56f21ce2a0eea162a663a51c2f62a91d643b8958fb44c7c24c9799d5e374d13628cc53b9154bc75633110d40845a353610f150c58e849b161a1974b0cb43d3e2a8b27a8f857c8d8a2b30d8ac5d620c53d52208f9dd46c5588a5c0e6218ab104feba4f81cc6d25117625433c8b359e8cf115358bb1ad7f217aa34262674a9157a915588870ee338d27b0812aa5d262727b62a853329)
(packet 8 8 12 0xb5123aac5c285314c85ce6f252b68fab6b31b1412833d44822b47a0a254249492d0424aa1a0a655aff059e2b339c89bad42ce8991d06b30d14a2942b9d445e9e48d17496b2794d81173d52a0447cea24e6290865a3f174c5020eaaf22e1a9b4489747c25c7f90a77b287723e973c8499dc8b8934b8999d5253bbfe830d56821d22249312635d4c852b0c2ca66d2511961dc895782247a8b2652741206438895786b22477499e58a21c30dbc2066210e6186a944b840a1e622ca6d12e5d08730a961b150a34592b1fe8b9dc8761b147f8b29250e43e8e27f31ae94b10e4fcef4f86c954329))))
(br 100
(packet 7 7 12 0x4095d370f26b0d4c4958af2e4478add143f8af1da04af0f13904e18876812bc35374104095d36868890892bc3e621135b257030b92bcadadc36829321a40d0d98b3c51cff83850c961e26628587358690d21e86a26622e46093d4bc345c899a3e4e2bc86a84ef0fa0aec0f64fd32a15d8934940b944a6c4aaee8226cbb61c7e062ee0e2ec49ab42b67ec31572bc3aaaeada08bb61cb61b29)
(packet 8 10 12 0x7b56abc348834688735afc1ed5e930a3a1e2a056d54ea612360e20e95c548392d3aab512c3083ccc47d9e5f41143d91d76a183d9456c8e2263e81871155a3dac35cf4139ade068e56d2f1f8ad053203699e2aa122a284145170746cccaa8a13d8bb24433c851a282872ea46d262a2572127e10f77a3c54919218ad06065a4c50c548a344684fd7721b29478aa860e9994ae4869552aaad4f843a240ee23a265a950cf47d12ad619072370f08daee0647d1b87cc440c30e0f7d4e96b2ab076785cc9d4724f0f1730709f8fbfd772108f973215d85dae61e242a107625cd6a312e4a87523e8990ae62b414c93546c19e954f8d756425cfb4daa87fccc48dfe9928ec35090da0c542829b02eeb3578fa7e062671b8684fcae9b14728f5999a743f8b3ccd594faee1e1534504ba261b418acc57ac1)))))
(br 127
(br 126
(br 93
(br 153
(packet 8 7 14 0x14b89d3420cf63051f1515e2544e16b299fc9367c5c4266a11f39434932bf1f13d84a3e47e3b85678628933d67aaf9292ab09a7c6c306131fa6846e9f298a8224c635d2452431c7c18e3f5fbf862d26d6538b917484aad243199b29c7c9e8b9aa890c7cba2658a4845f8a12927d649ee274d094bd53229b2108558ca69621b2129b39aa8f54f6835baba5c3f8a5a861211b292921063f50926f152b5c7a94d4d453deb29508f51325fa2ea1be812e4d4ff39abc5c53c2c4fe1fc2951a6344d5d4321a5828612c307b568ad23caf61cd478af426a9926b1750ac4a68234fe633e8978bb26ab07)
(packet 8 8 12 0x293151622c53f3d1498a8589094fb2e7b35067ab86750837a95962af4f15b3d177a78a60a5358a777abd24fe524509acb48c9a7a925e94d2f2926aa69535ee8e54e4a4a478a7a94a95ae2434d08499eca27cc308946986a1a6ce46b93d4b8cf8b88ba34c62b58729a5c7ca39411e264d1d1f067a398329b5bab8f5a5c867a061dcccf47061a65eb4b9a8839174bd3ca0a0e41e2f4b08f67d1c284ce678b4d1e0ec31417a90755eb609950c869619f195055b0f5abd2e8e7b9cc4c20f57292a5c5c47a2e6b92546d065224b492931f1268fc8483907adc2445d25aba97299a88d424f11e246ca49a88f5aa6462a94ad8af8388924e2e2cb551331f0538fab422e6f42acd2eb11074788fa152e55c57c5c579ea4a50a9759b267b1b))
(br 141
(packet 8 7 13 0x8caf652d715b27c99a5d9228c5ea5ca6a669aa7daf1f2328a89292ea19488fab42b51e8fbc45263a1498b9855aa152a4c4c8a7d065224a94b5de24cca0c7612c50919a8c91928792841eab352aa0b356d566b3d8493520e1935525eae10e49d969f33064a1eca2b424d325cd566b3d9093d27b238c8265421d44554299bba5c99a7b5709909356c2457b267b17a08772cc508a15788fa151915e8fcf52ec928a1673f92c7652b11195e8a4acc24d73219a85889384cd459ca4554266ab099a8b3949ed5a52492ac425c935cc84a49495ca6709252f18e86b10aad08752acd92cf)
(br 101
(packet 7 8 9 0x90d052924c8fc2448e8209521e96a394b0411913f09b086bacc8ca7d82898f824e32a10a5b5e52c18aaf4a381ad0f212335316a485194fd1e6e45c16a6745e8e8713d9aa328f94128e4267b358ba7e962524a69f07252a307d3dabc5e93923f198ba7c51844cf5194f8929649f1299296aa1059a267a919ca1e46b1)
(br 69
(packet 7 7 11 0x284f67761ccc608c152c54295820cea35f88ec848f5c90740d66cf129568b9092c862656e667712383a1c15b0d41e4641e6649ca54210d9490712f2950c5c2722b642a11429fa3c4c498771174b94c94a4d5a12e3bd6c8b9174bc1d4333ab9371479e8b39fdae06b1)
(br 61
(packet 8 9 14 0x33c59adf292722af219e8b119e8ad544c844abd62c50cf64a832505955eb18a99f39a3c4c50458d55424f4426e355ab8aac951529b13a4858ae4325eb0d16dab929226f122741a381dd62af8eb1462856ca49ba4b2128e28f614de531541d62a128915504c915aa092133ecab13e90712e57a942b652cf5fccc265624659e9a89718b57163471354b8628af589f6833f9087acdcc309cabece2c47aa666f415be46474c904e55e7db2ac41dd5e2f11e2c52e162973b82e652ad0429ad42c957c1c5c6aa19355a6818a774cac68217f0703156277a0c3652314679610b11638f90de527378ed5e675b099609860eea3ca4949231322fc41186832121b2950a958a182f505fc866a212c523e52ad67894c64264c54fc0c4b85927d0e465354c83b93733a8c465329794a85634b)
(packet 7 9 12 0xc94b8a50deb1a08a50c6af4c8839dc33a3d861934125c8c99c6194130cce8f14257897a7c1e460993b8c518ab14bd5c9b8af35d268f0b1489214a593079980999ca5d12bd30c5e99248d8619e8717a2126743d1d7ea50629698bd5c4dd7a4dd3d2135b0629162ecfab99c1392ba6543074bac46297a12eb9588912f4c63d44644ac5de2bd0ce18a9948b04b1678609dc286721dd231761a8e966b))))))
(br 120
(br 141
(br 153
(packet 8 8 13 0x9328c4c97aa6a7c55c4981de153f6f13eabcd693170bd2ca0f6cf9ad5d762caa988716277aadbc556ca3143dd5456d96534f0de1626b3dd5ca9812a6f35d4eca2ae6f149aa9d66b7f51c1c11e8fb04b1518c5162a31235896d3ed7126318636b83aa14a69dccf18a224c54f98c4c96d9ea4c763ec9309d648a158c1c18ab10b194c1c64b3ca614f4cd6c2ab1dadb3efe2644e98b4d4fd5cf62b644a1423aa18088e88564ae4608995c8dd3abd14235d8aa523e3160e16142ae63a2144c90ab910ac59eac4d62f457cad3785e99f5747844d24ad23f06331297adac17b53508b12f4de6b1924b42857b3506faa96513f57a4e0d822e48ba85322855a6313d2387ad345969e3d6b707358378a4ae46e553d40d63711d32a1ab9ec4c84734a4d7697)
(br 171
(packet 8 7 12 0xaaca4aad3d1725240417b75809be9b4911da78f59482bcb8a3d93010cf2bab1809272992cfc4a42c6537580864d850114980d365a1672902b45da254b4994d364b4124a42413b89aaa12cfad883c5d252aa5262e234b110722716cf92aec92892c6562d79491949455533418fcd45787aacc25d662755e6b80a3e2bc4a84aca64a8f1ea4aa65764d44863a32cb91ae899aa641ac994b82ed5a972ccde1aead0a6c52ccf618b5b49ca56211912b29aaa6449a3e59c257a0aa9ad2e4a51d51c242456620eb364841d46b358c9425d7629a8ec96f20b9254f74faaa659f3d)
(br 144
(packet 7 7 10 0x524a08141bba6673358fd6c588b5d365227c509ea97ad89f1ea971ae3d52f5d5d9034e4bbaf72d67d3c23e1ed62d745d3e33d1f23e45d9e67519072031757d2c2bc14b4d3daee4a25c5792e57162bb1f6935693d253733d5333f)
(packet 8 7 14 0x4a52524a4752594cfc47e720997ace4283012831fa983db3e9f2d4b9014a4aac75259f894a64a991f64859d3e532514f92c748091f29f2392d044e493c7ea622f29a587dc66b7351414793e13e21e4ab11234b883dad666b12e83aec266528eb3e9e2e34f0fbbbcd541272272fb93c76b6059c1f2b25476a73dc6823afb9ea835b1920b364b5e7a35cb794993c966a48c8fa9445d3e0dd0eb3a0d4c50491c64568f54cca67a4a66a33c8f27e5b4b08e56c43b3d6635d773fcfa44968aaa2f015e92514f92ca421e0e26b0748cfb3d588891aec522e48ca7c1c6f80af4598b33d8b31be46b13584069b53498d72bf250d7a9cd454e4ebd141a9dde3e2932d1192ecd445e964f69f2924a2cc4aaf442ac67b0114f9ec7453c7646458c9485358a111d38af52a20e41c87bfd4c21d234f59ce59ea3))))
(br 101
(packet 7 7 12 0x9321223afb80c9c84a6a27e323ed671f1ea4069f232c24d60e099a3cd6322323ea1d0751e4a8e8a324e5226b5b0b1a8e8759c0c4d4c13b90efb939351461354ca253ec107fc19f6b38f87527a991458ca533926a4a60f4f202476c3410799ea5221caf9e5299c929a2c9646b1)
(br 131
(br 93
(packet 7 6 12 0x4d49ea9f2125a5566b17252307479294d4b458ca496850a6652970c9a694528aabd1e53253d81bd1c0cea1a3a0c4a68e8f61c4c948c9a5a6a254c5528555332108f67ca4ad7a88d5e85ed941fcc6494929095865aa53d949424bdb281f64a8323d874d0c3aa85a4fe992b6c39083ee2e4b3503d9fd4a2656230c5147baa925484feb1b484c89cd5cf66b12d61a3d1a22d5b25a8367ca54333)
(packet 8 7 12 0x4e64680a84808c55284ca8562972124a52361abc2457a54d4a418c512d23602bd2c46289691b015e98c93a2e10193c2496a6b17abb3d4654c51542b157d2c30e524a4162af17e2bd872990d5e8e15b254a45288394afc2157e485294bd5e662842143ec055a3154a2b462a144ca85629709eb0d3fa3835b0e5291abeb6294848c5106a19aac451955142aacd5324254abf0b149e12afa59ec48896a43131299693505691eab295fcccad856ceaad212a199c058606ec356c9494a5c8bf20d433307b4d57f4b678aacd52524b01056e53555682ce52970ad278ada5a8d0a0ad4050b29133b5c944e6973550d25628b))
(br 146
(packet 8 8 11 0x35c475579ec9c5c71a1622c529a2b04a2d368f1317e11ead20289afd427a84cafc50ac4b62e3371431d44eaf3313745c9fa2f0191849c741fd5a9fd1c60b5e660a158d1c14d89d1e927accc35e7e192cf93c0ed68b1621064d51ecf182d78f8265867f47c9fb5c8fc5c55c61d1582a68b9aae999fd1e262d6a12fc2857e7b19244c6d9f91360a3c6092d20c9325a5352b5e66bb060869a6a851a11f474c8ad08f8facc3d966af64856ce4a3a1c518a38fb0428f133dcfd6228a672c4514ce25b4962d3489cfc1ed7e2fc6bcb46ba4d47330a30a38bacf0b1f529171478b8a199a2c28e675d97e4cd4d2674750a64b18bb998c32c6b39ba3d9efb)
(br 96
(packet 8 7 11 0x47c47e530146416399c5e1212358d251f8ccd48987dc7c94c4d1e2f48987556ca5472d22647e32f51192a71f2324666b6923247e664a6275b35867a8c56e933515b6784dd474b94c649681ae9d51cb653133d92925a0a49fe972d94c4c998a0cb48ccd6a71f05095b4b949194ce6a4cc6725c898a5569fe5b175dd5c50a924b452cfb96d5414d767dd25018b827d3ab8d2561149aa9495698b2989945207350ea5d8f507711e973503da6576c3a3b3c7ac04142bb5282651ebb0eaad61ca6334d)
(packet 7 8 9 0x53499bd4143475dc74478a12268f449453d5761dc1651e7526e2850a7aa04f72915e10a8b2668e9ed3ac923e24329aa830e5313b28164eb658e8b312614e2e970ea45e928b0a1216523a9ee8ab113d8e859ac62611267ccc43c8c5268e33e676b4586b0673595a7b1356b94918647e326b8bc8c4666a47c4ac5d7acfa58b288b9fd1f59ac5f6a3))))))
(br 132
(br 141
(br 153
(packet 7 7 12 0x11f45c47e9b5729a2567a54c285636f838d71622c6de12e47aed4307b28a9856942a5b7d34286b65348395b4fe7edf35a484fdbca6b5e3e26b3d2529ac1c578a1498c92b59f4dabd5404aa5d7647d4b3da693d153a4c5c5255a54e7ab18a89f0b68747c5c66a5bd4d9ed5eb74104698e9a19f655369e18c2c67a6b0c61636510ebd35d3ea628c5357a975bdaefb)
(br 158
(packet 8 7 12 0x2f4aea4c2c48bb3eeb6b117a09ae23f4115d9aac633530b18094d8f8bd67d2c9a82c59739a78cf4650123f6111f59d04b0acb391079c91fa0dbea654c64c045d93551ac4938a6b5e3f41a5ad44a69e45ca0acb4f19625e3f872b63157777a5c84a695547d26242a092115b49d063a99628971ac4b8d6af2526ba32bd8089713e5313eb30b34b90130f55464d7070d62931d2ab354c9355e8af06ba6444a14d6972aa9394d6d6240480c64ae82e51b5d80897324518adc75269990833a8c1b50a484ee9758d559f57)
(packet 7 7 10 0x157157ad8bad5d932909f0bbc663f7511f5ad2e4f150d64552649425293a7a971558823315a4d3c8aaca46567530339ad434b679652cb1d0b8af69e0713390eb129a80af697155ace427233ecb4917241cc150a5355a5927147070b1b68a149e9315a9841eab29ab8b14645de96508bb58c1c2aa97173aaabeef210588732ab213dab59e1674962d5eb735)))
(br 153
(br 131
(br 93
(packet 8 7 12 0x14f534a388112550b0e9aaf129a788fa6af44554211750b0e6a1869923d7a26aa158d248b935a493514757c845897a51d4315b2d2c5696211f4d14a8a85362a8b24f5b0fa83678bf94d9542324419928d080dad06c307d4c8a4dacc67b57d54a794d9287f172508286427fa798cb0a4a7b14f949559a9350a1a7ca4f79b46864abc3f85529b256488f5ea8425c629fd8251ca39037950a96ca23c4182b6aa61a3abd872d)
(packet 8 7 11 0xc929a5362b010c5a385bd433922e54e2b015e8a12bd9240410a87b29495566aa158d2c569619493d525620b8abeaf256493d4a54d9b8b116349162648c341a84b29491936592abeaa2c521162202325635793a149aa5223c58a5e2a40512a129a2c66a536424d480d362a5342b5011dd5652afad94d292284b1aacd425aad28e2b6ab579a8aaa8501a6c845842b50371075b2ac55f15a59ec5085fa0d9e28450b3c96c05861d455652a4ab413594d6d5a2536b41a85628b))
(br 146
(packet 7 8 10 0x14d29a526ab4724e2aeadaae2ca69215c54dabcdc9b856a9b473d85fd542fd9f5715719f55a6d26d68b08f608b2d54f629ab89ec56a3e2a1434d0f6b1997a9d24609154c8b2c869a5ac56a3d9f559387f2c5aebb10e6782260252a4c2f576271872cb492b68ecf478531ae93161a3851d8a83528afa0d62275194d2a73717e8a8a12b515bad1cf6fb)
(packet 8 7 13 0x1427b27a8905aa2506cf1f614c41a866e142b12f52e04b9d4d74b8b8936bc549e9279a822d3594ac52e49c80ca69a2ec316af9b9ec177418fac62a25c4d4b1aa94d8faecad89aa862a4a4a5cd6ae7b67ab4949294a91faa94f058d562f499a8cf26426ec3a0c7c4692a25446a3d12bd8a8aaaed172921490adbdd554747349498b8fb11ebb8fcb480937a984087b3ec7da3d4aad34840ab4b096e3e27ca4b3c6793e990bbaa83dab4194f6bba4a95422eca789f29ea323d2b015ec569a2ab37283491496789aa03692034d2529aa9a533d8529930d534d74b0371ae649ac64869569ee520f6ad2530d9ad6eaec1)))
(br 165
(br 131
(packet 7 6 10 0x1466b0b0a95467b2c2b89535e94d1538aaf60226a7b11ea36791528f3558c6415758d545a713479ac84a694d9094d29a8d968a50cf9c921525768d17651c32d46750cb45ab44592ebb19ac66b170197219eaec2f67a1436596b3e9a33c3dd6c58a42bb1215d855cf75b588adab420ecaa167d566b27)
(packet 8 7 11 0x25b19054e2b2d8cc9c5694796a0215b2d25a5e89f4ca8e2b370c30c3449ad471f29a23335ad82855b3512f0d94862cd4add1c1d9499ab3e4e15586ca40fec996c049ab3d164d4a6c049aa1b290678a35ecb603270c95365b1f35d5ca688aac45e8c1678a380d3632061cb54715948b514919f55608d7570a3c5426ab1464cecf35a8e2e1415dad5571862f48a8eec335a8e3f3926a49c6bc7d01a689f2ec11f651472796c058228c49d37b089ba2672a10a6ce63e93c062a4a45c66f350ad4f9299ab048f91f23ea36091f0fe54916b523ea38ace56249d150c51630d94a2aad24e5363f6324215aa13065222e9f58d54486aa29b2193aed4acb))
(packet 8 7 12 0x5ac93aec45d5c5345a66aa6935a9aee4e9bc9411d35dac2957650563639e85a64ab12aa55d632925254ec227e9b159b9371579e831cf69b6322a4744fd5d4a4f57a16b610895aa969b538fb2c4e52e0b5b1867ce6f68f0202c3a6d8ceea3a3862c744563abd126ae83fc76f74d1638f8cf2c461562286c256c54678ad58cf63b390aed37025e48ada496a3f7ba99014d54710147867de63f53b1c966e1674916356e929ea94629474126e9a8b2dc68f252c64d4b35ace429447b0ec6498c10c161ab4938a823d436308947ad425ec7215dd364efb))))
(br 128
(br 141
(br 100
(packet 8 8 12 0x11da2a0e035d5cde956b8f50f6515821ad0a9527e2168aa143acc10abb50856c5cae1428543856a744ce0e10b3304542c965aa13dabc5d8950b6a19184f69a6d17a5b4485b47c21e835b2b68baed6645cabcb456d2a56d433360844c9c9e945a4c5d5a9f23e1d456d148f9b50a2541dc7cd712a5c9ae6648490cf4aa8d6485772d1559e8556e33da989e921aa9210d7a4d565a33a6ccc3ad04fa55499a142b6922869f4515a254abacd0b3d8ba5ca085269b2d06b4a825d76b32b50a6f28262e7e5065a27b4d2dc96ae4b44b493c7d662155a6f067de6a619e67abc944fd1d93bee8a48d791072cb6192cfc43867de4aadc64e127b0b3e3b4509fb8a3a2ec83aaecfa9cf48f977415a8d707bab94d5dc1c3d8429ea5d15a8937a5e668f)
(br 94
(packet 8 7 12 0x1535acf52d47427b1d7d9531bcb596e245aa5a48d3f27e8f9e9254cc54d6b3d2964f6a72dc4dc44569a2df4d9691d23a4ce9b2d7d8aaccc99cf42ab4d99cb6e2b924a2c458ad67a24e4f65ab524a2d67b07a99254f52da6c647d91722f239e88eaa6fb9693d27c48e5a305078ad4c46850c8c50d562a20e6196d36674923a23dea14f51a56aa304f5474c24f424c32d63759ed562e2bb4d2af3d15f479262cc852ca9ea3c9335cfe4b292aa2364a54eca035d4e0f2529603edbe9641c5ba9d36ab175195516fa995baf850a7c5190a12eb937d4eab4d998a5ab7070a38395b93d4d6b39)
(packet 8 8 13 0x55442860d568a8d22e4fc9fd96af2502d51ead5c8ad0ada48971f693b8d4d5228cb311794a842d67ab92a6a94682b4de3ee92508599bd53452533f34c7492a7a5545554950b3c2d60f5f9c94f0d751843b2d6b3d15f9cc964622a9712e0fa8915a455ae49d669f0f60b335a14de97b89d41e6465167e10caac544987d3dcfd4622b6f024ee715a9c9d968727a53c5bd973d918a4dc55f29253d97558ac5e822d4b3093a0b2c9f9179e88ac5c8ba0682b922a49df62a7278bd263a1dca319651877abd741274f55e4a20ea12ce8a10a97097abb3c919075790729e9ec8d968729c5c4997224ca0840a167ab9aa9258f8976b8a2d5c32cea27e91a5d0b4127e28eaf25599be52b1)))
(br 153
(packet 8 7 11 0x4348aa52b10a5c5d6248e524a4bda6a8c11251c557a8ea522345491251af43ec7b56b269b250ea155add2562525151f62257653c4a93950bd44f83ea351e898ad3414649d1ec386ca57a129aac348fcb45da434d0bb9689f5ea522ee3f2564b0447857c8457d6cf606ea30eaad0eea1458478a13dabd76495624b496a842ab214b84864a89171b794dadc8d5e7b12d14950d565218c286427b30e9abb6493d155a48af23e9b1525a54ca9d362b4b094a3d860e27f1868f50aed7b07)
(br 145
(packet 7 7 10 0x1554e54d3d40cfb2ce5627ac540a135b0e0f2d0456f693b0c5888aac4f6ad9c82be7b2783d6c969171623dab41871fa084f62a6b8ba8e7208babe433d1932d83d2c2d45ad864216b61938b4c5c43d844550e5ac9e8222b171558ba4b299c88bd34a6c95392c22d67327107b48a94e56a2a53992cb57acb)
(packet 8 7 15 0x2c6829c941162cba9c94588a0ac6731f0b19c8a9050dacb1a8ecab1054ed28f44af64b372728fa7e4766f2112e2f429a8f5ed8e8e022b6947d4e4abd9bcb4518092a38ad050e4f45c62b475e8a0a2eb19c91d049d06e628ecb28f6543ac447947609475967ec913faa8b34540b18cdc62a232a39fad68ebd92c9c47c7a8eb216196511fb2c55624646199f1f0a2ac457b0e532122e45d6230d175ec55461622842ed871fa2ca48697922e3d91745b248b847cda5f6928961ca68b271196197647d536496533c9b86b8fb0e532d17a3ee3e23f4523f2d94ce428e6e28d151465d9f71f969290bb28d871f90d358245494a2b1f25222f45608b51534121b29b0c9c45c7dcb63e304153155ad864ebd65811721b5aa6b50c990c5e0f4b))))
(br 100
(packet 7 6 10 0x2cd82479ac1834d8ca531b1194a55a24ead41d66cf04a48a7b27294b3d4244d1e2265363f2d0998fc949395789ce451e5a25aa2d348fd064f1960889cb40b0a565aa199ca60e2e32d2a71903da3c47849114f69950ca636bb)
(packet 8 10 11 0x8b1699e92d99d1c3d95a24cef390a6a471f1464de831505dd5e522d7378ac9533192728f84fc54bb08ca3d76a14cb040674aa862a22a0958ad2ee2a11463a86d5db06324b452e5a99272273130bb50b0d321333916618d1626577075cc84a39218984e642c3a582b58739adc666a27f03099897899ed324cc99a2c1213da652d99aee0eb994b3c2ee662a6b2cce362661467da6d5452cce20e7f5d891d4ca31764fd353223ca361a862a244a3122999482a45d86d2d4ae99a9c544a59609965a4b71939298da4425ee219c89a4e8f928273718aad4948a9a9b398aa6636a118627ccf1871f448a38a86193ebb47d1b9ab0632bd))))))
(br 103
(br 148
(br 126
(br 141
(packet 8 7 13 0x464c102fa1562b308cd5e7a4f62e9994d849071661e353526968cd5e622f33110ab3a789529eafcc44987356a3c53e0e8bacee2bb04da155f5c88499c21d0293172bd4794529c449251227b4daf429f0792a2e8559884a5c12c93bba9e3ec9145a9a9e26cad08924536b1ab85aebb4b4f6120b337a93458b80aa898f87948d0ab127a23e9b53e4a29e6329f5fa2a354f0113f9295754e622b614f5798ddc28aa74c6ba84864d143254f3f929cc4858a4c57a20345a4d3ebf1d)
(br 145
(packet 7 8 10 0x4063f5d1397adbc324203034387a99d0161a9d1e45c4cbd4202a761c7d474b28e1668126451972122a359a34c37aa2c2360e8c90724a8d648c35949f88fa5c960251c51e8a59e97171621e3594689740c044b92580a3e3e1668d27e2b5335314e202bd47d2c11eb911b4783815e0e815683c95a8f64ccc80b0dea9b)
(packet 8 10 14 0x1ce024ade44d95da2cf49c8b5c042b562b31fd3c2e51a34859a0459b24f111b01a282350ab9314ef4913629e9726ea30589fc9292542d5d360b1a7a5cce25547793589b29e67040a6e02a359af414e5999c53a3ce628ca3a2e11e8d80a9d86061ab4ee099419cccf57026547a999ce661a3d765d4494eeb10bac044c8792e8e7593bd4cba9730e779ac82147914a73bce2c52dee8b1728e29e021bc37a5e2ea318615ac1848c3232225922bb45469035380a3d371f0b145847a1aad3d9314645691d8ca3c3d61b6b4d8c50f5b5c94518a4d1d16565391494695347d1d373721a28c4952264a6c25522bb5ec660e4650d2335718643537498bccc186adab8a9d5cce29ca3a3e9640456587470c3458b315ac3166873ddae7f03)))
(br 132
(br 141
(packet 8 7 13 0x55e5655e633514fab95753c257579adcea72518a3151d0815ec05462c4c50b3468932cabd42c06af3d2068f8608a9204d3390a9c9e736513da9c7d4647d4f908bb0bb24f0f4f998becf45c95a475264d5434d26a2c5659e856cf69f6b0ad9a89714a9aa148095aada4e7b77abd545769a050a3a97b2d3d5799820ea15691d6295941e4aa39c96553456a6753192958adaad5e6b5f112554a156837cf60247c81cd64226cc91622a69b958775f442a06021664daf42ccda8564cf42c6aa27a569cd92192972a69b95cd6af4b)
(br 131
(br 149
(packet 8 7 11 0x54c58847a2d4229e060b1aadecff47137bdce418b3d5568e0f5aacf49eaaa555eb47bdc840f54dd4e6e4552507f5eeb2f5a3ccc4f49ec84fe21490a2d4e242a514290a9c3c88129c33a94d68f1524854a0f544d1d3950a2d862147a986b588110150924d68f24a508a14585f9ac2e4da8b4295c548235826b508c1172992c516771722ab478e88105e8368cd5b59c5cdea64c4409254d4ae4d532a1589fd3757)
(packet 8 7 12 0x5540ad4093283aacf435d4c51ad629c2b5467b0c9b28bd9ee5a9b0fe1fc0fcfea13daee9e484b7d545d9217a8a12ee0769a3c4c569552b441afed604f50b0c2aaa161dad161eb551427ad1c988f59b8f5186a1aadac1634db583ba140caa15e9627f228f53cb24409690a99bc94648a990d5542081aca85ea28ec396ab5364c55559c5b70e586d23d6ab6b0b7a8444d1a7f7a8c49fc28461ab6f75596d1d7733))
(br 146
(packet 7 6 10 0x4051ec30569b5829b136a3a5c7c272f7b595528e962ba2f696a3a3c4c52e8e8e9690f60ba7b4da855a52c7bdac4788fa588f16147d2deb4789ccc40c9bda46066e5568f33b580bd99d4cb5973a5b0cff3703df02a107facbd667474789ba8419d424507f1866750bc46189b22b046287709c9dd367f1266750ab4809010933fa857a0993bd4d5a1e250bd452856cdd136961a3eaf2b)
(packet 8 7 12 0xbb23eb926222b47b68a78c920df515aaa848f91f40d521150b010f6819130369ee2703478610c38986daaa954214aa38fab41019e833afeaa8b93853c9b50b2402ed56d72722e9b86ab666314485325f5435517daab2418aa39388d2167b0108f2864e45c39c7d36ada58ad2faa714a23d1a9b242c31315546b3595d5c4da6a20462ac4ab935898abcd656a13f90d2f445e6a5b464c348a1ec959a62aa19992b256f5117898f595decaaa3e20458b1461bd414391aacd6575718a4366a3241fd328687f10ac340a85eb335690120256a041bd371f26e5d6b64de2f3316218a8d08d2ea851e0a13da5c7a8f55099c45c2299d4245e5aad40c4d4739))))
(br 128
(br 146
(packet 8 7 13 0x478c111a850bb1279f46a8442ac6af2b028c95a2d5e2e28c730a2acd1a58a6e3f4b0bdb58adab849a9e24ca2daca2d1cce51e0ea111a596d68f959594fc3591f4b91bdc516ae23e9614e6b91824d87579582f47b47a1e7f0300d2bf53d751a588acd2d3d2d73fcf90745c8722f4b10f3f2724989341eca4e57b4f51841ee75f08fa9ebe11503b5ac48b91f29eac8c164dcd4f53a29070a358d14ac96b54e620a34692214d0b311425886d4887b54d14ba1428d142b114e9344a6c539222f48dac95d5153f0858ec5c98853a4c854dd4d92730a7319260b12fd0af1b5d3eaf1b)
(br 141
(packet 8 7 13 0x12caa96c59c8d0ab111e2e49348d0a40c1b6ba85aaa344293d53eaa214aea7b55a9846a5439d244c67e0d273a4d74216bb4fafc745764e29773095a5de6b247c95648215635711242850994ad214af5d258b98ad15b27bcd5c56d3d262b4570a4d6562285924b23a2157e93192215274faf8afa342b94911a95bcd64306e6182a11364396cae2869e1ac304d6434ab26a6142570b6938935185c96c4d8929142a34438ba40ca1328671acaa8d66f08a284da4b42ac6d7450326af559891d15355d6685093428329bd46204c10e61e4933246a85abd567a2142c58205364ddc2e8a329d636b42d5caa856dde9e27b5314f2ccde4ad4f22ddd0a10a8d29eb1a4d2e8b17)
(packet 8 7 12 0x214a118b2143412d48a3e3e25423e2bd5e9745126c58ba045158629e8fbc62e30d1791a8c618acd162e23f459592d9182f52aa2c6428f4561c7c98a8b17a68bd1624843b8d625d1d871f050a2c588ecbdaea1e27750a6e8b172aa5564249ca786c0c8b89089b29de2b1026de34b8ba368b2babb042fb2115a2c54f45b588f06b618a128cb7d3eb68b1ea3d64228d4f96a6e462be5168f210ce26eaf6b0a3d5e06040a6d42ad90b0cabc5e5707)))
(br 122
(packet 8 9 12 0x1fd930d0511a4244a27b4c8999ed931305d9253a5187baec5d95d3229cad6484ad4e5da65e32502ed42488c5176a190dad3226c48a354e1534dc8c4687f3dd1c0fe910969ee8e814dab418d53a3a6f2b0899ed429688f0f645a844dcb51abb999332673925628f335f8c312d5f543335da64959664cd764ac5f82fe6b335d91533251162f52519e7214ec395c8de22ec9cc949ca4ea712d4d84b48aa15dccd9307)
(packet 8 8 13 0x26a6d2aa1872b9a895a9e3f5713f30e8a4fd2b8ec94478ee2cce62ec3390e9510e24e3a5da85322a6ab88964a3a7326a9f95327b6babc9d4f1b09b17a9d99899dae8e274a55d86f2c522294771864ac8b538326af1b2574592c0cb591b1872bab864a6a990a759ac67a30c295365f928b31164c656a507b59b269285448c12aa1ee6a992364ad1bab8a70a9d1d0ab3a2cc440d4e2ab1ba7cf464895d1607254a89ca0617d0a9114e0a547b0e072b6293928f19042d1d4b491178d94f99d5407bb8cce9e2169251c45eaf2b98899d4c459eca78794e6b253e2eb12ca2ee9e45d2b9cb0c53cda2e8a34cd0e90899a1cf299aacd42ecbf99848cce8b0bf43cad4e0f252ccc9888b19d0f23273216189b137331572af4922cae2f4508da66a5aa949a385dccc5d923c8c6e9e2676b266bb22f2ba2c954307)))))
(br 142
(br 126
(br 92
(packet 8 6 11 0x12308f8f86711953a3e2648d1612e99c4cf75b16a0b39cd3c98898ad51f478995712f1f99aec4e62e998a79219cc5c4b94758d4f1f3393351c24d2f373d84e63e99c6480ab51efb0ad17ab34788d123a788d15b8329f239fc0c53e4685538c54d4a4a14a78eebd4b8a71314dcd67717c5266a29e621f6ad9b9cc1de6e29e622fd3d271b262234ca0998aa3e3e4c48d9941dd3295498aa90146c54651313f915404f6955e89326af12622637978a64499322c2f164984b8830d557a0455ea3e47f073764c050a9b)
(packet 8 8 12 0x159aaa36931b12347829e8d2426953d66373f02b4d293a48bd11efb0933c8a32b4d31baccdc15b9bb1636992720b59b93716a5ea3ef2918c8855941ec36a4e6e61237215688f056a4d4f1b08f0ae594283882ca151a9b59847c6c1fc7749bed5b3780b2453e024d95a6284dc253127e9b8be4dc04aeb10bb4c833af45ea64c211f59b244d9765957e9909b2fd32959285557a7514792a643aa94489941e5374c81deaf332ccc240c2af1f99aec8b9f6bd3aa563209b58847c8ca7926235931b53cfc3ed7a17b590854db2566464564ea9b58cde02f1))
(br 128
(br 141
(br 100
(packet 7 7 10 0x7b1253da343392e3ed2a13e53d14f2ad0934a909254af95229cbd3993d2dc96ae2a72726efb0b0d7c9250c968a0734aaf41e52a254793295a935aa3c25e7a9ba7e09ba3d7b3d131aac5c9889524c96ae153aac5c9bbee8a18cad11e931312aa4b4a9664947347a7d6a85)
(packet 8 7 13 0x13111e54d533d14fa2cb4348751a522584ad58d244681466ea18488f11f7120615ab5b8e844fcca0da1372532af51e4b4b5568e5520672f32796ad53d12e3c8fb2d51f37155ab8bda782f50b559e9212d67e53c5de4e5c6af55a2e857217ea10a35f94e5689b8ad93c2543492122c3454fd4ea925a2156125a9bde68a0a754d14b64b642b934a4c9f8a3a793f0a781cf6a625aa31424fcd28fc48a7c0c236064f52d2e27547ad5724fc5967f4f15f143711c842a8c3890aa758ad6932311a2d522122b52c47514228d6a13649244de8d388bd1468d15a23c49d6e6ea18483a8a2cddf6124755aa3cad5c82c54f03284598b54984a94581ae51a8f18a50ab4f229f5f092d4e4f45246959232b69f3f1553ed7a146918abc2462984f65d109518fb4b92d422b42b52a6149cdcd359))
(packet 7 8 12 0x1030f73726e3267f0d28c7b92724f595d83036384cddf64dca928e4240fe6584cdd4254af49b959ab937b1849cdd47939a45a64e2d327b298b1377f147849370b52dd1e4f79abb26568f11647896a3c1c66e9685cd3eb68b25a9b918469094da842ec91a2c9b42ae42354254c8188d50b0e8e9185dda52d15226d7b0964a3e5707))
(br 132
(br 141
(packet 8 7 12 0x9c9bc1b592851279ec0c569724ccee27ac936826665348339e532c53255293062a66b226a9ea36063142b234d555264ab455eaa5c81dc7b5562a6527210777d89f628c555521172bd4b8538ef490aaa666ab90a781b151a26f6f0c54b94e25ccb4f0abdc6ab2742ac45281b526bf4c84dce2a510ab18689acf424cea990a7d96665553d4d6ae855cbc45a84dd4d39b29250774cd5425cf624cef4f99935818aacdc9ca6f2708aa948a9ed2e28c77468629dc9bc9d274f348970bb3ba4c83d4c6286b2354a3713507b27d7e0e2aa7b155abe0e6e9b2729b937c185be6b55a9c9eb6a1)
(packet 7 7 11 0x47c4795bab82166ab12eaa13c426d428f51ccca391e8f847c9c0b2d4d428f93ccd7654c51cf61427ba6d1f3311f47cddf62849e851cceb150bc429cb54c869549477893324e9a96555e675317f99919ab80c3798cd5f274750a3e572513db1830d428b15a5547f50a6ca498a1c430eaf472b3370b5939861fd375350a3c51d165844ca6b49508c9192a147ae65707))
(packet 7 7 10 0x2f4b11538b8b1176c98693d55c9594f08fb4cfdee9385fcfd2baba66072512505fa669e53c5f8993b8652fd4f87abcc453853a553224ea7a9d733d8193926e5193d496ae17b370c249d5e668f2ca266bd9ca161b1b))))
(br 145
(br 126
(packet 8 7 12 0x64901b1d7419cacbc5460ea80d3444d4ec947d2cacab65655b7894752c0b6b178a9c1bd6242a5d460c926a5d1e9b078a9c5284ccf452c654e6b09ec86caa38b98083249ac95e2b313592880992f1a7a9cd707a5810f4b928c9a7acc438879f98b0e63b20240480b251a2623156548c05626ba7a9e370304dd3f196080ea7d61a9cb978827d3331048a3642b913e52c61d6e72f19a8599070da8f20e1b51e8d53d2c5ca328b133b389f15a9916725233334789ad2c5c8ad9ccce0e9b64bd498a3207aae3194cd76721013c492a1d67071014a919117a9a55e2a324a5a9868fa58839624dd3f191624fcc45666e2e663018d8c91ea3261b350b15c93f3120e45c59573076487a8b947a633345de33922a245861826d22e4c9cd3e0ea890ea9158c644569a55483d66721463d5e3396189cc1c64dc42968f46e0f5992c0536bd)
(br 128
(br 100
(packet 6 5 9 0x6723296a3c338a5acca3cb51f251257889ebc52b539174952d485370727a20627e56c36cb4f45e4225454ab22f4c7cb64e8f15aa71275989e9e55a4dc54cb72747a7d6b1b)
(packet 8 8 11 0x4dcad41c60892c55471f24a11549636a760c0c8d91b4294b8f8f11e30714f53c6e074d0f18f8b9304ce1e33926e4e5e3255182e54f0313978c960e4f4a4893c0e7b5d2724deb32513e538a73581226b31a9e0613eb526ea350d3e376522e509174d84db0d1e45de23c4456b28f45c1f48ca6de2069509ac51a6d1f4d608672569f26ca5a8c143476189ba86561b4297694fbdd368f9288f0b31e2206b6c34392d51850b0d1e6b1177892507aa8d86f19c9250a347b0e5a9b838b2d552d25a8a92a10eb14da8cac90751c9453d4627b532de52e9355acc5c4288559858d253e2851916217e8d338a94fc9c59a1d46112aca1c2cb3da5915a98a4cf6bb2747ad636bd))
(packet 8 9 13 0xcec3272a305b22e4a991134c8ad83ae430e420a361c1e7223c09db7ce587132564955309d51b0e73071139c8a325667146c311e9f8cd35321873926c5960e618c38c8339868f9ca844e85b4781cd1ef74da7d7ac12269c9039292513d496a6959373183b2413f479592b2568f9284954ec98d817a20458a24b6b3518a4af6671b05382dd969f3314999a3e36c986861cb411b2d5e92558d2c14934cb6b28b12d5ea6c96a9e496960b19e8f562c8452cb48c899969629145d1c5c92d12724b6533a8416725a5933adbd66a4949296342d256230c99c6c0eac347a6d7b390c110e4dac64a067b1abea756c486074761cac8b8a59292523e3653c9aa4a6b092d2cd6f5538b317246cb4bd08d5988688d47ae666f54db260ef1)))
(br 126
(packet 8 7 13 0x1252673913d99d349289ea1ab18493378cd4869197884f5924f66b558da4c4cde2266f10c56093311ab990a669a2b47d93da594b99a9c9ea6610132a7ed615a7511b2583a6c27d3619df64f49b09b3890e36930f19c8f192a159217309172910ea46b0458e661dc99a7d12f19ad244645328e66078d66af335d853aa6677d8136b912b45a68b9ce6b35704dc0502226b2a3a5c7c1ac808fe9b07f4dc1c464be23291125acc04d6a3a58a68b7c96b3018d9091534d8bb23e0e275aaa6eb319998f12cc788224ce9f598f12e4232f151accd74b0b9788b93c48fc069a28d252ab33aca6e720892c61b090b15c8a2a933386bc66abd)
(br 128
(packet 8 8 12 0x9b142a32af0703c5474b2e71b9c88b25e56632964dd46408bcd14a5a043c51b2fa16ae2aea7c6c46d374ae2a81a4dac53936019d426b51b0c41d429ba59150f1abd1657471364c5824655a4644e5e2c11e2a38f84dc6c26e564e68a8104fa2406e638da5cba1e4c50b61fd394dc5502ad2424e5e222b39409310679cdcc28b2733a0636a350d644de425144863f2509ba292595d5d821e24267b4b8382156a296ad214aaab2b115a5550b53a2d244968a20f31aa9262ab4513d95840d56634d42d5e36c913112b3d6088a9fc555258d91b8aa6c92819d6234a049ca7a5562a0b5468d271a48de36a313e23725509552372545536c1ac8509fc7890942a6c78b044266e78a8c5567a2ab3dab95914f8a89b1e28d1398aa046f6b2b29c89889b9ca05535551c6e9abd)
(br 132
(br 141
(packet 6 7 9 0x15355416e920b12ddbc6096357aacd44ae6a033d3cd2a39c852d54296575913626d3e60cd45094da9a4e92535595ec542652626c9aaf42b563552993509b26b55aba1486af5833d)
(br 131
(packet 7 10 14 0x9b51c618c314d899fd76172bd2845ce6c1dc9a90daa88690d2baee927f5083c4febb5eac4142bb2b8ad26af126b0d3bb0c648c929264a84428f13aaf4fe554ef534dccc3244d58af11924f515a6899136c19aae51a4f44d9162ec50a6cff350c94dbc45191609a9dd5b494dcdd62055d933d99a6ea74b1539e89bb88a14f49996b9ecdc31542f1ac84dd5c30e66f14de6b2b)
(packet 8 8 11 0x2ec4dac626d460649f67a9b1762b4195429f4dd26d733115509354f4b9dacce26d474b0a626b0d2aa26b0dc5dad362aa294b99e8c92e66a9ba5862d4cb88a1316b2f11733d099a8e3578cd65757135a484d692b555e5a509491361362ec9bb5d24a7331722d886cd537575889abc43c57a2b32b5aef6555350b99ecaeae7f086a05361423ba7c4542da15029ba488b1e32b29a4366a9bab963534b7a6b551e35708b10a9bab9130de9ba4daca7336081626f4091925a58a042c6aaf13aa6c9e8569427f9b8bd2673578d2d4739)))
(packet 7 9 11 0x1530a3c7e6a4b69b6317a5365a2c6a2d364ac146c13558d8d364e414d765ad3609a96d3e98a6eaf3360a370d125b19579585d8b145d8c2c72d45b0caa8ab89d58c666a4d45eb261a0eebb099294ae2f8eec396a6e6707)))))))
(br 100
(br 139
(br 126
(br 131
(packet 8 7 10 0x4b936a1042d54429875750936af0fe2cc9290aaf3591b11b59a152e155999292350ebd15599987572aa23b1b5ad2537012661728da592925335556562926317280957526532b0c3be92930e926b5089a892a865211a1acc75778caca794953c4b91b5731c6d5ea709759894d3c99d8d422e497067469dc2974f468b1cae3aa1a484f6ab572025c929555432b0a1aaccd5e085949dc95886d8e664acf1aba6c404abca65621a579ac436aa7799a9d86bb)
(br 141
(packet 7 7 10 0x608c14daaf551424d512a6d2427cbba0a924345cae34d498536aa0a7a6dee9f212461c4a7bdd055f3d246504b31ae59abe7a54c4491d21d3693290bd162a73a8b92850a515122932929257cf44d93f375993753e4624a9b22499a4a13e27d4e65a2a858301)
(br 51
(packet 7 8 10 0x16f292f723e26ed7471559c9e251d1f4f69b572a64d49cd4d664744dcdd531014997c8087bce6a6b3b5beca9a6e9488cbdc27e6f015e84fc0432cf49284d502bb4facc9ea0369a493d49484cd49e85ed3e4b2925223eb9406e627e322167b4dabd2c47d3723)
(br 41
(packet 8 8 11 0x406c7453c6f32b2c658e9b3307dacdee48c5ccac097b7d55373380af45692b80a1a17695a7de31f26e4044f501a6cac6bccf0252cf721a232b37ba03815e93540457929928a78094528b2926a895ca3494a031d086d2d76536662cc99c35ee51459a16029fa4dac5067a2ee3e2e53d9988998c2152eb323ea7007d62b927d0a8b044b051f5382153e7313e5250b4f59aec4048d0e647d013fa7d7a0f152a7d0a9ba592529b45172619ac9ed54568a713d58889a695e5215b7778c7e5757)
(packet 8 7 10 0xe2af10a5ea6c7d878a9e92ad1621634b145535492bcae52a104da7d5a2670d1334f9954e0774faed7a2670d1372950b047b843bddf64066e26c9f1013dcae4040d6ef292029fa4a84405364053ebda5acc4590d0ff295086b19456bc4a5913bbc354e2848fbc4284ff292524a513bbc35360b645a7c3f87f4353ea11e228489c35224cd16a7046aec6a09f86aed7a10d4faed424a451657778fa6d8227b6b47c4d8a7aecc60fea15384298c4f4ca730fe11f3f8ccae9b4fd2d6757)))))
(br 128
(br 131
(packet 6 10 8 0x1752ea8530242d56629bc6c5ca9608a855e8949ac37a6eae2be42155bad5c2350ebd03894eaaaf8dcf415ea7262b58d93726257c6e4325)
(packet 8 8 13 0x1495dd14496a69b2a623aa4d4c873d14f9ec8c2ab539e846ae345a494f4f5550bb4512a5982bd4d369fabcc457926293752632587835a5c4da7c4c4493caec4d92a93ab8abcc426d2f1d9996b4dc248959f52757a2d343ee1e90a463ec26e3e6f0f1a5a7d662cc4ce9a59a7ca2899d153ea113a4b8368d36f247334fabc319427d92e938dab42aa8d0894289d4aa7d7a24267a289ba7c9b99c27ca6aa76987af44de431f929314349e886cf5375513d59890a4f3d12742847d3e953bd14a62fb0d10a50ca4508ac9b64f454583b88f9de43452aa90cf4aaccd374b1273c64a30c1de1f311e31f1422c54e1fc8b1e29b6191f1cc98bc53e3fa2caeae09b2ba7c5ac9e8b321dc68b490a2d250e554abc9421d4f454fa84999334b854c869b0aad4d37334389ed55254faf636c1))
(packet 8 8 12 0x149262c10ad598c1339ee3044849ca83792828933c963efb16646e6626e3e0bb4aaf41dd775716ba483ba2698a6eae8dccc5deaf1f60c3435892a5b4b1212275792b0d7625456cb40b1b8c4eae4c637259494926a5ec345c97621d872d99c1c2c458d2ca62d6b104dac6af4b5982d73d95dec94a7b0f1762ed1f29ccc27abb5e898ccc4c5776b298568bb50ca447e7a27abdb5d2ccf4d09ecad3e22c78916ad14daaa6d6212a86d5443652a153d5d820c1aaca44d828653554f656af0a121a2850b57358af4dac44f696286664853396821666a1256216664cd5f2d61aee0e2af31153838498931aa6eaf5524214253c1eae98ca44f854e1e9f5e8ad15aa51628535d5e4c42b54a9549cf63709)))
(br 145
(br 126
(br 61
(packet 8 7 13 0x10d50430ca4495079c88b30e528509b187292fabc458a110e9b6186b2323ea6e8f030af2f5364cca3d3d4215e5ea6c4dd3dae85797a9b2b68215e5ea6e9f653a88b08b8187db2d3d0a13e165374f1378dabc83826edf599bc0c1129f5093711a454daf64a2cc4b96620f2510740ca51ead137a089b97e9a51d375064a30c505666194a844a68e5dc057568fd1e61d1eda30c43843d1cce51cff8fa9a6deb012022657a2644b93e52d3347ab42b6a1a0acdeaf7)
(packet 8 8 12 0x26c50abc7a8af3a822d5a752b83d4d73383a3c4a6064a51a3c53247c142a5579014a63e6b47857a3ca13d42031f11346932f547d2c1426b838405297a9298f8ed1f2b36a9c22ca2caca38f14d99efe2f42d8bd4dc7c2b516f7186399012d831bd516a7478a697b3713d9bac49e89b27a40cc74fc3a9e369f00cf2559a1b2911b5391b24b074dc060641c60846cf460a24faa70b2153b7c6d410eb5d9e88194c05ea20e6716a16a2a73733a6e0620e16a6b81a6c26e0ea1a788f56c26d1e83d2c5989f5ac6deb0117a17261a84b37abdcbe56c5cabc15ce23c6573d21a338818a1579ac81a6e0eb1059c657af70b34294126f2b9290d40c78cad4e23c92c1c4de0f0311e41d1abd4dc06c687))
(br 128
(br 141
(packet 8 8 12 0x13743c4b8d74f15e6bc9483981474f504dd3c7f075794f0f52babd2f33137af90f494b524e2d66e57b790f53cb5ad807ad3702512f4f73704298e9ed79990322486ab41ccc62da3d4e9f15b9e89ba7854c8659dbe4a09f4dbd426deb49538631ac81a9e422eb2d2ea63575a6bd4b78b902d986a69b2622a536a77a9e4566e254c0dd367b27e7aa3c3c8af30a16eb499984f6ab5359426d1b2d13e03099d3f35d4d368517a59485a483cd4c9f7a836abc49e7a4faf40b6a726ea64fbd6ea54c35cc52796a3d6a87)
(packet 8 7 12 0x4cc99af499986a794f2ab334283ed3cc30f62b51f334acb43d9e24648fccc9686b53b0d1ef51ae4361e9987f2630f3387f52c8189f17a7f22a6cf643c458a5bc53e670af99857878949fe6e7b568af2534b23f3304394bafa6dae26e3f2d07b13e15c87c5d1d370f47c94538aad2c2f4b5a5c9457967a5cccd621ebd16b2d16f8188d9689ed4c9eca61f2507f7a8950aacb4ea0dd1ebd46963334d815f3350a1c2be668f15a12b211ad4e2bd0e43d1f2b21e1ae0662c988d6495423724a5499d0e2051e9b6195524228e47c3d36c30c7a6d7a5555e30caaa534f968970fe25f1e9b05ca1eb6af7accca393d4b61e17a371fcaf17196887c7847d1c5ea755f8b99896af49695f33a5c94f707))
(packet 8 7 12 0xbd0a761ce40994dc7e4a14f498dc0c21dae52e3e29c5ecce370d252a588dca53614e6b1725ea6e662bc57a9c42ac64a2c457881accaf58c94869312f537333d88f10395a9c4393181a6d87071326192d0ce47c3e7210f4791333a6e4a183454348790394889bc53e6712b52e4a93a1a47e1e8f2520ff394ccd64a454ccd361370f1322a5373361c1cc588d98860d961a1375353c57dbe0e2fe4367e43ea7492622cd3183a367a0a946c1e5229f870b70f0796094f87cf53f1b5390f11ea2c6429d8613f2b87ce429cc3358c33dc1deef5)))
(br 97
(packet 7 8 10 0x3ed0d0fb9ec249b881a9aad2062857658c244ce9b013d90d40cab93714295998b19e895143292c69b0952c944cc3b962203332072932d1d424845165349252aaab4508ee2844a54277589197b9ee7e15af1149063509854e8f12b47d5a19c8f25639a9d432952bf4479494fd2b948588a757e7a0a756d545794753d5e532b8482be6e568fd06d4ac252d16a8147cae0307)
(packet 8 8 12 0x1090254bd47bee1243c84becf7250a795853cad1e4dd03101554774dccc81cfcf616232c642ed253f94e47a847888b0e6fbaf836d4c496ea6194ab54afd21242495c064a0e60613baeccaa1095cdc8f50889a2d2b56a95fa0a184a1a7b23e26c59c051e084d364f333dc948f880a86660c29395bf455d4e162636b855c49a569a5ec267a4c54514e569666308f568a73286f166a74a82857626d6685166ad28d34194f62cc6b9ed1e1366517649a550abd80c6ea69f))))
(br 97
(br 142
(br 126
(packet 8 6 12 0x51e570111715f0722f4995858ab441d62a12562844d89bacac44ccb6ad3c93384c06a681049af68e2675330862d04999022f68e2ec29532c5a9a8612246751078caf4a38425026313149a0ea3af6a6a180a3c4c6ae5267e46473a39614c55b5945adef5799947107489145d54a26c8f808b0a05634d20210140da58a2956b149b29494cc1ca7949af8409cca54568e6750c86572922609f52d5d4e8b8b59310bd52c66af2b14d50c5e52132a714f1908c9151e40df6ad25625212d0a99252a5539292267b1194a4cea55d8672528ca94214ee7b58a868e24b31125a3c8e02f1)
(br 131
(packet 7 8 12 0x8f55e7b6b0afcf462d1ce251d42284628c550a3ea60c52b6bf21055c1dd437baaab643479488b0b53b91e990e647916a109bad856cd6a157ac66f2b02f4e3551552b65345b58a70459de6e40c3aaa68a5d2424b68a0f34581853a76af470a18496b54a044891622c398c594a0542ad024a3542284ba2b417a6b4d8ba9ae12a140a3e562f4aa95e2be6f214b64701)
(packet 8 8 12 0x4f50d093c65f686a46ad0ad5888f998264811025099d47371178fcce2b09081a4d421fcc0bec50ca5621b4af1539985111e996288f94a8494ac44c9035087d9fca92072958d354a2d7094cc81cc499c8e024a491a448ba1210347a4e52a106d50a461e424d4286cfd2356ac4275358c856943332674d84847ab43dd0a1b48faea8652a50da4f55e246a709b5f8918fd4ef78190309fc0cfb499ed231ee586ca23e52a55682fdee2b576451628526a42666a527e4fe526d50a65e325)))
(br 131
(packet 8 8 13 0x48c55652252c50eead84ccc1fb394b6de0dc3ba4443c045bd3b2d2025381e3358cac4ef5799929040ca53b2d0fd51e46232770b1aabc4434ee919989997c54c6e7780af6f69b07728aa57889cbc5090539dde357a3826410aa586d24809e35735a9c808aa955bdc24aa90121285a6dbc7ed5e5226b0958e1a29258a8446a9c2f4ba4094958e8a9aa6de27799aec14369949454a4204ce57819ec6875ec56021338ad649ea8e2c75999cdc5ee8e0c18accea64e6e64f6af298485150339564bd28a204508eeaf044d24399b54a14533a84892766aa7abca44a55e53559968284d67704b3b945448a528a4889d42ca4133314489d50cd4e6a7abd1cbf8c3d26a62b29693ec62245da6a771553166aa7abccde32b)
(br 126
(packet 8 8 12 0xfb48ca49492028cc7ec62f5e32b04654245553a4d14a3bc65621c9b9199ca2856ac4292a1a5c841e5620a79599d434d9484cce31926648652a1252bbb15e24a4204949949522d5a7f08cd163e26b1f5682548d3baed429f0815d846902bb23eb13b88126abd2531f3fa6c285e20e74b0eea194a9d835702050e1de02bd4d8bd14226d0f2909b4057a4d4a5a4bc41fca1358772524348aaab015e9011de3e7f4da06964044d6970d135a3bc5f6a3)
(br 146
(packet 7 9 10 0x47d5705d99d421f6a72ae9b5884dca443ed294c8c21d42253574dd657ac11370bd4ed1df64a49d1822f49d8ad645657a86c8e96a3246969012032314d45976808a54d5f793338bb09f5d8509b536a512660c06ae15a274a42474b948c124d2358c0546f1)
(packet 8 7 13 0xa3a3bec284a3a389b99850936a3a5c2423f4b51851c7d6248c51a5428d3b155ec049889587f4dcf49abc4256ad9e8958e6adaaca6121474aaf447eb247c50d2c4da574794d160357296315e20818fd16024a501101a2bc4ce4b5019190125620602678a9232ecfb1e32b29625335848ac8a151e534580d5c9b8a1949353ed2905ec668af7788a11154daf60267609232131313384830448eaa4f66e7f99af6029b22651d3d0674db040ce6b2ab29328a12bc569367f40c56122044090d09b8fc56b22a444a069ab11154a8456b3554daf4a28a2d1d8291ca6034b0810c5aacdc4c6b30d5892d1630178bed4739)))))
(br 126
(br 128
(packet 8 8 13 0x4dc958526d337a7c549b889136b9c792b6062a2c5232c74baace416b4b8c88954c4dac64a1630d2962e597239c8aa955838b98a92c2d53626d47530cb358cb1152ca6eaab199d644e42c6b34b122589164b2924a2262a0cb24b1b44d64962aa9b25769155c7d344d9338dc550222452ca1a7e3e474105b9b84a860a55224344ccb71b44d64962848da25411254891544d64ba2724e5363284e5e2673052a21b152368694d135991a7c519254d81758dd65131524b290b3c7c8e824554d04fd7eb3254a48385569707659553c53628c5c9e29bb1c8e7225c8da7c119a9d550d65ac6a309cd64a9d363e2b315a490d16271078ce6b2590b183c642c546b9aaa6e666f10a1335cd5415e674aa269a4ac4deaa4cc4dcce95a692b9cae44ceb235d9635d632735933a262a93)
(packet 8 8 12 0x29b412948dcd512a1a48a4a734b47c83cce1b0928212a9bb04ea13ec104fd15834d0a1435ef4144899d04a391da2ae5631925623b2b5086b2856227c1d632232c186a6c46532a113541c4d60e595c942b19991d26b0d0b99ad24a5a47391662af33acc663ef10a7ac52e1195cac5461771b29e1e34f9c8c16bd2d663c44091a1fd2a35c8c97512c12e4929195c94186ac5363034914226c06b49a5a1eb344b04284b30a160a6ed624b390c32b65bdc1363228457928a3115a5ce61ab14385cd2515145a4c6c789722c478a5458ae4ce5363e505ae1ae73052d269a4762a6714a21c77256362944ad3458c54ce9950cad2729))
(br 128
(br 101
(packet 8 9 12 0x11fa990f2ae6ba7a8c92892b06522e50f9185f246b517315998556ae0c1aa8dea733115272b5bbaee369b0c19483ecccb3aa8b9159609728d17659a262a972822b3530d6556534b9c8246375523644946b59e85a88959d2c4ec9c52d6facc6e4a1129d1b4389120af4150ad44ea8e2a236b5159b7a4f55097a0c345c93d24f55a0834a74b904928d7205b509a4349ad3a37acc566687044c9d152e89cd6448ad73328323868999d5152665bd33aa860c95155dd6455469339592be2b287b7d5667238da7c46e4a237418a915092c6d12bb2364e451ccd7355a6895d363243d2709d8a84ea530fa6ccdae93)
(br 96
(packet 8 8 11 0x1471b16c247531c807265aac8d621554966e2730f1464560f33a980e315b5cce3637ac89512a11a6132d542370f22c96529b12a12f4b3ed1b5993335cf127a98c6c8a884c6c8d94ed6bb24a2aa598a9e215f8acce36237150a6a9c9577590125629d1ae8d256aa1225a6a6131c09951a4592ca5366f2561bd764ac3fdac0ba9bb595e6e7888915598dae3646ca5a36611e20f1508f14ddae5626c4dcce36370de78850936578daeeb29f)
(packet 8 11 14 0x1bc5ccc4918935dd045993e499391f649ae6aa2cca0a25774d16212a6f598b1122b39294924eab2903746d660fe2d27f409e24cc35a5636374d854966579ac0fcfe9b0f126cfe4545788ad4d373316b99c6c6f59095358b94d8b1aa9330d699c6e528543c1c5a8758a847e2a17c9706f0799d4cde4f4a38b3868b10566aa75589fe2b39494556662b33300fcb275589fe725664a6f091348b15c8b1ac56658cb1d9d250c3aef59aac1ea66ba5849a2b371270d7d8b3142598a626353296534da1c37848d595aca69b43ccca592755ce225e666b0bf988434aa4e36a3)))
(br 132
(br 141
(packet 6 7 8 0x98d346b883c356a20f499aac455e63290998785be1ec15d96b102d709b37a62b511a438bb435825adaf3558cf40a39cd069e304c0dac26513599e8afd06621af6f2645be83332be1aed649a8e9315)
(packet 8 9 14 0x5048a8a99d4deb11422cc195193788ad1c6f33a6d634b0255e2256ae9f9588909f44a54435ef3516bbd83f9036b999471527a9883f8a76b6b8f7032ac5af3da589eca435e7a99d4cde3dc78dad3f4d21e2c44ce6b0d4fd5d362cc4ce2a9b0959a9332676b86a7c136f13e89eca5122853f4d5db04588c1094a33533aac53626c588c10b53398119d36b1a5ce4182b1a927fa98a9cc4d613533a6d632b43c1c8a826b6fb4ac67a09b58cf56a23ea30b186858c550eb59c8871155a84a6eb79aba4e5621e948abd043eac61a17697a9a6c2c61a9f0a9cde2a2f31d4c6ae262812e49e8b998a54215124dcdad7a6a4c2c49e2c6565044991544a8444b041267944832a8d82b19ca1e66cb))
(packet 6 8 9 0x98ccc51df61629b1339aaec4d89516399cd5773986b044c61b1b17617e6b11a9b13543536b117e2353610d3aa6d628799834a544c8754d8514cea158a1e5307)))))))))))
(br 100
(br 120
(br 124
(br 98
(br 101
(packet 6 7 9 0x4d61255d5b3dc425af5f95aac29b2b41e42256d788d1c2e29f7d89ed14a9c264a8dbfc3fdfa675119e890c1c5c93efda7897458889fe7d5145155f47928a92e66723)
(br 126
(packet 8 6 12 0x49492c5c3fe0e2b765908ff0ff83d5c21d3e5290a4e4cf498bccc20e8161883b0ca227d175e9371713ecf6232313d8894b51482cce2e838895151f2b2669092524341243337fc6c9c82d9f448d3f1744853d1cada8f239e84fa24a50a714a1f53ac3bba3e5622f2b21b3313999a757a1769586712e7b9e84fa243e87d90cf71a5923627cc327b253dac55e4f4ad89fa3cac3e933c887d2d633a7e8b390fa11b1ed5e594f87d55c950b13)
(br 131
(packet 8 6 12 0x2f49983fa54935ecc44cc55a6c948b911368596370911bb2cc4fe2950514abd99c3449c4264b2bab82347d92849d1e5757578559b57a44c25e56b911a11a1b5275795c26233d126618bd5590d28f2511b3515e928ab84cf4939251573d89a378d1e92721a4eaf66629c49a949599f090af9ebfc499fe9d3f855c9d1b054ccc55c267abd055c9e6a01ccd75784cae7b1136a3c4266a13b4792884a4b4b44cd22ad233b89ea5c91a4e86d044bccc6793343939939279ec257a4c5210b5c145cb3eb7272131b4984967aff08d89d1c51c9ebfe4a7f0b922656d3a7d9e94b2274d29f3da3c855e7b0f7162b99395798a121574d13aa39fc4989358cce4a156c31860f69d99ae45e41ccd6124f61fd5725ab836c4e227d24a25c15e49ab9e45ae4e933d89312711186a90feaf958abc4c8889c9f47bdaeaf2b55c267a85)
(packet 8 7 13 0x1310b5c9e670d28e10b579995f51c2368e10b5f0cfbcd1e7b5795c244ac4e84acb66346cf55f13057a13618684d6135ba58ff8984e843ac6672542c6c426364247d51e564242d74b5c69b47928a2bed130abab9131133e97907d4bb3e135795a46539e8b6d6d1b2932713791844aac8793c34a582bd12a528a48e9689db449e96516274da3c942e3457d82d74bb68a90aeafa2bee420854f855e0d5f5710ea398352c2368a3e88b4757c862627e504af90c4c2e27d579874591cf4f651ca39b445956a2a46f70c34492b5164b130a713e1054f57898a5c4c5855e61d164627f130fe9cc2410a932a6121f6275795cf51f11))))
(br 134
(packet 8 6 14 0x12545c4e8bd1f7654a89b58c6c51622838cf41e4e222c3899111273f55e516227b32c5794588a9e473d22e33c67858c96467d45d3a1498292b0712509b82cc413b5b8292b27839ec13b07828b921c82a6d9e8f49882c1c48d1f2527afd0a522e955d8a5a2ed74eb065a14a4eb0452c1c0de9712767a3d3ab922644dfa8d8cf2468bcc42562f0983a6d7a23a5150e4fc8d97331278991e08fa28a7d4c559dcf727608999572783996f7)
(br 126
(packet 8 6 11 0x4ac7fc84539ff2324615e7d4e8b142c4c185661175dc4c15ea789cf51a14f3352899a2e48636ff0b1428ff51d5f134483391d3fd96b10ff839570ce30d5ea789cf418644e8f4953865d5d63333ec9490a2e26aa75963625a45ca520a9d95aec2bc8511a42934d64ac52c76da24eaab1a388544d2114f83cd4126b142d5420b1796d266624688cd447a2225b2382a74222599113eac6460fa44646b189a167ab9)
(packet 8 7 12 0x10a8bc6c588ff5c95711091a6d1b04ea6c88a368543b3c4f62232c91aae0ef75c91b41c8bcc484cf52a22289855b2deeb9021667314e83de133d65a563abd226226bb0918994717995d5e3a9d9e88ea4ea3cad9e14ec312abb9991324f092275713a14a84a565b256085c8163097baac35d6224ad74fd1d2b2b1399e899c764b2365829d562458609d5ea56273d12d999332d2a9b3e4e177570b348cf53389c94276c25b442a766a19f4f1ee4ce2f49969274cc61ac3239eae41eeb90f7b6a265a4cc92933b2a2429e473d4a8cf5e8c319f251479289b91ccc9c893618cf9285c896667b14a2ca695c8ab09b8bae4fe854ecc60f05))))
(br 146
(br 130
(br 153
(br 97
(packet 7 6 11 0x10715a3167e2160f571522254a4fd07628534fa3f56cb441d262c51214e4d4888f4e87b5290a2715754d4a26c5dd5dfe29c53d8e23ece9b919fc3da462ae8909d44a9c1ad4e93a951e2c41ecdf572632d15247976a713a2c5523ba6e0e6908f568a51529d212406e2ad968a529c47ab5eac1)
(packet 8 7 13 0x2c41ed2b242cba6c9c1318fb1d3613aa9294f543c8c3d8959a51e1628b2569311ebb4a83d6d68b18247cad4e43447cac47a1c60a9c60b1c2eeca3d8bb7ac1d36cf1621f55a13a0fa359eccf63aa41f43ba74f6ad15a8fac5363d433d1e2554b572ca26deb075dbfc3ba26938b3a9ca3cacbb167a9815aa77ad9e465d99c89a4e7bbf889d7c52e47671ff27127958ff14d7ac4d7747478b4c9d132a6244b72b2561ea7b898f57faec3d8ee3165e56d8f99ea6304429627767a6eae23e93b0453456d564e7b23a1eb4d93d1c10ef5a3c8d969f))
(br 149
(packet 8 8 13 0x91cfc61de424dae839133f484a46ad5883d51e83d7c5b6be3d54fb5cfc2729f8f5839bed64e53f1eb07afd5d8615faba3e3b290f561847c8f0e1eaa714f236b8d716b14f5f6ba3a8f9f8a5c8c5267ec3186f583a4e07f498d742df454de4cf0a72c6128e87d20e9161d7ca687d83d4eaf3d246838fd2c293d5c90856bd489a24a5abd347ec8c6591e6be1416eaecf4f81f5ae8508941cfa27c931268b52ab4305aecb5887a94daba9415779abb3e3b47)
(br 145
(packet 8 7 12 0x94d4c54e3f0318647cf73f0f58392da79493d47adbcb2cb68e1ad1f2268ed1ca49477ea3e7eab27227c8ece68e131a9ce4988f5a3a5aab8392d12d8fd24b786bcb63f532028f91f6bcfc4065a4b5ea4b6624e63a1ea8745d1cf77b0ab5be721ff6f25b4f23ab7a5b47273693f841cfb3d475facb20241d9e25561a389923ea3af76127b696b9615a69e28f0712db68c2d1ec38d253699883ea644a9ae7b13e3d72e1ac9ea9ece15653cf5ae2632d574b0d968e8f07ace531a38b10f6f59ec1d2244dfa202c320eb12da9894f589ed8f4b)
(packet 8 8 13 0x7b12a9cdac1eaa7b58246d7273d8568d78edacb98ff6b9ee533f1ea0f5aba7c7ab3ec22c29d988ff09ba9cc69254e7f1f2524b60e262cb04c4decb6bd1c6096107fb0b06da31415a9b60cf6121af47167196d73f96d25b61abd4e629f1534d8a3a7d1e09b54a4612575657ab3e3e06f096d86629f8fd4c4f66a486ca4f4a6a7b65b58f50834a9667ba9b3cb0a6a585222f365638ad161b5d3643479388fad6d712129aaba3c9e2f4b0abd2cd653c60d2d4e0d7bdcfc60aae525af4baf96b4fdfe0953d5ff3904e9ac27522a727b5f61d2e52262ff161a5c5e3e20e4ace44ed2c166ab58b1c52672292ab9fbf483a964749f2925253e7b5d9492e23f6927d18aa91793e9529955d5e8f13))))
(br 142
(packet 8 8 12 0x9b282ad283230a92555615aaba0cfc9f911222ab91d1c4a822e95aba731b5991b0791fdaf039fca41f5fa42b3c9b8b1c8d9651c85528af05946a6cb489b2c9f5fa13ed70f23ba6c86881aac81b0e7e35e467b0857e903282a39f42063f8fa6cfeb32f24cc3ca67458680ca93249fd2aa556e0c5860229c48ec333252203693e848cabb4c050a6b54855b3cab9ae2af1b59c052a1619994ea91fe2c5661aeff91a555b3d15a28f3f27f578f826ed2a947e6628b0d214fd1612753386891a74a3a152aad58855bd4953fc27ef54ad1c3f6af175d94523f3f1fa07d1236147a55eab32ae9fa66244b122f294aa954f13)
(br 145
(br 137
(packet 6 7 9 0x639fb472be8fcb414f1f22f7baf8b114e8f4ae8f451ea51d8a8f9473dcfc5387ed1cf6314b3855bd67aa7046d14a97ad1c3f4f659c7729d571f478596be9130a7ed1e0f4b)
(br 88
(packet 7 6 11 0x52c83d2483c0c998ce21b3313386a459640c99c369e0f62971f56c0c4fd4b3d8a0d2c43ccd970db6b5c46d0a27b1b659494fc1533fa6e3e29f2965db499a068fa955a23e6598a2148b5689d2827d2cdc48da3f5d7ebfc86a3e8888fbf54b3397144426e3f0d3d87d21afd3fd9745)
(packet 8 7 12 0x8723c40cce33e0e9b0c783947506f6ab166b490d99b2c29f494e9314d60229dfa1967f3f47e8cb99c35076288d52441d4e41d66cf1522a4bf017a88f8a0db6024cc80d061ad71178691161d1432e0683831e070186cc4a3903094d151f1141d4e2b45694e6199c536ba5694d1551a7f2829abf602f53c9072030d0ee27ca7c6e0653d31197330cbb6c7e1ad723e0cf5995a7f8083fc04b2b3e0ef54ad2c2e2cb153a0867d4d4f48c6dfe0cb83bfc4cdfe2934d549f545568c31962bc59d3e36ff7e9451575d0a5d4e0e1f454c7ea66970759b3c1866b11a8f11b45889610af4791b59a34a58489ac9bb19f60ea72825b4fda5a6654cb48579fee34f8dc05eb3d)))
(br 139
(packet 7 7 11 0x51489a247fb3c52e5a2966b1263fcfeab42c1c5162690844e42ab838fb03f9f5570758ab49699e3fc9c81dd7655d5e831383bf4a69451ff1b2268dc1d0a10789d5c4a89352cfea528e44df74556861d24abd143160e52cff14bbcae345abac5fb291215694b21d663fe0e49d451fe98c6c49c4dd155f4babc0415b45484ce35e96176a599c98d5e271f)
(br 127
(br 137
(packet 7 7 11 0x96b044a867a389b0f69113d3e9523073d4892999a3e0ebb176a3bf40ea7b2ad8247c4f89b3bccc3d88f839042934d619f53a2cc639074d9d43d8216d6c7459074dca48faad62ad13329a2153f1b14a4f88f618893daeeae4fc47d3f3dab5ae13342d343d88547cfe8e1ecab0de2ad0a8f27a9f85dcfc55aaf21a3abe0ec5)
(packet 8 7 13 0x9b56c7c19ebb166cb8fc0c5052a28acb2caba294954694554d07282aec6dfa22c99a6c88933267074d9d40fefb1ed4a40d334584a99d3311f81a667703d9544fe07452c8774a9fd372923e17d1f1967f8daad5ab11454fe2203dcdd67094fc88a3f45568cf137071ea84d36665c40753fc1e9f410a9a695752415e593fab4fda9e5433ea62af295355b090b8a7459ac48a0cba78214f79babca48388567d4d8a910598b3b2cfeae2ce9e2a69a1713fc04bba9bd6373d11ba08a3d04fa266a546c161a2cf66e47e0641e6653d1f536367b29a8194d156a6d5e36cb6293f47d0323e52c6c20e7d3bccd5b21))
(packet 8 8 13 0x107043a9c42ac51b090b31668d9e90327b074abd49fa564de961134b899094854529ac544cab8f59fcac48657079e8838c590cf48189189cfc4255a48444e0ec513ef59ecad1faf8a694556ca4959451ea87618ab8fd2c2ba7f848afa293f257076291f2af2b7acf6a64b447e9655e573d15610d58890c1e976562c9c59696f5679274ac536969f8a9a2bec061cf4d75795823c7bb8957570ab57c86270721230e8a15f1f0a761aa69624ea513f7db5ca29121f68922cc641d56c358a42294a69625d01e6e3457da24107b7b0ca29f4b21de42ab2e2909855368a9f89ab49f8d7ab893e3430c619f6f28fd74618f253aa6962acbb13e18f3fa487d27d52a789bd68f11))))))
(br 58
(br 130
(br 97
(packet 8 6 10 0x7744c86c9c90a273f10a89226628f50ff3d18e99d251f2320214f237a8f52749696b99a2c5c65a405ea8f56b049093fa4895b5e522c4a714f239e83d857cf6273f077478a748c8c9692db092145e92a562bf455e7a091acab6c5968c54e49ec9e520779ca9c7aa4e4b69eab18e31e7226c93a9e9f5b91849a9c96a3c4869301242564f59ca7f291fa9692d0c5bda449fa5afd0abbc8b5e057954d5e273d9592727a2b51749d5c3b84eae50a2e50d34d24528a54d85cd24868a9628fcd2608a7a6eb72d0adca453a536b8982a4ce9b91bd66707)
(br 88
(packet 7 7 11 0x4eae49188fb16127b14757a6642c1c1f425e7b131334b9398999d8afd12a14ed780b043f89726e66136136b99cd244dc7c16e562ab274592b4b98e2e19c81a3e9b2920ce30a952e0fa590fd309dd367b7f8a7534c11723ec8c1dcfa0fb272231f849ec3f90a184fb0755ab43061247dfe3f48b10d43cce46cb)
(br 61
(packet 8 6 13 0x12128e67c9c639073f4d7230b9888ff27e4468ef591867c9d130c53fc8e9e8b009ed78f89094e4e47e063f6274755889aed1f13d8fd4dfe32c809eb1f2227e855bd4f33d03ecb52180d3e46991ee679819e92989856d153d055bd4ad60d5c155a2ab65209b67d2e7b118fc245c907548b94d883c9ed62b72726c9f89b32e9e87918ff12365aa483847c8ca4a1b074eae47a84da7572adb2886c9cabc7c47dfe6585ca745cb2d1f4dc8ea733)
(packet 8 6 13 0x29d9e499ac67982bb1564252e212ab6084caae46cb1ea45c962bc5786d4354ef5358ff24d9613991bd44e61b2755c1c0ff2d8399608f88cac7bc8c609974f4589cc1c7ab04446561faab91889aac67caed68f5391f44c65b16123f4c11fa6094c9ac1e2e04e5728fad8cba4c8c7e9974f242304a6888d2d9f6b938f54e49fd3e46a725b091072757232d524e471304fd53cceca47c53b0457bf4127869c54e14e21b494dc8e664cc99ce62f07172127333e8c584b2ea669))))
(br 136
(br 122
(packet 7 7 12 0x3394f2921248d4f1f11f3db3c11ea794845a9447a9d9e870cf4fe3e4fc8395d29a83d2e82ab33e5630415eaf8114d25d76ff8d8cf18b4104cd2e0e8d91a5048d7ea8aa791cf416ba2c9d56534a714e514faab056d5b395ecfe2b48f94b47a9e8b5d91bdc27b091ee524ae820539334d93d943f4fb41a38c2d05fe022a3e7a9cbf4538a599eca296abb394b28f45add064713)
(packet 8 8 14 0xa584a7af71092133d7b89b4f66ab90b148848d4f45468b2c8456e3e3c8a5121aa9f562ff2aa4e63e9ec4c29e7a22f1f8991f58d155afd12122f275169a52452bdd7a44d6122655513839ef1715b958a51ee7f22628ea5af4a943a460e227072ac89ab483099684ae82d72361574b8bbfc51e5612f2b11e4bab6aa1127b22f39175a3cae93137e891c4c91830aae260a9a6c6dfe7d2462ae26a2a9c6782255e917fbec959fe44c55d572b83854c6c23e37549ec25e3625d0ab167c267ac522e47c23d4f3d9193747c8fc5c29eb60f6b18fa7b230a791a2eafa285688f67dad1793858cf425d5aa28f79f88f53d041ed4b14b8fd6e83231398fc5e270d))
(br 139
(packet 8 6 13 0x202b93048494b17b0983b1419f075c84bbdd5a1137ba36ad1562a47f102abac93389852d852a15e55c4d0a44d5b0762cb414b62d865a12f33123a0a671b0b14dc1d5b0d0a7899778f92b1622ab073054ec315e60b5e022f446c7caac848fc4c554559234dd163eb156841d5e9115ea5156538ab29d0f4b2662674da4907126ad61c844e421e0f336195548c538a714f5583cce831312e55455bfe3e4046757ac58afd)
(br 145
(br 126
(packet 8 6 13 0x8f94f0d03dd3e0201fb14d6af07d80a6c4d49ac0e02040a44d6af11eab62d660e27a4f68b5b29f030ad80848c1c8762cb61ac323e4a44865b6162857a5c2bd8a055d2ee32d3ec1e7aff23e8691f09bb2a3ea79e92d14f410bd9c8af25e5b7912e55a3e50447b0c35a9d5f3d62c4c52852a6c47a9cf215629f599ac1c4699ea710743495c055623d4e87a5883acf0112261b144c8a5c1e8231586ab0918688d136c383836a648a43861a34f2a79e816f61a3e0e2bc52e82ab4383dd052ec503ecf696186819ca9e26f5)
(packet 8 7 13 0x2e51f099c9e0e3dc7f94183cf4a08a7c1e6b01969f481961658a7121a7c044b921a48909f67aff8d861c0c80af429d2290cf44b890979acd3c1567f244e24855b413e8489ac294d68f15ea3cac90aad872d83b14a587ba64f625b398984ce7aff27a4f667018d8a6a7b33054f1aa79e853cf64e18aa714e919c8136ad9cd947bd3667290d6244fa0c0aaeb6f7a088728e8f6188f07b548f756a5c297614f6deb3a6e672d83bd42c52713658a1e6649c8724e8bb094f202a78f5999f411b3d7a8f556a9e360af90b0c53b3ca79270d6af31af5538ab4b46295b2161cf421c774d98656ca5af4cb9385854f4b021cd638a9ec33d7acce0f0d))
(packet 8 7 12 0x8395b8da8a0fa5309757ab64241cab8af26707a0815a854bccea71b8493d44c17765898b0d953d8dccc80860a563f0904cd4190d2c4ce520afa5cf683138388f2b44ce9a5350707f57ab6827d8db165a2973912d24e46ca532267015344a91b299ec6c60ac2107b0ccc2e35760c7e8212e29a8d99c6c11f334d8c34cd8b0794c4dea062d067a264b105dbd5333d94c6c14b4927a4f58b4196c4c554a09f4a4a955a2b4186827d0f630d5e910c32be92a562c85faff)))))
(br 69
(br 101
(packet 7 9 12 0x12b1333dc7449e57111214acf518b27889051ae939ee3a9f15a4851d58882a747a95e4eff15a5348715a49c288f6875cc16662b428f1d5c93356c1452c27e8f3382bd48687b2b60a2a4569fdeb6123a7abf60221c13f055690527d52f501f4a6572550e24e4bc14874eae58a2e4ff1dc435473e9fe15e4e9f04dae5fa202ff12a4eae60a26d2786a1d6323)
(br 136
(br 71
(packet 8 6 10 0x1eb290cf7aa0a1eaa4b3def27067bde3afb055987477a893b0c5a64ecf4a449d3f478287a93f8eaac1af051ba7c9b84fcdaf50f560bf68ec39ecac7e9297a8c347413ecf3e8d6f59e927052b3deb5d12762b0e0a2aca4c9c9ec74bd8aba589f1ce7a9bbd5ef2315a4aca5c8c528f53eaad4e4ac95d1c61a757624e24e8955bd4569417ac8dee105938b3d06469f0575387b9b41b4faf54294784aac9f90d9394b2deab0a29b5eb29a3b0d8b13)
(br 61
(packet 7 7 9 0x297550f7a2d2430d5a818cf7dad7372d633c2b4aec30f71eacf9bdae972712d7b835d873d186f79f8adb145ae1af7938568b37a859a1d8b2918a2cc5353ec57ac9c58452ac55a295fa2d73d27a3f62c868f1303bd1e26ae90d089d6dea0fef559bdca48aba3913ad83b227470ef5b61b16ff23)
(packet 8 7 12 0x21b171217f917868cf7acdc5165293c0c3d6520a556c8458ca68e29c56e8b0d0faf593c4c4f6aa9c8fd4153d1098281274758c154b555694727f2913621ca77ecf5ea24c4fc89a434730a94cf62cac0c5295572189a4e57c55cf462889a4ec555d1e5644c227475c9139ebf49ec341e59e12755a275b7bbd4588f57e9471575b28f1789b164621b272524a66e86c5c314c722ea7948295fa2958b21053b156329a38f715a29a9f7ad1e4f1329a212b194835d8a67d7e7a35c89c8414eb118ef5a6c9e8f2bb594c32749a595f253171170f7b7b0e536b02cd8b3d908c518ac394d1e2652cf50f78b90520a61d6c4f96b7ad368f1393862bec45d8b4b28e7a91762dae6e3d4588a4a7a7d5689ed1c53987677ad2c226ad3f414561c4deef5addfe4667)))
(br 126
(packet 7 7 10 0x4ae0a13a7b2b494c0dff210c313e57d868fa485d97762b0e5a40c99cb5ff1312d9989fcceaa25689cb44fccfa3c0d72257031039ac8602266bb7ac745690d9990d6791d80825cf74f28e4151ec312f13628599ee0614e4cd0e23459956c511ea79ec3423cfa1574b28e870f6a7a5c27a9d8b137ac8c19e4f429331132534b19e4fcced68529921163a6ccc9c93f6b33853627330c5177139999e5b17)
(packet 8 6 13 0x1ea898f781903afb0c818fb3d6261631359d1c4cc8ea7b270f61ea81474fa1127d4fc4e8e4843fa3c8ea4e24eafd6e66899ed87051724f63a28f0347562ff0b5d36661276b8294b96c5c1ec225ee858285258705226c7969292927b8181eec34ce930518a0a762d04b7137ac8c2b44c646bd98f2d82829d9f2728f133fc8289567c8dea45d032943b901568ad81c1413e6d33e4e0ad47a7cbb899fe4153d036a3d0d4fb3c9995b0191bd69ac1))))
(br 47
(br 139
(packet 7 8 12 0x60bec27cb97b826af7868f79caf5824742f697354ac9b895abe0222553a4ca5fa4d5271ae26efd62ca6236b11f4d8fd23eab10a60901292fd948b98fa6e963f447d36c11ee3063ead2622b5ee9491d137318f94e5757149909414d4ffa592b29e316272d15a62bf6530715a295fa4c490a0f2d3f58a2cc12a9356c346b8858ebf6031b)
(br 97
(packet 8 7 12 0x56c742d6ada2a632941c8e91d2961ec8790b148e91db5bdc7d9fe7aca623370d7949018e91d1eabb15a06bdae7e937aca6232b2624b60a4fd2d88826eb7054841af5756c7496a0e296adcb60a4fc5de7f2188b141129f11f0762aee7a13d629ec2af4b62cb456c75ee0c198a74f510e2be0ec507a95e961dd2b0f5a595eb67bab653130c782905226414ff293df261374b0d79ea6e7b9ec14a559b58a8f8884058e7b13a5598e8f7e85889d62bf48089b558ad0c782c0410a8f7eb16b67bcb45583bd6d363dc7bc155a1ecab62c860f23)
(br 125
(packet 6 6 8 0x236d726e7bc742ef1f8892b11f37090c066efd13d88c6e3acf1218d8b323e1766790a7e2244465af63aff)
(br 160
(packet 8 7 12 0x11b534bd0ad588ad9e8fd46ebeab12b46d627b88dcf4f7a68f74393d0f6f75e8a5c7c4adeb3d2364b6264ae7a4851b2cf5b8fd7d571114b808af0cb4ba1c6293d52e02ab8391f1eb3d04fd6d7af78890127a4b483d6ca7aef3d55b16360fd4458a80aac40557070fd9a8977a84f5eb110ab43c1d8acbb3c8c7e8f55d9574f42ee22225392aea5c4556f58f93d0ad83bd60244c5d9663f54d4f98c65a3652ccb2e6b7a9b1b9ea1c8d93112f21ad92325b1329e206ae0d63fb2f0f1b9e855e7b1b2b7118faad8aff13d8d97a4ac40656fd2031b11f659592af3d8dd4d5641c7ec6c3f4909fac589865ac4fd8dd6c89a36bb0f59c88918acb306ae8dc7dfe6f)
(packet 7 7 9 0xab33c8d82369780b2d56236fd67c74a6a3a1075dcf6264e47acc43d66229b2196c045999eb8842b1498bd69a1ea978ecf636ff0874b9378d88710e977e9532c47ec055b838ab055b2d6204b16596ab80a1cfe08727d0b1b41d9f23)))))
(br 36
(br 179
(br 131
(packet 8 7 12 0x1373311333e9e1214db3e66484568af5d82acde8f62c4d870507abdc294ab61b162617a33dea62aae4f11080a664233e4e4a49492947aec4fd1ec589bfc3f68e4d52d0afa7c069618644d7abb056c3526505295e8cf96a6e671715e23d8610ef511762abe962027d10e1acff4b0ad7e88f1fdee4f45a67af512a3f66a254a59fdeb013ed04889119c901a58c596c5c5790e14736b151ec35582cbf50d2b4438f52b8b920b313d446cf4d82acfe2ac35a1e027d1fa58d0458ccd9723)
(br 101
(packet 6 7 9 0x4244c6af1f09b15b274fccc4f8f593862a7c4253efb8fc441217dacd8a0fb59b164e3144f8445f6c52bacc7e8ad82b063eff1017e8fd2c6822c45861a82a7e6723)
(br 71
(packet 7 6 10 0xc518b2949c558afa384dd5c63263417fc7c1fa9b24e9f30e0b3313e61896bf58a21a2adeaa70ab7ab16223d4fd25298b15ff13141022bd54e15ea7a0901314538a752bd5874b358fd3d4445ea0a77ec4d8a80b0c44c52e3e9ec45ea3d5017ed05563f53723)
(packet 8 7 11 0x20b173ec2f482aae2e9720a89c8c808a5c5d2315b135e896c4c4065b237a833ed7051412ae3e27e26ff21a96899c3499c057b17abb044ce42414ff8f84bcb496bfe2611f5dccc2cdf64a44dccd7b6b0b93fcb4d3e964ce27578b89eaac538a0aad2f5b91bf47ea0a3f6ca3f56248e7a47ccf14e22f574db061a2ac8fa9c4a48d53c4c2f673237a84ba9435a4415c7f1ee9fa58978983fa448fa7df68562c4444c82c5d661629b91847d239eaf461a4648d362bc67acc4f4faa726e96f588859c042129580cb42c45897a9f4a84aa6d5b0518647dfe19f1f88829d864dd2d3391bd58240c62c44629fe56e5b131f6679ff1f20a528a55891f2c55a15f4515e3297b3580853b3c971395d9f69f62c5c4f45288f9e55ab14dc8dfa67))))
(br 190
(br 139
(packet 7 7 9 0x47460c3446e3a9527214a53c4e67550ad7b89999f398ec1456ca42b5fa4844d9eebd9a847e6649ab60a4d498a3b1b0bd82c1d2b01256226f729a3644c4fa4427e5a94a9496895a4672457e945236a288fc4c4fabe72b30af15e979cd355a4d489ca4ab886d5c4bcb51a2b4a761cce0ec5)
(br 127
(packet 8 7 12 0x4cc12aa594bd53d23e416624167a20b331fa4cca4264baa9e7d8dcf5ea971134ce0a2373304a9134696533297ac1c4e5338293347c84cb6ca20f0598883ccc8fd2dea2369520f05222f59eb3c23b0511f99bf57247d29037a6c214deab4b92952c74288cb614df0556ac42671b5e82ecb3a9c6c12daba66374b7a91f20f3382c0449e8a2374f5353f1fb4594883c166223ea792747e9699c1446e66a7c4e5a0858da22fb14d98a227d23e0fa7f8d9111231bc2c267ac5)
(packet 8 7 13 0x2f4f50b184b142374f7a93d2369593dad93d9fa5d5a2631b52c749387753484a4ef762856cf499bde3a11f24e8fac55a23f110facb62c248f8f624f4dab9572732765cce0a196f727aabc7c13d7b9f57a14f1f11f428abcad1f3ecf5ea1074bae4a762c4447dfa47c3dc7bcf5014bcad96282952027acf6371d55d4c15a1af2d62c4dfa3d43fab58207d49ab490ccc5687d5d86d62c4e0e07ac4e662c5299fbf63a43420e8d94bd4b58ab4791315b3bc9cf62d73f20a44d1e1135da9d1b5783b1622c3109809fa0fd8d89383a9417a919e93d83c258a27b077a8838a55c8b9162a54d8fb334260a4cc82c7c4354a4352b1b8e84f572bd24e2f63e4a53d95bd4589f64ad4510a2f44b53f2b48d2ca5839d5e362c458dde573d84b1622cf)))
(br 139
(packet 7 7 11 0x4ac1482a3e474fd51447dfa83c16f24148fbf562b926252e3f0d1078291d20f355e853e52958b942d1459887296855ccd5fb0121a2964c6b3479692b584f746c53e97071ee8d91383cb50a2728fc4c5865a27e73051395154d5888fce626857eb144b91b5992625c95a4e3a25214ac595a0eabab88e8fda2bee3e4a4f723e51e0a7bb165aad)
(br 125
(packet 6 6 9 0x31433dfa2951b868bd252c312b0bd48cf612cf62c44406364e66e4e5ee4e527223376192b3dc0959ec6d7a136b988cdd9f1d0d78d858a445ea7e222b48da963aff)
(br 132
(packet 8 7 14 0x41c9b3d417a2f5233d8db1423e9333e7a2576d09727e6e57e272d00f6f759af53e236972ae5989383a15562367367cf58a17b2906767a1c5364e8fbdc3d94761c4c5791a2aea60cf95e066b3d7ac44559964e63e25433e7b119593d2029eaac26e7acf8dc74678c598865b1498a7a48bdc9eb3e961975722244498d5ea614533c459f4b8f8952068fab424622c513da3aee26129aba5cabbdc9e898d5e3e9f0b14f92d306234717260b3e570513633c2369756ac63a41c8d91b446a73d6293d0cbab8c524f1127a2c59619d3757a5c7e0aff)
(br 167
(packet 8 7 13 0x62c6c3d9271972b19632e57039081870735b1627050bda992b15b534c9622544ad1d76098c0d96f70d712aafa5e370104b93181b2dee07f7ac6e029955889bf58613d3ec6d9f1d10540e4224294aee262f455bd44baeccf0ab27abb33d2e203210bb7acf69a7d8dbfc3d8b910790821d729710e9b7ec04238973d986c53590d09755986c509b7e857a1c7ea7c08e978da0eab3e896a7abd2b298cd45e57a952964fca9c6eeaf51aea6a0f054cc04fe0958dc745147acf6d246c4f4f307172fdac9f59e3150d067c6e1a46dfb032567e8a5aae0e297292a73d8dbd54f23)
(packet 8 8 12 0xf524294825e7abb7abfc33dfa2f441c7fa5e7abb09393bdccf7ac4441d261272744cf705032daf47829318191b28f2b5d92b0aba3c4dee46c4990355cfc3d49ed4e367b80c747a824f0d38b1446bd62244427b1ba991fa5c3447e9612952c7e8afd06b8384c53d4cc1d56136790b647a1d1af59193d3d489a5624ecf868958f79a9a42aea67d235ea15e7b8ab899c58b11b5a9c948f54064641d2710798c8cab9ee2c4aabf68f135584768f135d891b0448e26fd21a629612ab297ac46960c596c451d111a5c9c4a431652ffa58fd139c2c768f13131a9a0220f5310798d1d5625aa3d847acc69723bc8444f72708ecc4d70320a1eb29a5888d34fd2722b5631da3c4ed6c3)))))))
(br 179
(br 25
(br 101
(packet 7 7 10 0x9cccd3f272ae26e671f0f59393249c3ee8b1f4fc448f8fd23e2255f453d623472522b6fb9084f9f75b9393104f9b697093ee3eff0316423fdfa9f3187ec044b89783b150e1213f50e6ba79214c8b0c344dc14098ce60a9d5c89b58a1e6723)
(br 131
(packet 7 6 10 0x25c4b9263fc23d872357b140f591a1d6611ec557d2c33cc382861c4dfe0953fd2c4b8c349cce2ebb090bfe9621b1110e479054cd2e4e4141fb477fd047ea643151ec38994722680d2e2eab0af918294fe8bc8d9e41457898c5d9f239482150e4859f0504150a2f4ff3117a1e47f5cbd59f230fe254ad868fd4287ea16922e4ad9684c6ab295ec5e669b)
(br 71
(packet 7 6 9 0xc30529ad87290791ee679b6232715e4444158233e23097fc7c2727eb3ca3a7cc382ccc4c5334f92925226e676b6194b4a4938c52ee52e8ef594b0e223f45d92d629f49687a8f5ab9b652c37fc4c20ac314e444a72bd873d1330637abf54e29c294db1113a53bf5874b3589f1869d1fa4cb3d3723)
(packet 8 7 13 0x3792f13037c4d1f44bfc4295e15e3789b3fd2d662ad334bc5c3fc8c898fb93889d6e462b7134cc1fd334dc8e7249c7ac4c4a626ff026cff4b4cd7b17b58b5c145063e27e26ff18612eab5694b13186a0b334dc5eaec123e49d478983f8d75b9195b13e1371f3f8ad14e6b1367f8bd2eae21b372529389bd1d298bd2c12ef79384bab47f854d34a5d1d86f594c4ed7111fe44e8e0c35392f5b9194745d239988fa26ff26607c37a7c2e576599fe9717ab8ff4cc51e231326a52e8e2bca2d2e5299c5ed6fd1f627a952b444891cf444c4fd2ec235e7b574a95b051478989f8f91f7f829d874b91bd58230c9ec8c2655e19eb931462dad0e2354f4b030dee9f0932ce423fcaf8fcf58afb888cf12353b0c33c9959867bd467a354f4b0cf3fe3e3fe260cab916689d3c4d57215e9f62a262ebb11319f1f889532536b8bbedfa67))))
(br 101
(packet 7 7 11 0x132ab1314e666131abc24abcce3e9f1272655649c84a4f1f4fc440fda5dac2be966394859b142bd8a639084fc2418b094f91e5793858505989fca082aec2c5416622ad834b222fb8fbfc2c6428389f7e87f11e4347ac453e631ea908f57e88898c8f23aae8209f82a75014c83d6c30d0f59cc166723)
(br 131
(packet 8 7 11 0x44c7f95e22257a3d86c50cf1fd660c58b98d5f4b0cf266c382812d9fa3d87137f8971fe579354b4ff4b1865e8c349cce2ebb24620b131ea23d87239486f1591eb5b2bc8c5e8416a7313fc5e662964c62f232520feb99182e60a7f04f8b9bc57a99633367a6c444ae48c37d4c9087f91ac499a7896c4d2725a9383d5768f89bfc25ca59fdea49c3d4ff4b28e4b6b6473ec8e821bc3684b5fac589a3d8651c51ef628f7b96c8c9a913a3d2e2eab)
(br 71
(packet 7 6 10 0x18ac335ca45ae23271fe14efd13e53927a0c45571f093a7cc382ccc26299d1d3e2732909bb5ccd861295392da0aac9382acdac53d652c38892d1766b94da3ca42edeb1f7fc4c7a87acf61a3d60a31448bd4a58cf4dc16720911f67af50c39ec14272c35058b137e89ebd4a596555a9c4d886a94c5296f555d042b4f59482b9b46b62b0e2323)
(br 51
(packet 7 7 11 0x9b11391bd44a5370527a80827d369596913266a6c8dea112690a55d845eaf33044cc6a71f4da7c52894a6d5ac382b042e5ee26e7a11f4dae447d36ad828b3246a7091b0d4f4b11348e5248c938fa6dea3ec2255e49844df6b31f65d4fa158b1111f6789b9187fc7d231ae4d93304da265b1f82c5ea6176ff2664ce2644eaf17a08ad18a45e52a51372361844aec89acc44a6c203177d9332471f4d9e53efd)
(packet 8 7 11 0xfb2669723f232269392d9182ee67170f589b0c3d41fdeb054dc8e720f78993313e999fe2ebd24ef5b5826e0acf23e27e26ff11f4f92e13e9b99826e1a9f1fea784b4d9fe9717abb044ce42414ff8f861cb496bfe261415dccc998589867f2026288558a7e975713e44c9cabd636b8b83fcd6ab0f5538ab4bd6e46fd0b3488cf18a1f56257429f62c42bb3c4354a46a9cd608ba9d8629d4b4b13e2bd4a26d9efb4193547ca2a1b370b17fa3e23e9b0fba38a4b16536b8bd2cadc8cff11))))))
(br 139
(packet 8 7 14 0x1fa4043f69329a5acc9986ba7ca795894d2c3f84ec4e93334db0495853ae411f46ae6969b7e856ca43588512a7f4dd2d662ec86a0a5553a94884af6029b60d5c3de5647c7b8fd8fcaec623f639984cec2fd17226e66435824ad2929b337ed244d69694c46d610530536bb23e305764a533b5c4c3f51f5987760d2c82a523f413ef7569137ed140f7569f53e61c16f28fcaeae5329e314315fa89998c508d53bf462a9e1faa72bd12bba591d29e2e696fd7d99ca590a2cc96af42f6030d4a8fd0d77ed2d8b1b13182884d2e6a44cfd18a316274f948498c396b1430d26ad20a41692a71134292d4352a293310429deaec382a6e6707)
(br 127
(packet 8 8 13 0x2531d24307090836a3cfb9fc4496a43079e8fb176b78ad3d6aec304db0e0f4f94c4c7a884d6ccfa591d7dc9c10a7f569fa10b3d1319ed343d67a67c7480896ad33d62d04fa042da58b3d8492924f1d7dc6cad91b14a3d6b7579495b2267aa96adaacfa52c5e84bd4d8b3d2ae26e230584893c75f71f136a6855e0a7ac4d822ae6710a27cad33d545693644d1e44daec37e890a5c4bb143d41de0ab10eec54b9ec4b89590aec25d764b6429b838568ad96c7452bf44b62603eaf6a7099eb148ea522f45d8faa99ebd63733)
(br 103
(packet 7 7 10 0xfd257070c59880a95ea1e7ac584c6c4ce1a14f1f7e94f12758aa73383c149984dae5058f92710a9b10d52a56371d109939274266a3ecf511f62c2484c9eca274f58e895bd4a589d1eb5d95a9c4ae3afb09ecadea4aca2d6c3d8549ed1f4b62c26ef11)
(packet 8 9 12 0x14e0facb316132709765c7c4143fbd53253884a3eb120e2af098dcf48f8f541e4ef72b83d8a7a4c9c95a373d43c440934bcad1f6589707f21b574bcf6360857ba647a897959f455e7b1b2bc74406364a9ee162cb05b4a87f55e7b1b5586bcac1667b7bc9c5153528a516ef3d59c7e220fd8faeca78fd8f93955e667b2ae938d70b15698b098f95729a14daa9ecfb2799b2e0a9f24e09d1eb4d60cf4306af29899270fe1f54e1dc7f4d9762ec7f29d5c29cbb89a3e5653c27abca9eaeadcae0e1794dd5c486273f49c838fd828abbd42ec1b4fa9a9feaf059e907084c155a2a5eb5794cae22226fd02255b29898ab93b042b6422b65627b2725242cce2707035e66a57ec74306524a5079f844c36a3d8aab93882cfc29305112f5aba7f2924241d219f81b4ff053d6af3d95c46d6c3)))))))))))
(br 122
(br 123
(br 145
(br 131
(packet 7 6 11 0x10f9ca96a714e4e49ca9c4bcdeb629c5bd4e8fa59ac4cd2e26553a59ec143538e847ab44e55a69608adce54b7e87f28ea58571fece23a8587de56a0fd9cd4c0ee43dbe5a1cc5bd8aa708543a6e1fa87b79f6735b05bcea452de50953b3a05fa5ad2e821cc214ea284e618a50a16727725a3f6721fb5b39a1d86ab)
(br 126
(packet 7 7 10 0x56c14e87add144f94f2b08b9c86189721e835bb7862d1c466b2a730c5991362d068aab08cd168e5356121f45ad99c598ad0ee9728ab3ad88b2833518643d4c8988b14285619dd5610eab15a21c14285a39dd56c3c99ec898a722c899190999ec4454d3341599ee960732d6a645a7e560b595c3c4e68e4d4b52c341a5c4d568f)
(packet 8 7 13 0x7d10fb7875a2aaca599c9b8569f68aa58992b5567b14e132b33d86916e5626243c14a2c4c2575343c3d568f18a22cce2a4f651482a8a99d85024cc458ab3db0c43cf6a95083ea4428275a2c4c5867a29c8f998a2d7447ccceb050a9a3e5614e871127b10e8f2264d55c3d833914115da28859cae6b6117450aecc539a688717b39a0ac22f430cf35da2d6d5614e51d874b1394a696043e7285adae6fe8b338bd16650d7460856d0b0f9c8c32267da2aac52d56152ab9c83f9aebb933d9132a62d68a08b93843a2ad49c90f3c8a4ce68f5dc5aac2ad82149b4d4d3917b45a087b17b9e8ab5087da287b2ad526dae88b2ceab5ad2d1f11)))
(br 136
(packet 7 7 11 0x15d871f2624c43dd6cee4c51e0b5659dc3d87d65a1c9884f4389118b219f42cc66b52ba3ea63044dcdb0908322c2ad761b47d45a3ecab567c9cb9893d145169a8bb59572534b18ea2859a83398ea520f75b2125aab4a49694fd364f47559292534b2732709fa2ad40ce7ba589ad1c9ad2e4f096793f053d5e534b09a8a7b3a1b4d94dac2b68a0f7398e9672b41dd5aa194d1d8713)
(packet 8 7 13 0x42c4c1eece50c2499933968ab0ab51e26b309280ab4a3855c4e9e436a6a184c1c2b666fd2320f76b9392719f2b0b33da4f61408c313e61829d87679cccc27e6627ca290d999ec54aae9b2715626a7515aab618bb11eab14b638ad55b0e9b1f19e425474f91920243aac21c8614e435d85f1768485f9cc3cb69fa9cad824cd0f16a95a1e153572d44c89384843d356b27a9aad961873313995c3e0f0525221f4d998b50a9cc4932b55855cac4c5873f28215b4967c9c9f812925ebeaba0d3e262fb4951e572d838aba149fdac33d221435355c1ccb15651d1630c94a154217655a4430d763170f2829155d1e0f13042a84f665cce724fc2ae5b412d6284cf27ca094962aae8f39142a0a0e5345051f3f2829f28255e0eaba3cac22d3e12945a94286527b6188b67ccdfb1d)))
(br 130
(br 132
(br 121
(packet 6 6 9 0x18a928c7496670f1472bb6567a8a22caba9d867ccac18e8b53976262ab62833e56c70daabb292951c9888f5d99f4b2cf333d898cf44c6665867b4d27a6394b16abbb0d1df327)
(packet 8 9 12 0xf914f5718acb958498eb29938a7131a5c9c494de7b8f92518a0a760a633d47cac5382d9275db0493939b38a707b93aee4b3147ccd3f53166608c10ea6d0ad88b14d21dc88b14f626c55888cad1e7910223cc2ad07b55927061c5c4c2f5833347aec4ac98aae22c54f854d1e95c944c51f1149d1c4f63e4cc99cb6624a4a99294f54b2b052d5e5614ea51eea71f888878a5254139a9986565da3e660754ad3423e66ad8fa9d82c316a0bb3e90b279883ea9c4f5f24117b334886d14f4ae4e899290f727b0a055a0ab96a144fa944086d27d4aa70a9cac414793913f2d4089b136c723cc20e67b0369a5563da3ceaad6087b06d156913dc9c1227b24b6fa38438ce47d2e7ba585ece49c93f3593c4c4e58e4fcae22cf))
(br 150
(br 128
(packet 8 6 11 0xc323c4ad1f330d731d8699c7c4a8c3b193330d5b2304aaec61b1c5a9534cd3e1dd868f8fd5c55ea62af539984fd1e1e43c13e8531d3d3309fa79325ad8646cb0a92bebb61a662ad470a963b0e3a264a7835ddd52c31f22a587331566184d957471574b47ad647071333d8d76182ae9e0ea99bb9ec9ea9ef991bcc93839c8d662c29388f39a555a1234cd2b4d26653c60aac8f91a7c9198ef90ad998b31273daad3353428a5a3c41d2abb24648d5648d4747a7ca389b2ae46f95a824ea6c712a266ff3eaeca992a568ff57c1eeae4c64f533ea3d5325)
(packet 8 8 12 0x4cc4ce92f91497cc1c4f8f92a6a389f54d4767895b3df32548dc45e56a24e91a0449e9e91628bb0b32ee4a9124661ad67a19e0ea799ed234f94d845749a49430d1f3d4a90d16154d1f2511e27d2ab56781873347c3c4cea70d15686b3df2c129a1277f8ffaf8f9a3ad447e962569aa3b057631c92a549290a27d2ac120e1569f3052ab567855966999075ab3c1dc95c1d8641c86d5e66bb9e92524a49556913046091eb515f51c26d1f338794b54c7fcce4abb24a17640a5455ad5831f44933123838f312e52e0e79a969e4348694d839a666a911e4c88ed1d564e447847aa4fb1d65ad58b31))
(br 129
(packet 7 8 11 0x2055739048c656af30a798893a0e72c11e63fc0d6a736b3d8212361a28c50a9b2bcc878cf5eb066226258627271675e8ad18ec167c64459e6584a9cc58b2319e458b0b15971d9cd1c12361a283dcfc5398f3560a631f1e61862063b6111d92a467329)
(br 135
(packet 8 7 12 0x2467b0c748cf629d667d92c04256c79f82472b47d4e7b1109f89b0799eaae47258092323e48e9231e4b3f0ab91848e568fa9cf622b512b8097127b2707d5395331798adc7c558a94f54f2388d14b7a221530d0da55e8b3d27b111234f88754cc54e4f447ccc5167b2b09ed4d1f1126655a1b315d842c9492dd453a666192b56d142b552c717627aa2a3ea617b3112542da646ab80b04868a91527d20eb598861ab493c358220e79a444da8ac120e599072a66f156f3489f41f5566092b479e6b59e95f3cd531e649cc34358257c30ed70d98ccc54e4a47702888123275ea3d8251663475d89ecac1f67b232b686cc44f69311087798ab446a63ce1aa927a2ee0e79a458b39)
(br 96
(packet 8 7 12 0x55ad42d69a19e235d11f79863bcc763cc47a469f24631de733459531f33d55a9c2ae4a21aa71e76f48823c7719e334709147a6447aa6558ab79a9cda0f647d4cf315398bfe66bb27a15a8507b56b1c63c36722ec4c6caff15a14f1f13f1917b3144d145d89cd74ad7fe6cce11e1133386a9c4faec23d6a4c4488da1a4a68f53aaedecf26629655eca7314f530895ac468a18eb31668713e959a9350695388fb5841c46fb45568990895a8b5266eb311333512a52d61ba844ad6bb255e85a8b5b0c8e7b01)
(br 90
(packet 8 8 11 0x2574788d344ae3b3d22212a8f6787119e38d4d124449f80a7a2a7072a6cb86cc40afa3ac2918c8678184fa8f7c9338ec96024fc458b2bce7f4d88d748084887d80be5e61271f1260f353b3c9134a244fc06234521a41e6241cf39e87cd844aea66f081a69f2f3629332622ae2747262ff1f2f35d9110d23ebcc0fb57b2856a268a41ea72b0a9a228f4faec21a4a9c424c9f62a055a1226f07a428711f2409f4b6474782fa3c95aa6499bc7383aad9f39)
(packet 7 6 11 0x49492c647982967b63cfc2f47d47be64b010bb29e7f111768085ea533113f56c05e613e7989356a9e222f42ed569505c4e27d7ca9c27d4f1148d148e8c712583aac55ae492a66ad678aec4576314a7053ca4abb16d71113d3e93d5d8999335ed4d0d62cc5522cc2ae8e54c58627475d8b329c474faab67a3c868cfaec4454d3d929232575399c1c999f215747263335e9239ebcd2339)))))))
(br 137
(br 103
(br 136
(packet 7 7 10 0x53ce427e4a13e18c6d47aad4ec110e868ab7c8ab03ebe68e8f4fad456c2ad1f4b5ad4e4fc51ca60cea727ecf395abf42ac33aec94dbe8e4ae725349a935a68b0d36d3479381b51e0cf351230707d4897122a3caf650ae4b8a2ae4ce139a38a1b2d14fa7b2561223bc1d5626c3ed94a2883aacfb3d47be69709)
(packet 8 7 13 0x16a9523a94c3413394a14b5b0a041373342a842ac4e63ead42855ab491a3a8f5a8a3ca42534f2d74b51e724a61285509291fe94da43b94e4d45ed25676128e18f474a61296a3d232514728f2925291c9e7229e9129ab512299ca65a2e49993d1574b93d34c0cd45d93d488a14cc17b7122a44f617b612c26d0d64db1c1ee5a33a451b2984c1c9696109192dc4a7d3672052c8aab478b93386b0abb2d856a0aba3a969192ce6464cd39147998bd29e1c68f259cd863afd25a4b44ce9b393d92725a92ce6465140c2a15e8c710aab3ec949e88f14f3da384799c3d9567d053a56d33da6c9df2c1))
(br 98
(packet 8 7 11 0x1ed1656d0afd27241d53290997f823e7323b8a44099b0e0f2d9491b848f95dc3d9f34712d20ea91165c50afd61c8e72a128e10b2991884a5a8521243e3a4e52d918bbbeae48492396ca49ea66ff838a394b86c8c91883d2cabcce5aff7ed045a8b57f8a69525256aab10a48a8a2ad5b5ac8e4e30ca38c38fce4ab949506964fd8627ea5a3e8f2b097a28f651cb7cfc5ece44b8fa186abb7d2d1f237e85da9c55e57070da0f63ed94929715795894dde96c3156b7a8a272c394d1e1311)
(br 93
(packet 8 8 12 0xf91f23e64e790b59292788d144d6224748fa13119e91d948a0bf41ec1430f4a9dc5061e8f83ce45e43ed5e9226a798482853f4d93c468eab12d3f682062d1f0f83ce4a0949b0bf68e29c3d91d47c1c83860cf64b097c94b08da28f95ad1c55e3e1dca6a3ca4aae8efd88b0c1ec9f1828f7e85365b4b0c156e933304286d1f9ad4213350d353e7b04954b710899ca67497ed1cce20c999334e5fa4a533969ec9294b4a6364a65a51c9492d619293dd5e668f8384b637291fa20f4b4a51f96d0441e524a70614b9cd342869a7512da0a644b6af293dccd2eff)
(packet 8 8 11 0x12d29a2535b2661dcc761d3697390bdce46099eae52c9c8b8d2e9b5796d044968225c7ed1e73230ad9f5562ae364e4ab7ec440a2dae9a8b4786083ed94f98489ac7d1d7ea5c5269a21251278fd11e43e0f398ed1d560a599bf4055a3e7b09838a2cac53672535533360be455e564a69652c94dbc1b6524ad8e6111aa9a394b4f452e3e617ec45861568f41c2ae732913928b25478ab83847ce63f0f01034b55a3e722970d10da5d05390a5a3e2229611e671227db7dc672459ebf646a7))))
(br 158
(br 60
(br 132
(packet 8 6 12 0x41c57d3754e0e26698d364e41e4af902bd342d69ac333e3e33cab87dafaacaacdc52c54d5d872917614ef947861956a783d4e561765e54f0f1ae15d4eab8dc44ab935b5880cde4a87852d5ec50af479355caec468f926a8d5da9c534f94a55e53b5c4989723d76252bb53a5426e24c9f41ae85ae82930f93e8d66aab938446be3e6ae5064eab5148882aed74162893ad6033728e40696abca6564d49a90e21b4d4d54ea517626c86a9efa26c86a9cea9726a2e447abe9a2aec5c48578bb29d3529bb9ee36f3)
(br 126
(packet 8 6 11 0x2d2af46c0487d04a0bfc2d55915618a738795d2df33161b7d2e1aa7a0832d0f6f26b4b0b3ae821d669b1661674142aaedf0f07d039ad6de812ee54d675dacc6e032324648c91c6eee4d64a6192316635c59c8d1b1b8094ba0ca461828f5dbdc8d9e2eea9c6caecac0eb5316b61aec8e025dc1347d08de44f94b11e61bc867ddc55d4ebab530e3e0c3a5c7c2e4a2d2cb78c3a5aaeba1e74b141a5845d2d1e7d86c8c5e51b2b2d60c69724675bbc6d4f11)
(br 135
(packet 8 7 11 0x2ed82af93927307a9cac0ab53d4c8dcc6731d26eaf85d9779caba8fa9887087c3a9c6b8b7de55d53aae371124a0ab5ad7622514bdaae722366187d0fab5028a14aea955cc58a23686a6c20f5310f1b9ca640b753958878d93910e4f55a3c23ea64590d4d87d49d5621c2da7e36c15383ac44a98ab8d8ab153a0c4413261acc6cbab5149a687c885b4dbd5653636c180c8c48df223f5d888919232371faec456a156bb0fa86986435f2a76088fb0486a364351b53cc446ef246d23aec4672f3)
(packet 7 8 11 0x10117616b61918a729b2360c349192b256ab8e859de6951e652e46aba08cf48c91d0582475232d491d3673070d71aeabaae2244488ddca6a0216a4fca4a9e8b6b88a35e62ac4ce730713924e5711a878387588a9c0eb5929b696095d4743985d0ba73aed656b01918889292227d54d145ad7741c1f57b5524b695dce42ed5d0aeacd8a5dd4e622ee22575234755380ad5ff1b))))
(br 74
(packet 8 6 12 0x2ed0117629c539f32360c3423de60e6ab91833d76f960855b3c79da465ab7239cc1c1febb246c11822ed5623f415abce1a4a4a0848aadf24cdff2516a3f99f2383cb4798f3538b54767248e0e4a42fcc42f92d488999485f4b662bb7f8608a5a3c43cfd6b230b517198cb5fe35c99aa4c108a2ac42952872fad6475380c6c2ac8dcc67254c548a72ed82c311e08f95b06a7337c819d36c12361fc267022d4c13fa14a9a9c045061a08fa9c064a8384e51eab20eb52a48aa7918ab0ee9b107478ab3baec247397c9415a886be582a779c3c61847d4e5610761ccc1868fa9cad7649c83083cce1e8d887ce64ebb20e2ae4ea707caad0a11e8d5aa4de709)
(br 53
(br 141
(packet 8 7 11 0xd755d1d06d4c884af5221b44b8da915390917636c456a4fd4f29eab18a406ca2134bc1cdc4b84bb5d5647d375715621d114c897252ab84ddcf612275176a509ba6ad44890992a9d1af30ab2f8156b52fc1e621ae2a50e5f8893329e4dca7dddfa26c496d2ab5494f5a91446821cabb4aa4fa136870a947aad6a5f80854d3c9f8549d6ee4553c8c24421d8aa998825daea98084a65a4b44a52ebb48971097a5c45fa754c9011224b5537d9984a576910abaccd754c064aff)
(br 132
(packet 7 7 10 0x49421ab5aae5292bcc79ccc96829d1f4d29ac303d9f536cf88c7c1cc53aac29467a16fa8f4064a54c2aea62d4aba46fb4b19e26cb5aa7632ae2d57a18df37d559f4948afaa62d6fac555aa4a98b5d566e5eebeae867cdc62c1c2ac9e8fb1a4e232b)
(packet 8 7 12 0x246133b3c8d9628291133b0982a50d791ad5e70d0b1dc541156f9266ff928a5acc50492acc4c88aab428999b5522824511e46d856b0108d478c39485adc6620e2cb0ea85a0b1647070ff1fe559615394110ac394941283611414cca4b3ccc2056a26cb3a98a0aa64555d2e02161628cf18ac3c38a799a067323838ff23e47e972914e0c2a50c2816184ba2421c9730a94b0a44b78bbbce96a7a0c8e1a15f5d8afc343db3cff14ec3a5c7c5dd4e30e962aea63cd0104bdae72939bcac23e7e314a588d54d6a14e61ece8f61916e21873f09714b6f628c32cef32ce7d53d2e1a1eccf147a982656a8f9fc044fcea43682265860c2a52648aa7aec8e22fd)))
(br 73
(packet 7 6 10 0x87861bf67e2a70f116c39ca3711053a44da15e993e82372b889b56a29c4c9f45788b55a1456e1e938559b60eb5a0bcc41c4dbcccb9995344454e0f0f0abbb933a995b428b90daa52b6857999628b472664461f5347c2656f9)
(br 47
(packet 7 6 12 0x49566853042ce3626e1ea915612eab6084326d6a890852cd362ad2e7f24e8889b9275aaade6038ad55614183cb44b956fda594c12eab83d6c55a224596acb918a9042a7c15d1ea913f54bfe62086ce6de9f05747aa622b58db149289f1169b9192341e5a27e4ecf)
(br 190
(packet 7 7 9 0x10143486a36ff0a78791b435e61e727bab04252ff8d854c9fa6f6b5ac6e23450adc3d8a2a4cf7c9330a98dd4dfe2451b94cb48382ad0b0712b478ab83a9c29d8210a9b83b3df216a29d532b0a953c6e222d42e536cf0ab42857c3522c508b1a91b1167d2791b4ace626b1b1828b296ab93a9de709)
(packet 8 9 14 0x30459aa44295e54ccc496462acb3166c12d636849fc1225acb465ccd1b8385abcc1c65a5ab2e1a29493be6122568dc2622c512583907938a5c9c4da4f2b84b3c5591e49d661832786895b046084893960aad1e4e426d830d83c8c48ef6182abadbce1e3048d14f92a1a87c8e3643d1b24643d1b608c27d1238daa62226c2cd2260c945a92360c351167923247270eaf33f448c48eb6ab79c3c9487ea9ec31b28a23e562d7458d91b26f2b7ec458a43c88b2c223238782669bbf89badc8c3054e30552758db5c4b50f91856e470f8dace0349)))))))
(br 165
(br 67
(br 128
(packet 8 7 13 0x246f318f1126253d8f1b1277983ed76221e72529e37452323cc92c1e4624a3e5e75d0f992c1c29de62ad7a0ae8f33c47a9ebb119392513779d149892392af4989fe9186b2a69b7cd7636b526e2d646246f31e6f914e2ac22556b32caa9a9cdb110ab7c89ac8e0e31c4cad622bd93891c9492d144c56a48e4abd22249c36c44d2246a71239f9fea75d8db047f8ff65831ef34754e4a0856394793aaca6a9ea92d5e6283610b555be4558b915f499984dbe4aa89b47a356b2383894d3c4c6a67994d91c94a492313192be6a6b58dcb45e84599733282b511b3688d46e9a790a0cccfa28b3514e7f4696b7d79c2429a112a125e571914e156538d6531b798a4a9d37097af98b0a160b1e8e9fcae2216b071662ccfe45a840b5b7c1c5a8923d3faac5589fae42bca5169727e586825064a24b85948b7d6455973799a9e646fd)
(packet 8 7 13 0x141b78d70720e11e8d08d9ad961248e1af3047a35522374d14af3849fb29141132bd7e80c6cb40d042ae825f9683eaba51e5af38484c5fe65c9c839750b5a0848d05e62459761968c31e4969073ceb620f593cd05fb23868b526ea6bccff2724e6c25745ac3663230a129dfa3f613298d92351c29d2251d6b450a9539275ac6c5e8c311af317b29bec244a63630e4695bf622c516a1ed823065a0a7358a39a656f38181169b9bbfd237e826d1f25048af64b291724ac1f5172753bce12246fd06d59894a8ab33d8c114f4514eb53ec9e2248c35a9c42840c8dfa4944b6cf233fa6e0ecf))
(br 60
(br 128
(packet 8 7 12 0x23428325b4c8d1f141223455a8f326ac125222c55a9ca09b446ad6234556823e6a548bb0eaa9369310e68f08b23cfa23c1b54f412eaad6b11aec9ca68998898e29e6da29252fa48e4a1fca788d747f82ba9e2248e4b4d60898bfc4c622ab125798f3a2a34798f311eabaebe56b1b08b152a09419a8a95044946b3546df48d84c6832736d7483a374d79c2454d36035d4e8d94c6de629d3747c5389729eee2d4a3d055629c56b1d872b8893f15741186a0c94c6aea29c186a7a6925acc7f0b2916fac92511ab9141b7aa6abbccd646fd)
(packet 8 7 13 0x1092123e4849ee4f110ff9394d12e29de6fd053956a6c368307918988a79abcc9ca632329aff8db14a094d98a4a0aed85e727848b0898a268a7f824a7daea9d572721229c8f1f33193b3e23470a6cc43fe82fd9194d0a6aa4f67e94f2386927131928b99389ac9d8af384ccc818a0ce4575122bb538dcc5fe575252a6929d47e849c55a9ea75d98a8229b091ff0d9cde454d6aa0927495415e9410fd528fd098d4cae7ea3c98c6d567daea26231f03cd4f1b819278882354f1121a24abd436c247e83039c8a72ae8fb0c4366226aa6c9d7624e6d256c31162a52e12a6752a354ef31e688b3e12424678d779a9c4259f53212c30a71ff7d86d04678c353c45fb29))
(packet 8 9 13 0x15b5589b608b58dbfc24e8f2d5560c156c242355286895b0e132979a9c6185ad845cccd2946c99a4f0779899c1c94a62839fc8c898a83273ea5dfebb16a5747c95b3ed35820f6f315da6b065a3cc3da443db044e5317fc7e060bf3124651c47c8e7230498cb5f32583b3c46cf615b2399907107559e641e6a7b047e9a7b99e04622cc4c8c792aac4c8b93d9fc5364acf2484b5570746c8dbfc478ab4b60e2ae37230f9a288d92867c6506f35a846e9aab01ee5a992d636ff05ac6eba46d072667596c8c2c325968948619ce9b2d1f3278c85392e8d1455a69a698dbcd5226e63b0d1b1861667ba987b8dc8c93a9a5740994dd76a71b98867d3447b0c1d63e99d4e5aff1258d858e8b1914d8cd4e5af9608aea5cc311ba6a342b4359ed2e8324e10b0725a2631ba6a5c922b4398959045694d1ea7369a61301)))
(br 74
(br 179
(packet 8 6 12 0x7b23f2541c32e5205db04f6cf8c8bdb1c1ed36678fbfc4b60e07ba9b3d0f25a21d864b59f077ccccb5a4a4066e25ca701bc97414baac4ca6e3e40424e8292cce1211aa71365d93192ccc5d89b0bb9992d4f1f8783e6670f404a7c244255b2915a2ee3e2ba87999074645dc260341060c645dca6d74d93bcc26c87a7cce4b84a5e703141869398fc3d4e20eab20f2d1570367925043d5725aead449eb6c123e08787aae4a11eab0d6a983cb60323)
(packet 8 8 15 0x434a126e2ee1ec1019cc31767b3ba85522ed83390495874d1767799c2420f338491947cbb60d049c856ce5196083060f3967c8c879099588dc3c2e54243d2d47aee6667be440c86ab4cb3e443e722e682f35a89ba368fc0c1de3f0f19e1031f8191f87c8d8289123142176a196c1c8ea5a0ee1b4f6c306d1ed86f350a6303548ad142bb176c384ca48182aea71d26e8193f27f53aec8e36123a0c0de646c4de323e636f30b581898d4e372360860cac4ce0f250496d269a6c6e1301))
(packet 8 8 12 0x95809950d4d36599fe0f09206fd0a94793941e1e0a7878306670992a3c84b2c54e664061f07958b542501139838bd80d4e36f92321729b878a7be636948a52e414781c6656b5679090a2cae071946c07daecad338ca36b58093f27e2034d3483fd3c9cabcf62034d7cc6d8af305c9535be0e9b878fd1079ca629b2bb498d88f3f65241c51d0795c0c13f194581fe730746536fd6782a5e62d63628b417ec34968999e44b6df410c20cbb09e503397ec1d8a1031e64a0a9974f3310f3258dd74ae8ab87898d7498d2636c11375a9416591b20e9b308559f52e25c8d0b54debb2512e9f9372acfb353cbf60323)))))))
(br 126
(br 137
(br 139
(br 131
(packet 7 7 10 0x13a1629b7f9f456d542e419d9eb3a58a5dc4b0d065a156bb25697aba144aeaeaf17629d5616fb5a6c428779caac7f8559df160d783a4aeeae16f4d956bd1565d94f57a5d1c53841b0d7621c43b0d360aa99537190bb60a86c2061d5506bb025e42a09d6aa5242c6429cd55429b7f84b850d5d4e4b05092ceebb25aa493550a6d7333)
(br 51
(packet 7 6 11 0x13d29c4491942a8410a8b9c957a5ab49683e693331f6a5c7e72c512e99859ce5f6266b14d97b13747121a68cf8fccd760f988d2c112b133e8f35050dbe923dccf13588ac69622ccfa3ce45341ae898cbe69333b587bce53d23e30efa2338ba4d3412f4b12ebb99be6aeb90f9133b5ac52e51d3345857a7c99a961117ccf4abcced6b14d88fd1c5065b3313d27df21369f61d5d76ff)
(br 41
(br 171
(packet 8 6 12 0x21b4508b62be455848c7c88ac445b153e534609dd4f4b04f562ad558b10bec50ab22c2ddbd82ad4f847d834b14d9ea663e6730d14b8f8f99c94b99dbd4e6117a2c5721169f62858a7d4a2ac55abc4ac2ae729e97d9595d3ec57ca1422e7a10da0cf6d228a5061aa760815755429dc57a9df211f538a735a945283695ca5538459ad8a13a559dc4fb150af90ab30ca553b06922e47cb14a6c7cc1ccefabb0b4a15763164255545958b931490a1a4b27a5d8b925be6662721377b9eddc6289f25d363e97)
(packet 8 7 11 0x256515ee8fd7c4b8cf282bb176484ad4bbde5b4f28a1238fce4ff25745c38b0ce49a8fb9cc46df4718a5554d59d360a0cb52f5f9584ed54c5155679213169b2d18b1f5dccc29e92a5852e92ad9aa56092dbe934f10d538f7428ff1120a752b061b3588d2e7a1f23ee22850c5584a2cd6234b2421632528ac57c89b2ac9d13655a159f39a389b09b8698a9f09b7cabc9ca9659c8b4f85ca9c4368b612c228b19c0a144e84ed2e1ac17cd26676b))
(packet 7 9 12 0x4e69221c4e692a77bd3c13f11428b9125b7a6e73471358889ca6c9ac459e10dbcd25ee29c4fb3c67a147f822d830d9ac467b4b13626d9e33d4b0a16099e9fa4ccc2749e89b1720f9ac8b30a9e9627d0a27c4190d38a9d7627ca5c7c486d6444a2a7e973d598b124aa7099ac53626cf72753e1376f1364cd170d53984368a54f8c33baed8357))))
(br 127
(br 153
(packet 7 7 10 0x5d8af2929b292bbaac945c9421e6ab1d29e53eaa1f4a515ec5a694f1552932da6d5c3e462c1cb2a86ab475d841d57bed3697210abc7e9a1655c89d50c86aa2ca83c960b391428d8a14390d2922929b51c266930746a857625c5d81ed2f5b5692d8398455eb609790abe0e7ccf58b41)
(packet 8 7 12 0x25e833f25a2ecab2373f0aba5ce56a4e48dcfe4a043c456a23b49a7ce6b6cf24a12e9b5782d55f9fa97218888da9652e43112bc4b68288a158a2b616b2da58a7a4b4942c1c8897112d3d9de9e9767896ddc96d3c4b85de832da5c1c9292512e4955f213e95f1574196d5d773d1075c94214307415623e59e41c3e98a2ae672bd773d1423e820f658c9f56b39909572ab712af192ae1493daae7f6f11950890e2eae1234915a5ec659f392724e6de2724fd240ceaf839f6aebb92d1c536ae52d8614db9aec55d874b4b6421ae9d18f230b3ab8bcd56b608fa3b3d232f34da5ad4a3c96731f))
(br 145
(packet 8 8 15 0x2b72d19e1871147d5647c5862251e4aab3dcfc9ea8256d419688f818a286ab1161dc6de2ac8b08715677589eec3b0e4cb0a3230c8ca22abb7a3e7e14262d1cf728e7bc643def65beb656e8f110b1a3d068a8515ba78a7cf44fd1ea2bde8297062dbc4bc7cf72f65de7a585ee49418761acaae3e8f9f8284ee15f6f3583dc7b916ca8508524a5b56c7c30d5a5ed851e1f4c50b90eeadb298ac323e5ec94f78ba397b2c27c8f7315436f047d736f9a97b7914762945256c57bd06b739088a1cc3a4a77a383b92f398f896a85ee2ac86a2c12d61dc67227b0da08972aa27b6fbbd1c358faa788b14b3835a657a27e322d622cf2224448c93d88ad6f2465871675663361a0bdc3dc29e1a759e89e98ac303db1586810912e532bd9cc7d1e2aca73149ca82f72825bca0bdc26e72cfb2af4b0a4a908f7a0cb60f4b)
(br 103
(packet 8 8 11 0x31c5869627a5655b4599c7c314b94b98e53c5bd1f4bbbcb484a9e4cd4f2c211f615ed1e4b3904ece424672bda38b7d1c23d3a5bc4fa1d25a3af6671914f968bd9993f05cacec34f135bca9e0e36192d1e724b481a944fefab914781b16431d1398e8aad1e662ec998679ca9e4a26ab54cc5994748c950a0b0d1e4b39172214c107ba3a3d0d4dccd7af92724b447d9c3145855b09968fb51496a3e7b5f05699e7246e6b6ba5853aac23c524f9319f54e27b3543c6c9083e8c6a72aa9ea1c4d4c68f122438874d9eeeefb9f89fa962e4b590cf4b79210fa755684e9ec29e3a7d2de31242891f2b55ccd43e63a4f519a291963890cf519173a4a33675cce68f11)
(br 97
(br 124
(packet 7 6 10 0x4fd330872e4f708f95b16223dc4391e9d11e45b15434b02bc88a3e927d266a391ea14e8b50d29d13e5168eaf07b4e8cea162ce43165609d62abc7b862df666a1af8b928495ad4485024ad1ec50c557899adf49509d68ebb04650eb9508670ba7d0ee43a8ea158919091828ab47ae4a3a85762acb91572b93e5268f197b855ce44e9572522251d3e15687838445737747cad8a85)
(packet 8 8 10 0x6298e2bd4ea50afc7d5ac1096cf6ef39267192567b8b78b9abd36664cc9998b450c50b53bae57721af8516b662d564cca298b39a69ec166c218b6918f03a08b0a850390a9449428a86c226d0f161a4a857209aaed1f0f0ee1dd42a755c1e8f1d2724e6ae4f65621d3d07b96bde961f43b90e7b1163ee3e8f9f9214aed629765058ab6ce2569ad2d1e0b990cd4cea5047aad5a19d42c1161908bb2ae6a07750aadee5c56f1195c8a5ae51b4d9c9ee8f11))
(packet 8 7 14 0x3dc9f9ef4105050e53c6e56485ee085a5c952b9ebe4968a7958c3d2ca5cb496cae7a52dee179a5cf63f1108edac8f7d848a3d762b499c647cc94f64cca70fb0f6f96ba24ad1f62b53a52c339854e0b595be44e5f71d7b819a6d768fb084e6334d0c15692b8cc141edf61767b47c440ee7b5d842c94f2f9a29354ac2c4fa41d4b4fe4b190589ecb093558c1e4b391414847b93e6d3e935103958f79a95d4108b3e942c1b58a714e2b66a18b0929caea0a94288773eb04a614e424ae4fc7c29ec32b4791f272b0c848fadec13dc443141627792cfcf60d7378f64d51ef711623cfaa71213ea74a0a42c55292124a50d8416277142a70bdb0c96736f83c755747))))))
(br 127
(br 88
(br 139
(packet 8 8 14 0x30413ecb2da5accf1364f90c466f4b14b29745889232e2516474b9cc7c5a68a5a68e2ae6e53ca7d16465852529f458d81371f56855c7d8abad8422d5aba9852b68b1914152c3697291112bc8752843a3e1367917194a3285035e06a739b7b2e4648c5be4b532821d6525064b578d862ca44347e2942b6aa62c859e484a295531642677cc4426c5d99eaf1f1074ea8e1ad5615c2aede5f4396f13933c7c62be4314ce0ec485233e98a8f95eba24657bba953ecba5cf483883937557c907b183167af912e508aaa85762853707ab9211574da47712863f33)
(br 62
(packet 8 6 11 0x44488cdc919378c92312381d9e4b3908ccde220ab91d0420f21439233762d6c486329292520640f06a5c64ae855d569659607219bd1ca5909a2919486ba0ef5b1670352ca5c8e731f07b9ba4a28f254d8629d45da7325838459dc2ecd70710790a72ad5091d2722e35b8681fceea1aac84216122ee423e5079cc96ae4e55b2429ccde3f331378c9418d88510e3e50ac50575a9332b7239c9075da6d5e29721090c96831b21a52e8226f5d9097724b079cc8d96434a594b82e84a591ba994b91c6452e47394863e4e54b0b5a5c8467a971f2b643c6e233d)
(br 51
(packet 8 7 12 0x56c652515b52ca4296ada96829ec8c2e51a2670556d5424aaf5292529536048d173d1f3334ba14908cb247679ea95726b27226c9c91926eb6b90774b84fc14754dab61226c13e5f4dc656a27cad2662cf3991a6e4b1f094a2d5a186551217cc244dab4ea5544394548e328b083ca646c34292128294c6426cea26c90a328b94ab54a0baa50aacce0f2108555e66f992a8441c61a8444a06a5578439ec4cca6f94f88da666b2422b666379ed2ec5)
(br 183
(packet 8 6 10 0x1412462474b8fce486863c3587290b957a3e2c2a14751f41894c344e6aa14b2986a851f4dccc426aa2bc184b27f8382ccfeab63850c2494c0c91a8ecb43c9423f099988dd95191424da13339292542448c667a10592ccc599432309ed76471f9c8a10b32289b284c32521a5c9422850a2449712e4562c2492a0e2e4a16387b10aa126ceec394944999333b826cab9ec8c559dc2832999abe0e1ec167293da3491a858e47c1ed07998506ab33052a14eb3d8dc252e3b)
(br 40
(packet 8 7 12 0x90a8f2524b3310720f57a79755768e434a79038cdc45295bc89032e35d92d9462830cf6c548855d1630a84af52d867f2903bc7e3223ea5c650a167198296a253032a7230a1abccc91c7e4b3912214b29598a524767246425298db155e2af29125838a7c950f236584da467714b18a7584a5e3f3d0a3ce4214f61e6a586a4b298190916b2128f2547445996496061e6a50a565c2697299b88b28a9cd6c929216284288752d7490ad52565cf4435e652d9632e9e31c9cc1d8651465d3e4b2991842b14a11721ed8a243390da214ee1dd5b2950d96660c53dd1432ea73d1099ec644f68f21081d1eba57d5ba287709b2ab0e9729167a284db3e8e214cba5ce63f85)
(packet 7 7 10 0x52c92bcd0712594867c6432d4a84ca69616a7f045ab5367779cdc54e4a6589b1867779865c26971f0577983b8929fcf7298183bad4a2a4b2924a30d0a5ace63e252296ab4a60e7f09f2aca7ca4fe7765c8c508b920ec51371dde6a1b2879cde3f33))))))
(br 130
(packet 8 7 12 0x12d4959e099b58d761c446194b0d744dacf7190598af1aeb33d946d72594c0c9691141ccf9ec5c40c96c844960e125afa3c4dc1ea617b194963b396792523c4cb144f60e41d8ac394c8caea3a30e8a0c791d2c33d7262c2414a629295689f8bd869721081c9643499688cc8c618c9c8c919ae3209f8b99348c66e219f09b094d88d2e7b1f1494598a1767d03ba7516b924a49652c50ad45a06e2177254a58215a52cf749172bb07b5c82bcfa9d56d5429a9b5c89b56c7c56877618bb92b164333)
(br 144
(br 98
(packet 8 6 11 0x45e7a56e6ecb15eada5c578a14b89f2bc3b95e2bc1da86b6973d94955c3f9f317149b583d9ac53aba5c25c09259ab9ed5f075dccc2824fcf421c9eaf1af1fae88f9fc9f0a793cff1704967a45ab853d424f3fc1d762671f06b3aabc15b333095b47eaa2643dab692a14bc6c27ec225d5a13e97091b08cf569ee3e0fa569ec5363e83867a3e973daacee2ac27e9283a6447d2e30cd615c9f1fd76671761d852a5e1211152d25321dd867b508439424eaac3f8449f5761fd0e9f65d2c618a3d3e5a14acb1969f25229f7ba39ee6f03)
(br 93
(packet 7 7 10 0x13d4945a8ea84a4b472129727206b50d8e8e4f4509d42863e5265232e7aa523229ab94e63e47e7ab5a5c5c94917a5a822ef4b20f4f1778f85f598449d4a0c94d7579ec6c5564a2bd07869172bc264fe8fad48fa95721ec9720e45c760f67f3a8b296596c1e4a8d1253392d5268e113498b86b0c6892cb2583a954333)
(packet 8 8 12 0x15e52e2e15f4d99a94a3c944d84dbcc3cd368d1562acf34dd949eb51421455a285222bc818cb6bae42e5870d528c114b9cd3426e0640ca68adb287d529ee96c349412f4d13ecba5c5e3e0b2c1d5a5aa6c1f4f628ef31ed36af14216596943074dd2c4f8871558b87bab9dd360f69f1721dd5a9ba59845083b9ed5a0f6b92bd4a9799a741a61a49444a955608d44a656626c9d14b458b2cb6061166734a9427a8b59956b55c847556b508d4762f5516640c973d9232371f47484a4a7b5591108da5c5c34a945968f254d93d5acf)))
(br 158
(br 60
(packet 7 6 10 0xb915b4518a246a5b1587290c5578c56594b266918b5a5ce63e911259487ca9226c5aae502852125a8abd2e2f1f6788d92361ca445d2332d4af962d845583a9f30942891d6c91aac426ae2462e92c6d5e10f1b244578af48854edf1b52d0ea565d0430c8d897a594b4369b1728acf948cb2a71b044ad61a67d2e3f11)
(packet 8 6 14 0x7d0ab968ab658e69144421452888cb50a9b5c88da1566cf15e10ab322235e37493d90927c91be47ca0446e9296d0425317a5917526371155894d2c17e971708bd85f254c0fe6155d2e832322256c4f94b55dbe8253ca9c5e931b65b14b28b352892ca6c2184a5c5e221028514a4251713f4da043e5569123e4b5170f71fa5a371142ae4838889cca98758390e858dacd9e09192acc12eb34c89b20e4bacd2246c6792f1f09cc448b170ce46d1f4bd9572850fe0e24b96488ae483acd0a057a9c5d5e65a95762727d08b8c82969749948bb1f265116a5b8a44459862eea53e4604f9a2a262f114e861c8d17236424c39687ca152e24624abd4b611090da264ea426ca7b30e529111b4b92d1f41850a995587d09195c3694cea9157891a441b522af52d0452e5a097bba534b8b917292758dc458a6b))
(packet 7 8 10 0x139060a6e0f49060a969221ab94cecb291112b68b2226b14a2232d42a6d72cf2364dd07266f95e8593d9232533727d9648d2d109a0ca556c5117869454365248c52ca494a6f111239ca2228a8f94ab59e2924369b112e219e33e8b7111267c455b3915a86a8b298f9232474111f99a830921a47d860a4c5d5677a0ca58a79)))))
(br 142
(br 123
(packet 8 8 14 0x23e32a519e32c65827d1942ace9339a9819d42b309c99efecfa7c5c15a80cd6a71f08f52835c7356a9462a723b8bd2cd5b534f8b327353101568b9222adb1a3d9f3719e658cb2587d92ecfa78f91f69f6b87b0f935dacaf88cd5d5f45d6d873306296184a15f21ae3b8f93ec252e2ba0f937a16aed74789a9ce0e4653e35c45a3c47be4838773151618ea52123bc1d4211e0c31942a95aeab1962943bc1ca0a0250b2cb09f22f430a95428f39850972f908b8c94142a95ae93a3817263bcd3c62901101a2a86d2cb09f5e8a2d852914ea6c66ae07312eef5309339a534f65a942c2855c98a2ac584a1bca5d96f98bcac9f95d9b847d8c4fe32c315d398a125b0761e2d5622c9ba827b20e4045ecdeba232b328a8098aaba09cc47ebe41c29ce610a733b8f6a15595d1331945b0eb63148f2a623ec625b0739aae5723)
(br 130
(packet 8 7 11 0x1494e41868f09b459f53a1ce5213b4509da2d1cadce43e5763e53a3e54f33126268a3a2ccb2935c64157a3ca63e24a15f472b64968f0762ce64622f1904e97e3e15f49d5e534914a1167ca768a20e2bdf3170c739925838bb7ca4eaf4795d8417347958abd1ec2125ae9f347173338485362e5f0f9a294555ec34723f3f28a11745c8cce3223f45040b1525b2cfc15dabb2ec34794848b145853392be4838adcce32819cac4aa881accfb67a6614f95d265248c91d6c1075ad874995ca41af2ba492baad1c7d8a6a76ab335c891d6c95d1cadccc14e4bcaeb648c2882d502cb49cae8f612660a74992e8b95ca58b21)
(br 144
(br 98
(packet 7 7 11 0x48c91ce53f165a7ccc51e0f2b1239c861d6c0ca8b5288b65d1e560fb3dd7ccf45c4ba2e9d99d848194f99865ae4504e70715e5288114e4ba2ebeab093af8a7b586b14e7315a7783b0e5729161658b3266cf7d845ca55b20eaed1e562227b16355b2e4737050a9c49a5eee0fa975789fa5d07165aecde463069729225d5d24e9f2926f338b89d24427f37bb89da79fc819e49f95b0ad2652e939b9cd9f1b)
(packet 8 7 14 0x618611ec8b9177d93214e65309af0b292662ec95a669d32d545d99e4dd3a53523122cf4a433cf619ebbaaa74ca2cb370fb9bca53308bca49199f33a7893095ca4ca4ad76a1a3d849f881a768e03d905426d05f6b9420f6a12068b359847d8ce51e06799490319f1b142a3cac33e36126a3a66564fb2d254a155a3aec4cb3c51d2619e8b4ca756ab91367da662be522729d1334d9f64ccb33eecacf1ae25d4329278be93c67a5c679479b987611f651c4deaea398497b0a9562ad1769f8af9b8bb40d3a53ca7d5453d6440d4e6515e33df73729e40dae3ec2accacbb093f41c81b0323aaa748189740cf2ad9a92b1559192ba4893126569ce6e9f97c9ba56918cf5d92381a2d6b01))
(br 193
(packet 8 7 11 0x19f3714730d5a253478cc3c8c8c34d429653478f90141c2526b6192555dae7f0324a40525a0a6a41c92b3e7e0fa2bd0215f174bc0425c9b88b3e6f1b11b9b95d0afa38b980d7cf646c20e22d8e852f8839f55e7b31883abcae93f8cc7c103378d88b1371b9fc0441d5e20537475590308b81c049bc459f231962588dc8d1757891b2c9194e9e2e49711f6792cc3568b940461ca4cf05ad55f3174d8556af1733e3333)
(packet 8 7 12 0x7cc5d1919701080b0cdaad26625c508c324a2e9d80cd433e662049ac0e02b522e32e524a41854288a53615c88bccc45cdb298ca944cea641e822b45e6067d809412524a4c35d2c8a51174693a2748ba94c2a17cc94295f2164b29961969b30be4fa2945d8b54887b15387c7c9fc0cc27d8c89ac0c55502204fa22e1f606cb4e9546599eb580899c5c1b70b290cb459f3195c8b0865a3f25ae82ad375d23f35308774b9546587932e3e24c94d74c226d2ea5568ad202b924622e938dbe42e43ee2f619c89cd3c1f527078187b2bc3095e5d4ba058b59)))))
(br 132
(br 121
(br 149
(packet 7 6 11 0x23455d26ad10a2c435d268b56cf410f4b42c044d6022856235ca5cf49ac06be2344682bcf4faa71429ac0415d36b1abd6c9e8a591761ca426d264955e24aaf61cf54e4144f62ec3629250db3d04f4590e2852eb928ec758a949e942065a2cfaad5893d28f212c490a8602c10b982851d5738a4e7a28e7d14a4f50a27a853eae42168ea158905117a285cb0d42445574b2c255d415862e2973788cf58af9)
(br 141
(packet 7 6 10 0xa0d3c29e9eaf12e3157a4dd298889bc450f4b24aa0829d7d5722ebb998aac45019bc84a786d6294fa08a7d944d8a7a7d5e6621d4f28a9b9bac41af210c56b9b6222424bd5d5e26c970a7a78538a7359d6ae932ae1ccea14e6d62c4435d1a21453a1c6294e595282b755ab9d52eaf1a85069eaf14b0ad316de739bc449f3d)
(packet 8 7 11 0x314a52971116267c9452e23210f229a8710eb165852ac4a3a831914a57c870210e4869aa50bb29e1ac112149b3ecb3315b9e94162865a4b3d14a62ca56210594db52513758c64948fbb1862cb462abb29adcf68e2323ed379ea1c92c1456d4d86a4a56e32b199c3c94886ca421d0b3da5894ac48688d19679808859ed2c9e99614e4f5368d86cce9a12986a348cb0c4ce320cb9bca61ab12225d8bb29eee14f4b6189713710f4b8893c15e5394981a6c35633d5293d2ec5ac0494a7a4f14e87065cdd5621e1ab16084d95962850b145345ad5536b186ccc968afac333528a52af335c95762cf5f317)))
(br 139
(br 141
(packet 8 8 13 0x8689b1f283abc41c974dd5eaab1157aac8451656506c32915599862af66e5c5414dca298232ca1a7ca69626e21440a860e2bc56a852f411664aeaf45589572ab3790c049494f0b188d345bd97599b8a9858cd6d2cba5862a22197bbd75972926755166568ad4985da0e4069b55578a788a3426e226589b15935b145660f5557ac44b80a6af32caec5528872963518b5359829526295970da6959133b78434e36fc0b2c52eee1266fba89326b59b7d5e0f413a85054eaf162cb15e24d96c5196c109fb7973a7aae10e73a9ace1f3d)
(br 165
(br 101
(packet 7 7 9 0x4d9bc066b12ecab4d9dc5c854d5af73981f4869754abb4d82b4ea46495dddee7355a5c434ba17a529758a23e1854a9b58a7c9e84f54b296289780a662cc94a7a95a949587d5593d53d66977b852c343b96b0113e405292b888be57214c4b9ac28656f755b16fa87)
(packet 8 7 15 0xce4d51909b9a98b3712e4ddcd7a314cf21caa8b967a6cb0ca49b82bb3d373d88dac102a76094f0c33ca944c94fbeaccd61cc50972c3056ddc96a708567acd164053d18229d4b291558085ccf4f34d27a588e6294b1949452c572cf4d8c50f962a5c47cf7bea9c294868e6b31012584050b4f31ae52e234a514a46a5c889014c9e54e6b14f4b8ad1cd0d4fa2c7b860bde563dce618a9f10a7761aac588858088b156b321a12f1f80df69a9b29867c64c32527cd3c8c8f9a793d3e5866b26a4f6522ab011662cd7279a6a6ccf570b155855ab426d721cd3d55a16ae0aba0b144368280a1d7a10d22cf44f642cf08710eaba0b165b07))
(br 149
(packet 8 6 12 0x197411774528a41e8eab09762ca42b582172f999856b04a2be68f052d6176a10e65dd158211f56b04a28bd62be4a618af929e14ac524ea6870c528a7307d8f8bbaad8a4ba98066ad4987cd157379a7a5d96f72ae215165059626a6d2ae8b15788ab43ac7c65b0a27c1dabc588b1948aba0b2ebac5035ae5636952822cea164cb4bab58228a452c2c51626b825c8549aac88ac2b962b2df225b5f2675315399a5a24ca72aa9bab9be0f3d)
(packet 8 8 11 0x55c9e8bd27a4b9f2675c890d36ae3e480a0abd29b57b59551e45297458c348510e2aeb186a5c162b5c085550357c5ce60e9b0f95093d090a369b1f5c85ca6ca627aafb58484b10b958a155f810a6ae6432d83aec4d92e1635327d762ec8685dc367aa50a160a5e9a177212c4af159b7893588c5129b7a4ea687838b9172514909958b37057ce5630d18238ac224d6110ea55c8b09630d12e5ad26b962cf5f2cb))))
(br 130
(packet 8 7 13 0x28e125ae865d8d023dd1f539e94718626d9e17b61182ab928cf30d722532111e25c53529236162cb451c35edaa6d4f0226cb9b091154eba2bf29061a3ccbc9d4f0b3da5c7c1f6c19282a71f4db3ca38c11375ba9c650221c8fb0c92a3347062c7c3e537252b719b885297b191367bab58353478f92325363ec308f8c9212f5f623c2a6973da6e3ecf5cccc3dc7ca4c6b83a9bd2f1f23e305029f12e0db197b98a47c4db048a27a62c3df23dc5db053e8fa991125ac51ee930874598eb1062ddd1e9f11e96b041276192be68e5141273dafa9c8c94b56b0457e7a3144cebf2547be5872b)
(br 136
(packet 8 6 11 0x30c2945bd62cf297217dcdca387ba166e554f79c9730f7a99219b994a38c319e75b9a3ca995394b167a23cab11ecf13d4f87d29a9fa38a29f59e9b023d4ab9314a2c3a5c7c8f91f2c426c2c55b4b039ab6b721aab3e6e2ae6baac56e6e1ccb116590b14eacf9ec6ca085cd768e23e4a462ad6beab12dabb0c618c15588747d1e9652cb6d04a0b0c142c1aad1e4257c30c9b921a38ed8a157398a761ca6eea5162c12be1f4369c458a155657c58ebe23ea6ab62be67b2b)
(packet 8 8 11 0x296fb0b10771ed634b14512f67162214af25a58928f34b47d4d371f18a176930f749c354a3dc55d17215c8b1126b929d0e4952d17afb4dccc6291f8093d14f47e7ac509ea4d1fa2c049210b572af5314f52d7a8723eb192c6c13725678f718a0c567a8f075cc84678b1136cfa98a5a3e8f25998a0cf4afa7a11ec5a0b0c14147b15ee14149b14629568f9e957052d7d1e2c4c555cf64b530a5cdc586968f92d1e5614b95d05330b121b4d998b1242939ab3e36f9)))))
(br 107
(br 139
(packet 8 7 15 0x12d23646ea7290ae949b7cde370123613d9696832df261a4ccc7d9392baa518af9958cba9939998a9a72fb035c055e5dcb7abea71b236a696b32df333ac865a72fb057a951a3060252573a0c6e9f3d13d28e8fb2e570526e29aab8f9014a5377d894a6c30adacb2827cce66613f4f8dc842022ae522660aca6e6f358095394a1f02bd14e14e4a4fe9b60835c0566215330ef2914e26a8559c04a6405291668733d26d640452969a0ca454c4966f015ed66361ac52a020fa42a765a21d428b28230d4a7caac0e67f43a9de65f54d1560dd3f6d133279534f443a95564cd3e9d26a06743ad49f608a126a9f59c041dd3a50487529f20c2a510af94fb15974b)
(br 121
(packet 8 6 13 0x4842b597292431125214a3ad354190a33332024a59625e962b3290c394d2e7f0320a2074704b5866babcf6224cc416b62894149ca6424a505a7cac306822828529c09f7794a82af9e894cfc4de029a9a41f7378085cc0c7d8fb90abe527b0979e840e6eb58089695e8962d06b31b0cb30e2246eb24ac46e67590a5618ab65d8cd640cb50c1819acaea4a4f053a954292875494d625c1bc4d8fcfa9d0973aa249e2725ad76ee691653aa4a7b07d958576b70d2069d4d8a54e556c3909574b53f0ab4d94f77156929ec9589ea753618a6d55b0e0b1f)
(packet 8 7 12 0x2a617acb08b10e855c8cb5ed968f1924214a4fd1def2b1534d9533de570f242818afc7c0c552a3d6b6185a852ddd1ec5a9cf6562433740c62957af8851124b8c38f8c32526125d4ea52ae21d3e5043686d42d34f9558f961b167b2bb6c44232c3948ad2d7498784a526575ee30e9316af7878f74f8f744597531398882958b119e91114a4e9445694a9394b0c524c17b8969a45593e8b88849a5321a7d1e5607b8191112590d2d564953f4711155888aac18329444f699ae8ab92d4c10b7712960d2c2e6562141f65703bb8feae14dababf4b3db0e3f05)))
(br 97
(br 172
(br 145
(packet 7 7 10 0xbdb14949ac274f64e51e13b3983aac2761a56e0411f0556822d0e615c852cf4ad7b841d021b483a06de50539ad90c51d1e21a8f3bd2d8b2d139ad9390ee9b2735b3d830a330503aab49b6388c9ad4e51cef4b47c7c45907558359dc4cc1d8a2aaab53901063c351f2b8575894b31c94d1e027b2724d6022ab7ba3c1d3703)
(packet 8 8 12 0x4e94f038ca433f0938c8c18784eaec2be735383ccc3de6615ac12aef79493f4ccbbd5e431f05c8bb1769d92c1c9ec3c43a0e2754e0f6a59f57241d1f1999be443a6610358ca481a5a92d1c579373387847bed5b0fb2b6ab9f8c1569dc2ee7a56e52233654364256c4e89d20d5a312329e97582a78fbcc2bd495ee8e20e0ff1f1dd5725b07c5a6c7c88b1dc4d8fe3b89de64b462ce462a5b7b83aee661e71f1e6af14e4a63ec17d86b0673e972bb13a56bdcc51831f18a202589f4a71e622c9b47eaead609de9717))
(br 162
(br 130
(packet 7 6 10 0xbb11731cb2a522e2c4c73ea743e891be4609654aa70917c9334d93358888a3c223499f91f639ec49818cfa8558be53a266b110f9493d18c454ab91237ba3e48d1f13e4986d53cf45392629eef2907b9eeee91a762223f294d4274ab8fa526d5892944413a6d889cd82ad)
(packet 8 7 12 0xf6a11430112591a56c52e42471160a9c314405823150b491831f8b8b995b2923f01889e48f91f949f215e3054f19919534fc6294f23888a714a2454e671f280853be523258b851e5295c3c959298f94924660ca462be64b1714715b538793952e3e156a791c44f20eaa7182888af2e4e69d049a9c9d4089cc8d2288b144453a1f6911f31709191c458a8543cf49592943c8083ba6cf71f8892913d316522ed0392c3c40cd6535473ecac4f536578c13b92b26c94c0cc153c7de613588ae43167a9594ba7ca4a59112bd770d2964ad4b8f8869dd76c114b9592b9ea66f98b855a4b3d27a4f5726718e4f488d2e8ed39ee46b102e50a21cf7338c81ee7f2914ea9c7e220fb8c99c9aa6610128576c13e6ae558b919232466b62335b29dfe46f7))
(packet 8 7 12 0x54e321ee1e58448576b92335383ccc8ccac99929129a5ac47ccce324a44d9f68714192853abc5c54aa194ac61ef31290a799831e4b39589f429e56c58792909d359272b07b41ea7338c92b3dd330fb3d94a3ed5a14b2b41d8b2990c149092d7b94b54e7a16228696f30b92869757948b94ac670b99ebcdf214e911772d055e972990841cd5eea160a0f172562e47b2df074854b50828307416b76f52e5a20e90a56a5c060723)))
(br 92
(br 167
(br 139
(packet 8 8 14 0x1292523dc930f737926719cb2c1234594a734927b0127225af7b0a024b45252f2b1739ba6b01bb9a47ba7a091a5859a468a4d61a2d23593959a142ce8a919edc4528a1a5d86522d2abca491923aaa1aa9cf44394b29757256a5a5ca5a14f335809474e53d27b7107f50ca4b089780894d2d7735252404fa7d93d116b513d45cd5337790a344b60a90896cadee297219ebe40c3294e44d99d2622cfb3183384297c769318d5e29422cc625c4d4c594a2d0b4b1219ec6c0c649a84c594caeae26c20e7d314be93085274c6af1267b849b148c83149e790b26194a945994a7c88da4cde85cea1d96b1)
(br 145
(packet 8 7 12 0x296972c3354b421596136cbb8cf43b92e4393d2ca52cfa87539036788510a912662668765a066158c6427b1bb8907142415167bb080f643a9499a14c2a11421dc82a1d16cb58ca4578859693d40cf210b2d3133526b5913217b19207354e8794b58a2f496cf50a7b20622d0a0fb354356a8d4388508b4b88b42d94468fa42867de5613cc0d630108b4b983236974694b4d606203030d6b512e5088dd2e5a26c52b3c9aac6066720240c40d6b014694b25df20a5ac9844de8f0358b2d0e27a99b2c13a9b968b0c1d974b10e5787f969cc57d5e28533404c59687d2cb3365a5c4c8a5e0cd62cb37a3c0cf721)
(packet 7 7 11 0x2ba99a2c14b2b45c850f15d556322ee4246656f9019d26fbb8849cce4214c4345dc86670705ac652dac9624cd2d90c6df207b90a4c43aaf3304b4b29bb3c1d1b94b3c12737093b891a61455d4b7158c3e524cd4d267050a5a1e6e4a6667b256f906d9b87dca4aed1e562af29165a3be666b18c9331378cac4216033d18e2aeb1878a750ca636f3)))
(br 139
(br 88
(packet 8 7 12 0xab391372a98a6726a2ef3d948629432911938d349ebe6575709ba5939123579234b97de614257aec91a6ccf1f26e12f37b593d2be979189b5ac4d87caac314ee89b594c4d93926c3ba26d667035a5cbe12e6b43bce9625d2902fa5d8b3d8dc44628889e54a1032357857be43c926a52787cabd76cb0533f92622c4f40a5124535bcc314d71b12947cd62572945e2d2e14c4993d0e0894989ec6d2e6b0369ac1dcbe639183d7c9f43592362933b392b4cc958bca45133d7c94d5e85)
(packet 8 8 13 0x256cb29648e720bd50de4abc6656f729652e6e25cf795c0467942448b8a467a1ee0af36d1e7b238890112215b113c8448d6cb171889354ad967980d2c52d9647d49568abc0656f712b12b65d2ee2296afa148f8cb59891c7cb342a46522760232c79d2c1c4da19652e927952a26233dbba341425c69329a58a514959a148789742923579167a40488a531f27221f8594d244e6223228519e528a522e06524ce0319093bf8cfb3cf4ce2ad232462760aaf1121b4ae20289228731499597c406d245498c52444a53db3c04de97052c665240480a24fa244598c54bc04de8765d4c15f2b828b0c6465d2cb8c16661974b116585973318a315972b7b8650de8515595d840e7232a68548c467af9))
(br 125
(packet 6 7 9 0x137233051338c9332931b13682c7e5216b9ba8f4b13723f053dddc4dcd247e0a7bd9622cf0444be9d4794e46ca51964454a53d2d0e2671913353c7c8f9ee0af3)
(packet 8 7 12 0x4043eac68ef32323ccadd1e1f291010fab179cac27b11b290d6284493f4795b1568f9ec45ee07d799394f4cf1110ecb15b19e229712b9487b26e8f031561ac189b4ce1e495a32a13ea1563231195291995894c6c5290388d1d56094a6e971f0977cc6d9e4647ca531b20a33ca54356259458c3ebb1f2328fcade659447d2e4ae06b12ca9ace451d5ef91f22529ea3522232f75088f9199ca248cca47c8af4bcf62244440cfb1b1367c8a395b0345bcc4f54a6799d635d91a9c1965e8aae060af98c843517190f71f12e58c6d9e43c8f9478ca448c89f9ac8da1d2365236415618cbe48d8f921e62a9d5e2330f6589cd363eb17985868e9b065cf61e32d17390871426b142589ed5e19e9b45a1413720b3d57915f233c8745a5e4733))))
(br 130
(packet 6 9 9 0x812462c495be62f610a9bee3e47c53c8ebb1119647e562c6665dca6bcc4ae3f177d8f90ca9d539233e409f36cf63f1114e9cac4fb1923e48c91ca453d85021971727e1ed3f8fbee22ad)
(br 88
(packet 8 8 12 0x3e48f91f3150b230ce2244b9641e4e30d7993a294106a5869c4214ab929231ae7a89658790ae8d07ca357613e850bb86a94e213e850d6ab44b2c48e5648e1a58491cf6362143ca5d56c529c5c4062e315018883bbcc8c8928853bd05e73f119a38ab42c8cf94890d2e6f921b1120288c0c495012e2f965a14f23cc232817988ca050d8ba2495842ccc6289f42885445133d8bbe41971f9289f2244e82162eab659140f62e819ec8e727d11b9184b9032b0634bc6e2e25c8191b8ba4cce46445d03418ec8192e19d271b081448574ba6de6a7)
(packet 8 8 11 0x4644649ea70658cca412f618d8f92eea0a244e667618bb144e88da3499a5e2f011563e43144453a453e9ee460ce2cee22949ca26227d0a5226224510a214fa049529c6c288be62e46c3e852c5d254489712b798b4a262e8d80b2c9c9171f5024e49ca7efb889170ea14d0afb48b147992b9189109ca26224f4688bcadf2a74392308d20c5c62ca43e98a22ec54ba445649f8b812ea50e6a738c5df3610fb8d8b3167778bc0447cabc6de646e4646c4de3629c4d855d75971f91a262e08fdde7ef32a66449f4496b54d67177dc44f33d))))))))))
(br 130
(br 121
(br 97
(packet 8 8 13 0x92aed5b83cb67a2bc1deb62beb30d29f2d1770f26221a98a750e14a6b0a513a8735d2daf0394cfc12a629b421e069d94855d5c90c044867e4042b5af21abca4fe0629dd53570b518aabbecb435e2280c86b6223570fb5783bd5e53210c135c0d4f2b0306034b40c1b54afb145b586d5167b2b5397317388a5b4b25a0a68f0dea74eca42968f96831a74c557cf577270949de321b42b65285a48771ec2cf273da0caf8c525cad5e4c44c50a10ec5275522bcadade8f5dc1c5689554898a153ac796ccc0ab36c852a484909212ecfc92123451572d1721b5562a55b213a8c110d5284cd7689a68b91f69d98c84ad85cd5cea87895d5e07455385ca532b13a4f4fe3b8b7d6c98d5d3f55cb42b61d4c2a5a48a4cae07216b812b213bd8c0ee4794ec64f53fb9aec94852a3ec6fb0de0ef779f86f2c33f3acae4f1f)
(br 124
(packet 8 7 13 0x40496c84534c79085d9522e6433183ccc2ae128c8658b95ad34a2cb42bcba9d90cacaea0299880d75961373104ec95af0196c8c9890920f335d94529ab99093d1332e33da2ae4548c727221d3a9b9994f3191c3c13b6b11f2b4984ea44b95e814f2b49ae69a0b3a47812ce5898365a2c642c47db1ecb250b953d45a6890ae6ae4e5455ecc6662f55d2d24d6ba35e5b4f05aa3c9288799a755e4c57a48e5b4b15e2744eabe334580857a1443e729686d31612ab25a3ec7dd942aec72db8dbc5eaaf610c18ca47459e89d2ec23d772d0808ca133aebee329d122bb47af44e8b918a27572771728f5d9335145cc2447af5f62a4b928a2d51ea795a4c4f4486c3253d8b93157614e93010eb547a4ec25b95abe8f27)
(br 88
(br 132
(packet 7 8 11 0x4949ecc498931949192622e4c71b6334d2b68e0a5d5cdb290af7fa535d9ec9c8c831ecacf28aaed1cfa24c22cfb45568ab514ae86dabca67b2b13192893cc44ac969a4954d9e93d2534f0933bb2d5b33)
(br 144
(packet 8 6 12 0x14544ad422dfe2d69a952524963e32c4dbfe660f4575fe80b04808d7499b44953622dfea94a93312a21d364fdaec15ac3413f929edfe57539488da4954d26231c8717327a6ccc9288b0f6c7a6d1d4a10e1faac6bc349cbfc9398e41c99a8e877f99d6a7d027f0d34964654d89b0fc5ac0d2a2e44668e7d127a5c9452e4efb03f4d9395c9190a6b99387dd943ba6d1f98cccf6272ff05c9dc27a1e660fa871826b94d3e9de8f2710e1f5233b83ec9d6b45045a6cee28e93a2d0e49df652c3ba4f4d07b3bd1e4b3165a7428f256b888cfc1ed2f337f8b93ec52c94a688b17293aacce4ead)
(br 147
(packet 8 6 12 0x13180b2cad232226634d2c229ecb98a9a14acb9e9115ada498855a5460a9c8fad67a0c13bb2c954f44652ab54e84b9265929d5a27a2a69b3114d54c64232a9b5c44fb450912d448972854a9192a44cd7295057996b540841d96b517255a152b3d3e8cb28e4c5967d2464cc7d42ae46b8c17d9574ccb8d1cfa954ece447d2a4a54a5c86098b2927a15f1fa2c04a28c71522f9954a16745d1440ccb60a947da452b193692328a2e6571102ae3e95548548a542b1cab5ac64a6865cf6461194ab1cb967ce4fa4049c9f42a54a3b86b9dd23809013eb2c2447d4967247e020db4524647d82918ca54464af3e8fb12333e667d9cae53b5d)
(packet 7 7 11 0x48d2b13b3908b91bfc988d70bbcc517458c8a4a3246672d723345058e9a8ba7cc647471190779fc35fe28a56d1c6b95b2b5394b2d2989af3f92ca4949fe15a94a9e8b1f21a2727d4344e4fa8f89d94ae68a27427572cb10e528874ea6c2a53640ca9a78548194ee7b4ea6e727d1562a443b04a54da9e630f))))
(br 61
(br 187
(packet 7 8 13 0x1391772724627673210971fe4609155cb4a3c863e20696c7c9093d3f92d8fc8dfe47e4e7543c5590f49d762332767a2c8788087d55cb45843ac0455cc65a315167f91d3c93bec1f74713d5d8ad67d2e4f09)
(br 178
(packet 8 6 11 0x125086ca525a5c0c56e622be8f0f24a7dc7c679259f890cfdf631773212c52122464a1dc84bfd2abb14f5c8c55492556b3e972724262cea938ff18a4eae5162644c65ac52ba35d690fec796c069e15e62ce488a0212a54c05fe53d4798cb64b2324e176950eec55489d3155e4248b5c90d2473909d4ac67023fc26e32a9136ad60825d2aff14f273674eae451dfe2cf278c893a789306560a7536a998831e628caa4296aaae63226c92a24b97f832a6c7faec12e494988725c4ab998a745557212e25c9e751f4b97fab64333)
(packet 8 8 10 0x24a90cfc2ee13271f6adc7c5c93649c90d2463cb50e2e483aae9b24a4d957939bf062631f13a4ac842b6428b23e53d5d96c95ff331219f82e721a5c064e5cd5b8f86589ec9e8a9d13a528cf56b1c43d7a263274eae667591f64064e3ee3e53d030cf80c9e961f71fad88c9834521f0924a3061290a032799cd453ca7b5e5a15f212f6576962de7fa7cb6024fe3e0c529f2d549495c8c5242cb57a1c15b2d45bfe6723)))
(br 178
(packet 8 7 14 0x3fe4b0724a98c3c36c9c848b54265a4241255ed867291292849279c92b02adfe89b8c965b111129696184cc68ec524a2d44ea2c5ac84358b513ab945bfc41e5a9b91883a7463c243153a4456a20e9d90ae6561678c8c514e83a689cb153a1673ec66968b047c1d2abb18e29c5ea3cc5488c55ccae4ecf088ab68a51582055a2e474f04d9fdfe54c965a2ac7faa44b9363fc6d4aab643011279f8b915d3ad1c1b69a0db4d4ecc49284ec9df686cfe421279fa8f25968489c5214c415f1995c9c4854e049b3e332b93ad44ad4e2bc9fdce4efba2c7c18acf84919119293254798abd9c813a63d9d2b19c090d6089c825e574daa9670b94e95b5563c9ca39724952a0955d936758383aa6d5aff908488c74352aa705da452a3fd8aa928a0ef0f0c154c35362ec5da2dfe2428b5ca766333)
(packet 7 7 13 0x1212127527295898a12ab96b14485724244ea9e6213a2bb215c853a0e132b02aaaec454f2b3a8556ba63c6441cc517276790924f3916d84cc4a49117fcb58b470fb5792396815f453aa9e4f010244e345484121a3cae8b273a82ad3f90a5ad724293a9d6a262a70579074d9094714f2ba2c9df71f))))))
(br 131
(br 150
(br 97
(packet 7 8 11 0x12b4f29e446b6c50889b51e2bf3d9faec2d58a7b8485014a9dc80a6c3155227462aa4d613d3652556870855584f4daab938b5202bcdbcd68fadc8c5491e21cf62629d129808874eaa53617277092d5d1eff5dccc5488f5d8c7a48b0d7c2f357bb877af8559dc8fb0aee7a2725260379ada672b)
(packet 8 7 12 0x19f1351c4d886a959e7fc4433e9610f4b91891a968f3110191a274f45c1fec536844d02c59c89195795d3547988ab44c486034ba78ff123559ff0114f899279591149e96cf92886bfc247474d8a3b3cff5dcc6676522626290b1501919232972109d91c04fa3fccf11367d2c988af488a7bfe0323928a6cc410e4daa663231214969aff29e24aff908ff246a3afab998d96667b2469094b29f23938cf13d8bcac11255ad5722adef23065a1e462762e2470d4d887d1c32c9b43c8c2cc5d733398be415f95cc69a202cf48e92262a4aac80cae8e33c51e422ad9e2760323a7a2f1d))
(br 144
(packet 8 7 11 0x67d6c67a2e15f3f7fc04595177fd1c0ea994e939569292534757a2252c93a02152ff51e6294d3c7fa8f1765c8c918a4b3c2ae3b47b5a4a2930115a4fe3b2961cac092bfd625c9ed3a09d4dbfc5c81e8754ea6dff0d569471473dcc406f4eae4f7271761727b2af8b0f60a992a54dec7b5b0d262972349c868ad63b0c5969a24a9b136ada48309f4a696592b144e936adaabfd5e29ab90b92be8e3e43ce2d0f2345d9733)
(packet 8 7 12 0x14b91cc51d133929612166a0b0cae3b3d8094d054ef2c5436b7358894f065cf5634b0936585ec0486bdd575398c9c4cd86222c321a215873187898b0c7fb2c948a565ab45a9970d1f2bd9384448510aab91a262ed1161c3c17653b3c8897aab48929197317f8ab11ebb0ad9fc458727b4b0432e6626719a7a3a0d656d57236193117a2af3115e5e9573bc9716a9aac53e661531273d47d64afcc656c302cb2555d1c62d6e262a6658b3a4ac63a4745e8ab65dbe63238782e656b514dad857cf656c310d5dbfcb299621f7933cf704b61cce57533026183dcfb790bdbcd6d56040abd0f3365c8e4f39)))
(br 101
(br 145
(br 153
(packet 7 7 10 0x9ca5c0a95887d4e9dd3626c62949494808f53a7757d1c98a732724e24f3145a4a2c42f5121530d58cc53651492c3459e7292a755e9f10d989011733109d52c965a1624ecc42c69d8c8575636f9ece64e87)
(packet 8 7 13 0x127b0cf4a384fd8603211d44f62227ad780c3c428a394790a1d3a137478e858a029ed9dfe20258dbc51632173619ed1e4e8b035a7457642b90f2516427da38589ff216282d287a14c72d1ff2180894cb494da427c976285cb14ad809012027f51c9fb3c8498898d164e4043fca65a12758ca41ad72568b962c045c931316062c49f93d1e428bb0d3c24e9f588d643d218084eabc21eb13baac2bd3a315f22749888b93c85628708b4e85864e9d14d989318790f93ac4869fa3844a7e3f172721ff6f968a38f913a9f203676bcb4fe53ca3a6d1d0af9ee52d787c942748b25a9089ec760208f98cb63eff3191713147449e3b0147b5c3fa4e24ed726e8e49c988b121e92ce513470c62bcfe0b628f923b2d13192c3d27809dd5651cf925b012021575da3919157318194793ac50eb5))
(br 139
(br 153
(packet 7 7 9 0x4a96c868bb5ca5c9e8b99894d5aca68849de63534b8b521b394da4c2bd3a46412d06af1629b8689882ea0d3aa5101868774eabd2e9f1214e90d608b51369d27c4eac66254d0d7c9492d731045a4d624f52f6f2022d66260927424ea4c5097cd4e9a87)
(packet 8 7 12 0x296635305cd4e8b390b9475ef211ee2c339a3858a4d47b5c9c0ab58cf4616a62d69b1f8482bd3f4510919c84a8a634fcf4a7a7a12eab13a21b6158a1e8af70af0d7609dc4f56a40519a2a1d622aec1117454fd1e4e4448fb04bb86d5d888cf68e3163e9f1459e9eef99684e8c1c1cd49387f92736ac4f98ca4b4747e434b2621624fcc68a2bc9f262939389cd84aa98a516635714507398d5e13530af938f90b562d857223b57a293128b09a9aee7a1734928b011f24b87cad50ec52d2a29454b6c20b2b917345ab93955c2969a1f53b4528aabcf6a7317b80a549cc68a870abbe662444abcc6a72d10e55d3e126ab4756a4c496a6369a99010b14393f31a2c9e8e153b0897abcb4a595352ec22ac58d144db0531abc263f2b))
(br 127
(packet 8 7 12 0x24b2d24b2125a4c49e93d98ac61209b84cc607572622d65a26498a6c98a9a9f84852ec254e9b2d28ea590912d3fa6ea73181b5c5163e484b19214c91f5ac641ded731a3827e9b3d16aa2844ca6722329f26247e427da6d6c58a3e474bba4b6b0b54790e2ee18d6b1945d6ebb477d90113e4c58a4315dada625e47d88f5a8589b48f45d763222e434715255d615353e1128f05856744c869a262c584a7ccf1f2624c53a14a8b14d9e9f44669a849ed3e23c8c94d7da129f33aee9727)
(br 163
(packet 8 7 13 0x11da296b1628ed6d6b2716a8e91d1014c6af539684d9dc266bad70f939a1e4208f574948ead448454d6ab9449dc58a1e4f2b07b2942750f989de4e1314e90f7c9dd364e49c84eae6422743cccb382c6669b15eada290147d0f1ae22492b154b274788b145959f4243253d814cfa631f6b0a6626725a99ec663707d3b843cfa773d94aaf2664ad5e2432522c4864aaf93a1c4948b24e42a9890c963e54ca98baa5725ab94b24e423393b5d3a9f242232b523223f110ada2c656a75262263535aa4325938113313bc3c316628f89f1de4e990b19883bcc64e8fad60625a486c2d716a48423d27618ea944da4ec112d6b888a5a1275db0ad64e15f19a29d42964260c9656ab)
(packet 8 8 13 0x4a6125142e4fe25aa2be4df1d7b862c242c53112f2984a4c47909212936b84c4dea52ee4f612f98ebdeae1250deb56bcb435c2d5ae75aebdc609772ae3a9bd2e14d4c4df4b6bc263e16a84a9a7747ca6a4c3986316d1e8fddc1b56a80898c249884993c4496cd2b57ba1e4e53d25098927579ec242d8d780c9ca2a625164e06ba6e632596957062cc6af4b2f630455a5c4d9936bd2eaf3d1624bd16131f0958674dd5e62314bb304b3a06124e4578932c4c58484369b394049ccc4fa332629cd9c4254a106a560884b054d4c4f72593ccd3f53)))))
(br 136
(br 61
(br 145
(packet 6 6 9 0x13d27b2d0c71d633270c74e8a593a2c35d3618e9d0be87ab51e26c63a027bd2c45d6c7e22c54a6c909162a4bec543b0c98931879132634728e17b4dd1c57d374b98c065b25)
(packet 8 8 12 0x61d1451e7a2b4a9cc464ea73da2c243deb72118630c7d986ff9082f4ad33d1c5eace2f6c3311535497b17b57cd892aa44d9577f99e8f3d8484d122890a2c7d3e28b1918f25a3a942253233d7a2642647947b0d3ab90b2a464a49561848b0d341dd870d90b1423eff0369deb68b61a1219e5868f2192ab64f4b2622d725152a58569574e9446295aa9b5ca46196706b61d265251cb3a93297dd149287bb0df6a58a2d1c2f70aa2ca6d7319f84a547b9aec2ad9e2ec4255acf0eb47418cf112516334759dae4f031259f8bbb0c30cee43dbc7db3e523144fbee8e28f250c5ad8ad97739bbb0e4e077abd2c5da977729627f579ec965a0c510eb90ad62a3eeec315f15b771362b52f67a594d1234b93b3c9e85cb3d7a4f58a11ecf24e62892dbd569f56d1e1313))
(br 71
(br 97
(packet 7 8 11 0x2ec2e4c52eeef4b27a1162bb7dad97757bbcac6383598f4b1126bd6ecf230bbbb8a51272914ac5958ad4c44992b2ba36d4d4f3d8fc2414f53558638b529d0f6b23e5dddc5de7a27aa584d4e570f14e5363e2b68fcd44d63eb5a981b68b1f16ac51222570f36a9d564580d2c11b439a7d4e9d1221dd6a4d4226972d36b157727)
(br 79
(packet 8 7 13 0x1af2313652cb7d1e4a3ddae55cabb5e5633c52d353eb1455e7b2589cb459d9e3145869725a3855d367d296c5145a9898a44368f759e6226345679f433a6e973d8f8bb0bba9a8f87056a4b3d5385690b61678a533d8b5795c245164618a3067b5384c3c26b5b0b0c271725a385aa955d1ee1228ba38b52335dadaae4618a1b56a8728a57509368790a6615a9f430912912323fd561dc1cd232516a5fa9aec48dee4258a0ec6319c1b4a63f53a2e961274714e5a64a2ec52b16122949286d62c2466404a5101316fb315ad4e5727)
(packet 7 8 11 0x2131f2621f68528a98ad5129320249e3e16d0e44c3154f2711f56c249688b93e0ca5844cad164e52d15b093a92d11727c1d1c2328ba59097d88924eb99598d9e1532d04ae632d54c242ae8a0ff8091349d9f2d929f6ad02da9e4649dfe24b2d11610ea736c9d9e9db28fb0fa5c94e1adee0a7489ad8a8725a18aa5849457da4c4255224e98cb42b64ea723e4965709a3aaea669)))
(br 51
(packet 8 7 11 0x2125a8977f98c4ba4c2258a9f0b9808da09ab94498a1172711798bdc96ca487891a2f539688bd2e133d52b0c4f936136ff4489b10626a9d4a18c2028fbfd369f5eb0447dfe119224d22ed3e730a567b1d6624c4058e7f9a4498bb47dfe9f1578b8c794b0d3616a12e630bd98a4c8b532c43e8a54cb0d728501827f7fa7c29c80c5e962027f29e46c324d3624cff07d538b17fa7cad8adc9c7b87fc9c5e961ef4b91b0d1619f6b13f47243170ff27e122974590c7df6ad)
(br 41
(br 171
(packet 8 6 11 0x56cab13e27cb155d1d2d13e0eec35d917117568a9a6d1d57270af5598615618a494bc25fe14ec309fa3aac7f87761cb6265144f89f5dbfc44a4ac3098c7d2d7f8bca241127d3bac41f55a9fa3aae4e4b484a736918a274a5618a927c213559aae50a10a9f14e3dc3f4fa2c47c90a126d53aad5b4d080c9caa956c34e9014f51f4353647c849fc4f8349dc2fa7d566d56b062f4b0975c85ca9c8494ac70c7116b99383eae4c784ac59e4e4b0d1c3e89b1f68e8bac5562632d49c28f098b90947efaab4f890d2460ce427453ae49f0ad94b06fb77062ae4c1bec5d872b)
(packet 8 8 12 0x908ad1ef31a2c7c2ac5d99b55dbe8e326ab09aaae8f5b93c4c9688bd1e8a44c539628710ec315da2a6eb615b45096a1f3121b275a88cc9eba24e8761d6d57231218f8c3ad8cf31c6798ebe131a6cb44c68f0922e45e8f27b0cac52e4e10f4b7b93149dfe49c5c98f2b67889d1c678ffa5c9c909619381f69a106c7a3c9d9f2bb280ad559f66b47139898f748697170ad22f3d2534784cac15a1166da694d0eead9ad1d5607dadd3445ec3479582e50abb3fc11345167a2bde2e15aa71dc60a1e8eaba5c9d62060a1c3baee972714d93cad876b))
(br 171
(packet 8 8 11 0x1310ee33d4e33ca3845a9d9f7355853ae4609dd772719e928d74c44daac43662cf0a3aaceeff5896b1fe07f53a7492a92adb5ca5873f08b7f8569b5560989b4faab45d62116ad1825154b71525862eca39769d0faab4fc4c45d9e31c7f5293229422c359954a06b41a7586c15385dcb4868a90fa7784c7c4f5864f8ff47d0d60909162ff67c5d364b449d9e7d25a2133d0fec1212424facf8b833cee45cff098fa6c9e8b18689f1273e8638bac54a8b56d2c8f92710ab914e2e516c7678c518a22cdb47558b904e91d4a272b98ba4c22c45a9e4e14eb931e12cf045ce4fa07793a2c4598247a3aad62314ad2ad3e24f012629fa732914e116a55c8569829914e54a965229d0163ddc0fea55cc5d872b)
(packet 7 8 11 0x10f27149a5bdc2b53a3154aff17626cbe2e4c14589fab484cac29d17273ab3c898ad368ad6093f18a2ee97277f82454e1f53a63092d1e2622747958c593aad9f6514a1f5660d609597e734945a757229c9d093c5d4a26c9d32c344ec05821f4908cf45e729b1fe1f5568b10952a4d5ab12564352b11641a941069d5388b56b064e2fb270b93153a9c8ad173a5c9e1b294f44a6062b70d93bde7ec3))))))
(br 96
(br 171
(br 86
(packet 8 6 12 0x1ec4e53ea722eb12521169f1214fac455b3e4ea522622c90c96c2466a6d7081a3f214a44b62e6d55867c9445d13968b1819053624e89a15034592125a9c897909a48b0698088fdb6429b99bfc558528e73d27214b1f1ae859e9853e0daab08f24a6114a2ad373d8fa7d4e1ec99a6c4950b550835289710a9f4dc7c3484da7e3e1ec4fa6e6613e9b95a3d9e2945584f9ed4a4dc7c33b5d6309252809332c48c9aef742836912a73de0631c5b24e226967b0d21fc3f8d73da74ba0d29d5a8a74fa6c9092d11f091132136aae3ec3)
(br 74
(packet 8 7 13 0x52aec5da144594e212b14d9bc8183da743dcb5362c47b1763dc7c3d85aaf6328f10d81a964ecf139133195d9360febb14a8b26c22d2e40c9d4d9bd6221496a131f0d62631f4dc0c58c4c0ee97a790d0ce21aa93bc9537333dbfc53953408a714e589332074789a44d72d9474cc1fdae42489d7c14d3a47ccd22434d7588b152d2cf645c3b95308f54e4e515392b44c5f4da1fe639994e2e9113307f8bc349a0e64d53a95761764ace745033d345dcb63e0cebb25b014c83bc9666ff2264b5018f87f8bb929de660bb98cb62f0d4da7c426a64267a18ea73b87b9381dcba9b54893bfc26a3c4f8f629cb69d5d89eaec6bac4a2a744cdfe27d3b1706d3baa50a31c7f9b49d11f4d9ee0623e54a7454a63010e62624d478730e67f8b88f3baee5ac3)
(packet 8 8 12 0x58a5c528a547b0c47d47ad88488089290ea747939094963e7ba585ea26569f24e6b855c9cd72568c8299bcab16d1257d8ec34e82be6b6190d1fd56c75281164f9b54a1d4834ec6445c3431e326781a9c466ba25a594486193f2d8088fa66ff23eab0b145d013ca7e1a4b5310859ec64949210f729819332673134c354a18620cf7030a99083ba3eff81867c84165999a65b312cc344b4a98a93dccdfe0612ec7d870110a1bcc31ff333486f478f6894e8489bc12f330548ce66cf379568f2664ce1a8493311299bfc44aac8b89d45e4acf9884cdff2d809a44e909679ec8690921b1767886aed19047a8b1f338bb8bcc51213147c7d0f80a7d7a9b)))
(br 146
(br 94
(packet 7 7 12 0x233272062a64626e673119f091361fe9b999a45983f9bd3610e9b3486798c26e661132d13733679bc48aac4261e4183b90e9b999a51e25a9b13ad71094daac84884c7d36cf3dd4c8b92780884a6d9e2129b99be46b8d7a79233fe8e3fe122029b133a3aecce49ca9c3c93ccc44d2744aac48848a55ae9d3d810b3196c7c0b7334392249dae9d2264aca3936121ee4ecf12d1370fa38730be9193aed1e9f)
(packet 8 7 12 0x9f90d2c6ff999272c331a5c844a85d9869547830d1e16a8fafcf47f89394e9f47ccd5b092121ed0941890a627b8f94b1af3f272a599c47d39a9a9625498a744a95a4c53ad79f9ee530324631dfe48d564cd7651e562029b018c9a9f4aaecc7338406f65d8a52ec9a40489127399361a06b54c058e9514b6787fa4e6980ab44d9124c427d2249ceebb4a8d71ae999a55a9d3d828e77a5cc41ec5aa26631f1092a72795889a62950a984ab696cf0939643b9d52abb28e28e93ab4d21a48910a54d3a9b98c051f2d))
(br 156
(packet 7 7 11 0x2545388b30d2a9d12a27e54a56530d0d2ad1fe44d5528f095699c98830d2329252a9868a3a6c48553aca249489f41a553a48c834255a7b1862473d244f623c84a2e23d8618683868a3c5c54d478b89d6197662955d90d0b589a1a48c5aa0e629516184a1aad67cb44c4f78b931848bb13e26e2e84b3d0609f84839a7d7695136894c84790d4493a9f0f61768f4f9f2912b44a99e4344f93b3187a6e66bd)
(packet 8 8 14 0x19e4b0eeab2124ad3390890a76636510967956b10a2a061224efb909094847dd16ce9f09558d3d8484255a21293d6c87cad2a6d25683a2b0c6389b24e9f7f898bfc2554acf04dcc5fe9fc999c7d90f1dd360a94ecc509348a2a632709ea54ad53c25868f052c9e3208cbfe4efb2324db0e8a30ca58ff93bec2b5ff33908619624c53363a5452e7a1867599ab6127b023e97098f88b23c5d89b30c6723d6a4d0b509b40aec9a05b4da0452e3e45d335dbfd122ecc30c336a3cbc8c35d9ed3a9598863a66ff23e2a447ab5874504c9dc9a07b4dccc31cbb54b0d2b3180cb44ad0d90853b3c9fb0e32043dbd63479892d1098fc8452d8f191621fe892c52b313392d14b8fa1b2129647e429fc644d8fb2248fa6d3a31ca3a972119e30d772d4acc4f703))))
(br 146
(br 71
(br 128
(packet 6 6 9 0xa993f8ec9c618a91197cd647ca7f1d0b0af6a62af3d8eda64eb524e1fc59e7e2ee66ff12bbcaa7273e92309b1841ad7a8591b5eda2ec5da74a92245aad21ac33e9651e4651c3d966a64154a6e632d)
(packet 8 7 11 0x11d11d9cad52d16952842cf5f229d13049cf5f32b0b5a5c7d2b090c314991965a3c4e721474cebaf913d1f34757867c6433d8a895ece64e24ea3aec56626cf123aca4ef99687c862af4316575767ce424f579589fd0838b3df34784851e7e256bd67ce4598938cf95b157b0912a33e9649c938714f9130d762c8d2b3d9ccb6c2912ca44c44ede51e933326628f65b0c9e7205a9352b1f1654d9f42af5fa5889acf61a384dccc16b61a5c7ea6bd8492352c91842b0c9fa463e2ec52cbb5a9342ec3d976414aa770a7726651e7249c47d9f470e65db152289123a39231534e9134b8f89d1122ce7f4ed2c3b922bb99a6e5b31))
(br 86
(packet 8 7 11 0x6299e4a607394b429d2b091473e8819f59e0f6d743491a07498e8d72ae81a6a1479fc3e927d18630d476b8a3c3e931d4281e66b750957f9568584ac430eb233e3a0c791bfc0c791bfcf73f96c04589033c8ab4ac47e129b678ff0f24eac4c3b591f1864f8ff8fc9c4f91f3ca94a5acc1529b9992795b3ca630c99936535f6ff3388fcfc4d63f0324e31c9d24f3f8fd2c5ae4e2d6c36385ae9b270fa578cf274d2a97fcccf721)
(packet 8 7 11 0x1094c494a7e2529b29e6209b7fcce42c3212989092133109526d8f216190359dac24e95c25315292748d664ac2ae5a29d3a8928e91acc5587d4ed5d3e4b41564d5a92123e98a9d3a8914e0a7abc265214996cc44c697578fa95865323a2671d6192312952b0d8e12d5a8954fa2447e12988c561a95fe67059a5612048e729d5eb152249cc517a4eccc5d98a253475ec24448895d854aad8a1225e952c54ecb66249ca68ff91ac2594bb98cb602266ff2bea3a9451d2a5582a52b337f8f415e936391f29b0318a2a52b337f9f42c31fa581ddaf1f28f270b9d363eff62a76427b)))
(br 88
(packet 7 9 9 0x51e330319ea288694fa3c8606790c22ae0607d55b3c8ba5ca610d5cccc309f4a389b30e669310d3dd8651d3f33df63dc8e913a4d1cfb033da7449df630e6644c7d9474ac74638639f51da3c66060975cccc05161a563ad7099c666a7dab8b31268bb5ca389f23a63cfdee35c8ecfc639564cd3f1318781879f69285)
(br 144
(packet 7 7 10 0x45c4d8b981b3c4ce1b570d730e5645e463fe66187291fe4fccd5e5305cb3eaa3fd4519eb58c94b22f231ff33a499c434a7d1e062675f0fb938ff99c343e9fea2c64514ea62d25523dc0fa86c9e076b0b599f4781d3c3fe4efb2320df27ab9191ff0d578868faffa4ccd3a7b)
(packet 8 8 11 0x1e48e8c72f41fe3a957b8a4a3a84accfb67a14868896289f2559eb51664988cb3d2b08cb3e57270b64d86bad55723478f718ab305b558d74cd6a891f629d1e4ac4251f67bb92323327232491278c93389d9ecacf34895a272d2324f4f227b458999c8990967d5c448a926d9e4b6468f4f9132a7270cf89849d1e4efb19f0907b96b93b3d2324633b38b945cccf62462256ad71264248955bdc7d8854784ec4cadcaeee3ec2546a24ad6cacf18a18ab591c74424c559896c5c62ad646134fb08bcb6129b67a7c24c6792749bed0a2bc93a274f22693bed3a24ecf849eec281)))))))))
(br 124
(br 98
(br 101
(br 132
(packet 7 7 12 0x90bfe3b3720e09c8d6b30d4383f9599ac1ea67fc6c28b612c5218ecac2af619592b8bbdc495e616149cdc5156254e6210f715060e52d57b0c362f330214ff9128b110a97fc742a54b7fc866e3ce66272a5a1e1618ed5ea6ab14b88bce5615588879b0d2c2bd7212624d575726e9896345bb95787cac2e50eabcce2f3d)
(packet 8 7 13 0x43c4f61ed7123589ef1d2564ce2e4cc1f66e99d1458abc28a7d98bfe36246d71af311179ba627bc7426248d1ed79c91113eafa2cf61ea916212aff1fe8f2bc2150d5584495d5e7fa1e3612b55ae5eeb50fa1567d578ab2bd6a46c99d1cb0c8cda51ca3c5c8dbfe4a48ca5c5c8bcc42461b6c71127248d4bb6c5daf372462a62202a62383af8a9a3c8cb082e91a7908d889b55f4b8bd142a69648e0e48c21c5487db895d5ea389f5dd2e2eff9e9615344b9eeab27a8d96199c5c176ff4a92655ad63b21))
(br 121
(packet 8 8 11 0xbb14599cf42733d55c8c4e66210ea914b43888a1d3ab91258093f12b8bd2d0e16b0d58abe8b1b20e46c88885157115ad2d0e126b521e80a752a445331498b8a3d2e2345054a1e222742aebab157ad64a26317087aae624c53b399ec9cb688598842a35425b62246d3316a4ae8a1435911195aba1e57b4b47d1e4a4c44dd4ba0c6c515622cf392af61a5c5e1a294399b42e855c5cda49c95a8b1746abc21a8d5387312742aac24f7346abce34110f938256733ca9c5550aababcc449d724ac2be1a24d57578bac4a2a2e1574b0ab36835a4d0b5795c467b09)
(br 131
(br 144
(packet 6 6 9 0x2349724a9d1863fd09a59dc2e41729d43b0e9a30e3aa10ab21e464dca7a3b23a394d23653667252662cb33b588d276b644479a5cf5feaf05cd368e67a3693)
(packet 8 6 13 0x2ae962ae4eaf23a1567d93c445364e92889c6e3a8507b46c5a8975e8cf25d0aab0f68d8b555a1e2649c56d5627b2743c8d4745d5e4f50d21c23d6aab07b99bdc4c67a4357621408f38c74becc50b3d55c3d87390cf222ab9585888550b3d1a2d43dd1c678889fcb5a3a342267fd5e8e2a447a8666bd9285a9ff2745c10fb9dd450cd43fa9741adc6c6785c64a6b0a5c94d68f09cd6e4e2c54b929eea6a0857d2e2f33868555354e6b6b11473889aaadef2b8e842aac05d52d047a5e8a589338cac11ea53fd5f27368952ac3fd2eaf21e2c6669342d94226975582acdb31479170f68d0aba0a3d5e56c87836d84e32b4985cac411ea92bce22a6ff589ac308af589ec5891e17a398fa493c8732627d49aad0b5708b9fc2ae4b57a58a911b752966d15654855d2cda8f12e0d7574988f06baba4d568595c467b09))
(br 136
(br 71
(packet 7 7 10 0x1ee2372b89cd4959ef1d1375a9252a4ab93a7a56c53c9e261122250e33c1f63aab5cad5ef4528233c43d0ec34e887b0d0a10d4ae4f135ace456efa7b96d049eb77d9acae2602ac9285bea8f131538789bdf47fa58499526babcae7b09)
(packet 8 8 11 0x1259bc248b81953eb593d2c4f6127fc4c475564c430e62474c33d1138e90f9e8a5bdc87cf6faab9c89adf47bc745592b8781ad572b12b55c4eaf3d84893d2d2324e4e5120e339263099ec4e8a53046abc9c9f513044ccb457d89cd356a84a1eb616b6112f138ec6c49513938877b8fb09294ec239c9d521dd3d1278d8f78ea7a8501fd0b3d10f2761a76721270ef37588ab89dcc7bd84515f65163a57cafd5d4789cf61215bb6cdc559131308d9b89f1dd47b987d8adbeccb37b0c744e96126b13a3c94578a924c498549d55f6b7d854bfd472be2768e51d4b7fabe260eec391cf6427b))
(packet 7 7 12 0xa2c0426753a5c341f59e5168f13161a396a55cb2cf6668991d10b3d0fea195c242d45597b09958a289fabf4553880abd6b0d05ed06be4aea709438516032521a1572580ad45095d436b709a5892bfc998a7424426ef2b50b3e2612b84cd44f9099a8b516a23b0145e8a53b08af44e0cae80f317a2c064b4b1252af457f88494f99a5c1f66b2767c4d0b1b)))))
(br 94
(br 123
(packet 7 8 10 0x2a68881574588ad51e2d60f2704ab3d17608b0c2597331728792b5589ec34a6ae62e52c2d64727055ae67a86c260e32c45e7b091458ca1b270b5809459ec8e232d13d216122cca4a028f5a8b51015a93d84aaca29431706bd1d273365813e47aaccb3ead6231d)
(br 128
(packet 7 7 11 0xb9155549f4445724648c92399d54fa85054bfcfb251962d5825641128f59c9e4a4cd112822eb2399a22851333ec941527d8d8ff99863aaa7d20f3342898a4e4c636c7928611962a48da22ff4d9f56b4b96a1c8e8972632510746ed21645129e41d33aa924fa35c4992a1420e49a5ad65a24ebac94435ae16b4b7fcb58295)
(br 103
(packet 8 6 12 0x254183333dc341ee962cc5d9667b021cc1a3d16968f89823d22306967b023ce6915aaed2b251722d53310ec124f118985aa3cb088563a73138e89b21c9c8b5a6d8f130a949eb223b6914b83ce52a89d964b1b047c6c5158313868245428f08f4d8651228f50d2c28a7d4d91b10d99947a29ec28e7548a3d4313928a2983251830d0a2a162220e854dacc21536b99ec245480f67d88a447fc9460a2e27e7d2e622854d92b1fe424849d542c108f8487b0851d6125aa3e97111254d893893c96b33795809d98c96669ba5c1c5a87fd56ca24b07acc6d0e2747f93a5ace4a12368b87b10a8bdde0e910bb8b8596334b7fb052b2d)
(packet 8 7 12 0x8f1e6d712ab9226215394aa6c0c32396879255e62544b5724a8f51e91089a6cf624b4547a84a28f30d68f01aa94c229489aa4ca9b869174945664a87508938b2871191ea4414d0e9726d2ac111d20f17898496bef319626e5a26c930a69f86c5c0a68f22ec14fbfd2a45d091254f847c94f7131098391722ec1262f32128f12260879a46629d13eff9689f1228f0c113e9d8b9ff2d1fe2567313e9147c264a95a38c1117358514f3271fe9b929c44e849e8a45e5a9138819717a2c24236129b329071e683a6c4b62e25c9b99b2d4b0d1114952245d259c852cc499bfe5a8911d8b879847a7cf360bee4e13142879cc52260c5e5a1444f83f9254a49d1739b0413ec12082ecb6629184a567abb))))
(br 90
(br 150
(packet 8 6 12 0x5c9845cb3c79830a6d1e41c892e59e2620c28f3b91b2228d9f50a9b09b42855dd485838732f28588ae446cd622d36cb80d2c659fe5c8b967955304cb2e6664947f821cfa9b2eb2c5147d7fb06032111e1ff571ff0713b1708f08f5ca4e0e033ae5369365861a3de7475d841e62263073ba3c4952246c44c1e62853059e0b924eeb071ff25186f307706b3bd14e6c124a156b9839253cc2e6ca21ea71b1fe9897307a5a1602950ab98a32224ab5c8cf19ebb173a9aac8e855a266323478c70935dae44c52a4455f4aca4c8c6aab052e4ecf5d94b2932355a3e0e444868a543c5c222878b8536635395aad96f7)
(br 134
(packet 7 6 14 0x49c8994c49e0249ca77bc4444d36404f7237574987fc4c798a2c6d2543c055e0fb272622a68793c042ce4e89bde228f22e24c798a683095ed654d552490f37c5cee9b212af2621319cc5e1287588267174c50f1b80899c5deecb)
(packet 8 7 12 0x2548992a9d22611147a9b691635d93911222a7849f419f134794b29711a6858bec5dd2eba1634d222898af3043cd8f4d589f612197170cb8bbcc51457975e63fd974d90d1c15e914798230509136658ff4aac432c65ce56232e4289057a3e263055383a76fa24f19ae9451972103051ec3ab90965a5484912575092890944d8228b130c7bc8cb98c2562304cb909f69b330aed4d96152cb7f84e95909b1fe2f4b46d155e56410e8f57d144aa7447823d5e8759d764e06326cfaaf15e46dfe46c8dbfd1acb90c042e4c227d9e0ab8c99455ae5077b8c31761dd561567d8dd5d62237010308b988b3e3713127679015585727f1388bdd1e1fe1174d976032122e40556f71262edfe24cc624c99a6c18cfaaf8b84dc6c214faf755ac5971d)))
(br 134
(br 74
(packet 8 7 12 0x3ec5891b54bcc8d9338385dccde709055c24e2177272031b4791b1ae4ce127179d5c61922272a0a4498ac6121f47ba4456d5661a7499c24f61621525dc96cb09798f724a7ba4426a02a90ca5cc779289130e729d4784fb0cff28aa7186f70fe4788f539ee67934245452e843b0c3ba447d3da7451449d777361c0582a12361eeab1fe61aec3fe963fe664c6467b050667175d9c60e40436aac4b941839710e3338baede61f42d28d9e66b54861d4e8b011fecf1fe1dea6505e63fd9e59c54efb3d8baed832d1238b93929717848244df1712339019449c5e8a9b3baa6660ffa5c5c798499dc9f8bccd7613d8489799c5deecb)
(packet 8 9 12 0x4b45665b2513d578bb237112bd362c498c4573451334969230ca9c95424c65a1634515f231721374557c6c142752672526680cd50f2d7993d18f1b24e899452c60230deea118619f1b29661c9e8ab9889ec8097244cf74b6221ef111eea19c879aec19e9b142bb8d8a988d14ca236b91745cc445d8af3e91350ce480844d9ea1406362e467bec8da4e91a9e23453a91312718f2da5c04988c393935516273392a3c23cca33c93c044d94e14f13559f66a21e4a4f65a49d131fe8da6e221953322e1ed86f708bbdd33328abda64a1943e9361a47b9f4ca7b9ac4d42c11962bd3a13b25176c1898af2626bb2c57879a2ea965d149aa4b0908784b05621b52d10953bcc8ba5a25a5ae131779a4c3ce6652c60cce2e1578bd143062f0958b2c28b4b8bc467a45c187133dc445592630e5b071338bb2deea5))
(packet 7 7 10 0x25c4f49d1119ec251ea710732e4217311256cb9eaec89a462860e46c5cc250a4848da7d96b10f648e0e65bdc9592d48490cf60e48490ccc4ce124ce433d1455cbdc43d21a3849c25219e86ba4e66b165c5c426224a847a4d4e23c53e5a84c1c4f6128bb2deeab)))))
(br 98
(br 144
(packet 8 7 12 0x13ed7a7c8c5369eff20624e5a12f3750c74618fb25a1de3f4d7fc94678a6bedfe47419f458e9cc25d42ff0f64752e3fd1746abe36ad186534a693f57c6dfe0afa5c5ca594b81c8e6a4246183dae455b0e9f230972ecc34c91b14d5dccc9996584d2cf6ff968930c34eaac53d5625c1ae9eab818972e4c319e959cd269904aaa430e069da782749355d3c24caba7d6d5a5f137aca5a1fcaa548ad4ea863b0706b4ba564ad33a39311079984bd3507a5cd429f318da671d8b92710753e5a0fe4f9774f98c6c9394d41e5b4b7f8a4a9b332c29983fa64af25c8da78a6d844c85ca654d30d2cb38b9998af2cab9a7a5d0f2d04cd3d720f329a686d1ae0ff0308746a5d734fb0cd4b085852f33a6845d868e05f4e9dc839fc2a5ae9f142af0b92aeaa97a7c7646cb)
(br 150
(packet 8 8 11 0x11b24b070ff839849392b848506c32788853d527d8dd142c2f34961a48e0f3320e4c5078d8b0b2c5969f1b13223e820da6146c1e460da54883a0c9cc308b4ca35e610a310ab1b4fa610f361aa622b52463fc10ab912f0355c8e0e2628f027d6b4f918b51334f7fc6ca785ac6c5587d35c8dff0720e49dfe16b2755895a1b3161bce9695049a9a9a4fc51d9f2b8382d556b930e461af0311b4b28e91931a5b0c5864e54c5be3b5b15b55c1c5588eaa4bf6191d0622f7)
(br 132
(packet 7 8 10 0x1272c298c5c9895b1b2524dd4b22ebad3e62f32620b999842ae456aae9717838850b546a642ac9bc9e0ead07f5396a5b50a8724e214da83a55e735050a1545439030b552eca40d62cf2662d696948a5ad533a3c1de641c4a8954289554ac5ff251429281fce65583867c9425d5b1b0af50637070b533c83a8b039287925d5b595892b45c2a6ab95c1def1d)
(packet 8 9 12 0x13145c11f236b9fecb262f32628d92748cff99898c8cb387c94659ef1d246123acc6e8232d119885789bb5c83cc6072310d2c64f11152ff9282a42fc6c2ae46cb0938d93f81c1f06b10c38888f65bde3a3cd414c47f9eead26291891c9de7352462cdee584678ad2fd66371d15a236ff678ff29f4b0d781db40f39b9e607590ab6589bc6eb31d91867a643fcbecb98c96bab5056c362247c2be370d798cb236ff4466246c8e9ff271eead5989abcd111568dbfc445731d6791723646e62f322e3ce3645c98c4450a4b1ba5a1c8e8ff4763629c7b206c379a548e8b90ad21cf6c388bdd3a186f314d8b91b7983bc9e222834d03bd34f6c392d2c0f657aac3bbfcfa22c93b0c57b2c3b95e8dbce1a07793997030be09729abec31b8eac55345))))
(br 90
(br 142
(br 146
(packet 6 7 8 0x46d7a81acc81c8ccf19e1869512624d7a10ad74ac6ed225654d670710a46ce6cf84cf4818ab4a891a7c558849c42aed2513ea550a53c46d57230ab54c1d96b1)
(br 131
(packet 7 8 10 0x33c1dc73a9aac54e62908478fa1fd369324eaf9ec6cab845d3769a48ab45e82055c9def69a9cac9895584837aac504fa67cadee19f0924e26eae6592757c6e7a2541dd569b047cb55624c479273baad722ac5d895559dd86f70af2b68f8d867cad5584cf7264915e4a8a94d895938ab5ad550933f99e2b447abccb55c6e7a33cc37b8cf30e5a09bba89b136ab9e97449ab6425f)
(packet 8 7 12 0x12d22e7fa2c8b97cb31568b8b125a49cbeab91d841972333c65c0d624dc67855dae7f0315628e9fd74c345c8def1119632c65d3dae13d8bd5c9ed4d6625aad1279e95a7d678cb27ad703ca4e7a0ad49cf4facf0cf9393f5ea062549b5894f0bd2caab478951cc88b5d3e48d5e6d12a254fa23d72cf9ee4c924c42bcdc7fb1c6398c9382067f91c34b35689b93712727b4cf51eab0853f8a4a16631712a47855a3c93047a4d5a24d0a955cb3cbf1b)))
(br 146
(br 127
(packet 7 7 12 0x3ee3f451572d17709023347aec9c54e3646d5219ea94acb4309536d3e854e37714468a1191fe0e67d4e133d1962550a10e9532c65a6d522ec4f60ea984867974419571f15e22d0ecb93ac465aae4f8fbaf88fcdc65a3f451973db88cb30d650a996cce8f21)
(packet 8 7 12 0x14149c46843a3cb1a3b3c2974193ada53c46d2cb286b26e6e4f5574784c1c43e7a156b2cb455da4b4ac64e5744fed6a9c0c20f034dd2e622074b1e659abc49d82c3a2c4456545608a2d1e6250432c65b06b2d709311ab1abcc6360cb60b5c83b0c32e3731908acc6c2be373d514658cbac94b61b04cf29f3193c5c839032b6da40eb25d4afa5b4b0144ee8f32ea73d2d227b7160d3c658cb4b69632c4b51e65cf4435965065b4b3edb427aab32c4decb1bae8a7a6f6911b9bd7607596b92d32c86d2c9688da7d834f11140c47cb55623e96c30ba1e6060993c99703ac8566360bdb7a1e0f032ba23e832da5a6e6323))
(br 150
(br 136
(packet 7 7 13 0x4dc34b95148d8d7918d7a09531821569b54c8d8731055a6d522ea611fe13649a3e62a9a08a9c8cff182428b39c446dae4d54cc6ba0fa6102ca5765984fa13a495cc9d3102475b2bb2c56d96b9939535c461dd6635d24e5c95ba284daa66341a5a1c6190d153aee042ae46d70b94cb0e6232c2b557230ab018a3ebb815cd2e4ef7)
(packet 8 9 12 0x10708f91a954d91f659215060f4b1314d90e132d7262879e87d4c44c6fa297072df3143cf6831b0d79094f2db0d4387fd2c27426512b94389b7fa340eab34382b73d4da1c98aad1f410774d9562cb31438ab0ff3ba6eaa06b399373d47b0e0e27d41121a79535dcaad3e7aff19e13f4b43c9c13261438cf16626c852fa1d1ab929e4f45be7b5315da5aa60ff4fb2e4cbe29e152d7adcf61f318dc8c46886a35962ecc31768d4a88488b61c64182578c28d3ec8c10e3a984fa84d067a1827f9f5091477f93718226eab4784a3426f0360a0e2ab07206c12068ba3b0e42f3))
(packet 8 9 13 0x9f43c3c8b9114fb5c304ab48d96255e63dc7bc9c4f50f3188d742ae0e4dd172349579c244d89b1374b8b898c9c609319988d2122764ec1b0c5c485ae5664f2365855e7b310af3cab45f50e0e73d2557ac11721822755e5ccf64e03ca6d967121ec1988ad576822b40fe9b24e8f5587543b2eb3238d9350cba59cc9ac7c2e429675a2a26831b484ac8955e94127e9a871a0b5e0640cad5664323799312628fbdc52c8babe6e15343a6c2a536b114ba2917aecf6631b057d148bbfd1a0fc3068b174f88f11e9f558cb11e48eb657156b0a9d0e32c15753a29874b7b8a72623068acb58c9e230d))))
(br 94
(br 132
(packet 8 8 12 0x8dd5c1566da69822bd32304973acd446d5e1568dc76d216735ab8f345ece09b29cd423c920a502b93aa140f659a64c233d3354860b5c609337da6c305ae1ff3319e60d4d36592661271db49f50b251079a830a84c792883a37650fb42a67257f8a59964ce0f358ba1c2af1d428a116627eaf1714d8bb2c2ac93a863b079abdc2863a1774b15b3507f50c760e2ec5da5d671761152ea1798838f335d5c4ce2e79d9d0f05dbce9a2ae0e49c7f0feff59c950a0bb99a7c948973f9764fcd44366a49c63a0cf6f31f64cd650d64cd772da5bfd8295)
(packet 8 9 14 0x48c26233cfa8543c942220b28587cd440e972543863c942748b94b21d764b1b13a216470f4a93d236237174fa547993391a2e0a14cc0c1d646f7aecd40feb327c4fc5d2a02a4af698dc5c998999853a31eba43c9fbac8d0f256b895495fec11722467faa4fa4445f23688ae446dfe3fd1b91941889f50a11b919531aea97f9f64a1f43052591892a82d72a6ff999d43887f89991c1c9189924ea71b4457246c1ee0e4cd498dc8c5052587c44fa8504da374f4291110a3dc8c29e7f9f4ea4c64b1b639250b998c1c83bfe674b438a7a1421456d0b4188b5c2e47d14f3e97d0b1d7b87f9e6972632523a43e6643c1568eda69e48e83073ccfa46c27e1f3320e5993e494c8d704d8ab359f5af23092ff92a144d85c53d8d8c74da6646035a85334b7f82632559c8ca594b09b8fde51aff3eb052b2d))
(br 86
(br 146
(packet 8 8 11 0xc31032a48f8c740ed65561d3441d871713a19f472674d309479389f0fa9b26659a2d52ff21215dacc266a42460bec85212755492711140d86c1059d055e11160aa5874520f09a5840d1fa6b0c578fb1831f61c5ca28fb2369f26747b887da3ec3a6bfe427908b6087722cf25cc1f516c14e808e7f4e8af9dc8f837a254f3560b0c1fe9a1e52921b1da28bcc766b09819350c13e8b2a7e7daebfd0ab12065480fe7b59c6c59e8a90c7c2673f11f1ba2cb5fe2071f1278f8699691d48d0781a744de0652e3e0ee7b91a0ea9127ae92da2b058640cacc7c0ff3781bcc23e77548853fbfc3fe5b070fe4b44dc7dfeb325a2529b8fb061295)
(br 142
(packet 8 8 12 0x13723f032a42ae373f242484f2444539272154b3c4b89730cda25c9592e6d8493712f097b92b45c5488d4b94f4de2e2061a5528d1e4a167c6e42550285572183819f5795c1e1220f0910790a7418f078493f07d83c853a55588506075720721444f335054b3e8a2e47d1169709325c8b5c855839319b4fb0958840845aac4b2d0a1558ab2860f097ba149696615296a6c3ed363ec3ed37034b726490a9498938b97e3695)
(packet 7 8 11 0x5c89758bcc7baa42c586968a6865858b04ef57a5c5c8bbce1335121a69276592712e4e89760ac47f8972ae9f8d8753041bcea97659e62e0b4cde3629c5dd4f1793d2c40e6a0c3a5c9d82b113a5ac93b0586f78894d2068f94d90933a09e430e06109a6cdc84a5ceab179d14a594542536426064244cd36ffab9178d9172c52104fd16551a65aff1379684a69b3781b0c2373781853c0d8226f034bc25e695)))
(br 74
(packet 8 9 14 0x84cf496c8c598bb4e92352d53250ab26630cabb08fb4ce9a1f6589874d26eb0a7b5d2e9b64230c1a5865d11f5c861d360640c4bd34ac8ab9f491cc49fc969b89909254a53512ebb969ed3a1ec14e9781ac41f49212c37916774bb5c8f83ec7cf65849f9ec2c26b3bd2e5aff25a206c73db0d521ccc48a72ed3c52e9e55e668d90316357207254cc31d2655c54b1cd31ba69ec06b4dcde064dd429784bcc7f81ad0ea9918f30cf918f394aa4ee1763ccff4d9f41335dbcd8626cbb12e53552777fd1453696137578bc263e063dbe624c64a29c98c96372309a937909f5ae14e61d3c90a6e621633784bce0655c3d93f0921c2ea06c30ff13ec336dcc27eae30cbb3d861cc509798cf1e6bbb99dd42c1)
(packet 8 9 12 0x7ba8461a4b2d24e26c47d374b928ff7d881ad73715e18f6b43c9d874512d91861cb43edfe49d87458892312396a1e4a8f2624fd1f27a14ba6cdcea2bf312e5631ba28ff30c55b5c3e95f3d968ac9d5611f699d344fe9b4513323f3fa6c94a68c3ac9035c84fd376d26654b5cca27f4da288195f4fe3f4d9297642f312393821e47339693326623a35d2754cce4721329239a93325b232421ec43e2d37319293322e9e88745d37310f39989ec6c9eccc93933a6d2e2e97a2b2c949034ce9a1972758a7a133a690391b5c5dbfe420bb468f72ac5c618c38b9fe30c61c5cff32d3429e4e49dee0b154c6c2ad0e30ee72732c468a13140d21a6a1c819173fd9610448e060fa7754d34156778191536b192858c0c798819f449d971758b5c13655d2d0e445ee2069b58b0e6ac1)))))))))))
(br 98
(br 124
(br 79
(br 96
(br 122
(packet 8 6 13 0x226415e7271521ff13abc8490a6b1b1692d31326b0514189c464e2d429e67358d8518ff8991395c541176b9ba565062727133aa82d6aa8726ebf79c6cbb4d10f4450e257472232354923087658f321d173752849d2332dbc4388b52cdcbb3d14689843bce8207badce428ed67fcce4e3ce360a343de75b052d062a14af399b2d1b91c341063dc84bf1322ad4e87088d2487a224462b3d4c87311546cb68753df4a244c79c8c4392321ccf3ccbb4f07390834a2d7e49d2346d4f43a9c26b138d91b0ab275183b21e1e1542c9ce42992d233eb22be5f908cf0c24c9dcd751847c8c9194af326f1b43cccca4548da5711041a8caa17f1b39895d643cd161fe365d8ad1446ebb21111b29232275d2ece56a121a7cd42b6a32af6993cf43cc3dd1e4e95821a1d6391ce60a9d)
(br 107
(packet 7 6 10 0x22e3d34a74434f184ac422c25c250e27a5acf386c256249c4ae4b1313da393d27b479393d95c26ae85212454f63fc4adfb1504696e571347a849a90d939279b9233ecee1f73748e7a23c3f54e21d1ef195c44485f652ca5c862e52c1fd3d51c549ec864651c4868e194ff370fe44515a3bc6560479864679c542b2652dc5c9191784c3666cb)
(br 82
(packet 7 6 11 0x57cf322a11abfa2a74a08bfa2c349ba6a9589d0e68d26e835f9a43d86d7887fcceae2349ba2c14f6d90c4c3dbdc1fa613d8673cd16873287bc2433a2c33db4799458b91789bf6560ce631e67323687087309ed7ea125604ba4a1b3305741a1b3d8b9371fa750ce870de4394ba3c5dfecb)
(packet 8 7 12 0x10d51c3d90d46d4d409a457e6a91d14478bf3d89646c33a3467c36e6a112b22f4b9e834cd491d06b624f49a3c444951b86844d574b1e63cd572b19e3cede1debf1b256518a112bafcd6364ba491717479cd5961942aeb6a3cac8da56fd22645e9611f3722e10aa7afaae573d8892111e10b3da395d4f5e7271e613750afe6a13746afe231b2b626a52e235b1354293788cf5e60b61ee5b31a3ca2a9357a3cace70911a0f7378891b02ea64eea14a85d83da85f72748c26b5749e9b1b5f9331273b88d96ca59de2226509509ec4dc8dd3cfe5148dc26b6ab0679ba364dd4591b2d0e5548f127559eccb2460a66524ea389d999de96a315710e4d482a1a7c4c2367321c7e9327b50884c951b0869ee972788afcd2ff))))
(br 121
(br 138
(packet 8 7 13 0x1731965a855a7b4f7ac8c6790528b231eaa4d64ff2b05aa1f5b918af11e7b0b6cb99d9c2c6221fd4210f330aba7cae120bf50a9f2b618811234ae9e8b2fdeaa7054d055f26b091634f8695b2724967b5f53c32e6649533af8aba7d8416349a58a74ceb64cd970d91839a84b12d34f08f8498753a6614eaba7d8656d72820475036b58d2446d0f739c9774245284e6b36fb984ed162325a58ab29ecb15665b5e46196518a358d24c0981869232968128ab1296a3a4d8410f45a4cf6662968714f4cd4b4ed8453c57d7d4b84c6ca7977a5d16571729e10f4fa08b9d04b19e8a6a7afb2d6abb793d4ad6b26a4f6d69593d17741a59b4a594953e6a09529aae82b527a55a96a31ea4aca0dac43d2d1f33b094105dd06e695d2e3627488924505612cf81222a6a7b6943a0488911a5946a90b5b586552ac68b27)
(br 132
(packet 8 7 12 0x43cac4d64e3994f43c6c8b8446af390ab3fd2e562833728237aae4e49c28d6137a22ab093cd6822accf1567f88cdd324ac8bc340fe41dac29285499f465a963a2c695996233758cf44f59613d88a8c5289ec449ece4cab17d8abaac4e6d64d69737105abc76562c4a0a1c8e941988f59ad5c5285e9dc54afce60a5cd6db1143cde375b196085c8ac63a162af1fa878d858c6c9ec748d8af65c5e1a26f2b35c46eb246c2d61aa19aa1ca5ab24f51db0c9d1f33)
(br 126
(packet 6 5 11 0x8b93128b179588babe473d22e35e1a35c519428f1458bc367208165c5c87a2ec322ed721a6bcc51d42845e7a30cee955d9054745662e95b0c32cac947498bb5cc333)
(packet 8 8 12 0x23b370f543cc44766e47421d7ef598c3c22f31506032711b51a4a2c63a2ae7aa8c294cab1868a0c360b331417a8b18e8203599bbd63613a4151f330acd3e4a9a94f8e9417ac064e4ac5fa1a0732a6b33788bd41eb3714b43cae22999050a1acc94a4c760327b4ad43d61e1276192622147272ed1a1cc80de457da439a350220c8511f2709323b2b57a548e8f58dafc4340a66d55a155eb15a888bd47aa1c266538b8ab94d62af11d9b8176a75fbd66229f1d59e670f0a5444f5be847ccc8ba3b01518a52222963b7d58c9d534509d4ccb595610e8d4ecf62e3d52b16b7ac062223d238288e9057ac8cad96749c5dad73144949a7886c15eb3313199a4e8e97d2b745918adc4488a2488a053b3d878081a5a148ecce2e93abc4dd6a49c17e6f5951bd63739))))
(br 141
(br 139
(packet 7 7 11 0x48662504b5a834f92bfc5483fd14a2a545a9459cac50a0ee8551abc5795f5af02a48acc2531525120af3faaeb1292ab949439575794c23a612de535790905fc0d7d0ecbb095995ccc9ba4e32e9e123a5d04a4ccdfe28499bfc50962cb2924dcffaaa8d4a32d4b1f60fe49cac7622533658713c4a6b11330ff6b44a8d5e4255f24f730cb84cdc2134b4289c94cfe14b4953d3cafa96accad0f15)
(packet 8 7 12 0xaca6eaf09d2d6b2f52de1ea4d55e53257874b93930f2b53a6f151ea5050e29644e8221612879a91510a212b188abe6f5b12e14c88ce64e1322fde2215633526e4764e49e27110935497e738484debf491599b8adcdc2f62b2bafc44958bda793993c4d0ecf1331eb8baf8a09fc3d99733087a49eaa7a789cbd47a856e72f55a94553d7c29490bd6634fbb8aa95b2254f3eabc2f4ca17b4f3e8a7aab5b57c742a4fa5a9335194f5fa42f59b8f517aa593c8c98a6a1eb759993129a2436929cce9e555312634fbb9212431d2824984cafe93351455f8a6c854b506630126a7a9355894d2b6939091d08ea169a485ea6789cceae504405774b04c85fc7613499a843da5312028f176fba2d6e4eff))
(br 101
(br 145
(packet 8 6 12 0x5155e20af554ce45167a4149ec5ec21373ed548bc4445e7a2ac998ed85532122e297171627d5594717a57cde3a15e4dd2ea3099ce4c223d32877a853eb6ab13326717b0c348b88730e5b998b105898ec711163aace4fb376b828c5e9fd0e992df170fe58e6f257fc543e89bc95fe14f589fc57d8dae28c51952d747bc421c9981b68aa12ba2c97528890449f4ff37085b78449f4ff3d7f87710e42c5c789fe890ee28a7f8877894c789dd6209ccf5e345449f55efd)
(packet 8 7 13 0xff9085be7b15a3c5c2a63a13d7fd15e20a98ecf6121af4d22e7f83f9963b6108b97aff1637f8caa3b0d9c4446bac63a162658b8671627f07f18e22504a3c464b637fcf62a2bc8e87f31818cfa7fb59110b58c7153fd8e7a1331d13db8c46b6ff90cdc09a8fb9ed6e222a68f217f9111fad726e514abbfe7a2aeff1feaf5d94527affa3c862f4b1618e8af4de1e106d711d9083bc75fa2bc57bf68a811629894d0bf45103410a184d2ec25ac426c2425faa59ec362f3324252e128786bc54132a99094b23a3f69f218acdc1627d23e2b450ce3e8b1444494b58c67d3f95257c55aef1a38a5a8e9ebf49e89ccf46baa5621459ebf503372ae2f2b))
(br 126
(br 149
(packet 8 8 10 0x22ef7131288af8288e94482c5d0214f3d22ef714e45dee7155d84a08a4c5d0222eab588b8d1c61dac2bd627d2c251d7dabc5ce34522e515119e899d7c99dac51e2f57898a09458bddc22e87a48a3c4e228138bc42d3472924f6af1740857d1e6e22357133455035f28a16babc4e671726255e262f488a275713d1de267093aba46292a708553cf533af887414abc4c439457b893abddca5915212f7509ce8e8f)
(packet 8 6 12 0xab88c843fc7fcf62228428e92d792c5c07fc852e7bb5939040c5d5f3d5d9153c450433bc64a3c642486ba7b2622af21496e61ef16bba38a115614b5735ebe143394f62e3c42f6e715a3c944785fd5ebe3c511a397717ba6d5e7b31a5c4c5f9450bf9b8c39ed1e221317bd145155f3d0f759b17375591316789d04869254e447a86276507b94d8651c3dafcb7cf62711a5c8c10b5721251e26bd0579dc2c6ae537f833d1c57cf6276b3d829ad42d5ee58d5c1da4c438f744efe0766744a85160a6ff26278c141febd13a7fabca69517f299175fd12204a0902af9ec4d7733))
(br 136
(br 149
(packet 7 7 9 0x42489a1cb1163611271579ec256255ca58559f6af3d89bc41f53d8487d5894b187154245491da3c86c2990bf8a91d908c32c456d86bf2b8fe28f0911d8a96b84cf50a1629ec24273579ec4de26715baba4e041abcf5e243c153091bd7c8789ecdc9ed7e729396d0e8f)
(br 145
(packet 7 6 11 0x14b472835b12149c283457b91393a16b6ab03dcd2a50f1a2c4c3fd2c14d0e17c4394def5b458f518c899fc89bdc49e2627b4bb3937bc82186ba24c7370f59cd9e835b55a8c1332729c1d54af74593d49c1875b44a8c3d54b139adcf48652c7aa4e430a756d0a5bb3a1c517161156bd06b6a5bdd568f16fbda8e15f371fc8adbc4867af7ad9274353da58a38f17bd146bc564a7b)
(packet 8 8 13 0x7896b2c6b37fc5428e8b0f1863f90e272b495533e436b3d8a3c2515126adc8428f1d84a427710929b1592a428909cdee8e1717889354d1430ccb3908ba4e8a22e93bdc86d61e2b596c2f0c6a392115f157f9fec73d51cdc495e2485761e339a49734e5f6176a4d1c19f4551ed35b93c4c1dd861e2a314709a383fa8ccf9081713dd6eda28ea328e0fefb579ee7b217f8a3d142ae7b092aa2134527aa6bc68f2516751e6a555479ec862616d51cdc1867f02acc2893fabd473d22a28f572d651de2af28e28e8957a8e8a51c90cf627258b86799c2ad9ea322e5a8b5ad8bd161b5cde2b7121a5662a2345a8a94edf4adc368b012262e618745b0dadee10d3dbfd7ebb0b0d8e4a4942a64b455e8b0c9531a6d1e4f4b)))
(br 146
(br 71
(packet 7 7 9 0x5d99f6b0bdb08b0dce2b4710ea3861dac7894bb0d1e4e2edff3314ba291d7b82a60af7b290514b43c5414daef7a4c8c2836b938bba382aeaef12f67b1314a1f626215ae133af8b5a396d0e24c51e2a51d13aba854e2aebb2bf2320a56527143458a84cd5cf12ae0b69521f02a184d1ce72b)
(packet 8 8 12 0x51c7da467b1335e9231572ece6622d6d724622abd2eb0ec2247051bcf69d16a0fab12568b8b189d5d0a0df131137bc8cf6ab0a3c56260ce89c5537292a3c9df605333aec1f5622a4bbab9ee66ff14a0a2549ddfe0ff9eccc505fe0fa8906744abde347899231e23c5131324d1649d1713b5708abc68e00ed12af78d1e2615ef1919ee96115a4c5c7f8456c6ff22ea544cdc225869326e2274db7ccc2d63a5249eac612162490e258a145851abd8a852c9d014e852889cf4fa14b2724f172670944d134978d1df611237c5c3dca7231ee6795719f4b9ec4d56a3))
(packet 8 7 11 0xee0892fabe2e9308ba4ed72724e30c49e029d3c6934705d51e2f4b18621af51ee12727adb0ed63ec8e9ec456928922a4dcfb8ed868e06bdae928b8bccc1e2c3ad8bd33e961ae7f0f755d17330af449579ec9ca5a4ecfb594b16b45cce2e13b451122621ed5e899ebc68f1302b6ab3ea26262630520b610f12760a576273d141aa95d89e3d7a2269d0f730ceeab11757a3a2b6ab089a155678cf4fab108aa674b8b8b120a56e26f13ea269207f8a9134ed6c809123f83b2264711243adaadeb23))))))))
(br 85
(br 121
(br 138
(br 149
(packet 6 6 12 0x169a59759189dac9050b9bd92e9b4f084d2eb60af4980e30549d869369a784450e9308fada4afd9fb5c111acd2cfe565271729653ed2149b4d3d27270286f7591eb3daf95941482a4c3fbd69ea7)
(packet 8 7 12 0x56e9ec729243d739c9259e8b996325b18531fc5293d88b0c3f4a6d70deb987ed169329a5c5c359395ce2e15944a3ac79f8529fc14d5ec707ace6b2a703d6fb29a58555eb39aca1e9f1b1394488d4f4fa0e2870a33e96a89638531fe2e45c9fd8453a2f3d10f1ac35b2d0e53d3d721634f27a27b5f53e92a78e91727e1ae965313f45e92890da56d473d1259e8a763d3dae1f440881b78f2a70b5b789c93d4e68367ad8ba846d2e1b414f69e877ac8c52846ac622088d36c3450a5c469a2bed7414497348c21d4687ac36303cd15122468d2eab0994a0bd6bb4ba4836abca5923519ac5169248c51d05ea282b5bd4a7671462d69351513739e94b3d48b91b4381f5266f06d2152653a1c477314e29d6211aa7438bb578539bc53a1dea531632c769317233161326f0d287c7d2e9248d4128b3d7a9ae9f27))
(br 158
(packet 8 8 11 0xa7379c4aba04c11029892b9c983070ee9c853d3b4ba2c5c3d511ad9172464769f5b9c917094a150f4f08742bd4b1c9d830f2624c65629d370a7b3cc6461974b247590c15284ad5e75aad162efd07fb783f87fabc76b6a5808758a4e535b87957149a287dab9c488cdc658af3054b4b8b88ee6c0ef359bd2c5d851d04238eeb14988d23cb7bd44e4b12bd5ca61b458a143b83be5cdea31313066af510a24c3066b7d4dcef5735dae4e2d3572be444085b5df4d737abce4305359bd2cb28ac9dca70f2988be9e56293abc9e5709)
(br 173
(packet 7 7 10 0x812971123aa58a7a2c8c223598e8af17d9ba1cabc7657090b99b93982860c34a7a648ea1337948b3953310877ad048e967415eb3991c3c0a39cbd56a4248494e95398f51237a9dc424ee95172b1a782c4ae7d0a61392d9fc9358946c7578bbabcacd3c63888cdd724449ca234d7aad4aca9c4a69e4d47a8c2bf623599bc250f1b)
(packet 8 9 12 0x4992b8bc94988853069eb915e08f4992b57ad6b31d11e4e69e5189cb1c2b2875ae2337a5bd44152527ea4c76d24fc7acc54130423a6549853579417aad6ba5044ed6491a233515da4bd491c16722ce3d47ac4696b50aca4e375d26a0b5a5a1e229d0779b82568f9bad6b31da2c9c8788bcc63621d6b9f8a707f57c5c7ea4c9290d4089949cfc8d90f1af3726f2746d264fc87a8b4f91e0d621faa286fa7c3c87c9c5769e53cf5939fb23b390f2ae474ab89cc769e9337c9c24f5da7c8cab9577ecae0a45c92a2f1b13193a2e45c3d50e5be6b7d468cb2961b0908d946622af2b8492b2562854b098bbf69729))))
(br 141
(br 128
(packet 8 8 11 0x137a2885988c1a781272751ad424eca22f4f65c863a5052723a29b119f85169b119b9945369657c65d16b32b8aae463a4a4dd253b82348f9bad63a08535a069e4545256a83a7f1d0cb3f92122b41add3e4651435b2c869270b588d16968516b358b79ae96a38babc2e687928a7d145a97a1f441e4a87c1cfd6224b4f24b4516a5969e2ca7192cfe4229f411454694932c9e96ff0f21827f538793048f5a923264276fa2651ab5246234564da8f5aa1e9625c919267f9dc46ad5462ee2d63b372bf45182518794cd2c6088d4e44eb04fa474c153854d54794cd3e42f5)
(br 93
(packet 7 7 10 0x939ea3d57b0945c7a83fcd5ff5b2568b8af182f54bc54578971093bc1ebe25c9ac1dfe06b57a14778b857a3c5785ec1ebf5baca547a95e1dd520931fd33077f9578b873264f50e67a8b93d4ef0712657bfeb7210f59a827ae413e9eab9ad4e5653513528ca52e1528f2522d4a27f0f594a5dff13)
(br 135
(packet 7 7 10 0x4241fc9643cc49893584931c1ac4aba9e95c844394f1328a4ad39848c71ea870faa70e62828754a9511af9395064622739474908b113f3994f3d673218e9f4848877aa4cb21eb390a749ac4212a9898a990a235f1315a90729e8758939272f590c8c7b5b)
(br 142
(packet 8 7 11 0x10ab91420e2b990a4c9fa6e12b53c4ebf1127e2433faabfc4868a2bcb914f4fcd6ff13f90a96bf2909bdb4fa29c9387758ad49a92baf91114a88d7e6f09ac8a915e88ad4478fd53d7e264247f212a91354de127b12684a8c398c71dd521ccff49a66435b051cdd6a16ca289765d8422ecb8aac44248bc555e45ccf93a8eb24449a9259fbfc214a5539154bd7e262235916a95a4caaa7e24e732927e4d537ae96b1274f9cd6e42592aeac8a325721499554df060fa992268522711af825d53132aa24e732194825ee73724ea791795d6410ab1a7c4e2a4b)
(packet 8 7 11 0x14b44c4852645c935eca48982bedb0744cfa57c3c5265a884d66beaf869231095781e6b30943d7dea21244ebaf522249841d5f4157eb30dbfd6c42488d2d133e884d2c549fa53d7c296971794890d7caf95f9c9452b289dae9b3514b8491189926fdad849c42c4cfb351139a92149a2f2913757909a9844cb560d6421d822ef5fa587f899f66b5b14f5c8cf1fcb52be49ea67d19e444ff17a5935149af9f62612f170a2a1d3ac1acc54b32b)))))
(br 149
(br 101
(packet 8 7 14 0x7ac5425cdf0909622a4b5c88495c88a2a8d57ac455c9607d25a5cdf05137a5ab24dc29eb98a95984d8c96870962c57229e53ec71543c8c424fd5167a25d378a91504452f0911184bf67b37b191d08e9fad782858c767b09ab8971093bd3c87b5c9c93d428fd4ba1e2e93084ddc3991e0fa3991eb511247c255e5711d90a1e57e12779b95f0849feeeaf839071d490d041662b4f09cc4488d2ebf094386f214772224152187d045495f90a6452c3f65288c3ebf096bd6c53549a78566c2bd8481fc1fed26f8ad3c1dc96b514a1327f5889b8a9abad271b0c263a141a28a2ae4ef4f28a516a61fa53a5a1e2ef7)
(br 71
(br 107
(packet 7 6 9 0x42448f0f15af849a2aa13c4db6907bbc6262849ece4f784d5c49d578989c90954c3caf8538a784d7cd7579ec4443c4e683134094a10949d5d772ae27a93446130fa994b594a588ed954140a225121e2233d539f6befd)
(packet 8 7 13 0x23a2ee92c768b2724a88c544d50e899ea44eae56cabbdc2f67305141849824e55f7aaaf3d83939888bb939adc8c9e9119c83ebde8b5321229e275f7ec3c214f23de3a92824749a2c4c7a93589c3c4d572a28f59ec9d821f444e8a5ac9c6193d9387d8993d7ac3e7212792c1d1128a214ff137895b4449327260887889f492af47b87ba864a88c744294ba089c8e3577887f2f2afbc64a21c10e6f3b86f42d258244c8788cf6124441e35b57887889f44f54543a4dfa7520a1ef4d4457210f93c255e41c3f5125654e06dbe94e0eb912eafaf92724f5320f5f13d839138894437a97011ea1fc795e8f12231536d6586bb))
(br 131
(br 66
(packet 8 7 12 0x52c5e89cd5e2729123a58a0ce40df6ba2bd6275b14d3e95343bdc2ea506d30f7a8f51693ecd45d662b4daeaf3d049e2257e135ba5927139abca4a2a821fc438fe4e9f4b257d775b898c328b6b1112f4faf10b25a6ae379390389acb35788c24918a9b0e8a0faa79c8aba735f272504f35384c3e7a21c5daa4928bcc26ae7d7bdf44d50920345a9837c9cabc5c7e911878f53c443c3e8a1fc849cc3c6f2afabd4e7a93)
(br 76
(packet 6 6 8 0x732a72713d399214f64f5721214e3fc863a20449a9c61893399ddfaa1055ab93d58884df62690c44b590533d6a0fb3d2b689a7b3987846c4c25ca99fcab3d848aacdc8ead43e95493296949e642f5)
(packet 8 7 14 0x44c80846c25139a8879edf43b8f7157bcc4cfe274fd43a841059adf53a22c9d2fa424927d9ebd41eab2cc461ce60a101a9c9e4a254529e68a15789a032513110157ce60a203279290fa2a76fa49494aa430e1e494c34ece4368fef15e8f12bc3de2659642404f7a2c94f5a69653dc3deae594f7a2c24aba6e2036b9f8aad5c93a2c863a212870a75061e2a4a0889b59e6422a443a944b9527d15936a3612f51862a50e274febd0fe54c6195384d6d0e08dbec462eaf1e20f26f939578b9091e34515e079bebc6135728a4e6130fa9a4e7a45c618abc4cfe43af43f825cfb654389eca62eaf11d928abcf6122c33d8ba4dfa71)))
(packet 8 7 13 0x15e1bd3a4252e5111156d5e7d123b18829ef63b594b2725dcf43bbdeaf1715789abe44cf78b9151af173dcaf8971ef17abc4ed60f78e9442e5ee3dcc3abc5d02227659188aa354b17dafa7e43c78d7ec622a973f6d629c09731df6122d709789aeaf3d2ae29eb649c84cf4aba4f5bbec4e228516a849272d48b8d74a613574294b0f76b8f71eed740df41dc81be83eac481aba15fa57c8aac49e9278ac84548414289ed5d270eec335d6210242a9c7ea5e277d88a64a29ee2e62e0b73d159b19591333d379de1249c4e6bf3d27a43a4e56e277d88853c3d27247457a913226b921e2c48b88da7bde127712e4864e56e271121e4852e5164ef5b5893c4446835cf4f73ec2407d16a8d3b92e6b84a275f162899399e8b927a4f572777bc5eaec1))))
(br 145
(br 101
(packet 7 7 11 0x1071179ebf4f522a4569e139adc84132970a32c4fa7f9bc56c71d021d73417f843d069e28c87283397a94b097099a5c1e9f3515d7ace6430120a53c92c36964dc92a9e494b3a2ea3a59ac28c9cd2e835b8a84f6c71110e9b93d2727d35939a5d6e42d727a139bad543bcf6de16f429fe9e2829cb1c02fa8e72f5a08a9a7c1c549419cb5eb70f)
(br 131
(packet 7 8 13 0xbd3ed94a5d6c1e492a8cfd5eb0c89953078b0d37a2a973db782b345b7d06b6af15b4f642f5088d1425c61a4b8ba2d7ca2a725153988d4dee48490a23454e448452a234593a7259adc749c88ea8369146adce64e4749c88ec9e9e2736da5bd6430113d9c93da98223317bd14272a7aad4c60a420df270fe2f50f6fb2d3f162528996590c9c9087ab0454c868b4f28a13d7aa1ede44c5bedaf59cd06b70f)
(br 81
(packet 8 7 12 0x26e44d3d87d948a9ae2bef78ec949391744c3aa02c3c290f3f43bc744390510a54cf42a60a7761af43b93d3e89e9f50a4054244c9e9f512afb29151153594b899fc30a893ebdc44e4e4153d20a2c3858eddebb5ba488ad042f6ce4566e7f1418aa1f6f13710182a272710e21c3eba45444c29d9d0e6bc3e835b7ace47b84353d6bd7c6b88ac96be28b6f8bcdcd61417aa4f01a594b0f7b396f9bb0c870d61ddef5fc588aa72455ae871275566f7922635dea11c9e86ba248610d0b370f552c876743d06b711)
(packet 8 7 11 0x4f4f52923f67af72024443de231d9ecfc0b593d75ea10a49cea49d16a718630dee939dc9e8a2c9d0f42a1e224e5414f49ca7a757ed6c127add75ea10b49454a4b064a23b657e857cdc4de2b011eed722a27b156bc9427f257b8f7bd93928b272cf41addfe227b22a10f158887ac547a8fab59c89ebd46187d43bf44c5ef11879133c427b0fa29e3112267b95b4468a2bb5b5a8851eac187ce426f1db0861a0489c467afd3a93d1521ef0f42ce47b88543c549e91d1e33db4c95ae8f))))
(br 137
(packet 8 8 11 0x9c92135e7b6b27a5dc5c6b9050de28daf6b9c8a367d6c9295b496ae445211217e87fb0e231d047d05ae57d255da26e657d5d23b251fa3fe22aed6e7a14321037a164af726a54c3c929114288f243119aaec56e421420a67b57c8576ff83cfc8e87da094243c4bd5c9ca4ef50ff5d9ed825bc3d6435b28a9c8579eaa94e6431d06fb5894a16bf0f06b25ebe8b9251eb217faee0f4f1867aa521ee3d642cfb5890cf4b5947298b8909fe4f62e971574b9577f9ec48490bfd174b84f533212af173fc1c1fa8924b07af8fd41dfe8f5d88b9ac57857a8c214df57b5c942af31449319ebf5af4b)
(packet 8 9 12 0x4f4a7c05ff212a64860248484c5494bf490c05ff3710d7a90dab8a954e4a0b59dcaef78889aa3c84cf60e55c5354dae14c2a61a5cea6770770ee7b588cf5185f4a71507fdae1b45b088f0b547a8deb111357f8888a9c456b4526a92a76fa5ec1e032725228d86849112e449e22772bc3f492d3e521113bae4af07eae4ee819ed5c5ad1190c1d7627a2f652fd142089578ef4935a8c8a8fd948a309ea127994bf6decb6b88895f45139b78af908cf93a8c6ba5290b2c7f87157c1e0317))))))
(br 97
(br 121
(br 147
(packet 8 6 12 0x29c5494eb91419ea0b3314e2f6c205190f618ad25720d6879b851502770eea30ee4a496a709d14e2755f3d2ba1ee6fb1020de5301e2b9ad4e2225317a9e93db486f829ad1e29c4de1277146bd1092babdf633c9999e28ab12ba0c2b833e6e37ab89b88e5d15e226b45dac92820d5f25a2961080a76e7458892528f6113792af411e8551851a3d174acf6125144ed842a69b11125a293d2f6c34927a526524f44453b25a28889129d17b491173697b3db0dce2b4b10a2aea5ccc42cf6125356911e1ad7b598a89d27a2ef4728f4f8a9b452f0e4f6d733105147bbc569a52c5650e47a841dabd3ab5b0888a02cf4cc67a134b0b184cf66e2bc276b29e9334f4f30728249697172d2125b4abeb2534a3ae761a5c568b2b)
(br 135
(packet 5 5 6 0x45d07330b141dac8281bd4f0599aec4de3a51d3727e29ea1a3dce52fb)
(packet 8 7 11 0x29618ba3d2d731126613d99a55761429d052d268b332922e4a5a7ca69628b39088e2d0e2537745d2e571704f4af57358428b5479573dc76b64a456e3a94a8df617a86c96664cc1ad3d99aec4f5722be1a4f443542a594d2e2e1378e9cd3315e0e3458eaa42851e7e8a7252b19ece4579114789911eaf0b128f1133a2ea59e850d1c51d73110ee43850d5e53177ed2e5709061e9a812c258652888fbaccfc889423d42ecfd0e296a1159529433f47b5c8290539899d6423f0eafb085a5427a92e9ea72521428b29b2958899d84a694d7a97b45ac9592ab451637b9e9591eb290bd5887ad36034513a566222d6e761a5d1e5624b630fbb98a394d1c4f577330ba529014453a4f452889acd266629ea1526534b15f51ef615f5f9984a92c888672755e830fe8b16aa484ed662287a5cae2f15)))
(br 131
(br 149
(br 71
(packet 7 8 11 0xf50ceaf1577e85aa667219de30515714b77ad8abbc68e274af31c4c788b2c4d4228f334156a13d84c9c88bc54a8b08ed5c49bf45e9fb390a2dac5ed4e82474bbcf66f272261579ed1d5ef13a939113a3ccc415fa4f4afbf67222473102a778d5c82ad727339ac4452710f80926444f144caf57bb8751599c8fd3c69a5d0789fb1350a06be1fb3d252789093cc4e8ebb)
(br 66
(packet 7 6 9 0x2634d1fa4c69a2d7314e93314253bf5e213b6994819cd68709622e814a443bc4d6a7bec4c254a93b9262a43386d549ad0e176771027310e9d0670ea1cd0e3d35a4d5e155a9ce42a612789b426329af90916345088e1eaa4ba9c3c498aacc45562f610eaf1abbf54f3d)
(packet 8 6 13 0x1475f90e8b14e1e2b127a789aea61ac1ae434739a4c4a8a683c6af3d17740c86534739828abc1ba841cd5e51418c6e6b50aec0f2373588139840a742c8962ecc67350a554e095369fa73142f10e64f502a94389d03addceea92bc2c97e3b9cc178789248e51436a044e55257338a93f5090ae17964e66b17e52939588204cef12a65368e735792c3392106d9e85190aa4eebb49821e4e9317e9d04d0e65d3b88e29b4747419e9321c7b3d888909d4877aaa44991d3f68e1e3173b8fd438471267736833d351d67a8516711114ea3a20ab554c2754f0f9c82ed7210ebd87cf61206743858cf527392edfa1fb291ea9d0b2164e62a4ce871724745c9dc4fc5dd1e3aa11ea2cab937938774a45d8bb9f8b4cf64f5b2b894bf41dc571e9292794d39cf6ee1ea4f11d2c9525dcfc2ec958eaab57a3a4e4299)))
(br 93
(packet 6 9 8 0x6e224a7470fd4d5022041b6524e95d0aa72b63c4ff9f93525309129878bd849e68e8f0278891b9ec9395789a3dfe1c4555fa1dcaf4ac842846e5396947c4e8e10aaba9c20b6f26357c59de2f33)
(packet 8 7 13 0x47a8c43c843d57a90ccc24221e73234e8851394090aa709940853a650b238e96411e85a2a42506724e66667043ce64e3fe420af9e9e3210fda3ce47e894d56431d89878d148ece447642788a3202a126616a7d2eabe73650af54bd646752122c6aa78a4215f21808112a94cc4e8be8eaf8983f5423c55f2117b90c8c4364e4a6262a48f15210e65519dcaf9191333ce47e8af909451433915f210fd3b8a157966471d13a3d6421eabd105a6c866701ad9ec485ea1527711e6f16290b3c4e8774868e6bb5ab62fc872026b28a23c87a3c449993d10f43c868ef50bf4c84ece47ac860228aa93ad6e4621c9f95c9ea3af74cc4a4f116943c8e3c4cf6fa383c54a572663c68e6747dac485ea3d49499e723dc8f8ed6e268b)))
(br 126
(br 149
(packet 8 7 12 0xaf132770ff1721c4c9634462ea71764c8fb6b0fe0b29d579471459ccf54f570872a6938b88ad1eb622ca7a4ca1057d7caea717b242bb29f2913d1ed6226176774186345a8427b479486b13a64102b12ecf19e8f117678d1e421e31722e5d90e0a93ab99c27b776b844cea2227d24daf779f84094228489a055ea70514e8067a6ae626a14088b52b5ebe4453d263051333ed7c35913444fa4452777ab957424a2c540ee675094d142bd8a86721e234b176788bb53c4e8e8f)
(packet 8 8 12 0x53d327f5d8b929f2945d5c4459e4951114a94d24d6a3145a3850a769e284508ff142bfaacfc17347789152ec176594ebc55f3d908ff28ef12965d94cb5878d1e96bf1e23c56213b472ed5f3d9295b52ca59e34728ea689c90b551634b88cf663130d7519ee0a3a5d262e2ec8ea275b089aedff5710e11d7f99eae7ba788b9945ac6bbfe2629e2f570a512abb6ba1e2ee2e9311740abe7a48482c74a38d7ad9472426ba5bfca59579e947173bccc27313474f62fc51c9ece4eb5b0a30bf899ed434bb295b43e2323))
(br 136
(br 61
(packet 7 7 12 0x13da3c843c53fb5857d1501a596128b3d0b5dbe7b158e9391ff5b1459e93d9ca3b6b90bec09db9d164a48576274b097b1580c9c264f79c9217f8495e2ff9f8ad99e6bdae4e48454bfc16243cf64af12121ff3d9080fb2144cf4bd285e25906721c4f5fe4590bd68f1313a4795b1fc8f2b93d2768e09bc56026bd6c4e515bda4ea5d1d7a3161f6b7150a38ab5d0f23)
(br 81
(packet 7 7 11 0x1270f19ed1c2e8454fe2744e594cc8c5deb69f8a5242495e34d0675ca64788f122d6e8e1fd1721c474b243d6e468b1e28b9230fe5cd171711e33c8f45c9e034b1018b9351637f9e252e2725a389ec3e7e0ff1d0936b818d62d74286324c4ea64fe2746543cf427b63879216ba2480842965218e9de6efb)
(packet 8 7 13 0x1135786b176815390f43a7448cbb5390e49c4aed249d6b1523a2fd6b21b08b510f0cb0942a9c9589ea1612875c9131135da0dfe9919e4f4f54394e4dd6b10f549772b0f15e90f9eac5261e2b1098cad623c6265d0cf58c7542294959fe7f11d4587f7f83fc541fe6f1d02f6827f52cf4ab091371732b3f92b8787bc7453cf612163379ca142da1e1cc937f890cac1de42732570f9baa4988a5cadea24c2fd061ac959dcfe27226cf8ead5326724642453bc48494e42453bc4a27f9584ec046bc8c5793a2846d1069d10624e67a6d2d6b2b438a2a74b7a1ab51ea5dca2d1ca59b67b0924e21e7a1579ecacbb53bc6268f)))
(br 146
(br 71
(packet 7 7 11 0x10117ad71e3130acc24ea454ce295ae80c9c06e7520e4e1e449d5f3d8989d1b438942a5052c24ea41abe967b10a225428b1e24f5051475088aa84ce80d2e4e49c78cf626bb0a584a822d515127094c85295e89789152665ec248092751eb21b6134b14794c4d432b)
(packet 8 7 14 0x5e95795c2421d155ea7444d76ff0fbc98181abcae3a1432b5ec2652242932422f4b53faedfe67051d7b13848a594b7dcdce6121b9a4c3faedfe1fc874e9ec7893a15f394492121a49c2f5523db0924ee1ef3d49c7893a0af7899d123c57f47898a39ac6ba2f1317e3de932306f4dd2735819d55a3dbe276b458d712b0106b033a245da2d362e142678993d1133e99e7228e7711342cf5aef108b5f9ae9da58d71af3f0d78a8671fc5fd2de3472deb1889ac7497894914a6b0bf509e347a5c5c596724e4909e277b09659ecdc52e2e514b128b017f90117ea1089dc67a6469af10893393f2136b212605458edcceeffa3c9df6a3))
(packet 8 8 12 0x8bc4c21e927ac8c475ee27a4366f1d05ed853d37c9cd64cc23e7a1fc8f44d1c274ab9be6627423bc68e7b89dac2750d8e91d4d4414ce4343bc14df6b938f115737882a24678df3d93daca093d9496b1123aabcbd78d1e261297ab5c5e9eb05149c289087d789d493e567a7ac4c938bd3d62b0191d6c6b850b5eee2da891295797b3da384e8f13a8f1275168714735b5e465253d28f7322a5553799832cf68e3c478d26466b8bd2c9fa4e4debe24e2e1e244e3a29d3aa11e226a2863a594ed268efb))))))
(br 103
(br 122
(packet 8 6 12 0x90ccc2133d27b059392127a1395acc60a20e6f279988498283147938b30b4ace73272dc4cf76b14289939067267559cc4e42033a8ed7390a35a419d467b9cc4e4f5b05ac862228d0114733839111322ccf74718e949214a4f7398993d10929ab598c4483a230108745880a2d424a494c248494d5ac4546f393d2c11579a757213f29b4779c55051559bc856a242a692142622b94b893840b0627450c193822b4760d16266922a8291141e4244507898f31e6485166716a2d5e6205830593ae426715798a3cce0e4448f9f8f35355306b608b9bcd176993a1d4f2b)
(br 92
(br 121
(packet 7 6 10 0x93aa40d6370a15ad663687043a866683905292276234b93a2c0a15892c8aa1d1627a8513da39055aa9f159594914f42ac6362c46b16235a850593a9c9382d66e8aaa4459114ecf50e0bb1d10154d14fd01a50e33ad543154a898ccc53e2b2b0d64c4e242447602b595c9e0a93)
(packet 8 6 12 0x11348493882a2e2e28626a709390c1c52c89c869a297219ec443fc4c50b13ad89bbee228382d51ea114e096851fa5d1fb594bac4838971fa25d0ab1a7c4c1fd2e27e9ba5e221334f0d75713a970fb3daa527218dc748b917ab893c562249d218389bc45f6454608935aa545366f4b14fa29119bac44cc8637010675089ec2505ab850b0425a14456b22caa19a9ae36163570b2296abc6c96454fb2c62c6af09319fc408674cc862244c89c5410b1333a8490a0b5708a982a1ac9592bf139ac6c08558a428b50c1c9089ec24aac86ca13f8da4f134856b1153843cf5210a7152b543a431b1e22144856a8b438484de3b93c1d272b))
(br 127
(packet 8 6 12 0x8f1113ea8e966b22222287909132227d929ec0a9a2c4499c264afb2664c409e6ea31627b1425185fc24f711a584b92126f154cc45f62fc49562889f428d7a284a30d20cea3849ee234b13d8a849c9622fba3a0c479074ccf64cc9bc45f6093d4e6a0508775a8eeae93c1afca4a628890734c4c2d2a949c86371d24222f118a921223153d8a5cdd217d890c744988751c94266ae2fd4b5495f476433124a2cca97d94b3e857eaf252431d5ad163701)
(br 132
(br 57
(packet 6 6 7 0x52c88acc297113aaa4444ea2229959849aa5e6fb1252a4f3a5c9c888a95e8a92d6961324d53749c863a126a929e5fa9de71b)
(packet 8 7 12 0xb11621628b6091b4ca9c1bca75883ccd51d26a1ede33d9391d2d652e4e95bc51b258a316660a6446d4e1e66551ac6928513d51882bcd5213d9ca8c4790aa978846d669913978907639078da8d62bd11b49c8da9de628de293296264a5bcc45e96a31267988bd2d476323b2705b51a3e6e26ea3058d263b27257138d91b0a758cac7da2e29cb195d8d2778c445a8a72d53246c2893179a3d5216c9c9134ae8e23cbf928bf17ec19a9747d8938d91b2376579c354218e18efb92ccc51e4a51e73132972705099de2060c9cdaa747cacac89924c428afcac4e8d1e70d9ac6e9244c496b34b0f1acc6c498934c8a147cac3c67a2c60e7e84ad428f92d1d7a18f4708f929e64e4f37dcdca5c9c28ebe5e89acdde71b0a7589522927891f155e84b953370fef19ecae2287))
(packet 7 6 10 0x4c88da9d820a73384b28d06c7589552a4838839fe36b15e88b94b305ee51e4f451529393f3f48ed154e4e45f8b496c6395a9eb71b889112234b29646eba41d1ba7ce463a9e1ecc73a88f13a4788fb99ee9631df74711e51d1b2d823d4e5b3192929e25ca6a9ebf1b25cad0f13)))))
(br 82
(br 121
(br 138
(br 136
(packet 6 5 8 0x27f1d9391d9ad24b49452c3279fc9451d0e5f97b2c3474feb245c5f92cb69fa87a5cac9187f22f23aa90f23a9d1473f925919098bd8415f1791d151b3d)
(packet 8 7 13 0x1690a7919494f64e1bc36a1e66f532c31a9eabcc21966d21d728d15da4828d7b3d938af13da49fe570511a2c8da12649cf69d5255e124939cc49cd72ea757a43484ca59612643ccc46cba4ea65ea790f2414104daa73892709ea9cff2310e132a73cccdea8118e49c339149219ce20f23d8469b441aa4e2811262250e4942391b2908d30d24e2c75789499c45b1c63abc638b94acce8765ac49185251b4f9997631d0d2560791954e8191cf5eac124a435ea4a4564cf5f08394a1e9e0bf94b1c4c95d94a4c8e9591edaf5f08b3ed5d94a1e7e1fa8724e99b1c7a8fb608cbae8b4d3dfb29a39611821feda51ec32b10960c366a21aaf10d5787eb5edaaca1c33853994e2b12564ac45e36798eafe92a1))
(br 132
(br 67
(packet 7 6 12 0x9a46c4646d29152146a911cc4e28892b2568b09bcd6362360bd429ce654851ce72b127829ae621953d8884599c549c562930c22670d548a988893a665358abc1cd7e30a1a18e5766f472524ae8e732523192b39d2dfaa114b94a2e24e5645c47d2e66cb)
(packet 8 7 13 0x13351c9bc7499c5c659bc22ebb3f87ac6c46aed4e29cde32c284febb2a52632ca59763da846f4f0a7aee2e050d2e2ebb86824e2e53c8bd2e530d2364a6962f68e2234b4185893d26655f91b050c34fe41499c35166123658e8e414a199aed4e46c22e666128e2366549aa58e4b1121fc930675487d254c379588bb08f31847cccf66150845e7a2ee8f2914b47cac5494218454b1ee22840c74b8b892639e6c33338abc388c709ea5afe6e2bc5fa9d378d93720a51c525fac15fd5c18359a2aa45f84f68e4b57d2e567323a416ba15f5da5935262bd15e37c766641463c94a4a4b5da38af08f2c5262c55e953067b27))
(packet 8 8 12 0x11708d8ec9c3797b310f2811314951b1124a868af11d32a4d624948da67170bf7ac3e62474939e486a044987b21c7d57ac432e4b3110faac468aa91054590e2ee8a1528b7a8a721c888c729caea66879abd6363d482d748784eda60b3d93b044a63628e2e45e222d23c9c410f1b5783d18e7965ac4c11254443ccc57a1168f65d2c9e29298af492a624151ecb23a35cbfa4888d2c43a8ebf98a84c2129a7b2c2bc5fa86ca88c8c9b85fa9e6221ca794c6c828bfa5cace64cc5f8bf8da9c9e93350c5d76fd)))
(br 127
(br 93
(packet 8 6 12 0x8d11733860932793585797a79204a6970bf17f6b4c92124311226fd3392165a0c8991b28f13b7913338831470bd94d2ed6538b9fc22a7f3f57a485966f01fe2265c55211963f4cb94d2e2e30457bf4284976095708950c85fa6709eabe2e2bc9d9087ecf409ea17ec84ff07998abd2531060ca52e3d4ff55061838ab99c57a67173f850d3c509eb55067b2a9f334bc863663133908a0c6c7e93384c1ce26583f484c1e673d1fabf24e658fd2ab079993f2834f14f3fccc5060f5b8dc8532930af9984bc6c0a7574bccebe0c3251262bc9390ccc1851b9289799d7cea126659bc24c83abe6641d1d8dc26522424549ec246586150861aac847b1d0934ba744cd264840f6926150bf5327b)
(packet 8 8 13 0x4845791e2f4af1bd474b0af9089ec1d11a58578799ec84578af90bf6267b32c88849a8cf10bd44a7b0992bec998af7d89fbed4b2968bc2428c9ebee6f158880afa5c867b0924a49c5415f4b90857d2e2b1765851af45791e51c445789082fab95e678989093d848bf4cc46967b14628e22fb24258c7dd2e2a09ec555f4b8bb2e8e830af23c4999dfa53d098387ed5c8a8aba6643471659e9fb3309990a1288899c845095f137ed6cf627aa917e133272c547090a2c84518a3b1cf66f117d9070ce931574b94528b5749afca2a7e4c4c62a4a2c1c94a66973dc4c4fcea4fd324fe525545952f4f99c863624c2a4a38acf449a462355f2165c7411398bf69612f132427ed2cf64f40934f547378a8a34fe43117d9171124393749c8428e8ea5824ccea31474b9b8a391c5596d7))
(br 139
(br 73
(packet 7 7 10 0x4267b112d64f5763c478c1455e12a2cf656fd078d1c2bcd79bc45f6a30af5d85d9e21e3457ea265707109a08fda28fd1fb410e345ab945a78a0d3ca7a6f1d0fda9ab32b8a8bb1acaccae671b1099e87e8549c521a2c74be3f52111b90d169e09795d141429795994b9439334844ce42a9252a7a6e958a3d842a6c35999c55aecb)
(br 49
(packet 8 7 12 0x14b14591bf492a62f707db5d47151e2456da869344c87f132264ff4f21e8753899129a78998e9942974f7ecad2e053d05457ecac4dd454bc7421af148438ac6fdabaee0e46c8dc1c7e9738acac8e84088d1b29e7bcadfa9703fb051a425078e8831ef2b7eaeccea114b11dabaee424361251de21e32b05da5eaf071112790f4392b2ed2f1b12b78853c6c4ad02bba799dfa1078ec6d46af2424ad162472128e91c55461028357857d2d2b35d0ecb)
(packet 7 7 12 0x1fc4ea8c95c1c3ca565da822e5e2fd0e2a99334593329f2b1214cc96bb4bb2c8382cbf63615333bf41fc425329795c1c2652e87c6c7da8d7a1ac41cd62a72b8dbf47da8d5e10735d2cfb46c3c60e35d322430728d172310946c2bcfe4adfa6735d4c7d8f1958b33389ed2c84cae0e51a364b88819457c1d2c32ccc7e8c28ad1c2b9530fd4f6123047ea06a7334bcac4544f572fd99b5d9687)))
(br 145
(packet 8 7 12 0x7ea5c479460c2977e8549c430bf4f1839ac4748ed8495ca642f5075ac846c7499c1d4643c2a62ad7478fd5043f69e2b22a69f156bccd2ecb1633c457d2e0e5bc9994e3623d073f54b11e3c4fd0f15ed1452d63a0c860f2b11ed735829d82f50c18890f09760c85eb0720ea34585169625e421727d8acac8883c8da434a3a66c7308cc518c7929f62ad765a1c78925828f14860e2433d1e3258891144dfa222a9142fd24288911348bf50a6431e2a99a36bd1fa99814d8f5f8dabc578486c2c722a20b4f7ea5e66cb8e91524e788a38ac447882bca74926e2c58ecb8ac95ae7b)
(packet 7 7 10 0x1e2a7c1498a9f0f15e6583b2bd770710e21e660a393c545094709928f12de35c43d167b1543e22fb0e623b21888af1734f2eca2bc4789cdfa3c46bbf45562a8488acf6222bdfa6b478fd1e2399762e6734cc842a484bc55e4247891d92a135539d5c2a55f338392102e517154399d972b)))))
(br 88
(br 127
(br 61
(packet 8 6 12 0x28c7ea4aaf0b34a92f010c210aa33e88510a51a344ce369757c740ef2551b5c9f88ecf6de31c1f73750abeb64243f6272524aa5c868e1827725c476367eabe6643486c8c15f477ec844260e4cdfb1d10a4a86150c96e2751fa25cda3f43ac250a226fb304cb6b84ce3a26689a38a7091334de4a47636fb57ca43f66644488bec57b2c83a22213074467a53d297e8789274ce12fb929d68e24aa36b890892c345ca362afb123519527d80a1c26284a1c8aae51a146c1196a90d7109abcd6ba853e9477e865c8432c4552ea13093d1664567a2d42ae4145094295d549f63a99)
(packet 8 7 12 0x28aa1196599fc16665a64fa83083c5e02426364fd1b7da5c4b925518a3051c5cd7574291528c28ceb073f57a48ca38a59fe46a3659bc4047e99c242afa59272434b80c1cd64442984f693470ea285af331981ae7f19cde22a37d95317aa917a852662674fa983ed2647158d921107151060cd474b11592d4c909471473d13d909fb29a5c5c98c6c4851580c8d968720e1dcb2b5d1127a90811cb0d74ff1523b219bb2df6083bf4e3830994bc84145326715254e7e099aead4988999fc863a53ca9cfe2a21c54e2e7da2c063693))
(br 121
(br 87
(br 73
(packet 7 6 10 0x145b98a7ad81dd6d1214f8aca57f1b1278e8a70fa1756b598a838c2453e2a55cae1e46d0da851da9e5245418c76855c9492d428b7725a9c29a6d538a729f17acd56372b08d85b17d03179c8b4c5539958d79f85ca1e664745729f1b053cbe858aae64efb)
(packet 8 6 13 0x615088d3f96c448a92665b3b94f1338da575714b918a7ce63695ddc9595c658a589529a8d8aca657473f87dc9ca6a3a31eb223b0d11d3bb1ebe32e8f330a7a2cad064b05a8ba3b1c62a424a2d363646c85518b923a6107f30c2495a0c5c91d9c8718496a8550891b2c8b885234ef1b10ab901fe562d9862a29dfa4ac456562dd156a814a98c2b3332964e44cca723a7c6c938a72069e22b4514eb915e8f2b2585329ea3caca32d838c5488c247e9479990d45d029565a1c1731528e56c8ab1e667d1118abec93a6631e8f09518428db150bf8a9840c2779c8b999c25427b))
(br 107
(packet 7 7 9 0x23ac71598eaa442946c106b4cdf64a65651c4467b3745c51cf727518ad9fca3ccc5649ed56671727a5c8a994cac2157227afb9498f2749c249588712e920ff2b508891f6c721a4487db1e22851f63eccaa1518fb2534705ca8df7271961fca6a1df7330a7a6a7a5350594cad2715)
(packet 8 9 11 0x24ea322e93a4c1ec7f5193d56c428ff4949c7488893127378e82149338a9caf1b2b249451af68e1dc4ce3aa392d2749b1c50937889474454e28e7f117253399bb2c93a8f6549850d1c9ec443c8449f43c90b0d3193d067229c486a14da9332851446dfa2367136d3e5293444ad95d7dd1d8e8711628d0e0ee93264445474b2784c5428b142a330888a1c24cce4c50e4c511278f4259314392b1aa850a444a10a14593d428a4a8a4ae7a8588a9c638c208b42a9c96938a106542c450ea311b3e9314f64e1c41e8ca8742a4e12047ada8c32e9e474a612d4251442a254653d1b1474290f33169a7c9d26c708b3692615c358532565745a1ca7a669e92353e564b42a9e2ab9)))
(br 139
(br 67
(packet 7 7 13 0xc11fabd1f63c6571115f1fb53958598516c29ec44d74b15f2bc999c8495e4248490942d16223c424ccf09102af9590d1e24f62684c451707051e9711088c0696b9458a3c45f6a326608d2f613153394d3f42a6af33c447e932554ce93959338784988540d146050ab980c6c2850215395a4c4cd461e4958a2ce57a6749996124cc4f6664cd26a36b86b1aeaaa8c534a1578d7519844068a848a17ea1572cb)
(packet 8 8 15 0x14b0cb2ed3c25651c45e3131e253c2f9fa45a8f574284accefd1327f0174d74f8d88183a5c45885474be41e26a35090127b2b88996b90c18887f07f58e2b4728e2427791b2d46d7080a160e5196327b571ac4b8a392e3b5accefd1334b8f135c1e5622b2b2528a939aca23092e6214214e2954084cdfa672665dacc74a787712b7ea5ce214d46252446026b42d163628e2e4853ba540ba6b42a8d96af09ca8c53cac1468342c4de26b88b0be4ad7afd146cb5c9bc6591b93865a9e8e9e23ec2373780a5d0a5f145202a38dc9d720974dcd6fd0e2318811e33735c1cfb0fd2f8b5428aa9acce16c2149c9c63a3b3f8468855acdc4045a92f1d3588d5665755a2c6d5e1379ec443fa4e3c6722231511232ce66ea314f9c94728e2a909379594d27b370a90aa6711d5497cca154ef5599b2dae93))
(br 145
(packet 8 7 13 0x12b172a312e2e60e31c265fab951af414f8aa6516101a3d8441d0a10afdb1ccd466bb2c07751bc453d2e17b1b196586ba1f4b2fd3087eccc8d9618aa647542c7493a9e32e43015c8b9196586371d23a29c9456cc70b935d1d467d57831d46990f151c95ae7b27a49e7222692ce6da1f492c4e8a2531b3f5720a7a2972fd0ca4951b549e231cb97eaf412e6b7e9452026b4283ec04f61ec5390129c6d46afb283d9f463889bc40a733c2b1cfaa31e2264f61aec751c949c90fa29731ba491b28c256b97ea7a262fd5ade4a58d78a84fe571335de3258887d16a3f488bc4fa7525645602b903ebc64a2cf592630d99b5d9687)
(packet 7 7 9 0xf192c9c93a0e8b29e4860ecb0b91728713d3f91d4966608e5b1e27793b5d464740c6474827f8a8438ff1599b5d96fb1fa49d0916a53bf55e3c484a1c27b094290978abe0e07d3f9e214f43c550ab90a990899899bc4fa7f8ab5d972b)))))
(br 94
(br 127
(packet 7 7 10 0xbf267137e94f4253383843c9c80c1c898835088318d46fda59ac2fc5fc549eaa4ce0d3150ee43a842fe2b01519451459e851cde2b2588bec4442be0f339e8fd084a3e4f07a5892cfc7e9be26bb0585434794843a8e9623b0913d28d0f1510994831d1d474b9b8fd2026bc5646cb26222f29aa87a92f313189789931132932624967e4453131c4e3a1268e9947a927a58f599c56031b)
(br 121
(packet 8 6 12 0x988e699262b92363d493c251e1fc2973784a3c3baed2a1cd7ea1099c2463c9d1e15b63838cfd72932469581ae96c793a3e0a18f095faa49e9278d91520b316391120b3154891d2c63c6c5f1264249913811f2335d2cdf277a83d91b499074292c1173bccdfa3d463c8e2a5f2ca7d84f4ef473d823d6b35d2cfb37c9d72a30fa4f53a454931269d127a087a8551848cc6610bb090fa42c052a1a448d1b4512afd03da74a62e4c315079184e611e08f2dc54fa790797d9c5274113a84c451220a7b093a47053da3ca3a4d52af)
(br 139
(packet 7 8 12 0x9ca8c4eb5c4cd961fd663ec7bb2d46b908ac6cf21fb0510554b2c8d9f6a35c8fd098c3d3354b2dae2e48d91d1f60e711079ea14339075ca8d5e9314588857ccc84c460e1fa5799c9995f1430913aaf35c1e5628c51c548aa8b117d90f17ea7a4c5261214984ab26b2b29395c544aeb3330a7ab3155cc06361454b897508990617ea84cb091014b90151ae59687)
(br 145
(packet 8 6 13 0x24ea30fe4bbd480abca7a966bc942c93d5c927282b9809ae992227a83991b3dc96991ef2523657cce3a2669711b8aae441552af80892c55af5f0a96384ea3c7f5983bae54649c41e6692d2d5f4703b9eeb67e89c89d809ee0e2033111580d66361ec7aa8d9627435e66a90c7899ae6192844573150eaf10a323e7223e4a11e78d0622a93e91b21e11ea96b88f10151a75eb3924a4051b44572152236a130c045c9014e965eb150c75fbf532870f62cd1e166b97e87b0ea3daa435ace0e0fd8e9645c8f11eb393a893cce3a6b09cbd6034b5181e3413fae48aa64a08b953cfe971393d6662e44ccd6d747aa405f99aa5ea4043c60f411478aa0e565fb335ca8d966f)
(packet 6 6 8 0x92c9c57aec22ab91055cd3e1ecb1e20998ec15fa2649995992a3c43b2e2a2bc3992527b1157a3c1e2afabc1e132b1461eca388843c5421e2b3343d96fb)))))
(br 92
(packet 7 7 10 0x23646dfa1974f8ab1c84a3a11a878a9075da542122148aa76661114e982657e9ad4f3d049d8287a9dea4551d6588ead44560298a75270508dbd452e6a526ba2d6f59ec9d820633bd2c2167b1d0aa2ba49e7ac12790a7d8488723b551128ed2456d0f3d8a81dd432926e3b913492462374944cc49892388cf5faa3)
(packet 8 8 14 0x1549e24e49e371160837a227b5491b5388f24ec712763ad4839472972747aec4f47ea22a3c94e2a7398c732c28cc72592b0fb6392c5fc942ebf543470a7428a7308a7988a31467d6099622c5b14e1fd7e4b50cd453882cacada562b7418dd25fa252a79ea4c549158d94b25617f1badcd48d8a7959411474bbec551a26f1b11ba5cadfa29e7b1143c245a8b5253058e89320aa705da9e0a0791d9dd47274e8bf236a706f4e9278da8cfa2d42ec3f9ad4f3d21e43d275d90f53c14e62a49c8a9988c19ac6c0858d92d4e46c8f5aa342e83f9ad4f3d1162365b29c4f5825393c622365b0fea7182a31aa750ef5094bf62e918c728e7b9388ea8c8ec255218e93bec948fd82cad4ed7)))))))))
(br 120
(br 127
(br 146
(br 88
(packet 8 7 12 0x13d4fc20f29ab87f2228adbc4860f57a3c4c4a66ea48bf17f2950ccc2227d5682848ba7cff4f4fc549459483fd5c20e89c5cfe834789881d3d3f27f7b91aac27e6e47c4fcdd820f33d4a41e67a7d24494c544fac74591b2ca49690f66087755d268232cfd26aa4a7c45682244b394ab6aa15d94cfc5195b418080ef3da4a1c91a2e1f50e9f0919ae9e10e6b9faadaf1b13e5f844d4d490cf4fcef6d4684fc7ca4a8ea328e5866ecbae9151156592751d8c5be2a2928751d1c19688a1e2ad79e814b65b4a250922a5993f22848b2c4dc36964fe93aeca55afb)
(br 82
(packet 8 6 12 0xaba8f130ad5fccc4489115a794241ed3a282a356ca6aa2a42b63ea36bc6c18f4d44a0e53dae0613d91f2fb1c3c9fc504da50a3c948889fe42892369356aac47d33222a6d1d4644c26f5d23f634f8aea7c931274da3a8d1228c45ea699a7c608c727c8899d47475f848c243d97e53546890af4489fa4457a26535d212284931275d949b42bf412674d44c855afb11f899054a406f5f92a712832133a25fa4a444d1a4a94cbf608b31226d1221225759c4c44933a39418bafca6a824cd472831744c855a48513034a528d3fcce0ebb)
(packet 8 7 13 0x415032031b11b4383dc45520913dc4566fb0ad939059990717e83ccc214af3fd1e264fc27e2a1272956a3428a5bd638aa8d13a38b1c841aec6a39b8b5a267b9fc45f641d3320e4fe232113e22e59579478886f94c4c0f2ad41e7e41e67055db0c98a7e47c88ab64e27f3d14f6b9290fb410af5da267a0ee41d774190a36365141e69e31c96a8ece40e7a8d149968d72028f9fc16460d251d5e890a3a24d227f47b9d249f941aba3e5253fa3c149f87d5143e93d54cfe8f110bba78bb35eae18f6f0619d6d745a3ca626ab)))
(br 58
(br 132
(packet 7 6 10 0x2bb415245255d608bd83893af62230b498dcd41ec33b3c29a7c8faae9652c82c7d96147a5cde2209bcd6024d5418b816560dc6ab4788d2e0f2d2528889f2acab95a38a5e36051d2e3e4d63711678ad935a5c9c2f57626ab1aac6e0f3d)
(br 148
(packet 7 7 10 0x5ec1cfd35ac410e85359962ed4a44c7e8891555af528ab155d0428b0748d1a0a334d054a1dc1ddaea328a8d20e2969e55d1ba491b7ed055655460d7441e8efd58c5c8d91b4b95517b111ae1468988cf5625541ee9b110a5d944dcf634d56222974f2f215f4bbbd56372d52bec99a468b8bb2f2c0d6c9095624e7ad6e03231462eca3ae34515f219ec4e0ec3)
(br 164
(packet 7 6 10 0x14d08fc4e823eca344e9b2d0389f7618fb2c8f84f682a6c4c4ce9b179693f143330f5898a6a8d13410ab3ba0628cad2b6a599c1642fd242069a9cb454e5aa5a68931633d0d75c91f52cb6822df339ac6c56cabcf64258e964d455eb73d8d8a5c7e2e47d4b2b6a5c6c28e4227ed78dcf5f711)
(packet 8 7 12 0x93d0482848e7aab0fd4aa96832d13da0882d849e8c3516b6ad839050ee14f51a965a58e7b417ec8449d21a094796855c84fb9ec44a088d91f7dc467a48c3ec6c16148cf5f71196849e830527a4f60f2120e157075e9018287d18251e0ea5a0cb6f2a9196246bd83860d7445ebb614f441e2e3063f418290523f71087368a39a883dc48d92a46c61c1d47015e91782d842267f1866d11a47d4655e2705558f511f6bc6ca3c1d4b419689eac44cec2a0861dd5419e9411633dbcc1e424b555146165573d26a29a96d2e8f1713f486c22ab4796bee22b9))))
(br 80
(br 97
(packet 7 6 11 0xb91e4b114945e662274996a62bd0d78a8a38bca44866a23e02262236531329a2fca6c866a09f2112180c8c51d5f1394d6cf6534ad55847c4d770726a0a394d26964867e0679ec489ae97499382ab29568bf4b428e9b29a3883678f517e9135d2c9a896a8aad9094b0676bc5546fb9b829a89a3ca41774daacb62711)
(packet 8 7 12 0x2431b0bfa4b065a12e7b0893da7c46cc6bba6a949a935ad89fb88bb1018da8cd2bd22a1af1b9aac40a546cb62217a692c57208da436152d3421e5a469158dcd452e6b11a48a4d550714b9496da4c4494a6f4d14ba68a98883fb045e956a311ba4a36532d0aba58d78d8ab17e9f14628e928d60cd48b171455566e2db471635594907080aaac1a5a0f292aa2aa5568f4b9bc465a162445134953ca5c1c22289a4a9e4060e45137888d78ddb408b4b2958252e0e094d56973788cb48d90746eea58c8dd2622bd9ac2494844857ab490a7e8b370bf2f693298890126e525822f2894a55aa517e4a55abda6814bb2d3e531b0cb5e85fb054b4d121146456c34b9bc465a5346bc6c51e529b8b9186c226f451476322f4b1af1ba4c466afb))
(br 47
(br 97
(packet 6 6 9 0x5293f1313e77094d26661e626d714627d571725a112ad14b559482a67a4b626d79f8a495594d2e2e083a59ec58946fb29628df7679bc449688f093ad9ee66094c85275b2ad5a4cd7707)
(br 125
(packet 7 6 11 0x9f13ea352cb421d622f54d4f84d62abd8fb2c8091f14baacd49494b6b94f0d751d2d832d5295d4a44f9496bcd494865ca5af3d58c6c4fe520a5a7d4690d866e1ae2ef5b2ef29aac6c90921b0cdc518aa9736d90c7e6a1226522f2905fa96ab1324214b51c56c337968b127e46d7e27e67ac5134917a27ed758ca48f88727ec65d9296baa67b11)
(br 139
(packet 6 7 10 0x8082f60307378a531a8c8f9079191f09f888d794a024a52335e3ea320307a5aaca988ad2d33a48504b7ccd3f492822b56329aaa031b)
(packet 8 9 12 0x13526a81c845365b1318e4f89eac7057e84b9ac0fecb2ae7aad1eb0183c8c98aab1b24e26260d5e3e0fd58b2c25d4badc1e464c52d055bd55b078981a6967b292525af1b22657e36bb12110791de5ea0975489344c86235b0bb889218dc7c1af1f5192622a850fd918fd57e36cb2aa52d1b9ec450e49c88c7d1382ac48aa22939118f9310bb83a7b2d2231f89856bf50791879202a915796c4c6b88d80d2c5894b55e233d15b47dae8096d4d496c7e4209356ac4adaaf119eea636ab3ed047a8d72af0544dfa17ab114aad838a506b9a69b130c158905404f62f5770706bd354a4d5631b3e91315714944e82d75295758bf42526937842a4d6225258ab5013d8615dc1c21ca0c854a21cd75895f10b353ec6f5333))))
(br 36
(br 190
(br 132
(packet 7 5 10 0x12928abd2630524e9994941d1122271a5883a234b5f949171aba234b82cb44456241467c46922ec94962ad11b4b894c6d2759a457b3d202a79012073d658aac9e222ecb38382c513490792c458c448b3d0bb9eace3735)
(packet 8 6 12 0x4b47ac548a858ae626fd0f7070a5449112362ae972d4687ed242ae972d37c5c9982c637294467a222bd14b8da965afb09196889a96621ae792465223c55a34ad266bb83a22c30f58a889d248aca5fa2a47b83852cb42269a5266a45453d7b01162d794c6c2c66a96825d7a58a467b117d9294b446880a36533514d96cc4414225468d9a8a5052b5d471b9694b46c46d3f337ed262e4b452cc4a49af2911e4695a253135dc1c48858d2652968a4a2451a366b11619145d88dd265a8a96920229b0151d24a49ea0d751d263683a966a4f4bb11b56cb45265a2e66b015e84c461ccd7645c9894f96c8c23d873380c1e0a09f28d2ebd25a52d499ac5c9694993b0e227d))
(br 179
(packet 8 7 13 0x48496c4c41d561570765c8c91931263478989488f0bf3f69291a59ac4b5aeab888a3a3c29b0155c8e0ec32524a48fcb4a48ad0fe9fa6c8d564d4106a57ea0e4b448c45466b11227cde445464b60eaba5c5c1bc9eac59614a27a146cf5ecdd231114a49d63072ec949299e89f13f3741d7acba5c2427d4a1098f9358aaf59629425b478ba3e9f19c28f295889e97ab19bb2c2448fa7e2e14b8bcd4b78c3a5ca44fcb68e534a6a5a4b513611633d9ba8e22fb)
(packet 8 7 12 0x131484bd242898ab0ab27cfecb91c1490cd49193135e2602be8e83a59ec9694794c4e22226ad2ee0ec314d53c1fe9f4b131a3c4d564c453e8a9ad2d7653d318dc5c26b155e84fa969a27a27e5b4d25a35e7b2916927b29aacd6364fc44cdc55562b0cd44a6aa52e6f2d19e2f44fdaeb194cf622fb26a14b2d2ae9627a26b3d5893715a4fcf57b2727a2a6b35ec7d964b5654d60e41427e6f45027d6337b6cd4aa9472fe6f2d0915e8a5ac65216358e163f3d888a5cd44a5622a7615e935b4cf63709)))
(br 179
(br 25
(packet 8 7 12 0x17715226ab052cb62afb051aae5b170d62b496c4c93b0c23e890feada5c5d562b451e2e8fa7c23e7324d5a30509126a928aad92152a253e670a5cd52da38931fc3face6e2cc33a7e3ea37dc44294d61fc8f14b8ba7c23e26d755896c4c33a53175dbf4a08b1a59170fead559170c347c4d770711fa588723e13f3749e2afb1465d95a4fc257a52d09043c45f72115a2127e9f53f1f2c25e93d4fc9c35e7a0d687a0c8d62cb)
(packet 8 7 13 0x8baecb133c5da7ca087f8baac28c8f529170fe5dd055610a1474934c5d3f4d1290c34794629458b3c5184099d1ec348d2cd625ad725a93b0c2247f4f92d89c5d56117949fc8325a8fa7c15a52b0d5e485262fd3e6723e18d1f8b852e2f354b68e24c49abc4994b319fc1b8ce0678f87d226963b31a7e6ea37dc4429491b0c4a51e35d474b3584c5871317a94c5d7621425a8f44b5c2f65a10a569bc9f29c5d56fd252918519bc2f55e63a58152bd26ab151d2e0210b4145c52d5f2311206f31c4e52ad558af22ebd035a362eab06b558c347c4d7707090c7c8391b23a090708d27e2afb12d488de14663348ae1f4914fc257a127291262129f22a932b8fd4d58f1f1f62ae8220d5e03728e2a834fc9c35e7a1ae3f4faaba0c8d62cb))
(packet 8 8 12 0x2c6462f50993b2c5588f1f57a21d631b22e45d562a5862ad1a1fc51b2c4388fa591b0d733a6aa57a505452664a6473558c1c5888d29421493c44fab1848a50facb24f1107d479631b5488fbf48fc442c59626a93976237144a7c19661cf646109529ec9ec6e66267090c344d1a41d4a890cb12e9f146935eaa65a2c49e93a790899974f2675b83a244ce0e3d63701059588bd2c4a590799a8ca2cf4f35594ab48f91189854cf227b35b49f63617e933d456af6661113ec4c17a795a4fb1bbb91514f96987130fe2ae824d6131b0a95e884a5c44d727f52cce0e083a34ff4b1fa83b0c41cf2bd8baec4b5314e8a98887ec7c8b93f88c4c9f8a346c6d564551322644d86fd1ea968a37dc6d4a48c9a8c126acb439352b73d0fefb94c6c4263e1f7299fc4562d7)))))))
(br 130
(br 97
(br 131
(packet 8 7 12 0x27aad91cad87953ab4ad92da7a2f392ec404d227a0d65bef2f53c9fb3925b4f558f54b4152774592d56cf43d5160f2f515b4dbcce6b723049aa6022f6263d415537ab5eb6b25a3d6d669458a7117accd57629f2306749935478fc5188f08f91a8e0223c499d5226f2462b493c8d1e454b2c9cb29217a8679d64f6b499ecbb24e27f217a8a79bc6794f37bd6468badccc449170675495a6d3f5262242b57a79478af0af0d6a93895a931561e55a2b4de1575594b4d9aa3c9215757cf533133449394cea727929390d3590ad4792221c39a4d532d1264e6ae15b5994811f7122952919eabc47a661134d12655ab4da089a0cb642f53a852d64549275b13f49eb6ab2be8aab6999a49e8879f93f5dc5de4ecfadc44ad86f9fbd5172b)
(br 126
(packet 7 7 11 0x27b2925224ed688840e9e496af2152849a941e6be8f08f6ba2e2b2b14a4c5224f90311e1feef3f08fabad623c9fafcadae2226d12ba793ea55392d11f2b2964565652eb35f2624ae2a99dad0f1304aca67f0ab47d9d0e44488a8c2072b36a3d4f2325644e6717)
(br 136
(packet 7 6 10 0x14b2d454a30f6ad8f792c9c1ae7b4e6d649c0d6cfb5a3c4f65224b6b939ee7f030bba26b60879495b93ddd17a5a7f131390adb4cfc8b83dd667f7b5589ccf413e7ac4e7379ad81fd5a21c8b087b19ad228f15b93a8e97231174988ba24fe27f5727f29929274585e98c8715994da456834a2d23270abad88992d5d1f2b)
(packet 8 7 11 0x9090344e7e0f77a9e47b8ee91919ec434ee1fcaf2066fb581eccc1175b33cad262ac4595e244ee7b1ae1233d3b8d7a4a3e468902af5bb5bd4448abdaeb72714944c5e6653c5ed651711298dae2645c31679a9aac35b1644e2f4b03b97dea22c17deecfaf92d93d6e46a313340cda40c459127d0daa5a68958a789d7c819ae2066f93dae7e29cab1ae7b91813d819b6d72729652898a7b4b2bed71314d93889093449b6ae5242bd13692673f0a767c26bf2b0ab156a7b380ee6ba5a45af23478a6abd1716bc5a4f3314a2955f1315f4cc6b835b5e9e8bd2e9245cf796c8d4725))))
(br 103
(br 132
(packet 7 6 10 0x25a8949c938910d327a5a662ae21e8e9f9585768f1f2973351c944f93d14a9f24851e3f2d2c65acf593cf4ea13d9ac0d330a5a5c7e4a25a892068d9c9251633d0d24f957548f52ae584da9f52cb44d57249443cb54a8d95b041639ec7c96c9e9614a9f1633d14e30454d5c914fa3e5711)
(packet 8 7 11 0xfd38a44ab4ac3f52377060a2c4b60e91a390395a3428f0306996a8d169f0692365647c95c5cce0f6917e91708b48ccc9688d45cae0e157171561d48b46cac91c0c8b88b99c7b48bf42ccab3497b07a7ae496847c0c1a58244d2d0640d25297114f899d64888a992a3c408693c888d34bccb552c1958869d52b0a763a66c108b9985ed3e0244454d273395c1d7224c52d47252562976992c44929169e92588925969335ec1d232703488baddae4e2975f133adc9e4615399ce41e66a2575999c7c1a4ea22c894f8a313aa709f45cce732360853656698884054610151a35172320223428e727512152e034f91846de656a709d9ca1a0c79ca9ca34689ca8cf695cce0ef5))
(br 85
(br 145
(packet 7 6 10 0x63ce407f9cd1d82f513949cea1731127d1e2e489ac42b51af5838c11fa8faea9c0fe4b5468b05f8aa5a15a5f3cb2e9a27a4a65aad14b26b217a9274b6530183d3c1af47bd888a5b478393925b3128e8f92735cd651e274b51c5c4a5392b45768f2b8987d1964e547530f24fedab16ba0725)
(br 139
(packet 7 6 9 0x37ab6af470fd9c82955b4d089378eec1abd2c849822944683ba3572c1ab827eaf137ecac8092d55e622c4929fb4b0de2e7413fd5e2707127057a2672305636ba39071499a90796c54899132f34d92a0f4711596c7e96a3)
(br 169
(packet 7 6 11 0x4c4c735d4642444b5d971f2622f3479287741ccb1964c4bcc968f573694747c25553250dea76389893192d1c37c7d4727027c7784a358231c8fbd452c255a47c077609d61292c9ca7a4e6b3d9251ef090972b6131f65c0c07f46a955a10f2710ef5608c128e4258325ab849e224e5273aa9d2583849d2ea79f43e89724e9326215a454b935126b144df49218e970fe224874bb04eb0910749907a3c95972b)
(packet 8 8 12 0x12d1961577ad05093a8b0cc64b1f2223048f2aeb0a7b412af093a91145890aa50992c9c4263e0f647c249e89e9f55b6b32e4f0312d446121fa838fd20e7ea94fb4114a6091e4860ea711e21d572ae8f60c24ea10ec103ca955a60a9c1f6225327e445fa15b1193a3c283217ac1d16294295532725b0992cac9c859947390f644c461214f2920f31b3883bd4adc2444612a907ed047ea26562222ad364e7d3a81f6d33914afd063c9e7252e0ef50224fa63d2e5618e426aaad93c45162244488aaf13e4489f41c89578944e68228cb323e7b588abc449ca92692bd127d11e43957348c757aa64b13))))
(br 88
(packet 8 7 12 0x1b4319fd972b1330d765cf63e14a55c5b6099c608c1111bbaae7f31b2e57091464e499d2cf61527d0fb096594d29a57ab67b52c9c04498cfecb9589ec7c45a4a19c9291452ab5832b848424f6750f66093d84d54226220972ba6a964e0f7272064951f3dd2c29a7d3f825d5d8214f11045c44faad2d2fd33cae264ac8fa57092222b67b0a533c4444b2d165364b2749d1c44e56494ad83848af448d2c496228b5187ecac26a8780a8c1f49cccd0f27079518792976d92b5d964a410757d2e4b1349ca492557a06526b613ed7116b965d3cf72302faf444e224855e635196b296a304fc9e964e6271145855e2299c4c99a1241d2210988a2d4a22a4f96daead0d717952a7c22e8e8788b065717)
(packet 7 8 9 0x13309592311849247e83bc262211f4ae131154899819d6711849268e9f135ad880dde9615b7915b599688087a9ed5b0720e938971eaad27ecf3999c8c8388d24f53518fd2bd0e133a493989ab5761735327c2b52e4e44e55a8d498fd4f9265717)))))
(br 103
(br 136
(br 97
(packet 7 7 11 0x14f3d4944950d1226bb5c9c3dc7b9f8f70930b19291c83b59ee6efb25a20e6e5855705f4585f9129135a8e2e17f3504fa8e6f2d087488f6f793d2c478695193d28e9628c51a3d1604497d4aa31568f4fc8c90947929252422a4ba8b9e89117b0929ab10a735d2c45845dec2ed5e133d428a70a148a1d1f2b)
(packet 8 7 13 0x26a8b33ac697170969d4d20a13ac84f6fb21a41c9cc36d64362e13f6b11e83d2c4fcac0d34bb28b2aa65a9192c9c4e6464f92713f2bb5bd4958588a92ecdc7dd164a236a317e9f11b5185192b4fa1c105124b36ac66a23ea14ac50846d7ea2cdd3e0a14fd26571526e1469124e52672a1bb85fcac938bf95d244391ea14f87dac73713f2b23621e574958cd57a3ec155bbc1e4e107aad1c3d8509ed7e13983d542db47839ed4777127518bf3da7e6f4b0216ab475f94b2aa47d1c24f47abafd3f2b968abc6c438a3aa4aa9474b14617aa39cc6eee7b1371755212b3edad2228c51a46c63dce65ad1b28e25c7fbbcad0e9f29655c9c9d63614ec19587dc7c14e4f9b4fa48cac3ee3e37b18fb135aac6c3684f9b5832b43ac67b09))
(br 148
(packet 8 7 12 0x1f71741c2989e9e54e28c83a857a11aa317a8758c2493a0683bd42adea49490aaf3d618bd3d49eb0d0a212a514784884d7e0e870a5848b123414279abce60ec333cacac90e30c51c264a2af031620b1aa9b446c954b096084ed3cf51037a833c5d87477ea0c24ef5469275e903147099284f64f032aa21e5629e95a364a0a35ece44ad1b259ec263630c0bd50d6e667b26649481cf52da387ac8c4b6475b9ca2c4b5429289e93d5ec26731b0e24948b43885494af844d5e4b3d61cae0e20e6911653bd41474f8b87348e0ec307dd3e2e2475b838b2a9cbd7ace5fa9120e96821d1ac12fa256915ec1c28e7283cb4438fb26a10e77aed2d1b258492323efd11a848fd2428d53c1dea3d428d1b2506714b48a8e2efd2d628c58a2c23d022c51aab9194519c486735795c1d8701)
(packet 8 8 12 0x95c544fc345884bc06b62c556fd1721169f52834d6461af5fa09f98a964a8f1567e861aae1a14b5e85ebf69ec31395ebd602a324e12e53d4eb980c6c4cd7a4e66a07ea5b591136598a454a1630312d45ccc9688b48858bf6034f5c93115629d4b22d224d6034f048a9d1b337a89cbd48f091a2854de65a1eebd9ca8c244b135852bd411e9152cb6b68b25a40c47cd67228cb180aac9ea8a27a8527cad8707107968f71d5720894fa8c83a86f23ecfd1faa3a48435421226996c1c12a8d5089510641d466996b044cd86293150a361cb4d2fdac9073049ba730d3f41498a91b3aa15721fa85044a84a53aa8d874d589071474914b7e90151b0c2c60e2c5fab90c3499071019391584c6d46236b324c7db0dfb595e8a7a12b1256c324e49e131b04697ac341c4069e4ce7309a59278da8c519622ad7226e9f52b066b17)))
(br 136
(br 97
(br 145
(packet 8 7 13 0x9cd343dedf4510e1ee3f56cfc8387610f6335d1c3dcacb5e7e2b47a8f5b3d249293911f6306d58d66cf3da384e6cf29292f71136bcfc07b9cdb55a9293f11ef5a48f783d1f16ab1254f68e51c14ead26c4c539213b9ad4621c8b2c64f68e6b0690a68955a7c59e26167a3c4d12ad47d2c0fd4628ea33d87b07b40aa55a10a8b4f88387751881479ac23d42142a32a55a7b5e8d72f747045a0493a8e7b56c4c1fa69a3a8c7e88d11a143473da8cb1569af799484a4ee28cfe5906d518f73f851d1c8f3ba244792751d46d707f5192747a7d575b27e92851d232d25a21e7a1dc8b56c860e244368d68727e1162255b4ba3c4d1f2b)
(br 149
(packet 8 7 12 0x45d34abca43d67a2b33d2edac21cb4ab37b27a89a151f4709249d1727f479286d0f5ab9579e87aa868ead0abcf65251c18d43577ad6cce123472b60ada5d3525a3c4c9c8d721e7e536ae22eee07f2ea2e8f3d47a245667e4786b4d4fd29b25ab873035d5ed66725a8f127b5a2eb65344a5fa24e106afaba869a22439bf4a5a2eb667094a2c8a496128fa3a949e9479291751cce2a44dcfeb10a4cfe7a852421259fcf50a532c64868e9399ed61721567f44d1c929477ea1d1f1514729c935f8a39768f89845a1c23eb655e8f13116438ad47889aaeaf3d3692717e0e759a3cb49aa7e44e8f251298489fca48745cf52253445cf4ad93da6ddc9eab22b73d7ad1c24d7e4a496d1cee51e4a51c2c6525668e7745ab64307)
(br 137
(packet 7 7 10 0x2d2226722b49f96d6c949275542256794ce69a24b572ab298b8f70aead2ec94896dc49691790ce69a8908b2ab1717ef796a96ef4b0a6c869203fb2aaf219ecfc235568385c9ecc2a9b397e851a24568bfad9ec2b6d7079ea4e044ab68a56eaf6d139428b4ab6974d20e484b8d6d133d948a48a9a593f515f74d043dc68a2a64223d5629d095dc1e4b47)
(packet 8 8 12 0x56d12ab116a481dcf6ada261aad1979289bdacce4786b56d476325b5515284d1c5195728ea321a89a686b24a20d16ad07f458894fa8e2b171259e87f20d5a454ad27a4a5123dd5b6b33824aadb48bd27b29ac858cf4876bd4c58894ac4fe044a44d65757844c941063744a850f6b3d856c546b9638aa1c438ad09323a264a9f0be3b896dbdaf7727a2129ea265a21c2265277508b7ac7712534d92d1d46253450f7338aad2c19c7f1388992d1d46a50a294b4dd5b93338b1c94224d7371123f87f4fd2d47158bbec23d7725a4968b4da58f727a7b9edf641c4783dd5b45839250896bd34a2c1cd76b938f711e07bb7d253da2c9414f0d14db4c96d72724a2c41c68f459eca67f03))))
(packet 8 8 14 0xaac9c5b6b71305d68aa348bd48982fa45eb4922a09f38896a8cb33d8992748e8aa913d558659473dc8c154eaab83ae444d3efb20e0e251d0f07a591522aa94a5f612329a0eab14743bed724364e23e4acd69720e7f25248e8e872464ac91966724b49694d529f89c5c55e3627aa0bd63e1426b27c63d04ad9079e8ad8aac6561d443a845697624927043cf657073a9f427aa49767d8a84b4caa3528f51ea519f4519dd2222b2b07dbb92b43cf48f83ec565663588f722a8750a7ea623efb0a349885588a50bf3268fcf5669f489247aa5a257354b6ee4ac5792b43aae0e7512b9a8bf4ae5a4d424495a1eb32d838399eca48f7b09b62aa1a384a6570714759d24509462971359895d1e0f2d0bfa7e920ce28d0f63a59591427f95c562f09))
(br 94
(packet 8 8 14 0x15789bdc245670d113599230ad89a5d56a326240494a464e2fb15266abcd612162931662862b095689315b152730d2664ce730916649e462866210ea18ac05471b1260fe1fc99a5339aca4c9607f3a94c2850e1399a90d2292e12938d8b30b11d652871671306649abc89857a1ceac314148a2621d8624cc3579c458d13a5a8cd630d7621c59cff010fe7522645457ca68a21cda095ae68a2e4a1296b28744cfe710c358a26ad145aa8a7cb68e25b4718729568556973580a8d570723e95895c55297d84ae72a799c41c59ac5224b496a7287a7d65724b5392569cd04919074894b52ca441e7241e824e4296af2b94d1428ea5d3e5228cbb9990752e47596193315a27d0799cb4266534b96663c2eecf41177592db4783ce626fd)
(packet 8 7 12 0x435231293392d91848cf228a7b99d128d24622526b110da2a9294a969b251019192315f35049c369ab11f72944852c8c91aac2968248e034b0da524f2252ad14513d1d12252525634715224cf2514fe0fe9f44a962afb92a8c256af58a464ac19d16484ff2d0798a88acacb0cce9b4926648d4796d6453eae52457d3d472952bf422614b552aa8599ca65a51c55d1a568af55e8f135592d0af53c4d7626a3d049d5e8e1275794d149a8aad5e8ab12be4e6af1326614b2d56d665707))))))
(br 128
(br 103
(br 92
(br 131
(packet 8 7 12 0x2a7051224c92647b0c0c14898d4e19c2071d90a64854992c28b1d908a7588a104cc863a9325c6c2ce9656c425674b93896d3484ca4a2921a7c76367b24e81829cc5371114b6634714f9689c9dc93a5a8f61d6e4644488a4e13229d0f7953e47650594c88553a3442842a9e9a21442a9d1a263237eac69620b652471d20a22b4d589458e92c53a1ca591dabad727162829151393bc85324151ec395a2ca791704cc769f210993f8771fd0ab18d93149c4cc84b6885a6959132f57ece4a384852b5ba7cb6463dc24c90a64ee7f28ac311da9c9e561cc969844aa14a6a067eac48ba8a11e8d1e56a1e47b16a8aa6643350b54694f96c143d8b5479277b85362a8558c4696ab)
(br 121
(packet 7 6 10 0xa92122d5eaa123a49d11588994748486d8aac5428b1152554214f358889ae97271093b9274781b542b133cad161478acac88c9d0ec305ad652a4748ec9e0a9322a3d44c49ad3cd74b91855d427ad7458a2210a8da5a2e4e2524a6ba46d2c4384c6ae81d3cd6b18d88a92743d64889099a834d349aa227d1039aa362b4b0932aeae9ac46a3a8b93c1656a7)
(packet 8 7 13 0x4ac552111f2312b170953e80a67590aad1b350954865a1032076b90aad1b2912a868fb1a65a1168faad1b051230b59ccae2a30d2b14e245868f1f630e4e7ba588a89161a3c549f67b828970fb968d21d4fb8ea14918c38a93f8e8bd0b24d3ee5a9904b6471d5aa3dee4744157a21aa142ce45089cd5436a850b1558c44436522c63a24ca79ee6e039b0cbec24f74b3ec58c75118f94529f391273708b3b94f94d2e2e5844c92e4e49745d6c459eab0939adaac1112bd2dea186ab0bda587955bd47a8f91bf422a995e87eaf62e949370fe1256a9926e2fbf63a4a460836becf7114382565aff22a59831e5a6b29f2343af47d860a6543291fa95c46963f44c89946ca44fc9f9d45aa85331d90894850a5e227b1fa1fa3ac75229907f8f2775589914f1794c4ca852e4348e9d42d8810da40d3cd6434eea153a15631b)))
(br 97
(br 84
(packet 7 6 10 0x14c91a0a24493a4ca394ab44152652d461cc90aac4263ab51ff2d4cc941f5454f92623b152c24a6972d4c87b93125b45a5cdcb5835dae97273d88717e8b15a0fa1f517154b4cb4b51c44b592d28c9ca0653e5a8b272476060be8b2665aab9188b2c451e3a94c8455c1657070a77d9294743d911a5cb66e4dc55c8b81ca65620b2b2ca9488b2b4969ad2b88d2e4ef3)
(br 72
(packet 8 8 14 0x23cae21c83a3c47a8cd75b24a2532d0692055b4588d2c4b6221e52d4088ea23372234b47cac8892d446b61331d17a88a0a8f95896c4496893d962222d4626456c445095a7b2bca451bfc7e892a226b9587956a3e9614e992b43596a0d628d7b5b8395a2544d4d6bd17a2b65b4b24f0595a3e723d26a4753520b3910f2d27225b398292b8ed4d1e2cb111212232d4c8f384cd4445ee4251f1d9b9210bd5966b09222222a1359f72d7f9847d86723c88911a582da3483c7642995a9273ed4e52c1e63efb569cc1f71d44488a068a1075ea3a9547824ce2bf12b5fab44cac47d86727252cd75795a9e5303)
(br 76
(packet 8 6 12 0x1fe494a315a7394d1c2b6522c4a325a7f8e88ebcd7b3725a8b8592f6533925a14707146f39a851c1e3a247394dc52e6f2d0d6164f6a3043964f6a10a5d56220ba5755a2e2a6122e1466b918a5c8c919fc23f239892396985565f456cb48b8b14592652fd14b9a895d5e3a0ef3526a79c75162b49183bab6533523a918474ab2981c1e4228c518ab8192435a842855a81103839e68b8a91d0b181a3f230ab20e8f840aadeb23a6ce414f5714babce63e40d1f91ca5fa7922a0ef237e93912398bf440cb6220e6478ef1f11f031077f852e4ef384cb411e9340893ac8f322e7784ab66a2c34728eff029a7c479de8e40e4a22b49888486463f147909de0eab030d262a4264a4ae0e4b52779cde3ab5)
(packet 7 9 11 0x4444a60e889b4253092060ebf2520ab3fe967b045c44d26d8a9270c221c8f5ea534b84a8c516722b681c263a88ad48a9173d55a2b6525363a7908e9e54221c55a2e1212af328d6a4441e652fd23a5a8f384c9c284f22d61a254a11fb1155ce47a2ac9528c45c4423546bd0839e688a2cda43443a8d6a41cf32b4f2a18a83d81dc6e7983aac3fa54247294354212b3bc1c7b55a2e06b1))))
(br 127
(packet 8 6 13 0xbf8ed6c41e4225a90a35250f590a5b0755c8c4b841e12875f883cb4a9a5c4ca3d52244798914ca1c9758867122455095ec1cc110a5e9152225ec1cfab122e8490749d238a89910983cde5a69519352ba4d64228c8d0d2a18a87522a94d3e5a9908d1cc693ce5241cb8d5c2b4a33689150c9e6b093d88d22a90a642b5623dc444456a09958c444c532f58a84cbd6428484cd3c39c265b0755d2c9087b096c152133a4c88a5e3e20c49a42a59ecf39bbec1154c96abf143218e92114db58bad7521b2d3e4a4c54d16a524b590c745952958a43259f82c553110952a653250a9939534a57e07dab5232990c768a2644764e52453533554a6aebf15d4c8525331d4a6ae1521cd331d2ee4cca69f211115487d95dbcd35320d74f2eefb94d2e5b1b)
(br 122
(packet 8 7 11 0x3489f5aab420a8f292853496b112461033923e52e12f39a9215242ba8f91ce60a26f21123829fb498e8fd2d48296b3988849d464855a15a51a357b0911a15a46d2c9247440e0e0af2779a3516a794a443cc8d24329121919e71da7846ce42046d34c4490c741228d9c90790ca54e4456a4d41272748885439075eca612a11237b9110b535c8e960539ae720d74b47c8ea61274aed71123e3f6222fe3af30e648451d76b63dd2195c8e6e1072292c3f4f31d10a93c4412c91bf5ee08ecb50a59519f483a222defd1213c9217ec1e4673558bd234a6a148e8ad48cb45194b17f5714b9697aa393c248194f9192347e96fd0b69e55a28f1d2072d839230e7037ec865299)
(br 132
(packet 8 7 13 0xc793a8c22b2b17a92c9d8eb117a31c9ba1e561476593cd4a497a1574b9a82f637374d523170f626b39248a5a8d7a3f42f4777e925622729312d348a323697469626525a5e962c7a790356c429e74b1653ce972d938fd0fd3d883aac4b69641ecead46c844b52203ba4d22ad46afce60b37e9e6fb032cb6972713723e4b2b126284a78c79caf64b1b43ca425e6e4940ab95cd45ed660e51e4a997b8838992f6b32b20e2a64a2f6b33724e8188592cd5623cc47d1c639bc9b8c714581bce564ac2f6b3378d8fb4ac3cdf641e56c7b192c25e6e06b5fa5c3cc0d264ac8387de0d5979cdc25e6e48457e432b177908adaccdd271b3286b3ec79cac25e6e0754cc85271b63d3c3cc90b1c8f95813e692f493accde3727489070af95f2bf573aa4e6f1b26e27cbd0979b89bd764a938d94754afc838fd9bbdce71d)
(packet 8 7 13 0x1171525ec44889114860622eb6446564a45097b0728b11a5cd411a932ba69ac96948531548c7444ad91711f2595af6722ba8b94c1429f1b9189cc8e6a24b69257398285693e9901a656a9b2c962229f652234b11617f1ba7a66532d0f326f6128f079188fcb483a422d51e444a392da7c1d1723ad87ea5b1f11154dee4b5e7377d9073cc90ca47b90333a22126a9d160e415e6c71259f84164b5393a3e565147e89788cdc12d24d3d322f6520d696a664626f2714e7324e524a4a9ce69304bd7e9226e6b9fc8f06bf0be2d4e62a4ea0a33ad3d320b10f299afd253f25a2a44b53f3aa66cb4f91c841e458a66ba2922f4e34f0eb3f06551824cbd24d3d2e254e7377e81d6bb4f0a73a8b52649b9d4e69312ea11572474fa4c0e4227c27e4ea3073568b514e733cc84588d295a2d66371d))))))
(br 121
(br 88
(br 138
(br 67
(packet 7 7 12 0x1251728d1551fb47ac945a6846a843688da38ab2d4215567d435262a5ff25b9abc8291a0d3051234ae0a7d0aba0a36ba48c3890b41868d7a6d249ca62093a78ff4686536d764e126b914249b1e6627c9917215679a4d3e461b4a11fac72ba36ae656cb172549074ac515534d3e82cd245c9b51a2fca5cadfb11)
(br 166
(packet 7 8 10 0x146790f2a12b21f67221a2d293369e4a992d141e51a459391160f28d3fcad564cc4cd031786b0c2a454d2e362b3330819991a53b09234fd330b4a043cd663739a7b5c2348b434813c8810b9da5166d07d499e43253c3e9261434f45b1c2f8a60954997cfaaf21a142fd408fd36a9d0ab9)
(packet 8 7 14 0x2b33328eac8c35f82be2f5995d24173338285cbf44acfebd29f0dacce4103334f93230caf2f52a15eb9469274e42ac9fb391749a78b92bd591331d3292524ec722ec356845e3645e66af5f824f598d91756667492ce4cc99c9eb3450d725705af92b18646dae126a357c5eb33912b578af5c98e49c12ac32ed668b47c796c5ca1a33883c443210a539ad461af330cecb14e1b4855795aab498af1236b9413ee2f0d0c35692353886ce42fab62eab149919499f8fb99bfcfe30c23481923889b572a745d8c93893d058e9284c851af6933f0bd51a0a7f0831fc5ae67271ba7c3c909929f5fe40c4f91d8197a490429b54e474a91965ea4b4f4f94c436724c4accfe3a656b86911a7910d32883d0446c5e8b391fa3488691b418490916b495663aa122217db3ce424d7aa9a09392d46d0869152679acc955e71)))
(br 129
(packet 6 6 9 0xa715e91ae4c30a158d4f3b91f61cc430e3e182b5888424c3a5cde5214ed703f4d74f53cc6470d29635e7e1534588893a682d69ed791c9498857c6e7e4fc246b34583814efda7cc46bcfe471d)
(packet 8 7 11 0x15984af498d745e8c127323aec144ae0e2575918f41848b0d744252b075ac74a294191a620cb94cc6124244ae6232d3191ae443987117e823f5d94b04838995a853d06131d938bd14765c8c8b8849ecc18dc34a78c353cf6fd9c8f4305ae0bed79c9110eb410f7395c94f246b51af39928b58e969283391075ac764e2cabd137aeca4b28ad94c1cab845c5d2645dfe4a5830d1270ef37c1c761211ba7ae499a6f1d25222d4f5c9118ecfc43a9e8f91195cc4286ca31e6215f1b14e1ed8f838ec8dfa850a71ddae8e87b122d709157c74ea4fcd70af499e43fc49abd8e7b92891891ca52536c142ae722635d92af44fc91a8b833dc764e4a43cc948ba4a6d304949418ec1e12a9)))
(br 130
(br 138
(packet 7 7 13 0x23e9ca7c5791120e2971193aad86504a0cc429f2d4ce9aa493324ec398925fea9056cd42349f20cb6da9893f5263a5242925b549ecfa20f3f24f791276734847ccc5e8a5d653f276184460ec345a645360e5a89fd363a10e398d64452724f072fad51a0b5a5c9c95c7d860f69312a8f13a1bc1ed3a8765a2d320af9ca545187d3783da751e491461cc35c5e7b4e97d7ab9)
(br 150
(packet 8 7 12 0x27c17e7e4cc27ce35d919a43d831d7b25838692632591ce499ca43491a24655e4e694fb04585ae0e6b527ca5a8c9229f270d68f28c2457b25092bfeda24e3a205ea31c519ac3f95a8b24abb488d60e48c8e90229ef59ad849289faae475d13a274124ee5f8f546053a7a2d5a24b075da44f631d2913e1dc4e887329a546d708d9a89ad3d1fb08574d2ab14f34de4eaff28e575fe13f354ebd582991f6156ff4f9864fcea2ac939a64a18eff0ff63c747a8753b8ffa3c7cb2931a5c9c3d68e2534f938af1333324a56d564363c8cf6264ae9a487246f5608a794f929ec7f91692d0429b3fa78b6cfc8ba0c7494927889337fb0e0ea9)
(packet 7 6 9 0x27f250a91571d83d044a4a59ed523d49a92954d3e475d16b5f662065ddeba99d564626aac888b0efa9d0de32c7b5c892d055249447aed22bd83ce432c94c7eba1175d04e5eb23ae9ec3ba3556264aeab3351234ece53ec1)))
(br 95
(br 76
(packet 8 8 12 0x30452e6e4c453c8e364b182928bb14783c951d848bb063a8d0a28275549070c751c8e967b1233d89bcd53ec196bfc3f8a33789ba5b0748c48dea246498eddc960fd259ac919ec4266ac1a788ea4b5d1768ea4b0912648c5497625275a59a4f626a9f60cb5fe910f5445fa2832d25b09929114a494c6c0b65a9841ae96c196bfc4de360fd42ca4ca2972d7f91563c25428711d9992b1ec438a93dcb60e2625103fd1e23252961ac51cce7b99bfe2ac3)
(packet 8 8 12 0x12346c4d65a2862aff1231d1824444b4927ec752208d889354765a910ff88b044a46c3f5231dac9a42d6364dc96c6dfe1ee3aa9039c5445d76c146c24928f625a7340e0e3f44adfa496133125a2064ace68d84c1c1337fc251a1337f9e503155090725a811333dc742570796895a062b1154b0c618fd34846a8c7f0ee46b0c499ce124fc8ebf44767e51c39d65fa6911b7e835dae0f094887121442c1c918ff2048aa0e9a30d09a09b461a2a2be360aeaf9f9ed52bd))
(br 81
(br 165
(br 76
(packet 8 6 10 0x650ff18e7fe16824566b2d0853594e43a349a9fa06ba786b3bc6e5a4dcbec9d2510e212ab34cb60e2144253596a5483af62a510a91fa969d62224f353f48890f2db29111fe9a9dd3e2232d1071d87f21d433546b0442454d048acd65a1ad7a48c8ddcc30613352528894784cb44b5739ac54ca2232d0fe4252723dce0e21c5e8348ed42164bd284d67f7a93141c4fdf74703ed965a5de7e09acb492f51ff37a489d096924faa9be9acee7b)
(packet 8 7 11 0xfe8b1167b30c2a45c9368259420e61508871dd53413483da447faa53e1531722b27152989358b829ee715939a5871113e21c45a7c27dff11608369a43fa2c479073f85943c243d6620431850e692722b66b098ab0d428d17701b8c73584bfcd24243d4d68f6192d3d42368fa0935969a461a0e46deb3924a7a88f83c25220c242bf441d0b1522ac30778da4e918af1de8e4cc4569f231eb27379ed7223c3791e418d66d18625aff4f90c1acde49d3e1379fa4449e2249e46433b9ed52bd))
(br 179
(packet 7 7 11 0x2f4c323e3d6467b07b244c75e8d71237ace6226111f5ca624451f3d94f10ef591a1441e4a305078bc24444d60de9a9af1617a273117acc410e8d5084fc45eac1b58c17dc9c5481f5ea56d04d247d3e21c7b27c0fa654fcd47ed05321acaf23c0cf470a2214be6f6387a9ad1f411329f1563d4adae58e10a5f579ed7a08710e6134aac4453ec1222558877fa651b15)
(br 172
(packet 7 6 10 0xc117a4c9ec349222461de3e993dbf48385593a99122bd9a883d163a41c2d699ae8914257b3524683c7433271fa84850aacd20f5245fa694e6223f41ecee84a8456cf683a127ea457a4d424a9d3da12bd2131d0592f4f660bf532611164a94d5084e9721b48ea2c4e6dec3509a6221f431dea61a857a173249ec23a7b0c188a2ca12c994888509ed7b0720e5ebd53315)
(packet 8 7 11 0x438fda3d044585c88754927a3d06227510927284d6d22245521bc4ccbf31237092661f5418d8b2d6e474f28212b418a89fbee6b275caf49a92310f1ba089d35c50a1cca49d111274ec7ca78ff3f67f1b14f8d94f35eb7233b854ca4a7ab723157417aa640eb1b5491fad8849dd5b12755922a95e8f55ac98d5c4b44ecd5af5b2462ae8245c93dae6b4f4ca7c4ea4e49d7210f4749d52273073a87fc241b5568f20e9123e41d1593ae4436b6a95e95b222a08873dc5532c3))))
(br 74
(br 179
(packet 7 7 9 0x8ac5c608bd8ac9c4ce2a4542eb1549c9ee6fb0fd5591a30d330ff8aa4eab8f915267095e8fd27c5591aaf0ab91848a7e2ebda794c61815f399aad4a2945a0c551a26b15a684e92748c9423caf92c24579411727b63c557b07)
(packet 8 7 12 0x22ac308acae8a45c2d57315a7ce40a66d348531dcf631c5cbf5024c5872900da5357aad722e4c118241c389b682124bccce6b0950a349a8a18a831e0735156305428dae89881ea8612285735d2af417e9091522aca9988ab0eaff84d048a883ad47fc56133596a64308776183db5d3148861bf40a6ff8a8f69f4c87b22ac32aca78c78aabd7215e284ff1526f0784af47e907618fd08f9edfac310d4890d0c350a767213a83a862b354082bd2307081c1e8a23f317ea2a81246425429f0f21756a28a9ba7e777e915212c750aae3a1e4c10abd05378489fc0c8b0fe31e0ea18ac74818b91ecc13bbf5323f4839094fa4415efd45572264928b93aa46823d11e23afd2757209fa0bf522510f623d8613e6120ec34888f30c61c1e2a1fc23d230784a857b59))
(br 67
(packet 8 7 15 0x4464f310b92d54213aa1468b945c2e56aa2c9e23151159c8a13482ec55862e4a91faa122e4b4fd0da69a09868194850925549721fa5aae4ba3d893dad2534d941fa69308b55c8c72d447d1553411319585ac564ec3888429646594d11685444216e70936817485a086b889b56ab907f4583590c10e4eb9424dac146aac4250a19723488c10c18ace48a98295c2449e5a45672819a9153f449ee7454e449e8a1828d8a92b7e9319c9a48ba4e4b5273b92795aa6229f06b538a10a0c5666a7081968fda48cb1866ba08cb27e6ab52888b1faa11299998ea93d888bf432d3f350961ff354fa848893e8b60a64435423f47eb0c25613ac33ca862b35408910fd4889d50964434fd21a7eabd2221b3910230d3b15509a41b5822749161ae6220fea7083c964e16b118aa7416b49a788b7abf53359)
(packet 7 8 9 0x7aab423cdab922e1fb4d149479148abd682811173b8609b49c8a717cd43d9156586d7ad05728d14e8b8a695aa11ea8d8ab0c2a64a1dcc37e9250c72acf6fd1862369223cff6587ea05eb15a084ea9c8b1827722a456c6425eb411278ab0e6a99)))))))
(br 97
(br 131
(br 149
(packet 7 7 11 0xd6a91528aac496963110ab40e3a21c92a467255c25303a39294dc4a9cd2228f03a2c761229a53623698ad641dc4592657a289d15e4ca2a266ae14e579d494a2e0635a3c8487847ae4888935daa4b0c8499c569a2b621eb9afcb6825643990eb90b5a9aac3c96a1e5322b435af5228f0a74e90f56d560a994a4c94a455a0f2ab27421d7a914790e7305)
(packet 8 9 11 0x54e721294edae8b270f7bdcdca9829f5338921aa83dceeab22c7bb9dae8b1d1155c8486b6b9a688a9eea614e29c38abcd6bb8b829aa949c8447c545789395f2115f15ad9ec3d95747aedff3303bdbe724b4549339c9a69a0eeb11be8e26e47529a3c841be8f2d20a54c82dbc3cd1e6228f213f6b33914740e423dc43d3c37d1e5a41454963111ee43e0af507aca47a9e6427ed66738b5583de8223c47ae4c32d155908a7ca65aa914f90a5b2725a4442674d7bbd459d5388a5b2782ce6b723))
(br 145
(br 61
(packet 7 7 11 0x292f70adb7d1ca6444fd139af890c766f610fd7b859a3bd4d61fa9ca9e1fc7ebddea6bc5aac929fa51cb3c9c8687751afc4568ef58887716788a1c4952288abc2e449ec256a465a1ae7f8a9fa8f29d2c1de4e3dc3ac9d5a153273d42655a51c59e4f4b48a832d0a3a094b26ebfaa8492b51f15888a5d9c8aa72f70acdee7206ebd206974711f2ba1dede997bc75fb5b)
(packet 8 8 11 0x1e48a89caacf2ad16743a5628f6f132734e556fd1538784cad45a9b47f115928777e9e5564145f458a5a44a3cac8a891a58a5c9e0b111228ebf4d68f08b9119b8fc0d2bf9b8de5f358ad0de2c4da1218ecdec2273377a9ac479ae22a7f35c2cef53fbdcd78b5583d6cea7a1c888afb3d1c6b8a9132fd3bc7ca393924f1127249e22afb392d3f69e6ba5851d722e6de8abdc5ca4f3908b4394b2a65a1ea9d055a1d7afd1ee3dd0ea99c80d74b9681de972d36de64e09bbd50e2e4feab0be17cfe6b0f79b85ca1cda8b8ac46b6a3))
(br 138
(packet 8 7 12 0x5317a6ba5826b73a7bec285625e85cedf4f9ad2cbea326626b4b15e658b84c8f27d5655b050ce19d324dc4ca74a085ea7447ca6abacd2d461374cd3417b475f81534751af4a0ac55a26f4d50532fb7fc948fa564acce04c9fca1055d64febda5ce5335186b8bb8bccca3cae3afd07bdee6e2a71f24a1fca38f85ca8e1f470f621d4610ea3265ee13ef756cddf622c2056a9928a3fd5e2bed67b23c1ec6b7fa8c5791e2e34729d471f1254dd5a0b92f9fd254d42e45f9ae8b3751c5c56845ab4ce21c2a50f453d8b92b51e086872b68b17e6b10e7b51c9e96292a3d8445d428788bd4d475c99c265595892782dac3f4b50daaba585ea7454e1e9982a3e5711)
(packet 7 7 10 0x4748184ccb6c22655a40d531109babede51d2d819591fb113fe971f10d7b937152f78e826642a97fccc2d72721e8b97e0a52c7fa3a99082c9ed6a58ff4cafe4a5648f977334adfa2c5372fc3f63e1ec9692d54c9d7f4b25a1434b7ecae2331))))
(br 94
(br 127
(packet 8 7 15 0x131263250949d4cb1b0518a955854c1441d1d3fa8d9723152a594b285331ba791b29a4fe46a992883aec20e695fc6e660319af4d8da5c12e634c91b25522b37dcb41a4922b54212da5d3428df7111467a9354c69ecb0852971755898c5d97075c88511b438a6b12a33487f20e5fa5c2e4fe2350ea3509844285992e85b087dd3483a4b550d23197e0954f86b519a43fae4c361c483f9a43990232c519974b3f986f20fb110d2a1a492532222870fb88d2499852ea68730d34838ab10e1f51e695197f2d2924ce0f0554c54456964dd470438acce4a45492cc6364d4bb46c9695722a879ad2e0f09)
(br 139
(packet 8 7 13 0x11b92c8c1631b92cc46b846d2e6b10ea320a25ca343b2d7209365b5c29a8224f3352e6ab942828d729720e98c9424caaa5ca35cc15520b3b2e4f2341c8d94f8692b82cc5233909ca1482a828eaa55e196a90854f9415494dae2375506b11b359fd2e991260fb334b829a5d0ecb2aa4382df4143a3646e734f2998183a8d731526e94852d2f2b9c85cd3dae099d64c2b9091a0acc123418dc1c578a15cc563afd09156996147399a9417ea3646d359882e667411622b443ae6662d74b156ad51ce4505260929905d43a86b31b8a84c943290285971b4397528557411765591b2ee83150b1d666e24d2ba0c74aba662fa872ad37a5cd60f09)
(packet 8 9 13 0xb128e72911261dd462472d48ae43de3a1af2d438d74f898c5423d0e10f0751cb556a922a1ee733f8b16b92ba38a90fe35cb919d9ca11223d54b39a7c49cd796840bd62a56d4b7ea1e464ac7a8f55991b2cdfa11e4ea1e2a9fb5a646b8246a72717f31548d78ac948a9ae46c6b86bbdd15a3c753efb010e7d83ae49d23e4964e21c4992ecb24a3ea3e56a902cdea47dae9d4c91121e56e4e95ce522494f524c7ac45529fa98939ec599253da446b8249ed724943ed259f9ed070c624a8fa9a7d232d125939259891f127889248e92798c94f610e6f14b96aae0ea923e41e6612b29f0749ae49287c568e0615c8b98a8b983835cf54ea1f39aea64030a1d9727065a7ca3a9bd673331ae263394891d54c964705)))
(br 127
(br 88
(packet 8 7 14 0x23b6113fb4c944c59641483c744163aa9b4ad4ad88b96b1141e974508d21e0e2d6224d426b333da2f5723f25ae93151432e2e7dd2445cfb4881ee6757aeca61ac104d6667b8f893a7d31152514fb48e4f616582ae7b998cba5db42675b4b82447d1eb2cb9a5cd432e9f1d838991f6a992c849a8bf17d949299a9ee964c493cd596484b685799632caaaacef6d8b8b515b559b64f4b4760e26ec11074c6ae7dcce4b0916b0f34b0f2ad0f323a085c9e66a0ad3cda64a0a1099509ec93b2ee74b839174fc56836a36636b13f9a91d2b66efb88c5445e8a98949032d565da5d74a112a2febb7da08a90989b6bb3f043a629fe0eba54ca447d5341929312bb4111784a534528a1498a96b3f24e4bd14e38315e7d933848930aaa14c9610ea9954c863b1b)
(br 141
(packet 7 7 10 0xd64fcb48a8d72a65b4102662a6b3dcfc1774f96896a6496a365256c2a4b529a99968b9196812aa63a66634f126153655a863d25333f8ec8457662969272d517888bb8b935cc7a7cb6520ad8897c468368f26956a842e4518a33aa64c22eccb1466b54cb6834b)
(packet 8 9 14 0x1412830729e069b1d9e8213ea306bd8e82cba6859d334192c545bd7b8383ea3e99094b051a27c7f4cd9d460a992cfc12f6f358cb9fc3b98e4a50f6f65d3e0b2d29229f5b29eadb2e9a4754d0ff4f83c8428e3e58451bd62a47e4247c8fc862e26413246cb5832911f9688d2662b410266cf15a08c70c7518ad8ad063e4d44fc862f4d6584fad2c122e5ad1498a832d24e10eb91529f5a93707f56cd421d960fab0994ad51a7e2e2e493bd44cab683158891522a96c148b8cb2472d4ca133521365096c8e0a32ca11969aa9b2126b2d4c921849ec30490c5c4b60a1898aa436d9aad57225c4466a7f0e624735a7cb41ea1f712633f82b67f16a75b6cd54d3bc853228450e2493a432d0a3bed96128d1738493115b278a8b514669082a9b3f8aae5090b288a8e23d76a996d060f4b)))
(br 85
(br 145
(packet 8 6 11 0x839e63a29e7d20e92c7552af1152727910eb55187d27c9ca2a8d65827cc76592d92a74658b3c853a974cb5c12126d3e5a0b0c9ebb2d9c818329a7cb60e234a925ab588851b049688a9e4a9a687f0fe575213bb05334f22a51e1e90c5c2c3478e92b2629c8f51ab565ae4ae883cc56a262a987830663695764e28e4ba642c379a59614a69f07908252494ba642a49960d342df29a7c1e5a274c11020be56e1f53c694796ad42d55228e93a2d8221e9d0b68f0f643ea6794cd7672f5)
(packet 7 8 10 0x12d7a92d6bc7c9291f11160a0eb55c8262b543c45eb2725a3d4969d46bc963e5745065b1115f2593d1c4d59611a23572cb6b845547112aa92915a0b2e4f170cb5790706143a1ecb5c91511eb0ad4659077a9b44b41ccfe3b8969dd168d5cb068e05a8a987ce60e10e9d272b50fe4b4e69960bd432d2e197150e68e886b58393943d2d12e3f887a6439ad4ee8d60ae6a72b))
(packet 7 8 10 0x4e4a949c49ccbaaa04aa90723aa91333dc9c32d2b63895c1c3eb2d731549d1c35e722baa9065b064e98ce61a0fb49ce40fb1549b2c57672915cc5c88a5624f1183837d2c10d43c9e228b519112ba4ce2b1f092d3cfaaf3d85c96186a1c86a7c578de304aece41f573214385c8d79c9bc5ca1d323d10e4c973152a59723)))))))
(br 122
(br 136
(br 97
(br 80
(packet 8 6 12 0x2d6ad9099b8454f75b8fa8c4deb6bf0a394856cf6ad908af27e2bcbbad9dcf70eea38fd2c909ee19f37243471d8d61ee51e426b242456de23ea328a9cbdea61faf720f21a3e2d56a58f7094ce643072729b8ab07b9eecf695688f9eeab6ba8eb723123a292319c9192347eb29d08751aa67215b3f08791ce5fa33c59c9cdde9615b452d335a3ca61251d3f2ae55e8e9faec59eb24feae1fb67a396b2a49a99eb7390bf21cf64e4add5c22c67a0d5b4733d2e431313a23c9ba049d3f6962d3471079cd5c33bf6262533f133371292667e9cd5c948abd1ca3ca4ad81acb3558acded6670af09e13eaa7756941153378ec1e432b)
(br 84
(packet 8 6 13 0x4dc55c8c4289fc8e1f3906db49238786d1ef0f26ea332895d3495aec5f895d350f3f5ac544fc94da68e26656099aad1c9bac36314755d9e4648c19c7b9ed1e972111328e7213d9188719cf3a5d143de4695da427dee52d7e27b2b43ad62a2aca394755c8ca3cac1ee3e1dc8b258a31ec674cd2e4228c15ea555c8c4de422251f82cae1f8708acc61e03599e8f21a58253552c947a5c86262d41173d5aa1c3b8a52cc84aac3e576b083528829074c9cd5a4ac448f76713d95c3d7b09)
(br 76
(packet 8 7 14 0x91d2c9f856cfd9efd09f918339fc33a1e5715023cb59ed8e5647d2ba5c241ed4644c2b696195467b8483d939a5c7ca587b9cc8dfa19e3dce41ed5b4b908283479caad2308f56d2c67670fd7983f99e35c4a62667ad9ac17a67519ec79aae720678994748e966b07f528234b2850679bc544689b99cca61519ec3dc849dcb2243236baac29e3e1fa7f89aef262ec2b331a58a5b3c7b9fbf4a485fa166e2631f17a67cae97090f78f840a9cf79f8f72574b9bc56fa4922a21c94ddd3f2722727f90ade15b6913b2194d1e260cf2a9fc33e92b513733819cd6b543c54a0bf433eae253473387783c865609d89ce42d4569ee722fe96fd0a315e6e27d0e09fada8def1509f16a77ac94b28cff2191a2c29d56456d651ca9939206deab9189bc841fc23d2737bb883ce487a9cf6570f)
(packet 7 7 11 0x2f61e4e441c765d428f43b915368839750abb20e1ee4223c47a1e2a176773cc454bb36a3d6a1dd0a8d090aed1a19443e0e43c33c24da8d42a9c5aa2a3f50f14d7ece47ea121ecbbc7d239c9750aa307f0a30d6673fa2c52e1219c45a8e2a8f36a94484a9ce6560e28b11622d467f256872c88a91583a3c35a9c95a1de645487c1c4786b46a9d769d))))
(br 132
(packet 8 7 12 0x127043cf54a2628f448892af3d60cac3055a253130c9d4eaf2b9ed1c9392b27a43e0a07f4ccf424ea932a8e37534f86b50446d1c51d3ea910f829f556bd122486ee1ee3e252ad938558aba4c9c5c927478b9ad92715a7b10a93a7d574703d488992867249d293482ccceb92734515a28c509b44e52e9122ca4f74b8986383aa3e0aad029caba5df67b6527a21e6e9f95b3caba1e2cb4904fafe6202babe97354c67b570aca1e8a52e6a0c1adcd67b378d8a0aaca4d5cabd9ca3947b1c149a821d568dbe9155ed2e4e2ef4b0d74688d55d5c4e67a4dc94d1c5294245dde96872ae235721525556593d1d8e4f41b51b5794c1656f3)
(br 160
(packet 7 8 10 0x9091f27b474cad487836d364e2b68ec11462c85dc8456c542ed4b89bf5322b65dc844d41fd320fe993ec868f4b55bfc5d459c3c21e8191c54958479fe4610f230a3919666efd4caf45a856d0f2360843d6d059c82f60b4793851cdc31e972b0a5a25565bd395089cd64bd4cc8dfa0a6d24d2a3043a064693a7c28d1247e72a1146305274397ab91021857a21c43c8c2ad472745821d46b987a662af3)
(br 90
(packet 8 7 12 0x28f3193da52129618183cad27a994ba3ce49093711ebba58a5cc53d8dbfc24ea29b4d21a440c742060a43a35721a51d548871fb5512b7e8fd9c84adfb4911ba4cf4af65087cf5124548d91bb5a26928d1159e9374f4a31d4c9454e44f533792921034d436725244ad073d4cb049588fa8e724ae7b154fbcc21c4fd0f399191d0998e87ba653f23558a4c9c4e6463ce4f65a584868f3904faad4b9e840dbe732313ea592309f89d6e732711d6394b14243d7e2a2cb4b243472937d93caef241c486972724f2b041a1a6b052d034d79a2e4e4e4a6c15159592b089ce50327b29a444e4e44e5644c49e6f2b4ca7ed6cf)
(br 83
(packet 8 7 12 0x1539a89f90a740adb7ce4d2c122a486ca484594abadc9c9387e9a447aaecb4b899212434724e1472742d6c93927838fd34d2e464149f0c782ce443c548e94b9491d63c8656cf2469399e285fa14487a344748da490248e1e992724e502a18a92710eab21e9387ed2636992922866249c4ea66724349d13b393f6ca6911b5f939828ab17e9ec6d329f60bcc49d3a43d271594ece5820838a935b2c9c52e424e4a2856d6d4d9cd949f93c4c82831ecb059c93d8a89915733d549f90cad9e135293290c13acf6af1b22a4f6372b2ca5348d51898d943069b3982c9de76b)
(packet 7 8 11 0x54856a74a93bd1c8a82a5152da1cd7227474faf44f6424a425ca39bc548ac9c4b91b21a591d17e2f54331121aacf636ff15593915348a683da764327b292107b90d2c275219a9699cc9e265a5150a65593f2195b3c21e369393d10e9d33cb6a7ac19c8ab52d0f27e21e6e526525267b1b4adfa296a327a256fd43c9e906a3bba1e2af3))))))
(br 132
(br 121
(packet 8 9 11 0x4ac2862a2d33d93af431e8e2c33d257311619e92b586637793c1420ebb99a5641c98cf4244b7a6ec19ea7cae8aeae6960da26556c19ed964e2b6a129649d579ecc4594fa13f2713e8752b0637352b6638c70c182aae8e26411ec350af62a95829eab8adac5190751d322f5720fb6b2c34755d2c2ae8e2652d98c142f46ba651e174c15c8829c45a4a3b596a9907d4cb05573d93d04469322b420f2d519d55228c499073aaac518852ca66823f4b48a3a59699ecd4a9988a927b07023516a7a5b3c5865ab28b4cdc9e93da7c6c5865a9eacb273d8ad07956a2cba8bf969251aa54890d0238d75b9994f8d834d9e4ea307b10e6b998a54c636bf13221a8d11b1533c960da8d0dacf26a992e91b26a7ea1a790fd1e91a8752d2d4329)
(packet 8 8 11 0x264236264b48d22d469104b9ec831862ea3e2616badc9c9a8a7d66d71351a841ecf2272a3a6586fd0bd508792ac23d8644d56a156851847ab43a4e503509ec9ca068b48850c4ca384cb0e7b2195c1c958c7296738f89f0f629c9f3a8a527d17472624ae5b539393d13f27069accac11ea58f847c7e4f5327a54847c9c1d6a72b96d1d560ad15a99b0aad962a62648f60cac5ca8e08d56b3d2212d3ab3d831315ba393125ac10a94b58347558bd15d3ad6ca9ab451e5a069639d55ac167c9e7305))
(br 96
(br 130
(packet 8 8 11 0x2a6fb2321e49c4cc3e9e9f05aaad02152a509f44952ab36d349189f54c3443e4653c54c8efa1e69f2c25853f239e835caba7ea6692e22674b1562a5e74f34c8e1b6910d1162ede69f08ba78869b682ab09f1069dbca05121e6a50bb1164fbcd4b335494f2044d4ccb447d074ad562ac2f9321d54149d5628e8b67d5cf6147559474cdff574fc841ed3a49c5beab234353e0eaa325c1ed5a2b4ea611464fad4122693593d2b4eaa72d627d0d9089d2c29f91a2d9e2a6a790f2d14f1528787cac7990fa995b9a8a9aa6d62b6a9c3e8f2718e1029f5a845a7c63aa68f130fe54e1e5352d10e9f096dc6df0f5a8959a43488a9f0ba4b49a75aec8d5739)
(packet 8 7 12 0x14247c55134fce422d3e27e42a521a4f60e2b6424cc96a66733528246c27e3654ccc8a9155a4f3415295d0fd50d0417ebb146d78dd35320b952ccc576364e93e9920e1faa1147839d5324cd150a386933b49e45dae4438873c9f47e92d2927d3a8fd50a654b4190bfc2ae964b48391ba5cd53229c4584922d5243c8b4f90d57420d7e1172d54d348f82fbf6368ad64d2a522a40cfd2067b9188da1e9d08fd5c9181d766a4b4939ff1503ba8d570fa0a6662f3))
(br 92
(br 144
(packet 8 7 10 0x12b43c476570711d9c92b1395863b4721e8ed3e0f232823f5413787e8fea0aec208fd50875284ff1d4c88ec1c0e28d8ead45aa6556ff226266464cd238280f28b3f852a2d021427b4cc75fa03fd775b9992d2da9995c14116f791a562ec37cad4f1d83b0c2b28b4360a2560768d45cf6521273518622d23294c9032cc829d427424eb68d4893382ce4f6226c3159918566468b11a5aaae72710a3a4e56558a5061cae8e4f45a663a0619e6732912e55916164999071be468b4cc75facf)
(packet 8 7 12 0x2462a5573914b7e89123a52c568213a7eaec0b23ba15436924532ff11d9c88b4ad02256790ab53c4d421327b0f207b46ce60a8b4883ca051d14e22d32a5a45facf23a5388aa351614a46c5452bf72a4c823697151168ebf4469524e5fb7140843a2c0e28d45a9c28e0e23a7b8284759e657ea65223f4518692350f1511a23b1511d8ad84d33305d1fa87a5946a708ea8d0a9950882ce4869322654715a0bcc91913508bb5044391589a566d12328672a3838cf5140db4b409330db4b0ff99a8d431579883a9452e543cc96ce50e1e74b3ca0479a722c24ce1af3a5a85fac3))
(packet 7 8 10 0x3a97c1d5427b2464ca8c38895a4cea22c33d850222c5a9dc22e47614cc1c2ecad4c81d4f6ad27a99d1d8630c1f54a2d4a56596918761839c4ad27a46c49aae9e20c65106bf28947968526372d3aa663aff087d1d564a52323a27ea386b0e72246147a7c8e3aab2722d73f958aaca5592b35b99b0e0f05)))))
(br 136
(br 88
(br 130
(packet 6 7 8 0x45c9ec7c9e89722eaba5a732b0a5cf63eff3124ba964fe4627ab9156c7958c727ab92b72b9cc4c848a3ca509c280ce8744c241858e15572995e8096712aae419e72b55050331)
(br 80
(packet 7 7 11 0x4847d9315ada430d7a25d1d9084842acc5fe871fec3b4a64a286d98a424c433c8656b91fe07721a8561cc4a58a5b0de6ff24a432912e55545c28a2a5c30cda21cc3315e8b6aab4b90c2484a964ac30c241dd32b95e8ad0ad9188b15a8698455a1a853d9dd8739)
(packet 8 9 12 0x24612f590f6ff0fb099b8c1132979584ba442457225e13219e84b88725d22b9095cde7a47e8b091864c44b9232b5c9374ac246b331173394caf461a6e10691bc93727a605799bd2e1225d2b2562467a535c8adc4e73211ed544b92b3084bd6c4bd552221c8a93741bcd391e69cc34d215b7fcf498af61244c1eceaff4c8910ad30c346383abfe4299145226915e90d1792a923217fa24224ea95889246624f49790c245215b9593d98c244dc8da973d7fc842575b28f31848ad31d320cf0928a4ae12af24512bd0ff4c452d235944a730d1ed044f59e0ff4267a714c8c742427a75a3bfd121873123a30e6277126488e20933bb0e6244c95cc4d3391fe89409414c479a242262698ce61ab5)))
(br 76
(br 94
(packet 8 8 12 0x11f7ba7c4f92b27e1287256b90974fb5c4ad7256d4b67b0c40c8710e5712398b0d7e0cf29226186cfaacb5f613f372464e63ec34246b90e5fcc419573133d88735c43a7c61afc3f8d744cf619c8fa266b9ecc2ad19d9c4e63e4741ce126ba7e6e5241f74994c7c4f84fd26132b8285d93e8909fa3cae261ec3fcee9f06b3f9133da941dd3ec35f924141a9acc9b95b95d26122fd2b28e9f988912fe3a3ec4560b2b1497d9290713f9770595a95870f091bde3a8487b9cc8e9fca4c254a24c2fcaeff1069f0adc24a599e56874b827e6f390d79bd24408f6224ff130fe61afc9210e919eca31ee3dd234b9cc0f697529ae56d0f1b0a379b1c35a5a13e8913ebf98bfcc2a1)
(br 97
(packet 8 7 14 0x14739ca53d14b5fcc451e632b2829f8abb78559fc87172559dd461ac1d95a1ad228147c8c4aed217e830fa2ed06124d67f0d68f9692b2972928231177539ce9259ca190829d3a7d2522569d5f91533a0cb211f130cea14084868f2b0d619d1e4adaf2945a943ee923fd7e47c23d5b3f11f4b292246ab3b92d2973129694d257e49be9231234faac4b496ca68e21cf39fbec44cce0fe9f5592927e2050b3d35d2ece17e7727b170bfa3a7b2345b3c15a7f1de0a10f39262f706bae67221cab7bcfc7b82b5436f9cd1e2623cd715af715602ca1546a19c9de3e2fc5fd1c2b68b9e97e9111e5f8bf7b88b3bab6467b)
(br 121
(packet 7 7 11 0xc727e9cc7c172c1a5cac9593f0ff24d2d7f3112d9484f925ff3d23a4e63e2534b95896ca44fbfe7a5911ba08a09ec47dae9f828a70ff29e7a9f43a0446e6e46d8228ec647c2b66e6910594c0eb2564528bf26e8760cae124dc828f7297f84dedaa514b1172bb692bc2c147b23e9f17dada2b419887726e7fafe3b49)
(packet 8 8 12 0x849a435e627b0a3a96564ac95d4c596124ae2e893488fb5ca9acd3e310bb5287b27e264ac7b0f71f6ba048fa566bc849e8a36b898d6e3a2cc9b9378eafc2132d123412bcf4d64c53d25a11b90d067a7511224d7ea15d8a121c1d69213c49498124cebb50a24f622747085adb5c8d9cc2ee626926e25cad89c742274798884cf6421827551a7d56ff23e89a624a428e272d2c92914b3bcc6923fc47e12b30b33aaaa3b97e9123e8d8f7398bf7f8f725e26ad3d8949474b46c555f61558d9d67a52c63acf55968c716b1f16b2329691cb67313b287b23e47c9e955a3c866f4b1374f6ab1b055ad68e14eab46e97134f889ce53f27e5909692275898fb15b39c6e6f2111b4891b4def2849377dd263acf))))
(br 92
(packet 8 8 12 0x35c968459ed4c25d77090f6116a72127b82942f322e4fd3d4b45ac4dae44c1315ad4c621aeb516b53409a60a06d2b923414b534d951d79aac47d0229d2229de616a48d4e4c60af3348ab0914ebecf648d1312d52c863acf1ae1431b25a51e7313131257054885792b4bd253944d4d1d8484b9ac4fe0a9319e799eca3a6e95c75f6bd25a167a5a464644c35cf71f292525472917a89cb4285022631f84d84ca4a5170918288f0f691a5c7c8f843a843da8d23233b8d743c91091a48872ca744996a1b448d46594288fbcc47aed3a5d01dce28f55a0451d162ad1e1ae8f0828b1f93f49a967a0509ad228f20a13b05879215083e9028f28c5451d7613d1ecb4621954e23c871953a102a723c40c85426d1162854e1c48b3f845c148986735e0a7f47a9656c3)
(br 80
(packet 8 8 13 0x692424c443c86970914190a92484b2a934b84a942d5fe4ae121ae8b29636c25461223289f4489b8f44f894d23ec7b869092132912b848918ed24b2a55fbcca6a823fc89cae92123139c8d71af2b226894a5f62ec9f137149a5a1c25e6e51e576952843912ab12f1d226799eeb63cca5d1c79a927b0a5a1e8e9f988dc9b93726e7b3f88ecdc9b88795d1ed203d8e67f55a249725696a1eb635c5f8ab4395c7b13ea9c7c2fcce4ad3e3dd1e626184af42765628ea5afc55ea689cacd23dc7bab490cac48cee204695697c23e2648c7ba971f3b848af42762669569ee722572117e8194922f0da5bfc09fbee1ebfa4d1410a915188521a4921a5ea457f3194889af43ba566d11e47ce628f2b5d827d7e9122c8fa5a9612c3)
(br 96
(packet 8 8 11 0x46c51cdc5262eff0a49d66e10e758dc2494865253053484a60a69988bb17e732568b2367b0e69f0a59953e8784825e4259141a4c5c98937a4c25fea50d22b4898988929495c861214626f4b4391726e73065a7d128736c25e63cc9f1e64253e7710584847d2d132530534ab4526123d92d0d3094f84fd9c8b8fa5d11398a6e692f22db21a49d682897faac348a74b44b9ec5168e22429e6269a5a7e262cab57f9314dc27df68f898a7b571773169faccde36730ea569370909d6ab1b3ba5c2fd22568752ac569ec488ea9f3b889cb53111b5fa6f4934d2e12cf)
(packet 8 8 11 0x8ba566166e4ae0a29652d3746d7e49137b08a5c867a13735dde92757fa945186d0db05348fb22e6b116bb25a596934b52b0c9692d28f2b438586b32d9b8ff10e47d3e2bc5ca2a5a4dc9bc7ea785599370c39596d4e6530516146e6e2976d41657410a5d865623af39bcb6b64b51f44c5f94651d3f0f98af4898a2bee3e0f6294d61667b43bee6e2533d44c2b4f651c7c4b57a15a2b5fe7bbb83dcb432a8cbf4fcde961314dd7f7d149ac955909559e9d636cf))))))
(br 132
(br 130
(br 96
(packet 7 8 11 0x45c2c48baacde53cb0d045593e438878bcf54b2b1633318e2e4ff45d136792b2268bd2c9592b90d1d562b72b4cd1718e52cda6952cb4399293495616498d8ccb52807590dc4a9d8ec32d2cf317f8ab0e627ec6a59e95d1feb109ed75f60ee7ba5b3c53965574ee07328e96774487747aae8f1f)
(br 88
(packet 7 7 10 0x45d7d045e728925e56930934388f9f66267d1c12f2ba092b9c95d19f39a3b1c5291f257799492b243559994f25c65861cae3f4b988891220f512552567d23e949143383f9549e3092b4ba567a4c48b84b9e4894c57a6f21e98a4e72b913d253318f84bd6c3dd2e66ff)
(packet 8 9 12 0xbd17aa522625c9ec3e57690a595a263cc448a595aae1f5b0c39491f12f337fc844ace64ae424aca9889a3855d1c7b6d1fea3c865a2265f55395d6c495ff3310f3fde644c5d54b2b55d1e9244c95c3d7a52c14ea561d7c7f93f470b31e8b35e8b3aa86bdf4c9e14becae93538fcc42891247ca48c324cad4a061d2e3f2d0c3476b7331872b90855b5c2f626156d74f63e7b12a1853229cbd52b0e62b911d5291f679392ed8628e1ec3db0e971f18625d2630d4e3cc4c4cf5752cace617b3114ecf18647d290c38fd4c5ed1e6244d1f2268fd2d9e6f07b5e83daf6961ac8795a951e30c61a6459a1ebd5c89ecb4294679d4f71f2b645c75a58711d52e242975dccdfe91)))
(br 127
(packet 8 9 11 0x94b044a4cf13d65d76d60775fc76b7370a155832efb5d5892da3865852cf65b410509fde6584a09630d6089ed1d9f298b896a62bd0305472d5684c4f6ab30dae2ce98cf461d868f298fd2c2c642242978e91d27a850a190a3a9713d4294112158d542af219bc752f5b3d85894341283171423ceb655e632915b286822ae55de70d949ee962525ecc45ed6c9484854245e7b415297b075dccc9ea3a262264b19ed3ca2d7c4c556285e74b948aeac415590c1e6653d572af5d127211762aeaf90c1c06bc0d2532243553cd635b9e9d44a452cc52a17f33a494990a86831b)
(br 121
(packet 8 9 13 0x4f6925ea564ac5ed649592b9ba4e37410b6d053210d9cabc43d0e9358ca42925ec3c4f55627a992aeb1073ada85271ba09371263d9470ba8558d5e533123a4b65213e912c66e0912c6b3372af298db3c31e8e8b843a8636142871120ee5d25542999495958b04989319292b13d4c4e643e8e21f4763914578cba582fd42a75d85dd4f1b04a986a1a5cace6710a18d8579964f58a1c52ce625a286ba69bb84393d63379492b05dd3d4f330e6194bfad853ebab163cde3a2c4a28aecdd0da592d163299edde2ea5)
(packet 8 9 11 0x52c2ae65a7ccc2971f23ebd4885eccca5c7d633912d83851cb63f47033850d76af479583de5a99c7c0a1a3d76af2bad845aaa266af4783939073adcdc1225cd3df60b97bd3c53def53adccc55e6656e6f1b67c743f94b518a5a8f0a03bcb577332824e6532b83830cdc9b8cb21e52a121a9590d10ea194d044b53e4a562252b11224354a2965341bbacc8ea8246c1d523419988ea5d2d0573ad049c82aceb6da0ac424d864e66e4e50ea194c1d7a1633930cab26e4a69f1b055cb477236bdac858d3c25a9cd1e7ac394d2d9f17))))
(br 96
(br 148
(packet 8 8 12 0x40c40881aed4aab06b45903538871974f24628533773d8cb206a7588810959ac82a9d1622c873da942bb4b10345d66ee0773da869e995c8286368fa9c2584b8d92d46d1f27a8c8a88fc154e22d1f5188da3ea33da95aef320a162f38182068b53bcd72cf11b5588db2d4a51d15588ab25a1974ba4a8c34843b2d4b410ee1de82b10a308765a9682297470ef415894e2e0f6a304b9de66ad22e25c4153a695691f40e8e45de6ab07b14b51d059635c81146910da51a3cd2a50774888fd2d03a3ac4de0f6b91462aca5a8cea07f50ae5774703da869ed72ba8f91f2866221c50afc5dc8aa3a4bcd32ff)
(packet 8 8 12 0x44c89c8c6bc146ba5a1436dc493e266172a14c9ec9f5284bccd2523e99a7e0a4cc246bb655885d9f424512b123622aa33c942a5a0bfc349035891f2953e2c48a829e6953c0e464ccb1236b90bf5095917733969a69aa57991b04fcb5761ec9f50ccc8d8650953da84ab5d8a34fa643cd122fc2fe927952892cb42fd157981e687a5c6c5fc4e92a14cd05fe267252672122b8122629cb991879cfd538a89f2644fa9c3d93e48d1334d642c49f4c89f5399e8f0314a7f8a9ccd7217252a4a7b1ae9f156616661b64a69acc7c7f852ccd722ac559b47f972aca04d21a427e42ab14a3fd2af34ccb60b31))
(br 92
(br 148
(br 97
(packet 8 8 13 0x51af441d2624659348499e449b5d7a9d22e474734783c96526a5053d0e65428873c86d10e52e9a7912a528a5d34873ce56c2810991447a43c52666436977d23f051892b20a4ae1f5710b03b481ea8c49a7411526a506ba760a2549352944538ab2590f294ce813ccc423d7a1e54e19e99458409b42569382c1e1e911e64acfe40d221b6d222a12b87a4e734f29e43a460a20ea324c24ce224d0b570853bc7c29e0e2468b3bc0cf2b10bb47cb60f6ff41e064744a87149a945d8953ca04be20a0cea595a4c41d76a5cb4476570345c84838bd10a4e57b67518839e435a1442a1c819dd6228f2b53ca7c3447cf64790d3bbfc428a7528a7c54ce4e52351c5e96246296974f04cb5ceeff133a7a0e13f839c4588b5d754a6795c7642a1)
(br 88
(packet 7 9 11 0x179a2a3a5161f9112e4ca8412e1ed222f69e799c8174f3598eb3c5a4819e61e48d2224d390459ed9e918e90f1f6cf0cb28c8e9f0527e9ba5612645d0f2b02961ea729657647173ccf68a31c33cf27718e244ee99142a72ae5f21e622bcc724429d26488f44490e4c9225104594e6742842c5672a122a24e2e142af11693ce98522f71b989314e8b12653a16ae79a7bcc27f1b26f338e85f28450a65e6ff)
(packet 8 8 14 0x2046b87153cc44ae4214b1d539e46b8775081e696d74762e0f61a6e27f11b0a1a5c5d65348a13db5c99899c5ca190c754aff2625086d5394b2851d8b8ae88a98e8b29ed222c45b1ca73cddc28465942fbb4845a0443a84498877dddcf27b2e228c40a2cb090398c14f31d528851053da446160a47c8b3d848c163b310953487742a8532f31564c448a664623a997f81c5ae1af67a98911e63b61065a1d4614669a5a862ebd0f622f4f17a1ee9e919c891a2c4ddf629499c55169312345a9de6244266459e6624cc8b48c1424d4a4b43ece6a799433a06a545c863acf)))
(br 152
(br 142
(packet 8 8 12 0x1867b33e0747132829ef33065c0e4619eb58d8a3c8caed4c9cabb5b8f8ff998f7247051fe67c84ca4cc99d5ca7611fe46d9e29479949be9244c9eea10de6793379a2cd63fcf7267052424157b2d067c863749ad8bd33cf319e8b1031265158b2c799fe2431ba4891b0c91a36cf96d6cee1e67fccc90c8cacc6ca74f014e6750a9453957a393fbec4d86126f312e5aaac40d8615fbcda69225c498c34b4939fa54618979fd24937d1560ce58a4c2d2f3a7a8f0313379b2d4a8b82cac67986246cf246c39695329ecf8a8c32d6486f3132c695cb44ac23ed31361c0e8f07)
(br 130
(packet 8 7 13 0x1237b94795aac1124525a95147a49c5562574953de40896bd1e261af3f04c9fc38a9e0665d1e2b6b053c0de68792d91d3c8f93923ef3ac848a56460aba3c4c3ce474fbb9ec958ab5d8ff8f8bd91d4c44e7a9589728f034490348481dad4e43c43d26cb0a790d5c32e7a95c7e664844ae8e29d3d91c0e9eb111348e0652d2b8f85d62b4f12622d4b2ba491f20f671dc24d0e206b13b903296c28b90899c849e8ef0312248c37c3ca240c4eaecd21aea5087a3d0e83c8c8790f5197cc32d25656d2b3bc7d2a2268fb5c91a3f6720e35e3e9197c06ba3c775f95c3d7ac3)
(packet 7 7 11 0xbebd21e31e4623f1514729e7b1161167753ac60723ac887b0c8da3e52d421431b3d91f61a948d829c9342c6eae1dcaec6e3eb1a6bcc89863bce462ef1b11361844d1fa5b0c975283da248f87b50c6d32d720e124f641d8625c6584cc1d434b29e55e672d52aee9aff)))
(packet 8 8 12 0x20e933cce496a941dcce83841d42a5b0d35871712e26765142c322e286662667b102c396aec4b8934b5761ec2d4febb61a669aff17641ca14c92d0c731a2e9997c0f6971fd32a1528266979bd55624ac3da04538a1529074ce2e0c2a1142a54c9641e54e207070792ea84eeb11499fa66ff1239ca662948384598ccea195d85860f677035d3d3293162910935297c969624dc8ba074f207074ca2d9f1d13a35d5653d391af3fbb9492461174795aac4fd334989fa669352b3e3a1594ac7c4fd332fa4c959074ad26a50ee1dd564ac9fa4d4a99618a5a4453eaa8ecccb0899a4d550fb8bd869f3914720ec30ce103a3a4ec34f45cad6305)))
(br 148
(br 127
(packet 7 8 11 0xc38fd2c28643330914b91fadc8c2a9324fc86d2c4cc8cd2ab18e12323379238bb2cab93111547cf647c8b9d5568922ecba58aeaacc381d1c30e8e4967e0ee4deb67b9994118342c9450522998dc744a8af8a877282954294b14b1dd97234562e5a4952db410ab9288fc8cf628d9f5d13d81848ebb033ba44874c85f99c47eae77115a5c5d86f3)
(packet 8 8 13 0x53c81c8c81b3c21d5740d1647d0353bcc2acf251853ed3150ee48e831729a2587929636a779abc117036793779865c54972f8cb1ec7508b8a9a4791e68119624d2e49a789bbcc9b916cf06e458fb0fb9bbcc9c937a0c5eee5f0bd4b89740d3d2224c55c142952a0f74f127177d87da954ef357c744893fac9071e622d4a98a84922971714b8bcac2ae41e8f2b90c7487ab216dab88b2160f3f8ed948793facc34379268e883a2e1ee3e79acce440e0f232b8910b6851164992259117428a440c7b0551b65667578a742a840f69320ea19c87b8f841a4c53a862a06b499434d21d0a2844ad6b839ac499f619cd6a720e77819e50212a5114247d31b7a04254a36b22a4ae3a1e4a1476734723eb488b096713cd6421c9c95b1f5188b2150383c8d56c3))
(packet 7 9 10 0x12350c749185f8e9e50d22614755b0c31e731d81b3c51c91ce63a2062c33957c758f05050c4d03a3905568932863a07d19691a3ad498c144bd04494b59e8a5cfe0a12682905454faad27b47a0da5122ab33169a3cc41d56d50d0440e623a87750c7532ff))))))))))
(br 96
(br 124
(br 94
(br 80
(br 123
(packet 8 7 11 0x5295d5a9454cca7848d1e8a10f458bca587191861f5170fa1f5af11a484c833c8d86fd8cc544a59e4e465d162e2674161845e8b2788899d4d1706199d045dca54b0d1ae11e245364fdac4898e262ec13a691950e9b6190926ea28c35a91941d23270c7516821575f9f84db1c8c9594ed168f13889131ae4fb0c3391323c45536674fd1c4d997175285590752d0e6b08733877558874ea6c18e8723d36222aca6cf6d72725ed3608ad851f47958ab12b55c1c21d6a8fa5c4e4725)
(br 137
(packet 8 7 10 0x49426d860be434f543b0cba494d71e3397fccc92a2e11f4d7f8a522e1fdff25949194ac4f91f250ee13a3bb0d1e9ba3aec938ff99955948888aea3e8f277a8ff2732911e6387b2c22d6968f93d1e4acf10e6790f2963fe6691ce5ea21c296c7b5827b1e8e834d843b0c24f4d2eb3c465e23d53b4710e26cff233d89f30ca518626cff231fe84aa43184e8f3256194a0ff2591d651e07b4d89cdcc9398e4bacb3c638bb94bfe3715)
(br 165
(br 103
(packet 7 6 11 0x1467d2d455cfba38a38b95510eb588b0d0911b7d8913590926d0e075619ac9b51bfc639fe01068e6747b0e5608f9584192b2ede64f4d17646cfaff8c88f2131b1fe41a8d371524e49d8e56441c5ca2c5435c9c49d8e4ba38c320eb52562f34793a1e232508f92826e733302d6b3254451f2b8a94725651cfb450a38a9091fe5c4fb15b2d364ef5)
(br 93
(packet 6 6 8 0x434929d486ca4418573d52e0aaf53fc544cc9d2367f7989111e4cd1786c253e22e9f03b9d6328f61819d3e730ce1e52e19d073f98dfe95)
(packet 8 7 13 0x55c242ba360e445658ff51a6c4ade651c8da1e4648c338a39cccdfe256f3266ff11e28d3323c7bd4a38757f895435251194aa4ac3488911fefb041d1e32c3a285180af4714793a1ceac3a2c644188f6ba6c28d863cc308f32ea0d6af58a82fa5c31835b0d1e3fcfe123273fceea310623cae23c8335c8625c21a3cd604e1dc87233da1e669d1230d68f1fecb1252bc6d8e4941ec3d9de4ac3488259d44793f8da4e072196228f619ad6a45c46e5a1332d65a8a915360fa6183bfc29eff1259cc8e36f53f8f501cd1ec335ad430c739684b51ec34e89704347b0cd691046e73237a9fe7f4a84dccc274479ae324b46b3b8969d49286b3bb0d23272923ec911861f4b5319465a8abfc91a4a46c939fe6b9b92324a1fd331b9c891847c8d0e555ff1599bd54701)))
(br 172
(packet 8 6 11 0x2eb0e332d09b61c940fea596884d152b928c34648da32f511e23d3f2599aec2d632147551e3110654e92b3cceb19618439d61210e9d31c6384788f43cad87272360ce47cad0f0992847cadeacf04b96b1b8c933055a1c8b23055667234388763c6e724e49ca6f2309f23d2230d461ad3346d0e33c47b0c8da1d8f2792c0427d4a082372d435c6a7a9fce612ef31ed3a1769f33c87899c664ec34784da744da3ccb1363d8f516a6b0594da751e13626cc2c765c8c1aea39fd9630c2d64acf10f4cd870147cac84953267237ac6d0e0673aa3c55a1c51e669287d0694ea1d869b1398d8879188f236c799bd54715)
(packet 8 8 11 0x21d867d821e66c33da741ff2720e87619233ccf612f197dc043d8ff7db3c8b945424ce79841c1ca0bd44788f6188f6bd1c22f5332a9666bb1fe4cdea49461bec4d9eb1512393843c8deb334e88f1568724a4960e9112d839f6ff24e4553f2b7399192399bd60249c4d8496129ba3ccd9e42499a46f51ea51c4dc8e5210748c9c41d2226e92ff076f599a74868928919d4eec348843c540eb2761a45fe24b3f0ff998aaddc4ce2b5391ce5eb0124e43424b09a39fe9b99b3eeaa3)))))
(br 74
(br 127
(packet 8 6 12 0xea05acb4f8cb51d8451a6c11eb59c8a399bd435c8ca46522d5451391ea444f828ce523250595abd6669d2525162a51446523291362ab174f89b83cce1a0918d6cb43acc29f338a87151d151ae2aa8733cce729b28a26e6626cfba3a7e4ab112e25c30e96a3358399bd36cf0534786b1253fa6d621fc8c91996a3d861333ca949491ba99667f3192712da7a97170fb1f7258b847d2e4f4712e9389299e8e8bccd3ebb24a2ed1b9c94d11a4dce41474d4c9f44dea64669a59672f58a87d96b4b1238391b52eca25c7dd9c8da664ce0f4baaa465b01)
(br 145
(packet 8 8 12 0x7b3cc8ba8c52a8a9f46c61a3c89823ec29c88fa0955ea993c48393e0d68fac8acc543dacdae1872d0b35a86f1373bb0d466b9389b828d1f33acc548a9754551f3d23606b5aa64e60f67f0c35a9ad1f397ac042977d11e919ca2a5142cc6ba2bf63230c30e8a8ae3c61c1e7a4a5152965851f132be1f5874592bdc2529ea445a8916189f8bd161a24a8ddb55916a4d90721587453283e89f8bc4de2b1125478878d8870877a9ae6f06f4786f1011ba1e0ec33592511e2726b99b0cf61864b8ee7b1ae1866b2ca1c41d0e25c2cc040872cc56673f7a8f36b9bd369d)
(br 82
(packet 6 7 8 0x1e71b147799ac7988bbcce678a6c54cf63ce3630c79a364b95e3c23cce0e67d61843b2c32d0e434fe9b8bbdc4348690d969fde610d21a538b9fd864948bc6cf109994c9992c738bc353ebb)
(br 163
(packet 8 7 14 0x80c5c61c6430d3626c51b0cfe07fb594cd71063ed46c34f91716707438e4424cf4d8d7196b343885101359f6a361ca44d87f21d662af4b1f7271f72b0f7374f9cc27d0e24e7384bc40ee272373a9ad863ec89b3c2d8a63987314c2994586bb4f832d3e75146cf37a3c4881615148f19195768f61877176cf11ec3318d7029a3e66bb09192bed3e20e9b438a6c5496a4435e2a28af37d82ed0683cb5873d25a26c8ba1e263ec124d68761c642d64e1e6b58abd4ba24a9e86b3ee32a32b28bb5c4d87dcf61e4b62a4ac7dc9c49d2249eb226c85a2ccd078cb0c1ee4e2b2b516b338abd4de9d)
(br 55
(packet 8 8 10 0x19e8f02a9dc516671951a74275e605b799fe2ed7101275e6023e2b4b51c9d9ef521e3d6664064e2c6523992733d1e2334d1ae4964e26e0f5309f38893c65232d1ea3893d4884567a24673532cc053ac309582db5e9a9d79880a4a8f04e88f35a8e4ef56784e5ee586669ec2426e66d78b8a3030a8def4d127869eb0122a4ce1a41ca3a992b1af332a727c292b0d77accc3d95348c9e029d08aa744e49ca464f0135a3d876b0b549c4ed6c45d3a789fe2a1ac22f2b8a86b93a7420f397ac6e0206b47c0445de2b10d63cdea1ac87047c9cd7076188f6ba766628c51a3cf5047c56568389d0d68f93b0d9f59)
(packet 8 7 13 0x13b2712e6bc55012566b84bc6c975f0ee3fa021debec321b1703ea8c95a728da6e2622a8ca7499a4f0d6189d12e2647b51c9deacf10da290db68618bb84c344357680bd4ca10da2b0d3a2670d3c467a0826e1b0921a918ba7c45d9e4ad278a87ac041f52e5550e27ce71512e25cee438fb55493338d91319f3d7889d0871866b4ec6413f173c5763cc4d9771712b10f278284faee5ac34ecf40fa7b4b90e27d179991749d1b399177886bc5c6bb0c43987193d53b1512b0bbbec9e724ac9cc6dea12ef52563d6669d8ac0428cfa276261f67327a9d6189d7ab3cbb59))))))
(br 77
(br 122
(packet 7 7 10 0x10f3910ea92b31b14595823d872b9e92508f619ff13107618774fc1666bb13351e2695b3c11e8795854cf45253b3991891c94554fab513b59246276b2a38dc044c84c9fc4b9ee2623228ec75aa748988f28cce0af550cf1943a64b214aa08a31528737ccc2ee321fd4a0df194ec94e2133465525acfccf10e3cd3d24b4152851964638ae12d0e1d5a9fcfb15)
(br 128
(packet 7 6 13 0x253332724e60b0f07d9e90782cb4828f73ec5413abb9e89d9ca4a23c7d8ad648a851def2529eb5c340de9d79c566625a5ae2b338796b41456667158b89ecb410e4ce1b3d96a1452d0e29618e99d1c43cfebb197bc9423e8e9fa1e0c7a3c965a56458a44999cc144291a2354f34838a76b23dc63ce458b2cfb1591b5c4c9228a83ec55622664cc7d4287d5a83e9843ead5472d0fe33c5696ff)
(br 134
(br 62
(packet 6 6 8 0x44c7990e107678ba8c52a464e65b3d084bcd46cf0d744e4a534cf2731799bdc09e3c4fe1055265a290f4cd6a14635cb66f125919fe8709c9bf021448b9fe1c64659a49fe2ab1)
(packet 8 7 13 0x1af2921233c7faee5229309099aed2f4558a347ba7a0bbb0c26521ff29424c2850a527a2a667451339cc4d061fe6f0ff37954a55d9230d252ccd196ba7416b9ec5c99a9488b3c444a244ccb8bbdc44dfe27b45919250e6bb52c550a1865145c7b9331e73d8baec8292eb1488850e69114a20f337f8c3496221fc8791dbc918a37fcb4968ff2267fdac3ded74f1fe3fe67539c88d947150a37f87f9bed733a4889a967a4b5153dc4396b3f8519fc87348de3fcef33a2c5d3a5922e9989d1ee99b5e9e35c89c56463dc3fe4abb4888bc8c92933495521470f2c646c30b14f8cb41d76ffa2851c5c7fcb42a666899e66ba746190f8bbdc419133faed4a71))
(br 140
(packet 7 7 12 0x439b54b2591b5c4a55515532cf11e52837a0d325150abb06f208d746c92a375d3c532b108354828d1e6f11e87117379541bd064cc4f43a94b29d20a5756249463b5e2a1bc37b5c35cde8f4e86b06f5da3c2c837bed069d17615d3a85a286f106bb04195c479bcb29d528f71ef052143dcdebb489c4a2923073a2d1c9a35e2a3c513454a96791b1ae35ebaa2aa43dcd73792b1ff2546d0e33c55627d)
(packet 8 8 10 0xa334b0cab15c2265b14a1c237093fc8a861c7ce546cf18628a48c6155966561352222b236bbdc558ab849fe3fc7f99432aa71e424ab46c4cdae44c8996672ff2bac431e667b87da7467122a38b85dccc968bb99d641469d968c5c8def45838acbdc58a531713a1631716323a791708763c8eb3156b891046aec8a35cfab17f8a5d0412d766518e8d93922e9f7f84fbde465b11e7d9dc9995f4a63613e8d2969cd05ef8f23628ccf31e2a27c8f046a1d9e4fc568e1f48f7bdce2671)))))
(br 89
(packet 8 7 12 0x13ad7058a1dff450a65185327d0a14cff4e9a43fca691146264245573d0fb7fd1d62272ab157131566bc8dee7d09d6b828d6287a2849e2ef7093d1cff4faed2251c87a8ab11625dbfc5892e4e87e95532d7328d711e489d47b8d751e4e28e2ab13ec644e849d174fbfe8a3fc5dbec2ee527bc5d220bb42c247f8a58f69d6b85da1613290d788bdcca2473d10a10ea38aac42462ef73ec3421e46494a3cb63245ca3a6451d3efb22f239e893c5c494f64f597236b8fb1f77501ad23279287d8aac5ff0114b80827a8fa3c551b9289ec043d9febb9385aa748aa4a414b4c941fd223e90eb59cc0646f5)
(packet 8 8 12 0xb11ee1573ce9701358f752a5c3587dc9d334b8a3a6613a2961b3379bec49d374e9ed3e0aa9d19c1c61a4c887bed132267b4eb0d76830afcac55e5621a55939acde7f8438d66f1135dbfd524f491886a7e1ee7b0512d919494f432cb61a6b61a7492bdd4a212f718624a5b7b85b43a753e8f2363de564a443922266f7122b13e8999f6d66f1177ba961a266494ca23e4679aa45da942c66e4548490999ac61a9f6b843652bb22a2ac55ad65b0108dce41f6ae7da472d80a8c28cca3887d1230d237259c947122ab0e29f9bac5fe0873ea8c478ff3ea6411f159183fa3e5607d5ac8c91c3c11eb529f55438a3acc6e7246c0d68791a3e670112e7f92b11f054faedeacb)))))
(br 122
(br 103
(br 149
(packet 8 8 11 0x8aa4e4668aa709136936ab2228a88aa567a0bb25e435796ae441d562bf15107a2c4c8a927b4cf48aa278b539f441d5651c33d4c9e8faab5392d14d96ad5735510e4f9150b5c4cba6722a426ae4860f2d5c95614e7525499a1c9a8a588b5dd664251e5b074ea8454c30d4e67087539f67a5542bf7d538a29132da9c4aad69a7d0de43a762a2ed112d2446cb3516b54ef2157133ed341b69a426ae52d57516f33d938ab29a22b595aa1c61a324dc5ad4e2a9515392c165a8f)
(br 137
(packet 7 6 11 0x2963fe2b2502ee7f5909fa975b9ca853a5567b212220539ac7bb5d6e732729a5344d6ce93dae7229a4ed649393d4352a41d274ecd5773324223e4e29cb5928538c750c9c18f33a8667150b54785c8bb4799e4e6da695524eaaae4538a793a3e7a031cba6743ad493936a73e8284ba9b20e2551ebb0775d9ed3b47)
(packet 8 7 12 0x14d51c88c844c8b5a8e724b428d334d80c5403ecdd473928ebb8accc9695b1475944f4eaab4b9096b2729b1594aaec5089d9c8a11169d5dc8667071421428b5c93d27c9e8fa13b2150a2ed60509f6736b04ac944360a19c7da6a8ed68b08f1ee0a5090d464264aa5127a674aaee662d43d8b555ae45da5451855ad572102a34a8810da2656ab914695bc9ac4fca6c654641d475f9f42ad6a21d3a0eabb28cb54aa3c92a223cc799f66a1618ca4b470753ecd4a29018c8c718f912cab592c46ba23292d1d35968c74648489b8f38c9f623650f33e8f34dcbb15a6a869727)))
(br 128
(br 97
(packet 8 7 10 0x257472ae55c47d1e571914b4e51e3fc4f6aa4395547dbe0f230a98389d2a44eaec5da8eff998276af4b5144f553479581f47faa4cf0791c844792d3f94b2974709ba8c479ae95a5d366614779853d1d1e7f0a714da3d1450cdcfa679585c9fc5c9ec4f490bfcfa670aacf66ea304acea9dac8ab28d339e8d709921d6b47a5a3e471513d9c8bb2d64f53626e9b4ac569a51c4f57223d3a9b20e0fe53d4e72ab919071567f0634ea9c4cd0e29ccea10a7a984aa9c7a29d3d8a8955da3e570f)
(br 85
(packet 8 7 13 0x20b272374d11e24a496962e69f2382cb495a1e93887a4e6d0f211553eaa9935936473d10542a6e0a38390f2308f21442922214db4b919ae5ab509a247675383191b12f23269ad6621c43a9d429d14f4b91b1213792b48ca33d5381beb67512e7f518a714e450fe549d44592e539e42d54e8f4390715f53c694b851cf49c939b394f189bed2e0f2db7c8c52d2baf94b12f59a7c6c52e0e5ad422473d53c9c538970a7aef073fd2e4625b7915b63d7caa92153d3e3646c91a7aa7939bc4e6428d8cb24f6b10746cee48d974fa5bfcd67d)
(packet 8 7 10 0xa30a39acb49ea5a5749acb4ba6b02bc853673242415559eae44e6ba09fddeaa1779bc84fb5d097a5a4f2d91c6c5d8875f89712143afca728e48e5a12182ae66b79358633e93513f35c8dae9d28e5f8ff48ca6d1d2a08f919d491c14398bb47a567a4ac2d4fe2d4e73729e14ea1a6c6c9194f8d933a6bfcba4ac4ac90c8ce73721e20b459596191a3c99bfc999594866e96959a6c6cda2669509ad71238dacc9988b12a43cae8e4ac53947492574791a3d3a9f)))
(br 138
(br 78
(packet 8 6 12 0x23ca346c6b9ec8783de3c6229c2ca6c4da3d1b11a1c5f9215d9236bbfc44d2b12b6b1667b0ea43a3e8e0953dd6c51d1f2b10e5fc6e469f2261af239e8509d4bb35cf628f1325629d2b5314b3d4784fc7591b5d46159479d486ad4a38d71d6932d075439592b2639d51e4cd46a19c85393d13e8f43c8c21e8747cae22c308124e959ae222ec8987591ce4508a143c3cf644e3651aac29c2850f4b958bf29c53d4251656c327a2fc63b5e5aa5a383da545f916a70a735aac6b93d5384f52e27a6f539aca308b538a726c468799a9425cd60b5439ad7e4f49ca7a6b53a6646f3)
(br 83
(packet 7 7 12 0xa1339e68da7c898acd1656c30990fe3ce66816181d4f3a29e53e24e0d6f391dbd5609bb0a7c3cd026b91ec34a8b08d779c8c6b8ce2676f47d0421f539192b48de755528951e6267613286bb0c994aa04bb3d24e146c327a4f4c3a0bce6614a15767a08ab254afa967af391c344951b0c7436669ebcd4a1479c99d231ae339e69b08f9e8a3bce8b2b61927247391d489c6c908570d6819ebcd567d)
(packet 8 7 12 0x30c30c47a7e662ac4ce72a987cf411e9fa3c4c23d861d47fa64972664cc9d3e9511b96a1a434923ccab908f387a9427e8e2ac2aeaa99358c31669f4a8b89e7232565e64679d545c91f41528992a635e4679a9446ca3bcd4abf13d4f841236753cd4a27cc305cc8c91bfece674ca565a0638b3554d89551b0c5988dacd6a35c28cf47fa372d4aa7c2084dd5935c6e5aa52e879ccc3cc4aa8c46d2a7fa7e674d0a32ae7243d4c2553e8d8a52d49714ad779c8e1a147232364451b43891b5dfe46cc712e21e366388de6a51e618e67438751331118ef35283fe6e2351b0c638a54b8f32cc3cb2d0e25d324dc8d9e6872baacfa7f)))
(br 93
(packet 8 8 12 0xb910553a742e6b229cb910735a743d90537c366a2ba2bf21969d44d93a20f2196a65fea52424e905868a6c4dfe9f1fe43e9a3fc47c146b88f83a565a1e72d86847a9c20cae2551f074eb0c1d5337f889a7c7fa964e05d8990f4ab0c4788f898ff24e8f4aa7e9a27c2e5324fa544c9075ca944f847b0c9f4a88cbfd4a6102427f83bfd4a11e143073ba55863fd2b4f9d65a24ea717e24ea779a944854e44d1ec31662551e9f4ed1c93853a4e6b4e90d10f5cc8420a6b5cc9d4a4145351f1309d93bcd3e04ec84af3310799c3c2649d90c4c4a8d74e8a399c90d5c266af555c81e4de510a7879d51f2b619274b449cd69912b49d2ea516b9389d95a9d573d)
(br 83
(packet 8 7 12 0xa784894f1dc14d69d0974da3610a1f50d45c1c87c6d0e20a90a7482c35e6a52361168f1371ba690544c8735d3a46c14c3b4da372386a7c2743cd3aa99089092a0a31321b05429348c98415e0e485e69d4d8908a9bea7656c316135890a4e6b5c887cac4590d26ede4790f4860e872de43d21be92311190905939ad7286bcd4a23c93bcc4790dadc8c86a6c51d1f2b4f841cfa2467554c840409f68b472a64241c6ba0f5b13a19e0f0f91a6c87955a2841e1f5321e1f60e5560b4554cad8648454d1e43eb254d0f15f90a5c21f53aace4fb2b17d8387d08fb384b10ef30f24d3ea161f232de4250f3e90791c9d573d)
(packet 7 8 12 0x8709ec9cd69735c21e1e7f81acde8b04f64f0535a5c868434469735a1de63fc873cdae0534b4972c90a1af2311a1c35c9ea5cde08c43c4b88eb25343bcd36a520aab9e621cf34ae0e1e6c71ae3ccd745d5c25489a8547391056383ccb73f43aa6424b4853cc79a6c4384b6b28b83aa423e573987b0c86823cbe612aea31ed2a9f))))))
(br 90
(br 128
(br 127
(packet 7 6 10 0xfb19699c844867e9c921a2c6c6793a2844d537a5a6c21c8da2afe220573eac5971512365845a8456e8b1193c3426c994a81fd323ecea61518a5c8c445f65c511a5a37450ee264e6264fe46cfb3aa453e1728709b32e96137a59dd467f558ab3ec52eaa2ab4ba9c6d9f2d)
(packet 8 7 11 0x13516645d3b4b88c9446c4fa844f99e59ed65e51f1192d74a4a2e2726311ba4c8d3e46d1155c3448d471233ba753e10e6b558850754f90ea167cb42766a1473593846d7e2164f2d1163cd1b4392d08d9765a875fa844d48dc9eba2233f4ad0ea76791522a87cd4576962348da4f0da2c44939235154f83806b43d2ebb2788cb556b91231554c8aaa652a247553090713295939de5a1f6268873ec549387d8a8a396ae6221cc28cea7d0ea9d11e1d488ae50e079b1cba873ec5426d0e51c34439e626d4baa8fb4ae8a3cc79a541f4c2a3051518512caa3c96968f93cb542c3))
(br 138
(br 80
(packet 7 6 11 0x5c81046b47ae428d067d3a847835bcd174b1334d452cc70979c6c0c71b3e83ad65134e896c243eae49d5fcad0ecf09599d4e7f835afc22cfe9b1368f46ccb43832afc908833188b43a9de6a51327988c95c6706745a8d9e1d431dfa0d74b4ad9e6713f35a560d74b02e98e33594ebcd0e4344186b2e4ea9d47b0c0b6878d8226652dc6d9e424bf2365d969133fc23e267fa95fa14b0914b1b10e28a3e1a9f)
(packet 8 7 12 0xf304d9049b4d28a2c4b979855a6c6fa69f499a4643d3324b13b5867a7c5594a7d4783fd2d138d8b179c341f53646d728287da7c3cd0ec34a895a36b96790d10e10ea386a6c339461366728eaa8dae4d20fb5909daca5424a9b034d8d3efbb3bfc868f326e23e8f254a89bc359f090a37d86795a36b92dcb44ad7e59841a94ab468f321f2d1fe87cdc0cf4b84cac5f9238789aa4ea7798fd179a6d6493afe57495cc449587b9332b3f821cf73ecac43563172564362ef38482727d589d5fecb))
(br 123
(packet 7 6 12 0x30c536564ad96b92321572ba4861a84cb1721ad432b3389b1378c865c5cab95d2c9e30cb919e14333618b0ccc50cae271930bf44294b93884ccc185362cd57634f8612262664d44eba8532c23d9e618b29dc18e676188f4fc453665d2e8e246275431329a850ab3e9432795c949388b9fe964cc93ac74b4f865cce1f0d)
(br 103
(packet 8 7 12 0x1fe751fe44c7dbfe8e9d07ec443edff2d4ec650d16224485446122373551c93c46261223f4fa1fb592447ea4e7d88c4e321f5110428853eac6930986a9c1cc4f985861f50d045df6c34fcb50a9513a8690d42889cd42ae9679cdd0d8886b1f6bf23c23d1623df69d0ab20e7711efb1571b398ab42a4423e9622d275f88f22d274e882de5572b96ae453490d947f9d5861fe6910e519d4fa0d241a1c46d46754e9130f343a761a21c4397e370d68513e28cc710e8f3ac2446d0e11641d1b30a1d7eb926611707ad91128f1945e964dc8f7d94b0ce41d0eb910e9d23243a3e56c32960b6918d88f7dbfe5aa1)
(packet 7 7 11 0x4e9133fccb7ec64908cb4a89d21229e4f1114e8532cfb252264364e414798f330c350a3f49511b7ea844a889a94c30d4f84f8f3255860b6c35ccb44586b4788b0f49aa1a1e759969850ea14e87d21a9b1221e6237173ce930d3e87985b4fc352a850878690d79b2d6333)))))
(br 126
(br 80
(br 82
(packet 8 8 11 0x2647f9f495c448693e46cf3438d751e263cd7f4922e4584389f89d269e22c9f9587b5fe3c1137892cea087a4c4cc20a3c25e618d0ebf257219488d88779afc4ac95ae69e79c846195613f4728eb9a4c4e2aa7256067959ce2e0e72915731cad7e22f3322f4b25a95afec604b32ccc12cfe61d2c19e8e558abc94258cf338bc4c22f2d1ff2509f95a9e8e0c717236ff94afce212d7fccc7f9358aa534b11392d0408b9962b615c9294644b667257fd1e42bb04dcdcc229ca0c4e46464bb061879f5561ec538f67d0f65d863a65366761839a0c5157294a6ca290d84b2e2ef7)
(packet 8 7 11 0x1092e44887529c958a748d1d7612347c4c3dc25ee0cb309562a9f0d63d85d22b2b5383a9dc3b8e6a72669f0ff3a858666ff28a3d76c3089cad560ce654f847a6c4ad118490f2472b89aadee2e48991e253093baac8b922256f711f4784889d1c4dccdfe9f5da349192324b357b8bb7f8a3135899ec1471545906c704d5e6734887d41a9c4a8d248c5dbfc518ccea8f256454a2194279541ac4dc1e4651139611071ee9f6520e96cd451d2b398958ad14724d52d26a3c6661a62a9b2ea1d869d))
(br 101
(packet 7 8 11 0x1475888ba471586bfcb91816b91711726e67095d89ac342ee7a8128e4966a51e52ff58a549589592b849862e4144353ea3bfd621174bae5251fe6b1fe79933041ca69625c6f99c2494bfe2f0d08b20c52e426f8bb5d76a5)
(packet 8 8 14 0xbf13767aac1959e26b3d117a2ca556b91358694b6b8ab7f85faec655ca742e54a1ff0d0a5a5b5e2e52cb910d9196d861a44fbfc21d36a5b5c7f9176bbc46b8f186a9428dae21c8f0a345bc586b9998328ff4ec347f8ff7896c3e93eab09511e9d3bae59e2ac5fc348292b45d56b918645cde51cbf7f8619ae3b9d43fcd6658c85fa461a41482b0d729d1365f92b2534f22f495ca944f9ae30c33a7e2e21b3345cc321a84a7cee955dcb42cc6791444e2e1cd867da294a2c4f722627b1725a27e46c3a2a74a5868959ee1fc47aee2aab04caecf36792d4644ae2a512928ca564d6ce6561a747b9498aa957311)))
(br 130
(br 101
(packet 6 7 10 0xb92465da7c21e7a22a1e72b45e133d435aeb1043647014f92511591db5620fe91a2eab5ca344362e45c91cd48acf4102959ec256210999bcc8686f5c8454deb990c5d76a5)
(br 150
(packet 8 7 11 0x186bb19e33cbb61d143cd770919e0f384a7c2eb0d7677079aec79b5d3e2ec48a75865b18e14af124ecf0cf30d229d4ac943cc91c1d86122529c64e20f45079a94e29b998ab35c2452ac3136a55d85152ac367c342accf28e2ee2e99cf467845d7645d9f799ecaeae06f87ccd17087c3666c321a5588f61aec9991e86b3e0eb913e4e8fb495661f69f4a9232567db3d721a4a3a469f6b85cc8c246d7272c711f074d8654d49992b9ad35075c9a429ed791933152cf21b35173233ba558701)
(packet 7 7 11 0x11306b589772713e8f24e18725434d23cc99c5c43433b0cd612b9ec5d567152a9c4f853a7c40ac42ee2e49d3f0d4892714793a569f6b88f0a93991f3d0de0df3da2a7586950bb868bb3189729c4b97643c6f53a95e607f1c54b3d25235c8f8c87f06f539acd723e7a9d61899c5c808919ea1b2767838c5c8bc344364e4adee4259e8ba3556b9)))
(br 134
(br 82
(packet 8 8 15 0xf320e3cd363cd7e9d22e45ca2c9c52e4a4d4b8d164f137bc44226536189f2ee2e4cde63dc8747821e9279c54b13dc589ef191e64b4f361cf4fa4f4899ae06a43cb5e69d04f9e62e25de6bb0a5c9626f74d923246f31ee10ef344499d5e7b1709b439131e649cdf3d04f9e5763dd57578b9c48d91b35d0e2af3d2367b92d564649186f55e673d799f54e17679896c1c4ebcd0f3d2ae55dae1feab2af175dc4c2ee0ef75ca144fa367987d44c79a265fc54419078785fd3de729538f312d79d948d95643d33799332971b8bc54839097990745cc338ca5760f6c32ad177ba848b84ce468bc545192545d3eff0878383cd06bf1338ba7c3cc9e30a1ccb09588ff084a5e66f309b12e71a98514719ecb40e26f48ca69627c6f13e25cdf4599c5d76cb)
(br 74
(packet 8 7 13 0x815dae47991729cfa1293dbfc25d771748ac429d224245d94e176f39aa44a235cff808ff05dce4ba918ba7c518871fc548f326e939454677808b91469c8a37996d3a13a815d92313345e131513348a744d5e6266ff8baed3e3fc811fea91f620576b928a7f88daed727767cb44389483daee67355c87b11e3daedfe3dc0a3734664e8f2025d8f7679dc2747241cf352cba4050791a1d8612c8f21248a460f6bb7f94467889c6d4e3fc3bb0c99a02915d9753ea11ae2887fc265a45cff5d92507d99c8c456476d1297993d133b5d562f092964dd458abfd62cb)
(br 66
(packet 7 7 11 0x61b5d110d758bfc618fe999277b9352229a8531851a65176a18991313e4d626a71277b8d789994d24cc93bdc6bc4c0a26f6bac4fb8109f0bb67a6c67a1e7d8989f143132c5fe3cc79aacbb11e9e83ed94f78ca9c4ccf78787b14ef75da85874507b3dd7609b83a1c34b5c7b8a14b4babb11143bcd86b9)
(packet 8 8 12 0x45cab133919fe65133919ff250789fe873e8ff0f6874f880a6d561f45fae59f3504f9e71520213f4b6bc9646177070a3a5c5433d363b867a6cd233d7f257f8ab1e6bf06933d47331e62724ce0ea334b0e6b2d067da64e4b483c9d8613f89bdc5753593c064a2321368cbdd862e4bb679143fcb946927186f78c954899e69e8c324e45e73137b8fb22ec308da7d7f27809968b1109b89847c4c389353bae47b5d9e629c9187b9aa1c28e96ff25248e1e5dc4d5626c479ec2ecf6f7067a2ca2202ff1f41071eb1cbe3fd1e8b348f6a3202839010a5a45ee26e03458888095443d01938a3129942a8ca5d266838f60f6ab8788f809e6459aa1d86a1))))
(br 78
(br 80
(packet 8 7 11 0x928bb130b63da7211e909a576ff0f61d4998eb1b9583aa3c7b5d899d3de6b91238987f202870c789c6c8ca8dfeab0832e8a74a84ce562ec042e5591c8bb194385ca2c7b927226f72bb3c2e4722e8572023ce6687ae4ca083a3c3d36873d89b12b35937590ea2562892d1cd66669513628e39acc4d1e24af10b23ad241c82890ed73d835a3c27a1ceb6107f944fa35c3e8798e4ca873d835a468f156873ac643d87d07d2d92327b5c9aa4616e665943a6d46c3)
(packet 8 9 11 0x9b47a34b2852d1d8f192031b065348ff1aeb13e8f75cd34af91799849e67615164644d450593e86f2d9fed6194a28d72d9f444d32b93d861ae491d14a547cf41aec73e88f46d723cc7994a5cd3c79c3e7a30cb94a810e95ac8a36b855d9dfe7d17e1955961a36b92d8ab0ab4dc040f665aca36b924a46d720ff2964ad74da8cd32d22e9385fbfcea49e560b14d88714b4fd157eff2564acfb328349f52d11e3ed06654db0e0243d2b1274dc95a65870117e5d8c387823d0f0f95d2418723a2cf57311))
(br 150
(packet 7 7 10 0x1530798f52e3fcf333a544a5e70f0c73e97e4a8bb08795826a067b115c8650d6459f45c95932a544f8fa5c48b9e7594acac5da12bf5093723c7d8fb958bf11f2baa92354c999eae47fc6c17f4950bcc19c8b86743cacbf508bf2e28ba549a45c8b88b3ad1c4dd872b3ec94467f)
(packet 8 9 11 0x4449b97338a845f9113f8c72364cde67f0c7799c543491e623699bcd431926e8b87f26f170871ed42659d68e1433363c45d4f9bb2daf251450ff3733a3610fa78ab31e93351fde60574387fa1ccb253dd960bfa48bf5c8d72fc13771a3d164b3728e485af2b88db41fd7235d2b1af5d123a4879beedab98885d9336b828daeb13ec94266f314f4b9af175dae59610630c947f97e3fc45e36909cc90a2d3ebb0f69583d9e74f1e6bf03ed3d0e3ed7f6da49fd428d21e4668a1f48d9283ecfec32132b2c6d711a5161e1cc5568b2328b2126ae6221e61cc7d8ba542468b9966ed722e266485af175dae5973d)))))))))
(br 122
(br 130
(br 97
(br 143
(packet 8 7 13 0x14b4d4a59595dd4c2b6a6ab0ad55bfc1757228cab23d5a1729515640cbb44ab66a0ab56c84a5cb5fe751722255626cab568b954d7607380d6c54e034b3f8ab26d3ef70fe1ec80d2d464cc3f88520c7fab94ca30bf93c7bc94ad8f71ff0da597d5a57e1e2a47bd2e027b4d83acac424d31115f9583acad9ea547b1c21227e9d969840f4ea4c8ff448c709996bfcf74b5189894d4265b4b2a64e89da5c943f8449be070f4d9190266af2d3fbfca9825b53419beae9d5db5c8688f4d486c64ab88f87c450a23280a8b350a543e233d0bb479b4f2404424ea28c529526da68690eb5d4ed4c4285d27495cd4ea10a6b2568f52d7d8e46413647d6667091575d9779f9332af5fa5c849aa660de9b2af2b047d7cd23cd5337aee1e4aca31568f2569ad5c4ae42f33ad155aa7)
(br 153
(br 83
(packet 7 5 10 0x20cad146aba749192563a7a04d37a6c5b0bb92946474ecc44a83aa14c72e880c94295233a895a964af1368bb1212e9d4929213ab1c428871fcc64a8214866f54df53a6b1232732b359135da3c989215560e3cece4c61f0d)
(packet 8 7 12 0x10117208eb93d83d89d4d90d1f393cc8c9e22ab215ca2626d390bb4d95b217f91906b90ae4f144c2b5364d602ff3bd5c4ad1608f95a2c9ca8d2a2568f568a520c4869618672ad4d8a90f60d6755186b54a5487ab6021533113655d7221d5321464348abdac45bfc7a09ba9c944d84347cae1f394eb1c23ca2ab516137310ad958f14da3d122d5212724b5529535842a6c529fe8b139459bc0d6691bd36226f154e568f1362547e2a42fae40fcbe9b87a1d3a55c90a724849088f9ca75728b12b789532a785121abd66729b678256de83069486ae9b19c548ad4d9dcb586b227577fa3d7707051c04832b4f62d6a916b438b5a8d8f0103ace546b93586f19c3f8cec71255e890d7e026b14d2a64663880c8c91d653b312728cc3536f7))
(packet 8 7 14 0x12d0a9899036ba0f3f222444ce3c44b50fbba3e0e55c47c3cf16bcac369e22a72515723139a9cae1e0ab2bf2b87cc486875246a94ebc49595309bea9c8c883c9459d353fe732d8989b1369f20690921569213c672a724254c1166708b51dbef35b9cc1e4614e4ab1c63d7c4dc1d571094fd4a2155a2b3214ed5431ebe78cc48c85ed5e120eaad0b2139839a6629d90d94446ee2c72d8386d3c49c8a784a3c1b5e311abcf656cf12d27213b57acc842fa2ea76422ecb5a9e1f3125a156a70f2af84353aee1e8f95828d1e56c9417b4b28d1f391559cc8435c954c94b2ce7f167a5dbd1f2d09b548b7d7c4acfe26d4f539cc3e4701021c4d9ee33039f84e55aab2729fa7a9b121b382567a79809ac9fa7227ea5c94369473d78b5c2aede80935256f22f2f1514da2549a9e4a5939ada64a59e8a5c0443d36a54ecc646f7)))
(br 79
(br 121
(packet 7 8 10 0x13d19f6313221e9b2b6ab3c84da2d9e1af2d0a755c9e032314f80853b3c49d01a7aaf31a2cac26d274f56a49d0f4f487a4f455383ad5d2b2ae1d65a26e1f5ba0c7c59d2767893a2c54a6d4e49c65a1d1f2ce4e52393d153a49c98c842eceb1f7f887a1c0a6bb2f8cb45a5c5d848c770f4da9e1b33)
(br 103
(packet 8 7 11 0x23d8b119b9aec29d571f053aae9e2ad03a3828eef5b24b4793c4c1a56a24e8f5383dd1f254d8a314e8f45c8c8f82fd4c49d4ef133829e8f310a73ac7eae51c92bdc45945a385ac649ace452c96a72709c97c409e56a40452c6493c46ba54d11928a999c3ba6e135747cac86834a155998852a3c45a061224f09177311275da740daa584bc64a13612b9aa3e3226c2fa748198d4c909538cc3427b598f92b0a592a6e12f1ab9312629e828e4f5556d4c9197af114e216622b4b29d093dbe6b0d2562f6460eb2b40a3e7333)
(packet 8 7 12 0x13312a0fe1d4da67a384daa666bb04a9e63e8689b13378c8c78cac2732378c04fe27333196ff0a3c96460dea99999605b3784d9bd535395a3d1221e1ce4eb34cc35c9194c998a9a8e6f7ba3cb72b0c224f5324e87c8d321ec93d4c43a4b2399b2d3a49c9cccc40e3e999333b82fcadee141929b44a9660cd0f2451e9911e3bcce4f53266133a2927a9a3e1e0ef130799c89d3fe633392d1d76bd096d5c506af038f8b9a3c4d8f729d1e26359abc7c4d89b5399649cbb09295b0193a9c2d8def747caea629c65a42752af1f25aa9c3c5391e0e678ab4cb15793a3cea21c5ac9e4b2b2ae929578f8cdce44257727b795313a390f25c399360f2b543832ecf5b19690d3d2e93c041ccea2756a10f9cd1e4af70acd6dee26a7593901203472a72b47a9e46ab)))
(br 61
(br 103
(packet 7 6 11 0x146958c8ab4369f2709b5591f5e96751c4789728e8f3ac9c1d4a6d1e5b1f56c244e55a028a228fa3c9c84ab256509a3c7e960c74dd1c464de31e8f2711f56c0ea72512e47d0a0be8b1221dd762b3217992724ec79cae53a1021853a9b1161162f99e729551844ab217759b29bc938938bbac97c9a986ae2b28f92c6459c26d27b3e1cbe11eb3c9cc22a68f92ce42e4ea122a323c9ba9c255b33)
(packet 8 6 11 0xb914f0eac4d76026d087659721199a93390ae4d7bea74928919987f2422e65a5052f1f0256ae7f338a6875a0d5d2f335d8549199a8c7acccc3fcce49d1f1217fccd2ebb79a9418f01266bb938a2d0449e8b338f8f1222446029cd744e847d4c4dd9e73332724041ae6fbea76a72591af4938ad1720ad45ae62677a39652e4891fe2a559a385d9127737c949292737893a3c488ee89a3c2413645968da4ea663e47c51e4b2323e4e64e24327a392591aa5ee177272cea38ada7c8c9390f27228e9ba5bde4647d0f49ea725077369271ccb34ea6602ab))
(br 52
(br 103
(packet 8 9 13 0x9cc4c516124c54f1f1699895d9c8f3a2845ad4a5a0c6d14e5188b0daa35aa269a2ac1ad4e7514e96a2e8f271555c82757321a3856aad6a11ef113b311e280ce45693a47c9d4bc854e1396388f0754bd668aad84cac8490116126e3f099685d85da75e29b184b521aa713693c2662075568ab86c9c5aa662baa73ac8e720bb98896c8e036912d98d645697a17a8f15aa709d2c97a9b91ce45388f56979036c7c4dccd1e8937836a9c1cd1f7952c264b5308936884a457a27e17327a2c4427e3cc79d5666bf5c85941c41eaa18ef34b97733acc842577d1d8f117721accc4494e2538a7238b520e8b125176aacceb29b2c837cac496ba5924abd47ce53a05ad164f112b22e52ba285654e759f89d075aa9775999c84484ea5a83ad566692ce55b65)
(packet 8 8 12 0x404809772d2e43f8ee0d6b94b8de9d24a4d9319987f4cc9993a1fe3e6f5d87fcc45a92153c7de6a510f98892ce5ee2623c672992a72580892a3f31133495ef391e241e6a15587cce722735392c04de1251e29b8f9255dcc4267255dce44e6462ba9ca652593c05fe09b87cc51f23ebb26a9cc05e6bd05306727478ad3b88f2754e2644b8daad0ee0e67f5a9329d0a61d85d90996ab4ee4243aa652e8915b79935504568fede1126d28e9d0bb36ab6b2a78f91f08f0db4d84c9c889259cc8c2ef5723e3e43c8795a6d09d98ad5259189c8879b492ce512bd147909219a8b5ace729d12d643a8994eaa5ee2d26d28a514daad107a58839ae565363e9190f2475d12d3f9b443cee599230ff4bbea753377272969694e61e177699392712736a3c2589d31c1d4e43d5d136539b449cee5754e9d4cd4e02ab))
(packet 8 7 14 0xf70a90739ca4a8947c0451a721964d89cad4d68f80a1c9882ccd727808929bd76ff1322651e2ed3142428e894c51f2504251359a2a6aa6896a4663578f93524739095a257a1cc8f56d645eaa5ee2728f13987af44e60eb5063479072ea9c3690f3b891b2cfe2bb2d5aa6602ab2562043993940522267190e7093aaed1e16c2326d9390d4a9ad4e1ad4621a51a245388397c8156a4441c849b43596a84a064e8f559392ae0a28f92a3f094db3c2edfe51486aed7a0ea48ab448cb41b55a51c2e55b650b9569d54e15a8f176ff2a6a3947acc945deb225aad7f8adcb68f570ee159a29d54e4cbcd131f17a20ebdacbdd562e422e660f29715799a2cdf7905dc3e5649c43e57597b93d28c2b56a2944d9b5328f8f8b57f8a723c78c7c49edf3d09b4786b0593aa3d772da3aac6741)))))
(br 136
(br 97
(br 149
(packet 8 8 15 0x8ad1c8ac3c5ae2b3f01b54ea11325e85ea859e8fa3853499ab89ade68f017e94714d132bdac867116929fe6e53a3e2a45467cdc8a94e0b29d18e8086b33af5434706b8aa6e1ac638677ea6ea1a3bcd0f4b26e4593f156cf19e5e64b577893714a27309409e24dc17a5178d1ef68f26eaa885be96d51de3573f833b3c83907a990714733a3e6f155a88b7e82c9f4bd1025ead4ab8bd9f892a64bd3fbc4fd055a9ec64deee22a7f2ec23d3ea7a9c3cf251c4de7226eb526e7f8adec7884556a8f9bd2c2d66e1fcfd78cfc1375353c3d0f3d15720e2af7d53bc67a52d573f429b3f09d3489944d2c4c88f089a599d43575dbc68f130b5cf6ae2ab5716b9fc541deaf1f0ce21c7e99cd61fa9950d1c4399e568a7152874edf5722942ad1267ab40a34b4084f27f1547c35d1cd29d638f34e4a387d1773ea74cfb5c566f21)
(br 145
(br 165
(packet 6 6 9 0x11e1f4bd50d1c3c59e7bd9c19ea30daab5386713a78845a043daf4f28fa38558fe7b7bab462c2f51eb5a38559e44e8bd398aea9eb29904ed9d733d7e93d147559edef01)
(br 173
(packet 7 6 10 0x48478ce50113dbf88b133219bc54838cf90877139b39159b9fc09f4cc566e6751d8c4f83ea7b39679fa26ea38adbc404809aea315b074d8d724855a7b5d07f4da4339b393722b4115b4514628eba2df5da2855a8c0899097556ad13221d46bd3cce542f7)
(packet 8 8 13 0x4dc23cfe35d1d0110135b3c2730f80817b41a9833a3edf471af3f8a95923f532ce524a4d662b3f519679084e421ccea3a6dbc4dd724dcf6242792736583d1cb787fb38773dcfdee4dc4388f0593c99cfe21c3c826573553f99cb74726e11f1508f4c9e68f0108acf5219b843a3d07a3b3c438b3cf5724c525a2843b5c3c49e7b0ee6ba8e7e2cb47115a08d79fd244968a16543b5e7f4d9bbdef69b24229af7b7887c044de028fa8c3b8a735bdea626c7715a3de027f0284eead7b88787c1c8093989a3e8e0d6f709b4862a0a18aab458cf3017bcdc4788f3590f1eead2988f24a10f6f87cf483c841fc773d8871de0ef74dd1ef6ab)))
(packet 8 7 13 0x10f3115a9ec84638c7879552ec2aa9d439770790cfc434ada764337053c85761af3f1af1505dcfb39bca6e2250d55e8321adc7c9089b17b0107f56c862a3dc09ecf3dcee13c27a0d8e9b0be51cacc053d3c8224faab2ec7f87fa668f93909ef571373d8ff0f6cf368a731cfd80a8c5d8bb2887b15ab52a6538bd17aa1a3c54f20eeab0db0151a3e3f4b1779a9257b855643579e9212ef3d0f61ed76486eef79f84e89d19d43450a12ce2eed21fe7d9ad75125142ecbb5515d2ece40feab9ccd53a9ec84a28486aebba082b556f7099abaede2514bcc8426512f12f2a287d2f49d5089d56bde9725a38bb1219a8aba9e735b14755957156adad87bd6c90d1c2ae43575dd0449449444a84ee7b1459ca7e8fa3d2e3f13)))
(br 103
(br 79
(packet 7 7 10 0x26caed6c1428bb5c9c1ec2d4a7318993ddae4e4245d8f727109928ab93dbe8f1326e0cf4728eb629c5aa8c44e4e8f559392de53821d1f6fa388f7bd748ac95372309ec86ae9393d10956943219b94714e43cf5e32b)
(br 61
(packet 6 8 10 0x2431f202a384dd1c9e8f14864a28613658f89ad6c98a2b0907fd1c519ef5d4c8f122b3784ddc0db5d508369f53a225191a55b6593d2c9393da589ea4345a385da7490bfc56c26ef13)
(br 52
(packet 8 8 11 0x2b7372b62ecaaa6f5b90c7c486d72720e5ac18e8a0b54eafeab07908a2921aadf445662a3d745e4fb4d93d2c2eeba01d53b595394b5ac84b7977279cc4c848afd762a15faec567e45423de231d6b5d11e22de687a5847d1d0989829d7216b1563ab451c5ad2c9baab6b28e8fd76b29d90cac2736b9b95b176576b7218f84b137b5c864e056c1d6a92cdcac8ce24b371ff3951c7caa9495d85a8b5a2aad5a5c436ab69a4954923ea4d16bb27a593929a2ac35d2e922e6f2b509cd9e3e4e6b627389a493949e635d27ea5c964615d9fc544de0e05e8b7989b47d2c508b512e4f568458a74d97714e285169b27853a850f594ec865765)
(packet 7 7 11 0x4dd2721249d4e7524e47d275c9279ba6404cd560f21121b5c966e27a6b23e3e10e7d0a1464fb4d145338998084668aa13ed742e847aadeead93d2c0d647d2d56485272c6788f19cd2d4e26c9fa3c22c8726ca63dc4da1d1e116b9172752969fa1de76706ba489fd25e727ae93f1e29fd2e4b23))))
(br 121
(br 79
(packet 7 7 11 0x8788da1f5b9191b95a9ca2813659b7d9c4dd7e7a28e4e23646d4f5f95c549595b2cf3d4ae2a9384cd5d37050cc6ae2ab6f0feb59bd641336f9bcf6370109d5a819eb673538b52b64da9c4d96753cf4f22d441ab5471f)
(br 160
(packet 7 8 14 0x570773c9f49388b02ba3f212c9027d4b8409f50e52c1f537473fc544b890c9d1625c8a9e48380bb5b44c84eea13eaec59e469389ea150e1dc6b116791d87322cfa2d6870e7231498ac9c90c7cea48c293278ad2c7e8ba1e43b23f59568795750d3ec84d2a70ab22a2acb98795e7a1473fcff155a81faa38a976ff08e1e4ae4b8ee0da5753aacfa990559e451e1e8f8ab919fe2a157274f576bd)
(packet 8 9 15 0x29c3b836a454e6b045bf4fa870915392e52c1f4b31506d5ac050e1129bd64509124e5162c9f6425d11f46d377e9019e8574becf54e485352962fe7f5d50c6c1ccee1b48fa4e7735aacfa5f45a8b5909cc4c62a874ea6493853c863e25ca729226e62a30a7159a5a2d8e9fc862a262a4979524b893a2751590976aafd2924edb495921368a5a730129715272758d84bc9c458ea577f92116b154ed753212efd123a3a5649c52656b5a5c544591f5aa8c9384ece457c2254e458fb47c5cae2a2aa1f6be5644493cdaa78fc843fe4214f218f8b513b311720faa70fa6ba4a7f218aa942d451a8446d427dae890c6c29d1b90cac5ca3735203377e890c7c4396b154ea66ca69202a39762ed4a24ea3aae4613b2306b4ec9c93bfc5c93f17b3950c6c52e4e23e9d5c85fc641d8da2ecfaa18dd953246d2714b93c56127b)))
(br 94
(br 79
(packet 7 7 13 0x4191315132bb04d9fcb21e512125658274fe59224a72321e3fa8f2bac91516b3911e9bcacae8995ac6c195325acf60287101438879e82ccb28713224a5943c051f91a8c49492d5ca2c9e8e46d5748c4252f5f03be2eba2ee4f478fc4c29856d432715647a8b25a38731131ce731f10e5aaac308ab3c419a3c3c6cf5b29a6e46f7)
(packet 8 8 13 0x11b1425aa3c399e27f06b599421253099435a3d36574218ea13933ad4d68fa5c04a5bdc28c2d67216a8da6e0287a5bfc4053623d7611b80a6d6a0fe8723ef708f8f88fa248793c9427449d258391e24e878da260208f1fd674b48ad556571423e912047a86734b1ae43eb27886709ea5a251e9b7b83f9f47ba1c12e7d3a83ea3d7626c43937252d48f88725dee7d44d7c8a8928bb989f68e51c0f315a3a3e3e4942ae978f844d168e7d8995d57411138f913a394b929792131308793844d1627470bbb48369472726cee1527543d4cfa35c98d4c809e21eed70fe47c06a6a123e19c50a1e2b2500674dc3d327f8a91552c7882248ad7ac8a32cc78a6cce99099598f14d8a49d5560f1adce546244a49d51e7d7bd06467b))
(packet 7 7 10 0x9b055e83132834b3d88f9fc1fe4215d3ac84f64853f13a3aec282ad0fe2bb4190aee97152720fe06d2fab63eb51764c9ec23d762ba7d14d4cce63f41a58909fc133554f81135d3ece4139ae9f51321a0c7e26ab)))))
(br 121
(br 94
(packet 8 7 12 0x2aca0a6a9793855c8c2ae13273db2c8f87b8a87b0abc6cf709248a0c54be9b14246d7633cab1333d9234cc6149e82978a89f0894fc542ad4121a9f8ab2e7a7922a21b154d90d5d93308da8603090fe52a6c46c3ec9d2ebb3d822a7f6b8ee9b619391275dc244552346daf0119e32c4caee4e2024333e46132bb1129b8f9350b4ce5199aa7667670758c99e1fa9b8f826e02d78d91f12b3f603371424e6471b3981771f2fa2461c646bc8d3b594fa543e8a5a6741838c318e8cdbc8c9398f87791d653a22a45431e2b394248ab0d426b24e49e6a7b2460d30d4252e9b6782acff8f8a106f3da6c126b2266a1349f6374d07b508fd137558fa33350a19888a9f6b211b50a66ca24f4f09b9fd33773d8954fc8e02a3)
(br 82
(br 154
(packet 7 6 10 0x15d177090b95868e3f45684c93e3e755d899a2c7d23e2ab07999953b21052e1b199987f99c2133d4ce4e97045bfcce4cc9093d84c9d2f655d9ec9e88f91b9e9e54e2373d909032068fa9c4e92d86cce3226c30c348dcf449e36bb13d9bb3e129f13743e3e4ae1218e4cd4e950d79993352d9ea38c84cc7d4b19e29e3f030b0c7d335388b266a783aee42c3)
(packet 8 8 12 0x1374cc27b1b5393709b439ae7b0875f86953a7d3b3120e4dd3e52d07999332673f8ac840bb87afe6248c4dd369d2bb15137ae9334ddfa19e7f0b214eb93590727a2d3b65908c718e43c4dc550e9d2ecf625715063a561e1fa47ee3618acc47e8c729d2b1911f7e9612bab915d959761ad16cf3a8cf2667eae47ed862a1065d22a7f1ae6393c4cec2a74ec85874717e28446cfafdac8a4bf4565fb794f4f219d524c47eaca27cbf96aec40e1a2570323e31d2b2d61b3ca3a960c761b3e5b158c927237332369392714f1b99aec27e4ecf051d264e21ca7d7d2799c56134d))
(br 76
(packet 8 8 12 0x8da02176592366584cf44267ac3091c04508ea3fe029f5f8c306584d267a6d101284a32edfa47c908ff3c9b480901439fefd08f9dc4f51cb58607b1ce027fd3c2af1f8dcf53e950ff67824bfcab808ab5d88099ea30975d8a4bf4508773a8752ae779e95d4f1b14e2c71f2d7013b86b5daaeca03fc04ee21f3d4854eab14b28e322027790bfd867d0b2c9d37aa85dc843fc052d8f9218791f43c2ee3e9f14ec38c93d4043e82fd7659289014ccf6101b58d728cf53e61c844b69f19bea741ff2d2293d16f109206fa7d9eaad4e23e7f11f9e8faa723e4867ab912725b339084f8fb218fbfd7621f3d10744ad43f9460d6a7409f42544864e4fbe8eab92321fca79330faa398d2e5a2d43fa66a37ebfe2b41)
(packet 7 7 10 0x48490a32a32728ca7c43d36459214ad861417e9213c95584a7c1f642c39ea9c0f2a7a089086bc6d47330d27e92a03b3a9cc1da6cf2a74f86ba74909211570f3c9217ea9d871f23284842ab44d916a399853c0c538a745c3426d5b094f84b6731f29681c8428e9628f4b958838f90d99c6586cf))))
(br 127
(br 94
(packet 8 7 12 0x454556735327227307679398a8cb30e032309b989659c9862628c94d22ab59ca6c9cb2c9ca3e30c65c9e024dc9f8b2c9672878aa8e476719e8a8a6a731b2724de9b1551939033cdd371909ca6e2b330a10ceb59c9158088ac0499ce54669b29394640d66751c555d051c05962e3311233fc54266629c83fa1c3395e2b014dad406f47aec34a8cd62ab0747c1a67240539a6901bec553733a983f480d366223e731f0bb47d1e0ee994a86747c0ce6b9bc054719099a6ed606b9bb3d1e0fe9b0951029b99b1d471561d2c2a54999863c548dcd6324948ac8c33e32293551552aaa3b7a7c0fe9b2aa7563b0e2b4d1338dcd67313)
(br 82
(packet 8 8 13 0x11333c51e2667c94899522cf7b46d374cc12ebb99afc4f87d569335dc4e931511f2971b5dcc43386394b96a6d5a23f311139692711f4fcb6f2b29b4256f298bf577192261724dd1e42237490b94bc866647c4fa971b23f3114d29757a3c648c9fa1ae5fa6445ae53a49c4fc6420e6720f2d3fae4eb215d899afc929335cc84a593619d77531194851644d21559210c29b5688999c155aba2e67075db0d9f350ad0ead75183ea6c092ab51ab4f24c8a6ab5724652115d8cc9c3f64a1d643132e689921bf896de42664f1907b4bae6af1f23e55e2625c41e5a08e83ae4ea9990ccc1fd3214d23ccc86c857229b3393c557741)
(br 76
(packet 8 7 13 0x15b113a3aac898fa52c1fcfb210fa1735d3f4ce83c4d86bb08c986955d87d05d1ecfa4aaed121398cd2c9cc4c4657651d4c44d21559194857614b969f672c33ab3c909218c8bf07ba594b10799aed8695968b7c1c99aaf2120f4b23259e724864b5d3ec045d85dcb4f613e89acd5608e7f23c51b5d869d12d898ab9dc28cfb3927c8a52c5cc847ea5a23f2d5cc4c938a5c9e3eab5d8bb0b5a39fc89a6e9f0fe1f5761467d3aaae2b4123228e824f87d27269147411469f8a9135d84ba8e02404d722a35e3e45666a30a38088f35cbb08f08e7f4ac063e2e43393912b013fcde2b4b08f27c52666678a89f23c9c8b9a399d771361861a2c22d863ea841f447156c38c889aac4aa8e72750a9c64da0fe1f4f6674aaec96851a562a09551cb63e26ca326ec391c059f4d)
(packet 6 7 8 0x146752721393a8c736aad871f14b4849cc4cf60a3b2a2e66146559d496896aac9b9089b25b498cab586cf))))
(br 94
(packet 7 8 10 0x4e5862629c9a4c350a8c61880a8ca983c68e8a99d868f50d2c7ba7211ea111f25142125a3bdd1e5b4f83c5254dcd68f10f0761cac4062a4c48ace6662969cc1c3f8994790f1592828e0287101a58f199c1ea621c0b78cc1f2dbdd328f4f8479468709bc0546f710178823e02a39cc1d869b)
(packet 8 7 13 0x2b6a5c1c8688715a9b83ccca2883a6e662acada8c273674dccc8693183a72a722d4c3f423d5675538a7c0c4ec35169f1e21e3458c8ad2e5fa1eeb3c4e724ac96ce60ec3047bdd5646483a453a1564da3c2df4b53927559334dc1c3ea727e880bf60e45a98a59f489921266b7d6e0e7520f2b11e2e5fa28c538a72967755bf4fb016192b4cc44d3b39136fd4f828cb5bc9131f5434b22ca9878d1d872b08b61a5644c156a361a67159c8c3113519f6327512a2ac7f618aa9fab9338a7186954789551c043c6561eeab1e267bf89551855a3eb547a7e9a9929652ca5bde0613f3113e81c85fa2b478d4c95b0e0e2064ce2b1924211e55a9d8628f195683dd1e9b4fbf44ade21164ae966914795b0e4307ac87bb0d2b1ee3ca7d0d21b3109b4aea63f4ad11e4599d864ad27257154fc669aa5))))))
(br 126
(br 127
(br 103
(br 86
(packet 7 6 10 0x12509b9694b2ab338fc14818aaae63f352962065a58826ec2516671f8294924a20b25478b186af66b090814d87d58a0b19123b391b247194de96464a3c9492a760a4844dcfc8189acb6674986861c84919e7452074712d828ab26e2e48c51ce26561d2e3f291198f8a5c7e8e2274b51e5a47d0d22e44c8bd2d87499a8ab11e31ecec39f89b07d58851c5d364d4278ae1d4e7553dd2e6f11)
(br 93
(packet 8 7 13 0x9d2665f4d29708d88cc1494a32b1ab9bc869fc929578695e2e4a40d7294484097d3a4c499ca4e2bd8388b2c48d11669099c15122270d24af52e9b20e47c23cd34b4b88b4144bc7d3626211abf94c548b86f1ecba2347b8988d5fcd48f8f7054e87f22c4bc0c44422d3b2196845d031f9488122c90d3e626952ae498899c85315ca32262b946499a6847d1ca6a5e0616253533310c398c6445d860d69711a7f58ca57a95)
(packet 8 6 12 0x25b1904b5874d8ca544264a2e6921172909b96d953123e445165742fc3fad936458c9cc06b21d2d1e55c0e8e2c44d63725131889631917a4e9629b23e25d629522211b9aad6061331123291c0d16b9aaa441ec96a2e5228c4b9467b2068b9888b30c23f29589ee320774cd868b0d62661ded65345a5d720f6294d6870ea55c42697370ef333da5d7e2c44de2287082ca4950760ec9eb1ae9dc1352bd6e6e14e66485230a73345a5d36f3)))
(br 88
(br 86
(packet 7 8 10 0x1112ca998ab9ac84494d23ea674107d90da499882d1427e67558fc244968e11622c52e8a47d56773ed966e14acb24a40ece40cfb47a0c648d832e4681c96e211779d143d82ae2f4b2991765d1e3e282612662972340e837127e8a89b9b53352bce1b29)
(packet 8 7 13 0x9720a8abcc2662a25c8f9336f1366782af4b51094382d9dd3225d765f4c72064551f4da648fc2491a0621c65a2c25de67782881a3ef346ca4ce177292124245da2e52cb5fa548a91581903132bb9a8f31dd150874d97e2251545d1e227d2822631f23f474a93151441d7733098c15415d87d78d1d12b484f9075dcce1226640d7ebb94c944d6222f666177252671f849330de26cfe4bd2c40d1a4cd4a27e29696aea35414abce530d262b2891bcd53a093712a2ed4b41659534c57a084d560b5308bd153e79cde3e53c8bd2c32d4a22c52e06872b625e3e774abce525741d50e4c49296a9144b2c8f8872634b1373ec44a5c0d1692a6c40c81a2e6241c4cc0e822068b1968708b8188fd16967794a568f19))
(br 93
(br 153
(packet 8 6 12 0x20b3124a20a9d5c8829055ac30bfa486bd8448489a2e9f495ca4a5054d24255e2682a7662a513e27c7982fcc6ae9b6196c3a9219a8988b92b4d29745e0b1f09f13ebf0b933a55320ad89a2c46a7c2e49989a3d8623f4d15794d3d071155254f08d95ca499cc29ba6c4c0d67f468c307d4b89735d9573210fa4253e1f52e057aba5cf6bf52a8426662116124c65252412e9b132c3a6cc62620f3128e83c960abd)
(packet 8 7 11 0xa554c3c57286859e971744e933528220ebf0974c941222973ed2e3731095025d4abfa4a8446879a34c34ac36960ae4ba94a08aba96932108f4c4bd12a5e9214ca852e254bd6bd2e372917e1099ad545f94d2235596c669655ca4833c0e43351562fc4c99d3f3189d1c3a91354e4a1534daf452ecaa523c2190952a7e8e15392a6c51d53929ec98a4abd125ab94755c5684dcc498ca6af4b3fb0dae13135e97094b814e6b21149abc4c0b9908cb84ab60a2e465c240ce9f4ac669a30c9594d2e2f1f))
(br 78
(packet 8 8 12 0xb929b1922292d2490a227d03a9af19a691751d5588cdc0ada5c5c1af4b8bbc6933520652e223cd7f31055c5e9644c30d73559a88bde4a6cb4186b9aacd64213655ad461ae453512999893512d86a6c8894d4d6271722644e6b25a48989337918e099a5d365ac329a09fc4d2e5b178cc7c4c86bae54a08b6ba642ae9f12ef396c141374b96932bd9888bcd45c89f136d7a6a9427ca6a5e5a78af6933320a5262e10d9183fa6c7b8fb1d864c4a4c0c5257919632232c34a86910eab06b47b0d42750f611e7361ab68e0694da1c82acc08b34905361ee3232c2f4de9b1ece21a4cb1ec45d9681a2d72a52d6455219991f23c09f658f9ec1ad1e436668ba2c56a3245e9e2944b5466986a6e96c36b84590499afd1909b869c44ccbe21b1745ae452e1aab13144835a2d729922e63835d2c81a2c998fe9b6bb0de729)
(br 138
(packet 8 7 12 0x19e625ea5453e622f53ea122225c909619aa85115289a997210ab9bc455ab9061a8c79aacfa0fa83aac83a65425c8b909f3c5361729b889a426dae445e60613c9953ea1528556627102e331129a53627d32a15e9715048ba6e22f4b4dd47110659a51a26f4b88c855b4914b50850af490a3613659516a1a5a95ae2542ad1a0cb4b52a85e6296918ec1a54317117a48869843cc8542a530c14269519475151abd56ca440c50cc68228c1d81da8cc6a1a4898d049893545e974909b469058fccd3e07da4a3443917a3a7c4c68211b3ed041fe9717a4bcc3e85c9350216ab9097888284c635a09f51a49407fa5c5d460fa7590d24d2ad55894a234515616a2d4ce8d6b9332ba994fcc57a89)
(packet 7 6 11 0x5244d92199a7c26cada5847b2c4c9669b828ad2d46ba23132b819c82984a6cb20a14c573f89533a6d3ebd18e1f4ee25d224d43990934d14445465160a23c5f1cc296733b94d1b6307f638478e63d93ca594cef4756890c5de61467705356a5d3eab))))))
(br 121
(br 132
(packet 8 7 14 0x434d2615289089561a9652a10c39883ec5d2b0ea4c856d5d3f1b9ec449ba6226261117b3a5e6645d2b040a54b5a0a9b3713631c4d90eaca0d2a21d4b2910e5552910252c34c333658a5094cae0a26c5e642b59ea2420452855a34ea7d9eab622b10b1a68959494d12b293084ad3496ca4de2f4589375ec5d29ac8ab252a12f40bd2eb0e2e6105ed2e2e2f65673a38508a35e82aceaa121abd6184aaf439861dce96a117a50e4d1b179ac0428f193092e4842c55a163634dc466e53c5e85acf6233726a5ea237d26e9a81ce7b11539d636cf098c4652156779692958c4d85fd26c747046afc958089ad25110e6cb9e8529970d94d2e2e4c53d094e2e2e730a594d3e360a689fb2a9542a7129528a0af52f671724a45fa5b3187d1c554bd5883ba85860a5a4a84a495552f0f0da6c5e66bb)
(br 107
(packet 8 9 13 0x284970a14d91b1ed469926a5662e9f1118d82d54b212b298c6c4697a2426952c369214f50a965228482a6c8b88bd2c2f6b3338da7d131509b8180d28b52ae62a16a69b68528eb1fac899ae4a6a8f2d0c38aa3f59988998cb2f68f5912b0cb28ceb1f52d344f5478fc163222445ae44688d1a53632e321470d3884b97c1ed968b5ca944cd4b8b91522f35508738f85728f2b26c95a1e06c394a7410e9d5c91f117a5cd48b88bd3cc2759491f8888916b114f819c6151a544f6aa4dc455ac441734b9094b8b828c7b50d6e3f354c846d3f5926247e6a995ec041ad1f3492a484a3ca42374b94845996b33112b5a943655291f10352a230d206889030889e476733a8889cd431b4f8fb52d331371f252889033a887222730974b50cad86a7)
(br 97
(br 152
(packet 7 7 11 0x9d2849b94c440e74b26d0f154cc828abca42c453a8697478c929202296829ce535727a284b926b29a5d1e22444459034a857e966b50b1c8894f50a9c1ae0629c446968750d1e2b2b0c78a915087206a74a8bb7b17681d3e8e2f453aee670f04a97ca116248543473b82957321161aa8264e6958cd9c4a92152a841bd76b1c3d4f1f)
(packet 8 7 12 0x14b95c5455ca49735cd2e6b1722e5351551e5699c6421b35a582562efb26a52c365a4d429ee69509d21e2e0958ba9d4b4b50ca4948a75d92d29215b4980a5a444a394d2e2e14e17a958baee66101a59cc5885ed2ce71928f159585192b8c8a34a4ff170953a84f92a5f39848ab42fa6c8ca52955d9dc414526c73d888739484ad07470bb3a9dcad8a3d8e7b118ca9e3f452224b453e8f29878456534758c2f602968b92b49594d2e2e17b1912d3ec5e6626c2ee662669b177569d4ff17082ab536252953a9dcad94d56e6a55c879498cd8e7a2328aa6c828eebb99a9e3f59))
(br 152
(br 82
(packet 8 6 11 0x8b33c5f9fc6791f19f497d8a12fd329703ec54f20fb2b459212fd42a712a4cc975d9190d2659f44b8819950eb94e91f0977da74bbbb9ec4d41fcfa9ac569240c8f91f2669b4baec12efb5fa75724ac459765091547d2a2eccfcd99c4399643cc725df6bf94a342ed364ae2a26e977d905534276f246d2b599986513686c0c3c9a48f9118aa854e9f043a6d161e48b53826f0d8c9f6221f4d2254a3b1c207474586799a1d96b1)
(packet 8 7 14 0xaa91115581a1e0a9905da853247d1123e45505bba653a7b17e1214d52f0110ebf176a14c8224ee9955a34888b93d9561298ac6440c15622029712f151024e8a0a5d13051597d932b15e8975344f603112824f4bf7d9493e8aec4447d9f2932d1433d1623e91a6f01236cf10fa3aed32a0cd488899d9d160be45cfc8fa67674b8672525557287a3c549484a68f0343840ccd2e176995cc151a14e99077408770ee81ae5322749ba657a7b12e0ee438678fa65728d0ce264e61dd7659c1fc0d4e9f123949038d9031ec2b2978c9753a0b22f8612dccc438ee7d40ac52a9b))
(packet 7 8 9 0x1292ce20afb4d94f1f1363d8fb4ec445d8829a54e14b3b90d439771746aac8293d4649988ba3e9794aed963ec8aa0a6927a116975da3622a508aa85322645da963243443976cb1761767b4a8a752a86534f)))))
(br 103
(br 136
(br 137
(packet 7 6 11 0x13d569358fd6c61a2e0774eae40652ca76922e67aadb891926aad47c15aa29d62f3daad2c3a8a724675488fb11ec311e13647dfdee26c2da3d4e26c971ec30d3a8f19d9c3ecfa7556cfc8c96f9e82c6bb1948427d4956cd48186717b1928a9ba5cc6ce09d2ad6319135233453eab4eb47)
(packet 8 7 11 0x56bec252a55d905252a55684155afb3dddc46c56c8d4e47d377dd949484665b4b8b93d4fd4b8f88ca952d1552b6333f0a3136ab56cb63c429536b945cf6461353ed2c58e7a51ca38a38bcf6971f1478c97256c8e8ac30fa8c93759d7e0bf4eaec5d9ed7229c4cc6c528a527ebb2313f8d852bdc3e9558aac66efb4d82e93d5aae414663d1e971f27a808b3a6c2f6ce8fa5852a6c4d89b1368fa5a668f2361cc49e8a39b8aaac4fa26c5aa243daceb922e414f64dceaad8f93129611f63a2cf4155569ece6554a52c537377d8bb15b7d0abcf473569d63709))
(br 148
(br 128
(packet 7 7 10 0x47d22c312d8d82fd2c329b63e4b445e96770b998c0e6a14759052eaebb4d9dd0392a3448935ac94b4dd3584909117a599484962424424c2a332c9536bd01cd1b254c8acd2d538f91f1f647d368d5c8fb11e9894b968a5907989ae07230a5a8a8d29ce62975991c7d8695)
(br 163
(packet 8 7 14 0x1171f71f53c5d87dcb69e8b27a8b84a8fb39a06321f647d9c4a917388a522e718cc957a2968b9ce3e2f4a517a529944551a41c7f22d4ab903c86f388cabd2428f8830fba29c57aa5b3ab45d91911e8b3b81e49924c657a9503525448d1e7d9957a23f4b22e56bdc2b5368fc8d1b25ac8fba7b0c4867a07bccc82bed5b255e97b039ab60a2b44155b679e854e0a7392d2e3f090838bb12383d653626e0b255e9572a74b14e678f833a9c5c9074ab0c91a2e0731)
(packet 7 7 14 0x46cfb1173eecf1f53c7d94b11f238f8bcc8cfb246414e71fa28bd3ee9ec31f612546de6664365a5163f092668f8fb4cc434fb96ae69e46c9ea4b5329e53e5b338494f24b5720e526af3305fabc7e621869d17ea514a4c5090bd11bb5a2e8d3794b254d9c42957a41c8f9dd86950fb8b9178f882ccc86cb4a2c7e12ad20e41e363ee2e12e1cccf678fae6e2bb)))
(br 130
(packet 8 7 13 0x8b822c5e3eb9031c18e4ecb6c34b8fab6b241c1dcf71f15a81d3d732126647d333d8a5877a9c7c0539d63f59aacfcac907177454782f48bd4eab598fccd862b251ca3a3e8b3340e271914747a6a4ce4a4951727a2957222ea796d5b13968296beb907dd868a514234619d6f20cf17b1d8696ad1f6206963ecaed2e8a23ca39473bd2ea73d13612f674797108f4b95abba28815ccce3f092a6496b24949199d2a0c35da8f0710757c57ecf335dc4c4488b20ec35c8a3a253f2396889a0c9fc545391948d17478184d81bea691a6c96c252e538a52d452ae4a733d9ca5947848b0c24a5aa75944c963f31)
(packet 8 8 12 0x26efb10d84856a058630c399014dc245dae44d8ad409f51b351725252156955292466974716facbee9a17626d3e52d87332365b9acb452d7609b2d6134b44e8e2e54a4dc4d93d486261473361ac41472d22a456c3215693792a96b22eca3c4e6b1f1f607720d77196184b47dd15871923f09099a370d84cd55a2540be9d8cccc3c69735267131019a9454d428e8b19436cf094daf480895406624c42e64213e9d98d654a0b9aac845cc0478a025b9a90114b9f89fd1ea6576ce2c68b1929653632808576975992cc63e4d452d4f4fc83a7e3b13f8c89fc65221b483cd6026bacb0c41ca5ae60220e5885ca2d1b011d892ac483cd44688f1570761c04d7318182c62641d4b619ac30e32ad0496b3012b204347915aad66671961841d330125a4fd9c2369f297014c94b0c7a5c7eb32598a6d7b23))))
(br 130
(br 97
(br 92
(packet 7 6 9 0xf121e6bca412b34d2e4211e4d9dd2abb08f3d89124229652d735847a74a5539770326a13b559f9352ab3fc593f13a22d1b3d788bb1ec2e9fc27a7f7bad49593d7b88f26d768d0aacac43a2f3d9aa75331114e31d361767f8787f35d0f5181369d56b1ca59535db5cf61311233dab53ac710f5286956a9d1f1f)
(packet 8 7 13 0x14b293dc31d29a59624cc81cc45eca53a9b15934848e530352a9c2aeb2589214e94a27494a9e06244b120620dae9d5e89d17623e8310621e065da6d3abd32c641ed8e18e7511ebb3b8b1d2c1ef2394cf423cee63c64a2464aca762e2c45dca4478bb4ecc45888b9cc27eb3154e8a55dc657a2d46baec91a9c18e998c923949460608f848a594aee5a951117b9152f448ca78a8919667b1104fec34b8f93f889a6b253c99d648f8b88fbacc7ce2116528e22b2414e9b43de3e478489bc209d53a951ccf453e569189fa46091dc6f32da5d663f6194825b3d8bd2cab9119ecac47ccc23e5a1cc4b4eb61a282adee1d4e66d0bbaca567b1f8484feb31f09fd64b188fa9cce3e9518e11e915daf632ad))
(br 85
(packet 8 8 10 0xa392d26e7a8914aad0b7c7eb23c6f21e444cf55b111172f646504a0a3e8f1917a4ad1f28f25388a0af417a8fa3c943992b0ef1f46cf5120f78bd2c3de563de8e8f0a2af6a631e8f1f0e64ad172a6a3c7e966d56c248489109f92c8d2d38887c8c41d3621e9b918ec25e3f2d44cc49aa6220f313481ea044ad1f14f3134aed4a204451031f5688b85aab62a7f102266624245ac7d5a892568f93223c459de8e8baed1ab9)
(packet 8 7 10 0x4948cc5425d3654c4da06914ecc447ea64ac50513198484ec650f17109262f13f88c8999886184a55762a651d77252824c90999c6433a0619e2a5dcc512296a2a671912e99816632a5a9865a1c92b5e8f314ea7c54e560cb52d4e3232d3a32c22d8e9506f5fa6e46232670878ca749294af12628c8a58f7318f8f12b623231332ee32133a2a23194e92578c5e26254254fb959191373d08926ecf318fd4c8f84dc7ea71731e12b1)))
(br 97
(br 136
(br 86
(packet 7 6 11 0x44c89a432b1139084f8fe5643d1f4aea62025163ec716247a9c9ebde464fd4b43c538b13b9f42eceea126a51a3e8eab1493ca0251d764d5ee3c5152133558af44867aa39214d61252c47c8c8fc8515ac840bdc206331f0db23a2ca448e8e1e29b4acce2c45ad64588b14ed152b2565567b13ab89b44c94aba4a5e2fb54c8f8869a44a54919a054e2aa58e1a4f2aaf1242405159aa53493fd2d4717)
(br 80
(packet 7 7 11 0x3bd1d2323e8c94755e574b0653991944e8e2967748e02213294d49a89aa650d5a87b52cc4c2f7129a488f29b298c9130fa2274733c8656a726a21b358987d4ae2a2266726294c6455e42129a3c84cf2b52aec4a63e8988318e8f07b418f722f4b80a1d3644c80a268f958910aaad50e32af6329d)
(br 92
(packet 7 6 10 0x438ef0121e809018a9fc479353baec11699159819b6021352a9dd769b0a36b88d122570a5cc53522a660235c0ee5d4c9cc47881519361a44d4cc54feb509b4f46ba1e1ee9b2432b34c54fe1f7670f30f5392b0faa713626c459ac7e7f5da9426dee518adc8c51a2f4b28f2b4389ea565111645cfe4042ea1f3d09f8fed72b43994b210e8b06553835ad46543c0d2244c3ea9d769d)
(packet 8 6 12 0x296294c29b10621cb29d094a0d4aa722e8f8a514b9ec7c8fbde3247d3f9489105145d369d1179ea9427b238bc64b30d0a34688f5a828d57296418fd324acd2655384c51a4cc54968ab86b21e61a4a6662b50c74c9194e964185461e4638ab35a656a094cc423e6294d653261468590b26140d3a654dc042ae3f2b8ce19d1e2d4a38bb8ba2cee43c9592b87c5495848edf3187ac455947459030b3534ae1f014390106986834c3536b50f72333d86a95ae007e9b43964ca6927a78a644c895cc4d21fa954e7d))))
(br 94
(packet 7 8 10 0x3ec670738f8fe5187308694cfebb4889ac042ae6af720d3ead2561ee731eea37d875204b1132424ee9f252264a67f5da544a8848aba59dd46146fb2adee156874e89f0ce3dd139a9dd76a10834f8810c27b9074aaec94886aee4ab13b92943440840a8e1ab10593692929e1e259acc04d29d4392b162671354aed240529252bb8fd5c5651f2130d80a8cfe9b)
(packet 8 8 11 0x92aed1b414a4495764f49e9cd323ee53590b5a0a528113d958f12ee662027bd5c53a8e973505c936a5173357890d21c0ff4ba7b5e522af4b4cc4368219c4dc1e671321214d3e434869733507556ca4ee955dcb4a38b1d16561099ecac2942fa6ca28bb3ba569b4b1255d8955ce9624a9b5292b9a8feae06535cfe20492a6c56aacef4b51c7c137335184551aaba0825576770eaa703aa568a39948a7504051d2ceb79a2ca6461cc95a1c6715628d364ac51aacea0654cd16874e84860e771727ba26675da34898774a61229d72999a87b8f733a7c1768383894a448333a9d4aa1)))
(packet 8 8 12 0xa145444a02132455125758a6c9b9eed70f7143318fc244654216b012c5363ddae4aca2cc6264ac195133184d1c3c8808ca87448f728e89898f726f1f0b544cc612ab2aa29662434575ef1910f1429f8f843a6603315ac8c4f865d2c9a94b11b5994a6c4ce369f4a80d33580826e527fa7d2c949258a91b1964ce369f22a4ce1e194fe1853a9b80d650e27cbb15b1f2670d14252d2ba491f86c444f84d9dc4da1d62515254adee5049f99c662623e8d23f2d12b411ee4a92bbaca45d92b14b59cd5ee2ec25630aae6af750d244f92b7b8a6a66a51ee4ce822553f455d84dc7d631914fa5a3e10fa69499a984970debb998972ec32d2b4b94c342cc234ca6f9496a2930d4aca7850a6e6e2f3670b321eef498688905346acc51a85574b9ac061317))))))
(br 130
(br 94
(br 47
(packet 6 8 9 0x26c5daac26e629c886a6d9e7fccca5855d3f2b4a8a556886a024049d98aa4989ee1ff554353199ce537172662762e4444e90138851c5cb339868bb22e11ebb83842a6e733316247cac47ca55ac3)
(packet 8 8 12 0xc32c44daec438479ace22aeff1314dc5c3f90ec34e86b22e4d035a1cb2c34cc044f891a6cb213a9f1e62e44c404fe45d77314ca5426e2e0ab4dcf6121628523d86ad1660bb4f957171fe4f95b09398ad5284cca6cf2ac7b899aae3722a678ba7d36266830e245cb3391364f91e2732325a45e733311f293fab586162205764cc8bcc6729b16232c3f8ab9fe2e9b4f84dd5ccf3fc1cc4c9fd37175da5459987011174d91f7f91f23f3d848b1234869fc5da3d86ad19d9c21e260b1b1d5e12162a9226bb86827c8db0c248b9297f8ab12d3f91b6184a6c4fa944691ec3568556668b84d89b99c8edaff02ca66660b2999a92956b0e0249))
(br 82
(packet 7 7 12 0x129212283032075d949b41b53aa9212026e52d763a5a1af291319189fd76528736c960695099ac458a7c4aaed530d12d8a853516c312a4c51f8aa359e47c11f1596a3f2b011c83354ed54ea2231512d223358ab0dae20f2d28a9692d8aa349892d0ea35cff2b88d348fa7576b928a2acc35d88fd55624cc84a045cc369a1ef0d1ef0328a5392992c7ce2ad)
(br 97
(packet 8 8 12 0x6d9ea249f2022475b27b1144a8c16d1233c1a85da3e4a1773135cb68906791c04da0a31a4da8986a6c3b83bb3d1e2467f8088f1353a9dd764043baec5dc353655d314045345b96883a2ceebb54ae435eba01a4d66f42a9d521ae6917653aa61a48c55d36698092309ad5ed249c96d2d1f2512d446730d22e548bb1a47f8ab9b576d79686d81cc51214f33137172664351e23cea45d7623c8ba26a36bcb50313dac977115ca74478da5484dccdfe42571101b8a3c406470d9691314f230479454e29e126d0afcacff84ca49393d91bde064ac95a53552532524648d452883cd6495c24da555533d1520772e865121072ea473d5cc3622ad)
(br 103
(packet 7 9 9 0x1766922e2ee4aff111aaaa61ff335d84e6aa691eceab9091a63012123fcbe45cb689969174247fa13258f87522a1de3ebb1364365a1de3f17054d9d762aceb091079892386a068b5ca344f8aba7d0228d1a22f4516226c81aecab251024e8a946cc5fe21c459ec5d917ab8bb4da357295)
(packet 8 9 11 0x86c4428f254ac248f84695b3d13f1f9188fab437c5e129b20232e56445358f8abcf484c944e64a9d212ada389ec0456a9c586964f569b1c9456895405320da9b296951a64b6d91856d1c28d3f1f8bb5c3a9764a41de5235d1b6d11f46c252a4954524a4d59647e8a252cb26692c7eda8d12926725ae93511faeca4d29d8089cc2440d1f59a6d5aff13e07734c0427d13251121a602b37f8b14c4a58429a663014d8b31a49b13a3a811669aebfe0271043a3d3e07534c048f90191c959610e11e5b7ba7d36891323588b3f8772128f0453bc7cea1ac359fc8f22e459dd76b9469294b480a2e91d14468b0a4b1f96895d562f0924a8b81fe2f457f92b47d1784a6c2730347a3e0a74591e752c8a0c5c1fe2e8d86ae55aab)))))
(br 94
(br 127
(br 138
(packet 8 7 10 0x6b518ab26623d466b83a844391e23c58a1d47190590d542098a64fe8712745eab1b4aa7c23ca69f63223c7f12e4a60f1350929099508994fcc483c652abb0993e8aaa6e660fa9b6389891b074a83a8fb4913383cd56226412a7f4d8a143c244c965107b3e06922670729652ea727849a4a98c3267534d60e5d4235968c9d69a7d51c0423c26753a69f54652c61c4c8392f335d8618faa326e11abb999e44cc26e973751c2430d4630cf2079a6b0eab293f8a29293f8fab31961f47f4dcdd62ad)
(packet 8 9 11 0x2944652a9f1420c347a36a3232953ab3c22f4d9988d28a8f2aa569fe524644ca3442519b2a7d2abb20e63a66164691369913261a843e823e6950c26ca755187d2ce27d2913e4d90f65a5c252b0105d8cf2ed374b1662045f4dac426d627d8c8679d461830cd675679774b5084fcc44e8a5d14c758c652a0cb63ac49c95653d96a31373313629333438196a343c1e121fc5da843e8a350a6e2e1366d13643b1ca38cd2e0335))
(br 139
(packet 8 11 12 0x30d069b13361a844fa548d8a54d8fb4ab3c99aae30c4dcce0e2129f4aaec2568dca410f6799899a1d42c3838aca841f576b1253310753e963498485dd2c21c4fd5d432b10e52d46c307d7b92a30cabbdc849ee23467b0d466550a6e033512b4cd425684ac1e624044acfe2352a2b30151c1d360992b269159a69f6fb010fb3a888d25553fab47ba664ce0e26c4da1d46a161846d461349aa627d4dc044d6029512a1067512ba99661f5367f438ab2b2135370151a842ccde20ca54f93704d9256252c99c6d47492822869b613fab613151f6058d3667134d82745068ab199a6e721394d5ee651098d90916277a0a54a11ee46e2a58a6d3e42412b3930bdc5189cc4cb5c25362ac1e51a4d9fcfab1569572271f109a5935a2c545894a6184fd9c41e12b14d9572af4d89ccd764c44ce2b091314da721774b84cd6030d)
(packet 8 9 12 0xfb0fb32aec4266b011322ed4a950aca660e10f594066a13707083d54acc5662993ed4a41c4ad0f350cb0184843d1ca5065808991ee798ccd47d92b83c5586a12564f90d143014d88390747a8c20267479474b10f2b21a29610ea3509941f6b3158089cc060e9b61c8c4c8a12ec919f70d898f71374d82a67dac9fe57150591ee51984399d48f8eb3d8a8958739ec5556ad84895b3d351629e9f44666e9192389c34123a2ac493bde1a4ae2aad14a2ec52cce51b3eaa24ef78689d1769cca45264e8cbde6a056d2c468faf7a2947498aa858711)))
(br 134
(packet 7 9 9 0x454838ad91ac42c749998a1a5cd451907999eea514689891aae8a4e8a2a2e5166f1914b9b8875167e8bc9452e4a2966a51849556ada2c9def111364cc9f2854a424ab909b5a6c2fc8fac68abb2ae4c5094fc6e6a46c4da34b112a26ecea5163019189f1622369f93a9622cf)
(br 138
(br 127
(br 86
(packet 7 8 10 0x20e7f07d31e9294c4ca08a5c44faa30a493b1317629b132a4eaa194849e921167f9ba8e22c30a194845a866613737222a10819b911049a4a049aa30fa206522532d08d50d269b13254fea52524a41167f9bd26964649518e07b2aa24ff4942851cdc13a59a49f4a0aac4583d9fc9b4aca596b1)
(packet 8 9 11 0x1110b98887f17ec750d34618a324a953fcb4254a13fa7c525193e846a84a68a614d0ec95367d12a2548d50ca42972d51a222973508529d269ab93fb5c2563e4444fa349ad35420fa9b26a89ae49514f9a9294a8a4d3626a13f89b12a4dc7c83883cb4a4d362620e6725a27e9a975fa8666bb12594a9225488a253e535ae809070d75c8839aec394c4c52aa64fafc40692b19981975d92ca40b2a134823cd2a55cd2492aba21e9b190319d423e97079ac044387f658598598dcca46d1144d24d29f09f252692869a2521043ea6e926952919129928facb58b5d469d))
(packet 8 9 12 0x9d107589eead266838752b546a107da742b34b7d9fd472d14da495225abb4ad7226c5764af7508a34e92352c7f0b229c8b6392b212fb3fac450827ed73713f58d372318f4b92bdc58e4a153259b87f14e42422eaa3f3fc5c40c9e9626c4da8646a356c44618889d57212dac861aee53079985093ec351899d341fd7e4acb51f12d8392d133ae9c6b22fe9aa148c2565a4248387f5dcb4459861872b418f75da354329109146a9a4945619092537117e52e56b8d5461d2542524a4a8abb1872b5cc454acf))
(packet 8 9 11 0xfa50a5b451297ba5b2308b589ee28652a501de8e5b8981f6da8949dee212f71373cca54a1e43394751a244ae8e0ae7d55a2e1e48994d743c8f72c9096b85705595e7ef724f473ed2563112260ee11e99a8546c39484468e2247194c4c229412ee26ab4684a4ff132fd4a0ff131239cc7c4e6da52d9484a924fca4c4e8f110519bc559dc468cb249127f08552a2c8a2068b11679224da22c1fc529b0822ce267b4aca562ff))))))))
(br 94
(br 124
(br 88
(br 126
(br 92
(packet 8 7 13 0x53c7b8874d855633473bb0c8e842c76aa21c930f3a2a6c58c889168a6b1618ec562e23a88d16133723a0ff15509092868a2971723245078c760a93126a787f21d86026cdf47b4c7411a5521425cb245b4d162f15aacac3c68a1454abc41852aa18e84ea863210a48d1979817d268ca161f4586923023485a38c32bb0c5446a0a07a7f12e91123126cb3f9852a24c4985333d850b1d10a78843dc5222461f19aaccc464d651442a9f0d879450cb4aa33338e824eae670a5961ba9852a08ba9e7f30d862aa195ca424626091aaa663614591c3ca2923a58c3abcae520ff551970511248d8620a8984d2caa861dbd462570549a168e087919855d1053baba41d0a474f34ad2f570674692226c498919feaa6108dc8cce974a826cc25552f238287725c1e7234b99c44a0a9342e066731)
(br 80
(packet 7 8 13 0x518993dc8d4707ba3afca39471724a4ccaa28f25988a3b2d6a0aa6b4cbfc3a8f62547fa8eb5989471397f94ba39864b0924a2a8a39fe8e955321ec2aa1666e932b9178a832c992bc74aa266ff0ae7f937339338b923252ff92c75093a9fcc20753fc75314341d5469d0613b8a33a8a381a9fe665733bfd6a9b12620d8e0ce44478d1d768316a464aa3c65693254ee1c44e9ec4d8eaa30ea5a9236399d0ec3)
(br 134
(packet 7 7 11 0x3cc5c911459ba5298afc4e43096b31093454683b86a8d262b54888d0de789242493721cc2413aa6c7f9964541ac949c845d3a8da29249ca62614d9c41ecf24243f8ff29a15224547b5f90912e8d232912d5368926624af71398bca55616b310513da453a48c99a6c4ce2eff266c32524deb22343ac5e8a4105562f3999a52911395ac249295)
(packet 8 8 13 0x1237f84e89d3fd1b4538a6c468914ea542491d3083f98423493457f91d2ed150ea2350e10e8d3fbfd2b5528a8e83ac7536122bf12284879a2b3752f029b28a2d5224a47fccc2ed374784de5122d4851843fd4724d544a493092b222ebb2ca52914a9ac8e87f917a5c4c9494b7bc8e722471d22a454feff9bacc30cf6122831769d4a937244489477fca44a92278d1536126659e445e8e22e3da466695aa841a7485132499967928a3c8ff12e9b1257fa8b7948a24265e2274ab48a54d623b3759c644c9869290520a790134ce9365ad40cf472ed6a9b1051a90584882a164a1563d19c855aa4512214106612f87b488838a285c0a752b31))))
(br 138
(br 101
(packet 8 7 11 0x10120222f334deaa7d13e51c55a522d491e0eab373fa845a93715686c5d424ac55a7a2861a95c5d0e4acf303ca1d569e84dce61b173ec249e945a594f1554d88bd2697398d89f31c0f259693393e939a2a1e4615c4a99c339fc52cff2924a48cfe0ae370ae67139919fd3e7d0a10a15ad16c22a7630fb239289952e72879bbfc24c8ba6680a1d464ccff26e19e669313380a568742937033da6574d29e10143d3e464dd017fa6495c245565621c26cde4050f6191cccfeb90ab3ec4a5f74752e2e0feff01b9b53efb9b8a3c5c638ab31cfb2591887c5c3fae47b8a7c5e1eab9580f96b61e569313e31e8ef309bd254db58b951e3aacc5c4fc8e66d7)
(br 121
(packet 8 6 11 0x156434ab1bc5c99b1c4ac9c8d87b9189d9587125c22e7149aad2aaf13a09d3fc5d2a0ae9d2fc41b1d42c328a3ec86a57094b91d12a38d149194f0ff479c90d21b49998dc51e7243486d2666bb8ba6c92a7a9385326e66232832545527b1db092312b3d2c32b24624e564f6d26d5594b27a3ec8c91926a7949536133386855c94a4a4b270977dccd8ed70d7a7a2e53e7e524464fb45045e46973585acd6856bcf64e10a1f68a9315536a5e5648c9d10a8ca8c08daad1d5e9b11226446cd6631ee46970fa1f4c21ed3a10d9e8c75269e4122453eab1942a4e66b9)
(br 141
(packet 8 8 11 0x50d64509554a892ce45089542d568aff0b522422672a19289f86c240e3554c835a1cf11f645cb535a152aaf09f0b6ab19d0a2aca30a7cdd3e518ed424747f8851fe9f394dd6612b92937aa8550ae79a4a657e7d212149247558ecdca48fa849372ab758ec5d3221c4759f370fa2c2aa977a5ce68a21b612ff492d7370a1405fe8ed54ff1751a6c24e6e2d7374a93711a5f9f6924a463ccc2bcbf0f691a6f0737aa94f49c7fa9f332d253e9b37808974451709724df60ce6b1274faaa1656b9)
(packet 8 6 12 0x45cfb3d2841f5fe0c2cf11d1aa7542117b595f2d7377fcce1a9b17e0f2fb19dfe28ea11f6c726626cceff848299247f9f4808ab3ca84618594049222e28491a8f133ad153a0de6701c49275a2836ad42d6e2613ea1dfe9b51c9491a5609f1729ec766efb12e2244bae5af2bb584dc8c5ccac21230d3d8ebee6e097bdae6576b4c92b2ccaa95549ae49384dc76462aab995a64ce2d31d27b0f2021674592c9c8e850d253d27e5667b5d618136afa3d164b233d8247559bae47f8ff3e878c8d733d1453fe4a514af91a6d4711))))
(br 146
(br 132
(packet 8 6 15 0x1367d16a509ff392a73126e89a56f723a20f0d1674db3ea61f64e537757fccc565314e6da10e51bed8e5d4fb7fd1c51c8a1533346d124a91b13679aa4da2849bbdc2ec7fa56a632cf3acccc7fa965dd1d6a0d799d4c59a2454d26a3a550a2373125652e6ef723a41c20e9ba6ed6cf272ffa98bb0cb2bd4eb3332b20d73caa6da0bf225f6a96383eeeb337fd1c4b912264359e222f30fa3cd12ab3fe7a1f458c9bdae9af30a3af8d75e428495c8dd6a6ff999331534521435df6c72be28df6ffa3a3454c28547477d89e98ed727aab938a593dafaae260cb318dd7452d0e21d0a11a6109321cca854a899127390af0cb3ca46eabb13626d96a915e48a151230c33a1c9984561aec0fe9ba39ae6d0ff15d4e53226d4747c09854329)
(br 156
(packet 7 6 10 0x2530d4dccc285562a5372321ad716b86883a7483aae471d1366b9473da0e28b07136a391c4c4aa261ae4aa74838a1799ff695d845c6bcf526f35588528479b5e57272b289850d4dfe159b2ad40b54aa46b32729e0eeb54d88509516662b548bfe0215f611974f246142aad1457d66a70720f379991322e54a6caf1371d12a3fc53dff0759a46531b)
(packet 8 7 10 0xff1368e8859bc04508fa147594fe032729648e3a4ae4ef71014d84ea564e285fe09d4ac9caa95e4dc6c4dbfe3b332b226c4dd37338e899136a389843a844d90b0108750937338d91b04ea8c4c9471d8ca864e196c727eab136898cb99b5c31cf60d651c8cd2d06f36bc9c3e9fe2448710f291f621e63015f94f04ec0663374dc6d535d095428ff5d8868653eaba9b54842c7457aec98aa48c92a9194865c744e83dc4d861671332d22bb21a6591359a15ee52d2b12b8e92b5ae2f3d0f3c08bb28d43331863cd76958a31ec28cd630cf69da5d1e4f45)))
(br 130
(packet 8 6 14 0x45cca7d0fb4722f2322644ca4bdd86086cce8b538b89da390191a6c232136938ed1e6607f1aef70d784d5cdeab078a4e3b4795805b99a6c7baacb9b59bc5146bd4cb99591d2e666938b88e8ab6bce646cb23a14f9391721f2399c349587b2d64f6105f8359bd26c3938998c349c3d52711193ea1a0c38edac4aea6930abadc8e4e4341569191865c8e667d1314aad4438831567d4ab0e1e85a284db3c3d90a256a94db0c26d861373343a2e9304c6668ba553b4724e136f761a2e2ab4509b4ecc667239c848c9c91c4c2664695ae4b59399388591c35e30713d938aadd5399983ecbb9ec9c43576aacceca0d793a744cd3b654f91915e272c76b87da8c4f612935cc9e8e2645ca6347172658a94e53733099a5cd616a6b55c9e46f3)
(br 134
(br 162
(packet 8 6 11 0xf32131b22279843ad4566729bc26375b26e214a341e4ef72467992712388a0ef161891c3e2e2e51d84cf4618933fcee1ee6f33c59cdf173fd3621cb922e2a6469b22e499815ca163630c1c586465267fd4c237553fea617685b5c5c3d8aad4d0a2364ddd61f238389b823685c1cde3a0714ddae2e9312e16d5e07b57a14975c8a94dc8de63cc0be6f4dc5c09b9bc75e61229b1559ca1e2e931724f90e3c4a94dc8d9733)
(packet 8 8 13 0x12311d5ca142231d8d8c37bcdc8e883b0e462164f3d22648d278392365ccc143759994d08b92733799311233365dd52a32d1703fa6e663dc26cca285273351d356a21c5a94f20f2999d340f38791ba98898bdd48d92783d96674906197256c2d70f99d26fb4dba8a9df6cb3126643e520cb758b84aa2f33839371ae1af3349c5de73d42c24267618e82cd0f4984899b5cc3065ccd1b1d388910d7bec251222ef124452e2e56e377b2370f21241e7a4069e2749890732a17021369365ccd2a08bc1d2a9111b3ea16aa3fca324e28d278dc0453e362ee0e46c8b9fe9b51821d271765ccd6b39))
(br 90
(packet 7 8 10 0x33a65524dd4541a6c13220d529b32c04404258de7fa8d364e446d0b01659f43287f157396589b03094536770bb4dc6c9cbfd320cb312d31942a5426e651fe1866e573f82b9fd393e8195269b13624c9ba6ccaf33383187db0d26771264d9fd4618e4b06709e4b499dc63a0c368c2418611264dcaeff3fa6d32a1)
(packet 8 7 11 0xf3444071bac05371b07b888992667d01ea4e66b98dbc4a3a72139a4a86124e4245728cb2de20e30126e4cd9688bc6aa75032e6683107016b8f3266cb4e4e226265464659e3553e8998f3b491b3d2321ff09247119e88b865498e48dddeaaf15ca14a699104ddae5c996d2859e89bd548d90999b2de24256332c84996d7093998850c350a761f319ca54358a917ec32a8b342838c5c54b0cca42555212aabcc48b2c41ce21bcc342c652a3c49d078d549295088a464e445e27519645cf31e355359171138b9bd66855c93909d17e7183946c35087127b391262a4f14d942136a32a4ca4dd3d84c445555678878893328e5723cd118ca14fb45)))))))
(br 128
(br 138
(br 84
(packet 8 7 12 0x1ae7111b93a9f231e61e70d19679aac48d5679d3dae504889e6d79385aa3c10632a3196465473d7f8cb3dc5adae4fe474f0f76bc9c232a39ebff2a7d14695a664aca7cce9a1acbf051c8c93a0c9c96bfe3658499d3453e461268528e4f4179861cf44f65aff2832788ae4414fa284f71f69a14791a6c4446b46e5a46e6ebf0c799c16aa5a422eb946d847d89bbed1b119ec7417297658ab2668f266888d7929b51a494990b58881bc866b15d2792a3c26492a3d1b3d4383d92379cfc8d84c8875a9ae47555f89b13f2192399a849ba4e2a7273784bcdd3f0de8f9193f23dfe6b17226e21e67550c33f508368e26f47a4d46f5)
(br 92
(packet 8 6 12 0x51c5c3594f0997a9b4922149930d052b11e21c8551ccc10ea1958a32d2acc5e674d27ea081b50f231fe4de2ea30a7c8e7e24727a0a657e25a16943d3e832329a5554d96bfe962826122f4d1f62eb27a091799926b31b14f13b179e831e9f65028ece6b4bbd68216551863a4c57a569f4113a4294b51cf64e25c9eda656224555268513a11e4ad2e9d9e9ac23d3a0ce5b57826e46494ba5449c25cdef591a8e66f30bfa3aaa17f2d4ae9a4b44ea2f3d1ee534fb96e04621ee8f25c9eaaa11246a1ea69b0553f8faa31179ea5aaa927a0a144ae9a969179ea749311)
(br 76
(packet 8 6 11 0x1f431d61c0847d1de617e55888bf1462fe92254d26157c9c2ab393e88ca8c222fb037d5537755192346d375f95702ff20a5f865cf4bf1e6c30bb4286f0b27f51833a556a9b248f74148da54659673d0ff31eaa828c77b846bfe7a9b30c7428450afcda0b223c919cd2a3fc439cc9ba9e67a5ad6721f459a74448a5a3ce60d65d0890966ba59cd0eb5248a5ad47b046c8cd611b2359a7448e4a1559ba6cce21c1d84bce4d74b518b565bfc0ffa6dc428c5967e7fa5ce54229f390d650a5d37aac6cc2f5)
(br 80
(packet 8 7 10 0x23c8ec447f8f531de6bf26e4664a1863e89b3f866d2a3051bfc7f9a428d7f1d7d88310e7b063c96b243d2a8f04db1d1e3d9391363d6726943a8d869d0fe28e3231cb49741752a8f0fa296639b90ea37a8519f62228c51bfc0e62ca551e1065d21d46f59cad48e8a5cdd1b7a825d3af504ec8deabf79814f99c8d0ec74745fbfd9610e31e662763a0fe3b0733f7fa6ca5933aa89f9339ca1d3a30d250ce4388718e733363bd54661)
(packet 8 9 11 0x2d4610b0a75e62471112782bccc245d339cb5c478c724a8f57847b0d6a1e626d6ac746cc24109d929257b88d246799fe859c84e92af318e999fecb309a425aab3fd966051e0ff65aac9232c7b87f99d0e8f5a9191394da333f1236bbdc79c150a24e7fa368520af318e4f5fecb309f49192b27e30d1f233f879a76662349d13630d254e824c95391361ed656a8f12b48d56504c223c23d574b5ab2d0e2ac4eb5d2af5)))))
(br 150
(br 127
(packet 7 7 9 0x58e7b1127b2714d83ccc4fe4a4cc35ce499d2408755b2e7b4f83c8c6594f1753f8bad569e99c8e0e3ec3ee6f5504c8a1439966217f37aaad6234b2924cc99d26ae524bbd56a655c185334f5257e2af552aa2fc8798ad498aaa556534f1655264e244a3bbbee971b)
(br 145
(packet 8 7 14 0x20ad726426e626b809bafa452ad786863d542fd8f4f8edd44d92948941129a7c15722dec0ae452c61d1ef219729a7e4d321572712a157672550ab90cb2aa9b98ccc1bd8e47421d52555228555ad4948a4d6e4e4a41ad5643d5552c3bac1c93931a08a7ad493abea0955a7a657e504526baadc9c5544c6ee7f4c94128213a9198a1c6850f55bad3e971b0b9a093d9f8451727f132c3aa8a5d6c17f55a3c741528fa095d55697315ac444798e1229ed6e4e18e850fa48c15ae4c56a25527a08b52b69e9474da8c98c1d873906713655bcca3acecb07ba7a7d548a9cf48294727f5f7ba6d236d105b4d3dae2cf532df411531af7db393308f839ae6bafd2c55863c6eab4f13659c5eedb4b09b47c16a62fc65a96870ff0563d1e6325)
(packet 8 8 11 0x12b41c52e0eb90a9c9666d710792883a675f8782a6b5a5dde37311076191b7985194b47c9467c6ea7271418392b1225fc6d9e32c98a5693c9447453e1b27bac6ea643493c6c46e634d1222d47da5d7e49e0b1d79a4c56e4e297318d86bbce82474d77d852e631b26ec32361e6a34f66efbaa87994b3ee6f3114ba9c9e4a11e28c8f61d4c95abe1fc51aaea73111baaa7f1d5ac449595579894a6e0e43d075c87bccdae297372aa1734b8395395c4456e221054dc1e670f988639530d662d220d77911235a46cac792c649585aab75da5c464e3dd2b257110f79bc1e3b47)))
(br 156
(br 130
(packet 7 7 11 0x21a9b132d7086cc62e1227aa3d319589d2aa26e0e91156186ab07f5593354a3ca489d83a8ea6f52b663857efb494ecc6470f2b62d42fa6fa98b591a741866b4ebcc0d655176f55aa64091cf6b733519e63cc3593a23d57532b72383a452a3cdaf27)
(packet 8 7 11 0x7fccc519ef172a6095b4d4eb7271174a888d2c28e23595a854ca35ad664f1b028ec6ab8b8a9aee661235314317958a3ccc50848e0ea148d6483a6727266d77b8c0d5441ea72716baacc54b137b28b5083dcea645cf3b7a464f598dc9415775a995b91850ad491d9e2251c5ad1e9e89302d6b29347a1ea72b10e2b7075588f15d9e84da3c4e8feab83a1c4ceb624692a3a9c8e1e143530439c55214237d4d2333136508a9aaa644fd7791850a1ea6b50935088714607a8f43a856b590ffa79533cc2d287b7c8e4a1327f0df492464dc8a952a661dfe61e46875ad2e36f5))
(br 90
(packet 8 7 13 0x1fe939ea1471b2b3278ec448e85192b1d08f9bbd63608f1cd875993c942ee3a26644692f511e5fc76362228f07ba3e2242d2482d041cd2a14b1ace737478799cc8391eaba0c964e9123a0bf20841479b5ea4cc4dd7f1daa82464b27a0aa41dc30956878885597e3cc35a3c20c8f35a8e97119392326622291a4c648885fc452207fd2cfe247752474b439853210f230ab0ce7fa1e971154cc63618e93d060a4cc79c9c526b227f1106b54a657f1b8e851ccc1bd1e0a1309529b99c748295630e4ce33477d9172ac4c937222a3bd542156f5548f314706bbcd4d0e8f48c6697271319184de968fac89313626d0ea110e3d696a9518abd54b5aab371e62655349a473f5fc6e4b5d)
(packet 7 9 12 0x55413fbad5636bf222f7246889119393317f1d2674d06f26493518655fcc636f5093999e7052662ac47d2ca3ccdae3169b1964fc8c91935cca28d434729e0ef19a3e3d37338e947414415773318718e99c668efb063de47ad868e8b95351ca9cc6234b938872469b24649c93b3d474b2aa474cf18f239f84dcc74ddac4dcd72329eff98afe3725)))))
(br 123
(br 136
(packet 8 7 11 0xa3a4b09051edb458c8b95167a28b5792c5c2ae4a1ed3e51423d73a2c968e2949291786a44187452d61a41c5ce8b4792a85772728e28d1716ba2d2e4e15f8e8a331c8fa395f13a52d8f4754cfc55c248babeb8855d7e3a28c5087b4fa3cb584ddac618f6bb8c9072b28f2b27ba5a768f4592c4c26d6a11e790f6559f43dafc1ee7e2d51e9b8a8618c355cb5372c6a28a2b0e3b611413c62b495c9131874516a5767e1427530e8b1d8c82aea623cab5cb5d45272a2c74156c36b843a6c23a6ba999c2ae1e8ea8c4ca3d73159e8639af2d2bb3f091a3861a763b450d796847b5e2a51c8aa8491a2dec23b5fa291d9f8a327c2168b1d13d454f64fd1ed7bdaac18e161c7a3e8b13a3d2e4b23)
(br 146
(br 80
(packet 8 8 13 0x3f5364ce0e094a45273314b133d93e2445dc2484847a6e569367dac8991361836a6c89aad4b5f0a2ca4cb9592932e97171458b9459389b52c252a94dc1c4dd4b3589b9854b16194aa537099990908aa6c8a96d1e9f11e22a8f4f98c5a9154a45ad14455ae1e49b9854b612c847c549f8bba2c75360a2a6e6e670a2d866e8f84a4e561c4571869d186a317e548ae5754b30d3a7b01b9ed0e0e4b621c549220866da59759e8f89d1c23d3e30c6b88f1de267ba589d146479d4d70b547a7c548a90eec7338c727546c31524793a1398ec1c11f39a5c4f1e7b4d87f086872728e9134760e7b23c89a8d5723)
(br 72
(packet 8 7 12 0x23c998afa2e6fa5a6c479059c886b5ca38aba5c9e5a1cc234e675a29f42972796889cac45e274b2d32313a44c44d1e9d83d1e72233474acafc8c48ca34e96422e593c8bb4ac99d2e3329a2a542153626e4651e4e2ac94c1c4a68a51dfa7b0631be8e566468f89a24ab99608d2c9af4714933d2651482ce68e8511e38aa5362b28f0fd6b847a2613479594727e4ce12156512ee8b5f8991311e8515947aa46b9498ea8b8b28a6b8516b34747cac4b4c5ce69257cafc1e8aab91dc45164e5e4cb8b929515179594552c4dd9cd79188927ea5c3431eca1c451c5e533914bab8713a8559174283ed1d1e594491794d162741)
(packet 7 8 10 0xb328a51493194dc4cc322a185faa5099b5e3a232a58aa644650d13e86847d7633132731d4d824f4737a3daea90a2d1e4e5e4cb8b90723cd7958ab0a94dd9cd79188aca4c716686842a6d8e4e4bc93986966fd55846d1429747ac94b2969fb3c8d1e8918e27d4635c6bd1d1e28c35d8e7d9caa62741)))
(br 126
(packet 8 8 13 0x86c5c4fb5c8291e252c36b8329fc47a2a9d09d8c8924acc2858eae41c63225623d2b91842a7c52d4daf19113559138bc3513410a28a2cae530525645f032d22e45d2e4b50a23a4d13394e060b495c82d6a62cab999d246195999cb49994b29f33b2ca49492dac894c16922e49514712b793591d59c5c9989535b0e8b811291ae89b6835e0a4db288f09535b0e8b418c84983aa16a733051ccea72d14f99ca4514cba58af919b5d1666139abd2c8ccce831786a44505868b844d1eb511343c5c2968733946c3096b0e8a45463ad4a5a5ac38c9768e22e96a1c559fc45e5a30c87c26530d11d5a84fa448997e7b61c654a30c47443c5cc2cb2328ea72117a4d74c29b038b2c9b99ec24dca399e5a42419e3b15a4826e931d5a909292b922a454bb20835d1ebb1ed1d332b4992b23b6115663a3a52d072bb1da2c6646a1)
(packet 8 9 12 0x48e8b1d063b0e47151132469b78847ccc828ab1ae12f148cf4b58910eea107d37d6c24549b5a6e670d0f18e8095509fe3a5ad862a43c82c66660a79be3a1434f8a878a149ed84d784cad5627b471233908cc7526584b09bc1433984849d863a574d857e1b3943ccca091525c173618aa1d432b8bb2c8c9390f13ed16461e24ac99c6461c8d23455c8adce45dc664e4ac95c3ca38285362a5874799c642735b4a586156b3b0e7a30c18775a2a6d2b5cc8e5a4e44b53d4a9232ac91acd7207512ac3a293319c0a449c849c2413309132b549d265613a274f65592d4e536c391a863a49c51843a4443a84f643d3667cce1b07))))
(br 103
(br 136
(br 158
(packet 6 6 10 0x84ad63d492c2428e5a2ab2d4dbfe9623b7b08f968e61e567457dcdca392d4249284b0a361a7e8f45a5c5c51e4b1321211f0911f150a6a99b8f52ab2d13b155c8aa964aa975e32b)
(packet 8 7 13 0x59d3f060d7e126bf7fcc6af1b1e284878b0d0711bbba1e5a7acac25b2b2131b21242636a3ac8aacb41335596cac516131b5f861a8a5acb4f51e64c54526355969eb4da5cdc4c8f14b5722ed77297192331d2270d5a96b296c3a2889dac438ce1ad46b5137a6c25eb272c696a4e4b4bf7d89f92593a3c96a4e475e2bf959171122256a4dc28e2f190fb44cc68a1e22d5fea122e28dfe75aacb408f11e995ad345cd3147d164ef5028587615ce8a122894c493c642752224449d0e8939d165a12b3fcdc44d161325a58a298f2528a5145868b194784796b5cd434511e18761a2c664b271552d662fd89d1c109a5c6c8d87ad169727a4814345a5c9e4a23a5cc6c143093f8b94968a24b4711ba2d557e49deb4b9b87aad4479ea2e45c88750c249bbd4ff4b0872d5425851d28ef33fafe5715))
(br 80
(br 81
(packet 8 7 12 0x19c93c4c30879c351361887848c30cf274984e6b2c342493c4cd75b109ad88ad1e26293391e2b28691d4f19c8c7a392c4e62618e45de35523c27d1e0e5d0b60c220c9ec709f070ea184753fce6eaff99a6c4960e8989cb1e2a272f18b913063c4cf59cc548b83d51ef393c9446517969271394e9394dcce4a4e48ba4f258ad64ba45c84c1c8cc541d61220d3a31c47a444a98e47b0cd627447c25172525ce2b134dc968e13c18e5a6b1ea3d441c5537397fd2c8e89ca6cea16c9b8929f58e75b291921c0613eb1e729b8a93944c5fa444b8f69b092c250e28b094d825a6de645c4d939b2c9523592e9271450cf2593a4484a1d264cd251539282d9d537390fa55c84d960e2126b08ad4c36675f85b4dc75ff1b)
(br 121
(packet 6 6 9 0x1192327a80cf6161a3e8f15049d364e2ec8f43672106b5049e334747a465a05f5abd49d2e62a95054a6e6e8681ecfe4965737848c328eb98a884d94672cb372125485d4ba6e36bf)
(br 131
(packet 8 7 11 0x870dc49ad44965624a919c9e2c315261a6c12299b0d2a30c245eb0989aec2a4fa1526b25644d76c393892cacbb1178e89d126596b29192c6e7226359789c43d64a8e91323b1b9c89c8bb948bb25313a6bd41fc895a83fcacdb25849e2256bf0f124b09259ff4b96a648d89b2ee6617709122b9296f1a38f1296bb28a494f5998f123609d4dcce4b39a9d6429733968a5854a3e124592d1cba122bf0f24eccd267b)
(packet 8 7 12 0x1fc499b42af2b8498e266fb7f99c109a3ccdf651ca285ba9c9e561230924f1502e9d41ea5d5a99e2a1f6b51ea9184d1e9607ac550e6712b21a748ca452a122a924e49e67593fc4db028489c974438c77ac553a0ba6d0b6875a8638f40bb19aec9d2209b2e96c4daec0f64594a45534789a3c8a94d8988ace448c944d90e2ec96ccd6510f151bbec16c4ea2a6343ad6b216a874988cc54bbc4dfe0bb34c2444cfb1507f8a8b926e3a93094afe3a1ac9b5dbfd331b))))
(br 120
(packet 8 6 11 0x98a1b338ba6c8a89b998ff0b9b5919435469b09b15551bfe325cd2e2efd24e1ff2d8b8a5ae4bb0aca53558c9390ca3fceb550e286a54a296b1c663058ba6e6604ecc52a2e45c9373151e0b1795c1c3ec54848cb5ff551ff158c89b22a28d375904da8d52bf868456575926e0eb1db28aacdd2b8aafd724b428eb27ea448bc9c9693345656b92622ce5a5da72ff2a609d5fcc5fe0c2911f653dfab9acc752b1b)
(br 152
(br 126
(packet 7 7 10 0xb512ea5ccc5a981928a30914eaec0c2a348849a55769b99c1caf9fe5ac83bfe6625423c7b4ea44b90bb46a3203d47e169689a38acd2c2e6b333272415125cd1e931329e5aeaa516122ec4e912915a90720f131721371d12abb4e8953cd1359998bac76531b)
(packet 8 9 11 0x89c94a38b54ae0e20b1979d148683da744787b4ea44adace0b391ea1333d10589a6cfa0a6d2e4ef583927798614a494861594faa914b5168eb293752c4168f277aa44a39f651e9616a99598bf0c7a3c4c3090a1950554ccd368992c2413347bec12747a268f4b92899c649ba4f09435e62ec5489d02fa453a955dccc24b599993308f0f69d4dc968f4b2662c717a2cae0f2d26e2ec2a536f3b58852ec5fbce122b35f9c87708d48a6c57e26890ab91495a29135dca419479afd521ff5f849539cd964a495552d499ab29bce63a434435365544884ea45369520e87acccc4d8ff5557e27353acd965b1b))
(br 72
(packet 8 7 13 0x7e821537070a4bfeab1b96ae45160e414a3c4e72f51ea5151b022d1e2f2d1323fd6b371554a8bb1055c92a6f47ccdfb192ae2cc8fa389b236bf12da394b25b47b2c6424f473ad14fa2329b2324121c549473dafd123ec73047a75466f1e61ed3a08abb3ec6f47d1c25b47aa8fb4a68a44caac6e72ff4ac9489893c25ea13d938a4c16131d2ba96c65e60aca567a53deb3912b8ed1449c4e51b297ac242e63a52c998ccb60e2570720eff0a2d1e2651c5993e3cd2d47a557612d5da3e572728e53c47d1e2695859a6c5ad2bbcd14fa26c5fbcc415368f44c264a0ff2e60e4945da330747ccc254b905dd1e328f9987f8bb47ccc4e8bb47d1e4b137e8949552fcaaa563a4ccaabee5ab91fe4c9334a5fb1918e1bd461767da752a2fc3892a26cbfa9bfeca2549b0ff389454aafcaaabe2ce9f1394c963771)
(packet 7 7 10 0x79ae41e6b947b0c92847ae45c8bf61c668aa913a59ce4aa93392913113564d32512a235371d9c82fd729d12686a4aa9a2c6c4cc44ca32517631c47c9627194d91d1474f826e72ff51bd5325645fa4c5fc741526b47882c9cc749bcd7315086ccc13a8d28f0592ce5364e5fe20a853cc79a7572fd))))))
(br 138
(br 80
(br 81
(packet 7 7 10 0x26c8311abf1fe7a8f318e7561a3c92925968830b62734544c86754d9ea871175c813dfe8710ecb4d82ae6f2313391a1c438bdd2e6eff7a9fc7987d30eb227f270f3adccc439ff1b7a8971ff1b0f59fbcd7e93)
(br 95
(packet 7 7 9 0x1fc5a8ff2514795bf43ec5cc8e2244c264ff237e9ec265261ec4c8a7a662e938e8a515c8ba4d3f1b01ccf2870f29f7f88e89943ae4fe28e476a71708bcb5378ec6c255458b85c9fe8f2b49b2c8b8991eb419191b2127f18e351869d9691d21224e2f1b09749ae656f3)
(br 137
(packet 7 5 10 0x9998d2e63a648d89728e9985cc8d3261dbdfa7b0073254eb0e8e49492ce64657c9288d9cc8c4ce9609f44bec9b92d1c760d7af939236461f74531c9d0c0c9d861742e96d0eb5a3c96b2176ff11251c6b936ff5dc95528f)
(br 165
(packet 8 7 13 0x1197f99c11eff6588f998c37e9541ea8f39ad41ed2e1ec494f5b4b0d1e9d2aa3fc4bbcdea7f13213e9911161a3c6187f12e672228fa48765630d45023e8f256192719592d654a09993c6dfebb8c84cc6e418ae9f0fa971fe15d3e27d66670fe3f5ae7b0c3ac8c29d461916128f4487f08dbfcfe990ab3f89d1fc4eccd2ef30b5b08732569bb0e228f7a9e41356a26cfe2cf2349cf62747f1fefd18e1356a27c8bcacfe998d817c4268e419289a670672eaa430cf63f556790d7086754d9272232d61a751e3f46bb1c7fad49988bc243ebfcae7928e14f30ae6464247d0ae9b7f9fd9687)
(packet 8 8 13 0x24acb1963ccd739aec5a8ff478ff7e8a0c9de71905dccd1e48ca0c9c51e721275da3e833379bd493851e56d70930c349ad48327929254646ba8e07333a4e2f2b6587324ebb11e9d0499e51e23d3b3321a30d1f0f0ce1872747ad48bac223c6ba8f697a9fde624f1b0f32324643d559580f649d1df73306ba753723169939274ccc0d168f2b929530bb238da3c9589324a0ff7b99cae8e0b928e29666c730b5e462e4b528a1aa4a898bb2d0f59)))))
(br 120
(packet 7 7 11 0x32c24eff8dbec554fd52a647f9f44ce261fcbf2ee36658bb32d530d1fe2fcbb267198d93345d197e87fa4c95a3b3d4ca5448cff5187dafc91cf6221494f6127f2aa478aad3c9333bf41f7495562f1b15651d26cb959371376191b8bcac9b9375f8a3c1465afe569311732c32d2649d1f47958555ff139988dd566f6125642533b0851ef66b28f2388cf63ab9)
(br 136
(br 92
(packet 6 6 8 0x4dc849fa424ff2b2921f68f95d645566e55536247410a9aacddeaa321e476c25365611b09a492b2a6aabf0ff9691d0d69d1322ab458b9246b93aa991917186a90b5aa7793fc26573d)
(packet 8 7 12 0x2a44ad4a0bb29a95fe24e6ba941445f9cd3745549c413735b2c5aa3ec20da79388b323c87cf4478bf8da4c46c46e3a799ad7e9d1463989f438ff28c5aa1d361e66b26f1b5f9fd32f5236a08848675aa3e5616a2d637390cb23d6b2b26e59c91ace9279a5832e8f2324e5ee8f2b07f958c7196b51ea659fc5488f5ad168e4dc95bd44dd17a2843ad493a2f45a3accf34b24649c3ed8e7b32e8e32e5642491d15e6bf9288f10e95bd44fa2e2aca38ab56e6e8f95c249196127e6e0871acac47c8d56d70f3849611477a94784cde5611ed715635d1e2350e26f493cbd6462a717153968f51962ad1f099bcac4ddae1e5eb23c69fc558fb23c91b5eb22a68f1ae30c26d1f7743c8deb0f17117146d1df651c59e96f38b87922e15f4745cf2b391d167a89))
(br 160
(br 56
(packet 8 7 10 0x63c8c48ce63cd1ef506f266468dae4226854d86b9bd1e294999e6f54caec939ae3cca3a36a51e6f54c86bc5d0f1458bccd1b20a22f0d51820c142a632a393bcd72930c73087ac8c3cc9c27e462e345a3c4d1e45c8bb5ca38c791c4dfa0d6a943c1869248e32d7246f565893c8ca5a27391278baee3608bc3493a4afba2abc464526470dacb5c479360d699a4c9b30837c9cbf54ae4254c243486a7c35e4eab3cbd5e689)
(packet 8 7 14 0x15e2be128f24a31c465e6af499f4136c32965ac8c5868e93aec93a7a9347bd4a92468d8518a399bcc28ceaa949ae463831e8f13479250ab9182dc8d371311799b5dfa24f2329abb296898afa2f4b44e1b398d84e62f090559e646f52664ce2e03cac66f99d8646d76582ce93bec9383daff0325a2abc27b478782ed662e93b0c266793e82aec6792a6b2d711b2973386886cce7b0920ab915621a35d572308f55c9cf2f579a244a5232c8849ea734a84a9af2346d72252236799cd2a9921e0d7b0c5e668d8a4d3cf5136255eb3379ae5260ce48dea8d10d9990d0d7869ee26fd093c9444d0b0d4fc6c45e1248dea4cca58b999c5c31c2e6b333b0c8daecb24a24e9348c84d867a17f4924e2be673d5c91b213331616bc8c59496e348ba47792ed661a21a8d7abcd1261))
(br 76
(packet 7 8 12 0x11312589c8c3cd2a2ec9bb2cf38c86d13a17e67175531901fc5a6b3ed7e599e64aa50fe3ccf31d11a12779a76d21967f23a2252b49de70530ae44d8cb5d9e61fcbb17e9d1842751b392c8cb1338ca4c32cf27faa891cf48c89533ccc3c9b4256d23c9fd1ef5)
(packet 8 8 11 0x2729b22e6bb2c32cf206b28a6c49b2cdef5051bd5e62974765894bfc99b2c93bcdf71917e564a3232a52262ec937ddcc799aef54d89f2ec1754a9307ad168e175ae6f47c94898852a50e27418ef34e9243ce32a9518c20de8d2aa4ac4e8e7497e9fc4ced23ce7a5cc8ea934f152cb95865c14c2938b84151ef311779a4e9985f952f32d8852675551879c14c2937dae43cc4ece4529e6921acac92ad76590d234c21e420ad75c9234cd1b86bf45ca1a266956bbcc9e8f35c8b914791d1566255aecb8b85dbfc89a145ca7acb147a2879998b993bcdf62471326628e1bd1e8d89d641f653163a6a8f5d8c82bcf29546d14999fa44cbf54893bcc18442fd3ca964a89))))))
(br 93
(br 158
(br 120
(packet 4 5 4 0x10d256cb1564cdfe23d8707)
(br 72
(packet 8 6 12 0x2160e2670579a6c23d534c8f3998b393847a7c95aac93bce12f50a7c1d11a28ba26445d961e71741d372d358f513e8b8f565d14f27122241c45de683cc511a28619e70520a4149a799c9073ce4e21495c4488879bd4d7411e62576d7a907929e479c16123cc22ecb929e64ae226b039a4d0a41c83bccba30c799bcd69b96a243fe5a3fc3fd3f176582751ec307b52aac4788f5593331bfe0e49c96c5c11f059392796a836f212969758bc3420f338786b23c82bee4e07f23e5b4725b1798d15e695)
(packet 8 8 13 0x10f35dea9d12a1c53b2d09b61889a4f5d10f98a22554782aa3c3fd3e154ff2887f3fcc3314ac24889071e618731839c5113c91120b310c3a2a66136f31bd1187a76720ab1ff1130a942ce0a35c8b9e645e230d13383a22ff308254e27f2570f9ccc445d368389b88a765a12755dd485045e670d83896c35e6611ea41d0a1dc45e1af31fecb30cc47f855a8b2d42823ea72b296a3c94f31184a2410f528f547a26221c422f4535c446188bccd27074d90f27cff1361c49b4f8896bc5d96a9)))
(br 148
(packet 7 7 11 0x45c3fe36f522e256c384c9425b176586715e1fd370724e83b0c21a3fc1d27179989725ac31fa0fe122854b98e36ff1862155717a5a549387a86198a6e0e05d7e91e9b0997eb5e56267257d8244de8f5592b09595bf449a670761c146ba8e294508997abfe3645d270789dd8747014e36ab46bfe0f13)
(br 153
(packet 8 7 12 0x464938f332e2f0d20e86830dea8984c94478773d85651f25077838f11458cc9c4d8fd1123b509dd1f476194743557143078b84188f41d36571ae839314287d95c6bc751e3308f83b0dff1310d11f317a822e9d9888bc1cf348c344793241c86bcd22f510d838f5233530f583c36823cc2d4917aa3c9d98a253705077ac91923b0d5087725c358eec3af83b863122534b863091a2bee4ef34f8b524414d22750a13593e39142578d72da4c4787b3b827a3d861fa774f8711dd269d0774fbc68e226f113e499e3191077889f0ee934ecc44f84fb2c3f9c54a32c6587f83d9d270d8b884c1c8b90761c4dfe95)
(packet 8 8 13 0x2d5e72717345c4791759c468a12744a3e132510f65848c24cb12623d87079587924a91142284ea8f11e45cee9d7992d04fcb62f25b384b5862a72593c242bc7eb0e562d72593c6461907042e05223f5e319968af27c2bde6c313e9d92c5e96950f344879882899891724ef34889124e2cc84bd66227d224d24e49e32099499cc87a6c54a12599457a9066227d22894792726cd71363f5ae610f393879c9cb23cc9c9fa23cfd92cc51222f31262fd117a59e6a9c952a914e91778c143c62235c3fe4a451fe1dd2b577e83bb0e0e0ae9f21e4adea4ac5acc5fa212a11455a8777e96f5764e3b92b0d1e2133109d7ec940dd6628a9147c9c579e21129d2848889598a4e5147b0cf713))))
(br 148
(br 73
(packet 8 7 12 0x4251728f0f27b25042c5d9656d6b2731718b4d85c9fd97478385560f5b3ec13183d1d0ecb050c36724e6d68b87dc968f675190726c9384dc3e0f6b24e7d898bf4378a9b5c1d363f47a8a998a6c19e0e8765d1e0b331e222efd4247ea5cf16590f08f4c60e3c51765c267a3f44dc1c838cba7823daf091071db0eae1974f43d4c78848d5c3391e51662853c5fb4782cac92892c1eaa15e950ee2135343a862e5249cd549ccfc32e0e28acb8ed5dfe4954f109496aea7c7447531292aad170e2931d4ac8ecc49691d78d56aea7c5d7f1b)
(packet 8 8 12 0x8992891ae491afe0afd24a45d470ab1af2354bd6721aeb92668bc75fa49495899b0e1f4529623cd7b78c31074b5fbf6627112a18cab106c38383d4d792987233d92509596b0d1e28b234747ea4b47075438870ff478f5439d5873911d494f24754596892a1c1fe754787ac8d0ec39c8f47a90f5f8ab20cee51c7fcb50e6151a8447586476361ce4a47527232296931b96824aff51c34f525a4951e89082c34f51ea969c54692dc4839ea0ff5190e639864aa19c84391e11f2b0b7235cb0c918c35fc951721a43495c091a4c451bfc28dff49508d724b4924b3182985fa9123a245fab291d509313ec98c5d2af1))
(br 80
(packet 8 8 12 0x4ba5483986499c43d5e621d3651c10d3707619ec3fe4a798911f68da1c9b5a94729649cf1139838b5d1e27572e9267b03493d0e9b24a297252b291ce4a5d764e41de21d493279ad868f06193627839173f81ea2706e7524d863d1865f11b4993d8e24e61296ff0c2494f5919ec21a615c93911713827566726148a4cee04f4d830a6dfa20c8cbec30a6e4b471364b47ad76364c5fb0f0ee3d9231ff1321b174dce50ea3)
(br 120
(packet 6 7 9 0x23b6510548c348e8accb60e10d83a44899138dc76ca159989642b3312e87b0fe4685d37a6d230782ae43f44f47b3b8531dd3e22e83964dea34891d12b4dc1c2cbf57295)
(packet 8 8 12 0x89c9447573450f36bce4a29178eab289c6c4951a46572fd01b96d3e10a5b106990f324a8f9caa5ae10679aa5361e705095479ae2547ec15e7811e63ce0aa95c8fd0b951cb40f4be0d74b6b9e417cd77985b42933390f3828359bd1e44dae1bcd725a79a0d36a938816d3efd0f2f31e620a719688744a6c1fa9696d3e95048d0f752c83ba8c0c6853b90710a9b20e8dcad0e5935e5ab930cc411f470a324e8ef37d87dbcc928fb798144df319ca54f612b9891920b31799531f76f2575992d14262f32b325a2845e32baa54ba848e8ea398c1c26e95ac8d798c965b4b24a23c4aee28dc947f94fb8c3423c1dcde7b4f889c6d47314ace47a25ab9172990de1652a21b2d5ca8c12a82bce7a25af3292fd1054d92b398682e87151a6c21e5a9592dc44d851a545c9594abf60a5a8f306f51a6c7eae416ce21dd469596cc4c291))))))))))
(br 120
(br 136
(br 80
(br 138
(packet 8 6 12 0xfb0f72fe6f1d17eac94b26cac4268a42484d2c84d665603fbfe9a99169a6c75450f7a98a32967fa694ba2c266ead12b2ce1f69737b581732d4a696ff24e94d162e1469b08fa389fd660f2b61d5426aaad2dfe26a646ab4ba284f89f4a57eff7d87915a51d6491a5628e4f5b15a13ead918b123e56ab26e4d53715b27a58ad91d158611741d76a3cd42c34ba2a8f370c327d625f861abf4b4785890eab65cae134925627eb62972bae92928f374ae1228a1ae973702ae8f59a5cad86f5)
(br 148
(packet 7 6 10 0x52c0a5c4c6587450f7a3845df747a291717e14a7319f37a58bb89b0eab2d22e14b4b28aa5a32fb7f8bb3ec4dd4b4b14baac9c22f478cd158684cd44999e2ac8fb3e1233c6795b2313a5dd475dc4c2af39898cf19c2ec3cb3eb28fa5cad86f5)
(packet 8 8 13 0x1272129f11ec31273dbd48e8c39589acacba236939ed3ebf24e426364263a0677ac8d86a3186265375163a46c83a3630e4e7b0972e89b4f84f9f44d9fcaa999aac42132b09f7f987199a80c27d7a9ec4f9872b898f52132d49c8492b7a92b3ec939ecea9f1464e9695244b51e51a766a2972308fa5cadeac312b5fc759e5149b8558c8c3aac74465f628e12232fb2570943867126264b25243c9f451a64ce650fb1b8fa755c9174ac28e9695974a483dd2e333961cd5634721a28b537a88ba7484a3acf5194745c8ba76261fb172267e89b9ba134522e3fdf73558c7c3a85c937849d65a23b3725b0909bcb6123ee321471786e8428e4e618918ada6e7b32b0e3ab1a2945113ae91f8491d1464ec8d87397a84dd87190c38c90943461d264e8bd2c849378ebee6af7)))
(br 58
(br 125
(packet 7 7 10 0x11b45ccf25a54c5296348cd5fe51ca3cb63a28f130cfa39534dc5c7b93d38c7e8b1917e2fce626c8abf48ac2438d141e62a0f6a33e94b474f9292531544e2e28b371772d0b19baaa28b099ec55fead0f624c58cd63e22ea57b89bd149ac5c638b0cd451cdd96ff8a85fa4c9b1368f11f6391fa389328a9b9b9ed9eb9)
(packet 8 8 11 0x3d45d9ee0f5afaae92435495896448c2ac749bd161aa92562448a952879191503f86522b10ee51e0ef755ae42c68e95a1a47cb125a7d09cc7e270d4d894c1c525ff150ab27cf2a515655c1f562ab28ebb89829aac8aa1a48e3e294fa9ba5d155a14b55ac426ca386c7c9c90d2731396bdc2acfe20f4ba28a4c8d47155cc5c3c82ed532da291f14b3de6e792c646e6e0fab195d2495ace27cbc8659fe79b0cde3f3d8a8f71ef2d147a5a56297374aca7150b16793751ca5cae2b4912d8382ae3f4746c21d572b8a87b23a8fa6d9f3d5c83de2b1f1159587bc563e7d236456562b63e1227d07956c7d3f531263dc1fd1e4fc4d5b4713695b3deb09))
(br 47
(packet 8 7 14 0x4ad151134bc7ca293d81893c54599eb1f55d4c27cb97b886d151558c8c23f198e89587bae66f1d6793f27aa5c7c47e6a4de3ab97fbec4e955949ee23eb34f852dff355884dce4a589cc4d371f8684dac4a29394d42ae47458fa452b5c893123246ab58c7c2e63e49815d36ff3fc5444d36f756c5c2769622efb4f96b4de3a4a6564fd2927ef723c14abb9493f06797655548f742d167a7113e0bb3f9625916ba2aa67a1ecb5cfc8ecddef0d106274b255448e7b0d54bd5364fc1e6570523a9587f91ac449858a6c9325647aa87a9e51f290fa24d5245c3fc8f271512311394a46f54d8519ecbb3e854cb43dad73786bdd5a4dc23e972b1266707f9587f0ce879188ec8c9b89323eaf2b67cf45883f94b86a6d5a28b37137238ebdc918b089bbc8857dcde3a4dd071774de968f95c5572c3)
(br 36
(packet 8 8 13 0x7bafc9a8cf11b4fcd51d7dcf428e5dd15f6514aacb58632ca48ea464dccf7d92717644d371f8b84fe3a1ed3f11db5cdd36f761c340979ec6dfe67893bdc792468fce44898491cf448cf315021cd621d36f791a668217620483a441e657153eaac4c946cf84845491bde3a2a6562a5769b61bd48294a474126997ace5ee2574913282ce59e23a82bdc67893a0a6423eab7b91d67c267a18e930874d91a619fc56d261869b3f99c4987ba6c5fa4cae3fcc33f87f0993fa6c959f69333c762a04b9b44152e369dc899fd322344566efb2c21eeaa1373fd862a998e96445d663fc95c5d2e45c95b0d2641c84c7d1a4e42ea73354542e91f9cd55326722e33c65cde6a4246b07b2d954518f7619414f4aace532598287b0ec8696c5999e6b42a4562b9)
(br 179
(packet 8 7 13 0x1234db0c9333c7f83eac62e618cf7d91f1f6cf86a0c499620a36791c6799d862c5660c37bc1ca586891cf433d874513a18c7f58cd57224d4112632cfe8d7aa44528fb67896bec2ae2e28b354b5f6b38c92708a9fe83237aa7c26eff84827dff558ba4620ec31668aa7c4553e4a5867f7b861ca4518a352bed2641c3f87d59c14848795c893d54fb1558ab4618cf2ce96425961ee48e7aa91e448d9e14ab34e84d994369467d58c644e63e21c8f32e46f54f90909f253458bd55230339e53e19d8607d61a6c8baacfef706702be2a679ba8df6930b34f8919fe261559b9671f7f8559fc9325d7224c7f61897132133553686d3e840c14ca7f4dac55a33)
(packet 8 7 11 0x13d24627b232471f58ae45c8b967825c7ea64d63eae5624d4498c70c349aa536f50da48e3e4d48fcf62a4d4abcf4c726ab167ae4b32b27a33c7fac4fa44c49cfab186849cf4f70932c98633c7f3e9e4a092b0594ea8c7f9ea65ea9f27a3e8b19a88bc4e1a07d599e4959fa3fa65eabb2724adea2125c909246c382bdc12f0912b83b0e0abb9e92327a425ea8d27e0da8f2569383b0e521f483b0d4512b28a59c7e124a52361c1562ad))))))
(br 139
(br 131
(br 138
(packet 7 6 10 0x4c453613372624b45dcc6b34f101203499a95518d5daaa7f282aaa8e5b4b23625c7f5d8a6c04acd54a6aab2d4d9310b7d5542c3097aae3cba0b1acf414dab44b8b14d986bb86ccc15b5984955a2947989531262847d3fac62549943c2456b0c8e2b45f54333050b0eab45203094c4bb2b)
(packet 8 8 14 0x54d46ff4ac619724642133550cacd64e451673050b6ce6973555ac42332da584b4eaad044cef5761a8656bb0a9986939581fce30520a509844340dcaec35f8618dd46754d90d256b921a4a8c3186a3509ac82848c16624151a1070529a86afc51a1d869b4e87ecac4261a21d2a4346189943cd5426b28a18759286aa556324e4b79397fd566a0ada2ce60a58c51b0c9a95b0986a6d624144d563194344e93543562951861fd362829b075ac926c3aa8aaace750ff053e8b120ac386ab4898566de9b5158621b4d1864ecd562a15dccc2cf458c85dab489c6428e260eebb4cd875596899a6c998bb23662950162ffaac6d46237311fe4cd87554ca866b2902737b3aa6d864ccbecc4558bea6e622632b4cd760c34dcceab398284c49dabcac2de87c58b5ace87848aad5cbb7fccc5553927242d25fe2eca32734984d2e6b01))
(br 141
(packet 8 7 12 0x95c24508507071d86850cdc52c34216933584a6c5be6a47662ff12d7d8fd1faada48257574ca845d54f7fc7663291310bb9ca549ca4f5586931131a7a825044a52f4fac941baa54498995f87d519374a95909b51ca4cf3ad563b01176155a0e0662212bf0bfa7d05318085fda45669f0d059d366e9ad84809fa2eabf4a43fd655b491762a6bf09984d06037d248ac953011377d88ecceaa26ea386a6cac90151a548694b17f1d506aa55484cdcaad04acc7546b91559b893a134ba68fb9485cac2fb13784c3493d56822c2fb12da0c343ee5b55ac8b10a9d35ff552664268207f51cb6b30da4ab4ea3fc554cf1d0555632b3f8952a6096cfa79fd7e990ac9a5362634f8ea8c4f9564a499a524de9b0905fda66f1d3fab54315)
(br 126
(br 81
(packet 8 7 12 0xa294543467a1a8da4ccc2c71f28b37918b14045667258d0558a032321a8fc548ea1acf99dec28a56c7c2731fb09398c9ae46ab115568772267f508b914e3e27222ac380a1c406468accd1f0accce2a47c5cace7204d6b31586b0e027f2aa1fd86cf4d86f23e172b137c4c3b858c64b937894c659eff19e4e5158694f8090d123015f8809fd7245542c335d2c284619d62a02034fb1cd62ac335819d5e9f8f88ab0ca2cdd26fb)
(packet 8 7 12 0x13521b3328a52e932914b94acc2ec9b8c826e97355cb3c578b34385cc16564dd4b20b495693726b4b26e51657812b242a0b494dc5447e562325c9ac3aa6d3a434ad0d63aa54398953fa85762274b5988ca1a9b0bb2529b8c84893580a6d8613580a6d734b67d5ca385262b6328f2d7d8a3a3eab919012029510145492b93eca3c7e5625c7f95abb226476c644ece9b9991f4cc30c9f5d9674b2522e69a1731d2931f52caeae145a794f9a91d5166efb2024066a466534b12952955292292b9aac162b2b1fe5c9494d8b9172175371535858c4e1b33b594cb795359e66292ff5d96308cb3d2b2d7d96922b05958a6aec94966147a2c669a2e4b367d2c9492952850ac69b2bab84a9ac2562afb0b19c9012571533e9eb9050a0c9ca6e5220b4999bfc53cea829152662862b2b58c76d667))
(packet 7 7 11 0x588b144cfb051333de0a29a6f4d8ff145829257621a9990595bdc3dc47cde915587f11a6f4dac43fe665169abb29a5c8283fa6c4baadee12eab12e4747bc14fe9b588899bd76b3105aa93189929416464a44b99e41458a5c9aa0acfa4cced6029ab5ee9720b23559294d4a4c149ac04809014391326cd6b326a2d6b39bc37c243fb0c8083f9d612374db3e96a3))))
(br 127
(br 141
(br 58
(packet 7 6 13 0x13d2932d080a8d2e27a405474d83ce4556529c91f294508fabfa487d19e19f6133ae40a14bd353f4929ea48b2d36ab29ab89ec8c5562b65202a78a1a48a780ae334da84c365aaca4b2a7b3983ccc8e84569b4b29a0b167ce543499aa7b0914f4fc84955948b8acb4da4850a1ec33312251ddd2e4fc9ad6c8fa8e4efb)
(br 80
(packet 7 6 12 0x4e52d12f1dbac045265a98c549485dca4a5c54a5a9b0198880bd67226253495969314e5eb0125a98c5489887a5ca69e991298a8a5c653120e9cd266b0914f11398c54a9cd4a6a7e28e6b774b89ad253f2034b93bec8e9294d69215b6527c4fd244d51d67833a6c3ba4c264d26b4be457e18c0c25718d2f5729ea492daa8bba6c1e2733)
(packet 8 7 11 0x1392b48c8bb8a9f4266bb8a95b0913a20f3d5d8bb56931131a594d9ea3c4cd3da69f45f8659acfaf580aa44a42a4853ecf62a13e85232959aac4aa8ab8bb4fcd45dc54fa1224cca44a54f4c89ea45f7194a89e8b3a793d99aedea4f446ca411af594a7abb2c55a3ec53eea991324f666f514d998b154c1363ea66a74d9ec56024a47ace47a93f54d673d2725ee52252f55d8bb5996927b392731d3ed3c4666a2b659cd44d54f59da67b09048cd4a9ad33d4b84fc9acf6b69393bef2649)))
(br 101
(packet 7 7 12 0x4251d07dcb567290994a56213e2b496c1d4299424fe2b53d0569b527617dc5411541ac4ae20c8aa3c48a1cd60775593580d2e1240423c87518a33593d5888756d27151662fc938ad35f7270abacc8ad2e1227a930a38e89f9bc5449d62b37dc7c21c4563a4a6027f23a4b602839f69f23)
(br 131
(packet 8 8 14 0x42c0480a4ca7a121629799a540b180a652e44d1ea111504323cd30122a0ee698098ccf5189bc255e22a1a602595231359bc259ea350858c24202872ca838accd7f4b1358084266b0126a4cb3e6e53c14f3fa853211f0184cde2a54cb2dac4f6e2a6a520fa4a6aab150ab4b085557ec3a6898d550553ea7019993127252c4c95b338ad344e5622726b6193918651d5667298990113d8099ea28589dc2c6df5b16223e026b059ecb53cdb3e72c307513d3aa74948a17eac67253c4cd4cb7d2c4b905a9a9e6f08f82b0e033391a6c569238092358a121479489d489ac1bc8fad90135c8d86ab2628c8c3414b12529515a15b09a594d9e9d4b0aaaa483598341d1e96a199803fa6edf4d19ccc28f290f22746f3915b9fa673d47b0e26bb)
(packet 8 8 12 0x11f2ef0524cada8a25d66b112380891a3e5358aac47c0f33d8eccc99957134baec8ca4647c9a86199dea1a52b196784bc4c94863d2e03235591f25261c4c89a3a4b863c759f33031e276f33d8647498c1667234da8c3385897719b58aa99e9b2ec5dacc4a6ae6b26e1373794dac92136a312a5562ab12ec5d85d94719948678adad42067a8d8f23262262c78ac4d8620a89aec29b2d89d5c47494c544766e9b5685fd34536273928e8eca5ea75226297150ef13a392914b12e9b338a6a8f4b51c541deae51d471330858afc4b96313263154ca8666fd))))
(br 130
(br 47
(packet 8 7 11 0x23e4ad279c92b8391fb391f49d3f53080aaccf9c8cf07f2ad5a67a032383847e62406724560f53a09f49caae3f42c5070767826e6293ce6461624aea691c1c678a32c52791ce4fa24ecb11522abb83b3c15b3db189721e0213a9f1370710e4f858a7c86cb9cc8ecf3322609eac4f75cd7e4644c5193623cfe113519f5632356846ac49583fb1e2a09b67cc646b97e85ca0315163478b99f9012e6fb2b2665889b23d77130ab808cf958b116267cac19d0e4e5339891f014d89b08d51936b156c8e0ec3)
(br 36
(packet 8 8 12 0x1271475cc4ca4880ae6f224f3d99c8c55927226ab598f707ad9d373391ab415a6f4548a92b84c9c25d72166ad84c7c4ac4bc7e1224e4e9fa984ad7315a39154049e8873d6033991b2c4745297612348ce5631312691a2a48d1ec35692312318f2b8ab0c9191fab8b123ecfb3ccd72fd1292973d404898cf93901919f69e24e89aae822e50d047cf5722c55a1ea6b2c603230cb23c7aa6c49d6287918379769b67d9e6614f80c55671732b15a23cad5dc4c10e9b9989cae43b83ed2536ad7b823d229b6787d2b44cd0e3ea6c8f80c8d8707)
(packet 8 8 11 0x47c35c8c2632747ea709127a9d5c4ad7286a260f749e7a24f3d2ca9b98ccc4d95ac391ce444eae263234c831e2b2b246ad61bf467901919014c895d4c588b1569311ac93ac603239985d9154ddac0f28f5dc4c1e5761b44cc04b98acac19e8f958cf2b44386b4ccdb014dc8d87071275987ba6e460b958ab489a465051e970cf8f85cb3e46677e84cea615aab5c89784c7c3d53f272027e84b93613af54fce667236584b55a49c4a4ff13a0aac0bb8aa6e66cf20219697058ab4de9b99c8c2c4bb89856aac2c55a9b91b0e0e44c3dc8f4dc8c2653e265765c899c4d1f13958c8d5afd0871361267d93a7ea62034f04da7e733391b2c19ec79385db3e6608f5db0e264cc6183fa6d62ad0afa5899a1d970191c1c6767)))
(br 103
(br 142
(packet 7 6 10 0xa126c26d43090750b14ca6e46058d5e3f19999350b99aac4a3cccaccddf6fd15b9390115b9acf66e27b0da78406b22de9b9ecddf64cc8514658a6c3ec7daa49bc25370107ecddf63f4f243672952125f9362133d47ae4ea1013e9154d456cfa9384a8c98a06584b18492312a4fe2b5980a65431b)
(packet 8 8 13 0x20247deb090f530c61a66fb8c901296fb8fbf49eaaa1eb090a3a6542c314228aa184bde563dc7a87ad541c499aac65376709313948d6cf63d45362ab15d85da64418bbb5c5536a199c1c8082ed014ca6eee41c48bec9589983c55422464e2562ef2b9aa86131b0a5bd586464c314623d874b12e274276334b4783d4eb3904ca1d870151a6dfa2cab301b99c7a89d46c30913393d47cac29731808989624b2620fb450de508eb6506f48a35eb3999835cb49493d96caca7c0414345488fd1fa51d14ea1fab9428fd1faa37ace5869b839374cc868a149c8694228536b980d3e3723))
(packet 7 8 9 0xa12d70d28f134c45c9421d4a1a3c8c3de1a8187bd1e263dd139f93d13616f51d6c244f6a189bde46ad1012c65689895a46b12569fc4d8e48c2c6731320244ca58c92b1463ca3c4ae2afb569d48185fcac8087758c8eea2735d0f6bf89a868efd))))))
(br 136
(br 132
(br 103
(packet 7 7 10 0x24f130a2ca54228f3d24e28aa1a3ca5222fa913ed2c094a447b27a5893ae4938a1566972989ddc2de93c4d2b4789ecae6e9f0a3a6e50d663e0bb948478a1acca67226436a842d5425da3e8f4b898794dc3cae42af2933a8656c3)
(packet 8 9 14 0x89946af09ea44ea972528fa3c25e3e5d9ee9f14b8f91f95d044788f488f70d72b83d48a3d121ec2a67a1dc24e8f3c95d131f23ef710e2ed1e3dca30aa8750c54fa08f9ec7c4de7b1523e4e6b247e7b1b4fd4c226261773d23e89143154787f3dc07a89488a93ea3ea60fe7d22a43d525a8fa8f46857c7c4886d8a9f4a28a6a3e5228a898f8fb133d93d24b054996b0504ea7badaac4f50547a6f2b4fd1c20b27a39312be46e7b2b16a51c9e2af321e044a3d77470a128ebba5ca6262735b2b7471152b8ad0893b8fe7b05da24b9c56b28fa3d2e3e0992628f44c7c8794ba392983aec9e807f92d1eb28fa5c5656c3))
(br 90
(br 76
(br 138
(packet 7 7 10 0x17452dfe256c34099c8e89d2561854337619ac208c3439cc468cf4f9c42255e4f89b27e6b1369f438c324c9b1124dabc4da7c26d8630cce2753e8713d6c33c9f59852d866b20d7e09f369c4832253633cf70c33dd129b47865a376104499cd646ce29b10630ccf4b4394c4386b15e2050e715f88f0ae19d1e5d1867b85743a248d9fe23cff0d9c5361ee3c9b43c95938915427f)
(packet 8 7 12 0x2fe3acf46c93847a6c47d2e46f723e52e461773f4e8a0c0452ca5a86335309fbe89fc664a9d3fe4e32c3f848d1f3d95d4e1e14ba9cc452e624c51d9fc049188fd66a73d8dd7489859e0305799138f8771668710e59dac0d7acd7602a18d8a9a373d14648c874dc2250f1b4dc04599471f87ce426f1f9c87ba25363cc4eb0c23e6744a6e96059c050f4b3994b12b0cf23a99559b9311e7498dc0456d3791bdc1ff4b9886b26e9bac89b9ac225fe9b9cc7cc23dd76fd))
(br 84
(packet 8 9 12 0xa34f40f2572351e890ff93846a3c46a1f47449530ff6bc6e7abb2aa08744c1523ae8518b451bcc52e636b27e98c9454e62126a321cda415135d063d4e0b39938a30935190f5d15604db5ea73d43a26370124e26c27d368f2ae461268f24647c4fc8d1f3daebdc5f879a0c7988955a6c5580cf019ea6ed68727ce217e8d17e9b0c744aac93658409ac935188724cab0f220cbe2ac573e92b3cc438f3b5dddae8d07b95c922287b95cfa1b5431d0da3c8f75da7d1f15)
(packet 8 8 11 0x8dd545d6373d24693c14358a09747d5988f67c6498824a3e5626ed79186b9263624cab2473911a28eaba0c9e0a30c6592747aac1fd363384daad1f237b891a6c35d36711315044acbace47b4b55861246d74db2c91818a6cce274e6123a5d0452493152a615d235d0339c6b248c95d4eea59ebb391ea3d0e8911e20424e027723acf51846d23aac0446c35caf2bac95b20f552b26799e9715438479cc81083679c45998611e49da5398e9241f4679c491b4846d0f4b9c8cf2aa6d24e7ec7493018c838aec9cb3c5d89599d8f790bb7f85198c39a4e3a23e8311ebb61a744763646d2b219417985dd14a09fe9611e1f4fe1fd0f4b9c8d711b43a8c46e3e3f8bb6ba3eb3153c87f87b8f682fd1261e50e2b8933ce820579583595e971561a3d12a1)))
(br 97
(br 138
(packet 8 7 12 0x2fc5fcc463850c94b5cc60f3f1af1f17e23ca3988f731c284b7cdcf28f2a62053963a8e3f4b2b62b73d0bf4d89b0a135a3e97473390f1395555b9ecdc1ac50a6cce21f55132a13d90f06b26f17590fd80d2d1f47438a123c54cf5ae27e7f56ca587f4d99c2847f5593626efe7b0d65ec43a3f3f4d8266037d26e4050ea1ada8def231421fd36142c718f3f07b0f47827572275420ff471f4f28fa592517d4c83ca3d727f0878382ad727947c3e7b2b)
(packet 8 8 12 0xf6bb09b247015c8c710e7b19e43a8d433923e31c5198f1f147239f844936770ad89b1c10e9b1426b91a8e72a91ee26d7215382a3e54e7b2b15395823e02874dc8e7247c10e7b4488747c9ca7ef74dc8c5da3e54d5d9ecad530f0a3809014789cb3c988779cc7dfe52d3a5352b0add9e7240459ccf4da5c8e524aca3a564acf32923e9493c52e3e4fe464065673132266021e6cf1ee1650e734ece57224614b8fca4c2f709198e6151c0489a6221e462024790e1b5365925221e6283a588fb1c3d87b41a1e729d0a589aed42fd))
(br 76
(br 138
(packet 8 8 11 0x474a688f1ee9fb49440e6972a8ff28cc2a12468d17d9187b21caaae61e2e5423cc27dee4b88790f309650f23a08f31fe970ae9f09d4fa1ed61129f1427b1555c9421b10e39835c8d734123628de76b13d6c43a3a12454a7c4ea6e4ddef6928887246af0f387c74f20878dbfc9ebcc9589b27f37254688f972f31364747e947013587bcdd1323a094c6789ed9e460289ee46b927a95d4e1e564a5cac54e97315087324695a7c2f7474395995887a594bc3d4e4a23ef30a32966728e9b9ed020f226dee7b4785190e495cc8e827f)
(packet 8 8 12 0x27ca37bc8c8f93f80923275ef251ee9e891cf6361cc43afd3b0f1ee09287d1cf611b3dc3eba253555d489975a0bdca98bb468cf3d880c9ece246f724632e4f01a09247b8bb9e89f043d74ff2380c3d2213f2311b7988d9ec8da7e4624ea70f12e555721ed6627c3dc9ece2bc871ee1f6b4ece4898f733e962564c44fd2637013dc8da57293087fca4f74b9762023cdf47b87b9cd72247018dc3c3089718602a1ae92b0ee296734395b7bc8c4d891dbc59eab3980cde82fd))
(packet 8 9 11 0x89a3e27dee89226227278f844d150d13eab7b95512ba9dd455a0b5d80ce45a4da22479843d2c6b8aef3559e5431527a4f523808518d755c8e3e4fc41576a5c7c54e7f019393f52c9fc8dee0aba58f73da244c6968f851c7e1ea9a28b7cf463984a08a0aae96283237bda45a4a08ab4fab4f25644da1c4e90f6b8fe7925651e4612b43c8ea72930a843ce96296bf1eed729652de652cf33ee251a08f19679a3a6f2310f2b4f94b2ec1964795cf223d4626d0eaba9aa62b25)))))
(br 128
(br 121
(br 95
(packet 7 7 9 0x9ba46b526e2b73709d9995b9bc6646fd2960399866ba5cde4b091258385cd345cd042a69aff998af2820f6a14ca5e471526e4dd6a26715be831e2aa93a88ad5418f1530d343b9252bcfc9287ec269a2d63b3750853d3254cdc48d523f6123f5094ca86631b)
(br 81
(packet 8 7 11 0x1dc9fa5c9b8994bc64ad8ee137334bc7c6394b9bc24a084dd06462b7410ab2e4d723b398e52ca5bfc5bc3fd435552e9a2e6833383c542831523ab79ac23cd78b01b5261b4d7418adad5648ccf15d16b71bb93db2867d966a31cb909922ab937e0e826ba5c9c0f78b0f69b0aee0cd7272669791909097848426b27b2b2999a4c2a10ff36825d427bbaaa69a454acccc4c94f54c94a6854d3e6216b699f853d8f15aca863b1b)
(br 74
(packet 8 8 13 0x27c27d132526ac3296a394b9a8b5ccca3c960a4652515e47d23aea4b6724a20eab26abbb3c9e82911276784764ecf4c893b3c4f4e21566b92a26d247d270ab5789b23d324fc8c91c146ba3759246247258390710755d9e4f419cad413f252e4de4749e85ca3eb347618b90d61ac4ba6d734124a595fe19d328d097998fe31c2675934a5e7ea1308a5a0ca5a8246c61b1eb3390b3d96722ac2cf396ba34e289141398a59fe0e1cc3fe8f390bb479364933a656b1517d2e34795899a5e46535418c94d8d89728f1913e0afa0ccd2f231764bc7ece47c9d1bc0be654fa82612d48e91f61ae433c27cca61928af1726799c579dc9299acbf49292513d47c56b252c98caeca46450a4b330ea185124e44fccd431ba69312b30726e5960f2729b199a84bd2d671422becf15048d869650835d2cbbb3c9e8309)
(packet 7 8 10 0x9ca4555092a26d202ea252e8f8481d449e967b47c2522ab1868d91d24a30eb22ce975cda62a9d0d7558ae426828e851ca32559c24b5d1235c48c91c6dae9b13648dae0af03246d724a3d32b50a9264548d750513695a8ab13ab90cf8c8b525cab919ae7305))))
(br 127
(packet 8 7 12 0x4949ea4a1570729652c899eb2ed2b51055d8ab16acb91ce41f6624ccea4648992898a7e9ec9428e7e2a6621471d2267b695a8a790721c2ba856b4b2a641c83d4d6a24a8d949335a69b3d9cc6c59d4628e9a2f73727a51aae4a1522a64a11a874c91d5acf5960a1aa8839536b20ebf24641ea65bef64ded6a34d8aac1d774d99804ca6e62b5a9c1c83863a8c6592351ad6736509218ea36189ba8ca9c1e674da589987da7c744c85c8a14cd5666bf0a79ae462a499988a1536734b099ad82a56b07a98a32d2510d7a79699295335e668da68bf266758ecf63715)
(br 130
(packet 8 8 11 0x51c1474e9ee8f91c9459a4608993b3ca582a67aab1528f87c8c0da998ccfe4a4cc54a3b070ab448ab54c944489eaa60e0ab548479bd135392c9ed2b5133a3867d4cadcce3226499c1c4ca8c26d1e1774d9ad46a913e2cb4b92a464609149aac15acfa994799c6419753998a315383aaca3887a9b2d6b23939530c7a3cc4a3c9c2bf076182a5560feab47c1ea72b2666184968eabb792515523d3733112a909b4c90713655a3d12b51462675523e0e5e44da8e929da9c8e1f39)
(packet 7 8 11 0x7b2bb0304ca56571518e9587bc564648cd728cbf3de66fd1039288d28c31ce651b0c9284bd5c639874b8fc0dfa49c7b8ad1eea19ccac7e91f15a26c50a451f2b92d2e1249c7ba4f534a47b9374ca0e31c4cad62b2b8e82caf747c94478819ae9624e8f8381ad1f071472756672b516a14b21d6a30c35d2d328f92c545188f2cc83a8e9608fa3946c30a343847d1dee069488914ca3e97254dbf646cf))))
(br 132
(br 121
(packet 7 8 10 0x13320a26a52e8f0799c951b29a52c4c60aaba384c51e951612c3414aa467b270bb52cb5a973792935123051432595882a6a910d61ad2e2b4992451eb90d29a8b2d2d3551a864ecf24e1d6662b626d4b1ae52e0f7bb0ccd422cf332577114b92cc49992bac85d96a8f18e7f2fecaa1a389b11e1d4659376749ae4615862fd36a1093b38750de32d27675c855a8c51d774b50c9e8315)
(packet 8 8 13 0x2ecb39e42ee4a61023cf679568ad24a04469fa5a60e234135663f55a0a38fab441e8eb346d84921475985facc519655a8d92a441768f89848a3e963dc670fe9915f8996548a3e5644c17b3fa6c5fda66651627471368994528f1524aa2aec40d8781accae0e56c2b36b7ba6caccac83848ccdee51d7c3f8674787b0f69b161478971feb3130f60ae7b25840a3d86795684bc4d474b9ca844cc4c6c327a9828d5649ca4ab59e91048b3e2633e4f671539596698c3e722669311ebb0b5448a5c7e5299129a994759899a3f5304faed1f4798847d5ac70de4f8ad1bcf60694c6964dc7d2b17144c9ea68f67a464b05))
(br 140
(br 80
(packet 8 7 11 0x918f75487bc8d3b5d1762744ec8def390bb89929266a5075ae8679cc8deefd0b54c89d29e91a8f138e8a3c7494d144ece52708f91a530312b28f4b478690f66d94c564acf129a2854d3f91d9c9f88fa3c4e2a0a35362a9905a86b4ca8e2b4b08f12367a8e2b139c852e9f1505dd2ca38aad40bbb8d4c9ca7e2a998d889a2489aec4d8b2a24938a9135dad41368f1ae5f4e9135db0dfaff0a3c9d9e998a92ec9d19f03ae93310f99a5481d2e720775dccc4e9471f7e852eca132b8d2e73230a330e974d1325a85aa3c0ae9b99afeca2574b2c35961d1c3396a49d76518b9266a3ac9335f8ab49cbba5d062af3)
(packet 8 8 11 0x33e2a791e69d08f94863bcd3ac313a991e60f351b0cf212ecf07b97c35ca4f2c3272997ea0412e21e51559bc38a4cf3410fd678f32b84ece4973d84bbf6c22b6f3091ccd1339a08cf1ee3cd9f670e224cf643ce69d2524e4438e69d4a6e2fd4ca449c93323f03246a3c55e625289aedfe35cf30a3415ee28cf38ace47f93a1e69d146f79c85a986f38ad85024144960abb272f724b294891b1324e60acb17e132bf87bce62a9))
(packet 8 10 12 0xf2ad6789d474e2a0833e7252c977e97ca59d52241c499471524620b3908aab4f641d375367d9c29649d867212e49a8e3a0f61ed373967a84c3331fa11fb8bf47e93a33d2339b384db3c0d63a26d9e61126fd50a645491d50444e3a1e49995a862a41c2055a24655c1d46f70ea1c47b28d429d0308f2ad11e28eaa23c61a09d5021e4c72be19c40b1dfea350c567247c8fc7447c8fd9e7247e3a23e61b8a0423c5fa4cf7257698ea85fac3)))))))
(br 92
(br 122
(br 103
(br 121
(br 144
(br 77
(packet 7 6 11 0x83ac630c9313953abb5b8f83bd1c53c7e563e49ccdcac9f24e60b6716794a3b0d2b31f9993c0ef47959599985d2b2779b8790ba4147a9d20e46c067202e95d4f1f399550ae0ae50c1eb3335dd5c508adc7c888878acad861dc51d2343c56673f024d7c46cac80c7d4e84859cd3051431d3e43dafe6697)
(packet 8 8 13 0x52c3dccc1ee67474fc358b5508299ed3ac315b12c9394d76142ff17e533d84d4a2ca51aad0d6a584812737a34a6bb1fe142ffad9ec529ad3297019cea3bccc24f47998ed761ff3707719e8e19d6b1f09d26e09e9db298423a5dfe2ce33c1d7733ad84ec151f15a7c9758e98446c24359221dd3a990d621d4209e872b49399cbeb595a4c498a16189710ea1259670ea61c7c4391a27b650ea8d93d2c368f2474f95a83cb0c80a8f2746cacd6a7033a969216a82d9480882c9d768d2983397c14a4ed2e4e2966626455d4a67958ec19d4a21d3a53aa8abccc4ce7e48eb253868a5272a3887388874ccad4214e9323a53ad429d1a27af9474586964f4aa8d9387cc9c204a5938a561d5e56670da08a6d468c31197e98419d426d52888c9c9591d2ee4e6705e875aa64d68b))
(br 132
(packet 6 6 8 0xadcf4143298accc4a51161880a350e2360a1f3119ecac2b6524de9a8c827dac4066b039e84ad1aa726aad4ce0b27)
(br 138
(packet 7 7 12 0x29440d1a08da6d9e932913af929a5dc11e59d36799997c6191a8b9494b7ca04a6919036d36b32b7c846d1c1e4ce14f4f30ed225e7e6d12b61895a3c42a2d2ac71594394d4657e14b45cad2b3394a844f49e85b3166da6cadf231caacf63b0113f9189fa76563f57e48c91d167a04fd0eb535c8c53949248b53cc9c2751630c49d4eb53ccae9711)
(packet 8 6 11 0xa72766b19091459872927a23f0547632b5119a59478288d116435428508b538a161a765227ebb8ece48291f22c47d1a6b538f91293e51e91117114e8081459ae7a8d10523a0d6c782a2d4e8516b9e838a228b08b53a668f82a767213d82c044ce0a20b5d535f3192729e8f9406571d28a839490a73586945cac2b60345a5c456b270bf8ea1a11699a945fc745ae6ea289ba948fa590d99ca63213f8ec8c9b897b3c7e02116b516a297672735d4c85aa1cd28ec8c5dc7e22fd))))
(br 131
(br 80
(packet 8 6 12 0x14503aa65092a90b350993f8bb42ca404f38c85f207190a36520b55dd94758885926a8b2524468a1ec89a42c39aaeefa9d2222b653e53335dc34222bb5a84050f23036a9ceb117887caec2ee2729849332571115f9584aa3495a666d5dca62b4d296898a7d2e6a26c52a2c809ee14a8b33b0e462269902369f3989c2453d475dccc48e0229ea3ccd76c39492109990ccc90cadf32d24244e72121a3aec9593951ee68b5a89bc544a501a3cb43888b338774b4b0c0eb32112191890d1e273961939243230951dcfe0da7f558369fcc33dc4e9f1d)
(br 89
(packet 7 5 10 0x5ad1d09abe5115d92d20b3d80d2c0de3faac294febba79392123e6d72907b81975b4c868e09990be41ee7a93c469713007348ce5213aa9c9e87f0ae7325a9ec06ceb55584051b4b28e21c8da58216f7470b240487b2d2d6b7928e8ed3d1723)
(packet 8 7 13 0x9ec249e9212b490c066b4b04dab4fd4866a07f55d3cfd9c90529f2996c4c404adce5864b4a5c8480ad49e8799cb0d561fb394dc8c9a82b2fd9ccd5362729b2b29c89d0bb499594dab6cb218291328e4d5475dc85f22429b2db692432d16db48aca6e473994ccca99538e88482b576674062327a59292922ee53159987930c49ca5a8f015a81e4a6c5dbd86ab07ecf6de244b0ce441672f199a6e462665be8e4cc88c26969b25a186634b50a2d47cc252251ca3ad4feab1f251e523e436ca6ce08e849ed223dd4b49e22bb89857d8f391e357135939298a8f922b29a2dac78ccc44e524a55b09212117290b589be522187057889a9f34b2528ebdc7894e28b2d4e56b058084e60b572128ad945a915349f34b88de6568f2a68e8888b590dc425a8561a6c4f6431d918bb13994c86670d)))
(br 136
(br 149
(packet 8 8 11 0x90c7427a90b0d364244ece5161acf12154f7706b5392145822c459acae99b293f13945d5d876b16a4284866f59aa94c21c9e88b61c24475432111d90bc4da1164852747051d866b45aed6a4f4a586b0459ae7b09abb0c8ac750a4245f1214984b53c7d5a6723a44c82d967228f5d47408933d3431a76962ac9d1166d9eb0de21867f186b50b56183688b0fe4340b0e967918e0d6c7a5a1e2a51d4b2b4ab89305299d87473fcf6128f)
(br 145
(packet 7 7 11 0x30c90c74aaa0228e2cec37edbc7bacd37391873f04f50b391394cd1e96016a99294d76761d2c4e50a0fd7bce6b77f4599c3c426d3b39ae8b516b3927e62e7216b3f7b94593d74ae2f69fd747b9275ed56b58e8529ac3f67e4dc43d1ef69b03bdee8eab0d62022726b33bf6ce2b40daa1132528ccd667a3d2d868f)
(packet 8 7 12 0x61a2c619ed01091539654583ad542746b34a2ed60d76b2b44ba9af93394929a7c99c1f3455a8ab56c051e274275e290921aea64a687556c24f727067a38b516a488b514e6b33d5c82a3c1ad327bb283b879405367b115ac91580a3d871f04266a1870994d14b5843daeaa19d77210c33f63339a38a3c2457c529334733c841436590cd425c33a9c59d5ac39093d2aa1eecead84ca4554ee214d608535b0c214a761dacce2d416a6b33b0c59e5377478fd15a19e3f0915a4eb0cf739a58bb1fb5d11f125fa21e42c39f8a7048a64d62449755dac2125ad1d765747c97667a5a3c276420eaad849ee4f13)))
(br 126
(packet 8 7 12 0x1e2bb03393309692533933dc4e433509ad964222d35808a52ccce29422d3248bc422e969ac051f2323e47d76133a4c551f4692347c1e672256e223d1f1ee8fdc4bead40861a3425b374d84cd1b3986830e5b4b8fab4a5a66bb9085f15a5720625e3e7b0ce096873d87b45a6484a352223429ecf0905f3d863a551ec31162a6a5b0e3f0309c91fa5b0d1f2380ca4405219aa6e17ef1486664d480a271f2667893780a3c8991361a3e48d1fbc923a7e4c9226f2309b90a3e3dd1f332f8274bca66423dd1f331662ccce51d37080a6e8ef747c8d171d)
(packet 8 8 11 0x61c8c44d219a94d47c2551f7991a6425661c051f0514f48a431d24249e0a2971f48d86415610939ed2621a8f9ed37219992112b47c1452e3e4de46c3c997c5a8b591842a0489a649986790c8e6a26b2d2067921b331134789b14d42b0e5a1d1092465a4849519a642044da02f74288123f0114e2076d61c84f20b22f9ed228d949192532710d9492da4c4c80949bcc8c94965436433382d9c7f9010f32126619e43239a8564f3218e85910a8110b0113626cc3a283fd6411cf6934ec860a75)))))
(br 97
(br 121
(br 143
(packet 5 7 7 0xa6cdc56d764867e0a956a7f21449dcad91115795c854a4f456c87d1e22a0c862aa7)
(packet 8 7 11 0xaa8bbc5c8413d47c1d7621d472b65061b07142bb9088b56cacab656d42bb10dadc545d9498a8fd86c0e533f015d36bf2b681a1e4240c7c93983c86033726e7e95ba090f8e8a0be63253d19046293474dd044057e094d2cd6a363bfc234a7e16528795b14e5d88e83078a90d10d54cfc338af9aca3a2d8f150ee1de6f5b11629d76153692ec15d3aa12730d4d86f26a872d20ae9d509412a61a9b0ae53aeeb70790ccc63947478a110a6b06b63915a591588a3c4a62a0d65d2a64248454c5622874e95718f15045a54ee03f68f153599d0ea113722b5f998f94442671929b4bc5c568e8f808750eaa513a42885abbe44862a294ea266857cd540f315af91513d8abe68e8f0438a3ca501444d715a588706b4e95228e529acce8d90a854f2b))
(br 136
(br 149
(packet 8 7 12 0x90a024e5473e47ed34cf57027526879c890c540f933c86f747358bb29c3e68e3e54e67abd5421672296ae4541dd771308ac753321838fd12913294d1e429314783aec8789cca6ae484266435752e8ea733a847e852a9eef1f23e9e8107bcd4e0b010bbde6a73d9c92925347226a509fa966d5381fe0229cce9fd2e8f237e94b0a19494e853e49ec1e121134d11313099235773d7882ca7433ad451cce28e673fd3453aac19d0251c53a35562340ae7f142a740d36967929a276b252c4994b63964a5a8e673584f55a1e2a8f)
(br 145
(packet 8 10 14 0x1ee3dca77ea149e949a386b0d68b0d69b7b8a5a844d8a135d1d4e8d11f7b97b13da38b79fe6e678a8ada9c5287f27a854d94728516f7017e5942851369fd363dc5566e3f5ee7f0a1a387f9b99eb7154c89ebdc147373dcfe53c55571d10d5384c9fc28ecea79083cab2a78f92117e157219ba2e2a1464e55d339fc4dc7deead047e2e8e7b94720a50bdc2ba23cfe998a8f729e3f8b4d8f71ef1522b394f47b92129223d1339c5d1d570f05acf61e53411a3da5cf5fa0b39e51ec58aaa6ea70f06b458ad274ae16b5d1ed3210e8f1ebf6720f74ca9a6d14d5686d5351a790a5a9eaa204142fdb7a1eb73913a08f55d1eab3d2de29a0815adbe82a3ad826546bf29a8fbdcde2b01)
(packet 8 7 12 0x2fd011555683f99e431527a4de2a4244797c8ac04ae1dd4d0fe63c55fe15c509dc484927f15d4fd153ca3e8f1f27a4e69a0bb449dc5da9eb62534d23e3dcff023d16899cdde52ad25221255e4329bbaee9623e14f215ddde7e11a8920ea707f2349ca14675384ea85ef1d0fe8f94b29729478f745ab423e3e1dc3b9ec226729ad3490c1d563f444c84788f10f9ab99e428f9fc5a9fa8f4c9092ab2129aa194aee8f13)))
(br 131
(packet 8 8 12 0x5dbe5051059989b5f627290a3ca490d6d1643cf74d84da750f23049bf449a165248d1d2728e9135dca423a794d94e81b092d2121028555a9c899138ec544566627b054765626735266ff12b9ea3b4789aee8248c8a9472832d5dc4c257499993391c15e214d8accc4cec228f2d1474590f3cce55628e9d27337133bdcf5372310e48c5da730f8289187925a9c9861f05bccae028f026e67159489d90921276721374d13994c84518cf2380825b3394c4d764241ec5d1767190a742421529bac9d53a13723256732a6020e3215dcb5f253cad8fd9081d4eeab2824e4ee9b7bc8c4e53f0a0d6e7f1522a4e43aaecee53d1e4225b214e4276d229ca7d64db4794c4c4551e4a6264a413c9994d7d41049ca4ef4790cae3aa11292522ee43052422532156976ff9990f4a44744867b0f4da9e470d)
(br 126
(packet 8 8 12 0x94c548f849a0431e1a8fc8652ad03da6626052bc69b1333aeca39011014ad1e6648490ca4568ee6393a7b9f92b0a799c04f10f614750ca4cf211ee2b2f10ce11659284f721a3a64585422b333809614e429d2b9f8a799d5642818a84cc8490a74266b20f69990c040854ca84daa720227ea3509018fbde464cc9d12b8a91323c17713a399c31a9e66f10f726a99a78f722e8e2644c9851550c8429e7e51ca1958f71ef61053a862b2199ca54b1d)
(packet 8 8 13 0x80d344cc47d133c69a773a8ce890999d58f152024e894c4c3dc7bc36b73344c1413d0a4e895242752433706fa79ff138ac743b90129c80bde0a0cf370752fbde3b232023c6262551312655c843b88fa2515898184f67f90a6682205012024ec866a0ff150a59ec459dcfe2669b63a548fa4618e818aa8c274f610b414481470d45b1e2b1314b1470d44955918bbd554711a276aac78ac86523c4a3c4c1e28fd1e273f2323de3f2314789a43158e9014fc4cd4e14dee4cd0147a2423d4e7bc8e0aad)))))
(br 85
(br 121
(br 83
(packet 8 7 11 0x14215c40c56467322a94842652103418aa3ca215b4106d298d68d80c9c10da0c8d2b5a89593c848479b62a1168d80c9e96870738888dc4455e3f41868814741d9010da8129a351e0da4f11b27c347c8da3e47ca566d27a3d0e20215e226d14a42515369d412e6d91859cdb154264ef935cf48490f25c4f50da2be42991e8b4884261f3d1f22ec04388d28b5ac1427923b193622c3ba845285d9b5326b9388e9e49a91f4d6ba6d112458bab52464a61a5942f673add063eadac8972ef450e74123e5044b9aca1afcac0f31f27a1f472c610ca5a3c9d260d656a5c3683b91d36a34ba56c9e0321)
(br 93
(packet 7 7 11 0x2b8a13bc843e480c252f1b006d90d06b6994bc7c3b8730de41cee3ba587b0ae3da6445845a548e9722a213294469641e0a51c839f2910b64c9161b56b414aa3ee62d6970ee4052e2b45d23d549e93d22b67b181e62a6d1f24055a9ea44368aeb5a5a3ca64f43e521849dc10a492426d4c8f984a5cd727)
(br 128
(packet 8 6 13 0x5a9b42d51a0dab54395c2bece27b2745d1c2d4a6ce44ac56831f0ad28ca2a464e21c8f10e5745851a1451c5415c3bd74db214c893c545187736a42a110715c4ae8b47a5a3e127503aa3c83a644ad0e83ad55e4740f2b5b382ce47b9a548ea8ed741065dae9f0708da2885a7be64e22c8e90946964938494cc7d2e9308d91b103235aa1ede23a854241f2853ba6415c8d14147be50eb59383e64e8508a9250a994252e6b)
(packet 8 8 11 0x1f2b512349d6a2652e25623493be697090b2d253d4692b7cad51f1106b0811b56a872de27b6f1335bb3a5e4652459e7b6f0f25a93d369ae4f4124225c8f8a9150f35937847d049095d6b1f04b921a0d6d320572be234d2956a4ac7ca0f2702fdce4e286568b04bc750a908a17ea644349714286c1e8228425cee8b468428ae8d7cc265247c243418fd1c569479e84bd7c2d50f4790cac15f4558e822ce5cd67b1d054651456d1c12f552eb67b1d06423e48ec843c96a2785a9214093ed7419ec9e2a93))))
(br 127
(packet 8 7 13 0x932148a9d448cbe10a773aab443b2c52e2a14b3fc8e030704b8f6ad24c08f0728d0e7f8a8ae9fd270ad24278c1cff238087f12241d2b2708ac1e9655cabd0483d3e26975da2c4863615e3c4146859cd04ee75236938f835a1429ea320f13429fc24e424aab44791d3f9211fc8e758a848a3c3d8a13f9130789b52a4747c1c446960daf98d89e88aa3e834b07cc6eab4f899218fa5d762341d55e28cee950ba25d1a910d61ad2e0f9359dc3586b2ca5d46454a0ce48f8a38ad2ca7c6cfe8507f0c74124835a8d2228c4a897519262a41c93a0f3d24e48e0f4b27b1b789270bccd6970727b1b909b602990ad85f2b6333bab512484839fc51e8249852ca5d0643073fab62a247392731125af908d9c89cc7e97410a7c767a932224563e21c23e96a0ce496c1e46474f98d9fe024148d836d2e4e4b5212971b3fc1d76b5)
(br 124
(packet 8 7 12 0x94aee0f13084a34a70d715aa8a74551e6589ec2442626bb0995d92153a860f2b08f83a125384457697256a78a896d14159aa9ad6b3780c6c2ee4e2af091015aa1c24d1ecb02151f458091d9393d84c1e56203450aba3d2d5ad64177278a893a5ab580d2e375323648490c1e7a4dc9bc6c4f63a475464dc51541468a79ec3d0f118a88d4f45ac8453c36a6642085add043f9434f96c1c5748d4c95d11daaad66f1b27a5045050b3d8ac460323)
(packet 8 7 13 0x47c16af7446972711f21f0124f11478f710f53c454b2b2022ef0106353c9c93bde570711344843d0e539660a756d044394e8d29847e267721cf75b11393a560a9a2856a256b274aecb4d8892b24e0ef2743d0a99256878b380ad596253130a5c4de296cae0f47222a79117b885243071014288922842bdc4e50b0126d75321524f622f725a234d688893a5b3d83821a3c6b11e2bd0e0be7f83a3673015a85e64e8f16a3c51e23c5aa422d51f7946c4420437ad4f1bc8318b5a5a3c788a9cf602855993d86c1d4f23))))
(br 82
(br 121
(br 144
(packet 8 7 13 0x63bf4acc351f0359152c3332fa2d8e0f6990f24589b2a4de06b308a632c9b17aa4f7334b8b5cfc4c8b5264d7474a4328530ba0c4a729468549adf33343a742f93d4ccce1b41be4e4f4f69924f0923a3fcf60b267378aacf47f94933ca432cdf592087fcf6bf334baec4ac3e483478a8a114750895a7e978a8a128e9ec56ba6110e08b329246310e1ecd64f4ba753251cb393daa85f9ec93be68f298491126537043a662b3f1f2285fb4723b3d5a84e9133527f290719486f124a114251e32613d84366e18537aaca44bcd48398f4734d947f95b9e8c70bad6dfe979fc7456e7a0c79f9bc87aa95da3be666931124584586b2796b3f65347bb8aa845bf653471273d0ce358972d45fa74c6458bf0d622d426736d951a2ae55d272066baa92386cf63a2675d1162ab5b35cf5f2a7)
(packet 8 6 12 0x8794a12a711d999672cf492ce53bf65213a4f4da2473d538274dea309e8799c55f227b271152369b330a93a91a4f5f329848998999b67af9046a2e52fd05ad364e94849cdb3d7cc25036113f8a89bbf443667158c885132539b44685fa161a25c93896a736ccc4cd2e0f6614993329f1b10e1e4d34b53bf65204aa36674d11a49c3accd7735043ccd7e4cc36a9e972984a8452d234f449cae2a604a117e10a494b90efd4c90f2469591b2574b9a91b117799ebf54e27f1f4f48f92b14bb8de67afd0a4d2e4e1425650f4b95858d4f1d9ec556a4549b8a795cf48d9615554d9386d46ca61311))
(br 127
(br 93
(packet 8 7 11 0x484379334295c46e4e0c2506b686cce0e932428993316a89c448991f9495b90845c4e2247c4c9ec950a6638dd5cce14796c842644a6ae4f529a7cb4f71312d3d96b1b2421163dc4c506b63f52db0c854333839fc090c464f4b0473dc4d160c6a10a107cd3e366b319fc49e9689a2c2991b1ac22af9aa94e9e06d90c448a8a0c86231323a0daa10db2194c6c8e7b4c91d29b134845090dabca41faa1949137887ea84f9226f1155948f91ed3321abc6ca0941a69295061a253210473d83691d32a1bcc1e6697)
(packet 7 7 10 0x7b4ec849492da0c547887f9089098f1544d17110c78ab2c5060e31e3644c9ba8cb79219b8284627ba3a6cce47c96a7a486531b0a1948974de421f29096490b1e37334984dad479196267297e9074ca2c4cc44237214c8484f123a6622754ec749084ce82613f50a28cada4c1fcce9b8f83dca44990d4d8f18d9d441d2620e9b3a96726686a6ccba09bc26cfe9911e2430d25a8f3f841e433349a2e2aad))
(packet 6 7 9 0x9e8cb90c44908508acdd6432d99c1c878439672183a2246c8d8b383c854e26f1b0bf4c95d2aaa09414c88523d4f3d43c462b23)))
(br 124
(packet 7 7 10 0x8e93b331335d91d1772780d7424ebb2fb294692908d5d82eecf414ac9e7b09176284da10f0113f80c756a12e6d2da508359b67abb08ddb5553696b0146814d2e4fc83d1d26bb1334b95712f4b9392b4f6f26b4ec842032351921242bb5a94912f3f8e8a0a2450646bf087a0a545f66695c851a51c90ca53a27495a8e4cc4ec8ecf5b1210bb57c9c35c8ece1846d47a567b15)
(br 138
(packet 8 8 12 0x8d0da4a93a2da6d46d84274ea24ed6554a1b28a717e9d0339ac6229d426d46c8448c6b2ec15ceb47aa95dad8fd036c854e753495506b4486d2750f5b13a7b0fd4e56a13b395189d2d4a1909a6ca14f49252bf2ab3d036862673588f90e6734c851b112662b3392fcadcf622081aca9c1852f3f2ab3d809492b2a1091ddd279e87fa5e7f5590c74ae813d12455a85ae24429ed2a17e4aa1483ad42fd0a4d8e825e3e932d440887a06932cafc2ec7b4788f83a555a12b330b28508f5d835a5512b54680f6bf909d493845538452ed1623c1774723a544590a455085f94e61012a61a392e32a13ad745eca7519295f853d56431d07535819ceb674a893a1f5524e4266767278a712abb8fcf4db41)
(br 131
(packet 7 7 11 0x1114a67b392024045dd067a2fa9ec9e530915e2d4b2ab526141b293f4cc48d06da5942b8ee7a6d5d8b5087b69a44397645a353b2109aa742548b80ad67205f6673593d2c5a8bb4acf6128f2424e45da825ac863aa1)
(br 145
(packet 8 7 10 0x2233d3f4ae8fd99845bf6525762222c872675526645a5c11dbe91697999ae429d0d6224814286b24e25cd6634e93306d50ca4948979c88d9ec45fa28446881a34da6b90a9ca08618e850984da155429ec9ea349aa76722cf3d102216bb3927aac830d3ecb29147352b21dca7a7825c93599fc75fa11a9708d4e95d16b6514e4ba34d76713a1244766615c8e9ad169d4b824e758ecccdb5512e23b332b35d36a864301)
(packet 8 9 13 0x28c4ea1c26abb9089d24287bf67205dab4db21a0c7c0bbb3d064e29c8ea764205f6566b4e8691558ea75ff211199a967a0c266617617709a5c9ca089320a9d90a2c25976a19487b0809ae564de364650908d0ff35a76ab2159e663f4889659986da0c863e492124e43d905faa1ada5c8e88f21e22274a115d8fc444b9350da4bc7422e3a61ac881a2c8f8935098653017e8bb1262828d80a1425526fd03ba4eba9d09d202b5479418fa247e8bb111518d69320aa0c050a3f53a979c8bb47d330a095ca09de3e8908fabcbf4e8732d727808ad97e575d9b4aa882d063e15f9ac051a20a8face3fd17334ea5e433f)))))))))
(br 130
(br 126
(br 103
(packet 7 7 10 0x4c495058a9e46a9e97171664f5312354e446b7232ae51c9d91a0614f610b29b8fc748b9178f91d47e064c498c1d1d09ba4c5c2ae7b4dc7e6613d61a3c2151b0791a442c496a962e09398a941ed269745c4c64245cee11e9d26d270709b9ec7e66bb)
(br 97
(packet 7 7 11 0x12d3d8abcadf31320e21ece3e54f2320e047c1cb29d2ce7ca9c8385d7c883ab4ee93ab8a510745a3441e629d9689d5642edff1313b17a4ccc45c45ab40a533c5d5f39cac4c5ae29b5f2d74f22e45e6a2b54a7395a169248c9fcae2315)
(packet 8 8 14 0xa4aeca4a2a8508735e562921f68b2b8ba4c146890ad999ec56a6e3e266ad13547e96d78a88bcd53107b8f817e3e6749ccd76ff065d56568f92b8e92144d1f20e556ae8fccdfe23b4d26695d1495a9e1ae8e21d4f6107720e2ccf68d0f6851668f944378773d9f52241d1f08b3b94e7d568a38afb183bdfc8a1fe8b4ad749cccc1967db4d3ccf3d918aacac41e725148ea8b7914f7cd5657472ab331459584ae47619ac7e2eb127a8a931899071af479592b1233d1dc95a3ed727e456460f67708f95b5e8e8bae84c6268f0b14488ec854a8b047a2d5a23ebb23538a541c95a0eb12921472c7496ba24a4c1e571514b2fc7e2eab)))
(br 131
(br 97
(packet 8 8 13 0xbb17656d6b938bb98cf419e9b03adfd4e0eb7f3bab68a5ec1f6f35b0ea2467a29cf7569de7215b56cf43deb626d5b9ece62211f5b12213b5b47b3ca297b4d87707719a2eb6f796c8c0ee8f22a2b6d609dabc85fe93ad889cb449dac868ad24739a486f96d6d161bc869dc9d13dab8b111e7524c5e4ea85a483791e934ece49088f96c044788bd161aad4d88f11e931498b9dd77332ae908735162a0a2c86ae93809211330eaa7222bb569dc538c76784b22e668524e5d8c755c45c9c7a10a526c6abc5e8a93bc844a2c8714999a7499aae22a99d249ed5ef2614793d11a5ad4d4e8858ad24af97722a85678bba3d761dd5799cb6632b)
(br 103
(packet 7 7 10 0x5167288c8ca29579889318e7d2228f11a85bccac969474b6474f055a36722af319585152d55d1ca4845ac66a122b396d2cbc8a4d8d5798cad0b1717613a46cc69a22e4e647452462ed393d84888f3aa6ce29d1175d88f11e8da6cb4ee2569b22abb05dd351a4d8bb26293ce53a7b28e26cada767229b3122e5366349959c52613691033a2f49459174dce42c49647a4e54c55ed6f998cad0b33)
(packet 8 8 11 0x4b48b9237bcac4b4a3c5d26bb282454f625a23e67495692d24288d2c9893149ccd76ff042cacfa116444f67d49c484f62b693337f9472927f8b6c069f350a3de68b2b22610a44d5a536727d10a4dc3693338b8a32145690a6f26a32d4b1225255b459ed3c0a728a8788a2e8f171392b51628aad8683ea2d0a0faa79bc868299d5468765cce46b10fa4b68e25a3ec84899ed7648d2113195c5432d41439673d1ee5dc347ba024562e1ee809774b28e90cae832d4a857d1c93916a71499ac5c4062e5d896d0517a3dcca392d5dc4c7b83fac4a725a53e7a75a38cb4b603232da28b174f48b945a6dcef215714f453ad1d1e0858adb48bcb453a2f5798cad1a4aca086346cb4234b13e8c491c341ef234ac46a4767a49233de1a7122628f17958f7214cb919148b8f79191532c8ba8e7713958c8ca3947bccacfa86c855aab)))
(br 136
(br 82
(packet 7 7 8 0x1211aea3c8c45c56c9def0d24f13161ae84c9ec51aadae4d46b9ed761327b21a45ca79098d5b1f0fe2aec34787f33caba6a4855ab1a3935149bda2c30dae30d1ec70c33e8c34cc862a33cae9d44999e671413aa3e3f2b)
(packet 8 8 14 0x3f9d43fa3c7b28e7f8ff0f647c8acf5ff5d4c85d966990b39ca8e2eb108ad64fe112f711ecf48844a9c8f5db0c4ad1fad91f4b9178a91515ba0c7c23c853ad1cf64ac5185f1f8226565b2560f4c72107f8a9668eab23e47e42ff04298e8e4ae2b170a3147458ab5198e2f235895b2474927e5de5659c29e7ebcdde473d246959234aca249d2307e1fd1f2b45c5586ad0899592706b9f4224ea993dc7dfe11333945658a3a2cf75d9192b26ab325622a6b4286bcacc6530d67b9494ae2a22c639199e2e49d1f23eabcac4fe7a1af4115ba0a663eff23e4265649d130773ec7cf635c6bd9c1ecb64ac8f9ee42549d5120a69159d1c121a39d447a9c8baec8c1e56291966247497b92b8ac5d5613f91d2455e7e958a29173f1236791cf435e4635e7a23c8b95c55868d))
(br 101
(packet 7 9 11 0x22e4f21117153e48e95593ccca088ad2e7a27a2ce83618fbfc4a9397f847e6a9eb5d322924ae428d0de790ad3cd869e0dea331c4390d37a2c9e94949cf33999c8c263477b8f73fc2391ea0d1e964c49886b9bcff0d74cd1e97618f825e022ae6f25def1d06f7b89393c54abc7c2429923e7544d1e5616c971fc51a541f51ab0d3e46ab)
(packet 8 8 12 0x96c8cf71662668bd26460b3330d7898d7939ec35d16890b223e5b2361a741e51a2468d4b9134ac909133dd1d762071d12329a340ee5346a25ee21b2d80913121ab88546ccc8ecfc3fe064288510a6f2569345856e6623e56933fcee89029ee33d8188911e750ee998a29e5ee51a4c8d861872b22f4713390bfc4ce8a08b519e6f245daf2307b2ad2a45e1a5344ce2f2b22e0c6a329c5399cfb23a4a1427e93cf5fe27ac31ee47030b5c767e292592aaa4d34155909edff5b99845dae6795a4d62ad)))))
(br 126
(br 124
(br 103
(packet 6 7 9 0x1112330725b172ec98a3226e2e0aba566321137178e8b126258a741ec9b96a557733098a9f4b4284ccd44ce6a9d053eb33396a557624d170854d92c4a97e4285652b3396cc63b1b)
(packet 8 9 12 0x49890a4c98c4d325141fe972d8ba94899199183ec652129f1d9ba6a4d424e9a4650e4662f4505d8b82ec4d0b5595ac44c92a48c2c71195a46855391124644cabc465685618445fe89c84a7911bc88506ba7b2ca2c46c7230c389911bccad633d22e51e262ae999e846626d721a244bb83cd53a21443693172ca22d272111e8708524d169d22e1173f8f6615086bc8526bb528a121a50a9407733a863a8512a1fe7f25cce09933aecf645c8ba9d0a474aaa2eff49d5c4992a48d0ecb58ccc5866611191c84a6885aa8aad9453e468b45ec2b19b853cd461949293477fa2f335d9172928b94945d873327e524a688750b0e67136b865d34a7c8c08f3ea9ebeab16b4289909ea9d3243a14ce21442a1c50c4d1ec311ba5c5e5715))
(br 127
(br 88
(packet 7 7 10 0x5694b211873d2673926e46c61a167a9cc444ce6e45537085678a7a564333aa889a56731d099c8499aed4245d6651cb1ab74f45e6e19f5728f178f911236266954dc7eaa26691a2c47c7d9091f428554ce3ec852ba91338d9338faee7b35)
(packet 8 9 12 0x45c235124f51d56c544f48f88b9ea2f354691f45c44e8f1d4aaec262858e91741e6a47490cd5760d66b933352cb1d4462ac31212729d23eb1cf52222d211614f4a2955d896aec0bf45a7490cf52223f312068fcf577354c85d11761cd44b94b8baec30c9948a1622262850bbaba369d157998133334acb50398c863acf08b46d9e2433723e9a8939bd85318a849a2cb089d8c93544c7cb0834c846192199996ca28ca1a78932922926902cd51144c55ae594892224de93155691f08bc669747121a7947a6cc48f9178dcd44584d8f77d8f87d26218731a697da4c85261fc22d323199c8a8bf13321309ec1ecfe8d50ccd76a5))
(br 103
(packet 8 7 11 0x4e52d25b4522a5891f2672d52d642af554c880d64a7c84216934b468a7d2cab47d633520e12a9911a58c1e964f44ea7a8d23659c53cce8b83a3eb1488ab14b81cc44dd3c23f312074f9aa6446e9eb180c8c8a94a4f4b108a4f5864d5629111f9aa968b1108b4c91f8091b31d661333daed3a12f1f26aa50359dcb3a783b99c3ecbe1f6974d9ee3e9526aab899a6ea792ca6855890312d99bec9b93713749c5cbf1b5f8aaa645d9111ed166512388c54a79311f70132a2a8d2364049889daa9a453ef22aa4d99a665a51e069520646e6e4b50398a96431d)
(packet 8 9 11 0x83cce5aa522a4ad575888b4b4a4c54519134ad4933ccd4b4d256a4a0e4352328b0799895d5e0253ca595952d262b352564c419d42a589889923b09b42066b4583d98d42a558852c4c45e2645c22d46d74ecb42c57142a6a2c490962a10a75098d4b57998bf29e8d07b5f996024d4484e72b1230bf17e7b90c4d43658ac745292b2572313989885919ec958abcae2ea558896a2695cfc5e443c350a53c8e7a52ca3c8c90858a43478ecae2b11))))
(br 134
(packet 7 8 10 0x53a67074444dc8dccd0b171ae215074462ea520e8a9077b81af2788bdd4aab14640e3a1494dccc49976f983853aac1b43eaad6285053c750a9d12641d1a0da46ab50a35cad15b0724e9ba8d4af788b0c7c92a099a74eb1d9e90122ea78950eb352957e2665f1d67b1d4284ce368baee0e0c33fa14bb2362b623e36a72aafb8e9d43ec7da3cea5da9622cf)
(br 138
(br 86
(packet 7 8 11 0x1769322e839372b62ae93272b72308f9b88f83cad17110758d9964dc1fe6e992ac9f8ab9ec6e3a1aeab14a9b93d09332e927d90c1c05951aaceb1ba08cb48490a64a4a428d132c32c20d79681f9b5467fa488da8d2149a969a12eb127a29737589fc58b1ca58894dc6d5282ccf43acdd62a313630c22532753d81ed62bf459370cb319f44dc5cfe058a2c239d6ab377dc8622ff)
(br 82
(packet 8 9 12 0xacd4c8514f4deca2fe5b1d29a142bf8ec248b893d948bcb4ce52c975d8a1055dbe964ce3ea30c644d66558a4aaa7551a15aeff0998b89aa848bcb5764d5371fe5593749d9438cb63af91629594d4b5762ecaccad861658c933a4d34a4cb46343fd36260fb334984ccd4264da9a9355266607d9f949999a6434d50aedff07036a4299958c33eca6a8dae147352432b07b84933378e883d34969535369690caca29ee4fd4590aec4ad7e18633ca97dcddee514a3cae431d2689fa575d1f648576090bfcfa896b85f91ec395d369229635e361478ebee3f351f6a98fba693554d4d3382c4a6534cb616bcdca597b17ba3dfe3a23daf2bb689d17f3725abb29233e6f1b028e971796867aa48ec848e9f29099458e429b9bbec8e8ab45df245cc339caeab11)
(packet 8 9 10 0x476c221693172560ca9948e3b110ea525356b8f94c848533808cb5dcd60e0cb9e949aa9d44fc5fd2e42bb88bfc4da562028b26a8f7f93d3ec5651e474fe41e432b1f247aee22c3096d3df2266f945d764dc9bda458829df6855fd942657f2d8e94f4ac4caec4591b26a1428da6ccd76ff83822d6299256bb08f459d411f2b5d92b26cea691472ab378e81ef377dc74ea7f0d217695c1c4ddf69594d321774b3dc8622cf)))
(packet 8 9 12 0xf2975da54809019fa46751262f8506ab11117233a88b1ed0a1234fe431b10347d2e2ac89c7e47394aac444d16266ff3ecea21435e7b039f87b89b9ec0e463dc8b1ee082ab58a1622c322e284d72264862f2d0999093155627577f84ddf61fc3ecfe6d5f84d88e13626d2b4f7d9fe429907dd866a26e6d5fa159e1872b2571307db0cc614645bfceab124f1f13f918a2c9cadcfca3a7f13011761358fd46214319fd4d7dcdd86f713f4ddee28ea109599c9a8b26e1c6aa75908fb4acf70febf428919f71947b3e22a5))))))
(packet 0 2 0 0x0)))))))
end OMA.W315FirstRed
open OMA.W315FirstRed
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro r h108 hp hmid ex0 ex1 ex2 ex3 ex4 h3 h15
  refine closed_to 119 (by decide) [105] [106, 104, 157, 151] (by decide) (r_init := rr) (b_init := bb) ?_ ?_ closedNew r h108 hp hmid ?_ ?_ h3 h15
  · dsimp only [Bit]; decide +kernel
  · dsimp only [Bit]; decide +kernel
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl
    · exact ex2
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact ex0
    · exact ex1
    · exact ex3
    · exact ex4

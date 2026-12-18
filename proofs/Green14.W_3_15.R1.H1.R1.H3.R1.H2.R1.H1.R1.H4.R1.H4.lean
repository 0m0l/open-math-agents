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

def rr : Nat := 0x2000000000000000000000000800000000000000000000000000000
def bb : Nat := 0x7ff700000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem closedNew : ClosedState 218 (rr,bb) :=
(br 102
(br 124
(br 121
(br 125
(br 147
(packet 7 8 9 0x2022b499a362a5727629f3d4989d8712d8c52b52657b0a74649153d9152032111f3349ae45c92d4bc5cd1cf625eb91626515e11f4958a3526a326244d05628a4cd6660ae2257b61051d1ab15cd262a0a3a3c8c2bd4a2242bd12835ec544592da192da4c7602c7)
(br 138
(packet 8 8 14 0x9b2bc8c2dd462dcb925b17242a79163fcad5f4b21a15995b3d7a2e49085ca2ec32b49923246a309341c855f3f0af14d5bcb6029e816e89a6abd652922243cd2457c76022bd5a8fb082ab61276ca2936f5b93f518ad5540e36167cfd2e93101aa92ecb0c10e25bd251aaf5c8044d84e2af5bd041fd274707d292a09757a2959657d8c498b724d162dc15e467957d3e1b3315a48c489173365889578919239f88399abd6209da3c8c4b89d2a54f15e8941ccd7ac7)
(packet 7 9 11 0xbda5851d1ccf9f862a8e5f13019e3153355b29036121a628933295526ec5c08629446521a24d7355b2ac6671d14d44a860ca8915e89832a254b85057cfe27659e889cfc9a93f4dcec5290580889a0a42ca2c956abec225acf28c58a5b3f12d84cce6e424998652669767cfc1952f3b09799b2c859624fd262669364abd724d456ac465c2c2669fabd6250c52e5a8952c058f21)))
(br 100
(packet 8 7 12 0x6f4dd360bd49d56770d99c7c20256b1e162bc22c55d3d49abd730ba08b98b825b374d8b957c5cb084eeaf619e84495ac796c2e672110526f2b25880b1c8296195a4c202c7a5accb6504f633c15f3d8bc05172713196927b29214366a131829eac7242af08ba6deb3312e26e854981ed0ab95782aa9b99c35eb3d5882669d4b89712b99a4d73212971304cd5b2b49816eaf2b2ae13d5cd96967b4b8b312e27526b945c9d9e25b2113a16b7a83fbd6ab374d92d2aa49ae6433327a24335093568933a8b142cf572af26a988b9286ad90b1e1709)
(br 130
(br 132
(packet 8 9 13 0xc74843d563470775c9469f8b0bd6972945426ab9273294985ba383156e23cf74705cd565233c33eaeb98aa5e962e48aa524551ab7126af1722e62a19f5719f6b0cfaba4e52979fcacad91502dd1d5e2af154bae6564fc5ed8462b1e6216218b4751d5c05b95d5e8e2c4b7a5abe5313093588a3abc378a0a529722a94c74ca9312e4a55ead0b93895ec5b082d693b0d1c266af2998808b4eb3ec22c58f4715e67898acc57a64b2ac697297ac9c2c5ea19f57568bd5c91309cd8494a34b64bcac106b789d2d5e0b0ae527574c444d26b98ad37d1c2b4f5aa8ad126b1abcdd8f0b)
(packet 8 9 12 0x44d0b31c5c8b91fd3f2700932dac65757246c78a9294b480c564e4343cab4b9090a5d72af13f8f88d224b957adc808b98aaf6827d0af4fe524bc24d72a5a7f2b8a894d844f95f011822bec250c63cb6031593913252246172119e2cdea3058a2e4609615ca7c42c760327ae90b049cbc49c9d73150abc562685ade828b15b18e1bd271362828e633f8f849a3e970af4ebd424d2e28c5b4e656d27297a8554b6c7c20ca526975cd06424e463cc489946c51430df6b45890a824b0fe4c68e7ba5ca451c7e4e99))
(packet 8 9 13 0x13d0fe5d547174ec55549948b91ea63ce4639be822bc7a9465264f298b9611295b96c58bd45794625349a7857a8deb4b1ea4a56e183011eb2957a6c478f51617aa3cb95798ecb99c54909010af21b49a58c12c62ce6ba5a3e6f5ec56824850d13632d3e07f6093abd11f112b9b18868c15c9ac89b3b2cdf159990d27a555530b014b579eab616990266870b6395727b4b182bd86d049b8a93054a554aaa7b5785886af4a90495e94d50c63d55530110d21a5d5e8cf56a44a1a7a9489f05ec8ca59e93567d8e1ac18accc94937679634f54999860ca64e4ce5631d3d0f5638ad1273d94d5d3785c265a97))))
(br 101
(br 125
(packet 8 10 13 0x8925e2a6f22a26e6f87a4c7f933216c7a1815ec591a16c713b63976ffb0851d54ff18a4069e13332c05121128756b1c22e667f92109325d7a43cce160973790f3391d862a21667126ad31e1ea512f49842d064999e1e42c85c8c909724cccd5e50c90c5d2f296476870f0935697a23c42682f128e2ca1f0d4cccd76b710e13d918ff8aa1d46267191474990d5dc541335dadd06266bb49c3cf243c9791521a8399aeca36087f93d41aec8a92f99a3c99885c3c4c90d5eccd76931264bdfea38484791541adc919ed5eb1)
(br 120
(packet 8 7 11 0x2773312e18d09518994255e8923e9594b9189db052312e9ec2666c50b3424ce57845ccd2643caf6289942447e124f5330f13228228295b5c261f335dadc2534b91a1e28c5d9833547458e6a5b851d0e470f042c3d26aea470d23a3c8af475215c93986c15321ee932c6b708710ef79d851a1c32a7c4d5ee93b1c366621f1d11d568bb21e9314b7fa8e7b1f10f5b90d4d65f3311e5d9fe4f899cdd0f49cae12b1)
(br 135
(br 91
(packet 8 9 12 0x3dac48f89b859ccbb0e62528b929858912a52673266bb968b10e69b09b39a4cce2032948c10b54c54c5999cd5e8d0a0dac4c9635f9991f15f332629e8b119d5e14a8996c2e6e1192e33db9cdd231552329babed629b55af92d2be9f3394a0c4192616223d5f4d9994311e39ccc1cd4333a4e2e09b5896c20d8a9ea048c8a0cf50544899629ce165ac6296298c5d23868732323167a2eca79cd2624c549cd670b141adc8c9c8aac26d685880d3d31a6cce5279)
(packet 8 9 11 0x3dd2e990b1cc57a046cd5eeb13e8a91627f1eebb14a18f4d589e532570b1868b3948ce4cc16663a257abb969312c6abc3499ca4b9ac7377b9bc3f84baccb1378479bd8e266b11014493358ca673230c141931848f71661fd63091764dd2e99bb883084ccc4cd355293294ae2cd372662b4a0ced8f430a6cccca2cd094cc4f61299996522cc2ecee935c8a19324a51599a4d8eb137c2c48c91ca4c64cd0d0ae8f1cc5494a2723090d6253c4257a4e5632b9499d2626c9198c529362ea6758a4d1a2469b14a5da4610c7399a3c0dab19b9724ec435675eccd435d96726f4339a4cdf17))
(br 130
(packet 8 8 13 0x2531914b5dc5d1f0a38f857c2c53e474b9489963885a5222c1dcf68162a6451880889578fd15e5d629f485a65729f4b8b947c3d686a5972bb04652699b189991b1cdf212461234bae55e638af458638c737c2e821461bd734b8bc549b84fae451a5213e975ca2425c4ba4d7651ab63e11e3faec4fa5e5613e83097a1849ae6c6bb04dcde9358b1e170926e55c58c7e7621212f2b4cd4d4308f588a1a94b13688363a1c378e62949b976b1368a52c58e93979290c752d042629358c242c481418e618e39ca51949a6616f7)
(br 75
(packet 8 9 12 0x21b3b109b188927c4355a24363bfa4e6622a4ce1b41404808499bd22a57bcbc31e421729f129529bc9a90d52a66824c49f8482b50e59c5dcbc8689356d5cdea51096086f14d7255e1a9f99c2c5d563486161ee7eaa4129298b61617a5d1c463849568f732a4526a5056a4e1a24d1509346955729f99860cbc9f458b90a0d8d2629e53e5f3385bdd331914a31c586ce5869f338589f060a1c86a7c9c8bd3f8b98f9be974110d4e53e075087628eac1b0a9444901b09639c87f23d82bd37cce2b23)
(packet 8 8 14 0x4a5eb3914a6fa0847dfea38bd2c6387ad9d634a4c79c84393e7f31c4fa52af0bd3f9bec333049a6f33858bb4ac2dc11775949298ba95767bd2c16ebbaa93d23c32ca54b337e8931261ef2fb1a47412521268ba3a5e31c53ec337858c718e23d5f6191cce2a0ff216c152aecf7044c854a8b1624b576859ee9918e26f0b0af8585796e252a918f5958986476108731e472f8a9530bb9dc35fa24c85cd44992926616a57bccd0719))))))
(br 125
(br 151
(packet 7 8 12 0x83106369439099c41850e5b2185a5cada5aa31474f6d251c56cf52211651c4e120518c54999573050ff96c06433f21a44c4393567c648693d628b4ac66b09a4856a6d21060d56328ea42979d82957bae90d033eb2c098d2319b3bc4296d2564575e34f8c8f13feab2196ccc21333266ad49842b041c526c9458adc4c5842f6c3434ca4d762952d08d29ca39dd62969ec4e8990858498d6296a4d4727)
(br 156
(packet 8 8 12 0x2bc57a9c9d88baed0a2467b57ac4398835892d4849d94e8b9f9154ee664544acb576cf13a538a7029ccec29d4d8416167b57897588734ccbb679212873306790a5abb11624e99d853a1173349d0fb2882c2c85c5d5ec90ff5d83fd853a16e76b149ab431893c8c78a24f645cee57d5e4756514d27f0546884c9c8a89ec25e24fcb0c9e0a65b2d1c3b95f1749a8c51c45a9c27aff8ea2b6f99937137a6dac958cf538791551c22b4748e66a3113999e251e2abb1438b88328c2571728d62936292b18b1d11d9ec5d0b0fa482c7154894b51aec8a9378584d93d2569b4a90abba9c3e5a48c4493b15078c867a48449a752a4cc4ce029d8ad348690d0f149cf486c2d2a9910f49a0217354d270f9e9231468d8ac5c4861627490946818ac155eb7)
(br 161
(packet 8 8 12 0x2f66715277211218092724e87af67a12167a1516a717a8580a72d5ca759ebb0ff96a8c8791d938102cf99d847fac62a21645e4e8b9d83fb1c85aec10b5caee42cf96ab433dfe8a909a4884880dbe3aff03cdbe9a4c56567c2e5a29229a8ebfe5b335184b6d22bf1599a3c999338e89311249cce2a42e429d0a3ccd2696bc5761314ea14b7c244ae2b4911e01e6eb314e90b8496d260a6215269d5daf441859612934e9555c8299328fa9cb61eb7)
(packet 8 8 13 0xaf15a57a9c5784ae92bb28e2eb128e2d70b4d899c2c4cd1e53bfd76bd22a96913909152772112153a2e7e4ac2b4fe2026790cb5760977fc5415b2d8aa3e66cf085a0e9645496da444e9695c857625aa5c5c8acdd46226f1297312a72d12da9cac16d2624d47378791513144aec5e881a996f0b0a26575f8aabc4e82253a515d84550283579470f14263a8adbc5d91da9c3c17b1da9abd276508b08b1176f49d1c1476f49bfe2b491e2808406aaff90816d276f13a225012029d5dd4e1e095a2d72c11ff018acb666b7))))
(br 93
(br 120
(packet 8 9 13 0x43e2e6312d25a9743c8bd0cc6a509722f4360b3c389124244be1243e2f0522e2652ea556846c3dfa9315e225264e52f8486f23e4999449c162e045eab1d49d0ca3cbc4ed417f86f8b85686f44a651728f4149bf54a4a49fa530527e12a994192987a4c8ba4243c49d5e52af090d05099e8426973d94849a760a0e283126ad20a20d2a894c9398bc7d6f130837f81bd37172d89b0caa311e6f3b8408dead147354990f0ee0b1cbc9b1f1dca66f12d9789ab14d2ff22e12ead0de2b52e999786f0de8b7ea4d4a12f1f3f49a93586814cef355c88322e774ab048c92a20caaa5c304893acb4b60a69749a8d9e45c97c3414a51d062ec50b11ff0941826329b5d961e9328643c44a0d2a2442fa96956783f6df4b8b8c14744881dd12539458a16ca726c18cc2774acf6bf1f0e20ba915686922e775289e95586cbd434acb56f33)
(br 130
(br 133
(packet 8 8 11 0x226972ae27a0c112839092111241a15626f1ee3383698f73378892e52e9325e265624259e44c22cab9ee5e9333d2e44c8b84158d548a922226422cc55e529358cbc8a941ab8b1878506af29132b990d0cdead25a46865233534350652c9714e29632839790921ab32128315a2431f2430110b1943506a5378a19bc4d9b484a0d9ec127226347499212668642521b0889d5c97913abd0484a5a55e274b090c26e62434112d90c26960ad89d06af4394a1ab7)
(packet 8 8 15 0x4fcf733caba424551e4252194adc424316128d133295b9cc2dc2dd4e5b19e970cf4bae68655d0f1ee67a5ea66314a1130915584ca56e2124250f94adcf20a4ac55b090892e65e994ba4c9390922a93a944368e4fe86bd3d8a0bf4ab8ad9c8a57ed1c49e8f1708bab82b6ae6f8a8992c202d8df2944af775a0d5e4e15a27f495cac6132f4993949c525463f5724a4276722726f40d255b096785691484a746290943d3b294356f13))
(br 135
(br 91
(packet 8 8 14 0xa1cb45291f62ccc34895bd57a3d4398c529c5cee0e73d534a4c5d020731628bce67b2b13215ec5298bd49ccd1f530b11fb09498448899ca4e1645480a32af4b43169b499993989ca489812a9994c2d1323a9494952c4763e426936b86ccc45e1a3044ae92b19e92d80899c348094e182bd2572dbacf52a5cd2d133869c6aa2644ae931762d4e720a78082391f629ce633304c52a9995a264c52d2d74999ca447e32162ad162899e933808b12027114e65aa82268260cf5014a9414758b53a690b0738fa3a4048f96d4e867927a8e88cccd1e47c84a3a24471a9cce1a119b59494c54fa6ccc9694f9e90121253c82a9cf672297734cc2652753a6c2e5283)
(packet 7 9 9 0x598b1a99bc0a5a0a65eefd28615efd0f28f498b11325285331b04404a51399498d82464a57ea36671727a18e6f1629d89d4b4de7ba182a73d3f852af5064653d26a96d0cde532024b494c66a62f56617aa72a66fa19ed830b))
(br 140
(packet 8 8 12 0x146a70a5ca6268344c543d64e1eb27b4946132cf26a839087fd544cd1e650eeb90b3379137f8a310b3786f86ccd9e97049ca69d379135b854c99529ec22e2ab71ea22d0d429be1683abb042254a1330b7b9131268b17aa702f513615b8bd60cce2a0bdb1c548a9159485ec561ac125a2e64b696b1bfe42990c10bd44d062b13099378996789d17c8f4984b48994a1b155bccd06182a525a13a9358983330ff4354a8b0830b2856092714b154cd7aa724e908a5484f7c28ff4ce5a21aa5216f716985c8526994bcbc14b32adce64991514a67bdc24cc227b418aa26260cf38b05292e66626467bdc2ddfe890869456e2bd2733418245131522615a994992b7fa9408a94cdec199b3d2efd)
(packet 6 8 10 0x4249cbfc54ca9c7c28c5c95a5367833d5a31c56aeff6085ca1acf18226495126264a6ad52bfe5f33133678ff14345ca4bd1060832b6ae5399b3d8227b2f24252d0c4495a931214ea0d330b)))))
(br 133
(br 91
(packet 8 8 13 0x16355ca599ec908946899a250648c64c8464cce722c645c5490a5a9bc148b921094dce422568d84d5e0b3949abc53e962533d16e6e16e464f6664042765a596522c6ab3d24655656f5a989d10c16c2d994899b9730faaf14e9996e52830569e53a4a43ca528d0f27ad4d1273a685eca453536424792454e7311217b4b948f5408f51578fa9ce683599311554f6564065b53101b4880cb6a616ed64cd53236aa555152022bc6746c142c6e245e033d3ccdc29f0515b91aa86287344dcc58d4e7a2e682d3e03290999b93715f3314e15e739e829e5b62abca7cfa365213396cc440480a067b5311718b533988bc04b64b667291332b9091324c6137b3384091c9b39862ac48bc0496cccb7373cd344093ab184acc44cc8eb9084a0dea56cdcb622ef55549891f4b6a62266e7939d0d270f)
(packet 8 9 13 0x17af711ac70b10e6a71ee2c66e1637337b1e0a3dd0518a2af055c9614b411253b1c6642c74ba4c3990f0993990fa0c8cf62c443cae3d666c9298c718e7bc8c63919232f513b2d4bcce5e1097bcbc33c43deac9399ec2c52e2c61e3dc58a5c18e6f58c3d0a162c71630f7add4638c79c95c089829ed92af59816eaeb10b3a1c3c9092229b330af289125cc853e4cd050f70f58a5c9990f21e678b8f743d218285c8db0f22f33a189709cac35782bde5ec949ab453d538794f9990f21a2570f7acced63dd4113a3d4de43cae83192379ccce52c87d4c4f5ee87c8cf61ec45696465ee0de3dac61e8321f33a68731168305767b235ebdc7b8b392d9496d2f33978129ab9bcff091168307f27cf627eaeaf23227d5e48c1f65f0d0ab9f62b195ebdc4d43ccf50a275ea50d7a15f3764c3d66c1))
(br 89
(packet 8 9 11 0x9323e24ccefd12ec10a36786799ca38b8c14bc24e3e305626799e765b13b1eecf7e8578964259f4b5183c55742d2d6e6b14b8a89f7b8931270f3792f21e579ee3dd0f6096c6795ea35390f0f749cb6127a3bc5476b1825b8a33259f4b849ec454f1568f72bc937e82b9ecc13dd925ba2c43d7a06fbf95dc7c3e8245c1ed623c5830f9d87f0b721e8f9be82147298b96e963d4162a3449ea7b24f3b11544894c55ea252b780d0443d639d8b725278a8e97179c8f71472724e3d47a95e974f2c693847d0e5ec5501a58bd7bd065f23)
(packet 8 9 12 0xab8abb05e24161207ecce928fbc62e9f094c7e0acf1e291844a32cf0f12e4afa0a91b063e247391e291a0d5e9f09d8b9231e285468f11093ea1420b09448818aabd06b7a59ac25c3c68f095888d29cada833f0cf829274bde3091097892715b098289d12f78c242756ea79e90962d5d0a25e49cabcbc8ef143c0b7477889d15a2dc5b13d97a5de309aba1f6b4992327c9187d8c884a05128d04a5e309a394e83579ec5384b41863a53193144a56e838284f88bccd6e8508bade96296938b713d4fc9ed6c5a3abc4be4e2da4de28b)))))))
(br 130
(br 88
(br 101
(br 132
(br 138
(packet 7 7 10 0x26ca69b463cbc45d0b509376b0da4a4989770b3f86d3ed46106f30de959299bc2d8e932861b6965d9371b495a6f4981adcab8f7a1851d0e2e5a42beae2bcfeb913a2ed26c785cd44bd8e13e24eaf43518b194126b49abcde06ff)
(packet 8 9 13 0x92d0c5c83ba764a31e5e24a8c9737b9bc2c9788b8fe8f27e867990b067a1a1ebb498949179a88798c7a99527435188f50c930da40921465730b1031fa6a24274c79a943408f5081a5c94127274197277948c71263ba64484a1c3d3a83858f31e58a13626ea6a110b29e43c879c656c52321fe56a149b1cda45c97a2f352f44987bd0c9337ae428ca613e7f3788f28d6a8144cc451847d46c57f88924a5d844c7d46ff3292f0e30b0a692826c2dea81418328ce8311e4fd0c13f1f7f89f1368185c0cdec10a5c0c3f927277994b40c97c9e867b8ff036d54b1d255b438f88326e2f7373fbdc486869bc0c1ed3a0df2f2333749b1c15d21cd4de0ca7b4e85ccdc1fd734f0a0cdc874349c3e16b3))
(br 123
(packet 7 8 10 0x41aec47d0cb30a1d8c9e50cb60cf4b9da1c8a8fb2667215f3727459b1e3225f3743e5258c9bc0c3eacd0e43433ca4b1931129abcde069b37c2c3c5533f90f0789b6772524a5993b87b1c4c93b809fec64549cca44ee1e4ec50e2b473f92f12987cec58d8f0b37d045994726f3b93a1f25219151318692b789b4988989be1695a2ac72864c455e623c687419dc3d7693)
(br 129
(packet 8 8 12 0x23c7da241477aa0d3a47a642249d4cae44ae3a5364621a99183250f226583410f21664a49647498fbc45055a282ad8a852942b515a7da385aa949299c52a74b219427ca696aafa3bc455cfa5a982ff449232b442a84fb5c89b26231e8e6318e07f95d1e46af0bb3da744e87faecdec14cc847f94f4de464847f8c7a08c1908c11836faea647f89b0f2871dad63e53c55d8e2bb1fa989da7cd455e3f4104fd3eae31c57899438de29aa9c94ce79aecde160dab50c70f323388af3da649b96390d342e6d249df63ec4d6d2995370a511065a88398a4e2d45aa3c1e56b4d9bdbe8f1926eb4824d5c7f07bab9e456b06861e4fa1bc9d28f230a362b053248c91cc452a475d141524c24d6d252d6650c79d2e6252459e634b91dd43bad2292a59f646af21e26eae52e46287577fb064b29)
(br 135
(packet 7 8 12 0x19c47d061e2bb49880c9449ae48e8b392bc6bf4302aa938acde87170c62645049b2be3e4a4af5da0c9493ab35b8404f31712937aec4c94123f314a6ea1fc33a0341b1e0d273b06324a675b841c7c7f62851a029c931292f1a790d8bd6c87230b729e9b2182746fbd9ed662733713baaaae4949196e9f294192924a17343988b915d9dca6ea791394a64a272678b9314ca745c8378ef3163d8d270b)
(br 147
(packet 8 7 10 0xb68f28eb7947a9a8c264fe2655e51c4e8a509d90d0d06bb979ec3f84ea0c7f3e86b09d21d1c2744cca68e7f478948fc4091e418f74757bcc79a7648cd614dabd4cf38f85b0da16e43230793ea0e8e47c25aa74722b2351820ea6f10f2812424843da669f233fa7c4ca2e2763f0789e4fe9f9b88f0b39db1c454fa7f2766725e1b4c71fc679dd8c2027918f199281fcbf314ca7506282a389da1aec3ba8df693)
(packet 8 7 13 0x12b14763c8c06f41946c12766164ab38f8b5061929ec1e4fe9f0793f87f47d0e28e993db1c4787f2531f43a8e474b1497f88f91f3fdac4a4fe8bc8c9fa585cc2c7fad47fc5c41a2efb5d891a2e8f0fe45d1eb924628e2e9f1b55e504919234ade6af25e526524dd237da758f1503fc8c1fe469fa583fa8428f2343a8c3786f3f94a9311f5094642c52c952667091a1c3ea4d42246871639da4d069d63824e3f3b092a4e76ff42c204670fa3b9944ec771864a7da0d2625685c94f69d14626c993782af0d37c2d06c15d8fb2ae0fa9fb1c2ca302253f1f2530b4192b45cc74309496e86a389dd8e3e0b75728f4b95bcc53cfe4ee8e1f68129453cfa9f0fe4e68e63b1c8d5f21))))))
(br 121
(br 129
(packet 7 6 12 0x4343d91ab94ccc4456925355e47c50a92678b33eb264a48c60a0d3224663abd6b210f25249d84eccb612867f5d15e19491bd5060d73f51d2c1eab2e06964fc0f77791caeba7d928908869b4c1aecdc27f4b519264712628e7e19d1216f0d60a0c1ae962bc9baec8d33291374d9312532525337a582be527f33c57d1c51e6e9b2624de5253c5b6535757e2a939594d2832b18f31157a1ca455d5d94cde1709)
(br 147
(packet 8 7 13 0x1470a592abc494869312eb328ebdcac2053e5cc3facc80a629b90994a0d9e096af2cc4057347a8e8e2434d28f23125a6a4c4de4ab39d9154944c62b099596c51d8e18f4714a808934052e9f9d82d59e9717a9f0972593eb3202247292524a502cf7aa8e966b1098a88a8fa5ba394126ea3c9676202971fc1eb298489764b3c28d293e83ba8cc71bd1e967b1214c71e28c7f0b60635cdcd46938089d9ec8aa72273014244e97293b2a8e8efb)
(br 132
(packet 8 9 13 0x12b22b630ff4c512485ea1fe9f3d92f4a485c85674b27e56d4b949472269f9f69303d4b624d2f5bab890a0697291f6ff9795748547126a594b7fca66ea3092ce616484a39154fd272b5c8a38f74b05b8f6155b4dc4b743abc2c4b8c10c1aace6ae51e972b94abc44c0979f90c4c4ca25cee7aa4e5e7bad851d1ca3cddf625c7aacc4c6725ce8e4e66e938593f2648f25c45457e4a5ee733f2184bd5f9cc545c9424c48ad24e24c494c5673572da4e56c7)
(packet 8 9 12 0x4bc1e6929cca429ec79794994d0413761a489b48e72b51631fe5e95f3f808a31265ed8425d7228d42c798bec5a9497d84dad467bee7e137aea8216a5b25c25d327b97d6c5a9f657646132833045a8b5ad86e5b3ee5f4b29652c51e1a5b63f5ba094b92827365368b2c34166ca3bbfe93017dcfd462143ee6ea3d24990a3a5a16670b94b8a5a0e4a20c7b7da7451cada76ff4ae8213b41d1e4a28c41877a4c05f73f6384d8f526ebb4709b4fe771f1295868614d9dd8e3e24c418929ee973ba3c2c94a16129509f499a385b4d9572f73f49cad5f21))))
(br 81
(br 125
(packet 7 8 10 0x27e48d4243527210935cc2424eca14344b0427583198189b9ec40e6eb727eff14d938633fe7e9384d1c13b49126af8b82cb379cd8c57cfe460b2c34ffa496549cfe5e139979eca3a5e931479192f49d964f010f6297375b8af13a57ae47fc24424af44d268618c4ec8c91853c8e924253f3dbfc23c36bfe7e931261232da04935babe7315)
(br 129
(packet 8 8 11 0x94c344dd2951d071923e4a6d62ed1f7f93524ea5c259e6707b5b8890965ba0d336f1e23c5321314d4cecf848993c447e7f375bd3433e4e212b7989615bc67c9c426bf3f948ff2d71f0226d7318a8b715aff19e0b3157fa26527ba5823c24cf11f243297aadd774327e1769d4fcb21ff3f84860de47f84e965e3492a6c3abe4da97098f81f692b72ae2eccf9fdacb58a1aeca1a7f6b2934b5b93f27ebb7fd941ee7e329370d2a621e7e58531a5c8e5325)
(packet 8 8 13 0x2432f24f47127ba8f1306ba1ed3f0f17ab04454c197d3e96a724ea19434e6971711f4e457ccea7ca6962528fd2e1f2510924a8bc8d3e305272730967886b0467a4739092c7d9e3c444aaf09232305e22ae32d4e132512357ce53e2d494c2451e7294bc56f4b3590f21e4a5e34b28e24c16e7347578af4a519929f41dc975c8774ea1e29747225e2990b20b259bc512164a12bd72464c10daaf32a9c93856a045b9489cdcd9e2737308116d2757a3892a52cf09ce2cad3ed1e9655c2b672cf02ddce8e93077b98a4d5cb6292ad4bcbeb7093d832a0c41841995030922a848855b92c10309109979de922cc9d07d4087706e8197c25427b1273b8812da1e22b199f819d424b9dc16cf64b9128184a4d7713)))
(br 93
(br 91
(packet 8 7 10 0x2743d6167b22a455f68f0f66312f4e4ab884a2697431830d85a0c3b92143e6255e2a0da7d0da3ba248492587a3656485f69315a3ecda1824ec3413a77a5847cf3259fab5e28481f64b291e2049d6e1b3994cee1f1306f23c868b2834c8afa532b18257e57412ae2635794cec8483d5076b8f83ec3cf594cfe4a0b2b512156a322b6c29d121a3bc69a109b2a745364215b1f92bc41b55a5ac33dea2753f56d7eca4249913283121b483b9eeae6f44ca68703)
(br 96
(packet 7 7 11 0x8a9571bc4c789f637c5c90883308810f541a76122253223f31494568831130332ca44047bbd5069d042a0e4281c34df0b20620719469033788111f90a265311f90a066f4187891f4344e2e44d031257a9fc40d072184884c9484cc4213254c51f037db3c7891925325818469ed66ff)
(br 86
(packet 8 7 14 0x212cf1096789fbc5093fc4c1ee9a27e7b7f9091499a8a19fa3d9f031170ce7d3788494c673f823bfc3ca443286f338278e4fa9d3dacc426568b87b21f3b598848849fd42cf166858970cf3ea2e454f11ca3d3a23d49849bc40a7e284cf21f3f92885a0549849ee27391f62c26f0976399f4b5991549c7dcfc63c26272f0f13f9533c448509298aba96534b94b2a67f59c2cde1ee6f2923ed132167885ca4858813cd0426a473de524fde325121a484eacc1fd428185c24f74322a1b64e08937ca459c96062e46d3c48595f92a2f21b189713919de26d0b9284fa97d04949211b52943d4325242fb9f82d97c0653e91e7e4b9dc5249c9f4de16d0b0b66724254e1e939be4ab34e85f0b34e887cfe5243cafc0de3250dafb7b88919c2cc8a257499c9fc85c3c4090b5985ccac19ca086f2498d734344c861293)
(packet 8 8 10 0x20413b134987ba4c7f8c718e8343d269d9f9091474ed26f7a69ec3dd061430989816ed6f712b2d9229d81b3c0de83858934641e5267d21a434769b3681b67f0329a36bdc95d1c51d06ff18e3d4a198c2cf61ec3d847a24938c784c4cde5312e631fe18e7b21285cc4de8306d2f812512670c65f4183e9b4638635ccc418c922f4ce262f736a24de4ac31cf24647b36a84484c60bc1797c8692cda894ba4e5e99))))
(br 89
(packet 8 8 13 0x67a127f19e67a596c879ec1ee9651e5e43e2e23f0f09f2d87b14e96f792c8c204f24843cd04fa1fcff52e124ec9dd0c24e766799c7b93f0de3de534b679ee4b03129206495ee1ef25949b696908c73dc87cee720f53fbdc52ea70f26e486870313a4bb1e130b0893f92e27e3e43e762534b0b650e975d13613e3dd2def2507899e1f179190920c4e52536841d2deaf709cd4ca9dfcde0de81a183787a9bccf4b3dc3e1621c1ecb69f04ec2c5b3d8226169b3392927e866f147858b6a18ce3da9e06c11299d89ca9c8fa6e464dc92ca61645d1f122a72d885a1c37a127b0b5c549d84991369b5ca4f6053d8652898599c56931b58b4d96525b11f3794e3c53784d34328f61f436a1c4d93a6fbc8a590f246527b093bcc2c52652b4a6cce14148cbddae971f2ba5a453a4697292dc9606b7)
(br 77
(packet 8 8 12 0x1092471517b0116e2c6b78aabc16d26304579392da3c8088f58e733791bdc10e4354e836083d81b461a59ed06c11268a9232470d0b9a0eaf2990add5e1197ab0446539928adce66e94c8c0ab9b6531556a4dee4e417a4392ca42a67b0a5438f53799c16d4f016093927253e47295ba0c4248ace55a535295ba4e1f0b13a2d43696b0922afb9b9e242c3c5ea27632512320f58cc8dee2763e27616672322de1a21a792d84ec66121eb1f13b0b33d5d8229224d32f108f4de322969fda43d91f4978c8c52cf1338c12f73727ea494b98c8d6f1f0679fa1a13fafbdc9f82da4eaf0d9d847a935d1694388f21e7b244fb3f03ea1c861772da9c435bd2e47291230de94b041bd829d3392325253d57868ec9d93191d4c19c93ae94dabcdcf64a4ab8989de970d1314a54da5aaf375bc2e4b03)
(packet 8 9 12 0x205397bc0448e8e48d037bc644b91e42452646f763a640fe3dcb65ea06650fe3dcb681903246328f5388f14e85c855ec121a26f152430b57adc5c95e1094bb1ec6252a6bdd5a16d21050e9e8496eaf1522a948f60ee539ecce0fa7b262949b4b70f5b8af0df2f2dc204f6568ad7b96df6129329b49090b84a7c4ae52253611f62be672528496e57498a90f4ec53c2c1ec8e257094f96e621947b256631e23d9198599c1ed1e4ad193c96e9ab70949956e19caf256b79f8aea130b0bacee524861731033adebe19ed62bc5b95e839d9ef3f3d895ca40de6d3393ead52c960693)))))))
(br 100
(br 121
(br 133
(packet 8 7 11 0x4c42b6af2924a94894ae440b06aeaf2ae1424ad73579c8b90b949ace8ec705aa0d9e24cb9884d852513bb0a4a7ba5d1c436ba14325a2c73c38b525b0d212b9b4d5d5e4ec568569dca14592699296a3966af63c849b99e173610e651e575528e586770d2864ee9725908496d33b12155eee55ed343048a2c84acd57a19259bd2e521374a49d41c949b93a2752950c249583faf53626c8327433a4c895ba666303)
(packet 8 8 14 0x2cc47e0622d2ecf1f70124a143251234b88b93ce42bab9458fb1f6ad4988b2b56721678c749424d5e30459975432180d9424e930b33ee43010b5848a5a0c24ecafb9094b93b3d1640449a3e0a12e6428b67d7449822e573f12b45d2d9f094b88b16693125a392145c058f2f0ad8189907f4cab58e0a7d2e46424586132195ddd5e0b381a4e6f24220c979fa4f2f4989b87f4ec248487725e4210949c848206590a2c44c0b62f2ca37abcae129750ae48184ec849fa96284db294bab4089243292ca7f50d2e4e52e06b3678fb13a1b4af9389b2be4a13ab924eaf7dc86027b))
(br 89
(packet 8 8 11 0xf13dc4db3c8784d9274fc062e0653dca427cb69114b2d893d74f68953b0447d360e67b53adc24b0f5681ed424ed12c153909252a72b4878fd3592713f4b2da263e67c4c9d867a2d3ba18a72b44999e2ba8933dfb1d33845a4ca727d6e286b71124fdfa56d9429d82f7112608c1126ad8494919f192422e69230632a77e8f527e2bf3f9da4c57e7e28491a5b3e4b293dc0c7b90f28652494409d529848754a65a2849f21e930c7126f743d021fd0f509ee721ec3ac2492a86af286cf90889242879bc1bd1222481d3c3da5f4b86da47ba4214f431422254f4b14381a1e6f9492c3f939253097b8539b4929ee1f53608911294892990d0c4a42454e739c8b9a1c3d6f0b)
(br 125
(packet 7 7 10 0x1477ed242d64a90d94a18c13f4f63f5264756e12b5ba7492a6290a9ecb0324a638a1d2cc790c2c1fea1539375796e1ec93031c84a14595ec193c0413191a32c1538fd5794319efd1072f458369cc8ea3211db0da672ad09cd863a51c97d4c2f512b98cbf526f7)
(br 129
(packet 8 8 13 0x18e579ec98c2c94a164fd0b3d87f4ad9e252a51214fcad0b0de9fad24fe1243ca77892942e427ba1ab42d84c94753cfe520cead67bf44c8ab96c9f958a70b7254ac8486d538a714f61426cb293d93b0674c894da54f4385adc0855cb3dfa13ecf24229e530b60812985b059ea733852d4e0b6a72beaf94bf457c51e7ea794886c8616ad112678895782dbfc2dc2c7e8abcacb6cf53b04f64ec1dc479fa4c2d8fd5ca9c2d88616d4f772563f67f1d2961735752e5609e07db2d5cb72b4eb3c29c8994829d833b18337929212ce224f3312d229cc1aba4329a1c2d6e8b24627efd2de3a29ca492b4ed4efd061296a79187f2d260a9c4c61a939dc94f627c67044abd3eb78f91921b212b22771933ca43393b13b4b5b84c696b7137a995da7931a59ee461bc4855a7b5293113b32ca43d9069d60c96169b)
(packet 6 8 11 0xcf03f9ed5ec1ab8c7b183db3c55d82af4187b16e252c141a46af31e42494a7a965b9539cc8e1e21f3106d39825d43091094bae58f2f272ad0a7204a19cc16c9b8a75c9e6873187add270b)))))
(br 91
(br 120
(packet 8 8 12 0x1124c63ebb132499670f17607992c042b5671f87d0c8f892c7e2e2354e2523d4f6a78788fa7c2d51a47d3f4b0a1a93258fc3d972311f878126a7b99067b43c4484c5493da265208d4ed8455d3e898fd2d4618ac103b8754c8f2ad1268e95798a268f4d12645c3dc94ee1ed4b5194d87a757713092884c9516a79f9230f624d1616b4d9193b29c45889419969f90b14aba420f229532ad21a2de1e4df7998a263abba3829d8ac108929d4114f0fa48aba3a8998bf47a969166506427b4755b430a30da99245ea126812862767f1d27e2ecb22eca4984f213f5d92661409ed5b259482d6d73133c94c8c123254e83d64a8d53acca089392846cfc1bd1a9d91a6c4fd5a448770daf50f594947989092769289468a512932b04a1a2682bb26225227693259190948c55e833144b2e3f03)
(br 92
(packet 8 10 14 0x919619ba25031551926af2424c68e1377e955a1c862b031e621741049af43cd1649a0424e1647c426c32b79d5e2a5b07b49982fd5789f0bd8aa9c262cb0e69384849a7c98a742892b49a9cb7570b3539f643462cc429d5b2945a448f85ed862a29d1d94852cb67d97aa798bf6060f69d08083120673449ed4eb31962cc8a8e885257093d898af4a71315396c40abe1693879e43d90b3990b02dc8d4e859ed3a265966f0fd7988b274930b6305e642c8f884d8656f38ad5c6092949bf55e212c512b8aa9c0ce93849320ea8b07798838cc4aeb05169d2c298a9cb757256629321152da9c9994a329103ed262a3ec53c566226448a9e52fd8182da9c29cb62528157c2c1cc39c053a262734cb2c8481ee465b53ace1e8d)
(br 96
(br 129
(packet 8 7 11 0x5dbd43bb14116f562a0c4dd167d87faedea4b61a89086a9d8a14ec5ac90d17a7b2c286de44dd0628d1afb22a4b61b414488b21a46aec5da6f1f1212351228f0d4d851ed30d41c2d333125626e3e276160bb1bd1f6111f374491f4dc42e6e837a8988bb90a7442d1737216479128311e3b88958428ce325ae8da8d62c244e89d4688921b415d89d26e5113aae89d226128d2421129b21abbabd063e29c4de82891f6a0c862a14422d129943426c89abcde17190f253a5a1e44ea16a713a4693b85c945e8bb146a7b7d06321bc4ea9c194f28b1434588b41c2c426624243ca2c99b0a358a0a72ea2caba42bb14e0ce21a9d064ec53d644ed3733d5c62d0cde7b137a588cd6420d322f4acd763267ab8992d331a1c2c26ca3848c54ca351329)
(packet 7 9 11 0x44c1dd1af312108122d075744885b150d798c540486c2df6af11252de6436262468fbcc8989b8fabd1a122294eec51019babdf6a314650e8228e5e22a8d22a2427723d8a084a34b6c594d0e561093da745e93aa71362bc37a7494a9e867318a8c857b142bd8b73a18995061a83858c515e29d7a891fefd1294492941c2626bb0899483da9c496532359856e8294c4d7620c52e6e496469b14e4eace170f))
(packet 8 9 11 0x46a9c8588d9496538cc4b0840dfe7125f2105dc0dff418f9378592f47c9091306703a0a0c6282ece6bda0a367e2ec5d96146a7481a3e85cdca1844c818cd0ba0a05062ed1b2998a24519760fb41a8c29494a0e16bb90892a6c59849ce66e2cc9bc96530b87949282f30cb57c8c5dbec3ccfb5187da0c29502b55788322f430de41c2c85a5efb5dc844e652a18a79ee4645c30a799ccdca095b53e732985c3d1301))))
(br 94
(br 96
(br 93
(packet 7 8 10 0x1332750c8c915a1cac49d57418a78a95794c4c598fba9c5c265094188146852c94891021854a65948a3c0e1a12e21e992f8811fddc84d1ea70b10b21afb419091f640c8a2af0337a3d42465091f61cca58c90394a124128e3ee5e232fb48a0d3acf07f508949a48191334a851e1f6970fe4bd12a73191925efb28e9dc0cdeff)
(packet 8 8 13 0x55e129d24e67884c0d129f2bc2644ec9c4c91584c0d3e5784ea0213b31449031b4fd8ca9c3ce0224b0985abdf6831ee20d3a43c21e6f218979bdee891fe7f508fd1329d13221c3cce66f4483d974fb4ea852e434265069d2168689ac253a971094490985c0d3ecb07f3784a64b23879ee454418fd9fb3caf11991bddf64244487f84a0c0fe7ba59290f52328984a0eaeaf09299e46f70a5ca64a52c94a4a8741c3e16424af798a08f38aa1689033c7e6226b0b92c248a94e1ee8f2468599d1255d3b1924a0a787c96461124950e6785ca6069b0f713a71468af2748595e7f8b821f25809fc4061e23f0f13e83a0a2443d069d3790b0ff509fc7a8811e66f41a74aca8207fa38f340cde8310b949b6621069d7aa2612233011fa1e487329fea109a16d0b1067b1fb1932885ce61a7fa243f92743d033790f0ff273da754eb3))
(br 128
(packet 7 8 10 0x9393f127278cbec53e522529348e724b448e1f2921e8587f91ce5364e41ed3b2725ef78c9190fa9f0977ba3aa109731df69d5c85ac8c7faec91a2e3ecb5968fb4ec9c948a0ca65a4ec3c14a939d82dd042dad4153b4cb63afb97bdd12cb06b5c92f4484dad467bee7e1f65cc8d5e4bc49d3d8e2449bce43d8fb329399b8af4ea2458d2e13afb8e88ad04fb57ae64ef3)
(br 92
(packet 8 7 14 0x39d5d2ec7094895d1e62792630f539351ee4ae2b190e640d9f317d80b624cf67998a9c408f7092761ee5298c0d66fd0898a84ea5c937d90b4c898c0c8e931b2a5c63863ce63b0b0a4cacaf12b49b1e722748911235b0c5612f31298790f3e849a25311e643e16818481e5121fa8998a5c85885a643c986627f4f842e2a1663dc3cce6390f25e859fa1bc7d6391787c54e604ccae6243e167b9348590f3990998ca41248a3ec552e93115476121ec39a5c39855498bd320c309329fd4223c4ca4c7d82ccca93065498ba7b84a848589712e43b1df6526120a35521243e16974ccc53acb)
(br 132
(packet 8 10 12 0x5a904890f325297252478b540a25eb4110223eca42d2f9490b0a22c9fd3a42d292528f2165da0432cfe9d44cc420729988b56782ee8e8590b94cc41cc25d8e93858b57d87fa2494b1d772f4c849cc41ecb35dc4c54c9ba4deefb7e82764a98c0c28e9998b1c51ec242e064c43fe7255c5ad26c2890370f59c96eae9d4bb3c17424d8e35b08453fc95b1e93157987ba175302086a89a19ee0b59cd4ca9c96178512d0ff54d132b8fd6c11341b0917176ffa4c5458421ce60e69749d4e5625e9d31cb0d062a31e5254c3fc0cb2c3c22502639b4368bb4a4e609749d4d8e9985cc596a1)
(packet 7 8 10 0x9faec91923aec0c24df61f73f8189d91bdc48d3f093246c7c0bde524a4399763ed26f797a64988794493a25293262bb0c749a764e3ecb08ff58576b58a8b310b5a9277dc55eecb05060761a39030ff5ab2e3e07b94acd4e26289053c0e7f292067d9411f67953c55264c5471ff155d8bb15349bedeefd)))))
(br 103
(br 96
(br 93
(packet 7 7 12 0x14250d070b1065291915f3dc8543032522526f8593923e81ab5024643dc95916523dd038ca851a4843dca5cad422066f56ca44e95a10ba1a2d433934c94378a1c2c9cc4e9717005d2053a67a5cbd069591f25b351068189841cfc24e41a76423c44691e4551d3607090831b51a11a735a4294b28692f90a0e5a2434309d33a0c2363298a3e06fb)
(packet 8 9 11 0x90bfe9606795d5c52c486975f96ab612971f624219cf70353a0c418a524223d06a19f92b15f90a849689499542a5212454b993a7de63c420e62794640ca3cd5e5642502b90c63feca2328f4f89095794d0e163f44ae8efb06711f579596cf6a781a2c16ce629d0625e837d897a2c4588396bee7e297234240c68f91bedee9b0f514b9ba864218a3fd2950c569e020e973790cbc9483da866f278484b4f70923e4b4f727127424f64e50927284a7e5a2a70921240ca63f4b8982fa0c2d85941a9c41841c9c41cfccf09232194ad206522af1f1e73f09fa1d42495314651a45848929a421d423c5127b0d2284f66d53d2c49529235062631511b19a5a2e06a3))
(br 92
(packet 8 8 14 0x8192140bec4bd03849264652225c8492f25b43205f69390aec4c425d03095d88b29c4851656a4df629e2ec8ba396c131484f65d539174b2422633f53bee06fd090a4c3ee2a0b299df69390a841c45f1bc9f4986742448482098d3d266727cb6650ce2ca7b4fcad4327459492933f2ca2b50a2044d6575750c241eeb64fd57959497da4c908fd48490cfd264c449d848a89aad61224c84a06432bab8b50e242c842056b3fa4a2d2e24249c4fcacb68b09f45ad442c59d2e620a499d265b95c2606f3)
(br 120
(packet 6 7 8 0x50a4c45c596920b69d94c969723040c256a25295a857652d292ec4891f949095a9435dbd54614aa72ec46ad42d6ca94c948fb15fb03)
(packet 8 8 14 0x1e65d94b075216814b9465664ef35a8fb12d46a8c3fd162244bbd56af348c047d89b5183fdeb251ea1eb21409feb57988b22627f037b90346aec1372340d6649d035da8c48c19e16f709f9ed3b035991d1f72f2526913a7b1fea55dab63210345ad48987ad4e725aaec5a91a03299d02b33d89d0f6891944fc1f4f73944a057613abb27f2981a8c4e84ddf69328eb2226a30f690aee520f628d1e6d12609351a7626276074912b7f8b34e87da4e5f2134913033a8e961293dd2e0640c7b9b616b31464be420ce25e3d99e73612095b226959ec1ed2b9cd4c49a272fa4aed02ad027cda7f498439ed462160a59ee4e6f0813299d172113f8186f06533a2c4de967b939fc259377f83fddc2972933cbd02a359845a7cff12b4bec248512815abce12a1))))
(br 121
(br 76
(packet 8 9 14 0xde7b25c931479fabc26e3a9cd8e25d6a57c2c0fe39a85121fea35ab1450865d051228c44c24284939dd8e51d1e62116c728c4881acf7214b88b37a741ee6e31cde4c418a6a4fc9bd5d030903bb1d17270b0c9e864be565252b9f851d5cb2965b08a3a0cfeb7214ba4e5215f0328c4ae064ae4f31051ad51207365a244fe824fcd2934bc863e262095d5526c71129ad5d2f0903b9be6215f291f69d1634ed2b63a4d2f2185ae41ed7207b41a254628cf5146b904b518a3989571032721b2d13e97c8682898f92117213e8928642af0734f88957c0e1622c13b2d348fb13e1dcf69d2630d4188b09a7b50a8d8ac1)
(packet 8 8 13 0x9a9021fb35b0c5493845cd62b41149a08972d63e2cc458456ab5757d06172123e4198a4ac5ccc41ad734115e81a430b45b04898ad146c53fc7fa84a48a4d043058a4c51252d57959466a2bc2b4b69340ae62a40c0c27f81cdc15749d3ca0a6b4326b4b4de064ac9a82da5e575757ae617092162e56a5052f8a94128c4b69f231fe2be4a5ac86961259d925b0a74486b2a5cdc1ecde5a9464e4b55788122a9ca4d16b993c04568c543662196c50b0904c596c3418b358aa174f94896863c8e92b50c7a48a3d267efb15e142045d84cb0d44abdf658440a256b2118e4dc9bc744de3a5a64a69ac9610fb90847d0d378ed651294c9e02a5))
(packet 8 8 11 0x48606cb16624cb381ca406145c0dfa2d48b24d9715196535fa51e4232cfb8aaec539420a3a39ed8a48437c0c519771f1f69ac56320d6cb0c546a8c8988b2766f81aee52c12ae3169627f2959835c7c6098a2251d28250d4e7b568a713fa4a46ad92ca6062526512e4a5832b12f23e67132932427b95a843164a24c81c8490c7d322425d94ab44fe264ac90c7c5a6928b7ea2576f10296bb9793b60c85f61b42265b4925e31e4625e6f9dc859701)))))))
(br 121
(br 132
(br 100
(br 103
(packet 8 8 12 0xfb17a4f494d3c3d6533785886bd5629b07b5089bcad27270875989ba6c26b374daf4e71b27a1f53a236b74d8b31210ef354eae459820c843da657365498929fea927f0d02daa6027d968b716e997a895ae48d892d967e3d60201ad2dea494ca7b94acd428b12b12b2da74fa42d0607132a2c9893f51c8e42e9ea1598afdac3bcad2703053642ad9689b2c6ca2733d13d2c69b551621633d5cd950a24244c55cf655e732b50ae4939214365e1ce16ad9a81ae7ab90fb2d085c067a835a843486a0563290b52c69a9488b058d96967b47c9dea97)
(br 133
(packet 8 7 13 0xa3a6e9312a4a5eab71628d8b1639ec7a93a4a49d4a9034186f1fc94c0c4ce6f1b4d845d2c9aca55ec102749eca4f75b5a6ae4a47aa366d9b83aca44ecb48d81825b3e95a7594cf450d379483dd0d3796b1eee1d458a04ab9ec25a7ad5cf61135ccd4f549b1e5e27a25367aa969abcccab95a2d4ad9689bd5456ca5eac737a5c3da520573f87b41ca4368b52e49697a5841c9424a65b2a6f29818bdd04ab88b3d92e04991d175737d0c908da2b6e7470db376393d12f4b27b370f64bac4989319a88b26e9b1ea979e9d636b3)
(br 128
(packet 8 8 12 0x162236a97acc49088dc869a94abc24d6246c8d8feb14d87d95c8181ce42ad95d277dcfd5e7b0f511bb29d49d4584a4ea8b2855e2069513781a5f2104aaf4f599c5c99933379334fd2f7d92f08d26657a6a5e739bc6d36c1049d965e02d65b334dcbe429389d1ac7a929579ec2c541998abd553a9b8da5c4586b4b9274985ae4eaf29615b179d42d57a6b8da5c49849a2cae22cbd1fc45a4c82959e93f24f6524ec709eca6ae2d6971b7a92f22e97c342bcdc26e575bc6d36b3)
(packet 8 8 15 0xaa92b5bcc45c88d57a5c11a44c03550994952b85756c9e828bb584beae5b2b6b6b30c744eb62b455d2eaf959ec5c91a12b46eca97a6d821034cb1c263354cae43284bae6ca1154249502af3d8969219acbc579729882e9a5436512a4351b236fb1359e80b26f4acb61b2f23536c199a7457850a9f657d84adea97499171173f90da0bd446dea974d92115e752d41ee4e8696598bd44355e4ad8e31d6725a38af296569d48da662a6964ac59d2e07250afa7903868107578196c24cb641b1cad883a59fd6621a79262a6a042ce96569152ef59489b1367f1724991b2048dc35ea97026e36817a825d6b3907a9f536c18683a92e7b5cabe7ab1))))
(br 125
(br 94
(packet 8 7 12 0x9d5085ba242dd126b80a6c15ede1599fcbe661959e730939382c2b98a9be662df014fc10d8ad9cdf334d9372d47e91341d2c26b1b7e88ad2d6b3f0b19e94d8e93513550d3450d653623531285273367a5c27f1b1ecae16d26058572932dc9c4dad62a050e2a5b49c9e028588f05b868fc8a8409cd1246d825711260adc1f88f5ba0c2e46d8a92e11e1788d0f2b72bae45051d2dc35129399abc4050b3d88940454844aa602225626b06b44ccd1e262225626b037c9c5acdcd70123a454df332663dc2d2ec7)
(br 88
(packet 8 10 15 0x14180c6ca688ee167224f0140c547f8a3c9c1b70b33639153d84c4bb1b4d86323ca791b929dc92bfd4625c51e1a03686db99961a630369961a7797844a5e4e07eff13132c3418cfe434da1b67a25c6d3286d12e4796d122199a8d27650a0c353611b3bc044be028327e455429b4b82da247712e7b638b51ec2d6021ecfb3d04f5aa243f94710f332d88f24a0971b9562a8131a844b94727e60ccc2ef0131a5e8231525509dc3f9674b88911315172a126e8d9f84bae64e9351d244988f938999498aa258ecb15b266041a15833390c34ad8126812b9c64e0975b217854f41c61a9b99c56821363d8ca2dc8144c6c2b93d13d40d264e5c44996f4999c5426ede4fd338dc969a4aca68a1d362b2707badc6c518574993da692e5353d18b558acce3aaf)
(packet 7 8 10 0xa326f1b11346d47771724dd1512a0c6a37f84f25aa310623c8313abe2b3344c745a8a111623666935c8aab144bae42e51aa10c550cb44d94f5488d50c6e3acf21a25f214b88962937266c78585088b4cd26b904192d42b567859eab332168da664cd2f5b0b59089722d4229f2b2ab2d99b3e3a15e26a9799ae44b856a5cea4c512c714628c509473f44899a2c508eea360b168299)))
(br 90
(br 88
(packet 8 8 12 0xa311b5185ec0438c35365b25e99840c6d462850b4190c1fe8f15b8d93d56e8e9b2b67f93302f40d6e36a32d8ff31d068910108144a86364185d4da5c4389e95c894784be73154f44f54f9984f9333d90bfd0645c456674112e4bc9cd062a5b102869339ebfc508f5338f53586d11e5bc549794d4e4a4cbd035b29e979219eb3cb71b51d2c19ca6a066b518a14d93d2369b1ea2af4129647cbc96a30266a38dc36820d6a326e3b3f1277a825af4075249ad02a39ed35123d43d493d36965355710ea18da8d9e1ff012849394d8dbd493a168326d2f37)
(br 103
(packet 7 6 11 0x4adfe991523fe3b010bdac92b7fa8412d90a145192b45902a19a8b35e8aaa7aa4a5b212b62250a12e895ec043288fb0828d324b2928b44a0220ca323a863b3708ac0c8189ea249ec0d332114612f2b4588940a866a225010f54ba8450acd7b4b)
(packet 8 8 13 0x86d0440af43fc4d99c369028f5ea845248da0881046c6b41204ae32cd2505eaa15ea244c93d9b899115116af4fae4ea56c26f395e937a0bd44c846eb699a0cf5130b056a853e28c31ca39aa840d2b7458c713735a8eb7414cb142e52e59846e2a895b8af4f442acc2ec544cec24b4204e29bcfd12b78e89b13e3d51e4dc5440a723fe5a23432a0682971fe2ccce2051ea125e46e7249e7a4f4565fa206c31d9b8a3c9c46a1771051b0c765a42c204ca1bc9763b2c378952b88d99d02b3046ceb613784102bd6e36490e6b74690d23b3709cd6cb619d7d9bc6c969ba0a257b01)))
(br 80
(br 155
(packet 8 7 14 0x1694744698446a245984dace3b010c146b142365b6287f09d45da455582a3288518ad2c93a44acd0217485a4ab313559824a65599ec5d4582d8f72751a36520aeb9129ab8ae24e7b3f946b32529289328c0fe8b49aa58a698eb3c6085ccd59e1eaad4484b98ead0abcae6ab99488b1fe7b0de398473d8671ce56b90639cc8b4487b67ab58a991258e8f51ea1264dcce4a7f6787f09731dea89098a666a25781929344e94d7a94d929e6161ec42d262674d267594dc9449e829284cd2623cff2546e9af580af412e7b9587b2055a4cc206fa486d3573289f6292112e485269f0fe20cf226727a0af46782a8bb29a682ed04cf25216d2f4d22a05ea554b5d74aa903aeca48195a31ca396cca1373328d9f5903c99693328cb094a8e37369eeba3d4519ec3d93365e15024cc6731c7aa8e7f5ed364ab1)
(packet 7 8 12 0x85c54256a949b142a4b64adfe9f1337f826a7fa8e52c10de24eab9bca3949feb367a344499e23a2667f7f88b63ab58a12b55085cd55ac515ef594a6449caf8894bccc229267f8a80ff334dc94a6826d0b4cca34d0cf99d664b614e88f4accb7f837a241bd96971122241f6561f512518aa4d8ebd))
(packet 7 8 11 0x274af020a672f8a90d31d267faf42b63a67886a025d031c41a0a26623fc7fa3e03155eaa4275371529ab3d1a49c49d9e85837a5433e5f0d3fe2b5704da2444a7e9d3fe2b335eb0490a3a2bc7fab4c10578cb56d6e4293948449523d4891eb4b51b059e15e4d55b2926a2b4bd998af279351ba7426a7356b1e1699)))))
(br 128
(br 100
(br 141
(br 77
(packet 8 7 12 0x10306f39837d052ebd09fad497478bd2159f4911e1bce6046926ae6f4bccc10b3d5a93d5884299c55d1a8b598139f4194b615d0a8b15eb1608571cc8b0960dce642c2d66e57339bc1ce6618c3191a735ac8c1375e95cce4cd5efb44896a6f5717b2501969a5742a2d9eb70aa96e9e2063d95c3ed0292abe420de0973a88d3989737cf7025350b12f2f96af44dd6e14b2d2161951b5537d5e669d14929b2d1134129a5284b56a89a4cdcce33ca6d5ca6cb44ec96d5d67412d81be9a8d14d96cbcb508d24d052f1f)
(packet 7 7 10 0xfb5066e6b25ca79217d8a792e7d8589fc8d2d14f2258e9d2babc54822642855a8a114142ad58e15c5b0b69509fc0ccacf12a44a756e304b715c5b94f2ba255e8b0d61acce0c737a5457c94f62822549ba1cd64fca0d2ca0cdcaf6f26e4c4b5a0aaf0b0b610a959e8a544b3d160de6b10b448bd35ad4468791d4690ea859e8c718e7944d052eb3))
(br 144
(packet 8 9 13 0x182172851669581d9494947aac2c2dd0a3fd8242d160fec115e1372d1dd828b0b4d5e17955283ba6c30536b12c30baaccc0b3aaa2e5e09d52abe7b17021b3b60ccd365b98e2c33d13d0f73f91852cf6a59dc355efb086a25622e92f7e896c2c9789b96a7b6542ad42dc9fabcca7f90b1f73313f57d2d8e2949d0af4993a21aaf529945b881b1cb732a56c22dc7facc3dabe7a1fc4fd5e7b15e4ce8e3ee7f0d26681cdd3725)
(packet 8 8 13 0x294998a0cecc797c940add04de2b7419ba6c52682af99c5c4be7625f554d84dabe4a94c7c4c5337a82ce96f52974f2662dc8bb4899a6d4a59cde4a4cd4f16b611661ed5f3b16a2827f304c22d6d29b12a256ca1faaa93f4ad868212b610a5162c1b78b7162c1aba6e672924613a49cee7e31c45add2a4ec41cfcee31c126833dabe9e2473b25a30941b4cdc07e7f5287f3dd3cafcfd3725868a3931a08b39bd74a1cb496858cff374fe4a11b4d998b985dbdace829b8fc0ca089bc95261828b0b92534145ace2f27)))
(br 125
(br 94
(packet 7 8 11 0x2bd170b929a89b0c74a58b1b3caf28ec791839a24305967fa5c15ce657d1e0b92263a8d4988f15944d7d06af99c5409397d863a2747b0de972664cd2f1d6387b1122263a22b1d5ca4d5f2709d37858973611facf4b8575794d47426e5733adc36852cbd9e285fa2c4a7cbe6624424ac56a10a9709b95cceb744d240cfa4a5e4697881524379034f8e933a0aa5371b)
(br 88
(packet 8 9 12 0x27e9b13b5967e4bd3f4da5c306929995512660d967ea313a3d93f28546c711d29b5f998b91064cd367522e770b5868e6da31c5ca84f64ccadcec8b89ed8e4699d541551255552a52b33f32abc5c8c728c9da66af25e9707b4e83d95d5f238ec9c2764e1fea312e79998a312627547730b620d8e8926d4227444a3c0b254d851f2724ec76589b1474b04793657b1c8c31c7e2467f2967b2b8a185ba0d85272702e643610c7acc74275374dc081656b6109b38d0463d36933357c5415b4fcee29d252e0a19095d5e2e73f22a99a849f853caf4999abd3622425cf643a8440abc2deca9f8892065e7703b8eca7ade5b115a798c478c6284ee1ba4ccc234b59e9413b9ad471b)
(packet 8 8 11 0x247150af1ff2d8accc225362a48951c6c5a93629aa79154584b6de0eaa9206c31557a2416f35d3c25aa9a7b3d160969aeb64b6668951c6d6f1d22a116518a1116698ab069222c28d1b1b22a46cf60cb21246998f715b4abd1212b2d5344dd24518935793d12b2da7a9a584af15e0e56b1b15e8da043d96ac7a4a242b733b091b31c1c6d2196c32da791b2421c51bcc99499933a1c56aa28c7e896b1e2b270774587735c6e92a98e890a2aa11424fd158698e4744759ea12be367923646d5e48450c6d82691168d84758ecb5a850c549ea426542c46e7a18f8199c748da4e196421c4c27b57a26b2a5)))
(br 90
(br 88
(br 77
(packet 7 7 11 0x4b833d8c16512af4fe471509984b3f9e444abe2a0db03027f47259646357a8e470d0ce9f82d325919e53f81cdc17b392262a112634b88725c908895b93d25e735b12e2f63b3f9b8971eaa30633283d4d6a34f49206357cf4f3590d62b851adce20593adb44bada6d05ecfec22db3dbaa2493490635e933266af5195b0d656ccebd9ece6471b)
(packet 8 9 11 0x8921c4cc31a262a015d12a93c95f15a584b31c31abc16c57c56c32724aa48b0a26825867b0391a3c27c4798f2716e296654f98e29723506eb033c89709786891a5e966b9f891c9c65c5431b1c4850b24209fb3cccb6acc8e7b0d57a0c27e899b8f58a83fe2a6703f4092386abc9f9179ba1a6ba587acbd372425b62b2310247e8222a6513d3ed94b3392824951d506061f4977aaa49f9376794b19f6b2d88ecdd2315e4367341063478b29942c8c68f9189ca3d025bad88ecdc5485b40d048193d11547d25eb2335a2636a3))
(br 94
(packet 8 8 12 0x48e2a4551b09f8da6eb29107d25a93d04d631d1b2373d22a26cae7f1365113e46d37592c88a90b25a4f6524ecf50ce42948abd51e2c32d0f58a9bd2e49c2dcd73f0cb2987f5283a92d2f2d4190311f1b038cb4fea508691f330eb1b25a5d36a9048e368d8a92712f91c544d91aacc6e7a23c9b08ac8caf2931b46893a3737b5d96721334dabc9dcfc4fe925254facc6c4d8c752637378e88aa5c3590c8e8c78a8b39399c4b819d029541846c8c9ec3536af0de4085713f33adc5b8962931d3193946c8c234e64b84947c4e62a1fa2f4e6b657339bd371ba0823cb228ce48fc2cb4d3c56c579374fb4a931d08f919435263a8591b2d31d42e6771206639238d82dcaf0d9f846a6c195367147d065a89)
(packet 8 8 12 0x1e4a922ab9136548579469511b39996a944adc2453e0d6cb10b92a84f21972142d12a529211b91d654647d5212e5b23653e2b2312d8dbfd1a08d1765a46ccf11b329372381942a9040c6d463f516b94f8106653ad8447b3c869494867a0b3234dd495190d32ca3549492a457a551a22ccb28c4590691abd02895b84d9e420cca1fd360e2659681c4cb2d65aa45250a1948110349388a4a166e152086c26596a254b1d)))
(br 80
(packet 8 9 13 0x1fe3d851a0563151971724e8187fa7cb61fcb4abcf61831b2c5474f2ea17b33378a31eccb28217b411633365b1c99a9e45d330c2cbe7341adc6e2a89051c545788d5895c578a4a34975e87d58ccc4fe4acf8da6c28c589ee2a2b333099a8cfab18d84d881484fab194bd425240e4a4ee3b930cf8e8cf92aa476146fdad9394a462d048b93f45c76e61661848b8ea951206154af42f4caa517a2c6422c454a76371d14a2949a2727d5890319e4cc8b1b5ec95362a41e521243293eac47e8c245d5224e8d969a6aa64a46c8d9f672bd7acdc598598af45d353e2a457ccc8d91f411665cc15d82650a360d3e52cf468c7236c108f2151622c7f9fc4dca5833312b25528a7a7c454e63fa6c499372523a7f845512cb638add0429693338d9bc1067f236a0926721cc972369b54949149a7849b1e8235449f57b2d)
(packet 8 9 12 0x47b2ca0941162f57fa8ca0a3a11e7911e23d96a9929335cabc15e5199733b085a677338e87f28c99b2e2f2708ad0454c76c29489b867d84ca4a5eaa992822596a92669d4dca3ca4de2e465ca4fb0324a24eb3057a0941a492522ef594a6d223d4598b31666b54c947a92957892bd49494f7ad6cd640ca494994d3d9e7d5189689bce57ab727e4b549a7abc7a89b57844d24a7ca4c2a399c6c46cd611235c6c548b93d91b4fc557a1732746c23ec6172b3938a4a6e891ae36bd378cb0cb4faf414d4ea937f2c697c6d7a2942f61a27d72304a0d9e9715659be66032d5c27e37218eaa411e0eecb63aa409637aa4ca2da4ed75b099652c15284fd244daa43492218d1208946c55526f5eccc4996613e8909b8aaa49308dacd12225526f5ed065a97)))))
(br 126
(packet 8 8 10 0x26245e6ac124212ab994a4c1ee522643dca582c50b7112a58a8a523b3767813e810d246e7a9945b3d72b51162671d54846cd49993317b1ba7c762a4fc529335ec6c5e81529b8daf68315608af18ea525e46e3a29486ced8226422e769704ca5e7e935cb3e42fb177b29034fe1a8b89996717137819334ed5e1ea9726f039fc368212eb3046ad5661028d2068d95d37371664b95e40e5226d032673f0298b92dd7cd2af90a4e3e2d44fd030d0a549697290b54b8a929536136a912634a94ca236fb14a4bd6b0d448b7042a24d2975c89340c3ecfe2d52f3f136c116615d361ed2f1b56c859ec9)
(packet 8 9 14 0x21a990a6a260628d3f1473316627e3da353351c6d0d24a408ba9f4b39499f9495a56114667d9e97252962ce7da4ccd1b0391813b3328c349f937948b6ca606a111b9192331842a2457a6425ce215e4f12e454cd661a236a320dfeb590ac45062a0b1a0c861a48485d065a13a4cc9f0c30b9bcc4316062630b8d9217fa6542c10acc3425d6686ac4ac93da5a5a29e8b25c4bd2ca7a2f5b9485ba2c9d8c7aa94fa5acc4de669b98c2e3602bd82162c148ef70d4dc7c63982496d30b11b8f89b0894dadc3f92563ace1611b59c2d1610b54a6c8f89306726a4616b74ccc40838599c24e6248a2d6e57863d2c22ecf69928af15ab116267c2e665a49fdacb12af1f0de868bad2e630ba0ca606c9))))
(br 103
(br 120
(br 129
(br 142
(packet 8 8 12 0x267851735d8839d9217dcf43ed623ed4b012125aa463ee771908b20eba2d44ca544ca665aa25764840d28927ccdf7431164244d6aef72127b9a576213335188f10657d1efb5884ecec4a9dd925e416b5f5da542288b2777938c645a8fb5b9dd332504cd0eba7d8b3132bb9d899becf216e14f472ddf7331474a6ba53d27147b08b299e9f5dccced16232839fbf47d93f5b87dd0c53d3d3f5a8950fda794f7da2cb7877aba3d7627624a7b9ed5c27aa796cf77327e0b765a7c8d66286264899edcca7c8d471b)
(br 148
(packet 8 8 14 0xf54cc848c8c59e89948deb4d0a58c8ae844cd6af195d8a6a0c131a5cf6af1f1339a923a6c6546c118227b4b4fd6e2ae55e7a6f5d84acf56623f4b262a4953089abd2c16eaf6b8ccd41f4896289529a84912c546891a2491b0484d34cb3d51c6c518894c51952852c66662243050652aec4f52a47deab74c8a494b191668f846c7ed63dd2c52eba28c8ca867bbb862cf42d8a52347b59a26d71b53bf45d9095180de915ba745d90932a8eca4c89198ac10f652c8fa969da0ecab71655193abb122b34695f2134b14684884a358b651472358893266bb9581dc83b2d5c28ecb4b2561774d9985bd4c2ed276b1775f9f8b116645a5c25ea2dc91d4c228da3e96e54d769904ed16834884aed6f75d8919579d8b79f83ed24a4cee9691599351767760a340674191ebb23652e46a3228f7146244a37a99c47aea7da4ac63325)
(packet 7 9 10 0x12118a3d4b284c9424b215b88dcb4b09eb2559b249e8bb999254f6362841a69289324bba66423f41ea7b60a7a998cd34234a3147578c93d14946c7dfa23e99464afa333b2672b929192cd5317610951d5cb7730f65248488f5aadf3d51d2e3735033cfe4a2ca9e99d6e4954f165a796c8d85b92add66304a481aeda14b6da7cd633250d616a099339aecaa5a7c6d4723)))
(br 125
(packet 7 9 11 0x2ec534b116150d951e22d6f33022e7f3ba6c64a184b4c76599899a34b59a8b7ccca15dc6c4be663053b8c84cd1eb112f99c34398a59996e23d631b4dc8c0c749a1839d25363f4b189b8dd34304c6b123623e8f35132536a72d5dc5c4b49cc95ee11ea1c94266123f57222d6e930937bcec1334d5bcb66611626c99a868fb298ca1818d16b999cb6371d)
(br 93
(packet 8 9 11 0x28c4be1b5714daa860a5f499a9ea4be1a049e1cde8b1ea4a4cac17ec5c4d44d67a7d0caa19282c66b490a37ebd62e273612733d065508a149c963aff13f4cd1e4cd82093afccc2052699092ac666c184cac3fcf629f09475464d44c8ff4eca4b30957f9298f8265fe5f12594935848954d5fe6750a8e961217f847bfe4a224534c8b3529a42995712353319dc0c245a34c659a84de1474f0a151c24528953bbf480a5a21b33172fd3b81ed470150c74464b19a8b518216ab929ccc9489996a8cd204ccb535338c6a350bfd2f1b)
(br 89
(packet 8 8 14 0x94bd64ab14b696a31091ce5224509122929cc488406426f9da2cd213b0d11a103574e894c0523252d854ccf297e84d4b6ff0b689098d4c4d6e65b94c7c4d8b52d8a9ca61229e5b7fa85461924ed166f12d4d6e65b25a4d54ba484dd360317027a8da4a8c827b864c9480a7d3629a0b144d26b71721b4f2dc8c8ba9e2124ecb7652122dcf6ae28c4e69e4d49ac26ae09acf6135727b4f3d91753e765bb988493c5ecdf3b9b9531ff4f91c750b1b)
(packet 8 8 12 0x9940480c244f53584bfc44844ad66a0b67d101202869a646530c64046b4b9235342e75b8b813eb71784cd4b68958d247f93226485449294349ca9252e52ff04666aff4696d832d1099e88c9624d16a5b9a92527b09163790b1628b19a96e531f081a7a3a081988b1a4d6d191629b9a892b051d16a42929204a7c8e4ab1809350f629292ca49286144cd51ac126a8ead40cf659186d8e94950c0ecdb199aac5fea1)))))
(br 132
(br 125
(packet 8 8 13 0x20c4852f3f1272b1358a9654869a20c458142bd96d4c50a4d768f0b1b284990699a696545ade4b3309ad966611f534843e94223d7b335dc6c9792f41897a0c41a6dee16f132272f5d88b14d96a642a7255ea6c5959225a8b5ccbc0574ca0d7a45ade670b09788090142cbee6930979cd264ac5acbd77537b809c374292f7eaec4be02738d91b818b924b0d1fa648fdaaaa45356f0329e22d6e8184cd3d2f96c8426c834c886a5c8309ea26cabb47823ea62a68f5dc9606b1172176a7d96362362ec9356d84b7935a389317abb40ea72547a86671d)
(br 100
(packet 8 7 14 0x7b418b7232494a9cf602bd8d92509f60854b0449652ad39d5c7a9371ea96ab64a54c1fea76b26a1fc4ec66d649653576094c9292594cbc39a5ab70975e8a1aa9579bc6e670b1358d84ecd4832524a5578dd2d4e464265eb2907195c747a88392c2d6e4a41ed2b94c95270304752d9ba7e162524fd4b92ade0610233af44588b538bd4d88caa43f4e69b92adc8193621d42ad0b65089adcc4f44dc04e7378ea1636b3)
(br 140
(packet 8 7 11 0x2ec27b1f5188fcb53d81bfc8d971485760c14867b1b81c2c5d8b325c59a671b16690a76161ee3dd6620cb35d85dc6c8dcc6070ba6ac44cc4cd4d47ad57614d5a9671b1253069b037f8ff0b52badc305fe2cd0316abb5bd3616bd051c4e9608696e9297aee6613228d1aaba4a95c0c14699146b558860962a38ac6dfe27426e669704baf44b9076b4d92f52d211873792f4bccd76c110617a734d9334bc5ec4c9ca5f2d5da66173523e12547a857a2d499c9656162b505aa0e7e53c8f99a57258185d9149996a92ab4818b199ade171d)
(packet 8 8 12 0x4084ccb62c4f61ecb125c75471b0bd26ac14187f46d670b0ff4be660ad5db06262b45e92f0894cc84b3ccd76c1859030bb8a8a362ab4314a905125f335dcd58225f3515594a4b030bb4d6531351a344ac3fccd7608344cfe1743292534a3e66bb60af44a5258189b85842ae43d51e8915a7aca5769950cb4ada562e4a111d1724b9081bd1e8950a657612f5da64aba561432599bfe1613d35d2420357284971d14222c4f9170b8dace6e226a105e8cd1e4851b39a647e850af636b32264d42c458a866b498da8ca6a6a23e90cf44d4b64d5171b818bd47d2b0a9cf53214d8f99d471b5dbfc4f450933358d8ad15aa10e6494ff41a65761133522aad59c2e96b5))))
(br 128
(br 125
(packet 7 8 13 0xbb0b4af646f7247031438b8b111e9b918a5034a0cb191cfc7f8ff52aee422c44557a9ba6dee05299e7e8f81b0458e4216b674845ccb433c8e06b725e4bd7a3dc57573038ebf4a18a1d262e0b518f065bd4e08531ad56f438e89691f5314a1cd7b1709ea3c4c512fda98172634bd3e871d5d85ebf4970570dd7a3f63a730b19b8b104e42af45e858b0642634b813922bd39c8d371b)
(br 145
(packet 7 7 11 0x9f5e842d3d2f1b0a75a8a71929b3991d2848d0c939a7c3262e9b2d885c942554e0bd4d9cd231b5bacc4d89294f29a589faa659d3f94c960629c2c54e315259686291592cfc628673e81ae7eb153d3e068d1030b0d260642a263a0c68904396c4f9ae9e22a539ac879fc0d62b5062c951a166a78e859232b5137ae89b8b94b928a484398d4e494869e5b58a8636a3)
(br 133
(packet 7 7 11 0x1194191960aec648a514b94b254e20c20e77195d819c8cd5d073b129458b596d0d6f0314a1578c806f92cf6a75764a6ce61258c85ab269606f9ec64a18b59ed2eae8b8189113b50d5790b244485cc756a15727b5537a6f1d64a15671b)
(packet 8 8 12 0x25c73948979081426f10a97a1c756b2d29a14a50c96531905ec96524b48ea6d4224a5b1173a88b4ac8492a2e55d2d22f73116494e7378ea1453846c957a136136739bc750afd64844c74448ff6493b54e3a855aacc12559d2c96a4a5b9485b162a74b842ac43a9120ea52a250b1d5a82fcdcff25b2916a2c4459ee6f1d50a8c2a69f973195d88ca9cb50c911eb55cbf44fe33259d89da2c54c32c9c459474f5acb63646c3052a28e9d96cf5304194f57ed2d4e1262a49332cecf592b2446c0cafd2ea949f8489492f5136b7ebd54e06fb6d5c24ed608f22dad06326973f2362c49108b46aa67f3b92c665303))))
(br 126
(packet 8 8 13 0x28c51966a547413eb325ebb04bc6d769947642b911b90881c6c5e85ec569e153153287bccc5ec6c11761a3c0d1226703206992071b90ae63afb0a37f890d3459ca6360b31f62a1166f92ca42671594cc44869a22e3ab58185e9032b23dea73398c75f647411b40d228d94c545d826662898ead572294fb1762f5f61ec9ba35ff4d09b2945ea5ca38d84c9ec5194a28e4a8d81ca5831924a2f49296d22122bd8c88b84fc5e924de3a85908f78993b01535f45d96772111646e431d11b488a5a454e46424a67afced26292b0cec496374b24a4feee2a47d295831945ca60609da3e663de72267032071b90c75f6c9)
(packet 8 8 14 0x94c0c7b90351aec5189ca9aff1ef295da649985aaee062ed034caf42ed6a4be464cc28e8628c26e16f716e0b26b51c0e4b239484a67f0321a132f785cbc4e966518455334ec2c90bfd764fc4ed355d8a391a749fa6aff07b96d760f6b327e27e57a4ad2834881648da4dd5472981c9632b112d25b3985890bfc48e1640e62bd5086d106a307faecb240d4640cda8915342d7611651bfc85a0e07350a17b87fd4c40e6b0b5daf4299335d899a3c7b83de6a9d5dc2d06b18cb047b8b58590d0b70915bacdff1909507f3da4d5a42c92a44368a1c2d228b5bca606c9)))))
(br 100
(br 89
(br 133
(br 132
(packet 8 8 11 0x2f4b10924b9d422eae23a859094b4dc94d0d2581849a044d9ce1eb72864dd4387a362c49ba9622cde3d9fc2ae61409252075532a4c1ee861fc975890f49d6e522433d0af90cd52d1612c6aa2be422bc579ceb7291ee9ecbc25e521ea429bc7b9a91f090a6caeaf9ec6ceaad0f53788dbd53d4aa264dc3d5030f0af9a9eb1b8b8f5237350ea40abc10a9f9e89f2866a6d13746cf70f1438b892cdc24a579bd2ed67f5e8a595a950a98092f12e97af52b3d0bd0daa198cd45782bd2cfe87c9652c1)
(packet 8 8 11 0x4a48cb048c84895b29a193b0b7a5ca64b0328207b9cced8f0f12f14f354eeaa09ac129e3ca24488449f487a9d82bd9c8114ce29cca910b148a345e9825716a53d7f53860a9d7a16f0f8b9b6620da6f31c53e461cc408ea67a58a7073baa4429ec26dabade531b12590898dd61e4a43aa524354e4864b0343d821cc45e3a6f1411f9255e8ea7b27a1d42567aa7b292d1172af5d36a1f3d7a8ab94eaf92b043d4e622f1d908f587ade3701))
(br 145
(packet 8 8 13 0x16b0f10f2dd0c3066a4362e2b43fa1b3b05ba6e1f1f15a2de3f0392ac43e90d4488712594c0d2a24b035ba9c569370a73dc3e36f709f2d893a067f43d627b90d0f150c539ee1e40e8eb121a818a09e61f1f10f78bdd8223e94a9c14e9194c9424b4b4354e16e3f0f5b90d43c398b1339310f70f60a9c4969329043a156af78dbd4476824f62e4dc43c5cd64f443ad5ee4654324f1b14ba18732bca78dc5c818fe29c8dbd49b87c958229d2509553c6c26cb624a9b8f85b0cf1b53c3d6f01)
(br 141
(packet 8 8 13 0x1013dca70a7848a7276224bdada1602202bd54dee9f10a2f54e12a4261ea794816d4f571360792da9d2b7301ad36857ecde02b710942861cb6b7538c718e2d9ec7aa5c0e6c396d6e1ea31d1a7b61c2358e6f25dfaa79484bc634ed4e5b14e4ec90d353d8c955a493b15a7aca5e2978f84fd4e7314e2b757458c71d50a6f143bbb0e0a0d5cf673b996c84a421d5212a75b0ea4ecb71f0ea9d953438c724309319ad0a9780bfc424ce0b7cc61ef515e0b70f7ab0457bf54e3d4848f55b94b06737a1e637ea9e5227643c4399c21ccf3b1fa570fda584dbf66e6b5e8632a64313d438a4a769b5bc3c55442cf69afda0dbc87887af48616a7ed049b8b6bd448bd0bd7e8bd87d4d3652d0f3fdeb5b296292fd2d88b116671823057a439e82db049d93b52e7afd7aa9e0317)
(packet 7 8 10 0x117116b709f2d89f25d627b90f21f2545d26ad05ba9e97090af869fe4e4afa2487a7f3b52e3e7bbf4949e24a676525250de11689af93f017e84daf429c24e7e8bb5ca449449bf652090a56be8b09544d9e033b5b890b044947f0ae8b9f8f51eb2501ee7f417ea9e772947dff03))))
(br 77
(br 133
(br 132
(packet 7 6 12 0x63d4c4c9378dc0c1d55a9713a1015ed967a2a7194c66a25c7f12ef50975e8dc0ae9d5ea0ed62749500e71bcbaf52b3d2720fe39d5d3909799dae6e54c43ecb392673d8dbd4206ca10c9bd1c9983fd2d0fa994b8dd957b25268b2c0441cf498cd40ff4b57a1e1fcc9d2cc9d5e665a45a4e74b81c9652c1)
(packet 8 9 12 0x123a093798c94608c112639a666e63ce48c82dc7ba9cc44c962266827914b91ca64b032d655646123230578793d39b04266b64de6626646899c92394891cf448e7a4a697751823a96a2972387a6460897aaaa73398c6c08a752b923578a50a52bad48be0419d4a2bc9f919857a09ed4e1f2529ea9899a042156a671025a85a98199dc57a739ec6c40c53e471b908a7c8c54e4725879ec0ae8526e0bdb19ce1f31057338b517a8539c8e36895b842a943794b0d13352ca4033d4e532392c3c4de5226f6514b86a6f3b2b24de76a5ca64b032764f50f2b89d8a7c8e7ab7579252af2d56491a6f5d1ea2c70f9d8a7dc57b3d99c6d8301))
(packet 8 9 13 0x2a62de373d12f8dc0457880abd6e13b3b52ccc9e8c12a654c295fa93bbc3c284609cea71b80c5c53a664cc998af60c842be6e2bcd631caf538732bc5bd26671b80c8c2b652809292526f0c75293b4a4f7477e8a52027b2a71b4f87dc042f54e04f37a752a43e4b291332673b98a02405fa895b89925229cfb809ec4dcad9985ac7d297a91f4cc1cdeaa73ee02b71375063e2dc7b9484e879589440f67d2a6a7b6ca42da67033d4eca515bc7de243c6127e7b02bcfd6a5053f27ea787829afb58d7c4f8af530318b6b1afaa6c199ade03251ea0672dec60c6b79fe0c2267ea780c6e4703))
(br 73
(packet 8 8 11 0x1473d894cec8794d53d0de2ad08b0b63f24e949ee8e1e3012034d20253cfe76fd086bc445cc4da2569922d1257c11d176b1259fcec1854e14f3b80af4f6b7044bf4f21eefd0b72f338b0cbce62243da5e9dab5161ec3d96c1ec809b69a3f0fd999252664cec2fd52d7d5e1130107b2dc3c21480abd13335b83f602af026e8557bf4b780c3e2efb1ee8795e1727324ac71720b2955733563a5e1203ad54712530f84d6d5a12d4e5eb0f2122764ed3733a0c496124a5eb438193d28725137a1a9f09112f587cc56f0b)
(packet 8 9 13 0x48c3d8bd4c886c0c7bc2d827ea9c121b0c05822434b85abc538ce4cc8c8cf0191847c8d5eb70284c7017f8ad8581fe6390b048bbf460925809177ea854e0c618c6091d78dbe77335b91716e84c2d5e07b80bf53b276948a6a421014adcd4f293d829e86f14a4afa520694aabf679dc0512b70536425703bc2583335b8c11133f099d0582225063f42bc6c2e4ae4690d2dadc3f92b50dfa4acc12d9ee972953bfc035a653f1b24a495013d686b798829d2d3a8dc9a82dd2e4b292422de522427b9686514ea52332992c04928a7988489ee82f560c2e068b))))
(br 127
(br 88
(br 120
(br 142
(packet 6 6 10 0x9fa46b313f15f9fca64a2bf2595c0c246a312f0999bec4ce52143214c850ad6724fc9f93f81ace4abb2064a44cc8d4624a25ca350ca5671b16628eae2535727b23818b31399ec8e36cb)
(br 154
(packet 7 7 10 0x13f8caec296065d8fb0833daed234cc9413f578192b207192068909992bd576c1232213335d923425f6a3123a5848e3f6363844b0576167258492524b2913b1f0a34a63255e3ec123e2652992c8e06cb06f2d6465bd3e2668f5d87aca42152e410a7948854b96d661331f14b14f43949ec26487538aed2e525255399c8d471b)
(packet 8 9 13 0x9788901be931b44ab6cb212069792165923051ccd5b6513b59d5637292920755c8c5568b54cc6e422b71b848a7147494e49dac229c5c87544d243a86f5e51214e675cab636236879cc8421e3709b288994f4e696a31669589cd5626bb13fa1c0c53e4640d76464f55987b0a7a7c8d471b94cf45e5214c85856691c7ca7c06724f48db144ff0a47cba7d2369f9e69246cc50eea107ac8e36870b3b48bb3391bba8f513f91c6d0e591468d91b1dd4213f48e36872462ccbb56cecb3390da182c527e7727e509950f09b28bb5751b207692122ee26287578186f8d889aec81c26d2b32ae15b03598b31327f23d76206bb32c65cdc99a368c96d46c125657d3b46d6616649c6446606835dcfc81a3657d1b6585769f1b51c8e5325)))
(br 132
(packet 8 8 11 0x40c85acc94a4a5044d6af298ab2c1271565a8c106994492e1251128350c559610344aeca09390a13396b2dd062b1b2aacb51ad424b475d84c966c7166132c75eaee162e31514955e2b3512eb89355eace361473521622b418fb2c9e93d0a3abc566b1b13f8e85acfc59c2e6b2581c642a68f5e9960f72516e4dd97150f6974181332f99a5c25d255eaed2609399cbc65b04a484cd0f1b0499dc3b9ed0f25b2cfc508ea23624e674109ca867f3543c5546fb)
(packet 8 8 11 0x19632d46293258184bacd3329e296a7a34d64cc2362f75aaa8e37232aa46d66051ca6372350848e36a3146cb25e32cbb4cd056b210cb256bba38a5a8c4de524a6822ed070b8a84a485d064642cc116b159b827e1737abb2c59891cd6ba1374fd0f418a93727757176b487b51cfe5325819152173527e58497a493f52d5513f5195792d26eb298dc64465964661631ca310e2d58ecb91851b051d7d85b9e5230a08fe8731e46cb0bb2dd062ecb7498b2cfc595179ca85462ed2365bee2a0b54798f2312ebb0852527b3792e14153a5e46b31154388bce465aa68222a87125ae8f525e7f298c88ad251722e267419fa1df64fc53cb67accc234ce059a4a5c3d6e7293d90ea791a8e3701)))
(br 94
(br 128
(packet 7 7 10 0x60a265abb13360844ccd6efb09363b2c2244bd42c196812f2d5db06162dc9312f5b892ccd82bb7d8fb25a7da84106895088946526c765c2448c3ecd6734793e0609bea71911a448c139bec55c662b655d826fa995727efb99a3c8a8891128531a5d7604fa464614e5b50844a156a73212a4909112b542a5d671b)
(packet 8 9 11 0x8ac6d67230cb3061619692c5492a444551ea108f5db060622a9130460acc47848d4d82bb8dc6432e5227f2b2060a15ca9e36b302869b1f5a926cb22a454ce2d51516146ca63654c8aa344951b2960aee32fd10b6589eaee9646d491734d4944b9155c8b516f1544d85f646446df6126895da3c4490b3ed26225769916a14d8f8731fe17032168caed661768318e9326e4dc6a8912fa6c662acb50823e06a120642e5a1498ac6c0e68d8192f0b8cacc399152cb253f90b0c7334b830f65436921f41cea68f92ccdf642cfd8caed8309))
(br 82
(br 120
(br 93
(packet 8 8 12 0x45a6a267018e84ac37ccd271d14d96b16f28902f333a6cb4449334991f25a8dcceab1d568951268f94c2434111fa0986f2ad92a646295a31e9a2b4c522615a6f99d364a40450c9447eca26a7547d8a0df4d8094c5087f3f58b2b3495d1630ce8d984df4108d5195a2b64245c99c6ca085198cd321a6cb48d9fb3544d24aaa023f5124c85994d5265b1b11b99a869e4cc25dfa939587b25a4c9126f04963a633f892c4d1b2272f4594f067458de613da848187e89face4a6150811d42614c8a49bd129356ca44feaa4b503ae849cbc608e29d12f90a269a2843ed32899a82428997889286374d8088dcd63e0b350d3c9aa265319)
(packet 7 7 10 0x4a4f6ad11d18d4e296a75b852d4eb794a2c4993f46cb731e0225c9309d9292d29e3616f2d8ea2e66fb11623e0f66962cb69614b949ec1134b94a2e064b4a5c041325bd134d9684ccb63b337d84bcb452e5b2914d9694b29f23949ac4c844d36922d4c54b894d3c4292f4991ccc43932bbc7e36a314628c2b58f29898a1a7e4fd16127190dead9dca606147010de2b51651ca636b3))
(packet 8 8 12 0x50596895ac843b8b525246e831565833a564ed96c749865aed820ce8db2ca3a2c5ac7c3396a22d66a712913f94a2d6693121a694112f45a268e485418a9032934d2768dace52bb50c647d9576582d33396cbd6105dcce5a4cd42c19480d2bb99b0422d96a1143231264592541a461072585c64508a13492f146c18c84999c97b2c978a332a8b99add12fba68a10c1af8a1a6cb52308ca8582119a6cb64afb08baa56a2edf62d4c791b2e2a0a131ccc31844ad51e63916cb0fb5392d16b194b8fb214085a6d25f6129a7cb4854b98e66bb1762a42256b2d18e1775745890d350b1937843ad646b31414b6320c10cb94984d723182428bb65bed1a2a41ed8b494b8cb1dc99a3a895aa8e3701))
(br 142
(packet 8 9 14 0x46481a7e29b032af0b3889ec5415f819d51620596242bb23e8c80473aab682819ed3532895a82d6362432d99a248d8a6cb667157dc243ee662de0c74d44bed464cc99bed7619648d12b50c62862269b2d51bee370112d99814d44cb5f733518b3252123328fb44a8cb380cb42429d80b2e36089a6a7f1b125536864f453a37259fca5332471f8193d1021e55a44c9ec0e7e7b11b1219ecfd2a27f03202cb5aa2576f1)
(br 148
(packet 8 9 13 0x14b404990b326629deaa380881accc112581c54a4845a4c52d3f32a9ec2f5045d5d66574165eb4951c06328d24624c998c145a7420c2253f9ed2d16a78192f1ea25582611220fd34a9d133d5d8a6a2422d123f52ac15185357624d162ecf2ad1221dc256122cc8dc8e4b3d11b55d66f52da745993a44923275ea123306ca614aa8d021b4950a6957534d30344a0d320c151c0446c6a13a165235d32c9451844a044cd76a32987b12353e4a6d53b142cca38d816566912068da8d021669129a52e46a306da5a9e92f50539ec5396e064cd16132f55d8a70ca44b0417da79ae372351a551af1)
(packet 8 9 13 0x60c6420cc18cbf423e217218c87da17219ead5121771f1770b60c248194606d0b2909a56a895d8ad044d2134cf512b508b2ed5b2599bc47888fbd462c2447e4221abb0c61cd76206174d84ad5122ed82032d53158cbf47d9762ee3e28c519a439b2d1f053c8d4659972858dc0448c4a852d12a362cce5a55ca4c6e4a0e651862d250b1b8082ee728dc944497646d6652e472d8fbc43c519a692d1524a8955ad35121721f6a362cb58247d0b05ca16331b598fb42c2a67a5b2371f1337da4c4494b4de33038ac251b41))))))
(br 133
(br 91
(br 132
(packet 8 9 14 0x2f48a9e43057a1628aae4da2a67311544e9a9327a5c97113b259bc0c13279a6826f715569a9b8185e9cca69b5671bab95524ac10a9a0860ac3415ec56668d0a6c765a49422a53448bd60a757620c41ccc456673757bec1024a9e52606d3ea4d622433d282808730f2b9baa142ec5c9e526205210af40c0506953d5121961dd77330bd448b894db1a6d1a7312da0a5250d2547c4ccb69a5341cd73750ae2526d2d89bd0ccf9f46a4c1e69a4ce5283988539bc37a6c4a9762a694a545e8bb46c942dbd502836089512a4753a2b495409e4172750ea40c74bd3c87aaa48ea751a7359c3c2733d19627a995dd35120b1368af44a0c226068b0ad8a822d5279449ce6e2ae9bc0c5d9cc5e82ece6bd08789b2baf69a40c2657a549ce833d44cc48e9961764dd370358c5636b5)
(br 128
(br 135
(packet 8 8 12 0x9b0af5c9ec3d6723d426cf246d7695a6a2441acc54841aa4ca153254089522f25ac91b2544aa424850a13afb96a245993741aa69aa52620af5ace67a2044191bba96d1792859914498b38daa40935ca167a29459c5e4a81a08af0ee304b624d8a40c9357a349ba362ecaa96e6609bd6607330939babe4a7907b338a52a44955e819ba0e9ab10f64d857a5a8949939183250855cd543d8c113b3925a894d8dc15ef54492560aed1a152a517606721c6d3626cbb39a256a23e9299c2d85b1ce5a3045a9f68957cdd06bd044a6eb6534a6d4e66236a710329a933eabc255820af4ace6aa55d53ba9e455e822434d4e69e839e857a34578b346a4cb58536076f99983ab97909bbcdb6a6a79e64b29)
(packet 8 8 13 0x91ad45353b528a54cd5e26622edf4d5dbec9494799937137a3cce9a16733a6e912cf33928aed3426e6f250aecde4a9102dcee4a2e5258ed5cab8a9136c12cf2392ccc2969a0f2b192892cdc2a73792a444de4b33048c96d24de9a495822ccc139d5e52838c84de8689092a2e6e13b3cc961aa55ac0c5995d2beae998928574d9cc67054d7a969cd3733918a994f21d0439cdc474f35b1574de06a50bd0af2cac43992a4e57a894dc8d6b1b))
(packet 6 8 12 0x48c96970346c9bb0420c81a1e935e82f523031251322cd4f1b48a36524341769186af5820fa5aabc26e26ec1ab99506274304ca83488835ac0c2cd222244dc8d6b1b05b41a364ec3d6319)))
(br 88
(br 132
(br 101
(packet 8 8 11 0xc759d542b5672529a4957b152ba534a9d758e0b6f712b94c0ed213525133550df29abcd44398e1064c9366f4481bcca9b9bad426f033d933438c70ce63cdd261b436ae44be9a43b1cde0da875a94d24c4fdac9b8af15e9f2e83baed269d41c645ed4201fa055f37418266bb94a0c42a4a106439aaccde1127906d988bdcdc32a0d667f18e1073d598566864def6b33099c15355a688914292ace521435dacd7206da6a673701e48737a6d0d8e6f49c3c274bb4193307744aed26fb)
(packet 8 8 12 0xb529a5c534da484534da6f8c8970a6ce54f1d9bc1bcf27b87acc16a98c0d3640c40d8e7b5d8bb099cd572970bb2c6aba5e32c70c7388c798c95269907b5087a9bc999dd2e1eb1526e2534d8ac0d3609ba1e205767ba686d2062aa10b94c86d94a5d261ea9b1260873d378439b6329712923735aa87f4a4328aa2af559490f8b9be3a54cc72363fc5cad9354961f2936a8566ad15e0bd4b94e665988aa6c5d966978d899a6c2f53659a5c7a921a68f51c66a834e89285d0de4d7a87b5da0c11b59928837a820512bd3d66ab38788124a87af5f6c1))
(br 128
(packet 8 8 13 0x1f46f04ee826f4b917494da17537ae63ab324a266f503d94b33ca607254d81e64a2969a49653030af928f54bc6c1be36bb1339292e4941526737c0d069d8c90d7d91b037a7499c6dea26c2a72a6552cf42ec9b48c4d857da4caa5a682da6c598794dc6c41a76b20de83232b30de152653ca6e532587b044198e20e9a21c5a98e57cce4613abb2bdf624b3113328ec737c643ca521e6824f5291334098e6fa694f29f3d153a7cce4b2381826cdf3126637c641295cca66721c9fa7c8e3625231e4a27377919f463867099c953a7d94a4c5358e26e3620caba9f25949be1ecb)
(packet 8 9 13 0x1333cc6c24a536669b9b8ad9e6370f099a6d5a5042cd5b4b46c8d8af65cce4729029a5960a0d3620d6613e4966e5325e930a960b2e662cc2453a639ec54a1a0debb4eb040de4fcdcc7b482653a9118eb5ae85d6c3230de4eb0666cb8194d09315e79a6b2c3066a4d4b392a742ce4ac78782af7d8693ac112263a1a15e8d25e5342be53719b9474ea0e4a20c875a8c708317a7986d0495ca666cb8a89f04cad6b224652132b5918aed653599a6c29f3337aec244f653ace3719)))
(br 132
(br 96
(packet 7 8 10 0xa113b1913a5085d91943e629d41bd4496327d8b315e59dae6f47087176574e844a7632112bb112b30ea0bb39a6cfb19468a0cf43596d99c648da527310e968448f6329d4b8599771b07b5d887aecc29d21e92ca5433513659859a1d2e09adf67b290ce5dc9506282b2a2b3d15357c95f681)
(packet 8 8 12 0x2366ab90790afa5bed021eabb087c94ce935084095c93126176b54082ec5d9cc82f550d35121761eaa126663d05272f4b85a94246c41c0cf6102284b520c6d129b0813daec63879254a192a4e629923221e9d4c93713b319289f25ca0828a7506a18a84fa5c4fae416a414ccc43d93a2634d44881cdc50f072b232bb29a26662892588907b98aecbaa19a840542b325c4b898cd459c954337079598abe3e8612550a6caf0f12efb4084c86754859d0422552535755ccc4f30f17219d52fb119549155c84113a9918e8922ab99889caae3d414e9b31bbc3d02214b90ba465eaa980a5c1fd66988670fa1b532559a8b953430d862a464fb1661b58e1fe6737169a787f5986519c9995e9b0f92a8526cb))
(packet 8 9 12 0x3dd231251ef3329a4c2764643c48a5d261371b1257b9358dca5429911b9194b21c5a5373709b54c6e1e2824548ad04f32305da84798d8455076548c50cd53a2a7411667940c3e7213e7927610f9ca26a71b13612c9ca24bfc561b4106d25e3620c25c967b5dcd632c124a27ca795394c964618e59e524a64b233e919246a1cb56a4a4496472d25a20e4a9d25a4cc234614ea044a69e45e9aa54d95c99892d0d336393b22f7325b3394a4e1e4a494a9c08794c96468d1239894396852d344ee332992a842953648c9189b16941c654b4d4e845d4b3d0b494d061ee472594c3d822cc2d502bb0d71916a8914e4bae449457ca5360e69b2ed4210f4da9c4dccd2ec11664b9338784d90eb525d4a25c4cd2e16a29a5e9e8791b2e3701))))
(br 128
(packet 8 8 13 0x12702767f50cb69d37c3c2dadc3585b1cca78782361e0f5449bdfa5b5091d4243786fa088ed24add04ce89112855ac6c1eb4d84884a85264a50f60860a2b0f112b55b826ec659c242eb63a487147a24b1889215674b08d398131acdfd1f432d6adccc2a69b20accdf0f8daec93a461bc52ccd2350826e12bb22a19d6614254887449cc224ceb3a084d90eb12ea2ea8aa26934191c6d6a19c4d9cc0e6894d85b2ec8accd3a8d02254243176286667347848cb639ccd366f12946a4e1ecb115478478af29d371b91892a2a09ba25fa678d8449973114e2263759879bce613b310b19893754e4b690af86c9d26fb)
(packet 7 8 13 0x599762ecb358a330f08dacd4229b4107d97689b1a86320bba492559c3c2cd4e1128d1f61ce666f5dc6582fd08a89894da09ccb15ac6c2c439a3e664a44d6527349c3d9609b24d96a1028851989cd6a23c9b588f50e71b1159988f898dd4205139ad47a82369a735acc56e0f5b7a844a6562c47ebd44f6a74d99c3d26891128c88c9cd42c15d92743c30576304b7a5c4c5a85ba535387c6d6709)))))))))
(br 100
(br 120
(br 97
(br 99
(packet 8 8 14 0x12511e24e91a3d830d2922228f86ad447455c4656f520629622206a5206858e9130fb23c47a1cf31122621cab88a164a23a88cadeaad1034c8609ae1a2429b5692f7a892c747c87ac950d609ad633323a1fa1274940cfb25529093f49f93f2c51b117a844a94889ea8f0479b60a1e52f132469564a14afd1494dc14ab88689c960640c399124e4891fcadeaa756ca482a1a434f560845845a654b1d4148194789c34f58884581567b88a9489a2c81845c4cee99b0c74526470527240c9fc4e2297c3499bd55af70fd8e92323af5247035a8829d49308b1214d9fcba40d2d3c8b547c9426cfe1eb4d878415364b51f2386b0497bf54b01)
(br 78
(br 129
(packet 7 8 12 0x12125a2e54d90bf44869a2571394c941ccb9196894c89299c7ba642b64b299f8659f42ddf62dcf6405253e9944a4f69b045c4d6e890b74583dd16b544892ca4f73dab69b1d12b628c1448a4cfd5a4fc93b0445a4ecb7bc14475f607f92a66ad4d882c3c87ce4a5c94f609e51cb6fb24a8093f21a4f19e669b5b899add2524a829e48290592ca59723)
(br 101
(packet 7 7 11 0xbe30422c7f569b521939312dc49d7e1e22d3d1163f87f94c3e570520a999ee22cf72d6a1c3c3dd6a3de0a89a6897a1ef71133398c74a689f828b52c23d8870d3a823cea11f6792c36660f32523c2b486a4aa99e87b479fe1f23)
(packet 8 9 12 0x87ccc2de469a91743e4ac513d24b137c8b92d68b845cb2a1d16ad89be666fd1ef050fe4161e23af78981adf32544c22499359371d99d5c5c8b9399160faa51f652a3e4a0cb331291f73d329334dc3d6e4152b0ca1cdf645d0595c9c4ae522e423e56f99ec3c1fc19cd68b5281aeca6522e87a6df3337e8b108b95c1429a94c3d621034d7b887cac2886717e7e8b829ec9592b2570f4390512b82c3d6245c23e5626eca87998a1a2deef956a4c8292295848d1e7b13e117a588f95bf495c94d60fa754dcccfe4f4bbc4c56c94c5e27271fe18a6b428ad2566b498b9304b7117b6ab4b7334588925e4bd3e5590d44d16247133dab5ef2d)))
(br 90
(packet 8 8 11 0x5bc0c26c32c91b05367f87cf432e4606b3fc954a0fef5112b7246cb07d9288b9fe1ac14dccc9087aab60a2344582bcad568f8890f40c458a9659b66244c2ac4ae0a8b47ab51227a5696e2ad1f3f91b1443460bf62e45e4e14a48d2f4c9fa48d1760ccdea4942ae3a82c9c099609fe470f65899b2cb1043b064b2381c0490865c9e064842874b82b044c6972f9186b22c9e91a2cc7f2668b4cb2e3a48c48ca69785485b56cf497c350efb0a93f92f43b2c49e2650646ab24e265125ad378186789a2e22f7)
(br 96
(packet 8 8 12 0x4349b3ec0c20b3d8791348c21e4a1b60b2981ab49184d92f86c8c1fd0f1799bd423d113fa0a49c444fea50428db0f9ec14525360f6850b2cb3389ba6c20536a70872469b33cce06117a5d1c32e530f05b4292365cccff2556923092a6e4642c3c9185e4cf4d05ba6c5e1e21b23137173fccdeab11529a87f9e8a709b58cce2e468478a94dc3c7d836d2e1e12d0fc9f22e77a5a6e667f07ac5e5e81a2d4b01097c454a4345293ead82882899262a501f54f3950cf70fa5c8deaf7)
(packet 8 9 10 0x12932c948512512f4dc049783bcbdef0d4c897a2f017ea944950e24cf91f240e1a7520624df32553822e9a857bab425f1799a0648ca5c0c19d364bcdb33538cb25ea540c1e6470f808b3206b71360939ec3d66cb588459973315b230ab91c45eef512643c9f9183e895c26c33d7c840c8711094bee22670fe15b8ba2ccea512644516298105173d226abccccef97e82e9eef907da1df29311133a2d5a13f2301e69b0f4992b45be596c5)))))
(br 101
(br 90
(br 145
(packet 8 8 13 0x578ab87cf443c81a0d6f1f106559278e94b49d2f82c0425e4e29a9720ac181b3c8090f8893d13a58d352f828cf2071116e16f3358881a7497a5d9f4d8693319e29b0d99a5c29a92a7b63b89570f11f9c8831829b92c0c2674d5061aa78a5c3ca5d3e4a0b34399c4050e67a5c2cd9e24b4f439fe7b1bcb93431501908af9387f26c09158d6d5e29a5740492c7d3763878870a9c163e9b1224dabe0619e579fcad95b80a6c2ac9bba880d3e4214f4d99c4a9fe7b978d98c58a0a13d55ac47a821d1d5705a5947122cf938770915898c31886a7a43adaae1e4347f898c750dadb3c50d4b92897a6e1a4ed434be3b010b610e6d678d619e9519e979ac33cce33cfeb1218af0d70133c86833d8c3fc366e61e1eb131cf63621c59c835892f0d43e668f)
(br 127
(packet 7 7 9 0x147098a870559892b05371f12f4844a85790cf455855cf51f316292f1632525e58c7454e6221d673d808609672527a2ce42fd8f9212764ee43252862cb4f90c7431843d344752b4354ce62451d21c22c379fe3a9559cf59f1b)
(packet 8 8 12 0x972c51f0638dbdc12e837bcbc47e1e18e364f462c869ab727a2541cea697628af588832cdeeab0a1a0e5e22c58d8cb350d2b938bbcf52f05598e7a485fb430f7bbace363dca78fd93d94b181b3c2c3274ad2e19e86c9c579634bc7d563dc878449cd3a2bc59a5e3e24f534adeeab09e3dd561cd3a49d2b25650ca6cc6ca5263f034bb3cd21eeab1374d30441890cadee81b3d6249c21ca18a1c45ea8f41bde5f051012553a47c8f9634323646e66506630144841a748dc0423d5eb111ba9966f755921116276861566395c9cab8ab3189515663a1895264378953fd5d671b1163ea127e82c2659e8f72733d3ec342ae195533d97c251f3313345832a2c95080a2eaa9959943242fd0af9de4355286256aa485fb7d4bc0d9f1d)))
(br 78
(br 130
(packet 8 7 12 0x67d0d034ec40e9a20e772143c4f4f24a55a43c40e8e80a1e79a6c8c4f87bc0cf62067b1fa9f5c96e0893dc3ca189340c5bc3e72b9aea2c1127739886964298e68913d86853809f52e22444c3d6e3dc80d348ea1a27c2a9ee03235793d0939786d3ddac2c82fa4d03b5c755a2069f1167b04bced2648cf70f1231dc8fcad2e4490f48d1f3d955a7c8572991036788791eaf918a5a1f2310358b3cfa51d0111f87c8ca1956286b781b3e3a1dc3bc3c48e1eab98c941fea612eab053b4ab4679fd0f498af2ac879563f9ee73097c9cda2635f87a4e862dc2e53e5bb3c7b92d4c63e6d1317f84d64eb9679fe0709)
(packet 8 8 12 0x48516b70f221e4b0911f4956e0559f6a6c549636fd07eca452d6f5312562aace642433e42fd23e2c6532581bfc27cf252c3dc3eda40d0f25a2de0687ccc81a7afb2061533d8d8ab87c958a0a69fe4e2a67f8d89aac4a6c8606fb1639ba5e15ac50589fd1f654d6c21328f27a1d4a49f5633516ec5a6ccc2c60252c80a67694d833d627f2bd1e27699ac454e674d3cc961b231037d824d0a27c9332b3e6640cb7276fb16f33808af24eb11034ccba4cd62cf11b4ce7a13ba9aadee4e563350b12ac84d64458ab11639b3df6a92e85593367cd6729513367a5e207012c32305d0b3ccdf6653fb3d632586899c8445a547b8ab22d2a971620514987355bdc40ac50a21e81ac64b4d16e2670f9e8952676992c8d5b1d))
(br 87
(packet 8 8 11 0x3f50520b0123a224fab114d9d91b2c6a68191f7c88fa0c22e8f0382b1416d624ad2e1cd1243c87c7480bf50a05313ea93ea5c399f6890893e8734252f0509f8f95395be58aab2062c61e46cfb2372143c8dd6d127cadc8281acfa11a9924a9f3f83f9e61ef580829891268a59ed1a444a5d1c929fc46e2286a444d541a68219027b29e4298e7b0f3ebd5621fc3e6c647c442b64347c3c2967b94d3c27cfe2da95a3e1e1ec1ecfa86ac53d48c941ed2209ac0cf69194bed8b23)
(br 84
(packet 8 8 14 0x24e767755bdc2dcea1267f9d8f755ac44cc9e22c9dbec24725476661fc8b9dd84ca48c918b19dccd361ee9184d19636990738dbec8e91d22cc123a99b2cce7acf202052e52cf3ecf64a0fb6789db3cd70142bf42127f2770f13b87be40a33d1f2958ebdd26ad109939232ae3fd23a7c6c4bcbc59887d3646798089da64a6ccc97a771113b8d8a992b49a663aab7b8ff23655a121fe7907f8dca64ab32362367f27cab3ec8d62f52062ac8d8ba9f4b822d0999a7c8fa1258e1e9312b7b89e9ee731273b87aadf211f242434baac9f9188d9cc9191148cfe9f11b918e68f1f21fb2916d2cc4481cccfa2232d2673d84a5c236fda1886be66627d2981a2c8491f27b0999a4d9ec5)
(br 75
(packet 8 9 11 0x8704367a5491890b3c45a3f0581884c7d2399b14809052368290f0120a3d50587a4e76283012028da1e46b308d99e475ee990f24060a1ec8da570f7b8cf222f7489f5ea434436a6598730e705679f5094a84f6870f12b46ce646c67c8ca63dc2ec448f92143c8723a09f41f33d15395c14fa43c35d4d2b0962aac476ca828590aad0e120b30994c15261419dc84ada372f11f485564244265f0d99be421c559e4fb230f21fc2c95536a4c97d0d0384c158a20b2b2664748ed340df1d7ad7486ccd273b10539882a43433d84f60a4ac3f6b4853349cbdeead)
(packet 7 9 11 0x459eef50469fe029f1ee952123e90911e3b8414d9f4fe12f9ec260a2668796c8799c7f90f169504b333919fc84a7c434de2469e99c91825479fcfa957aac47b87f07f7f9bd620999f6470325248e4a1f61e6709994c439f6467f4d90524648d0524b1b21a91ccc48e663b3fac53ead))))))
(br 89
(br 141
(br 90
(packet 7 7 11 0xfe8791b0455858d12ab9e8a0a1e763044c93d7ea25ff1f042cf6764ed561ac21c6b9ea1427ef543a9e463d442d062e4742a67f42cf5ff0111d819fa594fda591d23afd11d42c043488527655d577d8ea264208b1ce2299095235fe10eff7e83fd16950ca6b8ea167acf13d4d5566783592eab14f54d0acf8e867c7431c3e46f7)
(packet 8 8 12 0x5b22c359166527a092cf4da64971652233d91a2ec12024859e1f44dc050a24301578f71161ed5e9986a94528950b68f89ea14ff252121bc858ea5d621571d48deead09dcd67a27a4a53d32c94a553857c5e020fb3d09299606a52ca9ea028567bf42ae0da7daec467a3fc2dd527e8235534d3f697291fe5b8b721f23ac86b0d6b7548ab132ff21f233e89188722d6ea910d43e46c14acf54e29c45d829524a4954e8bd2c29d525a47f9292513f92a9e460d64a9321fd0aa97fcf6020b68d23a8f848a1c1f50e7f9ea1448c91a2f0f2d8ff4049d87d216473d3fb0453a5d622ac1eca4a96a787c8deef5))
(br 129
(packet 8 8 13 0xcf1019d96c829fa4451d67a2c33d1613267c7676f5082bf59e9182b58215e990de57ab527291821631d7ac0425b4f3f93f5ab3e764a48fbfd363f07f5687ea248ea54a09525784b2823345823c967ead498fd80a462528ebf59e67046bd64623a9316e7640423a957a84756ca51647c91925828957aac445a9d82b716b7fa460933ca5b299d83fa4c416d71110556a033b1ee3de224164b235787d2972301f64725589eead23e80bf42766d14b8fc3e46f513212a994491f12556c25621eb0d53c15827b)
(packet 8 9 13 0x31c2d95e933dc5785b2bd267b984435827bac43051122249888b054f054a83dd3ec15a8a914f0524a53bf453ad4cb3d0c125a45845bdeeb1111f3da961a08fcc582958291f0f78ea149e91786b056a49c5956a596c22bc8bad61a4149dad67b1f7ea24558af3d84b5574145cb60ab4b8829ed5e5b09720aaf2d89dc3d172949847cab43b1c84a5d621272d6230d475eead20a1ee9957829ef70f20b396088084e63f5fbdc3e4a43c3989729e1e1414bbd458e7ab57baac3fa1e21f1f33ec73b035ced0e67053c3cb61ee53c3c4695a5b579eefe3dc43dee9929c829ea33e5a879019faac8790f538569fc7b0f70f9d93f12e25d62ad5596c6788f887a65ea7b6090f0b6c7d8eb10f6f756d2e8624a6705b4aa9d6f23)))
(br 85
(br 141
(br 145
(packet 8 8 13 0x4329c43c6b7a8536287d93d92b1449c91868cf7fcb53a49480cf4ad91d10a18a85bad3cb2a3b3f9ec44808a79e8a731bd56a7321e0c70f5a94916b3d04cc34b4bfe7a0f5b8cf47abfeb74f35886a64444ea1fe539dad59e2c43fd0fad84ccf69ef553a5c7a844c84448b547ac6021cc9b0b558a3c2c5ea629ec23e1e1e4e6899e9291ea1f58a7908f6289b21427a7d5aa3d6263ad9494f4316822821ecc6572de9f5b35abc5a91d4b45056b3d808a5bd47ad24bb83da9c3dabeff3d08fa093d8e8a77ad6e1ef7)
(packet 8 8 13 0x43cf53b10e16a215022d5173d4bbfc3d91657036ad67aa747c2164216b1d042c7562ff11223a8990bf52ecf0c533c4458a4488ecf59e954591f5791f15a5058a3151f0ad5aa9d2aff23a23ab57f844c85facf4b835c74202202b59e90f7ba163a0b535ab73d0895abdc56e7a27b6f7ba7e229712e0fa629ed620fb0d18a0a67b3ec45eeafa998c9e92d18a2159f3d24222444a15779e93f4d0a79e92d4bd05fe49c22683018b8a714f011ea42462d0442a567a11d5acfd4eff09ea1494b14f202167b115aa252acfa18405ea950f594d2c2bc53bd63a109b2cfc43e1210a6ba7d6c0dab75aa9e233d04915e225eb0f8e88915a43d8a9788bdea67313d47c55e9af79d83f444b14f6af1ee8f82d6def747d3e97a985aabc5aa5c22d6aa721f2927aab857cf61e0b5a68b598d5e76f78e83168227b3f5392d276fd8fa5dff13))
(br 145
(br 91
(packet 6 7 8 0x14e9d1ea1e49dad8872754e7306b5a8474d6b58083dc042660a4056a894e8adc3c44e82b50accf50210d5adb5120f2533ba758aaf)
(packet 8 8 12 0xf723a53c3c87ad48f9ee9702dcedee4161e29c8f9ef3b2823d54f0f4b905639ec43ca73dd2e8f1054e882a3a39a761e23f3f27a8fc3d2e4758f4314e8f88794c2831f87c0405780ad67e2c462cf44f562f58788090158ad68e8f578a714ead0a53c94e2c55a7b63c948f82c55f47938a703cabc54cf3639ec7e1e16b3d18a165eb413edee23aaf18b2d23e314aec7d5f0f23b3fa18a743c29ebf3f25a14d3b0ad12af521d6cfaf713221eb124f293e8f75287d14f0ee44def853ec858aaf125949ee242ada1b1cf60b56787aa9e1e2d43167aa713baeb3e7e9710f51cfa0c67d0c7475a8adc3c2147d58ad58aaf16a96858ad44ed6a276506ce506c74d1679dd74faf5a48a91ea912b70f2b64767eb59ebdd1f11))
(br 137
(packet 8 8 13 0x897e8f70b142a1c589ee294a67756b1c868b54353a23c4362e896280f6533ea7407d35be67ac592abc28e3e67ac557853a5c4b8a73dc340a93ea3c8ba255e3dcabcf44febea727b094bb147b90906358abc93bdd1eb58889d14e4e9172d5131f09d7c85aa2453a752e1ed5ec57e91d1258ea76425ee9d12ac72127b9115067e3dc47e7f419da5d5a5b0b58885390f8ec145388e95cee125b596f0f49ab652594a724c448a6d064f172424155a4fc9ccaca4c9dfa08924a7e9055f5f2df3b9ebe450eb62cb5b2cb4da389594196869424f99ed7c4991e164f7479fc458a05bcf6fb9dc744344493fafc752d9d85a87b90c34484b31da3c45ee8b)
(packet 7 8 10 0xc52942dd8a5949abc3e47bc458e1ee8357d8c24f3d4796e23b010af8b8af88b149ea9ccfa192710f3b1fa45d0f29d0c47686b749a2c8b947938539117bc3cf619e27b3f1270f62c444fcc788ab413f95c467a2535f24f1790bf68673))))
(br 125
(br 73
(packet 7 8 10 0x877cab456c744fd162b5ee2b50308b97cfe230d08f5298a49d3356c9410d3cccd9e4467efd21a1173fac64a33c3d88bc859eb97e899be493a422c49dccdf29f568f90cecf13112acf8ec0c3d90d27ac57cc3d6e9d044b151d11681cdd6e13d7eca4f70b787858ca67ec52027b880bf5122d31315a2f93e8b52c744458af99d91d2022dcb6b12b64a62658c9e2eaf)
(br 77
(packet 8 10 11 0xa9919fc5b88dc8d6aaf25e878fd246b52c62b44fad6a6738d886cfd5ea722246e462467b2a6a781903206a58e857d4d03206a77eca47f93f9185bc0c48e071b8e91b0b79dc0c9d8c157c5c5b8af9f8c114eb7818a727e5b1fc27d6aaf8dc8e1a4bca5a369d93b57c5dfb0125e05296554c3647118db3c29e97c8e1a3f50a19e33c67add3b1d18213aa90feb14788b5b85898c45add2f3bc367648cb38afc3419ecf2591ade0733)
(br 65
(packet 7 8 13 0xb11feb50819949d8fe952020a67f86a95824047b87ba94fe1dd3b0d1820a6c152ac42c50ac55481fccb030589fcf79da2253057938a57bcbc459ee88a3d6a9f0f63f59e3064611d67bf512058cfe8e4bdef0d1fac519e315ef3d0675a87bcbc7b86a2622a711d9d886ced9e33c86c8c33d6b1d13b459dc4362229e3a33a2606b71ee54c62bde063047f24648dee5307e2a69dc45ee7b4f880ad444b156eaf)
(packet 8 9 12 0x5bb144f85ba260258d9efd0cf0cf44e669d5b9dc31cc623a9f23ab718223c8533e3a1131d21acf5b94e660675b8b7629acf789cec5391b6785389ea7d9f1b31867adc314da315fa484f70c1112b75acf49f9299090f3fe7a7b96cc6a7a19294fc0cf2f8d92f9fa9c2433b4fbde271111d7b8c5277135b87316e94c4e2eaf0897e892bf56e0a3c4d6ec511b86bdc9089dc856e46d3ecf88828ead7b9ec4e8f644c6344adc8d87b53828665aaa7444ad49d933a38a1a256a955bb3e3b03))))
(br 129
(br 77
(packet 8 8 13 0x2745899c9f16a0df3b98adc8e89d1fa2c55a67262b790bfc8e98252c60ac64a474162875ac3459e9654c3cd2d3a0b58694563255bc8c2deb22bc9bade0a5243dc951b2962af534b60ac10a0bd6962a72582cc5fe16ef525b4b0b7bd92d12d3dd4c5bcfe0a2c443a5c96471f0f50f64cd8325588992b42c64a2bd126715a579ed2615a9d09dc9582b112558a9629cc61ea92ac67667092ac6771b14b5383fc94a5a9d5a3d460c95627b7f8f520a588ad0fab143c942d33f92c6c8891b7a83fab4a5a9c3e9ea1fd5ab1929ee463d4ad12ac112a12a849ed5a1027b24624e0a9592a756f2916a1fb219d8895b8a714f0d09d53adc3d82dad56ea5c94c18fe2630d16f3f538a7c94a48874c93f5bc351d5ac6e4701)
(br 69
(packet 8 10 12 0x137579134ac03390bf65705257114f9ec13faf97cf6444f71ef1316f475ef1b4fcec304631fa56ca54eff04bc44d225c1bd2eb58e8fd2421faa7828629fb27889a492a34286fd4bc74ce03ba7a744a89752dfa25482a96fd60a9cf64741fa7fd2cb6a70a7b28fd7f880bf63a18b299588ead4a744a5e36cf13b90a224949095f89a744ed3a13b89a75131d9985a8a1cee4289808629dcad12256831696771fa1de9aad4e9ec274eec1062bf4f52b94b4dc90d0c82c4cf62763a8994896c6c24b3b4cdfb2113b90c44888898d890b14f5b2ca43f53b0527e20c27427ad6c3219dc759eb7)
(packet 7 10 11 0xb703dd5e5fa38af5bc743155e18aaf448f725d5b110ce4955e16e9d678b71fc589eac703f41abe8f0506b1ecfa4c5323f467c946f11d548b915e654ea66c23f4b77a89f26694a5c7b9258282762733266f78ed349993389cfd5b3b1050b711428af057c163a3b4c84c89fdad5f2915e55513057ab63b057e8578b68926ea588d1ccf1f8125b4d7d5f29172cf15e48453c15fa2e4af88d1cf72b)))
(packet 0 3 0 0x0)))))))
(br 126
(br 123
(br 97
(packet 8 8 12 0x295071129628436a74b71f13d5c882ae65b0f07ba392118b419f827d6a5c8616396c5a916ab888528438875396d3a7b09310ea10ad3de2d3a19d8e8b10d5364e09d3dcf4628b94ed363f4b11f55e962b4a123f5314e428a11f4a7b596c3ea2cf6ab7cc4c7a880a2c40596a90cb1968b80a754a142652e4a5814516a1af843873215175f5c919a999c08fc24eb0d54b2df333142608b9908ab0da609bc24e532f93853a7497a963a2dea39479f96c14b299fc3c295522bb2960cbe22fb)
(br 101
(packet 8 9 12 0x46c20e6e4f09d2d5069715f4b861242b95284bae41f73b8ed360a4cc2a76537810d7b1999be4475ea08f80c754a102ad14137a3f0d7cced52930e63b895be442a94c60e71b1f33d1f32b09352887cadf26f5488ea4e7326a4f63ef98493b12724f1d449cca9127b18057c9a263a8dd4ce6af7d888a36a523a141889018eced4a8311d35acd6aab2a62c765909538e84ded71108ea0d6b3b938a7b07651f62cd4b290b54ee024dc55a6eb559c76362d62930d9da342a4e62be532952e067612bf3b49d4c8c856c6552f912e24c22e6ec501ce8e654791719548c19273790c7666cf)
(br 125
(packet 8 8 12 0x226c70f72f15e0a6af448851219d91b88c4d4a9f04f539111ee5e2bc47aa44456a1ec2750b3b57d3484897c660ac14fa0c22d4a295520a74d0f620b2711685a6ced5e9311e49d212c644d3b299532d51e4d6371109d6288f49d6a11e8b46d0a46c9ca3713adc751258ca988ec4d168f0c71b5284491d4e91d10f448573ed355e732360b3ce6768b0c59dabe3b133daac0ca4294c23b3b3290a5b5a8485015aa1446cb5a1c451608b8ea1489cec8991b44d5311558bd2b44163291143042d36ca655c82d90b3b56c844cd4a23a8556aa526cf)
(packet 8 10 13 0x2021eb5b12e429acc78888ea142854a10aa53eabe8210a97085a0c04448274bc456a445351322651210f8eb152f4139d4c3153f9c93925ab5b092b51e4227319116089aba1636c5a084bc2444b1c938a3a3e3a05342a7c4ed3e8f6793b23d2eb50586af419da8e8b1410755a95ba0896a62c3419dc6e220971268b5685b3ddac908a9b167221448622c59e888cf66b091219d890ced1612b628c54289ed4d1ea9a5d05f3130f62969f1ed562ac2ae22b5679110c74c825cd69f24e575a85acd428603418eaac9b8a54762226f0126a4dd3ebbc456acf1375251f5e9378e854e9e974388b20227d3788ad59e296c73dcbe36b3))))
(br 84
(br 137
(packet 8 8 14 0x1252da664967f3b2ac1ad260ad7ca1c639ad860f314b25909f4426aa7ca855605bbfe068b12112f618e9f2930d61fe7cd2cb61fec10194a2675089ebfeaef945b0e669d1f216a718689312622f4b2229c9399dd561a4ed5f52e4b6132893568a5bfcfb0b60b6ff81b0e6624c22e9f45b04c315e5b96ab39ea9c888ad4b848a1c8e846c6cb7035988cad414e327d55b3c4f87c96d062422be1a5b4991b5581654a2828fadc35163cc93116c310fadaae562bc8dc4424e8245b0c33cf94287f824c82817cd04a4c451eab9e816d0ef912e20481d4c25e830d20a4c0af2096538a22f986a2d5ac5)
(br 67
(br 121
(packet 8 8 14 0x1378cb045391b488ad60ca48d903a390326f198f84fc8cccec2cf30446e333bb29a48f966464f560b0c1364653b338fbe47c98b4109b28a4a528928752961a9d3e9471478c84dd94ba7511999a15422d44296b651163ed864cdf225c67bec4463e6796cd2755690314f1b28e2169ab29a45ab0e032109b6781ceb70d4b84359efb15a0970d3fd369799893243016388facc506022ce3e22d9f3714fa4bec3d6ee096504b69bada5e372f1f215a8cb05861827d494a5948ad3d43a83fa35eab35385594a8b0a555c6d8a18f4f18e92bd41eab3928639de4215669266c311db459a9c8c88cad52f41809031014a6363b8349c4808ee3fcb67d8ca2d9f4b)
(packet 7 8 15 0x4592e0977fb14e61fc1dc3c1168d9d89e94b3b05a90b639e80ce429f6c73d52c4683010b58892f42b3d671b252639290c57ca533d8788b21af5022d3a855b896a2e9d33be666c315a4296546d8a43c3151641927115280c590cbe668b27e9325e1ce371167bec5982ca2d1a0b333c654a2b452ca622282b7276a7c6c4366653833a3765679294dd2dff03))
(br 60
(br 158
(packet 8 7 14 0x19e3ed8b1718b2921216a54d8acf23607565ab59f098b8c518632d1af594847d8665ab415f1765b15f3610ad53820be58a126a7097117175284792b45ec2cb7cb14c3410619d55a14acb67b041973729b617c93f29b330ab399671b7f87fa36a718630e12ad15624d962668b7c8cb05b4eccd86c58bc841f693528c30849d636cf568c34a461a9deb111f63ee3621e14b715064e21a8b06ba0abe76cb19e15e45c9c116cb32d2d4afb2da7a89d305973315643e663d419596cf39832e122ff699dd05671b8b90f21f3b12f9fbec23d5658c55bd4e64eca0a94f559c6e2301)
(br 144
(packet 8 8 11 0x149c2d64acccd4a9d1e60ca616792f948a6995250cb7f8b09a5e6a54ec344e842a763a136cf0fe0a33319f494d9a419e7cd546a3e4ca2cc24eaad23633df625c4bbe5964ec5284a6071d67bec45df2cb4991d12e33ce71b12e25df2cb5581dcba45d96a51560eb3347ccbb0be586c523e4269a25aa514b4d618a4a941dec684d365e554294ca4ed844cd3f1b0b35a94952df49993b276a78dd362e30c7994949845b2d86a59492d16da499efb28e58666276770313b8195640d3659c6e3b01)
(packet 8 8 12 0x94d248ba52c524a869253a9394953a2ad171f23e62f3962855986c5424618c362bd65227ccf1872912e25d5661847d5709187257cb14e3610a594b0492887b2c7998655a2c45d16a512955a5d8b41053d971b52894a83272820b352a36530d0a71eab3468b3a0c6de62daa50f5bb93bb0841cec1fd4af5b4c9408b659954a186652cdeb2910a4d842c6c8d8c345b2d4b418bc04799334965227f2511b2f55a94a9c4b986c5a088dbec61a371f04fd27497aca62233cf507394b0c8e88ba08679cc528b6cfd9e8ba4bec968abc34f5a48a504dd3e372da69571758dbd455d4a0e66b7ad34869276994897a0bce032f)))
(br 53
(br 158
(packet 7 7 11 0x12b18a889f73f22e958a54fd177dabc314756185bc35fe22c96be490a02ad95e315f2cb8bccc3ecab678ab7f8cf16e1f68f25d9ecb04bb162232e2eaba9917998ff2dc3d44b9f4df3b0fa5589dd062f011110913fd9624623193287329e024648ca4453c0422e5f113eb3d671b)
(br 144
(packet 8 7 14 0x3bd95827ca74275371f00772ba2ecaf3077acbe53a07552a4c42506308933ba763e1176511640c46eca8b3aa959e2cc8198679814a41b2bcc92830bcecaf999a74fb19081cee4a1363e9d44cd6560995e633d6a22c459948199626c0929b999a445827c64fac379a7426d161fc9b8779793e8b32b3d4b0d2061873326659c6e2e13361842d965f0914d3292e429a4a6860d9442d36327d2da25c8b116c3b08fa29a6932a95e646c9dc0c53c9b5514f3ead49989d31e9e30cfaa51f629aa5998cf819963b0102bd062bd26a5126cf7d88dd8c3e53e474f98bccd9625632c86a2cef336189f3fc27cc32c895ca51b8e8c37fa9419c53e368b9db3e06c5)
(packet 7 8 12 0x14b94b0cfb0a0c04a5ca61af31fe6082970da6c04f904eb0ca78cb05e6434c17dccc2762cc1de524b33e97190f5ad8b5182f508f25a6e662cc60a024ba5c35e6970498a760ca5864948cb045294f29319a5c05e6c72661eaa704b4b852c653a0a560c659e25a6729efb2125fcde1f4969780a6de6222a5bd4a5888a36331f11644632cf016a5b3ea9e3212e52488d54faa77ac05671b)))
(br 144
(br 46
(packet 8 9 13 0x5748a7ab309f1668b408b34888b528fb0ee1d49f32a2e1acf07506f79899bcceea545820820bccd29b09b5293e8b024b3bb2a06cf0820cb0827779d95833345c64ca1d42acca8b12561a15429d1161cccb14ec31873307d4593b32cca4ed4f1b8b881d1c0fa85aad342ccfa28f2784925214d36512e2cc50a9d1633c5299c5994a2159e8b25d372f04d9f5660de7d52b0de610225cfab516626d9e850fa40ccaa58ec0429d9e0eecf8189700df3b4599425d3a3e94e6611699d34cf81a7d9612f1b19e7f884a831119f1da19cd563e5030ee3e54e7f0ee86a2d86c5)
(packet 8 8 11 0x7ca4a1d516f3136c318e59ad43ed0632e66594f906599c646085bcccd214ac197c3412e9b979617c83a8de7d04ba6e6669b2ab5e614252ca463c7c24b4b465f2083459f54b3361a74398a5bcd332cab51331ff4b1e655e673bb2b2d1626c7d8cb9983bcbc2953a6979a2c14a9b3f8cb0ef2f165798cb999a516658689703e502cb99851c8dd94ff25215e69b0feb356b3c679173fd9633cff3e483558f92567f14a196a599a2d86c5))
(packet 7 9 11 0x13d9e7319e33e668b0d23b84ba364b18a2ba854e43433df73304054b0d0cf9d8cfabc66669708b6091909697538a5678abb3c33a944ce769780c6d36f30a74b853c0442b3d160ce45a948891f4056aa712222e6e05f45dac46a9e02cf8dacc7d89b11aa7638c518250a7516c3))))))
(br 87
(br 130
(packet 8 8 13 0xfb24ef315a8b8244a6b928f2779d8454c95a5d619c93f036d867ef348844e7e6d0894fe722ad2f2b88890c0c9ca4e2d53f81d843dc24446565842e4ab88a241b622495099f9eeca4ac4acf6b9907277cbce8ec5019e073f49890aee938a54eb2c24e7e93bec51c21273a1a9c3fcfeee93bcc5ae7e79849adc494fb49d7e762c2fb51ea651cf3bbc0cf649cb4cacfb28e28f69388b4cee425bc0e3b2902cef62ac90c96c73b0975591713b094fd0d964ec3e4a6424f6ab89849ae49faac4d84bad557770afa5d4e2ef3f929ec9393f559270f6b953be5e60b924ebb3707b5bcfc2de3a54c79a64a3a9cf72906593749cf75da394d5dc9292e7b79c86071f)
(br 137
(packet 8 8 12 0x11115b7dc5c1ed2e22c973ee4ef31160d69d103afbed27330970833e53b253d91757c8bcf446d3e29cf68959899a5c819251e65b40c827b2066b4991d0894ba7488c6d571f1339095f88856d1285086cee428dc44adc5df6272284da4bc442767af9112424f68dc7c2785095efa1134101798c8f94ea654c9e2249735c46368555895aacb88ab8890925b11b7cfc22c88a827b55c6c498f647d064249328e8b559479fce422e9a1099fd562246e827cc9de6c5)
(br 144
(packet 8 9 12 0x7399cac8ebec4ce3b0308fd8e561271108ea2686732532b7daac2ae4e95a66065a7c41a6e7ba7b1412965d35071d81d1c8f903628819f6c54f8428fbadb1682103a4ca456e864ce363ec94da606c5024ed303af85fe075f35c063a1338fb2df33b101129a08b3ca69aadc9e8627773282add0caf839cdeb6315f22153f3365855a663196685156538692661966f6f0ca599ae02738dc5c4b84ba6c42aae3e126a527f59085aad360249d1f24a7d8196033f2532b84ddcf627a12e7556a9e8255444956296c33d13a56c95f213641d95171662e52e3ed0321a9752a9c25c4baae3e23f253ecf6112b724aab1125728e4a6124a5f67bb288ca6c849edf29d2e88baac8b8575ac640b7a6bed121363baac7d92e4dcccd245d25267197c89fab6fb2ab1f3da744ed820aec1458959418d98d2e276f941a9c9ef3)
(packet 8 8 12 0x2058acb23e7d853bee562770129e371115d15c4f8add0caf272b6315f22753f336587318a52a4c13f61a18c5282a549c9df618a5598c5587529d827314eb38dc5c958974463e25ca6c0425eab118d8a6c248da3f11129888aec463e1f684d345bdf7298dddcf64a41ed3a4f2575f2aa29e362231fafa5c2962e30501a691b888a594bed1a2ad110e64498a316ab6113b45c9dcce3f0d7c9171f286ccc4498a29f492ace6306ba29d2f1b1eaae8c57c9292676f8b8c523462d363727a0bcc958fb27f2b16612e2144f9cd56c5a9c6e2218aab2cc4fcce2e6b))))
(br 99
(br 128
(packet 7 8 11 0x21c61a068d8a797c741ee0612d4eca42ac93acd6b418d9250f70326e0f737819370fb9b94f949eca7d06971b438a11253dc0ca38a5d1cbb271099f8a594c6e421828c9745289790d6c92941b988b29e9e0b9c2d1c458bca768e3d54e5d125c2877a49ae334b14a24ebd155525ea97538f50977aa9d660866b142a745c6e5ef3)
(br 143
(packet 7 7 9 0x14752c2d64254c7ba5d35ff0308943a3624c9b90f1b97889897c8536b527281897a34978da9dfeb309da96ff8d83e64a8527e5bd3f9dab47f8837cd2c88c6e26ab106234f652c7fc14fe524990f63d6228d24a2968d7ace4f22d70321f2b4987ca1c3e6966b0f9438ff0ca56be696ab0ab24f05b183065f05a5cac26c8760840a9c2b60ac13dc0d3ac3)
(packet 8 8 13 0xc186c0d250f38d903a0bd45287b7a95752d862942b7572934ba0bd5e72f1829a91b0ad13651cf618a26924ee1b030fa30c184fa4597692a152c84818f309b3dc0c619e74f529271f695b0c4e4f226d830356c1414e7b03e9ee9ea59590520b271215284b96ca08a521ced672f798a0a572114b0581a4c53855a0df620b27045b05432b6183590e8b15b21d5a5c9ec25e1a18645ab5832d172932423050e232c18292ea1798c3142295874d08cbcd0624aff4d91910ead2970d61b06069d)))
(br 90
(br 103
(br 129
(packet 7 8 12 0x2dc9088d9dbcc8284f96d0d23a7fd96761fd4b01bd1b3b538914753e5b8dacc24e90c4482c75723fc4fd337fa9c8288ecee429d5b8b3c8416e1fea738c642756e4497321b29a48d79919092ceeae23b3ba7c848ca2253e3b018da2c11a5b121476668b4e82972d8f82bc848dc0516a55991f44488899e0e3b21111a19198fc152ecb)
(packet 8 8 12 0x32c23d96082af51e24556cb39c9c23b3b23e4e49d3a07388cbc90ccdf627a4264a1136590bfc2661b2f14e97a424861a16727ced2f8cccc658b6c582764365b0815ecab39bc9de68b27e23e96048497339dcbc939191072109d2e6432734834c64173333491944c865e8b7988eccc79a3a12c73106f382c9d969723a4f429cd27388897a5c3ed4e25f4925e90cccab95925f3ba4cf52e69021ca635cf52e8579821ce69d0c6458199cd3a8f1338ea5d9650c8e8448923a98e231309e94cf28b109444197018ba22799e89bdbd571114f8852b63b43909cd56224a5a1c4dc2ddbe429389ed2ea67f14b658528d50a8b10e243115582da7c0918ba7e7aab1a86f12d9ea3aaba99cd671b))
(br 128
(br 121
(packet 8 9 12 0x1964f465a968ec313b99a2e424608672ce82571ea55e7616fa4cde22426828d8d9032074718226e06c3909ac8b92db88a70a4cde37119e8c12670309d13a7fb4c9d862373d29681c3429e4e22c7aa9caba5ace827913781a3646d0314e8123681ace8214e30517331165989b92f1186c6c538a094e8b25d674b4684dccc81a2cb361a1c14f4b5989b13626d7ac13994b4dc5b14a59a15164dc45a4f1b2b64de96566366b14e2145caccd64b035d2d1b59a1d2f2f)
(packet 8 7 11 0x25b0f14153ea630ab39dc6c7d84b89da5d0eb38dcbc295f649d8632c13b45a964efb1699dc6c16f3bb4c0e431d11647541398214e6ab7d89b136631334d8872f53a736589b0c62a6634dc6c41888bed867f242196c3a5899a42631076942a2d4a49d2109ec6e227913a54d36cb1351972723e7accccac360812752d728b52b2c26f59928add265e26f6f14b4f6df6927a97d6e8225e2f686730b61492acb6799389ebd6963553c6d6717))
(br 98
(packet 7 7 10 0x40a429d658570818c62221486c0e42990d21a5220e6cb1338ec0e429d45adc4150f46c90a74e6444b0a3a11f13113a090d88bce7f4711ba1a275b45aac65840d0c8e9fe446a71b23a10b1da085323e9dc6d0d88c4d5697)
(br 143
(packet 8 8 12 0xc18d89d8c71b4b8a3a96ff1824bbce069b056c4cf3237774752eab20640cd625d5619c5ae7612e9dc65e7498dacc1fc26d862334d7f88379c0e421967d2062adfe26c2bf3b999a5e7214b87fb2c93b0c32c43bcd2e1864dbfc26d5af381c8429a2b3339da5c8288d79c0d3625d9610e7fa0b0361c65829d0b611b7fa9c46cde236ff40a5c3ce3640d3210b3b4b9ad662743fc8d99d4ab32222e49ba668779a5d964144ba1c8dcf4465feb305b0b6858d899d3443a752ef32427996f034d84e51115b2124246e221d5e749349138ea5d5689)
(packet 8 8 12 0x7d0f322d6e890f3ad94a9127a43881a6c65a062775b21b4d27a2d6e19632d864f1e7035284dbfc56a5ef34bc84116736188765826e0626cef217f92d12d4392f0d16e45887658ad4bd2e43607211276185b9cc9705712e5bb0a2cbd12e8197b85b2c65e6c116e7f845a25f6060c85ff034d890a5c11786a2682225024350390d348c8699090d4844bd6e8208125a5c136575e9cc25dea8b97b05e611655d042784f33c845588999d175b1163ec22d1b90bcccea51562743186345c6de6971f610da0c85e6c10c1599612131708b60c346096140c6de6f512f7d8ab0ab4ba2e26878ab15659d743c9161174fbed82599cc26cf322a92978dc467aa7)))))
(br 103
(packet 8 9 14 0x50d4e29486cecbd9984584dd54e7118dbec9089dcd636184949191f67d30a2d4a4442353646c1de334b4ea2d6e01d65ebd8d9cc1f71b2372734a2d4e04b97c342373d34a748092f7a882a6d12bd0d2129252486772d8692f8cccd3625f0d2024bd21869a516a513b526360d27ac3487998a582f3a9ccf6ad4bbcc4164e4cd2e49c0f2738da6c8d8f38490d13a8da1e66975689991746e9623e4e8b0f313e8346d162770d11ba9ca6669752b2c4eca5a869da5d4e2dc9d8274773b3da9c4960a276a794bed0621a296533308ca760a9f65844a7486905113210f39093f82c653aa72028690d4651a20a52e42695391b4fa951703)
(br 128
(packet 8 10 11 0x7d9864bc3c7a89752c6c7d825deab38dcbc32c53b0cce29461994a745832a2c61b2c4ec65cce7a29c94b0c2da1e970f11622d960febd59c6cc21fc2ccc397a2c5388330ccb529e64e2842f54efb1ea65ccc6593d598bd32cca26e4a25ea5acdeb1b39c5c8184ccf416cf6b32965265e52e7aa78d846d4e7303ac24f69707b2252e6b5e8b325c50a1c099b2ace3632d5421c4b90325cd70d59cd51a0779090ea125e29e7a42503909941169ee154f354e89b22c53c0c30e521864d984fe236a7142619844a54f2710e90c0d166504da2cc221cc318643a2e062f42769b3590f334ba754af3)
(br 83
(packet 8 10 12 0x81b0c9aa32f31864b893c6490bce076112b81bfc25e26798f381c344851925e3ec4566464a48aecbe329779c6c1fca161816d3a8f843c35eac38b92109b92889c3682617f86120c868f584a334b0fb06b25a5e361ea8b045bd46b25a5e1b2f10e55c9715593c0d3a3fc9d2be81c354b2179ccc908f34d83fb0c4bbce3e3d4618730e67506d7cc148934a76c24cc3ccff1f0873e8a5a1e6aad08b916fb266c312152d2ef334a9443822e2f3379bd61a26c4ba1eb316717097aa89788933097569d4a5a94d225d4b7abce373d26645ce6143274cd0652d2f5990509749cf71120a21c4592e5d52a85e63cd2120a416227d8fb21e871572cf858c95b05b29ec21aa57f8a590d060643c2570f56c44828e6a120a4163252d5a464ad3992186c0d8729)
(packet 8 11 15 0x45d3ecb040c978cbd5055ea6c1e703338814ba2eb310325d963cd034d90524e7f1494d9212dc0d8610ecb06586586a2cc22b4652973539b0c26c24aa5a6e067790bfc15b3daa8a592e879a80879da5d4a12f0d9ed944396797d545ba0625d4b858c814275b2adc5283ba6d6e61c0c5691997a5e42f30399594ba6de60b645ca14598456887509cd86f9999051063ea941ede697212978849ee0a3cd0512e81a1d5a22c30a06410cb40d1640d7b1904f479cbc830d3b9f54a9b08d7992524b0581adc8291621c50c160641503121659f54a27b35093b2c1d5970945c1495a1e0cb3339a068756b0e529d)))))))))
(br 132
(br 122
(br 96
(br 133
(packet 8 8 12 0x1f48cacc7b8979bb3c1533746e7a2cc9120c1b5324da057a17a974043392f3d3e9ac4b8815682bd029b3eac433d05505395694123292ce57a2bcaba674115e2faaf4dd2c1fd370f9e8831ee5687f65a7c3e86b0f637b2ce69727a2b44ccf60a15a8158a6c3395e5b53d09b20d2f3340dae6e4c45ec944c6962bd62157369ce5f5d14e25c95658af2a7332b6f34d97d2fb0f59cf63621eb313121f394b5669515a50d669726e4ce5e51e0a9b6393467a1e3586f2bca93988cbdc5e925a98b1097b5cf66f33418af05a995326b03f8995acf57a4f44bb3d63334d8951631727a0ea4315d2a58c3c9686f82b1d868f)
(packet 8 9 12 0x5ba1f3d0950c64aa9cb19ec5ca996e67c0c414fe404a1a22f7978872362cd2f9e867106af99ac62e1fd030fe2c62f3367b2c63a0621e664f49fb1d0312f8bccd2a14e25e959ecce02266ad08156a6c8192b021d350a50e2f333f91163a55620879b9318fc0d117bb0c52cfe57c8690d4d9352a46c6388c92d2f0d9784a9167352ca6886902b5aac6e7a2671949d0d6791722e9b11761a5e7303da564ec716912b3da694d4f65f1b809191367f136970f605b4a9ee56c7169a6a6609a26cfa812567b1b25e9982a536af8b84a8fb3d8dc3562f3))
(br 99
(packet 8 8 12 0x1628d25f1b0b312659ca51a26c54d4e935ec2c253119584ba662f4c336cc44983a9633792be6168f11b5591f0db2b16311162f9619434bc82899cbcea58be423e204f7a1ca4fe10592d1c4452a4b5ef43504ea4a49758ace16ad20a508adaa51a2ac978f6b34a8971164652f2f1334ae5e2b60b29539430eb372cc26f6d94d9c15a610ad949b66e4c424cad7c89157c968f051662ce8228646cdeb3b98ab9b66e50c4ce53414bcbe162d48d8b39283dc9416741aec9ece9523246e4e05d50af435ad52e2cc8325b8915b3b9ad532f8092709bd1e172502d9fd5ab32821f68e4ad0b3088dca495d1e4e4948dca44351b3126f4d819ec5a91b26f29868a1ca5334683a9844a4f74356a5d62f3)
(br 90
(packet 8 8 12 0x222c325a4f62280bcc445ee08747bdd9627b1b8080559451f659eaa50d62cc43165e27acb27c9e97b1b0b1a1aae16141998489267aa727a49e822366b97c0411a86d0420d022ac834acf492b179a5c2634b1e63ccf6362ad111570b7b84bec33d538264a79ec6c4955617b4b10a52d333d8dc2c9393f06b1acf636f380acc0e733658f709799cdc445eeab8590b8189711a29c65af65f270fe2dd1621644596492028b4bcdc58c35e6cf)
(packet 8 9 13 0x6d14b46c6c93a1b330b186d1c24d594b52a2cc36b0c598972cd4e8da58869374ce9b4b58ca49c896d0d4b94929254b198c2c43d862ac9691a465114a4db311561234315b4b94ace16f7045a35e643c3ec6c8f8a39fe6f031619e858d2e5214f3d08540ac636f3058a456e40c51e964f65656e365b79cfcf6137498ab26494c444f4e71bb4c2c99a161b54e4cc45906930c646c8d9b4f6a712bbbc2e7a4a50b8287b57c2acba8558bcd2e4cc4ce56c50b74461e6589b558928b78faac11eab92d2d062c44ae0b3949847c948bb2e670b085a08c5434297172972746d867a42c52e8f278285b2970d58bcdf252ca5ca40f70ba5c6c1ec65c05e62731b0bdb4ca6160a78bc6c94a4e0f6a78dbcc92879d2e5225c4c8f74b17b0f8dc2e7a79092d2e1624ef32970b94c1481848a5a2d2a595edf2985bdd66af))))
(br 130
(br 90
(br 98
(packet 7 9 11 0x15b21016eab4a91e4188cf42565a2b64212b2d88d849e84e9570f09d45c0d6e0588f2ab9ea5421c773488f16e43d84a29d65cc4799ee3cc4ad1ecb9389127c4f82ea2d6e9d81b3c484a9c45561cc98a3acf2872f17254d4f2a72b98c2d9697)
(packet 8 8 13 0x4c4c11e6af0f3ab8ab0b91f6ff45cbe7f11025d5aab898ad2de062acb70872064165cc4568ab65a5c6588324e7f61843b2c81a6d5ac14ec7c9aa7a4f6d22444b6cb21598bd25a4d1069d1c44e88f22cea57ab42742beb27556c642bd5a43c23d8657ab66f3d60892a6ca1cac4caf4929d487cf4206c125a4e4c1b29b52a9d98c2c5581d49db0ab586069174619453a95988ab28650e1655b2d2e50c4865f0b04cb0d0b5c956cb598618c324e834e8fb42c8fb0e7a9513a27d6610e9d61ab582f723a3e8810ab3b8c11060d2cb3b9b48189babd353b310b63ce6e32c559b61e2ac88bcd2f3d4aac440a4a8e91113a9e88b95c9c7f895b2d3b0304ec0d6e25c7fc0de7193e8b32269f10320bcc4e838a147d2052ecb5c81bc1d5829d09e906ae734bb2c7b953223134baad5acf))
(br 96
(br 86
(br 54
(packet 7 8 11 0x2064ea9c96903859217b8951428f23e0b74b81a1e52222c740c5094e7324e1fd3f1faa81fd629512a730fe1ee7b8fa745386987a3e7ac308190f31d2ab13d83fa7c3a8739ea5616b30733a87b57873041588379d4e67facd2a2bc0a681939fd3e2069f4eb2c0c237a85860949ede6af0b703539354e427672968ababca5977a1c0e536110a27c8f57cf6168b)
(packet 8 8 14 0x254f6c313626c3a9cd2ecf10245863bcd2e102bd39a9c4d89f4289b4bac44f52e0d21a4a6976589f21d86206871427b0873b9a439879cacb6814d8284f627a6561ca5169d18e1d4e61953a1852d196284cb79a75554b84e9cc1ce16c34781865b0c2a13da751623c8b16229c53c94e23d0659d52f2d19661861a2cea21caac84e623ec70114b6614590363cd47dc8440cca953da76be2524d6064a65a712065354223c47c2e5a75ba904252f35389b08b136819492c3fa7c458651744d4092d214fe31c8b3a8bbca426e5a799fd0f2de40e72c7309ee16af))
(br 74
(packet 8 8 12 0x1b46184594a743a8832521364d25265aea9d7a1cc459d422d1f61927399ec23e7b6182d8f71f8190339d7c93885c0d2758a0d3b250ff53840d66f704963ac4da1369906388199c639ce52554ca9d7a1d65a3cc3db0c7b9cc3a92d1f74b3d8f34b8f73990432de64ad863ece61f67b2168b1f74323ea1d352d819b43b8654f90323e51e9e40d374d58a0d3b310b3878978bd85acdee4446196c18729889b45ebed4e19c8508340a5c9ba1e6d588f30ca1d4852db0c730ee3ecf63cd2e29ce64119647ccb618e66d24e32c9758a0d3b3d)
(packet 8 8 12 0x29c4bd0b9ca6467c943ceaf3d2624c4da11ecf2bb2518e18f0b538ff67cc6ca0aa32b3c21e6559a9c43eeb25948cf1967f30a84658cb30cc71064dc0d621ee1e67b63af4488339552ab1cf622cda1e67b42d070353839916691d43cd164957a7b10e21cee1dce6134651e6773d87d9ed1630c770f33ba6c8b18630dee7307312ef35e8fb459ec835f11e2dc7f1868f398b71868f3d8084ca41459b40f72779897d2cfb24aa9c2e321360da7b8c935255ea0d429d)))
(br 99
(packet 8 7 12 0xb10e6988ab09b8183aa6e16b392a644ac8fd3447e267dcc4da3de5b111224c4da49424cf6588b136d752d9492b0da92d74a39672d85bcc262a7207294a8fb07349c2d1e12f1854e9b20628f3185a4d32464928b2a4e634779af43ee52126f98584b986b90fb254c8495193dce43095d92895ae52e49d4f98ca43e49924a5da38a13e45868f319cc2de69d22240c206730b9491125c223394bca54e42c57be442eea13fb09065b210f33da5b113a881a5d6229cf30c37d9e63d272858b147c9cc2c7a97308f3252753dc94c440b39bce6163ec57a2d4e29c94cfcc21663ecf39fca440d0b50cb4eb6112e25497aaac4da22c45879aacee6123e42c50d8672f91363cd569723e49d2d798f3232b1819ed3aad)
(br 87
(packet 8 9 12 0x116b716eab12d49ec212655b1562f31021030332e3e1f69f7b8ad24efb0b755c4ca39473f92790c0c9c8b1163279ebcd3a107030abc968eab041a4606b715f959614886d24f6f5890344d6127ab1a387f27a0da4e9ce574794bce7e7b0c565839b2d5613ac5859612567b2c45092b56ca44ec2de69704a623253e90b445720733dc2c0f64f53f85859fc858719488b42c8540a4d5ab30c5559132262f52757859132269f10a2ae73486970b2267d84ea84276c28185ce55a10f49c2c929619cc4d6e21675058a3c4e4daa1a9b159652c92c4cb0cac4ea5651e4e24eadb0cf48984bae440aae5649513a5c2de6f9)
(packet 7 8 9 0x5ebec5cb0c11eae5852633df627c4ad9e938189e830d0c45a86c26d2067b61ab42a64f55836ac49786d588ab40ab49c83bd352a0db5355cc4f64c424cada1c845693149c2c26f6185aad2e4852f2ae97c2c55a0c908739788b0ad299b6569314d90c0d9ecb)))))
(br 124
(br 98
(packet 7 8 11 0x10ead1132268f9eaac047b3e6f619989713367a3c95aae7a33e1acb26a9d24a2432512babc467a11388cf49b97b2508f21e24eaf3d8892155e4aab859251269fc444e52620e962f666b77d83dc3deaf2b398ab45e975311d50820e1b174fccd9650495cd42574b3fa672511a42957888b907d36a4c998ee8f58cf5e6af)
(packet 8 8 12 0x579833503cd5eb1a394b8f849a3c79abc61a5ac199c942834d585863cc1ec2dace271f0f322f0f3dd62cb60a54889614e825eaac75892b12129a18ec28142abe7a47c63ac447d5e7512d25a7711758b2d82950c7589274b583358682c5867dc9c47d362c4399d51f0874ecb58621610a5326d9e7f65ccc29e7a4f49d79899bcc7da6e1ecf3a5c2ceaaf1f64b66644e3e1365d1cc3ee869b84ec865af30e6ab85b1e4aad085cf5723ccc11e70d079abd7285b283cd3a16653cf493a5b6586b052a3ec25413e9585b2e667f0abc44abab67a4cc4ed7cb093b4b89abc13afb9991385b1e4abd))
(br 90
(packet 8 8 12 0x39b04fb32c0737dcf64b1b135058c358333658132b35e94113299aa73d65c36371704b93acb0c79792abd9a93d1364a89547b042cd219ed0c264a9638bd33d2f2f9688b1177109d2c91e2e32d4aa642167a2d69b4aaf44d93d236bd554d6264accf4f2b326e54cb39e85ec6e06cf92c2c33c4f44bd2e3249d2abd9a85ecf499abc4bd7a40d2f0995ea0697a0c6c26f03a3a5f218692f1039ba6c35c649b8959389fcd455d96973d0d66593581b3e4a2834f26b1916585a833d10361863d5e172110b6387f99ea924ecb09ed95fe854597d0479bcd652d9e8b13608fb2d2e32754bcbe5af31555584d93f54d571b14355b2d2e13654e7a6b206978a0d8455d0a5ecf636991191558dcf4d6cb598fb0549cd961962a66b42cf5671b1968dc0d9f1d)
(packet 8 9 14 0x13f040de6c73d9734d12179881bcc8d91b79abcf63cc206f390d344cd9681ca58265087798f71732f10ef34c8f360cd4798b1819031039fbcd5e1f73360c941665b8972cde703548498b3818fb7fa642e9033d83dc0cca163330549d6b72f3bbcd8e5843ba961523ba2e5ef3092aa69a8dc7c536424dd6b14e29c7745d2e530360a5425c85b2896a4af36382165a3cd339aa5c9992613a9724aa979b1c26694c2d2e04a4e77d85c963622f1b0b38d842ace4b0b57cf4d624a81846e4b694cd96c131d0e2660928565c75ee12f3cd4e26af340d3a3cd2ec70b729de646c94cbc4b90b39905662164ecb481adc2ce170f041a1494c0c586527385c9536c14aaf47d8ab6582530d79cc465a5c5891b296cb90b3c33d96f7549032524b44ec34f64a52558bcc13ecb85a5d5ec5)))))
(br 122
(br 96
(br 123
(packet 7 8 12 0x5765f1b16a8794d2d41012629ed4cf77b3ad76372303dc36324e6462ba8c887a9e72bd1234f8af2bb2307e27c3cf6998dc2c2ce5e21b3111e97c656a4bc19f2747cec2ce5f1b8891946c4887308cc0e6e7b4cabc9e86f1e4e62931986852a4636971061378dcc43a8a9868b55ec66668f85b2c27e1975327e6f1981a2208382839c3533198590f0f685cde46c3)
(br 129
(br 88
(packet 7 8 11 0x2367d2b4638c73e812f0b6386740c655a42c918a779ccd4d123548534b76f5acc61b7523631cb58c91b9182166763c655a31c4d84fcb71b91c944882d69af326b0b8d8b509b22a45fe29485c958f193e81849152c640a09956a794383bad5236f2faa6879ccd1f26723a09f61b5d)
(br 130
(packet 6 9 8 0x1ecc7225310b5868538cb5ac350648d659c85386d569ec1b5969f8cb3c0a536cd6ba0f76943431cea2d5132d9885eb1d0d0415695d435127917a9b92b0f7256388986936730b)
(packet 8 8 12 0x48cf31ff1f33c4b4599644348dd7467cb6fa4d9890d54c5e92386984639d6830b03dc7e8223f4196842d6a9b07b1cd7aa798a2448e9a1330b928a9c2c63d365b011fe3cc7fc7d4e15319652d9632ff678c70f6a6c6c4967f23808c747c5a93180c6c32d7a137019b8795a63723aca1c2874b9688fc354e12d8692d3a92e160f3504fb0d21acf23e8599f65031eb31f0674c953564f30b96a2672136ff26e46de759093aa61a1ff4b8fa9c4b61acf0574d83696b1b25b0d0b363859b1e5a7525845bfd0d67c2e6229a96c6c5a425eba27e4b598dc8c05399c73bec96d22460a763d6637310f65387b2182ce96b29357b25ae9530f35d96c2e0295)))
(br 141
(br 133
(packet 8 8 13 0xb32ae732ba4e65a4b09b3989c8a798bcc9616954e634905396731ae8ae9ee5b593cd2c23caf22e9b13ba4acc26e6e45e62f3aeac43992d4d8aea9cb9aae9b7988f14f9ca4416773a4b1efe2d6b2d24598a7d26475d88cbcb8895526ae53ca7ccc5293353d6af305aa6e6e32e9e4aaf442854a6e6e2a4955c69717b483d92e26e4dee35b3584be5d2a4d0d61ad368f0b525c3a79ae85392f5b53e221fcb54d42ccf21364ba665f232468b94f45c598a93ca661f692a6b88f72d9884aaa44dcfe1e61e9b036934fa1fc734ad943f87f3c837a5c7959974598af5b896d6516f303e9ace648c4dcd7659287987af6733d)
(packet 8 9 11 0x8ccbc439393da1a43e2e21f53153bb87d9aa475d88897ce42b92e53e471179cf42bc3a84dc5cfebd91732d6b238883fc3443a1e8bb2e66b1232a693b25d0f12f2f88830cbc5765e2d499cbe730d0974de7b1179c7c4f6769784fcf40c73d57ac41d4bd9e925a5d762e4bc2643caa4e74b7f84793eaf10e9712e21e9627c4faf67a7f9192522f4b02f62f4b92d340f2af92844a7c1a696a78bcf429d3f918a72ee939ec53c5e9617aa5c5c3d917ad89f53c8e7b5d24a7fcb5664c48baca2c56b3d2660f69598931a584ba9c889f56225cb11235a962b705d4d897589a67b5d0b33d93b9e852d84b087badd254d97cb5e701))
(packet 7 8 11 0x29d1f0b71ed4e8fc3459a4699a02cb0959fd0dba847d2ca5c3447cad4e27b238090d11163cae3e29aa9256a712ba6ac4338a986c8c22c8547858a3d96a1c5e66c3125267393f8571633347852e4a9c9e5660574dccc52e0a24b3d2a536167999250c2b2ce6969b3f8549e4568754a89ccf60a8f45b0e6e2769292da192524a1d65a793dacc82b0d8f0b))))
(br 90
(br 129
(br 156
(packet 7 7 9 0x3cc25b318eb3c65a360f31f33de642c47c3cc2ce242c85b2c42d16b798a252b5923e197196788fbfc7fb2d1b91886a2c86b14cf7991b2624d10d1e689a09e6174b13f23a8b7f865a3a8123b0d23229cb74587fcc596cfa385b92dc0a444b66e2b2b786cc61705)
(packet 8 7 12 0x105085c960a9109b5b838c34529f5e626c2789157a9596b116242cff658b1798f7196b18e865843b2cf338ac61b410fe1ef1d2442a74b858b37ba663633c67885a2d1295136b15b91b267233fc4359e1e48dbdd330b65cc448d6e13723799276381e6630b0b19f9372e33f9287998c8c4ed3f91c7637010b2cfcbd9194b33c678cf46d66160f79dc6e3a29679196a52170d2022c56e2c4f765c76820ff0b10b33e4ab70859e5fe12e1e532c586b2c29cbd919237b82ccdf4b2dcbd0971fe962cc3ca2dee9985c6e63690cf3dd2246c7fb3c7f8ffa18918dc2c7fa9a216ff65848c2c48bde3689026a656e16e9919e50e169765b166212b4306159bccf716e296ffa191f79a2682506032d))
(br 123
(packet 8 7 12 0x10b3da98a694d9b94c406ba9bcec42c3d1f2310f42887a16224dc6b0a69bcec4c6ba3182bd1f3d14b4792f3129c3e471b0875581169986cbd1185835aac87c8c266630b04bcd62ae3e9913e559312633d32a16bb118dacc40885c349e4dd16568ab1570b88b0c10d54c6e164c447a5d1b08dc0557278e85589509544aad632788919119a090f46e630b0a6a3d6221eab2b70ba088b23c972166713347aa6622ad3346e031d14343419eb1b1aae4e4ed3d21ebd8dc46ba276ab1568dc0461953959532ae03050a9c6e6243430d0aaba0c2e5acb)
(br 135
(br 156
(packet 7 7 10 0x48c63b0c88a46ab1232a611f1b91cf556a724620a8dd6d53053a233d8dc8d562464ae233d1330561b143996630cfe0431cd3646d662367348d564d44838aac282b392d2c2ce3a2aeb2042a255711a9cf4f21235ba442257a9bcc60b0b)
(packet 8 8 13 0x4f498c051d23e1cd4e25d631102c622afa98398732fe42ac6233d0732b89758c06372311f29d561571f157018dacc1f682131a1d0455c8d056285796e5598c99823e7a63136671fe372358b2c889564749ecc58a4f4b721a45d1e4c5239eb2c55a3f1158888cc455c8e02c32569b82c63b410224f273558ab5bcc6861633113d4c4f2b392855d0c11e7955cf455ac6224c4988458e6ab88cf423d599e8246f32388891a6d111660bb7142cf6629524655ac6370b23650d1b5589ecc42451b9880e6aba1a56828985891b2c8d8436facb3c90b12e43532cb82cc58a49492d0423c9da82799ec2c1e442a255692861a168fabc16032d))
(packet 6 7 6 0x55843acdff1f25e444a9c7556444a4cbde70126212eb155837cdc4054a8b79855901abd2c79cbd670b))))
(br 84
(br 123
(packet 8 8 12 0x95b2c80880d4e36ab25e81898c2d97331238090b56894ccc98c2d96c30b11261273b87cc499c0596131a9aae3611eab08f43d5701918b125eb311e4ce372310f2a72b659332aca78dcc61621ecb13b98c2c43d5723091a1d664ec8b0da15cea9955c6e235d13b4cd96598cb46e6246c8dcc61e22d1b32e0646c55c3e462ac558594de9165da494957231962b6522cb4b43c4690a914cacc658cb558a9c74c518a8f12e215661226d25d564d4ccc6162471b087a66a691aac9889953d562148da65670b08b49886cb055a52b385894c2cab91b0e2339)
(packet 7 8 10 0x88b0c4c64a263254445664b2d127394a9630b25e24af35583ce028f8ad2c49cd2e172512aa759c6c32d86186c598a024050e2b2564eb0b0ff12385ccec3294052a48c5e92340ca42f479d358b310f324648e971f11b9188dc8e7f2953a1c2a6a7476625841331d26cc6ca48c932d291a9c52d4e9129a33853a4d6ea194a567303))
(packet 8 9 11 0x12921af321a436530b03ed766e48c86ca448d7a4a61b0b48c1446e224a4ab24d5b0cb948b5cd636b38588da64ab9182371d81a7c07d87c4636ab10f55887c6d670b2362827d55c8d0af71561434ac2d6647835a9c59857a9e0b0b2964be171b7989888e9573192c2c3ebdc4bc56c16164450b7b98446dfe9796d2bb2f8591b2370311b55c2c55855d761661c45ee8942b1c4c941267298583da450142de624486c2d298287b1170b272a11562024061e7b15b87aae4622ca9a72a14ce171b105a993301cea6ab3e8429cca3acd334185b2dee0af2ce164c497c0636f3040e1689a0ab425e1674b81c2de69108dbfd2f44855a545c64a9125e24b31829d43cd1ba5a5e898582ae72a11564ce171b7b8859fe97c6c4be36f380a158f2d))))
(br 130
(br 123
(br 96
(packet 8 8 12 0x4e89d918a5cee16a710336abc13a9ece6462622f7019ed84a3a770d938b58c82df3b98881cee1b4d13b4390a7c2bb2f0893993d2f54e7b13e31c1b6c29e9295ea9cf74b9195917aa7286b52064e4895e9032321336d94af54e7b85acc2752e07b4ea5c7312139ace5e142909cc5792f0312e6f8592113a2972949ed28f7d880a0c870de20d4a9710d9089798a04298a54192f43a74679272171941a3d6acb27a1847f56901232a5ae8aea540f54eae95d529b414a6d4aab65214f3d13d98c043f84a9ee421424194ab4e607b52839c052b4d0a74a87b438878cab58e2032f32d0b0a53d88ca533f4e4a303868acc650d1973d1061cc2330bab96d5a52a7c143909cdf6464fb2d8ab9b4f68f86b1424499c296a9cc5f67b81a9d3ac3)
(br 90
(packet 8 8 12 0x85acc0d6b942843ae4c73b916c30b31f6c320659844ae5874390ab4ae896a2e0640c6391947a0df622c4893efb618fb28e4b6a60868549caeac51f2355c44a584767b014ae4e43433ac44ee3e2ae4f012062ae762ad7b11ae88ed4c87d0c286c3b085598685ab90354e573104ed0f2f5ec465a42c9519e630b39788903345a945254381a5d9e2cca1a5e16112b311622cee3fa6422516a561ae450e5e106a567881a2d869d25620e16202a514a13d13639daae42cb)
(br 78
(packet 8 8 13 0x15d14e29e42fb0ce24d1613e6b2628b5c94ec3045d0d8630c6184ee7f4d49bec30c29cb633c7dcfd2630d16b9b0d0e4213fa793f45c0c24eae91aac4f89f8192314d5616290a7e7b0f68eb3d26fb0f61f5560fb3d96c94a3a6d4995b0895cc2c48e06fb908871266d27e93a2d42c39cab4a790f2d28790fa7cee022ac8b06d52aaec39889899f2742c7d8a99ed9e07dd1cbf53499871d1277d87de0449c76c22ae62475636923a2e5164c5324650b61d5c42c8b4993161c3e721cc2c72f4ba4caf0939d94785aac4bd0e19f2b09919a3aa549a2c474af3d895a5c4bab5264ec1de8f0b5592f4ec14d2e94d24fa33cad06749a95174f0cf42c735589dd0c6784297e5f8314d569ed26fb16133a0622c4c4bf5714f309ee865744c50efb9792f85b0e42cb)
(packet 8 9 12 0x2ac21aa5b090342c440f73b81888d4d574f177858b90529033b3d8a549d85f611626f3b3dc0c10352d0e765254391bee2251c25c7da96c6ab65c84464f62ae461f691628fb1f6ab6584cacd2327c23b619490a9356ce48590b2b58640c91b0e2230c42d660c330a2d4b5d186ad052c0e764dc3dceca4c8df71190853b0c49acc8193b0913dd3c819f7314ac4413bb0e3461a232d3c9032463dbec2acc210e8ea8562c342ab672c7))))
(br 129
(br 96
(br 133
(packet 7 7 11 0x2962953b2528e29453d077f9dc34c089d25a4ea444ed664a51c4ec952d86ce42ae54d57aecee1a0deb4a44ae8bd2ae9b41db4574821075d50d664b292ae55e6a2b2a590824a9dac92591cd49483db1d4a24a7b2ae5ab2ea737ae89d2d67319081449535d494da53209b224b3ca6d34b07b63ce54e24a9bd2c3da434f14f92dbe1a27c1ed1214f4b4949c8a590d3d06cf4e8c726c1bd6a4ea265b31)
(br 143
(packet 7 7 10 0xcb14b0d1223b8b12b29d4dc9421d962a6a6cdf0a13a7b27ea73384a4dabd31c0de30cf6a1268b7136a707b63922c332a76b3191220914ed85861868912b618b54184d4ca76632d13e162cb199e627426eff3695514ea54ec6452e5b0dae867b2c4e9fe9b92895a4f4d0893bd2d8721)
(packet 8 8 14 0x31c90a7463aba5753b1913626d4ead065ad64248448ce4a30d0f619639bed3e0f609d2d89f317da0d4e4ac44890a754e7b0f686a7d161b4868671133f7da0c466a64e4fb4fb2c4956a55d3f4ea2ecacf19e22c4c8b731df7471ac0da44a756ecf2567d8ad08e9d20cb648c988ad86cfc1e72b39d5cda3cc12b47acc8d8e464584ab89db0cee1ab69544d9324486d21e894e8369572aaf6d331b28c724a4961e9ba9a9cf60870be8b30d2c6b039a553a2549d4c886cfc9fbec9fcac0827b2b6aa988ad86d2cdaa76183ec52d87613688c8e35d52c34419254d8b0c95314aa745d46d52ab56329)))
(br 90
(packet 8 8 12 0x9d16efb2cc464b92429d7989d5ba2c5b8b996916102b94b89896e4d4eb2c5b8b744888bcc0993ba7512b745886add9627cad2562e41c516a7b2bcc27516b713a22d1d29566cb678b70d6f321a1130d5ba6c4e886c8c1f9fd3618c18d36b757b2d634716229451d3b2b798af15e4eac5962742a6ffa684ea54a5aa679b0b2e5a16ec31e72b16e24a6179a6c9295e4e8a51fe9b24a9d5893153586cb90c7c33de63cc4ec95622cc4961a8b246929e422e3233e4a5b91919eb7c0a446790d5b89b16e67a7596b19c841b3c28eb379b1ca1859d2ecf658b6e1de6b9149a3a7651e730d90859d0c458899b8a5a6c11369a3ce61ab7147868891394dc34f249467a57394e82757a8928ea9a6d2b96b2e630b)
(packet 8 9 14 0x62d84ef0d48bcc94c4412353a745b8f691a458a434798ac9ee4614e7b1629387a744d849add620e3250fe22ca9beed2c51253ee1a51e469d3da465253c24b4f7988556acc5094e54d3792c8e17390cb628024a94da45b16227b26e116c54fb2e9e2dc5353af314379c963e1eccb2dc959622c21634786c8d3af309b839d253b889559c9ee46fb94865b146598952c348c8a3b2e469d04bdde862741ed727d65d3c2770d52c96172113a4843fe429b8f9232949892315f774d9ec8c896ced263aace162962ce17210a713629c53ae4f69d9487b06758ace17395687b3ec5e83c92a7b2b64296ca62246490a9c0f72b256c390a5a262c326229e4629d319d82c35d5cc86567b4eca49596651e624c5479694921a1674b92cec379674790c2de6c7)))
(br 135
(br 96
(packet 7 9 10 0x1312722de972507b14b92ca646cb0a1cf494ade26224b11131f23e2d52586a527f0b72d8868f4434c71ea54f6a7919372a647c5eca6972529e31e624a44c43a819ece616b30a5274fe53865856b2e567f2561ed42a7948a5865c9cff238092b143658c795cb63e50cad2024b4c29d0b9d66721973994cf616c3)
(packet 8 7 12 0x10b2170114b85c844ee3e2029396c4489965928a9ab71d131a58ab15ab3a9c9617390a990f235984f6731316e2b48f2dc8616ebd27e58c454e24a16f6388d763f235585994331d6c314478e689a1adc9d873ad80de97aecee3eab14b2434d86c8d9612b88847cc59622265a3d62246cb809fc95848ca6874d84eb2cff1f618c327a1bc91ade5a2566f055a250ab79884e86f56ae410a8939aac5c86f55a96434313d5994a286b39094f2de7798c94a992d485122935b54c9ed66462e46f29c5586f3ca25662cc39a4661adc4e873102ab448b5d0e56cb98ce616b5))
(packet 8 8 13 0x2ae2bf6352e5e2b45ca222755a7b14b56b06532b0a73d87d55856856a9e227b948a725e14f2f2972d61b06032313a13b3dc8d5a294ad888c31864fe46c180becb18c35294b59862577619674b12e0a122c459de96c3529675d979574bc3a8853e58659c955a48c4be96b325655d2fa5b0d830b182464ab5a893d2c4fcf693cec5acae4a2c4b9060ac4ef0d0b186a56951324a849a6430656a1aa848c45cbe962b73f7d9de1a9d14b95822e76a71822bcf69d7dab65249ca3c8c1de475b24e9b893dcc939de7efb26e7d82467b4eabec20d6ab10ab1246a52469d3b8162855a9f491a76334b808acd24274930b33a8ada4d2cdeabceca584a516a54ed6329243549b9d2ebb2f2563e46f0b7a96c6ab16657d2e4a2bcb19bc8c93bb0d2c58d4aabaed1e16f3))))
(br 124
(br 123
(packet 8 9 15 0xbd25a53aac4368290c4c5b67a2433d62854cbc9d92f097aae8352cee832d86c2c558558ab9eb1552c325a4b4ea2a57a44d2d10b3925691a261624869f0b44ca69d5590d0a985a2d660ab42c84889432d27a44d0d050cd6261ee1a8718a44c40b14b62051d42828516093cd4df6b2dc4cf6ab9ca742228e99d16a961ab442c8591f3db0e1ac113b3e886d4d2121e25e42c5558534c355c3c98a4311049a951e43c7d55cb424d16958bd43e671d12624e822832d85867b1419445974499c4eaa5023d9f1d62ce498cb6670d54847e76618c314b1914b3b99c3582cb)
(packet 7 8 11 0x4ac2c9d22647d62272c34e94a20232e6649eeb4d13b99a3e38ce52b0d0618c3a6c358226c10e9d4db0c5987929d5626c9ca967b61c7d0b5685987dbfe664ec9d84ececc389ccc1874b272ab89c7c3f9621e43eaa4853a845bccab07d9dbed3b0b92ab642c7))
(br 90
(br 150
(br 123
(packet 7 7 10 0x2068b5293a4ec8f67956cb081b2c9bacd9e10a4ed7b5355c6c6184393341292b091e2b68f097b9c9e82ab8dc8c8d9231162872354d0b1b5988b618079b0d051f2324629f3da98adc8ca792711e8910a97aed4e831b5593b14325e3647b3ca9aac9d886a65862a71b55d059711)
(packet 8 8 14 0x2954b2ee98c44a594b52c2c4d8f345cbc8597191879a16972a64ede691a169b12e58e4685cc41fd36a59e82673b35a6e5ebd14f29e979d89b9783fb2c26273a9a6e96ff1e6504599fe4616753858bd2cc45bce5e296ff0b3858224eec342e5e296ff8da648d8759181376d25a6616c125e02ca950a6b8c85b21512f390b1c2bb3b16fa08adaaea71b9e9211112aea610e8d0874d8fe2ef5baed06373d918a1cc44c536558ab479255f55716617f42cc6364c455a9553413ccf415db89e68626a994eeaf2185c3c88a165b826e831b21a57d411413c92e87b088726e37232825288d10a52c6d1231e32f3a5826d3ab714953e4685b2c9a8c31365dafbce4303))
(br 144
(packet 8 8 13 0x21619532cb1fe8c83c98f0b2faff6090b3fc859e6c7b690327e39a06c118663879b1cc232cf381820d2c658f381a6efaa54e859cecbe94b52c2c58852c6e170f9ec944ee460cf9dc0c40d4acb929231fe91b0c3ce8e4c6070b0773de5f7d1e622e5e7b90bab9032bccb594c90b32c1573cced364c92398c0c2267655e6245103798972ab0391a940b6cce92cb978f312e5996d4d93442e067927a3ce92a59ddf5830d116103b2a768b1a845bec7da14246f75788b04bdf6f7458d50b1b4c91b5b831c8c8db3c4ea3628f232c233d174f35a644ce769784ee5e26666a5afbdd971d)
(br 174
(packet 8 8 13 0x9ba3f0b163234449191f2970b59c9425d631d1629e89ec4662217652e33d29731216918cb48c32ccb0b21d664ac1042d2b119a8b30999e662cb2825883f9e597238689ec8c27b1b8b93d9184cd2d3d85ace4b0f1e64440fd8247d2379a557a42c5393359444565e609b79cde360cbb3c444a9594dbcc60e7f1b91d04a79839194f0cb3c92360ac623318684fe46c114f5958232e46465e74b0c708d1f582b19adb430cb73291b0a7859233bb069e46c91935a5b05373113646d9e12ac12336b13223582798589b53c30536a79e647599287903ca6e471b099236cf45adc458991663f888215128b5bd9c33d6e27596b18ec0c9a83ed567d1969389d843a9c6e630d888fb2762ae7f232770319e26ecf599312df3b2a6b32772355c6c4cd324eca9c6d5649d3b67b2e3af7)
(packet 8 8 13 0x91c0c85c3c0fa5e9fd362f58e42ccb4e885af45b89585a7607251238783cd4f232469fc949292591cd48894f446473181c3421491a6d7a4bc4bde64da3e1a15355a163a5f4becbc29273bea973114a918730975ecbefb3d117596962f426d7aa59e8af09539c2c57cf443a46bdacc9582055cc4a0ace370d10602dd864f2313b91c6d562cd3317a1538daae832765c75ee1e74119e52e17311ef2728259d8212e8765898a556f2303cc9b9bc2c6593679c6d6d469110ca46d594da557a14af30cb91865a3723aca1c444b7988b7aca561b2523627646d9e8b236b15b91b19ef765c760769))))
(br 96
(br 134
(br 82
(packet 8 7 12 0x32c45bcc26d2e3cd172f2461e68b30cf46598632e470f04c552fb88bdc4c525a792325291a6ca7894bcd8e2474f369ae960db310ef297bc0c12e5792a8b15735b2c79865cce7a530858859f4febd99a964ce5e9b8d892d2e072d03fd964620c7993e8b21691899b2c799a5162471b0fb34bccfe9b18e3f916c354822c3bb1de627597334b84d8fb53cf68dc8c22e9e53d575a5370b09d4593b0358dd169b99bce0721)
(packet 8 8 13 0x81a1c43d361ee734c881a1c65bdcab350732ea6543c949d93319723c0a0632c27e470390848e06b116211ab181ca453ad29092340c8dda52132d364a07d65c3c3cd4e7b8651367d58c0d2d9aa748f89b26ec32ceb0a9c27e7b93dd65230d619a87325c88b0c8d9559dacc61881a2df63cc5b9ecbd4182c6bab302ce3757889ecbd9e90420679aa5161627b619dc978773d8bd04b9ee9b238787f0de266221cc973d9342c6664cd4e5b2664b4e6bd8d89494d42e374b27653e9a4dc85d3d3bcac86069b3e8c324e39845c0c7322281dd54efb2a6206c35d49ab314e1ecb716e8b7d848d4f03799112d67dc0d874f2222f55787845c44458bd39a66373d02f69b238795d2f44b617338d9692fb5d5942af47ba957a5de418e5769b23444f68d9e74f81a6e6295))
(packet 8 8 14 0x85c0c18f4f918919ecb385c3c48eb2137594a923222cb7bd7421733052abe46858d83f9671b14e1850b034383da74852cc13a730513ea15371b2521f50b034a81ed3a42966952221940c73d8e6a72764685a6d2b03ba8434c42bcb658cff3d22e91891a56f7590ca9998e1948588596e6210eb29b4ac0ebb251e6998a509baaccc266973e8991a4aa9f50a1f41f47f4dccd4a58d2392cf50335852a964ce5e0ff2559c6c46e470343825f1b79ccc3f87f3989ea6c63a37892c89b1fd4a9916e46d660fe2dcb64cd2e2d32539c6d034d9f52b2d))
(br 144
(br 98
(packet 7 7 10 0x1f691adc2debe85846e9e7d29e2be9f99bee46cb16546d3225b65032a6461d361b2313e48ca511ba7a5d3229f1b67c7496aae32ca596a92361173329233d52fb13b819571b0cf236ab548c3236ab4eb2e3af7)
(packet 8 8 13 0x651869d09b99b1c559662a58e0af45d3e061374f09d2e859bfc4dc8e9a50d4f55b1c4f6c253cfba6bdd0b1b29e4cc30d16999491b57899a3624cca46d56a9156116fb0ce4bccd2619d869d7bb2c448988e4b34c861c0c5991b8e9312cc8da06cf20a64b7548cb133495963cc650ee2b30b329e5330324a12e770f7032e8af2072d4cb1c618a6a6e4a584559dd8e4949289b99d341165d8ebdd960eeaf55c4592665008332beec3658ebdc584f22cc43a6caac74caa54a14af3276132a565c7424c8b32892b2cb73bd341e67b4c8f3264799d43ccf6a591865a944cd965bc8c588f653bce9aaf0b165bdc99a4614ac3978fb2630b92933152af12e54cb46190b4c89bc6caa94d92d2cf70379b1d3b0d))
(packet 8 10 12 0x30c8f92888c6d2b0d07d8b38dc461a3ec91af433e7625e66cb196598bd31d571b8ebdc1255061af319679ccc8d886c8d9653c2830d3b9fc8c8a0c34ef3379aa69648c558619e5131104aaa4a57990b24f23246559e6bd8dd2c4cd7a2f5e659cbd8e2b60f71d91b0c07931e82ab0ab54b0e461733b81c442be9e2f4978bd91d056618e474639ee9e53c4750ac7a0d4c27b0fa0c8d571b0156bd43d4a282ab156c362aa62208f12e25ce225ccf4c9058a11e4ed566d52aa49a8ab2067b628ab24cc309749ccd4a9d8eb2def2d))))))))))
(br 98
(br 120
(br 124
(br 97
(br 81
(packet 8 10 13 0x49527093a2f09a5ccc414f32326a4e6460a63bc243bae41de72892d8690f79289d8a9f44955a4967b093c8b5cf42dc9419f09a5c542ae7a14e1f4bf5f2ac3d956ad92c4eae8515709d9ec9c1ee7a459e67255c3390545e73272d8bb8791719e8ba2c1e4a1c25770f22e45d165ae1e5b9992127245e870f0ea4268e425171399e915a68add362e79a4c9df693246ab8879235360b393f6e62e71720a4962e2e717a69b4fd3b85d04136c5413a698ad3449e1214d989760b39448a6d64948999762a455474cc47a675792c255aa110e9ba121ee3de8f210b63dd572789892a7aab91c441fe121e494c25f64dcafd0e1e4350f9983fc543fc3e46cb)
(br 93
(packet 8 7 12 0x1e48baac82a944142052b194ba9d0de14c174de6789aa5fa1e4655b8a5037c94ea8b8929d44ce4b290de16e7f5720c4c95c155a9303b9b6562665d2525fe674d1173bc942626d44c156e2424e6532b26640905113abca489ccc4086f52c86871511741521959219981d5f693057ccf4325a2c36a3e272556851d022ecad170ce14baf99d162751f0508bccd39568931267b22e52d0f2e9179ca3e57137ea84113634fe4208155ab4559fa2e67b2189833c844591347aae5711)
(packet 8 9 13 0x22cab131091267f95d5c22a875085b05d2a641378878499d274312b49843ce67922d0a24ca610ea10879ce56930b5c4eca8b33bf42432b116fd1260b73f45cf50a4ac7f091a56879ec3c91bdca656cfb0b14862a43e7b2b33c449e884a4c8b8aa464849ea428b067b18ea42652938784264b337bb2c102ab10f9e92b2d70f8994dfa43d6e0f27d2055a0f6f70f7898f643c7b95d343db3c07929cf61e1ee5b89aaeae13110f2d916b99e8b2cf66655c5ca2682c9c0e6b91dc3e56fd02dbee1eb722e4950e40ab5261f6b7121127053985d32bf410e92974aa494414828de2a4164a5d84ab5429d)))
(br 101
(br 132
(packet 7 7 10 0x14b9e852d5b2594cdc27d472f15710f1f518b1b1c4994b096f743a8e5e43d6e10ea315ac71119ec3d5743041b1c24e1aa3438aba8c13d3adae3e974f8ad5b854d8447a2a0baa921aa38fcf59f3313e3dd9e2bc975589795658c945593e2ed27055690f2bc24d52cf2669f07387888c3d2e57aae7b2b)
(packet 8 8 14 0x27c3988fcc52e15b296392b54deeab25691895a4c8aa0b1f21e27b0f95a476323e54e5627b1191abc8f90f95bdd562c40f3438787ba5ca9abe5644646ab12357a7e9e7d10d45552878cf95a2c2c5ee1471f9e88b23f6d1567d568b12963dec627c5dc467a1774324d5b1f0bbb1bfe761471509f3f847db4ab6396d27cab51d2e46181a3c845dc449194348eda1772f48ec71595c949784deb7351773d9092f52e1a0a3ad69f51d2c4399f63147238a8ab1573b0935ba772987bec4993d5b812e9f8fb044959e0e2c14faa4930a309351c7d9e4bd23246a322d3f6307991cc61a51c51d3e20c8b25d9e5be0c27d83230979c58216e97a2c11a7e9853ec1438a90614389f2a4a338b045368e51e568b67d6425d3e43d2625c4ba4c4bc8d0e05494d2e51dac4b95225e569367d8e2b33))
(br 125
(br 136
(packet 7 6 10 0x48c27abb90dbc5b8b7908ab08ad0e43175d8b163850e2b2509f18cd73714157c8d476312b2dca0a57178a8b1aac16d45d0d569dc867b0f09aa4aab8a92556892d1c56575588cf3fe4315a6923226919ec2eeb72f8685b2bc43a4c24d524bd214bb3c4857643d21429713daae7b3f)
(br 91
(packet 7 10 9 0x51e26496133327b0f0ad92a843b88aa4d3a4cc53a2c99a761e2741a499c25268910d99929879dd7643c424a3c56c33321a2674d8a94118a248484ce5f099288ba74a5a6633869dd47490b6c3c9ba97159489191343e533d9c84de2f63146898a38bd2e4aaf)
(packet 8 8 13 0x284af26649cf62865e9f24a57aec1ed8e1ed42ab153157394b81bc6792852c9687655d89f5786f2d64ecf62765e4ed2f99a7cba21eab438a51550958a4ca49498a8a716550aecaf928a72bd6220440ccc1ff338aa5d9e2967b1330b67f2bd625327649cf62773397a2d3ec11099993304ec4e9b27a389aa4b090164ee274be93a1aad421254de2a5593749c5c45e73235792728f0927293a670d0a5246a3cce4b1524e608578d7092722ae4e7d58cf499852c9eea49e1244c93c26728922e4f4a38559e67b25848ab12fb0a943c8ab44892c25624bd4a33869de92a3)))
(br 93
(br 91
(packet 7 7 11 0x4be1ac1c5c43c51a1b172c886c5d6584a4c212638aa1e28c44c562ea11fea9846d8439cf47e88d0ee899ea8c4251263af8aac842250615a5d282a4a24cf1503bd86970d8bc7c94893a089d13a213835785309c9152a41499e45582faad2657a067a234479b45791e45d167915e4cd3a45c5092733208712428b52a055a3f44267b1121213afd8ba8484a2eaf0999161245a4d1313)
(packet 8 8 11 0x112fd27e7b21e3dd17a198c4942e91305568972421425d2260a6f7ea4c436b29f853bf456c95fe3f43c92f242fdaea2c56c95260a1bf4df4b8bc4c58e3e4bc4365ec12762bb21508a0cbceefd378284ce83182106fd3494c7ea5e637f89294c8b8339165d37ab4339632982a8ce5d37bf5273312a486224c4549032547946444a5a3c44553852221bd1e812984867b112be2bd31a0837c7e2efd4493923437a04408de5b21223c8b40c443691e2f8de40a4c52a522db398b9298494b4e4f792a855a12695125aba265306d1266f2427708b5291f1bc8281097a182a91f52d0cee7929ab47e9051579ec46b22af15414496aefd09ecfd2b11a19ec9d9573c89522f05498a5bf4f722f3989a3e56ab))
(br 85
(packet 8 10 12 0x1bd5ac71ee45c1026bafcf56eaf12b256935790d0f625cafabcf62225caf09d4b95e5315b9ccac578851bd268ba25fa4249dbdcc71ee4461223f0944a5d5a5b1262bd113d91121e7bced1e4fd6e07d92d243de9693daca5a1f3b298fd24a56dfa8f152888a74e5fa539589327b1124e9faba0668fad84ec3e5349bf5120f6a10fa812223de769731d5a8b24e3f66247c86a9b1105f13a4e7249c8b884d5d2739b992722e49d27392588bc7c8b22a86c2488bdca58939c939273418689cc5dfa31c285aca61f49d2fc7c849169356847e8688d048f911afc24494afa5a4e2af5f1129d8fdae7aa314b518a343c519214ec145096d31c5d696a38fc555a2b54145e7250c578f74fd5b491124fd5b4127f0d2c64fe9e53cf6222a4af053cfd5ac715223d5e08fcfe86ad63a064b23)
(packet 7 9 14 0x2468710948f0a15b3322f1fb5a7c999179187eadc9190d5babe964ccb72832312548d3e2bd6f4b9e9ac14e84cbc84c9ee649cb64f527918538ad92827c9dafcf63e29c50b065e4bc3ea7c41ade7212f0b73dafa7c8689d9eade135714e424b62c65e5353f27b589f0fa16d5b2515a15f8fa256f09a59ec57893cbd0f4996b1472b71793dcc99d7c1ed5f4b4f8932d65ae670f07b57d2d6e8b))))))
(br 130
(br 97
(br 81
(br 145
(packet 8 8 12 0x53c44d2c4f87fa2556cf08f0433ba449e53cfe29e651594e6fe5e6f64393d6c065a59accb5c8ab32c5b9ad12142690d232d1e4e6528936853a1c3d6966b08750aac9a8871fe52cb2ca743e8fe32c658d74b218cb272ac8616b72d32ec32706b3b8ada7b397a9270f67f9680ba5f47aad974b0a4d2e864f69a246720ee43b2c87d26c6b1368ab21e244ef4940c3d87f35bd43b90e2344b21cfecb2c9e4968897aa72296221fc272aebd4f259112773d83dd4c3bd6d56f7)
(packet 7 8 11 0x7f0a18ad5c4ddef2f097c54da1858ac4433a4d122628967c9c9384c4bef7afc3c3f8cb2625ce7a2727b16d9f6b938938cb7bd34a587fa2597319bc0c9692f2965ccb529528abcbe2a2732d25e96c544b62a139489b662659e879252a5142284b24b693155687f14d499272d96421f434bed68b2aeab12f2192f2caec4465a4beae08b23ce488aae4f5b1424c65a16ca1a1856d42b79cd2d1313))
(br 93
(packet 8 8 12 0x13d88ca42b61f2525e4b5295b82e4d28f0794685b48a9c3c83d9a43dae5fa24d6e9d9e92f1565923c4a4a69b5420f6a14eadd1252444a744885d17d12451422443c8ba9d1265b2192f4a43c9132d379b44886f97893949655b132ae5589d2943b852d2d16a108b13a910eea1379edfa3f488d6c44aac5085d274ab3d8ab44a2c4888955911508a17a8284de690699ec953a6d4787b21f15294849030de932c90424c752c921424f65286d4e4a59486d0b28d8aa842e9214f53f3da2a4548aded4a7907f7a8369bd2656c468cf112385d0412e9b51e2942ae4733a7a5d3ba255b2b)
(packet 8 9 13 0x1dc8b05b28a446588947aac25645c0d1e11e7bc4423d9f0348a7c81ab60959b445656cb2ea2d9e10e45516ad7ba840d74b2d67a1a47914b29959391720f68b49cf414a8bad92706f4582cc561eb94987b127539b42928bad975432b08f22c931ee7a263291731332849a3d4d4a657037e87a9170f24aa587b1268b9ec0d6e2d32124739142a4889b8c2424c4264e8b3dd43590439e4e627c872d8539ee793d9455a22c459fc56a4c22ed72b48c418e61719397516f716e0be93af88aa4e5691c3c3c91222c27d12b926eb79885b0b545cad9e27ccf13e7f91c0d969d)))
(br 85
(br 145
(packet 7 7 12 0x29c92bdc5b9970f222658f50f687c454e9724252c5364347658b78b83ca570f92abc0f28d928a7888431022b63f2565b1c4fd1212e8da18b156c7b89388a96cfab188a2446ae51e11f44abd6e25c479f49d11a1634747abd96b513a3c8cfa1a221aca594cad33e4a23f5323e93d1c4464f5b24a1eacf47e869cd2e2e10e694e44442f9a4fab9139579114e4fa23eafa1a256aa3)
(br 137
(packet 8 8 12 0x2d44fc795d9b488a5c1169336adc1725d7e81f502afb49ec1163ca75fa0de811475788d4bae44bac51e036a4d02bb08d3cabd6e1167906b469626d0fa1f4f2975194ca389caecf6528972c4a3a7e2bcbbab9ee220a5a394c4b8695d8bba5a3c15eb94f95b9c9edfb2b15e2af498485b1092daecf625a6b47c49a2c96a7250d3a12731a6aed6e12e5796c1a62e4b682bb27e93823cd34b5d9268b7e8a3a2c5aeae27a1d4fb57a3c2427b5749cc41fb17a5cb406b9cc26b68b85794149ce421339ad8afa6c468f270be11725a7534d25fa55e231f51a242043d87b93a2cb21767b25c82058ce4b21b4f250488d248b896d2d3fa0db5125b0a097d7658851cb48b44a4cfa14645a2479528a31622c5539f9b4971464389e957a4d1cb62234130b3d13f889579684fd5e3f4929a2612ad)
(packet 8 8 13 0x2244b926a1d04498e60f2970f7449253cd5ca61dc43cf216a8ba12774494e868d0a0a24d22121a48188a243c9b51a24a6d1fa56e1f4149a3c888fd8f911496ae4fc51ce62964b57a19ec28284c545a88784a25462dd5e22aa323e67823e5fa08fccf51d4c9296a578a09f42c8af5aa24a09dd4747939418788f096a0c9398b1c9292744abc163879bd26979d8af11557d0ca389390998c7ea67321e153849b58e31c43cdf414ba4e56cb)))
(br 101
(packet 8 9 12 0x103494a993e13e898fc244688b4f89188887d2ec248b81a7d2e1ec91a7c49a2ca987f27e07094eae43988ad0dee2e51a1cc40c9d2b273232862064f2f28616b2dc7e0691a352e3d490a3e9193124f093a860c8d1a8951ad450845a4c33d164248b4f8a3a2c55e3f093dc0d3a0f245a4c2d5098a87a8a198a361f4307b8fc0d760b544c0c2563f1516b2357adc84895a3f0904b419fd3e4bc3ec8c1e6568aa4d8e212b70d222461112919fcfa9f5792314c8892f15aff8a893a0d2567892b3e0610e21d5a929e6467d1fe49d9e15d7ba1c21e2affa1c25460cf3e860cf61216e832066344a5410941c9d9e22af70fa7ab3c4d58284bfe863d4af91a8d6ab1)
(br 93
(packet 8 9 11 0x6f01b54ec18991c1e5261e6261e495ae62e2b4569e64a5d06749a262572d12ba4bf62e89131448a1304892c898a0424d022b5425914e43d167922e2856a890c8b51bc24e7a28d128d0a1538ad9282ea56127b4e92d25f390b24e51548884a74244f6af3ccf4424f6ad25a4fd3948851cb52f84a248a4a52128e252c1286abdae3e1424711fb596e7ea716b9f86f20e7624437ab687252264c68609d239692da467f092124265a14d3d96509929094b68e13a2754e59122879bc2467f099484fe134313a50ebf258fa3606b7)
(packet 8 9 14 0x14b3e9ec498a6c45574492f01b5276ba396c4268e0daa7a6c9cf627b2304258248e4b1f43857c8d3e5b18249456a84da21aaf4f9ee96b1084dcc44a0cf62635f87844a84224d6194f6afa5adc29e221faa7678af5b93f4f67612ea70a788b3c25d4e112af478a756ac6563fc8490998d1c33e7aa3985a18b727b09496af1f0bec243e8dab10c1274d2a767c9c1296084e506a72ef25919ec47d822943ec8e4a9f5892312598a471f10648d1aa7051e631f8488d3d54e7b5b8830b59ca4a6b24a4961250ebe4c43d912fd494b71f67d2d4627a29e4b6b1822d40d311b0a9c12d06a3b2c9c5a8a79727b888a714e6d11eb560caca189d6789cc845666313a38c3a974713f9ec9456a262b44ec4c24e7f0f46ca6d627c3d92d9fd1c3b91244ca6cdcf6939dadd1703)))))
(br 127
(br 88
(br 158
(packet 7 8 12 0x2ac2ae3633e070919e8d8ab4788f25248c88a369196d9f0365aa4212fb20711499292271105342a463d557212424ba4250ab5a1c6d5697047e8315a587d455962920ba7d54c5452e47293c82da66cf1567d87dd06671584855a537d1631975da0a6a2de4942ea925f8fd0447cd557152ca4395652d4f94c8c84a460fb494266a13584d5d4f888a19b4a5a13752462ae872594b3e36a3)
(br 86
(packet 7 7 9 0x237490754ba7e3c94127f650f35d44c845588daad2e1870314951c6eeb2911ba491b4242dcf61e5961467d1476755d26821569706d55b1c1eb431427ac6cb2174daa394c540661e51aab639132448aa4279123454f21e582123a4a1e372906d8ac254725)
(packet 8 9 12 0x4a411295a0c546093f4cc46c99a374f5194c21d8e77a4c94889116194b4559632d8203e9eaa32cd24558f551ca6360a38dd24526572584cd427e8ddd65211248d3346deb298a9294264a2146094628d12a522246d2eb912e8d851b0c6e28c51c6d0f099a80a3b3a2693290cb5a9091562e48951c6d0a40c29290dccbf1b888658a4a2636b391b2fa8d83351292c89f2ac8891b65a8e9e2d231e525927646d964a4b34f3bc94fb6d051aac08a46c668751b043051232c49c5cabb0a34149304fb4b246c714951c6d97298a8fb0aa9ea5d0a55cd85471b0cf8fa2a286a384850d552e8a1c56c2a38db2c4251f8d90927c9487516e12a365b066a0ab8da7628e06213652468dca5974f065c6cc1196c794cae4b5d)))
(br 82
(br 81
(br 125
(packet 7 7 11 0x11b2372513599a4c58c9bb062a287358dc4422b498d891c9489890d3e36ab296a3c5e8250c8bacf4f25e63d1e2207f1e6e2450639e4d21e4ee0ab299dc7912513490f61e453c924d3189d0d2494f94725c6936ae69a46c8dcd450e66c729a194893d91b3bd2e532d)
(packet 8 9 12 0x53427cfb03077448f59783ba45fac3092c4e060a1cb63f13246c3a59ec274a5cb5124942831fa1d2e46ab0c304997652ad1fa2ac7ed2e5a89898a099c358531ad6f4b11247ca68323e17d269799aec3a94f9194353c3b952ab929531eb432a6504a0dd69e6b11a90aac9a846ca5ea173a097394d265b4b8b94f14f1dcd69f129a49158f83bca69e331ea096ca6966ba79039294110f4b26a8da4c8c9aa520b93d9de8214c2a65a1de5e2a4ea43a7a5ca681de9f29a589286967d341eb7721a3f29a18a4a266a17d11296770aba24be50cef1fa0aacfb1b))
(packet 8 8 12 0x25c92837a3c494f721959337da4c44c47d2dfa252fd08d949ec19cd6a981b0c3da2623f138d8a0bf4486461be26ad63aac2672d26715a6a3645c41d2d2a106498b996a5315053a852e1354a5429799c6c4987da4d2e3ed07119791b2364ad8646cb936d3444cb47a9033d83c9b4445124a4f21e4db2d41adc7d9ea1f63098c8193d125343d9f7293cab44b9064aed229f1b2483f8f5418fc2ea4c29e3f4185d4999d5224c1ed5653d2f115c8931337a86749d04a09ed12fd9087dc848aa5b410c196ca48d8939983dd6ef72b08da689312624e4a5d94ab42674d23749568ad4465a12d3792d8bd3455a5b417ea2626bb))
(br 136
(packet 8 9 11 0x7316b030d64fc94ab47d9174b5428989884cf4894aaec8992f7d890d3cc122a14f35a267afb8da8c5388f8d93d2dc1ee56938190305bca69e4f54325a2267b4f3dc6d46cf08f958cb5493f2a45ba0695c847dcbc9687dcf67f135d91320737113968678abed46c31214ec47cad135d82f2fb96d351563811ec39ecac638c75dc4e7e27c4b8690bb5aa35123f5533d095449522e4ada3455eb647d0f414bd0c47844d04f64f47d8b953a151f4bc4cb18fb18f21a9b41b79154f45c8a929ab99ead49a89ac567b09ab896c8490a133da7a8e36ab)
(br 148
(br 70
(packet 8 9 11 0x1752123ed2c2864967aa7c6d46a720644d2b0f53cab57625b35103aec2484a962133d929b465852e47753c8f50d34d2669ec953a226125951b0c11361c0d3a12b090f64093b29713127334e94c999574ccad3c8999654b89b0c3d91346c99d3cdaa75d840e3ebb266fb26630eae1ea48e5a7130697a91239e92d44a54a5a364951b9182253a69186f5a696546b72121eb1b4b829e37135d833d138da5c496268daeeae0f31332d8e2263ee872d12d89d5c2471fa191f65d2c8ba3e4269e17ca1c244b8be0be59449f6ae3d44d5430908f97cb27da5c6d46ab)
(packet 8 8 12 0x8992144eca9790907948a9e7a20c937daec8d8956088da9a60cb481a36fd14e182a71e9b4d246c4b51249bec46dfa0dd2aa73da8c44cfd5d8cb6390911f1b48c3f47a895187eaec65b1c3ee3684a8eca0899ec4cc70f556a5c3ca1217c7725c3ba2636a31095190944d94f6262fd11e3d52ead11b909fa2b4fd4b8cb3f58e1fb1b12da69fa7951a248d8a5b1d964244bc6c8d852e36fd22a2546a9a0aac24e060fb29b2d50adc3c9261427944ab48bbf57644c1c65a8929652cf24f6133114da593396c8d46c31263ed4e2069d12627a934e933207692073d53883266937daed6e05bbed2649626bb15a7ea7ec7050e4b3d2427b4e8ab9a5763f4506767b4bc6d5609da5bf4ad1fa65895c9432cb761e9a32d9f214ec0c296a113d928892273da6a756e2855a4ac818d69d7eaed8681))
(packet 8 8 12 0x73448f62047b53aec12b154b51206b6094c891122672d46e4659a48fb2373d11b4ac5612a30244b27aab5764b444a124cd174241f67992c54c7490898a892a2b493ca125951b0c2e513428b75d90911f3988fc562612eb90ad8fa267b1b5a91332d8e47c0eb1b9ec2444e862ec2b67b498d8ad30cb413d8fc6e124b447cbe17c3ec7cb315226a191363cc452e3f23a49e546ab16a5da2a2ac55c6d2f22a10a91aae373da48fb0b58db2c22596224b98899ec2636a31969789d22b4924b0951b0c8488fa8d9617632d6a7324a84a864944250a972eed21728f27e875acf45048fd0c33d1e5dd2d12a38daad1b35)))))
(br 103
(br 136
(br 129
(packet 8 8 12 0xcb21a3ee5a892524e559869c434886c9c65cb68e2a449eb34332853e3655c65d1e4f49050ed68b25ac393d9d12a314e4ad861970d1634edfa4ee1a8b12b4f9872da3845b2c96c8ca7c6ecb2127692895b041f52bbaca45269e94c969a4fc5a851c9d834786ac49293912744d24548a3a7c969a1f74312e236a551d3e5a2734f1965868e28c97a7c9c25d161edf73f054a7d173b86bdc53a4a2a4b57d8cb9194f1099fa9e8b097ab9231ee9ea38d94f23628d9632d1f231164187b7dcec96921af897abcad3e14efb13f7dcac47947236189cb053f109212174b6b54788d92b8496cc14fb2c53b0c23c424ea972d74f8da8d633d)
(br 141
(packet 8 8 13 0x4deca0575a8e6a717297bbd0c0d2a90fb5098e8625c4bbee46cb24622c9f3988b13d3493e735a890a5491a7c2d6b20ea631ee86b14baac0d349868b5d248bd0d521599bd348bd0c868ac9d496d0c8b83f4d2b59bd355284d84ca434525fa7d0b6d344beea4d6c749adc5ca4c25124dc9bd345592f3ecb41d52e25f639bbf4525215666e2b32d07b44d265e112b19cc369e2c43a95986dac9c889a4844de458d24fa1622c692a92ae4349521a659b87522ed669acad43e89f549220b51f513493489cdceee565634f292548a94294905bba90ea9448adcdc42912abdcc1ac8f3a818d2f2f09e449d6b645d8cda56c9bd5cab94f135ba9d56255c8b56e5f730a9ac8a791d3e1d56225c4b91e5f633ec267aa3)
(packet 7 7 13 0x4b423d2f3f1ea5967a0a6a992bdc96852a8dee3dc7ba8d5623cab49e56c32c64d52da192130c2c6b15a9273b0ca06d58a0d464b8b5146b17a8b99694f146c37ed0c588b15a8a32d61b2393b2c19c24eef43348f627b431fa939794314a83029d1777a19ec27b434587b39cbd2e32c4b6c34313e1cd52c3048cb6861cd872f1624f53e2876d27f6342c8deefb)))
(br 148
(packet 8 8 12 0x11732c25d5212f43558650a344aad4b1b19649c25af5a5a8e4622d252423f52eab25a3f4294fb2da7a8e37011461539e9252e73550a8e3630c0ba8f3fb2c659254d4a99351125d65cf636a358c243f67e16e658cb58c566616e50ddca7ccc7eaac9e85bbf499a34b1a7b2e36fb0931bc37a2d3a3f4c116e3f4f695890bf5ea9d53890bf41bcd624ea632d873d5489d12e5ba9c52d4e1e5258d860cd6124d54310960cf4ca30c988b752d1b9ec251223f097aa8d1a14da588951c6c5b98721528c130c55c424b72554b2c425125d5ea47c84d2c6192717612cb2ae16ea7a6a471b9ea8d6303)
(packet 8 9 12 0xf7086a5d568f3044ccb53f81dd1b5aae440d6a8f4bb2c80853922632c92d05ac6ca30d44a8c618c3086c6d1ecb5a8cb10d9fc6d568112e61897558f540c92aac8090dac94f81c6d46a529a46c799e832cee9c9f42e8a3a6aa64a13f8fcd44d6da13fa69b552091b4d969f25808c3125a692547aac0f5a79e69652636524ab7ba8c998fb8d87925f1b49d46cb8a8c32663053e27b2c61899b0493c6d967f05ca1556970a9658a73c8a511e53d6636a386ac4266fd61820dfac34594911aab8d83d53752a2ca594b55c8c9a9234d48682c6b7099aa26925241966f592c22266b0d96c6d4717)))
(br 136
(br 97
(br 81
(packet 8 7 14 0x1f7032d7270b99e8f756c4c938f71ee4a67a0b64342484a365a4724e4867a45e5aab8988bcb45065b6308d96956f77d88bbec3ee2e93dd449e06b18a1a2721227272ea2c51e2640d1393bdc34cb69a8926e29b2d8992928e4dd4d7bcb5f653c389a47d887cd4f70fb24cb4c68946896a251355a94213292ae4e8782de4d6c74f33c5c2c72515b6b7bcddf715094d1e0611b671ec52512225371fbec89a1c51cee24b4743aadef23)
(packet 8 9 11 0x45a844391eab1622e51e2ac43957479f89ebecab7bc8c9392f7b891a7c4fbd69210ea113d3dd568d5c9273ec55a4f2b84c544591a2c49cab5421cc91bdc8f55a24558219fd4a4a48710f95c542e916a5338873dc4bcbe8b08b21e56431264f50e258499ee877d887c55165d56850cac2785d259449588945845c861f170358e6fb7b814e2afb2429ecae1e872468791648c89a46537baad0a40c5886787a4c27a6b8190f499448786b45ca4879eeab65aa47b8b199d438b93f9787d9257bcfe0606d47aad2f11622c81067a69754222d5721959390ab90cf43691b2d096ca6eea51560f7211572bba8a3c85ee0528b4da2b5537796d341f66d1f651bb92516b0955cfe26bb))
(br 93
(packet 8 9 12 0x2d49488b318f6910fb1ee8681a247da360a797a36a66b21a22a813067a1233d252c114a389a4ee20c4887da0d4b2111f4189190cf5129521212d44964928a7d8e5a8d8ba5e818ab0d2772448684ab067a27a6d7aa345a8a0ad67a54d1525b5b8b94f97a2636a30da0d2b59f9226082acf65942422d095593d5a25f494e4a0c847d9268b83ec8faaeb781a09179cc342f381adcb49ca7e506433d1f6242b545c8645c46f02fb2cd351313)
(br 81
(packet 8 10 13 0x10f084a25571340c96a6e9193748ca6a465ec9ec8e5b4781925272b1a9f1787bec4562e4dc448aca734d10a4a9134134ad448c919dd221dcb942896a6e979a4282b932a951625e9bbf4a0c3486cb51317ad8b50ce3075b7dcbc25e4be6f638a94125efb0855c8869fb415351337adc5c9793d10a4354d52d6e6e62c30a69141b1c5c9f97a7c8cd612f7e939869949190d2528d9cbd446a1e3ee5e2c66d2eb2991cf54e1595ac341b67a8ac263f1b)
(packet 7 9 11 0x3f453a54338b18786b12aa50859ea9d16fb11248448516fb13d536428aa46cb87913116284e68aa46cb08fd6436cf4d244c7344aae3611721023ec723658892128db05173d81ad412b3b4584ad4c7324208986ad52b23081908a0c851b44c4d5624216290ad69a8945496844a3d6b23658449dc7b1233baac8195f89a2c8984ed1744bf6c66b1622bf134484ee528987a4df6af))))
(br 81
(packet 8 8 11 0x49cb796a860fb96d069a891ea96c8c3d66642442692ad0a1d2eb2f512992929509254b4f2fb8a9391eb2909cca4db2d1ea369e646534a6d24a593984cb4f5097ccdea4349c9846396d0452e66253239ccd5128d2463ee2a4354d21f2315613319cb743a592529a897dc56922966b48deab1133ad8a1c9c897d87e9e4ee28333494a79293290d3b956fd28e147489dec612fa6d6d3593807d3e6b0ca449de96fb96943045d2e5e52cfd328adbf4b13cccdeaa5)
(packet 8 9 11 0xf5a196c08f35d2d4afd02051329569294b56e2b40ef4b41bf54a8b05b5681f6933ca95fa25313968a522a86ab45843b9434b52bf517271fa9a93916d4eca47ec569a1fb290b72d93526a4a64a8d8aa1ca1a4b2116e56ac6920a0c555b433f5eb0f16e4bc96ca411a93a0d347a9093d652b74487dc8423d6e7aa5e8d8a89d4b4486c61175ba5841d24ba6714fa58a4975123d4f2ad12d4cec214d96a0c7aa2c869f677a5add4abb)))))))
(br 126
(br 130
(br 96
(br 121
(packet 7 7 12 0x8b11652cf70314b2d94b212653fcea22c53a0cf6a31421157dddcd20955cc54284b93d89d115a7a04d2a7988a7a8ca715d8aa2c49e5e116fb6583390315a79ee5212bb0c548a88b2bd4f3d7ca9424f1112788cb68e1cc4e9bc40d3a835394728ea115b96c4c1067b4ac451f51a644dd464ad1f7cadc24f3788865cdc93c4c29f039bc467a1335d8f893a7ab90ff448acd3d73310534a6caec28b5cbe62a9f)
(packet 8 8 11 0x11f051d0e3e95b2ca583da66060d214d81a9cf65d5d8439e45d929819bd9618eaf13a2e5427b82773d2e9be2ebb23e47d3e43c2ed0651d2e2ecb7ca9492a123fe3e8882566294a9c2252a9092594d2c1727b988a30de7b94853cf7594a6968b818a525e2129f7bc44908a794c0c12f4bc467e2860e6a73dca6068b7d87bcdc90a3e7b82d63e3e62f4b519112535308941a7e4f432c24a44bad63f0365b3c286967f8ff0f7135d81dc9f2f0c2424b9279ec13e42a3cb4283378aabc97aedf604de8eb996bec398815ca4b311424ace622cb2bed723ed132111f4f52b53827ddc529bd164ec9dd2d477dca44de8e9593b1f63ed13374ae4220c61e8e8b98a7e06b7))
(br 124
(br 121
(packet 6 8 8 0x52c49d569328e30e7e2d72798c7c2d9161329355898c4e961569351e4ea11022dd424949dc9caba4f2941895a4e9327f1f55abc10937d6e3a8a8931266f494a3cc64e22a8b49c458a1b2ab626c7)
(packet 8 8 13 0x186a5a581e56d8fa962e30c8baae1e12152c5d7608b94a4d1f12eaf14243d1752aee76cb05b9cd5e1ef4325e93051498c3127215289d2dc506a6a54486915398af42766290a4d3223e4ec5cb7409bc274de5b8a9a5d172dcc62e43182f4ba641dc8f2a828c24479553a2e54a6f49857c6f4599c22d3a7b0b9ba89324e2e9bd3a8f61a8423d862ee8113b949098f8a12af53279be8624f09039c26a66f2dd262dc2968fa19532c75ba0a249ece62eab5dcac0ab84aecaba8eaf25e2ad5ac7a0887d6c55855a96655c91f55c9313240a136f5dcf41845c957098f88f89d5ec257689988a0d344e5465357755022e6f4eaeea6126a313a4c498ce69abb55a24a48699c90938856e3b3928e63d04f218611561a4d47494eab414daa881a4a62b90ce06661a751f535dcad4313))
(br 92
(br 152
(packet 8 10 13 0x17d16f303bbcd5640c0eef355a2692a313a22d56bb097a5c7b1e671959131e65dcaca623a16e5ea7606651033d28e798ab5dcaed6a70973d932518cf6587b0f6a712706b37c554a8b11681ab6a379d3c2255631ca1aee5615355a8c4aaee261273dc441be56c779c244788ea5d9650c6923e256f78e889079a1a54d2cb0974092d9591d146379a5131355ad40254a25b309dc3292147c22e96a53b9e47f87b0ee95ac88b23c775284abfc3b9744a88b3ba94f2ab5181ed322449d378ff09a4e9a48f975432b0f7528992ec841ece618484974ee1dc3b98556955d8911162fa548994c23f4b819dc03fd851e9528cad6ac3)
(br 144
(packet 7 10 11 0x126177abd1cf6ab13a49c63cac424cf93d0e3a28d3ecb0579774328e2a126af9d828696a35b8584cba1ad59efb079ae8bb14e7927695a5e9247c3ee6e95c556e27d9f031277d8a519eb50b528df653a791723f033b8132a13d8ab1bc5d52aee56c3)
(br 136
(packet 8 7 12 0x13f154e502af14aa30c39589f28e9e52a844563e1dc4fa252a4549fa2afb5795314ac3139a69ed76ab17a534993ed0219e5919f779c843ea6ab33e129717a1ecfb22d4a4543f92ea516384844a663e272c32127b4aaad761a451d1fa48fb5e9ec7d96e3ec6955d355e4913e45546293152f5423eccf4ba4422d3e1e68907b94d0225438a062a9f55887cf54914228d2a696192f13ef324f0332c7db0c30d2a254d22269f40aad9eb5)
(packet 8 9 11 0x33c4ba4e969445785bcac619f72d2886185b9ec2759ec328cb6e29127247ec232d2ea10849155625c61a8d4a2f4a30c351a94f2174679865912661af53a2a70f0ab17679a067b8ad84528fb25d5e196a514e16e24de7157dabec27940861c5430e2b394242f6124b94917b398aa743ccb630e3e4b88b32d4a18684c7c970f38ea945b94715b09e54233c799772f0cf799098f94f0b757bee2a7b0772925269f1551b0d2329))))
(br 132
(packet 8 9 13 0xa085b4bab4c304e96de63cd6e0f2a31467b61cfc1ed6e2d586444bd1862ec932f6a69d898a5adde73114628d3a171a5a23270b741a8de62f4888b74ead5f6cf07b5d9fe1173fcb623c7b4eaec0d244c9e8f1dd46256775daad121f6c71e6b703491350cbaaf0551b84f2e8a4874d2a34488f913a3abc3fc5d32a8cf6ab0691fe771954609d21cd23b86d32a8cf6c39f856d56892969794b17b4793bcc55c4c30d6a0d2cb2ad8e2867b2823dadc60e96c31260ab34a744e975122b651e4e9d3daf5772b98a841dc558ab88bcd8e1940ea3fc8a613baad46096aae56c7055525e6a308b2f47fc8656bb988458444d28b0d23b9cd56b513a1cd6e49cada4efb1274fc4d56a32225088f558bd13a2972f5b8a49a54112b5355cae62bb4492f03dcad3abb0989fe4549aad2e99)
(packet 8 8 12 0x131263415e984a0850556bb52c848a84acceff08730a5ec75285dbfd22256c314d52863cae63570f330e3e81cfc31cab16ac395c54d22ec91122485568b1563fcab5d984b544d249f895d258630c1f6493d986a590834a9cb0bec3993f7d96f0652d9f73f348735db0d232905918f4f8aaaa252c3186bd48855a9cb50bb55b0e6339073558697987dc844fd377d9ccff28e1dc3b8556825f2b6ac93e7e9579aad462564aeb648497bbca4a4a7a4b52eff049ea72b58cce7bc7d763cc24cbb2a956970712a95a20de607dd653130839cacab47559ec22c49aed422ec7b4b8771ec44d2b2e9ef4155a958e99)))))
(br 125
(br 136
(br 121
(packet 7 8 11 0x51ac695a26c716556eb231c28eb70d8997731cbbab6a3948af95cfc054a8e5b5905dc304d6b751dbe5b3da789e82a532a3152abacca67e07f08935adc5593e7351dbc0d6a3adaa44fade0ab2dede99518264524d29f2dd476f60cf66f1b)
(br 103
(packet 8 8 11 0x40c14e738d89dc86068b2064bc0b93dc86ef1b13b14b2d2cc0d169704ba967a12ea59b93784a0c818b4c6c9f9698d94c4a93b4fc0d160e73f49897226f713e25e2639c6d5602ea4e5e8b13b9084ee5b3d2772135c0c2073d4f9131cd5626e4f53f214bd171b26e11627e1a5990a7a0668b44cc396bdccaa9086cbd1609f6196c45844d0d0737096a6f4345cbdee565210959694390ae60625c8e8e6ab0970a6a92ca8ea1431a5a27cac8d64377a193f81a2e36b5)
(packet 8 7 12 0x46c2a556c70ab156af448849dc848ab63a26b295024d12af2ee5b1313b8e89f065aa421d2e53a9aae5af712646d772f0d21068d99c2155b4ca2d1240c44c9094ea3966068b608b1a0721106225269523713579631276f46cb1844c6c44d8e822e503afcdc9bd1d2f51855d7c8bd3c4c93916a4248b3d4a91b89d4c54e5a95a27470a350cbd76b728e2ac96c0c0eeb09954621e653382ad472d1472f7baa4252a110d97bde420a18bd865abb528a32564ad298b99cf78a833956b904a4be5b49a8e1ee54e7b0f4388797aa4a3a422d70f9490d212549432997a8e7ec3)))
(br 121
(br 128
(packet 8 7 11 0x1522a54a8718e24c8b549155a84c95d3aa9b2914d948869ad4d96a9496c74f218e454a5a5a1c22ccf54cbca74f13b5384b636c74388d89f24e5a73035c9d3e0a51ba9c6085354976e68b97893a4c1270d0b750c6e5224ea58ed3ca0a960f6932dc2a6d252e52a5a7cb4489524563a3045f4c9272bc8da3b2d52dcd46651521ed414c894c6d4a30439abc8714a295220c193d2532a3ac91b30c938fe9f0c14c83cca41ed4d8dcb54aa3a5846ce645aa40ba9960893c742d34f32c6c195530d52a8e5e77)
(packet 8 8 12 0x31ca3528a52761e516a92bd02194af265220f652c6c1874b4088b52c554214652c9c5b8a916f2d0d224696774c94b0d0a324e7b52c540a79054b855183fa955e4f4b725e296b7a0d2428d6e1ed4b2d3c83da94b74bd431b60ca451889aac25a4f55a8d121431b4dd820a155cfcc124e548c1049cfe8216e8960c365a1829550a6652236a326eab33e3a51c2e85d4491d63a84578af15e931376395f5b44d057b09))
(packet 8 9 13 0x5ca8c808a12a42570390a749cbdd031513a3c92b4bc95a5ea99085dcb43387b9bd760795c96546524a3d853b2780a941762765349408a59fc126b92ae421567703bca4ca252ac8f32749b2e02a309180867a08b9508a10a1a7c865abb528c324caf12657877083a5a372f5d8538ac057b1708b319599093323625b4f998b55c8a1c6d0311b4ce5a819d49da864de66932b2a49372073bb483b961328cb1568d9dcc36d96a955321042cb439c6c8dc0d3248481c6c96986f754c063a4bc978425272f45cfc14ea612c9794d164252f2764265f2149ccc45956122690f28139c6c206c24a94b80896d0cc390c0c2cb3b3388accc999679dc0d16121b28791521a54a6545c0d4e0a6a52132f0ee29d027b4bb0652cf)))
(br 135
(packet 8 9 13 0x1ef3142465841b2c42506bba58a12670102674952d2e031561c5c658a9aadee045a9c6c126bb2a6831320835da648ab54a8524c15ac6d473d5b8a30a12d69a09351d34cab913f519155ac0ca99525acad87110f22664368247c4c54e8641947170ee3054623f53898830774ea8c95c4d42b75d837aa45d894a1b4107951d24948795066f3d52c5c508409e55eb76584e541a9cf423e12f704ae836354820d4a1cd26a99e8499bd171119ec24af4a93b7b90945d46cb01775d8e93b23b539cab4426a72b50847eba23f6b23f5da6d7c116a99e91fb5cee62146ad93b9ecc40299392aa4d1ebba9cae8313558ab156a30a9a8672273535055a50449a3f319ec4c5d865bdd522629d22c51b2cf254ca9a52ad50ccc29516439538983cb2c55d4e7a2228f11ea111e23d43135dcad86f9)
(br 90
(br 136
(br 155
(packet 8 7 11 0x304a4c5490a36cb08b4a9470305b9a4e60d2a98a9090d28910a45a6416faca7c2f9a496a9328409ef43034a1d3d12e84e0ce6097549d5471b65b3c50d9e286cf548a3242474e60d31d2b29081aed66554a7d46cf8daac19ea3938c70cf54c6c2dc4fe3aab44a5433e4ead84a9a5560e74d06967c7408b4fb3d526515260d0636a3ac8ab1465642aed7659fa648f851a1636cf0d2435460eb1b237034fb067af3)
(packet 8 9 10 0x28d6e55c8432d2244e4309051e629f23af355845aac79943659135593d9ea9041a2486b056e25446d3ef32b627aa98da8d9e44cadb3d8610a9527a0ca9ea159ea9559a4959036791310379cec3fd12bb41921236a34b84aaca4863a8925c0d71314d8eacb1b42b3d569928e0be695d865cac9e94351c6c2fc4d5246c8dc5428e7e9924e1475b0873aaa512ab79895bcc2ae562ae26af226a30ab95855a2626bb1150a360cf4d206b10abb44a65571b5b829aa9abc4c9392779c558741))
(packet 8 8 15 0x23628d56296b961c84618a3558c35d9825553d0c198e242acc35c8ab29e95b0e632d90bfc30c12f2d84aec0eaa3cb612ab7f8a31575b10e435ea147271468d9cc9550b05e74122632c898acc6ec2ab6792b6191346c46d4655829e5b3fe36a31feab3a8cb9bb3cb08998ab67cb5fec325a61861d3d9e40ae642256ab282282abadbcc9701fcd2a354865c6e42cf8484c8f78ab0c4de8e3cc90c0d1b0a3215e7374cb3e031d))
(br 85
(br 160
(br 124
(packet 7 7 10 0x45c8bcec57892c541dce69531c11740cf52aaf22ea393bccafa862d73d9393f1435dcf6220955dd2e2f2b2aa2eca3928a4a264e50ca32aa57663572ba146ad5b64295cfeb62128515e2bd775749e7a49ca5957a987b9d86f938bcc9ee68927652d57a9cf4a9cadef13)
(packet 8 7 12 0x34857a04f2475173b88aa2ef37a8a311b51c74bd242147218e8bb5ea261230d3903ba8cf64a9844854628c8145a240ef4951851c84959750a3dc89aec93a8c44d76bd2caadc85130988a840f6a379851bcc5d93f518a350bfc2ec9ea8e3644c0a2373b82f2b67727a8de6890858da5e1249c97184938a6dce7e852b606935add0b1b0a3c9e622b7739fbcc25eb60f44497444a56623dc50a5456d2a890c69742aec898959cc4ae8f3179b1e229917644c3dc3ac4d1309889272220bf119ec4c45cad86256cb1479fa8c4fd3d5195b89c6c95a7a44e7e4f4a1a8cadc4e371114228c65cac5d8e71b3a8a19d4774bc25fe0f25d028cc622446e66522612bb0ca48995794cc4358af2594b3b83bc75475b3a85185d30a849f8a31f6b6750932ea8e8b88a25e6a9))
(packet 8 9 14 0x28d5a2be56f92527cc5ca59fe242c7296a37c83dd7b5b1ee57be65709084b2d4623a48596a38b9211cc2d68baa42b2a9a682fa3a51242652b22fdcd1227cb1d567a9967a8e231b052e5309378878d8f924e9351d1615b8dd648dd2d8e22c4ca844ccc4508a13da3b09252424f62945486d3dca454c74cb010be4fa2e2b73f27f3d84c444f8a18b8b590f3f8fbe546f311b8b88dc75fe2571d19e990ee28d96a5618899135dbfc9592b89c74286a628c8d986a590c5d721e628c8ebce4ec3808ff45c14793cfde7291e61872195c76123cc5c93f21533130b926656bb0a379a262ee56a9152b09372f5122ed8630d29a691b236a367c5c9389fd653d798aad1c9f8a1aa4eb3d95851d6d1713f50ecb5f1775389c26232d))
(br 80
(packet 8 7 13 0x11b2270914620d7699051ccd7642475444c228c3988941aed3220663b2ca7899a5cc64186d1323dc843d93e2624c4c9fc7b1332b4aaed4aff1138e89515e46d46b73a8a30f518e8351b05322bc81a2222f4b94b054af31fe2a45da663a226a9888ff11641c44da0da1feadca4eaa32222663a222692669abb3d84aca42963799c7b45ae54ac3093097379eecb089a4cdac35487f87bc74decb2264ad32936389522e7fc2425e9e10944a3e2630def115daf497851bfe062dc45e967baf428e2e22e8b266af2dc45d5e63a9642257473fc5b8b7a9c2451c5e967bbe5960b79494d8d88313e8b8bd2c25645c751b63cbc8e9f23048b0b222d12834ca8de737)
(packet 7 9 11 0x9d9ee5ebb25f090ce3d83dc0c3d8549d529264ef1b51899113519215ca4d7613384aed7aff1093a8888854c87fc8666758d92112128e031d13d9d8a527aa90eaa38dc4422c9dc863a476533381846e66a5172184295ef011333bc85531d2760a93ac6eee2771b0a932a951684c4596cf)))))))
(br 124
(br 132
(br 125
(br 96
(packet 7 7 11 0x26663a9c50a22a310611af35792f4b9111e62933f49cee579ed46b10f69993d25f2125e4f6233f2b29792f65ccd2ecf12b2cb211e6af28e89a5ea3a594126f3d27b2f11328e93479389ea1b650a34ea2a18d4f869599ed248aab2cb99a7c3593a4f65626651c94ee21e8d8884eaec4ea8d42267154345090f21b3346ca55eb7)
(br 87
(packet 7 8 10 0x14b3d89f65c2ca98a9cfcf665826f1135cfd46ab13d25616293126bb94ce61e10d28e533921a1469d50c96964a44ece49297a0a14ece5259489e66b710d16f294fe261ec7f09e95d273f95831d561ec4a4b6935895c9a871a0a7a9f938b1058935262e4a19aa7c554b2d3e3a554b2d3e5228c4ea4c8313ade66f3)
(packet 8 9 11 0x43c87a0c4be66ff22243cad21ecb50a4c908bd56890bfe221ff49252127299c8ad92a851151b0c2b89ec3d3244c2b62321298a1a4e7751aac5192f21f7709e8210f9eaae221e47fb2c12c19dfe419ea164225ea321e95d044ad5711286253438e9419ec85120ba791498ea4aff09395885474a343e86ab0ab37879498690aa933ba7542b706f508a15694e24e56a2e2623aa14454620c9724a49ca126f1179a8d622671510f25106ff14793a66f35e9274944954356af421c9b8579392ca7a6e939bde613cff51a84242738584b935449ac2a70539c2e6ecb137929378ac4556c7)))
(br 130
(br 96
(packet 7 9 8 0x949293d96c31d1aaf04e9ed5aa10a346844d5e8d4787b242959cd3abb09f50823d3e950a35ca667a0734bb3c51a7d5acb0c732e2a05b46abe5628cb70b7ab9cccb0a11468d5babe524d4a395da0867a2e53610c7a38a31469d9ebd44fabe4ef3)
(br 93
(packet 8 9 11 0x3d299e4638958c7b0af6ea24d2f2f4aa9916e5c8bd9c92f3d47a9973d2f5326119609d9cadc89a8d12156611ea21e47adcbb3d0de3096ebd1ea31d7a18f2f28a75333125ea18ab19699568b0d1c266bb430934c81dd13615bcad3b2124a5057a22455cac63af6ea2dc979131318e31d7b0bae8478b70ea6f558b71941d4deab21e8f61ab4958b7a0a9231ec224c8993124f5da1c3c51e16c7b7af4f24ac859430de49cad964a56ebd2a844a8c24cd21bc9322d86ad01dd5d2e9ce862b492a878311add3aa1)
(packet 8 7 15 0xa149456b0c15b3761a8c2de5206d58a4c49add562b455ac64a226234b149adc5b927258583e8f736aac1565bcdc55d4d070b6589e85588351d6f4b94c4c22b4711ea3a4cb616d561420469c6c3155c8b19496c49aaeae25347a5cac2ad2617255c4d3e2e45cac68f2779abc4e55604cb2e6e89aac2f41ccb1a5d7b2f4c850aac36ac5969385824cb72515d0ab37d5e533705866e93456b61bc49cde172f28208f22cdaa156c4c51ed61426f55c9de6c7)))
(br 135
(packet 8 9 13 0x1110504f33d498af58b2c9e84f62f33658a9cf429353868c19eccc24e53134442573da9d0d76b723e2bc5093d5b9538893da1aee562a73d094a8d0d4f6a73989aac9a89aa8455a8e7288943286a3658a4ccc4adea23f1386d048988f5191d5ba8457cb7b788e9eea1a9d0c2a73d55c4576c313116f398f93158863a4c2b576c30a9cae724ae225544aaee86ab9a8af304252b7588b760ce4558c15dd0c54d562ef5316f57479535dc467b0b)
(packet 8 10 12 0x1251624c92561c2c4cd0e2235b51893a8e6a07aca52549c2d8ef309712e9f2426d2155a42c63af52b1fe28cc12bce622c5ea1d8ead9291710e31d6231ca313351c5c4b946cf18e6787fd5547292eab497849c2d8ebd8a811f175bccc79b1c1bccf99bde3acb125446161ee7324a12725446d2083a59539eadeaf0b57843d7cf3125ac9ef0b6384abcc7925644d5a2272b88aec44c89a4ef357d5c4455e0f34356c8449de61128d2b44451256d1a234ad42cd44a4b5c7e730d286888a5c7d27b5cf626a323e1ef372434385927798a33cc27e5b79846cd50d51a24868f2ad89b1e82ab))))
(br 123
(br 85
(packet 8 8 13 0x13d4748593f4f6472521644e8231c59d5e8f28e461494967e49443a4b639e8aca3c1851aa3a0c8e2221f2b65c546193218e7da09133d94642d1323a16351d067b238890b10a2158e088cde7b6354ced972121e54e565854f2434154c90a4a8301e4e66f9bb0e1613b299f4a9a8c928a30b651a261b418981420fa61a04b64ee42ad4e83cab40faad92e4d8e7b24a52d0f54a3c8f9013d823a1c8f9dd862b64a4444f8829dd1361d74454fb41ada8e4739)
(packet 8 9 12 0x23b3b90823e672585849563a1a1c6397b0b0a945b3e2acb15a6590b4e93351b0c8a9539c9421ec4e53aa361c8c9189aa646f14a23d3245441a94decb8588fc849a93745a844f6165dc4499976a32664354351b2d870f1212735315722abda18c137c2d762b441845a855a9d1698a9499ca8d861136d146ad216c70c314b5d519b414aa3a199e14b41858b5cdd87151065b451b3c50cdea5928550a35ca1aa54cb059705))
(br 138
(br 96
(br 125
(packet 7 9 11 0xa713ab727c3eac40f63cd16a527ee6a10837989728cf642d170c74cd1628cc73dbcd4a20c909ec20e66f30f31cd1aa34f857e672b106083798514fa06664cd3d51d256eaf13f9192195851c95fe2872121e830c65893e14a659ea8e6e15aa30a356841c8d1ab163c4494a66254a358899ca517106af13379a2c4ce524ce469711a43e2ea3529371460d61ad4ab5a8e6f4b19e604a58688d5cccd3ecb)
(packet 8 8 12 0x25c46a2e662b422cd28d5188328ea7ccd3e31c31ab54acb14e6389f3d5061aca123e508674b518b90569f58e252970973db1c31ca627a8d4a09a7f07129a8d3f4b0c7ac84b9bc59c186b3614ba1d4a22f3704b9bd1ab94353f3365c8c42c519114351f17658cb29243c2c918bb26ecba1c5d4a16b9991353e52bb5bc3c378b95d9135180c68b5c895a9d6ebb05ba754e28c9f06f63a9516f3ab84fab44a56ebb14a13f272af2b45bcd5e2e41eca353bcc8b96ebb8f843e86a521e19f2907f33eaeb995a2c4788d5cc5d9705))
(br 93
(br 125
(packet 8 7 11 0xd6ab117339572101271338af455c44a650d1120a639febd0fe113294fd26c333ab422f114991111227e6749a858613b0f22f270bea4a233f55a8c2670b45cce4a4a3cccf23fc41457418999e5270b2861be971752b2c1bcda41841d84294ff65c84f213b330c71d428ab252a32561bd4b94c3c2955652e5252dff211418693a7fccd122bf3313a4ac45e5614283a5d84da52c94c4e1e2bca5ca6674913d1173fcdb21b1c4502b7)
(packet 8 7 11 0x8b4a8a7c944f64b57484f3431215ba4a0a234943529e55b131435e8930932859679222a58b811e8ba1a5450cf2ad28d561267928420489946a194ab44794608f95aad73116191f2232b14d99c3489893619133794f29697295bc3c22eab0af15e49caec2b7408ab0c3a6ce49ca42892532b090d0e1614eb795d842951622c8f2732961ab54230c45d0213934a8586ad049c5d0222651c7542b74e82869a47672b71555095d908bd226ada0ca48b850cdb2f14265c861622e45d1ab722e285879595d84f305))
(packet 8 9 12 0x1110a156bec459232bdf6a3043cce164bd1620b0b57b2c5799650901204184ad45a860a28ccb0f6af0438ba6145a85f6f32227d87b3ec4e8ad50c15e623f0565af485a1e1ac82bcc4188510ea151bee7e0a37dc8c215270b29e20c52c89469ec92a66cb918830579f9edf6f357ac448c91ac4a608ba1bec4385f69e8ecfd63233d8a70819ca74506af1304ea1d021f6975888704391ac4f743568225112bcd6fb1394963f235181ed1323658b111650525a59259fc4c2c6869f8579429fd3e0a06b4495e832727e589f652eb653c8de6ab)))
(br 135
(br 96
(packet 7 7 10 0x4198d2a27a7d2468bbd51ecb1f643a8c12ecb91841a873d20a4467b758b80f343053a1a5cdebb2569093d99a2c32c2ed96659a89d7a854b2ca19432baee7a8385a94899112874b2da89ce67a2673914da59132536d9ccf5060779c92945e7afb51890d0d33047a367b532569c96d55d399eca45791f8994f99c3576b7)
(packet 8 8 13 0x8e83caac0f25558a4e9acb2164d55628c42e3e48d46ab21615258d633b4983e9e556cba190b88c8420a796589328c8593b49b2d6210b48c8fc4c918f585d0d5a531233cb2c24e267d94191a8d573908593d499e596282ab040c76a6b70819e90da091d50a545096e2ef1355a8cbe97a15a46aadea1eb332ba2b6b62f663132633d8e824e671723a24e26ab0b5c5e62205138eade1a7906f24cf20f2532523ca8d860939fa8d56a9129618fb0ee9310134850a3cba1425f49b0d4620a2a7138ea847aa0b0110ba1a2622f338690529645e7b33b7cc56e9d9c849c2c18e8ba2d974314263c448893f2162149d01e9dd4a79b7ab6861433bbed1751aac4753a888102ab24d3b6fa1888cf5431271351b0c8590ba1885d0d164c485ce485d0d3a14b3d2271d94ade42bb))
(packet 7 9 10 0x23acb116929768ea8409dc2cf2ad928a3266ff8ebec163979970b498a594bb0b2e470514623b230439267d3cc15963fc919ec85b2c56899ab50e4fdfea37dac444d235190510aaf21624c85a660a7965923444cb8e94f24692a8d3a4749291f9f95440a2c139adc8e0a3ed25898fb22650ce725859e43fd464762628c85a3b4391a755aab)))))
(br 128
(br 122
(br 96
(packet 6 7 9 0x4b85ba8d434d14687a2216acb24703678b579a643686d11e455fe9791921878f33fc25e372f04ca8dff3321e4850f4ccd65aa510b8790b242b53eac424233e4ecb7b885ade1f05)
(br 90
(packet 7 9 11 0xb70f31872154c743dd5311061c3e723cd230511b9083c9762a414590f3151e6a4c251a234479037991b40d467923630cbe4b8f33de46a98eac440d8640c55c84e63cc40d96c310555a06732361e455b0e1e46deea3156247054458623a97a22c37ba07312f91b20a7f86339aad2e4b44be4681c759e99)
(packet 8 7 11 0x32c484ab65c149188f2ad9e16265091c15329d0779caad86a3123828b11461ec50a8c99ac646f381858c2c518b155bce12af1055b9055e85ec6c828c37ba2b11088c6d4682add422167fcb4186f788a170f1862ac32d21a18979ca761f054caec82879c147196879c157a236ab176bd22a42451c5556116794554af3509050aba4c544b8ab79c2562c703aa8d863dd7a0f384b1c46e22f755897063bfd56a512e2ad4b291e6242ab2f92e2427baad4b1d968c3146f3021d46ab61bde462f446d630b26291848d86f79cc461ea9)))
(br 59
(br 167
(br 96
(packet 7 7 13 0xfb25b1b096ca6122de0ea65010e532126a5d4b2d8d87da8d96ff103246223032421ce5f1b96a5d9640c1cd2e45c6c5b92f4b92f45c35f6cf02be970386897c6df61f67b21207b51a647da92a507b51c26534b07fa8e522972911614d3599546a58dcbe5af324633dee2c413b2197bdd0f659e705)
(packet 8 7 12 0x65c8c7d92365bfc96825afb99a8c35aadfe22c2c6720f74b96bec4e40f299a5cb6b6ab79c6c272b188858b2c918a55dc96160b76584bc2d56b582c3c13591abd964b50b24f110a6cb54723618cb2368ebec0a58dc76432d1118d89765ad59e46d4b14b96c8de70312f25f2d5292f46c4bd968dcb59e47497833e5efb86ce44384baa55646c8dbec9dc0cab678a51357dcbd872d88861899052b0e1aa397bec4867233d2e878c328eab93b2e0af72523fd0f588f35e91b26a26b597dbce7e0b179a16ab0589f6c779cfcf646c65cd47d8992ae36ff4b92925f1d25f2d21a3ed0325acb9a897a36fb8ead59f09))
(br 185
(br 150
(packet 8 8 12 0x30c8dbfc2d5722069f54c4460986207230f6c17991b7fa64608ff4c8a94fa8261a9479a1642c60bfc858c193bce1242cf31321471fa6851bec28df72960bfe374b2723cd4d2a6ada54ada8df60975e87fa5d4b416389713f7f93f67beca0a530b28e22d8ef384cbc43932528a6c0d8625c29546c111b4c93f52b1dff2115617629616b787c144bd23055a6636082a965b3e3a30c528ab91a8c18e4ea654acb8293b1f73f13b9fa649d855976bda08bb087549567348ca37d851c8d875b1763ed9e61d0e22f7)
(packet 8 7 14 0x3ec85c8c5a8cb5ec3c2d596619233edff212163ce7e6790343d8309067a47595a891b0e4233c9da375d485ee11b85a5c8da869791b4bd9efb84c74799397b8f325e1222f351ff415a89fbfc4feba5a888d248bd35831b1864fd6b03918f33046191b4fd9f0309dd763af72167fc84938c1236cf9794119e79ca67f091fe29a44672c18d91b2432f1411873997c45ee1e71b2823ce9624c79a8cea45cbe135b1fe3cc46879db69a4be22c18d8a330c6096acf81897b3c8d867da53f2db3997c45ee46d271fe7984bc6d9f2f84d25f687c34658cb8592719642cb19cc8df614b0b0b591982cb8784865e938ab9db2c9ca3a14b0d908a53064efb186558c7272ab51c8def05))
(br 176
(br 132
(packet 6 7 10 0x938919792f2962be7ef30a99fb3e52fb1e64bd04152cf0cfa5cfc5967ebd7dc94132fb5e88dcbd9f1d21621697978f31fe97a087f9d4a1c84a9893ad90b33d2f2f182678a37fd2e523fc97b3e3b2d)
(packet 8 7 13 0x32cfb0f252832ec70b1972355c1425291868cb08eccd46fb52891b2d56ff1462f65a24610d58ce67ef31469fbfdf65a90b0ae24a52aa67ef31438e94b96bfd560ff65c8c7fbec1e68d25e79bee9b0d1e612ea5a35fe19e9714b7996f7fbee532d60c6c33c2c44cbcd828d9182649165b0c51d964b62246d2d8eb3d6a4b42dca928e46c310d5884bac6522365925c489218ea656a0cb58c3490c7552cf7dc0c8d896a8c1572d52aa455ad490921918a525f239692f46c4ccb497a37235ab3e3a19f1d1865a8912d45e95625d22286cf5ade53225c47646ab0ab929f6cf02ad4723a0a86c354cb622163908b19d9432acc393b2ca5828d234929699b6830eb7218e851a7c2c6c6ab25ac393bec1b5625189ca8d864444ca96566732555c8e0af7))
(br 173
(packet 7 7 13 0x93065c8eba42c9cc8df70519632e5eff0ab7f89faac9fbede627288bec3ed9e3ede72d60c6c4865a16b0b1395ac8e0b0f12312d97b0e3a3047d830e5efb86ce42a5f66792361cb6220c3868272a34cb0c2665a9cd4e5efb22215393cbc0d6c3a9ce5472382bdc9c8304484a3b2cfe5e19e799cbee521e6ab25e821fe85ad4939e649e5efb9a91b25e67bee3a42c618b524d9f2f27e18ea197bce5b09)
(br 143
(packet 6 8 9 0x12f4b946798f76191113387adcc35d84e646f74248d94679aa4858c37b92346d8e995594c818bb909036090345c86c2e7242c6096ebb97885a1b3988885a65e683)
(br 152
(packet 8 9 11 0x133088bdd572312f848b787c2cf317651825a7979d2cf755c6c7994d908f3849218e89cc8c28e470f2163fe7721828c121682ce42a455a656b1120a31e96f396a0c998f791897c245bc3e16799231e7412471d2427bcb636237092d428d6a2d4c37bc8ca6899d364223723187117bcb47bc14d62a7092d42d68f2317a86c3c1ff4d9094728ea9c45ef2d1ee48c6096b3b87c15977f21e1334d908f384818eab90c8e3a1872318252e730f24651c63c8d969dc860a4842f58eb929690aa47fb0443e0b3920af32c648e0a57c61d4def111fe536c69daa61ff6fa5c6e5ba3)
(br 170
(packet 7 8 8 0x1272d70f1293fe9b211e70909952865aad3a3049cc2d2387c144bd1b12999a370390867bee131d1fe54cc39487d9d42a5f6a588849e530907ddbdff1ba59632c7333ee5e4bd1b1865b983290ff608ff1338eca69aa52664a6069796307db069aff8da66432d)
(packet 8 10 14 0x67a4509272273237bc1449d2f84881cee431d13f51cbbd2eba41484cbea60a3bacd490d3505b1cb443e72306123cd238e923055a8dff1b18e156993cc2c6394b3cbce5a14b91bdd0f828918b187ce5092471d18e518f32d21f0507bc3e725061248e3a16a8728c4e8f346941529e65a43c31d3321828d443cb59c8bd848f748e3a17aa908725279468875ea4433d6a236cf4ba665a1ee9982874a091a48e3a21228e5291146a916a519ee99122468f35054a799687ba660a0495ace45ec248da471d0f33fd228e84cce52f84cb43dd33050e82d9643c3de462f61f39183092471d1399185ac8e1e4a4f731e43052463fe6642d059c95f21353979332bf4b79cb507971172a7239c90f8489fc246191b7bc8e3a236ff1234ce9b2123646e46f7212b4923afcbe5a3dc65c3e0b7f))))))))
(br 50
(br 167
(br 138
(packet 8 7 12 0x32c5b89d2a59614679196a9a6c748d8a33ed964d496c6c4d5722351bacb064646c4250ab5048e5f1b5192f4b596a98eb3c4d5570a98e852a8e6b2db0854a168216255c6c2a54a50562cb14b8da5ebbb4833d52a31828d1418d93565ac612ff18e2d47d94233d52a38e850c2491b051a147230cb22df621d42c71355c8fbacb054a272af25e53646c718e24c9394d91abece1b41f74d36b1d4373097c368357099d36470358bcc2ac4b521a1ae5963ec162b991b2c488a55ca72f36389d2b24e65e8b1594e5424e65afb24222f35ac8b19cb2d830511b6082c5f70f1e6c71f7370b129b5979c6e7211a5b43dd872dcc9b42dd2218f6d536728118e30e1e415e6162c77d867ac607355c8cf30c3e96d8e8c133cd22ac96bed0f1e63ce068b52a8c5594d146156a352cb59ef707d2cf23a68bed047b8fb48ecf698eac55311)
(br 150
(packet 8 8 14 0x48d8f1b1fe52909949e412ebb7f81cd2ecb679e62ec2ed2ebd3cd8e33c4a582f384cbc12e29697294248da3b03678fb25f1d1321d54a152a50a52a6972960c6dfe24699152a50469b4a94be52c1236a5c0c5066a3ec7fd2e528ec25e616e5a59ec11870f29a6789f11b54b3c29552c3bac0e22a3048c65946a594c6d82182535329f099296371d819094a425c3f92e51ca5f62e449aa58ea51f62854618e523eca16392f4ce12997fc84b48a5658fb14729572cb0a951c6d9e152ab1722ac9ba8d52cf20621e45aa54ac388bdc3ec4caad0f638157394c85293936b0d46fb1321869d5cb2def05)
(packet 8 7 15 0x12343c87ae44c90360d743edee216973061f39103579827f8b91834d67c842eccb3061632c8bd0d2f7f90332c7dcbd9e05ad2d831701ed3a991828d51c9de709054ac529ae887cc4236cf12d0f98aa4a6da52960846e0723126ff12381c2e423cc8d0fb8d887d34bec4662b11e67b8c710ab17d9ec85a5c4456e2231b79b06721f6cf0bd7dbfc57903282b15a94115f297dbce130d1562b2b181888b3dee0fb67bdc7f84cc6c8dac48dbdd9eb5ae8998a332e46ff08b13b91c6e06cf9082bd56f32363ec90c6dfe9726a46e5e46c28d42f39bb3e131d1fe4bcaf1622c65ecb91865b061e1824bca1cee42cb0c149e7233d3b051d85972f90bedef05)))
(br 176
(br 130
(packet 7 7 10 0x23acb246b10c15789cc8d96fb04b64711162cb7d93913ab97985b996fb5d827493927a1a8e2ecb0af53bcc5c9396581a6bb2396bed8315096a742758727242486d32f282485333b65825a7951b0e463044ed4a2c64ecb24260d645ea4244546287211872765982b912324699968c1578558ab30e1b2765ce5f6f7)
(br 150
(packet 8 7 12 0x2f5723fcf34cb1c2d6462d5fe2d5e6c115631c33e12ff4c9412831b529e425e9a54d4d0f354e526b7d8bd2d58e4d4a686954c745dd062a18ef32f46392e87176930bd265764bbfe132f1295b87f98efb528848ab63bfc46c5ac0c5acf4cc8414ab914aa97f8799f6a50ff4c89716e50d4b7fbee531b608a0a9455a64295f64cbcd8e22a59d4b91b0c2656a4a490a66bacf296f3818cf28297bcc46867b065255c8acce3aff84a8c4d45c952a565851c6c9da9a3ed1b9bc759e1563ed9e0a37da9586a90a1ad5f610afb5e854becb561ae622f7)
(packet 8 9 12 0x12344442d825aac488bdc2e50a3ec5cd74da4ec843ccf712f092d682534576823fe42c7129b484ca36ba276cf90c0e46504acce494a23033dc9f9039da167fc84a085ecbc60bcc3067ecf94c25f70d17240d523de8209754a06b10a97da36f7ae83fd967b84ed6acf81c8c7f89d8b5a1c0d9efb9087baf423eb59bb3e131d22231c7fc6c2a58ef3a087bd0427ca0aa63a810acd061a2068f2363de82a98eac56a206506231b1622e582283115abcc81b0c51888c756246ca6a83117baac3ce6613951c5d824cd8e10a56438c751e48ac56acb918528b6a30f623b2721b392fac46094d1ff411215ccd54a534f71224d5fec75881e69d2491b33d0ab90b14ce8649d8fa0aa63acb26a33e3b0313f29a8ecdc9fcd5721ef3754c45f715)))
(br 130
(packet 7 8 11 0x90a9465c5432e46032cfaab9cc8c163239cbee42088a8ccb91bec9793913ab9aabce2ac724231e46142adce44e6464365e1112c962b9a1bed464ec2ec43a8e5e9dd6c48493a43155c88ab0d3b4365bdc7990f49c49e1f394c8bb3ccac99e85a2c7ba66ba15e24f4351a1ecb8b8b127290bdc4852d5c8b19cc55f6c1)
(br 150
(packet 8 8 11 0x534c1949d46583cd8329129a5863bfe434d7d8c7a0a94434a545879b1d525354116a25d530997884bfe429909743d322bb1b097a2e36f3608fb212ab212212cb5c87da75094caf452a96f363a1c1472cbed8242484cbc26b4781c45862bb1b094d5622a6c0d09678fb08d506467dc547dc244a69613f4d15663d063e2d35da1c6dfe20654ca44a5f6a527e42481b0e8ea0a647d87dd6e132f1412962a296362b6aa9ff290ea94819c96a13693712d173584d2de6a32362654d4dc5a65ec38e82a5f6ab165a38992a5f6cf12321b0e22f7)
(packet 8 8 12 0x8fce4c117649e22a318230c42d5e9f982b19cc3c206af659823ec65ae5ff2112985857546f39f99e2d43ce6ecf10f65ac583091ee948b13dd355a887ca5822d42969aff908f70c134e044c95d43d1a911f64bd667227eff1f63ee52cf1418d8fb94bce124247ba133726a223391e7359ba82b543c2d6062d6432341c349f935243437d89d851cde375d485ee1e6ab2362831b7fa5ca38f346e6ecf84c7418ecb91865c849aa22a37d854d0444546fb2363ec97c258e46e2ecb58863b2d1b5589c89bc0ca6843c8d564e54d9bbde22a304890eb15a92f475eecb6182c56b55091aa5ee2b265c8cfb60d3432e1248c91b2d8335678a324ec710e5888115232ca184ac682b527e9a863d0431e835593bec63a5e2bc9cc0c32d2221d42c75889f92fadc6cab2721ed8efb51c8de715)))))
(br 167
(br 41
(br 123
(packet 6 6 8 0x11b2428dbec33e5ec310f9d85da5c25ea6ab0a951b3e3646c19f0d9ccbc438a9559156182d50ea967cb5f711153658c319e2c4bd4bcbdf705)
(br 96
(packet 7 7 10 0x27c9751c8c9088d12e9f51bec485762bc29b337fa8df6b712e11b4bc8c4b636fb9091b02362b598dc8d46cf22a21a96a944556a87a5bcc65a16455e623715222a3043bfd464551acb9191b1fea30f384a0c6391b13ef3a693988c55f6b1058b2e460f608d5ca7d17272225765afb027d72f39384fae646cb8aa1f05)
(packet 8 7 10 0x23646e5f1112111161a8df71705bbee920cb445f6a5236ab5cbfc26b0b90845cfec3519350c32a6ab96c446585cb2d8611132d2eb955c156b0f016f157dac5e646c51932b71f6bd5d91b097bee5a2828ec6d96ff19e33e3a19f3512f1d65c2c5891b4b59e15eb9156658ab57ac62af35ac242ae468785dcbc29d62ab8d8445561ed151627f65c8e0a24b2d48cfb07f45646cb25a5a8bd162a34b8a709753ac5571b7f852a2cb50b153aac252fb58a6309055a950e22c4e94ab982843a4416d569358c55e6c7)))
(br 53
(packet 8 7 13 0xfecb0da2653ea3132276bb7f84cb0428c88b0636cb23628e230367911172cb0b9678474b124c6d470391a5c0b993a2de6116a5639ef050a32f5fe5b888a8d8628c972be1246c33ec28dc7451c460621c4cb3c4392f44546c37b851c6c51bcd8e2472111b13240d4b21a690341423637119c90994c348194d88c545d89751852a7c52888a7d1aa379865a94444a54ba7d9f2d60bec8d90b57818705658a388bec4b6231b7b8cb28c24d62f31fe4b4a779c6d8eab1860f2a379848de64b622b909fce6063ce12b136851ac52e28c51adc82848e069f9a89f13e9196bcd8243486c44518c348bdc8e851bce5a47597091024266a4465a27d57869571e665ae44854f1b8ec0d9e3cc79c0c51843ae5964e51d6786593945cd54179a34798a3818c765ac413af39685ba7597050811868d5cc462ab5)
(br 83
(packet 7 6 12 0x40c3cd1b095a903918c128e1e33d033cd232470f8a83ce2ab5237238e8c31830b3ce0a2470321651c3c859e7091468188b79a1e91c542ac79c556a46e471d1863061618e8b79c14177305ec258e3fcab15e3ce07350f38a888c563b415a888a8c7992155b1e4630d3b27211ab98ac44608731572392c2e1e15ec13de0b43)
(br 74
(br 17
(packet 8 7 12 0xc311155c8c3061f0b26643c5ab3d462f49cc4488c7467cb5571b1562d58223451ad4b78a896aac7584bcc19f032ed234b91105b9e64b0b878c18285b0cf8da8c4759e61a2c5baed6a46c2c5530f05ec951db2a5b0955d0c30e523046396e3cd5e79828bb0f2416b284b051a28c7faed2e16e5b08d2da8c518cf5b89d61a2c5baed6a1e622e5b1b04cc4636f71e64bc2557730855589357842aad6a15e1e54a5e9c43cd7a8507b8687b58ce43d8974b67311488b114aa3276f35487b14d207598689340e3b210f62d59e1bc7952cb451c25323dc81a231511194857a68919cc34444cf488f3132ff52cb582fb)
(br 35
(packet 8 7 11 0x1572318224c61cd61f0b0cf608970fe33d46b588c0c1cd762ec4c96acf518a348c7bd04505ef1d04cc45ef2d55c6c51863a2e0a31d5608d2da8cab0c121a2d6af31862ae463051d43e163fc87adc2656a2d434cb59ea317a2d6222f63a33e5aab8d8ab2965ab04468a35a96f1512d558c73ac25e75b067ade72146f79782ee5aff33e362c47b13557c5458a1a4557a294a908b528ab3da665ac7798a6903122f786ce47b96a19e2ad7a855c851a5d232d0b19c8aaa6aac9245065a9108da6a5b395cc562242c468b745bcd030bace61a2147d0b98aa369b1119e132a314a8b79cb582fb)
(packet 7 8 9 0x55c8c608931873587c2c42d8225c45ad623030972dd762ec4b84cc756acf518a348c7bd04505ef1d1ef2d55c6c5184bd828b82891b1d561398dadc2e58233d328b5abcc33d46206cf48d2e30c46d1b112370b878c18285b08eb3e36a3067a15328b16ebb5a91b2424e482cb6825ec3c4bc255743)))
(br 56
(br 17
(packet 8 8 11 0x1bc4346d9cc544086346ad422855ad61a4945acd4558f357a34db092524261a13a79529054a43ccc6369e41ede667c251a4157a9110912e32d46cf10d5bca51a1ccf313ecb828cb0daa35889711a690da7952b0455845b0e0a518ab25d764142bc948b638731967fa5c4266a4863a1f70386b3d6a99087b0c9322c2754a797d8a311daab3d2e10ba0c6cf32ba9d97b250a37bc74798f75e834b1dff2d55886ac422cbaa9c756aa9)
(br 35
(packet 7 7 11 0x30c55c8c49a1f0b1fe5b88b22299558cf51c6c558a396852cb58227c5aa8cb78a851a345aac4559d612f322a2d499c567242d2f11557bce124a4458b5318af36a3418e5a18cf2a52f5222f452a8c84bcd522d45dc0c4e52d549a42a49cc85769318e1ed22bd4c90516e45bcd030f352cb582fb)
(packet 8 8 12 0x14633d2e30c8d92f112370b878c182867c6c6196c638cf8da2c5baed6a46c25d5e96c2490a125352da097b0f5590950443d828d0f34e92331ad4588529e64631e1f152471d08d16b2f798b56197b2d0b514ac74c89f2958305212a0887b051a19f6b5a846ac4aec8d0f8a88aad5238e897bcc7b89754c743dd7a910a961888bdd0f4ca965a2d45a92363a644f94ac182dcd962d45a88b9e71b8ace41548a40c858692945451cd4db09097948b733d1a12f2d0c7319e54a4157a91088bde6a1ef1186861bdc18d4b0d05d9bd22bd9692d2461ec3caee9acb908f333e1299079948a5a08a514aff9687ba9446ed2cf8e87f9e74105e99ecb3cec31d8aaa428d6e08d5198c3ca527b528a909496d470d5887b22c6398c4b53e7382b05f62f)))
(br 35
(packet 7 8 12 0x3dc6091779c242f63615661cddee46c2f6362d5e73784c7446d762d58614b2dad5e7151ee3cd8f052462ec2a546cf8d8f76190915651c6de72d22a1ec63c567222af328e12079d057a85046a8e6a2de0a28e5b3912d9cc45222f49ca8c84bcd5210a4ecd449a07212065e92f33e3b09079b1d564be4231d7a33c5592c4b9cd532d4c903444948a551cb582fb)
(br 23
(packet 7 9 11 0x46c5d8152a38dcb59e9718646e2246e170f41433e3630cb62345ba05162dd76b523625e1229b0b152a51332387aac237398a842abc8aa8e122ac55a8d6a2f45057a851464556f3912d9cc45221cc679099688b8abcc52a8d521117bcd449c845ea3b0911b559460de4baad8e222a55dcb53240d1125214af351cb582fb)
(packet 8 10 11 0x1ee84d0423b1b639352d6062a47f9e62b2314a1fe4642c46d35239a8c78ac3c5290911b29488a5548c119e974c8319529905754a94f32d03cb1d330529a8481651d8ad056a46c9092ec712ec1918a0a9460c8c4c92e63a53354561e2ed2914ac109752aa433d2e3dd56990a5a0921949e65a2d463a660b911217b84cc845d6b6a6ce467c266a1535d14a4cc8467c263a2ba8d2f452b0452aa45487b24741ba8bd1ee7fc869a1ec63954a6a4273b2a665a41479b1c2a4aed6646247594e62f1b0a0cb55284bfe2afb))))))))
(br 123
(packet 7 8 9 0x12f48c4851b7d88dad446d573b0998ecb4bd91b3c19e5d8e91b1472833f55c8c17b3f91bee2a2d42acea61891aad7aa924616a548b59e176915ea665b110bb156836589289765aacc30976585ea5d3230d472f7d831d62618c730d46fb0b58889992aae4705)
(packet 8 9 12 0x32c65bec42c295972386803d9e68f2365a65570521626699929823eca5c8d96ff0fe295164752d7f8b10b124af52e2c56a0ff96c7c4b697271e62964b3f55865c8c7fbec3cc33e7f23a6c342946b7984ba9452bfe432d60c6c2c55648df6146558b165c8e0a2f451aceb114665ae5fe0ab52a1c5cc147d86d558915aac5e63fc51aac5b986b518616f1d9088bb0c2226d5cbfd46fb14b49df7055d9230cf3cc24aa367b2e462434911b597da9416af311acb9184688da4d35f6b107b22de64b5f647d970560c544752e234a98a879c548ac756a16f331fe2665ef3067a6424e5ebd4bc2e5a3cc798f38aa345799624e99b2caf8682adff3f1335bb04cf96ca44392f35af42ae2a67c75f709))))))
(br 132
(br 130
(packet 8 7 13 0x2dc256af88bcc5b8b77985bad586a10a15b98630cb78192912758b1de67b0ab4e9212f44ac81cfd6e9122224f435588f2457a995d85eac58e2f4b70a355885a3d7a16f6196a84db31121619461869d08d3182da34a358aad6a0ab88cad76242b72b613b215db0c6196f0304f657119b83d88bb7ca55ef39f881a8c12b39c458611b2d1329d5b84ea6556b51112dc96aad1a908baa84ab1279ca757abb98a2497849ab4262ab87b2e169718665832ea72751813e8b93bcc9681a65a6d4853aa1111a491155ac56acf0cb5690b2a622c9a921b0afa7b4ec0d9e13b0b0a34e83da7643035b8c726a28e6d0de9912b9aa7d3a63c9de6c1)
(packet 8 8 12 0xa59173310f4491508d44d056b436195b2ac11551d6562b5658bb8dc5c2b5525b8b70cf9aa851a2ec2cad45a982b7252cf4c8c70c73dd4337126127392373519643d052e4f6630f5e8c711b5789363aac2a67a22b49a0ad40c7ae92e60d0e82236973066b0f58c2c638a39a94b0afa5d0e524a458b1cc19b8a325a42d045096315051a8515ac9311273cd0562c755893a1a1470d60a644de1a4dd0d9e91518e5bd242de2f0da0ac56af32164ae7a63851aec8a8a15eb1c9092751a149e89ea2642b5558f708558cd48598628cc779ab43cd8ebd0215627d5798eab05d11b8d5694912b9f8f38d8f346d461865d90ab6aa30c30eaf0b3cc1ad460a39fd25e71b9ead66e2b73727aab18630e4218737262ab9ecac2c5560c19ed4d6f1b060d4e727b89ea14c11269758c2e1f11))
(br 96
(packet 8 8 14 0x40c282979091f4860abb04ca43031325365b1b4ba8c91a42485fe2d636099478a37fad4908a34483c8fe40c4d51c35330565ac44ac95cc426e634ad3f21828b51218fc148889911525e1f559a6ce4d243533115ac6d4628c46e230f21a484a7132436730b81c1576b70434f2a5047d2562b5051ac62249d1109da1c860af76587fac4908529e6172d139358a308f4c94d86a5d972321a21a795384ea044b5130d5a8a72c443516a1a264214f2312334a7429e475325b0d9cc1606cf031eb279266620ad9bc6c133378da8e2218e4e49ccf4ac85bd3e435473d9ccde37115a90d086da4f2a725a2053a28e1a9927e9ba1a85ce60af3)
(packet 8 8 13 0x59ccb99c8c55b1c978a3236ab8e881ca4246999c923978ab10f4cad5971d6185ac0c63ab52f14f919571b2826388eaa61e434af0933eb1e0a5945591d6788dc3e467fa8c7b8fe434cf11b87c8cff51a656acb58c84091a659e1528f19ecb58c9c55c6dee2d4256996181b51a9ec6c91b0d462dc55a7ab582c3c30d46176c35085daf5222ecab14242e1e91b0d52f79c8c311d51c6c2c51291aac47636bb0cb588a555b1c588b5918a1ad523678b51572361bde422ac2ad86a321ec70b48313ed344fc769216931c7423d568103eda69a09bc6cc7698ed2512b50c351887a9d8e43d7646c408c70f32ea0446d466d34ce45d86d0f756a058658a256aa1041c2c22ca585b0dee21655b0e462ac559f4658a78587d55af45188745845c2dee116a31ee51a1d56c387aa62b11)))))))
(br 96
(br 122
(br 90
(br 130
(br 133
(packet 8 8 12 0x133694ec949192f5986731d871925a31c565872d989232ccb712d3098e4eb0e730f09d30886a6433d3b59a5863c96d213b592242dd1e5653a999685bdd51f4dc54e6f5d0872de764c6d20872de973b4dc776f26e504494c337aed663251cc328ea199f5304cdcd1e1328f4ecdd0d9cc0c4b96612e894198e2049b09b36a1c8192e834e806daccdd9e27c589bea62b3539ea741bd8658b1c9a55d431025b0df630de7316e9b2569b854d3b432a73792c0c40e6e0da6f63b0d1f09)
(br 129
(packet 8 8 12 0x2433b12398a3257b2c90a6c1ac895a5e21ac1ade72784840c2454e727953cf4162819f823d06bd2d69fa869d9887f9a491a575950e72162cb2564fa2e8e32c53d96197597895304b93a6965d667323081a5a562f64f099eb3c5b8871a56221c4490ea361843b0d5713d7888961a8cd61ae5609d61d6421d86a313a174e6378730c237ac532b728209d9bd6632f34dc7c13a9f8c89da1c495369f5884ba56cb6782da1c2750e9b05b43b2d86f7)
(packet 7 9 11 0x15313af727225e4f35886c7e1e27e9b2324f5195ed2c26d3227e6b27f3db6bc5ee3c44f5e2cf097a1d8f1f95b0c5e89912378c3d861674b1122232f4c8a54eb0dee2f448d2778d1c2be4693889879272229522e8184cf42868328e5e27586f75889703491f23a592b146b193bc490a4e2128f95bdd9ecb21a25ec32c60253408ba3a764f3d25651e4e08b9fcad279bb3e12f3)))
(br 136
(br 121
(packet 7 7 10 0x11f1159fbfca68619633f9e8b2d6449d3f0111f9f890d964ecf7ecdc456564548aaf52a909274552158b1c4eeb209fd26bb590a78b7a4cfeb3152ba2e34914e3fd769e1a42e749aeac67f3d9182dd336516e254bd149b7a733d4fc04a683cce67b0b21a49cfa10e974dac66f1b)
(packet 8 9 14 0xb1010cd21ae471525ea9c7d122472f29a8a8399b43298c812467d9e9a54e27b0d0a4a1eba2062a7d58adc18e9bc249bc6d7a1538789f7bcdd063dd0f12f5b85e9f6bb1b91c2c86886bdd0f8591f42c7b92faac042b32f0ff174dc8c85c3e36b3046d0e89091c6d0e2731b97c042375d97bdc44a2a5749bcf63620e1e09797acdef0b5e8ff18c8a8455070b7b89b98d2328e3687588ac9e3430839bc2c02ba0ec67f11591a8d632767b2c78a6e45e1e1fccf09fa8f159bb1c78843bc62a31e3f0f9594d273372925266f151255ea1a8c8a6c94a6a9220d49abc566ef708ba18a6a2b5729a03fa2ee72b9ece66f0f8588f936455e30f1159b85262a10e97dee7e9b78bde46c3))
(br 94
(br 121
(packet 7 8 12 0x11b22a13f230b744949ae83fa7c3e8feb191a6e373d042e6f654a891cf52f09f4a84d9f65f598d85bc6e1a27e4bdfe4f52f8dc8c5554227a9d06f2fa5cd625c4f67e812845c67a894a82bd2a5f236a13cd2e2b3927a4be1a12e6b8d8b124f391125b84b96f1baccf66e2253d42c29e5e59c952fb2f86c5409744a0492b1a0c2433d062254e5649ba66cf04bb1d1b35c9e5e13e4b97c18e8381ced6319)
(br 133
(br 160
(packet 6 9 8 0x2c48912e7d186449539cc3c58925b7925a190d9c93916265d4e330327a1194dd9c55e06b786844a3c10f3352a6c1fd362964b47b0d8f151ee2dc9a296a10e6b71623f89961a051f09)
(packet 8 8 13 0x929258783e92344da6373d24b09047cde068790327b0fa18b31fca59cc5acb3a5d263731166455064551e46d152368aa3d0e4dc1acfb032471b2a70f9ece448d0f137a4847a26d31b9e892840c942dcfa59c6e7b4b8492f1698dc8c9ec3e6246d372930f23646e472f10e4942ee153646c3fcc2a1f6b2b9815ba6c9a2dc4c848cca5327a4344a1c48e1e26e992064ac347d2e724dc525332504d8951f3923667cbc20692f78cd94079a5b129981a1e1134b2376f039ade370d0cfa595b9ec567225c47823ce6b72ce374b16e0ba9b1364550ec31339e9254569683b589ea2439adc8193d61a051f378489bc544d84ca6d1e89089599e52f2a69789b19ec39bbdc19427e468f4d84f21a9b61ac6334d))
(packet 7 8 11 0x8abdd0311e4bd2e23c9781b2c52e1e42484c540e63f9bd2a1cd0f018d8b3c2409bb0d66fb150919235899d370f6185beb31b05ae66839bc3d9717023efda588dac6d289026e971f818202734dd2e369998886d2c4ce5e32c4db0e971520247ccba5c6e7219e4ecaecb22a273018dcbc8d8cb26e06b10cf65986454a797d3632ff)))
(br 88
(br 121
(packet 8 8 11 0xc713a5a43e8590d6b791d644b8b7ae88accc3c8feb2d76469b8dcf41f49ba6eba26d650519f426cfab7aed04958a39b96910bbaa0e774d818a492faca9a2670da097ca5a56b78ac64ac93b206a38d8874ec2fc058e28dfe149bed0440e471b9e81062ca96bb190a54193220c35a9607594e85ba8c3889b136a3b784da8c2fd1c5b9513224733a4df61b21121102979b93d13628c9740c36820812ecf428e1a12a28d033d9bd342067a4f52f45e1b412491746d2b046cc73d8190351cdd6f09)
(packet 8 9 13 0x13f2428307d929ac28c23e066ba5a56c30a4a3e2a43478a1b155188f12747a8e06cb08f8a89526c4564614b0d0a59662a4f613591e248c818ad3666a31599e8cba19150f12953622aa365cce9b0f61c5c4848d98619e676593b455369d8c881c6461a2a1464ed375781c3682ff01be07370af8d84f81c8c378a6c6e4626f4d276065b1093e8874e86709b93e0687a0843e12952068c9669a834791921e24b0312b099b82ca3ca4a941e4999fcca5d8dcf42067d14a8b9bcb29d0426a68f9e9032331586d049e93112a2666226632658d859103379f51e46c91c0c59e06a9c661b4d4d9032073d31c43841dacba1070f33d4a9d10e2567a3de1b4113d4d92a1fd1e1eecf4088cbdc26cb70386829687ccc968f63d35870b))
(br 82
(packet 8 9 11 0x45467a642172f348cf1ef0b4c8fd9ecc440d9e08f67c2dee10367a642bb0b0daf3538e6ca020e5ef340a9c418fa20d0d1c89bdbc7d40b3e2b190f2116a77f93d187491ee9908ac35367bc66174109b1e62a22d0f11e1f47f4d93345a8d3a29733061c8461ccd46cb1157b9961972581c8d9e29c4ea362744e93e069b010e32f726e9765b3c3381371930bdc1ad17039b98ec38583f66e4ecf480a063f497a9d8e3f410e4b45a9e36045c2cb32d4ec6431ccf232fdb28fd4be2a2969b92f63bf602204ae88b20e9640d3e591869912e8a8711f4a3a2e06694ec85e759)
(packet 7 9 11 0xf308a4d3dc4dcba3fe5a4e4f786c2c5183688340c9a9b8590f27a86bdc3f8d67b82066b479b41fc67429361689618a5a1b0b1fea321205d84cde161e27f918671e2359fca31fe45de28b26847c2c4348f919ac8ba2d12c30f14248492a6d9e84586b39a3d120b28321a43616970728b103919fea326b2d9f4d))))))
(br 80
(br 94
(br 130
(packet 7 7 10 0x50491923929238889598757186c78cd745984cc2d764d4c761ce45d831e62612ed8648cc3247012e226eb748ecb0b9cc3c2649d2263e5049a8c3aca763246427cda91bdc2253a54e1e63925a1c2e730319e186f742d8e30cbb08f8593f37448cf12523d863dc0c1ee4ef310e30d1f0b10687aed3b09)
(br 123
(packet 7 7 11 0x13a9b1865d83da6f259a82cc61dbe4b35125a3cdc47c8e72186a5a9448d37472462ece45986d144fa08921f12676183686d2ba2533351362cea7418cc2c5064646d76464a7a1e1ce47395988705b4d88a89ca1cf25b10e7385cdd8711)
(packet 8 8 14 0x1412638d119819197e9d42cd6f9894116641adf4d8ca2446eb21fe30d1f617c927a0c5443c1ee1f115992b40c23c4ce729d4d89d31e570f61823c873320c1328f85c0c80a16b308f859312173522e26e1622f3308a976d70b2dcdc13b33338f75387819d370b63b0e9687091c0c47c3cb385885c0c61a170f0cf4b87361cdcf611f535d81fd3e7b206c3133818990feb38dc8c1ee364ad8646c30d3af908f61c5d770fac84b2dc539ec438734790b6383da9c50d0e3da761ec32461f3273d90b133238dacc4e6a611ec38b820e4b5346e16bba5a54799094cc7facc4cdfe9bbcd2e4ccf323e23e164462a20c43a74898cb0d8e10193a9c9b9329710e464de12e5d44a6ca788fc44aec2c22532978cace372f)))
(br 82
(packet 8 8 12 0x22b1908cc2dfecf0f7678972367f06d3090e4641a069b07f4d8cf4587f20225e32a70f29b08ad64f21e4239ed4e8b12daca2a22b1922a8b5392636099909fc1fc23a5d4e7b22a4552167836c654e8b7f8f942d1523208f2f31a9d8ef31361053ba6de2136ff2168f03dc8d36f72789b4148ac8447882bc54f0f0889b49aa6de2f73388513385a3c3b87d33a6d8e2431912146697030f2184daf145b0c908a1b0c950c37bc444ad8625a45d86249b4d243c1ed866d4cc15e22330520a3da83210de29690cacf64ac55e9640e0a6745b0c3f56519e80cb6428298dfebb)
(br 76
(br 62
(packet 7 8 10 0x8d91b7f9fc48de23ce36a722230de20a378d35febb07f14e734a8a714e736189712e39c6d6633c4b5ff210fe39a557613c7b98c1ce024d50179c6c8da22267417faed46751e233d46a087f25aa312e3f8cf445475d228f1232889ff4d368bb28c438f17b8e65d818cce56c8b98d776f51b0c848c6505faf39a8f31fa3dcc69b21e3f5e71b11f5a47ea3f4196bfe4289)
(packet 8 7 13 0x2ed0f0ff18cbb448ff414f980c843ca5e1e2c31e30587d3440c42d6e892cc7b8b73fceac3279111e60fc12c3a593a9cc3188961a5e404bb7c880cfcbb82cb478807e5f189d4e60c33a9cc8b97d34ba6d0428e6a7808ea43d7608b80cfc4590639aee5a46c67bc412e73050c31091de878d2485d91c7892c6335135678217390ec148589621f3961cd5772d19e0e67b08f2faec7e1ec5d9cc8e25af319e222cf5dbc496750bb28c8dbcc5da6ec3ae8cf1464dd033990f5db0e9b013691b106bb1115d9fec313780bcdfa95))
(br 124
(packet 8 7 11 0x3acdc3fcba1fe7f56c54519051fe955d8b313f79a8c41656bb4eadc41499c2d1e4cc2ed070b0a34867ef34e818cdf3313741c2c96bce2acf05393b019985dcb451a6e21d8e7527e216876393351836cac92c2c92c7e0a176b70a25d9bc8f882d0d765d96a76124ac16d3b331063fc959989d90aec7983ac2d0ec723e13b4b9189d1167d13a26e46871234388f5d9d666a38a887176808a39ba3c5380b687a19d616c723e25b058591f2ec9092110ba5a1edb352462ed699acb6860b6951238f8a1ccd1e87217059ca761ec3)
(br 130
(br 97
(packet 8 7 12 0xa33ac24848f11e30f449091fe78a265a850bb8086128825b1c85c24ea11e2dceb0927288a250a6d11f10347b3cf730885b1cf10f184a141b6168f3a8519d485a3c96bfcf144ab48f9091b467c86aa48490a1c8c89099d3613d213dbdc1b509576b31f9f9354c495c8478a5a43e6290d0c486b3091539695d90ce57628c51c0c4194721135ae8411762de4a1766a59acc24ea2065dc844fc6f9084ad665b0909596ce4a22173521633cb3391172110e598872cd7c7b96f2cbc445cce146bb9085d9bc1d4589ca130b2032d479b4d29d)
(packet 7 8 11 0x14eff0f18789fa24bb969094a88caec8911e5d8bb449d4da05f81844a8f035d9ec5d8bb36c2d3ab71fe788f14a8f10a3390c24e479c45123cc47c0e128536851851ce6068b90b0d30384a3d5a1060bb3ac645d8abd84a339818459b42ecea8384c2c1172144822caecfcba1b4a3038c83686d10379c86b25d0da51849ec28de20a396c2492ce4da4fc1ee06bb909a53acf))
(packet 7 8 10 0x203371164dd2a90c6c1e69b28e6e78b3c46d0e3fc224db1b5189523678d74538bb84bf40e71b599215d8bb29a1127b57c6d467d3aadc8a9fe22a7ba6c97cade226e4dcaf150a3479844566e878f72b8da895687b843cae1ec722a36867ce41b4908f672890cf90c555b3715d7b8f79f8bb95bc4bac3))))))
(br 75
(br 103
(packet 8 8 15 0x1052662b6060a54dccc52af6171913632d7b2321642e6a109aba062053999c2c08799bf6763e442eae97d6696f38c84fde7091098f9092495f212bb90c0e0a0b3c2e669b0a5ac932cb918658414a69f23282a2de72714a1622c62b338cc2ede9d0f7859e62433b2770b81858ceca4c2c978a7bde17350cb97be6660f24653928c0e0a2948487ccbe673596885c64af946232b3ccd970391c342771979885be485c644dc8e2a0fa6b0a34c9219acb490a728fc148294d4c957859352778558c6606ff10941858d5c295ee535628f9984cd740a6a54194691d3c85c2491853246565f2ad1198aa9617336583585969699aea671920a26c7b2054629a40c65621f42669d7ccb55b0979cdc2c62299826a48e232f3ea8d9647c26547230a723e9d2d8a751c1606f1)
(br 121
(br 76
(packet 7 7 12 0xd66515213e7581c2c5eac427d7a8907b519f49681deba7b8f89d8f71f7ebfc919235384bc9a919ac214d6b19984ee32fd8f8b49231985c344bd4e436664cc1f4921f4f20a33d9f4cb5d808b109acbcb1aa81edfb3bacc7c445fa0d6495ec0425f3556492445230b8c885cd65b1b08b07c9f4aa6b5990e2aa411fa5f08b208b38d9fa534f8491fc20963090d640a9cf69d)
(br 88
(packet 7 7 10 0x282acc0c4dbe418e9d4190d46cf94dc64999196392f0f3198d933247152668cc6d364bc4286340ccd2306b0c6818cb1c1ae5e22a811ae331b258f90a4c0dfe25f4915d979e637231025184763c64f6a7088cde7a0f65d0b68113a46ca0ccd0b409d63309)
(packet 8 10 13 0x115127a5a36a70a7a092f8d8aca732f50432c9ea6e1af98accc49e2a12e1629c4054e7b20253855e366ba49150ee35a6e666f97c645383dc2e13051f28c89d1198ab1e1627446c37a76032f14986be4ac8c718ea49ad3580901858a48c7acc55f32d26e1f25d1f25eb2d8e3e48dc2cea12f35a6c7ca1d3b199984b1fe8d890849979a49ebe6669b29652636204f92b2792929ed76427b0baa427981c141f31525897c6c12e5f334d92b18e31d0b2f12f7c98d1610293cbc6390190cec6386146eb240d2c46e1614d979f44be37598ad74f71953a9449d0ba488dc54529ac81a370b45895cb50113746c9b0b8484e8b625f198598414a6b30a8c4666e408296b2614eb2c8685d4e8652754a13af91faa58ca2e669f)))
(br 94
(packet 8 8 11 0x46d663f53f11196878f781c148088098d32203111ef0565cbc47d6626ab18193182bfc1414f6d7098f859ccb43ccc3982754a871a909133031331b16732d0f3325da49b826522b38dc46324245298f4114f81ddc2756f9988dccd4a59a1e1f0b0af7ba1e21e7b538879990f10f411397f86f47cce0625f0d206ff0de4f43cac53245443c2e9f1b5984fc6c4368315272879698d91b43d330b10d8a84e8eaa559c2751ba7ace9f85ccd9723)
(packet 8 8 11 0x4dc9b0b166247332470d65c54639764cc99c8c63a6620d9687010d97433790f0f85831a9c4ec8da1e664cc4ccc64ecf6a781a6c506ae47e4204d94e77212826399aec075439334d8083ec7c4cc6c21a7ccb666635da8dfea517622b0d918909279ec0c4349d59886acc7b53c8e0a47d334ec29d5aa311f818998dacc0cf03236b337aedfe43d032b41987b81906a72ae8d843a7507090a694cde4348ccbc566df1b43ccc3d88dccc8289d8ce3303379094aaec19e0631c81a97238a88cb1e1231e1e4d4288289bc9ac6613492328793a998dace16b1))))
(br 120
(br 97
(br 145
(packet 8 8 13 0xa59374d2971701f69ab107d589e5368f32c6783ea6d620a79ec14da26c47b2e6703133539153d82cf433f859a74494f697a9c98a5e4c5253da94db05a582dcfc4fed213f16736d2e4b698299c2189fa97059294b3f9ec21a672f4dbdc50c32ecf330ea58a751e13213a80a64206328fa59ac999333f87f6787f15281102279a4219dc405523f35a6d4a13a810a933a24275026b2d865a6444562292818aa6c9f0da1526915288a64fa6b3ca8c16c7b23d0a0db054e406d3da760b4b8094b8a854e0a6d24a9cd2c29b4ba092b88c544e8b486d33c150b3d5394b99836a867b042d34a5c94b249419ebf4d3697f29b491533d88a6def0f)
(packet 8 9 12 0x4d563470cf4be9b2b19e5252f292a0ac6671507d1e6968789b29a4ea8c0fea74385da634d3c9411125d93a6551a64a59434bcf20fa3ba2c1f8da9b1353b97607fa6c3d366551a944555da0a6a0b74b9782962abb0a32d9767516f9a8a3acc3e9ab199c5c8783688555cb63de6e29c9d87c960626a368bb0daa787cf6570521e4f42b34d8ab1c4294e0b14f4fb598ac3cab98e31e6e01fc3a7da4d341173eac69b592c62c4bbbb90b3d879e65711))
(br 103
(packet 8 9 12 0x5945394b051358f82129e9eed68327aa1884cb413b6b25a6ba9cc6971f8283383ea044f349254f5626b91a8c2da664cd3626667123929233e96c91a7e062a6918446868348d1f274ccfe08384a4b050b193c44889114c8612653a53ca6ccc4093218d626b3ec8d46cb0a34a88ba8c4792b2131f3da760a147352a717107114c89914d8b8a32548b530a38ba2222f334d933419a54a1358f88f1f50592c0c888b618cff2b10da69257fccd62bb)
(packet 8 9 12 0xb129e7b0f08b9e89cc7c1ed4f3d51917053e473d4aa9cb71b22e9e90d2ae2ccbb8fab682282adb4829e1e9507f42c3428eba2ed699e810ecb2ecb3699aa753207f9e8635dcac51c0e122c4cbc7c1ed4f0f0bb0bbafc264a2164629e8e13dabd04589410a08cd2a835da642d65b518b596c9babc263f035bc144463641606505055d9052d845e029ad2c29701a69e4465469994b4cc8b53c0ca08a09e52a40e0a4cc9aa674b0992e9e546bb528b32365d88d9bd667f0955d895599252068726a88ced365b1322d9251fca09e42c9525b43a8c3aa3228f192d3052ea3087f1773337d264a236494b36911e52d1b3e94b46cb3492d247c8b96d47199aa74999331862a40d1544a322bb191338a88dc5623493cab562ff)))
(br 130
(br 65
(br 129
(packet 8 8 12 0xbd13e86a2428c9f12351d853a86a640c7a0a56b2146951e70d4ccb414e6d5e84ccb44caf6c263829546cf48c79cb61b6910d44827e8ecf458b153828eb7ab91f79c342ed629d4cc8485886aec26e894ac2d6e29c22d4695085c94be9d6789f43c9bc8c5845ee47539e84ca3c9d1334385c957b3913e21b1f05dae8a72261b0b5b82596f6f588574ea6d10a42ca736855e42a758c354a1234747c4788f58a64448893698ea75e97d4ec9f067d5e62216999cdac4366255e429cd3c48e6a4d6b233c9f4587b27c8fbcc48c2d335d0a5c8dee244bbd5e17254ec6442c4dcb6b14f893a3c22d3e092d4cde915da759e2af0b163375b89121658cdc49522bd1e60f61ed03252d64fd35a9c9d9e2c6169dbe98f09)
(packet 8 8 11 0xf330c97831e8f2118e25e9d9e8a3165bead69d67c9de64dca58b1b187b06fb1ade914eaee17091860debb9d91f2729b436461e49b0de8f24a4f50a16e47a165a2de733706161898a94426e24d531b4ac6964c5430b1379252fd4d769ca76170f2165a4a5c8c85935659195da642d3352d32585c253a1bd232329cc2c9a97692c259e274528aca6b094e53a2b29d1354e96e330b14a2b33f2870b25e1b49ccfec34b4ec8d86f7))
(br 55
(br 54
(packet 8 7 12 0x1377998f090bba189caccbb5e90d5b89caec52e47010612ed3a86c7ca58accb452cf66f0b61c3c48e4a2959633d7614b639094e66f0b2722953b2361bdc21a4d21b894cab2216b1ac37912585d665a434f71fe86aec43486cf4f2a7b484343dbfef24deb31f3dc538539e4f60a77fd2d86cf909531862de8ebb0895d8c3568c353b3c2ed9e48d86f705bcde5626eb7918b0a9c9d0ad28b3c9bade4b0b9c89d099aec2c2ba75528144729d17a1ee429926913852d231eba54d5d5e92155c54e6a54e6f5d4ed66321871f24a93a3c4d987531ee2f485b0d5a13a9b42d6f3710b61b1e1303)
(br 76
(packet 6 8 10 0xf310b4eaec0feb165976f70436324d4d88f11f33a6c3daed7a262bb4e886a9c4daf42ecb29d4883cdff1f0bb96c34798ee9d90c0c52a062971f42d660b32fa757632c4e617039b8bb45e1b0f)
(packet 8 8 13 0xa761c040959eb0cc29cc3c04a9ec5b4ec8d86f72862ae52cb6c309da5acc2deae13aaad5e129b8f852b2c47b0d9e27c2d8abcdcce9b7bc0c2f52210161c3d1e51d1f7faec10d4ac2e0648d0d7b845a9430dee4dc92ce5198196eae206f30ad849194e606bb48867ab48fbfc3dd870d90896a541872d8586197abba9a3c9cc361e29c7bab42129553af4818c37b835cb602a50c32b612212c392a32b1639010a759863a9d870f12361bdc27d8627dee23c61a959e0cf5d11e11f2565c25630309115a3d47aeebe1ee1fe8696e069f1222448998af42142ecb61227c899085db3c44b0e72ad1f2465217f8cb22c3de96c363a96ea41)))
(packet 8 9 13 0xf3202c315ab1059a445d9857a2bc48d66bd538435665daf532147190b651ce44853e2bb23519cc4e6968cb1d86f705d90d5898e2e495394364618e4e6477724a4e4c759a1e162953922229d0191a3c06d92d2c3ad3616c761c3c5285da94448a50b344af6d2a71fe4b53db496908f3acb6b2c33684d17ab104f54e1224d58a3d7a4f61b691665dcb5322649bb0ca1886a66820c761cb6b31f09f678cf2ba5e61af353896a1b792c533479094118e2661a434309654a0bb36a657a2173b2eb4156de45eab22babd216c333a242f5860c6243233da9d5e2f532b18c891af44f97b470a76794750dee0aba3d0f5ed4d0d14e61b1e177921e27c23d869919e814a85da6430ca736a1f595ecf67303)))
(br 135
(br 60
(packet 8 9 12 0x2ec26e6e4b58f0b086aec5bd153193386b2e2e436465048ad248891140837a3c0de8f3ea6e6e8dcf44c810d1e7d11b3eacd0e04347aec206069b11b4d932b337d3616b12220deb12367cace462c446d4e8aacc5fe668d854d6b86ccd1ebb8b94d2c42b94b23c929ee36bb030a1e72444889119ca1e36b385af44cdf247c58d4e8fcae2244495a233907b538a780892ac667234782a69b0111914715a6ac49591520222b4b11558b2edf4d99c5c2b9ee45657111362f445d355219c8b52826def15149aba733d40844c4426d96b147c2e6e26c43c4423d7a2f42f64b4ba0856a1eb208f589bc58a945892c163371532bb4a7311a6c2d8ec3)
(packet 8 8 13 0x14b21abb22a5db2c2a649696a79185b282aca549b8bb4785a4ceb165d3452ed34399b0c2c4f761a7691c445ae1aa18b111599cdd964364629686c8c4d8bb32d2a4d48b9598ad35633361be4296a5438a1cc52d184968accc54a1ef4309921e4b4b9ada5863dc57a6c16325528bd24a47cb4cd52537ac5769d0995e8b73dd628fa985e8bd40ac45b92a16e6104e8c25b5e85e96d8687a58a68f51503dbe88aa6c2dc469a650ce52d369d58dac618955b8672ae30c339bed25ad5707da6da69255e2acb58a3c3e67a09554b0cbe845d967d47ac458892aa53619cf761a76d23dc506af3d8aa966f0b))
(br 121
(packet 8 9 12 0x1212f4b12425e96265146a51465ebf45ea16040eb3339dc84a34f8a34ed636f2665185356299a8ed649c998cf19e7ba5a8dfa27d1f16e28cf6277594fc04b4a970b133ae84cd74f2b181cdc1f29f539155282965f4b13217d623e5354e87c9171552ccd462f44854aa701f547aabe666b15782f62a2942969a7985d2c53c8451851d04b60fb33266a0c8676b181c342772f5e93312f09da3ccdf34b1035385799ced62c7)
(packet 8 9 14 0x5db3e2efd17a30e5e2ec5db0c5daf5417e8c319661c55f33340c29546196af13e32d0ea37c82d93a4be96c37b925584998de28d32cb81c8c978246a68123c489354eaed62176bd33c5e9775717643843a741e516a52c59e162bb5ecce2a14ab711e528bd3cd2c55cde5782ca74bd33811e11f33b0b3eb29d29c4e8b74d9f4b60bd2929d92cd522b1819354dc5396c13a674c94b332064095209b3ed34b613b2513a8748ac426e9b23c810812661d6f6592d8bb9aa756230c4ecdc9aa444dcfa6d0fa30ccf3352b3def0b))))))))
(br 126
(br 103
(br 125
(br 136
(packet 7 7 13 0x41b0ca1c4d2f0f3418ad286733d9134865e50cb1bcca1cbd173f27e2770d909291873f04bae6872197827e43639bbdc4c43da2e7e29a4f54b0d27e27e7613f3ba3cb49dc84b30322e12ecb25317bb839a7c98bdc4a6872100c6754bdbe868182d53e7379cf69e2d513045a967b4d0f626c3da5eef219f827ddc18d5b4312e4f84495b659089f16a16b6fa4a5e7af39ba5f1b)
(br 130
(packet 7 9 10 0x2975597c640834ed2d2f5dcc42bac2d2e3225e6f29242242831298a852a0d2ef79bb2c898898a541a5e7e49452e131345d772d2a62a60b68fb7a0e62564a3aa6832a62d6a9a0e63190adb0a6228e8f2b2898cca67f03)
(br 148
(packet 8 10 13 0x4642ecc340d528d2362f430c1ce668f5e9944cd1e8d54851d3b4dcccc356bdc56825c8b54b2c4dd52f7468acab430d5af75ec545b959468b6cce762b45c8658a89756a359615a13e4a1ed322a4ad469be06176c3053a2447ab6067b92e6f08bb0c5ba344ea0d7625f3320d2e4cc97a2e8dd4ce69b5ea5459425c7f4d8f32e5174f8d97312fb6cce1a3cc19429a5d361532145cce762448c88b488f312f86ccc4b879a2e9f1bb6cb479897a585b4bb2f1ee485161e72f4bc36673b3b80ef2f14e6641a5c12a65408774b8466972f41aed7a2a699aec9988ccccce8b2968d84b2333b0a75399a5d9613b2a69dd9cce4ed2e6f1164f4d625c8b65d2e06a5)
(packet 7 8 10 0x25d96b907745c6c465168a822e372f10d909019691522b3317345c6e9269266cb4bd349ba7e999199d899c365e4c453d2c262959ba5c29c9bac8a52335914e754bcbe36bd121658f1969494bc8ccb69a4bd195e8968bb6598c22d9696d3424b5939af63717))))
(br 130
(br 129
(packet 8 8 12 0x1314f4988b53c4989e33d4ad64a19119e81eeb29d3c42349fac8a7b79e232ea68398a2430e424f45aa96a1c848249c53c7de2b90a50899f89516d167b2ce4593147cf74b538a5cb4b92a647e973109521e3f3d6189d2b4bb2aecb161acd2e4b2914e2b32129e51e961028db58cba9a0e622d4acc7c40845a36522d6a6830ad24e8d94aa66d9e84ea9cc314e4b8a724a9db08ff2ca2c3a9315a92992820d6e8d45815939a3d7a4161d2e7f19)
(packet 8 9 11 0x2d427b0d462b5771f24a1875990c5cb59539b839ad52e0a5988c394a54948a9ad6628941c9c2b7119f88c9b6964b65e186a38f86f0dea70bd8486945856d2c46ad5969706b29c8ca2e9629cde6d2521970944894b0c22d4653a2662040a7461a95968b12e09e8b529375ed2e328393bcc296539ed2e0da2b57b4b6195d25c2751141c9c4d42da761204f848ad7c96c109a69ad03533fe3f4b518a30c34ea0c25d725d1118c89d17a9713a8384a257713))
(br 120
(packet 8 9 12 0x435170ff8b846cd434be63ea327a45cee9522e1ff1796b0c11727a3499a5e5e2648fa3418cee974a9012b2564faa54a44d51a5b0b72972594c7c293378c94f0a5b9d265e14f979f4224fa224d2b59ec45471b098ad63649451a542373d2a6955491f46c8dbfc9396b9994b8dc55468d949191464ec61ec73522b5906fb1a2a9599c7df24f493a368b1460899ea8e36b588b2c0faa54c63247e6a2937329229428e6a8998a4b4b08d448469f64a2da4cd4d2b3d2b252e622567a5393d92c7cb29021f51a28c1f5465d52c66522531913593a32a312d86a544ed299acf62303)
(br 90
(packet 8 8 11 0x11b25a28c96a2e96c314b296a59989547919202196335929646cd546cb115a588d8c89ac6e42115466968b0894c8998c884a366b1b5182428ca8e068b61847c0c1949b9c6324266aa365bfc9e846e5f2d5e846c544ee6f1f9a865cd48d91386af61204b93745ae4d232e7aa513b2864ee7b4b8184f502c365cd6422948d837ae59609d4fcec8dcbd7b5914641838a5d9629c9ba06830a5cbd06975ed3632f307fbcc30e276f9f89dc364e1e6cb1733b8192f146998d893c0c81b2c27af381a5f3b08b25ea3b98a325f494bc6e324bc9386913e954c9942b4d315039d0c5688b8da8cd2cb09e92f1b24e8d89ea2451ab643653482e517272429e9471b4fbce6f11)
(br 140
(br 70
(packet 8 8 12 0x1febd0a93e879177595e8a31bc5d946ff7c886bfc26662acaf4999599ebe4cb552b2266cb177137c93330c3dd76bd0aca97538d830a65acbde66cb0b74389da1cdf0394c942b586535fe17b2744c5d99647e5f337c85dccc8d8b5d2cb5d6666cb11b54933518c3065b098bacccc92c6e970394c544f9761ad460fb2941861a26ff18612e3945bcc5dd644b92f0762784f4bd2d162668b618c310e86a2e0630d033dd77293b861d2c24f3d45bcd1705f51d6429703478f75d8534b85497c2a48132c954610e511e44350e26d466545ca596a5)
(packet 8 8 13 0x37d949d09d998bb4caf429d7a11f979331b88899ab5f205b79be43e8659be661f622ad212659e6bdb29d4266f332df225e4da9d7b15099cbd763cd1612f99a6d7a3dc14e669f65a94103b2a2a81948f322a89a8c99a26bb7c9032061d5153cd2c2b297799772f12e1029d5dc4d7a49cbb13f030974d8f340d161ee4bc9e57226c35d9dc27de6819135daf422e521bd17a98a321a01c974874d26f1145cca8b4f8486668b61b2d4a83))
(packet 7 8 10 0x2545ed3b3dc34ff88c0c54e523fc29aec44a8d331b1359f89aab44dcea2f66b27a591113f97cd627091293e52a2f4f90ad5e9f2752527ca56b22f4f907caed5a75129469f2957f889c242cf0d46ca42eccb86be66a2b31b4342569aff0778da1a7fc8419632d5b498d84ede7212b72f86ca54b33))))))
(br 97
(br 125
(br 136
(packet 7 7 10 0x31c29f2945d370f04dc3cff012564ae064ae1e4349585e9ce631521a0a14ad1c2dcbce7299fa9c9f93d9081436b8aca61e12990aa48689ec24b9a6e535d97bdc12a34a3c5291e4a9dc3dc97bc5367d50894c14869174bd36a512f16f3d849174bd36954188aa3c978b94a41ce533d4ac244f5298b887cf65697a6d1abb)
(packet 8 7 13 0x4540b2a765a50ca6972f1479882862b4b95b1c808fe2032d2854646420e2ac723231ca58a87394a854f272524a53a4b4fe4a54e4a44a68e9d2524a412d1f4707994d657aa7065a3c773a94ea325a7f9389b1fc2969619d7aa78789b12246a942362a1e25d52a84a082ab5978a8e8e16c86a6c26cb78c994e96a3a7a96532d22611e4dca52abd5dc5c5d865c25194e8c71969fa62b927e4ac50c9c81cfd4e2575f5dc662a15d90ae4978a15cc9dee29c2decaa7a7e57e072b12d29e962f5655d95d2334b176a529652e32bd7bcbc31c7bcbd4a284bd17a485434314e909b44657a465428337c9e5305))
(br 135
(packet 8 8 15 0xf70bd4f64e1462857735079a990d5dcf63f1327a14f47d3a5ba588347d76658a71968b196a30454fecb47e1a3dc50a8e929b10da0c66d628433af451c7c51aeea733022d0ea14e88b1727b5d95f0b9a6c56264a4f19ecac4ac04e9fd96f15ccc62a0cb9ad542869d92c2495adf318f816ccb84a5412a790cb989eebeb90ad2e63e47e135317665bc67a15b25131a5b2c9fa7a2967f658cb29e9f2b94c1425246aee061e2b929c5685d5c82e69a7b50aec5daa73d95c444444d5e3490cba7ca42eea73d9593523359256950b6137594389a93593d2d434916e26d5216e9513d2ed65772d02f8b3c9c46d64cea34eb2e6717)
(br 130
(br 123
(packet 4 8 6 0x14b26a21cacd2e52ad0da5c8a32e4a54acf527)
(br 93
(packet 7 7 13 0x20c2e4cea114a2e6233d13a0ce7b1dd4211a774f5725d13d4793dab8969fe2556e8d0b73b9293fc46adce6a103fa328d7f83f8bd47a34459351721b51a9d47a84e633a584eaf42354a47d3ab90489fe3e2457aad29a0da9d12920a36ca05933a2c05933d2d3a8f14e4f08f5e92d50d1a41398750ca9d2128d454baa137cac0ce8b959314f4b6274a1174df03)
(packet 8 7 13 0x31d291f265893b2de2ad14a24ecb78ae45969607f41850d2cdef39393f0a163d2e5613f8c9ae0622629f354c445895a6329208beb6a11194a4f10fe8393b2c11ab935c0e2a2569f14b32d3e7f16b2d8849b427cff2dc4e96a30873587fd2e56c72324387310e21cd633a59192bf3d2d73f16e16e7b131baa1ed629b317fd2cb655c29673949b4df038fa7411e94af696284508a137cace62be5b07b0f69550d2d46297271571434b33cac4ac835e839cad431529695c7d8e2549fa6c9383d99e566f065358b92d93f4a51fac890ae4b09e33d12b7f8abcace72933d2e06a7)))
(br 120
(packet 7 7 11 0x12b14b95ca405b3aa534b99c54296a5075266973199a2a0babb45683130a10eaff998bb043a869715958a526651e4a5249f0bb4d8aa8626f909aa2e4e1064cd2ba5aec4ae4e20c94895c9e6b4b998a5a8d135da86921362ab593fcb73305b10da0d6d46185a5a9626bb96c5c818bb8985dc4d0711)
(br 90
(packet 7 9 13 0x2944c90317315a5824ecb9a97a4865a73848a58bda3d643e8bdac87d2c3598fd36329d0b96597a18ebd97893c24a794f9794f93d2e6b0104d4a56591f08799af4ff4b80820c7f5be127346451d3365c9c3f819e66a3658508b965cd516266cb04564e5713d968b4187f149b7a8cbd2dd2d3b1729a9884acd28b2644ccc42564ae973339c2407d40c7e9b194ebfc23ef340e0244dee0f393c0465bdd0711)
(br 140
(packet 8 10 14 0x48c5447887949d416d520f70f7439be6765051ccc90d1ecaa6c544897428cb63d8915d9d5f29d10e809764e87121265928978de1766f93a462a27ca986f94a1c0f24b1be8e44cbb7fa3ceabd2562e62622dfe12c5da6c89a2c5d88b7f8ce9629c5d88b79cbc6384daedff21136f737a945965229652899266a95cbccd67b8294834d29a534d612d51d363eff23e29667171fe27f031e7332d8f34acde28c8a8a399886c0c93b2cd6f318e17cc2c7c4c565526066b51bfe97294e91317a5194b89bfd115da34274bb528bb10e3dd1533a74659165da95f22ec0ba9d508bb5ebe463c462614a9d0cb4585293a8b94c9c2f44697b15a5b1de683)
(packet 7 8 12 0xcaa7ca44ce12226ff4044a89b63c257a28c15aa7aca5ba58a3659d43aa565247c496933324b177ca748b88894b7fcac1d4b9529764217d110775262e0672da6dff33518ff0ef1723e88c0c0279cd1f17a5cad2a0b6ff12b4ea22117337f97626bb)))))))
(br 91
(br 93
(br 130
(packet 7 9 10 0x4ac9ea5615992906770323e7321213265252830ff4ca528d103948997882663f03b7cf4ba952124adf228eca3e5091fe2761294cc4ba3fce6a128229b2f4e9292570946881a0c94af489ac72f0bd5089d789067b20652c818489b0cabd06b252834ca568240d6f7da36623c4949944c90337a744ea5225afb98881bec3ec5b5915f09408f14aa367a89)
(packet 8 8 12 0x1553ec43c94bed0695133468fb3b93341c4cb1a2647d0351884d342953612b4151ccd292260e6264da8d51c65424cc22683130d226412a9d51ca5434b046a84a7a56525b78bfc4f42267aa92368c8268da899ea8c5188ca8d43554687d91b252fb51a362a21b130d2a3090bee1a1f6a7ca41ad5f0d3ea0c89a854a2568d845a9c3c2dbc44191229f292a646c5b46cf61228e51a348ba5e834dbed2b110909cd422f4a50ee5663ea314a0d74f32c34a4a421dc328da8d51a84434ee284c61e33d53c84c3506959983ba54494a9a1b0f4aa344561a4cd2a90a0c419212ea8626f9))
(br 83
(packet 8 8 13 0x3fcf13cc889114d88f9ecf922f1b59c3c2d5e644c7dc3c58df62dc6e228b02e48933c14f652e367988c96cf326447e2625e671edf70521ef9509133ec7d9e31b2267d87dcbc8a840a24f19e9a636b588a8c7897a1474d22b4113114b1978ca69622d4104ac9e9b3787927d071979894cfd471e63ee8f2b2328793d24294a6df73b888fb0e63ecaa52d2d2b1144188fd1cabceeb29f052ca542045d2d3a655c82e53a5b0e63bb782dd2c47c6f3f017cc53fa59f7470b6276533bac92b23e23295e1e534b16f4fd4198898cfd2b9e89ec6444cc63e4ac41a3f3f17217a410bd134b94dac20ede5041053b6513a41a26533b339ee0b03)
(br 78
(packet 8 8 13 0x1ce36b308cc0d364bd370b58184c6971b1315ac0d471f11a5253621226f0398ad444e62f151cce9a25f7323e47ee74b11997acc1ec99329251f5424cc92a66a346c0e52ff04ce1ea389be489845ace1e47c1ee3f4b0b2a5f2950bed461f63ee5347059dacb64d94b3dc7e070502d8ae4648d99a6e064a44f1f6a90fb8da8e4645a9cc7daa6672d2668289ec8427e7a46c656b0345840eca212898292110539c7c5664226c5f8cc0d6a50cdc4551a22aa17c8849b60a5b11a2526196bed46f3)
(packet 8 9 13 0xa30a38dc4446666f309ec45e295236222a3798731e7110f381af536b507887ba5a8e262d5e626cb581c1407d9d663418187da82af283038284dbec830f345841c14fb989d62208b1948457a0434ab2255599885095c22a04508f14d93726f1b519a693115a90313626e07410a9998af7d852df7290fb5493381cc682f3131519423ccfb5787b5651f81c1422ea38d84c6829b819e61aca3a6c1ae36f37dc451a3ec7da23491e628282bed23190e63ec949f63ce830333cc57b150e67d9170ca54899508992a61e2ba65293155aa8c22c9b5ac0c12b0f41826cae958186b51d46fb8889dc851b13b90cdc81881cee361214fd648d95b04fd26b31b3980af59b7c6e07119bad42d66e1473711b29b584a667039d888ad426d6a9f236371914d12b291492e69a9f9989b88acf69e8b14d998a693788dbcd6a38dbede701))))
(br 94
(br 121
(packet 8 8 12 0x2329711b7da548ca5e83135868a5ab2972b3558c9591314fc24f94aa74978f9969111fe49d4f318294926e4cd2f1b09da9eab058cc7caca927c8a70a15394923629d8f4118f5944bee6229a46eb32f14798becacccca08227615f553419891b237332821371b97ad40eb418dbeeb2890978984bc6c4492f4b9ec2b355a5a0e4e29aa529a8126759056d664e98d05f6a78cc5426c4dd66361ed8e0a77da0c5388dcccde9b1f646c4ec654e7b4b91b31c526362345ad6446df64b612652962d6b22675b2134b9aa270a4ed332923ee9aa526e5dcabd2637598ca5cd626246cca5ad648689b2866e0e6fb9895596a64535f696937297279ac252b01)
(br 127
(packet 7 7 10 0x23e8a8a1948b52771b8cd2c8c899131a9c663e29d2524a8d94c140fe062329714e1452d3791547d2d4bcbe36b314b2b9054685a93144c0c46d034dd2e3e20705098c656b4b8ab2c448a59fd2a89886ccc21b7f999bd2e52c59a5d138c8a3cac98a333b1661194c63eb1d4e5622a8928f2927719819be0abb)
(packet 8 9 13 0x26d130110387a9c2ce9e137015756b5350459996f916624b1f3dd960b6a781c140e60ac9ac6344ad4184228ca4935a652f1b5986f44c07b93e6f1b5994f42452c657646cf77dc4459853a5cf77d89d2af13287295dc14f72f1666592f2133725e8dc549b9378d903236fb4a859c6e5f0104656b1b59bde224248190965a7420e62233031f6466069db09039ba5f151f6f782a7c879012bd3e236734d8419334dc3c4d9cd9621ecb092d2e1e292b58a85a8de950b552cfe8780c6d662674912941bec8a8f928f194e92b4b495c644ec9492a331fa9c157717)))
(br 82
(br 121
(br 83
(packet 7 8 11 0x1a486881a7e028307b41845a0c2373d4ed2e7b57820cf92588331a2c4b8a6c0dfe0319752f4d8d91b07936d2e527b50c644f89ea7c7c8b93489ead4c697458a131c63c0c19431ae54257a5cf620615e50c9e9f2941c1489897a5e1a1ed1b8880bcc646c456422e9a4968b0b2948908768b1172993894d2e367b50832a0c8d9ed5efb)
(br 78
(packet 7 7 11 0x4043dc14236661024fc656a3f1162d546097829ec3593e0d69f81a2d7225c998fc3e845c847d8491fc8b969ae666f4d9a49393e3ed1a27c4cd169b37854bec8193e23f271170351c650604ecd67b94bec1645d1b93f334b9dc4ccce4f98e11a7b06b4686b41a7d1604fd2cd6fb1162e445c84c2c64d62329f43ccd2ecb)
(packet 8 7 13 0x15e107295096b0518e5263646c86c841ec7f29578c72cb2950bec7d916266973ed461ec8b1521ee0612e2a5078934a8e6e1f6a326a485f67b9484b916691f67b63826e3e09b509bc4ccca978dcb43488b1372150cdc1f5461ed8e22222245ac9e4a907b2221fa8f122a4a3b2ca4cafb3f88dd34b0adb2908b20683a785ca7c46ca6671913e28c5ca7e224f596b509f8d82fa8c9dae44589746e2227c4cd3e7f2961370dc2a5e7665116c734888a421164bcee1a12f4d446366512e45b1cee25cc72932905ca5d3f3365becd701)))
(packet 8 10 11 0x8aa2c979ec3dd2e0f13ad5e2628c3c43bc34ba83077318869dc97a86666f8baec1d46182851c3c99953829bd76cb1054cd7215c3d8a1338cc33919296bbca4f6975383d9bc828c69721a2d5298c8772d6424660a9d4d83dd2ca5c6c47e362e519125b2ca426e528ca3413d16b581a75464c452d161b47151c6420657989158cad5964cc50a9c5093b11350cccce8b0a189822d43133dd2c998b4c0e4214d8f9299288b8cc0e0a6f1055686344c18e672d4157208b34c8453e42899ec4ce421498d9c43d87599c84ba6350a5d76ff))
(br 79
(packet 8 8 11 0x12720a8b44413a8345c0c8193213d5a886cb613354eccc142994b5319a8a72b28bcde2217256632b50e681a9e0b1f11ba4a329a82b6931b14f8dbee224644c453e63598ca0cff13a3ed5eb982c540e6a1142b511f4365a47c84c9e6e8d9a84b537818b30ea9ddbe373d02cc6b3d4889aa7a6b5cad48d8992b25648dcf4d6b59b8566df377da5623011333fd9632c95ae60a266cb26652e8f13788f31e733539137b8f10929ede31f29652e0ab323e47e7a051dae9a4eeb31f8c886a333396bcd3af9)
(packet 7 8 10 0x4a65a8c93d82a34518d221c88a0c566066f4dad428f11519374f6aa21c3d8caa321a4365f2d9a88dd553715e2beb22aa8d88bed2a21c4dcbcaf10e20c8d8979b9073d46c456b0103da85033788d9941cccaaf262a17da9c2ccde12e6f358f61728b0c782a9c3d81ecbe8996a8cd222ca908f9ed06a33b82e5015acd45ae620f6b9908b329e7b8cc16069d)))))))
(br 124
(br 130
(br 120
(packet 8 8 13 0x4f44f61e58d0c2de96274d32521247c7321e638b855d4222ea14a98d9ebb14e4943dd0dee4565a09f9b89f379fc29e7b0f04e9fd722ed5b2d2521734d4a61ea195b0c31e3e43c4f94b87c7e7a212b15692529c8a8ad948952b67aaf2821dc91a7c2473d4f96e9650445683610b0c953a7713e53ab45b8b916299a5cf4f71f518ad15b3d13a29e2aa16190924aa5252c307b9e886a54ee5794d13a7b0da929dd42b75dc4c2c523868cf5092333d722476d424919629f16d92b3d2a48c879eec3061a866f84ac55acb)
(br 132
(br 86
(packet 8 7 14 0x4bcbd039aee524e8cf176455612eb0cce4fa842c4cf659e63dc29e570f618b1122cf09e923391174395b0d766f176588cb4f851c4d9e25e2e6571579a5c30c61c7c42af54e196671e69712e47a15621964dde6976788f0de8baf43988f89b3c23d420cb2b37b0d7611e7b11e851868b0ea0b68f18e754a496730cf39894aee8631ca1bdd866f1864a45db3d4355147b784bb3cc78a831e2b8d3ad87162ec8983a9ce16c7273290c74a5424ad438fd54658733a85ed1e5361ba9045e8f629cb12590211e1a45d4eb0c23cea9f09d5188f42b3d4224efb0f79b98ecb12913f3d93bcc3dd0a42c94bdc4a41feb32b9ec3e724f48fa52f7a591f0a14e97d94d849b93a23ed73d93b0cde6d1e63cc85aed1a204b91025c9d53eaf)
(br 92
(packet 7 7 9 0x134579d43dd3e42d2e07f4c9bc9b3d16e4acbb4c8b79ecb490851adc1166f50b0e521749f186799be7a2142e842c2cf337cf5329d2265b92d25a8b4f896c2c4ebcc79887c7c9ecb616b32ed3227c7f2ed5e8d)
(packet 8 8 13 0x25a2050b8fa0c28c31d370b8f85bc2e5a8d0ca42d1e176b742c586171f469292cab0a157a26f0b96847d866f23e584774f89b6186f5ea0d3a10f2bc208f6f21f70b17941a757a21c368428f5069d61d4c2c6aa555592096d217592c820caf588c347c41af53b6b0619fc828fbccdc25a750b7288bd2dc92176b74086d0b757a349383da5a0c53b1bcca428c51aec5d93a36a1428e262ed6e1cc41a75865b8f88aa8c6d6586d16f15578cb041aee5e3dcafab96c378615795910a6523c37a75067f5ed867a9511e11351b3c4a51e95aed1a0e67513785cb48591e1066f678bb5ba344debab2885b1cc218e7328e44edf7594af46189ab0cde5b842d366f41a764aa1)))
(br 138
(br 87
(packet 6 8 9 0xb70fe1f65d4f96f3711a3ed2a09a7f05fb09e4146fb3fa7d5a811131f7233d828577135ba3c7da1629d0107f45a8422c8d52ab5e6c70a33095a0a67f4696eb9)
(br 65
(packet 7 9 9 0x5e94b55d968f22e55c96db6164e5f737296638bb31d36a11576587f5e8154b71f2462ae599eaf53a147968cf9fa4efb9b850a3ec318653de67daf58f012ae1295dc2c31d4265a2c91bed1a294918f361c7c4889161a853a5646195794a445892353b1d7b19)
(packet 8 8 12 0x1ed2eb92032d0bb8f91f2cc4bbccfb80845b0d1f28d7228c51adc26d8e0bb1945b0d429d09f899379685dc5c7985c9ee26a705c96cde1bd0ac38f8cf176c318628d9f611415558691176a550ab41e5421e438a76b20e27b214795285dbec4785d9cc4e91e7b50b0c4d89b3885dd55421374f569bd22bd11a12b5ea9c85b0eae3ecf7155598f722d8616e97aae91398b393e2e6e55d4f12243c6190f55ccb1350d54658a52ba915ec66522f4588b11f6a75ec644bd2d5ec04a5a722969e4e6b2226469f78daaab58e47c5d90161b164f54b2d0fb4b8aca5ccb0fba1aecde22ccb4f89ea5c53a2c4b686bb176cb5296113d07fa6d0e3e4f596969bd86ad12b658cb09f3589f67d5de63cc1fd4313ae87f32c52aee2e53494b2d2d7da357241)))
(br 135
(packet 8 8 11 0x14eb309dacd3953c8c2033909ccde7a4f652b34384f52301252a78bb9e89727a5caee86a537c2ca1886aec91ac67227a9cc8e022769d25b3d85c5c9c89d1299ca9e2626e91ce404cce66e959e916b385895a272943576b72aa14b94d3e024ac5294b65ca45d894aee172d9e88f434175761d532b913d284ba4f49ec2cdead176404a13692b265729da6880a7a8f0bb969354b69e2a72d9ea7447e965d8ad14b2d0bb96cf48227480cb542b9a1828522ad43449c32c83594a9590a9d65652475fca9bd5b3d12d508389a4534caa14e90b09b31eb3235ec0672c3)
(packet 8 7 13 0x123010f646676b90eeb111923f014188fa0d42c323e52c8fa9c821ed62ad24a29e9729f4b8084292eb90799ec459bc45946655ca653a4a44b9d47993b45a9c4292eb156a94b593ba199e2f4adc054327aa7063a669725918242a541c7c4e501a982656321a1943143929bc1cd3930831cc651955629943cbc95b3d9613655e32a50a11674f94850a0c2f6d2284ce9b122b38ca6441957a18979cc2f51e0df6733ab3234d8165229959c945d85eab67a5be1a135abd0c5bec781166252bba1a4450937122b34fd664b390cb15a27533435c89d29ea750632041aed9e9d92c86164844f4ce27b594a6724dc2b49ea4673290a14e86f5cc86870b094cf6964944ec0492a7a4a602bd9c89d52c9097b0ba1c8d86f7)))))
(br 138
(br 94
(br 80
(packet 8 7 13 0x44c26d865d889cbf1a910a5618b789c3c30d4e3f87f26c42e96979361e632835dccc2ed1a42d233f837aec92c2666246f71435dbeca592f8cc9d22065c2cf72d842c82b31eec3489d442c85a47497b92a7f9b9cc25e9b4b9492ae5565f33227192262de66fb5dbfc566661868705b0b67b229e69242499b3c39b0c7dac2bb208619d4619e4658c333a9408d2d9066759133679335d9137d837aec89d5d86918c9331f71319e42c3cc4d76c3568f74da3c17443b0e92292aca463224461a1c51e161232591bdd369d1f60ea8f21687618f70c69987faaa1d961233fa1c91bdd36c7)
(br 140
(packet 8 8 12 0x2344e9643a86f1451a3cab43c8fb0bb99914e20a90e657a366671208714e838a358f5906b0c73da9c6588f17649569d52e13a869647143d0629c439c4438cb216bb4bab4f2a527a16e4f55d91cdc44ce3293fd1a16e97ccc31e4620c31e5f2399b2c63bccde091cdd0d2ca0d8624699c3458b1c9493f7f82cac58f257da442c58e42cc7a683dac49725e2c4a741b1de621c18ea7418733ca3d860d643e169702be467b469064ba45662c491bdc58ccc7bb1c3ed864a61642d8f4d0f731d3385cbc25d4f99bcd367d)
(packet 8 9 13 0x4a91eaf12759dec0fa7f59856c942764a9b7b95e910cb5689d4db1c578aad3c9b798b0cf48f136c765ccc7990b1974f3e842e6f3d4361243431bfccb12f868a4a6dff0b21a9e90d528c7acbce6642ca19fc32cb0a874b5690d2bc143439fd5b493ed049f8f326ef626d8ea725e4f42561a9b79843b1c2c33d3fd8c2b50f4f65cce4697099b0d0b9b848d1a247272468da4ca465a1661b1d5a13d619592b29b8bccc6587bc4537238091732c65b0c61c4d2386c3c1e437a553e27c48de66b12a5555a29329a5b3d2e1e69b0d683578a5cb45694b92ca44788d4dc35761e69f0a71e69f2dd06af0cb85a467f8a6c04292a0d9ec70d79a5c94883a390d15b5f06f4182d92d1f4767841adc20d6f4f51e1623c47c4ccaa274d7faee6629b010954ecdca4ca41766f6184dccd6f0d878831e64b90d4943ed54a623c9756ac58efb)))
(br 82
(br 121
(packet 8 8 13 0x43b1c4e98e12f9ec3463d66669718e2bca38b92731d4e14f96d2c4b90d8fa6c9ea1a6388758b2e672314213b2110aa4a9d2e08b16baba0d4e815794632c5268f0b29e61d2d8e21a9b1062dc83ab885a6c5cc9d2e22d8e851165c98ea1053c35061d516af11a638b93a8c758b2e671912d868af2ba8b9493f085a0e969fa5caf9084a64f8f11786abcfe25286cb415a7f40abd4628e6313eac87c13d91c353e5649f0a1a79bd365652e5188c4f886d2502af0de22d0d4fb2e661ec99a9c42cf6970de9f8ad28686253492926389a2c9695a57a8d8efb)
(br 139
(packet 7 9 10 0x13309f0a78798d1613da1c3c5b8a6af41bec4b5f6998a14594918daaa5a4de7b1187b0c4cd5e2549bcf44d90d41ac61ecb10d12b2d7d8f11421fe5afb0a0a5b637dc4586223212fa9ec3e8625a20e3ef11970f99aec47d761e646137630cb4b09b5dc45f620d5e2e40cefba5bfd96a3)
(br 67
(packet 6 7 8 0x972344692f331233fa84a3013e4b2351891217197b851d0c968a358c8d8e1634bcbc4bc2c2358e2e49b98e754bc8e66cb)
(br 148
(packet 7 9 10 0xfb56d0c61a162b6874b2172f17611a81858519f41f54611a715dadc7dc2e4aaf23231d161fd3625455e42a7136f761897ccc31ab4858c655eda4bc484ca42cba8b56d0c50c7fd3d2a29f3397cb576a12862ba831062cf7d37cce1608357ac6463dc8b619431eec348ca798e5dc2eda22cbb0ce52cca46a8dfecb)
(packet 8 8 13 0x1134cc9ba2649d134ced64b451cdc78cae22c307bcae6e257377885189f509972526f117dd1c496264dcfb1465dd0666ff0a318ea12c7117d892ac597230569ee8506753a8586284459471108b53dcdf6142c30c395a66f13fd775f1964cc3d9fc5689999596a37d9252431327a4dd5b6b1962b5e22ecc750d1d8609751ccc051cb68ead92a22fb7f85689f57a8c15f330b227d5ea37dc9458e4a4b53d80b2e461e215b0b1e2ff45aec116959b97222d5a2469712ea13eb2c32d164cd461962bc4bb2e6616399b2d469f9185d9163d8cc658f25313a4ce6e838593714fa4ccdfefb0a365827d0a0cf3765ab4f24647d865cf517373c50611ead50b0f060fa7b1e2af266222ff4583eabd46fb1135383dc4c28eaf337faec20c518ad3ccb4d21ac2088b3cab50a3dcc7242bb50b0ebe75)))))
(br 86
(br 88
(packet 8 7 11 0x48c4ce462b3338ca5c45d133cc8b887accfb23868b363a3409ed7e26a397899aee2e13f5d2ce46f124648c46c95f642cc30519f51b2318613f5f51bee6e0f72b13e8bc8de31110d4b8a73ed8e07b20bec1fcfb47bc5861d44bbcc4685b0fb23789eca58970be25ca68da4c2d6643cfb5da1445d2245c6f4d863254a321a51a7df62ec5d9233ed495198c9191787acc3d899a1d46c746837acc918871f437a56669b2469f0633e91a48c91b0c99949146467d43a8de2cb)
(br 103
(packet 8 7 11 0x99851e666551b2c16e1611e43ccd46c31967989b4392f3fd76186ff252f32529b8a5aedff3351827e8779947092165261aac8a5aedff334bcb47998628c56666971e6586671f2d9332666f2b2564b29765865977330a34387b9bc7f97522c31863dd36293130c733519f543190f34d83dbcc659ce9625c8f22632ca5873b183ab0ef72dba88bd2d3f1877b2b9fc27eff88997215d847959798955dcb42549fa3b2e66fb)
(br 97
(packet 8 7 12 0x14122e5d0b6cf6934d149506d67512365ca431d1e28c8f5d85b08f348b74b1e63add4fe27c43cb6952b8c74842ecf2578881e5467f65bec1fdf61d44ed0e46081a69e45367a0679fa1e465b8885550e24699a1cf22669f12b8794799a2cea7f6580df2727d344f44ed34fa5126622e967b84fbdc1667a0b2395ca1cb63c9d50af11ee244f6244f12e8b0a3cd228c7b9bc246b248d46870873786f3ed345190e21ca3a68a321ec2079cd5234da1caa690f60de914580bc3b9983b48e26a3439753a1ee9f091c3c85b1e260ff2663339aed468f18e3cccb2d87b32c4d4b23d9963951a1ceaa1)
(packet 7 9 10 0x1ff4911690abc5c8acbed1733146f712d9996605389a8de208f2da8df69d1f6a719642ca314699b2ca60cb32a1c859e637216658a5c35e66f4b885acc99b2c99bfd4232c799472d10d96c9c570e6918298f2a38b92379abc5192d15ea314628d72cb3a90d79ccdf626cb3147898fb0df2d919ec2268b3ca8c519599993391b2de27f))))
(br 78
(br 80
(packet 8 9 13 0x20c0bb194bbcc79a6c3ee2606f27c6506bb0ea8984a5165d79a8c549164a9331730f4384a9cc7b21c3a4a43d923a188778d647b87b4a891b1d0e08710e759a8e5476125a1164395ee70107b7b83aa3c7b4a90e0ea43ccd47253285d123948f6f713f33a1c524ce13f0b66799933919a50e3da8d363dc67847519ec79a461727b1c88f37a1c89847519213789fd646392394d954d439444383db3c37bcd225d0835d8bb176264385b24e7b7b946758cb0c5993610e4ab0cb32d88f0f6955d8f322e79a6c7b25546b7)
(br 66
(packet 7 7 10 0xb332a34fb0b386bc42aef761c6426e1a13e242b74dc94e22dc21d6f01123b0a0381329a430de230c61913a6bc430de3573f8b1032b0de27dc34788875343cecb0d2bf3d96a5667090f15386f21a9ea32511524f459d25e2696182dc3d6e166f11861bd6683589f4242fb459761e63ede221c3ce666b46a2d6e5243a8a4c3ca63281667a459d444e96872dbc586b9)
(packet 8 8 12 0x46479a1c4cde6a30fb518a347a7c43c79ccd2a175463ed2378846522ac89b519c465166b946adc232755c85cd2485c66b22664a546f106551bee961722e52b230514aaee7ac30b221ca33e8711867d09f30e920d69f46ae4ea14bb8a5e9b2dab8c0414771998a3c9492dc5e39124b5910d4e42368f25b88859333c65eb9accf4ca691661773367837a6c3286f4d9c45dae51a27c7b2cc28d9ebb7883cd3e970f3678a6b0cf341c648799ef1166226cf5d84f4d73379a349a10e2ee5ac3186919e7190aa848f34f8f31e71967a5c4d84f93701464ca48d19494329366916691424e2425728d10e06f3d21d3e5984a9ec4362eb7041dae66cf5dbc4b71f)))
(packet 8 8 11 0xbb025b6365a7e66972462cca0ae50996a34ab867cb4536e2cbb19715e5225c94d2c2f14b6123cc79a7c859e63cc2ee5e79de65a851622ed6eafa79045d891c5cf31f628d3e5bcb4b62cc789f70912e7da450a2ec51b3c3ed7687ac41753584cf44252378d8596650cf9793379867ccc7daed6e28c9f13d99841b0c97ccd76b72d8b730c2dd4697c8c11b3391bce3e162f3106468bb3cadd5e27c78b3c8792f2972378ac5969b)))))
(br 134
(br 120
(packet 8 8 12 0x1f6a71ee2ec21d4e859eb0c29281928c318665a1c61c5d0a4e48f8c399c648510a1e51b253eac42e4c399a4619f650fa48c3e93f138f96c5b8a333c32ccdf6266cf5d9dc38877228c316f1332861bdc7d85bc7e26a3129a64a01fcca9f2de26b30b10fe999e8b113e5ba66664cd9efb07d9bc5b96d4e33c3e944f64ce5ac342a74495461f68553844cb6b30a399bed3a27a459091dd469d25e9e917898358ee96c2666bb5b820e5e770a905cd8e7b1f99b2c979114be7e99bed9e1f64e45dc956e5d65e8bc24598cb0feb39e9232bcee27afb27243d3336b2d367d58a5452c43d25625843bd253a4cd2d1ef11618c728c589321628f9d8b125a9d97ccdf64cc226b723e96cbc9a994ec2972596a3e99c5d76a5)
(packet 8 9 13 0x61b2cb282166ab3ab9572f65e4bc09952cf552cb25f4f99c2c33d76799334b4a48588bd61acb470bb5ecbe4e8512f25ab2d1e4e2664cd76b7162cb0f63eaf416f2f5dcb65295063af44c97a67cb68e4dc97cfc518bd618af5bd2e522c451d1c32c2f51a2154732aed62cf047af5760cb61978a3a7d46ff14625e8523576162bb67ade67257dc245d8276965dcf6520cb2ecde32c524cb84dad631725223f4b9e8bb04f4cb0958b2e6649c5e8cb4aca5f6c304e9774b9489d2ec175a5cf52b298989d186a91f689a1444c389069584aee66b7a68658948a332e676b58c5c5ae3e9e825562cb9989525b3d09565ca5f6c31135d85d8bb8bccc5dc4d0a23ebb25afb2529ec4c5da5a898b5c7e67754aade730f))
(br 94
(packet 8 9 12 0x9d2a624652bb2a62ee22974acf4252a5052ca55abb2725988515a4e99586879e929176176c3a7c045998616753858c31532966e4e6530b3f8296af295d8b316ebb4ecf52b0f266858b31595dc4c65cceba2cf4b58c85a96b39190b2173313f89885a6ccb99d744d93b88911222b310e444e621e9ec385cdc19e163d894d2d6613eaec2c1ed5d85984566321ee169d4dc8d4232cc70c34e87fccc4ce9f6f5da54638659fd2a2872f266c3445ef371475385b8b785a0d5e20c85252950de18d2a0ee9550a44589422dc39bfd2b335d847b0c23d5ab163bee1325)
(br 120
(packet 8 8 13 0x2cdee5514e4e8cb0b67ba8ceb0914b5194744c1d542a399855e133d4454e45d3d266a322220673135d8a19365ad9733247111762bf2310a27d0357a5c4deec307faec4eb0c61a4f111766591f89a236d2a830e26f731c3ed4614d47b0d0b273e87d2143dd3365a1c2559651c392d87d28e2167a3ed33a6a048f89527c7d13e85659bc53791138f86329ab49944ad0e5b8887d29aae9fe651364f9bd96411767f82ee275f2d8619772b10a5d89f65cccdf4984ac458933146b17d88522242ac44dbdd86204518c68d1fe28cc3888a31474b8bd8c0ffaeca51a4a6261fca30df4b8b9c576a5)
(packet 7 8 11 0x14b07fccd0b4eb0c50ca52c616fb0a38984a696b385899c2c42b1c658af89ca6324ec5982db0d9e186cf9cc2c4f8859d587230a3678cf3787531c5d4a329136518f69d61c6542f7030ca322b3d3a14643b0c5d946cf3a8659d45186f4392728ceac319608765b0dee51b3e6e14e25616750bb9e828e8e85cb4ea94b0c9989f28cca18c6588ac465913222b15db3df709))))))
(br 130
(br 97
(br 129
(packet 7 7 12 0x14f250df2709f112a365c8c538b229c5dcc5321162d9768d0b70b3239c85ae4f35aba757249c5d8ee42491b3cbb36887a2c51a1e590cb938d66d4e99c5b8bb275472d4489592b8882cae646a706d95aed5b3d071928bb26c1acdaa310f9acc44acbb50c951a4c4135acce6aaa1256b788d26ce3254e85dc242a63fe96a78494a6d56ca40f76b08d21cda5ad2e4a14b259b84dd46cb9389f99d5952e46f7)
(br 149
(packet 7 8 10 0x5a9575da841969d5a8cb0759aa9432d169d3fae44dd422aea10bb50c951a0bb87a853a142c711a44577570a55d84267355889b55b290cb9a8ab93b35555425686584e84d1954a7f96d745a90f328c718e2eeaf6146cd573151622ed3a13a7f1360d29d65a22675a84fad496887cd5969d5c8538b104dac4fe4454e39849b55b3d)
(packet 8 9 11 0x12743c3f91193b3c4e8630c65b5a90f5989ac542bb15979719397488a4e7751bdc4bd3150897d765a494426aaad2265215a28cbb5bcb42da7e28cad5dc467b1321e27f257b8cf29a5667ef7bd880cb56314228672f70a39684bd467529a26b2f51a84f727ad89cd843dd1b012bb2505193552d3e0222a4bd4f80a8c4db1eb6136529424c436a628d44a8d9f2da588f09499d1213cd26b11e1a51a13d360da6744b3c27498a52ffa79fc2d6962029e995ad87f0d28d679944f4d24f54f9ac55472713d4d69e24b77a5c3d9723)))
(br 103
(packet 7 8 11 0x9d22eb922e0975ca94aba8686630a39388faeca39288acbd1f09eae62b275a83dc45aed43439589b11eb50975cc9e46cb17684845a7c176a192d5c27b1f849295da74b61429caec5394a8b3682554f5909553a4b2914211439c9d3b09050cd29d5393d2c29ec7c8d84a254647c5b8ee2364e28e8f95a2c4c68648d1f27223f6b988899e9a4919598fa352e1125542405b5cd66468d47b2d6b03)
(br 91
(packet 8 9 11 0x12d0b14ec7c2c69627a47d3a7b53c3c2971f8782754e2bc89419ec56cb5c7cf70f10929d4206b58d1d5e1626713db5d5c112458489d539ee3f4b5182ac3496a721dcabd1e4a8d09950899132890daa146d3451884a24f6164425128d3b88d14e849ed429d5dc4c4b576494b596b3da4a2c298d2e46a728228e5a109afd0d3b92aee7a24b232124489b14f65929629d1768d1162c68e13d4dac49e82a9092dcf6967b538a7424424f69d5da56522549d27aa7087538eea309299e1e113091314ea9d4609d5389d42512a3b59eca59622c6c62829ed7eae9b012c7bafd750fa19314f49884aa367a9925325098a54b741abaee3f03)
(packet 8 10 14 0x8fd2ca5a7494894a6d4f031152762623e7b0de949418f97606bb1472341fc5da066db08b31039da469b33cf429779ae84cde67b29099598991371f14b948638ff4b4cb2e47012865a8203234da2408d32113039ea54da0af91a642ce3e2ce470124680840e46cb5aa251b6d2a9170a34391786a24089d1e4a8bd8465a2e599c851a641ee4a495972380a74d215d10356de64a80ca54a1572ee2632cbba1cbc26c824687f904a1a063fc61ae8a53a51c5dcbe7a9508b98e2213e5b444224f6a32ee262ec519ff43658ff81ab612b1))))
(br 103
(br 134
(packet 8 7 12 0x28e3699cbc28e3699ac499899aed633b15b2ee6628e373514924aa4aa4d25854952865a1ca30a922b4934925085a4c54fab10538cb519038c9f562b501a537493f8c381a5e51a969a127adb0c8da06a324a27b4916193c056a28cb11493ea3e66cb9ac8c106fbb288340d0e48cfe113031397dcded240eae053e7b1b979f54607d518a3465072f2323ed06236f73f8a908dcde326551d943f88b818f76190308b97c6d466105191b4d9e69215508a7d3c9b632b1529270baac432d634d93c8c186b129e7efb058e7b23658892944094a17d627d51c6c5189d9f5624ec1f56244cd5ee4eca7a761467d58c6c2c4fb239ec0d6b11)
(packet 8 9 13 0x1030cb4ca330108f6582cb2d46ff1fe8b82c67efb3fc22df648e06a58ca134d0a108c9f5622471bb0c0d462da8bd2c84a072b6184e4fb0308f589394251951bfd973512a27b190b12869aa5424da14629451ac587190b17d851ac607093ec447f8a18488b5c8854090926a28e46cb123a49358c9f44da556250c95b0c32d0e4a87d2556333071658a18492a40a8e5220cc328611752d774314f4fd37237d8b90ab8cd527d05daa69280ac449622f7619fca488b136bba58b11493f91b2927f4dc8c59543297dccc8d892c449a1493dc94a934f3ec94535530134a8d4a284a4a7b1104acf6220b1a4c8c48e7b1141bec116b9528f75093d045a95727d88b0c3fd722324aa3c274a49f4b2a35886912b3d14625f1b4592a7d88b2d6b15))
(br 127
(br 138
(packet 8 8 13 0x26d128d0d20e64dccca350a748988d445464cc8cd3446472524d240a8c4ce2632c50ccc8151ca53a32c5d8a33a8849d597294455ac31254688dcd6324cd29197012034919613584996da214fb194e9371660eb09166c73da144f8595192331c3ea8d0e0c711ba19fd669594b2d5ab112a46431cff2d898a5ccd361949b16a25e0b93fcb4a1a588e668b113458a711713a6b1d8612f131291434d899fc2354f5c92f4d9172e63e22c6350ccd762369bbec569524dd1b889342a5494d852d37498088f933a4c8c91d3c53693013e8269ac9694c4e87d54a6a655c9a546a5)
(packet 7 7 12 0x14a44d3a14a9b2763e196c38090311ec303bb2e0232c8f996873ea8c8da3e25f0921297cd6669b58818d1b114cc48e26176651f68d13748e0632e127551ca444491c0e5240c99a14f228c239e48191350ca576a50f6658fb32d4607f46c45762be89ce488d763e156664fc1e673030a7818c75983dc0d3626c469ed464d07f13391c0d3648cfb519dc4d891c6cfe6388d0cab7a0546cb94ac55b25))
(br 97
(br 136
(packet 8 8 13 0x11322eb1141185324fc494f727a6bdc4dd234d887ac6563dd420fea329e7bd3573151622c4f7428b12e54a294464cb3d07940897909a3a8d1a87aec4d8549fd1a2367a11b3d43848d36810ee3fa3652f70a53c83ca9427b0fa48a3ae9f63243c3694940d361221236a044dd4a7994ac64a043965eea343c5089e9fe6e0ff3d0b1a687f43d661f2b0b1c953613daccfc7bd8e1f23051cf4948b6d366ef7929592b31727f2987bee2aad0fa22e89264a5127519f61a2327d01ad467d81c367a26f034bc65c9c1f64613284d0d96424990cb4d7dc95ee0fe50d241955b092460fa691ee27e7a8d3fae410f237b843e566308191a56879ea262ab5)
(packet 7 9 11 0x4ac50eb34ba6c3c94a8c949131f6b1097946a509b5aac6674102da9e6685868794d42d92b0b74b87ac42361e2535da58ad15a8d51a862b49025ea5a0aee1a11f4b29697ccc4588d569350fea58682948b4d7da8e2b2d))
(packet 6 9 8 0x2e546fb0a37da6c4267a2129558892891a267afb8aad42654628d6a46c112695acf54e3ec48e8f031324489bc654aa3588a32065b295770d))))))))
(br 120
(br 92
(br 130
(br 101
(br 90
(packet 7 7 9 0xaf12e578af7e8a331c7c2c72331c049dbdc9386b13a7f919231ac0eb09518693fc2b4b3234e9fe2a16651c9c226222bb150ff27b5d0deec308b18e5e2ee3e51c88c564e03f91f614ec9e4627a970894bc7c4b89ece53b238191d08f3a8744384696d1e1867107181bfd169d2ac91822cb68d81a5e56cf)
(br 78
(packet 8 8 10 0x12316645451c8cf29f142878b32d9ec1dcf615417d47230f64faccca990a39792b4991f455ff0924648c4cc7e0611da19ed0923ab5a76932131f87adc7f84bd0e2a9182071d959fc1ef2b49c843dd27a18fd1ff2181d3d1624e27e3f0326a4741666e93959fe12cf02fa42f7978679652114633cfe1fc8aab66e93939213de1e166f71352db3e061167f23a87cf424e1f159590f0ce17cd6a3206879271ff0124e87c54b20ea794f9fe46c3)
(packet 8 8 13 0xcf30c3dd562cd8e2822be22b14f47c89712357ac4cfa79dcfa1424bb3d1603e67a898f89795aacb7088caeda4e63a454878ff88aee7ab18481fe460ff23a3abc18d5e15eb1328ab09aaf44c7c578a355bdc1eccabb4ca5423e8924c9dbdc43d129955881a7c8b6792b0879e4249bd264cac57623e9f0b6248795887344839bde9eab16e8b11f7c88faacb78789f3fa655e256931261e6727d07f7b8a6d1d5e9963a340f984a15475181e51341425761465b85babca1cb5f34112e097abd4c5da4c5d897a4d47437cc263e033be5769313b4baac7cb0dee24cc3067499210633cd05095183c87931a12a35596e21c8b1f218c753c9fc2ca4d87431462c4f213e7f61c8e2aad)))
(br 129
(packet 7 8 11 0x23e5d89ec9ca3c853f49ac48fa7627f1f24251a9cf633d16b7246246c309da5d2648d86ad7b8bb0b350a8ccf13b14e7b58ade8e144b110f5da462ed628d16a58923246b10ea8c0930b6a73dc76d64b523a5ade7b3913f242b30a33ec8d620b5b0e573f13b58c8e7a2ec5db0dee22c29656bb116618c347ad59f1108792759976c39e949257310296b34e9ed4eb78f91d1172729650cbb5ac7d9efd)
(br 137
(br 138
(packet 7 8 12 0x12d5344b409d239ecb64ba4ccb2709d09d49c25f2283614f6bb570b10b12daac588425625b55a3d2a0bad06ca9321248cab53c7df228222d872da4858a542ed264f63ef997ab430c8b87845a255e27b4321e55d5c1ed4e27a7b8f92da6d2d46b72929792f5245b94b59097559a45b956938ab95a5ef95384595eab5a89d1766393e4beca9325698a8455c692af6b0a527e9345847a2d775f95d2586fd)
(br 143
(packet 7 8 11 0x9383d96cb79fc4445d3a13f9da97492ba2d52b61448b79ebf416f09ab823be64e55d412828915798957a099451c4bcbeae51e4e7bad87fa46b125a9eadc96853adc5aa92ff98bf696a3096bf5121f2fd4e89d4bc9ea7f1158aec25c9f95f1115e25d4efd2d8fd27e7e89fced5a5b5d849bf51110949a647c8f62d85b3bab48b9235793115749ed73d848264ef4396a2546ab)
(packet 8 10 12 0x31cab25e1233da767221b3910d88d364ea327ea584a89386ce4abcac212939f8df2f588fd079468578f28d44ce45367e55dfb2b1fb3155aec13aa35b8918f70f0ad3da124ea8d861110a66944a2c3fe7e4ac7945a5d5609361c3c42556971123dabc49e1248c6b1094f90916cee7b4ea8d6209fa4e232b016d27099fcbc9fa1216b390ee2bdfb2b2289f92d9da5c0628d28e8e212a34aa244b682849ecb6ab0ad9794d4c61e2b449a75162b425e998895a8b448ad7cb0d773d)))
(br 145
(packet 8 8 12 0x7b1463d8c79dc442934d3d8852722153253d2d46b70775190d8884fcbc88888a9512294ee292969dd0aa37b880cb4a1a02080a8e5f75a7c9cf64e49cd0c568f70a31466bb1cf6723de5f4905b96d3e07f32a744496c775187f63cb69644488c540739fa9e22c795b0c23f3f8784f89f9ea3dee29cf723e47d4f432ca29cb18794f27e4ee9f2123c452e11b0111f46c5c8f88d11e3dd1ab1c2835cf423d1a895ac455e061d8e7b1107b2191731d0c2db4ba1c7c3d94725a6b9cc0461a3eb114756e7a9cbdd46ab)
(br 149
(br 97
(packet 7 7 11 0x8b3ead48e8a707cab57645a4e1e116157266ef4d87aee233d2925289f10f28a2c4bcde198378a2732caed261fc7ca9c638a711a9d9a86f274b552d2431d4e23cb52345a91a6f06745a9576a1067ab98e22cc718e0667331ebf5737957163afd24526864c450d1749af9ce1e937e85367e8b0fe23526c70cf4583cd5d175daac24d8e0e75711623c399ee7f595dc3e2315)
(packet 8 7 10 0x47d560ab5ac452f631fa12d55bf63e2ae23570f91f24b51299a98af534f67313b3d86f3189d8c717588b56788b12e6311a7305b46a3ca39ec54e1e8a87c98c7caee7b8f8afa3bf49d93f88a2a0fc3d8c48b9ce3e5e68ead55d0c4e81f52e574df215283e96c47aac55b3c1f4f655a344585d1d4894ca962258c9890f8bbe4b188b11e43c44c7cbe954caadfa4fc37c84124de51d2f90be49ea1e4ee7227e67a0887a762e12a22692492d25265ef943e12b10be3dcde1f8f7ab91551c9f8fe8647aad5a93))
(packet 0 3 0 0x0))))))
(br 124
(br 126
(packet 8 8 13 0xc387a3e33c67d3e76cb08aa348ba548a92d0ab19d122ae2b633191749a95761bc4e9112ec5593b4d90c545da1e1568510e9d8acf5872b165428b2a2d9e21c35d5e2a1268b29d4648457c96d2cca6b0439bd0a508439bd268b087233212d6afcf51610e854b6965b4e8b710f152a6cf65852d169510d2e92a9d14624c584cb354eb0c44a3222c8d121a7a5cc614cb09946f8b8254c667508878df173b847e5e9725e6f49a95773310d27e51e4f654288b13e16d262964316532a95869d9988ba74526762777598a244ccf4295325787b16d3aa302da255eab8f8951322925964333458b29948b9dc8ba4d3aa55d8a315e51a9c519865118646887a7435b0ca34d2962674b51849cfc99a569d2574761a1c14bafcad27458c39faae2b13)
(br 134
(packet 8 7 12 0x56ccc52e6e8984f69244eca9d99a1443cee16e7bccc1ef1d4566e1b428d628528e84c56674d56b2c4984ac248aa744eac4b611651d1c2ab672aaad4b8cf15a4aa75164b547337d91319e5b0634a8975287b519dcab88aa5e7e14a990a54c84ca955a97998992927115b3f7da4d76246771465b8bb0a39996c2ed26f758ab5972f24689816f1f55c8c26541499232dc8fd5d56295871317667bee7e25efb1f6cf3de5b11)
(br 138
(br 86
(packet 8 7 14 0x8b25a57bec1268b99c4c16eae45818cde9322e49a95772f22e246a75590921cbb22691aac48ca4d347b84b51a467561851c8d572d2d8424f67d8fb52a8c18e31ac422c468731e275634d378635345485f5193a266a31126fa69d4b6c311f5880c4a6b15391f51aad0a2945d83f96586750fb3285dd1cc65b83e851a74ca511520761545b199653a7561d340226666f58aee931717625afb51aad274322e4991758884a54b1c5d562ad8645c4794e3dd46ab918931639b849db65aa31634fe461619fa1e575912b84a7eb1186a084995eb1d566e5342c69b559fc85f711137619262127f4f88b0433fa7d522c51a30cf722c519d431a35954384cdf6a315249adc7b8890ff9ba667551b0c0fe635d83de6e99b0d2f51ac69a23e91a8d56cb)
(packet 7 8 11 0x2ec96913499944288551adc61917585461468955855a5c24e424bc3c45b1cbb2c64dd162265aa37d8c3242ab0afc8556970ea48556bb95c444f427eae49d362657c4f50a0b6439ecb0bed465243ee672d45d0c3589e9951628c7b2928b89851cb42276151927337dd356e9d))
(packet 8 9 14 0x2665d9b45d8c32ecdb3d024a64dab12668991332d865847fb2c4f913116a355c44da09399c4d3a2c444d465dcf42ec53a8d271f11e242bb4582eaed275d4b4618a34cc8493342546c349aa45d855aed1e2ed166daa9d465a261bc28f33519ee14e4f3dcde756191347c22bdc968931d67aa3559271ef3312b7bc644e8c318eeb3d0ab4b9574cd475558a147d87f86549aed32549552a65a485131327dc4422cb15dd54da1eeab2c50a4f45bd0d3a950f64591f2ad464b42eeae96ccc2ad4645c4feab135dc7d5a22c4b666fb15d4988b9dcda3ec975187b13a1ed2e26653379a43da841ed2e0c65d37a4d32bb97808e7b3687dcb51abb13b4c9559fc7c1866b146ab9193f89bde22a5))))
(br 127
(br 126
(br 136
(packet 7 7 10 0x1135ad348991355a942ed4a1576312e4d5571badc7c81855c6c9dc0e42cf1212ac61cac4ae7f0314607945a5d571b53895a362d69aab5d93b277031034b855865a1d6b6534c6d9f3d05766b3d4be3715)
(packet 8 8 12 0x28cc32426f0cf30e42187212e33b9ea142857617659ced9eb50586272146576156cf232596421172196899c8433c4d26bb4493b44c37a4c2ce36cf2262bf13988c329e43334e8b9cbd1b090a4ec21127da4cce2aa514b8b829c69aecf422c999467acf8d85258733196225571b8a91f5a430d0b2124261a749ba3e2571f8dcc430e4240cb323e2ecbbc7ebaab8dcf53247c8fc6d1508fc863646e2b6123646c51c5c6a46c51c5c46d13153ed254b3520640c4c52d81a3775518c30499bd4abb186266975da665e46c57e072b2569bae2257030499bd4abb348bb1865dcb498c0d3333908a122c2158640c96d34028a2ebf4db2d854b331394b6c21576198c7c2374db08a3d851f98c56271d))
(br 138
(br 82
(packet 8 9 14 0x30d232828708c9ae9625c935dd349992111333428a59ac449f6535173322f1f1122f83f3588955a1546b70a3559762832108b14645b0c51aae8749428bb1162829551d0d26ad2662b6822341f5467102a546ab3892f2325cd6fa4865b0c4c089b7d0ec2978aec64b7d8696a3a6cb4d24d48e9c42931334d35420c71314d89acc25e26ab141a489a98d6a4b8a911e8955a8d0b1b14622e6e28c53d47754be3711)
(packet 8 9 12 0x32e36ab196267091578daad46750ab42822d9e9565a3428c9ba7f217d84389f94c34a54448eaa355cf637110876591310b3d2424869a53531289d4216365344846596d162af2151a156e698e8cb1964d5178dacd629d0a3b0845a8c4cd762ad469328830c938994d9eaa495486821763ec1cc6d46ab888935a425b4d8992b611164f499d25376188da5cbb55d047d853aae371146843a8c439ec51aac133a4d9495a1a4c3aa5e2ae3a10eaba0b2c4ddf610e4bceaa38dc4562ad))
(packet 8 8 13 0x2ec22c9e9d4c893132126bb2fa5d624b49991f96d8490855c6c51a2cda4853b3d0ab5d861927211b67f553a8a91533d0f240c45ccd86559d4518519d44baae42b14289d04acbf215daac639265583dc6c49cfc9d5dac52a2068b13265c0451a061328988aec46e0246d4e11b8992b25628e373da69139fc4576ab103659031322cd562cd0345c6c11739818771668b8db2e7a4ad0308b5590311129975331b2060feb31174f8db2e42cf5a889ccc21666a304ed7d161571f4cd4625b034cc5592d99d855b431763ed33519571773f1768fa5b334c8fb1f701121586ca484bd8a7ded776196cce9b2f2564dcaa92b40d17479092b12b90b3e5a2cf5d0ab5d92b67d567f111664fc98d3c91d6e4219f2d0de50aec2469d96a8e6628c5d8eea10ab428bd854d3ef34d978147774cd3e432d80c6d4b1d)))
(br 103
(br 142
(br 90
(br 101
(packet 7 7 11 0x2472724e45c0c9b9535c4a9a785f153c3cd6af1b2364257614c27466732366b2368d4b9172f0d20ff1b081d0c9e8b2363f90325e4f45aed33210e61cc399fc448de8b4c891a771b0fd8da2d1a9508b5091b2355627a25e57032cd760fba3c0d1ef7)
(packet 8 7 12 0x2773308b50b0c22d42bb123558bb5087514a8b818b31234b9dc59a845d86b0d68b4bc0d32286063a7c854b031322766b918918be6b26ef752acc7b8f716f80aae459daad0b1b0950eb1b8188ad3c8dbdd6622d86424909239ecfc4567b1b0758691b9ebdd562cc2252e46ce6ab2061666b8d82064f0ea254a21a8916695a073d9fa2c298978a78327b2b45851117430fe3f05a6944aed3248d030425326d6183aaecbb2f206f70ba9ba551f1111f23699cd5763ed861869d0d2274e28b06945a1440df62ce764ed0a46d3b40d174f069176339954a40c4f4ca264247c99bec9d91588c6c265762029945c0d2afd))
(br 78
(packet 8 8 12 0xf7121277337d8935dc34a194a09790a960640c27a2c8189dcd6668f5d891c0c3d8a7c8cb68559c6c0de22c4596d0b0d8d89546df62549f9579ec6c45a9606b729a0e68f618758488daae55666750be4cc97aaa14a616c9512f8dc242795b57c24eff579ecccee24e5566616eae758c89194d07f58d8666fb2560ff2b49bde2acb18630c295525566abb2e865ccc3ec8bb0c0c3ec22ccec2930f619526851962eccb99c543ec45a5d0a3ecaa974ca99206226da2ec4ce7681a2c266fbb0a4ccaa5908650aabee062664ce066545add2afd)
(packet 8 8 13 0x9cb2c5dd3c4b8bb99845aa642771358d8ab4c96e264f68917646cbb9a88dbec40cab0ca9334822d27030fba1aad2f214281f69332824e99b2d16658a9a43ec2dcca8b9888dc56b28d1592669f658fb55a5c4e6f20778daae4247d66bb4abf440c819337e9fdf63f51b277175987dbf58623c21c6d5646c24d2a6f1568f1218da6681adc3f4f27b8b340c07a7944d0e42854592112d31ccc7b93b29efd2771b0babf6034390c0c7b9fa3dcfd11999cbdf6930214a721919fa3dca794f91c8636ab4b81951321166126fb1333ba5c999266f9093147e5e671ee4ae42194195162666f44c85fa0ab44c84599ee6f8d824df68b1169797a6576a5)))
(br 136
(packet 8 10 11 0x6518625c4ba14fe286972ee42fb07d9ee9e1b55729e4cc84ee1333d1327dc84909ed57448599168918645aac61aec458bb979629752c34206c3b288dc548da073d34897a36fb27b034b8559dd1525a9c9619aa244b9164ccf52a1671b1f7032ec9b92f8dc554afd08b3a92b47895d24fa0c3187439fc848d865b0bdc46dee7da6897c6c8da145d845aa596759e830cee30d4b2f07baad3e48e5e7520646d6626b03618bb30e5e89095c18b32acc3428ab23c54b2cea48c9ac0c1ac95abc6d333d86861c9d3b08b90a5e1172f9fbec9389f1968b90c0c908bb9e8ab27a40e428bb291515659cf53e97c6dfab5)
(packet 8 8 11 0xa69ee2d53f0f75aa15563ed6e16799bec99ac597150b50a90a94e92e8d9eccd9632e5e0fe2c4b69d14d42ad45a94f4baac4b93325e4552f22b3d46ad66a26e7f58b2e370d04d41669d58d3542162fb25e58d350b1b8a87d9772f0bb978990b5559deb31b868598fb619fc9789d456922765a8b045cbd3b90a5abb0654e96a4b43ed1652d772f2369984e9965a4be772152d342ce3630c27a1516187214e849b0d760fb5dcbc32b0d323ec7daec8f8fb23d769546cd5fb17)))
(br 97
(br 142
(br 82
(packet 8 7 12 0x4cc8b10f42a8c519160a38acb50f56d0c4fd762ec7ba2c3dd8e3dd461f6a34ea4eca406ae0f6bd81b5354cd7e67010a37bbee5b2f103908aca426196845a4d3a018cdf2d5d9849a89942854c6451a1e19c9aa8d166549a766618cab0a20ca51b2a4ca18a85da8496ccc99c0e02fd1f644d563ec89aad124fd6211ac721408d28d3422cda99638992ac28d574d42d941adf65591345923246432461f737a6b1c8e8906351976b17b9370f77dc8c48e432b10f7d88b95aae2b11)
(br 90
(packet 7 8 11 0x849d4f709d3dcbe116f711622cdabb4ca8426576484b37ec0c212a33a88a8b34cc242664e37a2e0213d289ac1172f4781b47e7f0ba8ca3d467507f22c97a3e66994e84568ea340c1473fcdd4681a676b7bb2c9e86b06d1fa651203fd86b2992262ae473d15622d0d1466711651dbd32897b87bcf62b11)
(packet 8 8 12 0x1151768092b8a815f45996c31589a34264da176992c67e25a6d12f1e57640cdb3f20628e4614e89548f74350336d94ea1ec0f2a39e889247657b9d4224ea478790be444ee5b0f21dc632d8793dd341e4eb2351ac50a23c49aec3689398d964243cc850a49a8c0b6bbae89345c2889342d35528d1163ed52039b0aa42a4a390d5d0a28c51aa5261521469a1b5560bf4748cb6a3659d62aad0f745d0a45c9797312b4b4de3fac83f5969328d362a093568b745c5bb2c6b150f665a1562266cb0d62f839acca6850b13682f94735215fa654c9090f685017cb2a38aa4c878b145e2a11396ccc0ca8b99a8cabc3e9ab715222a5f1ec44c89a8e2b57499551466550933232f70ad145520a7612b4db1596cbc919274cc1ee4e99d361a4cc3f85151a4c3dd524cc7bd86bb4d8ab2cea9d)))
(packet 8 9 12 0x51cd5fb151359c858ce45f6b72f99843e66a57e9330fbb08b1a134124d5b43143a59334d55952bf62b490a37e84ebf66628d2f8acb440c4bd171314a3ec5b63ac4589135acf427e89cf4a49224be82895a92712da0a8d2f52bde1a21cb328c52aedfa28e55c9d0f0528bba1c852d8b8f70a556c866efb14656447aae7e21cab09aa37b8fb0c71eea37dd3422546ab528f7028e9a6d55c3d5b23156116ab938b11f696842942b52b67e87638ad48458a42ab5d82af8754d3424d4a55c842aac7a681b479a6aed5ab1022cfe8d568459fd6a8787cae2b11))
(packet 6 9 9 0x10346d0afd14624ca386ac45794a089a2532af14653c6e1a1468945c8da9dfb1f21e156a7918ab22e2ad4efd8d90f24649abc2250a26e53e466b52a8df715))))))
(br 103
(br 136
(br 134
(packet 8 9 11 0x12712758d8cb325e4bdee30c61cbe7efb0ab1595888f55a5e7f2324e32e422431d0a741c9d1620a8911e6191d5dac67e2ba8b153230c391a3b3f9e96b1762ed1d47cfc5d8fb20d1f3b7bc0c23a89548894c8b12ac294fe1333d4facc4a89791d9aa2444a541aa3ab8518b1162a33ec642c5565989e891d6e5e694754689538a3264818f72ab2f6593529aaaab337519d4819211ef1d599354bd468907d29b59479352aa5cd19accdd46b114d8e8519f63227c690d28e84bb2ca33aaa49907f47946b1accf4cb1b)
(br 158
(packet 8 8 12 0x1570b17dcfc4bc59c7eb31b1032bf2b848c329b032ba0bb03b1a12772469d8a322a5d1232ea46c640cafcae13495491b47c27cba2ad524fc81a36fd4085dc0d1b58a3c819371373ac7c97a0636a38c9f4a4884d24fa105092563de47494882092b12b36906b23f4519fa7da49a5094092b2424fcdb6111f5d9ee4d4cbd42e8fd4091d588589042691b28cba585fb5934943163591eb61055c77368763a256bb3ddeb794c87d0912e8a32ce3a3f6b36154a549596381af21a44bd762ecce1f4b7176679fac6724ae124fc65a46f70bb9ca12557a842c0cf7207392564ee07570b34a95b55c5487536d951e139a7bfc4ad5d771b20640c61dff1b9c88dd96133f8e8fb46c81a362072147c08531d8e931b34d942f2a38dcbdfa89)
(packet 8 11 14 0x1a48906550c5423d524fd034c8b1348b12322ccbb22d32a108f0a347c555228cbb2424d4c9c54b251ee8a8486731f44895c844fcbb8fce532f5051a243a5262a17648d2b8aaa481c664a28d19112a5082ce512692922ee7eb17a9f42c69246e12424ca40d231865dab32b82a32116a926a4ac4790d527109990a84165b0cfe07090b10996192b8a9c44ca0a30cbb58a854a0fb9fc0e126d2068489f8291513e8aaa5ee1eea4aa43edef1913f81c25627d929274ec2c4ce9f93b2adef23061a260a49c23d773f58cadeb4d1274edea4fc9bc6c52636a31f653d1f8dcbe32fd2364aef21d60646cb184833ac5650ee95de4206a3246f73a962a94264a1764fd626913b4fc2ee76f73082ed43212469558a645886d24f79a693b48e72897a957153271468b2464ad034bd633f13f818fb91bde331d)))
(br 130
(br 101
(packet 8 8 11 0x4bc8c49e46671028b13a208fd1eb2f23e48e968d4084951a5753af508f4e91fa59f56221a1f65e13b2346a0492a1a2763ab19c964b28970a3359f4959e8254f5b2c853a1237a9f45d8fa9d0bb4a851cfb254ece5621ff3929b49121c4a724945d17645915b1d36932b509a4262817a8f59ea3e40c0fb254eac461a3a13b490ea86570906327a4e49e3a2db498f8469029d1359ec2458949262714e8b0cf6131f8185093c9c91e9711e9399c16d1e9d91811a589f4b62ec919318ea3c67031032589d0de3345b0cb59765308b2148ea3d425598e5689)
(packet 7 10 10 0x7ba8c59847d8c46a726b0d29d14a23cb63d53a8951d2c5896e10693bd4f751aacb19760b2b161cac4ae4623b3d9c8afa96176f5b5cfc30e972b84853a2d3d176479dc22e620d28b4291e897e8a5a4f0911622e7b39176458bb4248b9ca25464242d90616cb9a0e3a27e838faec29e128ea2d6f03))
(br 142
(br 76
(br 74
(packet 7 8 10 0x28cabaec558ff4ac3f907035dcfc9d923808bb1768f28e062eca3978a328f0327a0974781aa596f7012cfebb8186b598559fa89518b32ac59c0c9288f9ea1a2ae23e873d7fb2ce71b0a93289fa66f57f8593ec6f07fd3e36236c2a912b2593913b57ef3612bd0e0640c330b78195cff808a34bc3b91b2574381cd440dfa6f10327adc55bfd128b)
(br 80
(packet 6 8 10 0xc322c2668b1de6a8327e1fe81a25162cc7d8bb7aa0c194393d6028b2ec845d8596588da241b861994ae4bca7c6c670145bdc3f877618fb32cbb41ac440d161fd1b0728baa812cda671fc81a0d76a3)
(br 68
(packet 7 8 12 0x86cec5986f5dbd4cb09dd0d0630f4345c0c3ed0632e462ec8b618bb12b93a2c80cfc659671b09dc6e03039090d212671038ddbc9f859c6c8dc0e13019e9ac619761773b04b9ad7629e3345c0e3651c40c8fa393b40e6b0165bdc7ba062ae7e156f532c259dd1e4346586b81c8576b11fe49e4627aa18becb8191b7e881a2d4a286339ee17ccb8d9b576a3)
(packet 8 10 13 0x3ec8dacccb08b23d971923646e7a4fccb909dc61a061cc658e51f0d08b818c3116b39f8f72ac8184ce5e5d45b0c49d165893304ba3c0deecb47bd423ca31162cb099793523deecb8c90d22c832664ceae1ac9993c99a3757b084be668b0a34ec349da3701aab2ca607365a5c32d3a8b1162749f2111646d5623d1b8188f65bdcee065bde076508b24665bdeba4bcfd116cb90c0428697a0c116c34193e4232c45997037b8bb294cb51a75ea7105197d6646c37c0c95a0693880881c06425d1aca3aa9191d44f4deb35db2d1607b9b576f506b5d91b11b11bdd170317630d0335835b0d162370126b092066b39b2d1e05ba2e073b0f59994328c5ba2e06bb16f998f716f2181bec2af358c827c0e1a08f81bd6861ea592768b80b2d0665))))
(br 88
(packet 8 9 13 0x8698d1297103232f72d8fb6195626b19424952663fe06a95d85b1424eaee368f1330de16cef030ce2075727e4fe42632066d5087acfd2a835dadc3dd5620c4e63f0913a2767a7ac0d761528f0a5549f4295524050d31a24ab9390b73d3ec0c1fd761d4b221265224c6a18da8c8d94218d2a0f79793b368f74a8674253abb41816e6a63558890b27ba0c7a899aec59419331ff614499c5085d8b333418a19b92723663919fd4605d2da7444884a8c0caa1226ca5b9a832a8e1a632022069d206f78c91913b0d9c9642ca5420699c2451977abc6e7a3dca39b8652128921a436fe7da6aa51ecb)
(br 68
(packet 8 8 11 0x10aa50b2254a39ca345750da68a35c67a16165c666a1969712f3d054d3596f713d2ee06272bb7a8f51eb3911f3d2029ecd596a34694d10a8ccd54a3915765a1a11f0d988a31156104f28d52859e9030ff4abf44e67a0c6ff4a9357bb2c918ff27a4f6c31b8182a67a39236ff65a8d1a10b1b1ee4283d5765988581c85fa1578d9168551cc54a510a5819664ed5620640d2f98a549d88b1c60640deb217e848c7d4b9ac13b03a3bdc51dfa23645bfe7295658bb0cb99a068b08b529ac40e6231899a2d0342881cc5fa19c41aec4f6860c6ff206a720a2e72955b88fa1265ccc529ef232dea183ebdc8b2fc0c17b97da440d6eb2d86629ec6d4669)
(packet 8 10 11 0xfb3dcaa897b2d55ac8831762b28f65bdc426661279185999a3d96a38c9d42424552abb41875658928849fcca2133332e3275519a446447996021c4ee15c28e024b14412f8da8e027d42815632d169598c543288d9034fa8c4de4a28cb2853e8b30a3218ee28c8b2eadd2b3d3488f051cf4fe11b42cf473010f78090311b81a8c3dcdecb9e9f4658378e6cb404518b3818571cc479bd973d208ee95468ab17661a42fd11a45adc25c8b3e85d08493cba8b9788b2edeecb07d4690345848c8b659c49192322d967d298658cb979f40cd968b32a8ceaa9))))
(br 154
(packet 8 8 13 0xf70cb3de330127a8d88f061a3ca3b6d7c51d3e33032028d851c6c8db2e3315047cfd323ee5e1628c88f4ca759609ea3d32cb1538c8a3214978cb51a0428d0ab1a49f46593d2c51e456324f533598dc344f63648ca6d2c2c6ae28c58b2e971b8c861db4b3a341dd2a47922106bb23c3ea8cb2b10bb2af035884e9872110e478bb48ac5961538dac547191534088da05461562acee8f2662ae36a3256147538db2d630917624640ce2a30ee9546933142a36185306741a4440d01329430958a664a08d9ec6d39242313312d3538da65faff03bd8d62406969385da3f254c8fb1495dccdfa4ec2ed63498d86191b58a248491bb9a8499c7d4717)
(br 166
(packet 8 9 11 0x46c7b94f2ba59e964f67f1992c0c30d424fc65c6d6216251bd5ef1516e2ce362071b51865c6d611034e93b8dd6459859c6e061471b65aa53230ccb13365c0c1fe9216efb266cb81dfc4951e619573f2c60fa81a8c28cfacb16c6d630d1194592545481c654624aa90a39293b7ec66423d42cc8db2e7b5326648e3249636a31562072561c8532ff0fd3ed163ec8aa0d761f7253f64221a8926626763a493344bd5460fd90cec4cd46f54c8a4c2447a37251335b8225471b42820d6ebb9dc3484bd56317)
(packet 8 11 12 0x12f0a13d6c3151f62cca38dc345092f7a9271471b868a5a67191eaa305dcccbacee32187337ac85fb1713b8ca2a1571b1970327a7a9199d8466768365854a333b47aec99899a0c40d0941b2d1ba9a8e4a48497c64232a10cbb0bd6931519614a11a597ad2d465b455947157b84eb2c4ec660604acf69ecb14aa38dc964611bb6d8497bd47d8a38dc344bd214f60240497bd45b8a55188da345b53d4797597618a89fcbc4c94628cba8fa9ea3d971b86c8eb2b1))))))
(br 97
(br 123
(packet 8 9 13 0x1573f89acc26cce26d53230810faa95293329a55aa646a3123226a78bbab99d424fc4d92380ccdea3ecaf95f91a8e069903793fb5a6c7ad6ebe0f58aa6e46262a3e0df72f08aa3493a5e49c3bcbeb66308132893d1e2b6b518a0d360699b2c242899a92713d97c56d62649ba8c9288993b2e061462669614248a6456d25372f12240c40ed33f2ac818672864f7ad2d332591c14a092f7a892c9d6622451916a9112525430521216d12878a925056a2b6b92cfc4863a2c6a59284f6c72527a2c2a6c264b6b8acdc908b19fcbdf6166cb092a1df73f0cba9cde0649c2a442a667b1d28ea18ab598fb51e7f2589845546f524204c99ec73f9288926e28429ab67e878abec58c43a8e6e414a4c865e49410d0f7b02362b6362d0e670f54394982cbe7e9b0ad9293f9e9255268210e49cef4151aae4711)
(br 138
(br 136
(packet 7 8 10 0x28cfab129a4ad76a113f58826d3f3eac5ea25643d366713695aed434909b246a33e92b5d88782eab5772b458ad0ad9087aab4459f50e7f0fab19faa43f8b17d85dcf4a1082cdd1620576ad95c241851a27f23116a6cadea3ed2b29a56c84a689598c8d56c16924ac4091a4ad176308b21e45d8e564fe47491f695c267a89)
(packet 8 9 13 0x414989fe8ccfc4955a1fc3f96ea344c2444a6a53642225622b448c6b5ba260b490fd9a844a969a2b487d353504d9134d5280da9b99d352558d262e1d45196289075a19019795558c263a0fd6392f25f2351d6c98a56bb82a8450422d474d998fd1fca6a5e890677e8a1d665e1ac9d2b22b2a97eccd46a516e1ac9d2973351ac62e13aa35a425e51c5e661fb4d9faa63af509d424ab588a327449c9ea5f333aaa415a44cf52f93854cf52f998a11434d58c263a12f91a842764613a7f8787f93a260acb))
(br 128
(packet 7 8 10 0xa57da6725133978a97e8295fb355083f532a51fb417ac5c938c71632732df63d4448cb84d6c26d468bcc6661871329d98cce071d21f050c797863c951e43d6e65823d971d1970f0f55190565a7b4b1394954206b51d2dea0d70565d8cce2dc1d4b240a8c358591acfe1331d999392ae1ef540c7fa4e4149a264133478ea0a5947b2d3b23)
(br 93
(packet 8 9 11 0x14b1313f89aaf250a589c0c90bd423e26b19eb1721213258a3e561333955d3f899217a84ae9a1124ca7663130b15bcfe071d25e49626265624bc90a2c7a96f3f5290927f1908f58bd49f88f8193925e90cfe270d44c443489b5488eab4484ff11095c14b22232b4dbd53227282c344ad32f598897881ab657050a91473981c743ec89a57739c895d8e12243130670ce8b4ccae9a44c82a448292f2b739b2bfc4ca1f2b9fc45133d09b22e4229410699a6c96264bc979634d142fd09d7ebd62e112a344c5495987cfd090484548fed33f7fd5c2dc4ca766213313226b715a2dd129d4269a44c2dd52136b723ebf259fc0c266422644c9b53a163259fbd63b33)
(packet 8 10 13 0x262266422664b03090c9607351eb1708b56828d351211256a2d322244bd131708135881a2ec2997a84d9d54220491a127521e2468797eb29965c74206b74461a13b4b1461651f031eb5b2221661e21e81c9447b2d3a0a4944992ba3c1f50f119f9fe46136cb11d2b99c21f1d84891cfc84a463ec36a6e7f0f889fc888414d723b191d1f6b723a7f25e4be4f5b84a8d12494558fb2ad3210c4c9637dc451ec716e4753f03fbee22a509d8ec8d1f0301ae071d91829b277dc7612a3a384253725097d6d46295eb17086945965289bcf44be7b4d84836852a6d1f25206b79fc7666b1)))))
(br 127
(br 93
(br 85
(packet 6 8 11 0x12b05f27b154ac6ca3a0c06944a5c1ea7daba3c8f84f4da7d07d1624d63a47682899edceae5f8da8c298537e846ca689106b79e88923b3906fa0c6e3e23eab9412af1d2fc6c4788f9ecfe2313)
(packet 8 9 13 0x7aa328dc840d31940881d34abaff3b8dc4c8c9061532199841cec23a6990a86266711227e639593b12599d5e420d289464abc962623e5312e63044a866683978299fc379014d90150a2c4e8675084863a9d7a92123b2f80a0cba99089998978da8c32cfe47899997154189da5c7ac547ac943d52e9922acb37ac41cc7505b9ea051e20489a648ecfd063ecf5133050999e8509a447a653a32e371d29a2a63a12b131064960a2a63b030998dbd67b3f3689b1334da2cb1a0222ca3058c94caa999a0d4a2224f444e7b411119ed3502330ce536c683121418a0c7e060ce39d2e36f52c647e06098934cf3d89c1422c4f53f89829a0490d8513998cebe32c0c76f8d9973d12133ccdf644d33267092265350399cfd071d4480e60763333d2d471b1068fc4c243698e898a24536c2a9b28a923a46e82678fcce2ab7))
(packet 7 8 10 0x222fb9fa6c7e9328b2c4809232188ac454e48d098faac21d1210f3d1331d80a3e26d2320a89818506af1f13542512c728e48c9189ea25318d97e3ea35588f98e1fc4e53b1f818929438ea3c5195b1fd1f3d8dc8c11e5550f4b51855a8c3f9468f8dc5562cb))
(br 130
(br 91
(packet 7 9 11 0x2248f9154e56247c27b4747ac69723202406769188ad0c143bca24cf238fc3c11323a38890c65264b238fc0c98884a248a86311e276764344c3e86143154fc15a812969f93f25f099ea24ee4fd1550d344488928d420b136964bca24ee9d898a1a7f1d044c76773109d46a421b5090da56a6417c7741890d3531a1a263b472822744cd1e622df6b9fc7e06bb)
(packet 8 11 12 0x4c8c6bb0ce10c8799d1e48484c5447c9e47cce6384f04f28a76072343b2c58a4604cac68f1348ca60f725d5b5323c1164d1cc1be7aa394d1222a8f9bd475694747d0c4a86f47d1144925044a4b3f2dc451e262891122248f939a3d5cee9d5186f11a424b71108d449dd5b135d9270815692715e17e4f4744c7c57815e8942c7c44bdea72b2862be0225c4ecc63e12740512837bcec0fac758835a64099808fb472fac40a590d6281a3a255e2649c869ac813caf92a67024d4ec8d96ab))
(packet 8 10 12 0x3f49180954d99ec73d87821d8d2f8dc548a88f20c33809a8933cf4c650ca489ca548931cf48723879150ce2bd1e2bc7a99cc64f4c1d262b238d8acc8c2be474781ac455458c36263d458c4e3e2264f06990a54f59e89fc4c89a065a67f211f72f2aeb192f8d89cbd41234186c4e7f1f113236f5908fb44c1a4c61626348c6e724744dbd67e06d23a8c8d8abc6e771d2368ec869b3d44925086a26428b05492f2d32144c36273f0899f89dbf44ed570d8dc7d4a43c9ebec97c6e2abb))))))
(br 94
(br 124
(br 126
(br 93
(br 80
(packet 8 11 13 0x55509256049ccd3a24e5331878424499ce6677276949551ff3199d3c5b9fe5562f2b96a545961e4553122a92c653b1312521e9928213a2088f89c668e43e766f4986f0a5b7c4c0df3b89a3d561224653a7b61bdc4e6528988f0b1d8657158b84799d8623298b1c59ca5324ac95cc495ca6122ac638bc47a522ae2e3dd4e6196cda4243d92b5baac8991337a3d2204d235572b1576318e4ec426872b9496cc21173780ccaa6f4986f1dd6e0dec326309161a3c94f71308d378199bc7749854c666f030eae4e431a98ccde934796144c935b8c321243084876a64d3dcad3b05)
(packet 8 8 12 0xad15a2530d7b8b70618693194a0d2b0f2c69989d89849cadef190c22529598c1486a627b931222ad04556538a7626838c87111e1ee8f38c4d56a915623a6f2953a7b92d0f755c662225705109414934904295713578ab20b2b7bc648493389c36820329c63255a947f84eade1e2270955a5489a722ac2df1353a74c225215330905565253b2b1564ec4e130598a248892f7f84bdff338683de56112f789d055627455ab4a99339dc348a84b6833b86bdc1368b8999156f0d418c31878355a561e58c275073315659452a24ac9126b4ec4c49d564bc499564195bde3226cab09b41cc41363213a5589d2a6ab95c2662890de1272b9492512bc1d246d55ab60a91))
(packet 8 9 15 0x1193d8929c44ad1924b4b379ed57131618c84da8666c30ce09d879574322a1c497558529c4ad156a1618a5232142693fc544bb3d9679a582ab1999a2a979785062a55a5c958a0c55570f89892dac84a768f14255b0c4963261886a5c2b88625e67190de0419295c398666f508cf4bcdc19e662830d9dc3d264942135349cad56cb7baa41098fa1cf7052a4dee47cf792ced9611f4b0a7448f71134b29aae262322ad259fc4c4fe832f79b1c4ec425eeab8988fcb429e33130a713a918fc15e6af))
(br 123
(br 101
(packet 8 9 12 0x10d42c92a3b05094d0cdf1509149a4a1e50b1b49291e914ccb45081bd1ea148a1f09286115379cc8cccd3b4390525a2d92588a344cd3643a861625a0b13ccbc39cde17052325cc86cb6770f1050a1c2e6f258481e53243d3b37aec928a3c966611c23a66167396844cbc11e6f0b8aa852605349a1c43482c952d49ced56c71361ce1e284399438aa5d9e12537ca58607356c541fcae19c660af4709ce7252028a83392f1fcaf37928858849ce8715172a54bcb425e16494ab93792cb6671910d9991522b3d85855cdf2d09bcf50d37d96770f498429bd0b08539843cae15e6f098590d12d21c96769330d56a9)
(br 136
(packet 7 8 11 0x929252d855c963313119978ab08f55d4f29ea19bc564a099a08c761a949ec9430d4a50e4a91086a7b41495273b0a3cdcbad4e7a51ca6cdc9bd0e4b0996c2c30c47aae4a27a859c8c30ab156a9adc04618c3558c32aea73d27e1d58f259685cacc31d42c32b25789290caf47aae2b23)
(packet 8 8 12 0x50b1c20ac79b92e9302976982a4616b3109828a514a14d269785aec0e30b5990b0e29d618a725576378bb2cc26d766f0a76389d59c8d1a049aec85a6e12c750933162265429b12b21705a1824cdf471431589aec4542962b19898071a5a44d6a991aad1f2522a31d56082ce4f2a70de46aac43e3a0f255b0e2a18f4912b82a1b0f84aed6216c1ccc336a6cab13261849b0e2a186379e612bb01274361d862a0de49aec858499dcce42d1e9b92aa5424a4858bb61a7b151660f6c761861d25772d2464996614982c25764cf032f2121095dcad238290b16963b0ca3c262a455059e844cb430e5a950c385c5429e9385c161b390bb3d85db1d86256bb379230debb246b320a86857c2e6e9346811f6585a6c4e60abb0c35db1d421bc4992b44cdebb55c9522ad)))
(br 132
(br 99
(packet 8 7 11 0x87ac48ea26f3036ac5e62c5962c47db2c7dc447dd85724cc99a5ef3869331432f12217644d85f7131567dac55b150478f34989397c2c42cf358aae6e19629b0b88ac61ef5097b2c99bcc619262ae9397c2d4219624e161d4375dcbe5a1470bb1766547a86c211ea129c47aed5b1310ba18f33fe660a1ae9e41eede6d56ac5f725147928bb1769915611f394bd76ad898c31539b9315044a55343cdd961294cd044c973abd265e9307dc94f624a9949d1e164e498c9c7dc942b542a4c54504bcd265e494b9a6e93a3c2de705)
(br 93
(br 135
(packet 7 9 10 0x1ea891eaa10ab9ea1a4f482d251eb112d498939e93d162b7a4d57430b1b594d4994d9489ea4e16cb044cc67a899ea044aae833d28613d9ccaea6f50f21e45ae673128899915230d4a92b44c4b6174382adc25a4aeea953d67a4f425a4b6eb539ea54a993d95bd55711)
(br 130
(packet 7 9 11 0x252ad15a4bd272515a52d9626244c2aa4d43390cb4956369479fc2176f9487b1bc9ea92ab27a4f6df295692b4f455d24a1a8e4a6564a626b79c847cf53124e266632997841a7a5d1bc19e3d9746f4788f254a1b7a74a991fb5aac52c3798642d6f4347859b4ca64a91)
(packet 8 8 13 0x2547a90a4a5155685bbd6723d622912164a8ad166196ff1ff254aa84fe0ab2b67a25c5baac9ebfd2b2b27a97963255370b488cb10da0cbc29a95988792de9581a9cd6e9d04da0ed2ff92a86672d24a1e55a079a4c545b8b74e8933cc954228f0b15f8a88ad853a256520791452b311498aa869ab722a2c69a454286a6955b894c5616cb2a656949869411270d4acbc51e264a856c3479165479956224c47c4c5b9849d0ff3987719d2632c3cadc3999e8f2ddbc4788f7f8835b8dd432599855cf4ad12798c3497911c28b786a544ae23150a9cb52a1368f0de3badd4223441a26a167c9522fb)))
(packet 8 9 11 0x3dc2c9310b7d90549823e169305b49aac498ab0b69347bed63252261eb0b87846a6e662673d44d391852610620d561e5270b156415272548adc54ca9aac958f51eb372561ea733cd4e7b0f858478e62ea7985d4df689c440f548a262a4342362a910ab8aa233d1119ea1a959689fa5693ac4172b19387b0579fa4d4b48c550b16e21b414985361b414a8534792ba4d63337d92514758cf42e45ae82186c33d9397d586571514792812f3d5c9572babc2e0af3)))
(br 99
(packet 8 9 13 0x44632b1079658c388bd482cb49682c6631d0b165c350a0c356a1dea176912470b09396a46cb82ce444d761238cac51a13a87246274de91056646718cac5f61769112244cda4108791a6c30e16f550896cbc2c586071224f6b155c8c4fe460a791cfd62fb8881428799c2c2c5137f92d85aec21e4621c8987dd0e46b129844a868796aac247417d882a465a2c42250e0a68796a45561592450e670874491336a3d42c356899c2cb3850a1d372324a48dfe1254cd2323ac90b48e0a1ff4311323041a1c53d2e933e88937cce5f2d6584ce02a0a5c85996a10a5aa423e969d8c9ac15e8993853aae4650444cfdf624d4b276331313a29f2f80857c9e822b491883012831948919030d85264150c1429e461f686a0c712e4f507152e67194e92307141ccd5e30c1fcf655c8c51ed6fb9fac5e715)
(br 138
(br 72
(packet 7 9 12 0x1e4496563ed620a2891867b23e7b1105327a2864b2b3c87da0d2a3ed2589adc7d8f54cc8cc4cde4b59621f4f266fb03cd5686c32aaa1827313aad06ea2824ce5f4f969bd5a5a4a593316215ab149cae9e55c67d962719266fb92ca48b88f6192543e26056d8e5f1922f0f9988d0dead7dc344bc4e97b9fc4e4a30c181569be5f3396963047d1e662268f9fc95f6ff)
(br 80
(packet 7 9 11 0x226553d458aac7da5aff25e55858bfc30e0a8f33905968dc9c9131cd6e44d2d7f8469ec82add5615a9cc1461c4d1f550ab0aad66c28f89aa4a68a1a3d117a893d9c37d2c5591347d5c7f047ab5f733b096911d96ccc9cc3c7a9cc4952615b3396bfc4ad6e1eca788aac2b6724cdfe08a4cc8361ac8738e93321ec3445ea8faa9e412a256665b0da254d27a944998559bc496b27b898dd6e9d)
(packet 8 8 11 0x5651b2f25f3315a15eb72927999bec5b8b7558ab52895156a53d416d1e434ab1690d7a944f34107fa0c46a76663fd97010fb7f9610d63ecda3eca0d5cacc3cf33d55c4415792c4c1e5265bccd0629492c4df61573d4347d84186ab4435138788f12547c4df610f89add5671a089287fbee666b80844bec5855a1ea1b6c2ab1f6ff449e52f88aa455c4e9572b928388f28f99895c940f28f0e29d92ccdea474c3828658cb37c5c3c88f88b0e1e474ff02152e550a19552e7929ab4267613c90f8887992a3c23c553cb2df6b1)))
(packet 8 9 13 0x2a6b70cb8cac45599632c55c44f2f51135b913226b74c894a4d116187a9170ab95ade0a912924767a12b3d55823666b786a155e41555266f506f5891d88cf4619ea16f058585510514e9598adc30deb119eaac186919eca48b82aaad2aca62613d299271716b9884c6ea8938ade670d3c89e9e45093386a54f512ba1a27054ece4329115282bf6f98a1452ab498ce40c342aad1311c2891216cb2675913a4c5110f64448b853c8cb07720d564eadcc216e889318f9e5322a6b74e430d571116e9b48cf52a15395898cee17391321234161d0e0b2d))))))
(br 132
(br 130
(packet 8 9 12 0x67c0c6181ed0f92c2d669909399f2558b2c8584942de607b48adcf39f91143c7986b858f34ea4566af12956894cae222ac93a764a06f3da6444485d0d438d11158942216a11962228958da4f28f3f85b8b7a1c2c446564c686ab2175387858c44a1ca411e55c451211f2567d4c1ed6e06fa9c944fcf6b747c0c253759c8cf19f6f9293910fa19ec20e96cf5bc2d22bb24a2ed0b33d6e4e52512541b3de610b39adc36a3c37892b3de62ed6e9d5089d0f75599ecb095d04bed245dcf62254cbb92a3d6227e891663f90b10b59d4d12811ee42d2e2161bd773128f3744a3c6589f48962216b310f85b2c3796ebb98a7532b526214785a3c79cfd422ac79cfc43e562076b2ae93a764a176c33ce7eb13d865a4d031970b2aea4bcd2ec7)
(br 135
(packet 8 8 13 0x3dc54d564c5864dd539ecac1767b9e8539773d5bc6ca691b111958a99ce373d1627e941236b165ccca9849aec61b2e676f4482d44caee7b1b59c5c2b50e52c5dd4c2ad352de971b59892acc970bb5992eb10b2c6d76a689ad0d7715a874b911125273113c977531352de962227910eb59ec6d661dc48c3282812362d6824dc4e66e2cc59d26374d0a9a69675388cf41565d65883888b2aa6b59c85ba0cb311e5bad696223531671b5da5447859cd63629a8daed96b10b4d366e26e97958b392bdca249430ed649461dad1e23e9b87798a256e25c4795b352dc29a8f989e5774b111548cb0cf115a93319645d1f315d88324d2e59ac49b88792bdedf0b)
(br 140
(packet 8 8 12 0xfd058aed9f33139b2a9a0b38ddac8da3c81add6a098de5024c68f4d3c8bb31c4de9a2ec48d2e6b1b0a6d2e6e12335c7c95620ba5ba9b1b15218649d34f24ccc311a9347b1e5e1564de0715266cf0cf9b96107367cde4a9908d8a892a467233e6a58463ac69aad0918a8a6c95022a73755935161b2d254d2445ad052ecb7bc2c9294224e57c568233c98aa69a2370108fa58aca863614b67d652eb514210b4ba846b80a6246c2fea1bda3c8d925469ae2ac7979250cf4d125959414885664b1599abc06725e6f4d5091b33e4ab50973d8ad15641d35422365254720d1f1592b1d62f3)
(br 155
(packet 8 8 12 0x79d2c091b4ca447aa616f7157296b70da49a3e16af236618c324a53652f7858a688325cf2b179b1c858ab4bc8190b4ba1c4a48f85bdd5222ac3156225862663dcda9312f3392f39b0d1f0b049c2e5e02ad05269758bcd8ea10cb998acaae3649c61bdc939872b12f8a8b155c6e2224a7f1cc25f4744a6c6392e25c679e50211273186f746e22cb10640c489031cd129b26adc8a9539281fcb14e6af15a095319e50cc38ad5e222371122250c546184d9cd6e30d428915619d860cec350a4ab1a6a3e164041326b8092f4f53a20442e9a8358a5c58885ce458d06da26456637112de7a2842ac4ba6c92b1a6a2412758c94fe1634d25ecb4bb3de6b5)
(packet 8 9 12 0x4ad3308f508992c67b4d102102cf0b198d364a166a6d4c2ced71b4c88aa44a6a842ec2ed131ba6cc56f0b162a1915a48b396150a5697c54534b746c6e7242d4d9e883142b74bc12fc0cfec34712f67d64509634d92bcc4796e4ac80848c54eb27798fd0bea45629ec445896e48c2d7628f2b24ef323e47eea32def0b63927143a9cac5d84ddf597331332059623f4d176ab4556f0b1338b84b967011562ad2eb19396112f3d12e1630d4dd9cb0a846598e55c9c53824df61a42c4bb2d8f2f8abcc858f724e8fd351242c95d8e7a16e9118e97c2c2c6cef38ac456b41)))))
(br 128
(br 126
(packet 8 7 13 0x4651b50bcc888c32cc59a463227536b511b7984ea36f36391730c13f8ad2d8e23b4914b44d6636f35a9ac4fc10fa9a256a97c6e2243c09ba2a6144d656b1b8ba1c3cc56636ab9b84cc6c09dacccc92c6d7717878a0c5447ebb112220ce2de3af3a09119c8f310c8d9844755611d55c6d765051d799c48e88d5d88ad049bc75e667aca249c8ce136f39b85991d11787accc3598da656a950c38e90f24f3b21e9bc6e22f7)
(br 138
(packet 7 8 12 0xab2471b2060b14eb0c7baae4601ac895adedeeab8884cdfebb246ab8da3c9e97681adc5a8c743919979417b919222c724661a74236bb8ba463fe32b55887faec7fb1c8d9fe9c8f748d1b88ad51248c8ccbc55a321febb468ff22e7fa471b5aac488bdd52cb1122671958919548a5cfc8c8b1b0a740d73f91c6d6a27e2373909d99892d1e4eb10a993cbe96b51419991b97c658ef3)
(br 156
(packet 7 9 12 0x25c7b79d2c9996a50cbc1572308a1564dd4e7b1b5a846e7609ba9c6e7ab54a82ef1ba9848d371bb2923a5ad44c64a5953246c5dd4e7a95858bb054e17255da741670b9289b1868f91ad60b0f2162a70b59e4612e4696a2469d2d71ba5c2d0e1e697176a11e62ed429d02256e4cd96164dc9bc7ca5891a7eb31b79ad52b03043d32cb0c34cc8c55a460a32cbad045d847aed2e991562ad96618c391aa622f7)
(packet 8 7 13 0x12eb111b08965a470b11230d8f1158c3c2369dc3c55c8e22f71317f8a5cc6167989ba642ee6248e4a4f498ac6375911b9196f0b17648d96106b348e4b0524642d8e48d5610e54d373d09755855a5e46b18dc461e2471d11b858f324a9158c641e719479375789e9ac98a470b4753a2cc8cc2e3699818cf1572326e828c311e9b91a651b24e4cd3b276999be3acb24e49e76466361195251210d528f91c45ee262ff2670b3cc5895226f0b5b92365863c7457c65e614f91cc54b0a5929133d13f58a7af38dc0c40e3a2ae468d93724f23888162ab93c44548ab4cc99ced131d65bded2b5))))
(br 136
(br 126
(packet 5 8 8 0x46c23eb58daa449e2a23667ad487aed32951872f1869d82ad439dc3c5acde36f7)
(br 138
(packet 8 8 12 0x24c11f233eaacab8b49e68e2867914347b0e1ebb0c32261ec7013c2d479225da489f05d559e621e4341a3ce20f2cb1372f879c9ca1c3c5590b61cdede1e4d68f256114f24dc1ed04798ab9ba4649b49c512b50f35389bcac7b9b5863dc61c3d7646c2ed1baca552f1399b8a2890c30acd54babb479e56aa1041986b55891b1270b0509ce16c37b855c5c47a6e4391730d632b26e2ac2d4e28f588494e7377bc2e1e14246d6a1fc9b21e736185ecd65326eb555bde46a9)
(packet 8 8 11 0x2d28dbdc237539e891c6c879270b11a2cc8f4baedee99061cf44c9314790e11e890c385b1d635d87825d32931965593b1774bc2d274f13743e1626c7311a9991b0c9792f8d8971398d92530e876f05dc75273b87887c6cc32ae475d7baa43ce1612ba99778daec9192332d5612eab09755c8e36b11562dd331f03caa41368754c6e7a2a426d0e6715641a5d630b11b2ec9da1d128584dc6c7923646d7646e3e999ece61e23c33d622ae472727648e6f1b043d0c9b448c3548cb1774301e6933b12e21aa55723478cb2ec0c73b87835ace471b4cd75eeb5)))
(br 140
(br 84
(packet 8 8 12 0xfd13130e2af30fd08d61a1715b0830dfb1f0899cc2e634d1862630b5d830e9aff7eca446ca9c0dfe050d964a9d04cad6062e2b555c6e16aca1c7989d08f8590b52d1b798c33ce626b8a91d11516e6222b3135bcdfb2f2164c48d823c970b3cd343793297818ff22e85c3eba20725027cfa5a9c64b0b25e1c40cf6546c95fecb0e2a69619288f11a41c958ef38aac432e722966691892c8c91d344e94224c9748d635d26e40c5a85355c8c1aa4e4a12cb8a355a24cb5126c365c542269a14f650935385095d87718a8a130cab91ce616f7)
(br 88
(packet 8 8 12 0x23c878fa5d10391d348190b87a447b813445479c51232c65c0d9e792162472523692c2dee09b85c6c3890619e833cbcccb81da42e94125e236836108d6592f79d356a08f79b0c388711ac941c5361f4712167f9664a0e28d26c6710638a75961c4acccde6b5b489296c24cfa20de6af04187d4796c65a4e1632dfebb02590e4a3dc9d6594d11b4179ad4f20409651ef302466741ad596505e65d1fe2acbb3eab45da4646dfe524a3a937117d46d061650420d1ec779c952315)
(packet 7 9 11 0x1eebb1055d8f32825baecfa890b7829051870b1053cbcd8e20691c94a77ba748584ec2d0e1f48dd55762b430d5b0b7bc5430cf33c845656c3979eefd067598f75d879a0c619768f0b767a1c67cbc26e16f78a85d9fe79bf45d9591bc7b9647b995368f20ab710f33833c2e3682827976637ba65124ed1b11261a1c21e065dadc4189b8cf9cc1606f31fe4bcf3b28f78ebf53ab5)))
(packet 5 8 7 0x24e16c709385892c2d8e18e498cbb4c2e82ab1965791b11e55c95ef23))))))
(packet 0 2 0 0x0)))))))
end OMA.W315FirstRed
open OMA.W315FirstRed
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro r h108 hp hmid ex0 ex1 ex2 h3 h15
  refine closed_to 119 (by decide) [] [106, 104, 105] (by decide) (r_init := rr) (b_init := bb) ?_ ?_ closedNew r h108 hp hmid ?_ ?_ h3 h15
  · dsimp only [Bit]; decide +kernel
  · dsimp only [Bit]; decide +kernel
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact ex0
    · exact ex1
    · exact ex2

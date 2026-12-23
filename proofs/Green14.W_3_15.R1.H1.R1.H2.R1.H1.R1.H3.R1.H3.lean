import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-!
# A red endpoint with red sites 108, 111, and 124

Appending red at 217 must create a red progression of length three. The
bitmask propagation and its soundness proof come from Michael Siebert (PR #61848).
The general first-red endpoint lemma comes from the merged proof in PR #98530,
Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H4. This file specializes the
batch checker to explicit branches, without heuristic splits. Each
terminal assignment reaches a forced red/blue conflict. The branch
certificates and this specialization are by KSchonberg.
-/

namespace OMA.W315Red111Case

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

/-- All leaves in the encoded binary tree acquire a conflicting bit after the
specified number of simultaneous propagation rounds. Each lane uses 512 bits. -/
def rejectBatch (N g rounds height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (height + 1) code s
  let M := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let out := advance M rounds (Nat.land z.red M, Nat.land z.blue M)
    let clashes := Nat.land (Nat.land out.1 out.2) M
    let active := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active) active

lemma rejectBatch_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : rejectBatch N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold rejectBatch at hchk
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
  rcases hs0 with ⟨fr0', fb0', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    exact Nat.mul_lt_mul_of_pos_left hj0' (by decide : 0 < 512)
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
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
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm


lemma batch (g rounds h c : Nat) {s : Nat × Nat}
    (ok : rejectBatch 218 g rounds h c s = true := by as_aux_lemma => decide +kernel) :
    ClosedState 218 s :=
  rejectBatch_sound (by decide) ok

def seedR : Nat := 0x2000000000000000000000010009000000000000000000000000000
def seedB : Nat := 0x4000006100000000000000000000000000

lemma redSites : ∀ x : Fin 218, Bit seedR x.val →
    x.val = 108 ∨ x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([124] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma blueSites : ∀ x : Fin 218, Bit seedB x.val →
    (108 < x.val ∧ x.val < 111) ∨ x.val ∈ ([134, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region0 : ClosedState 218 (0x2000000000000000000000014009002800000000000000000000000, 0x4000006100000000000000000000000000) :=
(br 129
(br 107
(batch 6 6 8 0xa123e5d0f2b78e647cf492aa24a67a116a92a69b9b9f42048ecd4fe10e7f54845d662a48b8e2a335d2d1643ca891fae8c44fe4b5f2ca31f1f13f8ed9696bdd4d369d)
(batch 7 7 10 0x1292ba94c94495295889196bb6a4ab14ecf4aacc4389234ecd42a717136476971f20f239e8a8aae6255d1d16fa7c8c2ac6dab92f1f9a84551645c7936d34a9c1e6f0f22e52c52e2f219e8b729645eaf5198854d3aa7c7e6a24ab723e47e4b352a34d1319085ba6d264d490d463f5315246d6f170b54788d95f064851bb7d7e6f01))
(br 141
(br 128
(batch 6 7 10 0x14f52c56ed21365bd6c5ad54c2384aa8a125a6c4eda51609db69d4aaa64a88ca8ab86a74729ea594f52f3228b073dcc45b8a90a93ada68e116b757cee4c470a3e2f37)
(br 135
(batch 6 6 9 0x26c709634f2a2aa8546da754ac7c1662d44371aa953a8d0ca1cd4a7a8731050db68e50c96d1e2f37)
(batch 7 7 12 0x9bcb4929449ba524de5a2b35315992e8c3b6d24a96819c491caa4f64a4548646d28b38cb6db0703f95c26eaa969f56250c54454fe07f4592d261fd321fc83a6c8b8fe995481dcca9920e1626f3ea6c1dd262a5362042653640c1d173281dd62931024ca3c824b10245c2a317b6a056241c7d4d9656a16eb1137544a8994a31728698c1d3b1d)))
(br 145
(batch 7 7 10 0x5184cc75625ba122a422e7e90c760aeb2965b8a9658b12bb212632d13196b2cea26492a129d1524b53aab6bc5c948b8d5c658bbd5e86a996820d17570a3ca4248e4949ed02a91526ba3ae190c1c0fe99559965a42ae6b41135a58a1da6b2b1cf45a6862f343a0e044b8a935466aad3355268872c48faac21eaf3510e3ac59a54cba19fc5088b6a88b55b84f30f)
(batch 7 8 10 0x1211625aa2b1d19a263171628bda66f0f09d13ad71af21456a61972d12d16b6d5496f2111d65d0c22e5a2dd0626f21808871565092d54a2daf5b8bb8c849354549acb60251c1478ea2ed737137a3a4251e3f4b0ae4de8f4326e50d3d05099d17379084a93a69d334796d4e1eeb))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region1 : ClosedState 218 (0x2000000000000000000000014009000880000000000000000000000, 0x4000006102000000000000000000000000) :=
(br 129
(br 159
(batch 7 8 11 0x1258e89b20e3e63296aaa1c4952645a371715211d422ab015acbc949298e9298fdac3ad464dd7c47d3625f1baa93115598c6eca11f94dc498c048f9062760b1d2ed4471955a994b4c6d60b1499f44096416cbead11d498994da0d6b43)
(br 148
(batch 7 7 10 0x2824f7164251db38aac7484a3b25a1cbca1ac6918a1c96971716611d77123aaa1c20c84a44827355852e3b2f4d955296ad8dc7c3e96a47c5f5490913b2515336a6c2ed2ca1bac97846a862a3364755489091174893a8b04e9a4e61fcc60b6289172ce2d16ab5691523e5362f4b1638aaa691badaf37)
(br 49
(batch 7 7 11 0x1219b841d0d0e931439792f90a2e50c87a5a2c1071f98820cff3111c8f91f9bddcd248c419233fd8cbe116a1a74e6ab091cdcfe2044566e25c8ea74e67fa18274feab4bdc6eb01067d53cdc12580d06f25045a881a0cdf022d6ab1fa993726f151330116f4ec765e9b)
(br 38
(br 170
(batch 6 6 9 0x4756b1638a89b8dcdc1328d80840b063e5a880a86206bf150eb8aa1c305230539cbcab91f22b5335e7a304a0c24668c19e8aba0c566f23)
(batch 7 6 10 0x23b5311d5867b23282a18a1bae7b2f11ba1880d044dcf63f371d608732c7d563ac8328256aad22625434588ecbc506a640c7d372511d28280c7e5e15dbdc7c48daf09161979098fa8aa0c566e0faa91029b12f50d620fa3692ca240a749b9414e8398da5156a464b81060c75565048ea0b4311d82cf65f6b))
(batch 6 6 9 0x7320475d0c4991f4191f11f48c14e73d053ab4933b88f87356aad073114245498c756a2a4388d554498c6cca911375050236a659a1dc474ee7107f1753fd4d564dc33557238492f243378d9b55b55)))))
(br 117
(br 135
(batch 7 6 9 0x123531224c8a1a1d6a2641cd56910aba1a1d5b5512d6056628f2daa891aae7a27a8b25b6d246ef141104e75ba1835d560b5c0a3b4da19ce6e4d09d13b43a38811ecae1669d3b89904d8e7439b9f455ab4b663)
(br 141
(batch 7 6 9 0x51c94a4e48d55a3d0c5849b3726e2851a50c98cdd3a27f2529a55cdc98822e42999bd555b0904fd1b6da18b2dc446c866e2ab37494496872948c144c55626c21aa8872d67710e6b097c14549251a7b7187f25a29b5b979356701)
(batch 7 7 12 0x2bb37202a19478ec1450e5315056855ab6a74328337ab9251428d13f9b88ba3a74928999689ba851a50c4dd473f4eb5cbd8aba18e32ae4a08ba098d2514390d5445d1c12297dee83159bab61248471cfca1a6e592522ab29849252849ba868b28e7e911562764a0e66d18d3f9bb5e0b23)))
(br 113
(batch 7 6 11 0x2ac48d210a0a455b152470955c7c26f53096a1ea612287bd91c3f8436bc8d57170c14c851d27378b80e6b149932b514e9d82846a84a3a461f450a36ab09098a4e6f1726e137a6ac63a9287d0a2a86da8d94c15221fc439269107fa1acc4381ceaa9321d222ccff09091398a1d8ca1ca4fe51c644db3749c5d5a2049b9dc2656b551322642468a9d599341dc5b49828523053dcfe031b)
(br 141
(br 89
(batch 7 8 11 0x84d2c1ee8f2d2973128e0f74f988932665b5522a209524153a1740ff45a594b0d6124960a9d22e5bd63509f52214da5a4477c244892f3ec555b290c14d87d4c87f0771ce5a1a4fe40db53a5142654d8a94f8ecbca1c9415b4f2cca5224d)
(batch 6 7 10 0x11543c84845d0e2aad12d4dd0226e9113148bbeaa13b2d23e91cdcb0a1e4962e4749bc550fc0846cb6ab432694f45caad1482d0e527329e9889bcc44ea06d653c8bc965293))
(batch 7 7 10 0x1cca5d8c308afca53ad71228b12219d5b45c3c9ea4a9085ee528b8a89ea2d4387bbc26e8b5691503ba085f2925a1c43fa74c64b496a875bbf94b22a1232526d06c6ad27a50529ad858e97978fb5e2e5042f3024d13a9ea966313d419dea584c90c8f936b7431558f92124531a584b6824dadd5e1eab)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region2 : ClosedState 218 (0x2000000000000000000000014009000802000000000000000000000, 0x4000006102080000000000000000000000) :=
(br 139
(br 145
(batch 7 7 10 0x14528a35ec33d13d5da068d93d878adaec96b5ebea91452838598c9c4de2a2837f2c737568adcc61eef0bad76fe5144188e22c83488aeab42c9350f7f5d893a74939cc426fe42696876b89edfc2433dbfaec10d8f3f8736b858dfcaeae38f43d6e1f43)
(br 101
(batch 6 5 9 0xc766c3c87827146579bab490a0224c149cc1ce7648c3d62286732449b879a1a8d5a8d08d4898215d4889351d0d5aef08f8092a08f26a051aa9)
(batch 7 7 10 0x1fd59276815991c98858aee0a61e1e4c498ceca1c3c256b21b51b372b93b4c4adc148e73236204409fc406a2a98f892d2ca1898c050f1f2389321e43093a189bd649b9624921a342f6a9c7caf8af37a8856b1c56c941c61e26eed568a49b86e867f39c0c35d1a2a33d08f9d81d6b26fa0ab45694140a3424a9da0dec8ee3)))
(br 175
(br 129
(batch 7 7 11 0x1671259db1c5568691d5c4888d91bc1d549e2369115aa10928d22a2cb1b9a8d4fe23611a234913aa6c73b79ac24715cb88aa0c274db3d4d91523755063468359b48d90ab409a7a91259fcce2a48da862466daaa444d6424553b8dc04af37)
(batch 7 7 10 0x9baa62972759c6c21860cf54e0c139dee6e106286c33725a48439ac63b4314d96c9dd658c9e8236b73d91c9df624f5326eef13693acc5566e50ea630737779433bc8659c8e37152861435555e6e06936898d04c624aa363c9df67785566e2df37779ce3709))
(br 145
(br 135
(batch 6 7 8 0x1c58129c659414b63e12e62e13022cc2750610d0f536bd0d1b09d98c3989531cd4ae26b0302e2994f81dbca1d4d0f57)
(br 129
(batch 6 7 9 0x19c19a7fb1a4492890ab45754f25a782786b018d4759c4399065708d65a1eae47d21054a34af57153ae88f95eae8d836a1257109b7c6eaa9123e9291b33ab66f35)
(batch 7 7 12 0x132cd0a1438579bab45655b1d1d68d822d5a758e9ae7108b438579b959236b18e9ae8d384ada9ea19d61be372713dc98a1327775393d50e4e0b2ad50c3a82c4c65546d566eef19a5d8871d68daaa415684ddd67da2ce2137759f68b468a19430a5dbd5b55abbacadc6e6a505431671b93c2455e5a35c96c7c5deb6a7a87277d93510f4314e138d737cdcab943a9c9dd64dc43c9e3705)))
(br 157
(br 43
(br 135
(batch 7 6 12 0xe68d206a910e1c51a6d11d818369c4e640c7f2f92146cb2ada5bcbf4302a4f69525a8f31a066d1c82453271053369e4968e2d704ca3c3297cc67f1ec4f3507f3189bd0ce628461e871d81bb46b87315a7f2088f0ad335967f0b6264fb709e44e93)
(batch 6 6 7 0x15549cdc9b8b38dc7c4de363b63e18e4dd428d70c54253552aa3bd5b378d846937a1ab63f0912a126306ab1d639150c1aac76ae1518dcd41b63755125908a98dc066f03))
(br 55
(batch 6 6 9 0x2d6eb26f1b19a938b38dc7c4c9378d848c6e3e47c9ba531b4e91b1c624b018dc7d2b052367091b26eed93c541cd3a5d92724e4de36730c78db2d5b0909aa447199e6f03)
(batch 7 7 10 0x90c3d1f23f671153d8eb87b5c8f99647c49c3c5606b27a4cdac708f944e643d262ab430bf572430f819032031f2070f0ed4a896c3c19ce28192d5b752089515a4703e1dea70b92c1c52243c5245d0ca191b2b49ac069e0972187c0c23493c251f9ab8cb3a6a43dde0cc2585d5b398ef65a4cda87)))
(br 135
(batch 7 8 9 0x50ca19439a9439b8a1cd44acf543212ae1ce6e10639dacabdee6b1f26a2b4b39cc09d2b4f968c74f453a9b358fbec4de429393726f2726e4de4293d94624d4b3b172d15b2712115abba195ce6eb17f2868fb1e6b1b)
(br 129
(batch 7 7 10 0x2ab3120226a411a4aea1e9e4a4a8c05050875091b553993d263511224d8189b50ec7139312ae50490d56c3350fe4c41b6bb3543d3eef1f28650e4a1069b55c40716738f860abb3550c349d624caacd4dead09b8f8a192c064337)
(batch 6 6 10 0x16b9bbad1f2963369e2634f968989674b93c6c2c271304fb909254d4b1cb458e9e264950875da3642e38f92949c544bb8fcd5438dc1428456a4c29a56c766e96bae4e24ee38f927129aad0e3715)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region3 : ClosedState 218 (0x2000000000000000000000014009000800000000000000000000000, 0x4000006102082000000000000000000000) :=
(br 88
(br 73
(br 157
(br 125
(batch 5 5 8 0x59c264f4712124b27849278a893c960ead20640e2a40e0ed7063a19214b6a70f)
(br 129
(batch 6 7 8 0x952348ea4b351ae9b1176b8a7d441cc8bc3d0e3b0534207f319f4a8ae2735682e92560e84976bcdc988739095329ea78e91d9a985090c56fe7127a59a56870f)
(batch 7 8 10 0x4595577a34388711cd16ad0ba1e8398f51e3d83f95c3fa1cbe950fa278ba26cde10770d2c45dc32d2b887974175de7d63acc15b558d831e3a8d82892c9c1af4346c144689777cde2ee3155a3870dc66e4de122ee0a08d45c14be13ca1a34571de878b881262a709e2bcdc3d8c62b8318d431b04fac78788bd448bc24a8ac625355a9a6e5ce2e60e8f1b2364b58f12d4c637792bc3e0ecb)))
(br 139
(batch 7 6 11 0x9ba2a4de1e04f56f2737c59cc4a69687129057a38a2cde878b39838922ad438ef24a968989fca2a45c3275992956c2556a4b55b2514d96cc4b495987959a5d0d771b092c6e4e35c486868d8286bdb4652348dbbe6ee311b398733f826f638d9ce8703)
(br 151
(batch 7 6 9 0x555669bc6c4dcb38d892dbc9488b53a4449ca5d0e52d77dc242da48d1e9e4a50924a1f642d77dc1431c546631b658544a8cf65a9d0b9cd6ab1b7dc3c3988da652208b38b8ca7d2e3a2ba414e7214761f03)
(batch 7 7 12 0xc62bb1ce32122872914e265c70993850c992bd4e1efb0ad286734591d0653fa358e2b555598b4d0ca194394d557621c49c8da6a4422c73a1ab5f610446aec43ab61219450d1a1fd964b12594a444a91abb829431eca1cd463cde1e0ad45ca52d056924b1a34e145b2c50c469cd16bb2ce0f1b))))
(br 67
(br 145
(br 93
(batch 6 7 8 0x23417c2b1dd5a910ca38c650520ccc20b5167146884b8c7198d5a990430ecfb03dda65b0504690c92278d8389cc7b1093d9348b8ee47d093d89dc695)
(batch 7 8 10 0x12d8d84ad1d220de270fe9d56bec456865387d4093a18c8495c45a631b3d8ab9ae4f7224d11605cfea739bac35cd624446e86ad4588d12da3957a1b5c096633993545ab6122bc46a444b853e6b094cb5e0ae308d488a1a2c8abac254fe57121a188b84b8d5acb))
(br 139
(batch 5 7 7 0x10f286bb25225576a393b96850c4e9582b2c399522ec5daa4ae0fa4cd1e0ae3)
(batch 7 6 11 0x10541c43d5a235165121e284967b0eb87a0e47c3edd70f9a98c7d8359441c9c516116eb2988b23e17649ca35387baccb31d0c3d9de31e36574ad5563e06f4cc7e0ae30879e64213a9b9284ea6c87a9ca248490a552f0311b8a89491baabac7dc242c91f23e47e36af3ac168e38c49612fb6b831d4c90c0c456069b28611643adbae1f2f)))
(br 61
(batch 7 8 11 0x29f1b23e12b4f8dcb47d8fb6bc242544ac7e361ae730fab37d854a54a70a3d3e368b71c141671b9884d6ab1b7dc3c2c28d9493d49dd64a5de1161f5674f28efb8d92d23727059d3df67d045bee9e8fa3612484494fa22d1b29039d867aeb1661f69e245f71b12e0ea7d14e4bd7d5212ed71ae8d9ab8e0a0b3a7c6e1e27624496d8e52cb071468733f916bb091116ef3e854854489764d4aace0f23)
(br 55
(batch 7 9 9 0xbb2962ee7e4dc5dbec3eea6e382881599dc264c60e7353bc95599fc0b2913388ec0eae2fe59c6c40c55de115b0a641f71b839cdc28b19623e8d246cb0b640accee0533e9ac9524a49646bb3f89da06cb1078dacc5da3e9392d47e0ae347846b2c2f875248fe46d442b5150ef1b2fbbc5693d46b851717)
(batch 6 7 8 0x35ca189994aeca18e7030e640c1ccb72d4797648c8e85dd0d1a7345b8c09e7d2647188e9545896a1e952a51ecb)))))
(br 106
(br 145
(batch 7 6 13 0x4e95a8d2825feba2ce1e12c41966519a4af5da647d93781896d8c51d165f117077784c5162ed072d14798a7b210aaa2e430727a4f65b05708b31fc5da8e4e22f4108b28eaa830fb51a450225281a844ca0a5dabc425221e8fb107039a88fd065aad1f65da8d1a6f0916085da631b3ed320b3a7c6c25d4228d22fb82896acc910bb538af2ed669909559a860e0c69904b60eefa3ace1e7b)
(br 113
(batch 7 7 10 0x46d4e46c8dc0490c0d4211f31c250356846d23052062ab218dc065e87056cee061322455b4724b03848a740480848d5612ad0ad819551551fddf2180cbc4692180871182a71f6aaab613478da4c569021328b2845055a22d42731422ed415697480a050e28ca11430510e4feb74113d93848d04a14397451c8e28456e82ad438bb14321469ccdf17)
(br 125
(batch 7 6 10 0x1071430f4588786b5690f53a2e5e8724e4960e2d6bfc1d278789e9279d8711314aab493a9ce70f978a71432878f2b6a1ca456e53258dc1c56a0e15b438d898a9e4f090a1d56361776d2a61eeda71087b391a21c309ccfe9596c3e8e93)
(batch 7 8 11 0x2549929c1231743850d17071432cd1d26ad12d929311dd3241c5560e5707d2758f2f15a2f93620ead70d1d262642660e5719a50933473dacca1887d0e764d93543c909b51b157a192150e6b3b5691b0c65710fa182fd0c993f93620e4b56a1c8da1e142c713767398a12367f242599e69f2f49843a86ad2cc3f8812028d31a8e2f03))))
(br 112
(br 73
(batch 7 8 10 0x23b0f0e687845d82949ce76ad048a2e2e4a4a1a9b2d12d4c88b9b47750ad450e1e1319dcb450cdb4b8bab57649c4968f070acc955a8ec5c2760df3b8ead51f0514210124b172b9756a45d5b2d59c6c15ac1b23298389ac6e1e41c90c3e76fb)
(br 67
(batch 6 6 8 0x91046aa65287856d0c4c532498dc8c9194e25a48c5c4c9231b56b2c4851ba991b11ba3a6e1e504516368b1025d9425ac1646fb)
(batch 7 6 10 0x12c9ea8f3b16132d032314b516360c19bac28122e3f898c1d171b919bc4850f7d8a2c05358d8a2d6d612b71b919ec2a6521cc08b328a6424de5aa96588d9374b51b54b2c8d8ef508a146e0a1433d197378b84195a7dc844a5171b83c8cde28c7d946a910f7da845191b5d91b43c94c1d5220ea3236bb50c8cf68d)))
(br 73
(batch 7 7 9 0x1675ac74568a9a64ad77864ce6ad11a84d2e871713a2869b16b4b8e94326f214561e2cc8b15a8d297438b85916ac1187196db4b20e22f079b887479414eab45062a2b4aadc45694f518e96b4dc2d4f34390c3e7703)
(batch 7 7 11 0x8790d2e871723e22c8acbd0eeb11643e5e32c4f63b4b1170f8bc0c45835bbd6615a41d1d9615e575d8eb1d66b8a715acb15a45d52bb2b8b532ca42e8ca2b5169d4386d0e2a9207353bcbba3e32e0e22ca3ab841cde2a8116628cb3aba741d48d3bd422ec65bbd6a28c77acd3a653792120f452124b52783ca4f723)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region4 : ClosedState 218 (0x2000000000000000000000014009020040000000000000000000000, 0x4000006100800000000000000000000000) :=
(br 119
(br 85
(batch 6 5 9 0x2bf1b236187a1a5c15e433791c544bc3c8792bcb941246d5d0c21e8721137a1d9e2a43c9dc9425e1f31b782b50a4b44e6f13180a1eb717)
(br 82
(batch 7 6 11 0x21e43d52992622663a20c51a3eda28c51a0c96a8e23e76435484c9e447c6c3a4748ad052d46c5c3b91b908795885767698c3c5490f30cb4121521b6026505d0e905329321e033d0e8f0f4982035992a631b0b0cde4a4be831515e5cd4352e372125e23c7246cb62e6322e26333478496971712f96c6e0287)
(batch 7 6 9 0x1372468725a43c1c568aec849b85c43a14c64849094d44cb44deba17d96d34ab3137c5c8391d0999b9772d8ba4c28e4648c28e472126e91c6e0e485230938e849c74cf378b82771db1a4c1f67624eb25564298c6e1eb1)))
(br 84
(br 88
(batch 7 7 9 0x4c4475213fc6c08fa89063648e064848d95418c478c4827f0939b93e1e4b07b11e858e86f2951abb04ee5a8f8b88d0fa9b8388d5d8933fc0ca854790447841429f63a1022126224c195268f8ea161e67)
(br 82
(batch 6 6 9 0x13b0998b90ca1841c5c86771661b5263fd36671362790346c4793c864743e95b9c985120fa8f0fa890da1568d90d03210ee2eb393688f25b513ec0483050a1c740fa4142c862e234419f65aa3)
(batch 7 8 10 0x10f2cd5512a1213ba65363352e4d12a45d4620620dfe7719a674d98c1f60e4cd174187d98ca41b4669348a0ce83348a221426a6c4d8d6890ce4b56610a4b48b6b2688909533a0cc64190841d842a89331817e2e9341896b351e4112e2424b2fa25022770f12e1474b06d9dc14be66c5e02ab)))
(br 77
(br 49
(batch 7 7 11 0x266832f25e2ae6ec108330e6f150a797c749b937af8e326ea38e81e583370679ba5f438abfca58a7978ff4154ba385a63ab11870323b059bc6c12fa1cdd2626225e27d0c13edb7b9ba4c4bcba93b28f5fb9c84f2ff52846e8e676189da4cafa9d570f)
(br 54
(batch 7 7 11 0x25a64818998792b183377faac21e024792510e19d1f2d2696709da4eb64f15624ece792ca947f879029e42797f9ec41a1d4a0ee4b099668590567f2424c934f25120e3351d9bc148da1d862a72123a52e36ff14f0f55d7c4ae8e15390aae0625f3726ec32ae1e46d2f1829525e8da1dff43)
(batch 7 6 9 0x991151febb4c895a0d866108e8784f07b55cacce1fd76b10878091d2368781893126a58787f4dc90a0c0ee36930fa4765224cceb12068d9030d31d0d84d4c90ea57f90323a0fa90943a5c766eff13747499a6f1b3291b7fc1d8677)))
(br 70
(br 161
(batch 7 6 10 0x44ab445d469911e10e313b844c044492d25b0147984c61175198d02a5033a252645c4aaed3224c409cd2e40c80921a8c5d46cf02fa3c9508718a24da0d67f277010735687944944c619c0d60a5f092cd035c5cce8325a9522502ab20a24cab8790f176499dc2226695b082aa52811dc3b9245284099d260c68f51974b2b1)
(br 168
(br 64
(batch 6 6 8 0x4925a879621254a7d0c64dcd22acd6254928923a518b14dd5647446f0b059c89325c67a8cba146b114628d635758487a3a0af8d98d2b392492913b19d4b1d12f529dd0a59)
(batch 7 8 10 0x5912424c7f2cc843c82b889808c54a25c9312e312563cc059e09394c6d1d12624de499d843c91e23aff499656277121878ab12d8d9e60246ccf2ac8788bab642512c66e46d1d1562ec844783f9e5565108f12d5791f538bac65663))
(batch 7 8 11 0x45c1ff2d8e95914e9999c40cae8720aaf0ee40cd6265f67390b3c2248b90e909e4da4b44195b21202336569b944c606a890baa3c96214d219c45cc6449255e5940aac0792bc84622bc8323cda175012021471d9b87d14e7995984c60e6352c20d5467d0ee4786f2731d518f25940a94ac91751499b8883d5452aee5220f5512d55c3c21d2abb9082eb3ca30aba69663ab1)))
(batch 7 8 11 0x4ac24d2d9dc1c95a0a33c67cae0f21137978930b34ad8e5a156ad4b51d9d861bfe570f15a186ab4788730d2a2b420e1ebed760fa571de1eb110eab49c6c558bb908ab2c2c98ab19ecf378a93704c9dd621067751cb49693748c76185013692f0ab33d9cc7157f828e5e2662a798182558624c21a5563474de36132ff08f4c92ec305d478632ed2a0eeff0ef3749ac4338cd4baae1f43)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region5 : ClosedState 218 (0x2000000000000000000000014009020001000000000000000000000, 0x4000006100840000000000000000000000) :=
(br 85
(br 87
(batch 5 6 8 0x11b2370109ccde4648e370512a46c13337af9073347820e472d08edf66e29b5196ccdaf17)
(br 99
(batch 6 8 9 0x931052789a9b1468911b92858a670f26e1669320c163a8526e2684f8be52a8d128d11a8184cebe0e36f4ce772d878a1a0449896a4d02718b887cd438a4c4993624ce28123636cd)
(br 88
(batch 6 6 10 0x22e8f38b5c4d22e14d6b9bc4792ba699e1e414209948790520a3c24ea21fd86718ea144151e1c49b5e5022443f87f4c9c4ea12440926033c5ea282cb51e7132b34b8ac20d6812692a8d)
(batch 7 7 9 0x20487932830de28c92890d613667368225466b0ced78ea14238856b8879bc7b4ba544b89721e9b3f833c3d0645c0e32181d544f9ad02cd067828489ac12751878c382c750a08521e4862e833281be2e83969352a24c6504099d2e750ca9110f4193548a559ab3))))
(br 97
(batch 7 7 8 0x24c9f0714a22c9c8eb07949232e270c748ec3e6e650ca4a91748c27d9b437f91722e22f519ba526582a0c19482102655189b91771904204ca4b652a35292d0758bb8d2a0fb230fb17252652464b62e87a059a97)
(br 79
(batch 7 8 11 0x5e4aa9559bd443e91751486af0415743fa14fac71251171187db8cdd624cc25b519bced8e8f14641c479130592847ac4639b50a2048f1feaf13396abec73e8893fd5afb20a28efb26e2068f053e84ce5b0f668cd31c34bed5a1030557a0c0d5120d4a37d84b69a35829233355e0ef230ea1c25535a257606a553ec91a8d5a8d07d22f37669c645d5a1f40aecd2865b8793116e2e51c6d0f91721cb58e97)
(br 82
(batch 7 7 13 0x22e7da8c4d8409bc46a4d1e24a429268f208219bc4d9ecfb0506d0daff4987dc14de48c57cdf0f1c70541841a8c9546aec9186749891bec47a5305418236654abec1a46527a139449d4709964b2d1e8fb0537acc24606345c1e36ff11b174a88306110529919ec1123eeaa7b409be0aaf03d9683a8851d4867d0ff268853ebecde0f64092447a151ab1)
(br 88
(batch 7 7 11 0x12d879ec21e6366a4c0e29326e8f429550409c4eb3766828d326514647c5c919ecfa35c7f9347fa1414665918a37f9f44788f08222caa9338843d1e55146754cb35f66f20a2485107d196464d12396dc53222e24cca3eaa32d1261ecaf4a87195412d327d22e21f43638a7286938d994c60925525a1dd768b29c9b7914829e8f6d1ff354840fa6f1ec8bbae5290c8ec28d)
(batch 7 7 10 0x11b0fb237053eaccaf0837fab420b3341822e536364136c15764a80d74b7f9247da0c9756a4c8788f14f259ac3d9f60a24295578694a54d2c24921e47451cb646575684b065829171fe20e2e65919ac8b85544a8d768d))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region6 : ClosedState 218 (0x2000000000000000000000014009020000400000000000000000000, 0x4000006100841000000000000000000000) :=
(br 70
(br 86
(batch 7 7 12 0x28c1cca321e2be372d708f422b431f43b966421cd46310bb28c62690ee1691ecb4fa21f2d07a470318f65a7d2aa19cfb036da18ca0c55da05198ea23d107a09175196445d4615c7a27c8b8abb6d04b28996c8462790873187955839a1ca724e5e1649351a4463936245264552f037925169313521ee10b245ca6aa0b24d6a71bb0bfdf60de591dc3c83186c6f1dcb28711626a8b43a9c3786f7fa8e46b1)
(br 87
(batch 6 8 8 0x6d11b7fa0a709840de59518d44d63648490a54da1f71b2470711b48cc24b503059c9244891b41d152c87fcb5122472b246282839665b4f0c2919157dcf6ea5d)
(br 88
(batch 6 6 8 0xe11ff859683ccb6ea5d039a54922671714f1d42c14267618a9558784d445cb68e93129aaac2ff8dbec1dd2a1dd0e35d460249ecce8b0eeb0a154f23)
(batch 7 6 11 0x13419cf208679a1a6c1aea39ca24308773291513990c1cb220c21e2e77031cf62a22ae196bfdae51d1b2824867b17a183b88963d0c4f9173b84b58e5d449e427e4295878e31c6113470b6c8677178dd0c45e37010c22c96d8d93b63c1e0a20c8d99c63a7c1dc6f3288398e372322a4b61e2549ca6b218dbfdf6bb))))
(br 77
(br 130
(batch 7 8 10 0x147608b13ec840dec197c745646f969398e92199c1cb48b13e8c326e022598eb04bb3793355c6c2c4fa202c70a3b04b2304ab30c9a30cfb379686f276ab26650ca3cdcb2332c63a1f460a6e26f1db69bc9daae370f)
(batch 7 7 13 0x8ec1c256ff182205862edfe954189702f99532bb0ff097b5cca20cb2430b29396b0410aff618498597fcb5827d040e4231286c1318c74fab4f30f04ac3d2e10faf9e43ca155a21440a1c43e96909e58e3fc21e1b63964242432c9e47fa1d82ab))
(br 112
(br 85
(batch 6 6 8 0x18287419e4891822bd120e6810c739a265a4d0919ff1546d5e21c49bec87a3d826d043b047a206878d848a561ead)
(br 75
(batch 6 6 10 0x3ec871069f12324c9f9b81f41dceb0587cb58e2b09321f153e8743ec83a2a479989ba0646af07d0ee45c3a934a4e6ad)
(br 125
(br 55
(batch 7 6 10 0x48d1b15a8da47072370f24287a36ff11b4f881a4646246777fd7c48e0e8788708f6099c3620e87a37734987fa1f475d98c919478d89ba7e1e11ba3a7caa8659ec8e0e15f21097d1e5b0f28f1b7f91c15c58c974711f3b4f88dd8dfe20ead2bc7faee462b)
(batch 7 6 9 0xc113994a4248433ab683072430f2669087b91c148daba20c93608ff1fe5998c8790fb6964ba2544a95c33a4c418aeaf0eebb3688b12627d1642ac41dd26c13e9e4243071766d9e8b12734f2829185da1e370517658c3e5a65))
(br 130
(batch 7 6 12 0x10715e4b4c71712d8ba3c2062e23c40a7c9360cdc579263286d13e45d5f3740824d67170fb0f22e1270f96ccc90c0d8e09f3b8fa24c9f59cb6367915e63a468d8af059589f45791f3daf83066e1833796c5c9bc3d231239e92358c0c0c149cde5b1b31828d8e7d1061d52627a932e892c5c8d8779bcb41251f3d36b04af236bb158c725a9bc3c4b5669193799c5c2b32515f3796c6c8e6f)
(batch 6 7 9 0xbb18224cbb7f93c27d5a9508b27620c8b2a2932cc865a24c42893969f5621dc499060ca2b4489358cb57679)))))
(br 119
(br 85
(batch 7 6 10 0x930892b8c790857b5e7a791156b922950af8ba8c8d91b08390c8e2a0af4acae1223cb3095a0ab44b55b6d8b91c23d823049a2bc8b91747b065a4ac9bc8c95c242bdaf177688320226a1d5a390c121226ab62e26a0f35595c244ad5e24428cb29756c5e6e56d3d46c486869e9432564d8b8b7c866f159188515a951824d435569e61e1d)
(batch 6 7 9 0x13ec113e19c1f4ae9f13b4fc8c5be5b178d8576433b639e48ba1e38e46297075788b91741e4687568c11c62441d50e835788710e8360c8c3a97))
(br 85
(batch 6 6 8 0x1232362b457ea31b848b7a7a6d242ad81cdc1e55a2050a1658224d8f0f26e50c4ace61e4863628e3aff)
(batch 7 8 10 0xde42a645da969b93c6193d7fa546193b9089f126c196817e872d6390348c9bcb456cbc5a53f437f853bfc4a8ee9f1472ccb636792864a8592e8c113e953682661f2d24687cf4de4dd031870f41c1446dfe21f3d489294b566214cb9752d5888795c58859489bc43853c8482286ff94840d631ba39e55afb))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region7 : ClosedState 218 (0x2000000000000000000000014009020004000000000000000000000, 0x4000006100841400000000000000000000) :=
(br 85
(br 60
(br 135
(batch 7 7 9 0x6714e7f25c25b4346df43fc6c7da561c41fc20a7c6b3b8d8469fc2559a9f918e41ae67d3431a673b4d84ddaf5b7784edf7552464ad9e7dcc49dcde6a6f046ac65a48caad966a19b2d12d52e8735a084fac54b9882636f2cc0e42ff)
(br 139
(batch 6 6 9 0x15d05ed72424862b232563592d6b8eda891b2376d28321242a081a95725dd4c64ac56868d0e627d372b895965c6ef)
(batch 7 7 11 0x55d2b25631d2b399373714f555579ac8c4a6061b5f60e6fb018ce64dd7e6f039087f1299acdcae84c9feaf0391c240c1aabfe6e4dc918cd35e6efb1324a460ecf2d3abfe8624225b932d32ba18b7c866f2377c548093b0fba194f770c650e4650df75f7f846b1c3fd8efb09f11b53aa94f23a796916f06a739a848473c2d0e760d66991c244866a91c0e6f1b)))
(br 148
(batch 7 7 11 0x11b12f232371723610f438bc242152e07542a6c8d28824835a8cb28d5888d1ff431099088d8bcdc3992e4251551bece242446c5c8486f14562fb2134148b1c3ee12246ae708b177acc4688d3f87f13685278fb26f232aa485f68dc240de3fa666f0325a91c5d6245c45e832b11b7fa2f43668389d445c7a8510a9112345e8622e579ba354663)
(br 49
(br 81
(batch 4 6 6 0x1126b4fc8c779fe8191584cdc7785750d1b17)
(batch 7 7 12 0x11a8511a2354e7f0da4486d0992aa24fe0de511ae4b071259a41ae6e930d211c9328a6d0a4f0e219c20c734b48a541fc39a062371d5362a8d9b88d22a7f968489cc3a9fc498a21ac732ba149e10f2fa3412ca6851a8abd0c7dcdc545f68dc240de3fa666f031373992db5c5ea6b121e16f9ac3d1798848aa33510f9a9fe5635c87d5c9187f9683fcb62a8dbfc49c5e86cd))
(br 38
(br 170
(batch 6 6 9 0x1212de48d3e63c6c2466e546628e85114e46d0e89021289351b48a7126643031f6278714850e1c59b15132399156787f10a144da712459a2443989f38a15630f)
(batch 7 7 10 0xef10a4b51b171228dd2c1a52295045468289cd2224652e37350674f91b1d42ac44b8913692d4d44b4eb153f9151439ac3d36cd12187a2a2c48924424606505fe123352c61e9b06f58bbca224458a142561e0e6679b88785259256865546e0498a5a4b62e8a8911066d25a246769b66828a4426b2b8781cd4f0f8ea1562254339c46d12e8919a4c6a20b2c1a0a142281cce26b4b8b142a36436b))
(br 170
(batch 7 10 11 0xbe750c7389546d04dac4ea28d12490da1cd121124226e3647436885709374c55138c86063fc42b3c488851b4e2cd0913989342ac61e049a1ea6ef8a944124d64c52221ee1448ef1b496a368acec2c50e10e4536c8ce23d12b3bc3be47418a84d8e27f2163a0832a8b285089429bc609b440e662071b247099b9c64229)
(batch 6 6 8 0x852a9448787320dff2d26e4b52b19e20ebf330b17fd0e1e9b095c860625c6d2429587b842c6560ae852ce42ef))))))
(br 125
(br 112
(batch 6 7 10 0x10f2f13f1b1264ccaaa67232472111b1b2b93b4cc11b539bc8494c6ce7071269692d1be370f15f9484e51b6f15f379094125e6f163470de41c861e09394a630713996856c6a9394a3636ff)
(br 79
(batch 6 6 7 0x7f10a41e428d21e2ce8e41c96c564679236283234b62a087aaa871b9abfc8d88521e795891b237437f8838ff8aa8e76c7)
(br 88
(batch 7 7 11 0x4c9c43f922cf1461331b9a9433fbfc4ec4eeca25493b693e4228e938d96312a254775f126990a26b851988a324eaa7114628c561cd32639a9bc29e365649bd56424a490c0c90c3c6394d2465b5639bd84fe0b223d1ca309925a27baa2d0f15a19210a790c1c96c3ea2126570e624c67550a78dc0c8d9594841ceab1b5dc3e6a8d)
(batch 6 7 8 0xb390a6453a2a8d115b390f978af1fc8d0774b88d31a4e420539c4ee234c721949cc8a92d4861eff))))
(br 135
(br 103
(batch 5 6 6 0x9518c3789749c5c5ae6624c48a5e8767136318bb4a881c85060e6a712d25b31a1a6cf2ff)
(batch 7 8 12 0x18cbb25c41a4c4b87125b4123a44d46424aa344583ba64c61fcb31763fa449b378550bb691fe0ee42c745a5123624ea2475511fe4bd8d1ac86aa491c224c49ac8352ae4909328d5642111325389b24dae3e9c44989331ed225493a89651ab128648cc61fc1f4f28b468cd099668632b863020e034d3182d4dcacee790e13f879458e19091526b212545a8d7f84db34458506872d13750cc7213ca358e9f))
(batch 7 7 10 0x5842c2ff16194c56425710e22cd61fc9aa1d2a4891541c4593543bfd4e25b17043c5686ff51ac456c28e4228caf29838ff28e5a8eb848a88ddbe6a455212364be86ff2b9170319e6aa476871571a7c8384398e9f26ee18b91711699077c545d43845bbd1790b8e4697))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region8 : ClosedState 218 (0x2000000000000000000000014009020000000000000000000000000, 0x4000006100845400000000000000000000) :=
(br 88
(br 70
(br 130
(br 142
(batch 6 6 11 0x48428da4107a8955362154e0e67715196b5cca15e993e82aa6424cee2ec7f214c66528646e664f4e1b4849a8936f22910224964458b482d684af8a6ea85aa894da67a1a1aa90322f3dd8a16a271)
(batch 7 6 10 0x1f48f09bcb55e9526c518ab968518a31519bbaedb2d8bb5c83823c4d46b6d49d1e3607189d0e959192d25a91cf62ebb12a25a7d8d907638195327312d8d9fc22124b22d3350a388ba1da73b2d12342cf4e30f))
(br 135
(br 44
(batch 6 6 7 0x8f1164d956710e24d91d49e1c49a2e24c455271d9bbac3f8e21c54d4987914d9a8918e9dc90891b399d3635)
(batch 7 9 10 0x126771fe950a745829d1655c8c86124eb399343ec215274363853bed2b0fe51f0695d0e3663049996de2872d121a1cd439832cb51f471ff3d008146e29975959099b86d2b8c75211a8442f8ab22ce61dc5f6b828a651e19c2690c20f558d97c55a6c668933b91b2f88b2ad37870d80a526850ce8b28ea18851268baac6dd60f3351368a8ff90cf435c4997d0a1364945c746a71))
(br 125
(batch 6 6 9 0x25b47123430935d92948d5451d439aa430325a15531893bad1d2d8d93357e43070a9a3e9a484e218c7d08ddb6529e9c6c315)
(batch 7 7 11 0x46cff08dd7e5703018d0a4cd8e670ceaf3888ab5c20666af47c5c63a6e23b2b7f895dc446c4086c9b85927a27a9e74e3518bcb427b5590843385438d8d7819430af1762651671122779eca4255ae5d6572d8b8950fa8da9c378439c41a86f409f4c6a3091408909f546ef0921f546474319f54ee18393d13d539f49527a1962e8d98c3e92a519370d66325556ef12a19417d0e7151843a8c9555d0e2b23))))
(br 85
(br 102
(batch 7 6 10 0x6b21e4110e12c50e42d74991b18d1e7106b48842c3c4b459879fd1e46c2cc3d3613645d0f47a0423d464298ce27508fa190f4d83ca4c4b5264d98c9693390a04e26510a10a414990f096cd61e7f478870f29312d499512373547a04e22051546c1bc736bc3d3655)
(batch 7 6 14 0x389372d4087119c4b656434790f3b5229521e43ea227ce208f6bc3dde049b854e479044980ca868f28705a88a1d46ba0cf430cf6b1ccc635d3e710821fc4cd028f1ae9f388b45387329d221ae714f90f13387819c9663619c4544c6e1479363a1ae951176b92a4f9c42066333851488ff10977c5dae8f1151e4e2206632d2799a9210719b8f31577c8dda85))
(br 60
(br 125
(batch 7 6 9 0x1234f9c24d0593f915077498acc6e6b0f38b344989331dae18e0ac5a5118e4f48e354f8d712d4fc6c4f9270f13e24c9f245320c731a7c47a8ebf433f89324225b478da7c27e424860e41483c8606d72061272d1c9211ac3dc27d)
(br 130
(batch 6 6 9 0x91a7c46ea246e520ea38947a1c6cb4c3e6acd24218e931e8932c881c844982225ae140d8e710936389b25b0792965ae116512369b2068d92510f5f70b1c4f5519691b92a3d3e7d)
(batch 7 7 12 0xe19884f9c67a4d29a11e95d0e5a23c9b1a9a1e866a09b9692dc89c6b24f49e9c61223c23caa9b08f4f87b1d5364d22e24e3624c992a893429c662cd09b4c84eeaa4be9b31136127512bcb6361365b126651361df1749a3c085a8a674d989434cc13e15acd465b1b0854f8ef49b1caf89f4cbfc9e4547faca46cb2923aebfc8db1e635522a6b40498f4d23631dde1198e446a7d)))
(br 55
(br 125
(batch 7 7 9 0x2544b53e20f5349c6c1c47d4987d4f9374ac84458fe1cc7f0fe993186312a4f4c65d42823d3263126154919d5327166cd424281cf4ba428499944f93449ca427d0a24d1e13321243039eaba350653f92142c14fae1)
(batch 7 8 10 0x46e8f290d794887a369b96d6ca388dc76764a6675521e3f84dd449a4850a11b133579a9c44089f8da1e9b668854a4a287319e5532871a8a6c4863a1c65ae13ecdc46d2a2c2e13ec9423c671c26126838cd50a0f6476a29b0863fb84fb3d))
(batch 6 7 9 0xc1105709340e2bb3980ac527307b388f4ff2d132388a89827f2ea1449890d86a21267f244a8cb5c27d10e215263fc9310e49d44fecd)))))
(br 96
(br 66
(batch 7 8 12 0x1051fe828e17d9e42644b9fd8625c4abbc879de8f4facc6793513f3d0bb051213ebecf238487a06cf0811c5c2934ba9c30e4609b4f8eca248d1707da7e468bc145553e80c8426f1b11b80c960b4d029538ef348fb21ca33d3685913d878ff4f66f551fe4f6466b2764d95108bb0ce357a190f0da50c9b3370c163a27a6b08f959e43c92e4890f2322a4841e66e9b81d05daab)
(batch 7 6 10 0x2ac7d84bc844b92d4e1077db85667d07155870a6467abc3687949843d9e9924e5ea73ea4422f3d242fb378fb4987f0f2478ff052463fa5d8641445e0a6f11b51e0a8720a415f6cf22e46c8f82b0d5e43c9b07b1267d3c9214bb854e26482abca715e418af4b9748b94e14e6d4ccf418641598fb0e29757cb53e95))
(batch 7 10 10 0x21e9f0792061eab12e09b1361b24a044266a4544b5af17469c556af21e5789b1467155b0c25d3e43d1721e7910a40d0f4d9172349cc3c9abece31b23613191a6b0f3facd569112e3fcfe4d81fe072346c21e8f3895c96a5e6a236c30e295aac236464251755b5c7f8ff0f6ab908ef40a7d5e99)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region9 : ClosedState 218 (0x2000000000000000000000414009000200000000000000000000000, 0x4000006120800000000000000000000000) :=
(br 80
(br 70
(br 158
(batch 6 7 9 0x99c5c27cc28488793c2ae473936893a0e99c8e8aa706224f09b08ab0ab8f8ab91bec45e12e31785e62f4599a0c2a82e9b455926228e32e954522940525539a7cc295)
(batch 7 7 11 0x1071f2520c5099a820e831fba9740a6421768622e6d8f814c84062732ed0c45cdb1f218fb0bb432791f26a0a64223f35c0c0496990a1cd43ed07adce63646ca0d0e4e2acb70fb15673c0cd63f4d09f91971246839390f20f1b80887a3c4caac48ee20daab6b81c9754a0725d39a544ce1e26e3701a19411e68d97916d345b80a16ee30bac72a93313363d5ce63ed4194a0c678294ca563f2d))
(br 54
(br 74
(batch 4 5 7 0x82a51c647c0748293a6952750499051e5d)
(br 66
(batch 7 7 9 0x11718f1f22ee1143918f31373343e3f35117338b76093b71c8479a2e1831f276a9c9c54ccd5645d8f2508f93a1e27c45e4e99aac99b8ebb3d2e22285d0ba4508a2e92c422372511f55d04820f71f23646d0130cd42ae3f4111b3088dd6483251688f9d72713527f8d92c6ec34d)
(batch 7 7 11 0x47d3928e9c87b1dc531569b1b1362de3ea1b8c4962e265258f88ba4d391592ec969a1751b13230c6194cdf1f08db84bb2596a3c12c20e4e4133923708835bd6e23e83719170ff1f638e324e3da664cdc75d21e0b7329c62f91ce67a04f4c9fc31c521f67f20a4cba883ac846c278a466934dccc3f86f3288371822f2525a2c41e4a93638be5aa5)))
(batch 6 7 8 0x951d44aa641e51e0b53d428772468d9cd2a9f08f96a824c88db0d0a12549b1d4ae111f1122248317cb54a38ca0906770539dcc7938c792d350ab7)))
(br 83
(br 90
(batch 5 5 6 0x47d853f072364854d368719063b25236479512428dcec79d05571f)
(br 82
(batch 6 7 10 0x12312591bec1e699245571f2722092371893c8c31c7c8784ccfb60d763e6d55cf45b871d7c225e67b12344a7cf21c66327ab755c743c863c7cba0f3a890b1f8e891b8c42aae7a8d)
(batch 7 6 12 0x44836a253e8d27a708e146c8c194da1b48f87dc7cda65488b710e6d04b4d8652884c8ba47ea33dbc89906125cf6c24d27a20c9ec8e4e3edc24f4835b9050a0634f9e52ac10b716e85418d5062348b728c96650e12593d6aa251aa9)))
(br 77
(br 70
(batch 6 6 8 0xa38fdb5e66f0520a50e4044d7089340423e8f074f851e871b0ef1f5bad4225c2214124398da54329c70130a948d88d91ba6924ee46d214f44d6374d2652ab1)
(br 54
(batch 7 8 10 0x1be369f08fa45aa11b31a555e12249b546f4fb04908e19682b32d8db851212665428631aa834aaa47191f1c74110171934de38c126536382374749b8492593c83310ef3182830fe0ed0643c45adc6609246c9a9923e3865a61439bc1247211ba3a4dc27932a945b861a660247c8fb8c3c91fa0d3424cf220d4b2d2c91f23f610618fb8c9283c8e65b1b2689f2652ab5)
(batch 6 8 10 0x5bad44ce0e10e9514b5d43c162a571c263e0ca990b11ca54224e3378fb09937984caa5072a288f8398d9e4894791b12a58c58db64b1f71ad65a20c4063641a963a4d)))
(br 89
(br 46
(batch 6 7 9 0x1653e27d2a0f22cc9c4f8be24a55aac11222031b0932464ac79388e91241106448f30115d3c8e39ea44fe1124cc6dc2a514a7084f89313e8f96964f21e74310622e8320b8532b5)
(batch 7 7 11 0x9f1526f13eb502a2796ab04b14a95938cc752844889a1ad414b5d929279e852c0686858e8f41bc954f87323c955884aac41bc9f23e919ee4ed54c88bc254a1d489047edae108fc5dc2656aa641ed82132c13181eccb274d44e952a26391f9a88b0ca71a24fe1124cc6dc2a5969432c499020a24fe41a963a4d))
(br 107
(batch 7 6 10 0x9391a24c268934d4c6ab23e49c4d4aa24727b089e7a12426a7355c8d328d4aac48b857ac6461b43cc9c8d55917079379233ecbe6311a9525a91a3ee34488725a411269106fa98918b9f64a49ec5dd6ab13948b8d06a5)
(batch 7 7 9 0x18455ac413f435a88fc241e4c32d529fc3286133921404daa902ccf5218b852c5c264ce9f09f35a1cc24f41cd343590e9958a342ad6a47c13e73a1ad42ac4eb14689f1f7470852096b1f04125c5d528f08fd051a1861b56e9913218a02ab5a91f23e45e3b4323e8083798c2eace778eadc80a354a294228ea6d20290a355289))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region10 : ClosedState 218 (0x2000000000000000000008014009000200000000000000000000000, 0x4400006120800000000000000000000000) :=
(br 88
(br 119
(batch 6 7 7 0x54cf445d339ea4c4a8ad24dd65f5e6ab0a511aa126653e86ad79b1ca1969aa943556664ee4228459c76622ae6b1b)
(br 74
(batch 7 7 10 0x2b450b0c2b89dcb7321c45d8aa4c43896a4e2e285877f0b549e5b912561434d98856a1e6a154b311a0e3510ef7532a6c1dd1a5aa865b1b13db8aa21af2d0a19dcc4234ea30ce37f0bacf6421433d98d6c9e4d49a86bd465b2b171546eb3da9bfc47842a3d420864f0e23b0f68f1fe0f6739697daeab)
(batch 7 7 11 0x22a852340b51a9b08b428d726d1aa1142498fe26c46b1c4689b4398cf241c499042dcc72b45ab44f50a35c9e861969cd1a0ee8d4d89b1162ad1ac713624ce6639dd5a4ad594f4459662568da84938ab458b34c9e55b3108727a9976850e624c6aa7915d9da4ea156c845688b639472462b4acda68e4f8dcb4be24439922c711a294e68b11a45aac9888711a73969217fa6c32822cdead3cacc9b5b)))
(br 74
(br 106
(batch 7 8 9 0x51c6791c0ff1723a0c608a53f9e40f727529350f61b4e252aacca2362028734a643ecc2a546a9c089939cd4e29ce225691126459fc48aa50620c7714a3a844d0cc67f1562acc6713c81dce650c87969c51aad)
(br 127
(batch 7 7 10 0x4ac17b2727fafb5e573511b061deebf2ba6cc428f654b66248c91b5c8dbee9e6340f35f6bbb42727f2735f6bdb52d95c84968c98a55398c0f36d6bb0e576714e26452cbec30be20cd236aadae0cc458fbbaa9c176ea545239cb5d4a1ec7db3d433d)
(br 141
(batch 7 6 10 0x18653d274d1562726d16a569a445d6a619769b3123e4d93153cd44f98615a5acc45aa84e61e429662ef20e3bd6aa12b895c5d572d0aba6907989479ad2c558ab5a92b769595466a4e52b50c5593b157595aab44c9395a81c94f395294302a893887350a36da4d49d8c11cd644ed47acdd419536234ab56d465b21)
(batch 7 7 11 0xa153e669312b1d74350b0c9a8790ad234f21199834b5ca503cd2e6aad48876b5c439314b64654467bee6aad388870571d81395d174788fa673b2fb5c3ce3e23646a7b783b49ed704b496ce5af591433d4795c1a51e09e3b2945292127aa5ae872024d4399e48fa035911f1c4e643c855a49c39bbc8d5282b9cc2bbbc8d50a9ea6ab))))
(br 67
(br 83
(batch 7 7 10 0xdaab02a6768d6a8b755c7cadc8ca9a6a2d44d4ab3cab6631b182152ff13179b564e2ac60a62d58f898952ff91cf4306a60f2b54f9234589ea768fdd423e8dadbcdaa0d7bac8dfe1e76d26a51de651ea6ad3b63721)
(br 77
(batch 6 7 8 0xc325aa592d99bfc10b3352816d06cf0454e35967ccd5ac72624ec70cd52db688d2873516a24d5b31a585bc0454cc79aa776d3fe431b)
(batch 7 7 11 0x47844a3506a907dce4c60c733638792a5561e4a903c9337599854e7b2d91bfd06a50318fe890fe7952899b5c4c47655899cb506fb49822b0144a943ed0645aad1a2aca925a60952e147848d06912873529a919232477b2477d24e8fd348f8d791d76b73111e8fa6a49d1b98c069623483091a96370707726646d714a7988da3f6d1575314ba9bfce218eab24eff41bee42ad)))
(br 60
(br 144
(br 106
(batch 4 5 6 0x24cb335083209fc3f883123419fd321dd1aad)
(br 99
(batch 6 5 9 0x30d5b1e64ec77d747dd065b752e8ed0831d42a944d8ff3ec31bcd4a09f4305717d171b0a5378528bf4339bcd56ad)
(batch 7 6 12 0x798deef23e91a9c91852a255ad7030d4a8b1bdae48d4f6f14e1bdae29452a84d72ea41a9cda20cd711aab8d72ba9cc75313b4c42775977ace2e2a2a3cb491cc60e4c53b13b9891f9adbc1cd3e55d454f1b14e13b4daaed7246a75289b215422af35568c355c7093b29d3775131b28a7aac6cda29c53bec9589b9e92b9d89da96aed73189b29d3eff)))
(batch 7 8 10 0x123050d3556ef142aee446adb4a1a5646c9396f50aadde2572780cd41df752d5420ffa6b8461a6c7fa94da48ca6c9c15723ae89b2646baae9b5b14a18e8355c055b311d626c52b5e662b441e373bb6c7426cab132d5609271333517542175448ef2fb5c55cae104da1837531a9c2343794e9bbabfc9a8891063d3fb554b3d))
(br 39
(br 141
(batch 7 8 9 0x498be31d4eab12625aed528991568b14a45ceeef1565f56a841249a0ee7f3486356455d4424cee3d3981b6ea22e77779cd421c47313b77a94399dea14d818cd27f1599ddd4388fe065529fcc21dc4d98c1c4c64336ce54e8d)
(batch 7 7 12 0x4f646a7017cd27f11a50d1273318fb45ab44188350820d4a22d5a6f6b85b6ea9c9419dcac8fbeceb53d4c2ae863cd4a11acf1574314e46bcd5a4ecc22b456d7552c71f63ed424ad360ed2dea6ad1864b646a56bbfc468be1524ccac264bf7f418932656622c830f38fa354ed5))
(batch 7 8 10 0xfb1167da843ec32dd50aa713d0ff4f2475796883318a5becc345b5c1a54a4981ccd2ad46b5446845a955a07346bec598a577bcd42c7099132735a847cf352a3446ad54e2d41a4fe1267739a355a5945d67696a6b6d1594495913e3b9cd1a111de27739b691f9a9352b37596dac5388577ad5431b))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region11 : ClosedState 218 (0x2000000000000000000000034009000200000000000000000000000, 0xc400006120800000000000000000000000) :=
(br 131
(br 103
(batch 5 6 6 0x99cac4cc49d0e532109508f96dacba18ead07959db5371f)
(batch 7 7 10 0xf2a592d52d4a18fa1b072928621f1f2d58c6c9593faf8a15489b1826321c16a59db65ab18da7c2442709109eaa8d5693329c908832bab456c6d4a29e7912146a9c488a7c9c46d7c96c6ce6a14fc8ca2a4e24f3d27ab194a5a12b96d1c96822e8e9f9c6537525b4b8d8a12569f8a9999c42567b2315f4d94b938a324f339488d21caa98e46a509b5294211a1cd4f5b91a7e42ff))
(br 132
(br 147
(batch 6 6 10 0x41c849e8a8d3d3d9aa3460d29589aa1433d4fd1ca39219f8ad2631b2ce07687a1a7ae34a93d539731ab4b0a75295d0d563471561e56224448955434d92bcc2bb2da18142e3aeab64323)
(batch 7 8 10 0x27cd74fca989fa3c544b4cfa3c9429587568ab6b89f2c4d52ca50cd794c867e04acb5c614325acd0e8f232624c58e26a0a594a36432308d63bce7e4ac5d6872524a87135495e74b15a5289312a91252732b89b07318c4ead43ac68f1b28e51ce633c4ae821e4830724867e8d67ab6a31f))
(br 138
(br 147
(batch 7 7 10 0x14d0a6ca46a95a4b4711e1c5614a54212a9956d0c568ab5095f5152a50e5218e2355650d62f33fe9b672865749fd0e4653ca1d7683210a74c89f2e879a652a14448dc62353e9913e586462547fa369aab5089505347aab4aa84b3589612baff14f470e3a186d09a6314229c928db0c8d4b3d)
(br 161
(batch 6 6 9 0xc719e225794aa342b7424a4aec873a710a9ab49f8ddb44a51b48d0e6b895b3d531af23388f30c7bb9e74d4ad1b4dcfc33ed22b64609b31ca66625650a7c399264d88756ac63747)
(batch 7 7 11 0x4e4a28518ab63ab4b1a692917bacd369e0ff53a84a99fea59eccc9ca7e28b3fbe8a2cce9e244b10d61ad3e08b394aa867b230acc8e7e4a68f2b0a9cb56225a58d1e4a13f479582c6374708d2858ecf8f93927f2514e2c68e16290dfd457f8aea944a8cf56d1e4a565533fe7b3309fa3caebe9b)))
(batch 6 7 8 0x15a95d1c15b47aa94f989310ada7aab4796dd453c47ab41bd5a8749d2c2145698d8e14b552669faa6ad1cd4f21))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region12 : ClosedState 218 (0x2000000000000000000000014009000200000000000000000000000, 0xc420006120800000000000000000000000) :=
(br 90
(br 165
(br 131
(batch 6 6 8 0xa2ccc2b666cf2623c92b678a08549ee465f5083f88752c8536ff10e2629521d2626d23588369fc49a6c3bacd4b1b)
(batch 7 6 10 0x5491e5f26c4dc6c2868f2ce4e0ab9dbae3e0ad5592d9d859d463b278dc043488f26455a520f2ab8fa1c486861e656235218f9a447a0250c96a1dc25556893126eb0ee56c6c3bd4b210eba6861a3ceb92ca452875ada8f8f861a3c3796d7fa0e572d508ed0f2e111f3289520cae1c25547a641e542126833281fcba798da956717))
(br 145
(batch 7 6 10 0x1392631b096aae3e15b3bcb4a0c7d4224e264ada1c849292796a55c61da8314390a9493a7d67170254eb53aac59c6ce3ac8f33fe43151864f850e4e7f5889f49c5695f8d8a5328a713ea17faa453a364307)
(br 150
(br 139
(batch 7 6 10 0x11aa308d4f9628f1c64ee36112a51069951acc0f28f132832e88f588ef0e35bb0c718419753b779ce42a10e14788d2ac46b85460e341cc4284bb25133082a3e2ce71f90ab455834a7cbaa656613255dd559778791daa90f339bbe4227c93acc768734f88349bbcc20431dce65d24a3ad069302e9cdde995085708f39b8d6295)
(batch 7 6 11 0x14704c6eb2b90a0ca39474dc6c4a933a981dd36b74ee3649c99c7c758ff9fdd44adfe29f438dc863b0112a4ad360631de2575c9c3ae031f0e65a438d574180a548f9feb1b385589571c7c438254baa158c6eb3151219584ca6c61c8636242485ff2b46c486568dd7c8e47c50e53210cf7fcad0707))
(batch 7 7 10 0x13954c2b5d677aac61927928c315b2b90c1ca289529456b86662bb01939339493f49e4a14333035b8d128d15620ca127692aadc6125559e5e6ad90c5c8f9274cc2b6033f3c8794cc4cab439a852a50d252bb1fac87fd3c56c7e4315))))
(br 85
(br 145
(br 139
(batch 7 6 11 0x84d0c4a82974184d0e3e830fe4b55228d2a2544a91c3c92d5492b1f41a84468adcf506294a19432144890d043f86d43d0d5a1ac2a63e870459c4d20d65489d0e674ab8c46873568831e54207941a94a189192ab4c619c43a242424da584cc84486a62beb6679ea0d525048327a84a1c1d82b66b139433d08f433984858d9eaa4468aea14199d2ad7)
(batch 7 8 11 0x35c45ab426721a7a9d1b11650ca1d84ff5889513d7f89ea45d6d7095338e1ac87993c75b5e42a7528a5484588ff9098ca091ba1a2c76899d3c55d0f434692d93a555a1b42bdae9514e4584b64e710732aa352b852be13d53bcc70bfe9e2563e50d3d9399d431513b468a7798f39384ab8e3f09))
(br 150
(br 139
(br 68
(batch 7 6 11 0x11a6b8711d427a1d2aa903d1df3b1af2120a944edc635c9595899d46622dc27a1d0650438bbd2b31e5fd4626721a58ef2a64ceae0db5b798c40a63146946831f29a2656e93cc48ead0b21328346852d042671f1338fd769631d25a0c8463a8d5aa1)
(batch 7 6 11 0x23492a942c51a8f06b8d7289551a3bd4aa11161c5277193b0529d6f2e392a56ad2c6544b3a3e5610643b5cef76834a0c8752a545889515eef50861a842554223552e347a7c0e333469de25608b95d366299b5c2356e22c47e668d6b84589546d05de475688d11a4968204691cce95a6b5c458574a8eb4ac66ef5091f23f3311a142674acad0673))
(batch 7 7 12 0x798a551c9c49d5a2549dc85df1b13515a6375847d4e36485e71f13daf89ebcc50cb1b39419ebae4e24ead3be362b33304aa845bab4233928658c74608e33cd422b4a3412864f51b779412828971d4e3f152a6494e3af8e31c677bce4e31f7519eeb04498c95a9b8e3f09020e9ed7998892965bab4a5b5e5610e0d49c53daf338aa36ff))
(br 139
(batch 7 8 11 0x3044386910f75448ef4aa9444877a952a106591e48514a3aa55426d0950d718a254a49cb70e6165468550a3495a2a1475d989339080dae3aecc48a890de64f2510647cac38cda08333a952a2954656d6d2da608a5779255bc7e437b238d70da2544d16e5377bcc3be4a3be3eeb14b2b3991504152dd490a2c52e9ab6c24485160ded721cf24d0e3ae9338f84ad074b24f2184d4512ad)
(batch 7 7 9 0x1432b5def311a5286356bacaf89db8c5095156bce4e12ae32da2ddc675bbc52ea6758a549c5bc85c68d8fc2414b3d9987794214e9156a54495423cd8321095235423acef52cf64e12a31c79add1aa113b758ef15d93cedc6a5266938a32ea306421dae8a3a6ab63f15))))
(br 80
(br 145
(br 25
(batch 7 6 11 0x949cc27e9f1b12b75a3ee312a2ab2b47dc653c2b69ee38dc240be678d927398836186b04325a8d359cd3f070d611b3d4ac8db853222d6220caf618b313d46b8d3e1b44f81cd065d36a144f93d175068d5bc5c96823506d71af619e95f9586b9b44594146b8452870d6d1b612b73912a22dc34f8aa362944faa408e9535c9e0eff)
(br 51
(br 144
(batch 7 6 10 0x1070be17c289ceb67122e45c8b9ddae11673469742f88313e85389e435ea67982911a9908246a94f63ad3e9510620d32214e229415d4aa72e8718770d6b6715889ed4d4f3cc39a6a9f4a85c0ba5712d0a0f657578be15c4b10607a954fa343badce66b13e3fe6a27d5214a895b84f9c432a944181b1e9cd1a4f)
(batch 7 7 10 0x5712d46a7c7989f388855b8ad708732bc5c56996a551a12ab307746896a2f078d9cc4a9312de2ee3acac4938afa0e66929450ada8683b4c9e5220c7f2c42b66bbaa3439895d7cae9596859c5c2f67330cb717b8cb886d2828d7095b9c845e4f5b032916b68db0bfe2a3fc5288361841cb5277f95c4f895388ff11729469ce0f3d))
(br 194
(br 57
(batch 7 6 9 0x7711642877468ff08b96c1cbe1c42aa8a8592ac422e8e3fe9e287173fc5b97c0d5322b435a34a222c8b907a1a34ba71ad8992954f211620f63d0ee93954ba1fe717682a8a40a4aa4324245de62bd21968f51a95)
(batch 7 6 10 0x10911546c843d8431ed1a950a54a8b1569454ac1aeeb1546dfe3b1662b61224a959dc4acdeb38b846ac4a503aaa4eec38394f09193c249584ae1e8717718a513e41d4f2111714b07a582093e42958d92d4ac486eb1546c27d5293c1dfe57))
(batch 6 7 8 0x41cac9291b070ae50ca9768484e69f131939ee0f1b13d9088d1ac61a562a4d448516ad84b8c9c9157191541eb61fc71a7d2a4848390756df506ff))))
(br 74
(batch 7 9 12 0x3be4a51e430708d0ee5b4f987171de30c939de938b83bc779764b0712577a5717a2a3c61849893a69dcae45d07b5811a6b4cce69f15e399865708f30caf4b1984f87f234675f1174cebf2118630c5f4b23c6c23d8612b8b95d3e45c3da94c32d8c341b8ca58e353e2a4cc234bae34c423ccf93a62a0cae2e2428da34a6c9e0eff)
(br 70
(batch 7 8 10 0x1bc8badc5ba64289074ca0c26cce3fd175b90720f5f4f9c40a4e241cda22e5710645984461e62f18f5b5290723f171064cdcc29899295066f399741888fa6c8a504459174ca0caa112651c43889f839848086d388c420c0a20216ce2054f8654c9ce426b16e23eb73858e45c3862e5554a8c378f6126671cc7ab1)
(br 86
(batch 7 7 11 0x4792967a6411744b1cde3fcaea51173a828a2424d124ad065d5b91b2dc15cdacf4c8209b4104fe751e62256e5d11b3bc3ba241a9fcde3fcae7952c843cd8e494cf49a8c1373b237298a88b31c67c1eb61bc5d1d64a264932b295a2ce2b1)
(batch 7 8 11 0x1fe6d0c33b8e6a311b4962e46dff210acbbe2e7f8831073a9128dc947a46cacc1c41bfcda1844f99c799dc4988b328e40ee111851241adcba55445d8f591867fd0445e83290ff132339384f9b53604fda62aff70cf431c5e46e6a18e2f066391097991b8b91dde3fc7f9b537213c88b116564657688b63c9562a5)))))
(batch 7 8 10 0x484848a9908e225a4b50f1708735c256295096bfdc222e4886551a0c8ba554a10f0911543bfd62d71211ad0e2946b458b1152d53b87922c9128c1ad323bd6ce22a48fd2c70a8c548ff958acaaad583c850615ed514a3b8d718cfe0e241eb32d1ff3543ac52aad0992967e2967a9c95f8d8f329eb71feac88990a962a48490a94484f3a7a3ead848a92441ab215495b7947e0ea7))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region13 : ClosedState 218 (0x2000000000000000000000414009001000000000000000000000000, 0x4000006120a00000000000000000000000) :=
(br 77
(br 78
(br 141
(batch 6 6 10 0x5b9f737061d86032526e152f6b0a6a0b2ce47291929b45998630e8a4e64b071379a81c6b30192df42ac962945592e022a31f0ef3779cb49b85baae871d)
(batch 7 7 10 0x1434dc9bbcc9787b1dc3b90d6aeb2c251e5e27ed72c365818c34b60f250a2428799fcd241e0229c5b8f353cdcab388b51e6496064f1511e73912a44b31d0b51b452b1e1e212917d89ba5a73798accd4998ab1ae6e2a6d792a6b5d16ebd86d23ce652c58ccb5170cf4978b1a9c76071f))
(br 54
(br 74
(batch 5 6 7 0x67c1c52c7cacc8408e185866f529944d5320dea50deaf96c6c7994ed5)
(br 82
(br 44
(batch 7 6 9 0x214124de428cc6ba1c11cf6429060728523c2adf68320e8db0c664d13775855a0c8ea3e4f11f5598e878183dd5421d572d8d90c3ec7d8e64241e7a0e63b0e6390875597c2591b23643148b51cc0422504ab0f67314747b849293)
(batch 7 7 9 0x3eec3210a7798e71f20e40d098fcf4809f62eaeb46c8640413cdf3746cff2d0866b8f30839bbac839038fa37791491f3ac8fcf6c21fc41a0e4749f8db0c2ae6e8dbac559216bbec664d041c5b251872d11627873968ccc2a1))
(batch 7 7 9 0x55c6c8f9572d14e651418f839206b7a6a443d8d613c6b9f90624c1024f7d9954e237431f68d91b23b3d2791d242fb46c673709e7093d27a7b0962de86812688121d1f1f55a14348a0944ab3c87f0ab8f9ec3ce829088dc969a850c34788f29d56792682865161a3d42b5)))
(batch 7 7 13 0x23c1e54e850a55666e2b33781933838850994286f23d4a770de958f8f32ac41847c6c27d1e22d442ad1e593cad43d83dac42369f2c95ed511658994de04f9e5665940a545b96a04b19a2cca0cac34a86f1646395620d1b618ccd22ac1cd6e1cd565940a965a0c7558ab199a41cc9e1ca049ea6641e4a40c419c240733559088f9ec558814f9c6b2267672035513b278c4c6e034314b3da8a163a4d)))
(br 80
(batch 7 8 13 0x4f9cc515673d1aa3554e710730853ba9493a3e48c779fb567a3ac990a5439965ab711e1754e1fc4f8b7957353fa9ca08759ccab9e87b106c79fadd0a20ca71861fca28f5a825aac236ab1882ef3775d74b0cf48213c2092c3b2723618e2f79cd4909324186ba1447d568321825aad4e20e5a1cc5d2ae7ab7529b41d55629c77214246362146b289ed6e0daa703d8cd174986d61ade7e30c43a9d1e9d)
(br 83
(br 56
(batch 6 6 9 0x47c6d0ca36a54398a2206b748455cd420ce73d3685586923a7c1564b4f934348ab4f8b423d56818ea1448c9191f679ed2e0e6cf0cf219ec385f639a7d0612791bec46e721ae3b6b1277d98d569d)
(br 32
(batch 7 7 10 0x48e7a6d12179b5c918f295084a9afb928a50d659df693091a691b8eaae6e48c55cdc32a5432b567b27042c749a294294d3592e84ed0ad70eb5591b79a9436ab656cadd867a14a836bc8e4e14a8314a3ce0227c9510620cf2a5339b66a7f20e12b2318e5d10b1d8191f1aa55c8c47e7a5d7db84295e6818935a88523a9c8633567a80a4556b7)
(br 38
(batch 7 7 10 0x5041447b92899559b4a08329fc8192a744a88304319cfe9d34839a7c67836a0d3e5ba74a20ba9d0864e994708850f627b9aad324841aa4ac7e9b4120e0993ba74958f8ab93cf6f2290c609f399ad6e4e43ee4f090cf7d84ac9de71f0d53189f18d6e194295328370c8e7a085258a44e51fae8505e6ab08831a0c72810fe458f3558662acf3359a53b61)
(batch 7 7 11 0x2725d2741031f23f012ea5c791326a88b1aafbbca022442ad6e850472455623eab2780e642f33ca9421c994292349c49cf27f156b752cf4da0a7d461e5853791a37352c3250f3939031f7371d65bc96463cca0ade3f5d15662c13cd2a5bc91f0c622dae69b090f80cf53a65))))
(br 89
(br 78
(br 38
(batch 7 6 11 0x4b42ae5b1f12f4f9dc8f92f23f5937cf420d3e5591e1d69f3bd0c3d86f2443b923814f88120d563ac8e9679ee5c37834d86467f24646e4a20e8747318bc88364434c8c8f8eb8b923c79bec33d27a514a2a0d02495452c245ea33d37df4ab271024c92e1333d4049cc94deb71612792d24761c89391233d4a92d27a8fbec96c6eb6e1)
(batch 7 7 9 0xe1072248912aa3c124a191c2a0726f838910aa24d8506631c24a8b10fec3478f31e630c9941d84c6650eea096e2be9f1d65c6829300e4ea83499fd1e504809f62472783cf44ba023cc93bad0743135b787dd8491a3a820ded5186332c2b147c94c659))
(br 74
(batch 7 7 10 0x3ad1b15e27ce62a2d53cc9c0e6d59181cdab233182c4aa27cf3b3a2f2702099d3249cf23eca8c0d392cb84de0f623d3e730e63d8734f9867f9693427d0246e7218e6a35425cbeb598e5a0673d92323e5f22f6b2cb567a5d)
(batch 7 8 10 0x3842732d7099420cba05d4f96427c479fe5a4d3c82aa3c9707a385069f40ad412320a7ca224447923289230f2556aa7c55891d14aa99938eb0c3289034bb54042674caad6e16420cd420c591e423f5187a5dab3d2e89913e2871bccc044bc79c9ca1c6c4f8b602411279ea4a409663a85)))
(batch 7 7 9 0xc338c743ad3e4d5869d2bc49c45d3ee1378c332a9419532579171869d187531d645c91bed3e3cd86117459956f3752a0c13afb0594ebacde1ec2473d4d6066f618799fc08336c5d1e9f5282473770bec91bad5e95)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region14 : ClosedState 218 (0x2000000000000000000000034009001000000000000000000000000, 0x4400006120a00000000000000000000000) :=
(br 144
(br 112
(batch 7 5 10 0x52aac52b5e5a0aab3ca749bfc26ce23fc8527aad5b0f0a70a54da8a739e89313eaf106cf24659c6c4a923aa97915b4f95e6fa0bfd5b070b53e89f27641d26a79ba360a5339b453ce2246714193709f5542ab55703)
(br 77
(br 182
(batch 6 8 8 0x156a520e5453e156ff5a89552cb44c8a74a8a720e4994e124a7559e54a6d08303336aacf21bc7fc1d6225420cfe1fe49539e54aad)
(batch 7 8 10 0x4dc1ad57032e218d4a7d1623e8a9a9cab52cf44fd37aa8249e62a4dc496a73bb293740c5ae6f15ae92f20e7fcfc2135da985114a7d1fe71aacdefaad12a9e88396b2d4f4fa15687a0e452c21fc9387824e6f5383d955b511561f56233cab40884cb4ac96b7d2288aa04c707f9baad4b43))
(br 147
(batch 6 7 9 0xa2a4c5594a14a933ec24a890720e46545235590721325be89f1612953e852829328309aeab452d32284a55594556c528a2bcd0b5d2970943e7635d4309f13e85ae852a0ec2f313e59c1e473d)
(batch 7 6 11 0x24c6b98e9f18e0f2ad4fac443c349d55aab0cf27c5993456a5f55053a55fe2544abfc52254ad3893d2c9e61e27ccf8395348c09faeced5b3704ed5b3712356b5d3e2de5be6ead55c244993e2b5570f13e67c1e867f))))
(br 132
(br 147
(batch 7 7 9 0x41a9c4facc2ce5f811564f4a3c954ea51568f2c24dc4fe76a3da65a1573b5867a7128215a55a8458c5459ac341a6858accbdaae7a5509f4a82b5ae9f16227ce6b33784194179a9ca3896d1d62b3328a70ada6ac55663)
(batch 7 6 10 0xb16ba7c23d62ab24a6386ba7d6215ab1559c44dd1fa68af0caa7978ad0ca2b5574312b8a8319f46b9799e9964b5f58827c66534726308d89c8e1491546c72f322a1e6072f331a9ccb5f06558d0d2a9b))
(br 138
(batch 7 7 11 0x4da645d0f34c9f42ea5da0811d3663b0a945584ca9cfa6b093568ad15ad74f95f0fa35e862b6db390ada1d0427ce3590e3266a752cf5361334d28a2d6f34c96b52cf42bc79a649e38c4fd8e7b4193a54af93758d6712b911573d2b623eba0fe3ea569b2d938a6ab4968fa9bac92707931acf3705a93c949389b849c9f22792d69a26cf39e9f6c2b1)
(batch 7 7 13 0x2ac58b1c257478d853d672791c1c5693e18d661aa992ac55a94528ad679511333d59cbcf20477fd4c56b3c24e7f6a93eb34a8558ab49ab43f87f2facc1f6e20b6632acd727707a883c924990636b9c5c29b58c3c48e6e8f8790f2350a38a76396959588b328e7931a7c51e5acf23640e762b59f5f13d49c9c273412c55a2955949d399eb860f25))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region15 : ClosedState 218 (0x2000000000000000000000014009001000000000000000000000000, 0x4420006120a00000000000000000000000) :=
(br 90
(br 144
(br 77
(batch 7 6 12 0x1f41f56e7f840cfab77193c718e35989f2cb61539e446e5a8e84fb2eb7a1a0e46d072770f28671d06fe4b07d289323fce313229c9a12c5b9654b0327849a9c3387f169c6c30a72ce098faacf22566716ee305bb8e6f1543c55c6c21eb7a187d2dc2d9bc2ad064f9bc0cc6162a710ec34a8e31870759d4c8d8512670746d8614e0837696c219b56e650e10a220edab79b9ce062373707f96e6d9ba65c677)
(br 89
(batch 6 5 10 0x20e9f040d153e499dc4f850a4ea624c8ba369f3bd0c204af4f83c9daab09f8b91755dfc96ef055c8de613b48cb3434962e1032b2471b8381ce731b81b8410a49aad5a067a1aac9927e3b27)
(batch 7 5 12 0x4c89961b8c26e7d7084750335cdc2066b9ba0c8d9ede620440a5c1b4514282035d939b4f24110a4b935561265b9f5c6a70ca3fd8622f2d718164e6f30832bb0d4a14e7f1c627d4eef3ca847189f0fa1e67d28a4d4e1e693678630e331a4c5390e9f10e349e556ad)))
(br 150
(br 74
(batch 6 5 11 0x9b11775a7c0c67d4dac41ec9b0f2af8d88110259c0c27f959bcba7326d3eb310643dd650b3c4b96616736a641091536c3)
(batch 7 8 9 0x23ce11c2558ab2b51e23b0141d3751055a3c77a862f410fa30c8fa1e77508831867d20261a8441d9e1e556ada5a1c21c49b8ca9a1e2027d71a6d6e1e471a848da2a1ec933ca6d5e1c22738f0f72779a648a840637272e9013ca7d672f0559e41f5598d85b9f61e63107619dd36b1))
(br 138
(batch 7 7 10 0x1f536b3ac430dda18cad92858a7c1a472ada6d847185b9f41367d2056ee397ce41ac929398dd865e24aad476b32326eac847ac559a696d15697a1c4098633cc37f8d4d36a6959cc3c2ad5a5e4385e7272b5594a859de47fab459bb65f41)
(br 142
(batch 6 7 10 0x2ac9913b558fa8f2b413761bfe9a0b22ad0336db6aa2b6b21dea29b12633d3780867c050fa89371ac2b459964ee35db6732f03b95e510553c85121e633e9653626e931fe3e9054eb1)
(batch 7 6 11 0xa3a5e1b6b36d25f3725e2741753f43db6971b11b28aaa0f72b18f8da1edb0f04dd2dd6043d4d561569b52d2e3630c294daab50c20d0eb713b9b81f536b15bc6e061c2ad0939e5675b11bacc042b6964a85450a94514a2d2eb220781a089f0795583ca7cd2ad1cd362e13eb31414db0e0f25)))))
(br 85
(br 135
(br 88
(batch 6 7 8 0x2747f0489950a4d53aef07b2052e43a6c3892213e8f43a9c1fcb4964de23d0a17c77944ea12d4dea22573526f2db4964f21699a8cf4d964e2ad)
(br 67
(batch 7 8 9 0x14a908466d071429039ea3c23e8f3687f08fd4c8659528969653a9b1369189f04136c6d1e2db0928649d1f35a5903041529b47796642ad1030acd3de6ef0f24ea6d8e3bd160ae2d07128ab4779d53ea1)
(batch 7 7 10 0x18e204229b04f89a850caa54d964568c748c9a2372b12b4284c9d4835531acc3686dac88337a843bdda49d5a2849bc6d8e2b5234b842a6cc084db1ea211f37b4ab63a26a2ced2a11361366d50a9448ed226d594049a2cd3716629d377d8ea167a26c1108510a9f4d9643292314f1d42841c9d5ab3177419234f4da33c4d8ea4f99c08a6d52a9dda104571067556a864279)))
(br 145
(br 89
(batch 6 6 8 0x1de5891d9ea1477848d0d62ad1e629d630914e5bc0c928e63bc9a25a990e6851de25cd248ab4f317)
(batch 7 7 11 0x484a0c7c3c843a7c4589f8d94c90964af1509758a3e12e630ef14b4323a2ca645d212cb8c4f9213c84727d0e8312238cc64f9ac818ad438ef0ef2ca1d4a22e5722f3d0419b62e6711f41c0cf2a123a53c8f90e85056c866e630e643adc56a3a8fb86062846309a8124e28516475028524ead8a93507156ac44dd2756c8612a7))
(br 150
(batch 7 6 10 0x2b562e315a52d2b4dc6c0ff90ab4f23ac3cd4aa9c863e11fa9a1c26eaa23e4b56c86370103aa7a875291b0e2b156c54909210d6e3778e314af39389ba82eb08724f4fa9b8e3f091422b50e11ead58890bbc5b92177a845687f58acce623c10e7977a845685958acd3f17)
(br 155
(br 88
(batch 6 6 10 0x206425e64f922a70fe1fcca9b0734291b0e226a38c251542d547a40c8ad548191b4762f692891b236ed1361ac0c81bfc81c54f2ad)
(batch 7 9 11 0x7fd9c9381445285b3ab4215371f28428606132472848e88f914da9b4290333d5b550a1818eb9384c91c2066d41a6c8b86d81a867aa523a8499e40c7f20621283b5a743482853257368c6859e9ac47c536370145e4a40447da47fa6e3a45c1269b2c8494cf5f41c0c2bb1d808ad8ac9c8b91f45dd6cf908ed14e22eac9c45a2688f9214dc0dda850818de594d86d50a967a79))
(batch 7 8 10 0x13d06d9ea6d2514253d3318b31d5b1fa98a12768fa9e8523e95a967b2124e43852a849d8bfe168654ce392ab6431723e2967a4adda1d48bd6c50c7d5a3cd1f13656842bbcc72135871a7b1f1e7270f3939038fa9c8fa6a3ce4e8343c2447d5a40c818f393ab642166992967b15)))))
(br 80
(br 135
(batch 7 6 11 0x75a4c9504db3d5b5518e4ac84bad4e8f0c724c31e6624e428fa1d361ec9ab54b7116c779877a9c4393d3daddd615c9b61a944d879b1d3e1e6c70ce79b0d4a2141ee42eb09f9aa7af3538c70fe4d43d8fa6777b556679)
(br 145
(batch 7 6 11 0x2067710b3d07556a1c2648bb546b06b458ef1df73198b4355c63fd865757875a7cef5385710e5314e2ba0c2073d2e881bad0e7b04c8e33b9f43ba76128a9ad6f3f03ce121962a3b1ff35538a59d6af41c504a771c55de27c20a642640c4aec308339bce425d11f3fc75c0cee875ba9413eb39e827e4eaf10aa73880458a8ee4ea713eb33f879abc969254facc4fc1c38ca7528b34fc55de79)
(br 150
(br 91
(batch 6 6 9 0x21c3da74419171267b21d3a1748bbcc49a2e6d1368ba0245cda1748bbcd8e1d3ecfc4c87b08321c84ba1743b8fe651f50ea5)
(batch 7 7 11 0x23e23c8dd7ceec33543d93f270f38b83dbcd321aaf34fbbc1e6993ea6c8a9361d49d1266d759590f3459e53ead116424184974757841abd3e22c19c458ea2f79abc3cd5e9f1c88a825a36ef45829a1dc6c73f9071e715236c70993cb0d36a5075aa89911b57a7c4f8744f9fc3ea6cf2b3))
(batch 7 7 10 0x9938c4ab0c75845dd6cf4986b35c8d89b0832e9e642f34fab44a8ed33e4e254f34f8fea71177994e0b6794f9092bc9f7790331c8a93e63899619e536a507d4989b528a73ac3ba4c3e89596d061f52614e9913e29ce6851e68352c84ba47d1511571cbc9592b3e94190cfcd6b7))))
(br 75
(br 135
(batch 7 6 10 0xb70d216f210f2696ac8c538810a79db1dae2c56629cb714e6bbfcd545829666874dc18c8658857e6715474c2ff4dc0c4e831cf52a254998953f98d4a12aa512a4749698c8ec0c5ae6b2b4eac5361fc4dc0d2b59b0c4d84d26c9089959b55de31c4558e2dd16b312d24a6c598588ef45acd8f59a1826623aca6c3db563e2545694e8b10220d2a13b1d58a6e6ef3)
(br 145
(batch 7 7 9 0x41c41e7b2113f778c39bc5425a996a96e27ab313d59cb4355321be43077788194ac30915891761acd2b4b11f1624dde68b13d3db8d4e27c2d98c8fa9c9e89ec862eef59cec30c61dfd2a30cad388b2c2429e125a48fe84e3039a86b5b8af45414f3d8ab8ddf2b)
(batch 7 8 9 0x5bc5c20eb14d8b708e98d370707d8e91d5883ec7536ff95b0c2dc95c263e30d75485157f859cec6196f2b8bb8c9095528751979378f93b16faed0c33e761ae5d2568f2b8489e852a553d8fb8e2a22c63ab455e968f8b795ace2ef3)))
(br 60
(br 89
(batch 6 7 8 0x2044a8254ff2b47b0c2b6424d4818e8b113ead0c383a565b1b0931224996562c70baab72130caa1012abbc7d4c87f0fe2d03d9fc9a5f1f52ad5)
(batch 7 8 10 0x8e87d61a4c25b519b8cf0c6c370a6c90a3a2026110c33a644b66ef361875a6c2551650437ccd36c36ba9428ea545841b1d3e13ec71d6cf4dab41edc211e7108fa79214adfee14593d454b289570c846b91d709c44fc053624e9a994a7b1c9ba6a5451f90c6de623c26d260d240a6d9f3713b127379092126f599ac6dd6a7))
(batch 6 8 10 0x850a732a945694a93059295aa9f0855390299033bbd321393e99c4985d26a154e27d5a29c26ef35392426dae595293c16e9b8184fab58e3ad216aa1c48c40a6d865683fcac3f8fa126672fb556695))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region16 : ClosedState 218 (0x2000000000000000000000014009002000100000000000000000000, 0x4000006121a00000000000000000000000) :=
(br 112
(br 78
(batch 7 7 10 0xd726220c9ccf6530712a20b33838c6cd49aa536d26e21c5d0b3919edaf3d81c7c5a60225b0111eb11a9374049b85180c144158e8f25282c1c971b05f4ac43c7c12d5e94a0cd64048b818b6ca63616a8346c6b86b41dd443881798599e656d510222d622056e7196c5c9687b9584f4d827a550624c9528e4ad5d9aa5ab14786d25a194989c5ae10a714daac55ac4f30f)
(br 62
(batch 7 7 10 0x6bc5c9ec5447e068dc1443892d350a31d16b1125838b0c962e41c8db1e0aa922a3288bcb4839079cc9502b51072c66e45e5a02298d1c95e46a945c1b48fd8e6f039eca41553e2149f168932e91b09b339bc9f2656643c63d4c83a1f550c72289baa99c24c6b638f56279)
(batch 7 8 12 0x87171a59d50f0af9b8b120aaf2a91520eb8a3c455ae1d43c28e6eb74291b11b83a1f3111b83c94b4ab3155a83bcdc272af4795412381a5d664e55ed59e90f4fc204b78babc40a0ab30798d90145cee11e51ce502b59697422e6b2380b4b28f2b84991f81a3e0a24b1743c929258dd350a1e401e95e56ab878791042c95cde2d20a1042b24a555a974479524550355cf52a6d)))
(br 91
(br 82
(batch 6 6 9 0x2143990c89286638c7a3bcc20c62224c2991feb688521a4a4f0672e8890853bcf46d10a7d3088913f3d0e3429b4870512e05f3d88fa367b3b9050ab1)
(br 148
(batch 7 7 10 0x21d2e671da45c4093c46e730536ad426d32a6881d2d3776a142b9053591722e2bd63379582f25a6b13d8fc1482dec4862e2660b437988189991a8dae12b35c5c79c15067d1e640c40de71f1fe40ea71b4d96d07b82c956610221e3e9b11f10323819edae9d)
(br 159
(br 182
(batch 6 6 8 0x20a8d841a7e2e5d0a3929411360de5551c950247c359af1796a7438d0220440a7cee132449dc5210e5d1173ba064a146f3256770da9b2f93741471c5d06b5)
(batch 7 6 9 0x11752c92a37052561af179ec8c485fe8d8b899cd78bcdc8193d1acee45c83718a312b91a1440d0545e4a9d6b91b0839595c8b91b3b8850ee7d58b8c3ce128a8778b9ae6f5f12382a2e45d0620b1b12182c5eb646c48d3b09273051af179291725a5d22e6bac4a322e2e91fab92d2473932c166f43))
(batch 6 7 9 0x8158cb4878f354e57152622043bad65a2260b1b025cba7b82909428416c6e32821760af3a18831dab512d40a76db1f07a2043ce3ea321d6a424505239ec150b55))))
(br 84
(br 148
(batch 6 6 10 0x12b2da8d93790c0c8d84389ca0cf73d0fa57e5b219196948c9ec84a39bc1c9e87551a5a1468125a875a92b10e4eb5e47170be48c96a74ea1f448e0f39418b6cd5e705)
(batch 7 7 10 0x2ac12f2b3da0b2d20a41479c065a414a39472da192d21f399ac7c41e5aa59391132d07b96a760b1b03aa1f2d7689ec14db5524626ca69239ac7e06484909d42435f95cb60e0d7b0a3647dd7250fb211593a9c609f799aebf2d8b8719ec41a0e6f24657d8e25b39329d44290718e6f24c8a27c953a9b448d1b9ca760b3f))
(br 77
(br 154
(batch 6 6 8 0xb10873caac05487ccd0220c87a1c9b85f164f2815590f59a742053a204856391b18e4f18e4c9e54a6d)
(br 161
(batch 7 6 10 0x41c96c3c87a0f2b055cdd0a1dd375ac6c41d0f4088712d878878db1d560792f94c51e368799d665aa7407255132458083bcdc8aa4a475887919c3c9943c8ce1e4ca1d077308ce3952893067809dc28a7d6a7d0ce19d3a13d8e24c3084b8c4f275528611129925a19e3690867264aa45093829456a6d)
(br 175
(batch 7 7 9 0x2c41633781c1c9981c4de8195c3c439621126759843aad8f1b10a15443a8c8396a775890728f1b08a4cc056619c09667219941ecc221431c9679338e54a7d0fa1ee021ac4511e3ba660612c909d44792e08f3d90d6b6d5286709e8531d566d21e41c90907a9c3e564948aa4337818672ccb126e852d636ed)
(batch 6 8 6 0xb50b46107587a0c2ae064b63609e63aad069d0531a8813a87192d6a46c8298e4f07b81901116314c9e54a6d))))
(br 154
(batch 6 8 9 0x4045d3693747d0196a544e6029d272988851b64240c8f9fe4ce1e8311f82a12e33c81545a429b481a62ed47aac87a124595e43c6b86aab4287b256af3a91f41425cc418e8f8d825a0a8f87e853ab1)
(batch 7 8 10 0x26f1b13195c3c47a0e8282ba3d5307a0512b2a72d47dfe1f4f1162430f4286bcb4459e4fa10f2ea3cb0a042e88f25a2d3a731da518952752e0ba4ccad172314608135a14da23e8dc244850b0f76841cb41cea71f10922dae415072922e589e53aab))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region17 : ClosedState 218 (0x2000000000000000000000014009002000000000000000000000000, 0x4000006121a00100000000000000000000) :=
(br 77
(br 90
(br 141
(batch 7 7 11 0x19a67147a19fe2434754e025b2ac19b2b21c4059a43dfe8e0544f26723d1e0f5f07196e862a74327ef38f824cce6f83c145468628ebfd0e729586f21d2a2aaa3a648287d3092b21ea73980c3c16f2b2582187d3b83db34dab72cd2c4ad622032d09f33c559a18e3a41c3c88fc18e60a41d1510196a2b4710758c76d24c40968f21c1c21a031d414ef37)
(br 129
(batch 7 7 9 0x49428a7d58ca4ab2963ce6e475fe454184fab11136d0fa23f3721b851f3f2564850f8388acfe6e25627c829b66e8f2adc20de8f093479948924a9f0da092935289b9dd6259b69e495a6e4949cc0494a0ae18f85892f4b8e82891f34ce61e9d)
(batch 7 6 11 0x474ab10f1f2ee1bc1f56267a9cdca38589571d242a1c566eff1c29095320e3e2548326f2d87c1c2dea6474cd2672926643d9a8f1629d838afcb457e5a2d0ee5895f20cb19984deaa8590c744ba670f7fcac2c66e4de2a20c99c163ee322a38438c5f2d11e51c04a88b72a227471a2442519680fd64ab90c163e1573323a5bd574311d8fcde1ef3)))
(br 85
(br 155
(batch 7 6 12 0x4496cdea923e9d09f124379950246c8dc1449448249bd3a04332ac423703afaa6679245290366912993f91c7f854b842148da653e7f2d88da641adc28513e15915358909aede7f8199c8791fc19152ef0fb48790f29d112a91622c48fac29d3c98c4e810d3a713c90a959e86f4ac8e962ff67a5c3363623e1c502cd8188791f25c6cafa8a23e7fa9c0d3a236af9e54ac7)
(batch 7 7 10 0x9b152be0867959e562c62a8dcb454e12455e64cd77043a758f538188906fa9c2410ec7a98cd79c065a4f42c6a75125a8d84e9bce28925a81b860b1f2422675309eccd1ba9dde3e5ad6f2869991d67adf674b91f096cce864142050f538fa74a1a02a56388f8854a89ec7efe4b44ea971f80ccdaf0f))
(br 130
(br 55
(batch 7 7 11 0x1246b0db3d1167111b0fe52dc31f4eacc9b92104f41c7cb5a9ae183844c7de607d259949b892994eb4b8182be2b3a89333c1c4b5aa06770cfccb378daa45043ca24258334ece4422a44b4db350936d30a9452e4a21e7d5b91d4cf224947d03da747dbeab791a98479f42547b38a75c2b1)
(batch 6 6 9 0xd541c83c749093348499c766f0f2ce3cc79dde86a58b11525ba26d71f04de5b3341c25c7d520da3352a0c4c896c3c70a6b1f4e89d0cd3ba4d621f487ac48f89d838254cc054a79))
(batch 7 7 11 0xb5d466707014ac76bccc58cadfe83c744ccb17fc544de0250509718a3cae0f1f1fe4751fa585296337a38b5d0c458a547717377991d0cdb5cb4a50752066e27a714eac66633ca686bd054a58bfe5626a4ea3a19b6b968cd7984b8ca9526ecd95aa42052aa5419312a68110a9d025d3a23318046974e98c3aa2e6eb10853182064285798850239b4fa7f4ca94f30f))))
(br 89
(br 90
(batch 7 6 11 0x21e2a74d43e2f2b236359dc9085d2c24f93a358b879c5c8a88925448e4a9f8bc6cb62744562e9f35917047478cd338d5574312b8d8998186912d4ea4c96a662e41d0356523080c7e068bd2d2a117a5c749889f92cb64249483ce49c93948cba9908dd0e4a45e5a7982b8449883a649e4b420a244b9f60a1f424a044045140a4d9a07b2b9566f15624a5d2aa9)
(br 85
(batch 7 7 12 0x82c7c4ba3633e570f22e4b889287050798bcf54a19ca510f95b3c41909109a0c5ccf2480ae471733d0c8190f2f8972c87919a8126cd53a7f16246d05095a787f132978fc0d3ae11e635420e7b6d09524a262e25c95c5e462466f31c335029716219c859e9fe1e23e75162650e14eb1c27a4152c5e0aa9)
(br 130
(batch 7 8 13 0x2130348c52e861c295a7a2c476868bbaca1a3e0529de972d23f3d0a533c561ac2488e4a96ebe202a513ab18ed0c87cd4fe40449ac4819434d6369d709e44e6362370111da5cf61e46d5b2d687a5aa0d2e3e6f29643e3e45dd615b20b548bb864683)
(batch 7 7 11 0x38c8ad1c588eb848eb80c7d0723e47e96534a92de571709d3c833aa60e092a913a794ac8c9191f4c44a90b3d7590363875952cd12b4e88230a55aa31c9f11f355d69713a202a52767a2746a93b010921d6d56693a95a191b1aa979a9fcf20cd5ba045284b33d020fe794ecac54b1c23f91a5890d2de628f437585bd4ccf95b55070f))))
(br 107
(br 84
(batch 6 6 8 0x48c4adfe14790cae0e3fc25cae4613a870e29587a5c4e89d4384b666ff14b175191714a9921e8b0992167a6b04d4ea1d06049418714590f1723e54e464b413c769d99c3d2aab)
(br 82
(batch 6 6 9 0x2428b11f9ccb45592d12f2b87a3c7fa1e8301d6568b3c871c0421e8ba19e421e8ba586120e6a6f828951fe254865b0f223c972b4b9fc23f011051204144c1506b7)
(batch 7 7 10 0x1165d26a243c9054188b9cd2a2566a153998714483787d2b0f70aac45c879ed3a0c69722f050c6ab4293726e9d0c624c499ae0a793e89aa149321e8f021c3dda13587b853aab1692765a3b42d9866a174fe275c208fb8e5b2b21eab31a5d2ab1)))
(br 68
(batch 6 7 9 0x22ea912d54a432313a484fe28a2566e2965b1754aac16e99358a94aad42dc5491d38aae3e294b7242243439bdc490c749b94199c062e09f9ba942a24fc82b7529bc5454a485323dad63705)
(batch 7 7 10 0x3dcacf322a11117529527d11f84896aa62f232124244065b433891754aac4f89f25c4f9de8625679c5d0154ad41c67226e778d830974a51c42a66609fa1c9637018b9430a539cd63f0514a5a8184fea508ba54e2b114aab12eb596810ab138aac4b5433fc5c5896a37c6e0a8f)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region18 : ClosedState 218 (0x2000000000000000000000014009008000000000000000000000000, 0x4000006123a00000000000000000000000) :=
(br 125
(br 85
(br 127
(batch 5 6 7 0x96d0ca1ccd2712d9d91509d41cb59a90c3c2459a50ca1ab49b99853b34c71b)
(br 135
(batch 7 6 10 0x46c286a10a1c781eb73309b46ea71f15a52896a37538f846aa44389f378509bce6ad27829d1aa50b69c4e64d4de18c5752ab4f32105f38842ced66538b583998d4e7126a599bd5ab109b10f3b548b31232737854acc4893a9b4088113a8323679106b394f3308d1384e54e4d2da719d854d06735353967c7e6acd)
(br 138
(batch 6 6 8 0x1073326650c6c8dd0c4a612528cd4d96b29687372f64ed0f1f282505ae4dcd79d881504a7ca5e727)
(br 132
(batch 7 6 11 0x2631b07fad8b1cd60a19b3505392de75b8d82851a08e5b6de8d06352a255b5f0cf56a0e43371539b8a0cec4dd0681a8c7c2b59a28e4241453a7c6695d90ab67613a832867129e529fc282811639bcd4f351020cd74f8294390ca5e727)
(batch 6 8 9 0x2b417fafab4e33b2ba50ea3372621214d87fb2cd66f1b03d921b5cd69e19a910634866aada9c7c9989b14335153519b8a99382b73725293d3d4249d4ef38d8a9a6619acfaaa463f05)))))
(br 88
(batch 7 6 11 0x14a84a3c99929a383ea3e4a98a9c8aa4e398909f4478854b8848e4f2ad4f951099a1e87157f827cfb5f29413740b5e4f0913f93c55e6a3079c6d073f8ff1073f9e409ce68da1a6a4a44de427f4d54e0b25f20e7113e799fca3cd5428b09bc853e0f64b43594ea979c6c26ea799c860a2b44b95c117358d9030ad81c86769f236234a6a8ed793bce12e326222b2da3a1e22a274af25938839fd9eb3)
(br 84
(batch 6 6 9 0x11b09d59840ace1ef32361432d1428f87a1c2430579882b8c9b43a94518f3878a3c3c4dd361ede7058d853c148dbfc28413667b6ab60614ef382cee429f)
(br 86
(br 79
(batch 7 7 10 0x1350da4694da1828537478dc549689b8dc3c8484ee4b09454e2a3137b58de083adcdd27039dad070f0ba3c85d4390f4db3e6a24f07237357f9591175d1ff6d1370f04ba793735879519374dc0c5e66a1f48b0f422e6e26e1e79ae93796c267721)
(batch 7 6 10 0x11b21ef3051c7d2584a1e49c23d070f7992d286669371b7fa1c26d4e22c49d47091439d947157988484da862a455e72543a941cc6b242794d88abfc66a3c41cfeb310f484f212e7166a6cea2443fe6a7111a8f0ff0ffa1cce2a4548fd4c13e3f35242ff87a6d0ecf))
(batch 5 7 7 0x43c988829fc82c95029d092d1e4e10592c9cfea513626c4d9d54228f0f1254dc7d3acf)))))
(br 113
(br 130
(batch 7 7 11 0x9da6a7f1269b11749a8425e7f809bc2064311b47d1a614d88123e4ba6d3a1478fa6c24e9e0ee9b04dd6e726d9b84e6be2b80c6d42b7043966235271b50846c0c9091f1709cd54469274f09b1ae7f3750c6d3e47c8d52aa4b99038e83c95217c4ed4b1d0d96e3623a24e36a711bafa866e16e6f9288f12e871671b166479ee3eb1)
(batch 7 7 10 0x4544de771711622e136753cc853e117909ad522366b0d7211034da8d6e11742ab48b88bc24975685427e2f3358890cbc79a3f09022e5e8725e4bde69f5688fa8c8fa372f5bc5493a3e1aea9236b79bc5e5aa1))
(br 121
(br 89
(br 135
(batch 6 5 8 0x3dd7e762778ba3bbc1224d2594b5b8910934b4964177d6c25c939d85bbbd1649d57430f629d260fa411274b54ab15092d49c968ab93b350612dad927a3bbcf34f)
(batch 7 7 9 0xef92a4f0923614a8b97c5451eb656e4b172028ba5c92a8650d15040a759b09939012971722e58880aa480a759b2796aac8d89346eb612154cbc8491daf88eceefe4749dd96cf279292f2d72725e2c7394b64f1d14a24e7fbd87f499270762fadd424b4276731d55c6e9f05))
(br 83
(batch 7 7 11 0x23438a7e6e27cf28b10f46849c6c20c9f0f6a81a66e8d1ec82a0d3ea908d8490924e8ed3c4ecd611d28a7c8ea5d2645cde0a2348eccc22e3b370793e8793d87945cc61eb10aa88d27cdd4a5044682fa36aa4a4424849aebf35a8cdd5a133a7885a6cc45364e4a60687cdd6204b1a53b3508ed3e36939fc4f89f9ba360aab)
(br 107
(batch 7 7 9 0x22e8b11545d169f096c5d42a922e20aa192884a8493c166e24f1d11a7d22a24f1552cb6a14988ec9c499f4f6b105f4e9128a8cd282cdd0c20d9b6b84921121a5a0e0a49494a34a592798cb49984ea0c13d46895488e82fd465b4b46cde2eab)
(br 80
(batch 7 7 11 0x8d1218b9ac45d462dc5b9ce42ad0fa40d1735aa48b90f8290316b93c242dd4717948451024b08b9fcbe750cf5f3caac8a89322e1e22ea3122a922e45852ccd26b19ba3c968a997890ac40ae2b6872955c9c4d5571b8485b91b55cb62a25a7308b96a954b2c45895b559e410637aacf258cdca689116e6743963310b14991615c96b36872433515a49cf34d55d0e1eef)
(batch 6 6 7 0x34a951711e3c8870873ce1d2f45c3c3c893c3d9a42490c0d17238a1c245de430328717358404bf4311546c6c5892d11b372cc3ddeab)))))
(br 129
(br 130
(batch 7 8 11 0x14d162d71259d91d1ad4e5491d54c2053f3b46d564844993b8e852cecab8dd4449a362769ca763ae104753a4b49956a959d3c6b8d7a58a526acf25e39add660874baa44765eb74d9534941076ba78b1a6c5089d2859e83a9cd44d4a0d550626acf538874dccd571f13e4cd2624c38526a11422853e9b5489323eaf840a948d91b36a844a522cda3a6d6e024cda911cea6832aaa9a9c19b21a9a6d5737)
(br 135
(batch 7 7 11 0x1ecb726e166a916679038b5e8629d5259cecb62a441accf6931352dc11d4e3e485171353c83859e79b5c7d42454485433b4dc384e61235367c7d4e2873114d66aa566ab2dab79315b8ad214cd8a93b05f0bead55a0d2f8e827a144d5061c47311a42a949f511262955621c9da7c8f94a4eeeaab569e6429b)
(batch 7 7 12 0x2b4b70fa14b21568a35ba6c4d86acbca3548359f42db5d62931258a82b54f4f29e3fce64299a2e296286ae830b780c5c62cbd87904dbc2599a334878f80821cb75089b2ab215690d061e448a02cd53d4e3e23e28c8e54d2911a5197735c862e31721afa0ca192123e4884f234e7532421c4f31741a849a883a9a9c8a827b17210569226766adea64cc56855509e46b0a990a36cdafa6e6eab)))
(br 85
(br 130
(batch 5 7 9 0x2762c615943b86a7338fa6ca9a9c102a96687b11f4da04562de3ab3)
(batch 7 8 11 0x7f1acafa6c53053a459a2029b8ea4c8bccc29eb30b3589fc569b62a7f8cd1213cc741124393325c7d3623f4b335675380cb421ca6509213bc7f94d4e29442aa42bf43279652b6427905319c3fefe5fa184d6664b52121921bfd4e3e87262b28acccd439c82cced3ecd4d8a7139a788c4059a47c9e9b26a4b562334a788c47c9e9ba987c9a9554d5621235f272246bf53668d5670f))
(batch 7 9 10 0x9d93c041633b49c1c4d53a09b31a4d17528ef5887f06f3fa945384d859a3c054a7b05964b3b8394729e9e93829e44e56e275074989d22cbe84befa9d2985364ae12ea4c97ac61269193ade0a2248b101a9880a24aeb70ea43dde0fa9b80a4e5aa1))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region19 : ClosedState 218 (0x2000000000000000000000014009040000000000000000000000000, 0x400000612ba00000000000000000000000) :=
(br 89
(br 85
(br 65
(batch 7 7 11 0xa1849e9f232871f8285b8b7a7c8c254d211e4e9feff278492902adae4f4123e24517238abcc3f94548479c24a7c164efb2528a829e575791858d23232a4b78fc0c23c95348b7548fb2424867a49d2da6d7c2456ef313d538913f95323be83fa9cb702699d2a0fe0d96523233eea70f)
(br 43
(batch 6 7 8 0x454a0c5c8b91748dd43c8499e6121ed6ea70298488a1ed520f6a9909152a522952825043f8f3758f9532bb172575f07f5b98e4f01)
(br 32
(batch 7 6 11 0x10312f4312221ea71bcf21bc4a9e4472a8a73fc9c8087b4a88122e2ea9087ce50219522b7056c0c81bae2e08f2fc5c2152224d9e3ba187b2444e56a815488102699d0a2630f214ca915bdd406598a4454a562e048ce6916ba9c5e6562829e8533531952958792d4ec4c683170959c8915bc3e035f)
(batch 7 7 12 0x868ba748789d24a041ee1e035399455a911221e46587a9c8793603c8f64587cc52295048d4e368b8aa9645b92dc7a369589ee462e0814dd66764d87c0498a3e13a5697c1174e8d4652f8ee8646c4b6cf4303cb5e8640c7d361947b2055211f809a454a0421e504d2735682132a456e27421e7b0da04878399455a912a61e4ce2d4ad4782d442812cc043d89b102433392767a5448a1e3ca9ebe2b))))
(br 90
(batch 7 6 9 0x45c87d3c81d0c43c8798d0224c519454aa0494955e60f6a30f61f75321502953fb3c42883254c2408969028ad151e1e4988409ce46969844852d30a6c4995f4797d534ef408812b72d8288191c9e369f)
(br 125
(batch 7 8 10 0x24f0912a49e630f12a25454c1e63230a98790f1fca930a4c22c41e5a658dac210579a244150791d8417d1fb088344d053a24c4d61e84d052a810f33b91556cbe12254a4d4eb123e848d58789509d3561f353f91f43c96a3e90c1d36cf)
(br 130
(batch 7 6 10 0x1f42247d24a043cd390cb2140b543790f50d3e1434f8eb5ba25aa0f33f8b2790891f69e27e8283408adc6c2de372d25a2dde74180a748fa06282794f929093a072394a0d6e9114e17c8196526e363ce4646e6b613c89741cdeb1)
(br 135
(batch 7 7 11 0x50c9ccf50707f548eb4e8a914eeb3b8a925b544a93a12c9889b3bc6d3e1df3109d2cd4c9a88f11f7f1367798c6d624ac95a7444a024e8ef17c9a867165939ecfe26af3779052b416a9e433e561d44f92e891014f9e4258f6282513c86340a74184ea1be6a3adde26aeb31a544ae423cc96a4cb798aa5aa83)
(batch 6 7 8 0x16e5b68b1722a53440adc9d93a56bbe2eeb12f84a2a2da6acacef8bbcc5b9de2dc40a7440a56122c477a7e0e0b6aba7c9ea5a13f2d9dbbe2f23))))))
(br 87
(br 125
(batch 7 8 10 0x26c49849d3a716b937091216bc145393513a3a89540d45362a69b8a905234ad03bd4e6e20e9540a6e42cf2464d412a5793a36121025366f278a824353388d7849530cf5f8a91595cdd36ab07320e59038a052ef34d92341459537210f3a6c5449e12772a5aeb1)
(batch 7 7 12 0x4689ca045bcdd36ab0934c9176a84ae2ed54591f22f2b084a0e57232564862a1e602b55688fc5480aac5b9562ac51d6a103414eade3e4ae1246c8f2ac94a5e2b2d11ba389e4cece2de7f054d8264f641ca445652426469720245d3222a7913646a052a47c4ac5c8bdbc45ca65a4244f62e456c29591aac26e3e48c55c7d3252d2325b1f4ec15aef3))
(br 88
(br 83
(batch 7 7 11 0x1364d60a1ae65117230f30f4684da7d6b03242828718790510f98ad53e11b1541516eb05121e4d3c91b4d51647c48e3f0326aba88d81a370f31aac416461c4918d88733c7fa8c1ce3643dfe933b89327aa680f47156c7c12671a9c3cf2ab01396d0e4bca8cc526544a6cc41e55b3555c6cc60c6710c6ab1358da2a7920e29a83cc6368aa4516fb)
(br 77
(br 135
(batch 6 6 8 0x9310f030814ddd72f0ee3184b9cdd64dde6cf2424f92631839ad5e64de06b7079d0c54b5eb629b4307154a666eab)
(batch 7 7 10 0xab4bc978779bbec25d9e9b849cdc9bb5df70525e2ac9495455a666f0302b66f537dc1c18d5a29a908b72a5333781867bee0e15737122fb04ccde42121b0a6652f382c7c535218f84faae06156f39689bb3c4cec25598c5552d38a05f7152068f91a27cf313779c143bc0d6a206a90e24fcdd571b))
(batch 7 8 9 0x7d831bee2a8ba8c8a9378b84fc5c49c3dd64d449c3c31c55f6ab0a91322664729469214f93725a0c7157d92d099798813bdd72991a35467d03b88abfce227518f227c96a8c8b25a87867a3e2aeb10918d46fb4b887a3c25ca61d51747a2c8b842c8c22c82fb0ea8d9f76d3898d56ad)))
(br 90
(br 83
(batch 7 7 10 0x21e18546225068d0da20cc25184dc3c26e6e989b451aa5d6b70f2236456570101cca30f8dcc5d69f2064c52187927028a6e6f033ee2a40ca393128f3775adc15d059b93175a7e369311a11b1b90843e625104552b3749c04f2ab)
(batch 7 8 10 0x9f22eeb0eb4989f132933f88dbbc27ce6832063adde935b8870f334a7d46085909a44187f368a0cb44198c7f3ca6556ad24221c4d11a2360236843c39c06365131a24878858087d28a85328471f48d0c699399856e0922630f289b48a8f32771b8091b27cb6c7d0e7907b3682166e4d28a65569b))
(br 86
(batch 7 7 11 0x26cf304dc063e22e2e3be4687831c3c87926ef75a5c488ff45d15268456529107f9ba624c4a2252514888b116514cd5422d3220c8b48d04da1fc9693242899419a4131539cc832891547ca791822cda4c50a51a0a4420e5a4047fa368b22a839c8489cc83107231072da19c4c6ab)
(br 77
(batch 7 8 11 0x8112e1af0140c3c828818181651a55a06362b23622a53607418f8a8ca411a799f66e51e862ab1f94c6e0a1e6651e6b181d9b4c6ab2741570117b50cda50ebf059cc6e1e91039c0d061cc87a0c20cbd9ce0610b2187835d548d8dcdc09c96b5de611341122584fb2981c7e0a23421e4fa99cc47d05429355699)
(batch 7 9 10 0x45a648fa6e9d0a34e840a8e468d0f62643ad47231321468191ca51a7d1057982bc3cf35584a44597594a060af304298e1e79aad321222bc3c87c0d5283137829032071b146415d72316132854d84245167d91ca51a0fe631c40acfe0a27f388369fcc69909333854ce71b0653f8b3cace6638fa4556a7)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region20 : ClosedState 218 (0x2000000000000000000000014009000000000000000000000000000, 0x400000616ba00000000000000000000000) :=
(br 103
(br 89
(br 125
(batch 7 6 10 0x47c4be4b0925612b48a75070f20e28e9dcb455c861e43c87d1e6a7f21e2572f25f059290512d4e99490a775f016a0423db65a1322c9bcca1314ec3d213ca560e9b25e242790a12b6529128e5466a1636394a763e03da767a90a5b1f828a9cac4ea529cc7c5a92995c860ee1)
(br 121
(batch 6 6 9 0x2530925f152064565ab52422763a23a12a8f9296f4b9389d0f64dca496a8626d42d58fc14a19438e853c9c1e64e690c6286286435b3f97dab0f)
(batch 7 8 11 0x11d12a15ed52d21ab57709e54213a4acc4a297d572d09b6a83e9fca39214068b4b5ac1c42536254508349e4f7271093ca6d020fea5c9c939a49b5583e94d4ca1498879348632fa75ab0f1298b8174f648497070fe9da53177088384ae629d2f9e5351216a87919d57431062ace6b7878771438ec3c24aaba1c5c8e91d13b3516b52d3b3d8f88fcf62ee105f354849f5424bc47697254eade0b03)))
(br 88
(br 77
(br 125
(br 121
(batch 5 6 6 0x2348b22a6322a2748a98e8e4b21e22a73a19094a55e48450c96be81)
(batch 7 7 11 0x7fc5445c1c90a2a4944fabe0f33087d4d3a4587110e83ab403937ab49e9105a8a8470962d26e3187a5e66630ee0929fc8f473a95d4951526a8ac3d221bc8f25437a443b9fd5a1479bc550725a9bc3e862b415b1555cdc25e2b4726a8a89796c3e664cc3f837cde0f0924a9692d8284bdb6131f23e27c51e87679bc549e89a88e8398e3e1dd912cf3796c3ec673))
(batch 6 7 8 0x485421219ba86570924211b21a392d5ec4ce6e0c6b7329ce3f0523a103432de6f0f26e23515958a1cdc4dd03098f8b716f4326e4749a4dcab0a9431164ccdea6730631328b9bbce1eeb))
(br 80
(batch 6 6 8 0x7dc544f8b73ec0c8a88fc152993bcc27df64550f708870fa9fa1a2c568be539157d83ed1e7095606ab02533f82c7c8f92784cdd02a3)
(batch 7 6 10 0x13a9f04798e6e1157d98d22971d6a305f0551fcc7377590f0c7090638491c0de634887f18c46a54e6977daac9591f1cd562ac47d574f8290518c879ec97a1e8b799274244764f0524e3cd1a22d6f0f7588b09f428790ae4aa155a730795698c4a43d798915589145a344f9212430f45b85f6a7)))
(br 90
(br 80
(batch 7 6 10 0x3cc4f93320a25e071f25696c3dc24149f13e7f05f23e95ca502b7799d68320e82870c1e9649d034549bc3de616f3775887a742b64287d2c87b85f6931fe3cd261c25f3d870a034b23e5bbac4163e1946b5bbcd02a3)
(br 83
(batch 6 6 8 0x4e63eab23a2ae3f051278e91f1ee0a4de1ef323a49e2a202958791d8286d45482c3d6eeb0568c56d9090543c83a0b21a888fc142b6430f04f8e4909e50a9321e4cd1f8288d90a0dc2fb)
(br 60
(batch 5 8 7 0x10111d8089f31a0c4f887a7e6220cc6eb09f518fb559fc3ed562ac2ae3b5102ac72eba8cb6028d)
(batch 7 8 10 0x2543ace6510972ba27df7214189d1314551e95499741fd560eefb1154aa3d266d02a9cc8a16e553189310e63288f315624c43a06630e683cb51afb90855d2c96a3ef3256eb80a24818934389ba1e7dd448207341bcc18907a88931563146bee422ac4988355d2c55a42042ca6429383895a5f3127624ea72187bedc269))))
(batch 7 7 9 0xab156a123ea715605f52c46d0d571f50c1441443c3d364ac4ec3d5a21f5f5348184dc7e0b291064d9b48284ec1449e0b3f9b92b22b2d1279084dd863f0594a0542f3142212a10875691d21d3b0f4d90f10f9baac21d0a43d3a24cee2ac84a449d36a854eeb))))
(br 80
(br 82
(batch 5 7 8 0xb30b39ebb4571667f11746abc919d64a5661cc9eace425d21e45ece1072d4088bcb4ee87)
(br 148
(batch 7 8 10 0x48c26e5e919dc91acd1b2468dc8420e8e958832066f13f23a3471cb49ec8d52256e328cee11b959466f08510a839197567170fa1f50648c4882887506612755229f1b11b230e3759038f89d8da4403e8d81a0cef05)
(batch 7 8 10 0x10302cebb3d81c149592d75c3c8290f988102e32ea0e5b17202599314b4ba15444cb60b1b10f10f96bb4ca21f2d56d544152547d3645c46d2646d3705758909748d90648d1f13eaf9f4f62731b0c0ce636334dc15c626c8b90520b438fc0c8bbad473f)))
(br 86
(batch 6 7 8 0x1d70f08bbacd69710640c834688d11aa90b32ea5cd22344988d7589771974458af4693ce32122e12da1bae1e22c2c883226821c42762e51969b55687)
(batch 7 8 12 0x20a6d10643a34448ed42acc8790f1224e5130546a9c28d5638c2450eab5382250aab4d845aad66a504c62e1ae46eb4f8a3203050ab46e022ad223ad3f5f15824683053690528d1f1053184e6470536aad4e2ac8290581c7c0dae3122772aca2a5a8d82c6d362829ec0412c809ad120812f974349ac9a9720282aad669d))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region21 : ClosedState 218 (0x2000000000000000000000110009400004000000000000000000000, 0x4004006100000000000000000000000000) :=
(br 138
(br 127
(batch 6 6 7 0x21e8daec5a8c65d89b2666310ea712f45a8d92e30c7334519355dcf66618f4115d5193f5dcf64efb)
(br 102
(br 160
(batch 7 6 10 0xba1b57e20c6b0e45188b1c9746563a4427cea24efb0ef7dcfc2fcda175671b0e8a34cc47926bf051c9eca4beea22c62c92aa242acb653455d0cc65c48fa86415986320c872368b23c64a7c5b9f69b2a89717e47c9c266c95596e9b11e3ed570f04cc76c92dd5647d1b156f359d0c7279)
(batch 7 8 11 0x7117e0ab47acc43eb28b8fba3cacf21170312b59c3c9392759beed22ac4cea645bed933d0fbb48b7145121477db1d23390fb3e92b22d222d2ab12b59bec4ac5b92b23d6639b4c3cf206f459442deb28928626e5613655ac9e5934d))
(batch 7 7 11 0x93598935fcdc57de6c9121ac9219a83cbec3ce3f35b68f325699bee7a29c95c3d76a505dd866a21ca7d0487cbc79c871a2acaca8c505f61127959aec2ec43da61eb79e85bcf424abf26ac77dd642b2555f91b0a7a1a3f6b2dcc621c6f2d255c6d8f414882ce36bf16e5fcdc51b255f27)))
(br 146
(br 112
(batch 6 6 8 0x11b3ec24e7e3285d272392175d3aad48d90b47c22637417d96abb2362ae6eb71173ec2626da5c2e4e15f2bf27c8d04ace0636bf)
(br 147
(batch 7 6 11 0x8f0c95188f5da1c64887236c934a4c1e5760895dbec49b24aa2de7a0f2bb1924787d98c51b24873c879508f49c965a08a0bece655c6a943c88de15f61dd6e2168710ea323646e6e216a37daad8e23671a1c8d88bb8cdaab08dbecab36a4d7e91)
(batch 6 7 9 0x2d4bb2361c53549afc8590b90a36c903498c635465564a94062915d91b236f3565412a863ce6da26ef3067d1e72fb0c971c1c2ed6a28f397dc2c2869a7d885d649ddb6725654d90c6d3731)))
(br 154
(br 143
(batch 6 6 10 0xc6b24af21e43d76121419a592485373110e51855c2d8e2340e487369e40f5214aa6576216ab156bf141be96b30b411413c9b6b2bb4893757c9c2656a244388fb97a1d7643c4cad60feab87bed7ee1)
(batch 7 6 10 0x1764c5925f8b5a444fd76146ab29e9faec51a62c7529515ac9faecbf8a3adb1d22fb93c2c1e43ca2d564ed762fc55aedc22edfe3fd039083857efb05fabf6b7daac2944c431cf4aa91a8aec5dace4f0f))
(br 158
(batch 7 7 10 0x18c2ce72167691666f97bec5d852ced663fc49cf27fd047fd4e9624ea5176ff37cac648e3a98e3a385f8e2cd8189da9452acc66c0e1f2121e50c66a74af9386324e5f8ff0ff3c9be1f2b5d86697f3b818bf18c3f8795d8250f2a364a944dc18d3eb764bfdc6504bb090a2d5628cab93b25e717)
(br 144
(batch 5 6 6 0xcd206237317988bbcd03a5b2424cd2324da2edff0f)
(br 152
(batch 7 8 11 0x31cc94d8b770ccc07563a85f73927207555ccd3966c5c8585d9ddc242e2e2fc2deeacd176ff95c3c499762a6327022acc6b76681544e8775b94682891a55114339708bb08728aac7d8274eac743a84288871458e0c60c615c0944fa031a1c6389df69d34b25371b)
(batch 6 7 10 0xb3166cd0ff87a6f17187878286b2e1b990f3eeda1670f15f63beeb62ecab0ee63a869e0eaab0ab5b87d59b866f1b010bbe9bd0ebb0a13e8d2b7708b3216b70b744d059b1f)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region22 : ClosedState 218 (0x2000000000000000000000110009400000000000000000000000000, 0x4004006100004000000000000000000000) :=
(br 95
(br 102
(br 74
(batch 7 8 11 0x2ca76eb0f11224833dd48baa8546a6ab2cc6f1b10b3090f2068598451a051a2779564c8442cf78b9173021375339d7cb307338a9e3624c858ea6116681042e5f5523a3442eaa1cca722b264210b98c6c539662ce072f08d8d93185c9e234524e167032072b888ab40c1a586b38b8c3071a8c0e433d)
(br 72
(batch 6 7 8 0x71116891414153a1649332a6c49a9c8da4e46d4d98898c6c8aa0d1649ca6c548dcc4daab24e2ab3f47e06a3)
(batch 7 7 10 0x11d16a714e57a6c909f618c8381a8c859025551209b59c6c40c860a031a34959614d9351225c5940d1407997a6e0614e931662ccf29b8dd062ab51f6144ba95446d75599351229e53e072f0e25049b278880b7318d4a2890925187bc5c538cb946831b448e345988b749c2cca2ade06141a8a770395c445b9276194181c5e7a9d)))
(br 97
(br 78
(batch 7 6 10 0x8f93d05598d0b2bcd6570f26a26b6d2a2915589aa04a0a454226a85c3c51c7c9b937aec96b245ca0a562de6f25a2c0c88a56514a09ce4a29ea5a2c4dd34a8937a284aa47023798c6c0ff4156e2e13759d14a2a2e4c4b4c96837d8d90545e16071559cc8f21e2bc8f8bcf65727)
(batch 6 7 8 0x70ad2a113250a5424f1722f0321e22d15378975bcad425d08fcd5322062589132a655645c47eb30312724f4b9ac2d6a26a1ad772369570a64384954caae9a6d))
(br 112
(batch 5 7 7 0x146815062a8d1174a8fb2e8fb117154f51aa11168a8ab11b55aba933688b25621727519bd1a99)
(br 87
(batch 7 7 9 0x1110e7258da7445e2a1270b20a85b8e425b404b37a2dc6a18da3428a815983bd3b11718a0c5488941929051418bc96fa9d8d81ec5748e9dada8c92c16172705e45d661268d087648aa96526ab2ce361ac92d8c23c9593a8e161ef1124f0b0f788a1617046dde939b88da7488d16825907ba75159bcd5c73b)
(batch 7 8 10 0x4546d08590bacc94daab07746a8446951558aeaa28d32a648f92520b538d82342c9e4e2ab285261644ac44378ab36c949dcf5c651a742569a4d54e42d6a156499116046e20e59b68b6e064a0a7d7d56fba6c6d3a9b)))))
(br 83
(br 125
(br 96
(batch 5 6 6 0x21f3d21e951598792a24c529945660aab48c9c556368891b4452aff)
(batch 7 7 11 0x4f4f64aa9411e45cf4d24e94d1c443c4487cf52acd0a52360c6cf8fa6d9ac718e1c2ab1569d0951a556a566acc43dc247d1b1270f68943a942672f88a2aff6489896446c236567da298456565a28becbe620ff31a6e95d162a8966ad488895c3d155287fad44cd34da22a4567aa51058fb84446361748da56560a595c4418eee5064f159ebfd1abb))
(br 121
(batch 7 6 10 0x1210815a8af64d042ad9249d83371762bc2be4e9d64c9455941579c34d26e55a42506622764a2ac46abe9b1b0630f7272e82256abb0a157b2683151760e3595588dd3c5aa343246491d373b0e60c687b9c9d5f05)
(br 113
(batch 6 8 9 0x24c49a84ab0a35aa0abb25625eb58d85a9231b9385056b157fadc46d3a2d495aac83a6e2aebf2718224ac13e8f7b68bb0f788a2ac19eced4a5344ad6e4cc98c9e8b1105aa968216ea39bc55fec9)
(batch 7 7 11 0x6796b27095112b70ab1c431d067a9d66c3c8aa0e20c6d8793d15f64c1c2951a4d46081ed1a4198d4b3d2ec3e56bb047cffa998c50cc75f29b0f468cf29424d5e214529de8966ad5662ec5b8b714efa9d1253dd3a9b28a5b8594953aa52624c53a648c94a87110f430714ad5464d045c6be4a8429371138cde8a14132a9418d6e918a9211395b9642dd226582b35571b))))
(br 89
(br 102
(br 90
(batch 7 7 11 0x478af499f493898a7e368511b4f89f908933bcfa810a59c82ccc44bcce09320892679ca6e368912708f17d4fa04296e2892ccde8a27c709f47d8b6a6e36899c81fd36790c2ac24d0ea26831513e28646ecb391266311b9cb84fa13e46d37413c88abcc9711f8a86f8da6d1305)
(br 74
(batch 6 7 8 0x15661037dd4c30f01d2487b394844ea821126f12737cc5117dd14389173c917a087b1272f7d824c7a712564e5f7273be1f3d)
(batch 7 7 11 0x39879a26631b0b234aac49a827d88f10a4796441927257635d4f28987cf43c8830ab819fc05a899e9e61e23c5705593a2455935f71511f0a3758792b09d944fafb087a5cfa691061edf6899c8712b6558899892f88bee8a0a8aae072b127a0c5c3e8939ed124ae0e41c3e7a0df1b0adc6c47e5f7526d060a9d)))
(br 78
(batch 7 6 11 0x11b11b3ec8d9f77d93a949a9038b931283058db84c12362ad4a257170535134182c6dc2b722e50887cd45a6364ac8d852aacae8993c9445d5645e4e4ae1f3d3c8709e4236e13cd048d93595c3c49e560f73d87825e2e1566f8dcddc2a14a9391458dc9c719251459bc9d4d8dd060ac3)
(br 62
(br 182
(batch 5 7 7 0x256c307f5098e60bec46d1570849c958250d86b5070c565e4ee4b05)
(batch 7 6 12 0x30e0a991314d8c15793b1864dc5440e6e9dc94f2a11177089b1ed8222f37136f322ee361ad43ed2a1c2fb187054c8fb20a1fe36e1182af0be5ed55022dc31b67c14d6384c130d2a4d06f8d8c3908c320ae18a9e5434d21e1f6456c6e11e6af5088bb844ae1ea55b87f1054ba644acf224293295162555ea1618af0b72e9273c92b87b0d833d))
(batch 6 6 9 0xa515e38532295760794fabd823048790f379841c9e487dd450a0b4561a548288b1064595441cf625d8612f175bb85421fc4ae1eb7044c9cf222b277daed4a5d))))
(br 113
(br 97
(br 130
(batch 6 6 8 0x85c942bc4dd435d3ec84929079989d9bc6c42d562162709b8da7d6a0ff5f5bd3c8b94f09da6ccc4ecde3616a7d4de4345)
(batch 7 6 13 0x22e18c26d13258da7412a9d93a2a13226327449fe2eab236236f74d893c444ac5d5608b9ec5420d6f17262a6c6d433702dd3aa6a252514a2dd420e2ab11e3fa952b3d8b8a6c96361433d8a85a8a185c8450c6eaa2ac8bab29500bb4544cc62e29a50cc636f70f20b2a54a8a112a254c6a52e8529e53b3da089b22e45490c5c46ab1271fca126e7aa5117508a190ade6ec9))
(br 91
(batch 7 7 10 0x8d8da0aaf22eff22e7fa0482a2e4161606b9bd149fa6f058d9dc2be422629d535058d827e7aa505a9350635bfe2e590634953a16b411375ac9492a6f2752897c447bc5c13ac998d3497c55fe8922285846ad45053a1dd43058d90b1924fcf7283251934d4ec6e6244418e7a9093797c55fe9b)
(batch 7 8 11 0x8124e27c898ba748592b0fe42c5d150379652544a754aab26685a2a508fb4787d9228f9391511b31a4cab2548a956a157b047f89f117939f6a5055c5e4e24ea53f9367a27caf02ae4f179ea951a2ac22a8d4f849d1ac951bfc3fd32af4789ca2a4565eff1418aa951246c7fc1d36bb)))
(batch 7 8 12 0xc115e5ba3416ef7a2a4a9d0af608242cd2cad45155e8d057c96674b64c2c455466091b01651b2166abd92f3064a1d5628d6afb2365298257a545287126d8e31c55a9582092a0dc2cf5a88f8f39283e9ee42af11b4db1c123275588abcc858f390a6e8d57b04141a2bdcb21373185adddea1)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region23 : ClosedState 218 (0x2000000000000000000000510009040000000000000000000000000, 0x4004006500000000000000000000000000) :=
(br 101
(br 82
(batch 7 6 10 0x11a69184428b311b391ac6c34a04549864682a8d56a8f047e37534d846c8344ce5864b53959823cc7172ac42a6c968819cc2d6a5909f0f640a5cee2d51222444a2c4490247d06af10eab709532d42664be3f415aa15364d1361d44791719c1b39548a91532d22e43e5a20e6f8dce58665)
(batch 6 9 9 0x26ca0936770972ecb428ce44785994d021367926aac18cba3295e4b447b1d2624c4599586236af08dd555e4cca7cb43791baaa9f39639f53e12e26d8f3910226c4998cea204932768f329c556a9))
(br 83
(br 117
(batch 6 7 8 0x46e76b3242bf0f2454fa295124ecab59855c9c9993390a7f1b5bd0c2a4775a8ab598156b3b5a67272be5f95f35c6d6f37)
(batch 7 7 11 0x52a2424eb7a0893d0caca4f378e9e43693a2dd1a2742737311e2721ea6a527255459dae3ab72c8a5046a4e9e2d7338f89d2de873f0c605d26274b7a1dcccaab15e938b32acaa865498a1ad59e33d57398d943287370aba1ccd1f2c2a1a83278a81267d64956b518e64aa42cc08520a6ea6ab2c9610cb2f44a9642fb))
(br 89
(br 72
(batch 6 8 11 0xaaab34d1430ab1576b0aba5e249a49ebb37ac93b15d9d8ab2368593d0c9dd56a31d10a2fd1f49d1e4e8890be2acce2aee68526d048b90f93a3739)
(br 84
(batch 6 7 9 0x51e3f2d2420ba8f1a91b576aa7b11f9688d91b96b0c8dade9a45c37c6c45d2e052aa539cd0443d1f9689346c8da3c678933ad54f6711478f90f3d82eade4223c9721e4791baa9ee727d)
(batch 7 9 11 0x27e2a1d11e4f84b8494fce5c27d25a454fa27c8f90a9b269e4205462369b04dc6c925161a241e67b1789ba088b116299bc1a18c209bd0a23c7f3488a8a48a90c429a426c37a2c9a5a85a8bcd173b1d42a04b20c445c8ac7e83370f6384c71b0313990a19c106866309a7f08510a6d6a8f16e46ca68144a940de1bc558ae5b1bad820e9a5528693a2e23644ce40a46d1f0898da3eaf29936829d)))
(br 95
(batch 7 7 11 0x1411078ea2d464dc4dc6d8e9c556910839c443c5596e4738dd4ca30c96dd4ae855ceea228ab723f2dba9963a2bc32aac8d91b23646e5b7515ade829d09b14431add1210642d46b740ad428cba20d41438eb5b89d6189d861cdc5bcfe5a11b515872dba974ca23f512375523e9b89bb267647c8fd76ea0c32e9ef3b2d18601c75c4c84e2a9)
(batch 6 8 8 0x9112d85a6c4750a4753ac903cd1e89528938778fbcc2734f9392d8fc2d3aaf242455434487787921224ab2424866e318ef1f799611164daae16b7)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region24 : ClosedState 218 (0x2000000000000000040000110009040000000000000000000000000, 0x4404006500000000000000000000000000) :=
(br 86
(br 138
(br 8
(batch 7 7 12 0x2cac71e45f9e647d3f13655388694ab244b8d2063a0822d1f690c74175845d05e67909a54d2a7164aac18cf21e48d8c67d0633cd34a21d65944acc7694f44a711d6794badc9d8658af7d8e6d23ac5719618caa9d90e8209a630aa39859954fe8f0f277a54d2a5)
(br 36
(batch 7 7 9 0x9d87158e8e26d2fcadb43ab4262475add12163a9aace36511b1e67dd3c8d98e24e49d12c7b3d0ecb4103a9c68655c4a95759a3e7620c02b5b19255349d68212a18e649d4aa69a6de419eca3fd464ad2e12eb7c891b2376d4dc7984fd7e36b716646d6eef3989f2ae8f4f47d9478dcdeef71)
(batch 7 9 11 0x13b0e2a7d0c56e8e4dc2889be1cfb4739dc4a9cf41749e87dd3d43b291b27c7dd3eea554495b0c3c6e9e59e87651564f9437f82de368b0ea95a7dd4f3410e219efb4ac3cd6e5de4f6b07fd4ce72f1fe1f7535581935387a6c77433cda4318b710a7a26cab2fc52916b72369edc42955622d6f65a08a5086d231c6598e750972eadce224c75a5c558a54782ac62fb4bb1cd265)))
(br 90
(br 60
(batch 7 7 10 0x1f43e8635bb2431aac3f9562ccee8f04d8836555a54a087fa0c77a3e3a26c2e8a2959ccf3136b38d846f2365055bfe1e21c4a8b347d96374108f8e895a974116fa0d6c4ae8e28747b793716743a5d9637712485b88426cfa510a0acd1e41976fa9f)
(batch 7 6 10 0x2a22ddd624caf21618e36b7b29f424226e1e26c59a3e37653e87d19e65021a4cca24d51978c44992f7f88724c2cd276b8d924eaa914649824caaa92ca594c4ada419c893001b28b33789ee2493a831a4d6e0a8945d6770935b946630930c428ea66328df59289))
(br 82
(br 52
(batch 6 7 9 0x2eb430eba1d7c0688aab0fe11c3b1e8841e48f639945b92a0b3a1a4c3c9ccaa20c8f166931888da3c57a4c4991b47b248fa5de61cc09a3b3f8644a9e55611)
(br 60
(br 8
(batch 6 6 9 0x1e71f23f0b0156ca8b8ea17431570f097658675988786a550f30d4c6651b90c459fe166950c64a91f256ee655588fbdd0e57)
(br 16
(batch 6 7 9 0x531d1274dd561de577dc6c3176f2cc254ab75a084389c39b4c3c2368b63a1e166572be6f17c7a32cf32edf446d6e053559d4730e615d0e310f38ea2d8e65)
(batch 7 7 11 0x5442ad2b4123a2cc890be8b8dd0c2df430c72add6821fe6312e6fb4c3c4b89723a8b639941d56587807b1b31d050e1751d4594b4c50fb68598bb1d08b55c6ea22cc5710e21d12838f6fa13645c6d1f08b2badc2b91d45898c3c174eb1f4bb1cca31)))
(batch 6 8 10 0x599ce1e830a36391b0ea3147b244583b8f4520ae3cca0a3f952825072a25378842dcc9398c49a5047d8318e6a3648c4ab7d)))
(br 74
(br 178
(batch 6 5 7 0xab8dd04548a987a4c42df64fabc8d92785afc23e1e146cf24eab8589324eab01d5367995b3e36c9)
(batch 7 7 10 0x1562ac46790f247c6e1e4871090f23f41208a9086791a85fd0432526112a9a42563b104d22ace2043aac2269268b49c421693088933b9a6d6452a2504d2324053c81053e4324c3c92e4fabc3cafc422cc12b24e2751562bc648c9a3d041cc792a8ab3ed3a10e859a4221e4834d8d88d926b309b42d9e55b261f75))
(br 36
(batch 7 6 10 0x10ec708963cc54656d2619347322bbcfe430b18e759311566365c7423e6e8589db2c7daccde126b3156c94d839c2c4d89755bed8f0f11227c7d4d8578dca198d2610e678c9349cc4f8b32834b06489ebf874d9e51f1b)
(batch 7 7 9 0x5e52b27695c842fdd64ddfe2ac59d0e571d06213f6d3c8a0a3cb8dd6b633cbf1e62fdd6c92988f1cc4591e7955c6c0a2cfa398726eab9be760e413697319e6d2224971123f95642156b30ab63d0e830f0a9499561367912e42d466908b216977faad8e0869307149aad7e65))))))
(br 95
(br 74
(batch 7 6 10 0x27616a321e8f90f5165626c85abc8daa50e08daa4ae3ac47c6e8e59616711522828151c8dd16a20ae51dae174d3ab0c51457166f78d83eea74d29a08d1ad35ef1b15f8d8b37bc46a22373b236b8acb1193851cfc5191e16ab)
(batch 7 7 11 0x57a6c18e4e85a8c21c0f502c31464ad1b618b2863649ed56710e2a2934ea062832168b23642cd6c303faad750834d91b619d4e3550c310b55a36234532aa45192b558ab3892b1571b15218d6e21cb4a9e7514f34d05571132a742a4ea25c790a9624eaafa228132912102eb2168d89641a1d6e0a94566e15265ba975c2b5))
(br 89
(br 90
(batch 7 6 11 0x8d9079b88f1694fa043c936ea5d0ab43c3e8933ac6c9230ca50932a4ea154a99d5864944937095d4e763bdd70f14a54e57150af28ea896e4e14a894ece12c697c9ca627ddf1b40ce441847a6cf2126791064ac22d44fe814a895bcc79c9c26ca226cc240a7c184fe1028f54b3cfb11)
(br 74
(batch 6 7 10 0xeb0c307b98b3e9a204409241fc92c325618e36cf0e8e27914793888cdd9efb11f758a2a06562a2811d6ef4fa5c938a1d4d3b87a22204791c4a99588f90f4ac83430e226f1b43cf21241540d7d36ab)
(batch 7 7 11 0xab1367d318ab0ab4ddac8da8663a2812ec324a244b9567112e558118f461925122128e2ac464daa9d4126ab8d927888619c51e9d2a631c20622593c84de8ef323e222f32c9e42688db858944840bcc34964899c9bdf620440cec22d6e2053711053104d210fa9a6d022048b08f21f3b34cf44787f2be29a042a9b8893556a5)))
(br 101
(br 90
(batch 7 6 10 0x43ca342c5188e216973f8889e5367703c8989bc7544c6d366313651449c6c49bfceaa90a950cea21c2a4ca75ba87504793442891125488f11e8906a06721028f13622a50ca205523de56256f7418611064d18d36ab)
(batch 7 8 11 0x449e440a5c40a224babc0e6c74d861a3c1a20441abc46e9ec788aac2a90f4b83ea5d3e23c088c2cca773aa5d4a05332a6ca788fd4eaa229c4498933889311d36755590b4742570b88a3f6314a4452e1c5573357842e8a970651d4714baad86a9))
(batch 7 6 12 0x10b24ca53240d6648e2813a91b4e80e27579b251aaf13a52adc11a31a2672b510222a28c4e8125ca557a548584dc2d921113b994891f69b52852c7d375789b13aeb1e6c95b8445e6a913347e169b04589af352936b712a4ce2249c8b23f6f79a16af21e44431d06534f49b7992714a1ed2a9b75b2556d7)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region25 : ClosedState 218 (0x2000000000000000000000110009040000000000000000000000000, 0x40004404006500000000000000000000000000) :=
(br 138
(br 90
(br 156
(batch 5 8 7 0x11b4d98cb321eb709b59a944f8e1518ef2c2b1b856681)
(br 160
(batch 7 6 10 0x13f0a7a3945102b7afc6c46d6e2ad9623489095469e54f3308d4a84098d6e235c32f08d4a82af1a4dc9b9868b1b1b8f34fc27de6254b355c6cd72730a4483852a79468d42fd1a1e4b32fe4e24eac85fc9efa7912a26c4a8958de14f21d26812e815bafc9b8633ae4ea732c4403ac94488f13447974ad89fb08bb850ab1d7372cf4393d94f2ad)
(batch 6 7 13 0x155156aac841f44face1f72bcc895c28fbaca343196e89137599555fa068e46d37978891a9271f74f1860454a9854e26c8159cde2345)))
(br 86
(br 160
(br 42
(batch 6 6 8 0x1d6b313b5792763bec59a7c49dd65fadc13e835292a063bee4f650933689f5b8c51209b7dabc318eb4fadcf2c9)
(br 14
(batch 7 6 9 0xc724465891399e41a56e46d615d51213e8925e4ced2913cd3425c9f13e5197512251560ff2708f925374d64a548da6e4dca7c9df621c55d846aef64eea7598f93718e095afaae6e59e8727b291b16eb385b887bcd663f334beeaa5)
(batch 7 7 9 0x18c64a6efb0513a831b24d2af1666494a1cca69244f9446a16e5298cca58499d6c5fcdc208a5779cc59d0cea790af09f779d4529fcd21a432cda3f82a114885b9f69b2665b8b716f1b93aac4de4e8f9272cec647c3fe7b33bac3c5989b64897aa69b1d9272eb1bacd0cf239)))
(batch 7 7 11 0x3ec3ed8e7511e50dd71d0a2257632bcd20ea4aed2ab16626d56fb04a8ba3511e11cea23c522db4c3cf210e8923a959e428d0e154f29b0b4d0cb4cccf2b764d34ac865bfed22cc598bf28aac15eff3c8af14a95f62cc2cd6f4d027c6b69a6944a59b96d07155d64a99e653d537d831933a9aaeb39564cf4b690f349332c6578b7488b716eab38caed339))
(br 72
(br 95
(batch 6 6 8 0xeb28cb30e14a93651b0c29ca32e8d71368132adc4a9595144f657753889391650502650e24ad374d9d43293745a3622ab)
(batch 7 7 10 0x63853b1ccb3909b5982dd3673268a7b1ca79360a26353adccb1111b2dd4e0835b9344d8e27508bcac4dd04f29559cdc758b3978acce65612f144c6b72cec622eab2b218ceb206d7a68ab29c195ae9ba0adcac9694acacc7e9a23e9ba0accf30f24e46d964cc730e64d9954e3cca09e4cf04aebe754daad66fb))
(br 74
(batch 7 7 11 0x712669b0e249d33afbac4dbcc388790229e536737d850ce273024a6cf34153636a730c4d91133c99aadf6af083504e61562574d4199e1e3bdf65a49d8cf9789b95c3c55bec444a59588baae4f3d09dc7d275589dc7d2787d04f2b30937d8fb5188d94188c9d8607261126790e6504f2236c324e9a35126aa893bae7a71708fb1f72b26f1b09ba7b2b88a340c7413c86357c9c4ed27759378db8556bf)
(batch 7 7 11 0x3fc0ca8b81a9c12645bed4eaf1551f73d388810a7af9669a28a6508fa8d1e6388afc4185b9356611eb318665032a2d56b7348fb44855a6c22d56b30ab478c30fea7329a42bdf6890686badc398f2139a3bcdf6b32e840ce405aab167613c853abd1b3d28226d4e0d7afa6d8e618798207414d9e61ed75b9946388b116815b99643c81282ab5993622a5)))))
(br 142
(br 100
(batch 7 8 11 0x9f95a143ca3ca894a2d51e2dd16a70ad49afc8d91b4eb0c5b85ba8ca8aa57e17e63aa4b52954e2fc2bab2a6c4da96a229b31256b291752d4686ada593b4ac16e47a6d0c554cabf16e2dd36d7afc0c4e827a8393aadae256888a9aa9957e11e9b2940c69b5b8ff55a14136794c4aca942acda28a16cb371fe2ac51b28318f2ab52849b3c15cf2ab5ad2d5aeb)
(br 95
(batch 7 6 9 0x1172369312b15265a288da8b2b2bb315ab0c5483f922f7b392b4ec95d14eaab152126ab56891091268f448a348d9968a514205d6b7222c35acdc2248d3a846f122acea71328558ab469c44ee362ad1e46eea654896b55)
(batch 7 8 10 0x14a4dadceb23624c32a158ea70fe4e8914ac9b528a5122852692b1228538acc53d6e5a4f209b8db1c3a92b3cacecaad08d408c3449451533311154a943dd361ee9b9994351656ab3289b2256633c989fe7515d1fea93aa243f9564d91b2bb31157514f9e55a126165e6b706d428f208d67865224da8575a9c1854a0c246eaa852cacc3c959a58acbceba075678aec9cf35923731b2ab66eb5)))
(br 158
(br 139
(batch 7 6 9 0x4c4619662677556a94618a959a54909215992a4ae8b3712b6188d55903ba897c0cb488d2569d24e8f32d2e8abf02966698a4ead15e55b5de6c915b999fe49ca6a742ac8a7fdd52a1669d0b39ce14133afaae621972b7fdd54b0f)
(batch 7 8 11 0xc2a953916716e55d06c77525eaba762dddf370e6558ab2dd5a13e52d0cc365bfc20f3b9b85baac5056ead7fc9c5b8c9166854e8b315efb16e598b77fdd54a32414b335396628d7efba2881a7443d3ab30493c95e09baae07515f83d9156695156578b716eab5382aec70f054d4bb89661e7959a96571119211a950c2a513755e1c2fe76516a75181a1f21))
(br 136
(br 147
(batch 6 7 8 0x1370c646d5218c9b9f50256ebab526e2d56675a9c98a6e2cc4c6830b296adbad562830b2be52e62eb6495b2830b46d86bf)
(batch 7 9 11 0xc32ac5f8bf5bcc4619472a56a51d66156fb29e9e22e2ae9ecb998f752c4896acb13f0c955d3ebea70e2489521d471244a21c431cca910e685a546ebf9884ad0461e2cafcc416a9b1612eec2d66be4da0acc1f783678b310b419d81177139aacb3afa9e6f1b081b257e0af7da959640cbf17e2d6b3e048dddc2de0773af94ab39b95314ecf0c95f91b598fbb7d7e632f))
(br 144
(br 156
(batch 7 7 11 0x46c32d5e2ac61c7f99d52c70cf9babe36fb0fb3985b06865c2c7d99d0214c52bec599f6810f62cccb408c2e85522c337bd8a514c659668105d5987765a6e19efb0faa70e5b2ca45efa29c5e2a5377d99e36b5)
(br 166
(batch 5 7 7 0x2adf63ea542ad0b085cfdf6bf4a8af12b4aafd928d)
(batch 7 9 13 0x5445f855abd1a9511a0cb2b31baabec5b90746d6628e6153cdd6a850a5ad68e0c95fa345f8bf1c4ca4ed654a8c917e9de551b518193f15efb25457b2cb29f64ecfb32897d552a1594aaad1abf858750ab5fa544dcc9398750c61364ad7cce1266530b25522fc24c222bcbf308c6a91521cd7e57b251a49039ad5660b352bec4a8b505d1acf5382a592755f8d4196575a90309b5aacebe83a163761)))
(br 152
(batch 7 8 13 0x2a61deb2d7e822c6b2d05ee2aabcad4555795a95e5e24e7bd4c3857e2a5932f388b18cfb5abe2fcc9d6857ee6b316a5f99416ecf329c6fb2f0a7d7d5616e53984ee29eab7d8b317ea715f599342dd4e652ed06ea16b2f14f638d08cea95ad4e72324911522a592750755f85f914b59d4de0faa9156a764a569b1b17e17e919b86515765ddcb18b5ae85abbc324ee73baa142a57e166ef1928f4ad368317)
(br 141
(br 125
(batch 6 6 8 0xcf14eab1964dd4eaf19e2c92755acc52947125022cc958876585953a9453b3cb601aa5196165668128e51d53afaa4ceb5)
(batch 7 8 12 0x2cc2bd1e2dd4e23c812b67525567410b7b98b31675537853adc8d9b8950b34a92419f4f9256737408a7166c31660841aa5047a95963bcc2cdc5281d1152b4159a0451d83a08a1b2ca3ace964dcb2e84586662dd53aa863ee75f59d073e5dca786553d06ea28ec1d045994f750faa4b61945984d249d42ccab4aa045996e1d42152a245b8a9538c30e140985505524959cdcceb5))
(batch 4 7 8 0x50566257372962b36929785408b39babd6b17))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region26 : ClosedState 218 (0x2000000000000000000000510009000000040000000000000000000, 0x4004006540000000000000000000000000) :=
(br 95
(br 97
(batch 5 6 7 0x49e1eeb0368ab48c9e6a29f1f095b1c9e830b12d938a2c9e6e49d2524b4d14fa2cb6831b)
(br 85
(batch 7 7 10 0x2372d11f9a845d16d74c9a475a371d09bc6dd646c9b9243690292d645a46d252a2811333522e5ae374527a92d64d34113643d1b75a9c4f64e5353d16f3f928349348fa7a09b6bae9c44ee164ee3725ac885cd4ae88fcd49a99a087546d7523e9e91b8eb048591b23a66a291)
(batch 6 9 9 0x4cbac758759bcb8a8424aeb3792749a8cca38d4ec9012624c772748ace361c6d78592543c33b459b9379694792c6c167378dc75d6b7)))
(br 96
(batch 7 8 11 0x75aac4766e3b9421866510e591267590f24e4dc2c668f23e49e1621d364fa0d4ad714d928ab9e85bcdd350eb938a18dc94878f323aeb93cf6b2053a1c741e71d45d073da888db0c50aba3ce7b279c89d8c39aa5b1f12747d871b2763ce7a4ec9dc7c0abb3c9de73d26c74f6b3093c951d558a1a4b1b7d93349c9bc6c9385a2ac9b38c75e62873d1562156e2ace31d09bd656192c6dd6a7)
(br 97
(br 89
(batch 6 8 8 0x49c8bb8c93bac495420df0714b2518583cb64f1b15649e3e475c65450f7583f95f2af0a83c9e36910a5cf4a8a831f798839bc19eb68395f39c9e367b)
(batch 7 7 10 0x4cc2ad579cc2c4d94383c74a9a868e89eaae6717047d0cfe9b89caf2a1ae22dc2bcf28fb4d7c8e4dcdf1b10b28893c2d1225b0b4586f2251f38c45e4a0d29f26a52d066f93c2d561ed1f22ee325a9293913645d04378ca1fc8393cd46612e7f20c892ec2d4ad7))
(br 99
(batch 6 9 10 0x1e47990b4d885cd47987985b5d4246c0ff2729636f353aac3854e38542a914a799371394d828536b73bb844ca820b2199bc1b8fa79528a141d23278d9171378dc75c6b3)
(batch 7 7 11 0x1d725095929ec474acc6c0ba7b52c9e4aa71258d89b8e88da6d4e43c8babe2b1d71d6badc8b9178e8831b4956b94223ae30256c3279a8814d96ed73d91d034a96f32553aacb890b1460d20e4b61642d6e4b5367b6b8798f39989b8dc954eaf)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region27 : ClosedState 218 (0x2000000000000000000000510009000000000000000000000000000, 0x4004006540000040000000000000000000) :=
(br 82
(br 142
(br 101
(batch 7 8 10 0x1dcb50c2c110a60d44237892e8855a86160d0c608c399a3e25b3b838968ab268c33ea4a18347a1904264619f69e304a3ccc60cbeaaa18ce369b11e214610ba176a28f11857a6415f3d8ba3c45e66c73e87d1518d8bb1d6ea311755a6369ec94aa97612ec3a1a64caa9)
(br 113
(batch 7 6 9 0x8927c8d936a709da3e2eab26e37848c6c9b5bb1ca19378b91712226e7744c6d6e46c8d8f799a6536c31073cd4e1b53609dc1c669b2368bacc9a0234f33f8d93b83d548da5a45d25ac88b96caba8d0d12bb)
(batch 7 7 11 0x1820aba1a2576eb0fe4de3e6083ec9d8ef320e4dde646c544aa811362e91f3785652540c9dd68d935765acf71559bc7c9ea5aeb12724e862466f1b61acc3cc4dcab8dacd8e1b42e98e26d56f328693bad821a42ac4e319e45d09b5a6aa03d9ce4e631b53228751123452e99576a7)))
(br 150
(br 101
(br 146
(batch 6 6 10 0x11ba990b3ac9b3910750c18ee141ecf6320e18ee18dd3eea4ec618e1639948598f6728e1871b8f8b7a8fa785d4edb4113ba789dd5e1769)
(br 76
(batch 7 6 9 0x14f63863d3e6b0f1ae50c21943a7dd47d8b7d4e176da0870ccc639030ba8c7c31c8231ef24ec85d0f3250c55a873b1264dd3ea250ca5a9efb41ca3957a1c2e8b2113b2b68f996a21874f1d618777a88c310f93b6d6e8213453edf890c71574332d4447f0a58d45ba86f514a28e1b7d6edb41a993b0bb9d994398733e8eb32d16431b)
(batch 7 7 11 0x90a840fba9c6e9f691128f854cbe9f5121f3d0b3879472a7438d9770b370c7c70d3e821437921e50e3f419a8650de2d5713a844aa4cb1ba2dd431c638ce1e38429f51a0d6cba947a18b530e9f538dce423e7b478b4d4c8f46823f532ad366d11e8d3288311bb4a6cf20ee3d083859d44788dda45e6db354d9b4b25144588fa363336a6ca281964345bc90f23745b8a3542c1)))
(br 107
(batch 6 7 10 0xab11609b55cd5e6495c6c323e2870b21f5b52ede2553d21c224c66fa990771aec8f890bcd6e61861c3c42cc387d4d1ec11157d893c55e649cc321e5464ec128230d1e3065ea3c943ec7e16c7)
(br 89
(batch 7 9 10 0x5b5041ed337341c5b85913536e1050a66364548f95f83c6e4e24f5326b4307f9391b1433fc3c6f4175b0c26cfea182f95e814c85520c494aa4587b3fa04665e441d452a08139a5441c79a0a24408814a8550aa8144a647a41c4cc6c83b8c3c93270b1cbabb)
(batch 6 7 8 0x16d4bcbcaa6ab31c4098e56c516176793aec9d97129f41ba863d3c639c853e37412a78911b5d987398a863d0430ca947e142ee77071869dc2e4ae3))))
(br 158
(batch 7 7 9 0x14b49c32ce3acce450d33ac8c39bc3c6585dbacaf7d85789daedc6f39786baac58431a1556bb0eb59b0cac8d77988f09faca84aca9df6c193c543de861773b71865d2cac9c73992a4e1773b13e9d8af4ed5270b2e6717)
(batch 7 7 10 0x32c5994557992638c79f86d204b329eaf32677211216191b1025bccf213267630c97b2ec205930cec8d85319e43590a99dabcc7236116cbacb0cdb251418d89a9767657847c7940c849a975760d78fcd44ecd24ed4509acec5599462cb50c85828d))))
(br 90
(br 142
(batch 7 7 11 0xae8154463da8a645742bcab514c8bad1449d0b59ce8d4538a3a6c5a50e6649d4329e1b54f33aec940bf40cbc53b06a25a55196847b040a09370a0453b04192852f337a2e746a1968124e49e7e2052799da64a59059d460e71827d1ec3a795932459b0e6e3acb33241269b64b2d0a49c8b91771da461927aea8699d664a7d)
(br 150
(br 112
(batch 6 6 10 0x5d63739272bb08f67849b3c265422649b858d83eb0d36b30da046d863136a3e82036a829350974b22845991f1671b47aba2cc11f31d5cea1fc33924ba8fa8a649abf)
(br 162
(batch 6 6 8 0xbf216296a8bed0707560cdd5f211522850263d7117e8d14f164f695608b30a7d0587530e6147bcaeb4f57c85331b)
(batch 7 8 10 0xa0c9446d9646dc6c3061b8e822fe1e2e34761d510b75fd0636eb13e11e449364a5044f899088990f2c94d93586147879478d93451e370b1418784fd1e3743023c8926b8e17257590471a6e2ca50edb53618b332cae88949ecac31666590f46c939bd87959c8c327f6913fce885d4eca32c85b8eba7b2369d8c3908bcc2eba1933b277072771bb4db64a7d)))
(br 70
(batch 6 9 10 0x4dbccbe4231f2f8dd3c5f92160cec799418dbac5057e46c1657f4197b844088927c27ceb57a6c9a22aeb0c12684d9babe8a1765057f277091f32cfb5d)
(batch 7 7 11 0xab1d76d15e4fa8432d0226c8faac4dafc9a2247b9c6156859c6799ab0cebb69041354cc9c85c957ee1143678c39088d95790b0c64ceca58c99d871b267f6192829e732722e85c9471893bec4d89b79c7ce392b2492899c9592cb266273334951e3ac9389b4dcf28f5991504bccd392ec8485a2f2571b0eba7d))))
(br 70
(br 96
(batch 7 7 10 0x13e3cd36b723c11b399353626caf4f89b09f999c48b91731d143dd371d55b2c485f62169b5b847a4d6122f6b1947da2c8b8fb93aaa9b98d56bf08515f3329832e6653558cb2376d0e7458e446d167b398ab15ee70af4fb2c39d16bfa291b22a9e8eb2776d8d8455f6e71769fa29cc658cb4f97e57a3caa5153d2fc4549a45e8a42d3d1f715ae9cc46e4e57833558b76bce522a1)
(br 80
(br 93
(batch 7 7 11 0x26f1227aaf9994c2421131b39298d435ce635d36851364f55f450a2c6c93c7c24efb1e6e38acf55e43c7d9ce38d3f15759ae550aae06662ae6a45493c5e7a13eb723685a094322a8dbec93b5e729123e0626d10f25a4c8f8cf10bc7a4e5a8f25a22f5d2ab8d24f859ca06a642c9ca665fc5e8a45e36e1)
(batch 6 7 10 0x2ae673d10e67a2c0ce4b718611074f4de0dee34c934669f1d6b71321b40db89aca367102fa4cda47e82915588ac9c3ee42eb73897b2c8dbec4f54d36d4c8a9278ba8c8d8968c44de374d36a4dc2bf))
(batch 7 7 10 0x814f9f43accab715e2bd3e11ea891725975c24743b8478ccaa24c96e132818502891ce39ce13494516f1b489954e25e90c6ceb71aec8f8a6abd5646d3d7089eaa2490c25b90f23f0b46dc34d4491d04b0aa35348cb7583b92c8ea168370a64cabf)))
(br 150
(batch 6 8 10 0x9f15e152c3598af13d61acf2a7d0c35f85fc2cc905d61c3232b0485b0c60a0e1824d9babe422ac2ce86a90bf3f937578bf0e2e361a84599862cca126b063745)
(br 158
(batch 6 6 9 0x30c64b8c5489cbae6f0f0c1192eb7d8325c6f3978ab2b2564bac10758fb32daee2aca864f1518615999b0dc717)
(batch 7 7 11 0x142b316654b0c7191b53d863ac75b0c7b91bc091ee15f83ab8cbb05a3a891264c31864cb84debf508bf2849aa65820e375aa51523e35caa456b335649b4538a329e862cc598d7539cd821aebb26abf0c35981ca1c3991b4995424cb26d5fb854210b92aecbf0875fb845f89111b7591746e8b7771b0d525d))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region28 : ClosedState 218 (0x2000000000000000000040110009000040000000000000000000000, 0x4404006540000000000000000000000000) :=
(br 144
(batch 7 7 10 0xff25ea195728799566776d0411f5864ec659f5ff5d1362fcad4cc7432433df6ffb68ff4ac32536e33ce3b3f0ff4d8b22dc1d566c30e8294c6790a524cba59b68319431152a79065a6cc6514683ebfd5a1e63ccf2ad1062e881a6ca2214556e2792c81c7557fcdcfa6326e4dace3ac1079d55923fc59bcdce166c30ab30dfee39b8aca9e49e8b3526a1e464b9eda2b2ad23e4fe576d46cedf6af)
(br 151
(br 142
(batch 6 7 9 0x778b7c4d5439cb1cb69ea996353c678bf4ccde8a1fe2fe5b8f0e15fd4eab790c99b8814de2246c6584d9e55b4f968679f49b9478919e3bccb11aada40e356d7d92305cf59)
(batch 7 7 13 0x60b9c648cb9c8b1cdc289035504dabf1b759ac659668a224449354a32cff0c19bd14fa39c4d9ff3527217ee72ed16da8d0b0ce4079648b68215e27e9f4171d671a1cf391ff35b6ab418d964c87fcd6f21022cf12bb09b438cb21e722cef2a5aa93b29f350e3ab8a133cba61cc3e5c67907122ceeb1c6a7bff2339b689c91bad8efa7aecbf0cb7fd9c286e3758a528f5b1974f8d8659b426d96637fd4ed32d))
(br 95
(batch 7 7 10 0x8f28c9b206932c24ac75c9e8a206eb4463a8d145285d640c49cd6eb31adc9695525b478e8515332b0eba3a8b3511d8186d8da6cb7c191dacb0c26c39a34b310f96b0e56135b3a6496c9446d85d65154108f11e49ace8e28299c1cb636e1)
(br 172
(batch 7 7 10 0x1e71f0ad319020ada0a3abb3267e79063659862b592af19e19ea78d8bb3066638d43177419393530423f35649055a95065a6cf21cf25448cb46c609f7251f60cf7dc968b5d3e805123a257664a9c9c91f03ecc2a59cc6cc6cb46846e4eaf2c2193415b63626a6707331a2428d1e678c67916bad5a87)
(batch 7 7 10 0x3ecdc632cc2d32d3cab47f863559172cc4b5de3bc826352b2c4fd4a47c8f9ff6323e47cffb1804e647c7fcb48639c56d04b08ada0cfc3fe761ff3bb482ccbaa5a0cb4f2bb03f9e55a474e3408891038ea9c3c85a5d72d8eab4c6c918249d6119289538591f5c656859b3e5a95)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region29 : ClosedState 218 (0x2000000000000000000400110009000040000000000000000000000, 0x44404006540000000000000000000000000) :=
(br 86
(br 77
(batch 6 6 9 0x73a34f211b2f16e739e532bb01b50af728819ca74291a513c8ab1662ae6e850238d65155a353ec10539f4a214642518558550fa519083e9465e9f051b9e9605155c6d039098cf2c9)
(br 87
(batch 6 8 9 0x95c6ccb25a73afc32cfa32425cee59b3d1214628d1acf04698dd6c93c94c256b38d849b9d7e146eb648c965cbc3e8cb2fd1a1c62366b319d43b97e8d2488f234f2c1)
(br 112
(batch 6 7 7 0x11eb307d75a8c8daec0aa39c935146afc3f841aac3b88f3aacdee5d91b106eb1060aa8f3aacd7e99)
(br 117
(batch 7 7 11 0x67a7c13e7926ea90c681d2d9ea311f9897d23f95a8cbc4f818d925fc9d1b9b8ff5d4bf2a6264cb2f969cc5f89ad5c49e8647c95d967f5927f6913f6497f5d9b8ff47d752fc9a969ab91fa8cbe5a4bcb6c0cff1fe3fe865a4b5d666f270bb7faa45f8791dd828da597c11b54db481903b2cd66252c97ccd1bac93108f4c8b8a24a765968718bf95c9d1f12f96c6ea255)
(batch 5 7 5 0x4dc909213c93551cb432d5d9887189365d965a7d)))))
(br 50
(br 95
(batch 7 6 10 0x384519374d91b1ceeb70a6428b034d89713631102e10e335a65d6b708dd2e5a2a5472068dd2e6216e9926238e8e44495dc66e631371ea072245c26e6354e4eeb26b03ae86598c8193a793984e89326e9740974b2c3)
(br 101
(batch 7 7 9 0x29c9b23c618851125551d54518a33e9d6266104da9b5591111e5d23e4cc876723ef76187d1323e8cca305b2087d0433a8c5525d52cb425cfa1267d908c3358ff41ca1a6641c41dfe779690ca8a8a4788bd0dfe555194525f4f266b4933a78a595d9c96953a8c7def4b)
(batch 6 7 8 0x29f1b0b7978aac84f2c926e1329acdd365d95f14618e4a891563b8b731a6d92e31123cceb49956385ce1e721156795d8448ee730da24cc6a50fa484f251a6d92a7)))
(br 62
(br 101
(batch 7 6 9 0xeb14695bfc4d91ec3057908af51893126ff2367f9515b62e8f152817ba947b8f74992b2575f7f8f706177a4c54bfcea28c4baa47ba6d8628c498a331a3423dfea967cb42952e14a97908af187213587f11ea914a3fd9f2d09798d7deec9)
(batch 7 7 10 0x224391265115528ca992b8475a5e40dcea71369692b257271698da07252372109bbce222368111ba5cc4abcde4af759b0c0929b538f712e4dadc26e76a771b240a27bb0c0f6a531add3633c4d9b44d84dcdde61eea5242c97198d4e04dc849309b359eca213a9313a7f3ab0d66c1))
(br 44
(br 146
(batch 7 6 9 0xcb16665a04738ba214539568151b2461859d2d460ea619e461a05ee26c325263050aa705d28d0a30d0239a2881192a59e430d0211e8116a8eab69296c88cb0ea38cf22dc082bef7c8944719e429ce351b26ba40c539e461b9c225861b41b5368965d2edb31)
(batch 7 8 11 0x2a27908360cd4544f219628d029325cba126126bf409765b750930f232d4a9b608140ec30d7e1fc98c5c429d3c95113fb4cb5021e424cf2b76088f102206ae52879295263253f2d016d44f2c113f166e7a88648f68a85ce8d4146cb09b0e90236b250a0f21269a9e4084f638d26a54d9b58355))
(br 146
(br 152
(batch 5 7 9 0xbf4cd1b16f030ea28b0c19caa0aa3245584b5d4e98ca2236931862d3aa6c3082ab253aa5)
(batch 7 8 11 0x81d542ac559d45b4529640eab891551562acda413a865aac50d869d288a1881648945989b6492f5f9540ab435b8ef5786491ba1864aae96634d8b4778bf3a9b6ea47c71c9c26ebe52ca755ccc1d72753cdeba1661363113775648815f954578e315424d1e51306b30bf538bf2aa06fa3d11b9b8a714e1d2f8798f3baa8caa29c3da8c47a04b3578b72acb34d8b68b59))
(br 170
(batch 7 7 9 0x33c4b8eb67b2c4d89b3db8c38c61b2d33210a55d8c99088d206c953861a6d66791862cdce0aaa9065a9552b3a590319eb31fecb19650e4232f0f0717664b8c5a32454b2c9946a8c11b2abad6e13236c6c53e37314dd86bf)
(batch 7 8 10 0x5f817e6d4dcc40c6555dd4696020aaf33310812a8612fcdb65968bf0248ab514dd2c0a990bf17e46d2c1fea327651eeaf7658619b41b502555fcb53229c3ca8c5f8469e546eb14628b2d4cb0c39d4e151a2cb5328f9451de46c466eaf1451ea973a35)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region30 : ClosedState 218 (0x2000000000000000000000110009000040000000000000000000000, 0x444404006540000000000000000000000000) :=
(br 146
(br 150
(br 136
(batch 6 6 9 0x136f728e97c2c30cba2dc85b0e8abf12b4d8f3176a519e2ed4a256eb256f30e98c52aa64eb310ba0965283455788596e5a677450b393aadd654c5d9829b10e47941a292b55b2d4aef)
(br 133
(br 82
(batch 6 5 8 0x156c106f39aec6083b96546e305d5d8af2a61dc832eaeddea128e0ee8757a6215326eca5e68b214be76cb)
(batch 7 7 11 0x2fc296ab8fa87670bba2cbc1deab759c35307970859dd6819782ad02eb09393b86a61528a49e7614661bce8e276bf1c22fc5fd4d1e8125e41d46c91862728f2727fae8a5ceeab47c48bf0bf70d1c1dd46204f2c9a09d411e98b8d462b5762859e5f85f8bf324ea79d0586126bb3bc1426d5dab41ed42bea82bf709745f942708cf19e2fe62e1478874ec43c9d564eca9d1c5fc9e36186bf1479dc85c765))
(br 131
(batch 6 7 8 0x31f278da575f39c266cb9883ed7ca961d1cb695fa093fb292b1936d2ca2fcc94d89f779d55e504873dca09c693a8d4b3b)
(batch 7 8 13 0x2f3772ceaed1c3bc32d4abebee63531d61675b79d042963dd4b27b2a8a30e7230e4251c5597e2cd86f71de32c659877759d2c38d862fc5f85f8bb652df6d3cb0c938f1925e45bafebe24e793dcbfa3cae822beb68e1176cb4b13ef7141b6941b4e3c516be61d4b51ecb219d8c3b842de8375173ba86458747b69479c8afc9e634b05fade9ea3c86a71b))))
(br 86
(br 112
(batch 6 6 8 0x87296a08798ba8f11e46c729336aecb08ba4c44992b398d8a3c6df60fb615766ecf10e0fe652166d4988d8e646cca935d8872626511b499ee51a3d9ea1)
(batch 7 9 12 0x47cbb0a33a84398cab09247d8d16e551089f18c82432ea217758d821d576d9089cf210343cd4a2c926aae84f99f6d3a87d2365198d92112cf1c627efac1216750f224eba46d21576b2c993abc7999e13a276bac94393b0c9288c1324f335558a388f9e4cba0a1cbf8d8cf093a8d929d016cdac143aac2af4346c93e35925dd0616eb))
(br 78
(br 97
(batch 7 7 11 0x23608344c5ca1c6e82f720612611d02a13a92b13639c6ebe2048dc2c2cf45a58b3d1498e3683278bafcaf9459591714322f579398c8fa8a9b73953093caea71b12b93c5c2e8f355cc69ac469607952c9c2a7758fcd44d8832368b9543f92a4096120d1263938939e71f9adf43f879142754ddb682b3)
(batch 6 7 8 0xab156af1d621c929522e5590b41d46e310e46d569a8874d55e4442e86544a1d4aa70ab0a743944599d5d646d4ac11f63ad6ebf))
(br 62
(br 174
(batch 7 6 9 0x4fc5c57a2228afb85d64408a71c29b3c947532968894b444a5c2eb2186709e6a61513b44606192e319f4b85d9445c7b57832d42671368f438226b23dabd4630d030b74b23f377b9d45190b708509e438d6665bdd865d)
(batch 7 7 10 0x236e16784ae374728695c5d86b315e4ac4ae374745d86514479468714647aa421ca646d1e9b52b2c8d90b43ac24ed8224c858938d89fc6ec28767bec285c226d860b250a9582e709b8589b20ea722ee38186117453a0461b8e42c9))
(batch 6 7 10 0x8f27c5388155a241030b759471371f08985bad86061a6c30d36ab3a9e426cab3aa26b2411965f8bf17e754d90347c40e6ebf22ee361cc45f8bf0bf93d2e16e1)))))
(br 136
(br 95
(batch 5 7 8 0x9993bac2375575adc8591b39b0c54cc6099a2995860f22a5322a616296c3a162f4ab0cbb31)
(br 89
(batch 6 8 10 0x1024561895b0cba9528e30d699383ad46aa9b8bb1413dcc6c31869b09961aa66211b61bdd4a4d0c3068c31869b14a26e8b5519e8dcc4f60c32ea56567d)
(batch 7 8 11 0xc92a6b489fabaec4fabc55a5e2bd2f60897d148f5da6c5548f528f736877136a5a1cf729e2a454d3cbeaa2a7a658629e771328f52974ca262892662ab5330a94468c34c86d276ff529542ad36136993b9e41362edf68752cbc6188fa789b3be62f7268af12642d46ff2aa3fdee3dc57c6c21d36ffa5b249991ba2a16c32367784bd71bb99497a96ffb38a32ab4b1fe97a6ea695a94facb)))
(br 135
(br 95
(batch 6 7 9 0x54cc6eb1359594754dd611bb5a8e51e169998b0c95947b5885d1ee22cf6b23f75a09351650210255d86eb9b8c34dc8fd1c4993626453c395314ea22b449a67069792636e1)
(batch 7 8 11 0x287954e464947598bb3ad5b31176256ce2a2791678f4d838575626aa556db39b98c92a670c6c649537fd0d3756cbc5b9961dd5a2a7891434f29e1671bc3937abd9432d6751059cec2eb2d3331528a394798b2d8619f531472a34f498989dd320a5a7a4cbacb26251eca093a7ced31b6ab5ff21))
(br 141
(br 151
(batch 6 7 11 0x5daa363173579735f8b75d83cd76e11e7450b76097f95b491fb1d3c2fdc35b0fba78a2adeaa56ea20e1bad3d559cd4c9d8cbaa9511c65b5ff4f19619539de42b91a9957d568b21)
(br 144
(batch 6 7 9 0x155166659651335bc7d362ccbf6184c69ead14f98b2dff532e2234e62353229428439acd9f45618a78a2a6e56cb7fd1ca18b7d4426d97431df4f7b9651966f3b)
(br 123
(batch 7 8 11 0x2579314b875d4658c39385fab5c37129e1966fba863eb615241bc9bd5b692d2b692b598950bf70ab42b6567db2d442cdc22cc65a35334517e1fea5658b32877163d860f21d54385186bf1fe3fd5661b2d33410abaf8ab33d3e2ac8d15667a7f0a1c75f17f4fc7cec6484792b2ab3d662643ea4cba8473bc226624b4ca9596126a909a3bacc296b33dafd8753)
(br 95
(batch 6 7 10 0x1c6eb087a3877a788710e5d9883f9d4e6c30a9c9e820f21d15b65a38a3a4cc3a59412b747ba9471867dd4495a3f410b3499874b153a085ae4ec3d04a9d470a132adb2e4492e1)
(batch 7 8 11 0x28e176e230e82b315eef19250587311de175667d28e286ff6587d598cf09b4f9f55a28ecb26f3baa824cc74702a93532b32b6a20c3b6cac32dff07166529862b6cb27a085f4c3a0c9c3247fa9682294afdc67707989e4a391f20eff1c2a78bb1ff0ba1d941dd2647cc78556847e8f53658ab09b55b249db2dde87)))))
(br 143
(batch 7 8 11 0x70cd45f8b361d04998c370885dd461b84a2186e129699cc6de38470dbe6aab1d677931aa8eb979512fae19acdc55a4242c44add322aecb16727528a1b2cba92759b9d862174110b176619757e256b32da135b5a3ea2bf2686d5545fd041b51f7150a644384ca1d762168f5fab5c353)
(batch 7 10 12 0x2635551471861a66aa32d31a882cd3277cae8a8326630e560cf3be8b2b658d43ed5a55c64cbdc630c28a8fb5b857e03b95526618c34eafca28b1d2e83074e6621567330c0c3b3d16d6bf958e32dab2cac55a9477864a6dc73112a2777919661d0cb888d288af2ccad824bcbf1020ca733bb2d33451476596527ea3a6419699a3c1c5968f759893b28f530a3c1d975195bfe430b))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region31 : ClosedState 218 (0x2000000000000000000000110009000004000000000000000000000, 0x4404006540040000000000000000000000) :=
(br 138
(br 127
(br 161
(batch 6 5 9 0x4b4c105529a4f94d7db26664749390c8ea148bb2cc7b3a8c096d9c99dd54b416492d22ea312d3c8348ea5a4165cf40b4d366ec97189f10ac929a639693cc3d972f)
(batch 7 7 12 0x2825bb2487b2c4ec99d3449e6b3f90bec5d84bbec57df7330fb9dc3e4232ce397d3c49c51a3c31abe9b266af8a550b8c90a9afb648aec849f95324d4e55b8d8337015ee2a52764cd27127afa9ca9a82a347942e315e29c4eeda9b908b4a964efb648b729ceb08d479274ee5a25aa522e8b50b8c23463dce2ace7bbcd6660abb196bafd064efb5d90f09dc3e4297cd5973d))
(br 117
(br 95
(batch 6 6 8 0x1e69b350a171cbc468ba10ec904498d468d47b9c3c88f98d1a4ecea0c67f64847cf36123e48d366aab11604b45a6566b7)
(br 93
(batch 5 6 9 0x1f64ab3c4a8a1c9c31c7cf250cb4cb44794328727484f30f21efba9aac2f650e5aab939f6e3)
(br 100
(batch 7 7 11 0x25e7db8ca1a5f1b1573edc649d2f8d86c3f8573891b2aee33c8342bcaca6a97388419d49f24c71b2c08efb43aacfe6d24e8da3e29a852367f928b715e8f1f66b0e63ed563edc6799e8e315f3790893aac7d99e2be6a1d64f375198c8d88f57823d0b3755890bec97aeb035188d9e48d9ad6e8b09324b1bac87db8c23c44a4d4b375183ca5c51c9c3ca6c9e9c55695)
(batch 4 9 6 0x1e61ea3d948d879879a414f477d88dbbdc6cb))))
(br 142
(batch 7 6 11 0x2fc5fd3c5bb8c46d662fdc737073bccd24ca4213739caa69518e72b2111cebb324f2a529e1935fa68324d34db48c9ac903909039e8f340c33d6639eb32f193213c9030a6cbd71564c71f51a6c2fe9a38c5fc6d3db4863d65ce91)
(br 147
(br 72
(batch 7 7 10 0x1c6bf17617ee3b4cf42fcafae9599a8626e6c10b39bda67a2ac5281b318a5598a7c6ed6bb0aa0ab318ab8d8db1e822d0abae8aed4c4cd77599a859d83599e8b72ac4942971a12aab79935c614fb494face3636bb2d6438878db1e8211)
(batch 7 7 10 0x64d64325f628f2d2b245ec7418d9cc7d8fb5f8fb2fd320ea6364a3ca796ee30f341893578e31359bbed461e42542263558690a386d067904fa0cf2a72ad820637dcd418df7410539069595d4ca7a5f1b0a11f7610a1505f75926b8d762252126a4b53226b6127f5926a1c1d48225a5534a8d8ea5))
(batch 7 8 12 0xe6fb1c64abcc7185066efb1931bafa6c325f63edc73515621471cd51a27c8da1d474d8ab0c6410e68d0635184d09a731fc31089a43cd4e46d9621e8daae3e27c1d4a6ab2664de4ae37d9e432cab0e69f43a859238c3481053725020b8d373d4d4f2a711f08626d7d1aaf0653c85331aad8238c87a3671aad76a5)))))
(br 142
(br 100
(br 82
(batch 6 8 9 0x13d10a18ca32ad642ed441465518df43688f198972e87f035319c72d21454696044c655519a43e88318e55088e39d8e37f88b2bc71a8e2e4955679)
(br 146
(batch 6 6 8 0x32c71a3639c6469731296aeda6069b07d1948d8abcf64e850ab156bf93d766e09daead3030276ba4dd0a8fb4c9e96eb)
(batch 7 7 10 0xab23c08aab718a3659a44c428d334fbfe966546bafbac19e9f2062baffa18d6aba586325e95a7c47aac5581145aab349aebe9b12b57d9629aab12f5f718959470319611b55d7e63214d8484c695a36b709b5584f4c69b5b9e493834925560c72728a8dd76511f0aed0ebe4c473034d89b8acd9eaf2714b9888d15f4f9544fd475d15765a1c0c55c7dd735)))
(br 115
(batch 7 7 11 0x49d2b122ab1560aba8a46060b37b82f9b54aab798b313a3fe5e6b1fe23cb3559e5d6c125a608992ae061572d13b0ab59d2e6f2716e4fd570375afc8b8488bf7598e3e0539aceb31c7ede4d499947317faec0f37d48893acc9788f156496d2047d2eb279a1ace4e91799254cc5993529f514dcbe06c7)
(br 95
(batch 6 6 9 0xeb0fe458939533984f353295920640d2b7bcd42b32775847dd68d9964b3748aac46d2646c24566f75591b0eb4ccd65a4b4495671b24e5bbae6ee1)
(batch 7 8 10 0x32cae91f3dea245196838c17f897bcc59e6447de47592b79d466a751e66582e9e582a52361231b599212b248c9c26d213cc6d8e2367fc844d53646bdcac89ec9ed29088f1fe730517fa6c54eb25666b9942891122e3ae9e58216663a569b1216092b65bfca797f2576ba88ff90cd418e695183cc820d576993ca965aab))))
(br 112
(batch 7 8 10 0xab20e2bcab7d855bde36b311624c4fa8424e8f4b7d82950bb391b4fa1d56cb22e2b31f439412a6658d9592b245c2c32a7e45c6d56bb2361a5d60aec9e5b0b4dc2c7175d9f71b4983ad2242d775312d1278b8a3a4cb7a9d04e71b4392d0c6eb1422848a7f159939ee910a09266d93c2c4dc4aec7414eca096f5339c6d56bf)
(br 117
(batch 7 8 11 0xa98a9a2d924ed83371375184c6baa373832b259e0a35853ac9438c9079a8d93375293319218cbf73d04908aed864e26ec115ddf3b2ba4fdce506724ec2fcf337504e73555c7c0ea778f8ab778938daab5f9270b7aba4ec92fe8250d4d24f412ae2ec64d05de2ad7f5328228ec94db8e5b0b19219f4d7d893b24a3992fb439472b2a3cdc9f8c9a9bee4221c59aac4fea621d37b0add7f1b)
(br 147
(br 72
(batch 7 7 10 0x99c2eb34b2163ec8ba16a1ac8870a1acaee83390f3a09434e439d7646d7f418bda417741558cf83cf446d664d4b2d052f6391b39c06ea52ebed762dc2178122aad7e41c16f415fc6d4e16ebf18e1418daad7f3727afb39e345b87993f7dcd55638e2e3ee175d)
(batch 7 8 12 0x10b1262708b2464a3c83cdce30f34e68214f615071a5047d96c6c1cca34de8228c52e82891f68714144cdcf21e47f214428650ed0eab508b085b174438d1312a8835f6832d11b7d895559a447dce5051b2830b7d84192aab339e49794127a73156673ca8576156a1106739079ea5a7960863956872fa021bed0420d871a031bed065a8903ce3f37518774a9a45f63e4ee3612aab339e592a5))
(br 152
(br 77
(br 100
(batch 7 8 12 0x296d0c7ca5c1c2174bd0cb4518750ab614ea2705563a94f214b2a9e575ac8839d57dc88ba9e4afe44cb2120e5d6960f2a5dd63621618d062acd232ceb4b96d042a6fb90871c860e41c194795d5f72181812c8636a7)
(batch 7 9 9 0x11b244284ea28522b3027e3618e3f4155b2c54e061671b29a14e970b96885a7c1fd0ecf7d9ce0ea8508a21542872425045a46c90cd4ea0967f04b06e4136a1d4a7955b1c738e710b46df6790c725a854abb))
(br 100
(batch 5 7 7 0x90c0c48606243032ea96c6e867f0566972114bd0cb6da46d2d147969ce830b)
(batch 7 8 11 0x23f030ab4887751c2c329121547d836e4482650aa1547a890cb188cb2a68b93385d0c72a14388fcb4afa0642ca396dd451e1651c7de8442ea79190d941dc722aa435922e2091b2ac660ae3d156414485340d2251c3ecab7503108e5a570aa170ab6599d0f6d3cb1c38e5a4cdce47c31e3f0b7d820e864b42baae16106775b9e542bb)))
(batch 7 9 10 0x236751123ed9646d829f19e9311b968f31e6a3318f3548e7126bf228732378d2832d2ab247d88f91ba0a448fa8285558e72727390b96aad7646c3ee729e994369a47391f42df679196156651e5161164d9e4daa160851e368710a9f03139921c6851d056d96a244d5433192a6905d14655718399c6a32ad2a2068d9ccab4598d2372d10346ce632c29bed5721319e592a5)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region32 : ClosedState 218 (0x2000000000000000000000110009000000000000000000000000000, 0x4404006540044000000000000000000000) :=
(br 82
(br 138
(br 81
(batch 7 7 10 0x1c69b25a3ecdeb30aacfde6ab08f55b0c9e8ef47c8fd4c9da3f55969270def3738ff47c79a827f8ac9752d3cc9df6bb05923f2d55857cec9dc7df6cb2067995e555562bc57a2c2265a2ae3e8b98d9610e890d29f13e952adc6c9)
(br 74
(br 158
(br 96
(batch 6 6 9 0x9b206c329eaa8a9aaafb539860477da9c57bbe8a7314e4eca71ae9f7d90361a3c45c9dcb5426489dbcdf6e3)
(batch 7 9 10 0x22c0c73349dfe4d5e649e2e0633fa2c939ec938c926a6345975ae2bc9b1fc3f9f43acfe5598d66c308bacdce54df621e33b5c8d0995782153bbd5624ef33bc93857a45172694c49df69906d648f37d975c64b435e6667133174228d1c6584ba863b1d0666021afb133358643350fb4cc9dfebb))
(batch 7 7 12 0x69408a12eaec194fe3c8ef061a2b8d5e09b30ce5aec109d8aabfdc6af608a7bed1f127a79759c83fe9efb24ee31fe9fa0cd4738ef3392743d4c718aab8dff3b5d80f6aace5aec111b1fe50b8ca7dd44cdf68221f3923677c46aa59c38efa38c87dce7753b4aee5f2d))
(br 67
(br 158
(batch 6 7 8 0x13b45c99bec32d1a1b556c9143879ae14eab799036591712f79cb5c6c122e1747921e636b87db5d1227c318ca33538fb0593c90a0a73ca64da38cd726bfd36bb)
(batch 7 6 11 0x182c746c305cf250895d9271968dce5821b51b0db35b6a34609ce14ebb0d79c865a84e7a2b0443dfe1ccaaa2ce7a28e79cdb51a0e39ab2cb70ffa793614379aa85bd545b996645424fd376d9cb04236da35c93d9c38c9b75a08c4c46aa38cd74daee5b2f16e39d822ec65b045d8cb60db51b21))
(br 60
(br 158
(batch 7 6 13 0x93a9df6c10c6c31365b90361994385965b8891f61532ebecca1532ebecb2a7266505f6d7116264daa15d85dadc90a2ecb61bfc7f8b8bfcc125f2d5083cd4e631537f9ae95a4ebb7d83054e8b26c26d862349b5d96592e311a2348a32c7a1926d053aecda16ea788b5cca07a2edc2176654c9b5424d49b136c30c6256e1368228e13da9d1abb0a11eb04b2ab)
(batch 6 7 8 0x282af2aab08e7acb04ba8e1b492d13baabfe1e3fcb373aec26c8d2c845a255e2b29b60b2426ec11836d4687fdb473d6435d0364d563b21))
(batch 7 7 10 0x2846384ba35961976d39cc95392d1c74516f390879353e63d6542c1192719ae11ac9116e7538e727229dc36d14e3cce14590f4fcf4718b6a2dc24ccb542bb1d66392d21e2265abb11696b1d42b31927d8a71de49df6a16080fbb8cf542c19b85dce426a5dceedb4f1ae35c4498c995d8d730d6f3d7f8b7206a2c758e18e1f68b31c62bb276256fba2818a851a45cb8c9c5c54f379eb04cb21)))))
(br 100
(br 85
(batch 6 8 10 0x116d71370fe4d3486536a3ca711610a9d41842bbd12250da1fc479348908baf9b622411de1264e98d4e1de454d86114b556d3253286bb1c1de42964429d449e4448852247aa3)
(batch 7 8 9 0x41abc3099629ccb2cb046097638caf08953aecf22bdeeff1ee49d434cd036b85d65b0c538790e33c9f5822bc0f2273eb04de22465abc196a726cb2c14fcec0de3baed122a4e326648516c36b9334c4287215d861609749e861a287d2ecaf54d2d9717))
(br 115
(batch 6 8 9 0x4e94b96a06f71365b969206b4c94b22749b3e9e4bb12726f854492f81b1c485d626495a2d6e0f255bccb21567911616eab3c99576a7)
(batch 7 9 10 0xa9026dfe79d2daec30fa1372f799c6c1041d8ea9518c37b8a1aa532cb2b213a9a9e64e4863626c999335a4cad703789d26cce593cacd8607198c6d3ca9d8209bc6d8eb30bb4cc84151448955e22444adf531aeff1122cce69961bdc30e4e4cd377f85b95c45996894ca8e5aab))))
(batch 0 2 0 0x0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region33 : ClosedState 218 (0x2000000000000000004000010009020004000000000000000000000, 0x4104006100000000000000000000000000) :=
(br 133
(br 107
(batch 6 7 10 0x10e4993397bec27d0e27e4621c9f7db1c21d0a09a8518e879a8b10a09cd2a4386d33a1412287918da0f28704543922b132b1c1250df6ab)
(br 112
(batch 6 6 9 0x99a72fb126a92864bd3925f337d9dc1fd62918258a68708736810ebb368ce82935fc6c50d5712da1a676723f390b38a532a452a4fd550eab)
(batch 7 7 10 0x39a1cc91c69f0439cd8e1832d0a3136c137b8d921832d06f1658ea355877aac8f8439cc6f51b1df6a510e3ed7627c44b1d462ac4b5f6bb27654e5aa31c8a7aac51e66fb488c90baa8cb250cb6822ac2aece51cb3cec8faac472d02aece51f324196d0537310ee3241268736ac57e4bc486a6a6d0c26ca32fd8e55d573b968d0d741dd57a7cd4ae9572af81aad0e4631d3b014687b3d8cb1e1e771f4bdf709)))
(br 139
(br 112
(batch 5 6 7 0x116b11468708b58cb48d875328b124ce7370c64853b28e9dc6d2648d4b05eeb76da3c6d0ebf)
(batch 7 7 13 0x192751610e5421612aa8556a50f24ed22648a5e456114bb095452e7204f45cdec222c06f9b995165852da595c736d50b5c48c744f8a3cdc7188b4995ec912b37aad4a13e95ab224e773709339b240913796d1b50f1f3caadae21c9f0e34f86720d26c97591b10ac98ebbc518eb498c74f84fc6c1bd26d72bd92a9))
(br 132
(br 85
(br 145
(batch 5 6 7 0x91aabf4708919bc6caa8439fedf03155054efae1b1d666efb)
(br 157
(batch 6 6 7 0x1127f2aa473dc2154a574a9da6aa2a73d26aa99b6c6fb03fb269e58d159bc6c9b937258b1d36aa159aacdd4a11d4dcdd931f)
(batch 7 8 10 0x2373711b70d348d848954399d4939bcd49ea3609158bee6f770aaa6cc65769a1cc488593998ca1a7a9b9a9555754d143ae93db1cd5f619c2b9aeef958b7d0ca1d3c50c39aab4db7cde375f0b21226729d36121af89cfe31c499fc3fc0df61fe56059a1d3e3650d4b1639ebec69e42a18cbbecb1b8eb3370acd8df671cb63f53)))
(br 100
(batch 6 7 9 0x4ed071f6cf13d1559dbed2624c499074d98d9e6526a33d368a84deab3509b678cf2bd344de6a2475524887136cf39e36de52ccf8fc6c41c3f87f2145a9f0afbbe0e879d883a9c3aca531a7e46e3)
(batch 7 7 11 0x41c458b328c8b588a3146c74381e50ec74fc8c28c8b5882c6b1a9c1c52cbd2631d3e236e1049b85666567cdc19e19f6358ca66e4bc31cd79ba7c24c9f0cf3995b6bac66f353f8a30ca9325e4bd26a527dde09337b3c2459e5393b4999467a5e26f552b849cdcd72aa65a58cf10e59c7c9da7b07b1ca42944590ea1b1c6dc2fb13546e4646cb3a6f074988b26a369299791f91a1c104fa554da97a4d62bf)))
(br 131
(br 112
(batch 7 7 11 0x116b1146872b28d849ac465ecb3d9c9534a448e73552f33d19caf7ecdc1bd9e2cc29d2ac1328a69dc9d9472fab1b193b0e628cab6301ce6522474110e39a846782468f6d4999636fb11b4391b4ed26bf116518a715ea3438598850c695152a33793341d1d3e26652ca0894d4ca0a56dafb8dd1c214ce4cc33d1d57c795717f8fa9ced26f1)
(batch 7 7 11 0x14113e1931b67a6c4996a0834fa94305629b64c7407551ccd3e27e46d728e38e5a5a92d1274b2bc1467964cc5e23c4a50a31464731b243f9e29f09564b3ebe24c48875afb3c51a7d5212369193390224f33d4fabc60a821624b50a95de137489629326228e5937a7c0936bd2de213e939b82e6a549cdc4f962f137810e4bbaa9646a12961652d398a327a6f146af78b25fb3b))
(br 138
(batch 7 6 9 0x46cfd0f2428a7d4e367ea9425431a8ccf439474f93746c67c7c21e5e8da3f434d88710ea114220ca3a841d495d368e7978a7ddeeb0bbd1e46818ab1572b10e31d4628c53d0e9f7888710f1f55c8dde27c4f8c1dd64747129b6ac627e662ab631625853f4791bbdf6d7)
(batch 6 6 10 0x64cbd366b89bcbdd62ac55bf46494b55a6c6499eeb14664b5e3e47c5063e9b8d81fd574b08564891a4556b10c94db044cc44c7cf701ce45fca4bab225f84dad48fb26961fa9191cc63b03))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region34 : ClosedState 218 (0x2000000000000000004000010009020000004000000000000000000, 0x4104006100004000000000000000000000) :=
(br 118
(br 80
(batch 7 6 11 0x1225d84152d7c8595f3b21c818af24616ab1762ec64aadae156a3618b32ec20f6130cc44890b216ab98b0c2ad66216ab61b5dfa23c3089f83cc45b6562ec64aae162ccb18ab5dde391762fd5e28d3161824656ab6b823c733b20eaf08b5295395b5dde471665fa0620eb30da43ac5ae7f)
(batch 7 8 10 0x438214db376ba444387396abc06aaf5dafc838ab1a83d849cecdf076bbc40aa657e86f041224de9161959282504fd9ccec2174f20b5d5ea510a978ab858b11631b2765fbc60e45c45d76a3758f108f33a1420e63219fc2462e48c9185aadae20441e62a391b41ebe43ac43c842a6e0685aad86c9))
(br 126
(br 80
(br 169
(batch 7 6 10 0x95c24588d761c0c2c4bfb3909272e12942bc6a8125a2beaeab82c2c8293ba58428ab3aaa448d86294b3958b31872d6b8e68230c6192d6b8e6d225a61e8b69277619cc5c48d7e2fd26205862566710e4ad5e7558857d05750720ea6757d854b07)
(batch 7 6 13 0x14a1ce8a392122c483abd022bc0e68157894a9a289f789d4548af5faac839079d852dae4acd7a085da9676398b87c588b18390b91855acdae1cc37a2c208b2b12ed4a612562771f82891b0e062476917b9d89b9cd4b618380ce570aa6f39a944eec3471952c22bebe0352ce62f3d0bf039abc2eafc2790ceb456191713b8b89c5797e030b66b83556a3))
(br 82
(batch 7 7 11 0x1611e8fad722e0cd5ee10a35982094e81579e49181049e51caa8157986425621622c4826d186a32c8af033cee2e2ce0f39399bc4092223ef73783a98430861478819cd4e915981c64147ce4d71cd5eab)
(batch 7 8 13 0x115047d85c284867a770704eeaba92c89d966c2e1789bc208731695789470842dc2413f984ea488e1096abdc70b122c32d9091143a8545d96996c14f1198248e122cc20af20da656751362bcea092af2eaec52bf0de3a91e4ac339d5614087310943a7d0a48aac45dc230d0607d57a3c82b0d7e15e2ed3b678b12cd27077890b106af085d8c59b5d0a24c42e62913addc858d733d0d56a9)))
(br 90
(br 150
(batch 6 7 10 0xb4558b22121642cf6b1246216b1039c2d6242d572b33885c84589644095683a2abc25e9b64bac284ba0de9b0de15d567903fac51e5d08f859520eee34d9f592c3)
(batch 7 7 11 0x813ac1539599c031d14bb2b33ced5eb10509748141b0ca29e226dd6584790fe2a936c161b2422b3b588c33ad372c8eb102c341854b0c41d861ec88bace69b648eb2ac4dcac84126cad06c322a61976b1368a908f54b244089bd1562af0b13f8735793715f2b418a964b0cbb4d))
(br 130
(br 150
(batch 7 6 11 0x285d6411425988da3d627d26eb3875c8ed290c24242bb588b49654a41c83b5c71c7c9a46c73164fa14b210a0db4d79dc1c589871baf92147c759691574152c6e869b0ab3387756586a92829c84fd642a76da094710737e56b22ec22f53c8ac44db06d2a59d8ab6b87baaf3b29a2ecc1b4d0e130b)
(br 158
(batch 7 6 9 0xb1037d85622c51e551522a5c23d16642576285592a861324a0aa47a5d0a57085093e2ee6a7f0ab64a6d0a1cc3c8ab1c9bc57b0484a72b10bb848e119570d8672a52a9344254a1e281d05522a53320e3c5036bda44247c2c5e245d834b2063ec55b5ec709c68acd4c3ed8970cdcb08e1acc5c70953b18afacc8e726d)
(br 166
(batch 7 6 9 0x152c9166039269bcc958a1446d62102a1ac8a12cc386f2b1848b11620b2b164b8c57a0642550de212bb648b30bb1c8bb40c1c708bb84a42555097424d1e5583f9bc2a7022ae12751862bc61afd1e5d508508bf2bc9f479d5824cc5dc6c908bb1990937b8c578856baad626d)
(batch 6 7 8 0x147162519090b181b5d373710722d6227e3635c46ea6a5a6e433b0a12ad6426f21578af07257b5d62163a1c242a66e2a4508d45e6df2fa1c84ab55))))
(batch 6 8 9 0x1ccfb1c68182455eab778af0af9bc5c57aadc33d1c62ae362acbb28e22f3b46caaaf1365044d1cb06160d757aac2adae84a85df2d)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region35 : ClosedState 218 (0x2000000000000000004000010009020000000000000000000000000, 0x4104006100004004000000000000000000) :=
(br 62
(br 90
(br 100
(batch 6 7 10 0xa714a8715928b170a99071743bbd4a0b798d63173ad528f03f9dd86538478573b8a386196c5cc6ef52a4c24e0e0ce47c1552127470c38dc7c4addf1110f033189b937afc1c21e072f25e83c2cee9b)
(br 97
(batch 7 6 11 0x28c8da0a2b31b416864144760a3920e0ce3952d4ebe46d052a70323682d0c3de075f31838c5958a576d11b83ddc8d82c6671d26e95c6e060eaa583d7cee9b1462941dceaa34487720a32ac446c58c760a671627b8b13df2e154490ff0314b07b19d5360f78287583a6d06a90378ce754d833a94a1418a34a5231c620c88a3e8b2d4089cb8cda10eb122e6711e4dcacef0b)
(batch 7 7 12 0x3abac20542af018e8e75036d75ee8894b819050dabf0aedb60a5949c7536102a308751a3c3b83bc2cf69b57ac4439461473b2626d2ae989dd1e23c28d0e811c90510f0342c06785cb4f64748586f0ed748edb60a20d0e6d14e4ed0e44451e0b1b4998d364b53b2764ee5b114c443a163ad31a3a0c2be6e20c8f26e5b2b22246e2e91c75de146890a5bdcee25b3b85a6c10644a0a6f1064ecce638ba3d52a5)))
(br 118
(br 80
(batch 7 7 10 0x9f23c1c3687b28d030b08dd15362fe2e0ae7f3c478a7c3c50e163372b8ba8b8a857a06176d11606745b0d7e1928b0856ba7d6208552bbd6639206187231af3b8384ed5e81859458b8b1276d710ec313b8589daaf0742c56afb0937186f19880f60eaf22e5fa4c47e064cd2383b0e52fd)
(batch 7 8 11 0x474cb3b46ca98a5b5e764ec95aa6c3af810e639d895d9d866f7ec1c0ff4511d4d99d62bf1821023f5e2915787ea2c3c50a45c815790343a7c318fe6191730d0e930a29144991f590f6acad3392098d30e629111d23a22d02c38183d94427ca67f2bc23b3bb4933b089cdb406c18388185a6d62c9))
(br 82
(br 130
(br 88
(batch 7 6 11 0x21c36b5c18463425c621c9d92d70b1dae790412787909ea32c89306747994368a3c2cf623c4faa63a412186d2bc8526839a3c13d46872a4ea6f0a1c2dae0cefd55424789208810ce8b18d767209f40abceaa111e13b40dfa6145811d1e614285753920e4552c9)
(batch 6 8 9 0x23c866f272188e60ce39a2d42c327611665045996c239508895491729c9d819543619cc1c45a0e8370accaba8e1ce7622552104159bc20a85faaf))
(batch 7 8 11 0x30b0430842b8e36ef04198aa4c6b104f8588e4bb6d77842ac5c22c53d918ef2731711665033a2d631b18222c499b562c7968b10af448b19ebbdf7152d20c4e60f55e10ea5ac58e18631c30a7d623921631c9eca60e2b918328f442cf4f71eeaf136498c74fac66e2be127179b837c5c3092b42ec34547ac592fd))
(batch 6 7 9 0x6b61acc5990538c26e6645bc586a915d27cde48c9f5096120a2c214d1413e39b0b860f6378878b0c47c2592b1))))
(br 68
(br 90
(batch 7 7 9 0x6361aac548a961a84165119883a98d8641c4398d929b0c618d2b7b885cec4ee82f72162ae624ae7721278859544bd366343a941df89888cf152c31572975d7ba966211751bbc4147b9df1131a6c5b1d0557595e1393a8758ea6c40a3a4dabd5628450a3c2574d4d9a4126a15495924c41cce4b4d9d5866d)
(br 82
(br 126
(batch 7 7 12 0xa9a048493b8b9c66f0de2048f70abc45dc2b311727caa27c560338b28183881858ac1cd1e414ce26f459c9555e5da848e85910b15a3d5ec90a310e830d2124038b8249be0a4b4091d638f7091959e56611f1747592ab)
(batch 7 7 13 0x142b310e8f0558ceaf9b88323cba18d0e4d1115184fabcce4441f6bb4399cba2841f6675d871a7d5e8726cb43851e116a1043bee12e12684ecdea910621d5e5db8459959075248aae157819e829b0cae10c470955764d02ee433b5482ee3654d05c23d96c141ef1151a4628d9282c744d854c63cee5a810439d58e9b11d638b083a5957bbd56ed))
(batch 5 8 8 0x23ceeaf07bd16822fc5593eaf4da8427cb31c259992ab5085060abb156b35484da85da85)))
(br 90
(batch 7 7 10 0x2bc42d02b109354b0c24d366784e4ce20506a92a69b6188591c20cde42cf747a6d4a055acbac3d92657ac420d52263070ea8f4db0e9a6d1620ab45618931061d47259779522c447966549d4549949a20c6189b52a3c45454c5d1e26c37a3d0622e81272751028349cdc13b859bccf136c3479531531749c6cdb2d)
(br 82
(br 126
(br 77
(batch 5 7 7 0x8590b6bb1c12cce2049f3a916c327651d8725ad785aec4091504137c1d16b1)
(br 21
(batch 6 7 9 0x45b0e2b0324651caf276a3b1e0a7bc2c5067a2ecc71632b0af43e14a607557a0c95a2c6a177330f25dced261d45d881589b4579ee3d0da28305a98459ce7a21105a992925365213799e974cf07)
(br 28
(batch 6 8 10 0x6bb1c41e6e2d3178a86bc5c2bc1e9645dee17d3982acc23cea20e8299cf7428479049315d16c3141838c719526bb0531ccaa0412e99c33867b194d0a14cf2b1)
(batch 7 7 11 0x29c1e5a4ed4f139abc1e0a2ac2aca66f21c498759688f1b4b25850b19222e570729ac49c9390bb29c2c12653abc1c8b849d5c57ce6161fb0c16a64e45596652f1361129a18abb0c2441ec2b6cc43c9ee42d171762cc1c53168751610ea5391ca41b95037accf22ee0a23c0a4a67911e8558d4cc241d3906222ed745ca4bc8912bc3cac60ee120a22c328da67838a2c8d3b8bd867a55))))
(br 118
(batch 7 6 9 0xaf08dd16c3235b43ca4630c4faed02391436ba0e2bc2bc8f8acdeda21c5d8ab2cc2c59c1c5d867176791667383cc45d966d71cbbc1b5820673ca141962a1cb04b19b90b2367784089fbacae0e1e4bb858e65a9b)
(br 130
(batch 7 8 12 0x176831941266d9d824d8f5983cb42ed39328aa22e7a08da4d7622cc73cd0432cf4ba625590832589991e11abcbbabcf447845ce6ba41c459232eeb3399e91c22d621030b46d762b36b841cc184de8b3285dd650220e6f13e859e835e3f030c78f979a3c2c2c6168d849a1753258bb2836d30cb440e3e1826f83cf4da9b)
(batch 6 9 8 0x6524615f378bb845792f2e85da2cb11622ad82873284590f1b0aba08f4f32d08bda7427d8acc8dc21768b0f2236e145ac65a15e15f37176478bb867a6d))))
(br 66
(br 118
(batch 6 8 9 0x10322a41d317e8ab26723859151564ce470b2388aac485bdcfed70ab40883a2c839e2b3157859eeab7eb0c5d819cda1af41207374fb0c43b25569b)
(batch 7 7 11 0x2acbb083a2eb34f90b2169b20a8baccc955b5c3386f2a905549057b8f7123a2c1c3a88394954324ce514a2ca4aab1105788458d66794aa48f957859eeabb1b0c2c4a5c151618eab2465853382d8e1610561aa44acc7b08584724d0ce53b1ac60ee11379d9379593b4adee54c2c5933b26e4ee972383943324bb2d295ac61709))
(batch 6 6 9 0x32460aac1069b55abc8b83fafe0645e362ec55b0c439361cc4f20abe8a8110b9a8bf1ae67a3c5a1fabb98883a4caf22e15e9b7baad226d09161898a6d762164726d5e9f1156b8d77788bbddfab3))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region36 : ClosedState 218 (0x2000000000000000004000010009800004000000000000000000000, 0x4104006120000000000000000000000000) :=
(br 95
(br 133
(batch 7 8 11 0xa7a1c43a445069e8f048a1d62bb1c612d719dabd439035ba2c969f623e8791896a1c1bcf24550e9129e8b71aaca99590751da3e5a50c70d1df61544b4e20ea8f4a8a18be653b9fc7b88b95cee9d2a655931969763dd4322b1794a2f0a1477dd0d631f71511671c848b8f75056322f534e9175591771cb4661c4a19dc2aa71459045ea2e2ceb2ca686aa9b60693)
(br 139
(batch 7 7 12 0x9123c13aac1bc0493298d627f4a84571eb7488274deb72ad16b315612ac4876a65642ad22b78ac8c3c83cdd6424857a48490d645662a24e435d38896a1c96af5522c67f07f8aa4455a4d6e2ac2ae62f108eb25e33b0adac6c897423ef265eb673378b4a3c4e91e9358cb64ee3058823add172916ec68b38fdb4126b194c76963249bd0e7703)
(batch 7 6 11 0x2acf243a54aa8abaca442456e246ab8f8b793bac4fe46073afaae4efb03cc8d56246ab2471f718ab1433997a14739a1d6e1227321d57237580e74d55c9c49cbc1c62557687a3824576879fc8df709095918935d845a1c49e76937dc1c8a8c94586487f2c63b354984e9fc879188ebac59c8c245660bb2b45d7d6f03)))
(br 100
(br 129
(batch 7 6 11 0x26c49a8c29b094d89998eceb109f426be99c8427743ae9fa484a3136b7af923999941653622c45a7c2560e858775ba6e960472190b3ec79d7cee9b5881dd0e9b142fd51a7483a2e57ce210e9b09b6098c398730e663429469f09f4293b439077ddd56228626ea7554dc83bee42e3085071439ad3e0349d22e8fa1d4601f642799da7c486768fa1d36c7)
(br 133
(batch 7 7 11 0x8f25a1d4a190a2c4cdf607d28d56426b08f7989f0de534d92755899d8409faed8536851c68b9781f4aa731e655828b8d3e8b13e639569b909e4718e33781ccb29d04ee34f890d047907310d0a7155a5423c734f828a7d2611e790ee7f2722eb2b99a75360f29d08e2aa1556b1)
(br 131
(batch 6 6 7 0x8554a7c5b5e24ed3e9b28e3c67693a4caf8a30c75f09df69397b4b533276932662a4599da7d36e3)
(br 132
(br 96
(batch 4 5 7 0x4dc9b4bd262bcbdc7bec21d362753eeb)
(br 19
(batch 7 7 9 0x13ae30e62ae3e1dc47d5650a148791bac14723439374bd2648d56215234bc4eabc54d562ae4e91d7f1efb25e49dc6147471172f2e897a6d3739877214a3a1e4648c91a5e4126a38e4e91d7c4eabf1e4acb7247312b695c865af3)
(batch 6 6 10 0x9b845d74952c321209644395d1dceaa10ab7191f08751851aace29a8a14b421d57435bc8dd62560e28b97e449ba4e2be567326a156a1a1c8c93a46c28939d67326e3c5b9239892b90cb5e643)))
(br 138
(batch 7 8 11 0x42cf424c790eac1908c48fbc8d3450e2e45c38b8cfe50c9bbed17392adb4438f3589e2117329fc690c73fa86720654a88bcbdc6c110ea1a08ab45d271431373fd6c189b6cde875d9dbec2873b0bae268791ae947aabce42a523e4ee2e28d6f22c48d277d88b799d42487116a158e4844794e18f1f4db05c759)
(batch 7 7 10 0x18ca5a1413aef24a1c2d95e10a499fa6b51828cbb4b51c19542accf51647d911461172b96a4e7329621e5b2355bcc4993e3c48f51847a8c3a93f518641d4cb5db68a30a349aae4e24c49a5a9f078a1c9d22ca6ab778ab09cb1bc456d274b27e52c506db5b2acb49b893127539092178ead6eeb0a33498790821e3f393881ae769f15f9fa8d5210e4fa74a98859fa4d6e126b7126a31469caae4ee3))))))
(br 93
(br 120
(batch 7 7 11 0x77244479bcab286122633ba940524a56265529312a52a163390fe575634b48c8c3895227e915bb8c2adde0ad9c5272d5bbac58c22f2b5887f22e7994db4aa16e5d14d645f7290b72e86f57da5221f68725a7f06fa08321fc45a766f20a4432a7636849ac4fe24ceaa122e22f21bf89b519237d9e54b15038d223ca1d4a3ed2707)
(br 125
(batch 7 6 12 0x58a5333127a692952aac9fc8c55897a4d8249c49cbc4a88570c8c558ab4287310437a154221c43af448d7aab3ce0497a461592f0eae124697dd4ae24d5f2d13c2449c1ca3aa60f2bd94897a1c52c4e697813289163ac44788f1629332af493aacda10a54a1c5488f3488f3caf4478479cd0e0ca42a3d26b124eab13915077d2f033325e5710e22c6f29b1c93aad4b0b)
(batch 7 7 12 0x42c58a4c1561622d4ac70fe1fd6e22ab142c8c75a3e38c7786f9ccec7186f0de9108b37ce676278b83a9434e449c84860949e164ec47ea7090711deadd4dd623cb771c5c438f250839a4d625054b93c2e5a0ae710de4550939a441b4e61bc8b9ad22063339cd2a51a14085c2482654ce3e2de2e0e295338455c6911629526a1e46ab)))
(br 94
(br 85
(batch 7 6 11 0x48e7e938b706f4fcdd233ca14214a20fda0a54f29116e1e52224c1b5272d38a2c52879246909c4b1428714589514d3ce0422c7edd49a2bd05231524624341090d050a45994124b64e1cca6c9df70b0f216f2145843384908867911e1f75349825a3cf2b14284a9e52309)
(batch 6 7 8 0x27c49e2a51c478589f759cc27e2a4bc7198f4785a2c479267784bd3e9384893126a983854a2c966f051cf290a951611649c254e65))
(br 96
(batch 6 8 10 0x31c0c6850fea5638c74588b48ce69f1944589357895252719b406dc6a50fe934d87f0f28f2068b206934f9bc40c8b95c9e0869b638b324cea27d0324c086c785849c0e6e7da6d4aa1)
(br 85
(batch 6 8 10 0xde3ecc6b124e84a167914a42c6642e963ed468b0589473b565f622de650d8f48e2e246b10ae0dab137996168513f799337d87dc8e123f48fc8e2e47c14e5a2ae53918abc8e6a093ee1687)
(batch 7 7 11 0x42df60a2fb35a3c50922284feb30ee4551e40d0e3bde218d090e248c4e877da8c1370b968a39370b045c2c8f212091528d222068720e79588a30fe37a4507146488a31c68b3cc5de207f8b8accb616f30533ee1681a6c3f91622a8b1174592de6b350a945893b4583a8b136c2449e7707096d1edb0b3c837962fb10e459c7172463789b1bdc7077886d0a22b9cc42df6f310b1cdf620efb81a6d429f)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region37 : ClosedState 218 (0x2000000000000000004000010009800000004000000000000000000, 0x4104006120004000000000000000000000) :=
(br 94
(br 85
(br 51
(batch 7 6 10 0x858835d98471a443491c8a9112b8e3a98bea12fbaf8f77e98c7da4682822b599cb8e2e565434e45665abb938694c5fa45cfb29ea18f79daa68710f23859c4586460a689e6e2c323c89e6121f657106a5141a7885b0c8e16e1)
(br 155
(batch 7 7 9 0x8b03d31986105e69108f22cea0e652916413c92405713c25c2164690b23c89d1e18c1a9a422a352c81395c82734f848c549ec247e8798a89ed4e13910823bd172d9177722e15cd21045891cca7337a14aa83cafe461faaf829153bc79bf43c9de7e9862e159488e40f26139bbe2271)
(br 25
(batch 7 6 9 0x10e20cd20570b3aa44709e445863488e323f0b1590b41877a4efbaf9ec1fa87309413c843c2d16216874e80e70b45822cc30baa9d43194a795792410b4398479969114c4478574fd652245c0c357858738b9048bd7d161225717f0b24d3a71)
(br 38
(batch 5 6 7 0x262709e4859fa282598aa447ea2222c03cf2918a82c906471415f8ae167b1164e9fa49)
(batch 7 8 11 0x7a17c3aa5a8b2ec827922e082791d6860f4b2911620ef5398cf2111209e49dc2d164e841115a08d224e413c9cc445c670965227b0d222c85db4ea1a4e61de7922c24cea18cf2af8890958924455de27761709092fb277d8276d327456823bd92851c61df4f1c261918a5a77612864e54332cc62e32498cb49c931a7c8e1624e9cd860a25a572b33124e48cee2271)))))
(br 95
(batch 6 7 8 0x17c7ea2c759061bd16730fd388a19f4fe22c7b48b8c3a8fd4c4e29d06559839acc42d868f2492223cb324d3ab10634190b274920b69309338a7485b8eee45c88a3ee309397bece6af)
(br 100
(batch 5 6 7 0x45582711f6275e72712688bbc13afb13b0b4982cb0561758389cc4e8a0becf225a3941c2dc69f)
(batch 7 7 11 0x242579d6411555385398ebe6509f0e5268f0e248e1620f417eb8c505229d0a5d85e6759070af349c44ee0e1c707a0a45fa6f1d640d370b38491775c9cfe1225d11c6193a3985883859a0a45fa830854794a155979e61c4e1499e4709bd5e06339b8c719ec4dce61c5c693222446aa4dc888b4cfd27849667a1c5c6655393703985b8c708efb49bc2151e71a0d3efb))))
(br 118
(br 100
(batch 6 8 9 0xa10ea24d430b136b114613a9b5895285b0c9195b4c493bae2e45c2166215c42432ae498a1d06d22d34f08b38ce6c2116712632d0ceabccea63517e0af412d32da9c9e16ab)
(br 95
(batch 7 6 9 0x1c6160e4aaab0a93a81fd1f0b49859a471711649a470b55a8448d5614158656c3838a107d50a4c4d94b7eaae169d2d24b61658523398f1143558ab96c2eaa48c49cc7070b09fcc61fd664b647171022ad2691c2c42b1)
(batch 7 7 12 0x41c47a94a913a54a1c284059b08d4728515252924b7cb4296c32385aac24e2e918a9143528508309524921d3caf0b2163bd0b45ea627a65becb4888a98b96322b4f85c8d564443294a49c1c58552758a39576195c5de2bb)))
(br 126
(batch 7 7 10 0x41cde175529d08fbcc8fb8d3a5848f8eae352c142b72b8b95710b6910727858a0c2c22e16a596891216a1086a582aac069a0c2d5638c415077185b95bc442cce4ac414cb0b38c1aab52899bc482b0c1ee160930695502204e6ab50aec4b58625aa0a6b0b558931164ac95c1ea6c30a59d616ab50828e0b610ba51a4495ade2163b3aa844ad052970b7baad3abf)
(br 130
(br 96
(batch 6 9 9 0xaf9e93493aaa6d14a378c39699481117528c33869a30c70c5e6e216a50a51be2e2b71742e5a4d1c2187172172d529b6a68f20e246c35989f53824e3737d841bed2911036187136c25629d)
(br 100
(batch 6 5 9 0x2168f38c2e840a4d3a40c51bec85c1d42bf0aca149a01ca13c53aab10a19c91242134554fa14fa0c393da45a4b2272b0c1c73952440ca49bcc253ab1)
(br 93
(batch 6 6 8 0x1b616ab1e2272559684d99421e46f126a48c3dd84aa4b616ab36ac420e7249c93a72555584db8ca0bc65aa5)
(batch 7 7 11 0x1421ec3f914693ca743d90b4e89d11f9ba467d1394888f4e96448cf67337ac49690742d1e245c6a5096cf49a2441bcaaa109122a75061d41bd0ab1087248e29d21648a94daab10b49885a3d8608f57cb43a9b556246a3216a10a10cf272687150e7eab4e840aac2a89b369fc84a442ac864fd369d0aa3c4da4881c4722448126da53b431c67d88f1e26d3f92249c8f4e9cd62bf))))
(batch 6 7 9 0x10b7db042829126d5607ba094177aad7611f172be3292371bed82122c31560fe0927f71995824d64cf428d5642c558f39ed0d861ec3cb8caaa82f15d8fb0f24d89b7db8d832d)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region38 : ClosedState 218 (0x2000000000000000004000010009800000000000100000000000000, 0x4104006120004004000000000000000000) :=
(br 94
(br 66
(br 100
(batch 5 5 6 0x83126c70f242c45d0e1b47aac074f225f61574fa10eab12782a4d1e9f)
(batch 7 7 10 0xc28e9e4912169d1fa23f214191e4862a5a4b4a437d1df5588cdc054f29390360a42304bcc86aa40d0701bca2794f943aac86b21fb3727e2fb37ac9a427e160f29f2c9f6c30514793885ccc9fda60e2c62a0beb188826f550e6273ca7cfa1114f93c27e414fc149b823289e5062671140c558aacdc8ae74e72b222938acc545664305a1b8d4efb))
(br 72
(batch 6 6 9 0x11e9f2162fe520bfaec46d224711649d47d829f59aec45c608b64afc38ebb11548f317f0b1292fe1731559142667dd762215957afeaa262bf64837a7e0a35)
(br 78
(batch 7 7 10 0x2fcaca0f1d08f24e5961683afe632d1f60ccbf3b41f62f5fdb6c24141cce4819df918e90b15683bec8387315da992e062ad6114bb0dd442e0642c6f5dbe8e327f5d32258c2ca5c1e5abf989944fa0e42d5664561296ae85bc0e3a16e5d1864f175ada0e2f96cc57e35)
(batch 7 7 10 0x719ecf2182794f8579e5568f10b0e6288352aa5157851639b57e0763f82dc2d8e7d0722fdc223d763f9941fcfb1610ab53053e914f293088957214181f64543a0d260c35fc5d1107ecc57f2927e328435f93f64b8c42c8225b1714f98c2d7eab4591106f4586d55afc4463a0a44196ac48886321688aad7e0cb5d588d51ea9))))
(br 78
(br 118
(batch 5 6 8 0x42c918a978841a46ab85b0c5852d5989325a22e7ec383898849a847baadfb4b14baccb616bf)
(br 126
(batch 6 7 9 0x22e26e16ab22e42e6a1270ba588320a2f10afc8b9e222f4b1ed27829522843aa0cf10f19a8d30555931131968a9a39d49892651ce7270ea42e4e2ac82d845e2103faccde1fca93a8a9179757ec3)
(br 96
(batch 5 7 7 0x40c53a7c819611557e1267b2fca2b712db48135f64fed35dc8827739819ec94afe3ab1)
(batch 7 9 11 0x27e552169bb090b213613aaac3d9265767624c85c1e4e3ed0b84ac438d03af878a2c11c9d93c49dd67bd5c4a811235a51d9f9d5560e51d08f54ed242c96b8c328df09ae8819942889653910736158afc8491f1bc9a995561bcc726b61858bf474f313f235188faac5bd5c27f91948afc742c63b659c8498ab49d09be9a6c2550bf5189aac58e4d4b0d2d66751660dab12962ae7f6184824d66b18e99496c3))))
(br 118
(batch 7 6 10 0x5860e2b21446b0750b0c21d8621c9327e85b0d422cc47aa449b1d62bf0a99590e8b8a1162351625185b244d895d8426755b0c2c1fac9186f1b0c1c1776178893bbc455245ca3152122ab85b0c479263ac933f830c1c8754afc9fa162fc0c496052452617f0b1231755aed42750a148662324618439f592a910b2ecc998a86c230c22eab758fd85b26b285)
(batch 5 6 7 0x83b0de241c1f47a51d8592a91663cd565d91726a4d4f355c158631caa93fb0aad92a1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region39 : ClosedState 218 (0x2000000000000000004000010009800000000000000000000000000, 0x4104006120004004000100000000000000) :=
(br 62
(br 94
(br 95
(batch 5 7 7 0xdb0b0ba292bc859038e9fc3ec7d94c2e57a44479034452923c8b921858e39690d16a9)
(br 100
(batch 6 7 8 0x42e4279206126c785b044588b85aa488a444784171871a7c54aee0b30b60b1d4b2d1825493d5a42ec849098e612453e85)
(batch 7 7 10 0x9f294910ca27d8e1d6913196e6f1594f89f0b7458b0c2d8ea5908858e31272dd0da424de60c79d92f1ca4e1761589e428e8b5289314a499e46f57885152e30c1498870b62ea4d4a31ce1429e44451671870d56c242487212932c9954e06e38cc28508f14aa44298e8295e152830e68f969bc6388f488c712649528c7126258eb1372b8e4e62702e378b251429e53efb)))
(br 118
(batch 7 6 10 0x9106b418732756e296af13a31d621234b8ba4c2c4a22a4ea9b85b244d88b5ba462868315e0527f639425853a938590b276c975afca3a460a57ea6ca7c8c2a4d626d591362735f7898d622a447cfc4e82ea2d53475fcae0e48cc91614eafe16c3)
(br 82
(br 100
(batch 6 6 10 0x2c4b4881a6c1ca1562630969e445cfe584f2f12094218d5e11f0b10ae30394eb0c638fb318638e420a7cfe9313e16467013329ed3a9b58c1461882abc82b0de2fd)
(br 96
(batch 4 5 5 0x4dd8e1273d09b49ac5f715)
(batch 7 7 11 0x3848105b30822de652e2e3cc45c5e77613cbc4798459762a48c91bce0aa10fb07b79849bcd434f8a883bece111e0a61c9e40a67f0a9bd270b82ac445dfaa926e22d8e21417d16791c9fa2da38ebb172c251a5683bf4908a3c85e7157888b9e691bc44b4822475d2b626e6f61789e44d86d1365b208a9e2426d3a593783900a6509d4d964f2b12164a5267890a40c22e730b2169b63a860ac3)))
(br 78
(br 126
(batch 6 5 10 0x13d50afc45de2206938288bbc55216582a856e20ef127a13ceaa15fb0c2de962724ede6af82939041432b70a4aa40c39afc5f8bf3ae547361509052a68bb0de2c9)
(batch 7 9 10 0x1077d93b24c9c9270785ac4244de26c26e166f10b0ba4ca60584aa931c9dd1e26e4d24e81d7d6ebf10e2987b0aa9f09b9fa055e0eea15b82aa7c2453e6b15e216b7719ec0a7613c82910b638e51e930b210b4792227047329ecee9b58b241268b508939fca1a6d661bc24c9c959537025136a856e42c3f881adcf641c576531f4dacc35a3a26c930f28747420f3fb4883a6e7b631d969269b562c3))
(batch 4 7 5 0x2a416f6150b0c508b0a8552c9)))))
(br 82
(br 118
(batch 5 7 7 0x4adfb07050502852568b55c2c205162ac85c5d0622ef11177891c2ae17233c84dbc562bb)
(br 126
(batch 6 7 11 0x8ba16ab0792992719e0a22f4b7988bc148bbcd66c71177880f66513b3175db09b48222c41ec6c72ea4c55a0e0abb15625b0b10620ecf17a5849d570b7b94147c42bcc53ec249d43a094394c2e0ac3)
(br 130
(br 54
(batch 7 8 12 0x30497939a3c2c30def1f0fe2142924eb39055603185a4c0c4c390527356087b54c18a2e3ecb124e19d8e1693107235d88fbcc9ac2d87611560969b0f703608ab0838f94385a6c85add874f29e41c379073d994a7d767230cab14785b1c61893272c33058e2faccb447d364e6f622ec220f392ad7622d291068ba3d833d)
(batch 6 9 9 0x310bb3f983591674109b3f8ab2ce8222c609ec8b83da2c5e7f9c9943d92720f414287f0de83a2ccb3d03b99d2623d5e104ca20c42d8e933c85d9e48f1789138461a3e7a5d))
(batch 6 7 10 0x30c30cba22d564d0af2e9e21165d0fe3d2c4638bb4116339328bb09f9e906438f4f32d053588911368b08b9e9558645cfb246e112624d632d1613ccf5766d))))
(br 78
(br 118
(batch 6 8 8 0x262eb41c58c2c3a90b3c907049bf69622c6d96c2e62bf2462fe5622c5f90f612620ce6d3caae16c3)
(br 126
(batch 7 8 11 0x1171412982ad860b0b21640c499fc872888ba442994b28c2d56bf22e45d7e22eb748905256b0c5c4aec309798834ce16c92824cd460abc2d574114b3ad864e0a37988b95c5c25c2eda41c51eda15367a0c2e6220e6f216ab165828829bd560c4731d5315f9b48293915e2e83acd2228ebf0b72ae4ef317e0d505c0c2e12c3)
(br 42
(batch 7 9 11 0x6d14b0c9e93d3ed2747de43288a534ea0da4f1486d40d8491923be859b06ca42d7510bb2d36822137d1821d5862f94a44aba0e42c60ce461a7230c5329b294b1070b794c2c72bda7f57b08838f3b0d6c0c17ba4ec34b16152d8739be8bf15630c739393c5b8ab4de4f410c32066d27c269b81)
(batch 7 9 10 0x2fc60adc3a8b737ac2c90f20ba81578c34a414d5fe05627f0b3608b1d345fd77029b9a8478f31b9b485b1c5385bb0cda5900cd96a623eb231ca6aff0251c4c24939273a86d27e755f8ab13747e0685a6d86062750ab304cb396489b0f60f64536b0d6e91))))
(batch 7 8 11 0x21c8111e9301ec7985905061b52241c8bbac5f8ab96c2d26bb1527583dbad5e2471717f0b55b242ed234ae0e0914cd3e2a6c2ab85b0c5985860b0b55882aad7645c7bc2c3796e07275558ab425e681c14266a3aa60e8bbc5862ac4fd52670594082d55c259225691c1c0b69f2a423e4f418e52355c2c42c4ce172355aec8387708b945529133842e62ab45b25da85))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region40 : ClosedState 218 (0x2000000000000000004000010029000000000000100000000000000, 0x4104006920000000000000000000000000) :=
(br 94
(br 97
(batch 6 9 9 0x891532d131a1c8d0b2629e9452ce4648cb31124249e220af489e47ecac558fd4ec7646274a90fda19d423c859d5632b96afc7989341c9cd0e3a13e25672fdb095912b3f3ce4305)
(br 117
(batch 7 6 11 0x47c909219dc0c5b8a37793b564be56523172864e50e12b5950e7b23222243175690b05dbbeb317b1885cc6732d0915b890ade065142b52b1528b119190b1be5abf0515deab15ab78ba2a27c518a322ab428e229596888afc27ebf55a442237f55a544495955835a256e9f91b2424e7697a3e49e2a4f44394f6d88bec59939919478d8429f6161bc8311254ce64305)
(batch 7 7 11 0x4456e4455645485da5317d885bec88cdc4457ea917e57622a36490332440d561464515623d462d64cc4599699b8a2c9d235f8ab11ea364c463a912469084ac7d124887bccd2d24e8f0f21e52d9391e5988824745c1cb61644437acc8fa22ab10b9588ac46763f63b231112b67623c9339cb57e08b1125f0b20e85cec9095927e6f83a17277d89caac838bfa3c2c1e73f15739b0bf44ec760aaf)))
(br 86
(br 100
(batch 7 6 12 0x147968a383883bee06051df73bbac1d4e147078ea6c1368bbc94351c4ac8c576f337ac8954de7a51c26cfb5f12b23b088711651dd66228f590875184545d746b5f64f44fd36fbafd844384d8a3db4aa79bacc44e24c51e6efb0933e89bb0cfd830910a2152624d0e1f6550fb2a9170ae9f439e54621651a2c43a557e22e9f25447e128bcf4bf1f678a8d56eb)
(batch 7 8 10 0x931d69d244458eb4a9222565abb20645dd64b61242449cb64ec10f20de758487313e8758848dd6ab41c1bd6222557095d826cdf091d642536ab60bec45d6e1d71722ab75dbc446d0b579478489312698922fb438931d69d24678a456e22c9524c4993b37837a2c5e9116e3c6f64543fadd124544886334c2646eb5588b1267d08b498934aa1d62bf))
(br 106
(batch 7 6 10 0x26a2ed4e55c4427c46d6ea73ea444264e5f909538bb1270b5785585ebf15e24d4e7d48b04324ba23c6497464a0b43968ab10555a6c2ad12b7222bb2632d36aa45991722282a448bcac8ba0a98bcd56166790da24656ab5b8a71eeab60857a0c5b8e64458642c85c455f2b15e5b8ab14c8b2626d17a457e9d)
(br 78
(batch 7 7 11 0xb72c48e91d55961169aec2562bf156bd90723a47ccc3de3b39789352c6c247455ce455e445799d2466911d3ad75359f91b0f7b2c7672f11264fcacce4ea2fcb32acd36125b0c5887311e49abc95922ab5f87bc8c23b237bafc28f2d5fc2c59c1cb4a122aeb21579120ef123e2c455c267f6125c1586fd)
(batch 6 6 8 0x2ec829054db0c61847b0e0ab11622c455bad92156a9043b24fa84ac586244bb30c48d0b619694257e1bcbf82ac5fa95)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region41 : ClosedState 218 (0x2000000000000000004000010029000000000004000000000000000, 0x4104006920000000000100000000000000) :=
(br 95
(br 100
(batch 6 7 8 0xb1121438b161aa423d1d5896178a7409d5b87f7dc254ed50444f675a4552bd08ea745bc2dd621c8f22c126c1348988e449916415898e12ad)
(br 97
(batch 6 5 9 0x2f45e8b558a4c5a8b55789158a548b91b9192d1063c51e5bc5d6a4760a47c5786d58c2dfa9d08b3a8950754aa463e22c27516409d45ea4562a9)
(br 94
(batch 6 6 9 0x23a28e16112b704d85d1e4207c438f2952a622eb1261270b5888324c4987543c2e22af0859d731b18932dc57c8cfbb4903146eb09377abeaa1de6f06f57a2451cc4f223b692aa152ebaee060a91)
(batch 7 7 10 0x4896a4760a9d1262889390824cda510b32e8df3148ab423f2384811858734260a4756111d5bc248291f116f7848a3abe16fd4e849c2d6a2168b849c5c989563a9109321c520a48a21c49bbd0b32c255ab122242df649c2b6aa8724e935784098c24d4e910af4185b9bc9348a7418d6e1e4fb43ab612d5))))
(br 100
(br 83
(batch 7 7 10 0x8a5ac8499c746097a22cb10bd1665e40ef2c152c44131c6bbd4a1ec46f1aef438b527b8d09f90cc49b858ced3f1d4dc1c5889321d2113ab76a88710e165aa270329250ec10c132ac55b0903da9a9cad45a56af18e84eade1305)
(br 91
(batch 7 7 8 0x811591d23f3f3dac48291b22282ccd3ad5131262772be638184e63ab182ad4499861ec4883b42bad7a1bc6310531ad53622e446672f136b54153a8904dd765e0fe9326c44d5642242eb2884fa144382b4da7562ad)
(batch 7 9 9 0x294104bd5284ed4ab12a60a8f0c152a6c8482d11e2a9043c87952d5d6247445c5d0b9782707584a6e42ad13621d2a0fe58a55522be4dac407960cf52ad5044c5eba23c2231d1d58c154a11ef313626cea1367590c1c4a8354f89f216b147c5c41d3623641ac88f09f83a6de223d1d58c156ac3)))
(br 90
(br 97
(batch 7 5 12 0x27c48c5b8dbdc07752a471b7ba248f083938a99b89f91a549691722f3790c548e89527d5253456d1bafbc41826f158378eb6d33cdd3707045ee759589434ae4291c2c23739ac88ea6c4d9d66924675a9aa978867216f34756305)
(batch 7 7 10 0x243150a344c5c7bc8c91c144d9035b9072765296f0b96875a9c52abdf626c24d621f6b185abcb72a89b0514d852a6df6a711e3ec26e77070b17dc2d26af12640d2d4dadc3ac109f59982829170fb81cbc47b054a1130b4ec41e6f270958589516e930eb040c66b4a8ef49ac55ebd))
(br 120
(batch 6 6 9 0x4dab441d5ab10459fd5a8a8b112d5992954cee0aa51368289358891cf4a789b476d247673054e87e8fd3ac748bbdc2bef78d9612c339838aaaa5d62727f8ec154ac3)
(batch 7 8 10 0x2dc2a57a2f4b291096a557b210b75e89f2b220dd755908a52f479a3ac314e5e98761589e426e7e758a50f6fd0a9cec4eadd4ab3638a52c58616d245d6895e9bc1e43cc255a036c2e12ad5885890b2c4f2ad10b588b184c154a0a720c2429d2a26c53ac55aa50794a94ed5608598a73cced072763289f23d4654c83578ad14aa31cc2c3a91e538a7146a532aa57afb)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region42 : ClosedState 218 (0x2000000000000000004000010029000000000100000000000000000, 0x4104006920000000004100000000000000) :=
(br 192
(br 95
(br 94
(batch 7 6 10 0x13112f8188b85d54618755f5d7411d62bc3991e515680d4d21ad56510ae1346e50493b549679488b429d6e29c7b418a956854905861270b07520c455f610a948b1c4752208f55a462e122ef1f6159b1a4683278a877c55fa6f)
(batch 6 7 9 0x8490e50435a8c49e16849455628c858b7a38b761a45aa9d16e13b0b12a20d3b1761ad4488914390b24cb321275e540b328a46821d71578c9d6e0fe2550e274d2eb23a49e1649c2564f598aa4556ad))
(br 120
(batch 5 8 8 0x22aad15a3c8912a4ad97a943ad4114b174465e22aad90aec45c1fd3a83ad5eec3)
(br 125
(batch 5 6 7 0x2b41467956a9420eb5369094845064e83a455abb242244874850731885cbc57c8552bd)
(batch 7 7 10 0x52837892d54eb0c3be22145599454eef7117b9032b3172aa9dc4642bd0f215abb13388af50e30c516b251622bd7bc8c319ee06b445eed56191115b155d83489261115779e4454c23ca1c4ed4a14d8649e22f71661164722229cdd8611d5f215ed04979034857a2b707243176185ba7430def3191875c5475c5c56aec0838bbdd3ac30b7126c3908275eec313aaf28842edaaf176a530af682b5))))
(br 36
(br 94
(batch 7 8 10 0x11527c1b6f22fd2db690416a16b2f85d1482af083d14fd5d9054fa945a8af91823abeb2512164a8a9126539cc318bf5497c2ad52af055aa6b2c320c8429cca03aef0a95da1c3ce8a2a65af706320c8556514a789d8e99c578938e9d57f11)
(batch 7 8 10 0xad10b568b09278bab5e2a5093568fd20a20b1d41a7428d272a87f43ab556bf0fd4a93e3adaa1544db556a08f3a89543aad5a29c7ea1c7ed04fb2d44fde22c2f18aa232f084c7c41c1dfb0552aec020bdcdaab6a8d516da0c14a79e254e0b1d5288bd848bcc440931a3d344989b3a90226cb4415371d5a883ab25517e18d6b31083a16b5a0a0427cbf6ac453ac3))
(br 49
(br 144
(batch 6 6 8 0xab3ac61aa42ac8126d86b516e3984aafc558b7498b74fb25d6ad156128b74988ac9d2a584874f84111155a541438d9e75982a7d86bd)
(br 95
(batch 6 6 7 0xb716ead0d556a1c2ad1e2f456aad2a475092128ec1497883a392d3cc453aeb22a8f8ab8b88fbae86454b0c5e56c3)
(br 130
(batch 6 6 11 0x4edfabb27eb68d584adc91a3614abb9d89b1753f676191a1d7c8bd763aa5156758b2937438eb2450d538eb0e72f10ab4886f1fa7b30a5d5d8b70bb5bc5dd62871b11b9c92d28d658741)
(batch 7 7 12 0x8bad5929d0ab5e855af59211555af4c9156408c9156bb20c9d4a454c924e2ad3a8161d045297a17aa755c4427d09568a50f352ab5761348ac9d7a13a14abd308b713a206c752af5234116e2b4c317abb83a073164a1c4457a15b3b11d52a22276a58aaede2454759173591d4557ab714a3c62abb5acbc8ba565a88ea941de36b56188e92388aad7af7))))
(br 153
(batch 7 6 9 0x15646d6e46d7627cb761c145d9ee0b583a74fd40d84476062f477b244ed3ea316af783cc41eeab06d5ba745bb25aa2dc2de5ad519213bbcd75e31d52891bdcc90ca1e6f755aa57b1117a2a4b520ead13e20c359569f54af6b230c4dc0e6321)
(br 166
(br 93
(batch 6 7 8 0x1aa95082aadaaa91055b81acda9b1363ba5586b503fa455642478a456ead0fe3ecc94392d4565e2d47dabe42bd)
(br 71
(batch 6 5 9 0x136c9096af55626d928714350587050afa096af7028af6220b34eb0c40abec22bc2f5563253ac3a088715250556af1565048bbc53ac3148af16a2ad5a2be165518640822d2269559fc55aa42ebf)
(br 159
(batch 6 7 8 0x1552ab6517a619376d0a9b0edb910a2b0edb8908aaf55e2364d95540c7d87612ca22abd5796d1278dc7d8741)
(br 170
(batch 7 6 9 0x952a412a9b96ad410ebf8495ead0bf618acb0e2abd2364b6a613e325373117f099089dabc5fc26ae5b4c1dbc41e7697d4cb6caec6370ab5e828ab5220ccdb6df211222ad870b3f8ab192b54d8bd122acb0d5221)
(batch 7 6 10 0x648a72b57f212de56efb41064df53a31cc956843b257a0c983a6d6b3121296953a08b7415028885eabc565579b957a0b0d2a46ca9aaf414152242c4f192ef31d371f17a2464e2fabd15e55a745ea7c2b6127f15e9b0e82b556bf09bb1b24aafb)))))
(br 94
(batch 7 7 9 0x59a5420b475b926a70ab4a8a3add4e5f055a2d3e1451d3f827c6e6704191cce5590552c307b445ee0832097c2acf60a637309fc1695682adcf21927f4aa942a64e2fd8e2fcde42c548dabfbe84aafd390a95fd16da42c4fb24ae8939e55654afe6249c27e5f15206ba903458ab7bd162291)
(batch 7 8 10 0xb504faad8613e55b252a10275b0c3a8f33115630d2a30d314d9356a13e373dc14daa9514118f595189d98741828f54b2d236206a7988c31ee237313c864ab311518f54b1d16e27c5bc5c49d924ed7eab758c91768b14606f8b94d7622b2f64bc54a2ec45d6e08a2155afc5d893add7f4116e4bd762dd155fbc522ad)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region43 : ClosedState 218 (0x2000000000000000004000010029000000004000000000000000000, 0x4104006920000000104100000000000000) :=
(br 44
(br 97
(batch 6 6 9 0x49c0f2631253ad511131af441c90d064e0f6b1a2ad44d8445561826352cf5aa45c7b4856ac91222c4a0a469e2461305)
(br 93
(batch 7 6 9 0x18c3cb24838fda1a9c55a1c419562c4ab9dabc908bd1f69b8a891c166a4ac97a3f150b4d5cbcd8e5b1777bac1deab5692309f4dbec8f91b53c154a25ad512d40c15930910910ea5648af8c9a692184bcdf623c5a98c10ea59e9555727)
(batch 7 6 11 0x3ac4f86f3f9e2ad16a2944387f13c255aa70aa27443c2456885c14b0cfd3a69758a3528ad2d484a7536ab10926daa194b5010e7356cf6120e6ad52b254e29440ad55ec1088aacc63ec51b24889112be5ec1758390871067955abcc1528630eb51c143bc7228b112232731aad22bd)))
(br 176
(br 89
(batch 6 5 9 0x41562ab20eb516a730d22b4f25aaecc10c322c855590715f4108a9e55eef5aaf47592b618ef126bd30d5ebf)
(br 143
(batch 7 7 13 0x12755a1c7882ad5f37aaafc1bcf25064e48dd6bd1364dc43d5dd6c910226c5da12af1185f8bf1e269205928dbac40a122feaaaf08e44648ab82ac86875dd4c85c5eb22ec46e8359282c31e26146a7ba964e51c205935911778ad4a38accf48323758c920a7ea053d4de13770bd618b505b52aed921d4b115ed55fb04578bd20d762c5861d6a5788bb10557af493b0d6a30c8198d273f57e73)
(batch 7 7 12 0x515621861ec674d3682b45ab1186c13a8b5409243f5765e9842f4c2325026917a304792a861a28bd17aa313591aedd62f482bf586304c984d546191729d5618c6930c6ac243498741648ad1d6bb7884e8c3398e49d8c349bf60a4f51115b0917a55869205862f434b254b4110b08bb1f6fa6da6762770babc1446d625d84964bc6f235485885d5dd684ab4588a577af45ea8a848a3a0eb161bf6aa8f)))
(br 32
(br 188
(br 71
(br 132
(batch 5 6 8 0x324214649cc1ccaa27568ab2ec42c73a185d20ba1a3afdfab114e29c154e6bf0223ab255ac1)
(batch 7 6 9 0x1051e31527653455e772d93c2c9d875bbd3e122c939c5c2a57e5e89315a5ea967654d5742c648af9ec543dd4a17af7488de4f4127a192a53adaa17e750eaa52d247cf731c9d7b1123630453b24968c92ec9d4a30445d82ad7585509164a947e96ab125aab618bd414ab0c651cba2771f46ce6bf05d8a8ef85ad55f59))
(br 125
(batch 6 7 9 0x2d4588b152ab4528771ed4ec119230493ac4da2ac589d65a206eb10e2072faa8dc8a87f116878498d5abf1278aa0a2c460b5491ab612bb1e6bd)
(br 143
(br 8
(batch 6 8 10 0x2133d2f6426de4f6c7532a61d687a3911a6885d1e835725a0c260d5eee2acf3326de2f4bfba87ed1d053985eabc588ad2c68ebf12da0b24bb591097ea5a5056a0daaf15e32af420a8758b0ce755)
(batch 7 7 10 0x4f4b793db1d4c8885da0c7f156af9e947a0d5c399051933d4b4ba20c31bbd7a7ed6485840abcbe454519cc88d8cbb953b1d666e4b496db457a375915e2d55737338eb15e40dd7373bd5455e2e46cc19d856d056307516a775785e9742f4baaf16d664e17e54e0ab110e2fd56ad177ac8b12eb261223))
(batch 6 7 10 0x1d62f24249d566716a0931eb258648576771215d8b55e89f2f592a7212978fd10b5a9deae212670da7ea12a7a3d5422ab5618850eaab5e92f2d3534d593371094881d516ab758ab24ec0ac586bf))))
(br 200
(br 71
(batch 7 7 11 0x792ec1e57a5f9cc24e16c1122608c164a94083abcb6162bc41522a520eb17e90b17efda7b0c4cc4465641e7f41b289118222b3d64a96d20b52e90ab1182a510247e5a4edf6af1762b57e2ecc17d8d564a46b32708bcf49a454855695754e7227aa5888ad4442b52215a753cb06b2eb1920c93985513ab42feb2fd58857ab58309)
(br 125
(batch 7 5 10 0x257631376907f5683ca9d825ea945a5626a9552aa1d4bf2ed622710b58b055b0926e4bc56b24c125e608692b593434d8c941552eb0795393b244a3dcd150adacc257e41d155d87906ad6576a6974566122838d52ab59327)
(batch 7 7 11 0x32b04a985aaa757acb0c2e70b5eeb3271055899309141ba939536c651c51ddc9c90988d8eaa4fc43952af27aa6939ab921446aaeb286a3a7b0913fa98a9cf6121574d75b0eda5ec849535d90964d5c7ece451f1e54eaf2d23626ec9ab8d59cdb4bd9819995327b4105eabcbb05ab8fd9cddc7e8bd414e6414c92ed8eb211)))
(br 125
(batch 6 6 10 0xb10f245813c85461e4a553ab4648b1368b5968ab22a2acb1849b4858b18489d5abf0ab10597a6dd626e12454a3c264ebb053b54da29c9d9593ca948486fc0ac55ac114a564a741cc6bd)
(batch 7 8 11 0x53af47e8fd19ac445cb63f6d2f122a5362e9ca13810bdb68c317a6309b53986932d8a71d6a35fc846492d1926aa67593c8a5308c94e4648fd82da5624251b0a5b4a125a52305c0896b540bac948af62245c246d2b11fa559d6bb08b8eaadb4b25e28f))))
(br 20
(br 188
(batch 7 7 13 0x828c95285da940341133618858c384bf4648bb528871dab4bd3a85e96a2bc3a8dc5a8b4462718622cfd2d43a9925f88ce63b1666b2e91105f9cd5b0932ac4528bb212bf1aa5e9ec649663ed7615b095f98ccac10af3554a691623f4ab95884c14486865a9ab2d0ab84bf576294529b5821a41661d77abc42e8a1be5a7ea957a61)
(batch 6 7 8 0x5494a29452c7dd6bb13d34b2414a695d80416b555b4ca176a53cb040bb55c26aa1fb091925d0c93f61275ac8aaab2552b25d21215b09b499472b1))
(br 36
(br 17
(batch 6 7 8 0x9e9dd4528234869ac82b2772eac68ac313b55869276ab1d93b0a364c44caa5045ab40cc775f9b42b53a655886d0a752cec64a1d8309)
(batch 7 8 11 0xbb2f44b6be571625d055aecc269141304a2b0e5a54c8b94384d7e7a651566085d535930317a61ad407757bccc25886916a2bd7a1954a610b52e90932ac5760c6652d58206d58aacb56184e9ec304e66316a5d1a5936d14a18cda308a534860b543faf64249c4b54a325d6d50c2bd888309a458976b25f))
(br 48
(batch 5 6 8 0xb516a2ac5d52aec102af5f94ac107a1a8488d42187f2b8f5460b3076f32788621057528f4babd)
(batch 7 8 12 0x174a092724f41369412e8f4a0860a4f411e895da43188b98ed23315a2b6823d3281a8c9294a2db677412e93cc086b0f1419923715a30cc9318f682550bd2e82ee823d08fa085da9541169942f41a876825d2786452828d055da946496a9d2a8b50b1618b539cb45788682a74ba810432a819886ef6a8b505d0b51693c669d4085f9866486315476154330de4ac5a3727d052269)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region44 : ClosedState 218 (0x2000000000000000004000010029000000000000000000000000000, 0x4104006920000004104100000000000000) :=
(br 120
(batch 7 7 11 0x12758a443f84591c5397a945043f9bd4b15058ced4a90c1c0eb2cd22b78a816f4d8d94116e2dcda4c4ab4d93a462ebf047852d4c5298d0eeb07f52852d05d6918aa0e2c413adc5bbac588b120d0e116b120c10eb1b699522a58baec27c9889390adc54a8dd622c93a8c51ac54a2962a4ec58a960ec9)
(br 100
(br 60
(br 152
(batch 7 7 11 0x22c13a1c2aa7f51bac439e69b13e2950a14e27216a514e9b4595b09c22ca731a9483a6d0eb1021d16a375842d16a34d88f22c55a6c25b5f4dc1c3176d4d890a6c970311649e4227d47092182aa7c2f4ea5fa3c4d84dd74ca26ca32aa2c31d3642451c1c928713917216969034ceeaa3037a177581cbd4a4117dae84ddf55d9095f09b90d944dd772225aeb1370742eb251)
(batch 7 8 11 0x8f22f2f5644f8a33a82177513d744de6a4d55375db7121154d91545d3eebacc8441d1722e42eba29e2b596089b0eb552aa21c555367513c2643910874f7222148ea2ea560897a1e822bb551554389cad84389ebb899096404fa2c2a55758acd544d89e1222ea558852c5c478ab4dc2d8361))
(batch 7 8 10 0x20697d7416612c110943ac41fd4618c41d36870fe998ab2cb053a6903991ea326c8b936879884da425910e1acc62888ba4687484b2ab60931294528d604752b1ce64914562850b116331528311249da1c588b245a951e22a9090397a1d360931722c19c87758634dc844dac55627485a3d7e09b438c45110eb10fe52af421c5b18898a6ca226c4d8ab20c25628b10e10e5175aa54675))
(br 95
(br 72
(batch 7 7 11 0x1810d61e9410e6b13288c5882f62b69c0843ac447432c56d3810bd2add64542de2a42dfa6793d06f202def26d939bc328dac1081c741274136c9cdf810339b47332ac722412067e90b7582acf28b16e16e530baccc8842f2355559b61242d3722e85d064f31)
(batch 6 7 8 0x28aac43ac443887609a41350e246eb6081ca1d6223d526d021cd2bd57887121a99278590b60aadd6750fe156a3458b12ad1e17a651629d0bd18855c2c4936a3d0e79))
(br 125
(batch 7 6 10 0x4844e288a39d6127906f15d4623ca348a943a92223c29a1c29a9449e16913c96908f85cc423e1709484cab10a0d7c3cceeb2838af25a2be5ea525a49d223985857c1c57a8f0b19552bd09109179d064e83858a1ca394791831d1c529a64ef309131aae12bb20e2be1642d4a4544564e4d9ac498794dc855629c31e172714e1d42937981063488ab428eb7932c2562c1)
(br 85
(br 96
(batch 7 8 8 0x9ea1c4388bcf5232724224287858790b255e3e878bbac24c9b9083dd2309938a0c7c8eace7b370a5368294733d484b208e6d49c21d4b171270920cb42450e4e5159e88bcf452a2aef42c42424425ee3ac7bc26d24b1d68acf40723)
(batch 7 7 10 0x27421ca2790c640cf72ca449083cc866e0b33949c93a5aef10e0f34148ade2e10a6924627a59a0a462a07990baca0a9616bd0f249d39488a596875a464613d438d217552cf4b3418a8b105945c8e12bb))
(batch 3 7 5 0x83106796aadcc1))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region45 : ClosedState 218 (0x2000000000000000004000010809000000100000000000000000000, 0x4104026920000000000000000000000000) :=
(br 93
(br 86
(batch 7 6 11 0x3c5160df0b45cfee107f116f36389795ce107f1d90b3030925bcdf64ade2a501c8571b562fb22e9dbc54a7681cafc9d93b16347858b1236bf8b9fdc2930c7968eb78adc244424f2a5638a53841d4f28314a1d57e732683c8e136adc52b1c66ab)
(br 118
(batch 6 5 8 0x8daac8d8ab9dabc29646d572748a145659213e3bc2c4fc1d361ec40a7c85aad5e7522a242598583a8e5170ab107271373b1c9e43f8473684733a565aa5)
(batch 7 7 12 0x1173ec788f12e89f07b4f974a38f32a99d2b2d078c5caa1cd6e10b4107949c2dc21f68bbc427cea838f1126b7758bed044cd268dc2dc34d3689797e2dcba8109f106a50bf49b861610617e9370c2ca3bae2e12b8b847a7c4193ea5859cc9b450bf7094b1b96ad44ccf14f8a74ad561473ce12c942849c1c0bb4b4a9632b12f8491796bcd4afd)))
(br 95
(batch 7 6 10 0x58a2c5b9cc919277d8d583a2e28c355c293858ab08a9ed5673959d48a884aad3a1f7151270b0c785d7451a0e52d1b85a75aa910af4861641c57c2daa7eb2449845e366d558875788dacc24d6707093276ab5065a24e370b7096f57caa9470b1275594651d26fb0ab7dace1221c1d5571515651c2dd6ad)
(br 96
(batch 7 8 10 0x5f15f230af8daccae8ab4e97947e5a10eb72cd6a2cc2590e10f618faad5aeb0799d8af8dc1c7d8ab7684facc8baae4f1513626d561da1da7552aac5aa6c0f69b10eab39ced5e324d5087484b21b55aab12213e9b5aaddd70b0f71562add615eeb64a1d5b09)
(br 99
(batch 7 7 9 0x3cd090ab438f358b848382bab197c25e6fd15625eb30caab70a0e25a9b05d5189338536a90712693aab85b54838fb26c90aae1622aab2ba83a464e0ab28e5b0b2164bebe294529f485c865a51caca466ef3166162b33f82109b0b8e27355bee12ad)
(batch 7 8 10 0x8dacc57aacb784fa5745a3bac1f4919784995e2bd3eeb409671513a5192d4d896841cb4b29b9884847756cb497c8dd70b109458f322e4cd5aeb5b8eb425070eb41a1283d2c76c8476ac55e093a463612cb11aede294f311e56bae3f1711b47d5b092767695a5bc2d56c9)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region46 : ClosedState 218 (0x2000000000000000004000010809000000000000000000000000000, 0x4104026920000100000000000000000000) :=
(br 74
(br 95
(br 133
(batch 6 6 9 0x504eb20c2ad5a2bddabb12d5182f5469d0bd5191755dde6209d2bd1df624455b844e956eba19e49d93b2629d9f60e15ad5a382b5ab470494d8a323c1f22356861c2b50af96b5491aaeef55)
(batch 7 7 10 0x91039ab55647117455c2106e155c8c569921ec838e18ba4d6624e9116f9d95b091224255b1555c6c4aca3a7e0f6711f68b235e91b848ad02b506739192748d56bd8abac153a3af5d62f52d918eb95851cae9109155b248dab61208b43ab43ae46bd1224249156aae2afb))
(br 100
(batch 7 7 9 0x4f888a7e5aeb22e4dbb423d220fb3bbacaf82cb05f709398592444b61658472c107fa588f1b52af4459274f9211e72743a160ea98a4423c87458b142ab6121da8f08b248912b4de6451ea50b254c8faf4de2b51e4f46541bae2eab2423ce4e8388dcc40f6732cb043b91113982fb13a46c295175f7984e89cc17dab612a7)
(br 93
(batch 7 7 11 0x3b42383a8751ebd1151a51ead236a514a5e8bd9d92b08e47af47eaa64eaf0734f84ae22575788f075af4a5c8abe2f2d0c62ad1728a5597b11156514c2564418b8959844f9562188cb5d6b50ab7582f68eeb5a85ecc61609fa3bac2b6b22b69aa3c9e2a2ad2d11b58852a9d56ad1262a71b3c8c160439cc4ca2b2a755af612fb052e2e9dab483a56fd528a52d53e3ac478fd57c5d56f1)
(br 94
(br 85
(br 87
(batch 7 6 11 0x20ca3106f3029b841aca6913c821c8e49122959d63ce12533ae4420c9194cc63849bad2910969d50f5512d3a8aef30e8271e69338ddc42c1acae224c211ceb112480be411e6573c9097087421d4a472983ca7ce27308d95d09247113184e883309d415c5344853439cc8e2471124ce259)
(batch 7 6 12 0xe106f84a4447922a51224385acb61624452cac5a9962e4ed2d0f323cde121d7171093c85927c6618438ab50e8507970ad446cf291ba8913843ee2309af9047588489f7b9cca0a1d0a49c39aaa0a6799bc8f3ccdc8b9ee18cf341488a0a16e15a95c10a276b22147257398e10f21f63748c9d1e13f79c9c3eea7090615193b173786124448a750e83))
(br 90
(batch 6 6 10 0x10705947a8c498d68a91b83acc27c938889f2224dd4b8ba0d6611737a0d46eb08f505590872084f95c1750687c4c448e1842d166021209e43e8e6614995c399625d0e88f0e72b1e675c44c6af)
(batch 7 6 10 0x2c42451e28cde49cf35902375948bce4f4115f0b14624c85a0d5e21c1d8a859d1c49a5a2cdaa7914653995d71124e58d539b8379cc39a7405a4f98cf2912b93d2364e9e54e2be6542c3ce9613f47b1cdd461741d13e27c3b2d1665642bc453e499e55f09)))
(batch 5 8 9 0x41a7dd6af1d670acc1be1209b56a7e2a10b20d5a1ccae295029f578d51115aa7d4efb)))))
(br 86
(br 132
(br 100
(batch 7 6 10 0x11c21d362fd2627034df44598e31ceb892c95d35a2bc4db1f125918e1a4ab499d44d93e0fe9b139e4832118e458a721c93798875583189f3ea4c29cfe9b138c752ac415c9f7d88da1cbf75810e73afa3f1b26e2de739daa6fb42d56c1)
(br 95
(batch 6 6 8 0xbd0913cac4488913c8931121c526e1969542ac43b0424d23551e88924c9d969142451607faa9c5265e89124d6229f352364adf75f122244b4b12719aced5665)
(batch 7 6 10 0x23f1b1d68db0423c93328b13caf442d8e242bb7088b2168760cb43c92228c4381c48914a5558ab0e27927e2e9956225ae10873cac57a2942454a571124889b1956246caf52bcc5195e9311f49e7a46d27a188b31c66ab5d842a6c558ab32ac582fb)))
(br 131
(batch 5 5 6 0x638bf49851afdc30b17e78aec2ed6a1299da4d7e2d44889158afe46b3)
(br 133
(batch 7 6 10 0x127171925f92cfb12626d8e4b5560c79089df6a505065b674383f89143af54608f55b056a2dc4f8bd5b9567964855a44908ab9ad0c7d5fbac23d6a1a48face6d3dd5625aa323e296a5b39eeab5e834956b512da3bed76156a314646e527d12655a8290bed7ee1)
(br 138
(batch 7 6 11 0x20c3b526bf166505f6bd0ed49aec9eab217f1b2c6a3bee8291063a1d375584989b477da9459878cbd6a123395589310f231474f9e49b88924c91a0851d8e2e4dc3c9b646ab5e88b917a39173196ef10504f3538baad762ac3e96a89112a30ab918575ea457eeb)
(br 139
(br 117
(batch 7 6 10 0xa0883449472952624d6ebb09cd4d6e0f2c1479662ed1b4849c9e247a1c52d76a3b792d2ec90852a1ec2485399eb063eab0ab126e15d847a7c23c9f55a1d82b51263e82740de96878fa0c20d0e935791d0f28f11e3c48f43dbcb181950ea591c7d56c9)
(batch 6 6 9 0xab1e22ac1cd569123c4f4318fa589117e8b14a5f92d9eced672316a4a686176930c9aca5343558bf2dee1060dcedf3b1e25bdc21f2f32759c6c5da3a126bb5a841abd92f3))
(batch 0 2 0 0x0))))))
(br 56
(br 95
(batch 7 7 9 0x13664aa46490b589f4247175590b76a741f67d03da6cfac148849a56af16e42d2b55a453ad5126086af1ee6391575875c45f6a7449451561fcbf1110617d26af4e91b237273ac8e857c56aa49d92126af146453cc4415657156d53c85595d64451d1c8a7994b8522bd)
(batch 7 7 11 0x88af4e122e84c6c3048aaf4f2eb1e613a7975cb4889c3231aa4ebc409f97bad7a8485792744af62afb04fd7aeb8885657ae18a851e8abd4850903ca242ae7a1e512eb5ec55f618ed5275e212748a0ed510e21d12bd64a9c325524e8c101e69658c2e62c97683288744aa475a16b7055bed22c116e54a0e2dc46d227985b25aa9b))
(br 62
(br 95
(batch 7 7 11 0x117216216a321642c85cc4a69b4990b031a6cceeb5b885a6d62b509d1929dabe16ed051a4c49abc85879166494990b5ba6d6a324326629b4e8fb136c11f652c57c6e169d48b541cd121067915e892c52603aaf0ea3ae7ea310657b24105460bab10dea3499e522bd)
(br 77
(batch 6 6 9 0x42c75a23370a97db1c4add60b2b785863c2df6c1121425f6216a5216a9639111faf342d6e0f21e53ad51e64ddf63ad4795a0e4ec9d9447585ad49dbb55ec9)
(batch 7 9 10 0x1fc8f0de47a8c46c7bcdd4a9311b83a7d7ab513a22497857cb66e13e8a9e4cf1114626e9f13d9bbccf3095e90963bec88888a75821c359147071d6225ab115e890c445ec259231de212721304a2af44c5120c19ea945a4ca3ca14b23059309162608304f25656a1d5ec55f6a7)))
(br 95
(batch 7 8 11 0x8eaa4167175590b0af24aac4db25da2ac83a169b6aa7442ceb5bad44447f398249fd563ad06212eb10e5986b055addd6736488710e5d41c453a2ac0eabd262cc21d3aaf2a415d1d5984d0d275b246a11c0d2564263a451664d3daad22bd)
(br 77
(batch 7 7 10 0x2d475c442c8b52a65955c2c2ad0a10e3a9b485b85aa10eab4e91d52b1c3f48daccfb52813e226309aa55aaec1d69d5587da3aab528874856a2dc0a2b73c93ab5156578ab2bd3aed858af16abb839fac9)
(br 83
(batch 7 7 10 0x912d448dd7110fb23a795295255b1c2ad1d3f54a2956abb1598a9592ce223848514552c4420cfe4da085649dacc3b1110e838f788d056a21c0ba790f2af215c309041d1e8a2561e43aeb8a92b28b2f84c45f6bd14549d2188a0ec9)
(batch 7 9 10 0x22213aa50a54fa8e2ef11224e89122afb08ec7cf2ab52b1c5a92d11d8b9218dbc44f62afb52aec1374c53b471379e89d97c2457c54f215e9d07315d4b4ce65093328f78d984f2a55a83f90979a3e115a0a443854a16d22f32131d9e9e42231d91bdd56bd))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region47 : ClosedState 218 (0x2000000000000000004000030009000004000000000000000000000, 0x4104826920000000000000000000000000) :=
(br 132
(br 112
(br 80
(batch 6 7 9 0xb30da4a67ab0849d642d01beb27145ac4aa21c1fcde43aac8abf1812b87573824cfe5fd1e36162570ab5fb9d161fc7309333e7ee708558c6c49a3ceebb)
(br 150
(batch 7 6 13 0x13f16609351d757a60cdc5e87121c894f86ac9c30643374989322428d1251d3e832761c458d827f17a899baac5f84faf512d50a8411d417611f73146b9d2f4a30767aed1cbbcf7221376aaf6fa890935d9c45359)
(batch 6 6 9 0xd518d0ebb1264ab04448e627f0749956bf047955624a4412568910e3a92648d46715d82c5667d1c582292521e8588bcac583552460935f9c6c33f17e16337aacd4a9953bc8bb79cf6fa65)))
(br 133
(batch 7 7 10 0x143052cd53baede68725e54e9608eab30ea39dc7c63ac23249da3cd5a589dd9c9dd84c3cd44c65b7da6c9c3544e5e89306a9b50e8b5f821c72bd091458275eb55761e67f13e4382a87520dbd1e2c6875fa2c9b0bd29a8d8f47)
(br 77
(br 154
(batch 5 6 6 0x2a75d64cdc5d8cf39ca4678cf0e6a1c08cf4be6347)
(br 161
(batch 6 7 7 0x236bb3049e9372babaa9e8ec90fe214875589bc858e31c42aad829f0c79d8b7991bcb26be126bb14ec99786493e10aa74989e8e73)
(br 175
(batch 7 6 12 0xc90c95898c18d92f327a97a1c5287d58846dcebb3c81ccf43189d6793751d1d92256bb1069bb04538a35886310e31b6f909045387555ac44e2155360b26f647182798a6b24c781a7c318ab33d825d8d51622c8bb3c8754a2773d13daecbc4beb29d9698a881d3559b7cdc6782c4c6a779d1d9273)
(batch 7 6 11 0x24daabb31c5190e22c7926ea33198ec9122254916a92919218c67a7563473a839d62bb30425e2ae42410fab113982c9bd91c9b9e63265e19e9319eb3a3a7ca394740e6e1d65e4c4a692da3cbc1a58254d9337498c9162cf1922ce8e6711f588cf07d1359f63a3c1cde73))))
(br 147
(br 42
(batch 6 7 10 0x13725e4ee7a2fd2fa5897eb4d6cf68f61030676abb1afa4dc31c9ea196d648389d31cda45512063a7d422fcc9c193c60a6f153e8added810b1cf6f63cecf153981aabba5cc5234d)
(batch 7 8 11 0x29436a9aa3a4ca394736d0c41a7763127070a57993b0e69f558bf2ac6b13f1551893838639cc5fa4cda271765868e4f60e27cf341acc5767e2fe7a176d54f65e60c46f06871762ecc726bce8e1345867ee71aa1ab7f63851a1d92799d9c4a68518acced4ac916353676c19b8325e6accecb18b3e0e774db0864cee3e58cf33166a94d9bcee2a5348f46c63831d3e874192d599368e63))
(br 154
(batch 7 6 10 0x17f46c6aa7b2f0b35897d31b7914e9dc84aecf592565214a58f3714a26f5d039c6d0f81588c931ea9cbe634709b93f97d6c97d1c52dce4be8f79b686acbc97cdc9bca6ba57c1d7336d4bc5898f3726f3d909c42bac99b833d0f1b2962c6d33f16263cde520cf2db1b1e702b119297cc68e63)
(batch 7 7 9 0x46c5645fd3636187b7d7647470bfb7843d74916aa532f162156eb28e8a9cd4612473162a55389f106630e64ee42ab608ab2772163cdc2ad7651c4e0bf17e6dc8cc4b49773d948a9cfc79cbf2a4bd471232fe9dcde8f5d4f6b271))))))
(br 131
(br 112
(br 96
(batch 7 6 10 0x42c9ca533d1473786553822cde5108f3799566b1106498ca564af2ce3628e4eea73947a544791b458550a3926366f49afc11ba0a4422243552093d0459ccde4854e14b498ca9559d04b22113fbaab249ca98e65b449a9cb6accb3392a7219b8759486f27c51ce69315339abc5a92337acc49afe3603)
(batch 7 7 9 0x27c8d89d877533fa4c3fac426e734aa4254c50ac45aa5636b30fe1cf1b3c5160550715398d63534391b2766f0f19fd5422e7e0c79b6a76d8dd1d26bf2665191b0938dafcda42e4255521126578af59c6eeabd))
(batch 7 7 14 0x930c1678f164a6c28eff0b2969e8a331c9c98ec1b689331c2c58ea385a944a57628c459fd8e40c2a44f6d051e7e90db421cca4854d3cd7c4e04f43d7ca2a710b4fb1c1e54a90929295ce42d26bb1218d8a9c6efa32464a0e1646c5f696c7d8c8dd4edacf4dcc4608891e2a521d46192f12b69ca445e8af29d92a54989d922a30bf49b561727))
(br 133
(br 147
(batch 6 7 10 0xbf1264cc1b6b341beaac43895338bb0a5aecbf499b65ad518eb08bd1c2bb31e962ec51b1e8e28e9329793a0a9417e676a8535564d63a446494b4ad1eaf)
(batch 7 7 10 0xd5096b55c21aae1b3a1caca962b251ced4a141acd4c52c5550e1763a9411e7336898a72d53bb865a0e61cc4dced4ac790c7c31e5a31c6a84fa1d8f2d1386158f2d03996af4648a310e9b63ced4a1d4c1036d2d7f2d1392624aeb32d5d8872a7315fb55c347))
(br 138
(batch 7 8 10 0x33c45b2423d935f0a391890d7455b04c79b87f13e1e516a7286a3142c720631c8231cabaf8ab01b0536a511f5d92b067318aec84eb37649990bf50c6c8dce491d040ff216492167cde86eb266324917993d2c641a940c773afb9c6491b48bce8225aaed0c488c74d143ae967a6c842cd4a3269b410eb1631da4452e65ab599d85f84fee73d52d84c397a3567a31c63ae8a1b0b1b4892d17f1b75d668f27)
(batch 6 8 8 0x16f648b2d4ca596faeced4a4ecab75cdc29d3652c9b9bc6c63855b25362fd231555faac53b3dd71f)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region48 : ClosedState 218 (0x2000000000000000004000030009000000000000000000000000000, 0x4104826920004000000000000000000000) :=
(br 80
(br 90
(batch 7 7 10 0x206eb09ca049c9de3685858a634b20a49ccc49c6e0ee1136538832955e3ad9ec109b3d88392ceb10e46ec28392d85b8426cf658caceabf093c2dc23851f48494c2d1520e455d646c93c2dc34d36885926e11c28f040d65c227c23d3e73268a583d1449e0a83c6e5abb)
(br 106
(batch 6 6 8 0x21e169b22a22482cfd3a14a9b1369d63aac27305708a563acc5592a2ac55a964e09d8dc15d6c10c98383dc1c4990b96946757088dc1c41e36e12163c54649c9d22bf)
(br 130
(br 78
(batch 6 6 9 0x13f9cb246494148c9c648a0a4636eb2ba1629b0a760a0c5898ef31360ca1d4529b47b26f216263bcf0227ec90bf324e7270af978c99dc2ec309)
(batch 7 7 12 0x9b15e7d21226c379f56613626e5a6d55b1c9193e1965a26c42a7c20ceb2d1992d26c8dbac0826f55954dac10651069987f0fe750fe811989ca0562530ca224ea6796863cb4ba48c9e8acd053d2ac9c8d88fb9d56e136aec1cdc228f0b96896afc49aecba15ea52fcbb368578eb5d95485408b314ec90598ea9f39e4ec19b8bf1e61d66d3f8bf70d345f98f93cb6360bf939542ed598fcf45d8bb5f9b55695))
(batch 6 8 8 0x13742ceb1826388faedd69b18226d8e2edd62ac5d98f470c19ecec31e5b0b938e412aab5d8b11e62b2b11baee5a55))))
(br 83
(br 62
(batch 7 6 11 0xb109331b045f9922c427d62c752826abc5f8e3272453b05107708cf20c52939127218a92183965825f8b10413c9fcaf09208311243053195e46d21081cbc928798a6d92b518e1094593a48b257e414889314db24bf5a895095679ec5a92a3257e9360b5431e0a304b212aa33061227c4164e850933c92aaf3886508347abd5224d592b3274843c8510ca28e5e5942c25c2bd)
(br 56
(batch 7 8 8 0xc13cd626d2b25a449d1e0a2ed521525d9eb54938bf348408514fd1d820c184c1463982ab05748afdaa9d20a21eda4844c44285a19474164e5149dc15110aca3e2a08f9dd660b2757873d1527485c2bd)
(br 68
(batch 7 7 11 0x2bc55aec648bb5285fc9d414ec144887098c6722a5d1155db254a13ebb18e6d54882b24b32a455afd3ad519e54a9a33c18d4a4c4954db253ab50795d85dc84e62ba82cec338754a21c82abd522fc4fea6652b2196c2564aecdc0852b8f54b61c89e421506515274788b6ac1dc2bd)
(batch 7 9 13 0x4242fd56b115e1769b34ad438467abd6a5d182182c9478b1183991826513983a122c424c93c24c6c19ba3c64a3e2c4daab82875aec32b0452975aa09a9b282be9393290918284d6c83a13534786d55c14325764450726b54b33d07f408b313ec12c8af12f64a6d6a0b21ec5955b244d81ccce6955afdaa9d16529a59cdcacc6ce61e461126c15282cb227907b598934fc1dc2bd))))
(br 89
(br 62
(batch 7 6 11 0x5293ad5182b518e67bc46099eaf15e11b6ac1e635f18e758cf5aaa45288a90982d1de61ab151ab096084eac4935f8732c456702910a6c26622c420ca2912c8e4529591234d0a5b0d1e2a1d457848938387424d7e5868e82891839c57b271824dc60cb49d849a466e22e5b8b25a835e8c12f451e7224d7e2558233e9a4857ab5838a912a273074fad496ac248afe0ae1)
(br 56
(batch 6 7 8 0x49b045d0eb54b5433c5fc26c206f4f90973c9d8249ceb107988cf84a6daa9d145ac8915868e24c91838acabc24eb29182898a8b1b485c2bd)
(br 68
(batch 7 6 11 0xab5f90567a745d8c74e8d50cf6aa76bea908aa95aa2d455a757e2d46a873a065aa55d9091d66907905a5da0a445a91548e24529472942b279a0a462a838910f2a5848757b270a5095a3a2c1e6b2911ce9388dc9d37238bf13e799e456af5e8bf14a1e452a3d2227c73a3d5ebd8385db548da960ae1)
(br 44
(batch 6 8 11 0x2370770ad4415369d088b5410628281be9564f2d5290526d6abb1051ab3d4f93aaf849a744f8a3a74726308dc153a559385060f0570b048fa122960e5e424e828494593c1dc2bd)
(batch 7 8 11 0x176830fe2134740b044257a134e75d9cc0c6735d9777991119e4257a3d45484d1e56304611821bcc2384d2212467a651562f52224d76bf05d5887314a751525d24860db460c9ce13c8e13485eac426cf6c10af5a909709a45f83fa6c3062b27968e15e986f22917e4457615307152bb2fdaa41c4594734b857b31)))))
(br 74
(batch 7 8 10 0xe6b1072485626d5bc758ab908af96d4c2c6862ae9a49e5b1b146d50b15dad4488aba0826d62c98496a0933f10b48c9c4d90b48a8daa9d0af8488890770a8c5595f2b3a92723684b844264621323b4c2d2249c0ae71758572130b48a8d92bd)
(batch 7 9 10 0x64824546ab6aa742166d6aad4498af4e84915e48a3d561c26354af448824e4e91098b1c694ad229d6a8891528b0932a592af16228e0ee11d640c83c9e621470770a457a710915880e56361648936a8af0872c516a928c4595e123359bc389ed461c2b12bd26915e8bd12628dd621c634d8354f69b959d56a7d)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region49 : ClosedState 218 (0x2000000000000000004000010009000000000000000000000000000, 0x4124826920000000000000000000000000) :=
(br 86
(br 133
(batch 7 8 9 0x106a548cb50d543afc31e4633d6a13badb1c93abd922f57ea31922d57614127ceae1276c95781c676af1272366fa0847d048d8d549eef31a5b857e9318252863d8e6227c2a4dabb5a88d84c4eacf051d9ea66fa5ced929b)
(br 129
(batch 6 7 8 0xc71219b813b9d4663b2463821dcea364d7c4ed92324918eaa431ca0b244794163cc54a32464a6c5e9315fa463afd)
(batch 7 9 13 0x13b1429b4f8acb84e75f88f1fae75e83853676cdcb51c296b9d9e13b2854a0de8b5f97afd1222448b5f8519bc45b9d7ae19180b29309b3a935554b59e08539a7d82a10953f89b3853e296e167ad4478e15886549d26bf8daccac8cf4d8595e21b542fd9da4e2949db9c94b3e5621c244a15884c5e29116378a0ca152bf6462d4e71675f12626ebea91269f8b567c9e36bb)))
(br 89
(br 149
(br 80
(batch 6 7 10 0x950e23dafc70a52cf04ecf4409aebe5659e25b5711b70d168ec324e4a4a2d1e9a1ef2796ad44b4a951586ed0e1918ea0395293b276f14fd8d76127afd0586fd)
(br 90
(batch 6 6 9 0x14d1272f6c3651862976d26dc3472221c29b9094519e812748f08857cec31b37b2c9c9c947a693928f4bb6b86c21822c31b70d1c27d7a12ae167bdcb27d2824ec61c9eca28ac32a68e89)
(batch 7 8 9 0xfd19c799da943846f2055276b3c2a452c85aa2c5dac31624754a294af14a2bea532aecc37e8a50e2909297eaf5c2e7096d1dda4b44b68ea93f53a1fca9a5425a6761bb56251c1a4a29d52761a75aa0574ab844e83db852b911454eca57abf)))
(br 141
(br 112
(batch 6 7 8 0x17919e5ed94ac94a24d7a91137678955e8b51265aaf4ea504a515e49af523472422557b390b14989b4e56b1d)
(br 147
(batch 6 7 10 0x3d8c75f33c506be2d59f7914db189bd2d5f6795933cac96323ac1a5a4e764eef620b411c49cb3f1e2bf3b037dce0b39a9d9454c8f1bd9f1f)
(batch 7 10 11 0x2a73b03e3bcdc61895609bc2759e5bd86f124227d825bd4761ad40de84d1daa4745ad1d86bf13b48576142ed4759e4b58b0913a8f62c6333b8285da672c6909de6e2fe8ef70829bd3a0caed50b3d875f17e26e6723a415222fcea8b2721c6527b6185da94d508e9d60a6f14a6782b1126761ad40674dad586bfb688ea6c2d576a53022d545949058e8506b36f2631d17e67d1cea294ed48b0ebea9)))
(br 129
(batch 5 6 8 0x294c30715e97e12abd52986fd03a8964a6bf7b12961b9e6e16ac114b49afe769b)
(batch 7 7 12 0x8baed4a618bb16230e7b453dc295764158739bd89c8af5ea9c4591d63898c742ca957b4b0674754a294a59e44753ae75ecec53d4a1064ed42a5af8bd7393e254aba9429ca299d4b5f272a5a76e727ef660ca1276af8baedfa2eaaad1414761a0e8b311e2586be3c68f3d1865297b3912a2057e5e8af2722870a579bd160af5327b910a563964f74b17a51cea4751217a2f4df474f516294bd48cedc323))))
(br 133
(br 96
(batch 4 6 6 0x12aaf1c29b1293e8969f6762464e2c5c293)
(br 148
(batch 4 7 6 0xb1b0cbd2c6f70935e8b6d4d23b19771b)
(batch 7 8 11 0xb1d0404890e5349a868327127b0927a992d51ceca69c21413a9aa90d1d8654ca6921a9c7c25b6749cec7ea5a605ab474dcc428cb51818dd8e820c3b18c9a58c9a98bb43d064e32428ce238542939d8e128ec32a654eca4ec54e969d8d5a3996ce3f463cb44e96b1bb1a6e6391147043d1d17578a3a0d874596927155a9d14aa9ee908b7906bd26e5b4707ba0dc22464e91d2e6377)))
(br 129
(batch 6 8 9 0xb123a609474b3549f91e20cfa4aad44ee8a2b28b6a86d5ad7c1371d61895b0dda0e2a310e4ac95d7d16c35eaa4162458895ea463a4ad86fd)
(br 97
(br 141
(batch 7 8 9 0x26d2d11daacfc57e4f412a654d2654d37310915489b2bc549c4d21c2a12d43a95ebd4ae442a53a262b528f5f08b5e833a6d6aa92b6a39477bb84fa274a1136a9162122bd7092ce329197a982d52ab113748a85c273)
(br 149
(batch 7 8 10 0x23c4d8aca755e4a552136a12a5da6b1068b8a2a7b29458fd13d5888b50d7ce62c6d5141a2a132926e4dcb54e8afa2d42579cc5e2a42749b4485a9426f4799ca085068afd94847a84515fa95399d4875b25a22ebe0a945c845ec25c228aa107dbc88bbfcf5fa26c47ca451542aaa2e7e27450a3c2f642155a2bf6122f242274a18486ef747)
(batch 5 8 7 0x42413b3128b29a3bf49689126f09708bd03aa852a7328a2868e1c4c935a75fb5b)))
(batch 4 7 6 0x7388727e93a4e3646c8dac415e9558bf646bb))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region50 : ClosedState 218 (0x2000000000000000100000010029000000000004000000000000000, 0x4004104006100000000000000000000000000) :=
(br 106
(br 126
(batch 4 5 5 0xb313a50adc142c3858b6923aaa6612bf)
(br 158
(batch 6 7 8 0xc315ac917e1d8ad3bcca2a75d2ee214bfb0d6c5fbbe47170eb45c3aebe3addf23a28c91865ba945b8b764a767311)
(batch 7 8 11 0x12115b0904fc5d6e3fc12eeb8badcc35a87bc257f3720e859095fbec2424856aa78385fa44164fe5fab490876a78485b9067f17f378bb2445d6e42c64a444de2f095f885c6c50b24bf166388ebb6885bef162fc75cdd11af97445e6e22f375a875ad57a5f827d22b713653ad59241978b5222bf0f3aec8c29e9a1875b91853afc2fd175b2231bafb25ee2130b32484909318b55ec8c8b83fcc2b55ecde4345)))
(br 126
(batch 6 8 8 0xbf23a426465f828ac5967523a48d6223a9b638a13c586850619d64610b50b0c8592384afe5a31c509e2c342d1445879123caa855a1532d10e42e5ea10ad85bc58e0cb7bcb491a16a13c586a5)
(br 142
(batch 7 7 10 0xc90b729d922444b5df115fd5440c4856eff648c72fcea1929b0914f56e2dc90a6d93030cb162b764bfeaaad1ee32cb709b61bde5a3bde20ff539e5511629b111318a75ebbd92a50b7648c95289ba567f6189c92fa6bbca184f98d6ec3ca8bd2aaef30c588a7649869b839212fe064bc538a365d443acb16483ca9d7ab717b9b853945924bc596a73765a6dfeb5)
(batch 7 8 10 0xc724285852d1cb388a8c139aca8d4a0a551ab61615951a960ef118ec903aaa586bf17a588bf8590b0a28f61832e430b16e3f92125767a2c5dfe30c61a2ebf2488b996c9121a1aa432dfe20ec94d9546a11ebd22e42eb2b19c8cb24222f2165b255ab5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region51 : ClosedState 218 (0x2000000000000000100000010009000000000004000000000000000, 0x4004104026100000000000000000000000000) :=
(br 119
(br 106
(batch 7 6 10 0x21ea73240a2bee7b111062d63620e7b0f53af443dd628c3b827ce717a2bad4211b75c4464c2d36b705ab34908b52659aa314646d29a692914751d2c5ad568a9b85851c2c49c3df6bf0b78884bb35078b93b3acfd27693a473d87849d9b0f1d6a2c5caa17ea116ea54590f21e28646b72fc2a8879ece2cd4e8668cd838cd87d34918bf888cd83d1636b3)
(br 102
(br 162
(batch 6 6 8 0x5aa7c25c7b59af647071362dd2e197230e84dc848daf4e20cb5ac6c5e9367217f1b4a69b0b1920e8b117ab34cce22d45a9122d51f2d17ec9a68cb0bd5aace7317)
(batch 7 6 13 0x1170b34a859a56a69d0ae92341858c26ab0f42ca45e8bd3784917a54ce454a641324e6bac71930718e2dec71bc3d53553a8b307159946bd4a85e824ca30faa9e45989f3984ddc6571b05eace1e2f62e8f032a3651448b313e4154ce56b2d16e59827e0eb3918b76484cb2c0c7969d5470b5fbb45984facd090b77992363c3eaafd))
(br 118
(batch 6 6 9 0x16e559694a2f4bf29546192b712d88afd370b0a591acc23639cdc42a954242413e8547b2562212a12c57ecb)
(br 126
(batch 5 6 8 0x22eb30f051f0aa587bcc5bafc2849558818f3b3c90710a1d50acc03ac750ac54acb)
(batch 7 8 11 0xa9132a30a29952e4c87da8d4ab30eb04f8dcc22fce27f59873222a512345de2eb51a544fa2e16ebf87820ec92acac64925362370f09387af5c20e159af48b8874db2e720c94ed2c65a945f9929b88ad459859afe1e162eb23675acc75afc46d67071d711aa8b3126bf0b35f8b165a6c6584dafe1e43c5ea7c59636b788bad6a17a3c965605639d0b387851acd7a2cd969910f599922c4b565c454b1d)))))
(br 125
(br 106
(br 158
(batch 5 6 7 0x99a4ea70b34d85fa9c678cf3dacea31f19a5fc445cea2544fe10abd2fc5f93966ace4f0f)
(batch 7 7 13 0x638c92f464ad54e59c3c498930f649c9e16bf0f649ca312987831c962d59acf8fa0d5a050a559f1b2ab0919e2259b0f598e15fd2c5e82b54ec98497b17f29049deeb7271292fd16e1878bd1464aafe172f044acca18d8b50cf2785893272cd0615e92b24d7ee187d6491a1646e2246c8da4eb312785afe96222a70e2bd222b323610f0953afe5f45))
(br 102
(br 162
(batch 6 8 9 0xc905ea9ce68b09fa9d9206554cbea31b2a629e4215229d8ebd91c1c146bd5fc2c9996f9788da9cb3b685fc8c59c6c97d749796629d7b6d13a4e65e4dd4b8dd7d522fe1711)
(batch 7 7 11 0x2aa850991c3558fd4c888b384893acd2a9d05a9d5622f4709969918ea309b8dad57e2f45ec9c2f64f091165e887d1c8dd459f0716233d53115988328e0e2b1484fe19ec78598507228e461e14c5b54d8785458996aa7509367a1683ad55b2d))
(batch 6 7 10 0x254c72a44aa8c849c2b31c242c534188dbfc5495b3884f946712a4a7553a8e11468352ab470856c3c858ff8da234b6788dbfc11e757fac47f8a985a95961629b3857eb5)))
(br 131
(br 101
(br 126
(batch 6 6 9 0x4b47895196c8c59c7c918a13fe5a1e470a5c5c67aa1c2a9407fa86e2294f12cd2c529fe152c378cf6474512a9594b27a2d15a21562c7918cf142c78f828ab44ba163b55)
(br 118
(batch 6 6 9 0xa75fb344fbfc1feb164c6c325231d0ad6491b78895c74648679cd5a2c5871baf8bfa4c7fcac162731634b64c6ea29b14248caab24bf5891b3fd5a2b442a854b0b)
(batch 7 7 10 0x85c45214dc24d6626e571b2561444db24ad9092b45c5188385c46ceff0589c251aa897136c912e3fd9355428b6869b290446c92c32c451eda64861c7eaaa95292314b46dfe57cda9b13625cae4851b253957faa56b1d05489b5ac6c26d6ab10f24ba7e5a26c54820caea95f8734a56ac327e8acd)))
(br 89
(br 141
(batch 7 7 11 0xedaaab33b0ed50d3c7692b5fd143c8969857f6d19e3367249c43cf23356a295e8ed4893b1db4d17f951da30e57531da3c8cd5ab3eda16acd0a1aabb429f2791971546772dbfa548b8bd4f896cec556dea9386fe4e44fc8e4e1e4b50439ca3a30c78af64630ccd8b8a4ee16da8ad74d2d73b0aac76df7123af711d3c84dbb5435967cdc27d9e14a5ac761e334549ee46a7)
(br 149
(br 83
(batch 5 5 6 0x5a9622d53f231161e4a3ad53e475cebd11d7386ab361ecf)
(br 182
(batch 7 7 9 0x8899ec3152116c35f8a95a9ec78878c5e8630ce66b18643c79678751aac30aa878f2cf1486ab0d7e9b17a2fc8194ae1258bf3984b63f3d1fa4e8b578aa48fa7290b85868322e0b13851f553a83d92d3ab349dbf478bb52a21e17e9d8fbc5aa71)
(batch 6 6 9 0x1459eb0d0f4b4d50f63857a26d9ef117a2fc9e89f2cb8496334b538447e7afd6191f4464e830c3919650fd61a850f4b53a2b33d253457890f136584a8e1410757d6a1f799ebc5aa71)))
(batch 7 7 10 0x19a335fa0cd9cb84e62720ae974ab844b92919b3733aa5861ec969aabda58aabf54b0fe4e5c2bd1c29bafc379624f4aabf53e2d4f6cd9dc8c3a9235a87917abf9e8a72a24f61f2914ac78e94547424d7e45e867f0bf8ea3e9b7689528a5f92361a84878ad8e863a64c391d55fb03)))
(br 86
(batch 7 7 9 0x13f4984fee355215461225eafc5f878cb57aa3418c72367ea4c78a2e0ef1f7e94328f1f147b1c5e5aa3b6c2c18f4b8ea464752322e596473b35867c6c528bd70c745fbf52623a1c31d53af4498933aafd162d48eb248eb1d3703)
(br 97
(batch 7 7 10 0xbd12991d1466a8a7510b7bad448eaa2f5559f88dbde8a1ec9d6a9c4a292d28b1b10650a2c1c6569b4e88b6aa541fa950914aa3d163f53a2372d12afd13a0ea9d959458db355227f551297e91717b553ac2d4621687b544d91d49c8496bdd6b6d0ed818f749e3737)
(batch 6 10 8 0x7692d5e8fd245262428dd5451cb5361aa871aa9309538526b10ed6692625acd5ea8edb0b19a739435e91717b1d498873f40c6a932af42763a93458ed2368723a4866e2c45aa4eda7eb9d3703)))))
(batch 7 9 11 0x1be5ac329a284b185bb41632d478b378bf49689507985ab485a8442d8f0f7e92d0c354c7442e5a25ae18782cc9b20b8542fdc2a94678cf8190f528a943d29054a16e121f993acb59a1870342419248ac45365abf4a8a32958f0b768788b199b3cc319e28d87031622c58e33de30b7ed54a3a368b91b85830cc69b16281a222fc47c0d17d2aa63ab5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region52 : ClosedState 218 (0x2000000000000000100000010009800000000100000000000000000, 0x4004104006100000000004000000000000000) :=
(br 118
(br 170
(batch 5 6 8 0x13f4796c2ca525a32dff1d0bd618cb6384bd3d572321231e0e29691156618ab39b1e171f)
(br 178
(batch 6 5 9 0xad30c658ca2ddfe1172185aac41d86f116649caba4f2384a222ac484f32314a1e5572d85a54908ad8392385909065ab63aff1235697b072430b388cb21642c85c855ac915a217216390b64aacaa85)
(batch 7 6 10 0x25aef0bd968c33ad7e1eecb274759debd55c242ad963267a54c65d365b171923f55a50493bf42769b2d55c2c5990b6185761618e5988cb55630de22ccc3186f11de242ef8592d2471712725b63a5c2d7a18c8bacc999fa5065ac7659212221d61aaf0aa5)))
(br 126
(br 170
(br 142
(batch 6 5 8 0x598cd156bf398a73345fc44be2accd20636afc96bd13227d031570f13355bfd5a40d0f0bb3cd522fd56655e9d47f879878ff32de285)
(batch 7 6 10 0xb3cccc7cec17a957fcac25ebb42881afc5652a42d7f2d054c2e1f2f5ec4443c5da6459956975e85587bbaaf4389662b57e4c8ab5e9bd2a32c88aac5b8bd4f485a55570f196f14290317b4d1362ad2f591e65e909559035368e1e6bd15a87aaeb26f0f3254655ec44eb1f))
(br 82
(batch 7 6 9 0xaccb452e1678c7c96c448591121642e872d559e225b3b11fb1d2c57e77512162d73b8f8798ed74938cb9b893c2efb5987e14859e240e3a4b62212d308cb13330aeedeab0939da0623e659e616c73c61f75)
(batch 6 7 10 0xa692d859030ab5fc2c5f9763e24e2ad4710b4b97f4d96af6222fc0a959b2c8aab14b85a565f69a0deb7d9e5abd8781bedeab4ac5f90f788bd16643d7a5faac2cd96f137c7c2444b676715ec46ea95)))
(br 142
(br 82
(batch 7 6 12 0x176ff174cd0ff045af5ff558189b40d23619331dec75d9e47789ddd45753bbaa8e5a0a999b0ccb153230de2a4c74d8bb5bcb5fe25b231862f4ef919e61e30c54a8c6397a7988aac30c569068618eab4d844646ab77b24a1aa650eba2875d0659cd46ea0f655b1c2ca7991aec91b0e1e31c5ce464be56bb1365fd4341a563dd6591b0dfef1)
(br 86
(batch 6 6 10 0x1562adfef120624e1e27cf154d542ad925e887aacf165866855ade7b0f538c9064ade4232de2ff1930314e3259a104f30fb2831bfcb2c0c27d935d0a745849b24d632cc951916aa85)
(batch 7 8 11 0x2dc5fa645ba7453a7ea888bba839a2d3217e3cce68b09630c45aad7ea9888a9045911559c553553a9072075d43c819c6c9090aaca19ff0f3287164d94538e23c8ab19a55a9c6a13c350975f2a4522a4cd2889f33487887c86e33703dc3ce13ca9c5a384abccd550abd)))
(br 102
(batch 6 7 9 0x54c3ae2e146c9296a61d71754ca29d22e3ec28d4d3a47c8fd549dc3c778cb52c5e6e24c32887aa42f55256c2eaa7515a2b4c94588b15a2b61e7915ac920a958f2d)
(batch 7 8 10 0x11111e4c9525f043318a9478b74c9c4438ab0622a617914f62205126e121e2a64215a9723f5d2663fcef0f12e12e45189c265aa9d4559063fcba15b0b0415690721111558837fcf4f2117a8ccc4855671db455bbc339524ea0d0ea51660bf3f90f4baccca11620cfb5da943fa7dfe11c1b1841e83d8597c9710b388c28b5590b06fb7dd53a95)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region53 : ClosedState 218 (0x2000000000000000100000010029000000000100000000000000000, 0x4004104006900000000004000000000000000) :=
(br 126
(batch 7 6 11 0x17e96d6c5d855a164cafdab0906aadd36284f1528973c60e32ca5818ab4eca3aa67bcb43568ebf84c7c3556e5481ef4193a9d5610e9d0d5a0895d0612915fc44156910f148ab6aa2f52d3c54b1d14a8592e2865e29452c25ee0f793a450b14fc8887858737bc257f23)
(br 142
(batch 7 7 11 0x11724c7fa9c27d0a27cd629c4fbae42c9222244eabf1031e2910c95bbfd0aad1462ec2ed472f5b95102298c9dcaadd861869b8393f26e065353914743064d4c5a2669bb0cda9b2ca6186d4d8f70c7550c67bc8c50d339fcdc822644b4c6bb0f2bd30addfeb5192445033c4f22d40f56a2a67f55b0c7f888aaddec97b85596d25b7578aec5ab2c3c6864db2546a5)
(br 106
(br 150
(batch 7 7 9 0x30d1f1870b4444f96a22d0b56888b24a922ead5d83bb2421e3e5d5ba8c4e927ae8b713a275070b8f855a0c5b90ead84afc22d5a0c641445565f8ab2844ec44ff15a06ead41c256e22e2af17adcfc0b7b69344a22ca12ea9586f7)
(batch 7 7 11 0xadafdef0924e30cf7839531ef3784c7c15a0ce4d4fb2430d92f783a131b0b77b84ebdd86488ff286bac6d2717f09a087fa448db0e6f170b311784afc5baa288cbc2843be2ec95b8b716ec35fbdc5f8b75445fc449997850992b713216ec3b6afdee252826190745e9a1d7170b78b94788d06db754e92717e216eb5acbd7b45))
(batch 6 7 10 0xa5056a4c21df69f3ac84152831527561afc5681a56e5345be56a31f618f7528cb0c34dc845e8750499069a8361afe161eea509b7bb0e0e2a3211474fc2ae9acb90c2c546421874d7bc5dfeb5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region54 : ClosedState 218 (0x2000000000000000100000010009000000000100000000000000000, 0x4004104026900000000004000000000000000) :=
(br 119
(br 106
(br 95
(batch 6 7 8 0x55a4c8ba8c4c8b30931fe1eab5eb844c8a77d90b5183ed7a4e87b4ac3d66cd16616a4ad3b2da985141c96c2e369b)
(br 91
(batch 6 6 10 0x2464f5d7111d70f21e2169131d4a1931722e51cb5d6a1153236eb8884fd572d1271b29a14d54d06591b65b1f85a6c4bd3e878559ce4633636b3)
(br 94
(batch 7 7 10 0x22f2d21ee12444461e25a6f8b82a73d37c5cd225b17708268671bcc229a671cdf69506f87848e1e831ba7425aeb8b825c8c4187a5d9ab30879ea1e1e70f7085ac1c2c7757ea36758931273d7dc3d9aa7)
(batch 7 7 11 0x21ea705ac8e0e27e2e06f2092c49df67b12d41a7c25e5a41a4e1eb304fc8c18dd62450a27a9138a549e88da1d360eb4ecf44ecb52b1127a4b542123296eb3d0a72d4ac3c2229b4b8957bc2d56c909d3253651893055a75c2a10ab10b96bee22444918da6d5228c838a724c96a74a587b3566c7))))
(br 126
(batch 7 6 11 0x12b17e2f45eb3450a95672313617a65c8c5e891a9682a70875e93712a2dcf2350bd91acd4a7355847523235fc448e879d8e8e4ae9632d3d1969ed0c91d2eba1e7372477dac891aacbb0b6a95765e8d49693d7995991acd2a3345e92363a7a2acbd438599776f3c52a06b5d5046166a96eb0f055a557a156955282cd571f11f59863a95570f65855c9c93c3de709)
(br 118
(br 133
(batch 6 6 7 0xbf17ea117ebd0996589d5fb345082cad596a516a2d6ba46d111578fa28a28c939c6c46cbf5ac468223ec70c752adcbf17e514b208a614a9651b4590ead65a9b)
(batch 7 7 11 0xb565a9446eda1460a48daf566cd4a91b236576461d52e141235ab2d4a1936d0b559ce59b4525a2ae460f31b5284b646952cd7a2cd7e2569b11b6392b5aa9597110a112614acd39ad5960b552cb424d6b1b06712c9d27d9a2d54b2359c1c0b35eaae36236a10a559aac55afd9709))
(br 142
(batch 7 7 10 0x2ac5b65ab50a5788f11538dad65ab32fc598ab1928f994324ca9b5a8325ef1b0cb7bcb54b1102fe5b1b5d8a52fc5e97e51d6b235989f2945b54ab565c1c5f82f55755dd453f220deb332cba4f4649e25dbac854a26c50d6ebf5a8c716b1b0c720c9e9e566f3050eba37ba85bd966e2bf438dbac4f8b552b2d9b0f)
(br 102
(br 162
(batch 6 5 8 0x5ac6d6631d97230755f8a9658b7079cb552c7908a5a6c9fa4c5294b4d9645f9de370b12b65879cb451c935ead5662ccb591b2edd42cd7a64d357f17)
(batch 7 7 11 0x43df6b321e2ce2e2cd0707375c3e46426c21d717596a69d091952bd328b309d049a0f1bba9e566bd4a83c9f6b316e99528cb14da396e3ae2e0cb16667a396f0fb2cdcb79390998bd8e16136afd361e2cd0b143565879c8954cc3eca2cc79196599048b8398b733a661e61bac6d6b2d))
(br 90
(batch 7 7 12 0x11f17a1bc6498ca33989517b9743c5c56547318ab1cc55a1c6f0f17e558b3264bf5e80db6520a542f52b1712a52e47112f8bd1925e8bd20e1420d7abf43874146bf5b89d64954446a607588d4c9a236879b48791b39aed6e42c5baac888b21052a4d64a6c5e8bb020aa48b99dee2226343b2c9aa5)
(batch 6 7 11 0x971563ecab9e9e427656166973aafc558ab0bb55904e61ccab07359834acd3a67073599563889f12eabcb9755b4f22ad77857583f8ee33aed4a95)))))))
(br 125
(br 106
(br 150
(batch 7 6 11 0x24c49946cd10f419465059ac70add2c63e1f3d439462ac2a40223f0b78a0d2abb024d765d438754aaf44990b0de56d2ca363a8467a1e2ee4e07b3fc243da5646d9f076691151acc5190f708ad1235689b5598c4993670acc4e849a8e7317d6ce20ad939cc2f60e499461d47156b3459a3688911bfa6d2abf)
(br 158
(batch 6 9 9 0x53ccc59c9cb58b370a7e2ec5e976a799a4f1f0bd42853aec52acd5214a9caa63e5c4598bd2fea26703f98f222ac334f6b3ad8a39c457d2fbed454e9d93c3c9c9334e6562f45dacd5311)
(batch 7 8 13 0xa8b84246a22fc53ad670af459d8cce2acb34e851d8c95858b32fc5ed7f2f84c9c284ce19ab3a385dab487acc43d665fa745692759c24de1e666c3d931f1377085089537b3e0e2ac93866ace6e6f848adab45a86353cbdff1b1475f8bf12766c1c42c5ee765f09918b312f53afc2cd2366a66336cb0714eff8d8638c94adf485af62345)))
(br 102
(batch 7 8 11 0x4bcc92a62f66e0a75ecdcca8b14e918bd17ac9a8c6c4ad66151a9ace36264b316621d4ebd1525383fe7c6f59a964707064a8e4e485970b0bf8397b103a085e966a7aa870d56a71f43d1e43c8b083c0e46832b4878a95eafc5147111f81b857a3854ab34ecf4639965f829566f3938a517ead7085fab456a9414b9163c9e121211527559b3c5198e5fd0c5ec9e0e2d463ab45eafe172d)
(batch 6 10 9 0xe642e1eab2121c53a70acc7088b5283398c7f916714aab4073679661646c93c2c658b45d9a6961570f758cb196a9528a52fd36b5)))
(br 131
(br 86
(br 101
(batch 6 8 8 0x22ecf0972965acd14aed12227d5246dc31d24647c930709553e8518e23ef14a91d24687769d6aa246baa854afd)
(br 93
(batch 6 6 8 0x2948339c2559eb5091a0caa48d8e10657d0f237fbf41fe63918529fc710c6a78dc747896a126915f8a506352bc4b5246bf968f12fe7ad5)
(batch 7 6 10 0x5eafc1aa8b708c902d4df1d8db3c84afe069308eb24c64752322e9bcecd6458c907564ad4ed09f3897efd85a8c9b8d513e2f63f3b3585f97a1fd4a6f458c71fb378188f3c4264cd25878b844fb34d6d5959513548b16a4b64e3b25a2fe3a711da13ecd96a5636b3)))
(br 89
(br 97
(batch 7 7 11 0x46c286bf4e9c48d89554ad44faaa1524ad557e2369b5a88fa46bf43e7a4ad171274ad34146722877538c8e5acd0f1a2923534a693a9f8d84b67b9143c8b8f19e94796db42657e2fd23a2a0c48c9b4b84b84ddaf0e5d44d98f231f5fa5656d504baf5c2126b50cd5aa95522f4cb139918bf152b58dcdc4e16b1b16acb05ac6e6e2d59771298bd32e071d08eafd3a46d2a09cc7d2b2b095b28677bc6d36ed)
(br 145
(batch 7 6 11 0x4196a2d676cd0cd95b845d8bf08b5fb55c2991fa3f40822725dfa6f13a4197e0fe953f4de636684b8dc93a3a690d54b8fd4e92dc2bd1765e89ea0c12daa9766a7c8d9061fc309ed6a284a7638b51cf371065aa757a1ec788631ecfea707f4197a7ea55762d45a95c50b1d96a5)
(batch 7 6 10 0xcf14a49b1cf117a2f57e17ed5294c617abf16a1faa55dbc5ce1421e54abb0e7529c2bd12d4bb353e47c76a4411e7b5ab34878cd356da3b49f1aa6f4aa6d9f2b1da2a765308cd4f8a9dbc294f13bd462e12a8eb3476a84264f776bc454ad59f1b08db3d6a43e7a0f30f14ac717f1b8e86697e751ce19eb58d9378bd0dda47c19f0f63c75fb03)))
(br 95
(batch 7 7 12 0x45af421d9a22d7a9512221d32bb09966b2c192750c93aa540c67576a659aa304d92410e7e4d86b15cc89be6e656189eb3404716a2ccac35eaa48f8c36aa842f450952c3328a728d2a10ea16aa746186aa6c8e89b264cb652428d8d525a91bb617550ed4c899329541e31b4d861bc46a08da658646daa9b9684c89961a6e3b6d3682fb0c2645be5b114dbb426d32cd4a88d91b9691b8eb0d52b5)
(batch 7 7 11 0x25d9a9f29426c64c74ed52b0c418a514aa17eaec3aa462a54a30c3f9dd370c33689b668932b89b13626d9b3924c6c3f90e19d36136c336bfe5a19a6d049a88757faa63a2df1b0998ddb4619b44cc51a94aa334da1ff2d2aaf14ac2ddab5))))
(br 126
(batch 6 6 10 0x2fc4ed57090ad678295669e8a54acec52e12255c218e7952c8d570f14a67828536245559bd4c52aa62b4bfbbc8d57031e20959daad5a2ad7e09b3aaac9c9475670a51eea276ab2ba958f0b)
(batch 7 8 10 0x147030e155851c0eaa8507baad52a504b9cd5a2b50e1d427a6f4aacca96189e9e54acd03b55866a557e2b44da94285566d0ab2965a3c425ac94baaeaa9585bb43269a20cc60879cd543344ca6eaa273552a9b61628e2b6a30f01bcc29b558186aa30d2b37a6cda46c41aad530b96840eda40cda9b14a788f755aa63ab5)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region55 : ClosedState 218 (0x2000000000000000100000010009800000004000000000000000000, 0x4004104006100000000104000000000000000) :=
(br 118
(br 139
(batch 6 6 11 0x77aac3c6732d266146eb648eb2a2a9c8e7a54c0859667555d4e562df672ceb7de40e75395dc43b4d05da64fe2f4b1a6d465b85)
(br 136
(batch 6 6 10 0xc34dd231661764b616b147afc598852edde7586113448dde859048fd54938cb48dee10f2d85ac4598a7c2d7a2cecacd398ef10b6685da947196e14b2ab)
(br 133
(batch 7 6 9 0x1933502ed42ffa6cb44d8472fcee9a85ecb4a0961648795fa0cc355c7cb1a5a534b217624d3abf2724b48f324a68e66fc8aaea727165243610bed56731f173a9c9d562c45e94f4bb0c53cfebb143a7aadff23)
(batch 7 6 9 0x1776517e14af15d856bc5962ee867f17727049ea72b6182655acb78c7c618eb12d7fcae421deab25eeb8f8bf0e2c32c2ab26e2ab35389372ab613fbac59c1c5945554335388bd14364b2cbb3fbfe4709))))
(br 126
(br 143
(batch 6 7 8 0x3cd66bd13642d53968a12ce1ec32162b252c2e5a42c85a676f87aac43d5a206bd79cdc2b5665da0ef1)
(batch 7 7 12 0x4d561061bdd56f30bf9a8bf176ab96c2c157671434d05594367a6c2e864f58515f6194185d9e6663c2ad973d9d8569355da76ab17a4d5861564caf485b0f2a2f4ee2acbb2969a8ab2bea9a6b0e7aff95830e9b3317f0b93c3c4ccbf1338790f21f334fe82ab958bf10b87af430cb0aa45fb36833593830a7c84aac61aea2ac0a2a7715d455814c2a91768587f3c82f5fec34b8c355a965b11))
(br 102
(br 154
(batch 7 6 10 0x85a0d52991095594ab30bf4cab443d56528a43a8a5212041924ea6114aad66175889857f4112623d5210f479647156849e12ba90f24f09a690bb096449c9a247758784188a4447e224ad1e2870f24709319c556c9)
(br 150
(batch 7 6 12 0xbd22ebf22e9d10ba097a2c84914f2c87abd085aa4731234c9e46ebf3083c8c94d9ace250c38ab487bec5699243c99c5d270bb78f723e93c2c10f3985c5c4d9391934d16f9ddb4b31121648d1115b0b39d9485d56a6ab1de2d74d8783c9934d84893d343ee8f6d888bf2ad0fb291f43eab37)
(batch 6 7 9 0x1110bf8bd4c192eb8b851b26a69d16357e461e62eb088bdf4aa21c0acbf87a0d5247c95a770f21e43cf6192878fc4536ab)))
(batch 7 9 12 0x569e42952b7fbec778ef84821a3e1e1cc439841cc36ad08610e6187887272186965f1ee167132aac558c32eeab1c8b30f23daadde9721e21ebb0e25fab4909218793b7faac3c97e21ebb52a66168b14a42d6212ef30f25fbae6e106bb0f2588309752ec37f9fc2acca43d0bba83f861c3ce65d1c90f22c2cc8b48e1e1570f7789f1566585dd4e29d))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region56 : ClosedState 218 (0x2000000000000000100000010809000000004000000000000000000, 0x4004104006900000000104000000000000000) :=
(br 102
(batch 7 6 12 0x2370f038b567aeb1097da8c4fa0e42c42cc231a7d462169965ad4919222453e0de9f13f175a927295f60f2610ea1c4f6b3a0e7e8919ee7abd24e8da943d879bece23ac79becc2d587acc4992e3853226442d069fb255226ac907949c3c5ebad4e2f48b13a27091c2cde830f69151845cde424178ff233daf48da4d66bf)
(br 94
(br 118
(batch 5 5 7 0x8daac97855cf48dd9482732ca504c984a4429c519045d946610973ca4556a5)
(br 126
(batch 5 5 8 0x444256ab88891957752576d1562ade65dd661ea511f5590f51de709)
(br 150
(batch 7 7 11 0x12eab07a1aa6e1175dc468a2171109f2ae7abb1857d87756de6a3209cc2174b51878a7e5611c78a8c45c3da0d4606e830cd56650c245c24e8e8b985060578bc44f2b39e8ab2cc648859e61e3724646e1e88d557eeb0973088ba8c3c4cebb1460c24720c4199d76554c8970f29f0ab5d92e61097309fc46cf21e4970f2a3208bb2acc247030a36735d8a35595622a5)
(batch 6 7 8 0x30c3c20f1bba8d2e110f7884e567177089cc443997559943247754ec3dd73d046df66188917788919470b1e317708ab3c52345))))
(br 93
(batch 6 6 8 0x9f2ac1dd3e444c69b093a56ab888a547c559e727848f33c61efd1174887714d8ba7c8490b83d2e36294529278488f8bd4c529418488f8bc6cb1c2d56ed)
(br 95
(batch 6 6 8 0x4394d56265c2124838b325b5388a7536d51622472b4250f55bf48582ad92cb3992b02ce4e972d19285c8536ed)
(batch 7 7 13 0x11f0a987a3e91a942ace6122a152bb48488750852a85dab123e8793224c1849996a22ab76ad421c9b6590b23e8b8aad8616486370927a1cc21a473d5294d2473d7587bcb432cf47591b11b2790687a9cfe2214c2865aa50de1ec9a25c34934a61c51eeb878eb1ee6f0752d92d48e229785b55560f29b06910e3c90536ab0ab85bb56ac9)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region57 : ClosedState 218 (0x2000000000000000100000010009000000004000000000000000000, 0x4004104806900000000104000000000000000) :=
(br 125
(br 106
(br 95
(batch 7 7 11 0x19b354b40c2a3246ad23e9b9685f5229d93c2c42c3994ea1a4c3f92d38acd9a237752365591b49cd5c30f23e93a3643d279e92742c8da4e8a17ab31669b96c1c4be225e92f2ea46edaad2aa1c636123aa9642c673879845b6aa71d3b366a0f6b325f1b25f27a685b50ead0ca990fe51843c2d566115a2cc49d5b3f24923319c65b09)
(br 89
(batch 7 6 9 0x29b1b11b034d36366f83a6c215d65d5c2bd0cf41853a9426e7b0709b24e5b0932aec21e410b6e3e1f2d32884a8a2921e6509b3aaa248e4f2d3883acad35093ba87549e5b0f2caa68ab24e934ae6b0908b5e87567c1cc2cd)
(br 93
(batch 6 7 10 0x12723e830ca3b9560b4848f50e236b69095b65e6538cd491a1f3d2962c841ce6651a446d36a9209090abac9b4e32d15657c15c3d0da871c65e659a848b269a44495c3c1964648cab8899e7aa7)
(batch 7 8 12 0x10914d43c6c0b54d43a2c848a6a1e36931271cc93d346984a8c9d91e2b73584a1627aa942d4207b4dd9a9b00d278d8ce735af8cd19b3d38c3c1cce30953aac43e7a28c25968971564bd1491a22274a884ebc64e7187cf54ebd))))
(br 102
(br 162
(batch 7 7 10 0x14f2f25f3705bd4f2f24737a8a2ca7854ce2a76492b07153b26a31b12ba985399f538d899132bf0deb30e21c53abd91c1c49c93a757f0b2ea5b49da985ace6be1e75f1970b918b517db9d7c9fa9f7505a9ad535b0c953cce362cc2fe16753ce5b11)
(br 150
(batch 6 7 10 0x99085aad5acb088c6d32264a35e91b0ba8f22785ab485c3d56bf0922084930937558ab2226152888aac838092673ac44c2a554aa21e70f41e4eb3)
(br 154
(batch 7 7 11 0x27e2b64f0b2424fe3f0323e58e4f0f17e59895c451e5344854d8fc0c10ead32643092571155d4c2645395d6a2224126d6658cb6c84599270dea39659232cc938c24b58b393a430f56cdc0cfb1d566ea183cec7378f95f2cc599555faac15a795585fa9c29d9265aace351192324cb38d6e122b458eab370c99f85fab5335119e15a2b54f5355c7e0629b75282a68add36eb1f0e72b73fbad96231b)
(batch 6 7 8 0xb7d36a2426ab1f17a8f899af64620641ce122c7c88d96a69d0a6d56424443854f3b39e3e47c958c98fc24648c99cc46a647c8fa4e49e830f1758fc46faab))))
(batch 7 8 10 0x9311ba5ab4104ae2ac46d9f4b56aec2ed628590b43b2c5fbac5685dac57e9b0e649dd641c51cf475d356659487bac47884cf4e620f3d3392329b0951c9c0d2830a52b9e57609739db424273aaacaff0ce518795587928de2a532c2d5abd)))
(br 131
(br 86
(br 126
(batch 6 8 8 0xcb1769dcac5661643e7b270cf4e8cb176e70cb378a9a0d0f0b78c7c65478d6571c28bb1a4a8e165a2aeff0aa1c287658bb123415ebc6ea2f45f9ccab9064bbfeab23)
(br 150
(batch 6 6 9 0xbf19eb3091bfe7a4ac3a882f1419235faec5d87884141aed0e1433f8bb2a9e4b283ca8e164152af48d891aec51b2c42ece20cd242d0ecf7fad432d3228d922cc324f23232b3ad34388cb4cd9482cd)
(batch 7 6 10 0x59c5c59a7443c34c6d66122bf5d88322c4191723087328711366512aee7ad52061fc8bac5922374b2369b5a95115191bc45d9567a146f11fe3dd4b230bd7885ebc4f242d921e2cb325ef1bb29092730b1966a93f4e6171f0325e2554d93b19e19753b7aa29b16b0ba5c6eaaed)))
(br 89
(br 126
(batch 7 7 10 0x58461a4e27b3b95c3c9690f818e7a98bb32e771f0d5618a12b2bd1595db554a07f5ea94296838fb5425aa578a8eea544a58971fc61c7cc2d5aa8509ec65a4439ca152aec334cb51d468a0974fb34a52e227d8699186116a15f8cb07fbf8cd39cacce296d54e4bfae32b41b867b23)
(br 118
(batch 6 6 8 0x3c484d950a45c8c286cb1b0f1958b58d8cd14ab12464640c2ed4b1b13f23a19fc59496b565618652d7e7b0ce4ba463e0f64cb3c39ad6369b)
(br 106
(batch 7 7 10 0x8b9e249d0fa6921186296770f24222d36f19e84dd94548889ed376d2e6a3947106cf2288ba2347c58a578e465b2b1515f8879869305316586a1a68a519e6f24ebf0a961a865b1b05fb0d7a668486cb0f24f9124f7f96837a2c669242a61e96c7c87afe14b0f14b2dbacee7b23)
(batch 6 6 10 0x78c9c0755fa74e2c30c327536b50deaa923147aab0d7e0de615a86f1233d9550de9d5eafc91c3e7a29432c93c6c82790cb46cf21a10a9d42baf57e1bd6a6108f3a92324ebf5e9c65acd))))
(br 95
(br 102
(batch 6 6 10 0x10e9b13647a6470992106613f43a88f45618e73244593ac303996a90874d88765a9c42d9223c5f42d866590342d7aa3)
(batch 7 7 11 0x3d84e91ceac328c21c9d5884ea6d86b50872654e13a0b28ba19c210e6f5fe16c350b5495813b63a68c6d37230b9384f6a6303554fe8ec32a7031525193f28e41cb5870b8f865b8454845cf495d1542c30cb708d540d87410d55d89128aa128d870991bf4658b15d87f22ecb1aabb3992d12b968859bc1116a325479116259a5c7d360e650a7485b5447d1ee713621675518c958851c51c8eaa755099586ed))
(batch 7 8 10 0xfd1364b8a1768ff7ea9452833a9542048ccea585a847fa2e52e36c976aecb790f39843cb4fd1177f89b136a5d5636c976ac4918612572116ba6c5d3707f95c6c26c8a26cb226cf22da24ee2b1136c33681fce6bb2ebfe5a21d1b19a7fc2c8f830edf5f049d34d243132358da6ddab5))))
(br 126
(batch 6 7 9 0x9dc242c55a78888ccc5ae6f3b1872355c3c43ccf4788799d5118629122294cea1056d4ce6619e557030a3cb6a6135a9ddc091398455a97558ad08756b85e30b)
(batch 7 9 12 0xa385d2c6a30f19210eab4dc2c2a57e21e7915aa55443dd06a92a691b85562645488f519d46192ea521e20d5214da9a1cba953a69e616ab969412370b16a54c2b66eaad449bc84bbaa62575991d5d57032c630e361634dab42baae9dafb3d13bb1a9f1155c3e6acd11b5588daae12083a9aae0616a2574dc2cb42b54a4b6ce0cd55ce454e9b2d4ba8f558591b1d67b85598f0254e422566d8dc0e6aed))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region58 : ClosedState 218 (0x2000000000000000100000010009000000100000000000000000000, 0x4004104006100000004104000000000000000) :=
(br 106
(br 131
(batch 6 7 9 0xfb14d4ac8d9ad36b33245689b48d66c70778587729896bde6e12d2477f95a0c9bc8566c30ad7083d89163a4d360ad70a2df61ec9326d661ec7689e994ba1649124d3a236719ba2d86bf)
(br 113
(batch 7 7 12 0x144ea28c1d51e3bcb287244428caa5558559657e2cc2cccc0b29bbac914ed349f933a095f2575b91cf42c9072d5b8429dc3dd0a9f3021d496bde7ea926e135239e9752aef3969c5871704dc85562a4106a904d175527196c858653451cb43f64696aa491883969dd6e12245b0d7f0b)
(batch 7 6 12 0x12f1666483884fc9e7aab14d94ad4528a9a5b1d0e24c2b516e15fc3c5596a2ac4b4e2ad09b56d2ca36388b18e9110f94db44da8a21e8b26e5a715fc2c13f237b887878f78590f0714389d859faab25a2744ea6e167eaa58e166122ab528958649be9a850ee8775c5c75a430f1226385353a7775843a744a4a6bc53a46d2176964a6953769dd370b5b8fd2aa554ca2eb842529d85a6d7eef)))
(br 118
(br 119
(batch 7 8 11 0x26cb71218489b08258873085b0b5cdb5385aac8590b4dafc858a226c2cb2b84a82736491b2448d92185a6c2831b8491b85cd48dd54ea025a64b18dc2d6a52c3ccb41e65aab52aec5d8b155c55a6e6a26c58a2f0a26c26e164de13352687306f39acc10a5964aac4266ad72365f8bf55a6cea13246d2624cb30b5a87308d99deeb325a1661624c7383ad43c83a47ac54acb)
(br 107
(batch 7 7 10 0x569762cb3538c8c9192715d38c8e6af723eeb095b0e3e49c939c647070ae27a6f5b9971714a14f91a15564d59248caea5b216585fa5b21459231619185f8ff23aa9d42eca1aae468525aa53691716e22e935fa744cd2361bfcef0b)
(batch 7 7 11 0x212fd0969e297aa8a3a06bf295fa10aab11b8593715d3a86446eaa2d81a6e6a6d11b4d852c8d1b5d89ecac2152d3ddfb2329a286f738c6d862ab0b2062369b5996acf13648c3c9dc52a2c294af7f41aed5a1263d87b26cea7115a8b0ea5a9b57e0b47307bc6c51d6b2d0e8b14fc2c2ce3e25a27c4fac44faee96ff13e2158619c79116948ad4a5791bf59707)))
(br 126
(br 82
(batch 7 7 12 0x4bc7eda40e6ed70f387bbc7190f2eb5d21f6d5995b2f10b559de97a1c48d6621ef37788fcdc22d09bac8dc6b108fdb422e1f3d3ddae1570b21e43c392bcf41e92985871c8e0ef741b0c87a120f3aebbd62bb109216a3cb63e15c6102b48bba95e0f3d09e9e47556a1c0db0745822e8b0727a5342ac6461176d25209fc295d5a0396b95d42aad673d0f24a447c7eba57441cbf3db8ac61ecb)
(br 66
(batch 7 6 10 0xb110971863d2e0f2316e709ae41cbe923b18aba5c257635ce3618ab21eb10a9186b3378abaae474b123558849b5633d65c7c30d2748e1642c2a59616340ee25d9e9ef2383d14246ef878d78590b2168f90badb5d861df0f10f6b90f77c25764248f9ef0b23e58c3d9735)
(br 78
(batch 6 6 10 0x10b12383ce41d6462172371b0c858750eac383afc598d7558ef5892342c2a4ba3dc85d6cead761810e5f3ab5c878e39e88b073a09de913288714d87dd4eaab1238490977ac57f35)
(batch 7 8 10 0x385330708f156bfa9848c8c1dd32c720ebf16c7c6b8bf9590910e21c32d0f7516c1e4640c838d76397e992162160bb1cbf4cdc426cbf9b4fe4190991e563e7517e49cc72fe12424bf9b91f28cbb10f0e30b55afdae2c46be6487a977958487a9684d5448e1243dae40d0f8f9d59735))))
(br 162
(batch 6 8 12 0x67a7c20d662ecb37da649d0ef838266931cd76651c62fc2c6b8b845299526bb779d62e1d69a0ef0b09f2ac1d325d)
(batch 7 9 11 0xcb05d9df0a4ebbc9b99617f3777c3c30cda2ed3977c2c6591e21dfe3bc87a3e6f0718638d5a1862b526e3ba82fcfb49cde1e07565b8c5fa3e175b24e20c26e425fbee1e08767a0c083549d586e31261c6930f69736b2e161873705d61aa49185dbfcab271c62566d65c2e0e53087b85f63fc8338c29642ef0ff70877a66424d1c2384eaad5d8fb09977b857e1074dac5967f)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region59 : ClosedState 218 (0x2000000000000000100000010009800000000000000000000000000, 0x4004104006100000104104000000000000000) :=
(br 142
(br 135
(batch 6 7 10 0x17e1367953c0c5f93617a50ede855bbac429e21628564b2c818791562acc6b116e1e573aaaf4c926691aed4e0a536a2c4599a58a15973d17a3fe06286eb126a18c981db4e2294c912664bc59677)
(batch 7 8 11 0x32cf1090932797888b3c56ea51961c73b4f8659be4648cbb5f8a532d9307153638792aa556fe715f8c748c4d85b9e5c75564c0c5e8cb099bf5472d053e7b754ccf742c8d560992954ebb1324f88555b2de211663116710e39b837b2d52266e312390b2ebe40d3d10365dd68685103458cb0f2ab4da9592ff))
(br 118
(batch 6 7 9 0x12324e4bca8de4f714355bfe473523e27acb91c1c918bb78a7b1712717a24f2163c8d5648422d275b0bb91923aa9c57e20f234d491d55930b)
(br 126
(batch 7 8 11 0x63bcc5f9412fe4f0b0ab71a0e8195512e2fd4b3a8cb2ad4b2d85c7c1c43991f1cec69155896aec774389d90b968ff95d545997a22d96206c70ff9eb2caea5b851222cc4589755b2e7b75209e2a53c92f1d455cd57f0f)
(br 102
(br 154
(batch 7 8 10 0x1c55131c64c7c24cf3648aa8c7a89c45f6b6850c62c5663ed967f918990ab2c4eac990c245f8bf3253a48464a6c27d2ecb63929246f74841350b2755c2c90821ec64e9452e1b54a10e9b242936492b24e95d8cbec8c439231cd0ac728650ebe216466310a93acd570f)
(batch 7 8 11 0x7958c3c488b70aacaa721e648b732443eeab14e8911630924245d6e29a6d18efb0f55a14438ae4b90f22ec947810a6748adc5b891428970b753a44f30f55a9424f0b1f69bc3c24ce285891c3d626510f41eda21d5231e162167121648e12b132855c3c8798f0bccd54ea216cca6e10baa926bab103fb1cea990976390b10f4d9d48b04597d8e7f209e54b2d))
(batch 7 8 10 0x24247eb603251d169928e9338c2c99858dacc2d947fe567691c3c9092712e38af321859371234b93b49c8447ac61e47c998b7ccdf70f0b148e1e1e55b017c6321499c61665aa9d42644ca1c9e927209e4bea5)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region60 : ClosedState 218 (0x2000000000000000100000010009000000000000000000000000000, 0x4004104006900000104104000000000000000) :=
(br 113
(br 142
(batch 7 8 10 0x1172063260e9b20e1faf142a4413b65b252609b5b9e4106b748afe061395ba962e132b50c618d4e26d6ec97fd4c5284853629596c9838918187584ba9e669cd7c909439cc8dff3d17a0d32d4f8ab0ab3cb260615119269529fe2e4dccb00ae7952d0d928b07164af5fea3)
(br 126
(batch 6 7 10 0x29429422d969791c1c0f2a551811e87b3a8d562521467952bc58e5445594752c7c2ad4b236597f0b13e555236392315daaa5a26cc71f11f31aed560b185cd57f09)
(br 106
(br 158
(batch 6 7 10 0x11f246bb242c90c9529e60e2c91922456ea512b8fbaeda2440fe5548916bb166b72fc3488b38b26b717)
(br 150
(batch 7 7 10 0x2944250bb8842d569318c8242c85a8ca2750bb4daa485841bdc5190721288146c93fa944d85f9b5062f34d2c85d934325365fa19d482690b7858c916f0b4d8bb7f92109fad9ccada1ca989f97eb78bdb61271)
(batch 7 7 11 0x2fc7f10e5fbec46d0e9d10e3fd9210e2a945322dc5b9fc3fd6ec9549b4264bf03fc24bf3688f18cb2c9208a90a38b8a97fb24a27516ea08a3106bb7d90b05bdf43d36c257e910e20e26543848ce3095d8a35b44e92310ebf38c259335)))
(batch 6 9 8 0x1467511e791214dd92692165fbac5d83f8eb2164a6c5192142c28ea390d54ea21651eaa757584fa0c3f907aca1c1e4aa41ef245d67859054abd))))
(br 125
(br 106
(br 158
(batch 6 7 8 0x93a9c968cf53c7c54516948c92a37d93853c9c4895538af49398f96838cb516bb438775f87112d49afc25a9338acd9b0f)
(br 150
(batch 7 8 9 0x4185d136515d9b422c8343867c2cb310e51669d43a885a0e960c49197b0b5197e691065f90b1059a9921617ae11e90b23e3fe36bba585121637a1c3783789edaab17d8489dc3d26b366845aaca3a1c45932213434987f21e935990f21f6d4bb34a389724e9385b857e71)
(br 154
(batch 7 8 10 0x15b0be887bfd74e30b2c625337a58a7d95292765ad5966c7eba21c2fd32e11d691a891f3256d23e17db1c7d9a832a218ecd156678fa524bcafd0e36a7bac3c07a97328294ca246a341aec55afd2204ca1e377d09b8d843afeaa650fe22d9aba95d2bb7936b24e309)
(batch 7 9 9 0x49c75c6c2ad0e512ea10f0f09b37c6de21fe21e4e6328a64938bf8d8932087fa6ca22cc7f98c5fbc5327510e1febb4d87706343aecbf5a8bf28c0f89b33ad41fe9b64944ea24c5f8ea192a7439453a6903fc9d8e2ac55aec84afd4e1571f23e51aec7faf50691))))
(br 102
(br 150
(batch 6 8 10 0x5acf3267410c7388aaa655231c43a668618dc33b26e63843ab6c7c7d1c2c47f49d4b091ce4790e2947a19ec712167cdcff070bf55887079878a5a09d4439162aaab389958f0b)
(br 154
(br 135
(batch 6 7 9 0x11f2c653c9c90843c0c4384baacf2278f885c9ca7c7efac72868fc6cb1a422c7558da8e58c90b3c59bce3f37)
(batch 7 9 11 0x4f54b18e2a73753d442c7559b838cfc0cb39d865e48e6e99a8c6c5991b2bb234388da7a909b4c72ea5d6bb23558ab0ebb6a0c18d5632506a767c7c576c2146c7ada430b29e5ae7a5ad8e535519b9531a1ae899a0d6c56e5f519184c9c45440ea8b18aacb2c9908cc93fc6979b69c453d463709))
(batch 5 10 8 0xb142429d4b53246b090fb2a744fe3e4acbe966325371f49e1247c59955a6df61eab)))
(batch 7 8 11 0x217213ac42e961fe93126a923e9990b84484558549b49970c2d0741aecbf0997f956cb2ea399d67090712170c2c439c241870e85799099428ce2399d6146146272a9c45fc3dc3553a9270e60671e882bb2e82caff85a8cd22ec4c90e15423f5d1cbc54621d570b3ca0d4abd)))
(br 131
(br 101
(batch 7 9 12 0x21e9f474588b1067a0e06518e863c0c58a823c91f789fdfa3fc325fe8704cc7c43c6de29b76d5425c4f5fec98e84f89f64a46ed12e13e9b64c76ca13e4b84fa6d931d058b1e1e47de2fdaaa149184593efd3c807e97cf25751b1c58e7b0f0fd3ccb52e21592a523a1e44dbfc24d0b1d648175322169b289dddab5)
(br 129
(batch 7 8 12 0x91a8ccae7106b32fc5be4631d4a236c94dbb46497e6389113a48a4d9e17e53c67ca61e9d14f878b31379129f778d85ee445fd46526515532db4e252c8f136c7067d1e1e51dcf2941858d5c122658da4c2957a5fa2c5a98e0ff3b64a6d4f1d0b326e23ae747af443cf2c752845d8c9ba3c4db1eaafd)
(br 93
(br 83
(batch 5 6 6 0xe65293d31bc42453252b9c7e8bf3b6362eabd13d48a9449d519ebb64687)
(br 65
(batch 7 7 12 0x33c5ad1c96c5d0f0b34c86633c16a9990bfcae0789fd4a99078bb4f2910ed3ca6cc72b2527f97e1367778c2c1daa54381e2849fcf2a5458ed2c621c873d4cc8c7f9e28789b27a14a990d95c43cbf9498e562447fa94488a3c2532630b54c831a654a879186a9a454bfcbf14a21d36f185dfc2e86617f092b89929467a6cff3186d2fc252394d9293b4769e49952bc6176d)
(batch 7 7 9 0x122cfa198c5283ca968619f1d5494b1cea58e73b4f239d6b434dc6c3b5223b4f25fc2c4383b90e48cff557e82891b23621e469932d55da26c48afdaa0ea9b0634da2c35532910bf6a83cd55da2863b6aa658ec6c26cca5fc2eda71)))
(batch 7 8 12 0x1061cd8e1fae1498971a44586941a9463b3467ad491812e9654d553faf5e248d7efd22e48c63a4755388aab247f8a19e4ffc2af506ed51c2c4b4fe47487d950a6a88b33c738bf3f9d4d5b687399e6b23e70a4e252122e78fa2f63b68afa2f6321327c892d06116991c2bd3344c93e0e6a59bd163845f9ce562ea70caefe83084afeaa909099dcde463c467ad42d59e3b0cd968bf8e9c636b3))))
(br 90
(batch 5 8 7 0xcd21c2acc942834aaccf3aa5c318850873c9b5569b0fe0fe6d6688b98dda2a59e99)
(br 126
(batch 6 8 9 0x4ec6783caaccf4b8a50e69185299cc619a5159aad230f14a6789710e2944d8d66f5312212e48d54a2294f32355c0c26a4baacda2958f0b)
(batch 7 9 13 0x2b36d14785e643a90612f0b3ca942fcc6214ae0f270a95573d23629e0fe50453e6c4c84d48e34da27a98266c77591aae06276ab59c29f2355cf61f3513d18f2355842a459e2a68312355a1412e754189184d48aad0b5510a36b26064b62f1d0a54b82075597e5452a8d0e159aac2c81cd5563ad661570310e6489b55cd4c6ed))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region61 : ClosedState 218 (0x2000000000000004000000010809000000000100000000000000000, 0x104004104006100000000000000000000000000) :=
(br 138
(br 94
(br 85
(batch 7 6 10 0x12d1179b937111a9c5e5a93a3eeb0b1d66224dc26f11b1c7c2fd5f2ba9bec96842a0e1215c691267157849e12952564294148b5cd627e3eef641c9c2e3638797d5ed43a0c7c22ae2506fb2d3cbcc3592221838beca557897968245636b86b98c6b9474f11063388457089bb5c15f8546c7623710d3b5e2254c4dbad04888d7708b79845395ee126d84f323)
(batch 6 6 8 0x2ccaf14e2551afb0b37d849adca52a65bacdd73705dd4e1e2cc4dcb0c9e8e9314e11a35b0bcdf68f049a5d6e0269cdf625d757599d4e0e24d1e6e1093a7cf2335f64bc1a4bb2d4bbad66d5))
(br 102
(batch 6 7 9 0xfb52acc0d5361a5662cd4ab70a5599f624c3ed6649a9443c9375ade6e73052bed5e24432a95668f03ea5d5a136279e52214e51c8d7e1d67da9566d5)
(batch 7 9 12 0x59b8448ec64ac48e8e873181adc56d6b891c863a2860c6510f28d91b5c34c255612249c7dcac963ed260fe14e8b28bac1bc5928a4646ab5f825aeb8b94d506c257de2ab5d8eb0a775a2c2ea44144f24851f78aec3c45a12e7945922d55bab421f57758245d6fb122ab126378268aa9155ab43c89f468691cd56af658f323e2a6ad7d94114148a549a35cf38eaad76a5)))
(br 136
(br 106
(batch 5 7 8 0x14f2305910a209352a10f1f4b443a9c2771f558fab35e92326c55a1e97acd6eeb)
(batch 7 8 11 0x196d712355a746bb244abb45c5660af3990955e147d95775ab213aafb8d152a10ad71aeb3769895c44edae21f71a9a8a858eaf43ecce2ad1e08334952ab246ed4755e4ec2a72b55bf5764ac7bc8c5c5670f06ba1f2355bb426eaf7d8eb1764bcb3cdc8efb22e0ab3cc3dd76d598790cafb0f279aadaf2d5e854e465e6beab11f48cc65d92b48c958cb918755efd27e43d4e15ed796af592a5))
(br 132
(batch 6 6 9 0x12b3ec5eaac4e91d5ed94a68ca24426596ed1dabd558e14ea549ba4223ee123e49ec247d3a3ce6ecd7d853cad1d0de1bc915995ecb23a23ee196af556a505fcaec28e8b32ee4345)
(br 131
(batch 5 6 6 0x1e49723abd2428eafc45dfa13678a7e56bb25a9189dab452d14e64e5e2cb)
(batch 7 8 13 0x6542fce19bc743f5562cc399d62ceea3aeda4d6a8b3288a9294a0af45f82eacc5fada4da0b55c32d0a194355d7d4a3245586baad5a15a32aad4acb768b329496d149c8a514a969968a7366c849385e8fb1373b528bd0bd06f6baeeeaa5a9aac16e12afb59b36ea052dd59ab32fc9ad506f15a9f599465a19a99dd43c8cb99a963a32464d0c538f2d71752ecf29ba9464bb4abb36430f)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region62 : ClosedState 218 (0x2000000000000004000000010009000000000100000000000000000, 0x104004104806100000000000000000000000000) :=
(br 125
(br 138
(br 147
(br 94
(batch 6 7 8 0xb327e5ae9b371762baa6a466f41143535762c228a14f32119a35466cdca23345395aaf90a341e4adb59451e52390842ab4b328a56cdc3fd5e2be0a3ca9ec271)
(batch 7 6 11 0x9914a95065478a56aacc1fd4e5053f518d5052a454e2955a795588d53420d5a3fe9a9f57b2415e9f5085392aab0b1d06d650bfd4a07131aacb08b1abb4153556282b098d4aff568b30cea76aaec1aa9daac9a1268735491aae8617b1326f56acc55a9ec2bf))
(br 161
(batch 7 7 10 0x2144acf326aec958c94aafc52891aac29d2ac4b255a4b451d4b2b29f235d8d514f56aad7e7f0793357a2df235f8a3dbc669ff3317a56cb4a21acab0cebb1766d508ad78866d3d3f90a3414e5fcac5f85d9e6a75e8bb1d69f9fe2d5683fd7aa717aad33c8ec23364271)
(batch 7 9 11 0x24466abc528e23683254aa788aec2ed4a2cce766cac255761ce7366c845e8634fceb14ad75d8ad09f33a9452b244a9aecd106445ae23d4ebd578bf14a5f8c6a6f115eabc296220bd88d65d658e12bb14ecd958f106d5dce42bd922bd7a2f57e295af111565e85393f8884fa9c5a675d94517aff1455ecdd5f6191851976ad156bf020dfebb528af668cd4d8e779a9e428d)))
(br 130
(br 143
(batch 6 5 9 0x13b090ab48855a44e214af3538ab5f86abcc29de6ab5d8528ab17655d4522a70eea164c9c15ea513acf598ab152bf48812d56a114ea514e14e8d4cb5576e1)
(batch 7 6 10 0x1569d13e29d4abb0b39b885b0857d851abd0354e2a72855623438acc13b272c2eb38a9d7a2846490ea709f53b547084ca9ea2272b0b5c42a9e4eab5d8b30aba1aeca88df910d570859aee4f5b171938c9b085867eeb2a2386c3272ca9d7e1399baad9723))
(br 102
(batch 7 7 12 0x2cdab230a5146870f0ad266950a29cd9e32c53af41ec4ff1a2b70abdff5317a3842cd4b45398a3324bd2b6386a6af7fc8e0e2945854ebd2c214ebd4ae8a7381c842cd4a2b65a39c2cd9e710bf7399ee18f87117a2cae152a3c57682a6cdc4195eff938cf0adaa837a95c22cccb411655384fe56a75786f024d55c2af56bfe4309)
(batch 6 7 10 0x2ac59cdc38567452422ae1e888e11c27959812b855aa5127156bf4690f444e29514a8f8b34bca58782a6467faec48dd6bd25e2672f5e84aaf5d7510a52f5d6b32fe22d5))))
(br 131
(br 101
(batch 7 7 11 0x6708eb34de52aa466841a355228c46aa4fa48c8d50afc4288ea4d521bd9a24ca7011a0d526f52acc598955f9334754a4b48b48542444327271721e296131d28ea9c0c7082562e6f5798733142319872b9b9cc2862e2b4a88fd3c9f490a865614a96bf47e89f0b55e1c2a556a34052abec3397ea8646ff22247c50993230afa7e472d7e89dc7c15e8d5097154c8e0af1)
(br 89
(br 129
(batch 5 5 8 0xfd70b9c2a5da48daac323a7391d70af490b34a589995852cde76c7e121be425163abf)
(br 145
(batch 6 6 8 0x6aa0c6aa5c4a8af1aae14cafc485c2385aa27c712f7273853abd0f7afa3a2f6421f55212b210faa91c656c310627de2445aabb)
(batch 7 7 11 0xd55f94a1165eafcde254bb1c2bd73896a5c24e798788ea75cebd073af4f250aed3e1cead19a4b5aa9d1aaa10ad769aa991526684dcb5aa7b153669273c9cebd6792d18c84a42e10de8b0cd67a6c4b5aa21353879171474465ad5b689b17a445aa639b9c44b8d5b694d4764e3b46a9bca55492117b1d70a0c6aa7290887b361251c4e89b4bcdc3c906d596a55872b)))
(batch 7 7 10 0x7889192b64c750552882a7c48d06a95eb0c3f54a3fd7abb192849aa356461c2cd1aaa10f637aa4908d61bc90b8448d6d162bc3daa6572361890b346697a651212471d66a8c84a849089d8eaa606bf23e909aa242bf23a6aa2d7a22efd0ff7e8ff6acb435473bfcc72b0e7296236aaff31829672fd43c8d76ad)))
(br 107
(br 143
(br 120
(batch 6 6 7 0xab2a454abc8ea2aad21e3b5d6bf056d445495ab787aec8788d23aad8a82ac7779a741e69b55a560ac9)
(br 85
(br 139
(batch 6 6 8 0x4545fa8428d442fdda10a6f52aa45e84b57af32f723418f39badc1bd7e4cd761bd2b1923250f4312dacccd96fd)
(batch 7 7 10 0x3243d9933b30c1addb23197090a1648bf91c14828ad15a20d2b5bbf4da23b15037dad3705619372223852ab089753c542456f055ebcc528bd76a1226c5eace2aeb065acd379d8a553c50ee3590a7af62363918bd12d41989175b6e3e56bb14a31eed95b0c8e8a8dc4ed888bfdc55da1c8ea70f))
(batch 7 6 11 0x2dcdecd1862b52a30e06cb25a93bac1fd365b8a75e875a0ca159888d1c30d975319a7ed452a3f5091870f2127ec0eaa3245bb3443d965b8cb61a962a2344ab245b8a31367f61a942ccd6bd8299487882af4c9538fd1fb053852a206b32f42cca782a86c2254414f72313703266167054ab0ea6384618af384de950bd59859cecd632496a06c34dc166e9d)))
(br 155
(br 138
(batch 5 6 7 0xb1a8f23133ad933a6c5cad911978ab9dc3c2958628eb74245e6ab633993b19a4ed4b5551ccb03)
(br 170
(batch 6 7 9 0x22e1e22c88cb5fe7905995cc23cb34485fe848c97e91d1932166a1490a0617a8ebcc528c35ebfe223361225aed084a857efd14acd879948485e6aef317aff888cb30c7ebfe1e95)
(batch 7 7 10 0x2231d206f723a2cc545e68b0c69b3282a32d37c5c2dd1711559e42f48d3f91d3cb342362218711424a586f43ee32d76884a4257668889e245d5e45d5acb04caad66bf7ea548e88e9bcc9278ad668658fd88cb44b45e994fe30cb745c84f221e43d9a193118ec850a09dd5e430f4452b65)))
(br 120
(batch 5 5 6 0xad11a3fd53110c94a8c38894d193117ec3c245923250f3cd5b15)
(br 127
(batch 7 7 11 0xab4445e93455b2c5e8bd66a9c43e8247415783a693f53d7e42193117e8ad21efd196cdaaa141fa66cb62e156fd88857d11969e443e7288c86ca1da3263a79196cdaa91d23af7196cdc2a948788794eab5d9170c664aac2a4ab87b0dda32d9a3345297646cb57a95)
(batch 6 7 11 0x42417f1164a3c8a9ee5462eab02fd6661bb42dc6f5dbf61e15d8712d2bd2a7305ecb42a36d96bf6ce19709476be6f8b8968fd3852b170cd969fb0f4e87e9870f0f252c5d1f53)))))
(br 120
(batch 3 6 4 0x1930515b0f1daeb)
(br 85
(batch 6 6 10 0x91c7482a5c4252f6f23a12eb39dcdc548295c323598a9295864744dea70956c0c52887064c45fb51192af9d89d92d95bf61214a82d463b17088cdd4a295da3244b657097e814afd9db260af7)
(batch 7 7 10 0x2cc469669700ba855a23482a5666af18c46b3c59859b35c2c314622ea937819d526f26566424eb19b511092a59ae1619945d857c459214ac982850afcf7166548cd153055f93b1768da5c5ea62a452acc2a57e6333c2659a52b0e6e8f))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region63 : ClosedState 218 (0x2000000000000004000000010029000000004000000000000000000, 0x104004104006100000000100000000000000000) :=
(br 138
(br 94
(br 119
(batch 6 5 7 0x54e5723246529410debf246f148c9c9695f2be464ac53af3235f88fd6457e467d24648e22714689f1471f49cac829eb2273cc8de2eb)
(batch 7 6 11 0x28cd6eb0af60b5c57911584e622eeb97853bac7d88753abe4745033a1de2305ae7f8a50d75fc842feea47cae910a764b0453bc4fe0ab438ff53bace343282978710293f093324dec1163a09642ed8222ec9a68788fba69bc51a0de77b1f620de74f2e89128359276a694d2b2a779beca68a72468290b243cd439d8f397bc4e618dacd7c46aec5a6b64feb34327f2f11a5588d7f943758ab79d864727))
(br 82
(br 96
(batch 7 7 10 0x186f32a71f45c30cfe77c8c9186529cfea10875d87b4d8bb08b2e8f20bb435d9fe2e565714d4134ca1041ed4e492e9fc1ee3e9b79b241be4647c93c8c47c5a47c831179bec0cc7d9279192432a1d7621d1765812e73798f414c7a1f6c2790f343a855e8d)
(batch 7 7 10 0x430ff50a7c269fa912b426d56c90ba45d3e20afd0ab7ed05222bc5c60a0de2bc8dfe79bf54226c578b2ab1564d9237ea5e22c30c68f9921de691de791089993c08aeb319647ec442a99224f1f208ef8b91f1915693687414892727c1167b46a9c2b9320f26d0f2653d9fd42bb))
(batch 7 7 11 0x3c497864c7e124266a2fcbb24684cd4fe0dabf1322caed1aa11765587faec48ee27f9e6c32e822d4557aec798aac34cbf4388912830965845976659c51a0439741ea34e26b4f8f3176ff42532049a8dd6410538f2c16b807aa9e348fd8c5a7175d642348b94f2709b24c5395cb34160c2592ad)))
(br 130
(br 139
(batch 7 8 8 0x4e463e6745055dfd930909caf4b217aa31865eacce217fa8c7c30e8a9cc8e867f0bd10ebb759234b5ae42484b5e860a55dac6a28d1392737725a50d2da8d158612321aec644abd466630dab91dddd6a9)
(br 143
(batch 7 6 11 0x2ec5595ef7163a885fec75152ccc122a51229d7e8fd9687bdac25b5364b2e9ec300b27b50d85fa0fd55bc478817542c37edc47e8a3b68bb91d867e05b6a6a1b8bf65a156c92da81a5ab117a7e85ebdc52bf4b291a8b5ca18f7a88cb136c9286192f7a8ced5613f32c4f77050bf5762adee0a896e86c965d4d8709)
(batch 7 7 11 0x1610fd659475d9479dabc2e246e1e5ad7152675fa32e9e25aa91761bc57a0c8afda2b0c514bb5785d9af519686baee72fb1560d71aabc6bd0d7a11a21e76af5dbcc5e8af9fc9cbf586286bd0ab52b2676f725a9c864dec30d53399b9459798d4e427daf4315fb0a87452a21de721bd514d6c214e9f0ce27cef87a1dde7eeb)))
(br 106
(br 136
(br 97
(batch 5 5 8 0x1523aec3230791368b98d4a275552460f69f1f54b242f55ebf2da47e9e2471fac8fdc88b2ab)
(batch 7 8 10 0xf64d046cb60e3f63ebb24648e664b576c115648c5ecb5ee2468d8388d25a2ad1abd20ebb10e4b53a2457abf9dabc28d7a4b44faaa45c54a0d1f511465292b1fcb75f2664e6565b65afb5dbfc469f6246ab0f2fb528af126fb608af14e7d09cbbe46ab123a2871a8bed7a0b60c6770b2875287b5187da1c3fc5d3ebb2467d9232caad92eb))
(batch 7 7 11 0x17a7fc84b49415e8a1a8e91b0e3e192c3166093d86fa3942923ca9f42b737a38a12c2bd91d16430717a3257617f1be8a2ee6751166c1758712a456e8b2761861a844692761b054a2b72306954956325774528a28b6b96951055a357b6191bac1769f3892393bfe4317))
(br 126
(batch 7 8 11 0x13e9cc8c52c24348e22454b1104ee12ab8fab455a5a26f3b8f88fabc286730791ac42845152f39919692ad1f8494f3fc2d75779cac8fc8c91a3e4ad1fc8aae22c30a10b7d45714681acb28d43cb6462ad1f84879d143b91f91a34ab06baacd2a90d755a9622bb055bdca3c7e1235c8fb0c8f9569d2568192b213518fac622bf)
(batch 7 8 10 0x47c93852aed922bc198ad228af21aed1a50df7230790b2a55d8759c5461fc58b0d7e2c4713bd5654422d5613ec948d76eb182bab5d1b170165a9b8d14308b2552b2086acd56f27d0c9154b35146891d140f33b55a9454e2eeb12357bcddf11)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region64 : ClosedState 218 (0x2000000000000004000000010809000000004000000000000000000, 0x104004104026100000000100000000000000000) :=
(br 138
(br 94
(br 120
(batch 7 5 10 0x28c91accab2464ac3ee2323a2abc9589159b842b4bb24ea3978a321c49d6616c93dacba9f0b09e48249c452b22ccde41138435645293a391f4ac27e572f888ab147b1a5e14759cb98cb1ac2a18af1ac7fac8ab379e646eb)
(batch 7 8 11 0x84a8c3ecc238abc24c5c52b48d3f117d88fa5aa32cdd7371278793749c4b66e9f222f37da3c8b80e67959a5c0e4e6918f8a9c265645c4892d35d7679caebe1c3231a41851a7324621253309e4a2a4649d2645c631156b139c55e2bc709e4348738881791d4627d0a6124506ab))
(br 102
(batch 5 5 8 0x1f60f2cb56a94529235f8a5038bce46e1578b324c24d7ee127e6e730fb5789f0f37da95668f)
(batch 7 7 11 0x8f1e9c44697e7d1565dc9c3f91a21c3290ed778891a1c3c882d74f94309a48c8cb0a2f095587f3c448c95a2f0945922ab5f81f67f328979fde2b1096c5d2749aad7611e8d117318bb3ed1eb160ab443d160ca4d4888b5884b88b2570937994ab5688f0791c253918831ce56ab578af12b184d748d2e87b2c3d87348d3e2bde6fb60865266f314e0f6a295a5948aad76a5)))
(br 136
(br 106
(batch 6 6 10 0xd253c8cc10635e841a7c2f4f33b59abc2143ca5c9a10e590d3794e87329c41abd8210ea299c7892b2977996ab248c41a7e8a412e248e8a7d3128789ca8c48e3eab78a457aeb)
(br 118
(batch 5 7 9 0x28215252a66a6ab0b190f4b676ab5ec8c35d1a2ec0735063eaf55cec9681e55eab9dc8d4acb)
(br 126
(batch 5 6 8 0xab1095894a156a579aec20d5e51495c25621562ce1f2d21ea5c7c5892d57cac166ab9dc8d4acb)
(batch 7 9 11 0x296fb0e61cd56a50ab4ade6d70af01ce77712c984717dd145d891bed3b5797106b20e8a9d1674bbc5d62ec45e8aaf35de62a6ba94fbc9642a7453998459845d67535668a418499c296a63c6460c4cee6eaf1372cc249b92f84b5df62475528a9d246f10a3918ab8bd2ca2c25d6330f1758bb117a2abc07dbc9066ed77983cb261385))))
(br 132
(batch 7 6 10 0x117a08ba965594df22c10b10a755a941cd56f35d92b143122a5ced571f25a21e2bd56a595c5d96fd22e8791722f53558ab0b112e5755cac0df3755a973b296b0c5c958a1c5c42cad572165bb470ac224ee14e8bcc8459859bcdf6e123e90d542cc3ed66f3938fb90cd66ecd)
(br 135
(batch 6 8 10 0x9d24e17ed5789691437597e275faf1ac8649fad71e62ccc2cd0bb769579396683351aa176a52c827dd6b32ec59b55832d24655d9a2eaab3045bcf359b3456ca6608cd59badab21)
(batch 7 8 10 0x132cd0a786332de2af335672d123659ab210cd9184de7691aac56c5995f4539b3464855afcadb356615ec1325e6324326ea6575b56422f4a5b54798bb52964ba8a52b6a29cd9a2fc758eb52b35ab211663ad4a324975eb065b17)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region65 : ClosedState 218 (0x2000000000000004000000030009000000004000000000000000000, 0x104004104826100000000100000000000000000) :=
(br 138
(br 86
(br 120
(batch 5 6 9 0x50447cc915995d7d1a2c73b0af9d8418de57de522bd93dac5e94711ad70d7648915ec9eb343)
(br 127
(batch 5 6 7 0x4ccb6b24a6c9c4ed973529a2ec5d996a5a0a444e64249ee2b11715884d69e2eacfa9db64271)
(batch 7 7 13 0x95a6a7f05560a340e6b14d8eb0cd90cece258c9b0e6b119a3364271a9aac9a8adcee4e49c8d25a28c56e4ebd12759b06769f25a54d6f90b3ce61333b3164cb9c66b3cca05eace4f4112284ac446aa69a9c5562cc9f24e931279d93367927499cc5e893dc562aba68c1162eb266a7875cac58e5b47b6a6e7337)))
(br 82
(batch 7 7 12 0x2f49117a99dbc24d416096d40ca3a6e7225b3b1069f1064daae23371761628d2c85d9fc822c499aed36ff0e63182be4533985369382084131dad7a5dacc318f25885e98426ce6174fec1bc95f4d458a34589829b2c8b32beacc9c39d1e2edfe7f1822edfe9b20a9c1e48f2c4824d51acb0f350d820aebb0ae13f3750e4ec13f8ff0398a577392862ecca79b051aa1)
(br 94
(batch 7 5 11 0x51ccd28e51ccdac90f90a9c398bb5389595d7e29c589260e25955afe868d0e614a9a0e624a9ce253449a7c3c43c4c76928a28b3b9bde6d6a6acca18a3198f12d9691e3a93c8f138a9c82122f15357f27)
(batch 7 7 10 0x598536b3275583ce9b27b88af2ec53556bfa0a8448ceb9c9231334dbac9bc9ee2b119e9c92308d57c9c5c4f219f2d12727b5a733739933133a1a349fa8b2747b04518a714e8d06738b3c2fcce995792108a7b5993526c9a93626b1138a9c26d1a65abc3ca6a5048ab30879c642506ea11a3cc3c8fa469a27f3510f33a643992143ce28d88afd56cd))))
(br 130
(br 143
(batch 6 8 9 0x13f6085ad6683a88cb99b841e73fa6855d36c64fc5e8d55f94363ac830542a59696b21ce7a8c9c5e9760bd3092f5339d5631e326a6aba68b5d465f09)
(batch 7 7 10 0x2ced77916339d64b5af42aeb22c6a2c925ab486bded6917637983599c89baac5a54e2d339978af2f6b337b0441c6bda64ebf708c10387134539c1ca28acd164e56ca3d4e5b4315624eb16485ce8a730a79fa758214593aad7739b893b32c659af2d183271766589f35e5a2b77193e245d8e229c4e9fd82aad0c93ad249d03af90328aebaacbc60865df465c0e6e306b226ec1156bb93ce6a323))
(br 102
(br 136
(batch 7 8 10 0x16520c842a51f2b1532092b3892b47d36a7032646715454ebd156272675389b0ab4696422905aeaf1214d42225f6d14639de42422746dc4b210e3d9cc3da8c64aac4226d221564b6a72b152485570f123a2a1e84b24e2bf0f2388d524c308a5504f3353f8ab20e7b28e934d8ab24d52b3)
(br 135
(batch 5 6 7 0x24e2ad1fba8ab2cc58c59a3edb2d30d042fea650ede08db7d0ca0d361321)
(br 132
(batch 7 6 11 0x17a24c3cbcd66e1049ab54d578f359cd4648af56bfc978bf17ead7398f54d752563842ba5ea673dad571f0e7b59e6504ca11b1f0aa95f4fe6a832aa85b5cdc4ad662155a47e9a4ae8753558ad16d9fe2456dac648c924fa920d35ff21)
(batch 6 7 8 0x246b30b5d8ea2ad28629c95aaed616baaaacaa53517210bf3564615e5bd473315e5f8a29cd9e32c53af429d1aaf7fd4c2f4de166e11663855f4539851b2c51af4adaa6af7fc8e4307))))
(batch 7 9 11 0x5597f0f0af162d78895b4843fd5a6bc3ca0a4309a1a3456d939192f274c18793784c9c5f85d8bb17759a8bacff0bad45d71f0bb5ce5f2787860a951f17618293acc59a85d63054b0f96827c9775acc6092b1160e26395aedfe2f49f2cc0e2bd2a67f2309cd8e8e2ee6a18267276a31f75a9e22d5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region66 : ClosedState 218 (0x2000000000000004000000010009000000004000000000000000000, 0x104004124826100000000100000000000000000) :=
(br 131
(br 101
(br 126
(batch 7 6 9 0xa8ced2b1371960a2d25fc26561cc4fa5ca130e0e6a159caca294532cce5b1713b25aa967c7c2c42851a2868ae178827cb13ea3418795b18c332a85fe514b1a7c1f51a2eca290e5750bfe5a2cc3e93e0a120ac48370bc60b23)
(batch 6 6 9 0x7fc8c7f858a34f191d448fc244684891ad77888d52c442cd4a38586186bf17e61cdce62df217fb341ce2e3263e0e139c5d1f99951187391622c458a35ae2a454abc4cc822bdaeb170bc64705))
(br 89
(br 149
(batch 7 6 10 0x67994a18f17094193b545f85fc3e7635d0a21f3b6a8a921e7966c4443ea217e9b9b89f13761afd9b0917644418711b1d466e17eaccdd9a1ae631f4619c443e77275e89dc3c61a4e7128609b0f2e9755fe46a9073888bf3d9212c678c44f29b6acb4529235d8a2c8d862c448ce29917e788a5dc523a2aeca2b0e5a2eca9b0c2ed421636b5fc5e12fd)
(batch 7 7 11 0x84830cdebf1421870fa7b5643030e15e94f27d9a44449e0ac1127828b1c9e5abd9d86697b911aa58c586f7053857a0f31166cecf61fa73b8437abc24347418af48b0c37d2c708cd5386f57ced162872715f829059dbf4418799d9aef10f21066357b557723))
(br 86
(batch 5 5 8 0x45d210ff7e90f6acb410f9dcb5aa39dff2b08d3c43fcc6d5968ff1ff2d7ec8c47e123564303)
(batch 7 7 12 0xff96bb4529172965afd088bc5ff2b105588a7977a897b2d7fc8c4b5da47c7fcb5fa1feed0a587bf656414ff91b0c66c0c73882ac457b5646354356427b8a920a91ada2c22dda4b5fa1e44e91e83111478cd419cc356424b5237ea2d5e1fa88a755245c590de2f2424262f471c27b50cad8633461cac95c24519452f4ca6ac8606bf))))
(br 107
(br 143
(br 120
(batch 6 7 9 0x10522aeb2b22b4338fd37acc568adacc8d570f21e445152add6bf1560e63caae1ebb26a1062a1e6ab15626cab79d860ac9)
(br 85
(batch 7 6 11 0xc91933b30c15363a8c8c59c2420e47050a8b351591bac0729b669fa324c8b3470af453dbc578e12bccd91d862a2c69fdac46af496b260af3009a3b65acd379d8a1aef5929ebad8e4630c5d848551b69378f959cc20d77ac975b1c8ea70f054d7655398b08bbc3c545dc168610ecd549371869592d999cc52d424ce5a5b5339bb2dfb17)
(batch 7 7 10 0x18628ca9b0e06cb0bf7692d49d7aeb2c640eaa32cbf082acd7af33183ad66830b341881b2d2f2308359bccde54c79dac81d2c2cd061666f3f881c152ecb6199422eb13f99a14221e0e4dea13d835975524ad7ec37e859cec19cde212b143a6c918a1b080e586b1369ee0a9d)))
(br 138
(batch 6 7 8 0x22f2328e30e1e51c50a7c5eb0e062345b6d35f0afda6db4d32631369b6d6e2f371e61541e67f588f3bc9755af1)
(br 126
(batch 7 7 10 0x61bcc30dfe30c30dfeab528b32fd9b110b32ec2eb0e5a52c99c4432c659e542266c37fcb45996d4cd97375592d1573725a84dd57f170b32ecc608d5490950aec5da95321ecbf0f60be9108d2ba84e6bb03ca9d2229566cb558a11576331e5ddb4142bbb38a5282a1af939768286a7871565c6735fc887f65bfd870f)
(br 102
(batch 6 7 9 0x32c919ec1eca72eb23878592a62eab0c90d31121e3ce225745d561565715e8d4fcdc6597a2f4cb55bfc28f21848bf1e6ab1d6410ab99a0640c75b26a2156a5908862361)
(batch 7 8 12 0x194166bf889643fe1f431119b8ab2eab12c90fa1824ac6a28d49c5982ecc34ddd5fe9384f976b1888b118c2f4c314ebb39a46ab187371662ac5895735648b12da23ebeab5dbc45e87b0762a54e634cc2972b235d8b10f6ab14a1174d215526361bfe1e54d512e3395d4546863fc1aa34a8e26eb090bf17f373185d9628d55c462eed)))))
(br 120
(batch 3 5 5 0x10543c28671649daeb)
(br 85
(batch 7 8 12 0x3f4b315e5687948b342a6fd95c2433509bf9096490995cec8a879ac853ea2ad0b3296a291283154859a33c48ac47eb0c9a839cd59aad7082b52f5345e1303096cae122233b0b0cadfb09768a0c0c9d92b7ec24505869dc459a4ee0af720a2c723668bbb0d3bb78c340c59cee6f0f)
(batch 7 10 11 0x34a944191a58bf49db845798c4156243d5acf09754e062be66c31062fb0311a648ad08d39a952e4cc59bad07173788d3b425e2ee167897212ed1c2cd21305619945f9ee0bfd66572d32440e0a19305a8a5abf082ced1b4b8b92d4e454b24758c99d98c75b3c998b3953b6a4606c39b8848a58abac61c0c768a5afdfa28f432fe326973b82c5ec28f)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region67 : ClosedState 218 (0x2000000000000004000000010009000000100000000000000000000, 0x104004104006100000004100000000000000000) :=
(br 113
(br 106
(br 97
(batch 7 8 10 0x1395144e66eeb097b59661dc4cd2255daeb31f096a2eb629e9b8f8a9174599f6430726e5160a3ce5a05da2c144dd0a2dcfb2110e24e9991ca496a948a12d5bbfc3bc9cf3171171648bbcc9a3fc758a2a162eb716e9b4f891bf51715)
(batch 7 7 11 0x45441438cb62e22e2aab11f4555ebf0ff9089c939ac93f0f653a7ec2eb47e0a29496bfc82a5a2470510e1ad3f333895f1676d9bbae2e09756bac4bd2312bb6c5dd64dcb6c5dfe9f8aadc1e715579210ff177588bbad16485070b775c5ceec1))
(br 126
(batch 7 8 12 0x23f0902ad076b8fc1402ee45076b8f927789051568fc56468512323f09454f245526a520a818ad11ab5cde3ebf23e0eef30832dcef1f8491f14a56c8e0e1066d0939ae46ff09f296762ce4ef38aaec15e6d29e4e6a62beff517268b2e257e721877114a1182a7e0e30c828b115b6184884a95866d8f861c7c2ed3e45bfe2acb)
(br 130
(br 70
(batch 6 6 10 0x48d3eaf071a191f246eb5b8558b26d135aebf1f6107a2abc29e7e50e8eeb0775788c9d8eed7918d732e3e1bd4712d6ba2ccb12d5b891b5c8b8aa0e2ebb)
(batch 7 8 11 0x3d9b410a61268d74266abb0ee30c5da64da21c81a5e1866d8fa162a9b23e10b1f4d8429392ec5dd621439a820ab6142934215067712d8b917759b576b70eb5b875addae1f448b5c968b09b6131f12d535d60dab7b0c5d9256c54ccc2e809ea945d65ee758f323143849521bd4f287092a41f65ab3b5c7d869d))
(batch 7 8 11 0x3ea641aebb0e29a86fa6afd5632c45e830964a2c2dd3217eb76457907f5ba64aa1569917f099a8990f21febb41adcba6d046cddfe2467d246eb25b09a18ff9a845d0f0964a7c1e791aca820de9b0d7368a44b89f2ba0c3d8fe1742e9b506bb09b6bb044bb2cf21ccaf1824d49b65a2d0ea5))))
(br 125
(br 106
(batch 6 7 8 0xf27b41a7409f91c1445c5556c914e2ac94c3c0ba9f53c15d61228d25282acc2460a4144fa44e2a793b0482891c1dc2bf)
(br 130
(br 78
(batch 6 6 6 0x2ac6bafc0da59b0b24338b0aad7e272a964c8c60947425922c455b042e85d37b266e49c49d235d19270c254f1f)
(br 70
(batch 7 7 11 0x2bf371ce35d263bafc23c662c3293baec5be7205392d76a5b88c19b8af2fc70a52bb3989cb2cbb0ca2bd16012529fa4f2d55c8c70841c242fe120dcabc6b843ce7f27368bb0bb79c9c47b84ef1f02cc9c1ce4e4cdcf455d8af14b3714a8f035c9c96ab608a29d65e4328cc6092c658e54b23458af17e49d535da3c8f8bf938bb2131f17f27c393996aacdb15)
(batch 6 7 8 0xab47c5386d558ab4db245864623e4155885246ab26879c8c9caac22d564d25945246e12eaec84832aecee2ec8f4f855c8c27c84d9cdb273f84fc5536c1)))
(batch 7 9 12 0x6b9fc6f0bf2c4fe1af8f5d95458a14609367d0399ad8250d2127f2b45a34848b12ed362fc90b2daf350ca0ab4fc9c27e4f4184b240f24d9b80ae3139a2d1a1f4ff0c939a6c398bb15d168d128659272ea7c2b9713feda990e632d3e8d2aabc58848d16879a82873b3ca2d821061751aaf5d8ad839ab686ff015e3943a3646136650578e50e8d90a2c469b592a5)))
(br 131
(br 130
(batch 6 7 8 0x32c99b0d291772715b1c27399c5c61843ced971f08d5d90f10e515169d2ed7e27c6aafc9bb0c0e67b52aed6651427d5e27d768d05fb851a1bc30d1729529959723)
(br 106
(batch 6 6 10 0x28b2b13e5f89b678bf91845e8aaccad86b3048e8ac35f881b3c81a56c324647d9e51428afd95a0d866b1233790f0e13ec8c919c33738afd672917e52cbdc0c29a9993cad6721)
(br 118
(batch 7 6 9 0x246bb13b22f45b89f45d8c35992308bbfee2fd65a9448e86166c31328d45e8a30c1bc61b2e474542861c8c5d92330dae48d967912365a1d4b290c3959298fa8a4a495c5c8f9af4324f655150a2ec61acc8fb2d4b09)
(batch 7 9 12 0x4ac3fc21b8457a7d972324619723a299448c919c2b108b65a1ee212b6590f1710622c57a1d9723b0a9416391d14aa29e10f758bd0457e2e32c28b23afc5dff7152cb432d1a1c22d2e165a36460c393c8c186cb91d150a2064ad66c312220e2e2b839a44ca40c4ad870f0a6b188732827dc437c5c969e4872bc8d16cb52ca41ec9f5d887accbf6192945d1f0c387885059cdcaaa58bcad9709))))
(br 107
(br 143
(br 130
(batch 7 6 10 0x32cc30cb55a9440d7e61a74468c925d0677156b0a121e43f9bc305e6186fdb8860bce5b2910630d0aab528b726c29afc87aec8b90328723b888babcbbacb2d1a2ac20c6083cc0d866f4d88323557370ab64a9d3a6d)
(batch 6 7 10 0x94865ca6a64a6c2a513b9492d27729b8c3c6197f0315621657090ab75857966a58b8bf14a4dd0ac387bb4196b156845d96ab5285fa3432cc92de6e24556ad22e214123badc5227955a94db15))
(batch 7 8 11 0x2ad92f704b5967952c5c5d8574a422e52b3094a9596c33c89a9957f0f1fe9381172d65a962e2dcab0b356d3532afc2a4de9689984896bf44a54b6d2f8216eb212435753aeca594d9bb0e1eed1712e8bb206bf4692308d3cd56f12c222eb61236d3985b6d35b2db4d0d8a21674d15ba6c3d5737568852be2af7932a6a1d65ee2f5b2d747b8cdd4b15))
(batch 7 8 10 0x424379093f837b0dfa8503289b154c84c9cce155ab442854c5f0941848cec721ec910574b4ce45e0a8370a944690a08340dc28d82aa445e127582ecec55a6c8b97658b854a1771721e4be069b0bb52815e3137c5dc28d829614ec5594b050c3b8a130f1355688561c0c378a5b69159d92b2576184c5dfa4b49ac0c45d564ed177ec25da6d)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region68 : ClosedState 218 (0x2000000000000004000000810009000000000000000000000000000, 0x104004104006100000104100000000000000000) :=
(br 106
(batch 6 7 8 0x66a2e48cb5c5e7671246f119e24e913c61e8b849d5e669275f9be47291169588d5d8c97184bace0721)
(br 82
(br 44
(batch 7 8 10 0xcd15184bf42f5c72d1da66ca44d866a2d5e5d9031c75b2f929242fb23ae31fabb538fb1f64754ec11c2cd1f670af66f852567e9038e9031c2bd123769fabb94896a42fb7f842676c93f4bd71dd460891aedda43d1d3857a1c2fb40d9b55)
(br 32
(batch 6 8 9 0x5b4f3211828e8cb19afb90de4a88b2b8e5a25a9794848a52fd12f2d8b866d4c65cb47e8cd58ca61e163391c7518e832ebe12665879931d2ca4cb364391)
(batch 7 8 10 0x36ac41f46996864cee4e38e3f0904958c7410e6523562334499945e97665bfcd3210504f32d1513cc758247432cee390ee17c3351e630be23cc76b24a145d8fbc9832a1f1d19632d9b29af8cb3fc29d965dca65679588b1063428ed608d3090c942c76f229)))
(br 66
(batch 7 8 11 0x1664a62e8fc248ba3e1ceb194b346b8e352d96097908b35e9bc6097a648864619b03738305370319ecb87c746697a3361e2c53f9099114b81dc4246ef878c993da448e1e64c863b6523e47c28d6329048ce2fb5889b64c859a39c2c73b182e364c2432d62a8c3c4faf246929878e364c863b55)
(br 44
(batch 6 8 8 0x162b328c26cc67917e475629124248d462912359976ef0e6608fb588e124c8eac52217a6324284a1cf211f84bf51aa7)
(br 56
(batch 6 7 10 0x47596a325619b4790884cae3a19a6f91acc1626f66bec7690f2432b1ce2457f038eca4f11764b466c85f6ff)
(batch 7 8 10 0xbdcac81ca466c845d9c266c8c2ed16264f22070f48c7411d95a6d762ec709e224dfecb6b8bb10f58c751e291222cc87aed323c45db8efe47d211c681c754e4b52317b2124671c766e126419441771d24890c74a28d1215e864c75c61249088b8e945967d08d2c63a99148245febb176e31c648d777f2424257e2448d0bd908a5473723e2c65a90824d23092f721192e3146ff8eb2c2379))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region69 : ClosedState 218 (0x2000000000000004000000010029000000000000000000000000000, 0x104004904006100000104100000000000000000) :=
(br 138
(br 120
(br 100
(batch 5 6 8 0x867923f631f631895d6712b2564e2410854d97a4bd1f49dd71d)
(br 94
(batch 7 7 10 0x5549d3b584faaf0872342b88747932555789f2342e891bbd3e0c44d468942acb74f955d6791632468b2c20376314629ac9e5d620c95bbcb0a647da7e932a9c4534b5bbc1ac6a8d2c87d06f33964b183e9655e250822acd685b48ef49c21e5e411531237786dd655d37939668216e08777de45be44aa4116e1c83e89c0b6f3432a9c6b291)
(batch 6 7 7 0x11f12377a7c22eb24c91f5bafc8e87786346bac468633cb5d562645c4f2911061fd3248c4fe3b1f4898d6ebb)))
(br 96
(batch 7 7 10 0x12624d7f170f24dbcc49826cf2a77988f0e29332e2e631160b31f2b21351b1d17b1e4c61ac1e682512cc9d2247c43c2536ab1095582aee27942426d927db5d162bc3e8551949248a1c2a89b3e9232775524e59b888b9f73b09b9d9668248d27b09e4c6a50e22ed5e2bc23d5ed712679c9df6116f3648154f327116a528224e7952a1d56bd)
(br 144
(batch 6 10 9 0x12304a096e2711e61adaa35f0e0aa8db087d8344d829d1b27b096ee2791ae47d761e59216ebf0f2c99bdb4b58ffa98eb5c6462f42357a2917e99326ab1d)
(br 72
(batch 7 8 11 0x1b4b792bb1a2c0c6312de339a51aaf0b70e432e3a4b27e4fb597e2dc558ab35aec850bf59996462461baecbd7d9c422d5648ca6c9df65d41fddf3729afb018b542a28c6a8d5e81ae8d55c8d7e591567797e2ad9618c35a357a48cb18bf779544215617a830b55ebb156cb348cb0a5c897afb2088d1162d6ff7da949981704f469e54e49ddeab00b5752a9e5562ac3f85f43c8d1abd0d717aaf91afcb341)
(batch 6 9 9 0xab091a355ebd02d2aaec5e8e615e830835eaecaa3cd6465a124d57e14e50c25e3f593cbac2b68d3ebfe4610eab1fe2664e48d1abd16636aedf671)))))
(batch 7 9 10 0x5355532c909552734355848d54556428d5d92165c8c45a7224e8590b24758d59082a2b7489963b0317e277518f92111f4286346b0440caf96265aaafc9aa9a162a51ef51af9634844858f95bfd1faab263b09043bbd564cc6bd443beea32d82a5273378e87112348ca45b92375c85ab17))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region70 : ClosedState 218 (0x2000000000000004000000010809000000000000000000000000000, 0x104004904026100000104100000000000000000) :=
(br 138
(br 120
(br 142
(batch 6 6 10 0x1215bbac29ea1c8d564ad4d247530935892357da43c849abc912a8911ad65d6bd2664ce3e95aec4992b25651e46634f956cb)
(br 107
(batch 5 7 8 0x7d12b4f92b9782c347b898e46b123e53ca6ab0fe23446aacf223eb72ad22bb)
(batch 7 9 14 0x3ec7d8fb2ad22bd10a2144697e8b3e8478a44107a063992689b0bb3544faf42226c318739558d84aa17b99051af50e2920d645aee27d3c89183cabd7a21c18d1a32d0e2d1287f24c2dd0e9b2ad64e2247772af790e61e6c651ed77105ba1c822ecbab1a0d44390436bd2cd0438865c8d161b41e4aa412aa71b195757d6522eb)))
(br 106
(batch 6 7 9 0xaf13748af42bce251c0fe792c85729d0522116792464721e7d21eb35bbac1f52e48d5e0eb4b9267159849bed7ecd)
(br 155
(batch 7 6 11 0x7dac425b7749df6bd1f6c10fb498eb1224d918cb12b658b3919bc6592293528b092360bed3e0959e52e14a97668915fbad6e730a323e8e19aa31971737917498b330422d2e2c7232d65dc6f1737b2d4a1174bbac25dd6bf5b99484893246585d648d1d169e44996191ac57a54c96bec1bcb094daf236582bbac75acd7eab)
(batch 7 8 10 0x12760a7c51c653cbcc2942c5770f8bd4c1b4bd349820fe60a3c21cae53088a1c8cbd424489235fc74e223b2315591891a4682bd23ec12c80bfaadd523232f2a0c242f6461766924691a0baea610e31b045d8bb49d2358b5c9192748d6224efb5d9235fbac8f97e47d1738c26c2ab))))
(br 132
(br 154
(batch 5 6 8 0x7eaad291da0fb59bcd2966c9c2aaabb4c7419af3938f32af3b3b44ed2939b361f21)
(batch 7 9 11 0x121669db0f0e6b19960b365bb5571f0244909b5965daae5618f9dda52187c7456e1e04bcae2ea0aad960f3296684862eeb2521934390c3e3a47c0e32158b345e6c618f9dda61e192ab43e431daaa147e91d1c2cdaa82cde755328cb0b30f126fb948b1122bd3243ed5ec14787f3f4ba879a091f4acb365bb4609da8eaf556a5))
(br 135
(br 106
(batch 5 9 7 0x4b9e455893966529117ef10919e5565b8f3668c9087a3a9691addd721)
(br 82
(batch 6 7 9 0x2ecb48092632b9e652b10ed3c91d23a5749dd5e433714bba876aeccd9089758ca7224119a19b291569ab06d225ac11764b58279a08bb2eb1d3364259)
(batch 7 9 11 0x2f483a91295da44eb2520f32958b345d44eeeaf1b4875aed4748e431d0bb176d7769574dc6b875aae77998e8116cb334e223aabbcc846082fdfaab488bf335321aeed2cd04aa2ae8b0bf48d048b35014526cb19641788608c9668bb3b4b3419a879c741e562cd948cd0c9b7a46322eb1d6bb12624d62cbbac764285)))
(batch 7 10 10 0x1212431d0eb2c9564b491c9e52234691931d4b449e524b6f2292523ce5a0d28f648c12468ec855641c28234b32d096b343bb2d2f2925a4752247642abbaa942f4468e2eb17eb3708bd3cc559e727948b73061e55ba0acc2bcc966bcc5b87f1571f64bae42d5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region71 : ClosedState 218 (0x2000000000000004000000010009000000000000000000000000000, 0x104004904826100000104100000000000000000) :=
(br 125
(br 138
(br 147
(br 155
(batch 6 7 8 0x5c5a7b4cec58d71166324c769afabb412be1568d918b348d4166873d6c1cf7b4cebf415ed8419263064e470f6b9d824455b8af478b25ff4d)
(br 83
(batch 7 8 9 0x4f0c41a6c323146279aa7104bb0855a6493389b43fce220d921c5829f2d221d85b193315763bd8a54f857c87acd8460a7e46564b8a874d17660d842450e64543036d66c37b41934518791828364dae7e63)
(batch 7 7 10 0x11a3ca3c48d764853eff3c40d2c14f8ab2bc5dd5e1e4e7b89ac0eec2bb2a811ce7b0aacfe2c37b1829f0c11bd56b31063053e8d0f1ac9471e363b09549a2cf695dc3fee25c6ba5c4c92ced36b1fe1324f5f8b99042649ebf23d84e35b)))
(br 154
(batch 7 8 10 0x73249168d12b678bf09b0d4f2cd539330c71f6591c12eb1678a3aedaa47d5648dfe26459b559a711960da34aad37089232660c6a553aecb258d1f1960c753baccc06335522a75d964a34111f648a78793fb095b5b5619b89fd3426a9e11b3b6590fb6dd5ff21)
(br 161
(br 56
(batch 5 8 6 0x9dc3cd527248ec2ff13b51e562baeb91d644aea653e466a891d85ff95)
(batch 7 7 11 0x4acc93044cd9221d779116d6261e3247fe26663c46bcfd4795a9c439336b88710e4f418a3cacb7a7e7fc8d4e1ae909965126655b053e2830f0a587c84759414e5ff230a9c855f51c91cfd4f2b4585da1c43ef2cb087348ffc88489a4909f429682792c92317684cfcffb0a9cc68d1623061e14e0c767a98d778c3e4214a67d4c3c6d3479596f1af4f1757589f6ad1e467f))
(br 77
(batch 7 7 10 0x3fca5079b5d824ed929f0a6cfc5dbfd4e58e6e63153192d5192f1539634ee6f2b0ff26f4129e326eb3b52c848796b9b89bd8c9b87964d349f90f9daa7592b23567e0c1aef1361b4d1e561e49d879265aa7114a6d147758bb19e66ac6c27898e3e5ac7f937b596f27737c4d4c6492e192ff11a2553d36436d)
(batch 7 8 9 0x135372825669a3fec231141b08f1648ab60a7c7f9639b8a32ed4e630e775a8e192f14dc20d9eeba69532b36b9dcaca79e22e663324c19c8bd26eeb17affb0c8c4ae9a29f6b9d81e5fe63146c93054b21)))))
(batch 7 9 11 0x2cc5f8276bb63137b1d44a7d059b3503193745aad9b211525282aa94659922acd4a1c859a17e911760735fa9ca3410e32d0a68bf78c9d23296ac3c1f5c21262c4c74314358cac7f86d7095129c57bfc579ce2ad4d368f359cde6b270aad450a215621c42c4daa570c7c33ed612621536c9799530d2a53289749d6126b4d7f853562850e22c47142cd41b48709334a0c62a555c859b09))
(br 107
(br 143
(batch 7 7 11 0x76c3c878f343d56a525a24446b25e315103b0887c55e20de13637a14821be470f143399fb1755b2c7588d81846992f307979bc62a1cc4295c5d85eaee4626cbd55a1c5d91d10eab91ade1ea71d63f60610a6f1667f8b875c3c5f9fb03aa8cb19b039a891c5c2f4911367904b98d928555bac32cc65e96e32c28ebb1732c0e2b37)
(br 176
(batch 5 6 7 0x3b643091fb1728e2b36391923818f1798b6cde2f15)
(br 44
(batch 7 6 11 0x1092123fcf18ea9c969292f95187864957172b69496727337a881e57657b6c3c5e885558459bd76ffc2890aad1721e5e90f66ca45e89755896c3d76ffbaa947982fd562ae82ed3361e1699bc24ff8ecd443d76475920b38b9d75b157570911356681d366f15)
(br 188
(br 8
(batch 7 8 10 0x17f030bf3045fbdd166f0649451e3046908b329451a19a26aab5f995227317e5362a1222fd1b5519335329152354a7f0fa2ac5c523152a87d3054a3b16e33479b25361cd5645c5fc0c84a2ef3458a422e6f32887c55e2122735581626f4d9562ae6a6522e8ea95fecb)
(batch 7 8 10 0x8ba1455bfc43e2af1091aae1e244994d44863aa57f9152ec3eb25e2a709f09f81b0487b34bd4b8cd0b71b59a8b16e45d6642484c757a21e9b65a155608b529b48494a7d64cdc246ab8788ba159650458899235962ac46b2e6a6523aa57f89943d1578887a144859a0f38ec2465c3d63550cd4be1e8ecd4304a22075fab971a6c566e29))
(br 20
(batch 7 8 9 0x78d0d03097c1c3c87879ac63b0921e43c668f37584890bfc8186350dff5507f348c928890bfcf153dd63a8512d58894ac61e1fe3fd92b18ea946584b97a6598c2074d31dc56255e4217e4b87d4dac5e315)
(batch 7 7 13 0x9797b5d49b0f2062ae1e2075f23a475472a707695ac9a58c8ee1d6b21e2de077b1dcdc818ba947b4c7612176ed162cd87a9c1e43b6eaab8484866eab3c63a8514790a0622c4e5faab8b858cb46683fcf2bb76c84b48bd45eeb2987a94b489f4b8c98490f3cde315))))))
(batch 7 8 12 0x1330f45ccf045e763dcb12299c144ce832127f488650fe10f669350a2709a9c4fe3350a454baac4ba2e64870a3487c759ea922e10a6f20c3e9627367875c55e225b2b2ce95c3ca08874dc66d044e2c33547452b864667c0c9184bd85fb17559b428626d92878a894b3c4d9229187ecde76ab8782657e874dc5f9cc33a4667aae062fca31cc5fca4918917e8a546aae2e63)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region72 : ClosedState 218 (0x2000000000004000000000810009000004000000000000000000000, 0x4104004104006100000000000000000000000000) :=
(br 142
(br 90
(batch 6 6 8 0x2659b0313607d59a4d7ec1126818936484db0471cfd3e26ecb059c6e5a9bd3c46d43969572ae8d9fc65946219bde59f21)
(br 50
(br 56
(batch 6 6 8 0xa30e7958cd39e46b3087b5d26486562fc73d1c1da935fcee072909db9cbb458bf59c6c5d896b2daeff)
(br 44
(batch 6 7 9 0x3fc2366ecf14a7917e1c2bf2886585d4a1bc7e9cebf46a445f82fe361e45217f1b77acc498935f84ed265546b2cfe09346ceddab1)
(br 188
(batch 7 7 10 0x2fcb31930316657e07431622a4b1a1cb44985faeea213670a4c38d63091ce5fd454f3b09324448d66b13fcdc4688d4c83aaa59a031d4676cb14f2324671a5c4288232e36c9588a45d87faec7fb2e8e2c5439690f32451926bf0e62fd2673a9e76192e30bf9da4648cc9238144aab1163213eb2e6e11)
(batch 6 7 8 0x790cf4da645fb844c8cf17f292947ea66a2912467199224cbb5fac424c46a645e9e64211ac914e4b849a1593090f30f0b34b89746cb56229))))
(br 58
(batch 7 6 10 0x39afc2c97a40dc3473fc2bd7e40dc2e70ef1cf2b48d7627c60a5dc60c72feda83819514a484a1e46d0f4691b5fcec878978485fa4783ab89dc3e97370a34f87fa35632d6592413e27d96cd4b8cf05559ac4f232c9bb3ce70b19b9764dcb165c8c73afd1a2d)
(batch 7 7 11 0x48c94d1c3e9ce53cec908c917ab30f2bb3b8b151d0c2c4c60a4da3245d98c40d4e9f3ca6c488bb3c8cb4b992ef0b21340d2764f8a32429f02ca4ea33b649370df3b919542ed12b89820592aa4d632d31a34304de38ca53fc4211628ce26f468cb1e50319737049916cb469232ec66c0cf33b87881a8dce38c65cac307022c6d20930fa9f58b2ea33b0498933eb2d6228ecb60cdd9285))))
(br 150
(br 102
(batch 7 6 11 0x9b39d3264c6c64863b5533230794d8a1a6e1e25e462a24af222952887247090734d89f4391763051c8ce37110b4d88738b5c85923b8826cb2218a4ca43c48df74325248ee30b249fceab12b248c528d47f9dd961129f236cf5983fd5991b2c2c4c9192b57fc2d461370c6973f84bc8cca752465649fbfe16a51320eb4d4db3df721)
(batch 7 8 12 0x84d1c0b165c26770f13b09558b8e12324b17fc8c5c63642c85982493a8ef12985bc54a1214ac2c4a91b297212aa1c5191ba184fe436d8582cdb4ca7d2364a451c5fa5c8616a57f9232db4325231cfb0b02cccb4ba1b049196da18a5ddca1db617216baf48d91bac8c703caee36f15282ef0b90a95fe1c56f4fc91d0e12d519e25d1b6084fe172109b288cf09b90b24ee4f9f5feb5))
(batch 7 7 12 0x47c8499b290a1baa8242470e468e566561ff1b07d64b8c19aaf7fa9f0b9f94b176f1206c999c843a8bb1770f48d221d4918ea8d5090317a52c8c8486ac26461773b1515dc261ebf94bb42a6232ec4cacc65d5c31d7f5191817a66abd2e196ff468c91c28d5447099aaf1c25a4a5e05fe196cda88cd578b4ea3fc65b34cb231e23864635c32d0eaf162e39dc7e72fd)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region73 : ClosedState 218 (0x2000000000004000000000030009000004000000000000000000000, 0x4104004904006100000000000000000000000000) :=
(br 138
(br 119
(batch 7 7 13 0x53cc7032d8e46117239087507dac9bc799e69ab1063906820ea9990a949b81e68e94a9466a52b15e4522476113991cdcf1b19332669c8c12676794ac44a5332ee1617599b2e472118e122c752b369e4e458ccc1c45dd36c2ab15629b3358891182b11282c4827525b6d52b1c4ad764ce8ef1acb5c8f937968a1c6c55cde5254cb4ca657090acccd262674726651a46bd4f92326e96af496aed56eb)
(br 133
(br 163
(batch 5 6 7 0x2deff9fccc29581566674118e788c72f4334b23fd094a832dd4c738ac6e32d)
(br 127
(batch 6 7 8 0x12d2ea94cec2a7219f92d0cf9091f3fbba5c50d160a2ab27621666bd0933fb2d3ed724227f214593f2768b28651dfc4ed622df4394a436d3892d1465be5b43139b7c8d96c7)
(batch 7 8 9 0xbd4aa94b08b54b863cea712673b63b3429b599694191c24c384bd4c2fea6952664b676c76693327699ca4a18e6c76bc3c48e7e4cd092424cec2a5b3929196a52525f8cf58c245889309c52a5596cd4b82feda91ca41235ea45c69526627ec294b2daf4f)))
(br 161
(br 70
(batch 6 6 9 0x4ac51c95e3d632926f210bf9193790d7468431c249d71f2958cb49b961a385667f2b179accccac893289412add5ae4cdfe237294b6134d)
(br 56
(batch 6 8 9 0x4b42ae4648dd7211d668491ab361669473c42c673a1968870b13eb5c25d6309949593ad2927e3369f23909d49f895d8f12b0895d3cff9496f4e4a9da65b65)
(br 63
(batch 7 6 10 0x247412648d87db087906d2bbfe525a65ab125625747258952a6631091e9b5264b52b25295dd5214c92105898e8f2b64d344854e5043ae6f21648a9c3c96831c2653475d818d4eb103cd4e65154c69560923116b115c8763a949b89b6b875a64ba9596b9e482032a6c6baed4a7927699789210bf64e445fd84848fa5914a796092d48433d234a6762902091cda4e45924a544a89527cc622c8751b2d6275)
(batch 7 6 11 0xdaab1d7210b16686b99e42291467f83a8cf3cb24bb7583cb24c766a0c1f541668b1ccd2b242304c9264c61627d1626d25db44386d0f2355885da4435288769a1f42c89923860a5c9279256330da1b59a4b121649628752a9c0b26b1626d0da390b1358b50e0cb3927299d04169321b4489cd634d1622c5161950639899a42a73ca94c621c43b2445ac4ea95))))
(br 77
(br 175
(batch 7 8 12 0x1614fc245574109bb25d610e48aad9b39302296ba18e516695315367b36721fea9e0433703410ffc0d84a79ae0abc0e5c156a7c0b46d79fd669b333026859a5d5819d855e449fd84a3961668f16bd669b2b0a5638ff2ec4dcc67fb3d6329156a78d79f94d1af4f0d729b97c0bfe664cd6b1ff290cddef1a3fccdb0d4e6f21)
(batch 7 8 10 0x46c94cac4ac95c869a486a73f17b90860e0c3fcc6638ff67dae5212b64b3cffa6cdc5a63660c4fd9b1b958f312a7f0ea438e2bb0e2cd109acb065a25ac8ac6534727e26ecd326d29c8accfd398f860ac65226ecd1fef114a294d758b065b3b))
(batch 7 8 11 0x28eb0cac156d7acccca99538d8d74dc4ff42ff9192bb685907fc6c7faea3fec73308e469b3905138891b3873d1d7e1339ddd5610b258cbaa9c5228c1ec24e39158ca49b8ff063518794ab5e66244bf94d0439ada4fee629a51c0899bfc57cddd721)))))
(br 150
(br 135
(br 94
(batch 6 6 9 0x3045f8a93a858a4ce2e10f21c57e25c4b9d5632903ca95de28e7154cb11aabf70d64589433883ea4dae1f48370d4453e864bcff62c46850d0675278eb4a94c549b66f21)
(batch 7 7 11 0x7126831d4c9e978a3a4c389cd7ee10e29a81f9c810e493acd6b20f2a518f0bc889b2ac0ee732a5261dcab4bb2c51ce21c66a056b2bf70865a4c4deca2d9fc4a9378f832ed737b29cc15735bcd74a1a6f6f90b34ac937099c3cd5fe1e47d6085f9f43a8ce20aa44846520a65c2b5))
(br 133
(batch 7 7 10 0xbf1772f2d424e7635c51a965e15c11aa3139c5febd0558ff63b356207fdd6e33f35cacd1dc3232a2aca12152b5075668775d97ed510e23d1a55906bd70c7c2c67e1c4849958e15e9fcbc67863ddd334d7f854b84398eabc875208cf27e873c8cf44bfd6a12624cca41871b6b8431e7e25f6da5bfd7b21)
(batch 6 7 10 0x60ad49499a08b639c449b356343066d2e433504b5f863246bf8f9714d44c89928e97388a1bfee228f7f5d6b2e12ea2ea9738c7c50e462ee4fe6b37ad94d8fc859b09)))
(br 106
(batch 7 7 11 0x9dc7cb18a770ca422e365f90311b2fd0e3130f48eba26f1b42c5de370966d44e20d41b6724119b5111b66d0415155c7e0624e1e42d1b28f4184afc2731b237417f895c3d1b50612bb488cd2d418d7e45c3c5f8bb17f4391c25c335)
(br 135
(batch 6 10 10 0x16955a87630ab58ccc2fc9555c2c606c71f2972109b43a969ca8252c588559b6b271908b1cdc5dec7538fa8e159af8b167e06671b)
(batch 7 8 14 0x3ab9c4999e4fd5721099aad8e1e449aad966309baea82a881569ba8cdca8c7e36137559c20c2b5b93b0aad995069f5146e43032c6a889baad832a2b18d89f9df1b0b2a09935acdf3711b9f8afc6e6f5190c249fa5e5de124fe721ccb0b1e3e4fccca8753504a0b1c998419544990449dccea264cb589331569338bfe430b)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region74 : ClosedState 218 (0x2000000000004000000000010009000004000000000000000000000, 0x4104004924006100000000000000000000000000) :=
(br 119
(br 143
(br 133
(batch 6 6 9 0x2de1f210959dbb418f396b89db25aa242cb196af0cb379922bd6a9b16aa366cd4559c251c55b857a3856a5e41d6862cdb452ef35908357b859b2d)
(br 132
(batch 6 6 8 0x1410a3a192da58b1c74a0cac95cb6b228258efecb2c646cde76ab22a5893718eed8d91522a311cdc6b7)
(br 135
(batch 7 7 13 0x4d41f56f5926b211d62731558a841bc37a5455a3cf24a475a6d0a29cfe592462c57652ca096323b6f28377acc8d1b55d4c4b40ff638eac6b2386421bc1cc139bc3f98c922dc2698d2255063439442235c3ad06a9508ab08e98eb2b14842ecbd96b84e22aca0ccd1d2ca3447458d4d7609b66adc70aede677)
(batch 6 6 10 0x566462656a534a392197a84246ab9cd8c48ec2246a52ad8e12d65a8de3596b89748cbba6eab7582ad632312d55bc41773f48846997370eb5e9965958dc63b15))))
(br 149
(br 133
(batch 6 5 8 0x13566ca4b19754cc456eb63a78acc568f5321e1295fc561217ed570891bb422e53156ba341ab352af2d8782dd36d59084db565277)
(br 135
(batch 6 6 7 0x1230d553adc48d3ecb22a8daec2ee764b64648c3e46c8da2b4316e94975a7c8d1a53d1b0b7a794fc3aeea6ab)
(br 138
(br 70
(batch 6 7 10 0x2a6a3ab255d3fb8afc5d97f210ab48936b11565d81c4738eaad7f092361cd7a246cb4fbac17aab918ab12365cbe6ed7)
(br 169
(batch 5 5 7 0x13726e4de12ab0ab3ad7e1cd9a2fccd3184bbad7ab7)
(batch 7 7 11 0x22d7e78ac4535321e74d116b7129a7c8d62570cb4f8bd1429f26eab919291434d5b9445d92f51d2251e12246b11e2bb2f5ae6f095388394880e2835b935324cd235888525c336468b2c65ba644f8bf5baf4ae1969f2c72317617eb1758eb66adca226cab246b125ebb26e2adaebd3787ca684c94d42a7cab5897a246a3a45090e6eb5f8b732c5abcd9a4b)))
(batch 5 6 9 0x163252a0bb636071ac66e5daac58d0a2088da7c6baaf2290b2438c4ee526555afe3b09))))
(br 155
(br 135
(batch 7 9 9 0x23b650c760c136b18ed9676ab0fd49a864b4fd19a24d2258c747e9298ea3676cb0b3a387317e2fe3b535591d24ca1d1c66a8e25c3eb365b535bbac26acd948cd96855ac63a07966adc66b1c3e2f4b723a2ad4ac746866b064dadceef3)
(batch 6 6 9 0x141768c72de38f2290b240912baaedebf8ec244b963658c1b2d2f0cd9cd8dae4bd7125f218e85fa2cab75897bacbd8a7c8ee31d2f62c6e20bfafaae122dd2f75a363715))
(br 135
(batch 7 7 9 0x11b1e72d0bb0f390dbe6aa704eed2d59694f90d5c16f210bf66a432d6a93378d1c968a0c8d2d25a2427375aec4bb2d564cccb78b5c8d896906b75d99625c8308d52aec474f260a2de625a3f48dbb66b091218598325b5f91b5c52cf20e68d43a9556c7)
(br 133
(batch 7 7 10 0x3ac4fee32d031d0f359fc6cb896d979574b59a29f4d177b68e1abcb5ab2908d9ccc718e25838996ee05f88cea99b6cb59a4d417ee196995ab210a39196a5f9574b61216e2dd7ee316e96d5c5f9415ed1dd648c48e5e99a35af15)
(batch 6 6 10 0x19614155d7d297695f4ed210abafafe3b092525a92d23ab74fc5fab210939a9f294b56f538d8972731b08765d3c25aab4fe9ed70c0a2c45d3e7e18f3f90c7496a5ea3bae4715))))))
(br 113
(br 143
(batch 7 6 11 0xb1b69d6bd26a325d6d5055b25aa16ebf8ec0c166824fe421925996826cda136b131aac58ade3b0912d6b93525f1d8185faac658ab3aac4236872d84bf49d93b648c11aec9798c126e2cd43535584d90375a12c91532475da095396a9490832536d74abcc9096f28cfe242632551aaba18ab133558bfb8c75fa2fc648ab9bb5c0b8d4d56915fc756f15)
(br 149
(br 70
(batch 7 7 9 0xa727cc922a456eb230d74f8be6b1fe454f29522a16f5116f158186b29e360b77ec2484ca44fd2948c5616bf21617f097e829c9229d17092522ad3f13712f47b4cb516ff8eac47f96a4b5aa26f238a8bd0b5d1e135114775d0e3b21)
(batch 7 6 12 0x1933f564579ae2071d212d79faaebf19640c94c2d7f2f23a7e8c98a864cdcd60d7a68b78ec0c48c6d7e17eb73f5621e6fd2131b2a2212915f8fd17a3e88b36a9d621827911e48afc7eac4b31d0eb9187909197afd6e3cdfb151a832dfefd2131b1823fc2edfeb15b81f5feb17ec747985ecdc97afd6f150fda44845a8b764c75fe2724e515b1d3c1af7590d1e1753))
(batch 7 8 11 0x1fa3063a17eb78bf5bc75d6193351824d44fe0d21648b1162655fc7637090c990852b04a185ad4d4360a4c326c6156b19695390b2e3aff21290c0c8e9095b8931d6c92beb716f834be3616f210a0d8d6f2f16ed70b7a6a53092522865ea5818bd2a695142206a14f97a16e51a85922944daa74360cbc559821d450bad922ac31db41050abd5bc85ff15)))
(br 107
(br 143
(batch 7 6 12 0x9cb358418d46f110e55887166aba1bac584519768d55c24bb92dba8998a52b2254e68d45646bb4392b23a78aed6e0cb449bc18e7621cad9cc76ca6468d037db71e0df2b5d88e94396dd6475355c3c64a2a1326b1cc4bb2cde4dc5e9cde61dc4a4c966a6d6f0311a32d9a4b4a5a6afd12a4b49ad8ea72b558469fa295362942652f2365a1c388cba1e461354b596091395650e8d39aad8f0b)
(br 169
(batch 7 8 10 0x2ee461167ebc44491652831b253653b2e3aff031add661544cdfe7916efd0b19aa669cbb5762ea5bb354f1fab30de2cefd3b4e630e3798e76bb55c3c2ad7a9493551e4618b61d2abb30e0de73b3aae1f0b)
(br 59
(batch 5 6 7 0x2dcb376a3b293c423ac94d8630c98e86391a7d96ff)
(br 70
(batch 6 8 9 0x10929b150f391a2a32e1e4242de9b1581cdc968bb8489caec196e14abf4ed8794b5e42ee67698ebfc0ab5fc3dda2fe3a2ac819e66321e42d035fa2e2b29)
(batch 7 7 12 0x19a75c8c8ec0c94c2c668eb9191d8182dd7f031924a59af38a92d4548ecdc3fd038e8fd8aa9c8a88a9e42278a5458842a2ab15588ac3c4561ebb788a44d556212bf10f428cb3cd36b18aa8419af3082eb8ad846a4d4048bfd57356689a8bb4dcbdfb0f0cd79a061f4f126e751fa594a3d2c5dccce2857fc742ac9c8b39bade1e4a4a1818b1286ab2f4c979c543f69)))))
(br 133
(batch 6 8 9 0xa9a8e0913c52ae19ca6afd0878490963bb443d4a1c459c97a99b421cae54cdac75585dd5955c8c25454ec66d55cd5fa2540e287286595588758b1e5acd)
(batch 7 8 10 0x13b12e484cacf0c70909ddd6822a6679cc5994795896a76aba9d0e2b1b19a059669fc6f11d52a34336521c28312a9746c8d5611a475227323a948832c66a391337082146aab8e9bd9f0f19a3366e3b452b3466851a958f2343846c751b1cd9e4cc90cdc4a8fd439354dc4e4d537bb96c4de121c59a7526a3357119b63288e1135388fd4d4b6cdb794119b355fc8c4891d70b3d5703)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region75 : ClosedState 218 (0x2000000000000000000000010009000004000000000000000000000, 0x4004104004104006100000000000000000000000000) :=
(br 125
(br 138
(br 161
(br 102
(batch 6 7 8 0x2d4c70bbad67e310793689f92b6acd57e4d45d672ff639c43281be4458e6623f1f59266b192319695a463bb4cd4f2b1)
(br 166
(batch 6 7 9 0x2fc79a4d43091965582367358d1d9eeb2423bc90bcc51d1d3e16463bbc63bcc998a19ad7d564cc5dcac53ddf0b18230526f31e21f44b8b4478e4f211e4b2668d60d1d62d724eff)
(batch 7 7 13 0x4cc99dd491afcb19fe2ca594fab101ce450969238b128e51c26ea1ff6f5d6cb29242029bfd42b152cd4a382fcff7558dd616acf28eff9c819f69a38bf6bcd6561476aafc2fd5617660e0c148b265410e594691cab7558b5c30485dd562ff94937085a965210ec79ab5e436d26648eea28f235f94113f6bc8e6a48c6bcd6435d)))
(br 167
(br 102
(batch 4 6 4 0x29b691269a9c42ad6b21)
(batch 7 8 11 0xa0af413f235ec84a09cebf0bbc689a971c6c850e1df5d58a94a99759986095f46a178394865a966a26e42e724d6baa530e304cb9bdb642ff26653494cdc52ccca69762ed4af10c14f85313365a1d4aa19093511abd5f8bb0ea9710e5350a142bb40cfe2ec9aa167e5512e4ceb21967f14abb9486d256ac92e9a7911e176bd46b0562d71419385b72248eeea6cfc11aab50d057f09))
(br 143
(batch 6 7 9 0xa392e71139c394114659bcdde2c44b9c66b5919ea0c249bab27382c67931cd69a236e704b98e6acfa3bac282bd28ea51062c4d577b35e64fc2958e60d05cf27)
(batch 7 8 11 0xab4cc4a612c724e38af4b18cb4cdfe2dad7a684fdff2929b27b3ac4b28a3923b49e66a171559e69a5b4264d53ccd4e2cd0c7b6a6a4e53519e9c97b9abfea7210cd91923908ef16d73cd42c6cd9c8b1b366b37a98bf23613e58da6daeb08f66c9c84ca68e17af30bd9f8c10c179bbc7d5897ed714767bac0f24b58b369b2b))))
(batch 7 9 11 0x33d0b23e23653091c2194919278fb1cbf24e7185813271ba9e4b506353cac51d0e6486f26c4db24e227eb57088fdd4a0aff770a3dd50a28f1f43d8e360ea164459b482c990c0c3bd9209b95b24e21b47590c2d9b35))
(br 119
(br 155
(batch 7 8 11 0x13913b65c84a6c249ca12fd13e24323528c718eb31439a855cd54a48e9e117174aedacb6b83f97e2fd6e2fc459aab720db43c84862ea1658835ea95d6156551a475a8ea10a1b2e2e38e572917e28c46afd43418484fb2ceb0b35bafc9aad59b15)
(br 143
(batch 6 7 12 0x1ab212d43366a08750c556a424094d759709768a38aa8417b1552d0ec155d044bcc3d6493927acd062af11fa0cd3b673358594713fc6d6450dd676ce4356b25a9596b8cd75cd62b23)
(br 149
(batch 7 8 10 0x42485d3448e17352525a66a78c5448491cd616848cb302eb29af18a91c48491cd6167ea12302eb3c62a35182648c978864b8c64bcd4e22af15d84d5eea5212e155a3c4d616425da4a42eb418bc25fa4e4938eba6bc62aa11297e891cd616283178485eaac2ae9a1574d5dbc62ad7)
(batch 7 7 10 0x2954d76c8414aa6bb6421da66c8e6b0b242a6c242db290a5b2e53098bbf4528bf8480e65551aac23612bf5095d17a9cbacb4a4e14653d4acb63956d71394fd4f3ad2e5ab36465749792f49e8e49daf4d12712f5d8ab63a2442c5ec8eea7952d05e315))))
(br 113
(br 155
(batch 7 7 11 0x1212fe6ad5212fd22e638f15e8f11e2bd3052a2065062ed72861438da0a9b0922e2a7175041b5434d5bd9c0d7b6d0e2e2869a2ba8da0e457e0b70a19ad3ecb50d8ca6836d06c65b672eb17a3ad7e2fd462fcbd09352b051ad7978b51539f95453e523ad2750c7fd3eba48d431d727c09f45f982304d231d3e252bf5bdb64315)
(batch 6 8 9 0x90a6ad514191923252bd1094fe524d64ebf85bf41ae6fa693f13585d3c55e72acbac9fc2647152da4bc50f0f598a8d51d649de22ad9715a090910952c5484a6a5055317a958adfe471f))
(br 107
(batch 7 8 12 0xa3d949ca4e4a62e4a612fd0ab10acd91cd44d69e45cce32cb197a8d94923116a6c5c26d425357e09f6088b5fd7d1b039b88b97665d35e3152121972142d4a4869a3c4a1a5685a9485d75297e866ce476c8c136c966c0e6a18f232822c54355bac4692a1fd46283233c50e4840ce630f22ece631aca35567e8bb21c5da848d5bc5c1e59a78bce2b1f)
(batch 7 8 9 0x2c4b1a8253c33dd646ab132a0c2c42c8bbae42216a584884c848bad69a40e6aed13742d4a45eba22e2877542e46a594855d5c4a855c8dc3039abf404cc8e6b63559418d95d5061214178a1c50b3dd715)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem region76 : ClosedState 218 (0x2000000000000000000000010009000000000000000000000000000, 0x4104004104006100004000000000000000000000) :=
(br 131
(br 126
(batch 6 8 10 0x30d392132d13b2774b19614595a557f41848b12ecc30a9dbcbeac73382abc2c458b8441502af65a36720b2ac6765954bbce442c5fe1876f0cb61bb458d2e8b7196c8c848d71c25d92361a56731f)
(br 118
(batch 7 9 10 0x17e46c8c4a8b31469b0b38dbbcea17ec146d04616d221665bfee21875928f0b14a618c358acc3393b57bbe3613795a36b312b08b38ac686c38790909fb0eb30b8fcb46591a187438f830e8b2d05da651b090a7a1c7c77c3d7f29)
(batch 7 10 13 0xb10474c95432c58cee723fe424a432af321a29342774b9ca7e1863bf12c1b88b8b0cc1909f417eaf1ff4d908af2fce32362a42fc9b3c9d5861822fe16af043aa4ea48c15275acc8432c3a2861b8cb3529349188117e75618bf0bf578a931c21e422d619d45982cd532161a568a304c3528f65ad513310b153596191b390e19dc7c0ea35553594a93f6bc869b05)))
(br 119
(br 143
(batch 7 8 11 0x38448455cb5d62ad8e5bb5460bb43ad762bc25ae155b1cb76a8cb1972d76c2c60857556304ba946ab0ed0495a172d65c24a69767085f50e8d2da2accb75c84b8959425832d52855a12cb76c541574d8aa12fd)
(br 149
(batch 6 9 9 0xc1cfe5a2fe52356430b0997095b75822d7ee116eeb6a86097eab12d4a5ae4b4a5a0e12bb76c3c16ebb0fabf7589b2edc21214ab046ba352d5282ad7e73176d776c541634735e2a2ee12fd)
(batch 7 9 10 0x15f9ac2446d763857e2ac2456eeb252559295fb85aa29f1b76c2c176ed9a87e9af3591a42354156d5708ed84afe5b0f25e4b455a1e2c52365b5dda216bb16ebf12d5fb856a2ec2ed82d70bb6b896b85214c9942edd6e352c5412ac91359db2e121db351d676ca5210d5608d5908ab46ceb5fcb61e17eeb1daa0a5f1b0d7528d76087f2c66f1d6e3658915fc8e2b37)))
(br 113
(br 143
(br 74
(batch 7 9 10 0xbb1768d047c2e5ab50bf014a9729cb472c385b54618a93d8911fcde17e6193f8592f0c309caa99b6c84fa0c20de6126a642adae5d9974d46c1443a12212af589095f8b11aeab5d9392736d2c2456a74f42586fd)
(br 101
(batch 5 7 6 0x4d4455fa8d14745586b51231b62a1948d21263ca49dcd60aa5)
(br 65
(batch 6 7 9 0x1150a5578d5b6c14485aa8a9051030b3ed649a82dd77054682a90326b3f2d8db0552b5c12d6ab0e168abac0b75dc151a186a0c154b09)
(batch 7 8 14 0x40c19d129b0b7829fc3a842c142761f5991225a6cde31c6a9e4fe3508aaaca231c7318e7f258fd0a53f90a6d378fd193210a536c16fe6110930d364547ec15575304e5498e8d09a8c31953230cfb05529155a890c14fd6a8ec4546ac8582156a5156d564860b5d6e4546ac158629))))
(br 149
(batch 6 8 8 0x2d29c842e7f5996a543a8bf17e79db4fa16f150c390a730b96ad40ff3ec86065e49cca40953ad165b2185b545daea7992f28ebf858c308da2afd033ce2afd)
(batch 7 9 12 0xf31396493b638774a45ba942fe528d75c14516064e4b7977ced0c31cd791bcc4a85fc251b0382c844a54a2fca5468eb05fa35561054688d75d7d6f2948426526192b775cbe0632cc31822652aa53f5ff1521227ca58a8a91bc84a4235515a69f45b863adc22cde1fc662dcaf0bf37a2c964d4c9094cc31e133fa6a360b1b)))
(br 107
(br 143
(br 118
(batch 5 8 8 0xab0aba1c5419d564b8b7132eb3f8a9cac87256a5a44a961c3c8492b21f3529654cb5570b)
(batch 7 9 11 0x12115e156872981ed56951568733843390c30cf0363b049b94f1767f9a8135364be9f21a1878a64978598c485d2edb213e8ab0bf30d0b909f52a4ec2ae1f3516e50e1250cbfabca410a810ce216ab32b1e822777516e1e737b1c0c9ba830994d749b93b9f90f9a93b207378ad351b0515e20b0b5d885aad7e135a990579a16ab6193332d030c99c8bf31e5b0b3cd1a58481cd50afd))
(batch 7 8 10 0xc33042c6728d216ac9632d09ba5440d7e8da6937186851672fc56d96b355896d4d869587bf45d9355892d0de65759414b6162c447aa654d569506d3a96229684cd4ac9717fcb52abb2521fc4b576ab2b96ebf878bf21f290eb94a362aed))
(br 117
(batch 5 6 6 0xaf46a54469b48aad410f0928228f2ba6c5686ed)
(batch 7 9 13 0x282a530c5591a21d4a61c1429494a82eda1c24386464ee6e30c3a8549d6b32d5a8909f430d36a52360a1866126a8525a9ca35fb0f09dca4277091022c9329bae9b41e29736a548d9c28d8284acb4708af4ace5fa2c71b28f2d035a0c25db0b0a582899cd5da16a2acbf4aa1c26b5347a5e9e095bb6174126e4a494aae17438485060a235faab152c31fa52acdc303))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem closed : ClosedState 218 (seedR, seedB) :=
(br 122
(br 95
(br 97
region0
(br 91
region1
(br 85
region2
region3)))
(br 101
(br 90
region4
(br 84
region5
(br 82
region6
(br 86
region7
region8))))
(br 93
(br 130
region9
(br 135
region10
(br 125
region11
region12)))
(br 96
(br 130
region13
(br 125
region14
region15))
(br 97
(br 80
region16
region17)
(br 99
region18
(br 102
region19
region20)))))))
(br 128
(br 106
(br 86
region21
region22)
(br 102
(br 130
region23
(br 150
region24
region25))
(br 130
(br 78
region26
region27)
(br 90
(br 138
region28
(br 142
region29
region30))
(br 86
region31
region32)))))
(br 146
(br 101
(br 86
region33
(br 74
region34
region35))
(br 107
(br 86
region36
(br 74
region37
(br 56
region38
region39)))
(br 113
(br 56
region40
(br 62
region41
(br 68
region42
(br 74
region43
region44))))
(br 119
(br 80
region45
region46)
(br 125
(br 86
region47
region48)
region49)))))
(br 152
(br 62
(br 113
region50
region51)
(br 68
(br 107
region52
(br 113
region53
region54))
(br 74
(br 107
region55
(br 119
region56
region57))
(br 80
region58
(br 107
region59
region60)))))
(br 158
(br 68
(br 119
region61
region62)
(br 74
(br 113
region63
(br 119
region64
(br 125
region65
region66)))
(br 80
region67
(br 131
region68
(br 113
region69
(br 119
region70
region71))))))
(br 86
(br 170
(br 131
region72
(br 125
region73
region74))
region75)
region76))))))

end OMA.W315Red111Case

open OMA.W315Red111Case

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro r h108 h111 between h134 h104 h124 noRed noBlue
  apply closed_to 111 (by decide) [124] [134, 104] (by decide) redSites blueSites closed r h108 h111 between
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst q
    exact h124
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact h134
    · exact h104
  · exact noRed
  · exact noBlue

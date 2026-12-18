import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R2

/-!
# Blocking the red endpoint with 131, 119 and 125 blue

Positions are numbered from zero. A red endpoint at 217 would give red cells
at 108, 109 and 217 and blue cells at 131, 119 and 125. Cell 155 is blue and at least one of 147 and 135 is red.
The certificate for this case establishes a red three-term or blue fifteen-term
arithmetic progression.

The bit-mask propagation and branching checker draws on Michael Siebert's
Green14 proof, and the first-red bridge is due to minimumnz. We reuse the
compacted lane checker from the sibling case with 131 red.
-/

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
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))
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
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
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
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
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
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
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




def compactSlices : Nat → Nat → Nat → Nat → Block
  | 0, a, r, b =>
    if Nat.testBit a 0 then ⟨1, r &&& low 218, b &&& low 218, 0⟩ else ⟨0,0,0,0⟩
  | g+1, a, r, b =>
    if a = 0 then ⟨0,0,0,0⟩ else
    let w := 512 <<< g
    let l := compactSlices g (a &&& low w) r b
    let h := compactSlices g (a >>> w) (r >>> w) (b >>> w)
    let off := 512*l.size
    ⟨l.size + h.size, joinBits off l.red h.red, joinBits off l.blue h.blue, 0⟩

private theorem fact_shift {N : Nat} {c : Nat → Bool} {v : Bool} {j l a : Nat}
    (h : Fact N c v (l+j) a) : Fact N c v j (a >>> (512*l)) := by
  intro x hx hb
  apply h x hx
  have hb' := bit_down.mp hb
  change Bit a (512*(l+j)+x)
  rwa [Nat.mul_add, show 512*l+512*j+x = (512*j+x)+512*l by omega]

private theorem left_join_fact {N j size : Nat} (hN : N ≤ 218) {c : Nat → Bool}
    {v : Bool} {a b : Nat} (hj : j < size) (h : Fact N c v j a) :
    Fact N c v j (joinBits (512*size) a b) := by
  intro x hx hb
  exact h x hx ((join_lo (by omega : 512*j+x < 512*size)).mp hb)

private theorem right_join_fact {N j size : Nat} {c : Nat → Bool}
    {v : Bool} {a b : Nat} (h : Fact N c v j b) :
    Fact N c v (size+j) (joinBits (512*size) a b) := by
  intro x hx hb
  have hle : 512*size ≤ 512*(size+j)+x := by rw [Nat.mul_add]; omega
  have t := (join_hi hle).mp hb
  rw [show 512*(size+j)+x-512*size = 512*j+x by rw [Nat.mul_add]; omega] at t
  exact h x hx t

theorem compactSlices_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool}
    (g a r b j : Nat) (hj : j < 2^g) (ha : Bit a (512*j))
    (hr : Fact N c true j r) (hb : Fact N c false j b) :
    let o := compactSlices g a r b
    ∃ u < o.size, Fact N c true u o.red ∧ Fact N c false u o.blue := by
  induction g generalizing a r b j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst j
    have ha' : a.testBit 0 = true := by simpa [Bit] using ha
    simp only [compactSlices, ha', ite_true]
    exact ⟨0,by decide,fact_and_left hr,fact_and_left hb⟩
  | succ g ih =>
    have hne : a ≠ 0 := by intro h; subst a; simpa [Bit] using ha
    simp only [compactSlices, if_neg hne, Nat.shiftLeft_eq]
    let w := 512*2^g
    let l := compactSlices g (a &&& low w) r b
    let h := compactSlices g (a >>> w) (r >>> w) (b >>> w)
    change ∃ u < l.size+h.size, Fact N c true u (joinBits (512*l.size) l.red h.red) ∧
       Fact N c false u (joinBits (512*l.size) l.blue h.blue)
    by_cases hlo : j < 2^g
    · have ha' : Bit (a &&& low w) (512*j) := bit_and.mpr ⟨ha,bit_low.mpr (by dsimp [w]; omega)⟩
      obtain ⟨u,hu,hur,hub⟩ := ih (a &&& low w) r b j hlo ha' hr hb
      have hu' : u < l.size := hu
      exact ⟨u,lt_of_lt_of_le hu' (Nat.le_add_right _ _),left_join_fact hN hu hur,left_join_fact hN hu hub⟩
    · let u := j-2^g
      have hju : j = 2^g+u := by dsimp [u]; omega
      have hu : u < 2^g := by rw [Nat.pow_succ] at hj; omega
      have ha' : Bit (a >>> w) (512*u) := by
        apply bit_down.mpr
        simpa only [hju,Nat.mul_add,w,Nat.add_comm (512*2^g) (512*u)] using ha
      have hr' : Fact N c true u (r >>> w) := fact_shift (hju ▸ hr)
      have hb' : Fact N c false u (b >>> w) := fact_shift (hju ▸ hb)
      obtain ⟨v,hv,hvr,hvb⟩ := ih (a >>> w) (r >>> w) (b >>> w) u hu ha' hr' hb'
      have hv' : v < h.size := hv
      exact ⟨l.size+v,Nat.add_lt_add_left hv' _,right_join_fact hvr,right_join_fact hvb⟩

structure Trimmed where
  g : Nat
  size : Nat
  state : Nat × Nat

def laneFlags (g size : Nat) := tiles g 1 &&& low (512*size)

def compactAfter (N g active : Nat) (s : Nat × Nat) : Trimmed :=
  let clash := diffuse 9 (s.1 &&& s.2 &&& tiles g (low N))
  let live := active ^^^ (active &&& clash)
  let o := compactSlices g live s.1 s.2
  let width := Nat.clog 2 o.size
  let M := tiles width (low N)
  ⟨width, o.size, (o.red &&& M, o.blue &&& M)⟩

def compactRounds (N : Nat) : Nat → Trimmed → Trimmed
  | 0, p => p
  | n+1, p =>
    if p.size = 0 then p
    else
      let g := p.g
      let t := step (tiles g (low N)) p.state
      compactRounds N n (compactAfter N g (laneFlags g p.size) t)

def enterCompact (N g a : Nat) (s : Nat × Nat) : Nat → Trimmed
  | 0 => compactAfter N g a s
  | r+1 => compactRounds N r (compactAfter N g a (step (tiles g (low N)) s))

def endCompact (N : Nat) : List Nat → Trimmed → Bool
  | [], p => p.size == 0
  | r::rs, p =>
    if p.size = 0 then true else
      let g := p.g
      let a := laneFlags g p.size
      let ax := a ||| (a <<< (512 <<< g))
      let s := splitLanes g (tiles g (low N)) p.state
      endCompact N rs (enterCompact N (g+1) ax s r)

def rejectCompact (N g r0 : Nat) (rs : List Nat) (h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (h+1) code s
  let M := tiles g (low N)
  if z.size ≤ 2^g then
    endCompact N rs (enterCompact N g (laneFlags g z.size) (z.red &&& M, z.blue &&& M) r0)
  else false

def HasLane (N : Nat) (c : Nat → Bool) (p : Trimmed) : Prop :=
  ∃ j < p.size, j < 2^p.g ∧ StateOk N p.g j c p.state

private lemma laneFlags_bit {g j n : Nat} (hg : j < 2^g) (hn : j < n) :
    Bit (laneFlags g n) (512*j) := by
  refine bit_and.mpr ⟨?_,bit_low.mpr (by omega)⟩
  exact (@tile_bit g 1 j 0 (low_lt_512 (N := 1) (by decide)) hg (by decide)).mpr rfl

theorem compactAfter_hasLane {N : Nat} (hN : N ≤ 218) {g j a : Nat} {s : Nat × Nat}
    {c : Nat → Bool} (hj : j < 2^g) (ha : Bit a (512*j)) (hs : StateOk N g j c s) :
    HasLane N c (compactAfter N g a s) := by
  let cl := s.1 &&& s.2 &&& tiles g (low N)
  have hn : ¬Bit (diffuse 9 cl) (512*j) := by
    intro hc
    obtain ⟨x,hx,h⟩ := (diffuse_bit 9 cl (512*j)).mp hc
    obtain ⟨hrb,hm⟩ := bit_and.mp h
    have hxN := bit_low.mp ((tile_bit g (low_lt_512 hN) hj (by simpa using hx)).mp hm)
    exact Bool.noConfusion ((hs.1 x hxN (bit_and.mp hrb).1).symm.trans (hs.2.1 x hxN (bit_and.mp hrb).2))
  let live := a ^^^ (a &&& diffuse 9 cl)
  have hAl : Bit live (512*j) := by
    have hn' : (diffuse 9 cl).testBit (512*j) = false := Bool.eq_false_iff.mpr hn
    change (a ^^^ (a &&& diffuse 9 cl)).testBit (512*j) = true
    have ha' : a.testBit (512*j) = true := ha
    simp [Nat.testBit_xor,Nat.testBit_and,ha',hn']
  let o := compactSlices g live s.1 s.2
  obtain ⟨u,hu,hr,hb⟩ := compactSlices_cover hN g live s.1 s.2 j hj hAl hs.1 hs.2.1
  have huo : u < o.size := hu
  have hpow : o.size ≤ 2 ^ Nat.clog 2 o.size := Nat.le_pow_clog (by decide) _
  let M := tiles (Nat.clog 2 o.size) (low N)
  have hlt : M < 2^(512*2^(Nat.clog 2 o.size)) := tiles_bound _ (low_lt_512 hN)
  refine ⟨u,huo,huo.trans_le hpow,?_,?_,?_,?_,?_,?_⟩
  · exact fact_and_left hr
  · exact fact_and_left hb
  · exact masked_and_M hN
  · exact masked_and_M hN
  · exact land_lt_of_lt hlt
  · exact land_lt_of_lt hlt

private lemma compactRounds_hasLane {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} (hc : ¬Goal N c)
    (n : Nat) {p : Trimmed} (hp : HasLane N c p) : HasLane N c (compactRounds N n p) := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    obtain ⟨j,hj,hg,hs⟩ := hp
    have hn0 : p.size ≠ 0 := by omega
    rw [compactRounds,if_neg hn0]
    exact ih (compactAfter_hasLane hN hg (laneFlags_bit hg hj) (step_sound hN hg hc hs))

private lemma enterCompact_hasLane {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} (hc : ¬Goal N c)
    {g a j : Nat} {s : Nat × Nat} (hj : j < 2^g) (ha : Bit a (512*j)) (hs : StateOk N g j c s)
    (r : Nat) : HasLane N c (enterCompact N g a s r) := by
  cases r with
  | zero => exact compactAfter_hasLane hN hj ha hs
  | succ r => exact compactRounds_hasLane hN hc r (compactAfter_hasLane hN hj ha (step_sound hN hj hc hs))

private lemma extendedFlags {j j' g a : Nat} (hj : j' = j ∨ j' = j+2^g) (ha : Bit a (512*j)) :
    Bit (a ||| (a <<< (512 <<< g))) (512*j') := by
  rw [show 512 <<< g = 512*2^g from Nat.shiftLeft_eq _ _]
  rcases hj with rfl | rfl
  · exact bit_or.mpr (Or.inl ha)
  · apply bit_or.mpr
    right
    apply bit_up.mpr
    constructor
    · rw [Nat.mul_add]; omega
    · rwa [Nat.mul_add,Nat.add_sub_cancel]

private lemma endCompact_false {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} (hc : ¬Goal N c)
    (rs : List Nat) {p : Trimmed} (hp : HasLane N c p) : endCompact N rs p = false := by
  induction rs generalizing p with
  | nil =>
    obtain ⟨j,hj,_,_⟩ := hp
    simp [endCompact,show p.size ≠ 0 by omega]
  | cons r rs ih =>
    obtain ⟨j,hj,hg,hs⟩ := hp
    rw [endCompact,if_neg (by omega : p.size ≠ 0)]
    obtain ⟨j',hjj,hg',hs'⟩ := splitLanes_sound hN hg hs hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
    exact ih (enterCompact_hasLane hN hc hg' (extendedFlags hjj (laneFlags_bit hg hj)) hs' r)

theorem rejectCompact_sound {N : Nat} (hN : N ≤ 218) {g r0 h code : Nat} {rs : List Nat}
    {s : Nat × Nat} (hchk : rejectCompact N g r0 rs h code s = true) : ClosedState N s := by
  intro c hn fr fb
  let z := collect (h+1) code s
  unfold rejectCompact at hchk
  dsimp only at hchk
  split at hchk
  · rename_i hz
    obtain ⟨_,j,hj,hr,hb⟩ := collect_cover hN (h+1) code s fr fb
    have hjg : j < 2^g := hj.trans_le hz
    let M := tiles g (low N)
    have hl : M < 2^(512*2^g) := tiles_bound _ (low_lt_512 hN)
    have hs : StateOk N g j c (z.red &&& M,z.blue &&& M) :=
      ⟨fact_and_left hr,fact_and_left hb,masked_and_M hN,masked_and_M hN,land_lt_of_lt hl,land_lt_of_lt hl⟩
    exact Bool.noConfusion ((endCompact_false hN hn rs (enterCompact_hasLane hN hn hjg (laneFlags_bit hjg hj) hs r0)).symm.trans hchk)
  · contradiction

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectCompact 218 g 4 [3, 3, 3, 6] h c s = true := by decide +kernel) : ClosedState 218 s :=
  rejectCompact_sound (by decide) hk

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem cert1 : ClosedState 218 (0x2000000000000000008000000003000000000000000000000000000, 0x800000820800000000000000000000000000000) :=
(br 113
(br 83
(br 127
(br 140
(k 7 15 0x6740c8e8bb2f5fa284af658bb7995b6aa247e93d74aa630ccd19b11256fd384f612afd35686345e6971963557632dee21d5ea18d54b97aa51ea7e8c96a9773113b5d8af0faa6ced434c48379997150ce958d5a19773f1532d96354c7954437d6ca55da627b8bb54e7ea1cbc65ea616c8344b3654d9b8a8bfd8d031c3534b8b52f66232686a3)
(k 7 18 0x14dc09963cc34f32530945486a56a8c449ea421ab4d8694d8a945535158893d8e837c35152c7211dd114c65e186449115694258a5d2fa18932c248c543da2295aed3115398c0c4f6128ea2aa4a1a4241a4c689a1a5d7f5525e0f34be2a7ecec6ac851740c3e943330d5b1c767aa98f525d114247ea9488be656444fd01da5e2a3963a7ccf4a3a18f574884cac72a2b5317e558e58a9e7434be624ae7f41))
(br 129
(k 7 14 0x13145cf11ecc70de1e2cb4b90e1fd56c3d3c2ae2e506263a6128dcfc3945e98ef137cbc989123d4f98e9251ea89a1288cc4425ca395ea2b56af92e289476824bafc3d4bcc94faa491b45d09444bd39521988cda18f55094d86b2425de21e31d4ed291e32f5b89124254e2284cc44be3a4bea69dcfc975fd548491154e624b859deab73352565c68ba494bf51346e7f19)
(br 95
(k 7 15 0x8ad54e520cc91ecbb494989c28cb064c6222b4bb91bf457eae4a4c9979caf9222869f24465664a66f1086b726a2635f263354fc98ca5fa10d3dd7d13455197a8c321c729924acf6569315dd7c937ca3a2bcfd1e34922af5132f94a47ccfe5e3f453dfabb32c8eb0c5dd0c435768ebe646454f950d41446771b1f238470d5dfa948fd658ce971421fc9748cbb868c946cbb84a2317)
(br 85
(k 6 14 0x7723a8a9fd1914c831771319c5b0a0bcc8eadd4332e122fa2286a3221a7f78c5ca7888b2cfd48c98bccfe33bdc2ddee8ba873f)
(br 65
(k 5 8 0x2dca37b89faee266f55c5d9238b8c37b8f16498e7f064b1c91d3c86f3)
(br 75
(k 6 13 0x28c3a546f5394cb1961e35f3fa46b7a7e7ea3246467192a337bdd13192639668982b2cc7b50cfef32beab9ee59a860de31aede6af)
(br 145
(k 7 20 0x32c7eaec4b1fa5d8fd03546aed5ea8c6c7a99c7ac748dab47ece48d96e3f542f90b77cad4568ce3d63a99bc45dba42ecfe4248ca267c8f550aecb1326cb2d4f111abd2331157bcc3f8ce7b07b284ad4e53f474e930cbb7e88ebce1286949435f215ef378b1c79b24799ea0fea7bd4c950d15445769fa73171fa8e95a4be22f7)
(br 195
(k 6 13 0x1132eca346d1d1e6f712f7b9e684a228a8ce898a30bd37bcc8ac4d5e46e7f190af3787f8da66224f9295eef114d446be84aeea1a5619a321470d3794ac9)
(br 175
(k 7 18 0x3cd09176f93dc568fd3e5114d541496362b62e245314943fb198e21b1199911a9848d562645cad95925455e6f11fa2ee26848bb8b91b788e5445ee1fa6a966789ee6f445e7192221fc6f799e21fc3f85b1bcf23194d94a770d1313fc24a54fdee0517b898bde36b1a5299a561465178c344bca3112eca50f328c253f1eaaddbe2e4be26c9)
(k 6 9 0xf3226f954cf70f957a362bdee1470d8bbc415f1378d54789ea435ee5be123ceaac911544cf797a3719))))))))))
(br 127
(br 81
(k 7 14 0x2ac9db2f4116b2d50c64909284b1c5d06454c122ab937a16a193b40c50cf5a09e6afc5d5617d1f0dec999a1c554a4d4d5f60d3b10f438f83f0c1b19bd03bf8b917a954f4833251143464cc4f93bb9c48852e1cf92d8a1c241b4cd56464b9334bd37817886a19f285dfdceaf07e27963418de4e4506325761a88a2f3b317034c42ee958badf4342d332f8122c5a48c94e52ac133444ad4832c4ee97)
(br 101
(k 7 13 0x112ab0ce56d031121f9cd060b560a2a9d91c8b96a5f0c1589dc8949afca50b6465eaa1a3e30c5f9cd8258c50d7c530fd9593dada170f528b52fe2a3592b14d5657c59e570f2c6ab3fabc2be322bc735f99234440e13412c68d14d5687)
(br 151
(k 6 14 0x39c1ce76466a685a66ad8ee1dc3bc648a9873d27ab98797f73a86af17c23861d6ce6298aad6c72a1e7c9dce72b6c9a4d5e3dafc3f8ce56cf6bb)
(br 121
(k 6 12 0x141b19199da62a194349a1d2b57c0c92fd255a8c846d25125a86b4a89eac65f284cb91d3f4c5769717230495559aa8896712a5ad8caf92f3b50e325e84ac265a0b9b1cf58b87abc83)
(br 161
(k 7 19 0x67182bf10c19d7e6089e870be12ab51c5492a43721ca13186735a5a504bf98243b14a48e2d12feadab4569fa9555a5c60a2e7f14c7b08e16c448b18ed4a2255258d241d8c60ec77b1d6c18cee5fa553f4bb0c7397e2192a2acbf2d8e71194bd247f12e9556d86224a496b4139e66af0589dd2e5c889578bef7)
(br 61
(k 7 15 0x254ee12a77528774193a589521823b444b1238509dcde9fa5c7f2e46bcfe8fa664ccc94b51942553438cb91c6f4baec7e94143c531cc3b69c8fc250e2d52657c7ed6d534cc7e909114995095a06a735a8ed2e16e16bf)
(br 171
(k 7 16 0x10b45d2d12e5fd764d53b4b50b5793b54d7e1155fd547199c34c31fa8a9d225cb52530f22ae73e6b65fd098190922b413e539324e799cf4d185fc25153442134d5f9770f176e7ad92d083a0afd5fa98bf99cc418c732ec0b5f955578e215f3355986968fe41835a1c5fa0ea6c1a171f)
(br 191
(br 175
(k 0 0 0x0)
(br 75
(k 6 15 0x504773d5dd0339c99ded8b60c89464559ce5361e8c9eb2b1565a8c345c7ecf4aad2474ce6322fd338787773d6c88855b16323f5ce466ab3b1fa56dd26f)
(k 7 19 0x4641dd83414f5455255e418be20df2529922adcf2b06f14c935f9766192928abf0ceab0b59c8559ea2b0f57843abdcf5b2321cc835f8ae10ebb739a25a86755856498bf1158c99c5710db7b9d5f3b15ef740c19d7e1828755a0616a45692526c6bbd04c88ce2bc3d5e619ef33)))
(k 6 12 0x534e75b17c5316cb92b688a0c4feb63e487d6c49ae6561d35b9eabc56e2229b5b4fe62306327aa7aab057c64e7ada16c315f1f)))))))))
(br 135
(br 121
(br 75
(k 6 12 0x4b4378d1389093f88f6320ca4cc58b2c79707eb2c2ecdf7f3c4ab9eb2f332be286921bc892cece5256fcbb0641b1719135bf94148eaf13)
(k 7 16 0x59c59c6597331496c68aa4c8322a2aaa53b95618c8732c65977a4c5465a92a5b387321e9e22aa6d0533167a0d252d17f306aa1bdfa4cd4a9494da7cf40eeb32d6fe2ce9e55c96c62cf4153ca5ab9350a5bfcf706c58afb04abc546f4be26212a122ab92b4469417e9e2948fda7abe90cf646af))
(br 129
(k 6 13 0x3f925264cebf2943392252a5c4b9cebb31c4cdce1f46f2ed8e5a9ec58c7d53d173a47ea94b544d0b4b9774cd135fb2c60a632f)
(br 132
(k 6 12 0xa7a66a9cd4c75244366a4d69242e832b29a418a52ad964cd5ba4cc4524cb504672bf3154e6aadc4ca0c64304a59a8938ec9416531142a5534bbacce79a8e757e533d)
(br 133
(k 6 11 0x45459eaa30d4fa49d219da2fd48464ca797ecb1bcd17ecc463cbc70857da4a7afe82978b39aa7253e63252631f)
(br 126
(br 104
(k 5 9 0x4d4b126311474cd21a0ce99254cb9aa3a556221fcb330e5eaf)
(br 146
(k 5 9 0x5994a63a63354555b0acd6d33a4ac64d67aa0cbca79c2c1a831d)
(k 7 20 0xaf2832b5ed492935b10e3b9775fa9eb7ccc9e941a98c369e922929799933ad85fe4c9aaec93899ec2832b48d135655bbfaa6670b39c89ed6d2b52513a7889cc53da093d2631361d5cadaa654d8631713a087d30ce799cbc448998f616e26aba5633b0c57c9e7d0fa5f14d959cc99d6d2e282af3b8c33f8c3418c349923475295f93163956cb)))
(k 6 12 0x23f1d157569418ba6658caf9a9338ec944755e2671d5f98ee90b5a69519c9527489ec8d2b0ff1557a4a2bd8e5357ecb25699a6a9ca33110e6b1a262c7152b7130ff2315aa557a672f))))))
(br 151
(br 121
(k 5 15 0x3c42567a98850d06326891592bf447324b5016e474153d252d4cb578d6499923dc4d1715ef7)
(br 93
(k 6 13 0x21af926aa48d17cc6cb9494284af91857bf57e8c8b73d87f5a9d264c4c37a8d1707f1bdce39c7f5b87ca457f03)
(br 81
(k 6 12 0x1eac90be1f4a12ccb93790d46448bc47f2d6beb72b4819e2c711d8c8d153e36af1e240cfd2b54a0bc772cd2253d5e49572e70af86a62929924958f0b)
(br 129
(k 5 10 0x39cbf282739cccb0be5fdceb39ec2e49e1f9e2245132e48e992c713a7f1ea489cd7e339ee93)
(br 100
(k 4 4 0x31c59be45fb9c61a22f7)
(br 123
(k 6 11 0x1dc8e8b53facc3f1bcad1ce7ca468896a1dc52a4a5ab0632af0f65242f1cf7f4961a4947b3c62253e364462e5cadc868b6cb)
(br 139
(k 4 6 0x2fcf118e93216b339d11)
(br 115
(k 4 6 0x61bf42bdfb231631327291be4b3)
(br 89
(k 4 6 0x15b2fc1fb495f8675b9731b)
(br 73
(k 5 8 0x7cc4c2b2c71b57c50a2646d5e524e6bf226a093278a4a8e986c7)
(k 7 19 0xe93951b579dc2fd223f62a92a422be221cabf17ebd5a472cb61a395427f2267299c7e9cc3d4af9198653d9648d8e1327f5fc2c89ad44e8f65287ac54a557bc45bbe485898c2d7e788af5aabe8cd8c9e8af7a8e642e62748f978857adcc57ea422be1a889138c8afaf8a13d8af48d963f4e961857e6d331ed5f63ce463a3653cb54cd114955e89ab453e1b1d)))))))))))
(br 121
(br 143
(k 5 14 0x15e4b5571312b3350c834ad3b474f1132455e268c4457c64c91927891d8c9a2f7)
(br 140
(k 6 14 0x1eb413f475324bd48cb33dcd50a4ccc48c97b3cec12e5b4b493c3a67432ac6aa82a6d7e1248c255426f046d052a789125b9f52532dfa394bd3c62248e26af)
(br 87
(k 7 19 0xf11eb230fa5991265a86558bd78a569696b15484b93a4508976588d5c9aa16e8657c7ad0d7b55865d3d3b5ee5a55d5f156399974f27e5d912a0d0e47091ea27b418495759d6f8a8b59c8bdc8e4253de22ecab16eb531cf17c8f50aba096a594b47ca12a19a941748a14b4e925cf194c4c4f52d84a46f712e91957110fdaf9d2336228ea12a188ad0d5725)
(br 123
(k 5 13 0x27a5253d2573b4ce82a18b2cae5a92a47090a17ec6cf10ff11)
(br 75
(k 5 7 0x524c72822f90944cde0df2b63d7d4308384a260bf411fd8e2de2f3f)
(br 67
(k 5 12 0xa3141bf85f1fccb2825da2251a6689aac8314984996899061fa8437bc69eb7)
(k 7 17 0x889fa848a350d7d1320c37aec4c94a64c8c78a4a15723282b52ccf14b62a65972284a494f2855f19731919fca32cc1eb4f3f94a4194633972ab1dc95a7e1074fa4a764ea86275972d496120e62ad065c8ee4e99741041a369f2d2c62e2be508a7c8c867f1067729eab59c670a79ff06c58eebdaed1b8987f0feab286f15be22b7)))))))
(br 123
(br 159
(k 5 8 0x1aab1a5648e861fe4b091464ed6e8fa870324650523345258c956fd)
(br 145
(k 4 10 0x3f50917f50d1b8ca7a5c9f284a92af)
(br 87
(k 6 16 0x95b054d2cc245865e8a3599564ba862ddaa658f94ac51acd25969830d3942677f8eabe54d43949c319061b9e1a3947d12ac38c9722ae4a39cad68c44536824963273a22afa8709)
(br 143
(k 6 11 0x10321288b244450ead2a71d1393c6be425ce4450341adc848b55b9e2cb0cbaf88ed3421c44e7a9b066167695aac73a12648eec3153445ceb3911af956b3)
(k 7 14 0x57ccb2ccfd3e4af8f1ad983a1a66959669721a789fa8eadc4456ee7073b048695f9c9fa973e54659d5b3e4b94ed63424475ce56e2f4f5b8b512eb769c9361851d3cb91dce78d8ce6f29a88a4a86a2e44517ad897a18ab8186f8d91d3e51b66d2921b11788535927a94653e523e67672c34a6c0c28e1b17192a7a4b1114d4459292c26be7f)))))
(br 139
(br 122
(k 7 14 0x29b092be8da4aa6cb484cfc3168258ad4505768987f6ac8c5d9ab191ab0b216cb3c45b94d72996254cb64a3646d7648c951d28332c659e2971876aaee1a1928d8aa3a50c5b94165aee9fa5c32e8258a43318190346cad996978592589afc4fd6e28d4d9686f8c99242e4a53eaea191525d7e22a4bafd964b636c7)
(k 6 14 0x53c7f24b4346c48986b709548a3a89afc9293d4d5d22f32578a3a23b410c15b9316587e3396a8994b19729c30305bd3cbf4fd2b25b1378a4a72c2c4f54d729ce4663b09))
(br 129
(br 95
(br 92
(k 4 6 0x12521274b04f116e49cfcf5)
(k 7 17 0x3ed4c65d04bd60d1b5fca2941aaa1a9ea52445cb575bc8dd3cafccc888fd396669e8e54a4d55a682a794f50616394fd3251139df2912a68589942d2e394c97cbd44ba22609f23d4e93548930682858d573a33091f22dc832ece78489916ef97a8eab50faa7a129294d7a9f31d056a444cadc89aa4b521289419134ec634b8e7358565d87eadd135592621377a1a9e2fe9350d4f2de373f))
(k 7 20 0x25e332949513226f90a1af9721dcf94756363c5ddfc6f65c474e5ce57de26490d44d2e7f11b5b8e72336342d1b24c7fbf9091791d4257742d2ea98bbadd530be862ac8e232245066f4f4b950ece89b2f3f10e1ed313e4deafaaf4f1e2cb0f50be43b9e9e494e7af8b19bca79fde24a632c70f9af95f494cb2f6a9a0c92a12ab2e48e9f2f12a7195bb0f1f))
(br 122
(br 153
(k 3 4 0x10918f57c4d23)
(br 99
(k 5 16 0x504f916f4ba12658a6bf97eab9923264b0b4643e5069aa171f4ec84d7c4d6aa42e5a57e9f1b)
(br 87
(k 7 15 0x212d5213292d4569fa2dd769fd052b253393a49492384a571b2a689c7c5fccb899238dcd52515a25a5aa5d77135a7c8d5b28d96425aa2366b2feb324d7e2fe4b0b19648d6a42e4a55a331d0bf89a164963658891aed6e5a946f9)
(br 75
(k 5 7 0x53cc527329246cb3e44d5fabf05fa784e9fd2d659aa16f4f0995bd042dd23092d57f0b)
(br 81
(k 3 4 0x1293e496c2cf1)
(br 73
(k 4 7 0x21c23a9e7ca7f1b44d43)
(k 7 21 0xb53f8b544a3278d246347c1fe16b90e75b217251232fcff130be3f854a64735f8f6833244707f508a90f98db94ad2467320d7e46e32788ad64a1c2441cd0e952d492a64a156d7eb33349184e67f2316aa7ca6264252d4663e125899231fe36b1a6443a5442532911dc89a857ebb0a093a7f1234cc6c3fc4d6e4a85fa750e52b2ca1884aed6e5c89ca4abb4d45d99c4f32c5b89ac6ab)))))))
(br 126
(br 85
(k 5 9 0x19d764ccbb246cb19d5e9f92e12c43aec57ccd3f2fd6f13)
(br 137
(k 7 16 0x197230f1a793d15a4b57684d3d3991843858ce2163f63d1b9fadc3ea7a51433cd5414fd0b2ae2956e1f9866595f19cb61dcc7234b9d215a9c977235092654c9732d5f2f4358679cc8d1b445e2af1ca1875f2c4936585092b54899568c372a5cf632d3f3394f10f414f54954d2bab9355fc43932928a7575d935998a0d7d3f53e361ec832b52b2ab1b4cd6ebf1aaa0887504358faaf31e2319)
(br 141
(k 7 16 0x31c37a3221de35f02852abb17ca7ab4f14755e98c8d2561c43861dfec6bdaae9f8a093294a33496bc8cdfc60b2c9ac96be8e91927aa1a3295186cb91963494c7474b34fc3f85afc95a862de6fa4a3a12aaf09549cac57aec95c75862c457abebb4761257c95a7e57d77414ec9fc750b92b9c2f9ca8e8bf4951d5dd3d55d119592d4ad254f69e918a4a7b4f4752b4ed96b7)
(k 7 20 0x1fcaf15356e8610d57d0efe456ae5baec86a7a8ca76830af8690d8aab51d233392333f2725fa528ea9a9a89cc35e229f459199655692bea5a2dc95afd3f55cc73145fcb5236194917f7f17ecba08c52861256d6315bb195a6395395b3ebf16eaa8bfb194673d3c527273f18739988cdbc498c8da30b0872f55e15b6320d1d5fc955f))))
(br 116
(k 5 10 0x26b2b14a5ec748a94f30c9aafe169da46638bd89a3f0d)
(br 140
(k 1 1 0x123)
(br 132
(k 6 14 0x8dafc5a91572acab19929a8d598a5644e7b411ca86a87234745ba563261691cb44357646e4a46e3a526c689a22e7)
(br 133
(k 7 16 0x86c8caea1aa08fa2fe624aef32d3244358645461a6a96c34569972b57a3e21aa4a625ea529fd3486c44a7c6d7e1f49963bc44b45bbc4deab99621af141843bc64688b445792b5f993251495aa46b0b946897a1bd0e948d14c98e47e3645622e7)
(br 159
(k 4 7 0x16128295a86a9c7d230b76a8b2d064a57e3713)
(br 114
(k 5 11 0x57986bf294a12d4ab25d1d48c2635791a6692a3713)
(br 137
(k 6 11 0xada47114c51b18a1ac5324d5e504c126b1127ad59587f2ac56a4aaf9c8d515aaf21aa1494b50c1abafd766488894c56c9492adc86aed8e15e5d9935f5bd392be86d3e36f9)
(k 7 19 0x1774322a1774121ac93c4e731b255fd3960c9ca9b2b25aa0d0c4962b3b21b1d7cc7ccb14647e1a12578d7d294747ca76e72849ec8d435782561ac34a51d0bb454c97ca3b251c57e2bef95b8bf658ad638a497664d7ca6cec6355b2523f43a085daff234753d5569e5cc6c2568a9897712a4895e8e89178be63e658951f34f50446b45554c4cb8d97311))))))))))))))))))
(br 137
(br 101
(br 145
(br 33
(k 6 12 0xc9b7d0b25e2cf9353abcb7216bf43c53d2ec597ecf09e98d3c509b096188a5ea75ff16d3d7cbfb262dcaf2fd17ab8bfbb99e97b17ab)
(k 7 20 0x53c9715e6392e6194f5b9fd5f0f1579ac1fe9ecf42c2b43b95f4bd4ef544497c2435c14648a7b25e2fd0917a9fc2a8fd56bb45fcb2d3d932b85e29a2e0d8beafb56f329ee52c2bfb1697c2d5e3ccb311aa9a72872ac86a9ce90337aa229c9e674a5d9e29c78966ad0a7a9ce43f54ec96f82bbcd0b45ce929cdf638574be1e5b))
(br 135
(k 6 16 0x1d3294f5491fb35292819ca84cbcf307f579fa619e247d6e5585f4b8fd3c4ee1fede2f697498936fd7c5ef561ed292ae3e2fede25d27570aeb4a665b9674f0fd9999f2b)
(br 121
(k 5 11 0x33d1f1dc8729d1724cbd95f678fea1a5cb70b6c712eab)
(br 116
(k 6 10 0xe550b3d1524457a7319167411672b1e228b05728939596e81d7c17d6e42c52a4464e0ae50af2b5790b3f8b70f69cc1494c649367848aa58e97)
(br 120
(k 6 12 0x9d1ea20ac94eafc910866708296c6b21f1a4bd5f506c255abc20b5f5795f5b85b6f96f85accc70ad858bf94a7a99886d565e42cdf4cd254f51f64a0a42e571515f9798e968a9afe1646e5331)
(br 111
(k 5 9 0x5b2bf2b17e2d4bf7a966ad4e5053245995f8693a4998e2757efd)
(br 118
(k 6 14 0x15f2bc3d59f2d4bc88c650d42c8199e30652aba5e57a2a4342aeef3d2e515828af3f6322fe5a85b945044e9ea973547eabd7e25d562d63615ef58cab454d7e1fe372b)
(br 122
(k 7 16 0xc9af8b7d7d668590b10b96a828cda52e5bd5612f298aabc94cbd035dc868c941494a0b5f578afc14fe1fd56498234762360a8cabc1dad486a52ad2aaa720a8925b0b4bb3c678cf4152eb71159787f2bd562960ac72aa6492907685a5c3e9fd0567955504aac2e2abf)
(k 6 15 0x64831a1d7e568ad4f632cf20ac114e64cc43853146505505175951542d7e14ec91cb0528699c45172c4869cb0b679174156e17ee56388d21a972aca12fd5efd)))))))))
(br 75
(br 121
(k 6 14 0x7f2332f3c41f592749825d8c91bd59306523a53a78956af17659a52b72ae78ad65b9570f09db38e94a543538d6cf0fa8286f33d3f7aa1ec7)
(br 91
(br 87
(k 5 8 0x69bd4358959ad12388653eb450f1e23c5292749494a4bdda7cbd4d6ad)
(br 95
(k 5 13 0x56bc5530c69d1e30f4ac813acd59534be1e75a567f08caa840d550687a563db3c568f7330970b)
(br 135
(k 4 10 0x7cb14ed3c4e940c3facccf4cd2f)
(br 103
(k 4 5 0x34c3eb4456ba408da22ec3fa7a0d03)
(k 7 14 0x14b390d1a785690f4f3add256e725fd392eceb978ad739bc56afe10eceaa9a633a565dcfc5d9fcb38f93f69eaf8a1408fe9f94f6394f2ec9795c7f4fc3455af11eac73587f2072f15b3f3185da9ed14cd4329ec55597c39c7a88590d5a559bcabd552ba79d634ceb39e5e086914acfe17c579facc12d78b447cb141dacc4a5a22ed8e5fa79a6818e90fef122ec754e7e83)))))
(br 99
(k 6 14 0x3f4574f0ec470fd3f40c3f4d72f43c5ea0a1f9a60ee3f284a94ad864152250d0e3f4bee925e8b82fd0c35cbd5a45d41177052a5d2f512f45c8714e857e8e12ed3221c3f5682b609a6bf19e83)
(br 85
(k 5 10 0x21ec518277254850c587ab487accf50cea1a9c3394ecf)
(br 96
(k 7 14 0xf93b50327a1a2652fe0a859c2848e51ca62cf5357c9573a5db29040b45358289cb45f3450b374bf482986819031da489c23b25f0b5f8f9515051f2a12d52168874cbd056acd35987cafd8b0d186598a5678933b433a1d7e9d)
(br 95
(br 64
(k 4 7 0x435611228521f0910a514e5869f26898b11)
(br 126
(k 7 15 0xed8715a85cb4af212f5222e50ce7c92f1ec6499c5d4ae7e08664b845d4ad0d4c65a112ad2646712ab157a1ef110a434c6568fe3b8962650e16c78c344b3e8ce05663918674483f19c33b0d064bcaf45d66235ea9d)
(k 7 14 0x13af51e2f918a21af510daabc5531e2eb1eb031e2f956886bd4f93ac9d424c3648ed3c5153852d13b0987886be5033ad76195cb2f13a7295523305769c24c4a7c357985a1215b237c8ed0ada2c3579465e311)))
(br 103
(k 6 8 0x21a4e9a6ad0b17eb441fa1e509435dba456899192fd7a8f5415d2a710d4bcf956a2215c414f70d74868cb5fa6b)
(br 135
(k 5 10 0xcd1417e8fd3a4ce3e4eb97acc831d254dfa0bed11d353324b397aec49dac19dfac31067b)
(br 115
(k 5 15 0xc50ad3ae5eb3166c322a4bcad50c2f86a1682a12768912b52f425d2af0fc2b58a7b20c7f)
(br 87
(k 7 16 0x1e2fd192265665a92a5d93a69bd47a8f92644892af1464bd7eb444cc147abb44d5322eda28cc449c85ebc5fa0b364bc49d34cbb7aa222d52f8690d192f5a1ab44ada215cb3254493452b285860bafd20b2925a82c357650d2f056ad4ad7ae90e215a7119238a9ced4987d61a166987aa9c64ab47531856a4c7629c63238fc3255a2d8ae469a65d8649ddfa34dd28892f324fd2d4bb4145dba54e7b)
(k 5 12 0x2aefd0fe2c45d9fd23abdbd8b15c5f19c88cfc3167f43192729e32f)))))))))))
(br 87
(br 85
(k 7 13 0x1325ba94711bc5b9aaf948ccd16ecf1e27a86b246565d8ce1bcfd4aa1e3e4f51fa78c3cbb3bb442da36454f93052691955ad94346c3b94c3319d7622aed39cf59988dbe4ed8fafc2ee12245ea72849b05ce78ae45d8575ca2a9fb26338263f926f3)
(br 121
(br 135
(k 4 7 0x4a52f33d152463d86aaeccf1272f59ad6b9)
(k 7 14 0x3e53f176749722743bc1443c642dad44a4b63b90ea0b2466bc56612a2d526338ee4c90ec5acc8e2e4a63d5834ad6f5ad4f87047499111266abd5665095a5b8bb284ee102c90ded5504378f6bb2f54e20a7719ea72dc933253a355e21055aa4c912845a837c960a509e2a72dc609dd735f14235428572bb3b8a63fb1631ade6784333c514875f07d4f50c469eabb5396f2e4a733dab19e6362cf15998f23))
(br 115
(k 7 11 0x22292ab4e519a769498a915555393242f55a2f592b3868b387bc45fc24688bf50ca1122e93450f608df50ca18cf39182e50f72b43d66344e98ac146086b56a1e3958b15a88c348da857e0ce3dc9468cbcd31a292c44c15996ef9)
(br 135
(k 6 11 0x2a6ed0f93bbc4c3141828d54a4c72b4f13ba2ae920a78ae4a9a524a47b869ca5c9057486797acc27b57149abd4d3326b6b438298ff5b5acc74d4ada4cbb4ce5ebf)
(br 116
(br 105
(k 6 14 0x912ece50b343a2a8699f0512272cbc72c2c22aa75d8c685bb437bc4265eaad04697dea889e28497282867245667b132829dd2b)
(k 7 18 0x5a9e33f4a485a6b15142cf1dc2d9663ba566097b53c19d862459e2f96e5e983392a637a86bf96ebb0ce53a9e3bb948acae0a1bd41445170df298c85c96ced3d56a54c21e0b434cd7b5fd2f20aed2393f19c56dede3870c34fd153560a23632789354165627e99c14f572886bc55a3b44a8893794e2cdaa5c94150c15775f))
(br 92
(k 6 16 0x12317e88a1667aecb52aa3bab43d8ed2c52917ed55d9298da4a23491b56729596a246d526aa0a355a1ec509ad6ef5081599399196e678bb76c1456982e50829ae7e1daad8a8df336bfab6462f566f1)
(br 104
(k 6 17 0x4ca463aa4a9abd4b12f50d1e2f9445193042f46778bf4669053f4c176886a64fd7a8936f8d35eaec1bde24141bccef13d5fa909a68895f6096e6fcac7c92321ccd216a50deb77889d5a9a6ad)
(br 95
(br 149
(k 5 9 0x27e8a8d585a22f126ae530457dfa1455a5ad579e95f86be46f9e317)
(br 120
(k 6 11 0x10d2245387b21e2a21d663b84c9ed125053d7c89fc2efe3e57f56d172cd26ad049a3eb345532589f24352224d1218d3ac9)
(br 124
(k 6 11 0xd547ca1086a45aa1ab6f468d54ea42a0b246aa821aac98f9765fe52506364f61a63926ad1aa9792340a5263850b560ae5)
(k 7 17 0xbe8a8759187b59bd5192546aa855123224440acdea8686abd6468a897bd46ac8d0b45d214697a4eb24132f5192b3455aa50894bd636354fd868df3551582902bb21b1121a3543b8ceb310e7b2341d5aa50c8d1531dea88ab4aaa24c113d14586c446094319183497eb9425532435422c552354fd729124e8d50a191bd4c13f55aed))))
(br 122
(br 91
(k 5 8 0xd30c63b99e7ca4469cac2fa36bb077354f9378bb4696a3546b1db29274919dda6ad)
(br 99
(k 4 5 0x1aaa125b1b06b6a8f93b90ed3)
(br 105
(k 6 14 0xc6abb544caec13267255aa4eacc94a6b1b236b533d2f07d6aa7299899929127696a7293a67a5e7b1224c899538c948ceead)
(br 145
(k 5 8 0x37cad0ea29d5a46942cd1dc5994e2ccbda9caae4cf6c915a50853a35aabb)
(k 7 18 0x2ec8b9773f455293e48cb3c2cc6fb3c873e5422eca7176cf828356aa5da9c7714e8924c3f4b61ee1ab306f50aa2a0ab5922b494b7d6a5fc325332f1055db7c8e2cccd78e1c2ccb61e299568379263d96a3e61a46e3ea709353a243b0513da84b784c96d4e8fab67c9220f86f8b86743acc5387b7c9dc499aa355667c91d92198fd46525274f94159e192d514219c6d775f)))))
(k 5 10 0x16a56a563560a9c89d69be543222544b5569be2f522f1192e5))))))))))
(br 115
(br 89
(k 6 16 0x48c69a470d122ada7a959ca5061e1d6df9c89143cb73952b64caba790fb7887a72dfa98a9b7d6f39687051be5721a13a435f8a0d0e3e498d143468cbe1ef91be87c24829d70b)
(br 85
(k 6 11 0xd33ad0324c7595316b5cc7c933b8c12fc3c126b9294ee2e48e2e50640cbe7f31c4ce1e4288e5b881a0cfe106f98fb143f88ab5481b05ca7c90d40d5a16e56bf)
(br 91
(k 6 13 0xbf2bf2b4e44897c4ca566b43c1d53a41522298b237c274ee4150d48ae47f508eb34d5a628a518aad2f9521fcdf4257e7b0ae1bef143cc11730921ef929f05172c7218d12e45769a0683)
(k 7 17 0xc120c7726418e772c4d55ca4c3c5be1d29363906918fea13acf918630cf941a068fa1675b1441b44ad17c6f8d509d17a3e299bead1d681b94c6122ad3548530557089aab1d1520adf49848b7e16086eb4cd5b42cd52e509192df24cf624c305264e9d654b94fe1f23d9fcad4cd0b95875b7c1e2df859ca6091150df281ab4889f28a8c79287d3ad82b110341622415bea941afcd3))))
(br 99
(br 95
(k 7 13 0xe11273f0b65d90d98898a35c32d08321a748ac6cc127e97a5288a0a87bc43e9458ba4a4154e24e5e2da36e524aa78ad1334534eae0dec9396d61fb412a2f139686234bb2b4e534e362ee5e3f52f87be4a8925414c543df25cc0c3890a6a95a1bf298a8bfab5f2f5)
(br 85
(k 6 12 0x14c1be9e53bcc37ab50f21e8311a7cb943967efd21f031071f22e0a6a5272b4967a095af9a7a2a495158f853ab48badd9ef5)
(br 135
(k 5 10 0x37c870e93cd06b74cc630a16f9e68196220ae93ba4d2f1067497cc3)
(br 73
(k 5 10 0x4b5194a4cf3e4c91e63ccbb3e42e59e3be6e0a37cf3304b18c93f788f364a0683)
(k 7 16 0x539e71930d030f59fbc4789dcf93242edea1eb3f455573e4f33044fd2b585423a532b782a0645c53c147aadc53bcd038c8f5225154c5033e5e23f592831065c8e93cd6e3f4be2f49d3350d4fc5b384f13f4c9538f3282fd42d5a7c87f232a7aec799fa3fa9d2f62c8c749ea3c4f53e47cb94991e24a5ea72932ad19f2b3247c9dc835386f17d0ed3)))))
(br 83
(br 121
(br 85
(k 5 15 0x968b87e5ca6a41d7c2314d6750c20dd6a19928295f5dc7d2b1235bd3c93)
(k 7 18 0x3148d9ec46cf643236b313c6aa3625aec2587e7f18c415d6930c52ec75c5ebe0f5a091b5160b5f8f8b32ee9e3ad9e979bc2186f90ebe67ade18b2196ed1b275f5ed6f33c5375957a1acea7815dbe11b2e4271e2f9ab4f59d7b1fd5f4bd572136f5dc8c78821d5d436f88cbad9e379410cfa8a0a72a2e07d054e9f2eb3251fafadea78c53acfe83))
(br 114
(k 6 16 0xd51535694b031ec993a4eb2cc46d7ef52625ae6a46e5e86bf5170fd5d9a62fe06c91fa6a88dbf4e988a53190a14448cb557e274d52cdd2354e95cc1446d7e47d438295af9)
(br 100
(k 6 15 0xf92b430cdebf33c93097b3cf97aa223f456be57f0308d245511e46730ca53352f7ca2e236997aaec4a4cf7a9f2d312216c8327e4eafdfadf)
(br 149
(k 6 13 0x82d5c3e5a68d91b2ee9ea991b75a22157413fadc5dea62d78b28278c6c2dbaebe57cb755c3fa78ab8bafcaf875b1f051a2f920af53f4bf5bcfc445d67c95a495eacf0f1889ea9a99edf)
(br 156
(k 7 15 0xbb156d316560e0a90aa68c9050fd535064688cfc7aa1b2f11b2de0a465232332f7a9057cb3ca8a7e9794f4fde317141948d3889253d50d7cc7c8c9531ab054be7e4153a78a224161a8db7c5080fcfde2be98a315aaa28c58299e8ca1a558f1b7976fd)
(br 93
(k 7 15 0x106bd27ed52e46f9432fe12ed1d259961afaae5593f5fade5cbac9186acfdbe4255641523aba6acd89acfd1553e363553592bd48891b3ad0d3863ea7888bad7f03125a08f582a4688a1aa198d11b1b28482d0d7e55ca0c6d6763d3350d118fbe492aae48e871717e749f32f17e5bd5653e36fd)
(br 86
(k 7 17 0xbd171698d35adaa5f961635356f9414a6ae8b8b72fe5e27f2f17f358da4af52e269c445142add6789c2868f755314e9888cf948eb3a66a0b6bf236d3979118bc0c2fdda40e5e2fe6a869c28ba461e49d6fbf42ae36888bf9199ef9)
(br 65
(k 7 17 0xf1141428fd9f9e2df5ac55e0a848bf7aa622fcb3315fa4fdd24659e2fc3c6222760a949426697791b7ccf1e257c98e9bd90c5aced414fd17ef16f96c2fdda7e98a7a9d303086a0abf47e225998a17e62c15be33dd228a9aa7edf7abac3b62211dd2d3)
(k 6 14 0x16e30cab5fa32444d55c8d562c1531223034246a8a0d9469cbd6e19b652fdbe1d6d58f882b7d9ef519e40c6737d7e5998afd1aa6688d444d55c92a7ebb4a7a4653da644a1a789864a5aae9)))))))))
(br 91
(br 93
(k 7 15 0x1f25298a573cce914f195ea16a0a15a836888362a4452a1c34da2990a2a6441a448d28aa1629621d283284b12d5a254a04918831be7ac152f1ea8299e97c8c1f5070f1ead35090f4387f20c53d062fc8c74c3d330d07f20e5a339a684856a4420cfe8d1dca1688378fef94350540ca1bd4fd43ceb62aac828379fda22ad8b1b077489be629fa7490a5896a82a1ed5)
(br 121
(k 6 10 0x3566be3e5895f1e28318b233f90c9183e2b1063fabe5fed6a799f0f12335a1e78972eb0fe75aac689661fd571b)
(br 135
(k 7 16 0x91d5c769f3534ac3e5076b17eeb40c5febe5dd234a672a483dce69e3ad561f243a9d6cbf84310d5ee7a98afd23aba561f2a89dcbfad8ad90caba7e0c4a42fd82ed20a60ba6823b67aada729890d4c5397cc7c2e5533b95318af98f810cfe833a44f0acc32ae9e572d62fc7b2ceb6699872f25e9cb3c3d92f15d4f4c4f91faab3b98733)
(br 149
(k 5 9 0x11b3ac4b4de7f11b3f99e858eb99afc82aacadb4c749da83)
(br 156
(k 7 16 0x166df1ab6f9dc919ac3b966670dead1fa3c4f53faf67c90513250bc5533e67e37c77338f960a0c3baac3d8771eccf9195659bacad87a8f54187f832ac2fa78b32e4f967a5ed30d337ccc55b0667c6c678cf418ef030d394929a09c255a3681a6292a22495f31f)
(br 86
(k 6 11 0xbf17e3d89959956eb1bc4890d3b4ada166789194bd4f621556d30cf438638fafe3b9a617cf7031423d41526f2186e8d8ce6b43b7c7aa1666894bd5a6bd9567c91f34e0683)
(k 7 21 0x28284bd46abc5425e9026693a589eced0777a98676a06b9142e90fec50f6a52641ec777a87f5c98c678df1ec3ebad7e2fe464248769acc2657e119a659aac7695274932284c10ca990bea9152508fd6297e0ed327f219933f4e91b810dbef517eed3f4f13395633c3d4febf284c53a60616ae93d5a683)))))))
(br 111
(br 103
(k 7 14 0x6b14c509e60f75f828f58c850bd646879fab32b414323253197aa162860a7e833a0a2fbd4f33f51712d7a95d664ea0c20d5a20d723a6368706759906a790e468b35e98256833a0af53b4ad5a8f546e3264a1e93)
(br 121
(k 7 17 0x2366b10533aaebf89e2f9e287a3e2ba9e1bc1f0f25746c5caeca7c7d0f3b9232d4a1c14c5c3c2bbc4feb307f34a3e0f8bd2b8f6830b95485a9ad5a6494a87846ab4ee870be0df672be7753c9493a2baee3da0cf117d662ce1e93)
(br 89
(br 43
(k 4 10 0x20c6f4bc40c8dea74a84673ac94a46f1)
(br 151
(k 4 6 0x272f52eca9c3c4721f09)
(k 7 17 0x15327486b0cb086e4367a43cee8c8775fbac2ee8382a5a5c9aa9ca469595a2730587bc454cce4145c4d596ca55107750ae44cc357657d2225a2ce6f8288378a338713b239c8d5274f10ed5a3c4d5252a8aee2e5153595bd4454b624c4aaa67f1dc7aaec792965a22e61f56434e837a4d173552b9fbf43787d4346abf57645cfd4886f9593d87881435d309153378f55fa9e2fcad1eabb4aebf1b)))
(br 97
(k 6 14 0x10d2324993943a56a11aa7893a8d8fe4c5628a96a419da95afc43886a1de284a2a5296274ae4152872eca5455fa8d9c2c5)
(br 73
(k 6 12 0xf517d0b4c4c14245a98a810ee7ea1e64c3462b551b087aa9614355b13b0f788b582883848d52b443a75fa2b5157aafc6b)
(br 93
(k 7 14 0xa11eb532443746c549428794c5f2941f9dc571d2294a182852bb6121bc19e46a52fd05265ea0de3b9023d4ae64a861a830497a88dbd552225723ba123d476ae51b354c952a1c4186b09521afca0ad45494a5088d86932837aa1ead1424b61a56a2afd)
(k 6 14 0x1d67e931788470f3249faa4bd142b92d44355a3b61e849fa3f98c2aea9218f6bd8f14c44ebf5254ac60dac9fd3d5b3ae1604ed55db0b43c78c15092e2f58f84ed551743cfe830ff1b)))))))
(br 95
(br 139
(k 6 13 0xb6fd3d4a0a621fa6546482a4541a1abe3f58b50459bd6ae97aecf10f5a1aae2e66276a824953f78c0c7690ed3)
(br 151
(k 6 9 0x330992999c7707d7c90b1fcee2391b7a9d6b3122238478783d6aae53e456c570f3f8a08dc913e576931ead3)
(br 141
(k 7 16 0x3d4fd4f4470ad3ae3e678a91053e63e1f486673d9865be0633da68704eace3e7733620ab3494eb40dcac19f27f4ac1c2c9338eb3b8333f8f93ad9e68aac988b2b3d3d4a456cc5ca7a856e6df257d82bfb062b4ee1357eb9472bd4f1505833e43b9e24f5ca11df26099f2b3fa4c889fa5050570a5210eb7bf4d34342650e55ab5f24a456be5150fdeabb)
(br 161
(br 103
(k 4 9 0xfd1fa3b60658c448cd4cf522256ca5231caf9)
(k 7 15 0x1772aa7c9ea949831f10543ccc20a531fa568f96a89cee178ab1ea7ca4c8e2acce1dac12a691bd5092fe2fec19192582992f9156548cefd43aec5590699afe498ab5d89e111438f949ddc5615a3197655a1ccf0310e7582d856930b6b310e7b19ceb12c3b94d235d8eb09cf5419fc5995649923414f62accee5246829fa449ca5096221b112a67aab4b1758a9bae063f))
(br 171
(k 7 17 0x182848fd8aab675aa33d1ab4553c8f88fa1c1f27f43b543f87b2e2acf9568ab6487f498ed414f51dad53f57b5d8d599d04555052ccf156c78be68a5555da0887a7c447cad2426625a4e5556be1f8e58a8afc0d0903bafbe5824c623290afb94305f27aaec43b4ceba287cb56922ac55aee83232923e4bcd05055da56495494ae1e18298d0545818b310dd753)
(br 181
(k 6 13 0x7e99d5b53c3c50e3b878d54f91fb2b43c21d6cce0b6873d9fcf52a62f9416099e7a96233cab1354191fa0d4c55cccc333c0c5568a1edaa21e4ad32ba9a8f9af8f6a9922a0856a1d4199a1e3967aeb)
(k 7 15 0xbb10e75887bbc449ea9e9faf725266fd2be729417a941788b92fe769a3454ac4acfe12287bfcfc5daee8fa0685d06224d41dabbc1d7c1f47c5f66b5b42d7b928e52bebb40d0f7e8fd2b657efe8742c779999c3e576728aaa1c3af0f5f3275b2b7331774f2be9388833e0ceb135d3b4669e9e56e661f9290f64dfa7b049bb4fd5d9e23c5d753)))))))
(br 85
(k 5 8 0x20cf91433388e689faf50c141a422d8d37aae47e9eab3)
(br 73
(k 6 14 0x1ea7f1ea88bcd1b3f42d5723cce9419761fd422f846bcda21e6b97a82e6caf33a4fd0bb74d4d43598d17cc14468e9a98a9ba4a1bce5220c7b88a2e57cb397c642cdeac91e659d663ccbf0f)
(k 7 14 0x20a6b2d4b93d5430bf2343c48d7215a6ba18f6afa3674a1e648e969a1c285d27e8f515b295651140cc9414f91a317a1a0c74a867991f0955c9257499c8f93caf8ce5f0df4f19a7a9c2848f54c91c5d9a6573d8af8c92d68615de637a36bb13c79c3ca11f2d34387e9e674a86858f68bc1416de6b50ce97c8c79c3cfeb3))))))))))))
(br 101
(br 135
(br 145
(k 6 12 0x53452a52fd3452d0fd52a0a8e8d57893345cb537d733d29a4c4e17ea0a689632c667d9cb3abd8b545e21fd09749636f89e9a2f139468c25053a6b70d2070b)
(br 129
(k 6 13 0x4c4970b1a5cfe60878a5e6625d9f0d42c67c94a8c649f2668592e45dd34f0cfb5892dad3e61ace4c57e6383c5069f2fcc3a785b9ecc73a6671f)
(br 127
(k 5 16 0xad95b28284d357f55d2f9ea163f6928eba4e125660a2a56dbf0d0935f95b4f95f1915e8cbccc3)
(br 97
(k 5 16 0x53ce10399fc24e1b51789aa8bcac17e97789bec396e12d3ea798257a13331fb0b21ae55bd1f)
(br 121
(k 7 16 0xd539458d5e1fedec5909678b72be673d15d45e6655563b78a8cced6266c72dcb32be9ec599f19055e14534af4f49aee8a8c70b7334f8c7579662bcfec587324c7b678e95bc942dd558ccec67839a0c449fc454e6bbabcc11e25585b41a7c5bb3ed63d8611f44555e67ade730d5579ee671f)
(br 120
(k 7 16 0x530775c8cf498915b8935590d7099a4352e9d15ab5933928ad8c89321aad4d44fa544f96e9d33c5fb552220d5b1069f5bc678ce9320ac72dd720ab3cb1c67232972dd9a4ae9e172e9474e185d8c4ae4a1c29d868df5a9258292e6ad44246bebb8739592e9d86fa4cb3b3d6f53ec62c72bc3987858b5a8accb18b36783652cfe2b8b385a3eaf)
(k 7 16 0x2133d5053916595a528a963496b667a2e68bf49e894ba5fb3b16374dbc253314add30b22e9493186a4a4a50d24a4adaa67ade2ceaf8694a94c15d33310d21aadd8dfa3a67695a163a50d99972df2164d54b4ed1786b84bb8f71f)))))))
(br 145
(br 173
(k 6 14 0x86bf456a322bc8d7ab245f96f86a8667a628aaae7ab94d13a4b1878b7c3bb1c7f33d051befd3a4e58696e5f84ba0c5bca621e9e3354f17d5ea368deb0b)
(br 133
(k 7 20 0x99d8c4a53567a5ec784314d7f672062d52e0fa5b2aa3590c3ea8c3facd5e2c6972bd7e58c432b5454151d5ba3697d3d390a7d8deaa2aa2688b38da5a9c8a0a5264a9af52d52d3b47b30cd52e57e709462cee913cad2d59f311e2df31c518c2b7d2fb1a622be92bb857d26ae25c7f266729d27e9a2cf3b458d2e41a0629afc4f97ec7b3a8b0d)
(br 111
(k 5 8 0x2ab634ec3f90e414ed53d0ccf6ac769e27ad3cafa8717)
(br 139
(k 5 13 0xc729c5392ebf0f53961a0faf53b4431ace51eaf3a7a8668abd391677aa0a74a72106f53a562cf)
(br 141
(k 4 10 0x4f9ac8731c3330c6328c43b3cb7)
(br 87
(k 5 8 0x42a1c253d1551d27b052c652d6350d4ec599e4855d5266719)
(k 7 18 0x53c1d3031d2bf9ec152d2de67c84b3a8c4bd4181c242fd4f283094b529485eb491eb15444c718e3142fd3a3cd56f54b4d5849e29c9fa53e233113e98a926a933146549e6cf06b74afe0697c64324e5a696f58e5e33e7aaf95399c344f5313fa668c8c32c6a75155727a86dbc4fcccd12df19145afaae19ede21af53a497538749ae66bf819477f18e7a89767a5f43)))))))
(br 133
(br 75
(k 7 14 0x2d433d5a3256a266ad2d51d5f9035b9664bccf292f12feb625ab357a0a2fc78ad4989618294da08832bca310ab578d8c5796a5a5926293998ccc57a0a8bace9ef50fd3c4a2bd55e2dcfecf8af4f8c35fa5a3d4836798f2b039abcb745ede3c52d97993678f5544e51335f8ed5b986649465a9eef117e97cb45357f05b38b1abca9afc57b3e570d)
(br 95
(k 7 15 0x56a1c5896e7f3fc1627b21ec65dd533f91221b636fa4c95992256ed4487f56e2a4f9fec31e21d84fcc50522515305251272b638b63396f330ed10e41bd4aac950d2ab1f3266216ea7bd4b0c7d256794160c0c58c868faa6af)
(k 7 17 0x26633d47671ea28cb73960a3d5934f0aa9d2bba1a8a9cd5e4fcacc347c8f8736f9ee7f93e2d84383e504aea7b7d6f0f1b3b3cff4ac678fe33de233adcb7a9e7fa7ec65ed6353e0656c829e2cf504ff0f13fa063badc93a98a9b3cbdaa74f5fd2b47d6628233e1b673d43c5bf2b1923d5e34f47f0e83)))
(br 75
(br 95
(k 6 13 0x1ea9316c475da7095a649eb33256c312216e39b3ca95fc679fc39953337a9973d533749333c47ab3e320e73361856a648d2054f03)
(br 129
(k 6 14 0x79c14a1b24a792967a5f1d28267c5c5bc84518afad2f7424e531e5e31d3e1cab51e2b72b50967c3463b04868b7a0a233116ee90f78b8cbddc52a9cb0d3cb0d4d5f4259e5b90933d3f19)
(br 121
(k 7 17 0xf127a16e9d31e12949e21c62a48a42988cf2be224b62ee93dc29491638ee5991d1ee44ad58b454fd42517112ed112a716af15794367c643b5561fd6e53844a0b334ac2ba9d5e2ce21678898bbd48ca8663ace709ef2f)
(k 7 17 0x1432869592d709a3257335bdeaaf23aed28ca7882d9c435eb2b998b3bd6864365acf1337acbca793350e2e90a5e252c984850eb3053446495a30d5e344c93f99e4f63af1139a993b72cb464bf4b0d2e1a45ca599f0d98897d0cb33142055e4cd9f45131a78afa1aa628d9e97ca4a9a66ab0be67c3476a3af18c9171053993386a768ba862045148566af1fc57a12cf95bdc96b1c9f))))
(br 95
(br 129
(k 7 16 0xe524484c9482aab1f3f48fc6426a6d505177aa4a44525729920daf53b5e24d61a5348dc45293c4b18c9254d63f310a747427e0a97d0d177a876a0ca127d72af8f58487aa1e9e13eb923ae58f878bd517445220e67a9e2912d6324748ea86f57fb3c2828712576a7d195c941849fa4885ca7dd227dfec1)
(k 7 20 0x1053d456d0946d2b399150b5aa95b47e3ab1992959c273a994e29c60d8c959d22c5eaae8d1488b5569c2849cc2d6564f4990d0896aba5152b4a0bc4f522a60abc5399c7ac6ccfa192b2251b20c78cc4c927c6ac5586ff394ed4cc17c41a4d8e1589355896238ee5b90e394d682a362d94e578e51830514b86857b0632fd4c43962af5998e93fd8659d9f17))
(br 129
(br 83
(k 6 9 0x14d20a64a748caa6ff2330d20a8c96ecf07f4f9358fa2e7f83b18c7749447cb6874481e7438cbfc872ef1f52835a459eab)
(br 152
(k 5 8 0x33d4f47c7899eb71578fa7cc711f9aa22445298c83fd3c92c7ca1a3e9fa09418b91959dfeab)
(br 96
(k 6 16 0x51b3d1f24428d9f1914717504f30e651bfc7b1dce92be3fd1f55b1d2f1daa79322aced639d2465fe9f146c3)
(br 103
(k 7 15 0x2b44355613e3ea79cc194ff788ab82abe3c63e3c69e832be5ac555eb431eb4f559fc51a443c56a871ec448ed53c7d5c96256a7ca1aae143673d89e4885e157058fadc47d5628e9e47d0e0cb1f5b8f64253f19)
(k 7 16 0x16f55b1c2f10d5f4cc2ad8f1f14a3fd565c8c6f730ca696a5055678adc16f05af9467f85296d4223ea5419e26493355a7c4fcbc848b73dcc78f855ade4a2d5d2619fc1058fd7d6ea79fe30f1f1fd3e0bf4d0c78fa7d9753d067b13e47)))))
(br 65
(br 177
(k 7 18 0x95b3cb3d4d3b19e8ea2290e3d7f2574f21b6f2ff5f31f190529568ad0d674d52b4347b54dbe0dfa1c751559d1142425a473f8e62dc342f15ce967833a4d0e296430aa449fc5f16d3e0fe0bef567d0c74d2d535fd464649f61bfc2b71944946c7)
(br 79
(k 5 12 0xb657d7b499253fadec747c98889455322ae1250cb668856c87436f8df6194a1e31f51bfccf)
(br 127
(k 7 22 0x10c2e4ab67a2a449fc4999c570bd7f286773a4529520fe4355b7c113434552621319ad8d6b7b1d1f0ffab21c7bd4c959cc5b0f7a982acbecf1dc679fcc71928cbdd092cf1da1967a585ab3c98bde3e47cf7bfa8cc3)
(br 139
(k 6 17 0x3b4fd1ac5b166f74e4a3a1877ad8b395b7cf31bec70e679add6f4ecb38a315c473a49323ab713ce5a58f795859bdc6720a7bacea32de86cf)
(k 7 20 0x9d0996796f3f839c163eb71dc4f24c5063e64e3a86aee849094351919272a3a3f898c456f1fa994f29613ca1438a55b9be929538eaef1f619199cafe20ac35dc4b4e68ca3a4660a3dd4eb61be8f99e5b92753958a7b3c2fd7cab1dc4f1fc67cad1f5bde621acf5bcdf5054959d2b296f354e8642453e321fe3e86d4d4611151c7cd13f44f434933d450e1acf4ae76f715f53cfec7)))))
(br 85
(br 169
(k 5 9 0x50c88d3c39c7ca6ad68ea367e92b2be1a2134f8c90d4141ce32a4c7459a0a53cae3ef7)
(br 127
(k 7 18 0x19e938e8a58d94b8abd4538f5528f760a2b190df4999e8ac34bf82fb7c2b5bea70d6c749878b1cee578b63c46fbd4fe15a6943d0c9f14c29c9342499638ce578a77b9a23f87f3de56f30df45e8629a924cb1633e1a3b98259e6284a3645e3210e93bf9eea30959cd4379a3667ab69da9651a131f)
(br 79
(k 5 15 0x82acc2b909494d63d54e9588abd4fe3b943339820a644abc6b4c63e599a2f30cca3)
(br 121
(k 6 12 0x1ac932222cd1125731a78b3b79827f4548488cd548290ea144543999197b9153d4feaf29a2dcb9828bdad6af43a8635892abcfe59a625394d57daf5dd314adef1f)
(k 7 16 0x14f631eb4f49486a129da2b430ff2b0cfad886bf50931cb731531256b3b3e6620a7aa9695b7cb739417d26cfa194e50e9e37cfd59c5c678cf37eceb7abe1fefe8c8829ce9e37d0e1ccaf3b86b538672ee5ae9ed390daf9fd6f0ca47656cf598a0ced46262671928715d2b142b3a1aaf20b4f0e649b3e66f70ed2d660c44f111295c150d7b99e8a9c31f)))))
(br 175
(br 25
(k 6 17 0x51bfc3c61a9895388a42a0a4a466d629e76435197f8f78f9058dce517119ada0a233338b8b38f98e8db948dcac9f)
(br 35
(k 7 15 0x1fd2b33d8b0ca538b3c351fa98e5a5931b1935416362cf0d9da82126b53948fb26222c35327b3b4456384bdc678c795a929ea6215f7f4bccf62e32266af8f850b1ccf84bcc29efe67829e32c72227f3dd1f11f39abde6ad8cf0753f8ce569ee9304f1f29ea60f6a761bfc998a36fa5630dff17)
(br 173
(k 4 6 0x4cc7b9cac34aca6bfc9f)
(br 96
(k 4 7 0x15ef354cc31beb327c2cdef1f)
(br 45
(k 7 20 0x1674f051c34909718cd3cb0b0a30e9a326626894a84c7ea6319a314d8fb0e9629b1fb59394650d0e76799839a1a98a3233cccb366d8bbf91b212889318cd3ec6f74ac23e737b8b33b8829fd6e33d1f4f8b3b798ef332647e966790ec587347ea6b191f7991f95bfc46d86798af9993395adf17)
(k 6 13 0x4c4b8a62a4c6498c25854851b167170a77f96e8b8935999f2b1ee67e2c2bde63c52b8891a2ce2e4ce1b67082b9418e9ac97b99f1f))))))
(br 165
(br 143
(k 6 16 0x41421e0a224ad24488ad62bea6c930b1d16f672a72ba68c32bc3360864c4662adbdca327ce9336a193e1fcaf0bd2b5549f6185b27d46ff)
(br 173
(k 6 8 0x2125794f2f29e498c59ddbe2bd4663c5c9f1261995e4f8e90fea711578a7d861e23d48f6712639ddec6ff)
(br 167
(k 7 15 0x11111167abc60b1c4249f3f85ba3acf11167acd5e6396c20b8f92850f37715e54164e32415ea223252871964ed6f72325a5e6caa52709d27aa42469e32f01f8ca56df12f5994367a62958cc829057ba5f1b14e438c3399462cd26639196082da8d9f17)
(br 179
(k 7 16 0x29c3e3d50d57e3c5f12b848f188b3c57849c7686a4aa65294364a62828b50a353b24a8c161a29c7bd4c3dcfe63a4cc39587524449ad5d2ff1ee1dcf70e67fcad5e3ddbe28c3267a734ad9f1718e53909444ff0f6f757884a4a3d4f6af24cd13a42396e235d2989cd9ef307f829e26495e8a8f1799469f)
(br 197
(k 5 12 0x7f3dd1746c11ca74345b37dfe729e6127717b8938bddc5386757)
(br 203
(k 5 11 0x12b1ee67abc2b9cd9f0cf7b9fca331c4762e1fcf795b7c2bcbccfa5e9f)
(k 7 21 0x4150d0a7434c128d15c78529d24667a68dc4c11fd313d5152130dbb8e9b58e9abbfc29dfe21c1f5796e2dbcc7f8c7abd4e7998ec3c5c6f9ea11cff7985f8bb3c4bcee6f947331172bb2f64c5c632cf29d1bc3849c6c67bfc7fa9eeef70ee24ca198649a9c11d26cf7fa664142394e2855e11e86ff69c31b7cb7105bbb3dee1e27f14eff67c27c52a9dfecf849bfd9f7779853abcdf2dccf8b8df3ceaf2b)))))))
(k 7 15 0x7ad4c64843abc43a9ca32de0a28cb729e3254e5a24a50e326aabc92b7cbbc7d2f52857324b721b2f599534b59ef71022d4c909d43c143dc24fd21282a945aa2282acc829055cc555e20a8fb2eb5abc7f678af232cf5b84cd4357aef052853ef30a1ccca1cad5e286f76f99f1723620b0db394d1fca795a3eff)))))))))))
(br 143
(br 89
(br 121
(k 6 14 0x3144f8de53d4e07d8a2e5ee679413e5a21bd4116e7a8f95799e2bdab6b1ea68cec8dcaebe276c550d061fc62cfcb5cad4355c1420d6a8c9f28e85cd0556156cd475a2649e31118a5c9bf0f)
(br 135
(k 6 13 0x4d53d29a5256ebf9ce4f67255d4b5257f2ef394ee1a4e52937d9916b5368a22f90bfab8adc35be88bacbbab6435519c97e28353929aa88bc519)
(br 133
(k 7 18 0xb8c3486b2496cad7f2b6a28fe5160a5fa1a3251d928b93244aafdaa2fcb0c94b92dc5bd557f8dbd412d68b4d8753d6b49427da7417aafa62ce511092ab5ea5c8e262a0a60a12aaa22e104ec94b921426682b7314c946deae526a8690d61cb19c8a5a662253daaf11eaeb21a3160a72a12e7)
(br 117
(k 7 15 0x334b52ae6fabe5452d4ed5f73a36538ad4749aa3abd1be5564aa4afc8eb346fcb5e229da70d1624fae460a366a946c52768ec644a4ab2646aa1cb12369f2b44aafe1aa0bd492888b9ca363d5f46c7f86a82f7)
(br 115
(k 7 23 0x11d17a8e85cc94a9b7c48c458b053946fa23191598294592a325e96264abe8ea5a37e525466a4167aa4a770d16a869cb092231516a186df23b254461a7298af90bd2fd225c9118cbc42a6df286d14ae0a72a3247612a51252d5728493a4c9be78b549da2230df29894b39)
(k 7 21 0x52e1af9415092e51921a82bd4c516ebf2962a67b435454c6225acce5ad72394c53c4ab5b90d4454614b88d6d495685bd2da2415ea106c5345876f911434d192afe30a34cab5bc153526adf95a720b62d5ca788a764a72506fe56d7d2b0e5828b98895395d2c4d61aa4aae3613f0520b114a44a61a82a0c64ad672a568296e4fa7ec9b2eada374b54e86f7))))))
(br 81
(br 115
(k 6 18 0x3dcf116b3ba6a9dabeeb177829fec9a162ed06299127894220e3a262ff569193c67221e1a2b62ae93e48d8b92dca518248d553e3dd0b9c8a5304a4be63a24b112955ad1)
(br 83
(k 7 18 0x1ec5a95a2263a9cba51b50c4e5eacf2a6a5cc51522af11767aa1aa1a3a78be429a8654ca98df5b0cd7f4cebe0f2c541a7ef737c4748ebc4f786862a0dfe7c97661a2aeb0eb7bb4c41515c589ac15334656753d934ecf7699feb595f1ed671eaff378c519e8a9f33b3dd5753d06f32821e555a98e9bd96a506127b98f9f86f20c20c7e67d0c41d9d335ec3a6df8f3ccbdd3d833ff0f03)
(br 65
(k 7 18 0xf53e4a998b0b324f305f7a90e3d572216f5629f2315be156c534d1179adc5ca7c969414e51152cad5250e13eb50df4b40d0b2970ecc8bb2b466a7cbd3e89f445394c8c569a121dcfeff0b091d8295b3b40d2d283432235337c7fb4d8a4e54337d257abdc3e6be7887ad05fe6fb1c608ed0b78592a64a4a5d8f26f90379925638877fbd549508ad9039298ef5445493fd5acf)
(k 7 15 0x2060ceeec3dac7b16a5db0f1b2e35342c4c61679b4c2e5ff4b1fe3fc664f8a9bfda654d56c3874a7e966f8ec6fbaca584ab14a4ba5fec39be1a7337b9d6530c94f9bec79771e2ff3ad567484fbfe974311298a0a62a96345e27c89f171afd4d8350dee759bf5b))))
(br 121
(br 87
(k 5 11 0x2f4bb266282b982bd42f5d2a521ec116ef918b0f6f51925366c7faec64be4f73786f69a86a7)
(br 135
(k 5 10 0x1720ec533453f6b3c4559e33316edf081a7d723f94f949e22dd9e6f87327d5683)
(br 116
(k 6 11 0x1acbb1dc4ec5dcccd6119413c51d17705454dea19033accf418b91765c99f0540da6a728234c62a0c52a9ccf828b98a85cb4e22b7)
(br 104
(k 7 14 0x6f08a569f24ca1c5f57c20a173057f9e26bc38be20a6bafa929f0b513f055241f40ebeb72825048d24b11464915b92a17c893ad3e96905495beab0775bb4c5d93e1fc6b3ad0315f82aecde20b431ac2260a98a32afd452b105359fe1589629af675c6c75a75562e42ae9b0540da6a7)
(br 98
(k 7 15 0x12b1fe3fcb9608aad3512222ff4952d98905529f22d52d8a9039fa7c3dd061ef6b46d5687105558ab3dc8cc44f916b0341adca4aec4143b3d8960990540c394a6bb378ff4151529f1b1fc1fe372b40d56325053dd191feeb40d0644515698f93ac4160683a1a9c829763ad4edf)
(k 7 17 0x3fcd33ad3f334b733d5f46c2ee9a29e62758a76796f1937c504890a52d54ea18e2419ab513369a172d350c8eadcbb678b79fc1455a326999b15082aad1b1c5766799a8a962f90a0c0ca6c1455be4a0c554e67b2427d2a3e64b2d))))))
(br 83
(br 111
(k 5 9 0xf129c351520d3f18a3d4c599b0ea19a2f718c18e0a9daa71b)
(br 129
(br 105
(k 5 10 0x6b29a9299eaaa7e4c52929b1d5b8cf8dd4da32af83)
(k 7 17 0x7aaed39324e51a227d7e7c8438d64fdacff5dd435d98a245431eabb314c95598650cf5318f71b1ea47529789f2474ed23a32672f5a08ff23a7fd0ce52831b8cab447423434c51770511d82a83433dd568cb46618f629a2eea6f5156c5418ad39472be49f06316c74c35fadcc39061d6e5485252ed7e4d5e24f50d8c98720c5d93a5c9e33f0835da960ae9))
(br 117
(k 6 15 0x1ecff2aca1464f53dcf9222286bf3c462e4c6ac651b7f8e97a9da505437c94352dee530f28e8e5505197f9f29f90d7ba0c5ad4346c88a37197fa4a7cb0c4751b172f14a61a7b986d3)
(br 105
(k 4 8 0x2570516ed5494ad4453916f0d)
(k 7 16 0x10d415ea2e45db14d1889117c86310529ab76b47456e0b7f74911326722d711559e3332224c45dba6d684a0c3c58e4555b33d7e5ad8fa59563c5f34318a105b5afe9994ba1d345dd6d312fdd27cb0c1aac9262534f68c94ac51acb917263346660f7114186b05b61d8a831ff4ba187ca1a52a3a9c9058890a5b8b78ca4ac534586f716f18cc3bde863e4a1a9698abef73a4bf619eb1b)))))
(br 65
(br 97
(k 6 12 0x4345fc2c992ec5092a296b72fe16e927e4ea1ea6a2a70b14eb0de1d2995f93a5098e294e54fbfc5da1e5090f4356e275be63982f914d37d255fc5ba97434e4d33ad8a609fef7)
(br 111
(k 6 13 0x1054247c9ce39d72848bf475092545faedd35321b190a57398ea596e1ba1a70b1486e0c94bac7cbd4869eaf7)
(br 85
(k 6 13 0x2aebf33c6299d7f31cf71eabda7eb716f8f3fc435f2435da16f257a8f943509738c57bd4c8c856bd4f931606132bf39c8cc45d6a58b5445ff4321a88a0a8496f83)
(br 95
(k 7 15 0x13b1d27cd4c3e576889e2769a63f8912647f21cc55bc2c74b9c728b5398e96389969a12ff1ea85bac8887aade167fe0c7c8c78682649d78a530d15a88be5d650474a22b5425fe5bd0c569d62836b7499e15b2515a4eba4ce3e49eab430ba48cb0686638912645ca7ca1c756f03)
(br 93
(k 6 11 0xca86adc43bfc3a6d6c70b540d6e63a228787497305738670b543ba5ff531ea7f9035bb4c3a56e6394116e52c15ce40dd743)
(k 7 19 0xad2c456ad4a93fc2b5fe43452ca6f7a1a0614a9d3fce90ec56b9c873db144e54318a73569d2f507b878569ece93d5195060673afec1903a19fe7bae476909414e52d68cc0c8914ab550c7f2f5d24c9032e55a7c8c17b99a21a949e24a4f156afe4257292b4ca9c0c56bdd433347f7a88c884c36869ca4af742d0f25254e1f0362adc78a0a43df2ab90d3e6861d2ed3e6062dd6b7a8ad1f5fec7))))))
(br 95
(br 129
(k 7 11 0x39a36870c2b74cc4485599d822e5d23fb263951d1aab95b84a88cd327e378b0e9ab90d8d8ab982e9284749828699f1b355721f3051db553964a13f258e9ac349723a4f53aced3e50e122a0c74950e95c99f053e4a4bfd3e394f13d478be474bacff43)
(br 133
(k 6 14 0xe93ad0f3fd2b1423a4a5adf1b2dd11297250e93dd6c2319d2b4f8ad9ed5ed312256d114953e1ed5e5da3753)
(br 105
(k 5 10 0xf51aa1ead5233114ecab94da5aa71b4fbfd2b2130f1dab7)
(br 97
(k 5 11 0xf907ca74fe1cd0e64b9caf0df7ca9299a4b0f0f939a7c62bac7c9d63a55e5c9ceff)
(br 161
(k 6 19 0x3d949a09e2ff1fee75650537c13f05525253b4f12ac9fa1dce70a9a5799e7aa2a10f0d758389ec554e28725433aac5bd8ebba7dfe5310e0f988a1cb90feab758877f87b5796e63)
(br 49
(k 5 10 0xff39c176e97fb364361e7390f6fa1c78adc7fa2aaf)
(k 7 17 0x1bf050872985aca695ba5190a6f13d9770f0a614d0e3b85356d5e55d562d8ce6889f1ed76ff15b29bd42e52582a62a49e2869f22bced1d2e53848a8e967bc4a6c253121af9878f920a7cb9ccf8d9ea0a699e8cb5cec99b558d2aa29c6c99abc4fab4a9cac3a5a2384e53a4f199d6c3a6ae95b4f49292ab7f9cc4393e21b113a5157f9eaeb09f82857c144ebc61ea48b5a55fe7a89f2add783)))))))
(br 97
(k 6 12 0x1fc772bd4927c37e0b0b0af1bd2a57eb6a49ceff3ac3bc0c296b78583bba5fe75882a7cd37b89173a1ed12063a47b9ce6b43a1e40d76759fe1acb74fae4749f2759ee2d53e8188dd2dfe2eda6c5)
(br 129
(k 6 15 0x57cbb03b2ad412e53154d6e7f9a6a7839add3e7be2c16b5f4395f19ead304e93fc6f4f8b92b456b4556699ac27cc7282b733d56748f743)
(br 161
(k 7 21 0xaf1d6ab24a7fd2c102bb4cc9d354a93b482add11434bd31cf12b4ff738eb18e96e9056a3a774ac7f5586f9dd6e16e60a66e72bc3baaceb52d3e678df5db4439cc618dd67bae410f0e0a57395a8494d76294adbfc7fbad56c5)
(br 169
(br 105
(k 6 20 0x2e43d9d28288eaf31c8dbfcf72ace70f55b8af5c8e6789625e99268976988f54f98e2261e62956415ce15ef57f9ee77)
(k 7 18 0x3dd0f21e0b9629eaaba7cdf31c5cabcbbaacb73e4a6a37499592b43c4395ebb2164c5ce87a7c7629b0f37eb67311b398c1266f5558bb7fa4a7484153e7f8b72edd2869f2729cdce3dcde2de166b0ff399be3d58e292629cc333d56e2dcde294b7738f92bce12b4f51ed7643c739eec543462d5cf55585596e12a9f74b9c68c2cd653))
(br 105
(k 7 17 0x56dea2dc56dea7b2555e3c4b7679fe3d58f0b2ef2b173332ece73dc68aaceb1220bea17a9092b6f53853e2dd76638b95591b0e7629ea6a8f58d9629f31cb97f835983a790595a9655489adc2c1ee9aff3c55e56d4b7b8b52ace9314b946dd677)
(k 7 17 0xff2dcadc3c14d3e15688dadce172737b89f87829a7eae319be20a6b37c60c3c4fbdd6e3fc6b5799e41576d12323fdaa929a23ddbef52be2be1e8c9be1ddce788e75b9d667ba4879ce0cef7222e73d4eb0ed0f1d757558f61ce53638e75d9d26f8ab20ae737d093a56ec5))))))))))))
(br 149
(br 83
(br 95
(k 6 15 0x15a889866ac34e54244652efd1dad12dcc514d8899e386327c9a2ff09386c6ca1a3655469aab0d2aa8cc6cc52660a415f21074346dfe5da7e24a9968bacdf)
(br 104
(br 111
(k 5 8 0x88d0475c3488bf515424418d620cf7869fa8abc43f5fe8da2a789ef19)
(k 7 17 0x23469ac54130c436a2add3c7e95153531314912e5e6889513d6365d879bc50d314997587ed05f2ff29629b0517afd1e2ad30ea5c6dfe0b1a4d2ec38a62dbfc7f46efe435a6316f30df1b50d5b3e69e415099fbdc828f375884bcd2e4655a5593259b3c5991b2ac8d9fde62e54f54d1b7b8b99f99e5dadc3c86f7e88bbc52e8c9426995a5aa22af))
(br 122
(br 105
(k 5 11 0xad10daf9055286b9fa96b731476a827c88d9aa7d2e4ab242a09acc582a2af318b5b8b786a12f7)
(br 121
(k 6 15 0x11d0c77fc65174d5250af3dc1455a0a2ad925b97237d065aa948495e8b91ba8acc31dfe31d93312a264a12579622bd665aa5c8e890abe0a728c784b3c8cc5441636f919eeb)
(k 7 20 0x3dc434d5282df7fc64a9a1b213b47f9534cdbf1d3e428249c65fe708b3bfe3afd21ab32dc536665bc152542557454b58ce3c499c653b5054b7e9639299e5bc5c6a8f16f96eeb0ff414f931c64a0b174fceb498c91ef05465671b)))
(k 7 20 0x2a2535bef320a2953f4c5fea994b8dbdc52b4c7fa5c354f3829beeb10937b9484c54303052ecdf20a69b3dd65798e848b33ac992dc63394ed355092ecaf8b9920d359adcdf2bcb5b5499325ee34c2be2ef133cbb569053e43fbacc7232df62878acdfa33d5f37cc931d093f6aa464e130c6fbad053e450cf730e327299e3ac3d9d71182ae5ff0d))))
(br 95
(br 124
(k 6 12 0xeb455053f5090ab7e9bf0f1534ec2c9aa3a8dbfc3047b758c1158fd8787b6a95f6f8e78d8df2561642d6e5651b4d54f584a9d153b3b50b4264b0d)
(br 117
(k 6 13 0xcf10620d9e25e670d5044ce225953360a7a4456e30cd350d531cabb33c4bccd3f749454442d53ec12a6d34fe321fe37051d261aa6418c333c86cccc1a1a36ff)
(br 127
(k 7 20 0x1767499d0d0e64140c6674baef5b08c3315f492e5d286ccc25cce830ad9cc4b8ce83b5d4c9995e1d3330cf6b2548342d2e86b0c20ccecf24c329ce2c74d039abc9317e675b50443666b92674929aada0c4ceb653572afa935315e4bb0dd2305c24cd9e58d5b39c57926c333e327b01ed82c74f472a5d26338b953474a837f5259f998e967d0c74893306c62a293a9a866199f1b)
(br 141
(k 5 10 0x20ae9384ab544498b386a6282bc4495268ca1a98874a4dfa2bd86a8b9cdf)
(br 133
(k 6 13 0x6aaa645535b0883a0ba41f48459925869aafd1a64b8af4ccb33d8c33382da0dbe3f4af106df68bc43d8836f9a25b96b37d86ed0d5585d3090f17ea0ae107b769faa29bec7)
(k 7 19 0x354869111ab3d53d417498627aa0ba5ca70c151907b63a1afd057ba519499a22d69f445199989d3f8e967bc4849457e94d3b4f133d6207e768b17883f7ea4c1c60a7698a3c5fa4a87386a5c7e9fcab162831fa414fd74aeec31e274aceae2bcc721a476a299bc48ca0aeda18d51aa869db05385451d286bf56f1722e2b674a2b177e84570630eb62e6671778b7c305157e97250e0a76a62e7))))))
(br 59
(br 116
(br 117
(k 4 5 0x43c5cc14f32964bbfd33)
(br 127
(k 6 10 0x25cc714ab937c53572435829f2fe5cabcb8d24a69e627c97618c357cf43d860ae4c52b58e6f882a1e955a482ae54957ccc61a1f0b)
(k 7 13 0x59b4c830ce699865b8f6af37c398ae69a662ccd35790b19d2e49c5c598769e34f1677f1fc98b7d7785b9c2eea660a1a21b3d4cca506f57aae59d4e0a314bb4353d7e8952e5e30f060cce0a788ae989fac72625989314b3d46517544f14c511434df73c6c2e60a233335793e18f095b8d38b89f2be22f3)))
(br 122
(k 7 16 0x424265a658e0a54e5a3f89719d3316c599ec3e5a6b757c2d1b0c53f8a156c859aab3578673cd2f1767c1ec34daa7edfcb5c6d434f8fd3f856b2464acd1b2e4a557bdc8295e85ab686b1c6494225c9f628735aa3625daa5c8c9135492ac951aab95795123b3356d1b63bfc8ba1a7f83fd134d4cc41cc45cace327c9173fd6a78b7c7b9173e5beeb)
(br 92
(k 7 18 0xeb20a7fbdc69a1e3f9821d69f7f87f1827fa7cd32cdee29a769c259abe9f2f4f10f14fb0dbe21f055d8ff638b328659bdce543c318f6ff34d5e21e59861bad3e39d5657c156e43cff84c345353e63bcc4ce0aa5)
(k 7 14 0xdf56cf14149ab9c929be14cdfada7a84a0a5bc5ce516e3e61e418a12d4e717af16fbac4fa865fd5e24abd6f9a6f71be61dee5bc6c34d6e57c2cad9117ea6a8ea1243df243dca2fe9f166df7b9c2495d630511354fd57cc72f4b5aad434b5fe1ce9f1054753e59bdc55b1c7b92adf3ac7386fab53e5e893638f33dd56ff28224dfe75c3e32c5))))
(br 89
(br 133
(k 6 18 0x3721a5f0cc570bc7b07c2b24c432ec37a5c4b945435a65fcf1738b3e3dee70a7c2de9e7f1ce1ead35b8f65dcfc5ae9e5fd3f56d5333874b9cf6af0f569b3c2cee9a9afe6a8a6ba5e30f)
(br 135
(k 6 12 0x1414d6cea7d4c6f8f9414adaa27f6892567926f106782b54738730fe532ed53ab99e11d5308f3539c6ac5dbe39e0b0d2a69a8f18295e56dce72873445d27b117ada2b19356ad99eb7)
(br 103
(k 5 8 0x78be48ea6a3460a47612f73a48487bc1511689eaf30f768909415ea415d23a5a717)
(br 123
(k 7 15 0x830e7173cd6b46c5b90d739565a9e2df24c504832b9055b98f8b86fe0c8e9f22de0b8f54cf3a5886adc86b7c673cd563448349aee7f10517d6e9731641541bf98f1eb1d564f93c6ce8d882c351b2fa7c6f943a594b23afe2866fc351d7392e79abc738f53460aac9e279a133f)
(k 7 16 0x5ed2c46d9224daa4e92a5cbd43c4fe4b5765ca22a0a128c8b54b427f07193c5e6df56c68a2a2be4786a3250bac7aa5c3c5fa848678c8f54355615cdf27b5f21b4f03f5b34d5e63d2f170fd3f9be559a61ea5f0ff7f4fcdf75882a325ce0de68dadc57886abd4f7e95f8286fc35054fdd6e7)))))
(br 97
(k 6 11 0x1d2ff2fe7f50d3f53c0fda23fcce3d98217fa8bfdd29716b1fa7c8ca1a859f256ceb4f8cedf14f86a2e8c94f879cea9adc2e5197fa9e2ee1ec7)
(br 116
(k 7 15 0x17a0455299d72254bd162ad224a121ac14bb3c8690f42d9e39afe0f6977faec25cb1bfd435db9c4b9521ed7259d5a425423fd0f298be2a70f5db1c5c884b1c828e6b9799ce5a95114cc742d5b15b639edfe2e45f2cf573fc638be7b878ff75a7c232672fe9f7f9da8790f42cada7ea678887aed9e1729f63a8675a2edf1e63f917b0a8a869bead9fa5d90d8597f7396387aa6b7)
(br 122
(k 7 15 0x58c82d0c43686849faaf94b2ff43505bf172b67b8f727dfa0ab8e92d868ab8c91d63d8c9f16dbeff0fe55c509729363882b1c8cbfd3e33821a7d9e18eff4b868905639095ce0c2f296cf5bbcc869977fa4a82a2b531255b8c779976d321a8b9beeb19e6987319f0d58c67d4cfd60d6f0b)
(br 104
(k 7 18 0x1e619dd61fc677b8ff445393049153d2ecf3f4df1d6445beb1aa614ab54155b25dfe414ff1727faa7193c437ecf0d485ee37e1637d5373879bdda61be78d9ceb87878b7ccf50c2bbcc97a787f9eef343d632fa7c3fc8b9fe7ea127c982df3b6c633cffa18e7a9884a2e7ea96df3b49379aac7e9fe758dfa19434b9a6bb18b21a4fb4d637ba227e91909f82ae41fce6ab799ce4361642ce7a985cd3e1eb7)
(k 7 16 0x37c9f1636f9caff13f0b4244fc140dddac1182bfbdc5db4c34deeb709327ca545de67385ca7c677b92e5167e3f452bcdfe0c179ab69f2edbe3fe1e5362a758df27c98a9afd415153044fbe437d3ef71f2b70b748a5cd33ae1ac5)))))))))
(br 95
(br 161
(br 127
(br 122
(k 5 11 0x43503474f933d154b48c99c3a49db18d5a8a5a72a5c4c849bc52e4a83ebf4ad8aabc5aa2f1b)
(br 134
(k 6 14 0x2feaab22a4d34b9474c1106cf3068b95e29d2e194cfaa8c182a5ae50797e8ab608bd2b52e4cc992b55ee109d7489da8a3216cf6968a8d553225a9d5693321cd160baca5be47c9d6e7)
(k 7 15 0x8aa14aab0460cb53d25a8aab460c74bd1115abc48bbf449b54226123ad86e713e475110f649abc53c0d122d48cab52d111adb9444ac6a6c748ed243da7d2e8d8a6a82e52e44194f1d464b8c6d2d759192b699c752d4a58229d1b45d9ee92125754d72a5a7892d5fc609aac93c63331025e3a890cecf15ec12d49f749ce75a2a989f2d1)))
(br 124
(k 6 14 0x47448d0e254a8adf1b7392e48d050d653ab54b1fc446a253a0a20b7f5258296aed250cfc88eda49055389d92c75d70d40ce516e5fc5bc145fcab0d7592546e06f5)
(br 129
(br 122
(k 6 9 0x1294652522e979db311d22463a9796eeb23a434b9aa9178ca0acf1e28b8f197a0a4bd2aa092f9f96e97)
(br 116
(k 6 13 0x50505112bb2df553944e89d538729750639692638976aa444956998a4278a1aaaa0a39d414a582b90e5889e298841dbe1a90a7a3965262a5e99a4aeb)
(k 7 18 0x2ed1d4245b89903f2df0e2b4b7a8d544950e41b0455a0a306536975a5e8d84e90aeb46cb94c5ca6488ebac5bab4c95a56315b1b4c5e2555fa44421d76eb46dce5a6130d111488858e9aa22427b04bd4c5ce3044c4b6ab1122d8bd98ae5ca4cc4355a949628ea9c2e5cb41758b746e1319)))
(br 117
(br 122
(k 5 13 0xf3292931d23b2316ee51772d3c4ad9d2c3a7e969724a8f192993052df1b4bc3965315)
(k 7 16 0x16f09d53a6620e76ad2769113a61d1b30d4e2975192c74428e52ad6e6489faadbe2ad8227eb716ac15c8a6d4e362d44e97296adc445ca8513adf14e6fc6c5c96a6f9228eac2c1868df29c7162853d5441a751b4b5321cb6f504bbabb5759d3f27f2d10f3b2465c88759d4c4f9731b748ab085aa8c18e85a96c34e946cc992c1476b4531))
(br 115
(k 6 18 0x112df55a523e9aa619726393d848bd7696378c6484ba5310af59c3484905749a25bd86789699290998a1b1b1768c863aed4b1770d7e9a323)
(br 139
(br 141
(k 5 9 0x22a82ba4df5444561af11fb254c4588bb9194d78a0a2cdaa55e3af5)
(br 116
(k 4 7 0x10d2d6aec7429a46e522a8ca828891d84a46c7)
(k 7 16 0x475191772344579246b4a2a5c666a48af28a9eb94a6bb5498cbf4888bb465da9d922a0a3ab098b05344c29515a4cf324b1c561af123a18f197ea222ecfd82c9491a2aa0a233128a8e91d8aa7a28b294f5c22837fa7941918a5d25155fcb933c9715b311cb23292a8bc61a4348c9bea0aecadb2458b961253ce19291d355232bc1fa5cb9157254cccf828cf56d6ef5)))
(k 3 6 0x1eb552b4c947563)))))))
(br 173
(br 124
(k 4 11 0x22325056d8cc97ac2cf1253233f4ff39d0f)
(br 122
(k 7 17 0x8ad2505277192d63f5194c44bb56664745359905b19194a42469709979635bc5c409354c549ab8e55bc8c948fd455255d95a98b7c988d32dcc9474aadadaa2d63f14d454fdd203f69a4655566972de5e48dfa34cb72792f083698fcfd338b320c978f6933f8d32cc555232f5ad5e3251d9287b24d8f0b1be8eae29e9924c92d34c3f1d28385a2aeb)
(br 140
(k 7 14 0x3b44ce5e74d8cd512f49abccf0938b855a454f9998e4cea635586fd1176a9177e9870928a9dc146fb9c3a65e3a676b58713a54da98d169831709ceff02069a1cd826fd1488ac32949444666ab222b982a5e305feeb13d7e8e95b8fd739c323)
(k 7 18 0xe525e82a127ea530f39c25c25cc68914c439ce66c190625d2622493af90961bfd451338e9feeb15e4cc27622eb39d174860a8aac2a28a2aa6e92ccc531e16728a9abdfa70a1325129bfa42769868ea8ab0a5e73c8c7ea1e13a5c93e699ab0b3947314b94c3d171aa6197a5cbc4498e6638a6c3e66a9a168bbfc4cdca8aa5a92badd331))))
(br 167
(br 129
(br 65
(k 5 11 0x5c9354c460b94c53f4e7868c14c54d4263233c977adad23)
(br 197
(k 6 11 0x498ec7492e5fd82738f1172e99899e4bc9733dea918fc98a5e45ca2c34fd2a3111fb31749f25a453c8c8ebe5eb1b1fa7491148e3719)
(k 7 18 0xa2d34cf18321a4667874a4c7f572fa7c99e91cbc7c90e67a471b1170c336c9474ae47ea9c5c97e62262716091767838ba55507ea0cc4748fe629a2558e9539fa388870fcfd7ac8c7abe456a22cf25c74a46c1ab85c91c5a97d4939c7704c39a7cbb19e919f2a71fc8bb1c9797888ba51757c2e5d30507191a9b192172534474bf51d15643bc48e9634f646554b198bd492be6366b)))
(br 153
(k 6 11 0x9f3d8875784e15e3b97aa60d6ed414e71cf316f874b4d6e4bc2c91923414f11be5b95e5d926e9464a70f)
(br 135
(k 5 9 0x16921a92bf459bc4f914da4a4b531572e5490e6e965cfe3e5772326a989e30b)
(br 133
(br 146
(k 5 11 0x4c43e5a62c70d418f5475663e5868dd2c7a94d8e8b9569934121a76d54a9b9caaa3b05)
(k 7 14 0x3b45d923492b45f1dab91226991128af13b4e72baa694d9adfd2a8e9d225f233248dd2ce9236fd2d23cbc4e7476924c4a2c8d2f30d8d1a667bc5725360b0d0bb29926bdac648c7f297310f73507f5bd04b0a37452feed2472fa48ad5aca996ba59e2829931b1a72f127634a9454fc35a8b2333c91cbc9f1a6935c8971524c9094b8977eadd06f5))
(k 7 14 0x474426469f92659bd4c344453bc45394586986f94942eed62dec6c5a5e23a7f1fae93c4bb44566435a63c58616ef51d21066bc199ecbb943d61a639a6ad2fec91fabb918f120af548c5c5d248deabdcf458deb298dc5c7ad4c4985dcc42ed064252a74bf4d10835dbe64678a0ae7)))))
(br 89
(k 6 12 0x84cf44f4bb7ea234b2af234bd310f63f6a6bfb06416470f3e43faa64162287a96eb09d7e8b74bca4a55ea35505514fd30ce13e64b0b)
(br 140
(k 7 13 0x169222979be7e85360ccd8b105b49833b12fb487b14f2f5ad49a98749ee966196bc1bfc6189333ea6212d1bf4b9384df2d2f199853c1c3c7fa0a4350543da63191116988a4ab5c152f9981dc1435bfd0f618889af0630d06eb16e7a81fa770575a5f230e5889aa29dd22ec1daac74a4a83bf91d277114c53306767bf4505cac114ec1ba4949133f356d60cea724ca12ac5619e3b06d2254e3f59e834cd6f03)
(br 122
(br 111
(k 2 3 0x29ccd17)
(br 146
(k 5 9 0x6b498fe5b90f0b3f449849c74d664c0c1ae0717)
(k 7 15 0x15335467ba5054745b92f679f2435099183b4bc4c4763252a5cc344bd9f1d0735b9fa6a873978e555c8c8ebe71621b2f1f2d52e50535c0c988d18ed23246d50e6e94c58b2aeae45523299414cc98d8d2d978e558d1d29c1cc77035bc5c99a465c464cbd634a8bb4bc7ba48b5ba52f31d723165b5b862e5f495acd70b2a681a7e0d353c34b1475154fd411a70b4c485c0dd254cd64765eeb)))
(br 146
(k 7 17 0x13323a4cc9987bc4aaa0a61a3b0b0cf5cc0c7890316e9f26a83aa9055d94b1354ebc5058ea5a4d61eeb21ee526661bf407682c2cf15c9869d885853a9c15d652e2e72841bae064758ee90a6608538ba7e35abc436070929675be47c90d4245bc760620cb98581f8b9533f467bc61ed1)
(br 152
(k 7 15 0x7e85c0d5f64c3dc8d4b2175337c88a12859538a9037696354cb1c2cce3ad0f3d8fd4256e3f5536fa0c5ca1e8b8c37f9d6355e25329abf885d2dd65257f7ea121d74b7fa2e34d1748c88badca3fd92788fd52d333fe1e48c5fd070b43ec61ca3f3c4bf9cab781c3481a4642d6e299be2ec84a2ee937d4e216fd454eda48b75c92ad1)
(br 164
(k 7 13 0x43ceb40d232467c92360d3323b031f22b356ae14c7cc8c24f461ac5703276ff2670b2771797897d4cff2670b3d89130c56841c8dca8e84bd55da7e9e3031e3175b848eaec152cff42cc34cc7fba5d70d212819fed1)
(br 134
(br 129
(k 6 9 0xa2e2c1ae76c583f9e8e95568b5709748ccf5393d515732f07616d4e99adc949295b8b113253ade7a3ac5cade8a83)
(br 157
(k 5 7 0x41467bc51d15597ad6abbfc4ce22a98ad7c841a1d8229d6eeb)
(br 153
(k 6 10 0x3b5114bcdf51429e96fd22af112a78a5e7eafe4bc2c3d874c1443bc4a627c9a9bea74f55535853b0bac3a4a614dfb0f)
(k 7 18 0x8312b6b48d1712b57186df3247eb94c9d8c5adfeb91538790f6fb12b0a22858f634d23759fe5ad053fce13ac82c4474bc478b7d72222eb2c6ff37d4e42eff35172b70b929d63a58b791cf461953ab8d668ed6158358a66f9769a9f28ed4dd6bda2e1722ab6b418b769d4d7b584c385afec1d14564ffa9ac63594e2faf68b96385ad6a2a7b2f))))
(k 5 9 0x2670520abfc3c3c499c8d6b43d8b82bac20e4687a5e7897f7e8b984c0c848f68e972679d6ff)))))))))))
(br 161
(br 83
(br 100
(k 6 18 0x3c43d9324193ef735412e8ab84c3295fe14a3dbfd2354ca4c6c3d92f0d7b848bf515555ca097d2e1af75451b424ab40d21454e548e6237c834bde67ca4ac5)
(br 116
(br 129
(k 5 11 0x18aff0d182cfc4f2ecc71517fc6463a7c2aa82bfd7aa7922628fd639769713f87)
(br 141
(k 4 5 0x3c49fc5c37e46eb20b6f2eeff)
(k 7 18 0x11505b42872c652e4fd069da46fd2d5113b476c24728c3344cf4b93f41a469dc1484a0a16b094152e424c745e4641bccdf22227c27edf2352c1d923a993edf17a5cb3c978282c506cf79bac30c9f33cc58289f508f33956a11cb578886ad48ebc472875d9d535bf1f0518663a85065551d1198ea945e883508be8890267c1482b54c52d46abcc44882e51a278a7424cbead4b9419da92ff)))
(br 134
(br 145
(k 5 10 0x68be42dbc44f82dc74b96f9da4159eaabacfd29f17)
(k 7 18 0x11a6abdcb147468baced2f4bb15a7e9cac3aa26795e689512e5d676875b444bb144baf5ee20ce53ad6654d3b8dc64759a2768b9819fa59d54f90fe395fea795e6789f3dc16d3e2ae367bb7d4f2bc9733d175982db7cf727d9b45cab25cff53d8a3fda23acf77cc1452da22b52e5591d41aaa46dbe345d663875a0c972bd1b678f745c8b9be8333d66f1))
(br 140
(k 7 20 0x56d8c5c9fe52a4a37c81aac63a0c37d77234bd8a3fd2ef346c7f8b721c83236ff1aa7fbcc9fc0c9762bac455a22f2a120d111fed1514a97992e8dbf4af20a29466a7d2f25c20d8af3224a32f44bab47ece5fe0f382b14b8b34bd2b572949718d905a98b946e4af70cf0e26f99aff28e3a92881234957e8ff8abc4415ee46dfa8abb45b9fa2e5ee6392f2cde68a9d6e5)
(k 5 12 0xf73e4fd0cf4fd654be067e95e6f8f98abc5092067baa65563705)))))
(br 103
(k 6 10 0x7a97274d2c475068883fd2e0b171630d20a7aa1a51bdc415d31b1d2688f58ba92ad9677bc8c24486bd62e2793eab)
(br 141
(k 6 11 0x2df2345c3b9ee4150d4a97f3dd3e3d526df2deaf246b71ef2520a7887f1775dc94b96f8f94f886c5dee5bd2c3d5beab)
(br 123
(k 7 17 0x1453c427d8a39c9fa7cdf16aaf39572949e31925e5dc739eca32c2774255e272e724dbe28d6e53d0e4645f20ae74f89f3f832abd092fe1727c2dadc48a8d2e2dc58d22df27d6f4196f758b912a496c65349972cbcb18ee4fb2edfa5c348ba0a426463f49f95f17484d1424e148cf1a48a5c34f1274e1416b64152a415723464af5)
(br 117
(k 6 18 0x485ea0ee5bc152d20b5316b2929692c761a0c1adc14f14b63261d058ab7c5bcfc3fdbd2f444872829720a0a9c151d3b9054fc34c12e4676fade9fa5ee7)
(br 115
(k 6 14 0xbb14f7e8bb8496a5b909439864255f0d296d1212e91d2f12e4344e928cbb0af0d424b96fa9e65c931265f28d5e56e5f17)
(k 7 16 0x23294c24c5454b53c4495ea496330522a8888495c13c158ba59494b94b2852315cb53251552492bf44aa5deaaf1424b89f828978888496edeb728215de279a123d64617af1246fd3048cc24c8c145dd6cee4650548cb93387f1dca31e21fe0a88a12245d2445e74b17686c8d5e3ccfd23b0d5587ad2d0e2b6f1176adbd505292f34b8919fd5b2ad1d4bd6f1709f7a8833c5be7ea22f9)))))))
(br 167
(br 65
(br 133
(k 6 14 0xa319e33dee28af139d490fb232e34b273315bc341f59e33e2e9194d29a68a123eb4c69c1482c954b3f4849cb235bbd45ba4a1b98a7389e4344f7b8cf5d9ed0f)
(br 115
(k 4 13 0x87c341bd094d53d5261a5c9a260c8d174956b)
(br 135
(k 5 14 0x13e3f8fd5b9764ba2e92c356f2e41fe1af139478c64f3)
(br 129
(k 5 9 0xf71e6c787bb1867bce46496a67bbd48c9ea3d646496a67c9eeb1b443d8f13d4e56789e3f9ef0d)
(k 7 15 0x10d1fa4756e828d2f53154121c9730c324c534461c34ed7e8cf8887ec345bd462ed6ef591a9c6f86fa3a72ace1ac492511d59bf4c97a8b1b7da21bf050afa9dbe5ba5a679a6379fb0d1465bc66a6bfbdc55a122e60a7e94278a2e27da639862a1260a5adf212cf14f1717255bdcd33c491b1c738c867c24c927c9aa822ded6a6992a7192fd2d2988a7b5c642d96e8ea322fb09414a953c8c1fe13171cdeaf3)))))
(br 89
(br 135
(k 7 15 0x1251d24c53586a4a68bf49890d3f4fe88bc468aec56eaef926a1bef9272f1869ca4a5d2a08b78cd4cbfaae3f49f25d4b0fd4b61aa0973575243dabcfe6886fbf57688c8c2bd8b0ff635edd25bade91bcc4c54155dd30b)
(br 121
(k 7 15 0x237053f48745c5ac442e5be438df5b8de10eb53c59e1be2f192bc538df1fc6aabd6b31437adc2dd9aab848c91715396f058d8a5a9e3a4b4a0c157b524ab4a63229ca12751b474b77e864a9cb557cab2de2ef5236236472bea721c94b3d6f48c8eade0a2be2e2d622e9)
(br 133
(br 146
(k 6 10 0x1f5ea23af5b4b4c729f34b3f55523a1d5879cc143ba0aa09698baaa62b248689c9d60a88857c35eee7)
(br 122
(k 7 13 0x1571ec37a8c649f52f2e44a9458da8256c471aa51a1da61f4a2c6ce5a58a3c38bfc8e5eaf0c9a488e1d84767b0e5c9269f09969929728fea586f4257212956a3ad31fd39a4adc21da68d926f709534c91cbd5e37869d256e971928ea5e8daff17)
(k 7 13 0x7394afd354ad8b2d6c82ae549918b9526d25bc72ae70e2e6aa20a7bb4c2d572e725c2dd2f5b1cf499c86aabc7c9ee3559ab52b7172b651b4478ae4c39a89abc41befae72c478c8c73d2e625a4f73a65f0d)))
(br 123
(br 191
(k 3 5 0xb678d7c86aad41)
(br 141
(k 6 12 0x97d8c10b632c5226296a21b63568b5728f5435935f0ad4bc53b2497c7443b961a45d057a856a4da34b0b93f99eab)
(k 7 19 0x5f37c1feb66f94938956b18df4a9095c95f37cb75385b6784a96ca7474f64e5a6474b5cd58d4b4e52bc96b7cc6ac256dcb2fa5c3437c51b24b718b3925ee52238386a2f310ad868a337e72d11be4b65e58e6a8e963828ab849fa4141ed92fd094cc61a67a8a5ca12b5cbe96f5172435fb3d22286897c363a3d5cb25)))
(br 139
(k 7 16 0x324918a0c748ec6d2382a22e94c448d5e0df633a51d23aaf33d4623aa3b5857b2464c8cab33ca61fefe4750d19ead5b96364e5e5455f48d6f2c457a1cab15ab78dbd45799e2af5b8ea7229cadc348dc953164886abd5af104ebf61a9ca0a97a4a8ca62e7)
(k 7 15 0x4c8f9578fd4396a5fd8674a3aa48bd78c344c5352de1aa4c2435b4437d2a979a2a4c64b91424653d15f53bd4e182882bd494aece147612436222470d3a4b1465112b5e228b0d4b5393452f20b2926325505f31b))))))
(br 173
(k 6 15 0x795ac57d0510d97c64dfa98c3a5a4ac5079998a9cce0a849fa72bd451b440be1de0d467292f3f6c65b8975d9860fb165587aa8c51b247eaecc315ae9919ef17)
(br 41
(k 7 15 0x1714f8f58e95a7c993231a68698a7e9ea464f5a58fd07f7ab250530e47174cc314de919e24c48da9a34e462756e67bd48cc9612294615425ba82a889367bd4285eb2582869c15232d6a9515f233cc514262c1467c95174c57248e222dc379ec932ed174c51174bcc3da62698f54be964c5e69f9f2f7)
(br 123
(k 6 10 0xd331497c0ce546cf32be464ad232d114a3dbd6a61eb2f12e7b818d118b038d8a51a7192ade66b1a74b)
(br 111
(k 6 16 0x10d359e23a60a435f32354c26b231565ab4657c14fd7a9235c95a48d8a2132398a222623d55d514f1919acd559cab28c935ed4b8cbcc33)
(br 121
(br 87
(k 5 13 0x57c4bd3550612bd9097cad78b45cfd1d31948d11)
(k 7 18 0x8b92367bd46986b147231ec63b3dea48c1db24cf1a6b72f469ae6621d26b394bd4753d246a51ed8a34ccf68c24f119e19ec5b4cc984874b4e2f250c7284ab272b7505ea46d8a1a73d6896933d1b92c142dc67b251d7abf498c4433d261a65f27c40cbec72be7b246cf3587b51c6426b091398dc15417a8cf9e95a0c782bd63a0d75f989e2426467ea22f9))
(k 6 15 0x16317723074c15a632646979fa5de2c435a63d4bb2dd192b505919ac3a58e19e6b464c71ee463d546728c714723c5a4a46c395d28cc5c9f0abab5eacf2eda60d6f5c383162e3b58f1b62d570315af9))))))))
(br 173
(br 83
(br 105
(k 6 18 0x3b7493eab8ef0521acf4c4ad3b48293f33c86a7c8e9dd6e4166a8abd4435eaf9314d1153354b72b4794961a84833aac834f92544488c64f99f81ae1b53264e152d2597bdc7aa5f2331caf)
(br 145
(k 6 12 0x5fc86a7a78aa2749fc56992cf1fa515ea9ea925dabc6a8b92dca2dbd2f25f530deab3c6321aaf544662a4bdcf9)
(br 100
(k 7 19 0xf714b7e8d5948f7a88a5c5d5197bd47b9fab7a42a6a774921b5321b3922f111ee7eab451a2e6399e94a428acc478c9428aa5bf4ad14486b55251ab057a8fd7bc64f904d1e54b7bad2708f528ce155e1221aa382a2a46622445ca2772f4fc7f5a54b415fa7ca4ac537d551333b95a4ee327c83f61a8ea2aa58ad97a0b332bf5360deaff)
(br 170
(k 6 15 0x64e0aa9a765ac3486c744e61b193953f10d82b0c37e1b114554b25e10688b7d7918d894be96a4825d5f933ace52325da0d49a98545ea84c152f3c531526664351952d2f232f139586ff)
(br 157
(k 5 9 0xab33c33ad6ff0eb2ae32df4946a8f52ac535eb2f2bcb1bfe3274c5c4e61af7)
(br 130
(k 7 18 0x3a4f51ea6a97a4358a74b7c3cdbc9d13f1d21a8eb3cb91263a5873f2660be5985631ce61a2bf0d9e953272d52d4b77aa4aa59198ebdd091bed1074bacb5d4e327a8eb0b97bce4749bebb2d71d86bfc1fdd630dfe7e9da53486ba4fd4963b1722e9993d112e933cb38688bba632e5)
(k 7 16 0x3d4f70836f93397bfc3c96e8a89d58cafabd3f19e2e2be4bd5fa992fa5c35ee2673d7f87b9be8bc3622f11457a95f3552f1fac7394b72ac1fa59112bf4b28d4d4bd6f7b94d18a4fc4509a99be8a89ed8cbbcbc978e91ed2e2ed06afd4d7f7f8f74745ad869f9beff455d719)))))))
(br 122
(br 139
(k 6 12 0x33c6f85f67a1268976146cf64ac4af17664b549d878bf59e57a2b1d35ea59839fa62bfc2cb19795de96afaff2f)
(k 7 17 0x7310f674946997d4b1a6471fca492f3a56a7886768a12b5a4a4be96af1d225ed357a4a41a7c97a92972d625ed368a9678a7e3fa0a25ed39292eb72628689cc2da24bed64356a9ea3a52e4a90a324e52582897b2612f713d919538696397b7d3b24a8aa1a0ef0d20b1921b156f8979ddeeeb))
(br 124
(k 7 17 0x3dd0b16e2dc1dd3e4b672df5bd5f75877a995f97897d2d5e344df5e54957caba62828d597d2c344ef538785db7d2f0df9ec3e463ac73a5f0f9d90f679714e483272b733e170d2be21cc305ce13ac87adc61b9e1ac5)
(br 116
(k 7 14 0x5db7c246528eaa6928df5fc472d525355e25c8bfc361237d7f54c9ec960b0f1ce1630d1cf053c61e465058e88cbf55a98c5c529862fef134d2f868cf82a123464b0b111a8a7e69849b7c1be76b725e0a98a16eb)
(br 140
(k 6 13 0x37c415028485f272df33caf39572559e225b2f15e97d4e1af710d16348b7d1d7e85bd2dee7091d78c5c6f84e5bf054b4e534e1a689117ba5eeb10d6f8df789ca239d70f)
(br 152
(k 6 14 0x424fd0c37387d0fb5f33c5ab7cafdbc73cb473dfdee8b9d6708bd43cc94e5e239ce53dd2d45c475fe130d)
(br 158
(k 5 10 0xf73ac91a1e9c8b71067393e1dd22df7585eb7c6fc3de2415ee4ed173de130d)
(k 7 17 0x10f42ceb0f1b1bdc27dd61393b93e4e512eb6fa4625a77879116899e0eb73a7c929fd1765c8babcaa92245d5a2b672df08e8bb3c9dc3de243dca2470b52cdf05f5fd5eafb9c2de770f7e848a8caf9ec2fadca9b3c7f2bc9cb7c729bf4b7b91121e67ab4c3344584ada5997a99a2a68e74b672bfa42f797889584d126aa5bde130d))))))))
(br 133
(k 5 11 0x78bf43c49f99ee93dca5bf52fa49aa19ed35cbd45fdea296f5679858791d7b9ab25)
(br 135
(k 6 16 0xbfd8d5707b5c8f3abb467e92f4b37ceb13d2e696546a61be67d4d575fd2f3cd7b3ac3f6a6bb60da3250f342479d2ceb74cc4578d1252e93c69675929a9c64f9)
(br 124
(k 4 11 0xf55855315f491ab0948cc5445313f4f7)
(br 123
(k 6 15 0x3cd050d1a58519e69f13edf17acf2bca1395721729fa98f39495678c642d93d7e9199c95aa48df3f4ad324e5a5905a99d6f5)
(br 117
(k 5 11 0x16e37e2e5c8df8aa221aadf8c919b7aa7053452f)
(k 7 19 0x325192534b2bcdf4155111da5c94748a0c15ea97cf47aa3309445394c4a09098c83555e84a7667bd59217637c8cb3cb7a58b9af92ef58289f88892c14c5c649745c57445313f49d689e24646ac240de475790e1586e0ecceb193d2d9064652e5bc15d215f191ea9720ede24adf55bcc6a8f54c5e6949c245c505ea68a7e97c64e94c5fa1d2f3828f388c8d53)))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem cert2 : ClosedState 218 (0x2000000000000000000008000003000000000000000000000000000, 0x808000820800000000000000000000000000000) :=
(br 143
(br 123
(br 101
(br 157
(k 6 11 0x19c7f0739eabc1bce68f067558ad8de89136a55b9821bcad9cd5e1bd1f331415b91e5aaf6830e6578b74784783)
(br 99
(k 5 11 0x6717c84d7d361f2731ed5e136735596b47ccd1b18c83)
(br 97
(k 6 13 0x3e69eaf304b363d6f03fd7c9ed3488c649b4756e1fd83598be272510dd5f4b16e57dac2947b5790a284de8ca624d92a6097333)
(k 7 13 0x4e408f39adc5f2bd1da7d2d6f0a4d3df2529821e31d1ab2d4846ace496dbeb6f30e653d7795b8c3781f0bc9d0cef143536474f6182e3086ab2946a94d718ab5ca1a7323a869ed5e2ce7ca9a608389ceb7770fcad95b0bf4d8e89b849836b52c1bce64c5e2869578347ccc64d661ce671b))))
(br 113
(k 7 14 0x4dcfc889c272a124d4acc14e528309aba3a30c21a7cc79fc8c5355f4f23c88a4a66d1e2e3315ac4d8f76718f4dcfd3e2d8bba3c29a1c47d3d562aca5344c7355671e723142c1578639ed87331c25297198870c14e522331436ae15f4d15f5491162accc7a7c6c5ae3691a7260a32868d584cac9e8c584a1a1ec4a972b327b2388859a9e2cd8663a158353)
(br 104
(k 7 16 0x14b3cc14d37234fc8d1e7354ac496229aa3686a5226e4652d3957bac5ba373322353135286b22e53699b0c54d1e26de69f8a0d6c5bc6c8dcad3514b532bd661e705698f62dd1b0fe9b61d3c9a98a4a4a0a531130cc54864a96cc416f29928aea6cd3316230921a888b769a4613f054d5e6a9a373b)
(br 134
(k 6 13 0xcd16f3563a3690e669737589b61b143b88f6995741a36618b7276d34ccc3608c375ae47b14f2ae95b05599ea6aaeab6968a7d2e7252e4a4f4afbae36b3)
(br 140
(k 5 18 0xa9c451b485875ac79cb52b4e5351e688a373313e5ba3669ad4eb57488b0c4466b01424ed)
(br 98
(br 141
(k 4 5 0x38499a3ceb19a5a9d6b316ec3)
(br 97
(k 5 10 0x1cc3faaf4b16eb33ac6a94188d4c5ba6c5f5ad33)
(br 169
(k 6 11 0x11127a99ceca0a231d25a5bd2d5b9a74f156b529eb357426a7f0909fc46125de8256d5c16e8f398876b)
(br 89
(k 5 9 0x50488a9aababf4b24af34d4bea3a4764ac396f84c8d2b)
(k 7 15 0xd5424b50f341ae448d0ea58c6738a794e663565634cd513329bcd1e56d574f54f4ad4b39d3b19c8f41aac1e74d2221d66779a1c265e67f39c69a668f55a4219c19d3ef339c69a3d729b1099d88f15f88a3a60a6d4f4ae66b992b41a46c70d59da4abb888a3b412af2513692c24b591841a4aab0de3eae5e6202ab4752518eb91cc489bc39a7e665dc294f9398c62d98255ccd6f073b7bcd1eb7)))))
(k 6 13 0x276bd354cd14a669c275a3678c94929571cab70eed5306462dcd53060a416764ee362be22b924b0916e6ab0c759ca9aa0a41535618cda9a12b3)))))))
(br 121
(br 91
(br 141
(k 4 7 0xb9a3d132ada714f5287f8987fabacd33)
(br 89
(k 5 10 0x1e4adaacce418898acfe47ded971133f9be9d93e4318a4a45cb46765b)
(br 183
(k 6 12 0x66be4a5454438735591e5fd3a789be2d4e29b1498eba456ce60e6c5222df19ad14dae45c91d4ed8aa79e28305b1cc96d3d9aa89ca4cc8cc55c264c7356e76cb)
(br 148
(k 6 10 0xcd39453e629c99e2d6719f973a689b276b71d2d60da8326ccb2a523abd04a789e9f51d2d58a6f93165da2f9)
(k 7 16 0x22acd4144ec74668914db442b59a5291e9183699d36cb0a58eba49e9d2af44c4788d2ad571bcaf4fd3bad853cb68f2749f65ae61f4a9153253b4df4184899a6707368d6468c0c1beb2af0cedf4d939139afc8c57ce73b17b988ba9ce7269d6c456629ed5c4c6af03c58ab89ae44cd15494b574a3223af923b2333d312b6a7c944ed5f156595913692d44accfda2f1)))))
(br 157
(k 0 0 0x0)
(br 67
(k 7 20 0x529cc88aed192cd0326c4d891cd5a23e49fc458acd11a2eec5889676a9f25b6b25295b91a9aa89418c933d393f9a94f264d1abcc4464f9267114d45ad5d8ae12b660bac9a8e10cdbbd3d131c357719d68c9137496a64abc11ec55d8a62d53650906df1725999acf)
(k 7 17 0xd12cd3d8e8cb70a6232de222b6b718d169a6c2cd36eb15b74889ad5966a9668d89eb35c6af33c8305dd3d3934e46669c2759235799e819be282b31aa4e5a29f272cf2beb62cc8e972414cd68966708d126d8a9f11d68b3c2736b7499a70a6a59abeae48caf4948f7184e9e29f33ce92bc48ce61731d57b8e6677))))
(br 117
(br 115
(k 6 17 0xc511e7695b4ecc56f8f9609aa406164062226e4a26e7eb32729f91195a763db4c4fc8c57d1ec32b76b139a0abf131871b)
(br 59
(br 165
(k 5 11 0xaba0c4c49babc8cb5aaf73326b34ad3d21659e0d8f0df628d585b1f97)
(k 7 22 0x33c0ad3617273324bb2ac3da0d3e29886ab4c1354ab2ed5e183355f909628c56fc8d6b29a6297243692749a220e8223cdf9cc0c5793e9c9da85b4c92acc42da71b12d494d33568240673132e689cf4918b3bfaa2479be3e50137eaf2b2629c869a7c6f6bd7f33d9fc1867c79beb59418992942ee621a78a273927289d0486caeef5b))
(br 67
(k 7 29 0x40c889d2f1354c34a425286ade80b26bf33cf127c3b0675f95abf99e9b91878a1b23b9b1621a5597b4fc8f064789aa0ed627e164a55e28292afcaf89929619ab571e26aa1a29acc404b31671333eae748bf1b10348c59c4eae2face62d7ca68d555d66899a35ceef5b27a23d5624ad17893d496524f61a6ad2d3b)
(k 5 11 0x3c6269b02747acca68e9253134acd32ba36bf23655b462fda6b59113a6463a606609aa9f202cf))))
(br 113
(k 7 17 0xa9a27254ad154451b21a8e9572fd3314a66b1c4db9c63a5273ab51d2629fa3e4a48d1d456224d44954a4a66357176e7436365dd310af91b1d96f10e73d8c539d198e91555d77899824951598ba4a0a3ae510e42e9a96a469f93f638a542dce59c2470a622ef135face8e98f03)
(br 101
(br 99
(k 7 20 0xab0a60714f8ae17be4e93c6663c64a10c749f278a1333338536fa6c5b0863948d136f93c6662bcfa087234c9be39457bc4a6186127b23ca084d8c22bdcb4d12d392631137df2475d24c5e2730e93c536559be158b6630f14c8f174870c04f13364a3361227cb63c5be832461374d23b393557f7c9d30308d504f940d36138b713)
(br 111
(k 0 0 0x0)
(br 179
(k 3 3 0x26caf15313)
(br 195
(k 4 6 0x26c7c97f1329281c8c84cad1b)
(br 91
(br 157
(k 4 8 0x1053c4545d323296832cce134e91b955b)
(br 137
(k 6 14 0x355f28a87f8e87f829214555e4da02326f9919c23449b74d5c19ed7331f2829259194a74a0296a674f)
(k 7 18 0x444578579cd6f0bc5b089a690a8e9bd564791d86847d7e36f911d4260ae90e24c53a4899a8dbc44f8f164cfe5590907f55a1af924a9cbc55e5bc1e243ababea7e4c7cd2d37231f29485b789564da0c544e13955f3991d3e666918ab99d4b4dc0c0e74f236a5c251d48df213acd78acc95a664d89e9cb4b4b4abc8c55ce69ccac82ccd110c5a6957968d266c6c25c35f28c83fb9606c3)))
(k 5 8 0x3c4788e15799f930e64dc0c85a02b346c7c89ebe51546d5f13))))))
(br 129
(k 7 17 0x272c1484ab9494a57eb399e293259fc4c4a53f5b99e998779cb445b8cd2273959d4f16ac114ad5628f66f8c322b3912adf68be4ab9314e58a4ce1ae146462935899c2669a298c048e83bb44439a2bf33c9f31c9cc353526301929016abc42e60216e2d582c58e8c555dc255e9e405aa8c89ed5e2667b9464d8221e4647a7e4158e17a50652639e32524494b9515989333b5294c4e54353945626e9)
(br 98
(br 116
(k 6 11 0x2e4a6a4a9dc8c506631113d7389b2474f5c8b7176c148c92a24b8c56265f8d1157a9d0452ca63b0526253e0b0b24616f3f16e48a94c72dac148e0b09)
(br 124
(br 99
(k 5 10 0x137134c42996e295aa4ce364c622994748e9aa8d9527d1138dc2523)
(k 7 15 0xd5153479571108747ce4a9dac505671b5fc3f85da2a872a56b48e262b5c23063a6188db3443647094758b3848db0c8e99d3f570bf4c96a1c5014e94220d0d6694a22b414cd397091b27a6ab0cab334a5989494353d27b11849292df2329b534ce3a4a49eb54ab5ad3110647ce51b4ce262ad0126255a3a9c91d88a127344d36b70cd3394a4a50d5b867608ab88aa62768f1de36e7))
(k 7 28 0x59c14c156d3f1732116d82cb45ae27151ab31525234a53d141988b91516fc4cbb82a2b250d537e6a96a4a53d8698ce51b20a61a7b1112598a364ca26e5172a7987192764960a8da4672c3430e22bf26695aa6868a591a3682a5277292ada7e8aa5288b342f66a96a0aae9ca669870b1aa56d3f92c744fd5c5fa22137155bb8509)))
(br 124
(br 104
(k 6 12 0x15f17f134d50b30c6790e44dceab8b5469354a50d57c59ced825051d4548ead56e4c6173916e9daa25461256e6226cb78eb7c3356e7693986a6a4d4b727dcf1b27a5ba164ed319aa024d63711)
(k 7 18 0x37c43a273526c4e99a54e3a4f61289adc5bb9d3b08326ca948c5bc550d6686f579321f49946e262eccd70866ce482d053519a6fcc49927313598df9dc0421d2a2de964d6925263663a760ad6fb842a5be2629d5bb0cc14ee02182a0d5d3113c9b2bcbb2a5514ed3516cc716f1b89843b0e22bf))
(br 112
(k 6 21 0x24a2dd154c4c72f57e4ebc4cf1239aa2a90a5296a770d0bf78c6cc11734d3948dc64a6c25394450b076c4d0d789a666a5a9a9caad0a15349d23ca55b8bf2de362a62216ebd12392afccf5693301)
(br 120
(br 141
(k 6 13 0xb344c1a2cd19f3b5997e2eeb34e62698a66b7227874d439a9e3197e2833f899016793598d5c89a62e7)
(br 136
(k 4 8 0x4753317a355258eaa257ba49dacccd)
(br 157
(k 6 13 0x2dd0d13f82a2a33ba459b5474847b9d66df33c455bebf246af22659a6647e1c27eb716f2333dd259e5c9c8aec542dc75d29a87d869da5ad7ec7)
(br 102
(k 5 11 0x11d5bb450d4d5010ce0ceb74d55568ada1461a3e90580c94d5)
(br 152
(k 5 12 0xad688a5253136f9aa17a5ba95d31d0bf3552933d838e99255d3fa0c94a0c048ec5459a4735)
(k 7 15 0x1351da5baa258c95192173912591ba4a88b748e4a858ad2a3259c839d4d1518c2f683237493d8c95152e1a1bf539a856b449fba4d527ebf0d1a8c96671d28216e476a2546db412475d92a1a4964224b3f546921d35b48e522ef251bf572473f2f6d59e9232daa8c748eca491cf5213555540457c36720dfa0dad0d4f52514b399985bb44d5252e94cebf13))))))
(br 128
(br 116
(k 6 15 0x29498a9e5053f92a724c65a8992d86c8d5d2bc4c5256a92572c2d152824cd4189c1492a2a45572a89be8295f112664f87d6a9be84923a0aa643460c55cf3b)
(k 7 15 0x10a5056e30d8250636b90d5a68ad889259aa37310a7a6323a6ad64c91e8693f92a370917291a228daa73b18eabc4c989554d50d5c93309b2dd734f45463ab69fabe55a668acc4acc264a3449dc55311732515a8ab550d9c85ccc472b0e22e70d55c94189986829399da124d61adf))
(br 86
(k 2 2 0x246b9)
(br 116
(br 152
(k 0 0 0x0)
(br 133
(k 4 7 0x48d3f29f294852b5cd39)
(br 140
(k 3 4 0x15b12b4d33d2d)
(br 130
(br 157
(k 6 12 0x2e484b54a4c749fd049f10dcbb04ed56c4f93637e465589b20d825262ac7246999134544fc8d8e8709b89abe34d82919bf871419f88360a1a9ea2ae7)
(k 7 12 0xb8ccca53045bc8ca989faf863d4d334db062df335b8fe22533136c133c73a95a6137334ae47090adadc9b43666aba922e3592b74955c63d9e469482bc9b698d154d5c9fa82c7a9c74ae8cf1de921a32d23b495467e949514b45bcfd5d14f60ca463cce8313))
(k 5 10 0x16a6ad351d266c116ea495f5c92aa511acf25b134fca6a5b23)))))
(br 114
(k 4 9 0x10513ba6c3519282bf4c5114950b)
(br 133
(k 5 12 0x3548e8a7acc43b0d2334c9cc75da849bed131d31)
(k 7 23 0x13d46d6d2364a5415badab91132d56eb392a535a663afd111112b62ce228ab9caf33da21db256095b62c53e263466690a47252756e34511226c1226b7b5909b7859a26b71829ea76a5a7ee75263616f4f11b5bc4ccfab98eb68c18684a62725485114253b31d7e182b96a949a68b743426cb34d5a2e731dbf051252956b30c55b053f2271b689aa88d446fa1a8d94b19))))))))))))))))
(br 113
(br 67
(br 141
(k 7 17 0x27cc32bd095fc3c51e23e128b9095f84fcc4ac89f98a3c98aff162c6aca1325434e95b459982bdcf6ff5707899b413964a41642888e594a12525179cae248c919e6c72e37725b1718ef74e4f11c32142e6269c88ddd232fd179e91718f314e61b4f2928499a91ade4c491d2491c34bfa79cf332521ee0a86a6b13)
(br 145
(br 175
(k 5 14 0x44c528bb97d5b59c774341f6395b7b9664c54f4faae53e267b)
(br 123
(k 5 9 0x59c94566835b073abcc498dbd3d16cbfccc5998b53)
(br 121
(k 6 9 0x62d0496d3ce54d4ad9721fb4f63a265995b3952f311fa3f69e8ba273d1414e44fcceeec3afe9aa2f25)
(br 171
(k 7 19 0x14f0c384ab292884bf515564b32b5259a89ad3e5b01283292033926a5e99a2cec1c044d97f5b495fa08aa7bf613311554e4aac252d565252e34f4c5fa739cb131c2212fd3366b0d25a9ca2a39d247289f7e97ea4a1a858fd84ba49aa27052629c9351333119ce19293174a22f1)
(k 7 16 0x99ddc0ff774cea6bd8e142513396b6a7abc53d86e7113135a7e4d2912f3d15d80cc5fa4345a6ceaed3e9a2634f8887e98e5a7274f92a7253ce1bf8fd222405fa86d9c5fdfe6639eb67b0bfd56a64f53344d4db39d2989662f90944eb667)))))
(br 139
(k 6 15 0x4f4cd4248d5ad0d3fc62aa2546be495c33111f2d4a431662529829e9aa5d966f32621fc0c98a4b0b30c296feaf88f5d96b73ace4b9c22128f11b7f6396b23d7e5fd8733)
(br 171
(k 3 5 0x3055b272ff3cd77)
(br 153
(br 121
(k 5 10 0x4b4529ee728e18a89f9ac9484c64506ce949ee96a4aa6911a7cc4ff)
(k 7 18 0x8f0f792a2b7f0f75b1fa0f7259a925829258895b94c24ad8c11fb5b4564a8c91949622e1222202cd8a9d257e4a50a5359097829aa56a1a9e9059caa270a4a8c9825ac8abf5259a9494e6531311e26a7b80a1a11ea5534c30f6e12eec10fc60b9c2251f11929258990d304e944e534f1677e8a0d9cc7425a768d394954d11f4f888fd31d4f2e4f794cc44f513739eeff))
(k 4 7 0x10556c60bfc60a73351e7292eeadc843d9d297))))))
(br 95
(br 129
(k 6 12 0x25f171313ba664f62e8cbfc85b1c16b8bcc4ff31c9f978ff99826b6b988fe9ec5e9eb90ee3e92f13117488674bd733f)
(br 127
(k 7 22 0x852d4218b72b2bc2bd127354c22b3144d4948501386b661a1a2274127c73b5ae6406c62b88ba995d9a9775753d33153113632b76b69d4f1fa7b9589a9fb2b29b1544ce1998b1cd616b98fdaba5c5366259d822252e2a3310d539caeb64a6f62934fb5ae607395a3ec68a88f29298dad8f99872cc6af17)
(br 139
(k 6 10 0x4243f88322d52858732e515196a961a322632511b0525f0d455c2156d526ae5386130111b21aad2c497708ad455721848dc94972e58646622f1)
(br 97
(k 7 14 0x2cc2cd527d3145989f2a51b988bd70a270120309414ac897cae6241626f113a6aa26999334d6225dc13ccc99d4d0b11f3f212b8895bba16a9cac2ba471314d9892b53d134ad5c54935989622c61a4f9a43d9fc9fc65fa11d7ea75152aeb5445e297)
(br 75
(k 6 12 0x98bf41ce56132a12c44ad62599cdfa246030923a1d2a4a1a8cc24cb7e8995350b3a493809e2af0737e89abf61a5a98a828fd2b6028cb8415d350fb1d03d05bb93a1f95e0af23aba5313)
(br 171
(k 6 14 0xad4550d0bd70cd51108f1ddc2356270139419c3b8e72f48c57ddc95a7c298fa57708494cf2f25e3bd0626fd11333a829fc14e92ba0b148cc539a2660e043bd753f7e92353457b851b80867b7c254f)
(k 7 12 0x3c4c12cc978a14492f91909599cc4bce64bd7678abc102b94650b24a5eb86028e874af489ab5e213341414435315883ea3d526093148d42e1256731e2918bd2662a60abdfa14239a7e6095efd1cb0127612c7)))))))
(br 139
(br 127
(k 7 14 0x1dc628f355c66ac660d04d229ef32b7338e8852f4cd469628f0d214ae9163114794fab91979a5cb907e23933192589cc0655a5320dab116ab1824b9e6bda7e5b29f032b75747aec959114cc52d8d1ebdae67ba7eabb0c0ac731622dd7cc15ae56b988b1ceb64c606aba2acb)
(br 85
(k 6 15 0x47a9414a73a3e662c6cd4244f10c6f9592d8b67c08b62a94912ed1e294ff4f48c3355705b11a947fa79e6338ee9723215a6292a972cd4a3c511404cb3cd9a5f266256673fa46a78de56846659e6b9)
(br 59
(k 4 7 0x25c47a124ad2e8eacce10e6bb)
(br 75
(k 6 16 0x4142cdef112b4e52221ce6653656cb0e76b31d0b55c4c4a103795a3d866390a5351131d5219acb568cd5650959c0459ba474bc470a3b031e2808d561a66bb2b665b16b3a7aab85f598c78c976f3)
(br 63
(k 5 9 0x3dc7b9e2315271b2c72b2368f42c495863251e285823c5e6b32cebb)
(br 89
(k 5 13 0x649258c98acd2b71d2230939c95c2c464e6c31bcb910cbb)
(k 7 19 0x1ca197310aec52154a394c5415421e3311e31d4355a4e82c582548a94494a8299327a074f0fc674bc1788da79cc4cb0d2658c2e55a53d422593a61ac68b41b1c6098a2f4e553c8aa34c51e24951554a1a5096262982e1135415255495a29562cd16379a0a85906294e1a7963978a599c750963873a0aa52c4e519d868f10679844a844b2c51ebb)))))))
(br 141
(br 89
(k 6 11 0x30c7e9e2af0cd399572bf313fade4ad3e27d1e8e91d23a619fc0723e9ef7039d8d3e47873bb88f57a128e9dc6f)
(br 167
(k 6 15 0x4c4a523cf311e86982af1263f50527f7f444b92628d3159a458e9292fd5d882b86721fa8d2852548d52c7131bbd5d0b)
(br 159
(k 6 11 0x8947a4674abc431ec1751e33454bf4f32f926405255795554466c25734052f20b338988f2a586c72aaa491dac93d95a168c97798a12e7)
(br 171
(k 6 15 0x7b9313051ec3262bb077b181bd8e4ab4ad668a8284931c597316a2ecb5529dc670ece64c48f61a469f256bb8cd19b0938497c05712ab493a54a4964660abc3f91f13)
(k 7 21 0x131282c7232f729a19aa512fa6b1d09959ce2a2a6cad975266230d83630fd9aa2260a0a13197bf51131498cd5253950d3053914b053a58e2ee127989acc50d7bd7c989827b87b30c80c4d6329a9ca2d8e1ee8f6596b39d7657d513a53d52473d5458f2f4d176c1578afddcc34fccc5283be2d3e5d9976f04f97d4d2bd332ed0918f975febf23)))))
(br 59
(br 89
(k 6 14 0x4f4afacef3131399094b95ed5977572c63e96a1fb67223355244b1ed2526b571faf784880a7cf717e622e5cf2b24a80992379e613e791a2a1203671bc7eb9e628e96a4c6172f)
(br 145
(k 7 17 0x2eef332d010f1adc4d530b95ea6c44d16bb14a5a8a5558ce2d596639330ce1bd0915a02118c6ab31d361bcf30fcbe39a5cab9967f2aa869427996a40497d7c7ecd4aba5d3d1e2c7898c7167809425aa5cbb849351e73d2ab254363aaf12f1729b4ad8e3cd1d57bdc2747f5c9923dd6a559575d92e25cbe2e4bb57879ccc99a6a5acf50d4963a9f0fd97afee7)
(br 151
(k 7 20 0x730c922ca132d4a3f5126287ea2d825dd721cb6311f1d334bd224b914d8b3d91d13158972732747ec4d261fac1116b94db1cff1fcb50cd2f4b5398bd458734e44cb34aac94d12f4b51fa92bc47fba54a4350160abc4594a284f33c44cecea557a065aaec649035c9a22e4b5528b519cf6449961cd5e23b4d0e7311ec5f5da7c2f54a3d8fd4d8935c8735d9fee7)
(br 171
(k 6 14 0x398fd32d4a3d9129f23cbd2acc12129724a5e96a6a8b54b8fa524a5544ab8497225d82af15ebb32713)
(br 169
(k 6 9 0x58c338b96393e9b2fe57d1e414ce92abcff15627cab2592e1edfe59d5e4248f5dcac5d8bb478f67fad713)
(br 153
(br 127
(k 4 7 0x15e890ce57a02afbdd2d1113f42aa3d56e7)
(k 7 16 0x9b31eaf8fd414f3bbaac7eac474ad4a11393daec730a6d8d4a37853509254e8cd4251e2952e25d763a6262f536c70de3058e47bdc7991da69762cecb232f33a4bb528f708d7eaed636087ed7c5646f7e8a58095f7bb2c8cbcd2e2b24f63a63a4a70ddcceaf196798fd2941f66231632a4bcecec38b9314b53252b7b92b92a7c3352b2b692c753dbb9112aec649626e7))
(k 7 15 0xa5258a539a26508589cd26c720c7f2d43d977659fe9711e658d532d723556a9f1c2668cbad93e258749ab672aac75288f18c84b2cf763d1327c6f4b831a5d82af14d4e525bbb0e0cd57a64552e6ce3f4989c232d5e25a6509097659056aabeb5496c6ab0a0abd4d4e47bb398e445e25aa4a56dcebb)))))))
(br 75
(br 121
(k 7 20 0x9b23b675dc7f96d55ec641cc4345fa5063a45b46bc8cb15a733545f98c8c3788d1a37f11537dccff48448d1b770dc84b946156d3d9faded193faf93f22daf2837f4f6af132cf6b4643e868a6ccd2cf358e95b91a5a1cc712b6ff2ee5f0be9b2ee283151d6cecb1418ad26623f459ea2aac74b3ca48acd4c74463333)
(br 145
(br 123
(k 4 8 0xbfd65090f7314ad5b2acaf)
(br 99
(k 5 10 0x40480a555b0cd44d5a99a1226de2829d218552cb)
(br 47
(k 5 14 0x5fc7e8ad0afa7bf4ab4e55b22c98ccc2ae62c5434e965ddd4d)
(br 115
(k 5 11 0x1011fa9498ac30f69f44c3aa6c632bc424e6b31097eb2e67)
(br 171
(k 7 20 0x504a7ab609f4f6594189cc432c99295156195a1c2a118d7629ec344d826489ab0daa30d9a565a230d67011fa9ac346096622c7314d80a94c52ac98acdfb0916753e02bc98a9ca930b0cb80c1429f014c5fa15e4365a22f129e809e2829768689126e26e9)
(br 51
(k 6 13 0x13d15f0113e0bc9b57a167089b5496a7d1fa61cc4b3996e90de84a3ab30af1f9664f91c32eceadaff97)
(k 7 18 0xbbbf41f88c0f4457f09520dfb1302f136a52a4898ed97176837e9018891178b0c9f0e14c60262a125dc16ecea91c252ab4adaac1197705d0d0fcb62b93655abc2bcb62b8fe378bc9edfc4d69f977e90930c3f6de78ad23f67b4f193a7cad5ba684daaca92d4f17494f1fb414f5498995f1317e8ab809d36744e72cb)))))))
(br 153
(br 99
(k 4 4 0x10130482a3ae929e98a1311)
(br 115
(k 6 11 0xc5071958fcbe2becf6b4f54f05dbf45e749ec7e8579c5824e889629e264838bf58637a3c19d5666992618f713)
(br 123
(k 6 13 0x11eaf1352893584b2c7e95f65b472d0a2c314f86ca4e10a26a8cb9e9c27ec7456e3b1927a8cc4432d39444a3310ce9f)
(k 7 18 0x19b2b3f50d1397ed3c2ef357ec25033a4a49674e66a588236ce60ab69fbf42dba68264c4ce113d2bea9cd5fa32dd2c7cb531464a894126b51564bbcc482d3ce1555fa2ad05435557487ecc69a3f73643567c7862ba67a2cefda9c747e9864f69e44a3270a3a3f66253d8a59e124ae0a47606425d23a51978c44af8c2a78c3a995e4c622b489b2bf1eb1993290ab2f89b1fad5aac9ea56af47828a3cf6ff))))
(br 159
(br 137
(k 5 10 0x2bcc311f5f19a13afd61ddcbb0dec73252118e7fba48a8c53a60b57)
(k 7 14 0xc723aff0cee70c747d7d8f07b73dfc4a5fa325fe908fd7ba0b6b1ce262fd94a424fa5a82a0357098ca5fabbac67b8f784a021facd1fae9828b6d94f72ed3d10947d7d290672fb9dff2b1867f9d20c1a4ab659bf4e90c37ece662304c7808c13a6330b13d5b51e73ad67b8b9ca44a6128ecf6fe4f6aa3deb64e4fda78a7a3c3369f2180d4c3f63a7089f17c60aec9b98a0303))
(br 129
(k 1 1 0xc1)
(br 149
(br 123
(k 5 12 0x3159a60b1e26a5157922379414a612cb0b684aac33acc9f)
(br 127
(k 5 9 0x2bcab0c3398bb96d561825b5da3c5d8c3086ee37876859ec5da7c6189f42c6f2aeee67)
(br 137
(k 5 10 0x3a4af979276829e8fd9cc153130482ca4828af30d4f042a55adfb35)
(br 132
(k 6 12 0x14157d0b196554e92b731466825fe6a2bc4562e7aa493d27aa4cd444c44a4c2eee4a4bfcd50b0439ad24ababbf44b4bbd5e6a7495701)
(k 7 21 0x4d4a6c04a4a6a4d65290a1a3c4fd20a7d1faa54e90129afd56e5aa8866852b0d2a5356a164fa434d2ad9cc39accab2d6930fa5b1bd5e2ee737283daed834f1e33d15757a22529aaa895a26ac3504c739c7f217112acad8091172983590d59a93588a728595f6690b26485ace59b1e59eaeaf8763796229576c32528895733b35fa3f4cd1faad13aa54e5e331216e9)))))
(k 6 10 0x15b3fdd2405972d5dc86a0a545e24b603391779ccf457857c165a9ebf41c2fd39d829093294a0b35)))))))
(br 171
(br 137
(k 5 9 0x7f9fc78c8d214ac4332cbd8e2449265289b1fa32d366753c864552345abcbb)
(br 51
(br 145
(k 5 9 0x11673b0d2b3a4b332c9899a5649a9fb314aecebba7c92a561ccfd3ce1226dc2af)
(k 7 15 0x23ce939c9488f7fa1613f3129aff3f5292f4e711a6696a78a4aaf97d6c4959723d3e65c0c59c97cc4ab4fa526585e4bd5eb5bcc29b679ead2709639284267a8f58e7f53129479c285a077f059bf59a555c2849567489a91c659868d15ab52ad3e0e68925eb34b46d0e646a7cab304834785ad8c30dfb317384b27c4f9cdef2b))
(br 71
(k 6 14 0x58cf711629b317b9c35b0669fec6598ab0b315abc237b93e27866a7caf11566aa230e62e73a4cb39cacad8b3b19173f5ecbb42d03)
(br 87
(k 6 11 0x1013fc5de6a5643f53dcf2b12b80873ace4aaaa1a708a49ce9f230e6cb3cc3f47ec3501b3abe7b9c32f)
(k 7 21 0x2ec39accab0ec73a6d4f57c425ce3de463f5860fd989ccab116bb40e9e9f3cc98cbc1ed363dc548e74daaa41967231cd6342d4f4ad8630d7648cbb4ad5f4f91c4f898a469fa79364f0b3bdd3f4ad0b6194226d56a79e69784dc8d3e5725297a5a85986a9bfc23b2c53d563fdce498bc9492591a1a959964adcf7f)))))
(br 123
(br 145
(k 7 15 0x2a21529fad8feb9ade3cd39af95f4d65f3121223b5b264c198d242ccbe2cc9f426be1f4b39fc941172f3f9e641b262b73115ab930d0526b1d4f9573d1094fcac25f1d2f9c2b3a56a9a12af12f578979fc55cfd33928af1f49ac767a1667f9587d2cccf7f)
(br 149
(k 7 16 0x2d42947b5891260a3c4fd1e24c7d5295a60897a64c14e46f4ce62418c184972c700deee5b5ac6718d1e1225c99acb5fc2f294426c68f3faac9796723e9a848285960fd1e979cc1451e630dcab1fc47a4d4a5c91960abc47a5e60b1e1a52f579ce5cacca89523fc2cd1f41292b3cd4b3d4c0f0cdbb97c2fdadfa2ceff385319c89aa3caf2e4e79288f2658f62d8711f635ac17ce6e154e5e2bcfe9f)
(br 153
(k 7 14 0x80a1a2e6628487e618b92b42f9e5392ff2f2a497a8536c727e4754a4d8b165865dde6231e127fa3c29ea523aff26d1eab0b6c958a8093f58e624be1ad193123a97ab4ada62b168cab47925c3b1e23a734b4ab07b228e286a6c5c94cc3b3a7c8ca3a8690da693d1fa79c652527d4aaf272235362187fa3d5623d5ec1)
(k 7 16 0x5053d1364c55d4855919792d25af1273d17598d9d7f5aec73f62c5ae3a27cf323d364958fb19397f88f29424a8ea3ce621ac60f68f24a4f434b94db1c4c9c21e4e62d4f65e5365361a31cc516256d2458c351e9f24a869829e94aaf0cd4f8a547949579ce1ce3ab397d6c5785e22d1e23a8cdfd5b9facf532d63788f31eb631ea6599874f))))
(br 51
(br 179
(k 6 11 0x24c9f48c49abc499c244d5e9915a3f4e998a6c0e69f2269b40d05a09f47887eab6261e2ad4d8569732f39a2c3a60a2a4ad7889f2bde626e07332025cb0c3999a203235798309)
(br 99
(br 145
(k 4 9 0x197bbd552b5cd2f13365d6c2fdbc929d353)
(br 151
(k 6 12 0xadaf4ad394c51270313ef30991f55226d0b5688d3c55e3c5864058258a3c8989b2a4b14787eb9cfa2361622a56a3de2253137498a26c89818f77f)
(k 7 14 0x26c9891f774650911cb7dfc8ac4c47abcbfa9a3cc8f4ce265dee6b597f85cfc3c492c166685ae681d8ca6a1282a5241437bf53913ef323c4ddad0b9fd6c4dab6133552aa8f314b92fee92b4c1213019f8fd5fc92c14f111e275311e8a9639f9825deb60b68f898e16293f748c34cc7ecfe62336132b)))
(k 7 18 0x7f8fd98d8c64c9b5ed63ad8ff58e5681ae62bd6b42d2b40efe2739325725425035cc8e61cfc27ecd1d3093fefe30d1f530b7135bc1cd5e244af5585c97c893250911d3e4c4f7330b1a6cfe4783f57a74c544dcfc7fb055e5656681cbc4d986989667493f23)))
(br 43
(br 71
(k 4 7 0x9f4f1338a94f60abc99b0c9b2c72f)
(br 79
(k 5 8 0x1d43f6ce3f29e22d2b9188b99b2c4fce2b18a999a32f340c336828eaa640666b5a4b2f)
(br 85
(k 2 2 0x27e53)
(br 63
(k 4 7 0x9faec9fc8d0b44c29d4c2f913579263f5372f)
(k 7 17 0xc30a7bf44c5fb0b44e7e8893f53c52a2e462b47e8a69395845c8c54a272b658b39f42b6ce5fd137ea5a386028b17a78a4c17aee5e5348ecfc78d44c14b4e515a658bd386028b0f6c315ae71d2bb426660fa314ad509228b0a99fa4de64bc92a66a7a6c6f20cbb81b1c3dbfc32d1a1f54a44c79ccd5314b2f14d161d289304a5498a0cbd4f425254cd3622c3f57a4a526531fe1c62a449823f54a91cbdceaf)))))
(br 191
(br 127
(k 4 6 0xe68f256ab14a60831a3c9b1ce5eaf)
(br 145
(k 4 8 0x7f2ec532cc6a8c34251d53dfabda16af)
(br 63
(k 5 12 0x52abc7e92b23eb2c32ac4d60292a4294a0a55a07134744959a55a033f24b09)
(br 179
(k 7 16 0xbb23c22dc26197758e66a985d8e1424e68f959199f83e12f4583898c565d92f29aa6959774fcb68f06f9fa4e264188c98d36c71864789c898898e7ae9a25ad6c22e276b97af639ec682863c4ccd1ceb9132e10df0995837b9c9b3851d426a656de62850523af326e66af)
(br 87
(k 7 17 0x136e71ce735549318c17d1639aee0dee7958aba994c305ce264174a248b0ccd2ac15c4c63187092ee5618ca98fc8d9fa3c294e689b2c57e2a4d4c752831e3b5b4ac1fc4dfa39e1a1428fa689aa7f13534cd808aca3c0bc046f7082da3e1618eef2f06f9f96397bcc4bcc14551180852c65e733)
(k 7 16 0x27ec744c61889305152747b27218a279fabe296665f63a068b0c163a2a4496a568be931ce9b0a11c2898794d97d8e41a56455263f25639acc53d2f4d9764f2ac978b6166aca2ac339a1681a12ad8739e239dfa3f582202fd5098a6591a79a94788fd6094247450bf4e552ac45299a86922959d28084db2626ad13f5095a8aaec52892b867e496a2898994eaa58e8f))))))
(br 63
(k 7 19 0x1faeece0ccbe49cad6340d0b0a75344c9b0c11422f535298776726a5f2e55e1786f4990a30c2f87e17d5e1da64e9214734d8284a614e6a428af1dd9cad97d7617e072f08e14a892645aa54488e6a15d9261d9234d9ec3fe5627e53b5a06a9a469f2ac58e5e1fa5662b2b22b5342d5b22ac126d5e3456355a128f)
(br 39
(k 7 17 0x1932bf6b4544756cab14f3dccd530c11fe89ccc60cad5685992295862bec359a3c529672f48c4d9960e17ed3c53de3250bb7ec2447b0e560c3a8bc6664c6064948324d19798e98989997d870bc9344d53c78c33172b14d131f879d6c788fa44e664cd868f97b1c27cb3a7848cad2253e89926619834f63a5e6f03aa7c4fdacaba78829ecbe17a5f3f)
(br 99
(br 129
(k 5 10 0x29a53d134789d4fccd631312c725475333271311b15479766bd3f2f)
(br 151
(br 215
(k 6 15 0x26c8b2027b20247234f318654d9244dce3c95318631a84797e8c34690130e165a414ed22dcfc1b4e4aca0289a2d5119a4b1e40fa35117896711d6362c8cccde68f)
(br 23
(k 5 11 0xb12b4bb1525d95a608c1295fa306c6384c3859d22268d2c5e68f0e69b)
(br 35
(k 6 13 0xad0ad78c5458de298a27252c689cb49aa331d29a386030d226e9314e512580c2cbbae6c59414cece9188b23e26f3)
(k 7 18 0x1e2319013f50d475193a437bcce6af42c14cde609e645996931ecbb0535786f6188b65ac69f1231f83f318f661a6c58dfa334b65d9ca8ea2628289bf4e53151d508c3495924ac2dc4d1a58d0144d1d7395d24b4d8695926e6644c8d74898a4afd2b4c5444e54551985891122ad9c45d0e3632b33347425c4c79116c90ba4fe265b2630b26661a35117888b0c75b2b33358de68f))))
(br 121
(k 6 11 0x64e9e9f15da7a2c9a9418ea5a90a728acfc314fa53e5aac89f8a91554ccc2992a20eb612b4f56c594f7639f84fb84a932667251675dd8f424c3c9437dcc41d6e7e4fc919bcc1a7c4c4f94a2955f19)
(br 145
(k 6 11 0x30c7e95a8b2669b30453c6f7389b1fb1e2de4c3d84d8574f5bc632735fc99314050915d80d3d134594f2bcb64150120a9b27437abe66cb)
(br 101
(k 5 12 0x1bc548cd4494a8a98253d727486f2666224e260e6fd84cac379d22b4a92c5e333)
(br 61
(k 7 20 0x2e68f25280d3c23d019291d74a126086f7eac6c7d6c78847d6dfaa6a0a8cc2c11f25548de4e9255892219a8f5289d2a586406b24d5419884ab85594c672202cd8887eb355a445721768f849824c5d32b0c94d42a51f05424e72e64a72ace1373188878a6dd24658333)
(k 7 18 0x39caf04e2fa2c9321624e562be669f131af911b398b2bc2f9bc56cbe9f395639f92589926444af0e69395aa63f24a9a949494af92b98ca5fa494fd5363a0a0cc5fa8995b2b22dce6088ebf5d226afd8693f306121931d4d6664aca78a6b84af9590999a625693f89cd6024ac61953252ec84ba474c550d829314552519a98ccce93c5094162229a732137714198a128ccfce75be168f)))))))
(br 71
(k 7 16 0x7fb04b129e85163092cd0b03096d569786096d264ad332598644d3616cb34cca6182669339a93615987152cc9d5ccc6af1fe4e5823247122b536182bce2097772d8a7333155685a2c3f54a58a223f52f4949999b1557a16051565872b59936730a5264cd99ac7030b1959669f)
(k 7 20 0x17ca791553ce681891ae49fa6a7ea46bb2b4f6315069f44c6310329e2fdac834fa4689a2c39a4c3da6c458f6c30de5dacc6196c5daac1d94f4fcbe17a563f42c8de509c5210bca659d2b39abc0fd17d1d65d7a26d9a61c544d9e280cfc4c97aa51fa4cc8c4a85f45b055e07e37abc7b54c2f5d857b0d6681b5f2f))))))))))))))))
(br 137
(br 101
(br 103
(k 6 15 0x15b0d3a4ab4acf34744b9e68184babca484dc3672f912ea8bf44bc0cb9999494be4609786be49ac059995d9caf9fa79adc9cbfd1b12f3b)
(br 91
(k 7 15 0x1dc7ca534f46d6b4ac48de33b40c9e9732feae4a4f3059e4c86798ec8f2ae9e29ef1086459664b9565fe5e763e470eacb35765e9595f272f94ecbbcc6363a6067f21a78a524a65e709417e9512a2a49c5f23c4a0be44bdf33daf941c79159d8a53e69f33)
(br 99
(k 7 16 0x5044e453458465f8234b95637d3c6346c5fcc611cec22ee65fa828c845dce7695a363fcc1182772fc9723c6f23694be69e9307c95e6a3e6528282fa2c932ac8f9da061169797dbc97951504a7c753b2252f465d27089ca6c0ef3938ab59746d4f7c931455e33309688b3166b4f26caa9573b4952f524af23)
(k 7 15 0xc32469dafd034e4498b31677f9669e9e34f1672b6fa36918f115ae1256fd48d7e771ab3f87f8d9352ce979168d85791982309fc332cceeaf1fa60810d9af91f2612e4e55791733183123b78fd78d3d0d08bb7cec2b5172f0872b2b861ad43c586a905b61acca7aacfe55c574042b9173b2df4f4ac97aae3b2ad263c45acbe0616f7caad2f2a21d91d74c3482ca49891d9ca5274a5e2d62af14ee6697))))
(br 89
(br 115
(k 6 12 0x6fa829daee2726fd3d3b8296237d3b848c13adf21bd4f25e5ba775325e1f29e8764c863e43737e475b2a616d1e1b856618f9ab8f63b462c04b92835f9784796d573e69e93)
(br 91
(k 7 17 0x3e55727377414f348d935fd2b1575fcfc1dea695a474f2f62198720e9e10ea73b1da0df292e65e4a656798d33ce76a797b918a9baca7b4c7c90d8b1fb2fbbd6c3f87f978bf9f88ea781d9fe762b73b2fd772b72f53ceb26c77218b4d3c9dbc448e042f03ba7aa497b7e36456479727ea79571411d88691d3c505e290a6291cfc7e9e26fced2b282eb3fe0da72ee4351b7ea5282a024ede646df2cf)
(br 75
(k 7 14 0x16caf8b72f53d3b102205a74edbe10293978bda4eaf53167979be759d3291fa0b76f97a5625efd3b51d25ef93aeaf0d2a63f526b78430f2df17ae920cfef10af7e9294365ebb05629efd4ed572132f5d82c5bf5f4e4bdcbc15b0cfe8f12997a7647a7ef31772d9d6ab)
(k 7 15 0x8d9a64d9fc3c4fe430a98da4c4a4febf157af87f55e5e3da9e378479ec9790c0f1bd763b4769fa6a95f80a1a5acbca987f4f2a3236f9294d4a49f2d5d4cab67a363f57e77306a98f311e79d5e9e10cd39d87b918f11fe3611efd2b29495b918f99dd5ceb1fb1b5f872d4d9e87))))
(br 95
(br 99
(k 7 15 0xf13e48c9414d52d9f87e4d65691bf4498525329dd6c285f2930eebbae8ae4fc576b71554535465294b6824350123af127503998fd2ee132f12a5d8e14a4d578a1248e0a7298281c944fd734c5255d90a9998272c6c5e95a6a8971c323454a0cc47d7e982df)
(br 75
(k 7 15 0x3fc9943461a7486b3da71da212ed162f91f2c516ae1609e2758b1548e14bced23c9d3acf12a55b571773f94f55ca4b84cf4cdfe43897d4c3fd3d334e9414bce147450cccbb92b3178870a9eff4fc97a62f1cb94954d512574f33c97cce1a54d5791bf49e8f14365e4f557a794f9a95b959553c6762750d99b7c0c72f0f74f4ad3f1bf3b207533acfe4d9161c24dbc4eb0bd53ad8bbcbd9e0fd7895e66b7)
(br 91
(br 153
(k 5 10 0x103aa94f86bb50127e5dc8f2ad97458f65dccef10aedf27f1b)
(k 7 16 0x385294ec354fd24b1d1fb239f8f94fe366f93f9589f986e109d45af47cca4286ae7b9789889d318eb609be618f72f2ad2bb58f14a4c137c7cc8e9e3f4f12aaa9214a1066ab40ea64553f22af14051b9d9fc558b2165720c65978906948f158855bad0a4a53609b285e26acbcb9097a6de25c98b3f1a74f2182f10ea75b27e2747b26e5e27e7b8da76cf))
(br 171
(br 59
(k 6 14 0x5e85da2dc32f474d30ae97ca48dc148717723202948f11e2e1978eb3e636526a7411565ea0a4bdfa6990e94b073d1fa4a4f946cf1a09ca95a1a11f779ed3c978ae40d26ff)
(k 7 16 0x425f32f5dc9dbfceb13c2a4c624783418963ad56578af3d8c14d95c9790c40e3a52531918d59da5630e3630c30d628b34c4eae4b52bc7e9e29b0b27b979fc505da4fde2b5ade868bba98eb8da42505f23e6524a6620bba9d05314fd6f91842c6dfe1aaed182f92b4f1246df46e7687))
(k 5 14 0x1339aa3253e82c14544ce0b5b54cf13ac8c8d5928a0c95e290cfd310ce3d886bf5bf232a6f9)))))
(br 71
(br 100
(k 4 7 0x26aaf0ab439d62ed2e24dcec505ec7)
(br 86
(k 7 13 0x10b33172af0dcbb17657a5cc71f2107415d8c7338b656dce2947cca4f113f5dcc4739f3333e8c72bc7b20c9311abb4c92992857ae5da871a663901354ed4946396e3e5ce4b983331a76f178cd314c121d6f2b9269d1822350e419d6262bb1cf3363936df)
(br 92
(k 7 22 0xc32ac1eceb579be4994a771263b5353cd5e529366f95761935bba1c1edd63043f87116da61185b499066114a05f05698da532aeeb558de274609a6a52c58609d3fc9536305bee726a24d332a51582a5e39e06709057882da4de62a576c722a0e35b3ad1b4fc9b2be0a6196250a12788ae81873c043c5166998e579c6664150330f06528299fc34e667b18e9b1a68b4e9e631cd320ce13cd0eb7)
(br 128
(k 6 15 0x153969578d869d055395c1460a2b3b4c45e976ff14b2f1411bcfd3965a42a6634c6a9a67e9bcdf2828531e56848ab2dcc137cfd4d9418c8eb18edf4fcd5394bd9a9350fe5dcad1997b153d)
(br 98
(k 7 15 0x43935053252645722dce84aac9d0b67e8e2ada5cdf1265082da3681a4c4da073354b1c0fee7465093e54ac30837f8f950956609d616d2ebb0e2758f93cc74ccc3e4fa759c532509365284b98c22efb8356cc726c31917334e933106bb30d0eb7)
(k 7 21 0x17a9b2449519ceb22a5eabc5e8af3ace2b126438aa4a12942bd82232c1739265b1823055e4d9d6bba1c52a74d5206d3133388eb2445ea6e0a849e6789fa5288d2f43db54d30f1999dd3a06c2f40cf33ad0ea9adc4393a58a125784e917054bcb140e66798adabc57ac49d498b6c70fa38871549421dd5e1c5d62a69731c4b34ca92d9777f8225526116e4b1dd0ebb2626092e7f9d64d94adf))))))
(br 59
(br 116
(k 7 17 0x18e5ea7adcab46cff2bc2beceeb25c6f8df2ad0d46cc77e876942a55b9418c9a6bb1ce759fe5a52f63a4c28351608b791929506568d860caebf831059c957949d691abe1fe5f6f11d435294065e90a3657e56494b2cbcf39cb3cacaca7f8e59487ed263a4bd29a0cc476939ac977a0a625ad31949678e9514bdfe33d774c4ff39cb7af92fb78b72d31d57cff4a69f33)
(br 104
(k 7 14 0x4e4fd3fcf333cdf0fe26d9e5dcbc78a9eb7ccc5595e8d897bb49cbe45295f1b20af1ac8c133c66aeede2dc5bbce5a2d4bb75a84474f9a7a0a96a461f34f9a84d96b3d4b5675b45dcd525978972dd510ed2d99c347e9332ed9e3190e59d367f89b20afd57a367383b085bcc6c739f30d20482ae56e3f5a67d0b778a12868cf3f478972b7979258d8f93f5259984dcbe6b31)
(br 92
(k 7 13 0x10d4bca0a6aeb40d1d1335b93639cb775c1482b8467a5e578a55b8596a897adcab53e0616f1b82bb460a362aeae97867a6dbe579aaff0a555d764d90d335252856e499394958e10d5e475fe4ce0af111b5592f6395ee50adadd5f919268ca6a5455b2af3d20b3918f35a791d46476cd4df4e53d55ce126e5ef3)
(k 6 14 0x504262f1275fa7596796cbcff39cf91fe37e5e57e670d0f93ad238692f98cd44356e69a32639319ab549aa5e4ba06e5))))
(br 47
(br 103
(k 4 8 0x2ee1fb3b15182ccd8ee9276d14f52f)
(br 99
(k 7 16 0x73cd52d3f4e546d2314221c41568b622cad1195095a8715a6720d564ad4f4fd2e15a3f1415699c8eb7d362668b22a9b57856a2c30a1c8325d76e929e829198092981a6a285c2273337c8df7e8611d27ea06df3e676276fd919359f9ca15abb11641aac63798179173310cce49499a2d7314f45aee36c5)
(k 7 13 0x1770f1bbcccc32849b1695dbfd3b0fe21a60b449316a60ba4c95790e5ac4d4d39986749a1c9d9fc6898b1b55897b15011fec11bd864bdbee7266544999854fb383fa64c13249327e158710e30d4a4c9b3aec9992694992af9787eb0c24e72ab33897d9cab26caf5ad3b798a7bfdbe97)))
(br 77
(br 103
(k 6 15 0x5ed9d5348cc94ec4bcd154ceb1a2df21aad25ef93ccab4fece80a5c9d9394bc10ea73f4eefe434abcb92999adc495332671d26482ca5d25adca709f2c7)
(br 91
(k 6 11 0x1574bc639259f890bc4f92392931c63d4c5f7f19310ec72186290d1637d3c1ec864ed3f4ad8f971d6ab18e238ab31c2748ef1156615f3291f6fe5de9f3307d4a6fe4ee9e57)
(br 99
(k 7 17 0x5ac674fd2314213317be52515ae724ae5628c15c88eccd05267150cf2b2575325c99cfc178ce49cbdd224c7f9d33354d2b6fdfc415d27f9fa4ce56b7aa691833ba65e4ad335781fba52e5ad3986899ab483285be3a4f140cc342443b7d736705cba4ce05e99ba44cb8460be4f1979924cdbe4718a928937485c90c29ccc52a4dbf4f)
(k 7 17 0x7f1fad354c934cc769e2628b5cccf33ad56971a66099ad387f55aa62b8c1499921ec60cccc93cd2eaf067218c62f5162e4de2b52e43992628ff1fee954c1f3f8ae1d22f07c8b1fc8515a74d9c8753ede498a7ba4eb5587fcbd86e70a53fa66708739fd72df))))
(br 167
(k 6 12 0x6f8ad2eedf5d956871fa55d8a0b8569ed76970d53f44ba4660b7d8a182df5cb1c91894a84ad9f276c3486aada2aa8f9176fd4158a2b7015cadc6f8f93c455b14b95b9fc4597b05bc1a2d9363956f3)
(br 179
(k 5 12 0x39c54cc33da7e339cab58e967a5cbf87499e7e91b1c116c725e7eafaaef3186df)
(br 35
(k 6 16 0xd115b52976868f3628431c2bb5095b4cadc28469ae56ecf3fc931fc3456e67a5cadb9c2ddd222de656dbec716e3fabec1926c3)
(k 7 17 0x2b6264ab29521116a9335039da56355762badc9db3cb7a5c79ad66fb1c56d8f3f05ead8bbd6c17d4c9d574e561d6f1e2e79e8972dc25d7753a08df33c829f2699425cade5625e6a10540dd24a5217688b7887f79adcad956e716e62a5c939d878aa21fcf35c8f9a999e2ed0eadadc9355c62a5cab9f8ab16ec51165bab47496eb92849dc343f67e532a29fab6f337d8f7f)))))))))))
(br 101
(br 121
(br 146
(br 103
(k 3 4 0x9b2bca59e2f7266b7)
(k 7 17 0x464a93862e3d9375b61d3322259cc52ccab141549098cabe962e4adabe662bcf197bdc2be9652e62474d5528a5458af3da2a22c861435b97870aae464c4ae2aca13c455b8422c66662b7854658745c98a9a23d4b4f5cc39cbd1549b1c2d83d93b3320c1ba4d2116d8e4da7c9896615e8b90c9f2825287398966f715e961dd4f918279d291d75492251540e66b70d5166afa5ad629ef11672912d6e7f))
(br 140
(k 7 15 0x14d1a2f71aa72a2a3fd6a354af0637ba3c932ce2e4b5a35b15d3fe5e4767a9c917909177091d848c73de6245e6b4b5ac9ea82544aaa525c5e35b8e95b5552d708b2d4472ca593445af2c7412ff554e54b98ccc9896e25b31506b61671d1eeae9a26aa133126335a5a0618f1d18f2d3c4fd354c15bc63ca5035253599d3c474f12ff294c5214b56e15b37d04a7a3a8a861adccd212de4bc258f3b)
(k 6 15 0x355212664d929a09294ce9f1d1372d30b1511ad1045e9699ade3a5a9aa2e58aafaa25f4a53949718b29355513c6624cd2f8492f7f8948c2279235aa2a475e2b73fe773d)))
(br 124
(br 134
(br 97
(k 4 6 0x1fd2316b3329623e66b746cb395ef7)
(br 127
(k 5 13 0x4a5277364c5ce6b635ad394ed7f4552d26ab1cbca69eeb5a76978f749a732b)
(br 157
(k 5 12 0x931fd8b2be2bc832ad1bb191e2992699bdce113615e8d5697ec7)
(k 7 17 0xb3a6b2929a59c5ae3c4f60d5f2ccb755e53310df8ece5151be4f5296696357855ec7352aebbcf4af2dd2d848df70cac4a4b5cad265b8b7335672f073b19ee5b98e6fc6c59eae59d5b55d1ba5a5a4bc5b98f5b46e924767b23292545674b5494f4add361215a6fd9d7f16f2b708e1163b3aff294b51b2cf2398849d8c609519cac657a5f6718b5b2de3b33))))
(k 7 16 0x26a974158720af74544f60a8aca52d12d5b8cd7bc6cff1ca264ab529be48454a62958a95995b2d20ad52b3150b355cf59a4ccad578c719b2325e99c548f55d2b123a79bf1b708af2946294ab73dc1e4a12fd6e4b5eea5c6d864bc5f95ed53353d2ab2d455fe3fc95a36b7bdd8b15e55a5e7701))
(br 129
(k 7 15 0x6193e5b99ee5052b96de295aa295730124acd31c6a99a19c3fadcc733e4af11569990b639722e65ee112378b449192360e6252e6a3c6722deb716a9737cc797870cbcdf6784bbf478adcbfb1e670d057a797767a164c4e199c6491826d6e8adbca5a6659c8ad5d37293c4c7077628a572962b998ba45bd4f13f2f2b90d3f8ce8599eff)
(br 127
(br 97
(k 4 8 0x14d3061a4f50d57a16f719d2b)
(br 177
(k 6 12 0x3a44994a86893679832b2572f0ae4989ac651d4488537d82126e152895a4e16c729a49a6a6298223e326784ae9a932be1a33da211f4d4350b4ecd141bdc9da5296a6a4d65e6fa9eb3a1b57)
(k 7 15 0x1eecf07352a2a338f68f172c70e92bafc9f42c8b91e85a9eaf96c88a9a45c8cdde961d331ababe1d2c718f17232f7a796955cc7bf935b394f1dc3388f3b13b74a831759eb6212f7978e91dca79898ba12a0b1c7499c7f3c4a7a7217d67b9bdca5b3e562ae2fdcc45e972b1bf4f8d88cd3cb389cb1cf71fe9f2b57c63a764c62f5b26a386624d54d4a656c78c7add2d1bc99194ae1693)))
(br 112
(br 140
(k 4 7 0x11b31c669635694d9299e8abc509)
(br 120
(k 6 11 0x13319a5c95ec71bf570ab99a5c99adc5bb0c5085bd355a869fa4a8cd4ce6231cdf142b7918869dd9e3f62b25)
(br 152
(k 6 18 0x156b746c56dcac70bb9727b2ae468da5646eae8aaca2ae5c98e8db94cd4952ba082752f234ae6a2de7648cc397c049d85bd2c58d354927c4bcd53b7ec34aba9e9da5f1718f0b)
(k 7 15 0x53c63a73234b4ab3171b14f5bccc8b8e525a9d142a541515334c56393345492cb4ada4b2f2df3b5c8c73144ed2cfd23c96ced564b54933d39494c58dc043b92d4d52f4cd114151580852c063662935aa941286532b25e5b9239da2e2dd172ce95a97354b44d59f4918267cedfa82c345dc3b999659d86395640a1a5067688a732315b2ae4639986479272d15686ccc61cbe0297))))
(br 116
(br 87
(k 6 14 0x4050d21b1d20b2b1ab0946494bf439c2d1b073504fd4854955d1b4b52f8e8bfa0a7352cc7436776322a6798c55e122570b8ba3242d2eb3)
(br 120
(k 5 10 0xfd1fa494fd4c50b4e9aa5990d8dc748e92333e0a8a92a9896ab9)
(br 126
(k 6 13 0x11d424abcec506124165a9ca168a858a76628cdbc92a6614a7915752d05199884eade77290ee52a764762f1b1238e8b184b1d0d)
(k 7 17 0x3142acb94cd654ad1b72a4aa518a8d16e48d0b5c98e2752f5742de9b0b25ec584b545cc44152e55baba19ee58b8b7629bf3b18a5ca132d2222dd579dc546ac3414b33153232cd6e8b899c8d8e4b48da6695cf61226691a52b737c3556f172bec79d91b4cc5ca529c9178da46999ab3d266c78e9334ee1b05))))
(br 111
(k 6 11 0x4cd3b077a58c38ba672515694a2e999871930691850b3531949a32b13584a630d0974943252e2d4ee639154ccc5369185a9dc2c55ac75c8b3c3586f1)
(br 120
(br 140
(k 6 12 0x3dc4b9424d5122dd66cd24ab933d154346a9ef312ee6794f638b8d6d314bccf99b0e53e171d0b3435215b888ccd8f3b)
(br 146
(k 7 19 0x5bd6c1ef4131d575aca0c8ece869232acf75acc79ac743fb0c4de1d5f2ce2643ba469d27cc9485360eb4b3dd413357248d8731173172c348662648adadd671525bbdd6615e7731e474f2b6498f761abe1fd1d91cbc5a8a7adc59d3a9b8e84d9d494a64c935662202b7669868accc4d63a55e462dcf7a7a671b15a15bb1a6c7f20afd66a2a679872b)
(k 7 14 0x4d47bc14ad0cefd33d15105398d54851b153231aab314f91bf5156183d9125999e2de2a63c14ad5c87d29f395552f187213f53d66c049485bb542dcfd6ab3603314749aa5e2d5352e6625cc9d95791a3626e6663d449109768a7299cd63a16a91a6735668a6a632323b3346cb35b81fe569725eb7619314edfb0d)))
(br 126
(br 142
(k 5 13 0xf7252adccc8ba9e59cec988c7a2ef794a6a4a58ecc88bd3e362ae6646e4725554d1)
(br 104
(k 3 3 0x1254ac4ae6b0d)
(k 7 18 0x13512f233247ba122dc3babd0b528a5598c36498ad50fe9b4b435612888f78baceab454989ee16ea58493b57c6c212a591a2a8d9238ba168895ec711b8bb3491a6217e764a62e25a30657092bc99b355911f3b56d1b0c184c5c8bacca5b0def0d14244a024a54f5252d4f6121674f61850936b15dccf2ad4142c85ccd5b988813253172c943de5229e99bdd876195e4a59a92a123dd092a3338b82f4a67719)))
(br 130
(k 7 16 0x12b6aa364cdee25c1fe36f71335b93e5bd396092b44957918f6b9a7c0488862c6e824ce1660a5a6a85bd3c3fc6d3361c950d25a525018d925b1a6a1ab253450b4e65694a1acd052adc9718252b16f72ce023de1a63cec1ed0b182c72acb930cd592ade90a828ba77091414a462b06965ce36ae95153e662533386a5a90a771d)
(br 138
(k 4 8 0x13510d578b75ca233b59c6aa1b3126ac7)
(br 123
(br 157
(k 5 12 0x63e2f3360c98833d36932dc8ea0e1a6893d88dcc86e2c24e2f4f097c36c658d29b9a9f2b)
(br 133
(k 5 13 0xb394241c958b55d2d5cca499aa0cbc97d6d3911192a6a8ba3696cc4496532b)
(br 149
(k 6 12 0x334d542452d315361a4c5aa72a373524b4113d50612a6a62a7a42729528cca439886d349ec2486ca4e533ec629b0d2c729395672f)
(br 141
(k 5 8 0x1632b28ec3529445190e66692fb1896578abc963b731018ba3b4f)
(br 173
(k 6 10 0x4c4d504dc94a598a72a0c74a0c5c86ade2330db1cbc45c5cc6497a3b25be9114c5aa4943e9aa8cc745463a98c5e1b33)
(k 7 15 0x1571d23b295ad5f13594c251725223a7f61a2f0d263012ee4250d9794d4a56f9e8a6c34436eeb39231d2db119892f22f0d0e58eca4c725f6f8c9094c6037327a9a888df472ca42e6224a6133131cd515ea592a72183352233180d3c4367a8ca72a0a92b5815a9ec76730d58d595242bd3ac79869eac642692a8b06628b725b3860e2325334974e488c6460e4b1d232c1ca69f33))))))
(k 7 17 0x2944bcd5254343566a928b9c8c92cbc5fd053345d1ba6895a76ba504fa2e51b9e93d86c24536822746ad34c12b48d9a8a19ea5a31cb799d3c46c4ba36b726ca0aa54a8685bc5c52c8c61d2daa52d572a56b1cd2545c6acaccf9acc446cd56195f1126a10a6aa37234456e4982de12d5434ab4b9232fccf29b2f21aaf8b852ade673b)))))))))))))
(br 149
(br 104
(br 141
(k 6 19 0x651fe8d13a7961aa65494269838be56e559fc9f0b63fcc13e531738b72be2e9fccc3e4e65ca627593ef70e2bb37c789d67c9da3f56e4f88f16e3f9e45ba84b527dee5dacccf186398fd5b9d6bf)
(br 127
(k 7 22 0x3e457c54b150b88a028c96a5eb9d091cec13c4b6861b9e6b393a56b18356dcf0d2da39dd29a9825d99e78c14339334785b2f88afd0af4797661c5c5e8631cdfaf710d73cbc4cdfa266e98bacec3a5ebf)
(br 95
(k 5 11 0x21a7c91755de297b0cab37c868c378a168bcc46f9d30929e78ae4678a9cbd114bb0eeb)
(br 71
(br 120
(k 5 11 0x24a418df599567f2e75b27c98c2c2cd2ebb17261ccc2e64af7)
(br 133
(k 4 6 0x94c15013a4fd2d23de1353)
(br 111
(k 4 9 0x39c7f167175cd8315c9f4ccbb)
(br 92
(k 5 7 0x15b30473d5c1fd8b73c04bb4245b9594a52d5064a4a60af7)
(k 7 15 0x7ecd469cbc9ac5cc31ee80b9c9abac3adef251fae93b474c147c96e3e5ce39dd639caf27cb7ad8f92b86196ef93a457acc59bad761f2b7186e719c5334c5bc24e99985ebf49ac2459bac39cec27dfb057bd4c4edf22a6f984a62ab15f2beb74552f7ca0a7487f7593e338d373882c253b3ac5ecbdef8b0ed888eb465054c5ee182f7849093ac75cbd317c9d329)))))
(br 65
(k 7 14 0x75c5dbe85acc5707f73aacc30febb166cf0e62c4fe4c85abad3b678c1618cd30d76971536f8759fdce1e2df23aee298f62f9538599e30cae9f176858f94ec6fc24e99493b42556989235fd29415174eced3a61a0ff05404df33d3142572b714b8693b166eb4c486ae4f19c86796f2913e5bc34f13164a4ec59d4dfaf7)
(br 47
(k 6 15 0xab25e975ac949e27f60d870e759b7c9f12e571670b2ec6fccccf09cc355a3ae4a19d72172b3609faf7142578f74b8cd5597317)
(br 167
(k 6 11 0x24694c2c7f0fec31535b8b76fcccd303fab87caa67f5b9ce252b785976b30b3829e2b90fd398294fe4dadc1f2bc9759bdc1cd5e1cd2e2e4debb8b95b95717)
(br 92
(k 5 6 0x739ee78acc415ce2cdee2f0f14d8df8b89cb05ef67)
(br 85
(k 5 9 0x13466aa67894a67dfce712e5b8972defe5fdce39de29b26a738dfb1897255179895f67)
(br 120
(k 5 12 0x3fa6c739669f30cfd166df4ccbb33c749fa970df4b87f5799f1719af7)
(k 7 15 0xaca6c9ac253b3ac59d6d332eccf136212b34ec3b1eeb613b679999e5da5cbf8b37e9d2b72fe8496ef71364d5be2ce5eb58cd9c9fa828ab91c733f533b689b3dd179285ba6eb6203094947bb349dbacc3bf95b3decf0d4c42cefe828f961ace8589d848598bc4dbad3119a971f30945c82d9eb64bcf93a505a4857bdc86bac75c264a1d2af30c82b3d2b29)))))))))))
(br 116
(br 118
(k 6 14 0x1cc7f2829cc2cb38b9136254b3bba5c2e54ab727b57a990b8b949083a9d052f2c73f6389556d2d2e5aa22f3d869578dc242ddfa2a6b71be5db1e124f473c15733b)
(br 127
(br 133
(k 3 5 0x2fc4b9ce9cbf4e5)
(br 153
(k 6 14 0x30431a3c47a5c29b7c4b8e625c8e309526a96a5cabc3d8e6c722ecf2ec3da2ec7b0e226ee292977eafc1f5fa6791115fa6c1555424a7cb50d37d8e9b)
(k 7 14 0x1170b18b93e5da3d092bf1b29a478e7bfa7697863aeed6276c78491b5a8932fd1b8b85dcf5bf730e74791733a379317a608935788639d3e5358e2949f0f6c741823e9a8da4cb922e63d6ceb5f89367d8c5f9065fdceaf9d64782669a42582c7182e73ac3b97e97498bd31cae37c97106bf0ac8f5d89b4659f53)))
(br 126
(k 6 13 0x5ba6cb31325ba9517126c728256d0b25b234bece42d6eab8a9d053f2bd8e8b9578d93d86c24528729cd1529f231415ba96525049363a3646e1331)
(br 140
(k 3 5 0x75a1a92bc52d)
(br 120
(k 4 7 0x1330fe54bac7398ea8cec6acc43ae4b892630b)
(k 7 19 0x125394ff01564bb33d155c4aea4a2dcd3b16b92bc42ced0980b5412f092dcbf75a46426b64959ea785bc0676455ce99d4c5c9254b612c7202929cf1b0d580a9ea5a729995f97c352928224e5234cb7ad8c1536665f8b51dcc557ca91763f99eb72ba2de8297126adc5dd64b55b2bf410bb96ccc25d57a9a2e5bcf44f58b1b848930feb71363fb9c49c5c60a2ac79dc1482a9a5d8d54961288a5298a2b0b))))))
(br 134
(br 153
(k 6 15 0xe13fd350777887782a027295e7f8f13862e69951465ee4a56e1e27fb1cf720ab74dae43051e1cd3e2388f4b96e424ff58cc37c9be37dc245dca26af71f2b737d36c51fa76a2e3b61245e625adfebf)
(br 95
(k 7 15 0xaf29ea58759cea637d063f5a659aecb1e0c255f2829e270a4c75b3c67bfc4794b53dfa45497cc5194ede237d2f495da3b60a2e59e3f5ff1713661a5e9d92f55d263fd7626d9e75a5c418a5bf4f14153b3fcb5cbd1b49a465ccb93fd76c727aa58eb9d94bc18eb4ed9eb7)
(br 89
(br 97
(k 4 7 0x930df78c5d5327c82906b71fae7)
(br 103
(k 4 7 0xad1093b8f766d5cb1c5c98add3b)
(br 91
(k 6 9 0x12c80bac80cecd3296bba6249612426a622f31a7bdc9c9d7830bd39825dee73668ed4151775901416767f)
(br 157
(k 4 7 0x75847bc4ed3aeae9706aaeeae97b063551ee7)
(k 7 16 0x2b6df2b6af26d252e49abc43fbb4e51f2eb0754faec2e69a9325e272ed26b255752975860cd41fca55d5642667b2f4b44be97258492f25f09988fd2bd053b48fa7bdc8dab21d68f2e4d35891b3c55e26a9ca9a62bde5e6a8adb55bf171fa5d886213573f83f498fd7b894a6a2aefd9ec248bb365e3f5174048bbad533e4f16fa5c9a8f111e9abae4a2e5aa3dac64d49b6f8d5988f9979fae7)))))
(br 98
(k 7 15 0x1bca6e72ae9f31c61a5c739d63f53edf101739c28297f7c94f7badc41a123e5768b8bb6395627ec61fac7498b7319a61ce7f1d6bb27cbd6187f2edbe8f0e741a467e87c9cd235591e27d262ad2e23c55a4d23638e73f576424f7699d6247092e505384eb5b9dc27cd373899638f9305ee7592e5b98630dbe9b)
(br 92
(k 7 17 0x26317495ce669c30113582a5a3ea2eeb182b519e4796eed08f468ab69a5e4952f4d8c18c892b4c34e9e8326d6ef71da3dcb76a8f74f65e92c24b195f3855a5abc4235350eee118f0953d2613dab9dce753ea65b90169c6c67a2e5d909a996e978d594876aece12ad3d2de46df29a9c9aa2d53949a5eff0bb4786389373a3d3a5896a23d3e6a96e24d36c3)
(k 5 10 0x53e629b3ac41b7d2545c9aa7297bfc92a62a5b84495c2cd))))))
(br 98
(br 148
(k 5 14 0x4c4e6ada765c69e3fecaa695b6fa4a52bf4e142ceb)
(br 146
(k 6 13 0x20dc297bdd153251154cd50ee1d7535b94d2e5be4f8c130ca9a6aeb2ad8173a2e4bdee1b447a954d1cec1454df638f745e36574f76ac0466a12fd)
(br 128
(br 141
(k 5 11 0x186166f73ae823ae7288c14df18699952e50eb82cb4335eefd)
(k 7 14 0x444df1fa1bee716e99b0c7cb369e504df282f724ce59d8b73e5c2282fd37e1230d7f53212cc8bd72a224bd11708a56f8fd444bd415394bdcec713e6f8ab4798e3e5663b88f27cdf455725f8f9618aebdd1948612d50f799847cb44792ee53849abe6221ef4d6a8a0a6ae756d176f96330ce797bfc609be4bcdf11e3baec73d6c97a4c84bdd05a986fb0dfeeb))
(k 6 12 0xc73ac61b9d333949a906f70ee998d53fd31106f74cd1bbf9411fee71fedf396b642592504c9a4bf515))))
(br 128
(br 89
(k 7 21 0x3ace717af71be4d439d368c952698fe55d7eb196f253e43391e4452e1fd6e7bd04ad976df75897b9cadadccf9d860a5e66a5af7494eb12ee524b0b848df24c47b9cb71cd875322e2fcaf2dd8b2130b7297625cb77c8b926aaf495ced522a45cd552847bf55e3f4d56197222efd669d6828e745e4a7bbc430d6e928cd415ee679be5d8f74c62e4be131b)
(br 95
(k 7 15 0x1172a68db8417ab98b9fa4dcc46acec479fa8d88dbf5c3092a66aa4685b0c3862e84986ff044d4dfa9907fcd5196aa2a4d8d57e97282a3630e4af12ba1dcb746cbd928b246e121fd86eb1aa78972275d6df0ff4ba2a355bef9)
(br 92
(br 77
(k 5 11 0x78af4a6b944c4de3864a49716d78c734d864961239dbe8ca3c82982a1)
(k 7 18 0x1aabb37c8bb3c9f15270b1c49aaef71523969e29ed55093eb720aa687badc9f1fcb1abe8228297bdcc1b9e4a4d612123638b9762dcf72a6e715eff2ee6653439a74e127c75a84bb3558614b25788a939cff2ecf1859252dc5b9bc73c5d095593330dbe8f0adb39053553e3dcf1578e75b885558b19fe932dc5693e5796e73156d34791b1825bc147bb54df1aacd5085db54cd3c66277))
(k 7 12 0x1f49b1ee3f73213715789f231c836acc4929aa45dee6fa227cb3447a66af047c45ca18f0b465aa978bb6f93d66bfc24d1e7b97a678df7f92578bac3351e3dd6e1cd76678cd7fa2ee125a499a652dca444ff9e917305fa92b171b))))
(k 6 20 0x54c495c299a7e67986598df4ba2a45676988c345daaf12dcb5c24e546c9fa662cf299895e5d9414be12fd09778bac7ea5e9aa36709d6ff))))))
(br 95
(br 124
(k 7 15 0x19127a55f223f6926458e6fca5151677e95129f7f4b591ab98ea4c8c54d2e5be9663cbc4b98e2999f3b2d6849a25fe9eb294f96a765258e97c6c3f87f4199e33e5eb7131a59c23fce1434cf978eb6f92f6893148d8610e7f95e2bd3d2f344df3acc3186b72ce360d5ad9c233d5e7701)
(br 173
(br 140
(k 7 21 0x12d4bc25e7a8aa9285a9aa5a7e92a9e22297ccccf60d0b4fceb2cd535ba764bd1d15b2542d8e474af254918b8976abc4e502cc975891245d72d525edf76a4b0918a2f4d51d711729e30125e4a4ab3c463a6c72abcd58e86ad2e12fd27625e93b192fa99d6699c2ff)
(br 118
(k 4 7 0xc9c24524d142e3a75c94e1)
(br 146
(k 6 15 0xe5262b92bcdf414639cb0922f0b47480d4c506fae14a48b98e85a7a9fa664fea616eaba6caf45e52fd23aa997294a02d11fa345724755e70bc43c56669a161d35794aa6eb)
(br 152
(k 7 16 0x25c728759498e8aa6d091ca7ea5a64855ba491b1d0b4d8ad2468bb948bc552d22f1142d72445be444fd70c049d8d58baaa948c58e9578aa5e52dfa85ace6992f70bfcab9fe94a3aeb22a7e8ff6abc48e883314ff7ea2ad1)
(k 7 21 0x3549185bc8d111cb17157215165062f3b80a923565eb9314df0a0b9491a5e62b54c137e03090b745a2e63a12e142c1572337d2d12d63b853d80bf4315d227ae990aa6699178a8a6c065e859c27ebfc4062a7e9c2f122216f018aa0a439015f65aeb0ebabacf2907fdb50948d2e699335ba2f1d05eb15055ecfd4552e91a765dd23439293fe2e5b88abae02d1)))))
(br 185
(br 133
(k 6 11 0x1d75326a7ea46a98f14d65e96c052923a53cff106b71fa97a590391a368a94d424ff3b51597aa6e9)
(br 118
(k 6 17 0x1033c4fd23ab745c9195724a30646c3a1c6fa5c6fb1c84b3c14e97172b66a6991e4a56e474a4a970997897c24d5416770d2764853d849fa92a06e9)
(br 112
(k 7 14 0x55c54e1b2f24d6b45c949fb4b21b3b46c4861a968eb91a3a94d2454e6aa59019d9e34f1fa8dcfc97862a651730cdf8096a8e848d2aa4a5ab5c353f2031b7e88da55e3312225b898d2c4066b234553f7e98a828a9c048dcfd297589aa55e325)
(br 157
(k 6 14 0x854249b0d584932828d546d491272f8bc04d137c9a88eb3d6ef10b9869e25990980bac74bfc45e022cdd67fa5cbb1d2c7)
(br 117
(k 6 10 0xb7adc5d880d36624366b5758c8ea422ec8792a52679314a56f4b2022a6cf26b2322cb3aba5ab1c6c78843c15037488eba6622e4f12471b4260220d773f)
(br 127
(k 5 11 0x4bc4a52f22f014997623b312632f45dd268d2ccf0e997d4c729d31b)
(br 120
(k 6 12 0x496964be528b9ab3126a4352f5ba2e3392f1d1037498649a033f0b33f88f81976b7ac74f1529aa5e4dabc978d125f0d8e8bba7d4c599271b)
(k 7 16 0x1012df570c380cbd4925e426025cd2d3f0bd80c6c7e927530c380c144dc0c84b3d1d12398a2e949298e95ea98d51aaa6d2d4f4fc8334d2d1092e57a638ae5d8b96ac8c46d731154e0224c48e7b1d31d09829230fe65d365dcc606e92622130d26c9ed2d1154d1d22f257e88bd2e0282a36df))))))))
(br 167
(br 89
(k 6 10 0x526770d4651112545e963a6362630d91bf4425d23b64b051832369dc345915ee93f9195dac6f11358ca4b0b)
(br 65
(k 6 16 0x135405532028691e5b82bc04809fd7f91aa62de76e513b48e03051730342c5bb7cd11318c8c3354fd8597681aa654e76f1061d2d3b8ca46297351ab3b86bb49d91981aa6859a2ff)
(br 77
(k 6 16 0x18298b7d874fc7f34d034ed232322e4c14c4af424ff99ad624e96266df81a7691b1c9da475707e3d8ff31c2ba3cbbb7e6648d033f8e9406169720229a82ddc071d3232e42bb0f3b9982348e16b7)
(br 41
(k 7 17 0x1fac1262e917c7b37ced2633b4fd4d18e3b463bc6ee31d3e7e87e495114652926a8ce6c78cc50e22c735b92540616435fe9dccd1b18e31cb7999313f4ed3fe161d3179db4c20287202c710dbbadd1999a76202c72dc7f2ee7f532968da7ec30fe4588b2ae3056e46d530115580c14c7728b76fa1613380dbc3fd2c69aa482c2c54c74df10efd748b93a52542cc33f5db23)
(k 7 18 0x50481cec92ccc49a66a9a065b986971672ce8ba3ca5d5cdf4991d3fe0645da6c10b98d9576f9ca5b87f9d8738e9c210d5661c8c48d1b4fcc1344e94ecab3b5193fcb7c0cae11f0346c731ecdf52d76a98989cc8ec0cfe3a5013b476cd47b48e178b)))))
(br 153
(k 7 19 0x1015bc2bca6e924b050c129a4697a22ed1fa11721d537e9da789539794cdf8686f94cc14263214d8ae110d298f11cc74cf478c36ee3b4fd57c7474925788777e88784cc46fa2b632c686a5cc30e944492bc662494f1708e984878c34e54258e3b47eb8476c25594c4c50f19887184ba52e9b)
(br 159
(k 5 11 0x123c195dab5ac81b3c809d630e964960640646872d6b192659af63a69670a4680a5c34e16c7)
(br 165
(k 7 16 0xeb3b447bfca8903759c284c943c64ab79faa8d555715392d24858a9bacf13fd571c3174566aa4c04499fe5dade8aaaf0d3a4446322ee774251792cf44f63a435fe3f613291d624b0b10e8f62c7fd5c2b2168e926df81892a1c85c04ff6185352585a3c4990e20eee5984edfb1cc4769fa1db0d1a274cc6af23)
(k 7 13 0x1da75c3492c046a89b4d61a45dd268cc47ea4a3556f386034110392a034916626cb385b168689768d011378b81861c049ea92e93b43f60285b845bceeeb91898c0ed72f1d21a6cf0f70b2edd67e95e2830170986525253a53d2e4c33ad030a65984624d87013fc8cb1e5f53))))))))
(br 167
(br 89
(br 134
(br 123
(k 6 13 0x7f11d9aa627ca529ea3c9491d45d294c672b71a31927a5dda39aae645edacbd5c5b9cebb9358ba32fd0b73e4fd988d13167257e5b1b27353)
(k 7 15 0xfe23ae782ce424dcf2939509252fd1da45dfa495e28ccd49496f3116d9c8e74e652f914b7e96e7695d6983c9fa9f0b64c4dfaba5c7e9865c93178adc769e3172aeaf3f8f93f484b7d77230b73fa6b531f27e8ed3c62e0de14d775709e8f739233c43fa3d2e1d305212fd23af13356f3b29a1fcbb093bbabd0ecb8789fd2d8b9be1e25c9fa929fd6f1b))
(br 116
(k 7 18 0xbb42d6f48c4f63685a92b3ac6ad8b991a523ce62874ecc18bb918f13cd0e4e6175716a929a68590b8cc5c5bc91aed0b24eae2ed0b3da320af9cc2c9304c4f16cd34ed2d54d1ee70529fc6f8e83fd05313cd72172989fe123f61642c3fa16b93cc829e279c74a596caec264a496324dadc8e8777e909828b991a32a988f9d9252e56e8db7c4767a96a464a891bf66255d5e97)
(k 7 19 0x11716e8b88fa9bdd1b2ec9db7cb38777b8f78ba369dbcc54dee2dde260a123dde639dbe555fa11ef78d8b3bc4f30b73c45b91ecd11e57d364eae4acc269696bdc45de6141a5ae5657ba1296d6cadbf4add4c1dc7f23dee849be4fc6c799fb231da9caa67ea364e6530b1da78a2e4caee4a172f12b67b9ce90a362d4cd789fb2598b44f9)))
(br 116
(br 75
(k 5 9 0x4c4219be4c56e44603335cc1c41cd7b015b98e3f8bf2321703)
(k 7 19 0x86e71ed7769a9607e7339c7b34cc72145f21ca9919fe79d6ca987331e467f873819e6570bd11671314910e627ae49191701272c123a5cb7d6eb38c148d3b14d3125278c7476c258e23da62dd013cca94255e1be94b1dff332660f27b23c98a7d3b639e6ab8df4396373a4c919824c454e4a80ccc80adf235b93357c2c304609a6874f8876f97a4795e7f))
(br 121
(k 5 10 0x37d5b34c7f3dd8b1a269a529aa76a6c64ff2bd57)
(br 128
(k 7 15 0x4454d334fd0c707b7bb0d3f1bf6318f03a589339ea621b3518b1199a17251c273873d4c7e982d39dac661862c447bbf466c94c118edf99cb4a5a766f8df738d37bc846289d9caad414d330e5af91a612e7e95388a4ab713e4bd5dca688bd2b685bf45cc45ce262fd4153526325788fe315f323)
(k 7 14 0x216919a6ed40cdf1befd266b3bc42dcf12be962de66969a6f712578935495ee968f77e8df1267392999bf461a6669bdc6f9cf03628f776c648e87bc76627e9fe262b9314fd9485cce60a3dd2e5ceb64e5f217cfd37c6fc94951da789fe7b96e3fdbe96ae43e4f740e723de4a968763e9fad1998698d13151f3915b47bf4305a75714d7b9fab5aaeb79d8b73f4d10b799c944c487571fe470d)))))
(br 141
(k 0 0 0x0)
(br 134
(k 7 16 0x4e4f717798c95098e98f1fa739db574655f948973dc7bb14cd4a47bd7c4b9ce7bbf4a6c647b85e5c8fe76ade5e4753d828628357e9a2af96f2f544eb8bd2c8ea9a29afd2a2f91faf1346623f6524be5a23a419e8b7afc8c2f4d327ae797ada75d4c688f13f52e15ed32fe430a697aec377399e55cfd46476cbe2e1ced123aed1e275c5d6f3b)
(br 140
(k 7 19 0x8b96f5b1ee45cbb2029717278a52f7478eb0eeb19aa5ca026198235613671aa973b5be3dcc55bd2c78a524e488b15014267f0b1d6202eb14d75bdccf18afd4a6b72f0fd2f47ec052957ccfb39097396e425ee21c80a1261a3ccfa588f9fd4c628d14b99e7b84258a72a2a76ae49723b290b78ebc443b544b99e5bba494abe96f31da2022f05f093c4bb37dce3f4d51aaf1243018b9e73b)
(br 128
(br 157
(k 5 10 0x78d044bd722433d6a9e35717c969fabfb126aa5e2ee46e70f16a92f48dcf1725b53)
(br 97
(k 4 6 0x1263fd2c49cbc3d93d1edee1e65f232470b)
(k 7 20 0x34505494b1a2ef142c97be4a9b7d2d12fb3897cb5354f52527b214e8adcbd1e4f62e9f95b4957248d564bd5b2b7411fb17485ab091090995baace75cc5eae492bc4c90b7adb56462acd5889572e5154466a505f259dbe2967399ad524ab937e5e2e7578b9679f94b4947ccbd174fe17311e25fea6908a9b1674a2a29b67ab97739d836f9679fc94975bd21a5840a1223c7f314a9b3d4c3cae65eeb)))
(br 152
(k 7 14 0x8f274a59e62f5d6a4a5b091e6ab475213f515054d2d235294b34bc445eb626c1791eb733d3b79a1673845d4a8a9bf1d16ed55445a9aa8ac95e21a224b23558b39cd23949e29b0956f96792a942aeb6872ce96a4b097eba4f9)
(br 146
(k 7 15 0xeefd17b173cc8baa439936b734c9cc2c56e96ab97685a5eeb1362b69ba99a6559aa8596f091ee768b3bce3a8a89ebde1245c9ac251575879d8c85c749f9e7091ceeb9484d9da4390975d9c75b9cb74fea645d673f4eb39c91c24cf5595b15b2a3174fcb739e9659ea6919771d0feeb78b443f9e2a9b0c799d6859fa27b678496727ce7689eec5)
(k 6 11 0x4142dde74b54d2f20b233b410d6e65de6a9a5f3b1418e95f9daa2f105cc765e54d3b96a9655e425bc2494953849e2fd))))))))))))))

end OMA.W315FirstRed

open OMA.W315FirstRed in
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R2.H2 := by
  intro r h108 h109 b131 b119 b125 nr nb _ b155 hRed
  by_cases h147 : r 147 = true
  · exact closed_to 109 (by decide) [147] [131, 119, 125, 155] (by decide)
      (r_init := 0x2000000000000000008000000003000000000000000000000000000) (b_init := 0x800000820800000000000000000000000000000)
      (by dsimp only [Bit]; decide +kernel) (by dsimp only [Bit]; decide +kernel) cert1
      r h108 h109 (by intro j lo hi; omega) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl <;> assumption) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption) nr nb
  have b147 := Bool.eq_false_iff.mpr h147
  have h135 := hRed.resolve_left h147
  exact closed_to 109 (by decide) [135] [131, 119, 125, 155, 147] (by decide)
      (r_init := 0x2000000000000000000008000003000000000000000000000000000) (b_init := 0x808000820800000000000000000000000000000)
      (by dsimp only [Bit]; decide +kernel) (by dsimp only [Bit]; decide +kernel) cert2
      r h108 h109 (by intro j lo hi; omega) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl <;> assumption) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption) nr nb

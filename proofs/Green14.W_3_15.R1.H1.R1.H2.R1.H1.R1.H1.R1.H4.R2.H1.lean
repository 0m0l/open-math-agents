import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R2

/-!
# Blocking the red endpoint with 131, 119 and 125 blue

Positions are numbered from zero. A red endpoint at 217 would give red cells
at 108, 109 and 217 and blue cells at 131, 119 and 125. Cell 155 is red.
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
private theorem cert0 : ClosedState 218 (0x2000000000000000800000000003000000000000000000000000000, 0x820800000000000000000000000000000) :=
(br 146
(br 95
(br 122
(br 103
(k 3 4 0x11541427a4f0b2ef17)
(br 116
(k 5 6 0x12346d1556c8ba6237e462a5d71d2621d48181a2ae5)
(br 117
(k 6 10 0x1cb0311f1f206c914f1946c3e63e8c899919318dc048dc7434ed38089e2063a64a530b1e22379d8088f64a0705)
(br 133
(k 5 7 0x8731d272bc2b62a46e46415f2c90ca98a46a090b01266aea4f1d)
(k 7 16 0x27e4fe463994b4fdf2252a6be4a0c8dca649411f2a0ab51f162e534447df30128298b262a2b46fc8e3223ef90f94d55a2b60331346423260b034748195a3e59290a3a385fa8c94223c7ca069fcc60299a7a1b6a22b2f94fd6d5ae3e3e5238ac6c4a46d9889fcc60240592578a750646282ad3245b9c3018a8a1c8d67287157e923829434c63b17)))))
(br 126
(k 7 15 0xa1a5699a023e5178d91585899c3c60c6cf937d231530b8e8a0b8c1a50f0f37c43c2e4eaf2b29494b46e0231d969f9534bc9899e8ba5f0d14b4192647666cb879272bc8733c57a570d1425496657c06160ce5798e5065680a3b1b15298c3ca7719312571748ca76f8e576b84bd8ed394ad99e9fb8494a3b3187863b84f985a6c72a1e789296f9f303)
(br 129
(br 117
(k 6 12 0x10b17a4550d47c5fe870b41d55190bd8f85bca61a206327cb944d4f9538992f63e8c84e99d9f8594d99c04439014845bab4e54654e9fa0a97d8c7293342e02608ad8cb2420c9b85a7eabac70f)
(br 97
(k 6 14 0xce6b21654b2d1f4650d2ae8a91129dd28fa3258a1ae50b7152e939cce29b23515634f4bdab8d5a79e3011f2df1ca8aa1a6ab242b9368f9266fb4685c3c98a1e4c5ca649ce7ca7f27)
(br 147
(k 4 7 0x282ed13ee9394769d285997313c4c1ac73f)
(k 7 18 0x314ae93a1d61a4057a23d62e537c4061ae71962ddca7391e286aa5eafeed13ad143c4c9daf10e54d952389a61ca6b74a326891e71869ba4e346e7e13a589825aba474c5473c345ba162dd0b658e27491eed1d311344868e939c8f5ec066213e888bda09a685d552f196ad38d170bee7282e522b0122359a2901394809cb3109e3398f1555c74b7c68bb49a8ae19d4e8c9a6639bf239d865bb5e2b9))))
(br 133
(k 7 17 0x15193ba5192ba68a831d2a29f2672b3852d24e75b9cc726634ceb2b4e131cafaaa2e52d4f1d32745ce18795151656515178e92765bb4e3324938d33ad1baa8cf4159295be4578ce26269aa6acbacaeb8498b8e1e639ce30caf2a6a5bacb5b9ce1998a7aa470d2e362634b2a488d165b01)
(br 124
(k 7 22 0x37c49e86a9ae6ad992729154b60282bacc724c405d72f22cd358c86cac9f870c561a82c8c29dd6579c28a93e30ceb809a25989dacc72b0d5f8f915678cf69c6c8d9c257a4e7299249d5a98a3a38602e30af71b2c63a4711)
(br 130
(k 7 14 0xb5a5616ef13a6b70f45d1b39c879723b5c2739198e88fb9e4f3f27e2ff5387870a7ef149ce98dacc739815c8e78e98a70936c10733848b4061ea7b3c47666b1a765990d2831d3264e63d5387bac0d3014752923246559809933323b1b4add68ba3f23)
(br 118
(k 5 11 0x47495a3b174853347c9f15b44a2a599d66791d4d61a265a28fc3ccb)
(br 117
(k 6 14 0x93da5212ae55cdfb9986698e199854c75195651f0c58ecfc70c54b1cbe469589fc8c5e98b1d47e37014a45ba024359e2ce3e699870f)
(k 7 18 0xe74c48ec7ccf4cc678df2cc98a2a67b2d1f2623eb8c94b44e929b0d5a91d2dc9b26693a3e90c34a94e8939c28f91e4be1a891c331454b35688b2bdab0f0e98ba2a1374b989178f89aa968ba5e61c3cacccdc2a29be2b4d57888aabe7652e3a11d5c9316196667c5d19282e14ce36456461d2b94d442b848dc74d51ab191c2b771859d2c61c7d2d4cd2b55c8ac8dcf01)))))))))
(br 113
(br 139
(k 6 18 0x40c808ad97ce73150548d29a7a2a85b1c37a06858ee3719d871058d94f708e18aa5a72845c05e24c5ea2ade6278504bea72dc3781cfc81a0b1f24229cc9286e72de0696cbc1bd2642d0e61a070f)
(br 135
(br 129
(k 5 10 0x13124cab9152259a4157232d4a2665e2fa7c33a1d27)
(br 147
(k 3 5 0x26a32de2af3ccab)
(br 138
(k 3 6 0xb1bf51f314e91fb31)
(br 96
(k 2 2 0x3dd39)
(br 87
(k 5 13 0x5547ecfca517a688cd9796a618a94c9aa5cacc3c63ae92ac85c7c7ea3ee1)
(k 7 21 0x98b145caccc30f3b196d474b30a0b3557599525567e619c20f2f3989d3630932f905405861e50f1b3384fccf1d41559445532232b998f713199a6c832cd1b53c9e10a43528a92d4c91e46296a64986a50b98290baba5eb3398b5172cb1e6c523ac913f8ec149921c8c996c30f35caad169f2625b172568499b49b9f8bd13f8ea1690d6c3c4db2f98879bc43c55b311fac53251f52844a6586c7))))))
(br 100
(k 6 14 0x47d5a4c4a546466c452945480b04bd81870cbe1646d1f82905445e6c7236222cd81a3a4fe0240e16e7)
(br 151
(k 5 11 0x8ebdd1f15a4c5778fa2a88a02455ce72c0c80bcd0b)
(br 133
(k 5 11 0x10113ea2a62e72d4f525a72c7c73c0c81a0d4f15756d5e8e9d28197a2f5cf27)
(br 143
(k 5 13 0x8eccc4d5eef3266aa93f8eaae9dc149dc6d391c27ac54939e27aa8a5c99a9a98e74a2a82c0ce5)
(br 87
(k 6 10 0x2545162a88a864ed1d1faf98db9cf525a4fcf97eaa29ca33272ac80a3232de2475564051d4e60a27d6a40451c14b526d6657686f7)
(k 7 14 0x10546cb540cb311b379055988197d8e7391b5b91b91d3d1523a819458a986918c34163624f035b9e6262f723af34541be0b1b49d8f3f10581a468d83ec8c4196aa52ba373f490a32888a581a36c5236919fb3123a0f31b829fa558e588acc27f6382d0dee8a88cc0d1b30d6e26266c0d1d4ac9897f9d9055ca3b1b1fa7bc8dce9f))))))))
(br 122
(br 126
(k 7 16 0xcf2dc8ab1ccd22a22ec76f93e3dd5e479315b89d68898ac59a3a48f67aac2c4ad15acd3462e9393665a36f142c2332b27e28a771749d3126a8ec6c8bc0c23d4a8bc2d8e42c9aac51966a8456d0b3849363a465585bc2d9e7b95e68b4c8195e45d0b2a58e9391729d2721eb614ac79f8a0c5e2a2be4632caf11e65c5d273cd9ec9)
(br 133
(br 100
(k 5 10 0x30c9b8fa668a99693abc4494a2b62e829f2c71462147356a4e5a93149d964b51ecf)
(br 101
(k 4 6 0x19f391ee28d9eb51cb234bcc7)
(br 99
(k 6 16 0xaf1122bd5a7c840e9a8ba377f51461cbc7cabd8b25e8bddd421ac5cb4d9e8f236569ca8ea7267a522dc8ea949f69c7c1f267a847947a3f0512f1165495e8f0cf99ab45ca8cabadc67b9494c0d429b)
(k 7 17 0x80a3c2470325ad3aba36186a125ad34151b2e4cd4d55357c7d2b53c568ad4ad3e28d5e34d1ef70ad5192a5c96255d3e4e55e7b88b28c7327305455362b6663dcaf95885106b14551ecf13e5fd1f474e51434f1a72b5b85ba0ca34cd9e1acd357c9c56a028ea5717))))
(br 138
(k 6 13 0x50cb74a42d63e196ab0f2b530dbe535924a52f63c0d2b38453a3f1b0a76485bd3602769c31719327)
(br 139
(k 6 14 0xf13ad2b605194754148461992575454851b328a323d6747c61c6cf3237234ece15396329b1b48ce595a830111e23d6e3354e2951f638df29d862dd967289a85f919194494a9da9d9303)
(br 129
(br 100
(k 4 7 0x156ad30ca31298f9f28d8c397b1ccb)
(k 7 21 0x4048288fa7e46f74bcf315650b7c4987caad4e7ba663e55f1a72f3b5294e4f18f8a12ae361e6f9828a7b484fa96325dd72c709b0d152d44419bf3f2731b20279b4e3eb18d337c8f4bd4eb711f798b76999a9791f4f95a2b5eeb511f668d12b54a47df2b11054d91b2531f2d5199c8f9535233c491c6d1980b0c9c8f990a32a6a4697b2c6f9aa618b597a4e5bbac8f9eee5))
(br 124
(k 6 20 0x3ac47cd179a46b722caf2b4d54d4e12a482b248fb0cb132cd331c63853b1e0a9d96a919929aa5631e4e6999676c6d2f)
(k 7 16 0x23f3523ef34e53323e9f93379a5f230b5ccc4651e8fae4c37b9925b93379a831d052b563ea9a66b2a57211be5ba868f9ee90a7672a471b11d9f880c8465c752b23ec6afe9a88f95a874d23e8e8b995cfc808d59ca6a95a372311e2e4a18eb3dee5b99237cb923e2859e6591963a7c67a52689971d14ec918ed50c79fd05e615ec34acf32dc47646cf16b27325d705)))))))
(br 116
(br 126
(k 7 19 0x21629f29878cb22ed328c674cd4319e69c2c8bc6d234ac33e1e9f0a34793e97b9c6598a91b7c69a3691a666fa9e3a29717113034ae7640c9d57c50b7d3f46ccf29cf193a944161e1dc9cccd1722f1b4ac829a70b39c8ba9e3a296761430ba29298a9beaf)
(br 121
(k 7 20 0x11d0a18e93ecf2a294c7cd503bae53e4497a5a8cf599564c50e2951e75899a3ea533cb33ac875b91d2cceb33e7e506430f45c9793e21d3d1974f5c8a79391f75a770316e8f852cfd9f0106d48cb31a6cf49d2b5cc4433c829a678d3c82cad72c7)
(br 129
(k 7 13 0xb2a173917b01106559270f21e9f0e73394e868df47d3e29ca52f6022ddcac323e20e1e72a229a9ce63c9c8085bc067a4069e8c9a33b1be4f8a316252a46769de62272a5a2a2a9f84f9bf2349cb1cfd1543e7a14a6b4fc1529f35a4e69a9ce543c6518e6fb2e9eb90e58f853a0dbe93a5e8789f8ed2f43d6eeb)
(br 118
(k 5 8 0x2830f39d1f48d174ec4ae4e8f8b72bc8787a2e4e66252d3930e3b0b)
(br 133
(k 6 14 0x46c75a377353d2b4bc2dee6a9a9e95c3c98ccce731a2bc67a1e56637778ea82a895554d5153d419398649c3064f5954501303334669a272a8c9eb69197333dd705)
(br 128
(k 6 13 0x11524229b159d90637d3f98ab28ec5d3314e5bbac69854a9ccf23cc58b93e153056fc6cacabe4c53b475575643ba6aebb9a371f111479339894d505d70f)
(k 7 20 0x1d6b51aa599263e9724298e65c7452c9c8e853a36df63c87106cf23d2b2bdd6639594e45ddd7518b85cb142e657272a7510b349bacaf13e8e96e94b3c658ee4764e43aa3338791d4e5ce504cba7ab9c3d2346d3b45e3f05067c161e8fa8a9da6291a3b1115293c548da3e4751113387a47055b98995895997a8c153b48511939173ae6a4751769c34e5)))))))
(br 101
(br 139
(k 6 13 0xc32961bf4b31d0f7094ba18e1919394390f21dca81bf455a1681a228692b82bb4262736aca7a4c5787966f3)
(br 121
(k 7 16 0x13349ca5c3c66c0c5ca1e63d6c8f91d09966bc4b187858c3dfa5391f156668b73c9cb0f4b62264cc481a0a90a624c45ca7cb1485195361e27e3e6aa5ea51057b839ae422e3a9b4861e9d8939394e95b3c58dee97a3e93a7643acc4cca76399e97c8c8ea2281be449e2229ec72a290a66892961e599f2e1)
(br 135
(k 7 17 0x33e0cb299e93aee8e8cf9aa82e126695a828d8939a8e122449cd499506628fa5224d2b47d6624c57c753110ae1679318a898a4cc397bc42be670b166a694b11978d7462c353d46d355063a62ca5a6cc1d8d41486623066fa788b61bdc85a6a94a82598af204d54c4997ba2a61b944151297a162e5828a94a4a5bf03)
(br 129
(k 6 14 0x5b8c74e556828a166bb455662f13e43b5bec30ed6f9f2989e213edf5396e97d8c378c34c67247bdc5c986e529a9c8a5af982729eeb1a9f2709b6f9e2c9)
(br 133
(k 7 15 0x49c5091d7b97793abc5086f2ba87395ee4f96f4f15e82a3b1f13116651bdd4293b3caacbc2858e8fc8c82c642e6cf21c933352750cc37ba4633a0c6791d53c51b3d2f50ca924deeb50a315f272c4f911d3167a3e61a5ec9)
(k 7 17 0x12738490a6b054aca51c252a76f91f315464c515e23a4ed1d7c9336791d98a6c9aa3b271f2c52527cbf61a20c7c8fd60a4e78a9a9da831d11d5792767cae0a1571d1838ec15358c92718649cab5798e47a3267b94f1334df29623d6b99c750588851ad4e530cb1c749acad1997bdcb7))))))
(br 104
(br 97
(k 7 16 0x24e57e1a82a9e8ca229791580b9c3ae3b1f27c769398fa4697a668ea0275a330b22229c699cca93c48333602858a343672f70677389b34c53bdd1f80a4f0316985a4e868ae8a933788ed81932808c14c53f4cd1b7b8af75c3c335e23c60a9f83781a3e419d687a1717)
(br 142
(k 7 15 0x45c978d339d35ac88fd16825362e33e370149c47dd62b60298a762b5e652a52f91e67c9e294a56579338d91b8bc145b88323c8facceb2bc54e0c45906cf11f17789358693356d593060b0f1450a999a6c93b35e67395e80a1b1109f8795b8b8f146d5e7c8799be22d9f0f4ad8348cf94dbf44e5da75a52a699f0b)
(br 124
(k 7 13 0x4551f133569e296a727e963868f7858d342d4b311058f89f85c9c2d4a33063e698e79fa5e2cc8ac9d3329c71206c16f91f7b915678d385bac7b84ad66f71423ba0b0b39e4e4d469c2dd64e45ac3511a29458096eaf)
(br 126
(k 7 19 0x76bdcdf1057b9238da1614eab4162e5465e0f759d05194061e162f74cd0b3b6621bf418a90f78b3450450a62b334d0d2f5ee519e28196ea2a768ba1cc121ecf23679905858838790b8ac9c3c4ed4162e246cd7b9333de1e2ce16af)
(br 133
(k 6 15 0x8d95e414a139e9e45a2a698b798854d3e834ce4eed1ce66c0ccf21a959112b59a436622cd2b93bdc21eb30bd9ca1eaf76a5281bac2f5ce67a224f96e8299b01)
(br 130
(k 7 13 0xcf0b36f8af7ba32cd14e5c95e7b92b78a6b271ef3b12733c6fa9d2b79aae579634ac59de6b1c9c52a4660cedee335353de1e9f11b7ba3eaa91f3de1e8ba064ad1b40dda07bc9e7e2ceee1473fad86da6b344fdee56d6e53ae5e62f4ed60d0449c9f87d4ca7a4e9db0a3de02e7)
(br 128
(k 7 17 0x1234bc2f5d6a88f286cd4f122a4d54a2a873c56774126a1d6f11e6ab52d344e52173939918e78196e99a3679857af5a68b94187d65111ee73a1e789beaa85eae61a2ad8b4f1ce4569a132ada0a1a3ce234522291a1ea9a5e45de2cd)
(br 121
(k 6 12 0x23ea713f76adc834642dd9a5c9d616ecd47ceb34ccf49ddb0f282df0b778c5c549a615a83156a321441956bd27447b4c598d21a59e13ab34fad57256d3f0da5b89f59aac1029f59ad47bc8d9b11)
(k 7 21 0x7596eed1db354e4b53348f96554e525062e99a5f0f1362bccda1a46a79d6276a726aa122329504832f4ed17299b4c62c8cebb192f7889fab6324d6364a53b334eb4b65639e72528b184facf06cd66d8f304d34c4cf3ac3ad672f87bdc23d4e3adbe14faaa76e74cd270e71747c739daf11ceeb13675b7d5a14e9b7b83c55a93a9d8309b97bdec613f738e791bb5193c48fca50d9c899ade1f03)))))))))
(br 98
(br 126
(k 6 16 0x80b9cf720a6fb345f6b6246e71cea5334ab34e023895d2a542605831d182e5167a08bd8e9cb311417b9ca6fc9c66c34f9)
(br 124
(k 7 17 0xad04fa6ca5caca348e3a57642818ab53e3647622f7246b71368e9c2c71ee63cbc63c2c79a3a94a42649c229af713654a72a715b57506022845a93a3e9929b2e64db0d3d1872716aeb81873bae2a1e673a6cc3454c9888c749e171f027e3af745536146f76187394f1f4c4b7759c24c65f0d)
(br 138
(k 5 10 0x40cc317aa52e4cd5348bb852720673a3686a1e94a4e8bbad0b)
(br 134
(k 7 20 0x1210b588a42474ad95693a9e96c453954521598ad40451b548342d3925f0f1569dc76621e48ec3c40a62b5a6bdc256f72428945d0fad911a6c1415711534b74e50f37d29324bd98c0c1b5aa264d598911939013563ac114f80c8cac9110b588d6488d0dee95a5a8b9118095ae51016f9ee1369387935475174a50b8f93b90bac87a16e1)
(br 128
(br 96
(k 5 9 0x4447bc14991cea51cead4b4aec745b89969bace5)
(br 114
(k 5 9 0x8793f4c57239cb775986bd15975a642a663110b7759399895d91966e1)
(br 115
(k 6 14 0x7d4147ba064ee469f9414add69d23e2f98e1eea5479aa22e62bd2ba5e97d52a8aad0df5993f8fa869898e53e6645a5e85a468bc7488a172d)
(k 7 20 0x8ea9427d4a1cd6690abe88cac4651d2c73f7bc8c4adef2f15b4fc3cd36ab4b498a464c91ea125a50ab5ef1f14e7bc6caeadca69199a879aae22a99aa3dd7a978d5ab9870342c63c5c4c51b257174654226cf746d1782b7c40e6213ef78fa428d93348cb9c7d4546e3a61a168bb4c2954ec925ea7c3c4767e11d53aad974b50b30e3e285056f96e37e1e284b728ca94852d48cbd978c36489aa9da6eb))))
(br 129
(k 4 10 0x3dc919ca6095aa68f3528ad668a775c6531)
(k 7 21 0x98b94505ee4ccc314aa6bcdc3192835148422666a1a6a97859c3d2b4d5e623aa08892cd56a8982909ca3cc59c74895abdcb7266aba42a8a4ea9c3c9fd563e2cef73954f4bcb791820e3a79a6b1955441c3d53485be8b9923951d73c446391d4fc5367f2b46c70c8dee2ba9fbcd1d23ae1325294863e8b89fcac5864f1f7391723aa097795cfcf314e79b7cc975c143aca0a96a1a5e5752b34e9ef78ca630b)))))))
(br 140
(br 167
(k 7 19 0x25e8ba1e43e1661d6cb4a9a9ca82a8abeb1965c1983b5cac2316e799468586099e7b9ce6f9e2b914b5cc747bb3479b849fabc52b0d1e3dc69cad6b54d7756cf343c2342d362f75d595735ac52da52120b3927f41283515093f26e478b164a7)
(k 7 18 0xb0d04bba86a9a7ea09be829416699ea6a2ae13c4e71c28aa82539a6409862e5638292f42d9a294cd5470233dcaeb25e8d8cd8195e91a2e4b5cf3b2be1aaf342e9a3dce588854ab4e5a0a2a505fb450b4d355d5adee5762e3cdd69e8aebdc9ac5d539f8b37eaf2a08cf37cf33033f384e73acb599af7a28aebdd2337d5399a171d))
(br 92
(br 128
(br 120
(k 5 14 0x2dc282a94d63a90a5aa52550d45454ab48eb344ad44d3)
(br 133
(k 5 8 0x34cd51a626d9e41a06eb08f81a0a2f6664165a8eb9ccd)
(br 115
(k 5 12 0xeb1aa8fa473b14b5ecbc5ba942f6433527f410ab56c448fc1469a071729699a868ba6b1d)
(k 7 22 0xc716e699571b50c63c84d508f558d5284c3506be86a369591148ea21aa61c15452b68627f1d23b1131d2130d414ed2311f1f246cf69bdc6acbc445ee5063e97c0c4756f1718f350d37b99e96aaa528f250a0a8ba1a8ab844759a5ba6a709424e8a1868a196a2adf2230f23e6099a0d2cf8294187953384f3505a629542415862865eeb1c22f42856ed530e2e878a1978d33866ae5))))
(br 112
(k 4 8 0x31cad30cc142c31de2ed2f4e5)
(br 114
(k 5 9 0x2a250d0b94a1e97bdca89579494f032b2d325f21)
(br 120
(k 6 14 0x1d434cea8b96f691a77933443d3633ea223e622756e1455aed604b194d8baaa58e071121e9595156a3a8aac44fa57051ce5560a87a632119e56e0b39)
(k 7 18 0x27ca8cc5391115a8559e56950c3a9aab542c85b9d5a508b6cc498c2ccd4454546d278e885d45275ad3b4bd21958cf2631d57cc2967299ca5a52e1ef71662cc94b05117ba06a6a470510656a1e9d84da1e34e5698ca53b7b939829654ee42eb155a8879988f755a4660894b061e40cc14c5426360aed)))))
(br 128
(br 83
(br 97
(k 6 15 0x274a58b952f113a828a3508a34a8f2819526689952bdc4753a52b9c7ba3eeb1f2e1075a8dce6a9c2bd0e740d3a2757a549c2e5)
(k 7 17 0x14a33448e0aaf23aad136ab638e1698fd38566474e15ebdc2f63a5b8bd325366990e2f51170bcc4fcc7649a61931d1facd2dd61789562f5e672c5c0c74dab4fd21d1745662728a55e9425b9a622ef166c0c8f829646cf5b92a8195e33d1f5ebac52923578af5984da3eeb0af7ec743bcc57a2069b698a53ad6ee7))
(br 80
(br 97
(k 4 8 0x3345499b41304391ce75cac37d9a771ee9b)
(br 86
(k 7 15 0x10f2643ad0a3094a369322248757946cf08f57b540eecf236df21dd67ea2e385e64d50d73b246794a26a6526c8350455b4e623dd173cd418eb1c709d67b8ab8e90b3854a3ddaa909e2cd18e7c9d66a8a0b259a69c0cac94a2be6aa69ca3adf21f3815a63a325a6c1)
(k 6 11 0x136a3136f742d0f15e6791b859be878df39dd646e7b5719e798df8b8c973a1e758cf5b90f85cac27c3bb7caf28cd56696e72d047289b6a93ad3)))
(br 97
(k 5 12 0x9f0f71e9be958eb78a3b351834eadc43dd70b3843790f41992889ca7baa43c5ee9b)
(br 89
(k 7 21 0x2ae82959fadf1d613e79223055a59a96bdd571eebd1eecf354af0bd82c8cc191d7ba2a75bc423ccf7bb4cbb99ec91d6282eb2dc5ba94aea971d8f91d2af3b91926e705ebddce5499a679e72f11d3348eb3d312dc52b7cd3788d3708b779a5e2bdcf171d6565454c5ce1a6fd4159e978e78ba570b19a7ba56729a6859351a70b3dc64cbdd70f)
(br 120
(k 5 9 0x8ab2464abd89146eb0df1d18ea523a6994ab72a2528c97e8ba5756ecd)
(br 102
(k 5 13 0x11709b3f4a96493ef313ee142c8fa3a85a82eb1e6b7136af3dc64a2e889ab0f)
(br 112
(k 5 9 0x34ca323eaf27cdf15ecf0d34290b51865438ce23c775790b4f9e6c9)
(k 7 16 0x22a9b18d1b2dc136e7535173cd8e2ad821fa4da5ae73cd7a26d9e136f323ee74559240cf769cc448dfa8b83c98e73869da57a9b37ca97b8c98dc744d9ce54a16325a64c85192646d0ec911f64aac9967826d46e70d34d9264c90ecf5e92f37d6eeb1d6859fa3c98e4f926246eb1f30b31d173f5927b87598539454df45dceaf0e54d8bd42d2f758d357a2f0f))))))))
(br 135
(k 5 13 0x1be9311e56a2e4756e6f9d623d86f1182ed34c6199a7599e8dbdce525297a4efd)
(k 7 21 0x13eaf33466986829279c9ca948b5c9e3a46f1e39573319594d8cd19b351f3279585ecd52157c98d0ce54b65e252a17e867c75a6f70cd475ee49c1e55af74b55e30e3eaa91e5b9a6708c3728cd34dfa24f398291576c2c5796a52d2f4ad86e7021ed6f73c48e9caa742e3e42cc7bdd5e5b8c1237053c5296fbac8d9e32314230cadc74ad46de24760a256e17ec5c445f29896215ef14e62e1e2af739cac9))))))))))))
(br 122
(br 79
(br 121
(k 7 17 0x2068315b1aaa723e0a4d93b26e06112c58c91d7eb7cd30a58ca0a9f8a721d3b37e361ac834c53f938ab34c4c54e99c651b81b1c8194f639a266a362f96b2f136698a6358d340c82c9d3b26d6f1f20a1bec58c881cc63eada420fb1d6988968962474475a2a538cc55a88966bfc1ad8e486064996a7f99a718ee9712782a067c93645a5e22dfecb17249ca747ca38299669962405facf)
(br 111
(br 141
(k 6 20 0x33b790d999332992c2986592c5494d191e646b9a02818b6a7103659dd3f276a1aee99a3c828869322a49b0c60c534ed6b58d4e37a8619c9c7cabc789cc4cd872b)
(br 129
(k 6 13 0x13530c91996203873ca6299855be455cc6a27bc84fd2430d32e3fcd54ce7e4fd514ccf2505fa8089b9dc64588e15c96e4b986628cb529555a89b9f98f150ff224c730cb12ad311ff158c9da529f28f)
(k 7 17 0x2561e63a47c34a50c599c042d666355864b91f054ec959f297a422c4a6996ab2d478b0c41b162a1436ad34e14d451cecb52ad3118b152c6321d43ad4d332bb432c4c55f4f92d465aae3a20caf434a31dca719ab52ad3b18656e429d95ea58287307d629c2832c53b4bbfc2d60a5797323)))
(br 103
(k 6 16 0x10d1325aa1a58e863de5e5fab505216247334d9a249d7efd2166497e5ca3c9396257ba45a841c2d5a7495657a8c21b33579725fb2ca7272ed1a65198f1f)
(br 123
(br 71
(k 6 11 0x20a5f314fd0bed30bec9206ab0be8ea3e8da6631dda68a94a1a3a8f932476668d8b1769a255cc45355a1fb5d4cced8e882b563f3f)
(br 141
(k 5 7 0x1314cc35c0cb5b0cb5a4681b8c8ca029ca631f0ef2b)
(br 126
(k 5 11 0x156c915653c7450ac4af18a56b3453b1c992464dc2c99a630d21ad1)
(br 104
(k 3 6 0x2730d20cb92d505)
(k 7 27 0x4747fa9c859ff333b50d15748e0ad38f29593f9092e96a6248e6a9d899a7f574e63a4cd4a19d1d7fa4e26b570cf2149e0640d05c39da4c61a48c63cfca60c97f9429dc74ab25ced436d6d5192b597263a667690543441c8d276ad0c18b018fa5a2872382ad64c61a50e16990ad52a0686a164c88b1e4ed15d8fa6480d04d598885d36464bcbc6a95a314629928923a8ca949ca5dc62e4c526470ad506a3)))))
(br 127
(br 101
(k 6 13 0x25b15119a1a563c61643abc14a8aa166750d4f2824f8c8e1978aec55319093b0321653926ad9a327)
(br 151
(k 6 16 0x42c38e9a70abc974ad3b23e132679da9ecfaaebb9f24bad65ecbf85ab6b1b4c4c95d42cb523cd328c93334c38a8aea655550c5ad4cc38fc0ca6a76a7)
(br 126
(k 5 14 0x42c534c9384f14e6669da63154b52b053a68bf55c7455a76a7b0719206a7)
(k 7 15 0xb910b05b1d43592908994359a5c93327f19267272651fa1ab4809a6829164b9034ed0d416429f96b54c536074111f4f49ca78c867958adb0cb5ccc6985356e664ce4e4ce862e5474d12e57c163ad50a340d86938c35392d5695668905578c54150d5a96227ec35c84bc0d7ee91499996a3166223e8215ac9132cd1d4e12e672619a315))))
(br 149
(k 5 8 0xb518682b1d35073578b7136cb3f527638d397c2d23)
(br 133
(br 151
(k 5 13 0x970e328c61e470321aa4c6d195b92e1f9193c4973b58e2e6c36989b30d7f4d0c363a9ee1)
(br 99
(k 6 15 0xc31da2e4b7618ad16ce68f282236b761b8c618ea1d6661f90e7694d828163c9c264a6c45a36bf26226caf998a68c8b62fc97768a337b2c5063a93a1a96a36fd)
(br 95
(k 7 13 0x6594c2a4a6c349c21e7e46df28a84d95c9e32cad30d1b339923f6030315211f3f0a71b3f45bd6cda2c2b723b1b3f62a1331b7ca46d31718aaa282a5a81a369991519d363c69e40c4fd331b34c2e67ee9282fd43a2c9393f49d0324efd5ba6629f036587740e8697)
(k 6 15 0x1330b61dab08a1428b2d348d030e6c512ecd2e4cb27f0541adc334c99c98656dd21de364d8d340c5ae5aaf083434b9a689da0a3a60e0a35c9c619c635c6c39a6d6f1f))))
(br 129
(br 153
(k 5 10 0x55c45b2e467191ea192382afcf924282a1a8ca2ac7)
(br 167
(k 6 12 0x82a3c15c8465cbca306b53c6c0ae467c92e20b23464fd65a5e49835a5ea724cfd8da7e4651ebf18e2aabf90a7ee3)
(br 99
(k 6 13 0x141155a0c8490cc49dcbc6594f2729a988e953c7d694550d46c8686b8d8b19e6428a8a7529214ba0aed2321f3738fa2a53a36c3)
(k 7 15 0x1212852357c8ab8cd325c988e92dcae943556832f283318aa6a3a60a1d2b729acb23c82d0cfd8c8ed141568d5978a96596ef93a43cabb230ed4caaab8cc501908f930e36bf2822149f9965b13c5f1bd4ec185ba9c339ac4bb2d4324d1b5fc9c3a4da7ca2a4fe862ba679788726c4d9332f5383b5065b1067323ce30993b4ce9b5b94d3b63608d862d5471f))))
(k 6 14 0xf9266a79869db0e0cf3f829817c96a4fe2abf2bca7a3a27f4f829fa8aa321970599b1c8da66918e92dd2382c7c97)))))))))
(br 67
(br 121
(k 7 22 0x3242f91281a8d130a380bac282a306f66c0d193951b8f9fa27905a791e8991675adcd332c8f946459968d9c62624f29481bac81a2d4f1725c49ca8a952918b3125d5b8ca7e38ccb56ca78b9411aa98a8ca756e3e89bfc718be22e2699996ad845c4d1b9f9030d31b3e51347b1c469232425aa352d82a027e91e16aeb15a5b2e4c7898a38f88dbb85bc4cd353df2cf)
(br 139
(br 114
(k 6 14 0x26303242bfa5296a7a8aba50143485dac65a8286a5a4b61640e034d3fc545614651a9ea522c33331e8285bf440e624058685a431b)
(br 128
(k 6 11 0x8cc0d3141481ac290a6622d4e57b5444d5e23d7e4fd6e3558e48d8a85bf4478612e58e45835a24c33555e919c74328a27ea79ea866288d30e62192c31a498b862a536171b1214cdaaff)
(k 7 14 0x3544c5ab334a52d3c4909435fe7e4a66675c4ca1a366aa530327e44b0a17f1b98ab67593346cebbfc2c42e9a988d296a5290c546abfca2885ba6fe8a9316588d5fd294c69a709514ce87410975f9fe44d8efd18e5794b20a86ccc5292f2d40ceb6a8ad27ebf17eaf15e51a9cc6c8d037e853c0caf5fd33658af29d8614f3d2df0d4b4eb4c49ac0ca4c5636c9)))
(br 141
(k 7 18 0x2fce34cc7ca722d69a759ee4e54a404a523248a7333afc146582b6634f4b515101a6ccca5b0d7e7baee20b3363a3f0b0abb8c35e2c9fdcc5560a869fa55617335f8af7baef2323e266bf7594a9f93f0af61c7d4f3ad27036b5662828ad75afcf785a268adac44c71b1cf7a7a3e3aed73b14e1b4eb5f8e37b98e152bf192f731cb92bd2342d873514e8f853c15232d6722acc7284b548d5aed)
(br 126
(k 7 15 0x29c29c4cd4eaf2ad92858ad29d8a24ead24eaf65bfc8ca06282c98aa0255cc9918939a72340cff4ccd58988b132436464ce5a5062b552630185afc86883132bf40616708d589a76b717e2dd4f2fcaf85a322bd4e25d6b4ce26cf093c2c85c4d3ba0a029691345a32c7192326526aab2a0a769a9c2326464a6168098ef70bf40cf74ecff4ca2644e02968ea44e6ad1)
(br 128
(k 7 11 0x22cc7264cf1ee57855be63e2e5fe67845b1cf73fccf568c54cce4bf0f13ae1670a5a4852d899238192d4fcc715a3453fa6a870344d3b8fadc8c863c8626a0a063fe1630cbf264ff29c7cabe3e9889fa629cc7d0334deed5)
(br 100
(k 7 16 0x2533311f51956b52267ca467ba2c54d038c9d6948ff23e56d04c561e2a1a4f9899293e61a3160a31ccf42856bfd1f391134555aa7a647bb0c7c9274a49fcb4eb8987bca60644d033ae329891f3dd131ef3186b5455d46ada0aa08a338e4e94a9e267273e4ff89a4625ca7818cf0a1a35fe61a0a9ac65eecb)
(br 114
(k 7 15 0xeb1963163e6992d32d194cc8cad457cd48b6788f32d1f1f58f0b0b530c9cd3d3348531949c30d18e266c7266cf65867ca46399f354ed2374c4c585413e4949f34d5fc0c4b52985a428f92986a76f721a89a2aff)
(br 156
(br 127
(k 6 17 0x4bab4295aa225a68a99eb934456931789f294a0a2bd56cb050a8d0649a6653a26429164d8a32b596819d2688a16991f3a4ceb5)
(br 123
(k 6 16 0x4fcad5350349cc552545574a68af33e530d0c3949db2d4c42460a32e82295da3b55b1926681c8431547232831f)
(k 7 18 0x9728d06a9c2d191cc4f32c2dccb8999aaf09985b8c57a9ceb57cafc0c4b4e3519574fcc381a2650d131aae33ac51b0d5e15f1340cc353c7c37886ad86f47a9e96a7e41abe53e068f8af1ab13216e340c85c7c5ba0d8647c47a3f0b76857be4b715b0b3b516c70af14256a6457b44204d15192e6585a4295eb522e169090532e462bc75b0e93c2cc78f8b515e699d63aadc46b2c8f31e26cf)))
(br 123
(k 5 10 0x14308da192925dab0d11e7f996ab95d968916aa4f0b1aaa7c0d23)
(br 86
(br 129
(k 6 17 0x3491a4d5aa42cf9455314fc97113b299e860ce9947afc9b1daa08738f9c6b705b5ba9ca3286cd0270d697275235f9fecb0f9a888a9a8f9a7b1a2fdda3b53ac7)
(br 99
(k 5 10 0x99b54658a332c7399b1b0b217351f2789aa0a6bf85a2c42e831f266ed)
(k 7 18 0x455232ab1f4d4a726ae93549ac6410d295cc9749c9fc8c47a86932fe8332d7e4d8bf49e3e23d4625ca1ad4a31d34f0a365ccd9f0b15e8f92728285bac3b67e8b253333557e0b727658b90b775d0c5b32c8f67c4c55d46485aa4b9d215e29d46296af5393a7e24f5d2ba8b5068610d3f8991549efe50496a1a9fa634317f86b5666ff02be17293fd5d2a33193a421d2a1abd6b8a94e969164554647e66e3)))
(br 143
(k 5 9 0x2174d434e3544af2751314e415123ac8e3e61ad5)
(br 106
(k 4 6 0x25abf0f948c4c49d230d0b97fc84eb)
(k 7 20 0x48b2c65c8d214342fd964e91669a7e53c0c93a06ff14ae33ac659466995e2fdc6538cb818a32bdfe619d633a642de164351593a0a40e465788ac8e7e71927759157f849d6e63c2c5abfda338d4f4ce5b4d02764e27652bf85875afe1a2de2a20abf4cc5fc567e969239094f89841c9c32d7f0338d4f44c2d5392d47886a0d137f882add133fc45ae59e2350d4555e22ced638c761ba4a197f4a5d27199685)))))))))))))
(br 71
(br 141
(br 123
(k 4 6 0x13340c978a55798e8297c57946eb)
(br 95
(k 6 9 0x13b23a8b98685c548192689986f9216126af23b132dc29b0cda37d4f7ccfc998d6699be21653618b13996eeb)
(br 111
(k 5 12 0x13526a22e6163a76688f353a84cb4745494a57893618df0511d6596256a76f12ee468936595aab)
(br 99
(k 7 13 0x2be2a4613f52ba7a9c1860ab1ccc23a614bd86a88828c2a7a7830c16671306129882984c399c2c30cc285c0c508c980a5a57e2a818a582c5c9d897a9cad2dce169a2e152a764853be60a7d0ad818a5829f2ed)
(k 7 14 0xf93cd331470540c81b0c97a16768d15c93f66abc2359a1a5034bd8a4ecb9a8d924ed964fc8299d862842b88d02d4ec9216d116ced2acb911a8a962cd17764b2d5f171a68194e70a260e6c329cf32ae2e3cc9c9e6ed15f6b4ee3eb7)))))
(br 123
(br 143
(k 4 6 0x192a32bcc71373f272eb)
(br 129
(k 4 7 0x2b425d964ce863e8cb6fc652f)
(br 128
(k 5 11 0x67b7c67cbcfd15a548c95595e639727599e315be5ae5f1d)
(br 142
(k 6 14 0x13326614eff2f9be55a94648d3559be579623f596971fea78a6dfe66a09bf31263571727f9922830b9c94d385fa315bf3f172184fd156cb99a769594f3e8b16fb3c98bb46aa1658baca69ff2f)
(k 7 15 0x2bccf32cb931c2865664a5a72ccc65973413445c8c932d2e2c4ab1bf2b67869d365e162cf4be5a192ad988d54add70d17286c14999fe216c933d332ace12bb053b5419c94b2bb434ad6b54d63286eb978a315e97172cf6586599263ca44fe53412832f7e93958c67cac94ccdbf19)))))
(br 121
(k 7 19 0xb9699be4b99637d2d8cbfcc72dceb1fe2671d6396e98c0433e6675c14f95bc14e62c64d17e9fea29f275cbc3fd4e4b86f4c5336396f0329a7ea8a4b93325ec6c59035369e1fb0126751233414f4a6d1495d3eee37cff9686b16363c0c81bfcb74b6623fc7eb1cb79f8b775c5c28d721f2eb2736b2c54e6493340dfe2c59e5ba771f08b638b1679f245c8b172cf47c9b9f96e558cf37dd713)
(br 143
(br 91
(k 5 13 0x8b89d81a2a78b1c509ca8a97e78a5a4e99e9d9cc2f98623b3f89a76d32169f8f189abc42da777)
(br 100
(k 6 15 0x7fab51927ea697e9899e72a2a758ad97c5c9789fb5626a99ca7fa9c5794e979f457917519d65fb0c539bc8a9154fd5e226af7599e99)
(br 114
(k 6 15 0x28c2854ac74a4e12047527eaf2a469ae4638a35793aa1b0c85ac428d62cf22e1d703749f261afc30da699)
(br 156
(k 6 13 0x4fc979be8e86f345fe85ae425ea13a55e81972465be4054e41b0c69942519be85b1489b1c63a167f946cf)
(br 116
(k 5 9 0x10b1a65f98f0318ef14cd2d45489a96465594c6669daa64653196a2b1d)
(k 7 19 0x869d6bf13f8bb1c63b3ce114a50e3a5892d9a9c276a5230e0aab8bf0575fbacc722463a9482b3c9fb0c8ec56263acc3a59159daa62fd157c85745c5fb0ceb81b7cd32067594b8e8f926b0b464ff54caaccc75c0cb0c049fc7499a276bbd9354c52d20701131969d6a1c74ba31cad3ac9fc749fbc5122b5334761ad5206758eb28ca5b4ca5c0cc320753aaa322fcf1455191a32d808accb63b2f))))))
(br 129
(k 7 15 0x1332b476a67311396fbac2b6ae999d2294f99c9ca758a797c4d3f2724bcbfa08bf9998672c2c5c9965b92f5bc972a4549627695c72a033342c935f856cbcb729d016992f29d8f152825894a58c6f17e8b17e931fa6fa9ca0c2d5a5966631cbf809861155cbfd3331e725b9cb191aa7ea5e5ba862a2c729a97a9c5fa4c63c2c94ccc4fd7f1556919216a0cfc5465f31157158092f2dcff30cb11614bafdcb17)
(br 133
(br 103
(k 6 13 0x58906265a6971fac7132399423ae2e6388345936b71d62dd2e2dc9769afc31e2e99936b916ed132c0a6b1999338b916659a2a3)
(br 117
(k 5 11 0x30cd313234c27987435ba661acc323a837494344e5ebf23b1724ca3)
(br 95
(k 6 9 0x33b4cc70ba569322bdd216d6f3f15e4fdfa2bdd23265e658ad5bc5430d16698a59a76941a5c4be5af9)
(k 7 13 0x11699ab4992c4d108b749aa136a551ae2c327e6983a95d46709a2b932c5c9771bcb1568536ef333b4c36a8589bd96097154ad132832997856d05fac703d30cd11a2b932dfe34e5e1cd2e2c4beaf12b698f9898b92852d4bc7d1a6395875d0e561aa6a1a274129aed0a161c158e41adc51a2a1cae9619a25c9962866ac4ca324c7330cb929661cbc95b2d8e0e5a5b0c61d0cfd17b9fc4d6f17))))
(br 139
(br 117
(k 5 12 0x26618b3386d346fdace52dd610cf5896e66a57132ff153252f)
(br 157
(k 6 11 0x33c67a2a970fd868fda6a624b62a76a0ac70ad7e94d8e8fd80a0a95b7c37e5a8ea0278c4c455bf43)
(br 152
(k 4 10 0x1ff3f0df4068650e9a399965fdd2b0ccd2f)
(br 137
(k 6 8 0x6fa952b2f6b7a7b2d1beb7d1480a3a50c8eba462bf54b3326624dfa5b96f3a4bdccec254533a1cfc7e87ea5e7e65a865854399896ab5becf)
(br 149
(k 5 9 0x454b58afabe9a2bdfb330ff99d2c358c3a690630d4a4f62adf106cf1872f)
(br 161
(k 6 10 0x4546fa2a3fe7e8693f35e0c82842a8c66986af15ac74489758d1d86997330df568df5f98e4565e65a4c3f5334b844a2e7e2e5be498ad518be4358ecf)
(k 7 22 0x584ff0be4769eb5a1a23a975c4b5b94f127f152ac5313ccb0bdfe1ff1d6f8e5b0dccaf1d2519cc96a7e6f95e934bcb09d28a831d9f897e8a720daa5de5f63202474e52de9a4565ec32be25dfa5358a678579746f95f151faa52d70d2246498e9318e7335863c04fd324bf0da235124561aaf1cc7ebfca6618c33959733)))))))
(br 117
(k 5 8 0x2e4569be4cb3caf19eb725ec91be678afb7e66bf)
(br 91
(k 3 5 0x5709969b3c45a9caf)
(br 137
(br 103
(k 6 15 0x50b1c6fc5463cfc63ac499162fd18f3332c37cb62c66665a5c2c666c941431cb9538fa4c9dad30fd99afc2e5a6ab)
(k 7 16 0x22c9f87eccd2ea713c9332c31632829e29a91525d9627f3309b99a5ccd14a8b61b7c5388e2d899bfcc34b9f2658beaf0e999aac356664cdfa7cb4c7086b1bc7eb863a13fc1c7682a99773a9159d85f94a0a29df209c6f3e52614c692da8cc144b87f2999b1c384ae37c7534c33a2d3b8a8ee1876f34c94a0b334b9f2bf0fa1caa78a8a77c97e579fe498bf2f))
(br 140
(k 6 12 0x9f95d3b11622a616f8619846b11e7e3ee0c6712e27f4b519965792b6186da9a9c4483cd2dbe528bf2e55e39a4c6f8a3a1926a98b12e67ecf0d56199ed3)
(br 138
(k 6 15 0x12f3322d41132578ab5c941619a3394ec8e929252c94e4cd316664a5329d86715d4359d3b19a93a091d68829ccd4efd2865c929668f16198aa9b7c339be15d5e5fb2ca5ac72f)
(k 7 16 0xdf2a33324d6333c5a6664cdf29d8f92c59e37e632914628e7e59ec6a08a7a8caf1e2df12e94897519a6cf0df2ba4c7ea72a7a58fd958fda987d3f4d12f67e9a731157690ad649e33914d7ea866fd04298d2d5998a5bc49cccd419e8a5d365f1d28230cab6f9a64ccdf6aa5f0113325a9c94199d0c99aa4a73163b05)))))))))))))
(br 95
(br 103
(k 7 14 0x1dd2748c91a4e23a977f8eb82a2ae9404998a78aa3225da6fd28643646b1add2f32c748eb0eb4eadcc93fd163acd353c69daca1bfc5b4b891add3614e666588393c2c5b92e5adfa2d94e16d969792f69c4c7f8e6808e51fe97998b1adc574ce7f17)
(br 117
(br 100
(k 3 4 0x2bc55a5ead1571b)
(br 65
(k 6 11 0x42c89a176548c76c3478ad48f987576068291d5061620a3f2870b5befe28629c2d0558ed6e91325dd4e11b1f1572344cae4b893a26a712f6f1bc171d6bead986df)
(br 77
(k 5 10 0x29a8b2d563514ed2c689a028eab64063edf20657d6f2f29ae518a2de5e408c5809425496a99)
(br 133
(k 5 9 0x2b45056e16aa9284af8e91b44e021d43c4ce992bd5a8b1a64bc8d56a0a5ac5b8e9865360297)
(k 7 20 0x6fc8c6fc65211036fa42ad2470d1f2e50ad2e6b74860648e0ae94745385b9acaf8aa021bf23829158ea5b570ab16e5353dfd6b09fa2c56c0cd6579574325255d7f91a03330869ad4e558ab6f86ba1c9c6f8532bd86698e6a185394c733950134cd647414cdf0599c6c47666538c7a2e3646d6e69c4c8088b5be0689cbc8095a74891b7c86dad13539014355639c7c8ca3f5b)))))
(br 141
(br 159
(k 5 8 0x49e066b2622bd8e2266f3382312d4e30d6e8b34c30e2e1c2af192c344cae938369bd8e93)
(br 145
(k 6 12 0x1161bd4e69d3c0d673558c33b8b7458ad219032b4aac55054f51d53b7c45b8c6f94f3322a6fc5c53d170b)
(k 7 19 0xf2c53848d34c0b22e6fc05191bf030da45c2cb70da53c8b85d544769efd045c2e3ad1206555014152d44d1d49d4b5be9e44d86354adb5a1a1013ca4caaa630311743202c36f88edbd01585a21de3e15a772dc0b85be42aadf395f2648b5344aab7d318e8e14c65e5c6be2034d474e18b91d9998b49e1715)))
(br 143
(k 7 13 0x4bc83404ab0bad537c6f96e6395e37d3670cfd0d0d31a7572aadf4be065790399a872320248d176fa76719fe26ce134c57b958d15ac93b51d978832de86435d31512740d236a8af26c4db1e5e398a693aa19867696a54c0d6e2ac80a6d4330dbef9)
(br 111
(br 147
(k 2 2 0x4fd23)
(br 137
(k 6 12 0x12d4a499d5496c748ec048ba3a45ec216a975948ba18a7abcfc7e85a964ad2dc97bf6aa2caad2531d4fe86808e14bcfd62a1b150ee25e7ea2ca1538a72193b23)
(k 7 19 0x12f194c55315b3b3b53327f01415554bc18a912b4c3948c3ca449932ad97a6680c54253878aa67210938190310349c544bd444be0ec6b5963a58861cca19fb6399915ad93f8298618a46666974851529b318095d2b2a18e69e977a6987332034b8e89760d0556e7717252a18a8d85432d64282be43594e1566b2c73f0ce8b08bb1a9d22999458ba4203b92e6b0bea781a67632073f3e5215696357a3b23)))
(br 139
(k 7 19 0x3fd031cd2d05f45b1d632666592fb1abc99a9a0ac7ea1b4b0ad2f92285992899866a95f3321703a18c3203632170344e5e192a193b03474819874b2bc42e3b3365a5cbf8a1a5c65b950131e66979434cec62d44bcbc394f2cb34607310e581c8c7e94f24ed62b95e8a88b25c4bb8471c8cb5a1cfc5a51522ca781a460c689a1617cd6971bca72c661a2e7eb7)
(br 137
(k 7 20 0x4b8ff57d3bab84bd5df291d54919f30d0fa2072149df2868d349e46d52069988ea533355d5357d3b2830349e2a09d56a5d3240df23b5339f8c76a88ec2d6e91d0c4d52e3863a5590b384a0c762a40453515192ae46fd15594855e530347501464c54b4c72aad38a903bb8d391cbc69aaea197f9998e2aead2aecb7ca5f6b)
(br 133
(br 128
(k 4 8 0x3f5312dc8ea5c9948c91cbcf9)
(br 151
(k 4 7 0x40c818d340e2b552ab2346445652c9)
(br 100
(k 5 10 0x94dac4ce53432d7055043b92e992a4e113fbf897a0a9e4fed6fd12e49d5ecb)
(br 142
(k 6 12 0x4a449d2f6b2965766696a474331c2f92e91b54468a9a68b194bf43694b4b87e25297698e993adca196f051a6e10af61e66cb)
(k 7 22 0x2ff0314d5fe7e69abad39c31550cf161d5152c50e066aa9f292872d287332976b040e9ab727474dac4bbf5065fd27272468aa5a9996249b2cc7123a193365abc574ce265a62ab4d234b52676b09193b2cc1bf543106ff4b98e3788cadc5bd3c4ccceff4588b5783f32c53498a1a5dc2ad)))))
(br 145
(k 6 11 0x133354a08d5c18d3b793f99d5c418677e8be13986a70aed8cce278a745a66a694d72b2c4fce534cae2aa9168cd30bead404a930d4eb70e5a6abf2f)
(br 159
(k 4 6 0x16b291930520b274d54f)
(br 147
(k 6 16 0x10d28665c0d5534cd52dced206a19965ba5c7fc855b207051197fb8c99a871d14381be42a6a1abc937e94e139ca96b0e659a715)
(k 7 15 0xc32e656d867ecbcadd5c49d0cb18abd4cd1d0d871974b8a921455f2af0976a9fa2b62a7c932d326286905908b1897aba86fd8acccab9965ba621ca64d0468a1a2b6822c5fb292e250cfda0cc44c45bd04b156bb439652a19db33263018a8a1c54a08e599ca461cd5018c9150edb2a663b529287418aab50135642828ad2dc569db2919638cd529d8917c7194f2f24d435692f80c8454c15f303))))))))))))
(br 113
(br 143
(k 6 13 0x4553f294f92d6938991be0689a364fcaf6aadc8db0d1719a61bfc91bdcc915a4193174992998af61851ba62ec7)
(br 87
(k 7 15 0x65c8c65cd4a094f65c2cf950c1d4d54044cab59a3549719c82a24f921699455861f252932b50eeab41596ff04b9d30b50d96519568c972b723b1b0867f8e1b1adeafa372f306829052521f91aa29c282d0450b0e16266a130ce91e51950d2745636c71faa68cb8c94382a36f7)
(br 127
(k 6 16 0x1031927b9f464a84475ee1ee5164cc4e9232c3192518850a364ab5413de86358fa146c979851bcd62465fa2849b6a9d23a4fd2ae55942265aa2adfaa362890a676b0e59fd0c89d5d153dd8697)
(br 151
(k 6 12 0x9dc0d1307327850ae5263b881cec8ac4c49d3d4e44c508da6f458a722d363a586c70b5818b58d9728c9e2618a163add231016393181a46f7)
(k 7 22 0x989bc44dab3f30d67081b567e8ab1279a9a8d841a82a19aa318a73f3ccb929d1b93a764d8e6216a305f85c9ca746c7e9ccaba799646d86abadc8aac645e366187c9bd5f56d3148489a0b170df030a3379165bc6e9e858a1c5c4594e8a9fa8cc6c45cbf0b0f317d164b94eabc4c58a4ca08fc5b82fa2e3649b0d6323685c9c9b9fb1c8da4e1e56b2952949cfd0df1ba7a464145f40e7e31e86f7)))))
(br 143
(br 123
(k 7 19 0x8eb0c3569a7299255d563255a3c96a606366fa9c5597217d5a2ae36c715a1dd466fa0a30e36af25ed10df9492f192a78095b828ae1aa677f8c930d5ea523a978ad4e6069da368c8ad355ff312ba28e06948c36fa7a8ea8637e0b230de29d861bd46a18ae63cfc28e024e54eeb)
(br 127
(k 6 12 0xa33cd171d24cd43186e91f2d534cee559433e43b518b92b43bb3cd534536af40c4bcce192892c4c31bc99be458b3d15518d52d66accc2b30d4b4bd5ea7)
(br 133
(k 7 14 0x30c0bd862b62f93923398d133adceb45c54c0d8ae8b8dea344c5b932404a34a9d272b0c30e728e9d22d95a8d9ccee066eb31d2716ed3099699cc50b0c899bd3f46cd6af28240d6b3c4a2ad4d15180dc0ce67688916e75344a95785f5046b1ccad20aed3c58e2dcd167a6c15d461366293fa0972a3354ed45ca09aa8b8e672c0cc305e2f9aa24ead769865cb4d6e83)
(br 141
(k 7 15 0xc63596a4e4ad4059a4bda609e6b2273340d9262a9c53b1c55866a9c6f224a118cd6a19a663adc729a682992c326644e0a193139a9a61867797abc5b95e732d63e461c0d0d454eb14d4ea195e9998ea3)
(br 87
(k 7 15 0x649bf013a4d517261a5229ebf0d0d6748d5af99e978cf6f833e869aa4e633b986246774bda618d235b86725e4c8dead0ce919f263b544159edf13f2196a63abeb74d8eb3a4b755c4c18cc3267131beeb48cee5190144d2f53c5ca5a6673)
(br 99
(k 6 10 0x13509b69ca5050dfa894ec389b97be4a889d97cc497c544bd36136df6786f94ecf3b8274189fb7cc334d6e55c4c4ecc34193b53a6620e2717)
(br 103
(k 6 19 0x284b512344dbe1fbad1726489ac44689d58a0ae9247572963bd0d2f0eb21bccc90f353b4c45dbe73021b7cf341572588b93993369a6c26c82c4d172adbe4fda6a5adcaba4e434a775a664ee2ea3)
(br 91
(k 7 18 0x1051bf2d4c57710c5b50c82cfd234ec29ed727464e50f94d923cc9861a252d34cd0a755855d0536f925ea9cc480b0ea20536e65f3634354ca7bb95393a0c6a95348eba356829b30e7e30dcb030e619dca8a90596a7f17202939ac40dbe545f291a2a15241606bda0c475be9b20a6b30e7e96c4c398ee6188ea0d294ec2f1de26978a779946d3)
(br 83
(k 7 17 0xeb1be10342a34a58c81fbaca5508df828a12462da0a8d51827a74819e44e8ac6313a8199c5b17d56c521a4565e4e6061d6b940d5b799dad31461d28d264a5698e9828f3509e213ac54e49116cdf55b4446846bcda6518ad978ca34d0220dbe3cd4a146f368ad4b11aa80a7216adf558ad4c8df58b3497897ab4278be93bce06137034fd3b2771734d46c90c9818eb6aa5e0fdd23ad06c3)
(k 5 10 0x10c2e48e2b4b149d05202c33b8eb206759dd36a319c4d86a99d235c8ad5a89b4e84a99da2ab))))))))))
(br 159
(br 123
(k 7 18 0x232df2e53128482a333940cb5c2c4da64c939407541a5c9d6286fce586299925ca8c8e9acd34ac20dfa9ca02828575cb3cc70c5172918a19098ed51acafb7e0a988629bf1d4c5617f9052be7fb7d8f8c94d474e1265fa37e06a7)
(br 77
(br 99
(k 5 8 0xd54e5331bf4355c45adc468c3296b73f4be67c2d5f)
(k 7 20 0x9c92699b7c9995ce5033ad5be4cd2e89aae61afea70ae339154c54ea30deaf889aaac9345feaf1337fcac28d2ed320aeb18623280b7cc3539a7030a364851b2433b0c6b4b8a70b23af3053c162681adeb5ab6b748ca19191be8eac501414455beb97f85bc75e65ec475bf392bafd3cc5bd0cb0cccd3898a5334c92c4a12658344cad4ccb90aed14ae16cf))
(br 83
(br 127
(k 6 13 0x8cab48cd8d05233010c58ea069ad346695a44c835ca073912ea98df22e676b0d6c930c72a3a61aaaa69728a8b530e727e992466063f666a3)
(k 7 17 0x122419db234ad334041336296f056fc6d6334cc320ac71f3153f48d91d41482d848ec6c9198a3563a68ce4e16f91b18c31b7cfd3858e34c486aa48d1d9ca66df67c4c4cdd22bd1b2dc63ba5fa15ed52de0248e2a06357c8c9356f1653d232dc1a4bf1b6294d325865351b758a2c6e6289c5c0c52fdceee41962c5ac65b96375986899234142fc6d1520b136f891a0e4f03))
(br 65
(br 99
(k 5 10 0x11d1e60bf4f7ea0a49c5cf91bf2730c1165f1e66f3592616e97679a713)
(k 7 16 0x4f50b24c4663a44d4244d2a5c91395897919d64662edf0ce6f14c3886295dbe33a8c1f55ad30e251885a8d175a99249c2b9172d52e15da66fbfd131629d3ad5a2d5265cb3c51a9e53e2e62917918ce28d0b2f8c50e93294240972a39398617cc36fa560a393c14fd45c8b798a955c628d12195a972166750c314d685a2e26272948ad2e59f0b142f929b0155cd53f4f36984e64f0b44e06b7))
(k 7 14 0x33a4c7c9be22f4346c35bcd052fb1cff13c2386f639438b86b49abca1b3cd30c56f98e619a65295eb70c9569d25dc1bd1735a0adf057576391d3947f99d8669837e722b6c28ba866b40d6e2dcff6783799e9c9acb519eb7798f32dda297)))))
(br 87
(br 77
(br 99
(k 4 9 0x8b19e3accc9319f133b55f0ad67bdcab)
(br 123
(k 6 12 0x37c86a46475be4655a51ae439a24d11be971aa48d193a91956a02cd2d48c93320b43678999cd2ecb)
(k 7 20 0x19697139bd8cb37c9cc74fd516661dda6cf35409746932c92e4a1b3d5a589a244d332c47324d452d4a96f8a1b252f37cb95191d0ad8aa3a8cb24d17e9aa5ed4b44d5756c45d0d83658b5a273395bfcbdaaeb70b96786fb0ecf22d415b9a25a9a664952eb1923b63a147438c919339455b8d19491597ae6514cf28b335be264ce564cd5249c2cad94534465ccd8b4ac5196eeb29ced1a3136795323)))
(br 161
(k 7 19 0x1fe8bccc99d5d6f31d270973595668c54b908bb7a2e85c8ceb17f3b96f35a4ecf0ef1b1fe28c42d924760a5aace5b8913aa947faac469b50d44c89a2f23119a5a66cf3b8fd46c5a9e264c4ca58aec1a2eff0ff8cbdc64c15162465b33d0b45cb726727266f71ef4b267634bb2c1ad5a2b5726899e93)
(br 137
(br 73
(k 5 11 0xb510d9ca5e23b34d530c93b2475c6c33d4ec719eb9)
(br 69
(k 6 14 0x48c2617a0a758cb1ad15416de0bd4edf3e48a87725eaeff4cc3262a97a0ac72ac999d691a5e63a9f17)
(br 85
(k 5 12 0x3bb2ca106f99ba4d548d5719ed324eb70bf1b0deeb0574cd9697)
(br 75
(k 6 12 0x16f0cd23454469daa0c9c36ccc32c66648bdb7d9e6b3ac65adc97b4c3a666c314e3a59e7e9a6568ad6496e63)
(k 7 14 0x33cc7330867cd5c8948d2f127b596c2db0c2fc6ceb1862c433992993e84aac431a94b9488ff19269c8c4cc544cb3c69bad026b0c649cb73f4c745c8624e4315ab7344cb4bdf21ac4342c6596cc34bcd345e460b690a5a50b7d2b0a62c59650cccbfb4d9e474509a682b3dd22dd2f8d87496ecf15ac929cd134dd677)))))
(br 101
(k 7 15 0x86c8c978c4a3a91ccc91c6cc77e91d4360b1749d53187938cf434e999ae697a3604b8ce4eb9a5e5b24f1b08e4645d865542d8eacf3e5463c58f0b19e8aa1a3554e4beb68b88bd6d860de4551d464e6cf30d5ba9844c751725b0d33e5656ca3129219d2c34658385bfc8d81f4e7534cd2b5bc42e669718e1a52d5313367c34a6c16cef7)
(k 7 16 0x1171be74aa6cf15a97b247cc6cd51057bc8cc70571ad2350b0cd30b51332f498a14150d2ab152d68b999333a5862d4c930cb958c3ec5450be54621b2f414d514233d1551ccc999153f65f2b8b9a640646126cd1424050d918a1529d24362b178d9014644ce03231bf051cb212438b10150c6c5be9a4bc35ee46c61c5cad37cb511acf34dd6a71ee93a670b)))))
(br 127
(br 105
(k 5 13 0xf32e51301fa827d14a4d91a8b0ce9924d5a679e6559a214a51296a3344631dc9944d8697)
(br 137
(k 6 11 0xbba5e6767ce54ccf307edae667c861cce869786b30eae79a5c2952681aae26ca5998d13154e359962328b126b51872d4ce2adf1921725b1969313c9b139a8dec5696b336f9cacf)
(br 83
(br 139
(k 5 9 0x18a670e54bbccc31faa312e6299a99a2a61c0c532e6cb)
(br 138
(k 5 9 0x64c0d4b49cb5ccc94953585be18adf7e8aa99e7225e5f6313b3f606a5a668b25ee5)
(k 7 15 0xc53e4cd30c3a64e7e8c39c8ad658fd64851b25aa52e5e20cf72669730e5656cad90c3467a564e4f390c147e8934cdee344cb6f833b1433b252f3cd2e29af7618973ccb94bc69485464a55b3cd53988df32c51b24b1679337cc744b9515a58a5c9961970322c65bdd4a40cb1196c93556b98903618799475130e8b67c644bcf38e8f733e3301)))
(br 75
(k 7 16 0x18b33216648c97b854b7c315be9342c6fbdcb1619a2830a51e66fab4fd344e91d27e87179ac506cf1ac79aac54879469ca2672d16ae5545194ed922948d2324ce3a58a568686341b7c6fcbc07aa51d63a2963256e0a86b5586688c537d56325e6358569be1854679ac59e9b)
(br 103
(k 7 15 0x2c6df0f75a972930cb6fd0c3bd5cf30b16f841b7d7279a6c2e4ee8b2c6c907bc7505325368aa2f3308f2715c12a5087556cb42d5074319717405332b9560decb285392ad3319743405ee49856ad4ab2f9333dd36a3)
(k 7 13 0xa90ee528b5232892c450ccf153e441a9452c1526cb4ac90a3a3e61a818891ee99c75032b698c6415c358661e2a9b11d3ba3244a2a0f2896587b9dcf9334ad2351541a8c56c8e11565d8d873cc8aae49b5ed03338a57ba66ab))))))
(br 103
(br 123
(k 6 12 0xcb12755d9654d1d6f8cb9c9432a72b34e5e136b17ec35230cb56865ab5364598e688cb5a8855cc2c22cb549c5aaad966f98f0517301)
(br 133
(k 7 15 0x1424cb4ccd2e51708655d432dd0616e9969a6608ab739a5c8b09731d6e1d68a8e648ab6665c9a22dd3295a6c5b85565ab76892a25a75ce54345c973956a669922d55a1064c9a2b725cc94ccad4d98ea329e2b47344e6629e97106b5939624aca34d85b5b972cb)
(br 139
(k 7 19 0x53bf41468374a02c5d2c968fda59268ad346b14c7716eeb1fadf1bf231fb3329a6fcac28dfa99b2c7ecbc2c52e24d8e5c96e539563a52f75949546671317222adf25ec6639627eb169d9969988ea5e2743)
(br 137
(k 7 16 0x2c4284b6f30ecab0ad2db2c4eadd4308661c5cc8482a6b2715b2d798979c89b2665e2d6a713dd226c975bbac106a71069732c9b16e35baf0e1fb511294ece51d405211e515bd8790e15aa5cb610675a9e4e2324ea4eb549b7c10dbe3f450b7c7ecbcf35396e1bf7b4d8f349956c71be3a54332c96b7d519485dceb438e9fb330c774a3a4a5234ed6e48d1d7e88a92e6b18e5ca6e5ed3)
(k 6 12 0x2c4b5325051a6b71458696fa1931ab84eb7e4e998e950e2a9cc8c9cc052f25691992a285ac853314e106a74e921a88b7b1c9d2d25a63cae0a5886396e1e563194d5faf3)))))
(br 111
(br 123
(k 6 15 0x4a61a61a02974ec4be9a32dfb1d21b272031b48497aa68ea76589197e91b80cc481a5e7ea945361b5b12e57d4a4894e32d6a55c145194e7ea5723)
(br 141
(k 7 15 0x31c454f9295051e5262389363b2ceb0d6b748d2b2262988996cc6509051725551d2184f31c8c7cbccb12768296a50c0c3cdd7133589da1a45626808c782a342a5e6a1196f1458b53cd010c579a8431ebf0520af12272f49a9c1ccce4ec4b379314348a99a988c71564e9e96a409acb92dc2998e8b4ad4eab)
(br 147
(k 6 16 0x1870a782b14b92c479adc29e1b514b4c70f36298e96c652b454fd1772beeb22462c8cc74554ed3a5a378eb5456f130d649b2d63)
(br 137
(br 145
(k 6 12 0x45ab4ab8abc84fd11b394bd1622cfd4ea9c4e4d655caba2a2b61a9eb0a8b86bbde0c82906a745adc90a72c3)
(k 7 14 0x1515051715b3530f1d414b79965bcb48ea73331458c89795aae556528e89709d4bca52b4667215c9ca3a47539404ca475d295a5c4a51d4b96aafaa75796852aaa96ca452c742b52e8ec5e664748ec651369151ab8a8c852b4cd1d2533953bac4992e8c9834bd612a7294650355ced4585c52e78d555d0b745d5d3d57d533ac94cce5b15))
(br 139
(k 6 14 0xd6fd40d6e58c63d6c2fdbd562dcf3518ab344ae25f162dcadb1ce6758a1c058630d2683276b892d8ea56cb)
(k 7 22 0x2ac8aac69ca9c9d0a7332bec18659729e96b6322c8d4be2a244ad0b7b78eb2454ec1c56462460a12e91a2a9da0a506536312956dc63229c20d4e8b9096348c45c3453c85199ca662a68ca6329294f9098d5c94a855a8cc852fa88ab1e56326b19808830ad91c35014ec0c53cad2d075ae4a8b1d312d60629c469aa638b74ba63034ce324063a4e829f0f032751d13a41c16469684bc05233e656f3))))))
(br 151
(br 123
(k 6 16 0xa6b0c8e91b4ee1a5344cabe94c3462c0494c64fd98a9c908d11a294a5d6b86b2c72c2c24cc318686a2430c7ea5538ad4db1c69aa72b2324e51d4d9329589daa70d384a553d6c619a64650353c8ceb)
(k 7 17 0x2b6a34542f89abc662948a8bc69a9e86d8ac0c40d4a5aa1a2b36f0c333c04ed2d461c36628ac6d130519d70b58c8087548e1690c0d3612f03658eb42e2619c2fa4626c5f5a85f50c0d1916b135381c24f42cd645aae0fa771369adc4e54f29f1748498c6d0d454f954c32677030de8db0d4e4659628e165bcf3186a0aba3f5c25bc54509e6948d56996e65be62629d151291fc2d1d4ac3854e61c4d36c7))
(br 77
(k 3 3 0x14f3912ecb)
(br 123
(k 6 15 0x266a710d56d4e3590633996b398a4592726b034e50b98899a8c466be8e91d4a616b7a76cb20a671972b4b8a39190d46dd66f)
(br 99
(k 7 16 0x1bcf92661e66f2c6cba794b03101a7cac32e663cec6146fd5fc4bba4f325b4d203310df03296cba785352c5c1f2f30de8287c9be061be2f4f53b1e65c6cab96e55c8e9659dc6c1711b37bcc62b2cb77ca2e22c532dd4a74c4c53c550b)
(k 7 20 0x22ef30cd01345d664a9cb1a0c7740c3cc9f4f06f57d06730838ba061bcb7a7a1699a8c99a06cb2362250344e9e9305bd8a7ec6d4b56d4e899968b07585a9679b4c8db0c79afe4eac6728819bcd5a786f5b9134198642da697))))))))))))))))
(br 113
(br 79
(br 129
(br 75
(k 5 10 0x2b62aff2868cafc98c2c7fc4465c3cf753c8a8bf28dff21)
(br 167
(k 4 6 0x20ac739c6a95d98a0b214fd0f)
(br 153
(k 5 9 0xe11c319405214c50f263110c770be42b5438a943989fa324c58893190a1eff)
(k 7 15 0x22a829d2c719a6aae44558eb7324b11057fa9abf1926397e589bc445562e4bf39cf743e327c87fc56425365e2fe368b0ff8a91522ae1909453863e3f63618f1566ab2335153f44559b4198a64458fd08b7fb2cb78c8e5466227c9314565e4c5059088b33636a70da0a37fa2d872dd1b3862a3554a484e14551b295f2b51ce669aa5b97ec39ee878b55063e39e373f))))
(br 133
(k 7 17 0x8da024060a62a5a8a9ca315d246cb3262c522dfa25caf6587ed665f0f14d569791430556543142e11169b21e8ca1e82285053348db844fd37314c9052849b3348525586c721e5149fc752d788e14c5f31f20a334fd17305a288298eaf1169b8e91b989234769ee70314f1406366725c80c3d8630d0e5c98ebf23e575693a55715ba691570cbc57b2e1e4554629b393e4e925afd1fae11fa994ae7eff)
(br 135
(br 151
(k 6 15 0x115116a8adabcaaa3fe56466e6c39867e88ed76a65ce374d15b4caa68d901618c765b8498a8259ae65ce36f3)
(br 169
(k 5 9 0x454fa62a3f110a16691d62bf422dfe53e0241b547fba44c9aa749faa696395a3f57)
(br 141
(k 6 13 0x1fb5547cc54643cca6335fa3baaa3f58a8f88b6591d74a94a48469cde6638a09cdee3f5e226b41498f16598680cc4578f1415014651661cfcac8c54d6ee0dde6b3)
(br 149
(k 4 7 0x16356d3329a3f4ff88ab21fb639adac446d757)
(br 153
(k 6 9 0x19afd0fd8eb5499115a6ac711222222c518ee13f63a384f1263118f9418cbcc8a8aec75fa4c94a4560a1368b14de6cb)
(k 7 17 0x1112c626ab94596253cfa4d5a25ac75052d298c649ac845a6ca909ca30972a8a7b3f0d18ea5a9899bab92ea7acca790e5acaaa9f1d466c7830a539c7cbb91da790e5255753d5db1dcc4751158dfe63a9e4b911789ca3fc728b531d2e2d54a7318a35632acaa272a7a98a5b63799153571d1398eadb4d56480cb54f2e73fb5898c54e12db0553479cb6af5b))))))
(br 143
(k 7 18 0x4dcfc8c95359a5e6a88ec452f4ee466154a9fbdc8dba4615234760a8cbc433843c8d835cd435acb328d1b18b3b4fdee70bcc283454d5534edee74cc4398af9d9338e93346cf77093398be463a7670a8a738af46d117899a98c545a95e35419d8a536a6aba8e6613a765acd120aa550c9dbe4a9cc5eeff)
(br 127
(br 171
(k 6 13 0x2842beb63e53130e5a2fe5f11294a0aa6a68ab136a1a2ce1998ad39a7655543578a1b243396a2bb15462bdfa2bd9622e5f15)
(k 7 15 0x5fca497e28ce9112f362939314fd4da6a2ba7ecfd412e2576624c67333a1c7412ec5999439c8b5d6e422c3334e54f4ec533ce5a19aaf3ce565ec3cd4399cb663112b6172f328cc37b8fd20aa1a8ce14ae7f1925a1fa674595650ca62d4b92ad4628dce1fa5696b50e666ab349b1aab92d78730d5e22c5326645a329caa7430ea314b96a8d59ca8c4cd46fd9fc54345567c942cb1c256d311f3117b97f2f))
(br 95
(k 6 14 0x1cca909561c55f242a325c89fb0d1d748e14751978861454f1186a94653b31ce121456c760253c438e659b84a77ec6c97)
(br 138
(k 5 11 0x276af16a1d30515ac9639e2315334d4a70b5688cd6292a53c14f118a3463af973c6c97)
(br 151
(k 6 15 0x101959017b9d25bdf2788c79a8c764c6d2123719098cd52d7b9f274a565796e7e9e3112368cc8c142f78da424d8f78cbccb5)
(br 115
(k 6 10 0x263114746693114f357e88edc43463af9829411164766649c167f1b24227f0523af98da7688cacb353c5c6023162323)
(br 91
(k 4 7 0x1cc35ccd1128d6326428e0b1b)
(br 141
(k 7 18 0x4145e5fa3ce0a2b60261b342e60a1ad4262aa4509ca88ce454b24829f21f28d96a722a6424ece2709058e8a19a9235368638566344a5628e5356d629b058c8a550662325334f4a6dacb58dd0519ad10cd98a0a793c622414a10d150acc54b15faf7)
(k 7 14 0x4cc5652e788a2c44cd8cafe9f8e19091126caf2ff3930c62b54fd8e87ec74b5c6656f75bc2e68253873ab8a7c148cc76664167e28a4ce2280a32cd2661aaf34dc7488b0c88a33312433b28a7e8c52433b1fb4582d5ca296f82d0dee55d111c4ad2233b50d1d4655f23))))))))))))
(br 91
(br 121
(k 6 11 0x8cc9d1345c46c83638739393689d3c6755c4194693966558a58b9373f1335193f46d5732e0a8ba271f)
(br 129
(k 7 12 0x49d412d51724f1326c4664e45e265c8b1c9c8b97d064dcfc90a2a8ba8a82a329891949d05729e31f1ca4c8ab9991b53872cc44eb053f5c843ab429eaa8325d172630146e265aafc3f5362f5e24f56a7297f2f)
(br 139
(k 6 14 0xc712e294e513d1329ea33851f9fa5647c89986e963c1451c6d2f2363969ec38ce2c27497d3938472d3d1346e7e2865e165611bd7f01)
(br 143
(k 6 11 0x2f46a9ca46ce50af55c745ab862a25b278584ce2aaf46e26f9464e91ce8d93b7296f1373f4ec455d278abc99b1e3b05)
(br 151
(k 5 12 0x2cd428c9ce404b395a425a9e22bca3485117cc6c5155e2be370b23713)
(br 95
(k 5 11 0x30c244c32d967274046b11131c4c7358ca089d265330d76b16613b01619cd0e2796a539cf1b)
(k 7 17 0x11d448c15097248d3655abca0a9e998ee0de20a4357ded21454a7a0333097bdcfe261cc990e6c350d3f25e16af853d42871e4e74fe36c70fd3788eabd8e0dea10678e8eee78da8caa8b51d3292f63a98a5a0e53986f25e7e6387e55474a64d157c2d1957ca7a569fc6c95b85331554e6f6c1a6695a371329dfa0fd85a26539574f28c670a385a373f14944d422b67a888b568915b3abdf327)))))))
(br 135
(br 151
(k 7 17 0x24c1bd2622e3a731724b13ca9ad71338445b0c1dde21e602509ee6189e9b16a3f519a691d334c332ce1528aadb50b3942cbf4a6c04e13a62a2ceaaa0295a1674c55822b6a17b8f747566af29a4498e8ea262865217aa98a9822b8774a56a3fd324762e405867087322c45c54c130d5e47566bf)
(br 141
(k 6 13 0xc12cc829fa5dd3547c9aa1d4a2b36308785d3d663c452a2d339f982af0c343843bf662578c35996f60a7ebf09914b053dd265f8fd4d5054391d45b1c2fe024d5e25999a65c5c45d772728b638e6f3)
(br 121
(k 7 13 0x4cc26e82f722d171fa266fd1fa909a4b1aef5b3c495568cd44d6a67e2e55505385192668b9164c8fd6882b4dcc460ba5569713219c6fb1917264e621c6f63ca51638ec5d2e2b6662d731172529338c9fb1d14f4e519c19353f6d6c7c4d16c70222cd3893654aaf6318d2e27a9eb3)
(br 171
(br 123
(k 3 5 0xa6a1c4855f5b32d2b)
(br 19
(k 4 10 0x178608fd863989e69d6613d969707d1f)
(br 89
(k 4 8 0x8717b93d4d2b53cc30f143c2cb1a6301)
(br 67
(k 6 14 0x164634d44b24ca10ce8b1165312e7325a12f29c6a42554a19aabc57c7c7f8a625c54bfd16ab0ce9b222c3)
(k 7 18 0x7e55894bfd1661a7e671fe570988e64c4fa70a5aff54ca0b4f274ac709fb132457e1a2674d8b10c6d52025ab04f1619034d4f130d96970697f84595b5a956ff5f936415962b9dc1f5554d866618570cf63498961ff13318a615d214d54d1ff0b458ff22cee5ec66a5c3f4af2b58ce62428ab1a4a64effada3eaf)))))
(br 101
(br 123
(k 4 7 0x14d5654f4c4579835acdf5b29f2b256ff)
(k 7 15 0x11312e3a4a157852a5c49afc39a563a555a0abcfa2534144c574588d25c2b92f772ac609422ad5a6f214b108bbbafe66156af415a2fd12a9a8aabf4b55445fc153dad874c75352568ea5c66c669a22c9715a7eabe2a454fd4e55198bc460d771c289dcd634b9132e57f03207170892ba61a2cce8b8ae22cee4c942558774982ba16b9a42ad95b339ccc12b62eee9528b5609dc0b2f639a6c8aa2c52c4d5eff))
(br 41
(k 7 20 0x3dc9a8cd7e9338296778aaa7b9fe59f06bd85721c6f24ea610e262f845bf5014167e8f9153351f284b522ae9354749faa512633cfc7f9fa3a6727ba6a8f942c1b5abc4fdfa54d33405824543eccd17888e1135458e68fcc442b06d6bf2721f4a0a8519117317e91f4c6222bdd2c729ab58a92be223050639a56c329e3f4bfa9a16b3)
(br 129
(k 3 5 0xc524e89afd1722ec7)
(br 181
(br 116
(k 5 11 0x3fc4c55b304ab21d0b7f972bf08b2b8b1399723786f43abc44dfac7)
(k 7 16 0x10b404f1314a6880de4fa1fead415354b4e5406aa59e3203f7faad0542c96afcb931d8a4563e17eff58e63110ff4c51d6296250839b34ab22d5e116ff53ce11fe991c3131417287daa9134ca9ea4a6b314fd7e15e6f0991fa1d4f63bf4537029fa669095510e57d362a263159c9194a4e14b5314cc57c5457cfd6318f6f7e88ad354f4e60215e974e56f7bb048098a1f55e7ba3ed5))
(k 7 16 0x4055515f393553f31c6ac1456bc4304de44d16669a2fd15eaa955809ca3fe0a9f8af7898e0ff9e8a98cafd01344cd26caab1dfa7d24e8e88b8aa7e2c6ff4752e346264987fb05564758ee91fe265332ac8b2d57e3fd365c91d638d561b1478c7c3f55ec390e49e165f986808cd8bacca68c1a9a4295a3e21d66f7)))))))))
(br 143
(br 121
(k 4 12 0xb5ccc465fe829f2bba8c99b2cb346d131cd17)
(br 129
(k 6 12 0x22a7c9397baac2da8d1b5dc9aa2a8bb1cb51224e8ad5497255dca39905999438b8ff55d175cd069f8f93a556bf)
(br 123
(k 6 11 0x3e4b34752339d3f19226c7d11aaf998cd2bd314c859b2483474b126caf618ad68c44266872b4b55188755a3a618e54755eff)
(br 127
(k 6 17 0xc508933b2464c14a1082dacce44546a8abe8e93947511a1abc33b9cc32eebf2665ecb8a2274a3b5360c57ced466593b559865f843a8c3bddd83a1c9c455052ad4342d5e21d0551d5c5597c27)
(k 7 20 0xb37cc6c96a3a2ae99c4c72a369ca232727ac326ad11872d38497a231d7cabcc920c132e50bf89a4e5199270c552d475f261b1c5998e24f151471b4b5f255b9c8dc65173a44cdca9f956bb946a2ab27899a70899ba63a649068b88aba4f9638c74fdcf05)))))
(br 151
(br 139
(k 5 11 0xc914546d1580b1c40636bf22ae713c14acd202e52034d4f49dc554e24d156bc436397f0318ef3)
(br 95
(k 7 18 0x55c53972619c20fd7c9418a96aaf2e4c3384be21c6d7756c4594f8dc8c579fa61c2c3981aa87154b5534eec6a6bfc2f4a1bfd16a78ae39a76638e5455723f433bfd351ca8aae54d53c0c2bcfd24d4f8d9ceb3)
(br 89
(k 4 10 0x23a46529739ca475925abdd1542c6f)
(br 127
(k 6 11 0x22b5b2868c9d272ad453b9ca10fd539012be3232622f70591f46b3a50b395132855f5722a22c90bdc6753a1703)
(k 7 15 0x55c2a60219aa124d197e86f2bc9330dcf1b08da9ce126c8b4a58e57c4c4c5e23369a7c84dbf5c2506523c5863e6370b053bf6365f22a5bc4f538a73348da2294bf4c51831563c0c988c928431d42fd2d4f18da4262a52a19318c8469cf354b52148cf91ceaf3c62229cf148606f72261fa8b379f2278c722d4e4c48da32c755d46659194d96af3)))))
(br 121
(k 7 18 0x4149723649c82a6a46d133791b48d0e8b22693638f7659664d9560df1b1774592665b1c83538af4f236379cac3c5d571314b845a9f3e28c25e2e95c44ae844d0d2eb498b1d0e14bc86661bd33266975dd17c388cbdca7089999426894e97b19112ad4332d2b1caa74c5334843052f1d9384d52e90c44b1354cbaba26ff060aae3a70a4e4062e89a465990504e2e4de25c7e21c4c8ec5d8f3f)
(br 139
(br 127
(br 159
(k 6 13 0xbe673353d0a6234b9a192672a06a720c5397bb1942cbabe7088a97c930a2146e239562c19721b99c53a197181906a305b19d2ec3)
(k 7 17 0xa1afc98a9c6f10a1821fd0d15bf8d637a561574333a5c732f6af90105f8ab052e50c9753a8c5fe1c0b82719d465fc324be3b9c2828ad62906a34b8564e59653515146975384f0ad1fa0a0bd0d7f0319b51cb4455460ce5f1bc80911629d2a34b8974554e5ad7e454678188badd8c5dc9c99280a3a58d0d2ec3))
(k 7 23 0xe11015197f818a8dbc72b1cb38dd3c6750d0b05f22c51c158e358c61bd0646d262b96655837c045c98cab24c8316ca522c158ce37d8c74a034f3854e063d0cc1394bea7c052e4e44154ee924cb346de21bce78582e4cd2fa7a50a9e062370561825a9c9e3a6273f16b6397f9fac64744fd530139d0b08b619358e9c2f18d92e25c4fd2f054ec4f39cc7a18afc553f22a72d0d1381afc74861c157e70a16cb))
(br 95
(br 129
(k 7 19 0x3f429dcb113e50b0304875726655d0c4cb2c39666a928665a9ca0d8c56ad62a14ee529b339389499e163a43162a989d3571d2cb416422868b4c4b58cbfca794f1b22210f7b22da34cc3e98a970aca14feae17b56a92abb075510ea146421dcb316594153c21cbe8b4fc438dc4c889334c4b55550b46e2a8c935465ca788ab29cb52760ab91118d9574cd7301)
(br 127
(k 7 11 0x7ec65053e46595d50687152b6bf8cb10d0b10f5b5793b4b9152febb915b1a5e87270438a95b90897898bca5ce530c61c454393d5c54e2a605211fb1303f7ec76d64564e5aca65e505141b0929aa8ad62c544552f134c4b1ab961474b11568733)
(br 133
(k 6 9 0x11532d435ad2d226618af22e873f53c1bcce5651d514a957898d554543905a7c6c1fa8765843d04c953e3727)
(br 137
(k 7 15 0x4fc8aa4620c913948ea2248d1d3ea66ad526aafd1aae70469fa8e9c29aab43ea7f3d356aa93be47e94e558de6a987011fa3f6ae5fe4e9992b9f843be445cfe36a123a5ace54cc8dc75fa738fd1bd774d602405e33113f0a945c6df21f88b25c93474a17e956c5)
(k 7 15 0x7eabc8e873314a911d56c55f25c8c34748ec556b4fdd21865c9c28ec1531465e215f6f14f152c26190a63a62a946456b851d8083990ea9122a0c55011e2828a0abe2a42c74a6cc4638ad4ad012c71da0b3ea7a66e17ec6c475fa4c45055b150f9525554fce526b2b4768248e9ec3bf63699c9c97)))))
(br 127
(br 101
(k 6 11 0x1926722b871058c91190bdc2d9468ab0f2723a8a8f95a95a508b52ac35a864e287197b856c54e93f4a1ab8a69d60aaf156648ad23264a8c7caaca71387322eb687)
(br 97
(k 7 17 0x4ccbda6649ce944cc1ab9ee4ccb518b152a493c64f742e8626d19232e923a8cb04d1338e95884cb1440a6c951f4b1306229727e26c8b3a4b13449124c83339726f0976086b0567318eae25c2b284630d757232f706bb1c9d332c411d2e3585e863783896cee33482a3289354ceaf2aa748bd99ed65086aabd3f5ac57ccc6abdc9ba1a9c7b89f94f4361c6f5ed132dab69590639a1653)
(br 98
(k 6 14 0x4444448d3a4ce1fa5a45503a19ca445923365650d113a4fd8ea5ca99ee15a30c54e91dc46c44309571d396662b51d394fa394c94c82fa4ce9465052ace1264c920d6aa32d6e7)
(br 83
(k 7 14 0x3f48aa4e1f5f367163889fb551fa0cf3fb387ecceaa41dac33ba447284b5916355427488e531fa1ab159f8c94cd2f312621cb031173f2225321cb1b54fd266af8a84bc564e3f4d5326322bcfd5e4216ba889ca7cccc6a95a74c9e3b431aa1112cb255a3e942395627e9012b55e414b5285727491932450e722e96a4e4b52fc557aa3)
(br 87
(br 81
(k 6 12 0x4642d62a88d553b1722ad165685cc54ad2956b43264304ce454de10d0e3b9ee2b4a0a1c951de4e398b5669f48e97a6aba447582a1)
(k 7 19 0x21d9d3344c219052acb5286661adee1dab69f8ad0e6634b8974d89ca222b62a96bf5194fca76b086bb8932ac6b06baadaec616a7d39cab0fa5e9ac473a666166b69f99cae84a5164dab53d19ad1267012e4e927f0b4848ac4dce304e9558c1164d51f27d394e95a88acfe0a44d43570b5105a4cce2a7b933506524564e22c3f5176316b272ee9fcccb8a7e9b8e88b1faa096b631faf71ab278c9294fe1743))
(br 75
(k 7 13 0x3a48e833cc5193ded644888ab499dc487a185a916ad2aad1226e9abb049523a28715568e588932c9111a1b346488d9994a4b54f3ea0a0dec1559521bcc9589194748a936ad2553d3a4a15a8a14c90622ab51f59aa3)
(k 7 16 0x3dca19fa1a2678186f939117ba1c85a0649e2a418c97c87ea32c12950b16af93baae22a22a432e5ce8cb04833349995abd11556b249911960a850ea30ad4385640c3051618223379323e8b950a1d469b2722062f60886325f33f)))))))
(br 87
(br 123
(k 7 13 0xbfbf4182fd5091d739e31b2d4e51232d6519971d345fa9a96a789c3192c6809855148d6692d5e88cd163a46e6a25ce76a92325dca2026b22cb955c448eace1c5666a859c6df21ab013948dced714ad1d1be4705)
(br 147
(k 7 15 0x2922f5a25a98695c5446eaa2f5d31d23b352372d0b63995f142a48e7959498ea334123ad12574f8d856b04569f4bd15a74a645999621d4260b461632dca9985355ccb2f4ab46d3389bf430626519ce29e362f2ad8aa4296a3a46daa2369561a220ad8dc54fd16b0b44c7ea856768861c4e7af9)
(k 7 17 0x585fb5750c1d3154ed1d73a9a9191d23a8ab3499b0456a2a749528cb1c50d3cd17e91d455e215ae7344e17c8fd2a60259c6c285fa4d482cfd291faf948cde454f948d1b438619326a93656c557b26ac144456982f948dcf1312aa291d48c3ec142b47d7ea8543a0aee2aaf11017ea8532506323c5862ae8da5a95d14b78f13f67e555718da531d129ab9474f2f71373c2c5054232cbfa8432cde8d89abee5)))
(br 159
(k 7 17 0xfd8284dbf63240582f71318ac0c3f50551c2c53c6c8e9238292b8093981a5d1308297c7ea2c82d3c1226f20a8bbbb3ea724c3f1f2c31fb278d9364b837d74b5a6c9314151c9cc3858299bc7ca0a3e5861f86fc78fd49c6c9755e261bdeec7)
(k 7 16 0xcb1463f505638c79390530cf949d4e59c6c6598e8ac0d2b44c1bc98c0c4f3a4afa07275187ebdd96d3ad6116c710e829bcf115c63c9cb32d44c6be37a3a1bd8e93a9e364145692e96a0a749be261be465aca373aaf4f1470b))))))))))))
(br 149
(br 116
(br 133
(k 7 15 0x16b45c31e9f10565abd9f196ff3985ba5d1360cb66785fbb4cf69c9c8f0d30b3399a6af93a4613ed3738d367d5c63d6e22aaf7388f2bd6b5f8b5abdfe2bd9f331a65ca2653d9e7faae738bf27d5f3f18d82a52604b5aef3933d5b5a551525112bb1534e4eb2933395ff0f)
(br 121
(k 6 14 0x13311193a2669a365c9d680966cf26676847927055c9322e483808cf89b1d2f227170cf4cc9f4b9d65c996ff)
(br 118
(k 5 9 0x2771719f130932fd1393c3c87a3a8d90f938bbccc938997e63bf4619279ca228c8fb0d)
(br 126
(k 7 14 0x59926af1acdf31ce72c625e9663a5aa094199c74aec9d4529a0aea615ea5306c612e93a596393841d8d536f8af15ec111ec515629a9747ad6bf9991d20e7eff1152d85b87aee608a096e7e416ae4d64e45da621f7799c4c57a4e5062e87c6c8ea2723)
(br 127
(br 137
(k 4 6 0x67c3cafcccafddcb0aa29ccfd35)
(br 101
(k 4 8 0x1bf4d1be878c193aa68bd6ccf21e93)
(k 7 19 0x31abc99aac8315c6f0d65452799afce724e9f08d2a2af476669a8d62b875a6687abcc5499069f8af233393072d09357d2d3f25c579d73312ec5618a898b3308d7320d5624d3e8f0a94bb3c24d5e1271975a669a99e53083879199f875998c0ccebe30c832be4e1cca76b14d4f8c335861c36b64d6a667847d452799861ac64caa69da7d8adf17e4e5d618a93879bf2f)))
(br 128
(k 6 17 0x474629a649aa2a99beaf91d6791b97c4c67a0aeb4ec9994f44cdf62aa22e62269c3c5360a8a8b1ade3a5455d9d93389c5ca7a7622b3389a7ee71638aa26abcd4a7a2f23)
(k 7 18 0x94c54678eb8d8a5cd62e44626516668aa1f0d19e2bc1be7ec73ac57e669393975aa6cf8993e49dce2bf332671d46416eaf9996649b3ead99e41bad134eca5d3e2e2bca523b154fc49bac49acc4cd1acf27e36227330c75ca2675a72c533ca9b065353d2a6b5ce45cc4513998b98ac9e1e3ae4705)))))))
(br 101
(br 121
(k 5 12 0x4cc53e0af70b6cf384f924f1148d174bc29deeff0b713)
(br 139
(k 5 9 0x5148dbb53b19f99b7c8eb943f667131beff48cc3)
(br 127
(k 6 17 0xdf11ef70b6cf0de344f7464434df5b57867418a53051e56d7e14adf4f99f631ef0b0afad8df6784e5f9364fd4ca71f202ccf7ba4cad9117c9be2d58252b0c16e1f13)
(br 145
(k 2 2 0x14f87)
(br 123
(k 7 17 0x11b0573b4a7a7936284de0df05578b36f91d67c652f16667cc53e4d542c7d33ca6a5e9b4863aa88a6db4fd54c39d6499cb4d5579632bd2f66c3415d2f5359a67c3c26a5718d5ead84e41883678ce4994f271fa2a6af33e1b3b)
(br 133
(k 5 13 0x14d4b8c7ada2a4ce5a1867357839c3d66f115ecf394b721a53e1e5fbe41f57e4658e68a5eed)
(k 7 18 0xe661c34b1c5461bb51949d4f1668a933166e157cab4edfa5b9822fdca1befd3052f76899afe0a67867c6c5452f337cc4d5b0f1668b589972938f9708c1c35be3844ba4d2949d2f44d863e69e5accf56d276888aca6664d68233622435358c8c34cc4cdf31319ed14460a4cdca29b33223192941f333a0a77135cca0a769ab45fb0f)))))))
(br 104
(br 123
(br 141
(k 5 7 0x334eb28a9a96b939d6b3314629721674d669d6a7)
(k 7 18 0x10b515291014e61a94a42434b38ca4623e172f10162897a15292af3513ec586875c35dac12763fcaf87a5a93a7e8591aa694e29aff8ca4669bf42532f20e1a9194e4be32909e2b0a5ab515d8ca462e6ae3e49faff1942d6155d237ec1428a67982a8a72ff3b482c9d233ad2d8ca76167059099a7cbcc7fa023fc54e9a7ecd431cbcb9173294b61a90a46df))
(br 133
(k 6 19 0x3b5393f47687321eed2d56e43e0a7ea66899261a6b357c9c535a6bf4751733c57bfc4e5da4cdfe8ba5282b9c868bf0733391e8b86eaf34dfaf121f2f)
(br 103
(k 7 17 0x3c5ff1d4b490c046fc3523454ed0b699c4d1707fa9dbe37eae478f9499137989b23d8244e5e5fbac26dd63adfe26de30f0f94995687c6c88a1e37df276acc182f344d634452e8dc142b47126df28b9fe2cde28296eaf)
(br 135
(k 6 14 0x4f97e5791161a26f90839abc49dc54418af3aea69789b69859ce52f17f6b0ced321d6c29e8f19c5337caaa7aff7c8fd415da5c88f788ff5f8df9389ca6cdf46e2733)
(br 130
(k 5 13 0x4ccbb88ec55268f29cbfaae889ce5b873a4e37135348a888abdce5bc5d5b22f2329aff13ef3)
(br 127
(k 7 15 0xb6a72b64bd2cc115653d8c9330c435be37e228ba426191d789cf3311d6f897798df998f1619273f0834e4f316cc35854eeb10d498eb4cc49a66fd4796a2969321b334dabc58eb649986758fd37ceb222f330d4f270677e933738939789975afc578c56fa6b13)
(br 121
(k 5 15 0x53c88c9d3f23c9b46c27d368ca4f332775b1116fa9ceb1d64bc4c4dcbcd311b539d71723693)
(k 7 15 0xe72ae97a66c1c4d5b267175351b0a7868ad2b6df8baaa93875cd515405418d91d89bc489c448dbb46f8c18eb538935faa2e7404df11f338d9361a7153ae4613549abd5f4fc8334c9b25c8d982bf2dc73cce26f90f12ae939a699afc93adc599064ec5b5396e4d91599b7e2625cdf28a9dabc80a2aa4c74a2c4c89b162efd))))))))
(br 170
(br 98
(k 6 14 0x912da66df46cb743c25d0f46ce15f8d65b92999be48db9c3398e70c145b9be87bac8896e7cbcc99a1eff)
(br 121
(k 2 3 0xcf31cff)
(br 92
(k 6 14 0xb36f93b8993b75a2b0d2722bf1b759ce78a2246ce5304ed384c73c476c453589c15230b556a66829aa76a1f0b21e499ce6194d758af33e26ff)
(k 7 18 0x43d1b0862dad634d3f2ddf282a36a70c72da4eab87cabe36933acafad733236cf13347a5f0b16b99bfc2cdf22bc69be6263e5ce6391b18670a4ccf49c53df2b30c37cbb61ead8df43c53afd5d759ca4d52f4ed83166a7c3c4be271b39dfa44d0f1db1b55e0a4a50599873afe4624eb74bccf23c3b5a7572d73331e165351121f2f3adff0d))))
(br 134
(br 127
(k 7 14 0xc11bee15447cb350b30cb1a664996a6187e5e8f73e54e23d1155b146fb3c29e9a20dbe24d5e0df9ca233315e9360a266188f37d394d51167ae48790f479f27390f97afc2b51e4ccc36f84651e4d9716fae5299c97eeb)
(br 133
(k 6 15 0x13333c829e2919ce6789cb04d57bae42656e5791e335ee678f73f5a655cf75a8f7769868bacc7389f7b98ec51fa2268f9994d25e4e23d8e57afca2876b1eae34def2f)
(br 145
(k 5 10 0x69d5cab8fd6f96e2d8a76992f63b9ccf1faa6c5ca8a9aeb)
(br 123
(k 7 20 0x4bd367ea32cdacd3314e2972f26adf59a371d2ce599f28db148e9194a4ed37c7d43d016094556a36ac9296a8c1355a62031d43ca762aa2b91fa2d6df46d3926a94bf566545723f51b4bd8acd053b58f90f9598c69994e678df6b3b5396f94d4d5fa58cb38dc9c5c94d55daa4052997a4e7ecec55d9e315aa3e469ca67263e36eb)
(br 117
(k 6 13 0x17e67add971270f15f131f2d539d173c44d6a689a528bb7c62899abc5bb04adcb4c558e0a2b5e23e603391664798653ac66f86fcd5054cebe4d5054f62f1b)
(br 115
(k 5 10 0x97a2aaf1fadf13c6b127579576faef130937cc6ca5b1c4bd5f5b)
(br 173
(k 5 11 0x7ed3ccf57cb1b7c8acbd6b25e3f59a828df9385e999c23858a769053c5730f)
(k 7 16 0x2cd15165545664798699be4c518699c0453bb449c8ab4d1b23d8322a4bccd7e34d2f5b859be59e25cc1639691ad3326b154a4c133dbf1306fafcc57ca2a4ede25c85f8b64c8a630c57578b34bbe55d11556bc438532fd499ca40470bb4b90b36fbc59e384ed0e17eca51399c3caca228a8b4b0a4ee9b514cd792a3454bc6fc55e22cca5b553339499b0494c54c5535fa828bf33c2e6ef05455db17))))))))
(br 128
(br 153
(br 158
(k 6 9 0x1852a2829c2b90cd5690f69889d457a3fd865151d60882a850f20ae5226fd1bee15fe7451559474f38b9eeb1a1f67)
(br 138
(k 4 9 0xb5a9aafc5c6fbac9b1c30f23b132c753)
(br 162
(k 6 11 0x3f4e13e51b142b589729f1b698a1708f3b38a6de5fa3f6171d16e85c143f4cd2ef5da08b1dae3b192d62d74d8e9f289acf2d)
(k 7 21 0x44434ed2c0aa685d654b464fd1aa316ae48431583392fc89d5c7bbce0ab091d7e94172d748da2e5a4c08ab60a366396e8b9be5fb142fd8ad33c50b18a50b863a475fa72977a48eb0c5b4c7551a08c0c14f9544acb96234d19a39cf33842de3aeb62887d3437e9a78a9690a327eb4b1d5291d7c94d46cb8bcd1159e0a2a5cb2d))))
(br 139
(k 7 17 0x12f57acc9aa950b56d0f48c2bec6618c38799e33da629e3652e2a43e7691a26e528a4bdfa416722e4b3878bf29cfd31da733e966987ec7636f123a2cc83189b1d6dfa89a3667b7c47a96709be89bfc7e89329e3669bcc4e54f578932be963f5156fa4669a26e7)
(br 97
(k 6 12 0x5fc4ce752c8888f2be9675982ff1aa8d9593fc4bbace144cc749c3c3fd1bc1b7cb198b5b2c675c8c16e738797e639ff0b)
(br 111
(k 7 19 0xff2acb72bca7a6c632cd632fce70b32dc4d151e689c6c75aa64545b1ff3f34f572dce723aeb898fd475e6316c6444f34749f8da9ca7ad6899ceb18ab8d8ff16d1b5391b3cdd7970b362982324c51196294a739e2b30ad8cb05353e63a90862ace36f71fe6a9fa2ce229097ea9a2b5b29a7c85590d83276b3adc3c55a8a1e74b8c94a46d134750f4659a5154b9a8eb44e2acf)
(br 83
(k 7 22 0x4fd1b0a6a4cd354cb5ace3a1271d97a727c91d918d590a0a4c92f2ce36f71f270afccf18e25ec7529f233b1e918f96992f4babe5991d67bcc4ed5e17a9d9f31d265057b92389b9c79aba315ce5fbac338b64d9e666a5eb71196a93275862c64cf545e689a22ff)
(br 76
(k 6 13 0x42c598fd3161e88a463f4c7859e68ab84126af33e1e315ee79cec8d8bf7c9e64be165b8d64fd9e73c4c3cd8a1c30f5fbfc87a0a91a428da2aeb)
(k 7 19 0x3dd4946d21544cd43c9523679cb42e5a6579ce7fa4289aa266a5e859f3452bae51458e9c285a4672bf4465e66ac1446d8e3e61e738c77b9fec50c596c447889b09b59a7c4f9bdee1bcf34b89775a2624cb31aa6f3dd5e1b4a525c35ab58e1f30f3acf35b8f74fdce3147d3adfe34cfd858fd46d7f41)))))))
(br 98
(br 140
(k 7 17 0x1514cd5b23a639725de2e2a31189bcc8ea36e7236e12668da2e91a7e4b9c30516a56cf330dbe53a524bbfc4fcc12fd1b82aa297a5aeb0ae49c3c53a5a2b7411fe8ed355362d2323a75282a12835123acd7e8fd87899a728f28250a72a7bcc4cccec129f1b82bdc12f1d46c8ec4dfa70972619d643deee51ce355d672a1f1509f7b9a70b)
(k 6 16 0x17f1b45d1122ac725d0f11b30c9b478d35f8de29d2e1829787899bad6ef942c9ca3a2dcb5a82bf7cbf49fa4e8bbcc5042dce5454b51d7ea3699a5290a2a879ce75b7c7ca226aa5e6f9e6ff))
(br 123
(k 0 0 0x0)
(br 124
(k 5 8 0x3f4ed1fa788fd8a95793d24aba1e0a115a9c8f699d73d15b0b)
(k 7 23 0x87bc5452671d38499a1f1123ab749d230b5bc476c455733ce14be17134e44bb04b1b7c9ac6c94cf489b9ca73948d8b92368aaae59b9c6ac3c8dbb478a5e2705133266af48e2e4da369387d879da5454f2827082da5dda8ba4cd314291a9ca4c2c5967e57e2b3389bf458d5b08f29dce8799e5fc4c998295a8bbac3c5be4661e30456d2e93bc4cf15ee73ac67c4d7eff16a9a86731d29829fef3))))))))))
(br 128
(br 95
(br 126
(br 129
(k 5 8 0x11544488b950f22adf3c498a2e9789b4c5be78c4ce9)
(br 115
(k 4 9 0x15f1d26cb720d2f0af5ec8d531bf31)
(k 7 17 0x25e8bc4d3514189cc45e8ea1cd26a999e2753e2f5175788b44d371d15e223134bc6b2bc97a5b0b48c85a931b4c97a1855599888a3a97a83452f447a5f350af54c562e4cc4b98e97c4cab53b8497a664ce3691977234d527e99c4e2ee51457088929b1d22ae13166629c2bd4f5f60cc1dbc574749aa3ae12628eccc3852699ad717899534ce1edf10b14b9ac5cc548e3a8790ee9)))
(br 112
(k 7 14 0xe54fc99c3d1f21f2f27ea718f1311d99a1e4f9263ad864550d4f532a5c6c4a95a2649aab49fa368525a97266af236a9226a775b7c0f4a921636aec2c4796f171868994e918a92f62f11098a2b3345c99a9e22ff)
(br 127
(k 7 14 0x11129f2d584515ab211124b99e4294e52c8525cafc55aa2968d22e9722e17d159994ec0c455a45c6accd82e51164b95a5e94e57bc4ab8a90c58ba3a85a5e668f89aa250b14c99b055e678abd448bb150b87ba4549335dc44d6d0b4655ee71337488b18aa29419aba63a82a1e5ae428ca2aeb08635874d2ce749a3e0a74b5390f85a272f)
(br 142
(br 124
(k 4 7 0x27446dd6c5226d318b3513553ab4df)
(br 141
(k 6 11 0xa918b174547317ab28ab29c8f6299e29da622ca985bacc718a9fa2edf07a348a745da60d29d186d585a5ef1)
(k 7 16 0x13314b37c74cccc5b598656d4ba6878d2e5f1755c6f8dfb597a4d6ae9799eeb54c60933759a6a7989304d3ab8e797c4c2ddd2348e99fa4256a6a8c885609a28989fa6675d5dce53e5f231d634c9b9985ebc4b5d14b595e4bccc9992661dfdd25358225c569864d95ef12fee76a85ebc65b0b11522a61dc4a5aad0d7397b11)))
(br 152
(br 150
(k 4 8 0x72a26a9a9711236f947c889f30b)
(br 138
(k 5 12 0xe716597a2e88ab458ce597a7e69a3688a6630e2ebd13597c34306af5d)
(k 7 19 0x1d6c12bae931b110a0ade9a74a6a234aaa9a9d256225084ec4536609118989108da0bad5a4d4f9aeb94b905cc0dd248c74c5c61c6c47c448dc4c9b7292a3a5cebd21e0e71b4d5d690a2e30d1b7291173c341ca9144c48be4c2609ce6393a4d90f4bb5430daa355d2a696e8da26a293f5694d3261af10f19a94d5b8b9569d65484ccd511629d2df)))
(br 92
(k 7 20 0x45ce9454a7c652f47ca7c6c8dc8c6ad144d61a3553b728d58a93544a8a3a67e609370333c91a5e415831326b0b08aadd214664647a26216162f66a4a853af55a05353c1472d04a0c2cc38d93530e5e6882de670560bac5e982266af6ab9c919178a93a4b5cf11242889ce8ca7e5496e44a82409336ab7c9794d45e2a2171b4549526e0aa28a99a9bef1)
(br 117
(k 7 15 0x21a8a8a0d65d29ac8c74a172d5145ae6b1f26a5764696b049dc6521247131158c905879f24e89ac35154ee3e47e5adf22a5ac6b2bf3333e0a0c5ac94da2c151fa08d39d8c0de461ccd4120a86d6646606171b122a29592b57a52e5a9e831532568997ca44cbd14cf8a861a8b4133dcb2f)
(br 137
(k 6 13 0x31d032ae6ac55232cc87a064550f33cc75465e22b0d2b551274a98d8919195745642f91662bc918aa5adf13f4554e29d86679824fe2e45d1199b944b4d546e0a9dad269a328ba164565ef1)
(k 7 16 0x1cf4b1271b23669a670b11f6a9238d91b5353d7ca423148f2bf1b2cdca13b034cdce236b3789171e2aca228ca6696d3485d6ce710543636909cef9157818b773c8e9e8a88bb9481b9c40e36f910d7cc2cf1a2b0c5a5e26987ca4e1e8f8b33e6362cdce45e473b)))))))))
(br 116
(br 158
(k 6 13 0x1411a6618e5a78c134cbd9dc5d453ac8bbcc358a723e7653d864468a75c0c5e97237d51548c369c6c59a5e7590690a670f1862a6422a65a97a3a23b219abfc2bd82fd)
(br 167
(br 83
(k 7 15 0x48c829a691b3c44d9e44e7e47636989319d93591a9b1726228e4697b9c24847cd62ea29137ea1a8d85eb0d8f0311d63a9a9c94a998c781bcc39d8a435725195edf0c59f8c33152e979216fbfc89a2e979beb7)
(k 7 17 0x2e31d15e61a941ad8e6f8a55c6d2c115e4996f4b956265a6cf08e9ad8e34d9e879fe3fdbe33c5f3fcab45d2ea9cfcab9a72309714642e671d7f96e2af0b7395e979e6639771824bb1cff33d394be264d4fd445394c53b534f38b85344d178d8c517233d058ec4d312e31b56dbe45d134ce0660d6354d8b40d1334e1e8f))
(br 176
(k 6 12 0x8fb9423636aec1489ab2574ff9f8ada2cd4234a59a93ac08fa4d68b211355688dae9815169a8bc546185ea64c3182df89875ddd458f91390935414c5445638a9058d94599cb4296268aa8a8da5afd)
(br 86
(br 89
(k 4 7 0x57a1e73a651d19e3555e89c5c52a1e2ad82df)
(br 96
(k 5 9 0x5c95f1727ceb2b2df1214562e157356f88d99c747295e5e62a474c56f8ab99a948b9ce87a66bd)
(br 111
(k 4 7 0x45c8e94a87946c52e489972c7)
(br 127
(k 5 10 0x2ca3955239616529219aaf49f33d45266879cec5)
(k 7 21 0xd323eb74bc8d24c4890e4d447a1c6a9f5234552f4758e29c7d4b9262631d4e5033f52d314a2a5d0d48c99c556e4b4e546c892ad235ec4c9f23a0916aa3a78a5b312fa2634cda16ed331c9f8aae43154e22d6e2dd2e518b94fa949f9ce508b74497a3b9135292eaf13e6395e89c3c2f8ab5e8bd5796e509164ba1eeb17a52889b4c8ec8c972f52f538af31d1b444bd43e2ecf)))))
(br 68
(k 7 18 0x32f131524744163aaf244a32a54a4aa1a29cb76a8a972b0c6aa1ad33f44754a3f4e559b3c285865b95e7ea2a2763a54b1c15f352bb3923d1153489b0eb25343ad57353f6624cd1b3f63a3f4632a54a414fabd24215f35475158b91d2f5863e905117ada3ca2c4e66235bec1)
(br 59
(k 7 18 0x415725e8fac11beeb1055cb3c51a6482a6aa514a96a371d15efd14d5cb5452a5c4699e4d69a8e932415d6b4a824b8cf5354a7e94d6aa844c4c3474ff8f9d630e164992e35b1418a2688a2e314a51beeb9085d4763637e0620ae59c917475fa294cf4fa9c46d594c62ea9a8a2bd1b8591b799d63ae1eb32068d9d646d9f23)
(k 6 13 0x2dcc716e57b7c8bb3cff073578735bc7c3063e618da5494a7592e44d1f56c9718aeb6f8b7878c37f8bd2e59e83)))))))
(br 89
(br 139
(k 7 22 0x474d519aab1aaa11393f4d548d5ebf8a36792e2bd1d9f9729896e272af2e5a64ec5a69a616b31d8d82b5a31d2e531355be19a5b16ed38991b1aa4eb7d86f111fb7851bf5114e490d0d0b48daf57a622be7e52ca0ce5213f47ec55be2462651539305114c51f44d5f69b9c26aaf454836492a5b8af33da62be466fb848e866d14c1182d54d4e1315be25d4ef311b4ede30f)
(br 133
(k 6 12 0x20a4149978869abdca264bd75c7c973f4619a246eb2a09fa576630f25a8fa4641571a0851d0d39445a2e7132e11c272a26879a2cf)
(br 135
(k 6 13 0x6fbace550519564a09a32f3c444d3b46682619136893b6f9e24d5d71f0c39a92f3ad2e46d3e2b4cd20ac5355be8c86acd5e24bdfa930cd255f25e905789a672b3c25eeb68a822658698b06f7)
(br 75
(k 5 10 0x88a32a0bdc8ebad572dc4bd31474a0cfdef234541270525e992dc951d68cb14c130dbf13)
(br 151
(k 6 13 0x19a6ab7c6f99aa71bf41132c31caeb0bd99cc3758be5b94e455be445454651d7b8af1a25ebae262bcc391b9c3adce8d9fa4f84cdadee7c84c946f744d4e29de629d9ec9)
(br 145
(k 6 14 0x15ebd1fb3b4c457857bf54e4c95a609a2f71577bb0c39adccf11d4f99f1b0cf5196e3467e8dbcc19d5e5ba227e99ea19e713)
(br 137
(k 7 15 0xeb1d678a72af314e11e67592d0deeb828eb3054214b1d7891d61b7c464a15ec53c6dbe7c9d647adc75aac22a90a737b4b5bea186e5152d4e6de88837eaeae5ed392d34344475d5d5ee7157579d66091146cb71d6af8fb4c395a6474fd6faa6cf)
(br 138
(k 5 14 0x324a7055dc53f50d0d31636df444fd63d8354ca59d6e7)
(k 7 20 0xa714e82a3ac789f63c98d7c64abe8227cc16199e3c5a2f72dc8e8775b8cd8c8a1548869525baac1de0aa13c519488de2843e59b052b53d2e4d528b1da098adf34c2ee98a3a8cbcc8eb9d467093f2d986578c31826f9e7355044fdbe3ceb71d29ae5758e6bd911474516b2b58c38eb1ef71be7cbae9643486a8af720a43bcce51caeb4b4f18d8df5148ebace51d6e760e76222e746da64ec609be8ebdea71f)))))))))
(br 83
(br 91
(k 7 15 0x5bd3f29e4fc8d5f0df1322227f190c575c74fd4ed118991d799f219a6b22d134ed1140cf38db7c3e4df899c29da8a8e8c528de6728b927e98b7cc3738d5395a71f1052b4aad76467c95d69ad6236eb17aa33f4ad34de61ddbe8f86fbac7eb4cab899cacf1be8d9037ca76709ca4ed6f47cf973cbc8a93f5299e4fc6730c99a8c17daad31fb03788c33f5c219de717)
(br 97
(k 7 18 0x1bdaac748c9711f7cc0ce14bc89bc49190546462c8d0325d4f8884eb150d3965e66a3a1525346491d0e361dc5f0f98fa5e6353c46df28edadaa3551b4654af711e4b94a97a2a9882654b4b4c5134cd0334c52c6cb0c55e2236af919198f89970c5c2bdaa41499c7519485ee8aa2628c977289728df2ff17a919153950540e22454c59787ca8c88abd1e52b9c465fe50e3e819238d9c29aa3aeb)
(br 99
(br 87
(k 5 11 0x28a499a6919231dcb941626f14cc979a6e525ef946c3794a9795947646f7)
(br 77
(k 5 10 0x1214546792f789f3130ceabc8c7ca5f1f13aa32aee557c2ac8350d3e24667af9437ea9e51a5ef7)
(k 7 16 0x2431d1562b5f2979be8ca0a4152f789575bde7131e2a799e698d355d3379ac7232468885f908f1899f28ac0c284ab6297a414f3549723e5a68c8a17ec6c275524748eaf4d32a452ae43097313788fd0bea7c7452cbd1379c5c6a8d5294fd2e6264665e416364fb9456935789a6708a17293e8cc7c359a65189f9bcbca872fb184788c3797d3f20e9ef7)))
(br 105
(k 7 16 0x7bb843ce3e9b21c42a6a14614dce5f52c8f6a93a8aae4f90a39196b8ba363263e7092e4a9f2af15a5cb3c2355ad126aeb11f39daa70b942e5ee869fa246f78e92e26df28a9ca47dd68d91b8991347ceb48dce39e2ec5)
(br 87
(br 92
(k 4 9 0x1231aaf715af14546ab9456bac40b7ce115acf)
(br 102
(k 6 12 0x37c6f9ee3fcf7458de532324651b3e5ee10e2e930868f9f31306a94dee89a3e9799e708cf231197f917789be3b9f235636a31267e9469b)
(k 7 23 0x8e9cf434ec6accc6ac4ca1c7c39e87230a1c8dce4bd5c8aa2691cbcc0ce45e9ff4d22b111458b96f9d92e0da26c3a72fd29f1b0ad5162a4554a4e9698ea0aa6a3e8db7c4752e266a5a6936299461849a9ab1d91bdc8a9fe2f5ee918a550a0ae1302529c251a9ae508db7daa8e9522b62a828874d54af923e0d65311aa324d5a47e36eb2f67091b78a0a146eb5e9f250b3c3fde2759394bdced1)))
(br 94
(br 103
(k 5 9 0x1e6a325d3f395132467993f568b63cd164b9ca5ae36eb)
(k 7 25 0x25de2ff5646acc44bb347fc746f264455e2a3444fd4ec64a32e10978b946f327f23117728a1cfd16b59e7131ff2f26a729e2385e70355c3fd35334fd8c8fd3cd2f4ee3a1bcb1c753b91a4225e1af725e4bc8f4588b48dee48d46e727e9c88ea6aff79a0689bac66a9e9d88f50dee899d71b1e61e7031e2eb1d71b3385f4ecff334789ce8dbad471f))
(br 100
(br 85
(k 5 10 0x11922b033cc45c6c47666909e6ff27f1348c7084db7d3b1f1c2cf12f17)
(k 7 18 0x1fa7bb7c44dbf0311e41a462062667a2e0d6434ed530c713086834bdfe1bef93f50348d3679a5c49847bdc9db9d1715b030ee9d5287ec4cf348d334d99e4555f7fa2c739ee871e66287cb15154f5057f873a6e3a7e8f737d033ccfd33dc240a8c7f9ee708f77ea2ecd06fb150352a262b63e8a8716699e51a2f1b10e5299a3348b475364eaa2455faf10c54ee3a6786921e2a10f137e8f96689570a0aa9))
(br 103
(k 4 7 0x1528511d78b7c52ab482a36f3444295bee1)
(br 102
(k 6 21 0x8cb7c829729ea1a4aa8a448ab4b94af711d106ff0d71b47d3b40c8aae4ab6f9ee3790e91bac3dd0af91117f9056f972a31d611eab17c6f3fc9328c8ca5d2f37d8aad142295eefd45c8ebc49fa46d5)
(br 104
(k 6 14 0x44478c748c957153dc52c146f8e737dd679a2222ae72acf37f90d828e7234ab15a972754a12689bacf948d2f28d17116f346d118eb14fd)
(br 98
(br 139
(k 3 5 0x8cb9433a06f3414e7)
(br 141
(k 4 8 0xa148cad2ad193ac479464fc7c4fe0adf)
(br 145
(k 5 11 0x1fa6f1d699a728aa071f0f37ba7c70cbd13116a1b9d4f)
(k 7 19 0x1371d14b193ac559051d688aaca38e9421438ab7d833dc50dd6a354d51444d58c8a337e42ff232fd23a1ef19a2aa26a8ff999f2989fa9ca22f313523b054e53b444fd262f36f8de39c977fc4c9a91923311739157c9e67b93990c0c558c65750610de6234ab13af3285d610689b9cf31d719285be11aeb2e7315193581c7c89a9a8f8f78c8afb7c89a2dcf2f))))
(k 5 13 0x10a36bdd170ff2468546a2c46b7c215eee71eee5184459bf194d448e32a323315))))))))))))
(br 104
(br 126
(k 5 11 0x5149b0df3ec4d0d26489b153521e67af447a263c5be8795669abcc119af7)
(br 65
(k 6 15 0x4bb3c2f52e172df4f8df24d564751967bfcc319eb728c6f9ce618b767c5c50de233dd67cc2c51a1666a262728ab3dd68bc8cb79bf030f96f8f99ca230f0ad6290591a0687a4286a5af7)
(br 137
(k 6 14 0x4448fd0d234bc4da06e7286a0ae2ac8d38ea0af10c173a5e37a1e4299a4bbac47cee49c6c2946322d6e4e99adf15a578bd2ac9775b3c25d9ef30ff4b91f739d68d9e626dbec5)
(br 77
(br 105
(k 5 14 0x3fceb4b50348c9727d152bd1d0c556b9c60be486bc45e98af3)
(k 7 17 0x22290bdcf91357bc8cb71333ce8a20af74851952e771f2ac97a46e70f12bcf717ae78f9418cbac979bf151e67c8eb739ef0311a48dd70b1f281a22579ee53e670f1e220adf44473ce632868f72be3e37e4254d439787bc652f79bfc2be3e4fc28d6e3c59e4fc7c4fcbde6286ab2e57b22c60c651517af144462be5fe23ead48d63445ce3c6171d1fe2f4a7a8c997b8b77c88ac0d1f3fdcec3))
(br 71
(br 123
(k 5 8 0x3acb920a50e6a54abc60a3228d8a389529f0ff5eb3c62a5ad3)
(k 7 23 0x1a62bcad8e952619723ae3e23ac18ca5eff42d1b414619a62be0b0f40c469d65c98adf45c9e94337e3a8c9729ca1a978339d6a30b988b4cdf8f93330e2e4e61645606e70a527d724c92e28d1b61bc48fa0647d0b789a642dceb7132568a55b94650d2f4b469c7c86c0dcebd0c5558a54f8c5699f24b97a03f1f5bbcc305fe8b9e64b91d5b88ebc4973fd7acf))
(k 6 10 0x28caf13e5796e435f281b0c7c8f12268acd1ce55896af55e2bd8666bac579a62bd86678af55bfc568e72bcdf9989f2365a235e31d))))))
(br 92
(br 121
(k 7 22 0x4c5231467b8aea468ca4288bdd364f6069f08b1a64fcce3a9a9d63de2281a3d1b1ef2f1055148294d8ea8a5167ea1acf337ba4253636819d66986aa7cd33ea6b1f13e136c18c85de3e8db54ff2a4afb34e1559e2df0d38ea428188fc75bea7adc335be919a63356f1719a828d3464a54151e2965ec70934858e2ba3e3c5be4d9d6559ff130f7284913c4d323d364998e4f8f71a71b4bd13a789aa95becf)
(br 106
(k 7 15 0xc347b4d431bd0b284a543c1be2e4c63e97852a2d1e4dadc284ab60939918ab2b62aaf1fe87a7c1f51e4e4abccd460fa8f8189ca3d5e4db9c9f93f8fa2e8993f57b7c66906428a64995e4bd1129b23247054753626d1e43482c8482c8d1ba1860a8488aad615351b43c65137051172362830a3da6f7)
(br 136
(k 6 16 0xdf23a1f66228946a29128291d9199e43582415862adbef71071744c182df25b335048730d172ad8a44a469e9034b61a3060ae7)
(br 96
(k 6 12 0x6fcd4ab8c28b9357f8fa8cb950d1d67b9217f9ce1863e39e2620c52d36f71eee716eeb618e54348d2751642ce78bc143087fa95be69847c4eaebfa5e534df186d37ba371d20b15)
(br 141
(k 6 12 0x1034cc5bb0cdf4ec8289f33de245dc22825f33dee758e16f8f108d863c6063ada68f10f8298e7299f13)
(br 111
(k 5 14 0x14d3c47f8e19aa2ac50d2ad0cf9a98e9cc3426d4a4093e535869d953679ee62a32709571d23acd)
(br 86
(k 6 18 0xa6adc73aae8aa948589ece52d55d0b5350f25b2f7294f8ea1a22ee5c28ab16e979fef13ae2a3fce79aaf43fe72738e58ba8a70a3a9a8fad333ccd)
(k 7 14 0x75c8d0b334ff2172d4c452c850d1417fc548c8ff41ae691c5cacc7c9189fc14a0b962e87872c3c5e94b1747e9a29b1767861c5dc22830f758bd30c48e833973899a14639374d3863ab70eba0a2e50a1a8e9c2285ca30dce0c37394f919d698a2abd1e447d3478c5ca1385472f))))))))
(br 80
(br 97
(k 4 7 0xeb39cd53e475adca3136a9)
(br 86
(br 102
(k 5 8 0x242115210ab759968ac913ec50c53f4e1a48fd474da3ce42a51367ba3285a82d5)
(br 103
(k 5 9 0x44c7293963a96649fe9926a7cb7c2bcc772c5c52a2f1d)
(br 127
(k 6 12 0x3544bb14f347ca29aa1bcdf62926a3146ab44c4fb4c739ee8f9d654abd3927247d453955f43d13485399992d6fa2ec1)
(br 112
(k 5 10 0x18adf45c9909b7eabc911f51322e6f932b722ed3)
(br 117
(k 4 9 0x45aac9943c9712ed31beaf156c91beb7)
(k 7 17 0x37ca09829f25cb714d1bf353c4c13963eb2a1a26a9b3946abc48334cf39090d96a36505fa314b78bcc44d4abd749ab7c914cd413f43550e18d3552c5c8faac7ebcd8e498f93556e26cf169c4c3554a9da366f8fd609927b8c173a467c86ab9454be452bc626af11b45a268587ea2dce3cd6e8f83cd36f72dcaf42c8fb9c73a8b13998fd2867eb9c5b9aaf18b87eb9e831d))))))
(k 7 18 0x1fe9b4749309b6387ba6d3e8d93f4784cbde3e334e1878eb738f352dfe39e2eab0656393387a5e3de3e305ceaba823f52d4c8ab8b92223dfe4b91d4fa94a6b7c7e92d28273a6c7eb7e624b50d70891a6dd61329b37ca0ccc8f12e6fd3e26244e129632282c746e3a3962eb712e66922414c9328df28d3646df2a9)))
(br 77
(br 97
(k 5 8 0xdf354e710f72903739aab707fa5d46bd04bbddbe7290e7c946a9)
(br 103
(k 6 11 0x7fc650b48d1317a238af5b90e7b869c4d8e9908e47c98d8c9387946c18979953b8989fd0d6b56d3b385137f8b7799eedf)
(br 98
(br 85
(k 6 15 0xf73fc3e51d608870f769a3e22234ad228877e8475a6611cc9340de691a8625c6f5b8ad2dd8f3312ed539c3c8e61e58e13e8d428f3549fa50e46215aa99)
(br 105
(k 5 12 0x4f9ce3a932918f74b9d679ab4919413e4f788a6a8e86d79aa43eb042a50e638aea3)
(br 100
(k 4 5 0x70ccc7fa3edf48c6f8e69f)
(k 7 17 0x3a9131e53287ab50509973af4e111e3acf948513878f9979fa42d3f21703739333f5036f870c3d1939c98b7e3e20adf79adc20d5af711e05cdf41a6637d2ea91418f899bcd6ea7a5e2351e17a53cfaf73ad0b0dc3f4b90563875c65bea32825f6663ddbe3dd327c8aeff1822dcf93046d879227985ba3646206b7474df3fdce39e0a0734599a8d11660a0d4a1b41f9be83295529f))))
(br 105
(k 6 13 0x11f0da649e681a1e7b9d68f22a309d6af1331a4ab7f94157a4681a5c98a7c3a87d4f935445454c85f5592ec7116c1)
(br 96
(k 6 13 0x5eb94879ee858de91a3a6488a9f5f23fdd6515e7331337f8f987a063fdd6979e68b1ee1feab4663a2a6ff8a98edf)
(br 99
(k 6 12 0x8ec2c5ec4cf743d5f2b67bd3c1fa7d438c24769a39c8b5eabf4121e1ab1d217234550f788f17b9cb332ac25b65157353e490b55159893310ce53e50f2ae269923e26b7189a9a3e61e97abedf)
(k 7 16 0x534ab135a088f3fd1f6f875bfd1f48e86558e788c542be2a4b5f28795670c34f31436f92386bf42be8a7d0de4b8a57393321a4797c759454f11e6d2667ba5d5e55af43fce757956226af39d1958d5142d0315e9f1fef32ad92d51155790b87a06998af8f8af44cdf25d036aadc276c94752d156f325d136f8f92961e43cf137d5e24deecd)))))))
(br 86
(br 143
(br 79
(k 5 12 0x4c4cd3853b565354748eb9cf33fc669c28e95e19caf18a733c5fe1f5a73318a3555e6798e99)
(k 7 14 0x789cf1310673a168721e7323ad307ba3c7b9bd0f1ccc7998cf31d328b8e13acc1244c7235beab22698a3a20d0343cdf789a67092d475e61a6e1728d373adc3ba466f99a26a890c64ca1c5f13331a3d921aa77469ca4ce1e43d2337c6f398993ace11ca47ccc5b9cd1769abc7f863c5de28da061f5ce3fdf2798af759ee3351d2b6af3fca2a3a669f3439999e1d666952c90eec531dbea3))
(br 137
(br 73
(k 5 15 0x3fc1ad0d3ad61649f26a9fe3fd9a5ea1e4d4e72f51eaf3cc305bea79564fe2ecf)
(br 87
(k 7 14 0xd663b24434d6e72dc39cd691a7e0b9f26f18e649e25b99e871ce8d43c0cccf3fd0b3e4e53acd61be9a9acc69719e78961759fe729f21f61e770ee759ced31be879a66696e639ce37dd64fcd31f2c768c9753d0d3ae6634e168f)
(k 7 17 0x635297d2f1e26f0d2378ea31517132a99988ba96168f266859dc2f8c50c9379ac7947a1d0f08bb7a0c27e6b22adf43d03c188b43e6631d3f85adc35a664ce1e23a1a51d79a2272aa6979f26b25f0b23a7cccd8e9711e53dce709d687b4c60bfc4b84badd4f4c8c623ac7304eb2dd1b6f93f385218bb3c1f33363933879d61d68f7393350cf343dfe31d9eab)))
(br 87
(k 7 16 0x46c6f9352a56164a4c45982a342c7390d648eb8a92e78d0c5162a3ddfa52cc98eccc8b90ee50c646b549a92e475ce52de239dca70af40b54b648fd788a54bb3431adc4ce2e8d845a8e1687b1c2f5fe63a6ad3)
(br 59
(k 7 15 0x1173dd0f1fe9f117648f740d3e60b7c45d2e55b3c69a06b731c3dca625cc6799264647d1bcadbdd171fee71fe62b7d1b518a52328ea16c923ac14f879a5d1746cab67875bc48d39cf35b9191ef1d46d8e0973e91667bfca0bace121e9940c63c6da68f)
(br 99
(k 5 11 0xc92670f46c3f4f364a1e819177890f3dd06cd0799aca333e2e315ee85a36698f745d071d)
(br 53
(k 6 11 0x7e9f1824fb7d172f43fdbecf1beb71fed312eeb0997b8c16f8c619adf192f714ae721d3e265173050b54d9e758ff22da612f1739d6e8f)
(br 65
(k 7 17 0xf70df7bbfc3fd93171930b48c9343c62a5c286df7fade7b8c5858a5879e63de469f0c9444672429924d397f9ce81a2e87b4c4f9be2add6c110b28c9924c2f21c6f43cab7f837a8dcebd1ee25dbe3962e4ca1e1f5175eb3c1beab3c5fe8187fa7dee37e1e9189767b349da2ea191d859e691a0637dceb7)
(br 91
(k 4 8 0x43c3b15c53266f31d6cf39c43dd6d3)
(br 102
(k 5 9 0xc2ab06fa55c28a8a55148ec55fa27d526ab24f1)
(k 7 18 0x1ce9f0e63dd264386fd0c44b8430a9429a1ceb08952a2d46c909364c3c3dd929723a9a845bad8a7e8853154a315c243aac3254627d0e55b549122287a328d83e992ff46e3a70922d31168b8df0d2ff3dc891e46fbac6f14a9121d56294df1927321d3e0fae769b04379e670a1681a364ccab8ba821f48b738e1878a7bfd0f69932bd182648d34c9d6a1956474f76f8a33962ecf))))))))))
(br 137
(k 6 11 0x18ea90a541adcff12ed323e35aac418d63e5865e88f60832a2c87bf4f35b8c72dce73fd5621da631e474f0f3639aa60879b1cff5298639ceb5b9bf19)
(br 143
(k 7 13 0x37cc32dcc725a73186d314a51875c766640e2e2dd866fc65a30f751a2e81a1e6f93f464e54ed6e38519638c769852add862dca34fa0c618a54f89f3fc7b9ce6aa64b79bd1755a1e46c55c0d0f39d6e19a876385ba95be77)
(br 59
(k 6 11 0x3ac7392ea50a51be663ce2e469174c916ab18655af487a3243d3e55adc8b9be264df709178e88b668ab7f9d61eea52dd8683)
(k 7 17 0x1465496f1542cf31571b1fe70c5c698f70f78e9adfe3ce5e8696e39e168186b34cab8d8c340ca38b92d8786531ce71eeff30cb742cdf2230f21f17add3c3b07d519154f8bd5296e559825151d33516294eb998e73862e28d866fc6440d8e295ce759197b919334eb878a3153110ca9739cd57f8a561825dfec33cd0314aa330481addbe1beff2dca51eec31e6d33053e83)))))))))))))
(br 116
(br 121
(br 99
(k 6 14 0xcf93a6a9f91e35453cad999064999f1d878938ba44699e23b4e587ae45391b29f235c8a74663b051314988bb7a4643d9e46d4e5be2f1320a4d4c15c9ab03)
(br 89
(k 5 9 0x4760ab746d2f0b5628934b9d625ceb5b91e54c3c5ba4e29546cf)
(br 137
(k 5 10 0x12f0f2dd2347c7688324e1ea7b3c6596f2729c33e1eeb14f1b)
(br 136
(k 6 13 0xa718b054b53508911ea329d8a588896592e678972c57aff1ca658b762a6a156bd0bec532dff1d23a36a0a2b4bd67933908a79a8ff5aae49a8bd21ee52c52d32dfeac9a67696f17)
(br 135
(k 7 16 0x2ac4c85a9a2a53fc9395ab94f9d6296472a52e314bb83a9cd032a67693a628ba9452a1c45a828bae56e2dd56830b923b3b484b15291d98a4e968d52e48fa953e24dfe14a8b6783463aa52d4d54bb2c498c52e53e559a65e8c60b1c754b332631f15c8ea256e1cad3345d632cff3ad2e8f)
(k 7 16 0x23e4f962a0a9f190b776c84f135423a8ca3c465aa72a6622d3553e3aa75e91d35572948a31d6a8a4e98a5b192d5336292712d5ea327289750c74b96789f6086ac0d96ff22f1b18a8c84bb2ca319e8ea9e4ea4a6a23e7e968a54748ca9c8cbad3f5b8a73ad6f4ce0629d6723a5c91d75b3d3f9191d27c539fe16a834cc9f93a76a31433fe9a5e9825ca7e91c0e3e24e54a3260b3cc52ae3705))))))
(br 126
(br 127
(br 137
(k 5 8 0x65a94b2cfc545be4661ecf1cac14c48e8d1a0ccd0b)
(br 133
(k 5 9 0x1412f45f8a3a790f4c5a29998da0c750d1965f8bf6292a9a9cb292072f)
(br 152
(k 5 11 0x2a65b4c599c755115d8eca50325327252a8c654528335)
(k 7 19 0x2a7394a54d28ab4919adaae2b75d53d4d9cb0672a6a33e92a094333e531d2a73b0cf94c349c929475391bf63a5c5c628af67982464306e69349c94a5f63a584997f5b33c4fa0d27a9c3c2734d2a2c18ca4e43e5297c0c50e3a0a778c757a4151d628a36088f87cfc969059c96d0895fd043c57b393163a9382fe8294a5a9ca3d7f69cdf8785ed361b33))))
(br 137
(br 170
(k 6 11 0xed1da998ed69a3629b3c8b19e43c3c5898adf282c726a56878d3c9ad8549545399f935476d24162aaf)
(br 154
(k 5 7 0xcf304932acc713f67a361a58e31e62e522e579316fa365058f1d)
(k 7 18 0x98b3d0d454c745c18b3f4553122b536fa92559a628b3f2cb3334d155253167a3653d19455315058e5bd7b464acccced5a62f1d2172719e4895643a0663919578cf2dcaf2460a2455162983a296599a62295058ace42963a4bd1d67867c767e5253954d3b50493829334bd8a525058a95d4be630f17a4e60a273598b91729e3a23b3f9993f33e1633e4647662e5)))
(br 129
(k 5 9 0x29ccb1198295d9aa52bf3b4b1b9c419970f14e489ca20e1e2dd0f2831946e624fca74d64ea5)
(br 139
(k 7 18 0x4542c66a2b51557d8d4d50482c3c5395ee517aa093a509826388cccd3b728ac9d465275792852952539489da428f115e72b2c3c6dabd33ac12c453b4d4a568bf2b4a4b462a14b4950457cfca4a455d9a8408e58b1d)
(br 111
(k 5 12 0x10d252595153163a4667698aa22b54f267154f52f116a9cec8acc498d454a86c3caf)
(br 83
(k 3 3 0x47457c6d0d)
(br 145
(k 4 10 0xd1939335f9da20dce97a44679cea54ecc7)
(br 115
(k 5 7 0x4e54520a5f97b1d4344fe9e456732914a8a9439fa1b1b)
(br 141
(k 4 8 0x11d2fce54345299e4755e2ce7e86c3c5fc9cc7)
(br 99
(k 2 2 0x4ec87)
(br 151
(k 4 8 0x12914b3b63aa08932ce7685c3d43)
(br 147
(k 6 15 0x42cb719e2cd5e498975f8689153457e91132a52bc5f9dc55d32b387d4c57a1e2da7649e0cb3a923b676a0957a9d8c6783eabe1e10e14d5f0f5faaf330cf488cb57a8d43)
(k 7 15 0x1e26993365906598d322c28666af5fc748ea533143457876b3caf94a5a4f91533c33ea6d114d6592950a7e29ccc5fab69fd3caea933b18ab32aa8abb42b8653951e3797b58d962f4ed59abc698b74188b58d96678b72cecb33e6633dda59a963a22c99b9465c54b33146588b628cf8a9154c966a521e630f)))))))))))))
(br 127
(br 79
(k 7 14 0xc36a92d9ac650d4845c46fd0c693aa6268af31d0678c90360e4e40d436f9435794323e7e6b14a4d5832948c98aa1c750d3a8d5436764b4466e35182893a334d5de7a930c5345be20adf1aaaf4348765849c3d7e37d1f5b0c56f84f58b193c52f4860686a9ca98295069cc9c98d5d4624f4d56d5e4145ab053181c7c88a329c9ca8794a788a92e451b14972bcb1304cb21ebf50e3b0b)
(br 135
(k 7 13 0x6314b41afcaf49c8992f25c8f5f9835cd13578836f88eddcbbc4c60d8d3b02cbf65a4ca7a2e32c75d5d191972fb18479cc973acafb9893afea75b0bf93a3254963658bfd4626cf0a65342feb6a94a456d56c547927bf8a96f96b89ccc65845926bf33ccb8e9cb0b)
(br 101
(k 6 11 0x24429633390f1828d510557a9482b064e62c749898b211230d23a98cb4435be29e4e7895e4897ecf)
(br 137
(k 7 12 0x12d26296ce49891f1d394aba0c50cceb588f20b334ba422f5316fa9c829438e91d4466637e5a8ca173f27e872661b882c0cce29ad629f0e295315a4c521c914b848a5d1fab8b2a9c8ea43339faac529828c9a22d4b9243512c3334650b9fabca8882ce482cfdbea18ab41666cf)
(br 143
(k 7 13 0x10d294cf5dc6aa1a9d26aaf18ac14b46a852d34a8b045fb3d5b82a42988a32be22e508ca86eb5dd7b60d11a283babc9aa9c53a8e4e5353133e5a5b45f576671d13330e3a98a4294aa230d516a90d728c32d65b39)
(br 133
(k 6 11 0x30666533145a9728323a1e31d3550d3151e72b0c8ca3acf0916194672abc5ae4e15b0d9498a5fe3252c5697aa29864c5aa62ccc57c9e3abf)
(br 65
(br 129
(k 6 14 0x8714d1fa62459d6bf6ac8b9268f37c6299d393944458a9c9ca315058b85ec661a54c6793875b7e42a724ea3)
(br 81
(k 5 9 0x62d0c20abd75a9c5aa244691e4a9424495a5592ecf)
(br 157
(k 3 6 0x72ac6ab919a1bad11)
(k 7 15 0x19c459be8f2d4e750d270a1a583fb18e5478ce68a5c7706e4b4794b8de7391e9309d2326718a4375912479ce232eb248c5087053c42958a494b8c3354b13954248445e873f17aeb08cd0d7adf45a9c8c89aa2d4e4655a398be0e2975886fa9d72cf01f91d4364f435fc28675a5a1b5719c8f4b92d4585494e96c74b524f0d23b2175afc29ccf0ceabd8cada52a0d0dd63993f2d5214b4adae46b33dbeab))))
(br 95
(k 7 17 0x97a2887a697f9a8a7274f52f12f2d33c50dd64a4c5968aeb94d5316660c661a5c530c34ba4c50d12a793935a7c7499894c9d498ec142b52e4a663032a6998752af351cb273544bb163a3ae0721075a1c81a9c53abc50e3a9793850ea3272671d4852f46c34628b1c0caf1ab273ac75cb55a52cb29d72d60c75aa7278ec64474c599926908a61ca8ecce869d95106b4ba3e0717)
(br 83
(k 7 15 0x20a3c51117f90cd425e8b0d569431199a9ce3ad57672a6a1875cd4ce8b4ce3abd2528e9625095a86a42e5244908a53563a8293188a1a1bf1d67ae48b9871d652d9d7d29f0539d338e94208d52c751112750b5446c352245c8d475cac3043c45ca869a24455ab512227b038c9038ba664c642829673ae3a25dcac5)
(k 7 17 0x4cdca546729dc14c52b5311464cd535ea0a6a8932bd72759a24ccc3629659ac752f055d2e3b2912e55962489726891d39586162a967c4456a728ec34b18eb14d2652c2fad96335856d2d9e30ca7cb6a625aad9dc649f8e54162e8686b15a938ca5f03))))))))))
(br 129
(br 79
(k 7 18 0x2a4d74f0c53598e49a9c5bbb4c11da2230d3b4accd4f1051a2c14e5505391ab2191891cd6d22fc2fe47053c67e3966214ebf17e51cee2ab90b53160a45a6221e428a853b9d0f9d9316fa941cc09aa93391e8c85c99e7e6b1318ae0c972328aa370b5f90b123339aca3938e5314b75392627e9396c8f55ca31ce3e2decb6f882a9d8ec3)
(br 97
(k 7 15 0x3b23d3f37c29d8a0edaabf49c5294e6b1425fb2c2a57e2fd1e5296e639ce4b835cbcbf5385f9ad27630e776c4d1f2828ba524a5174bc13a4d1e45d33658974fd2722b2f25f4f5388f85923464b58fce48f8974791725e8fb4d271bc5cc1447a5d4e03735a2e8b15c3ad2244a9c18d4e9723d7ee5)
(br 99
(k 6 8 0x6b20ccb43d1f0918290db48ad98856a462a6ac4c28e0a0eea74ce462f6d2222ed988ad11ac128e2ab9)
(br 81
(k 5 11 0x1731f0778fb7c5cb9d3b25d4f17220dce8f139345d68a97273a9c53b2c9da62e5)
(br 115
(k 6 11 0x15aa708f29e2a91a4278cc5050ad76a4278a0a106a786ae4999771a71553d4e22a2fa3d57131065b9269c94a899a727)
(br 95
(k 7 18 0xa70996aa0a7294e9712e39907234fcc107382b4472cc41446aa449d91a4a5224eab494b964615aed2ef05485820bf11988915548ba5216aad769cb3118245cdf2a9633b8aae44d6462b90d94a622462a4a632589192d52372872c14b10d729464b750cbd9990d0df8ccd4bd3c55a41682434e54a4f18f97f08f86ab61615b354a5419090547e1e25c8b1dcf147e5eeb)
(br 83
(k 7 18 0x45c4c4d4be47a9a72a82588de2dc8f7593989a76226d33c65f1717a628bd11aa52dd063e882b15113b50d2c5222d572df0ad5c8b9439062951520ae58988316c6b75c7c828e55c92f89856c4dbf4f0c6394ed4163e49a9f272267288b43a4ecb)
(k 7 17 0x23c2950645dd6a1a664ce26a2adc395134450b87ac6a290ecb57d4f19675a272f1da456622b52989c7c32c1db778f93137a0c9748c47d073f5b9d72724c6b05ebad065a96235833cd54f5c8b9107134eceb5b84ba9596df))))))))
(br 130
(br 135
(br 137
(k 5 9 0x14122aa9a7e4feae1de36d14e45b87767dcc4ceef4f)
(k 7 17 0xc132c85accbf122789a296953a48a546e821973d9c8b925c59972bf12659952af8589f0834fa94b9628bb97957a52b1a9ebf88f9cccd7310b39a0c67a16b35bc755110b59ac614c5fadd3969d7f37c859155345b9dd0b57926cb99883177b5afcadd3cb3a9c9c2cd2d31c49e53154991d49d1154eb620e3f3b2c6a988b8b55facc73858a9b1441a5cb92bd262fd9eeb))
(br 79
(k 6 14 0x28d1d2871b2ccaf09950441b44a5d3ccb1965656649a2aaf9391e1472722caf7388eb459e4fc4bc9cb95fc2d630a71671d2bcc34ee36df)
(br 143
(k 6 16 0x16f271860c7611dd5e99c4d3d2fc28e4e18a53541ae9ca8ccccc6bc62e49d3331c999cdce91973899739692da48a38ac751b)
(br 177
(k 6 14 0x488b333af68aa6adf04375afce719ec72bee52b699859dbc8ca4d5b4cc34b3dd64e51b2b33350cb8c555b8e95b4567656e9f1732c1beeb3585fbad0645d66ad9972315e499cf27)
(br 156
(br 158
(k 5 10 0x5651d24620dbe5b9664795e29ccf8dbacc098d606a2af981998c3aca3a52e9f17236e7)
(br 167
(k 5 10 0x89c2d335555f1864662685aa62275d99ddc9491345d53be90bae953aaa5b3f13f59a2f4d19f5b)
(k 7 14 0x165454c316f1d5155356d2914e5662f2327e5399e5f52da8c4c75a3646d9e91c2c5351d8b8eb30e16639ce8d837d4e67bac8532cc72bce79397d22ea096f9fd7493d4d158990b4751348e8b192b248c78c9d7a48a328b8a520493a169d466fa8a85bc4ca9c9d5b96894c4c67c2c5de2717ae91948e8a515db61)))
(br 142
(br 148
(k 5 11 0x29ccf29e53d332bd9e22c37abd7f0b0a7b5b7ca1b9cc74b48ca9f13)
(br 140
(k 5 16 0x8ba16b7ae659ab673d754348d99535651d689d148bd2c4f55b33dd727)
(br 160
(k 5 8 0x1d71b16e73c2c8dc5d1329a49d175f8a6a8b7768ccc3ae364ce2ea9cf44fe2f5b)
(br 164
(k 5 8 0x33d3f19f150c38591b8bafc8d98a91cf4b8d3ca594b42e2ad12df2d)
(k 7 16 0x11345c4cd1b0b1a28ba9e96a4ebf91753ca1c36364ce277726660e2617f0b8d90ba99776368653e962fe4f3f22e9391b45ee62672706f61c2d7eeb13f8b825c5c85afd4f99aae6f94b968af2fe4e2fdd74d24e30cdf50cc5758b31164bafe164fe272312d4fe2ea793f85a475b24e6044ce4f237593f739338baa73d13389a3672a4e48d7ec7)))))
(br 114
(k 7 14 0x266bf0c34b5d62feeb998eb91a8652e2a1874ba7a771708d30c61a9c61ccd415f8a767c9c9da9e14e5b666eb3557e4cd176798f1b14e4ccc11331563a46758c12f4b3678c73ad333562f1323299899bad9e598cb14f65a2a2f96eaf3ac8329ecf93a370b)
(k 6 10 0x8d17e4ccdf8d8c31815fcce46eb3548ab9c5f84eafe525362aa29db0b2a29487698c9aa36c2a4c4c30e468a85fc9e16639ce888df3ad153b62683))))))))
(br 114
(k 0 0 0x0)
(br 98
(k 0 0 0x0)
(br 150
(k 3 5 0x1114d51745539)
(br 133
(br 117
(k 6 12 0x4342dd1e89a3e13abd5fc74a1ad423d6e4763eaaa4e2c4bd475415fab42bdaa4763eb09a2b2906aaa4e5559f390d55e8a6ace2b0f)
(br 135
(k 6 11 0x1aa33d175286aacd5e3e9964cd7245ddb1d0f18e91d88a5e2bd27949179ca33150d54fe3a43a4e4a96a4fe2b31)
(br 103
(k 5 9 0x4e95e22d332bd1f2371752c7422d335c91d57c343454b15)
(br 79
(k 5 8 0x3b45fae42fddac324ea5052a0e4e24ec35fa3f4d26a2fdda528bf8aa1c8a98699)
(k 7 22 0x11eb722a2dd0e17aaea7a264591f3f1bc34d1f3324c2cd1ea330c4fe3a971731b106598e637986518ce8d9263552f2732c5ea26948ed2b46a8a18ea2ab311d78b2e4e2d2a6a9299c75592e3354562eaf0c186857c75e28dc7c44de265a3e8dcbc49d863c4a69458aabd294655a22b274892712625c9150894a44af569312cc974e8b95ebc63abf)))))
(br 134
(k 7 19 0x8ec6c33e46eb23b1352ca8c3c4cc5ec6d5b60c7599ec1adb0f39d134ee3a44e5e44e23550bda4a548ea3e1a7238999e2f5d74525e91ad4275d691aa288d3487c5c4f845a9cd18ea2e48cd491a2e9aa4315)
(k 7 16 0x5eca4588b95e9221173324daa1173324eda3e90a296d1266d5528b7ab6999aa65d558d939338c91a2455d19e8c90a46962a5b29338fc742157a504eb53d336acf44f55247457ca5112c45fae55a428fa3ad6a166d15292a15ac733d4946868c75494c53d9395d4c53f4f63315)))))))))))
(br 137
(br 121
(br 101
(k 5 13 0x23c37845a4d2e55936479fe5b96b67a3f0f10f21a3e7fd5c19f6b2daaeaf856a1a3f27)
(br 99
(k 6 10 0x1f2a12a48baac379be16d062a51e930de2f91e8790691dbc6fa36558de70a9c4994e2960ab9236cf)
(br 98
(k 6 15 0x444b6932950f47d2f093829bc4726c41a2e23a3c5708b26dbe93a36759f247a1e37e3eb71fa37e3672837c9c4f64f05515d623511262fd4bd168ba9cff)
(k 7 20 0x2946f2e56691a7635b7c4149b3e4e567bac33d271b21c43d068d8263450e4d9d6b71a2167058d9f2568cf759caa71be8f1d6ab12659c7767a5e37d4e759569721e8299e298cf37887b44ee33d1e438fd43c294ad2c506cf4b9565b18314aa72b50f354a13248f24dbe97a2c2d92e4592a5091e5594e75c5c5c8df6795616e7e8faaeff))))
(br 104
(br 135
(k 7 17 0x11d23aacccd6f23acf1338e8f9949feb792967a2b391f2a7949998f9b799f6b12f532531f0f923a4f52923b317ce0cae1dcf18fd5c9c9877e96b82a067fb7c679beeb22a5ac5bb3c50ccdfaed0ee59a9e75ade3e57e1f277679bf1b1965444dbe4eb2d4a54559f2f)
(br 156
(k 7 18 0x115086c9c9b57a7e455038f88aca65ef942d190f9579434ba5e81915699969fbfd1721adf13f539a65792e6fa428ba3285bac4c63a0eb1d7c9658585ec761a81bc42caf17f9661f365939418b98a1678316957d1450a5441942c54cc8cc55befd11a2bcfd49d1b7c90d75b3c8e9fb2d)
(br 142
(k 7 16 0x484bc9168fa871516ef94b47894f55dfe5ddce8b8a1be59e8fccc3f5f23b59e5e8fd82a168fa2e55dfe90882a2efd47de33f28a15ef17f8acbc60a60a229693f16baec65355051522b317eb7c859173fdfa3e622d317e3e5ce679bf1b23e286cf0cf30b05f294a168b9beeb)
(k 7 14 0x48d2f46cb523e8ba5f0344447dce47d6e4b89b4455e2de5ef91cf3526a8a8de97c2c8a9dacf1f28a91199a6a9f8cb78a42ff22a235e29ab7c94cb4769e237e625170a7c94137cf94f62a2be6a4d55633caf4a98a2dda6fd))))
(br 92
(br 127
(k 6 13 0xbf32c61c44a51a6479968b90f5fb8433a22a73544599620d4e29dc260b7c56a7eaf2722951541499abc9ac0daa4cd0342cc36093387853c565ee516a618c19994e305be57b9c435becf)
(br 120
(k 7 21 0x76d54b8c751716e96ce4e12732f24ecb10a1beeb2d53b32d1b4bcb2c546d224e1568b52163a476730d30a51457c75399195531cbf9fc4418eb74793997a94670e241a226394a1d657adc73c6e726591b5063b0523656a5e8c917889970304ddec8ab85198e91b9d821adccb4560a4565f0f)
(br 133
(k 5 10 0x54a468a86b24e4e66bb48ca2a23c9cadcbf82bac22aad76a7272aae8b31cd3)
(k 7 19 0x2b5828790c6a96eeb17e97a1e4d4e5608d537dd70d25f3918256a953f05fbb5312c329aa9c29a8df879a69c861a5e9daf299afdca63c542fcd54f51b4e4e172a1f1918216e72c5d5750c53982bf43dd61cb1f45ca0c3dda63872dbc4dabcbf2dc7597e3ad5ec1232a0a243ad06a51aab347dcf0513975c8460a0a30494aa22de8b036652d768e759a471111b75a1e65a2263b3c2bd831d))))
(br 98
(br 126
(k 7 14 0xa7c74ad2ad2f1315691b64a3abf0c95fc9c9398eb712f49d2698ade5bc3c8ebfc65e8293ab33309997a3a14f115467e4451d23b2d4bd662b4aaa7291222cd474a8dbe462df3952848af6622aa45aa6afa7f414c62a5448caa33f23b312831599b7c4ca728298297c2c5991610d325952f262ff2cd4e5462e23d1d29cf949d0f99a16e5)
(br 127
(k 6 14 0x44460a86f930c4b8f926731888a7978b545d2f60c0c998819f28f888de43881c46ae4cd833f186d513f23af930454b9e228a8e76a8e797b4c99a5f0f11e2951522b3f4754e87b7c878f95390ecb)
(br 130
(k 7 14 0x14311fab9518dc3ca1a371d0cb4b94eb988d5cd2763ce4659aac911d54ca9939bb895afa9c476662454eb76f956648df3046f9831d32499c6d7e5243794f3957cc98b89387bac938c1ab927a1a364552d2831b8e92d3ac489d6b33e51518e2677747b046fc6e72e70cf11)
(br 133
(k 3 5 0x31d1f22abf394c9)
(br 117
(k 6 12 0x12121a72ca52f45c9784593659a3dce3782d6868d89b978df1f5f91f23c56c6c6f5389d6a85fab52f43d6ef92a719)
(br 115
(k 7 14 0x8f44555304a54849aa5299c54b788f4bcc94e497d3e064bd1169840d4e8f30c4990ebf8d8bf9389e87d30d0a5bd8e8f9992f2dcdef92e2489392b55d98a9e1871b7c9670d2828d8ab9396a18e66598de539871f)
(k 7 17 0x989824a62abf43c4bd3581899887a7a46b597c1390e8f1431f15a558ce6f252a7cbd8e4756b17747c6d2f057658cb5ad53506723065e978791511ee529cd52aec9141339034788b1f686b5ab456c7430dab0f28663b84539418a9158f90f70cbc8a8e52a515438e5618ad70a3b1b5f899b1c4ce830f57c61afd2f1035fa9c9e98e8ea36869871f5bbe48da1f1927288c5cdf)))))))
(br 101
(br 127
(k 6 17 0x1c2a8a9c8fa1c53a3c7ebc429d5a4f54a54a62708a54e89b96aa26196a2b582df23e24dbf5708bababc5dd1e07721b7cbf11d734995657c3c61cad6f96acf)
(br 133
(k 6 12 0xb7a5d7ebf8967c8f90b64c5f243a5d9e29927331fa16d39414c9395333f55e8f93367c9c5ede2c18af99a8270a3a828ad729fa5ee2ec7)
(br 129
(k 7 17 0x15b7743a5e2b93c6f1ac3255a6723c728c9129cfb954f538ad136e523d0d8f88aa9ede446662bae54cdfa3e505788c125cab4544bab5dabf232769fa2d2e528b315fc5c2457e45e5e3e63eb708aab4cd415f23e5e2c71fa8295794a6a97c3c8ca62554b576986df)
(br 124
(k 7 14 0x9d9bcbf21c59a3691abc9b15eb724c14f1b5faded7aee2b8ce8b25c8da3e90a52a098311a78956a70df6f10f1f568e53f51b15b419889cd75794751b86b1c2192629e6195c4f6f61a4c345a4d2e0fa37a1a9363886a2d5e4556e2dc9b8fc3c578ada7ade709154755146ca4d3d3d87a22384b75463e0cf1fa1821abebf332228e9294755e2b50d8da6225e9946cb518e1ecf)
(br 120
(k 6 11 0x49c8ea5f0d0af8ec3d2913d878af4755a97a3296a1b152c24750d465be4363e5b821a4e1eb318e6f86fc751b7ea4e8f90d4bc9da64b323b1587a533111621a8b1176f47dbe1be5b9396e436af23)
(k 7 16 0x88abd6146d172de5551719ee599a3615ead222cf4142bdda2bd4e8da66e5938b714e5f91d99a825baae37a2e59a5c8f7085797e91b958e2ccaaa7296a2aad15a4d592416733d4447091164a728ac34829928ac644d55a9ccc42fe628ca2e82c75be2634126a9e9359895186a32df0fa45b961efd))))))
(br 95
(br 127
(k 7 16 0x7cc2c47c7d210aeab48f499ca3387eb9433d0ce7539433063e90c0c4babc3f434de2d51a711989438a95e40d8223d6b73a9f3329e2bc8b1bcfd34c69bc456a2297999061f37f20c7e9f297499154c63f57192338e520d2f455a6e114f0a64bd5c3e52f2f23d2633a670f0d34ba1ecf)
(br 133
(k 7 18 0x34a5cc725515262bf92d4c498d051725ac9475fa554bfc5519b097f15d8ecfc5ad4c08e7e4badcb3a19712828ccfe22f13049fc144aa226aa861e33145d714351908b98aab331433ec54b5c9d5a4cd6b3f49fc5c69b863aed07ecfe628695e8f98ec3a528a8972bc7eb1d5a33d9222e86f915e63b9c21a8b8e9f27691d48d2d4d5195045ec54f933d5a20a8560bac8a88b34c96bad4faa8f13ad932f)
(br 103
(k 6 16 0x4795548d173e43855b1d69992fd11e8bccc5bc9c93c149a8e176a670f2de4b876a5cd387cbc5991e55926938de82c6d4322a9f8b782a4e4b87e2ae3626e5eeb)
(br 153
(k 7 17 0x11d17f475559fa9286bf4c14543f6aaa4a228ca1a60c152920a88a530323a10f313068bc75fa9483ecc4c1253551277f81a0aed182113451832d888da909198ea525551b206c1475295260a57e2ae51da8a8abc560ae72861bf3d4a4aec64991cb0d2834982ac2504df1db9b81bac8e8fdb58f18da530f)
(br 117
(k 6 15 0x4bc76b7d1b03955a938c3434bcc943ca0c6df226b431cb2f81c7cb7414a19064348abe55a21adf15af98e88d729a614c1334e36a7)
(br 143
(k 7 19 0x7c86759986608ee55d5c5326d4323c7ccfc22a997ca2e4360ac711578a3a649429f982475da56a62df2621f37b0b37cb04dfabc3c29c4c96ab3394c37c9be3e50f78c6c50dda50cd54bd1b30cb5aa8c3648f9878836f856d0c94d5d314bcc346dca4f4ed4c5e23061b031e286a229da3a87b4c3e62b23)
(br 83
(br 145
(k 5 10 0x34c555faa188aa2d6e3865ef91fb052ae8ebb438418eaa8b7ea42b8b7ce7)
(br 115
(k 4 6 0x3e42da3645c0c98936df1f2af)
(br 111
(k 5 8 0x8e9154c61a50bc4aa88ad565e5ee628c8ad8ebf4aa90703)
(k 7 18 0x33be481cc505127af98f8ebf449df22be2a19d319fb553b0aaa3a8b30c7eabcc745e7e1fa1a3e4fdaba4e63d6f0e5568fc7e95a6781d0c1a76f7ea4215b213f4338df2750df249e0b6b15a15a991a6e12f5177e869d54e58a8c93f456986e581cbc4c4d37ca4e4c4f94552f30c918192f455fa8288299c7eb4e3ab708aab46ab25f23e4c9828869924d55af94f4afc54b5cc5fa8e8fd5bc854f51530dcb1b))))
(br 73
(br 112
(k 5 12 0x21f1b1be16d2d3051b9a8df8e9518bbf4b51670508ea5dfa828aba5d1987bb45698ef9)
(br 77
(k 4 7 0xaf2448523ae70c6c72d487)
(k 7 14 0x5449d22c4c9f5051671715b1d1626921a93a2eaf1314152d17b1d45dfa5a9861f50d2848aca5319390f47632f11039a86f9391b4c52f7e92724f4f24f5d4a61a2831b828ad1f43f55b418a87d8e89a98c82a349ac756a43d86f90fa37c46a5cbfa2c5fd1655d2e87568c13c493be55e619353f4b5c9d198788bbf4c38ebb41db31456064550d31df23c63a8c91582882b7d66e7)))
(k 7 14 0x5eeae5ba5e8d8f12628aa36f94d68216eba3c51121b1b2dd865148a8bd2b5fa96b4c7e89797aaf0f0d347cfd437691d25e8ea22649069193547519c1bf45edfaed6f8af73887bb494b0cdf2acbc8f943e826fa9e55e0e0637cf140e2e57)))))))))
(k 7 18 0x1cead25e971bc6185ebc55aaf29d171dacf186df2aa578bd6fa2efd1557c8df7e9d439e4f050fd3c5be3b4fd698e775a0cb8ab23acaf7c84db7e0a37dfa978f18dce4788df34e72908ed37e371d1fae523e49d1b578d373a2e2bd2ec909b1befd2af274991b8f9a63b56e3f59f0f)))))))
(br 134
(br 126
(br 104
(k 6 14 0x8abe43e55acd16319564f1262bd0a13c55a58abc58e4e5662e62a5a8a8ff8ca447ba6c4ee4e4c5fe3e62a99a2e8cc3c66a4e7fa2b5525a8c87bc468a8b90b8ace4938ff45cc5456734d)
(br 98
(k 6 10 0x29d0f216f739c98a22df12981a16918f98787572a6c72a5226cbf28d32454f91ca97538ad4c5beff1ab171633dcdf568514f8659c856c46324a61e20542cd)
(br 89
(k 7 13 0x1a66b1c216f4f9399a55ce72fd5e69c2c7086f57c6c858c9938995791966bdc579514c4f1a7c3c252cd19abd7b9a65b99e70a9c8c9273361e738af919c2df0df668c973856d8d0b0359ab251537dc317)
(br 95
(k 7 18 0xf939c87aaae112e81bfc87abc384c785ac6252af7fa3649c49d275329f1b8792781a6424dfe6793185a46788e757a368b0ff81a363fd5e2bdc2639a6a714d888b140e5232e464a61e8d94515ee534d2d58ccb555150a698c3cb746caac8dc2555e3330e149d338794ea1a06df1e218946d144bb953511aa72dca14a4ac9cab14bd0b455c2739aa28733455ff17)
(k 6 13 0x10315d7f91581a46a71ef6b1ff0f42c9395e26c7cb35ee819515361f3307fca4f740d5a8ca9a8890363864bfd5e91b7c469ca15f77455c27fa762ad9a39616589ab17)))))
(br 127
(br 101
(k 7 16 0x8733ca5a2a85abc4d98a61c3ca714623ccf19f6b4c8f924ecf19ec94750f0c151abccd5a8b550d0f415a2618d12a2f953bdc4789354d8224f536792f4755157c5aca4cd284adc3df2df0862b4c9609ab030739393b8790b8191913e67c9cf91931519b2143c2acd7036f857b3cf960c66c0d4ee121f17)
(br 81
(k 7 17 0x34ce11a64485f729be70a6a5ecc44f91e10e9b729c2c11071511e8b84db54bd1e4e1538bd6fbac26c8f20dee4cdc24b54d222a6ada4f9338ebdc96b952e90864cb429d924ce3af75442f92ee5988c98a8bd23ad555cdf2ac9924ce57593316a4ca6d6345c37a3d82c518220c9b5a89b2b54e61932f90f76a96b354df75b9ccf)
(br 156
(k 7 14 0x47542d519e60c140c4d31bec315ea7335aa3556226e0a94bac82860a8461b4daa56b947b9be37dd62d662e71ee94cbc3e55a535295aa8a8b832bac8f174718e841c9e223e48d22f4513715465be3e45395ab54c4add1457c55ce3e65e2f4e7285eed1)
(br 111
(k 7 17 0xeb23c5eaace711e7bae45c8d1419329f17231abc879d62990649a42819ce829ee27d1d43d729b1722d4831ceb98e84657a4c8bd46b4521568d5488b94fa9c5697a5793ee11424fa1ec33245a936106ad39c99106b5414974f97a252eb4c55127cb1c554ec5)
(br 151
(k 6 11 0x15b1551434e532d50d1f153878c58e929b1992f713656d5ee70bf94932e538457903474add8cc97b94372853709f2a7)
(br 161
(k 7 14 0x2cb3117e4c55a60c9ca4c7c3255b1915b1d2962fce517eeb949122b4889cabf93894afe2a4463e4c63a58c55ab4c97cccc20ca716cc33564eb18bf18653d2c7c8c73308356bad2e3ad165251949d2d4a4cf7bdac4cd3e8e91d1d6b1be44d63229e528fbdc98b9c94abd5a49c8c9335155ab191e82bdd5524ee788b4470a2b17)
(br 171
(k 7 13 0x24ef912e679277cafc2d5ca56dce23df27b88f96b1440e6270ae4394eb4d88fbada27c953266e15cd6315a8ea1eb1bac1d65354666e51d7035f8a9afd8a2fd2e4ccd323a56a1eeb18a68bdc5c98ae53851ec116a40c8f4f89b25c47be4e75f93327d8ad5)
(k 7 18 0x5fb4d1929c53bacf721ef925c69986c510b4ed4f45d7e7b933539a28f8ad15d609f2bf1326abdcbd1514a666b94643ad72c31ef4f232a71d67bb44999cb173851e23d4946452e522533387a8a52e328b9178a9331ae4e8f8b961b06d74d27699a9e0a6d314ef70a6699334f89f619ee14d4f273344193697b5a0634c999aa27da25c8b9a8a5a29d92f71ee99b94345eee71a6e10d17b9ca99c0d1f11))))))))
(br 114
(br 139
(k 4 7 0x1332229c93965c14d3454c5)
(br 98
(k 6 13 0x9929c53e229b1235b92e449468fa1e8ab0c9994e51a9ee116eb914e32c99166e729b0b619314d97221f4d136ab1973b122c18ebdc5fa869c946859ce46deeeb)
(br 95
(k 6 13 0x24ec15350f23d1f26661c6c8db9ccb355110c225d4e534ed252cb39c88a3d363053120b1b5c91b32c9745586252b4b054d12ce71daad75c0cafa3f2f)
(br 129
(k 5 9 0x4c51f24e98bdc97c3c94893a7d828f92f919d64be2a4be1eb9)
(k 7 17 0x3acb946d153848b4cc57c9c9731c8f860a6c60c9e523063a878a12d6164a63229e5e186c91824ca362665ea6c2ccf2866199e87a6c88911a191d8dc9c3addaad5991af7094b052149d1b14360ad65191eb37b8c32e63e5b8d5878b373893bac6aacc975394d4e5926798f051c28e8af9389712f579734518267c7461a3b312873b31a67c9c3790ea891e49d671f7b9514661ecb)))))
(br 100
(br 139
(k 4 9 0x4c95a222af2de85c6c9734d0f5991af1)
(br 102
(k 4 6 0xf146c389291e48f56986f7)
(br 115
(k 5 9 0x57dbef942c57a16b33146191d50cc359bdcd51be5395a6a94703)
(br 123
(k 7 16 0xa1b0c32c745325b354ed2726a6189193cf44ac6439922518a28c624e3aaf0af32b0d6a4785aabd1d5eacc1e451b046d25c9dca4a2932b30fa8f57ab426aa7989f28f91226431b0d6630ce629cf25ea7647891414a7cecd54863a5595ac5)
(k 7 19 0x4f4bf464e131c37d3626af9618f1a995a9986fbe64e2bdc28c9a70f1f3231f23e535305393561e8c9c25197b0520c7ca9c4d5f20a6f9939a68cacc50936c52ae49c56996f94748b4cd5e25d2715b335f933638b32b5c262c2c30d7f03)))))
(br 98
(br 112
(k 5 9 0x2fc49c3c5f95d1973330e1e97a1653be45396f03)
(br 124
(k 7 17 0xeb146758835fa9f2745475a723ae663063a8291d4ed3e6396e5fa2a222f773c7c5cec67596ecb97e156eb4cd4d3055a3dc9f2fe3a23e9f1b0f746cb77593929b1b6199629ab729acb4ed1534d362051b66c3c69894db4d3879cea1a3e8a8e78dcbca19d697c8c2de4e6397e334f72fd5b0b)
(br 123
(br 117
(k 4 7 0x47d392d71d58c5992f0f23b331330b)
(br 150
(k 5 10 0x9cc9c59b3448ae49cdb48dd3cb4d153b2770f16f53cafb7e229da1f31)
(br 135
(k 5 10 0x46ca31d0a335594b9ced530c38ecbc68ce498986d5)
(k 7 17 0x46c889cedf54c5ea3c6f26459c153b2332f2c61116face4e49e3e446429d88f37e622e527608b329e3657e5e49cc36a8b33452e9f059b9c4faac7550e225e847e87118c8ab4669a50848d3c4f7032724ecd82888a45193365f391a67389946536264971a2b32259aad16a999866f873ae499aacb54489b25e61a9ccd11ead2d4ab27d2e26c82a7ca70973ab0cacaacbd5989f37c4dad44fced831d))))
(k 7 13 0x4e45c911265054f9aa444a7234bf2f4918da9b3555a5cd869c894cc62b03143262df47d19122d5305215691f879333050b9c859b7c609be50e431d14e2cc8f29e2e14edf9388f8d8b785ce424dbe5fc3e0aeb))))
(br 112
(br 129
(k 5 9 0x182ed0c73c6462b52e2b49f60a1ecb17315186eb)
(br 124
(k 6 12 0x37c27ccd6fa3f1b4bc4cc2c29a9b87a4630e3e85a7acb0c16f8632365ae670f48d0b65ab4608df1746fb0457a652a5b89711b4891b5792e5bb7c49a374f42cabd755abf24ea7)
(k 7 18 0x851228ecd515047dc476c7529b291d2b4a8b043c63b3333d2f46e8a0c393c45434bd5148ca1ccd29aa95b2cd31968ed8ac2ca70a2c7450d2fa2ab5e28ac5c9d876a4e368ba5e6186fb3ea65566632e2b0f17e2370b4faaa5252187a3a53c1446d056f8918ba3e1bef11231b20d7e2370f5c8bf0b75fc748d45d233355a2a2bf608bf1e2ad4555525e16eb)))
(br 101
(br 139
(k 2 2 0x46d05)
(br 129
(k 6 13 0xb8863bb6c69ccc55547c3c65e8f982c30bf3b5221da9f61a728fc9c4bc3c29e62df13e98b342192e4e5828fa4ef7)
(br 135
(k 7 20 0x24df28a9833519b291275129b1911a972ccb72621f31b9aae660a5e5992e94dbd1f33c8ed6d27173a6a5e47497abcb37ccec535278ea5333099c756e46e6aa884dbe67655e4f050b54da6a2d6328d95e465662bd8647666f7)
(br 123
(k 7 13 0xee68a7b1b25c99ca43a99b192bf270b3578b1b7c32b3e4e4c527998af5353649e3e0e69b4d519979275be162336347caf4848d11b4523e6fc9efead14342c7caac88c668a2ad276a861e0e0b3929699a224ce329c96ba28b333e4e8d826abc8f5ac93858df47ccf4be6a2bdab1d)
(k 7 13 0x15f938b58e935476628abc4cd19a579865f91af90b77683b55aaf47e4e5ac78a4eed638f149caf46d7e17ef11e2af46cc18e93149c4dc759e948aba7d3915e4ec74c182827d5f452e2ad1873120df30b)))))
(br 95
(br 117
(k 7 16 0x3c446a44469f2c134c8297ab716f135b7c0cd61bf033c54e2b88abe4aabc63e49d9e999a6ad2862cd050975bd0e4e7695e14f276f85ac1582478f18fc745698237e8667a6678a3a69ad76316f60a3e61ac658dbf0f10a10a9d8e9f27688f2cc4c97a919318ad0ccf5694360c2c4c9f22cc9396e85ad6f934d5a4c666534998288db18ad2d42de9a56bc56351461a865664f051e3332d282c2e3a47e1f1b)
(br 124
(k 6 11 0x11d1272730c61adc2b4689bf274894b4d8ab94d2f5786ad3586236370f12237caf56891235326191e318c35b936e724e6989153eaa2bd5b0b)
(br 115
(k 5 10 0x8ba1646e62f148c418e64da5e58d1b26d11989164458630e2b0324f05)
(k 7 17 0x14d16e9891d5684ec74a6a668aa0adf2bc9aaa72f1335bc6e1e6988ec64a2ab5152644ce3ab723b1b23ad34462ef148ca2a3a9196b4764e979558a88eb4d154c4ad26430d6e47a629711145a6cc7166af2664755a474975b9074323a988d3569322cd5f1b1872f788914760b0b0c176845686949298889f9788b6a8ad5ba1e47bb57215b4d48897d35868d90f4c5bf03))))
(br 89
(br 139
(k 6 11 0xaf46c2dd1119aad0bd699bf1da290b4756a46e6a58e2af11ce2451b3b4e79c8df42c5bbc46fb9e3b05049bc66a9c96e8a9aa979a70f)
(br 145
(k 5 11 0x5bcf129ccf1e2ed11d7887cc6d5e6a8b567aaa979db0b47c88927a1aaa90a2a6aa5ee7)
(br 151
(k 6 12 0x23a669a64c56f0f50d1f26234ddb0b0ad5aa3a17ab2d2d218ca5a4648ea63358791d53da6858d39cbdc2451d4e5eee7)
(br 135
(k 6 15 0x11b11e8e8b713b4d334afa5849e0c8ea3f53abafe33da6b18abc9e76334c319eb734e36f92ae6f8df414a9c9d19498878fbac758df30e9a54672578b799e3adbf352b58f19eb78dbc41d75760a36f7)
(br 141
(k 7 15 0x78b3c53e4e30e8a8ea86af15eed12227cb524eab0e2a1156b77ca3230c4ea451d2f45eab5e2df1e223b771230557c476f8cd538ad5bbac4f8ea569622d69a415398c89f0714fa9a67daceb0ebb5ab66aa18cf2bc3b41cad6e29f28b39858758b585ab4b930c8e5aca1ce4b5318b520a5ac2cab09fb5cd63af724e7599ed3)
(br 133
(k 6 13 0x145132146b5146f130d5f2724e78c1434672eb14575bb4688eba19516aa521ab3982b9caba5c2be223b51e536d649d11bf88ec457fab9453b67228ceba1bdc3c54628d5e8c9a6828b54753950deecf)
(k 7 20 0x2d69c8938e95a5bafe4e54e39ebe1bea6df1f296a766a91d0ee2b93973be4874ec7cabc93a9d19759a62aadf82c7c7ca7d6333c56545568df8e9859c82b8932969f29d5b18ed667abedf6244734c27e22a304fd2dbe699469ad35395fc8f9114153e319059c99e576c7433ae4ef7)))))))
(br 86
(br 124
(k 6 14 0x9e2f851bad063dd3623eeb2729b2bccd53ad56523c91302488839390f8eb045389766936b123a3356ab290f46d0a57adca6a6a58e5285a7315)
(br 120
(k 7 19 0x57bb44b88ba5d5e28853c7d0f7594d56662bd1d61beeba29da25eba9893a36c7417c39caabd1a6b1a294d4292a81a3628a39e3e87af4b17584e69ab2d15592550f988c72d24ee1f4d485310395ed9443e9ab18a8eb3683adc512237234c5558eae45151ab528697a365890e4cb34859a61465393e4dd14959196b11)
(k 7 20 0x23c9b11109e5f1732314e89455ce106ed638b993a3ea6983031a30f09b29d1f5ca9adf25ccf23e48d353060669a3a67bac9a885b3dd620e4e4f89b5794e0eaaf66857c456a0a25591a51b54793443554e37a1e6fa5e51aae69ad4c71624896a9529a3aa5f4511e2a88d1e5aa262d55a94d4292a892ca698855ab3c2368a8ea431f0a9ad6222d61697aca8788d8ea524292ac124e33e1687bad72f7)))
(br 83
(k 7 14 0x5bae47ca46e71e31f1bea688dad6723351e768baeb20af711f8d91e3de5e2156e3e55e1548ec1466a15155c92a9123e47a466787bae4cd3b5052642e5d6bd31dbe40d6e8311b738cd6199e1e335247052d51533d729f0771229b10548a24832c641badee8aa46d5051a626998e4bc75e2475da4e5d658d066aa2b17)
(br 80
(k 7 14 0x11b3048798624582429628e8c141bb4df4e4619826fa742dd5e20dd68289b6f9ee26d0a8d8f960ad44c96255b3423cbe355be5b8d576a9a3b5e22dced46e46266f726c8337c43dbeed6795734c739aa37d368fa44519be832b6419a70f75883272aba8641586418fa4756af70dedf16e47dee47616aa91e82bb582b9)
(br 77
(br 135
(k 5 11 0x78a064569a3ea5ab7172c10ed9aa0adf16eeb2725aa5ef905323d82f7)
(k 7 19 0x232f74851556460c7d4f40c4bd194a5ee858ed6896a217457887bcc5ce47cd1758eb8a91f7c88cbdd034b60b391a33b206829f24b99e5791f4e5d62e4eb33d331cec785d5442dd633c6a91f42d8298a765165e679bef7262e75cc746f8b91864bc6fca5055ca44cf1a2306329a9a69f2331d20dee8a888c0d15415ce7c9d7631a28eac63c4d150dce7c9d723))
(br 74
(k 6 10 0x56c769e33915646a0a18cd3455228f162558f76a8e73dd468320619f1947a3e39d46235aa8aa7c7b9e30f1052d482c3deec1)
(br 71
(k 7 16 0x912351576ae4f91055c90aab060956ed34d72af25c76a64b128c1955e60868bc42aacf78a1e738d1759d46791144a144a582245d7055ca748c8df10ecf15e97789562e60a31e064c5ce112b97baf42dd31788b775a2a6f8997c943819ee4750f9a9033dc68cd468c15158cb347394f3ac46abc9f7b98643dda6f98547e0640e2ad5)
(br 65
(k 7 20 0x49ae511558fa6690ecf244d330c605ee87ad67c9624299a78a7c7bb1ce7182970f768a464b9d649d9e63a3e4e62ea312351a06499ee608cf5593e21e9f40c6347d173ac38a8cab28a5abdd72df14658a645c866bc616558b98196a40d057390b7cadc828ab7b8df75986d5)
(k 6 11 0x45c44bc43bb7ca3246e71224f96a4e43bc753b60bdc245553bbac999bf0f1560b7518f157d54f7488a3272912363a24ea334d2333cc151450d82f74f93946e1ed1)))))))))))))))))
(br 104
(br 140
(br 130
(k 7 16 0x46d113fccb0e740cb345e868aa465b9da1fe91bdd3b2831740dfa1ce9f2fe36659455b62363246608695991f3042f64eb317a8f0f74f94ecf5c881a353b4d89f09f65b045a95250b3cc57f91f19ec4c9d352beff27b3b1897b8b393a9e29e36999da9f0ffc49a54af308f862d7582b1c9c37d833324f71525e62674373a171d)
(br 126
(k 7 15 0x87bb49e939a6c4457dee8ba768da064c5e645cf71367fbcc2ce4739a08f71367fbce9a7896f1be4b9e660c5d2326cff8ed147f856bfece3de928187fbcd4921caf54c5e95ef717af11ff033a8f73fd0a76d945e90f3cdfe4c4ff4894d669173fc87a2edf8eb1443d7a4edda91a3715)
(br 129
(k 4 8 0x66cf4a19be505ce8fc550f3c4f3)
(br 138
(k 5 12 0x58a5e286bd7893973856d0dbe2fd8265bfd2321e75c2d1b1ceed)
(k 7 17 0x62b345a98b2d0974fd9a96d148d94f54e1e41cd42b70f4d9655cbcc9699aa7c2d1726a93887a8a23d9b3512f3d33deeff15a36a46599828eb9c1d6ad0eb579392be1eb53344e61ea534d17273854fca69e64fdbe65d14294b59ca52a78ada6a7e65c2e3a1e65a99a52a1651a37894f479d366a2953996bc42b4c4acde63cd6e8d8b39c91b13598ab50f4e51d858b4896cc6ca956351d1d622ed)))))
(br 129
(k 6 15 0x2aa10f2724f312e4cd3ae525fbb476c84b50eb76d14c51e27c85bb34f90a7a0a5327282ff79a1f050d3a29f25fa1e6f9d715)
(br 123
(k 6 12 0x27e16acd9e8a19a745768ad19ab8ad4e79ac4446d4393a8a30d36539e2479fe1369f13e539973b166a19972714eff79c14b5aa68884fbce764d6630f)
(br 127
(k 6 14 0xa4b0473c552f1d6d34a52145d0b0e6699325f99a9abc49396a11547b4ccd73c4478b2c8893e6594ef31e705)
(br 162
(k 6 17 0x2866f986e74746fa3a5465a98a6a37e429d9114764ea1854a4e669bea4a7e59a77058d839c15da26da64ce2ef32bc519be65a2e9f95e8ebc4eb)
(br 130
(k 7 15 0x78c9cabc3d4321edf13e16ef96f96b2ac28f16a7037d0487b5acccb0ef331674393bcc5ad1b1438da7e4e4db9c7c91b8794e73b0c1e439c3c4794f1b79a46a98c146dcf3b1e237c4dbce7e6590f5790f286e742d8296893982f3a6c7517)
(br 138
(k 5 17 0x50d5a9a96e39e4e5f986889718e93e54d57167274eceb8795539ec2136eb9cbe51734d31)
(k 7 19 0x4e52908d2d5551c49b0b79cb163aa8957968c132d5330e6a4e5daf911d798df9aaa6a8bc493a625550f1f3353ad9a5e98a32caece5314d63a3ad274e52350531272d32731d76c2c76b9c7c9e614661be4bd504e715eed85a769ec6c79a7698986a998b2123b172aa31421e9b49d8aaac75e68d91d2ab0f9aa428b9554d5ce4c61621e85d55db11))))))))
(br 101
(br 140
(br 133
(k 6 15 0x82a9a568da5159a96872a8339267118e91d2d662f7454e122a8e8d5475864551d4e56af145cbba668d8adbde9e25d1b272f75ae6229f338ebb47b95e8a9c2ff)
(br 118
(k 6 14 0x8b7bd94b2c6c475eee52622bcf39399a91a768dbf52135472c5d352367293b27de67088d8bc1515)
(br 138
(k 5 10 0x9d98adf2946694357a9c58e06fd48d1b0d556a3e999297ea4670a36f117ee5)
(br 120
(k 6 17 0xa6a22b547c8554c87cd58516a4d61ecd4b45b58679b554548c9388fc8d9a79c0c49e0687966579befd19a7e8a36aa3e708f798a5aff0b92bd6acf)
(br 112
(k 6 11 0x16f1743cb195e37d825961e968c19895367bfd1d1177298e9a88bcd61e7f917968989824ba9b0f8ebcd1b)
(br 111
(k 5 9 0xaec148298ac927a9118a82c752f2b4988cf4c5fe878af276ff4762e246462c7233249781bf521)
(br 121
(k 7 17 0xb52da9ea9b051eee52b4d510f3dd29445caa6911969aa2530f445fb3129e5254fb5848a8260d74c77e85acce2233e0a53933918a78f95d97839c3d4f4bd8747e2f1d1263dd1e4f8a52254e3dd31305162d59e3f65a40e421aa8b2d61eff1228f8872459e5a9fe47cff14ac72cccf25d4f2708b19eb587a4697a3e5064f3b)
(k 7 14 0xb1cc53b5cd5b2cc50d5e2b7338ec5d2349d5346c8f9172b6625c94b36a7a949297e8bf30e4e4c61f0313357a3a17f27819670528a8e92d23f1d3355e25c43a9c8b47971679274f464d346d15ecd19ea6c760a54d3597844ad456b3d39334a685d648a18e91d6091d67c15fe10545b06b9ac62954e60bfc416b667a8633e62a4ccd1b7e94f14f889fb4b1cb5b306b5cce1e44472c1606f7))))))))
(br 121
(k 6 17 0x41451511438d6938ed398b69d84f4796621bdc9f0379cc33a7c8f33ed6259ee2aa5755ad58adc2adc3713cf727eb6282b79dc3cadbfcc1890ccc4dc8d6e1dae153a1e479297fc0d17)
(br 127
(k 6 13 0x52caa957518cf535045a95f43216c329c454c1545314f5f3032d6a1a629eb0e81c9c9a8b53262294a5a3060a28e3a47bdc578cd81b8517)
(br 139
(k 4 8 0x26261c0d0b3353b47511)
(br 123
(k 6 12 0x14518e53ab5411be53c744d50e57a7a6f8af8ead46195ec9172f110e57a4e4f5457289b5ec9eb15278ec1426c273c54598a4e5c8f966c0c2be670f)
(k 7 17 0x41448cf95794348d8e1f2c34c4bf8d941186ed93c2d3d1550ad94bb4c54e6622a33570a4e49c4d5f33190a8a237315162a0674d97ea295593a7cbbb7e0a649050b7245f28acc453c9ca6d14a2a8dca16b31515e30313d888e14746acc4bbcf5f20e6e17289e9cc57a7c9b6185f96d0630d6693899d353d2e4cd49cf181a770f))))))
(br 98
(br 140
(br 133
(k 7 21 0xe14388f6494a2e499b04ad4f88727d6628d7a475a627ca3618e1978e18dbdc445eee71452671d62deec71cab745d1f2fcd504fad4c37ba5237851cb5c26a9ceff0c31bdee1cf396089cbad6e3ae3628d923adab05)
(br 138
(k 6 15 0x324ad47d0f1866f9565f86aab54e085539723ca1edf70982ff4e437dfe3ae5e9cb9d1b27694b94468b73fca749dd663a3e6089f4e5cf051fe819738d91b4a55a49cff64a725361efd)
(br 114
(k 7 19 0xc15b84db053e698be63a5e59bcc61c6c5384fc9c28e7f1d2672d7b96e26d1e3dc2d5ef458fa6a978bd8d97e2d54f5461e475ce474bd61a2f110c34c622759118ba76509313acb99a8e10ada1cd529ae8bd3cd299ec0c516220ea7d29e4e262609670f39c79c8c59c9d2f29e3a5062efd)
(br 126
(br 95
(k 4 8 0xbd40c4dc3cab21d173fd1b)
(br 111
(k 6 13 0x16343c8b262f7544205ef3f23d3b21e79a0a73a769b1671740c6484fd369f549315e88ea5d4e24eb6ff12e4f9265389f4752343d524755a4a942cd)
(k 7 13 0x5fd4125e246a573cc4c94cc738de63a672718e53c74476baa4a069da4e59c3c53ce74ee3a9192f170a33ea2e17d4e4bbfc91911819fe40e4e41636cd1e64791127ea2d055120acd3e94b3cca313eb319b2f1418ec8d1b5392327e91c7527998a09431d1b516534aed0491a9a97c7662f7)))
(br 130
(br 144
(k 3 5 0xdf2f49cadc9cb04d5)
(br 106
(k 4 10 0x9f3ccc90894e4bd48caa1e9831d2346d)
(br 115
(k 5 9 0xdf1be444aeb0523631d68196e8d8a560ce44e686b2a7a94a9e9da931d)
(k 7 15 0x2cdbf1748c6fc9ca691d2dea8adc93b7e72a714d8eafca4c6c5fb244e49f93b162cc59947276f89ca8e9e56d1e27ea37586f37cb56089f23c9cb054b14d91b7e3af708f7b8c306d9fa7d1d6f91d3dd82ff15d244b5a35292466927e4e122b3c08b99d93616e8d154b93dc8723c6f9a57d7585469aeb27caeb05fe22c4898245a768d122695285d26691ce447cb3aeb063af3))))
(br 106
(k 1 1 0x12d)
(br 129
(k 6 19 0x3844f84459a9f2ff532454f29e8d2f453b24a530dee87898d95e63cd4d75cd429ea2c44a546c70ce5ee8b96e48c3069a918d2e1798df3cdd687cf42f8da44a722b67ae727abf)
(br 127
(k 6 14 0x146b52aca9a9c5eb0c3eb0461b7c26dbe37e2e53bcc14b4fa82a9bdcb4c3c94cfc87c866a9387b8a33056a35875a8dbf6525f2945c8bc7e5a4b4f74fd5325b11534b1cbe7ae114ee7)
(k 7 20 0x11b4cc449825765a37e6af330c4e52a31c9fa822d6f3a68df4ce96a784fce6a6f78e847982545459f93f91bdd7714d7bc7d3b9e89b25c599bf273065a50e6a4b535978a330c6fbcd3f8d8672668f2cd2f46c27cb33063a4c65a11b4d9abcc41b0e1e4748f5bc44a091a9794f172fc4f59a96982939928e97161b9c2dde6eb)))))))))
(br 111
(k 6 16 0xf70a779ad48f0c37bb246191d16b9ec9d3b79a430546c8ea230f2ef1740cad2fd1523a107274760a8a95a8bb9ceb)
(br 139
(k 4 10 0x3cceb34cbf3850331d0b414e7)
(br 129
(k 6 14 0x15929d391832145472afc26ca69e63fe864c6b3350f353cf4d57c8f94f60aa28eb8ad747ca72829c262e36c3070be62a93ab22b29b82a8a3fe4333)
(br 133
(k 4 11 0x43e6a72941759c22fdfef939d1d4b4939c305)
(br 138
(k 6 10 0x127088ccda653bfd1b3847f8d36a89b2fe5e504bf8d91d9cbac70a3a2dd867588f99c3c709aa889fea1a5a51a3705)
(br 117
(k 3 5 0xbf29c8d9ee799a70f)
(br 127
(k 6 15 0x41a7c79a0a575060c6f953888a0b332b68ebcd3b5589b61bdca9afc262b5888476664764eaac452f355f2948b590a5a528f71eec15dd2152ca782a8c3dd2718298ccd872fe22d3)
(br 130
(k 6 11 0x4755746cd511e1ab59649111aac993a766691b87941282c129e3af70b3938891dd330e69b2953e13f331673b47899c742c341b5a8699c9d3b5b851c9d1b53bcc46eaae7)
(br 121
(k 6 15 0x14d0b65555b9996627d6ab9c74d54f4990f77ca765a937354b48eca4d30834f93d28a9ebdd321a69b19a8ea4eab325439986689b9ebdd6a4e47ba3b3349cd346d4e43d1b23aab266b529d6f11)
(k 7 15 0x13d28a8e91d9985c66759504a5a671d247452d73b9e872b845ab34b9b08e55164e5351d28b3398bdd551117c8aebe6a6a593b699115ad8734d869c84dbe6662671d708f91836b222c334d8722333575ca282f94cd3d8dc3d2d)))))))))))
(br 127
(k 6 14 0x12d050d351e17ac358ed658e86d52ca5396a1f51d6acbc4b89587ac64a62afd23a1f5434ba5b1133cb197a8ab8460c14456824564ea7986e7053d8e2a699828e91d82986eb)
(br 126
(k 6 14 0xa0c0c72a530f4bd4d3542de06a1a368794e4b9be78c9ced11b938ed87a5eaf2821226797ae53c4df3561ea1a0b1d2866f92e699e24fc1ce8b3352d695254d4a4ed3554f8ea0717)
(br 129
(k 6 17 0xb74c4a116ead2e68ae517b055753d454828a79ad720ed871b0e5456624c6766490593d0c56b7d4d047d0cb739d2356902948c9828b72b5caeb1aaf1)
(k 7 21 0x16b4d4cd1125459cd424d86d5277151538a99f2f1671b1335696e0b57897aa4c75aa1aaf12c34b5455d4ce9e354bd33e8a8aa5e8d85ac44bfcbd1b455c260c2c9fc8c78a668db9ca99861157692b4d2451d234e133d294d487cbc8146e16a2982eb324e52866f93f8d86fc9cc9182e523c60c2cb958c5053d72aa264a86a6c6dd63962245ddb05)))))))))))))))

end OMA.W315FirstRed

open OMA.W315FirstRed in
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R2.H1 := by
  intro r h108 h109 b131 b119 b125 nr nb _ hRed
  exact closed_to 109 (by decide) [155] [131, 119, 125] (by decide)
      (r_init := 0x2000000000000000800000000003000000000000000000000000000) (b_init := 0x820800000000000000000000000000000)
      (by dsimp only [Bit]; decide +kernel) (by dsimp only [Bit]; decide +kernel) cert0
      r h108 h109 (by intro j lo hi; omega) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl <;> assumption) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> assumption) nr nb

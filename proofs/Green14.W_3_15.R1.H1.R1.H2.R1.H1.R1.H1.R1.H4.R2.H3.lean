import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R2

/-!
# Blocking the red endpoint with 131, 119 and 125 blue

Positions are numbered from zero. A red endpoint at 217 would give red cells
at 108, 109 and 217 and blue cells at 131, 119 and 125. Cells 155, 147 and 135 are blue and at least one of 123 and 139 is red.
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
private theorem cert3 : ClosedState 218 (0x2000000000000000000000008003000000000000000000000000000, 0x808008820800000000000000000000000000000) :=
(br 149
(br 113
(br 141
(k 5 10 0x1e36b4643369e97a3e3c5634656b45d1f37e1d5714a66a2e8f972e7)
(br 145
(k 6 15 0x10146457e3ca18af9ca3b7f027e0aafc9945293092cce731cb739a620e6af9dd5c2de8a15ed584a769cc7cbb97c17d1f50ca1c26eeabace405579dcfc4063b2f27717)
(br 21
(k 7 18 0x3fcc0a827c90a4960a969e31d0a79895e5996f0d0aecfc66ccdfa60a4b1914a59c5cbb8be4b50920aa698264c7465c850d39c84acc2fa9c65bc69e404144b6cb3042dcd69da1263e5b0d2832119b1957879ad4ad286af3152d7f86299a3355e1ae77674f8e52762f9fe53c747ec667e9719b1f)
(br 120
(k 6 15 0x12f1357998797c7486a6b2525f434a52124b192a479854ab69e5c8a529e5f1747c658af86a3e5288f8ba3b053844d61aa19c2f9)
(br 150
(k 7 19 0x4145ba034d0b7a7c342bd961bd8a4f9a2d39fefd18a80bcc4bd0ca196b5352f212132529f3918ea946429432f26972cce72ac25d9643a7a6717282a69667c9179c8f979a663e6d6536a6a1c7c14b4f399177394f558ab99d5c4b9677fa76474b69ca333f)
(br 140
(k 7 13 0x5b27c6f1125e8e7608de2ac97798bd5babc609ce3717a628c52f5fa1574134582213632e55350d96ff2c67395629dff1729a9c933a99ce39e871f2a29c8ff29b6350c70daf0e24afd73cbca4abab592eb3ab6a8825aae9a2a458e3afd4e525212c1a086f17e5229cc17fa5f3f)
(br 160
(k 7 15 0xcd57479cfc6898a7aa8670c85391aa27f4d29ad55160a66a6a70c752f23e7f88f9caa28ea527998297c5cb693d485317989747ec21fe97a1c244e69e7f966979ce25cf3334e78e8ab84c049ca7e47a02a894f8ba5f2514939c4fe0ac54c4f54963afd)
(k 7 19 0xaec0498a52599457c8af3fe6a9296e4be3b0d2869ac5ca90f390945086d36665368a9d9219cd3c8ea7c86d5c4251e9cc5ca69f31f5b89ec24a4c85396288fc5c52b9cff15e8b9fe79a5e863fd69213253cd1f9a8c523c4e58a8badcc9708a11c3254e5677e8ab0f35b9fa929c31d50ca94e45ba87210855bc7e7f05))))))))
(br 101
(br 151
(k 7 15 0x10923a50c934a61a313298499e50e2e2bde74b25272c2c7a88dc0543394a1a2f0d2872947cf3a5a16c9286a99438698e908755a90d6490d4b8a5acc59d0e2e425353b497395e652d9e2c67fd2d8953d7f9490d406371929a8fa86908a1d363223d318d9f24752e6787329b434ee1a131a6a536350ccf14e16f1)
(br 75
(k 7 18 0x10d19e8354c578af8690d848fe0df1d425be731e2b319f0b24c0a3973f602b5935212579266790652d4c80953a1a5b451fa4c4df293c632535f2505052a696c04a6c6642141a19faa6ca4ed2669085bd8e864a52676c66174f2c68688e9ce9f3b1e2f30e624c47d0d9356484d84ab3569e37893679be144b711eab14e4312d7968c2b4358742d7350d4f1023493252ca2b357a7717)
(br 191
(br 185
(k 5 9 0x58c29e3284d150b11f1b45c9b1560e77782906679be79a2f57)
(k 7 16 0xaf119a7adc39bfda745c79963c89fa474ad90199c7c57d9cfd2cf1731affa090547d17c38a0bd473244af1552120b1f145922bc7386917112ff4a482d847ac6c551730db48a7c04ff3e4829ff1f48439c35e258c49a034f28a8491e989fe31c7c99c5e32ab23216f213f51d2865b9be2ad9f19a7882c36ce2a6738f9051cd878b8f543467a3f0545eae83))
(br 185
(k 7 20 0x504668eb4d5856b2c6a5d0ca0a3b093e452e8a9699b0d16a68919a989329c498ce871b2130b0b63cca696d46d89bb8ee5df1eff15ecf37e96b587fd2eb69dc5c5dec60c9a6d4529424c13e5312a6fd143a5c3494a12326a296a631716af12830b7f8af2c6a2ddf1e4256625a7350d17136832cd8f6f94b2bcb726d7719d0b50c4963a85d8ca2ead3b67d9c54c8e79855d8d9e15f5358dbf57)
(br 140
(br 177
(k 5 13 0x52b441cd1f092d4234c6a70ab20eb6cea522969a2bd8256e669890559979157312cd2652e874f)
(br 143
(k 5 10 0x56cab61c2b30f6b46c8ea9e98cccc1d2ca68a7d85567f94d41a975330e2e6eeb5aa743)
(k 7 18 0xa6d75090ea508a1a0bcda35ac2f365a5b46b5d0c49d4c53a9a20e626790914e4795ba0a9aff14ba0d8452e024765b453c5e620345203354c666306525e57120a80aac5be1ea623c3451f050a30930eaf598838594b5755329a82e1e86193509cc932cccd96d43b5d3c53ccfa58cf14d52a62f329eb34356168eee52d8f2bc4795eb3ad94b99b3e135bbd2d9fa199fb59be37c79bff0f17)))
(br 120
(k 7 20 0xa78b3c05129a9423d59e3d6624c63e2b5671d4a4d13e44cd523e4b38fc154310554a6a7cc94598f550d3560e0a12753127437fc6c47e0a8e9da7aa62a18b72118fab9054d5434ed9ea587cd4457cd5436f8cd4763f0d086398afc3b36598562da670b)
(br 165
(br 143
(k 5 13 0xb728282a3ac7a5383193a6c5c6366c72a0c3e69f433fc5796f53)
(k 7 17 0x4948dd44948a2c0482ca63a324b5415431eab34a62e16d1763c532ad2968c6f1cc598e7638dd3c4063a29f018ba625453554e12cf109a7a2e5ab7c4163a2ae126896a7ca527e9177a992151a6d9d4f3f4a1b197711f4f315318d823a4c3d6ce20c93bbc5e865dea6ff25253d778eb367fa869b0b5c7b068ba0a39aee2d4609276311e5794f5314d2ab1b4345dff0d))
(br 150
(k 7 18 0x4340fd1e2a56e4d98e73167cf94f4e4d3b7d0b2a6ff45f0e5b24c2b2a71b07359c49e1ea6414ff45de62bdbe6f14f66ccc3345255e3f8ef537c8579cd4a1dd9e29506478c633d33499257993546c5b9cd6623d314358a26caf7e99359dfeab)
(br 180
(k 6 14 0x1fef54cc7aa8a99ab245e1253e72948f3929827c9178daac434de55884a2e8346c8e9bc46e4a8baae9e2030d2871b425fe66cab2a59f0520a7a9353d61a315bec9)
(br 100
(k 5 8 0x152af242ff1ff394247f95ef5212294d5809ca2bdea90a1741)
(br 90
(k 5 11 0x23e5b91d37c1429e3f0920b0b2770d20a7aa1aa1bfc1ed5dc395d55abc2af36cf216df)
(k 7 15 0x6a99b1f63d251bf0946cfd0c157a9e8da7717177b1bfc236b750e9e0fe3e47e2e3cdfe1fd0124d3545c99a9e2dce623d369aa771f0b77c94aa99829a88f8babcb19e6ff0a949a6acf3f556314af18ac13e4fd0735b91f579262dcaf3d87f0a2af608a2abd0924df3872dacf378c711a53d6e3b99b4798e7f9cccf12924aaba7aee8694f67d8c7f96d0705))))))))))))
(br 104
(br 141
(k 7 16 0xe71ce7fa62758de79aae9f11caf20aa19e6788a99ce3e416ae97852d26f12853321a7cb9d5e29f0518c92a84e74bd6e296b93ad9e8f14b39c4b47cdf61d570c6af53e8617c5aa953116af93f457af5263fce74c5179994f4c5e621ae775a9c4bd358682fd3ca5c7ccf0b6af2ee9f828a5c15fa23279809d6b3)
(br 126
(k 6 14 0x105514599412be0a69a5f1717f8495e538be2be2e97c8c45d9a45d5e98c650b25a52d61849a685a742be0a9782f59caf91d4c45e129d8f9579658c99b0d15e2c4bd14eaf8ca16ff)
(br 127
(k 6 18 0x8d294cd9a90258c6466c5d2942d3d4c4f90f38cc25210f94f8bd304831cc3aa7c67ac6324c8a5d0c7cb7d1f2872f73c34f508f4f91927d1fa1941535452f51f4cd214fde705)
(br 133
(k 6 13 0x119414f137c1cd3e0f986a7d361ce9e20d2639d5e9988359b344652d868b77690d9acc42e4a6ca482c356e534b9929e2f51356095d929536693a50e5a2f5bf09)
(br 130
(k 7 16 0xa1d8517287234652124642a768b846d04b52972da69f34529a9d9eb0d0afa4ac69dca49d9728c93f91a42a09f23d8cd0f70948cf92d4af948b93361b25143a28f9869639490d9290d46a6423446d0d4d3b4f9a28912be5227c50d1a9b0b74d9cf1f23eaf2cc8f3b5255c846a7caf3e61ac108147d21a285bb3652564a1a329f18b8ca428d0e647d05295cbcc2cd3247ccd79bc42e53e27e7650d5f53)
(br 132
(k 6 12 0xb3252f32dd1f2e55325e4ed2909b97d2e4a3162e90a3ed337c5a99a495ea1829d263299ac8c586468ba6b2d2ca3cd0d4966b19)
(k 7 16 0x5cc94cd315232dcd32823d65a5059b1f4845154a5166a53d7b1925250c5aca5773ac46c5cc52d2758df98cd5ce2d437e6b4531421652cd22e60bae3217ab913eeb698d37a92f0bd4ccd4ed78834e5f7329cc12de762f4758f56fcd65b0d1252526fa4a4c65eaca6ae74ed3315e66bc437e6b2d262d386a46f9)))))))
(br 98
(br 146
(br 134
(k 5 10 0x25ed341459a3a4158236ae44dcecb4c248eb352d20aeb)
(k 7 19 0x34ca6a5e534bda09099ac64c092318e979699da6b8b119aed16022ad23708aba0c749ab947395669a47172d433519a0880d1463c5c9d4ec8093eab8ebf45c85cd844db1e7e27efe3b8c7478bfa7c5b88f26d8e7e98db09d73f8c9578b8c12325ca1361a7c149197236a722ad4a9092384b548ebe42968f4b466c669e75aaeb99be5a9ce4fc6c70a128e94f37e8a45d8f0b))
(br 145
(k 7 17 0xaea9c52ace3f4f538545584c7978ab3d496d84c75167f093e45868226d4e50e76585d650d2d28b2f2bac184c7c7ea5e8f9639fb16a289f4bd1f84c64293098f90947c356baa79fb1ebc9fb05182334f58495ab513eaba7f0b10675c5c8c8e69da16df)
(br 140
(br 159
(k 5 10 0x14f384cc9fa999be42e8b41136a794d63a6629b456fc749cbac308b9d35be85aee27e86ff3172f)
(br 117
(k 4 7 0x29cb714e56c7c6f46c84cbc52a36ff)
(br 151
(k 5 14 0x163202849fa64aa6598ff5ad2c29dfea99bc1cea69723ae71fad30bda1c349a93586b16a886f17)
(br 139
(k 5 8 0x20cad92e0b6833ce9e8f1433ce9f1f0bd59b7c3f54eff)
(k 7 17 0x1f50920ca723a7ea0a414f334c9723ae7538a9bf61254e669a933448a0ce45b97afd26260992f337d3c9c9e615509bfa8634e029f26a29b4f2f60a514f38e94d4761a84a631f14b418a7a0c20e9b4354dfa1529f106c72d41ee96a779879c24b518c7d608a73ce36ff04094dc297b454c459c363a2c745a089b9aa360f6831cc98a9cbd25dfe167018fb7c2868fa79fec794d2ddbf0b)))))
(br 141
(k 6 11 0x5cd4b23e16d926f96ab31fe16ee67985b294b3a5a9c5387b8fac659a5e5aaae9f20ac7079a3e9e4f94f8f88fccc3bd2d737f87739aac7c87386a3a7ea2ee7)
(br 133
(k 4 5 0xb73f5394bc4e5ce53e0a4c65b0d)
(br 180
(k 7 12 0x4b4df16f051823058e574976a87327e973352d52e8a06fa6d3ea627ca7304e77f8b8a76e73844bb24f36fc0473cbca9a027ca62849052dc69b54e78e8d59a8d54b505304ab7f85ecd431c754d6f8ff7e8e734e5f0d)
(br 134
(k 6 12 0x58cd337c318e6599f22af4f47d1722f2f698ff334aca6ca1a5440a9ceb182b95a8a714e91156599cd934b1aa2bb21999f2a599a9e8c13accd9ca6b050d3a7917599fe22ed5989d72d)
(br 126
(k 5 12 0x14f37e96535774fe8254d4f31cab4fe5a97c0497a9e505ce69a5b17213611418ebfd05)
(br 122
(k 5 10 0x64c746fa032d2d420dab171aaa0aa7092032134c4fd212aca92e49fbadaa59c1496a0b39)
(br 139
(k 6 14 0x1aa7988ea9592609ca2cc52cd4e5738b369c04b54f43551f649be609a65ac24a58b38fa662e5aa7fc14bbcb4eb)
(k 7 19 0xa08d315164a5e79d2c528d36a9e639dbf418e92f9c8f3142a88f38ed066a668f34d479bfc53e9a534b36fc765b011358fbe4b54f4b09e63fdaa3fd825067a9d901266ff2034154ca592e75b54b6a02c13e63a3066a9cc1434e3ea191d6f99a3056a4765a4b8a9b5533297432cc9ee04cd82c248e91f354974fc75ce4a9829c24143fdbf013865a97a829ec848f9f2e5)))))))))))
(br 122
(br 111
(k 6 14 0x16319425534b4b51438cbfd1b2530d233011358e8b98ca429699aa9a7622e8354dfe4748ea6b194b61a2ce12cf2ae8b8af67a429da3e5a9e28ec8c4256e25cb9968fd919e2d5)
(br 141
(k 6 14 0x2ac808d64a86f4fb24a688ccc59218d5e82893529d6a723282858c5c9929ea727d92296c997acc6695ab50b32d95a75ae4578b153972d5166b70ab2994f3fd26c7)
(br 90
(k 5 14 0x86a7cc91929188308364dfd6d19f492e49b3b68669ab5050cf94c9434d42558d35354e20d36b7)
(br 126
(k 7 20 0xb11668c8a0acca72d3094ee522be164fb2459992538af94c8c4a63213ec991a97531094a5929893f0d28aa7cb49d22e246af52d92d51298c853c8daab710d4b953434d523286a9d6e4a84cd4c33ca50d59936d32128693996898a83295de3220e2e57b1c4d8abdfd3e3789b23d5eab083508ab538a16a93614f1942d9aff)
(br 127
(k 5 12 0x3250b47c86a3252e2f432a28ea1a58857c5e869aa1629d365cb548caac4c94f2f)
(br 86
(k 7 15 0x13326dab1d4d48ecbcaec8ca5a47254843c6469992d92a9f0b14d858c7515293c4cd92a3e0cf92c2e661e34d53c64ed098ca4a6d16323c6e6516d220eae559d6998c7324d52ae963565a91c5c9c88f866d46fe5cd0ca74e51d8ca5e909292734f2bc699932fa5869b24b97889ca3e5b0d)
(br 100
(k 5 9 0x2cd29434f11011c4eb57952698a55590d234d32a54ed5)
(br 76
(k 5 10 0x217252a6b709f579055bb3485b54495054256e2ce5e4a936789aad3)
(br 106
(k 7 18 0x9f09f9d685509235293a213234dadc91a1286a2e48e0a34d055092a18d3a9aa9c5ca464162e98aa450d6e85a6aa8a624a942cd0cbade3e3b8b734d1e5453eab20a5489b27d56c70a5c15d6668b92dd0b29e4663935558a752abc184426469b5b95653a5c86a46a094e55952b123e8ba42989125289b85962f1)
(k 7 16 0x4b4294cf8e99a31dda968a5858cf8ba12b90ba63a9c78875698e68c8f25488366acc8cac482abc3b5724159a5895eab0d35c842d722e612869dad333450d4d43478fa34cab27c63a8669aae39a3e4b86f9ca850624a80a1a84b4ca1a9a97212ab25f170d3a782ba84becf598b94a48faac92b3d0d2c6c74d882842c168aa9a522e61a4ee5e84b4c29496ab26d4eb7))))))))))
(br 92
(br 134
(br 150
(k 5 8 0x92c5c5ec2d1f0cf5bc14ff37c9da624c62e6fa16d5)
(br 120
(k 4 8 0x474852c51b25476ad45b63a76c9469a3705)
(br 130
(k 6 13 0x4eb4c42e9e75a765793f3919f431a64e56e85a3252e86235434748ec662e50d295a8b776b049cb342dcd333e0294a164a58290c948f94ba194f8cc6cb6a4250d212dd82668af859251233942d12d5)
(k 7 19 0x4bcaca534311aa1a37510b104da46d276a2e469435aa16d515ac798b0e5e92945dd624b6959b9ccf25e355250736aa8b39252b5b494d17194d3d5316698cbe96d315a4286fbb52a4e458c74cda292f37d6a7291d4bd822f63719))))
(br 106
(k 6 9 0xa523ee7304af13e55c8d050a782d0c448c17395e669392260a47d3f4bd2150e46b716e29e3e23ea79f88ed2d094e51ed3)
(br 111
(k 4 7 0x832b492b048150424b198ea62a1b34a1)
(br 132
(k 4 8 0x853352d2749519b2530545)
(br 96
(k 5 9 0x27a08a8d8ba4292c147d045ae8d32355a4654b1d29ae5)
(br 86
(k 5 13 0x3aa8a91a622354b1d254595a62f5ce23d563c93a90a5a8d8a578c944db94cd)
(k 7 15 0x14146c2f6320b68f11ec78d9453ac69d6490cec4fc8de6584c724ae711275a34cf27d6f0507d29d7a8b951929254ea8a33c63bcc8d52879a965e29453a4a8be2d2119f535156e1e2a58dc74599192848d23267aac8347a462a55124a9b7988ec6491a353345c26d66ab5bb348299a918a79f6369c91b92cb48c8a50e782af56e2ae36e5)))))))
(br 86
(br 133
(k 3 4 0x12e734bcd3)
(br 128
(br 145
(k 5 7 0xeb29a47e6a7ea7aa718b3c63a759c32515e7099f17)
(br 105
(k 5 13 0xde30531998bd31e4a538a75b8bd59c74c92644fe4a538e64cbac7ea4ae128a9a9c317)
(k 7 17 0x13513f7e9be54e5e599fe6ac7445e3a6fc6ca2c7c9ac346497a37c7eccc934bcb38e8c7929332ce3e1fab32acc72a62ee7484a9a6a3f4f314564b7e3a37e42324f92bb3b868a6b2470bcc3ec763692cb455866969b5917a4aeb1d0cdaed352139535a281b54b1d394a6b34bd6388ed3d2f33ea62668f758a722e49906325bf1d0e1a2b35fe4be371924a474af2cd362f51a2f55233632f1)))
(k 5 9 0x2dc566b62b72f8ea6d2d32445cdfada4abfb3412b455e93e608716499eaf31e5fe3eeb)))
(br 89
(br 133
(k 4 7 0x39e9e7364d433272f29ad3)
(br 134
(k 7 19 0x82b342d57a2f65a789364f942df0914151d27d9b1b0cd82a2e20acd8c962ab942b72648c8df2dd9a5cd3657b3c4d8818c9174760ac114e8b857c658246d32c92529aafefd16d608bd10acd27ce58c8cd11e7ec659267cbc2557a2be3a98b9ca2a5e8283ea54ed10ab74b496c94b58492553cfd4c4cf4d9e29cb4c57afe34e3eeb)
(k 7 16 0x23f053f50945ce723a45c6fc659a829192956e23d9e285a660d148f9824b59a528e14257a9d06f99f6334e8ac59090cdb1d167eb38bfb7ce61cd778fa62ab123bf91d4665e1b9be679773063e335d682d4c578716693e6793622e8f2664a4d5be69bc48e867b84eb829fa336329797a2831d5ad194b5052971f3ad9233ccd7887355c6c5e982e5)))
(br 105
(k 3 5 0xd509d42952b7156c9)
(k 7 19 0x354973f46ac8c6a92e4fe0a3c55650dce4d6324fe4a2adfa5361aa98e719a4db5466bc4632ace11ab53918a58d93f39dd6bd0ff7999a1fe36498fd13a4497b4d0fdb08977987b218eea51aa78c8cf9578bd548fd384d555b245794b5285ea95e21be0a4d94224d56225525ccab50e7e50533988d53f4ab3ce46c71fa6aa0c53ce14eca69e6af2a592df1565e866cccc658ceb18e4658c4b419e6b7))))))))))
(br 143
(br 101
(br 120
(k 6 13 0x1011fe66d7c8f0e63c9da549aa478c6ab16ec0a0c8ed2c86a0aa59054359a40dfe2b482cf5253fd2d8ebe4a597f4e501668f35c8559cd4b2be3ab31aa4756d23b514651b24b4b4e4c9818d52b60331)
(br 165
(br 161
(k 6 12 0x3fc56545829058cc044494a9e8ff6093d599f2304f9a7a124a6b2c910d6490d969daa0a4aacce457b0aa79f2e5)
(br 153
(k 6 13 0x80be4a4a7a0bd3b24b4f1374529e0226d4f4f45b9be3b052f64450560a63190132bc5710c6f29e0226e3a47aac5790e53886558a58ead4b08afd163292afaa69f33915e5391ec9)
(br 173
(k 5 11 0x1254e4849728ba1d1d066af14f45d594755796911989fe444ff9cb0ca786f61af72f)
(br 89
(k 6 10 0x106a1414ab20a07d9280939559fcdf29a324fe55a9c8ba1297a3c61a122848339873558ab5b8c92acfe8725e23b9b53e3232552af)
(br 169
(k 6 14 0x3249d0c539a322a4f68f2624663a9dadc534f630c466f98e27856c986629a76a711d2d8e5398f929abc424e6ab)
(br 193
(k 4 6 0x2d519272b74747f232c9)
(br 201
(k 5 8 0x64cf464ce48ecb4426be7fbe48ea945790ec11ff31)
(k 7 17 0x30c969ca9ec144489b2263a56ad4628fe8c85e579525895ac91362dcb544457b258663be440d36578649ed4e16d0ea51fe889038ca5a84a021ca88a9c2f64cc45c8c34d8863f98a6387f4655ec13363da028f14d0afa6b0e321cac35153b829cc2d426d6ac31cd0e8e8c33f8c34e51d187175b919639924151e9da0c1374d4c63a9c9198088764972ab))))))))
(br 150
(k 7 23 0x404e50a580d14912ad25202b92b454cbced4a4f33e451602cd16652d645360214b017c9662955a71c74558a58ecc479a5f191198e901a191d99c2480863d7c832ad4a46df229662ff1f3391e7170b364a723e636516b672a670d)
(br 140
(br 195
(k 5 12 0x11b1722c266abb354f68b434256b2872f47429ebe84a3ab58afd14a7c758333)
(k 7 15 0x16b25243d4c3cce75b26a40d013fc3320b5b3b54a4350528ab520ac9a6857a1a80d1451a8a7f9374f3146729ec76082ad1566334e59890584d7c40eee98a363055f424a7cc666515392022963ab5a1286ccc99a3cbde0c76a3a86a8c63ad8c929454c7466a6b01a988716c734e44346cdf59aac514415922de3b4d26b61406a679b0651531426b63b6726f8bbd3cc34268683))
(br 130
(br 142
(k 6 13 0x4ec3e501304226034199a92534a8be4c12ce7a9494154676ab1e65355132ef9304c799aba1be778716babaa6ade6c536a2aba5345)
(k 7 16 0x50c6095e5059a599f2f346cac972404f966afe2ba6fc0549a28cf332027fa0ca1a82608f67ca6a20d872528b3d287290c13e5e615e730f937bcd4338ebe51aa63e55b5f45cd4d5628d450e6f341cec286a796c3326a6f20ce3618ab9d8c17fa52c90839e9334a68a2e49e94a86ab65cd7c63a0cb79db941fc59b153b4ce7b09))
(k 7 13 0x13128a99a371119aff4241be76a9ab699c744c63a909332e4a2c75212b73988a36475fe3362e2673d8488b9fea524a66be49288eadc8d4d5aa89112b380aac314f931acdc25299ea9280901a29314066a61cab4263a3e511728f918b110856ac04ad8a79da6618e8a30d6681c348698a98c26bec9))))))
(br 104
(br 90
(k 7 17 0x2233d4eceb4c5093e4a2a365c8ff8c96e849f30d274f54b488aa459bc42349b137112551b6694e8b94669a0626c8d19a9f37ca1bc57227e3224669c4519758d318ceb3345b38dfef30850a35c9fe871949d24a95136b788a067890d535f29685cc351aad)
(br 121
(k 7 15 0x14e608ca7cc152f2c4ed2f47693d29a60d0426d6e48d4e8d11a37ab254a7e0ab90b77691162a5b3128291a322f65a7c942eb1a6378b64e89f6095a29d7a58bfc416460e70528a78a529b1fcb9a3d6e58942cd262519052d9d6b3)
(br 130
(k 7 15 0x182732e4d308d5c9e2a4d1446a5b09286f522260bfc5b95e28c7a99ab71465bb0caf4d5122657a17ae708d97e9a2dd0a9aa354a565250a57fcd45295f3b0b94ecff37d1b456088114d69a5ab93367e3354f14b3b7c94512d66a6a7939cd35989dc952d525194d64701)
(br 128
(k 7 20 0x1255692a9fa72ba98b1112569af4a598a73a5e8d2948697a29cc32ccafafcd4598eb4ed7aaea9a3e8bd46d04a0bd418b417395e849eaa6cb449451bd53b425532bcc12b53a88873c95732312d0ba52cd5ea8697a7fbc4295235ba1286a367f95a6f8f288b34888ff2f66a40a123165a91c64a0a4a4d61a9695ea699af9)
(br 132
(k 1 1 0x10d)
(br 79
(k 6 10 0xed9c8e77c9fe608c18c939a6c35230c12d8cd2e28d1db417389ea34a0b16462e2ed335413c8a72fe61b1442bb5a639e4b11)
(k 7 20 0xed1a64ec3486c94f92bc66972f1284435ce262e746875b4e962e53991846c34bd8c911669427890d7c94a172f18189b7f90d57ab43acbfb9c8cd049cc8d251d65cb4e22789317c9357f99c514bd88a06509f22b51962959059b9dd657ab4f129b4514556a32b986dc42dcf181a6a86bd43e6732d0c10bd4d672d3284768a79aa36a2b9c44bc61a4e65a18678a5b0d40df2284f1505ea91)))))))
(br 121
(br 113
(k 7 16 0x7915791aac51646f13246693b5445cd14a4c7529918ab156cd1124fae4a39f8c5528f616cab59993050c599a0a97c645b9571717218b05294e14652d1ee9a465822ae6241506ff1255058a6095e6a9c2f9)
(br 89
(k 6 17 0x5445cad56b46c9197d48d36569c28caacc924696a3b050aba0c5ceb23a58545828eb1845b57c75a6517244df29d562e542475e23accd6491d6089b5ea3701)
(br 92
(k 7 17 0xa75a9415595f59cadc751b8c9a71127b033542267e5d64688a32818fa3b93347a365394b0505b8cb945151d24a4751253a8a75af2ab286826094a4c4a09a650c94beadec5a5e9da7f1d918bd789712df3f24aa557499c8cc1828cd6f9455063301)
(br 98
(br 141
(k 5 10 0xb73195696dcc3fceb53d735bc53d5d56318f653)
(br 124
(k 5 12 0x4c4eb2629da4a669599e9ca4963a47623232d48eac305206c9)
(k 7 19 0xab08e84ddae82afbac5be833f29503305562a4bd11eab29cc140da623cab64852d6c96a3b6f12d55d86470112d709018ea7a4b5fe98c647fb94549be2468cd14b52ae3a4e453c8dc22ad925dc9898341465fe1373f66c442deab669828e8f629ca3152890a7a8a944cd3ec17fc146f92314e60c1444aae3a5265a4fd23819928b90e304a77f8ab529d6d5)))
(k 5 16 0x1352b4ab46503214a934ce13ad2d1d62334d23b233ad4e69a7ebd27c34e3ab72be78992cd266c1)))))
(br 113
(br 65
(k 7 17 0x4e48e8f5396af4129b052e6f11258299278cfc9cc64ff20a8495610eb72b49295b7b1094f9ceae2129b9fc8c27d0e5886e5c98e435825b9313d5ca3355a5363a20a84a8cc72dc84c469e5a84f592a37fd4c39a0a50956475ce569e29c8c186854a73412147cb9c5363b051cc98bc546324e720b3f47cec39a7264b06c3)
(br 85
(k 7 15 0x9f9f298b54a52bec12662f5e2435ce8ca5aa0ce4999f278c44282d58ea72ab95a7a9e22960a88ae47c89f4e4f939daa4355a3e6229513b40d413c63a3c67296c9488acc9fa22af8c922eadab9112b56f23)
(br 145
(k 6 11 0x1734d4444156e0fab988a4a97c74a1a22e512f4f8c35998ea4b2464ce45496e1dc7359c5c265171728d32622ad)
(br 191
(k 6 11 0x43a36b3a66c940c2d5928ea4b05182326bec3851d0e9b19166f111f3f2726195a66b2630dfe2b509166c3a98f98da3ae7)
(br 146
(k 4 5 0x21af12064ee82575e31d21ae5)
(br 74
(k 6 11 0x28c64878dcd1e39acc39abc30d923e5e33916aad1aa9ccfc4153e5784fb25f23258230e7e6f1669f9823fd5ae7)
(br 164
(k 6 11 0x25af94fd315346193ec90e786ab430ebe78ce45361a819728ca62e525e9cc7446e0a5690596a124be325a8e130cff4249dc75f24e51b5994139d8387)
(k 7 13 0x40c38a366f4447fb9cf126631471285462d53e27d8644566c90f5a0871829054365a4c632e504d448f94f5cea091b96a32334f5789033e5433929a9c8715353f9990d415119d94d446a71d13e3d5e27f8ff475ce72a5aad06f829e28195f88882d352f3c478c463a4b50329b05728e73c4d54b672262f13055ab9))))))))
(br 134
(br 150
(k 5 12 0xe5404b8992a9a03354950926aaccbc9cc5d290ff9c9ca3565280bac6694f3ad66469aaf9)
(br 120
(k 5 8 0x11d3248eae4ed37d1111d34e720b77739e8628b1139d4ba99114d636b329ef9)
(br 124
(k 6 11 0x15ac5296187394bd5362827672c34bd5359a3684b9c5a85ab0d09628b39ab249da6a29e3a9e93d59a5305)
(br 117
(k 7 16 0x41cec395727a98a9d89f0ac7b4ec315565c8c639906539663d93e8f69d2c5aca39c94b92a4215f5cc46864765214669ae453b154b9d859ce66ae72771b23a4454d29ac157d173fe72b0939a191d99a42314c19a9358da5319)
(br 115
(k 5 16 0x4ecb942429d874b2b292a0a9e9a6a9a529aa5e4f95a445924a612137398eacd1b)
(br 89
(k 7 13 0x1292a262c747293e272c35091753529485354191d55c6452e2e1fcc597919948713163a187392b31b55cab3351d9ab24605861eb4b6494d7299a94a426f945809359294b8ec14a7a1211f1d25297d3d0154e96d3)
(br 96
(k 7 17 0x2774b4d42ad8a544c55a8c550a52c288bb16324cd1982c74136b520b195cb948c91734d7232a5339039cccdf8289fa597a578a5ccd5f558ca2a30550a922e67297a6b010469e4b12f4ed45cb54a5a65785cc7632ad26ac9)
(br 68
(k 7 15 0x2d4106f54255623b195b8ff16f1d5a9cac52bc6296a5789aa1119ad939a8a1290a9c438909e5ea1e63a3259a3255e1a75b47ab456a3a30e0a26a1266c045463a23b331874d4bce58ca4280846c04809e4b5465a628b014748ec953d82ae453847b142beb999a86b9d6e3209b808c9629eb3324b354f60a16e47ccd7340da777)
(k 5 8 0x1454e4889aa48bfc9996a4e63297c742d696162518c91982bd50918a538c5699465b8c93160b01)))))))))
(br 124
(br 89
(k 5 13 0x30d1d19b1b11e2b5568ea9a8da5a6691d64c04a5a36968c966a9e8e9cb0523b094a4f1)
(br 98
(k 7 15 0x3543960250cc39299ae74f46693916f9ccf4afb952573c4429cc329f3588b248d8c99a9024ea929299aaead41fee799a76b78e761aa62b59251c743853b4c66a30ceb4ece19292f8e99a334e51572588c8c92a3624a9b3845f1c4cd30cd591a861dca76491f032662a49ab86026693d64863c963b050a5c9492c163a4f59309)
(k 5 10 0x4b64a6a9234154ec725482a46cd1aa4d60ac916e6a8d564a72415cec326a91a9ac1)))
(br 98
(br 156
(k 7 21 0x48d4a235d68899b3538488cc491a234d26a91b942e48d286c373933699c33d17d9197d48ca1514cda0c943ae87211a6536466fa5ef50a59a941a69232354f3067a4ee6250523928e7909ca759c31729a5348d9a97a29eb94d55b394506cf4588c64a58c34fda64cc75739569ac7473a5e384eb91a632d2031b1868d956448a730e3ac926a11b0191a427287ac744dcd63210719485923d68703)
(br 114
(k 6 13 0x96c6c9196648e5e5056e988e792a3660a9b011cf1d2da5697a5bc4ed2cbd4fe8a4d5318e8c8d2c989522cebec91cd01a6854cc501918c313ab52a64b110b9515539197a478f58c99303)
(br 86
(k 7 19 0x296919ce48d2f39d4322f3f37e6a3546fcd68a6694d48c54a9f2f3353137e5b0114d4bc97cb497c8e031d1ff210c74fe86a596e8ea4698a66534c745d5d978736fc647f94e9a9ce59c6c29d01989334bcaec8d6b8e8df46e322bf35a187fc6643030a78ccf426b313accd1b4a5384bd2a5214b603253029d97f13398bfcb8cee7a6aaa21f4e71cea7232b58e8ab39d9a14f33918d392a4311)
(br 100
(k 7 18 0x1eaa72028f13e1ed232428488d51922611ea4f53896a3b09415563d50a4f4f5548ab81b5447b8451acc7fc642756a3549d475522a51e448ff5e870a2523558872ad671111e5990a739016169681c6c14a9d70905848838ea76354a551880b5586df)
(br 142
(br 150
(k 4 6 0x1eb05464a6cbc54e9adf14982a62d5)
(br 89
(k 6 11 0x49484c656b38480aacb524a9ead698a5e9ac451729a92c1488a12a796aa5883619be37e0b53182eb)
(br 111
(k 5 10 0x52c99ade9d883528a7a998305186e70e788a0a84c8cc59064468b19)
(br 122
(k 5 11 0x27f030a92260a52a6a29556989d640646d52332f)
(k 7 16 0x355112e725182112814d622b51824cd3f8894e758b6c064a8ba06978eb8494ad3206173a6a5f014d912a292f49492d257184903c28c6a6d09516221259fc452f2967b231732764a4ce5ec29234cc4588b9c809121122a489a6b55099e88f9d8a6b56465754a13db8965592a2811158227a60b54e1404c72e55956ca6a9e84ccd3b27f4192c145c4b69a8aecfcc6cf4ff4c4b8c4545a68c15365f19)))))
(br 128
(br 150
(k 5 11 0x92a646191b4954a37e7e668df3356705212a689b92953232a6ff24273cbc2cdbf35)
(k 7 17 0x4d459c946f8b72a4bd3d86fa7492a0ca10d2ab2a28d2f54a0e735494df609353d567052429a8a5d3662599d6849414164a4c53f2ce22d315d6a8989ead550cc19aa125844daacaea864a5660a1572588c8c9d8ff4c4c33acbd9a852a6c532c2eb172c30fb3192b9ca6aba305256994144450cd4306228d73d1428b35a69414d6ba5ec647a892cfcb35260a4163297892c1646cd))
(k 6 12 0x1862253f6aa6a5a8ff18583054c44b5aa416463b966989830920b192761373d2db054d4e1584bec666627f0529b19618e7b5a1311)))))))
(br 92
(br 96
(k 5 7 0x24a2369ad515d6ac75190de618c229b338e869a764b0520ae5)
(br 152
(k 5 9 0x14aad23acd1ce5186d22445485a6668cd474a0d3646d51cee5)
(br 136
(k 5 12 0x1250af27cfa5354e3558697a728917d928c36a93382a732320ab31aadf186eb)
(br 129
(k 6 10 0x405193c50534c5064a0b6c33c420d6ed37acfc4fd4192a5e9ca32709ca57cb713654b545bb4c80b35eb23)
(br 127
(k 5 8 0x8f354d314646e0a404a5698ad5a9574d23a6aa0a8cd6ceb)
(br 132
(k 5 11 0x354618df8e9a65e8aec8c8bb4d2f282e725f45485aa5351d929d701)
(br 128
(br 117
(k 4 8 0x25e56a36bd234f51cea517ac3)
(br 89
(k 4 10 0xd30fa53a2e43936b728d1b37c73a0ac3)
(k 7 20 0x92a94e154cadcbd2d0d5999bf1d1335b9aaa9c151b1ce475aa496be50a424ce0a78cec82b342de0ad30a58e93349521294e131e0a16f0569a3296a5f4d14151882a25a66f84dd05254b6668c8b9b5519a989db4e9652c834b553a1cfc139acc9575544e56a8655e9e2469c2b88f50f32539543a693b4ce0a1595ec949cd3682416321ab512a32524b3f29b3b1ab4b8e8e130c7d28d1d1de5a5365f23)))
(k 3 3 0x46c52a471d))))))))
(br 89
(k 7 17 0x29c915b4b720d0934d2f45cdf49464c74cd2b4e54e4a0866d064a84a5e24a77304c928b2f24ab0a5f113969637de25b878b3469af4c1324338e6afa96ab9184bd928f2dd2320a9d494e7304e51cebd19af1a1873334c92134320adf212c116e60a1d2fa98a152ce70b6a5936738b750a7437d4281325864b5410eebbc14f14963701)
(br 86
(br 128
(br 111
(k 4 7 0x6694657b249b14ab7232c1)
(br 96
(k 4 7 0x1171ce8ca6a91c744d632e514325)
(k 7 18 0x73cd4bec444fc752d23b3f03cb552d6990f4d27f1914652d034da944d4e54d8a78ea2f2328628cd52632f1ab232ac98c6dea4ec5f8e94ac926a7ab8478856e667b294f15cc52c8c3ba8d92af25e919238ea9a4c9ca888c77391a2963296911549c251491bd5a6b714647525558c963a366a8e734dfe48d5e475e2bd11a8d891abcab20ca364bac578f5476322bdc214ac74d8455256e28552cd)))
(k 6 9 0x1cda6b710e1e32f53b2429e3254d2f45c5bbb53598b1c94a6a4c592cd2b62bf3164881a9e3231e5a4cda6262c95a99aff))
(br 96
(k 0 0 0x0)
(br 80
(k 7 23 0x3351d1925bcc452e4a3351db9c8c63cfc66c64e53ac91898c5c9cc8c9dd06024ed3d48d214a60a96853c7431c044167e9f23aa5619fe1ccc31ab0126cff698d3848892948f4246d558a52dd0929c9b4a49123d5e1ab312dd033849f1ff6b1b46aa3d291aaada950941484a733f46d8e15f0166882a025dd5ed511e52cbc999871b6492332464bfd09588c97592d72bd48e9cab5)
(br 83
(br 128
(br 117
(k 3 6 0x2751b2accd23cd3)
(br 87
(k 5 10 0x1e46ab2482b1c95334bd287190634ca94f10a3b78c93346f22702334f218d4b23)
(k 7 16 0xc93346693a3fd3f63a4646aad430c691a862ac9d23b233954a48d491129d20aa5669524cadc57d4b23b2f494834d503a6a722de322c2d519a791aaa5919351aa52b252539662295cec31368c93564873ccca5d0d039f94661866cfd194d4e124b0914631cecc3186e79192541421b9cc930d4abd09da756e48d0561861b5592d3)))
(k 6 18 0x20ad5052cfed528e1254529829c29aa068c882d35038db252520623cc3928c39799230cc96a897b25ff1d37c46586246c33260666ce4a096a63b94eb))
(k 6 16 0x1e2a914aab20a55846b5602849064f9228cadcb12642de02cd0a582901548b741962c30d530d528c91e84853558de3bb4c37e3ab516ee5))))))))))))))
(br 145
(br 113
(br 151
(k 6 10 0x485334fd2527e999c25366290c6470be44c6931b5144e4a2b24e5476ba809192bd31344e71d55fa9a4311)
(br 152
(k 7 13 0x44484af6336a2909e3574651b20299a72929e229c9f39453ab733172d14962255d1b1bd1113cb18b87e99a515723554e92bcc2369a96a4a34ae23066b010a779b261219b111e709304c945e335f14e3d9018d8b3bf48091635573114849dc7519222a71fa29e02d1c6d3f6f)
(br 159
(k 7 20 0x494618b0cf5aaab96a3169acb945186b75de86798e17e945688f50fa62c764b055048ea029293e4d861bd4b9c75fa405831916e6a8c597e031709fa184f0f3bfa7c6f0faa74d864d0d2561c24a4a3292a0225ccc4e67aa695da19fa999a2798c98489f26c7eb063280d9c7a8c592aaf3b)
(br 139
(k 4 9 0x59a3655892ce5863d5aa40612379635f)
(br 183
(k 7 18 0x29ca093d829fa8891162d6c968af20311416b767202e115f6114f450c5c04fa6293db396acb94f3b0a738468bcc9acec53c44779eb2f5f55c3560af514139a7645c2453c6c578b73cc84a7ce6a9916c98b72d8f34f6be8dc642be1223345424f9404f52b5169d97f1aa889825bc04bfbccad2d880bd63743)
(br 171
(k 6 13 0x142af31f3b27284884cd5394b603491ea3342bd9a8b0fe8513d2984a8a415018da229dd0c2ceba2ff5d82a924d61325)
(br 175
(k 7 16 0xc98d922998fd0915b8a1a297b3928ae5324f34ee7a1bc29e76f392c14566724f6664f64a9a9e617b399d925a1a5a4e6370125a334e19e95d516864ed45384e592a37111019ca668898279a7aa88af27d4920b394d4c9a2c6418a2d68725799227a86a9fb354945bcb60250d9309)
(k 6 12 0x2670123284d0c8c922f327a5dd0957a778f282202af27b114651d9c95dad8e6bd88c9019ec75653d5055844655f532830911957d26677f))))))))
(br 161
(br 122
(k 7 12 0x4f9052fddc4f899809cac324a6f95a3f98732517518a35cabc678be628f68707743a126fd5c7e92982a2e3f592848af3c6025c84bc2dcb4b10561861d7d5e5aa162e6de5bc5f4f9bf1b1675bc679a2af186aecfc2b5729f4be16506029083fcfcaf0d2cf4ed453169f8289f356129b)
(br 128
(br 89
(k 5 11 0x12e9d4fd5329616d72679e2a98cf5195f8da5f590cf8dcc47e92d4d53a5ca4b09)
(k 7 17 0x2752f1172968db0ce1af91b4faa24167e97d6446e7a46e4a9abac2bdaa1fa339a97292c24848cea8853b790e2e70997cc40cdaa9e88d98c14d169fb79468bcec758bd84a763549d46a4229c9d3452e5088d8c9e23353f2fec338457cee0a9b1d6828a54d8215aa14d3a40a3263a9d3e8b9192f87f1730959c5cbac5f45e7e8320acf))
(k 6 12 0x9f1059c9cab925ec746c848ad3ccdf5ca5213ea78d9e22bb453f4f11455aa0a509e28b8b6f32173946e4ad1)))
(br 89
(br 179
(k 7 15 0x109414a593955ede9f91d384a316ee734d095c861dbccf57ea60cf92c74d37892555c0418684a7d1758ccfb3e0294cc50b0b98089f982b963d5f202f1212f34f9564259e28d5e3da531921684898b3c55a7d5f2bc5f4653f4f5fa405174264a27eb782861c041729f5baa6679db0555e72f5)
(k 7 14 0x4150913aad42d390d11e33113b25858afce5495d52545cc94760a908fd49612f51eaa29391ea424df39d146fa16b918aab3c6de37cc53c62e1a30997c644265eab9a627cafb788eb3c50a0a9f39caf4bd7223b6f495311875719f177884fdbc67d872fa988bdfd5701))
(k 6 15 0x57d8b414a13c5172bd39076cc482b157227d2fa99fa8b95e568fd6395678c647f0c0ce52537e0ab195e97a622de55d8cb52bd5f25ec98497f8b95af5))))
(br 133
(br 159
(k 7 14 0x515bb14cf24c9a9633965288a2e64878a3d2d27c2b68f9a935a68f594aa71941a422dc40e32c526c9f30c934b93573d0cd31174251e475395c84bd3c98a9efd23a5b653390a58fe522b62eabd0c9cae52f7a917739391e25cc65a2b3)
(br 101
(br 146
(k 5 12 0x11d41c14a0c6c6718ba7a3633b0f43394ad0b9a0c58d07432731ba7c652d11da7ccc505cb2f)
(br 65
(k 6 10 0x10529a9cc647acc47f82d92e5c505a78a3abbd6528b8c3909452baad21ac92dea7ce4e526b212c6b7ca42dcb63343)
(br 140
(k 7 16 0xb0a5d290df4b88bb7f0e4c48f12f29a799e5cc8e7fd0c272ed414c933ce51cb29a788e9ac6c86a5229f739c825e7290a134db18cf72cbc53ee64bac7532071d12f4b88ea724a52697a7ccc50ede8b8c311d032a65326c47a4ee77f)
(k 7 14 0x869573c4a6d8e5f730df3d6676721b5b10316ee64b433dea97ca47ac5c61c852f431e216d3394a9241636ad9667ea1297a2f4f12e25a5ad0d5355c6f4bd494ce5282a3b411921eb738da6659d0d8e8ad9094396a2e45e8331))))
(br 89
(br 141
(k 5 12 0x42a3278d3c5789cc14cda86f14bd413143fad43fb269e6793f4b)
(k 7 18 0xaf0a32dca5a3ce7869fa52a52688a5ce4fd9aa424e6829881d5726199b0d16476b448cab64a14b9abf48ec95eb4f25a4f93129717394a7972989d7291d698c8475cb61a4348ca9e98ce490dfda24d453e724b5fa5cc9756ca49f29e67c5dea3d443696a2ce5931a2e73ac8294f73dfe4b431439492945cad9ca9ccb4a5ad61a4e66218a9711e3cc3456ca632395724655b698a5ad64a3d5a2436ff2f))
(br 161
(br 100
(k 4 7 0x28c2b546a598e57bd4e7)
(br 75
(k 4 6 0x16f53d2f0bd51a3cb3a5e20ca347bd49f)
(br 122
(k 6 10 0x232ad1fe97d2c9f25267a4a8318e0cc53789398295e22d3e31d265184fb3c82a5a8cadc96b15068f)
(k 7 16 0x52cb52668f2b6f139ccf2325a9e2831d72d07fcd4eb8c9399084e4a71945ca320c52cb51e4665ec51366291119a94ae509294e13b6324656a7e8b8b165a78a833129e4da5e4c49b2732d1730586c942e5da4258a668b918a9aa0cad9d6e7232a115af1868834d57f424bd504f15a93923e5a7e8b1c660a20c739d6ad13586a53394b64ad1))))
(k 5 11 0x144ff62adf19047ae61b053c44ce322b5e24a52282b454120ce7)))))
(br 65
(br 139
(br 113
(k 7 18 0x5be5a17de2af9254c465c254a415411bd12344d516ecb13c70a128f4b8c960884a3dce57c977f896a62d5474a0c94f3116ff9fd6c98a72506aebfabe6589891e5f55ef631ec617c55a3c970fc5fd97b1adca79fc0c628d13056e2dd961f8b0a952e279265398e559ceab84054b5b18e5b97c2fb045b8e69747862a5c8f30421d5d5b3f896a3c9ca4b311032fb14a19f896b244c546c54d4d132dff3b)
(br 117
(k 3 5 0xaf9259f8c59dd6ccf)
(br 89
(br 121
(k 5 12 0x19668d3d310b74355d7f57cbbb7d3f1fc5de9701)
(k 7 15 0x17c8687a9cc2e61a5bdea5f2ac475eacf5b9092e44bbd51e23d1d16ecf16f2565d3c61b7c196f56495a5b9358e85b91f1d37e4b5b16e4790968aae2b5963fd9c9a8fe4d51e53852cd59e506e630e7243a7f010ae10e575186e2d9ce5b8f59f8f1808808958caaec32d458d861b95c30cb694e2c73ab5be30d011ea92c14b53f8c9464f10f594afe98d042fa7e78ac453c87518b64bb9d1e17c86ac59f43))
(br 83
(k 7 13 0x3cc34612315fe588ff5294b8e9862b52e44c645ca8640d43478ce79ace4c4ff44845d3c789fc9abfd4a294c91a5033cd6724d2e296cf9317fd0d87010f14795b2b7434ed12404c54bc346a9733f68256c52a4a8f25e9681afef5)
(br 101
(k 7 18 0x559cc8493532e4396e3ba9447b042fa5e9e1bebe10f736f8972b643b7c4badd8611947a950d7f97b2327a9ff7308d9367d2ca30a51458ca3ef69cb2e2832508f67cd48cca567a5c0c519454a52e5b8c1638a5414b921ab52b45ca35be3d4aead2adc6505172df47880a9464a073114b297f8bba625f26aff12d9f432e64057b31c7aa5c1ccbeb7a7880dcdfe23a46cb50167847c16873b)
(k 5 13 0x46a8c46b1c9ab04b74a4970cf7a9a260ac46298e7fd0463b544c55a62982c914192c14629a2e7))))))
(k 7 21 0x29aa714d8ec048ebd4d13cc4d8a3b9887a5887479e69a99f2518a57d19172a723e4a44492c64c994d0c8ca6a4665247662ab98b18b774d55f92b8c65ede4767e436be1fc4c68273a8c29d8a639825ca3c80bcc82a8321a7853e3ae3b38af9fc82a7c73a3c53ca4c9a199e4a453d29969a253931a5912758fd739a682a9b0d14f62973013d53f56c538c5719a24150d65865c3622405e7217fcecb3))
(br 89
(br 141
(br 85
(k 5 12 0x2ae6f9cc2321c173118c9f223a66adcc532519869c2474648ff052c5eb4f27ceb)
(br 165
(k 7 15 0x33cdf2bd631fc64cbc4760a252c923a9ea2f057aa5e98a22244b72b4e54bcb51cac512ac93f61a20a94dc46495f82c3632415e74f1418c89cd7ce527325829f24c4828b7ad53e56a7261d935f55cb8d3ce5868d126b0d68e22505114e52568e021930d187394a4cf4954114192c062f43)
(br 171
(k 5 9 0x3c6c6770549fccd6490a2a56a21c80abd1d53de23c51e47)
(br 175
(br 151
(k 5 9 0x53ce545cf33e48cd05015fc8685b8ca024050d3e5c63393ec9)
(k 7 16 0x20227e6a4064a32a52728f59cc1480943414c426aa14f99e7288e9c95a80a23190b62c70d3d4cf4895a49602f122216d414453e9487f72a2eb52727a9d6949fa888f54055e4f99ec920a1d4f91ea94bc5419c96a444f9568b572896c14fd2630d64882c942dc64af79d3c5093929ec927e0a29f2d3f4ed0c9a1cd61a29e78c3662a0857dc4a7ce4e519c53a7d638c8a1c160353))
(k 7 19 0x11f610bb96cbe5c59e5790e61c5cbd92d4e6ee798592ee4e5ea166321d64a68c14fd24af925a78c34122a196c792a5e2a287cc15422b56a3e592a0864d06328521a8c88f1fd92b105b8299232662299118cbcee74f073b9896c343d60a889f20bc4786dce9e29e5b506fe5ce03532323e4324b70d3f69ecbade0b74f3f4eb30d01a989cc66d638eff2f)))))
(br 159
(k 7 14 0x1193d450e3264c448c8a9c652ebf8b9738a1a3d93011ce8eb8c2e632192fd4bd4d37dea23c87808b94e4ad2d4c93c4252fd648c956bd4649e2738c997c06863f4a09923c68701798c12b4f3474496b74120ac32c4e70ff2f718f575c5d67)
(br 161
(br 139
(br 121
(k 4 8 0x1251c68ca5290a63410e36498a9296b2f0beb1)
(br 86
(k 5 12 0x10d08f4359290cbc43592b111986a849795e70ad49d38c86bc43f55ee7)
(br 146
(k 5 14 0x296274cd29c61cc5e2a28f15099f0120a752c52f15ea28c198b9cb5)
(k 7 19 0x1291869481f668df848fea8c34b91cec5061cd494b34cf8698ac923221ac33c592f5232e3064bd652719be629a24e97288a0a78d048690d3d65267cf4739ea292fd5144652e18651a599b0d38d932f21a1c686a5ca9649e3311c7210f5a8911a2a9a1cf4528a64c3497b8ccf9a9e21e335908a2d7d4198c04628e31926058630d622bdce51ac70d1be57c066a1870d9490d516622859f39))))
(k 7 16 0x2a64b5c65c9f239e4b1152425e6a4d5538c9be92c05210c5728d1222c32bcb92f52973a4252ccd4a4c5485923245699a5096a4f94d64a924c5cb4b39e323d4a2b250196921186e7bfc34809922f5012a65eb2447b84a18c873c064a0e2c994a23091098c919909f2f3))
(br 151
(br 113
(k 5 8 0x11139cb548473ac7194744b5391935f239fa4c47eaf5572729945dcf5b22ef3)
(br 121
(k 4 5 0x29eb5197195fc25eb701)
(br 117
(k 4 7 0x11925a8ea42929730123af5)
(br 191
(k 2 2 0x2234f)
(br 173
(k 7 17 0x45c84a2f6108ed348ece55f4b49f2bea1396328084f26d1d1fb0926aaf7391112e8e87b53a324251e510978bdbc4ca7d9227d1d58ce5464d118c7f5a91d445a70d232808475a91e888777388ec35a6b923280909212809ca70c652e4b4fd21b1111961c06be2f511738cf9cda753)
(k 7 19 0x5b0ee479cc84abc2b92622f0dbb8971fd8625319b195f4b2c245c76c64d32856565d292b5252d4949a65e9ce88c744462ed1a52b29a64ab2416f296188f5c95ee58692945d96465172c7097a88f34c4a61b392d5a2204b92323a8aec24b11facd6485bb0dca3355a2339b8ec3484b2c48b444852d8691984bd6a74f))))))
(br 165
(br 128
(k 6 11 0x11d39cd311d4785f59ebe434f12adbe5156d67cd45beb63cde288847abc739e2559862bb7cd392d043c55e1a59e868e7730a2c96cf39)
(k 7 20 0x2bc2f8b151464c24b92dc2dc8f2b4af39e7294c74c38699e23d354a5974f21adf15e2333547aae3f99e5b9be39d1930d93526c64363a3267aa09735b1beb0d9c9aa721970d3f55ad1252292fd8e823ca75b5fb4f55d5f56c65b3caf1fd056492932d5af5186a29d6708cb33c579bf0d8e89cc753d56a232524a84941688fef3))
(k 5 8 0x8f25cab08f4b9cc39922af8a67f173239631fd56505e2f32bccf))))))
(br 77
(br 151
(br 105
(k 5 13 0x3cd030fda7c65110d58e91d9292a9688f0a26ab04891d4bd33d2d5c8ad23da23154f0d21af5)
(br 121
(k 6 12 0x1bde301203093f5435047ea1253c6f1db2122ee61bf0e53e66a1c642861278d7c37c0c32ca78c94697)
(br 79
(k 5 12 0x78b0c474de1be3223622e329621b4b31cff23c5338ccf8c94b5ad0d7f)
(br 90
(k 6 14 0x43473c4481d2c659ff194b4252add2cff6592e4358abf87fb2dea32e32435197185ec35ce38e5b1d)
(br 161
(k 7 13 0x71c444a54d86a127e9ce4f4fd9faa31913f434f9739e2a6886b9d2d3e64270a823d496a4a2e697a69cf3f29a1fed15ecd5218c89d17262b9c9ac66230125a4ccb18c74c9fee724af188a527a886ccd4d39d513f4bd384a69619a9e238693018c90140d2d4644f90925097789ff19232e738efead)
(br 113
(k 6 13 0x37c0c37a6b0d10113f92cecc38ea524fe42e715b98c443c6235f1ce9fa9b2d203410cd9bd0162c7928466a1ae757eb719)
(k 7 15 0x4351917a7890d3c572509018485cc747cb9ced9090347480a06e792a52206f14a4fd44509245a240c4cb0d8a2b69d8e7889f3014f5290c586b4478c965a40d25a09014345ea4ccf21a808973c57a7099e94ccce78cd3c4ce021eb032bf0d206ff15f86c45e21298ec0d11bfa8258c9aae74d4a4cf22286cce32cb)))))))
(br 153
(br 105
(k 6 17 0x10d21a7aa4a9f2333f02a54b3c45f4792e3894e355fb1d20b2180a523542f9397fa8c4f26a9c8c514b60ae4a18e8b994a3c94bf52d869771e71d3f5298c88ec959f4f)
(br 161
(br 75
(k 6 13 0x53c3c6222ef3547935719357989aa3c9fb8cc3828e3a0c642b4853ce33291464d57a57d6282a524c65a80c341d21aa79c64067e678ae57e32a0c8471a52ff)
(k 7 14 0x1965f0be8719c529dd4120a609d60cd9a285054a4d19c952af1193b95e5b9032030d23b7c434ee465c69f2323960a949e63c62232df24fb3c8889f514f513f354a6322029f969e221a5f67e9c8490150457a7f114a6324fccf78a06c726a9494518e869d667cd5412bf298c94553c2be9f0533c86bc622406125ad2c236229cafe9f9e2ff))
(br 165
(k 6 12 0x8eb3caf9be59d770861ce326194a84d7d975b3fc2d42f8e9117291d2d460ca47d4b4fd869a224b1d4d5115157924b2d3c5098089ca035f10d479fa6394b1d222405e286cd465ca6334f)
(br 167
(br 140
(k 6 13 0x10d20232d56c386f5c8e27898e3161b1d34411f014b98e40556cd8ab79cd478879868b3d150d1be0a2950563956404cb19e98b46235f13188a1a7ea7f29)
(k 7 18 0x1252730d1532d4852921b9b1e67189dc7602182b737e1a4c4c537c47663014365a4359eab3445363a0f31d86a6a88a52849fa15a146c532cc33e6229894284a1a53643014a65a970df80a7237e52849969e888c365a7984e61a94c164a434f355d7c829c63552d8691d98ad44963a1aa79aaea2c753549602689394042ae4a6fc74afc852d868e31730d4fe22948a6c75fef1))
(br 101
(k 7 17 0x8290513b88c34c738ebf5b524828af20a416024167272d6ebf2510dadddc8f4a5874741bf1d0faf1869e668a12a4837e3aab2b4e5929c61e725af91d9890d9693da0d9c7aa0294a937f18aa2a1a4466252a5319)
(k 7 15 0x43468a4a28ac52e275c34c72a47d8cd7c2bec58c963689e33f10d55d5c4b93106f8290d78c948295e7ac64ff14329af91d20afd4a56153478c955f2bf1940e7e4152d29427e635fabb8cafe1c8e9058c9a247462cfcf144557525614a49fc944bc65872535f71dfc378862991937d562bd8e46482897306327a946af29215cab47b0e4fdfc11a069dcfc88a1a4b4de4c53e9fd7dc767))))))
(k 7 15 0x69a72739ca4fa0aa6c3462997013d55b0ad0e751c04d1a793e7a82b28d9771ab64c5e64e5a72118ab188f8c919689fe27223cc5929831d3fd5f27223e4a7fa6a98c65577196f65c8ecfc9721b5f15620a9757ce7519392027397d86c7492c451e1cf016f90179d3c86847c75c7679d84751f011bed130c929394751e539bf3ba583fd5f9aa531915f8c90579c94485ce53d2f3ba199703)))
(br 101
(br 75
(br 151
(k 7 19 0x57b5430e6ac58089d848c59096a72b24ed3452d213293e42a74f80a62bfad694a7a5ac74206f55ae3a689da669f2f125a479a31103bd2d111fc3cc8569475921874b9485f5b91e688c92b51d7895350caf286c34ce5b0d1424853126b09444b9b351d868c10afa998a73478ed475e24c4a4a9a96c353d949e719)
(br 157
(k 6 13 0x4044760286d9d4923a475118090571d3ca790147447b54d1514cf43546178b3c0666a1873086398bd874cdc717)
(br 129
(k 6 11 0x59c33d4d9a91d9c91998d3c21ac36f89e12d9e7191e4390511e82c749aa0b19a7ccc4a533485ea84a1a88ac743)
(br 183
(k 4 7 0x10523d091466f2ac4593c2bd296195679b074b)
(br 161
(k 6 13 0x404a79e23cdc647a93192bf0d14f61a62799c7212624e726c5929a5894b0c8c95c434cda707c6b5786520a9d4a47ad05be28d4f4799f17)
(br 153
(k 7 20 0x1cd171bc4f29cad1bf7721cbb97c465423ea7a45e1aaf15ef358c1debecf21b1d1053990e5391933553485112627ab3ebe2787e56cbe2255f7f0a257b8c8c95e306fe719eac3a3c1bf35444f38c9599097f94e5c2be8a569a25a857c04df8e857cf5ea3c61a45e624765a37e522fe8fa4886c759f67055a0a78943012973133e3a41642a4a5225a78c755f425ea4e482a235333a98d15613c449ca6334f)
(k 5 11 0x4f55f11128cb46f828abd0d0a294b7d8f21586c1d2c80bcccf)))))))
(br 151
(br 191
(k 7 13 0x11b2c65bd43a693367c64212f34e51146d298c823e128da53195a592a2a064750d46d1138c7fc65976248933de3730f5394a6c0498c4480c263230d192bb09294a915f0105b28bd48514ee3648c3818f513586c6ce329b194a486c45e35f)
(br 120
(k 6 14 0x3d453e06ada42ae8b9c0e624066b1d0f5808afc06629a99f1b26b1928a7a8ed3251d4645bd8735988b9c750167c348ebe4a58f51ea8cdce6240519ad94da19f2ff11d86a4a94a324959f11)
(br 100
(k 7 12 0x444578a98e9359694f28c8f62c041ab4b809538ea52969297fa125dd5f8dbd4306528d9358ba7645c9895f2128b1129623ca6be234f996c3447a621cca515e62a3c51b7e9a38d0d5aebe395e6436520b70d4259f19)
(k 7 14 0x474f9494d145c7cc342728d988e5679829494b8e99a14d8ba3475304cf4d4639c71d80862c04aec750d296ad11e753ccb14a5fe4051d18a76bcc52b3e1230623191262bcf54b461a3311294f9729731035098a8ba324a6627a893868ffadd2c62cb63a1693fc251740de6b5))))
(br 157
(br 139
(k 6 14 0x40412e034f19e4743409cce258be23901ad8b167dcc2f2622255660b8c2be8271ccc33ee7870fd92a6686b2617d2d43)
(br 153
(k 6 11 0x16718fb3aac55b3c9ea4adf0f98287cc048e88f1be024f5cab3c1467a62f155d3c3e64a496421bce307357d9e1a13137d3ccf8dd7c62892d9d3133e3a404f388a1b4b)
(k 7 16 0x56c3fe624c45ce029310c37a8e9eab898a02679f35fa18809bcaf91dc71b2030925a1c6ff98a529099eadc4446d491f3294843fcbf314142fb04a7af8a72e66099ea9b26949bede17e96adc3482a0250e9e5a94f72c9455ae67ea2263e96abc742ae022c70d949e767)))
(br 153
(br 165
(k 7 12 0x434df0b9434e63d826638af79d7c8ed5c398c957a1a6f9876707b33c3e4591e23dbe63d0c18b05514f13f63a3c4b511e52a531d20b093f64a47447a025768698d14adbc561307298c92905e80c750960deb4f)
(br 161
(k 6 11 0x45c81d3c718a553a069692621d6e639195345295acd20a60ab739272c92a55e1dcc31f2a340c936f8471261f2c47b3e59f5f)
(br 195
(k 6 15 0x24b5f08eb5e88c0490a3af533c79a3b25828afaa65a3d5017889a96d2d2a4930dec133e334f45c808f392a929aa1a888ab7890564abea08c133e2e45e5b6708f55abe2bf0d6795f8c8bcd7e9f7f)
(br 191
(k 6 11 0x53a1c9e8a130632adaceaf1058d9778cd3c11f0a57a9e46cfa4452654b3d170f54c50e64a3a3d4ceb38671c6519274f0a325ad62dc5d67478a7c643bc34a12328f678a0c0467c3454c655eab)
(br 167
(k 7 15 0x203050c5829eab8c6ced14a14b018299267a5a589db194c44b59a849ca649e3112332924a8cbcc88d9c464f215f017c8af60a62235193154a4742de3a5de369a95b88c15311018ea232d2a69a9119898319478f9949114148cbd59eab)
(k 7 16 0x2328094d92d7c8691915663c0446703393cc80a829ea8a3361aafaf843519578c9518ce11cf54c55653d7dbe1ca9c9e75f678af47a3ab190545ce3abd6c529351eacf334e6479e64950d2034119f2d578af1be57a5b1733d2920b2538c57c36bf67))))))
(br 161
(br 139
(k 7 16 0x2968c9ab355045ac943d45de97014e4d12be2d2ffa5c64b59a95f2d3199495f908a12d64aa52023242dc045798658c64aed04e39aae61930d28b19948a7c66422d64ac10af22e975b21a2beff37e324791b57e833123623c8b05fbba4e96cf)
(br 165
(k 6 11 0x6190120af53f8664c59e405494355f5f05bbb8635799f6f094b0d013e6e257e06d1d3c78a722ee6364819a4d5aab852cb53980bfd83)
(k 7 20 0x1012ee199533fd463e5c74f10f6f1fe4583c54e5ab0cfe3585397d0e6395a818a797d6e4c49cbfcf95187e92180a950d578a337d8224c4e4eeaf142c7394b719d7c4945cb7c5ca3c7f08f52bd4b7871fe48877809cacf15f5714e2947520aa11057f9e298a4b014a4b519e7fab4619fe7ab2461b96be1f35f182af186ff10eae47)))
(br 141
(br 113
(k 5 11 0x17309c435fc8f15e2dcf14b45b91b5f18a7ce1cfd2d892be481cc4fd3794160d3d19)
(br 191
(k 6 16 0x7fa8a7a8ed26aff3f5115066294d7c8cdbc464ab2f36d2b4d52033d3b4d19ca3a57c7fc64d1989fa262ab949050ab78cc5877ad3cb48ab57e6294a8357)
(br 197
(k 6 15 0x22e24dfe578a74b57c21caf1fa4c60294865928ff8c96c4e4b78716e3320a6f6199e2ef732326f1869cd7d464e5314655f8186f52f274f)
(br 167
(k 7 18 0x1fe1aca9a3e03053c4c92b4e5354ed3451d0f950946d1b264798a3fea633e332d0ff9ca033d18a566962acc9af9e27e9033947ebfe323b5a33114254e632920229494cc5522034122f2d62882b0d6e4a6324b5057ec94404a6a3aa53467292a4257cab52d511e31d345173f4ed98878cc652f5)
(k 6 12 0xbba5aff4e525435830f54996e62a1b1714cb187767ade405ff570c998925a0d7c7a8ffabb1e51449cc503af8a79ca523fedf53)))))
(k 7 16 0x96a94c13263fc8f55ce355993afb062ace3b991617d462ac675b30ccf26a33d4d5a55123b3114b398c838e0b39324a6cc6e6464a9a08abafc0c4d6ce5cd4f2e65ce5aafa82286529ac649ac042ae9e4060a5ac954a2bc5588d8c8a592bcc92cb6b61e661cd5734a48e927256084711d47c0caf64d8367843b0e1b4b)))))))
(br 113
(br 85
(br 87
(k 5 11 0x1212324a9425e96a8690d23d127c8a146541435823057333)
(br 139
(k 7 14 0x3f8649e6a52f4cd47afe53d8cadbfc809e29692507f9f88b47cc42a68278a2447a1222c9e7fa94a0b043fd1e9709ee7ad8a719a629828f11ea381d3c5b8873d51e11f639f92e27b413d50d293054b5feb3cccab91eb985b1035ed2e25a3c5356c5e26a3c66212ed57a89796a3c27b78d526262c967e19341305ff3b)
(k 7 17 0x14929d35233291cb3155c7898a476632515ba08439929f33529304a50dc98a1affab90d474629ea5e99a60a3c9720a96bfe9e53c88c96be58c3fe9e5de4ab5941bfc74bfc867e28cb713125cfe3211f4fb3ccc44ace1fca323c6092d12d1f33a78ada4a53d0181c75219f86f446be2631155ede4a4a7c85ff3b)))
(br 75
(br 87
(k 4 9 0x39d2d434f58e8b7908b7304f38cccd6f)
(br 97
(k 6 14 0xb729e0ad41415aa2d582304ce17d6f4316e464474f74f378ce8b841687174a52d3f47b4754f1fa6f7f88bb5498bf4b79f89f97d3f33)
(br 83
(k 5 15 0x1ce589f24a61a84b2503475215047a99af12871934505066c34f9394a56aa06689ea8c9e6b5)
(k 7 20 0x64d3c16b51a225f13c1bd468fad9264585e3584d531a797c17e9e8fa18b74c482d3d439d9e71714618a16c3381a8cf3344be4c50353cfd3ce773f2c625aa32543e9ac52a127aa3e9e4eebe4ec8f4667e4fd4f15f62b8462a32a51aaf5344be4ec9e1474f43ccc8b8c9568955a982316325888cb051e163173bbfccd0c52f862c652d0b78c8b18ea42730b52f8eeff232879991d5bc5bd9e769f))))
(br 159
(k 7 15 0x101474539463173b50e0a2d5054661260c5c262a710551adc8f2f8a74c69e35ac70323230464a9ca91fd463f4c635bfc46686c325e496069f116212d52b4fd4654e45d8e14f631fb4f266ff518a74bc2fc0d6e414c36289997d3e07f988ce4f94aa32e6639d901267195fecee7252829922dca7809264cc53c062e2c7177f93311e1245e0658de6105a1901978a381c653eb3a775f)
(br 96
(k 7 18 0x40c45cbd222b731cc380a367c96a2670116f254e51b4463a4752217a8d5698a5752f3fd1b7eb9d0d13347852a8e5e7f97214ae75b877618a358857ce6185ce48ccd1b4e55e3f4e54050d25f1d4a5423956b1917a1ceff21a9512243a8486ab5463953542446b5484c351e1fd86c9)
(br 139
(br 82
(k 7 23 0x16a64a8c92b0c25a9c29e3650d6e79a765b0f146e0292a7a94a3a0b701206c9a096a4951b4748d8294fad85b9d95b4965a9997c5b9861e3253ccb74a69e99dfc8de1c98dbc53a0611c7f78a5272a3a4756e2dd6a96cbc1fc643554eff17fa1a4a3c5054b51918f250b73b55c7fd6d2fb9a3c4951e475055195a6a9195391b61a12e7)
(br 166
(k 6 11 0x1730632a54e62d7c7a98e6690d61bc478cb4b91e2a0a5a619325b9a2b5464af9333788d3345b13246b0de24d446ab4c52f59211c6697aa730cb73456a23e3289)
(k 7 17 0x4ed2f0479aa8699a3297d7c9d88f39925458a66f2123193561b9c7a88b31c66b9d5a324c7589a2444f15c88f96a3222d8a212d55a919162629735a97223d8e6897c44d7ce74254625f193c4d51c2b55b878c35094452d46462b9d3361864e6c931aac37fcc587)))
(br 157
(k 7 23 0x11e17d4fafae64f9cf1b3fd2f59c73a7a5764b1d2368e98a39cb5928ff9e91d80be41fe5a17de204f6f17c53d3d0910d674ccff738e717166c34b9405093fc63c46bf310f98d8649f31b575092d69eb0a7aa190d90a6a92a5a40d7352a621f26f999417f91b4750d97aaeb3d34a0911436be29886cbdce485ff5b)
(br 173
(k 7 14 0x21af11014365f19424c7892c150954e9e8c919434f997b9cc7d9c3d9054d64a4c50d978b73f50d44437cc47e95198cbe335f21a8e95d54e223e65a446af73037c652d979f288a8284a0b211924cd3173ae6afbfc10f19116afaf8bd57e5eabafe7fa4343)
(br 153
(k 7 18 0x1ce5791b9a9e661d1f194b52f2e34f15f82c948cca4bbc0c7e90592a530929ebb967495ce4fc74a7bfc39e428d93d39e3a94848d3cff42482c761a0e1afc1457d86f123ae79292539e92f908d82a5a46ca1a230d4f4435e325af886d7c4161a61d1e949fb4f37d34445292eeff46dce4a525092a7dcf11252ffaf8539ce94d7e3331)
(br 161
(k 6 14 0x6394492a158653572415ea17cb50a798b9d3f5f23c61eee39d3e7a9876f272534f931ee63f5012230d40ebf4f0e786a322bf4588a5a7c95d52cbc8c9054655d52a1288abcb9a52ff)
(br 169
(k 5 9 0x4a451ac71957c8cc44a79867fb9d2d2228ebe4809fa94a06a5)
(br 179
(k 0 0 0x0)
(br 171
(k 6 11 0x4f478a232f60cb1897cc5258da9e84b9c21b491c2f929439cf13f98b4fcc57f8da135f3fc2be36f3)
(k 7 15 0x10d25a7ee1c92d7d29061c367270939a092d9093992a52f91398296a890a19ca4a515f2415fa16e06a5177cd9fa40511afcc4434a4a62c9af95f3e65a4c5ce40cf92935f4b4afa96e6526323c45361a9ad7ca539d7fc98464c91312da9ce7c5a82536e71bb78e11c2afcc45ce067ed3453e36a516f25466c657ed72f101b18475f2b8a7a3c6631ba7a12f314aff)))))))))))))
(br 161
(br 122
(k 6 13 0x10518a25592a52dcb39ec09bac928b8c6c17e531742456c954a12a5b1e3494b5259891932492c152d9f9d628d9f73172529d60c71746d8e46606679174bd6f4b16e9499296a326295a3154697)
(br 104
(br 59
(k 7 15 0x52c45d2e631ce45f267cab64bdd63ad2ea317a5cb3c4bbcc8ca369f1fa569be4bcff1d7017390d0ad7fc65213ad034b8ad578bd2b466bfcf940de22bcff485353e60a2bd421728d5a91939cff2332f4f88ca5de6a7)
(br 53
(k 7 16 0x11b60abc5098c8d1ce9358cf31ce49a7c5e96e79a629733d030ed529d65e8f640d0d14592a1a495f3014c43ae1a9118a9f738ad3fd0d3e5e23149f5084fc45095056a14a739f30140e0a07de62b448b1462bf505232f32d52ea7)
(br 41
(k 6 10 0x1ce8f11e23edf1b13139e36ff1ff3f14627f015399f170b6405cf3b1e27391939cf933e024f96a50cbc45e96f3)
(br 35
(k 7 20 0xb553c44ed1e24c4af3acff53c3488a07254b44ed1e7f8f67c9d681919848f1669114b9be414cd5b8e725d1b2dd5e1cea3608a367c042be027526a8b851ab47519dcea08cd434ff3e5e2464a74b94211ab981a5b390b50c6b920aff3ad4e2dd9ef3075af4a5334f98096ec3)
(br 71
(k 7 13 0x4048bc14eb080abcc640526339012b41fd4abd519635b8a34fb9c3197745e7228d5a2de7e7599e46d3f730c52dcf605a0a2e480abc9cadcc6678ad06380abccf4993f4b0c6414b6f320a9682896e678c57590a631d6a34fd038ca622444bcc7012b484a8e1a97)
(k 7 12 0x12eff26a9498a234ed8ca44afc95051358b90d4164a173059090d415e2314ff8c84696c3c4b6a53e4eb8dc04b510e21af145866abcf63acce22c86a327b7fab47f91b4989616d864665e9da7c2f52ef3))))))
(br 98
(br 146
(k 5 10 0x46d4f0125ea0a364647711e9f3cc758292f96a844054e3d829a3d9a319ca29dd646d86e721ab5)
(br 140
(k 7 14 0x9518ea137c8b143052a44ccb69f324c3972a322e3e9bee70c61f4df2a546971fe15a972ee6188f73a8279cc5218b89754c4bbfcb939cf39789aa3d4126252ae50534f0d2132f998e12962da358e0a597cb5889ca7ecc49aa9457e62e737e361ff1b3cdd6a7)
(k 7 15 0x1011059f941a6ae630e1aa72dcc74ec9c901296c9869cf1b22eb521a73853986e72dca38ba82506123256a7ecc412f115390d203177394645e8239d6b2f1ce8ba0645d3b4253540e0a9ea83210ff99a363ae1a6fa132d)))
(br 92
(k 7 18 0x35414e58cc4c133e2e7fc346ac2446e62979e235603110e786c8475ca4888511e6627581e62e7f8093978880a9d4284c94929ca6691b410ff8085b1833939e3681a7639e7e84852c064229a5285b47c04f392a53052361b4cf86cb4738e529e624169a3fdd6235826790539cf128442a94eb20a414f1a58bd739be8f80c643ad5ab5)
(br 83
(k 7 18 0x4251111e63c65411216185eb9e12489c266a82384bd88834b1ca7d4e332f1195ebfc5788f9781f31cff16964b548f26af31cead2732117a85528a4ccc61cd5731cb2146461c1452c969a12e649e2bd17ac739e7e1aac339ce59896f171c29291966a1a72c0ca6a627c9d73b19a0b646a94619e48f8294d33531789053fe323c6064c6971b)
(k 5 10 0x49c5c45e5ee72dd2540c5bbc425e232d29e8b849cbd9a739d67fc6444517a5a771b))))))
(br 173
(br 121
(k 5 11 0x98d3c9f5bcdf29ea5b45213fc2e484b1632789f32f55d3b)
(br 139
(k 6 16 0x64c14ab4bc99bf4b73941bc8f2bd2f31e669a9d7191feb91fead0c599cc447c443fc8f3c666297339792fa78e79dc34629eb251fa39d5ad1)
(k 7 15 0x4597c88a32c31122131939ca53e58aa895e689197ad4c69a324151d354d33951227dd61ab1d4848ec14eb1fa57d4f4b82ac466275c658a4748ea43053f464c25ea2e3191d68ca4297c34f542491415a33329e47430e972f86ae68cbfc08562c4462b7d09156fd1872f8c9fec591918b057acfc4164a2bf2186899c85ff3b)))
(br 41
(k 7 17 0x28cd31564cda70d59c8ca0223b011eb2948519536664988cccea625ed3504ff484939d97b54455c65293f63646ca38b8d32ade73126647494cbcf32d4ed5bc93a59ce7b1a649aa60da4966301675af23af5998f73f08eccd2f3fce734e02619e2f9)
(br 185
(k 7 14 0x4782fcc62e4a5fe55d8d772724c5a2448f328c5b8092e2b5ea3c451b1cff97c0c5dd019291923a8ca965e25d2f94979466634b1e25763294919535eb5324a3d48e9eb311a2809e32581a433f1ea22ef5519567f8d6498ff79cec8c98a1bda215a1315b1952d4a449160be52862a9556379acaf22435a2de62d4c90cd35a942f89e89499190f58ca0278cc5471b126282f334e027f986f9)
(br 53
(br 121
(k 5 13 0x267192333111999c95113e446666d14a498abe7cc6c2955f1bec7172638b1f36b0df3b)
(k 7 21 0x29b190f986b4c98b0c4054d11ef18e95f90972486623c486c14e592a522bf0d1bf05193093f5ea242d368823e3a84c05ce3c447a5ea5223318cccc6187b4bd0d17a8f99bfd6b12e495ce25e325f490d0498b9e5f031398e8d339e4a25e6223c972f6e72dcbbaacc720aff9991147533a9cfc39d5a47a22559ea04d2f1718a7a92f8c9a211c8ccc43fd1aa53e526232ab1eca93e6071b16e8da5f3b))
(k 6 15 0x47a7e6f987032dc7b484a343412ec32d696b596e7ccbc4452124e5e829a7530ab39e065a91769b0649cec3254d4c4d115f5bbc5871b0c94ee028b9a655a06f3)))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem cert4 : ClosedState 218 (0x2000000000000000000080000003000000000000000000000000000, 0x808008828800000000000000000000000000000) :=
(br 89
(br 121
(br 91
(k 5 11 0x51bc4ab10a7aa26479c697156eb0d31b2844fd09b19d63ae2646e9e8fc7468a2644d42659e2b1)
(br 87
(k 7 17 0x325fb4f69ca0a246ac8c44d93190bb7e9124e91e54a5ce14745159219b1d4e5e25093a335aa284425925eb5489bc6463363701192b5236c116ab9182e9326324388a18c89d70c26968fb2c80864c045aae68311)
(k 7 18 0x14b2c6a1a3d234ad8b47c3d52e5f123b7c4c8fbac3adea48c7ac645d9025cad6269c858c8c7aa5648e268cb44a5384bb7e87d78877119a09fa94b46223f62a17c52a6aa0a726a972f11ab19304e1808a924d0928c50622b562b7c5dceb95a46b7aae9fac71b2ae158868d9e2888fe55d3c55e9e8d8349fd762b9d628ceb8f91e87)))
(br 117
(br 151
(k 5 13 0x12d25a73895ae6323f9a66498a709135bc2474c4457c2d39)
(br 133
(k 5 14 0xb9b4cadad647cfc479a2434159eb1f2e43b91f732ed5e629d34b297672ce9cadcb3a5d1b)
(br 141
(k 3 4 0x23cdf20b5f15f57)
(br 130
(k 6 20 0x2e49eba4b1a3af52735f06fc650d5d9d25b87488f3164a9e9833f42497454e7435454852d8e8f5afd6c479be4963ab79519cc4cc907f5b847cb515afb3e23d5f2b)
(k 7 13 0x8324a889395e932e723e52dbe74c7447ac420e56c32dc8c9a66294e23a73c34d36aa222b71d7495b898d5464a129d1134d7f15757ad6561fd1d5b99309097464b55fcf19590d37d76256d556a3a464515bf2b4d46fc7d6b2ae262a5192dcab92992f5)))))
(br 113
(k 7 15 0x404e708e8d53939d190b73d8295a2445bbd4e13360264e16474f52761fd924baee47c050b10b37b9d473f0cd13b53c5602868d539e129690d152ad445e21bc4ca4abf7aaec37891404ad19de28490150a7e979153c45bbd5353a4a90734060a3090191a828aa5a192f55491d30cb7445e27f0e63c4fe3550e3baed7e07f8290137dccbb4bc10c6196c6f3f9775f061c04c953cfe5dc8d4f1b)
(br 141
(br 133
(k 6 15 0x1a62d50578a127ea529fa8262898c75d24bd317ad3d930e91261dabd872de96bf8a7c74bb2bd7e33d0ccb)
(br 183
(k 6 11 0x3f497c05393b482dfc9c8f148cb6ce61a6587eca5210a93865a91a4284abc414feb77a87ac36634f)
(br 101
(k 5 7 0x64bd482a02cf1565a854abcab7a90576a9c9d93b52dbe43a9e93)
(br 167
(k 7 11 0x13d20a34d3d86bb53106930e1a9f992f14a494817c14f18e8924a6562a3059c95ae909153b1410a9112ac93f8b125576544969e2fd123054255e41452cfe2bdfac9212bb5383f5973f94f1d20b2b2b56ef5)
(br 161
(k 7 17 0x126771978297c3d60a80a1250b0d3b05b4987f649420f56490d5aa4cbe2025b3babd2312357aeca320a8097611149bc449b24bb57a3c7aa1c8e83b9fe924a909192f51d278abc56b7d263f495504715dafc405e23c5da5f946b712b0af668898ec049fcc511788cfbc61a9da1262861cfcaf2d5d2a702fc7466c3511385e22031d748ab17dfa4055e5ce765fa463c562cf)
(k 7 13 0x4c4c92c43baff1d2c215f3d9fad66f9619789dc0696436c65252fafe5c1fe761ea7f2f9013f4f11855e43a4c749e282b3c3f9e21cdd2504a8a02f117e69abee90c997bd55e76880bc5096f8e921a80c752f2c59e19f632fd6e1ea7f33c355eaaf5381c49d254febf19d97202df2dca5a9d872b))))))
(br 105
(br 151
(k 5 13 0x52d2b21b195bd1312b86b2e67a7e3a4e1a5ade1c36f35626fd28c95c7d211da5f939749730b)
(br 112
(k 5 10 0x3c476c454127e4ac4b96eb186ace53a3afd4e4a093b01)
(br 143
(k 6 13 0x9125a5c97e67c2c58c451522705424c52728997e6796e5c93b92c0413b37ae4911dd468885e2f94a898cee7)
(br 115
(k 6 16 0x47513216a30d1a781f8f13f6d25cd3c80d9c1710f77ab92b20253d5ca610f0116f43d3d46af19cb197c44d5f5f216315fb3f)
(k 7 14 0x2e51d1a2465d253e268a91d4ae0a92a221d25b95b4f2ef1323b2b16eab94fa5c2d1586bc48e9ab0923a1ab2b033d9d5f3b4c46ac753f27f1378913908c584c044ac4ab555942d0d3a5e2244356ae4accebf96e92bc626a5874a329598a91494409d2af8e867a3a29e269ea564c95ee95291d84bf48991d162a52bcd521dfa2ecbf33c4b8af5faff1d8494b435132273f4ae1644e0aed)))))
(br 133
(br 95
(k 6 16 0x356430a1b24d54bdea475d27690e80887096770f125a3c9357d2c406964055e20cee7f33d7f4aca68f53c686378a6978fd1eb294852d2eea7c95671e31f4052fa5a56bb)
(br 91
(k 4 6 0x1930617ad2c8e9e2a193f80a8d2b)
(br 185
(k 5 12 0x4244352b4b909738a79cc15d0e3b9d23fd0c7a9ce4ba3c80cbc6f24e96af)
(k 7 17 0x28c47e974f62c8ed6d7f55d2b50c670de29e6f519273f25c51897a1a32928ce96a568fa628f2965f44c1eb1f0d5d3cbea3de23c65a970739595ba7b3ee7ab8a31ab219769729ee79f874dbcc1405254fc96cbc3d4932f90e096f1478f53a50d3bd0c475d23c5ea4e61a92d3c97a7e28d5b1bde25c53976c7e96af27ecd878a8eae0fd51a869fa2a28d5ef50a37abc4b91e257ba696cf))))
(br 137
(br 115
(k 4 6 0x2a49690d416723564243612df)
(br 93
(k 7 16 0x316afe1d5b1e29c88390d0c506b71f17f3b2bf232cf9f0bf1432346686572cf1d2862e4a0b55ea8888f82a029c9432b6df152d53b53923a6ac04b9445e33f2762a3231ea2bcfd6730f3b27f5f6f982a797f475770df4f57dfa4ee736f0bf14a7f1228725a6fa3c672bca725dea9c9828883fbc60248d2d4f539404a29e2b15bd0d0f191b545057f1d7ed5c37dfb2f)
(br 171
(k 6 18 0xf10f15f8989ab8ebc486ad5091d449cb496cad396fabe3c54e4bcce6490c1fc861ea18d457ee4c712d52e3f4de406beaf2ad23)
(br 183
(k 5 10 0x15e9708f578a797a46bf99e3c583246d523b3b59d2f25f5f6fa9e5b)
(k 7 18 0x11e5b2864d51e5165ea723a08578c752f584adada86af83e47956b705ba188ed0dfa848f161e4296993978c9e0d2f4c4cf95a463f52d4aebe574514b76b3277759d5fcf90d9c8a896d2331e47c933546b33cb77718380d7e7e3269dd9d7711f3f48f561fb414152bad98324ca1a5d5f56d2315b7c9da3e64e5e64e8624ebeada461582fc879323c5c5124be029196b5f23b4f4e67eaf)))))
(br 149
(br 130
(k 5 12 0x3d496d3c3a62a3c46a911789d27392e8f32e968c9faaf1e2399013b4afb9cf533ec6bb)
(br 85
(k 6 13 0x14f0fd398de424f54050d3f9192837f69d5739d675cc335fa516123f4bf6aaae1eafd58a1a73d8eb659cb1679014ee3edf)
(br 87
(br 132
(k 4 7 0x37d1925a91bf47f2ae7eba4abb84b5)
(br 126
(k 7 19 0x1abc4d132d2d1eb0d1c3614a4474979cc73ce55f48ce180a5239e1a1bdea2f5a3631cf8b21ae917e73a460576957eaec392c91a1a2ed7e4b9423865a948d58c8972eccd2846f7a996749dc73c44afcf42d86ac05ce9197e2455b3b9934b8bb39d1edf)
(k 6 17 0x24a4363aa295a948568e66fa47018c9725487188bc4435e25497288c548e9fc4963ae132c35480c7529444a9789438aa32e91866fcb418e023f9d25c8e18aa5af5)))
(br 93
(k 5 13 0x1fb0d11976c248e9da284831faa52648f39967c59013f676df1e27ab3c48a5c5c94a4bb9ca7)
(br 111
(br 103
(k 2 3 0xb1c752f)
(k 7 20 0x1cd091dc434b4c05a7454fd247391fb41b1ae64b6be9e8fd40676a19871ea11f517e878a336957535808978ad8c39dcc2dd0c4b91e20385b1b0f4b2b909c5e0d5710d7e972187237a96a24ac3435e20b952bc6027f0a29fd3d61a5e738561dc1cd077f2475759c35afc432c4425ea808f578a5c5aa027f2828f2332f39ec62c67a9e2971d2bf66ce7c983b90c78a3e975b1517890164e7696a96405871f))
(k 4 6 0x14f0b75fbb447c04ad842bf51553bd440586e7))))))
(br 93
(br 143
(k 6 16 0x296f1177296a1abcbbb3cbf789399098252dbe70a5f010a3788a5475be264df7098305444a59be37d8a23e87090b92771d80a223c61a5f880c661252e9ee7)
(br 167
(k 6 13 0x1fa9c89dbf5ce2c5da6ac3457a1ad13148ecc47697158c73dbcc14b4e18698a68c25214fc1fcbf21c970dea7286af7ea429f88f2bc6ad0d23132a333e12f5)
(br 179
(k 7 16 0x3c5051e2b9454c53846fa3a25abf29cdf2bc4c90f4327b3b7e94b48e2af50fd5bca1b7dea3d5da609c309039cd5e27094110dfa60870abe869e892a2aa0bc4e11befd306764ee1213b92bc6722aeaf38647010df50c6aafd5f808bf62b9c8c873cee0268cc439e032f)
(br 191
(k 6 13 0x871da10ef55f8776fd0c23109ada22415fa76ced0d33c435e2b11bee71254350121e462857eaf9cc436c72f)
(br 197
(k 6 9 0x19715f4b1ea7e88f80d5c1aa9739e763d50f3f21b2f0f56f92e5387ad050d4bc84b9d5e4fc86afc6739d0e2fe7743)
(br 161
(k 7 17 0x1c3630ce6796347a7e3f92e5457e53bc4868bf84a4682bb421abfb194ee719ef50577a8f123ca732557424c13f456afe3a29c52e1a8f1dc7aa5daa232f1349199781ba4c80a5c672e5ceaf14e6a92e1aaf55f8fd868bf425ce870bfb194e3f65e4350139eaf3b)
(k 6 14 0x16f1294c5015dec61fa77434b1c06dedf64d6b1fa6f97e7388e5bd4f571197e96380a7a43a3c37d7e29ce7b7cec8c84739e02354df7acfc58dfa345db2f)))))))
(br 87
(br 145
(k 6 21 0x101286fd464a3304ad0fd49602a4a7aa798294a8a5ca228cd04a1b54bf424cb11580a7e53d25b188112a4cc049ad8cad6a8d5101a1d2d3f58d86f523256a72df1aaed1fa56a129c853a8d4319e02e7)
(br 157
(k 6 13 0x232f11e2e725c8ea4b05354cb32474afc3c473cd478bf49cc66ce17ef127ee7ad84bd8ce71cf57a199670c0452e320e2e780993091ce3c4bfb1a970d0a0c050d78a131f)
(br 165
(k 7 15 0x814149c9d24ba4492b24591d4ad23a4fca91fcd50e944cd5590bd9ac348ca6b3978c046fa22e123a6aa4226af132d3d386023c62a4bcc34761af527282bb435497c049137ce97a87f769c30911d9a95b50e0218e0a28701849da3a552e7)
(k 7 19 0x306405265b23a8085b8ae4ccf097da5263c54e09153a52f13247f2d4f5187052524d62a90e5ebe26b0128af54152e494f52d315415215f89abf453a5339485cf630bf8c88ec15d26482dabefd485ea3c4b9356033f2022d2f14f4b52b6f54b9253a47ec35114857e26b01485ce57d475720a788bfabc7c8c8e1809016489ae4eaf09))))
(br 111
(br 145
(k 5 10 0x7e9ea4d61a78a2a67d6d3f1437aa3267a1a8f9aa73ab450dd339)
(br 157
(k 7 20 0x50d310b778aa28ca7a6694184a62908f19a996708cb7e9d24665e294fd73c044fe02a8901a291fa59963d6428c9da50c5fbb4e184a5a5b4b1d0d257ec7478a0a2cf018c96333e868fa63390f17a855d04546331d4d52f7e901739daad)
(br 57
(k 0 0 0x0)
(br 173
(k 6 12 0x1190e79ac34892332f213311fa738fd39e6a3864a8fa0a225e2989053c4e990861bc62b010fd0dec62c6f53c69651a3ead)
(br 177
(k 6 17 0x2032525a3d5264b59e84d9c4b0ae283293f94615c4199d7f2fe2b4548506c6b0ec30dfa7a96a8a8677884bbc4ee5f1865f9258e90d4648f3b8dd2625820dfa5a93982c74b14bd9f4360d6f)
(k 7 16 0x5e89ca3e3e7e8836791f15d463592f4312667901494bf2faf5b9b461e5930fd10d3992a4298890e4cce544f377306862877797839e0260dd27ad0dab444a35be7e1e3018f97c3c4e72a31d1fb391fb3f2d8fd1263b8935fa5f012af2910124c74cfe86d5ce45de022f2869e9053c6727f5bc3188f49901cb901b7d9c9490c9cc7e96c3))))))
(br 159
(k 7 13 0x11d4043d60a809fc7ea7218afd64a02a711d5bc7c8e8f564a3c4bd1d7a91d748b0a3e02cf05c9be02769d2e711d7e9e24e43f5871d2b5d2988b7246978d523d7ec92861ab5b2fd7f3c5437ea2b1d11ead7a88c9e35b212e752d230e12fa9c5bafe0297)
(br 81
(k 7 18 0x1e30110d1ea78c752f48cff4b1fa0de3fbf505485572aa024151e3f4830be78a4447c04f223b4f4e8478fd64d3e120b1d6dea2ca429ca02a19db4b9792333a9c475e24e5250e97e96f4a475485ea8aa7a84996ab8f180c7423253dbc4e9fdea74a22849a250ac6961fa80d2e5ecf21a9ca2a60a5a3c4b782a2240612c391d3d59e33ddb1f0b937a8652abe55c5ca9ca519d1e202a98fa32e7)
(k 7 17 0x11d07e4251e23d4f6590997bd53920a80a724eba4b1bb415a55e3ab5bf50d286930be7f2c72f3068f7a8ad74a2248c7acbd3b23e0225f1d76afc12d7ac75054851158eb627b1d435393fadc30e1a30e029d8de4390d11f0184926e7))))))))))))))
(br 113
(br 127
(br 159
(k 7 17 0x187354b12b44c6824765a8c8c582aac9315a6499a62ac62c6863a63282a9e56cf32726aa3c47a5b4f4157697276b9a0a9ea3215abebdac619e86999e653d2d2e73d465012c797263331098cd0d1e5ca8c286e92f95f1d28347b0ca1847d7d19116b1d0daa5588ec14c3748e950d5aa7)
(br 140
(k 5 12 0x4bb55414c447cac84d7c90d6cb7c451347cf326a989354a68619e3f03)
(br 150
(k 6 12 0x89d5c972d62ac4311e518769711ebfabcec9dd8c3051f2b22623c47c7d462ac44eae5ae92b1a3d76618c15f9574b88f34e9795ccccb)
(br 130
(k 7 21 0x25ca1874cf49ece50d274794241dc445f9925aa734344d2f3353ca1c742ee671f48419c5f9524756a37956970bf4b9cc5312e5594237aee6640642a7d6c56e66266a34ee3eb0935356868e93d9cc548e8e54e4adc75d25da949ab2c5f95250d4e3795629a895d94a3f9972b)
(br 185
(k 5 12 0xab9930319215664a3b4181b3f433cc50e6b632af2156d3b)
(br 95
(k 6 14 0x60a8733045a36aec394f65846c0e862d865c55527098b410a18fe8223c2b63a6ad043b99b4e9711e6a83f09e4ba3c8aaa4e1a0aec456ae53)
(br 90
(k 5 12 0x16f28651a9e62a5d03131b78e92af3162d031774f58c3a6661ba069ca77431eb131eb2b4bd04cb)
(br 160
(k 7 16 0x3048f0da3cd631128aa3d565894abb15750c531621b4895d94a45a3d57330fe9311e18a875588d3f8c13b88f3794f41a8c51992cb30c52a2a0ceab81833aae66a72c6ad9113cd393a464cc4c115755c4e66c5855b167640430455b17229cccc64c0e8655d4361855a3473395391fd8d2a656970bb479969c8c1908ab539034b9523d5d2a115a53982e1)
(k 5 12 0xbb11e1bd46228ee25d4e5f49755838a5d6225d873353c9c847a8697999972b26703)))))))))
(br 121
(br 151
(k 5 17 0x13f047aa4ad1e4bbafae63786f51972508c71bd1353982659338cc04b5)
(k 7 15 0x55c2f82fd8e8250484a6270a9ca30deee6aa2658d7c39963152213772393137b1c8eadc63a1e6625d77101b197c8762e8689a3c23e1218309225396491d31de25a8509fc5da02c732c5f0bba0c6cb13564642484a3abb17d5631d4123af11095da232353d3c63880d04bbd7d8750d924256a4749346cbb7888d1413fadcd5918bb5590117c78a5a918f55b957134bcfc4fe271f))
(br 96
(k 7 19 0x52c949285fae51357e32e526aafc54474b930c9fa947f15f52c55ce2e57e7287f236bf9191330d6e14a61a3c63cbc6f27e9995197c746aafe33011ca15ae78196e3557290a2a61c448c90331d5746e0272a2a899870b08ea3d2347d4a1355197e5b94d8cc05aa5a98b090d584a3b0d3852d)
(br 145
(br 115
(k 3 5 0x4cd3f0ff0947d1b)
(br 143
(k 4 7 0x28627e89bd5335baec619e2c7)
(br 120
(k 6 10 0x30d6e5bd0d50d8e7f2b46f101b7abe588ce50c989ea429fc6f19d4f1b4cc929ea286a72ed3b286033f)
(br 122
(k 7 14 0x4369a82a028ca7a90adc4b57e4b56e33d5c22c565fd0118aa1aed6e2dce953cfc8094ccb1763b9576a95a58879604a929ebb57d3f142d52c45dca57e16e7f53c324ff5f53c6c26b572b29765cbb2af1b5f8ceb7a7f33)
(k 7 15 0x2fcb944c3567f394ac394adb1ede5f8c717f154e509ab86190e285774f15104b5dd3c9cd7cfe1fcde33a9c61b1c1b9764c6ae356be63afe365dc30eae1430920b594c52e5da36cb98ebf9985ba9c5ca2646e7ae917ea08bf6aa845dcbf439fc04b1)))))
(br 150
(k 7 16 0xad2dc92a949fa3ab89925da5c2d34f7a9ce9c8e18a88d98ef539e630d5342c72f4fccb4c58e439134ba564fd7e8d9cf0b0c7749ca73926558b4a56e9354bb4e4b1a72176f56a9cf3f13fa799a72d352e8d95b4ad254e53316f1b11ecb236e73954a1e32b23b1f394e18ac144ad1382a9a3862a97a63111922ed6e959964145bcaca3475d24ae22475cf09)
(br 75
(br 149
(k 6 16 0x2bf6310939839a3ebe65b1daf04763e1caf93cb1e4d9f11f8f109639e2659cf4f202bf1aa9c9bc9c97c84861a3d4e4246f2031911e5f2d56e7388633b3e30c8ca0a56c0448bc57f33)
(br 159
(k 7 16 0x90c15415bd291bc37d6c729e220aa51e303263018e894adcb129c50d6ebf3245fb553d7a8ad3559a405c25f23a4c4c98089ca960a14b1d7888f5f903404c939e1250dc2668dc808bf15b8ce2c8cb15aa406624c6733b2864653d53ce54d60a416169c9431070b7891d73b0c5b8c33c4d1314ab2d482addd26497f13)
(br 153
(k 6 14 0x43adca71971358c6a9d2234d55d99632d561aaf558913568b154a066290130d0940dce18684c1480c64f15ba3c5688ed050d16e469ab054660232dea4043f0e1236fecb1d88eba44eadd1144de2bf)
(br 161
(k 6 11 0x61aed032623c5152faae3c5199d9868f4846389ca3de285a0a504f14155f273775a60640c84b9d4541521abd3c989d208c53e065f21cbb7a88cc0cf1415220bf03414f13a63a70986bf)
(k 7 15 0x3d4506628f4845ce12a32f6b4a6262b2c23d67b791163919819214e4b4c0e9e505053c51131d7e65cec31e73132630b1e232d8e9e888dbe775b10998a0ab49ce7896e39ca0cc5459d93b9ca264151339e4285d5c78ca4536075f)))))
(br 82
(br 99
(k 7 15 0x10940c97a33012deb1c1440de29fa0a8da32849ca4887f0fef12849fc151980dcc7a8b625e8f2b5925c87f3c935508cb8c9ca2dc6932c78a360a58905326125052f23c8d42519416075f0bd808a323e068a98a8288f8da12e7)
(br 83
(k 7 15 0x13556c0505424cb09e16c8b20ce74784f39e5f0315f46935819ce1f96f1b05147882af4b0adda32853b2e4b52030921448a12e78d88311e4ed06bd334c9819fc458991ea78adc4fc8ed53f8739fe5ebb)
(k 7 14 0xf105f41cfc8288758ca34c68620c7f9d8b18b68993aab0fe9da3e89a0ca39fa5f030ab20c9fc15ea40c3fcfd637894180a5ebb11e0b68f55ccc8a9ea13fb996cbb4acc31875f8296b1b0be23cfe29a3e9f82748b24b1b5ea1258a3c23e072f47d3f519010d5809324050a849fd3f47c8fa1d4f2b5760e93f87f47c1447c0586e7)))
(br 138
(br 115
(k 5 9 0xe95491b868f15aa3ac317626b2f98a4a4460a86b344d603092570b)
(k 7 15 0x15684a3a64d0446846d0c5596ab7314e1a0bd42657f0b0a78dc351113254843cd55a2fc53a64d5214cb17e98a3a9aab5924fc8f519035b83d5095ba6a9c99651a874155c04e923a152bf1865f94655a3a8f152539f5670be5b9574380a3e629091572b405391015ccec5cc75d30505baf5312ec46ab5721d305619413251d18f437a8b95a9c22dcc717ac386856afc9fb1ca355c834ae163a622f1))
(br 152
(br 132
(k 5 10 0xc72068093d1d2f52d48db54cd18ec536d04355eb19202e7)
(br 136
(k 5 9 0xbd3346ac6e0272d053909ab360661a1ae717f19)
(br 134
(k 5 12 0x46c284ad1eab70feb7a9e366394da288f2fe66f1394999cb1911d4d5e2e7)
(k 7 19 0x2f5e9699299a508cda29aa4fe670114315636d5d454cc5fcfe06f505125ec714ebb2ac80adc97a8270afcc32d29d7a8f52fd6a4057a0a381dccc32ad9a1eab72373528c8eb1ccd858cd47626f106ac0572619425a99211b037a98a63b94475e23364a2b68a62a7a6a88d49499b5602e714674a5e3a54d7a9ab1911b0bb8dafda312564b1ce52dc53aad3511a4e99a5ebc53939e035f))))
(br 159
(br 81
(k 4 9 0x1433a43d4be27956afadc8f31c41496e7)
(br 85
(k 5 8 0x80adc6a88b1fe0250ae43548f53b34405ab0917ee9)
(br 115
(k 5 9 0xbb1722e54e12d771d0bb5cced4512582a329eb3422d7e5d9270914346e0ac3)
(br 91
(k 5 10 0x1b42257e7f23ac311c6716c61a9c8293b44c92a260690a0c89a0a1426fc390540509af9cabb)
(br 83
(k 6 11 0x5b1499dc6c64c0c5f1922d91a58a2c8091684a4cc33161fc118968b30dd24150930ce1a1afc928bb2e48dbd53924ce1809254be263a51b84d7c55c92a3c918998683)
(k 7 15 0x10b5696282805deb031ea3853289bc437a1474932895fa2c46d7e40cc53955a9307d245526a99a414bf5e8f5244e13349356844bc4be58a3c0fe895f91ec30475f87aafc8da851957c4b3545fab4b14783d532bf2275f354fe17f13419862d612bb))))))
(k 7 17 0x26629cbf20cc761c05190bf2ed865195a63bc42de0b3b1e228701829ca62a3eb926a26b5f256b731e36a0864b1e668c9caf52022a48fa5eb70bea7a9deb031eaa4a028698e4863309101789218c96a4cc6f8290184a3e85b3423e364350516ab7789d284b4478878aee76a190b97abe959ca4048b2be5f9ca51b1c53bd467998bf31e135b0bf4755f26b2f99a4ae7)))))))))))
(br 101
(br 121
(br 143
(k 5 10 0x101232ab99248d4e60a5f03444258cd2028ca1c8f29d5e232af23c4739ccd2d)
(br 153
(k 6 15 0x2bec70b2a186aa830111f3d08645957432832b285923d5d23d56a57c8ea8a7ad6cbb957438c90928b2b968f557e46af10139880d0ca0d9d5e2fa072f)
(br 129
(k 5 10 0xd6c728618eab21c8ba7a9cb725c464d68f1932f)
(k 7 24 0x5581562da94571fec18c92e9abf47fc86968a89325ca7d6d1596b0ec72337f1ac098fda592180ad68a92e89dbcbda972f29e7fa5e80d5c56ca7a792f232d4c914ba7af64792e0e61f48d3b8a14385f2ad2e18d1f4b3f480a46179562d5d218e8757ad92d202509ff4b55d231674069653e468992322c97aba5e57b79151ea22d09a584652ede234a1298972305740a5d4eaf))))
(br 127
(br 149
(k 5 12 0x1ccf54995e6794ea7c6c1eb4b4b50949b1c8319e61b7d13)
(k 7 18 0xa1c6444e5a8da42506529893d52ca1c650544d2d8e91b4ec5fcc51348602e908cbf457b24b546d05093a5a272d4ed4a53c476074b2bd05232a7cb49aced9e50d1b4b6629092180bd49697e52d1b50d031eb29649199c91b80b84808a1ca5354e6960c9a5bd65a82c54649162acbfaba0a30c40642df126a1b1e96a78b9b7e775b143518c196a0640dc31f))
(br 100
(br 122
(br 141
(k 4 6 0x14b18b234ac52a46998a9a1abc8a8a721e46bf)
(br 129
(k 5 9 0x98afc67d2c33a2643d0c99dbc4096f33d574f143a5cbd5f15ad5)
(k 7 17 0x4b53b05f4996f51a76918ab50d9f4b0be871fa8690a8091ebf2829a8918bc8cc2454c5525a5ad697923958738592333c56e134b4150ba18a93f626af13b08fbfb0c8ec4d2e4394b45a465fd3b52d5b12d772334344d236781da5c4b952732ad7e1ace50ad99d2352e0272a5284a0a86d9d0b0434b91267a2aa59458295651d0c4b99f13578144b6af44c5324c57b0c851ce5733)))
(br 128
(k 6 18 0xa2b0c4eab489204af8afa958799abc4ace1a2a4abf29c2be6a9da26a794e62ad36f27684a3aab26b0d277152bf1b30470b3c2be372329a67c64d5)
(k 7 17 0x17e559ab194bc89c94c514e678d65e5435798a48d09475be234c312f0942cb13546aced158695b4ec425bf0d9589d96191a562b61adf1bf333054f89a9228a95a3a9da1a8aaf6df3044754b4b29e4a37c33e6713526068d8a10e6ad30c7d11d67c6c48d5e678911952b46a168ac344cd5a81c4dc2fd)))
(br 90
(br 116
(k 6 10 0x2e482c4d3b226af29d4f12152896abc86cccb92fe0a2fcd52ac55a9d132e60619e36e5133579be24e372b)
(k 7 18 0x2630923ab0a87194452514f13182b921a1ab1911b0546c98c0d0b7290b4e4ce2fd06217192130d44d154c50346e3aed15ead21a8dcac85a0adf0a6a06525295292a628c91a9692986941859338985940cc54c489943a5ca4579beb914382c6c6899e98a370d8e894b3cbf12981c7481b7d0648d314b4a591da0c0c8ea83130afa0c2d5a50c50e1239d2d31055d0d5f3325a94b7c82c6e56f5))
(br 150
(br 86
(k 6 16 0x12f234ab464bf2464b8a137e269e9a246c93958b192a3237d8afd4c51f1be25dc26089772a62246f55892b6aa7297c35151be12f337aa3641a3f0b1c311)
(k 7 21 0x14b2bc25e661570d6fa165b92621aaf67905a7a76f515e998c7a5a7656d334edbefd13363a3e6788d42dbeed1eb1b2660a94b99ef54aca144cd529719494c57e94b86919316228a82bd868999ee9384a5829057687ab1d1b85b9431d2e25733226c7cf8add2d2b2f713a793353d2b679454ac99c65be4ae368a8f5978a34ce3e42e631d22661a3a276a522723226cf4a51d385fa33c937692f85a3f39))
(br 145
(br 149
(k 5 11 0x83109a5915539429c95b7eb0e8fabc29e83a5b1c7e986df)
(br 111
(k 5 12 0x11944d214547ec351b4c5034951f20a9288b89a3e98ce509)
(br 156
(k 5 8 0xa7276cf30c2870172a8a515daaf206468c7749a2949db1f1fb13)
(br 86
(k 6 13 0x57c35254a4578a51faaf80a4a2be1ae523646d7e2668d57bd47ebb4378a725d7e63c0c80a06cf146868fd7698e3d60688a4ab117e468e176c7c7e8fd63afe708b713)
(k 7 15 0x431bc571ad7f4cc40c62c6c9d3855731cb7a7a9c46d3329d8b56d164186190c53c0c86ccd2e1d35b63afc5291a26b57454ab2871b067b3ccdea2b6454fd80a0a89a1a92d5c50e0256e1a8ca4a88b0682d2c809fb3372abc7aa6640e6289962cf1466390910eaf44d4516f037290370c7c86a3292a066793146a26ed)))))
(br 140
(br 152
(k 5 17 0x23a45a8233a8a42e56f53a57148513394c11cb094e51119e545cab7a3e63d6f9999b03)
(br 129
(k 5 10 0x53ed2475823852923b134259ee519edf133478a516256b3e86a098af52529aa728fd3460a72e9)
(br 96
(k 5 13 0x133294476664a6de3a69661bf4b94252142c4694b0137ce1)
(br 166
(k 4 10 0x16f2566f97b94a7ab7bf4ed2b47ece521)
(br 103
(k 5 10 0x161514fd475292e42bdca84a5e588e52971d7a8939594385ccc2a31d7ea422e6028591d82a12df)
(br 82
(k 6 14 0x89b1ca342c30cb74b9463d4e563a3c1eb430aba1ddd7b4eca2dbc8492f5b99850dcb013b5733a56f28cb7a8b09a590b90abca5a662b6a72ddeb2f0e582a0241a171f)
(k 7 17 0xc70f557c04579da476962bedefd44433c147e95a82b7d0b29e8e9da33b0e8995b9d95e9eade475010ad24457cadea4bce98e9c35b9985060282ccc7ecac80b858d4768a23aed3d4c55be1211d94a774b44d6f18b092bdca404fd9c882c064297)))))))
(br 130
(br 118
(k 4 9 0x99c3492ce4f54ec2fd1a5396ecda2685a872b)
(br 122
(k 6 19 0xa7c74bf57d6f58452cf57f435454d4315be23d8e5c9012954d578755fa1b3333ca699f035c4a79be67a832127a9aa0d090c79999e14b338da1b2b)
(br 111
(k 5 10 0x1252728695189857d05152fc759d90d46e3a84ba4e1)
(k 7 20 0xc33a474ceccd2031d424448e9a198a9ca9267ccc9994b9d92e2862a6721bd6ee98e8e58498a4ed099acf457857ba6662be36266e963cac475d24b99e66c34a58809aaaf33d7d99889a2872ccd8f1f11d52b448e8c125cc7998c1a297e67a131310963a0c5f99f250c3a28a59d99f212262e4c319f13729a3031aa4251331c33e273918e8dc74a5a372b74bf48a94a42d9e4b88dc95fa33e06e1))))
(br 156
(k 4 9 0x2bdcb01485114551d37c95a26fd)
(br 160
(br 80
(k 5 16 0x4c5cb01304d1207251cb094a4cd14a5fbf51311adf3150b0977eb8521)
(k 7 20 0xf52fd3328c3d57f032071f44d1137c558a540d6e8dba47aa5c52852c05ca8a98e6f99a9084ba3b3353d2f5145fcc53b4ac72c552110352c4dea8d26252a3e4cdd2899be66a42a926a8ea226a87a9ac56dea94afc6fcac54ba5134b872a5cf53369a5888e9017a92a958a392a26af184c729cad52899c047aafd2546e2afd0be47a268aa3ec50bf74b0480a3a23b037a9030b15a4cd2b44dfa25deae1))
(k 7 15 0x8a92ef5384948c33d5335b4d55163afd2864a5fa3cab5110f58e9868aa23250f5728f58ec347e861a5d03454cf9aa3690849b94f5978e59d82f5147eb84df3d44592f6799c04424e981a1a888a9384cf20cdf80c7c235ca709be0e561a5c49b1cdf7e8b97699f2b)))))))))))
(br 95
(br 103
(br 137
(k 5 12 0x478c73f053a1892bd67ebb0bb969fc7aa3a50dfa888fd5896eb98e576a5f031da7e8537fb4d23)
(br 133
(k 5 10 0x1faf12125cba4a7c6c385e3431064fd2e978bef505696e4b15a5f7a9828d94353dfb030bf33)
(br 141
(k 6 16 0xf14042dba4ff0abc744063b4b4fc8ed3ca7cbee6c9976931257e893809ca53e0a84a963c486059ff630e546c8c78880d3da6279ff2b4cc435e291a62729c224dfa888e57fd0d03)
(br 151
(k 5 9 0x4cc8cc24912868ca4afd1434b963998bef5177012021d501324c591ea7d2dea8488f8f9a703)
(br 70
(k 6 11 0x414a1bfc9909e4b8a2c0c82d0d0d5bbd455a66275a64792e50c47a5c8305d3b7fba48e9434cd2d7a874d0dca4ce323d61a809dafd21a48d2d7ea02e1)
(br 142
(k 7 21 0x5b9512868faddea5355a7fc0cc14ac99ba44fd35345ea9991292bf494b848fc2474982495fab996e70c0478858bf5ea60b248f8fd92a4295a8a80c1499c3420e7e1e325252fd306064ee671929e9da1a848be7f8e623c8cace8b9994c3fdd253d197ecb4729e2769c22de4a7e9fe5cca6d3)
(k 6 10 0x22c9583ba2c7fa5cbba18ac498e625e668f34c32666531c2464e97f96e4b519495fa424ff1437eaec3fdfb3317dea0de7e0239293d53c99c65fa919635bbd6063f5a2b1)))))))
(br 145
(br 149
(k 6 10 0x84a5c515faaf12e539c23f0fda595e73987430749fca762da655adc6a96255c20ec65796f0930ce144dfadf)
(br 118
(k 6 14 0x44c37deb032267a8a14650d6f8d51156f983094951118305226fd1fac7a19134baec7aa1ab99be84d8c2c61a465fa82a06e5)
(br 161
(k 7 17 0x89a321acbb2eb5b7a8c92ec86c955b5051370bf4bfa1a689729dc54adc851f22652d1b27e8daecb77a9c3092271116e2530d1774b0573f7e87f436368fb947095b7aa428a9cb051721171b72a6263ba484a32e7)
(br 141
(k 6 16 0xe93d42990135901a09035cc5352d16142731ea6b5b85c8d57a9ad567f30ca5abc578feaf87f9f86b2be0c61a7a404fd57dea046f51017a94ee6a721a3d53d544d6bb1eadf39d33)
(br 111
(k 6 15 0x2122ed417a9c31955d731797ac949ec3431dfa2ed5a86c4cadcc4425155da4a99c7c8fc0c81b9c7a90d56a4ae9)
(br 91
(k 6 12 0xf53a430d09809c2385fa89b4c2793124ae527e9da630102cc33f887404c38fc0c808831af0661a26972235b0e580a0733)
(br 171
(br 41
(k 5 10 0x2cf0d44cd115e454e55ca62898fd70987011cb0517f99856bf55ef5)
(k 7 17 0xfdaa3555a509530116247e6a728ab1014b9873544c89d7c4c8bb628fdaaf50bb2bd3f1ab0140d1512915c94ab435ea4fe26fd262819254c50d728ea31e3e538618fe022e7035690341ba46886acd4c58090184a1a0ad0d7ea26e71ea4050d44dfae113573b048f857976f518ee9202e7ad828bd4e7898c740c7aabce7b9873aed0617))
(k 3 5 0x7ecfd33324e7))))))))
(br 75
(br 127
(k 7 16 0x53ce90c31f815ba4e110115bd531998d59d9a63d606868f13941fbf4c189d5d734ac24c564543fb1874bf44a5d2e518d1fbd472cac7ac56964c4a494b8e8f14896a56982e9226e123af5998b129ca6c75151d2d581d0c5790635ab63981ace6618aee94350350cf544e6620cb12bd768f)
(br 91
(k 7 16 0x4ac4ed2b699ea6f90561a7e526065cd5753e264af067f2861bef1584ed2b52923e267493f7e8e695895906fda5d6c9495a7e85a652836ac8d30d2d7aa1a4fe26979315060230e570b23a3f6b6a18c39588098e2733)
(br 71
(k 7 16 0x20c6b394f13b44185b1ad22b11ca29ef541ab62462699aa4159528b15a9d06629ea94191a5da127d284569164fcb66f9522f4991fab141b842ed16af2e62b62641a8623435ab49dac5c2509334355e632b61922bd4b25c2cee728af274ae1e32b0ea429ca80912571d35b12cc63f8f53a50d41b0c2e75b7ea0a579da41676789ea8189dbd7062b607d8d0306cd64745891a3a8c6e9186f13b480bd66673)
(br 111
(br 149
(k 5 11 0x14110d405864355e9d90d89a22f14241cd862be3a0e6c3848c389bf4ed)
(k 7 16 0x24d5b2871d11d78c351515a8e94389c2c3d5e29ec15112868992241c0c86b25091aa5686d2746a98ead06523aa446abdea70a1b011c23153d21319648e14f50d4644ea1b33809911e3134563afd18a20d5a17d314f50d8e90930e02e905a5ea6b3041c4e12360274a635b99ae6202f540e76419cc7a8f189a7a39a76819194343ec4e3aed))
(br 151
(k 7 16 0x3f40fd227a83c6036314f433f53f5782bd8cbe9328615c0fdeb632f88098e763b4f557ccc0fdfa76a823f5e231dea988f528ac59fc4c435fa3f626629a22642b61a3f355e22bd094cdd2d31321dcf11f9332666327e5b12c771db0c3d6963f626a1a178b2963d4a5c050d2027f1aec63a4d5618a5bf5a60f57e8788fe035b1aa6b999cc3d4762468618c938997703)
(br 161
(k 7 23 0x99bd44cdeb1357d4b4543c47f0d15f091137a906e121ae52af113444a54f2244a61ae1a595ec9abe64de20fd8e30e7e07f4b8e90d688f54fe3289886bd478c4d3f57c44c666655d3395bf4a49e230cfe34abe9887184869a09338c83598efd1fc694c54ead906e90d1789ea72c143f5765a55ba5a178b316535aa82a2a44dfa68a22465ca245d3031d2c1)
(k 7 20 0x4ed6756c89a3b330af99cac475d363083a7d2c74ace89ab70b0ad8fdea88973868c35ce0228afd525314b511424c33148eb4457986e93b6563d47a9acc302b7aa3a3d5e2768f170a221ead59e90198d6c1f9fa7892a76cae663a67e434e50e6f5344e19d8fd404e538582434ad87e99bf53f62d311dac1898e94cc7ec4e0757)))))))
(br 122
(br 138
(k 7 14 0x2072f46ca1c9446962ad2ce92a76265612b521a193350d3b385012172547874c9470ac290d0c3f95f1f979250e194d0c734348d4be360770346d6f4b1257e82ed0d312873385894984bfb265e618c98091f50e3a2b51d405255cbc470943405be7fa169290b50d5a5fcb3c947fcf5437e8ad29c81b7d6f41125859be17e368f95b999863a5ca8e9ff2d)
(br 152
(k 7 19 0x24a5a55a7496e5ecb7a08a1946330356c5b8be92878a2d5a6a903a298e5dc2c2b606ff57d0d18e144736a87f945d2405bf3318e819bf090a258c4d6077357c9fa4c533549ad0d3330de31b2d23688d50ce1a09624fd338ccec40e6a8496a589c3210be85a4b2d0beed)
(br 141
(k 5 8 0x53c4969f0326a2bd4f8eabe934bc3c63ac32ff33)
(br 91
(k 4 7 0x1062d5166fc749911e47e06ad23ee5)
(k 7 15 0x63ab492aec40626df52cc308b979be4eca8a6692a7b13479197484eb54ad2649ac94df8f8bb28443ab58a5d0ae64929b48af8ca0b4334e26453b5445b7e2644cdf99ac61fe86471ca5d9432142664abb89ac613cbb35447a2ca74f6063f4ad418af618fd4a4c749d3c1e28f202df508c35c847b7d524a4f13248b2e52f568ad21d014c92962b842edbe37d5a749cab5)))))
(br 127
(br 138
(k 5 16 0x579c263a3b0130d63354f134d1b40d431830d344fd)
(k 7 16 0x234a6b5480ab486bf50323ed31aa4ae2623e022be3ef12b6475093c4fd63847d2cf114f05256b5578e581ba4394396b6e9aba33210af88b8480c6c368be8d8c755d1b40d2d749038c869b546acd46ad152d7894346dc33121a159579898e81a824066a41423e6690a125acd503748a8ba63611684a06e947e862ecab40c24d8ee962838a92e97e8718c9a6254c5177134ad1926743226fd46dc2c1))
(br 152
(br 150
(k 4 8 0x37d09495152568a8e186bc4c53a4e5)
(br 112
(k 4 12 0x4cd4586a3ef121b19504c5444e514156c04c1)
(br 118
(k 6 14 0x1331a6439cf133451f3a45dc6497d7d151732b11ee51767386d8c9d3090f12d53534e268c8e6748f186a2b1d)
(k 7 16 0x13388b9d1f0be8aab2bba6a23715a0982355331567340ca90b98190389cbc5cc44b9c94c37391d314c3435bf013449aa7a4a63aa6c64728c32b682629331aa88da5031aa84986e7212729096aa6741808e58cba45b869b5535809a28ca06868bd2dd032d5860d380b5456c950d8984362abd225252845ea74952d572f1))))
(br 138
(br 112
(k 5 13 0xed1fa78ac478ae47ea9c78cecb74f52d3941ad525396e698af2ddcb01314b5)
(br 126
(k 5 9 0x47c0495c34d31e22be02548bd68b0d03202e93b41e3694a65608d74cae923a6871d)
(k 7 18 0x4b26b053b4f12d4ad13b829925d8e9819e31f1815c4ad48511749a264a8b3d0e63c457a365ba86e9186c582cac5e8e93c48324d0316ed339d1b9d8ba3549a96ee5172e937e122b4569d335644b7236d38e91d15ae7a285d5ed8b011ca9593514b9ab9cd3314e52de02968e92b474b4cb721ce714ec378c3452478a134374af673a8a30ced86c2c8097251606629ce85857c058725)))
(br 96
(br 112
(k 5 17 0xed0a2a6a92ab458a549925aaf7ec34b91db09414b747cb531519)
(br 126
(k 6 10 0x2027313d0d344ed1338094b415d2629db09094cadd215f5b2ff3334e3215e732ee023b64b1d40c46576589222ae06808a7aeddb13)
(k 7 19 0x4963a4b6264ce568dc14c911d82c24ad1aa235055c8354e644ccd3f1655e236122863a929255689162c04628b923b1b544b753c5ccb46137c4893a20d6e3691d5090f09314b516aaf82a0694962e915e898b92bdd20e7454342be6648a1b1326ab92dd1b808ad08f55c4d4d23f1d81962e515a7491321e0695a222e60a2ec9aba61208ecd441cacb734d7b848bf4b57d052b4e54961aed)))
(br 166
(k 7 19 0x4754f213194ed2527684c048e83556e5496a888d5649a2c32b5e24067623a8295b5abc55e206c3474c9315ca465011a274c74d34f5fa1aa4eba4bb51495215212d469a0286b96124142de0a88bc57289133394abb4c858093352e7e5d921858896f8dfa1a32212891f51d81a5b1f12b5c9ca84976ed)
(br 134
(k 0 0 0x0)
(br 159
(br 47
(k 7 17 0x1aaf11db054452f28657bf423b33a1c0c3c5fa4760688a6a82a929e8fd7088ca3a89415da72c4c7ea26c514f818a1bf4adbc626464c982a223858b25142d115e7290e46dc23f58a5cc04a7912405035c853c7586e9)
(br 112
(k 5 9 0x112ed1e3053951b23309143b092563bf48d89a9b7168fc04c5)
(br 97
(k 5 7 0x23ae908f44b95132322d5058ea2264bc424b1d748f1899aafd)
(br 137
(k 6 14 0x63dec8ea668911d80a5e4763288a42414b92bd1121cc9928fd96bc48ca3a7e9194751282a12ed0bb04f44a3a48aee8f1272f8c8fe056898291f6988529a5ae5)
(k 7 14 0x4644d607011e30b4a52d1e276a249308ca7b0331dca415921ab354853347e02768e75dc24465ca76d14729e2769192bb014b6124d6073b0897491f089818ed84a5e82c6444c0453e02e95c9fa15a5d1d31f29f0110574cf4809e2749017ea5e999268948c748c88ca24a1ba60a24e164746fc648dc94d37e8e52248fccc938097350de2af)))))
(k 7 12 0x1579accc6ad14e1145889d2e511999899abe3a3190646463a66f125e92b7c43bb62611f4562c5d5e31370bf472c846a8bb1cec7176af2c6df7e92b76c243c6ae1ab570fdabaee6644cfd23f096fc14a5925515bec58bdc4d8f0b))))))))))))
(br 83
(br 149
(br 141
(k 7 19 0x2aca50d521423a7261a94d3808ff99a52f10f180c5450457e9af180a6a94a225aa133111252b9479a62c52024060a7e94b1faf1187052d54a52d8a1acf12d62a454afbc662f51e2455ea82a9e1e35f98c3482a1a7abb42e4ce5795a639cacf0a8bc505af99e7fa8257cf5b1bac3ae1ae7)
(br 117
(k 6 11 0x47c9492c4447a4a4cd8a8aa8b051a2ff10d62951889a250c2499a128abd43161288a2a7aa4a8995ef307f34ebe3d59eb7)
(br 153
(k 6 13 0x355771261ea6317c7944cf34b8c35da3c17da71f08928ae7434e1809a2232fd7a8d357cb579abca8880bc4c54158e15b012a2f5444648c97abcd2e505052e55eff1e2cf)
(br 127
(k 5 10 0x272a1a22f156c5dbf50915e478f5202f34b8c35dd2ca5b3d31)
(br 177
(k 7 15 0x61b946abd4ed12e35878a3d063d52691b1c7e9ce4bde276b4c2023f12e8f10d86bb1ea69b3c3542b5122b48f529258abc4cf2af234460270945465ca15af1688e734ce550519276a556cabc8dfa454fd48deaaf)
(br 165
(k 7 16 0x1433ccabaee97b4c419a6c70f54b81f3f957639a639c18d1e970fec734e5e3963e3f56ec30b73f88f3ccd34b88fb0d8e5f11e34c50d5a295aa6791f0117ab9445e24560a708e7415ca8486ab0dea14309445e6af)
(k 7 16 0x2d243789ca768af7998a9720c44f26e71e63158e1daff232ac63d7d730b99c8d58296e9784b7998a30cc5277234a4e1295fa15ef38499e76b4c7e9010d380bf49db9ce13d6d2989053f5135aebe28aaf2dc3b47e461eac306391abe2abb)))))))
(br 161
(br 145
(k 7 17 0xe940452ca3808b95d9da7f4e4e72029c8f1639575dc7c125a7c0456c351144de2849c276845c05faaf23f7f20258b3c78889ba5fa90a1264889b553d4548ac24e7386033f24a9c90d98a229aa2a9494f3f53b4c50974939768af73c6c3f884d2cfd57afe8f9a2f3)
(br 100
(k 7 18 0x70c0c4bbf4a50fef339d051334febe41a96679fe288ad19e0fea533cff3ba369f935b088355a274f24a9a8993895a4d51a2b6427ea25e223443a9f0911ee147c63bfd131154babde69d84b95e496d281a945163b3f25e47cc5cf011ce1ac99a36a5a2af13fd3b39e030d)
(br 121
(k 7 17 0x1d3030e98199c1d2ff2398a1d2ff558e92791947b1ca7aec63cbca587fc0d567f10117b197f9623c4fe9794b259c223d765a89168a5c528e925dfe2590e8355c2a2ab81abe17e671f1014b9426396a8f972af2bf13)
(br 112
(k 5 9 0x39441c35155cc465cac511a3953382a4a8ea5e98c04fd)
(br 118
(k 5 11 0x39c46e6267c342ede3133a5191e289bf4e529674c24749a305)
(br 115
(k 7 14 0xd1314cd2451d14a6292568ab70520612ec374bf474c2481b9497aec619772067f14b29926af5285c90e7f1aa51abc5f0dac54e67e206c52e4a31353faec5ec2451b0c84cce630114b4ba128090957e628dc344bcaf998a581c4c202bb9f93f99a76898bf1f)
(br 114
(k 7 19 0x3fa9452bfcc549484972b530d131335a489a8b3f33e024a5d29888f17d4129f1f4eccf81a1b19186748e98fa264a8d59994230e322968a4759e559335b8d530d762956a202c38da064ce1a224e94357305)
(br 126
(k 6 17 0x9a9ac9ace53315e894545ea16027f84bc748e986b4ce489455d227f39898cd30d134961af12029c842c752f23b2574c64187397497705272a7a5ec51573b)
(br 132
(k 3 5 0xa5c14224ff01454b5)
(br 127
(k 6 13 0x4d4d126a94cfc9c8e994d8c15b1d202d5788ba5a830dd3012d53982ccc82c0c5aa06c52724049fa0305475d31b05ca26031511b0d)
(br 130
(k 6 13 0x4e46a8c33364aac9599ca6a89a67012d45c99e4bc348d8cd4764ad123614b016190655d332731b8e93389a7653e06e9)
(k 7 17 0x1354fd2f207014544950e7492f2f4a79122fb4f98ad2d5254485aa25f4b8ed1452ce415ed12554a156cd2bdaa355024c8a5a95864759f2511d31daa474c35ecd60215b590fa31d5a5492a68a262a4fca2c052f5a4993a4d51ab5f27f2589a22f1145132a7d353926a8ecc4246669717261c548eb3de30d))))))))))))
(br 173
(br 100
(br 144
(k 0 0 0x0)
(br 115
(k 1 1 0xc3)
(br 134
(k 6 15 0x246af857cccc7253572c74b2673b7e94d0c328d2e8ad2c99ced1397bd48f1eaff13397bc50544525)
(k 7 20 0x39498a26f3475250e58cbf48b41431c286df29151b79c335494979ad3b2ce50b17231296aa46c5296ab7e84b91252a96678af91a7afd2acc79989fc4ca0c8ca4ccc474d4a3789338f93d3162a2466715ef318e79cbc32a64a798a89a46d528c295ab1f84923266f39891f475194a54b2969ea9ef37f88ccce0af5))))
(br 130
(k 7 15 0x3d489837ccd237aa2a789ce3d61ad54d442573111d661a2691c9489bf42a3336aa8a78a2a689c28489e98a5be3286ccc84a7f3b74874c4dfa5f45467ef11e2fd9293390c7422663cd49dc7c9ea964654663ccc38a5dd2232e986a42e5)
(br 115
(k 4 9 0xe9b1cd55f464749d7092a4c51332ed8afd)
(br 145
(k 6 16 0x2ede2749db0d19e4cec66198e2b55e3f9631637a9fcaf5dbf52116f1faa333dea7495e708a6abc241fd7678a2a74abe11a222f92e63a668f8d557bcc046bbb78ad282f3ab96f13)
(br 120
(k 7 15 0x1250a151976f523ae91eb332bc16992cfd2913f7accd458e93fb8c4d31048cbc97c74eb5151fa592f53666898ebaf8a6ccee30d0fd4c6663a63ea7a96ff09aae61a7ec4499a624ba26889da929fa8aa5ef3)
(br 140
(k 7 14 0x4cce53cc768eb395aa70a3a1eae535417c75d24bcb909763ba443b15e63cd1d68c247494d8494d978e97696ea2c3472c44bcace204d5449065591d67a7e4a4ab25e9db1c47b0dd214af517ae53ccbb0c58a688e54a61afd22252c62bcce18488eba67e7a9297ea26ff176729e63a52f15e97bce12688bfba4c338498bcdff21)
(k 6 11 0x3cc79899b15fe63ba479c4c485e61e67f84933898c58abd47ac9475adc999d24fe4a4ce26fd062bcc5eba4d5476121a289bcce188872ba4689d289bcd6315e4bd2d6b7f9da2dca33fe1ab5)))))))
(br 137
(br 121
(k 5 8 0xa2c8c426462965e299312df23396aebb29e55e4698a42b5b1c57a3eeb)
(br 145
(k 6 11 0x23f3f4953d4c4eb5e47aced6715a7e8fd6490d3f6022fb054952947e73571d61eb3d283019face202d38f99e4069eb7)
(br 117
(k 6 12 0x41c0d090c529874c155e282f5424e78f909af9396791d5bccc78a0a99abe8487aaed39474e92bc4960a84b14cf478b9aad8357d6e475a73f)
(br 103
(k 6 12 0x25dfa396063d6668f1cb6b08f4bcbc97972d30e969adc72ad411efd7a9a6c911a80a4a40e3a4756f05)
(br 152
(k 6 13 0x3a50350474c64d1324404e94653381b9ce127eed25e5b9259c945479924ca66748d547602f11d2729db0920278c34749e2ff)
(br 159
(k 7 17 0xe9484afc4539307251113d4d5474c94249ea0afd9a90546482c053d326723a5e22bef158482cf64a33a62bf4b09cae9446668f0b9c96a2b0a7a84a02506421e36d58667570d62f7511eb614f47aae4d58ca0654533a098b5cde218afd325a72f2723f5398eabe2ae42979015ee66b720640505789c264a42849571e37366dea7691d355cb1f)
(k 7 17 0x1392227e9cb013d44bd867a93a6896ae92de6994f81b1e53e4a5d8fd169a7c950142545aba520fd78a5c769fad311c84a02e72e6f59785dda6be40e422936f2036931caf9ce5bd5f4ba0663a3c809d2af998b7cccbbd7d672ed3b7f9032ed6b2bf2f23e3ea52f62be8f99a3e69a4a5da0629e9729f6b57c2be323a6bea89a65bd5f4bcced38525eb7)))))))
(br 179
(br 143
(k 7 15 0xa33f9e7032e6505d66192519a848af8ad05352233991d5c416af6b2735f212729039ca4a15f3d34e2a15eab8fe73cf481ce4d375909948c94e6464e59f4b0c597cc381cbc418eb91b06a2880c54bdc24af3ad2f69cec8aa4616dd6276d3222eb338eb2aeae20b153accf1eb2352d5e39d8733)
(k 7 12 0x8f1fa9c88f92da49a876c58ff419a6cf119729da2b5ea8e9fa2a3315dd4d929415ccb9b9cd397c0c4c5198199e579394d52f6996fb988eb3e973b15e34d57528d3bb88798bcc5466a15e69d5c418a74b2035d1e694cf4abcedfa14ca33a5112ec3fadcab95ef384883106a32ac37bce0723))
(br 185
(br 143
(br 121
(k 5 10 0x20609f037597b57d5c5f34c1e3315054d5bc27c8e074f4bcff)
(br 127
(k 4 8 0x3ac3ad474b2974f3c4c340d5f)
(k 7 16 0x6316c1d9fd77112a32baa697d7f2aec314641883504d3928a3749874f0f1a7cbc9f99c2944e2255e3d4be395da9c88329e6aa8c47b1cd32be7e31ca9146af25ed38a8a320d9f4b27a34456c6441a4b4b30e0688bad5f0f5ae884a8c61c0c9cbaeae4e6be0e981a8e9e1eb035bc8c0a39fb945f385213b4c982873cfc2dd72d338469abe024144167ea37a851cfe46585d73b)))
(br 145
(k 6 13 0x31c21e06848e9b18cfab9039f8fd3a4fea357c40546b709ec06a242494bd5fa5babf1b18e2af412c606506362a31b9ebcc7eabe68a32af)
(br 121
(k 5 11 0x13d5bc5de4a7a9c27fa1294919978d59aa947888f2027a97c8781a2223303848f140dff31)
(br 141
(k 6 9 0x414425053f67a4764ae91ca1cab9699a27e8b72e4a578c0498b249fa6232505499254bc78cc4c51bd46f5)
(k 7 16 0x1690d70304b06f4bba411906c59faf23a59e5046497263a247f9e297262cf8193f4a6c6a30f1465fab5a0a688a37493d889199c867ca5119293d4e4ed1355693172a7250916e90f18e98a74c96068f126187018191e69a529ecbc579a6404e91068f106a39f94c4585f518a367adc4044266267a8cab24e7e4fd014b95e20b3f384d13b4a5c246abf52f6987ebd52f6388f3f5ff3b)))))
(br 167
(br 121
(k 7 14 0x2acaf8e9699178b1d25320c638f118f1955880ce468ca52f4d696212e96987f41a94b5a9b1f11d80869c6c80d8d577899710135d8ce1a086b2a2bcc6ebe1a7038c8d3bd855c6ca655cc757d073118e425761eb418194618afd2826a8f598c24f144484ba45dc0cb13f8504d7033f427bd4a32f8929eb038f95f23)
(br 145
(k 7 18 0x13f3f4172d3444ed39c4f10169abccf1a6433585d9fc8fc0d0639d162b443602fd484a757157809fa9f8fd6287ebd48f8fe6792c8fa1d06a3125989294f494a7afd2535f7a90d3d5db1b05dc24ab4958b2b5210d71b7a83d6630143511788f182adc8d8c513a61482cf67e73ae445a06a503c94cfe73a3ec3186c725e0240c51ae55ae9)
(br 141
(k 7 14 0x262277050d703424f14c5d23a4f115a72cc472b3e024c4ed24b054ee1a3a58ad30f52998b9f9013a5a3425a627e3b819460ed9eb1a1b4b0fe628d11d278ae50952c81a95a6506c6ab101698d3499da1e2d3359475f)
(br 157
(k 6 16 0x1af418e798ad26bd9ea68e13d4c54b8be3f746a32ac4c6727a9012acc792835dfdd22d65f03098ae4b7809a26794a2e505485d27090135612639097690986886c952f7ea06d3)
(br 177
(k 5 9 0x2c420c7f570d68c9194c51d4b98673a3c34cd72f092bd5291eac541a1a74a5f4b)
(k 7 19 0xe710e4c492c747fac6d63f11db591d4d531106b14fe324c682828bd88f066184f25dce8f0975ecc5419869f8bea31ea08d7b739a68fcbc34d9e062aae0612d868f0772f64c5dadf160cf47c0cd55dc7f2ed9314ac334c2c59ea326a51a32b0a429c9da88a5c3f5e2d1146c5146b7418c34bc284e95186d6190169cfc1873f92a5e84a52bcda4a64be1b4b))))))
(br 121
(k 6 13 0x819a634d5ebdccc8084ebd4d5456ae57c8d8b247192baff0eb999fe5195ec5af641d7c8caaf6b2072f)
(br 151
(k 4 7 0x29abc4ce973b34d8b101649ce989a6c30d703)
(br 157
(k 7 13 0x4047aba4cd4553156539494759ce1cf93419414649cb9ce13b4eb698eb3b4e954539918e707f69c8c8fc5dbc1d68330641cfd4d1128a9d67fdbc5f33d4620cbb4e5335b923c5b474b1cea58e752d06c5b476b)
(br 153
(k 6 13 0xff21ceb0cf7f15651d5c4fd76698beb59c2464d348d5e192af2f44316cab43909444f575862dadfe5317fb795f39d1e23e7e48c6f152af31c86a02d340cabab9032bed66b10eb7)
(k 7 17 0xaf5fc3a6ee75a8c7aa029890184d5c618f55d8ce2f9a6c5add3920a84a029cd7c51884bac619453d646759776f1e3830879187f618afc1d5ca64552313d51a7e9cbac75b0d0620ac3c598320ccf20a84b0d1e41420d768720a74b0d395bd2c9c98667bfc21d06107571d2abadc7aa8e462ac33d06eb1a2873fcc3a5c0c8ea32829627f90311d81bac4e6beffa595f6b))))))))))))
(br 137
(br 103
(br 145
(k 5 12 0x4048fae6b7cfd494ad671dcb7d6d4f313431ca176df7a9d6b1)
(br 100
(k 4 9 0xfd4cd43287035690af5414d3)
(br 105
(k 4 9 0xe50b12acb77ea0275a0ae914f829fe97a06b9)
(br 130
(k 5 10 0x14347496a6a2668d42e721833f50e3ae90eb7497676a22b91da3f63ad11d32b1cb01)
(br 90
(k 4 13 0x5da5697956a190a4cbd4a1bfd390f303424e5)
(br 85
(k 5 11 0x7e98e84ba4bb2e4639faf528672c0c3d6328fa72eb1eb0d1eb01)
(k 7 17 0x37c5da568ea5ef542d0919b37a9e1ea3d51ac73361bdea285729792abb479a23d4d13a4b950c639d7732bd264fc5d8bb9fe1c5cadd73344e90ad7a9d23a56e49b1c31c8d5698285a56df172eb41c64548c717196a4249bd44fd1eff25a7accc97baced568771fa96ba4835cd2a0eb969bea1a6649bd472c2474bfd42266fd5d894ab6063fc4e8f586a732d68837d8e7fab4813460297)))))))
(br 71
(br 117
(k 6 8 0x3d48cab423906b90532be63378f34badc9c976799ea3faac5da1a3a4f53255618d2eaf18a57a12859929792ee7)
(br 122
(k 7 19 0x25c42d2e99972c72ac830b96f9925b85696d8e4d49da56a1bf496a86b725a58b7cf341499ba52f691195696f119448acdecb78750d4f2ba4d6a20cc638fdcc2c48d38458aa4c5116a53ccd63f943858f35da5c2d95a2ed2e83638569b5fe294629d29757ce5384892ecb961892aed2f25f0b1771f5b8b71e23c5925d9da5b06b64976619d2972e55f3f)
(br 92
(k 7 12 0xc74b456bc42de0a8c95ac114241a943c48e8915a639425893a828c75b9bc294df158b79bf0113d094166676884cc4e527463b048324e06e7071458713ccf121cb1235fe06730a9e3fa8649c0dceab1390cc5daad827886d2267eaf)
(br 116
(k 7 14 0x18cad2c49d3943c56282a450924ca106f569317393a8292650982870ff3c56212e73b7c82c2ce55290ec318231c46b04b620ac17393f304633cc99b0d2eaf0afaf835b1cde414711870b4b97b4187f81adc6084bccd032b5fe48a1214c38af2c1579aa56c6a9c56e2958a4e46aabc673150eab)
(k 7 17 0xc90c76a86b81a1ae723e464bf9170b47ca963bc4ff18ef31424b93254a06e50e760a34af9ce930af7289778aecab2168cadce118e969c231dca475564cc272ad142e563a1aa7c04ab203037388ca84ab7996ec5)))))
(br 87
(br 47
(k 7 13 0x1e6cd23ac339479b249fb1c609014aed64e686305be4e5e61e6ab07f55adc6b1bcb12b660b1cb530d42e90eb5e890b24d31e2cd2de02608c19489327ec92ddea3cd8ead1d669886ccc3c5be6b30c672de5b4b8eb3f933434f149825cc2f1444939f96b30469add56d1)
(br 75
(k 6 16 0x203690f5b4a02ad0adb4a5468a849c95b11394608ce266fd0c719186713acbb34da21fa330d66309c712348b2ecd35686b509dd3f06b0591bcd6ad174e92aeae2acad5b8ad9ae5e509834f0fcf3)
(br 73
(k 4 11 0x73cccdf1bd4f22c5b31cb93173f05eeb)
(br 96
(k 5 8 0x22c75a1a285a25696c3cceb5c9a261c8cc907a1765318d7268932ab)
(k 7 17 0x35a66abae64591a6f11aa0aace714f7a8d3689697485dbd5393a4b5334d15cd4f1927491d68aacee4ce3ea51a235862cce772dccbcac7f4bda611a489dc7f6bd762d6775ccb6af86f459ce2733355bac1dd764f5d65a83bd5d431d6b72728fb7c5d942f35c8f51ea5bd7669967759dce7568a0986bb39c90c043bce52b68c8ca19231235c9868731c80b4c5baae3e34d5748d6f16eab50e9f3f)))))
(br 59
(k 7 21 0x2843d54a8b10691820dea8d0a57ab0d0b2d4c9205334bd422468b58883689231e28ca0c41a8446ad55abb27420d769312357c8620cd10a56fab5765582b646aba0adf45891d5d2b5ada62ed1f818d322e6648dd61be5e1fc55b4c8b4bd735ee9eb70a550a5c40d012e586759333ad56e70a16fa564182eb98a633933688339eb3353d2b3947f3cd565c90e4c5a6ff)
(br 47
(br 73
(k 5 11 0x2ad3f05c6f5bcf34b45339ca1a7264a3a418c59fb7ceb)
(br 91
(k 7 17 0x272430d178cfcd5086319733f8a61f0fe4fd2eaf8a63b1be2b316ad035b147f48d1f14c12ef550a0cc32185656b1cab1d286a568091f25cab569c2d31314182ae7ed11a2f530cc53fc0c314c64158e47d573318a91a5e81a6657d56eb)
(br 85
(k 5 12 0x31c9f8662b1ce638c74199c1d35b4cc74c7c833d58e689337394c11bcceb)
(k 7 22 0x12f06f234c15ace748d2953c35d0c3f4f53ce7e4ee469488715e8695a9e97264418799ad2ecd836919cf5b0f16f8ce299cf3312f0b47d5a2329739d2347c79b1418d2ef534d4a15a911f4a12e6286ad1e66fa852e41bd56218adf0e9315be4c91d56cfc7acb54f34d52c72d49f883405be1d2c739c959eadf50850b7d3f5146b354d3978df298ce14adf1ea808e9395fe86a5c405be8762899a5da2c3))))
(br 75
(k 7 15 0x628669a2df34ece99adcb3aec37d5ac718a81ade5d98e759a69d89e832beab0df4143f3cd8e689573f3fc0de62a0b57639a24fda6738e99796a1773f0fad306290eb6698509be7ec72ad6e2af3f18eb73b4e741a074f0e920d8e69ace216c50bc9fb45332ed6e314d12dd863fd5647)
(br 115
(k 4 6 0x9d20c629068b05e37d06932068fa66a7aaceb)
(br 117
(k 5 9 0x3b03f3f847378ae8313223e8356a668727e1d92f4599756c95d9cfe48f4eb724cab)
(br 91
(br 65
(k 7 16 0x18b2828091f8eb0643089295724c96256acea7a2c8681f68a220df509a2f123ed542491c35ea1fcdf7e98276aec285232385e224c52b48b2642f0ff23a78e9112f58f982c715a4ac78b44b9384fe2b4ded32b69fa3e5caac8fa622af1f0f18fdcd5f9fa7703)
(k 6 14 0x12364d7b112bb0de176df918a19fae67f294132d113ab93fb4cad0d343b1da730e4067eab8665d9a62958e8b4cc7a9a2568de50880ae5a64fe66ab))
(br 111
(k 7 18 0x41a8420c5ead08eb1294569421121b9bc950da5699c5095d0612335a4a4fc8eb3aa20ce8d44916a911f1bc794487ac7e46ad438831065c92a17a0a7e98a79c8c41942893f89f95a831fcb1298495e284ae433ab5052854a60aec18a8d0ccfd0dc9947c91418ae4a98e589420a578a32b9232c532435a85163a52308354aec54c04c93050ec313f2d9431ea61d762858e74dfd0359d0693)
(k 7 14 0x699ac294ad315aa504d58895b7e98379aecc10deb9834d5a2b5628b2a51f0debb11293079a1d12ab9f817a2ca91d2932ec3cd12ab47c4398847156c547cad34cb9528ff3c474874d5e7e70ad63a5019888b9191f6094c1fdca2793f7fa063fdfa2e5e27099c2d8a79bd1655ab6f3176bd8bb50c933ccb19fbd506c7)))))))))))
(br 149
(br 65
(br 117
(k 6 14 0x1a22c4a5619928f1bc7714a264ad14291c246710db1bfca94457656d2edf20ae710d789ea849355a99225e468296752e3270b3c4bb4cf3)
(br 105
(k 4 6 0xabaec53f2e4263eb725c789dacf)
(br 111
(k 7 18 0x731094045c8fd3d682425aa73d6ec664f161ce3eab16c84a5c39a3e25af51eb0915701b1adc8cc2c4750b424c948ec6cf1fa4e40dd72a5bc523444e13f5093b4a29aa426828ea2a47bd4cfb1b16bb0c72f4c923acf4c55633d2e6a8ada248eb3d76ff24656c296b68f0aeada169757cadc8ec61d363cf8749eb5b57eae8f852cb5234e51f3c4c1a596352c8c884a85ea54aae889ce435e32330576c3)
(k 7 15 0xfe8f0f53fadcad3cc4b9ea1868f64c7a8fd48d013fd3c70ced1f5bb3ebb2e42c5d27a96e7689dd8cb1bfc4f5d8be85b3c6794f47d0113b7aa0acf5d9e75739c49860a3e9e5bae622a8f1eab78f8977f94f67864c24fd15a5c9013d56f4f0f57e88f4a61296d7d9f0e978a129db3c3399effb1878d8c1fec74f01e25b3d5f0e71f14224dd23d5018fb0c3fbceaec7))))
(br 59
(br 98
(k 6 12 0x202bb46d0d4c4eb48d0b29e425d6b725e47a5cb19d6919325a8634b93a568b55b9e6df29637d2e25d56ff)
(br 116
(br 115
(k 4 9 0x4054a5ab0cab53d234c50b)
(k 7 19 0x13334c2127f95ac11acc66a825d82951ad2512ea1354e62d5a621240962d33cc6d3055f42cbd50c735cabc0fe954ba468d972c3097998a625cdf0976fa36b103aaf1ad86799723799e8f05cccd5e698b11724aabc7f16c892b423b055cb4c8f67a462f4cf4b9aaab0e6578b9b1857ae6962ad1e4066619eaf4bdd6405beb71864b86251a2763ab9182a52b497232bd1d72f6796a93))
(br 122
(k 7 16 0x50d5a75a366a91b558df5d98c50d5e19eaf5594c14aa157899abd76759cc469431aac9204672d55e558ad67c8c3f464ccce542495578d675a366fbcc285313999e758a62ecfd919e6b714a0745bb172346d5e37d2ec3176931763c509212f31fe46198a15b94a3fc99b3d5661926b9)
(k 7 16 0x4bbf5926988925d9a3f51960abc18c7312ed357aecab1fab724ccf48c5db9c48d5e48cbb23c8530ca5788609636f8d38dabc732dc37a3cc3758b776880aedce1a6e72bc73b9509246ed558cf23d261bcc3236ab7f891abde6b9))))
(br 71
(br 121
(k 5 9 0x24cfe4cdbe4bbfc648935de9624e666fb1c7a92e5586e2acc774972af3ac999d68d93355a3eb7)
(br 85
(k 7 13 0x6f9fcb708c18e36cf4ed1f1a286abca5a5c17d2e6f89e1b8df182977fa3e434fd1ce892a472adc689d23d4eaac98d5f332b62255e55e7676aed4f0b91b87a95f339631b1727aaedfe4cdce14ad1395093f45cbd45eba55e93)
(br 103
(k 5 9 0xa58b13d6669717cb91acbb08e638bb0dca7b1e9693)
(br 91
(k 6 15 0x16112d7ab1d4b20b1b0277aaec18e368b3052bcfe0e6978587ad2e3e3457635b0c415868f98c3f4eba594c1aa86ba60a3a5fa378e97690d4643897c57ae4ed2b5d7330c37a9db43)
(br 49
(k 6 13 0x3f4288571fcdf4b8d6a51054692a46d4252ae4789ea738e708d144571d50d99a5d861d2e72b55b4346fa5d8212e86bd4e74e59270880b9d72af)
(br 75
(k 6 15 0xe50ff5eba4eb33410b58d8d8ef51fad10e6266e9178fd2b86fba4fe3c505858d1428a57a87f4e86605f144fe1d85e85ba5623f4710e70b13c572154262b0cbb)
(br 55
(k 5 8 0xce2c5be64a96731ac2b4ce9310b56844aa460ac49d498a61ea7337e66c7)
(br 93
(k 6 14 0x344c737c6192611c6e5c8ae06e1f57915639434cc336fd2c3fe96454282df3995e273147fbaec637caf2b4c72244d112bbc04d5066b93166615e5ba1863a85875f)
(br 87
(k 6 13 0x5317268a4c609cc80a3254a164147e9bf1d2c74f42dd24055a9d8895c9d6e70469e273ba4f51e2ad3ac7ab25262584604b68b9ce65b)
(k 7 22 0x1fc37ce6c307586fc054a4c962c33fb9c23037d62c33f8cca59be3f99252dce425d71f15c63c2c3a5862bec35c9fa1d2c33f5ce6898a858af330fe19bfc6fd0c142df202e70cc748fec70ff1b42d869994c50aa42e58e266c33adce8d9526b0b98d860ae4a514af5142c54ed8e435d646c52badfe9316399ab41fce63d5268f9be5b))))))))))
(k 6 14 0x43448eae3a4fe37a86af0fec739cf33fc1a6919feaeb74cc19e663f96e455be2dee61a2af4064637de6a1aaccf))))
(br 143
(br 65
(br 97
(k 5 16 0x772dc1cd6ea15da3a47943859927294b63bd47aba491b9cd314b5da7273bac74976ff)
(br 121
(k 5 10 0x40c7aa3296b7cc1141474f581a7ea7a2258adcd3)
(br 105
(k 5 9 0xb974a8c51d2cff3149d972c740c2b34b2133b57dd270a9e3a51d4249938602b7)
(br 115
(k 5 11 0x43d0c4551ec717a6085cc055a5899263cfc5c9beab0b927f4380a0abb286c5176eb)
(br 117
(k 6 10 0x146c521a8490962b7c28d8a60a3c62bd46288714b84c8c67445be85a06bb1be868ff3c433c2cbd2e4c1749c2cf)
(br 127
(k 5 13 0x40d154ec454f5518da8f3c5315dc52d46cf103748e94c47ac54431d2cf51b1d5b3847aa06bb)
(br 93
(k 6 17 0x46413f5ba1d252e4a15dd3ba1a5a354ad0e6a191bd50b091ab5ea85aee82b3c52d052132343b7c247015699e294a1c350b415115cbc4438e55b98267aee5098b03)
(br 157
(k 5 9 0xe931462bd4ed4e4f120a5ce1231646c71ea6395a52e0288b3d43)
(br 187
(k 5 7 0x40c91bd47a90e10ef562a8cc915682a5acf0ab6fa168f)
(k 7 14 0x1154fd0940d311ea14301918f13a43d6ae731d2469ea3d5aa8731606b71097a98a1eb032134348d116391eab1727a91d639210bef51eac51726293f4c5eac7a7880ae47ab147886a97dea84b1d0e3d51ea30877a9c278863a1ce9424c14c6024067264874d0e3a2732339b7c7488710e74b7c8190e671fc819cca59ea8ea8d4f5bc2c748c740ce62aead51a7e18e42e4a31d6ef511d63ae69ecf))))))))))
(br 71
(br 115
(k 6 17 0x10517799884c051d16f80ced83ada9eb9843d6e9652e162261a212d175a8c5c84cd4b773b50d4ed4f5193360d0cc51d619cdf3ae666291d2b53918d0d31686ab1773a6026898a86a2a989d658992c3)
(br 97
(k 6 15 0xe93fcaf0dfa5933809225d9c214a8d72c1423b05a5a66afa1a84976489057fa732d146eb1fe0a6ada8670a4b4b8ea724654b80a849298ac9)
(br 100
(k 5 13 0x146f12ad19384266af318de5592a3f9d62bc6395e86ab5091bd465d90179bd45d8b63cd56c5)
(br 121
(k 6 12 0x15e5bccd7308d8b202578af7fd6cada2b4353c819017f8ff578bb6fa22f1262758bb5796f191eb2d)
(br 150
(k 5 8 0x8e9ca9c86f7f91d84d2c7895a3fc538e8a1415cb332b70b)
(br 85
(k 6 11 0x424f14e4828ff2e5e2415da2ec6b33dea232533d5d63ad8b3310129adc5195e2be1a9da22176df20acf15eb77a98a3d5fe3c5db4329e75875ba5056f8e97f8e96284396d6f03)
(br 130
(k 6 16 0xc10a61d2535199ead96ec58afa19c34b1466f0e95199e5bdcc51c0d5f0f199ab68a9c23fe0660aec4f51999a8685a06e5)
(br 80
(k 6 15 0x46478a6628d5e638c7a1e1c31e067f95e28d3f78dcc5b98e6099e6f9d6202f5172f1518f528d761eb1d72d2c394eb2eca35dc6acbd291d2b1308de689da5dd5b78d7c31e064ce0240dff41)
(k 7 16 0x4344ce9681a622f4cf0af51c050b24b033fda2f139472b845bbb44957612ac740431e0292a067f99a1cd6ef156bd4b987abc58e359a23c57a5b8b731e0640d82e9046bc4e640cd65795f3184751ae42b5e23c478d2cc13fd031ff7357cb9518735b9bc7fa025c96ec5)))))))))
(br 99
(k 5 13 0x2bcd34cd0318673a1c1fe50a0b335cc6340dd2698fe4cdeaab206cf)
(br 98
(k 6 12 0x1d6a53a49d15b5d9057aa02749e6a30a52858628ce943a9e235e6b729e43aacd31a661b9c23556ff)
(br 81
(k 6 12 0xa1dcd234ccc90a57a92375aec80bcc3ad562d9a6858b9c05e686abc6f95b2b576338d17596fa7b9c978d5438b52858669880abce534d0b40cce56de6a78f55dadca19e6ff)
(br 115
(k 5 7 0x3ac40666ab42c6f34c6aa3a86843c055a758a6bb)
(br 103
(k 6 11 0x34cc3a86808d685ae61bef5918e952da67715739a06a190d11981ab414e66b98f5a190d69c74569e2bb324adc04eeab)
(br 127
(k 5 13 0xb92b4819e62e4a0aec5335aacaf8b59dd9329a9661856b98d169a760d7331834ba1899ba5e6af)
(br 91
(k 7 17 0x3c42bc7f4951542dd23b61a1a2d378c74e1077578d312369bc515295726fa3229477689c30123a6fa46f52026996a8a9ea50bcc69857c0572769e67ab94404df91abeb58b69da86434af9990da59119f90d55a16404ab69ab41d98b48ce6568461be3b4387f61a87032ae9f92d9198679a063344c942f540c66bccc1689ca15e6f945729c3011e30d2463bbd50b40d5abb)
(br 97
(k 4 7 0xbb3acc91013ba3a1dd0122539748699dda2af)
(br 93
(k 6 13 0x48c55831a94c10df7accc7a8f56f9d7230a2cce02f3246d33babca19e6698df1ad727f07a9ad016f982246df569aa1e23b94adf304d50776fab47aaae860df8ca4664c05e685a1d03)
(k 7 13 0x5cccc9d9bd431235c9e67f32419ce614cdf1bceb202c11d2ab3b8759dc75ccc75d2d154eda61dc354d60567756982508ad3d4a75715adf9181a263529724053991923609de860b99988d559a70179abc669ea5ea126483b899919c260c0491ce4e51437ab244ce02f357a1687))))))))))))
(br 115
(k 7 12 0x23b033b447606ada2261c9418ea5305038ea622be7631d032075f0d544986df0c34ecbc6098f4f17aaf5c844ccca2ce50940da3012062958e465868db14a5a5e0c7789cab92c4c318f01316623152f0d)
(br 118
(k 5 11 0x10315f4546faac832c5730d3cc9c8af68c6484bd4349eb05)
(br 104
(k 7 14 0x2ad0514a8a89aa94975790d6fa524fcdf0b780a95154a64a14aaf8c85ba95253f49d4359e2dd0b9888d474c34c4fd7fbc46795e7f8af2de9e4945921735215121731d869354cc44a025263b25828970af788ab5c9fe50a2682f51ea8c8875d9195056ef3)
(br 98
(k 6 14 0x394f5142474999bf3f4c50d535ea25ce57e86396c83798f5558fd40dff19186809414647ab0cf37fb24535ea9296f05)
(br 92
(k 7 15 0x394f514d27e67a5ef58e88ea24e120d358aa7219e9ac0539334b13851592a22f113978844ccdea8888dbd64a60c146395e2bc7abc4e529aab448f528cc75286fbd5332f59e60c644495b3113531c639568918e6fa66cf15956c5414d12af789fe84982728ab3048db3e0b0d)
(br 130
(k 4 6 0x13316e57a245ba5c49586a5266cf)
(br 134
(k 5 11 0x266f152c894ec510af78949454df7a9337fab4e533c7e87199a12a5c64c1)
(br 140
(k 6 14 0x6a97af112ef3304cf3949fb84ff292475c26f9ca7ea9e13c6529b4192880cfc63c0e6a3f65e40e6240612224af37d414c4cf99881d4676f5)
(k 7 17 0x5bbcc8db84e51122af3526aa15fc952031b1fae5169568ad999ca4ad04a7c242ec553b64bd5392d2565518e8bb266521eb4115d2a4bd53d3b809071d384a79c32956a7288bc4a0850d05ea2bfa33fc5b8cd3d4ff4ee02ad78cc4568fd3d68239541798448952a55b0133de29c8fd8a85d95af1396061c2ad85a2325)))))))))))))))))

end OMA.W315FirstRed

open OMA.W315FirstRed in
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R2.H3 := by
  intro r h108 h109 b131 b119 b125 nr nb _ b155 pair2 hRed
  obtain ⟨b147, b135⟩ := pair2
  by_cases h123 : r 123 = true
  · exact closed_to 109 (by decide) [123] [131, 119, 125, 155, 147, 135] (by decide)
      (r_init := 0x2000000000000000000000008003000000000000000000000000000) (b_init := 0x808008820800000000000000000000000000000)
      (by dsimp only [Bit]; decide +kernel) (by dsimp only [Bit]; decide +kernel) cert3
      r h108 h109 (by intro j lo hi; omega) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl <;> assumption) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) nr nb
  have b123 := Bool.eq_false_iff.mpr h123
  have h139 := hRed.resolve_left h123
  exact closed_to 109 (by decide) [139] [131, 119, 125, 155, 147, 135, 123] (by decide)
      (r_init := 0x2000000000000000000080000003000000000000000000000000000) (b_init := 0x808008828800000000000000000000000000000)
      (by dsimp only [Bit]; decide +kernel) (by dsimp only [Bit]; decide +kernel) cert4
      r h108 h109 (by intro j lo hi; omega) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl <;> assumption) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) nr nb

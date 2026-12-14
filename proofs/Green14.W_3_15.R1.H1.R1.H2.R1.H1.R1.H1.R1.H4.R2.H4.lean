import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R2

/-!
# Blocking the red endpoint with 131, 119 and 125 blue

Positions are numbered from zero. A red endpoint at 217 would give red cells
at 108, 109 and 217 and blue cells at 131, 119 and 125. Cells 155, 147, 135, 123 and 139 are blue.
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
private theorem cert5 : ClosedState 218 (0x2000000000000000000000000003000000000000000000000000000, 0x808088828800000000000000000000000000000) :=
(br 115
(br 89
(br 126
(br 175
(k 0 0 0x0)
(br 151
(k 5 13 0x42435c351d21319495014fc86abca314a4055e8eaec2be1a434c35ea9c57176e3)
(br 149
(k 5 8 0x465bf631d34b176538a9aee1b57176e312e579c73f29e8e94f9f9da34e630b)
(k 7 17 0x16f15f5722a9884eabcbf8094550e1a5153106faecbd3246fafe122f92d1925ed155e58d870d1e31d27aa0a1229d87a1a4b19a79091094355f5716c5f1bcb7475c7232328496f5fa4a519a6578f13560230ca726c5312d5727d4f1edc64a48ecc5114b4bf10991c06173f1c6455252ff0d5785193634d5757c345db8d1d31486c669e4051919e7e465bf3b))))
(br 137
(br 143
(k 7 12 0x24b05277012dd114bc546022dcc54362a88901908b721b0148e12df2762444893adf50e033916f0b3e42751e4e6d6539016f86e4e535b792d15d90a5a94a8b872729aa136fa18dfb38d5af88f3e480c265eeb)
(br 117
(k 6 8 0x1bf87262948f99090d96d0c72a1a4b51d8084f7c8f9516575742c949975be8a9c8994b51d172bd808e5406132f)
(k 7 14 0x26c21af6294e554a87012f6a1c2c96bb5092f6f9212354ad264a714e21cec47cad5e16e4351d9c9aaf121721035dbe0b2d0e542c269e256a710d114846b60c82d3ebe1878abe65ed313621983bda4660a2a7c9393a4af1d35f4445bdf32f698b69723a14f3b0ad7b0a79dd7c9cc444362a64e5b2f8091d76849d3c6ac04bd84896c0413a9113aa52bc9b10e7216e5a84d3e0adf)))
(br 133
(br 149
(k 5 9 0x14f13e5f8ce4b9c623a21b8ca7e2cd3578af4dcfca294f5eab23a5324765357)
(br 171
(k 5 8 0x21caf25b6715ee3047579bc495468f1e290d3c8e91d59e033f)
(br 167
(k 6 10 0x2ed1d1aa769393a5a2173394c61af13944fd194851d74a3f09121868d19fa3e39c1451b8c4269725)
(br 159
(k 6 11 0x1d678a0ad1354688f14c8de6a96184c04848c147dd6bf1a62fe125c936e90be9711d80a468aa52475098cabc50c861bd0951a6250d2ee3)
(k 7 15 0x3c4a0c254517f9ce4cd50dc306736f0f133896bc4a94248527f0e4d6df4359c2fc371bc37a12a31dd9b27f0e404d121a68bacbf41509b790d11eb7bac5f278eb4946897b0113975c34e623d8b4b03b808b5426de17b014145ec26962e509a9aec23d6f4a4bd758461b868a026297aeba5aa6d3)))))
(br 143
(br 113
(k 4 7 0x4246a97678cfcc14bd11)
(br 124
(k 6 13 0x71404a909ba5896c35869da6290a124250152952df125689ca9097e25ad1275213066a37c9691d8aa12d14d95264bac15a7186aec5851e9493a86a0a5ba22c5)
(br 97
(k 5 10 0xdf11e1b88ea7535305be91c048cbb4a5a1b051d73f)
(br 130
(k 5 9 0x34525145a5911bb880a8e7e35576b92964552d435be2ee4a50e5669c74495a2889cb09)
(br 132
(k 6 14 0x94aec72c053d1bed12fd4f30e405d64067e3450d6fa6c0dad5809a228d7a86c64688aea1b3b4b6028ea7a48e8297a9ed31258a91d4557750c994b50d6f9a6b71a68c9225e982ed13b11)
(br 118
(k 3 4 0x1251d6d337d15)
(k 7 16 0x75b7c7d2b4b520525272272a35e9765a95b1d264c924a2a576a189d455be4849faf4f15ca1a96939494789bf419888a9ca27e9992d0475146a1af4c118ac913b0d758a52864fe4a60992eb136df13f6acc66a4ecbb262df57d2d1ca8aa6a5ebae5e2ecb925f315de46495431436fd144edbe495d73f18ac14bc4edbf151a26fcb478b4e3b01086699924fc2ad5a4e8da6f94386bacb90d58ac760311)))))))
(k 7 20 0xd374a22176afa19356f96e29ef1176b92c6c3968b7d0e430d1f2e359d39314e518a86c5413adf869c672837e1a5faf6712bc9b13ed376c243594e4d9c65fc9ac852d25aad4546ab04a94453957986455095fc04a18df3561272a4a88c642661a52c2f55ea71ac732124caec5738e02455097ccbc2ed1974892c5453a8297a4b1d4444655e2deafa19675d85b718bb5fc26033f)))))
(br 143
(br 113
(k 7 18 0x24aa52231d8aa1a21d3b8da622f71518f1b0c363cccab89be491d1491ba4cd2e5191468dc2c8e8b74ce4a4563688c24496664cd2b8d86a9d249642bb2124251d29f332ecf616d4aa32569da16c719a848cd2f89f9d8ac9fd871b9f93f4cc63a67252aa61a271b7c8c526663ba56144d5513baf895aa8b69fac23894595a271b8a92b88c14969f22a5112d633a7cab4bc4f9713892d4e552a344e66ff)
(br 159
(br 97
(k 5 13 0xd32ec53a8cbf5c9098d91d4e887639cb051a2eb4e48d93a3ad7e6f98ef9)
(br 105
(k 6 17 0x10125a82a6690a32e93444ea953117613ab980c9452c5498ce498c444954653bac53c6ced0fe2e4e941a370b)
(br 81
(k 7 17 0x4244f9f53323adf1bc6a8a22b17252863c052137d1524b392c4b54dba49cbb4eb07b2228a9f4eb07d1bd368ec9437b7d3380ab42260a2ec6a93abd1aa2b57a4eae4eb80a9c75a3af933484a0a2f6020415ec04b1335292d494be4a93a444573054d93ed1)
(br 153
(k 6 17 0xab20aa7395110c6359ca5ea0a4158e4fa3610e6388a46b90bb8090135a4663a9468b341754e445564fa46eb17eed236749432fe02688d175c2475814d1aa72dda218d8af9)
(br 141
(k 3 5 0x20a27e128597f43)
(br 104
(k 5 8 0x6fbac48afcb709ac054e212a76fc8c21a7d531e27f)
(k 7 19 0x4740b99daec5c92d355156f8fe545769dd4d834186fcd46325a5d8fe2e64b1d26511a18bb24b1d4ec9991c04cd136a188350c60ae4a12fd7623a836fc242765ca124f97f534752b60d0631501109bb97e4250e6299abba1c148e953989114559a84be431e123a616788fe7cbb4788f137c5697a2ad824f99343176632862e54e2997f238089ca4a91c058aeb)))))))
(br 133
(br 149
(k 2 2 0x26d87)
(br 141
(k 4 6 0xa528c74b04bf0a36096f252a3315d74311f4b)
(br 130
(k 4 6 0x2e65aa54a4a1a8a909ca53e96c1)
(br 117
(k 7 14 0xb93452dc9b46a305eb4546d33151325ab7afc5e83baf572948c9af490dbc8f6893221b450ad6fcb5215f98a2030d315760ac5c97e8310d3f432de6fa27670e6136b9324c12f44b1928f51ae627da6405766290d494a1c8d7f4b)
(k 7 16 0x5ed5b2275350d2952c3c506106b98094fa58d12f4c92c51e60a8c5b9a266992948808ea6483fc8d7a4c93194a8e969b23ac518284a46bf10e47a7c80bfc1aadf17b25136994845ec260248e1a769235f92350d8ac72dea988fa799fa5b0e7f84b23d463fc994fb4c5a878ae50e4757a4b532668b984a5254dfe4c57ebb)))))
(br 130
(br 92
(k 6 11 0x176e91d2a2a271b12d4cda67292b5bce513a76e4d2d8d8c34253b31f1d5d91d3b58ec118f4b266a192d18e51ccc999a684d2d82788929a7331463fd2d135b)
(br 134
(k 4 9 0x96a3689be4d33a4e551521)
(br 124
(k 5 13 0x46c6f97f013353d1096f8df96aa680a2a61a26304b799a5633636d1133928bb4ae36c5)
(br 138
(k 7 14 0x101155ba9759aa5a9ea8adf34c4ee6a96a324768a9eba437ea761282689339e99b11266335a227d8a61a5a9a9d24ecc55d949899cb1b28a8da772b2aa95a3a34602424c374895c6d01186e95388f28cc531d374b)
(k 7 19 0x176338cd518bb6fccc74a770939456cb7495764e880a3b331772d48468c2499cedbe28cdfa5899ba5a61d32b256c544ce58da9499b1c37e66bf2769285b63a4aba4add0cd54452599848b44bb8d895ba525968d3899ca4ae4234c2248eb45473337c4ab1cbb23aa11ff213960231d061a647bfc912dcdf2ec8328699a4b1d25a8dc4d8a4b51b2ab091bf1d2371320d7ec1)))))
(br 118
(k 6 11 0xa328a56636b92d48eafc31cdf8698288a36122df454e54cc72c6e266991b141a294196ab297a7a2e6671d74c245b98686a2613b0d4852d5f98ef9)
(br 124
(br 132
(k 5 14 0x999d69f0a52d515689be99adb1d20d1331c92b24e516abb)
(br 81
(k 5 8 0xbb0df968ab5d8ff6387d60ab48e8b529e1a30e2a2b602294ab5ba62d1)
(br 150
(k 5 10 0x56bac6f8a1bfc7fbac55c755a61c051b33475a2ad1)
(br 144
(k 5 8 0x3aca5a66758c7899353fe36c51d66392f5bc04df)
(br 153
(k 6 14 0xbb22a52e3a4d64a2ed6ead11e334ff6398606147aad2b1bdd62ad765bc46d1e80866ab2dd4f1bc7b30e260a6ad1fe72aed4ec51010c68f558ab4963621e2611ab553862bad864556e455bed1)
(k 7 14 0x24b0d1d653a1a435be7890121aeb29d9327d112752330da33918691aa64958e6f9a237e1b150c59c8bf50dd71314e6194318f131ccc36287344d7e1a253c4ceb0fac38a84d5d7431d7131cc3166ac3868a522656d0d531f54b9287b186758c389b15cb1b))))))
(br 98
(br 134
(k 4 8 0xd33fc929be8e9fe94bac75c8d1b)
(br 136
(k 5 14 0xe53fc7fa3ac12253d26b1b04f6fb3320dfeac8ff619338ea571522b394848ac8ccd)
(br 148
(k 0 0 0x0)
(br 141
(k 4 8 0xe5464c926257d492ae825e9aa54e6b15)
(br 137
(k 6 13 0x97c544c85d28a8ace4b8cb496c85be17e7b10ec72ae6626b3969c0480b9469c8ca19459ca4697bad25)
(k 7 18 0xe928690a569d853998dfa598e3a496c95215146fa67755fd354bd39989417293b3229db7cab24a9950cff11f2f176ad1ca96ce57b09992b4dd61a2528a56fa4b35264999bed52861dd3b998ab96c758231d1d3ac9296f334ecacce4d591c04bd8c723a96bace534c5c94a37e3a699aac12f49cc8e03191a64cd3b52a462ac8348dd654d45618e94be3a23cbf29c4ed366397653cbdff15))))))
(br 128
(br 111
(k 6 12 0x13b1d6558eb344bbaad3b5297198c74994442673552a4219d0998855ae499c7582d52764753b4456e4a8a9aad3b5166a8cc542ad11475d66aaa697a2b0d)
(br 104
(k 6 16 0xa1c8cc12a51501064a3c65e9ca8d5f44c51aad7a33f256197e2acc344d5f464bf6089d88bac4ed463052f8e853a8e2a3997e456221c64a5bccc3066a9293240a8a96a2a45525a0ae28e875ab622d3)
(br 83
(k 6 11 0x28e9669c25354e451ccc5d98728e66898c369c549aa461cb5157e962736f6995133ed30a6a3496673105b8dc7295a5163b6f22b4b5da94265ca8e95615751569a62ad721cb392aaa0c957a4457eeb)
(br 95
(k 5 10 0x1093d8bd97c8c8f123a5d4c6aa23131764c872aeed64451e395d61ce5e92ccc88b0cb7)
(br 86
(k 7 14 0x2ac9f18e8f3247116d2d11eeb0eebb1fe52a8c988c12f5d65b8d516d724d54a3ad0f2509f69899af546494e54b545232a56392f494e9235113ae2a31d82146875d8d30cf3314abb5b9f424b31123152a58e3fcd35e96e2d89b529d63fd76990ee1ec4957a9b1235cadc9f324c1698a31a65ea6c5ba591d3fd766f)
(k 7 17 0x51af4c1454a52a428d7a275826193352a3c43830e7341564e924254e83255e8749a620dd6bd9a91a608c74ccab0febd34e3a8887d11b332dc99a42d31a74b6a90929696c8cab26aeb86ae448d8e424c75c8b95b9562474b4e54539586908c7474b8b953598aee8a89c9d298ae52144515265a626b25445d664a6c6a9d24e8d572a1a75992a1))))))
(br 132
(k 6 21 0x2fc29319287295153d1bebf2f46fc761aa0a5eeb45531295113046a8a791a6652a5ea0a2a5e9825a8a164c4c888a4b047315da1c9469c445eb7d158e99ad118252ba4b7)
(k 7 19 0x4ec742fcdf34c9949622688a35e8b52fcd134d259a855d0cbf2ec8334e3aeb11d9ea5ea4a4a9d8b71be75d44aca22d3a28df9a8d196c8c9ac54c923a7288aa651b39455ccc6f2d4a79ccc35f94e5da9675830e22eb4bcc74561a257111223353e17ad356c5497933266d3889e294c74445a70d689114ed4646ca2a369aa5a4ce3b312428eb044ce3b5b435d2ff))))))))))
(br 159
(br 141
(br 113
(k 7 17 0x27c497165f67c4167a4764a8c9f2af045bfb0c9d9e22ee127ca0a619033f4f9207313a51520a98d663a2ee9dc145cc0e72710a1c74ad0c5bfced454ce4a2730540e7a9d09daed454a60ab8a72aca3a98a7a749e321125466062333b84a7ac90aaadd293a4bbd0cc582929af94378aa28ca624a4aac7461cc5fb2b2328497798b3f0b)
(k 7 14 0x3a42324c4254e15a5da1d1d23aaf48c4cb0c849454245cc0d761430517efd444ff8e9053f5033fd3e3fd5aa7749d6212bb20a7fb145693ed117275a464f612bf8cd0c82829e3b05445313ad514648ea0aff689d32b))
(br 133
(br 113
(k 7 15 0x3542e69f0580c848e8eb355a54123b2d14f22c998099b234a5150bdb39712f69ea192d5a8bd68a828489cd3e4250532584fd94cc4519052f5d22f672669056ac64b196e414fd17253cb66b3fd5e2658e185072b)
(br 95
(k 7 15 0x4a5231fcaf40c4145dbb52d5ca2a7492920c469035cccd2d48c57bb63a26b05136bd849432b487425033054541529315d7191034d875769336398a7e929758f168cc4222873ad7b99a06b18eb9189322d2354c6aae48ec0cbb126afa7893476b701078ae5063f93e63a66286b91fcc7499634d9012869348d5f2b)
(k 7 15 0x16ed13fc68ae4c92f4a1abca3354a1c246291d15f2948d21a1ba45b8bd2ddd2286f1689273131c464bd4166a28ca1b7c82b4493909870bd8ed3e46485322f5219896b11d099691d2f4a7cc52d266b7011aa4a63a4058a6893e0bf0127d72668df2646faedfe1fb632bc63c8c50da2934da672b)))
(br 127
(br 138
(k 5 9 0x98aae18b6d147194d65e4c5fa1468ca7b679c87ecc666e3)
(br 113
(k 6 16 0x282a89f24b68697caca34e5032522d8fd38a6b311aa74cf4c926b01103538a340e8225d86969a280993191d2b5aae94c2474a664cd462ed829c8f997aaf21)
(k 7 15 0x4c51914e14e9daa651ac71981ab623adf4a66626c90ced2956d074f0a174853c765e9ca0653e529689b11d538e99aabea48df94c0d838c8475354a54e2f8ce51c6507430a741a4296875b7c88ad6908fe33d8cc9a4d2f2224992f6fd0e0237d860836fa5e90c7475c44c326539414c16894b07fa5b0d7308eb7ec646586a1a0dd237c41687113f6672b)))
(br 173
(k 0 0 0x0)
(br 149
(k 6 18 0x4a4629295385b71c6494c440f153a5aa09a28a8af929a6bd8ea2223a63e0c7f454d33a8abc755124b19586764c892bc5d7013b438e2a38e02f9)
(br 117
(k 7 18 0xaab0743207515ed354e49334cf120614372c0d7e6a9db1912353855a9e3a9691948c91c75092a6bd5fc0464855c0e3a96a52a09f26ab144957f054848caae82cec554c7c648ec0463a1a4629ccc48d7f2f)
(br 151
(k 6 10 0x22ae90d6424abc76e701202849018ed0c1929b98b1e1faa76697e5ad5d2d5252e6b1ca53318b98a4b3b8eb8c496028c90907f2bd4e258bf01a18b2c05453e5c723)
(br 153
(k 6 14 0x10134d0905b94e0253dfa9e8ce6fafcf90f62e5be29edf5f8cf0320216f09a7892d3e0633ad6b1b8c4754e0b93163ab49d288ddcbe25abe1731d0d74f5f8bf4250e3265343)
(br 157
(k 7 21 0xd555ce98e97614f239aad6a9ac298a7272c048194e76c94b08b7b7e0648dfa789db1924b2d4a453c14818538870985e258ae19c0cbb6f8135b8df26cc629d063394f29883b1901b9aa6bf09d474c93a6028c89cc652955c8ca3b3123284a3b2524a9d1258ed3e062dee6e31575860321)
(br 165
(k 6 14 0x9b50ca78bd0bda1a9e3a29e129cc044064abf23b2912588ba47e925819f229ea71730929ebf80c8cb0c8481c543a68705)
(br 113
(k 7 15 0x8c9438ebf4bb17a714b581564c92752153c8ca4a5d9930904594eaebf453d0cd11e3258e8fd22a7edc4bb849154cc04489162e57e49498a4a7123ac916c5a87192932afd0ca1ca438e7cbe4645ea531d2128e93e712128eb2536475294e5572af312ba8ca5268d0ec63245b929abd8d4357d6bb389b11d4dc94e959d3a4143da6a4d8fd26d462ad052f6865fc769f03)
(br 161
(k 7 13 0x3542ed4ee94a429dd231d7e3fbf4f1344f929e518bb2bd094454f010bf1469b8e8ce56a72258a70f18ece48ecc482d4d5f17d53cd429e6ab3a936f0bf2eca63242484aab25173294e5d22132526b1122331564f904dc94bd53c760303)
(br 169
(k 5 7 0x137310a38c8a76f97e3a50121280a9c5bafc92b7e474f)
(br 181
(k 5 11 0x40435a4a8297b195658b20c9a89ac264abf2024c5255fac62fd869cc7515)
(k 7 15 0x46683252024054e5dc75355bc0af0137a226395e2bd3e40468abcc921c9fb788cc0c629a6fd3e440caf4257a699330153c8c4754f05060dbf4f19e0618f197e9f214c2bca65bd3e023f445c0519c592518e5dc045392948dd21725164ab8c74bbcd55f2ff238091d5dc0ee6bf101848e917b01b9dec931318ea6a3149b1362fc044dba6464743f46ac74af45446b1602769f32341437dfa26e0633c657f63)))))))))))))))
(br 133
(br 141
(k 4 6 0x2628cafd870bfc95c67fd5c5f)
(br 171
(br 165
(k 6 17 0x4350124aaf0eb0bd47c05414163a436723069eb490191875a6e529088f1a2df11eaf2d34f929d25dd0c23aa331e02949d733)
(br 153
(k 5 11 0x19360a22426d2a0c05293ac64847ae6c215e6396e8f11f67569a223e9f1315e5c8c789cad23)
(br 149
(k 6 12 0x5ca0c994a4bd44c748a29cd5350d1e1e2d19194512339d3c8f7199389abca2a3ab19136f9dac70b4a3e9e2953e29e8f57a46d31bebb)
(k 7 18 0x7ec254513623a9b5185681aeeb190d75976278a30dd5e18e537f8829d72526529485be5fc5b92edf3fc81a7d074326a9490d5798a495c62024ba8d6314cbb1ac83a19be7fd3c37d052134f8ea724c89cdfcc19a2df1a281d3e4a3ae523ae1a4a5c68f109bfa8acb906b38af34c475e339a79fe26c1784323abcff23c2353c9320e8713))))
(br 167
(br 113
(k 4 9 0x974f9315fc0c8b56d7b44d23)
(br 137
(k 6 15 0xa9a2d8366d2b50c1d96d772fcff1235bb4c94925848df90dec90a460ce72528af69dbce511e5a43152e8f5b9fe2d90e498c1414ad57849b7d7f33)
(br 149
(k 6 11 0x20c6f3fcc3afc5f874d8dfa608988e66091f639c8c190b7c789fa23d26af14a5c95ed313e5b93125c5a602af3fd1e2bd7f33)
(k 7 13 0x808b190c5f98b7c51a5caf1fa1a2a3212af27e9662a0723172435be37c9e9288cc0d823d903424995d9255787eaec7eabc5cc0e46bf1038c8df92a524d9191bf25435295196e202c1578c54ba3cd32024f8be3da52495195792e14d8a5b88f07b5cb7c24e86bb2dc29a2cff1d2769faaf06b5bc8d7f33))))
(k 7 15 0x9a8c14a632193291035fc766228e72464bf968969de0223b034a5c637ceb479192a331504992bd291c739bf88cc248eb7c7d2d45ea13311be5ecb48ca5b83266ee89d0cc9ac65d8b5bbcac5f9432fc578b5a2d7f6f8994950e5733))))
(br 141
(br 146
(br 175
(k 7 13 0x4ec4e5a260e1a5a5d2126c13457f4320613f099aa5a4c543a09e29c9438296b45423e067ea9464c24cd182b94c67626b4399b8c2fcc98195e538a738cb734df299a123f8bf3e5ca82c4c8990d283137c9fb2b)
(k 7 13 0x65cb5aef2b42495c4cc90a7869d272992908a9a3c8aba6562a6933aca9abe264d42bdfaad20a7eaecc940d0971dfc378bba3e3a72a661d2bf9e28f959924a4ad71a478f0bb538425f23c6465062b7f1938f4c5c61d70595a7c5c95e4c4f930e8621caf454b7316e631485545091ec8abc62615ef99591d2ee0a43489bc462c55d6bf))
(br 113
(br 151
(k 6 13 0x135454abac658e7ac7a92908e99a915af8b786c0c9594a8c9125e4b5ac662b0c2da96624a63a435499da66fd086d7e262966244e765463a23b139491d99be523)
(br 145
(k 4 5 0x3c466a130d1093fcc4b9)
(br 171
(k 7 15 0x15f3f54e23cc57f1933d4351314e89cac7ca0a0fd3dcacc961931849725d9319dafc31d0e4c6c621ccd569316488ab0c98b3513186a795a3c53931456129592b4c59a5ca7c139e220a2744d091fb0d21e2a4558209d2b7cabc9ea1a4f5459588f1093fa9d0363c84ae6624ae2777)
(k 7 14 0x3c4425f30d3048a85da9e125ccc43052d2e2b6a53317e939828bcbf5f26561b431f3131718caaa94a76889558aa627caf63e6273325a86882c559a8898230cf94351198857c150d899732b22a9aa26459f303))))
(br 149
(br 171
(k 6 15 0x15f0a77c8b1a3e2a54e5eb4a627588abe6225150589b4445626455f25dafc44d054798e4557e44e5e3e53e5db149a857d45f2828d13b5d6296f98ac344560ae90a4c75d2fd)
(k 7 17 0xf94142d55624d3e4f53347ba51944c98a32222e91d3193c4eb334a596913305292f4cd0cda08c58ca869cbae0a22705728d1554e98a8cd44ceb768cd4548aa668291130d055383fcd626d118689afc772edf2186ed0c3538c36295a4d57ef944ce94161a504c326630e624fba498c35fb5f27a29224e6244a3ae928b0d7e84794ebd1d3297f9d622a89a6a8eb447715e89afc7322b0d2edf32f))
(br 161
(br 145
(k 3 4 0x1fcbf4445c94f0d)
(br 171
(k 6 11 0x57d7f2767ca3c4fbacaf1d6bf0c54796e18e8f569a21f27b31cab5f8989fc98d7cc953829c86bf345d64255f1315e4cd3b13f315389890d7ee9)
(k 7 17 0x1031d67fc14e511e5bcc5539827c95a558ab638ab5befe578c515281a7662b94f922281ab4c9afc4c88a0a769392df1d57cb789b4419e267590520713105199feeb25ac34c429dcaf9afafc9898684a66fd16f5598e57d5e2ef3518699d7d210be4e5fea8cc498c754e3f50947481cc57ee9084a9ceb0ccaf2fc9f0a79aa7290a5a898f9649cac340c47a8c93b789dc2505446cb0d)))
(br 137
(br 156
(k 5 11 0xa734445cec748aab162a8ca2254e1a345e24349db15f275cbc30cb931ea777)
(br 100
(k 5 11 0x8730cff43445927033acaf952a898a21ce581a1a55e124bd3b7c9d6475e2bf)
(br 142
(k 6 15 0x2829e98f1ff494452d5066254666a29d64cdf227b3186d5d3528aa4aa2789d64cdf288a1b2f0f9a89313e48f2feaf3b)
(k 7 12 0x4d53328a226764166696d7ca0ddcbd913572232f3e497c345dea64c53510db897f3b26b7fafb06445293e50d1ff2dab93540ca9c549d3acf94343e55f7f9788adc4f9174ed99ab47f90997844a9e766388ad242d6a69990397cd48aa627caa499c657e4561a455314849ac449aa769ec0d194358ae5))))
(k 5 8 0x9ecbd1557d3b55d23126918af978be9d90324ebf0d))))))
(br 145
(br 151
(br 129
(k 6 12 0xec33a6cfe59c5e21a9e2ba665dafc6f89d09d5ec0462d7b0d1e2d1116c520353136b9212d315e9ea7)
(br 94
(k 7 20 0xacc748acacbb38cc926625b4f86a829ca2a29ca7a92a1c84e326b2d455250e3accce3a5650d98863dee270114eed2620bf38eb296a8660696cab1e95af7014e63a4762aa28acc0480cc5198691966bf4748a58971bcafa7a9c730e6a5a2a6896e42afcb7c4e0258dda2fdcb091092cf6f80a6676976eb)
(k 6 17 0x13114b989d22fe5a72a426a9db0d3449899af9086b0e227c9e2909aa72c04a50e34347ec0586b38fd66c54bd896c058e769a66fc4c314feb7a666a976eb05fb56026990121abf5d90d649cb09)))
(br 129
(k 7 11 0x2825b9259dc0529202e91fb3109b9dc344c5097488ed555323b4918f31808b8d146fcd61b7308b34c97358ae2f8d1519574ec4d9bc6293c5f1d2a31726898a4c9199db7d4e3149b1fa4da1c4da643998a549827ea6a1ae663f0d60266b53853e5d0699b7d7f4f)
(br 179
(br 81
(k 5 12 0x55e127ea9cc14cc3c61a80a728ca667ca2a7eabc809fc9f)
(br 171
(br 137
(k 5 10 0x13913968a564d909539c68aabc8315e539f271a574f)
(br 113
(k 6 13 0xcd13b4c5faa4a02749f25fc344f97e6683566a96c04f92d4cd57c248493f334e44d55e43612c799b15)
(k 7 20 0x4246a8de788bd15e63bf4eb10b512dc2bce675c74a918a7e9ab111fabb54d7e212afa1c044ed1d5fc543c696425d68a8c52b445602d513ab7287113f57f0d29e0fd45b1cbb30d7ea1ba4808bf5d9a2425437592e8314e20d3e1fb7f579d22bc8ec54b75fcac929d217f0d344c984a726294f27c54afd7f2bdfa9b)))
(k 6 13 0x1090bb3d9a6539722ed2d34dd24c62289dbc80a629e9012de5a2fe1278d8c7e96e4ad76729e34b0bf5b8761fb1d2031171ccc1ac977190631d7e4d8a70f15397ebba5a2743)))
(br 167
(br 153
(k 6 13 0xbf474446ae5796ea98d514c9954d4e2bd470117e474fd3265bafe0268c24f1232ed202f90b77e9014c6225c4b8c74b533612e3)
(br 113
(k 7 19 0xdcf650d0e7887b5398e0ac7b4b89e379064247b5baec530b74f9cc5d96c8b0a10b61fb013596e27d0d7645936af44c1fa46a8b0d579860e2af2752d235216694a5c8fd2fc4d52d808fd9296a66abe125462757)
(br 137
(k 5 12 0xa917e61d0c4055e2136f7489e929f26096ed317c2b9e22fb1c96a12df)
(br 132
(k 6 16 0x578a32bc6aae4abadd4332469a7d4e639830109eab92eb18fd6f85e9bd3663ba529098a9dfa2ed1d7494b928b1af6323f4c746563214bb8090d5bafc4db440957e96e9dafcd3868eaf9)
(br 140
(k 5 12 0x74af40f2df62a763150d5396f4d95e26cc35fbf46abb495c04a19bf21)
(k 7 17 0x4d82bcae2f8d664a6ca1a8a4aa4ac494b4d874af66a2f56e69a9de2173439098a72c34132a714ec34b43798e9b13661afc95976e986a3afd04ed5e2fa6c872b87b0be4354b3545e9bad85c87ec755e618be9b3597618f1d28cd1418bd2a31d0694e85f2aeaf62d7a2f45f0bbababc9f86bf48698a2bc5f5e8af4c90f215391d30c74c8457cb4b75f9ca2fcaf27c96c7462ae62301))))))
(br 113
(k 6 11 0x2ec45dbc4ed3f7f30d9f44c84972bf24a1fb3b12f454861a516222fecfced112e6021fb5526a86a2b018497b3c626af2b6213015f92e4ed5f33)
(br 137
(k 5 12 0x29a9c3449b5bca92de75d0d53bf9012e52b53abc8328642484a9d6f545d66a90963afc3ad4edf)
(k 7 13 0x14586b7c7ea136f2deaf2a4928eb3f5211d7312e25c9f2a48c7848af8a8b988d6e0254484a8a5dcd61abf027da25d98a7ea9c275d63acdf324c7848af7ea42bf86837ddb093c5d21764fa72a711c5ddfc2391d425214e5115398eaf80d0c6f97231475a2a62c35212869cc45f27489f37d11475fa2bc2777f2765757a9cc320c9d9d663afe032b)))))))
(br 149
(br 127
(br 137
(k 6 10 0x16d2d0fec125f310ad5b0c52bce5889aa26b516f8ab4e453b7cbfa798e0e9479359c98e97356ef33)
(br 113
(k 6 10 0x8f10d5dbe429d5ea51115db043055f2d53c9712f211055c52ea983e3f54328311bb88f2acc51cc2b1ecd3aeebe4164333)
(br 153
(k 6 16 0x11a2be3bbc8fa548a7a1897629f218b2d98a7a0aacd12f054c5a27889709596cc5d3110ada794ea0aaa5f8c50ead15062250daa5a5bec3911b58c51734374c74fd)
(br 165
(k 6 16 0xdf25dfa4a5ca30dd64d56596a8a29cdfa992997c3472898c34bb9692fa2c044794ed110d969fb053c411f5b7e9be968bbd0cdf4452f8092f688df86c745396d97911bbabe57dbf21)
(k 7 14 0xe6973e521304315fa59e5a3e6a6ada4288e4c20eb67c8ae3f54e2e5532b63d94a9090d7ca0cc15d8ab3a4572b46fab6836390156c97186a757d8c56cfa4c96a6194e7ca1abf2a637de29898282a42d11454651d6f8b397f2d56cf1466221be61ae4c1126ad504336c661982d19c88685ca0e7239586a74b4bf1bf831ae864665eeb)))))
(k 7 14 0x1512d28ac042b486f922b05304b757c5387cabd2d484479f260d3eae2ae7faf87f8a94597b4c23cb788834602af2b6bf15f5fab9292fca2c065eeb12508669c05290d3968438ac16aec720a2733556494ab6575824d54a4e68b053b44bbc492a22f9a78809e28a9da7c901585574b8b975a3c88a0aafaf9052beeb4c4abb1d7f332a264c9dd5c53d3d832435f26a8e91dabcce02545dadf))
(br 137
(br 117
(br 151
(k 6 12 0x12940481ae50908ac0447b951d3f84dc544dc26b623c8b99afc94a02970bf729354551d809292645fb04c92ddf2af1f2d32be93)
(br 169
(k 4 7 0x2ad290d7314b48f14e358a7928ce96d5d5b)
(br 171
(k 7 13 0x1052031d027291e280925849294b5035f88326c4dadcaf235bf8f1be37f06988af479065597e81dfc2e28317e6fe3e5298dbc6f97eb7ddcb794e65e5b5f09d56901415295c89edbd294058a4051d2ada22870511e1d866539170316e11c892b68645889a8dc494d257f33)
(k 6 15 0x1053c5032dc5f99a5ac44e515ad5096afd313f8862e66635872afcd53c4433354e3958a4b56e2dcbd8090d68853cd455c0d593e55a3159343))))
(br 161
(br 173
(k 6 15 0x1296386e4b94f574bcdf30d5f11d88992475ca63a926f92f18a44a5c5d66aaf4e49ab7e02928df78885849da23aff202df2fd093960a4bdf333)
(br 87
(k 6 17 0x10123a4051d44572688ff748be5f8a7ccd1d8290184b0468a02728b75698ea5266ed1394ce0a2bf337f8a563e15213c44b4b70d)
(br 153
(k 7 13 0x6899c5c98a8f0ffa7a9c5589318ac325298a9dfeab8ad47a5c2751eb7252265295397a61cbc8e959474f10d6f94a509a787e1ac9330cb97f8b92f65ec7126202c36287f9ad5a40572689311e4a8a954e25d6edf2060ab33c0d8221dbe618f6bf)
(br 111
(k 7 13 0x2d30117f05434829d235962569a25c91e2133125d4e5fdbc5458a14f2512f53da54a5f897d450950519989354e89321c972dd830320a3fe3a5697e648c1262bf26ede4b497c19694a480cc4b8bc4a7c854f93)
(k 7 16 0x14513261cb4f93942dc25210e9354c131ede2baa093b4a6d2315f2a71f249afc4bb065e4bd2532f694644b98ec126b6fa792f4952932501af95f5baee08360afc7b2dc670fc7c9fd31908a7a9c8f31c671fcb79cc0c529f2424869285f96e88853afe4a90a02f90e55fda42791ec10fe479feac8ffa0cc60618eff4ba5b57)))))
(br 151
(br 132
(k 5 15 0xed08ad7daac4aa28c852c55519aa5aa097916cc14c57b013e52934c5e881c557e3aa527c9a6c9)
(br 150
(k 6 12 0x5a4e52829cc54a7ace2a49ac545ba5e66a9856a5d155a58e32535475bf01222d322a37d1180c3452a2a37cd3869fe88bc4ed)
(br 118
(k 5 12 0x11d34e073112ee529449b04aa9cb1523a5fcccaf56c489153957ef9)
(br 124
(k 6 13 0xad344e30993958a589c6648c515a479327d22a914d49b5f8ad4a55f5bc0c4555a2763a27672649ca43602c70c9538ff62856b158e27315494aac756e15e8f9accc3049962922869e2d3)
(br 128
(k 7 14 0xa8cd42b66b392fa234bd9c90337c86b24a99ea3a37c6fd153931e6a8c9952f73d5fe824f53572c54b7a2a6fa7643567526ae4d6a2af9152f661847abc4ea5d7b354753b99d6c868d55062a40d67998d54545163b671ab49273531aae59d98f692765d672b49ca476a2a09e29a8ccc36bf31)
(k 7 15 0x192638df24494c75a22bd7e71c548eba4698b7455693261a45632f1544e54443262b5f2228aa6aa4ccc569ca8ea76789d24e55534c79162c92531d3962a283155297f175949d36d0e2bc94964b4d5313b8ed4488b94b9cd49ad066257c6396e2dd7e61c5462b949cba58303))))))
(br 167
(br 124
(k 6 11 0x1331396293394ac2316425fa12c10c5415019c97e84adc23d39559e2aa97e26681b164286c4404c55aa7036288f2fd8e579e240d3623ac75b8830c147b15a725)
(br 144
(k 5 14 0x4749a9aa1571d26a8eb5463af4af60c052510160c2462a07110537fb9460bb499bc50d)
(br 148
(k 5 14 0x554e93247fbc4ed12dadc34e5424888489578ea225eccc8318b2d3460a64919729da3b612c1)
(br 146
(k 5 15 0x99c14ad59499bb4e9324abb946460a68ac272aa6a0ce5454b447666f10f137e735b20b092730d)
(br 150
(k 7 15 0x3a4df394648c5639a237d86578ad132c52753d5b843ba57a23d5701175808e99cbc4315be69bfd093b48095a132c527305424ed6f8ff6aa94729d21be9ac05393963a6a81da3455b14b788a82ac9411d25b97e689730113c629be5cce4e582a12425dac1)
(k 7 20 0xb4d5ca761478a062dea54f6d2544c560869bc4c5adce437d8223ac19c939a8b0aa2905406b735080a3d358e860cd44796f35447b057b5463a71c167223b3981869a3cc5545fe3053b0a58293580c75be76869c15e220a2a672355e31d2033b5955f524ed5b9015a5033a4ed3c44d60260d571d8889dae2a8835b152f6918a6988f5b95ec1116bf1ff5bab85ec06c3331d309))))))
(br 169
(k 5 11 0xbfa2c09d7e379fe53c0c2fc27aba736f16e971ab2136f2feaec7080a2d4e5fb7d5b)
(br 171
(br 153
(k 7 13 0x31caa95a96b149ea72d331e59c8f38d9f5bb0641480be4b969aa2af14e2b45062b0139492b251f5f23a749150d71d809da2dde23460adf15e2daaf324c331462982d347bfc4c6764c6a2ada9224c378cf031ecb8c15016286fcc55222d6ebf)
(br 124
(k 4 5 0x11ec1283214c431d8b25)
(br 189
(k 4 11 0x16f2064db56c1ade1fd7e219fe38d6f63a5b15)
(k 7 16 0x2fe8f1bca712140d4e609e2df242ff1254c471b060614f03305167fafc81a427896f719155f9ca45a12c722a8497180a3a0870190a4aaf2ba92a02bf9ca9cc145fd058a9ca475da78903809fe848ff2be5a65e4a19181db50998d9caf95e5e5215b98a40d8e9892ea8c3437d052fb0d28affb69052eaf140599c4971a8a135b11d52a4221281dbd214343fd7c433fe623452e23d82d3))))
(br 175
(k 7 15 0x6b12547b8c4551ea74c55b1d2699615ad4f6f16e92abc9717e123754056b53821e4eb63264abfa06df222449f20ce8f2bc506ea22b7b9aa76df2f62394144ba44f62a90aa27cd845ed8244a62ac9f3118096a2b76b1ab61113154c46a91d652d47fab4f9aa89ab54b5bfd6138d034a45fbc50917e80c44f9649553e5052be4a515354ec9a9f3251515f88562c45cb33)
(k 6 11 0x31cd313653b7d5b05e6397eb394e1aca76fdbc5b60aa49490cf4131c2f37eb611a50d15490a79cd54bf2d688b141d2af2b6df22d4e5faa4cbb4edf33))))))))
(br 151
(br 117
(k 4 7 0x11917a8cafd2117e0fe6b2228ed0e024997703)
(br 140
(k 5 15 0x38c326af0e65dcec22d775b71d8c775ec276e3b1926bf50c9b53c50d7ec717a9db7cd3)
(br 173
(k 6 10 0x3a44ce02988c38aaf47eca53b1867e909a1c34d31414e54f4ed5150ec62cf154d54f5250d546ae444f9475494a666e3)
(br 138
(k 6 14 0x81bfc80c251d1fed1136e92132516253b0caf4cc4047fb048eadcb38abcc4f232516a7122bf819312da98a0255e6aff1fa26662cd2631d5d9864f53b578996393d3fe66335315164ae3)
(br 96
(k 5 9 0x23b0111d81a5292afc10181af45a51f3b8e93288abee3)
(br 82
(k 5 14 0x9b0fd5e85c9c64ec0d3351602749a2849017cc752d14e3a6867cabf21)
(k 7 20 0x11d21296c355f21b0128a84c94253032077f28763206e53e472bf4f15161a17ebd809d21be50d4b314e534e1a151a7af603031e2fd3a63a28694c0c81bf47fb94b1c06229c894c0c2c6bd81c753954d4508b81c45c6afcc492903206b9d3c475369d99a68d0c28ca1a648ecee06e398abe94a23210b4c0e02689f240e52406121ff014a622afa5a3fcf99090d206bd59d2957dd297)))))))
(br 153
(br 127
(k 7 16 0x62d0c31662e312ee90c5b8983ab97a30ca3a7874d0c5dbe463287311175b5389ac04a7a6ac12aeeb2a3313f457d0ce540d7e4b474c05a31439a9f28197b3d2873111a20a97a198a7ed3d8771c7498ca5492c2748cbcc5c6062b06af4f2a5a35fa2275c84bb8a9abaaa2b735182a0977a4a763f4de9ca13311527ea6a3f58a84cf587719bf15)
(k 7 13 0x1da3c47603572dce9262928aac55112a69dc96be496ee57cbfb38de8eb8c4248f439d611f0924abf37c92c846051e94a42ebaf9778ed0c92a323e6be4c4a285f55c74e914b053473b1be8ccd447602f912f535383f57a4960a55a6a24a8f4f6771d20b217191d056af9119887f433268f048b04d6df30d7f4f))
(br 117
(k 5 9 0x6b92d5cff1a2b78df80919af86291e5fa5b197fd0d7326294ae6a99a75b)
(br 173
(k 4 6 0x1c6bb22ac711571d5cabb4cdf)
(br 138
(k 6 12 0x24a0b131135b1ce440e62fd7f96e55490cf420d017f98e5fcc6ae305092fe4e5835f1bcbf4c64ae364cd317f73)
(k 7 19 0xb2c746084c54ea19f260d3e3a24aa7b39315fc047c93114efd1faa1d45398eb8c92c1480ba450e3b2930a29e62bec84476a2908a8afd83192322032553dc63f8c1b792e25e527c87cd0e435f1d2969e2a4a8a9c9ca82884cd4a7ca48925ac120abf484969539a9a7318c9f2ff1432cb25484fd27319a78d53f471c84d37fac63f5f30d))))))))))))))
(br 127
(br 149
(br 141
(br 99
(k 7 18 0x266266a13ba12932b4132c53ba327aa126faacbb2665f1ec9f1131ea509015599ef38ca86999ca14c24de6a1334e53f60aa7105465094994f89b2c749eb1f1d2285053954153b0c1529991aa77a9be7086f89b241774f26533425265794e89a3ebf)
(br 95
(k 2 2 0x226f9)
(br 195
(k 6 19 0x619ec62cfc37294ab27e6316378a7e6598a99aa655a3e3c7263799c8296c619fc899eae516a4d526a998657d9247de2f937c1fd42f30535a862c1602596328f9e6eb)
(k 7 14 0x15f6b29f7713f5de2605b3d8f131ddd7fa1884cfc8c9e37749a3e79dcc4167e1e29333c37be4eb1e2f35795118c8996cfe0de635d82d9ecf9284c96f83fd341fcc679926a11e24054a3d67e6789375b3499a267886361be6ef5f047bc4c610de64d44059a7ca3ef129af5282e53ccce5d9333cdbeab28630cf55799e9fa9eb2926848ab799cb4b))))
(br 99
(br 143
(k 6 11 0x59d731074312d74b0ca789b0477ab24f1284bf9ccbbaf8a0ba4a73c4f55594f07bc3ab678a636b2bf4308d7f33)
(br 95
(k 7 13 0x15b3f499434e5049ba4e142e9b212332d1770907d74943418be3c50939a5c574fa0e6e984a1680932c11e232d5f25ec624ee624ea629ee99788693293126a7a1865d04e74b09318a9aba4f142c17e9ae13d91157ce933874c45293c51d4250ba1ccd13)
(br 100
(k 5 8 0x4dc7488bcd093850d09b7e90d4654e20ca75693b8991d42d13999e6f5)
(br 153
(k 6 14 0x2acf110174c750926b050f119ae4e10ab415d26f99a508ab799c2c50f337d3f8ebd47ac2c25e225cb0e1ee0b0d1e24860a7095a88a124461aa70dfa7ad713)
(br 137
(k 5 7 0x2dda4bb1064b94190e4c2b14e50453cec4bd95be20c972acaf798c3d9e5f3f)
(br 159
(k 6 11 0x156a71763a467bd5be3d4e95cc4a63256ee6dfb191923af139478bd686832228c897a9d437aa4c62a227abcc8c8e92e5064bcfd53b0d0b)
(br 165
(k 7 18 0x1eccb0e94a4b3d4437c04a8d4e3aaf87ea9e9326d678c9774125aa0d0d0d44420ec65448ec85111eac5395e6446a64647b1213ca4d965dc3cbc49d3968686a9c829e286a6459c67acf6319f7323b5361d2125a8cd7d0623a831fd1125ac579b7c7497253874a4c7f16749bc4a7396863a47757dbec329e53a221421dde29c996932bc7a9fa545e670a7224d5ea78c9772f)
(k 7 18 0x4bd4cc32ac398b6f3196a53044b9565daa651519444f378e4c419ea7899e858b920215b4d3ea22678e94c8cf84a0c5cb0cf639862a4c4499e8330cce23278a24b9a5c7f42478d6c96b3c619ddbe14349d7cdf1f8892bc969fc5742c3a556468c13787d7a9e2930f14650944a0d962431942470a949730ce5186356026597290a22f133d4e126f12bcb916c7f1e2a710949b2e5f63))))))))
(br 179
(br 59
(k 7 20 0x55d746f186f12333944410c9f1faa74184f95e53dcec69cb7d5f14a1e7193d5536f86190c79a12afad8f12ba5a0df319eaa1ac6af0cc8f26cbf2ac8354d9e30c7a8c3405e229d42df3f8b1d6ce630e3e49d2c61886a5a8fd2c88a32833c57223878a3301568834d9114151d13f43107195fdd20df84a9d8a30c3dabd7eeb)
(br 143
(k 3 3 0x1391063c5e6eb)
(br 137
(k 4 8 0x13930e7eabe1fa5b57dbe16cfe4bd395dcfcab)
(br 113
(k 3 3 0x4648ccfd11)
(br 121
(k 6 13 0x8c90c3d83731506508261587b0f8be20d567a878c055f4b0374186fc6612425012f49d4168a9c95eeb)
(k 7 17 0x272c30a561d2c4e6328691984909a5aec619195dcfc405e231632849f252e1a1ec50e3a7e9f23e62284b44b93844d5e3011fb0d41867c7543a99eadf232cf8569ee9616b1d19b191c2c5264e517b05284d5119a1c35065faa64050d61bac8ca225fa1a8490d0ce23e7eb99e311424d521ac57599693))))))
(br 59
(k 7 19 0xa098671888b0ce35383d98cf31010ad267299e5390133c63142a756ccd3d94d3a4f9978cf478a129ccd3d4fd79a5e97770fd38cf34b94b334475d257e2671815b8cf93d4a0c74579568f1c67499d123a52d1628f379932757a1fb1d445e247490ba4f57994385a5eef3313333c73192f3286c320c931fccd266c52022b6326290d6a90d5090179a9eeeeb0b71f29e21b5f9986290f2644e5eb99d6df)
(br 187
(br 165
(k 7 16 0x50d4f2922d8755ccf6bf2225f84764ccf3da0c49a665f06399976ad9411cc68a0e3a1c4fd50d498487ccb50517cd13a6223d4eb8ca3c425263fa864dcbc678bd47a422f9567ebcc8c8bb2bd09394eb2fc75b15aa3f91923c5f424e53c6224ccbb24dfa19a569d6af1869739475a845f3f47fa1872a5c48bc4bb3865e4646295e55a847297de6a7086cb)
(br 117
(k 6 12 0x5fcc31874356cf364d871761ed19618af798a539a3c4cd5e9b0e93a9427c98312b33a1a5ebf119669ca4461a4c97e2873f82933628cd6a942405e6a7)
(br 159
(k 7 16 0x2be798f315653b14a4d0c68bf63a0fd5594e67c752f57e124cce95850133d3d3cd394be262b4a70eae93c62297071d3c88a3d8a978be47470c4478cbd4ebb08f29e3a74949848e37e9c2af8a788abcc38ad7a92d62883749c70b0c33a471c052e709fb19)
(br 153
(k 7 19 0x14d2275f23eab06333afc16e825360a2a57eaf3cc608fd224adba543a096979b4e5e9433f5e250d6d969f229c6297e5a98231592305e6505f2892f4799d32d1ec4abc62217ee94b4f93cc225c7118495f444e938c4d94ec5909433d47498a7aa423a4df054b482af61a57c44ad74126b492c288ad24b6929c9274f8988f1ea74bc61697)
(k 6 12 0xe31e3113d50d2329c8d59095f88abc25ebb649567f33ca09354f622978e39090d9c9e211f11af861a3e1623a53bc4718e385c842fd865acb55e970b6cb)))))
(br 143
(k 5 14 0x1211aaafa0a7095f8888fa5a9f333ccf15cc831fc999aaeb)
(br 51
(k 7 13 0x119aaa9cbf38c731fd0b15353b7ceb15557896aed214b8fe25abb232a77583ce32a9a9dbe1a262c45094a488ba5553d6661414bcce275f14e177133ad1e25dbe798bb4652917c78b445dbd462c045dba462bacf3b987194e62e22849bebb64d0b25b333ced73f)
(br 43
(br 195
(k 7 16 0x29a930a749a5c731fc89b7c193a69f2836f86e5f936379094b52f0ea2c769538f561b7d2f4f25214e49d35114265f4b12d186b4a3d0b4ba960b8a60f93e399e73317eeb22629cc3479364f8836f831b7caf1fc4252ebbb988c94ebb4859342ed63a51940461a9c9b24d2f64e9623de60fd47a5e663c5d73f1be788a797a677f)
(k 6 11 0xf16fd3d732323c555b1b1689a5e106df1fa7a95e3196c20dbebbb9cfc1bf51b9e6c5552ea0ccc50e32eb))
(br 195
(br 159
(k 7 23 0x42c2ee26848fd8eb3614ebb347064d93e38d5e44cc65458649a3c5d8bb3d97288e4c6a94c1fac553986df4bc5388e418a646513226a714f2f18c935d88325dbf73062a0c61a9d7685886425c61bb276b0a724c5db7ee60fe8f1caa72bcdf61b274b11e71936f32d623aafa3c3de4c5391f6b3cd2e3a55f331aaeb)
(br 117
(k 5 10 0x10952c538bb30c88a9d1e126a70634bccc53b0efe608a76f90179d7d73)
(br 153
(k 7 18 0x2235f2943e51a30ca794d88b8cb4c2462be4a6bd4f116da68c353c7457dd260a7313478732da3c54e899ec93c9862b8cf54849c96958dd27e9eaa4c14a69f34115f11bc478a4efe12a898c32ed1ee911eafbd47e9714e0e6294f51d97a9747abc1f34121a53d34a6d552e505776b1854bbcc53)
(k 7 17 0x10d0af3dbf4f118aa548509176869e2f90fd5d9fc619e27492d505c649a1611f11232a6ce4f94a423e2309436be29e4229ce5126bb97a5c7eb2ca7874cb513324fe18b4f858b1ce4fd1e521424a516d7f5cc6314a9cc4cf31e2f953b7c3e5864bc835d8a49ed267988f4652132c31b7ca8bcc9ca4286cbd4f4b))))
(k 7 15 0x432ac25daa53dfa848afa0dbf6321aaf414649691ab054b88f105719ea345e6789114364289a5c82a1a5e626af131898cd86aaa509e6dfafccc88a1aeb2be8c9d629875b462284a261c68f2bdfa3c4789fa7a85f733250926c88ccc78866c46bf136f97357c75a5319232e3a1cfc8994124cc350ce364e7f2f))))))))))
(br 159
(br 113
(br 171
(k 6 11 0x266ab2528342d2128650d010e2ab4144c5927aa3d0b8aa9e1767e8f5749e72d157318990953c89d04a7c164297)
(br 179
(k 5 7 0xfd4e49cca47ec743f63264c4c8ad0c5059228e332f)
(br 187
(k 6 10 0xa0cc49ca6b19098a9f265044bc651e61de71312e20aa7898aba1825e8715afccca1abc339070b20699a872f)
(k 7 14 0x14f54d7311935462ab5768f2669093b4263285a8c9c9293f67674aa6858f699dac2832d89a66b7ad694bcc8ca4248440f2f192add230f214558b4a503a68bd7e847c4e724ced632519a1816d9216e32bb0bd6369e5ea72524652955676799d269c30e5a8f17d6f64e2685a664848ca06c9cbd334a444e4294e2c9edad4e67))))
(br 137
(br 105
(k 6 11 0x23c9b2ac4191e394f54d8f55788f559a35729e2b44cdfaf542d1e23d1118a419a2fd1c2c1ab8cdbd4bd344e197a5c628d6c594214e9e25a53b384dd9e5e8d8be4b506c7)
(br 171
(br 175
(k 6 14 0x8e4b89091d0679a66bb26c0fd0eab46cc32aa2e33340549574e15ecb0d04df06f5da1e5a21c97394c39886199e368f)
(k 7 13 0x12d22abb2bc9330c9b3e47b1415d9362eece5a9864b69e8edcc5d8f15ccde50a3c6389da1c8ab1e5a90a0614196a42a7a3abbb9a0c4d9927296a5d821ab46fa0c930a574b0c1faee9e4b4671057497a3d8a162b0c831927aaed1e972ca8ea822ec82a833320c4ba64b56288f25a8aa1d215c882a1da2ab))
(br 99
(br 100
(k 4 8 0x8ebc52d3cce14650527296a5e4bde6f5)
(br 151
(k 5 8 0xad378bbb9bc42f14e16d7a5088b70c649b0f13854e5d9329d9e697)
(br 141
(k 4 7 0x50453a6a8ec153314ebb8e9a7a32a1b06ab)
(k 7 15 0x4151948437b0c88ccc2ec41cb4aaccd1d2c5ea4741ad2e53d42b3bd55a988a0c65052aa9ccb44bccd0115a4196f4da0299c75d22c6221772d1c319233114744b63afd629731bc78a0ce90a57aa8572df26a314f526aa09d256dccb7ced7b968c52b6622acb990bcc26adf3852e8882b6dea984196e9e6193697968f511654d2f2d12f317893555965474538fd9b24d5b23aab3966743))))
(br 179
(k 7 13 0x3d42b4d50df392cae95d8f523d5e4d94155cb4d13cc584b5324d13cd395d9361e74155cc48a98753cadd05355563a64abe9d91d2d5453953522ab0d0472b26624645da82649ca6f2aa789158cdce5ea7)
(br 187
(br 85
(k 5 7 0x2b447ba4d14843f51e4d55f53e3647686a71a2f3)
(k 7 14 0x689d237d074f0467a8b68f05b0e32f3ccbe3d90661d3347874a3e9ebb26c324bb1ca5dba4be31506266234785f68b0c6f9ea292a7ce63a64abe474f13243f62b41988555e2df64c7f4d45566b192bec9d064207faa9bf87135c3d7d3154482a2b412828ed3e363c4456c3414d4a8c154f263499984bcd49acc55f30d1b20aafa3672a6aa4cce86454f5394fd12e37d5d7896a649cabd0e1aaa665ea7))
(br 83
(br 195
(k 7 10 0x4f5152322df059ac6cc93c454d4f9cc74386a64d553272e18c8a8b7c74c6e827286fb15932111d7e85b5ec5b6835f8dac288ccca9ae63d4e91bee18c83a52ebd284e17898d59470c057b54539526832f)
(k 7 17 0x1058ed6d012828e9fa3a66a828bad7d8353ca7c7666df1418c9e282905998fd3d5922c35f80b064669e299579313178a6aa49154d51da0a0a4d55650666a7c6cb8a6a645194d63a2bf3364d0c7a9d33b23a8098da0cbc4760ae5))
(k 6 15 0x1869997c5bd8a30dd2689ea4d88f2f0d63a4bedf3267b33c749a709b74b7d865dd3c324c329ebb7aa2233cbb1eb334bd51465d24ccbb62a3c3151eab35ecb8e968adef3)))))))
(br 161
(br 83
(k 7 15 0x3a5290e99aa9f1b232233358da2ab5ddc8cd9c8d8fd47632475e28acc4c723a23ae91fac516ab927c56b863272cbc82a3b33272454b1c756b4c66663a128c93d23af126511978f1b3907010a694d8a9558eccd4b2672f53d094656780986419cac9)
(k 7 16 0x13109f8c9d28a9e30b2bc53c6fc0509859a29711d083aea9ef5344b559ce98595698d5c52c8b7a98a4ca12c71561e72d5a5553c5052528ebd4d12528eba52e4050e4751112e78bd478ba58f332d64051e4f95b63acf2f1a31b))
(k 7 15 0x1871959c988f537d6b8c8a9c65d33b20a6387ec55eb33097809018ea9685a5212f3334e62223011870bbbace8190320641a5e321561571d1571180a525cccc836390509f6f973518fd41ad7192432920a239167e9ca559f22f7735189ec1531504a5b24a5c65871b58c4e63a4d4b9906f5276d18ca122233132f35595d30323a46dea3c52166c3160b1b58509446024866264ccd4f4f))))
(br 113
(br 151
(k 7 15 0x1192fc2657f03115aaa3a7ea1a0dec918c7116aa926cb79fcfdc38c92423d593034d4a13f6e644d5e454555151b85ea2ccf030f644cce22c6f33037d5501b1955999523babd7e2fc2952645576458bfa18af51d8e32a709f818aaa2c89915133134ecad98d762b71547d4944d5e2648f8199c935f94757)
(br 143
(br 67
(k 6 15 0x65a7294c0d3b2bc4185da0ca34cc534259240c26506bb2f4af3cd1350d2917733828aa95a672aa4cd522655a969d260aec5da26a1abd7e3cc44a8c57a07092ed562bccd17679c15a357)
(k 7 15 0x32c64aacc157c265053386741abe32d566087d47afe0627cf34146713927ccd9999615af6ab0e53bafd5e44c265114f8e68995e31afc47a5a8290321aac7ca0d761dc3e4c122a4333aad930fc7b518831825055e3dafcaf57))
(br 133
(k 4 7 0x20621ecea7a5a11e94a9e973a6af43)
(br 153
(br 150
(k 7 19 0x44c53cde8f1fa586229ea8c673ccae886d244ba55412e45fc054d3d4f38a9fa7484bcc4f99085d92f312bc95888c11014b9731112e25d0147c54a4afe862228b2924a94d80a5e9e1576126c98a2a6715e770bf1d83b5da5e27572031d)
(br 142
(k 6 17 0x50c5596a50d9282dbc5467a4158a7e94129cbf40ce53257d3e6862b697988978685452f412f56f8989ea86ab54e6a29ca5a7862c14a9cc535b4ddc899fabb8a71367ec14f33e69f87)
(br 187
(k 6 14 0x43498a7a6168681b0eaba2628697314569e660aacaf12ebf286b52731361c5585fa5d1251d5e822b608697bccf59712e80d244bd0c4252ec514f1382c544567a0de9789886d6d1582a6321)
(br 83
(k 6 12 0x64c3420b43808fd868aad7cf36bc53c3c545dc4c82a832105fa5d6f8a93e5565290cc464a6261d0590d3c3f62a67)
(br 171
(k 7 15 0x2acc5545434a44f480b24fd4d44792e9aaae2a1573d90862aacfd89d04a094d07670a6280a86316129ad062a4d43a6b660d050d4c6424c6524c57abf21a4444aa124595550e0297286ab1fb138a880a5c7a9575b45643050978688717e4b90580d0c2693d2d50d13cc911ea34b9737f8a91525e621930d3b9052fc4557e80a62971de275f)
(k 5 9 0x8f4154152421a8f11f13afc552114f86a8caa8be4057e672bef3))))))
(br 59
(k 0 0 0x0)
(br 161
(k 5 11 0x40c53ac72932f3153d2d06725c5753d468189798abe5fab757)
(k 7 18 0x10328294d5d5b3f455d2f2d57d05081e1d390fccb9488a91945457d6ccb909f2b4a9d39b796f96997a796f486622b92d17e176fd4e6524265b634c44650d7e9d25fa2206755d05192fe62b7c0ece25a87226219313450eab129a0a0257a1a82a6a28e4216b4f23c80c265a9712d4b888a5d13435634785e25eff5f13d90a6240e26bf28294a0a908bf57d6eaf3b07b4b91f77)))))))
(br 75
(br 137
(br 105
(k 7 12 0xfd30e4c5fac531cbf0bf7ebc455d115fa72e108fab915475faf5132e506f22ccf31dea688f119f2d464c77e8d17c88ebe5834f056d561638a3a3f5f24e857728992f58a384948f14cd6c56c54f97a89d3d5a32f)
(br 87
(k 6 18 0x1e32f4ec406bf3312f6f9d29697e7a91e25ae91ea35dbcbf99e1c978749dd2d4541322c4d91cbf99a767c8f5266bf1829b2b868dfcf520ae935899dfd26186778593b4bc45c2c6f5d9e757)
(br 140
(k 6 14 0x1174f15aa71177b20c29e86f330c5895a2728b53a166789acb726183355453d3c4fd4a4679072da7858b3c5698ac79d92d272629eb5d97b7ca998e3f52d97abe8a91ebb0f567951bb921afa5303)
(br 104
(k 6 11 0x3a4f328633a9e79aacc31fa8e96a56a02544a71d27f5d93b7991d6fbc47cafc94894ba454512fd4f46f525538e9e705)
(br 95
(k 7 13 0x25f2d15a9787d509115ad5ca715a1635d53d163f47ebc532262fd4554ec72ae4c686a781f2a7c3aef5514f4155c78aee5e4bd5747c0c9d862aed0d88c847ea2a90a228285ad5c762df2d8592d5e97f11d98bf5692072f2d311405e215b2f3f50b2eecf5a5eb33)
(br 98
(k 6 12 0x81c448ab7cf53f453cbc569be5da224cdfa7498212637ccd4f55d04c708323eae3d4bb23a98ba66626cf520dbe0274f444e514f999cabd9765f0269b20d8f2d0c199874b1b691c2c19692d7ea2b05)
(br 116
(k 7 13 0xad3d4b554d2f05ea2d5b2ec6199e3a4a5212e3697a91d4e96af10c39993960861444e52af031de525dc147292f2655a5596a2843f55ac7116ab3cd823048f2b4835d91d54e632d266638bb50c3acce5acf)
(k 7 15 0xabcb4a2a5a79a1a9a9ca7cb1ca1aac63b3c3868231de290a0a5bde6454c76f9caa72ea7893a72a5a3249cc750d4d4a7a672d335fa07ead6393326c81b3cc30458fd5a55b1e868284a4469fb2d56952c729ccd414b5202273334db0dbe286c7798c90ad789524565ac70a74cb0c64be65ef5))))))))
(br 195
(k 7 14 0x8a8bb1ae1a24e0252e172f2c64b5be479a63d461a9e96476064bc28dcb213f529344df3c4a6a5e29dbf1925e9094d5fbd6761d2bf0bf3a4f660839afd1e6b25ee13e4a32424a53920b1d3e61a4852f1578ea5ef13e4e180a6e6630c134647b33c5cc9b1ae5ebf20e174f)
(br 83
(br 157
(k 5 12 0x119233433548cbad393f4aabe4df3cc75b447e90579933979be339210a363c669e4bd7ef529f01)
(br 161
(k 6 16 0x3944be9682aa6a4ae63fafaa0c744be3b2957c53e3a82a6232696bb8c940cb54265f0d1335fc54a08e1829e2868a7bc4c93e63a454f997c04799e23ccc7ae86fbf61aa4aa719)
(k 7 13 0x40d6354c5dd4626d86d1b36b18e181919a985ec0f2f4f3cc6f8e514d8cd8d9b2eeee7089ac64f532515798c737ea75b26a6a8bf4c63a7ea0a94a92079cf482d3eb67cc74a8c0d5f177a4c55ea2ec2bdeac91ea74c143dafe1a0864dc75a343509444e13e60333)))
(br 95
(br 157
(k 5 8 0x45497c34406227a897c04c14a6b640e875729f19)
(br 153
(k 7 15 0x11d262284a980a52a48bee9252e110d1dbd50b11d7895788a12608a087522d3dab85f98c754974845c751563915709fa3f65220290a6b1d5ed491fb157ad6c8a8be26a3a2b6ae8932f9862dc750342d0d525d25fc8ec2deb43)
(k 7 21 0x2d6849328690998ddd5d53d414a409980dcd8b66c9b126c3a58d3b78d6d18749ea78d6c234f6c6c9afe254525274ba1919405d624e0646469d3d035043b40481c2486a658e34d6fcb8b6c0c951870158ca4a03533ac24e02b19a678d6eaf2f)))
(br 65
(k 5 11 0x404809ea25ac529ef540c28dea11f2d8088f5716ae9859a24fd0cc7)
(br 77
(br 121
(k 4 7 0x1ea3d59e84957334ed03)
(br 157
(k 3 5 0x81bd44b6027ad5c67)
(k 7 21 0xc32420e31d1018ecb5092d45565b21525d2315f27ea527084760ae93e480b861b335cd6b23a07974ccd8f5326286c0c649e267a830b1ea6386fddc6f84ceb1bf6f1ed463a529a790d3a417eee7a9f218ee9314f53e602554c986c7463911475d2435a26489cd5d1d3e57f7aca455c8e57d7f5bdea66e1a2fc56660df63bd511344abba54f818bd53503524789d2475297a9c204d8ac797d0c42e5e8199f19)))
(k 5 11 0xc915a86956c54a4f13cd0318a4aa8a30e1630e5e9d9e681bd478a0a86b4519)))))))
(br 83
(br 151
(br 95
(br 124
(k 5 12 0x8ac4c11aadaa9fb0313b81d4ca9b8480d8c9db2463a06f115589d0d0d)
(k 7 18 0x15f1148472c7c8ec4c7e8c631d45a188ed0d734055361e9621b43998a590b338f8be47d7624e361ea72abd863c6074d0dca18f15566650e9640519252f526456cec45b845055ae54258e1c3332671359d761e3538d85f6191f44e07150f1a1a2639431dea89d548fa42f18183968654606c766c5f10cc3a58a7b1e363a5135d943455c331))
(br 165
(k 7 13 0x7b28480ddc8c986999336f9c21fde61e22bcde8a917194ccc963d6c88856c35928496a1a5353c4f322b5d524d18cd0c80a1a8d9ea8c9422367f4c9e63d51d1e23c653314cc509e35b63d3ca68f2ada368a93a579ca3bc7c295158ca06889461cabb18f031fca33c63ea488c91e9f87)
(br 55
(k 7 16 0x344e93d499c4c8dcc48fa368ea123ce02639538987ac0cc7988cbad872c4ed244dfa3d61a23ea68a33b66df2c9236a78af46d6317e2a46cd17c88fc0ca346d4f14f8de5e621771358eb6f1163a791b8f8be535532ef638a8f3455735dd7bad8bab1e6319)
(k 7 13 0x1133d4aaa3e65b25350a5a78aac56268fc648dac61fe062d9ca518e15d83e62b01474e53f416e82f52066fb159231d432f68985fa18f5819674eaee5b101a1d8c2dc6de22c6c72c6df15d5ed098aaee4eec69096ca7a26a4c6e33732c75b))))
(br 153
(br 195
(br 137
(k 5 10 0x11b57c8da3b77145af8c93f68278be43f6aa2831b4d505384e5afc5455636bf23eb7a76326becf)
(k 7 14 0x678dc82969535298e89f90bd49b14a46e42a591e5197e88c04414f6af89b5191ea5c348dbe44554d3aebec4a9e5f94b2eccd5248a8ce2ad8e2d5d651b14f114db78a3a7cd43ade6e1299052fcaf9c31511b829925e9c2a52faf13acd629ad517ee94ec67abc3a69a670af74bad032be20a6f57a06f329667a8d3629b5f4742a36b29abe32537413c5f31f))
(br 203
(k 7 12 0x1291131d415490f38a8af8ebd4456bf0d11d5585b4146faacafc6c55c44aac76024561a3ad1b4557f432361128b5f9ea518de40c57deac911b52c143a63af16390546c4163aab6fd3c889be4a51d1c3158288ddbd9f37c94d7de20aba1b1c5b2ecdf17157882dc5be5ad7e8313)
(br 211
(k 7 13 0x3d4ab19e19a2a53d1d55c14afac688a2a89bc456ebe78a266f2868f95189874d0c33c7c9ec4cadcd60a53d13b48adc150153d1b23e80d0d0d4c4a18a6c7e0246deac913d82c4ebf77143b7890c346fcc43a63b43526ee4d4988e93d6ee2eeb6c7c746fd7d3b21b29a787b3263f4b)
(br 187
(br 165
(k 5 8 0xab15e8f37c6f2920f6eb8693574d0c50d011e6f54355b8eabf4f)
(k 7 25 0x5f4649c34121a1bc493e45f23c1f1ac31abc370cd6f64d1b3ac75bc479a6ca316e3e3e4b8c053120ae9436861be433cc9347e9e237052b450602c92d4a8b954f89d7c9ea3a869154d503436861bf1d0b71b24e9e46c4d637055249c9fa8d977411925dd7e260c5a091b788bb46e0a678faac8e95b89b465fe9e81886c768616c14ed6bb57e3e286e9435d64f45ae231f1d3435a55ebf))
(k 7 13 0x47ca523ecf23e86d6d151018fbc5431367083dc7deac9262504c5a1a1a828f54169e444a0ba464c6e3eab2de4051da196f13eab3c4a38f8f32b705202f1a7d2c3a5113d8891ec9894c4ddacf18f96f2a244c7d69a1931535053d6b64050d3d62a53e36bf10db7874a3a7b202f328d1ba79bca19051bcf1b7a9e8d9bf13)))))
(br 137
(br 173
(k 5 10 0xa7855d0d1679af6b9945276f354d776f10c50d065c5552bf4f31f26d5a76b9af6df)
(br 161
(k 6 15 0x4a5e2ab3249d39427267659fa568d132de22a2cb315f25dd31749cb031517c8e540e2a67afc8ca9e4e472cd6ee16ea6c5c6c81a528e931b7b7caf252989292b5010e59adde375f)
(k 7 15 0x1fc1be63972323e66a7498a4d6e7772828da7b1f1292da62419563a5113f4df8191b2068db3cbf253154c55d3e6de31d418fcec4545beaa72cd6360bbb79053f95e4999e1bc3d62a7c95a5597e670d650486bbc3c6cb4a42679fadf9dacf5f1be20a8cc750154e727eabe40cdf9a91923662ca6d24e465c0cfd282a2c6cc3d7df25bc8c96a9a8f24a53adf3946fc6c9aa7246d3582b1d9f4f)))
(br 141
(br 161
(k 7 14 0x3a54b464c92330126a9c93e8498a7ca627e9ca8e9414e4e54154b47e024e452a3b354c503052d966a22dd68f95181aadd377105729e2a0a624c55a5dd318e8c5334fd4c44d4c7558eb5fab632648f14760397)
(k 7 18 0x9327a466769c91954ebe54e62cb5ac8089ed46e7770f51ea6fcc6ee5fd2c4669a20a8d4f51d61461e323cebf4d9c901486764654d949294e43ce73016785fb145d6cb5f52c5de3b5116f9e890d95517ac6463aeefd988c54055f3f5293c5f34f206252c5464f133ce93acf95ef0ebf8c3996c35cebe79a6a149b58632da6a1bebec9e1cab2fd4b9d8afcc6a61ab415ccf12433d41454535b998621d4eef1f))
(br 161
(k 7 16 0x1552ce709e66f98e2ae063acf3849faa8a9e57e731921a9ca7aa796594a82e90c575c045bd5121b398ca82aea03312062071d4d49d64d6f4455f3967227283518bf57a126485b3c4e956c789d3030e59cd2d8f1f)
(br 143
(k 7 16 0x29b1ed63f91f4b19ca598e4c612475e231cb1678f18a9f2a31d247911176e92856b48539277011d2f151baca5d6d77082ba464b9414f0eeb1aabf32e96c30908b683106a3639962ed6f2bccf22ab5b1e964c4e9bd9413c4bfbbd4c64a0a325f278afe8e8a9d34a9a83314a4eb1291b98e3fd2dd21550d1ea9d394eb19e73032b6464d11bd29484107158c9429ccedd6a794d4c606f3)
(k 7 17 0x2fc6f884d8c79bac8ab7eb632d7e4e69e81953109a7d2ca7ce4a7d44b7e5e63192ca86a22163678aa728297e75852c64eba09f284a072916f61cdf5ed4b6583cd7f3a55d4c56b3250d6395e465d76f37eb681874c6428d8f311bea5b3d5b3e69f21)))))))
(br 67
(br 179
(br 137
(k 7 21 0x1196faec9b0dc5d9fc8b1bce532c96982c72ad573c4893e46588acb434ca4afcc55b6f83596ede55906314833f4ababcecbd92d10655d5d762658eafc7c57aaf430c7418a0aac749f3299d9318fa9f03182394f530676d3)
(br 161
(k 5 10 0xab20c9b10c8b16c84a2a7c9eabf57c8cc0ca0a5a4b6324653e46481afccb3a6c62b6fe466030b)
(k 7 15 0x1290f1a5c6421b115ae5a788cf74a06689ea3ace94b488dad038c96594afc869317a9a2749e6455093cce944652cb22aa28c71aa16dea80896c06e620d96a3a58a3c19573949f0a6b7b1c20ce9ab883b7aec8a8b9789ea74adea7a8ea63d47a8eb7495f65cf43a683291a2a794194ce606ad855c545d91975a5272a0b5b16d730b73b53c4c68294c0de71f12d3ad0663b269492d3274b5195581ab70b)))
(br 195
(br 143
(k 7 19 0x16b196a342d1b26b030834cc4cab42429ac1384bd3d48dc557e2f9e2679f21d26155947331723951b9e865d067222b7b3ad939a8eb2fc4f8759cc9ac54609ec635f94c218f6748757898226abf759ac74a2a40d82355d69b17ecf0def999941b984d94ccb518a8aec68aac55a6ccb798e932ca09039c9974b16af3418bf0f5a0be427af9a0c562660c5d9394b70665a0c6b2530344e1757)
(k 7 13 0xe9147573ccf920231c7aa031ba7ade68a32bf0938ca362031b436ae4e606cb18f0b2ba4a42d97ec12cacf1298dbe69e5fd1ba9929b58f964cb4a2b291eca785fdb62b2d177531418aa7a65912a29f290c6d0babc4c55e027a99e2af0d0e560c04f34d993479f234cbf44469d3c818e14b5825053d5262a2edf35733e2733))
(br 203
(br 105
(k 6 12 0x3f455e9f21454f3445734644c95780a125796a8cc6d0b29e1aa7cccd4f29f2d262fd215291f23595682c6c80b06af13)
(br 140
(k 5 9 0x29ebf20665c6cf337d5d06fa79beb9c4c56c2ca790341a131f)
(br 45
(k 5 11 0x2fe5ab9c4c9695664903789ea66e3672c7c46d7f3b2870b21b63)
(br 65
(k 7 21 0x7323e3d4e9aba022bb3655a8d8324c6a8e665dcc63bcd5b0729ea4c5d3574ee3ea7ab6c19fa84aec1976b3a63f0323eeb07cc7c8fc54fd23f09519a222b1f8190175d0c3ae3f0b37c4b5311ed7640d8e299e631dbf1324363)
(br 85
(k 7 13 0xbf4cd414044797f1532c55cf55f8f565a031b2de998ad8bc232066b1fcbb236f324eaf131d2404c98488d283311d5712a269324218a65062651be47c9a2ebab8619d8bf1f286267438a996c5ae6bf888ccc2ee66818165193575997574ee3e9f)
(br 95
(br 117
(k 4 11 0x12d609f31f1f3435957f54c298e71b4ed5b)
(k 7 17 0x55cabaa73b5cc8997631a76c1a131f07b3e48b32eae679574997339a131b098c86ae9487b07e264f60b8a129a36c706bab93b8aabcbb8f85355d1b5a5293d6fe2af01446b625b5757d9b18f413c4f589ccd0b099ab49d2a58e31cad18ea93c63622aad1eac95788ab1d3f431ea748bb8d99623e630e5609e27aa2a46df23990c7ab3eaf0313390a062e7018da1763))
(k 6 14 0x1771f236cb42d6306f11f33196a340e3e115379ac7b32c9326e26324cb3e6875f56c748bb18ca3177038f8dfa18cb89ab773226c7267af)))))))
(br 140
(k 6 12 0x37cb499e69d3c2f936668bf32cfda78bf848ab6fcec65d2c5d99f1b078afe870b196b799e5d880b2e375f0837a9c278a131f)
(br 211
(br 105
(k 5 7 0x3e44ecf58dafd0b1aaa79294ed4f17f1b42eaf13)
(br 133
(k 5 10 0x1135fdbc4e63e1f31f788a1c7e5a65a2a11e3699a2757)
(k 7 14 0x12d1ea86afc56d7f57111a584c96b1f35fabd2ceb519a22bf4d2af292af352736b818ab79c7cab8f994a0225a9940cab25b094e47c8f94e4ab3466a424eb94d5e3f430c7206a1afe9e2ae80afe1247d6a414a7d5d966fc6c3e4832ad03a7af653dbe16b88a76b54a49da534f20ad137eaf132868f94326a96c7d6b4ec96a77130ab4790144e3f5fab94f4a5151bd210aad36aeb5a771fa58b733)))
(br 143
(br 171
(br 85
(k 6 12 0x20b4d2fb153c5311d2eb4245f8f332cbb2b56a2eceb68a128d1d61a28da88eb66a62691d42d5c2425d27a8f36891578839b45d69f21a7a90d848ad6890d3d4a3998a089e26f9)
(br 95
(k 7 15 0xb5344398ad0a9af90ca135b260567315ebbad8239cc7b31d532986ad4535284c7330a9172549ac3b219d6c9997030f9444cb284c68d9822bd333d97b0fcbd95e549418d90d77130f95a9c231a126588d819d6748ea8313e2f4a92858e678c119dd69b1f24d5296393545606282ad325d6454eb57881b26a743)
(k 7 15 0x79b2c9b15abb063579031acc92d5764d847aec29a8cdf731331ac430de7357a064d8f61c4cb10d4663873031bc4de6b3e4a3324b55dd7c99a86414299bd4619e6f11d3640d5328d96639034f9774b19265aa25497a6788ad7ccf196f953c67c0c4c9e25c9d3433cc7cc2d4622ac52b50320739262e95d864ab4e91e2cb2e58e3a54122ac5758cb3a472ae61283)))
(k 7 16 0x18cb7c4d0328c968f9659d28305be2a8da06f95f92d8299215acb2630128d11294cf789ca414f174a64a1abe8ddfc419923a65b090d52131153cad2bf1b223431513d912a1ba4a6bd4f15faff3311b629967495a789eaab))
(br 137
(br 171
(k 7 18 0x6b08ebb32c7f5bc9326c2a472b1c374b48b2bcc6304a6485f25d822e82a88e560ccc93282bb53c46d76f921845ccc21a9ebb26cf61f33b266fd2534f416b6bf1294c5762ed8e6fa0c315f23e541988d596a52608af176bf28636d311198896b0489223312ff1b31715a08749cb333cc47aec5d9ac7f468e5435151fabf3d4cb15b1b7caac3e6823f9264852da7ab773)
(k 6 11 0x16b265733cc4c6bb4337c728d39c8bf889d24b6866fccc558bf2ad823788dd04f13f50d7c9be4188326d9e486b74f))
(br 141
(k 6 12 0xbf8c1172cf134ebab9312a65266681b07575bdea29f2d1a7411333d1cc8b424a6ccd3b80afc2fd268590b33eaecb)
(k 7 16 0x1eb15296239d3574049094340d057a82fafc82b2e1a3d486a2acb52d2d17e5192d69a067a99679d3c94a2aa09157aa0343abcec6a941749a2759fa70a527a8e944440642bf40c57e422ae74c857b4d9f30d3f4d10d31cabf869f3293d45fa5a8fa7a162ac0f894aad1f0d137010ab94b1c55ba48a98e42dea4a5d2bf16e8733)))))))))
(br 99
(br 65
(k 7 17 0x42486c8499212232bf33946a5845c65293c59679cc45fa1a728cb282bf3cdeb150cb86be4cf25a29f316a896d4ca36587b7499e43515284809c32d414c934c9895af139496a0667ba532506724c474a872d61c74cecd384882ba5871f37c4c9d288a72618ab17f5726303a18b396734e828f8f945532679d99e286f9132cfa788b798f166c2ee5b4f415bf13)
(br 143
(br 97
(k 5 13 0x136d313e202d556c714da268a94d5ca0a28636f509b6094256d1298ba421592f9)
(br 122
(k 6 19 0x286472fd031d31313634c4d9f478a555a26d522f96234d72415d234e3626c18536d307d462b53e5da265053115b151dd7f330bf3ed3c5d9fcab)
(br 132
(k 5 10 0x404c518ac146503206cb28cb90e55fa0a4c65a3959ee918af9)
(k 7 17 0x6b13e5057f0317c7757c5293e3b8fec19cc5f98c80abc5faec4dc4c659d25b196a31e256b4c5089b1f57e26d724698a5d9462bc82a028eafc4dcb4a32edd226e261f592415561f50178886b043dc44a1709f33321a7c84fb147714b01434a0ba556404e9828d522a98b2cbd41467ba4bb788ab648e5315a61563c4e94d99c5b0a66998a748ad7c8af319767b101579dd7e99))))
(br 137
(br 111
(k 4 9 0x1053c437a4ccb1dcad1422b4de8b26cc9)
(br 97
(k 3 4 0x236f505b60ba4f9)
(br 153
(k 6 13 0xd320a22ad50c2c1445caa0afc80896a2d7ead17e262bf6aa5e9c94a34d7288bc413655c5455a94a1b3d5a499aaf50ad7abe44c830b05565d8dec50ada244db044db3d56e9)
(br 161
(k 5 9 0x11d4c44b499ae8aea7dbc475270346c4596f46d260bfaea2eb6678d6ab)
(k 7 17 0x78ced571762c4ad9793abf17215ab9276bf97a02d32ac2ad966997e3a47e9e2bf17ec934e5e9922a5ca6255e5a8c8bf908b9a3256ded932ae8b2ec45b249b1ea385fa96afc5fb4c49c0e5ea9d040abb99a65fd5ccbcec5ceef53a08bf1b05b4985f458ee4d866116c15588b698e55f85da82bf17ed317ec93c5f21fc930a6abad92f4848d8a0cd57e2ad92699e2f94b4de3a446e5a7d4e59f4f)))))
(br 101
(k 7 15 0x10d14229e8d4594d6f85b84a5319119a58b698ae659e2a889f2f122a53ea686856bc68684afc27cf30f3909fa9895b412deadb7c79c263222d2d61ca09be5062a52c65057a8934650586cecb7c0c2fc4f8ab80a625fb84fd28680ba48ca0af5171968f59aa5f7349a0646706504a1414ff1b119b1884afe8646543ad929abaa6406370b)
(br 95
(k 7 17 0xc12131b4ed1112d88a527891b90ab6287338ecc49982fccd038ea76117318d9339088b355f2828a4cccfd46e2af5131a18572124ca4c81aee5e304e90c190b84f51733123aaaa534399899a2b435ce1622b497cc34a98e944478cbc72b044c4e91d2891dcc18e8c24ca123562a70d6e668583857654d3e37010a9d3e5e22b41a1a062623a5774f60d158da161c22ee9ea0cbd03ae8e924cd342e1319)
(k 7 16 0x12d055ba4d3999f264c3553052d2e3a868ae848c988878d2e5eb5c04a5c642e4e9868e937e333b0e91ea1fa7797a9f1909c826f58e92d8a8aebd63211dd28895ef106628cc34bc51ccc7d7a93e81b26969d8c93d47ac34e9424a131423c66be1bf0322a4451d7490d7accd5743))))))
(br 59
(br 187
(br 171
(br 137
(k 4 7 0x2ac55ccc9b172d31338191f69afcb9b7cf3)
(br 101
(k 4 10 0x78a0a5a95a80c6c832e70b434bf)
(br 141
(k 5 9 0x12d2673554cc52ad7320237986519013d44fbc50369933266af30ebe3c59e23c316829f3cd571f)
(br 151
(k 4 4 0xad9bc5ed2c8fa9647e06bf)
(br 133
(k 5 9 0x4b69657c750911cc315e272af69946819071f09b3d52143549a59a733)
(k 7 16 0x474475a6819466fd3d5f1d25f8f53c5a6136614e43962260b4ccd3c4749cc60a8e665051d444f1435d63050d4e5330ab33afccf8193514188ccc7f4c6b613ed34b56b28c6895eab20d5f106cf79c7c7a837dd267a6c533d69e79d2c436967c9e226c55c346fba46fc0438afe3aa48bf2be66ccd730ac4b66a9ea7286bad531fc558d15f9334da12a9c0c5591e4183e80a8e3f43))))))
(k 5 8 0xbf1d681cbd3934c69a071f2625cdbeadaa68f9a71317aa699e819325a97f4b))
(br 171
(br 137
(k 6 17 0x472067aaad5b09b5cb4c948fd7c8e5608c11855b3351f3e4f146d565a6e63e5a6af0c134cc318c432bc98c0cf13d6661ee3e2bcae40d26bf2b6f323e81a0c2d57f3246faf9e6ad906df)
(br 65
(k 5 10 0x33d293e498ae655ab62d5d6314b5699862d488862d2dd2eb13124b4d7e444e93cd9f1f)
(br 101
(k 5 10 0x52d033a4f33c4bf2624c45f90c82b3dd2709f25a86b10deb1b0de7899f0b)
(br 95
(k 7 15 0x444e91ccf10d378c6c29a374b40c4059f731d63accf459264f95e4c60646dea4a92986d0d6732e99ae72f0b119329a7ce65ca862069f3585a8d3759727ca7c1f13cc33d8c6266eb50c758f6675782999c7598c2327c732bd571f266243333c4d580a863153518ad330cf5355434163f5b)
(br 143
(br 103
(k 5 11 0xa1abc531e66f0f5998b585a1258aa68db4c568e68f40c3ad5a8d91d74992ab)
(k 7 14 0x533cc9b40c8f236818e62bd036189b51dcc146af4d9a228e868198a171a1abd0540f362863e58a68ad4c93c4adc14734fd2c0da2b1cc674d8c55184c58a38582ad1eab52c53e4d456972888617095d79d34ad9ccd13c44e61a2f5a264986eb57b4c5093334c3d93662a8d03272c3a6880abdf230ca398d7c479121fd82528c1578537c87fa185ea1ad113eb9314c9758f30c669a3c7f1a2af3d6b6ab))
(k 6 11 0x40c3a696699573342c6795616b4b1572d3261a4c456e971d505ea324286e31d8084799e6f9f30d406be0eb8e8f5948b574d2e16414f13ae3743))))))
(k 7 16 0xb9869d268b7cf51196fa3ccf192cb16f45874cd5d696afc5c98a47b3e44539305a66784e5821a74d729ea30df27899e4e6b74b5783fa3e0626a50672d3055a3cc92f4fe5cc9f232c3272d3578a6a8edf4b758672bde71f29e136dfb9ab68f9d62028cbad1f24c498cf035fcbc57e0641ade378df2d903459295597357847d3da713)))
(br 137
(k 7 15 0xc991c65abe6f56c68996ab1368fb4c5d8d31f2ab176e115705629051c4f1274ad5c899b0cab20d032bc5d8fd46d57152be89192f9415ea57d2d182ab748c3324ab65a3c3d4ad225221f53205947d5e2b6066315abb46d1e304f123a72b4cf516260c0d3622a70931224f620a89ad9821bdeb3303e9ec8954aaa298ad2c52a1f8474caed16354a0c7cf5385433f506454f944470b04cb46d56bf)
(br 151
(k 6 11 0x99abc64c0ca3176b9a3c1f136136a57a97628c9b62b4c136f56993e809e6749ac5da3634ea62ef1fb9a0261973b1a7630eb65555d524a89411cb55a68f15e8af70c7e66bf)
(br 157
(k 4 6 0x404889975b4b488d9c2fe3646dea47a0343)
(br 153
(k 7 17 0x4551113d8eba5293f48aa6af51d2132bf3d8749bc7a9a2d309980901748e538582bf4d87b5d8e90e6beafd561cc6094c305a61d58a66e065c854b4d7e0ead155a6c88e8c3d56d5f9ad3e51814dcabf2e475b4c33414ab282d1272f112d5f8bf7887155ba434d12546628abd51e1ccad9a68f28c7b2bd9e3d4c57cc7ca0864aacc37a88f628c9bac8dbd57e5fcbf98875abc8e99e8b24ca374864abe0343)
(br 141
(k 6 14 0x7b578ab3453e18a66d04cf20a788f569a02d10c99ec251e5ac7c238f10df01478ab42481b4451ad63ecb07b8f91f57931bf8f97a8cf74996b19564f53133d73818e945843a1986bf)
(k 7 17 0xc9096afd061bd3e3f94138498ba482b0445682d51aa65a9a67cd60632c23e83532649b5185faec96c750927c37a8d5e3d5033c4e1344cf305a623ccb3a6723a5d61576b0de81b2c837986f306a30cf5da0c629ea3d5a2d38588f202789ead30b50f5a0abd365d8d667906f324305ad823d563a57e4fbac7f0bfa0a722fda24f613030835a8cb849324da8e871f))))))))))))))
(br 143
(br 117
(br 83
(br 129
(br 165
(k 6 12 0xc54188351c744cc0420e3a911361371d92ab4e52d6abce494aaee92469f056dae3a3465274aaf43)
(br 161
(k 6 11 0xc38aba0b445d91d78c045de82e9434c523a314e93ce6a94c64949414d4f1464e9bb85d90ed6bf15dc3a5230f615352942633a713512568a0341bba5357)
(br 153
(k 6 16 0xf2a8986509678ca7e70b572316c2b183abafc439e22b8ee3ccde3597e3d874d5e469b68c505e3130b76b)
(k 7 15 0x4c91d6fd5c2aeee5b5464e49b284b54a4a893aa9ab8b570d04869514d4b52e64a468ed7989b9c89ac9480ba67e70bc451a6acd9c26f90d11a8094586951aaa93351d27989f66a6c9f9462b6a2a9146545e60fdd25ddbec50c56fb845866a476a2a2ce6ae5055114670cfd0db3c8c5de72395d294ad719))))
(br 165
(br 128
(k 6 11 0x1250835fa86395a639633112d64ccc35f99e8c94669c74436862e446a8cd3b392543557230cf8ebc4929335ae22a1abe9ca56505114ad314e64757)
(k 7 16 0x1332d647a7da750c69ac45e97e709a659c744974e354e9a185634caaa3b235192315992d0d710f79303b42a8f0634d199db364451d4651e20ca348dbe222e514343af891b7c8ec4656354929431d505113b470a8650e3b2313f9b3132b11124d7eaf092669c939949679d923356128aa4af5))
(br 157
(k 7 15 0xafa37874a46ac8c4f29a4351da1ac276a522bb232fd676f9c2314d3929558dc2469a4634da2599c31126659a865fc6750d3991888d051d27da6156ad1cb118c96b5f8ab6f90d8dc042d5a62d5a25d96610637e1c4ec8c62b4e026abcc6285ab170e50cfe70a52548c52ced52230d4a6466797ef9)
(br 140
(k 6 19 0xe52660be15ef35c9568d15aa59a9353cd4d28e464cce58893f1e6a1d163a3cde28dc04ed3544466633d5e4748ec8ea228da62ab358d933515eb0d4c43d5aa5c5d24794d37e3a8dc2529)
(br 132
(k 7 14 0x3a4f5236c53850112989829d5686b3986999294764a395d230e363a6bebf0d53a68270ad4ab9d23a66695933526be4450d4a48eaab25a18749aabb55ea243420e7ec54c47f24a8e9258ad0dbe14586b7d3357d67445c3231aa98a7a4751199a563a54db3942505118daa248e4ad3)
(br 134
(k 7 17 0x113bba569295b15641d0d5f162a359e6a4f9391012ef0e27eaa58a8b3504388d7e662cd154ccad7cbc4a114361d357882997e379d2f130e669cc7499d34a8899c4602768ad17258cd5e25563ad3286a294595ace59e7aae945698b7d0ea24e888c04abba4d53d47ad1435adedf99c8d29)
(br 128
(k 7 20 0xa76733ade9f9bf3320cb307999aa2aea4b430e11779ac4666c58a1c194574a4abdae6446be419867ca56bf14d14179cd4e127cbf30d114945fc766657f16c9af6b99353951547656d305b348fe66ae2295ea4544dccd432deb0cfd562aaa93d4cd222929eb3f4ec8c456462366a48c28e73355e8ad2949faf63a66bc4505f22bf11699e31b)
(k 7 18 0xf2689435faac4dbc4d53949ca7aa290e4c99e9096b2fe6a4fe4694abe3542b58b2311a6aad51d24af133c2ad5abf7c9ca3d4a8a473915745484f179c4c16ac52aebf3d5f295c6c46e826ad34928832d4e52bed32cf23749660feab13b2334da23c51b09ba089b9191ed12cdf311))))))))
(br 67
(br 98
(k 6 15 0x20ca11072344c48e12c92d484a6c9186f9cd2544c92c8e0255e1a274ab84a7622a8f202c1435f227e8f0b347a4767436161bf09949154250d4b636bf232f3)
(br 89
(k 6 15 0x61993572968990d8d9e69d9bc2b622849da7a8ad7c9e294a1a444386835789892d9e16466763051130c7aaec7ca6a3c6163e50988dde864350142636bf)
(br 187
(br 95
(k 7 16 0x1f3412c3354347a90d404f521b35abc8d6b59c468929bf3526a92d0513ab8ed44ed6b3a330326b4d13591d7c4348f28602769ea4d64a3888090d0337c8f4d85f66a91a3278c049ab24ed299413c6273315a3b5ea2c34113b11848b53d47a9e24561b557c88d504f981d0c928e54966a849da37dea4d52d7cd6c4d6864352d5693f5da022ee4a516b70b)
(k 7 13 0x324bd1d27a883afa8c5b21a106df78992bb0e93457660a325099a64c8c5d9923a50132506435034daac8cb0c5ccb63a5069f0ada18d155842e5aa2a32d110da1bd646275431e6ab2ecc399ace2aeb6324c3192ab4790b48c74a12b52467ab24d6af))
(br 95
(br 133
(k 3 5 0x47b0d0348d0d)
(br 157
(k 3 5 0x4fa83333e523)
(k 7 17 0x1113e44455f8091178a121cb115ad61554c13c549a0ccc88ad7731f30348c1c309212f52130191929b5901ad846c35093c491c4549494af8a9359254da7ca8d055b999418d8e9262918ea48df33515b515b55f304b6a02505d28d13246867609be9b819013d48dc556d42446d7ce1619112a47aa03411067091baf91591be6263c4b8a52f90f5aad043e4869f2ed031424a447a235546df2c6d7c64b0e8757)))
(k 7 16 0x56b044d8df5ea0220d822b592a30a367a3c359062a485ab5e2408ab8f942dbead10b41a8e1a9488d3447aaa4c1394cd47992bb1a281a1280a2a769ea3a5763e59a5e992ab35450b0c7990621a6b26c5aa0eae9f2ae1e2bb2d55a15ab52eca13045b30d19688abbc519748b5061ad6169a95250ca178d5cd62d55630ce92ecf33c51e65d012263c48f80a326aab592af)))))
(br 59
(br 187
(br 171
(br 137
(k 4 8 0x1230e1849e299a0669afc9b)
(br 98
(k 5 9 0x64a8cb328a84a46405ea325564b61a265f22ae06bf)
(k 7 19 0x4e52513378c74e13549cbb54926b5915178a93235ad4d0bb969559ca86ac9431be99a573526b59788adcd49ad0e821c2bf4ae5e1e29c976af1cc8e9329f91c04999bef30bf1bf235361af926aa294151602235f23c5e664c4491a5aa0ababd99e5052369a5e495c30911178c6c50c835f8cf979e63d986519be70937031235184d85751977231a2c3146b314633a36d33a55e34d1e20d9f0b)))
(k 6 16 0x9cc0509111aeccc4e60286a13232ec99a7234e1a91936c5aac92a5e1b8f6d590669986cf880d16562bc8f2ae66bf40c9ca564666681a5ecf0b35fb7d73))
(br 173
(k 7 18 0x63c47ccd9f06f6f5ac7f1e6af29661b7c559a685a966fb3c5ccbc69a1620285a8c53304de1bd5688b362aed679880b4d333cd9e216809bc41b3cc96f8ab898a5abccf979414a494d0d352129acbd9b20284dad7e28cb52123788f979017a9567cafd8b57)
(br 161
(k 6 12 0x259810bd46709e64685cc8c80bcc79aacd15791e5716f91956599e69f0df27d062bd0b2ec858ae9f91a364792355b3cc1a3a13caf13a834acae99891c253e48d9e8da06bf)
(br 149
(k 6 10 0x15953499b7d7f1a6cf12d5f8bf99afe9ce0c5f8f72328a99bcc9197f2f186385354453953461c04c5918df33de757)
(br 153
(k 6 14 0xab19c48eae0f6963d5019c92f279761eda630f063a51b378b3bd5e6af0b3c057e559f21cc5dd5cd679ad62e5369f21a214bb849f2556d655e96818c989b3c14f3633d3643646df)
(br 165
(k 7 14 0x12f0a12d4c951ae661819acd5e2cd3e1ccbb23caf67c2cbf11d41923578665090d4053e1789bcd91e1be162470142ced67b4c0ae83519765989295d413e59b157232ec59cbd7ec525a8589fb596f3da4634eae13f0913f232ed5e1878f6f8af48d9f67)
(br 140
(k 1 1 0x187)
(br 181
(k 6 12 0x103106898af7991e4f99e55a068d8c313141c0c53444e14b5135f885a266f40c8f27cab46c70a2662afe8357)
(br 171
(br 141
(k 4 7 0x699e697bc46184fb4f06cdafc69b3ccd)
(k 7 21 0x628809d28330e1631a8c6b0869b09c1ecde518f543496c05a72ec6a982618f56495e46af2ccab23c2cee628e4655a7c7883dabda610b96a729f34c531e2159929b136af212ab919f2cf13542cb7a227ca12d18a6af37ce1316472f1e2f31929187aa7c8f67c0cb98ad1823a612ab26a9f34caf0ad41b7c84c464627e5e59afc59894c2c86e0d3d69c67136f32472f578e11bd2f40d7f13))
(k 4 7 0x30e405095798a81c8c81896ae64678986bf))))))))))
(br 103
(k 6 16 0x789c4c93cc41c8d1b2d51117f013a52d4242fe0611ed1809d25a94d546128d17e27e0257b4c419d30b17ee1)
(br 79
(k 6 9 0x4250120246da6b32466b206808b3a184ec8c28956731d2a1c0d1a1d2f5405362134546cf1699c2bf)
(k 7 17 0x1a248b4c699922e6222acc9157158495a1e2bd13ac9306023c6169b2ec42da61126f4d8d6b325226c9d222315d37d28b6723aaac9551849767884dae44da751d15af180884d84f1227297c8af1ee3611a8350d2f1624ca6e06bf0535589cc0492c25a62ac84a0218a4b449ea0ecbab31ac2be26632be849eb4322244ccc569565dc0c9a8571bcba425c283132d313a569cd7e11e168f))))))
(br 113
(br 121
(k 7 16 0x38a92b759c7a9f226a2accd48eef0516782c4482c650e9696a0ab32c91aeca38eabe122afa29459dc142ad5e2e60a78c456f330b912357bd495d142ad5f4f829a21d2af13391ae531344c9889075709dae705233115b8afabb0f1b1232ae0a2ba365dc20d4611aab579ea3d4ab5dc145cc6d6f3f1563f88f2ae7e5ce364d90659c5ed5116eb5918bbaf83e55d5d5f13)
(br 99
(br 145
(k 6 15 0x9fb0c9593b092133b18733494c09431d1422761a8e9574956f4d51d8a8e5a8898d5e5a45549444c92772599884c967e28672325864cd2582be486857c353225b8d92a725c5114e666a0886a6616f1)
(br 97
(k 5 9 0x8ac14a124aa51eb3f42d313042948e2d8c150906f9)
(br 153
(k 5 11 0x1ea11df25d8c58ac1482a07192a2f109f928eec921c415ea8993281912789119887b9f982bf)
(br 140
(k 4 9 0x14d7ac25114353121303304f1)
(br 120
(k 5 12 0xfaad474435327a91192af715092a660696a16afa2b310834f8aeb596e569f29ca56a1a173f)
(k 7 21 0x8a8fa578d2399624f9c2509228ea12495ca8692544c98c25924c418b2589a124fafce128682f92124242b593419296ef53a49588dcd42ee36b7cedf24d48dcece54ad455289286b5f9369590685a7c4eee6b70fe7e1d29940cc98ac144fcfa49626a1a364962a4961686982988f52172552531475f2294f523ae9336132d))))))
(br 91
(br 145
(k 7 14 0x14525a44e727a9454e4f5788e10af8aa5aa7be4e53a54d11a45539899ca86bd45e69292c1577571aa9ca2a27dea345e2234f12269ca864fa4af5092ba60aa7d35773f10e11b092aae12b5391971d275317c92d7897333)
(br 95
(k 6 11 0x4543d50972be47aa64394e69f2b48acac5cbc4474fe9793e3d4ad252e54384899c9fc76262137739c0c1ce0733)
(br 65
(k 6 12 0x4140f189be50d1e31141496cad77571095d89da26bb829058c8f57890585cfc19df2217575a872cf60a4c5e242e322aa928b594d5d6f466be396720f52ab05bbdcdaf4a59324b5342c55dae7f03)
(br 85
(k 7 18 0xf9414226c50db052d4f1434479432d7c941748a123e523e622bb13f11557cccb382892c15f28893f89a1a4fd7781c743c6064a61a88ce411d74cfc6d485155558d2ce0b3b105ab884aee064553989a76f513f898871329d214b581a7686a22ad0bb8285fe0aaf5b4b9998f9ab9eb2b)
(br 175
(k 7 14 0x82d244561286a76888959fd6f5153b3960a5b632454f94c4f578c6d6716a4551b28d4582a3278ccc386669789f3c5053f88f031f28a92d848f5869d22ee064cc7c866bb5342393f5507d7f206e508f2b8285dc5439a26f92cd317887cbc62357)
(k 7 16 0x2831b0bb7cccc99d4c84d9c3c666b3c0c81c64bbc2c8dcac7a91b89a124248dc2d13968b909f23cfc8923681be49faec8ec957f177130f9283139f9bc3a67f3b1f2b38293f46c17e7f038c90d0d181c957f15f1320ab927ebd2cde373))))))
(br 67
(br 87
(k 7 17 0x4cc72a271574aab054a53b5eca50deb348cc122a898bb96a7222a9cd5e46658c132c8aa0ae1186a999891cce764ed46f91d24145dc8d39222b3294f917713aba76f12470b2be2ec928def1466ee3e57f1b)
(k 7 16 0x21a849e2287097c90548c8abc5313047aa26f9abaec849533556b282c1157094cd1942c3d6ef43339352629addd961eaa93047e0dd1e4c509b3c0c2ec86999961ece61cd864356641503b587319f071b))
(k 7 13 0xaf1ea609e33328d0320a09933c0d0d7a86784a5646d2b425330b9bbc0ce63d43fc0ca095d1b4fc47cce264cd86a782ac7789be4cd53ce91521fe264fa6a3361af52461cc677c9d30924a46e9a5f9aa4d4e17c8d5919251d27c9eaab2ee92a23232fccf052ee35439a0a7a99e4651c2d5f57)))))
(br 121
(br 83
(br 137
(k 6 14 0x2a254be54326d5b28a8ac8c504de1cb15af8299e55623aa8bc478c86debb20c8a862ce5933b5054d5159199341b7c3248a8bb2ccde67cecf12bf4f17ac5c3a624f531ab92fbb9311f34f4d5571b)
(br 65
(k 6 12 0x10540478c549da429c82e70f3b5dd573c602a7b4c51a0a8a8cedf2ee546624162a30ec5918bd13180a0a729617cb144e956f533e9e2aeb52e4373a50e314b93a68703)
(br 129
(br 161
(k 4 8 0xe13a45dcf253c872184f4e8fe33aace5)
(br 181
(k 5 10 0x98aadea659335c99e52a1c5d44f5f3510d71b23d5651d3c37)
(br 141
(k 3 3 0x3d4a6a5f4f)
(br 153
(k 6 12 0x53435aa223b51385e232c5bc9e1ed465ca6d3a6668b2339406327c8d4537c474de6c8f01acf24f0f91599d361da46218bed1976ab)
(k 7 16 0x5dc1bcce9b23cdf30e4e952282f5a88f5709961bdca1eaa2833c76ce82941a8c8c91a3a80a42c9b165160b4d1ea556a331172ba9cb15089379beb74dd5c5cdc24066a26b75b789aa63575dcc9416bab69358c935101274cb5366aa4d770e61e72314a5415671352e64655d599889d7c8a367dcca29c393a88bbcc44fa945598a5c97697a7b2333da61726b7291d2ae505194d55731294d333ef74f)))))
(br 141
(k 6 12 0xab3c49593153e221474f82ae4f92329287ccccabcd60a978d38abd44051520aa528c7aacccf20af926b11c3a633b22a3d5014ac7bbba22325f259a76af)
(br 111
(k 5 7 0x20b7b0f35713962a5278c8c14b3382a2a2ec9ca6b434ae023453aab)
(br 105
(k 7 20 0xe91d23a63a9a99e6a9ca495125794a416333332482c853923ac5137310c5889778e96e52a4264a6315384516a2a097733e42f516f55c5d9565b97726d727095e78c8c9d8f1abcc66629af59c99e09bbbccd731ea6a9675ccec5170f2b8a9354ee4301)
(br 85
(k 4 9 0x809571e6664c6429c905219578a89997ccebb)
(k 7 18 0x1230f1414dea1ae622b7320b5f5191140428d5f159195b0af829bc8ac8d77570b957823abd9250a62ba86f177452dc5d9aa729965bc5437d6ca533c6ae6e0a0de5db55313851d2d5f2516220beb92a2d505ec05aaad99e8885ec05725dabe4620a37aa5394453a17351385e206a87cf93c56f82a62316235f404315365ca62345f2275ea2745f80a2a1930157c8d4733))))))))
(br 91
(br 137
(k 6 11 0x32c9b2ac3b94256a2a2ace93d67e628ab47aec8320a5d8fe59886c9835a1c7f2ce4622ab93c506df0ee378b33faee4783f9ad571b)
(br 101
(k 6 11 0x15a4754582ab6a1a7248e021730520aa09057ca2247aac6685594c66be50e2b93e28a534dc8e66af0ce545560df6b26d332663fc8eae26c5b23a7fa19412eecd39491b86bf03)
(br 89
(k 5 10 0x1232847a91d50e023782b4d8ab8a9239db7c405bf570a39d9627ca9e43aae1ea7f08d571b)
(br 124
(k 6 14 0x3bc055a30aacb533c9fc1482882a3681bd4e52d576a13048190322a8326d56b79ca2670547a5250636c507ac150349556506363d65212296aad2b4e63a98b443163a57c4492a9ef1)
(br 88
(k 4 7 0x19b111da7296a81a5ae9232f5)
(br 129
(k 7 15 0x20c1d901314bdc8d06731411d8f58094141a528702ca0871688d162972506026fa6ccb85c9577364c78dad6f2828741b06246d13d4c516a82a8c82b7d368dcfc8e8a0a0d19bba5220d0e4f9a7479a7107055bcf1284b52ad7f4dd0c506ee4154dab8acdde475f15623aa0dbc1fd5c689826299c6691d1a2b991a8c40556df4db4733)
(br 136
(k 6 16 0x5cc8c5164648d8a48ebe76855b16329289f2360a1569b5a89da3da7331d26988362c544d95a94b9482c8482a2a2accd6898a5ac6c92a3af1)
(br 138
(k 6 14 0x4d8fabd33cc127ca0b34a517b2537c41506c52467887369956419bead15a2e4af82ba48c9568da42f5)
(br 141
(k 5 9 0x669ea6fa4b4d3c462d04928689ea8d1769f449454ec69a7caf4954a0d6b96099f05)
(k 7 15 0x23b2334c9997a709233053133e3a2de7ac8e832d0ad55b7c2953319f458ea723365a4c93f5064af1484468ee3c4918e8a59da521a31d0d38ea945db3c39a7d1e2671d246475416fb449f4d8bb345424fd0627ed10afa29e247ade698d73339468c85725bd45475295052b1454494a67a53217a855a8d3362c145e98a7a94d6f933a08be97230676678c13a68b334a60b19))))))))))
(br 67
(br 87
(k 6 14 0xcd2ecd5324a520ac130e37a46ad3e511173132868cba453d1a222ab70905a18ab8ca761ccab5ed1350eaecb173649e227e5b5c8bb748f965830ae4cb55a3c809f2829968c97b40646b3)
(k 7 19 0x20c40506788833d56a7c901648ad67982a346cb987aab4809e244e0ab93a4a5324d615adf324ee2e5463c5053255b4cc3c4b77747aec3d60635519344a52752d334c1808958288d8890540eae64aaccb1f2b3040cd6b93a4ad11c5f14ccb2cca3466465088f2d977419578d9369f))
(k 7 16 0x2462f4cd324998098255a225ee2616a493d4d374891a3a99c151338478c059644c37993013b51159abc832e610169a6d9e247571bc5f519015989b479561a70120cd111c5b4f828a8930602415d3332ccf139474a6628b2d1eb3950d6b4840fb7c56d72529833380d5c55e02f90a2c066690a7259c455e2cc242b9469d259a86af16c8f4d49b2accf8987499a769f22edea59abd13314d140e3677))))
(br 133
(br 99
(br 97
(k 6 12 0x34d2344c294a369a0a1dc4bd4a52e627c86b9fa3c39a7c4491ea32968750817d4243a0a869c2449cb4b10d36f5)
(k 7 13 0x4b492a12c5109a1a26bf17a6a86fc4cf94357e6685e851c8e1a5fb7d055cbc4494e11a70944e0246a3a64a0ae50d35b8c3a9633e272d2e45365ad329669c1496afe4a11f7328c5055ed31aa3dafe12f52468c90534dea1eaad4752b5fbb4a18991e3390f1a28f18ea32ed20b250c3092de3b4f1abace978bf03172df919131f30346d2b5f8e6cb))
(br 91
(br 95
(k 6 11 0x5dd132bb093a52122297bc48e8ad11da5a6d063e5864750189a46df1061ea80a0c7f43a5e52d863b48e9ea6727d37031ea43a066f8b361c6d2b)
(br 141
(k 7 18 0x8c3d69a5ceae2ef4f15e7b27cbb47b4c1310c0ee9e0768fab8b9a59cc1cc4b5ea8fb98875314247b0ca308fa594680d0c4f89fa6292a0af51a2f13b5a6a19ac414f13785f19873518ce3447ac945cd242fc05a60e74b61acc40ee659b14cb)
(br 111
(k 5 13 0x898bd14ad18e9422f61a2ee0a6abc4c50a54148eb55e30120b0323256a0aed09b4c5a2f9)
(br 129
(br 101
(k 4 11 0x15727298a0ca0a622da722193e3f8be61a5f23)
(k 7 18 0x4941fd07435bd3f4bc29b3115774d0460ce506304e5a5a5e732863d4355ea66ab4aba7eb941a1ca08e9a58ee1e283a19a25de5e5f1a606f4b1eb572972f399768489fa0cab9cc56aed0e8f11e97a969fb0c48ce67c9da534735a9e26a94b97a4a9c94d28a97bd5935dd3930460b94ed2a24ebc6ae283578294ba194b18b0dc8e7e2475721882ba46abd5253b423b2378b44c5339869b))
(br 93
(k 6 11 0x8f82ba4ad4b4d10e64787317c9899e8f4365a25a9ca3e7e6a88308d50a3cc550c4535612f50629ccd144e526a94152d1e3d61af9047ab474af50533532234bd6891320d6af1)
(br 105
(k 7 17 0x2e5254747492384a268691292a43054b4b334495a4630c999ca4a505292a6a294194851b0c52b44ad5cd34aea1b2f106d52029cc965a2aa94d3525344e92df312532f4ae12f513274a0a9c889cb56644d5a495a25e913869caed23a8288e9256d5554548549575192c6728697f4365e888d1769aaf1)
(br 159
(k 6 18 0x44c0868727cd63d53661c8d4b23c41896a0c42b9539404b90ac2c97ca927dea9090548dd226cc57c8f5689da10684a0af5484ed1e566a3)
(br 87
(k 7 15 0x12d16a82af678a27730333da9e1b88ed58f144c861dcad53c6f3986b3458610d96142515e273414cb0dd4953d13395372350c3d5e2849ca7ca8c2b6770de4b27d465694f0f54d9ca929f357918f5345861cd1f4b)
(k 7 13 0x4b55329e1074151494ce5ea425d21672d7c868cb5e323096bb472bd42fbe4769a2f1b799e23a37b385065a9cbd47abb459906f10837abe42e522d1ab9391074f3e48730cfe3c53e20ced27cc31eb091ea84b972f4b)))))))))
(br 171
(br 111
(k 6 19 0x48d050cf5c8b95e9356894a9495a2f65a80a0a6a8af28e3a0de3a506bb1fc3314c8f56c9b89996f115ae11392b64632de296a3a95a0aed0cb66976619e2f918ac9)
(br 87
(br 67
(k 7 19 0x1ac7a92d19cbb59a26a9832de223e0d8b30d3f3e477519bc272b37aa1a8091a8287ace5e2848f1888b56082f898a32380ae72a1ab468c45050e6c13583c68a57612a31ac231ed9723286202b319aed3e4c1344c3508463d56a435015cde2829011d8a323d2c11ee659a3cb99e2e9)
(br 101
(k 4 7 0xf128c23af12191d3b4f91db0951c8d1b)
(br 71
(k 4 7 0x1cc14a1b3a4ce9fb4ca6ab74b)
(br 77
(k 5 9 0x8692c0f90c2ce46a33a4519665e9da608f56886f7499d13)
(br 89
(k 6 11 0xf6d3132849aa5de36f50d15a8d564be48d946889aaf11a6928a15cbb469c4c788cf25b252ecd57aa2672a02495016486aa728dbd489bb468bc5a667)
(k 7 17 0xf1689cc7f50d131ec3746c68b4ce50cf69ba56b1ea2187b5c82b6895ba589cbd47ab551b4444cbc5053b47ab45a63e57610d569f2265a32319ed3398978de1bda75b61c15e4743518a33451b3b4e144521395860867b246d30f6bb30e2620b4d0bb69b3dd277))))))
(k 6 17 0x1cc34ce69f46cd113e8f13c69acc599a6146f119b1b147031d2d339a463c53e6713e3d4ad444a9234bd3c5053a4c123ccb518b53c4e91ead15d8f152e36871ea9b)))
(br 179
(k 6 14 0x27ebb2de2ccf10e95c8ce65c0c5343986bf26c43a7c81b4ca5a5aa30f154d7676a0652ce9518e96198a5f896c94d5435352629aa7ef11e2e90cbaaa1a74bb484dfd0e20cbf176a9a1ccedf)
(k 7 19 0x41986df1fc7311d032066fa2646e0a928df96883b5e1daf206518f91463c57646606bfa0dbf4312d6fd4c81878b7d76238dea9a36479664ddcc4e59661882ba57662c8c5be46238de5ce3648ea62b43d646b33a4479f91eaf20226256a4a8314cc148cf9414c3424913a43c6a7016f86737d0930c80cfc9fd0e062872d4843a892f1246e90f5a1c0d76bf2729697eb98875b)))))
(br 129
(br 114
(br 137
(k 5 10 0x54cce2ab291f30534d734fd1dabafc7a9964a51b54d7e479296988dcd60a4363aa7)
(br 83
(k 7 13 0x405152d49f8a9c6eef190b99c88f65a1a2e6331d1862d4c93daaa21c5a9927b98861bd54a23b872f88767ca44251d65ae670972ed30e2dcc313aad4757e32d9247be45245a97f3d4651b4d5296597211f4d4d49fae529455d233e1b051ea0dec532d920dd7e4c577455536994f30e972f)
(br 103
(k 5 7 0xbb5685f23d6e64bd4ab95a52d2355d6ecb2ee39865a76122de3abf)
(br 79
(k 6 12 0x6b0b94d99c8330c82899ddcc5cfcbe478a9a0cf569d4b4cc8f398bf32c8f1cd8629a37172674dadc849360d7575d8a92d906618e687)
(br 91
(br 105
(k 4 10 0x731da1a8f186bf2b57727e23316bba0d01)
(k 7 18 0x18662a6cd532cad1462de733d4433b53620c9b658e13d55ab52464d91d659235d9826aa84424feb923c7aa969787cbd6520e74113639a5f0930e4623652e9aa8be4752f4b9282ed4bc26d3b23456625c54b4a4bd8e88720e8a26d1d60afc6a92312d31304e18e9412fd2394c645f8bf09da6cf5234a61245523305722e61a2fd192aeb94fe3a07f9eb2cc14fdc305))
(k 5 13 0x58a6c20eae7730c10d365a9227c874c25425d9315493156935534c97a86b4fe362858287))))))
(br 116
(br 130
(k 6 11 0x13d24661a9c9eadcc1246c74545bc24619aa44cc3478b8972872ae9fb0ca9c4d4e23c2f986a74f91548d8e1237aa1cc15faecdf)
(br 137
(k 4 10 0x18e5ba4a6f9779ca03415fc94bc515)
(br 148
(k 6 10 0x2e4515eb2331c63d34c11ea76cc414af5354bd43445439232d586bb0d37a8abd1646a18c39f98339)
(br 151
(k 6 12 0xbf48c29da6a0a469897b391aa9a85464a9ac8c92cc4a5c54c15f90950c044d8671fe477f2462f662f1)
(k 7 15 0x90a7c5cce44fdea3b62a86840d3461af4b1354c72aebf5d93f2dc30d4ebbbf9be27b311eb0d4555a2b32530d193053f54430e97319c8b71aa5f57b252b484c546ac360323182202a79fa1a5464631cdf246bf17f19618d3505193c68a0c6435768c98a769624e586a765c9fafcc77a90115780c8c5ea02f12e2a9c666335)))))
(br 98
(br 111
(k 5 8 0xbf4c44fe9a50e528ac64a527ea6c145fd6e17d4f23)
(br 112
(k 5 13 0x3e54f42455b2cc129ec70bb4756e90a6aa998e7aa370529653ad45bc64c9)
(br 100
(k 4 6 0x2ac9b2524be36828a346d2f7ca9c29dea9f)
(br 140
(k 4 5 0x212b7252c74d49f94f8da66a7)
(k 7 17 0x20c4d8d526d3e4a44dafcb7a530525f2327e3a0be775d93f568bb898828bf6d48c9b2128320b13186b97aadc2b4bb7c89f14316d6e519968dbe60a2b4b74bcf59191d20e96a708f2b51b2edf2475258293125f1d2ee46c71ea474f591a1a4758e47ce48a8419f44fa6c737c91d13a9b3353518268c4caaa3a90a669abd60a671534fdf29a9824c4ab3345fa7ef5426470111d4bd234154e29d8ed3)))))
(br 118
(br 130
(k 5 14 0x51543535154fd25060a6cb74845bcf441659093057e9f9717a8cd92a7c5b8c127d729114ed1)
(br 156
(k 6 10 0x46c455722d5eb414fc7a9ab231314ebc478c349f91d7898254a46d1054ab4d563aee46d6a4c8c35b847adda2d3)
(br 142
(k 7 14 0x16ecb13f5ba2aa2a66424cf4a5571374ba189b988c19aafce127e2dc47b053d183314fd562fd3f94860b2dc34117e658b7989259f98e86bc44c6aea4a1a137573d5c2549a32325e4c5417a897adda2d3)
(br 79
(k 6 11 0xbf3e52325e6a92f98a364abd498c84f10f16396f250b99aa5e5b9c248de290c34aaa467889b48d977f)
(k 7 19 0x505292534524b1553463d2d0d196afc8c65cd4355eb3f05cad4a316aa723cf5262c72f6822d5428693121ae14fcf52a6464c5e2282b731c95495a610ea19aa29d31aabd48929ecb3044fd31a099e29e6a27652609a697c4d7e48c5bc4ccf689312e4b3c8efead0b93d42b663555b833ab54e3d58e10970abecb3d4d12a6464c50d7884c5415b92f67a46f5305a691)))))
(br 124
(br 104
(k 7 16 0x123129829e2a6c754120a7aaec78ce45dad447712ad2fca0c047a8abaae3a3d57648d5a8097f970ab66855d05ea1831d2ecf146e0b510cd5591a16f1d14ebb8291311353c74cf7891d2349d5fa974311a3d513404ad5b9554057f5f)
(br 120
(k 5 11 0x5bb34b14e4c92eb250a7a8a0a50a4b1d33cb51052eca1ab4b5898ad8eafca5)
(br 128
(k 6 11 0x4e58ef515acd4c52509b639153d54e6599e31ebec91eb1d19637c9b6491f4b0d54d8a165982a88cd2b58e6488d06792aad4f2322a27f2515da0aaa2764735485ea26aaabd66226a9d618a5ab63abf)
(br 95
(k 7 16 0x1410912646fa0dea449969292a244a16a9821ea835ad54659eac91be18d4e9292a20c929928969cb589935a78ab6593508753bd53d1cd4b98ab452d254c55548dea8a9926099614ef529f13569534a56b1d12a6a96a226671414ca1c92d9cc72a2a72d5ea29cd548a622353d84a3abb)
(br 137
(k 5 8 0xa74f453bd4610b77aad45694e156a765b244799e50d6e49597051775f)
(k 7 15 0x47467aec9f3246f9ac6796e64976830675b8b7619624f85bd058e2ad929b1762aab72ec67829628f08ea854a2ddaa669419899e23ab75a93164b2c5593e5da547a8ab0a992861cd636f582a7258866d056a5cd1b156cb649512c292a72ab4fd2924ac791848c153aa7196262cd18e5b8bb53a4a9f92af5a08cd474a9284b5454c157ce12a32935466bd64618e1ae369f9aaf53046527592ad))))))
(br 112
(k 7 17 0x2b4b705da9c64aa4679932f50d5a2b89d2af1d20a29c83698a7339419fd3428586a0ad65acbd4326d6e30d8e29d1914eab23d055448ca0a8aa5ec70778eb0dbe31cbb32636f525e6792f5b98e465be8dc04c123a8694f67a3647662cb)
(br 111
(k 6 14 0x5b468a525aa7e669874127e4cd3f4c56b2d4c38ea2b190b931cab8ccd456cbc8e853c75359f88d8aafc949775356e4a97e5a9870513a354bf30e6a27f778c88714f3f5b85ca461323)
(br 101
(k 5 9 0x2dccd2a25ba9e6393e8cc744a55a5059a5c91a2d5298ecc45b90ecf)
(br 128
(k 7 15 0x29c9296e5ecfcc70bf99d3478b3d150a52b54d2f64b31287193045c8a78eabe67ae28cab21ab571ab3f52ccf57c53ccdea23aa0bc4bd53662a4856a9af59c9832308d5b84cc54cf5f84db1ccf64a8648d310b78eb3de248d315ecbc5ca3a6a8929b52f6658713264956cf1a613a9913aa53254d9289997a9c29e4a6193ac77a98335)
(br 104
(k 7 19 0x5baed774cca54c5150b782d345360a2a72978a1a5897b252ab411761a6f592c8c86a5233d7684a2b2f04ec8c91d34cf2d5ea86a328a9625ece4538b99ea5f2fc8f0ec699ea731a6c30a578c4c33a7f431ea9b24a7916b154256e274a8bc5192ac8f33d471d3043356e234a58ea1aad)
(br 95
(k 7 14 0x2e4929518ec4d2923a44cc50d236cf2524a467b2455c7455e3a8f4564a32429ccead1328f15e5e55ee22b429e3a56d348ad0c9499f255b88730c92cc5158d84fd5cb70ee9aa324756f236a91563bd4c1)
(br 122
(br 106
(k 5 14 0x24a0bea161a665897655a0a252d34152f5ba134d14182a321765284cfc9fa1261c8c99)
(br 161
(k 5 13 0x2b45195b574bc4fd7656a968ca8284a5e66972b726c8483eab59278956c7)
(br 141
(k 6 13 0x14d4143c6ee44ea65b894bc6ae29a44ea6bb252c9828c9a5a9e5de5ea707b1ac8730d4e9f26a97a26c721315)
(br 130
(k 5 9 0x504a8aae16ea19fa6690a824cc36d048148e3a4cd9325)
(br 91
(k 6 13 0x4f5312c42f94e5355a4da964c6aab88c39cca4aaa524fe7292d0513262a894ba08abb4c8cd444dcfe9a564b95acc331d4d4a4a5c36731d0cf4eaa26381da3d1369a132f)
(k 7 13 0x872e49f93a66d6b1926713aa9568bb32454a6aad30e54a645593261b4e4aa71135390e474cf9c9868f14e34c8ea822ad5315e46a7929469f11326d4e6189ad34cf2744755a2b662d326aab92a128ab1c518cf23c67ca49aa644a592c3538898a0c94a744da650ab50930c4da8c67bc58f2f))))))
(k 4 7 0x4fd571d14f0531d212365ba470d)))))))))))))
(br 137
(br 118
(k 7 12 0x46c2bd728ac1432e3637e669fbc52d1526fc8cd32768aa465c55511569d05237a9410a9ab96e99936af33df2ad2424fc4fd7f0924b152ef2d17ed3aaa0c91850dbe69a5e9acb5337a9337cc7448c60c155e2fd0569952426362fdf2e5)
(br 124
(br 153
(k 7 16 0x2b43d51e316228e9114e52f11b1b2a4e1a08c5234e182aec7a88766c23d4e8dd7d9706353d05926888dd7e0a21d562a2a0d7cd1ababc86a36cf0672bd565093a196af2f2bb82adc5d90e709524e93647bc4314f5a0887829517899ec7)
(br 103
(k 4 5 0x2fd052ee5b95182c6cc7)
(br 99
(k 7 12 0x8dc95093d45c62a9285595cc7aec92aa42367e8ec54b7cbeaabf15a46dea4561a4860297b245f856d0457a9ce515b253262a6192f3544dadccb84c8c3152540523202cb4350e5b94f052ae5587d2a4e15451d4357ef1)
(br 87
(k 6 13 0x212a712f8a9ca78a46558b5ce509a89254bd231573954d5c4e54e929828897ecb94148d83ab9a33f13fabc6c3c6be50646cd91b558f1414ab9fadc5bace9b)
(br 91
(k 5 12 0x8299d254c433ce4918c14fcabc85095591e1ab3f8293d94a1a41636335e2bb)
(br 159
(k 6 11 0x72a022ac414f66f33a9c6a88f286830361d8475715a4346d0e8e98714c829e28f0d26a99c7b1563797eb6c6c709e2aa9158ea0a19e47570d55fb94315aa78d9d4ebb)
(k 7 15 0x484356122be872bea99bc09f77a1877a9a7637aac48afc3155654c66cecab64868ddd25829e21f57e672828297672a727f8da9ca1e5ca097e3965229c7f978e598892d057f474a0cf4e530433cbca4aa67aa0a868fe468a797c6c5f9552fe8278a0298c85395dd5c55e7367)))))))
(br 114
(k 7 17 0x15523692cd5572729acbc5f99f2948d1d1113554e4558614f352373b698c72fcd3968c721ccf2fd7791c049784ccbdea88c247a869cd65a5a8c791ba4af8abba50e698ee08d9aba49db545167f1132d574351d4a53d5388729d9e14257ba4a51d2b932d8e46d1133c9ab057e29d6705)
(br 120
(br 152
(k 3 6 0x141749be97c7523)
(br 136
(k 5 8 0xa75cc34c923637d1b86a76b331c29d5734e1a9cc8c44a4a1ed555c9d33f)
(br 148
(k 6 10 0x2366fa86f52fccb0bb5b95757aa64799b6f9575f8d363d6c648b8d5d9734d67157b3ce5ea6399723)
(br 151
(k 6 12 0x69b2470ce4c7474385579ea4a48cc9a2a928ea730d0afa474196a1a8d9aa2f7418a8afa2a3b0116e282c78aa373b)
(br 157
(k 6 16 0x5790523b25485392fc67176af20b019f9236fa1a20b3f999158dadcafe1c24af5112e950e82496c2a48e9a8a724ca429199648e1ac7)
(br 145
(k 7 16 0x4945da4a4fdaaa8abc928a0a5a50e7ef50dd76b732c4f60a928b7a08a0bd63a474cba88a19c2bb56992df1aa24b415b8e953b4c65b1c1eca1dc4b11bec996afe8e85bb7e7b0d13f5789faed6e53dd2282b76a92d31d970105757b5ba4ad35d53d5142ddc33f16e8750c50571ab8b79f8d1438b7a1abcab9c2df7a98f39)
(br 160
(k 6 13 0x639a3394ccbf32d3d266699669f99692aac5b9be2ad8e4e94ee12f48d880cfe9e70996176a723cf526c8dafccb37c52b1e660af2dcc78e90e2ab775dcfd496352d928aac567b05)
(k 7 17 0x2e32d6357f5546a9bec18d55bad646b0a68aae5ca2a65cf4a1c348294f50e662ef05614ad9e943171415be3fa5a69ddd4532ea20b73adc45dd4aab3846face7228b7127e6f9a733809254e4b386c74a1aae5de361c2df1928e96e58a8a9695aaac967e0df49459c6ccbbb951ab9578ac167a90d4c2de5a5c551556675f))))))))
(br 112
(k 7 16 0x16e918b0dc450d775327b0dab939bd843b7ede15a5da1c91adc7f9f894ce52f5f5354356f6985bcfcc916ecf63cb4850815f9925591d638b769a1b151be9da73210a75690e21abf6f98f331015b98e4ee2a9ca531b)
(br 128
(k 7 18 0x9ac1427e8aabca2adc55b1e0b3314582c6d3126a8ea0a41637414e5094848a9498e93253ea684a82234c733d773166b2d4bc415419690a29d098a93f9cc8c5698e2833f15709485aa454a0cd5459c95797a36f511a528514e9c8a869a86396e9e869972d2e73b4ce0a475352cd155f992df)
(br 136
(k 4 8 0x99a251b31c77434cf28b23)
(br 132
(k 7 20 0x282bd57463ced8d4b427b052f7231e54316d874852d4549497d5764648e1a916f9296392369a662fe362a73d4b57127f232a73b1aa5ba674116eb118ac728aa1a7a8dca576f54bc4d92f4954e454bb5f90a4959e33d8ec9)
(br 122
(br 144
(k 5 9 0x4b54b5b65d871a6cf1762b4bb4954ebf92d63a73352833b)
(br 141
(k 4 8 0x15f0df8296e97ddcc713d82cfd15)
(k 7 19 0xd55046f8dfa09d235469a7eb737ccf9c961aa8df3a5432a56f1d5511bf3960cabaaccf8e8bb20a4e6ce2ba3adf2fcd39a8b755e5e504a514339495515acab4bc9cb3d8f2d20a4bd2537ce9a8867cd6c24fd453a5614be8250673332e2979532e4c916eab0c76f9a71d2772fa0abe475d31519e1062f723578bb5fd5c8f1932ed53aba6ab3a3a2db7c48eae48ca95b97e47b4c6fb3c6fb1e5b29)))
(k 5 8 0x31ca7141bfa1b332931518e5bcb4baa8a176b7282df282c72836b969334b62b1d))))))))))
(k 7 20 0xf51bccb20274880d4d965c8f9101a9b2d835cce6ab30d111052f97e568a7a5f2d18d5922b41465054ed118092d0b35097ef9929015c8ab998bf15a80acd337887aae47ac15dab70f92ae8631a22b599e5d8e637e1c4edf278b361573b59aa69995e272558ab80976b33a426aab3c6867a98d2f10566a625ccceeea70a78c6f94d5294ee863d43a4bf43866ab18e6617d86c7)))))))
(br 151
(br 117
(br 91
(br 141
(k 4 9 0x119404809ea22d6b57ccf5f967135bd0b)
(br 129
(k 6 12 0x4443fade858ad3951d52c7aa5c131728f27e86bf1ea3d4ada1a3a9ca029b32e2e44da524cafe669c9c23156a23d9e3157713)
(br 137
(k 7 14 0x3a4c52f5af18a404bb5e8b9709ea2127767c8c8f1014d86b56a5699976ab91f5f1531bf2d42433cccee4ceaebf13315c7ad6c66c2eae136cf578be5da5cab96a26c80af51d15380b85292b72b5facf8f17e33d394acd5474abca5ea514abafdf233e12d31975f95b6999711ed305ebfaba321bebf3babeb3)
(k 7 14 0x679dc67850c2450c04ef2b1335bd2db3867c056f4c52baba8a03a86bf2025fe465aa662993e478b62c6f511e69919b1a666ae465eab4c31237aa329f0c3b3c057e2f4929eabf253192ced359880cb6af0b))))
(br 75
(k 7 16 0x3a448d01679465aa6cc519f0b40c5e85ea74cd325015dc4b5a274976770ee6b6798b131137a9a28097688a06859a639946aba3c9f07aa0294c4e5a8c8e66aacc22af50958aa3b4381a2245484c8cf130cb380a32292f52da94c647ac06161dd67ad85da52332749b2025698c42576b3166df16baea030b063b5b4c576662cd775713233c994e94940de269dde2633ca9aaf1348656bf)
(k 7 14 0x176cf40d0b1764d93a7893ea1a66818e645c8c8f125464bb999be3f89f6189d5985342499a7c7f212af4b4bb91847ab4b92ecb581a56bf212adace8189b1dc13b2599ade5dc8c55462c0d3f33829a3d76b797b132032b0f5949333b97b5b5fa163d5011013bcad4b3cc19a6d5b42d9f57)))
(br 121
(br 105
(k 6 17 0x232325ea5a93b629770922a53cac4b2566b22a7311933d4e9490aa59774f2b45f0a702303c50abce1538e6f563bf463c0c74a6cd1)
(br 99
(br 129
(k 4 12 0xcb7891a3f9274f29e65ba4f512d3b1cc8f)
(br 100
(k 6 10 0x12b0d654c4ca30bb84891bf62644e2a21247142fd52c8aa5c23c4deaa70a7808ee25653bd5318c94189ab44844cce71517a7ac6602488a09273f4656f55c45c8e26e3)
(br 120
(k 6 12 0x4c453a9e6587556c747114b8ec644fe3a96c4d390e2cd2822471358c44e46af538e6668a724a89cfc7723b6353c98d5dc6fd2862b4b7b8e26f9)
(br 75
(k 6 11 0x1155399695a7e6fc4c65d8c7314e659823a52b1cccb848ad4adfa3f5152b49cba4cb89c643a5af1eaad898e640513425972d)
(br 145
(k 7 18 0x234861be46a9cf945c4c44ce345d3c7195b04346c4d4e2869e7f4ac659ec7e8a78eee32e5091aaa70a745b2d2b508f6af11b116774853349515465c674a1211825a94630e3259721d8c68d3a54e3daec32d5e5d89e8a8b63f8ce3da7c7499680a3763119719cca3)
(k 7 15 0x4cc92c25291fb1b33c5b4b623e7e3d59e4e582ad88f37c4c5ce725062a1427493b8aa86a71bf2b1cc8a93137c4c2851e9596c52b2e12236b1b8c37ab450a9d7b315fa354428b6b7976a51aac133e021bc52a6a6798290c053b4569719))))))
(br 55
(k 5 9 0x48cb3967133252b46d0316759894ace269716667)
(br 45
(k 5 8 0x232af40d3323c4a5664250352c4793b132ef2b67a5ce3)
(k 7 18 0x6fc8cbb8489b8c8af89a068d8b3a59dcb523c4255e4ae3619e060b97aabd970eca2a8c80c0c80c6e4619e2621233d1ab3a525ac65573e489bc5032323151b28e02c9161314d1484f5849fa18b133f533484d1509925a9e27c8f581a37236fa9c8c9191a3013a686233094059629c406aeaf07c6b4648f4ed3f26e5623e262745394522dea94c4d1532444d3b0146480bc44d9cdbe202cf81915465aa97)))))
(br 113
(br 129
(k 7 13 0x1fc5b15a6f2e6f5304a6be48aa1b5f04fdcec6a889091d13989257c94aafbc4899ea7293d1733dc745abd48ec944f5738ea4a859eb3f22623d0b1ea7098e5bb9cc43855a9293af9236a578adca29513f4c5aa87d1cb512647718efd116c54d425d7cb7899412dc94c4c555f34f14e3e58e5bcec4f9cc16c8b5397c7ca2b5f16e2653b98abef17a93114e49af4753d436a6329116f122b5f2d47730572bf)
(br 133
(k 7 17 0xf13e52b2ef192925250da7adeb1c6c57aef3f2fe23c948f9649ea40633635aee60a53b9017c98216eff635af0e406369f8789fb6f4fe462bd131ea62a2a89d044055e3c626995f92125abf92b1c2f8649e2c737a7ea30c3bc489cb460c65150df3f13f89c8d6b2fd8f6725a8d8a6b56c994f8dabe463d50121af146c3f4ee30e562be1ab3a4b23639679f94757)
(br 145
(k 7 16 0xfd26414e8baa942728ae62cfc45abc575fa3f672a2845a824d94238bf4a0c5472ce44c94257be42ecfe4ad5e4dbc4c9ab9150bdaabf4c9133019fb1c5eaae10d8e538f6af8f90a5359fc38abd3f31d76b718633a9e5d97353eae1c24c51d2be9246643012ae90bd4709eaf94547acfc9e89f9f9f2fd5b93129a544e1a4a429fa33012028e992f963aff1b)
(br 179
(k 5 10 0x19357cafccd9b5cca0ade1127a8f53262a7c9bc8c96f0ecdb1d57)
(br 100
(k 6 12 0x46c8994f0108545461aa4b1c6461d7a2f57f1326e02c7394338e1262a6c353f6388dcfc4551e4495ac726d5f89bd42fca24ee263994a57cea4dbe47a9f277)
(br 90
(k 5 11 0x57adce522a15f4d26d2b50de2728f58ca5b0d0f527e78a9c772749fa665fade269091386a5af9)
(br 95
(br 91
(k 6 19 0xb795270a529690a8ca763f63a4062a55e22908733f61a384c378931434b5cfd157a8f51cdf20fe9fc057245429cfe7b32e271b)
(br 187
(k 5 12 0xf10a8de6aebb16c4f5c2809ca38716d3abe9597661cfc5d98f33)
(br 83
(k 7 14 0xf10af219862be2a459263dd5d9707e916aebb2562658e498f623afd4598f809773f1fa7a87ad562a86ccc4ae0294a3a5062a888c39aa42868aac4c8ac34aacc51d7c880aa50d455ea262a6a3a94a925ebf48ed4461cd5e24fcbd53449cee331b)
(k 7 15 0x2034114d80ac6c32ab2b4cc2b4f54a4e545a5615ae15d89998d5f131fa42a2a7aa6646c3e91d70bf48ac34714b519112869f28cbc44ca7e70adf011267cbd4479ea86a2260cce2639b1c275fa2ee5a306662d9ea2ec458f661873598bb57d5e3677))))
(br 171
(k 4 9 0xafc4c11d132ed3958ebe63bc52b)
(k 7 13 0x11b149638bd89bf48dc447ac3427f3b3d6370115f9f88e038cfd4fc39bc5bdfacd96d8e202fd0c342a623862b0d0fdc3cfc52a2af921b218da56f127e14f1b7ea42179a69c31b80a1a0fd70a52c71318694a7ac6d2b788a50b713485354adf23f4cd44ce1266f5a0a847a997202f93d53911ca9508f978a2a29e219523ba84cd4558e177331e31b04752a4aa7a6623e2a60b1e272d)))))))))
(br 129
(br 105
(br 167
(k 5 10 0xa70a24253267a768987324c6b4bafd0b1da48d1b495d2709f24ece17a99e29c5cb3e26c7)
(k 7 15 0x24b630ad7a9866b19e1d97635835bd52e0d631b0c3597ccf46c8b5398f7308ebd45bc36e7772aa29d3e29e3a49a6d3b1764b93b2654e1425f22c8f11611e639491d19e764c88623d86a71ec5694e479f270aed6e3587a8f548a2a3d55a3d4f18ea9c53894a9eaa84ae76f0d6c9638632d53b14ebf31c53ae59f13))
(br 71
(br 160
(k 5 9 0x53c4c5cc451b167406162e4c38892550cd12ec54c062a8d880ccc2daee26bf)
(br 165
(k 5 8 0xa733c58d6e4750163d0c31d4e86a227ca174f16e4959e8598e55c98b1d0ba784db1e86bf)
(br 95
(k 7 17 0x1dd6115b132a294a168984bc767e8d8b3c76624a5318a91563bd4bd29a5ea761b5ea569295c8b960ba431439a84ad7aa4a31e26f90ed4748eca489af6622dd6716e7e40499c4d1142d634b90d16ef520291678917cbc474a2a2031553d257a91b618ad4049389a135f1222ceed5ca12bb22a61a2227626e5)
(k 6 15 0x15f2173165c92a1b433e4539764dc4c7aa1a98ae65c9d2528ce89a16afa227cb1c25e3a88876add96cf))))
(br 137
(br 103
(k 5 10 0x3ea5cbb1fcb708632cf54b98e3d5266f8659ea97af8935f976c9)
(br 91
(k 6 12 0x2ec4b9961966f0e22b97cc799a620de715d870a526f2954e29deaf137c186f1cba2a252631e2bd23a80ced4e12ef1404c32455f2b666bf)
(k 7 16 0x18ac92aa5d8f54d89fbd455e7ef137d77252276ee2b8fd78a82468c6aba4caaa02729fc3eaed2e2ec3c70e5da5d314a4ee4047a9762ae3315a6326c939d915132f92a331948fd5ed5472ddda72aa4753194aee15b315ebc54ebf08e9928097684be5a72f57e5c85fd55ea3d5c2748bf3e47e8f2970f2a53d5e2c7)))
(br 95
(br 161
(k 7 19 0x18265ae53b2449748486c24c959cc5176d121af1212f93f48e9721230d78cc541060cec72af5724b8a750612e908e92d292525f23a9b19f3b1412bd9d2e0be7f0967719c233165ca2c85a7d3b0ce9b5b8931925ca6cad53d8ef5)
(br 167
(k 7 15 0x7f1264c8cf4fa665dd5d5f12148d3308d86435018495732caba03210cf78c75ea32c8eccc61c2c6b4da5c28a46bda62849e24866a3b5fa0f5919f2911fa78b244bab49f4c82c92f01324df424ed394ad5e8973f59e9d8b95da9c768df84874af5728e94d789257c9fa4ec971d44b4cdeac7)
(br 185
(k 7 14 0x771297aa5cb38762467332ecb5b8cbab8c34d9fcafa7c1cd0132e659fc9f22d6ed39012f55f436af6f09b2eeb3d3456ca445af56e40452e02c32528abd5094bc2c5c84e9cc33a2d6e3d53e0fa32ce6f50e6914bb3c58d7225e12bb179a289b4c901264e94453a23b4d788998d9723d465b0d8b11d7aa6ca0bf44dba6520beb912574a6c39602c35e87a97d9ea71924f98227d724a5157a9413261212d76c7)
(k 7 16 0x455ea84e1da713661a9d3119eafddc40536c70f143494a1a92915a0a46f515135ae486c26c605998ae7160ecc5c245a92384a5c3d59e3d6de74a2d3318a3586baf9e293399012ab315dc25de34d24b414fc358e653c8c2de1b5f618314d698a4ab0d550d424f12135f31c4badc0ae18d4f8b5ba4a239d894cc5111ea7ec34a4a4a7ea9ab496986a465ec744c99637e1a5eb253767))))
(br 77
(k 7 13 0x1235cc789bcb196799a5c7898e9f1fc5fde2a70ff4b1e2869d2b523a15a472949710d8ea8a25e16b7adc9092ea77893f4315a2b5ea84982c912e3fac62ab331867f9199249d3ca194f50e9614f01196f94a592df)
(br 161
(k 6 9 0x3d59e789d297296809be74a9c2f9773f8473b9164f8b1bc43a4bf4b53adc0dcf9808376598a749eac712f3b)
(br 101
(k 7 13 0x324869920e6ad216b52a59e78a5c55d774b9e212efe2fa7c2f992384c96294233d62a0a524d56a78986a724a474e5a590b1fd9723a80b3c970e6b1a1688d9cf9788afb0d5719bc5d9ccf2ae29c7f33d77b3d8e464050d32f2127b1113359d861fec615eee6787f31c8efeb70964969e12e7313f6329c53d3de2c7)
(k 6 11 0x8d0bd469ac3b2849f101b9b1c919be385ea405f2629cac90d670ad4869eaf118e5e9ca246b17a8fd929725a9236883ea5c3ec8c932d61acf))))))))
(br 133
(br 99
(br 103
(k 4 7 0xc922692916a5bd52324ab9)
(br 94
(k 6 15 0x1be30cdf4ce264cc116358a92e888ef1324d7ef14241fb134cccd78a4a61a130131480b9426e56ed)
(br 148
(k 6 17 0x44c968c9999a629586258e62ab15898bf2b59643672958d384a36f511369992e537c32e2a4659a6194a6752d3349fccc9cb0deaf109b1e32b7a97efd)
(br 76
(k 6 11 0x11348c4dcac8d246709014b91a95b2c44df24255e176fd27dc299afc226e15fb2456a560eead0ada2a724c69b0d6594d32a86c4ca380986f117ed30cb708bf5794a66a12969a6ed)
(k 7 16 0x1250a123447b86963852e91992bfa6c28abc5069aa19263b5a66489b386472b1c23d4e14b9424c4e13d470ccde226c789dc971c36791b2c2ec5c9be9b62c95abd26258f569892d0e66262ed918b91fb231da7accc95b4dc2bf12e478a13c5965cd434947391880c8e561fb23136932033328649bd57e1fabf64857afda6751da26c78cad1b7a9cac3142529be324b15f9763d5722fd8a3f58313)))))
(br 171
(k 7 15 0xa32bd251e2339d248e0234d76176f15e8aabc653132ce89a9eb987344da68dacc899252c72323d154353344d5e5350d8d8c34cd1b49652cb11e7aa12534d32ecbd91cac5194f99b26958fd2cea7acc1dcfecb1772b919254ada6cf12e1dc17af4e12ed2989844dd2f12265cc8cb7346564accd34448de31353d094944bc05296583861a6490d80b2df2df13648c69873a7accbb5b9bf4b)
(br 91
(br 101
(k 5 10 0x4ae3296d34a6d0d2333d2916a9191359d6332b014bccc3faef1b)
(br 149
(k 6 13 0x44c570a6b0d29226af69b164db562fcb623d773f0738c8d5918a2bd5a63f57f6330e8c8b63e646df)
(br 114
(k 4 10 0x11925a13294bd50d3b5a63b8f58daccb5)
(br 93
(k 3 5 0x1a64b973478ef13)
(br 79
(k 5 9 0xa6abca59334309761a6658d4f69a36bf17e69a3c80a9653e36b329b39)
(k 7 16 0x44c7897ed353c505a6a7a47330b9a78eda28ce3b662628ad23cb3748b321a8ad2ca6cfd4f46dea5b50d53d497e848a36f52bd317c8bf3e64a0ec45b7d490f15e95f3f122679f33389d5429ef55f8ada189b3b4aebd45fcfc5fc86322fe4b63074c850d3e4994dace37d335f8f14ce262469b2fd9e2fc66a26f15e9662ce37012de52c5cde3874a48cace9e33d3337d232ff3f56e2739))))))
(br 75
(br 103
(k 6 14 0xcb2fd092c76729e50d964fecf2356d2b1be2ce659f26f9d355999768cc4c99a3c0d713b994f1f95ed32ee434f546596c5b2e699cc3c596a3)
(br 95
(br 179
(k 5 15 0x202e1046ccca12cc777aa0264a56c59be5f0b64659280a5659b0c959633266659a7e9b232bb)
(k 7 15 0x6a97c465c298a54b9d2456b0e5de7e99c4cc3a66cb0ed709e24aa323c57729e99b8626bb1ea4a8e27899684a7c8988ac35e298a128c89fb85417a9f2c914d99a465d987b991eb7a26c58bd3867f01143c38cb7a8f18ca0220321a7a47632f650cdfb195569a92406975b15e1dabd9f865a03452d71317b09c3cac9583bdb5ea78a124562729))
(k 6 18 0x1327318695a9e6295a80a3259e623b54a3b61266b2cb1852d8d964068643546456669b1da7498b13155769526694a8498a80b8478ca41c257c359664be430e26bd)))
(k 5 9 0x18716658d4f5faec4725a227872d92644cde24d7e99b7ca3)))))
(br 137
(br 114
(br 99
(k 6 13 0x30d1925abf314a526a70853b85298c96222ad315a97968974a57ef51d3091423893a2bce15fc0422abfaa94a6793280be45c8fd5f997231c219efd7a932c9)
(k 7 17 0xc92bc648a5479525696a76b4d2d1fcbb48c648e95d8ee5a9da65a5c7c91699986768a2a3cd57ea022ce121fd3a46cf527e3d4f93f636708fd5d88ac066686aee67d547c9fa67b4c9f91b7aa86989da18dfb195391b070bf5769997b573b8339a6fd2b48495a2ed160bd868f2ae5d9db0d4a480a047e9dac132d2ebf))
(br 99
(br 124
(k 6 13 0xad4e5510fdaa83ea655a848c52b682bf2742fdfa1fd9678a132311d4d8c55f8b6d315a23b3b698ee30a12f51c30123a869fac91eacf)
(br 122
(k 7 15 0x282a71be4d8b7c654ebfa5d731922b7418ca8a2a3558e93392a122b36796cfc3251d5967e84a4a86afc4b5e28c97fa08959ca3b1523a868b98c88eb7e5a64845a5c8ec557e69864bf64a29c3254efd4784b9ad6e8d8bf25d96e11a6464f12dd2d4252e5f8f13243797f532332b4362b292722dcb142450a132d24d2e06b8c96ee62bd923f48f2132d38484adda6cf)
(k 7 17 0x29d23232679324ee824ed3625d7a4ac37d2ebd618d3504a157ba44b99e16d7a30c9b1aaa191a33013243eafccb11548d92678f2404c920264a9cd32c419d372b21a1428b42aed7ee12e49d97a4d8e2264a11c3312f5494657e56c95c8ca2cc47097b1515ac98694a515154b50d1aaa98a72ec30cfd6f4cd5a595d22bd7e29572bd80bc529)))
(br 103
(br 124
(k 5 9 0x25c21a97998ca4ea365db2412f1d122bb5f95eb39ead3)
(k 7 15 0x25c8dcaccb1224d9a2436465154e8da325985396e2b61a8dba5a67099225ce1324bb2451b5fbf42d93a5568a4b51542486847b862a4ae12a726c5ba5a8493664a5da64fc7e8e9265a6a727e9cadca2cad5e3b9390ad4bcb48ea7215aab236f98710d27f9b649614a474c355d526aa4363a2cf29476322d5199ca5c5f85cd554e5ab4c4663a9cb7e66f51c212ec90b7196f9768d8df235d301))
(br 91
(br 93
(k 6 11 0xd10bca9a9c1e3151e2f9229bc29da22954256b4c1e2bd384af57eaf2310d68a5c74a3c8c8bd2b60234df27098a710d1788f1436467696adf)
(br 153
(k 6 11 0x145195b4d551d4e4122bf436aa688f134cbf46ce18e8d39cbf45ec25d1f672b349435e225d5f749c301071569a26293a80be509)
(br 141
(k 6 13 0x689ead32fc7e9314f5e2969192bed3958f12852b3e6039717e6986715ad32fc8b11c5f9a72b2827a9f259c06be17e69be51142652232f59d8f15e87a88ced4acb35ddbea7)
(br 105
(k 6 16 0x2d2fd304f917f2b06b9f8973f47ece4f93c4af4ad3fabaee45874bf4f947d6c7a8f54ed293e50d8e8abc352995e5c358f59d97e3546ab36f14551ea708f55cfe23d4e8a83f09)
(br 83
(k 6 14 0x4043d57e80b85094e433cecbd15c23a8b23a7b26d7e4345fc04a14648e9c84322d5f91a1295b7c4fd164756a1e26fc043c5171d32cc35f94215a567f23c6f)
(k 7 13 0x1fa97434f948d7f11659c7717e8b424529539198284eadbe7f0c5a2c1da03936f91ea99f35b4ac5f957adafe96dec3d4d638586388aaafc8f59d1648d5e13a8b202b32bc458fd3c478be63a849ad2bcb81a24378aa6975cc474fe6fafd5f4ac4e9497a9666f835bc5a30119745be6b73f))))))
(br 71
(k 7 15 0xbdd5c23b57b7a12d322c7c9a60bd2e3f55e64d6c7c9e21c2fd1c2ed3c52ebb0bb7696c7c92e64bd4ab89d19c5b78a120479fa5c1b4a5eb331771b0ae1675714d768d957999ea7716f4b83eabe972e57625e663b57a2cd333bddc93)
(br 87
(br 179
(k 6 12 0x23a808bd7e9da8ca569712e9697699a76aba844ba9c688ee5c9ea6193625d96f12728ead47ea1ac9)
(br 171
(k 6 10 0x19348c538ae1ac7b789923784c918eebb0d5538ae22b0d1aa86bf5097c8699f4224fafd2930114e5da84af9f30d7886f19caaa1abb47509769290ce8aa8294d54afa9219d6650c048ac75eabf)
(k 7 18 0x11d32453dbe931292b91616cd76f34c769fabb2ab331fa7a8bb2f529788f55a8fd648455fadf54cf556c7ebe450899aaa56a1899a98ae37d7a3e6773f5ec9f9768ec6caaa03335f8fd57cc991955112994ada6a7099498f15dabe948f5999977f04321a2bb5fb7a9ebd899a9a723b57a2ba52a76fa664ceb67ca3677)))
(br 83
(br 105
(k 5 8 0x3d431bf462a643f6dead1fa2b972bb1fb0915770cac265f230deb1b)
(br 124
(k 5 7 0xf113a99202d51327e93f70aec5487f4c8f5476520968b9d82f5d9271b)
(br 141
(k 5 10 0x9fbd4ed44535277092f50d3242f47d435297889ed4c64a768ecfdeabf)
(k 7 17 0x325faf1424265ea9d54c788bd7ea2c117151198acad1d7a91948e7288895c8caac348eb5446ce456d04a107098d1d2f57b5f9d2f117b194edfa38541173191724cbc4e9808e117a57ce15fbf49d8bf78c05920b92dc8c2b465673168cc0425d7ec93a612df0b616de216d9294a1a2130d9196a5bcf11c286bf57ebb0bd7895f3244ba76de2396915578a1afd115b7c0509155629428693f2bbd57f33))))
(br 75
(br 93
(k 4 4 0x122f90ad70bf47e95af1)
(k 7 18 0xaebd47ed6d69304aaa1aed21a3d6722fd2269cf18099756e56435922750d0e996a8278a330110d7eb252baf891bd42cdfb0d0bf7a99235a2286bc5c21e2f53f67616656a564899a52bf57a25659bd6522ccbf464c984b7c205fa2fe3a98a228ca2a37e121369d8088eafdda748b3708dfa989b1fa2655a2b592262fd8e97a2265626e021f6225aafde235cfcb78f14ed26f90917e9323d55a95a12d3))
(k 6 11 0x15b1fad30e13fc6cf10f545ccc78a025caec7889b22c49aecaf96ab30fd5f92b599263c50d5dd5dbe7c8b3b7e662aaf93d63677)))))))))
(k 6 18 0x10d8ec8cc92ed7b4041ba4c2b5ea1eac54d47f4652657972709e2998e658d734cd6e61afc539015facc5f8b9c049abe54e86b2c598b55397e749927898f2b)))))))
(br 117
(br 159
(br 89
(k 5 8 0x19b20b5f15d4e1bd6f134ec1acafc4d7f4acab5397f1b)
(br 95
(br 133
(k 5 15 0x15b2d40cf53a5230df4cc1371d2b5bf1334cc3c78df818b64fadc535358c9038ea476746caf)
(br 141
(k 5 9 0x1438294c1edbf1322621adc80a26d34ac69a8695d5cc3)
(br 149
(k 4 8 0x11322680d5c8f61c5bddc5cd9cf1)
(k 7 16 0x5cc7a880a9dbf1d1a3113a48ec6529125ab9035b892adc80d5ece3d482a13256fc8c20a40a52e92e4e13b4f93d453c65be16f5b982b5c751157c53c6494ba607430a78c8a721dbe80a1291ccd5b222928f941503425015b820e074316d4e13a572ec438b931576415225690580a3aa714e13a878295591a3b5701999d4e1150e2f8de3da66274c61d8632badc15d1143a3dbf13))))
(br 91
(k 7 19 0x23adf5391d414f5264b523adf3e6463d501798e9998e9858df8dd0c809231acdf2d5363d93e6190169a363fcac33e462e448d9767a66358ae78a6c40536872ec4da2c8e2e64715d0b1fd23b398310519d7c514d64f43315d11177096fc8c7f0f66f538629bc3dc8cbe1726b698a755c4c8e87cc151d54cab899e23d6062e63634e168f)
(br 83
(br 129
(k 5 9 0x22262c64e9425051118c85cc6462c15bf133c523)
(k 7 20 0x19b0124a8c8bb3160a7895adf30ced3e420ab92c4b53b6864c888ae51e2f48ea4647632c533c90aaa23e6ab39359ca66ab882ce64a33e3af517711126173235d92348a630926a82c05be7c88d69c4d3b15a8891d119629f3234cdbe1628fbbcac6f9a276a225896a7c8bd84843c15012d43f628df57919404404b69c95adf3e6263e54661901698c396dea406ae404d142444ebedf30e571b))
(k 6 16 0x1232324649f859e690a363464654c41878a0ece1acd1238612f99ea9856b7d1ebb22c56a469b34cab89823ebe37a9655a46df0bd5e87)))))
(br 89
(k 5 10 0x12d3c4a9abe15ca0a5cb53b48eafc98d7e87134ecab)
(br 133
(k 5 8 0xfd2c27d6a2d50e83202829928f12d80a5d230ee4b88715ab725c3c5a2af91a6713)
(br 137
(k 7 20 0xa75dc1778f9496e568b74963a474bb9690998afc474aea9a6297176324bb949e698d7c629092caa9ca6868e85fe0ca2aec84d74a1d4e5a42662554f52b4e93251d3c4ed18abb0ed11545532a4e1a082ed5e539d2aa99a62bd5119cc8c8e884c8d293ce8a25e724a6b72b14e4786f5ba064752923af50b4c163a476530d14143c0d2b5f88ec048ebd494a3b0d16f674ac94c0c934ba7333)
(k 7 17 0x344f110e5b94114b8e94bbbad2a08bf8a9e6afccd0132686c5906b9c0ca2a4a40e823a4f5434bb988e92e5252dd1d306ad32443a2a20e0a5ca3abb172314d127d3184868c95f29c93543539829e6a7a18bf0ed594ee5f9811ea7cd154ea5a530d4e4f30b75c95303e1eda28d086bf03335a5c4358a509ea8353c2474c465723)))))
(br 159
(br 99
(br 121
(br 137
(br 85
(k 4 9 0x314404de315164b97caf14a509fc930a683)
(br 100
(k 5 6 0x20d412762ee825055af50a9bb8ad3787e38646e3)
(br 145
(k 6 16 0xad71862b8cbe8b0c545b7c38d167f21c17c715091a17e425685e829be5c84643aeca7b3c718e92f9be9718f4590eaf)
(k 7 16 0x1095647ad051d23aa0c04b988f4399e2a5d216d725b95e05973234b77188b21cbed78af1c650ab68f2546b15f152e45c91ecf15e5f378872e5936bc6f142b71428b41c144453b968f58e8e938d5145682909be1eb412cadf3f55a44a5c37e3a47471485417193b475d2405415c8af37e22f1))))
(k 7 15 0x404478c9236e62e4de9ac1480ae64060ad7d7cfd0be474f5568835c85f34d0950dd2415c66292607ac75a6789930118a7a9c638d067ec148ec2482c469e4942dc54b92b4c54844560ae922ad34467624c8db8cc92855e52d572b0fe67870a3a5f59c78845a84c94ce0295a874f20b3b0f10cda7a848d45abdc723))
(br 133
(br 118
(k 4 9 0x1aa15a87414bd8c896bf0fe49cacc3)
(br 97
(k 5 11 0x1bc3f65650d720d3479c243a862617c0fcbe9727d368dbd5230fe378fd91a6217cb74b91ee3)
(br 113
(k 6 13 0x44c60a73194a52b50d6726d6b109478c5a8cb1a2d2b2f85bc25361be269746c455290fa89d0470a65097e88abf5828dafc44d163f4a1a2d3723)
(br 76
(k 5 10 0x3f5e27cc4c479cac512380a6c9186aab505263434444c5be55646fd282f989889bc656bf)
(k 7 18 0x7a8df51926971368c8937a9734b203232021fb01ada360a6ad46c8ac2686918f5355113858b1bd0556cc146c56b7d0948d418cafc6a8e5809be848df7e8e562899b4deb2b1237c8d52fde22732d7a8f922cbd3847a88f7097a3160afd1f2c120311a09ca28688bc4c5384cf414c13e42fe86f5998971fabf444b98484bbc426dfa21cfd56a0a1c2fd80a32bf25a82a46c509b8eae5bf13)))))
(br 118
(k 0 0 0x0)
(br 145
(br 137
(k 7 17 0x2fc88bc44260ae90415d253e029b3f87ea0ae90865cbc54e1fd76405f23a47495d21305677185ca9cb3b8d5e284315524b976f921292b9431b8d7f572021ca17dfb4f45453c95d27090178a1229e5f65c55c95017c9722b55e07ed3eaaa4a4af924a5db957e3f59f4317641a1218abb7c9c24d9fa4e9013e4fd0869d7188367adcb794e5290521dd26197629e12238a721d7e708a778972df)
(k 5 13 0x3a429c17cfac92fc54ba543172a139602469057c94355501395fae3))
(br 149
(k 7 19 0x17c3d8be99ad6cf8fe3d5860cd2657d7ca096d4f829558e94f5fb8cd344474a723d499d5c99c6cbbbf4c1a36a7236c38ea4a0b6fd6f8e984ae63c4e93d5251c2749397ac1682414b2bf4f18887eb169c9aaf51fae3394ab2fc7aba456dea8a89b6f932f14243a4de2ed6f054467713)
(br 137
(br 124
(k 7 15 0x56bd460b8d25444fd1827e9157289ad3c4550f255691b7a862ab5aabf1ca21d392944dc758a476022671b495ea5bb4c3357619d5a4d9a647892bf456aec9726b155f8fda88ad998bb554c92ddc628b1b809217ad04378a13147ac767284a6a1aaf599961505093048ecce4b0523a20e4a908b2c9521475055fa66f1)
(br 136
(k 6 13 0x14f4cc969ca6f880cb5252e60a90ba453b844bc24538972fcb72c5be848c56695e61a3614f0170bf4f1)
(br 154
(br 128
(k 6 14 0xf5a0a62fd585213a48eb4c7edcd3911e709617a9c672cb47a9c271c646f92d74c141bf532e4cf9682ddde3343)
(k 7 22 0x23472af437e732d2c2484cf54d5d474a5186e538cb115b33386325f9924e60a849514cd41594d39285fd55252a3054663619e37c83b7b36476671906d8cafe8637c2daa16f9d26a922a0ce45c7067099e60e674396bd45f9926f9d2a185fd0474c154334e4a5bc58982e9186e3264bf2c3414265a3d4e38da2a2fe62fd))
(br 130
(br 146
(k 5 13 0xa9a3af53f4b2b8cc5141419a6e92945d8a58e8f53a51da9d443d63b333248eb04546a6cf)
(br 153
(k 6 14 0x1bc9d94112e9d2ae3a12f4f808f55dba43d63acdb7caba36bf3248eb844db949d97e55d2e52b8c8a874a5cab525150c2bf38eae5c94af1)
(k 7 17 0x4e97ae9394e13343699af527272941719728daa2708e97889746dea8a8f5649190c57a94f74a2b396f8f15fa031d424505ea16f5b2a7013945b91e9718b1533dd223d1522ac5285aa4e5016094f474bf272c5654c97ea122728089c8b6de4abd4476dae93f5bf2d)))
(br 132
(k 0 0 0x0)
(br 128
(k 6 13 0x2fc9d32478b7ca18b49f69e55d75a087edc51953ccf2ece132470afdbf2d13a1d5be5fa32649c62b5ea38dc255ccca9ab21e2853a4d5aa94f5965b21)
(br 120
(k 6 18 0x15396a42f5172282f5286df9c94390853d957ace4c1c84ea50e6698a4a11e1f9625288f69bd471b2521126df16c37d5a974c4bf9d9253f4b746492a84b92728d4c4cd708e95e9571d)
(k 7 19 0xf50b73f4df4ccd57aa62272fd7197237cd529efd5f8e1929cb1d0f57eb24a9833e722de76f5272e3494e12a2575517a9c2df24b338ec64ab09d95a9696e909aa999338da4af5272929aae58eb4c5a5ea90890bd4c14c65a5e8f52bb5b4ce3255ba45fa2a0d39dbf4bf1fb2d25a8aadd21242d5276df4cd250bf6f8b17e92d5bb84877a98f276f54cdd341))))))))
(k 7 16 0x202bf1eb3360c631f280d0cc30a6be4cd4761270a52496827491d38602555fa3146198a64d39a798b92bd48ea4ae93948ebf42dd5192a923d54f9ca43011c315828619d28a9caa0c14fd3845b7165fa425ec0632e32acd3)))))))
(br 113
(k 0 0 0x0)
(br 121
(br 129
(k 3 4 0x17719e5bd0ce9)
(br 141
(k 4 10 0x2ec8b33d6e2d9571319f2b3a557)
(k 7 19 0x4142ed0e16ee93d501a78bb0f15ba6c2ba0cdfa192ecf06fae4f1294bb97c325528f5d936598fe4b4b38c967a745f0c92da3c2bbc440aed2e4586fa5d5e0aebb0ae97ab8cf15d1d19e9d05768bc41e28306b78a2caf18cb326dbe82ae45da3d6e55c4c56caf2ac9b0f19d86e4d9458995ecf4b847b4d230ad4b53cb310941b7caf26d135bcac74823d36515ea57a5c67055add3664b7e5733)))
(br 129
(br 95
(br 111
(k 7 15 0x29d0b2528e986559726b05bbd63aaf90e9b24a7ea0c7e9ea26af520aab8c8f53e4e992a374f2627aa4a8d9195691916ef58ed0c9aa2a21c8090ea72b64a21e37730a72de3a85a2282bb4505ea505198ea124d6028888998898a0cbbc750576c4c89a02c90ad928ad15623a9cbba5cc323b57a799323)
(k 6 11 0x5bae47cc047d29f1924a5b8b3c9464bf48cd0d0e11d5ba2c6b48ec650c8fa78839dbd42e45da1c7f25e8698afe4451e4951d24501276f54656e16e3713))
(br 167
(k 7 19 0x2031d46c9f12237c98af49180976848875c9da729194e466866c651b5cb168e9a2a8b7cfd2c4bb7a8a51090f71b11bd58a20a8cb14bd0ed25405d261a9c2365b2a683538a74b8bb232559a6a1a9c68a5d9f130976298685a6a989624c525749c2505f29b)
(k 7 15 0x5abd4fd3b4b93a51b42d152527a96e3d5d2859c3191fb0115a62b247487ac749cba63214f3925d332671d3460a315931348c3456e1bf19439012328725d05538e511d8c8b782992f51199aa0a4956e76ae48cb4626cf)))
(br 133
(br 171
(k 7 15 0x2469b2462dc5fe475d2d44be1d33a1ab61fab341533a7bd43c69e478ce8d923598f569c0459976579362b441ba478c052f2b074add363782ed0645cb42f53c2dd07213b48f24296a5c4dcce263148eba5292e4d19585b8e95d92e7695e17c4e46df)
(br 89
(k 5 10 0xf62d5a63389e3d5468d88c20dea7e821dea89a65192e5a68dadcaf)
(br 75
(br 106
(k 4 9 0x8324d2350d094144995b0128cc5)
(k 7 20 0x53c33dfadf31617c35b3d7789863de2c3405532bc9d1e210c838e89d8495e48e26cf4d8df20ca334d5b1a6b72bd1ee90568b3ad6da88ab64aa86df78a12a49828294f50d2b56d230b6cf34dd20f12b8aa9268ca22f123c9dbb96edf899f23c50908ed3d2b56c8f59dfa3a60a709f2df80afca1a466987e9994f479434d8fd27441d0cb54e6265789b51bd45f8a2ade269891395889a76028c9c2c5))
(br 179
(k 7 17 0x13ed31a70119cad2ec7f6ac8343afc3f4ac2ecb95b93b1310e7480e478fe9b29ea30988b94c50e88afc8c90ed115a9378a12056a1e328eafdda7e9f246602555350f15da024d99f311060def13b4c52d65ab74ce262ec5b4ce56df)
(br 79
(k 3 4 0x5b17278a669b)
(br 91
(br 71
(k 4 8 0x22c5fcccbb14f4586e99d0c9b14f69c4d1b)
(k 7 23 0x3a6974313cc319cc528d2d42450dbf012bc6f3f4f94cc809617495b23202e508ef5123465bebb9369995e3fcac23823e1c345314b501355e23c5da4b5fa82a0c748b0ba4a1286b978c8dbe3fc4c2e626d30a64190e8086191d2e632f11d331424ed106fd091aa9312e5e2475da5083c6a68b56c4cd39d32b1e27e93a4ca0a60c04f96f8f556d134ada6132d320cfe40636bf))
(k 7 30 0x12743146831ac5b1bd231054b4788b95d98a7e93b236f8ff1334c232ed08abc51960e26a6a5a99a46a29c235926ad245054244c55afd314d158c5cba47ec04f96f83b4b5415016fc4ce93d49348d7608da63fafc1ad7eaf)))))))
(br 137
(br 124
(k 5 9 0x2b44e9fa55a862aab78d8975dafc8dc0455a36d1)
(br 111
(br 92
(k 7 16 0x968c32fcbaa2a38672a73069cd5c8a95a20e7248a3295ade462842c54f23282b5246bf9d85de465fa36a714e8cade3a2ec3dafc509879ca668d8a15fa9e6a21ca08cf29e6b194742d8deb5b3bd429e3a21cd19197a76bc511141958aaa9d2b25757256b7496465e8f546d674966a2568d8892d74a0309)
(br 141
(k 6 14 0x3d4809da0b6af99a49567057a8bb50882bd56a415e26484d50ef54457ea70cc539a2273057aa12889dab7)
(br 118
(k 6 14 0x25a9092b84afce912b7aa428e95a5d9576ac8c8ead49d8a76ac651123a8c96e246ad0754ec746acad7efd131a09194c63af124696a3305)
(br 154
(k 7 19 0x5fd84276deadcb47ac95313151d27319485114545be725dc1464c2496864bf53b01067a3d2ead88f7ad4c4b97e98919275eb450c3a5e5a41632e9056afc8ca72a7233677a8f584a2a8899246464bf4c12ce025e96ad5)
(br 145
(k 7 15 0x1832a6a71d2cf30caf1fab32de28ac514ed114eb37ea7443adebf1514e881649a26ae568ac24e123ab791d25a9cdbd414e941a2bd467aee5b2a6bb106106f527b1118b051fb0915d4e8a8fdabb5482857af50568a56619aa6485bb45761ac7494259aec5ddbc4f57656a56a7214b116ed5176c37aa22f1)
(br 136
(k 6 13 0x10523d192d48c91928b0105d4bc745fb2462ce459b565a17f012cf1d998276aa8eafc8ecb4d14e6620bf53b54d195bf4e12aa749197eacef1)
(br 142
(k 7 17 0x10110553bd4c903d4bbf41ac26d7f335b82fea29cae29991f051eae11a2bd538b70b1348275bafc385fabd17ec917ec34b8bf4ccd1277014f632f110516cbbc38a714e5e94a29d924d96a5981e37976f117e53a76ee13a4cd3b37a5c9db3d9bb3dbc478d13a5197892d4ea4a629334ec8966c67a4a9da9c67adc5bd4c4ed2f577ed144cdfa14f71277058085fa9c5daddead5)
(k 6 16 0x4793af53251916ef1424808bb9c254d61a08c5b2b1257de3011765bdeb713545bcf1355ea74b13392c2fd202c9968fd8c9411eabb157a9ac23d677390a778b264b05))))))))
(br 141
(k 5 8 0x8f34cb52b493324598fd698b976905579055a992a7172b7)
(br 128
(k 5 9 0x23d451c253e2291a64b90fd5b88f4ba863395ea72c270c24d1)
(k 7 15 0x48c25eab1139448d2d16f2b47447ccc99a9dd23a533928969eca7554c988a722e5c223cb31d2c172c14a1a4a2eeee1bca2972d319cbb5b8e91729296e5fb4d4e5142c5d3354753b16f394bbd4688a71437497e9712e9cadd3a3244e9ea9da5c59a1c9da3ab71ea9999c3d4bf4b8ce7f478af2ce53ba4e12fd56187748ed5f9c264a5cb33d6a6fd)))))
(k 6 15 0x40480a6632f0532ef53e6460ab8296ae91d2f1335312ee82c044c602f9a1a9c5789f3b4f124c84bd69eb32e654d234672eaf905a1afc3e6867aa76a99da3d566618a74ccad4057eb71672b)))))))
(br 133
(br 141
(k 3 4 0x123246b740ce9)
(br 171
(br 165
(k 5 9 0x1830118a688a533de2609f2768772dc8b74d0d23)
(br 124
(k 5 10 0xcd15a5cc2d4ef232b533928669c30d4ce564952b80b2c4395ed1)
(br 145
(k 7 12 0x2a6a309f7e946ad8a17698f250afa28ad8e9a266c345867220c9d434d531cc9b2dfa70850ceed1272e9435e22e4cb435db1309f25d963985793531d730d7889f3f47948461a5d092ddd232c9f769a32b)
(k 7 17 0x8ebc49cbf509515013b410ebbab6a543474b3c4b5e3151e2296264291681a12b712982b0506638fd43513226c51968990190a0684ba52e76d0c6f286ada9a769a21ed5b3a474a959350cb1b3d150af398736199e9717713345e21435a61a516268a9a2f15a87ea2692b2cb4b15932b1e23f4a19969092a5aba4829e23a60222a6b5698a31d27130ad788c374cad2f33))))
(br 91
(k 6 11 0x94bc474bb480be478a527ca4abf0f14b96a68a4a26c40537535fccc74c8ca2a824e5faa1a1276a0225e6682c4c3f57e61e4648e26466672b)
(br 179
(k 6 10 0xf114b78c74439fb2910e52d057eaa72523a10d362328726d7e4345fc6447a550110574b2c9f4bccc495fa33e671330e4b98725dfa608bf8499e16978a5e672b)
(k 7 13 0x9cb3c8cd3474da47eca4ed145789fa2da12a1a2660cac3a62644d1965a072352cf920627305464e992898afcf9908f11d3213e52e3c446602bf2027499623a798c8f190a5e6623ae90fd40ccbaaafe78a1cbb91891a43352333920a5fcce2777)))))
(br 141
(br 91
(k 6 13 0x15f2d47890d21af59187cbd455c04c55ede6959daa720a414f12b61a2e49294f054ed09464c3335ea62acc8e89186a6292a32568c380a5653a66bf19e3b423acccf304f3af97f13)
(br 99
(k 6 13 0x435193b452d4f051197a8819ac298ae931ea7f65aac3e51d1f30149898be456cee063d666bf1d2828ad7cc8d2b10547b0c3d4f94ad4e91bcc798f33d4b65fc4c334ad2fe02c9)
(br 83
(br 187
(k 6 13 0x3d4f320a86a024994d7a9014c5f23e6664158a5b1f2788f150429ccd09468f332cfe1eb058caac1fe1a286ed849257ca224f51a549ea425052f4c98c905629e6344628f58ccc60723)
(k 7 17 0x2df43256404ed4993159d7c8ea865464a5498a7a9638cabe1eb0d5d8f53e55a64c8c2ad676b10552c4ca588c9ea9110c55ab4f932647032e280a961ad8a95a26f30b5314bd828f58c90164913789e616c89acd4d58c95bcc89a4ebe6155f50e96276f527a82a42a2a1b1957c9dd0e4648c8190380a5686d0d5640d7f87))
(k 5 9 0x3d493314c31567aa321fd3382a222e29f324ad91b2c61c4cf3))))
(br 129
(br 145
(k 7 17 0x98d8c989963d6de4d7068aa72679255389aa1c7aa627eafe1b734ec15697212877a8773f64a3d4fd8ca7a3f4385621ad723e96a4850962952205a27ebd455b1c106c5345721199655883638c77ec642e43cb14d13f5ea2f5db0d1965c863b2d3e3d55ae9538bbaaef53e4fd18a233554f53357dea435fa7ca44aa8a758c9d7aab45d5577aa127c9fa4658f1d30c86b257f4f)
(br 157
(k 7 13 0x1011f2485d22fdea6492e80d0c29d2e25c6324d7e809931333c20a90a3264aad4e5447aa9d2e3a5194d867a5ca726c8b899191557aa26c7087aaa2757233672aea75f96744c7ab1ebf4f06793ea70c7749da9ba796f4b)
(k 7 19 0x3b48e9dabf11594c14c912167ad2324c13a64a4d51d9cd3c3d4aaa9a546d260afc5569ec90a7d44bf7a9a260a1b058e8c121acb50ce99485ad3d054a62232c6497f4f17f7ac16423b4bb98e649e72159c92c44b72b329af8a1d55058a8a8bb44e5294babf053259b8990159d29414c3545213a5113047a8fd8ea7274a0264c4e8212e7ec74f3304e920ab49e75f1d3358c8cf33)))
(br 145
(br 124
(k 4 7 0x166d14ad1110653a0a88d5c95ab4c7)
(br 137
(br 175
(k 6 16 0x286bf853d152d5453b5d8a74ee5614efd64845a9de63cf27871761dcb8890aeede0fd0e5a3264a096ca57664a13435e6a660ee6556a2bd87ed14f39885da9e7695d5d8b)
(br 171
(br 189
(k 6 14 0x514988e9346de275523e9aafd2aa38458517875546a96e8eabe723c862b5682f52aaa0c243a457bd67268c142cefe3f47ad54e94c525538e963cec2e34127441c25ea82a2264a625449d7eafd0d)
(br 149
(k 5 15 0x32c1fb452ba9f26a98dead8d6bf9866ad5e53d7e431452fcb8cb4af7ea527aa76bb)
(br 134
(k 5 14 0xfd324a18a1dc5766a9d25deaa3c5932d3b4910ae6a8d3294747ecc5ab)
(br 169
(k 6 13 0x2728b129418a19ddfa3d5da282fd5f92d59a62bb096aedea6392d9892f6f4449ca9c7a8bbaeca725e863a4f5a2c1509)
(k 7 15 0xacced113a43cdea3d5718a9615c5e2749158ea234118aa088ba19c3291eb2516f514d57e972b2a5278cc42df2d4a5ea8a85bebaf5829654556f31cc3d75fa162bb4c5e250dd23cd83390b8bd5161fb71419051162ba9c53a5c62b1c5cabcb3799d264c24828a1d553b7e905689e2415d25e673512aa31445878aee5a60f0f431715694379a3b3b28696aab452873905745abdea638f34b4ed3261321)))))
(br 183
(k 6 14 0x8b3244f50e26b517e85dcd49ab2f4509d55848f54f642426764259ea7176c9e9c2b23a4385dbf5219a890bd4556a2fd9e9e77710d1d3351773b09ccf7ea5221b2d7888379a42c7)
(br 207
(k 5 11 0xf52db067ea86789161e68b54ccf2869daed6f871e620cf3116e932f0e90b1d5b)
(k 7 16 0x242b7574709da789d279ddc28b2b2575d7e9e69494578935bba42c70ec4f5e29a87d86ac2a193d16e5c67afd1fae950c4bbb49ebd4aebcd052cb35a2971948acbd4b2c74f3097b29da7acacc99687ea56949297a9d20aebb79a9d2d0f33d576b71e6c74142525b2b96e971fac98492d1658ebd42dcad110b376c24c73264387)))))
(k 7 18 0x5993b45656b9a865aa3af5444874141351f54f092be3270aae76841a769486899ea79aa87092d51d7aa5a5c66678a7a2125c5ea78a9e0a14f198882e52933c7f849197eadc1e5193861234622a71fac73c6574f)))
(br 137
(br 171
(br 185
(k 4 9 0x5dddc96a5d452232b1bd5f4557b)
(br 149
(k 5 13 0x16b0ff3b54c833793b2bb1e12ef1538d5cf57e43153418fd5faec789554a52f332675f)
(br 153
(k 7 14 0x1fb1d4a53b414f5202578af90a1b152024b5fa574a192db8c7511788ad768e99492d2ef1d4e5ea4142f0d63196e57cec31dea4794e416fe7ee0ece4b555908275e31d2a329454af86a5c2eee982b04989158297188a52555eaa8a424161a405835f)
(br 167
(k 6 12 0x484bbae2a50aeb359c96b045aca0ddd5b2dd3b59a028299660afc80971486b6435410f596ae33bb4886ce445c86ee97)
(k 7 15 0x8357cc5c1463c7479a5276879cb420e5b392244bc749cc960a474f3649150fef55fa2c4b60a1e3293f48b304c94049ca5b054187ac5494acc89414c15f9e6bb05dd9c63a3cb38a8bf85e6b0fd359e6c71a2af15c9308ecb1e2c9acc22cde8f29d2e23c6f2ec472dc7ea0aa7af97b14e4b853ad966a9bd57f3b)))))
(br 153
(k 6 12 0x2cacf4ad0120a23d9f771dac156d972dc4053b4aece638c7c1b3620b513248ebc467a749a8cf4663a76cb6ee2d26b5b91d404ed60a5c6388eddd2e5b982bf)
(br 183
(k 7 19 0x55463cb505176bdab621eef9b0ae8b276415198e8f3948a996c16d0e9dd9cf30cc21c3d542cf2db0a60992c79692d908a120cc922479c6521459e3870bba3af52f4ed444a9c0467b2eaf12d82b0490a529dc24c916957bc4b631c9addd21bd8acab644bd5110d653c14c914eb4bc516970614b659dda82b4e25e76cd936cf27688da456bce5abd94e12ecf8ea42addcc2a72d2ef5b4b9762aa5759982bf)
(br 189
(k 6 14 0x15eb356c9a9199dbf4c111d67a3215ef53a4fd46579b49870f141d443d6a297bb8c7ad84720af3354e13258280ce4ad93d929da3d4c794c247a88cbd4f1326ef21)
(br 21
(k 0 0 0x0)
(br 173
(k 3 3 0x1a72ec5f92ec7)
(br 187
(k 7 20 0x2232d464047a5dfa6ae0ce93b4bb96a4a0b72d84b364b6e6a9cd5712e692a3acd9e75d11d78afab092d1e31d4667a1532dcb4bb80ce425b61475257a9e2609d29c9172111da1925151478b3868e95c9da6acb66a25b35ae8f131e4393)
(br 69
(k 4 7 0xa896796a53872a69720a80b0521)
(br 93
(k 6 14 0x4a496ad4f10c75695e948c390963a424ed6ef516eed26b0d509395a992cf0fdaf88ce1d4eb32fc8096ec1)
(k 7 16 0xfd284b596a0a5fa43534653b28a84812701a9a76d3a5e5a276979c894a1a82b4e47a5d8f20aa75989cc15016084052e4b5698296a909935325263ced9e5b0f52d9da3d6424061258abf8318367bcc2cea690b06f119e4d5094ee4a2a335504d5283452de5619f458e955948a2cacb3ca53b7898310c0eebab75ac2cc20d2ecfb5a86b4abe25f07679685bbd4c73249ac045bbc64393))))))))))
(k 6 13 0xcf25a2d86b8cab66785623283a596ab709f1fb4b8c99278956c728a1fa84c64c92d4f1263012225f2be96a71018c98f3322231c4554ec92e459972f128602475eb57))))))))))))

end OMA.W315FirstRed

open OMA.W315FirstRed in
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R2.H4 := by
  intro r h108 h109 b131 b119 b125 nr nb _ b155 pair2 pair3 _
  obtain ⟨b147, b135⟩ := pair2
  obtain ⟨b123, b139⟩ := pair3
  exact closed_to 109 (by decide) [] [131, 119, 125, 155, 147, 135, 123, 139] (by decide)
      (r_init := 0x2000000000000000000000000003000000000000000000000000000) (b_init := 0x808088828800000000000000000000000000000)
      (by dsimp only [Bit]; decide +kernel) (by dsimp only [Bit]; decide +kernel) cert5
      r h108 h109 (by intro j lo hi; omega) (by simp) (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) nr nb

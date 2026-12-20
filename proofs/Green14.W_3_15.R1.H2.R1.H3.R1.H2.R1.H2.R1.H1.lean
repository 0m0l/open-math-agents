import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-!
Certify the Green W(3,15) four-red branch by splitting on colors. Each leaf forces a color
conflict by propagation of the arithmetic-progression constraints. The 512-bit lane encoding,
the sound propagation steps and the tree collector follow Michael Siebert (@xor2k, upstream
PR #61848) and @minimumnz (upstream PR #156422). The blue-endpoint argument follows
the merged sibling Green14.W_3_15.R1.H2.R1.H2.R2.H3 by @xor2k (upstream PR #57885).
This file uses a new tree and tests its leaves directly.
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
def reject (N g rounds height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (height + 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 rounds (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land s0.1 s0.2) M0
    let active0 := Nat.land (tiles g 1) (low (512 * z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active0) active0

lemma reject_sound {N : Nat} (hN : N ≤ 218) {g rounds height code : Nat}
    {s : Nat × Nat} (hchk : reject N g rounds height code s = true) : ClosedState N s := by
  intro c hn fr fb
  unfold reject at hchk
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
  let s0 := advance M0 rounds init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn rounds init0 hs0_init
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
  have hxN : x < N := bit_low.mp ((tile_bit (g) (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

lemma cert (g rounds height code : Nat) {s : Nat × Nat}
    (h : reject 218 g rounds height code s = true := by decide +kernel) :
    ClosedState 218 s := reject_sound (by decide) h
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

def rootR : Nat := 0x41802000000000000000000000000
def rootB : Nat := 0x200000000000000000000000003e000000000000000000000000000
lemma red_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 97 ∨ x.val = 107 ∨ x.val = 108 ∨ x.val = 114 := by
  dsimp only [Bit]
  decide +kernel
lemma blue_bits : ∀ x : Fin 218, Bit rootB x.val → (108 < x.val ∧ x.val < 114) ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel
lemma bridge (hclosed : ClosedState 218 (rootR, rootB)) : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro r hr108 hr114 hmid h3 h15 hr97 hr107
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      have hne217 : a + 2 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hbd' : a + 2 * d < 217 := by omega
      apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hbd'
      intro t
      have ht : t.val ≤ 2 := by omega
      have hct := hap ⟨t.val, by omega⟩ ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 14 * d < 217
      · apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 14 := by omega
        have hct := hap t ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hno
        refine ⟨⟨d, hd16⟩, hd, fun t => ?_⟩
        have ht14 : t.val < 14 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht14)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 14 * d := Nat.mul_lt_mul_of_pos_right ht14 hd
          omega
        have hsub : 217 - (14 - t.val) * d = a + t.val * d := by
          have hmul : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul 14 t.val d
          have htle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases red_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h
    all_goals dsimp only at h; subst x
    · exact hr97
    · exact hr107
    · exact hr108
    · exact hr114
  · intro x hx hbx
    rcases blue_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hl,hu⟩ | h
    · dsimp only at hl hu
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hl hu
    · dsimp only at h; subst x; simp [c]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem closed : ClosedState 218 (rootR, rootB) :=
(br 91
(br 124
(cert 9 7 18 0x45a2a26646a6a86f51179e93b011318e84753a7d23d0e52963031324853a4f95208711ea0c84a632a74fa0fa90a76021014a51e9d7ac2c2524c9366d0b181a74c1206518519ad324e9f64a266991218fa74a92664da960201e656bb7fc750140c80a069d62b9c4ae064d859a2d2b4744588ea2e06f539d5240415f8eca4ca2531d1265b26cf207f38a831f08707f58a631f32881a0c95ea2048e840d8541929fb1f3e824f25a09347980c0c11d9cca5ea80bfc13e27c942529294541ada2e06a1a4695c5d3a1251967e931029b22e8b1464da072350c1c5fe4c6068bcad8abf242141485973d534fd3c84ac8ba09027903ccacfe45c863e0a79e8a6afd61a5da43c90229b275fa974129b210e28e83f9e4bfa19fb1f4e84b5330b0da42d34d3085a1562279235fd0c4de42cb7a81368f609973d4849681e5374332e7aa50fac52fc8ba4209b3cc86869d80820d1ea511d42aa49d2220f34d4ead665c04808e226c21e964f4acf2c598c3c2428b69a461bc9a87d1bce60fb4f69891ce4ca4d89993a74c1859cf05)
(br 133
(br 138
(cert 8 6 15 0x12b2e45cc34f5105749fe1d283869b41eb1741a34232c54697211ac11033e98319829a69f11e25e82a3da622c7934d72047b466ed3172478576529f4ac23da3032ee6ea1c15d212907f40ba5a2a0b4c1d2813ea35ea13b97a42ed3a4524fa3b57211634d5da09f51f053d42067daea5b298ca941ce1e7a962748ff1feb91fe5ca2c9f2943b56274a0c27ce9529f5a63a42c5ea74a0c14ae940922889f51aa910da596274881a3ce953d218c818325a59e4b111eed11a58bd4ff8789ba3c8dd3c3cc3e0a9b)
(br 98
(cert 5 6 10 0x2d6429390f1ea87d2c84c9c5f4c85aa7d272570f4e9cc485fe25e4d93d2b4caec8793703)
(br 145
(cert 9 7 15 0x21a8d3d50f1730308d41972ff21e3fc4bcbeb9698ff34d2225e7fb441a30d439f47fa0c23e97902f50e941bfcee5146aa4b5095902b53f88d9fc202ff698f2d13b83f9ac1dcff1f52c47d2d36b4c8d9fe40480c3d82793e91b2530f47c5f5982a4734a61e8facc214ff17e36939dd06990ce0997f8ae429f4b93f843e365cc04ff3d41bcff1fef5466365d9dd06a52327f82530d3ea34264fad310d80c9dd22d44cb4e5e09980ad4d14664212fa7c6c4de6a9c9a727077436fe4dd295450114b869dc26ac19bb44e621a7d69ba42af1f8cc0e0a9f1017f8e90264c138ba4b146bfd0528f1f8180da6faba571f0752352b33906ff5d84452594c0cb346e1e9b1354160234d03195194041fd628086b2453f055c9ea232879e5013d56634c3cc74a54a40a46d9492152ad448849ce29c944a52660295c14fa16642a369ca4e67086ac5fe8fc0d369d)
(br 89
(cert 8 8 12 0x42a7c1b51642962a50328e28b76823f4938c0e1a40e324bd27506029d12268a029b89493e7f09fa591b5366e95c7e062452b40c27ce64de56d104fa466ee909d9b933019394d4751111d1ce525c93b2524b190a55c8609a29992bf439972243052651926d3b01879e427d393f89cc06861fb1b1013a53e7314a3799e4e294650d14c83aaa5db2509b9cd3252c0426562f58785c9531b43c3b642122ed82876a2d7294a963283)
(cert 9 8 17 0x11f3757414d2c5d240ca6069692d8dbd5213b409db9ab68b3e91e1fe8d74a430111e204132ff689fa769f425b2140cfd45ae63e3a4091a4a3cb974bf497bb6562832d12d4e6528f23a47c9f09b9fe728f40e52e97ab4c085459de8222ed31a68f22e569094122cd3127a0c0c8d24e81cada2116b934424e91345a61a3039ba3dd22344b66e45c4dcde724e64f1b2ee03051054588b5a51e0da6b097bf5a68f20a8b5c93640c95882d3d1641ae63e49ca940e021a68f0838b88323e5ab17ac3c80a42768276422e65eed3d5039d89cbb48d9d2d340e0a40ce907d81d752d94903094a6b1f8da73053d44687f2351e8eba423705479724160274cbed3191038683c87c8b08d80a1a992c4a59b8235019391681a7cde047c754a969d4855c822e02d10bb345d222f272ee02a524eb110110a3a4e727688a69f4184de371f041a34ca47ba44b63ea7c340838da3517014d852bd43294a4f83999436a949f0fcdc416027a9013d54a589bc01cd3f2782d3e022c5ea8320246c8f7a9f41f48723c295d24360a43a2e0633a6d6a3d43c84acf25a85ccacf5bba2cfa1eb1741841bd4b912d82a4e81c051ea503fa35a25a86d7a88b418671fc80a34833ea644c9255aaca253652d50e829030b581c95013d5161fb25414f595a6e1e081c6c815a9f43d6ee831028d24445dea828e981a3c829ea094dce969ba3e0699897a0b1b0e94151f03b4a7c9481e65a948b481c154a43847652439d282c0d0146a6e32c1)))))
(br 135
(br 118
(cert 7 8 14 0x9d22c4a5054e9632b2362d5059589d564b19dc35250d1b288313a8fcee96308085869b52647922b101e6ba71494b927a74f73f2a405ba5c14875c80ca8586ac526459a24d8a484f38962b912223e97c341cd732b82a12e7097c366e38a4abf4e82e5167d2151b27552b3053cad7229b337fc541fcb3a796a0a794a6e5723c2769eb94f4b5959212343cae54d7f9fa1e4a72e632a5)
(br 84
(cert 7 6 11 0x235eab14a4e710a25ea6cce96ff4446585fa5f0d7fa4a12d4191b3fe62b17aa23233f41d52f2fe3a88873045cce2291afc6f81911808d124cb1274997aacc338fe404205ea80d347fbf5164e823f1b205ea835883d48d2d4fa5c9ae5ea5)
(br 82
(cert 8 8 15 0x3dcac7f03dcad0aff40cfd2564184adfb2f484484d705698d381a3c9582571769cf411d60904d6419e5057ea068b11f8d97211758a5ec796c26d63374842c49bc151a90cadfe4dc95a6f114f45d81a32d105cb467a242b98f852e36791299ea5e2eac2a7097c763295ae5057e817572fd32d1181882a34a08f245ae4b57f9f441a5e3a85bd3da0886639b9320ff4340d1e16a991d53a08d538a5ad6425d0419fede53ac636287370a7a6a34b503acfd6221642837f896c6cff2466b2c4358fe2c26b3e906b51372748f35842b4441965628d8bbd413b9ec6e0aaca5e26c7f05c9acfe4dced33bb96611b8b9ff3d4866208bb057288cec8f0798b9ce2e48f97ccc8b973238a9311054e9733b09d8b91123e5f3309ba9c8e4e091a6d3a5cb9e0701)
(br 76
(cert 8 7 17 0x3d4d63e936d10478ee562663cd94b54d997031844d90f4b0a7475064152d2140ff8191d363591e429e47507f47a34214fe45a0da24048f21c92936419ea21a47c0d2520ed28b03cc05253d5362048b4199cca21c21e063fd0d3d50a670ff429fcfac10939acfe196711a67d4090620da20d67f24c0f2d133a6c40a0d821ea7f0819c41e6072533a6c6984db44f53889b3d64a659f4db230d625671458a7434fd1367ea5f253285399c3f64a53b441f6364ec043452718268bf50992873276024f3c8d14341d5a30121af5099c6c8d99d0a608fd06b3)
(br 78
(cert 9 8 16 0x1053e93c5332c6b20640d4b4bd1a1c4b958848a5f0d4060a19692ca50293069c14b635a1c26e1a3d50d1750e474b920b615c45864b8d092a6d6248d24164713f51aaa91f8287ec34f5b2d44cb8188704a57e8d7f91b8e9623f43894d22d1e4a58a53bfe967303cca5fa8b8536967109b92ac63b0398a4e029aff389ad267326d050e2628aaa6d2b9287f65c0c4c60727919b440d36105406769593c24b4346e7a0f2ff3f6568f29d724140f2b97fa0692cad0126ce21a6850513e93625f3b4ac7ae0ebaa593c6d0b192996232659fee614e7fca4b107f27c16568fc0e7e0b146bd5010f20f24d9c4b91035c9b485588458d671404a746bfc09ef540ce25c84dbd4b917281a4a6d58c766225f0d20627a6c428871ce3e499f40ff2581ae6467b03cd2e4a8196216294b9cfd07373a071f090ae52b0a4d85219dcbd037397f0d097c6d233992393c060a4841c61a1295f9c606849fa7a9d42fc9b929257aa1282ac63ab3)
(cert 8 8 16 0x59cac8197238895bfe5f0d1664351195c940818ec947142bd420e1a4088a9f408bd35fa6b95a361e4f6815c8415ce4f2056220505095b050a035c64f269a1502b93148681c5a63ccac1671d5c87fcc61a65429eab1498d3059ae44f69b0d4dc59c060a4a6221bc81c347fa061066586ac6965b10258a0a1fe8560842a5f0559c6ccb48840c9f4b0ff979223fa066d2563fd038690d21b034266229b0d3d45b2628194d869ea7f3d895bd62ab146a9cb5102495625f91e16ab114e8d8e88d07b948c6717f90d8281b57e5352558a440f3035890a127054ccb146b048887aa026baea4e2033349d8236ad4ce03a9b57e9e94d495629116224311474b13ca0a11533bfc4090e58c0c8693d1ac12d88d444314f2b511a3ca027ac5490880ccd2188a3a4360ac12cd169b))))))
(br 127
(br 138
(cert 9 8 15 0x45c9bca44ce532f1ce45ca722e8511742c35263a936d11365fbd448a0226701345ce20a9b1f44dc353146b0486886a2c4357e9113928982808c1489f40eeb14c63a3ea1a8551811683289f48690d48835244da2ae51c7cfabf4f9392154eb91494cd16149288fe8b69820e931b40c8b8a0d2c688fe7d45906d35c8a09d44291ed32c29c90ab9236624bcb112f57e82909024846b4792141b4dea14f41cb5394bc1f451a9290c7d3545ccd43136419761ddce2364dc151b2380a9427d0a1314049a86a8d72468a52c4ed2350627ca30f59691aa53e899a028b2c4235768da9c519f468a0dce0ea5c9ea1dc1dcb93a89e80ccc86032a14cf33bda2c11da0a627545922116d340c8691b319493173d2c809ea1413aa2c831f491689317384091b4b4b53194c6d7e28c698b91175ca8e966b0ec4690649aec3453e46a031b91aa41018d936bf40826e668fc6c3d8f2a31374365228b9c1ee9a1fca305151c5c7b0fc9b4a6832346972c5)
(br 145
(br 84
(cert 7 6 13 0x1f4e72d48307a91a5fa8e963f9ac3b0b52fd472b0a5a1a834c926bb0bf344ea1f4bf09958a0dea266031b27a06b5fa3435a7652252b1968832fc5197e4c6661ad325dd34a6cbe1a5112b344ea9e8fa4c9d21a27d1315da0dea0e941aec51c6e02a5)
(cert 9 8 20 0x1769584d51b315aa963ca8c2d576518f32107f4c83d8a2a5a8d1a6b07b18aa59ad464fafc1a66bad85fa8e5616ac5294f67708599a9609986c145a8f33347c930cebf81838a8c80a946d14ae7036a35a280c14b55da6c13352c5f68a644fcda9b5da0c12b4ea4d46045e7b4b2fcd62fe56a312b1c5469d42ae4524306924da34b52fcb9a58529f4b92d449cac24c7d4696a7b13f46884860d261abfa345a9834d38a6e0609b68a642667e830419b536b55dba469905098a14d6a3274f61ea85105adc0d36213414a52d0bfad9461dcd64d89f31a584cb1480a6c243014cb444dbd57629e8f9ac19cdb031fc4194a58841a6d6abb748989d223e9b4c56a73c7474c043a496c05362027b5cc1583570829ec7a8f59fd2c7349a3e47eae4d822f1f3d696ada7e7b69d0c3f8a1a7ab1344132b52fe7b21ad83ea64a303ba5b2958a345893abfa481f4834c94a106994daee0223a9ea14830bf8ea42274e62fc58a347f14db3c76062ef5950e975b4cc163354d946bb98c6c2945a84dad67a995963a16b211364eafe36294bf09ec1536b507fa1a6e8d748bf4f42fe060e2a32c5331d45e3e1d29f04e9ec996993613d77054cc9ec5c0ada968705506eea6a2f1b808969825cc15219590146d175c45ac845cac4acc7663392961ed7e3c89d39d338d97627c28d630d0e252bd5a64056a42477294b910a17eb9a5a663d50d2e5a614af51cd4b4ce362357675a689347c2aa9ecfd732b14b4855b86b4c9cc6c2354abb8284054614a8dbd5a607ab4cda60c75012972a48501234d3829f405fa5a8d1a73b15332f))
(br 152
(cert 9 8 17 0x16262aec1d5298e85669b1d446564366f0350c8e848a9ce65367206d769fa910b1294fe8f5c83ca349b2458b1b1215287558952236a30eb035c9218088d62ccc949214741e48d0714693cd72ba591d0215723b51cae06505112c4832363617239a742e6521c4b92c63a8485ca2d578f89b7391f21aadca4b19b929aac0c9484fc0cf2328a69cc8b4681c53b292c6aa1d5cf1b3681fac54891aa32c4f6bf27e504a32e4b107720d528d17247a763620c2b011f0d94a349e6ba58a95d81230d2c8ee51ac42167a27b2922d1e9d3d92945c71038a351e4751f4851b3997208b5fa34b181a742fce29f368d1484792c497a428f23a2971d299a290ae54ad3038a74da0f534a9471202794d84f9b47b4cc5191f4fb1427d7e772ec608269826703c9b66e608b6523d83dc0cbb3aa6d1a274fe444d30f28b03ac750d818c58d8d340d2f17d6c46da69b881ba501529fc4d91609f3c94a8b34eae40e7f330eabb4794b2a4a504fafda61769b6288d80c6c18b1b4f84fc7cbb369010cd4b52ccd06b50bf4842fe3b6b9994150e3618262c750d2c2152b15f96b1b3a852e8622cc53a66669c750daf8bf05ccccf2234796095238c7462838a34a98e8b9529db1b04dba4bf9989b2fe3695c469a0c3afe56698c55dccc58a9e95c6e2f2d)
(cert 9 8 17 0x81cdc0b6a726c711e6068dac4589229d09d2b69cac4fd948274967f1a2435115891d444f3034cc4458abb95b9c86a66a182ed366152e5620dea48481c35433d51b0995d8f2829632bb684d886a6e66bb0bb8ba229ac0e6eb509da59764f816b1b908d6992363ea75ead3047cb63ca15724680e69121636bf6283ccac1ce858dae5034b54e10d48a8d0320651ad536404b91032089c94446b1462c0e564db9c242c526ce2b510122d72d34e858d84d11464ec5c2beb18284e946e72d4d31a6ada22b194c0c26eb6129388fa9d69a8296bd4234b594ba4214a73f815d3a7f13e065dcae7e7b11613d948a6cf63b4b46d2113d4d503a0a4305209ce09cb9c834293f1b40cee47482835c16c210a90c14ba7d0fe222829353745b9c293058da06415a68d6891f06b39c7b4e9167904dcfb05485162991d0a5d363629a5d81c151ad12d65627a4fc7c4de07112449ca7e0914fa6b1f44606a1a34831622c52b8b823e6e6d0413e9075d8885da0d2b90ad5d25348e91b4797d2d11d40cfa47cdc4a562831029083d93c8b133433e91e15b3ec84a320e3681b4dea0fb05082a6ca996a728302667b1b4bce91d29ec5e828883ba2d1128d2173cce02a511d3692242881a56a5215724b45060696c7d1d74a0214b371119ba6c7110326eb69bc7c4753647ba40d14dcdd761c54604e63a7149cfc5dcdd1f81c35014686b1fc498fe7d07f474daa707d90a3a82a949c94ab92c4909325249912139a56a78d8915cc7c07745c7e5e90c05ce2068b03fa95ea86a023339c23f054686d265ea235d228d1b80a6c202751787613786cad1a1039b91ef54054a24274a94519d3294d9f56ac1))))
(br 115
(br 145
(cert 6 8 10 0xa32ec959767719d330f7250f6256bb3b8467f0d19ea325f0a324c760ea4324d36bf038a748d9a81ed3a86a344d972a5a682e66abf47e764bd1f23e9e8cabb26d3301)
(br 141
(cert 8 8 14 0x4fd3a58c341b5224eae426258b44771325aa1b3dad860c752922ab10b5ad937314351e1193b8bbadb16a329c1f5321c4b908d2da9d620713da6a52adb5b519fc4acf613a999e97e7e1cc2c47508d5a96238cc5366d11a588434ca3e9fd521419b99547155fc0c538529ee7e4d91e5f8529fc18c7b9fa9d72454b4ab629c99c8974a4932539cc25ac14893ab92d63e14948ac54b26c274915c96a24417cfa9d234a726cd12d67e7b868a3146c126ca18fa9d055572ed4f672a58cc1422291958774ad729ea1a10d2fd22a305f3e94e32a748d26c889b67e293652e54a2932f2e45292b4bd0548a9c525253e972a313d51a6582036afca762972912341957ea929662fd)
(cert 9 8 16 0x5cccc23b275f8bb4f5274be760bf48ca61a2fe228489fc753d2fd2f23262c450999bf43d8274f65fa58fe0f74b264ee3191607b14ed3524a3868d35c9774d129436de8b2ce762ec0854e97c7f358ee1630d5d9733f22c86890a7e9d5cab72795c1429b214bc09b90aeede8b2ce7622c689165f89d59dbc5fc9e6701010ab9256b4ce632a51374ad253ec543d962828a59b916082c36b67b2951522e776f3f9254341c633054744a44dc9394c351192ac4d104663a88ccd16a904351d3aa2d524d886ca44ee1a9b474da2fcc49282c5666529a0db255888d62d7e52234b110d1f51646aa486a8e6f155f95d3f49905dc95331d05cbf65705534629a260929316224a62a2e663650b35f82c4e29bc9c58cad150bfb48b1344714547b46ca69a5542c2b1bead21669326d2b4ed7f2917e4e9331d92829d626d2cc9b1eca388c345d80a29d3e8ecf65994e0aea3264ee07d46a9c3b976829b4430a73e8eea50535c9ecfe2e4a516138a74992f84147142a4c4352b49a7446a8c08136a74ae9b5fce428e1a4ac7b4e9324dad67e0967f1161b5153f94a14a8a9feaf5f13c5297e0b952c14f64dc9c258e65f88ca949d4596f4dcdc474bf45ccd1f03)))
(br 130
(cert 9 8 18 0x5d9732312246cd3a5ac23450a3a89ea1449a35822365c96c1f65291acd4a2768da7d514e4919fb3d4ec643463a8c85391471308f61c4474e259ca54546c29da65191d5fae434e369db29292e51146d199c89d2e4163395ca8a932ee472b093588b0a72289c54d2c53a0e958d248dae42ce537f5f94b48ca4848a9c713687f23cf6b1036ac63a2366d1ed229d04e63a7149b051b0d091d7d722829ece452d3552a4745586331717265858ae46d264cb91a1213ad309d6998291dfc23d7213a5c97e939d97665d7c529a24e846ca5831d8c84ea3c38a7c5889f5393a6f0b14c8272938eac4f626c24da6a713e1a73f53cec29d633936848d267160a34bf86865ab68f1824e9727922252b4c539bc2cce93893a5cafe572708f1c4854f93626c915889123caf91ed11f54a434b1295234e8144fb152c45149186a329d5f8306da6523c478b1294fe53ba41749152983192daaf8bb918bb60c351a0ca7f0ff3f22a8f0a7aba36b90a75c8ea4f91a49d1748d324f4b952ba42447d4f91647865a75152353d3f83ea969f1373b45d4e136a55dc64f33703aa4421c918aa467951966141459f53e1d2a71742e53e7509f28a2e8510d4da358206f869b41fc7b86a340f68d53972a3086a46465fa6d6214e3e936e913e68c6c27d1669ae54a46c475827348c8db4d291829192339a34388f227b23328e6e90718ea8a3ec353214e13fa4dae3665acd232947ea825287f22da65fae4b10911c549a6a370d4ec7c4e54a8888eb047f48d1138826cda3ecf43d8a5306328884ca4f3d4662e8f03ec8d4660932737486d0bf1ed3647ac4586961f4b128c9b3d8adc4646710e24cb061ab5)
(br 136
(cert 8 7 12 0x26c4de561d2589c4874ac4da4f3786cfc4c66e3887d2944367f3374c644fca96889f9b41f49946aa49104f9f5021ec8b47a95d229c264fe1b47f53cfc6f58b4c28e625289b294b11d286a2f371325289b58dfd1e2347d11614b2748d36e94f82661ae91194950d1da6c256e9a6a1a0f65dba5a68f04353669235d226d467d07f1c51a4cb167eb51fa46d2b4681cd1a5a9523b26e460faa913374a0228880a6e9f26d8a8d8a96207d48aa566bf)
(cert 9 9 14 0x4e51b51b1456e3e80a36771d28091f8aaba7d1823993a47aca4dcc1af8275969d97c7493aa53066647c7e829d4afd7aa8b4b2ee5214ea308152982e99ac645493227445d7c6d1faa55c852a741dc6d4b10ebb5384ecbb29877413eb4c46d1a11b4dd625d1f40fea39b894a2d1b549628d8a95b91845a342628b94ae44951bbe91a4581fcfd7aa366a9d07149ac4dabf07f4e9160da9fa9691d6c1034d94a020f6a31db14232465493acb389231b44f932c514a4cb2cee074a7d82988ccb7874a94fe9fcdc45afcbb4783d9831903da74da2674127e4660ca45ce723c8a5a2dd2a53ead423e9b4e854b452ba283b93f47d367b23f2b8684dc3636658a930422cfd6093a790873047114ea2c5e720f6a7305faa38c84cb454d2744c9c452cc495a4aa6cf408d9f97d5206d3ea053a4fd254ca1c4993204950e6536a74a55c82e6d26d2954eb1698b14c4345529591b9190d4e51b98827e37318b97c39a1a3884a632714e81e526a0a749b58acc03cc96527126d6205c96d0e091a4ce3253cac4810ca0ba717aa353a6d5f8b111e5931428d827d2fc2650e17f410f652db5020f28ba3cbf988519f4596097c4657e5194d1b4f5588bf117adc6c7529b2922e36ac66226c519f582710a33d97e1c49b23e7b23d6247c9f26c996082fd234d9c417e9d48ce275174c53d663250991ee8298b2d6b1d))))))))
(br 101
(br 118
(br 133
(cert 7 7 12 0x1129f048c65ee1c53e3a89f5588c9c5214bacc48c3aacd3a0e30549cfb4f8f75592b48c710da38a0a9f03ba553eab1374be5a8c8791c53a378928e556f74bae446cfe4648cc85114487b9fc7b90d3dcfe952ad664244750234ae429a8fafa5e8fc344669eaf8434eefb4665ef74bad48285f7b95112e12e6fb3bdd7212b4148692a5)
(cert 9 10 18 0x11928c4cd464baac4645ca5267e74e2b09569d11f5184467e7f52d354b84bd2e712ab1193ad410b1b0b58db3c2d64e51d44e214b2788c142767d4b92a8ca0a44450e23792cc88c149f91f1952898a5d4b097bec75530e25cd1c2052f27167054ebf4f90fd224506668987e8ee4d9e65a26d2744cc55682822c9240957111473a947132363257c4ec652452946626974344ee26868194774bc4d4f37aac51822eef1949e8286c157222686b3c20e4e12259a72cf17ca329458652b99991f33cab8d8b309e59b3c3f66225c5f07fa997251a3853a5cab9acfe262e467aac9323433eab1b86c6412e9cae6320b941c7d1b38847d1b4dc3452c6643054e96d282b91275ccf493826ce34b49e8719093c6cab4a82ae620e24f96d7493d0c9746e331112e5988b08188a5c40a8ce2094c66c29d28c1fd3f8ca5d7227426a818cd85310971ee33114493d4b4524ee9eca493c452b1324e09b3dd367624f1107f4ba6d1b4f66e09ba6cc5515869649e3224e9d2354b99c356af709186813f5f38cc4978c905123194484a8892fa1b3f1129f5584324ef7236731197ea5c4651e289022631544a961fd2a25afd194893ea8c1155852e7d1b4a613598c55121318aa26329f041c648913f8cd04a206527c4d0d09f19488971d5050f64b8bbcfc864f0a26d0933f964e29d5c84acc42e662184858da0afd0953f52e7bc9c53849cbd477b91a089d1d1eab2354625c4ba046327573195287158452d2ab0c842972148d3d4a973050b09c5399f87752e4e1dd1b0d05ccfec22c82964f5f03ba8cfe7ba4e4bcfc4e94b4f33873046913579aa96a3046d467fab8f68fa1847947312942ba527713e5b195a9f2fb))
(br 132
(cert 8 8 14 0x617ebe487c4486a651d08536a3a8927a8884ddf28ec3c90bed3248a9c1fb1740a0a2071d12a4cc152e465f61faf522433c9785a6412a75878977aa267dca44ac151d558f500e2474bc050385a6407981c64e290c1481c75669d1f68e84e974065279fca224e5149a6b411194e91321828971d413c973293e8c9473509755a0651c7502b9038c8d3a22e9d23c9724b0b8184ec9df6504f540422602819ea1eb41484a8a426d2769b0b091b153a1d30b49e9a4f448d3b019ac5d320e2810b91c53121638a053a86c0c43d2efb9487d9dc749b43883f8f689465f69d1d33d82849d253b892c9d3526cdb0388886a3227ab9a0a0492c463ab5)
(br 124
(cert 9 8 14 0x102959ba52205370f540a6cfd3cc3ca293280c1444c9ba530f3fbec3f43ea5b253d4ca23e80c14e6b312a2543892a81c8d2d4b83d52a0fb613fd0df6a3129af8908fa5d3c8408f27d4c52a03cc85ea32cf420440c85259e9f4aca55f62043f502f71cc2630f3dd137ea7a9728c446fa1d4973dcda8922208189d0d172223dbead29955b143f43f4de8b28d2a7a831cf4f73d49ea022273d405ee33912910406230f07996c2d362391343d0b7ea5c7ea8d5624282a149113787a2d3320244cfd51aac858a34153697050dea85c3cc67ea0d1e12187a0207b91d2e7d858f47921efd40a942c2817a88b4c5ee1d4429bd2a48cc509ebf52b3194837a447a9c561099444fa4aa3a13285d45119684fe271f42e473707d62a568ea521fc555254f67f1342d0f91a0442dee4c50b05da699e0d2fd948e29587946734b81ac9542c3c49626f70f78589709795a269587bf412e37a561e13380c3d0b7bcb44ecf787a5a95a4651a2e216271d5580ca95a0cdc5058a810654aa4a24b372ad0a4d020a5e265189ba8c1618bcfd4625e272524a9eca4ca1cc527d0ab43c6f52d2a24b1751cb5f6a9)
(br 138
(cert 8 7 16 0x449365291a08db0cde4e2969708f28e3a8d49e26c10de3392e6282265e5d235520ff052a57214b0514a4697255c5c11b4d8bccd1e0939f57246927087a5e8b25d7225d565b2cd4b0589c050d0479531752897cdd218e855823d4b4197c3d1b85a52f50b9528a588830616a54f4b90a5a0c6429e7a8e895047cf5d2c126f11529be0a29c23b0b1fe0ab90ea14a5d1f46d82847d350588cdc2569bc2cfb294352e4650547426d0a3394626d1945860c151313782a8c20b0b878be9747a94256fa8e91916d9bccd1d3284ba54a33993186aa44451787b151b0308354a6a6086b244a32a40c68590a0c5b156795298a10f538e74b21c989222029f62982a346894a26a92949f48411e8bc84975291b0f8588ca148d2549a8fa0fe75216939f53eb92ac818469830314946a8c97478c12dea325d274fa960afb)
(br 136
(br 130
(cert 7 7 13 0x2548d12a1368d5194ef714e4c88da251b014649c88fa5c7f93946059c9e372d5741169b9dc3486c65ee8b84ba3d0d21a9b12f352a68bc660646cab87ad42772d9382ea244ed0f96a6c41a355614d878bd1e12f2714f9583ea254d9bc0dd240cf7156833f632a5)
(br 129
(cert 8 8 13 0x11d3144493607f9f9133125d5211e8926f334754a1ee7b25d8a8d29e998235539322e1a92886b3e3a25611f172651a67d7442e4a93a5613146a3dd34d1533ec768214592d3411b35458a2ade9fd364a7f0e90e936c969a1bc51a6e1a8f9bad407f37a5499599460ff1b0ff3f4d81476795b3c18a955a8a55485a9fc9f33c9951a04a28549fe7e9b8431fcbe654b95d10e6f03fa5dd25198a1293fa8c28e32a5314b24dcfc4da7d1b2326e9487eca48ba3e6204dcdcdb4d5764a152732c28f01b66f2b26e9a3ec96b30f)
(cert 9 8 17 0x48ce947c4b51259cbc156b0d6e5a9192374c9c29b4f4be373312f99855aa51b0a1b3ec29ac9e5a21a5991c4c294f222d674d45d4682aea2a1d851b96c3c86932106992344ca1673067c4d3262c340e27d4cca5525282659f0116f9d932e904b8b68a26d1b0d04bc351a52ca4434714dac21612ec945148b0d24e1fc74ca1319da532d53437c35d33724a584a2a3b2511b014089b0b39684acc69aa904cacefa9dc9d1d8dd056a01cd52e94490626c5ee168d98cde0de9b4bb3c0de639d9668dcbd3f054c054a0e99ba244883da64952256b7d13bb0a164d9e59e13b93a6acf9f837aa4087b0cfe770d29e9da6701048aa4c5b0c965f2d0a9a791ab0833d3252cb48d80867ccc33e373b4be6215293cb51d0cf8e87996c2e4b41558168a98ea052d1e489152690975584de7ea92d5029884ba061a96b1433c51aa2ab4481535144aae3aa525e20c8ea054a4de7e12eb529d0e1eca92949730652545314fd568d8c850d6a59a769719e0fb254c8d246aa42b285ad53b2952e4951d4647d235528109923483095465670b4cd527304c65a9b5294e3984c94b2d474091448faa596a3a8311945a35531b0576668dc651a4ccfb290a7a55199b82a51297a333753e369f88d08d26cce0cf4d9136737aa666152634fe76ab87bdc1530d9d819ef754c361698a563148f49e2604ecf2f798a5465314043a6d2a62cc5ee95d05562369495667aa4c129412ea9304ab9f94a67c4e3207d528a546aa4c10a599a63293144ee0262aac2052e2942a5561531b106ab528ab46a6c949572b98a561efd)))
(br 130
(br 77
(cert 7 7 11 0x8f43501086ad5d21d4a580a5c2ac49e02b5274cf1b0ee183199a926202a510aa367867acf372ee10145a959e23260a96731b378a506f4b8249bd4a51a2e3ef701be36955282168f47dd2a5048e366d11b36cadd3591295294e676083ea46b529c29d833538c0c47d4a246b538a422ac1b53244b067a046b047b5a9273b18253c0e1a10d6098c23d1b52a2e030f)
(br 83
(cert 7 8 11 0xca99086a5cba498de74a54511213c832946329a82e9948f3f91921a9338a140b6953c91e2328d08cc051aab11d2e8d88ec6481ba4fd2350aa513538852c650d90813e8952a3425c65ac8fa7f24e9a9c6029d)
(br 81
(cert 8 7 15 0x13d8cae445d1f4654ae911d468c64dd579c91d8d88f47d1b7e83ca94890b925cf24f52afd11fa0a1a8c9121942d9ca348c9fa2328946cd60646c45d2afd43432a342535d5ee9e97c65f646424d4a44ae50d1038fa3695119979ddeec12329a844d2e8c975722af23a887ba1a20735435233489348e3a8d2728914594a55827112325eae1174b46e3e2362e14a9ac5d1348c91cb415d4a91c6df6294526332f4d52d4ed0d0874bc7def01091ae66a24652c047d434ee4489f43632236499fc5593b350714ec65ef21)
(br 79
(cert 7 7 14 0x2766ab900fa5db0ae6028f9e49abec8d10d4a90a2553a13541c9c9dce460a46fb5cc6c4d6029b89d2aea211fc2c04899d89d2acea1f424d19a5ae50d2adf69745c8b282112792548525d8230493a5c4bc8d355c84ab04429bc22e952e5824e96c8d9123f4f22a91a8b25d4b03)
(br 85
(cert 6 10 10 0x1ef1d33c2e5f68ca94112734c90f478164cea54680e53993c2c2927752a352e05f8b9068d4ec0480825d724be1a44bdca7a1e4e92f018584b91efb13b0193823a763321)
(cert 9 9 19 0x7ec3c03293cfe4997559a09354ac26afba7a574d9084f0832e9fc8b80a5c458e28909c996024ac8c4681163989d136d9a8722e8819fe4633c4a890a559e5d22438a029ecd481c8d3a11374a33612923a51a8c91d103749d53b12b5cc3cff41043e570b4dc864ac43d1f2144c3ea3474a034b42c4792a432ed644ad5107d819cc8f067cacc280d651a12974a1b033de1619e326f2261d2892e602958b4a76322326923cb9b6849e027f9ecd442caf9fccf938b981a1f234bad40718e8d30d4296127290a027f256713f410e7f1bd8221f3d25690c347d349fa855c840d2b1cce36b44c5c821cba37ae4fe252534ace27d5a81ecba49ae48690d1194ba4c1ee33353a881c66a2710a0c65269a8f7211193a83c9c48790f2bf271ccba499fcf61d519093cf4ba7fa0c053a1fc46dd220687ae65741127968da7e9d5554f50d2922469d3a96a434d2714852a48c8792e8925485885c3eb238897918e94066ab52020973e8cb6153d2b224e29d4cacc1dd2b8588f1729708dbf5164b88b98c8d47c0dd247c3a67a7eddccf8c814f3bc6d16571374b8939b4971bc8d81a3612981cad1946e168f08fa5696c2c773c89a4292b3dc7b9dd0f498c62066725d1e05740cb64a4d2fd13516b90793f52e4586f23c6d252777487925c2065b3cbf67a95608973f44adfa11695d8d379eaaa25c8b27a8523c758c91d9cae43f5164b81f47711d2e47c2d720ea8f25c8b5de334130841bdc8b0f60ee67499194581f49e3bc2d2eb912e4e6329e88946a749389d8d863458774ba3e0207bc2c637dae411f1b25e1623e4e13d3b01089aac6642a5))))))
(br 142
(br 129
(cert 8 7 18 0x44c1cd467baa485304890855ca9492ae20ba16e968f946510ea9f9fa041f5724951914b4511f959830d1191fd0e52ae5472308fd2ed647d0d4a6bf0f13f7a98a868c59491f91a1e09754cfd238c846d4a9b2365c8b91ee732324e89c3c495471960885a5ca326ca90a948d03191395493d3041031951ce63e8d9233044a439a1d2e12ea951a064a27656b907d2653685bd6821c40ba7145936a923662a24549361374b48e3694a9662b501acfac18698a11b44d6444aa66208128cb2f5a08b5040a5ca75498a6094aa2898a9ca58dea5ab96af73f40e25f11ebe4cd292a6962677d5eeea204a9b04a9295fa1ac7319e4725c40c35459ca8c4084b99f5130549038a153b314d6a61835f94c4e321f559035a953a0ce7186a3662a8e464361e8d)
(cert 9 7 16 0x74a4660c6c4de769192392937ab8b5a6f3b48d1b12ec120498cf5335465e4fc4bad5232ac46d36a5136678a5ad67e46e462464dad6ca9990c3ca309b3eaa254a6225f2999ab28d846cc52108d37867982397aae69e8cab59b828ca740b05514c632283370459bcc44c481bd8b6cc541458a8dac9386d3416a46d25ea1277398a7b2f04c6aea7a2cc298e764c65f1b2d698a8294898cee3610ac1127319285467a92a04c197cce1e14b314946293a52d2ca30b33882894a9ea2e62a909d043e32894d48aa5988c59090f1bd02ab0994392d2959e8f854cb42054a4fd3760c65d21478ccfc20632c14c64a97055cb4b543ee62733f3a4c107743d564dd3b3144854d392893554d56949d331135af8de2733fa8a0451b06328d89821ab52e44956b274b9dc3993a49acc60a9a96852decc64e54d16a21cccee6f12e0c246d0552608970f55ad049bcb6b2232713066a063305eb3709ba368260c654acf18a4a5ea09d2a59f338c852b3c613066f4f01fd9e59d04c109bb3d366e99a3626481304ab91e4b0f85bdc7b83eae6260813d4b952d4c33e82408a560df433d522054a60a344fca94e842ae54a52cf70a8d1ce2172a343cfc5ca3d02274650a347d4d1b138c859c652b3144694a6298451cea8d83ac651b89cc55104ba76260857492f0b4668281559194941669fc66669da3e98ca41031952956b90c19293b98c6c2753b26240aac8d8cc4e1efd))
(br 139
(br 154
(cert 8 7 16 0x40428d3228d733f2a417c9354c8c2433f7d9ea297193f44f68e4e9fa908fd8dbecf551a4e24ecf24efb39880ccc4054e274a739cbc3153a2763296a03213f61eab123204a54e846666a31124793a45c3e7a14d4ca3c224e649c225327352d1f0f46c4e932870a54790244a8df64a45850252a7411f619e891ce53b010a327502274e94cc9606b508f0f53f666276430f14d809ea7e8b9404f5909d2a533833d3a8123c87a02479f699398a6c04fd0f53f54b331315a8b0c65eb2145a0c09cd1ebe62cfd463989888914e549962662d84294c19b93f94ba60644cc5246a5a72566c274c0c11e6b304895aa3291ccc13a8f399d3270ab399521ad4e47c3e0214afb3a52d43dfa4cc14b1981ba52f1744cd469d31411e731748b87a0648d47010a34e9c5ea8d)
(cert 9 7 17 0xc2b596bd4919233a66267c044bccfc79d2609463a4a728d263053309bd7e06e93168e40e4719014ec14a913277da0212a44c84acc04933d61e13f42c8cc1519014582354e54c04b5818c128c43d8a85bd4e91d3031239288d33d1e31c06829912d10f55a5a4693aa9988156b9899eb2d7e843cf219f0fb0c9c146c17da47394c6022030b9082a5568191e7dcc4fd4e454821f3381a3662146fb9cc0429cb916d0b7dc869a3a52107aa36de2a5213f6362a4fd4667ea322c405524cdfa0fafd18cf2464f59082c9012033355a6e8da9cb613a8d232fd4842d5528c8a998c05170f07a93afd8ca6285846d1954a2c9923d6a0ef013d44dc8f749471946c0e82a50752651e10d4ca9d820a939840ad4a54789ec654f730a55654e49d2e1e48c48ce2a94e462c844654abea8eaca1b4b518c58d8a509524c09f4b2ba048d51879538a08eaa3528a73dbec95a329292512567982654ad2a18252bee7b0f7e9d22a47308daa54a91a8d0b7a96f2962614b19051bf5820d6a39187eae430502a713d2463293a94f2fb062bd5199e88f42ca52c3194ead429aa54c5ea295133a51f161aed1d238ca360729))
(br 133
(br 82
(cert 8 8 15 0x2552e8f46c25a6f0979698682584e90cf40dee9d5350329053e528dbd5137b8a0bdc0b70fa486147972970ee8fa5625deb2907da052f394a91b74bf42e85c91f2d00eb2d559de6b274ba7299a360ab46ad45ca37237487789c043a48525dea25c48a0335b6891ae90357481abb3525d2926889c051211e97026d02cfa0922f71ef134e89744cf71eb2996c6426b274e4ce1730f4b91319e96c65ee1128cbdcb091f0f27df721)
(cert 9 7 16 0x9184bad5d225e5f011d2102f71eb39584e9679831903eaa6c2272b57a8957e9832d11b5ee5e16a81544c12c2fb24c40d367aa8b23868a8ba4c50972d58a7491c07f48cdab560a564a0b595b041dd23013de5a0e97ba5c96a46ab2d42ea465abee4246d2f09191c95a6887cbcf54ec9416693b08ab2d5ea8dcb44b52a48df63e9d321a0a648c81d52e9d0eafd33d520977e80e4e634935134e8da3d07ba1ecf2e5fa65089484f726a27195584b9b40e321566aa19f273de269d5a84956a24ab536d340b387a4f2f44d23808972acfb20244ad54190a7424556a288f4b9338985592f2f7a9ee2d497316432d4c92b27c9189780b1433e321eae941867c652225d0f19e99c4ce980aa44ed0215602b513680b051b3508cc0d2e7d821f6740dee9748d526084ed2b4bc340e287b14834ba756a1fa7aa74a904e906ce256fd8798a1f70d3f64e970977ac8d5616b033ec1fac54a9220e30306547cdefd3d4869ea3ba06a6bdc0ef5f7bc4d52206714b40e2f7a8c34e95aa5c21a972067b9069d2e4b53881fc437ba4ce948c7e9868209f9aaac931238692a8ca5d22b300cb254ac3dfa8cb04ea21a7ab3c81a6c950f774874bddea4acc13a632970818ee977b92aa927c748f521a7aa5d193a50209740bd646ab46816a9762bec4bc9e6084b96b6b2cc678b33e937597ba460b54ac8e070d12386ba406b55a74b51f5022d68259bd53329))
(cert 8 10 15 0x93a5967194e9e4a50fe05798a9516b3899a34ca46e7a95099916418e259a74c1091599eaa58c9271214ccb41f4f5329d3338685a994a914b3156498a3297c6c0206c26554a2e1b3b87bdc16a7d2743e956436a699296c29ea324d4432956611b1912290cb4ef131ea2d489a6a4084d662716086f5a9528d0a37ea96324648cc4c0a97edf4ca950549c499a32a78982a51a5ac352b6b10d2cd2589854a5cb32952b5f87c0c157279a8892cc46bd53f1eb0d4a61e8d88089d8c90e27b019aa4eb52322031949d6a0e329264955491952a5c4b8972750e4a95209d98a6a7123701296f50339c6570d51a360723))))))))))
(br 89
(br 122
(cert 9 8 16 0x10d16d4c4612a4c1436325a82757efd8dc750148c47cc17c8c18c899a62549a2fd2c4f95f99e0a94cc756b03032cd427731b4aa49b12f1bc998df414c4933c8ab46cd1548c24ecc72ac2ac3d9032153a7920cc4a09854afd0b163b0496867c8d3f4b5a25a8c24ccf728692aae826088da6e42998e89b7cc3c8790f549012ac835288ea94950a58e809a5d3aac52f2314b192d5d225a065969e47f63831e5a86a5d2ab118e892d58203aac61a4ea5a7309558bdc1a2a52534197a9e8b091d341769691c6d456084be9655975291069da0ad44965e1632f162f79687910d7ecb4b50b19298cba16265498274f32f27c20d3a80aa646971164941965e8b338b14b84b974a5b081a2b19299c3466a4d541928a72f041cd49392d853a09ad2ce68323a8b08096a8b979626712d91a3a9aa1e370f4c92f0d1928831fcd17e8632240e64cd43338a7418e9e58e24a51424951945254d50e4a798dc3c3ddfa0c71d528254bb2548c4a92ee9095978a192a84d5e1f1b58aac46d4a60c650b0b)
(br 124
(cert 8 8 13 0x18e95c2c27c9bd3e1695c8c0e6cf9393691b9c9512aab05499722aa8ed4a842ce732ac4ab2a4c792863a947d2f42559e8f839c9dce4fc95322fc48dee09b5ec061e67aac4061ec73dc440e74ea448184ec0d130a98f313a5aab315fa5a719290f41481aa6425ce87884cad1f829c47922285875132ab274215561d53a2bab844e6275214ab22299a1aa421e7b55a952afd0b13290a253037383f9131cce32326412e73939fae73e83faf4c71d409b91c3d8e9980842d0f968ba3f14b4ba864ccf712b85d0c7b39e8a7307ecace60e7495867a1fae792ca52ac1)
(br 129
(br 141
(cert 8 8 14 0xd193a32cf27f7713f3b23eaca328585ca2c255fa8593a9126cb152d2c4653b88a1627c7f2654b3727a1fcbd2763267c8c5384ac2e727e825617394ad6fa591991860a25232760fa9586a56899b51d938a6c9d4f42c306174b8f84aa2c9da3e1da162949d45a144a94e16d3e8fb066e6f26a27c95ba8b11c495828da49c82a82f71fe3a26282a22599d8591276785ea7dee730ec7b8533fa6e460bd8881b4fe7baf50d91a6ca97488c9c422d531104eb46831d0e30520a3aa55fabf04a96e7e2630127c2027f3793ea514588c353d749191058f8f29f93e9b20a95608c11016793f0b11343849cf29f399173714f49d9e4fc8d32b5)
(br 61
(cert 8 7 15 0x9521e255d27e9832910a04dcf6a34d4e58288c3449e329d10515b93a3329609360ca9902c29d9ccfc6f8ca1f050ba8713252a0a957e8232fd60ca50d88b9c8fa4e14a4abf42f64639ba652161af9fc586be9fbf51f5c824ec25c9c5412553a1fa9393c5b049a75facf09d7e9bdce2649517a7323a1ce80a94957eae413126e969dd64194ce3fa4ca57ea761e790b09c66a4d84c92a39c9d352e5828c8289fc254b73f7488c8b67395c4c8fe8cc341bc7f4ab3c39c3e22b5)
(br 51
(cert 8 8 15 0xc297438debd1167310e1f44d8fa694746f5f82a5375f9ce82995630d29421a9b36a1626ebd8c854cec4baf57e57c4f6bf274a41d5625c91c5ed945282946b3fced2285837c9d264b9377f82ba45fa7695a1a27ae74141a31da288ea729d5157f2b42e9e30a689730520a5e95297025caceabf93849b9d0509d3a84b5fa7b2b094c660b3b9f844cf25fc3c3452789c144da7e9ea0ae7bf8a911d3881fc75293a846602e79e90f89a744ee1e4f5ceb9abbf41361da5ce70499c52e5f9f84b8eb372c44152eb91270d87858a6ca71167302da9c93428fb0d0f32937b042f81c5269d21c7316185ca49b8784359e3b89ec950d7e9ac13d86995fa8b21a9b738548773f0b14061653c3d2e99)
(cert 9 8 19 0x829530d26d0b1cc2d61625cb539e4a4da648ea0a27e4e16a9f8581f4de654db04172868949e61f4b7384a501879e67685a0afd1ce095c64e30542dfa16a992c505026697398e931466463f47f058d4622415827e96e7616297858a71fc496729795d3c5a96227695ba539828b52568cb063a73d7c438b64b8fe57d6b3f868e9474b123e3fc1421b2374a3a92ad45290ee75c94f12b82cfca496a14a918293f8884469a5ec8c25e16f723282cfce2e909f5aa7e8289f4ba668a12a47c4663e3b4fce211f3f4a93e92d329710b1dd324650b60ad4379eebf948bf414e70719189f1593c3063e27e7e29e8fc6482bf4e93996c4349d2e69e08098532871122650e7313e7f5a837d3c1e64b1f23ea90434e3052c482a1b1f2e69e3b4bc2c2fd224282e69e5fba4fd3f9ce20236c44e72a29fa4f0516260c743a4fe4fae48293f74a8e60ca44fe0a9d2dcec10574d3cfe2e4274fe6f1cc4e932b50b54c8e6e7358962a4e94952f2b29dac24d7a2f5fa8e91139d3948c26a439c64a74ad5323f4bd0b121cd14b843c956a74a647e90b3f6b20d69b3eb047e1520de6d74a3a6088708747e16974cc94264d6a72984c9f43a52e9aaf426c43e163fa5c8b5ec442fb9e6e47410b879ce855ebf41fd0a5aba57215285a5cb522ce709b0fd7e13e73afe529a82331d3f916bf10f49c4d7a28319262a0c744ac2d0a2530f4cbf53b57))))
(br 133
(br 126
(cert 8 8 13 0x92d0c14d3e37c9c23a5db591d76876d86271f19c63a1a5c84c8eb0d3b54150ccb2f12f94a360cf27898287614b93e713042e4ded109b38982958f85caf72f09739c9d4395c1419f6148a1a898aba36cf09d6890a9f93845c04e921a65046e829aa2d3288b44346832b97aac388717698210a4e956ed23a10e839aa65a22537d11b50e83695dc949415e88da6529ac9e69e1c4d1126993b4bd2ad3621c07d889e4834cb449524e92aca063a64f247a5a6e024a54329ea1899688a1cb52b058f8928ab344b982d0c576922ac7308b68a4ac726ab94a6d22e529a6cbe570f)
(br 118
(cert 6 8 10 0x1a273434ac98e8697a970abc661e4faac5292a3686d45892c644fc35561a255c944e60a9195268c34414f7a788f94a8293c5d29ef7a5c65071b)
(br 128
(cert 8 7 14 0x237051cc1053a9de5e87a2c95224398734593a4a8446362b93a672127344ad42ae1e9aa3e09d87b464a1053bc7d0927cd18da0c2e9a2097c165ac7063c3e23273691b21e49d5d918e6c73e8829c53a7913a3e8b50f27d2acc73b82ea7421ce6bd44a5c17ab59785865f0503fa7d2f5a906bd8d81124d9fe36bd434489451655d3f825f233ba7c9539c164e24692cbc20b0d97c9d574bba428b1b938e65a896a4e639d52e1e53622c6f25c754a81f53641c6d7a43c43d2f2f18f1312e958882465a6d1742558f0f1f421e6744ad48fa1e8307344a5d32c1)
(cert 9 9 17 0x4649ba1a2e473a1d3c8c86d8a8e29c85eae5272f2821828b50e7294a468c8529fd2308b52932d1182688953789f91c34214b08927f4ed3e4caf66e2f5154e412a6f86dbe5f1b0ac8e69da7c990e6bd8d8949fcce19d2e2f62609c946363382b499fc20c6f4f92a7312a1d867a8894cbcea9786867cde5727079a784465b6153d2e4d81e4862bc452146c9d5a853d3a7925cfa1a49b1f5214a911688448ee4f89f53e52ab0891942c4ca48a23299793e970714bc9625e654dc9b88ad61a494ab8985ca7c5ea6e5ccbc2834f92844a5c9f5e8505528b27e3a33c9f86aac5c94b92a1a1d4564a943921445134f1f846d0e9b25d3e2bb290975e99452ae488c34feb525226e55a94678e2895e845a9419d4a398ca5ed063b197489b044af53f1944ce9092a1c184d27f26536414994a88d8f23fa6d3eb513e82a1e2d632831d222632466520a3193e9055c92f4942257a3ec64e616a2227d2c49b3fdac494895a8fb2f86a5d82265613454b2544dd778dc152344ce920a8ea1a4153a30482c6e9630c64505d228258c950d3b919111aaa328719e1e0917484e934ca0a92699516671118697a21a88a0b4f26a1c4c94a7797818e3ae92753eab09f8e8b127c5109ba089b264ab8892a90c3e4a828a0a22a527c43d115293e7d14a9d1563061f1d09d21c9f4f8ca26790bd4747e748a5af63224a8eba5055c82c2651de4a8ccbd5625e3f09360c1441583198690d4ea5d0af7))))
(br 137
(br 126
(cert 9 9 18 0xc706fac9599ea8a8cc9c1dc5c9270f52d594b8cf2b7094f5199384cc9c2867593a1e931bca5c891c1f57209387a145761e9522c7d0955592f2b2fd22049cee7a85041b1cfa996884cb45610b7a46c268cb5d211bb5cbe325d232276a24c8850b5a4f5924d8e9968927564e90939fd729348d945c8b99f85fa76a3391a29f833a5e5a3463e2369592f191564baa32d0a93392eb2cfc82c7e767b825d655ca4412f0f0e2f732a0a9d12da1aa66a0711761e9704bb461e99a751b97bb44b89cafc87a7e2149727f391cc653a4c88caa447d165492e9d0c722ca2aa53a4b9d5051338781272d4bcbd0f63a3e9aa65a22e415346e96513457e1164fcf7b6d4e329d17e96a32a91195ca9662043d064bb1da29960c745e863cfca94bc21a4a975525eafc55849a769997a565fa5e5a27e8fa660a07d43906a9106a514ac725c3595268aae3311)
(cert 8 8 15 0x9d8c844cd5562ae22850ab74925156e9948b124a54a631b4649687f44852d5c7b8cba446479499324bb063a4641531987aadda021456a98ca46ab04de1a995a84890a632a556cf096a52b14a92208baac341ed2b1b019d162b54aad0abf2d60b194a557ead92e91c7e22f739c9385cc3c4bc9d822ae22097c64286a78ccd50b1b7681a343b792a539fcc711596a32087ad9a32d4658f2f57d4b11da1a320994be5b354658e2ad2b4bcfc25e5e2372f3799e16f9ba8b1b1ac1bed60b6add153fafa467b3fc9dd3050939126d1d4b52361ee4e3aa560a09793846cff270ea492ad130574846e0b6134448d7a07763cbd1f25e0b270c72ae0b352a5320a1cb552ab156132ab54c6d2725c24e996892a52b1c3d82656a54aadee15289254912d455a6636cf11b3450e12b2746cf631c6392f274d48d96aa94cc7c4aafe2301))
(br 135
(br 76
(cert 7 7 13 0x50e2297cad0d08e96a9b52cab92a1a1a335445254363611b31cab4d9a32591bdd0918e52a2212f4914f116891111d4452ed18f89b12949b9d35182688878dc764a126e786bf47e8fd1fa9d5292649cc11371b8289b112ab054cbd9f3b0b547c9b54c6e2231c8489d4953b46da2b99c4559ce1ee8325c8768ae6a90c72ad3346cce31ca943a6e4701)
(cert 9 9 17 0x29c9513a5892a8326a295a24da1b0511908caaeeea6a0e821779ad4d0d82a3a464a91e65e26aa1d044d63b3191bdc31c4665eab26c1532555c8c15222479bbd36623b4bd8cc6dee18ea54ae0a0c758d3629c951195292a3f936858dbdc29d1f52c143dc539373b559438dc04f71111f9ea228e8ca475619893d13d76a3b498c84be975112d76cf422c939565c99d4a2332f88c0409b31e976f8ecc6f607d1413cdb463a9e5e9ea74ab406ca14ab9475111299ec64828eb1fa7a1a494a5094c6506283254abb40a53fa0e3280c445c852a5522889a305067a75a31d14a048bdeff2576a222748582ddc29d56475113c8ed4452a11142d3cd182cec346228e911474f282812b3f88a6acf5fcbe3610148af4ed2942e54a172bd295235d080c45224f6764dc9c10637a4a7d76841a027d2454a3b48b21c1f52576a6abf39d013aaa44c57226248ae57a3a846cbe5591b4ed071925497c95da50446d73318e854a37193462285091214215269d26c8dc7c10a6f4e95268c95da049c665e7b97e9d236bba6d7a262a917f1b4344757e15197bb51d15293ca6321064f1318eaa4ca9d3a9c6661cc1534142a54d1032a5e714aa5ca68950ca68d5eee127295be5ebf0b9528a0a94f2252a0a86ed2952a2a44a67eed4d45ca94bd97b9c4894a0fb291264d4ba1573507b39ca702915c842d25a3051275285eafca78c9a31195bf412938cad7252c4db1cb9119a5ccc26e3a2549b88c6dee869214bc50cfeb903fd0d724d98e97c8c1bd371b09563c44e78083a99431e2282a54bd2e5fac1))
(br 115
(cert 6 7 10 0x7ecac7e848a02fd4ea2d3f11d8285ca734b49d0d7e9321171130450e4ea5bf65697060d2c2663e974ce0323)
(br 145
(cert 7 9 13 0x9b54a65565ac6c12648af4952a44d88caf45f1f51d8da157e46426e3694aa44c8998d88cdae53275a843ca52e2943d83dd4602748bf4063213242d749792a6c4c65a8e844c64953a42fd2a8cc950a1372540532a955c449789b13646c3ca6e4e9f13d93cbd8226a25f354fc9c9b4c897c0414b519b8a4af4a58d972854744f86626f5f5e92f8eb06323450108ccbe02a19193ab044dea2a2c463f05)
(cert 9 9 17 0x33a0d492ac2634326d6b768ab5ad273398329141306d62e4167b6d4e973115741306af1d0b952cbc2d5321d25fcdcb54663a76c3427c1e6522161a9b0cf549268b5f9192330d5044da3a23a9986a52a912919d37275a92546492d9c216324ccdc25b254c5527e8855ae3214f192a42a66e1533f53ca58ca141532d92a64575710624a9b4397e232653a59e670b0c955212242c9632a0cbd571109aa5a8ccbd5641848af4b55fc049694a14f94bf4255fa4faacb576a0214b1f15252ca487080aa54f96a628c8a909954a32493f47e08921552490851013bded528b6788ca153eab0951ec671fefa26ea9a7ece2ad0d10196a1a9954ad42166ead89aa9e9bdd5164dece26f4f0338fe859bae2a0dd58bc989bd355726f595166627301434e949ca9054c36aa3ca822f63285a389527c21552ab16a1cc7b262ab4a52a49133a3a2ea6bf8893511997ce4558daa9a5f272921dab9389a2888a7a23294bc1c65297d2ca5107278cbf44f927889275aa6a22495244a741b047e8fd26e229a8202abada7b273f53797a9e2952744493ad4651faa5aee838fa6424f37255322933d2e537418458eaa9e3c9f5f84e623273b61a4dd49067bba0cab2fe3285828851fa97cc5494f4b949433d5293c3413e9b52e1ab5054cddd27ea4a111b5aa52709b58d2e1abf4163b1b)))))))))
(br 122
(br 88
(br 151
(cert 8 7 15 0x4fca325a4c899bfd1f0f3ec24df7174248e89dc761e95a128aa3e8b88f43df64b49fc5cf73a51f4250fa888aa7eff43d3331cf72668a9f6a3a1a3419f554ea3a0972ea3e5a4b44293f215f65fc5ccf3dd09319312641464bc76624c49192d4b8bf1d0a798c3d5625d1d4cbfccf4242666e538997dc5d1b350a72661e07717c977492aab1c5290a4a34959194e99094cfd1b7da8dfe4351b43c51a95158baa4235d24298e0cf39a64a099e85149a58e242886a158294a5c43d1b9192e8a9374358287052c3df6934a82d50987a541c4ee63d2c8da5aa50734b96a2d4e22d61ac10928832d4b82ff2dbdc961f1533d1f0b)
(br 141
(cert 9 10 14 0x4f443da252cc5291252a67a0ff292a53a4c51a11aa6a149e90252a3d0613b294c93d085479fd3387d0c08f319761e7d8548f73148d3ab681065f478832a53a14f0f52cf56d1e84794a53c3c3ed0f3da6533468bf43e5b350999a89aa15524d8ab17ca528c3de465289c176d19194b354556d468b513323294264e24dc8410735428854d67b314e860db4a4ae32904dd257654961529833596bfc14aac9dd6a1ee95bfe5a9b8ff2943fe4610f419372313641a969208d7fcb53705f295070f98ded5217c26c216b6999dd572314a91a572d1325fc0c11a999198211e2b34b46a0c9b3066290c3e6a11b3115b98ad413379adc8c264aba4a532d091a65564793610ab7a3ca91529b3f8ff99c3e871d0632ed1e96823aff55a34419564e92a43a149b08d9a8831465a9493a12dabc3d0ea3a664609b8ea5a1fc8740c8f1cd6b496092911e96a52b50c647c3d4b0b)
(br 146
(cert 8 7 13 0x45d6a42d347ca46a0cd448e1e12e9ba0c31e960c67337a3e172d05367f3731c87a7e4566f177d9ee22e7cd34e245cf95066a0ab5aa548124c9b92e19ea2c8c9755a642ad0a4b84b9fc853c92a13c8352c9bb3c555aa3c176cf5592e7ca6e0833fa541c56aa5a5ccf106d0be51f2d8597423d5613ca92ac4799e4bc2d238797e7c8bf81819e9925c8f55c2c26d7f0309726d0347806347a5e825d4cc3cea10340a3c2051e519942ae1619f0b479465d5ac741fdf61474a5177cbec4752e7cc2c39cd48784f40c27b353e4bb177d8cf3e6167f037ad6067da169b4795203f93ca98ec3d0b0fe90c5c85887a16973e4879f621f0b3ecba7f27a3d329d)
(cert 9 8 19 0x21f1d038c3c814363a7ca6c5a84ba0486ab3174189b98f2d4352a256b5052a0e6e21f375ac743f8d2292379d4e60f24d5acb51f0b10f96cd408141c3d0b254ba3fc4d66e7fa470f0c74a8ff31e92b0a6e4ad23b384bb1e970b9689726c710e287843c63a4c2e6e8f085a5cb5388fe2d536ff31e3b5700734bcdd07154c40c79fc5d0f3fcf4ba27afb08fb1d2e26dfe9ea468ac3c478b548ecf0b96863cb426d4aff2144998e42d1e1e5370f11e1c49b7f8a5c3d3385ad63b431338e82a4cf55c5d1f2fc146cf55d1a4d97f1d26aa084f6beaba87494de7e1365d99ca399898a8683524a1abe20e7e8d9694928c2d73f4b9475f868a38bc8c2d546025ea28d94ad51d9f897086a8cbb9f98e99d7d51b5896d26872b7fa2a848a8a7b2909526ebe11ab0ca53d5a89b5fc344796a12a5a91f4d2fd1b17818a5a54810cf0d22b1d03fa0ca220c95438a19c52e14c674da3406367c750a1234ca0c871dc1dd158ea3d7623450d2a0c68f9bc54f74baac48eb24ce9211a97848a5a5c04f3ba074b5452e23d4a8d94ad616e9))))
(br 124
(cert 8 9 12 0xbf1329694ab4c740fa4aa05a65590154c542a502fb1314067a8e8474faa9081a0a757e2a5f703161388752053629717425f609926e128bbed4e55a1610f012541f680994fa96a8d5325031cf2a58588fa6d0b10b529434a936ff516460fab0a8cc72ec6394a5d81a46551d7cfa9b01e5473f31c519c68717028ebf3d9bc0c117a5cb54b0b7d83ea5c42d064aa044ac7f9aa168f047a0c9e1029723d2a1fc4b5fe9520c12aff4ca769b3cd0c1fc8742840a6d2a276970819da5735aba9e1ec1)
(br 82
(br 139
(cert 8 7 15 0x1fc63a6e42a2c22a472491b4c8f63f4c749a548913314b8ca033b119a0cad1b7ea9c6093e15da19fe6e081ca682fd1830b4a9120c72c28ca068260bf54efb15233c2e854bfd464c97c51815d46a92f899809dd127e8a6cb45d952991ece907b80bf52a18f2f042a05fa43e327b53851c048a9468d90a2161e6347aac57e7e43c23c8153a027d0817da5a957e9613444cd4610b0f97cc448d0fa6c063622cff0a399d0452c99a04fd81c64988d14c44cd468146e072374a3440899a3b438d9217488dc2c7f6087fd35212050111981a42e92651225b2f3a52146442e5e8d84696606a5cdc8da9681c051eb504f4583fa551e085a1919478b57fa2dd25d89983fcd52d9e92d4ac3c7fa3226647d2c33aa48587a2c559febb7e84f50a9a9fca587ecf60298a4279046cd64626b3785ba425b0b455165d8fe54a563683)
(br 133
(cert 9 8 16 0x202991499d87fa5e5a94bf480831c8b2397d013e91b41b042671d2d5fe1fb335ed0652d191f4fd2651e03ad063a46a2c1fc6d478288fe8f2ae3a9a83fa3e52d3046aacd38e90b2368807d4bcdd1b47c64b560894c6c1329734cfa4491e5f12e458469644d6988d8c89da2c465a654a5c5646b8ea34fa4e5133714d699564b84bc8c8dc7c54cde6a15f8e8da46a3c8da6a9fbda0d02e911944896c6d1dad819e3ac126460874a726746e3a47652969f4345d2899b833ba411b192a494bf49733a04d10cec110f68a3246582466f71b41bdc2648b55a5a7d83058f2d25b1540418f2da4863c652d459260934bcb532749fb4112e749323a499b3a57293e846b4422d1568cdc0612352f0f96a330116a18349405fa2d4d34c9ac25e929b868d24575299bc55196991530636e947846c042d60299214e9545132f12d11f63a5a419745052e6388b24cbc4b8ad1b608fd15d15954a0e1e0daa6c6c2871b5051701559a72d040dd5fa96ca53225b1508798cc7309027f0c18a9fa9c859e82819480c30f00cb5164b412cc2972528d9028d12d4ca0cff5708327d394a44a4c23d96868b1c7f469b51e95)
(cert 9 8 22 0x9569cc42974391c04b52861e447a021fc8329c8f28a34b5989fa2eca9144f7156146aba1c047eb065b1b0a98d85130523029d0a479451a5ac6e62236f7237013065b0f1821364bb040eea95589b4ba8e022541177b80a8cc19cc54456029084861f2d079485f6484f7879fd82454559214cb4e5e7484ad7533031a9cbb3d0954d92f2d7ed042032d12f4b54e418b2fd48d212427bb061e0d1204ce29a339b49d98d54fd0419a6628d2432d8d80a32fa24838db4c09b4bbde03238fcd4235352d5d2255fa1a2990bb91ba479046ba543919f6698837ed6c23e9e27eaa242a37d94d3452191a5b491f669848cff4d469fa2665a951f6a78d80fe8151a5a498aca44b5213f61e282b58f8c140e2a28c8a9d28d0183154ba6cab7f81e5fec187d0c106c187a07350c181c6646156ff0a37ec0e52cf09f5b467252a717e32028a0e625ec4d099409f48f5184865b710f6990592884f1ec8b13696b5a3e5e132989e48f23490cb447da636d308b50d1e26c8f146772eca70f7054bdc9a3aba4991dd06146a94487e9451e8b31e6611e11e5196cc4813463605dccdd251d052146c9894690cb656ab2729082051a11b31548fef72ec34521be89b5585b2aca09d502977484e5a7210fa9593737518989474d264106f73baae3626d832311e51982ad8fa1f4810894ccbc1e47d4db066e1372123d06b57f8d117d2909b5ab0427e52fd12953b4c28c8d4d64629da71b8192d4844ccf713b4bcd4c609b3b3f8a70f291ad67ba5c6f2d4834db042873353e821fe8329cab31e6220c31e62a7055c65312a4cf337b899a3c525319da66a797bf43c8305364794e631d6624c890a7aa75bcf7a5879026e766146ad33120429cf3214288554c6e1f1d)))
(br 76
(br 142
(cert 8 8 17 0x42d2355871146ff4350b5ace4e9046a52e94e49b99a3626eab2a41ac7925d4e54c0d0b6995b2ec972365dc2c97879167a597654d6e362965d9e6161471b81d2446d1a1a654cbdfe85ce6461574b96885c8c1376754e46ab14b46e7aa787b4452c9b20c854d6368181fcfa5390a5d93eff23d0d4b823e970b26d6a2172d08f226164dad672c12060adcadfeab43d3f276077a19cca33dd56cf10f559fe95829295bfd0f3caac43c9e95a9e963466a977e96a43c11dee21efd34d4e9d2ec34c8320ad64a07ec3d4e7d608918999d5fe96aaca745dd34116a17723091cbd2d62aac9b16d8d856e9691c6cc14dad416b6d0e3238d88f2d65ed37f848d8a4dd2c0d3b2cbc8391aaca5a9e1f21)
(cert 9 8 18 0x869570f40c2d411aa991a727db44c1585498691b21ec12a4e94e52347e5a4bd3907b468519767b3065a9e869a874b26e471b236559529ec3e02ff11b25f090a1c6d2a10495868ba92b056a0f29cc8c25a958da4a12a41aee46d11095aaaa815584ac050d0ea46a5d530b16a9289293d559e48d80885a061296c5c11aab8789734d2f0a1ad4a796a4214f2d60895a9dfb0f40dfe8481069d67874a3c9693a834b87fa5582b519e25e5a2749792897314d1202969a274a349d91aae161572f4b48d24b3f13a0ff7eaec495069d5588d5ab3c43c1026551aa6fd42df65ab042ae1e62c8e2f41092c3d565d851a5f2334c1ee974491e548fb4ad4e1a3417e9830f074b44f696855a752d909831b21f037f897246689dc894b44490a6b112e93dc3291a9683dd3a834baa43f4a974aecc185923060a3d1b879525da0c2153a918275a2cf18b23328d196aac3d9468d8266a7428e70f22ca32a4fb97851a46d174a362f3516a4b8b5749a67e846ad481156d10d350d6a538a5ad4a75a4db3f27a09546aa49d68b024f49d25ac52fb3590c8e364fc971215a956e92a44fd2b4bb14fd868b50ab689367ec352167a124344e896a563674b4496d04102f706d436669693ad1559415ab3c5a9ee4b4f74944eaacbbb0852cf77faacb5a09d297859030ffa1ad4d105d9a2ff558ff0c5a5a05415a8315435aa1afb9f9ec5197642d6a81b3c16a719084aaa44abfd03688a1ad5d216b0392c8e2f29))
(br 142
(cert 9 9 15 0x85909a2ab8d88c8e2a360a2425c13e5f5fbf48528881926fd3a6321445f1c48d8511c5fee928e5a1238da7e29a92e9688ffa8aa43fa420caff40ce213607fcc5ee8326dfa519e55601c6370f46662fd54a740f725c718ca1481a8d82055e827912534e82207298ccfd4efd48c55912a34e929272519fb19049607194bd45520977f8ff3190e8b939819c52527221b038c8fe27e71112631fd2e4fb042069792a728d849606979f93e0e281a8c9f60a3d6a810e214e4f944538e3390e29d10e5faa662053cc6964d9e4872fc5f83fce29b27e62b521e0e28194f754e6629d47843a7f0325ccf34c8189e8b9178c93e699c447cd34667e810a5a9c9b68902ab085184a78797e68aea4ec872fd2ea92edfa14b6296aff067bfd3b7504a4cf7fe557e2077111f7fca58a18aff48d6b310e22ad1247c2494e8954a8208f4492e715aa0426d2e6782c97e828d91b91b454646c918b5c8c7e8d6bf25ca7224a251bfd15028c2e464488dc8ca64b946d10225575b0639c9573785a05d28d)
(cert 9 9 17 0x202ff4b4d113f3d9157f99f2f03d9e62e858a746414f1967c5d3afd0ab8ba1607d91a7c972fa969856ae9033dfea34e98236860a146d314ca117539569da0824b0326d7e69a8e321c445d16cf089344ba9c880a05fa42aac8fa360fb38bf487a631b8ba9c07143c5d4e559172ac85a1cbf4791b2960bb91cc6371751b14e9021ef741c6c3a50717688c234468a62e91a2a391840bfc409a2e942d1214e8599ca34baa51b351357d8d10955a8d368cfd150bb1fca7a6cc5fe8587fa2f2f3dcab2fca97e86281ec4d5a98ccf868c518c1253f4c58a7b8dbfd3548c7fa4627497b155f3d88ca5e9d67c5c48e0646c7b40e2ed1518d32ac0feff4b8f25591742d2d4c4c214312f5126bfd0b38ad5d2046c0d198b99e3fcb0b3d1955a748caa407f4ec942d4ff033d9254d5191254e96a8cd84fd103869faf767886ad42ad9e1fc4e95d335aa54a90cf86886a5d529793b3722a4ea9dfea301fd8b1b3f51a206cf1ec9729b255aa3ca6ba50208d47aac7ea2e868819c64621a4bbfd568591e9d091cc4d18db144648c81fef796c2ec2714c52e12e7ea5aff48c8c92e8151aa4eb29))))))
(br 124
(br 96
(cert 9 8 16 0x96d5c2951e6d14a7d08f87a2e1030f515f608f3cc86268f83ed865343087d865221f431f5029b1ce87a2644d21a2844d4b6194844c1f67f53d5cca528e63f0637d9023f84e4c69752a3e6f2721e21f298fa26fd1279e9fabe893cf487bf682aa8495353d0ff3e9e62a9c8a6c9d3950c097a5d0df629a9795c2c9e8a1a6d2b7f8b147c3e5b4925a16d879e4e725cfa50c772429b4a87901ec4d2e25c7d826cc70f3ee876d3c9f58e10b829cf3913d4e57a4164225482c2e5a9720a9689a98c7f9ba1642c971fca68347823d324a9943ee4223d3b9bcf44f52252cd41f65d488fa7114a328bb063d0e429b8266d7374864efb4ee7aa79fc445325e890abf0f4151f3dd8e267213ddfe9b5387da5c23f2d4a8fa2ec47dce9b8fa7dd84ff4314b350a54b8ca9b51863c8c23d7b0b14a388c71cc26d4e799394681893a5a959cbec14b96bfd2a63a5d3f010104ea955883ac7495088a27433e8754aa8c4aa7e4622e7112622f2d4ac9cbd4d447d769984fe07177e8244ca6d9aa9c3e8e208fa5a7e9dc5dfa9aa8dce10b9684d994da950bb31c7d3f84e6fb1315f45c5a45c254da15318995ea9b3d0b0a3e2e9ba072b9380c7af9fc8e9cc5536a704091e9b1fcfaa312138840d36951c54e51a7df725)
(br 146
(br 84
(cert 8 7 14 0x2c48e92aab2042564e33a2e1453291398aaa715057e42e5afd3ec4de1617aa2a9f0b13f89cae462169f698bfd8425c4e9c6c31313a13b134b9fc9ea7df606962a751d3f43b9fa9555a642be4d9fd1f9e894a6dee206269683ea3a81246bfa2e1f58b37047ed691d7cfa7eca43ea0288a3a1f652f711d3e8329f4ed94c4d7e247110ed4ac4d560e2bf6987d0af994fb372ac1953f9b83d13d4c90a653e865969571705f9f50255c4df6a3)
(cert 9 10 18 0xbf0510f29147812caed30791cda703484f70d32e8d6fb4c9f408f7d9dcf226e6280863932fb909ee2228f5f9c41cf213dce2089a428f27e4e48536fb0bb389fae74ca9c1bd1eab095b9d1e23cf722731485115580f6817e86f405112047947aac45cfb1e502a703e9fa692082fdfa3d1e4e2a34a87b8fb3de867323c4ba8ce727a89a528b81fa813f9a642c5d1d27e99c7c95c4dce7b9092041f5033f07369a7df6a714d429faab4cb14858479440a2834c91e532fd8a3ec8311d8182627914e97037eafce248c0a2716291d7e923205371f121388488e3037ea3a504796281c6fa3d13da7172422528b09a9747532d8521388f23f445a6b0324d220a27140c4c05d4794481a58678f27120451818fb05162c0ce70903cb4d038b8254d2c526e3f015188fccd3f45c8987d4dc81b0a022068303169898329c4a39d8246d31345e564db4c40851964518fb012884c626849c411f2780a833d3285851f2714793c253f48503959094dbed4e21698902c5244226d32052a1458aa30811019191d4094c91cad8a9955a7418e854b9ce10ba7a744e9d53226e51cc54509973d3c0ff1d4c97a42cad4e03cc0d3aa30bd4753732a65365f88baab3107384cac9b05e9dd2b8989b84a2249e2ee704b93b2789a221761243afd1e18e47c2cbf47ce73ec42d1e515323a947179684ba3c49dce918f748cf62e8e226f2711342cab3190eed0ed488e29d4785d4c99448d5611134ce7454c84de4e8bbec5592f0b47cb52ab1))
(br 136
(cert 9 8 13 0x4b4bf25d465d1343fda64ec48e270b26d327d08b44d2e6983dcbf48aacf6245132fd2d47af449dce0ab91d557a3c83b956952241367928d5663bde5aa507d5487d2f5324a935554516669abfc2654e8f1527ea3a5eafc5189caac8b9565edf4ca0ab91af6aa8989889aec8b0bf4d976531ec4cdceff17a3dec2136a9116e72f49da16974c97e0fa8eafd47378f8bf2a48eaacbd11d9b9563fc4fda691c4d325e99434d4d2fce2510d343eca7e95608b34a54a32fe9a089b4d566b152bf5ed5429a972ad2a5e97e264bf548ab51d0656c523a0a396bf428b417e9331be5a5d4a847b4ca9054b4eaa91c4c459563dafc11ed35585fd052d48953015e847b4ced3dca32aa34d46b68f67906997d472d026a6ca37b97b0106d4d82daadfa7691726c55bf4ed5187fcb53747a554a21ea904cd0f5eaad131d087aac957e91206544afc2255653c4d7b55055bde9a28a28cab34bf4a95b52a5ed058a0f7b6d5426d5650dfe21f4347cb56331)
(cert 9 10 16 0xa78b994283452e8ff44d1f089bfe4625e3e9923e14b8bbfda7333ec048502096d2d2ea3b310c60d34acb662255023fc1f58e47902972ae02a5069c84959e87fb4c1576f3fcbfbec849b4d4112ff55813682cdcae9e9a57f231172769b4d57e52c7e0234d011c6629d08fa76020ba9aa749909a9a57e714f51d24617e898eada9ecc4ca207292fc8f196aa04eafe3e8bc0682c52c403cca4faa2a1213b8ea72d32fc17b4b5fa1f1f09d699465fcaea2711ee3c842a9cab276a281084946a78b84254f3d2fe1e85d047f90f44d564d93e1171343c44d575505142d05525d412bb6aa61f4103ddfe83559e42fd7a2e828ca6d32fcf2714ecc58a1296284098b434b5565f89eca5521ec8153c5d52c3c4b491528ab629530b02ebfd22408ab528479029cd058b17040e72c5424e205d415473d081947292ba94a94887694a174a5545cf3d40c7c176562a2912067a7b85f8ba829c445e56819cc4c03ca8d5581afce78f843d052d0f67baacbf1fe48899bfd2938aa4489fe5591ea5878d33dd5589cc52afd))))
(br 98
(br 138
(cert 8 8 15 0x112ab8dbfd0308bafd7a0a75ecd4a7c7517989a20ab5faf448a3413ebd23683177d91d08da088d4c62e5f2f5fe2361554d57b3720552bf087af42f53655cdd7e9797111b54afd218fbfe228513387a368991702fe9abd7fc6c12a8b99a361768dc5d4e4d93f118082f4f31729a117989748126f7f3fdce8cc6c46c4412546ca2915f91a9f0915fa6e068f10147c9ba241132d558fa6909bc8d7f0388826f0347cbe4aa241099bafe221579bcc51b0aba27268fc45fe513ec8b919059196225134a6b0108bc0622206854467645a451aa3)
(br 133
(cert 9 8 17 0x9d2d4235564856b0d4d52d13e0d19bbde1b1b0ff2d4d39b87fa1e9595a3f11090b4dfe26b2105aa65ef0d8d89796af740c44e6a9ba06d316b2d888b51cc677dd6c26f2f3fd09558f708ec95ee94c3d13044dfef721ceb2d109979364eaacbb0754451d12b28d3432902fb06594cb5525d9c4a0909040c9557414e57a0814aaae22857e87b9fe7722489a5e24e7ea5286cbd257d821af7979952b96aa480a4e1cd2d97a967b921444fb3dd12ab03ba3f111f8ce0cb09224436027b9de5e435feb5038a76129c83ed0f84a5a3aa1b2f7f929152559febcd05130d38990f117ea0608d96a3b0d0eb2521a92bf47944def69222aaa5a1fe530ff90cad6a40cff5d83996a5d1448fc74914187ec9c808c63fcb5174bd4049f211254356a549fe55bdc793b890904439ef1144d35320ef4b09587afa8990f5ac4449d4d55927a783b8db4f26c3b9374d2564ab490d18449d569544e230105669a84c452b030a0cac88a57130ea40a5424b414049e795593afd47a5c0bda4a7e368e89f3451192a260735e92b11819fe7d839c04404ee3ea7c93021e031b3dd3e21b2710d27aecd397d9c69a067bc9454c3c97a060ff55c6c20d56bb3dd036883fd56a93b97c176fb43642849ee2d4f788a368912128290bfd374b69253c774de021c61a7b8a7a1b013de2240c81cac5f92a5d3323)
(br 136
(br 132
(cert 6 8 9 0xbd5dcdc4de3b3f10fb6a3a9711d5a92b4bc7c5197e26ebf4bd5617e8f5ecc45fa1e17a91175a0a5662132aab4d4109553c3d2efd08bcdd7e4dca72d6269584950abf5e892c8e3b03)
(br 145
(cert 8 7 14 0x4349b2ac39c975496a559369925aa30852fe3626406da99ed02975a85e9cc9b20c26e6e8d92e9954843a7f1d1cc9d82634d34afd2f54c6c9dd15462f44391243d2e4dd0f25a371d141aad3454c944665e2cea6df57e7b1521dc89535251a48d42a8c92a269955bdc39826d7e9f24d525d85661a4dad425e4af74c895a1a953d8a9234a2a1a8eafc4dc17c8d9b9ac46c6d7e27e32c352e85233772d4255123da6d4703)
(br 68
(cert 9 7 16 0x2ec9b24289836a266b1bc5f5d96aab27c17c95a26971cd561770d5a83faec4cd4d5a9cd2a992a446d7e1a687a4c9f06346d0f5fa26bd548bf20d210bb4792f1325556852422ad6795823cd2ab89ada156bb05dcfd5695cde2e4342ee664fa342365f31c4c1ce6644d764d93f55ecf3798886a641ccd28d12e5d4aa8c0febb4a8a6c6c732ed4608d4a8ba3bc6c25b3545d7642c4c2167f0d17689cad567b1369b92e1ea4e22c9744d565ea1e2761339bc7487ad91665152a6d5c9121a1569c92ea1cdcba5a8730ab39a769c9366327d1b3115634839bfd1a23e8d2ea55460ab89af43e8a6944ba27d7a0a236df5550979fc4d573711d5597b0f041aaea28982271d5597663194281cd4655a34bd2363984dc9c7d5a97a226a322d3155cb412f55c6e63193dbdc47a327b85fa5c7b23a26f0d28a2e995a8458de4fa368bafc07d9ba7c655f9267b974955489aa349d85d2353b9584597e362362e21a9b4d56b3713b9bc654703)
(cert 9 9 18 0x1030f74688d3f5a6244205fa46a068573a9c235020f79baf43dd1a7e9a50aab1034091a3ead42528da2d7e1fed32fc3fda65f975464647f0925a90e08b5845a0c68bc0e6abf23ed338a8d1a0e65d13b081a34e3615f956a306f34a3d2a08cc34fd43da2692f40d2d13590e932549d822f038d93d1a4a97aa70868fd1e9fe4a9a57e07f8d8e68693b4351b7b9febf46a8c8d91b5f8f71168dafc56e369bb4e062aa8bafdfe9f4292f13f3fd0f236f71fe1acfe5da3d1a5ea9c46887d544dd2f46bfc21c9b43d1af7428ff1133dc8342a34fd34aac176ff26d031c51ab536cc422ebf518d346556254ab34dce10a68c4c39ea32b7f8234a355afcd105fc9d6a2aa51afd573b50dee04dad61a92b9ca334e0617f2b47d010bf9681465f9ac6e3e86890a7ebb95bfc2fe7222cb58fa1a47d390b58fd052d1562d4aba0a5b279dbdc1c56a469a703a690302e90e7f2edce7b85d3dcbf17d3b22d61405563dc4558c874d81ee735f9a6a338a346902c32d5fa8d1a3f52d07ed050a36aac7ba0638ad4d2950d239a46627b039edb5708d98a3ed3068dbcbf9ba5f2d49e268788c92d868959c4a34793f16c8755c4c2e92b29cab9797f0f7e851a6cab04dda33f2f8671325a29b21b1846a54909ce9b8ce7f2b12d53898a7ea724e5e2989e24d7f0f7f82fd1aa323a5aa644696a22c379368d96c3407d5f9ed6a21e6726d5253a042646f2565e4f82350b3187aac1379da8ca92f57e051a35379d916653fe5a55845a04ab8cc4dee34c8f4dc3dbfc4593f95a32b50b67faa44f8fe49afc0a73ddae325fbdc1f5522521cd2238afc329231946932a302fc810b4a92ed356aaaa5243ca72ec17f2938a8d3b1167b46a560697))))
(br 142
(cert 9 8 16 0x91838cd6268fd442ee562928d9aa528fb4429a5acaedaa4a5b2125a12e46a66469f8a6a7f4b4b6da0ea5cad5230acdb4ea91c352d4de4207991c8662a31a20eeb54b42d67f41344ea05ac85574b8980e675b6ad52d3441330f56e431344a4612d5d859eb76d5ae962534b2964d9d546266bf2b66997b919ce8794e1d452792963a95220d050b4d98c6c0bf5f45da25a82fd1ad14c6468c839a26992f48997e8146407973a1ea72a53251b442893a5a8a7896b521b2351cc64a102146bf449a74b08d51c8c136e792a725a5595b42b675b6bfc5acd69613ebf276a391cc6370317e95a5a344baa0810b1355b4d03156a39c83cd2ce74bcbf25e5197e73c7e9a0bfa89a22fc1e692b69d656ff232689461fed15fc0c4fca8d2d1f9d97f0f014eff4c84654e55da503513448e23f2d2a6a38276a2818ca5b3f5a673134b871146871fc830e77fa4c398ca55887309a238a5c0f2514e8899fe612e50a13a79478296bf1e4e28ca74670bf81a1e24c6b2ec9f7fa14be2acb911989a74f6bd98bf4a08a91e40ee5155a36622430d46d131565a923a093638c95322352f49425a91c6e9a227239288511b3fd7e96a467146cc448e3689a7286c84a6d0546204bf4ed4d04b4bf38c4ea2a0a5c216361ff134bcc5faf7)
(br 139
(cert 8 7 17 0x1217d9ff1b05599479408488cefb495394b57afd1412d63669a328685aa644e4ab46c650d51824e1a9c84f4084653aab29dcf2922608129e4b412e855b4e72bd7ea121fb65232739a646ce440ad60604cad6373d50d137f814e9995a4c3f5a7014d45388110aa74d65e438b56997e0819ea9cb53f9391749351bec4ca024341572b23a1b297ebfc53852e02a7739a65ac0e9a7b08d9c826b1b96a645596aa390a3281a1212d4f69a994d5097fa2446d7a5189ac6d258185fa028d10b0f4852d7fcc421f431ee020bd90bed0940c1a25ea9b2580a1a0febb40642998d886a07250b5405f68180febb7dc8509436361a30192a648184c4f74d4d6024489cc050d8da354723)
(cert 9 9 16 0x262bd1135352e2a4b59185363e9716b2392a640bb5ec8e3286849d234696a07129d229794c3425f2b4a52e91a272505ac8e1b1b4cbec25689828a9cb54c97f2986a6a8c848d355f91e94c66370310f1c50e4a8b90fb43a5c329c42ad3a4aa727b9f8811034990d19d2ea93a894a670f1031b08f1b63614f314a61e790858d952bf0859888f262872fcf75927e2ed33263198fa4e13b53a5d31878566625d206372f5e846d573f10e24c8b2ae1e81843652811763e974cbf41619fbee1a84a624049a895ca6131f44c2969f92271b08a5c26630d46825e1f2347c7b21e1771f91a9e89cb412323a4825e7e87e5e530d13f7d92205ea7ea724e56978781c5a6978f91f2a34517b3517b0143647091a225b0d3aaa22acd18781c61a75252a6c3e566984a54b51c3486cacd33d82adf70f4351217b0943647214c843e1b4d113968bf0bfa9c4d2f4250f17e0a996afe1e97d34156bf2ed6662bd204b085c91e811d4991c52e0e369256539567904a9c552759893112d518e2a925425d229905daacf632a061a4ad0305cb4e064fa860e27539e569709728e06739a7318fca5fa1030559d656735953f949ec3c8e24889554826eaa9d214b78854ce1e3ad35295ecc405dc8e82ab4a51a13b41245322257a26b4b0712d652a0cfe568f8ab02155735b6a3443d35429fabd98c240914cd34bd96852c52d7ebd47d3663010bb1d51394887d2d3122639976895e82ac5357e8948c92136409b489878893caf50a2472d5185f4fc9a97a5aa5a891594b5012f57642a7b234cc8636ff))))))
(br 123
(br 129
(br 125
(cert 6 7 9 0xabc8ca795c4fa6a991ec17e7a9b813675a793ea5a0a1449e36919278c93d94b04a0962564b1294b96089f972712324fb0486ac54739)
(br 76
(cert 6 7 10 0x88c051d0529ed0b125858f6533e912970939451b6892a3e89b236a727c9d23a48ac40e693a9cf645a169786c14445d248e029b9013884359ea9405454a91d444889444d52388c0512b5)
(br 66
(cert 8 8 15 0x11268a9d0b4d452c640e25f53939588a752b0429e4e29e3252c448d9362e44fc6ca34445ca235d8c9e4131a0c7444886b3c86a37311416780457110ea9b1fd52039c6e222b26c1ce220cfaa9c48926c798daf53e068a1a92d3433cd27d54c4423331504ea40c742e4e2489a288c154658afc7f97223b3947e0a92827e176b19c7b26e320a58cc2dd217a814340679bac4ca409b4ff21a7fc76220953f9ec714643fd4a9b51a5c4c414d4ce62a92f92ebf88a3a52446c91589830d8291b11b3baa47b25cc12f49f2945194a9b2964466252a9e328d)
(cert 9 8 16 0xcf5f4bca426d3e2953326cbd8c81127d15899a25163f8bd4daa4b15f844a544644315cfa4aa7c948919a51252a6c4c63611b989c66a8b5a83699c8b4bc4409f9ba96322329f26c8ca942a4e2895a8b1294ff24a91a336b4bc2c07380a7e228e8a546e32092c74e285dac9b14a7f972670bd29ca62e4a5858ce14a674dc652e42c2564e85a3246a7ca5037bfeae12a9f23a5297a4ee224053e7f96d1f8da6c4949b2d849c770b26b3b1fe2527d226169d94ed6975a826d4e912d48da5446e2294a728d19e9f853a448d28852a6cce2e44dcfd2742d271904694493d6cd649ca721d358d89bbfd371f82b0433cb2476da28b234dc9b972bfa8847646b519ea2a6e4eafd059a844964b5414b104952e44ad57e91a0a53cd44d66e13592c451d5f81126546a3a594d6463060a6b9d820622bf48c2c6465f92c4451d5fdb44450217f294448d246a7a6f052c8a58fc642d9194680811fd9e9d8c9c4e90b53a93a9da257e2254f358d8ff086a533b283334d553112631d092c75294455211b113fd1d9aad419e88ad4b65f8888ed138dc649a94a8c85fc659f054591948d0546c46c6715c8d1d60a8e85ac442dc752ebf26e91860c360a3a882c8ef620abf48e36ff040c351d32869258812982d60a6944888cdc792550125d4a7f4da8c14b314963a889111d4bd2748e93aa5029d1f9ca8e3a88a3632049a5436a35630d2944a88c91ad152849a5424d368d58b049fa3612f3f4ee1a1ad5b46e3ea38281bec62a9c5494941d34b27dbc495d359404222828ed014d91148d055be4e95051b3c519ac978c84b9c4389fec13a5114d90d06d889d2972742b16e4e7d23a275192d880cd44468a6b9187f4d91148d0d2750e1d288a033545a256a7b))))
(br 90
(br 76
(cert 8 7 14 0x811030d46c6790b116cfa7840b3c7b3bc9433e3a154ff446020ceb14b494a3b253051b86994252ffa584067aa5216972e91ae9048cab88c946a1fe8e866919b4e248c27906c11ecca9b2020c6a5c6c810ef0b234409fc8682361e67318fe9b2acc2434652467da172f11655a6a85c444450b459131dd56e94b87f03192cca4ea5c97aae4e891fe86a0a2ac8dc084f48da1d74252c146e0a869013c90145d2c4058267a661294dc6c813fc9e8a1033d208576232d5b4ff07b48c9e1ee4ee92433d0abc0c94d295)
(br 81
(cert 8 8 17 0xf70d48c3a5125fc4c2e60a869213a4ab4962620b2346491c44e91438ca232f49418e32136ff194ff935bc172714facea9adf451415c9367f91955c86ea2b090a4a74c4d1991855c8c9acee22410b948e0a89a1a76d244351a9a9361ff2f2331149646157194345fa3240c96271d092cd60294a1a435da236b92c68fa6a89c0497a270d7f886cdc8ca6f131572321a25450e5aa6cdcab8d852a4b2d919da570654092a495193e89b9f54a26ea50fa52d4c9544896c0525466462244dd2326a4aa1d35190bf248ff2c4d221c8922cb50d98cce221129acc40fa8d9bc6498933869727fcbc5b6624c5114d498db66ea0a471b22658848ce31144e3f258e90d46df6a9)
(br 116
(cert 8 7 13 0x225366712f44cf60f2ab5289b44c235133550cc35d131458a52255614a9aaf411a893e88d4651398cb6362ae1aa90954cd3b02dcfe5a99c345fa471b4d82469b2b9b4a54fc9c4fe1a459564a446aac8391a5c2253628343a58bd4452d548468f74b0972a5124a84ba251aab0a94b854cc43a9b4ee444bd44a2e2614196a3454a969ea5abd4864626c5293c29682899724b44b5165188a1aa928289a6a91a1a94d2e66ff13e4da3226e4e1fe0d27f1bece9b1194697a9f6095213f4b11646506157190faa949ccf114854a233370869f54594a4212a7726c5aff25eab1114a61a5e87fc441bd83293e9941de86b94b91108725e5f193fc5592e7707f25497a5e2290a2d130b)
(cert 9 9 16 0x21a80a6cab1364f07f50d2a04aaae46434d9165282251aab2529dab6a1a6cc35d04acbccf558bf1fc4f4dc9c204fa262951f4ca1023ea0c86c757e559250379851f1dc34ab43d360e28307db08651c5068ecb433d0255c6626262952028ca0443d36ab91a5c42ede13c91a1610591bfe86ab8a7880df5fe6750d1f9983fc48d0f3f50ca61596c3d8ce4327d742525e9f482a1b3f2783fe464f24a405fe8f8871b3bd2c1f62241519445319487f0633789e4ded6670afc14de7d9ee1a29637274d84a90b48eae3fcb9a191197888a1b3b50cfb9f94310d2f99834a6c4a93b5650129891bfc81a1a5e5b10c9f5d09abfcbd808a22344a8e246c151942e86041ae51982d0d591e8434e28d10b46502b910b5ca1a40a0c50c929ea549e10b40ae49521d2c1f6835ca1a1ac9526c48e8683a588cadb1b44442d7341143255728da1a678acbd10b545724f3fc9d3e20a9523a93a16b90476d63dcecde475024ddff0d091cd5fe12347e7ab982a1607d85ae6421025cc2d058cd0c5ca323fcf62347b9d9f621a8ca926327e172f10b7f87d3288c9f5012545ea24561027d07b9dc350b4188cc35318ec4417a3a8fe7d254ca5c83ea0c5c8fa38a331d40c952ec1))))
(br 88
(br 81
(cert 6 6 11 0x47e0a2fb4676973ec20b0d7d9a298a140cb052f824705a1bed1b3f956b9010532bb5f63ca15a2559dc1d246c46462370d828869ddf69b)
(cert 9 7 18 0x46c4b92329b0f36d0c5fc9c4689b25d0fa18bf25263cec94c8e622c29748e26d121e5582469b4baad2931ca19cd2a126bf5ec9419e7f3291a49c25c9b1223fafd2a26c831b51b3b829451373109f9fe2698afc4ee6241a345f9369196c344d4ff988ff416461db3115295216b95582ad5295438d10fb769ff31538d152885a5c8d82052e49afca79d99e438cf21e4614d4bd0cbf82b441ee762accf3288d33c5592ebf1c4a79b82fc9334cec9182c345764a86aa2156ed17f0dc89311270f57f0d576aa12393953313444b885dd43da0e4a1572798bb68201ed7f3b86c9d4382a5622850ff9f88e9943ad8488b44f61528709332c749b15f0afaf6529b4be16067858f6b99dc9b8e84a6167734428b5540a6e22979189325c9b27624a3da048d4d9224281c6467b4984dd7b552152f1109b678f61ee3e26e668dc357e17e8d0988e6775484dd0d5fc751a09554cb48d48936cf0514ef254a65e4fd61077469532d8989b03ac9536674be469723689842c4c91a36bf46886a44ff4d9ed56e904dc3e3a006d4dd36872388cc5254aa0a1948d10b33848a154e4a885256fa5e4592551b889fe1066d26c771649549c1452d254d8414f69b196a30f868496169b74b0488a461074f0f29b879f624b0f04b4f697369855b51b113ec1551a368234cb2f7dc15a21531d42c678f7113051b096cfd1a54a9c4ed0f609529b04452e8326eb21f69712e3aa0c9b34905a2b443f93a13c773ed0b4b8973691d679c61a106650ff4b8651748d41c8ca726c10acf1ed0653867a1a9ba0d1aab74882c3421a775498eab05d34a8a831366883fb460a4450d1a27fa2a352a99))
(br 133
(cert 9 7 16 0x949c58319091ba51a7d892a32e93fd2e7d23a1828d216324b9f689252928ee28286c14a084a527198e9d46d6092574876bf5234eae40286b941d3642ae91ad1609fa2227db449789889c740cf433ba5dd225f052f45cc8c4bc44339065c894ae49b8ce63a369b087b1e8697a4cfac108b2266e898670ce812db1b418339f4834bba632a5123328af9448ea64e903a4ea858c9f6a553444452e3ae98c9f6894184de224cb449513e21d1d8d9fee92367f84cb444fa367fba506512321a2e90e69f22cfd3e8d14ab3c8888cc6cff749faa51138e88ea05118ca251a2c341244889f70d1359481d6c3293b5f612b7196a22710a0ae63a9ba2214b4f9114753544907378cba44e9d213e3bd2c3284fbfc3bac31196c3452e3ae93ea652ea912e4e8b9494cf44d0d0898697a8c94b112826791141488a0acf8694a1228309f54c8e331b4284fa343ab3c9711d3a888c751a890466969acdc4bc4d12bd25448892af52eb90ee08588a266e0a2ce4ce8db3d4f4be32a57481ddd24952acf25c9d2241131d9ba9532ab)
(br 125
(cert 9 8 16 0x4fa1c14662ab48c48e4a8caf4d105f4be46a91361573d8ca94a083dd2d412bb319489485eae529a4a5c5ca9452cc65e0a7a584ea9c95344f654cfca9a762acf612f5c8ed5314f94a4a9d0875c92aab9f85265297ae69a97097d06325ca961e0714b84bcc53ab92a4a5204549313d8a943d1c3453b3508532aae2634429eb926cd13690655cc4bd2a45047b8ca625c90aa58dbf45c8b9a89224e85cdf672988b94a65e0408eb619faa4652361a119429e5750855295ca98d82750b3113b350b95252e2f90a2fd3b2546e26a31234e97a5c817339a1a6b21244d14484fa5e91c644f4914fb443f956b9528a50b952d7c8309d9f9722454b2f25e14f195297a5c9a31b7e848a82869fa11b0125e895ea7c4a927465729b98e4a494b4519404b9918809fc1fd064a89548a025ea7cb98da942246520c6d9c880a44a294838a7b275d4838c84364e8514539a249b9087e94a9f0a53697e36a76089d0fe1fd014e8a26094a5712107b3053b2cc8c90cbe7e4ed8e4653e2b0c7225724e87e9d431e468d609cc48d1a1232c9a49f5c83eae54a1a28ca724a9fab9a4a5c2945c94a9ac853b53e5e0951ee43399189d2e47513750e9a9195e368551811232c9d82a72ac4dcd14358214b2713a559a33597c844495653868c9c449a229ed6c12e8d19a94122454cfe97c04d152c6c4054a11aa327aa56089e936793463613580c9c7197c8d3305)
(br 137
(cert 9 8 18 0x21424dfaa5304991fa0358f6c1a5c663a13b3fe7efd76a9c7e844b04225827fa64a58f6ed5391b11b429fc76bf54a0ff52bf43454a995480a26737a94a90e9182874a44a54a45d7e3a67d2d1b8ca0c2f5fa1131b08588898c447544a2d524989bc443b5169d244b90998eb314588e9ff3133e36a903f47d38aa47b8889da24cf1ed033951afc172a519f670cf9697ea350c3fca72984b66afda1d2cb63b4810fe8cb04990255fb2d3b9a24650f40a94bd2740c6fd7f93f7684a97a6596887d4e32a73d85e94afd0a97f97f111da1fa9bc75293b443c45520b996a32fd3a54a6703abf4fa4a9ed169704cc44bd32825aed68a628ebf61e1fa9d8c91147435b3c3fd3b45a5c40a224dcff9183e99d2ee911b3a45fc4417f3788b443fdd3232f86b67a1422d2e1ae469954982264a90a1c7e228e89bced532326e9da527682266a3fc6c8b54811d28a15165f33c894eafc67a365f95245c654625236a54831830f4b416c7b2052e770c7518f687a2467845c7446d37b898c28ddacf4091d6394b948a33f53b1952a3411aa925cca4ed1d5c83ba2d4a14ea508ea22a937a242547767c6c4b8975292a5c8fc25d520419be3b195299e6704baf5fe6794dd20f33112e9f9fee905b9fc4444889489d243d2ebd04f4192a9d3d874cfc4682368e51549720a27ec643ba354b310815cd452109d3284ab3e36ed054c3e620a598b1eb9255fa90a6e2356174bfc2a63a4651b2311a8c97e9282dc648ca254a4a84590e2b54c450a246a9152919dd3709baa4b99fa5c2a4c63d92e48c25d53374852a4e8cecf13a2e50a0ea671dd52bf5184abf4892027ea745292a3baa532032c65357ebb42159e5e97e4c953110852dc8e4eab)
(br 145
(cert 9 8 18 0xab9ea5ae92644b475adc9c519374302f4a9a689aaf5822a5329f136a30a39a97abf14a1d4f65e9324d9469705ed265a26cd1a1c6e029084da8cc10a4b063e9ba42282a92828fa95494dd3f9a8a0aa6f6e911a9a805144a349726aa4505525052e2251aa574825ca944972ab15252a6d4611a4d93583318ebfd1909e9fc4e51a44af53e0959ca6c2453e26d8e5ccf44baf49ca354a0837fa5e4ba9497aad320ef3526d4331c5593e638ac2ca6a4d476156ff4f8ee639cc9d9564da5d460528f2bd4f9f4559724eafc2949141c9c112bd4f88331c46d066391ad12e54ac10ab979498d8529827b9c91b25c60ce68a136c18ea8e3223b5b14a9946427e3217a32a335180929297452bb3ba1b063f0504d9fe0210ae9a19398c89b638bf0858c874a157f1b3983b9ec1518f9ed1b101a1a33394691d2644ee3e449368d11a954bb054611d67a6c49cc78081ed06ed2f63305042c649b4f85190a5126c5763274ca50222498a558e8d27628c9dd1436a77294da5d4a2244dc04e9031c931d9ba0319044afe321225f9ee0217e48a6e4abd558518bd4da76bf17e9d93639a7c12ebd32cfc6897e08ccfc815fa8d37291d2204bd5f9a23290753017ce32d04a976634d4757e1bc8ea1cbd27ca326409abf749a28546c6c5faa233c1519ba7ef73b26f278089cc7423b374294a834063213733a32e919e8ca8c234cf136a5bda4e491374fcee621372f5d28512e9592aad53111369286392f435289ac742a63b251254c5523454b114284b9a212b3140480b1d36a560846d535331c9ea3688aac31d3654c7c12aab46c9b54c95330f)
(br 153
(cert 9 9 16 0x60a94850a53045494b4f47e375314a094a74cea57ebb4111294de67459371d18233b3c74874aa4c18e8a3768bd294a92748314aed29c2f422d5283bf8a553c75fa272a52f427e6e9497a43aa4205295290e5ea2c6086718329529469b8885eb06028d01be62a97481fea398a431d0a367ca454bb61a8082f50a9b08526d9e10b4d47512a919e33c9e222428ecf41370c5fee98e8a98dcc488c0414aa98888ea7aff445371368ea22a974b3e822954b264b9083446020df1156c9b6791d44414b11b0a6aa344aa65a10b1128c146a9889d33f14e5c9da29d3f4bc214de8988a02a5139111419525d74946cf8caac8888cbb52911938c753a232ed0a5bf53b1d5c894c6c22dfea3c74379374a84766f714ed0b1154825331aea731123228f318e9da2628d4b40e2fd98c75fe1472953442c761a08dd5d371950422c7d5185461a8e99474d050b3788aa447636042bfe831b09b2ac4da8dda1c63b197e88c936a33f61a9d050ce319495fa46c9b9194ded6e926f258888d9231908b8dba42372527a1536050d164da37197e9c53ebd6784dbfc4359e7685ccc63afd3a4da0ca8da8ce916b8e89a85f4c63a86aa5d24d5014b51d8dbfc348ca7fbb411b399b8156e9468e32d0ab469464a8e24753f534954c50b375484dcc64d8fa3090155ba57b1144afc2e54a4d8752340fb5d5f90e49956cf041cc57280a955211b475fe88cc422d36cf388a53b4ff50d1912f6794a295fe24a8cd442774f8dcc5418ebf429567465362f4a57e8ab0c72ae328fa9525256ba14b194dc55c94187a1a9e8b59e3625556d88ffaecc5531142846a6c25f1d63d2d8210aa53054b11180aa418f4b609015297a791115767e54a3426d9e23688a952a106a744aad330f)
(br 141
(br 95
(cert 8 7 13 0x1458fc4448af49284761a851054f88ec350a283053fe72a34e892a448d404e909acde2292a157a08b46a5a9e85ecb602e90853489da7c7753caf110244e325235fa88ca4436231d54b3c9a8558d2b92869ca8e0a8082448d4aaa4bd888511ee3a04faf62213f118cd0c408de4fa6d9e0bd9aa035513542c1427d36235524a9a3112231dada245484aaa49d7e841aa5559a8a9cd454972ff948518ba56d0d3f4834282167644a0d1aa9888a34d4fd07174a52a92e63b31)
(cert 9 7 16 0xfd10a08936c7485609fe3da62a703aa250a4caa422c9b279010fd4b4ff80a65520fb110b998d057d42a944c54e02658f4b60a0298a9ca19062d33d45a95fa3f83fd336b4ed1d3b445860cc501a5833a250aa54d9e44c501344894e97a0832149945b44895498229c4b6028318e09a6f608ce42a6c8952a3409ab050f48a8aa71825391aa1a95a20c14c893974de5151aa728249da20de41866a690a952a106a514642983432a7275c92d0bd88896a6f114696730696294a4a0c634de734309b37826c839bb049d529724f54f278086084ea7c7b0a6c453937b055b93a9ca386c1452d2f3d90a2941c53e4de2d823059e094a6f16a529c26d4a4f889129c5a94a32ba93053c89b91267aa44e4cf82aca94a940e2549472967d251a274295fa11694a96233104fc152953972c1042a36222220cf354e60a853a54a2527d41416c8d82a94b960ddd071920227ca94450543c8d405120dafd07346a24215fa8cae41d273468eaa99889f07739aa4994059e0853ba5418d3e67cdc296c32d085449114cdb412b317f82650aa967bf426e893fdd33514e3b99e0ee89264cf4fc9eb612242a2411280bfcf6429d2a51014aa4e2245299c8142a743fe029908510a77c793e1dc8552844a7c87218cea94d88508c8eaa9429328911a98889405fe7b1118c833a0b012e48910a88c661e0457e93a908899acc426553017fa9506ab))
(cert 8 8 18 0x1ed7a4ca9ca932c451d0a98e90110a44a5a4caa44abf622ab2222ac60c35434751a7ec14808c10868b7514d622a19fa651829784a96c833db1c245fa9d5387eb1c4458ed12249d4054a2c2689613053d94bf57226c52a353f1116082267ec1264ca5283ea7efd5ca5d460b92da8c21a9baa4bd88854c45d2891b482a227b5fc7c2a41ed7a549949988a3a153112e5015f90d04367e655394b110852540de48c353dc9af66552d4e3454a2d6a727d2f5cb044f652fd8285fa5e132a567c440cf2666e96c45527e9730d23a0954caa6232555c9c47552a181ed4b294d414a7b2e6529abb51d23b3104ca55530d405fa14352a9ca94dc0a53dd4d2f40833d323dcb5570111a18ea19ec3c9a28552846a3b374a553318889498e26e1a5c9014c6222e426e0b0d4c63aa71435c9a212ac72e66280a95830f))))))))))
(br 90
(br 125
(br 96
(cert 8 7 15 0x49c3da3cb906b97846a5d3d89af423c2e54b2728c1cea71b173232ba2e65b3980a520fe8f11e4d9e49906d919272e962951360fe7391a267b05045caa95a2adaa484ae4e4b205624e55109bcfea28dc8e0a1027d08d3492a3eaea4ed0bca9c4b9136409315893145d2a52d734d0369c4b9409ff2f94c34918868fa971294155945ec225d63433f8256a5159fc2c4c673086c14fe97097a5a7e4e10d58a972716295852ae50187a969710d4ba7e1614a8f43447a1b0b015eda33545468781f57a529052eff4dc8425c9b5e845d2b0d1b442cda40a46992f69a42e532513e8596b1367f42c1fd365c8e60a2465ca7c2951e46a8ca194b0512f87c2e5319)
(br 76
(cert 8 8 15 0x10d1014e91a11a4dbfe1a890699ddfe34c8d3d880a42ff4da5422ea6b4d2322e5da133590893c14ff4244da13230675e93aa580848e0222e7b48d6289c9ca98690d12386ac52941429ad37fa46109919b69286c8409b91906b3014ac6c12940c9d0b3889ec26025285dc2c8b90b17693cd57a8291a96d6c1dd279aa1323048e4f3580880c9cd384cf452e169387fd160b0d448329216983ba8cf73f11a49ca33b90e894042784fc9ce62028d2a547234acbc3292a06d3b9c4653da0212938a5c103299fa549b7392b85894a170904dc25179faaf5109b9ac064725)
(cert 9 9 18 0x2acce294875b1da262e733a062195c8c836bfd365892abb0812c61a27602528ed294908e2274a580a249519df4125728086d0ed1fce280a6cb12acf63fc7139ced11aab44931030c85728ca025d1242764e9099d4a7520a082d953d8ba523fc0e7f51e72a5882cad7612f9c8c3210ff94a749507d9ea7da621c21d55b0ae53d9a92f51e325f29a8ba970f17a9a85d26a9d2acf6163594a42fd3b3598931262bd2c40e32f4d5625ea5c1fe6a2527f36a05ce5dd471298ccbc95c3e1725157809622073f25c162a892f29415fe276710731c66240a54b976cae1a20a40c34b14c482a6b018b93520291a6220dd448e0a9ad262612382a753d3b482a767fa26404a54f5298bb4cb109bbfe1a80a6c5caab359093f1949fa46ed20291a7f058c88cc850110d564a590bb491ac41dca94e47376880a32755294d91e2c8683b6c3191033a9db310ed988e76d3889b14a82a266e03ba254b05809434a95c9aa521d51926a919c4512470182963498d851ced86a334b2ecb12962575752e8e5dc240ed8caeeaeb7c849aa4269a3221b21585da08148632ed53551232808a5c04edadcd7165890411380cd51a9484654a91c04d34d5510a1c8d35adade718284a63243435350949c61b3114b86a33217696349034e0b2148d13424262ed86a273f086a0ad39f83b67f0d5490eb611a892548f23223c957697d775f9789d04dc352eb107213a9195d02989632912304e9ecae814c65258c5e4aa3)))
(br 129
(br 135
(cert 8 8 12 0x8ec342c49726e3b3f0389a71d25ed64da2f311179f848e1b594a886c8d3f4da644c8a6a9442d2a80a651e20b6142c32a1a87125859fe8f4d88121c2927b93a5431a24195190b91f6d63b3d8654dc7c2e64a1194094cff2e6ae2550547c2d2e11d8c9325291a7b11995a164a9053883ea94994da3d16c10bf9b84ac9ba6c9d2a1363d91f594c5352fe0242c23e16bda6d6112e2f5368eac49f89bcac6d26e9a952fe4a25e3311)
(br 146
(cert 9 8 16 0x7b0d3a08711be5213598a02715e8254967f1ed629d02c28b1ad7e716793534e629f089cd5ce8c8b9283274663a031d65629585a5c4a83eaf410f4f4ad2ab14052e0919f48f5ea7c951ee2ee91098093a08cb3d3525d03614c65209aa5c7b1e572810719aaf7314663a39c9758a8c0dab94084aa3c21ab923a79a59d23a52e589594ad3e1615f4dce69f13785a3a9793825e527d13ebd07d5193e818cb041e48b4f92e23b3546546232a324651a7c3a64e8e8e985952973e84de4e69d6d0b0c19aa8cb117a1c63a368949c4fa9747899d341ecee13758a134d36860cde672704b9834f1f8a6cdd1f0b4ac4442e1a21c8ea170d319a626a69c4d011179a9ce88a6eb138836b4d372b31742dd22234d12388b3c11138d34ee329b41594ae163b2a69b0d4aa646088daf4c12c413f1b36a66462369925c8f3066a0b147a5cee25cb126a5e90d58a3c997389182e34ca92fce2b10e225c9aa3d625ecc423d7a4cb063a0f70d1f51d23c1c4c13eaf42991e2f55948d820479b67e93b4d233da66229b)
(br 136
(cert 9 8 17 0xbf23ccf17e8ca6cb10fa98aa44f94a21c9fab85fa7ce226ae9435195191928c4697a8904d5d2bd44a951e60cdc069af51e891f54a112e954a331309bcc5395749bcd57a86c0433d615183eb0489859369521a27c74a951e14b3714d9ba1b231377492b2b859534363211232af66a2953b48c9f87911ea526e8208f52a24819aaf41ce6f4d0fa4d9123892a51c37164107b9388f4d4a51edd217e9b27c4f894ced3731052a249b1c63617c3a5128b1167947cdc295022629b29513015e82a46993a16950a334a245192a8186867a7c9b43428aa574a1a918e260cdc4d9d252c0434902953e95c4a810cca970659a8e285a249b5e891a267b25c9ba6a8946847ba51357423e27350892aa360212f2b48c11f1b44a8a26e94d9e470b13633c9b5341fd3669ac891ced0b03f9ed3645a2c9e1a99052d557a047cde2ebd9a849e9e8f2244a4ff5647628cae9a17b2708f52cd60213671112899a658cd41c5374789bd9d2a44d366205da3d3b4b9bc09e3b3490546a6c3dac423c2351e4cd666f0b0f646840a3c7d1c53e58b4e1a6d0bf4fd3e26cff07fd754d748aeae1d34d4344da1b19039a251b3551874c2d0d17ce74d49ba0298d0413d1a27c9b5e82fa361b1947ccc9a8589c469c4e1a26c4ec8f54e8f13436331d)
(br 96
(cert 8 9 15 0x23f3f4dc93a162b2959ba273909ba351e3b9374122644ab3351174482ce5539a3c9793856e37594dcf423c7b93ae4469362272726c1375993cc49b9373d5ea1644d1711e858acc2eaf37116b99ac045261613785ce60a4c89b99e8d0ee4d8d23ee04b904d9f672a4a9a95c2c26e461bc9f398334ed2f2794c34898abc2c42edb2b49d131419acf57248c85ca47d044a5c9b46ce61a03ad651744cd50d98c7423d7a1bcb9b585c94b1d42ca32160c6b98ed0412e71a38de528519c59e4d91d85852cf6364ddd3293e885cd60226a8d11ea514a9f13727d0b4788ed2d3b51ce62f19)
(cert 9 7 17 0x2fd1d409630d040d0572296bdbfe621c5312c61a22f6d80aa40e31d98a0aa0838a5d6280a6ca0a2648d171238ba760294a0b35141a295d07127561b6cd53d8b826ea686dc5418ea0b19046a5e1611b4b1ecd30f72782a521320eb1f4652f053084dafc135374ba3c2951b1309c9ecda950a64144792a331464152b4a51e754b869136ff3d87b2fc9591c340754ba3e4e8f84dc7dfe0a31f85821cf6952fe4709588bd1a56d5142be3b4e4d2a2c348f91a86c24e223eb5d6ca50895e97286c8c9ba3e025053598822516992942254a5893517eff4a51946871404faa30318fe416c2a6cdd419a84494b35a581327faecdd3352d19458f609c9fe6ea585a3e2ee907b438b8af50d465521f49505eafe627101f51b4191a62534f86f17e989c50110138a241fe7e7f9ed3622c5ea2e5cc05354a4b14c5195291d2c4a54045054b26e3a809171ce91c750dbd96294aa45c8be5f99e4c5122c60a0e33128298ae63b351493e8814f6524493582c65461c47497f350e25eb4c26ca398b9c13a6dad8e793b1717040a8e6acf09d5c82754ab914ae9a0852ba56305052d057213fa59cf3534e631d0b137893a96b134c37cc63b0d4045293708b5299f398089b33e1b0b06f3e97e4a467d04a582a0233e171947826f179fa46e90b19ea54389414f51e1626d48d174a91305474147714089b9fc7b33c4a99f2358c3413d8ba26b667843b3c9ea549f21a9b91c05331b)))))
(br 128
(br 135
(cert 7 8 12 0x2ac4685faf5373133c9d95697082cb6c6a50ba4162227a964b9174941374150e662cf2d8dc46628f08d9fd331130b26eb22251b496124944f6b29522e45a259e2f54b49d2352a6405531a25324d889a6a4c92a8f26cfe07f9bc2c2168f33a1a9b939160fb0b23485a6c95266964bd0b21642d3626b13254caff11625b058592a8f4349e93d2260a9aae52ec1)
(br 133
(cert 9 7 15 0x1d4871169b254ab03ba353e0ea670a617a469ccd33b9369f369352ad132324621255a257a8882ae6b090653ea12bd24705a58889732f19c20b2f8697a5cc8e4e970bd3b84ecde3f91b1b4bc9711b5ec8ca62347d11a791553fd7a8933a941fe65a5a862127fd5e4608232d3c776794a4240ef2d4368acf4a84365e9726a3fa043a66aff23621b458fa6a96c442f5028d8951de22cf05da2d7a96a941d2977fa1b234487fc6c9f2948922d36990631dc9d3984cc45a61f52d137111d43bc16364588b234236bd435164d4415662e2968122d122acee99024b3593d3d1939a7d9e11989c44e910246a5461020d3e6a46a32495374b24a31889096cbe6a82a2277ad937274b890ba4a79363a49b3fc9c8b1174467333075938c218ce920cfe1b5171b52a3c112b9829352e62652837a6c8d47882cb414b3b3094f5651691ce43d52c9ca225e95948c8352d32738d93752c3fa949509531855c7767a790d104b944a5c4c97a4b8feae84d51e732e49729a7c4b93e9b9396f296338bd39a2d350bd4fc9e66c1)
(br 137
(cert 9 8 14 0x11ebb0895dba423d5654c6c9387fb064225c8d276621279ca5c9d266ba2367f34e7a0899ca3421a971714b93a7b2352d644f4755c896d7c6d5282e52ec128c9389728e33a12fc7222c46d1e45cdc48ca5a4a8c9e8b9225d223d4607196d5d27caa5c50c0ff2315a8e7293a74a211a6094634d378dce467abe4e4e937a9727ac8294ff44d6c7fb0448da64315b6991a182552951f4b161575fe48e1a4ec7d330511947eba1dc8faaf5150d195d94543455c8c6f11241cc5a607f4cbfc8f13ba9850d1e8b448ee8caec2ab3b50e6291b4e5a294d31a73117a1473169a868fce4466a6bb0bd4494a518a54caa636097a3d324b9c44c9764b8f60fe8f2ec5acf262678bf33d066f04c577534192f1f9392d1565d9a6870ff2648f96a9425aa369a8624e8f3795d8fcc444a3230a4ec199c4496a22b0a721518b8ef614f6ee25f2dada6209928c9d9cc7d2117e74c8c88cc5a627a8f4b47f88b93aaddb4654b547390a3b9ba6962ed2311e8bba53133c5d8bb296b64de631112ec1938894b5212753d296c125a46aecd30e97f869a35ce8882765ea3444e923d3d528a360d6e6735)
(cert 9 8 15 0x98c4425a3fa836f30959506722a682a24a55d841933391678897b316988298c98b4c28331559cc988988bc36b3d573909ba0ace8bd2e8613d52d04a1a832d03396d4a29622a314a9954c6d2f136468e2aa833826e729f3f8af438d89b09aaa3534daf444936a55d88da94102a926d4a1439cc14577509b25489236758288126c895295d4609ec6d12d34d49b25e2f53d9c9542d141276aa97a1b090772ed122253654a95322349b08fa6536544cfa5a8c26e731b60c8c22f3d485d2117a5ba66a0e9a2cde22112bb23445d1aa30ee4d8aacd50d84a66464dc13654dc5d2bd2b64482251aa3698458da9ba1c46623a474c6c4be5a136a32663e4f62f410bb5191611a52eb691ba62f3514396c454a04dba516bd086a8e6f1108d4d9173560ccc47e2228d119892513551ce4c149c1ae7212752a253249d83179d82872d4d65f110bb5189ab045489ea345c7d2708d9aa2227a46a8d1152844c46620ce8b28c8f60c5e6609d17e8d9a94a09d5291b179c89d928aeccd3743622a307f9de5e34d1f889594252a434ff4da6455cff5192e5cb0646e7))))
(br 127
(br 152
(cert 8 9 14 0x2fc8639d6ccf22c242d355936bb29617b4b475a646937390718e84d4e24adbce65c844cd4955d838a2552172589dad3055caddb0d4b41c51a588715c8469c51308d5f97d131d9c852ae4bf10495038cacd3a382965f54a6a8923d765c63f1d97a8c22733474be2553327e6e1a47fa083b9368d0a54789b5fa5e21a46ccd468969883146698f29b1464bc24ae84b4da8d2c46e4f85b25a6d3d91b5bc8933d4695a189728c8994a519066b11096916bb9984d9c4ab534536674127e99cde8626f3f9a93d12327cfe4daf4a0a6646d1fa58a5c8d2e8d8482ee3723534136414185d88f4b9fc712ac296308e36d8da6d123caf642e90b9a1823546894ac71b6851cd49688d99a5622748971134ba97351c45e94a9b2c6422c46787157e52448d28d4461ac1)
(br 134
(cert 8 7 16 0x45d1f1ec9f858c75295496f69c4c4a5055a59ea684a4bbb1b0690d36960e258aa49b183a5d467f2b067a8a424dd9e69ccc0e72304fae4ea4cca447c7da5937053893358448e9a999082347ba5a0b2b4a404d9d4f697a5c8ca34cc4ad529184dceb2b48d173f91a515614ad398284d9a65299cfd62e9113409627493212eb1038d2d2e12b2144a66160f71f2273369cbc25f0b44e5a7380b146cdea285caec6105ada25a62435111e51b4cb3937a8cae7e146890b169851aa59f2d1463a55b3399e28b510a3a8aa67f3799c441ed2e8788eac56104ba26729fd2c8b0b152d2351ccc4ac3c4dd1d3e91e257051ec51a731d4481633f8ea5d333bd7d1a0a3a5d448b43c56e96a6c8c0679ba8e72878c3334d847a2c94a7c4f8e7331fe16c1)
(cert 9 8 15 0x4844e6431322e4e49cc4d3790a8c297359089a93589a6f2151a5e84a0a99089b4e4229a99058c1533432a4206da67c7c8f2722433f69953138d847d3305424a997a5426b05486725d88e94b214d5438991d1059c9fc2a682a591d97a72812a23da7e4ba46714842467194a3a2ec4754a9ace52390c4c8e96134e1214d4f6a31d998d3908a5a9a287719ea471d05dc5d4b219c9332eca98dc7d4623689cd4536570b0a0d853596c14272a39993752d5f4154d95c7582b903ea349b8f84da5c1328d26e3f4b51935163232a3135d8a309558aec56e965da6b130af179c93d17e47c9b1c557a58834b47f56d3d9cd0c0da46a9562a094b60cd6361375d85a5c9fc44a560bbb7cb52baec4c5be97171234d672a58a1af45ece4e25dc6e7e12b4d626a6aec2f66a52c6c2ec4d5772d4dd1746e264b412b4d9bd444bd0e573f42c135b7d0c4d5773f4494d0a544aa66e06926d347da0cce2225d23133889b44b93626e654c84b9d68a4d52b085a257699cde22bd26604bcdce351097556df119a8bf04bafeda4d256828d08326d623c9133d84813e26bb22c27aa6a8c8f5dcac46e5a2ee6e4b4458bb96a3ca38985dc8c5d98e7b350772ed85a5a5629a89dbd234ad7a15b44e96bd3ec2c23d7a96851d342d5052d8f88b9ea6e42e9)))
(cert 9 8 16 0xc145a94a30bb3b891d255f51a4e25c7d15f9fa467727f2b1dc349584cc45122122ec899ac4420c772fac67eab04acb582b90a5d7d53be91b09aa4f114495f95a333f03f9b48d52b066e0a89a73f88a6a9928c44656218fe97304e22de8bcd45d84cc4551699473f3050e8f0de0fa9506d4fb4e46252939cc2134b479bd354b8949cc8f04794d3e2252b20d2e4dc9c20d1a27247c654a4492a22d371b60875234c121a4692a2f72746d826f10d4b8a2c34ab4d8a6d0d2b23041c9d1b47a95625b4b924e95a3c47ac44da5608b41af636c114a2e63e8c92b2e53793a5e830b2fc132a0a43432e8de05751932c10c12e893b047b37a547d9e81fd4b41485131a64d4738d89789a8c25c478eea5564fe0fe4ba949593a6ac15c834ede679bca304c9ed13be84fcdb5b44da6145adc9ea31186b9c1733143646699194fd2b11938ac2bb4ccd38989d2fa3ac9c12a8d34d275593b1307b4bc9fa971333d76a38da1e59cb3a4689d0c146737392e898880e33f73a548926c55c650f086a249589858a5424ea5a0a26b90979ee9a3699e89a1f0d223198da3c34c254e71b4463e1734911e9746cb144626a382886c84a511352826d12615fe1a4ac4616ed)))))
(br 96
(br 79
(cert 9 10 16 0x3c92ab911a4d92a479728682966e8f26c26c8945a0d7b1b11d5c9065b4b92897a2f4e64b8b6cd63e86c9c46d3908da0cfe48cb4972ea1a4449904d26c898d84d47a34c712763a5d7a1e40f2c729f392789124f1f09b5b636831e65a1a57b0501a5063c97572972354b01011b8fa6d4a5cba4d182bf42558e0e963a257a22e8da25468681c50129e8646d2c6f077a18daa9a4246a6a54c4b4dafd4d4df1f23611b51a24d126d1a0ff1b3cc8e0a095226a31f23e5c9c42e5120ea8914e470b4bbfc4a8e92949524902398476969aa254604f479c4e9294a30479033551a26322253d3f49b1724ddfe9ea471f0fd1ad7245e4688891a7f4b49937191417f8e62266e1c4892531d8c89ba368f2561a8d12a46d0b11239dbc458a31f026e373b53a6f3d748a724423ce29322632071429461a6f82810d4663a5b51a04730f23b9054aae52f03068bf47f56e3646d4391849c650d0a754c52a16429cc6c518a32e4fe5e88549c8e7e06f5c9fc97434c72365c8b94889e46d7b230de29c56d4f393994a7ea075f9392111e5e94eaca366f1434064e94a7212f2d4e64214e9b8da949ca36a1c8e6e29c918a73791b271729729448c564ca8e5e46c6d31c4957a7109e94b613445a08931c6c8f6392118c7142c9c103414a8ee94bf4224b93a8852257a52c64538538a77e97ac7aca465292620a53b1c52a14fe8307f15932232d14054a28e4d5ea362e29698a731b2460fe8d1b6364bc141124aa34ea236ea2bc541a33948e1a80a42132a38bd441153c9fe369b7f83c906b91c49517289044cb4ea408da1369548440936530d64aa3d4a48d25225015eb1c4b4ea083a69d60a0e663c057a06d35a3c80972909fc9525d2f52c9e16fb)
(br 81
(br 125
(cert 8 8 13 0x7e9949724c434e268a04435fe535fa3fa645883ccb5362045d4b6324140ee9573c6d2944c46d294052a47c5dfaa5086bfc86a6cfd0fd8b9fe81d053209b8aa027911b7e8fee708f7e8fe4f501464f317529f482a5a588329f4592c44a4fb513f87f28e91a5e24d1796ca5058c88cca4479e440e52253254062e0e28f4652f8db9c52c15fa750bba19fa22705688b0a964d8faff48cfd86852aec7f8c852a3c124459f9627f31c23d138c897c8e1a15af84da54d15642550d279ce8c9a3292c541a482532382b44236ff8284dd3673010fe8289557e4628a89091d44d63fc14b11393e92b297fc35328d)
(cert 9 8 16 0x7ea2dfe07f5ccdcfd2388cc76462ea9412afd74a0240cfd8c9d423cea4aa1a4452f5ec5ca0a889025d435fa07f4cc148691e63c46020fb1d4449907d8ea23510b1749d43c9d24a8fd474ea86c141c47f3e92a0997e8e27d254be4850112a5d0e2893a84769743257353f60b130b62574b8f99e9a8773f83e9a4828b15361a8ed4537237f84363a9aa3e4751f7fa6c17274bf48ea6d4a3ac142be43c7c8f4088fae5794dd4a828ca1131d1f4eb1981a5c4484f2560a3e92d8081318ebfe46899348d87b46e261ed2323e91aee0220a8ec6dff433f88ea06828cab9494224bb010baa59a8aea3a594d49ba941cca5888eb01023e6ea58ec1632141929019ab3c53e6292cfd471199491d5348b47a7e33c8f8b91d7f852ce7171ac774fc8b8fccc4657214b194062e948a5204475355ca52a3d3e3f3b129a49720999cd03614f57b928a55853d9883aa227d294bb8cc6dfae714b479150978691f4baf88ca3e3a25c7323c47c65ce48c8991f4d9120713ecac4e53644c1457d1f4e5333ec8e3ae939c1c63a88846cc6897388991cc494a222548b0e24492b1326e0a998a8a249b049a5e9626c7f52e7e99ba52f91c35fe3a44ac150d0952ea1a13295828c74448f8cc4c5248f8c92ae77e89b46d1d14b1f44c4d63e44d374790ee9049d7e524da3e245321c48fa249b8ec34475a211d9aa24953f662e711d3890da484bc7e6e1d30d1178fb46be1c4899a8456b35f4ac8c8b902225371c4814781745f8ea6e439f63e11f8e9c53706b4166e38a3d37198184dbfc3891335047e0b0d23e2560a9acde264dc9b8da0647c3fc9e9b2249591a6443845bfc22e3e870ea8f7391f0e745d1f358ccce028d))
(br 88
(cert 9 8 15 0x4dc3c1267385bece7117989170834de4f3d52463c2cba2947726c46d378ba533146896c2c24731149dc9b9085d21646937151b44d84d9244dccd1a11a36d0e2226e43317f80da8da6c9c0aa614c51b154953d8186f1060e6fb3798c498af9bdf69b0de8d929739fe0a9504ac9b46cb52e03ac2d2a8d4960607f936bf2d0d2bd085a3d0a42ceb1d071a9a564b66e0a79e9b4bd8184ad1f1d859bc40e567f98e32aea27296a54da488859351326d6d8ea341b4bd2345e996c218f4b46cbb3b81951a5ed848fa6e169ea0e0ae91454a8971228d4994b1069b254a8c8c107273692a938589b24685826339afa932d4aa5c88a520718ea3c9b8291d4be468d7fa1e24c9509b5392a910e28592a9713b38813e9a7119646126919c4653da36127394792a26c9587a3606082a3c93429a40df055248d5869a09bb09b549236529101ccee12f3986e774aa352d8bcc5f70d)
(br 83
(br 125
(cert 9 8 15 0x13b37dbc638c73c8853286524ca547886b1c23d8f732b34b4ac639fa9ccecdf5f0639012e54b5f3f86713663832b1d2b4ee4f5f46c2257a8f37cdc2f5125c886a6443519af9fc18e7f9ed64ba0f2410f2b926d195289749cfc7ea32294fd5d8791bc3c8de73112979385297e372f05d82a364084feb22964289aa305404fe414253674952b3d4bc3fa5f2b7ea2a2372f06f24d0a1654b05097a057a4ec1e51ebd3e9734104baf50248ca632e710d4ca0a253134ae7246c979052f6268dc0515a184ca0b0d0a51e4c7a5a0b1527e9bc84328c70c30f224f282c6d36ff1265e94a27f032eca2038a54ba2b2895ea527b105114962e8979cd057e9fe9903daf6264a52a81328409952b2244957a7112b5281ce8e992049e82bf452880a6471329319587f2f5132725aa388127847a4e0b193c823d4b010992e88f1e502651220ce8f52847af527190bd87a250717)
(br 130
(cert 9 7 14 0x52ae40f6b99f822573174fd771f28625f3d2a32d09ba6c343fae602949fb0f31c3f8c618ea5132bb04c98ef27b1323da143d9c52e05952ae52931c2257a289c412f4b5293245c8f5dcdc225768741868bfd0f12d7f8b649d762158e25ec743cbbd39743688cc757a893cc4c9fa5e7f84494b197388fb9cff1c41ec73a58de73bf42eca573cd452c64be23e3f67e5d07f31e3e9fa0d2f26a8fa7e0895ec64fd18d76e745e76444ff3f5174d447dfa14b3f4d8ff23efd2458e9ad2c50d133f9fe8587c6c5c89f91e850b6a5246322264a63efd26e87a3f27112529faba8a523cfd8ec64f20f2a51355e9fb7524e7ea643c90a3897b1d4b817e7b1b1276791ba7c644894a244a22549abf471b7c7c498334ee4e4dc34df0311f8d9fe3893f4a5fa12688a16324643c8fd4c8e6e724c2ec9b81a5c10b19099398bd449e41fc4a9c4453d995ce40d2e1fb033fcde5f119448933454a0bbaf9743ca652a33b38a0d648926e505fa52959244a596b441fe7a969fab92530d87838b1cb90164fe52a157294b9c244de139466d70d232accdcca0f2a55cc0e772b)
(cert 9 8 15 0x1435445d886de51d1c5fa949d21c49faec7b139256a32b7fc4c4b93f44c10b6744d1d8dd0cfe0c681294aaaf66a2f42e62e7f1c60211132a2491112409c60623e8baec5c91f0308105ec95018192e79a594c10e80a549988a525e92928246c7f23c9495409941e4998ba4a267178fcf4205723884cc6d4145d114a52a27f1b0f3179e84a6965dae51145c255768bc6e5f2b7eb9c2769788852aedce11e8114ba3a5c28aa5c8c445d92e2967ae77ea1a13638c753d11e16e3a5da53130f68da2e04098e7ebb19e7eced1b9eb9ce981c642e4713c86345c8bcacfe2558e0b95296c12b1b2e54a16c9b5349589f176387a792469644c27663cbd13228e279938951744f4bb1918f1f4345c92f88a532b0bb134b852cd4b94ec7393b1fb1b5293b0797ec6d331712f9d91e6384dd663711808205367ed641eea621dfa939371d33d291292dc5c10a7153499358b92db9c2561a17294bf5351c5ce2525c91e869ec9b8e8fd88a5e0645409930dbc8a2d85ecc529a5bf471063d2c8e0618091c7f4c91240a6c5297a22642c6cfe95b9c09b3ccc6963f44d5fa47529b59ee262f5214344a5213ca26532544a5fa889325ea1a3995a5dff0f)))
(br 82
(br 125
(cert 9 7 16 0x8f3e92e63204504fa2d12ec706d82882ae4d12ea141e43c9dd2a40d29828479de0218e77237051f44b89547c06868d0ea46c8da7f418aa7611e899fe420ea8f12e1b47547b4437863a369ca3c979b8c790a5458437cb4bab982824c8d3e9062e50a639fd2f0429fd0646a3e2f2703cc6c4a8ee63c56961e40f2958d82ed2a79a6a5a5edb6421154b58e7f0fe3691a23657419219bb443f9069dc060a9b05f2e60a47a5e87a2616d292e4a6c062efd0535153c91a1d3f6561fd36242ff4ed6743c369064ba3c8ba4c4ba2e7ed3c24cfe4e47f2ecde4b56d3f41e52d909fb494bcad720b9959bd17234255392351ec712d8ac3da21f443d1ed126c535727f94d3fe9e6885ec9c9753d1e21f2d4ed372112f5d98e242c72fa768bce6030b09718cfa1233d23446d8e4691ed12e60a4091b23c5164297c2c3cc5c31c8f358bad125e408c6b9a083cc5d230b982d8ca7a5e87c2e5319)
(br 129
(cert 7 6 14 0x2724dcdc23e9b8d849a6dfe47a545c9191bd1e2d8b94650511b154de80a55fae7077175fa31895a16ff085a54ab294982561eff205367903bae4812d89585867c4ce9047d7cfd4750b5c9a30543c2ea1e953191d13982a3c3a60a87bfd369708b3e92a04dd370544c76d109317c791f8f624a549488ec4da28f9d27d7f8e9232749f43da550243d050974aa0a3111774a0a4ace51e8d)
(br 126
(cert 8 8 16 0x10717444e70a5a27497f98e4accf2569ea62bdc6c47c5d017392d22294cc51f040ceeb21e62ea0a533d252061468be624ba169ecac31e6228218cc5fe94a1620c7f8fc97a7a6e1e4a52b23d1382a5412b137f889cae1625f1d4ec47c6c4d603177384d602a48a74f4c5132369da2f3d25a94a6b2b878971e43ccad3d82ae4505298583bc4d2b5ca7a8093d4a51f445130a695ae423e23018791722f0146d1d47d11739f423f438d9764b91b45c29e535c94f8dd0c254de4bcac4ba3e164d6269eba45062e8e8639721729325c8e7d97a7a1498d9f4b94f5ce829d22e48105ccbd5f2daf37b0c7444fa1734b419762719)
(cert 9 8 17 0x834648dbdb44235a28f043e7a932e84b846e7b1d9597412f2d8fc8410a772ece4fe2768dcf632b91161fc25e9e95c9c49e571d5c81d52e52e6f274651e13647a0c505a2a1c7445e6e26d168d8d893a0c47c951dd171b216b917a8e91a8f89ba41e52e738a1d05138a82471d9789ba6c9582a3446e0a739051f61e6f137829113e89b4163a970a220ac709582a529ca2d1a18e90c7433d1a7d11146a552f131ce4151a3ea1611b054d91d2469b1fd2f1f68889a5c416364850524297144799592b46c545432da429725279899fc14c4be432b4bc2d7246c4ae160ea7d2e49b8ea5c4b89197a8ea5c6f46cfe46c8f255394689c9b5370574896a674309b879cf15484505ce09587c451ad104752f13484899e4feb923a46ba662ff097898b2a3e1e1771112e13596ae5770539c079b59ee870f01b4eeb95d98f2311345e7aa7850e2f1525e1f3b0d19b9fe87c6cfe17683176971571ec6b0f68f4dcfee71054f4f622e7f9dc3e4e4d52d12d299e4b6a5a0da4724c4b5728323da2a781fe9e8f5ec144b4fa418611f51e167a6ae48fa7a5e1646c22e5a79034d458e9703cb1c8f968bd4b53582c2c48dfe4787d23d052552e25a951f412a4f368fac73c9070f4d8639070b39c23e8323d223cc145e923352aa4b847c4cfa3c88f4bc911e65b118c8268f29b09726da2184972ed2a3b1f446c979c8256ca6313d17878d152ca222a7d34a3d1b01))))
(cert 0 2 0 0))))))
(br 125
(br 76
(br 146
(cert 7 8 10 0x34c9528f294d43295658a1a146772569a7b4ac13a93254a39629cca5419f886bf42065221b2b589c43f6525e9f52ee71565882a61e4fd850604beb761a5aa4bb3ec2c3f952085aad6295958a99e85dc2d3723)
(cert 9 8 18 0x15726cc77fc8d2d12322e91a96024ac152920a1ec2362f4d4ec58c165626c8d0ff3ea5e530d052b4e9a117b6a94fa1059f9fc14f4d5062e82b4cab4ea1b21082b45567397a0c79fa0ad110280a9cbd3d821e530d10e89c2cd14152e2172d216408506172d80a554afd071828710ff4151b494a8fa04a9fd36b1046aed1e3b9faab6897a04d672d17faacb112a7fc3c11b49368d345cab6890586cfcbd3d89ac145d8e651aac9f1fe3fe0a9a90155a7417689bfd359089ec5c4fd6e02bd4489e97420d0a0953e9fc4a8fa7517e8294b441750a8911743da69a8176831744c136833f8ac41a154b6881a27d535fe82a6c17696bfcfe538893462ed34ac8440bf423d3693939063d2d0f96a729b09da0aa5fe10fa1cdd3949c838bc054a2530509b80d0c106d117e0a84a1a14958c368e0b146a7a9508d58c34ff3f112404b13f92109b5da42d19a93d54bfc22556a38ae3fa7e471b0875d893a9cbb8685d886ab10e3bac5a21771342d271568f53423cda3e83bc14fd89a1ed12522533f058cfe529dc9cfd5a468d35ce162938294b0653aac569534ab2ee170d4b8484774b9464ab4428c6586a9c2cb054e5a249e1ab12f4f64153509a97d464baac8527c21a8127ce269880a128d55a741ce8184823612a727e02bd44842e261fe7790a5c7f9e4242973ba2f770d3519214152e42c9d25d1e25ca942ceed129c42976485a62edce8911e1265f5d89b97d469552816305214d68d2a425caba482352b4982885aee9abfd3780aec544536a2d14f60a84a1a54cfc86882a7ad19aa8f1b10d54825cee89255560fa971cc9e12a734fc9e472f))
(br 81
(br 146
(cert 8 7 14 0xfd2742fd3a3f47d0fe9d3da2a54869c341fc81c8d4158531afa7575091c34fdafaa4eb290ba868b94352d3a9214eac42ad3a4b82053abf0fe1f41f4e6869d5727b454979489ea1a12f86a3cea9745562e701eec3158c8e21618cc55022531907f9fa2b4158414e979fa2a912a28ad7c12f638c827e7e89ca451434e3493e88dbf52a0a2114692557255cfc1199fca4e34904ba468ea0c544a51b8c89fc4d0da888a8a3755251ba0c8d52256715891b44c95855c6469c35139f92b4665e7b0ab9caa248a3689a1a39c8d3aed)
(br 151
(cert 9 8 19 0x46a95514784494b3f4f839bf469a26ff0fd80a9521b79ac55d3f89876a533f3f61b4702f93a7b2e88913c86a62a94689ec3489043ae4a99fc6443c85da0719f9a70d58a9c3b63211b0507543c3448ced54c64a1c8486a32466528b9c67e7e8486867ea5ca723edebb10d699190755ca1d3d2428ca2486a432376889a428bb4d014d452e729fa5218d771912a5c91efd52869c352345ced5888494f354347e956a394e21afd466525d884a5d624fcbb52b9c295137ea4286824553132ee32edc59049f9fa252714dc23d4a5a6ce052ae60a7f98ef6d307f94ad382a0254d5c2ec2c4eaa8bfc3b93aa58285dc142c5732d768499a258834ede91544b13aa77051054eca258bb6d33f89a5609ea960a76da42767a17351345da39e821270d94cfe3211a69c247fa6a3fc4b6269ecd5123449baed4b0511a3a84f66b0544962988772ed4ae78d8214979fc1498886a4ced0ceff08f769e52e13aed15b82a94b19cb4c768ed9fc6642414556a284cd4a9157190a95d90d2ee3235905162a9466f608582d44bba1cfc405528c9771b91d248689aa354e49827f298ca74b12e5212969fc35da4fd2113f8ca42e71199f9134f66a90810ad36893eb949c142e53d9c8b94fe32a2886a329d908954c626ed44809da897c6749889ae66b3f1dc338ee1fb9c4d67e1633d49886a4c731f85f5fc5cf61611ed391eb4c4f67e19d265dc5c173317ec4c2af655c8ed5da7a94c654a08d86a14a928abb05dd15dab2a6f5756e475f)
(br 156
(br 79
(cert 7 7 12 0xafa344655f46a9411b17528255a70d2433d94bfc405123b8fd5c8e30510e2bbb41135f4682f9f41f6be8d5288d1018ba52a57f87110152a260a224712e5db610fd4a8810531acfa409249752972c705f22a7fc8c957683ea260a242689f44c4be891dd4a8514a1569d8ca5a13ab934d4f236ffaa82e54b173b6db35)
(cert 9 9 17 0x8ccfc8a91969d1c27b479fc8d2b052c6da69a89fc342d8eed313b359484fe1aa955bfc34c5ca52ff86812aff69d3445e323fa069d0a28c9f54a236959130d485410d14a8a2539731509da95722469da1cab9fc65da4651508d86ac52911e4651a69a944563245562948b923d4ae70486df3f2145be7e9d2e96f2ec469fd4b051a64292b4e84d9a70d5895207f4eae490a027d52858a630d46bfc22b4d0539dcfc09da69ee1aff95bb426b637f8c5a527f9fc769518c9199e962bb51e7f2315dd420471698ed44c17cca8f68820ad386ac43da05724489b3fd3d4ac14451d172f995733f10d76a2e82846572ed4167e8913b76a2f31102a38196563fae53744e7e0b9329fc937fc8d3a0e280c1445696ed034a747182898c351b455da652ad2a03bd0cfe7e9442147f23cff5c9363fd154b5193b50544b4c465120c695a247747a9eab5295c82824d159fc3652235193f50d4848aca54d50490ab22bb0d455199dc1498a2a82d3e560b6ac489329569e8b69a4b9a6ad22e4b198c35fe274486da21e1a0b153945059ed3427b0d296528c93d466433f0a72e5022f93d9083eb450d4f7271511a14e8d4552158a9b318b9174a4ff1da242638b2711fd3a1fcfab9242484d1aa93f2ae7a98a555b9187d2353d046c55630d27a86c144c68627aa0c5da655c866f5f101455fe91923112919f490ae48c8c653642b0ae25ca960a05588953d8e519d9ff2b071455fe454bb3fd8e152ff51d3723768414f6d30ed4161a68a144d8b268a356248d054b448f1258d542362ab4db66b49))
(cert 9 9 15 0x8ca74288559748b95628a5367069a55fe5f9e89b40d194ea9439d1e86a127fac4486869aa32534ab0a991ca6ce4644fda28cca50d1a6a0a3321be8a7d050d14b613abb44d5da7f9210a790bb44f64335a684fd838ca42ed2c50e53cff65c90839bb6c268a7b35071a7a271994e2c4549b76a0a22ed305f47a2638b45623b4ff20669936405fe3f9ec8b890bfd358290521cab76a241c6322fcfe0fe5f4289bcd607234e88acc4769fe82c4c898892f88ba0ad316d0a46606d123255c044da554a57053e326995cbb52a6a20650d773f53d5b9185862b2d274908429fcbb3a89b10a8948d3b052a4262518aa4210ad31fd433c97625aa92ed56a50bb48d318092a5b50154a344b656a7ac5fe1129d07755a948d2c41f47b2251a0ff2152d9c0fe8c9ec9aa25721367b4e84ac548943552152771fd032068f529d5cf492269f894d2426347a4c4c1199dae67f0502e61b3f94b9d2e8b82153f829dabf046cba5f9fa2e226bf4fdda07f9f95d5f40ae42075f8ba369883ac1445da3652070d9fa74f627e409315ccace71314a9722b891828254ea8f4fdcf1b28e82c4c40a52206325c88d80c5d4afd))))
(br 126
(cert 9 10 18 0xed87a4551404d10858d84ac3d8e2565f8bf939a263a1e9539aac1da814aa1a5e8815ca9c20a76c651e435224e5a20b9b7c6c274bec75582057285234951fc0654660ac740c624a88540d029d538252917691a23502255565f9a29d094c5d22bd1ce21d564f92506594a6b51043c0d3ae75e853c3d1b76ae4db3f2a429e7e252a9027e522e9c53a13f295c5613eae41f57369a49060b93fb4420e5292a5e81083548fe53acb3f0a4ca52d2ad734d8792d464812442752fa48559ec5c90681b491e2605d97cfc4fe32274b993c25031524e8a5cbd0f0d7386d1d409397b45725e807d539c53a5ebb427d724ed06939fc644fc915c9a224f614ec4e0a20a7d534bd0814ac286659aa0a855c8eeab26c105545da715c89555a743b48797a262268321e4aca4ed38aa61697127a58bfaf9069ea5e0514ecba9713f27aa2cbef6a72ac4ee46264fc4a9722e66a6d14e5f12b1254e4fcbe3602e636bf1275ca368ccbd5613f8da328553af495067464ea5e821a713aca4bd2faa5cf31041b9e7a898c739cf6234e725c4d6270b478898f2534644bd138ca36465cf31119898f24fa057229c5b4bc479444113e2532fa3cfc20cd6812e416e2e1772f9c845d2f339ac40cb6859e683013e817e7b171dc4c6563b9749b07f8bce44b89125c32075809dd2b85a3d2aa5)
(br 141
(br 66
(cert 9 8 17 0x1179b9fc318be103174387f17d06d30c64191f27117868d3117415a6414de50d174c48732a567a3b50f4bc50d0d2fc148aa63179588bac5050b136a44895c8409c5192248d5ea9c1227b2257258821ae410c735c90644a445da54c64351aab087769fe21e463d844bfd1741422ed358a328720d72144256427b08d7f88376cc4815383dc35569d1315e9564860a4650513d8cc848ccc4ba0a776c6429ddb213c8794146d09090d1e53af56d1629d5c84e60b19105464fe3cc84fa11734d054650f9e9053e9741da83234feb168a941625ec554e233411444ac550e095769bc163155ea9c2967a46a1a7f095488e228a1c0debd5390d0918c8a2ed2f50e4352555906ea08d9abfced123869a2b11da954185e9d692a91125384a9a4891c4814e9766888909d338fa793454a204952fc3aa24a554a6c76890c1512558389db2546417e914863231e62895e844c5444bb5233fd5245da2090a0cfe53c640ff3734922d124282890d0e3234c4153d418ee7f688485052fcf4fa5d1056391913721449e54a9f)
(cert 9 8 15 0x46aac2e9fe087a0c6483769024d420512ed36844cc66d117464eabb5592a0e6750ed368f2c74fae40865d3180db0124a357614d8ba251922ec704acda8138c950f5393620a911a679076c9418d72754891a6d20a3c91545d8e81a253ebd1da7f88d9a820cc64da4449d2a469fcf60734d522631434a9fc8b87f17d2a8d24a9b8aac41353fac4a77f81fd62837685f9a6b902ecf54e8326c14e734e5fe075b7cbd1376cc4da20b2750c68b4d19075b284660a8493c6d289fc28e73a18a4cae4e22f033f87521a84b451a50d36b1079194416aec7388145da6d234953fa9cf61a687af41746f69c141cd7a288fe698c712d1aa7103698969f44a748b846c15179b81455353da62c53541ce42368e2356d82a6a20a8d4adce26a5892b1520a58a350339e2f373f841c5cd320a808319bcab404ea87cdd223123e83e90e0ad304860ad331f1e738418a219c142358eb115ce44171e73848c6501be86d11982b4c9b3ac9c1a6b92460a58c0d3aa5))
(cert 8 10 15 0x1b42170d368fa18e9f3aca412e89c64fa21b135597e31d3eed05ca5d0212b36a04e27390a0b94bbb556859a64d82458e8593669a53154c4206bf36c5d3ebd09386a624f82fca26d2570b39c9b5e88ca73571b443cda25e267f1214fd0d95a321399fa1da63fa9c42cda9f76a744f4e6107271cd2e9f8a68bf51e4e958a838aec7f4d6264fca4c9c4bcbc9b8685064f152124d89ea136f2e561454b0c3431a0e4e49e069773843e9b2b52c9b0a6855cb46576a5286cad2abf93715859350bf3f98e25a7f86a067b24e8583fcb61a5ec562eb1)))))
(br 133
(br 76
(cert 9 9 15 0x206d11a29f46aa47fac4bb10131d1a084c0636ff43d061cc68906bb10d7faa52aab11d21cbe2a50a11b4691f27e0ae924e4e95668977014194f05f3bba5252ecfa5101e64ad33e8d321c40d0e950d13ca6d624e819d1a9b5d8d146c24a86d649168c05566d176084c6d0d39a7cbb809394360625281039ba49568c95111a212a97c461a9aa4b2d041c768686a560ead12544dda28f5d87ea5636ff08f8d845ce69508d8ba3d76222951e41fe4f468aca56871b4851612d8da4688a549b54c0556058a550e4da348312a11641b460295936ab87b3c275525881fe93c8ceebd1d4a97480ef0574ac4435fe3f5d243562a9328a5a0625ea7c15d292ac486a751e2067fba467c0410313809d22028744ce9a5844603734ad0f21ce97eaa4bb3ea5c11b2343a0a13a919fe97978978888f7483b9164e89539b443986d458235ff4d46d0534d3b013a5560a282a025f5da24698d389a3634d1390a1e8e9068188e9f4908bb25c25c6a5d8eaac1f5a6fd04a535478eda70311e949272148b40da25586d3f52305748fd045c863622e725481b516779693ad11164ea240cecf5d92d3a63604595e3f1b8290587a0c829fa25ec7274246c74dc3cfa7910247827a0691d3c5dd05639027f99e919dcfa97808ff20a0cf3bc065a18e777e86136a2c7e9d236aec0da8b4788fc6cfed311b3a64240a2253c0ff1b4dc3cab02ae367796c8e027908d91e7f80843da32d222491277484069b1b8f9fcba49c968f288bfca9137013e82ad37013a4548fe777ea0d2aa5)
(br 71
(cert 9 8 17 0x48bb4e922206380d0e36081b695576cf040a54415171b769d20c6fd1492ec14205faed04598477135fa6d0c61a6fd408d2854b8ed40512b92344891622dd2889da08b80b4eb644d01080c2696e91d31112b74810cc6b9194e92e840ba4b99cbf52e10576ae62abd03cd0c1da829d31b45a071531d722ac245116991b014644191acf24a2ad2290a2244c557a9f18e20a405d297559769b04abb576489d20934285f46ba60a254156957697b2587895aec46842aec7337c15036780ff2d196563b8ab5da069523a8488d2122350d3a8be21a77a592a6f82ba420d0d76a0674c452eb11036984abb55613344c4d038c84586d4b97455234116ab0c7689a49196a540ee97968c725e33138083bac49b06d97a72d32722c572a2891898a5a5e6f27172949114a5271298a95953d2e1a25d46c166e115b69354551aa297b378cc0c4852e0bd4b91a48c9e0b01226243014bbfdd214182a451311340ae412ad34092224626e9022289e14ef2d4ba1ea7937017e8235a258853e2e8d3f88eb451648c143081b6724498d564e5062ac83096aacc28b40d224e58e3f91720d0f46c04d320a558419368ba591a0d397c15da11b3781846b44910d32366f0374c6636a50e2588b181a0267834a02b9202a57e8d32421bcd382a1eb9464cf2c411b4b49e0a2730520aed40e3258a96369d)
(br 66
(cert 9 8 16 0x12f39aa40ca9534506b12942456226ea52549b27cbb688a58cb1ca6853512a925c9f69a330d1432a61e8693e44a32ab14d16299c35a687bfc10d6892aa9296b24949558c0c2730d17a86a4c4a927093a1c75721273986a5d624f94a33c4b92ab111a69a455611aa92c42255220a9558c34a5058c35a624d1f2952eb98185ea1b030aac857a868b110395af4892f88ea94b13aa5c26f114854a1371d435214b8e6112a511297254675daadfee919e91962489765c8cf225560e2bd4d9191dca1a9246b4441474b12454a4e48329f3714ba0a73252546d1230d13e55897aa63213e4ab4d1986c5425552083355ea2413e419e53948632a57689b42414f3aa963a84859cee4fc7646ab13e84c7d0f7f84aac4a52762e4a52744faf54d9b9e452882af4a54f858a541b6b6298a34f43b4c45874a95368d81c6c3a49555976095c3c76a1a0aab5c84ec142752a86aad9e1fe7d2049113940ae54afd)
(br 116
(br 56
(cert 6 6 11 0x8b52cf24684a5053ea5d726992a68a7c40e228e911698978c97aa912a0da958291a077a5c750d172b588d298cf032064a84ac348d47483328a1a54e65cc152eb1)
(br 51
(cert 7 10 14 0x9723255a0a20acf3fc7f88b3fc9aaab445d84bbfe46829dc69a3719418464d3234b28b2061a6752351940a5cfa08b8192422e06813fd12206971068da0305464ab4da942048d5168214d449bda6086d3cfa44d9c99a366991b559de46093808973e9366f10e8c9fe0640c46d1a11b4111b2341936ab25dfe23a8d20c9b7eaa410d91a352610d49a34972944cd1b91bfd0643423646ff086c8dfe8349536b1)
(cert 9 8 16 0x20cff03081dc8cfa40a5ceeb934cd11220ee97246a0b45114a823884a428c8c75f4ba257a46aac17d764b82369b334aa365ca827e8afa5d1b22246c0d1d69855c451d2f4125328ee3ec057a88a3a9726a8aa22868b3b463a8d91844a349749632a92064b8449bc20d1682cdc975597295a322e4242b995912bb3fc5c844aad055d9fe07f97d568b998ae8625c202bb34cfd3792e2b254d0d1928282aec7925ceeab1f4242d34993e1e49092a774bae65e10182a0c3fd16ab09182bf4d31a22828b0591fda305a1c7444492266269dc8334d568d8da940ef094b88e97723086d252a975589701b52e3f46d2a5cb4e06b103f692a94693e4887f52840aac2ae1a82a2a36a44a504bd4abb37a4c3fe3a818f20fe79554918f234d9d510a0945021fc433c97d4a25ea50812c69a5e8f20b13f9dd4b2336a5d72246611153f83fe47293f52eb934cd105ea5c8d9182357a68c8d15819faa907f4f905247014a52123a36a04cf23aff4b8794a415e0268c148d46526a53e88ba4c2c5728fa3667a94ab172309a29f07f4f83eae45eaa52e6787f0974fae4812ad4b011720ab9231f69d854a54956fd01cd5d2e55976ff41841ce50325c3fc8e8c65f4baac9311a4b9112f48d80a3aa9244d108d818405567faecf234d22206491a6813fcfea54482532581a0297097a784b93f1f418a580c1452a4b192ad3653)))
(cert 6 8 11 0x10504ae0aedb0a749120489a5e172ed53501476961294ad25254061ea92ec4a64a80a0acf089a348355a0a095c3e5e89aa4bd4b8879f54a67)))))
(br 135
(br 76
(cert 9 8 18 0x21b3f04acad629311369a943466a4689ea561294a4226b494f448da31d4a62614e9786bfc25d524485ed4c8b27b1717b1367855a9689097449529ecee9a2a454912ab91c040cb294053a4ac869fecf4141ff2b4b60a8ba3e86cfd1d6890114e3fe7e09d9ed262680a1ad15581fed153a349b2ac1357fb46268090e9754825b3d73ddd4a1fe55c14cf27aa0a52a915222cd317899a5b01a6a952afd27e9482a48da0db5434d5fe1c60627ea7254a97e8fd8f9034ec2a52a82d344b48997a06cf18e4b95209e9b31d572380c44295a629696068c8512a54463e8992109fcf60a4f642d113d52956a1a9a952a434e4222c90a14a96893f4852b137fa1a1033d08fa9e96548ab47d9ed1435fa0ab4d912a5222679567308b529fe27b4d48e867ed2c1a2cf2ac5a8f93611655a551352aa6031b2821a31da5aba5482ae3ad12f44daa59e2532b4b846d524da9e4ad3452d361a64bb449b53d5323809624d488caccf25c4b89eb3d3f24dfa254cf93a6a7b21a3da6c34da28983697b1195a961e4244ca6d4dac44448b4baa60725)
(br 71
(cert 9 8 16 0x4be66bd45c45452cf6bd53886c556213a589c46882763271a59ec8b12e9b8e80d73f38d2e2f033b4252ff27eed4d505958458f6bd25705a5809e9d469026d05ec0d054b98e7b07f2353a5e90913138af6524a425ce22527176cfc25c795cd35032b539361165d1a62bad39fa624bae469827a448b214ba4bacabd55830a7b413b529135a8ae439cbb1911a73c040ff414acc412d48a55a64bc918ca021926225d2d25a4b54145e56912052a2071780d3425ee78084bbfd015c9229d52bf41bc8d11b172052995846a5d565f90520698a332b4cc9981371548cce02a7a5608b80b4d2b46512ab5e9011fa22e025d25680cdc49d6d9ba0305534959271292adfb311fb010fe1fa972365680d345e22d034ae6e9504feb289255da7fc854a14a969db8b4242551d2f60725133a19334d6073158c449ba027e8b929488c04b19888d20c3f572ab26c5388eae41c57a46a9c9b3682353a909741747f539366d7fcc41374867abd7697207f53936bd01fe3a84af663937fa244e89b90a222268982840ae5faa5428226de13a7b53b9cb1038d0d625e93a17aa77ea033139850d35388aa1018ba5e2363a9c4d95e971b)
(br 126
(br 82
(cert 7 7 12 0x2065b26cf29acf5130a78d936639ec35a022ad2e24cfe2029325d0611d02102419ad054584988ca02974c48f7b0d61273d466025d3d88c9848142ae411c4be7ea716d9f9468240ca727a8ec4c12f3b47626539ed02236a78881ed16815c83cc5cbb9771ec817399f41446027d026e4e6d6392209b36b1c9122c2054e9714b2444ba0657912387f20a88c7c2ad225c880ae45717cf4ba95)
(cert 9 8 18 0x12949ce32b4350110e27a869ee0642cfc0f67340c40cf25f9c41165f3890aff5ecc41267b1be3a2562e882975513d8deed1a5313893b4fda280a5c21ccf76a22131699750a4688d12d76a227127e38a04f612b4fd22970389f52e3dbb41e43ca4e7e0ed8c9ed294b90e815c8256927116767ad219e390679e52e39b44f619e8543bb468a020827b09fc9682d1404f220c8ea7e94a5c9da362452794b3e328126211b3fe3a7909e81c4d1f6788543a2e2627b28294a36cf1298ea5e3245e0249c8786a353a4a4cf4c49b11b888c721d0240c2765263cc48db3ce3191298c92e0f687a881e4ff4e9c662b90974089d43a27015ea9c2052e24497808cf0399e54e9709128689b459e98c9d3a08153a5d315c880af4b91315ca4498a744e89d20c8d3297e68835a45721052b99e4f105279a69d25c4fe0a4bae52a5d1364bd942622233195a54ae076a749518d2e275cf2b5384aa759e7313a5ae5669c34f6102bd20c731029509ec15224a8da4093139ae50d42aac959163f90e13368a350647572538bd13388b4451111689724a9cd0d428176229521c8b03fe66bd1a516bf3888d07592a028b1ac4688d2d8d64ec3291a5f96577459f4276268da9c989da8884ce63114a8fa1da88a2c2833347e229529c7d39aca86a1410f19979114a52a26680d949487f974ed444d20a31b1fcea8b2362387a28a1d7e716787d29c1cc4b53cac106b9202cf9da1c5c8204fa5d769313463b132fc2e92d2e4d244ccf29d023b52b0584bb1976a6b132fd3a3289311f5fa2649a2c7fa6c262ffa5a522fd1324d164ddc426d02873a83b4ff3aca5114a9c52ea9))
(cert 8 9 14 0x53869a55624dcf49d14e4ea83190a59e867cd44254e5d2942e642898f88989a1a109a1a5431d4a9a8b129682d1435db052a42754da08b91cc899a9360d144cd543848a52fcab9095226b3d47444c86261c454a2c288a93888a26e9a8907f5e9a64d91b092540a52797e58cd6ab2198bfc2f6760f21149b2ad7ebd294952c5fe04dd217fa96da8f9f4295174c5fe1ff3181a345b54a2c4a5a0bb5a212a1319bafd5258c0e4a22632156a0cad1b494214ba4091a25c8d55907432fc21e02818898282453622c914491b0146556bd046aae5a819434ac29e8695bfd036884d83c9b6530392ac41574376850eda7d1b5fe50e3e818952862249597962ff9885865a27d0c48d43559fe63d8c9192f4d11b3191b2f036a6e860f29b2265a95809778ca94f711))))
(br 129
(br 79
(cert 9 8 17 0x13d2e46d039c648951a7424e2788ccd5168f08f67898a833549eb71b8b84dba45cc5426ab98fbf5febd00e2cf4ec64a9519d22a48f56d1b3f4255faff3a4ea24a7914b67c6418d72232cf38a3ce95eca415dd251886b3c9b56c1035745937334284596f0fa5774aa49107338a320e75b4ce6e92a14929221e5128aa3d7a4ac44262712e847a252508ca7662715e8730ea8c9193ea8cfd17a7f9c5520be754e4892751b24a8da3c1c662fd5cc742d8911fe0e2738d87fa23317ea14444ff4d9168f119388448f519888898ba1c22eae47a36795e9d24a84c63a712244c49b2635b5fc4404dca6812b9f6223aba49954822f1544c6d1102067aa74de3615d8c9f46d88ba447a554ad31d2223314291e2233722f014c4445312f912e9215521c48da253a4a91d21c952fd172142563e86a3a8bbf426ea526636e903eaa48f1cc6d265d2266022161b11698a904eafe028e9358da22a32144ee6e8da1a7f89ac6d293fd7a0da813fd4ae99182f48f6794a8bbf433ce2889168d952bf03f4be6b389128d88da244ce233754840a3e891f54aa30738882151e51528e222ebee98ca3426b1b23c8d844c6cff3f237235e846a3c8d8f20db112451b4f5288a91b15c37a3c7705b8bd754a4ca4456e37419e89194a2fd7357172a5a8c12a915299efd1722e4e9a084eafc2257e8b0ea5326d231b8f8fd1114488fa24cfc5c6d5708b67a2a8f2367eae451888a24185119b9f63629c46cdd1b47972a5046d5ce2122a57e87e922a50e2cf48e369d8c8465231b2e61b05047dfa53129474893a972828b91dc7552a8c0e2b90b98ca1b3f51851c466f3b2d91697)
(br 76
(cert 9 8 16 0x1ff51152428894d8712755f94c35374041532986a6695a3afd13795a4e14e3e88b4b92aa92564d89125d1ab186889c9e0311095c451d67911435fa09b33d630d14b1393c6c47a220e2b10a74ebf453962516791111d505facf17c344ba79162539467e0fd4fcf6a72ecb1163274bc9446c24b1da7a6c9558824b1b7ec5c565a292c445469e11a1b175a2328fb1d53824b1b254fe1d292a6c959fac4f61138ea9c4dcff89a031121214e9d14e399fc2ea3e3a8f93f88c941f46523e7ee94b911047cdd1388a52e9117a0a554a26b17028ba54a13722dd2a547c44ff42512d30f234d491faff24d116886534c111a8a44ca38c344f7028eb44328fe34a12955893a1d2d323d394349d1111e48fb4d6217c4ea3495b9d4f4d3d87484451b45475a2a72751211ee9095bf47b7f94588b4411f27688ca47c388fe8f2eca774ac49d088b451a9a9faa34b8971a646cff0ff8dcf656236d18f814ed38db44e9254334d029dd3273c9a21a23fa3d2f372754b051524688fa36029aa5273a0a29aa942409194c356254a347908d9aa7a94c5c21248a34975883c95d4b0574895a9f3711a4a89da5c8d54c3467c0411ab1404958682baee6f270e74ae1b7b26ed3888d12f469cf4ff0a9679a7010469fe4f0d8d89b03ca6c7f23a3c8ca7b14562d32a411125aa4bb3ea5e4b23)
(br 82
(br 136
(cert 8 7 14 0x4669e6f16c4c5199f99e45b9c4d94ed320a6889fd55413a656a794d39c26da74119f239887ecfe32491a60a94ac6c44b4e6295a0a046a26273574bfc3a5a67f8a296968b4e2654c29f17a2b9e0229c97117ae91a5eba4cf09746ef2a38ca04898bd4149308b33bfcde4b8e746c4a9262f92769cc42362f01a68e746c19efd4a893d35a73124f0112b25dd319b1a3c0dad169898a5646226d39cca44d4959888f74828d1ee73a66613551cc5013a434d168f2e94f254175a64692e4acd182a3c49d62853682c5a64db449514f3fdd25185be834d45d1e0e9479624db449536845b451999a341fd464792711ed3748bbd3e327db685148b3cba48f036ba5027fa5c3f8fa47b4d7b37)
(cert 9 7 16 0x98c744ec0423e2e8ea6f19163051057f99e1133baa48f11991a628e9fca226e891f4ff0813450135a3d1ae712a08fbcc651573a5217dfe2c60a152b91a31341447d7247c65318ea5c44822d72671ed2969846a2f1f09b25c8d8fa4645d1e26ca394b441a691a148f053a6dfe6d9e89bce445e72ff4a52346ac406d37cd44d54e8d7f822a5d3798c7f34d1e9182826f3d2e9128f0449ec468f6a728d0228d1f178ca02e902d9e66226b4f24e9acf62e03ccf50208f368f25198ae447d132093647a5429cb99eba5a6094aa33d8fa2691047d4f3d4a522e92e60a146184a72068239e027d3a4404b1a2681414fa7491708189a027d3a51f5314b8b85b545312763a82ae5298cbf42325d4589b9f50a21537308a30ba4ea24a748a465888f26ee91842251622d0a47b442751e4d92ab10fd479123f94f53a44de20ad123cfd093c15a24a9fa6f0fda09e426ab9b89a293c4c9a82da6aa31e63a0ffa0a55fa93cc45553d8283c9fd467e844a26a36782760a6f47c65ce26e950e93188ba24b92d93a20a3e912853a4dea708f96da23c902989fa4a84a9f4b174a6c2333123248c14d14e8954666e8f698fd11e53ba4950919fdd24acc44add2b12528cb443f5ce1fa749f495a08955882563f4d12afd12b157f84db45014e8689129d58c73cdd1f49105749fa68a026d11e918bda56a34151368c751b1b))
(br 78
(cert 9 8 16 0x2571967a4ce305020c659e8e912811594ee1a21a40a163a9191d4da6a48e024d4a3cec2da8ecee26cf23b238cb9c4045a09b86b9c1c59e44903198e886d1e62465354a50547412b45c64e2cf20240a24448e3315f81371d82c35628d0a0bfd7e086a32670df1f45d16bf2559e0eabf39c2628cc757e899fe1f5ce674b8bd4140d3499ed7a3482573b3daf52268cfc29e932da49c6423e3a08b89afc93aabfd7b315c88d45d1d0712063a8bb4c89847d1c8ec4d1a1138ea5c3cb3d03190de2e91a33d22a0c154e113475febf067468752328b89c9a4758fa1a8b5fb3c4748139d1a82848c15727b51bf413f5397f175e85397ecf4351f0bf67c5e5208b25da298afc205ce899a6a7262b98e93502e8f27b4c5a71d25c0da2eaf4f6e709b33e3a8b886a6ccf73ac40e34d33dcea74787f33ca704a9d4a73f99e7b212116cf4649b4d447c5f919d65215f8c99f2317e3abf51c9415598a6acf5f811a8296d9e6f1cd4e5c936262b90a79febf678da8b26c1be0aa73393122c204957387d82a9cf60ca44b9c22c4aa4b415559e1419fc95ce075a4a560afd0cf4484dcfccf9282059e989c482a257e46cd49a88fafd4794855d9ebf091d5d9e9f84dc8ceb29094d5d9e9fa35ce4e45fcfc17ecf48cd52382c65465047fa3a8d0955884aac49b69a321f481345ce7b0be439461f495a08fdaa892c250d475ce1629582b3c2c57220ad34a8fa17f35235464dc8c037a2d7ebd989a2894293534caa91207b82974ff69a6f3f0feaa8ff475120f6ff69a33310e20a25f828d3404d11ed1aa7098b3cea059679d4e24d8869a2cf2251aa30504fe4b73a0a46a6a3dac51f1b)
(br 88
(cert 9 8 18 0x73a0a06f98a0b3b68882c3522a72ec282e78a83fa9d0d0ca17f49829b4439eda620aa793a544d84f4f6549377d868246524dc351a09b4baf412f29469370d5f89707f2549312aa69bcf624c48a8a0ce9ba49d4954bc3413fb5b4c9b488b6a469225672136269dc731ec488d61269db4d4e3ba167a04d4892ab6c369a6d05cc8d26bd1134994e429414d44d656ff14e4bcde12123a8aba2365f9363fcf63fc9b491dc34730da6548a360a29c36a5493126bf14e9989aa0a8adb465254da1fe89a4ca73da362ee926e20a6d0829b6768d68812298a35ce82a9ccf082a9e769786809393c161a3feae3f21a93c6d2a22a0714d9fda621a4360aa72549b469b42f50a17653214acb4cda977487fcad3f126538ff4dc34d113f498714941b67f0d4db4c25525b3a56126954952b3fc8cf71105313ca71dcfe318a7033e1a5b53aa53526ab973803fc9505bec352e9b3a8f21295261b3946c32a1a8fa3b054d423b853883ac15d2889113fc4351f279ff233da6d1aa307f9d53646d9e2888ec951111d3a85e3fa6d2e17a9b14452e2e938888e27f959278db3c26d414d64a88a5dce089c751b0d09bcfd1310d3acad350df274b8758aba425535679363dc6c49c855d61a46c460a8f)
(br 84
(cert 9 8 17 0x2229503fd7b5745afc8d9114a8254e71b0aacc5358d8d68b5fb3c11f7f9d57e43840ca5110f4a6971331d5ce1417fafc8746846b9c236364654f54cff24a8ca1b3345afd9e2231312b8e99ebf3fc4f676e74b99c8da1a2f4d32328a8ff99abe8d8b84dd128b08d9ccff98915224fa14e2d21a7d29a340715ea6d7e570879f9fe0e68d157465128aa2c4657a9b5fcce22e919e33cfa2888ac74928e288b3d020591c59e449371d0fd488bf293a827288c75027d23a7521a88a3a1a52a474eacf0a09663a7e945ce494929fa098a76e786a32fd3aca494a569d81ce52a2c640fe9ba994126e3f253ac7440c452e4751355423ecf399024050d8a9014755544899c45173fd2b4d06b9984c62a86ccce947dfe0d73357e2f3709dc351b44c2971b68c7535678474fa4a96d2e11b2d8b31d0814c6033544b9c45d3388a5208174a236d9aa3e07ecfe230d4d48d9cd0f1912b9b9354e4689d29ad34cf47445444d68d8d140480c451b3a488c344461aa4c74fa1fe2b7318dc75011393e8cb114488dc044cc979bc452b2346a8c9e8cf1317ea2e8b1fa9b5e84656f86cc47d0b2b461a3e9a426b3167936bd02dc6d2a2890d46c0f4bf6554486a05462253657043c8e1a1fb317f82f5362246b4599c27e6b2f902a39bcce222827e9d4bd16b3f6368c881519cc3f07544a6e3a21b1d1418c898a240894d95d7f195e814651b6a83312063a86c6c172bd98bf422d2a8988eb3d268b845c347d3450e2630d1f5190957ea1a4d83f174fa570fa7ecccd2435031173843a6c9529d1d3a426f6f5f84dafdfe24c22536bf1bc4dd7eff2b845afd138ec45a619e8b21c2368b3b8fe3459e1d28690d67a2c751fc3fda2409acbebf051994a27f88bba50d8a90d67a9d1a85)
(cert 9 8 15 0x2228d11a8d9fa2ec140cf88c6dfa9487d409052e8408d24d1e45f17411333888cf949c48da233746afc0917e8ec931fc4ad1ed3194e78290294888b9c26e8fd060a94d24889a64ad29829b53346a9c4450a10a3c9c51105dcfd4589a52978e8ae0f67f0e2850899aa331b101a5bf5ce09736ba4888e21e47fa5c7174a14888bb1ec7111fad9cc5774a7a8982af412a977ea3239c1edcf0d3a842c8d0d0e3390e79d91f13b489a3494bbf60a05f5f9d49712e25d0a0bfa8c8ceb1908f843c7e469f8c61269742a06333946c495ce4ec1268f9f632814ba62fd8e82d8438c7254ba0423f054ba625fbf42d97d5c5414bc742fd2532a32759a8e946c0877e9b4ca8cb9cff0977384ad3d7eb9cdb29236147294ed2e3f58f1463f90ae752c4ad197eb4e7e8ac74205fa1fa9723289739d2bd12e11f1b3a68248848a5c894289da2442d04975ec154eb9)))))))
(br 137
(br 126
(br 82
(cert 8 6 13 0x2229ca542e63a88a5d0122305076a566288917489d2d317d24d1e63c649e8b908b40845a06027d4c498cf6324065a111809f6f24520a0d57280840ae5013e829e36639643513f41b4ab918e4bd165390a4992d31ef2d29f63220411731545da82ae50112f76a0a3b50551a567a12b31445012343092223ab93ff4a63a5c22d1a27f1d4bd72bc8812e5071907fa552288c14ee5b12e769173d94623b194f5724895682a029d)
(cert 9 9 19 0xbd469fc828b91745ca1447a45a693aac5585fa15394a91d03450a87828858ececed5ca8c20c915ca7a234ab20e321a2414bd3467242ae482aada69d17a9ca4e11a4cb449d10e46d328685d4353a5cb4d4e31c93a741175ea45a6b94e482a550d559b4a904457e715194e2229ade5325e80813ebb51d46c64950254bf1147636a5afd5203eaa6ab194144388f4150a464bf2ae72a308dc65527f4eb3c8ca8e13ab9829fe9a919053a0e32ed33cff408ab4ed3f232ed204ff1daa926454af52213f8eaa6221532d34e0229c23f2d76a0a20ac7539fe3fd56b9264475727f956a92565c97e495054d6c240a029d14e12f63a9cab4c9da7f81272f47e7692881539f4ab08176a557211d3fd7f4b54869b4469bb49908c97271a8c748c973054eda45584d4f6ffa59024e84e95692d4e4ecf238d1204409d2bd2640bb192e4e30525a032a9da655a64a96897a2a63311043ba40873ed467f1940911234815e84b54e55b45320ab9fcb41fe8d68d2d5209fa9cbf689734b1a2125a8cfd03194153b1d9c88709fb1ca94c92b2d34e1a971a608b4e88b4e52d36ae57a46425d729e8d32368ea9a4e9daac2acb96893aa325e96a3231a56a713a1195ca755997e4422c5d4ba321494bae49d519271725d1194ed2e634ad4f7b7684692aa9043aae662a419e83539c57b19139518715e92227e559076f56c438e33354cb41e50ed388811a619c91953af4468564517fa368d1d65a2e632a908b51838a5d7268825cf2d107145ae5a608b768a391c39b6ae3538ca763b31))
(br 128
(cert 9 7 16 0x27296a9c1fe3622ca72fd56bd25a2048a8d8b62ae4ea5082a257a12e8d34d564a8ab25c4c5129192e8d276811279185592f1196af40a693a5d7a20c772628946cd5523fc07b4bc8eaa24e2d9dc3fa260abd0ab2d893cd515bea354ae92747394b46831cd35753a86ce45591a0ab96a325d529d29c844ce53b490d34e5721e51952834dfe5fce53a57828cf22533055d0e5a46d2d3484b9a5333e9020878ba251aa91333e8ab1378d95cc70ab7fcce5aa58883fe661dc31cb6891d491558774ba94225fe1ff159993352a3499cf42daada946389e4085f5ecc7aec8e729d9aa8c49c7d1d4519a68726b3782839e668b1fe2253188b4c1ac8725d768d1114b9ce46a2a67a9d7a4e415b93cb62274d8488c6446d1193851ce449d564bcb4bd8c8a311573a2d1b11945a0caa46cfe41416512a325d1b370fa8d9d32152811aa582852c1517390d37fa5e93c6d3a8f099cbd8e063cde232d46cfe73855cb4e75489093aab2f4485fe0faa32760a11f40a8d272f4ab88a5c73823e22828c768cb4bdbc88dc14a94ea42a5ad8a9044a72bb9aa232d39c1564f88a2f272231b6782960a9abfd1f09acb55225d4ae90c78fc442eca9ab855cd4c793cbe4699)
(br 130
(br 76
(cert 7 7 13 0x46c69b1d351ee7e4ba9c9b8894de7eab25a468da9a871156a720c8f12b63cd52e10b1f0c72fa54831a63b9fe46b122212e8f4481dd06c71948f58af4045a25071b23c972ae6ea50d15589fb45122c4d14e64626abb4e458a7323162889119c89aaee362fbc83a83b9d4f69734d1b1064ba9ca33892313991a7b3f9b897c353aff093aada25e8489267fcbc49d4368c44345a6a5da52e445372754ae7)
(br 81
(cert 8 8 14 0x94bb494a36bf292d311b2e9fc389d20f2aba4a343b5123b52e34d192548522c4fcf645c6da20ed3da5d152548522a429d4434eae925a86c6d22b91da0a49fe519fa468bb4e1a1fed35463a23a63b4427e4296c7b4b99f0d1359c91d57e1a8f46825dfee90fe1dc42c8d0d7fa6ab93aac446a224463eaf87727e27eab7498e2252f4fe36d127e27eed2bc4446cd32ad124aa44b62e43e9e4ab11544a723448f46d9e8fa342352288bfc1fe36abb9e6ea50755f89fa15398ca1a212868f65fb3cb9226c203fb4e7242ae56227f191c422e868cc6d229d)
(cert 9 7 16 0x11267a9c4a8a1a54e74367284ac423246a2c895292a58b4429ca5584529d632a4a4417d4e9491509d50ece93ce420ced2ee869ca550d5882e8e3274544356213d3a529d4233615293a8b48a3c0918a9758e2b863d457a5c8cf07f9681fcf72d45d0f233fc11a7f7fa3c1fe9136846bfda21b48d3462a67a9c0da713d976544a5ce527bc83a995350a684a344350a4aaec1d8ff434ea7b6885caec7b27e9b91aff0913697a9c91b35b094b34d350d32eca63dd9c21b37478ee1fe7b389d6569725e5d83b9fd2f939278a84ace2850c753a352e935880f27b46b444bc7521a95698ff34ccf1238ea5d1ab1020dfe8db0a5612ed35c92a68a455611e8d474d145423f154592e2527d234d213545c6cab44869c744fd1b7fa35620ff26a35225b12b46a3a1fc972ac2931b8aa2da208da9d568d48cdd4ae90793d9434a54ea284ba2409747a267e67ba444825cc6891e422d068d74aad7a4884b94e1067f25d2305dac343369dd2b4acb4bd256918918f69141a34368969b49746846aecd325cf642b44047a5d2b2734a8a6991a27f2710e7b23c8527e41a769748c356228663c9d391569f93f25da21573f46dd22248da7f194e4d14296c25e8a0fe8925d275e91a232bd42a5a7684650a30a731b47cdd4b11)))
(br 127
(cert 9 10 17 0x23ad323a8a89997f1db5a2cbb0d39f85cac63a9888edae2aab131389154ce1b290d32b899b3e5243473859294a946cc4589022c4e2771514086558cf40e29d9892340afe3a0a52e6631d4a41951a5cac62a43494d5642195559ace4b68892675f50c8b469439a84fd2eb113f58aa61a9082a67ecf08b5497a23e3d9dd6295c745ec852904bdcd1a1120eeb1afa354398a5612233d52b186a42ab96813f9a9d45f8eac4146bb5894a2d8753d9fc33d4627e5ba5aa49693f4b63aab067a5caba594611f51aa4b19687d9f848ac458cfe1a8d91ba433d56152a5b9d162629ad2c8a2b62a4b9739a7312c63a113312fe421da94844a94822e475408e70949d65a76aa48d48963152965c8a1a940e32da1a6ab934e6234d631d0bf4ea5a2fc9894a95225a7215189685954671a5c751517a5f87f2fe7a22b2d5ccd41355caeca3094d5672a5908e217e4f4eb4d1e4c52174c6c949569b82ada70d12d33cab4b9226d25a436621767b0c75396c9712b4b8db375584ccdb374b44b53755cfe2e8d27e67896a5cc7a1a55620a34d51a0f441a35a634dce8904590b6969a6ed109746ba54a1a69fa67371339ba3c710979f812e8946aacb196ba57a15668a1a22e15a2cab1334fe1aa3699d369020d12d32ee6268845a8c46a1a8e99d5799828cbe4baae7f370bf4a871073a94868943666c5a3a1129b97c2ae7e9774cb5531105d9f44fe565f22e22908488e28d296a9868bb4489fd645467f111a222e8644c746892aa91119fcd443445bca6e2ed2a0ee955494a44cb55614b68d6d2111d8dc450d7391b077a593f97844aac972a4a58887744425e227929642d11298da55a64749502eee64aac65a2ecc74d642e9047da27da4a7a86cbe4699)
(cert 6 8 13 0xeab90e21232fe7e7142a669d34c449194d572b0a520e73faf4915392a39d624653a1a68929cb123491254297358ca1a9d4288f2744d50a5cb9c8d2c4d351c6c12e8d5597b11)))))
(br 127
(br 145
(br 76
(cert 8 7 12 0x82a3f3d08d2951234ca99e865235370104daed62529460474be835daa5560a33eaec891ec20d627111d9f956a94b90112eab4cc4cd8e4bac4a30ca4ba7e25666a946ba44a97a5d874c252d20a96a130147412a7b8fd0c4756240482d551335468bb13f2eda31d26680c35521129727da72f05f55884d6c106d154a0b791a2949c686136a519e4693aab027d549213da0d2d394cd5651b4cbb14396a7a69aa6031b)
(cert 9 8 17 0xe279a1a6a891da5048da6aaa13a4f97c75b2a67090bfadc845d895ab6a7a7e14332a5a759ac750d4b92a17ac746d3e04aaed3563a4c4f5015da94405358da7c5d8753d820aec7b5293e973f95612e89089404ff1b1ac266c75e92eab012b5b17d0d564cc6892a3ba4d1f6383da54fe09b490ba978f69507538afd2eb105b679260fb1d9f8214b67f8da66a546819d2e08d3690ac74faf4bb0fe5d846d24670cf46882cb484a36a2164ea714bac48088340576428f2469560b182d44177491d92b3f14b41c852ea54d85b1c457e932d07d3881f66f6567cfc3a8e61dc8926d9e2b8ff1b263332ec8da5a9997701033e7e972ed630d54ba429b3380a1a113014c54a588a7a7a5f9ac49cc435c7da64ac149a1c7d0da590547d3595ae4bb20a4292eb13893140423576476574d13d99a1a2e5338eaad5213f47d2e8d23a1f412f2da5c7e860b1546563da5cfeb904a97c80a3a9b4b956475332151aa5046a962e96a1a14da5c7cbb0b1b2cfc4497e46cce3aa97488aa545f8a952517a5976b90b182cac11ab18285d9fca926cbf4142166e16aac58a363ae903eb4d729a849c14711fc1a57e8d26d3a25c0eeab44a7aa913e8d1053b8cf11b05a8a6d4b010b12942ad4a5d89d38a24558abb4a5ab98ea2e90cc6720feb9149468b14759e9ed0c13733415a62730523452b3e87010cf9a88ea15392a4255565fb3e861a67f4cccf4dcc636a3))
(br 149
(br 150
(cert 8 7 12 0x223310444a74b9768f44aac988e2546220718e8972368f269d44452e5fcddd22c2a8c351704baeea31114398c6d2ab104764282c6d11448536931b0a6d05318da2efd1414cc85114aa947488d9512c63a71a188da954d4766a41425d234d4fca514ba6a3b317eae4264ab5d92e4351133939098bf6971d4448ea2223aa6cc5fabf02366258ba63a8681325f17a553788aad460b6cc5fb4b4fc17c9774acf11a189907e97e6267afc4c489a48e9264a694a4cbf52a0898ecc4a55caae36a9)
(br 155
(cert 6 6 12 0x129152b155a0b0d17f2109ca8c2453958851c163b3f09fa72b186d451a15facac45c97f1d548979aba4a89ce21b510cf29546a99996708d51d44d19fc443792e14e2fe3a90a5e972f)
(br 95
(cert 8 7 12 0x23aa9152b917a54c4488833aacdafd2425c84abf4f64e446a3a9097c23aed7ea6ab99899e0738ecc4cf54879554869d2a4b3c7e8b9949521fab98e88893a952e6824a6ab3199a8ca3972518ce152a30d15588ed05528b0b1505d23460a4aa427567873242a314345946b9222a94484d9c450d5611ca7d0d164d88d25494aa4b951d2c17a89b385ec45fa2da710e3492e66b550855496226c391fa548be8b689d25cd06631b0b97ea8245a422a4e913a5cbf61a162e9038a7572146389d552fd4863a97)
(cert 9 8 15 0x153311d31709fba6922f94e2a5731d07ea2da274c443462284a369f868c4446d4afd3b4b90cd8c8ba220bb52bf5174455209563c5c2652a152959ec6d2f445a24cc99c44bb0fd26e3a88d6d49748205d31d5cd3414f4346d2f45dfa131a1a2efd2a52a9d11b689d321139589a2252b9055a663ad1295117e822f395cac48944463a968d94ad19a84bae474a361571b4fec2b1446862ec1368f5d98f4b0fd29cf64d8fd5d84d9fc3f51153b1c3f57274aed4a679bc449d22ed1b45c5c9a209568b1e7f7b7e83454ab9b1d36a1aaece1fa4bae4a30d13a6962545112a913444ac44de1746f3c89d4b8971be42a501a25f4497223c471b3188ba54912e4d17e83452a8da1aad160972f9124d83f683174852a1fa954eaac14d7ea46363f426a44957484dc6da20fa9590a940e28d26e3646c25e86717492f8682ae871b3a52ab10122ab194bb1b9a8e2b93ac140899fb463a0eb3f868914753108d94c3425f2986a0a436c6bb13197a1a4aa0b3f4cdfa294a94fcbba7e3f4fea7054a55faab0994e4fe319312acda19e5e8f2621730548672549310fd98a4285112995d83f95654b442a63a7ecc4e7671724e8e6a5854ae44a9cd3355823912d1255361417ea4298a55352e5767503ea94a9688850d182cd4712a5121faa52ac295faa94aa2e363f55127e54aec8b0a50ab45a7254d351d8d854a2e66d11525052a5889550e7e2a4b199cc622e7))))
(br 153
(br 115
(cert 7 6 11 0x29ca30838da22891fa4c868cd4993f6360445faa53ba55468b15122e3e2971f2945ed531522b3951844aa499045a349997a9623014fc14a3abf636908bb3f62223446c6cbd2ac9523c52bf4448eaa3458a3075a1c6c3ba7aa7bf67f31)
(br 95
(cert 8 8 16 0x4340867123d2d5063a86cc42257a262bd1a206746b459e0de671c419da28d1d6631d1fb174355225a67c7536e9047cc48a912ab2ae80957375e82fcc45aeaee90ce3f69b4110ab5844cc434512e933cdd53110455128b8090d0d122517315496223ab97eb4c474ea475112888e9d65a4451d46874c75294449ec359e1229528231c050d4a62a3f42f87ed0c8d459371108b235fab5c743f48d4aca662296ed4754309f8fa020513ea0673151da3acc57220255a34d309f8fa3a4dce51711626cfd86b3c5ae3a07386ca51f7ecc53aa30bd809013a8be9882e57a58a1467a8c2c59ee91a70117a699fb31aa846a3ea323c08d7e97d4954851a2e3ecf04fa14672f86926c535522153a8d0954ebf5160518be9546bf51d454eb31a0844aacb92c469a631528c8fa62678a1b3dfa94aa65b1b)
(cert 9 9 16 0x4faae892544751225516e90a34496268c448b8e6262894f8ce051d36025f1062f88946c75d21a2e90ca37a54a306f749464fa2622a926c1a31d4691b1171d4a4a344686116739e8a91468d94d8ea2223a8b68d0d5526d4909b90a3b3d529171353a51b110a58882967aa923547158088ec44475d28da94fd111518398eee9469064791b344e97e97c0ee47d0c9bba90a0d19bc7426c8d8ea134d7489b294d10a34a9d31b425fa75042ba4ee6880be8d8885f8eba417cba4fa8d5213b574451d7ea2e634109b4789bdb6225c81e6971d4f5117e853686774dd3d1361162fc451726d52cf1764685d976222a445a3d7a4ca25d20b0d0e82a94d42c29523e2a0bb2f55246a25d24dc44287419e9d31b486023a433dfa74ca426d21678da98c461b2d1765184ca14bb84852e3e8dce4bd80a1a486220bbaac6c888bb4cc7d0dad868a7c95444b14343ca2286a3c4d60228a224a51d5c84350ab958a8e2a163113f67e163113f42f8536425897cd68d8954da8c4aa654a29521254b14b5110ed444791dd563b52d8da8c4e94afd23a768ed32aaa469361731d2f5292950d7e8892962290a2c1734b8ea3e47d1d7ed4662d3)))
(br 141
(br 152
(cert 9 10 15 0xfd07ecbeb74d0fd4a9369d0fd52e9a4e9068b11d9f874a2a855492f4fdfb93074b469211ea311c731774a93d53c75a693a8b6784953d0c2eece053a0ec29ebf49ba5a9e282a6d2429a9cd9d8ea7a1cb4588809762b93d3f3c85dcfd1a111a6a94b92c419d3f21976ab4a6aa5344bda311a08529627f9681e51254a147b10abb0a52767e4fa3c5882254a58e94f223c9d0ed5293a891c501b48890ec112a5338b8cf4d1b7d6eaa0a944a965ba92f888a435b2ed010bb444b93ca0258af4519772907b1fcb64ea5238b0a3f41c51f2f2c4a326b4919da4808fd0a921d3535ad80f28d26d1e4f26b3f5dd2ca48a31367fb78ab3f5772db3b4c153495184851e3ba0d39b0834e728f9e8468e68f2862a4e611b4d9ca15a25a4d34841dc8f5587b294aba1833a15367901fe871d5c87512d8ed0d52a344844a8c8522242aa4528ed42946d3085548f63683f9dd4a4dbf41e4ae53852edf4d2df11968830a33b9d553a0d0d2ae7051c7433e867734c1464d9c63a41a2ee20bd7e916a61731d1fa69af4b108e9369d2e4ea34d63a53c85585f4f9cc8ea2c7ea531f28c3b8aca6b4326d16cf468b90cf45af4a9ab36d4a42e47194d0c56d153282351783848b1bccd423cda11b292fb4c10a7ea861eaa49b2d8abaa64dad6848d4e2e7b4845af4b11679482353e895eb4c2e57afd0bd0e29db384eaf438ac4ca52d1f33d1b35aa85c5178ed6d1f07ea3aa9888a6aa42a48568a751a8b08ea155213f6f7e8853f42a63a80b3ea69a827cbe1627b2ba2b6f0fd4ab3e8675a08b11faa934ca3054bf69e14d506df49a1b3c5357a58c7e5abf)
(cert 9 9 15 0x136a52fc91105458bea30d390a6420aa53f4f61a69ca429ad6c136d32360a5f9634914a4f98ea7428224e252b4c5f29c152714d94ee74cb44489410cf5890361225212faa6294912fd21458bf3f49ea529c9b469a645361288d4c528fb21688295a72134491052bf65290d6c2fc6f8291acf08aa35524e8226867ec154a8b1fa0d352aeca9a69053f59e8a9d6929514e528113616997f3517e3a9cf750e75da7254858b4cbf8ad25462433914a90a82589025f2fc071a1a260a8b1a69a9d50ab90b196a5e14b6f9a84b6965b011641d04a25b52972fd0d14494a294de2dcd67a0679e54e04a63e4f2da94b945811a912da94b151d2e861169134422c9b1372152d052d08b68a7a112cf29ede07767d8e5221672254a32a42de733b94f6311d3a99e53a96821dc47682a996d0d5626c7108d68aa413691588d150422c8d6885ba0c7511048bf6932d54b3d7ee90a581de974d4c8be40a25a629a41a349d13a1a34154afc4591a26d570508294d3a4684e91b4b2f8829f48d2f62a09f4e92b05292bd17612a51a0b4d24a6512d39c890a942648d28e96524a726d560e252c157b432fcb91228a97251932d30e9678d320e225e8bb4c83ba974d28d4aa99683ba64bf0ee5f01))
(cert 8 8 14 0x2531559d011298a91598915a3a033703e9ae3a17d2e80839e02a929440ae408b409ad722f92b3da68b112a23a909ad72a4a9490d562a2434d98c7c27a9d3d80a22f9ad46b92ec1a27b5c93e51a5c14d9eae50248a945c97a14ab98ecc63efd06b17d720b98ec84712a4b108a9ad5258e9453e3a5862b7b8691f4851517e18e45d3cbf5cc76620933595652ae42fd1613135ae5462927d529a24fc7c5f9730d7e822d2ed127d332f2527e9a28883f5a369ab88b25e94bf4a54e48493214a5ccf52d4a4d17ed343b5414096315a58344a55cbf44d882a2d4a4f89954c46b60fa54c544795651c460222a8ecdc4de2b2f085589524bcab294a928d1280c440655ca4e9688bf66343)))))
(br 128
(cert 8 9 15 0x204a33f41e6427ea0b6f0bd7e846cbca6bf45059e5fa8d174b49c2f5fa1fb355348d4154688b4c14f2f4c935444a551844a642257ea3458ef3308d09554b3c1f5164aa94152cf4089ca048915d4a995d8951527ed2c484891f54a102cf2969699518519564ca967b444276a951c5423547316988b039a751a17ea988856d7e2fe6ea98a816cee4687e47a332f1731f52a8c2228da682565ea952a6422d1e02e69b2f27a8c6711a8f3ba32fd99c5c24b3d2349a93952a740f64bc7c7f52ae42fd1a67843d5c671d867aed3b8bcdc4dc354624b412f452a751114624e2faa49ea95769d8cf47d373711154c353323)
(br 126
(cert 9 8 18 0x122b92230d4f41334a57e979c44bd7aa0d25524bc1c57e97aa5274e94e17e428e60734aaaea69d9284654597a4f1186b3c254bda0a22076a8e7693c64954f56f494172ab93ade445525dbdaca11997c461b3f039a154e08599c440712f9762246a55520a73b65e9aa3a5d05ed9e5e928be735c96f86cc427f41a4826c8ecf4fc29d9f11206325c8978b69598a942372f8c88103dc167e27f3b5465697094c6e4a0ca7d9d83bd2c081b09f67f3b4ba8d724c84bae44fccf5197f474d44b9194e67e4588d0bd5c9eccf08d39c26536114b11a4f6333f53a043d916236cf39a4e914e8b92552f0fa4aa1a4d50d5e4ed076c665e88db4a99114acc49e939359f88ea225dc6488a566604a5028751c650d9db3c76a1a9e89dca69688ade93a5d521468112f16d2e8da0a4eae44c63688a554b1f029d272b435729e8ada9b110755f94f252f415651db4a72ee333308caf5029aced9e032a757255d2c8885e97f4192a871b11949672869259aab33b03da1539126a95189da32a93fb3c34d722761a26b4b929b67e2042736340ae497a7a2057251c654b17)
(cert 9 8 18 0x50ca191a8c99f2334c53897cd44395690c353a4892a50d6214f19136b12545d87b12abb2254b3aae5462142550a93cf5214bc455625cc3414e855e893a759e8ac651f1b05fa191f11256529194ec5ca7614b3b8ca6f39518455a693cae224541ed2ed312d4694a99095ac49528da252c463e29c22e561392dbb6324aa950d2320e2bd21a5ea354e45890a253608b2eb445ea7a4be720bb8fcfc76c44ab44c641fceeb952852d0c5914a23e28cfe43194f50d06f5c916679c486ac53a06f8fb4c9b4342ed365704861b4d58ab29e9b44e9624861a834a82254a5cc644d94a7548a148690d0fe4d91245cdc3da9d3a116895284551286a6d2a0774491a4ecd43b88a9fc7744a940ea734e89ec553952c6448c345c92359a48852763aa30a53f8528fed13a81a28544cd51619c59d4ed39782e9fc9aa4e8a9d48b5f844b4c58a23278684594e9d2acd12e4116619ba4222c9d48512a58ca3c29da24a869c8468dad120a1c7e9a9f8ab93b46222753d4bc69a4e08568c85114493b1f52a663705))))))))))))))))))

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := OMA.W315FirstRed.bridge OMA.W315FirstRed.closed

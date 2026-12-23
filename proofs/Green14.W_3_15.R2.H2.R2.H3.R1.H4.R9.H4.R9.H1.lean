import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWave1b58629c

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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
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
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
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
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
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

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 216 g r0 r1 r2 r3 h c s = true) : ClosedState 216 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 216 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 216 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 216 s :=
  branch p h1 h2

lemma k (g r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 216 g 3 2 2 r3 h c s = true := by as_aux_lemma => decide +kernel) : ClosedState 216 s :=
  reject3_sound (by decide) hk



def rootR0 : Nat := 0x1000c04000000000000000000000000
def rootB0 : Nat := 0x428140200000000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 120 ∨ x.val = 106 ∨ x.val = 98 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 118 ∨ x.val = 93 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 84
(br 97
(br 123
(br 150
(br 136
(k 7 5 12 0x20cd2a11364293f10b0709b9bbeec221337449b441d1626e4a0893fa2c9b1366b135b0912a3528831c4838e2c94fcec509120de8509b4b9b6420de851361ad0b610dea10de899bb3c7795924a6d908a0c844b877279b4e2ab29e0de6d6784b8ab389b60e44c9bb3e4226e9db3dde15afb12e7f2b25653656556649b67e87)
(k 8 5 12 0xef12292a6a4ce43071562e343649279ac242ad961cd3b9389dc96061fc64a442ad4b2504f9b556157279884186d3ba964b1507f52c4e7ef31363ce2a534cb9082455a4fe7a51b2e2625d25106f304dc952ecf8dbfc28d1214b92c0cfe2269f0caa33a841deb0348441e06909d53624b1510b13123072274b1037aa0f1b2424c54e293037a90341cea9ba69032273f3bc8aa0e4d6d69f8a189a7e76224ef2841b43a935f61de4a972364248acecd6a320e0ff259f90790a6d9e06f269dc77a124d60e1be268521224a6d4251327a0c226ef36a255723))
(br 158
(k 8 5 12 0x45531131339212a8558183fe42517a819e7eff0cecf65a047a833c97212a8f54544191b2f92f3fcce20cdf3128a1448dea791234288746ce622c4ee627fc4c6e29c2ae7e4c5f28703d9a8d68b878871f23d6462fa9c4fe2a9b3f9a4ac89dc3c2ba751166f65c4e6227f159789b136812624d9533791b3b92581d34928cb989d5fe28d3b09b9f9dc48a43039188aa4446d22551124f9033b88ab410f4bbfc4bc851122222488a1c37a5c88a2e1f6d2a83fc56b24543f1251113fcfd363e443d429d08ddb6224bd0f8acdd16cf22a1dd16ab11b8892520e1165f87a849e4fc4d9fe2a873491b1ff131218d831a2cab89a843e6da778459a487a152389cec0be378fe8b8993f978852369b7fb2e625d)
(br 166
(k 8 5 13 0x9d84dd85961e6cb9f893cfe26524cb77c545284b9370309b37922cb83a272113f41d361e448c544854a48ca583cecee41c4fe2a3fd064bdb4409063fc83cd4de916589f0812943494aff3f86937a6c9f8379dc52a6eda9781c9448d1b24b3b3d44d46f4b86f4db2e0e0cb4b92c9d814ef59ac6ca1b2ece48ddea3878558a39da4285112cb89cc498845c1e4a0fe9b8a9131de44d3b87c5483ab232663214292f20e4c5fe4853192a0426cfe458ab929a59612e4588b3586f1fd372513626dff2181a747799621d5922691908875b41037ca2caa1fecb24703489be4a08b89b2c83822ea66f65c8662ad)
(br 86
(k 7 5 9 0x4fd234c43fe624460e0fe9b4ee472105088b40cfde61f297a848dc450e22c2fa2217cee4bd319fa1c17cee485429f9dc54408ea4bcf90ee810fb48c450e204b69093ba1cf2244459d481bcc7d92f3b8fb1f36d88a1cdf25)
(k 8 5 13 0x4fe2a9b21227f238a84bc9421c7621d07159d9dc9a91520f251319a92584cbd2e2629bc546792f25c5e4249fc566f2515598c8536cb0ff10f9a95723989312d23790f0f12e65c1e42f51439190709dc3ebb233fe425b498bfc7fd2444e42a125e4fd4934b2c3ed494c67e26e433b8a891c24bec5446d42112cf658b0b3e770f042b3e462853b8abec0deab388872f88726d4248d159d9231126d4860612f2f65c1c156a5ae8ff909073ec2630f3792eab91bd66a26c45aac52e1e4550fa79154d8439375783a844188b3490f26c9a9e70740b2c4d8ff276794b91611635d3c1bde69b3fc0e4a9d)))))
(br 81
(br 135
(k 8 5 12 0xae790cb84a443ed2b8487f2567565884a4c877aa9c77931073353bdea212f965a243f90e4a51232c95a4c871fe89b1857224f23d4898dd347f88dd4cbe4592b113510fe3aa2c7c844cae530949836b242566d648958ef2d9b477a265244d097ca4c3ec9122e2b1143ab49593119e734885f438cf12f2fa147f8872b926a13c8f514f2b8d8651265f1ea14d899a4a58ca56216626b45bf4325161e467a2d264ac7922cc90f28dbfcea049b2cbe67a2d1b42844c44448ca9308b25689a592b48e8a755692b06950a1c89126349e46792e44895b3d0b1b11233e5e226223e497a22cf1acd20eacb06365cd43259689cec65a6b2f98a2cbb3d)
(br 137
(k 7 5 12 0x14b7fbe43685f91cb41953f091fe7910991a445753e3bcd62ac84cbcf28b0ff0d25b25a1e4c73d3593e4b4849d49353a14848ad3688dcbc97bbe2a0a199bbdf28706d7d9090ff96a474d11522b73968f99ecdd0a2951610ead3c9fc4443fe2387a282d97733be6624c494a12439e422ad246d09504ea10e797796d5a07f3c8cbaec24a6c6c77a5e919337f95b88cb4da89)
(br 129
(k 8 5 14 0x8924a4ae42792563fe4253c3fa6e4b1b14794a223d44f92729a6849a97097c8329fc4987fb589f94c241b4fe7991ab4529271df2b4987f8f93fd97191de525fe95aeb213c890bd433e671914b2b459191eb3b12e4fcae36fd2560a34b7f8ff46cda1d493444779174a6966dad89f29f111225d5ff4d4b8791fc3f86d4fd340977fc94fe9b0fe779193bca5c96a2524efa39194acef0db25a686527d4f222efad9dc89528a6bfcfb0feef0cb3f8564fe654cdea535df4f12e3f87fa5c94348ef528a54f92f2b91884844c6dff1923224543250793581e696670f29729689bbcad9f2d0ff8da222e89308dda5fe75236b49752e1dc69222650ea32a7c9b89395945484f2ff7c929222852529dbf43f911449213c8594588b214898d9759e137290fe49e531b1ea24e421fd5a19e692e9e6473d)
(br 127
(k 8 5 11 0x14afb0c6799110c7157dcdc485513b892c569a2948cc859f232a24c4a687f67c8c67cde2a27c9acbc568799ec8c679375284f19e52cb68f2b8c87ac8c19e69358ee911f21dcf24adfa8529a3383c94a14b2ba6cb5de898bd2c339175390912d3d66f1735888a5c494fe4f24a88d4c9b86929697174d86703b33b3c318cf3711284a5e573319e1eb231233aa9d258b9e622f15256cf03ab2cee5b22efb2d633cf323428a1214a39dc39895cb4eaa71f64adfacb14b254885b3ec7d8f2cb4486d06d244eea50f2cf24a494774d87724a5399f2d14ef5959d52f1b)
(k 8 5 12 0x4ad2545c10aa78c898c6c9f95bf425f475690a3253508b28e7967cae5b0926e29e4e49d3e48c9bc544fc6c8c92f15997aae373d123329271eb373691913b5293f15a792324e88d6e5f2d9a93d46c29e369193c2e8d624e6b9b83a9dc9392a7e560be2254b2f05f244d69f15b4ed92224b685f52c549692d1e6cf238d87cb2426a96967f8bbec1dd162968b95a5e55c3295a21cba0ef476583b8a533a24a6a16af2b055b2cf3237c92b49c44c8c25aa5a5ca5f62b429e561ea3ba2d4afd11596844cb54a1fc3b96ca4a4a5065b6393bee2e091224ce96cac1dc22d572b7ec9e22ef)))))
(br 137
(br 69
(br 68
(k 6 5 9 0x3cc839e72708a7f1097cc3c96a123a9bc379e4528de9d2122125b1be220d6f31f337292aea762a4fc24e7f0f1194de8a27c115975f2ba99cee62f92661fc5b9f93346e7655c467a5d)
(k 8 5 13 0x2c92f5062a28ef313333be662fd22a3cc6752cb446e5e4bcd632c6b09dcc5fa657c92f3cd4b2b22e45cca2224feb250e8efd06b95a75f2204792521be1e6b529271457cc3c51dfa2932713b0fa6da48d86b93a5e20c65be67f5910f7e8f3a4a5a3cc79a7d435f8ac6445ce24861e4bc3fa5f3f25f0f8a8f3207092624ed033891749cd74b2761e5971503892987db4aa1c487d76634d7cab499a7e196af90955cfcbe143270850b2751c67e3ce4e5b2b6a99291f294d6e4f5f11149ce2ab4f92d25b27147038db68b29afc0cde197415352f27f1509365ca61f0727e4a61e4ecaec3e2a0bf3f21e43c51c9f56c0cdf29157118386527e4c4be8527f1114b4467e4ee1e2b0ca2143aab4428fd27996ca40c5f0ea652e99c2628587887a1431a564cd0f329be064fe230713f318637e837954408f25f569290df0f35b2df33d))
(br 63
(k 8 5 14 0x4b54f3d1e692887c8c9ecb44fa0ca31510649884ab606f920649e5a1e632a513a2e8f97990e8905d3cd3e21e9d1338ca4679cfed21197ecfd2d8890f113039ecec7784b2b71110aef338799bc3be2a910f396a7e4e4ee1e212f925b3b819ac92893949231de6f2469122e919e64b4f342a7c4f5f2086ef94a4e4e27a9692d9499427a9d7ca7e9f81bec428fd4f487ccdfe4f62227a8514b1190896a76891297d996071b06f8a93a4f492c541c67ef925296ace425f2890f956903969bc7c8ff445232125d0c6419f9953e0867c99526cb)
(k 8 5 11 0x27f652244f6224ce5e8713a3bd1227f3b0ea6f4986d24c49a0c659fe4f6468553827a7f4b14b49d044ce7f3b24277ca50e2848305f5081adfe851157fa4596a710613a6b4282da053350a1c2767da1e7e4a498a533b77894b2c4a5973395a4ccf0f036a260e1d4de2241be1e3f4792570f7f9d43c8a11d4a68ef969b51329339171126313f9989392ddc368714e90429452ca5120df299688ba5241e5a89849ad3f03)))
(br 158
(br 129
(k 8 5 15 0x26d2eff2a626c810774b93667b18f928f2b45d144a53a27d3624acf26c569029fb684490a19e94db4ce9326c43d9633eda44488b2c87c1f328b4b4722b49489356d8c888ff2d488cf266fd5adfe15448d232d0ce9b0ce246cf77a4c7c99e07f34be487b3d9624e9f43e0e8b3282ab3c891d42e8814e8ea9f12992a6c328ba224c64d9fc9496d7c92967865c3c67c4448ca60e8b379ac6792624d364844b99e77c9c77c3c908ef87cacde0de99849d5e6f190de3f971a2c9417d16a9c85f222477a56cf26e9087f46d129b2360ff1b0f92ec8536977f835a743a921679743fcde46c485fe32b2cfe9b09b13799a1e4ae42552ea5e4679)
(br 135
(br 69
(k 7 5 9 0xf50692f85942a1c1a6526b2626590609db2cd2f94acd6fd05f13b2f9ad26102379e40eb317c9ad9610287276959ae22ad2864dd423f477d0d079d8a192b67cd458642324d73b6589acdc3799e19f319a8930e6cf9fb2e5e13f2a8679072fa1cd2a10cb7c8638389ad552b679acc0919a2a26225d)
(k 8 5 11 0x671931b11b53a149592b499ac2b8f54b93f3bc4ba0d26790d64491b1df3b2d895a764fe671150840b2d4e257291077da573f0e6339ad26ad0ce37848d4ecf40931142690d2fd1fa3d43d9fcbc4ac11cbe53cd4d32943843926693d4f248cf907f91ca420f2934db42889dcd491a76ef4acd33112f98a46f535a749ba561fc5b9d9374bc9b93197cd42a92b9fa3711508a105f50a1c77a25561cc19ec6cb0ff3b0f232e7e27eef2da2427e5b1d83c912cb95b3d2624c2d93f49cdc1be56cb12b9b91b32d9e4849dcd52b93a852e5d))
(k 8 5 12 0x2d695891ccd96f910e55c44919238a80fe8943976222acfd0fe25c9d9fe46790931fcf213f3b13ea77cc664efb1de9f925a48ef1ae5a33e221267e9e40b5f6959742565d88ccd2eff126968cf19eab658651293cb2c143254391217c90bd4f29d26a999210ef6d27f459292f4d44965e88cac486472713f978978de553cccd965d4b8252fd4ba4b2b09133e764ad97270d61573f8a8f590ada4d52d0559a4ba56c464a242cf12f3aa5d973345c1c1a6920f59799efd2527f3c8fd3d43fa9f151121d5354b94e4a4ff3f1fa948fd1425d88b3d0e4840f2cb4db2434cd40f2cb90c8e0e05f428ad122fd15a634084da759e2848325cea0772852ecf2ec84224ea20e663f8f50757e8ba9b4b9e5ff1b)))
(br 144
(br 141
(k 7 5 9 0x256fd1293f92b679e432d179f9294949ad6d3e116ab0e72367c1c4ae530f1061ea833f892ccd363f450935a3d3426e4a95b3d2e16c2dc5c42935465253fa6c285fa232fd67a5cba19c41ccc529fccf0ee57499d344b656cf4da5cf2ff)
(br 129
(k 7 5 11 0xe2a5095c1e8aad27646438d254afd093ab89f8c89f1072b5228b052c95232d1a9494e8a5d252314b250914fcac4984ed5d3f07648678fd83a2c3f87f28a74de6b04659e7f99cd610a672567112b3894acf4e895be5074592948c7f25655e66ff4d843e0e1dc972b22c19f5737b2c3f8fd494958a53d666677fa6d2e79)
(k 8 5 12 0x14714b2b1172f0cf65a4628f5793be46788b1174311652bf64f171564949d8a595bf64f1113613e9b1368513711ab89f92d88ccc88cad2eff19e958cf65892cad3e4ac7132d5625a88a6c88a5b2b09d4d9261c43baac7fa4649e669b3cd6c4beb6398814da4e4a646204c0a4e7999b2d2e07abf4a3d36d24464f2b0ba25b113787967911223152f9119289f1bccf65ccd170713b5ed2641c59596cfb192b2765852995a4c1e49727e918ab2e9a32c4ee228724c4893b9389188a2c24e46446ab295693b4541e4d64a4e2a53d53b0f)))
(br 151
(br 135
(k 8 5 11 0x42a043ca0c4c51535a1c46e622b64a284932e83ca0d133f10e3ed2646e9a224226666b4e8559269d2ecd444cac4394e1fb1124a9312653b2e8220eab10ecf06d7da9c36865678ad9487965a4ce246c715348c835b266221dea9d9a865a4c48d3a274b0a631510e949c4daa7959cca686d13b989197aa76c2192710937aa76123ec7ac6ca0a744259628498b2d3a5d9a83c945426535312938a7432e9a284714eb3ca795a5c56850b3f224ed3515b9135883256ad3c86526a4d5962b64b33049ab66e33cad65c54ba8b)
(k 8 5 12 0x89136fd07dbf4894d9742ac837e8a17da1c27c8c912ab849de2ac6586b2255735838929252266b09252ad95b9ac1df64a4ab9fb311ff190539b50ef50894643699efb43cd4538fda48a77f89f29df62247ed24fb55cae3673112678cf99837ab5222361a506a533dfa4a494b3d15095bf67f117785d25a7eaac55a6b272c2888919a87949444479add05573383a2c368a3cac9b0e2296925d7e81e6b252a8efd8c821ce66d2461213b099389d4b4466aa4d8a795bf63646cfb1fa8dcac7e893232fd3a975fe1b49da223f4f35b15b96a5626e77250da22a456ba6d2eb2c7e8fd499153f4ba9ac9c24a9b3d417612cb1a86d8889d24a879acce0e97))
(k 8 5 13 0x425192247ebbc9312915cff136cf7ec6c96889338533787e9bc8cb3d27030cb1de4ad9e3781856c24ef19f03998ef1f20cb95bce2a6f22e206cb8cb3dfa8b1f246e2e4cdfe12d3aa33233e41f246647533ab2c3ac960645c5262e15af992bcc0f58cbf4cb03458ff0da4659f03499fc358cf509060e66f448ab4a48d9193a9fc7eb3d1624a226566d1194acce40ca6cac8ecf49c3c3cc979592d5b60e3bc4b62307998cf2571515641bf40f3a4bf6529a92951d2e2563f92953cfc3fd3e2a3f49acb59efb1563f593078d8fd1faf345c79877be62f332ae20d192524fcadfa4a494bd43fa2451d3e4b4ff1508ccd4b694b3df71b09acfd122862a22a54d2613b439aa84454fe4649bc54cf3b22b577c81a66aa11f63ece62333b9f91619e569394c3e9687)))))))
(br 85
(br 69
(br 137
(k 8 5 13 0x56d312747b85d47a948b8de1bc5794cd21cc6f0d23dcb22f4a8ef1bc930ba4994ce2dd1d613b337c888cce562744c46e6927e2a28e2153e5713e424ae4fe8f154186f05d8aa142e9e51f191173888b9748b9c6825044a4d2484e7a0d1c21c4e9c52f25f3f2e8d6d2374374e2282712fd6c1bb218d92bb79250e7419fd1c90bdea61fa7babca0a572d9387ba1e230710a50883cb52a21c2f2224565f33a28f90af7e8f9419d413395c1dce17e5e5d988f937424c5f2e9e43de8e88a0c2e87b8ae5d3ca3caa12a37be4254ba15c21cbb072c8f9a587792dba3528e276da4fcba5f34cf44f9ba7e81d662fd1c8714994a0e2930e23cc97d05fb4911798cb4de1e477a926f06f499c4ba0e252bf62289)
(br 141
(k 8 5 13 0x25afb4244bc67d2ddefd0fb95875becaa3ac94bf5ea3ac94b76122247b9cc7b946751062bcae790f25f1cd1c255125044908abdd06518e50a4b46e92d4392d37497412426e914e3350833ad0a3f55e25241bf5eac90a30ee44bf4f2a50fd2688abf50e0967721e28ef33b93c798dd3990fa7cad2a0ef52cb43ccee4a467bbecafd519153cdee690ee4bdd645ca5a2e4a469a3a8483cee4a09f8396c4cdce3ee5e4259eeb2da1c67639ce70f9a93348457bcc51a964d643296e8fb121839c467929998ad9dc4ce0e71accc40aea33cceea52562574994894b3c1de575b25733988778c9a5fa2bc3ee8e551d67e887d54e610eeb33d46690851a5fa21f352f8a377cbc8a94b67a1e33c6320e51e825fa98a08879a66a5f99b9e7a5d08aa8df62244bdf6cf7e8831ea890d21a5decf4d67b11)
(br 121
(k 7 5 11 0x2672912b92a66f928efb25b0912d3dd923752d25e3745da59dc7b8a396d3e4a28df63dc519ee2e894d2dfb4925b251fa519eedd95c549aa4e1d655b78dd22f319994b4d68e25f358a92d28efd49451912dd95c64758949eedd5789d73852cb74113f3ee8f2b1597dcce5b07)
(k 8 5 12 0x4666677892cedf31512505d99a3e421e53326715978528d27aa32fd51c5c2872124a1762a4ed25a0cbd3a06929a1c4966a1dc9294d264d49ac959e5d9ec3c4f65221e6a8b8848dd38a1d170876ea2e73c862a1ce7150c17c21abd2538c84a18fd4ece28727a7e9e68307107445fa45c998857ec4488d6433e56671113790f678cfac88729488d6683074a919043cce7f1122a496320694fdfa8788d0ca39255092b3e4f2444a39a52b079e933147839419fcb5ee0bb354442ec243d61e24a691eb0f4467a7e93c4466645d0975884cd53b4f61e4fd45111a4a95fb411117e9ee4452587cae5e19c6e8dd2c85d0ba8550a1c1751218c52974f25f05fa382297c3dcee87779a546fb))))
(br 132
(br 110
(k 8 5 11 0x10729247ed6eb12638c4c2be2646c89d15252e8773ed1349cfc3dd961bd071f745a8851beca4a1e4b2b163979f651e2647c75cbd13a98fb4948daa2951f68da1e7e1bcfb1f643c9657291334a80973338d05257b86932d277d92f24e4a54544945959bc1bc6d639460aa36a674597a4e26f9037cbdd64b49390a894ac57d1e27171f623e4a2bcd63e447e665f2672d4a88915e8cc5d3f1262155ef911f25898479a44d912c708f92ccdee0ee951063b9b44292536be43e51242cad4723)
(br 78
(k 8 5 12 0x6f3bc1d2d1333ce364fc7cc7dd6870793e6ae33c9f9984564f5713f337983c8e3510878fbe41e64614c94a473f8fc95d645c958679dd2b91c9432c91a6248e5729ae92943cd61f4b05d9a92a3cc6f44865cfc7999e364fc358e2934b8929f64f88ccfe367313f9a93f49865a7c65cfe0e97999310ee918930973bb2e5725098a56cb4491741892d45339fcd61e4941de4a5d08ccfe4a3cc496b73f9ad5c1de934123e9aa2f1575cbc041cd64b2f658893e43390e4d597259984fe4b2f13395cd49a9414fd2f2387bdc505f24fd190de1ad2643cae4a247254ce5b13)
(br 150
(k 7 5 12 0x2fc8c0d4eaf344c4d92f8388567ccc1dc754a96c26c3889b92a544a97e461bc799dc3aa229383b1c27f2f999172873591899c1c9f87195c4427f4faba5633d3f41cbf230b5d246e9fcbdf60de9312b4707741d2b3a892c565ec71254790644a8de612f7da0c23d92cb222919231bd3fab84a99f23959d4438ee53c6f97a2226c67cae47257b92b13f0724e45e329592e266d)
(k 8 5 14 0x4bc8f92541cac93fa5c7e524d62e26c4da0c1fbd433c6e0deae47d0f4b9dc92a3e4560e9397bac94832c9e26eaf2597bec65851a4c6593c23cc765c565e8bbcc79a5e3d62e12f31bd66b1b0714b8cf07797cc4979624bbec7d92e879ad074989f09b9293eb109b928f7a4a5e3e2372f1359793ea3097a4c9579a0ec70a352e9e4d4d30f65887cd5eb2314b9293552e1e2563e48c9ad6dea0871dac43ad669211ef72a6518cf2975383871798a2dc53587cbc31e0e4d4f587c8d972b0f94a5461bc4565e3e6468923d963ec4b455071460cf5787cad2713))))
(br 125
(br 123
(k 6 5 10 0x10f19ea8a8233e56638a089d3ba564a225258986d0e28510a31f125514620e4aa50de27aef419a62b2319e448956490722b3f439411071df23639bc8a94620e6d37a1e5b11)
(br 150
(k 8 5 12 0x282505bb2f33c588cf4bd2b998ef7e891bbc33d2f36cd48a5144fcd427ca2bbe475b0388fe7e4fc36c8dde932321266d8ad1e4e73052c6dfa4648acd453d4783a375999852cfc2266b1b23741978890da8710e2b32b379c62241c4467f3312b3a92452871ac949077b1d6562979b646970878a8838878ad65e629f3328e2b2b128e8799cfd0788883a562e3bc8bd1c8889f0e26fa7cce462b6399ad3389b1c4642b6a58bd065e48c398c685082439237a9b53e2372f113978499a4a544e4614a838b914a3a1ddea3)
(br 158
(k 8 5 13 0x1194440f32b77c543f632037a4e8aef898a789d77c8e2aeb129a1894d1e260fd8ac465691b1c6791548cc0c469e4649f13c8ca235197ccc7592f999299187913a274f3238a8f92763213ef906f28d26ef89c9c4984b8cf21cab11b18cf06f949e5fa3e4398df2926a0cf399a6536d3d53b0f24a28b0f44c564bb19979191270f94842d644543d999194568e699a8c71e44ec6449c4e461dc89a14c912699a1c9989544cd2fd88cfc0cb2b33fab976322745510644b2c4190ea10eb4ebd46e93587869518eb28d427a916524fc3c9ea971ea33d0aeb25e77a8e46112cf32499a2a871126793f4dbf6231b)
(k 8 5 12 0x146438873b90765895cbc4ae7f0f44d272509b4190e41c97d24ee3ad132aab2c3d272910e46c95a375906b29cecee28c97225962247112987a7ec949c548b8cf22f638c893bbc95c64638ef51c5c65a8237c3e5225e4564f1722a43d2f39cacce0cfa1ca48a9de679574ae5f491962962a29623418d91b22333236ac8a52375988a54a491b958871a44ba6e22294a3a0e332f0c78891b22263d1e33139fbf4638eb1d6879284be7eeb8ba262251308924c5a2ad44899466726a25d6289cfe2a14b2f1975522621d4934c542273f43c945899e97cd636dd0fd2772b26641e1e7ccd448d3b95c94d24cd272367e92b45d0f928850cf8d93f026910e1265d3b87921e710eb2e879299dd2e1067723287a4ccea52564ae524ce6af5979151fa52c66269d))))
(br 55
(br 137
(k 8 5 15 0x49a4e7bbe4c71ba4e84e9e62a31e8f191117b875a75f2374cf3d0ce4450e3dd1e3ddba52496904659ee8f3691111f2325af752cac1ad063f68e3ad123ac88c1eda2149694788b1e57171de0f36d25e2d89f478bcaa54c7bbbc11e5505e5142be6623e46b11e7926295208710d68527a4c4e6950f987a4649ca6c8c7ccc50a1c4a38d685262a392591a555f5712651c98cf52acb44463a4f2d07390887a558ef7838f721e9d21ca294918f2d98a547ba3c988e24965add0f70ce8f3892d3ca96562b697b1c528ba791d64ae1e256a52da7452bdc2153b8544d0443e568c9070734fa56f90894ecbd17938f71972b15d4b58f2f9e93d4b49ebde2333)
(br 121
(k 7 5 9 0x374eb12a2555e8f9454b51f0dd95c65fb1725621e3e4948fa1cda4ac8fa1ca0a3f2f7e829287958296568763c95ef1524632e4a2624aa3f1723f25a987923e952964966aeb25a1e49592b1c4958ef73b892bdc92a5a95049656c7969ae4f07)
(br 145
(k 8 5 14 0x12e4458e27a7913b1775be44a85b174389e425b2ba5c944947c8cba5a4f412d89ed06429509d9092d4862e855793112d58c949ec9c369213c91f3d53a8cccd2e4a436ac425526af14dab9e453d2a4b92f4952648490cf6672d63c1c4191ea885464a9496d213d4f22c4499294482da4d1e79a6894abd339e81dcb69ecc49786b1e4a7252624bd0726aa58a597cae4b571299ec7c9ea42f54ec3c9a96d0b6b3e5a8fb74721f3318787acf6224c51f0eb2d2928fc549ec44446da14a9d98c3e8223c95c3d1123e47d2b87a22a50da26d061746d478839e48323cd220c8f2229b07726c1d4b6d19e25a8f83cc64af7)
(k 8 5 11 0x4c463c565e4c6830f18e1f321a992d88867d147ba3f3187818f4ba9c1cf70cfa184ab3c889b5270f92cac5065e12b2d889512a32f63867ac44b98e2559f3d11e9792f9e9542c45536d4494a56296cf4f5f2798791f0e692b3d2f0a6cc5f30f1121565b117bccc1de7923f2f2662872f27a276827927aafa1e3ef98a9252bc3bc542fa4a286778fd04a98af23f21a092131e67298382be6b4b13a2be6b2f27a24a176632f54d3b4187821e3f2f24297d4c41c8620e5d908cf8fcce2eeb))))
(br 139
(br 34
(k 7 5 11 0x9194644ca31467ebd4d6891ea44c8996cda21e7990f3f4f593abc90821956b622626eb3881ce6db69540d6f3a78fd2e8cf919a443e46f53ca3ca793387895cb42e89713638e747c1c4a63f4a147de63f62689758f51ea791a496a842e8ea227313d4da8951a1c508fd7989d28d0f9190fa7887a85122a6e721ea18c89aa466b08975bf5ea83)
(k 8 5 13 0x23f0711f83ac483c8490936c726690c3c6e91e7c88fd75fa1fa83097cadfa8763bcc679124cd0e33c9b0a57aa9e870fd2193199a0cce3d467c3d2120d5f1b0f51de5d4e91f3bc79cbd1219e854d80ae773d53a295fa792c5061fa3492f36bcccf0832a921368fd3cccd1e1dc3b9e64c666a383bbe63f411ba266f54643bc7dfa4f43bac10a6b33dfa2244a5134d08936cc444b3e1e3e420e762433ba6c3e4646c1e51f4d1127aa3220e3e3d636fd75a8c5165610e9f28caf3584fa24639d69fa1c7e8f251a3c7593a4ba388710ec725aa38f827a1c9f8f28f10e1d496a153ec712da6895a32797ca8e6713))
(k 8 5 12 0x870759dd4b1f4e94f1e6cb24224ec31f36a2245447c9c5790e47cac10e694ecf626f927646e3e32e664ccc79194b13aeb15e17caf2e9d48f91f6588fcccafc19e5261d66d15e9189fbcd23a79e51e2671b27eeb43c1c0c9979e43ab3e7a32c48cf26591f8aa5693034a469365d34da1a52f27a14b4b9f93d9a91326b419784996449bbc35cd647650699ea263bd3d44e471f4ec3c43c89d1d111e623d3d89d042e89d174e248c4fa0c8f36db4aa07191c44798e46e8da1b69a8f1e641e22873490f099bce0e89d1c8986d47c8e62f7))))))
(br 69
(br 121
(br 137
(k 8 5 12 0x28c2bcba9f32427d4657a947588f5187ec9d5f4702aa8b274f8871278ca9c4c54d93a7d4222a7f0499fc9f32cdc2153ef79d9370ff473dd962822552794b743f68e8a94f191419387fa587f49e9a24e712767f25eeb8aab55ef90afa2a361469f2be960b7abe0e57d4546e5f692bea324b278a8e71bc93a3c408de0d5273f4e6afa38ad27c2b8deaf13ea37bcac15b250f31549839a0495a4c569410ba9393c555e1faaf2943894a870e23f893125025d10242bdd3f3f)
(br 123
(k 6 5 8 0x51cac6794b251474887f3c8af23865b3ca09fc6e95a9137c1c3786f41c4ea6e4dcdecf9686f0af4fbe4a3b3e4b0906f438ca21d5a4fca1cc51b15e658a54c6769fc1cfe4c45291c4fa0d4715)
(br 138
(k 8 5 11 0x7e9343fb7407767bf47f49b2c2964a83883c5c1dc38b3c6f2ba2abc8390725683b3c41dcf4f9994f8d883b9ca78dd96850a7c46c9a4ecfe9ba4bee7e174839c53f0b61fc9f9cd429f15a1ce4f7e87dc5cfea7a5a1c20c498939fab5964949196856b2c658cb99c64a2883528ad65c95f226aaf1339fa7c9f87945e5b250de1ac6f4fb2e0e15e998959a54f1927f317ecbc0fe790f22ca150e1fc6793f2724b2f498831354a09f4d5bb3b05294f94cadfa0f27f7dd24ba21c43bf426974d2a3)
(br 140
(k 7 5 9 0xfd1337e8aa19f2b49b2ca69092d9173fabc8d89f3ae562854e06b142fd95a7c3f542a7a5a1c568f9539071f2ad2490726b09758e722e4199446e6f2b0cf3490ea77ecbc52e0614e29e56fd9884acf2cf1d6ad848931ba5d0933fa5679528959f62570367cb447867d3e6e4189353bf4d2a3)
(k 8 5 12 0x2d9a40ad48a85f61d699b2d2d37cbc2e87f29a6f658f910e5d4f887282529e6a21743f8ee2559ecb12a1fcf2afa3d2c16cd624cfe51c41d269512a911824ad9ea39694725697b3c75865c1c41d2b33a58cb196eb97a744ae5e28c32e6651d2df24bdd6ad92c249994e57883a5747125a09fca3a5420542285f69f10e204fb6ea9e9639c7eabc578d6a51f615f075686b2bdd7514ce5e3ac759fc7589b3fa1c3ee5a81a9420d4a8190a9f51c5c294dd488a551827d472b0cf4a8dd33d4725818ad848a53eca5cac529423742959e4fcfe921929113e57a965729087b58870b6cf5286b29656067ced2b3f99cc5fb1b)))))
(br 103
(br 129
(k 8 5 11 0x14f4a45193b908f728e5b110914a9eefb1ee2d9291177ecb4f245c52c849092188bdcca05b4fc5cf70590b34737a5523070697e911969350f34f040a9643176ec641ef354e93529a51c6440a67216e890a5414a57518a34ccb0a67214ac465b2b1ba11148cb495b74d60b291485172752a0d25b5192112e29b2b37be5ef251024f921a7a6a26a24c6b0e7596ec652112b0de6e9ce8a4ad1934c95f212b0f0aa48a7c4a93b2594834a566b164aca1499a566f1f63ecd24845b518914abf42a89fc94b6253452570f256c615f4590976233d)
(br 125
(br 73
(k 7 5 10 0x4acba1dca1cae97150fd99895996799fc64659fb0f095ac92b26b3d87c1c2e8ee4a894c3dba27e5d46427745a1c3c998c3c3e77079ebe47e84bbf67e4ad3f3f52a254999749f8a1cfdfa4cc95cfcba879ec44848968cb3f888a713aeb3f6324fc389429d0f24bbf61f2f)
(k 8 5 11 0x45c5f4aa1031b6ea848393f8c92f13f358db2c979ee296372d03f5ba794384665e550e3110772ea943f4e2874b8870814bc44cb24a8b88bd1652dd25e4a442cbe7efd27e0979fa54f78893f97cb4c74309727c7b92f118d9294d412f3f9ec461e1e43b8c6970f227ccb53979cc32e1e29e8389d9a5fa87ac8cb19673a584a89f6ed2c49632b987923353659154d6773d7c8fd10f191964fe5a10a50a7ca74720e4f47e93a698ca04a50ca5149150cd65e26e95d644967ef72562952bb6a541567e5c5595b58113e4949531cfcbb3d13b29c38a5d0e4abf62333))
(br 117
(k 7 5 10 0xcb0ac976772713b17038a5c438de730cb9087124a98a865e934e829a4c539cc34a549789525e40b2e6a4d64a5d9ec3c4bd0f09196246621974f2760b4a590cce3225c8ca942bd2f2f266245024ce4214f338cb9e3628c978a2a066651c662efd)
(k 8 5 13 0x12f29485112113372dc443493d88bdc2166a4d4a59d8fd88c3c3c898974819081de7b15133498974ee224a44893e25e9f111339da0636fd7784fe5b11205ee1ce3dc9a879a0c6cc7532125086b4fa4c4f8b625417531909fc1fa5d38a7dce0e20d2594a8f22552112b313fa4cdf338384adf26f055257253f67b111ee9d85d1e4c6297190f26339a043989d3b92a0ef193c937455194bc6e8dd2da5d989291ba98cccd24a43ccccab3d7c83f92add1152e9233d2124aa766a29d310ba1b27498a833b9084a6da0ca6f1dcd33d2764f4d21e43b8594a9a652dd0ce3b92a9d95a4e1ecb))))
(br 139
(br 81
(k 7 5 10 0x7f3ac1a4f21a43489a3ee26651ea2e9e4fea515a252fd6094a2b47aa2b11295de0ea3d47a9fcf2ad25629c9b9bbf5d60eb34a9c7c8f915b159d9fdf62564454f190797c9d6ad89a1c5287f216225dd090f9359493a87593c447e8ea858992715af51fdf63f52510642db43aa443586086b52cb45295b4d898a514afd418fd2f996069f)
(k 8 5 12 0x10f09307908379ac0ba6f35a965e1dc3cb75064dc52b9c2960e6f898af1bc26e4f438df330ee834d9131fa899218da1d4eeb10e378873f889a04978ad89a1d4e0a79f9072f0a11ae4e4fe5f134fbec8383185d52c851e29e478f2194bb21254de46521096ad0f24aa94a28fe41c83c446f1e6421a52b4f08f41e8a195ba23313293217e9755e1ea6520e41dfa6ea44329744894b52852ca5f2205ba49d1e244af838529fc4ceab3b24a7e8dda2dac56a3c2754a4cc38ca68b072ec4d3f03))
(br 115
(k 8 5 13 0x112256938a83aa044ba7e36fd0ae1be6625c9d9126340890ca4790f24aa24449352331194ccd270f07fa98c48f208d130f27d260fe256221c46f4fca497a7a1bc95959d66707129999298a8a510ea74bc4fd06af8d84d49492b2b09d95d05272f0f54ec84578833f843a054e29c4acbc1292ecbebaa0b2d273d8795b2427f1cc4a91525321255961294f6423cb2e829307f4f5273383bac295fa3be7a46452c84f2136574a90799c0c4f656283218388dcad4e27c244fe4cd3f210932ea4e4ec22527299e849ca53b90c3d9620e88cf60713)
(br 79
(br 129
(k 7 5 10 0x2b32b14639c850903fbdc2ac4e4a28c154d6519963229e2b5477790cec898918389129546224569fa65246e241ca30e26b0aa5d048d3e66fd2b6760fef728c84cac83a44eb11182839274e85b08a959c55a3f489a574d2a707908fd20e91107a29fa41d2275123259e80b695c1e8aad1fb212360b65535a4b3d2e8a51fa7f20c911d54729)
(k 8 5 13 0x850f588bdc52d2b146f98a87c9d62246d33266f92564892906fb1976672f1539993f46cc72183b2c24e5a20ca319711196f924cea3e483d644b0977e9cca343865c6c8da0e41dea870c632e361431b27b074392d7bc46a62533d3dc4ad467cc54659074393515af951c648384f60f334395914b4f518a37bc46762224909d13b191127ca7b112e929232ad1925d24ccc1a94a910753293b41a8c294a1948a714a53cae3229533052ccd0f3f88bf65efb04b51243cfe224446e86ec967f3b7c84e89d9ebe47cc9c112595085d21d0b3f97887285114a6360ff290fb5687dab49248837be6672f093d4e5209e55063388fd3aabdf26b07f4bce24bc9fa373d318aea7a16cab072661abe4ea515330e21ba3599be41336e9c60f2194975961ba12265318fe41a2485111489d54713))
(br 67
(k 7 5 10 0x3bc2b6263ed110fb3fc4ddea30f78889fc468229f338a83de361f3110d3157d83e62aa1899fcb591b9a9357c91b8884d0f22cb74ee4452b3e55b0f51cec3491b14f3f0574cc9eeb4d82ca147e898c3c95d547d91b87cf4ba6910a1f61de1eeb3a87ea263d34b2489877c55ee1ee8aa843d592ad879e5472f)
(br 151
(k 8 5 11 0x25b271df5f4dc84884a26570f04bca6663584bcccde4fd5f1be2627a93c45de13d35ab48a9155067a5d05d2f9a42f92125e529d87b2c3292212a5f538295472d18253bf4d226b0f4ebec0e3294e83ac25215683bca47790f21e632fab4838de26a81878774a53a4548ca6b0f9bcf4ba1224a8ad26c3c3282b61e771697d4615a2525d9e9ac26b3d54e4a530849948e4b88c9767b0705d378fd2b6a64dd410de9b974950caad9ec4d5eeb)
(k 8 5 12 0x1090892ecf4fd0cb3f95f83206839371a6274d11283844a5460a8e5a22641df73f40e7a40c60913130de4492efb7ec4412f21998893e51177851cacf94249e8b99fcaf9be42257211eb3d57c1dd61971141c445153fa8c304fe779d5f620f2d14a2f8891d65977a8e060ca5262a1bd333e5967f1150be44964dd51bbc1750775abe27290dd489032530f21f2105d9ec1dd640c759f2fb1150be65a3c4c7d8a58191340e235f27a4a417e7b41758691ea16875a2522174d33d7d8850d23f9d4164be4adbb2989c3d460a3bf623130f9445157d89f97c4f4d2f9898951e60e7f09593bbc263359e9352b8139a4ea4ad3548622224dd27efd2bb134849896383a233d94c3d973b))))))))
(br 125
(br 73
(br 81
(k 8 5 12 0x44c91a53092524dea31512f84c943fc2d8eb3ac9612ad12f87a4a4bc92a1c87a5f2984b74254ba464304bb452088734cf444cf2a8a5a12d88cdd3e4447e9119eca61e46496c449e83bdb4bf29232848dd969fe8e4f412594c26da9f91c0c929258c8dd1ba730c949cee42db53e25a9e94b110a596d2dfe3d469282376a21e67aff0756084a852ca5baeb44cee1f2b15d3fe2a1a4dd0f53286d438d351338634a487d5479a7e1222b2722279cdc9d93b9189bc56964554b99bfc4392334cbe5b3525e4f6a21a4758d35192911968f94548abad0f4388a95a43dbb5110f7e9496e92743e7a0837921ca67914a49e2a49d119786b24e5b91cb652ef)
(br 135
(k 8 5 11 0x4fc425353be0c9f93a3b86942535379cc848799f8dd42439cfe529713512f6ea7b71399190f26d25ef93abfc52cee129a5a766a2533d778972523fd2c99c4e7f3b0c627f250c667658569ba2acfc569bb0918212b949c61258a5c398d64ad2a6797a9c8884e9be4a12b83db652455191519a92b8aa32f924a495ba7e87727e7965ca6962a65967e2766a1947705d0dcfcabcae96671fa495ba3744ace3258490937484a766a970489c551a292513b35849ce5e1944290e5512a16c25e5f372eb04174672150e1a4a14acfc659299d877256da9d2828c8516570728b2f949e67acf)
(br 129
(k 7 5 12 0x1fa553d15a2947e4f491919fc0ba7527a5887593a7f29020cca36cfd62971227f1254a65a1227c9d44ea5b290ea7f89dfca61cc48a5c369bab183a7c48c6f0bb6d1ce0e49444ca41ce0f23bc883c8cf227b2511133cad2acf)
(br 117
(k 7 5 10 0x10921c8ccec21c2767a798a93d8cb3c27acf298b14244f4a79fc651365828e7f9fb2e0f29077b2cf23bd6227f3d8c87f2d694ac61227ecb89c8c0bf3f659414a46f899350ef3f26a7e8ad92cae324dc6e95b511224fd5a751bb290753b84e9747337a6c3282e8e2974eb3e132f)
(br 75
(k 8 5 11 0x12b284778f58392953ac49d911679237784398c797fcf48ca124392530496c449ac24e24b4fd4646ec25064d433e6b094653b2f2324468a8487ec447fc6509a9852c65094e8369fb191060dcdb09107948fd1fe91c559f3d3c9114552b2324651529a841c48e8ca250e0db190ba494730a65b36ca41eb2f99cec1b63207e6d94a9d633f09d9a92f9289f2c62a4bcb18c891c1c2ecbcea46484cbc4bc7e9eac65327)
(k 8 5 12 0x38837c1d2acf18c84a7c255094643892a454f367678dd254c64fbe49d865d1d0641d2a2b47ad247e8b196c443cdba649431374943c548a99719ac84f99f11454af9196795a3d9e87ccec3c8f99db2e273f056d1c8727acf8abbc649de3484668f3d7ca464bc2c4a72fcfc3e65e48c7183a7c3693e8abbe52095959bc44eda44ce21bd3a9f7995f12b3f0778388a9b4508f24f48b5f0929e43c994db479f9decb1de4a4cb2924fd5af389a7cff27))))))
(br 81
(br 67
(k 8 5 13 0x1b54b2d23642c442964a2b4889444da162a4942262242cf5f222a8da8492a369ec452da38ad1126ecb41b512999ea9f228633bc1b4c6f90da4ace6dd53bfc4cc42cdd3e0a1998a514319143339ac54295258da56dd7fbcc1bb0995919a58dd8d842c251375842c249e9bb1b0d87aa5aa522284be66644442c2442b754e44496a9484b75ef2f1d6968a114a7594cfe3e49690b1553c5c17dfe29f113744fa9f159692d24b694544665a4f6d213e8ccb62b3515a0d3259ebe6662848bbac44942f929e4fa2e533f822b2d9ac45ef3b)
(k 8 5 14 0xad212f9044a2aff969bab12663b88ba0c7797896c5cfea513d9587f9287eca5d64a4ad2373d918dd1fc1832f1fe5b175882f8ff4da543d65e7f8a67710f17cf37e8ff6ea24448dd26e99cd5fe226fd11ba0a562e7f5298c1df2394a763a8f32524563616e5aa514a2323de062da942fc24ca1ef3b7a914969ea7f83d622c17e8f51eb2322e3d5fe6d13360bf4be75418444b64ae4a6d1fa16c3d6363d65a6d919d4848dd7b87505b8d875849ac64bdca67748848c91915966b077212cbc39743b877ca46e98d2e4a465c2432e13352531b2d9b41dd11608cb0c694cb420ccadd848329fe6d7a97c3fdba4b5352d3111092d9141dde6ff36a44798fe7b820cb6dd96a9512237333dc5f1fc6e8dd45e06376124b4dd7b8649fc64bdca6772120f591cb4fd3aa0d0a9f))
(br 77
(br 103
(k 8 5 13 0x4ed110814ecd46e9114f66e4f48a9258894d033f2224648a87ed647ea9623433189d3987f1e4a522281244969119e9d6460ff6d21ca1232294da9e8874bd3b7ec4666972862765e45ca490f1542897c948acf542eb14216c35c8c3a881544849d6222042e9d542634b84ac449f39840a5c978859f9cd4e1fb4f10eb110243cbc84843d465a0fe8750b744fe7b2529c6c4264a4b452cd44e842a44216db570ff3b9bc544d50a96c264626e99cb49b9592b25d9ecfe22f7)
(k 8 5 12 0x1d72f08ba04639d4f21d54e2053d0f54bd0c4b9ac25e974094b331024aa9cc6ff26629c5299e360ff9692d8bac4fef30959d45298e6612b277990929eabc544a4759de6b27222212f514a9d9acce461420797eca5eaeb8b907143125a9d460e7f09d4f4b62769e27b070dd9ea9e533f8abd7e67238184de4a9e829a04639ad7dee6f0f5938c9063cecb6dd83853ca6363751b1036e91b538dd1e6810f336a0e667327a2946d968194b72d22f036e9fd6229c215eb279792524a4f60f5f26624641bd4e72f0ff3b7ba7c639294b8ff798494758dc5cacbccfe3ad4e31c3fcec0de9fd64fef313f9e90727f3d9687c95783cf64a27cac9599fa5c92906c78a8f51eb590c652e0c9f8da6729e36ff0da52925222ff5052e18d412124d636a093dd72f9987f2360ef0946c4fe5b1136cbdee87))
(br 65
(k 8 5 12 0x630a68716222245e5ab12533d1629732891962ff163171ee3dc63999d6877aa9c3d4f31e644c25624ee264bc88a467f0da1d5963f5191ba65c265f334b884c4c7f0aa42562cb0439966b119899565a21dfaf3638154ca4de52cb077368dd13f14a7f2992965cb4cab18187f0f5204d64389e96e661e642c4cfe9d10e898cb3d6ba4bc9abcc7a9472d9e733969b43ccf5358f54549743bf63648c43c6c3689f8fc3747f3384cbdee9f)
(k 8 5 13 0x1254a49ec8e06cf09ec8d9ea71d627ab163a5e246c70957c8c79184abe4e67510231cd64a98dfe2c52725a46502c77988d994329d422a1d636739ea14398d6816780f273979117b86b0d6430ef2589ec95f242484d4e5e733ab3d2e4dd1b07f9dccc4d65249c94c6cff230978dada1045532863ca4dd26b1b48c0c1bc81999110a29135cbc14748cb59e226524fc6b1223591923247150de9fcf4918d618c7996c6f4493b42cb58e1373692393865818f518cb4082cf0bb2929864d4c48c8cc71b2461accf2469b9b65b093fac41d622949370a74718c40832cf43fdbb2d1539bc25126b6393b23656cdc8d93b9348c79871244a646cc73f3fc4d3ecb)))))
(br 81
(br 132
(br 110
(k 7 5 12 0x25c87b2c8790f4aca99ae2623e9775cbc4ad961e43acf21e4d6450caaccde4644ceb97d7c95897cae1e1ac3e51233cae06cf22651455513137c88fbac3b85344c3e57291290630db29a2be40d6f944cae2612e9bbfc495373592d23e5b67c8e069f12d95842cbdd610b2f3fe3687)
(br 86
(k 7 5 12 0xeb12551606971963a81c96d1e4ac94c6ccb12b94875a59e61748d9b4758996d129f2524a4da3ac5b09716eba75928879942448a3b9b465887c4cb6890b225c64bac6247cff259d656247374947cc4c51e522229496d121cc9291e244a66b9192375d7c4ae5252e471f0caff81a4c3c89f2d814e3ef91172229f43cb72b898f5456361e623ec98bd55d687)
(k 8 5 14 0x2264a489c5eaa3e51b4fc7c24a6b3a87525e918eb134f82ccd44f90f919ff2b67b2c4f843cc421d92eb8b89f91bd44d4ca33d2f1519ac8e1e23e2530f35a5c97935678a794995d61952505ba4cade621f2b10f959e46589a4c0be579192b25d9e22e5f256cf4288540c95979929824c596ff1254adfe3f982f312b1365b429034bb3cea3cccb1e7350c133cff35c0c60a3e1d43aa5dfe1a4850667967cad264c492853cad9ef34392b25623c3ca243a98ea72bbfc4ad3e49879196c9253279192b6788f0be8911f448891eb294f86b8bd6c15dfe24ca7c952b358a596c3fa96cb45d294fc8c95a4a4aca5c96f2cf22c0c948ad9ae5e4ae4648c6493e6b13f2b8bc4c418ca1d5121064b233253589f224449d424cd7259584da0d2553bccdb2d)))
(br 83
(br 67
(k 7 5 11 0x1b47e917969a4852ae1424665afda592f7bcac7fa2e182751ee6d1fe14c399b5825b95c4c3cd1720c7a9266d60bac33cfd3750a19e75934d215b171fe43d370b2831ea7f96dfac122eeb10f7fa224ac77c44b6cf3a90f10f2090a43c87c5cb64b26243d158fb248789b418732dbfc45e5a4d61e21e5b2bc44879924c498a0d113262e0e65b0d2837fbd4db1b)
(k 8 5 12 0x43cae831fe3ccff8d9ee07ef3418633f9b48c89ec6c256cf237237f93779cb4ae851224ade630490a7a2566395e5b237f89144c91a5625617cc6918991f0f5489b4a692131c8c47cc695a5e36ff06b95895c8c92be63ef36487999c05b31bfd113688792e2973147cb6ff445fb1b2222465b8da159e750b62849a17cca3cd13304da1b491866650cf3299d221baf319e2a26ecade72d4286d256f9256f325617c95995fecb113a59d646444dfe7327b2395b04678cf328679a5e612b7f96c5f095bfcb6c189cb4ea93))
(br 139
(br 41
(k 7 5 11 0x33c2b5ea33cb65f1ea16d82830679a4a5b692325052b05232d90e1fb1f14d5294d13e5b608a0bf48cb05f3330c14fc0e7613ec123c60d1c4291133be657130be3f50a3d4fe23c989fd8211e3fb04479fa796787a8f524a7f87ab44ac296934b948f2fd43bac67848a169214a9685b88bbe562b441923039281750ea198891d248894d14a75ca5fa8722248d4f81a7deb1b)
(k 8 5 12 0x7597c206cf479e4969ea19c60bacca3d45d588794a9fc2d8ea40c48c4c79478a514b1b07952bacfe14afd1fb1103cbf54b030f23695af535a24535fe262a111f7c8a126698a3dfe5b9584ae62a125a19e6603acb49733958692942254a4ba596e2625288a847a82f9de6d449315696e3623c2ea85d687112242ff7a809f52c66a28dc0c46d0e97bd69a40c8fbcc44cf352c8c40c5b52a7c1fe5b48a244ec798a3bfe074d52a631929253ea223f2314da8a9436a7e06f596825b0346d123e5e6a50eb7a8f516d128727646e0646dea8aa7dfa83))
(k 6 5 10 0x8faa2eb1d6107137bcec3c9d60fe479e4a599e261d61a5967906965d443a8f3238795f1453c879778eb8fc8e069312b0eef70a5958f748c0cda244ea9f10e121a294a7f3688710334a84eacf))))
(br 101
(br 55
(br 121
(k 7 5 10 0x7599e8f25624aeb3ba4c9192596863a4c49a5b258393340e3e9508fa6864a6e0e06e9384885073a589108677a0c1c56c255e494968af4fc542053e4b52549c1c4b5270963cbc494676387cd04409932557892a044951f40a9c9fa98eb25663a3c97130812569b83883abe3e4b492a044792e2607736a3e2af7)
(br 103
(k 8 5 13 0x7ea1277a4c58d3d125909dd270f22a1faeb2be3e484a712e24485539cc3ca4e1f431d63ad075788f11ef721eafa18848506629528279b183cc852f0f07987a12eb49cac59d4b1222449592d5c58a97350bf21579d624c6ea542154eb124a2bcbb3d09158a13350dd988dd57a832187c8c2132b7584f4f2f97789508190a6e0e52c9492b67125426cf3513112e7949cae1e4250f12196c45ef331ba4b46ea464a25688bdc8493d92a224f646754b92b1193bcb73312d4ac942c64699a051f03)
(br 145
(k 8 5 15 0x125424770aa578d63c92b49626ad0f2579339b8af4c4499555b3d23e47c7a3b821a27112428198c18e423cbd454d3797848abe2725568af3ac92c0c485264950f579ddba44c92c0c06b58c0e12772da4954781a6711968ff1d7130c644d5b0f1076392b41e9625c4f88fa455e14548abcfe6312e63a3c3e68a79818594afb496e1f250f58190f4796d43cf3339ed7c4b91225d2615e4ae13130fe63890b1cef072421dd630f6e8f5135126c73bc1c8f90799c0e5a515191231326e1276b83b1c57d2c8fbac47e8b0314e494f22455f0f9eca41227f0d2797f890abc488911e55ac70434d55e25c931629163c9456cce0e122ad075a59e44d91eb11519ecce06494589dc9495b3d08f58d44242dd3592e5053d499e416d5a58abe1f4d)
(br 127
(k 7 5 11 0x13544cadcac6e86ea56864f626a714d2127f7c89e98e26544a8c44105133d2a2546222b4dd9e9ce569306ea450224a52cdd4554d96c4d3e0aa7905d1e686632224961e1fa951e65604544cf6267549b1c4a887cf4953188121f4d478813e53626c1b51f4d0810e68f8798e561f263cf4535f32b2564ac21a04c68f89bdca286d478834f81f9a49ea6c44cc69f6e8f93761303)
(k 8 5 14 0x25288bbc495d699c1c3cc4c54cef2570f4b8534da2565d6e8f2374b11e6a2376130f145928dd8493d1a66707055b1879424d21e52d426a7136382e9dd3d23277ccca9a66495ba0a77f256dd9eaea790a2cad414f60e28b2b5061f510ee141949ddbb0975cbc4a666098a972f63a4c0d6759784855b2988cce0e24b5b1fb330979292d486672911196d1e062dac7222948f94464aaf10952d8e2260651ca0cf623532669687546612212852055f2f89a7c44c4fc1c8f84acb44869b3d83a5e661213c890a569799c1c95c4dd62221067a4ba4c49c4c4b8b10e6514793d77ccc58a7a4453d9084792f293be665512e9e897a09e61ee7)))))
(br 83
(k 8 5 13 0x21439a0440b1c338738798e48c47c4c961fd34638639ae262047ccac4a92ce6750359b52215b3d2366b09b26a26c8f4d3692b46dbaf74098c27b0f4a83fcb42447f879b56213d589d41fe1e6340b9c46d2390831c8dfe3f431a2291cfcf98992314b3e43f98e9a15a7194819646631226b3ac4d8e9f06710f8d98c7fa3c484e63fc5395a156218c31a6c39a4ab106d31cac848d6853a8445cefd09d39c3c8790f32ac487891c64ca6b40b3c52c6ecac31c8dfe1f31509591c25d62469718cc723e8486d9587319d0294ac47e9ba0dd6799e7a958789ed344ad0912f9ecfe1e731f225f0f2049ed347532b1c2fa52eb89a4c58842b1cb10c995bde2a25ab115b1907f495f21267522a49ebe7395b2612097c552dae994a0a5226efd8c89356be43dcc61b4eb498ff57ce739cae26f3)
(br 132
(br 73
(k 8 5 12 0x26f130f241bac28a3bb765f0f24a8f90f888c70feeb29d7c1fca62572f25687bfc9625c648f4ee23e4ae4a9712e6b0cb1356831e0f2f3fc52e461fe267fd7e5a751220e2776384b5254bcbe661fcb1919272460ff536eb1e2644c89d744ae4b2f05fab9139291f13f4acf32597b75d64ad352b4a283fd2ceedd0790373bcadba1dcad31c6ecae4b2f87ca41fd2f7592b4bd376381e53a4969641cbc41b1c0f241cbdd6533b88f0eac724a0eb23369fe4ef30559f8679587321e671fc8a3cd0f13aeb0919dd3a1491e4ee9d75a5e5ecf)
(k 7 5 9 0x1dc2be5e9b3fc3c92f48d2e1ac1fcf29b1ee9796b3c3f9e613767cbd231b8c915e4951f230f747bfc3cc3f94d361e48c8f51ecf96ac447cf323d8e4a52e12999a5c4b65220de6c735879b1c429113fcea1e7331fe48de6c70d61ae970336cb5624b444488c8d8e892a6850d63752b38a068f24a1bb29a9896889530eb27296f923f3f919fe269f))
(k 8 5 11 0x2c42bd3f19291c0d6241c837ba6c1cc16c6d408ea7f4d827c8498bdd2ecf0963a86d41856c4c0eef340e7e1ae2641106256c73a881bce7e89955020d675102dd1473b86b409b5229f0c70da18cef1346d3cc548f963638eb1fe7e0ea9f15a7fa5c4df21dc48c8c3fbac155021fc5d50879d2c5b4ff233cb1c0792e93b54e4e771fa5e0e0ea504ef6331c94a5c3a8c727a7f89897358c713f50c7cf3230ea3b92335b3e1e93))))
(br 117
(br 73
(br 132
(k 7 5 10 0xabca6570f0fef31034ad5f470752144a5ba79958948d6dd63cbc574878983755f139483755e1fca6463744acf2af135488a8d26565311989929524c72569d359be5f5311e798751e72320e5e48c2e8f34e9bb2f37837a5441a472f2464a48797b758e7723e52c164def3958979785b68f2b0778f88f4947cdee568709a9c4ee3ccbd3acf)
(k 8 5 12 0x4f48ac7d071e70318e3ce0e23f2381a6c41879c4c83388a396c5d3a897c3c8fc551908f81cac44e5241e8e97d4c3493a1a4bb3d3cabc8f92181891cf4b2cbe1ecf25614d90c8e066380c68f81c8c8ca2a1df0391b1e7a12b47df3152322569d90c0d9e17c4f63ef91f2082f99e8f3147263579ebe58f132a69592b20e7a4853d67c3c6e95e55d8f07a08af18e95c4d0715e8f8af8983bc7e0e4652b2573d87cbc4ae2647e7a23f3d8182f329abcac97cf61f2326e10797b1cee1e49d93bcc9ea3e4f49ec8e1e48448caf28af92ecf606cf929bc79895a1e5225648d5ef98a827a5b57d5c1b6532315ef30a6438af15f2b79bf6264f44d6564f67ee704c643659194b43887b594ca0a521c46d91a3e1ea7))
(br 77
(k 8 5 11 0x97ab4b10871eac91ea817e857cbc3187f43a85ba1fc8f89e87418b1192870b1318dd43d4c4eb3e1210991bcc45e3e3aa12cf1023cccf20f3d8fa1e4a530cf47d0e47d1723e739e64862efd40858c2646a71299589bc9d2b998e747c79a5f2b24621de633cc629e56f98a892c7ce722a928c12bc6ed45259abce0e37491bd44ad2f79a46771238f91f4eb3e1239c5364229a8f9ea1247c4ecf64b23818278c957bccb18ae8310615f3581a472108f819074b12147e662c6124cdfacf24225e90bd427bcdfa4644cd1f2181c9e2e6f)
(k 8 5 12 0x3cc4fde68713d819154250e1dc8721e2563e242ad9e49d12b25819bc8f93b0967a5c8990f425621f31510991cc44fc4a84d43d0df291c7d9e08f0f59192933e6b1b3683d66a47a1d3b0f147257418dbf5ce47c8fc4c3798e2268fa0656fd425e6a721222e1e43cc0e46811e687478529e5090a5299030f240a76460f2533bc5c12a778b9e612af32388ba948ba0658b74276833d919bd5e45c8d9177eb9c7391979c4c47a2e799ac9e8ea8b825a7b0f739e6b10969e91f26a9fb9d178c90f097177aa1d4e83)))
(br 121
(br 77
(k 8 5 12 0x94a5b030dd47d5f2f2c6648af9184f85b48dbb8381841e46af97c942560e47df23e447d2d98a2e95938499e496a522763e2764a8ba555e45d2522e92a563f9ae066f11f1f319ac8fd5789512afd938269fc5899c1929b9cf2f95bf636a723222b498d92d0af10399c953a49eb26f4a82b707224cf3a8299b49588cc0cda75accb562274495264955a1bc919691913a838d9cc56922af97c249a850a067f4089f41969102cf2765792d838751b55f27e074d0fe9d91892cd44f87f2568726821cda4b31c554e2472511f99a6209195d065a1d481903939fc4c4a625b3152a7496a1e4b0723e246821fdf20da9890e4d123a4c9657153783a9bd3525b23135988524de8724657152921ddfe2766a4dc9d91c9612f7)
(k 8 5 14 0x44cb6af40c4bd8e1d4939e55f2b052c9cfe05d1026d2ddb58e107389fc751ba389e55f4b19e09593c1c28eb6c9df313a0822aaf7cc9ccf9282464aaf24a12db6c94ee2554793b1c63903928af15aa3a831315e959394121d9e5b95833e97250fd3e64e44e2a99896a964ac7359bc4644dcda6563889bf44a8957eabc4b62625ea3cc5190c135c55fac795a9c3e47c9629f9389d21d9e33c58c943bb1c27df233e074b3587fb1caf0710eb2d639dc31caf18f3fa39339ac9c9687957b3e57090afa38af13e778b84f89f3b89f4eabe124545b23e9f9d813f2d63c4c2149f7b89f4251545d8f311034246f4fa244fa0645c98a4b2d0f98bbf58e9dc64d63dc98c5d0914a49457c26a62943dcee9d109295627b9b4fd29a7c7e9313281b50f199aa9e3683))
(br 129
(br 77
(br 55
(k 8 5 12 0x2527326a9e94d0f22a9ea970f5ad9f33d9086b1624a99e22ff28a1e67a1ba8f55d11af9074b6521216ec1e9b23096b24a298c969d5fe1e46304ac1e5a7511f96ca6470914a9e860cf65247c47eaea507a4f6861ccce59c96c854b5325a1767a0db357b896c8433bdc40cf6be63090cf6b64f5f27515f244a511f2b90d35fe14c56a041f87929a944b8ae8f11e4f49ec7cb66304b368c4c7c96c24f2751629e88f12223c9ab126634a8a0fd4a7915f18edaf783d3458883ac69a23f459eca6472511e3b88305b479346d08ca04db4d13396893e0e4add588839bab11ad2a11edd1073755e23c83339944191eff15a4a8ad91867368af49d336ea464317)
(k 7 5 11 0x1fc8f23f29126dd1624fc5c2056247ca51c92125ab14184860e9f6e858a4c6ea7e122448310667107210792d87920d5e3f8959222bcf431ac646931221d56d2d82da5648b74374b66d5887546d2b0da6ea464220d237ba7e4a53))
(k 8 5 14 0x15b3cb3c838752991e071a59e59e44488bfc4a834be4f2cf1dcac3a93d1d52e25b29223473fd8e6b0ea679212461e4833d1f24bab4122754f8b10792d9233d91c1c24707244ea2bc9ec3d9f4b3593d1d49f047ace6358875a58488552b49db6a8b0718e8f9ec8c1a67a4e87525646cf9587528a27642cf0eb4b1622bc94d2cd69113a1e55e2269ea7e521a52167857a52b113a274af3d91caca72506712d91c1d19678ff24ab1129a3c4c20f2d3a92d67d2cd61ba9ad44ff0957f8959195a750ee56ca4a292396b3e5709))
(k 0 0 0 0x0))))))))))
(br 81
(br 124
(br 60
(br 146
(br 86
(k 7 5 12 0x3f8c722a3f87f0feaf9198de632dfe32d5632c3f97465bfd0e7d1e649c65bdd53618cb47c57a4e99a3f532ae2aec32f6491f045a34459ede6afa38631dc618ab98c826b9191f18c7710ecb7fc2410f13638c60c69710e3d136313b80b71f8994113b919062a630a5c4e2e44c7f79a2d5e09b8f8bc79bdc25c3db1c8f95e632091fa4d7606a5)
(br 78
(k 7 5 10 0xab24c49cac479362571345d7e3ac9b10679afe3e4541f6a7191572b0f3257393e8d6bf4989b2dc7f96e575495287d3cc5d4983fa94b70fa79a4e72bf819b44984ad5651848b726cd29517e3ec6b5b9562062ca4c873e8348dc5b90e2c984759fe120f321c7a110fe4dc5c3ce4e6ec643fe2e8cc0d4a77)
(k 8 5 15 0x3fc931268b0936398c4b926ab03196de6156631fe4640c52626a088b3be2b3d1d7190a39e65b458ef4bcc72b49abc2acb604990e5b20c4d1963a3c498499ff1963877b2c979de93558ff116ef5b9ac3d9037f91f5b8f71e6415237b8bd5e9b043a2c7b9137d9963cc8ac64b8c4caf9d9bae12ea841a489a3e44e7a0424a2af17cae46ab3e879a823bee31302cb847d899032acaf3ce8a2f0fa8987ba8eaf8488bdf4832b1fe47d6e4155e9b46a548f8f33b8778b8771f647e06975f90330c8fa06294d8fb11f799dc57a3e3bc5c6188fc0c81963a4c4d26bf20607f34ced1f8a93330c484c7037fa6c8f93740d395f887257230bfa395e3ae3f17b0db4fa10e631ac7f8955783eabde72b28a35c640a7037f852e062f8fa6d1a2568cc4c24e764d937242f7a2c0dbaa5)))
(br 132
(k 8 5 13 0x56d37450215fe97c8e8a266ff15649afe2afb09b85daac3c2af456ea149ba8b031960468fa6bb6c3d26ab4483e8abb76aa930931edba952757e48c3fd6c1ed5f470459ed5f1556c4c0b744c4e5251d432262de06892262b6075515a05bd5cc68910e554c6ad89d060a3ac2acfa2251a1fe3756856bae2e63041759de2b1f11394887a3e8d2745251a4eabc32dee5565247cada3ecba08cb156a3a3ca3abd1fa4ab60a196ab15e9510f4996115722f3791a542543d966db4757a342265d498a3a3448c89d1d1b3757b768a51432ea2892462b5976123e5f8af4686b0d6a19dd3a48c8756d262b2b)
(br 139
(br 143
(k 7 5 10 0x22664929b6a0a3ac4e91b2313a13aeb29d262a6906d41a92254891dea594c798ebb68de52586422249b12b73065aecce72112eb26e26e631b8eba0a436111206391a96eb29d262aa50f34d85fce6da26ca4bce2a091abcc715469150f38aab50e12b9cdb43bc543bc8d567d)
(k 8 5 14 0x2dd2d2329a5696d75cdcaf14a5689bc542ac853ea243dce5d61f44e90a28512568619fcef150ee4e4fb0591d243d84693a695b96d284a6c0e8a2a33b17e91848cee1f51213a7735bbcbfc183254a4e9dca13fd262afb1395083ece4a6ca51229a536435b243475f8579f55a1d73918e5b9032062958ebfa2ca6da31c559f4283053eab416f270f74594afe9313155949239c8a6c5491ca4b68fd94ce55e4e42be8aa8c5676115918a5c8d39b69a42bd1a23caf558ff439f4998ef0ef7ed14af948632fcaf8aa96932b081d1e261127d11330c9b8c789d1d424cd371567d44d1454575106779d82b8febad2545226061fd5ea57e88d1f416f3723a564ac61a07377fd169b19))
(br 125
(k 8 5 12 0x304cb09d2b54550bbc22ebe9789331e8ebf15a6e83ecf465b746edb4ca24ebf32e8217e77a4c3191617e9322a84a693d4de97033d9fc21cdd40d4a13b3d1974d29a30e7b4b2761f49daae7a59375265ac9b8776ea7aa127a2cc0d6f0f089c9d0f3fc87a6615b5197a1c41a767a1ec17e699388d3ac9d899969308387845c4e4e19451dc35797adca5a56ffa6c64959275b92b61822556c90eea527a658ca939d90f4ac2f8ab5091349c9d7e1199d92723293337f86188d5bd341ec48ceeb7c19445b88595a4610ab79998c65a46294cb24f23c1aac2de66870694cd575b956937783b91d23246a1182508b730cf314a4e95f64c8cef490933186924d1648c13af35297c833bcec43b2cff15)
(br 97
(k 8 5 13 0x2fc55452cee530f21e294a4bfc459970f998f74dc3fb2c52e522832755d2432e2a9ec3c43d374f5961dd4ba4c1646ef1c214abf6e996126ef1df238295f2460ee65a4643568a49dd4aef8a95115b550da8194224cb36d093ab9c23b04999eaeef1452752618d4add19256b2e1f2b17e6ea6e26e8f1fc6e9de4e19e3fa2c5f8bf4ad1617ea56ec9c5157e28a7f2fc5fe1d1737818a514b3b0a59db74cb29a2955a2dca56e9968b8781975181cdc52cac959ddff190ce4ad0e4287b498870a6a512b257390932cca6da24c1f52643a4a745262a40e528936852ca4175035fcac6e943331925ba1c1ad6e853188196c559f41c25d5fa8465ab440cbe40cf33fa951713)
(br 153
(k 7 5 10 0x18d0e2554afd0638ca3435adc8a8f38c9194acc789aac27687256f38f8a5819150ff12f2b9bc0c438ff134988fbcca51e60971365a1d5a47c8fc54f712b65c3c5685f31a5647c52cbd8f13559f42846b067c9e93157992b16f2115a20d6f198189d9424ed5a870a52f91e56aac3f8a3bbe9281ade268b)
(k 8 5 14 0x9e9d633cab0b29365c3c2b62a8790f959151270f7593d0ab75c5646ef196918eb1d691d24758ab7b8ad48c296beeb7798c759e621cab2f8eb779de2a21c959eeab24c565ee2564ef382c7c0b7492569198d5e18dfe5282beb66b0638abdc16cbe294cf1f558f721448505638c71f438bf156c72968292a15f1531d246092b4ec7f5f8632ac758452dcf416ddea3cad5e5949c4c4a61e7789e86e8af15e472da4c879dc3caf8f650903448f3568a12dd7f4714221c44a4cfa16e8952cdc2ad5a50c849c90f5662b2f89875c54449de24d970f05d20a939d8ef708ab1962730f9dcac469393e88d1569d9f68b29b68294ba3ea4ccb44828e5b5797e931eeab296870ad49e2aa5a4c4e828b)))))))
(br 68
(br 132
(br 143
(k 7 5 9 0x1b6531306342adc4e55f2735d89aac26f5d1b4569431373736d560621c9f0fa4c4c20b69f4e9ec499232daae260da7d1561265336ab597051d612655bac55b2cc6123319471576b4f8b593f5f3fd262715)
(k 8 5 12 0x1451567988f25f177590a26e46bac2b5e7271569b93e14d1a27d5b2349843e46ad65cc45142fca3cbd3b2728627eb72313a2ae869bc546e22a2b5ff230dd10f33a2cbcc60cb9bd7465b7652fb10524e064e836a4c49c555a27c252ab9aa752a43c27d5621e5b3dcda1ef2f8aab5962beadc0d0f25e87d15bb2b055afeae6581b5864468ebf9594718628f5d5bca4aeb2c4f91a4bc9f13e8dae95316b9ba8ebf26e555659ca5e6b1479ba7cda938294732d4114191a6eb586d5f8cb3fd262a3dc5b08f7bc446ea6655446db61e9311e8b836a4e1e376864b1264cd0320655a4d1a1562acda936eadc4acb7818f30826d49afe8b13))
(br 69
(br 137
(k 7 5 11 0x1e65b1867bafc13ee12594230c3da857f471568a86d32e620bf3b0f79dafcd2c91562ad3a0dda2b0e06a512f3bc962947e8da1b9a470a1e8581adc51c4ae2eadc9d337e897aac2acfb339e85bbf42d85b559f45587d3bcf743a2c442ae527797e3e8bf1f65605e5b259053286938477aad0a1b4239f4528bf3ecac2f9154cd56174b64b02fac6bf3e9949293)
(k 8 5 13 0x16e9b8b79e8cb4f4296a2a2cdc5f8a56ec9d8703020dc34d1e67f2fe8e13e8332e5efb0834ade67b9470d2286932b256eb32dde4f432d3e559267d1566924e348c2a57dc54959ee19f191513199f2b1379ecce0616f371453ad1c56cbdf7111f63ed063edde0efa6bec2fbce4e2dcab20dd620c7d89d9889d3ed6eab4282b4f747508a1232ab14a18ca58abee763ee2216c5f94aa6a8b3713a8305bca69afb81c5c9892a4459e4a42525f9d86795cdc248ae4c4cb649d5861312f89513a839acec778ad7dc45563ec7d9a470857574c334c0d6e0ae3bc77becee690a67d119819f64c60a4565e5f08e55a145684662a5f708cb20a5f0cb3b9152fca4fa49498106fb5587bcdcdd61cec569ba375f7110dd8c8c39588bbed2b1bb19a5c0d4b0f))
(br 123
(k 6 5 8 0x22b1f14a88c4cb1a921970f958a53cc43b2e3e10b1189aac47c47b2d1327a4f6271155ccc8793314b237784fcf41fe924f8a193c544f8cb1966736cc626c3)
(br 78
(k 8 5 12 0x10f44c8fc1411f8abcc5765e9593f13558ab3eccc2969216e5994889a563edb6722ad194a41deab8994cada4e79cc47da68a39f43ed053182816e55bae92ef1562ae923e8759dd4b1f8ac5c558fa22e5f15713016e531334c0cda1f42d9171c252c642d94b1335c0d3ec3226918b70ee7f8a9350453fa2649ddf15c091313f3d089a073d56ca499cd5c21ecff0ff576771522a8789f5fcd44f90f94881a7e273d3e8879498a9dd4afb)
(k 8 5 12 0x50d0f888a518e3eab0c6850fd8796e2ad191de65cbc43d573d3eccc8a87b06995c5449e5711778a59dd332232b7f8296333b0ad9e911778856e9972b276196ef9894b959b61ec3075c7e2aa691f2946496eeb7e879afc5fa0a5f052c7d1155bbcfb1711997a5245d15252e1ae929445ba569194548ac8d110c618e5eab22218d26bf3ebec0b6ad8b8a5196ff14a931e60ee7d3dafc4692f1dc5e9baddf60ca5d03ab7606658a51d4b6630ef95a2e444ef939dd8611c3748e771133d844cf663619131f5f6bf22618c61c0cf656d037590312a8d222dd7dadcc22dc7d12738464aaa695b8b75fbec40cc61973145cea12b9bafcd2c316e3e89da1cbf0dd88addf62571132c5b9272961d8cda67)))))
(br 80
(br 69
(k 8 5 13 0x931fa7b03862a633f9132228cd14e12ba3855b3b3d93a8d1ba850933b85910a6311a4e90ae13d9742072b8883fcf6260f68d1470ef117e913468b68a1e71926b0f0f62368f170f62fcff1398984888799ee2617429b1717f133d8e4184f61998994898c321c186bf2ebf421ca68d308499dccb0cf5fd8c4196c88a333721c4195e8d0bf9884ee273132bf47a0ba3f887cf4bf2f89a97cbf26aab3b85f4e4a72923c988b25f8a7131ee3ee321ee2651e2e2fd1928f17b28dc4390f2989497c1ec94ee21e77559032ac7f5fced3a69)
(br 125
(k 7 5 10 0x5153b28b2f0e72b0639da1c7f856cee662dc3bb752a2550617c659642cb84319de6946d8c1767a5165e18d0e2fca2b745b9338c8599586597cd28db19844189b9d4694992b49cf64ac929e6c70ba4ccc21969a14ee622ef322f2fae92b7798d1ac112a2166a2542ea3224e2a43c45d7e3fd1c2ac6eef949dcd29d)
(br 139
(k 7 5 10 0x439d4439a44ae2a8d2b4418439d68a5692b14d1b63276a28eb2ac950ba83b1899ce51a611373a8d2569454ac534684e4f72b28b19308fd07ba391b4d42abc525297e83098d1a1d48c97463a568d0ea1851a51d372ebae8ac109c9ecbf4a86122ae10eb438aeca4f63f9a4ee9d)
(k 8 5 14 0x28a6391319e79cacc68d2569d91579a1cb7111899e64e931223574adeeab07589381a74d2444ff156f708d95abcc13a87716e2bc5b453744396d1237b8b8906263ac21d8f13a3d167a51e325b489a8e44ddf4595a343b87798a74c32522a3bc23259232614698e2626f132bc9e8fe22aff44d0ef76594723454e262dd2387a55d624c871ee339fa7b0e691a4aeb10a1e66137460bf4ea3047e91320964693da543a865982ff3cdfa51487123579233fdee7b077964f61e64d61f319e8f51a6395a9c4e887ccd130694ecad0e3850a05d3fd3b479d4f731877cac6e9e677c9c56bdceec3))))
(br 96
(br 70
(k 8 5 13 0x4ae2f251239e909137179286395abc8490f0830995a4c26e4a24d2b1f2760698a9ae9207d57c25174a8a51f63ef30958789d416124d53d8f86922e0fa513d87d7fa6c1f46935cac9ea9a0ff318da9bae904a4a9a41469c0891a670945d1e534919267fcdcc76192c0cbc86b1d4630e15c488de4978879dccc82610c612cf3bc87798c4ed8e4914e927d01edc27d0fa530efa59a6928b9e8b8a673d27a5787d49de43d9091aca61aca0857c8c9e2f3e88b03f178f321293579f49222a7d109478d65334d26571324a455e648c4ce4aff3193d27a95c950f819251fe9b095c56936d13e276c7898ef27cc73d8890949420cf42f9167d0fe18cd66949bec2767a5249ec0de6043cee7ac78994709335b1ceb14a4bc0e4a51ca2c943ea8f4d8b93b20c41a6c2de9b0324df719)
(br 78
(k 7 5 13 0x8c90e7d014d069f1067b368fb031251f6c2496322947d0fa773ac52c663e1dc4d5258c97ea508994b9296e1226a5b458953b89ac647741a7c3e87d1dd067b819843b88b0bf22e063bc253e44c774383744c3b8cf1cc8a7d12a2325f084fa5b4996424d1e14a6d035c3d2633c879da2ca61f48741481867cee2e8b4d87f13579939499f4359e622e5f22f257d9dc8192b3ed1349a2d7e69)
(k 8 5 13 0xbf16c2d9fe3fe6a5117e2d9113bd143ccfb4957e04ee2747a2afcb29328a5b9134cd1640c411270f04dcde8b117d90f1271314724a2cafd2624e1e24d1388d14fb3d05fa4c4f4b3030f7293e93d40d2920bf492820e4abf8984d87b1250647cfb107035fc962e4548ac4492afc8ad8424e2a2fc25c9b2fe77799292417e29928b0883a4bee2a690998ff91cec91a6e937d84edf71517e25f3b3ac8620cff258b87f870a526d0c66949afe261131f87b8b90f2510e79c563f5d3e97911f79c544ee8a40d1399c64b2a6609b20de7498a8958838183dc5ecb49949a5faa5)))
(br 100
(br 78
(k 7 5 10 0x10315ea70bf40caccae6a24caf44e4b090da429310f681c94c088598cd6125114e107338f93d0af9ede62611f2511640cab41afc2bc89c0cd62bd1f2b1de120f66b26a8f961929dd4a612562fc9d8a72b478a723c478fe9b04f3fafd1629c9b0e6bf4a823e471722afb22e2121fe2e379894926aa57d97c9a91e950fe7f93b49ceb47c94ee69)
(k 8 5 13 0x145889111ebec45adc4ce3e26f0f29315348872c28b1869984d9134588bbdd262a23f1726612d2672697ea944f418e135d065cc69a6d3aab445845cf62610a531368b5787f07998ebb310cb7b88722e563d16f959b54e27c8885f849fe752561a62af324a4255a1d74747d2b57c5c3391579a2e4d63f811168488f9ec659fc43d9612b8abde3e3d5391747c20a12ad12b47d2379a9d5e63133a68514da1fe7b28a6dbe836c569aa79588b28e47c871ea9c4f94753abe7a0f55b132c875c7c7fa064ee8e20e3f252da111b0a3f6d9a9948b836a1c7b9ed4e45443b2c8ac7c47abedb2b1e632d1f23e597b8cb4596e29c479e68888327e274757cf4c28d))
(k 7 5 11 0x12616afc49cdd3d29a1fe5319e99c64848ef7dd5d2626eff21e8b65847a125b1de1170f2b99e9355826e2a8b94d8cbcd030b215c929071529cb624e6f2323229a123a94d42cad5e8d07b26d2a44c4a5f625606b7458a74689a9139ea5421e89a2cfa530c3458d71922a8c88cbed09949dd569d))))))
(br 139
(br 68
(br 74
(k 8 5 15 0x40c690d246d222270345ca434c14516222ac75894cde075d8491340c8986b304b71110384cd41a541aec14c28d2562add68191f23f039488da62ff82a742fd3e18c1f9d47da267f84f5f9a56e06995aacb617e914ad9216c7b0ff3bafc3b97e3d8ff0be4c4eebf34adc7d9313ac4ce2644cf695dae12ab4e8c1223370b6fb1061ad56444528eb8986b3edfeb79b9851b2d0a514aab033a26b7488bb96d4b419684cc97c6c5fcb56e67a442374148a962229452bec4e85587b33ceb5ba748a690eb34e240cefb5b94b4103badd230514a46c592665d636bf48c46922accf156eb9c822a94a2c0d110b73494a2941a53a75add23490eb9b91b88bbc2b76d88cac798ab7587931c7e52fd)
(br 137
(br 150
(k 8 5 12 0xc10fe64bac8890916e9dbcd6c424d61d416cf661258fe0d63d9335b494a675534a2c3d87f9ac2d9ee069f4e9140febf3fe060c463c8cb605b986da9f13eada529c909bc9651a2063d87fc0c56cd76d2ca7c4ccd216d0352a2d3b5d03ecaea5b792318eab3ae3e045a969b2b2ac988ab528529a4529e5176b9985c6676b14b41ad8eb2b6114f69f2d625e4f95eb61defd1e6668b258a6bfc35a7c1a54a8b3fd24758ca306de13c27adcfe2d74928aa4e4c7fcc448891819311fd7f4d999230c7b68c798aac81bae3e28b271fc5164e9f31c648459a56e671491229d5b89164c0eb66d)
(k 8 5 13 0x9f22cc91fe4243c92384a349da524a5d67db68c42c71f55963426b62add63bc2b69f84aad1a1171122284d247782da7e1323232eb56964a4a0627c75c0e135d09f848b142813f6bb6ca4eb81884c8c16e1248d6e226d28213f239ca6224f31506b652e3f050163938bf99a2eb626677d1583498894514560cce3227c8fd745b916eb9cbf4999196393b2dc58c91a4d1c4e87d1a51719428fd2932918c47a46465fec7069559490ff4b3da2d4208b5fccd05182286fb93c642fe921ee8a234294ad45d7eba1eca59a4592961acb29f4e939244c136ca6074d))
(br 119
(br 164
(k 8 5 12 0x349393ec1406b3b8fe4e47f47c8c96a2a1fe86ffa594399b0c918adad83f9b42c4d62c4ff1522b4116241877a59153da95fe4445d15688cbc8895b4456e590a0a52b7ad893ca493d062b4b12f888adbd56e857ec6c274959de2a2443ed76722ad470f2b79687d28a5d23e1a477529052944392e8eab1161ea47077a0a5e45ad88a9a4771e4a635addfaeb10e244ee156779394517c1ed3a4b4f2770b6618bf2714f26b638d99c9592d0be4550b37444418a2a5ba8a78fdc19ec1b65ac3a5dbc8615b93d348d8b64ea9b15156fd29a2ddfa85095d8dfb110d21c28513a695b86955cb4d627c2f9eca6ac43b877a587958a94fefb)
(k 7 5 10 0x44488c549996d3fcb4988792b65b5d22a888fb9692dae9640b71ba683ca4482cc65a889b44d6362dc4ae373526e56c461e1111ad572b2234323e51cb7369372cbadfa534b2a8a59444244a5286960b74b9bcb5f72926a7d891828eb7e88b4c45760a7ed0c4d68afbb28678cfa7add6d0c731968fd1fa9119f6d88a3f39))
(br 65
(k 8 5 12 0x1ec07e7f7aadcb2535290793fadc8afd11f52a740a52baad3a1a4214bafb0576787ac0c3fbed6e590fe1a55629632185ea457ea2c1843cc6ec14691f2fc872adfac71335f9057a8fd1fa851fe1254a98cb51f798a51fa4e9ec5b9095f860b8435c249622c9d52c6484a52425291288a82bd6061eaab2060c2f58d9ac4ea1c2231b16c92a57da7c968ab27dea46d4d14b96c25e67588f9829f16dad8f5a6ade061dc4256f033d4414be7508a873c8f50f54592c9105a488ab7ab247a8c14390312297bee931117e3f91181853222f525e3fbee9229afb9c8eb1e6ff8c9a5fa09122dfaf3156eb17e236b748c0c43834a2d6e45556454874fbee526d)
(br 47
(br 125
(k 8 5 12 0x3dc0c454a514a6bb183f9ae7646cb5a465f6f0491d6ea7f8c75f845afc5ae5a2c76b40e9a75cd47f875d04ff3e8c4d61ec294f68b3fd1c4588b27cae3ac7ac6cd622cfe445030fd0c788d8d3f7522a4566b61a3cdc40c93a066d16efd9489122a6d5766a0b7489b65a16e9112955a2cb788b1ea6b93a7ece4ec1fe4f4926f1116e4883fc9d6fa48b70915fd25fa4debb291162dc5ba753e0d240d6f495fcb440c81ca448a5a294914eafe9335ba86b13b270eb3191b55a2e5f5b)
(k 8 5 13 0x4a440d16cf207332360b7294d6075b1238d846e5b2318622d9e5b085649432d87b91dd4adc160648cc90c94d5568b75d24459358d8ff415352374926627eb709171baca60622dd73717e529e6558ab7589f27675b3cbf3d891cedfe14717e3d951919ae073b1033da2c45bae6f1910a968b3c6dfe1ac4bd56eb0f555c141b55656dd610b1b08ab26ba193759aced870f458919fef363cc4639430fa594d549060916524b4ad84d6ceb28ea4c16071f))
(k 7 5 11 0xbf17ec309e47cceb7186214675b87e8349ad92b7278a503ecd54ac34782233387b0c8193d7e26a4f16eeb67a2c56cd61e54a13cf61ac877d84f12d8495a8f206294f6bf79b1c16e963f4ff47c3fd23a4a6a857984ceef4b46c1d4ae8fd6ca58f6918b17a9ae060f647296118ea5722216303a784f2c4c77a9adf69f))))))
(br 100
(br 74
(k 6 5 10 0x8da7646e5abf08f0eebf95889add222572d539b41e65a3ed2d55a9447cfb3b92d4d8929f68f8a5a09dc96a3e87cad5625626e4f2d1367f53c8c4d88288b87cc41a65b253b83ee925747d56eb)
(br 79
(k 7 5 10 0x8524f13122194969dd0a2bc9d09d489dc9a8ee852fc8c11a83262858d89d0ee3597df7150ba0d67f1fa40d3a7730877080c0e6a8d32a949593114a98a0c42c063620d1f041c863645c048f94d14ab180c8e0624480a4f3b297030858aa2c22cca526221ad220b32929b357ac6df63ec2f96c8f92384a141228b15b2d2d91f216636f0be2b53145c9e266d)
(k 8 5 11 0x12226e3f2d2b47d97c8082eb0cf21e53a0ae9d4194f29f2d0ae9d48a945684898d4a1fd6eeb1fe1942f9dd221e4194ff5b4684b4190f1fc84ccd2908d994fefb08da69630147e46214832b43faddd66d03b8c35fa748d348a711382a7421f3b348f33b9ea913690f10e7717e87a148090a34d3c9887fa48af4683b17d5a5d8a831d24fd0751dc86b70693f8a4a1e7755a74276693d4d620d5e8d075424c621c43d0e5f3b887c951307f26f092ca355e292790be17d575b7aab5d61ac41a42fd21e6d1131d6f54782bec2ad3f8f518cd62ac9c97c4ec04ee611ea3d43bc061e1942b9dc61bd4fe202f3579e43287e9acc624b0144c3d51e45446994ff3716c17e761eb3535c3d862621d22a7aa0c2781acd4ae77559a54a8b)))
(br 60
(br 74
(k 8 5 11 0x7b19e3dcac67afc50a824e626708ef40d9e0fefb1fa57a4467a6c115227775adc67bfc5b8eb1d65595d1e156571ee560cf1badc758faaf4d82748a6924a968da4247d23e5fa0aacef2309b2fdf61f741a787dd06465749391c8186b1fd372392848dff419080d65ba29f487a0643c91c0e4b5d0eb8f84d98cf31e6af1d71fa7bf43ad79a7923818799dc3fa6c1b88abf7dcb6520ee8b2028fa567d2028d21e21e3fddd160af35cacfa4ac9b46c942fcae4ec7e2fd9e33c358aeaf75bf4899377585f96d6522729818bf0453f904a797f477dcb672a5)
(br 69
(k 8 5 13 0x8d1df151155091a3cc9b9eaeb5695c45503569fc5088a9649b46b3c2455e2fcfe0e49123896bec2fc8e10e7f10a692ed242be03098a94528a872358210956abc6b03e9e684cdd5a0fa79a12ad2e9fdd60ca3fa56eb2424a4ca4b48d8cc0d9f47067a6d1a0ee08e5b1de773690ccf48adc6792d496c294881d74819139dbf481cb481a5a2bebb29113107037ea5b192285b3d46785781dc42dde4a694d17607010ae3b8ca2f8571ecfe4ac5b67c642d87f7d85726c6796c4661e80936779d90f33c3da027f81ce4da17c7f1ea2b87d3f9a45b0570ab94bd47a3bc72771de17d9e1faf526c779dc86534871252ed04fe1dcae3115e1eb413f8571fd193d506358ef0fef33b9169243c8086d87c6c33c772193615f4d87bac0aec757c4c358fe20cae4dc0e42a5)
(br 99
(k 6 5 10 0x17efb3fc1762623d6246b043285f9297a9acda3ecf54855a1f46b468ff0d6fb4d91f3d50ea50ab23c862443fe5a832b883082a6cc62babc558ad3d97e3f23)
(k 8 5 12 0x24b1b1ac295867b1fe8323447c61b3cff338be1956e14a6b5fa44929065f87b2460413da9602c33fa6c244ea46a3c1364898c6d11ec15889d1371f5b8eb3cc7f95a798eb8fa440cac33f82dc963e9b529dc5892330cee52cfd534b23ac7b0eba79ad5e246294c88b7bc9b6962dcb2fb969018f846cbea511b5294d91c05ea3ac7f29a4890a6312270964114f6af07f7d8c11c26b33d6e1faeb2ce42963a5bee8f2d0ab75a031f9c88f1064896c75a571f06b4888508543cacfa590fe2bc853598c57922285fead04914b949b48dbfe9e4cc214fb1b0a594a0aeb2e855a3d270f67f08f559ac1f55e3f98c6195e1ac9d3f96646f514a2dc4894ac3157277d887122b706b0fb3190e9ea58d8ab2944e48a35addd61231b2942752220a9122adc294d63ee4ec310a4063eab919de92ef))))
(br 52
(br 74
(k 7 5 9 0x46cb43b9843fd6e48c8f9dc958b73bca5393da742dd4f949fe2fe0a4ac5789d3da9c4eade462fcff2730540d9ee111b5f88d916bf9b827a6c9d94abf2d8bf0ff4d8a55f96e5a2fc5391456e37110bf9bca43ad6e1dc1bafd4b397e87597e8f9dc4d9ed3a91)
(br 69
(br 80
(k 7 5 12 0xf309e592aa4cc81b3e964cc2cb3e735d0b6439fa4cc7b4ed247ea328a98e20c7723c7f7984d2721ec969d23223de65d2290513a4b0ee1e9743eca72520a708972d09d608bf6785375ce44b47a33d3a3accf1bca467c64b3471ea40d9e05d7ed262b1111b87829f754ed34f643c2dbcc3dc0d8243c7d8dc799f61f69d2ed262b35)
(k 8 5 11 0x17c570fb3ce9e83202989030b6fd2eca4a689b8f65a137250db4d0db2d2d86541ce48193923d3b958cf4d93117423e07097a83b93d7e9d20696a0a848652129b9888345420735ae9942bcb69b8091519e33e2a9b19e33d372ba4a3426c7b226a714e35add3a45416d9eaf22a9595e27497471298ac451ae11362d8cf418cf5f8cf14c6b1036796e830f667afe9e3d50370846d9f112361dc65529d7351ea1b69a96d3c8785fc6d9ee194841d545b8cf5fa7418e6a888cf19f375796e8d8483d8bf3686d5bcc43291a368fb2742ba36eaa529a2c832d7e8eeb13617c9d5fb3e7291))
(br 99
(k 7 5 10 0xff2468f9688abfc29cb68f3e8919039ad352d42ac44548aaad06293152564ade6c143a844c6720a275a48b12fcda911fe424ff8984dc24ab25a488ab2fabe461f49b13729043cade7098a87d92d9bce42272b30cc4478fa4dd25828d22a9c88a98e52588bf244f6a5)
(br 119
(k 8 5 13 0xa70609f51a671151fecf468ab579ac759c219c7d29cda8f1314886b21d1a2146711a30cab479b64e23488a9a835294c235862148712396d2c43aac3ea3491a5e52d4d2ca0e361222ca0dd6f51f67e8ba3fc7ebed3a1fc3f87fa5bec4148a43bad0647c36ac5567711a2c43d51b1b368a4bec7a9b69a284917e9135542e8c1468c108b1b3294b29a7ebad1b57d3c11b3548ee63f55e8fcac7e8913d88f55891a3e9a51d1f439deba2aa244eefb0a1a49274bc43891aad2df74f122f59692b202f51d63f8eb4896421c8a559dd3b2912da591111aeb538a13d833c8f42c9ca604575a44968875b92d9a8f45092d7587d60964ca2149aa347e90591a6a3d2da306668f9644387b21c31a354e234cf479b6561fa2ea8436a4455a74ef39)
(k 6 5 9 0x2140b6677f8fe3057e9b17e33c26e92ff60a3c425220a63f1fc1fd366758982830ae23d62509011b52223c8312932906a507e8f652a1212917a87f23e7b09152afd3a77)))))
(br 72
(br 132
(k 8 5 12 0x2dc4283bcd516f30af4e9eb1b11b27dfe44c7ac6d6e1dcf531c2367725a6b5fa7c726d0639aa2646dfe7b1498d84e91b352572d087a78ff4fd25e71510a22e662bc9f8d83296c2fe6b010be2fd1652d6ef581b3c2f8b74042b9371f16e80c9cda26d8e1d52a1eb1b11e15e9d3b96c3689d579ad3e1eb030af3e95a31d1a631314ad5e23f4b81ca5133dc8c568ee106af45929129a5c7c95919550632cabd4908d57cc411aaf45bd66a22d6eeb)
(br 148
(k 8 5 13 0x1ed7e2fc46cbe9f909f49694d7e8eb0b723ae91307ac6e5b231477ebae427508d27cbe1eaa716e83079c6e06bf1f82f91630e06bf3b87da968893552dea38456c444fbd6c68b26213ef547d03c1a742fdf65acbfa48c098193beecf2d07b5f99e2fe062dc7ac846796f4b778618ef4064e774fc6cb66d24e758631d4ca1ed1a5688d0d69c877919115f9ec4de221955e9f3e9242fd1617e8b16d5e15f4b116fb09f57c0e6a27c8d5b8af27c3d92d4fbec0b65f4f8af87cd487a3646d2d1498da7df7118a87ec442869e2dcca11a8b87c6c8088b5f94b1adeb0367857a342bd1a15f0313cd422cf63bceeb775816325578af4f98c16c6b0caaf06577add1a831ea4d835bbc9f8d82f9f55e7b1014951f5793a7789d1de654f9de4659)
(k 8 5 13 0x4d446c04578435b9fefd44c9a88d05fc451643bf46389bbbcff8d98e9e1e6af0ee7f8ff237117eafd3f1517e2fcef8d86b20c88afe06cf15e58a6a53d6eeb08d3587b15a770b71bc6c22b1b8087b0b67db5abcc689c8c2366a44e8e11a202af3d98c80c4e4617f0309b3e8b1c8d1a6322240606fd6785790e16eaf89d1c48513579fb1f7589f1ec32a951f05b2fcf67d14aad09b0a55b9950633c75c4cfa4ac9b3da349339)))
(br 80
(k 8 5 11 0x2bc56bacc10ea190ee1fc81abcf63fd2d67b84418aba388d4156e15a7f0ca77918469fd9e20c2dc5b994c67f0635b9ddd6101578654592a8d26270cb4f610a44e466082b4f63bd1dd7452662468d67b84b3390779167b4681751646bd4ca1ec12d1ebd51612d1ebd4b73b9944b64618dd64c582751c8f52547a84595cf638475bd4fe4542ddea7f1ba347587b2d87f3ad2a2468aa35c225a8d7a8f43adea9d2cca47a8ad0f69d9198275883639111d633d86f538487cc51719)
(br 88
(k 7 5 10 0x137494192436836a0d363050e1743da6c4d853cb4da599486d23c33e5aa6a7e3212f8f89b81d14479d6ad036a6c932d849d43ac9a8db4d8c867a7c2b6f5aecd44ad8ec123e0c69b8195b26c726d8486d0c2af1337a9157f827e3646e531588a1c36a6cb27d0823865a0fa0da1ecfb471cd363217c7a9470b70336cb61285)
(k 8 5 12 0x18cb63ad0e8f09b2d8fb41944808969951641a523908b4d88b29af54192426c87638c2103aeca4927d095a9452e3e819ecfa17e3a9ee5a20c0fcfa7b0f69aa5abf1c240cfa96ce4b22fc2c96c819138f9f43b8ea164f62fc4d89f2c96cdb2d84a5420c3e9ec3ece141a7e321067b12d3da541ec5b36a7e120ee2269f4784b418e47f9d61f4bf13e8f0f68381cd43b88da0c419dd3e0ff43cda5b1dd0e1dc3719e2fa0cf7093087f1dc0965b096f5418fe1747f3ba7c3b83ebf48fbcc7fc4cb6872ca74be8fa4c44de0698cd495a54c208b799093288b3dcd44b48499488a0617e128f309b4722033540c0b6fbbccb44da3e1f55e23e9b81d748f9311034dd24a48459ed2b57d766e5743d88fd24fb2b0ca3ea6cb70907d0f63ed1e923ac3e9d76310f57a074d9ac64928d))))))))
(br 129
(br 145
(br 132
(br 154
(k 6 5 9 0x27c4489f95b3c12e637a87f92d7c26e4a24a8f4ebfc1f46d6787aa3e932720227caf7b858d451e49479901bad7653371ea244b11987d0f34eabb4b928468c94eabea34f)
(br 74
(k 6 5 8 0x15d47d374e423e8e7d9492c2758fcb452e5a47d378292d8891f94c940ef2b13731a453e092c11ba7949abc4f81ee3e9b4684dc953a4941fcf64dc7e5ab7)
(br 54
(k 8 5 12 0x94db44ae73051ba24479a563de6e6b06365a7d5b451363e8494cf9695d22163459b88f23eb74e87ab0c96ac50a2445b1e42359e2251ec10fe33cae4166eb13583eac435a441ac7d5886b489052c512631828f4fd2447c7f5689cb051e51c23dc35b11e1e64af314b47ca42359e0ea8947b0418c7b3f9014ad9eb1358f53cc33e3f2d1932b2aea284ad63259b8abd14ac889112b17bce6d66309d105828f2564042b6b67b4ae3e257059bca53f5d)
(k 8 5 13 0x27d3b2909f9cc144ddba32c64a7d5b450ad162891265923e3765a25e4a453c92b4042b9e6afc951e4ac1f46f1f948892346e83da455a1ec890893eac46e4563882a8b370cf8f8958659f63ecf256f39c8abcae8b6b1621d58232d2b2572d12241c948a8f256274225964eab52b8f857e57059bca53f5d12baf8634795f56e3e304608892452e244b6630511d52244a3c499254b48a79bc8f7256969d44e5577bc15ea1a43dc153a03ccb5625b1e682cdc4992d2ba51d1f96b04b6163059b8dd8e1d47d06b3ab041d4d69105f2c4fa53d11448dc5b88925a85588891128d6089bb748d4898c16d124887d11ac128a3d3f49))))
(br 146
(br 60
(k 8 5 12 0x4ad052572928a163293e9394a54a770fa25cd61f4a553d8e1627d244a7a94ee451223ccfa64861ab4359ee525912b2b54a274516f3292c87d5342b5222c4933e9658e274450b16493a691226188fbccc1499f42b8eb1f63e3749d13a7d47c8aa53bd24a2a761fc9b5153b948244ae2b54a1fd6e5311e2b94ac307f79979528a5619f430c7fa79454cdff3b05894cc34887fa4cfa3bcb3bfd4a6ba49b43e88f9f652256a50d634a4d5e1f73d26d6e95)
(k 8 5 13 0x47829a3c9b4dcda26c8f1dd3a690b2236224d49d3493b94887cac579ec53d6d95b3eb67d0a589f15ccf8d9b6320927d0724ac926d9489591b4d9b47734a94298498f63ba5c29a0c1b506695282da3c418b2c15141fd3627d066d3eac44dc9da746093b4eca44a93b4ee54d21199b8a6af1112cbde8aa10f73988d358ef53d573dc236373eabcc62bc52a74d22b49d10604f964b7497bac458937578a54e9a67215a24c6b15d9b906593eabc5749509faecf6da9da76529111a0c29d488ad1222926952cb49486b4ad4a9d3b92ac9))
(br 97
(k 7 5 11 0x7a9deb59299ecb41b49a27c7d9366d94a747d8f63fcef3b8ef13737369e41e4f63f87a996c91293a9e44997c3d5368f3688f237291e4ee08dd5cb72913752e52c94fab44e9ee0dd1acca893f91113b293e84d4d61acf6c90fe793686912b96b24288dd2da2480896914a79df216e9e4eea5)
(k 8 5 12 0x106b127488b045155e3bc9ec6d6219e8360dac4455e4458210aaf3040c73760a36926913a10b3d306228911b4ed47514214c741cf692534a6abe42514908a5b06033b9ac6423749588162ff9e93d55e9b498ca42790cf4191e23c60a0d3e09fadc8453e6b011ba26b5741c667614b213cc274c99093d1ea52a76329f3589d0f2cf658f32527f2024dbdc799117b89f4eab41b4ca7f92ec13eccc1e49ea327b09596a324ed3cfe4dc5254d96d3cb729e254855667253c5ba56a24a65a4de8b117783e911648c18c8a7c6cc1182f71b944608afc4512106c18c9d44f5ee4466e1132d25aad12a46912c1a798c96a6a29f2d88818e6da6b049d8ca941ad624f68e1633d163279684911a4a90431cda96a9582113350fa649653d4eca53efb))))
(br 127
(br 132
(k 7 5 11 0x1331054a8956e93599935a884152f4728f358dcac6792d3743768b51958a2a6a4fd1e6f190cfa283da554b0594a912b0c1420aaca54b69b9d42b2449d582dd0834eac2cf96c7c1b562126915f88f1f496826e0b2d28a54126bf4de0a9d105a189f4e92b9ba358207d13736d7d1ac16e88f11e8d2c447a459f25)
(k 8 5 13 0x566562556b89cb46e84dd126709f44b06571114a12b4ab3cf32109b8b144d46222fe364d63e14a79908a2a9b2b13b3528a9e89aa8a6da3cdc58a0c60a9aa29479ab76321124d58311052d34f321999f43766e1ec99d3444b762609f2ee89a6a7b2d43c0da89a88dd112cf96c465619e4bc4464ab2227792568936889a9ea3d36932d044d1e57358d8cf19ea110a1d53395b244d8a132d1314aefa68ef679e6421124b897a3cb53514a4b949a8cac2369a295ba3d4a6cb6363cd3a9f8cb0c30d4511a7d07d6789d6096c375628327a3de768f813b1f4d99753bb849afc32c7728b0c5f9f41f58e89a969a790b10fac13692b256bf4e93d2fc418a5061a46ca6d5fc6e9a69a48c114d9589da492b46c2c66f8336d44908d22c4fb3d8c848856afe9a970c34da361361debf2d8891bb489fa6a959325))
(br 103
(br 132
(k 8 5 11 0xcb24a4a5ea24a4a5eb5b3d896ac597272024d64b1b08949841a343da747a8734e9f6531f1113a86b2c4fa0c67d658896ecac14f4ecd6329291917f4f8d92516c82a522766abf9383289d46b04a792529f4982a52bf95a2c14745997358c8bf53e4a26b1920a88d3e3626b2510592a7494bd64e09d2596e83196890912750613a4b17e933e84fa0d13298f89311246d2423d1b2511225b114a6f2b112649444d260a94afe566d)
(k 8 5 13 0x29a82ce44e85913f4982c7c46d6210120e9af30a3ced833536c648d897958972fd2bbcc442aa838c87ac8427507199a8dd47de614b2d08f0d34f96cae2212e5ad2b2947c608fd529624fc644ae7b113eccc7b8a12fe562fc1291ad5f2ba5d1e3620a9dce424e0b2b2762be572987852ca43d52b94c849ea4ea3c4444859948b79a883106c1a3c66662849d9358c90590d2c8ca0c8093b8d91941b044865622491484449229f88afe9e8b0a19084588b9aa46021ac227068b8c8949e43ca4f4923222622dd9586509c9b52b465e6792324444e896c4517196e9de8952b0c358639591130444522b13e89314d5fbcd1134835d3d1f1263e8bf2dd23059c836a94a1142bcc46320973eabf2b232a28284c345afe661826b1225e4d62c5967d95c3c3ad3a1227d5fc7e5325))
(br 121
(k 8 5 13 0x13b2b13f3726f250bf619fa212a7d2c2b2c33a8c352afc22e5a296b230cadc266a4252a9f9582969207ba386d52d3d1603f9b4f2a561d34a3ca60249cc905fa466add15e2fcd653c53c3c9ad7e6d1f857cec3dd069b9feee4a441ac53ea592c6ca688e1dca6ab46e90958a7cb64f411aeb26636a96e29d27a4ed4b4d08b449d62fd2ba6cd69e2668491eb11ba0fb3d6097492a129329a998c14594d6187d1823ca2c929254ce5b71229450d28b25b3317e1e5632536a9430ca15f87d42583359b86b1ec1ba8952b0c4ec243d92d3066684b1c23d3a374c108f528f74f3ea126d12ba785f449ba08da6abd8223c226bec310653496883a6d26b34f52a2e8f192b62fc75b264a4d5390f24e5054d6a29d4cc9c89bac4eb94c94fb1f)
(br 97
(br 148
(k 8 5 14 0x90b24f2ad0f25b8569e642ef05b46e968487b28a16d3a9f222ef2c87796c2f92646cea591572dc24da46d132364b42fa76269f0969b622ef5b9375f9271ea4b49d4fcdc49df65fc6c4ea662fe5a614bf368779b6961fc2da7c0dca145a4c36b244591b0ca8b4f9474f5deb712b45a4ebf2cc4c9a8b72c85f08b5d08a3ecd51644c9baaafb1df2b36c3e9a890ea12584a4c2fa24da4244266e894fa5c328ad1947b1de3bd1627e36774884b81fc04fe9b3c89692da5a2252e374907f1dca23290f14d45c4c45a1eefa591416d3a464bf2f86314b9b9226577cd512a5)
(k 8 5 14 0x8ca2413f1944adc778ef44cd41394f51215eb645292adb2577958375170f24a26b2b19325bbd3e665bc659fc4d92b45ccca8844afe122fc569fcacd465b5b0bf96846c95923bc8550896bbc459ee9f48d4e6e28a5911e9125a6d2ddc209598e6a9f23c9c97c2fe5b1307d4fa5c3486d256489dc96cd41fcd29b6489bd24969192fcd512a514926f3515b9acb5124f52d27b494d48d916915fb7677111166489bbbd6e44c2fd3b88cac4e6124f4b255489cb4db270bfb5aa71b2564e44ecf6261b49113d2fe26b78dd35121261b64a912252f05))
(br 91
(br 132
(k 6 5 10 0xbf9bca494c7c4191f3b882afd122334709b4a91294c7cf72d0ee495298f93711622d13295fa7451ebe4044fa26521298fa260a8d0f6494136af45ca66eeb)
(br 146
(k 5 5 9 0x13d0953da745f9366d0dc3aeba8f9de5313d87a3677a2c969df110879d5d705)
(k 8 5 12 0x10f2433526e1eb378d826e6548bae43052360ca9143e6e306022bc41d241a4da4ea24758708d21a5226d275125989ca48c8832bb0f0838c96e761e51926c4a494c4c5fc46da1a44fa94cac110610fa5ca5112222e95f3fd1e2614b89ca5de8945ccc2af478c8ef0832968f199a89d93bbccb49991b9e877d1e5ac109b7e85be774796a96221dc20ce1195220ba9d44a2c7088b3b88b10f4e9ddd611679079459dd4a274751fa6511177e0d12310ca4f9161de6513d77a34c191348a7451e367788309d23bbd175b44849837a3bbd1909d348a6a75230f759644dd3da589d0ef44bacb23bc3b93d32513478889ac9c0b73d4fd1e360fd44844d74939e8a61e951268d877abb558793546e4e44c7ec9c3b91124512ef14d89d76be2aa4e57f0f9d88d9dc8d88b46c4599488bbd2289058a7cf719a39b652fb)))
(br 79
(br 157
(k 8 5 13 0x25b132271925a60a3311089a24d62275f7b9391224ec849e93b1911152888a96ee06d41b869b1ba79f45292b46d13253372026ed3cbf488419242ca74464928d609051829bca49b9063dc528c6271b1fa1074f70c643de2637485a7c45128b26e16960cf537948fd1836911358829a6d52d2582e18c86eac420c5893544d6cdd22d3c2b653370a556a2c4e512f70dd9e89bcf42266e4acb453e5b392088ccb54ac188bec9ca522366b1dc29a0c750b26ea447b8c26e9f5620ae9b652a560882a369708d22d2d88a959325)
(br 163
(k 8 5 10 0x4ac84c6d2127a4f4be13a36b0517191ee0facb256fb19860bec4b583093d8c12444cef290e1c48896a2583713a884b7489889c24c28909e9652a1d4969b5121173d46b05c3110b21fb1b4488db04ad87b11260cde574f4582b6731325b2b84c141952240636244418da18a24385125989816d1220c8d225828b9992b25659274898fa6d23689b245a55b9e94da887596ac43687220c41a941767a951068d2486d44b05f608bb6c4d1f11208960a2edb2b0da5b6264dcbe4685f4bab61329)
(k 8 5 14 0x48484c6c45a6f1926644e1232484a464a227091219393d9bc94f612325227094cd960fa1f64a4961248cdc92ccc60889489d51628a3ac9c2964b332122132d496da2bd094890927b253d884b24916588924448c9448b2c3e889489d51737b889ec6c9cc253321248896c24f6245973770c4449d1b9c9120b31b44d1622644e373923e2935b89cb6122c44de1311122c992c148c8cb1831f17e589f64a47c88cdcad26e9691f236929b55a9713a4dc9bc7d12c184880afd090a548913266bf448652348960cdd1729)))
(k 8 5 11 0x2335f2b60fb2182c94589c2fb20a41626252ad2fc82d948c94b949f64a2b456c45f73720a0f2e1908eb2965240432c6494c4c8c894c4ebe8b9986ea7a8cc44568b22ab5d2bb693ae6a52dfa4467b297dc3c2bc3f95e59948a6ca43249c99522374f2af9094d3849d11326b1195b043fa2e664652d04ec4e5216622ad0b13f87f4b622ef7d83bac49b86d2d9372329596d826ea3c465164a5d625b2b6eabc7586d568c93ae8a0daad25ac182c7e1347))))))))
(br 119
(br 68
(br 136
(k 8 5 15 0x1b458897558cf339eecb27207aaad0b3d10b153f6931b056eda9cc6e6a55c679572719e2ac2acd67b2da42dad137b92f2b6757ec6e934105b9567bcbc50956cf8d85b92f55816e92fd67c6c829492925955c4e828b22a3dcb25590f4b452bde464b4a0c9c91a7a96bde2625aa113da8bd49cc9c458a53390f0f95b0c123499186952656376522b68a3dc14a67ab8b78792f22aff8db766a21e8dca52b29e4a4abadcbdfa5c49509794f91c6eeae125e45897b04f70d22ad0b1b055a163657cab8a8f74be8a37b592f46e2611397c6dfb4925e4acb1c8ebe0f7919655643ce45161e56cfd8dca67a28f71227391358dca65afb)
(br 137
(k 7 5 11 0x11f0a16189d1fdf7494b43494a52465498872822148345843ce5f6b71f60c73ca4e82ab7ecbc30c49a942374942927418a895059ab8b74196bfc499491272f4b416c7949d05162dca11164e4da1e487a2cb29361c14156a124d271434b458b749c5096f4b61855a4c5ba2c19e5650b0e1e2de2acb711506a11493c887ddca1a8edd458dd96a4df729)
(br 141
(k 7 5 13 0x658ab53c8516c55b2cfa17c9f2dd225254b2314a1568bb48a48a4c9d56fb91bdc91891aac45ade530f19e1d5565283b9ea8b5b8691424aa92ab12d4a9291e692a5055d245083734ca5f61ea850ee3d65209eab1e6927545ade5efd1358a8a4a6a7d25afb528a4cb447e2a7d2d2b5a668fcbc709157d8792b4fd3ecf682ff)
(k 8 5 15 0x3ca7493ca47a88f6583cd3cee2b72f1b87b3f83f8ee797b81a672949b64ec30ffa5c7c3dc48c9382bac4a64643879a09ee48dfe126790ce3cbfcf75892b24f233dc8fa474155b2cfa24f290ab93c1449b2d160ff6b0d6285272b0fe4a64f2326e9185999bfc9792d0ab3cd2646f7618758697b8c73dca34929234a8a0f34952d342d7497b84e8f3493e8b19ee63348b5d254aab09352a464b54b126a599bfc31d4bae9232acb23692d6e848a7491a962add616375167bac8e4e45099dbd6e6d0fa2eaeb29b275596693297dc5412b4ccc6c38a8b724e24e56c38286323eeb22cfb0a17dadc7d82c99e560befb067abcad4217c4ecd596c3948428773c8773d48fa5341559f47a835a76520ff2736b0e470f))))
(br 60
(br 145
(br 164
(k 7 5 11 0x4996e911ef41236a50b22c60a3188d11e179eab167901414415d6af49846c143d6034113d578af89a0b25559f4488912c84ba4cfa958ab10a2dc8f130ab418ab2dcd62c83f96f4f57c3f9f4c7152989111c3acfa1a53a2dc8f153bbec24d4a7a88f0f67f569ba2b4b71fcb21fc55a0327156f71227bc14eec3)
(k 8 5 13 0x4146e87da263d50cb44f63e275ea46c46bee5a5920a3ee5a9520a415ea3fc2549afb09d244dd36b0e5a6b12d8d82faac8294f80b2c7fa0af53e913126cb3d4dd0be24d961fdea591267761c846188f55856cb5f64f47a8f761c861e47c61bd4cf186486e630dea3d66f4d8085851a48cb4a68d624cee1949107f7a9ecb2c382ce44e95d8f850602ab1d624c589ad564f55d544aec960a19f4f14fa6c8602cb202574ad92c7c82bd4fa2ba2c4999662acb133aea272d7d9053d42f87f659ea5906982905939dd8729))
(br 127
(k 7 5 10 0x87142637dccc8ac7c95850ccca5c7e2a30456bec7db865b130ee13d8fc541ec998cdf72d2c9331c32d3693d4ac6c8a9152c4fa4ac8a99f4b61c84659415363613756c54a5c4c4968228315678fda6c6cfa26715099c5697136183dd35130c63e831c6c498c7332994d3bc55f749)
(br 130
(k 7 5 10 0x11f3eaac49a5f15162cf014e927d558871268b8a8972c59f2b11a1273948857cac2dd232116f0fa7887aac4ae8e21eb149d04fa1f45bc3e4aeb07d0597594c3ad265268f2b09cd1dd6ad928ab2dc1662a1565975a4d1713017cfead8a8cf0aba7a4311e4bac92715958ad4f4508da24cb225b4ba4c5626c3)
(k 8 5 13 0x4ea4c8fa9489a3eb72370120243d1514f4f61eeb1d6ac94f52c6c4ac9ed7d5e2963f13558cb27a53ea31b23701679f4196cf9390119680b3e36236b7878b789a2c9e8871de2a43d1324e89d1d5627a3bd252d5bbec29696294a1939494dc1ba77a3c9df6164a3c9e262dc50b74a587b0c0b25248b5b8a5a5d345290e12f2b10b4155842cf41234f7d99d6efd8d861bdc458965925a1562cc05966b0b14adee1973308765d2e03214a62a08b50d34a4a675f0ea43a0c8a8c795aac5050a21cdd4995a18614a6749d348732bee272f))))
(br 52
(br 145
(k 8 5 13 0x1823066aa50c12166a650b27724a1157d9473de4b2b2d93526af77a93520a5314e2926d7bbd6da8d11318315a49152964a12445692853e8c12c460a9465944405628536d342551a2441fd1a591e84aa343e9224d48d9651a3d3588fcd4488832c2c146d262a524590ab53446df711a4ac50b3d0a7c066a53c771ef2b0ee1f4c12465715a4892cac48bd6721824a9f43287bd251f95a34060ee5292a7d20a3fc2cd3e3623f2b7b93531d828d1b84a9f465a34d75d0925288316ea730d1a184948ca23c83b18f4a50ca912548a1ff1b30c29829c1673251ff332262369a4f652fb2d852ccc28587057acb44795623d2223c3d8c347cac95ca4a23d4358cf3fdac6089329e571307f50ca4b227ae125229eb72b4a8fb1f650aacee9d)
(br 148
(k 8 5 11 0x13315695a5f1513a58b3c4ac20d1650bf62a2c42754e45ade1eeb09396d265585092f45d74ca4f42567ab787c4c588a54064a44443916ab978952353d1223acb2650daf50fd7a877122f54465e8b5b83e8db4d13a22d22fd67c6c4565a58896a229397887a367711ba488d968b136d3449a1c1dd429d559112233d14d4f5065325a1ec8b9a896bacb26510e4e90f299dd6efb22625731878934451a10efd1dc8a94a9d0ca3ed13a4cb52243c4ae267b2563289d194f63b8539ec771bc5488b3d42c3)
(k 8 5 12 0xa688319e917ec6c1833d96c4c4cd968d8917e855cac4388b55c6def150cb18253e5afb8a82767b15095ccc9ebece72d8982354f3121c305f74d2623e92b0b3332db3e36ff0a775849a9ccb04316542c395a3e4b42574b7fa9c14d8acad42c389c140fb48964959e867a5495b0c5284698d8255bee5b1105354e24495a85fb1b25713978a707750a2c1267b1dd42c347c4e94258849a742ad272d1228b29c4e0a0a5998ef1505356b53a4a5b95c4c33d4e4d441a9a31a9dea21c41a94a607f7da0cef1b7f8771166792761cac93c4c7e89e98f2b8abec4bd15438476787d19e85a785293d95bfc52cbdf71b88d240b7a6c6c9e895a85fb13978c325675a4c6185d08d75a4c3ad27472988b1072f30ccb138291b11ab71568f855b0e568db3e2339)))
(br 148
(br 44
(k 8 5 12 0x679fc0cefb959ec7d8539ee56950c37a99418cfe11baebecf61fc6e21ea707ea9cf72b4a896bd4ca3d14e8088230dea9d15a14e6d2bcea0f529f118da1c4fa4c4453e6d3eac45791324efb49925978932b48b14219d269d61828656c302daddfb1b6787b4d44ae2a8988b286424166e13b6f0659ec4df687a4c8d857cf626126731de1eb77583b94e2427b07b93a7cfaaf1250eeb74f92707361c846b49a745b86b4f87a8f6b706b57a7ed667c6e4691)
(k 8 5 13 0x539b427c8312f213e85b12f213a8831867d96c418ad1ea67e64b68b0b775913459350b74b618772b5f72d15a14ef51dd6f1b36a441ed16236772444890f1e8619dc635d11b3191361c84ea4d44b5ea3d32a845b85ba56361ea8d45861cc4a6a5af53287b22c2d82dc45f6411f67716e32a84444daa50b727c87bac80c6d1648c4ac445ba85f68d077a48a4c6e02679f5823d424df66d1013ed2e75588418f56799420cca8d1263eceead2223accf2b5162b63606b17d3e494f723579f52249))
(br 44
(br 156
(k 8 5 10 0x18725304536364f448a4c50bf6272f1494989349dd60a124dd6917e84956eeb8783f8f62b68ea107d245d69389c143b96d47e561f67d5891311b979866323658a1d2213e1f68dadcf6951f5823d4285872b27b1b67c443d8a72b43db04e6304fa2341ed82951f68523629d9e9119e19e91589827d3192b0fa33ec230c609f5eb010c37a8c119e9118224c7b53a567b110fe3049135c16d64b43596e49b842548d7089d488fb051f612b579f562ab082a5582578af27ae125b4d7b9ee2723)
(k 8 5 12 0x11b539f67b1d4759157f856c4e4615b2388d143d8ff446563a9134450ae106d21cea0c6332267d92748d337a9333ac935697c24c499dc9a24d2b899b4fab11ea3ec89a1c29e8aa13a87722244dff6f1fe9d3eb04579054984de567dc458644d332277514f2d10e56a747d8ad33c6dfe444318633f622fb0b17fc6dba2bf1314e2862705758eb0fb1b1ac08ea731cac88bd59e1ac7b95e2bd1138505b5c4c404eb5783ddad2b162fb7b8fb266ff14ecf8d98e4691))
(k 7 5 11 0x951dcb71f65b905678831fed65249589a343b9131870532a4c3098633cfe24c61994ee22c5bbec3bb0d0a6329a29c91b0c2bedd958ddb5bee221872b187238287bcae267b19e9a8dd48c7dadd3e19f1120b5507d82c4d261233ec1446adcf6234951ec5b95a771f661a143ee22b88c382994c6910419952246c7dcf50ab1))))))
(br 99
(br 125
(br 145
(k 6 5 9 0x10652a2a32e1246484d7c4251b7b53858d64a4b050999bfc1ed4a4a6127f81ec489b51229458912f72dd26220ad4495d33226253093a9072d6587d1120fa897bac50a9f)
(k 8 5 12 0x14a99c3c2849514d8ca2a1434789a257e26acb2aa958894ad4a2ba9eda5159acee1eab26a225629b88ccd6764542eac49165858c65ea9f1358781fb4944afc52844a1e2b0f558454f744ccc369159b915999292527bcce6a5bc96a5455cce57470589b54a8a8f5294914584e54a6b1ea0926d52d258245445513357bced3f110b1213371159aa153e40421667151822247d496321ee12454429ae6652627475fbcc225330cb27a69acc4e5a4264a2fd3d28e45677250bfa693d9288d224ac86960d3484a1e2b33a48a5c644565a11996c55633b043d662a4551225a8784cce6a29444cb4255130f13ba288d14952d365a0e6a708d60d26a31928e304a3a4add88933266dd96c2656ff))
(br 121
(br 132
(k 8 5 11 0x4ac93a561ec5d45ab460915938ab918ab0ff3d96c8aa1e567d24e2462a2ac526f32b91848c542c556244f723ae8ab14795b0489a320fb5757e565b4687956abc456ae0ca912266a27c4164616e2a49a48911227b1fe5fb0444d2ba38b19ae5e0654f97f579b9b6ba116c108955d8c6091e7f8af9396c3d89f60cdd1a9307912ac11138a92798dad161128d113449b449cc456a9f235592f246a9cc424cdaa9c944d4a38de465b4deb656c3c98244d1ca79317f8ff14f4f9183ca3c3c8792d9ec4a89546b0489a3de47fa1cadcde572d)
(k 8 5 13 0x2573912b948aece40b26d5883bd74499b4f349929f4a48478c1499cc579ee56a72524a5824a51217e2955f3914a0ad4be9323579f64a1b43fd26c112634893609ad4e15f47093489b44688d3289f95b041e5ee1e64aa510a49a251713095a469a30449a45164ac670917b83d57ac441b04fa25a25e8b9ec4c7f9fa36cc448c99a1e9e1b663350f789885584a153cac22c48d4e47d3e9a0ab9590e8b3bd24d22fd3112f53d1653cac50bf6522267d26627d0695a268b44c541e54a53935247493e843d1c57a940eea5358a6cad3ba39f450a9dfa2574910e235073b246bc8a6cb44291b5195a9ca29153e92d25b5195c95ff19))
(br 137
(br 127
(k 7 5 10 0x4ed212232b0b641891294f21474386b499e48d8cc94162f78a98230448e77493c8c1448b13042fd2a794664a30492cac5f8bfa485fd264a1e6433b999f4568930e723958a5d753d0b64cd832b09ec8c2548dae96e5749348850fa9314970a3632a7)
(br 145
(k 7 5 9 0x2bebb0f1423c9053ec943690f2565b60a9c3c92f95c248f85f27a795784a9293aa843e8a517c9679928369e4399f446c64ad22a2783ed263e87a2612ab0b1225ee2b455ce64a1272f4a42263ecb07523e7b9b48344aae129f)
(br 85
(k 7 5 9 0x9dccc84c547b8873091f4bcf73692f42ac44588ba38698a92f4a494a5f2b6ea844661e47c45cec1b69b01948a4d047e9c32b979e49793b0499d97e1e445ee4bc8786d97a4d11848a522c22c8fb768f090a4bf68225a9384cbc2aa4b657096ec446289)
(k 8 5 14 0xa7494b6c142453c7c469ba406525752b82abc494414b67d95916bf0609e4a1228a10c1282609e516afa690911936a9c304893a8cf2b22e6e424a7112226b68b11214aaf22444dad16535975d14e8c9972b87915112828f2472122bcad7f2f089958ae25f0f07995a555e1ba475f8908d7410dd484f24bd5f5d282fd09157c14fb3b2124ad824163e4950520a7d20a414fb1f12b528374f35db58ad4595d82c3e7632c8fcec65c248b0a14595d9dc3c8397a1c2451617f5b4ae12224cb24e929fb2b88823622c11621ac590d62ccad8293829053dd2508fb2e6f090fa375275f830a35824b484c45128ba988324a0ea9324a88afe132b047ceb099bb2c9b8229b57e20c1b66ea56085fa4ca0bf5128b97896a22bf112fd0a5609294491555d1f22a44512f7a0cde769f))))
(k 8 5 13 0x890f301223330fa416720fb053cc943d828a82893184a9dc254ef1f11aaf3cc24419ee3c9290a27992892892d7e531f3e83eac4791124952b4d51a5184c3c1e52e2be2a0cf150f29795844c562225709162425127d9a879077578513cc944b95e25d332571f3c9f44492e9aabb099181e52e7d0973ec243e83eac4da1b5161414b9f4b13ca132f07715d3cac4fb3b0fa368224ee1dd627d3ca132349841a561f6771503ccde5ead0f243c92913153e91199843c54438f30903c8fcdb0595aadee24ae11253ecec22484c163e0da9ea0a7949c8c42662456960fa8d878b1c7e46ad11a16cc6122dd109879b5260a149b765607d1b4c69391a9dfecb))))
(br 144
(br 69
(k 8 5 12 0x19ea3c6c558648f2b720ca0aae372f19e16e64a464a2acb77a892a4c24d42a70f59badc7a87d92aae4f0508314a7914ac9a68215932f192cb8a8a11425915a30c967912205d509659e65d1c48a62c98293d49622f714a1f5262c8eb32c9ec449e8eb32d265914b0194848ca48c89194a4c569bb11508ad4c412665abb3136a4436925404c2a56487f32c82a82eb15a48b2448adc186932baf597a524a5baa53cc3c428798794d1babf0a16e95d30e9a2b4916489d14e91122af5b94b0f948c93762313)
(k 8 5 11 0x2adef330fe559645296e44c48d6eff999e41d644c89bf54a44d052273d91aac919fe37418d7ea5899d6933c9f41d56e1ec75508ff105968ff20b2d36cc465a7a4e882bfd1396c8d92a72464557e5893d237258c9010a58dc948087f4e877488cb4dd0ac3648c30ad92ac48d82471b3eac4c659222808489dc8540586c97b82ae467f9644f62216ec97fccc7ba3621592c32220f79d97e256f758964889ff333e92b0b6bf10ac961cde269f))
(br 149
(br 79
(br 137
(k 8 5 13 0x294ff1230b191abe722c63224657bdca72511e3588da1592c303de8a6d1ecb249c2ca748d608af07532afd228b147524244d7230934e9571ef2346b044692a48b744e8916ee14e64b425b312364b6629512328d251ac112d4a922dd3a8489ac5890a651252ca360a3c44a2c11ba54f630c6ea142345949d27492472d266cb26e49c56d26b69986ed54afc968f1136c24359090d6518a8f61ee636e855e124250a889ed7e1d442aac82abc92bdca487510aab91c25627d19632e367b8afc4496a22ff998829b4850cb9b90f1b1337f9154ce6f2d6192f0aecdd2749997051e63cd0af718649cafccdfb114586b16c3ddf4828b67525e51646852464e8ad20a41516bf1053aa352749266cb20a91cb4ad95f49e8e149ad8abd568e6d8293396c461289)
(k 8 5 13 0x4a51b116c114a2667d6e89d22e2a21499a96368908b495262bc94c9647050f63e8c13a9354293548d330c157ca52a24c91a2a2c6ba7d09196d62ad1120dd828da493755c92c549acce5b090a53d65224c3eac5332d74724699cb4979334a66ef58493b14b94cbc97ac4a492d58c963246c306bf2713394cdc9392396a772526a4d51291830e974994b762a2549bd1c2a2708c955db46ea5b59a3cce22fb20a4dccb26ea4997518c9313f63e2c51f1ba6094a61c46660b66b048d1d2e771627d2123ec8fc2447e127760a5498b2ca68f32548c9de5a65c9636ff12a9288911f8dd041dcb325828dd2bc6e87da4bec51e47258a83ad04504c6dd2a2c90fa23e4ab10ab9184ea14f597bec4de461f43ea54568913eabc85a48b1494226469519f3796bce12f7))
(br 127
(k 7 5 11 0x4b4a51ba348f27d21efb1ba37527091113ecf61ee7b33847d1a7dcb48dc94f244488bed124cc99c451f1118d9ee8f9ec4966679a4e12c102374f4e9ed4246c46e22dd113498f73db044b5057bc8c60a6c88a3616e6244c89bde4669a49353dc912228f926c1848415ef2d12e3dc7c2ba6d12f1f0510b77d3692f2d3a8412371f2268da3e693dcc592a7)
(br 103
(k 7 5 10 0x1e43da9c4bd1c1e4fa25a2c9d54f232b22b2a13d8690eaaf2e849a763e0a1aba9c0f32d31abe46f30d24e54225c579ae8e1f646f7444445161568bb49232463846b4c527051336ea7b119c8444da3ca2c558dd31846b04919e6f21e43caac932c9f6530f)
(br 121
(k 7 5 10 0x2245f9ec1f51f1136b9497498857a2e52a515e48d4e2fd4728f23929470fb4128ea77ec4c2ae4623c3c89360abd160f62ca848f8a7a3f2d3de46c9538579e424d5eeb3ec14324c1ae9675f88b07955875d1d275da488d2743cbac2d87ba8f45116498757b96d1ac15783de46c90daab075114f207791d1dd611b4760abc92afe5b09)
(br 85
(k 7 5 12 0x12f1b25f2323e32525978dd2748509d1413ed152d3cabc3a99215e753cc7e47091121664a0b28925e4bebafd3dd160af919e4fa48c495491bb11a3afcaf03ca7489ae9bb2f84c4c376124259228f091096ec6c9e4457efb088c24ee22cc92761973522cee8998846c24fb1e4c94b87e8fd949e447c9cc45fa893254a4e4468774e87722c244edee1b4ee414a0c249d859b6a7b293c9f6470f)
(k 8 5 12 0x29c3054e1043cb051e28e0dd1b091472d96415794c25ba795787907960abc3aa0a7d0f29295797c257e14e1e55f0525e234829050eb511bb29919e55e2be3f097593b4243982db06ae4a52f84afdf65a41e5fb390dd226a3090f284a623acb4cf6c75f2623eed24c592224dd849d43e8c18497d9887d4c67b051d61e54a448eb30434cc460bee7a7e81f4eefb142a76eca4608791babf0529e47ea2627414586b0796e9dc9e9352bb7794afdf73b05b608eb07935b04fa1a48553c8e1e93))))))
(br 125
(k 8 5 12 0x1cc7718c2373317ef788ce413a274fb498a83bafc5fc441dd7f278dca43d4ee11ba4dac99ca5155fc2420e364449214436ca4849ec7b859369dd222126d084bdcbe83428659298887b7a96488a9b19133a4aba156cb156398ac24524ee7a8f584bdcfab114f1ea8d29e9d84a2229291106a506d5ba344194a14484966529d8ab2455461ca6b61ee630f731a52f591853e533727a1266b7988b14a9db0ccc4296e1ad3a30d296589122dbb272d296863a4bde2a1972f25e21497bd50665cce3246432e2a6ed3c21cc652cbc374c73d25a14b2f41bde222525b0a62db0c8a89d1b4b7331c2f71ee4250a49e5a2de2249c385232f7ad6c468e194911438889254a832129692d1233d88a54aa955a3915939473fc3fcdb5158b2ca69119e9117acde3689)
(k 7 5 10 0x7d32444c5498931a8a4b0922249455a4b119991591b0c4be9226e89618b6957338f8890e144b0d1f8ac6c49523658c11826307d274cb92c642c632465c3090c65fa626193b1874daa88fcccc352a2636ff08fd05123044c62a8924a46d87197f8bf11a4e8fb1f1062331545b06024c44ed3c276625264abf1370b6934e8498af41c651ac113a1ad3706e838ca2612f3)))))))))
(br 69
(br 129
(br 91
(br 78
(br 130
(k 7 5 11 0x70c3c4e52537b3c4fe12235ea731125521226d821cce21bd125d0897eafc6086f3089b4086f3f5123247eb049ea8e2db3c388de7ea27064f0ee1dd9240870be44fdd7093887e9d66f449ec46a721dd9244c95a39272365232464e054d3d8770de399c4308b228e6f23a55d61c44a642590bf92c259e2fc1dcb236913229bd1291)
(k 8 5 13 0xc91023e4e27b0b226d020cb8387b67ca4f9388cf1298bd0c9b378f96493c14d9227247c5dfa1c26f9e889112469210de8791e8929446c1d232911e4888d3fc5c9f1319e23c47c5e124f41477c96e0e71225c23f46f4d81eebe6f084c1d3d7096cd21c426d072d9a4485c243c9e8ef0dbac87b3d07949072023f51344d1e2e6f48a5499838a36c1077348710e22b4b26f0de6983a441a5221a586848279a45697666890910de892c848a4c2255a6f38871224ba1b94881485070ba348de8908511e6944ccc1a6524a61e9083795469998e4999350d32983823c664f1bc1beb67744a462e1c47e9cc9290f389a434c6c4d4e289125485f244a04348de16e362542a9bc818ba459ebf))
(k 8 5 13 0xca3b92b392268926e8b9051e4de47a6c4e4878fe7944e2e52436a7279273174260aad08d4088d0c74d0ca3bbac41a4acf48849e2e15a9194d1ca391a23464d3494a8eeb0e2cf48c144dc44cdf174892726e648de244c92266faed1d5b2127917414468385f305484e21c32108d8bd1502ad294ba41c9b03dc24fead0a638831964cb569171c27b839292429cc1482c2411b133fc5dd619638c1d9e9110637a94f2046c25d6529e43e4a526eeb15c5160ecf3c93c2b9473794a6786798ca39be0e20b210de3a8d22cca44dc5dfa914aabc3c82e9dc236127e93d2a23422525829291ea655f9b4fd2124257f334f89517e4acec56d7e329b44a91782bac3492afd1099b91921317428bf4a86f22ebf40ccd3613736c65254cc94bf44a49210f3bce4f29511e1e51941c4d4ac1))
(br 82
(k 8 5 13 0x21e7726c3ce3652492a062e15a7cc642935b92a5a3e65317a292522e7cc652987abc4acf222e6f4d88db3c49636f32223f5f21be524a523070f2a38e1739250d31111baeca59e46de72b57a542526d49423e962eccc2054d8b9197cbf5820a1568839229f37ca420edd9d883a7e532527241c7b0ca1e4f67f15a2047946a4696404f9465ba1ec1e4fe4e522ad2530737c5d5e2248c85d44c5c23d2244ca5871326a4492b405e63e6261369ace40f29715f139dbe64a0c392be4c910767abe22f71fa0de9f05d3b82f8ff3b33c3f4bb1724abc24a55420ad8d87d3dabc6e93a124fd2762e3f49d35c64999fa50be50220c6b1b41be563295b7e91756845c7ba3abdd62b40df1713efd5799652490c33b8571bcd636b2522067ca586970fa569071ec3b974ad378f907b9c87b7c9c3176eabcf321)
(br 86
(br 72
(k 7 5 11 0xc3059948f2af07b964e757a3423482b9cf71102cc4d050166531344d3494c1d863dc8ba523c8791ee3f9669a7b579bc1172c9ec4d90573bae720f3278f27b13626cf2eba4a041955e28e75abcd61dc890ca44c1d7e93)
(k 8 5 13 0x4db9c899e6485ea04f2dc4d2170b0c41e7620471278155e65d102bf0bac9998385f281326429f0a12e836ca483c3d7e2429f12983afe56931c27c8453d502424f9389d645c384e238502f90613eb26427b0e1898e220e4f2c89291394c1c94be4465e73d99870ca47cc161e27cf51f238b86426f1021e642414899e4465213cd34fe484a2a050911722e493783f954bf09f8bc8543291021027f3d9298787b909e60e24a2aa7c384e21c4aa3c9ec3c8a6892c91e4fa2567170c848bc3df223447a04909ec92a0af31473c8a2c95028987982b9c358f340a4dd6af24228a494441927129d857e1bc2f96c88888d8676bf1257c88db844fdc26d88bdc4ad1b25709494db05107379113e44cc93295087d64c853e4cc7921e92c15ce97))
(br 87
(br 72
(k 8 5 11 0x45c7383bb243191e8119c149e8b232dfa469e41dcde3c8793a8fa39c82c5c3de571346d3489a1e1e4f648429a432512995c4dce798ad9f48d040bf642f544e2eeb073d3c739e679ac94713f1714b79a2e7d2228ba6a8d8483f9bc1fa6f35a7c3e81b97cd61ad7e930de2e74789a36530711b7b88d348f32265f87b90c5cde1eca38d69f8883ac84f317e84c4526dd2562365220f179686f4a909095d1e1249636f320e20cfb117b91114996a52f50793e9021bd2b2b82865ca51b2374f2222c6499c88d1ee53259e883b9c8894f8b9d6659bc65a0c444aa222fd2c9173cb7642cf)
(br 74
(k 6 5 8 0x4953d41c164de1346f3ccac8d9ce6787920e7992444e0eeb279070e243cdecf1d6f395a34aeab2848dd1ba679e7393c92112983c3dc293)
(k 8 5 12 0x93226eb070c1cf30ca154d2cf090b9c65c3d9e572e92127234c144667af311941e2651cf590c5dfa1fa651171c5ba1177aa2682d1dfa4f06f1c46e0de370aedd9089da52484f5a395dfa5d4f81a461a793424283cb49af7145678a2ce4e18b8e71ea89c5d0a4f1d60d2eb4849a1a5ba134f57e9e47a8f51b8f5909211254dcd243242cf759253ad216e81e8866922ef57e974f6a11072868e284b5a57471b9d624c20526631074fc5cba1eacf1f27b1025d07b8b895a8626eb1f224c709f26f2ec3e0a25c330e138c1c84b3c92bcc88879a064a371ba678ba3e4f67f7b91939c7ba6c898f33ea4c849471ee3289a2e371fc2532b6785924a7149c3c8c9363cc591f27149bacf28d)))
(k 7 5 11 0x94be47b9f3351fa73093ca59e3d513829bc999197a888bf52e9f0ba06f3f88999c5c0a64f3f91949535878674ae42cf4ea0492a4e3045643c492243b93393a1e5d6789726692b3c41479608554bdac3f5f21fb278883c9294e85d27672cf87db4878797aa0265244a63f488d7ca29212544ec4eb32b07394a460e93)))))
(br 121
(br 87
(br 139
(k 8 5 12 0x8cc044e6036725b074ac80b1c495457c8c137602570f6568c920e9e29a849ee32102910de3da96021f2534b60e7f2722b5024950164818f4b9295cbb2f1922ac8d758eb41d222050714efd10283a46021028cce68e20e6f252a50ff7b0ab8c86ea4448a845098464a34ae2044087ea04f7193fce4f24ad0712b509bc4c55b8315a3f542571020b67b529fc838a5235d60e29f0f2a520eada2ca4bb132563f92b1fcde3ad3141e6a28a7ecad075287f0d2dd46e023f448c6c84bac5ce034b4aca58de1d72955c1e8e95)
(br 124
(br 137
(k 8 5 12 0x1023ea9420547a2a345151a9507ba39099f85b939d67e9e43251a1f54a11c4688d3e96cba234a508da6bacfd3c94c5053b9288d988b1d14a2a9b279482ea4c84a5e94da423682989fe8f070a2b754a2354214b4508da6c550220d4f190c117416cbb4b27cab0c929a0c248eb06a47b986e20c9e0dd92a74688120e29837986628d0812a9e47583da0f5d2d975420b224b04284b63fc1d2b3d0e21c5d6059ae8fe5b0aa715085254a4f6635d409410aeeb10237915529fcf2ad)
(k 7 5 12 0x7bc9c9faa695aac97945a385e70e828ba5fcf27b9d8ad2543fa84294f6a09e6cb4b06494f2f4ad1a4ac97d2d5a3dd2507992ab48593c24a583dced4b3f94b29611e767f7b93b51c812942043b95a5da5b1ceb978a5d1ca5a049aa4ea38a4a35252e881294a486a529e68a5b28e11a6fa7bac9794efd95c5413b3f9572724e3f8a39ee0f4b22b2f1479ea5e0fe6ec9c58e2b2fa6d3cf319))
(br 99
(k 8 5 12 0x16b4ad57290a797883aae560f2ad01c4dec14a9073ccb64f090469a5424890250c849434266b2f7b92f1973d25f0920b290e284c94508a11a4812d925081a4c1484881a4bdce32b2ec541fa8129a839ec84cacf3190c14688d244de06f969a54a29425669a492b296724550794d741f48a24c20cb747a488311a1c53f2b08b29aeb04ba1642d8de1bd4a16d832b25e244df074a8a0bac0ff07378c1a3a344a91a11b2b0fd3ed05829314d96a522b437cae4aa53c893aba690d24e64af70c1295fa46826c9519569e411c759825b958ad24a59a08979a5198a9750313)
(k 7 5 12 0x4551b2c89184bdc40ade5bc3ea060a4242da043889b37a45ee1c4a51eea1232811024248496ce34508149bf4ba1879fca4235d611aeb2e8a57ec6c609298387e9642d9ba75a0e794983dc5e795281a96c3ca530737c4c11a792d92252c46e8e5b6088d08d4b49b4775c252b2b))))
(br 99
(br 86
(k 8 5 11 0x8f062a50de5254a890f214a898aa320a3c24f325115ae9c65a0a79be57150bd9be5e17baf9be5709a49dc4a6563ee321bc911f2872664cdf32f8b892bdc989227f0fe495ee8f0e64f4aa2043fa94f327117988f91234992cfc529073786f2b88f3f9ef2d8988925ef90134e34995c14378aa38974244b214a38955f2878aa8405b44a7cba2663ebe4a58a5d24f99284f67ef998c4c83839be48798c650220422a872a8611548798a842576b838594be262934d05f2c9ac1acb2878aa44decb)
(k 8 5 12 0x7b149959bc8728e4b6672f29a7e933978872569596c5c43c543c8fd454fe4ae920d31520f29232fb9d834c565b1309f899434ac9ea5a65cbe2a11b471d6235968182845596126910d2a596994658cb3f81ca04be8d358932568d4aa9c89889a089a975421c4255fa0b6eb2bf152ea84296fd1792b424ee790f21749298a269214198a24454d2871123f632899417586d41436d760e79968891128510e378226d6552ea853e0898994e1c49e93e878aa8444d1214b3f4393f3ccb4beab))
(k 8 5 14 0xa504acd250c4d4f1708396ce75588cb2ce75387e9ec34b24349fa4cd4f37aac32d4e0a77ec65022263909a9b65b093882dab49a9ceab44a7e564d51925e0a6a73f86f20f35b2dd49787b37933569747e87ea56699494e9514e4f909428ab4dca797a2629d073f4539073f4eb35cbc75c4eea32494907a390784a62ab4acb44cd3e20e80ccd564650153b9e2e12aab0eb3d843cfcbe1c46f1251fce27b569134654e11ead1139e9139f853cad138abac49d4efdb9a848a8839133f898c3126c90814d86b4f96d5b3b7ca740b624a54276f93599f2f4d83fbe43786b49cbc7c93f4187b1fd43134f897c5442c2467821d0a6510ea14fcac7592621d1909593c4d42f91d611332a1452b9c44cfea1438a14ac5d4ec1)))
(br 137
(br 87
(k 8 5 12 0x18f052e6f91737cdfc2b4ba11a5d9488d1be0a7b2430706ec8652255190e2469093cab5f2b72321c4319e55a06523b1c8aa32192ad9bbe5272f2928293d4a451e530790b9c4b6128384a90956adc212ad9c9ee8e12ab70b7848b7a3cdc4860ee723239e0e6fa989523251e1365041c967e4243fc1e8a5d03dcdd5a0a653cae533946c5c41c48891aeca441d2af95b88120e4546f375226b2ba4097410e5e1424090cbb2b083d7653210e24683ecf44e51b054087f204278552ed7542f94fb2c1f5d60de733dc7bcae0e126eb0a6f920e9520e714691920c8c90152422974a628e532f92ac71bd4a21e7d648732361fb213dafc46e530708f11a7b8bc64908730f9294f253958f92023f68f178c95c486a62fd0788bdd42ab)
(br 99
(br 85
(k 8 5 12 0x6d0ba5f12b3692b6ea0e9509f1760e0da425babf1299d893a0c1d2a7115a2b42fcee1e15af75f89dc3c38ab4949f251e2abf099a2a5f5f85e861ba29cbf290f756be46e9f2850ba8787bbe57e69298949c45f8bf4453b94cae0e2ba9591575853c45f235049cacdea597a848c97e1cc568ada0a56579789792675a84778ad43cae4b4bea52982945f3b2824be5a6f0a51ce5aa097e0e79045379414a84eddf29b485d0f2a512d0bb417795c2e13f473e452c5ca62541bea61319dd05f2931297ca941bd262672907d5fa4e77698382a93931a4c24ebaa089327b5d9d86910b41093a0be5de570852ea7c3f682a4a5a6f9793f1071cdb47793d9792954e0f2b14a428dd2a6f927b492ad062289)
(k 7 5 12 0x13f27c4387f29c5c2853e21c8cd2441e2f2d75a9408ca34d6cb4f8359df471f21ae6e2561f2f49a9c2c822b7f4dcfea17c87ca86861fd2944494d4d3e294a1a53110de0a67914af9224fea18b8998489fd2f43a85d60fe3e6233f1f32f02a974de1fce221c7c91a7d408751bc2d8de5d44a7d96ad))
(br 96
(k 7 5 10 0x14a9f03c912e1428652949d34adc464bf4988889d9da943aa767b17e9ea672f4f92f2fc8ca15115bbe48c97e10319538a50a7a2a14a294aa193c5c1de6b468e7528b70879c9471fa87508a596c5c8bb9d4eeb)
(br 78
(br 139
(k 7 5 11 0x29c2154e532b64e6033f10a41d3150c846e9065388513b9c9a59213c73a0c4a8bd133311229c55afd42294dd96840a8e56a9c13d12ab28e4f956bf9fbec7e8919988908983a942448d107addd56e1ad4a69968c911a1c57eb74288d20e5f9a49f9ec999335fa0542c314a14c7b4086f07b50974418de895583da2453a156eeb)
(br 124
(k 8 5 11 0x811d63863244adc7082d897ccdfa4f44aac90a4a848ab2fc55b84d232430c4d70ab5022fc20a37b8586ad12aab388b7105569c451cda414fa2ac14d572b16ebf34b24464d63acbf03db85865b56a0692930875f875cbca98f74ce926f05f3767e4861e4552b97a4d561ee6f0de26643c4da6b850228e4f26213e4b3338ab449527a6a5257c24e4f077e8812627190849a1e1ebf61a844942850f0f5f8f70e3211270f19210787a067a38417cb67b1c542ad05aa56185710a8aa4c9283093e7b90bdc4a93f330e2255c22625f2627b99d921a48952c3d573b)
(k 8 5 12 0x7b64a9c6e8dd9987b21f29425c21ed921ce4f25a6f44aac8292f42825a66897389fc1c44a15861fa7b1b44ccda41482d1cb6ad65a7c9c9ce4fc3267a8719249d86ab1564e55a4b512fb978b71261d6ab349ec5b87b0f6c95594c192530ba378379a5927b55cac4f4eba483ea4d92ad12b1841bcd23ecf5561bc379a42ea85868982856b0c28e895596eeb0b74889134850c555a2dc285d6ab44bec99849b0d422ddce29452a36ab1129eade770f94bbc41ca68ab87cedce0a665875a456e2459252c3c13cab388ab50849adc5f9561c586a12cc1e5321)))
(k 5 5 6 0x778598b91708195c3dcea712641dce4a49495a937786f29e2eb7)))))
(br 97
(br 75
(k 7 5 10 0x3f43c87994c844ae4af911a3c90520af944aac204499e642a512588844c260e456762225b14a6d8d8a181debb2583cec83888a964b337c89d0e2ab0a17c99228483bd483be4f2a590bdc4a53a1c556464a1324368fa949e54a4dc4d0e29d08f9bcac88aac499077ba95f30f)
(br 135
(k 8 5 11 0x38a4c8b9c2810f90cf3795afc7c8e12fe6a2fc4c57f35123218d84c67af949d940cf97c66420bf9ab3ca54ad0926635a0a898bbd48287146e42455291292c93164c855acb2625b9310d3019c852cdd0126e8564867afd2b8c8f72562de63054f4448a535856add0f297792b1561b4715b94b2922a5b94a17e3950c648a8919894ac99093706723e6e6916d98a567117e4386764aac4f4e14093d0e30749ab47ba95f33b)
(k 8 5 12 0xc92ac1c25d56c9c2b6660db4912f55bf42e87d1269156c16571520a56a563e4809152ecbc56c8667170bf09f359351b57ef99d92111305276f995827d0f3b07e93f3b2eaac0e25b15b92be6d24b53b95afe7e112908a143aac3d66a14329908a14247aa5b298bafe362acf92324953b7ccf4558a11412eaae2f2f0ad82eb2e8f3f2d8adbe452ca467e1cde4045d55c842ad274a66a0cf405260be379c543299088716e6910e20633210a127935979762ebf99c1c4953b83842c56364bdde454ab08db3d430502cb2e0ac990892c1c0d2a18a8a183cedf2f7)))
(br 125
(br 139
(k 7 5 11 0x31c5b894bd50e7f13f67cbc60a4e638710f54eab4838f6a13f8a116e455029d67afc14f1b6082526534adc26d6e46c338bea56794ec19793f12983b1d7e13653c6c53a7f2f142bf1351027f50b1e8663010cee124353fa956e040c3d4ab70f540b3ca70ba9d13a3c8a79fd0e5e2ac5b88555a245ba6d2a83)
(br 151
(k 8 5 13 0xba892fc224ba24c7aa9cda32c9348a7418ca78d9ee14f3f498a72924452eab10a14a9dc3d1b508ab42460c6e222770f1092133f4bc46866321e19d4a5383f6770f4253a934acac21452a84a7c06662840e265539244986d56a242967ec188bbca992529ccb848a720d270859e90f3310a4495aeb8c93d15a6d053cfe7a4955b338895d2a6558ab21e67350ad659434d10e53911558ab29e8b3d878a508d92c244f5430f27a29ca1a6c644de7b11609331c292c2449a7630493102a6cecda4add7191357093d9dc3d3af9)
(br 124
(k 8 5 12 0x49c3bc3cb2c56b1c2b6872b8a8ad196c78ca1c4f89f1154ed0ec75693320e43d0e930f23491549e92c15bd2c4fd154668e1ad1904acfe671110e65c3d9e041e7e8749d1c4cd8e77a1e43d2620f334fced5a21ec920e87833ccc939fa8488a0e9510a235261ed8e795589321e8c8f24cc31c569288b056f3d0ab2b62207f9f93587c1d4228ea122267d4ce62ac4e95b3b15656c4487824e6f56b1d564fc7f13d95c3d9ea1a18a193b2325b64b5312b50d160f3f1438c8ea13aa193f1945677270a12aa71bf844535a1cec256561644ad433594d4e0e2529d5bc3d26bf)
(k 8 5 12 0x43d1908da7e1221e3221cbf3bd2f351070b71b9e849da5335f8bf4b8cf26a83c3d4927e1735fa4e1f3b27e24c7acce0e14f3d1475fa86369f95827c5bd2d0f151335b8830c15bcf6770f7784548aa94c6ad0cb8c9154382b33383a857e9f14a4cd2b25b09a187ac24f6464a583887a5434afd1221cbf17f1514b0f13395c1d42ab63ca44497e1b456cf456afc529129595929236890954488956cedde2fc53850a9ca567a54538a7236b74abbd8206d267152cab4838bbccd7e7b8f713383afe762b42255af724abf3a82c902ad43a7c6e84aa9499a76dd3389f9642aafc52a56863dd352560e1df2d0e2bf0e69544aad8f11))))
(br 117
(br 139
(k 8 5 13 0x33cc709b9fd8ead037b3d362549b10ef548adc4beb6ab1362ac4dcdc5f6783f50291091204dea5358378ad3ca4443e3694b2413d021373cca5baa59086f26c379037d13641cde64d460a04893d6e6f06f52a372b24284c1d2aaf04da456e558ad212ab3bc2e9ce0f34155c1c73c665e052c65036516e910a550be42dc95b2c1e43330773e65e18c359bc4a440ce44097c3397b3c3f4964151a67dcd5e12c23d1b40c154e254274df0510ac914a269193e9e4829ce1e547b08ee8cce4a3846c14e7a781a46633b3cee0f35b26305253217aa325d20a2749acc51597a2428ef50c93391f31828771927ccc5190a53cbd643732421e5217a8a78cccd5683)
(br 130
(k 8 5 11 0x90b9c1029795840cbd1b87b3c31c40cbd0e73ab47a8f5878adc860eab12e1478dc85ce5688395a4fd473253b210de1426f93b1d567309b29d0e25c43c96c85425321e4dd0f90abd9e49465be40f31556898b253a2bcf521e49d5b3906f7a9cd23215b92d1ea9dc3c2633b87be44a8879dcaf64894bd44a53f4ed65432155d0c2bc50bd556242cf1f273a9c224deab87a0c778a72b414e9a1ad5b259093d49c49458d1b375b9299dbbc3d49d2a6ad9b82456f5b192ad92c861e07992abc5baaa494f32183892bbc9293951dde87a9c2565e12b2f9cabe5693)
(br 151
(k 8 5 12 0x11b06363c1d0f1378d8256bb29839f210f329ea631ce7a9de91528ef22a84865a773187b247388f21ce66f4eadc1de79489ce4244bc1c7ac3d0e324f93bc7c9de192593e47c9761ecb49ab412523c3d6e39c92890a4ab7adc3c86465090bf0f6781e55b0f232cfa18282f967c3d060f3250bb5d28264925a9ab4299091755af9254909192e887a46a70749abc464ef8d87ad761e8490f1f3093c8af279092430f1de892122b4f987839e6721839e68224a7121c92be47e93115f258794321c579e60f213be2aab)
(k 8 5 12 0x95c6c3be3683a1c13ba1bbe360a99e556c78389329c95a76276b7b9bbe1f3d049956ef938b719e5b8dd55cfc399bb478d89114a2bc3b95e9528e1bebecb48adc7a90e4a9474cca5254f2ab83867a0c2dd07578dd50d4c9d9539ba562a74183a4e1f210af83853ca61e2664cd57150ab99933539332ad9e0a79f947504ba8357c6c40894a9d224a4fa12953a449294e529f69a32440c653a324a11567aa767b0f0ab3c89d0934aabca792aab94c1e42e710e53d9e14f3316e1ad4f3d099b3e922ae761573b90c564e2854d2768a843cc69a9d16e3c8af1273b8aab45759e50d53126b715e282934eb3eca1024dd5ecf658932ac579214c556c99dcf61ef9))))
(br 101
(k 8 5 14 0x2e9c653338394306d64a4e1f2112999a020c990915829b494a261eef0e62052e05364c85ee1ac95192b712e24e42e711a509024853acf87a9c83882c5449c3dde1075b821e0e93509647b835a4e1ec99084152707036c162a16c3986f449b62220ae787bbc36a2a9989314197837a24799ecce0e0da877b89d9292e86d82cbe1ef90379c415592269e50e41d3e1bc7c8249be0e4961ea149c852e20a22a36cbdee872222049e976669f63ab456c6f0d6ef4f8253214eea70706eced06244dda1c3d6e12217502256a72122295be41bea70709acc51910321419391221750321a1c3d9eaf)
(k 8 5 12 0x3f44159f0f11764bbc1eb2956542215932120e3dc73a7e56405de14ee7192ef7e8ef8787a8f59a81c9ec2fc1eb2a1326427322e11597bddde12aef7e8891eeef8786ea84c990a0c7b83896cf7838f7112e7173948bf73a56560a6bf2032f8b82f85f33cbaa1326433307ac860e4d61e8488494b1121443dde4a9c5923dc4b49ab9c88c252b2b286ef4492d39c739fa42bbc17d4a738fd42c84f2971de07995b3c2b9eeef27a14a295de79a082f12e7395a561e1baaea84348f2957e85b9e41c9297a9174a66a888a9cb55daca845087d3ca9642af))))))))
(br 99
(br 85
(br 60
(br 145
(br 158
(k 6 5 11 0x14f4fc12d77db4a4aa34f928659f6770513f7d8ef10b1f1417ccbed71304b9127d6590a496a30f0be06f5691f3e96c4a51245ae89388d9296df25747b4ac1c43d074a9075693721)
(br 150
(k 6 5 9 0x3851341c3860a2b44d49e0e6f0f683c5c8b8ef89bec2bc4b97ef215a17e824bb58468dc6d4d86d1bc224da1dc8917d1a37a480afbccac923d9d489953b2c952b09)
(k 8 5 15 0xcb524878fb89a0e1f713a4d741bc83a3f173ee276d0772d9652560e3dd132c4952260fd2a58db4fa0dc89c3c4a8933de0e89abc1cd2a21e953ec7c25efa25c6f494684d8f78fc1d5b0915b1909dcae1e89a0e21e9756c84369071e757ae92b2c4ad909398b939292898de13050ee4b8e10b6754a89312e24e1e775291312952c1c0ee57948972296254d4b2b10f41d1325c7ba6d4a144839c47d849144963f4adb4fa4bc49a543dcef25e8a12f2bae9f49987326c398fd2a184a08cb879de7d2d883a4c613892c1ed5e15e733e895105319f456d5e18d9637b1d3d1a1dc8fa6c970ee1dd2e1dc87946c74f56c940df2956824e1ecb1f719414fa2244dab417cfa8d125529124b916ba20a9c89322717a09f444d4a2327d428c6924948c8ef3b08649666cb1135286fa5883c3e6693368eb2664b936a5083a1ecb4bab6434d)))
(br 139
(k 7 5 9 0x106892ba8d1075b0fd2731375c7c509097accc9992d42913449071129cdf52a6f2264a52d799133f43da369a12b019f8690de43db494a4af312a7b75d1c44947a192106f83ccdd6404bf12d4a8a143cac3495e7b799392241f63e1f211db52b50a1e26a5)
(br 137
(k 8 5 12 0xeb0ba8ca0c3784a68f83449eefb10e4a68e55e5f3302f41dd61b44bc5e21512eb1099582f9f6821ef5307d94a5f5d414e70737a5425ef9ac8eba38890be7d43a3425b25799294b5121f437cb4184ae3ddf60668999a850ea511fa59291fa89879211132947c44cf5f212944c3c3e94af93789592d9e9be6628447cda2ea94759623854a7d27a254a53e8eb2965a4b9283ebac1bd2736a243e86f0ce6936a5441d2a43d121d6af3ea361293)
(k 8 5 15 0x126f98f88f9269795c143e60a4bc9f9f33384bdc4492912f2f9f897109534f997d0c504959789705e73b5cccde10995cbc2568f9f65299895cbe12892660fb299e91a970899dbe5270f097d647b9bce643d254245b5214967a6f4ed260bf3b0bf7711fa0cbc949215065e6f99c1c4960a1f21f4f997c263e4bd3321299941427069323210c3892f39a4e4b530a5a08972542f9f6a61273f82899d3492d065f2183bac9da7e999278490714d93d245691a7b4ac998494874325b335fa949992ba687b9fd1e320df6312a9da961e2671926610ead509bc8ca4aa57cbec3da7a25aa54689f9f3414984b60f2b27e41d264943e64b0546c9e124b54749441e5a56ccc929259792d99912a525e99909a3a3484909ab90995a4e32f3))))
(br 68
(br 137
(k 8 5 13 0xa191bec88ccc7dcb49e887933abe25f615d26550f93792d25afb9193313d30a3622f703ac44920618fc8c96c451a1f40dd1a4949c247b8a4b2e123ecf71070919632d3e39a387dcb48307cc24b69f919333dc4fcb4de28e27e73091ee28f234ce12ab909083a7e136d46d1445e7efd212ab96d7ba672d8886f0f91ad114392d4444be638537c25266d1f6888fb3f506498a0a4c2c4c69f9f89e9f715444957b83e5fa3ee7b1109f7da22f7262a4cb6d685)
(br 132
(k 8 5 10 0x2544a89379afc88a5610799cb5f679830a1e4d98c8f8dd2547f3f91bdc4a9113086f3e95a256cb12d27e7791bdc24e3eeb6ecbc293235683592b330c72322214348ebaad65c3c7a8dd49895918933e46e98e3eeb97a5c8fa46418aecd456c8d964b44987dc1e5af35f91527f2b2ba9995b4fe570f2564c488cae1f230773d4ba3747e4b4873d4deeb1264555a41e5af397838ccc4ce5afb08d9fbcc2d89f4b48313e7131896cac0fd3f1f9fc8dee6d)
(k 8 5 13 0x2fc5f9f44f5eafb088bf52a61162878fa162f57d8cb444445972f30a5c32d11378935f84450e7a9be5e6d222445ba3bc8ca1f3321f233e83f57e37443be67b117d87ea162e14d9494a91bec9e92b48cfa295f70f27a1336ea473d7dc44798bf4bd361f488b74fd42c5ec6551350cb8acbe0e48e1e2b53d0e307888f32fcfd1626e894ac597071de2c5970f3e911222fd05d8aa22147a4c5511c0ac43e8ad88877368445fa7142afc9a91591895d1e2222acb28b114b8bf2569a97e2f42cf5f62971f1623cd0e3ccb7150f35f8b118a162f3f22283848e7a48e22b5c1e661bc37a47070bf256fd2dbcc58879d44de858b8a793655123444aa9712a255ba850953793512a6f5f9b5f72d04ce6a714b6460fa9dc8c48e67318792313b8f9e67d073284388a139a168afb8a89e8718386f1b597331339693d27b4991bee22f7)))
(br 80
(k 8 5 14 0x8d21e8f817486531f2ab9d4aa0ea3bbe51930a0c44c3ad13389367adb42e85d184d24dc55071711111141e5a1ea831cca44190ef9106692a89f464254ce135abbe5ee8d1157c8eb3e67a87308eb4a4f9256751f21345d38a0c298ad9486710e4f7c92a6f11a8c8dd1136ea1c9a88220ef74fa35f261928dd2321a4aa0e46ebdcea83538dd3e47ca7c3cc9fa789f9fa1e46626464b13de468306220f237b843be42f99cf730a34267116e87191a0e957d9cc3cc33c5e720def348e323f48b95e3f4831309eccc99cd67e8714e29e7af77c9113841dd2a566420cf59384b33920e3ee2e4cc379f73d89be5ba85)
(k 8 5 12 0x4bd5417e7d4991343be45f8dd1b65224b070c236d7489b76129520a07bc8d5f258387b0f7319e689c1c8883dcfd5f2b84894924fa43c7ca154e8d111438fa20d4e41426d2b41eda4ae92f725a27ea4cadeef314920c6e36c4e1241442a9c4f6233312b2931320f3536c252a690a2a13235786d438a70eb2d8ef094b824e5224d7e5922e94891c066a6919624d7e16cee48c65de434d2657090d219cde7dcf412f2b53816c9257c241bc88a0f59399647a16c2225b95a9c4acb62565b349bcdb2d4a8f3226464c2af21c338eb08384c8cc243c7591fb698483907659073ac3dc8e3e5939820b2c9d9a49c91f9497e590ee83db4da951d624a4960f23252eb2a9511970f090c94cb2ac1c44c7eeb3981de7f4d0df2b02dcfcb20e6123f36a4cfa4f52d2664f52d4a9a44eca2498693683ecf67d9e8974ec6996c650ab1))))
(br 121
(br 83
(k 8 5 15 0x2844a8a8bf54281085509291fe988db2d253150da0c66d9bc25220ea4650b2d28e11f4d8a83191f5d919956218c568af758f70fb3d3487d1ef2b0a3badfaa10fd75996723f4ad7cc4c369fa56c65022bcbdc1426f3d89bdc569d63ddf229234a443dd5a718a899a6e818c9ad1acb16224448a3445e7213f137ca1489abcca234429ac428857d9d6b18ca0c5892a1548f212951ee8d6591726a465032320c1862a82a355e202b116319429ec939fa20cda20b234548a92382cc41aed214a911b51a215f313328194f6732443e64b15091a4aaf758a1608c106f57bae9215eeb1826b7cc4e7a28450ce46092d34bfc1bcd7151820de7f8da1948d48cb437b04b22bcc10e6234da2346f2308d50c541bd836b34c140da959393726eb13289ba451b099589bbac4692d9bcac4086f609ac75875cdd06534a195ac63293)
(br 73
(k 8 5 11 0x9507989bac0f70746be44a8f24062a18220ef94696c9492f7cbae267d041b062aa893d4144fe93159dac41e48cbac969acbf52875c651522a526333b0c193858bacfe464f2a53eccc5b4863e4a10da910ee795287b0419ecf25d17e3b8792d83c9234d419b41ecb6a883f906599f92b5fca541cf27d588790f6b10e29120e2fd2223475a54f26f07b828798c891a44829e60e2543dac4588bf24a4450422a45d6799e9152321e5f34b939f55f251078187b0959582557f25b492b107253b9b6ba1b43d8830b72736c965a22b2b11595cb40958996cfa16c4a924e220c9512a7920e12b07609c5d63da355f09)
(br 87
(k 8 5 15 0x1021e5234a9151ef1314d220df2928eeb252f92524a5631505324e9f8087c9fe0f230de4041e5225391d3cfa12a5d1224ac8c254fe4f4fa9f0792e87908ad753f2d9fe460ae31c8c913e8249073c96cde8d12a23c73468e110541d2a8d2b4b60f72da344f922ad378415d73913ef93ea064a07791a541c41beba7d48a7e12cb1f291a2645475c4d193e91911958a7c8c91aeb8485d2ba25497230de8ca34919428ca7c7b8f98a85b5f9478ca064a2349f1194088cc4d1aeb8ba0c2d8794085b10792bdc0f930c1e4a2047c9862ebf00c2717c8f3257ba354a0ba408fab1083928b115aa59188595bdd3e0a55694c1e6962b57f171ee4191741d7e7d196418fe9a90517f095692920c84bdc849eebf3e91480a0e1f60a4ac3cd2423613357b9350fb855f9c5227b)
(k 8 5 13 0x1172b41e456a25f6225193ba944b53b8987b92a0c41e4a8b94222a41d3f92cf48b852d249526cb41039287b256cb1debb094a9f5621423c9747c9622bf0399c8c1151249cf2244ee1621bca7c14867b87ba04a7c8cf3250ea1fe4a4888158c5c48ca3a932b829237bc26067b56a3c9393d7b8b115a713f89ac24405620c2f711e30ac64a2532b112ad8496e06224f742811984bee5a1754242ac50613b8abec245f7230449fe7e5d1125761245485419f48c88aa26a20fa16d13151f69cc967e20b2324a9194995d76123ec16c9da0e6b7dbfe5a6d081378fa1bcaa524225f6ff1122a9be5a1fe0b68958c54929858ac4e7e252114b19193737a261224625b1337a244967e8136ab5969f))))
(br 73
(br 117
(k 8 5 12 0x2268c9e44b6326f07989d0448d1f8192983c9441e7610a5d2c91f103137c88d41c46c14f213d3cc4c484f307378899c49588382a3482a529520a4168e416462aa04416461ac3ec16722272941cb2910319f67a4dc8fc8e064be0e11a3592a6f0aa7d829e64a1f3131370525e20b257c9e448e56829232567194891cac0de8d96c14f295089994dd25e7da984de265946a4612af06b1df23818a6cf60e1768211593a27050f237a2707121232a8ca6060df2f83cccfa5a425f13ae8979ac1e55e97d9e5b5384ac42be2615e60cf5093a909213139483d9cc90c9c77891494589233957c4e0a0a19eca447963090da454b13e839b04609b6b216c469b4588aaaf1b92d90c1646a7)
(br 101
(k 8 5 12 0x1b5090da8486d82cac1b52b231ba0da95219052aa1212a6d50dfe1b436a56470f129488857c86721295a44db1305d3c8798483bcb4a0c14de4249e9bc1dcb243e7e909e4fa1749124a899137f8699d909226ff39929425227d8a8909953b4543c9191e643232761bc7992bbc848f220aff48cdf073d87907384909379070b28fc3d093c9f51221d1510e87a226f20a49e1e8c9053fc82c3cdea7226454877f92d9ca3214d194193f41c3bc8c839bc829f4f32520e0df0792837cbc5260b2322aff41e5a47c82c8c3c95b9fcac1be5e2c70591c4c9293f97a470faec24dab1)
(k 8 5 12 0x6b3fcf225d8253447cec95a335112b47b056244488bfc3c9074b888d1cff608b12441f9fe79529acde3fc3fd36530d6182950534d9e6460fb053d8bf0839d92911a79919ec888f2dd48abc828919e4ba2447f9e4da1e43c9744a87b489b4de1ec1e60e60cecff2922be5241cf20f30705b47e0a7b2bc8cfab108fd2d139487907948536637f895a5447ebb4b918272bf3692ec12469c93951489d7652998af319e676a59291f1e46ed1c3060a0cec1958f68d17e3d9116ea4441e5a3fe4a3d496c1c96a4b5b3d9251239283b0d21a4de9536d7448ece5260b2d95ac61303)))
(br 101
(br 83
(k 8 5 11 0x2462222229cfc414db532124292d11131cdc40881219bcdb2f89a7c9287b9580de958484a9bc9b2ba987b122b10dda487b84884b75c29511f43d2257d0f4698e8611b1512f8a86d2ba8d989a43690a45434d351b191fa4f89e98c67131a6bdd1af989bfc368a6cfc7c8515896cfe1b49ea44c60b19f98df62449b0ea31919a59fdfe15e331fe464758cd1aa111e4b50ab103692e55408b125a50c4d0a21f290da43d295690f9ec4d2253091569f623c7ca061e464fb10546c3cb64a457cf44f487c85224f15d979357d8911232987ac6c6633784691eeb06d82a129511e0da9584894db509255f6212957fac4f723)
(br 86
(k 8 5 12 0x1fd0220e849e4f69111f424f2244fa123929e48193f91a044693f408f27d7fa6c20e4260a909e4f6970ff2990900f2f929c7e5eef3ed2e870fa2c44b8df2f998b10891127b378b13eca458a4206f449b6c663918224c61d67e424319bcdb237f896a24449b47c896ca62a8893d1424bca6a7332124082dcfc6336c8df620425a84c8cc63fc31c8cdab10713f90248cf93ec84578369f64a84c142427ca84508929ea24fe48482a42494bca6063ec319232da243e90c218ff1bd132d054e526f44c240bf232d8106472524a6b40abc8485b4093f23f230c66f449b6269f)
(k 8 5 12 0x9e4a9f448a262b91320a2460618e26838d4fe8d037a1279489ec2543e5426312a50ca64648cf927a8289ea4652123292530591c940756ea452b09818909bc31907379643e4d6810a6244d60fe8114d1f91c9497a6e91c26269f028e533ea441dcb695147043949bcfa7b9187d1d6268fb2f0f21a52a1f41fe12953dc8d1e2447f949919d447a268a894a560e6f0ea124754893946676fb2323ec449fe7e09325579744493526a1fe9aa45135d84857964890aa24422a26bb093785921261215067d06f92a3206f9985b7da26a22670722a4664aff2da4551916caafb9f88310648d07999bc99906277137f959083b1cee46fb9690744505206ff0de99837c4ebb2f02da26be44e0b23849b53eb1)))
(br 117
(k 8 5 14 0x40cda4cc9a9714f588694251ea71422122860b4f538256867f29d5e83061378811fc40a441765e414fe8d3063f9224a905469bd5e3d4a10af3d60a8d03ebd6fe7dac54e2a682a34919333ec3693502ad0ce9ba42a54dc5c2055e1028fab44155a1fc93ca5628f1024d481358949379ca44deaf818912340c26b47ac482962a74181e60695117819254260a121184ff0312f1f3cab48481e4fefb0fe1363f094bac451e420e31f2a6b1233218b89b23f3d9293d09b2b64a47e7a797ca121e43ea6c989de15a4515a813f890ca4388713f9e68e9182abc1d6124552d02dcb52e25b2b4ac256211eb1030be502af82a9e467b028536f98ba26213134ec3d4c3171f64265e97588fb23e84925425372f052903334dc5d5a87)
(br 77
(k 8 5 12 0x1212432723f054a423dee15b3d15af7534f72329a0f55a1b47914d3cc854aff12e1ee915684789182c955e17e6d1fa2aabc9492991a44894f85fc649dc8490ccc465823cc9414a7992ab5fe7d20a06320a913dcde463fc3da455b0912248d1a5687a87ac7c7a9fea67b246295234955b21123a4a73051f24094d1336e9e47f52afca61053dc8c47e0a8d0f20c6c10c6795fa942352218c18e42a53cab4fb17182508c1286324dc7f0f583ccc4aa9e222fc838dd9989298c35925319f4569ee0641a7e76088bdd4e7f125838f61fc1ee22a74aa7e461069f15a819067f1011ad023c881495033f87f50afe2e4b525031d262a92ccc4a836d0c448f3335fa9420632143193cab4998a54aa9dfefb)
(k 6 5 8 0x3bc872122983ccecf61b50eff25a4283fdad232d87b96c7ba14f69f1fe27c40a36262142153e7b5887f8ea2c62f110917f919a69198bcb4ca232ff45deaa7)))))))
(br 87
(br 129
(br 132
(k 8 5 13 0x2261ec9f92eeb3887ba6c3f9ee8f45e6e8d0973884bbacf2ad12e1e6324de5b9e43eac53626c4d994fe136b723448e4aa38495f2714689fc94a3cad3b05758968b191bd48ba747b96e3dcc62750607195ca494bac23de6f73d91426c835b8797b97e59192274cf3cdee5fcd52277056c4d921f5622c433d96711076496226cea650ea22671568714e9ecfe20a2f8b244ce2164d69306499f5d3e92989b2c329ee2c8593e91a6ea6d229f1962c53632c16e799ba6e8a16e11a79274de9b75889a6e2dce2cb123929179ba6c3c90647d6226e9b5bbac9e162cb0796ea4d470f238bcc11a37a6de60f24b12d0cf053ca3526eb9585124aae9f40eb236e93706f83ca4d6037cb4eadd4da7c20f296591f4d91f4eadd2295)
(br 139
(br 77
(k 8 5 12 0x12120cbf2022448d11b01838851bb2723482c7e4617446c14b141a7c9091a24223dd6484dd4898c37522245627b3b8911d68d4a90703f93b90c8caab1222444c983846d24495935b47ca68b192ca646914f8eb15a20cf69d0953185520f2147d9223446c7e7291409f43e91a07b0f721589f475a429d13a58905468d6791ba2c4b240464c7cb723f4390a44ee121589f4508a7c1d627f0b7948fd06b929f4f64849ab260e485ba914f82a9ecf326e2c6b62760e6b1e64d60e445050593cab493af22aa74f67f0b79b89d2c48d9a94b2427ebe4c11e6eb9cc7d021a48f9e45b93b6d09d5b86b8385ba7235758756ea452a6f)
(k 7 5 10 0x14d80ce423d22a2c941f502164a6a0646b111e44d1a214919394a4de9112392c14ee4e4e723f372724e66ea493730dcc308ad1f5220f59b9bc929e53a6b29224aad8fc4d02eb17e155529fe7217e91928b13d88fd3c29643190a590a0a772423cc7b9288fce4ca485ea234a127446942485134e9ee328109d79a55d683))
(br 146
(br 72
(br 148
(k 7 5 11 0x7123ead038ab4f620c38a35d65923e414589ec8f95de632d6e772260eec94ea7c32e464f5d61627b0b13d91375a4cb20c69b162cf1922c5961450520a49166467b3b8b14a84b8c935a4c8993d8886b44d92cb11a64a6d3e7d1834d4b1918a58791eb2e1e3ac4ea6e3e4dcb1257130cb9b9148387b588d6594f8679644da752a6f)
(k 8 5 14 0x93468a50b152bccb73b89d13a4509b4ea04953785b8eb49c1452a3ef3093275de3be9e2c69b7b89d1f63620437b2c9b2ca0b74da553a518fc8cf22dd350818dbcc5899e2c43ec85bb110b715a7b26c5b8cb37d2ca20de9b4a88f8f67d58846ca29b7b86f35c8cb3490b74d8bf13b219a8bf10633c4ebdd02296f72fe6b1b7982269fa9cf467bde0a0aab120a3cd3f9e8f7468f71966f56a0420c9b2752a7b8379ec95b75625907d588ad275027923e20a7b4e91f0cb79a74a60773d8cf65d8c166fa9babeb69ae7a1ec14d266b3dd5b9584a9ce6f4d9a647390f337913469134d458bcd233e84ee0e6b24648d0735b2ca5a429b4f8b716323162f33b9050ea5883b93a41d849b82c8e3ec9))
(br 61
(k 8 5 11 0x4f5de1d5623bd42590973c87952be419e7994a8d37913294fa8103c92e631eea511a5292ea17c891d342a9f42aa4c648f97b8a51bcf2f3408dc2c4e749830a841f26150a3cc614275126714f89f15af313e274710b2ad798ad07e2aa75366f409fc4eca6bcd0213a8128a7784e95c4e89d37bcd02799e8a1057a7e0c15e9e772da29ef33e85dcff3707da4d3ea281829291bce789bac26c933c84ea04793785bbe47c8c956c468a24d4a3250513713a831029749cec4eb9cfb21)
(k 8 5 12 0x82a46415e6eb047adcf241d023e42cc8c9ea044a8b68acb13e0b77c89d40954de9b04b92a7d2462c4fa33d2a370cf4a8cf4b89533c971be0d963cc9494d7bc8c798658c979c7e47834d83ea7ca2b3c6e96e9b90847a8433cd69506f47e460f31f79a6c47de61adce2433d12b3f67a0dd64f06f107a6d143c8c627b45adc8c4686111a3ea7cc6cf658c91e49f13d3de46758b11d641cd63aeb681738e7324371cf214f9f4358bf4a4eb799373ae466f4d8bf0714e95c27e0e6b24241cc12cea1ca42560f23086f3249cc1cc839ad2a43d131d7051823cdd73d319e4304ea25ce2242b113d9fbe4f21233ca52ef2c8b14853e5328a9b8b14853e0732cb0483a1e49d4a794a9bd272b)))
(k 8 5 11 0x9f26a27b358ca4219e79c14a3c8447d031991bac359058f895c46d648493d7c64c16a613b1f057408e2f9257116789f0f74892a6f13e32a0de623cb121e7910f9e8cf4f68b1121e255f33513f2191b2c6e8dd41e7641c75c644dcca4ee0321739051024a87f7ccd46ec6c3ad623f9358fc65e644448a4265cf44d643010c93e66a516221e6435b1357986f3cc7e469b0a2c46468d88113a838c8c91849a93b3262291136eb5884094d4d522f37b89d3e441ce47ec460a39c5892323048cf646eb0a591be456e464d6229e8811dc4e962194af3d75cee427b))))
(br 121
(br 124
(br 139
(k 7 5 13 0x2334911e2b6932527e11e5b529274f856d24a2cc449cb6516469c856d24ff4747d03130aa308811fe96bf08f2a97e4f8fd4c52aab1fa516b61429d1d61d69d37a0437855bae3e1bd02c99783f895b1d4d7e9b0bf218a7a271f7e8fe02ed6e3f2f14727a55d60953bc9494acb4712a5fa268c9fe9683)
(br 132
(k 7 5 13 0x950f24bd4725e4fc9b49cb679a48f798945262a58959ad5e0e1e525898933244fc4c8989a96c9a9269264bdc4da8e7907b51dee04ad1e925b07b09f898494aa4f1a71609153dd936d95a349287b09f96cc6933887f1d68f3cab42565620c46965924c45445fcd6b64d52b2b13e8ac4eae26c3dd2c52e9f234c427e461ee4b0744cfe4c4979745964a79255d69d)
(br 146
(k 8 5 13 0x2ea84275026f12a1368d18502691064edee648834087bcee2aa513e2467727e7629427c9b9dc8ed213f139c8bf04ed0536102bf2db233dc1465846984f71310714a40c4cc3699f82d9eca984fdec27def15afa6e4e24cbf127071476589530a04455967720e1ef151ed4227483b2c3d985029fa59fca58817b8631bc558ab2d93cf23dc559e40c2817b8933ccee0e324418959ed264ac7b8f73db2d4e818991322627c831ee7b9d9c444d1a2aa0455915499e54a141468cb278469bc7d4096c71196538cb3087d41c378fb3d3cc4d2b4525e5b68e9c8949f42adb67e2774b2562ae5e2c3474ad2f29281a59e62a2cf2f0a19e89ec8d5b3f0f224e569523e4fc8f2d89547c8d29d260ad3fd1cae93f56c7cf641a0626eb)
(k 8 5 13 0xcb56c26e4e7f102988c1948f323196154ff0508d2047f4fc54958953c8832b441d1a7ea5420caa9d40c4c658933f93f1264f9fceb8a93f09f659367f27a2ae5b1fe6b23838ab86096ceb0f27f46a4c55926a2849e56937e83ca4ccb3fa549f12724f152d89d2b5d649c4ecadfa818983267a3f8cb1c49d7ec7c4e84e94afd9f8834f840d2c3d99693bf43d89b3cbae57150c95588d3d89b3f93528f452964d9fe470729a6e840a750719a79f44ae2a18c4e89d9e84da04633fc7c1374f8a8a127a938a4a062a6f7ecae0a20c31824a35923f47e92b1f67a950a2a34926340b2c48c429065612346a56f7319ee26a7))))
(br 139
(k 8 5 11 0xa494afd0ba28493c8c94891a4a94f655c4c6e9065768a07d4d95da283ea6d227709b3fc9e4620d4ab1226496962969cc4c4668a245627d2269d809271d7397e8378ff2517e2fcf70114e37bf53611b4911b4511b232eb97bf506810489fe3627475cc6123ac6f7e9010918084b3fc6d7e0772dd1c41c48cb72ba39e483bac1d7393cbf55611ac110960cd48091a93c8c809019ca048491aa7109b38814e9bd3695)
(k 8 5 12 0x14b252521419fca64b0713a1269d759222443ad591d739246ba7d2487589d489bc67846a4dd67d3cc1446c60a37413e83acdf131371b53bf41d44955859dee5b4d92d2b271244274f249451e4a79469265b838931268d1ee2da8d20a969d5265b6089a88d94a6c1e4961247946a4dd70925213b94a448dbf41ee520e63da05fb4f3e88129424e81898b183d1411a5b82867927059494d44d072ca464a4a456e472d12946865a14235ee4a924e34513a588828f7a4b051a2c437a5ac14a96c6788d4d8f626c949ecde24f132c5269184892a541c4fa26d072cc0480a72f70711560f671958fc488e24ecc5ee09d2d936910c2c14ac266a9f)))
(br 117
(br 74
(k 8 5 14 0x7943c55c6c2ae7241d0594d0c8fa0c4adf247d2b9485b6532b82c8c499562af4520847a5e37a4e5612339196a79f44ebe44dc6c4e855d2ddf1328e6781a52967c8d362744e9e45b4c13c9bd272b8289c923231572913b210696787396c790f26f49cae1e4a60f250959bc7ca6e4606f9ebe529067678c194833b3c33e732995c3c6092b33c1526a707947c8f88d47ca3a3e79919deda0ba96ac4949ba1bea651c674686f588969d42352fa3c14f29395c2491a0e20467891909bc67853d2498c2637234d840a444e5232f46c234fa1f32f37a6d0717)
(br 124
(br 137
(k 7 5 12 0xab15a1933d4945d0f2a6ce51a7b1211f64a2342ae7a7d3ca4c52a124293d06fa9a943a93d3eab52627a8325656c5d42214c09ec50a2e7f15a212793e8829e4de46702930b6c8e4a57464d067b1f4698c1549d498de1069d10510546d1c5520a9d499f44151a4ad3a6f928832d64e46f829ec4151a9353846ab51f20e2e81)
(k 8 5 14 0x8cc3c7e905469312b737192ab11a6f4dc5c97a2a0eecf8790519e82dac3599e18e3f2f0a1205364848fcbc9d3b9054697407d3de0e8b398b87713d67c7c3ea9a2060a14a274a53b9ee4317b9a0c0f33d29e1e27a4be564acde4ae130f077a34f31f3191547c11f2b8792f8fd0482a9d02931418ba3215b417783d9449395849a328da284d9562ac2ac9b8fc5eda8d0ab3b9029d07729ab64a23e2acef0912555c565e22a9d14e0f2773eab6420e23e8f21e47d8aab41bc9d9e5264ecfe8d2723e82b9ec3dd1e56286620fe8d2744e8972ba8db6d1e4a7708614f4951e5626c4ea9e621be4a818292945424c7b4eada2047909d77aae2b2513a3c8ab8a8829ecaba788d2742acf3150ab3c93f82831aac4d90305b5a5f4f2b8ef20497c3e827d06b03da74af0540a9e7b23))
(k 8 5 13 0xad1f5224c52b9cc8c3f4ad9ca3f13121ad8fd16ecf3789d22a7d292a791a6c1dc23d4f198784bd36cf13a770dec909b3e853a6d1b398287d25e08f90a963289ce5fa830ee9e94e2ac276a9cf4fa4ac55cfa53cf4b293878274faab898246ca23f29206263c87712e3bc7c4a6568f8f59ea4a933e88f53c3e4628e9ca4421a0451d13488f2b711a1069d3baac46841cf5214892b03ca7491a4c8cee5304349a9c4852225c9d244ee16213b4b92b2453ce50223451e4677558a0a05267d828408ee204f21e5479cc8c2c6727ec4c50905468a120a8d3b91347aac18e0a41672294a1259054680f648915637ec85053ba0e2eef)))
(br 101
(br 124
(k 8 5 11 0x1fa12b0792aac8789b8f88a93d8891140bde4a831418795b22a43e6af79786f10767890bdd57630a59df1f242f7559cea72b27a27e8e4f47d908a11ba9515a4698eae0ff5327c4846679a594528a8a83fd2e0a8d02da0a794694c516d627b459fa2a4843fa434b829f5de27e9511f254faab1319e94e27a953b82052a4313d4a92f1f10218d2aa7959be1f230a74789f91f28aa7b18a737c8c8fa22ab4688f0a19287b53a350221f3d27a7f2520fe35c967ab711a2dcf2ab4a81bcb6184fe8d05b0fb2546b24208fa234469841be427d92a053f13)
(k 8 5 12 0x12529c53ca448e1e4d87d839643e90f44c1f4338387d1de1f23379e42189e98e260d24318e1e2460ea73839e448487cd4b225d233c9f443d2e16210cdf2983c9447cf71ba63a98f78990f04e90e1f5b29625e1f1f91c25560df072420ea7912237c960e0f27d2524a4f26f8798d9f2b24a58e563247e82f9f642ab8d833e9735058c26ae19284c6e6a9098c8f858c26ae10ca7ac4114b184c9c58c6e6a13a3f821a44be7d90ca6464551b0431232984dbc14d07a59253dd1ca5a2a94a764a4fd37a4b2189a7c4c60a13e97888b15950111a70c144153a20a9d9e95a81272959188d1419da0d531222746982891588236027b25d493cc8ca6415110f24aa5c95c5423e8ac6d069f0d610fad98c955888fa4a41c3c236825f25cf25048dcf453c94d2c94c9d630129690c153e2432712748a4301243053dc8cfaef))
(br 85
(br 137
(k 8 5 11 0xde47cf2932324f51e23e2ea1041dee8f96cc28b81fa4c9289384a0a0fa933de0e713ca34a289c9ee7d24d6245d0a28430a2e3e891bdcb68d1ba932c923234469647c87d276c94e893588126f93ea349db5c967aef0612c6822c632284588593dd243f542f9163854282dbe410738c8df26125683c5d1a9f2561651f7c8de2147c9fb2b8b92d28228cf487a430705b3e8c20fb454e62edd5887d4841f490c7e4af92123790924df24b54b2b22e1ef2b45cde295f2bf2129087327a929230e75337c8491c5e8210949a7aa5c8c1bc6a7395c1cf295)
(br 145
(br 74
(k 8 5 12 0x3e50f2c44f61e4a49ebe521839e44851f3c9110abca4f30f95847a3e4860e2530f9e9e6827d28a2db2b09d95a22222a1b496c7cd15ee2532b0794e8359e47b8fa71a2be60e1e49e8f341097514a29ae72514cf13a82db65288cae1f2520e41e422423e4ee67d044451f2b87c5c7c845cf25ba0825a7938d64092733cd2e564942828d3191e3768a494839073ed14f2f911e11f273573096cc641c3ea3d6213b254b4468fa490ea23c37468633ed14f32b7b9071f482a751720a1143fa9897ae91a4144a64a794ecae1f09)
(k 8 5 12 0x8f9e44953a6e9ac56c11b29828839ec7cf235c3c3c86b22a79374fa12e46906798487911a25c9d3c9364af70611e4fa1eedd5090f071879e42575725688a0f45928504c27128214e927984bdd1a6312124ab10b19aa431b3189d1627d23652514f907d58c244250a5151a324493edadee9f10f414925293a588235f287d14f220c5909d3261f35111a2be4c22c47c8dd58d149891e0eab111e85202a5a0e8f218b8958f7210ee6b090984eea5087d0487d0e3e3e4853988d214c624c4e5f2536429d2c9e4a3892d1dee2141a61e1a5ee5b3182cc4494c853e3743751e5b0a65949ac4faef))
(k 7 5 11 0x4a53a4852e4d51b0f404294f21929d2c8a5319f44e91a41c5c25d924164a163354150911a8498c428b13ec848bbf6a6495090309f4185929d3dc8451e2efd41a7c424923f4f24249ec3c3b8f321308cf0f3213f4fa1e4829dc7e937170f21e5367d22f09a183860b3921e908f27d159ab85b9a83ca5e9787c24e647d091eedd0d23ca950695)))
(k 0 0 0 0x0))))))
(br 75
(br 129
(br 88
(k 8 5 14 0x1349509135a4c888369e64225a839b49591a6c4665a611ba49cba39d291ce7f9e4da2a2add3c416b61fe324b592ff2c60db373c8913de5626e790f61b4f329ad8408f6490c67952c8cde4152b1746b12b0f7293685d1b64e0c6551e4358f2910f2ff5f94d272519e0794b4da838c83b92dbb8891ba811b45b4dc8ca0d3f3b2322548ca9444a465acf8887f12d404f26f0da41cc607f5294c4654b4d41a7c1cc464caa541b3e463ac9a95d4a8ef75a1e5d11248ab446eba2b475a69113ae5a25a9311941b3cf24b4ef12283449b652fb26a5ccff4163e1371b1264d9ee460533786f1d5fe9b17e93928ff24c20e6f3fd366d27d5a4d47fa544d93ead07ba78830f644907397590711f179ec37bfd3620cbf499b65b09)
(br 86
(k 8 5 13 0x1424846f3c892c85fe1e4244739e4fa1fef737c941217f9bcf24d3b824a51298fb4850537c8c828a684bfc0edfe7ba947d8f72525192a44da9b1de21279484da22490a44791053c9b4decb1f61927d9dc829b6c21f3250d7097fa4c1d4849092fa24424d6253537d9c57e3240ba6d3d8524a4d1eae7195c260a4b44b543259082726d3e6aa0fac992855e3f5384c142865a928f910513b47aaa52c93ec85969f)
(k 8 5 14 0xba630f2204b64a5191fb0713e22488d245a0ee9d9acec318652da32c3ca6cf7da4c7b85b126fd3b88524b0746c95a66fd4f831a6cf5134096679aa7502c303c9bcff4d939047cccde0fa18e4af97fa6dee06b3c8da9b2724f8c11e43ca0e908dd489217f94e4a13e3f62224a14e535387ddc48cd5f6935f896a6b1b079206a3192561e632f91021f44ad03196788146c4d59e48b743b8c99acb677111221b414cda791888d9dc9aa366d9c86d1f53f291021b48124aff9987fa5296ccc6ed1e5651d2908150b3e36139338714ed5c3686340a6c1dd923fe66276532b2523f94f67c6d7e0ee202613eb24ba1845fc1c3759f1b246949298d92c18ce27b03bc95fe24a513f83699d0799a6cf3211239ba4a0f66f26cff3c8404b63d9b436a2206db6c447ac6e6a7107b9d9dd925b4b6cd441c3ca0e9b1ee77257cbdd86a5)))
(br 124
(br 117
(k 7 5 11 0x31c7c50a3f23089978f6424084c14a679919ec4161221f0544a4cdacb246414951234aa7502a72128790f1b443d9e6342884c148490e890e214dde3ec43e763ed12713185325efb424ee7949887212951094aa240faef4568299a4a25e77849e63eab)
(br 125
(br 153
(k 7 5 12 0x11167a9c4290f444e6ab1276e8791153cab50f5910627536304955384ecd487a12cb0dd3189d4a93548d9618d260dd38cd6228921ea69254e9e5560712754232cf32556cbc0c14dc452a1429b13f659429f5686349c4a9e5573d)
(k 8 5 12 0x45495c642adba1ec91aae122ae0e9515a255562b4b6246ad3f92928e88cac1fcf323bacf4888ab4464642488a94a714a4255a26b232233d55d5c9229c24e322b62224c83a3dec569022b4e27336cbc4bc7305b6798d4228f3b4a46782764b472da858615a630f26d11197852cbcc643142454e236cd444c2526bf13f1be461cc2128a9c4a791a155608cd1d42bf6184fa247913a4960e84cbc4f8438c92913b3b8aa12bf49c9c3989b943296784ea845086d24e948a54a4c684867a766b6d38a4d7e32c930889cea642511a1aacad10618c7349ca65e0ba9325465ab44aa9c77887a28ef3caae7b0f))
(br 101
(k 8 5 12 0x24c1b5272b0858f8733788fa253e234484f227e566d06f6e9fa95a54e33311224b2b48e2aef09e9e5053e9331864ae13053686d4693d1414263f4313d3ec8c7e9319e8fd38ccd2b0f04a9bcc924353958dd09e9e6827311f27887cd6566d99bdc50c95a47054089eb2439b3c37c8d2a266ab30deea706d425261c41c4aa6f0e26d9986d1233ec5491ccdde25eab13310f2f26689399b5ee42484a4c4268622479919bc24709445564250521271499b61ead)
(k 8 5 12 0x4949dc3c41676ef2669dc1c9287741c83c943bc55ee1094698c92cfe0b1f13d9f87114f278284f93d4acce0e13a6b13a1f67a9515a2b6123ee461e1158fa9c4563f0927a828958393d88905a485b14e3e7d7bb244f92613a9ea56662630520a712124a4514ea561e4442561f417787105b30a343e96b28b2b84cfc4687d77a3dee891de879497b9191df1513a282ef254fb3d428a2a570f21e92bbd261ee6d12583ccc8287d9ec3e3e7914727b2b928928f3335589f2234712992cac576664a4408933cccdbb2152829c9ec46572109ec4450a6e43337f8630635fa942c6639b850ca54a44427502a11430553cac5388788aae1e29488aac9e94a295361dc44c45572324e92a1e4553a48c91cc52555843e6b070792862a2760f2552cedeec3))))
(br 119
(br 85
(br 145
(k 8 5 11 0x43c9513d3d93d202fb4293d1dc29cf67594ac443d4a41488924f647c6313c8d91eb109a953a8ad1627520a9d13a95929014d47b94490a7c8f9117b8a7c3c85359b4829111ae1e43e7a39a54fac921e97837aa3294fe0a1f44ac447b92b0fa089525a6d1ee292f7a2c55f6892022b495879050851966f35c3c80852a7b0f4ad04fa47d491627b8ad8f90f4ad266d11f3b835c3d969592824dd632c7b36c55f679)
(k 8 5 11 0x4565ef7959cc0f30f9588aa24254e66110f3792a793ed048787d25e9d30893c14a1c541dd26416870f3cc94978a719ea99cc3ca4a494da938293b09ea4ea72987bac162a9ca61e43c4f65694ac44b4a0d165e7b89eca61e8988bec3c901928b14859e32479202b13683f48b4908938c448508d73a0325192a71ce80894a22cf7d8c953d0cc614921ecb7d90f124f71b4b1bee228904a9f6225044aa9e5ec912a8f92f649e4e71b))
(k 7 5 11 0x21f291157b8429b6364f41b6464ce531567ac494a9c4396215b3d27e293274ce527fac62a87a4c50a0a1624a905126b1256472953bac469233d9251125d499213dcde1e4871129321e2467992c7c48cf21272f26723ad9bcda2371124a91c153ecb))
(br 79
(br 125
(k 8 5 13 0x4bcdd1116e896a23094a98c2564628f113991199ac42fce693839afc55a1e364bc2152d25f1136c6d9ec303dd25255f86d0ca7b0ca7358a4e27b111255fca666931ee23719284369254a4e2b98e61ce5e113154264e28666935f84ec244fc30c7295c6e5e236e1445ee4fc88a92f712b7bd8e8a06f4127f3d3dc17ce24285f7a98e6689559191eb1b08aa0c92dd0878890a46496892a504bd132dadc25062132726e1dc891885b4de133f499b56335)
(k 8 5 12 0x11a4911ae726a36c24649ce2c4f70b146495c164ae7a99cc839070fa84cad2a8081acfac9222849072fa26b6445593dd211ee3dc7b9743eb260f3538ccc4b446c241b4d71b03eb252a2366d58ca66a163299087d083a57094a895649092668a95184cd512632020e6c93e84be932b84a4b3f7bc8c11f88cf5122750906b3eb2484893cd67a890a0cbcfa4ed2f4490e0e0959aa43299190526621eba20a93368969bd190fac990c1d5acb24a1b44163699a25562fd4a27e2750999aac8d8849c666871ba1b65a4e933958a18dafe6a192ab0fa376524a636a59089ac6c56e42998a12fe36a57f82223bc1c839eb1b64a94324e24c48891b31c1d12ab1220fa83c6cab64c85eec3))
(k 8 5 13 0x4a48925e1132d7fc6c6092d58c24588ff48c40a4625a3f588815298c5896c921fe5b425131112d7d92d848849ec0db093d9ce7353bac212eb0df0f91864b9ce6cb15916d649133d889092770f44441eb24c5121faa53c9921111fc3c87cbe131b318fb1f71b196f7212267073c8890fa79426371f03cc7dee7d9bc9985d50e5e2a7298f829e53357387d426230f398a3c24648649b60a0a33f2152d03cc1ceb1f84bdc6586b0d679222733e9294c5254e83c9f4588f2cf9ec3e46ab067c3d4e3f47b9ec8286f87b259614f4511141c41e5a6310f53c8ca2c915932443d966f3995929501127a0c1e6627b0f404a0a6707919e55721)))))
(br 96
(br 77
(br 129
(br 91
(k 7 5 12 0x8310689042a4f23368f72d08bc6cda2871f82a34999ea162678f87919d0680836a248d8488d11a2fd3a8105b408830f94edfe815f87fa4ca1c7e0a6d08d408eb11a5b369e64a5325a22e830b695368494da22e5b4a9e48ba142772545cb6815fbec0929ce4e7b0e624a733686dadc8cae57c2057e9d063af88b98d7e57d014a8be665750508295094afd3a731331024151b579196e3e6f)
(br 82
(k 8 5 12 0x1f492bdc3e9dc2527d24a543e43ecb6bf40a741f29d9a8778c911163197f83491f75cd6461acff17e8f055338f77c9be661074fcec7c9073e53f237d827e524911b9693b59e9ab11f60971f27afe2e27cf90de7fd9c4f894924de1bc392dac4839294f87d0cf537f823e724f3fe2ebf07f9233798df2f7929b41f5fe8b824e3e0b7257f9f4ee0951f8d6f31253ebfc0833692b33aec5cce5348fccc8cbfc9c893a689596c8c3ad3317c5c3ddfe06d58d5ceb083d5cb7330c6f791c94de79)
(k 7 5 12 0x7910a9f0bf799fe0ab96e46fb12a2325540ccea225425240a7e46fb04d409bc921349502c9bcb67f9f64a0de24a593ea54ce1bc7d0ba117464ab256ea04f222ebf1023dd178da7c8b8afcb445e5b6744c24449d61129f2d94c40917127295f94922419d7f3b9a91722f1f22ebf0b60ae5b9f8f2ff929f41ce468b917041279ec4462e679b83c9f427e5248d1731d7441d1731a04409291a4f305929bcdab1)))
(k 8 5 12 0x4248da94215ee8da9c849094290910aa73985083fa94b7334242a26d42a9e6a9f12d41c40afcff1726e5391f4a84ac7e7a52482c7c13b058f94a7f93853c55092470707d13e1a60aa73fa671f7bbe42126d9187aac44250aa739824b2384bdc1337f96c79a9ce71b4a84486eac46ea4a5329d0248c7d0faff4a8dd3cc4ac8e4e7f8b852a544aa7c24d4e2fc1dd4a6b14e813fc9df2fb12384840a4e0a19e48cdf2d2131f5892925307528418791072f7ec644bdfb1f29a929336245bcbdfb4916e2dd0a16ecf11b3c9632b2467d90aa796894bf5258fa562e4fc2564b090529e64f1914e3b853cf452cbdf64bd23849230d24acf2a514d5ba162f4909ea5efb8c8cf0fe831fa8298e2ea125e10677247258b840b3d3d22e9553c7df2eb))
(br 117
(br 83
(k 8 5 10 0xb108cbd51e4653a831198f91f1069389a0a21c8524d02f90214cab7899293d4a1829170810fe40a76470511e428859592b2c903133d8b11630527e2c60a7b0589b4819fb3c588b2a788f329eb1741bbc84a0a0a13fc5de6414f939882c8d1f2148991339913499132268f9f482f99e93914227af94293d33d1f33bcc94a3e1446e47d3f2dc8c9488f848a182929414de4251f79929415ce7301beb2598288f19e1e47d47374878b26f84a4e5695)
(k 8 5 12 0x1250ce3b83ccad2b032262c5135287d94252c8d134a891c5c28444a7647051422167a2868f137788bc8c8ba9489a148b8a4c5d059189ed1e26a17c813e8f1326e47894bed3fa3858d249567c5c23c7708994a553b091139f89f92a9db79092849567c960641492c4c4250af91de479132132582c0c226818b3337788c98c31aab257ca84e64141560aa121e91bec5892a46c2427b2529a320ef094692318c2973d8782e9e632fb50be526b7))
(br 73
(k 8 5 14 0xa14f89f12a6f95a9c295f27f0a6d253e0819ca9c88a765b87850a9c8984aa7d6e0ef471233badc425074aa7e4e7f17e9e9293b9450f34d0f2b9cf4174f23fafd421f47f5289e99d4f0f7cbec2041364a790d6425fe379b42e8794aa847d92a4643eb3c276f93e8cf4ee732512d20f5d256cf94becdaa55f85fa745f9626d0a15f9250db2987bec254da1c4bf1f6954ec256e11aa510ab11623e54a2c4de4147ca953b2527a58a26445239b93d2565b858ca4f7190f6958b742c448996f37b79070bf83cac294da255fa7b9fbec11a53a58957d8449b563094f84aa4b2b3ec27cf6b707d9285fbec7d9f9091ba3fcfb2527a49ab835a7c1147d849f6bf1275f9bcda3cc96ca4f5534b711e204d69f99ac4e60de6d0fb3ca5416cff9d9132663fd634b8495d12a9d7dadccf03)
(k 8 5 13 0x1fc3e65e4aa9427af940cce112ef27af93c92aa11de1430f7ca9c589235b82ea225653714d58d3e467f163178d9012271527b117b827a9523294a5a309b68eb11f28c8f74ea9451cda4f27a9993fa6a220927509299cfe527381a7c2962e3dc40c81cb6124e496a4e7f8bac44a850c9cfe285f6a54f87c90550a7c212953786d20aa14fcac848a17c8a1254b18b9fc4a873a7e5642449d2a19563173fc6c9e90928424a565609f32c7c8a93d524a14f9058fcadf2f75391b0fb0307ec66062051f9988d9fe2ea5046613035882d93a46cff171f2fb52a7c8d8a17b91b8b8f77ca9d06f3))))
(br 78
(br 129
(br 91
(br 77
(k 7 5 11 0x7c99c24f252260a23f05294f21e57e13cfb26648d1727f058f848c147c94b217f90511fa99cd7f254094c4fc9e41491a3c4489b9e456cf30592bfc24c9a40912bf36b0c4848284f4089099d8737090c1482a56bf27105256bf232b848c8444afc809275fa048b92116ebe9599882c8c489120f6f94a99c918f94164a252bf369ce3e6f)
(br 61
(k 8 5 11 0x1d67ec647d99f3d1222467aad08d22ecf478ef30c209c253389b44991912238c947db847e88d3f9d7174086f0cb3c89f39e0e7122e1e507ad8c31d66f94a3cdb132361be2607775d25398b8cb23c4fe3e2b6527112965a7c9193fa1a3e77848388ee24e7956c249f9091855a2067a25264bacee9192c142b505325225288f2527c9dc1e4fe67a062e1ea3867a53284529c4928659e51e24e79389b58721089ae882b2c928899fe8eeb848c920f2919e690d241e271710789c24de45d2d213250698b9bccb11796c4c386467c9350d26f94cf5f695)
(k 8 5 12 0xc94260a9124684892c14da8f08ca3e4633e661c294a55f61dc9484ce467f83a544a51e4fc16124d50510982984e61f6790b63c9257f974495fe6d2460aeff4164a8120a174469b4713fa7ca6cb094a42829c4b63847113f5fc6ce60e6cb4788920a3ecde712427c8929a44d5f6f938865c6512810919e596135237d92312d4dcf20e75b46b2dfe6d3fb0c36891829054641ea8d389b5860389b60a8d33e1219c33c9f5f8f249c5fbfcda5b20e24a710f582a34dac39d88286d20a7794a440ee9129c25d6385230713c9290e2792d88ca7acf0da385f313338e41fd7e48c1dcdae13ca45f693)))
(br 86
(k 8 5 14 0x8987f939e4f6c30278c3938fe27f49484f73e42894dfe79368c91ea1fd860ee61c95226d3787c8793ec20c94f609191c95e61971912325619fc8b83866f3d8c8c928470be64241ce707b39e461b4e79ca464a6f40a6c1fcde4244a5f271082812d827c4c8f06f2584735d5c22481102649b4d7330f540c84918ef649fc253072764a60f130be3920a9e86f2266b8c8bf0a26b94d5d12232e1242f54096d8620a91a04909ec4960a7f084c1430d33899098297d123d4f3415025b65a7c2e86f3682e9fd020be37905649b427a5d8ca058612b90a0a6d129415212d9c489a0a232c33ecb6814f83bcacf31194ede60e6489b653071420b34d0594ae765b40be57e93)
(k 8 5 12 0x4accf299e4256533c9c44d4ce6b23c7f8f33783dcec90c94fe9b1e61046f242533fa043e5121bc9e103072527129a1acff9686b1be52892d8f93d444e72897b85b3e40a23f3eb26429f0204960fcd64f2323cce203fabc64949e66f4496d3e47c40c642249aa06333326647c40cfcb61bcff170ff3c933408229e5232541829bcc494fec3029c94fa6f037c5e424cc8fa4e6f2d9171b4619f65b09e7f29a05360e29d9e4418e25d03e9bcf220d23390e29f1fd2607f7c94c155f26f30c4ae52408530e25f1fd9e1fc92b0c1fd9efb0e23fc7f299213ecee557ca4d42bf)))
(br 117
(br 119
(k 8 5 12 0x20ac926643843d223d16733e468f0878993d0859ecbd1b7eccce61cc82a7f230895092d45d0b133d82460b2309ed4ecb0f0f29189dca61e3e44aca626fb49adc1a42850e429656e4142860a6924621d3142942f940840a1cf54187124644d23959a48b822b5995a860a2843594cad7ca04f6a712624cba292f52b64620e9e1f496ab5924bd131f64185d378e515448a744c43087a24a66f0a645456c4cb6455f6931ea3d4fa324791ba0c43dea538499e50f24624e5248e5b137d887a1c90a4e4a732c83cc141eca191a1e730289ecfa1f67b2083ec943d904f33d08327afb3da252a48c7a9cc48cf224c678373dc8e0a1268fc8e1f2501f646798a8934ee1e97bec47e9641c5ceeab)
(br 124
(k 8 5 13 0x790f66d11747cfa810e61293da548b898c1494a569e979ae461f6454f6432127321248c9fc4cf757428438ef2519e0b717378ee9b20a416464fe261ddf64c44a9fc4ac4e2e7b50923105919dc0ef57928d21363bc94f30919e8c8b2ca61e33c4521e5521e4965f093bbed26b712614432676894387d89b1be469324a33cad8bc7cf245c4987b64c947990f24b1f39a1c8b9097d9090fa5b8f8ad11f9196e4a793b884cc487849cfe2621d1242448e4b053bd5c898be45d9e45c64cc63e7b4aaac898873991a0166226c39906878f87324279cc443cf339a1c1ce1e3cc8712345c5e7b95a5542a7)
(k 7 5 12 0x16c3eca67f149829498985b0a6cf06f7eccd36b7226415360de7f0a633a0cb220c20dfb2144e32a722626e661bc4feba2127f1783d4a48620f29899ee2e12b829cc1bd029b0cb0e6a143ca4899130f69ec8e0a1433d2474fac8799cc8da26919ee5248c416469b12b21937298b9a46596f095387929c227291e48fa2617506893dc5d5695)))
(br 123
(br 79
(k 7 5 10 0x1092d94e276f929d06f308523f3f10b137c86f266f50f522644e46f98487cc247cc4e665b448fb0f9083289ce66850890f71f4ee26212f914e216136b9196d92ab20e48d1b5ad9244c7d87183cd5122253b0fa44813e274d38be43e502a742883cd48148414a899ac6deac3)
(br 124
(k 8 5 13 0x9b8f65093726325409130fe4554a9b5f92b01fe2a814d91595c7c3da854ef3098cd5155095b0ee7d263331594566a9c95d496666d8f8a99bc4ec90d4c9692a543d9258f9b62620c399f487a141ed2aa1077dae6a2242c87b34a554215383839c3c20a799596c96952a652d53999b63e6f22a47e1e1e51512b0f3e88a9e61226e4a7791aac8a84389b339b55621c2267b40a9d0a2b41beaeab1154ed0e3d92109193e4b074da0542c3)
(k 8 5 11 0x89b25fe4d83d892bfd0ecb1ba1bd363dbce56a724642432e4a6d14212384cb64a5b7992d266a10d248d333cc944d51f91c3ce620e7085127ae1919e4538733eb2642ab19644d0525f150f63d4da44d92214b2a7618c34147d9872f0f5b3861a86421125324b1b87c8c4559641523b3a4a4951b44c1ed4323909394147a8a78dc8e1e730c39a8c38281427aa26d66f08546e1e1ed42a712a254f3259196d56ef)))
(br 135
(br 85
(br 74
(k 8 5 11 0x13b47ccb0c943c4c50a0c899f61f6f9a0835bec1bce232c7cc14f30995a4c9e996498c925632cef9eca444b9c0e236a4cfb3b898113292564ae4a4ac429f67a793790c17d3fa093d95a4e465b1924a662448792262270765a62c9908c919331038cd61232d9239c6f2a64f6275f94c1c32e126491f37a26564a5312624e63efd0fa3254e4c6673d2523be7afb7c838cc46920e41e129325650898d44958c998ca66a2530792d5c9e83e9dc98a12424ef2b83c7e4673)
(k 7 5 13 0x1332764d565849131cdf69327298814d267991c7c0e2930d7351269a8839ed94e623e7d1058491f2996e467711f3783791f64c4d0e4ad260a66f18647c8fb2626870da1ae46932c892a3f233b8e70c944d4c3ec256989aebf57a689ea4f39a9be427b25899920db133ed27291258d830e526b07d94b267a3251b90cd4b68ee4983ec963e272797ac8ce6ef))
(k 8 5 13 0x214f519e1420a19a97433e6a7183826b3b9f96ca6bf27a8c9293f9190f2949fceeb77c9294ec4ee67132765b77a4c1acad0dd7d96d0e16ca14188cadcbf22a85232f53f844e7e0e23cca5f61f73f24238ab6761c4a595a4c0ce28cad4e0d6e112b989c2ad498cf20c27a668724e3866afb27a29c961265399eaf2b508ad14a830a61f55a8715a418e14999c529fe76817c844a842de46f504796f237a9ac4154e242539b5ea29c52bd4d72b26a14e870b794c4d424a4949295bcf526fb1262dc7613d6ea4c48526a535848a1c4892948440cf526ad2d86b093204b6ad3fceddec3064a568153836a4b052464ee666183c88d4960a6d49adddecb))
(br 141
(k 8 5 13 0x3cc9094e1f6ad43b0c24abf48c50bcd3614e8503cc84fba4bd5867f0cb5b8508e72b27a1ba7395b2c48df633c7b39847ce728c95e69b5386d1e6c90ba1c45d2123f36cbc7e894a1307a88a750c7c424d21a4e23ecba4b592bf14e3c865c1d93210b73c88f997076485fc1ccf0cf3ed425d0cf9491f39a13359581dc9e8325e7ebce2e6755a544bd96226fb06d9783ecef4914ef591c04649f6fd55bbc7a89ab9cad798ff20e8ccd441ce15ba1438502f56185266b0914e3092a20d0ac95589a95af324624253082c8ca65b569230dac91933553b2c3d60a1b66a33c830dac990b0cfe9f)
(br 63
(k 8 5 10 0xa79e9238b90709f70be43dbbd26fb09ec95f21128b96d3e27c286971722e9b53bcc5384a613231e6a715a53883c8d93214f892c15decb05fbec7da9d0a1c2fb0a2a7277177c8cb1f282bcc948858b8fb24df3134f85905140be464cb489926a50f9103150f7054984553f0565ab5dec305f8a14dc5c4f53626d4ef9798b705093d3625489ab526f9126ef7d8ff1fb3b286f522e15a5b79835ade269f27622f310f2937f8ad2326b11952cee26f91fe7a8f956864cb4f51617aa94d6ef61907119408fb6487dc247dcf56e2dc73a042de0ec990a7c91bbd9733)
(k 8 5 11 0xa13d9baa713fa091f24b35838a3bce1228f3f112bf1431f82aac5386499e2849e9e6470717e95c4d572121210b13648ab484558ab9accc82cad86212ab1ba8c95126b2d84cade6254649ea998f54554f357da7c408813586d2860a0f695997050f64a62afb56861931928c34965628490d3e470520a97861c16564b4a4c06467dc54254f63689306f44bf5f71355bbc17cee4f90577848eb62a6bf95a4ca10895086b246ab24c52646a18abbd8647c3797e0df5f95a5497bbc3250a9f8993324c4666649d5c22489a56621b49f82c7c2053eb29254cd4213f13267258fab4256567e826cde818f847e569550a9de60de4f9192054e8514e2ae66a1027de670974bf56844ce26d55a4df6f9)))))))
(br 83
(k 7 5 10 0x13347c39cfe3f4de23627a6c7ebd507490424df23958d620491cf4478a110e6f799051031b73cace641479c2439e0b2116e2531b9190979c5d36950f5828a121f535b882b3c8992d82ade4629e163176799c27a5a0f59fc159f23418750b79e92b8a9fa2433f879212272d36ca4349024ac90cb4496433f2cc1526ef)
(k 8 5 12 0x10f07d95c2448e1e930b646ece1f749369ba2429f9f422e91d2489379b6060ce7d040e2e673a9bd2a9b21e125299e43c90549831a3c92a433d0f31f91c0d36ad20e36a2641c9b9992d06d47c4c0db131270f94bec4694a0f2919b482cfd364ec9dc14828813fd241967f299e55b25089368999259fc8d3625b0556c26060c7150fd50a3c166664bc593783cc955a731290b63c92950c164a0fd2272d508a133ca5f67b1151fb131627922656cb5f69377829ca49f93f24253278ad254ff231370ff4912d7d9e41fd5b09a381ddf69514929c8436ac653031de3f456a04ff132664cd1e4ccde0f26f494ae95a3ec3b7ed250233c849037e8cf4ce5a6f4aa6e2eb7))))))))))

def rootR1 : Nat := 0x1000c00200000000000000000000000
def rootB1 : Nat := 0x428140000000000000000000000000

lemma r_bits1 : ∀ x : Fin 216, Bit rootR1 x.val → x.val = 107 ∨ x.val = 120 ∨ x.val = 106 ∨ x.val = 93 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits1 : ∀ x : Fin 216, Bit rootB1 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 118 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell1 : ClosedState 216 (rootR1, rootB1) :=
(br 84
(br 139
(br 122
(br 81
(br 70
(k 7 5 11 0x10922325213312c3351b69a9357dcb461a6a0f26da5c3c1b7310fb98a9d1226a9ba570975a3c1f695a36892564d636b353888a2586ff1fe1358da9c4194e75918ff14e1b731269fd661354a26a7f0a53fe5ae12b71144ccc53966528a2c45122572d28a96c244b54ead6d92d232ff25a3acb7a2c26971f29616767059adadca7c8c2556ea5969512dc5ba134b8f898aad1f29)
(k 8 5 13 0x30531156eb0ad88c8c40d094887316efd4487314e8914e872d9251034ca54f225aa522321033d4d4a87246b723a40e5adb418fc55895296870a1cc6ce8493e660a50a5279b696830b741a9c3295a2329ad2cda8914a474369a69695a8c3c182a74386199c98a1ca5448730731864a99c4613cc652a24ca1116182692399a652a6711222499a6a1cf214a43c845265b314dc4b6462672d98c7c5294da5844c7c9a91b98d3e3a2944394edb36d4506ff06d91a2209a695287514a696d8755b84c9a4759fe752b84a9b456c444188936e3a5684c934adb68e4295124a9232258609b1f4cbfcf214ae70ea1a54ac304552a544a575969621354a89329fc304ae09a419b441d74ad0d2304da21e6d41a9d0e2543486b229b5568f))
(br 109
(br 71
(k 7 5 10 0x1290de6d1ba11b5175d3c37506959cc1bc6da8855ca5ba4fc5a65236d3d074324a20dba4ec92cdc5312b290fe4d51add1886f0de9aa3513032761944d1b44688d84b76ca4248b4489513546b744391a89818288cc4c9c48b39ccc4e833258b69348927e7f4cd1a15a990954c945536668d08a4c92594a0e064ce2323)
(br 65
(k 7 5 11 0x2744e86781c7c11658b760622dfa7f098cecce4c636ff08b4a4fe29465244329be0626aa7c6c4e86d27513517fda49f895a888dd3dfb110a62068b123247035ba87090d31b3f89ad25fe52c88adcb328ea2a7f031112ad0c33b1e3e1d73f4448da9a46e6a5d622819fc40c826f0c31cc8933bfea28d)
(k 8 5 11 0x81d0e7e40dd61bdba870de8b15e2233340c98bfd0e237030af433fd1622298bfcb711b9988d246466b0dd48d0cfe950368fe8d298753743f83f9051a53b28871fd860d67f0de3f96e8da344884d0ce8d9ad1b1191a9c46c9593157a36a746853c44ff11a6f43821e2295053d4636544a5a5a4d29a34feb313a468ad2362210e9d14e8d40c27ead4393353c463e46c2ce66a70ce8b7f853c8c6eac47f94e1e4da8711b6e8948dd29c6ca3a2dfaa50b719eb60cf5b53931294a68d3f89d1cd0313b51246818ab9986b08bbfccdfa4dd231ff338d827aac81da6864b28a9995d36891add5b11234de89)))
(br 144
(k 8 5 14 0x7e8a74e8ab1fb2909d39adea62970759bac4d8b74586ed1d1e4d4379ac11d2a23c8b37d1cca30cb72cdfe11f07374839bac70837ea0e6ea2c8392a5686f6eabd2303091528ab14a792387e9bb372bc59858adcc3419570710e9692d58a6aa5bfc9b8abad89aa0dba4d5666fa3855abd3f20e6e9073755e9fd24aad3e531b0f2558fd29c9f87ea2c44506e152bfcce14988a953f1c23789b5a52d14a3a9be92ff8d831cfc2766a52dfe2b62273838eb107199167347ccc41cb490d4721ee18d8afcfe6643c62a0efd252ad14a37b752343041bfcce4d44d9434a9d44db16360af8da441d692ff0fe3bc1e5a14e950de9115d7f8a7244de995680ca9137ac5296e83794e52487d6d077fa0d3a2dc4cc1c2c5fe8395d88ccc8386f5bca51f23)
(br 88
(k 8 5 11 0x4889152923a5a0c6088fa0ca39fe46296529504a522651224fea74b4194931c9194a7f4abec818ff1dc6e998a507e5451efb639347f9250a59dd3e062dc5ba0c419bc37c3c44895236b34cbfea623c7f43cee29f4728e770832367f23e8f0311b52895d4583437dc749984cd827594941ceb3c9351e11e55bed2a1d749091c1e6629452cce1e4f11d99847d461eff41a7446cc6a1a66106a58188f08d98cfe1ac79439294ad4c8a236969fcab206870eb4783d4b4ff297d84799448a6a7743c123529fe369692d94becdedd)
(br 165
(k 8 5 12 0x20eab03fcb441aad3261c8c46841d469a929f62349d2a31d1871987a9447e6623dd6474466567114b3714b25878609d6737d9bc4de661873714d61a0ea220ec72d683cce9248c29499389074d8c96114aadd463aff06edadd6294399bdf72907599907a8a6a11f9191b9aa34961cd1b14e2132d4a53323116a5738999224cc97351071130f41a942748f83a1f235588f1dc1ad1a3308a4a420a345466a53e52497d834ca52221f517fa0d6e950fb9690f12aff958fb4192524a83a189ac2453a56a1c3d6643c20c41b048987add862373f1fe8330c83ace8e54cb320eeb8f8849371061ce3b937f99c22ca546d0c43ce68f09d1fe8b46c1e661baeb16675bf49f8dda18a553d0661bee5287)
(k 7 5 11 0x1fc349ac8e8225227fd265b0320691acc8d8fb16d0e559cc4de5a43cb39885b9ff03b08a54d898ade122ac236568dace6b512a228735438992948d89ad0e1e4b3f9230e65592d1f332461cc1dd23238389148e06267350b6599371434d636fb31a9450e3641d0981adcb4a6614e5296f4996c8cfe1cc91c0d1f29))))))
(br 110
(br 129
(k 8 5 12 0x1414748d045c6d8a22c48916c540c844b4fe475258fac441e828e88f2829d908b309287922282fb4a9fc0ff2d466461458cc8e763ec48a8b2392a3d62cf0953f8909069294d1e23292a1e7f13534a0ed210f25a241fd128b232b4a0d4a19c8b123259fc908a2c8c91cfe32117219b8a2c6423b3f5692e668f40847ccc1fd0627f3523284ccd1e5315a4ea2d1adb2366293a3c89b29a48b149d52847d151903cd0e8e8ca0420a96261164850f4792c9288b23e668d6d91d1379093353c99a9e1d9689988fa3cb633672670f143478918fc95626f0c7a19222c445a447d8b3a186b83d04fe1359fa44389f6485f341478b13e43b9629128683d063e87)
(br 87
(k 8 5 14 0x83a26791452a70f288899fcf2ad119878229cce248c84a5313123247133b9e4ba8f2d23ba743b841d4c839b641e268b94a5450421e6531a0f29244fe227074dc628b394c3d1620e8b4bc4c50794a543c94f4aadd06a52264a99e254296366341a4623c8387ac444ce20e28b113459dd2a44c25626774784a9dc488959198c8a8838dd226941aac0d69d418db0ad94a87134592143cab2c5226f1161dc8f0e6478de799783b9042ccfe591fa95a2ca74a92b131478c743037cc466b312b8abf459c3db60df232748c859d16627ed951f1d65054d426961cc8c9bc5b8a5298de67a2ca6268d)
(br 143
(k 6 5 9 0x4640df45a191999a34a09551dd5b1308d08d134fe6f048c84de8756be428b294ed0e21d3a89bf49188d319232128d0774a89546add062544199c775588350d0f07)
(k 8 5 12 0x8cadc95bf4528835b8c608dca642b591c1c23e6a26a6f418a594597c949792fa288da965729a982451e8da7eb191bec4593626c454ce839789b6788aadd1916e8b0b395a1e1e16c9f93599c645b94b4fc91cce324b33c8c86dc56d21fb1941e268b2861fa8cdbc83cfe2623279113989358cd9490a268397666534791944cf927e9a8cf0b589cfe8e4be2b0713a8aa5e95a330f3bcec55a4610e3fa96264647ec4c9616e8f44c9fc8df61573314a90c8c4788f91bed9e4644388cccd6e16e13c7f25ccdfb1309fc4cfe07f52947478734accc2c21aeda8f22c8d9f07087a587ea2e6a2c46f418a512ab731ea627eb191a26fb3488348c588b13182465ea50cf7e8feb7a98cf0cfb3ac646fb2324bd6e8ec4cef2d))))
(br 86
(br 55
(k 8 5 13 0x889f74321e444fba198c6d91fa488789a87539cc8793140db621f3190c8c9690f2632191925818e11fe97cc423e9698e62711c209a7343896c8e42a728be419dfe1368dbfcdb8192340df63e4919c248c849194348caa29d22db8889114cee6d23e464478fb2594c8f9ccf2145879318d8a2c45f623e4d39d4c87a927dd0c53a33339788d123112560fc738fbfc8fc0db68911b39e1e4cc888ca670af81d0c495c31b9088da1e876dacc5168e2ab33033a3c4794c8b99a2433ace062cc979ac11a417c87ca24fe530a1a1cfe24a7ca1d3a21cb3469ce3e11f232cc4cdcaf90872cc913f95b26650496f947c0c3e50e1d498a4af92cd1b1f26211f232cd1b2d2d8b714cb33b89794d28be4a1acd5f13)
(br 67
(k 8 5 14 0x3e4729870722630e5e187479fbec30d1323cb622c958793f22b4b22a40a5697c26920a32cbec618c37da26b7969dc8491575a6e464545d725878e11439fca5f63ad07909150b38ca4b0f6d9091d745125a2db49bccc949dc999379f9073ac9da24fe4fceb4ec7dbe51e5b89c4444e6625513949074fdf64a46d06d2d9151e544db8784abec948eb99a5a2d45b9fc4c198334966eb3226758598387718e6b1f267139370ce15f9996e7f1344a3c2ce4b0fa092d035c24b7330d643cee44d092dca5220d72d44c1472da6cdc2266f337fc0c424a39790314384a9681444fe4a5152cc4588153c64408b36dcc61ee726e41d117385b3ae426d87f0fe5b1fe3adf23960f4b3983abac8abfc16d4ef9518b5bacdb04b7fcdc84b9d661d73728675b6c929fe7092321819251dc9693b0a725a8c9b371f21f3433f96e271f)
(br 137
(k 7 5 12 0x8fcb45351a0ce14d4499d4e8d5183c93259479344dd1a5708b9f88d147037f8992074d0f26d0b611116e8a4465b3725a506067fd351a893fb0c4787588d44a3e06db0b2266794787511a893f88e9fc2368b1105b6134d9b896cde233311a25429a34ff1f26848e7e7f13a90a3c91949a5ca41ad6b1f3b88f1213fa2c4a60e650eb84aca1225194a355eb7)
(br 109
(k 6 5 8 0x1162048d47c441cd1e59abc19d46149ad9674508f245023f88bfc48e3e3fd161542acdc204d62648136c951f03)
(br 81
(k 7 5 12 0x7936c8c879fe891ce7da1e25f1f1f67fcb66e1fe4b8c88d9fc8fc0c599114dd86ffa481ce8a1fd312ccf996c252a073c7cff259d418ceb9b9fd4e445033ac0c4feb392a3413cce47823cb6890fe61cc4174619e48f8a6c26328d3f91147cdc8f8797f8b31667911e5b84d249a3fc7da431117b3fb9d4e5248a8eb90c45032427fc7e4a81)
(k 8 5 12 0xc323a2de5b551fe2042d9d613491074588fc8cff4c9c447e667396661cdc3aca64583f9b587252127f87f7390f10957ca41667f96c8c0ff2d91b9cff46857cb43ec961d48491a8f2dc0c3c92d2d9fe24709213295798d6e39c73a341ae4ab7a5a543b90f3c88fccd6e23ceb12588c3ce62bc738a72d9159bc4416c7d9dd3622b11539071d6a1c249bc7d5e81109222fb538eb57adcc61f67709b7d8a787c45872f11b88923818a72369115e8b3191f0913f95f231232366381bfd3206d3fc0c16d37110da22c91839dd86103afca44898c459254c52a7504a9b4ea4c62b6111d244ee4548cbe439c1d5f4b12a5387f81c7d6f21))))))
(br 74
(br 152
(k 8 5 13 0xcea710f53ca473a6441c839d64a41c891139f8e78d9b495a0e41dce41d5f45151224a27c95192b96da23e752649a8991fe2256f418fc248d8fb97847ed64d5165d1f6a5958c747c9ab9e0f29aea344bd4e0ef235b9063e499d842d93b87d044254348e6b2b55a746d84e9a499166af2864a46d44a9ee7879f71d1f62576f46dfe5ac8dbfc95a4624709a388f0fecf99c1ece18a4ce468dbfc99a470790863a374f2672b29e274519d657096d80ce8d448db0eeb784d842dc1e272d)
(br 146
(k 8 5 14 0x7913652a3e5b156588b124622770ce1e47fc7d3219d4e6920640c36a9c8243c87d74b4a92b0d944ac9fc1edb2916d8fd44d233cc128a4d6528b52a348f99e12ba4d751bbb9479f8cf18267cadf60a334acccf166679aca8a6e13290a95371b8194b47c105062c56747156226ff348ffa88a8becab58d260e28e410d62ce577911f35883296a3a39d5f219e89c1c9b0db1f6ab2c68e4110746c99418b33f8631c5116291b52562a50b63e441a947f98a5b0ceb3519a46787f2d907558636287daac5b1b5629191cb421e43e56ab08a21d4e5b34a749d9138f8cf2a23b9ac3fece9b0db418dbb4d3e071d)
(br 98
(k 7 5 9 0x1127f3ecb61a47d9dc8941bf43c8fe4ae760d31b0f26345cb4839330ce95819cb55583c4cb626c7e937110d64541a1c43a2610f9abecee83843c4c21f353bbec1dd5e4451f07a0891a742eaa588bf42bd4a28c8f91cb656ab)
(br 126
(k 7 5 11 0x2dc4119e6244ce0f2d348770b790bac3fc3bade8218cab96c1d22750ab156733ac7f87396b3cd29d03f2eecf48816e67072a6fbbe84522c45d1c919a839d173346c3b8b1d6e369120640df62ac8d4ad1399840cab83d9e8f2da083b897d6e369188a243a9411d64395b5ba0df64bc266ab2e9675291426d4a16e83266ab48a2e0e46ca5c7c3b8e6af15e36e8a7511b97a2e5729)
(k 8 5 13 0x1561232f88bec9598288a1221295d854e25653917291170935a345293394907849331d7094ecd49196e2433303495f3a96f61a5c8dfe1414491606133ae8b6d4646ff95851d052f16e97877919ae2648cb68cfb38a9cbcee294c734d3ca8cadf616e0ea8d999ac819033fa6747041c85fe488913f824533559cc599fd9e4510341913908e7999031ff6b1219998cfe18c89aac2bc77948f5228b069a787f98ce631d67918c70fe9181bee0f2d)))))
(br 98
(br 81
(k 7 5 10 0xa63bcec558a74388329dff1f055a3c29a0c879de76244c381d344394a21d1206941a1c8f10e89b18831120b3111d54e87608874bd292232b8dbf41b66e243233a9231dd224488905b44a0c3fa9c44a6288c4c225fefb43915226892468f5584ae6eff4bc113133f86b232837fcec1223d348770fe9b1568336c954b2d)
(br 137
(k 7 5 11 0x830379954a2666930434a95fa8b1167f8af3fd062bd4e9d0ff98875bf5021e4ab20462276468f12d88cac1ff2d438fe23c8711eab88c1c618de30c6f2631f0fe558a54388f259f72d096a94917ec44b689)
(k 8 5 13 0x1ce8fd4549237290de47c94928ff8c92973d347d85320cee39d294669a2ae4a9d20e1868dbfea61fe224fec37dcb4236690b68dbec774192d43d86870d21cf0fa688dd24358a2d265729465fa27efb969253eca49f67924a5761e3f5f663a18ab1368cd24a723e10e8926d19a48fd47d4e63998870879acb443c44458fd43848bece277619314ec53b04245f61ad3a3ac52a1dfa3ed3b0dd3c4c61e0de2ab6343bf62230c793ba25072f24640d231cf3fa690748e5a10f0722a83bf4918c320f4d9f83bc1e366d4891b40c819032da6c1bc3794d021ff49a68439b65a4d07f489072666f439c42be9e15f4f3c8aea934f3b88710e811e5364cc968ab4e9e420536878f8ff8ca0d4a4cc3bc6c7c95540a741de364ed341494dcccb64cd2383cb66321)))
(br 140
(br 50
(k 8 5 13 0x2c433d1e0de9b52c0c4190f98b9ca89139485994e892964268ea39a8831ce2ea8381a8c27e8381b6c9f90957a0694c4e9a8d14e1ff1f27f030a551b9d0647ce73ecff08351c0d3653c81ca497b3cb345851d44a5bfc14d16394b114aa3418e52866f4fe27030e56d843e5e8151b9d124ccaf10650d299293f89c0d1f1d08399e750ebb2abcd223f4b4ce3a4dc60a4347a68af1ce206b741a8ca3b6e52fd0837f9335b841bfc99ade8e1fc99add863ec999f6c397899906a516e20eb714e99a3907989d64233c47c9440df68306f41932243034cc3d47d1d6223ce516520d823aa35b652c7fc0c3496e20d4af929681b3c16e697c87f94f1d20709a69256788923e3f5b615dfe8352d1c468b7206a544b0c1d5b67c8959076f7f9f731518b11873f20e5bd2c8387f61ca6272d)
(br 68
(br 38
(k 8 5 11 0x204f9444889116ddf45d6133510e40d719988fcbe6a9d08891747a2bf47e89fdacff81898a8c43e86a7155409439accdce40ca5d4c75a8ca5bf47e9ff371d6979b620546a78fc740b62643e564fe9216298d45ce2465ee6f510e220c8736d1c0a3a3a0db623e26ff81d34295622d7534cca3a587ddd5139887f98e3fcfe791113fa1c1fd4aa361cb473a225366e5351d9799e4bc97bacb111adb8f89d09e2071372a948b998a6be51f0fbb59e496ac43f62281c4e8e43d1f44c7f90f73b6e626f)
(k 8 5 12 0x96a74a2bf43c8a52d898bec84909a4ccc43e9b2b978fd6d9c4529b6204ee36d35274a2bf7064b4a6a5a5b1b71f7fa0c5291a1b4837c88d4cc839f32d43836be436a1c838513ca0cee0ce2124b6a71f41a3405133a3506a55186d58829d1e474e26d029944b644451b9d4e8d26629516fd6d86b234ff1bc5366e4ee222068d4b65211e8108d3f84937a96665b1313f88b1027147846a3c83a924f9f83c91e37a352d949de276d14a438fd1b5b64cc40d2498a932f0dadb27847b6ca1a5e6dd265616ca508a6d0b59d9b63b909a491113f4ed270621c58b9c7ebac368fdb1b6eda4f41861962a59313790352c4e93136cfe8e770ea13fa384140a3cda4b52b09f3b4e96e2636c608823ed1f4e9865b0da0db419b49d40b9d4f55))
(k 8 5 13 0xaa474a7439561311f71d97a42814d873c8d321ff1f22275d447587dd3dfe6f151a7a5a9912d9086f43a6d4a3f56a4d1fa40cfd5a92f1ce99206294ee36dce870db888ee4c87755a3cdb2916a36e7e3f7064c90720e997f873b04995386f23a811d61be5640dfe874d9d4879fe2651e08361c1c61cac7ca9c99986959e65e4ece710f98a9c4d903a3a3eff909074ec15d06478db3f3f423dfe53c8457a5b2927681cce269d)))
(br 146
(k 8 5 13 0x4189da1cdb4788748889cfc899222ac9195a3c2062a90a6c538814dc7cb60915295c2ad1e5d11388894a6d864444194b295aa1cee29461a1c7ccec94aa303a69b49da3e11653d1edb81c7448cfe908db958dbb286f20e990ff35a469b8f83fa1c37bed2f22295b6ea24847f26443aa29b24240e3ef90db3fb04ea36c97a446dc8c63ace2b2d19e36e7e33cb320e8f2e85d1062651f7b3689b1f6819bc6d8fb40cde83206349033793b40d328f759230b36dd3d0387861a6c1b6b340e9e6f13655a2c81a3c41e8e4b51f43d4e41e2a237072369b7fcc409e9b378c688e4f36c2b9047c9fe3541a96429d)
(k 8 5 12 0x1751863794b1308eccc146fa4cd3b096da0e54c0de8375d8c75a751d97810eebb1cbc728ea4e92b23aa48a8cdc5051aa7b0ccdfedb08d3fd3b27ef9b0c4cb71f10f38887c55063ae3e41c83a0c419355349b09a483ed0e6d12d7d95187935461bd1f05bdb49d8fc249da3a2d63f3f4b62677212879432e821e665d106266e5a88a73aa345287f418609b48d5388329e5f0f5180ff4d28a3437837d6d4d388a30de8d41c3db6e7))))))))
(br 127
(br 158
(br 68
(br 55
(k 8 5 14 0x1b7151eb1109a36e2a8e8b54547ac748751246959034ae665451da99e46d95d7a90f658b581bdc878e17391d81a742e8cfa98f50e735599332d4cb0f57ba9e5611db4ad6071b11f6791f7c832a4d8e23a9d5990f4748ed4c53a1ec77d91d1cf3116b8e9332cebf1f6d8e119f0f26b1d918a739ca8b2c73c3c48c465636d2f10e5b11dafc447092b7ba4c959153c8c74adeecb15f262cb958fd3844c5972b3acb626274fd44432c4cd1b6b8fa272d16a16d0f4ec76064545984d2cd9f1109d6d84d94e7314e6395b9c0e75344ca6a6e564ac7359b2c9a93a968a69372b7ec0e374109d8e8c323c7e96b1b2684d19dce44c5d0bf2f4994507535bf413c6b22ab4b791e2049e3c93481844ec65f49975968b)
(br 69
(k 7 5 11 0x748f35b1037ebd4359035687916b2c145d24d0c3328d61c24b3c97443e2613773ccd13238c38194e11326c92384f57e99430e6eb5339d42788f21f3526e0619c899cc5996acf0b5889458c8b5989fa636590f4cc87a6226b338eba446e96db73a043985d08125bf4ce1fa812f8f293)
(br 97
(k 7 5 11 0x2e97c8d9039b8afc0e263d5119599c89a2219e07411ea4085116ce6a71ea40c8e91dafbd49a23af52054e9b07c8f96794146498a3a313a9346d881d048e8cc4cce14d898818ea0e652fa4c2045b19c9a0b6a72dcea36c51e3af5a6a0c4dc8ea1e9bc0cf5318a2c0d025044b6270344488bd51a7f)
(br 90
(k 7 5 10 0x29a9b99cfd0832a844d9632c8fc4ebe5133ce68d23a2571325674a9ce64d82ac0c5385f5187edb419d41472b12303a093150439662a31060fe7e8d2d85b1112dc4c88a2707398db4ac2890d131b644d1a5b08326a828ec4410d3b9bb9cce870a2888752182ac749fa3a4ae235f27f1956820475988cb48c6dfa32c65a8288d851a63)
(k 8 5 12 0x20c1ccbe19d0620c7f1c2fd32a0412cca226db29a4b33a342a89fa34b616cb309d2dcace61545f1465bb7a1c36c8a873ade3b5b11da888ec44ce18f1596d06661467ba344b4fe21f312b56e3dce721ecb409464621c32a1e7ea06562b451adc10fa9b9e828722a96a348e841bdeb647ccb1b6e7a0dbe36631518a8e189a324bd2311d40cd41fce641d4c44dc211e7367cfcc718e28ec243d2d979159b8409fc839f8418a3246c7358d98d964d50f13510ee198c6c10eb1162438b4aa4ec75ea1f32d1624391c8e887a3a5431e2627974568a321c9a384ba08f398952d9345d229e43d6be7085199c5190e6353a3428a63d24f923695268c721ce146a0e220bf2f2228eccc20cbe4526691c1c8ea6a5188d2e8dc87a3a25b4188cad26fb)))))
(br 74
(br 69
(k 7 5 14 0x133127131ea8f25607e9a65761889453f499d048885b995313483495d975f0d232dfb4b8992b242ad08f9d91365cc61ef90d2b312b3587f889111ce3a24d0316681b2e1ecf25632cf5246c64d434cee661f7451364aeda9acce22244a0bf49acce421974b28e9f843acc66a5a4e27071354c8fd48426a7373ccd1383839a648759844666fb22265c3d9f1b)
(br 125
(k 7 5 11 0x31c49db413b1d7ad7c8e88dbd5324744b4f54cc6ca32312b969350ff2d8d86950424693af86958cc65050f4992857e4a21e57632a20bf2b3192b43cce23072824b646262cb8989acbe1e88be44988f58ce618c7ca4cfe43c994691b13711474f2cf)
(k 8 5 13 0x2368d06527a0c234d220cb2730ae1ccbe7910e908671cc28e3e798e8733f495d2e3619440e4b2b87b3cb09ea0c79592b8d95d20e272dacc1c46ac2494d2f9089a1cce33cfe328a7c1c1949eb3418cf0e6b3188b33dc8d91b33996484a344c89cb5ee831967f28cc441cce3e51a107ac99c33a36be17c3e49a4d93c515f29f893638650c7839a6a218e9323b613e66a674187aa0cad0b38f9ce7aa34e611bacde49f8ad9292b8ed848f90763a4a1463b5109a2898e0d6692b91e09af523cbf5f3c90713f8ecdcafc84268f257ca2f53fc8c265ea1cdce0e72b0e7330b636e3f13af92b234446570f08d2d92b16f3f658db8fc4df20c67f23687598476a2510289d4fe3e4319fd1b5f0e60c6513fa6646a7)))
(br 86
(br 55
(k 8 5 13 0x1493e4b32464cc31a275f7c88d22a4c55f89a1db6266873e5239585aa6495a9226495a3682e159c7c03d459466643e4659b9ca692d066abe6dc223caba5ae17c87f13270a3e47032464cdb64ce56145ce122db08d2a922f988887a3c485361226b1feae3849147be60623f0311a7293b33598fc48889a2b579091140d1e12b1fa444665e755bc70a662751f212f88d13b2159a4c2448b8d9218989124c4893651919218a903126451224589149d8c4c5258990f95d344082264d40d7e6226445a05c3217c8e14b47910254d211e4486a66b4ca2c4ca4d66cb)
(k 8 5 13 0x2068b0c6116634d8632fa0419673488870fecb1cf1523d0210e9b11643c1c39c73c1d1626e9b439c25109e4c50e5f3aad465845974e64c841dce21eb71fd968b3a899136123134583fd7c3fa6c828cb2c4d9332cd16e711f5a85f1368b1c267bfc0d021469099c122b72b8ce811224948b909cc43c40cc5b62be7541d861225d4597c3facd266514539e92226cb4467e30c35a9c8f9192b23c359cf4d26689a1c43949889139f9460e58c818fe47a64818968d6cba5a2c338fe226c735891888878fa9df210f35a64358fe8b59a344cccb8382ab2c2acb49192b73c74ac8aa5164a9088fc8e3b5f1ce1fd9648c91d1489c7607194c84d8fe7cc0d8632c9d9ce17d970f0ae7399616d88ccc2dd9721168b38e9fd1679))
(br 98
(k 7 5 10 0x2571b53bf43dd31418739454e9d1061d44e875909f2832053644d0720efd48b0c3c8959e4837d88f3788f2fa4c495f217d8e126f90bac7899119584ea0c4e9f26b13392c1df627f3323f1313b1509d8fbe54e87)
(br 122
(k 8 5 12 0x8713a21c9a750fd48916652561963a8f0e14c93a30c70bec993aa0c48891090b849a994186938498a651e2442d69981a0cea0993ca3c485323aa0d3a1327f13535a3430c61994fe9b2764fe3a40dc21348d2766a831322744ea57318789d0654cd2e3a8f28c8c46e6a29e74ccc4ce6b21458c363861bec53535a7cce7e3ec459333307f4cc8c18e7995a46c34d845ccc132939588b999cc4843ccad332347c1c21e1c3312685f4b5fa830f24ac6589f1b37a2d321bc379e53a1faa39342365943a2c28e1e534a3a1e36a711f819231e59621c21d0643cc69928e1049e3f5326b8d9bd1ab3)
(br 116
(k 8 5 13 0x39c4ec6c204833311d99a3c46d862048216a4669a4d2435b32a0c206424893a9d890aa69f9349690f269674d67646642654c8409bc3793f40e324c4ca994789113a8153826a6448a9c8e85b16acb2ea6c43c87cac539333f658a293437976068f28c8c57d1b2e837a4c9192b3796e4a1948b08ec84ca6f65832b2c4fe471913f99a571147b3c16d8644488ccc1e533234781d5160e790a6646222755a9349f9169d41c1c09a5109a8b4c820c645b0551f9bc5d0be264de17516654088e974269bc1cf1d32a64f2b3)
(k 8 5 14 0xaaa71f2599962621bc86f91443c8aa13d2316a625f2689897ca883f4c67eb38e87307373cc41bce6697ea0c9a89930ca2264339bdf210637a6566067519370c673d34fe512462a69fb2e268dacd4e8d0c38386f1239da64a22632130df229c28b0c40d86f93f82d8a7218997c93497bf5029b0a733c266272d9f84ccb5b633c67ad413679349fa9981a3c11e8e379136193f247077da4c1f2db7e91b49642484419674f1156dad6764987911541b6dce2cca59671312f154de276434964254c87a36b39a9ac8789b3f9e59623c2651e2a99e20c4cb2d666b1e6068b)))))))
(br 122
(br 153
(br 144
(k 8 5 14 0x9b28c9f9cc28d32378991bc9e9fa0cb2858a65062cca537a1c14e4ad3cea4ece1528a4c0e46838fd41ec62646336c294de870e12698a386464b4c552a0e36111afc74a9cb67e67166478a58890724a49d7d8641cb12b638d6451963614c9e4528791664b1fb65268e73f4ea8b07130cf214e3c8fc29cda6714a1d4a271418c30792fa641cd328f0e64193553a1c3aa2c6a46c1c31b36cfc4982fa651f232cc969d)
(br 142
(k 8 5 12 0x12d13245da44c966136870be67368a994f51a64873cd6423cda09331a8cca2554b0936d87351d34479461453f146b3398b329651a7a1c9b5111e096e94c852a0c2b8f24b3ed0e9d1f614a6f439692544793f2f8795999532b127e21c51a0c35a969b1463a4a30d69dafab431d237d9234ca54da21c43cad234fc24e9adb03ca8ef6e92f8712963ec79aca5582750a2a88a706f4fca27129e9894f09d28a9ea383439371bc4b54688ba414f3156d8e95d2ebe22ca5137b49b64de9652c6d9bc87259469a89)
(k 8 5 12 0x13b1f29aacc6c4ecb39a86da34748c11465faca6446c1e3e22ca888ba4cd451d6f439472b256a4ba41bd66db8dcb48f89f8a3a6cae1e26429cb395a8c5be564fd061674937a1c21d3a4ee5ae929a4c88b0fe8fa9dce1ac598ae2ce928d37b6e373110e4c8a53791b162b312624cc61d5326d10e4c5322c6ca9d74859c6db72529218637a25d229c3caccada25b622d45083a2d0e791b61e445a25666f56859b6dfa41c1bd6644b6d1b11)))
(br 145
(k 7 5 12 0x1872126e9686f12b8e937909e44c61e8f26a9f9374ea0eba1d4479bc832368d539210834fe3b371062666b316189b08dda60643e574d09d2366b4911a9dcfe4af711a7088d3854e20f4b20f4513b35092d3e6a46525a2c0d331f)
(br 157
(k 7 5 11 0xb10fe9bc0c3a9193ca4c5653a07511ba793e429db48349973f46a0c4e820ca5aec861e4844ec945189aa7507318dbdc8d90749846cc54621d6626aaecc44eb6d071f236878969fc495990fae85f41cb340c52c598a7da54b212b94f2248f6da0e8e11b1b14a13aa541c84a9c3dee8b)
(br 149
(k 8 5 13 0x13628cea9914629d362c4e69114e0f2a30e94d9467561a241074a97cea24aa33c8a3041e9b51339e5862c444a8c224654a8e13c99df69312651d328f1322451d126a9bf4ca43cf28b11b5385f29e3e53426a8c83bec8b3c89fc1ca351c4c6de8fa9cb68709383a8e11f5993a872068f4c8950a54a90f59a1d162243a912a311646d4747d0eb3538890d6a761a34569963f50f608795988db0c7110f74a2d1232cc323ab588b8db04b311615acb8783f4cacb2a36b8e8ad3f63689b488f46c43d6224e63517d91f0b11d2898dd1c8ed462223ca50c35394a892366dacd1a6f)
(br 141
(k 8 5 13 0x8ca0c4d963510439069d4768f210956d94da482ccfedb12a6dbf459a0f21a3cb41a6ba1b49f946ca1bcfb3049692d7b8fbc19450e575321ee8b2ba99708c31fa8b0fe18d0e22d86599bc3dcda524b33ed0e22dc23f42fa1e9d4ca0c3696606da8b6e5a8dac829e6f04d9454f3f43d463a0a3a8b6e9b310fd04a98df61f66361a24254c6534915389b619fc0d6a54490fa8a2cca2241a662870e198a2c43d3a9916227e873682ba653b250a4a7e16936cc6a353438c531bec54cdba6932c34188fbf45287da1cdb510a526ac4438837da7470a3e535862c5f68937883d1c92d342ca651b35)
(k 7 5 11 0x21d358e919a899c30e3a466a2a30a353ea20ea6d51e3b4b16611aa35c54e4c5324c6971f06dd1e3243e3a2964247c8e860c668e4d63f4f4c896cfc26c4e8e928a25478c92d90cdd861b49521cf7232c111db7cfc484c1a991a13b35515331f92c0c9a9114766e20f254667efb))))))
(br 146
(br 86
(br 73
(k 7 5 13 0x133a3957a9a76b4cc490a3f412126d93b7bd344c65a30c8b408674ec619b473651465b883a3ac30fe83c24be752261d5862426d98d171523412132c7e8221c48a4265a392112f89a2c97b6e2a3dcb4932cb08b8ac442af338a93ae52f86dc544ebecda48490b2d666f)
(k 8 5 12 0x2433313328c2d50eb36dcdca094f505f228313a988da4c8c4851b4d8a0c4c9091b59a6d0e36c59abf534c86dacd1a6f0e2282873a9072268b0ce43916753c8848c670acd1a2cc59a6c8f0b346c7cde2cc8487148c544d9d4619e459a3436c4797e663ed2b0aa38ccdf236d666f1fc44264872c88ebdd3636cf71f83794613a9928cbef7918f718f651d4459e48d0b7458fe47cb74391c4fdef2321236c7e44d21a09bdf21bd212431f59c0c3a8911228b5b846d36a71368b408730ea8b07545a0422dee995a83aa2c3f83fc7ea67da64f214ea322c3facd1a1c29b2469129a17d1648d37311ee3dd21989313aa64458e159a34decb))
(br 70
(k 6 5 9 0x2cca72069dc8ca51969d8fb96cbc4cc4c14f2d3a81a4eb2d4ee2adb087d0429c832d0e532d4463a124b6a32b25a97c1c9a424691f2348f984994a4a1231c49c24b643c1cea95)
(br 78
(k 8 5 11 0x14943c4d90efb136c3212213518c884a3ce29921233c47a4e5a33e064841b6a3030b314b21a3a4e321832f19ee918a6d0c51c54a33cd3214d9bc4d83c89b37a4d1e26d029d837a6c4dba44add28f67884c1ca70de0de71498a74aa6cea33c96beca719e53852c4d8b19109958a4cae6681a6c12a937dc1d0e5b1214ec750939f8f924ea681a1d363ec59a4c598b349b2ca9a1f038c91f166930ea126fb43a560e83)
(br 142
(k 7 5 9 0x2af4719623e560da995891923e654c4eae90f74d933166478192f8f8cf3a89923f311115291136bdc8186b43b6c75a89c4399418194503ca8def414d8989943ca6c6094174865cac9f8cb67a6ef35f3a832ef2fb11e26d0699589032c443858acccb4f25e1ae068d9117d8b325e516066b91a6c3895f2d85b6583ac8c28ecf5f0b6c181caea295)
(br 150
(br 50
(k 8 5 12 0x212992127504d4ca6c5889b0f953870b3d363d3aa44538a5122679d436ac52a0cf908cf749bc74b0d367f0d25048cd1c5d5887332c99aa3034ca3c4252a1d522464db3f85ba6e37d964244c52c84358a5a8895679fc91818709fc8390367a2a9165a2c1a47ca1319384ea0be7f2e3332261f35731ece5967efb14a9d85f3a85f29498b6d32a32da48495b2838a95365463353268c311997bec6f36a0cb8a622cac30fe7d99f5d9f872cbea225498acc3a8f47d92123e069b2623ece3072a32ba082f9b6426327518e1ca711f8836190798934518e92dd9e6da693b3ec52921459f71905b59890c1d2b2ba38b1424528979c6129b2de89cac19f65a3c66a693)
(k 8 5 12 0x137232cc30d2623c4da2d0e0fd3214a5d1b62a7112b4389b7d92106d338e29361b14282634989b13641cff093a89798c4d8d29936849a424d9d434a0e4da649a950ea1d6561d4a74d92340d2b1263ed0f130da24c9b61c858a0966d4ec4898c3f926266c34d9d4e248ca8951b3bec9990e53a6c28307a89332ce8f2b4a96c5992226cea2cc8f0ea9b22226c8f6795cda07e8729c7b83ca96429b12b43a3d8a1367511e23e3226421d8a4795843a95364d09b8a81fa6c8faf974e26f1192a24ac1cea628950a3349f21c54b190ea1ee957c8a3254909ee7152a6c8aaa24851f528166dab118e394c7b3d452b07268710a58a9158d834a1c7d8fb65a4e8f190c310e70a071110ec7339462766338a6c91a5e61c1cda83))
(k 8 5 12 0x97aa24a88f1be564bd51254478e22952b2b2a229d2a4bce29b20e304b348d371f2d8870ea6711e7920c91a2644ea69db14d2136b111e1bd36c50ea7d93295658fb1c461838cbdf71122a6289fbed2b0718a264296225b4acac2560e3789123f514c8f72949167a76654982a7233890f20f2313f91cec91d44ca22a9b03fb2a0d86232e937a4c4ac8c93675257517486f62b2ca892b0594d9d426e33517492b26c5ad941e5335138833a6c5b1ee6f62c0e9a6d))))))
(br 140
(br 70
(k 8 5 12 0x84c5495a1233cde545328f0b34c8db166999d8db0cb2068dd3e8e991b649b0c46dce4fe4709a6a0c9193f51e2626b1b5191b1668ab6dce256a30ea45d1c8d93f8989fc4ebf15968b325628db75f8fa9c418f20ce8330ca76d8a730c53b2c813e6260a2c3186538a77c9d41252a2424cea988894dd312a9038489f927130b381cdd2ba290706fa687f839d4899687ca9c3aa6491a0e28d9648d4f458f8932b21466e9dd2496be429dce49cfe2aad)
(br 86
(k 7 5 12 0x22c458fe75116848426068f20e65a2e8a4ac4ea7e73cc63a810f9818e722c1ccbe378f27f3a93f23c96c853a9913f8e88b1be5a11c8b12b9f93708e9b97e9ab51f21f9be068721236c84a8e5a8e8fb3a4de9325628cf9539032624c53b534c8a352c2db2ba5c8e3a48c9895313649a8e475f2473ba2c7c9185aa1d4627e892268b659232473f36dce484db1127d9bd2715)
(br 78
(k 7 5 11 0x2c453a0687089a1d4e13681206896188123c58a4c89926877d96c4749f8db2d7d88ea3c2b909479c53213693619e424e9a33ca72687ec7c74a429b09b3ca4c485368b0fb4995133e068f3887da9452c7c43b9c89c0d1223c479e44994f4d25eb4a267da1d8a6f087a660644c7cc3d214584cb2c7398628ee74d53235b487ca3b0f12d908c3265fb471f29dc7ea630ccb24df683)
(br 142
(k 8 5 11 0x4fccb978cba588f29db64d0da2c44adce88a9c3ed62cb26a249692f65a0652c29f4b97b2c1132d51a9e5620665ac67e6511e0da4d208a519652d44678cbc29d4e214f3f22c5894a204db6d10e4adf636c2da9cea3ec969bd4a1e5164d4487dcbcabc4c7396b0c329d474d96cac33e5629acb89cfc1463f95957162cb1264591e7f0332d1c33d37268b333cca52c679c451936655a82c56628d066529621d9e714c8990b328e576f2d63052351d2d4f1f)
(br 126
(k 7 5 12 0x8726421d9eb514e4ecdb5ac544551633c8a99e8b24c21d070714e5a85b35a6c9a75126146994184188322e629924e8e3049d88160d1c53e42cfb2849b6c538a745896d1e0e1469b679a41cc95a9e5a4ac95cb63f313a849d35371b7310db5acee2a6511e46c28e3f2b4383aa4d86c51b619425af9989d54e4c56a89)
(br 150
(k 8 5 12 0x8b146a798a830fb30c7e24c459f68f67883bec7da4c24c7ec3629e420cfb529c433dd233e4220d2614e61a0c67a1221df6932d8830c34188744d4e8b23622d8640d0e9b3f88aa9c9319e9b519d441d061fc6f41ce20fe8352820e8f4f0cb41b1c4c506a332a64588b129645c26e222c8314e30ca7338e93896ca33a8a30de5247efb52a2441c8fa9c838d44da3e24cc10c660c1c9a713a8b718ccf0a341a9428e9a20ea29910624cb6126f93ec65b3cfe14ef933d467519e7d88f20e834cac4ca54c51a9c49b0d3b628f42690332cfe4785991c389cc39b2ed61fc4ae8f3f0fe4467ec524289adc3fa26518ea995393f2249798c28f3f41d8a16f2a87126388931c68e9911243889a9b3df66d)
(k 6 5 9 0x126cb1d491afe1467965d4411f1307f4ca8ee9081338898da8d961359f8838dd1e06b51d206ba8a64205d289258652654625687028c6d0e4b246132658da8dcea7)))))))
(br 152
(br 86
(k 8 5 12 0x40933469c2a721270a2ab507546a3a11a75a2a644686d9cc959b6633396522741515c26f0ea4856e17c3a94d84a250244c46dee0ea998fcb41467f1668b9dc551a2372114d22dee46c8b909cc8fc8c2647bd358e086f7958fe454484e75345c4c4551622e42b337b2c25b1b8f86f17d0704196a548ea56e908ed5c37a5b1b43916db9987f0ce53cae461d28b08b8e9078f9071173b8aa1d662cc319b6a723672ad546e70f74085f3a9072644b54d2fa0e756191d2432d1c287d94751b63a94b9dc551618c31c244551333b0cb346865c7c3de9b0f21e7dc7414765d2e9a36e3a32d1f0ea47b6e5b13063728750eb5916643d05b7150cb47c494c87561c84de93)
(br 68
(br 55
(k 8 5 12 0x1334ae3ae929a4794d978e955e1e3ec6dcce2a33c7bd047b9d29bcb63a931d23a66621c97b9497c3e5606706795b96671d15b99c55b6e72562d431a56e5749577b945167156d9c212699a56e967c7c22cba23b350da24c96b3c9b2b74833e3b537bb2c598e96787111a59d33958433849a872662672b6dd35ce53433d4d2694d39cacb365c6c6d8b37086da1c599c2e518e4acce47cb4b622cabd04f906d7ca1c458672ceae47b85263dd4d25ae10933a9c42e92b26a2d9713)
(k 8 5 13 0x9592ba5a348e8e189bec4ce2a1d6264cc27f334aca31d11f1343a9cb3923748c71d626c312b51895d2d9e36cfd0fd31a345192b52c6dc4d1a5b12f10e5b89b854e4ec318e6512836d3f40c68d6d92b1b695ccd134388d396766796d6b1f21e2ce6624628e366315f8e91b36dfa8105bb794b28c3952b1d28a1c1b50e4192f106a32d91b13f43ec32f31a354e033d6cfedb1023f923237413189b213159ba8c7e91a1b44ce56fd1a84adfa4326a1d6a2cc6d92d475d33345b9c7d8a35a8a722c89ad49793b7491d3aa0d6e29a2d48b7e9d420d165a8c77dc750243d1518f130fe12cce2367f31a9c8d8b78984198deeb546b2ca68ba18cb34cc9792b2b4691d2932b7d92b43c32c74f9071aea3a2832d2349696ebe475132662fcac134be7cb6e9a7508ea8ccecf618e944c8e91522644e5b337e99c7e9138397d1693))
(k 8 5 17 0x1666526cb42651f0db1b96d440e5839342d98e31d0665968a711f32a6e3a7508f26d2623c478b34d9bca72d85b1214c9170741a740e72b24689921264398fecf8dcb446e9e1668d53916fd10e126e54adf64ac65a6d160e741995331d11fa284cc8d1b968e7106b31ce871ca7daaf5f8ed440fb8dd3c2428b106878da6e5b652693b1139691f26d4e8705143a0d3a2125b1f69319e8b01cc933393352d37518f991d7c305325b85ba9c99afc4d1b968538714c97c117611335749a3ecf8e8830730e72b33a4c47cbe60a9c73833b3d268b7e9940f9afc8e5a28c67bf63613224df66d0fecf8ea6c10e8da2826646134c73351c48d32a3d7c8d89991d465a48424ce799a2dfb073aa54518fd089bf4cb5f5341d490a3f334d81cd465b95a1d4e226fd24632e27530ea26d134392cde194519fc9585b48d343f4a33aa4d86c5)))
(br 98
(k 8 5 12 0x10396b0c49a2227e87968968cb8a9be92ad292888ad9690325b11999110de3acb586890be81abe1832d3a91546d0e3dc8d9822a7337ca1d4e25f1124353141a9c4c84c0c898936592144e235f37c7c223334389361c1c88899a6e63044e7e9399a1e2a32c43d8443a766a4dc839359ba1c4fe6f110ad9f93f3ac4e5afb1f630c226c344a8c3e546888519e5867da4cce090a6cca8153893478849372f10944b2c246436925afb0a5305fa3065b113788395988cb48895996bec4b58223ca3146732da9c848e723f09979f626660bf52d889bd0f2b)
(br 116
(br 142
(k 8 5 12 0x751ef230ea33ec24fd1215fa092db686d99c53a54b689888db08988cfdce14622d12db49ccc166b11d52651d9624c9d568cb05b37d7c56d3fa08adc466622d3faf9d44994a36e820b71153a1d131304ab3d1e29a731d479518479bcb633c47ac411695b084d09e952d83f12f498b4de898882b7334488da2517117389d09e26ecf9a84dd26cf37bdc4782c4be3a995334765cac99a6a52c95aa624dcb33af91305f72ccc95a654a4ace5093b092b089b0cd54672d7e4612b41112586a73308999cd451867498a399cad9f1f)
(k 8 5 13 0x67c7c5b4e724cb3206895694983d3416d81a93232be3960e4acb8903a0d7d131f56d153506dc7d1247c959a8891cea39374ec73c1e3f4556c440c3889e51f5688399e489d69a1c4cf116419353b2112224e664acf7a09131871126622d479588b30c2d9cb3389a267e51c42512ad484426228dcac2564d4393249a7645c4d66224af932c321244d32a8cac5b926244e53794e2567554453e0695de43a9c49d091378933c8e53fd7d331f9189fa771109b1366f8dc7c112cb8f88b1bc1acdc95888a3112918dcad9e07567cac43a220eb4967ccc679ce0cacf49a6433d26739354ad1ba8a2c16d36112cf4991141b0e0f2d))
(br 86
(k 8 5 12 0x2cc3862691cb444e5a9092b7c82425f2426f49bdc1466b96851d7e3b1f919d42971fa28126db2ce3f458889788b24e671316622733afc7c49cdc819451b5261ef4d43cae3a28d234bc4769a1bd2713186378729be56f711311d95d2c81b86471f96a2448d964fe6e2345351a7511a484db37899b6d21af92143a4e260a29d5b6e726eb70e537a4c6da420eadb73836cea6f49d7e3f1529a16e4bd121c32311b073ac7e8a21244dc28920e36d07276b38fd16221334acdf4d9092108d37c6ca687561837a4e6713045a35ce46e8f07046a9c5383f9d4dee19188d83c7e5a4cc0f33345d2d210db2468d53899a1c6d9d4df1f11616391b2cc305165a2d1a46c728ea930eacb37c4e2b49)
(k 7 5 10 0x1fb1110e0c75b4fdcf1b236444a3c86c64446793b2199c1c1d51a4849d838489d51144c4c4889f9668d8d848c463e23c1d48996a3626a72a22a299c1e364fd2f89841e6a8d88beca290743945ae93a20e48c46c1ebe5bc7e5b09)))))))))
(br 145
(br 55
(br 122
(br 135
(k 7 5 11 0xe9474565318f96915da6cc5ef2b11e23e9e8f8a711f252872b236a1d4c47d434492ca592b52d1e849dc8d7bcd4187437bc844c8a24e84d1328f145ee11b670634688d488f4d611ea28b1306d325818dd4941e55ecb11a4953a2aca71ea3e5630c26a645b91b4c89947a76433d)
(k 8 5 13 0x2669d2664f48d23646e669109123d5a2251b4915a479135d6da5653c57bac61bde431108d959472644d9223d266fb1329d589353add2099db5434eca4276bb1f16e20d5d4a63ee76d88fa974323def0913236e521b729568aba7484932e94868e08d84ccc36e4a4269b2911d7da12145849ddd21de43470ce1f6674dbdebe0a3a465a51e8b0909bc6def25578b0c947492992841a66673551c2b5d25b8e999846a0ce992d163e2746ea4459dba89122266668f1062648d47b6c15a4492cfe28e9947ba4419222b32d4cece244833ac869e19cb7474469251c34f48c6c4ad862444ea6ae9a7c867b03))
(br 86
(br 135
(k 8 5 11 0x2be2a29b15a0884b76531322a36e22474e1a08db94c7c8f84ea26521dc6ea362a88cac4e84ea3db64adee25295c4c95bdc4451edbc4888a3c818913b92b40d1add11a4caccd7250e76da562bd290db4adbb4d129579b6b34687ba8b2b3e4ef3109188941898f71591234fa6899a2abe561de632123a23f314e87b9f2a74485b1b6af4891e25e88be488cac4694f8f9512751f03359432dc932869922250d1ef71331b1268ea76433d)
(k 8 5 13 0x27a0ff5f1224c96eaf929310d741099598ee1fcd7258f93d24b1f123298a93d0e19ed7642444446c7371154887f72c7c658b32785996f1fa59ae131308f998659117cd3cd62ae22b5772d7e26257111f32d2664c6ae6b97bec245b6524913891e384469375f0be448e64dc7c9a4bc8f3b8198734e933211362128a9094547e8121a455e22494c544e91f959b4888af5362a911152232f61c8526f71478c89923c6b29e2663e23c991ec64122b6cdebf11a28671331f968990da8c8512649b4f6d8424849d64b370674d91b5786d8fd25ee4644ecac8c8e95348ea6491a994d4753b4f90848a6c7ba3c23dee14540a455e26c910c632d135307093341245971f3f9ac1c3375791d4cebe236810fe9923c8ea74579c291a7c867b03))
(br 158
(br 68
(k 8 5 11 0x11546c8ca26b2a4c89cb43c919586c64be6620c319fc918db2c2469e4b6571119632e32246220d679275d60fe88d7c88cbca0867276971f89be42465a2463e4b42d6871f898b524622f723a476564ac5166f5f619455a92d2a31d075a2ba69e2a35f4ac7ba442d6571d16a1fd231bad88dd1c4b51db0881b5c7c8e9c231c9da896b31e5b4fa0c0c2ccb5988f7488f73049ac54b58e846dce81c753a3dd1b2ba5b1ee46d6a39e2b4d1828dacc81a76b70f)
(k 8 5 13 0x4952f65c4c2344991596fb12619c6b4d8cf2646747847967338e823dd63f9ad1b032420cf5f05d4db3c48cb44dd231f0ce47c4dee3dc4e9dccb19f2d1f3137d848aca53abc3c9261747c9ad1a48490d1490c6d22cb09d948cfa1c7e1e27492a343b8814dcac6d8ce1fd3636c33d1e3f9ad1a650a2abd2d6590f479214b6369181b74564ee2465a8f921888772431b0773aa42930f723721236b332a641e59688a3c495213ba761e26c9096d4861e4cd21a7d342756632d362045147d7c5993a564419674526a6606e91ee8988f4a6062ac20a04242912068f40995ba0ee1e6429323cba0ee5d1ee4c61e3dc24cef0fa18fc94a3d3ac5))
(br 110
(k 8 5 13 0x2bacb0772ed2424d961de92e911a94cac2363edb1562aea62ad1f6d92d95c4cb18ab12babca68af915e1c31f12953cad1a12692a6d9e2448fad5253b850512772828d11a6709344d0c8f898a6d252d1434491b5f23eb52928fa5a9184bdc4492612244b2c77a7855d5e5624c1dc47a4d36cf7b9794ac4b522f7848b19291de8af989bec4688d4249099e36d1aaf26690a4c47d2246d3cca16d94d149ac7ca29519ac94514b5988cb1627bcd64b612424966a3a6634f3b82534584c4c6da52286f79ac7d125ad5b12646d44598732455e4a527570a79a8cf1b72950e8b1f95c3c256b53b8b17d84d99c3f8814d91acb318a8c95370204c74f4d83f4792c2c4afbde4a1ee3f162cb959dc8d9097ba369a47c959f71d26e578778fbdc4e95795c85c22448ea3289099996328f2562af2547bdc9989d95c859f03)
(br 98
(k 7 5 10 0x3ec8fbdc3c9ef0f25713206449033dcef4d1f6818a19954d224449c48f7b92b89cb444a9a2255620c8f94f50e4329242448baab1587707955c2498a570f14a40e3298c84125a6a0cee1b50344bdc7e1213bca51e9d)
(br 116
(k 8 5 12 0x4ac479dc909e4466a3030ee81bdc9592b4cc99cdd9624e3e4d5ce44c92a6f1126a2255652cdb1f7b88936c505ef2187c748f844994679fc3ad1433e63337382226d4493444512488da13444889389746d1b91190a4c4788923c9138913909ddee1674f2a219747afcac4986b4d84d4cc7e072d11223f2b7583bc94a0c85ee3dc8fa2473a2a92cae1e1519bc64a7c844ca572d1338784d906a535875c24ea267194cc96069d)
(k 8 5 12 0x9d28aae97473b6c58e9a245268f8c796bdc7ba5e4bcfb0bb093dd263ec3951b296589d253454763e2bef796c4c47cc116735468751b66da687bcd4db8e8b74ec3c24c9b3a87923c6da074f12647cac7d8f2304cf7ba6c9a44c7726c4788f9592f3dd364d9688f19e9b1d4488ea55cb4ba42487d5d0304193e263c829507357b9dc0eaeb979ee9b4ec9444c9a26d1336cea23f2b3ec1451e791f6a58b2c94fbab81de571575c4c89a07214e89d0db81d3436c744a51a44d3a2135f0da46b6cb10edb46d86e529134e91f0dba8b9c4ae222c596fb1b7038e88151ce72566dc0e9a4d44855294db132265b636ce740e9a8d12b4ce5e5783bd2e3e7382c666cb7d8db81c74cb19)))))))
(br 71
(br 76
(k 8 5 14 0x12d0655789d96896926654ac949f9267bba4ad12655896c248e8c74ae4a425d21f3219ea4cca27a4f4e69356c4c468739e89eabc2c3698e8733e67a93328790be28a827313d39a4d5b0f12519e560e2af5583cb3c3c9ca2427f9ecb4254da1550f0d32132887c94e93ccac2626726b1d270713f6592609392d1c276973d15a49c262624df633c3c98e932be0f192321b5190dae90d2953c884ab441dd21b64b2d0f72c64a8cc742a8e940890be4f33d3287923a5a88d4ac942c434cf51d32c659e09d90cf4348a7cb6125155b250ce1a5253590620d0974c65b7032523dce627451caa650652f8ab3f418fb2433d0eb26a746d3c838c3d6720e36c84464da878e32b5589d4a4f705109d1a9e813ae9849e4469fc9609c9e93a3f41c0db6f5)
(br 90
(k 7 5 10 0x11322687cfc4a5131d30f9fc44082162dd2aa048614ba494513252386125d399dc232655889ea765d74c0c41dba3dd0713f3bc0c8958840e326d0b13b884a2606dd408f7206cb46b3c4567e424236133fa486d51812cee36a248e9c622ab)
(br 83
(k 6 5 11 0x44484d3407f2dc26263d4f715f13a6a344fcca888fb07f19913398f51eb2d1f6dd22289a1f3d9487ac3d13a694443deae13490f44c8790989d349fca51ab7)
(br 125
(k 7 5 12 0x3dca2cac3f41c40c818a3a8a36be371624189fc4cca2064ad1346d7c6ee1091384ee464e107747562544919ed7e06b70915b8f79288d37447632475ba92ac4162dd48bdc46881a78a396c499021267f4a914ca1ee9548cf60625458c66563743dccb252541ef6d4985889132c9502299fb3c7a9117c8f53b86d23331162959586e9c4499167eab)
(k 8 5 12 0x650e75f09d7aca423303a6a042569513a374ba7394851b75c220ee541a4c708ebb391981929888a6c1dcab70eb1339a9d641e065d2d892c0c28dba8132b3c1b6f51dd2a10f4a9dcbaab093a692b678932ae261dcab060d755e4dc81c1c88cae4b294a86dabc83d24a28cf92a6f036e9132269315644db6af19e6dc0e322ac83ca487bdc5bc0c7b873af956db2528ccadea8d13a2769a3d65212581d35022c4dd22a9d15a2b5cb4d11256b856e2063cc1ca3256375ea40d2b83ca52641cdd1ba8912b839e4759073acf29d07996892bae7e495331628cdfe06656783d5ba9521e998f20e293449755645)))))
(br 63
(br 76
(k 7 5 11 0x73ba44acb42564a4d07192847e5a6d74c0c44e3a4fc9ec0dd3190cf494f29689e93436a6dd20e573cb44c65a9ec852b07081a4d2a20683cf441e7b471f611faca0e061039ea4e0f2d26823e4d4a8c339d36793684ac2453b0c7588381b6d1af521e1226b1413cc841acbee9819263a447cbe4d9e5cead)
(br 97
(k 7 5 13 0x4f23622a9b9fcf43e6966d824d5af90ae15d26b704495b4d3ee5a534258f28d242b73b8c52b5271518a3e51290cf67f13222498a327f3d7ac3c629094d63225a53666657a84d54a892f865234a7a6e4a1ac46bd5b63d64224a44cb44484866e932fab5d233c204a0a35121ea51225364d0654997e7b03)
(br 90
(k 7 5 10 0x89d34b31d232dba39d5a2348ab742265f5bab612910a574a6c47c33e37036e90936c65cec849036d944848dacf408cf19e7386d81a8c27c4c81931af91b40e76db4691f4fc06ab167bec949d20b39acc63627ee91b73184c3c8d92947eea1b4dd58835c65b616f372129ac7dd223ae51231b9ec0cc689)
(k 8 5 13 0xb70ca812be05b74d7d6e95083adc1d52a5133c1d289589765a2055a9110356856c0cb3728e967a4c4d84dba4ba4752a3d431682749d4a79c24d0e57492b1d4189b0678e88eba4bab1074a6e3a813289b0db8199440cba4a89541a4c1eb294aaddba1b6dd20689a244a9b64959eb3106106e744a2624d2b37126194ce13d6e39c598d7035183393447d06756dbd51a371c23d51a1951321242606f55b8dd4dd9e11144b8417caeac53d31922425112133523a1e67b034ad7c588cb0f22070732a546ea7e36ab6be930dd4f51249441ecedd08ed3c3ce3e069fcf52acf22bec848ad7088dc2487a8d1a0ca890678994d19e1218c672bf117aa35b61942890f3e4db3298c3286356a445185b1eb0f0f51eb2d28c24c69512a1d5b61139fc266e4fc36dcf09a69094fc20cd235a3e4f622db7aa356ea7))))
(br 59
(br 97
(k 7 5 11 0x4087aa0d1a24a46bdd134885d4743d5ee13b7b9b4ca932fcfc5269a5244986d3aa0dd2424889c64a144ab7d8ad0ca9acb44d5ef211217b89ad4448ab2f796d360e5249ea5b0738456a3483a123a65a70a449e1247120e32a4cbf2f1492431b7488e9c5f60baf74649e951368e2e98381c5ee0bb3583aad12cf)
(k 8 5 12 0x1224aa345f13a4d69a46cbc26b4d4183d5ee4a8fd1b0f1c2234536628c9d65e3844e9272f2f9293d61ee71ba2cd3a448dd4890712528b0f95ba5262cd1acf0629d5263d51a0f56ea3487a74a310f2d975121d6af1463aea24ecbc7a8a24749d2ec3d2aab0e11ba1d4eb4eaae7e2443a9561baab289c42ac9e9d979251ee4483ac952b1d22a42512dd20e4896c839072d9d69d6784e87597d572f1ba04a97556256a24264b354e9491ee9338b3c6efb0812dc848b6ab12910fa5c75baa5448ad4883949e5bc4c4fd06f72b51ab5))
(br 65
(br 87
(k 6 5 11 0x6e926558d295071499029d1624749e13d3a7512233859c1d2a19cf77aa34589944a89493a953760e24cca0ca9112add7a914a7)
(br 135
(k 8 5 14 0x2dc2d5b64acc49f8b76d99681c944753570a522d62624c49c7d8a24284a274d23e585331d7485a8939490946d745ab74235ce49d34618f751c76622dc5bc0ccb1ee931032b8715bd3e4a6510989884b845a94f291265ac4dba223451ac371bab516ea77485ba3465ad4c31cea798a24186f926873a34994a890d35d224c9d1112651a4ea564a235bb0715624c58a547b9540fc27d0cb2484ab3ca75322a650e7ef76196e28d1f30cb753bd47c8cb27945474154cae909a13c90b9d3a3dc9d49bd4be374658997b93c909464c8895597c4fe9a222898dadd6a17d1131432826995325bbd5863d490a52b71ea234997393d4f3d)
(br 143
(k 8 5 13 0x1291ee2365237156a310740d2a09559c1c4f5b703a28b31b703248b336c3d65b0351a64224e283ad4385ce14670c0d6ab71322233f7387aa65eea71074c851c254e0f58494b290e28c8677aa26996d913132c75593c4e926375c2558a9bd449b749d112e11b840c5b6ea9455a456a09389cc449a073d1098ea7ae9156728c724cb5ab2b19367a4ec1c33a06195038e8eb4ec6440ea651881c1e7a8e8eb4ebd5325f)
(k 8 5 13 0x1f68c846b0cab2699642424bedea425ce253110ea88bd489a2244488bedeac3046c64e984b9d4e16add21224e2640d3b368914edbb611869b89d156dd585f624c30e7667126b789a248e9151f6b1498e740d322ac55becc32653b19186254914c8b51d2c390cf450cdd289f6475091eefb6189d8db8cc0d094cbd4bf3f222738ab7d8ab2ce6383839e6292c240e996aaecf079a8e718cdd708fb1d3110a341d32e78c9091eefb1c3111d2e7538c341ce11c21124d55c44cb074846a8e32a784b9c9e41c90c447da0e9312630e0e39449c644e898b94a3269ba890dd489266584d3432911424c344b849891d7489389827a432d1cee98384ea0ee98ca64bf2f))))
(br 73
(br 47
(k 8 5 12 0x132ad0677498a4ac959ca7a8dc3885b839573d4a3cac5b1bbec968678e90f21ef519e4852b9e8db0755a652a40c748e981b0c75887c1d86849955a75166186e9568751f6c511f7493f20e6d61a12ad132b332a0433883995ee2ac7bc1e5e27a24c4c89d14244ca459f82dc8a711033392933dba5b0eaab0451c4ca43c6eca65643d5707848e94fc4ac95c4e5a9e86d11981c76c228d0f21e814de76839958689)
(k 8 5 12 0x4ca6c4ca22153a88f2717d99c728752cc8d2dc6e20e639466504acf60e794cc7c132796588ea7a994a8226a63722644b0d6f0f0f20dc73448790f29516df63ec174ca264f2b311a40d2b2dc9a4adba4ac83d6c819c5861ee717da241ce0e4446e93b077da54cecf0cf878955588382e91d1896c6795a5481088cac59c4c39656952d9c46e20e67107338ad408ad3999490919388eb4d87ac7483a433d4a9e532af))
(br 77
(k 6 5 7 0x81a6444a9c4094e254269d6794cabc27a67223071024f97b0c4c8c30bb093a8e711183b0c4e9bb094084e8ca812321e47383a655ecf)
(br 57
(k 8 5 13 0x6546acc222c346ab47a8cf9696e0f784b3cb3a484096e5ac7c5bbd5ba8984d2dc4f45b16a2d888cf2dc8ead63e43dea752fa241ce4a63f09468cf0cb1f39c87bd5329500fd6b1f0b52d8e31107188887bd612b709d1c60e20eb58f843cea5b1c62227a84c3dea5f44816cbf2f2ba7ac3c44c9e41cb611c5f19e3e7a9148382fc1d0f7aa643391d889eafb4aaac0b69ea448897e5e3d5ee3d61e21e4f6220519ec3dea890b63d55a915b8910890a344c663a54d3a24499254bf090514d5124c8892744ccf4b540c3dcea70f94a94e27b212b456a0443e262aca2c1c195670f4aa3532af)
(k 8 5 12 0x6d1964255e2228fab4dd30d22424e121287b2d3a811861f8638f92b8783f2230f16e319c31f40a348194a2348153809b0f3ca54849f646c5d87a25564d43ca544250f7aa256e2343c92581a5440c6d2f90f233036185d2de1289678e70418f85f7d90919f0339c40e3ef54ca54889f67391112a6b27884b9d032264f8f99e8d06189e2dcd62dce12fc44e7979031035bca431a262de52a72527bad63e233030811b840b76064c5ef0967a24cea3)))))))))
(br 137
(br 151
(br 55
(br 68
(k 7 5 12 0x514aec248ca7afd15a374af935b67e86dcf499d542ac4c5565b6d8ef417cc7c3b916cb1f63edf2516de232a0be6c62674730c7ca1f553c87ed94b1a1f5345933266fb7286e87175d144695b4d11a2344c4baa4ab7063784a4ca287cab6ba8e848be67a2047ca668b0ef1b7ec44294618c3329d58f2d)
(k 8 5 13 0x4546dabccb2125968e4cd3130eaa930794e9153e4871b632a644b62a53d7ec22be5655ca53e44ea5b291d63f5f3331f22bdfa96c56327113a0a6ded8f2d2762a2563ba75d61964e92b57c561ee91d61267510e5d1318fa75f223c32a4c49899c4492abce665be63224ccb26224c39d355e65cf47ec4656c524a4c4cb4b61210f9ed94cb4b6ba5043983ba1cba932663bc7c1dd1e1c526cb7c93d2ac9ecb44b492cf4d22330949a0db6212cb95b7457e529593d36e1e3ecda055d1994c3d272b126db6e92d25675256439ac6593a12992851a0b6d5f0f8a8db1c24c91a54d0e4d1dc1d5b64f49a4961311116cb21e2830fb489127a2aa73a0c3db6af22a99845ccdf655ca0932af87a4df2ad))
(br 73
(br 132
(k 7 5 11 0xdd149ae875469bb2b133a3a5620c419d62b190889d65615e7546ab42e9ba4690617cea1cd568921e4185f3ad0f559dc12b2dab48cd1e4a254958eb46ab4949f62bf06dda293f132c70776eba421dba91968465d643c188ddbb651ca0eedd2b652cb0ad7492217c36dbb2932a269b6f0c73ad568792b0919fcb622233337286eaac47895459cc47a251b07)
(k 8 5 13 0x20c6d87157c3c4195e31e1e7518e3749591ec52eaac51444ccd3f3e4fd559372ac17d25a2dbc38923615786dcf46589fcc48d4ed043c9b622b1d9fd742b62a36e33611824ecbe5987a2c17ce64788388c95d96710f99e93d83a54f24dc6d9190552fcf67e57c3cca41a640da899f8837e88927a9488b27e5b18a839893f20c3887532ab42b62b19b093f224832c97e1ec328a4f4862629d6e97b46445a5a650ca8f728abc449289ea1c7748d0c969631913d4b53227b3148dbe7efb))
(br 67
(k 8 5 11 0x5151d3f43949fcb63214a83cb64a3f6933320e7c9074752a2ea7cbed4144cf484a62426922b5ca20df31f11e3ed191f6ad2594a29cc78f84ac1c9592b759097c919283332ab650af3d9fab48490930d8e29d099591d25a52ccc2e8a730c16496fbbacf67e898896c29d6a252b54b4969345d928a7073468bc1fb3d88cac969320e6ab45c1d2a22d1f1e441a043e47ecad57116291f3ecb56e9a4375199f848c44409442567ef99e8a3b949d93d88cfcfd11e4194983c248dc3c6ea32113119e89f93dcafb5a90f20eab21ead4585b2b48b1824093f4f484c64fb5693d8677)
(br 85
(k 8 5 10 0x7147c2f9a49f88d09e8b39abc57873222176567145b14458af3eeca0f9458bc174be212f988cac17d5e22e230739a545794d384d23ace11d662974f222c83cb483c445aa0ce2264257252cc444ccb4da8f2122953a22ce20b636b74a3479414b488d7c5b8e2fb02f8790f84a2d2a7712d0e73d27b410ba479c62211139c2444414622db3997c426228f2d91b424fd47c879415a92d849f2b70e6474c325b092d92d3f48fc74e3110961ba557d85d4592d61a94ee89)
(k 8 5 13 0x2fad447a2b090af45915244475159d91557a2c3490957a3ca64244c6328f22ae127a3851e4b10928abce70f21e538af848af16a2fd4cea1a45660f1511d5a8b58ac66768307ea26aaa29198a8770739fa9c4c59688a2e7a424998a74cc48c561ecba6843e121c5168cabc4a838a2d432e8792bc8b46b2e5213d0dadd4785d252ad45b2dc2f910f4c92a23446ad54e2c4448a2974879cd1111a234b72d849448486d27a73349195741ce7aaf87a651e2126918229848c251eaf0af218898dcdc4a884932650739ea543e446c56c2ad57c3d162943394e8d1ba3995c9e9094ee3e3f6364f5324d2124a499b18dd3884ca3ce61ba5f5a9a506db0be19d8a11a52a8c52a0c418833898a69968fb11a3849a8326e102e114a5b4497e22224fb08d27a0ceec3)))))
(br 157
(br 97
(k 7 5 10 0x9315741d265b03e4eea544512ab1124e92d88a3a831072d820ee93bbdd064f081cf58a0b6f9568a5be5123e447606890449ddf34b20659af8a59b91d089b0883a6893222791225b56be67e7f0ca9486549851d2c4eca58a1b65f16e7f07f16cda27494ac2652fa4d5a4cc2de7b2916e63c7416d0e1546d09283146592fa4d130f)
(br 90
(k 8 5 11 0x23c41dba569741c5ba16d5b590e211b389ddbaa506d448a32868f6e87716d5a40d1f4fc819039fa3e8e119949dc38b746ea254b1d04d47d122251f59845ca48f8384663a899fc4434874c3c3bc7d4a4fe2247c6e8778ea948e93f8fc45123dd3f2424b0db591131147aac8da3e22c2448b3488c9a50f1b8786911ab32524fe1e234b626a24fedb23e2068f08f5160690c3d162ba2b4dd90c3e362b456c44464d22b51f3b8ad232b181c767eb7)
(br 76
(k 7 5 14 0x47c3dd074a9621ef378f840bdc8b8797c9e9ee20e7594abc7ca7a4a4e28f15e4788f748f711f2514a23ce5a3c64e21ee9ec745793d83d1d2a790ca8c874c7c7f7282fa0e959ea0c7ba7a1c63225421e957bca60e3e4a3c0c7ca355a871d23a51e0da41e8e4a50752bdd2aab13156845c3c4fe8e8fa0c8c95631b2851d06711fa47c99cc67a952389d27a21e658c95a2b48343d9652db)
(br 69
(k 8 5 12 0x196f94dc2348e40cb23e696253039b9250e34b83d7c449372975f1c2835b838ccd071ba48bdd568f15a574f7242aecde8652e0e57446e83376d95d12981abb3741d6e237070ea3891b90bdd56af125475ba0c57cb74ad0ad8ad06421c4ad10659156dd0896e8b78393e665cc5ba0c25b5f20e67612ba708db4196420e877cd2cfe23449ab4dd1965b956e112d44c45233f23a949219e8a515b030a69dd4aab08ecfe6212a5f2355a9315a8db6c5a40d1b15ae12c86ea549311e438cb4989537455d7c8718a41e324db8be4659316e8ad708a6b763b3f11e49a522c28923e3b0399894c745de0e9316ecb129629a450cbe3b8db2de7a41c658db8da871d4a91d2dc5b9e42989332ac28d568b48d9c259196408879887922ab77090794b76bb0f)
(k 6 5 9 0x3dd1f0e252d7c516574707f418af23e7faf91f1067f256afa39d423e7e4fdee4845b56b844791f4191f2bc8ca3e833ab6c4a60eb70f747c7c9eeaf4193f384959119fbdd1eab)))))
(br 109
(br 148
(k 7 5 11 0x42484a3c4a85b4493d2128947c0c3f94e0959e95a8b257092e90939abc2451217445a2455e7b414795f37212255ba50c84a4c499096edcd1222444b0444a42f99e824cde90be55b1f137479190894eab6062568f0e6ad5795b16f53116116955b92b47d7e4a141a9abe3630cad16a1c6a76d0a0d4d5a958c12d44795f2b9ed7eaf0f)
(k 8 5 13 0x1328f11f0f24a1562b64b6d2985b67a9947847aae873f09d728ad9e98637d5c505339093d92c0cab855c94acab4988511d55a495bb3d9f8dd07346cc4469573ac946e8b74a898a56e6470e6408533a96e8eaf11a37642396621069d25443898a424cd04dead9282442b4894ea1caba09bc9f869a1890d0cea1d46f2542462a89afa9c1aeae4c42f92673379314aa667b1f25a4655e4cc4796b3f24a22d5a4a91f449d44788927add9f86ed063e8781821d1e8f92c5864b5327e183258f855a555e4fcbdabd1e2ae36186608c124a1c4995a1869344d345a9876dabcf61f1d11e49492cac58c64524b624c4f3aab48ea267e23c99a44244b62b52a4ad12f916623c8ccfd13379e8890ad9289527e899ebe63f11))
(br 97
(k 8 5 13 0xf71ee15af7a483bab6ae930ad7bcb455c29d1c3bade9a55c45b154b031ee4ad12242f79685b92b27b69aba26071d1122dd16f90ad818c18896123ae90f99eb14369114f47524298d9451b85f2ad0c73e622037d355a1bc8d9eca49ec760689a38b70daa49dc8e86f4255794c0c2dc4b58aa581cdebe7f112909214cc94d4df24a45685f4ec843786f94caeae2662467af926613aa594b149988b2dc4ea95452ae4596f3d94a3a8981c3c16c8631cfe0ada396c1b5128328f3315b21106314ad3fc96ca21f2b15a594ff2581896b1e3a3a4a2a5a4b5c2ad0917c9c33d1225390622d56c527a4b6124752ba385b29ee216dc222d53558968d42da7ae13fa26233f)
(br 91
(br 169
(k 7 5 10 0x14712575c844dd5a969259ecfc9f8c11d66ec84196895a8dd90cfe7a112b515b2514a5a8c121e4b038fc749091192925708a0a2c65a9c29e7f3109d9fc967a1fb3113a4c4774395621c6932d4f3d0de20cad7089555c963ef9084ab6062b492be43e47356c2484cdd5e14e4f6c60e19e95b25a5be43e55a848ad5a93d2b64b038f8848ad57d345aa7a2bd4156c84aba4a1268956c0e1f29)
(k 8 5 13 0x1ba8b41c14a8b87c742d60f110955594b485334a5964460e4263ef907f22c4f5822b653371984acf457a34226668fc74448671955b2949c0c4962a06ea0470ab67b2508f65cce9a1dc55a433d27b038e88925b192b456884ab4667f044cb4a2225568f16257819ab4ff3d88cfc4791b578cb5a8ad889117e8cb08d8486f52e52af083988911c4e1929f63f51f379dc8887faf8a293d90a972957a2df23f4c121222cde232f921d1f330531f6650ab9dd126f4454956832bec23ccab58cca44747cab55e4848fa24de4a5f61d6ad02aa36528ea256b3d81890823e4a6570a4c9093121d1a29c595bb259e93d48432dc325a58cc5384f45899a62897085397d0e4726629d0e830ad2c64a112b515f83c967b1113d5ac767f47))
(br 85
(k 8 5 12 0x47c3b9ee8fa9441e5610983cae6216a773945a94983caeb22568722c8fa548f88794cde8952ca45a8dd23ea31ba7d9752a4a43786f96a3e8952c748f933459411162d5633d959254744485947abb3d12d8ca7a4b58a57896ccc58cf51e559fc443755e24b098f9251574995757d1455d133d8793d12b2ac3c1bd8a3393d093629beaeaf0c52267a4ca125864b1f7c93f24b0f27f2d1ee4a52aaf10f385439fc7e3a14124b3d7cc7c8e8c59688b3142d50e899ecfe2353157a4895957484ef4947a3e12aa5242dd1ba4c9253165707257095786f12b4fe4a8f2324ad217babd1f8e84aca495b14425213bbac2c4ee959258ea7b3f11e22d1a3167b072563f63e0e28b478e94748fa333d9fa262347)
(br 55
(k 8 5 11 0x92a3edd1ee369ba8924a65857c9503abcac40cbe3edba3dcfb14565a2d133d0e5455f719292226668488f1eecb928a4c54a494d81ccc99c86860af95c9503abab43295a0b74144a4a232fd13d6e8fb4cd1303a187bb947bc851f65895c94cb40d1f1d075748e93154a32d664ac95a124aeb6750ba65a2d13110e227b29166e1104ca4a48315a819033a9325357848cf4792868724a21355297255696d9eca42b53a15ab392a12e105f56a663e10f4b2670325263a062329d18f3199d0c3c932384723841de4a6d3289ed2cfd95dbd1ef9)
(k 8 5 13 0x16c4c90c2db7470c44419254f48388c1c3ec486bf1d32b2c4188185b1ba8e1225429a0d331f1ca4c4913a93f1caad708489d60e40c533040e24a994bee50f224511384a73f7d81b4e24a9e532252dd0cac51e481857e6711b2d0c94966469154a5ba4a8773cb2c819f288911206b9ca6da2972519c1d164cc7cabb6f0dd8187740e3ea32229890394888cfce707849fc88a3a41c5694e824ac41e968b92856c461254d2b03a9755a4868683a2c5cd1183c26521cc39c742567a794cabc3b94b7b9f64ac83c46123e5111f2474819259fd06aafb438f90b66d27edd2562b64b0909fcc5f20db3f92bedc227b070da1b63a7c87cc0df6652321ee959ea0d328f))))))))
(br 129
(br 146
(br 103
(k 6 5 11 0x6f02c9dd1a8ecd52111a47a8c47ac49f88727b1f598a310f3f28b430b73b4786d8eb746e93a4748e9946f7b9c49aa361ae5a2950f0e2fb8e91f1459eca51a95)
(br 109
(k 8 5 12 0x1ba7c8811d6655791d16c752f847df28d37a4c379f28b1f21e4f521e23ab853d1fa194f1f31f43cd65511f389d71da0a1c194609aebe2b4a0a341f8ad499953242446cbf3743d16950dd1bb3f878349292e9e4639ba81af82ecfe1213a6e8ba10255a7cccde21e53c3d43bafcdcafd0c9ba8693b29bd0e53c90cdc1551a94c3c1eb4f75a527c9bd328f03adeb35137194abaa2f59a8a8bd63b710f95167b298f860cd46ecf4a9cde1e233551577a9ef3b9f85707f1d4ae1d47ca64413786f1f3410ae37bd50e4d08f2b9353788e8dd7ad5d0e690f9b886f1bb419e836bdc7f9d8fe9e83)
(k 8 5 12 0x4f40b345cf6be5d0c11d6233708ed7d5a595633f242444afc855e2ae47a0e7ef71d220e837b83a5474f0ad9fca4255f22232d83cf494cdcfe4dc7aa3441dee832cab547a1c254a6ab67a1833d8e93d1079e92b1b1f63e67aad9484f63a1c5f21eb3d94a0c9f9298da5421d1d23ef99e8f990ab6a6091589d33f2668e860ac6522666f2d50e8f20e7da5483a3a7c91f23f079e88fbe642adaf823d62b541c57e0f3d0b18389fad63627b0756ca676b70ca4fcda4dc74d45295289bd7c4cd1dafd3cde4dc7b96e2430f88c1c4fcfe4acdef95687f1224ec84a309b3f93d949e47b92b7c9bd8ac3)))
(br 142
(br 110
(k 7 5 11 0x12b3dd3d21e8b2124ac8922c28e57093ed0e4cc28e57092868b07f99bedc243e7693043d3d164cc57d1c4796b3f1461b51f4f15a586761174f1025acfe7a1073ba399632112a327a4f56a878fb6c519194f5164853d4994f4780d2879e962fb4a9570df47146256a3bb8fba182dad447bee6a872324394608d9175319682fb4aa9450df61e4f72a92b4cc2dbec7b8e47b91628cb741a3a4d12cf)
(br 74
(k 6 5 9 0x39c738eb2da4c7b9331f16e4cdd6fb23e2435f236e7458304196be8987adc3cb3df73d0f7498b71b68311e5bc3d1623c87addf6f5)
(br 86
(k 7 5 13 0x51c47e8f752ea9313b51d3f8c8a38fb6c57e7ef70b5439333789331c599be562d63f3d1267aa3e4acafcfdee710751fc5d384f712636cf2f5bc83a9e45b926474492b3dc8fb6ce226428d2673cac7b9b71f2f88fb6c57e573d1ceb337d6ccb)
(k 8 5 13 0x9320455dceaf9bc3ad3a2d69d9996b1f11b9493a30c7b9bc1ceaf9be525f95d6c8d8751bc5a5bb2c518b5478a314adb1626dad5065d428c11a75865a87945cf452a764ce3e47e8e27b6b9fb6c9fa764ed461bc7396ea3b38b516e8b9e845d4484947b5cfdb683448239b4b508322d124792914a535022d74794a24459ca8f32b6ce226489112a311e0b512b1112b765c643c86d4651e16e8f3281bdb68b1b61bd7327e9d9e93f95b0d1216e8b10f5bbed0629e619b44486f20ea6db14f61847becdaf738899b844fd869b04c995c243d6e6da0c879262dc3fb6d1614a7f61853c679eb0cb7266db37a26b622596f5))))
(br 148
(br 86
(k 7 5 12 0x4c9494dc715ad1c4f56b1110e264710e4fe13d9fa1e22c31464a93288b9c3f8a38485f28d862cc84916954693d485191331f32a4c4881fe2222e1e8747e7a266619455ac1e42b713f438ca27e8da25ea5145150eb58fb6c8c92b8792b46c95c3c8fb6eb647c27b418fa336d23e8488fb6eda71242cb7c899145a0c8487b9d666f)
(k 8 5 13 0x5149d3f4908b729683071477e87eb3e36fb05a9b6da2d65623db623446a94b6ac42d5fadb448b5044db55999cb44998626e8dbf4659068d3488916b3716a8352a8c7e88947843dfab541b6ccb190550fd9590951a43474996511287a8d86c513714a834c8b58994860e47dc22c5127bd1d260b1a3c6c51848913078fc256e1071913b1f11290ccc3ad3b096d8a5484235127f09d448db3fcfd86f51463ac9b9975913734a65fa3ecc31867da8d1a20d1f3ecc37a85d1f24fecac3628db2dc7aa3628e3f6376b2ca6441d1b43d6e27f0f0919ac6d9efb4a90f09146edb1f19e1561e8b1458887f4dca3c6d0f5b8488918dd8c95d159efb0db106878d85b9065546ad487b0d133d))
(br 143
(k 7 5 11 0x5bbd490848913412d59edd1ba4488713d6ec84528a558a256a4b51911a2fbd47aa5532db0cf1069321dba3dc3850636d0743b765a1061469336ccb190916dab532157a0b7433e6625a1c53adda0c84f71ba4d512266a0cb55adb15a2446dd66665b40875ad232db6a24409572089109196db512dda0cf4def9)
(br 144
(k 8 5 13 0x1bb3d27a4588321e8b7c919116f51f2ad1f23749945a3db620e8b2866f1d275874a6a8183cf5cf4f1ce5255a4b4a574895b849bb6dba3a44ac8b499b6dd7b837a36ad1f2dd276116936eb867b41088c1d191c2f510e6b070d7d265bab4fe47851c83499b6255ce7f23d3215a73a234716f7f0e988d7c6296623db74f37ccc314f93f8f937a1ec32364e89d9581be9ecb328931337390f282e79e8e7091afcf6568b4a93d21e4cc9993b2b37be5bacf)
(br 140
(k 8 5 12 0x4dc4090f11dd2830ad4ad0e53d33748a7a0c17e66896da2c67a8e30e7621cdb046d3d12c39b92d36c2ce7aad27a36d168999862cf47e861b053f9ecdeae22c44a7f3720e59a6f3d266618c30afd16c230eb3339fcb5d23f45667e67cb657110877e8db618db9f849b1c6b0fe9f861b1e8edb186a3329551bb3d0d637465d654627add6d996661b4dd1966ea8e56f90ddab86ea2546194dd5884392b1624ed076d73d6453e762267e6eba43ad1a11637b7512db998425cee90fe2d5622351e09345b748d44b6e8e1b6651b6376ae28c51b9c4c91edb329a46d9d22c441b6cca2eac31268b448469ba871121328f16a4ca0ccadbc09567b35)
(k 8 5 13 0x10e71a8d644cc3ecee95224c34edf33d28e18ac114a919b93d27ac39f8956787bb144391a628c3448639568208941d8c679865b0fe8748cf60e24c5ba2c5b9bc5b87f61cec499370df4f43acc8488708f4490956cdd3d99a773f0b724e8e127474cd0e07f44adc39cfe874598707748fd2b443d46c528e0751666fa3a4c2b33348b9c37b0e5ae910f5a90f13f7dd1d2643c44ccc87ad5ce1e4fb1c212afb2ea259e087abc3c5ab3d863142bd66ad11626e87a2d228937cf65711061cdc9e8e927b07a0b9e5a1f630d8afd18a74cb44496a39cc34d8e92562dccf48a24df3d8890712d74a0f410f546c24246124f446c24ff3f0e938499a0a12af122246224f4993ed2a1623f512fb6eb3e6b1b)))))))
(br 135
(br 109
(br 146
(k 8 5 11 0x6fb6ab460cf43896d9ea324f5291673327e84d4ccb352664f52a54d064c55b2f087958b39e95a2b5861d46e8b356a433d37d5c1bb3d27a951296eab6969585f1cc6eacaada992b0d33d093abc7454eca0f2932eca566af075a99664a871255560e24accc504a54fd3229557539a8872544acf4438b349ab452aae531f26636919419090f236a4d6623c3ac74e24ad2a23c455868722c1e4719988723e514de933688775954758b31475343c755b11)
(br 158
(k 8 5 12 0x4dc4ce6e8f1ce4592f46c936191f5aa0c75822e23332f8888eba09349d418812429959ba48f846eba834585ba2c21d231f5ab74398499cc999bd2222c446668f2bb1b4088b126579d4444a25a9cc4e9317c9666f1667388f4087511e6f4997eb6267112bca68b50eac39d97ceb0874091b37ace6e47cb51268b6eab423f313f8b315ef939893093b9873c6e673145a544e839a749996c48c4441b9c7ba4e824c44194526c443f8bee75a93b0ea37cdc16c7e83039db657116194127e1bdd3370be4bc41a376d8e9338ca62e706f97a4d1689)
(br 140
(k 8 5 12 0x3f443a8c4ec596773332a3c24d8623c4fe66932b93f0b33b22b3345ab43f54a13329b9c9345a24499331169308b99a3dfa2a7294555a3f446c8b7e91125288ade3a8911f24e7e88ab4445268fb69c4518b328c22e7f112bc8ea2a1bca323a4d5a2d45193f45c44378194bf3b61a4d1224c4fe233347cdc1873b16b1f13b4fed72923f378e8a5aac7cb04294d28b0e745c55fa277152225a8b552a251a830b745499a3d1621d1b1f2a32128d8f88d22d5e1128b14d97c2526dd)
(k 8 5 11 0x4544595f1d2424ce2a2360de8945cce3b11166578409128b49b74908b58893a56c13b53449be3a2d48d88dca52a2450941d3caf96a474a2ca612896e87323418c3a97d0ea3079888af24c49ace526f2529956c7c31eda908b34868a1872f484a8c46c216b1522a88d45d20d2b525e2252f1468794c25bb2b08aced0e418b59784792c41a2e3a2bd3b15e425266512610f298491f5aacc1c51647d6a16b3bb09292771fa7a0dba2568d2524a5fa10e7b9b446894c6dfa7395a647e91d3a8931ce4b94a2d2a132a0966af1d659b9c21dce618d4379ba1872f8aa345a8e78da8d5a2d4469bc234de5b11a1c45f5a88accd16234b337b9c7b91620d8603997edac3518ad9066f46a4d1331))))
(br 157
(br 97
(k 8 5 11 0x1169d9ecd41748b8892624d3123af57ba241e6560f2876391124dee2567922c939eab4888a39a85a5465f5744388726843bd5ee474f59ecd42f9294467b2b4495d2baa322b210938acad5b371ea31c8cca6224ac9aa527a8d47ec458a14cf5079a992b31e232f0f54989343bdd127108d8882367ef7988fd0a6351173d6285ba2c44c452f0554991a4ea1c7c93f8e93a791154ec86323dd070f78ecfc5b899a7b1d4389e91b1109d43a371d7bcd45289b97eae9ec85ea83)
(br 90
(k 8 5 11 0x4fd1b23a8da0ca308195a7f2f25633d021dc6d50e6af722246c8b47432d1b299a8fd95cf48a8419dce7a68b71164ad13111225d9eba45365653458c767e4849e8ca2668955cd6362424856e6b3a438a1d17190a3408e91d263237215b8911ceaca040ee81445667108dace233743ab48da7e1dc41cfd1e4a4e923721458770f74488159a2d9e1221d248c6d062046d11236c6d4628c1c6531b599dc459a50edd)
(br 69
(br 110
(k 6 5 9 0xe917c3c883a543b9e6532b4cc17c3c94d26237295984097e66cf2660933bca52a23a95262e99f89d454a19298dd7642b712a7a8a55985b96649ca6ba87)
(k 8 5 14 0xf74a49ea32f916616e2ceba6965c84b08a5c75ea5748725ea5c54978b316e67b2e971d9892f10621e9f4b8c8466226911159b2df2046cc6ba577064a5157b8aec467a93222b30a5a6ab27b8932bb119ed865644488be4a6a946590eb35042cd5a474ad98852bddeb5d908b4267154a60e1d22349365c56621d3454a449c563208731d0c6790eb3166a08598b34ad767b110fd0caada093d1972922432ceecf22a5faea4e5624c21e8649c5412b5d49b3c438cb49ace42591ee3d5294a95109550d6ecba7867d0c4e89d25683a4cb394a5412a691c4834eb1453e3aac849a2441a75eef5166838cb0b38dca6622ac43cc49d6290712643acdea252952747392655975133dae8f54648cd642262a444b0865d86d31d7a8878ccf66735))
(k 7 5 10 0x95966cf0c6256422559e7f23c09a7acd51a39d5a518236959aa3452a36134e27959a1c4ad1e05f7b954249d43a4da23ae92aa04ca57414cf78eba44863af50cb4793f4ac9fccce3193ca4c49860bf44c5273d8393d27a9f82aa4ccb1d7485ad271d13a27498cf63b3515d8e8cb14a794ec85ea21d3308773a04949fa1e4714ea943c92174a4e3283))))
(br 97
(k 8 5 13 0xde629513dea73513d3de6a97cfc28cbe13aad0f28937cac28e522a6f9147358c93527a4f4f283929291f23e443b1489a9cd49296b94a5f3f7dd943de5253a3a23b2f8c82ecf58a3e4a893d2ccfc7c95920f2f9fccd1b25e49cac9287b94490a566b8a9334adf21c60f833849093d9592b8a91924a719fca55a4ac94d54c514f1923a9498af711d53a6e46666116cf23b3f8d8a8a1d2995cf513110ca1ee909b49d418a33dd120ad8cd45212865467e11b358dbdc2251b3d889212973f0714853f43a9c276a24fd33a58f752c9ab04998f7a8a96a6830a77b9711145b439564c43cccd8e4cd5f296519fa263af5)
(br 73
(br 149
(k 8 5 13 0xf54948fca49e82a9b51e1b494a952a5b51311121389294a9514255728c7b8be5344d4c7488b6e894b74de1097c87188e0c4a5ba909294edbcee266dd1252e837a327965ca49ec456626aa696d8c919267356e94d07d9dcab359ebe44688d8c832cef4b109b6bddba22cab9be7b2916d9ec45120cb45cc44386d2f88b3b8991f8af8cbb5a2e632927b114ab3c298b11e59614ccba083986e112776789515a0ed2a652fc1c224cf19e3cd04ee3a4890661e652b337888ba4becb4589ec84157314a89556ca532e706f15d37c470619e9915d45837ba4dd38d0c7d9d28f13d7d888cf6ba95121a6865c467a8aab6b212ac115a92abc7da4a3edba732244593f75b2e8a32c5149d6585f1214ab9c224decbaea2c5687ed74eb4a93d65a640dd512d9bafb98867d743ad5b1109da8cd419edd65d16132f)
(br 125
(k 8 5 12 0x4953d2d61dd96cf0a9cf50e4f59f111332f856a46222aedd27a5693d58c4456c66ab2f22a9885bd2c9ec1e5211a6ed14989bb3d97be48e9464cc999645889d9eaddea33d732528f0f720e8797a0dba4f41bcdd439072f628f50aa2496208e9250f2f7ba0c9e90e4a67e10f1d3d5ee45b7427b1d409294c4de4c4da17c2986f2eb3c6f374486e89192ccc7a90922eaa3f445b760e8723a2970750e4a7a865c748ecbdbaf73889ea2455bd48ea7b550659293394c1c3291d425124a60f7320e2253d25f518e86594cc52b35)
(br 153
(k 8 5 11 0x3894c2acbc5989ea252f37d4c41e524246eb3e3a3d4ad2ab3723a4460e95ac89d1ea8ca65624467a2b458c6422e2217d96444444becbac845a36130797cfc5565e8886ed663e4a4a31ba1be968fb3e623f4a2c563215a6f22b4523f319ebe447907146f5328459958a4f458c1cc51615663ef52c8a34544256265146628a332a06321ea8cc248b448dd0cb2520e1764a8c8917aa1ce222c849166508d50492a526545d752b35)
(k 7 5 12 0x3848d1135f0f26e9f30904ec85324d612e7262484f2263211d31d263414584acf474c65322548e91a4d4de7792b3c8ea6226a7ccc6820de890aec748d1e476cf067c74ca5f4593f2625f33c20e62f94c841a24f91f3110f92fa236f84cbc8f84cabe42444b14bc41e4a7a95a999f88d33c67a644d4de23ef92e735849dc4a6124cace962329926a2dd2f3d66f0925e446425b490ab4a659c96a6eb))))
(br 115
(br 149
(k 7 5 11 0x254af09d4092aa71024f494ab56a2b5554bd210d246cf4a2ada2b4899e8895aa054e870898d8e6295560c73f599dc5384c55a38a1c16a44c6c36b050ea73182250ea7398c127a7918290a9c1f8b527aa7a9d5c468f2cb599bc7e867d767a19e44a566a30460d165e39883ab460a9c4a696113119e9e43d62244596e926a4d652528e920e7acf62295998331d2154666f41d668b)
(k 8 5 14 0x772223889941cbc0a7a1d2c43932958e814b194c9315ad0e5e12f8ecc453c6652eb1298ca862534d2131d41c6c7a94341c45acc8156847e3755538f5588ad23b19978cf22a8ccbc538466be4548943a9d5b1108b22622264b314a8967c75d211b071164a56e23ee988ab4f509998a1214e67ba63f1d4accc204e64c844c7d1d5a873111a1a1c44ad5d654c992528fa9cb691da1ad6362b31523f1d0f532d1615b61538bda2e0f1199cf429d3a474538a737906af0f54c88753a75d62334d4748c91d506873d8dc844a96a2053a849093d44a54d25acc8c91914f218f8a72d67b43094a9e3353758b529c94a5e10f6b5388d4be12830b529e3e426335316a233598f8a723ab59ed0e36237072da13a59d863a8913a4453d83b140de83ac88b9e94e58846a9d462350911b45aad2af50de59a7a112491c54e588a751c666735))
(br 103
(k 8 5 13 0x4698c474e91bb2b2423cc651624418d6e8b09d8ca64e63a4910f2475194add28b999c4378ee31863af81e4eea52341c49ea34ee46525579258ed4e3629687096cb1d23a5171199845a12dd1463750e212dd2bea72924a9e9171195acca085aacc51b76528e9d20a69d4dc6ea3ab59e8103336ec24999666f1338ca2c74a7a4bd1da18b33b858a7b29474ff3f0631dd022528b37cac5886eac4fe0bb2f0d6194ba814588cc2547356593f13f8ecbc22e3ae9256196fb3f5222566323a95cdcb345cf6228903c914c610f3d0ff330f2738888f8fea30ca23446abe6a734c89ed4c949297e9cc4f6a6b30c72b11a2366a2cc6623422662f9044d756f1d31b2c3a63a1cc9ac6d3355c451695)
(br 85
(k 8 5 12 0x9ac24fb2431b2224265f2b1ea7d8af1094492a632233f26a12b3d27b2588bec449f225492c54ac95db6cf6232baf8711164485922a959c64a475d35d0c6494234ee632e92595abe5f4318e4f444ad67e4944a9cebe2bb4311d9fd6c92a32ac9d35f3888f11e4ad126f23b092d8296571114b357a93f23a475d29e93d628f92652b5f8fccc29e4d12137a754a2d632475d209d8c8f738cd5ea15f351ee294e26f06f4187abed4a51a1c8883ca0d4a8b628991299587abec4aa505466af539839beceeeb256106f77d8fb1f73d7c9ac2669e23f4f07731caca8bd54b1b4a85acd42d54a2d66b2b1f25a9341ad2a1bc4d27f1b0a58ca7afb4188ec64f7116e938c444f6562a3338e8f72545f256a8ddd4d23aeb9abd51353)
(br 91
(br 169
(k 7 5 11 0x266e91f61c6521c66719129388f2254e98e91a3ad5b2527e90982232ad7c91b1f63e682871f73744cf43b894a54c642453e52abc9636af13d3a62270860cf66a3854b1233d7c84f56b290b594c845a92237489319c3358dc7c8d93d3ae4224aeb1d7218e88f870d2e4b512c23ae22accf66af5)
(k 8 5 14 0x8bacccca19d31d252070b756315a185667e4ab2e6623ef551cd44a9c24548fb844651729a5be47d8cb3989ecd43ad5b2122a5be7a4f67e2548b90c748aa4212165a2e7af931884d0d2126a77519111118fcf498a32466228b13d8884ab2d173513d3991d15b251d3194f6233f99d7c3a438d050912a4255a256e325a19511434f512f97d9198d82b33d7c9347491d8c9c44a89eab5f215aa72528f9f96e663742621133170a3c962446f02e8f2ad27a957c8adbe4ae8a33f44a2cc627f6b23a6e9513798d07431c21cdf238483a7a8cbe5161d4aa96b39a2c464a28f9fccd960ee254c637483115489166365d0d5f2f))
(k 7 5 11 0x50d06b529c2d4a9a0ca33ba0f2520e4cec28ca3422d2a267434489fa9c9fd46331d11d8cbf4425d64ac4ace1a896ed614e4960f3f3e6662ab451d725a9875c95374a475a0e708eb8ad0c7c93f2dcccc64553710975c9546ad09fccd1e5386f11677628f92a7251d67ca8c0f25f9293f3e54e63568773dc8391a731ee834a8fb505133d)))))))))
(br 131
(br 97
(k 8 5 11 0x495364a4e3112222b48d3b89938d1d0efb038a94ee164a38e47ba95ea0f7969c5f22d68727b331d33b27a25b3b748b622830ad2250e4f64a4ae420f33d2be5ac844487aa0e76f7949351ef2d04f512ab74ccc4b5d33b1d21eec53a65a56863a267a2d8897c4ecca484658c9d24f47cc640ab2fcb52b7493325a959367b1144b3c999262828744827ec53484d90e2fcfcb73baf81c6828b10e4ecee12b38871438d622895592927519224aca8a9acb462912958279c44497c4d8a8d168248a1ca28b67f117d84fcce4f4be4d49f2d0e23a4ce27a892f892cb443ba49f1124a24d192332d25a24513119fbec748a8c445ac66c24551963ced072f)
(br 73
(br 125
(k 7 5 9 0x13367cd423c3fa1cb3a56674713a50e7a1062fd1d0f190cf7b88b2b2cf99899d1c92b3e562321bab156667479fca494919678f72329eccd160b199d1c113579eb3e564f47b9c47ba325be67479fc44a59ee6588b135489cc2fb2e6656475cf44b67eb18c8eb15a3c9414acfc3ac56d0420d12919f856a45ee8724a5689695b3f488ad959c6232f)
(br 132
(k 7 5 11 0x2531f738e713a558de5e4d4950893c94d1a25f3f12597a3622eb125979d21133f5688c9f21d24a97e5e9d0e629b5b448e71cf2f32ab5ca0dd449167912f8f916954686e9e444a1c52511728449766ae967ccc638eb11f4aa3447e96f927e3aebe27f3355c468e4443391e8d11247d2a1ba89299ca25449522ad8896c4e8639ddbaab978895bcab26b4b1ba37536375129110e74ccd9f2b)
(k 8 5 12 0x28e67cac2748e1fc9dd7c1fcea97d2cf2cb13f4aebe4fc47ccd5628e751ca3bcbe965d1ea1dd224bcab95bdc7b87f23844aac1573d21d233f2960be0e65fa3a55560eaad0ea9507eca4be7373abc6e8ab92877225224442633d4aa4a19d975f90b3e5612b3d1ca2548955cbc52e8e4a5ce242a5d1ce7659fc3c8675985f32c339cd2a1e488a6a3cc6512cf99a2c2b65a2742b68b2f928ad0f274a763239c8b0fecb0ea1ef2174896a544b52aab92cad9e2552f39c1d4a09cc639e52a2bf5b90826a5467873af9943d52aab92cac4a826a54f21625f32b2e7a99)))
(br 115
(br 153
(k 8 5 11 0x27f41163492fa2409d2fcfe12950be2b49da492d4a84f676814c9110769dacc276749c5676d5aa1c388896789110246a267e4244492b6747c388994a8e907143a244ca56d73f3988d09a8906e95264c67f27e4d53a16e4d65a95469192353d0874be32e527b214ca0c9aa32276423a474ab62226a954684091a46e9b359e8175125324215b454f53588d265e4d5194847495b110b6aac819acf443840c66760834ad25561233f05d558fd40d24c72f2f89e8879adac254ba4498c568ad88843a551a0ba40cd67b3f3f8790f2388388f34974acc3c8968712ecd5d2892529e8fd2c8739a8cb4a4a527b35908558d33d88a559e8b)
(k 7 5 11 0x4852911b1127a4f623412236b2644450e74ad4254b590890a044a92145abe831b0813895a4a92f263292533546e121d2890fe3a42dd571b52512735ad0c132810c67727a94827ad63e8775887197211d215a74daca5a3e679c50eb52228b95840a1c33c9ec7d0eb519e389968ca2e76b32320e94866b3f58e3625e3b93546bad1b8488ca748d4f421d2f8cb944ea9e9ec853283))
(br 85
(k 8 5 13 0xb50992d66b3b27e12a999d88d88bac958b50ee9fa0d0e1125d58833e9f1b264b590884c7caf1f615d4b4f09f97cee892763b853d5f1b4598c48867c6c67bed092e9cd2a23ea53edf24fc46a6447c8cd24ef0913284839c25ba424a096b21a4cacfb978f54bcb51294a9355051997a34425d2245f72d1459f9ea4547aa452145843a256b3d88d0c1e516318b146c8711e714193f59d2112acf1cc21ce2252b74abe4928c51c62b2f0e912a8d11ecf8496e5a4fccf2969e90f3b039a548d63cbe3e29e8f7a95909592cfc256f54a8951168797a34071aed3e4a8c94f466b228f259088711e4a96c8b74cb47a8f57d8912256a45cf62333)
(br 103
(k 7 5 11 0x11b12b0e6b52384d51a630e64bc43a5e7731cb41f33d4483698d2b117dd0c44567449163ed36222fb4783e409b27c265b672ddace63ec4be3e1fc9e96e228912f27b117da54c73312a266421323c87999b2e322044e9c446a564a133592ae486575f2565296e5225a494b555ebf2b12a2dcce22b3)
(k 8 5 12 0xb52048485b92c444262216a5b0a091a9588beed602fa5622fb31d0c8892d1452bb494ac45f6830e62e89abecb604c934c6838f8a4ab4b507491a9ecfd6a8304196cc6fb88ccc1fd664d4e952e6629423e634aa347c8d229452cfdea834c81c53d88acc6e9ca3954a01a9c4eea59488d4f622835acec46c9796a17e7f3b1ea2d6323d5212427f0dd58ad637734192f4a44e91b3511a4467eb52764ed6b1b11e5bd2f418f5b582536faf9fc9696f88cbcc6fba187da249da528f25e65897daef67323e8884f97821df72db398c5a8e911f2f1115691eb52d8890e6b48b59e91f6b0e95acec256126341cfc31847a0e761c47db742d4fe830c69da54d21f72f0574fe767f65a2e66b7))))))
(br 125
(br 151
(br 136
(k 8 5 16 0x2a3251d66786d14a4f5d7491d65b1c4ee95314a18439cd9e2122ba61a0dee5f27ab727a236935107ba0c96a36b7ad9d78f318425222554f5b27a84baea613c2e91a7ed2496aa27596c8d98a8c9c4ee2544abf44dd2a4d0915597516890952328963cb64949eb149509993efe4b53d4a90953a250e1199991955cb484892cce5aad38be452494c95d624aeba8870a7ac17e88922d2930444b3e372b1061254a95a1232d2b6aa932822e8932255ac32d9192b48ccb44cd2a09a45d154f3d0a8d252a2569514544a9e7a1b557112919686d16ca1a541c29ba1aa6245d72556d550e29494c94aa8ab92a332d122151aaa1dd64655510f2927ab4e33f)
(k 7 5 11 0xdd13126335a49dc4ad3a56dba13a62cd636244609d66ecad6512b3defab2a3b6f499350ee13b532de5bd85ba4cc5bbad5b2526b1d6587099e3752228d457cc965b0914f4253a1469f93e7a7e84e9fb490735964a654985b33c4cd574188307143a9eb2f92c24ceb236cfe5a11641cc4418c6564f2f905665a659f8b527e3899516cf1599f87ca7b5925b09b7a4d9719))
(br 141
(k 7 5 13 0x51cc310994877618f71ea3d652dd11543b0c32e6632e3ae537d3c234aacf6221ea4541fd12aacf6228761cfc5aa5a1379ea244f666958884ce8ecb0cb1c24d286959ec467e0a49367a892549b8897b8674a8244e6894dc713fb2c61aa60ca25556254255fa9d23271a984aaaec67310ec3a38b127b119f9de6acf)
(br 149
(k 8 5 11 0x2df431ca99d5c8c89588ad73f12544515ab9152af332f8f93dc1e63299222e1b79194446d25288cce7e8f084b75121cca1a2c1f9156ea269e1433ba33290959e933a3c467e455331264f6233f232223339f87ea1c7b9c62b4747aac26f158e88cca69252d097a87ca2255c518aa1e9e4a448c44444da799fb0c3ddba1e63213a6e8b6a763329a49251171524a44c665a13f09a27cde7a8904de673d3ca5622cf)
(k 8 5 10 0x11d13d7cc444b63288cfc8c88923e224a48c8879ec467f5f02248cbe67a8b8882c597192b221e7b11a9adc478b3c64be5662223d1627f191318cbd453d3facc455655c58cd472895459fc8f232658abc64a4c46b33f49d1c6e92a4559608b44cf6220e319112872568e11944ac49512a09545cf6234f9a86ec541c50e566531923224443a567b119fb3c4fdea13af59a93526667b2e3a3149f96c5899ecb08f448c39f95a9319e33e5a286cf65c762a27a544df4f13d16ec3a79450f737d3d4a186c58a894a249567cd444894a267a2ab3d3f89492b3d67cfe2337))))
(br 123
(br 136
(k 7 5 12 0xad33c9e8712aa12db0455b7714866e254c35588a95e71255073b19e0f2930a55589ea0c49cdc5ac39dba4454de9d8f51267cab44f6ba5aa8221cb59f8f584a24418892b56b3b21229c5690944ad44555b374381d4b59ea2484bd5063d449a2aad1227aa24df436dc7c15adb5388aab56a29f372ac47d461b49ec7444969458da919ac544d4ee8ea942244d95677618a525a9145b3dd2242a529c90b0deb1b)
(br 132
(k 7 5 11 0x772443b877418dc57857d0e4a112ab0a69325e8304ccbd07430dda991ab5071112f96e8f546a4437495a0941a88f912643b765a2246e90e83a1a8e3edb1ea968dd092b765e933b8a1b6cad4686e86eb2e4a936783784692f6ed4d56730de06f3a9dc8d4492f1bdba936391d1b7435a8f533c24e5e4b4659d27967cdc468f933e4a24af94a83e63e7312a776eaad472b)
(k 8 5 13 0x26337094a4494cc6823e437c8516931464dc2fa2d264fc90b143b9062fd6c485273728631d26e929624ca54193f6295b2561cec49a3a9d80de5f4585f2b5869314e5755aaf989634f424e52ad92b6c17e764bcb504495aa35acec2b6b207e43ad677436dc7c4bd0610e77618ab0eec329d462c72f15e2249d9de3eab11a4588b4db3c67b0e6a26b1f282af6dc6c559b636ccf1b74b2528f88fb6e966fa193b33c478d33711e0ee895aaad4615b2f157a392d4ec7122e7e296f914b50ce329678cb1573b97c95272b)))
(br 141
(k 8 5 15 0x90d1c9e81b49141cfd0e27a8927a7523e1b67e87aea9c575166d8e18f88ea945297c4d6ba7f2ca474e64188946a9e7f3314e47e664f4ae8999dc7cbe1ea9d266c55284f51695678950b71dca0cbd3729d464f44f686b529d0e4f52929d2b3112a21d1f998af22d4ef59a85acc49e8990ca4f4dea7b19cc528b52e8994a8224ce254a73a9cc94a6a4cd5da9a2a6343c7c528ba30423582734aabe563d4831128cd1c099609cd2aaf0734193d4ad2a1165388b29e53310be4c69b350a79ea66949bd132f6dbf47a88d9a9060c6890e24a89d2554e730a6cbc9e4c4e926a46c649abd67e83046b6e62236324fdea25e8956a1c4685f21d5a910898e844b6c95468aacfc74a255a7f9987526adb11525f3143ab4e95a8f54a4ad0ce0cb758ca3b2f1d211b5344b3d4709)
(br 115
(k 8 5 11 0x9ecad211194a67e1068d75a5628e66a727a4a8952f94b94a760a79eccc7593b3867b159a88accd2d043a9e2a9d9082049f2113b9e93d4d488ad69225f6b53a1c9595bf44991d3a67e1bc5f5982f89523a4768675a5cfdd644456a3a33d1597b94a88c15b94111267c75d33f9991523a46c6428dd6f51297aacc6096b23491253439f894bd5d68314e5b91d15d989d4ca13b297aa547a9159792f283334e8a3267198ea25b709)
(k 8 5 11 0x51c5b67b3b0ad9db6ccf09362aac488a58c8ab4cd8a21cab19e71929bc4cd0e2451224443ab519afa9c9594e578891f2cf10e4196b3b26e4196a99cbe32fd0f53a446b6d0628ef5558872be4396ca18aa835396a27a8912f44bf44f521558792354308d3cccdb6f537c444692b5188eb1c94a925ad639fd1d5649529234196e949a7f1d678dd0ee93132445574328a558ab99d244389d629631574f52e4af923a28b6349cae5e224f5133558892868794b747492a283431d513111262ac4aa4e5225e830eb4b1132908943aae3aa324a24a51bd6222bc6f1129d97a35b709))))))))))))
(br 74
(br 139
(br 91
(br 122
(br 68
(k 8 5 11 0x26bac1dcfefb0fe4b51b32957671b60fe612889121e375f67f1b4ca43c8fa446d55d0c27536244469fc3f9231f3d91f43c75a1e510d63d9944e8d6ab21945184329fc8494594956ad156609b44163e2936794cb4c72307f6d87b0912e9fd623ed361ec569fc2b62b682233f9851b0307ed06f225afb9489abf58233c1161e4f5588d8d66146a8c236061fa91228610c36f20b3f20a7d99d9e0db5104952a2c6124698de446aa30987848ac47e8fd488db497f86e8dd22ac4135163384148a94fe83)
(k 7 5 10 0x5b1c5010af918a3c8cb652d06c1048cff2d9a86b091cd65a7f7dac41f65b4e89104796d3afb589a4a5a064d63646e5a1ec1ed673496d3a0f62bd3f31c8d030c6ab568eb13a1dc8f96a44a7a5a7f11d28a413b94313b034385b0c6593f85d1f71d0ea43882dd4198563291461ec770f6332870328cb62527b568eb0ee144fe3dc8c526465260e835889ac0c4dc8c4c636504a0d9e46dd103419038fcb58309))
(br 68
(br 129
(k 7 5 11 0x7b57c30c7410784a2d5a0ada0c7e0a26c4d89126e0b1f3ec458eb244f652c4e5a47cfb15f94c063a790f61ece22b4870470ff0133a8cc28d11a11489bfc22b3c48a269b9fe5a0ce47c4348a95fa1fe3f4dc2448fa95fa4562852bf443c760283)
(br 59
(k 7 5 12 0x28c41b3c1233f14a7f89a2c7d848c164620c5193e5e374fd9a9148291d899351068b9883fcd47e93b391ba06b52b74a09229d9c98441a2e033b1461ba3ca96823f4b14888348e0e0e27f25f2989c4413a919f8319e436cc6833f83fc4c56831a94fe2754741244c31f03f88348c8e0e246dd525310c6917d87f052d04913f9411227f30c7e272d)
(k 8 5 11 0x6d0f20dd467b0791b46123a0c308da6314e48cb1c4e724dc9d51828db7312b66644d057e99c9980caa7898ce960ad25c4e6e25aa506356cde46295067f10e3689b3383fc4ca2294a326cf20d619c4ca34686d1221e5ba454181fc6d8fc4c1b55a7ed249b1109d21edd9a93325f1321e6ecd5fa2746e98427663398e81466162a349b88bae8a736b7499813e9f2f7d92f89bf6224cc4fe4636e673513a2754636c748e93a23a58e726789bf63e4cc20e471f043a0e6626749292cf1364f91c1c7f8a76e820d9e913fe92fb1f64e88da8c30b3ecf311613f63e267497f92f27e97d252927c4e5a69)))
(br 60
(k 8 5 12 0x13b251370309b569136ec44244ea41c1358a9b0ff51d24d22a626d9f674bcc72d0ea1221231f849dd8a10957c8c32a8c2d957072684d4063a28c3e5467729e09e9191c1d3a1d49c90796b14a48f641e5a4e602a512d3da75ba4513b8e91e1ba6323aa33f90625a6ea94ca161a0a944d0a5a089b1d0d29d043899063ecc6dd3b883058e82af9196c3754a7f11a4e8a5195bb29123a29139692d5593b098384b2721455e3ec97131023303d5784111f94a94fe6356984202af10157d854a11c236c30314940480d854b133b841862af0fb6e84741a960e3149109efb06d488ff90c0c8090327ccd360f6259f7391fe8791c848610ff334a6731320e1f3259c98d5a8b)
(br 52
(k 7 5 9 0x490b661083a78b63e4c2c50f64da7426b079491b23c5b6287720f291362db165a53c8dc0494a72c57e83d9365b4ea441066d10687d854a4749d444475066194867c76020db2d16e924b418c82612228092d7dce441c9e1d64f7dd25bab1)
(br 132
(k 7 5 11 0x20c6ec44af091d14389fe820b6754ec1c21c81a34e29b13a44dba20d134c4aa92f89897b7663290923892321cc31fa08a33d9dc15b33a4a024b506b10ee184a88c2ad4683b99c438af83985064048091448d3b071314055e247015b63e9b10788a3e48c7b318829ee06ad2da0447c819364c4ef352d83b8d440e867b2ad5a47c9b15aab089c8d8a2ea0e5a91)
(k 8 5 12 0x1dd074f0b69b09b2431f2dab47595a9123e2b69280901222fb6eac45788315e5b8394528b079188b47c97c4410e462232341abe9e03fa9622dd0b6b76224d51d81bed6240c1ee0e62bf523290ad15eeb125568af6eac42d9bac1a28808ff8fa06621b47e8da830818ff91c7e5a4e96c478fd418fd2b4feaf489071365b304609624105b4e89689d83d0583310da0839fd0663578b13f4ad1c44e9626d2da46925b43f91118b2d4188395b2d10e9d2d82e9c43f490c1cad319fd5e9194964a3899c4dfa29725968af11f94bf410ce32d5282d90416c2db7492a358a24a5b2349a30a945784ec4d338fcc5024c48391f7e8af133839f72d56ca42bc82a4b0324b692da7522f9))))))
(br 126
(br 76
(k 7 5 9 0x4ccce4d48360a2452e8e33d473089b8e91b0c34190de49083fa266a276a0c8414e7f44cd68f692062aca5bece633c2be57071122bd1b25a2e6a0872fe9f6715e2bc83a7a2d4a22457cad4315e28e5a8dd3db7291ea3ec7ac6e9e6d826d671d36c8f95e1ea7347cd7123ec81a36a52ba41b6c57a36ab948cf47c1f5660ca6152c0c67abe7301)
(br 68
(br 82
(k 8 5 11 0x1946b0fb1f98c310fe679130b66ec7cf55399c3391da0a220cecf948b3293334adce1ec6718a2c969f24b4bf096ab9c88722c55cb433d1647d0f0325a4588fa1e064308e409162ad2f9692d5a496ca636636e91126628cd74111da0851a867f06545b3e6b6910e2971b3f86307f32b3d17297a89c939a099c349ea738c68b033cee72812531b809847c840e92f9a383d9fc774584bd376ed04a5a027aca4438833f8dd41c9e0a33b9a4459aca2222dd2ce3d467d8eb73531d263691)
(k 7 5 13 0x1bb2914794c7c14f331f86d8fcdd40652411b71d0a59ec2294e87a0bd446d2222c96a3f470376726134c4556c504b08326e6a7f93c739ea9793b4048b0f1f90f21ebf0ffa0a1e7ca0cba1343520cfb3388da9c87b6c511063ba8c418834390f09e833b975561f35305d27a6a7729c6e8673d4bacf2061de024d5eb0f1ea51906ff3d822a7269475029d))
(br 64
(k 7 5 9 0xe72344ec1c489f69b08362935136834ed3c679ce57838a74b67313a15e3152283a78af399a416e02137512bc3d95e26d06eb628cf4ece44e89b2232b9c89cc7d0614ec5275ba0ee41cfe5b13a8329e92f9)
(k 8 5 14 0x444a3899bd5019a8c588a1c9aa8a202a37a9eca38e7a291f6ea0210746abc5f95ea50f60ef2b1fd169244457a95430eb57a0c5794b1b75d46e92b3a78a3a34599ec3d8fb1fd143d91f2be8add07b6d8af8dc04e7292224a488d1d8a4a40872d38d254af90734e8f61ec1ae6b0120646d011f6405cf0328ca21dc7b11f96a6b035f9351fe4de22c541d3c559ba3fe421ecdd1fecf279ccd20eedb0f6cf0f6c518a23e22cf6c52c30134a967208b2e9b74940475964c502fe0657c6c83a2cba62820cfe3d8d68b2969ac6dea10645d25014e48094633caf47d1141d3cd2a5949392277923e22cd7290bf439073d881cb5fe6ea75f291))))
(br 98
(br 150
(k 7 5 10 0x20eff0eb37656a7106459baa51160ee694e8772fd467b2561dc2da9d0e13a713d81d4b70913920884905467b2cb042fd465048f28c8489d4248aab0279a556519ee461234e9edfe504dd3ec7da2c8387b45ca48fa523d8637dce54a790ff41a261dceb3d844dfe18d393f9849c87b45b754a0c62d91b95afc8d93c4e9ed561841ff371fd1a6308a7b0fb3b8fb5faad4689)
(br 110
(k 7 5 11 0x424af1295591f40c974712148843ebb2920e8192321096459ecf2a51f23e6628112147c7da0c90c0c485f29c95e55c4eea4848daacdb1120e5594e0f721818890fa7923eab3b92307c8d5233ca94ab57d144cc59809032666d48421c7b34983019c87b2ce4adf687a265335)
(br 78
(k 7 5 9 0x1257f89fafe3f130ee1099ad05823fc7da133544a0c2bd3617f1f4388fa1c792187d11f7ccc506810ee0fa34c964614698cad09131504bb0544aac104f22455b28c83c4cd220c3ba3c81bfc484962254651c7ca63233bc7e0a20d21089818897fa8e6a7b)
(br 174
(k 8 5 11 0x2ac91ca44e48340bac1dd227b0499c94115e2583d31ca447ee21fd0f28cab94c94f2a51039ca022bd1f848af03bc7cbf3d924819034d9e652c10f643c3bbac539ee721ec3191644c4da5e631364a66ea392a94f22461c606738e7958a33dca441e8a5c481a0f295288f96d46796090320709206c1206504ab82985128d08fce6e20fa14eff295232511b2949191f3ec8fcdd4a79928a3bac8791f2382ce4d21f42372373a9c47e4623e73cad12ab0d28f83fc1c28e72bf20e7b81a96526d)
(k 7 5 11 0x1e4f6819cc042cc44348ff22cf215e8126d472273f15e8fd2df214e7b184958eb3e824d8d167909b3cb06732507738982448493ac7b224c19ccd446e5224aa527644e4b2324a1467720a8f91cad562fd2248d050bf8f8a2a9623394087f2bc4da9c15f077c98447e8e51d162066b15644d5f47848ab26d4b0ab83c4ca392a0a79077a2863222870d61acc6a32221c50eab30a251b6d)))))
(br 70
(br 122
(k 8 5 14 0x14114628dcf29266639113f911848b350d1194a2c18481a3618d5a3da2e52a5262236499493b969312a29fca43f8ff3394e3c8104fe5d3fc7fb6cc34504d544c32d56a24988eb948af0af9195c48cfe4595e2bd56630af9199c22457d0cea732d298a8e15f4b83ac20ad39c24918e6afaf856c2467abcb6d86866125249414647094a6be2ad6107f31b6e8679a29694d499a3651455c1e8f29369292526d112ff067a0f6794859dc41f771b3ca4c3350afb39032970707957a0e2791898a6614b8fd8647797f8b08eb092825ae8e11dff796dd7e5a99)
(br 150
(k 8 5 12 0x21223e56109919d63f5f1b681a57510692943f98e8b3c881923a3d7df244c81b9c9593483aa27f83fd371f09b5135857c1e8e2d14e758cf14eb3519a533250259fc3da94f2095a8e8e9ac241e54a4ce128b60d241824d87b82947838ad10e28d83096d831e8f0526663946ffbcd7c0da3f9f323838a37f8638eb578b334c8e0a2bcff6dd45321ce6d07f8391b7f8eb82d447c82e8b5c26667fb38a33ac75c8e0a294bcbfd0789d7d1331)
(br 154
(k 7 5 9 0x2926920646c67538516033926240e1f2930a2428eaf94830d7455951b09b4d220f1f24622d663f90f1570739abe6247caf15e8f08b35ce45191e8fa0620e6dcc55f5d80a6481a621de0243c5155f676e8b3c06124048083f9ce62af4c9010b731101309113facd12c1)
(br 146
(k 8 5 13 0x544b30c2593e4308d2185f2a50b30fe065668ba28ae8a355ca426cc7a4a028b1070c67f8f4fe19c569fd4661529e47c9014d8f926ebe48ca5d1c9587b91881a8d4b5f063529071fca30fe51a94c244439e57293e9e6bac11138f95e276ab0d23e96467a6c2ad5e738e70ccfa20eab34d2c47caf55c4c41d9e514698f89f90fb3d85ce0e70f22675d8c43ce6b35789c4794514e698f8710faa2d860626c4dc14ab5792e462271f09ba8c0dfe4c430db473cac73a067588759887b9c9f95f1f98ab5b699)
(k 8 5 13 0x894444a51260c04848d2a08fb2d75f94cc42268213b89a26221e41f4f35111353a2441ca7408798887560c2422cf211641d135fae9822950356ca69215f1f40c8fa0689123838ad41e3e286a53055f296e8dd4248b113247291fe6d9d44bd5b5184c7c2c6b5a66812db230eedb84b9ca89f21bb296092336d32af9891f2644e430a246da64d63046da66621e5035f1091b6e71b6af9887940d0e034503b83ec8d5f39808e72bc57984878db8f9ce6db680f7092c673889a9e7e8998db4918c2133238392b4c68e123a8c24791033194e4dca704d319fcc2892124bce72be62998fd155b05)))))
(br 77
(br 76
(k 8 5 13 0x21c414c67916646dfe18cf33b03cbfcd30317b91b9c4399e404c4c84f226a3a91d7ef50e79588f95f238285fca60647c58c0dfe1fe757a9413fc83808414eb26c7c2fe0eaf25282b9eda7d0818e63f246af328145ea0517ac8d5e630a0c8e123964a94b9cf2ad14b147333ae3e2cd5e236fb266a088dcfef2ff7a844a1280a05ce2422b68624b518da941c64a226028105063ef551bfe071d07aca5f64a60e28c50607530a35f98ebe26294c1c92c0ea211b949b66a52c28ea7030a33496f46e6214b5381d4441dea41c319ce43337f8416ff1f067c1d058f839c9a7919e83a8c94141bc934f24848fca4daf50633691b3f83d41cc6472d)
(k 8 5 14 0x3e47905b88a0640e3a7c85f84f09e5fc94fa4581eb07a89f47da2d9f292a25463645c04f21e47d9ea12424c6c9b1d1339797e2fcf21fd9edd44a944b4a4c8cea1fd031ccba474ad0ee292af3a974c62fc889351132d7ab3c3aea22fc27522cf948a5f609e7f9b433846e4b29ae88da0b3b11b948b725b69644ce2257567738aeb049131c24fab107f8ff2dce4fa4cc4e89ac0612f51dc31a9c4256241d03949331de367d6087fa743685fcd53b290c6a744a1c6e82cd5e5b5688fa029d1d64c4caad7383cb3c80b74a8c44a293a3063a80c0df604ec8d5e3fb9c3e55a5787f739954e2744eb9c808cf83abc318af9196c0b6a34e9a409141965624153a09d82d748d86351c0c18e071f928af1a4978775196e033908fac6ba077a8cd53a6e8a380c24fa81))
(br 63
(br 161
(br 110
(k 7 5 10 0x18c849f20f70956dfc8fa368791b9a860a135d2dc447c939404f222c40cfcb3abb1b4491b22d1f1127b24242666635683dc6d63030f62248191b889ed5a13543e36aea24a4a52795295d0f71b0fb44b0562f511f27244e5279529012fc6da8e51e372906383a1e0c707b696562af)
(k 8 5 11 0x9c96d5896453962891ce096a37aa6452890bd4a54c9e460911166872c4b23c9072662c501a0bd532132bf11b58d26da7d0fb588fb9493910394a94f244d3242441a067dd3c948afc0c40b9e128980852a244cabc29d124cb9e6257cfb2c47d9125448958ca4a391f4a54a997ac7441cb3083966230323845c0cca224a71f28391153c24b6162a507952a8dce264408b358858accb24443bac41fa045294ee54496c588da2c4f9529945b54a225164c9e4c63944c8a3c24998d8f410f4a622918494e5b109262e540994246220c6f5528634c9e4f6ad))
(br 154
(k 7 5 10 0x88898a960f5d0f640562dd11b3bce43d566404f64083bc05630903f599024cc6e9ee0239cf50af6ec3c574fb251ba4057f391ea968af1bb1b3ed2562590f55996240c98dac3d6bea346e3a40c21d6252c1c52bec588cf59899ac42dacece8dbd65a1eb1b0c12bb1b7a91491a9c8d883b3d0616d2d1497ac6c22a0e4622e06a56ea242692d8387d23dea46c46deb332c2a0c0d7e99)
(k 8 5 14 0x7714ab11e45fa6505112f51f64a4f22fc5fabd32139319e42fd5e9916349b69f47d84c9b46118c7d93eda2cc4498484a0e8898e823d8a5204ca061529241dc921670930a04213072286320e8130a24b62948b2c29903d52961459614c98c47ea640cb3459ecf2ad1ce1033914a7917e99818eb2be5fc0c4cdd682961414bf81ab63e112a51065fa660247d291ce1b6ff26673a9e3e8915e73a66621d6817d8529e4a5962897ac742cd82444ad438455883194b26339269854a51c36a25f22bc3d566459ec1e8b312983d9cdb458f916731ab4c2a53c840d4abf23a52d4a10731a957ead20e418af5fcc5332d)))
(br 56
(br 161
(k 8 5 12 0x11114a4fc87aadea99212424993a8ab2060220639e3729b69f4578da4085287b205ce21e7357a66f223f4736c484868fa9652204c184c741ee065791b063889f2910f27b52b7444887a1263488872129faac43c0c3c8309e54a0c2ab4498cee21e8715f132cc5798d162bc47d1281112112bf88894b75ea872120ef078f90f1295fc1dea22622ab398a5ca47286d07988b1ea24fc88acc46e227394afca48c73c9511e491849cb1f112426230f3dab49182db9c7740843dea29cd21a49613cba7355847cfc7c9b42d9b623ce69124a3d6fa9491f40df23cc846796626b097a8f990c3cf69d)
(k 7 5 9 0x266dd25b4925a266dd44ca42048e902b344873acc599ec818492b29c539ec83a9652c10474c2871561cd038ea5aaf1e8a514abf12b998435393325a8dc8d56f536a643b94e15c6797413cba11c4b34ccc46c8da24e723558770eb43d4e891ea3b91b6dc24f69d))
(k 8 5 13 0xee80ce496ca46e8bf47672811019c828cf701849312621dc7b6e92652c115e496064acfb494b21f47d8d6dd8092d08796a4a4b4a2abcfb29e57c3dba590d653ebb01948af1b4a29338093340676dd0ee56d517dcb69254496d248ec0612b108b5f845afe065a5ea2fcaf23f6d3e91f3d447d03a8d8443d67311f617f0384c063a2526d96a6473891156589a6022d255a65ea1f7691f61470384c0426f3f46ed2f58e884b04589b44cd6b67bd65a10143bec488451015a6066143916a511b3baac7d8f5878f560a9dba89))))))))
(br 76
(br 126
(br 122
(k 8 5 13 0x4a4739fe0833093167d665a51ca0b9c49bfd17332527fcac4f6724ac751663898459cf5ff031010a39d93325b3c4590657d1e0626e989036088f45ccc5b48b2a74732cadff1d20e758ff4b494bae4225307958579949e89cafc998bf24ceb598eb3c3aa7a304b3aca72ff81c7c608999334e63f1d8193b11e60bfe570f20623e87a956621e2be8f2b559ce14799a7b7927b3114f98a06267792633d59d65fe4a53527ab315e26b3d7fcc5b71b)
(br 128
(k 6 5 8 0x12f8fb1c9d88b46e0e89c8443d4f5295d474834989cc7c9c90c20e7657d298fc759e0a59dc851d73c0c528699894f608b32730357852a4caf898af15e81ca636db)
(br 158
(k 8 5 13 0x116b39dc0c2bd66db05585f51ced2681873cc481a8d821fee71a5162f236d667357cac7c8579f49acc60f2116b9882ce622ae536b8388115e93879077f8bf1f30f998af0a2a8e52cf1f218566ff81c7cac8af262449073b498a5cad5631db608b2ae4398a4c51c44ced274b2671f7c8f908995833a25f2931393398edb18e224af6da365e0fef929c358e6538d32d22dff1318240c6dabe9e2ac306566db9ce62d289348e73fd2112b8f92155cd41a61e505ce21929a58af9ab6e631b)
(k 8 5 13 0x121236db1215191b46bfc36c41bfe9e61129418ff0db3fe6e95985464d487b1c87cad0755cec08f3094628d7f2b7f93341e424ac8b27651cce260f69ca2c28db643a2431d130702f9851622d572b097cad835787a4c1571b838499d46d9fc4d636236567387a26af112948598784bd124a47fa6ce71b0e64a4b30f9594f08dbfc7f9d4e73390b9c44c865795d15f79909330c253d3b3ac84c64a43395f3b2b32123735598ab4bc1122fceb2f4eebb1363890c6c8db9c6392f5f91313a98998e759a1c96a4c83a66ab2960f6935f855c6dcf530b37fa342ae1e0c63a8f6bf7fa8e571f))))
(br 70
(br 127
(br 154
(k 6 5 8 0x42465c3d1b1258d9238f90343c81c266e3dd2d43d1b7aa8c99a1230481c26463063e29c998f5afc949e9ea29d4665cae1e4b636b3)
(br 168
(k 7 5 9 0x929b6e70f90e72b2bb2c828db808cf07b63a572392d8c36d0382931969033f92519f2b40caf3721e9b92d1ec3dcae4643df246c8d8db84b9c8dcb41cf2b98a467cc7cc6a70798f83731c5398f2312351c6e5a39d1b139aec7e020d26d2369b0db1f11b4d91b8fdf4848cb879098fb1e622070920e8314f231e420c87cad96246572126181b1e4ab3)
(k 8 5 12 0x7996cac99c6c3e4da4b53b9c9397aa247c8638f928d84f33d04268b1f8291347e5a1038fd147b883cac91c0e3f2d7a8f50aece5671f809090f55990515ce6094d3610e213f9bd86127509a48cb09b5eb792463d50759c064a39d07266416570f0f77c8f763c8c51849398ad0d249ae8732135d6389993991cb5f24cc33a8c4b60ac795c7c459461b7339688b24af7658db8fc4e62256b327e52cb307359b1e5a28af983c8c598145972b33ec2246cb7cc3c9594b31e464b5664ac3fbe60f1f2ea116b39684961f2b0a2a2e62f9658f98fc4cb0847ed6b311f16723b0cb6b256492d8428b6192c3c929f31f9cc0e7b5f)))
(br 109
(k 8 5 12 0x15f034ac7587d8187bd2d5e2bc3ad5f2b0eb578af73cc43fc061323089739011fd5f1b20a9da061fc849cd5f1301f60a84b9d4620ae722639ab50e57cb35791314e893fc7c202afa08e73d95746c7f4483dcc4134f72556897cc53d1cf25959011ce57cc447e0211236db6630507357a0a1cd0e1ccaf59cf43d8ad15f2b82a8209b0523c59abccb25af847cc50109a3fc7d031661ccca1ce56af9ac3c81840ebe1fcdb25282a288f287470f6a19d65b09918f74c43dd4391c24a28fe21caf7bc14a095f038f8af1fc81cd636f5)
(k 8 5 13 0x2bc33d67070ab0af67ace0f1f20f1b08da2e66978b311b39abd9e55c3c44d030711b63e4148fcd61eb30c244c83bed972f43841df2713d5564b03c9ad3620e80b9457a1f2b39843ed21a6a3250f5a2c242be568190384cb4c60ce279cc9e8af8391f494f5262206f594c1e5a331664d84d56673578fd9e20e1b5ea730a33587a91c7aa564f399a43686d5395e635587f06224bd4398ce609f4f6107339f4879666921e3db2c4ad6639602396122ce1ee707299d36414aec1d454047c8cf59c3ce6af0af24a1e14f1f2bc47bac578cf0e6af248db0708f7588f925570915e848da55c3e56f5138c72cc838f23fb2c8f95a3893d598b39ac0c28e06f515e2bce27aaac9723)))
(br 77
(br 145
(k 7 5 12 0x40c631b4672067f24226e491d75f3391d0c6679b512475026519e7f8c7348cf2784063b2131ce61944b54ae70867c8f54863a3e87d09ea4e43351ebfcce4dcf52a2e724c2c9cc2c9d4fe8303e5473d5443887db683ac0ea2631018e96693074c96124f5fe10356c952d28c51cf6a2e733883cac928b381903bcd1438c8427bad5e0da4f606a3066e710141e42cf1211e89a82a4cfe79)
(br 127
(k 8 5 13 0x4ec4b6a32b4cc266b39ebe4738c18193356897cce5b092a624c73212790a9d160a6d06749b1c166635fa8e561ea7312631afc8318e20cfb011622cd5a4acf996c266624b2d4f44957e183259ba0b531d3590528f26749892a94518daf931d7c3a460bde4a4f5f33581c7c9888731c27acc258b39a9363e31c3c8c631ccf574bd262fdea126e57d849666496a24cc609ced6671355f9cf2f18e54cdacb26e2ce3e658797aa8e564f49ec7c3686d608a35987538c949e8a34cd7e28d3d9abd6071d083c7c83cf65614a9c83999eae4b5471d998b30bf1e65a9ebe60608b8eccc9ec0e6b21092cec36cb4968899eb9dca3ed3117e8919e98cf4ac83ccf65b3395853e5a2fcb351cac968b39e8b392c0ea219d211f65f906a31f640c44d4d7e6d063368fb459062573383cb66b1b)
(k 8 5 12 0x831355f8830d2bf9293317e6d1fe3f0723a8d8fe4853520492a3a8d8673f9290971b36a957f030eb3ec349f6bf31841e3f3541cbc2fc57c7e0a0ceaf17ea517ef915e20c4d64a80d5e7f1d819032bc3e47f9eafc4ae8a998671fd8f1f8383cbdc5f86721e7b0725a4b4e24b6128ebee5e931f606ba2be44ae527d25607f5f8d329ae9b459929529332cd2b4986d3d66b2d83b3c3c85f8cf2b49a0239612394438e5338eb2a294ace4b2b1292533d9589ed74eba1c860e10e90c1c72a96361e4288ae7f256848eb4f642224338895fcae3a9324a4963a80a9606e7)))
(br 63
(br 154
(k 5 5 7 0x1ff3725b070faf51267aa3c819030f983d1d263ecf525a40a37036788740db6bf)
(k 8 5 13 0x8fccc83107498837fb1c0a59da4c9ebfe3ef909ea243dafe3e2fc7d1418287d92cf61e49482cb636db14a41cfa10992b9c849e55a20a7d46c7c9ff1f9e8e90db3fe3f4523e3fe4aa596829506891ce2c59ebf8ec0c83881de67a3e47c8e94f6064f492c25cead0ad1f72d819f3073c8529350741c8c8984094b41818f90f98798f1318e7cc0c63a070712131d7e0ad84be5f620e062428b11f41c0e0f4749881cf43a60e8dcb41075d2fe1e2fd47294418f65fa4e071d21ef96788fc14528939ec3caea830709340444c263e2832183b9456921838928898ec25024b54b037387b0eb0f573cb61217f2d27af9818f52bc53b9e0b1f2128190396c6c0f6308be935f88941c4db62248087ac268a631f29095e21263568c718e0e40431d3c808c6db7a9e42949a2960e29418c9adb7aa0e4743))
(br 56
(k 8 5 13 0x87c949288daadeb2310739cda0f53cc06ba7d2a27a8638f5acc8e8a0f7919b6f59890748c1ea5f499d6420f30f424f91f24c4a587a132f0f53d90f49c8e4a1f73331c1267332eaa516db1325e559ce39d5e1f66d515217ac1c578e7a28db928797ac0e52ad12f2fd0e5585fa5e739b41eb29369ed4a3d4e73e47a9f31f1f231e3f091ca39e3f070ab56883b1e5f134987aca51b20675c2484c4db64c43dba463ab5130612be6231d5a1569331c8f36c1e472d1ca4add64860222626395f648d532624497ecf1d2bcc861e3ac3db9c36a8e0626d52b3c908cf0cf579ea79bd8610ca6d44a4e071d075abc57afc31a3f2acc22bc3edeebf80c746595e55cb47a4ac65a9c4a5ee3da948d87bca4a77acb449a0621e3a5feb34490f496a24ccf740e031d0c64ae060a432bdd2624d66bf1252630f95894cad0f23b017aaacdb35)
(k 8 5 12 0xab22455a8d450ab3395e1130312198be6eb3d15e8d841cc6ea4bcab8e883a0c2fc4ce768741bd65a610f620c5fa043d87b458ff0be932bce6658e88499507968f424c39abd5615e675f8af609f43d61e3d481c75ee0bf030937a9611eef58ec3c8e846deaa744a02ffa98124be89519034b5f648448d078f8f71131b87bd5564a4494693d8fc4ec7bc7c21d6303b09ea3fd0323a3da8e035d107958fb8ecc57e6d))))))
(br 132
(br 91
(br 129
(k 8 5 12 0x20a8b20a4da241367192aea525011fe89aeb0480830ca494a0a51d74f24dcff2524a5d62bf29b6cfca39fe1ec47bac0ef2594db67f232da744fe0a506363a43dc950791874ac345414415123c9231ba384dba4918f944cbf259982e8ee388f6910fe8d28a44eba0c63ac1eaa7994ab48993715fa1aab07629ea3fc9fc1c8993f748ff4d8872c60f731079188948dd224d2989ab66620ec520e448911e55ae906e1febf23a3cb4266ff2bea99361167956cfe4a24aa29360f74344cfe031d1623e4ee4187f28c275023f9dc566464e9e6be2c425ab43f8b1a09dc1dd228ea0c318ee79828e528c4d9f283a34608f51eb5394a0c1ea7f4189b8e8f52bca0a6d1b231b8913047c84699d82a31417a9824a60eb11f22673f2da7423682948469fccb9192983ab4c31f)
(br 109
(k 7 5 10 0x4ea253107b4cd46c124a989314489d7ac6c4c47ad1eba14657a7653230fe0f69d25229eaf359de4a2bc1dd5e9d9883f9259ad3ca1cfc578ff477abac4e9ba107258e89d4c5110794e9116e835a74c31f448494afc7e96a323e6e86b4e8a0c7c9ac048b230af3582ea754621d07533bc3c4a682588a3bad0f0f2434e92f1ba123054ec7c6ec451313)
(k 8 5 12 0x772b44168f2d25aff15e3b8892aaad4be530f0ad3765e374988ad65ca61e25ea7b7424d3b3514f55cb646fb051686fb28a96cce5e37529878bdb741dc55a4d3b351564ce532d91c1ca79f648e0e0ee6b4a491bec91c1e8e13a2760f2d15641c408f32f2fab667250dd989454bc46c950e2743cab60a156dd24aad99856b2c4ea0e1e55aaf94c4c52d2d1fc1fe5aff43e46504a9a97250c64fe0f2d9989d2b4771ba1dd5a7f89c7c8d88f873bfd2f8da066224aad1962b65efb7c89b3a41e53628cee9d0ff30ab64623e3ed262ae4623e55aaa630c25f99ab40ea819193f99a760ee5)))
(br 85
(k 8 5 13 0x12d1ea759f4968f743d073ecac43c94c1ce6544fb1eb0f9187dccc91c3d2622c4324db624c6d927257c888afd2f11f94a46123554b623070f5ac8a8c96230f2825ae5224b1f4b6460ea3d90c448ba7388b1c8fa4a24e5af9568839b673087bd4e63dc8c1a4e605471b2fa4be50f91a266a710e71270f0c6a72484b8c72b1ac73309110b682c7c87cac88c94278f925a2cf28d2222531f03a9ce57116e92b14795b7495a0a48c88cacf96ec7d2d30822cd43ee4612387c163e96cad3a1cc6722c4cc28c8e3e7d0f62591345cb44963e45849c953af9092a75f24484bc7c2889787a0a929f492a741ea4b2d91cacf2c5)
(br 70
(k 8 5 13 0x3e55115e72966610e61dc92a8818e463d53873cc4c3050973fdce26644606e7107afbfd16792622c89592b44e926710394b9c3dd058fbfc924147f9ea739254e135070f24b5293faa246d4ee70e659cc6ff30a244b9f212eff3e90520e8b578ff1fe931ee40e0a6144b1424e3e525257f92524c8f12692bfe6e26df21fc0bcf75f24a1fc92b08969d498c14c26520a896d8f71fe43cff3e9ec88b6c3e9266d817a4e5e06162c14185058fd7dfe6705b308750ce516da3e56116ff1257387398443a5e3e20a1f4b6db24cfe39e1f4321e73887b9d0e4053194cd566207412064c65297881a632991c1c28f6d47ce250cea18427f298396ce60fd07091c1c1dbdebb2f3187147c26cbc6133cac4a60e91a06e728220a319fc969d496cbc506ba49328771f41ce0a3198431849c7cb618e867595b6d5ec1)
(br 98
(k 8 5 11 0x494f34f0b2104f23ac288ef5f6e92b2067724a913ec7c47e56a705f9a892a3f2b20f039491f3e43e67e8fcae0a9d0599592b3c88fa06c13e88882ca8e5b2b5384b6474b03ca8e57054ebfc8f90f495359594e11160cac41e4a8791f999f29d7fa1c4ac7f88f9596c43d036e881ca4fabf6080b75522b743ba06829f4f25044bcc62d892a990f88cac21e19dd72ba99e55e12c39c144d65643cba7120643c4b656eb829e53a93)
(br 77
(k 8 5 12 0x22c75d4c60be43ea0c2b4175832d7cccc40cf7578752bc838f89d0c1af9fcaf838773dcfb256091c4656af7585b2fdf63718e47c3cba47ccb6862b41d6ad2765725a892d2766b0797a4c4b8970b1a19fe3627444ca64647c58c8d6608192ab48b2468ec0422e022c4569944ba464b2981b9c568ad12e9d538358ea48e0a9d3e83accc41cea19e0a7d588ad18e8320e8dacc599821fd1703107304fa30460c74ad888ad818b12069d29697b065b3343860ccc6585721c7f839f526ff)
(br 63
(k 8 5 12 0x3e60e7d91f81a042260e2530713740c9606e720e29cf60653aa052723035575d21f7252071f20e46d2581b9c738970ea82ba4c323568568cb43c963ab125a18e9bce47c8ad72cce2615af97d8828fb8ea0419566b1818e525a6eacc43d662043e65291569142055aa7072ac50643e0e93918754752525a92c144464b2925a8d8ad92ac43c9264942fd0523263054091f4dc6158b95ce4b49891f2be274123606573c7c8a375667b15d74880c0e3a222e996ac5b74320e5187fc063a2cc7fa4cfa57c889844a6472d11d12341ebe6320e87749f56335)
(k 8 5 14 0x4a501091b9c51c0e031d14629d0e94cb4488e9a28610f6f740475ba6ba0faf71eee9207018e83b88994c8e5ab10634b8e707e73c3cf602dcad82af4990743c8eb9ca711225c4bc44cb41e5e73ab50e4748790f95a4c47502a7097a4c24e5f1f017e22915f9114ba1d120b693184eaad05b4b92b39c47b6cf6123959037395e5b4985b11f75923879eca29daf8b31ea4892d24b2b75a743e52253ab4a296681b9c29c3d6068f4eb6c7394e1f31325b07206e756a1c4be8a1f4dd59925107206bfa0881d1e57334e8738be2232b30afc2f96d5a9394830a4ca710149844cad4f5f1ce3d8b349a5b291ce1d687c8cf627f231b6912966d8beeb43c9597e9394a766a71)))))))
(br 125
(br 124
(k 8 5 11 0x4ac274cf39d8c9fc0c32e5e29747c489d4bcff62a6b3324a2942766b03af829e7fb3ade5223c489273355c8c9a8c19292b496da1b55a18b472a23167f2f15197cd5ba14397adc9b136554b726e5f251222465e4bc4ce5e8952b765a2b44092611e3fc8c3fc7faf98d6e5b28a1e89156a1e7b1113325f294995603cb768e933f8ad11e97ca48727a2b65eab2223753d4388955d7d1a29cab13f6ea461bb2f94a24103254eafd8a0e27930440d5a123ab9dd03afa3c9895f1173343bfc276f6aa843cf4dda282ca2e672f5bc4c97a621261c56ecb948166536d4c416ecb94b768a126892742075f5bca4569ba2dac595c467a1572928b5107144a2c27b2981a766b0f)
(br 129
(k 8 5 12 0x11e07546a3c7f888588f27f8e825307af9fc56856a34ea8f91a4c20ead083c6c46dea61a3a6eb19488888941e52ad08b52cd48eac6be1dc79123123292cab44a4ca1966a3ac4893b0734ac51e03cbacc11820cb3d44ccebf1d063448a5568ada993d2b66f2987adc11ba1a349688945ade5247434a3b291ea87adc9c94394bf486444808a0ce5131d6e92921e23a710ce8b7ba266a06d8e86d3292424a911b5ee830ee43c6d9495746d12970da8e86147894a4a611b506b70dda0848c451d1119a9665a15188d3c2dcca4b46b18a1e367f58849c7449cd4a3a1e498898ebf49eadd3acf)
(br 149
(k 8 5 14 0x4c498aac4bccf318630da55e8acf91c1c11a27536cf91883a6ccf8d822662ff8ecb48da3a43d9e11a4f536a2b3e46294632462263a1d4878da6c20f5f9290f26b1b44a35fef511209accdff4928a2c5eb290b5b3e8a0e24eb3eaf23838a8bf42351ef587a4c758b11de521ba89a88496533f11351a1846ab4b1398a3073839d41630739a1c60a0e136c1316b2315079e844a8d35a898dfe27ab107fccd824fd621ba60dbd339c9640bfa898d62690fa43d464d85fa6d6329096bfd4a43c9e91aff7a87f96c9eafe3a891ba21e5fca54a794988d14ac513d878c72251a7ebd43a8ad948398a243d1ac73c9354743763b2f449c5564a49489799ac43c9ba0ce899a9c444892d74dd9492d2fc6d0224c6496e8ba2265a9758a6d9f11)
(k 7 5 11 0xc589a1e43e3a23496b147ebd42870f20e96ccce61259fd4e26718888891338cfe46ab24625b234c488a5b3f24658d242c6a24b3a9131139cc948995b3143bfc1335b8b72ad5f918b113a58a4dff49928ff50c1fe6d589234bcee65ade36267291832513a4b65255d0e262527116e11331294c696bfe3ae5))))
(br 83
(br 137
(k 7 5 12 0xb311f4b4f6db16627ab3609b67f1fe06916482c8e9221c7b88bfe56c5060a1c889ed3d0c121f412ccf643a25fe1fc896dbf4252b33d8f96d89ecfc96b04db3f8f9295fa07b9fa421b49127e968cdb71f252086917cb2d6e65098c7df21846923ef9828611b66710e6d96c25e611b63d96d0e1ecb794a95128d1110d2b723efd4892d4447c9cc368f68d11622df2b718e8fbf512ab)
(br 145
(k 8 5 14 0x4741827f3d96e738db7bc44445124458e3a6420f73d7cc3c1358fa067227481749614e432996810cb4089d3d9451222463c7c18db61ee3af78093d47c4f56e235b6f50897a8b7609d48f88d6dbde2209d40b2c3585b1fe7eb716e1c5ee2f8892dd3a27b113e5827b1961fc8d3d96e7508ec867a1a489222388dd4f512f9a891123ef97b95e37444bd4af6098e1f5f16e0db6d738ad234db7b83d63e7b0c5a5b9e021f24689d1cec19a9ec90ade1f290f623f43388e6315ee1131f809251599ecac3d96f1f13a9a84ecd656f587aaca29b607a6323e9b3288111f7cb041665640b14f65587c8699b9846da251a4fccb13f8fc3c40c840f6be444f59fb6d6f05)
(br 135
(k 8 5 13 0x13311b2b11e1fa690b308d9c944f6899592b3f422673358d92f11e8b26ac11eb1b0fd236723149a9346096df21b4304b6fd2368d44cae220c72b1eef92cd96ff23a2251a266894a66a4a462c6c809d3439084e9c48d11a40891888a51fb110f6b8cd6d2890f616c8d1ee232995b9c628e71ec628739eb2b9ac6cc657ca792fa8c448b1cf1b0891d68dc7e6a3162273a1911314112e78d98e66ab13d458dd1cf438d91b519330c12a73d99c7df2b7)
(br 127
(k 8 5 13 0x7f1468facc1fe3f4b18a26cd2244b58b3a49a41d5362cdfa898f8518a37ea263a28c710c6fd24296b143f5f2295128d0c5908cb16c2725b3db05476f1673f88cac36ce53189d304b34387293d0f93398d1a1fa674ba043991691095a1cb626d1f97b043a65a4b8294c72b0c69ed7d1a1d2a52da26220698f9833912e0e69b38ba4af8ea888731fc6098dce25e635292f4396e898eccc29428bd5121b4b3468c126a7b182a3a5836e62a3098d948da49d214198b051263738749fc7b1ce9e9fa811ea608c5112fd319d4909463f48d59c152f1b)
(k 7 5 12 0x8d0e6ab0e94493d60844a672b7e89d524e925e74a244493f4eb6e0223a892cc5193adb16607b439fcae0ae72229588fc4423512636dbdc9a8a88fcc618a9aaae5e18db623e893043063ea31cc4b98211f88db512122496ca44cfc90c7e86314c13992136d4705196448db518c139bf5cf1b)))))
(br 69
(br 137
(br 91
(k 8 5 13 0x10547441d5e2961f2918252a0c569e42455a1dd4a0eea541891294f3410d21a50621ead3cc948e879948695867a8088310f949e64a15b2515b61998b49d9824e929494928b441c9e4a4f6915696432903568696e93f3f880d849e8fd32b0494871a0b755e10ea50a5375d35d13a258a5ae9a4ae8c19e8c10e2dd94abc2b4599487915a898ec0e1edb2522ae0e4b455c1c52996ff1295285955c45221570711d3a9079492938ab45586eabe5262a94f32128e9e89ea46421dca515e65a4662274878e2ad26232d22593765220a7f252569b49e9039cb04297295693a91928ad0ad32a1c57d5a32dbb290d249aae66f9)
(k 8 5 12 0x17ead15a2b5b67b21e4a4f641d5e21ebf4e91d56a4c2790f3b92643c968c7889cc2fa4d5aab0489955a528c11e47c9331eca53cd1d26106a56d9fc1ee0e2acdb568af2026ea96be24c32a96a510f839b6af1073f97b5292f57d7d828d0bf2950e4a4790f28917e9783e479a0d1c95cbe0eaf07d5f92938a752624c2fb1c3d9332785f49a2556c50af3a833a750e419f22663da74405b643a9409f3b4466657aad22126b306723b034cdb6a52223e60e31e1e97aad12fd))
(br 129
(br 91
(k 8 5 14 0x1494f441cee0e27b07155838afc1e7b3b0ad4494b3787ca433c2bcd239d22759487fa0a837a93f809354166f1b0a5083ca54a834882b68f071d2a53cc8444a031d1d22950520ead13d48966524049e93f80a4636129528e750e0e910632955a7990826d06894063b410e98395a4b53d09156ba62251cad11e679d32d90a3b330f96092d0da4f5f2ad12946d4a83488f930436a6c26e72a507b0fe599488d8282d474ea04394a44278b33913d218da4731ab4f325)
(k 8 5 15 0x715f888afe667e9394f51d13d83ca61ec11115683bc3d4a910af21e9d388bf628792cc9d82887a255a2bc3fc1c414fe4ad3388cde8e9305960848cfc4d64a8d0e9b2a96362444dc44293259f89127aa3976575f0fd8d84f66b4992cec3f4ba3f6662766a122ad888af063889e51a314ad51d27298387926a9116615e570f13548a1e5f0f21655a7f3d8ad21e2b4be3f9ec3f50f47676a544b9c475fa2444a4f70f182113018e87b4761efd4e93f4451d2355a1297eabc949ce7f1122bdfa1ce893fc744a66f0f52b6c3f4f62433b24c2467a46c672249d9c5eafd2369b4e846a6d5a3e495a3a8903c98d127b27e3a50f1b52bfc3891a4a47cd3dfa17f1b3d4475fa484973d926714e92b2021eafd1eb2924a443751a790a1c74fe7ea254acf))
(br 135
(br 153
(k 7 5 10 0x2949d11ab3166234f22ace94487f966a534c448e95641c38cad9e26a874ec8f7fbd45689d399694c42b663736d83897e5e253350ad3189db5cae0ee719ecb1ba274e22758a0a5629e42fa26ba3e47e92b31e527cc1c4eb2e6225e8956a4c2b5ce09aad888894a465cc5f2b7)
(k 8 5 12 0x9d15a930fe4991ab30794744ecbd260f33d3e56e0e9909c59f430b724b539a8c521c8eadc65a22cf1313756e3a53131cee863046093b3dbfc2254acf59c6c0bf372747e8f693b981292f9ed273707b7e96e13afd8dc044bd261cc4ea0dce3062325a9b6c1ed4a112a50a544936221824d7a8ad7386785f52d740bd8a53dfa3042ae52719ac6d5e2ac3e460d667a5d2423dd5e7aa946e95d9ec4686056d7d5188aac0eeab889ba13d56c45f35339827a2494a1c4a452a24f64a50efd1ce678ff0f6e760a3566314fd18216652bf51331112ad0529072bca594b14f20ad228ba771fa4455a5f44d741cec53c860db60a56c95272b))
(br 141
(k 8 5 13 0x1c4cf55a2414ac53cc846d8db828cf36e22911820bf073a0abe8747558958af29f21a1aad9e031d0d9eab20d6e2cc15f47a1aac4d982cf242486824b0af55906b782c1c2dcaba3855cd66627f1109f97e57cad8a235367315e448c52c8e54da0e0a31490921b1a0c6785fa42c52c867cae6b338385b8f54e96433d3a3142766b33348998af95c1d3194a443197e2fdb6897eb9c4395a0d2a54184485f25cd2a52b4c616e52cd48093a9ac8441820e928952bf6c61d2cf15a5f93574c443050ef526a0fd7ac849d41cec4856e16efd2c843a766ae79982fe773305fa6e67511119d99f3507b44bf566ff)
(k 8 5 14 0x4988924e5705093569b7111fa3c8914dcdb14a22444ab4ce4788315af915ae95bccc7e82467a9b56818e5e610fd97a254b2b88897d4c608ad3d8f73189d3f5263f438b2d672b1820c6a524d121c4fd12588a6e5e47834cc51139c294f3215bcce3aff03cca5666284996679928931fe29686910a54d93d629e47f82ad5f2fa18fd598629e5275d25a1e496a253d6389ea6cc5908e9286911d29eb1c949434887b2ac94a958f3f1434dc86bb112227f8ad17ec549873a1c9320a39e527959c96560910637f96e79b889134d24678c79d8911969b31eaa32c95b9c9aceed297ca462832d2d262dc9165be40fda3aac27adc4e99e274d2e732d2224c39d4ab70c655b14f321129a493b9e8793e426a6edce53490f2e925e8952848a1c44a4ce756852b9c90a0d6e1ce9112262d648729e46bd411c4997d5a7155c466707)))))
(br 62
(br 146
(br 60
(k 7 5 11 0x2b9fc2ba341dd363f8f715f1325707a3a4c81a0240ca39c43f8b234a6d2605795d1ce7226405ff3946cec2daeb07715e5669628eb46c1426c6b1371b609110af95ca448d46c50ef0549897b6c19d8a1364be56f72061c60f2336e535d0fe40e863149b7fc6d4a6308dcee4621ec71472da1f2b4689ed049484985b1154723a0b1c838f75286944d0f21f0791cad8aab)
(k 8 5 13 0x11118a2c50f4709d3898a20eaf21d368108162c144d89d9a882a04c162a0c8d162ab05fb142fd469b4e81233fe0a6736a6d62690ce4d98a488a333c58aac26e0689cec4688162c148d86326c33d36839a91aff2c818646c53943d9369d11b3680b641bfcce6d4dac4d3391b60b616cbf2b4989716c8d12625e57238187524c959033db14a789333e568d518a520e2b85773a346285b17e560b62fc1e8e935789317e7b1267f1238990f958710fe5783a3566294931037ba1d362366d11139cda9b06d2225b4d89d2ac33e06a39038dd6e6a59588738b13d831cd5565948ca4206911b56247481a7443d3af538833ebab1061589dcfe20ab11ee4cdfe3fce781a94eb0fe4fdce2c431a95ff23063589d62054a67a0c81a020e2814ea5d36e9))
(br 153
(br 127
(k 7 5 12 0x19e9d0ceb10474d8a3319574459e4451a7911b589456293b2ba7533cb3275fa2c448e76c123e9d13a19f5b88c6e6a33c67a7433ac4d213d88a34446a24858a446e2630a54db3cf34926a4d46958a422269d7e89b1031271f4da767a234691673d14a33a369b8088ea94912464e88ea6cf2c17ace41635d889010ce8da0eb19a820cceb12428ea7536e9)
(br 131
(k 7 5 11 0x11b1fb212461574558c4480867a77115893b48d3a8dcd433d4a33d3a0da9b58867a742233536ac692690c655a424f62248d210939ec46927914558855d1e424046eac66ae90f5a799681a5e11ab307f9aac5ce18d3f1115fa1f2b1eac7559112aac51823153b35123246b360839d8b453cd741c53a4d4b3608529fc47aacf3474984d6cf491264889365cac4d6467ac0d9f29)
(k 8 5 12 0x13d24209d99d62afd75d2305fb1f0aeba4aec6e8616294c6e6a3046d89ac7e571b7e8489417ac7e02e711a59cb328f2b09da4b6dfb1309ba3f419184dc8d0217c47bd68e0b188c8d1d17f296d89aa869717c7f2fdce25c7493a8111e09b41d3ce733ac40ea9ec451f2cb050e1c450cf228f43278930f26395c741821e6ab598ec7d9f0319e4e9629584054a7f0f50f59198cab88a34f219ebf18ac70793190e4f41e63af567c0c5299f2b9c873c0489afc46dce2c4cf32dbb2b9491d1fdd30f)))
(br 167
(br 148
(k 7 5 10 0x27a33dfa4f6461fb1f1fa7573872c6c38b6def111358f8db8d92373c04b1a3628e7546e8605798cee7515767918b12ad8e1fb1b1eb3f236cf1d69db9ca29ea46e7b2359c1c8d90659818cee2759735918242af4f646c50f618d2335558e9057578633bcd459922fd6d84ae22c503dc05b6fd0c54e891c1d5e60cd5cf0f)
(k 8 5 14 0x6e95f4ee931f2b287ce41d26b6d93d18aff8dc0483907558525d70718a9ac3c3f53da08e99ac0dce4d4c518a2b7039ad743498a9acf44e859a0e830d29740bf5ff2118a488fd10e46e773d1064ad03579d49d92b4ee6ab11ba818af4d656c513d878876293b13b8f9bb35588b155ce4b231436936b13489ecec9e98c3fcc66ea94f223e3d556b174c4418c369014dac4d2276f521f4319f0121eab3c89d9fe631969b09d4da8c80a1f4374c7440e7a48446c46be4453d62a6a2bf0133c36936b119e0da9b58d24d227711063a198a33e02a51017a91a41d0162aacf20b188d14878afbfd371d0dd8091d58cd5d323))
(br 60
(k 7 5 11 0x5995ccf26c8f8634d831b3d398e887cf652c120e82b1440e3e3a6724064621e6321e5725c47eba5b652809fe86256cf0c70318e18e07014d821f299598d8aa52024047ad1e5243d11304c6828b357ca8a7a39487caebf11415fe415b61fc3387a99c33c0d471f20282a7b1b0f59590527b2981c3d9e8d1019192143e3a404f546889a94469ef0725683a4243d219ec8d8aab)
(k 8 5 14 0x21e24e067e92b1fadb6e8abc1c4da8626d4703206738e739bf692c11623167e20b3f978fd11a62c149fcbe262041d4ab839c4b11bac590890cf5350c54e89d48963058f888bd44858b3d4d6462ba4858b3d0b32c6cfa18b1396db054d42bc7f99ecb4e8cb19eaf1ed223fce71fc678ea7360bf6361ecc1103889113f656dd051a063e4163701182f59c8ab08dcf536b1949642753619c61059889033096c415111fe8fc0cb69b246838ce33c189dc43c1cc27f5888e89350c39493a2c8c932923a475ea0ea5b4da74e2e9)))))
(br 153
(br 91
(k 8 5 12 0x44c94c6c44e72812524fc52c7dcf0109d518569e4c6195231275b16283a98652b456ba67eff10e4a4e946c48d4a7931821c48aae5b591ba4b53155ba496ca67f0710115a24d11a9ce43a95ae97f88dcb511484589a48f92148e622c4d2e983b944462623b1f27e22428cca7f8fb9e0223c8706343819582a5065529acff1f0c114a6b3fb9c3f95a28d831187b6c4f49ec95fe245591418fcc61e32c4e888a25573f09d157258fb6e261ad290c68725a25a899f922ab1fe9d83be4296021d2b1b08919e48eb0428d023a88f1d6413ca743acc19cac67a3e51f1f28712990ac43c91f43d0e3a5269d83840c4d1f11f31a5337096c4e3ea50f243a751208a754a43a4ea2da599492c295ca104a53c98c4483a4b689ced292fa4c144f248c917488d20eb194a3d5a0cf20b042451d3293d19e9498d2183ac50703)
(br 85
(k 7 5 9 0x1fb1f044c7e362fc8912274c8602e70f94986ea4af94685291144be58a36d393e49585f6da25fb1318a4d5293a4e239c9307cc7e62c54e89d222ad1461c58e8d0f98f94ac53c89718d130989cdce56433e3f6d88cae370f16d49a8a2dadd9687121c31c92cace279468f925a90892c7df27962894c8427512f97e9230e26713a589a443a9474838cae361cc714ea466b07)
(br 67
(k 8 5 13 0x43c21efd20662ff1eb111357a90f8eda43d4fe2223f4687ac6e1e2cce49aca424e8af91fa4887acd65216d2d145394a5cb4fe4d1034468a7a8f54066a23eff4a65a8d12b8f865a88ff40d29969358dbf51240c98982fd1078f89347e632d7ca9492a1e43c40dd24d7a874cb60e4743fdea8eba42c91d1665241dd26d3fac4a990181a7220335949820e6ff0ff9e8ff89c0c1cf1b87b6d122448394144cc5f247c6b147819039a9b68911398be45610f9a896a25ff2b01cdff318fbe58a9d)
(br 103
(k 7 5 11 0x3d441ac444a941d25f4d52659843d036e8f293529c43d4dd103888dd1baf59a9643fdea3d67e72ba56237487cc48e9bb290ff43d119a85141dba8920e4e60679529fc20a6240c929ea2b892acc3cbd4ff0f1355983c9fd270752a347c8f92047c902934e8609fd391a4968dd81a254afd)
(br 73
(k 8 5 13 0x7cb754a8913d8883cc7606304529e61e13d59be4e9838a51966a7f2063e5662255a11123a2444e7e3d525638f5119e54a8d0817c8a51313899d12fd08d898fd1c60e22441dba4504ec1e8f3520efd2f889a2483bf57e074a86ad58c0c3068e40ebf131622cd83073f87cd0c919231627a9febe1042b64b3b9fc0c98880ced1a4952b9a844b05fb0f27e9782cd82715f86ec3cfd21e44cd4638a59ac8c9f8b35fd1eda4d4fd4ec1c7f291b60fe414682dbe5fa1139497c9484c657077cbf53a3a55a75047838ad1077c8f2a57f8b11fe1d86758982f51622c9d2ad182295f23c90f748a51823cacdff073f881d7c4be0f291823c90f24307949fc40c44c3d82fd11241ca560cd57e63)
(br 127
(k 8 5 12 0xc50ce3f498ce4449a54647a345191a36c7a9b73952889a3ae9589fc5698a28c968ad3f6723f5f27f528ad20e59ba56244c972b498a0654d037ca8c1c52e3facd1a10652b144c5fa4e54a23689ba5627f2229f901296f52a7319c9311a4b37ca34a33b18a304ad4451a234d240dd212560a349d7c9d49891d5995a4c52f1f27926ac126ab31122733d5663ead4687c83b3c99c3c92d4bdf29712d7c8f216db67f2021fd1b449257ccd54a63)
(k 7 5 10 0xb15fc0c488ad2c62281c3c2363e1d4102c17e91a9787a8c3887cc3c1d4f2ad46a3c3191140911518748656096c6e8e52dc0c7492981bd56210144896cc5f243cb71f25a80a4a49463ca4e30309728e6b27f2925b1f81bd54a7f0a562847d8235acd1a21e4ae3ead2c4c6102fd0899aa3e40cce8d5186317eb1235062831f14324606ad103569252c90f1230374ac440c80af33b44a94fee7)))))))
(br 124
(k 7 5 10 0xb731441c2ae0e411a4f22224160849c1d0320f1f0e2329318390726db54a8d12e5b8b7a59212fc5ba1c91c1e3e20e4120e40e3ea560cb42ad2205b409a58a2442ae2624606771268fa5a24e2627e9181c1d6e9d)
(br 116
(k 6 5 8 0x3dd030b333d2d7a83bc74da7f0ee3d472c764667adc4ad564ac87bd52640434a430f12348c0c48e1f4f1b64a494bad2381bd56e9d)
(br 148
(k 7 5 11 0x83cc53d14a3c8ab22681a4d3a44c49c0d5a2949d9a9c46d8f58e95a206b1162b6cf481ab6864f66a126ad2c8db2b4f27f1ce5986387183d7457c3d63aad4a10759d1440e3e40d464126a47e06a528641ce78f9e5828d0329070f5896b0d29d14aad3c9ca13af54d43189d9aa444e8870da83589a44e95a514b241cad20e41e7b6b8f9e606b7)
(k 8 5 15 0x296066091b1eb0336c98d4489956c52627aa344ea363d5b6246063cade0a36c2dac3030e52d96224cf27f0b60b7035891f414afa77033cade3a2351308d7bc0c8f92b81824456a963f030f215a1746e5b07f56a56b34083725d630faf98c6d8f7af895a4c489b6b787860a3458a56931022447981adcaf0511d828c78088d4ae1e2dd2258aac878922dcc17a88d95b3e463051d1623c8599a9fc1a54a2cc2763f20a94f247d828d0f5818b12766a46887234833490530481946a53caddff39))))))))))))
(br 76
(br 122
(br 109
(br 126
(k 8 5 10 0x1d452a2d2d11e2748f4b8ff14a75d3d073b1697f9064788f4589d164eb3728e4ac44a95ff190c39a8af17f334edce484a725a831cc9aa2429e420dea798ccc29b4f2254e53d47187355353141cf5ff1b0ea5390120d1a29c835184399421ccabf13a3f880ced467d0ca51a0d4a20c47947292661474f3e933478c44790673758a32029d8733e9294ed06432532d598a3d152b4cc418ab1bcdb29047aac8b9488b14e478ff47b4cd51317)
(br 140
(k 8 5 11 0x1711438b87d11e578fe8da3cd49d89f9b5219194528c53986519f459879618592a8999acda8d8bc04518b19a8578f3452025f90157954fa1ec3f87fa3a3c8fa8d1a1377594591c855a2fd2d112a323e1ee523ac23ecb2390ab4db0311a1168d9a91b1c48dcb642294529f48d3f95314eb68930bf8dacf1a6112e1cc8e539d456916893688d08d8d88d9d65b318f82b26d9fa341566a1542acd51a26f4b1399dd8ca28b346cfd1b36d3602ff)
(br 154
(k 8 5 12 0x5f51a247d12257642710da514879dafa8d2c6999439f818d5e24aa19f418e866fafa7f237bc24469332633b4e88325a224da9713d419fc8d1310917b92b99da49dd653a718dbfc418559e8893686d12c48891a455f3d0daa33e817c2be0249ae901246af2a9f42fd4a6d3f87d11f5f9b4154faaf0b225c8310675a3c359071b9d875a427d2c28f1d68392921245169d388a7c9435afb1f09138c6d1b0314625229d466520222e9a89368af2066d2524b1fea33e88dcb44e9bc3988357d2227e7b57e42244fa274c32669088b81ca4db7f2ce5792b495fe2cf293e8bf40cdb693885f9b4948af808bf5888911301ae9f4fe0b340eca425124b63e5146d80e451b17)
(k 8 5 10 0x11f1018f93729b018bcc42a90559c944b5254062f71166988f7cc81c4b28f1fc98ccc9fa63018b8ab0deb313944a9c539c63e6d2424855d7b9212463608375a755d848eb4844963e909b60613f91a444fe526d2aaaec843e89125290ab4479b607698b84963e4789137c144962f710de45e024151226255c5d1e6d46851c149f94b1f0ae9f43193f419d613232525764651e0aeb12d3683eabe0b03112b8889ae8af468404faa536c5cff43))))
(br 89
(br 145
(k 8 5 13 0x3a49d11b451624913a46a8caf9294e494d8d9e203397f905136799f90312e37a7f053a481905839e64a4144163e792f8e9131b0a5b171332672d43e2f5f21e276a7d663e94caf326d08bccc9fa373d7f8379071d20a1ed972b0fb3d818339469e9f4af8379f55f36c05375d27a1f47b0f6e907d4b89ca9d3aa37f8830c6972be0e2be7b0fab18790f0da651468d0cb998cb27562275467d16345b089d10341cdae929e8f91f7fa8e5b3512d3d8da19cfa16481ab6321969593ba787d9ec0c4e8834c6669ebfdc21fe7d09e9253b3ec053721)
(br 139
(k 8 5 15 0x7ea428706b4592d3f4a5cd4f60ce6d1c24d01865b2135a2c579c27d0eb8f8eba3a1e4a1ed0521e7fa8c4cdfe87a1d4e6520243c40696cf21eff36857b847f8afa3c947fa3301909e4878438cf36d2e8e14b96a8e6a8d0ae319163d867a2c51652871c31b928fd025a2cda9b16602bf17e6787d19e4cca78797e279a894bf47919e5fcd47e88e40dc321528a310e7b2031b23a9888db8643337fa0c414a1c94fa1ec328f63eac66a505254041850646d164b50157afc18606126667593587ac4879d7052c90f21e79116bf2d295a5a3ae6305368e10f6116fdadd3d470fdbfbac22cfd33ccc24b411c27b81d0c708f21646a206e125afd30c6e426f)
(br 127
(br 144
(k 7 5 11 0x4b430c6c53a4a4592556853d3c9ac953a8090131c648d80d2873c8e6b126b3d9288b46e029b12595892cae3220c51a5c9e86f12e4ecf65f05f9da0d3b5781925061a3d7458cb4135063792e9d0fa0de9d98cf636e107b22cde46d2e4cc3dc6d7e5053312f1b5395925a45ccc22eb208ba7936a654e7b1b27a4c66618410cc2a3c9ced06fd)
(k 8 5 11 0x43c1b50f1921e2b26d8eccc9985886da3c641b52ee1bcc6c43caa47c41c65c24f40bf598fa0dfa1e42267ae127a474acc7d06fdae8519fb1b0fd41841bf4bf1f25b1911a8cc94b247c9c9371d2321be5acb11a8cc94db031467093d7e93d0dee112e194a79ebf6ba2746599420b2543a344e90543c7ea1f1bad94543e4a43d966f2c896b3c8d86f32dc229d1a6108d4ba8c4951a28b318fc1417ca2c9632e936cac53ce98ca1e23b4723b3d0e14f4be4f64b1f81851a0f250e14e9079da7b1f0e657e4a3052d51c766632d072328d06d659bc1d32d31a0e970cb9ec3e5627afd13a590b27d14687c94ac9d3332661d27b37a1e3a53d4bcae3735))
(k 8 5 13 0x5f8fa4241b848391b8f9338789a89acfe3f0708ccfe030326a80c3c9640c46e670f40481836a6cfd83ca54a1c22fe333f26b07041bf5d71f14332e3b0f49cec4d91d29450e0eeb8f91f2361e266fd13b7e94199c7d0f908a1c1426e4b07053a1dfa46c3e56e72129586f1359da0c125071f0a3a0e77210de5649fa748e23f2d27b4746851a7a5f7eca45f89d28c5f9b48e1ec498933dd7c9e8791b6426f08b9a9331b4decb146837093b20c106a32fc7dfb1d8189b11b2b25626c99cd64a4cc9b90ca60e1fb3b26623e9dd6d337ec761ecf))))
(br 69
(br 139
(k 7 5 11 0xa1ab44794330d5a6d12930d5a8728608360a6220ed2e1a3c1443d563181c557471c2838d8cf3fc67b233581840d3b350c670bfc232a99b55a7999afc9a830d074729452b8414a8361cd63617f350bf4eb3c38632a5818ff1ff3f23226f7f4d898b8506a52060fe5326e3393dfacf08f3693a2fcadb3dfb07999372fc6d11e4388f5fa742fe0f47020dc303679bc3c8e14d8369352956a968721)
(k 8 5 11 0x25c5fbf41568db860af713d8ea3230cadcec276834e9438eb3dc20e2f70837ba74196714e9538da7b1d9ac3c53e5220d9e2fc133aaa74e3350832c8e2fda3933505cf0720223a6d405360d680a0c478c34188f17e37a0c9afd106e10de266c332c37a0c9e1269accd7e714e9531968dd1c5f9594bccc618c39bc655aff136252a525319568ad28641c74c655abf15e414a1c84de44d1d2615a5f1359b9fc829359ba3c4151256c3d8646438a1e14a839dc845353d9a87113b3520efd908bf8cca490889528cb10e5f9b453eb6fd4ec759e1d2891412431b38a745a54f4f636274590834f52f1b90b8413acf90c6413d8dd6cd643867cf48e95ba7ccd7e52bf5ff03))
(br 55
(k 7 5 10 0x4999ebf10e24d7efd105486b6e119e758e951e463fcabb3d7e8f2243842f887cd5c29d0c63fca467c04fa1c27fa471b4da94386b624252b848fc65fe112529362e29a9089b485eee10e12f84d4da9646ad)
(k 8 5 13 0x1c2f710e9b1269482fbdd193f51247d36a314a4988d9f4fe574486b2717088eb848ea4611e57499c470a8c91a86adb0957494498ff5d23250cfead8f8e114a8714a29523618e9499fc8f25a15b90c8ceaff4d9e480887287051ef35478ff0fe80a25468d0fd2b221dfa2431d70a74fa1fa4b0fe4de76a34491d274499c424e3b4320a46449c753ae1071384fa2db092333c1c3233fc9667a743f9faa324612dfe48cff51a242ba7b9196124282d15197fab63e3dd01047bfc47b3e425849dd644959e70c85ee9d1ee4b433cff9dbdd12a39aa5c8090123e7e125474e33526dee2744da6a9bca42949ba9c050e1fb011ee25c48a3d3a710e23de9b2527ea1843c7d4a3dd2623cadd5c51c066b1d678870c63fa8ca58b896c94751210934ece6b645d212731f9bbf51908dd651924a8711e714ecd5febf)))))
(br 86
(br 129
(br 140
(k 8 5 13 0x294cb266849334a5f61f31737c4c7091f7f837ccd29246e90de9bb6dca41ce154c1847f4ae46af1378bc7e434521245c91ca4fa14a6dcec53db723bec9431c7b838a514b177591f1972922674ccc8bc1dca3864236c5f86f92a94e17ccb426f17b89f24243d9bc45a261f7137088bc4c898fec752dc4f9276246e16589d0df138bc868e94d341bc37d1e2612e1b566a68b19fafccb22e94c4ee31d29a26d022c5130819bd35c222747113449f4638c73e914154de2bd66197459fb965209b5986f18c229fcf6818e9137c87d16b4d16b3f18e9f9144d87f0fe7b8e8b5137a69bdc281059d3dc2a6c841bcfe89be5fe2cabdccc1bcf670ad48f9d251c4dcee6e7f3e40f93f8f6e165c86473d)
(br 112
(k 8 5 12 0x11d23af70f982a1e1b4cb8ecac9689187b359454b66e5f0da3e646cb8295307b35c8def1f08f439390ff2d7f92d16636ac52650499cb49ca5b1725acb29a4e51da3a4cdf130a2bfca0cde3e4b48ead496859ccc99a724d8b91da39be263e4a39538fde4184de51cab9865645cf98f9c6435510237a720be65bfc504df138da3e27e7f9688f8de818e81173959966421bc96c7c7d92115f2cbfcdf137c8f72bcfb2c261cdc4b896b9499922f98fb2c57a6f3b1799cc86473d)
(br 161
(k 8 5 11 0x4dc2c8e24f61e810949c6267492992a944888e4a459388af10f439257b9c4ca21cf70da729fd2e1f68fa1c8f88b23a6d379fe8e9303fafca0a5ae90f73d8da3a2826f1264086d3fafc474da40c148e8e5379033d92b9c828f941445c4d1226f214d9451f329474a3a3a1d4b594c4c47502528b347cdf2138882a433726e87133898b3579bec20875fc7c90a26599f26f0379c4fe1c62618642a592c5c2bc6f899139e8f91ee4a4b49683e9be524b472ca63f55113949171ef293e8e710ebf0f6792429752c94e2db)
(k 8 5 12 0x11f2a7210f98f92147d26474f948647613a43587d23d6254c59ac41fa52a5438b31ef235a87c8b372bfc94a942bcc7233cc947ca3a49883b1c9315e6391cf43a45fe5b21998b31227bbe63e3e67a244a523e2e1b5213e47c9627bc94e90f9319673d919bca292b28b1f8281ff13a2b965a5ac3dc971eef93abfc9f8b37c835965ef2323e3952e7cb6e4a20e1ad66495392696443be67a8d11d45df61adce47d4a19c6d4984164a6193c729d6af1f2369268f9192b2946d12582c5c598813e67a197613a4db233790503eb6e4636dcb251f33d4691f2127da3e714dc8bc1496a3a47449997058fd848b88ed76461b4a527e53cc8cb54b175f88182c947c9ce9d8818e8e50e592914a093b82cde473d1ce1ca9ec8e9a4b5054a5239bba4ff51))))
(br 109
(k 7 5 11 0xa08ab395271304f3d8b337863339131e5f212547df3051f3131233d82a9133a94144e7a1c6a3317cc3d5e2630f12247dcb0573a34127379791f90890cb43d95349b9c4ee4a2368173cf48d89390c7dfe4f449487d2c33c7d4a4ccff25244e7b0f2db1f2aa4c9092b4a53d87abdf319)
(br 124
(br 101
(k 8 5 12 0x9b20e466274722618c8c9e502263193dcaba66554e71337cbc43dc220e44cfb8ccfc89a0f1f23e41d2f3b2264d9318ccbd0e0df3126dee9304acdf19498d64b63e7b8369166b13146bdc849e4ea1b43fa5a8d4482ce3e87843cd7312ce264dd7c4688b37b849091622c6f3f9214fd2d988b30c67f2621be264db1c49c3cab199ebfc2f887b84da1ec233294f6264a48ccf6426f278b320a57e27532c69687f9ebfc3f87b1fcaa0c73d489bcd61c41d613611669ec64f323)
(br 73
(k 8 5 12 0x23f091d69b23ee123e41c3fc3e7a3fc45a3f072530f30c87843ea72b8f91f43cdf6d3888cc1c9793d7fa1214b1983bec8c92121a1250e3e9713d958ff425f66f92a1c465fe0f6b6d4d3d8790912938c3c4b5fe2af2b3fe4b197dafc9186d8f92b48d09929232466f4d90f48c968e592cace2f70fb1bd0e3dd7e1bcfe1f647e626d1d44893b2acf43688f7baac598abcf68223c59d5d1fa38f747e466f0719287d9b512243253a95d242910ea7f9eafdc2297294f44bdca2ce7ab29bc28e8ba594a1d53d7089fa7b577dafe3313)
(k 7 5 11 0x2435322e52bac8b9fea98ff56e9611270d565f3309b63c8c8495311b1318e3f9511fcbe1bd372398c1448c91c5cb3709170f2b3a192f0ea3f87570c4ea60aa4fe837946c94898c71fe461fc3fe6627646a744e623fc275671370cf443c87966eb052c85298cc4e2e5452104d829ee0e23598d2e2cc9ed443ae969ec64f27b09b40a1247c46cc446cf61e21eb327b19899be46af)))
(br 139
(k 8 5 13 0x44c3f8f6531fe263059198c4c5fe0c30931898c16464247113ae189a045a81564b1319cde1bd361333792c7094389d4c8d43acc82902162891030f99872a2447c87829079986d2fc9788983a1ef629d223971e8131899afc4657e87a948788143e666f59872a6cb0acc378feb191b9c728a509b82bac838bf87a3743319073988120e1ee1ebf20f2128e51e430559826e4a8120f2109b1be624856672c16464a5092623c9fc4ee9684a53192624a672396468d1165988d829be26af)
(br 114
(k 8 5 12 0x4fc96a82504fa286b328224ec32ba2c7c1fcf24be664cc9289e37092364bc938fbdc2ab3f8c89fa5f1949bec8f81fd26cb3e899c64ab13d3a63293979094b41fd973d063a1c6c65a7a266cb97c64206664bcb149c95cf07133708a2c1431a5b3325a99ace3e4f49eacc2cdc3339282cc6d58c949080da5fb0cae3ee149bfc16a5f26cff8285798c24e5a9092d659fe0e7481adc33d057cbce30914d2cc1fdceb14d93d126f72c6a30792825c9365bec9792f3c89e98d5e11b9ec96ce32e43078cc8c4f6321ec51d3bb09b4908819d85f24cf5c24cc828449b51ee1558919fca693d29b2590a5a8293d91b8497a47193785f232829bc8c91f49cec2aafb41e3211a89708838df1949cbc2d4be498933fc8d960f74152f37a4c1253793e864f5098cc8d5f13)
(br 99
(k 7 5 11 0x10f2ac74913989570520e3ad1343cbc42536899199084dace56ff1369595641c7bc2446c14f72311f82884bdc8cc4e5e5749b0719f8f229a96956e2515319094b8f81950f3f26217c651e67e8106198c867b197f9053ed13212ff0ff3788d3dcac7fcfc58925204f35d28653d078cc8646cb)
(br 89
(k 8 5 13 0x11b0532c20abf89a0e44c65a0b0743e7693143a2a0a32ca2849a1d971f08d1e50575858a531999c960e5749ea669d8e28187b9c42493898792268d87c8c2c6328da263844489b58a4e6622c971c291b9cb08e12fb2e7aff0abb862683846c4c46892cfe530712682c3e7617c3691acb1964f48d92c1c46a330f73832dc31319657c1c5453d1971f8382c3253ca268d87d76460db1941c8e8b18c8e199892a6ce19eb9c2375920a46e7ae12f91d28a8dc16b71f21e41492858984de6d708872c458c7e32cb7fcac8788cc1c4661f3b4988cc1d0f91837c7c52aa69e88727a388b59719131438278df1b0de9d3d84b6268f9ec0ca379849d89d5d260f6b12369ba1c4591bab91b8f84925a612268da2e7a6f65b85ff21)
(k 6 5 10 0x10f41c87a0e7105fc95fe4961e24abf1bc92c3c27a7b5fbfe26e120e274bf2773d7fc6425f0f41c94c4d26af20a267079790f41cf74984e8d7310dee13dc53e620de7b70cf5fecb))))))))
(br 140
(br 62
(br 129
(br 158
(k 8 5 12 0x12e1467b67b9416697499135fa241ed261361acdf2544dca13a6b23ea313f73abd031d28e269473959e1542a8f6b31672120ee5498c72bc2bd36e711e67847d3c51b1cf6e140cec49537b4a0e3841ed07afa5c3f9f747498a30934393ae515eb36788d26f752429d61cd49b9d24869a31c589ec51a26521fc24d82baa8c21f7b9293fa7abe6adb29e808e733c4d8fe5792851b94578f21e47b210a31ca79348479e4a349e0cca205330790be3d518e54ecdc9f8af2574859b94599b6490bea314f418a359b1c23cafa7c84f72324a1fdb6083234f7750833d99e3d22620ccf48c7b1b1e5463853a12e3c91a6914641cdd130f24d89d3dc9566ff)
(br 154
(k 7 5 13 0xaf15f59878369832aac460a8c2a92657b6c2be421ad6224c4b8de4995e7b6d90c578b1a4f0761808e13040fe60a0d633ba3d344956228c58cfe031d0b3588419ac09e971a9b4919d62be9736d4e425191f146b3126479299291f9b9b57e9d)
(k 8 5 12 0x1251b607b6dc064ae522633d462fc91ca4409218ba4648e677d92a749d899c844ea034faa95520e9d26effac8cf22652fd0e127e4995566305292521267913a6fa3c4c758b123f01a885f8ff23b3c2abad3a2c458c05139fdc4da0df132fc4991f272ff3da8c9991375892afd139fdc50224aa30b3a38892ccdf1372c7424c46abe8a4fd864fe36274a331c5791b51b6e8e1acdb3fc6dc5c9b93716391c9486516272924636e6e28c4a526fb89d1cda15424caac71179b9b436e7e2966e24ca59dc04638fb0a7ac6d3373687d87f9b9b54b47b8892a021f713a3c749b90906f9bb6cf60ae551c68eff1b622e51cdd5926edbbd93b26e89808e1a3dc5022bca7a5c4e4f71711753e772315e13b3b13a7b0f26941986274af8bd1e434d)))
(br 115
(k 8 5 12 0x101063519fa80dd4555fb212762353d83a1e75a464cc4ea466d0b199a465519e5fa062e17e7b1630f126fd95891c048b9539282fe8753276a37ea743fd0791cf642b325e8b93d9191746c40547238488124b2f12f99a4b2115e498af1ec238fe4dd66473d83b941e880b968a404aac94588bfbea5345b6828e7628e3684d1c1b67e2469790c069a29e3d236a2964a3a8a8d7e81ce8e21853cbcdefd121b189288953d36369fbfc9d91b27e811ec3e7adb)
(br 87
(k 7 5 9 0x54c47a031313a6b226bf1139c8796784ec847925643ea6bf8b93520f1313d83c8646b30bed162e27491c06124bc18e424853d35c8e0ee511a0fe8d8b917063919fc8fbae124051f26a8d0b31666fa7cf61e51c87cf5fadb)
(br 73
(k 7 5 11 0x246979fb1324707146a8852a7b2589bfc9184bc8dfe0e1a3c4e7a41c99afc379e59eb325e28c60c7523146aacbdf64d4a29e60ee50be4a42ab3d7e272bf4e9391fe5728f213c8ff41cfd4b851897cfe670f14658e7aff27b0763879182893fc74a267fcf5b64fc33e470772cec8393f8790f28e1243d454847fd4c4fc9d5f86f3cb3c99cf56648dca0f3453947fcf5b71f)
(k 8 5 12 0x8b8bf9ac1c33e668bc3c809c24d89d92a7a2369b9a8abcf49ea6e42ff0da12e6d9f8a53c84b9b60e28c9091351a95fa20c41c5dfec727e405fe0f48087fda57f6d9a8918f67a295213adfadb27e4f62649474cd433c7f91cf60ee5123af93d998fd0f2519b52ea385f9b48d1469d0cf87851c8dff1d19e83890c6dff3d59841cbc9ec8dca20217e6db6cd47fcf5b64847589acee429d0d65fa8c9d917838814bc8d7584b962ff41c17d397fa0f3591b1ca28b5a3643ceb48cab35b68ff9eb6c9b1f)))))
(br 129
(br 158
(br 50
(k 8 5 14 0x4d12351d1eaf09a871714a5fa4d51ab30a37c845946f94683f4b516a89e14b272ca4618a3cfdb73516a678b5228cf7e91b10e6aff0c7a79539a93546c8f02690ff089965fa4708b4b53530a35662cc43b047fa2c794d8b516afd16619eb5459644687a25c8b5acd4e534d64909477c89196ac720433d6a8b2687fa0d1306b65a26f946b843795e0c6a3228b51173520451d9e16b950e28e43cd7350f2e50864fe8e5cc32eaf477287919689b849b408f5671d)
(k 7 5 11 0x1829b2466da3c40d5c6d90218f234751e7b276618871a51e3949db9eae48c1ad45598aa8d3d96428c9a826b3f7f92191a0cd2b5268599a4123379656a554eba423e97136bf519570f6875147f9023fcd2fd5a9130fedb13526aff438de1ad2eb322636ee221c91acdf29add51a11ab322c48d0222d339a95451b843783da044fd0fbacd4aa44c39c6f80a26b316a8b23c753a89))
(br 142
(k 8 5 12 0x2944393b35276184cb9fa468126a4fd3648d1e6d22627e8f29463a8c8a25b3506f2aa0494946e51254054a1966d22e8175a6c252e5369628f438b15647ebfc0f26d58c943694613f439b562cb22ea39475888b9be5313599941024d5188111fa9afdfe26b7513f36ac49a9459d84d62f859988f9f89fb3cb0ceeaebf8092308736ac59627f011020f67f37a94ff116378459bd021fc529bdcb4789a24659019a9021668b4d8e5145a38ff409be261fe89067cfd3a80cd489a057e71)
(br 78
(k 8 5 12 0x39d57116830aa155168f166478468ab351262350e34d66ae59087368b3348591cb2384875c252d2aba44b4a5386ea4252d0d222e12477487ea3c4094a23e2e8710296b0cff8992d4d4aa8ff9a9a419d0640a94535fe9ac257e4247c94afd12384ba422cf614b4d7fc4cde891c252823cda7b117a6a3effbf87fb2ea64b48db3c8b8a5809b4f220e3fd9e3feb28b25a2ceaaa68f933d4d29b841a892d5506a52783e4fba3a3c36a4c37834d1d1e424af15e6f3dc5c26e6fa6bfe2639494b9c9684850347a6bfc2b26d4869b237484086f45b9c5287ea2c9e23c52a0eae42656cf212738f99da4c849378fbfd7e71)
(br 126
(k 7 5 10 0x9b10e478814d8b516a8f3dc5ca2a5226c41e8b17269640daa5b296a17f2b03d99e8b90ad49a1ff591335a9a6aa7106951422f45808ff899466dc284b5fec8a0c99c4df2891434b5b62d496964f925b21348db16a6dca49b9375abfc5a833d6a8b2c8ff4ce4269ac8acacb2128d131fe7ca2445880c84a38fa0c9493b908ff51a6d4a65)
(br 150
(k 8 5 13 0xcb09e44d1ab3106a51ce9d921a3cac4692112e6d3854aff1ca14d929a489d647f9379ad3c3893639c30bfd66470a3a3a7ecb36ba41ff375f87f9a6aa1d67d9b436a8c5f88b30a949a8918e308e936c595d6459866a1c28bd1c459864236df20eb9b8e11848f41cec8b2a251b9420ca551be4a79438f8e15644d906a599899b6ee633e3608e690b159b84a5a3c847a18472c4cdb13584a8d1a2368995122d96b322655113b29124cd132273b58b843895f94846d0e6f4da94da65)
(k 8 5 12 0x21e6a5523c23c6f9181bd4b23aba6c7d91608f351666f2a86fac9644783593f91c946a27f2527e89a6a3594821e525f27e5923e8ee909621d9e1bd3644c4390137a6d4a1621164d47d1dc26514648d9617d631d26da2ca8996808db45a5ca88b0cd602bf19e0df0112e21916cb1a8b68a13b589174770a249281f89ebf6784d4a47da53635a9511968da9ecfac84484d5ad1dc248c9333c94afc54e76a8a529b529c444d5959892c4c6dabce22524d6024a4cab31092c84d4489ac24caa30de45d7122e6d22ef9a38897fc4c5a89ac251e1c4a344b6e9a8d))))))
(br 109
(br 126
(k 7 5 11 0x2a2f91d67c8f92a99438a260f9878be6513d9094f7cbfd0645d1f3b12b9792f266f9038d465632cee1e20dfe932423acd229c8d1a41a5061ec7fcb47fc6d4e3fd0f59e8cb222f431d7330714f5fe0c2469562eb337b9c204ca0635391a7127a40994de11e2ce7a8d0f64792959994b2af)
(k 8 5 13 0x13b3fc9c8ffa2c04a3252448449bc3d947477f87f286ab1661bdfe296475328e02e71338993120c988812acbc8f8af15f3f4c4cb358782ab9c46dce1cea71fd46484485071f5acc53f7f8657ccf41d645cd61229c5994e8f91f9a9b45898e23721242a72393114e609d4538a3b5be63e48463946f99e994484ea296f91f2758f8a714e6d31ea2717fcb446dfe3aee246d0127f0f9a8a77c8ff27e3fd67010897f85ac3e6623c59cfe033508dbfe6a43d137ccf453901598a73881070f44dd443cb35a9c6da3e47cbfe7b1f0f99e8598f4e32d348599548b82ad36466d07a0f67f2a839d64daff29a1865a27a83878b310fa69b6037116d91917a282ce472584b95ce3ac87880c4ca6590e2516027ca9c43cf626b0f328971f30f38acd5e8d))
(br 124
(br 50
(k 7 5 10 0x10e9b20c4f420e5b213590ea7024a2ca346844a2ca37e8518a799cf41e8aafd8f8b3106870b3458a7438a720d463d11e38506269e65a69121838eb7d81ed95fa41cfd5986d1feb33c86d1fb1351a4c28e6a44c709b69a21e43c839fe872aa367a24d3d27a486567db865acb)
(k 8 5 12 0x5fa4c7f8d63ed7e21c4397e63529073fccb17e2fd569336cb41135fabc7a0bf26713459549a24cda0154afd1662be5243dc21bd0e12e6f06da6857d3dfb3129ae197853929a6b2c3f68eaf89a347d97e2fcff59889acc26b0f45afe760f6b30f64acfd409363e23c91a265fa0443cf667a46b3578b31f61519d8fba3db44591e56bf49a744bcc629c9da5eeb4197e43c5f90f51dac4397e711fe2ccc28313a4fe2e296671325e4bcbf4e8a31074b06daacbdfa3fd339ec7c9786b106a58b852a0c37946a77d96d09d2f97e4b17ea583852dfa29d472b0c33f8bf6388351bedff2d348a30c72fd4a4d1f62265f519b526146379b42592e1b463266899137facd0e3ed2351a359689))
(br 114
(k 7 5 10 0x15e24e669d044c5e6628e4645d1b12551c8d1a24b2f28d3ae70909c53a5162e4252f4f64632c4a4e29d2473d89c0452843a3c274e24a50f3f0e251852c4eab2f49821d3b2f212566aa0e26d49cfc37c8d96fb0ab09b73a943a9d22bcca3d96825a1c5794591c4c32cbd1a21c41ba42f843c05139d9ce890879a9128d073ccc41cee2e24ca59789d926699286b9a9c53b07)
(br 89
(br 127
(k 8 5 13 0x44c042c9374066a1219a9c64a9d2028d0cf9096b31c46a8c538b12964b2195853a3689a8cb49582fcae3a2469d4b51b9a838a76431f162908a747c58cfc3a4de13e3ea39ee56e709d9583a513abc747486f89951919b489a463a4b29d92a4c58a6a4d4a890f9a8f45186f89ad63a1bc2473f27e1bd132b74d449aa4289c04958e9203132c67f1d2b2634749bcb1909212c63e2d72ba8cb4da242a7055a386b204832c84d4f6b51e4e25f4e89290145a1c95a8c8093f516b26d1473546b2c1e4554e891a747392639d1b012c88d2362d62645cfc4c596a7cd5122344d51a235971b48c518816590f1e4b19f8fd90c4ccb3d)
(k 8 5 11 0x41d0f13583b2c3f6260bf4ecd60e26acb878999339ac1e8e9313d9f895c966a1966d27a27ecb99cd63a041cb6669383b3c5f85fc760227a931033b8393d26644c7474a949e91f998e99da061e13332bf49ec3e424846587ea4e530f95b9c90a1248449cfd098988d19f5f13a57c860f2312183a3a13a2711a28cf7010e24066b0f9d84e9bd3511a67c1e5a274650674091f43ccaa548c80a46b10e250c811c20c26b1bd12a599afc378e14e841e5a6112d999c54a27647217388d0309ec484f69d378f21fa87cad7e711137e9213c9955f17))
(br 99
(br 101
(k 7 5 11 0x9fa0f3b109898eb41ca310f8e887c764a6d49cbc899f69587b9f8a30fb9f9b47d8fb9fd866a41e43232421e6ea4d4aa2255114e4867b3f1070796891cd41372351a063a1bc3dd1c9b11622e6a890f64d5131d5a93f0de89147012de388734394e51d4422c43caea22c458ad67f1d14e44837a7f479acb4da28c18d1251cd51aff)
(k 8 5 12 0x27eab08d8bc1c518a353cac2044860f338b8870c69b1028397bac212ff8e9079e84e6c6ff41e6b231fa4bcfd898c32574714a11f3fa394730e6b177d91322e45e53351138ba5ea583829d472b14e83d44242c389cf5fe08d8bc1c3f535978a58bbac2fce228d4f2b1079e9330ffb18e37d9ac8e3e2949ec4c256bf4fe6a26a8952c3c113135288317e719ac1c48ce24f62627b212a2a389d06ff9d9a423caa1c321154385063d96a3a42487c4d463f43fcfd90a6c4388ecce6a895284ee1f1d0ff7091e4dc94da93))
(k 8 5 11 0x13b0a375c7428dd641caafd2d22133351819672a54847588952a8dfa2fc29c832fc70a8e3a891fa909c53ae710fa9a26485137e891c85132fd3aaf0fd899137f8672249b52899afe6a0835f93389a2461a6735968bf43c529122057f337385fc3c4097f135793b0749c5014e87492665cce0f2f23613a1a4b3079989ec3e76e703d9c53a7e889c1e5a295ce3f55f170cb5a8cb0de5f8c34ec39b9c9e9d388528739966938a76024c4e11068984d9a596b59ebfe428b))))))))
(br 128
(br 126
(br 109
(k 7 5 11 0x23e9f370af2fe6f2909d11eafa7cec5c53a4d58213b3d13bad9a60619432afc3e965116899dcf52652caecc4aecf44ed3dce1661827d2ce7b3b57c3c9eaba57a071b1714995f1314639c41c3caf52929609390a33e906a5252c12993929a0caa59ca530314a0b2a394b9d122945295b14b4f09b45739857f17)
(k 8 5 11 0x5793d73c1d1310723ee790acc20e5e4be3ec72362871b0a33e865484bf36c7d9e41c8791221c9649867cd49359cf676183332433b1121949aafcdb1f8e8931469dc7425d268e8cf0fa4da96772173c0c90a3e57859a6e33d072108ba790e28cc6bf81889166e7226af0cfb5945244b22ccda8983dacca9a9ecf90c0cde22c7d0655f903117393495f351ce116e71f6726d16631c678679ad368b3294f4ecfb21528af24473a2647d471d0ca488fb210de09b5354a651213e936062ca651f451936b333dce57ce50317))
(br 70
(k 8 5 13 0xe715e9b19e3dc87a18c310f65b3d179a84da2e6f0919c8f792c8c838ca136917bcd4db0328641e261947b224c12528bb3cde40d0725f1f10e40d47179a92f44c89cec5152f8fb9dfe1ceb51fc1a4fea30aa14689349b4848f74d89b0fe895195e6309e57aac14dafa26531391b9420a81b9c73a0717379179a93547c4ea7b3346dfe161a5b9c45e0b0706f36865a073d358e53cd7e4645d230cb47dfe20f294f6475f89acc10f91abc91b9cb223c711ce50c81c951b0f33f1132c85947cc55e7b051cdcfac123615f0f1ce1cd5f170e635c7ec2b32986909e8316706d929c5cea72261ccfa25d2211f3587abcca051e462f3514b72891c5e6b39027cec4a82855bdc72ab7399a8554143f9573526c7c36a1e10e7f51c0ca6923b1a5e2ae629eb9d12db)
(br 77
(br 54
(k 8 5 13 0x123246c71666f182518c7919ef1d25e10e37acce57f8e58d894c1c729be4648c3fe72e50ff5993433c10e599c912ff59afe766911f728306a672c7d3b16223ee5378e52bb213cc8dfe4ccbf18e167213cc8e0e7da4c3fc1e4c651a0f236391f48dcacb082c7dca1e433acc0fe6ba6b9646e711e485ce2bea5242918b81d2933c9fc8f24aac925a79be4645c7bc8c73a2e4864632d6b5322e7387f91a8eba24c378935fab28748446cfe5fa8c5289338bee3b03)
(k 8 5 14 0x27ecb63a07232071b16b2115e182878191f14a876391f48c51c0d6639c1fc27a2c9aa5103286cf459964211246c27a2c8d916631166f2063ddf65552935031d1460d690c8d5e146e72be2e41c125123fd8239d9e20ae720b3b0e934ccedb1f038bfe76a18cf65c6d210ff206c35195f171211fccb5184f1fd2157c8dca125071213ca94518cb2785194506484f3236382acec398679184f15e7fd7e4279162738abc8c9ec0cabc6c921ca9e9243c8e725909bd667d))
(br 63
(k 8 5 13 0x91a06c70cb459120e94488b899354b1d0713c93726a4148b9ba24539c6a236d82091b2d8e48e065511e69b0905899032fc81c1c45899c1dcb211128187141c8973c5c9f9ca3788f83c8c1c5261cb2120f2365889112a381d8440d1283c4e9a10338d8438a26bf23e73867116cb6394344e06898e9b4588e7236cf838932248da8dd222e8db3c57cfc7390e8915f0726e5786f44a0f5d24226f23486f689cf5ca04f5294c12f0337a247f92652c1d8e2369715e73c8c738e73fd822bc57d3d4a5323e1b4d273a25b67d)
(br 56
(br 161
(k 8 5 12 0xe51ee4861f3b033c8f0722567030b391b2c6d8973c92912f2172b9c3de3e43e2e2cc898f2cb91d7436e2e9788bb6e6a574e5908791b6ab12172abe9e1ef3524248469278f2e5839f41ef1f9a90321f2f20639c5e4207b6dabc45e7f1f10614b218bc0e9e25281bdc819cae908f36b6d1223c8326a22e73d5642e583a742bc738fba7a062e22e47c6f89a25660da23c36a1d131315e0f35fa7ae653c5369e4f29c86071d)
(k 8 5 12 0x19f0f39487a0eb3126c31214e8ff599ca47490c1d0f49841cfa72ba431dd35f8f897c1d973311d65bec839860af90c1cd64748ea244b8ab3ec1dd206d31c1c1f63ec77bc8c25c8f11f174e8224b3368bf4e8b317e9d30c3d2613b90c5c59c3c7d578ab1f48790f94a743e90f4e843d3a8991bde3edb045d12bf598ac8e92aaceba0db57d3c6792230ce54bc1cfa30c6191730cd7070b0cec8991bdc4190f1b512db08f8b88923db6bf4e88f88b5a84fca75936bdc1b59e22ccb211f622cab9b49767afe3b03))
(k 8 5 10 0x17e3d15481ad41cc5fa2c398bf459a4ca0f640afc3eca330a242a91627f3744845b1ca31f6bf219949b1d20637a0e40d7e22e8ec0c6da0eb32687dcfd2308b21e061547dbdd26bf32858a4c7b97f1f1d24588ba8d7e45c36def1f559a4818ab21f31919038bd3481903206f75193f3ddd31d449b4224de1566d0daa38f88bb045599c6d3485f0da8724b2110e2ae7b0720e60922474990743c87276ff13fa1cbc378a748c8d9641d21107908b32064be46db87cf55e7d))))))
(br 116
(br 77
(k 8 5 12 0x2cc598f71c4eb1d246759ca7d1d7050ea106cf1b492a0b3b106544e290c7c3e92536a4dca47429d2b8ea240eb1d44898a4b51474db2363899c748dd448dcac7388dd44da1626d96c9566ff16648dca47c79242bf25a3cc8c90b9cda394fa4cc729f5070726a49566758e52ce46394ea294949059e93b9ac6c24503211d7251254092124a496bf299ec8cfa2fc571fc4991f918a895dcf7f2428f837c7e46cb0b37f92924c54566ff5f88daccde545ce0ff2d91c94db03)
(br 154
(k 8 5 12 0x13336c9592d91bdc9593d262f79d82c49ba26464de5b1d498a8c8c5993d91c744f437cad671b658ada4b3348c43b1c225316dc6e3eff11f3e87d7285f9b4485ca7d0b4a3e891267d63936b627a4d0e5349227d418c711e31e865ec5ab1e465f18e29642833f8e5256b3091acd266d13b949f4e307091cac6dabc2bca31e98e5a48483a3e22caaca6422fd2916294a464b5d0fe4483fafd464848dd65672d36824d7e6d0bf6dabc9185fcee521ee4a19d4a1fe4f2367f97c7fafd461ca9eb6d5e631079186dafe4a17f251d6b14a48d99689ae92548483c8c57a3cc39e9fcfb03)
(k 8 5 13 0x12d252e504b5122acdb75c7c4ec4e5e3ae3a1664ea04e591c246795191923959310db5d11f92c8d8e0cb95a46f747e430f12648490b3c94d1449a472d59969638275069325a4852d49c8dcb071070e5a6a5b47498378da8929a96afdb6106bf0da4ccbfd1e434d0bf41ca2ace432d73c0c24a3fd3d4163e7dae92d0bf92c3c91a4a4fe3f05369052462635d8fbfc7fa47076393d13d2672531cfb5d137ae8949cebf92844a8e5a6d81896c8c99a471f23e4f48f9b51303106829094b6470772865b3d070819192383b1c4fe0a1bc7d44896a4249c8e0ee514d9184d131449b48f95e4f4767d82b6c2686d4489313d92b6cfa1079ecec89a5a1f67adb9487d2fc892049697b3e9126d73c0e867f)))
(br 146
(br 56
(br 129
(k 8 5 13 0x153059cb4df1f0a509e9d7c85793b1f8bd0c46d4a3e8c30c335c1d3b3509d7fa87132a21229d4848e91d246af3293b48e0e8f14a33c4eec29d2992327e2459f3b83a0e6a53c90b3e8623a6d09191abc61a460db517f88137a9536f713a14a7fa787d544a88f97bd3d062949aa128f32b6c283170db2d5282bcec8398c9ddfc7c8ab8ce4d4a54b533ec999022a6a514a8e9eeff36d453609d7cbdc872d67c8b33e502504c713a81096a8a52872826352c5c54c9336902e709345917484475268b0f7499b48606d49a75f2cf12e252b52835f5288fa95f2dba18b3155290ff4ad4a33ca8a568723c7e3fd2b3dd263dd29a69b41fc53e2e6dc8c7494929252b0ad50f06f1b526916790923db611f517f90920c36a3c4a24433d228f1ee22d22f990a766abf)
(br 109
(k 7 5 11 0x21f531f28d0f621e7bc7cde691fe37b9c3ae1201b9ee96b387abc8f87d99a2e0f6e721eaf4688fa670f9ad8442686574738eb57c246d468af1b4598da534d6c2650a8a53351eebba4e1e45e765450950e5a43dcf2b22e8491f4fc979f273c268623e2cc9347d3aff2662a72995c3e6abf)
(br 95
(k 7 5 10 0xe72bc3fe7641d5e738e720e7fcb44990fa1a76428b25a10f709b48f9338381fcdb571ef4389a9526c71ce16b1709336ca44ee57358396526b1f0f717878ae9213eb845a84f3686d2691f9ad4495a75feb31667b9f609b7b8f714d55b86269336884cac49a2e47c9d9669389d0d3af9)
(k 8 5 14 0x23ef925a47dd6236e573c2473859b9c59a4ccb0f1f2348817389abe5270716631e462cc1bd66af87848ea3070b3739292cd2648d53aec3cda41c26e0ee7728eb15f17137077c9e4378833ed0f408ff15e73c24738af9ac1dca41d2d12e9493a5049b1f24641d3aaf7c93b1fee70f98ba1e1ca834aede3fe766511f7c9fe3e46b84a6c4b5f22044251ae55ac1d0e0879b526c70dae511a50d3a50e52f93ccbc17970c6dfe4ac9ac7e1e0eb498fa2bc6193d3b3583c842bd1f7c8af7287f9950759a8607b3e4a6750abd1d272b70c4c3fe5a5792654495a749309395c4c9d8932be470772895a444d84da4e560db3515e9b91c1ca191f2bd1b137c841937230fa3689b52a4d8ef7))))
(br 129
(k 8 5 14 0x911629ea8c338c151afc2c55e519645f8919e8bf12657917379175f9545fa7e4ee575d091d6c60afebb3958d842fc91c1ef627ebfa18bf139aeac45f86dafd624f3fc9e8cf27e6d58cd6c2162cf41cb27f11748d66545ca1673d9a8eb33c6dabc26a4f51accb28d05891748d671da88a39e93d9488dc747291d36bfc828e59e91daec8c7b88f438af8b93d73d0c147059ba669f872c8ec6394e7246af9d820646c19e8a51cab38ed7ef206f535662fd53534daff051d7428ebab136c8c30c36c1526304378aeb37f97991d7c598550ca1ef5d3791748cbf17e59c76726d58cd6c248c7facc3ed5b378369bd66b109abfcce3fa8c39d17be8931bc59962ffaf9290dab19aa1cb29b)
(br 109
(k 6 5 8 0x13b07ba36a387c7c0e73d87abc1e889cf6c256c2c9363e28f6125643e7b5b73843ceb6110f9e9655e8d060c3ec2306263ac5893d8796175d04b0a94a622e9ad857e7f)
(br 89
(k 7 5 11 0xcb1972b2fc5fbfc588ff1e96424ccb2be1e276b10af91cf60f6113526b3db081a49ea32ca344fd2665849b1e3e47d3f738e7848cb39ca6afc4163e46d0565d441e6767389319f2bad8935f8cf0f35b08324e764cdcebfaeac439913b087304d6395479bccf5fee10b0c8dce23ee78291757cbf12995b9c39d9e27b4557c8e0e41c6f48c1e46d5890749cec18c9a4851b4392146cdf1f0a39eb9dfe9b)
(k 8 5 12 0x51a6c5198c4e96419f074dabc41e3ee713d242937093d246cb7d891c4c48d9648dce571e6122425909b27b35b4cec1e54151a4c505464e8e19eb9dfe2340ff23bca42af2760ee517e3fceb4d8839466d06d4da0521bc93d2429cd6cb21cd231c2919fe75c1417eb1295c31315623dee162ff91c1c0ae47b85ee38451c8dfe14ae18987bcd60f3b0639090f4b93b3ad0e0c6a53fc7d261c3051ee89a0f3b1363ad0944d0f2f20a51843e6a6526b0758c8c3c88d4ecf68385193f9ed342c4f76391bfd96c7)))))
(br 152
(br 109
(k 7 5 12 0x7ca3407f20d1b0f267137ccf4274234e223506f987a2f35032a8e6a2668bae8879595d2ba758d82ccce26fd11322615c151a27491a9e276d6f99a844c878ff057ca34b5cd49b1f07136838cac9e8715acc195cec4bd33b19821675d183339dc4dfa931053688b8db0546853ca4624ea812664dcea6d14e14f2b25f2921964558309419ea06564cc83aec3dfae7)
(br 124
(k 8 5 13 0xff18ef71ef050fe7b87f82c1c7f90606fa8bae0a3ed7f170fe7b87f30e0a3dc438e14e97c9993a711fe30a0e1e1fc5f9c43fcc2838b87f09d91899d35fee1246535fe8d055a2e66fd89cec538876390959859c4caa14b130e23fd0e637e9131c4e14e882db41bd0ea71557ec4cda266fd0fd1b53a43d6655c70c3c3da044d9bc9f0503893b0f212c71b64638626f71fa29d6620d2f7584b20c7f94f3d998e1266fd89a1c9b1f089a1d663dc70c7e5a17e99c1c2fca3959170f051b1e5e4bca3aa71fb1917137e8708e189a8cda9307b1bc3de1e3f90f5198c82a264b90796acd1a1eea32268710e971bcdacb)
(br 99
(k 7 5 12 0x8b91341e461eea7267137f9b48b85f226877f83de0e0e2f787c8ca6bfeba15594c3d1721f1d9acec2ac43bfcfd2c8ab05f43bfcda2fcf70f78392387ca66a3f443c879ee558e843cadfa811ee43c95bf4ff439566d1ef3526c7c3fe6a0a38ea045acff8ecd49a41c21ce30f13b17d97a771faec4dfa2ac379135f871559843de1e3f626a336a4c9a8a32d49a43d134b51a0df1316a21cf737c74dacb)
(k 8 5 13 0x41482c7450c50c870f8eb9c5f8bf8286d4ce5a20ebf415ce8b20e8790f3fe7a2370743d7e43e0a1ec67a8c8e90f1faff2043fdce6d5f9c43fe3e43c2361f0573a9c848b57f90f1c2ff5191f0de6d06d8f86d37b860acb95843c3cff20e48e1e26c7c43dd63f46d5fa4c7f88d879073fd0e43c84bfd46cb9a88d33cb7a76ff1cf0f13f8f89d4086f12337cdca736c148793a368839b5cebf8b91d23e7f843cdf233feba8d12d3692d7fb849dbf626b3))))
(br 137
(k 7 5 9 0x6d8e5379f41be4625b23639031f31f6d8f912d7f8cb5392d37acebe8d0813963a2cccb0df030d24eb948189d72c16d24bdf2e1049b6c2cdff03b48db4b496a9aff116969b72f9c9034bc47e5e23f2f99ce5f2fd)
(br 129
(k 8 5 14 0x4d47ed1440a6a206b6275fe1fb3ba2cac1faa2ca49ab859e253456d84d5facf09d70be5fe0b1a98fda2b3cdb28e3e71effbf8fd36c57dfaff9b86f1f2e119e385f2ff65c7c3f9351feb37e836d06fd09d50c41bf65381348cb07fa1c14598be39cdb9bbf4fa47c32e0b6970c6c20d457c83fdae0a3e43786f7cb2c46896b2dfe7f20a5149a1bd969baf89d3e66a0fe1fc465accbb4c1432e3ea089db0be5c32308a5ad392693a48df61366f0bf2acd5292524a69a4ebeeb613ae11fc729666f1cab48fecf1369abfd971d)
(k 8 5 12 0x47ce50ca72a6c52cfb65cd449936395fe4b47093f59bfe462743f6561cb613f5feb306351be41a5f24fcff3fb6e3f0523e1f5ce384831c2e77f8cb1969cc7d6614e5f8a794bf41fe0b1f6dc6c9a848e0a8d0de9a87fb9d4efd9592923449a3efd638fd1fa3f4bf5d1352ba5597dfa9309d7e85597c8db6b9c2691a4dc9d94c7db61fa930a72cd1acb1b65988d4e87eacc2fa74ab1f059a3597457cc3c1ef237c89346c3fc8c3e82ae3ef97e826ad4ff6d2f93525a48c9394b1ce51268f846acc9d91be50613343be443a6c394c7919fca08932372394cd59707))))))))))
(br 68
(br 139
(br 122
(br 109
(k 8 5 12 0x22c1bd17112669f9fe1d463a9ca2a6688b751e51c641b67e47c539168dc45561166d2369137adc1bb3307d39b1caa0ce8f11e611bc99a22dd2ca343795a08add122b72ad1e0c7192dc2e8633e85d419fd46b10b794a6a1223fd243ac6e9fe9303ba83ca0c8e8835366affae8a34cd37464bf91b9588b23651a46933526a2df4b948e709283458a09dc1bb43524a747189fdfaa510656e66848459ee064ac6ecfe3623c36a2e864eca0cc41ac5546cb4cecbb354686d1313ad1a8f2871f04f48903759bd6e167695443584fa7899b751f2906ba79772ff5b2a3697f9434cceb47cd5fa9d)
(br 81
(k 7 5 11 0x13547c18e470114a7910f9185d1413f9156e47cb7922b782a0c5b85b11e16d3a9b2688d48e0215ba4cb60a6d26a7f853994fe1fd5a3f487cd53a26b414040bafd87a0cad4393521e771c27fd24464f22ec042ea0d620ef310fe652622766b010e12e89283528612b40b32d569fca746acc10e7970937424c61fa4ae9aff10f5288cd35fe79053d35ff2da595b1372491987a94528a546c46eac7)
(k 8 5 11 0xfe1fdba8f2321b58aab133107969fe92a50ab51cff0da6f56949286c352b1c25a506029d4687b2370152acc3fcc35694a0f68da9cad0ce5763e1ec3d914fe2347f26b1987a9566870379b51e4d94920c41a926d4e8369c2a72b44b51a9d5985d16e6d256a7156c50791bcda0fe8f9b94ead0722ac3fcba6f3689bc7436cc61e9d45c142d87f6e92243c6ea454a1199dd2456924164de5352da48cf80a6d662b4444f68f0f24d426b850e3fa958eb1)))
(br 150
(br 137
(k 7 5 12 0x524e507f3b94959ab40deb399aaa22c9d6e911266e5222dd948750b351ccd2fa4b84fd26e31d4a5248398311146598c77287945a9667191463fd8644488a8ca515a6f2ad8e0dea51560de5593d4a6945b143fa3e23cada8c258dead36834d24294ad3f8529fe8b290652ac9e274a52e8a526e37ab6062acaea944dd5d5694a7988ccd16b7)
(br 81
(k 7 5 10 0x41443bec5986153a3414e7cd55f6e116e3ed8e1a48f9dc48dfe7db1d06c510e27692848a711a52a0a7f7f8fb5d58e23767256b18a756c15ca06d2da74598fb52a0df3311f681929888833e56e2b441aac3b883279f6755f84e98ea489d9a9cb370670b6b34ea0d4b19)
(br 88
(k 5 5 7 0x1ca5b2dc478a55b9345253b638bf2cd360f24552c643f9224654a26cdadd)
(k 8 5 13 0x2dcc506d83aac6e87b59a7483a563887fa88369c58a0b383d1cff8c87d8eb7c9dd6ead0c36388b7d84cee2dd3949988372c645c56639d17498384f20cdd1ba2ae0e777ca943753a5147db1d5a1ba9d0eeada98a5394c70ff7dd4d0620e394b6ad2d62960e7fa0e662b4639fd8620ea51077cab5668718e8d82b45299632eb14a7286ea74913bbeea6424f90b75298e2ac55b1cdd628870ab5b9cd5b0711620d493754a0c76ea94ca2dc83a94a756c66662ac3151955cec8cbed872f08b166eb4e859bac36883addd7491492d96e0b775d249b3712b3198691a9d5a15a8b13a98a0d8b051563853340c3da069156899cfc8d91ba99074182eb9e66ab4e81ec83cce32b310e134ff030c762883b1d4710f338c88c9193fc0caea6ab330cec51566465f61062b4fe4fd0f0781be54abf))))
(br 129
(br 78
(k 8 5 13 0x2048b05bb6e4615f5bc4e674d0b78fc148290523e8317e5563f13628c536c8b08d89a3efd6e89b3f47e9ec6ea463f4a33ddb47ea447ed0499a7e87a9e0defd5fd3603391135b8e10dab7aa8bf16e20cde4cd17131065fbf58a50c44d1a4d87744d0f28d075bd343682957f33a48a5286dbb1bf603290bf389f6267298987e9368b16a51adc40c26031d26e26f1f11f3d95a26d024f04dd36da8e88ec7cf739ba91d083aaccc999bc1dcf60ee7122c963788b163a693c9bcfd6e8f08b9cbfe260ee0de4d8ee4f35a949993628e9a50ca38ea057f1911f8c823e9f5143e021bc8d9dc1dd9e37a04839f64da1c8c8a33b8c526c67b750240549a0dd57e08f6190f3d8bf05541887a44d68714fa8a1e7b7e95d5b8690d6a514a3b9ec878b1ce54a50e134146c05b735)
(br 81
(k 8 5 11 0x872fea228b054691d7d9341ecf231c9b909afd251a23472ccdc3130f62dcda295050d247ceeb74183fd826d89b1447cee2de2630494bf4598b5358b540a3506252b516d948814a4fb4d0c140bf4599436dab66e47c9a99e3e63f75226611f21dcf9a29e448ccf9a88d4de3ee55293321229b095687d2271d60a045691f15b3772a957f1910e2d8b32e84da04da46c9b46484cd4fa1f52916e8c8679f4f74d252fd13336c743b88f30cfa19f5d30cf630e9335609352049aa351d10e2529a9f6bae517e21cef1b5a8652343bcd47927250cfda4c6c2267d43935a6b954b01)
(br 82
(br 137
(k 7 5 11 0x46bf4ce19cb67b0b62dc7c96e3e2dc5b7f84b4ec94be5075fa1c408b32050e1e4bf3b9430f99f9ec9fa0e87278b733a0c1de8a9ca760f6b323e819b88c9f4f916e3e57f3923e1158f5d3c91129a3e5bb192765bc767e3e4b1729fc6e87cacd5a4648fce5334083dacc8fadc3768af93c88304f8c9249ca668cbe5ca6f16e418677f8c52661ee6edd3f826cdc70a8a2b45dafca425cccde8b)
(k 8 5 13 0x4a45a83cd254d56a3b1928a5269a3eca7cd63b0107b8c89ac6cfe3393919f3b43ceedd08316f298f8a1a1c8b122832724756f1f10210f4f4a66b0f0c3a489fa5335394ad8fd48d270a10f0f48e9e7f8090f21e4f10f5ac673591fa1a1c7e8469ec77809ba4042688a491352a93b3bc3c9ab9ca639e867f0b5a6a3a0ef0f6ea2c4d48fad51a7e9470ce8d276338f6776ea0e32db07d922871fc4a4f90f26f8fb145693ba48fd41c6421e3e43cf99f91d2ba453e4f2dda18408dd31a0c0bb3b2d90126a81258dd119999349492924d34c67f28a72943a88ad0ca4b2829998e7e8783929092fb4dc7e8fda8c0636bf))
(k 8 5 12 0x4642fe325b17e919f64cc18e556d8dba1cde324d09fce63a5343fd7caa8de772be31df25b4dc2ddb6059a2dfc974394919424eb0e54696e871ca0deb78e845ade134d99c4c5151636e464e63a1458ec64a68de515b68d99b7447d0e708db043c4e673f0fb5b91f2fce29fca422e261173347e9309a28db06f45c4c48e0e07737ade2709a691382a44276c71fc259fe6d5a90282831ced3508340a534d4747296f0117e4391b378871bc7f40b75629b))))
(br 115
(br 128
(k 8 5 12 0x2529784f468fea30879029d21ea57e887cd51ab327e464fd9789ac3cfd0ce3ba7566235191634084ebf4ef2f15d205fa8c9311f50f0f0fa439fd473b0de29e97d444c65f63278a528cfe0fe4bed3519fd0c2528d4e8e552848a1e4090f19d1a9d13548a1e3fa95b61fd4d0fe9b5889b26acf1026791533d1a3fd2ca19432d91a3fc3d47230db4394314340cbc72b054e1c46da1c54dfa20e19c6f97a0c45a9ce2810de53837a0eb68d4e8fd4546b29c8b1075f93b0de8b26a1c4674d46f4ea065e830229fdb62767f26a1fe764f7287d3f5023f50f1fd16535288d10f0f2fc989191fa5e878873fb6c4e94e43939a595b9796f3f8a55fb9422a8da595b22a9d29c87978878797e454873fa054733)
(k 8 5 12 0x11522a8110eb322b2f11aeb1418ac8c2cca3a4c14b68b37088a9c440a9e1f2b16a3f859d0c2ce2b4938c1c293150839cbf54a48c82a0d3a2ac5fccc55c1d16c5051ac458b6c9abae1236c53d02205b683146a787852a3e8114abf0834e84753a8108340a9546eb10252b6dfa10252c1c3f54adb0a3103075f883afd4a58a0c29440a8dfb3714a0a567afd3a22e1217e9d28c58cdea57ed242950672946295b6a799c6422a598dca189b3993526ab32054622a9aaac1fe9a2cedea76dad51a286999bd2322a4bd4e815688350c2cd5a29506bf83820d0e20c39a9d66a311a2ac48e6aa53888d1fc45a9506db879152d453c3c46884a3446a9c9b40bac20cb55190f29a7f146a1aac50d4650d5aa746b6e0b31))
(br 136
(br 110
(k 7 5 11 0xfea526c4a61e29636bf0f9af8c1878fb9fa372f23e204aba1b6c489295587ca947c956c59f88b116a508b52adc52b1673131825a97e3048d8a4ab66f99b6d4e4a4245b749116c555840d8ca4c6cbf1160cef922e731352bf4386c64fe9e3ee8651c97d3eba2ea9b266bf2be558ab7eb6e920fa9b2fc426ba29d0940cbc53a6edba0c542d54e21d4a43d8e4ec1fe8699a956243c45ccd7e1bc9ba9db735)
(br 86
(k 8 5 13 0x8152a1c21c9e5fa8c6da7687a3ca28fb14ab723e7f9b8e58c899bfc97c1c4256a47d6d384db0516e4248bb697e5b4b76dc56924d28a3e4770f2875288b2c31548831c7cc3e86396667906f3cacc915f8a1a45b67110987884c3d461ca70cae0a27f1f232ff6da9c5249a56c71368c54648c9193151eb49d4538ee6dadec6524a4b1d1f143b095f2463bade935d9f899b14629027516ab78481e56e8cccc0de71949dd162c67922d3916a59897d6d1709048d263f3f8289dd0c9f929389c3550ab99929aac65cb13)
(k 8 5 11 0x17e4a48189d14e50db4dcb1d1e8a998db4dea2b111f53d063ecb64dd1f268c10999fdcaa5898c16d90f4bc60b6e6a8d095a66eb0838fa8d0251c5fc7c4697e7d102106819793389a9c5f91a28d029b608c722c2dc8b89a054afd14622e260da89aac638c789a8c82820c7e811f2a34250589db51a11640a94a30ce18d7e3e47c8db2f559c48c8ad8a540cbdf68318e22d561397cd8c14cb196c37a0cce812728b52c4dfac5)))
(br 143
(br 81
(k 8 5 15 0x41b146296a6720a2057ec1226306023fd01226c5b69f4828e50b58ac250518a52bfd0618d09538e510e09e876d88759b06028d2268286dbfe322942fd66c180c748c8ff5b97e3fcb7316262343fd6f554654e454bf08dae8bf8ea2a4180a7448e0a08180c8c4e48180a3463b169621ca710f0107b33d7c63b162606759c04808ff52c644389d53891a9e0a1947d0d2a78088314e4199c4393780ccdfe8d6d96c6d97e227318e84ce6315232466631db58c12fc36ce55a897c553b3117e3fc338dca0c551a2fcb3167513fab612167092267f2c731829410874da045a88296cb304096dcaa5b6a3440a131d06da1d1a21d362056e9d80934465d6ada0a4148c98a7cbad062de262dc1fe96db809dc5f89da0d371074951419c9d41a95d63ad13226c7628812de02fd)
(br 59
(k 7 5 12 0x418e3095ab6c6d9ba3fa444e56e4ed4b22614329a06967f245b616f232872f083276b3a48b31cb238cd2e0e44d1524497badf22cc2465e59bac2ac7d9cc4dfaa50aba187b599059190721c55cbdd62450916a82a02416768d246b76d8e10dd9cbf4829faf90919fade269d)
(br 38
(k 8 5 13 0x6122621db6b50de4156e1033b2031d5888741472a3482bf56a9b0899cb31469ba4e5131b7197f8b37ea0a415823952f4149fa467fb6c4fe0a7c8610c28d31e124c5cb1356a9c5b840a36921393f9545150226a8d9c985b6133a8c74545b71523a2268d466c62268d475cb397f82a8bf8ad244d5ba2fd8e21dcb1983843ccc899fcdd17f157ca948a919a8a7298913246227399dad49894a15abf43ccdca16c5f9bc2de2687226831062dd074388310687978e12dd1d89ccc3790e10f2f9993989bf43f62626d0eeb4087e9ec82a9c829fa758bf416a24c5f26f59909267352be7596a4066a82a3411498c156a10f0999addb69d)
(br 52
(k 8 5 12 0x9ab74b102e9850e13cdb2dd6a8d20a4ce0221e765b92f62841c743e96f01588fd04f389ac414b73691b315aa6c0fedb809011061fe02db4693510146c543946dcd603392024051a27f076ec667644ca4b74184fe48b6d6e44d15375f20ce9b1028318ebf0ab9cc4dfaa516e9796623499bfdb68988d828fd07f2367e22a8da89337fb6d4a414dd20ab360a9c539294e5ba5d5531014393375cbc4c6470513638afc9887cbf6731340933203050e189a1dca4cc3dd0c81109b685388729edb33809354e5096ea3448a12b76d83d99c8288d6da9d669d)
(k 8 5 12 0x3957f432cc10e8da1b7458c59c268a82c8c40426dca8143887b7818d4a4d99c2744ea06028797ccc48e0a06741cc4a35ca1494ea058b330a5205193389d2c4f619c9c9eebf23a5bfc3760e0de8d7c852a3420d03334389b58852ceccf16a3e54a6319e439494d89b20df33397bac538c7558812ccde0e556a9c7ca94fe13156a9c98a941f287999669d709094147cce58a14f014a5310ad2ae123fcab296034527e4fe622ae8b054680ce815295616651e96f916352a053b397ec4c8c8fa6e95a1b47f4d5224d4e50fe40d444cce53ebfd4a1bd0927e296667fcd53a4cd19057eda5198915559513753b090538dd4d683334e93f58414d39988b3358309fd035152c045593a072d0ea2a756c151adb)))))
(br 157
(br 59
(br 128
(k 7 5 11 0x22cb10da4d5193e8438b6fd186439b4879f5821fc46d670f5aa8c8e96a236a6ac451632dd14b46e5efda483f5072f0b53ec3c3eac42fca2cfe32dd4087d235ca374a330c246de5f95187b6e6aa514d8a9198ea6a0db87a347e94628e1eab146bf3494910f6da34fd1ba9184509a5987ade821bb130e25b02ebf459d7b7eb6d072f20a14d6e28c41b6e9e8cc3c38afd029d)
(k 8 5 14 0x454b331232f90c333d5625e532cd3a2c54b0715651bf4709158392f4fcf91b6518205b751bbc3e635b17e9a8f95692f4d60e17e9184ecd48db6d670f21ef9988791b63f49d21891ace97511b7478c9c416eb5534f90da9aa9a6296b0f20a878bf62aac2d8b540a0e7ca944bcbf828eb7c9053e61e9d9890f3146da3a102db7ea94409f243d477ea8c43ccf75a7632831453844ebf4619fede263053847cc667f131f248e1e51e320a2c8e8f19187158385fa7f1947626dd))
(br 140
(k 7 5 11 0x1c4919fe4bcbf99a6c545022061e5fa8c1168f5586d0cec751b140fb0105336a053651ac4a88f97e87e8dd40adc106fd44d026710f3583fbf4676da2d6a19c41afc33a3445a8e44d1b4d08b999514d6031d08b898638c7b2d25b6fd2a89fa0e8d475caa50ab5b88b04f45adc3f5168f8990f234409666721e1024da8dd5460e58ec4c16d03754388f4ccb30ab35a8d7e9d)
(k 8 5 13 0xff514548abfc41843a0d029ac3c4690517e8b7fa6c2dd1a1fc21c3c3f96e44c2c9352da0d1aff518872dc97a3482bfd36b50f9468814d5398ea942fe1e11f0f2fce24fd338993310f70c16aa4d41fe9b82ad4459131650eab26a7422e0a7e94d26222c3fa95fb139c899c4d1507f9b49da6cc5f2c521e1628fa4a3a08f6dcd489ce5fa14b137cb7430e9e39456e0a9da895d2940a614e2a8dbb92f415369d988b714a102a37e8ab2056edb8e93f0519f536294a34187d2dd1aff29623e46db05ba74b24bc9fc1537311fab78ab24655b6cbf9985293adb4683facc9887f61b6d4735a49052fc36906468729668d21e6d1197ea307d5187d4dac444c22dba46cd4aa26a8b26a817e86da3489d35caa50b7488811ca16d025999d4a2ad165fa767301)))
(br 126
(k 7 5 11 0x12b097a06a6fb20a97bac56c46e9e832cc4bc9f4380b6c40673131166290536c19f63279ccb6a0c1f673134eaac17f19406522acbf95863296b70559f602db978db9aa8c599465f85fc05b69c822ec650db7019a87cafe56122375d75350e5e4be26a5)
(k 8 5 13 0x16e6d9ccc313f258db39c8c84858c8e0edd20a2d498dbe121b420612b59f94594c4c849ba2dc6f21271898db1231be26b75aa44368ad3168a0dab72c4b5898c52d58616adb46aac2fc8aa8a2348da46dd2a9fc918087f0feb71baf91ba5365e8b7d93513f61cbc5a87f59ac60e2c70108b80cfc3f97e83a5e236034589a942cc2fec68aa374d368a3c2484a531311e2ccff013e8e1233090793fc4d5aa3202708e1419130a37c88d146b780d8c2de02234b76d835ade4623313b7c248499e628979cca35bc6c9785bc06273fa6889adca69172b09180a2739095b6ede53489dbceb84862bae7f31828bf09180b6c6daa236c4c603515aa345192b75b1451a0e2ac6f988489470191ade2a5351b1676f3ac919470125f0717e28cb740bee6a9d)))))))))
(br 124
(br 78
(br 137
(k 8 5 10 0x91c5448bdd2f0f652dfa8b1c24386f559574bd6efb24670897bad6e2ac8d06f82ade6309156295192046d91f836188b29a596324d232dd1162c2fd6dcf6661ec2961eab3bcec9e8a0bfc9e86d3c91937b0e560e12675f3794ac336ca686d41d1e87ade530316e8294a40dc2315052946220a8d27ae159931156eb03746a06a31c2379b6b38495d1222ccdb98cf45750e16e6f6dcbc5746dcf6633b998b7384828b37ecc42dd023949e0ce692ddb61a4fd1fee159cf54f1f)
(br 143
(k 7 5 11 0x3843ba4443922eb1b705055c8c91b84be36c62c54e241c3c2cd0f708b72463896e7748c0c28d9e5b90e21cff54e5e134ab3767a1c481b75b613441a1c20d673d2a72f0718790edb37ccc55859cb5c221e775b85b9672d0b787c166210eeb4158a28dbb0921e4adfe97843966ff21e978b39e9a546055cf62b2f3fc708ab36c8dee50c8112f2312398c3e0a4250522a710e284bac4692243bfdb6a7)
(k 8 5 12 0x28cdb12f38497a0c97bac97a8df719070a8c55bad0784884b8475946ab7dc8c839076e87fc64598db1573d99c3d1623307045cc5ee116c59e8cf388811028736dbb0f619070ab529b70f3bcec518a3cf5f61d67dcf45b89a59c2423e624c5d70516e30e5655cee59c1e46294a7296a9ccc4cc99d5e9f2f08719e52d5df620cdd14b5799c1c9594b7e8bf51843becb32dbfe332d13b9e8c54f467d6c2fc9dcf66add9589ab0c9abdc61c14fb41c205867d90f2460f3d9182a8b722e1ec31f699b84618ff52a8c7dafe3303)))
(br 82
(br 137
(k 7 5 11 0x4a4949fc98a52fb23e559193c849d1d2f2067937ccc5593314e97ca5c35d0d6232939493329c45a4c4fd164fd8677a4c54538a79486f0eefb29e6213440beca725e818ee16703526526fa2833a9c3c9618f87fa1e926f8aa3425f5f9f91f9c9331dcb71ee36cf245d7652286934668add1560b337ccca7338419dc98b8483aad16fd)
(k 8 5 13 0x27ab6711ee455d651656988e51267922a456332f999bc518a2c669243c87a232f2224090f2aa0ebafb08ab6e3288a9c29e3e3dd07888a725e95c447d86f818f319aa859a5f33133a4a9c26861ced29b6c6429c6191153db6a2a4cacb1a4694bee2aad1ee2de5e29e3e1fe81c7c61c1e9248e620772aab48320e1ddf68715aa3147a4afc45a92758a714f291dc8b7dcbe332d083cbc81999074589d9170f98a32fd1ee06155cb65e2fc97c1c2672d97bee223dd1126630c8b9dca494bec9d89322cfd888708a322e7751276f79a861cee523ed0f2b879454bca28c39dca438ccc6192f99c1c43cdb61887b0c9aa8adb99c0e321ef030939da5e4edb637ccc7ba9e3edd))
(br 98
(br 85
(k 7 5 12 0x1bdf72b21230c9f8ad98c25ee4bca37dc8c23295c3c95a33073681ef073bb0e473b2121b451ccc51c8d192772b8793346509839150f28d3744a61e20e328a9b5f69318615b6d958bf28b3d08b99a122368b2f7d86397c26b3338cbc6e8dd97a1c6eafe0e48def111ba154791be66414711ee185068d376131f097d1436a3e22234fb22d262464265f1121293043d5b2f49a2f0b13)
(k 8 5 12 0x12f3f447e0a1b51f3c9116e8bc41875974f230cda87196259fe18d0e4f5192331106f61a6684a23134791509d99cb645c4c3784bcbd0f84c14989f684afc8a90e2d913226849074bd170f5f95498a0a4fcfb2d915226fb5f8de6d49ab45b913438f243cad12b7f92b46511979b499a5620d134465e6706e98d1a3745336821d6f0f11b19709e5f62b421e56dd1ba7710f9882228795c3dba40c98bde266d6183a85f3ba4c3d90e7912621d068d10f95887caeea3a897c8d1321f2b2068da2b7612a3))
(br 140
(k 7 5 10 0x26661a0624df6525ff2d10f55887944ab21c4390f2da4d876d09a28efb96843934b71f74d0cb7db94921237d843b2d4f3d168cb1135fa4c6d99644d3349a2cab31296998fb47c818a727ea5b2df73dba93f1273306f24d96fb1470306f81849d5c49b2ca77dcf5ca43c55c3fcb68e9ebec43b0c9ecccaa40cfb206051cbd961be27477dd34dae1)
(br 137
(k 8 5 13 0x5853110e55c2419c9240a9c599bc6182d8df4d9891f30b33848ab22c6d538871152212f47a4cab21e5351e53039a3d2643beca70773c9bd1a20a5390537c8c88b0cff4323ea68498df478293328e7d86f1dd87750de1bc8b4989399d741dd2624cab459547d89327ec32d8fb5587f379b6624cc0df573bb0d23061d75ca43d47a6a4e5214e872ac3fdf693093338fe999bc1dd264cd1624e525508b3fa467ae10670e6828ef091f65546836cfd095583888f0ba917d94c4cd0e14c7748b0cf21e5331b4819fcde0879ed227912688aac489bd16b7)
(br 143
(k 7 5 12 0x45505498f77f933374558abaf9c4a68d146438dd1c52603ba4c8a7155d0c81899a4c3ba46aa25f330ee9196b842ad221de962450f82adc0ff33cf433a13053dc20b0f1fe12791b52e1fee12ae591b44693d19d0eb34993d19681adc888ee0eee16e9031b5974f0f2829fd226f153879337fa5e1fe8710e7f5189f9b60a1c42ae5e7fcac70884923490db2d38c8dee4c45ba45b6a7)
(k 8 5 11 0x13d0c730c32d6e919e90930c8d7bc1c5565a4f45a0b748beca4a7b3383cbc425ca9690946cac849ca4251a52d2b4f5f7151224f65e25e9eb2c84a4e524f44993340d6f298394d45484a348285b5274d94b865614b4cce29313b499335bb2c6187730e764bc46bfd972b98c3c3865a16e7bcb60e2dce112f968e19e915f624c9693f82a1ee127a3cadc205f67f6186d05b98d231120acb538a7424ff1ee368cb9ec3c7b87921e6e9cd1a1ef2d4f5c32b25a384245966b9ebecdf23)))))))
(br 109
(br 126
(br 78
(k 7 5 9 0x4cc7a935406071d0a73d5ce4a6063d4dd9a8f50875fc0c9893b7abfe931b11e07d55d065e2934125e59693339d91d81c4c25c9994687408809f48acce6a1413ea0440529a7cd4ee07b4be53017389dca6070f)
(br 82
(k 7 5 12 0x11923a8c86939e1ea31fe40e324a5193744ed2f409f61e6114d24e3a1274b8c91981849b741673125f193b9ceb587830c6497c4ec655133739ea8a873a0632466063fc5bca7bacbe26671ea8a8e7093498c901466060679dbfc4ce764ce932f8990146480919739261ec6b3bd34ae9296e91917e06375273787a2c219133b9ce545317a9ba375194091522a4edff4b3769229c53bd448b766b1b)
(k 8 5 13 0xde8cbfc0fb1988c6c88a323746e974659491d26a9ea030f11d4a61f5b12987ccc8d91b2770f95d04faa30919c933102a728c8b1024593528e77159888328c2cea3118c8831664ce5e4d5191f92b20441d4c86972622633b9a919a993722a871ba9a902771031195a8c4c52e8b878a381949037d7e5697cf444497d2516ab8987fc445b52e53b9c2932f55c4c25d1140d0240cffb6c642044ecfaa3879350fea381b744089ac3d564d4ff5184d61f3b3b85f43c5254331a5c7fa86a707f4cd2f53a6ea373cc636b5)))
(br 140
(br 82
(k 8 5 13 0x5388a879b6a351d99851cce4618f2f11608b3f525273389c0423e2b653451164a5874d0fa2d69a5141fe8f4d6e9169208d9c8374fec32d69b230545ba7f2a88fa7e633d85b2dc5514fb6ce43dd14c31d4081febf23139b6c75ca07f4fe8eb504fe8f5f3fb0c91a7f330ee30e3ab71332f8a397d6a14fa6d1cfe8b9ac0c47ca6c5453916550b63189228d5a45a489ca2a8d23e8aab4818e72969cd450f1d5350218c22e068fad4535169fd3e6aff06130c474c34f10e2d697b756a2767f61954a6c6c819ce8b4086187ba7984978b5ced6a4ed86551538f98699c6c5a9296e8b740c939ba2e6b0f)
(k 8 5 14 0xde206128d2027d12e21e634088d0fb11031d3e3b0361843c7e12a308d9e54624c23d267d9983ac0c8e873a1f019a851d354997887a4d7e7d84ac453a364cd1ba4836a2ca782693721c91a34aac74783911f459fb0c4a66e1bdba44e7e1bc394be93388970a2a05ba28add9f9b5173381823e0631e7a8b22a63946c31ea27f1123ef5639461bcdaa77f8dd22a39ca309fc7d27538eccc24d864ec8710ec313d30a3e7e8d89345a061ead29e8992f17151c763e21c2366a2cc6ed3c7e971028da8c46d2e4ad712631b519dc388ad2e31d4d5471f08ecbd1b4b86ea051b51c461e0e28d2e29acf4a32e2a98a9d451b599471f2568f89b93553cfe7b117f86e93313338d1c9aa533f1f9352c5d34306f3e8a78feda1636d9484fce27f0daffa3c6ca79357290f9488eb75238fa8e06b5))
(br 154
(br 135
(k 7 5 10 0x1371625196e28cc326e58d74be41ca44e852a4d1627452a4d8616a6d2d69d94846b9e1331043903319f5462826f212a09f5621868d0fb295281cc60a1c6f99c7d292ab094ec049988da8c9d13b338f84ec7e0223a8ab0c4e8b188caed20e253e223b946b517eb112b8aa749b906106b58f84387d1c676614988b14627438d5c9dc6e3eb53ba9652dd)
(k 8 5 14 0x244be7d14e2a6a79f830a34729f43eac451b044ecb61bca70ceb79ca766612fadccc4a51f99a825b91c047a84c51a9f96ca7ca6470915b3e8e713af584bac274ae94a469f448d4352a9e3e30cafd249fceca093ba1c7e2a14d978ab2744693b31afc8ca693af58492915b3ebd622f70a5808f59590129495b9c99a724ebd50e55c2765f0910e9dcc62a16b3d3d4468f5b7a7a16a3051aa399cae2228c51a9474816dcb335298c504e9a98296a2e999d7c4188aa4e66455473b8f858d245994a27a48c44a543a76e929a9dcc43896218c34cc54af58dbfc3e9465894953e4613a8714f27672f58e8b528c438ff519375894ae91371469d61a12f58d84e87d52d4452adc2dc93588f506b3ec054a630309f54a1335ba1d3b5f10e5289d5bca63f03))
(br 91
(br 135
(k 8 5 13 0x8e9c44e9119f88ea74df551338e9153b90510e2d4ef29aac4c5287b23a6f4e852c7506294206828aa74e214d819291dd22ad07740d16a50a09ae3e0ee8b1e41debab59da762613b2922228c8fa76e24d0a52763a699bba4459294e813b29aead4ee0c34eca451c466e2ba8dad41d6e22535560c244e66694a941b6529d8fb749c96206146a054a10340d35051cea7a1282d04618e7a6a8315059b6a5f294ec0422d3a275024ccad2363e15a6d7391d09d28e3b3b1418e8ad94821d6c28cda83237130751a56a41a2e767739ebb311868d9561231b0dd889034deda8b56929202e7129b6c0d3a47c5ac6cab129b6a76e22daa0a744ea83050552455b11282146dd88d748a16a1bab58d843b0d82a30c31be464cca6c8e2a2351f9891320a40d0e6f8ea75033d)
(k 8 5 12 0x1012a70914e2d4c1a19151473184d2c538da1fd094888290518cff435acfc5053a2763a274275031d84ccc53853cfc1476d5a8ad3d54f1f8289d11b3184c6c4a54e1471d1bc1ed3aa78094d23aa703d8de5180a529d84c8c5393f1eaa7828dd1cf3106f4ebd612eb13a1fc9d6189faae662af5f42424682406132f3b89d29c55a3b3314e29c9da089113a24636b53bc1429d1a4cc82cfd3b098f846cf447e7eab23e9fab46ec26231314d48d3a2d494a3aa53f92320a94cdc8489ebacde13e468ea751e21c8b17c5891a8f0b517e3a58a94475295a83d91d0e23ab545891c251e9d9f83ba7448c6f8eccc4ea8a28c9d8289d8ead46093f253234ec263f03))
(br 70
(br 161
(k 7 5 11 0x28313978a746c9fc4e47012829fa5e57d3b149afc7c57420d6a47da6772f7bc543dce71571f1ce5353a5191853d151314d4e9465f0923691884a5ca73a875c8c53a828493b91c4d1e236a311398ad4fe274819237bd7c8ddbcde13ba08a2905033d3d429cb6d055b494263f050fa1f443a9c9e4ec538b6c71eadd479051d4de10640dbaa36088fd142274572d8441a269ccf56b11)
(br 175
(k 8 5 15 0x1bd3d1c4dd03da767a4c47721e98ad487c0436a9e0a40cf584c8c43c87c8c9d90f4f5cf338083a9cf3310e26cec9da5ef70e71bce2276030f9882d4e26ec3e57150dd0b31356a53cc4b88dd29d033d5047fd262a1f4a9a46a7206ae8de524aea754f398089d0de810b3a5aaf490e5989315b557a4ad5010e5989313d6a228b3d2462a8c675a4a9e0a45487db4c114e559051dea287a76131f27aa29ea3e8dd3947a8dd39984de23c3fdcb615391f292b327add60828af78fd2437a8a524a4d154f3d5ac44528ff416ae20b41133394b33118223c774ecf676819458884e84ed5dfe29e0b3102d61e774e8a740cf6f214f3f12453a74b5182222e55a82ce8ae553c7c124793955a40d3a6fa4897956b50de1bc8f2046687a761313)
(k 8 5 12 0xc3988819e8f51eaab21e13b3d979de3629c9d9eb398fc049191f0ddb88da16a61ceed32f7b8dd25e6e95a8109361da61e2d453a3e5123f1b13d5acedff15055c8d1f05127a8dca4091529ae55ac249da1e2030f918879dc4e8daf58d81a66208e7a41d243ed043d53b0905528891d267a27a8dbfd3a28d232466f56a9e3f050f7a488ad255610eab538ff9581027d8fa8d82454309ca396720a3adbde931f1032b3d55b11)))
(k 8 5 12 0xa6c4c5386d8d8b511f5ac6e06037cce9b0389ca42d5ba4a54d103672528b4ec245063e274a21bca72772f8095f15a932831f0ad9793147d6b3b7bc542829d584e780872b9e124ec72ca6071d081a5dba253132da49922f718645aba18f3fa4bd55b11098b0c439f5460773d5ba7d5886e8ef1b48c9e8585673d7f91510e7d10e1ec9b3d102dd51c7c22aff43c7e39c849de36134409b41b50999a46e75388321f5b27a4d51cc56a0c32d9cb313d481a2a7a8524f315809f48f81c56b298791d80b754a23e2133123f0173a8cb689e98ca38f91d8481f67b118983763621e3ea381ad4849ce4263627616a8394c6c37c76061bb1b28e39e367d0ba1cf013ec2546b108da671f11d8fb9e0214d3eca420dea4e5bb1d81a96867f))))))
(br 129
(br 91
(br 54
(k 7 5 10 0x3d51d1eb5b0838c96a3eeb6b113a48c9ca533761a3f050a2ca68e23b2928d6a22e661bc82a2c6190f47eb6a36288723a21c668f11e4a456d1e4361875459e448818729a3a3c61a5a45a46b66f56c4c276520c623c48a2cdead08b37a76664450726f1312d899bd8623e9b07123d373f08f4da2c1a65282a756ae9)
(br 69
(k 7 5 10 0x9a9b25243d220ba913c83743c2890f3ba44de1298793c44487ca58b770ee4761e6f5291d15d87ca4af94d87899c3e3a6f4ec4c20d228e89d87891252b51224de1e6f0912530f37a76270514a12d2d22294c4d5a1646f10f94c153ae9)
(br 64
(k 7 5 11 0x30882c247486f2f9851ead15a23e8d23637a3efd0ca4186f20d0f1d899d2a526c3ecba2347f9f71b528c30279a61e8fcf5820c6411848d4256aa3105849131dc3ae127b4690147c1a54627a5f829ec06a6105f9e9a486875a880c7499c4c439370524682ba4de9d)
(k 8 5 14 0x1ea5acfca8a7a404c39dc7432c58c4cf24fca3a127f4194737cb439c9d9f8a322624cbead051c6d0fb7a765213b1916a17d5a519187a93b3f0a37d91a24c7ab2d5a1bc89c143793f80cf53b29226465138486589d67d1df72db89648d93f06f7ac744fc6f7a9d32da1929838b104eca61ea380837c752910f06fafd1e52e911a4ea3b018985a8dead0f287a8c5a8de21eafca62648c37853afca6029d13f899398d9114e646459ed747d8c314a39d3ab59f8468b1239fb4711ac313f2791328cb258ad4aba366f94889833e37477d86f61ca489c165a1bc9d15a0fe5d7d8913796ab11870528e47490614756a43c8792df620c84ad45ac3d462d41bdea5d588a514a5d74cd444cf2096874e89ea0a9d4881bd22ad27491a8e1221c899d2a520a2267b43a740c2fd8d83dc3d234ea8d6b1f))))
(br 145
(br 158
(k 8 5 14 0x202e70e19a9fe8116623c5f56a4c479ce7f9076790f23c62d1c87b9c80b3c1ee023d6d239d1174d6e9e15d709e447dc2932ba40a6c5249ac111d70ab4599029da09f441d1e1231b1029d67bec1e51e0b64d408ee0eaa7b758a3fd0f20e93091708c7314f231c7087b8cb751a8f102205ba2055b9d9fd5a26c33cce4ba053ac311d3dd1b5188f2768da8cfe1d46186b67a5caf9661ecd240a741f89bb0d4633d0228cf67f0ad8d8cf19f1b5198e322751f28c41511a487f31d9680d7c4e83ba75ee46d4687cd51a13c750d6b311a828b11fe8d9d8c723ceb654dad4488e11347091b60acc46cfe1acf746ad52e08162a3c2f85f70a446586297d1e489ad5a46cb52f681236b34d88109b5a923671c275d4446c3c1f50213ea207b62a04be879453a6f)
(br 130
(k 7 5 10 0x4fca28bf470fe234c551a7e1f472ab68b1f1d20613dab5ca40cdc7098a28c1fc4097cd6ad8f89d13a28b14b37ad244fd5a1ff5b368629b529958e9094b14be2b4fe0bf295451e274de6d9bb0c18c37b2e9247d36b5)
(br 116
(k 7 5 11 0x2c41ec6f5686f1f54ae5272295290ea9593f4249da56e52fab4dda28b12746d071848a561a069b1913a1bb45534da13b4d4b5ca3743794a4ed35029b0fa848bad3e7628c51ca44798646d473b5a89489996c3bad6761de9a7d20253d193bb754b35)
(br 123
(k 7 5 10 0x16a256a54992b3d97c5a88d16a234d75f51858a0f0949c7c1f96a3953a1f6e10fb568fd268f1c226b09628a49d5eaff13a212a39586d7a89d3745a8a34ec251a4acdd15184ac30121218d624ed6a4ed266acf0635286ea96a227427506a5097afab51a1d4a52746d1f6529094eb74426564a5119b83bc2692ad7088f29484a758a2d43691d366f)
(br 88
(k 8 5 11 0x29547444408db1d2333523a1bb5d52ccc404814d8f5475c22030f9ad044d919a88f5137193a8cf11f8c9d48cd46ea26ce1067d26eb19b3c241dc406369767bec9d91b27e8eb3dba3fc634d80ff1b5186ea051ecf0fe1fd467b8cad48ea5232d294d897464afa6cea4a4375c2c18786d1fd19119a28dadda8849b74516a223c64878dda892e7f21e8c92932d5a6eb848f8dda88813aa6eea3ec245ba3d47acb6fee123a7aa6c424f5a49825a8b552c66ce6f)
(k 8 5 12 0x4044a586a4939a088d8c34ed243ecc39ca526db28a0c26baf5036b0cb5948c326c4da36b58c8f52036d203291c21029da8d06134d1ea1ba7926e568089d396331d29e7d8a3c26572d102102316124256b373d84099431c3f89d2899e6f5f102608fb7087762a4d1e314b50ee4650140b0c258771fa3e9e2532b26b01878a7c6484bd48c90f53e6b016793509d8cad462919314d2545030918a930ad0b2c5848ad2347f5a8c54ad27290c25a823ae55a98e323d47aa126746b3e3f75))))))
(br 127
(br 140
(k 7 5 13 0x274a6afca284ea068f3709d678a574a2c4dd6223ead275d246c9acaca6cdd7f0905f638ad748a5274c722c459467589b0c2766a2744eba40de13a3f43c4cb1408e99aa942ca2e8e33e3eb50c713667a75862044bac43193753e6a18d0225d62430814ec4d6a534a69673713b4b8814e91320636b55f94d28a6f081a687b30e1e9d09b1d5d211e815fad5173d)
(k 8 5 13 0x4d42c4fd4d63a0db2d14739045bde5a9ad2636f517e11b41828a8cb47e8e961d1c74d042c4e9ad8bf17f51b78b13a68f358d92d122e126a30d2d82b142fe7665a5a32d36e98884d94d3f430e3735146569b6d2f58ecac84826e7256c744d903097b896b84c52d48daa240d060a0ada289b5060b5b74c7c729114b69225b3313a4ce2222e5a6f709d24cca498e525872d62c4c8f89d32e3a1e44d95465a3e70ab426d029d1362ea5a21f2b4b496b855a26c44dfa2361eb34e9be82534969ca0ea24a6c9a1d489c74fab125a4b58a4b5c2ad10f379ca23e89ce51d40a766622662ab440a758647d1d2228e8a6c4d1f4451b5f07d74cd411f40ce53a1ec28c9795da636fd5a8fd26c246224b53389ab448a3a44dc243c37c4c878879be267b7ea75173d))
(br 103
(br 82
(k 7 5 11 0x11f2867e8f72289cbde6b1d25a20f2d21e28c8ba7935389c32b888fb0c29d917358eb7416b352343ed348d91b51bf6524d63b0113547d2dba83f6a23963b4f23b1f25a8eb742361f9dd6a9983ba761f355f86e9e416cee8dad56319)
(k 8 5 13 0x63404adccc4ae6a46d192cb0c23a8cd9e664753526b01619b48f94d20e32812364cc46e56dd3a895b750226b017ba0a37446d1a22ed66f1196e8464eadd1fa6345c4446a024adba20e3e8111a195024761e18d17359e91f464236a2c7e0a8111b8cc443f87f1b50e4648cc74f746e7687cd546b50475f66d6e84a602a18fe1e3d41746d8eb744766b013f887bec1357d9b63add709112224ee6ab50aa5b5ba812367d8fb5f9b6320da7d43c8ea364766a7a9fc7a8da84b8416c7f40c6546b111f82a5247e7a1ee47e7b2923e235eb0537828dc21f645d25fb3d0e19e9093f55182c7c3dcda9ec7432cb322e7b19a384f632e723f054082058611cfb192362045a9dc3dc3e3215487bec70b96520be7b1866751cf42a88d9ddfa1164190938c6502bf0cb9493d8ebde6a9d))
(br 115
(k 8 5 13 0x5acf49995d5aba43157e0fe8b9e81d4deb174cb425ae9a79054f5371c25f9f9570a52f9f44b55a8b03f6a2875287ed45374f5fcac3a42ba9d9dcf60e09d4febb3d24e0241c948275fa5f9edb6570f27a26ca087194d6ca5749052ae2da60c148b9bd0495a0e26c9acec4089b95db67ab526a9bc257e26ae914a4149d295228b13508195c16dab51374d5d3099fc6c4ee6ea39358090f21ee92fd1602aa1d3a1827d51afc12974a4d5a4d5074ea2c749629aa9666276131916a708ad099a75c25f9e89d295092661029d294848fd7e51db63214a7f1355aafc518a35a85f8e2814e86f52ccc16a9b9ecfe031d)
(br 97
(br 135
(k 6 5 9 0x294465bb1d14a405037506d2b441d16a594857d47338ec4c568274aa28cfe818e81ed0f192db2920e0b5b8c65bb3b88894a7460a8e6b3d13a4451e13f62ca4db05)
(k 8 5 14 0x13d3a427b1174c6423a82c4d19afab4474da22c871ee8e475023de6a9d0e945a942b5260c2ad8290562851c1456cb423557a3ca5c224c4e947470a39ecd4388b2638ad4987722e6b298c8dd26c36a349590e9dd3c2266ecb4dac50e16e896b76767dab425c8b8cad6222041d626fb1c23aa5e3a8f06ec6c96c4cda13d8d88788ba5052322328ecee6a4d63623b6784a8c8886d43a6d6a4742342d91a39948878ed1c9f9299b863cdd1a5453f43c442d85b21e223ec5b8ea055a26b1905fa3bec40cdc2b6324de22e908b628ddafc4d4a7f1364a494ba54a11118488b1448a26e15691d23b134ed1d1e1164ddd3291ca458daad8f7b4845899a2edb4da38368430c5174d4e862a2d4a82c4c4f44794a22d194ec4e8f1daf8968ad2a2dd15a877484896a8b9ec449c8b4917339ec769e6f))
(br 73
(k 8 5 13 0x227051ba749372fd0f9ec442f8fd8088f38627290f544d01ae8fd40c74232875f88cafc29633139f8e923b3d0f313878bf28c2350217f133893d44ebead0c7879195fa94c33308e528239191231183ab57e12e41d7ead0eea587a2c0db6f2d9534b88b52851a0a1dc7120ac50cab1a881dd8aa33a8e918b0518aa32fc263e1ee913a49e9d32d056c15163a4b184cac29436ab46eac6571d0a574963190f6298489dc244f68b2b6629b6d222d66244b30f68b5297f58c4c388b19a93d41482d45662c4828b1a8ace131f37840b848ea326d07279119308da8d07784b140ba37b84465028d3086f36ab42528c9ca7970ac51f47)
(k 8 5 12 0x7140446913a0a8c8997e729418ea7413abf8c935808c789a945691b2267e914898fd22c754a1ef133748d9ef498884061efd408a52333514b010da52860c64609a43954a4d9b9352941e54a7751dbb11a7852c65072334923a2054b0117e39463a34fd52c4e667d13d94a3a7e9371bb1d1c632232e5236fd1baae9cb1d5293d4042a95a4e8dd23c631fcc319202fd1fb05409612364a5ef43143aeba44fc21b968a5d5fa1cb478ec648c91b7eb748c9367b88cafe373d888e53ac99c1c478bf57e0f3f0aa9079e9dd3b0f46c7e93f46dba3ae7b111ba51c759bb3d8c8b180c766ab5))))))))
(br 114
(br 137
(br 112
(k 7 5 11 0x246cb27e8e8a596bec1028d61897c7d4e13b999f68d2467fcb54a1bc3fe963bcec43b2c99c7d3b310ff9684be933f8891625a4b4def76191908724d964665b297d91147c8fa23298494725b2f29b0925e52622ff99ab40ee79618937d881538948eefb5886f157949ff5d23221c9324916fb1ff335687db2d3b1f61dc6f186813fcbe9dd5c3ba76a311f7fccd3b3d)
(br 140
(k 7 5 11 0x2747da944fe763a875849ec4693f4e8a53e9075a91129c3ed5aa518218f2d528fb222a7569c4848fb96a365e8714a28c80a94ee4be5a88b0c9ea5214a4ebec276cb099193329691c067625e83a965a18e45cce22ab1f65252f2629192f22e52fb247095684692f83ccc45bed4a93)
(k 8 5 12 0x534a6c2430c8f3c9092772b338fe37888a1c82b0c88c24ee59d242949d93755e47498a95d19632d3653010c3829071986d3a93b1462751e5390e6d7f8c3524478773fca4659339da74a58c3409feb52c8a4852ca6bab5166a78f89323e8113a10e49569de121dc4be921eead658a596d9c7537cc44e8835289fa74ad13b093d816cde2ea949d0de45ab5864452917e9d82e9bcc2afe52ad4993f21315222a71271f1230e63ed093bcbd564f1865595a1dcc13aa3c7b8ad978ad4b6522b60a05d49ab453652a5248ea6f468b314b3f4247d9bc518409dc82c455a4b50152b0cff43)))
(br 127
(br 112
(k 5 5 6 0x25f1f23648e3f2d2661b52d95c4429e0a8acf451e2a1ce8b14699cb63731)
(br 154
(k 7 5 10 0x13a1174ba4ccc3e83fd9c28e134d738b10c658d25272316a99c7c6191b5387d9cf1d29b49529095a8b547d3b3121223e889f56a12b2573359c95a2c9b1d07b8f816d031f8088b1fc458fe5f236a7889f54ae91d21748fc75624cc43b9c2668734d253b3d)
(k 8 5 15 0x3ec8f9d3231d27da9c918b348e3ea314e23e6551b04b11d2222e93ea9427612424b5829090975ac163e3ee2a42428e121be0b7b212829f69dc547ba0a426f64be671f809671c40df1f9193b95d2442526968e23dc5b56a53c163e4cd3b8acc49da6612e7d14a939185298cb34ce3f01afa348e8a54f43a6131f06b8f83ac7dd23040eb6faf99f1f0e952a4e631d05a9c68a4b60f1199882d4c739d230c738c34ccb5b69c482946a798c75119593d14a204b19eb9d1112b61905b38a545cb6362d420e3aa516af709d6196b0513a5a90741ba457d1f9c8b52c49239c7b98c52b3c5ac16a3011054e87d2d60f3d9184f64701444296033313a0d28352a2c4e63e26258c8c58c6e0a88ad6769b)))
(br 125
(k 7 5 12 0x46c8c85ab0e372926a2af3d20f098ccbc1d4b55187f2332f5283e98c405ee8d1c2b10f2a509e2ea75561c2b11069d10197a94df2311d0b39354a5f29e8e4a49a8a38dc65860a36090752c665e4f44bd1b0791cb44248da333511970a7442454e6284d4632ad43b2c4cc95cfe521962b67b319784c68f338a91912f52962372661632b47c1e4629458cf452c663a93)
(br 131
(k 8 5 12 0x1268b2748ca224148746566b50ad8889b4456a4d42355b1184cac102b5a1884a0c84d0dcf1b07d2953d8c81f54a4ec64b152c5888b4ecf66a31c2761224d69a1c544255a09f354e843a34a4ab445a932d52c665e1094ee92ad2c4a1a332f0fa4d89bb6861cbea5678a52b52614a41c6556e988ccc3f9264c49d678c75594509d80cf4276973513a3a6221d28cd1474cd54b333e88ca343f8f727506a527a4f562e70734e8fe4451e7b1063590119e8346aad6a234e91d2559312069aad19e559d22ace95a89ab3cab99a7456ac61323)
(k 8 5 12 0x10528c31849a8e12ad09ca06021366f4260ab5052d03015acec253432624dd2d6b2b115978295668722a22a8d4ecbe033308d29cfa708b125647d4f433867a4a4a4c14e1135979675195b1926a4a55b3184c6cae93d2bb43208b106f46a743ea9aa5998b14bc3e929a5d756a0cf80a8c9994628c46944536872980a745345198c8cb84d6ad15ab184c8c65a764ad562ac9345813aa3959572f53825f3ba1a9452a6e4be3731618a716b6d0a74eb849d9c2ad0de4f6463854f1f11f06f3491f41937235a836837ab46796a41a34ef2361cc60a1873b10e08143ced6b1f0a6a96871b18e276a53b91b08d518a5286970c69b37c7d6b238091b16b3b0f7230b59d9234d91b9b8b52364da94ada1ba622f7)))))
(br 89
(br 127
(br 137
(k 7 5 9 0x1114b4368a721c4ede4b33f0de2754f490a230622235964f41fe764ed0ecb23a4fe7b115ac6425b315288894632d3b3d958a703dc154e22c7d37a7498a9692fd0fe8d86f65865cfc9ed754e2625908fc6e0a1173d96d26822749dcc488da488a7645d2666e1)
(br 141
(k 7 5 11 0x294529ea4163e6f07ec14663f4e931a5c3865a889d2710fd5191182a9c414decb05388b9dbd5d214ef54460a2c453962cb16226d6b119ecfc42546445fa424a72ae7e9bc9886f7ade6ce2b4539b48494ea33f60a1ec3d5fa6f0de1bd96ad17e38424a6cdeb19ed24999194f63e3a451a9dea1bd9616b3d0da5286d5aba62335)
(k 8 5 15 0x27b4113a8b09d51ad49a88ba489dc056226b011357aac63a2b445c75d2524ae95b1127e4d6d23f48ba4c542c6a226e7e28e6b1d15a9f915a4cb67b3310f5389ac04f5a09411967f408969fd4a0de3f9f467c241f4fe37d9d624752d15b4d15a3691940cfc33cde5296b357493f8287f0cb3c9bc9f8de1fc6f65ab4838fa0f72d538879ecde9d27e4d53fb0ad67b231454b546a3849b855a2125290910f82a34fd379ec2671d2665896a22cb59cc447e9515b6230f9e8a574cdc829058486f20b09919091b4fd88d249a14a7b16a88c1c2d49d3d87badba4e20fa1e5095696a870da9e9626f6583dd04879471117e90f4ecf682a30a34e843d3b3d7e93f21e9d46c154f2b)))
(br 145
(k 8 5 12 0x4fc9488ea9451ad59e2c46d13d8ccccb514a4699e3a6a226e765b9fc0458a3e1469d2c59e26ecf9a82759ee91d2589467f090abb8482909709263e22ae114f059f83fa7eb59d909498b0aaee10334e8b3a756b5f37c4c9d94b425624d44d9967d0f6b59ea0a3f8a5a949d1630914ab50ef2b1d2295633567c1c8490124c6f8984246f4ea05d22d45aa94cf3f90528c28ab4418de9d13f9996a1bd3b5f0de1bd4e4c56a6d11f8289341602226a089d53cac56cfe7a8111165a2628c899cc51b1e6214e7b2d6024153f46c4ae7689ab494a629d9ed751a212b529c6091a30453a34b70113a2754af5212425eab10de28c9d6594e13a51ad45d94cf66b0f)
(br 103
(k 7 5 13 0x672c49d0b582cac16b119eccc50445c64a39632909b9ec46662fc4ec1636274295ce4989d388b16589d8f89b25aa588ccd1b9a8a513a8d266849169b13a13abfa49c42353acb95c1c88a6a0f2808fe7d5882c63b432333523a88a6b1b1199b88ca34e32b5290508b3ba9457482a04ee20a8d1c4df2b08d9dc815fcd53b0f)
(br 115
(k 8 5 13 0x20a54e96fd27a5889ecac7ed2d0eeb256ae9118a8bf7e90907ecc56b2b8290911a7b1ea4f4b19ad7c58875a6e821f53d9aa1c7ea12e109b95c16fa49252212ad82888ad67e29c24e524f66afd1264750ea4c25d629c4467a4f54efd9591d05abf6233d99d4480899c044cd2e4cc7b4e94b52bf4fa046a8c3390ea5a5c043f503055acec1c6229a9624d5054691916a8d4e88d4442229aa1e671952826cce7d02d50ea5a4a6226e834b19632d6a44535506673d08d222235972b5ac163e3f44394ab50a51ec52a1d6a7105691d264454b335fc1c3a63a4c5290a78fa533d263054692915a52ba43eac6321ec949d2710b1498e6cb2623d8811033113a8d82a9e563044cd061173b4cd969d0f64ad4a1014bb067a8708d539092748d658c12329ed8666a30fa8487d8cac66b0f)
(k 8 5 11 0x88cd49ec3ca32223d6024fe26a51fa52ca5a9456a5cbf8387f0fd8f8fea58989ac4488d048095a9708d89a02a5879f40cf11519495281fd030515a828679ec4419c7188a6c88a960e1158fc6c4fcee3f622a58987141446c7e4a4499ecd44667e8dc448888098e6a8da8c1357ea3a613b9373a622a587ad44067e22c8c88b21e2333838771d69720ebf0fd9e8c78386789cce3e2b44b8c17e852bf5174114a2c5139f880cf45fa94b19acce1e4244cc56c449aa23195fc1c42484b8484c657e15b0937c4e8e93)))))
(br 127
(k 8 5 15 0x2c428ea2659319fc3c6593653909262464fb49109a0b2c84909a494e7b51828d4af544586424444c338a9470ac5272b25e9e8b18e95b1c45694a4d2122948ea12b598a1e3e3145260f2f2561d60ee914e16b5157ce1268c54fec64fd0f3d888e921c51c3c748b19ea3f111624d8872c66b1d7a8308de1bce10de22a1e9623b0197a949eac527330e94be220a551c3c4cd265263f150f7193e85f1e4ad4589b27a88ccc9e84c51936a1d36835acec162b58c826d6a26a9b52bdce914a4ac835189a9c2f726ae9539ee3e29c97ab4b115aa3658809861e52b37a9470ac5262c442546c5051b1596ad9686592eb511970ac432d5a58c1c525193e9195acee7b2307bd35112b54e0fe18cb54a6187db2c3dd3f1ae224ec7eabab53ecb6a507b9f676a3438455191b5c2b10fa7e888b1519228e145a952713)
(br 145
(br 135
(k 7 5 13 0x444512d4e115a226ad55b145a91a95a52146c54a531a6a3a3a461cac5163e7bd6c569c4589117b8df0a6d1ba5295a424a54c44b93b56cf51a2958a222a570a046e94a5a4a0c247bc455a0aa374f26328242455888cbaf96c5193b30a044c5eeb5262a54686f44d3170879424a51133e91f84aac3694a659bd8b5d14a2d6b50f6a70989c55f5acedee256dd186f71967ba12c55195d53c94cf56335)
(k 8 5 13 0xad1ba0f2c541aac9a9ba2055ae926e0a2e93f89314449aae32b114e2b5861c2b149896d24a6aba2351975cbca1cfd565349f94d529c4529562ae7f1980c4c1fd620634b94a20c8eb1a7852c4ca7a8d862c48cd3c4656244c7f3f55bec24c49c26920a7a1c265a13d53bee221113da9c848b5539268f9f862cc52d44498a5a2b537889465e11515a96d0d4f5f18a4450115f2d8e2ad10142529a1ad54e3f24c2d47e234419019aad49e20c308fd4eab8fbdc30e5a4250257ca51ee529133edb44bd4add0975582f9dc7b9ecfa3dd2f61ab43de6299d34559f646488a32c3568f71ec3dd1aab5acf47d81cd1e8d25ea561cb6921bb1f17c4bc9b7bad47b9136192d4446ec7c5f55ab489a223ee5aa5ae8f70f647d562adeeb525a7ba949e86d238478ff5f0c72fa6ac66b07))
(br 151
(k 8 5 12 0x102528a5b18a558d56b50a4dae864b666498a0922446674955c244d62a3a6224989330d3f10649987119d8b52ac931375192624d4955c2656f71163b94d21319589434cc5a888d0c62cccc63f063a18a187195c247e775585588d1564b9a677110e2ad1262323cceceea522256a3d87071ba376125746ec1c53c6484cae224248cac59613f8cccc2951199aac2951656e6693038aae2223d5d5694ac39dc3c2445b1ae1242533518888cc88ccd4a17f09212b112d3f692526661fa1bd8a45aea95262b449c3c2b6129693b879c44449990e8121e6f568772228127e96d254b19385862d4444db5d15a15b4598d2421c738889ec456a5254a8d06ec2511c2b145354a4cc37a4d8a424b14444696225b0962dc4b229c1fcccda1bca526684d96931912d2c612e12ba9695d2770f45bf55713)
(br 97
(k 7 5 11 0x113069749ee25e1f3b21e749071bc9ec3d564dc8741cf74dc441eafb0df13a3913103198e92b1030f2930725af71fc3a60e575072673f8989fa5a717b92b3de1f431137d93f87853e7b4983c6622ad1378e8f5878318f30f5185197d071eb0f0f51c61f3b7b93b27f1112d51e93291478893b87c6626a5)
(br 85
(k 8 5 15 0x8b9dc54a8a3e47cf59985f22c51cce770f17e518a3bd45194528e3253deb2b7d884bae3e13d5fcac1b43ec9758cd4a52f9093ed7f431062fd2699cee0e0da5320d1f1c2388389a6673b87ca47e9ee28c498e143c7cae8a59abd61e2674f14e50e1ef57dc7429e7a575357485f4ee0e22b3513d94cfc2fe53077d93f13f9e94ca79baa317e8a94f0f07117e589cc2c61293afc1e561f683afc9aa764661e83ba414f5f7d93f87a0f3d99c448c851c3d8a43ca1c7d4a24c969faa58e884c7c11a731f8310da3f43cfe221ef4947c52a3f1d1096e9098f85f08c8c457579fc468e0832fcfc7b84396d267d1119fad443d072fa2e7713)
(k 7 5 10 0xa387a26a508f8daa37b8c54d4374eea514733878a0a8c3f8f794a96267d14a8994315d8ac444563f137b83f15d88ab4898899de624fe32a587ad4425ee17f0910970ac4ae88b7ea96262fc8999c2fc5fc7e0e0f258b2e1e294588e15296e2643e667d22e7693))))))))))))
(br 86
(br 64
(br 139
(br 140
(k 8 5 13 0x9b20f4921e3997e6dabc87b9c2466f6d8479bd7f03107a48eb2fcdb5790f247097381bdb72329b3781dd46da5618e4d89b73c7462a8aa592892a9a87a94a6c266e7927e1f51e958294f29b5148ea764a29488d154d9bac4a58e1295f214b0729b09a493f51622394db0fe72a1c37a2c166593f8849fd1aa32423b86f3e93f2dd0e9d1168488b4762648c91cfdba3743e91384d366e8f8186f29c1fd45899b68d03e9f34b42626426068f07b8990729c7b90a755f472064853640d3a36d4e2a2eb3fd038e94320eb31b67fc0c2694e164fea30eb3fd4e1fea3a586ec0db68d1633ace5518ff41e9629e429ba2c7c1365b838db0df138190729dce4fd0927e84a5636ac4a584b4788f30e461371f399e426d3f48e062fd138393f41cf2e5a28274eb84b9c50e266ec0e3b33)
(br 164
(br 138
(k 7 5 12 0xff41c5785b4ecec39e0a8b15e0de8b2be562be461172b15f2346d7c13b1f7fb144584395e5b09188afe0f4309b1bc8396c1fd36e70e63fc8f379068a1163b1ce61c1c99bfd2230cff529e452e3e2969594b8f9e5d6f914b45a9a4c498bad2b29733b58f991931146b591b2b0f658875cdcd723af931262eb2d646cac5892b35c8ea230c8fc8c88ccd6e52c88afe8709)
(br 132
(k 7 5 11 0x52c9ca5e2865b9e6e20b648cf29b3a8b716e9b58d144e8f92c45ba74f652cf9286a32c470a75670513938458db60a13ab1cc69b4717e1c2b31d67516e2ce86b1a2943a6ccc378e628e4628c7b70824bac392c4919e72a10e2fd66492c4918eb959e4ee40c1ccb575cc60b51)
(k 8 5 13 0xfb511233794d2c5232114d49606ff18a58875a6ea305136246e14cd4637492b9d2223cb1314ce2063d266e745853523210f66d8b337c944868707578b7314489ff312425b8b3a198b25122af8775b8eb62c153a59050d3644d6e75544818ff92b1413c829fd36266eb4784f206af1666e8a481a3cde41a28838b78fd1437a3f050ee2d85b14e3f251ba47d361b4eb5b8dd1ba9b0dab737ac473a660af92d4c759dd6e9d2262274d909fe44c9ca432382b152215e29c4c1454d94d631114b58e3ea18c741ea214d620d622c967f9b58b25529e4369c231e620b7988a52742dcdeaf92ce4758c7898eb18f1398863c4e473fa389109111ac527672274a1b135d9fa5e44d4318a793844ea469725053b1e7f058f875cc6a253666f9)))
(br 132
(k 7 5 11 0xa381cdc70c4cf9227071374acf61c32b15353536a794770cdd677913a47c3ba269d599c48a83f91e104de18d7f338188aa445ba763edd1052671514682d451a29c75cbd054d93313b135b8a31154cd5151a0a8d146546728da469b20a99d0dcf31)
(k 8 5 13 0x889f6444fb9bada0ff8fc8481a224463e11f5b905629062679aa8759c27fcec47470977474830f73837a6c4d86d529e4b893f3ae3a23aa53ad412490607510eb908910fe9f9d648523379e48248cafd04b258c4d93ab348dff1f9291321ee747c57a668f96663390978f2546735518b2125617f2bb6c544588fadc459b49a234484f247c63439166d628712869f93f8f95e3ae775d8ac954a47cdd1172515e3b9369d15e1171114f1f2bcb315488aa8728e54d923558fc841ff479d81b4e589ce63f257085fd1c91b0c379d616e6f8990f9dabc4e8899ecb62757e44c73274af20b2353851e73132273337c7e62f9))))
(br 124
(br 143
(k 8 5 13 0x2dc9b28c26dca7f1b61d62a0ff4713a70ade274b0c58a86dbde0a2dc46b6ebe5b0c54e89113ac50913bb8526bf0bf1fea331851d2fa8848a34a39fe869313a4689fc96064c61eb78287b8eb25708711fe7f126b743c240b2671c51a2267f244ca5ac9ed4e1e2a218b2b16edb9e9446d98c7ba2644e7ae113b0591a9c40e4a1370320648b2dfe226b76d884d4d330cb62c4e5e40c338d7531fe48606630f26da34144f21f8919e5964f60640dee9b21e5990343e129d15e3c8778a8f732d362270f40c7f4384695f3d15f1531a46be24499936e51ee1dc8d24627250911673389a073d7089192381a6c4d96e84887a9dc29d0469ce26227158494e15e4ea13132470392a460a6f)
(br 145
(k 8 5 13 0x1bc44d3a3dc65c3e6221e51e56899bc46b2d4f051f618c9da6d4a30d411059fd0c378c72ba48af4ee3315107979b618637bdc9f93f7bd7422315222f760ebb432260de57a675faecc4ea44e762dc57a9c4e9ee18a9d40c4d98af7359be0a06fae98a32df7471ff332723fe261e8da24d09aebddc32515e26cea828c383a76234af09b1fe76c318a4d89b659be620fb8aa069fa0e9b10f989f6828c383adc828af53a35224fc933ec53c144fcee3de764849152c53cfd971309fc65867dc0dc33d)
(br 151
(k 7 5 12 0x62c948a8cb84cac46a22db0cb45696931195f919232bf4988cd2d96ff1339284cd96235274b18abf45c1c65857846cc5275b05f49b2d160df3119657cad4e4c6121c31999c3c5b8934557e15f0f5391518ebf11a1233d6595f0f45865b849322ab7848afc4448b2c8a90536ed2af37c4c89a3209fb867b312624ce0e84c943788b28dc3196582668792dfe22fb)
(br 157
(k 7 5 11 0x8f1969b11edb2274b1ee11f5f6d96c46470c4dbabf1197f899b1499c660e2bc579fe2610e478ff03122cb2bebe0ff1348444e42af2442435d899fee15f89ec8452887a7cac9e915958a599c64658ae9fc19526c59e8528f55d46cc61e8b090b851e464fe0ff13a58e113a871074d93c728932467e46521819fcb607f1c2dd51d3489a331513162931226793fcf61ec3)
(br 153
(k 7 5 11 0xdb11992a1e36cde43c87b6d472da1c8a9132964a0b6919ed7c48444e32e5aa921a694f4fc7f9d4275234d091b2a1e4a242e19ec0c2461ea3919b5890c0ea6cb0cb41cfb39489c268e21c84d1d1e187131c2314e143bee7e21ce122a89bec8d7f843a2c4693a5911e7089da6b74a6c261e93)
(br 149
(k 7 5 10 0xa5cfc1c25f5fa2c469c3091255fbec88887d04de44d1153b6c70a0e0e136a3c2fc3d2643e225453d27a0eee1379ee06c32220da3a87bc3d4e4650f37b2c7b90f2426f3dc0e9a4fcf7122318f7709ee4a103144b3afa3498b1481b867aff)
(k 8 5 14 0x27b3f20661c1c022cb365a3b867a1c46ea7ab714ac5a0c4c2467a1ecbf7b89eb0c7f89161bee0e09fc556f090ff469090cb2cd2cfb1bd6e91212629b621257cfc15e919e84e9668f4b15e3b9bd6f051867505f9b68621261d0cfe2958a3fc52e7ec322c9ca7a8a9941febe6f5ba1c3796e16f3f3fc90aae7fd4c909435f82cce5ee4867e16e922733f1ca9fb0eaf47498ff2421227fa59ca59490a2e7f4765b8627250cb495f61874b11743196a19430ff5ba767b198782db0c37abc21ee14988b18acb7fbdc8782db0c70bee7e3fc19c7f4387f2db0eae54c9129637bfd961bd5f3d1862fc6f4e8bf17f650dd5fa828b07f2db0c9c83f9dc5fa753fabbec5fc252616c52d17411ca7fbec489bd9606f82d2c538df2516f0957d1e2731)))))))
(br 140
(br 129
(br 145
(k 7 5 12 0x1090fb1f146db0c53e83f1872b9d93315f373a9c28f08f5196246a4c748a33a63e3a4fb0ea0ff5f9db0eca57a6c589b636cea294b111edb99c942731fba875589b71d08f5193f27ec36d8db0be07e7b37a74424fe9316a7d8e984a424247d1ea3c84abe8f4d1363fcea3148d11ab326e762749b16e4d93a238e87fd347fcdc358c65f13626c93318f4fa15e9b0be5a936249ac3d8b57f8dd1869bbaa8dc33d)
(k 8 5 11 0x4fe8f2b26652c946d8a7d7e6ea38eb36c7493683b944d8cb589d33f99d149989b9f9374febe29e3d2d4fa16add70cf44f56a3ac9c9642fd26b108f2da6cfa494a2ce54a4cc4da942ce7a4ce7255499cf539b89f5ce1265913751586dd28b330e75989ba3dbb3d70cec1c245cf5661373d9f87b24c3d86f5ab849584e9643dc266e22c3f1168f1091fa74df47a6bfc318b730a8a2c449916db13f6d9ecda1ba24d6224cb76d89359986662dc49b6e3e28add24c6da2c498a27b2be8e374379bac31d659d1445ad67a17ee71c2931626d226589ec4995e2c458a266f3dd349d9964ee9a0b69b9ebad3b1d))
(k 8 5 15 0x12632e0f2f0c24e8e14c67a2fd26ff1254f62243c4fe0f474985f85fcee4a21d9649445ccc2be9e45cee930710e21e6621e2232d339d93b95c3dce4fce139c24cce2d4fe578b52be43079193d2ae9f94795b9c309164697e4ae12930515c261274b2588de127094763e47c6f1e67acb7facc2d622099a7b3b878a583c458644c296230f20e2950788b0e5e186791f6a32129d95f4fd1d88a3c16e0e9b91891c244ee0e1f73d9fc4446859a35464ac45d2d234db2dfec722a9188dc5451c8dce4fca509365c8df648cfb2664864617e939798c494cb99a261351388a1c91831a4c498e746a2c4991a7d9993d1f64a48d6b3b83b9424c51b9d0ea68af24ae715f4d9787d1465b8e28757e221c48b11d6e83f23d4f9fccc23526c30eeb59d82367f110875987d0ce8d51b9ca987db1a7e61a4dfedb))
(br 132
(br 129
(k 7 5 10 0x70d1eaa82c449c93939e86375c239c5fa8ea31b16e4dd66385ff1f1ee1ff2b598c36ec745996e5fa267b8f717ee72de3a4e49f93775a3eb7828f729ab37fc940f663588757b94d5460a2835d24a8f28a95a3f750ea4ddc2f76e80ee6eb7748b51513db844e91a47c58aa24e9ecb7051050df5f4d8f720b1f7082360b5111f828a37bb84f613a488917b9bd5e6b15eaf933a6c1e9323)
(k 8 5 11 0x3fc47d26e722651839e66b72667fa267f2fc5427492a8e362a71f384929c32b7f846c14c3899ec659fe12617e66b72669b438e73fca28652fa4cc7070c639cf632c515ff050a33db84d62cecb15e4cd266383c8c3ad139787b1363dc1e462261d6461868fa89fc91861979233ae0a8d0ff16e2a1f6c3266ffbfa6e22245050e248d36ff1464da1e3e1227f1fe9b65b1c0ff139c9c24945050e8293370c7c21e3e4144da1dd621ce199cfdce21c6f46c444df2b0cb929259989d51430c9656e17f874cfc4ce0f490af4d9266313626cd7050a37f89d89b8646b3))
(br 116
(k 7 5 9 0x18f3b30ce7127230e70e77f9bd664f473c6c7fc842d85b6187bd7cdf238184452161c1c4f623036e8c71fe6f53a6c21c914992304e9bd4f1f13a44d1639c9f9231199c3db613799c4445c1dca18627f3799a7b1109eb0c4eccd2252c8606b7)
(br 60
(br 164
(k 8 5 13 0x36c2cc7b88c0c36e2a9fbfc4fdfe44c3fcfcbf27e4fcb6b739e06911ce4fd4d7f88fc0cbf31a94315fe2ce22244b3828a511adb8a8b71110c72381a6c44cfe1131fbfcdd1450b23d314d72381a4473a462463f7fa964a1ba2dd4b1129b23091c0d8aff999bc3f8dd41d9641418e07252061b60ac522673c55223142cdcf1552a2c8a9218395f48c18b4f1d6be2dc632462969ac57fc860640c9b05b83ccc40cb64dd079d98c8390731a1e22c3)
(k 8 5 12 0x8f1646d873996ff43e564f44552259898751671139c738db39e2a2cc47b76230f999bc878f73fc82b16560b373c5426d97210e74dc460e39d111fe89c7722444828e78aa44b28b1078a88396c8a87f6ea0e8788b0c4dc46cac3ac8e22fb0c30de31c8d8a134b71867d9044868a11a913188b3ad0f3d8882dd3b518e823c83558291d294297139f9d65323e818379fc62c3dce22dfe8708b15e9b8e8db0de6b4ee4628c45c74234df238789b14a614f5fe6306f8189d2c8db26c758de418ec164b39))
(br 156
(k 8 5 11 0x43c81cec6d852ace1e40e762cdc32323e36d6618c46d0e6f4d859cf5c2ff09348dc20c57bcbc619272387826cdf238182cd239eb844f526bf7fc844d89b819b626c49936eb9e89ec3cff1fe4db1cdb98c7446822e073d48a822cc498de6d11ab592c1470891a9b314f61e43c628c370c8e062dc18662266930b3afa47039eb85fe02fc8c49916b370cf4818c37b8578fe2dc5f70c8c57bae7a918881ee9a7bb1439c396072370875b9d4f3d13a0b7709de7aa0c4c4ea7a48d133dce753cc60a21d032073b1c222c9fc6c70cf56a2cd3b0513a378c71b76d0e13951a1cf3d5acfcf611b3793a9b16a44d168db8566ff131829c2137031b61bd230522626d66e1359031ee598b3329135abfc4e91b2756b059dc8e4a59)
(br 138
(k 7 5 10 0x1fc23566535436dd043fbac6da36e708b4993b099d0d268b0bf45a462226dcf0711f918af47db648d3630c6f14d3e86d9f62271186445056da36861bc0de9191b1d8af724619c49bddb65982ce3f230de63db5362458aff)
(k 8 5 11 0x12326e1ee6295f2b91c0c26cb7a683de874d05b6189d2dd6b5f91c1c1169370845870d347f031ee45a9acb37bfc3164618e738f713ab391d7e0e46d4123e0f637bdd8a3dc48c7ebf238187d09e910feb31c219ce13d91b275666f7fc94709d6928b108d6386f376073dae82dc951f15e1873b385ef2327a58c1e8a1173b1259dd0c3dc97a2e8a0e47d5164b5f1ba494c3a2d660fa1ed173d81b847b1125641cf71d6a718a83d06420b383ad45b98a2de0e9d9293112ba58c59fd043867a40c6f3153b25898f71ee8d24a931362ddb73141c4d8ce1bd3ab38f87707748cfd070dba18ff70ace3618a2ccde9d07a11b1f6da9c1dcea08d9be06e12de7a4ead64705)))))))))
(br 60
(br 124
(br 97
(k 8 5 12 0x8385ba6c5f43cfc8b9fc5b855d0c9b3883fa44b616e8713343a6c9a3ec6d9f6b71f6909237ba6e2a4648cb6cf7a8843c43e766343db4b690f2da467b1113f24a710e27b5b93321e4717c6f4586f09296e7e2671387add1943887c448b06d5293dbf8dd51a6c898fb44e522dc899bb6d9ea44fe2724a4751350e5516e91139a68b743c251f030de51889a942fc1d1648c9b1ee8aa066f488639bc26d8e2b8639234f0aa5121a1d21478912428c8717d88b89a94fe77)
(br 55
(br 153
(k 7 5 10 0x26c9727a6dd3c28a1c48aa224b2f36e2a7114a2952538c843f8a52585b94b2d908916d88d9ec0c6d9664547543913a689e8b47f88f89d5c439662cc4d9b4831fac8389ac27825a1d671f16f038493418d6e1ba6339884a3c9ea464626ca51368d0dbaba3c96294633f829a35665b2260b2288da915b8972ce46cb)
(k 8 5 13 0xff3ec4844da46564adf74f1224d89b08d6dc7c9a36d5e3fcfb6593d242cb29f0f0e221f2f55cee65becc75321e196ff2ae65a330f95acc314db7b8889232f25f177d8909671125efb23e97b2e1f4321e32e0a1dd257b88f43c911222dcee4304da450f3898c4e996b3358fb0b618f4121a3c3ed6e2dc9da7a44a24664323043a96523dc7b957949ae460fea57d8a1b6c96a46a58c9051bb212861b743b684dc852952c95090fe6d90982a434107f9484dd3d3a918f9212130513a62bfe5643c95a1eff0c628c8c2568fb2d1a2c68d91829db56e919ec0c659094be9245d2fa09199e92131440cbe2d8b716f033ba941dd0e8d22231d2111a7bc0cb2464c7424ee8f242818b73dcee8b2589d10e2962f19157928878aa356621d151ca1c5398188b57ca42dccb45a44ff13))
(br 69
(k 8 5 12 0xff1510e1ceda550877d892cbe67091ee8b85b9c61e2ac21f1155bec87b6ce643d667721e11f0f3d90f6dabc277073ec4ce767b9f7114383fbec94a7b0f5b8b72568ca6dfecb27a08f3f45e52047d3e32db998db23241eef2927a5293d7fcae1e12b38ca4a590c0c848db4547f1ec2b8f621d9610ecb3f90f10e7fa1a35223144692f6d9dc465b6af5293b2662367b11558529fc38a7a8aa44455221c4cb87cbc40c3fb2ca5abd221c4cb2be65d2e1f290929c5224654b2127a3144d8184f65ccd6f13)
(k 8 5 13 0xe2ab0426065d5ba3c949fe31d0f3b8b73fcc640c879dc7f92e25b295298e0e14788a5b5908f5b9477fc2440e52a5aaa1c1569716e7f12e55b1c5b88f1eccc4688d9d897318f723c8fa35576d2a87b22646aac7f89987f8fd7e061ec7789add2218aff36c1dd6e468db81ca42de062be9b1462fd2162c0dfe6322247e26ab5283a8c61232b3dbfc819533b87f8718fa44c6b722647c47c4d6e23444d1a5b12e1ed1a7188aae12234469c43fb2c43cee23d4f2a70f9483ba44a225e9131adc9783b9224b9c622ab7d8a8a268d2264ec7ba6a3c1d6979c4dd4692d524dd23e560f65ba3c3ba36270903b96c318ab43cee71296b346a9444e921c62a4d9110fea52ac52913456222d9ee8654cfb23f0322a819038f9117d9c43ecef135ba462e53))))
(br 114
(br 140
(k 7 5 10 0x45c99933888a511edb2762e45ccb94c0c5592e4a54afb11332df71519673823db7330c39488f11f37748a325c8f6dd143d87b6188f28cf6064f45bb2df72311e0f655a34247253d82fc8d569722e17d564cc88a13255ba3cc245473a3439eb28892f46a1c47a224cdceab3e88d11e3f8e717f3b2ae67112268187339e67170559dce665cbd1707)
(br 91
(k 7 5 10 0x4da5206f28a3e470309b91836ccc91a66e77f8479ec28b2947b6d3d81c942950e0de7746c7c81838cb62e4a4cb8a88f4bc28cf646fb24a234749338891781a3cc209b430fe92c0c23e06295ce65ccd1707)
(br 161
(k 7 5 11 0x81a7622ca2c942074592ca5093da5c31873c7d4a20af724ae709290c8c52c5cde9b25222a7d30cee20ab3378c722683cbd1641d1f9d88fceec20c6a32762274594a0614713849ec47dce81ace4a8d11e838fb3791108b9bc14fb6189fc143ec1c88853562971ee1325738589b449503479ec22e2694a962e7f)
(k 8 5 13 0x47c968a58b9094b6264ee3e61117150c391a3e22c61c16ca40c3dd033ec7c48d87139492b4b430e2655e464ee576d26e9dc7e2b491238388b18db660dee0ff2922e2610791b1c29a8d2e0ff3ea8d672522a456224142668b43852ccc7f112828491629aa9a1c6392c0dfe14641e0a2231f55cc71b08fd15fe45482c7cdf2b73838c4481a2c88b0c52a3ee7111454fa18e8d0fee745bfe764ec9d9868d0a53e98c2962a495091ceff3191f829be462c488a95098b88fa948ab0c61a342ce522cd3b8a91723f1552881cec99a77158889ec0dfe206659fd1622f1561a1c738e73e873c553d7f98c3de2a828b311f95c1425cc63f7f8b5a962e1347f1ef21919bebe9b))))
(br 144
(br 140
(k 7 5 11 0xc314a4cd170713d81903999070fe09b479469f0361c8c40d0e32d0345852dc421d660de8712ec73f87d9ea2ab19295f14a91c0d86ff043c0d1e26e3e1ff453e9475f4eb48c4e86ea3e8e7b43c91bfdea2c47f9bc41e669b18e9990362a2d4b17)
(br 98
(k 8 5 11 0x3fc226b77589b52c5c319f4488a54d8910fe26a6ea6c30f60ff4bcb4961fc92a5c4d1fe91b2ea66f11e26c4da466f0de4db0d4a30c6f23e37936a55b9dc978a57f8479ec43dea4da962e3fd2523cc212531a6c7ba2e89929878cb7fa1c43d461dd2eab3e8879037fa5c87a2625e06a529e23e272337b1c818ab3e9ea2067d20ef5258c33d4de41461afe5fc970744eb21138a86383a456e30caf103a4ca440c7689c5d4a8b)
(br 56
(k 8 5 12 0x7f9f41dd666f0b3379d629b29a9a1c55cffa9b0c6190743cc20df2359861bddb622621f116ec5443e2a63226ab21e30d4d162068bd1430e462ac7b8ba748b892b6def15a48db2948bd4c4d8c33b903a9d9c5590e40cde36c6127666275865f206a791361cec244ee10c9d9fe221bd860ac3d3d9563dd130973dc0ea68b94d0c3b8a51866d0c3838c3369171b6875594830e1e1be3e916d82e90308743aac1c32e231520e4ccff8aa6d16b7)
(k 8 5 11 0xc712981a1e8b10f37c8c87b0c0f54598e7b4787b162dd48c5c7f83bacc818ff65a2d0e23c2cc59ac49a65bfc99967233787f3fc7fb1c48d2981d4c528f7379dd86116f748c22d37438b337c5c9186f7bb0e869b11e7594a44c52ccc52c94de43c274bf5361889a94e945c89b0c52c94ee2942f86f0de6d1868b9de269124a0e991c4443e2677378a7c75ba8f6d90f41c5594187c4c878576530f89abc87a4a0ef491854a4960f030ff43e2241e523fd074db2d16b7))))
(br 54
(br 139
(br 140
(k 7 5 11 0x22c9b1168709b299331375145c7423d5612c9d0ce3189d25d3d0e7d06f1f45b8df4b4d85187fac6067d166275ba6f438b70ee6da951647037a2651478eba2844cdd3789b545165110e1bd36b18e823c72ab13a4dac4fa22d1308e1dcde2663b4dac54b390c618d624e91e23cdf23)
(k 8 5 14 0x22745037d2d364b156379dc31d86a329e8d943122779faa3710b7488de0fea33eac461a0657c0ee8f81adcba52c61c1c51ecf03a78b70fe56e0a11f5163b0e472d0319f47fa95361bd0e4141fe0e7745c5445a5e0c6899f43ea8c8b1133da3cfe0c70726ea2a7e454ba30e470515f63cbd362468f5bc443ec89c0d6e206a520a41606396291316f119984b5f73711e22d6e0de634d83796e8714a9b58c96a22446296f1316eff8fce42fe0640d1e40c40d36b3378e713640d6e911030ee7e26dba8f2988f2967f136e70a559839819dd161224dc44e709b2de4b03059c1dea7385b8188b20640d8a91c8afc28cc37aa1f4b11622d6edb238b721e2fe06c539c738b30d6a581c94445f6dd9c86287b1dd6e9123e30cfe2ccde9b296375b68f9188722d232969ca0e7f14a2e88f11ec72db141fc8f81847d14913bade2729))
(br 129
(br 148
(k 7 5 9 0xb136c52888ac50e7d3ec2fd0f3b9b60bf071edce8b166a39b626c8f3ee466f11e3783a964899bd8a3a437bdc8390710f3fa8c441fcea57cdf234db0c7d93a30cfb0a6445867b488c347c6f18637a1d361fc3f86f2961e774588b1f7071259fce426d8637c8d1eb7)
(k 8 5 12 0x46c1bed65bc141bc9fa9b716284b5bbfc828de0c67d58c8c5b93f619134fc89d35fe1ee56e0ac391cb446c3790e82d44fe41413e4a1be46f74d9235bc44a89232268b20a2de46c3a48b7145459d43a8c36e92d0de61c8cfe187235bd4622e9116738619167b116a50de43ac6a21fea5162630b18888b7fa1c8e8ff3dd1644426bfeaa6f4d87bc8c378378e58705628296666f04760b5b928c52b69d89b0caabec52874a961e23b0f9fa2d6f39116534fa36d251f4a58883ed35fe3fc7fafc1474f27f334bb6c6d9167b8e923063162873e9163fd2337d3c5886f1f5138886f91cce9319))
(k 8 5 14 0x2670f197130a589831a8e1e7d1ee1171187871196c589cbc928fb22e2241cfb9492d23e0ee8b83a272905b3ec158a1f69722c22cc7398caac2673f4387dc4c1be2725629134fd1f8cbfc2acfa23c6337c8c4a477489161f68f3f891c942573f43bec47c1c0eb337abfd36c304d98dfe26c18dfea509b3b83fc45961970722aa5445ce26c65c55fe873e9191157fa6c83889c661e7f91973a947b4590f20a87b9c46c88cac9a48ccb8cbfcdeb3097948459dc4392f117b93f0778ec948e9ce23e226191345911116299dc22c533bce64b0f5b81448ea31bc37a5c5ba3c06f73cce1e7f9114ce268b0971471592dc632db)))
(br 44
(br 109
(k 8 5 12 0xa2c452d0c39592389c54599116e8a2c949b3903dc9586378619ecdd3a88b22e7511e1dd226b0a3929873b8ad2427689a3d86378445bb3b30891cb499923a2c45593a82688fd062630def498a848ca448d154893b4938d0c48d2244d1f46925038976529123e23c6fa4c8c9283aa3cc2eb8190514505547db5bb2911e5b6732587adc998fa518a37f83e88e22aff46a8c37666759173ad2312363d1d290c7949ee067fa3e9319)
(br 89
(k 6 5 10 0x117319fc18d0e18445cc67d3fa349d15e09aaf739fe077738c67d588739744ec718f8ff1126e28dceff266266ff2767f83a2d0e2372320649428c64ce40eaee71332935726bfcde9b)
(br 99
(k 8 5 13 0x1d68d26c55c4c7da0e41e5f191d630c81b76334718644c83c7e923740fa8d83aae5230c2ae12eb0ee61c1e5e4cc376722fe93031164d071235ba235d7478b97432e1e2332920b178187708d47cbc2351f176e9bc4ee1e12240cf71708b46aac4a447d25452273da189b23e32c383830d1e7f07f47c649e9132733d13b43d7eba8d6e829a443da3c43a6dd71118a314a3a68c50f561a6e0eff04b618f61f43e861b76bb3b5183787b3fca43793b3886f3b86f65d0c1fcc6378f6c54887b1867f0963786f21e1350581b0cf68d4782887f3ab0d3723)
(k 8 5 12 0x24429b19898319fc2ea46922bca3072262868f8787f296af39c5365313489ec5b8619d4fe1dd22dd1ba0ff07738dd3786f0e2e74688f11f07374479bd860c348a1e235ba1f5d71111a45c2dc1e334743832d225121e3088f11e9161c1c14c91bee7a45c7dc8e8eeb5b8cb4cc9d86e9d4879ed1e7f18a20a74adc1fe221fd6f5f08e8bd0c74a263dd13144df4d22e1ce7b0fb3fa1e8e10e319cf5f0f631d0e223a4318865d32d6f0794a451703))))
(br 164
(k 8 5 13 0x8d2dc3d956c71058f8637facc295ce639b61632d08f3d92d46bd60a1ea3fd4a9708abfd6628db68d31c9428cb399852d4a18c82b304b52a6cfe1eadb0a8c0cf6c747c5c758eb11a637389d4388d14a4551ae71624cc7f4698c258be31863288ff4cceb1fe2a875988718c234c66b1fe4781fe4b4393331c667623487928f58e25c5590f1924a828b38aa35b67d04d9fcb62a27f0fe8d1ea8f918a308f81b75b64248bbd492a7b111518493d8cdd491a2e83923a1a7a45d0511f07a8cb58ec3296212e78a883c448cabeff1ce576230307fd2e364dd4b8994b2cc88b7489a9667173f8839ff19125a591341cff99909416ea3d2567fa0e3fe322962623d332a2db8bcb58e8b)
(k 7 5 10 0x2276121e7b3748992b3761f0914a2dc4ae7723b088f23443a8e124b45b90f1174888ba4b09d30f45c0c458ff889d28b858a6c494c21967d1ff399ea34c6273110feb119684c54748e71fc74c3e2a8b43acc7b91124a546c339468c30bf33222e911f4566e3a44791545c762645d1d92c3d6edb)))))))
(br 72
(br 124
(br 158
(k 8 5 13 0xf722c618cb7fb8413f45c4c32e628fc3c32d17075b865c4dc23ec43d968b469cc30d0e164618d6552bcc6070bfd0e5bb2c226e118dba93459fc40cff318e11c2dd618e12342f85d17d965116e17f1343c46c142fe26e149965167b059385262356e4ac49c1c36d1a5bc3c7086dc3d1a54c65887236bb0f5bc4c9b1b63852641d0f5bc0d16097a19c29311140d0eb77d9072626516586770ee30ca24963e48c49d0c61a469b8a89b888a7cb491b2c53d632cc45f60c68d32ce17f853a669188ba1a340ba99a2d96b787846b1ca4a2c5b855208468af318ef1fa492444448d1b251d96d384be1b74324653e42e16e96606103a3a4c579033b87b0d6cb4592f36c24d167bdbe868d23e578cb458c32224f0b3033badc3d94b658593bb86266f)
(br 138
(k 7 5 10 0x1262fe86f745c48c9b2de9e3fcff1f25629eae123afa3f85a193313345a3437a3e775bc4c7d8a77b8439de263dc51c5cff1eec324d362ac55a9c5197efb0c323e4ec8c4392f45a4f0b130f64ed0e1dc3797e8b498934d94912fa392f49d351af7a19174bc7fc846594932c38abd160ca873bc4d6f25)
(br 148
(k 8 5 13 0x7f1b47d92d32b2c0a7969fe862bd6e4121e8b845adc21d2640d6e778394719681d0c3b8be558ca36ade263844990ecb7d917287030f781c1c45bee5a710b2ade2645cdb16f13578b712f498771166f5bc4d962dcb2cfcab8a79f849b0cdb6d82cc40fec38290529e3e4ccbf17f038b865d75332970589d2430c3ba4d3648e127d882a4c7d98691d7c7da66b7838872765254a8b0fe84865cce9b431267b8bf3dc21c6fa3b2d16574eee123e2becb0e237abd1615f4b0dea5a1ceeb789889c5c7bc8c3dcde3dd269b0a30aaa58bd0c469f61ec3bc7cde55d3f82ade0725)
(k 7 5 11 0xc343c5ba671720a2ac5fc5d170720aa7a6641c24d37237bc9416caf13137a2cfe14e70c95ee070a4cde8b99c4c1ef251b66f0db16e6f389de9e20b2d0c6af3fc7c9782c9c64247c1c4f63795e26cef4f96899c4c70a2e44e468fc1425e6d5b9532bc21e0677a7cb6921135fa4d2d07749a6c828de116939988736d058fade620ee7b0ee6f1031b57e9d956932061dd269b04396df64588729e6f3bade4a9d))))
(br 109
(k 8 5 11 0xde4467a3743791f7b8937fc5692590771116e9bc3d93f47c3b90537bde2b492c9234c49d2231522e16b311eb117b88b8b6a547c5962e8dbd6072938d0c46c8dc7c75a760a47cb116aeb23f238183bc5d0f3d43792f43cee45d5f132260be7b1ce7e4454991c7c918f53993d23647e065f21e4f60b133b926724143dc7c9089f9867b919238fc0c908b70f2223995e2752d21f5d3bc4dd248c46d3f91c5c8f8919dc6d89c141ee460e26557a7e44c2cad422eafadc8cde46c87246778fc0c9895e4fc592beda07736cc4e2116af272153299be8211b3d9656a7789c3e52b7)
(br 99
(k 8 5 13 0x43c1f7471f729a1aac40e8e154908c55fa2e521ed0325699c46131728e107a1aae522928d315fe24a550557dca4a3c262e48c1ed1e8fca49186f0e65230dd23146521cb41ed8a0dd439651af71338b86e9be8e4cd1f18a7b7f883a343a60e7b91c26063dc212dd3d884b74de591253d949848929ec9fa1cb2c526c11cb2748e9164749565a1239fa2725849fc2ae7e30d257b8f71b421e7e4ee5a06f43d0dee599488a88e44e464570a592460ab99afcf78ad261271888fc2d6221bc88c3ceb0b538c4e5e234a52261ba59469bc2266f14afba1c45860f797a6ca511a17d8a7b0e996a12479be4677063164b137884b1490c8cf644c89c44496220dec584cbc0df0962bfd0ecb)
(br 129
(br 54
(k 7 5 10 0x22c929ec2f9055fa4c61a1c485116e830def5b919bc499053789320a6f308931bc87588379ec414de5fa4d8a24c929bd361ed1f0c33dd6c495139fa2d6f3905f16e8f2d97e23d3645e3e2265f9055d2468988b7b97f49378b70ca3157e930b15b9053851e7b05b5b861845d24a33f70a1c1c2f7058ade92510f7afa5721919bcb3290c39491648dba21e89ce44b491a3c91cfe52c311345ccd6ee9)
(br 69
(k 8 5 12 0x46cdc1c4f649bdcbf0f70df1311346926525d09b06f89ade52e913d27a74ca56a3dc82c244a626e9a686f2927bca4e95286290ce907b8b89d438c70983914899257b8c209f134158a4954328a4dd6b6d26ef716ee9949131467a44c8da4af720ac511374ca444cde2fcf69a10f4708dafa869309dc3e260bb1374adc74b9c5f89321dee2fc617488710ebf9ec442fe271783846c444ec5dba591176e8930c6b714937a96524a47089e6f17e4f6be22eb72fe930709d8b8a4cf5c2dd2c894d0c1954a4cd1183addd321)
(br 144
(k 7 5 10 0x1c25ba471b12691bdc619264b8f72be47290eb8291b3de222fcaf1629d8b88f0fe5798c9309ea088f959be4624c70c4c45cde49b745bbac3de57239c8e121eb71272b1262756e2d517a1c1c578af958f730d17afc8e52590934d91330d6ee9)
(k 8 5 13 0x246b10f73d88b9258a4943192563090de30dee0a6935f8f70deb1162b72ae8d91b7bc8c93292124e8c394ba4629498289f9ee9306f589272309e5f87b24e3e10f3d93cbf378e652073c94f61c50f111c24b9bc3f907738bf62a4c519ee1bc7b70c8c58a264163eb7848932262c53d919058faddd2451ce8b9ba20ac520a8d1ba6fa38b11bc8286f899ec2f90592b9c1be4ac31074693d44cdd70a1e223850f28e4fe7b112272d10f27f119e93b7bc951f1ee44d0f234f729498278bf0524ab13a492c4c829052c64a7492945c94c3e274d276439170b673cfe5aeb0cb438cb5885f74c1d6e24ab141482c246eba40f725588e228cbf290e1888512fcf470893518dd1972958d743851e2dcc649861bdc6e9ad1a1967d58861b84e91c26eac47b91e510b1709966b37d264659))))
(k 8 5 12 0x30b844398649c548dc44375c262836b16530f1268892987c4c5f95682861957438884cd2f49afc49aac5b94916f134992b65d7e530716e7089eb8526ff22a384b74f443d4ac59c8f744ca4a9461865ccd6e2fc7aaae861dccbafc1e52492764d93308397430e265299c4d6ee920a9f873c1d3199837add3a2267b629112bce78a87b3ecaf4ce7248492afc21eb73998677256a1abc9997ee725a8395f139492f15f131112cb7482839d0d7e414bf95894afc6286f52e52af899ee1317)))))
(br 88
(br 62
(k 8 5 13 0x8f1fc70921499841bcf69d08ca8c1dba50e3a48bd44cb063adc953603fcfcb2e11362fe332513f3f89d3787f308ed266d0a55186f28e91d247f47b1c2123f995464e81bdce48cb633037c5cb61bdcf370da1b4de16c16cde9d1ce3786f2d8ecb3254d81bc1bcff928ed360de94c4c7fa7247e0616c3f97e51cb73989cfdc25920e0aa657f8909854a0e1368e57e4f470afc5f8a6839547097e384de9d99c64a48e1308414727f22c2526b30f6758289ce920c65543c238bf39cfc318475f86d11e732accd26db)
(k 7 5 11 0x6f1fe494e5738f69720e4fd2d818e9728e52f8a8c0c87a07294664a4952d1dc94b95f6931498b9251ff490fb49ca4818ff72ba4de870f56d8e10deb710970921425038ca4cee167212424856ee53d82c9bd1d12981bec8b9ec37a1cda9d0973f923384156466f0deb7478dd28d0e0ff1bd367f22e37a1cda0df231d252613432468f638166923d4819943d4e66f5ba3db675))
(br 124
(k 8 5 14 0x45c9710f3ed13aeca418ed64c431ca4723d01be27334c521b285ba2c2948a8724c47d263d94929267311534982da4d3a29c5268e6f13343cbe5313aeb9424cee10eb724c49a6690cc48188b274de3dd3348461ca5272b8789312f65bed0312624c49cfdf681d1e321ec81a7494a344593a186f787941958ff50642157a9c3c5fd1e522de669389d34ab9ee11b139d8bf09dc8472d5d7e1f64ed16c51867d8bf3b8bf17e7f45d967f130379dc8b1173b5fa12f72ca4697e2af3337837c86324ce12ff4995e266ff0da29cb0ccd1a55cb195637c84919ba84acd27138fc945f93f2b347999599787da4d1f7f8fb25e7fcce124842fcfefb8b92b027a74df4315590bde072d)
(k 8 5 11 0x5d252872122fd13949ec4eb74446262a67b1d5fe0de888cb445270f087a4dbb1394865926ff4ce3321123888539ec1ee43657f95513f91c944590e30c95c9527130cb26252a4e26fb9493f16e25d0ecb25a9fa46938c8930774993a2fc92c4e527b1fe21e5e9784b944a51743899a46938986f24c90865c4d2765236127213093a2fc65c863f1925624d7f097facc0932943872c65290f66d4e92d46496c243ec2d9b54a4cd574ed67294992d22224c959ee4623b2b45c243b86d4acf648ca4cfd86438a52564b92424a2c958f6590ca2ca3e6d49ca5ee0eb230de932362943fc8d3621d2e4cc43d05260ff2323e2da4cb32913a4b926534b545d0e8f92d99c664303))))))
(br 78
(br 56
(br 124
(br 146
(br 129
(k 7 5 10 0x2049da32236526923209783b0eae6d22e53db6eb16e6d83bb6dd70907b4b8a6618c31b6136ff90ccc90986f71f98d9489fbacbf2863786f41c862ea530626c4ee6a8320ea786f4dd7e4233c9d9ff3506f33e6a8f12661a6dee3fccf0c21ef353b93545a4d7e91)
(br 143
(k 6 5 8 0x55cbc9f907244eef72424ed2f1572183ccc3b9174d917979412cd1790bac5b8b33b893126812425586d2cd27435fc4c2ae664cc75c245bc4ec22527bb94ee2429fd0d7edb)
(br 157
(k 7 5 12 0x25c939589124d16f728e454afaae2054a2bca6c595861d1ca58c891166a511622e868cb7424cc2ab36d7f1327e1273f30cd21e4c3ab8814c42feae1dd2dc6a94da27e5fcd46187749a6d2217445a3313186599227999c1c759222965e18b3f89891102a1a32a5909135fc5c46526243199a890ccc99a2d36ff)
(k 8 5 13 0x751b64ad9e8122ea51b4156a5898a520f317dd5c8ba26455136d9093cbacb787b0df237b86f3c8cf5fa4452d9e4ce0e4a626233070deab3c8ff6d884a0455a626d21228e8b898678ef099aa457e17f1312309067a0433cee9184cd5ee2fcb7854e86bf9fc4c8486f4d8bf89bdca3a4633c79998b718b479fc1c4fe2641e663a93367bfeca2fc19ef7a19bc50cee252e5102c55fc4c3fc9494a40c4d7f191296183ee7ebf8c895bdc95afe6b07aba4c36c7ba46464fc36d3f5285f9be6321246264bcafcac45e4622e7b4be266f22e45e462e9b62ac8b86aa53cbac2de261be4691a491929c48d8af7126488db5385b9dcbf093252b3a3c64df1315648c1eaeaf2564ac90ccdfe4ce0e455191238388b7fd7cea17efb3dc99c1d5625eeb1d68c97e90d1e2f2d))))
(br 140
(k 7 5 11 0x1a4a50c39d9177f86194399cd54d81b84b2a664ccfb8a894c0cafa6c4c1079ab75794088f29a95a5299c0c3f62eaf8988b29447cda45b842666f20ca78f883226a757a065e6b1f62947f9f6e1968833ec2362eb3309e48787eb3e062ac37a9498a062e157571572d19f030ab2628aa6acfb6a4df6bf)
(k 8 5 13 0x20c41c5ca716e5f94d90890b866b030f22fd35455f6932063de3e48490bf4539f71514e7bcd47b93b243034b92653958fb45e0e3ec37c5d7e811565f90f41c25f152634d8986f95afd2621e5fca470c86068b1d624c98a0e1e41c49c3c90c0d163ac839d624e1f3584855afc5266b2f7d8a51072f1fabf23e70a63218b9dc4b5864b66633c67ccc3b8e167cae063dc486570312216e793b93b266919ac1e4630c61c85293ec4a69a384619acac8487e9d5296d9095f95e2666d8bf49a2c23db6c39dcc61e2633b24303242fd05fdb60e95a632d8b9330b734903488b32827770c8499a1e384c3ab95f290b39587bcec49b157e2dc27b84ef3108fa388f99814d87472773398bf62640c81cad071c22ce670916e7ec5c67879998b36d93510f6d95781d3cee4d4a09b6b3958811022f5f9be3edd)))
(br 109
(br 122
(k 7 5 10 0x1271f94823e77433cc0425cea07d235071b9dbfc48e428e8e924628c86be4847e92390d242de42e99d9252464cdd6594d4758b7919bc5b89392c7e53030ab156779187596f290eb5b88f0ea83a1c8cb246e6b091fe4689ac05033b8b72c850c9e23ce67b1d65908f2dc7722cf735848a522c81a36b71d6fd15620cf62dd4a20e474394909242247219dd0cf317)
(br 116
(k 5 5 8 0x27690d3c3b9ce8987722c459655639d2b1ce8f9dceb0927611f52afe530311f84a1e1cceeb7)
(k 8 5 13 0x489150fb351359dd64d21231540d1d4be1245484d043ecbc2de4236c74f21f44ba045ba3e23cda791ca12f3340c241e41ed4e698f87b5786f109a6a0e0653a792912269153498499b4a554d23355f88792279182a090f1834f34a2c489fa2466a24541166812c87b0bf34a465216f293cc5c206865b845e6a7b488e712f73cd61f093bc042c8779195625b5d1ee8787791c8443d7e40c99c047d60cd67616f2112161cecf245cf712624e6b0f0fd22f0107749c3e6a690f7a19e6521418ad0c50e264bca18b798aab178f92381a0612dd07f87fcceca751d7173495f0b659849491099597e21e693bcd42066da19065225c5f9ff172063dcee50e5659103a792f5f96e0a797d3d2b2dceb09408ff30c7d4246192b2d8e740e6640dd60ef4f5bca4f325)))
(br 139
(br 64
(k 8 5 11 0xc34ac99933839d66b08fad4eb92c4c2dcf633d3616f255a8cf57cdf2126626cfb1f73f116b592852d0e42bf1d69892b1d7312e841d6a75c9626454b350d0120e50c3abf4867d136536873190890b141cd3559c057e5909aa9b07809ba1dcba4cc8fb74839bb318989988b40e6b013757f091f62de663ec8630d1f9584c452a5538535d6fd43c70a6207ea7349ec8193b7ebfc4045789b7fd36462867ea0ee79994724b4908383d544d9351cd36064f908a4c949da074d1bc81bfc3da0e40e424edfaaf2762973baa84867e2133f91d36930106f81cce261cc7713ba389444c5aa0e0f6d0830a6fb67845c0ce78393c8f8a699e5381bfc8f91fa5a1f2b0e7418de21f4395867d0c458735259f0727ccd7f19)
(k 8 5 13 0x20c2de52236328f0f59488352827adc3e9293092987a3cf7210b541afc0de41bd6528c8479a48f9237a86980ca522119759bc41a94f20b548602b727e909bb470de838989486f4ed06a55f9dc29521207138c85bd0440d6f294949281873341a94419eeab193cb9437855cece7039a0d82772e9331fa99d2492a333b08f8387096a8f16b758cc0c3ed6e1ec1ed233fa39012e9de263f4989a498c6450cdd1bcd2ab5f855a2a3d90350c81bd59e690f61563d9a60240c2ae0e757aca4107037a881bd41bdeb49348a3d0c6b8cb86428b06f3c87fc647941861202879bc8ca0f134686f2d214b250de8ba48ff36c4c6ea323cc84f6b3))
(br 129
(br 116
(k 8 5 11 0xde7726636899c95ca4945bccd6a2052b464deff23223d6e3d899a9e2de429b464df23136424ee22c4591940a5dfe04384d344f24a496be24ab75a92523cb7379dc24e9a5255f2325bd34de81919d45b8409672146536204418af3d96f770a6c86029b739592dc4ccb2204e54d9f42de324664ab591cec47d3611f36ad4f62b237d0dce2cc7aa1e759dc7d06191861599cb331ea0975fa466d23e879dea7250975f86d87a2d262d4a50b5479b423e4a0de8fa6c928751ed228f5a9dc4791923ec637a2d6f29)
(br 144
(k 7 5 11 0x37480a0424c73926e13e8cf99887b84cf619e42024ce4b3b73845bd45f96e53677251c23d4bdc96b60b799c969b5313345a4acf7f8a7a670104d9e47d36bd6474914a3e8cf7f94d9183eced3324a9ad3c2c747a6bfc9d9339ac8d021ba2048b1de9a8f99f4f1352ceaf3370c642e8773493350cf2256e10bf2dd173330d8a48c5f8fd67a2c24ccf45ccdeb29)
(br 95
(k 7 5 9 0x4966a610928fe6a9711622d8a44e4b5d1ef1d122475253c83ea76838c9264748c87f3b1338c9d502e71ca1b63206d92ccc92a333b116754984ce9a84c949b937a6c6502ff0798e91f949ba23e47c175066d52ca44edee6454a0ee912569fa668184cd64a2534921f351266d11b3aa2c4cc36a5d267926a4ad357fa0632cf)
(k 8 5 13 0x3742dd6a0b322e7f6199c6416e9dccc61a769f86f99d1e331d20e22c99c668e22c41d170f0de8c98283a3d8643c9da8e8f083ad51e20f5d87a2c4588c9651e6d5bca43164a55c37ad632ff11d3683bcb45ac74d22361c29162cb45a8379dd222beb59d84ba6cea2af356784d8db57116917fc96921bc4996492cd47fa2c91a4a47d07418a0a6b233b9254749a925679dc6e87526acf92a067eb5848839ec41c84cd5229330c369092366f20e5063e9333d22f515e33e86093037a4d1b129de46618c327f0946d9e919ac9652f7))))
(br 89
(br 127
(k 7 5 11 0x6f3f4679339a9c2690de709e43854e20c9733ca6a468d9be9e46e4b1924a8388d24c499be3313106083cd5173b266679e526117010928fe6633e42690cf4ae6709202494d233d2b84cd4a688aa4a9b16b359d90f46ea64ad9f1940afc495021bd26257471373b081849212569392b3e32e9)
(k 8 5 12 0x287131094955e22c929757f0711917f29266fd89892abc4ad5d2cb3530afe0e2434126b3323274c761f3b06f5a8cb2d6321478c9c33f0e19f8deb58481fa42af15e938387913b748793a6bf434d441d35948793e83cca612931d226b293b9be1f2325226cd628f2992822e0e0fb3b87d3c83ccc53840cec8fc1e6701277259088ca04930f294cac94880a06771f5f89b4243d88b1ee522927b20677072669d87b4ee870f74b9c2fc24a8174c8e121164ae4abf046927339d9e448e1224c8345ba60e2fc90a52237338c9e48ea1224c8199925116506431d2564ae4b23a1ba61ecf))
(br 114
(k 8 5 13 0x8985fb3e3e1335fb3dce1f72905f84909a98fcf3252265f8cb22733a682fccc20d4a1bcfa23c4f849441ecda55cee1dd230ee39e9f4da1ca4f301091b84a49e424d9ebf999210819dccc9aa53238093b484093a3b3d3b99afc99db49787d9d87d289e60e2dc22c7997b2c7091d4a57e937d8af212929ecc31c24ce524ec84a3a815fa4e271914d91a324ac8db3cb686f80c8c40513498aec565e1bcb54acb686f80a6e47437b88fcccb712b2da4222e66932929987b5ac8e0e33c3ec8c476571f23e99aa29313647c9399addfee9)
(k 8 5 12 0x2329733c33c4946f979c293958559273b0df1b80bdc8c85bba63a1c2dd17f0194c4c969963a49719e9592ebf4987b08e67a4c33deaab12e157335bba65220c3152549cac20d563a4bf499194d59f3373c1c5f8b7898cf618ab106cf4d446626b73b83db3c4a46ecee26b7658b7232e17a8cf236837386f232e90f53a5416597489afd270f1865b8f57e9013d428899bd5c216f2567d24d22ddd2126753a4a7b844192661b3e32ff)))))))
(br 64
(br 98
(br 139
(br 140
(k 7 5 12 0x1250ff9dd343b87d9a4ce870eb39ca74198639ca799cbc3f54a48d4e1ec339acfa4cc91b9c45837a464f4d8a6a947d41c0efe0835d54afd536a60b63e4dd37906206b79193c5b9f27b3bc843fcd60de8b1fe8381846c055f1304dc0c1bd4a4ce62831f88314f41bfca6bf)
(k 8 5 12 0x4c4a5c9443a27751360f72395c144ae668d0d60a7054d96c53ca699afc3b9215f8bf2e915186fd3ac818d63f5033b83b99cfb21a78758b790a6c7583796e91909de465924a908772e9034548abac29881d7d4b21a786183f37a6c5b821adcde77919e43c91f29b03298e73f53347e5648c5352390c0cfb4d8378f32314d1ee43031821e443bed31a6a0cee21d311062430329a949890f92b057f3924a3855e05b7edb44d88357821d074f48cee1fb6d9c954b22731f2723bcac29f3f03da0ceec4d2e4a20b238abac47e2b33a4899a6c4d90f35a428987b41abc829334d9071f13b87883759de62f9))
(br 124
(k 8 5 13 0x3dc43a2afb0bfb2887b0c2af253fe0efb4391322e0a13f8cbfc998ef0f70a4c498939585b94b20e0b2529e2621ee12624ac1ae567b53c1646af05fa1c83246839dc26707498937f94e4a1ec93458439070f61cec3b8c3899073dd05919331c26b13d99c4c7fafe321069584db0d338cb864226690bfc1acf6610de464d34d03dc8cd30592c0c3ad1343913828e156c21cde8399849cfc759dc8987730a1cab95734a630592843deee124695c14418834da1d4f1f)
(k 7 5 12 0xcb39c39d7e7d19620e67739c31926a5344db0e424d420c5fc6e9a3784d9a49197f570f73d86b91a4448e7eeb82c948290548cde6192312b919454a20aeb187231d6339f4b321a48bf13d99c8c9eb8427ae79590f32c73a467d1363d86f15f3b91a464b059c891a9420e9e2434f3d9f4247015288348e663f23e4594f618dd9987dd36264d4fb0dd48e9f21117339eb863303)))
(br 116
(k 7 5 11 0x83c8c65bfc92cec879fe1ff4d95b3c3fc37c8c7fdc67a21347109a3c8e9b030ff6585d73837c8c4587d91c1c33c929be3e49bfdca051c9612e70e748e03072760de5992bfd6627622c6f9eb9c8c99610537acc378a343a944863629a5e4aff1460b72520cdf2381a6c48e061253c92383b942d90548cdf034d8db39d4eb7)
(br 110
(br 139
(k 8 5 11 0x36c6796f530f93d9b61fb2fa9a0c7cacc106385218d93c6da435f3782d60eb14859f231c219d665f9232fc99cfd362032326a2de0220e837e964809e4709faf90bf27f07a39231ee03193bcec5b8b78392f1d7217e8e12de122dcfd7c95314e99cbd211214ce0f358cc7c909c2848b15987eb6c70c85063e48d83889a0c339214592527f4d243352276d4193c386427b8c883099ad5064f5f86f0fc5fccd3703)
(k 8 5 12 0x67c0c7906192167d1c20d9f3d81c648f853d9e29f21a3a7e2666b10e99c84d2146cf0f68b2425d48329e77acc3c7b038ccd45396e1a5fb2f11a4fe1229c67c261e29cb76d8cf0de4646f418cf3ba34498f2848a34d420c9e2d4f73d8cb840f23f37a6e0723246709f64ad238389b48cfb2124859e07e9b4397f0725e5fc4c5b859cce32918fbabc3d260cf27e99a6e4a136c304f4dcce330725e5fc4c418cf24c7b458db1ed870f9d82cc3c43cf728e6b231c24dc84378a3678870dec3147234dc942fd9e618cf928930f2cf19e33c679beae8312337a6e67198188d4641be66929fb4f24a126e1146cf99cd4bf0aa1fb139d82a8c484c3d9e1ac9ec4dc2b3038666b787a9e3ef9))
(br 128
(k 8 5 13 0x28e4703529238e91d0de9c83f91a94ff8ba6c21c41d2f40e6613d47174dc244697e1dd66059afd46ff2066f037bfdca81a1d050a3598de13d7f174d9a436d171bcee40d6e1bc4cc7f6d0ff43c2437acc2ccaf8e86f0fe470318616f1540ca3848a32cd198ec5d367912610f1f11743bfc49837c14d2534d9f47f85aafe761173b48e06166db1b6877e8338db19d4e510de1bdfe1de761e4a221f3d21f310de5256a29e1f5f82acd1a1ce4ec9dcd5fee508b2465b7288781c1c739238194415f071be461173b48dce07e6f7facd3626c7da065397c91a82819212465b206514dc1d6e14e5bc6440c7e23ea39aa0a9b1b619ca74688b15e3ccec9da3e7395e434dc545a8837f843a0dfa20ae730d1a5b85322c35a34398832e84893caf9190d370714e36dfa14c3bc1c28cfd89c651a28c3f090c947e6f0deff4dace2e59)
(k 8 5 12 0x8ba2a292fc25c3fe06f782a2e5305b379030f74396d46590f73fe0a1bc5b8b85b25c825182d9bca32cce4518a32d88781867a8c7f90f032091f40c6797ea382c2443dc22fd261edce3fcaf0f651b9c8991b0f73d0f71328dfee11ce2d9363fd7e48d46cf5982d946e73ec7da0e9b7294d1fe99c4ca312629a7fc4c678cebf1c86f0ee672c954278ff4389f926ff298771fe8751a6c9e913242899a4a64842db04ce4f50f0ce84b3d460ff91a7f352426f06fa7a86692431f3db860625efd5f44d8ef3b1fa3dabc4d89b5f90f50ca6cdc8ee0d6209193d469bbac0c3d97e3ed13b79071ee7e38433e0e779d8591ff1316ab107b37c86063f52157d1c8189fa433b9a8eb3fd038e91d0eb33c534ddd5fb1f19e40d3626d215b5fa5449fd54b18e89b14f219acce2f19)))))
(br 44
(br 140
(k 8 5 13 0x1fe8d24dea5309b7a9bc4d9267d109ac851c6c9f94687bed17949dc848fa1473d9487d04591db481881b0d464bc81a0f2399cf6b2e50ff298de19f3311b4749accf90c3288831ff13126bf16e1bd0e5953d459444983f438a3a2dfe0eaa391d66064cc9dafd6610f597cb0424d3617e1bd6b594188726b1b136573e8b72d45b9f65ac1c65906cf0a3b68a39467da7b9c3788f6793f7d86fa792128c5bad4af232865b9471cc5cee19c80dcc679ff1b0c237a0c7f8ff1f841aa72999a4d66b1)
(br 91
(k 8 5 14 0x22c458fd15f0f1f230caf87cf5b6206c120e4f481c1cf2e508b9cd5e0dec181b6e021bc48e0ee50af8786d89b6c0deeb9e88b2121e4eb2383c0dd20de57060c0cde8b21224aeb48e0640480ac62edb7aa3c3e516415016d873a2d82a70f20ce379e460bd45a91f37ba6061e421e3e0de8f918f2e972881974e91ce731ce819bc81b05169b2360b558c1c4051ee97290f6d86f0eb929e443e12dd7c8468cb3ed0e5b1d61634382a46299bc4586f32d222529142484c14f2c511649432e1f297585f838478de8fa6c92b2e46e90d249887a4c21e5aca67ee7058ad6532310e3ca373b8388760c06060a6db3e46dada1b6dd10781db652e90c16da0701087a0f2981b2e2606ed050e5b1bc404dd849e4378c180834c04878b6f547ac437a262432380a462e77)
(br 98
(k 7 5 10 0x37a6c4148337a34234ae2fc7e5187da0d8218637c14f2930dd1ac84a1e793793b147292764ee470528efb14682c2526771250a734cd63e20cee4acfb1bc43843c94aa6d498828d6eb23f0f3cbe41033bafca64ec89c5c8292b21e6f7ca4d828b)
(br 126
(k 8 5 12 0xa69310e4f0de21ccf7a9ba1bcef1727651d264ec43c5dd622d1726643d17391264f66b29678c319687087459742ea4e020df210ee9a8df396ec0c4390f618c31c88bc7c40d0f0f44cde11a8349be429f3b11b0e717a4c56024dc9c92f7cc4d1b11e08f61a672f9c8c34cdf30f0ee53d1a0d2870ee8d9cc5dba2bc8711a4a5d717045a1dbb1b7ab6c82a5a47d1b9a90f0c347cbc23c049791b9a9f5b63fcb307d8983e93b2aa1e36db1151cc474386da1c0b66961cd6020ff2fd168714743cb5eb17a49f2c1)
(br 77
(k 8 5 13 0x67ac48184b58a1c33c5995d623ac8c598c1117588eb43cd458c8e066f0eb4788f15cda7285359a4c1bcae1d487459ca1bd66ff1173686f46d664a41bcd2b108724cee45d82123170de0de917bca4db030e7379fe46858a0b233fd26b3928299b410e7db69e45a85b304ee22e8f16abf36c0c7f91a1f526b39d8530df030dec32061dd0343b05170108dc8d0706d8091b92bfc49a46797283ca4d6620e930918392637b9c59bfc478e73e86b3788f0b392c15272381ba42773524cfa45c415d6c13784d49fbfcfa87043c94fa7da4c4389288f94db4f2c31d630c8d92533d6e466f3691708ba1cdac14583fc57929cc5186f33c8c4151b37a343e87d5884eebb6d3ca4d66f5)
(k 7 5 10 0x7ab6c6d87ba0b0336dea6f0da0db038388b9bc7c8d7076e81bcda9ec0c7fb6deb3506b23e6d6d843e3ef906f3e63edb6ea9c41e061ef031b7177a881b3c8736e6a21d9677126091c0d8643e130106f4386f3b875c8ca0c5db6f54787721e3ae8eaf5986190f849ba21f0520b170c3919418bb6dea8f06d43ca63b84b37ace8679))))))
(br 60
(br 89
(k 7 5 11 0x29433d17209ec972124248293080c14de2fccf3fc7587fc864a6f0677399e494dea53e9090de1f59f5d24a24b21404de3fcfb0549a6c1fe531bdca28c8b9bc6d7a843d9e530f9269bdba8d1ca20ca6a9493818a3484737f84111d3e8838b9b48b8931f42f9bc1ed07178186f32c8ba0c4bcec15cfa4b97dff217a824e66cf049c66673b24214a8324c6f9987b84c8c1ee431712628e9337c4dbae1)
(br 109
(k 6 5 8 0x1dc36bd445dea3e49add10fa790f21e4bd4f75c25d21d5172768bd3c8b93444c28cbd1722c248784d8b90f849ddbab7)
(br 114
(k 7 5 10 0x43c2461cec478a33badc9793b266b79f883cbc6195723acc643ba340d2670f78f9fe879d8ff1bc930c32d941b6a1e4a708479a43791e5b12345e0e4947dd5cb621c9312723519dc22a4b949565f445c8f551f71d5287db85266d8c9f41272381a0e33c9304b67880cec27bfd0e0a66d499f43de4680923929bd3623c23e670706f4d86d0db3347c0d6ee9)
(br 59
(br 124
(k 7 5 10 0x91a5c7da0c498b724e0641c41c5c9b5293f4bc81a8e132514628e06454359bdd67d843bae2e10675c5c758df155284ae4a35bae134914a41a2e51c8194675a964b191269188748e062dc52c6626206a343e121470925e4696f132530f16170c8df60a5b093c5bc3c4da462edd)
(k 8 5 13 0x8da1e47c6d4868ee110f3789fa94fae71d6287398788d0f5a1a368752a8f1711a2953621e38642a52431b21ea34389e91951c3c829d6106c55054b25738830ba873748d08d5284b94cdf1967d4c838e152852b859e14a9b4388d09780b9e4a49490c04928c590d251908741d1e2f3b0eb9f8c528e1e48441a949092152b742b92152c648d6784d8fc4dc6c259622361e8f37c8c4750736a76384374a6fb87862afc9490f82b9c1847e18b059dc8e4a9320e0df2323e37ca50521efb20b0923e51848c860317628ae86f369ce8286f416472512375c25d2b7))
(k 8 5 12 0x3db148d1f6971f63ee4645dfe22e7b1f6936286ea3b1914c498dd67bedc2830f67d8e91173db148616e4d0bf4891ac5379211c22360e8cc8c3d91a2732170c5dba8f1265b89720a932dca649426bd4dd2428ea2e1218099c4f91a3c1230592849935eaff6185324a23e46dd24ac520a5b934de9b10e28c1be52c30de3d5270562811f2934b0c93252870de4986f296460ce4b1be2e1fe3792e0a24cff04b51a950f2508751843926bf15b92bfc973b4d9210de49c14dd26e15cbcce64256e3af51138e852ced210a3a3bee9b19709f424e32464d226c7d8e126a4ca4851a0e2f1f8a81872b4dd260a08761a0a26a6c419865188340df608a964a18648e2e1f64dc1d6f490b5c0e2f191f645c4d4d89b48c95baf9)))))
(br 72
(br 109
(k 6 5 11 0x1ddf20d27c94d4edd2360eeeb8b90f4bd1711729a9c4d56a207498b9dc8790f978bf1dd498ba3c87a26f96e8fafd14e1de1244c36a3dd2b7)
(k 8 5 14 0xfd23c4786f26cbf41b1415ca3499f47da1e708bf4d8f71ed8a6912624729379250de9b5bba414d0621c830a77b8e45f937312dbe4414bf47c6797e7d7a8cb0bfaec945ba0a1f5462957f496281ba7596c5c1c27d588629c27b1bdef2307b883829ec936291428cbf163253ecd61248490ce449a2e9b0de1bd3b05f37a122d64323a4b8447e92292e19185fd262f350f737882a4d7e1bca30def71ce49afc3ac53486f24c94a7627eb1309238490503d3aa43235a83086f1d46d92ca48488fd264b231aaddd2091c0cde390fb67cc5f27709b8387b0be6d628d21dc7f9075ba6dd23141d6928997e31505849dc4785fcd6ea2266f9087b1868f17e53629a62e0f649bd40de552797ec52261bd21a492117e14d0f90ce62e1053bc3c278d66f2fd8a6917e7f883b148a24c5fb166b09083a6d6ee9819f28b))
(br 88
(br 89
(k 7 5 10 0x10f8cc95091ba43d098c9ec378e91eadd3091910330b75c283040d9e17dff192323908486920dfe7b2f91f3fc5337a4dc2242848673496c908693746ec64da09639bfc9e1b4cebf01a5fe4f29921339bd367d)
(k 8 5 14 0x6160a8c918a54f494a7b493e8bf0ae7d29e43e2edd24621c9ab85ba4d50748cfb2130c64107176e843d7e43cdf193e8e413caccd61e26e422fc2b30f9a89697e09e6fa4c5e424d7a92511f0f2fc3d87b70936b53e92506f709371707b8ba4645c5fcee6ab508fc65c30f6e9a4738931be462d4e706f3ac8c624a6321849486147ad4529bd6ee91173b8e10de9b4194710f4cc9dd1e6a51e9b3912620e8f1d3e86f06f4391c43a6c8b9c222e874db7412719708870a66f05337c6c7f93b91c15367d34891929929dc43a9a7d037b9cff438ff266e74191c3fc7f8d50e24ca64645f9ce4edfe23f2991c947fa47053e8874143537a6c24a37a1d36b7749b445c874ec37adcd221c6786f919d437887209b447c6f43883c8c1d6470347addd2e51ea45cf627e3bc0ce9308773d4e93787722f1306f3bc3dbadb))
(br 96
(br 52
(br 62
(k 7 5 13 0x44c89afc21d369a844cbf49b14ad8fb1fea37b88710f1711b92c757e9b9c824e265296caea92bf9494f26aa791c94b149da6eb22fc3786f43a6c37a1e51b848ea52fd14622efd5f8f728dc243c8784fba9bc8bafd0f353b870c3c44e924f559a7bf5170309370acc9e83accd4923887cd48b86f8d90f23c069edb)
(k 8 5 12 0x2dc9193b6d96622b331b6fd8bd241bd1e24c8b8f7819bd366d0b7848bf45824c8b4d9ee6f1167eafcda17e77126b320bd48997e5244d11743a6c478bf26e2e8b27643c1bd3992bde462fe2e778185fa4c899ed662fc9a9175f9dc1de768994984861a6698cd61e4d51722f497e9230ef3b087d3c8d9c8eb25afda4c5c9a8f6db74564f611f2523e3dd8429cbf8988729c8f8bd25f247c7d8eb8485f9362f4904260a935f893469173dc8bc04df033b889d2444d0f5fcec899137e9053e489ca61f03081c3cee40cde5fc5d16c5))
(k 7 5 12 0x3ea1c33d0ebf2c3130cf43cd41be323917e84836a0c7d7388cbf45f8726d81a2c44e3228d093e91ab311a11b096eb6c8ca6a1ec3da0e06f903bb6c822cc24c468bf49b756647cdd1bb130838dafe06390ee1dd7e3221cafc24d7e8b052afc72778187b24c499f567358c870849ace3e16e771677196b7425cf645b141dd8b358488ca0c47907031058793d7ea2c21c43a0c1ee0725b09258c9ddf261))
(br 62
(k 7 5 12 0x8e8c582d847d84bbd48f91e413d85f51d2423d472908f4988f27867bfd0e5711e1bd0e23ca3425261ac931094adce3762f350f76e9961e8971aca3adc8cf6771863fe263d60a43d0922e32e3a89a136116a20b1b44dfb490f61feb589c660609328eff4b849c0dbb4920611f03a392645dff1990a2c9a913a193f48c51a4df62d46b44c4799ea381b941fee72788990526b3)
(k 8 5 12 0x934b9dc8b94e498f6b311e119526466f3b86f0da82c5c3d95645c7f99e9b37c851624331133818a7918235fe6f8d9212362f49599348b84d4d8f708d37a3e0643d1711a43d26fb0f743cdf033b8ab1f68ba06899bc2f8db330da81882c0c46cedf30f45b148b8439be0645cfb44c4399e466267bc0d1e2271722687bec8b87bb3c87a39094985abdc49c864645c9322e879ac0cee2770f0939dc4c7ea1e24e76464f79ac0c1868f898930bacd69f1981847ced198784d9bc81ccc9b2121e1fa8f8994b2524ed6f0f1366f90c5d1608b3dc844690949c4d66dd)))))))))
(br 82
(br 116
(br 129
(br 62
(k 7 5 10 0x1191ca929c49994d2763de23431ca49443c453536d44e24d09b9292508192a6e4614c6313b919415a82889b2d92cda719ac0499a6a49833a1cfe39d232045767648e9a44448cce6b46e4a19efe6d4dac42fc918db450df4d2775d3f93b187451ee1be474d0fe17f254392561d7536574931267f11b36925ae88d9b6469b5882da6c2fdee9323687c444656a25b6ca88f79ab94e329)
(k 8 5 12 0x4d42bf1109b41cec4d9139d8f710f1f9a9964ab10b70de57c61bdcf29b92857cf29b136b728e48cd4ca2fcf71065b85fc952e2dd36b538ca47296a24701619190fe772a24a4f55b9298ca0c4a6329b928b711661a6c1bd6e9109b91a0443d134656a1ef292333b13637c8e4ab13285bc94a3c644191620cf681268ff1cf4f07f90b0c16e9b10f4192e7b94ad4e34d0489fc875a9251169116a7141838d1c45a8e9330e220e2771bc59a4c101a69fc81618791ef5f37a6e46dd))
(br 114
(k 7 5 11 0x26c8b9d88b839231c53b89d3422c718a9114d84dac5ff1d12383883c5491c05368c88b23651a0e0c6029b4089595d17e93a188db3c24d9e8ec8c8a93580ced36f72a22769b80bfc8a88324e6a4cc9ac8e8613b99a5f15aec1ce27d)
(k 8 5 11 0x26c67a0c3f87f1367d8ac44af0b747666e70b7369ba911fe6784a56f1d0aeade52dd1a8c31cf193e81dcf544686f70cf619ea1fcdd889cf07202ff4d9e41fdfe0ff3fa6c8784dc46366d3781fe231b1cea722a20ecf222ff3fa2c80925404da6ea6d023fc3b92619ee7202ff4d9bc33c9b2e83691b8eb3cca1333fc3dba8b3c907374ff1ba4d083cd56a7726a8e90f4551d95b9c0da73a1e0e07f5a9b51d7fa6c39e567f91305d3cbfc1e6430f37a4ce2b307f1261e5471d07da6c8c618c329d6f13808504fb1b1063e91b4891d2771b38cd41c6a210f3f47e3a2c41e676544c6a33ec65fe0ee1dcf21ff253ed7491824cfa795191f48ca78a3aececee6d0f247d6a39d1639d330ee8fad458892dc6534f3ec642456a3745748a909dce745ade1edb)))
(br 124
(br 110
(br 60
(k 8 5 12 0x494eee143cbf2764ee0e07749b862616ee17d88c9373b618194e29320e1c63e8711947d0392844dc29399accc365087a5b199d824c51cee670f2fcc35128e91963998c322681ccc9dd164231c619dc1169389b844fc3de433b147238192f0f631cef3b8398c83841a4e268792b140c3b6cac43c6415e458eec5959f755878b31dc3b9f6872322fd8e1bd4346533598fb28a61c64ee931458ca2e2614c96bec618bf1869b49b1c44ca67d89fc85867708389a428b83ca4388777091f5f899c64598b31dd398fa1c9c93639b292b4cc5848d2da8e47c389ecfe1370363c941bd3322e062074757a3f21628a59fc9187f25e9b7dcb43ba5646c7c8391345abe5317)
(k 8 5 11 0x3ba471f2063b9267ec4c0aa93aec9487859a4e27331133bbec1acaf4683bc7ca1c0d0f170634187734857c5c6d9dcc33890f08797c5c3dc3b6387ba26710f738c0ceebf30a44838b748e2228cdb137238185f95436e06670de53bde3e05530b6c0ee6122db64fd071070f6198e7614e26b1f2430337c8c8faddc22772b41c95c0c9d9c2445f620e0e186074712f3794f1f06f29e3e18606f74389106f232e14189b106386668b9093c459ac40d1641e7e2934b0653099c2d8a741cfe3e870c20c2879fafe2e81))
(br 98
(br 126
(k 6 5 8 0x22c20e66930ee4ac6f88919459849788b95a66227498a88b9038fd2652690ee949c4958619ae761ac90a6e2e1b49720c44c838b91320e665b1dd0e81)
(k 8 5 13 0x1069b1233ad17928c310e7183821cf238c5e92771fe7d879252714c61e0fb4d96d3bc94a5a46c183863c1c3892f7dafe26930412d8e241e4209338c1e6a2fc7ba5c0839dbde42630bf83ca41065b5fa42485171792c0c1867640c6f3c81de2b250a33196c37903214d85189dbfea63b8de2da38ca58325498a320429ca3184b733041c957f1343c7c444de445134650630911262f71398bc4d024647fc4cf23890323283266711ee819a838bac9791791871526666f1eea71162054f1910e20d46fb0ebbc8af538f724ca314771b6cacb6a324ce57138a861041abe260da417ba041bc28cd2831dc45837904c26b60883c4cf713614ef7369050240c932969794c3de066b18e14cb6773cd8c1dcf2870fb41d1721c57a0f131c2504f218420e2e6f6091522683d755f2f2564ad4ef7c69c64a8d))
(k 8 5 15 0x17110e3096594921227330de6194f4f40bf460830aaa45537251d6253031fe94bedc2833ccb4276a88a4bee2b6d72861ced1707da868730b84419b60ee26a1c8e25f1726694bedc26d0c70c24d72a365a043c5cda217e87dc1c7089794c77a7c540feb783ca427e30d3e22a724229dee1e4f78a88fc5c8fbdc70cbe529b0ee20efb05363c4d261ee6116d8ba6b2981afc2486dabcaec7c41cf2b330853cfc1e55e15f130df037bd1447c75cbe2e3de0e1e45315f0789d76522235f0f788a772f22e1ac89a6644ec6533c917609417bc7c14cf2af15e7b8af95a462a8d0ee0ee9b618c33ee822fd2241c3fe429b29c5fbecda22efb038527475f93b6db049a2471722f2b46424dc21ef1127703a1afc708e11352641cdb46accc2504873ec50df6bf05f686eba0cbc7fb6c31d3613bb2d0686f78acb64a71)))
(br 140
(br 64
(br 110
(k 8 5 11 0x8994f878b553e5e44426e5f0744d8626e46c711148e262361fd3c3f962cf87acc3f47ec048084bad61e779d90f8fb6c30e220ef113094728ec324a2c66acf0c643d871d07e1850e20d16dba78a3b6c20d62cf0e2277358d8928722d6a28a186cacf70883083a2a8c46cde9b91c0c43cee2d892384f213f6dc040e50635880c8db6670b33b9e51a494516662473b809e53629c89b146d8651e4dba7c045949e8887f1247b819351717)
(br 126
(k 7 5 11 0x62a0e43171b61b69dd8c1a58e6513641b162f371660aa71106c58bccc4587d1c5fe40cff1069bc5c4b8ce3b9f5464ac26ccb030c27743820e767708b3e8eec76dd3c5188bb294d1560222f6529cc228c6105b62e69a68c3013e845a6c22e2e1166db2c8457c4c45a1d8b390899b6674687731c30a03031461850f1f328db0d6c722f1f04b947759b98431ccf9dc548b8c747d013396c4690f149dcfab5)
(br 142
(k 7 5 11 0x26e068b2463d0f61e88fb6caa39055439fe47cfb539844393b638419e473a1e2e48ce77f826d06a381d446d91f0795bc0d0e1dd660838bc0cfb4dac4545164fd3318617ea38b8a74bdff511fe60ac5367d1f613723248ff10336a6c369ca36e464da89c46d93b8b95f4ee06a68ff47d331b645d7e3cc0e7e40c2de2645cb781cfd6a36c535070326e4701)
(br 166
(k 8 5 11 0x21eff0cf838a34044064a9b7facc17eff5a90761b1c33c4f3e891d443ebfd361c43889b510dac512f4dc051b1718a2de0244c7907936d870116b0f9d8670ce2356a693e9dc117170798b9be262cdb62031736c8b30433e0e493eabc28df64592322e9b348a3cd4439e41cacc91a2e28e029b32863a5c7da6ce22fc90a6c1ae2e8b628369944062e63c4cdb469170c733d464fdb7230469ee2e9188b116919a4db0107231ea21b463c4d8a58d1cfb03)
(k 8 5 14 0x14e6118e31dca3922a790394b6971158f99cfaa30fa1f62a43d8edb0af0f7038b9170ef251871563c4c6d8c219e6d4d431d466dc546d9a4ca1018b9bc53b1c5aa4adb38881cec564da33c9221ea23953530836a6d6311115249012c672455c2e7146308bf319ce2d91f639452ea2774f5fd44b181bfc7096218c18cce16ce14bbfc23f032d94b10ccecf51c8c5148a9032dad5fe18e46db202a896a203394468a28e6a24751276a898443d4701ba89b58c5cfb6d)))))
(br 60
(br 114
(k 5 5 9 0x1297d9b430a3480a2a5144ccc38ba4701133a78e70c655bee4715b6823ca63a7d)
(br 144
(k 8 5 11 0x1011ce41b141a5fe116ff70c94404c5459031bc62a2e8f17206a188bc0d623fc45b84879fe45d3c24db6c38a83fe723fe46c327261c5c25cc718e8b34873a6c91a77033b8db22d5f4f809f40c64994c3b9266120e1fcc28b32917070a4ca637b1c45e0e8b62845c1c8b91667bfc22dfe4cd1781b84db2d21e4ce0641d0f21edb9793310163a6693919071630313b8093b4cd869b0f63e870c0d336294d0f6c380a2e2edd)
(k 8 5 14 0x7d08b24c7b929514e4545033bc954d2091744ca3a66e111763c1e5add07fa46db247291236dc5491a0248c7fb6e2b4d3e845c0507047d0143c5e721de47036ed247f8774390f20f4b4592343c9fc747089339cca8b11b3e9be662c4630b14d8c7231fee121e3fd4739ea63b90f3fe56651ce888e1299c64a0a6972027721e8b25e4461e7593908f298990791c948989da5f3f87a0e41e473323a203397f87d41e46fb638809948d22c2d82d9cf0f518870a380d3cee919f5b6474c51627f88b8e994888ffa68cf1373b536fe7d2523140dec5a3d36e2e110636c94947a6dfcfa378c71367d136b1a4c8e061dd0726c39d162068ba688b839947388b81b143898a11a530e7258c67d4d8e71dc2b924b7459ac41870ca4e21fcca629037d8de28c519dcfa1c4c51bd1a19f290ee650ae3d8dec545d1e2e6d)))
(k 8 5 14 0xfa4991a6126a90c5448c0aa9389d1c46c55fe4a61ec70da1f46ed966a20c96d96421f74d14399cb6270322e2349fcb5f6e511312489d1d0e1c43ea2c5187d5f9173529e1f448e671f07d7fa6d468988e944418e57e6d81824713b689311a45c4bd26fb5f899a4e26399693344cfb8e9c4518e13884cd26bf309298e91528a26691c1ea24d4fb8adb4949367dc74927d72849a564a64a4ac95ca62e710da1166d3292945c979fa87b0ce28311728c4b831a8c61bad3c81c8ca225caf48e522bc9bc7c818ff8acd4927d6db04498aa1f6931668305b41917909947a26c24cf6419363a45c499844dad499a0640d060ab2549b6c338879564a1fd36b36e833d06fb0933b837a6d06639a49fc7416a7f4d881ad433cb6fb41994da0f446cd21fe3bc6cda23f1b1350d3258d9b6069b1f611c87182e1a3a4cfab1)))
(br 60
(br 110
(br 139
(k 7 5 10 0x26c4d9c462843e22e1ae8c5575164518a2de8644dc22dd3640517211661de7640d364ccdb459031062dcef111f61fe263152936eba8b229031365358b0190ce49da962527d5f90220488902835b8db1f4b707f61a422de029baf883a2c80a3441c839eb0145845c1d6e8311622e664bd8e48d0240e429ba1848a5efb2021bc915fc0d8b49)
(k 8 5 14 0x30d466d96645cb49193b22e2648e4a88ce419e8d3888f96f0f6dca4494930de9b818494c39789326e46c7838b1136c70cf81ace234921e30c43e760ca92a4e5ec511187b858e1c262cb47098b3981831e470712f4ec8b62c4c58c449192324697c4e5a106233904ece1878938390461877438f7499c58e0e31f6dca6ba36c628b188c0e924512326e06888db0de630c791c1c48e0711a4a0418b3b4393b6d9033153992849c4c91c1ca4c0e661b67d1266d9c4b724627a069b07f53ceec56188987b8392ba4ca4e110f15f0794b151721))
(br 98
(br 99
(k 8 5 12 0x91a2e3ed3489913378498e4fa40c4ad2f38c3c3ed2f38c1c24d7e9189383c4eba27eae9f40d74b40e2e17f038785fd8e266da6ca444d4f0eef721e7fa2ef520e20e89d7533498ff4cd1781d34fb2111a48d361fe1ec966d2348992387923839f44be0e9b4988fc3d073b83792131bfc7bc8c4683e98d214dc5e0725123329032471320e89ca6424a51308b4dc5e921dc8b4689192394c1c10efb388ff35c4c246061fea3a5a5e252710b66b89c5cdb2d)
(br 129
(k 8 5 12 0x6fa6c8cb687d22626c6f5f9b69b17026cc6f7919130d6244823eafe2e3fc37c4c53d1f0d7658ba9abfa4c9448d17a4889d251a29e8fc8c535678b9178992345d1f5184ed7f17b8ce447e46272bf44e2f4936cb40ee6f9190f24a9b9d892a6d498b899d6429f23acb84fa1dc61a4c8b202458ff61a6c45cee6f1233188bc067212b25d2336946927da688bd248ba2c1be465351725723a49b65b211173ed062fd262fc5b91b178f85d19c3fa4c27adc3fb0d3625c90a6cde2fc4987f61a6c49490ade2f1f09130e426f3b86f20e26c0df17809b69a1367f1c26d96c851729)
(k 7 5 10 0x73a0cb099489a1e4a60e7d1267389216e77202e736d344d8af89cb4495ce7da02a49131453b92f4dc0407748d8e4b49468fb0e736c047aa1f290419fdf74906d8095d20f2d948fba4cbc839014cc49276525ce6da6a5b210de41c6f57c4d1717)))
(br 122
(k 8 5 13 0x23b3723a1f5b6710ba20670984fb3923a385060fb513883ed443eb86724511a45c63a34e227e92d0c26c43c95635d3e87d0ba46c45d6288d74fa7f22d2430c8230c71a4851b854945c8191b22dfe8bcb48788b19e9b9c8c722c92bff331da886dc6c1be9a26cdb61c8d2526e206a399c760236d1125624a61cfd8f0720e18683cfe4a36d17171c2808c38383d9fe2e40e3a2867089b83de440e871d3e9111870717f1736c5f8e12991d3e89b61c0ce38510745e5a1bd1a4fd433e9110fb5fc5c1757f0338d26526d24a525293e861d5e020de770fac73890747440c83cb6526d06122d0f117018e845c1e5a6521e2c50631e6e30e0222c9d90eb1ae9f48193b80881ceeba58445c04ca9b0c73ea0240c4ce072d949c686272bc9627d099a2e7194cb5c321)
(br 128
(k 8 5 12 0x287290f7b6c949286f0de8aa4b1b59a344ce0640ca79254dca4db1d1171de724a68631c73c5c5f8873fc0d36116db117032fc3ed8e81a6c0f6422069b36ca63a650c74b8e7106378729bca697a79295360e15e8b13b369ca639b6970c743d2645ceec311d4e4da29f15a4d44fe1661be9a2dc548fa525262ae54693b11b59c54299392525362e92c8d6620e9324b1f6392927349819b48a839eb33b0e73de768d834cee2f39b6b94918ee54e3a46c2ce76712771da1c85367d)
(k 8 5 12 0x43c3fd8e8bc7c1b62f0320658566386426108bd75c2878e163ac49d9b645c6dd7488b848a18e1de0640e864123a9186f0dec37b95f28c7240c772071d639031264917ea314a6c5991f43d8ee136ca422efb5f887222ffa8859c1c8abfc4462e2bf117fd44638c72385fca48190388d462e41cff1175f9fe39a698d3618e40c31a275faeca41fd6631c551b491fe174819b6ca2bf110873ea3446bfcdb8a87d0fae104696e764cc89c1c44d1b0f5987d2ddb6310c740c55d375f2874d3e857d675d46d244991a2fe0e17f13222fb11f1f5c30f22e4acbf2572fa889b2fd1fafc1d8e1dcb73ddb6014d375f2deba5d48c1f4c34d84db0f0af7819b65271)))))
(br 52
(br 148
(k 8 5 12 0x28d36388f72fcda0fe7d6dc942e9353f43ea8c8b1fa3dd366d819ca12630d1741bf49a9359990f1fa9aa5e9e7d6dc048983bc7c8f91713126bf81b141070f6e896bd487b74fe1ba83146ae9f46d9ea1bcca28d473e9fd2607af53745356a46d0136901599f536b122e5b8fd9888d11645db6fd0db15e8da2dfb218088d22e46b1c53c8dd2c5d0498bbd5fadb3889a9ac468da51896c5c6d5fc0ca48bf3688b46b1d8a91)
(br 164
(br 98
(k 7 5 10 0x3fd1f2443fcdf1311b7387d136817fafc8997e222bf1117fcbc29dfe5fc4d22c71fa4b4c323661a6739488832e8fd23437a2e2626c3bc7c418ee91518830a63fa041fd8e37502202494df033ba457f17)
(k 8 5 12 0x174123032ce260c6ff6da3436dfe1078fa347f91b51a6c469b6c18a867881d462e41d03a6a6d627d11545e6a12f61cec8b4d91a22636e2a8d0db1552e489352049ab6c8afd38825f174dd34fd24648e861371722f757ec84a7a0e4cc485374d7f88da7e30e774f8b8972342cd599da6c234ee0b6b34dd36471518e58858bfc7387fced37238a8b10ff4098cab8f858a0411adb11aa360b0e2f353ec0426c20e2ebf8191b237014881e8418f49b2d18206791acd367d58bd41fadb8d85fc1c6dc0cfd1164d4086da2c9a9547ea5e45db6116db53845c5c3bafc5291808db0510939188f9ddb6639a857cdf234dc0c3f83e99c96a4a7f4dc5d62dd))
(br 156
(k 8 5 11 0x46b0445e3e1469b23a4181d443ec1b51f8bc0d614dac45f85fc76a220922f51fa49517b28b726c1f96e4512b2de1e59d8562dd0da147233184953663276247254da048248c3d87bc8d2f31a458e4c5130533ecdabf1468981b57f034d91345b048991f46d4618edd06f419b57e918bb1426c9a31d8a40c599b68d18e81d3436e5efd408b7122dd25efd90846d3646d347f9f5ca4cc9dd3c819ba234ab928ab18f4391c3c9091a2354e14cfa1b7251b636d1aa70d6589f4c62cc6dc943ddca7d9d9571f9a83ecd4a7d342a8db4de9e810d66d933535828b06dcd51a286af14f90d35fa1b4fd0a346cd58a116fd03babe1e29e779d87b2072145cd5ba9125e29e5fcee9a1b47f2767d5885513b5897e15c7f519b4518aafd40a6e2f01)
(k 8 5 13 0xbf3885f20c8e98efb137ae8b34d9f562f510216b232ae6a4bc90cec4d92111d6dc0d6a7d98c59b3d62dd0f648c7ba5f150db113184c5ef234091108a28d8e20cdb2d1f61b6226381b14918c713b7eb6d02535ca4bc91acc9dae2db053c9b40c8c99cbe9a20f2f3eb962a5348fccc3749b9d91b20edd20efda7872c1e672f13626cfa2069b245bb2390831cccdb29e26cdab109fc8e063ec9fc0cc6818e9330b373c54818a35b8814d89122c8c234d653c6d39487b6d873b20608ba79338e9338fc0c51915619218191599c3db623f333ee5e234dd20e1267d30ccc3d61ea7206fb9198c6388b18f1f6eaae6b01))))
(br 148
(k 8 5 13 0x9dbdcdb23e47e265f88305d8bc4d16c52c41eea7469212361074f8bb6dfa194484d6fd62a447b9213ddc21177ac0c22f1f81d8d3f06d468819f50e1f4368fb2549bdc9163903599ca06da1c948ba45b6711ca818fb16f034d889a1ec71339098b033952621e2869317e9b819b43b8db11a4da6b03368c33f47b849afe6a6d1337e85f9b526db09b24cdae538c042fc8b1f647e2624d7e6d81b158211b2d0c22374b6dbf429dee45c6dc6dfa1b63bc6d6e6d1ea43c70c4cf73b83edee775f9170f73691796afd8e29c53cee57bf4418a745cda46c3b893177ebd5b6710e24197e20cc328cbf3b93f2772d6386d45b152239)
(k 7 5 12 0x33a8c339eecf17e73b843dc8e9f61bca8a1e066d26a6c879fa0f63e937236394d0de1bd366b1364144c26e4a61bdcbf8188d2272b23e1bcd69b13f484fb36afe2ec511631cdb7a87e87f63b757e444f72068317e32916dd041c5d5e10632c5c738e7979ad16fd62a44b1)))))))
(br 88
(br 62
(br 77
(br 89
(k 8 5 12 0x414a67f0675fa1c29725a787f49c1c4957e1e4bacf105929264143cb3e0f230878fa561be4621323466ce20a47e03419d881afca30672c8bf3c8cf206bf36cfc28e96416070992b9c6e848e8349375ea29b37292f5a89493743f83f9472367c041dcaa1fccf918dd888cf21ca340c667628ca0cfc1b59e3c87f256735fc1c9d88d9be470392c5c8d9234cc999331dcf6922a317147378c89ca471b06924c873c87f2dcee020ae9993b084b3c9e2bccefe530daa08f20db335fc1c21cf2a30da28e460866d5fc6e4aff)
(k 8 5 16 0x419b448ab68296441e2b4d23f390a6dd1ce1472333c51853369a420d9f399dc04368430b61d63e739cca64788891d608f5471905b438c13749f8af484c6306a29dcd62e738691259cb741267f0a33a652b5a686f7a86f23e632d86f2d4929097496c3b49051c6c8bc14a21bca360964ae94f47caf3187f16cc1a889139c939dcd48b9175783ac5ebe23701a7c864619637bac18c41a1d8222ec12da8c319d648dba91409290de415197f85fa062f5112624cfe0f3170cf05378484cf057f816cc7171ce499bc499fc3591b9f88716582ff2b91b1f71710eff5fc94838834382bc6c15ca73f3f83190e811ba4a64a4b5f8a34fc21e4ac105b1e443a0e4b5d7fcecdb03))
(br 73
(br 140
(k 7 5 12 0x1ec0f68ab1cb37fa0f470c6810ff9d8634087095736d8255c36cee2aff41e8ebf2b251e9a15463c5463d1e6a23c48e0f3554ca312f29847c8d2f3b8c71fca3a3d348a10f5198d03091b62073913f81b8481298db479151039d91313f9ac0dc2531ba17d82a310e8f1e9474546e8dd26a9cdb4aa41dd24f62a531b60e6db6ea3d7f330c10a6379b68efb)
(k 8 5 12 0x404cb9fc7c59a12eb286369292570906e3b86129955b6f73ec2994614c51d742d946c10a66d9289bb046d242af9dc0c2c915b98914a480c24ba495610bef71b6c10c180c25470f0912e88e5847aba4c257c1c2e89d9761e293238390927707638c110994c4db628eb327ea3b760648c8393b7f94c41cff29d248f9fe3fc9da474983b1c6e92520b395984b1d25336c0c7490343c73318879ce52dba8857964e90b27487a551b6819072063094caa63146879a9fc4263e426261961bcf61ee0a1b69284c95fe27e1fcf26d4249da72848bf17f133692b4262af706d8fc3c91a767b8551b6921466d3ca12ff10f1252cbfcf6f563890a527b252a485399acc0533f9b68e3dc36a774790b7606e1))
(k 8 5 14 0x14723640d1b8885a98427c5d0240d1b11b59c44308b38ba047a4bc87a064b061638e733e0640480c262e1dcc709d744061e1dcc21de2e81166144ef1b9a98c43d8e10f2cb3e061eac703d3d59f03258c710941925454f2b37fb84659ba33e36464451ea4d4ca1649eff599fc3047f91937607476d8c77091348d568f19e1d63ae421d4de531ba39c45622dd2e98db63a42f91b1b65f236406130f3ba8c3da021ec3d9de061d33d1dc7490f2d9edb6af19e18c2cb743a5bb4f0632c90184c8db67f9a8cb22e94bd47b99e6ec0dc291)))
(br 72
(k 8 5 12 0x194424cadb26a2dcbf0cb096dba43ecfe40dc228cbf0613f96e836d9352225f86584b6dd22d45b8b741b3c3fc7b92ba4418909e6460cb3f9a9c2c71037aa0211b99bd47a98e6a20d6edb9e9740e729923378bf9dc0d3626d1b16e0af3f14d919bd3663c95d26d0de1486f0b6293c91711e194933b8519942e8af45cca8331cd436857d1b318ea6f918af1113ca026f8ba6c8b87519e165eeb523e8dc5cee0f26526c29b3991a763a9de5ae18187a9745aa2e650758888f8b8831945fcccb510132a93179a9fdb6dd)
(br 64
(br 110
(k 7 5 11 0x1fc8eacc445b68f16a978cf7488f0f23a43b90622db3f90715f6d99f0320e36ccf81afc4ed6640d7e20d9f331065659e20c418a3154ef3b107036dad6329716e20cc61eee92061eca8994db1923a2de761070341c36d94c6539287f7da4c23c1b4afaba7537c8e0614c8185f93c6f299b47d8fb6783794cda222b71bcaa792221b6060eb0337c662e9b)
(k 8 5 13 0x1e9a463899b1cf25512645d36209b45991e15440d666d4b836a1c8194c4b83d598155664e50e6181ccc2a8cb1ec2447bed263fc3fe3f170f24ed2e32c7a1e4db034dc748196e31c792a8cf0f2e5ac8b52725a9237d98c0f27f4b8fb4db3cba22f091e43d82dc7f3d94d264d84653b3d9541e4c65d4b9963a0d28c91d2fcca970c6154ca20df6932da40cde40df60af3b8b9032069dc5e3a1038e94cca9b36c043ac3faccc2478610872dcc31d0c21849b88659c74c65d106206e53dd7e1848e9072dd06e5999b526474598f78e9749f8f740e4a2ccba6d20614c29a6b1b5991d0c2b31ce67cd4ba7f0679033aa3caa1035fc94db194b8b305512e59c74a65d1ee2ccf71ca7b904819ef7b379b536e9))
(br 58
(k 8 5 12 0x10372adc21f035b9dc7285d21edd1fe3a4dd81d1db61e4dd70829bacdd55a3c419ea0adc961e4951d81b6dba3ec6383cc0d096d9746da0619ee541ba423b036db768620c7fb1c9db75c22925f9348888f46d6add106106cf6e9b437692918fe26681b744cd036ead57e11c3fafca4c248e9d227ea3c0dbab541b6e329723a0fefb12e6f7a86f4b5d21072345dba0df2b0fe1fcdd5a97f37ba4da48d2d0bb3d25a1b6a2830b70df233682dc8c88b3dee05b14e5a6d7fc95ca9b)
(k 8 5 11 0x31c1bd36b313626cde6d12616c37acd1d4d8206fb5fa5c931fe4983bc94de9b36934123909bc12e6f90acd3615e930de1fcae9bd669b16640e421bd3d94b84b2f523a848b34d92926c4b4b2e190836a5c31c5d4794c0aa7db9526b72060ba36b94a69b808fb0aac718e4947a9371790cb51d12e7082aa4c40cc69b299b63265049c8df68b91708bc84de9b2e83ed9e970a65fa4c4989324b1737a6cda33c9d8cb87a4c91814e770343d27250819fcdf175990f494194fe466660ee6337a5c40cca40c90c3e3219443c39a3ccb1999a4db6dd)))))
(br 90
(br 72
(k 8 5 12 0x1ce13707a484ba6e0626c4b9dd8e8d14e40d15458b60f6c712318d8ea71ee9b6583d98609ef7819241bc4f24837925869b3b9f445483a6d9620f33738379dc818b89b07b3eb2d8e48c11af79a83ebdcde63ca420f2346c247b9ce3dcb78384d47146bdc5b94f37cf6469b81c0418e6a2dc8f55883c8420cd2c74d83ab6ca71ceab1fc2366f3ba6c40d2e3d86db9d57353eba44d8ee41c3d8e2750ab83ba6220ca691218a8ee8b8b9592467f2724e612e1091bde2b3520e5f9373b107619367709b91b2c53845ba4e226653c3dc24d89b1d255156719ac458e2131b4842fe7a3a474a3d8648484a059f1112322280cd5d241c3fc6e429b818fd11ba1c444e61e7b90310f3d9de37351fa0de71348593eaac848115a4cae2efd88a9db6dd)
(br 64
(br 83
(k 7 5 11 0xeb22a7d2461c4829f5fe970e126b178c89738a3484913958aabf63222b4922e4cd1b0c68fd44c2236ff0c6db9ec64fa45c8bc646d87dd2516696ec4407fcae0a8d92848e9e590b38ec26024044590e6916f096e92f3fc7facc358b31c51a631d475884a8d662cc6d389ba878cb2c4f45184131a3459a7a45e4652656e10870634bb6e12959c64a47c4690f23ee5484c60fb0943a2f3348e02e7)
(br 81
(k 8 5 13 0x8f04b8e9b48b8833ba06166ff658b3236878fbf4729fa16c33e068f0fe84acd1a1fa8ec648bc24cb010b34e43fd0940d9f4f22a21e82d6e7240e132b4683ac5c67a1e4ece75fce47396709708cf454818e79b82cc0e7a8d0cf1673b33bf60247c8bc4c67a1e4acdb2031721f351159ba031f31a1c33d1a8f20659831c7d0391881a0d9e40c633a8b380dd4888f64459e31afe327d09da1c097cacc64be367787b6c3e8cf7087d19ee143c0e3248c9792b8f87f88b6c2672350cfe23a7570c0e12dd)
(k 8 5 12 0x8f93d91c044688d23e2362b493e87d8cf8f90f1b6f79dc542fd063f5358ad25ba6908a9742ce3e658ea524235b6418a9f64a47ca18f70325e6790e839f47ba360212b88b6c879866dcbc5f887c45316d9fc2fe2297b85bb0907f915a6b84fa40d2f6e88a9c463966fd1030551fc3d660d30f21ec7030954809c6770341b7487a06103a196caa05f9d9a4e27d43880c0c16c9ec0d0e11b30acd0313d34c3dfe0e303679f41fa5e67887838834049aaca9eb3e06dd5f83e83f63830a2a46e7b0f6e88dc3cef3b1fa1c448cea6f3e88e93b1f83f9987b9ec3dbb11087a7e836e91b1ecfa50e660e2750dd9f83a9c5fe83a3c0db719)))
(br 56
(k 8 5 15 0x751ca31cfb2d9ce1ee166695fa5c59a6cbb290e51fe9b8f89b25cb373c243ec5990f909a484c0d2e44484c0d36dd09b7f90f376221fe978f8a6c843a94d90a5e071908fc654e3fce536c41d030ab8fcbc47e1e83c8d8e4bc43dba81c451630dca39c29b295fc0db7430ab3963e22294d143aa534d81c647288b738696194d288c31cf03253191060872981afc40c81c451640dcb074382ec1c88a2d57354b9074543fb2c9dc0c0dacb41dfc252e58890720f0107f1be52464eb7f81b0d36e90970e57bd3c39d4f2b1117ba6c679ca29c34c45ef4922644d6622644cf6a725dcb09929173fc53c4c898ff9d91381d36328d)
(k 7 5 12 0x10e8a8829ed4e526420ff21d9ea31869b24648cfb849097fa5dca2470910e4fd1f53c4c47cb246d0584bfd6622a9790361a6c8a91f639660f67581a5dba13d45a9c4f60610f1b7fa6c394ea31e5219e5309e419ec13dcafb166ff9e8ff3941ee067fcf41ee0640dff21458c73ec59bfd7e971f608d9dbfd661373d0ff4dc6c679fe48dca46e537581a8e327d))))
(br 96
(br 81
(k 8 5 11 0x3e481becc31357391739c933124aa686d966e740e6b09106598792e3257281c9042529b2488f18cd2e5109279352130347b6ccb0129a11e23cd3373093511f2b26b191037f92624cb6531fe358ff1031a5fe6b9298df2c51119190922221d1184a0c88a3db6186410f230e32e108ca051f0981b744b8ce0c5479a9195061221d0134856e92495492b735809a479319194047f07f3fe02404923fc31a1c349fe92315988a88711f2956c82691157f929319e426cd23c89b1e6fa0793f98eb7011369a8fbbac65ca1a44dab618d2584c548a9231ba3fe266724c65027d)
(br 77
(k 8 5 12 0x10720f2520e87117052523ee9621e5a4ce3e24c75a672d47c8f996322332f3fc43c44206671f62be4618c320e61c94494a6c5276dd3c86f06f75840bac9a7307d93d02c3978eb0f30182c5c32865808809e67a4f420c960b03083c94928bd92924c94fb237b875837c8def251238391f75b15f220448e4b053f60648ceb04acdef90fa8375cbc7ca03058babc1f60e20e8f9f50e06d8d9bc57c1e460de874162e22b190fb01415feb3)
(k 8 5 12 0xca3fce319374849351f60f010ca404fa41c8fa1f3b4987d236879be4610f21f5b929f437a6b0173cf50513fa18389a4424c6378389de6b0f8db6c729ba2058a47818cf218d034adee1139dacdb7252260f30f62a2c4a48b20626205ee23db7093882932989acc4ae122568198e92464639ab6c3490780a32e519e813e9050faf709303dce26395c8d8af9102829fb0320e1f6ae3e61e82acc40e12424424770e2829be370f599011153ad2479095a87253ac2459a0627a8acd61f193eb6d2eaf)))
(br 72
(br 129
(k 8 5 14 0x459942526d9286f2346d11a36c949f0504f9090146847c1c92d341bc9f2d24623e729486f8fc14da7920a234f21bc2c91338a369a51c3cadc53e42e745e0e5754707944cf7176e9170971ace125a750fb058486f06f34bdc41c164a1bc834162e7b22e42521828759148d3cadcee1ee7b0de1ec9e93daec14933920e3de9e28af744c47e9305929138ba3483a9e3ac47dd7398bbf502af07b3691f948228dd3bd748b917a68c32473321f4d1c221f3b91d76521ec87b0c414ee8f97e932de726d16e48cff23eb72467fa5cdb1b07d8ff619b52e3ec486471763cb4f225c4dc3ebfe4a7b30dee0f6932467fa341273791b742fd2648c47e465b6e9de12a3)
(k 8 5 11 0x1d46d3cc1c1b56e2631b73a9c41d2646d133d92b44c838f71b7e8796eabc1e48f8392f44c4151b110d2f50dae75388298c6e9433dc6c478444fa7b9cc4d5e1a480a0a8d3f44151a48dce374379b4279058da34d2a710544d1a226eb7eabc7588709994dceeb5385fc4c829054691f7ebad5f3940c5c6e8ff659170f7379b4d20fccb1ea18c7f17031b2c697b86984bfd1a1b4539961e4da1952e0ca690f26d2bbfc8483ba2f15212dd888cb0d2f57fa1c0fe464adfe7b1131c24ee0a25e530f3e8651fe3761e7d84a4d46c7))
(br 64
(k 7 5 12 0x107144459d7050a282c0c3784f414da25e6923e1de5f453cc5c4ad4f4587b9bc9187b41dee63293059283d8e21ef234d9bc418e28b7c8379e43cbae2eaf08886936bde46082690cb33c65fe0cf2f1fe131b18e2630c2e191bdc9192b2be1ea6c1422c66358f72587b9b4828887b1c63e20a7b57c4df23e46d0dae70d23e48d9b657050a2c055e4ccaf95c4e2ea7)
(k 8 5 12 0x14d14f2da4b1c81881bde9230b7420cc38188b559b422d261bc37c8c438ce27af721e3eff5385b20a93558930a72c93398bfc3fe4af72070951be41f6464be2622d098788fa464b24df20b2c721e22e2614ca0c563ef9538f906f40c919572b7cbdd5e710f6368dd1b5361d636c141be465b83ea5d163ac6ea4cb2af2567f89b2466ea3d86a38185906b4b9ba21edd2c9f4494e225c369dd1625c4bc3cfaab63843d167111e07594c8b49cbce29711e16cee2924ce3eb721225dc2933882be4a710e2c730889a1eaf2567745aac3187f12cb210463298c747a8c24c499ff4d3187da06b7458cb47c82c0c9591748cb6af37a6df279)))))))))))))


end OMA.CellWave1b58629c

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9.H1 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=true→c 93=false→c 98=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 noRed noBlue
    have hn : ¬ OMA.CellWave1b58629c.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWave1b58629c.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWave1b58629c.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave1b58629c.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit5
      · dsimp only at hq2
        subst hq2
        exact xlit7
      · dsimp only at hq3
        subst hq3
        exact xlit9
    · intro x hx hbx
      rcases OMA.CellWave1b58629c.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave1b58629c.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5
      · dsimp only at hq0
        subst hq0
        exact xlit0
      · dsimp only at hq1
        subst hq1
        exact xlit1
      · dsimp only at hq2
        subst hq2
        exact xlit2
      · dsimp only at hq3
        subst hq3
        exact xlit3
      · dsimp only at hq4
        subst hq4
        exact xlit6
      · dsimp only at hq5
        subst hq5
        exact xlit8
  have comp1 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=true→c 93=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 noRed noBlue
    have hn : ¬ OMA.CellWave1b58629c.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWave1b58629c.closedCell1 c hn
    · intro x hx hbx
      rcases OMA.CellWave1b58629c.r_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWave1b58629c.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit5
      · dsimp only at hq2
        subst hq2
        exact xlit7
      · dsimp only at hq3
        subst hq3
        exact xlit8
    · intro x hx hbx
      rcases OMA.CellWave1b58629c.b_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWave1b58629c.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4
      · dsimp only at hq0
        subst hq0
        exact xlit0
      · dsimp only at hq1
        subst hq1
        exact xlit1
      · dsimp only at hq2
        subst hq2
        exact xlit2
      · dsimp only at hq3
        subst hq3
        exact xlit3
      · dsimp only at hq4
        subst hq4
        exact xlit6
  exact ⟨comp0, comp1⟩

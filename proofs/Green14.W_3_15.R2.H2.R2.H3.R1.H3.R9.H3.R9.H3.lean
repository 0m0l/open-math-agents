import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H3_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWaveec5f2d75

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



def rootR0 : Nat := 0x2001800000000000000000000000000
def rootB0 : Nat := 0x1028148401004000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 108 ∨ x.val = 121 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 120 ∨ x.val = 94 ∨ x.val = 99 ∨ x.val = 84 ∨ x.val = 74 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 124
(br 98
(br 85
(br 123
(br 69
(k 8 5 13 0x274e112b979bc2855a2853b350c29b840a3c3ba0e9e569370ef454e49c8c36f95c2c53e0208129c94a7c06961bce129f019986f284114df370a51cd430595c74418a8cd49b9619fdace24f421c7927c892c271b7cfcc24acb5cf4b5d44e62743769e8523ab08a6b769f5d1ba2051a204993988d42d44106d61b4106d75d309535048edcd0b3f29e13f2991b4113226496194de52b76d73980c7c57d0a15a9f4693d699419296b11d556d6b7994999339fa342967a7e95ac914f4f51b418fc442d7119e93f9a8ad52ca5cf6621433d2bd3f9595d038ab6ba870a79c8fd1033d262adae8814f4ad26a95c267e4f27a428aed14ca446624e44750ac31fa4d67a1c55b5d8f9bc5644d6fead15b1daea3e6e0e26f23c0df0b989354c67b5d257256e88f2966e91f4e9d68923e7e9ba11f3f95e068313)
(br 79
(k 8 5 13 0x49c506df2b0ad92ad624e0a33db7a165737137988852764a391359889da08a0c9c830b5cd64e285419ea166e6f050c750a106a19289d4770b232b2265ba2c36328b4b9a941266dd95881296a6cd42066a113311c4817ea766e144286d35909da095a50536142ad15a9d9bcd46e927a08fd282dd9595e06ba0cad3a8192c2c508849ed322744e8a13ad664628289274de23ea714d93849acc9416c4dacd048f89d1c46192abd030509fa76b2132dd10a3ba3420e7e1337d3ba763e2341ed029d1732b73369d142849994993c8c4bdba3768a49c619ba050a9b8ec049ca7aa091a24e511d42891f06b44cddfa992b4308992de6144a354649d2523e9ed044495556a7b3711256c91d151f27b250e63f512224839ecdca29904c94f1d46c050b11)
(br 64
(k 8 5 13 0x1414742663b011365048f8c90fe561b4f6a13992f23a8911147a34c2af12b5395e474829fb1f132770a12694e3893214257c95132882c9bc6ec7ccf2b3989fd6429c8993c7c44d04a08719b84bca615f593bc141de5edd0b34192c2c9e85913289a0c4c1e443cfe3e4bc1c6df1fa789fc8d365644ca4ab9c751f3bc049e9d292566664bdba918566e66510e9b9b95110f3f2824de3b532828e9de3e26b2b256565ba7084389e2853b4f2b32ba0c96162b29c8c39fc74469395463a23c4cd467f3d08f9fcae264dc9bcf4fd11e47c4f53a362285)
(br 54
(k 8 5 12 0x4f44267b2714b2521624b2784841c9c619ce3e0c933a0c56d2c4d51a712120e3099ab84416721c4c39a83b8a541c7e4b01278a6a0c155061567247d2b39a8484889c266ae114a43c04de9d046cd49e859238889d48d1313d5bd1216f9a9c51b2b8481eceea114a28a748f92abc508a746864c2c92a469bc265e22244a6c1a54e2233d84838a9c1c48799984968d278898e184cdc2b66f1122221e12c94784ae6e16d0e8f1099e8e19a92b24b0b27a42497ae731a9a573720a84de85)
(k 8 5 12 0x4d5232b2234af2744ed066a1bc104de856ec2c099236828393a471114a888712754948ca2a972f30c0de856e86f25e37a15113295f4fd4f69cce3b01132105388856ed3e1627e85234cb1a653d59a584fca634cdf1d192fd429c6132b04154a614787511ea5578992b43f60aa53c90b06f0df0b509444f622992222035d37d150a13f699e49f8a53cc1437a84105279bd32714ec94a884e943590b1a953267aea4e18652932a3071c4a74379316494d13b35a0a160222444b0ca0a64324714491aaf282325062664a27b41a9a16231f)))))
(br 69
(br 138
(k 8 5 12 0xd34393e649544cc9621c7910e9c984524f22be0a29e87b4a063a4d13d13efb40a1224c6f1c2813c9b41e4708793bc9419d0e1e4933d368a7a85118e84167a21e726510f110f221da6a17ea948292b0a350a82ef44c8292b88913a08b5fa27c8f0e2709e4da8907121d3550a223bd331d6791131152ab442dde40666584ef958813867a4cc77c2c9f9338b899c443cd063f3d4381f73f49a67170af508e32b1eb1f51809338abe9e284719fcac1c427cd3619f85867e7129e571f828f50e79a926712964fe8628d26ef1ea3d424ce23ccada6a70812f8a1bacce28c7714f49a667157945287619fc065e4bd4b0e124cf457cacad2127d8ada0cfe268d)
(br 153
(k 8 5 12 0x9bc741bcfd9b856d3e4b0b15a2355e474c23f51d44c5c0e2568e6f5948fd0a739ab64a1ead38ecbc709378e88111a610c242a262f3d20247ce6494fd3086f10252937283119ec7d6e2343286d46a9c4f66e4d5418085923a534f86545d3d4bcfb37a850a1546993497bf42de968d3884fdf72513e97a4b0b14b388989b50b1714a38c455a8709fd053a6e8dd41852a5ef58e89793f42c961247c7aa345be8227e6f2b8b8892349e91f6e93d46ce4959f63ef222b4dd2353e4793f0ad4f66efd8fa1622a3)
(br 126
(k 7 5 10 0xa0a24719792f398aec4c4ad26730815293eaeaf13d53937858a34165622454e2f3d1456494a4149ba15272b11255e570b97b4c1c45f4989294e164bc9351d2c899136492b8891744c8991343a15262c245c41d654689ce63f3f)
(br 132
(k 8 5 13 0x42e9713125a591327a8e9e6af2b08e91da5c16574f13d6983cb4d0a2144392975cf68223a4f59249cae97171d64e91a234224da46dbcc22163268689c142b6274123aaf0a13689346b4ce624d1715a4ec9424e9213b6f3864b1da594b1a73d49427b4175c4c46c750b2f25e498a10f26d07127879369111ccbe8d698a79c4a7a3446912612863265e13d56cbe267314397a264bcb7c4e1611aa19ea15d7370893691a4dd5919289d749e4bc89d4d370f2185924942935444828893691a6111a3bd0e113111c244cd62685b784728236a1d273f)
(k 7 5 9 0x50ce72997c2c468a7dbcc2494978a79ecc50b1723a11a739e89d44c4c89ade27a8d53e3e2351f1124751312550cf63f6f30851c7c8f92f9288fa85319ec5c2867a13eca4754144c4d0b3f051a15424de262860a26f1325f052693d21c92840cf6270536885d153d02fcde2ea323b0505f9f8819ec4d1b39)))))
(br 81
(br 79
(k 7 5 12 0x71035c9d1221656514e8a09d55b0915b1509d0e25691b278492b2b62a3920a8b917a0a0223484a62891b880a34c24144fc9fc9e3b012122362e27602154cc8c9390a3f4d23ecea4fc42b744ce6e95bf40e6757edd43988f9dc41cdd0b3d4c89ed048a81dd0b3f99bed5a48d2b0d7272621863aa2ccc5be577501a73730c7420d5e699989b8d71784cf51b11)
(br 59
(k 8 5 13 0x809159590120d2b089265065f13a7dabc444dd61a3e4e08b3521280b265e5709937501428fb44864a14dd13301978a50754ca14848fb1d4a21e49ed062e8977884cbd170c9848a54a484bbe564062f3f0514486ea26221554b27479ac22b57163be8569467a45d33277781d47ea24bf091393be2e0e6ad2761245051938670ca3ec4727023144ca732fa665e17d150752fc24494248f62e2b444926123f62a45051938490463d2fa667e9309cc94ddaf90157e2e04e9fb094492b374c35f0714484ed050680c5d5e28280c5c95843d6622809018b86ea251e852567e88956c567e5f484d244ebec498ad8ac946ea3b0197ccc4488922b339189da09334e44e67e1d4288eb3341a848ba248b8f2853089fb2464a140ab116ea2586274a0c5c93c143093980a944e5ba9ec45331f)
(k 6 5 9 0x8949bec23488a24d6075a091527170897d8938babc10e578f28d06b469862e184792b5f71509d224b73585b9ae2e17c17ce69d2b4398739b8ada09152709)))
(br 87
(br 60
(k 8 5 11 0x475251062951b4b052a34f62749341cf4829317e8d3126a5928fd38422a867a41484a2f3d10624d4b25a580e25199a7415dc23d4e28d10b13d75d2e628927838526a51c2384f538a34a68a595c8d3893d70a262a6d1424e91e2747793a45144415faa5448919c4a0c7c5860248ce2450e670897ccc7a9d64156e4538c24414e252bed1a7706712580a74832788accc0ef271ed3a737d8fd101938ee4ac808b29b39a74de234c281)
(k 8 5 12 0x27446a3c45d1a45c8d47cac294f611e610e6469c4da3f4918fda09cf1713afb40a24308815093906fa0a044e5fa24e7a6d449043ed1a4fceb4495711b271122951b2f859258f89d0de257093aa248d4f838a3449a241be169f11a29b27508e315093bf54227433935b7a168d104e3090e2528529ec296168f50c94da11385bf485a9a44dfa9d13e7e85be4e9d2790b30c9409e7ba780893da7d2b9c889a0c2ede095d369f0b13f4ad1a6711a718abed0305))
(br 105
(br 60
(k 8 5 13 0x29438a037d8aa344954950c74426833d20a45e7a27b177e847a864a42d0111a7113a1c5121c51b4b27889425051422bf31a6cf447c964e14cf51eb011de52a862a6d13a476ae263179f893a343244e9be4f0b077cae2efd1fa50838c251b150a17e8a7c2d3b2506faf87a9014e9be9e24e7f1da590b1159584ca4e4e504df4f24a1c656266473f828abc25150be17e122864a425df2714282c8c4c8de4fe663bd27179e9dc202999386584cc9d2b39ca61614a49d4f3d8b83be9f170478de82a664e246a7d2e67018e8f529a7ec747ea9417c349de2e0533499d2353a362a81)
(k 7 5 11 0x10938a36626d25645d15a0a048b8dd1de21888992128d0dd3bd042dcc4c223aa0c5c3bc8f9bc45033d1394f8c922f533b88bb0c7a91539a9d0227a80c541949e50853c55172689ec5e7f2322f1146a1c3d8891ec85408449b49b88995a042566f40c2e5e42c809422027723b3d40c5c858a58b9ed0e14e49e56990810919a424a3a81378774fa664f010a79393f247398089cd865648c93929c60a9d))
(k 8 5 12 0x811de53ea2384fd84cbc4f5024acce14e978934f5de6d84c4c0a7779348d4082990927cbc4251a4cbbcee791fa3bdc2494283254fc2c7e9c23f4e3099791d42448c7ad2e3a4dd2585a0424c6992838c9464bbe124942fc7602773c8ad47d2b15a20ca2388d6284b22246f256a740bbe262561130bb7a04584339135387aa9edf7940901374ef2f1124f54150c37d4c53cad031f2461c499808f50e3590998f9414a54f43405029f82a749e89bcc49e99cda1a456a7b0911a4f67e812793d0de4f6c611b178f99c44e5f092124f502234c33f438144a6ad2464cc74406468d11f919019f8a6a830146a04f2424424ee2267e5f1ea989132867a928538df2323a7340891c0480837c06172708ec065e4063e73071848998f94137a14ee7908f9dce61bc3b89ecfe468142a1d3aeb))))))
(br 78
(br 81
(k 8 5 13 0x404d7233743ee02a5123499354950532440eb6929a624d2564c5c8a294dd34cfa40495b742e87f3bda6c14c8c10ae4952707070bbe7a1c4a192c5c2864b3319220d32194779cd27097d9dc699927b8c19f8a13dd6f3f8fb284dd778c907b92c57b5cde3e032c5da630ce34b1f620b13ab889b043ebecc9a5c244c892b24fb349c23ecdd16e8d38ccc9e1bab70f661a847d91a713850a03dcd63e92892c7e02c92562864a57c2da576f8fc1429e3edd81a2c26e71958256692780e24f8bade526b4c8919ac38a2c9e87acdd27090fa26438bd58283828771ea4964e9592591c14988ee1de57176989909991c1c83a6280845adce31f6e87b1ba92c1c11aef9e94192c5c6ea4b3324a4f5236095148c2149ac9ce29346c25f69f)
(br 87
(br 64
(k 8 5 14 0x3241dd924953617c67419f4a708d20cee324835397495889b24faf70ee11a891ce829ea202c91013264b053b9bc2881dcdf25101494a22966f9ea7e0a3bd3d1fb411fa89c95927d1a6b7895b249f85becf61a6c9037a472582add3614f271f74b06f1f616324a242c7d4f82dc95fb0511d8b9f71308964892d2e0af74193c3c8c97b86799889d05fa20c4156e9b92892b24f710644dfa256f713619e820a29b3d873d86572710644d2b0e7b0cf4f74b92c14fa44d4e41c496167912b268e73e8e73388329cba144a738c1444c4c20e5d3cccdf673)
(k 8 5 14 0x20d3d12650c4c528c9508710a6511c2389ec479ea832e844ca74b48c9b2a6837b90b10964870c24739c51a7b0dd4156e9b0a21e4e1528e11c27146a0c9e0e28d24c7e96e1c51a32441a84bb13044d2b84cf53510928cc49ac0592f709e9ed925ba02234b738c14e66d22e2133d7d909414424f6418e634ea65d07b8f7279a66a11e7b11e4f1e64a45e8b016484950182a6d6e2247d87980a0d4a770717d899a2e8d225a612583b75ee2243bc04419852e8731130b1f67b08985a3e83279c60a9f))
(br 83
(br 129
(k 7 5 10 0x12b8eb9c40b74102a53f8dd2353f231424dca8d3c6e89b1367f91c7d02791354944dc7e6e1ec4de7b1f91bdc1833d95861916a19294f07b409165454f93bd49e860d664f2b8e87d182a5192295027f0f69f9184d5ea23527959ec40a6c41a2e3f05)
(k 8 5 13 0x11732b9c1024f73a133d1f645cad73cbc9589ecac978a19ece62e27a4e6571799b4c5b89ec5c4adcf1322f3340909226e70de45c1482a64e6eb0a18288b29e27c4dcdd0ad320227a9f95c163a14a8b14c9b0656ece44ae7b058f92b25627b1f9cb26264f41c29b2787b4fd7427c7382a273991bdc4194a11b3920b2509e09e8382b044ae0a41536b71a64d4399394d49f058087d9ece21ec2ea3d42c30a17d94d07f39a86560e6a129a513db24da0f26f26c919a71d0be3acd3052b4ca65935a5f171d65093d0284de733db26571311fa98fb1932f19353398f516e9b278929322663a730f62863a7f09939c7e570540843424731a72f212f703d8acfe699431ec204519ebd5f634c1cc29d84de7b95c153f27))
(br 91
(k 8 5 13 0x40b75090dd9e89b409e5131378592923d3e07d36a3c3ea7d261026f13947e6efd0a247d03254dc143c88294c45dba24a9f829ad8639c738b67930e567f1256491e12c1f4da8f49892a4c92cac50891a864a9b9e827d2b939c44c89ec26560fa1e4e21fd3f50cae4a931099b83989e8192a6e0b0306bb28ba14337404a0c9492c4e460ef0514287117496563b87a0712864b2b819e4fe39c3587d176066d478819b4819bd3607d9b850c96126d20a264fe1354f6270936d7c1e612424424fe7782d3ce6eb0dd838a0c9499a82dd8b83f67a812031f3750e202c911e2be849bd0aeb898898718493c37bac8f87192c0e0a8b)
(k 6 5 9 0x8eb4c4f64efb13781a721fdf7050499dc23a8b349ad1a101a7c748ea3e831a6fb82a7c1e49f93a0613f274e48fb25ee13f1744c7b9e502c31374288749909145921cc45ccc40c7a2888b43b9d3ead)))))
(br 81
(br 71
(k 7 5 9 0x30c8b13e18630c054b0518626e26ec344c449285b26ec3889854ad318626ec30772d90709631cdd866152b743888aa35a622f3703b95b4d864acad07135a568d538711ba61296c33b84455a752223f4d2444c28aa9516c9)
(br 148
(k 8 5 13 0x2b4990a56988d0ee9928cc4699057e893b756e11f82add1a569c43be7a7d9052127da6a4260a5d23e77c8ec21df151ded324e91a0e4ae2a22b6349e2f6152826e8b52c156ec120649eda53986246619dc3ae7e3ad0e3f98d6ea108334c5267e4266efb608c118249b4e3a2927718c3ba0c53b4dfa13f276e8550cb1523e3fc0c618fb1fd3277099328992ea2d4249c9393efb56895c5c29e467da4c84a929c94270a2c918d64192b2648ba124ad274d62afb38a7d1a570fd1de3e27d0609f93b0449d827d7d8770ef3b9e5ba27d5a29c53a1c84adc618ef10ec123e7799532771863f50344c24e5f099b86ea9c819de999192f7d98d424bc84bbc3be467db842466b4c93707195c161205f1c55f0713d1c64f0924f157da7d1a73)
(br 155
(br 50
(k 8 5 13 0x8714251495c7666b70a543838b251a1827d11aeb2129b4c888ccc2fbdc99936fd0f74c92f8491f4d9234cdf75d3985f03ca9d371f11a425d630c88c26567f818930a2b76023ed829907d09f17759f6870509553f5ba2424945295828d182448a730d179588ec5dd67d9fe721fc3fbec2229909ecfe23336e88e9e42bcfc8eb0d42b74298c2dc5bbbc529037e9fe7a109a585bb74a19c9fc3ac75ab67f312ba4f4ad75cbe26304c90fea1267111423e83727a8546bd45283fcad922830950bf62e2947d2664f6065d14a81bdc1f5ea6ece4568a56e95426687568ad509ba850c242a06376622845bdae72fd8f8dd14a0bf5f6ec447b85d28aeb278b742c0461a863a8b)
(k 7 5 11 0x1e4509093cadc2f91215b097d8888e32b26c896e8896487584da65ef3909b8fc0c8fccc2b5924c89997899caddf0950877a5f092661fca195936475c2c14698c6e851468144829c6568d60884bed5a9f))
(k 6 5 8 0x4bcef2bc838d61acad9327195a7c46b2425e9b8087904f9f51aaf8387b98e26dd0c9448888651e4bb3d3753222a4445f99911257154fb051afb))))
(br 87
(br 64
(k 8 5 14 0x833ec418833e87d20c41a7e1f5fa3ee2b29458959f4d324e8347c1439ca26487da4e267b832e565b1fa3ed4b5382a2420d4e29c20c919ed4e12d17298a8fd0fd82c940f66f959591b67b130f2b706d1f68b828675bca4e6a11457da6a49d1d838f51eb2710773c762e29cadd3d1f11622ca5d6e2e34d4f2b8a814e152c92742ce72908f959a683a031d1ce136c122e26c3da9e4761a288fa5961091bd4a6caec2a72c30197c54f209e891f629e56183299ec9c49a5644a5315898a5a5e1a6a795c543896d29c53842df6832847d9c4b75d938b6bec8ecae2b292562262629c83938eb73d4e0a1824ae73052560fa38c1c4ad4f1391d15ee8d)
(br 71
(k 8 5 11 0x3ab246d20a69a4c93831c961649e2e88844c8b98d2ea6116c907b93c4c45845cc5927973ab41b64e18c2e9844d61220e266da98dd0c61ecda530ce3690592a2f613a841ca482cac77061958eb8998d6ea11921171745453bd4929a70b5085b14ec9116dd899112274b12522e0e22e26dd7b89ea2c6ec04494b610b92a7a6d05b3d94e1b5165d509860aa503e985a61c5ce22ac91ce272e72ebae26256a74260a226dd20dee1ece10f73d9a65320a888691e6027d3b841bdc2c33d2e9264f4796989ec9d131372b82c2407195c144ada72f8aa223ae26a710620c93a583096dba0f32973c5cda8d)
(k 8 5 12 0x3ec8598c38a4c458fa212491f6c101ab26172f4d9e426c83b753ef705d3e87920e7145c4c648a09f7131ba8b49a2449d3e24e283152ea4dce20a8b5088b1169f073cae2b47182931824bce249c4ae2a93cbd4e790cb608cb0f611d95c55165d508931f6e7049c24b627a7ce3050f21b5421f6c128a7d9c526285160da9322d6f1346860a7c20c710fd939d49e91f419760a0ba37a0d6ea1142a387d22a34ce78e9c52642473cbc1c516933c865b047d99647441c24baa123a3e96d7d81f4934fbee4e3ecabcae127182822d827d08b849f6711cea189a34e729)))
(br 83
(br 69
(br 123
(k 7 5 11 0xc920c69cbc9e57cfe4044ce02dd44513a2a044f911529068f20240433985038f83fce6268886ea5e4f0ca257059799d022851e13d82a066513d9cc444f67247c4d922228ea344ae3a23b2b20a853f37)
(k 8 5 12 0x3f93740c5c9484693f0914a3068b159592912b8aa062f3d1298a838c551b0509edee2e15739a848d10e46b2612256bda943bd3d408608f281528a53d452cad4146d144f93b528f522f2b46ca62b2f24a9ba3e22ed312b4690e4de8a257458ab9e7a26e4789ecde3e8a8a3a6e469fc4de7b5fa2b9e264e4a78a547c544e66e4dd1540852cdd1f1382bac53c77b4cfb408475429f0ad3f5923d5431f9b8fb1117394f444afc5e8a811ce2dee78ba3ca894230460d163a2844f91f6f8489c8e69f15a8f08d4f8c98fa1e23379e87a8505eb15408648a152c551ed3040a1c9e47447c5676e715afb97ccc26ea53294d4dd1a29e8d1259b9378ba95a622e9f22e495179ba95ba0fed311e22b9c23c7f8b8dd8fcdcf249451e532b193372524a506304296a62864acb9bc7e0b03))
(br 105
(br 66
(k 7 5 10 0x738a23ec84cad829f2224fa3c4c51a618cb0a2060cf612f7959097d9cd3f3708eb043ed0f119e84cc744fcadee27695b047da571797901266439ef1101fd1d43a64d717a984fbdc4748e9667a26def1129e978a1223451831d9ec5e6e81)
(k 8 5 12 0x2648321c10ea536ca427c654384adee7d1f69f4c9cc328653e88ea0c889f4e645d0520a6d52a04318e622b231d7174088108195a3c1766e0df032071740a643092b4788b96195c5452c0d028d0eb8b8639b923284e622b231d71740a1e7a11a3f4e61b51e08db0c55032b115a7c8e0a13f37073af89f9bc8c9b91da7cadee7f08d2965214b310ef3054a2628d2bca44062a50a3cda2468d1de3ec93978425969940e6e6512606593e132f13d95bbd32733187da4e24e81a967b17137b48691cede40c7e9ea24d832b35880d15d640452b05371d11e23d8627afd529011eb6146c550279))
(br 63
(k 8 5 11 0x8aa12fb37426e8f369450693dc5d027912b50830d031728aef2b5f71309b2366e3993b4ad1e14db09832b0a560a6d023f5290daa10bda946d60a053f0513719dba4dc9ddfdce26c5ba3c8e94f919637389b45e6e813c95111e23cf22467b06d9bb2e12a11474ed43b08ce2471f1965664737a8a060b0326e284e628460c1441cdc9ba3d4a2944a67ac127a8a9e5ce0f2a12261638a937819e4c19eb9c608c148c26d8327278f55460613d60ce43cc56570540bac2943ae4e95880b763e10b1f49ebe81a982051ac910280b768a47c8330c4d8794191ea514247c2663f039ea5663028b7536376569f10331903a78476a647e06cb3ae7a32e561fa9923add4da066ef7)
(k 7 5 13 0xc64f418eb439b48f841c7e0a285d72904c899a7a6c6d11f4c99e0a1038e9e41b51d37c15d623a9913e26e3e3f51d4ccddee811d62723d432e6ef749e7a4adfa5d829457d8935684ace29f1066d10e368fb4fcdd4273256445ba44c89d15f623473a3ca8a4673a6e798185093d73cdc23b375091d2833d27ac173a05d60db3d3ac4fcac8310620d1a13e81a2c8c09ba4887a8c063a4dd014fb75ee85))))
(br 86
(k 8 5 12 0x1d63fa14498227113ea4cfe1fc88a26e745adc438425927d93d0a3dc889f64f458eb206222a536cf452bdcfe9b0de1927f7592f32446bdc7f4d843a264db24898f21d6439fe12a15b909256f724e11a213594cd36f795a8493bed3e7309b21221d4226e83cf5f69f39827dc250cf426c4d9e67a89c9cfe13621d3e7310322b4b44d6e16f152bb9c27e2a27ca089f2f99bed172909f4d86d3f87bc0ca511d7ba7d161327f07f4d9e40b73ccf6064951127e668b73850bac3c9fc9293f8991388a2c425d63f87945a6d928f)
(br 91
(br 69
(k 8 5 12 0x4cca2c55070714de3a2054a494296670708f4dc567a790654e66e4691523d4b13115223331119b91f3f08199c7e7ac910e4444c894d2c9e42a062e51495cdc9591e4ae6ea58990723b173bc20616a506f0e69f9b9258391d29430a3c8ea062e263173ccf666dd13e528859749fa964a40c8acfcc10811c656426069f07141c9e4fc8d7591d4f4c111a7181a6485a2a44c8fc0ea244d82a59481ac4d8ca4d759ba7ea642071fae93f4ac8f92a9413c44d4aeb2dab9a4b0340821cd65d0b24fc81c7ccaa560cf427f132bb1d75860a950981a366f05)
(k 8 5 12 0x811364c89b409e44cc4c408815084ca6c4db9c4266ea19ec0c455099e889b9d320e68f0f24d821cfd0f3750bac42d0647cee24d4248c47e6f054d873a344ac46c243f536999bc153e20c419179bcf441824d3f374690b1ea11a7384cdd330581850a4c4de0a10ea110224f2ba7c14de9b75b042054a20d42284f239c790a2811824c48161a9441d052891a40a7cd607950889b9e8a284999ba4e564dc4dd42cb1ce4088120d4a11e4b20c40b2d434b0a57aa6e1299f87984a84b0a64c3958810f227a6d84a8447e523d49ec266e9965c160612b89b9c4ae6e3c86f0f2773e92946c14a52263c887114ca22e3c9b50226e6d1948993d1e606816589927a1de9e2149e9b66f0939a85d67f))
(k 8 5 12 0x7b9bc6e832e0705508818611ef4b9f97c7b88884d33bdcc20bb1f446066f9b88fbdc3786f3c9eed30de1b4f289b9c8889bcf4659bcf289b7502223030da32b4c218aa0c2559bb748a8618bb244ad928ac4c42d4280c151e8b1176988291d7ba2c4ae065d9b881a6f111924dd2b6998480c1445a6f13478f7226e73ec405367909b3c92789b75027f20e3ee5e3f447d968b24efb82848c82c7c9e87087134da3ec8fc15166f1f647d167f9b875ccc2786b3dcde445153fb4c7e91f4543acde5945c14378fefb08a8fefbb79ee23e81cdc3fa2afb82a7d02c1))))))))
(br 86
(br 85
(br 100
(br 69
(k 7 5 11 0x908a0cd6273f2622db2188a26b711323def0b0899948985584a15424243ca949fc4c8fbde22fd085bad338bbd444c3cc2d2e1cc399e444d0ab77585b9e4a129e90c2c1e56f11999091110a24f3a90a479fc944962e45d4628d0b10b92c5e964d442e5af510b4c52e425312795f9bc965e445ee1099abf452ce725899c48892590911858a3444e315)
(k 8 5 11 0x2c43b9e426c713c84f08f859e62e1dc4f1628f84bac36a221433d84bdc3f62614f139a85892677929d625b0b212fd7ba7484817d27092264cc9efb099bed12524892f9c64e1c4938739a933958a192c25faa30b152d2f389334e8a510b7a94a7712ba4accf24543bc2c39c9c3f4f503cace172d20d043c90a26ca21e4e23f4db333791313d888714b62a6d5393f162445960b192cbc3c9bce3331eab327e52d961113a9ea5939bbc554ea2233538838cae2a25e717a9b61297))
(k 8 5 12 0x27a91a229f0de1e4ee0e2286714fbd44d9224b5c32584848c962b2f1253c92d0fd37a7e2b1f0ef1de6f8a83c9c32f3be134b0969ec86444fd3c846a2647643114c921495130933692999c55f63f48ecd45046f1508abee674307b4c923243354948a4c5113acb40be6d438d69384cfc24a9785899424448e23f26a87132969dc9293f9acbc9e2644cb742664f132b34bc463e12f2b26f1126e999118fbf44cd4fa9c2c25b0b97871429dcdef7))
(br 100
(br 78
(k 7 5 12 0x85cc434889d9662850a726e421f63eca26b8581ccaa8b09350e9693bee273510a28c81c7c0aa8ba08a184c4e6afd0b1859330fab149890c0c918918e4caa316e2a8ef1b9744b8a345c1ccfa8bd7e4e0fb3f818939f449c2e66b1055298af7d8730f65d07384a8d4225c4b8af270fb0305d4b9ec93a8d63533b82f9548188551a84858552262bf13399f6424b485ccc42e6737989451725)
(br 71
(k 8 5 12 0xfb4cd2727e28e4ea0c4c9994393c45170a54fe56227359391342542fd262146a18489394f318bbd43a8424ea739096212f092223eabc7a22c28d625d0fa7e96e733cc944252512548696fb57829d5e3ec943e9d52e24a4f07db2a5c49612854d8fb18c31cc48393188a4e9b07d5786f4dbf437a2ef509b938899d55e12eeb3b83ec9ceb0eb2d0eaaf31c94e611746a4ea75192d3f4a71ee26333888a552d218bb748889b7d85bc845bc5e9618c3cadce609b2232b8484dc8616754b87528c1e4a2b742c945b8b7428a5addba4fc5bd2dfb1345d4c4983c92199a6ce622e1ce12eb22249d099288d1132753a8c9f853a67119687584a5c7d90b9987d9f851a847aac61285319170f7288fe933688ba8c5185bc244295e4aeb292429114d8428db1145d4a44d492156f3f0b722e8893dcf332223fbdd1737)
(k 8 5 13 0x59428321819ee24efb518f723e296430345cd444eaa1ef099e824dee8510e29dee7f212a329681a2e6afd04249e9b24dd626c42526631262c53622e937595c59890c0d375f3f821d4e791177dcfc939fa42a470908784acd464fc9fad7090a390a134b0a228d42af9112dc6f2176599a14ae8aec7e8699837a6ca10df09af9214ce970345c940f29b9390b136fd0f53ccad2e24b0945c84a2f3d12e155ba2132b2bc8429d3614e4bac440c76425d645df6a33fd7c1e64eef0b124b219382c5ea1f438a164b2784a1637626cf3189a9654d5fa1543de127f26a3fade56931277a9033fa9c778509d4f58481fdeecb1acf553a5cda26c5f0654687bd3dfa5b9034d9bc12f2542d1799bbd1673)))
(br 101
(br 148
(k 8 5 13 0x21d4291122f707d24b37508a5b75ee7f06f52a2a29452d2dba455f68b084d0e2a4cc33e134b9287d9c248a941acf6991224ce2a6e9434f65acf07184848c24d60d2dd7ba4cee1fb092472524c3748fcb4e277a6566424469df1d1de5087dc5582a512f96b8516971f64d490b749e2467d897c4d1b1509e5b8ef16edd0f53226a44d6f1546d2d5e4d413245b76274b7b95c52e923dd533b838a0e9945899c941fe4a63077c249a9564a8b2963188f8aae145cb54222e498f74b52e770e283a6645e5a52d6e8b6e822e6e1c32597c251506f4d696af08724e4a1152eb3cef2bcee3bd3541c4960ee145ccdf673)
(k 8 5 13 0x43a844386f42837a15baf706f50829c9e871ee6f215bb03093849131628514edd7b816eb192a8492b76067f0b799852bde260e2b7a59f64750a08b9bd4b250de0998fa1c489bd4add81a2c8f84cd4b3d47e5a4b40da914ccd43ca42a56e94b10990cfc9aa22439b43dcda42c1bd4222cea26b3f49c25de9906f1b6422c26d8592113677cb622a513d0da991fa4d5239fa1e12e1928f75744967e264929b66711132038a64db559986d9ec263a9704d696444eacf24d2e0b1818244de9b06f1fe56937bb7458824ab1959fd2621440d627f5ba848892d24c49c94958819fcde555de99099328ea2649177b3e121fc4ae6b13122cf7ba5cda47c849fc4be132504d9bc7f92858a9dbb033188891177a5c222977791a1117b95d366f12137add1673))
(br 96
(k 8 5 14 0x45c5292f1f11f9ab9c25ca5839cf1d16627d165892333ce62952f1273dc8e8629cb314a14e9f39c8e56504538931cd5f238992156c57c4c4b936ef0fe0a74dd0c67926734b899bbd3f5198ca1923998b10ff432ba7c44d2652a2c53e86295130b1a7ccddf557dc5423ee79a81fd0ae78e92d13f210389752651a84838cfa5883c85f648d1fb0a5dea9d049b9e2e888a122639e2265aa9092134913d88a3ee72124fa866a25c50a6c1168773a8d4a084a866a9d2564f89b22c1fb554f9d52e2342a97517509ce3a22c518daa11624851d4f8fb45a5c4d89f8492724f0b968a322f2d2868bc85f64847da4f41509cdeb37)
(k 8 5 14 0x45424f258992d2a64addf25849298aa8c538970774b8a76e9f68f3d87d0fa4966e631ce257259bbbd4609fa5e2a7703ea6e4a44cee9d093c9410e6592c25360f3095942572584a8cb2a3c7331cdc975903bbde4a092cae4f0996909455f60ba47a5d4e1cf25454494ba4266e22b2d4798d4649c0fee79393712b96bdd2f2541c4cdf694c553618d15266fb39d1c8a9337d83c955ba1256e9fc0da96c9dba7310e3989298c7596a5c4ac7592927739276ea8e6f11027613377587f0fe89cdd2610a6d2bc1cd5e936eadc2c46f4d8792c5422849392773c2546226991268983fa4c3fc2e4aa17b8f51df1513557b9c4c89993b74929ee284739f54622b2d24add3f996523dc7bc241bc496972784c7424e4a1def51073e8b13fc964f2d23e4263a424af03d9762642547271630392b9c81838a16f709f034c92537b753ab3)))))
(br 110
(br 88
(br 105
(k 8 5 13 0x2047352c8b9321dc8120f2f4d93c99892a1e0a5f10340a7c53873256a72acbe0eaab4fa444691711a1de2f1155899137594444dc84e6af16f3192106381d14fb4092513f0b0fb3a84dc0c909ce4b119b92148c496564e67f070999593f0b949fc20440a8c27672870ee41a5c25e721f546102972e97e7e1f4959b42944cbed4f172570b2168b94545c4ece67f2113a9fa622044da765627495a9c4464a40a6e6f033fb0c0ff2b9f84fb2d2b5388593f49a6e7d27e6515e8581acf23fa0539a5a962e1271713e27e6e730e620f5b13e20f39ac93c2bcf2733ea764a0da18d267f07f32ca426e933e87d2a8ca20f25579cc368770ef2b0ef0713f0b3ea765a12657546650be4f89f51a041ac35c5c4fc2cfa9d9990720c41c359c64a4e60a20a774684f96d032b07d1329d4fc2e4eb7)
(br 129
(br 101
(k 7 5 10 0x11f0794f89f93d3604da7e6f2588a0429d9e73053e6f0b92a3c3193f52c4fd3646d150220d3110620d458ecfd1e105a8c8c36836a6ca8bd4fb21136414ea15ccb79082d46474f13e4fcda2b369858f5a1c966e7f)
(k 8 5 12 0x102274713ea6c4fe4a42e6e4ec7c889378b86d1ee732054e04dd4e868114340840a6e6f6309b40cfc8390251a764a7f09d102974d92b0879bc2e3e2a27d08e9968a8112152d2ba8911858a52226d2053737039e426d4d819ebea559a74fe52d370a32047b9dc9c4b8510aa650ca9125cc61e43fd3d029b0972764a29f4b98839d466f0b47b0c3191a47427def253e828deb2127f2508313f0b928a790d15022434523a4868b3123a30c27ce33b90bd4156761ee8612e19506f785c951e26498c7c7a8959fd39a387340c841027b38825c7fafcac4796f959ee4e2cc48a0ca2a621ec71ac9348f85c953acf))
(br 147
(br 97
(k 8 5 13 0x1472522ae5a2e883c96731f04d9e4c69493a274670ca85d1502cf13f4d8ba21665216672172d3b8fb0ef0b2044de7e42e5a65165ae907969d4c68f025ac4cad9e970f729328750654d9077d9f51e24acf1568f04725313a2833a845b13e4a7d408ab4f54725255c7c445361555644d077da3ceea315685a0a20ca767896bec42c4b616fb329dd1e732264fc3a8973289b3ecaa4465a8f1664fe564ae17379289126c1dcfa8f0770733e9b532b78283b9368f10ba89cc8b841a5e2644c9b29e83859968a1749b12e6303d4e507290ca9e84bc2d1d3ba3c8ea522a6b1c95112c647bd92513f92c5d11a7a054a139193613ec143d89b2586b5bc94810f69594b8ba0a27265136570d659af8a541acd3a7f)
(br 103
(k 8 5 12 0x4ac8894585a0c95833a05065087b0f7409951e23c4095e9f06d40a5c13f0b4186d20c578da973da74a7252161112d9fd6627c95abcf64447ac2c88a8e660811cd469114620ce69f05b51a3c959132d8b38584f9ccf69d929f48890b13792c453e42c4a68a2de4a88a8d669926e4ae0aa71ea1b54e50e3a2645b851a048f252664c8af25a3f95f6b92a0e0e4dc989317accc9907f205ee26e7313e8f968ac9b4b311e1cc4fac9f53b2585836cdc50ca1cfd2d9bc96229b)
(k 8 5 11 0x46a8c4ad4e25ca33b8fb9b9cc5354e12f61516421469125e4a810831f43e9f6773d96e145469d111538814ecb6858a77d933222a70639296c274a2fb51863184a79f43bbec7da22a73da3ca183fcde72286fb0a1ce64b479087d91ea303e903254eccc1f53a485027f838b1d3c7d92d3888118e4a7385857e7f254b44b64b3788a6c5387320a6d26ca31450f628ccb2598a750629c494eab348845e8b210912a91f9f94f4ec950228c53c888c4f7ae90b969d51eab)))
(br 123
(k 7 5 10 0x11f41d1320e9b24a0be47d1424cca738592589a448f9298395d8591312b1b527054c94e22743055a289b53ebb0b929fc8589d28685cccfa4ad4ec904da5e1628a8147485cccfa2262ce165d4c89dc1c89d0c4b839a74fa1069f0734fa4441a5cba20e830b63fa6c3f8834f9cc489845152226c32d14a69740c2e4acf)
(br 153
(k 7 5 9 0x19e9b121a5a735104b5928f1399bb3d360fa52cdd6f1124a26d3a479214e4485ea26cea73a8824dde5b2ac514c9398a55bb2e2e4ecaf848d7df67724226cea64aae22af13a9095794839a053606d1d53737889430912942053a5392c2c3a94b116484851e9b047a9537110651debe5452b67c2d8697)
(k 8 5 12 0x1392dca720a889394dbec9f94ecf256444e62269d5b9110fa4ece536c307b58c9d28b3f92826e573f1061b4839fbeca767895895a27433fa174b20e11f133f87f23cba1c4829b43693b439ccfd86970c69589cc95171f68ba3c3688f3aaadde24b170fb2b5b8399f67520e1cd3f3b9f5360ea7309b7da759e2ac14b175ba3c11f253ea6d96af094ce4c94d93914ba2c956e3ecb719e5bcfe2226cc91f64accf15641d1f439fc4420cba2cd922cc7761c2d2e26491bed1112e918cf4e8c99f84fceaab88a6ca594b4c8a2a764a889454ac2951ecb8badd5f2d))))))
(br 78
(br 91
(br 147
(k 8 5 14 0x9f2beb306d4dabc14f2b3792b2aceed309b858a74088f1a67d3b93e30c3b8b7b4cbe5724a619b41c4fa13e51a0a66567308985853aac34d32a0c2e0230d012649297ce20fb0b27e29cdaab21650d9e9b408b324aa08b3a38c383cac14d3e47844a7da659c2c14b1757aac4a59e1b55e9b9088f256b322eab8993c598732cc3e9665b9588f0da890659bacc299cc3b85b4fb4e16494414cf409cd36792562052b9e844a05322649594481369310893fa044f66e8387d20a7995a7ce6052a067aab4fc505324960a4044c9b6168f699ac4dd252ac91a6c9ea8230ca790cae0a2421ae4a7d0ee2dcac3ba469b8392b2ae26a3)
(k 8 5 14 0x28d2515e7304cd3e6e52c7d2864b0b10e214d34088750c5c448fa2250233cef0fa2250a9ccfd4611744aad5f1326283a0226cf241d01142919258587d4c4a18bb4d0e14a266462864b0751cb443895d04289f69644d2b41c9e2a654e737b2ae89cad5f0b7074282bf5b8f92327eb095ca0a4a205377ad7e57051864942ae8a91a1473af8cf1173f2bc4c4fa7222e97075193545c95869069a59ccef2509392b3d5e4dd2321623e0e1253ea962f7b12b45ebe23d3f14a81838a3cad0b15f1708bcfcd62b33f45c1c9f4b12995a0e0a51c68a4f64b4b8bce44ac3cc5d5e11e6b0d679af9cda72120e404818b92327f176989b2468b84b2851712535c2e96d33c8d310b217353985b1bd0a4e5a66b14a29467d0cd3858459a72507296a960e27aa51370b9893e4222c770faa290127a815287d26c8b15ed392c1d4733))
(br 97
(k 8 5 13 0x1054184f38cfc4fd369708985844a062ed3083278833784d93d0247c1be0a894fc9c494929a49f9384164f2b34c36a6e0628439c0c0f76f9584b9ee067f8f96140c1e444c864e7f1022050ad38ba9c16cfe1c44cc7c257058f85385a7c278653c89b0f64d9e4428e2409aebe1bd067f93838b9c1c5162728b0e27f9a8959c4de133270df1f27c140de9f93a3e2bf279084fcd4429bc819e9ac3f8afc9c3ad1e420df2545eca09e7b1bc52cf67fa78409ac3fbd53e7981acc4589e9a49e0f2b33d844ce444a6c9e8899c9327f80881c7c3f8597e9a7170fe4f9e441e4a13f27133038fc1493c4d2227c3ec4c17da6808b27913513303449ad02a52261c4898f9031643fc0447a454a57ccf41c1fd13130fe55871045cde027f44c7d0247c3e87d40a953ea3)
(k 8 5 13 0x29ca1cac9582be832b3794f2712b93c7c09e7b3788b1bc793f92538a3f030de1bc9b93e0a3c84d4509be9e49c9f052627981845d7c830e222e6e750419d5161c53335205ef0b13d15f2b09f4193816657273f47b84fb083f95f2795c94fa2bc9ea57270e2f74cc4c24e420fc39a4e264c419e8389cd41067b7d8733f8a77ec14da0f219e0a9b08d8989b8283b0430108d89a0e91279ec154f6a33b88111f8991f8294f7ba0c928f729e53e4b2741c2c409614193d508a13bbf427a6c24a7ec4c7ec155e44c53c89a574137c2dee0ef2f14ef70812a885a6e4a10c449cdf64f939ec15e0a47dfaa301125541a2ca221c7b947315094112e9b40a1556c9)))
(br 82
(br 97
(br 71
(k 8 5 13 0x539744f20a910c649d2d26696dbc319214dcfc9e42c96821bee7e632ea5c85a5a44e7e10c8594944c2ebec6ba59dc898d6819390b4fc3d63a2460a65819fc3f4a1c8490c1c3ba0e276c97ec4e7e3f507286839079fc866645c2adf426ede6f0a18ec141fcf72181a2c2063a4fc7dcde2212593a460a17499cfc4dca3c1ebe13e7e8b26e9f9fe42d322251c25cf58ecfc90cde063f49087f8ecfe2624235cfc4b92996b4e0e06730a6c26e3a6513f69c1e66474559f60cd37210d70707748831a44d34490720f21544d340cf64ea3)
(br 64
(k 8 5 14 0x1bdfa4fa444490193889339fc112612166618c9b81a2c44512d30d38b95110c8e9841ad36851118eb4c4d9ea23f119ba5e661650108fb2cde3f95134deb5320288cde061365b0b32194e239bc4052e7f1a65450a9f9390126e27cfd94c2c418cb2f90b0ee4316e6b4f84fc9cff17a59e42167e4fc3c91c449fe4f1327e4f89b27d0a217332144d9130312b5b89a98e071f16e45d0a216229f016d96b719cc209e9b42cfd160be7932c65c7c65cfc1e47269a7d2e29c9b09724e9b3d91c3b9013584ae4f372090a9f12740d173586b88a24ff211453e8fd22c898f92710130a4e81a24fe0772c9f53ea3)
(k 7 5 10 0x89a2e7e8a5d3cc33112217d46136794b81067a91048cf64e81a24fe20640d367f5984fe2234e2f3d11d3fd2c1f4be544df33088a24699f4be17448c14de154a8951bbd7cff0345cdc4fd1f28cee22623c7c44b4c8288590c2d16ab)))
(br 91
(k 8 5 12 0x20e2666e6b1352783593e2e13dfa810fd3284f90830c86268f0226731114e8f23a445013f4c24050a8122245c9bc4502799e84e623370de2bb5927837c050a810612e89ea049e8f90ccc4e6662b65593ca5c4d1eaf11249cf2224fe4848b984a5a565766627a90984ff3745837a25562666598c8882ea96619084c68f2185a2d1e28b3d1174f865d4e235d22e444a5c5e56fd0aec44c21bcae93e4211f114284466e90a9c833c8959ac9f51ccc418d627d4641c53c151142c9d02d3)
(k 8 5 12 0x1bc8bbf44f88722caa0de8b32cdc1570b97845a0afd8fbdc7b8897e88b9177a98c468917e9dd1eaf2729e8ef4f6422a2379fc518633fa447ba06484de8baf8494f61ed13130fb234f6770f641c7d13d41e7727929079984f8b98c8984f8b8fe8b4791729693c4c53a5cb313185877a3c779177ea255e2bc889649383d99caf909841ee6f0d32f8592d24f2188ccd2e2248fbf54677042a26422172510b177e917089889428508742bbc184857bc2c8e3dcef14f3dd2c45c6f390ef438449849e852aa2d56c9)))
(br 100
(k 8 5 14 0x14649e2e28e06654143f91f7ba4e40d3611675518cb28c91a569285f1fe6f0303f9ed37b1905a8c9c29e6af740acc7d9133d492c14fa0ae318a72557422e2e89e64eaaf09b3a8835190b9988328d0593867186755992d085c4c33c15861d6669722e82abcda28c828a5a24ea28ccafd11e3accd1614f1f08b7ec4c4d49aa04de45c2deeab0a310a216428b11625cfaf75987f28c3fcfd6e0851fe06484a34d8854588b12e7d7bacc51adc26c51cb56e739b9050feb70f53d91345cf52663f4ba5309b90bec1b5f63d4ce32e2f613aabd1e0fd3dc33904eeaf0c208f3b9c64e18713205faa32622bc7ea2e6a1fa8b1fa1c5f6af829332bc217339aa2dee6d1de47c40cfc8b51905226fd42dee8555a844d8fe11740a9d1647ca722289a2d46044a4cab13131899139a8cb24f317aa3d5e8d)
(k 8 5 12 0x1352641ea7c4b4c67320a38a3c1134c8fd37bdc29690cace70536aac1168512111622e433742bdd030ce29cfa494fe1fcf724aaccdd0b274081d4c2f71fa08b0ff3742b3dee24a217593ca7e068110aab65acc2420f29b92a6b030794bc9d0240c45e4a1ce0b2710594bf44ae3a4ac40a162ed3539052cc1132747d02a307ea2e0a6d1461fa69a1ca34092737a1556c30794796649c266261f64a4e4a0c860acb5788112716c2d844b3e4f3f409f54642c23cf213e793ec942532b83a16f569905217631fc33d36186819b956a310b47840c5c43c2e6e55b4d0ab7)))))
(br 122
(br 78
(br 97
(k 8 5 14 0x4947142c1627f95cdc424fb4766e16ea12ae3e26a84cac47c5e96a30817d8cf508a145896a0a9b212b14bcfc2c60e4490b708e21b440536205c285cdd4214fb4c2d17071909468bc7d57332821e4de29cbe1e4da4594b4745b95327c9ed463b3f09f3993d3f89e9fc9b1c4a7a7ea12d84fb04449c43f99f4f13645d4c55d433d03f936a7aed04de4ac9b26a714bc7c508a111f0ff3553d76a61368f47e7a2dcc128d3e47d5328d173782c0c21d6e414349f4a54587d2ac55cc49b9053e957011567110ea10a59b94222e9f2985871286438389433f50d17070813e94e11f3d958810e222d0eb79fc0e3a40c9b882e06564b847ade0614b030f26f409034fd7cad94709e8128e9783cfe42d3)
(br 96
(br 105
(k 7 5 9 0x53d2f0710e24fd154e273010e34583c8c4ac4cc1c83ade7e0a3a0d1696c1c133433ed0653c154b21266294529f499518a520438cad4e4b4a15b93315b4065a7d284a7899cf6be0e30595a9ede22c53a7e6f1d)
(k 8 5 13 0x8fa2c268e2812942691d7589980acc4287b52827acc8126c95951759fc9a33c9f38a9c294fe1fe961354fc8dd61673523e9b14e7181826e9b28e470913e9a94a8b9f81672d4f5624dd3f091010fe9f26a64408714f89bc0a9e4e8316d4f832a0c9f3f87f03bc9cfe9b5281c53e22f2110652828a0d3f053fc9d4e2473f264a505f1fe7e4cc408fe4dce3274fa0d46fb1161de8b51887166519272146e0ee939f9756ea116624258cae1249e161c238a2c2960e70a6efe162b5ace962133fa2842e128316629656a71168088153a6c958b5cad4e718284167b6b137330b1838a782a942c5373f2121fd66389de1fd4f459184f89b90a0c40882c8506b125649e12a77d838c2413d3efb1029b1f640cfb043a2ccb334da940e25d0e30540a9e6e97))
(br 103
(k 8 5 11 0x8728c518a393a17370677587d2d843a05362044096c2064f3749849ce737136a70e653a2d1a494928b1c955e49dd69b2962166e8b37c143c8ba10b9292f51d2c4954595a8e26b511432eade3f030a7ce6164ad4b0b26f13420546102af378a5c2d076b9294f2782acc20d4f08392c2d024944c8469749f84a5e5a4fd371029707b40a0c9092713f37389270814da5e4a1cc25e4aaf033c95028329c2453e5229f294f8b74291d12752c4fcfd0283929f60a25c4bd1ca5a6620c4ba864a1fc414e69b90a05f6b1)
(k 8 5 13 0x9fcdc539252ae7b272024e475cfc1aeb7453e896d3d4e28a9147453a532195824e3b4f038a04fa27c499dd3255c04b08a5d84fb2529e2781c4bb4f4f92195a9e4f0515f2822833f9294f05959052572145c0c121add044895390942484db25958992a6144539fc944c92192cac80881247014ca242df2b3f927a791d4042c27136c967e7d3590525a4b67f010e3210d6be81aca34120a244ca21c6b28cfcfb2545c1c047a64a09f69f019380ce9e59296a0a076714780a821c6c27d9281f4da282529f48fa3c950f0b))))
(br 70
(br 88
(k 8 5 14 0x10b29ca28afd164e1f7270c673a6c5c1ed17a6a6e1d63bd2ba58a19bc5e7a4c4578a3296af2f9c523a2c241f55e12e713b83bc24ba8ef1747cb44ae12149afa8c3894653d5e838b8979c54f150c99988aa3c0714dcde124ce2a731092671547893a8c9714641ccc25d1ea79685364f099b8977d974c625c40d06b72064ba3c8a8c99982eca506733b8a70a7828557dca44b94226e2ad344f60a6793c24a4857943a5ca5f71540b3c5391e23c47c5c8e9238ba05d60c72345453c0cfe4cc31c5c4b60a4163a4cd1d4b62f4b1322662e3191d1931723a81999cc7d8fb38891c5cc61f68f1deab2cc555ecb)
(k 8 5 12 0x408c212e493c81f4c6612e8a69e43198409345d2c2b91545cbcf27114e4567e0f69b3c84185d448e3151064f5131751822e5e5187993c26a6811f629cf61de161ce2e8a8710c33d14b96d4d0b0712247349c5c80c54f221317283152023894e6351a3d92af11622a816988aa2c91a9d920c936c5c50c0c509224550936b4c489564fd928b2122652219317368a50e6a1818a1244849b5a6122a545d2d0e404309d68b11620455c8da6a70852bd362bc85c0d06a18284266e2127f69a04a522e48d1f22e8f88090717a28dc49d238487f20c35a262f3f40b2546b7))
(br 82
(br 85
(k 7 5 12 0x34e4f0515e205a634c49602c997c545796f1708fb0c8fade42246b793861ccd1f1f65bc9e1610f0b26691d0c64cbe2a4c4c332c57bbcb78b82de4f0516e3265f150c95796f179e9b44155e6192724f21139408c350c55a71d0519a737186578e14b9dcb30af25cef391e8b30893babc1a461a64ee9721629e44b4d868b2690b5bc9cb240f29b4b88b69b0c2c88b69adcdb2d)
(br 71
(k 8 5 11 0x20a851a642c97216d39684964228f2195b4d0b82abc3e83ec2e4e28e2e49c5087d93c2c20d4717a9849e63174542be4a7d07fa58831973731cb562c909bc0d165792d454858a142a1c758a9c96564ad155788acfd2d45c8453a4a24e6d4b69e42c85c9ec30569adc26e66090cde0705a8822f3d99b241436f0ff4f81c151640c4559222d422c49bccd2e9b116b72424199241494c55f67f9f86489b508a199a2c83a7e26c8b266639ba5c31845cfe3d6489a8b1203333298d2ea396810a3d81c75154144ce0e8aa8c51c50cdebe22ca3a5c41aa305143159fc85a6c3)
(br 64
(k 8 5 12 0x10b12eb107d60c8c0da8b41893d854e1d693a6c93a9c26e3a599b86095f3d25f1d12b27c2c5372f758b757c84948b718222d6e9f9bc0d970510b5783f95f2113d9c851c5e43376088acfca361bec3c91d28f21828135039e86f2ba659ad033ec8453e0620c99a6cb31d217376093745491a2a41c50cde424151522a832867a6d1273594210b274dd4f1d20608b9f9ae3a42e6e7d5b89b93e0bf3f83c851527e1be0e53c50d2e529bc7586d3)
(k 8 5 12 0x7f08ba7a9c9288aa2e9e8313f41485a456e58b2c369f6297312849fcf5a62c429d2e45a865ac31925b90b45d8247449883609f45199634d6e42c3f8993ec0d861d7051463fc5c1fca38b9f5835d0d35b880a8c3f8a19fa5d863ed0b45d832d3187f34c0ff05378a3c8c8fc0cd34cd0e9b041b060a0ff0b69adc698831e52e26cfec33689b3ed0313681a1699885ce4df1f1de53c5c8f93245d0b9987f13d819e48fc14da42c6991f42e0a6120a9796b0c8191f23f3d3790b69add1737))))
(br 62
(br 88
(k 8 5 12 0x1371f30c90a46287237592357b2c8f881246cb5789f33dd627c9189fa89fc1c65216f3f92b3e061cc8f0c6b713da692938827d473f2be4a8193a0c819030bb2d948329fc4250a42502a39b8206b71ce6e47cee33d02a361a843f87f0cb2725b1711e40b0d4642ccf23c948cb8291550a055efb14526e85938af15e99d345b87750d261c5372315ea294220d1e23d514ce961fe6e93cf61209326d1e26f6329642a9b0939c9c849025666e0fe73a6c0c859261544887b4dd7424e2e2454b85d150214efb42d332967d863418863dd4c858a739a974547abe4a24e9326c4d89326e4e630933fcdc1ce0a2967f3ba3e5ac9)
(k 8 5 14 0x10b49e0729083a8c20cae28c8ece43f9b60705948851264acc6439fc4b64e18c5b40a8e6e42c9593e205039fcdda6b71464cd03206d327e6991f20546b79b84094e9711f5ba8e52c312712f4cb4cc626c635780f26393a654648418e42995b890893974a242527538831866551bec778ef3284f4554e12137a656ed30871acde12b93c254e20c93c254645c90abdf7534092122c8ba06632061ac0f35f90a5e634c92f23acf499cc4d92745df64bda6811093f87f4c81fd0e6350adc21c99318879188ba856e21216eef09e955327f5098ce619e97246d34843d22e33e126540a8e6ec11d64396642484cbc458715249e4268a24ed319e81a6c8fa2d4eb7181828c63aea6b31a61a73fa2951828d31e429d2593c14496161e62f4547abd222cc0cf391ce0aaf24e2040fe7384a5a63102875bcdd42c9))
(br 85
(k 5 5 7 0x7dc1433c5c77ac4424871a66b285926d070a8cd361840b0d631d)
(k 8 5 13 0x2cc10538c75a645df6a71f6b116e49d46c924e5885bc04ef1b5922c5f61d6b769a8434c6d0d343add421de41a8484850d2e2f3d19641c14fb58a3c2cc49d053ed4e73609623ec4554ed30b71664f89f75a9e4705053c9e0ab111259864a0ab329c246d31a679539cd82325625d9ed14849037089f475a620caaa3ad30d361a849aa2c284da1278284dc9e3a79168e18ba7c414438d34ccf4da6523a34d1d5ace281608535d67320632a0c4748ecf54ed31097588951b24408a39f849e1305478909a651cac14e81afbae7a11f5d0e64793e4088314e15ca7a69915c67a732ec14da1fc18e0b2706198c81518a375cfc2667ed38ea856e25cc90834f9044f9092573f92a848481cd069f209033ac84c9d4227ceb3bc2dc39a7d072726cf49f875cfc30e43432e32782c756337))))))
(br 82
(br 80
(br 85
(k 7 5 10 0x1b48510b6181be7ac323eb37e83b85537b0c44dfac942bdc2160a0df0b22a3710e857e89908f37cb48a90a47c89a14c2fd61a2c3f5023f442cf315082613682aa6d85c1444917107253a93d36bf592af1864951d7e9253bd0e25f31126958c345c96163bc8b1865b9e62ad3)
(br 71
(k 7 5 11 0x630637bcdc3be2e6992d7e836863859860a0eb2b20a18d1a11b2b3691722c308d3909b67b618aabc42a2a093a9cc66d22e4951789bf41ecfe226a725b253191322dfb5357b24245d6061829b55e10a8769adc73a6e48873ccc829059e9378e91d41536415fb3f1013b8430fb21c9c42d633331cb52e1ec96cfc1ee7a929b5a634c9ec54859473f67f1310385c1516c3)
(k 8 5 12 0x919074f48fc1516b313d43812b8bcf53f319fda6b725e99a56898b726c8d8284bbec53a1c4d9dc4d9b426e0689a2c14f7324e4bcb63efd9eb0434d2e4151613645bdcde27e8b0be22cdf0310b3f4fa97037bdd16133055552f2d8fb0c30d223f83cb0d2e4f4379fd6626c930671e586971367f3687d32c1371f9e8819bca73693d96b042f90326d0b37b0d160c67f12ecb026e3e794b86997c3dd366f45b0e3a11622cbb5f2061bd16cb0319fda6b714e1fd3644cc616365c0d1744d16c17ecdc1322d9fe5611b37162f72a6972a622cfa2151a0b6cdebb1f9ec0c5995e3bcaf698970af4cb4e521163bda61bdee8525e6f1d10a5b85b578af698f72068b14e69ade6efd6589f34c27da627c99a2c8bcfcd312726602f79bc7469bf58681)))
(br 128
(k 8 5 12 0x26d8226d4b20e4ca3c4da7586970fa2dd3214eb72c84d9fd4f146266428f266a5a4f3714622d6e19440a24fe0f3274da7586e712e4852d49497d155e0f21e64a9761aac29cfe4f69e1f5f63ec51a42c311ac94782267a968893cabc4bb2447cf2c355c540c622e4a8f5792d24e4ba6d5627a852dc8e89947642af08d25f1342d5e8f0a79dd4b5788d11b1f7baad961f649d4e3ec3187dce54e6d91cf44e48fc9d3647d4f2d0b711d53a6e7a1f69b26825df69b13645a9cca9d6093742c22e3e4e84fcde96a309695626d3a978fbdc26ea61bc7f318a9a6c53841d3ea67f07b50cfeb312e418832685bc94fa175129f4e82652e51c7d5654c224ef4b0773f8c69ca5c92a0ea347c9d8705)
(br 68
(k 8 5 14 0x7bcb55eab06545956c31462bc53aad96fd06b409564cc9689f9b94e2975f070d7cd72db6c5dfa48453845a9e428f14629d16ab8a840cfd20d030504cc6f45cad1e41502d32cc7e9391ee7ed860a08abecee5b242d347abc6994b45c454f20fd8a9e6662232d7b9dd5eab6589ca4e52d2741bf47e844e22fd08d3bc551eaf12234e2a2264e4b38bd4428a96cccee4cc429bd17117eaad9226c408a3558274f3210814d6233f9bb9c10b1f48c14518a3698fb0fec922290b4c2ea4361478a3102d355c55873d)
(k 7 5 13 0x27e474359b4fe870d6444fe8b1c222d5518430c16428f08727d629d10208f45c841ad164148547b4d6e215624149702dc1642d30a9c8490adc1dc86fd82a055ecb2a683a5a1076986d1dcfe8593f34d3254caccb483054781a73faaa5a8f88839e3ea31fc0ce9b1ec26dee3face0a9d25a4b5464e9068f58847845672a32c67e6509b51bed02c312d2bd1e30a220613195e8f20657a7562c9))))
(br 78
(br 130
(br 128
(k 8 5 13 0x1027d29e8ea428b0479de4b0b0551d67db0c8c2bc9e1f67e1f447a641f533612ac4955e264ababe9f0b3b93d0e74307d2669f0b4fc9c16eb32684d143838b78ea264fe3f5d23f4f458932469927df621c2156e50cf45b9954ec113d9386545869246d31a68b5384bcdeeb0833bc9c9fb4d5647c348498ff3d25b4f3e9241549a26cfa0f61ed03613bc955e09b93a9c09f25939f496850c9c49e7e7d929dc92a268fa2d6ec90d3858d38ea3e42c83a3ea320ed39094329e4b9593886513e7325cac946719a834cd445a5d371f7b8fb26c1367d348fb2a69b3793c698718faac4d84da5e3e26c3d8aa474a689296224b71763b3d3facc14e4a2ce961a74127b3b282245574b14e29cbb7d3788f1353d15647a266a5ec3e912d3112795ba7e4ec3)
(br 146
(br 80
(k 8 5 13 0x7124c0eb370eb6b7ba148f890cac7fa192b47c52ed74f85c0c24c850ca604fe7ba586f1027b06f2ea4c2065d49954519fe561bc1f4ce7b0ca7f8587f2be1fe6ef71ce3fa8d372712ea18b0cac369ee4e2067d1ee424fe4d83ec9d472b206849ed02b11461d69b2cc599fc51a04368ca2b9389b20e95a6ea3428a347c51cfc9fce606b70e62bcfe0299fce637adcab2c217eb23eabe561fd4e0f69b0ca2ac24849130674dcfcfab729e4b8a7c25023e8fd2e8912aabc328eb428329ce4e204a3196b2ab3b90b45b2429c552dcde29d1e09b37c9c2ecfdee05d38a9d2e05d38a9c4d91eb78192726c3d87b6791d33e9e670f620c4197c1ed9e679abdc53a16474f78fa5d661c4176066f0e227f1f32aad16c3)
(br 56
(k 8 5 12 0x1211390b6575333f3ed848189b93845d2cca174af13c9cc0cde2173940c1961727137848fb4b4192b0de84d2e421f4a5c0c9b22c45c856e257472dd1d12b2d94b1ce9f93c8384fa39ed067d58b3cbdade1bcaccdd6e4fe0e15b9cd4cb2cdd3626c3facd624ec4e6173729e48676d319e5396e4e6b254e130326eb18ca1e4ab25ca6848b72ac84994da0fb4f0b3379d53f270ca3f412d662656e533ed2c9a8265a67d5bcfec2c3)
(k 8 5 12 0x49c9b20d468113e20cce912861ee4e26c49c7b4da0d02b10671a67b205360f2b10ae247612a8ce8157b243da420f35917d28c84de5649392769937211369153962c3242589211925119281bc95d077137477ece46995d94ac427f2783895d7e6f210d3838de9b81bcca912889b1cd03412c89902bc0cf20f264c9c9e14baf90b2c69ba3c9c9ba7e93c0cca49c3c8c990d365613f272421ac9ecae4e6d69ac4278eb257272731305793cb6fd1d66792b29e4f4f64a06c2b7)))
(k 8 5 12 0x27c6f3f44283faceb2c323e257099badc2e8770d345aad920fe26e071f4e427e4e1067f599758614f23156167275066f1f273135ba443f91f8189b3ec8fd4469aad920da3ea9c49cdf090cf8982ae4e81a9e3f51113939038fd056e812262153611f40cdc42c4ca79390921281588499748494f1d1464dc7c4e4a30bb619389375c4d6e01b657275ba9c9c913174a7bf6e29113614e89bf55e4dca75b9f43f83995761059b08b72ea9e562bc0e76195ade2709648b30ac9b66e2cc9789c2449bec3f8830fe7b36a9c819034889b2363a89a2d822ac424ba47d56fd1629b14e11e731371f81adc26cde24f1d09b4bc7e061571f7bacc21e6e23f137ea2d86a1)))
(k 7 5 11 0x47c25b4569adc40891a08858bb2428e6e8f94b1032725e2613764851adc4bb0e270942a8434d6e08b216d39ab0d43310e7598214b285b4d6e32424d46146b769965220ea2bc43a26b7b0b250215642da61e4256a38bb4ec2c33886d081ccd0e29d4620497a127714ea357884a668b0553b88545a8d56c90918b85d8494127e8b4389749e262148151885cb4d37b8ab0f73290ba79bc8fa5b0d4325))
(br 126
(k 8 5 14 0x26c519eeb3111998a334e2eab49447d8652509649131fc85a3ad308728e12425ce1fda6815b90310940b243387d9f851cac51a6e12105b1a6303658a342c51c749e8519fc4fa7a7392c5da6b79b84fda63691642499a1d3e4163e494859460e2a39290b89a3d1f4092b4148b092c9d13a0bdcdec308769adc1b52226651c94288ae20465986833d84b2556a106d19645da68111540abd123dc8f9570511ec915e26e6712b3eabe0a1dd0e0e6538fa8151adc21dde147153990923f059e8aac1426ce69f11d9583fcacca4d88199516a39bb05428d)
(k 8 5 12 0x4751613efb5191d3ec9689e7d9c55e22ca308ea2d6e9b9bc044547f07184a8c51a15021399e8833f8835788fc0d472910a20cfe2133f51cdd6e25b2b14f0314e4cbdc3de3a8525a4f90a26e6781adc3ec4ccf44ae3a8f13eab094a64c6459ce5a10b949f454e7b1d1024748131ac6723ed4b116730c68f2ae2aaf659152068a94339c7428ce615e7389c24848f7439351099aa7c84adcb73d0574982e9951620c9b0959ce133d08fa6c9597419c0ce69f5bcdd82a1))))))))
(br 89
(br 78
(br 130
(br 144
(br 146
(br 92
(k 7 5 11 0x18649d0437893189a42150349ac495a0e55461d050606f348c4a113eb149c9c2e83794cd2284935887b08b8f99e7711649c81c7d065f12658a5c7592e6f1cc2c1bd064fd161cf0320e8b3d88ccd457e5683d658620e29d653e2325d13e3c8de3ad642e89f12f3f299a526106f725c7b8974fa4d62710adcfe568389f0f267c0d264fc279bd16b7)
(br 103
(k 8 5 10 0x1bc4da943f92741cfc204fe4d9349387f3785926c3794ca214c2996c835882c906a340b74859261bcfe2bc5328853589947a865a1683109328ea2dd627f9389c9278c92795d5449caae7818e7155091399fbd42a8fe37927a9c1d0aa10a6a4c73d1e56a589f1273920eb51bec62729b50c14d5f273493710b7ba2c6f20607a5d37b9caf8dd9c89b9b8ca8af29b76aa1ba39739a6b21dc9b2962c68e16a6d9b8dc27e6a26af79bd5485877a5b9c4d87749cf695cfe1271)
(k 8 5 12 0x50d0325f4b1364ae133f25641c7f20e4da5e7e1373f8dd4c585368f95f4f8ab27c4fc2dee14e514241bce24dd644dcd52e2171f4643783dc7ebe9b165af84ddbb03b7cacff272c28196e27c41abd0b1622c5021865d12e813c9fea61fc40e56a9d7c52cab2f3b8b0a5c25ec31f0afa3961a689915658d1c4ae862ac9f53a044fa4eaa16457906dd0af3d90665529543acf28fadcb2a1626a69618930a726a04794f8834dc2dc93329e45368755589fe4ecb)))
(br 140
(k 8 5 13 0x6fa08810e21c503274fa9c759165392f84b9c8f91f4b897c25621daaf0d6eb4f85389f7587b16a83579554a1db5f08b52cbcee26e57a5e7916e3725e207234f8176bf411093ca7d6e374af5754aa723e52ad64ecb25e15641c7e364bc529f5ee4bc3c8733b09f0fa7fafadc8f92f27dee12b29c3b5f3fa964ec32069795e296c33786911f1166f619635506f4f85565e6f4998649d2f84b9ca52a847e6ac316a619ce6925e61ac4e25048b14a425269f256a0c7d6eb92465888b162919e4e2374c346e723754125ef50b5106a7518f484a4622c539465632e0e22e5e4248b14aa39b93e962562d686f708b20e871f123a2961424da48d074781893186dd15ea7186e70fe50527371233f8c31865b9742889bc2562713c8a118648d4e71aa89320d4acb0c36ea6c29d4a14e5138937518a1ad4c3375373fd2e4ecf)
(br 122
(k 7 5 11 0x4fc5a97c269bd1d2c420d461bcaaa9dd69f0ab4253e2655ecb0224f6b56592b53b3c618b58393f2c4c38f8539871f9a88527e458b1659dc57a06cfa18b51bc40676972c429e762a70958b2c6e817502b565b3e4e7f13f06f8dd4d860a19cb759e9b1da61a021fd4e33c2735fa09873f47caf89f53c9dba5594141c29e071f256a594b67c9cdeb7)
(br 128
(k 7 5 11 0x7b96e9908b658388fe49e17074f95622497b2d32b50973e8fe49e0e24ef723693cbd36c304cb2e0e4d82e84b48d324f3047f26eba1064b46c57c9ca3e6f3fc9d867b07f6187b2044b9a45bae6aa1a4816e8a516e7b87f4b94b93b0d12a7)
(br 110
(k 7 5 11 0x679fc3f869539b49789322cbe48cde2c4a296e49b2cfe14aa70fe67bb6c26511661845bdd3967a6c388b7608a5305ee3dc5596e3790b2dcfb413b4ef1f0ed9c8a5b3cc3045b3e7eed1862bc8b67a6c4b9231db5f5159e7fa187691697042ae48b19e6fa094561c0e163ac2d1466784f36961afd2d6e162cb2dc15caf2f9bc5296e1fcb7a0a9c3794a4b8a5296b73fb0e4f2b)
(k 8 5 15 0x19e61cdc2bea630d9e2c4fe19e7119e8153d0c618a1c2467c0d970b06f0de61c0ebe0fe859f937146a710b0967adc61a722c4af19e57c24c3658c32dc5587b67a054f27045b3cc3418b722c5bb0d97070a7658b716ec33e88516e510cb42983410f63ab0eb31f18629e462c68e16309498379634724c51e865069a5593837a4c33c6f428e50909793b0e164fc42526b11094991675116529bd6e57452bdc378b7459dc52a24a3a165364e2248b5bcae3e4ac37a7c41a943ead42d6e241b0d090b5458a722c27c0cf652d8615e4bc8d3e425265890327cc39a8cf30c328c365c7c1754e24cb1a3cae4e7112f49e0e49e5684c2c4fd86ae845b0ebe30c8b8f8c383adec2b9))))))
(br 129
(br 143
(br 160
(k 7 5 10 0x135acb0ca3ac42e93f9aa7c5393f0ee5dac82e99c17e6e853cadc1feb23745da2a3a6f2ba22e6a102556787d51d621ba810816e8495bacb3fcd53e2ba93a6ac30f22ab3cde2d0fe2648a1fc9b4089105b20a04b104f85a668e30d610814fa0c224aa990619fdba544f5448c35085b5c93441cfe6a7b)
(k 8 5 12 0xcb19e4d586a10c33db0432ec68e8b114e81a285c8cb9bd7414f43aa881a2d845a33c67a9cc33d9e43d90a58922a509f9e8cf13e7d408a51029f29aa2c754e4f586fd2b22e438e36c2216cf24ea7266d6099b1cf43d6c227d3713e97accfd456182dcfdb0cfe4a4dc58d1c0cf9acfce32523a216816793f6189ec9562a112e4d4539ed0622d6eb9aeca46187eb75322656224ab71374d4ea32d12c32c43766a993283386b379071b2864f6462652ecb0cb53e3a8b5389f22c9aa644f94e1bafd45b3c4f4fe27a7f9b95b14a5b9b4b6c3488b11356ea642a87d22ce228e9ad3c720fa551163e9c4a794e834084f224decf067a2c4a4e27d2d865265062c73d91b2c1b54a56c899a93d26a8937b0cf751))
(br 140
(br 103
(k 7 5 12 0x1394ac22d239589a9ec4888b8e97416345949c6962d686f70f62aaa0cac338fe1ec7f5ab2ebe1ec3db9e8727082659277e8fd374fe49c45b9ce21fc9e93d172e73d92493bf49c85cc6e7a5d073d364e2c2e79c9c6e24ac349ba2054a7f16271ae81bc51509032516f5c522a5256e79ad3c1c65617cf64587b1fd6a3793908b2ea9c1fedecb0ba2d9095896f739c4da0fecb48d0747)
(k 8 5 12 0x1374f4849099eac458865adca516e590a59bcf58607b2a2aee0e4ec337d7c2949a9376ecf58612bae937374a79eb0cdf4f135b092932eba2bb739e96514e32d299bdcc4991b48d8e4e196830cb8496a5b28265d8c379cf3b25207995a4d72f71ba518919e8831067f4f596174b1cd4499975d5ccdede0e35d0aa6f14ab50a894b37b886b3eb0ebe2a2910a7658b10f69114e61d46e2244539224e582e79a95448c9ea9cf2619fc30ee216d0232cee519355c9c69e9f))
(br 146
(br 103
(k 8 5 13 0xb727e498f641cd45066a2187b0fe5bcfc4d5233f947511461fca39ad04ea42c7b217292ea849f94a27f61918529fd06129529fc4ad293fadebab12462dc3fc8c174fe5bd74538ee2869b352b88584597542f51265b994da1748b0bb0b1ea7b41a44588e70feb51bcb2077859541de7eb70ee2f9fd422dc858a75b8fea13686f12785bd506810f69f86d48e9e4fc6d2c335329850df4f29f351174323645cfcee58484a73651262442ea4d3e6d1619c90b94d745bcf62be7bb0cd65671)
(k 8 5 11 0x25e6e6f0b7588e216ea11c4bf3f16e26add488b716e7f5887b09ba79bd433d12e42c38d74850329369785d7cde2444b897959c53e244aeac457d2258b7484aa2174da5842dadc5dae83499e6a713fc9c2be1b55f93adc57c1f4f3275b902b13f8409fd3d1d2103613ecdc9a87f2162ecdc25cfb614083ea043ea9563274fb2c4241c66ac329456cee49adc528712966a116575b93e7e20cb70751e4ae910935b84996ebab103bce5621dcfdb0825ca6b116f61ae86196a4b907619a9c53eb9))
(br 122
(k 7 5 8 0x20d1b2a28da467f058ade468dd1c116838e93561844b0c91b753630d6f3f1350f69f2a8996e846e9e9f2dd4e0a70f6832aa7c29d025b87d589fd9616a7f282dd256a70cb514a22ed94b0a3a0df35859ed9f27)
(k 8 5 13 0x244fec32ba0c33fdbe6b4129e4f58628d279c8994d6831b0b13f8a313f3d608a79cc8cb786096c6f8d9413066e1bc3c87f37a7c1bd6ecf5391d07f5aa04c165837996b707993b0c949358d87d22c3890bb79ed9628f352dd2753b3c5b8b76191d3791d212b13f8378f67f2125b97c3d91d48cfecb24ea767cf54257c33cca8ec2c49bf46189329d9e475ce23b413cadc57cfd1fa4252645923476e2b79e9648491da194119e9fc8c608631d5bd742d4afa5d3e1d43b8f6214eaa127a91123ae9c59f355c95d19e8126ac313e9919e265826f0cf408cf264de33e6b1b26a295358dce5bb2b1720de19cc13dd044c8418fe5d5acdc739624f9722dc588974fd359616227d265713232d027ba0c264e212b704fb2e4e197095bcdc4f83fa7d4e2dd333d91894a7c4f89f85ae636e9)))))
(br 154
(br 147
(br 128
(k 7 5 9 0x4f447d3ea70834496e9915e1eca7528b529c3ba7b254f853bad6eb90554c8af27ab50d2408ff253d8b7a083da949f2dc44897226aa7113e7f53b2c2d87120d2e2447b07b44a9c9e964fe14a349fdbac3)
(br 146
(k 7 5 11 0xf51644188353ae467837a0cb214e0d259a0b2dba81083538339fd861947b13e77126835ca44ac9592048594eaf08316c7bb0cda7bb090b4dc651460de7b9ca6c3f8f6a794f3281ed6a754db0ea2710674bd9e6184b1060e4f53f95620d867516e811985a88319d0226c8491438a04f6cf518af15f3f10b3db3c20e3e5792e9fd04baa1)
(k 8 5 12 0x990fec34dc1fd82cb1465ae36a71ce1fc9161c4c4c89f1025bc4d830916b8face424ab1866f5bd045058608281538c316e16a9eb2182305962054f2b84884cbc84b9c0bab760d04c39ea8461a820d2890fd44d542947b53841a5d8665b08c1126a13f4678a137ade7a33c4ba7c27d465719f5f0911224f3d95d4f90949abe5627c27d4e618c39fa0c27c3a99caa5bd063eb92721fc832c8af9fc8fa7d820ff394dd2313e7e84acfe9f60c7d4e4ac970e2489130d2cb339fd8632c97d8460bf420adc9ba56a8897619c532dd14f8489f25d321d69f16e996e86f23eb72361a420946aa75a7d4e4e440851a04f6a7678af15f0b29c26506a98994089760c2596f5)))
(br 141
(k 7 5 12 0x12513e48d9e232f761a4427e9f112b75c87bcf427d732528f1948d0444a7e61837a2532253194fb049e8a0a3289246dd0dda89c59e27c992b2f7608f4578c31bacfb78af06ea32929ecde0b67b1be82cfa393b0cf92955132dda08286aa8961c4e7e374f54651397ce448d9e2842325d50c96ea30444bd53206f50b0c378f53a9322ab1927ef54fb050685)
(k 8 5 12 0x25ecb89a47390c33f82257246657374f846612713f65e46420c739ed9f13092a0d3e96c8c3f64a8ccbd46246f5092d1cfe1432b2e24fc642449e5cc94e30957d2c13697133237a82e53e97141449615044bb0e73137e89ec4c2844d9c48116a9b94fb79d45093ec3a8c96133f09f8c89ba5f190fea0c4d964f41bd732b203250ca559374190b29e739968b1942849cbc4fc644f9fc3893eb94bbac8f897c8c4f5871f5084fa644c93967c8c265831f6e88113948b3c4e6c227361619c42163da82856783ab3d86a19292f0cb0923eab10aa51455395584b048fa5ec3071504515224fa58dd2446ea95459cb3e323753914e4cc8c4cac614adda2c7e02f7)))
(br 159
(br 91
(k 8 5 13 0x1ba23b4f929f48e961ae9bac30619b5ba6b18692cec3069614292c74b72b0d647dda849014949bd7c3a933270fa47d25c4827d727d93850c761245ae827e4f1f33c1f63b092c9090aecf40a8c44cbe44e1220e93a7d72eb1ea28e9648eea2532b5063a544c119e30cff39136265821fd87273688523ab913f411eb091ba1dd72ed07a96cfec3b883e9220ce7da0b3d031b19e428ab0ab2b8c389a0e3063a23ae71ce512ac56592268e8ab3132dae9149e8b)
(br 103
(k 8 5 13 0x164812bf2b15e424ce9320c5c858c94da0fb25409ec5aa462831314f32a47250815190b378d87b22cf7a188124a2863a8528221612899ba2d45063b372d62cd864b2b05966f232cc6c2d54244849902a1929ee4e7f08fcf422ccedd141939393bc95223748321502fd27a7a9391394590b3d9b89389ccdcfb1b6e83d926912461ee4e1fc4f0fe5baeac42587591926a12723a5ba28c8550a064a9b16218861923aecae7229695c9c958afcae72595c88da2630c8b3b657396e91d06d8dbb48da2dd222c8e9165308b9c9dc8ea4e9b23a22cba9307b8e922544b11764e2569f1da7b279b4812464d9437b8931874b1272b93d764a71)
(k 8 5 12 0x10924648e4e7aac403bd0ce281749277a9011067483ac8e027f24648dd2715aa7c338da7a8b580881102dd7ea643ad3e122959d6ed0eb76ac49292584a4cb22c491a7c4249f49964494ba27c92909213254fa4cb271938ed23a89a4c474be528972944bbb53e597eae455a364f8ab20c24e1ed438592bdc2c8f714339142852fa2c898ab8f85d9e85cbb6561646d1ca5dfa0d31f1eea54d86e9b425e4a5d03297d1609793d16f73f572ed3886d2263d44b8b136c96a6ed24a7a974fec3)))
(br 147
(br 64
(k 7 5 10 0x6b4f932dd096a5a5c3d53eb527a2249921844c640aa4326bd54e2dc6d265ba6f07b29e533f95e27c494a67f7587f0fe792164fa5cab0fe4b89f55d141ba29cf29f3fcdc8616e7f27c3f93e13e9722c2452ad44b9f4b6cb086258a32967f9b8b573889a4ab539c84a14b6214429e4decf)
(br 54
(k 7 5 9 0x5646ea64929378494e61a443f9560f73916f5d0937b8933f8ad9e33c37a5d86a113e3ad321e4a5a12b73f8a50fe1fe8f090e79283fa84327d678529fd0961ac42f87b2d53e24c9f16f9badc5a8dd618ccfe53c6513eb539c29cdd3f9bc9ec1)
(br 44
(k 7 5 10 0x3fa36c32ac3f8518e27d58957470a22acba0b69f7589f29c4f9f54652c4253e5b3fadc30d22a50fd4f99e16ce719638a5cfa33c4ba7c5595c7e982145431d84a4c498c32e8eb1fd075b89313d0738861a5d4229c5b9fc4267a9341d826f)
(k 8 5 11 0x1dd6e9119e4256e1f56219e6548c642263a48962e91625789112e84a4c0e5826fb38cf2c45a8c137954be27c3aca0d7d2250d62790eb609bd6eb9051add9e6352d06fa0a32ebaf9415789316e74a325d8ea8430d2e3051f2bc8625c6f24a27c9974d6455933470f22c2cf92932933884996c264faa35b81bd5f39119375869116e3758627d6a24cdec10ca3758623b253eac40ea7d58a84fe15e9715e4318228d9e0a348962cf928c3162cf6ea6c748c36e8cf4893710b4150893589fc2d8b1429132649f3e89f0c1429bdd61942da443e8899f66eb10de2d819cdd62a13fadc8b5d))))
(br 141
(k 7 5 11 0x3dc3d96222dda710de5d4c3b88c13685b30cfa7f0ae24aaa96cc1408f49b867d3d13162a5b88cf15e6f40ce461a145c87f528b942bf484857a39290f341a78da33c8ccdc388a2375fa506334fb891d0b67f0b6811e95925b4107f6edc5192ca376e229633379c850cdc22a6f1d1ba67a050ab7)
(k 8 5 12 0x97c74979373fa5c678cb40abc3b9721294087949894a055e7197d0c50adc4959e839253883fa856f2d13e5292fb894f6082042fb053f3705cc66e32f4bbf429d4247dba33e4a272dd4d867b7433cb2b947c2e56325388a14b53915e9712d4bdec528975ca2e16494ab294265baa5b04979253b53e52ae5fa11f55a044e54b92ac414a51a59175306ed2caba790911d4ba4e5e770b53753ec11624fa7227ebab928a425621fc4968e7b122474e28b0f62e85d494fe2c4e23da583dd3ca507b49a8672cf8cbdc23ab74653e304de0f2b13f857d27190deb71627fae83c9dc898b73c9fc4653e37b05021c44fc648cae52e1825cc6474a2613e8ed7633451264f897a7e3a1fc990b69fa187f13e7923a6f5bc250aeb)))))))
(br 154
(br 140
(k 8 5 11 0x1d6dd14b5287776c8451861bd4e708357a964214e51c7c4954b2f75c041c5231071b7684fa0c41a141b8ab42c6c4bd3e3bd2fa5a5cd620c4f8750fe9f5ad2c8551c24658ef33ca3abe77a5c5292567abe96305254dcafa5e8519655a5dd615aed1da858dc4cb791fab82d54b019289b26232d0249522a56e8b53844fb9c33dea32cb919677062eba413493dbaa59086e9295aa7c252b54f86ea2c809c2b552ae4738915282b96cf51ce374f66740b3d470329697897a5d293b91f55840ad420939a9a5e85b754a0375a881a05ba9f608812bea684ba054d9e92f12d89b86d2b508b898e124425d168908f9d52ea1b4bb58649481a041c46e20c9e20c3d941474839281c4f68327d2e26ed0a59edda0ea3dbb5222d420e170340b759ef7)
(br 110
(k 8 5 13 0x11f1fca08832967b2820834b3d9fc9ecf1ee2964b9a4811d6a5c4e430b18657d4a27d32136c32be9ca964226424a8190b3d463ac9785bd422dee146539173dd136587b1963dc4d86915287a8c3489133dd823ade428d0b4f8750f641c9c0ae831ecca53ceac17bcc43de1642cea44d86714c8a355c32d133f946265ef410fe6589f23ecf51c0c618c10ff137ba5d02fd08b44e2e618cb16e49d8739348750eac3139458a33aadc7b88993cee714c897132770b713e7f9387f819ac1fe268fbdc938b51b426e4e26c5ac5e7b0335b0d0301)
(br 128
(k 7 5 11 0x24b55112c3186ab0c34c89b3a861c9c4d9d428d6f3750853c4c8fbdc4d875a0b0d565043852e4951f1828b2ecbc53982a373bf430e5e12f211d630d423842b7094cb04c34bcbe5a3843052f6191bd44fc1fc817bc9e3e49c579c4ef1bc9386765a949f982978a5518c1cbc751245c81a04c115e77a6441859409de142813fc967a1c247c1ee7b03adb0d36b5)
(k 8 5 14 0x2d4c3132738a112e20d3eb95ac0c38542559462ae7a4b4a3778e7142cb928ad0b94bcdc2849bd5ceb26f6b9e89f0b94f8a11c59ea315a60bdeab2b2264b9c21ed8212ec3385432d25620e4e44c95b0eb219f2b408c314661a054232c7f26643255ac245084856aad262a138925262896192124a0f6414291d18640a14e2a167827d6a4b9c4246ad7b92ea10e24bae47b90a136c35592f318492115696bdc9291b0bef750b0c25c9f5aae616ed13e27d821093a84ad871370d5493837a5d2f2e8c17b8939fc40a8d6f3750852ebf130a78fbdc2149388545c4c8fbdd42c355840c250315e496132f2128b9179ea3e08138b3e4aa373bf48587ecbd860c37ecbc67a8c75a42ab2423ad2785a5e5a133213041ed46a107f4b84da5cd6102b751c2646f5))))
(br 144
(br 118
(k 7 5 11 0x2d4679fc0d2cf38c64e10b13f83db3dba126cb8ca143491961a5c5a8b5678a1758ab1ea558e9256f51c2af1ea44e32a35ad2c9e27cc31193d586ab0c38c9195889fa0deaa14283bd272f1ea9f25a466a6c34bc244b82bd4b7b7b8893dd870b)
(br 122
(k 8 5 12 0xb70ef4c84c956cb9387f136c34bca428497968ab11749a8e838c8cb0c13ea0e46b118614a7f1368dcb48dc8e3b011624a4b126d2e4048084cb859697918811432311d6788b4954a7f14a9b296e15ac1c41883a38cb1976514765b84f233d4a33c67c9c678c340c7477a64505163d93e1029faa86956d86e11c24edde8ca956a0fec345c4dd043be76a56e849cb74f9df5507f464b74f852ad5decb09958ac22c4b594b3e4703)
(k 8 5 14 0x40465abc809c2f71d23bd0b4c94a18652c65c34b15a748e93bd32465c2970ef26c26e16e95283a82d956cba6ac55b2509bc8d9e0cf91a156248cb7748b10e1a0827c8355849d44c89370b2d2e10b093dd5626c26d86e71cf17042c8baeb3dcee95288d837c9e0e30c81077a4f3737ab6b250d0791d54305033d0a5c1d235cb844fa464d83f8e2c34094a2bcef20e09f4315f07659c533015ac745a85a9d61630d130fb4d19e1270373861a5c61c0c81b9e9b2558816a393c92b0f75f0cb8b87f5a904d245d0340c2c49d6a16aa1a0e172919e3ac92bdd0a2d69629d25116a309f0cf0b4096249d47b7b2c49ebe33e36c381c645b93909b9ec0d8645c40d36c3acc054add)))
(br 129
(br 142
(k 8 5 14 0x22cb91867781fd63435b8f54089590222cbb6faf96c3f89367d2c33e966f10233d6233d29a58cf102a37e8b1116cb08b9446d7eae54a831721833d3dd3e4f4f7618b930d62970b9528b94b8849eb1b50c8c2e54a3f470987010b730d4b3d3c90123280a7c52ae4465facf51b9c0c19da7c080cf4f26f61b843855a8089eb84aaa7b0136a649e932a5b88809c47099e8319e7f24649c2ea7c9980bdc2462ec653e384996099ea3ae838546f5253190712f87b97d4acb0ba05d7a9fcf20ff272021e64a5d7bb0d02b5)
(br 146
(k 7 5 10 0x7496ecb0de5b9eec31ce465063bc419df197a8790fe5d5aaba81030ce2fd7396a16e7e9f6829907b33ce71d2464b2dd4885cad54d808e90b53ec0432e325ad344599e5aca502a503da869a15173c65ba24e3fb2ccf0fe5043fb2ca6e90fe67832e82dd3e87f25d86f52c8cf1ce50ca450a32f51962df597a93745c618619e4ae1f5074d8cb76bab1)
(k 8 5 13 0x45c4b0fe276cf45cc373d141fd179c82da2e2be7f61ac42888ba0d621875f14e834896408b65987512083a4aacb41a069aa513d42c0813fc5c3f9e67ac352c043863649c93c06825045283fb0d63316e870a833d0b7a0c245296245d451b5c33191827d46e11653e9961fd864c54ab18c877a7c58a84418a3103416798719142708e102e9fe7a790fe8ca8d02b594bd426e8d865c062ea56e820445a0d9645e52a58c8dd1cf290f5408cf09f8bca54b1909f8b8cf53880b0c41a768bdc5ba13f17738e7708dd1ce6d4c8cb46c7aca44a54b1940cf4f214add1231913145d4a5923237429e531967a0546fd)))
(br 126
(k 8 5 13 0x132ad202ab1c20f2e15c8a5214429e602e708bc04f22723c85f42cc50112ec14cb74488418f2b91173cc04061c5e4e8394a454b1918622f016e91922e52e3b01738a10f74fd264fa5dda1267bc64658c38b81be571910b1b123174a5ba45c8fa2e27e3b0173a96e2591ba30cdd14b2b7b86e9ac7094b130dd89abc4962629452b2e56f79c917464f50e760c747a8ab8ea642adeae119632e2e1ee65559cea5938e112b4984de7e9389bb4b90ed9793d899133b656c34b9b427d4e8e8a38b88c919678b7232cf28a8dce3dd564f4929471d50917504294fe7b89919e8351ca5ba080c65bb4d3b48b901a69db5f1ba80a647a9ce3de320ab7ba85971d428e107f9591d55bdc4767e47d57130f78c9eac105d9794b44e4e3d4f71bb139fb0d2e81)
(br 142
(br 75
(k 7 5 14 0x1da44c4fb2cfe30d3707073ba64e13eed7bc2c61919196a88b1929fc96aa236902710c13f92d30cb938dbd3e27cb957853c8d191869b97c2440870d05ee738b532c9b1da71968619fc3b4afa2deee1898e7196ad1cf3d2e45a9022c5720c14f962ad16b3d3f8c34dcac0ea9f3f936e915191903258485d48c558fe813d6033f0934267e24c24e5e74c064e1d258c2572ef)
(br 147
(k 7 5 10 0xf51021fd962e5c2b512d0b7415acac7b9ea102e774874cac74c962f0b1de558a3385420fe67ac4658919fd622858275368b11464dd62a1928891826d2e470c6416dee518f755a056b091422ad9608192c5c61b9c61aad4a304224da9920e30cfe4d9c21b5335d0fe15e7b9c47f65a056b01)
(k 8 5 13 0x8313e67ad420d96af1ce20d470914139e0e226b5808c12ae133f0b9709562ac2e5015ab867ef70ab2864a46c8b86fb6cb5ea40485cc54a33c2865aaf16a464b52dd96eb04dcea22b84b6f7092adc3acdd42385015a9feba1ea4fc5b65bac27ce12dbdc708f78cabc9287bb0d6a7f408ab384b79ef071c2384609b4b906d38c66e23dd57091015a8cf4590150cfe3d4b940491b9c45aadc2424ab5bcfc9f4b26244ca35a894c1dea1422add30b8d9077bce48498227f6b45e02216f7508ab2845b8bea313e28596eb2022ae1628632f7ae860bacef0a3186f713f758c37bd74eaa114675b9c508e285885c6cf761aacb22327ab0ce706f8d9ee27f2565a850285)))
(br 118
(k 8 5 12 0xe10b97b8eb8984bae5259187119e388cf5ba844da5e5b0723645c7592eb1968eb25af71ee8d8a13be964b4ef4be164b0b1723bc679fcca1415ac4c7acfc3a5eb5d2c8f505acacff41408e10c3458e9369c44593f7baac9e3d42ccc44c586ab428978b525ae19f9df130e99f9c3234bc2412924edf4b679392e61617c7f0feb521419e7f7b8815a89e570e15a89f4bc4fae52e6d84822d730b14d2163651e2644e5a9ba5f0977877424978779688342bac9cae62f19)
(k 8 5 13 0xc385b842ad5a1b532464939866d70c2470c044ae12142c34b848e126d4c877cf49b5294110b94c25020ab48a64534accadee4b8ab49c990cb7b92e6daeac55b251419584c89945bdca68a528a9bd65413387f8bc9ca0c6e162bc9485890325a09415ab3c29485758529fc858d89714a8b0b152cb5ef0b8c93d25a7516e5362ea580b748b8a53860e3ac495624c4af1fe2f27858e930c85a941f64e7592725e5249461a5e0eb12c892a470110b9c8a19391b27e9761ca498a5a46d8622e61c067a2bc61c6c65c9c85a3261a5e5ee13692507f84d04e14e48d9ba28c65bae82851ba5a8ab3743fad5960a78cb2dc215f0b0cb3ac244fa020feb584cfc5b85ac258317a0c9c618eb948c34d9011624dc267e1630977a5d02f5))))))))
(br 90
(br 64
(br 110
(br 63
(k 7 5 12 0x977b97b93c2d1105529915209297a8854448cd4c4595c7b518206f7388ba4567f3524f1113f8aca53ecf24a4fd119b85b182444ba6b9391319644cb6c14052ec3085898d21ad3e49c35a161622d86a5)
(br 75
(k 7 5 11 0x2272f20216c2dcae4e7598c30c8240e3e23a61cfc574828ec051511f43c0c8671081d0ca78891126582ef186958ef0c67793f2106360cbcba46460c54eb1de4653760c0d0f0b2021c50b47d561c53ef7)
(k 8 5 12 0xcf172851010f70b4290b26a85b0e2aa10851ed9e990cf418c106b60c848085d909de28a2e6971d44632794fc0c2168321d4a0f531b05322068897440e324f622c14fbac88888d051d8d82f9bc8dc2c44490c2e36ef238e210b38b3c55ddea78a843cd438a02cf1ce404aaa722229c3787b53c851d21caaa5046e7b117784338a66068b04cb3e6a27e1603d97e0619c978be8543a944289a96c7d81a7e3223a9914b1f0b72f2822273d14b199ab3e02f7097c6432bbd0e07d8cc0c9f8ef3cc453e3bc8c86b49e228aa7d82057154ca209c446cf58191b88bbc8a8a0954f5808ae90a654ae232722a818551f5538d8819e43dbdd3e0f70345c659ea3)))
(br 118
(br 122
(k 6 5 9 0x25691c249092f48d46456c6af19e4acfe28c4a4baaf8a843a5c1fe2ea384d2c2c8c92f9967091577cfc20d464bd096588385bac709de385462251553890a0d871b)
(br 140
(k 8 5 12 0x5395c77c2c8519e53913778713bd0a0414f9c4c93f8ec6790a449152145c9b48aa0d4a53d132472f215426722a14a890a5448b93dc560a2845ca7cbaaf15647d2f2224be0a43b2d4a0d65b0d62f9398d9753eeb0cf4190e33cfe3254e5285d2e41fc5b1b8cf16eaa714f84921c9f308618c39ea84509950af71153291b237153891b1093be37151538984f96e376f1d838c6c8dc543dd1b44984ce29c67c4d6d10b0929620e724e5153ae368907a46d15214fe71648ef1ee1848a98e3e7792f43a943a8758a8f7308a596ce21d4d69f5ca8c9790b9095e2bc6497dee3bcaf12b42e5ef73391f0be9f13d44b25d697)
(k 8 5 12 0x32a5c8494b196a7a19fc6792e2649784bbc2f8971fd124745191d7b8778fe419ba148590b61a5d151a92b46c46ce31d2264ae3a10ec384a5c898ef67c56aa1871d12f09046e0a0f65f84a159e7f1094bb867aa10e242e0a28e3a4442573d88a0b1b9c885a7d3920f29309131430520a3be26386563bc8290ea19fa2c095c14b69f38bac42e0aaf09f7790770a8e2a27d0918c2934b8391394a2241e2ae112f84bbc9c88725ef72889f75c2d2eb9)))
(br 142
(br 92
(k 8 5 11 0x3bc77c5516ab0ce4584340c2147121a2c464bef761a845386b29dde81837c2c8da2a81bbd160fc4ae325f7ba943d9de1754b05d3cd0e323844ace25b7b8791ee430e21e87bc9e225d57a7c22dde18c88bbc47e3222dde8752835c0c92a0e1ae567787d0472ec06326120220d017085d77892974e25b4fa8c1c5164ac7bcbc21a16939bc2fa261c470cfcba16b8c97def1f618f70ba256439b96d3e3dc7b9139f974438baef119979de0bb3d086ef9f91ca59163bc6f20a7b96d123bc7bc7d2b1ee5d219c55697)
(k 8 5 11 0x49c5192e116a73e85d4fc64a585f64e79266be082a7d47274194e2469f26636f511622d0e4f493c05197b85b22c7b91687a28af08b15ea78cbac42a96f7898a722d291d6465ef372182e9de8b1ee45abc578de4ddde21c8386fa9c04e2974c9092132724a849411c6033f232232718fbdd56cb06f508a117e6e0f2a110a808e29f8187111b70c5438a362154a38532264bb03458142e19e8a58c97c3e8e1359412da7dee25f3f1099791f818710be55b867e871160e31f3d5824dd2118c4ae4a719f9744bc9f8c83867a8c97cca47c9fa0bdd2e0b301256808f78c9c42f8ca44d12a51ee175010828090d9644c1be26194bb372da5cfec3))
(br 62
(br 130
(k 7 5 9 0x2a6972061cf0350b3c4b87b67a7c8a83da52554f903256976489f13eaecac27ce20f69f958f494a7a13e7b2f8b6ca4e30367c642a67b678519ec2d94663448a74b836b3c3d9461ed9e554fc9c20d5e4582e90e8b8188719c3d8ce635280f55e554f8649c52f0b)
(k 8 5 12 0xe183842d4a6711b67a8d0e1d60a6717b9b488a8d3e3d070c1cce3ad4628c0f6a370c0488b3d3e6119e1ce5d779423bd4a1de434f835a7c3be2249ec2cf51c0c52e0e27dee222c3256c93888494d8cb25de16c849de4267e0cac37ba2c7b8f7838cb0b70a5c4f941424c61752742497295de28c9749c1867b8dc0425d8703708286166324ee1ae89f06775a1ca308b4382ab3d470325e9af520622e9622d721ce67a1e520979c516cf538e11166b1ce85a1c7b528af4f829ac185ae49f12970b0d2e21cef10797b842ca7c97b0418e5227e4e22c9f13f1b77b3d4715))
(br 54
(br 158
(k 8 5 12 0x33c9719ea50fe3de6a25279848790f70170a844292e27e35cd5099381ac5580cd52909f81c463222c1ee02a127c9770ae425cfea6abe2134d206236c380b84938e181ca69614993a072920620c6e46f52324490112f25f3550b3c05750b8696c38d88c92370c94c32024066a61a1470a22318d67b5cc548d89f93893cbc93a648aa061cf032a8853187b2074d13e413fb3d422065514e8a92e6312e25ccfa99fd1305)
(k 8 5 12 0x127256f70eb8c883bddc30110e38881a2c1ee7181a7c975cc4438870b0d421c55615f252529a9c44f93f4b89f57c8c9292f1c66a40e53195cc540a793853c9cc6a525652b3d43051d63264e4649792b0af9c9060b271c24155f21a9bd440d9e25c84897448cf50db6324bc27e12cf224828ef4265e1765261a844bd217094bb6895ca509446aab98a8e1085b0e06790a79385567c1441e120d70941d867106b1753e286e1a584387b53c450a16190c646314e4f9ac46516878a92eb9928eb12f2704f94eeb49e33531871b20a40c5d9490b61a848a95333cab82a25eb4d))
(k 8 5 13 0x12b55a5c67a84284798187f4bc6427d9e38543150e1a4894b3c61a7c759c2978386319e5522ae15089fa229f1239f90e70d2c678a331a14858c64fe564adee4454e975cc94579064a59e2330520a7f4f8631fd2e27c25cc71920630e2ae12088591923ca4a5b0d42f5129328cf15e97348578a167c4c822071119e49c2dca4759e53f055c80b92d9d69f81c1429e0a7a87a99d43272a867c144ba0ab911597820a8d9f01186104cf518c34bc64358cf53c9cc612f01203152364568281bd5de15f070ab29d73110f649e5e77c048083dc1c77c06962370130646f5113458594b9ce3d58252c27f5f2fa5d87157091519ea325c1464bb268a25dc3011c2384ef0824159f01519274a53e186cb4bbd4ff3d))))))
(br 85
(br 69
(k 8 5 12 0x17d1f3dc97044d248dc06d247e230b085bd532e104264a6ecfc9e4648ec044ac5f9fc452e7106d5293d2148a90a6d8088591b77877cb48acbcdb011158db85ea0f2ef1134f642ed44837b843bc412c90942cde42488a24da97568a485395a028ccb44491514e44cb6026d07bc7ea6ed2128890b4452ead38b243862a0ed279c5121c50a1c5051ba36c441a4e2894b9050f7afc4436c0447e42214df0b22a11d808df1b42bbc2971536b854ab9)
(br 75
(k 8 5 12 0x36c444748ecfe22710d24251138b24828b9859011118e9113b642719f92f47c42e5e4be3ec9053a172f17264c7ea327192256430fce33f3387115a1c5cf2f125649da1326b93bbc2ca8e1db1d3bc860d271192ef35cfe1212b92905556432f26c13f097685ccae0a48c6ebb63a2e4648c9289b622712024f888d563f197ba142031d3b434b24e2119389152272da0b24829211b4710da3896d923f978888d2439113b5721a59247488d443496c7e718f82424123aed101aa90e5a2b612713788711189b246491322a872b639e3f2188cfc242c9858c94467e4325e4be4e5cc25de89)
(k 7 5 11 0x1963e4065ee107b9c9358aae442880c8438d243d6928564a6c1ee7228293841b867b011c2f564a644f4ba3b4389bd12202871019f8be1547137a64768793781864a4b6021c4af2f2931f43a6d92eb0218aa832b93626d0e20a809344da14a70c98c86d4d88cc8446573051361364b0152a1c184658c81b6323da9d123f9784193c9392570a949926e3e13f889c493a32831da464e2851112e87143ae53ef7)))
(br 92
(br 82
(k 8 5 12 0x5f3ac5b07090e3611f8cc6e2a19ea79399c8da0e24e5b20a3de170724e3760623e5b8d90142d217bc64ba4042186b3c9012ac6417d07454fae151a7c779d641c3acde8fc650623e673d823a8d90622ef4ac1a6424760223b1f88c6546851daa4833c048a9df114766a0ef51c553d0378c4c61471177877a8e2f1d90a2494897b3e3248c48e2a3f7780c3193dce49ac55c20e1ada3e7b0ef8fc6d4627ae72771d38470cfc70a8e0625e65c842372192b8420c8590c2dee8724217c6e93e72376062366f1ee9091d80cbc8e2073711c429be1642c44e7f1d08e37c6c42e4210f3788a3b032024bd0b9090b4f480cbe331577883cbc1be167b07b8a87b93c3da43153e87522a6d76c65c28b)
(br 79
(k 8 5 12 0x82c7c708e13ccf4474ed7b83a8b681c148d9daf72e84a46951c8c348f736c4430911526525d3e881c74819038e8819760b230f73755d14f55cba70cf607113cc6491925414ba4fcf7252eb7690342c8a8a3a0a0aeb2233f3e86d0af2312742e220af2782919222718e974f3071118c9093e9353d8889113ec643863652d378590dee2331f1358a91f3dc6d468713f1b50610b41ce26920a3bc4961638c86225d1194562285b84fa97)
(k 8 5 11 0xef3ed2c909252e94925f211ee48e923bd0790c748ca0f153ea8c9f856e7f119085d1947bd2c77c2c8b8e891a22698aa5c8588b23ef71173f8186722c19517358a91d1238ed248ecd636a10e240c4d4ce852e87d08cc6cce5d43867077c6cce870f248dee48c9ac655e830ce21467439353dd031f507053a8b0c54464c2f71138c84dc87a5c65ee8309f9c50e8b76852ce28b1121da38a255e3b471459ed4ecf02fbdd061c25d3b50b0ed8c85d3b47bb847687b82cd63667438839c4389353d8dee110e748e136bb51610ce132c38916414ed20b2109f4b85cbc17ce24645f6586585c7c8291217ce2455c220a7d13576a265e41442cc6890e241d1570871829f63e691217083e9c23b5170b9791f939bd2ec3)))
(br 141
(br 43
(br 76
(k 8 5 13 0x2033d0ad88a032d25628d399b8cf918a1106f5404bb1d09b13d9cc463a3bdeadd1d24b430b85ea0baf537437c76062b43ca471d84903828dd1d240d164197440c3d97dea4f60ac920a7a9091ed8267c8c8b4920a2e9da4755a44488c75ba4b5d21236eb0491a5ae17a81edea77cb4414de26c6f3dc76021165d202cf92840d16c1246579132711f3c86743837c0d16e1088a24ce4450345bbe7a6d0c9778c93b467abe1621661a59011eaed1eb1d9c93d81c8431884b3eda3a491a3b2519edd3d8c341893ab452e7a445bac321623f0b17b3e523bc36a12a13758335)
(k 8 5 11 0x919f4569eaa31420e18c9c48e8fea111128e2aad439213d4415ea5d096c64eaa141a7c20c45a1e3e20c386068b070c0d171f3786e8ea7f232404819c63e2534f749bc8f8757b83e9fd0f374d94b2965b0592e85b3892b174fa7f4fb0c568ad0ecfe1e48a86ec0cf23b5184067e5d1159186711951c0cbb05105a588fcd62aed50888c649ba9c3790325240e9f0b2e8ef76a85162b440cdf050efa5bb4196464e501889daa30de7690ea744b3c3bcfa22d123848c9c2819d47085266b1556a1c444456b33d9a84555a759389bab4909eaed8ca254649c88c54439c4349017a89594727256a4c565a217373bdda891032c892ce503909f536c9))
(br 50
(k 8 5 12 0x3ec647a9b46e92d7aa641c335486122bc4d55e9b8a84cd2c8ad5470bd448536213352132151c65da3848cabd1107f28c9942a4f0926a3693514ae19788945e83159eb249a842bb4da2233f13d81cd41a67a79206f79b892c742266f45833cd50ee110a1ee673d85f071429bd1626e45cd50eed5081bd3640c5f45a841dae93f91320e6a3dd3640c3cca517115287a87aa1cda52c6eb066a5f4cb0c1daef46535439270e31926a8b5787137476d2c38a6e92912751377789bbbe429aa1e3a0fa445258ea1c9ba2c10eed84903888ed8ca254e2252110e10f35a587f4288aa8c8784bb5421da9ec4427add88885975118aa2c309da4d62a456228752845bbc45a174b13551c9c4961214add8892532cf)
(k 8 5 11 0x1150fa569eaa31ee1c34951850cf43a8a12ec65069f089938899a9057a9012034b10617d4628437a255f27968f5445ba9908556829cf68b1013792757a6cb21a47b0e19689e90ee17aa940f73d808f556a64da26c2651345836b050ead9ab241bd421f5364f88187698696871063b4a5a0d3e5b7b8296225f2a61bb034d90b54d11529bd1620c448870de7b26cda4be6a3d06f3d86e9bd366133b0c465da3b55a22d0b14a8090476916af119528ed57dc4b22149ea1c44abc21c891e99c8a8509ee062726f85837ab30b22b2f77a2cda2129910b8aa941391c97471a683ea844fa967a1192ea84a585c16923741c47b518464c32933a1c49484cf54256a141de850de779b5421daa138a2c1b60a5688512731c15119e8819d4a58ca266acf)))
(br 148
(br 50
(br 76
(k 7 5 11 0x9ca062132d474e3430af0c2cb3d8e941c9c3d63a56e5a3ddbb0b020e4ee921693b76235d1139c909a591d8192e1bac14d822e6ef708775c5c3d488c959f038584ed4b579ee4e6d06938833ce361285da49440cf65190343a861209788cfc3dabc2064b49f119fb0dd33506f8e89b7692323a679c44bc445794b4592eed56888bb5d208eabc9765c9deb21)
(k 8 5 13 0x4b44bab4348dd3f834c45273dc92c0cfa107888e127b1f81a1c8c86988bdd2e0de6d10f3510e4747d4b9d41ed1623a83cfd0eed50b0c7a8fa3d4709f4f61e41fd5a8c9d4768719aa32875181fd46439253c8e2ad24a7d4db2438888c647d038916324566a875190920e4fe2a8750b3c33c74c2c8c8e91d3151d30318669206513fc4441c7f19f0b8a90b1fe06a11399eb851622c7b99c1b6227f1253eb25360f740d43192070b1ea8c8f50db193db249092119644616617b9119f91923f0b81b3d0ea5))
(k 8 5 12 0x384709f48c8ad64870964ea1bb191eae12964d62aad43a8c1842ed2c3e9eb03859d63a4f5222dd0552d919609743ae0e444ba7d41a7c3dc877086149c439c592223371824164e1c4c1819491251ccddeec30672c8af90b24fa9b2461fd0ba5876bdc30def0b3088588cb3d474b08ba1a6a70cfe2a30c28cea0b69f30a0e4e0de6d13d439f42965b4193f4385b4f9744382db053e751ee1c50ee181a84505d652d162bcf620c6e8e9375d63d5070b1d621cd29b22210dee20dd64967224a4955eada59c49e3ac7b8769c50e9b0719ac441bae97b8749ea8375c2cc248c7494b20b237aabc3a4f54f49a6ea8c74830a8dea83938690cb7a8439166d4dcf41bc959ea5d50c760699))
(k 8 5 13 0xa1529212967ae9099708e11c21c2c990ab4ea2844cb844c9c2ad9ac2427ec34b8a526ac38180f3619082bc8546c910ecf10b196878190b4ba655b11282908698c890c9c77cf4909f41353fb0e062664ea588b74484ad3a61252885c6499097509358cb0dc20dd34a169930c9f8a536ce47b84ba648ca94da2b4f73a66b2788cb49790961852ce461a5c2650a30d2f099f89a91964c25d614acf19e65c8453cff0b13625cea46467c4c91cfc42a5f214392f17ccf4cc24618c34bc45eeed093c465a4fc9f90e12758ef458ae91285a1dee48493c454a2170912b84cfc4f4ff272962f8a53f91152eb64244d64b119fbdd8628484a2c4b64e4b612a32968ca1649c484eaa124e3ca66122172788bdd9f1d))))))
(br 86
(br 85
(br 100
(k 8 5 14 0x84885d24f27725e8725e47ddaf72324d470c861228e425ef3f8989f92197c2495c46ba14a92c847926e92c244954f8486f1e6174b0792f890c961216f21aebac89aba22699283550aa90627352424d470c85332584a233f06ea949ef7309131ea7e9e47e8f68710e27bdd0a47c27cbc858714f50e4bd0b52c6c9796e4a511227417ecfe2a8b25ea083863eed25e0e49fa4ae1a0bf62628313061a0c84fd116852422c52193933258882f9d47a9e4378f52fa2c10b214583cc9dea24f2f7e88992f7e9d48f8a59be4ef596d0422cbeed12d386821e4a4c7dd64b4506627993c961610b3cc9c4b5631f0db2f11624b417ecfe2a3d4928f208e5f3f4ea26b2538a649aa2a7a9b497a161629393bbca08388713ac965e4bd1536cfe1297)
(k 7 5 9 0x226fd1de1272997c243d6161e475888750eb2d0ef889e64a2160eb2d35a7c496a28ecbe13271c27684fc742c91590bb4439c3258892d0f24312524a99969ac358e11258e9a50e93087a58888e28789963979d6133f24e44c7b0874bc75fa0714b8934d64b0997848bb476821e3aed7ea5e3ef7))
(br 141
(br 100
(br 43
(k 7 5 11 0x7f13f77a2c5091224ab13f5365b22644892c244d6126ea2d324d9bc1629b3f8895183ebb50945cdc3d90e1ea7b05d37a2cc2092b84ea43c24448f622d0efd5189fbbc5f1fa4f0e184a161df0942cf6af4cd2c3f9ea51935213234c909212a34dc9c4488bbf516282fda488b22645d82899a91321c3f6263f4f643a2d42247251bb351465892338d253715)
(k 8 5 11 0x1d515282424e1909bc2ca427d2642dd3636a140d64f4c852c9e4286d8acbc6e86d8ac2c50861579214cd04de8b10a518369d65e4256225f351da9a8da850fa58c0eae28c28e067524685a0897a47351626d8aa1c0fe7b589461419a8ed909fc429152467b2426f3fdd4758fa45646af4d848e4e24b09a59ed322147e9de40cdd4d4348fa41ba917369fca34386e9db0b26a92c243d8da850dd132ed8594526b258487f24b0b0fe9abddfb4b1de8591f518989ef35233456e85bd2c90a664b0322e2863249616294da27edd1316ea27659ac551665))
(k 7 5 12 0x454872161bd23848a326491ac64a16442e4aa50b217546214b640e46b18a89ad2c3fcdc9088a8ee6b0976b3c888a122a96871284509bca3438a5428b148c944d5224288588bb47e8fd7b8770de7b57a659edd))
(br 148
(br 43
(k 8 5 12 0x12b13296b7491891c9426dc2fd95b24898fd64bdc6489989844dc28b1c47786545a644c892a4546226e145b9e134b1119087aa430b13532e26264f309070c24ea39d22a3a583cc246e892c259239d22a30a326a7a8e192c251164a2e7e07b4c8589fd26cb24a0ff5d76b3c4c87f499822659edd15e3f90b4c870bb45acb64250b9bd744243f9566a70d2d16c97b98439d2f1ba3f6972b649351da64bf4968c97ea6b3f5186909360a7c348ed48b3c9182ea841b50b509ec8c9fa4ad367545926c957c5426cfa488f704db25fa285ea2223f592e7109a5997233da642227b67a4444e1664a4d5e3842131565ac4dd0cb3d5620f584ac536c93f84f65ac90b167a454727)
(br 75
(k 5 5 8 0xb127e11992d4e6a3b6420d6612330726a1c642e149877a4c91c946ec443792376c8532cb)
(br 69
(k 7 5 11 0x24a3bd323bcfd5288ca962a2648ea96064744fd2130a94996eb2c1da5f7b89795ef7496120dd90abc9e8cb8b892b2e133f12b2d90b1fe6ef7ae8779c23864b0904cc962e51bf42f8fef7a583bd354cc247b8e78887b8df2b84d748987e9de9984d2c9e4648fa8c5b8509fd464cc960644c9096d51a5e4967f7525e738ba2324327abc376ca21cdda79b62ac9)
(k 8 5 13 0x8aa6c21c21e4a3f443c9696cf73a444d8770ed3ba948748bdc33d22114248f7285da444b1284facf242c943a8c24b236489b39c7ec9c2a8da3dc919237bb247b94b90b2cc27b4c8a5488e91225d0f730b74c949abc2959e518a519ea319e1633733d26f7ae85893567a4e962946596e58a4c5b94afd938af16e75037d2e16a510e18d96b18a92329412392b3c58cf50ecb818a30f7768af216f7929829b2263b5ee936e915125588f70301847e755196248c4fe2ab1123928af77cf4b2246426b2a32133d9a9153b6429b10e41cdd2464264f1558a4d927f))))
(br 75
(k 6 5 10 0x40c9fcb4474fe2446f35c2444e7e2167f7b8ef10f090fef72262e9df3f8e810e267f0219fe27213bc49443c25138ecfdc2931118f887708819038890b84a1dde40cde99162c1)
(k 8 5 13 0xc110f090de498fd43c0c06d64a15262c448bb499132c943bdc2f8cf042c759e7d43a8c48ce184843b85fa12d939630910e70849c2562cb8e8476962ba6121562075a9a3b1367bddda24c0a59abde16122a1c9e222c43f5ee9365c9517089a4ca5aa68eb3deeed6e852c5c49a2f11151818546430309357e432788c947bbb49391751919232ed7bbf48c92b5186d147359388721693095dbc30a4caeeb768eb26b0310bb794b51a4e5792c25927f0821df094c86f5287526488adc445267f1bdba60890c0c1e65e1be160e35d13f30c84ea4c4ba96450b2e6b09052a8e062954f7b890c0e22dd03fa7ecb8485f2167f7bbb436832e2f3f232f7ae90b227351829e90b928a1196c19ac243de5f19a59354643fa3ea381bf5928b)))))
(br 82
(br 85
(br 69
(k 8 5 13 0x11f11247cde3dcee9ecbd0b21653442ddf2d2173927a858dbd4a7a5e485c24be171523242830a846513f3397e2a25f0b22aa68ef9ec6dea6d11b3d848c14aa2ae8d9bc29850d3e0a5585885a231b77b742928bcbd4e25f158f95d2ba133355749f1f7b91f0898f9ec44a027bcbe7efd25e8f84065e4f7b8a14149495452480c14ee4de5b2f47cf78592d20b1f2733f0c227bddfac3074c5e164543a4f70b0cf059484162a27bf4225fb0b978dd149828fd44a146ece497850d260b158f96f3f474bb4809fa4dd1376c642527ed96962224467b1742b75de0dd5b9a43690b0b2171f0db2f758445df1d0ef47e3afd085778c37eb741131f7ec167e2428ec644adfa851ba85880985fa484e11bafd3393deeb9)
(k 8 5 12 0x4645bd260aa714998c2c4c8fd21cfc1fa3f539176487ea9c0f598d25216ec2d872f0f621a4a284a6c95931f04469f2514e4bcdf3d8283b94e484df05445ba24b0123e8b925379a482a424f6032f121242484df1b6ec2d92eb1360fc877e92114e61c140dab998bf4232b992c0490986496021ac95c94c37e8fe5e324b91050eec39aa8429c4c99e0a374810c350cd5fa5526e3ef708b94efd14f0550882c7c8b94f2f7a9050691ee4e9ccd5ba4bd861328322e87758c30ed7e99261ce4658ce9283dbf5872f14e0cafd384769c2879f833a9c4bd4ecb10620a8ccbccec39a93dee91))
(br 92
(br 69
(k 8 5 12 0x3dc42bbc85bb44f50e4adee4bdde37bf476a367787b1f453a06fd474f23f447dfa411fa8ec0d0e0ceed0fd95c75ee3f4519ee6197c338ed759bc7e91d9ea4240c677bb3d07190ed2386f0df1f0de80a431d5b85f20c35906b720290c743d92b50bb6161ee46cf78f84b1378ea4e7e5f1bc474ce19ca4a3a3ddc50a17d0b81a0440ca23793f47c6f3dc45fb0510581882c0e7219c67d4dee2366f2394b082c6cdf4f262f70853791e16444858afc46726f20a44c679f4256cf2c84740a16231b27e3086f2386f474378cf15c4673215b88542c25365a5919428a788c6c8ea320659ac651da7c0dde09e651bc1bd0a4949e6b26a611399f93f20b1b6793906f44cc2b78fb0c46dde4986f29e3e7b0a7b3e967b88290f4f81c2dfadd)
(br 81
(k 7 5 12 0x51d1f5bc4447c376b6ef88c7452e3624f1f9f88513e7995c148188182c5449e228f82dadc4ad6f1182911185ba18439cc22da0632fd10605f3cadd6240cdd2df1927efd0ea8cc6c24a3e7b4388110ee70498ca0c8a9e53e49c8fa32fd12f12998bf50edd30c9404f9aea34b7e8ef09f928ef0f34b3dbf5cf1729213e817e8eb11f75d26321f4810ef8da1dbaed)
(k 8 5 13 0x3f49ea3229d378e8390a797cddfaa126245e22dd29214c6f0b167a3ea1928cf6181048c974de3b1197e9ec3da254f051218282c60a879b82774f8ebbc53a25ce4188297495cdc5894eef1ce21c96b72361258ec8c92b9d0e14eef3da843a4be46cb133d4e33cfa833382f833d431b3bb0c91817cf5078f87707d82ac59e17d27252dc0c5882c5434d3e8142773ecbc738a192897c6e7a216b73e9be0a090c9d0b37c1488a5e85a4dbaeb0fd8f90142d192568cbf54216285c842365b5092141b0c499218c9faa7828485427d040c16327ea9dbaf7)))
(br 64
(br 97
(k 7 5 12 0x8b44d0112585bb4a79378193726e5b7b85f27a67c54659d3031032fbdd1623e8b41c6448a6e17c748e99ca6f0345b9c8886b52d13215fa3f4a5c0427e6b466960f74b80a174908090ea31d9392707f9391c3388b10ae93792723b4b22eb129221622e93fd3e3647c6b101464ee4fa4442dd24da2c5892745d35a4a3a7f0de4454ba7c6c116cb378914f88bc64556ef1110a9f3fcde06dd)
(br 101
(k 8 5 11 0xfd1eeed1daaf0f78ea2c758a749d5e4591d94a463dc7bbb47bbf4819fa8b9ba8419e6e4742da7dd626ea17b92b264a70a775906938f708f27a588cbaca4a0d4b13253c9e8a3d5784dd42f70f68ec0d170524e46453c9c617b90b2464199c928c25b0a78c93f378186f117939177e96c4fcdc16d3e405210cf1937bac11cee4dcce3b4b6f7428f728a4708ec85d6b72923dbf41bd1d9086f08ef78c87b7ea1437a3a9bc0d16dd)
(k 8 5 14 0xed216af09f7e9272be9622b4b76a8c42e068b15e49d0336a4609f539634d15e7d2164f8fb2913e16c9f25f018dc8e2a0f789a1446e5f1576a844fe965787f093a46b13f9b47e95e7d040d0e7e9fcaf859be4a0d6b10d71b236af5389b10a579066907f428fd41a7dda3f450a14769361bcfe69103508a140e4a3dca5c0eba0ce833e9fb0b45c1445a6e49e7a2bc9b3e8ef4043bd1606588bbd467d8a893c7c2264f011053ec948190388c65fae7089bf443c6d461acfe292a311322688cfd46fd29e8094b4bdfa3f5011fa80d2d331b1014cbdcc213e76a02a30994bc2cc9546fd226217519288990642f722222d118587ecbc37c2cce29e031b428b11322650af70ce1ce6727e4a1ce674ca8c378a5c2e927f9390b07fa4cac125a8c2e3efd27b0112224ab17b92522d471906f858a70fa928ff4958c6e06dd)))
(br 50
(br 141
(br 97
(k 7 5 10 0x16e5b23e831115b8a5b75fa33c838c8cf20c7b8dd67c742dc8613e724dc3ab7607852c8fd45c45e173706f7eb240df2b8a82f8df2527b3781c14da47c5b8ce4f0cecf27e0c2dd9c8cf7bca4a589fc954230bd66a8b115232fd649114749b6e8b11eac93688b8a744c446e9840ba83829396e91f8ca466a7f)
(k 8 5 11 0x222a2845d3cdb0514e8b92b45cda4466b150989312aa2cb213982a3291233312721ec466a40c45bbcaf2a2b0c149ac5e42dd1462166fa58ef0fa22d4e7b1228a88b0fea39e9116e891122838c916e253d15161a794fa8c6420c88bbe9e4be2f3d3690b22297a9c51a171714ba881fcf74b70c966afd24e465da2c49ac2e2a2969287f1172f8cbf59224e22e7f370d2ed0ce5793745a9c26c8ec0d42588f790c960a1317ed2c7ec0c3b443a9d220ba988c34b10b474ab034596430922538a5a2d33350ed28d0e52c859ef0345c85bacf))
(br 155
(k 8 5 12 0x444a5c1433882cbd4f2b23242ca7196839390b0832ec6697351da8589982bac9e88710eef6e9190bf0b32dfb030891742861628491136b182a872593892a2229c376230382ac48b8df0b105ae8899097592136dd0dd748639a8db0512582848c166af70623689ad7c9b6ec0d867f07f88905444438b1aec94fa3f5114c849e2226b114cb744453252ca5c662efd64a8c4adfa9f90b6186942c7bb0cfe4fd0b1fa175ef1921664cc48ea3297c8488919b8897c66424859339075c149fbf5220416ea330590d749e4647b9db0b27e7b8dd90c444647b996a123331aebf4c20619fe227d0a5cfd873d14682921889960aa6f2ba7f61b748ca2228488b761665bf6068b)
(br 110
(k 7 5 14 0xa311644592af1867f2621a6420ff3f0cf3110b459647bc84f216e4fdfb111df1f16e77c4d0b1d685a6c622467f20d622872b44c57845758c34ae7f1112b444feb19c8eb0aaa31fa9921642dfa50d1342e428ba593c7584b6227f58a6a1967b42e424e63a1fb4b0cf88a8d324641fcf7115798461851c4488984308cf51cd53327)
(br 130
(k 8 5 11 0x1fa3f4c39f97c418fd1fb0b64abc539ea4d64a4fd867f0b18c85ba2c4be32c9758b72c4e99f8af27ac93dc3d5933f9c8f50f7678b736c643692543ac521a593c3ae562ba9f9631d286ed748af0cb97bac3dcd6331503da843db2d320daf54854e464232b7489fd872710b48656a385bc9492a867e0ba3d94737a863e11d45b3d4630c6196f1f08385833ac54e61b3d2228444562a71622c5072514211d50cfe4acf14b7bb0cff03)
(k 7 5 11 0x10b3f5350fd489635d21648d46186919ac546591730d232705d0ba8b5389da0e7ba44244dab19288e9fa8b65c0c7e82ec2ccb3ae2a3f465bbe4e1eecf0fd47516cb819071872722630e174b272838b71ef13768873dd357e9843ad1629ca5a2cba4d673159685764ab191a844f4da4662a2560de3fd4cc38b90b9abd430d4f8b8a181947250a77b92f579461963f8f741a448a3dd2f2963be9e7b36c65fac9)))))
(br 100
(k 8 5 12 0x5d119a79b41b5161b53d428853fcac9e82164f554f4db15043cd64a22c8529e4d64a7b9ebf461a7a49642067a9c946d5087b0612c82bcef3d8a197d3cdb19495fa7d08ca16225450b2562fb478c9370511f459114a49fa6cfec345e42273111166907f93905919ee759ab747e92d043b8697531c2a31c23bc8342dc4b21467b146871066910e918fd709d47ea166a4bc95c144164f4d053c665e3843f9074fa5bf49387ba594f82cf4daf5)
(k 8 5 11 0x7d2166f09f958670e9a4c2d1622c7d10e4da164a2160fb29929fc20b49496168b8a8458b742c15daa113610430a6d0e3b49a925a4ca416291d264a9b3f91107f26ca321092c2e0b494286126e41696a99a43dca4ba64a1d349a7c2d16dd2428883b5ef190cf2f90325a67c2ca991330bf4de8b5087b0f66f24a17e32f711f3783384d26cdea167841a24e988a2c3a4da24a7d949ea1b49bc84de1213ec64f524289419fe0a1ec6f2162930b7482fd1e7e2845f113abade3e206509549b67a2c8f823906560c33994921185ea20b2113f82d244147f374d9fdbac3))))))
(br 110
(br 92
(br 66
(k 8 5 15 0x6f0ab93a5c246696784bb0e330321667bdc619fa30c61853a8656b7a087134875cac46e830b12b5bb0442d82692283de568cd0449d8269ae91d19ea7a3e30eda673ac8dc2cfd25675986859d48d9fa91a48a0adc51c7cac8971ee938589328c4999f4b5bcac25c73a9cc320c6430c758673dcad42519d4174ab233474b8cf0f795c2c37c65266990858d2eab33ca0885a4eab7592e6f15606f92aae3211b97d25fa28c39cdeeb5ba9c3786f238cf7ba2d0305186758eb4986789377c0c4996eeb10620eaa77846dde4740a2d4e4fc19d4e1751f4fe4a0e33920516ab272272710da40bf67ec34b84588b77a054711)
(br 58
(k 8 5 12 0xc30f733a1c45cce930816191736a7c1ee0a23f051f53e44c5d49abc1038c90391c9427e4f110f75447bc2e4aed368770fa9f1da18c81c2c4f89f29d0e4af712630c828da415ee534f96c46d275599d022ac9f9054fbac4fc5545c2db0d3f030ed82abe6a911424be325b89109188bbc3b87143c6447c77a3f1b43adc2064e8882060a55819069f3e88da0c7b8910aa8127f118aa7ddaa315e44d3f10b8dbbc1c59eaf488ef09e88d3d468b)
(br 62
(k 8 5 16 0x2e98420522b13b42e8977ea3a2043be06a3589394a5da6512e1167ba045baeb518e88594ba4bdc1b4794fc0c0f26b81a8d620f785a5dfa4ac4584fa92f74bc2dda10b4bc842c4e30314628c51ac52242c85a7d2f2788c9436897908889838512b4fc863a28c45c2dda27c4592e8712b8e8554fa8d024443be067b23e9589f9391b7789f1e49c942ef81a8d631507127e4fd1f8dadd0e102771153c92b7bc653e3ac2e82f944738c6b18c8eb13ef785d24a685193f111745542e822223892b3dc9c4987b2ebf67224c3dd270ba49644f8cf27e4e3ac4fa8e2a39d0b296a285f27e9242d2745485c96825581a052252447c174c64348a7c1ed2f8c8fd9f85d0e35d1117e9165622b1990a4d5e0ed2892633d02550af679c48f91f53add162842bdfa4fd86391868c89f579c52f05)
(br 54
(k 7 5 11 0x22ac311925c948a87b98613ef74bc2ddaa12c2aca7e1df232bb1109f206f78c87bc2eb20bb272170388c95621628888fc6e172513177a171576a44908b613e4f50b81c4430bb43be061866721725889db1509f8189f75cd52229c9a93567c0c88a3a156ef4fc8e30cb719e53ba438a1e9f15458174cf350f24588b388ed29c4bd4e4733c5485885a3e50e7e5f1bef64f897cad0b1fa85aac9f7bc952e81)
(k 8 5 13 0xb716ea70c62164b61825d74538a741c864a970873bc47c45cefa0a3b1b8a88381a9d1629c3392c8a8a0c55de8b51861946710b67598c76bbc938ed0c1538ab7e8798597e5e2ac8b3b5de470c6445de7e84d5fa5f619da1e51f1113f4bf3f92974588ab3b48ec965e1c5251faab8fbdd2e8126a19c2bd0333a4e0a106ed10610f397ec1439e0a768a75598609b1b20a6743cd4ba1dcef0ed5198c31a161e5de59588f70f78c9fa61232465ee97067759464bc548a85d31c7c759ee9f8e912e27e972e91d563ac338c72b0ab92cfd625f0a7818107052a92f7ea9ccecf0ba0e781c6445e9efd9a825dda5f2168b8abbd0291)))))
(br 88
(br 75
(k 7 5 9 0x41438a2aed07f938ce4ae2ac31ea42c67619d48290576833a44ea47c43c1424f2596c2c96a4e8f8719f9d586ab2222588292c40cf785a1d321fc40ade8fc9c8288f8dd512564968f2788cfc2227f9bc0d8665)
(br 63
(k 8 5 12 0xa709398c8291061c74f249490b248192590c467e9b0ed8291130911105889e6061f49298596931264954224a65a848ba7c61a6cea3dc47d2765a7c828b722b1175a4c19c759b60a16e229b3e92114eeb20a33d2530e221f50b64a6c4449ca222f984fa24a617ba4ccb2914e29e421c6a226e4e0ef8ec2c93bd426e4e2ba93252cf7bc94c224275d8c28caec120b3f18220a3b298a82e91d929e4a8a4b3f146445059fcde060533ad3e76c144d9d71523a26e4e4fcc381c94da2451527e64c0c40d434d9844553f1730cea8114e29ceb408c93a9213acfa1eb251f4249ea830facf50840995221212bb24ed024ec93ece60b872064e4484fb119f882cfc9092132ce47e4450560cdc20b49649da304cf24267982573ec8d371b)
(br 81
(k 8 5 10 0x10348441a04409497ab24293275b9058da647a91f0ceef2061dcb78ad3cb62070528294c5419e2a276673de322ddea8311b8a82aa44ce5b679f44191f3bd021032b0c7271158dbbd2240cf514181c54ae91b8ac44fa3d5054c847e075d48447d022568149d22a709b0e31f40bb5922452109b2b823a44ce8111b8891b409031032b0ef19d031b48a9c4d8ba2535d24e4f237039292924a4a62a81576227d1ea88a659e65)
(k 8 5 12 0x81c142464f828fa9b0994f8991d60a0db050fa9b32836c14919054d995ef290fa7b8f53dcbe12b1072775a2e6d4f83e96d368106d3e94920a6d4cc6c1dac98286119e9b092a6e0b3f7b888a6d1f12564bbe060ee7d0eb3711967891873c6593457799c4fa6eeb0b689881d04ca1d6a73b460d060a42d2740c818c2cf92bdd021eb1721644e3244c9c94f0564bdd5620ccf11591bbcab076cf60a26c53e630b18633d363b4bf05b89b420a929f5ee305d60e4818cf9388377a9cce810ab52ca28cf92c0e320ab33b244d89888192b25df037a8ef0a0cfcae1de5791a6c55c2e2a0fb2529c4bccec3136cf82d263691))))
(br 80
(br 64
(k 8 5 13 0x202cf22e3dccb298fd3d4da7f1012025060a7d6786793e8b94c3f4826f082a4acb4f9b4ff2720a3e9357a82ec75351f586282506da42c28cab413ec159e495051ee939fca30fd03c904870510ec93fb2c80b0e6f0307a3b441368208c46d1f6f64fc97a9c3ec9485bd4ba217051f5ee09f93a43050fd3ec9427c933fcf414f0520845c144ba990524e4121693aa71d3a8fd24e713ecad9644c40e3a3f4fb2521613701939018187d7e9d4f561a5c539d64fcc318667d3d1642ca33a89fbd44fb0d2e30d5621ca0adacf07b3ea8c42c9b61894db59e20aa5b3cfa8b8dc5445863518fd10e8dc5492845d4c7ea165365c169248453917412166729290b2c2071f49d212064de4f3d0fe459273de6ecf82d64823ac28dfa20b4193822cf70590d4c45e7aa892161c6dea2370b0df030410fef722ea64fcf79bb2e3a85)
(br 85
(k 6 5 9 0x186ed0219760a7a91b3db247a9d67b9d489a0a308fd0df0b8a87a974309bd868b10b20a90cbcde5244f5ea5d6480fcaa772167a9bc87758872166f0aa77877d250ec945825efd8fb25ee85)
(k 8 5 13 0x8ebdc4bd5e3f9213b9f43dcef1315e4150b3d87f0fe7d4dc9c9392b0cf9abb6263244c83ea6ac97ebde16610fd2dd4616ccb1f4a30fa9b9389b22c3253622e872b0c3146b73a836bd592fd9fc545b819f0337a2d8610b61a2dda4c4f50c39590b8a8f53da2d920ba414f2f54c8f55047ab24859ea8abb4a98f62a687619150f66d67c14fa2da2dd631b4fb050b782bb43d4de0df053b516c31517a8da1bc5b9367d1db3190b250a1bc19e9bc0cdec32dc415221368b61bb4a7a563d8f548b24193235788198725137054c426e0af545a648aa7e4c521415921461daa37ab24c3418415da22a9b51b3c26e824d503456620cf357ab250e2a2454619abb476b0c20af51ea3b9a8ed36b25220f564c8c51a0d32750af8284ad9f05818b73b62a3dd150ee2de2b05a4848b249914e79071648ed4cbdcda09b45b0cc9909f4af1b)))
(br 96
(br 64
(k 8 5 12 0x15c6d0a393897619944b9643dc7f3ad244b8a312e53cbdea44c970a3738c38dc0e6b1911b3ac449792f8c8eb1ce4fc0cda45c141cea78c88b618fa28ca745cc38dc5421c81a5e325251b8a92122c4654e6d828a714e6d888b716e8b1869b1030373f975869706fa0845e5727859ee25c8b84337bacf7a984bc9cf79ba7e3a8511b8587d7e935888f508991d354889b3d4da12785a5ca088b8dcfc4b9ea6f32d860a99)
(k 8 5 12 0x819b54e87206105afc9cfec31038884452e26cdac3136b782a143692727b039a86d087a28754888b2234f98cd5fa4e495d149c9b41a491d850e47d173582a649883582828c519ee4f31089c9ec3052621063d9047da7bf4ea0a393cd427a3de173598bf49583ae6a69b0c14cb2906d4d80d2a743cd422e6a22c45a9cda5726e1fd4ec3488989317a9943a880a622de3a75aa92d1fb3d27242e63650de9196f1d7a92925261cfcb0e160a6d28216f1d2aafd12d3a92d25afd36837a6d0b216b78ebd4af4926221d2f4c5ea3f51d26f0520a4bd31a5bd43bc82c0d16352b8913d497d2448a2e22f2f52e5a413a84f522830d647cee29105a29ea45097ce448d226d82d8442d064be2f3132cd5331b))
(br 76
(br 141
(k 8 5 14 0x3d417d1f4194112788cc4f53d94b48d5e4c4a5bd516091bbcce38a1c918be414fd8f8fd77a0d2335093a06fd678a8a0b03458fd41541489617aa04809010e335988f54143f64a81296968fd4c5eb35489d417e9252c93cf6023d488c0c76916af988fd1394387ea1d4f35113b0a7a49e2221c639c838c7c38abc3d98ca7050ef45e6a42e5a1ed039c8a5c2e62f5489b43d84dc950220b3952c3bc713b4f66d579f4416925060220442c9b82d25220919c9b4fa1df3d4054998882a0482ce48bc043bd0bb8cc5ea85)
(k 8 5 13 0x3a89aa44e228691a0bf449d2224e9e90b4bc8597e6a91a8c1451a4e0be9126a2fa8e07111053de165790527a4460b5d0279c4f20f24f14b8b9ee614591151bf48a1847b9ea1c60aaf3688ba22fd27e41536eb067c2dfaf722224f11898369f40e26d3ec460aaf1113091327e93c44eaa32bca4418712f89f90b2e99d0a1fa77835cb6160fd9fa5a5f216f5489d44be7e1231f0ef3f33a152e10b38bac1c5d6506022832b7ecfc75888bf67f054587ec4c256fd85cbc8089182842d1441245fb1f7baac428ef202504a0976273f4b8852a2809cf1f518859847d24a850852fcfdd60f2850949e616406264bc95c2e0a970e73291367a8e4e1c44fc9ba0bd535414a7a022566f82cde065144ae6a89bf44d59e8fc043d8850e32f2570b2fc15ee81))
(br 85
(k 7 5 11 0x14f05a4c7c0fd396190524efda48fd8bcbc15d064164e24b3d0839eb0dfa1ad373f0e23a8389867596861cb430ceaa499e4e505113b447c4f38b0e7e9723e21e2e44c0e33589c44c22271f4fddaeb2260fd82a271f05789bbe361398fbf447c9e6704f4ae261b60a719fa2c2832f7e9da44c3b67f0512f53bf49ef7)
(k 8 5 14 0x2071923228ceafd126b8c146d0829d4ce40c8cbdc675383395d459d547350ba91750469579d447d2f51a1e6a26cc314628c9b06a11dfaf53acd41f4ed3d887539b4af1b16f40c7b947272268ba367523751b08f523e61a2e75a491b11b3be9652e16f51171371ba091328c49ca5c6d4e53d46a89947db0bf64a14e6d146652467d1162372f53842a171b92d260a25ea33ac51a2682905a8c9c33d4642e0a49ca39bc0c10b053f867c0c7f25e40e0a67539034bc49d3629693a065732b3d471b2061f8ed4b87e994694bd4ef78c840cba24a3b47f3f51d04a4a14858fd209454ad358c819f19a0a8c414fe9ba4c6e2a81)))))))
(br 118
(br 66
(br 80
(k 8 5 13 0x3d464c2c64c4c51bf433e0b3f08b9f9d6378cb4b8cf0967119e7fa5c24958cf238636184fb0e3af718630c678cf43a2e7e2dc10f21589fc908da484dec9758659fc1967f31c8467a6444c9919e23313a5c766a226cf2c642877b89f8877b889bdd871d064bddfa4ae7e3ad6ba392f19f2b19e318b13f8c37bcf6270940cdc7790b2171f7584fe0a47531465fb1f7baaca994648877d4cfa4ad35146919284be134d13f92d444190f357a89b21c9b96e4c8a0add071f14647e3247d6e1067b7e97c8c9fa439bc25705369067f9e84597c44cf685a641ec9283989054fc40cbc38a6e9f8392263e8b0ee7ea3e4dc8e94f4125f4bad897d054b9892f15382c7e42f7618474ff3722621e6e0cf359887788b9acddd30926a174da1b49b067979259f88b9bcd5d216f351358487f29ea26d9ec159f1b)
(k 7 5 11 0x232f723eab0f755855c2c40957194bb0c2629912b48632b175919262997b81c4fe3ad2e1fd2244c972466f190b228c37baea6f54081131342dde1fa899fa5c3790b8fbac7e8fd1fb198fbdd5648444847cb755cd50622485adcda91085cc5121b481135ada17317aa6636c9))
(br 62
(br 75
(k 7 5 12 0x909749924287243291de475fa7b8fd42cf792827e96fd82a044393f9b87ecbca5aa6f71137bcdd02c30f59f93f21dde13937d4ce24db2443a4a44c8acfcef918c3126ef1861faf74f894929a595e4a53ef712b4bdeefda4c94368af13f4b77861c4ca3a4c5632293151ee41d2b2571538c2c1029f959499c89492b7ba7c40cbe9630c9f9fbf60ab9)
(k 8 5 12 0x8103f9949e28c7f7aa3224c8b28c5189328dfa22c45ade0f3f04e4ba931392ea7d5e109a5c8c8ac7c5793f0751884a7caf272eb8bc65728324a48636246a5c942064b214c85d1c47e99426f1b1947acfe0b3914d26f398c91b7a9b4759193bd5e0af82c96722164dc943ac57c6e4b1930a0522c90fe9f9fa929ea2e475a488dc94f590838bdc77abc8d8fd5ca8c2c526908b1486367f1ee4956208b7b9fab91d6923d485c964261a588b12cc324205d67abcae61087458fd5791f3bc46506b712b3bd628151ae44fd164659e11995c14b1368cf19e8b1c21365b1ed9ea340c6e2aa1))
(br 92
(k 7 5 10 0x14191c548289f36bac4fbdc2326d8a8937586113deeab1de113352bb1f282216878dbbd228b05d3dd2605d46e267bc64859ee9f5083da44454aa858488cb8fc566a9f1118aa4e0aaf13b8c8e11c3159a84d5292ac644fb850221282add42a3)
(br 80
(br 75
(k 7 5 11 0x1153d45122a7a99c238714dbac2e8cf411363dcce12d464512b8487bc266f0b1137e8937b9c20cf0521c25aa6e984b2c7b8379c49b974a226f3f33b0c4bd1d096096878ecdd2625a4317d322124de6b2f11d9b91d8fbdc41e522131d9bcfd8665)
(k 8 5 12 0x8d95646c772dcd455bac26afd8da8c4d46533e36af1252042d9920831d65bde6e4ac43a6b09232146fd929eac98d9fc3f5921873548890cac3f6573f0fd9f895c24ff4b5187b26ccb57892a447f1eb211ee618f59f9371374fc259f350f5488f59085b1ee3dd927f246a32323dd92af9ad2e3630d212434b146778c39ad7416d4b9a925216658cf9a91d42d35a5bdcff3713f9287f21c9bbde6a0b6578c93fbdc91c86971b328f726b25559848e902488899192065ec9578fd244408fd386972f519564149898648d9f3520a21c8eba4a0c159e7f0fd9f9319a882a273567abc9892367867504cf40a8e3715))
(k 7 5 10 0x77cd461558ab449152c23debf3522a5d22afd32c64b08fda5a2a57ce32514628e968a88dd2e6a2049a1126d28228cae50616812ebd4a489a902a30de4d49e8ba58814b8af25d1225a20e12a3109a5956089989c34b1226d8d93c848ab85a5dea99)))))
(br 122
(br 66
(k 8 5 13 0x2c442583230759099fa7c75a12b19ec14328997eb2428cc111653a8407775a7d826f8288b109519fc7593f8b8589467f9381ecff273aebe471d6509bd93530b18c81ecda992c4539320da9f264de81828b105d0ba8586fa9a2d4226c41a64b102e97e961b4dea132c158605d418daa10da8106d408509b48e135351426d0fa618da1b66a8313258d260a0da9907b4ca06033d25e20e964f48350851a849ec04404ba44d2d32fd64c6c20c9799e0a1198db0d621dc84bbc848894c9632724e8595d2167922eb19365e45e3eeb11f8c9de93884a44da1a48fa6cef9e8911748093d21d428b7ec6d92ab)
(k 8 5 13 0x60863a68a382ac433c67d347792584cfc2dcce9fc15223f481a45164155e26d2ec916215e3d5084cbac7eabd9228c09b92cfd92af091648f60b530933685d0f6174fd93a07490f6539b4ae1fb4b25c75a066b415021613683ad0640e47490fda49b4ae912064155e4ba053220493a5b0512e8701ee4f3d13d829b48590b2e87b51a0606cf1023d840cfc994bb0d422dc19e8164d3429a5f26d92eb0932ea4224ca1106196833249190659a4c9464974ae7f07f419050aaa140a8d632902e9065f50820546b1132a160891a2424a7f58a6c4ad179382e8ff279e882abd021ec4acff2740cdaa114e3bd093d92d588978b7a7c149f93f53d6f3d0f2fda48779ecda2c46d3287b13629cbb2f103a6ac42be4e4e67b0540a44758979d72d0b78293f91cf52209b97c9c26ca793c8c42cf74b57a65931b))
(br 92
(k 7 5 11 0x45c518ce146593cb9c25d8636c644f453ac8859945fb8949232166937150846cce73a9c25d06c388c1429e3a1170b444446571d5590312f80c2412697a594b81d444b8a5c951f55bdc1ef1f3bd57118c8a111d9286198cba9709fc7cd6a3738678df491ee4b828d6f2b8e828d6f71a4c24679ce25c8ec9e1202eaad42678d833cbdeea70de194979bd5667a2e0a81)
(k 8 5 10 0x26c8b3dc20b1f08ec9682811139e91f82cd5eeab0a79a86f0cea740a324642ae3f4915b47cb6b7031974da6f048d04f733cd60b1b14181905559133dc4bc1461aac5395617425ca6874fcdd02cb2229aa4a28d3d1b5220f784cd46d508809ee7d10e1f4baa11421f8b2284da658d86d0d63a92e1edee9924a85899283252e8a31474f3dc2f9b612a14090123250cbc32836a45425d12b213193889944a5c174554486f21d428b2022370114941523199785095f4be02991191dd42c38fbdd56c9)))))))))
(br 129
(br 90
(br 64
(br 81
(br 110
(k 8 5 11 0x1412827d29227e42c113e8d94167c041951e3187d2e47926f239f89f609552574d8dc44506425058210e8d8832927d60ac62a294c12e49e91695d649f959a0a7a6089f5c94453e6e456567d88bbc2e67a1073d228710d6b95ec9f93790914a24f5d630c4f52b2c359679868b13ec18a8f723e8b0ca1425d1c4b24eb0e0335276538875285521c444f206f35a5a9c358632d85516cae8f6787f13735a3c8889da2e6acf8089f0b94fb05d6504928631ee8f04398e36a5a691f304f78ed248dc54fb19)
(br 122
(br 46
(k 7 5 10 0xebb791f588d74d0fe7f92ea709f23ebe3d9094bb0c4386b3886b2c5de2dd1913e7923e47c5bcf64e1ad1577cfd0622d272dc3285718ce2ff2a658bbd4ec12429287f20c9ebbe464fd7d6492516f2325614e419e6771908cdbce22dd2746506c9a682848f530f63ea9c478fe4e92147cae22c91cfe927123e2de7e3ae4e838285393d82c9c4e8a123e8ba6c6652cf)
(k 8 5 10 0x11b02ddff2b5389d9ed1b41b042d88bccc8bc8c93d4e12224c38da3414e891c6460e2cf224b61c4388f2cf41a748c8a0cad2324f538491b618b70b7418831a5dea50a77f98d827d1196088ab05c222e0a4a52719ec110993c167a1fe631d75f2521836fa4c642aa1260c9c27cd6e1a68b73bc70884c9e820b63ae4ecf94df416c3895c93a0d9f054e834b3c4b9013ad3b67a3c4794d45475a2f29a589d58822e9eeb829c43d92e2922ac9c4a64699a4f092768b679f51b61))
(br 146
(k 8 5 12 0x46c968f20e95a328d85ab90f74f875a7e4e3dd867d14220d929d1116783debacf82883c548d9eec3a6911222c30f75362220e0acf9384385b8d91b34b3d6e1927b3ac64a5220e0acf4ed8480a6e49c5ba6f1f27cfa1cf0725d1e16f1f0972094f8fa9d921099a9114a632650eb5389aa22eb2094b839291cea74e9c4828820e782db4aa3ac15ce23da743d8a731cf612a121223241d193ac269a2dc4faa719829191de8cd16221ef19949f59e2330725c4144b8f709938971eceb8ca7d725d)
(br 142
(k 7 5 9 0x11e838f78c9c49d93e46d1f0116e27c8fd4c53bfe32c1119998f63844394eef8d93d2251941c3da7e7623c4bb0c388f69f95ae423d422568f08f8392f193887391f0711e7ba5e0229c7f9f5824fc60c6c8f8474b8571c49747b0c41c9acac9dc64e21ac9777a7d725d)
(k 8 5 12 0xef25227d1e3850950c64848c39a93510925cc6c380873917350835b8ff9ac24e150cf4708e18d982425d623cc91334d61271808c34248bb05128d095a12a11ce48e37015b899ae427d730711b11e5b9ec05c229a89272536934f1732b246609415ccf5de283611064ae9661d342c69a4a54d0e248e9b57a48a541c6ca08a7a6c247f88d5768248d6f20cffa69673fe52c18c9f413f275c8b903e98e833d448a4b3c1f692a107d1c53eb99594d060a251b6d053c9d9e5ccf46791e175425c8ec849374691510938a36da1069d1725d9ebac438759d4239ad3e27c8f16e4262a8324643894db4e2234479c4b628f2b8488d1ed1648c11ce2a6cadef49679f63305)))))
(br 75
(br 101
(k 8 5 11 0x22c4d4a580c7c3e94aef1ba59d6192b3ca69324659e1116194e7145867bd6525d1ea50e32294eb1ba4e94b018f84ebd464a224ddeb4313b0123ea57783d45d419c447542404b0d64e33524a3d51d2ebbe7e8713d4c92788847a648d13f9ad2e0254d6929632464253438c91c1eccf508a14fc67a3e027f928a523a4659e52c05baf70f64685f32492a7a7aa3c23d1aa5af83eca428652992321f51aa58f9252245c88b948a3d251f2b046a2c93c968719252919454a64ef5036a84fe0fa5d46cf59f05)
(br 61
(k 8 5 13 0x41c6d18267a0c849258f9f45c8e13ebfc8f24a14295c7c50972ff1013d6128f6188c8e2b94f8651ce3fcf43febf2b3d4a29922133580c659e5d12792894c942bb493889f8e8a746ae65628429d1ab99e8929c48ea4a2367ab90e2eb0714f8476484eca446846a3e125d679f63233c31a0c234faa718211f492849fa532513d9e717ac14929ea0cb3b2843186091a20d3acf38bd42e8399c53a4249d64c9429d82dda18831c4a3c25d6b10714f44f9f6322321f602c38e8389f64a11e808fb19305baf7)
(br 69
(k 8 5 11 0x286b9034d4ccf38a7430d1e222c3389f43a98633c42c04c630c41841a1a22cf38b744f877c95922332b61847b9c7384d68b198598c4f9ce23343348a1cd47aca69671679745c831a843d5de7d3259e2e43e8733887d0c6dd06350c84c929b3e86870510c3389f57207167cd50b0e26791e4d541808cfa1c664a2941c632cf6ebdc3d4e25c8648c97f98d4e1f4738f5224da631193e88c93e8639e562166d2167d649c45c86353a359f05)
(k 7 5 13 0x27c92a7a4d68ecf0929c59e9d0c1778710dd26e7bc647acee86c11018c9151f49fc05de0faff9db3cb61baf711d6eb04f51ba405121677bb740caf7a29750120a23dee7d8c89d13b297ab3e1620a7113e67c25d6830fa142632e962465ee1bb271f4378b1478dd3dd9f0b259251c2f527a1c33d1c2f5509125114233cf738c043850e2349db848fc2ca611b3f2e8ff1fef7389f4b6c3))))
(br 79
(br 53
(br 98
(k 7 5 12 0x3d47a97d16c11ec16cbe4e84f3d9445c817a471b8a9237a84a646f54e89d1727b28d64a59061eb3722b4b21820a647b4e87b8d8889eb3f1ba99232297073d62a5d45c5c39c11cbf074589d3d9f44de2224a3dc1e02445190f70147bdc1172b2ae22c5f9fbd4ba27b3f0f538ca53a1727ab047bb785f28927236e712b49c9e2226d45cfcfb05)
(k 8 5 13 0x1fc2967a8d212469092230110711649e7eeba6c94ba7114d27f0538838c151a16c91ca48b10593cfcbaf505b10d1e5051123e23dee20e7f3580b7493919459274a4e63dc7bc6439c478590cf63bc299de46a2c416729e907949ccba7d08cbd652234ba202e11c44f47b0c1c6de374f5758f51dedd53b047b8f621699a326d3747b88919608758d4243191190a9f4da7b23891c4438697151c33d1c244490c544deba39ce705389f423c4594e7a1c44fd167d0f247bae0a8d232257214f622ddb090b084c9652469cc60919388eb374759828da09099596cbab9))
(br 61
(br 62
(k 7 5 11 0x47424154e65d23e2770b8c8adc7dea202612eb4c22ce242caa09e830a6419c4476789d10c858612f8e2f569894bd4959064927aa597c5c8a7d367a8b23e4f65624e8fa69279195b0d38d92395c7e7f61116496c656c45a9e9b1162c141c49e4fd29238a1216509bb1969ac442c862373d4644f632e1048eb7078ec049e94348e3223e0f11629272326ed843093b4fd0680cf5a6f7)
(br 98
(k 7 5 12 0x23c609c460dbcba4ecac0e31d2c222d433d2e93af513f4464a02e67e5d274a7259e82d9749286085b9e9757253958a4ca5ea5114db88a76089595b7acfc7aa32c112960925106f59fcf495853a2d1f4d2e8a71252aa0c7125241bd4da20c949c53b4314b48cdd80911091c464a539e90595847c7511838dd13b550ba839ba8f13a8e90747c0632f7)
(k 8 5 11 0x23c2a85527a0c2f8f51112ac067628690ced1ed3041b4cba33c8d9a62ea0dea464cf02a90cf2831a68f6e96447a0a37483a3dee5889da4a50deb4d07ba0a4f41a74405ee2c51eddb088f23b0111edd20220ca63ac9d84c9447a524fca19199db3d6227453b042d84f41b3e0af52e9c424f092e88dc55011019e8f72c63b190471647f3cbd5a6a1092c242848ca9c8e7936823c41c5e324312508b3d8c822cf6222a9e5ba2228b94f210cf29cf41e485c9475aaea18c94e47095a331d399c4bab9)))
(br 69
(br 110
(k 8 5 12 0x14d25641e021734340423c6a5d8cc744751f11e41c45de47511222a714e7f6984dd4e478c141c441551e54d831d10634c69a3ca78e976333d24a4fe3a2e62a161889c48e24a8cae6964067a05cc566a92d3c9299ef51191c5734b1a65c8d350cf6868713d8e8a2cd4a09338ec041a7418e9f632f710b279377b86d0d48ca148e3f90127647c46c24f48388bb4e7b53232145a1c659e4dc29c8234cee7b35107a993d27b2b9bc44bb21)
(k 8 5 13 0x7ba841a91eb926e82882954990fe8d90480b0d4214c8ea4a217257ba3d726d1ea3d50541a74888be33e0a41ccf7b9f42e51e438f71ee7126ab99285366f3d21dea296a13d45b88eeb828829c494bd47a9ee82a0d3a2e4538717a853232a49c573054691128688c5433ca68729af70e21c5d6455a6106712359f053ed8433cf79a8d38e87f22f6d0f78c9218ac04464f710620cb74b67c94e20ab05232465a71d232456421c60b6d0a1c147167c9429d9e23820dfe53c55a73d5088acac3a83729cbed322a88842e4a8cd2e0acf3e8d31833733c29c2aa0cf28b8c19bcf4609538e8d394c846999e14ec123c15ea5d29647c20cf5113e9110be3d4e3592561c653436085385daccac1b51e94d0c479721c4da23e3246e3e7d8a9054448e88f8cc1deec5))
(br 117
(k 6 5 9 0x1254e9c413b05389f42c8f538b046e91a1f4959c48d82ae48089d92a7a4f455e8b090e29d8c90b0ba38ac446cf49293f93925a7c15ea0bb3d091c2633055c8dd20a17d3d5c8b96ec642fbd58283)
(k 8 5 16 0x1f6323160a0fb2b589cc529ee1cc1f65243588a5182b17aa0c838715c8f710a38c74238404ea5339974438f2dd5090b1052b24646bd495bdc7790b2c87b97d8a0da573889e8af158084315c939199bc2dba8f0f7368f73bd018e92b405ba3d47aa371d095c866edd938238db01256dd9ea85a60e2b927507182455424243a8e2c110e7f8848e4718a9b48d20e4153d609757247c1f90b27c6488a32f762d0c9293d5098b170a12982eae42e99e79a584ecd51d9086d174929078ea834b7b81c8c2509b4b70464f2479283691d425d9ec04208cf38867a850e13760ac45289d678c1a1c16162729bc2c30a035b142878dbd40e2d323a02404c5232b90f249e2f45858ef0e33f3048ea6a504f7928c18bc644d59f01a5b75065b)))))
(br 83
(br 69
(k 8 5 14 0x7f0ff8ada4628ff3ec443fd8275d4c3ac7ab067a3fc7a9a53a47c75cf48ac447591f8ac14fb4103fd3d90bd58250c69a967d1ee2ae11ea11fa9c154b3d83fea6f56092518a7a8d5410f57f8f66d8ab246996e0fa8b9b4778f2b7348f6a514d3d42fccca6cae2a07b70b1417ca58a9642e8ae6b9e9ee3ac1f6327a83ec6622a582a348291f608eb1fec12e94b4158a043d3e971512b8fb05c21fc3fbfc8352c744962a0fa95c54a547a9e304a288e91d3ed165621c2deaf3d8dc55dee71de107110c71d8c8636590107ba6c64779061fcef9090f11a3b7415c2e88a1f6824151a4f4180f9c4456566311a4ad116e93b53e4a4ec4066b4b9ebbdcecf)
(k 8 5 14 0x3d4f73fa3c23eb711f5bcad3a7311e378c90de3d51f05192790a177ac5a62c49d39a0c47860a744698a8f278c939937195171054e9f44691e2328f2fae446846d2e2b0127a1c62a22a8d64b1448e6e4f51a64834904349f54af51114288f8e962dd699ac5883060b3d093c164a49dea1e6329d6788cb04b10f213b412a884ac4e246b3d06eb11246852d3c8cc7d0e11a80846945fe2359258c8cdd3f91d1628f11f1bd1214b27163374793c8e88d649ba0a3054048e992ff919fcc62c4a51622953a4f162474c94e90c495927f3584750e47469dae0a8908cc1512c91bab1212424a7c6696cf39b2c529621e4469b446b9d9e33d1f23e1c59f570de18d121bcc547bdc8622482893c158a1c59e9d398a148c3d51a1c4dac922e738f70aa49646464be9d64b14fe7b))
(br 91
(br 78
(k 7 5 11 0x404f522444b0c679050b7255890124b093c8175eb29094a3b3f7aac467c14e241512cb19e52c4060ecb3ac414b6cf29867b2c658f54959e5b3e8690a6730e6eb44a1c7f89e96c33cd2534393f216cf8290723a67b2c46c14e24049ec15128b)
(k 8 5 12 0x9090547bd44599e33c4a60e9f95c11f07305eb4141882a24db3d08b8390747845c1ceb08632a0dea10790c0432cfe41821a0ed32a685b2cdaf53890b4158a20e45b2c5653d36c140def575a1d131d1968e887808d31178590c43810e3b21209b48d7a91b14d8cb4c69a1c21d053aa2cfa32c65a1c7f0fa82a2d1210c7d10ef51e40b26f82a2c2c51d060c55627d8ca0221c4390c608c13e91ab17a96d06a50b1216758da4fcff8e96d9627b151072b96c8091d8a9e5a634c7f9de3bcba731598e86187d58cfe7a58447e93056796d0e0f30b10983b2c5891f6586d85b4c45525588a517e4e4a53f0c6f51626d2521257aac67e7d6782eb4c15d1f1b0aeff0be67d043691e4247d67ac67a5b418318ec1d880cf4b71d10b82891a0f091633f8eb2cfea1))
(br 97
(k 8 5 12 0x23462b2c5d1296784f3e87f1c513211016290192bdc6e835b7441cd65f62862cf48ebdd12991ee1ef3707d9b86f2ac64be0d6993f88d374891ee7da3a9434c8e9158ccd4be42c3746d32c8e6f05d27ec5219190e12e96469c863e5f3c93f07137b3c2a71d8c93f4066acb7ba843766a474dd32d122323b32ccf0d39f9196794c67885a64fe1333d69a253a49483b8445b4c1bb35a98859e9bc0b985b746eb2ce6216dd232cb4593d1c25f2dc7c6ea2a4a5ea4a63222b591bb019ab3d428708ac666a4743d63ac542c95a7ae13c82bcf53522cbf8a995d164a42ea4f213d9e48769890bd42866a19f3531441dc2f52ecf4297251c21c5a6f59f8e734c939a72183c7445e6a8e91d8892513f69c75eadd4c9174dd1925280a327f34c739a60da6ed7c9bb4cd72101edbb253fac54a8f)
(k 7 5 11 0x85a525d21642cdb0505d90b74948f6232eb8e9bab11ea0f66d9e8f7096949ee43cfc82bae3a07922e8b17444a1c74928878ebd5ba99046cdc37563272d9111de5890e7e20c1ec8d8084697e3227b05a396c8e8b14063253d1129a535bb198590dee37436c64a19053de3277c751610ab9095c767a6ec446e91da1c6450e3290bd5a6a5)))))))
(br 79
(br 92
(br 70
(k 8 5 11 0x9aba47911988c1425c529d32b2964b94c3a9ce162928289ec063a4066ac1107289c4b60b71d05d80a9427a5b60a0335101464b64ac8ccee6f1135b0c9e85b7b87130515748732027f96c8d875609ff1526e358348d65b9dcf40eb35608ff38c14609053abde3247c7b85da5c041a67a74c560e8301b4be1b4d6c19e9d229e4189ac172ac15281b4be70e5415d824653d107058ad85fe3041c60b611ee82b16228b)
(br 69
(k 8 5 12 0x36b8482a4270905388e93ad5a7513f708eb0e33f829a42b44648cd0501a5a431d3a89fa749eab5c2390e23048c81c58319a59d63a13b350c13a8753ec660a15d277218c9f4369599ccf5c2ff20a0d33d4dcda1ec8c883a79d5ba23282a3a419a41ecd26d27a958756ea0f213e826e6d858411179ab744cdbb37909077b9d55b11135256e90ef3ccf6224048595d3766b119290b4660a1c28ccf414d4270a327d2420f61ac553ccf43d8eb3588b74274d21427d31c172a2751d111384ea8f0ef74a0a530da06d90ba4c1237117793970cf482a6e11e5b18288cde164549bc45de4a5c32b1ee3e880c947bc44ea1f44b94cf623a7527a6d60c6486a5)
(br 65
(k 8 5 12 0x8889d22add859c35920218252c063a295c34b09d92c143048dcdc69528284bb051824dcba404aaa5938c111f8dc55c33d13548d3a3741c60a70a74b61c30113a93c94f610152c2c52b843989ac0525859c3592466794b05a78a71c2f7062974da3496c5399e7b9e94c8e921889011ec445baeb938a570c1c1e63a237157f89d9a84464af7086445ba18546793487591b3ad211ca74829ba4063b231c2374e2ff1ba475ee82c44ea03cd0529a59017b8d31d1294e9fe07b50a43233e9291833d4d5d70508dcf446d5729e7a6d574f3112e911143253751b1c29d1c23e8e146c99a4af736a3c6e9c2a300ecd53a3c82d9ee6336b04809827b8dd9084049bc464b3d222dd2a83abdc1d4b6a10b67ba0ac1319754b19)
(k 8 5 12 0x4e9cc4643cc45ba3852b2431952a8c41ce222ae11ba5d3c96c7393d1e622232274750ba7195d3c4d53b278288b9114064ee751bac20b4f9a8cf22f5b20f2baf89e12b0a6cf939cc6ea0e10ba1ab7118489091d38c44f24f738ff0f228519388389e6225d0f2e104f0c6e936a94b67b0a653d378d86d1ccd641519444708532325d50cd4b608fbbc7bb86b65b5190747c739cc36847e42ad38cd4444b4c063a16d571d31156c2c30447dfe7928c8e14c8f8a54151f85d0cb640647190fa41d19369010534e95a3927a8cc463ae13da1c348da35820a5d39bac4142ec44e121321519acfa4f4908e150835b8470a0a714ecd470a0e384c18ca94758ad0e307ada17111420c633ce25d8487112138c953a7303893b1d8fbfcf697))))
(br 78
(br 144
(k 8 5 13 0x1073a414a5b67bd458b741a6f54142e869bd4708f55bcf58239d9e694584d33cf6a71190f6f5528b16e8a507f3c9163dbd59e20234dea3aa946eac4136029960a0c3048ba86f58e8d34c8aabfd35182d370ab4528a59285bc94d229d2309394d4b0b22c8ca4a49527349eda67d094ced061c2f5699372533b42c39c82466168b10642cdd45b4c2c64a41c58975ea3d63a35a992930c6996caccac56c2c859290e697609ee4e374208829752941b05464ac95c1445bd456a33350832dc8d9e71)
(br 128
(k 6 5 10 0x791334102967a6d7ab84146f50e2a0c64304b33db88991eb4127e7ad64276a0c1dee6f0fab748ebb1d14e23459418831d43751e4f47b4194d3210723107574648cbdce335)
(k 8 5 13 0x38438923589647084de7a93851a2e56c19a86d7ac2441923388698d39ea2c2367a836083dcac9e8424e28d0e253a2e56c16287d069bfcb78fd0428cfa2c4c19b894b1494cdc516537f388ff1d7231099ea537f41964a19239c845a9c83069a2d4e41cf5826d7ac141172b608b72833513f9acf5c214f2b414388f7379399ab858a5049c95d0fb5b20e8259143419c26d7ac741b6125349c9d64c9b43ea735d19e19e533dcd60a41535a08d307d84894ba5a68324648d417a84e54a8369964919ea27a7b094a0b3d52a0da75d58c949484687daeca60a4743d8f541a94468b341062a0e0a474e3296087b8a35bc743e86d20e6962cf41a69b357092313d3db4c3e87d828a56e83e87d3f87db8964828ddb89b67642c3d9b43dd7416436d754ad392a0c4edea52a3d6319)))
(br 71
(br 105
(k 8 5 14 0x20221dc28296c3d5c205745976031d1d227a5526cb63a43e9e51611d9296c438ad3a4f243ad88091d92a6c929258ea2def11050dee286f793c464a445d2385ea1e4939d5421ef250ba3aa87191c2f53889ec145690c7a84ccd6031d07ba7b1d8084d48e9b53616d3d56d6e4b119f9ec2b311256e7af89ec744ae0b5912b829254ac568e12d90c95c2c6e6f3fc3fcc335a79490ea6d0e223b3d3d974809fe5085d27ae13c8ad3d90c10e6d2d8e107d36c44a14585ce7a8b26f06579fc548aa22386321ed217a82163a751ea4dc49e172527b15031a9d16455219e945d256529475ee6d50a94438718c9fe1d54a3d52727e2867a0e26d80c75324749393d9bc844863a7510e990e92b9378c9c622dd)
(br 98
(k 6 5 8 0x39c6c468dd88a648388d16cc2a326a4d6022863241c4d602dd8e8838e26d88bdc4688b14428c6d424ae220e249cf54fd426d3d82891a710e21c4a2a14662b05)
(k 8 5 16 0x889e62a1be0e52899222796e9ac83a32384799e85b9c27d9580864d137018a9bb4f41cde4642ba8c4856e455c33d1be962849ac442166336a941d3254ca22dd9ba2c4541ad462dc648492b8c85b4188aa32a3236732cd35620b6b127f4b9488dac5014acf51ee1633d20b2b9398c938da50e02474a5abf2595895c1445cfdea7105b58a3a3764eefac96113d4ace72ea2a0e34f11b31cf421638a2c5b2ecae0aa10ef8aab4dd1ee1c5d7191468c8534c93d1ef1946c066a46453a0c9398c45bdc7512b319de0d6758c8f741ac4518832d9191ee6345c8429c5b3dcda0b6a330c054a4ac9392b45b9c389ce14b05369f43e92773c0457e42495cead24e50d273d9273eb743d92b45845a66f723a1ecda794187114b012dc6622cf)))
(br 127
(br 110
(k 6 5 8 0x13f1429e9473913d28e8226c8f8799eb4d6315282388a307d2bced63190be29d33458419e44da64ae15960caeba23ab13a46291d69cf4da043c75333d3a66b11)
(k 8 5 12 0x13f47c22e6a3e93614f45a9c48ce215d1a9b60ba429c1b54b4d6084866ea50e220d4a91b4cfb191218f8d39e93d47d5a29a574e2833044e44e6db3b3089da9a839e9867d8cc549591f8a90526b2b9e93550d1f23ed3088a427977cf55a14b53b05172724e54a1de9b91871619f6331d14e116a78292320b1920a4dc84da2aaa0c855a184ad16226cae7124645a9e3a16d191378c9f427e5b38a6e9b61929272a1c74508f22855d1b4ae9e4af3d13b3889c9c4fa0f67141c149b8a19e91dac93b20b2309b9ca94fb2169bd41ee128888d1834d2467d8c83d51a3dd065b0e2419ed460f6236732ea0c8ea64575092d92b04d9ba6d82426228d07b94869889f60ac5))
(br 57
(br 155
(k 7 5 11 0x1b5625696c9b1360fb3d46bd43694f2b628c2546234389f484ca60ac513d459113ea5c84a024181ae128d9e88b1371f27a08b36cf542e90e2c51368cd0e0a0daa10da991c35506f21820cb3050d3508ef45cf4ba569e5eac11ea136d318a4d85da2cd60226c26e32d3588589d422e42790799089b3a89b24279459a4518699e54e484c54dd6434d55909f622dd)
(br 148
(k 8 5 11 0x47450e0a8d0ba0bb1d4cc94928695384d5826941ba49282eb4d4e41449dd72334d06f510620c6922a5160847e567ac14e241c9ec4441b0532c520a70854e4ab11539298a589769a1e41d62e2c4feb718a34c9096dea4163225c8b959763a16279132265d248d626d2461348fa0cb614f1f1eaa5a0b57959767aa12228a99e0cfa0bd426682e919e31647071497a98b27288236b6c18b94b24ed30d38bcd469adc9e92769c4686ad2964b891c158a2c48d90593c8c58c459e7d)
(br 141
(k 8 5 12 0x314a7c8c80a92cf1de15a8d5669e08769c063a4048cc164e47458a3a5919f2192d04a6925a0a2e12574a0b6393860b4c6791a8ed2d55a7ce48885b94228dc258d34414b1a4c75118a888ab4a4a0a415eb4d052e9f59a4c75832b10e62917257275092b8e88c936e9060caca2c5469411d35522b1f49d1756cd4444e7468c5414628e92c9a43d49ab111d2c911162f5269e54e494235d2808b14564ad32fe4969f234d91533c5062a708d353e225122292c5d5a52c809634f31449dea44602c14185d31429dce16f2120d014cb0462895b9ca21e5c21065d58c542b37f93862a0d05a7c8d422c45b8a25051a588e1222b13686f2cc5473b3c4164e234831a705a7c8cfb3d)
(k 7 5 11 0x6b469e4af91125ce28b2022c42330975c8c8095b112288b4043d88b2e88b42a9c50e22ad908136026ea0c84ab66acf2221c546c5136588ad0adc464a8ec84e21068fcf470cac464ba7092b4151a889c4174e2485113eac62a2b41f6b67b1621c4c523e750b12cc94a29b9189b1164dc047113d8a92192ac5bad3))))
(br 43
(br 148
(k 7 5 11 0x162b71625d1365911a22d076089e9a4f52228d538990a260a3536e9136414f54688382a96c15582eb8c8415d6154b6cf7aa0cba710516082d9c438a32c1829071165f51841e7b1109b82a92c14cb14315364745d4391d1073a8839d4aa5d418c1099379b40dad39e869bd63a07b97cdb438297516a10fe41ce252c45d856e07f38c158a1fc508b12c9759e7d)
(k 8 5 12 0x50a2c2850b2b1423c962f51eb171622c5422158a143057aa2e6d0cf1b64a4fc3850f4b28e020db25132608db014d891d3d39246415a73f7a8c533c7a86f5088562946571d1d24dcd23045f2c40b33f2e9a50618a369a5360d360a0c13582404e936a6d322228c96e8b08a9217a93582833c8610de304833c93421c8b0552da0cf25d07f698c12325d458b14d9b5433d2920d33d2f84db05d22127087188b14a2246f58b8f7116a7060a2cbe8310e305ee74a6e028d1363a4d38888d174828c52ed649fadc45879379644d88b26d6e416226d8a89b13f4db4e4622d9e7d))
(k 8 5 12 0x2943a4a3948a370c54678d20a567a2d4233e83052121014d83ea6d06e98a8438c59a860cd5d31514a26ca574895add8b05b6a344460a52cb112b67a33055081a60a369c449c52b3e0aa10f649da6b19292b44519222f70ba469113ec158b4d02856282d264a1b4a494e020a56998b251237bc05362c4619364d51626d353d817cba850ba8b288829ef493ea8417582235159ab16571d2122864a28c6d11610e5b519d262a362a1ee4d6963dcb73ecad258eab4235a61168d808870a68d11ac111a5391d60c05361e4cf11d46b0477b855a21c43a6c14e6d9aa324659e8b1321b54a26e3a23b356784745d17d6c52c7da67b5091706d88a1414f11429327b628610f246b048494a2ea847b936c50aca95d31705da7a7e08d2dc7583014185bb84141a5bbd16464f6cf10e0baa152836a1c6f4d86d10e613db4cfb3d)))))))
(br 69
(br 144
(br 103
(k 8 5 14 0x1fe14b192172b82a845097214b1914ab9052a3e0aa11d8b98084a54aa1082a32a5508ee9a6d0a14c91152873a962b3d19212b28a3b26c648f8f795c960a9d0b99e855e9277a8477ae6568389ecee031d12b828ff28e474ffb6cae9623b41778a10d29d28ea58cbd446c973a8ef236a3256978888ccd47ad645cc4457e7647c80cf66a859018cdfc53632174f5778891748f3fd2d4add1de47482a256e42d4114b07a591d294a588f52adca5a9d0614ab928b1922aa08b98e8b0c04474d2b91cbbc44852ae4586be8f9598c1b6c225705a38990693d53b05474ba172dd889c52f43)
(br 82
(k 8 5 15 0x11f13d60c6c0d3777a85d1598fb2dbb370b744874b05364945b8694d912c320228c61a6cd24c90516f4344d7cfe24b0b1eb3d0f62dc890fe9b61a8c26d2e494538d66922444a64fe136464bacb1370b2785ba2413d829b37d4e3e2366f29a375ce8ecf4a377a748b9173d9371fd861eb3d10b42a9a28e22dda39530ef2ec74448f626c4dcf4dac30daa386d2eb4d423d469c75328f1d220c9ba9a509f4a313b3ec5632133552536d09bddea614e7b70d751d7a84ce3a296cb61c567aff12b4f6968c92b46453b4cda5b5192760a28b35445ba11f37115b288f9ee0b193848ebbc3d8ef8eb2c6e91223e161f44e9bb358cb0c861c355464889b488cf48c93b05107216ef88b768eb9)
(k 8 5 13 0x2b48d8a329cf2f534c20ea325e2ab92b251e16137449d66a20ef5708e114647a6c6ea74fe4952b37425dc24dd4722a6ecd4ea8f142414e1478dd40482d4c70cf53a6faf87a94d3784953aa32e66b0512e1c5365cb863e2744ebd51d0af9f60a475974d2328fc55fec30ea8288f47c4a4d2cb27a47da6a71fea30eaad8a86d0e9349f48ea243fcea20cba8ea8c8f87d2574b7fa9c3d60a3fe3a9d6091f28c708659fe3a9d161af91da5a3e0eb70fa47c39d3a979287f8ff539b41ccffa2ab62ac907fa85018e92b4f44ea82ef13a8ebfdea08fa5b843fa3f4108f5b895d7e232513a0cb5ba74fe4acd347c760e99)))
(br 142
(br 46
(k 8 5 13 0x30c56a645186d9e87fa0edd5742b457e7add4ccd6f208f29d9e619e6331109ca758a5687fd7482414dd16e28e72f51ea34cb74ecf4b22dcc50def529683ca6924a43e93525d4eff8cb044b94b51860a8c51add067782fa8c4798a56a66924a4114f58a9e42de3ec153b841950e20d3228c36a651e2db4b070a8ca7a5a834f282a5cf5258d836a3c75b1441b2c20c8c97d461667ac14ec0452d358d8f509729d9f4b12f053992b464464ea33d2e2dd4ec17f8f54647ac148c9197bb849f81fe7f4b39d47014e851c444b8e738546c310553adc70a0a202cb7ba651e7107b42d1912b8d83cc6cde28d1ee16191b1bc83a3c50d96431fe478e1518a34195d3210b8db0c4a4ff8c98223da6a7528a73fc80c6c28dde9ab9c3d52e257491ea7b85c149c8f752c6414e6d52a6a50c831561646453abaf512b478729938d2d9ea1)
(br 98
(k 6 5 9 0x1bc88936e70dd5191a5089b20e9d22b3570846a8e22c31c2182a7a590747c3fd2d461bc94c7e0ab716e9485b916ba17cdd1ee3d5366f1d61e582b7a489d1ba4053aa3202406966ebde6a99)
(br 33
(k 8 5 12 0x2560977abfe861ea2c9f421e864512e4388788a9cd20ff9587d8ca5ceacf1010fac11fe713a9c24943e925829d49ab853a1bc404da3de6ae150b0c328f7388405ef3565911384494da6e9259fcd586992167b8a73dc8f948ef8d882a32633bd72232b91fe6360843a363bd7221e6a2671936cf4f7888b92748bc645cbbc77877a9d72790b953a1c23e664fe6af780a9429434a9e32928892b67a1c4ad438a71c60ab7)
(k 8 5 11 0x41446d6ef50b75187d2e51b191721bacf8c9ee14eb934c44889822e66a26acf7b8b9172c146c0429dea29cf26191913af56089d23e8a93d52e7e8723225d87115cb842e66a1b44e9bd86a11de6592927eaabfd422845b9fe9cd746d06d5bd25ea5244f66b116e91b1bb3580a64469323848c89980901455c250cf50e384679bb017b8874a433e323d532c17f88323ea70ef0fac143b84468d343c056e0da539e4538e726e36690dd3c8ad43a649d8cf8cbde2229))))
(br 130
(br 143
(k 8 5 12 0x12ec30da2652e8d06d24b245192b0be7fa3497248a7196973988d34d3a25c9d12e8d5c9ec9a8892367a3fd6e23497172a53d81ed4b352869b89d9ab263214ae916ec512e4653a1ee7ab994b04858414647a964ba1f46f10a4d50b27b49289ed9e137494645cc2c4f5297f83e98d727b52929182618f73d4ca842e84ecd4890699aa6d820fa9aa165d5090b2169d0f528a341cd2e25ebe17c512866a2be5b25dfe284de7b67860cf4275127b4c83ea2439b056f41)
(br 146
(k 7 5 10 0x3da9c4c9b425cba1fd925b84bb0cc92dd9e7d13f6789936841b3c4c9b55da586d14f958a7353da742766a274a75b8a7264bb410712947d479721a44c94a628e25d9a8265373f33c9b9cc739864c8991ece28f36c44b792e42ca226a5d9f83684b21e6a2746d3790c53e5643854e175913f84cd4f65d6785d1359e9b53202a90c7b2e861cf461a3653b3cda8f2e54aa1)
(k 8 5 13 0xa1c447fa6c2e67f3d3d4858c126e7f8b92b3379fcd67a5b4a79ec8589962a848494d4f672c17ac6c608b92af49678c11827aadc306d214e5cda5477f8c10da5394da4a8414e8da5ae59f3506d4789950982c58d88d28c4d51ab90c58d84ba3572c110b3e87d2e90b0c58d975860cf9ac6c85ae54aa18a9371126088f658895188d53b1452935a7852a35735d27e305123049fc258a1ff39575963154e1f452a35733d88cac4e91e235fe142ff445153e88913a8f28228ceb13ac19bd7c51a2a26ca0a9d82ff5b85392e7d07da6c443693ac1648b92249e9043e9b42769e26ca77fb041f5861fe5d08f9e964659b4f6a1528a7cd4526da14f0914238db66a172ff06f50d5d4f1d93d28e14349a7ce4fb1b0fa2e6ba13a8911ab96093523c47d24a70b946851d1f49444fa9708faf88d36a74e20fa1b9ec3ea16a550cad9f19)))
(br 136
(br 154
(k 7 5 11 0x8ca34276a5448c34cb7494972a6852d0c95b9e2a2e422e9947a3629c1a6bac37f87b1d572a56eba48d838d349fab64af711a52830c439ecdaa51868d5c826d862e50e2e6e26d1721aca329d8a8d09bb2dd20a77fb2dba10b3728c35a5c7f8f6a75ca94d233c949fe54c46ab51b9bcfc46d0646c8f2368352b753245c51adc1adba991ce29c95947816ea95133d)
(k 8 5 11 0x20e9922429ae94688db9e7b15236aa89b1375933c74a969a12e6908325cd225d72cf0f246c44ce4ca14ed33bd72a528662a667add1411732b9e82e4fa692525ca95d21d2a0d0d0b4646194a294b630ce230ca55ccadba2325d2327d18630c28d9e753887515b0b1c5328f19e52ae64a53c2aad394ba495895cf51ab92327f8348a73cd34264d2711a66789738ae656dd22d748084fdcf29748e96e9333745c93f18638a3e9ae90a54795af72762967e264a514af74789730c69a95735d928b2cac2949992d7c4b89767932dd1255b8976787b52c6499925948dd272ef8db9c2dd2b9f8c36e8b71728d628990d6c5b8cde7a6d))
(br 154
(k 8 5 13 0x3746e8a730cc170c647089913a2369d4c8418e2b746a8d821b64b0929229c294cf2354f6f1ff438c8b9376b23745ca3638494b0656374569ba3051a37438a344b6f8cd2d46232c117226cad0a23485135ae5828d10e52b867a25273853c6d82a5056c6c52ae5828d74c54455c23ad3226f191619fa6430d4b159e83ae3e990ca7b3dc848a36487b5293d23e3267ea375c953a21c6f28c51cdc388a3449419fd149ec5c1329d8f80ff4b9eb0e2ea56e8f7053c644b94e214d73d296e95cc551b01)
(br 148
(k 8 5 12 0x1eca747cc3182b70db091ee34e9634cda1754216e7d2640a769843619b54aa174c9424ac91c21fee18ca354e2840da7da6c65255283db2438add5a13f56836b3c384daff8cd2d0e14b1907f62a348c8c9142cf41925738a1385250cfae8aea0dff19a59654628441d428f0a161a863056e0feb773cfdd3150ad3c8ba15a9ed2532534999929b937aca8c1ee7e30c4b9b69a2b5324644e9ac3fd464e96d1b4b388d30db3d216698fa0a769ba4daa55088c9450f741b6a8c439b49f93f11ea338d25c2f5)
(k 8 5 13 0x29467946186e18dbd4709ba384dd8dcf48b885a64c91931b7ac248d936539076188fb056e07fab47fa028d51b2453860ccd0e3fc7785d4e92b7fb0546e12024cc790ff9ca66a37081f4b21ecdaff10e1b5d2a125611b2b51b869aa57a9bb190a715d5c8f57fcce9646cb9172c11ff339e919232ff036b3e324667a30dfea103bd832b1de16f4960b9e3610b99bbc4ad82d35cd654a4ac870da0e295d2d1a5254156c6c15b417a89ca8e32ff648a111aa728a29e9b2b09b2e4da14152deaff0a79ff4baeae666871067f8ff468e73247fa343fe6611f4d95d2cb2a30fa404ba0a78bce51a202629e48da843ea02202e75291a59b8852b042e8fb2bae89b136c33fc3be568f186b936cf5c31527a7a91946c216e90e99bdb4db5913a216ef21c054a1465950452851a7e9daec059325)))))))
(br 54
(br 77
(br 88
(k 8 5 11 0x1c491a744b96e27c7c3a9295248d8834ecedd248d427f23647d439496d16f5d8c8cb236aba7ea124634e7e7d9ebfc3889dd1c38cfcc33f848dde1eca6a76713fb4e3632c3c8949c5a7197fc543be363fc4c9967f9e8ff14a7fdee331d079888798c8619fc9fbfe2a292ef232ff8eb743f83da767fafa320fe47dd2a52dea63bc47da67f8d8d345443adc38c441c50f6d0796e91b8ad6420b6d5b853e47058f82233f6995ccb3f9f6c325)
(br 130
(k 8 5 12 0x699c532870f52dd829d0509e53a26452c6c295829da79bca7892c467e1c53a4a43a622445a73f129919cd32529fc1a6b20796989b1b142285829d37807ba1c96429d528c124648ce67f1422890b476b26f4c843a748e9cd6f1f015d6ef546885904399d428b0c1bcf2990f746c82a5508a52641bd4ad3137379155b8a11ad4a4cd7e4213f9eb14534fa9eba452c643e98b2588a3c4fe564466e4d4aeca51f5b897272a3b2d4318294c7dd209960a368ece41e5432923a264b715360ceebb217a9432868d28e1835da18faa58c88cd5c95a6f3f1d35d1860ff4f528734ca867aff)
(br 67
(k 8 5 13 0x4694aff236c326a27f358d8a1c65fe1c438cfd1994b4c9b846e47114cb744043dc854d5289194b219492948c69cf49b87b9192e4553d0d6594ae1d69d9c918b6b770bd43589d88cb054a5bcf4908d38cd4d3a2de5247d3d247197f8990f54e89d37a3ec1246699235bb846e8a4b84faf71ba384faa1c872a0aed30ad738c18c870c66a69d1df1b1ba485ea8cbfef71d0d3309ce39d3234e2218675246308dd3f8ae8e30169a66c325)
(k 8 5 14 0x1c22262208988a3e768d125698d360a941ba288f515d2580b4d1e990809fc37a3dc2182c53ad0129c2026f70a228f46832e220caf560a9c929427f52835a3c5087f9ed1e7f4c88f0e14e88d4796c3291e60877c65c24f5b9e43c937479018e84d23b0149480929929fc2166a4464b376188587fa3ce31d09b8e301b0c9532237012372552bdc46c4ec064a0fea18a8ff3069a4948cd84619831b3fe6a23446b0c4c93392d4c4d5871b186ff889250a5508c30e28f11f3f8aa4ad330652e91fe8e87fc75823fc1ba858e9d41e66ee16189db4d232472949423e0e7389ebfe471d4c91f23a92c6d3701866f20d823dcec74addea2a6e9153a69e64a9d1a68e85386194cfe7903fb4e765b93deaff0d69b8509ed37658f709e35b0c3589e7b69a3d4b21))))
(br 75
(k 8 5 14 0xff1fe5b1de3a9626b20a23b01a985ccadfe7b23a3848f10eb928895ba43db84fac31114786b24ab9a98618c392c466ecb07b6490126b4711223cea8324e20335032c066b4b9f93f24282d8482bfe567b6785d1d4b926a9e91d47a647ab25960eaa10990f6cb47972414709d5425107b4793d9bc058630c24acf50ca48c8e919ea19ebfd63090529f4529722c4cb250a55cc059e11e4246ec65fecf3d8a50d63e932528a546a3c8e91a08580a354ab9659250b1b0cdc47cf6ff24ab961bdc186991ea8d8287f125829d4c35083fc942959626f251ef1f61cd41c47f4c9865cc74c980847cac326865cc642330b11e509ed9e12792c14c9056cd64a9965901069659f49da25867f10b678a511d1ca3e9ba1d96ef05d618531865f4c9c6423748e87175c642e8f661a856247c3ecf49ac04909219bbd5c29d)
(br 71
(br 97
(k 8 5 12 0x1073a4e10862132b8a9153a89ec54a305159908ff3a6521edc2d31428089ac051a0cfacc94f51ea8d0389ee9aa12564ad9e7ac860a26f3d20e1392eae67a80c744dc9cc767ef570a744f4839e5421cecf24e9dc1e0244474ca5592524fd379a89a9c53b0913541e021c6231d9291113788ba4a12260a0d339c75ba1ba7320b610b765d2c6ecdc51c764edba4a450c9470c767ed37aa64ac8ea087253d84dda6b91ce9b89bcf532e9888f51ea3d9fc938ad8ecf61445cd64d67fb4e4252c8d09d359fe02a5)
(k 8 5 11 0x2566b1ec9381b9ecba469191ece71273dc14e6cf1198e89d3d99e1bc4698c4ddce23a28ae6226b69a9442d4233e1203ac25430b0cf8594a5b418858dc85c9c8593c528e21c632485eb0511a07550a0e16e926e39c8648616384bf91a714e8e15689097490c2d425b69adc474c611b054853a13785c15421bc42c7b086859d49287b9e9460aa11218e87ac643a8f6a10a3d0dea3d4a32182a759e10b92b4c8cc447bc044767a1ef1d8c97156495c76424643dcf445492a573f69c7622b920a3fd217b8319372dbdc31b4e1641469d64f6a15289b99e27ed33d869a9480a7616651178092588b74235d64f513052424860af520a45d3fa58733dcde4f54324e9fc04a4bd5a64ac50cf4f57fc7532cb))
(br 83
(k 8 5 13 0x1bd1a43c6c53cef0ef609929d439111017a97d1a6b14a21d6216e5888ec451a47446b24c67f7f88d11a2354a6b4eb2c4953a0ff65c849b9d7111ce21c73a14bb055b8306330510e0df0509e8765a25921fe57589cc648a15283f890bbda6a58e91114b01468a123562324508d23fcef1de69d3c285a6f58ea948890e8d0635091ab11d8d30c18e8ef43a740e29d9da34d623ac12c43288d5c8a52353acf75a0c7f8653f8a50feb116267a0d4229473101649fd3a2e4629fd1a7b)
(k 8 5 13 0x3597e6e8911a17d358089fcd5c24851d1ec67c2c1edeae13e905424859a72123a23b3b9ac05129d07495a991d8929c48908bca6422c4fa485129d10b4c90b11d9e92b8a8ed62a139899090c947acfcfa1eb2144a75861123d47ac74e2ff14d58a0a4748ea7ab17fa844e4c38291d509190fb3d2331d2c20f2571231e4af5d50c95623d4e924a7990a75962428ebd44847fc4596ad1059e8ff8ea242d90b1d2ff65a9417d9627a6796cfa1cc25c85129d43867ac458bfc7fb4c8d094ba48d929379749b82194ac4e61fc464ea1a6612ec748e8209767ab17fa8506b7)))))
(br 44
(k 8 5 11 0x91890d05239591b257212ea8c256cf5187ac84d223aa30a34db05c2b714e20c3e8e74ea5e42c908f6589b19e4d91d2e4cf809ae7a748891fee108f1468223a16e6a8f80b3d468d046a9d06182e913a0fa9d34a3b214d8cb0fac114223a7d90a9c476428f698831727f827a6c834ec84608c19aba52e4648cb84418e74788923ca239d1d3ec842748d9a91b0a497e365d8ec0546a514e13aa33f84951b51adc15c8d1f636a7418570909f5828322a2950618cfa7fa9c9e925474ae1c49ebfe2a7f4d89b0c13293b434b91b0a5a833f8dc54176964acfaf522a3c93a1eb0ba190b1fe5b3ea0c8c83ebd5195289b24a496833f8ab2d1eb1)
(br 144
(k 7 5 9 0x454991a6a50b62949e19f09478b141adc5888910eb923d4a2ae2c4c93fc6d06a71829711e5c8b9058a3d9f0912e44b0656384a514a58d24992ae4ac73d5cbb1d8da8c3fe4613c994494a6487094a7d132733749187d6ec6c64857295153ebfd829b)
(br 154
(k 7 5 12 0x404bb1d37439e122148d2386ecad2516d67983190dda09259fc76de0dd95a4b1123a46c24a226e02374426560fe9962c76b2a310612eb94291226caea3d3218a4ed128f12eb94691b34c528a547b2c5749e46d829b4389b11a4d846cde5709112234e65cb04428895b8c14dd4a112c54c8c546c6d473d13f8d96e174dd4c86e982691bb0b0d35ca354ae9)
(br 164
(k 7 5 11 0x115136505ea8fc94304de405094c901528c570cf44953211b154954ae91321c31913341228997389194167bd4a0c551aa308d5393610e67c94a68accfe4628683152484ae12455198da8c14b19929418ab2d1eb11362dc52ae63649d3f46d622e5252642e6562658aa30f59f895a868210cdd47ac6b238450446ac54e247012c4c5519371b11b309c246d6216345133591a6a518a3c70ae67b1d)
(k 8 5 11 0x2cb25324a51362833d8a8970f29b23632ff097468cb43ae4a0892b762229452b2da68f069a3dea4d9620ff2b2e4445fe295733f51c742850a56862a8d1a3fc4b9cc20e368d8a852d34505631514a46d63196e841a949907f9fd46c5404528a558c64699fe8dc567a1397a9744191b0a546b4d4e4b9373d08d6791914ab92e84c9732b62a8e3a4f46789721d73111825893d34c519363b6ec644d9a61829b7f8971ba8712e8d5cc547a8b95644ad9e7951c76ba45)))))))))
(br 86
(br 69
(br 100
(k 8 5 15 0x32c3daa2a0c9453bd45387b25c4b9293dd764b091fe1317f9ed4e3fd6f150dd14a8d7a84ddfa7aa9e360e67b0f64b94a8d14932ddefd07f2354edd8c897212e714e7b928929259fca44696f1b143948b78c8a1d0662ff8aa1c9a818cbe8d628871370632b4997c3d915213250f74f508e746c4666f4f989150a56ec643dd3c9314b17a59fd1f328dd0f60fea192c2421c3fa4cb24951747e6afd4e88c8d61ba28c66574b232465ea5752928b117ecddfea307b2f94e26a71099d14e36b13598a95baf71de1de7388832cca136ef3998c8da944dd4a2daef39c45ba495292324651f3dbfe2b21)
(br 115
(k 7 5 10 0x531298a9949b94f3d13b47ba47794e4ad3d22e45e7afd11a263175292b8ec553e13377a8c3bd4aa73289f2331d12b4653d8eb853ac11293e88d53853b849308947a9424d4e6514e8d14911f4d8a9e67ac5)
(br 110
(k 8 5 11 0x518ad048a90b22e419a937286368b73590c4438931475417f9154d42aa2b3d88a341447ed26629089acc63a2143abbc1faa73c8c44dc5b51d3caa86b0d7359e85b90a249a86b2342a9e67a1d47990a7e22a524248526087a0d2dfe1248aae47e9157f93d3f4b0c5573350454bb4b7fc751a2e44dd355cc8622c109ac649ac548ac751a285119e93a021ebb357fc4532484234df1122e8e9174766211d4d69651246321fb3511969abf5d88bfd4acb)
(br 105
(k 8 5 12 0x131256495334110b4f85262a9f46842dfa6d4c85bc548a8f6cb27d4b2914e4c8ff4f90b1c56f1d182304b7468974c865a7c4c63b1523a32dfe29d7311528b91fa465726288f196609763aa5052c758a990de1958232d371cd8a3848aa4d728d35cf48e93f3fd4a2947fa4cafc95722651d09ba7ce61bc991378ca7d1f1162bdc29632504a78f9822944691f53adc47d1a4a49ac453153d4ab98aba47f953385114f89a8ca3ca2eff528e10ff7a8ff8e87f47e0e9922a8e89b9f5177fa95961194ba16a55c892a3a3fc9f475c3312822648fd064a05daf9fe3b070ff0b98ea3c9f3ac547a88fb2c32a9c41d1f252ea956f21)
(k 8 5 12 0x54e424d5faa51539a845e52a57eb2c4d5323f54ac505d659354741265d7fa7c7bb144386f45dfecb5287110f1d4444d53a3fdeae126e38521475fea50937b90e384f70f710e7be54da3ca7d4ab9070cd4b94f83dd0c38686b952b2d2e14a10e6551bf495a6e311fe146a57e852a7e2b4929e46cff4f8a5a8e3b3529e27ac1253153991f0f6246971b5386127ac13ac32a966ec51de9b899bbce64d5377f898a528a8609155bca692ff3c8974d47ecdca298a3bd6e732628ea2aff9e85f3fdeecb07fca692295fa27cff8e80ee51bac566a4a51d0c4f24d51f222fd283152625062aa71e4659c24f9ae7a2949f7bae51b19)))))
(br 79
(br 105
(k 8 5 14 0x12458a142154e1624694447e2a7dad9cc49d370a31f454e70b0c22894a368474e29314a1e66e8f9088f11e4d0a284bd5d2214a523684c543693b255896c4684b838a3ab13dcc27b26c2426f4d925fe1ec3ca142f9d2930ff428f74688aca53749c2446d0aa70f608dd262ae94683aac4539e50b173984a527212429b9bb1729d3ac124a3063a10484a6c2165f98945929090db2542e6e7388b143d8a0c54dd22b213f92926426e2ab114b3d22e265377ac84f20db3d0feb11178ac84924f449632b1135708a70fae10a2494f6997ac853acb)
(br 110
(k 6 5 10 0x1ec9a88bcd5fa126f558842cf62212e39a4c8e946444e67b0a139a6dfe3d53ac10f2428b1222993f87f3fc994eb2c1ee714993a0f27b12624c533a9cc8c89392a762e22a1e643112754eb9)
(br 115
(k 7 5 10 0x22a45d1d60a8c589360b72551a3c1c335053b867a51c75820a78cb858a9d14a49888a5c45e6a1e54a7b9e88bcd43ea2ea55193114a7924c84853b853a24d4b3d09d9ea624ee32213351c34b3a88ca62fd52a8e3a5053d2c44e8fa42d623da5c446b6144970a57e9841c52e7d35a8e4ab9)
(k 8 5 12 0xc532c65a14295c2236a51ee8497e6ea31fe5c8a3a78a37e839bfc620de316131d23a52bf44ee8294c56920e2a317226e5f628a3144531ace93a9ce6ac10c2305360fe0bf0951cc4cb06b51b05fe5c8b9109519117bb14425262e4eb8e8538ab04e7230454e2eb3987b1150eb0938a4d82424849de9dc55255c87148413c5f4cbd43ea2a92ae5962127112588d0c92a747f89b9fe5f0e23d66e3f53b330ea3fc9d2fc2526c109ad0e12cb2120fafd528a54ee2a1ef11126b11621e4c6a592ae6329718a07b238fd454facb09384a5dfe478ff25c5f22e2425549ca4439fa21e2a8d13770b14e6a1))))
(br 54
(br 100
(k 7 5 10 0x48484ac44ca1c3d5324488911250cff311ea3dd122c50f3713534a75962647e9219aa74328f54c8fd4ececf6a707d358fd1fb354e87b9d7353f4f51097fc54e69710e859623f47e9fcca2dc3de16589ce523748cbf53a93)
(k 8 5 13 0x7d425969701ce232503ca429788a9cf64445c91988a5d96cf0b906b2e51ed35386f14ed30f6739293c9117bb148590e34dfecb4d80fa6b242a19ee4ad311192a161ee392621ada7255cb2d2ea510e1ba6f398dd1ba50c75fe2a3110fe37b4d4e4251d38490832c94eb849c221d0b0fe6e9ce23374ba643f865a9474cde160f3238e9ce1322d85b8ecf43491724a70a747f8a17a95f4464a993f91b42c6310b9296d1f2110b479530a14c89916d1f0b7aba5a6b70991fc9481fd330b7aba5a633c39d9e9d1ba2766f69bfd8211ee762a4c52852b3d2e2945ca5e462644b92685172a5698976e8632127fa4c29cf6cf03ca9dba07d4fcfe9b69b2c34d4e4243d9dea7212d30ff53ced2eb98a9370e64a5324eb4c489ce16e7f1de9169a9c10e69c445ba44426469d65a6c948c64e82adb51d42cca930d67ba3e67a5e4ab1))
(br 59
(br 81
(k 7 5 11 0xf72c47fa4c294fa848a54262a47e4b2324224a9358b7437562384875285296c49bac589c2614784454afd133529271d77b9c4252624c2e54a7d9194224dba1c23ed6c528f66b1293e8949f68e99bbdcec13141549d09a1fe4b4b3589d758f712549a3f2922eff30875d4c949fe4a66b1529ef50f61fc8a4fdd61ceeb27e5f49c9612c9)
(br 75
(k 8 5 11 0x4243e9fa3bccf398b127e67a4d3a384709f458c7424d198ec241bc7d37537337fb047a8453759e485de0f2ef948fd4e87b21290a6dfec912624c8ad04fa0ba9308cc8d1b158491513d46885455630969ae4648d6454a51f8de0df5f33c529ba799e837b4cdd7b88ab243bd72a519e13b5f6984f1e43bd3ad37aa6642cb0ea48d4a33c69ca49d4c91101ce225d67a4c988c6a55c8731324253b2164884a748fae464b3d6325)
(k 8 5 14 0xe61ba734389d1fe4218250c7464b75ee9311a1eac9678b11725b0df19242243253f53ac9658b142ceb19274858b24e69d11a589fd262744ea427497c65a24475ff0911b42cbe3f5131713a90887250f539890bd512990d22e9157488d243072da3c22515b0a7e85a4da6b711548996125823bc7bb1542424c50fa1de7d8d96c7b8779f582730f762a8646738f739c62a4c4449a2228ebdd96991233f9820717fd9c3fb2e2ab16987f1fe73213150df21648751926318293196649bc13f88bfd96996e84e894bdcafa46b169b2c264a53c91148ca57bb143f8e64253a3bc57e129d90b264a9b)))
(br 44
(k 8 5 13 0x1f4324de162910fe8d1cc76a707d1eaa5b3e7e3f49e0de893986f0fa2d94339a1c47ce13250e52c852ecb033e5325079648c92c4c239c42e4ac984d0c468ff6799211ef524275848733264a7d4b8c9125a198a7f1ba22a7d91a9647e560fda19e47fb06763264a97539ec5b8a5326661629192915193255384dd4269b2c43869c94f6c910ec1b784b8b169b2c0a6ff528b169b041fdea29642c93ea6c3066a628c146e2a3164a1ea5ca3c4798b2501fc7ba5ac5ba4753373a9ede14a4dbfc52ae42da369198a8d22a2951560852c7572e73ea8c25d721bab9324699ba5b976424844bc54b77493f1bb2b142c551890923374a58e8498aae44eb256293)
(br 144
(k 6 5 8 0x246b1136cb14ac108f518a75c982dd039a4c8624cfe10e9b07f8da9dbac907f1835711e4cc6d4ed30f63fc385fef56099214aa724ac9a18c91a684ae52697)
(k 8 5 12 0x12523c8aa3ab911e5cdd4465361ba2c5eb1913f5cc7525baa8c70891c568248c65c949988cf488945222b98aba423dea23e4a26c4992eb923e2a294e11098d98250572b15189b09325e2ab90e73ea3c8a8a78da8ece0b946d6239cd394c55d23243ab7458bd42c5eb0911b34d4a26c3eae44b8e795a3d6315162a08c9398a32563dac51f251722e4c55189b276931c223d634d0fa6587d918b94996c5c996879ec7463490539ed72658438fe88b7421c499fc9732c9562465d22931b2121271d738a76eae48883ec443e9d4a57e87f897a4c65eac114e50b15464514a70923628a742582048a3612b932c4d94ec111b53a1262982a39e8c11095191b529725bc55d335)))))))
(br 98
(br 81
(br 79
(k 8 5 11 0x11b1168911206952bf44a6467d9b90122e3eb853ab90924493ac114a4488911692c45720d288ab34f0f59aa648cc25830512b212832d80be12449065b2026b6089113b010fabb89d1ee7d2fcdc4591246c8b41adc11b849cd0613a8b26a4d53b0935b063224423e6f1108b3e8e222eba10638c548d97c8984adc448710e2934587108938a329384b060a8d08f1dc274b66b48898c7430d251d523050ea9e8891125b1f67e1f47545c45724149bc451d13a7b1194ea2d82dd)
(br 69
(k 8 5 13 0x2fa648b88f30438492b75283fa4d4214f8d94b53dea1291dbac3c8c2a59b87bc04a14e9fc23ac15b8c11359b99480a754b1f46c6415c2badd1a294c30c152c75252f84c8b7419c44c94a2951546c44a13f8a12951e4d49ba6430d12b705f4885f1074f60a963f050fd23e8dcdc8da753224423e328dd2c8f85f4e96c48848dc63211f1947e0223c959fe23372620bf3705f9f91e5b08f99a0e22b952b7445dd6528a57e83fc651f11aa76e83dbf453a345092b1eb379fa3e26f2b14b1f7e996524a5051134914b8a8f65287bcd43d95e9a8d14a284ae0f6a7a4bf42f89b3f81ee9e8d53b76362dc5f1099a852c062e40470ca450bf6321a64a7f202405ee0ca448be9182c7d3ac9)
(k 8 5 12 0x990ff24a7f0fe4067e615b87f1eaff4cc741097fd2e3a2e5296187fadc47b0dc222ef51364963645172a541c643e89d09d9fc9475850cad261d6a192c756e1ea4ecfc3f5431d11f2f87b23ef541b05322dc89122a50b77e88f224baa161c14928c213588cc44066a9d4c8ff113051354fe0a7513f1ee9624488ae44451246d1f48bfcb6a561b740917ed244ae3288b75fe2242458644bf44d475d4e4a20a80bad329d5bb2416f093d51a26414f1b5b853c6d331d12b46d4e256358f6a72ca36464444dd3588a65baef)))
(br 130
(br 83
(br 69
(k 8 5 12 0x73bac739ee9ba9450c698ebb2cae8e11ab7192dd2966e7f2564ac1433d9d8dd34e576f7b8469256ec449d88f6e8831029360c64319962e850c9411f519dc669a13d36c644ee32836092511b196edbe6e9f296275371ce7b4781b5ba811ba3e86ea053a1a49b9377ea054a8307108dcf4da414088dd4c4666e566373d2ea84298ba0da5d6e852c6e2a8d4fd3c8a935496a63d96e13740b744ea0c9b8ae45441d0d02a1172175ba8d4f87ea04b94944ea7c64a0c4f91913f536595392cdd4b1f)
(br 64
(br 78
(k 8 5 13 0x16e6f1966b23e4fa0c9da3a4f53b6e8399ac377032528841a6e860ff4f7594c8e8e720d821ce7f7597454c529ad96325066726a9d94d15337a949da7e4e3043ea7e7a469ec7588d7f8cb8f94b928378f6eb1069f27a30632ff1231cd96495360cf352473d3dc7ebb291298ca4a0d6cb19e6e232cb14a9b24a7b8f84dd971f1069dc741ad961bc733da7e4e1c51a26f252f21e64b4d06b4f8ce4cb7427e328f84fd3d1f2cb0429a9eeb0ff8e8234d6cb4fc8c27c990ce833e850d3c2f8e748d3279209ee7b511961bc37b041199d9bea68d9ee9f39)
(k 8 5 13 0x3d47a893d4cdf4f11a193514cc7c7f88fc96a639c9f09e739a68f0ff4699cd60e727e6edd09eb74d89923c47d45d69114a25652dfa993d848b74245ba9911e1397a9bcf6a5a98698ff1d66f4da947fa360de1c63e55a8a663a3fcdd196a1294889a6286374f25232d4247dbb250a54a5a7434f93b4ac8cd1dce2644f89f4cb2c1ba9f4ca6e6e1ea6b0becb09a7a9ed1a7f11da99374c88ea6423a5d4c9cc264de4666e677f8378f69b2dc998f86f09e6b28613d3ba79b4418550d74f289cd3ec1))
(k 8 5 13 0x15120d3dfe4dd1f11126c10e749852a3cfea114a33852d4c3786f39b0e3e30c379cc348930f29b0a59ed766e26cde14a694199dfe1a475adc13dcea547a4447dba23e7b6483db054a29a7b0f6a52dc69a3e4e5bac3938e71ec3794a1ed42c3182618eb26dceb79ea747a8a106b9b84f34c44fe07132c7c419361863b3c883232aecdcd6ff489390baa11227a87b8f9c53a8d093974993984d5327341835a34888fa6e899509ccfe4dcd3060d34a2730e2232dd9b9266b04c9f4ae4942530937adce69b488730a50e73560a0c6e842632c1419ac234e2cb0e6389ed3a9f)))
(br 91
(br 69
(k 8 5 12 0x1069f07f4789d9dd7c39d4a4e89d1cea5478889cf2bafd1c39c8d265d62254a18688a94295ce85bad1e21247848bac84b053a2567f0fe8d30d4b190959fdcf25af820cfe494914469aa50838c89b20c38a328d84b053f3711a1131b23c26a044691d4c9c69242484c466e15c795c86093e8313e52a34575071d7a89f2748ebac1e43c9073d3fa964b3f14a304de06f4e9c43f8714dcde916189f4541f53e488912e4c2a510627d7211b0b9bb06ba27c48a964b1f)
(br 78
(k 7 5 11 0x8ea043c87940b2c388e71e5029302366a4ae46935c99608911e4d9bd1b3732cda1cc711bd3f090e2224de26a9ec6c39839cdd2211e8d38cac6587f9a93f94c7cdac32be8f817542eb14a9b9f91f39e6a1bd3e284a50a19589394523353691d13ecb23a4f91d9fa4c8f91f37a6d0325)
(k 8 5 11 0x1090de1071b84a2432cda8e86d20d1a11d758731969f36cae4aa1047a6e44c4586a51d61d73f47e5220d1f8d82ea0ca891b237f89eb2c4190965a253e0798ea4c8eb2d029914a4ae462963e1fb490fd85a06d61327d0f59f92b7fa344688d38883445366d04989391cdd369f8489f0ce8913e4d9b44fc2c7f0a5269722e5371f53f190289053e46cfe27c8939c7d8626c47cfa9f07727e9b3ebac42d06a50de1d51e21683528731bc40a4d3e47ceb11e27cfd366d92a44475fe1bd061fe8d4d89e96c17ce68d14346a6c2525d234e6834f842e535d06f1cd3f372160ce5d7aa0d32c1)))
(k 8 5 13 0x1029b11f0679b8618f90b47c51ca98cf0b8ccde9e6f4d88ccdc4666e41a744186f20d434091932c8fa32834ed3d3e8b222274496227f3691111b85a4426f113f87ed2434cd72529219e4b39489b51e224912753e13e32c2f8df373289bc2d1ea106f9b93219c894e892a748dc2c4667b3747a449fa520fedd8d86508f12cd4929b66f1145b0c285374583aa842724488d6ecd53a0cb8f97c8f26b1152a2d8624c0ea6b49a346e87d3764a8486ea7f2505f46c25264fc8923d869107d918b220cc39a839a6a8d608e71868d48a743a9224d4a7cae2227475388410ae97c34a3e334340893444388d61c4fa812383986e96c5338a05424641f6223054a42c15632dd1ba7d4093c9a88dd3e3f15418dd30450d834f232298d208b2b38a4c409190d34f60a94849354548ca4e9f1146a2d3eb9)))
(br 123
(br 83
(k 8 5 14 0x1174d29b251962469d6483d9169da7860d5446c8d373514d6ec6c4fa4a09b46a7e470927a0f68d32646116808f2244b21ac3f9168f08b20d1a6724e20e861049d9e9ed02dd11a49ed623516c90f61029d4fa9e4dc9b0fe7b22d1ae1a684ea7c488369ed3ac91221ec834e89d53cda1069f45a9452a461742947b41a469d7089d20c80d4c276a6c91360f64d944ff9ea7dba8119610a612130114a812492314a7b5086b0decb09d529ecbe17d168d9ac64122ff9e83ecf53e09bc654a8f0519b9194091945a7da62459234ca791ba6c64918858ccf51b1107141850c6c446628fbfcfe29a7b29a9b42841c64d34e87b069c46eea5106295a6404a16ea7d1607f378339bd868d099a0eee0fe6f24e83a6a944eb0460b4c8c89b808b98f9ff2328a13645d4495d169a2147d4f8a5133a6d1426d3e8580b75031d)
(k 7 5 10 0x1fe3fe3277232475fe103194d66e6f1069f13328a9bcd48ea863213b1f648912364f47f9b93e8b23636b244f88145b4e22c3116234889a6a50e114b1d2fa85864248b0ff70a7422e221869d22e3a2330991a347088b8ea8445b753eb9))
(br 158
(br 60
(k 8 5 12 0x1a61168319e3e137999968d37a6c408676986d204fe3743697c2e9fc4c88c9ac8c97d968145b0c1c29d11d23d0232d4a8b61ae484826d1b159192730c61c544c4c352ca450c7424d720fe6d30d963fcae9fc1fc8a8ea847fa6d06e18c84e936c322c4e89b2c88b275031d125529294c8a58cbf4709254d8e108d3fc6d4b1573adc4c91d2521163a996988ea65ce15d91b4c7b4691d4a48d08d73b84b212673b847aa9e47c8eb4d1b060c5e53373283dd3ce15ca94535222e4e770a3516246a6a447f8c35089d698acc5c535df1b7388cbfc91a37598a850c8c13ac3aca52d37aa94da45411b238a87b11b2324a30dfacb8cd3448c53eeb4d09ea6a7422cc32f9231874d3d8730be8b2c97632e114d468ba60869b0ce77e8d314546c8deb290a56e8e14548a10aff1a71511ae1a694911ad37a923246e14ec7502a7)
(br 83
(br 70
(k 7 5 10 0x9d48c429173f91713d3a0c240c75a6f50dd39e36474a6b9d16144a794f9ca05a71514f9aa2b091024889f4593708b1edc34f9c8653848b8e19ba36811c29d0e73f8814fa2cba19c27502e742c6469a464651b2568bb4c9da9e8b8d3b1a2c8a2143d9fcb98838c99c8b8836e9ce8b2ae8bb4e9a0db1910a53cff232723fc8b99b766f11)
(k 8 5 13 0xc13d9174589122e8b1fe9d40a943066e1fc8ba2d4a38491a053a9f09f2162246c9d13e9109141a2d4a1fc2ea7d3245441833bfc9f5c53a0bb713066b191574aee645e4645ca510a15ca8bfccec31177e88f1fa4736a7e6f1129b1d40b7422e47b75023d445c443f8536334f40b0c4e830c5d161167d275031d5287f08bb762245d86246f58ea0532d30309031b0a246dba1ba818ba64fe03f94636a5a692922e60a949a9c2204204e1479fc45b054b1913e27c3746d479fc23dba41a2d4a0dd409fd321b49196d08e5d6ea050b119b860a048c8dd40bf491a6a408c10ff3b8cb853ae7))
(k 8 5 13 0x9b1199b91109e8d465169f1224593726e8b8884099c479174088f2aa7c22f4b4793e27d027f098c5cb8936818ca7428b4b8b8478ce919b82dc5dfa0672ccde228b6e881102368774e6a28f12b8886f47833d4c4ae233740a2c7ea75ce1b44e5224545d36a3c4ad024c89d2e86f47a2da6c310922d8622c37488a348f45b0d4a23c8a845d5e6ec1045cc5c29d2764588f174c12f87391a341f53ae713a14a9d8b88ca7586294811021a51ac145b753eb9)))
(br 83
(k 8 5 13 0xb7106a52528d11a7b0e230d227a9192e47f87fd36621427b94bd43fd1a5cc54958b9a7c954a4ad17122f514d7acc4488a7c6cff46c55926d29a4ac93738936485b8e73d9fc73a36ef5287f1ce2b94d07b73ca62aef46a2c8b8c30fda4c5dea182fd384618529bb37a987b22e1ed86f546d36320c9a4d3c37885399d61de8d192e745ccca29de4668ea6cac7a8b0cad19b4834c8afd5c8a6cac24cffa6c643fac2bebd51b298a88ccdc4de528f29a53602ef13a9b861174456777d64d3e4a811338b8f51bb2b0aecacf67f7f84e9bc4edea11b234e9fc5248d7a891c048d4e9ae9e45c8f0a53fd3d171d)
(k 7 5 10 0x1d43766e8147b0c1758649a742e4224d65f1966f0651f6567f61a944ac262774eb26ba07f36b8498a3232c8db9d161fe42e9b1941a962a42d4d1864e8114fe8352c644948aa4a8b5289327485a6652e724a4cb25fa143090939f8a58ab9c24d3a20d4b1924620d4a24d3a75a0441ca573a2e3ab7))))))
(br 92
(br 110
(br 79
(br 69
(br 136
(k 8 5 11 0x99917556423be3a1549bc2c719288722e43c8442c7b238e2e99aa0441d063a50712f2b408909c4ac90b4648e28caa81928b2bf4ae95db7c660a7d137358f625d377782d9ec419f49a9fa892321272b7e90b29cf6793186b1e4b79337f9073d96c3c886832aa9499a6e0e99bc2c8e42d062be95c2c749b4748778ab1540e64233053893b77d769e0d65b20c2a26d29f15298712a25b95ba42d94f4648e8ac149d93744c866a751738a89fa2e53cabcc656539a8a0cad1753cc19e85969f3715cae95d4989338c660a8d)
(k 8 5 13 0x43c543890e53c90bbc71748710aaa3182b0c84238476088bc84e315053ca64736ba4ea2329ea1c28845358c60d222d8502e946cd436881928c1204f73a8ff13d46b04409213e8ff0c6c13a90e2b1d112398e21548c92f5f3485b106712ae3069e4891cea4747e8a725283190a2389a42d91928a744487128891474b62874f475210f25066f19239d41c453a78511e4718ca3a8d4984bc7c38c749a9359c83e9fa51489410633acd5825748f9073538c65fe4dc8314c2995450caa710a6495fa0fd9ba8e3220ce22842991c10e4a832a9f40d7418c9494ec3590719474a638a3503050a6414aa20afd2160fb057ec951d509191194790ca198850e4b0511934cd449616103358c8ef7490e42a5))
(br 146
(k 8 5 11 0x552c69f85540c4418e16b111522b418590b27e3bba622174f71027727e7b94e0a7d0878889598dd24167e1022067f052a8f27b9d47b9860639f94d4a059528a57bc2c3d8792e91c41a3a1e622713ea5c20440a94d6222551ee156223920afd0d6888938b1444919b9acf27bc64faa3028a44aa1065338820ca67191828954288ae710750e938a0cb64b94d2657429847d0429c861613b82c8632935890b5747ecc48c849ca7052ac854a9d)
(k 8 5 11 0x51a04618c351911aa9d41ed624b8792764fd031110b9d93b51ac4fa3a49f9d31127ea321661b04ea13161a7ac12763ae9e74c44608c343d051b15232908eb0b6c34b8fd0fd889748e9fa88ccc8c9199b88ca2435a04b6c351a948ca7e0e7634fd222bb194e92711a9708d9b94585a449da0875a441418c9ad06106553da754e11c8e88ccadff4b25623e7d8c846c44e7370893c92152c2c4767a439274491d2324663b7112349289373f49dc9eb25b61c1475844c441eca241a05821ec4854b190f61cd07054e93f0909d28339840c85d6204a10e6889d4f6c10e614a83279fa9d8b84e9cc5191c2389d39c2c9e86d2429d4381763ec14496c518a12568f89d9ba5e160c13aa1c5084de0ac144894b7590553a9194e84693739b049d85c5d8735)))
(br 82
(br 69
(k 8 5 12 0x1d28d88bcd5fa8e88723c8ebdc9ebf6321ee6314f9abf6a2811a69a9397e861853c7d1a49617494e60a2363aa1051c7dfa4648f8a38c85574d3e6a4d63b31047cd2c39c91f7488cd1c9bd7c9c90ba1a8ecf09b94e8544c7e0b211d21642d904f63bc7d51867914a31050a2bf2b26a29d5faeba49ba8c621dca707b538c367c143f4ef3ba8c3bdd2256fd82877a4d4631a78851ac9e9dea314628caa810835182d9ecfd82cd442d9e77c851211a69a368519eaf96495c14106ff8c82dcadfaa31a72123a475358ca0e870c32188d8dcde7311)
(k 8 5 10 0x23a889f443a5627691921959ad2644422a42973da9c4752123b2b5182248311043cf5452ec74484f6975398c2424acd697498a113f2d86319cf61f48f9e61697619211195895f4d6432524a2c5218c91923b21445de267117e9f44cdfe2c63e1ed1b0892d956f22b31f90b0d467706b539110d602299d1b233da9d0a0bf2112b4f5871111f57cc7250d329d06f74b8fd2323de43251597e91d1ee4650f25319f43fc8f8888f224c629e5b7eb0d4681))
(br 88
(k 8 5 12 0x52428c90a9c51a42770e228c97176828111e4e89305b2ea8d02558cd1424d1f53819cda2771b43a9d221c43aa374110223cea21c43a051b5388f1e447541a4c6c4388d9dd433f3ebbd4630c731023bd4f671fe38cec1ac909ed4e23e7b42d866d0819d8359154e8d4bc54063a09d447cec4650647c9d4646490a6e2baff889944666e8d5383a91d93a8c1c5464ad2e15e22c33bc142054650d2e11b40a8c8d8d3a7a9c83a5e3e2742ea9c232f74093a42c8ec649fc44da9767821cb6a31269d06b519d42325b51820e32a33aa051f25)
(br 97
(k 8 5 11 0x47439cd50e8d0e62466a0909750b254792747d2f0504bbfcf63fc304bb1f01f4b65d8fa1e0a225191c43fe829388f244899ac14eaa314e47d0e2862a2863a10a8703ca5cf66913ba79359b89b8a28f1359b92eff9ea36226d11f3e88f9f5fa2828ebfc16d13353a8ff0ff455d243a354221c1c66b1923e27e3ab4e5647c8fb04338d31d92e6a23f19236596332b7fc153a8b085a1e3a11521e9e8b9a87325647b4c33dce3a47f99d2e7b12211c47b4cba232cf399ad4e0a7479ff1924e2151e465ff111192d81c49e8722b593287ebfc4967e7533cd54681)
(k 7 5 11 0x672327d08e9d4faef035a8d1e1ec446432b7784e92e8f0f6ef46a9c8e8f24b8458fa8112e235161174392a4e0a3f4958939f8fa23490a4d17054e88d20425c10591a34ce8135a4c908e71119ea42972c850a431d10b11368e71212e89dc44f297409ec498c612149bbc90c1441c44d206d31a5c18e428340843c5443cd51d12220e9e12f2b24e730546a2d4ecf)))))
(br 130
(br 70
(br 69
(br 143
(k 8 5 14 0x4fc7b040b0497658f73d09aa845bc75863dc4e92e4dc839eb2c4f8a56992f2baeca45b82d906912851514794b041fe5ba44a16792e4f433ca58231ae8831618aa841c62a9116e6593e618454a29fa7b066a29426e57a1a7c9a99638d3c42a6e33d1d38a9d031912e5b94e29ea719ec1a9e0e31953d85020cea70c30e29f1990f1513f3f09f2495d3887743b3d4227c67bf47748d24439354e8ff26a32dfe9d29d9e5b92b32c54d4312f2b60bfc60add3f41)
(k 8 5 13 0x4f4ff13e8acfc618a522b3d4fc6c5b91d5254a30cbe2dca4a3a88a95fe474a514a4f54913b418ed7cb6838db69228ea714ac18a850d0422b063b4b2161fec18ea5d9e0e230427612712fd840f2c19b8a1ca8c11820c635914e2931fe29f15af96e7db08bc4e885b066e33cae2942dc9ad3ce315282a79fb0ba48818e94d3f2b09ba744e582b7061b2d4f9a8a740a95fe25c508a7a94a7a4c6c5289d294ce2756e1229d0ce932d813c5f608752484f3da742d8be4753a5751d539c6960e36d1831d4bcad9e1e53714a75adc24e6e2440ad2673106759a85f0a69140b0488824dfe97126cfa48cf3ad06489c53f19))
(k 8 5 13 0x74a85269125c959222469ac653a48c858ce3ad2639a841d73d49a756e24ca4ac52f0910e23d0a23d4a216a54b8cf214a514a97a4b0c4b867a5ca18486b20c3d86b429c45288f20dd73753a04ae9198e89e94c7f93d74a0c9a9192331d7fb0c1ad8214a6b2325b8e8a51ff094193d3a1fe67d240f33d2da4d221d47bd049b8eba79279e88acd485d0c9d0753591585a4c91bae3211d2fc8c9e85f35b0447942eb95c243056e88b0ce60ff2d8ff44b0c1ad3d95c242330960927464ffa0c752e9f))
(br 78
(k 8 5 13 0x53c1d6935bcfc49a8610693a78930f6971d6839fb3c6787599e41a4caa28e48d26a119e449e56e07b4b891c6526cf058c8d260e25d3cadca7090d3489215092111f32d6ea516ecf589f433ee20b72324aeb0a592ac475d04919d7215b8c30c3948b1b08ee590f6619632138955494a187b92a4c24e86b714a4985f0e6b707395964a27d2ae0e2793da9dce4d48ec948e9f47f85b2eb0d2e0a79a8a7608a71f52590954aa8909ee4a14d1923251538246b1b094cfa7141a7c47d8223a33e16c134c7f93e27d261fec327c4fe4a93af8494ee938e9c52e47c194735bb046089f67a0cea122fd34c8e8eb8ca4c8fadc699fa3f63e1fa5bb3e4a5927e304974f87121613f5f38a5c494ea8367cd4a20ea34d972911d69ce44190a32c6469897089699ee3e1835d8c869bdd1f92c854a8b)
(k 8 5 13 0x971862248345c4467a2233c67c4516a712e40a842dc858f7658c69727aa3928439ac3f4f24ba0c1f6427b538a30835b8fd0c2634b847d6eb12732108fadcfa4e6426151c940ba176427911d90a25462851e42c8fa561e4fd8598d2ec33b88cc74475033d30c3c86b1ee830fd959e41e4fa909864a48586a32421ecee29986974f8811829734c4e58227e228f9110554fa06335f1a610b1950d24908c33dc9f509060c641a7d6e257111258f87fdde8f21698852762850a3de4b21859f429d0211e7d494908e6165b921242b73bc7495a7a4e5438c8832328dcf69e10f53a384fca492ce44f9477f885cac3ed763f4913e4e4fa27b1fc8c5447d3f3f508a1a6ecb0838fcf427e7b1960827ebf3d25220e8f1988bf516a5)))
(br 126
(br 81
(k 7 5 12 0x4091624e224e81acc61dcce30c7d6091431a04112274a33122845a25028352c644488a285c21ac49a24779ed0a0c32767da793377853e66c398c751b2a317079a794f9884fcf43490e77b4c940fa9f9d91b88c654ae7)
(br 67
(k 8 5 13 0x155093aab9c98c642263a39c8e91d98a2c6d32b8453d8653c5b30c1dd8630e37557388b29c22853a2c973ec662a08eade328b14f98a32c3186a106b3687b33d16a7329170da44a9c4bb9c8c9458b91927e8b9ce6d6188fcd54220c35b4c3d99e8b539944d445a9da7159ea3470870a745666229c3d8db3170d3c3698630d024c53788cf5a60a73d89d67d3c5093153a2e4c6233d7387fcc436c46328526a26a45e529f9e836cc525217371314754f4b1028926a29e368b89714e29dde8db49172228d9bcf5a629d6914e49853d3e634b157226631b07b4fc5c5393e2849d25c724c5a7257393345c69a9c3bda64cd2e8b0c1468a13d93749460c5d965a445d828324a974fca42d861304da114816588f06b9b96d3e27c6985b4f9036f093bb931b8cccff0ff458c1418a1bfda7178ed2e32a5)
(br 158
(k 8 5 13 0x8b20436a74739315388fa9c8fc55c24c5150f6368e734ec69ba9e228d09d498a130506163b8a2c4ea5d9613ac31163b9065b4f8830cf29d073158c4989327d065b88845adc618338f645309254ea5c16e8b46a9c77a4da6125b4c6c8bb84106a78da6695c45ce224a708fa0d96971a64b88d53a2c77a4c3054e0fa83659692851615924a2cb69f9ba9434ce74de2234d37469110979ab9d3e4648b82fc5dcf3527e8d88d1b53569b853a46c4fcdc27e6e8326e970c14584fb0cb645e6e19c9d09f53b05064c4989b52f290a74f89f4652630c41a9d0a1f4c309f41a9d3a257114bb9c5384eb0c30888975cea724a97368a7408a711ec318645e3245c70d7d1b9545b4d4a6b)
(k 7 5 10 0xa7988b7186ff0faa734e2a8d0b729d0227c6d4e82054e8546c74085479cf4f4ce3a4a6560834750a8b1ce9f98b8442e5214f4fa770118619461c6e3b3116e25cbe16c7b4fc95ce4a494cac12ec33690b475173129f25699251267707720d6e3bd2ecb0fa0fac37f9458ba6e4dcb69f262678b71ed3e2626d4e8b7a7c2dd16ff2dc7632a5))))
(br 82
(br 142
(k 8 5 14 0xf752c4d58222ede5b08b6089d1ec67a2e9609d4fb0c42a2cb68d10a1ec6b2d8539b50e1453a0c143a36964f4a7ccdee47d46831469a843b2c36a6a5d3066620e7b98e4a9711613ec31fe8b2d827c879d881859f421e76a710b3ba2d061ef5d1339ecd426a04539167f9b49da661e56242ccb49dee8d4bc444691f23e53dde4f93d306fb0112e51aaea5c6427d0e498358909ad468c98d2e619993f0f74fc6450ade4a11a6b09735a4c3fd422751a4f54b4b9ed4f230a72dc53c86763048bc86161828d6184f8a73ca343ea16ef498c114eef11e53a34f627c1ecfaef518a70f241adc14e7961a3430d1ac10f69707b77a8e22e708fcf483a1c938b89fa3e972428f6191f0831ac8a1ad0f4f539162328f07b3fd2e4851ec324e48c91ceddea722e22d3)
(k 8 5 12 0x10a970859a853a5c929e44388742a4a8bae9b44292123f394f55d7093b1c2c1949f406b60a028b9a8a10d6c1093949e6ba5748085130d822664fa2d0f359e89ea15628d13e2c4c1509333852e14ea10ce0ce8898d4e92a5cda162e113ea10c129e6a2c4cb0f6a7778b170a5e7a2dc6786d58ccea709333b044387b53a5d1b23125588a7a2dd20be8b23cb612e83a9ee91194bac6c655461996e911f259089722e53ac50e12bacd24619194ad1623f251fe8fb0d2f21232445239f8acc96763a477a3e3a68b2195d74fa4c494a635d1de47a1c0cec34b8889b6621f529a4ac423ec34ba5608b8bce60e29298cd69ee94691f494608e9989397094728e2474753d751788a343fc835b835c7d4e47c91c450a247254bac4305214093f51e2225c60a8e8b08b23e9e6dacb0e7ad3))
(k 0 0 0 0x0)))))
(br 88
(br 110
(br 71
(br 101
(k 6 5 8 0x7aa321acf33716c495213ea748c93a1329d3982762f191fe9629421e4a7d2d9dc16c830ce2969337223338c84dccc539e4832823e96e4a194c329cfe81)
(k 8 5 15 0x8dc947a98c2d88da76e733a048c88135a9c204961ea5923256e4a812d9f41fe61052c6676a710b4ee327a9f4b216d3e0ce93a9c3dd1199877cfca0bde4a61038cecb616d227d40a0c3e93a538772043fcb21ef2540d0d2e7b1118c90b8a84dc664e1d4a52664bc464a2329b0a3c6cfa49542234fe4fd2e2f0529fe964b87fa5e66f523625e6693c2c4b91b25c289fcba4cdfe22e7f468551fc970fe8d2168ca454a1da487d1eca5a4e1e467519acb20ff472667a927a2945a387f25d4552d7e4204698c571fd3623496e725c259270af374d87b42c2b89e9b489173fd3c13b51a3446e82658c90b1464ed4f33c662a1ec6b03d9fcf24bc644bc2e4a2931d1fe9bc64539fc977a97502c3))
(br 79
(k 7 5 11 0x9d136991fe26e6e243430d7373fe76a70f647485a0e4a24a7b07b9ed467d4087b264929253d9f53acf0a2b4cf224a9129835a441e6860d6791fe4a6d5389fc94fa133050ea1dc8fa0c82a649b9f5a67914e26e2a445029123a3d4ea2a248e2a795384567e753e9fdfe0a58c9d45049cc8e0a992720e2f5909f43f9d24fc8cd84d38b8811a6870b61d5a6a5418359070b1fc20c534ad4ad33ec953acb)
(br 64
(br 146
(k 7 5 11 0x7787b3f833bbcfaa70fa2749712ef577838a2ae74fcfe9b13612f0b8f94b544871ec9b3fb0c508c30f79d90b1ee863d46730a0d2e0ceef2843dc7796c2dc6d224e91b4ed0e7d5188709199cd628e36910ce9753b3c50824e47678fe915388715f9184b9b95fa19439f9fd36cb)
(k 8 5 13 0xce4986751a0c3052e9b1966088ab050e305263fc8fd352124e8f89b7fc74a09191dc2674977cfdff15052d367629b418288d174718a9158882384741ced0ecf519f51722a0e79d88d8aa22cf14aff22a773e84727467a850e3fd2e34c454eaff0d37f9f536c308309133c6c3cdd63233ccb0fe25d9e245973d8887f32e3a035dac0feff35b0c52522cb198973fc4cd4d2eb3e7719a294d0889b45098cfecb26e27a918f93747cdac112b8889186b95d351a0ae41d351193b3e0a48c9dd249592b8fb4c8c8cf2831f9ea569dc6c508ef4f646998c19dbfe2a33c4cd9f1519f2128232e3a19c2aa34434d23a5047f9971d469244859e4864e3accb0ce4acf66199f6712e20c7b7f9861ff2325c7967cee325d13782891a6dfe484a0c648a99dde08eff3bc8c9df3b3eb05eaa7))
(br 54
(k 7 5 12 0x25c61a6c4ec48cf6509fd4e49864a9c69b0d2e4fcc34d84e592698cf32692a70439e5a673a6e37150fe49923236ff4f42723ec8d1d7fb2d323247fa5c4dcfe4dc88a3b2b7fa6d8633d1f48448b241e69e51e3f3707f50897246c19d84b8cbb5c641fd0f3d24625d933b11a8f91f183193ccdea2ff53c141a64b9763e26ea72229b3f89b136438e69110e27e2b995367f04fcff234da759629c4ba759f25)
(k 8 5 13 0x304519f46087d305464543c95c51491bd59230493491825063f2153c6c4b825d9eff3080ceff51b3d420714e49ca1c439d5fe535254e8a4a3e8760a8cfa08792982a31827b0ca1f582830ce1ac7b8a99221c7b60bfd4e592321f64a6199632e9e8f897678246f5283153ea8c939221498ace511438d3222525ce7f4db0e3610e95843d0443c55de6489161a8c930f64151d455429707548e2a8c8c14641d5ea234f3150f51d5320ab1d0eb156187692060c5683231827acac1832382a22991318d89795b0c30c46b062b3322a6dfe04d9d4fb191a632d330514632e8a4e451c643db3ccbaec9433c93298ef304cb3ec853a77)))))
(br 122
(br 70
(k 8 5 13 0xc92643f8cb4109764c242125d47a46505961ed934927a24c3da8ca79c4fa5919e4b8931fc38a5e528d87f19717056e7e674bb0c4e88f274e24189d1fd97852c8c31867b08561a943cb3c5299e3fca533e57050623f8e626dfec90cb4d89924c2795c679cc1cd068511b419967f5bc8c6187fc647f9c4529098cb3d1e97a49dc8495fa684d93c7f7583fa8c7f8fea73d8713ac33a9d2e20c277192a305233330a8c64514cf23a6d05467d106284710e248d06eb0c61ad22525192e8e27d5192f0902bcee4648dd64ad2303cc66473b3588f0d709245061067d3da9d9e45c99a6c528fa8f10a3acfea765852cf64b87f848a5a9e2ac90fe2d8a78a89da6f4d08f33b2d4a3fd2e2932b4cc53aa27d67c658681)
(br 78
(k 7 5 12 0xe642d4a9f14a4082896c55e472921c1de9ea54fb2c0a590c953ecf0a37788127d9e7d04f9c59e294810fa38a7d9627c991fe4783ec8c48cfa714fb2c48c3dc953e1972303da7ce2813eb3d070509199d4641c3390ecf61a844d85d4c87b13d40a0c4fe76204f7251d699678cf26d8697)
(k 8 5 12 0x4532447a5c8d91e23d2e411234dc778eb4966f4104ba3d871940a847f98226eb7508cb1d68119ea4ade0b3d0ff6783fd9f05418c327d2e2851b12b7fc164218697285031d030cb3194783fd9e50c8c4d89121460a9d07059e89730c32d02a708153a37231862151e0f260bfc4ba3cb2252c3133418977fb0503198ea9450426ea340d35de13b40a8c3fa3c238733fa7c0f28fa684ee8f4d40d2d9e32ccf14a29491bfd969f11e0f3233f8b72129f9c42176f92a440e2eb3994a1c5029f67a0e0a0f6a3102ff1fe41c2dc94277292da0d02cf50846536c1136ff04dc65fe770938c83fccf5f632c11364159f2548a048d8ee0fe39a6c39a4cb2127192a248ca78f93320d9e9140d35927d)))
(br 130
(br 78
(k 8 5 12 0x5b9b537212424dacb1871f19e091a7ce2cfa7850b2c3bb045b92e25d9e4f8cf16e4d9b4f24acfa71849871914a13e83608a12473d1d7410fe1fcda49c9bc8d07090da9965ba419653528a7a3e0f67d9fb2452b2eba23c970faa59091f11ba8cfc1fcce1fc439373f5bb0c21c919eea2296420772dcf3233fb2cda0fa7b052c7e4214b1f5bb2d0242c2950613d13941d4da6a50d31fe7b233eb2d3e1dc7107b848ee0f69736a844f8e73687f1461fca35ba84c9ae9f4102534b8a10ca5313e7d3f87b38a0d9f25)
(br 70
(k 8 5 12 0xdaff2467bb2c65861a950a08a5b51b3c29e565186d102a73fc7c618c319f418d8ff33e1226491d441dd0ac314e1f546cf8fcf412ecf848c11e41fe9e284a55b84bc7c4ad2e717fd258614f1ee8311e7151893a0c959c61205550d34359067153b3c3acfecb4084bb3c3da563fc508ff8e9fd96a736c646088d8a53fe563fc4b9ce3f4961833a3c21646ff65841b041ec7f53b2d023fc7fadc65a644d8e223eff65b0c658cb30e3e2466712ec37fa9cdae9)
(k 8 5 13 0x4743fe8626c8718e6e47d379e8cb50caecf6221064bbfe726d0674286725e3a1fc1ecff3916e8536a84428635250234d1f1434f14d8c9436d18269cf432e6eff36ba4525d28e8a70ff9ea5c1ec7f3284da5dfee936b0c2054625c61cfc9499cd3ae850a050a0c34ba863a30c106cf196a750a044188fa5c7f6199630c9125d9e6536c9416c7f4282d8fe859e851b3c324fe42a9c23e5628e72c38c847b2c39e92214dac374851d7433c43adcfe6d204574c35188342a3e4a7d)))
(k 8 5 13 0x25325368c10cec30819ca9d1a13f1b12e46dce8f106618d38d9b430cca14ec38da35d2053d250b1b0858dcf48ca4a494ca39d190cf40c941a63fd354f3d8d9fe6d0d38d8cf9e88307b64a9cfe8d5091b07fa0d9ea127e18630d433d1434949636e706d206367fb4c409fe1e420e523fcf249636a3678a30f32511a39e368161841d244188177ca4409293bd1aff60c64fa1fe46e7aa111f2372b1397f9f47f8ef32cc48b93e2425d7fcf542d311e4093b1867f187451268f286ff32c663aa5))))
(br 91
(br 78
(br 130
(br 146
(k 7 5 12 0x23c1021b542cb9e852a2c9f51cdc4088174850cff37325d629c931bc85a059f2708b4889f26e7d9095f6784fcf49b91c7c05b22ce26d6984f89f3accfae89327224c8ba8944da91272a88d31a675b09c464a04fa1418eb3c3ba8cc35089c9b475b25373f)
(br 158
(k 8 5 12 0x1266d2055d1fe1ff2b8ed0456450bd4da112175426d8eb0c47d167a839a354226c9909137a2c27d1a39cdf094488fb043f891304de890fa12260a2d129f039a84aca26126d61cdc918cf518cf19e737593624eeb4f848e3e0878fb0460ad6d38d88133dd673091d763e9b3688e9418fb4c3d59e8d45a9c4487d4f88ea834d14e1f63b23282791d219c9b44a35021273ac93b3e1247cfb4124684c748e85d619b542cb)
(k 8 5 15 0x1cc23ce6c311a6588d3888d29d83091276589314e3ea8d9e811dc6588eb2d4e0e6c3368ef1f09b9a85b6183f4a51c51a44a2c14645a25cf09212c90fe8f91a1712694a89122529f53ec39b8510824393626cdaa10cf0fe6d508cf1fe771b4f25314ac31fe6787146a2d9614633ceb3991f4d95c1d67f2ec743ace69f1926787146a2c137298e8759cd3e0e7274759e2948b26d1a6d53c6414a8d5066e283374264e42484cde46113370dea714ed313e4688d4583ba0440a8612cb8c846a9c2454a29d8229ccbb5ca5418fba41cd3784881539864fccb22c484cb4c895a467353c9c45935484c14c9dda628c8b2c29914227e7136b0c0da9a9c59f091864fca7508a0a9d031d468c311b39936a72821832733d4f2b14e0c136b0eb64d68e1132333e8aa0c7c4d88d61cdcdef5)))
(k 8 5 12 0x3498240cf52313651851a4ec3bfb9c286622344b1865b0e628a2ecb8c91d2953192919194cf0d326d4a5904d99719528a5929b450a067a2044dc9bc5e022064ac911222e8ecfe020933b86d9ecfe4ad31161dc52dc48129846a9494cc4cf658678b236a34197174cd1aa59ec650e30c67a9c53a246788fcd60211640c6512c90813e89993f196091d13e40c6512e70ee40a8546fd0da29d224c44ad4ecf519172974174853a8c2c8a73682dc5dd2cb918678e124b1d23646770c3479d26d20e21e7e0faa367a054241c1fd160de8b44a945766e29e4e7f85b83a3c15d1626ecb4eeca8e88b24b3d12365dfc65c9d3e32c295419b9fc618a53ed6dfe4f053a2d4a8391e4749b86d65a643ea2dfe5041b5871b0da50861a848622d5b49c767e8708b32a4a32ca70a136c965248499234afa7e81a0ba5a6f5))
(br 82
(br 130
(k 8 5 13 0x51e6f391021851acb1027f841ce59e7d23285ba4418838e88f20d0b9bbd4659ea738cb23ef53f61647c41bd474b9c1ead3478e911737196818fc2eba991364181fdeaff1eb1f0cb7fa3e438e89b738cb20c9c8837fd74419368d136e73688f13641a0426c83408d347d753e0c6409e440a0c299064a4618fc749b89dc6537b7b9c4dcca7488332ce923e14dfef5b5a3516a71424491f136f5ad87acfcab9431fa488923e4e4db5b29c3f997293294b0fea5bd4285492931d7acfc6988b0ee6a32cd39ec7c519161fc3fa2ebf2b7f8e734c85a447f0c6738de65a2d1e4ac3c8fe1fcfaff23c224de23cba4685d3ea2c2172b7488da35ea3a44fca43e8cb1f486ba6d9bb0c509862053e2475127e91a063e2b2912055114dadc7c30d42475231ea204fa9fa8cfe362a24595150cf51173d40a7c8889132cda2228b47b0e6f25)
(br 105
(k 8 5 13 0x10e5098c8ba0c252911e506438831d23b3f99432c5b4383fa844f51d65c6506ff0c642cb690826f27266169174a3c07ea24c6a716e7a90847d1520d961fcb616d873d07f41c85fe2169147a7c4687d8c89192346ca5d23a41f5865b9e827ccb9ea84877e89e9e443c663a27c2d9fc29d2242c5b3fba4858b6877aa040fb5d1fefd4763205d299fe4a1748fa9c888837f9f47f8835262a899e91d26ef527e4ddfe7d438ff0837fa2427a894791f7f9f51d23e47e8e1f49b91f7fc647f8d28e994baf59085d22229d1b29048d74fe0fb5d8f93d9488fa9d0210b2df19ae9750722b3f47bd5d28b)
(k 8 5 13 0x20c13f3542b0c65832c612da7e7afd13d46c818a89b13632d4e26deaff8e901256e91178d8a17fcf47f888a1d4f1d1064fe2ef546c8c53a3a222ff3e91230489a58670c199a6c26cde32e6e1827d12345a5a2d0e24436a2ca590229d2260c55d222c7aa3a182ef32cac30488985163b2042046761a249c8819991f61a6d464a420474a44ce3fc9ebf4f2cb1963a452dfa809e53e3fccec350813f4b7e9e440915205d24299c7f8ff4486511227e96fd3c88fc55d28b09128cce29cf21f49dbf43fcf44e5334eccea329a3d4db2145b3c3f44a62b0b3284fa351b13ef53f421c7502c141c641f48ca0c8ca8e6e4740faef45a9e360890fe224f2659fc6c3f874cfe7247512811428a8196be8b74a3d86e7)))
(br 122
(k 8 5 12 0x4891647cff1fe874cb4c4d87f0fec34c83b899368cf85a460ac92424851b3b8da0ff67c15222168319e413a4873f92105a474ca4513247d86771fe16d5367a0546a10a76984fa9cff09f5389913ea79b9bc4c93e2649f2e839a7c4f9766e83828870fe8fa0a990cf225faa36487320c8ea3c1f43a9b5861b50613e4788f9fb0c326361fe77a5a0cbb0527e23f3f8d869915fe7793f41c16d873d3f469c75028723e4ad1b225fe778eb33d02a350a14488ff186852e90926a27c81a09fdd21053a875489dd0e11204199c5ba09f42572394c259e815183f9643699e99116a723e1fc9596d9e448449fc3f937097584fc9fdd506cf45a8d928d)
(br 126
(k 7 5 11 0x494a3044a8e029902dc7459206964f4709644d4ff3b93d40c550e17c40a36c95191b23b1f14f4d0c38f92b8ca8226b1f7fc545249f3fd873f82a84458245161034553b3c8911267c054620422c7f95d4628e629b27a28ccb0127a2ba8a9373289dc5502a38c9f4418934f941415360fa8151a25821127702d8e78da3a3ec5502a308f9cd3e14e913687f65883049974e69f1866d60c15428d)
(k 8 5 11 0x28c8309f4fe133711245828e12894f8ff2128923a6189ba7cff849c53719106458ff11985a0d3e20c84bfd36e90730cf28a447f9489b33c20e8261c7e3626449893106cf9ac248fb0dfe0ee09b8495d225b1fc478be46424e33370c24986119cd582734f84ad4e4ac5b20cfaa30fecb408658cb2ec7419cbaa727a2173727b1d6086129d22c304dc6c49cde3233c4886749958418fe33aa87597c75a374d0e629c7375d2c24cba24cbe4196c51c9fcd583379ec24daa1)))))
(br 97
(br 82
(br 110
(br 64
(br 144
(k 7 5 11 0x4ac9d11f4b33c4d899a8a971fc92cd5d20fee951d7c4e9113f88f26a9b9fdd233c74a3c7f19e5b51a242a9361bc8b26697a988f11e1bd4e551354598c49d1e9ba29110df3526a88d1e6ecb0b622c22c7f37a6c3f9aea64d44d45b272024dc1c9e8b669c5e8a34d27197354466e9f)
(k 8 5 11 0x11122c9d0674289d19d4e1bc37cdc8d45b2c4688b47a7c4d9116783fa6ebe0e73da9c13d4e404fe9ba789b45d3e4048bbf48086b26c4ba6ea78cd344b9fe267199bc459646499c043f9fb5921627d4f1da59e4214429dca9a969bc96a24d51f7e89bcd44f93227cef1d8093707f9bc04358fa9f0aa1f48a8925627e661e495bfc26d2ba8d14ef1d11218d4580cd63223c7f46c4f87d7fa5c679fe5b11e46cfe48cde22a3163ac935117595092746c11655117458fa2f35809358c9271338cc94a7a033522e9993325e56ff27a1328ba266b1b0fa46d4e1fe8e27c9aa9c9aa471624e9aa9d324f4479972599cde22e9))
(br 79
(k 7 5 10 0x9ebf429a51a4c1448cd43ec648c8e9988e99ac5c8b90545d1d5090525699d744591744cd622491a634d225183aa443e90b9b9a65922e34e6f212de5bd0b9b921999bc74a3a90a85168f0a647c29c95398288d5c423ebf050799ec5e321ac51a3e624f48fa8c1fa3ccf62e8cdc43f45b8b91f51cd6020d73705bb7dec28cfa790d6698853fa26429d)
(br 59
(k 7 5 12 0x28c3fa6c9391d49c35d8caa534519d29b0ff174591d23aa6911b1a5e7e24f512668b33e4222e44d254d22f6308ccd69e82c2c1bd1267c868a216594849927e8b8cf7389b37d26368f11f2568fc1432a6a1ec6725c3b11ba6a3e9319488234974d63f050f31d50851c741359fc752e6745e6226d1d1364cd166f1360cb2b3ea5e22ff)
(k 8 5 14 0x15d3e97c828f5449bcae8f5448a34d9fc4d5422849ac451226f1129e9caa274a84761ea7f4d88edc488a243d4fe9b32c6c22f014493147cf50898fc04449231951a0a9d07f256670ce1763f054883f4186dea88f7358fc149cc7542232672866246d370fe4bcac8c9a60ce5534cb20be5b9aa249e9d21474bcaeba19e6a9b88bfc5090748a2e11d37a847ea32911fa1372574850c751b828c6921ec339bc9986b404d288bf50b1d23392e5cc51bd5fa8598c85a228eb4cb224a8cccc266626109629ee98bc443d8c64ddeb011d23da5c57e669b8918288cccdd26f24a46dd23a4f6a19aa3c4ad421bd124d8519fc9b136cb0f6698ce144a3ce4fe1acde894e827d1c50a165d33c3f9334d5d251d3769d7d1f21))))
(br 130
(br 155
(k 8 5 11 0x1fd6f0c18c8fe4324450911285fe4450b4786523cae9fca7983199e9746089b7a92144a7405f7fd25421764254519889f4284de3f848c66ba0dea11223f8cb8fbfe928d142143494693d14d47e928d7f91127aa12351e48490a253a04bc7dfea11ee20c44478fe23c7f9fcbb213ea7c9091f0793f9f41fefe42c4592e3298d228f7484db04ad8593cc85ea26c299369f12946a42ff05f458539bd226514e9088d11b1b85a3d426d)
(br 146
(k 6 5 11 0x1fa9ec7c508fd2c83fa5cda67cfc47cfa2569f08ccad9e8b508219dc53a44cb1b24e62c33ca71fcfa6d2662234ca7c2d2239c9124e9fa529716fa78cf9fa2d428f16f3dc9f2bf393e9229d)
(k 8 5 12 0xa748490bfc9aca409f8d94d7f9b66b1f0998891b4a54204592f4d7f865b049f96e52a18fcf49fa4e16e3657c859b425e2230616cb959354f41b69a14e26c8b658ee6aff0a617c9225d97298fba426c9cbfc4dc7c1a66d53c6d8246c8d9b436c2c45a344b91aa7508224a74ec7e42f51124adfe0faff4f8ff8e895bfebe23c9d4844d9534ee427d5389e92995a2c4ea42511fe9399d971911f9085f3a405d269bc4dc2d1a29f1911b2b67a2d4227257d1995c8429b3d44a444d8adc7c8fa6cb629c8f96c9b4b8309bc5b089378772e8cc9a8671751acf45a85fe4652b0a78dbfc4648c8df0b4896f10b4588dcadfa6750d3c2869a7acfd1f49)))
(br 140
(br 64
(k 7 5 11 0x237011d228451a269a0d67497ca79d2a73388dd36028d0d32351626ce94b88da028d518a3949f43a44eb2e5222c9728c406928da6bd433d96a68a1053d3542cb09f948699f69a6b9e82d9f4e749447e9b0151bf4698c139cee27aff2022167a9f3c82dda43d64a809fc809ce775194513f3329a2675f52d2e25d4da9c05ef1d)
(k 8 5 13 0x3dd96cf0fd4dc6c519961ec508f590a6c1431f4d8ee92ff0fe1fdce245350674bb2dd2236e7518ff3d6428f29a285113e8f5448cf19e670dea799ea11d8fd26f1f4d88eb2c7b8673d596cf26a0cf8096535bac6caecdcca2422867a7d13d26e931b2ba65846b2c8fcdeea0c93eb0521a4bd451895b04a10c13e8a19e8ee9245c50cf596fd1963dd3db583fd2e2e28e571d7f8a323b014847a8f5a3a6c7aa253a04f2ca753734c26cb24053732a8c534baaf8fa285eae912e12f5f3fe2b2147a2c7e9493f4fa5244693d7ec5c3f542949f47e8898e8fd8b8fd14694c54fa497f8a30a274a849088b3eb4d1e242f5028cf2598ea6a4bc053a9f))
(br 105
(k 8 5 11 0x226622864a22447dfea19088d9b4a49168da227d26a27c50cfe528d7491111174a042aa813f8a10fe9b2d87d29b1f3cc6c9091b5083ca8662ff9ec54988a192853a52a19ebf45086b538a74088926e7f97d164744486d53cc429d034913f2914e4c51e4c41bd3ac14591512937a9d026b9e91f036a3d4226a8b2063f3708114e29eaa9b9b67a14e509b4672366b1b13e27c8d40847a7d43297495f139236a19a93994c7c6089f3ca964d49a97e3eff047a86b22253a47cfa24b5b9ecde42f5)
(k 7 5 11 0x11713d9097426a6d5fd2974c2c4fa6c8d0a38d9317f822e4b0128dfa262a725298bfc42cfd459949b9121faff3ba8deac909b458790fae94e502256e903ea8c3eba4fe9b8d84d6631b09acc637110ba24a9b3c88b4788d4d5272b73b3f95109b47a2c99a4a81a2c063a26c51a044e8359dc8b275468f0f61ad021fd3613aa3479944e45169f1d4e846a8d022064a7d285fae7)))))
(br 83
(br 78
(k 8 5 12 0x7ab042148960867c151a30471093b060a6f6994c46b2c8293503fc65fe1fcdf0513227a35ba6b06b468a1202999e84d63b0119f25739016484691747d0e11a8747c3fc8603356e84b835cf51add0873291f4693194852e373147e3ad37a89b09b37b041be4e4688d0f646cd63e3f48d9ea844de72564449421ad23358f92724f3747e42dd12e9b8c13793d6980ba8d9bc6c508dd0ec6b2fc7e6af514247d2e1363da5c720f24b9c438a84ba2564d96414c9b6ea447ea84df25829b451a3634e3e22f35808cf9287925cc111a92b3e3247ca091f0a18bd066b2524227c439cf171971f9ac0442921147256483d946e713626cd6459ac65ba1294d59f1911247c8713d8f9ad82d31a61ad1a23f551964da1c33a8c3791a6b9ab75ea81)
(k 8 5 12 0x54c648c90998fb4d02c119e132c128e361fe971b4f6a10da27d321ed0205d36c15fe071378db0526e3984c91f4d60b1b3689b26e6b40b4c4d66e698d3414da34c7b40a85ea8514621c7b0f6a37a87b0ca9128e0a11f809424052ea32026d0a48a18abfd460f71b45cdaf564a344d91d26e44c163626b0520b378f8fd23a4d622677f87a9e4235d3350fd37921264909279b974e649c9a99737478fd1518fa37357fc15421fc3f9cc7e8918f87b1ea82a64ff1b22a272fd82bfd921fec14f83f64a22aa346d047fa4e23da71d07b3382a98c7f99d473520248a4a1bc35865ac9fd0e4051f22aff1ff3323e455fe65518a390b241ada64851947536446aa4f51f3fe2a0a38cb2469851ccc51bfe331d7a86f0ce8908f93d0e3fd46659ab0502dd))
(k 7 5 11 0x3fc4ca84296ff0e2818c8459ff194d833bfd423fc296ff9a8a19ba2e0a8d1024653623f35509ea0e25f2371f27e0a9d23e26c9bc7c2ba3e5f8d85f08964c7d3a11a1f6574b11b372562d9199b99dfe1352e8890e4ea26c5f4ccfd1f0ca23e974c8891494891f4cbf41d9220ce4944cd4eaff3b8319242da34468e29d4f88e8977fa6c7aa9e11546d051d8f84ce3af51eb157f9f502dd)))
(br 82
(br 130
(k 8 5 11 0x1d24e6324e89f94a0c26dfe26ca13a63ecb0e942c7aa6e3e136f59087fce47f84d37b2c2350249a7e33370468859bd36658c89f7a89d1424dcd40de9b7fcad960de42d3f1b085a6cde4f875a34a3a6e6b199bd3c47e3a06d4dc7e7a47485cdc51c6c3da3626e3aff1a650c85ea992524e90647c8b10e4ed3cda0831ec8b4ea6f4f7387e87b36a3b190319b4f6655089b9b41199bd4cdaff23e4a441a063234c4d9b447d3e839e8369ec41a7e4e9d7489ac7c4f4da5bd031d11629e8322d3a9f06d22dfe09e8346cff4fa6c4093507b339b51d7f98deaa7)
(br 122
(k 8 5 12 0x7d4d4a5c749c87d74917a5d343793e47c9a8fb1923f1d53b4c102a3243351468f9214fb84aa899d2e3a474bdc866b6f25e321bc8fa7c8e94f8c92193845c85198fa9c53e3a3a6336f69a746493645d3e1214fa0c2429f41a2c1b426cda6f18cd22063a2753ed353c6c7787b26a8ea2d4e26c8ea9d2e3843da9ca6a3a3a54e9b13e8ea864613121d16a728d92045c74fa9726a47c9d9f6a72169bfc698eb8c8d336881a68318df214d946266ef0fd51b244d642a7b4cd2102458ef99a5c9b858a7242a1074c5d0648a04485a622f358c8418d2d353a753f37)
(k 8 5 12 0x1331df238c9f48c820cef8ca8c4cddee9469944f6920ca8d648a49ad0b08d8ca8cfa27a8093d50a7e2e13652632205a67d0d30f240a0d3e3bc3593ed30f241a2dcf3d53c6c5253113f215089f13650a343b9462734f469f632ff029e7a26c73a9e6b3722e47d460ca51a7b1773a76020ff9ad3c9889f1a749949e44dd1794873a9c45cf29f8dcf5421f45252e5383d995963fd3f292662a646cde9a08165994229f6528713e4a47d53836cdc67ca4ca27c6d4e9291f5033d0cf2041028d45a6cca2749b8ef4ddff110bb2911a813ea8e32fd1fe25c40a9c4e902a37e84f94ee71364588b45ca74f89b0de8b0a345a2e53a7ea719809170d3a7a9c7ba6c27da72b03de9f31698878cbfd431d)))
(br 83
(br 110
(br 79
(k 7 5 11 0x12104591d124523e8c92721e9f0522e546669d93d4866a49c8ccee0af506326e0a3f542414874c84d88b2e8d645d1335116485194d893a7c1503371fa8ca2207dea26c8ca968b13626d024cd760aff1961ee7634c52e3a9991d160f29b0d345936819b8f715d3cc1495c4445bbc48ce69b7fa1445dfa4f63221d0122efd4c8758eb73820d03199e8510eb41a041ccf61a5d66f939544d42067b1f45b4e0a9d)
(k 8 5 13 0x465ee46d19829191054dced02274830674e9ec1edfa8b0f60be8b0ae918c935256a32a6cb0be28d3a7b2aa063e13a9709d2ca1c10e9d88924673058c9b428c4eea7058c88fa8e2a817f81ce6a296650838dbd49e871119ac85dec913d8d898bd44391f8087b07b4f6368fa1dfb3510a122651fb379ec4426e4626e365088899ca9cd5fe8fc1426d0e3dc3d4ce9b7fc74da0f67aa247391fa0c144d66e1f5131110e1ff497ac750299))
(k 8 5 12 0x77a3ed340840a3ed38ea644588ea5ca9b4d02e10812726d43b248291620b2b4f8418de3c86f1e4e70520a4f89f8ea66361c29704ae831d4f838a84db057f9191c4536f247536476327911d7fa5c0cb353684149a9f9e8714ae3ad340a14368709953113247d9301146a19a841b4c4bb3c242d34fc740cb7d09f28c748f93f4169a644ed3e4b843a04566429f69b85ea1966d0de368891b5a6f507b3686d0de204409bea657045996127b8cb24368813f67a0ba41a1c509ec8e90e8b073c24e2818c87b106812724e64e717ab3c22e6a0aa389ecde0ba6d08126bd42abf43ac759550248c3ace72728873205d24ec39975ea714186f1cc5669f3d2524a4df2732c8e8ae8f851082289b67a8b69a7e0a9d))
(k 8 5 13 0x439feef2371d91a642048aa32ff4bb849a9fe3fce73e91b4c87fa253e2845083ec5632ff141446aa40473cc66a1f48a654582444ee9a7d8ac6502106891378c9c4409d6232ff3ad129f26413e7141827d028374838cd48da0c41cdd428b82a341f4ea23b0114f26f1f45b2464a866a20440a7c45b84a17a8e91124fcdc4f90227dea991ea27c4fc6e321033d8f92110e27cbf1923e13e918cd7c47d0e9b9ba2e0a9d08108fd0502ff6488ca22ef2368a846dfb412568d2f8fd11a4dd13112631513a4686744c65fe0f67126a4acf6fd2363ec90b64e82fa75069f4588ea049bbbcfa1fa10355889d49887fc7e82f509b4087fa6deb0508d7f8894f92b1ff31888ef3fd3126277dae365ac652750540446cff3d94922c2b857274653d9dea60ba7aa253efd8fcd44d85f8d8f51128d0fa9b7fc7532dd))))))))))
(br 119
(br 90
(br 138
(br 64
(br 81
(k 8 5 14 0x53416263a691b41bd444433add128d0afc456e3fdea2dc3fd1ae125e1ad1a21d4558d36327d10e3d50646cfa27e6a2567d88b74469094041c48d84a3c09f09589f68a26a8f07e3ca12834cdfe425132032f202609351ea92cbe1345359111da24a80d2e8b2f14b41bfd1652c11b4b06ba5a9c7d84d16562467d14b50bb4444fadd13d84ccca691a29b413e83ed0603498db3c444ab849115294d1565286738912ed8c88310632c7484a360225e95c254220c3b512ab242a57a841a1c47aac41a7dba16c43cfc739115299c358b12d888d9cc25d106444a533858a1e7e43111529115893f4510e25f194454a4fbfcfad30d21f6664f63a1db2f10142a231d5288f2268f99549292dd2461c5ba22c8fa1cca22c9f93f21a1e9e34d6711b88b767a1171195c75561f43763e4796c2d8e208f57459ad3eb9)
(br 85
(k 8 5 11 0x2bc872361ba46d2d164755f130dd25e8b11d21a1d2f3f12e37487194474878da9d16852121c4794587110b36c847957a3c23a11135cf5ce9f0a24065e8985f3ca363644c46a02107418b9e42fa1c4bd3d2f92f10d1f3f4588f1131357b141b4243012c9cc870798f8f54865697a2d4e10eb926a4f6220d6c50d65924832cf52f45a9d0a2c44750e58d5425ec58eb9d3f38857a83352022ab1d9ecfc0c32153890984469cf4b35c9c9e93d88cac4767a23b09a1cbd1ed3)
(br 69
(k 8 5 13 0x3d47ad34dd13eed0a2a15daa6cad2514f9a8aace63639c7dd345cc76661ce979f89f14eed11970a9a1729776ccc5354b251da53d196ecd696871a6738529f4dd256256979fb3c47d2b4fb4e8a4fc34ccfaa9f7332ab4b7f857c2c554e29f10b5289594d3e7d222464889c53edd2164489f95c75732108d25860a96362955e234a55bc4c768ed14a7da283e9da875c89739cd3125a29723842ba36027fd2ca59cf1b5385c9bca091b14e66470a64d4c58dd2c14d722ea5d3f2f18a39c8d708c117bab935a584573c6d6e13cabb9c234e79ad2d9e2e4608a66b08f21d8a445726d222438fe4755799b7488869c74ff0f22af1173c6d4e1ea79418f5314314d641479744788f11f888878db9cba7d4f91114e4fae4446f61ff35a5b3d2e34c8899480a22b9106226a72226b5ca347fa4a3ed8239c5b8d38ea1c6b889f54b3d)
(k 7 5 11 0x3ed829f0f51f43e9128d13ec5a2abc1d5fe0a17fac5f61633342c3ed2e1244cfb0a53e9bb0b60a5c5b88d1cd4e21d3e1e44fa9c1e53e2c51aaf60c6c8c87da0c8f5292f1ac4f57227a8d7da94468506328350ac54e2847aa0c30ac4284f32b0f22227d308870ed539e4e6fb0588593cccc5347999bed064cc0da93d556249e5f1b50830ccc4f66697c6c979432b4796d3ed3))))
(br 85
(br 69
(k 8 5 12 0x1c4a0bd4bf0127e51c44388a32c93f13d2ed2cf208a7125e3d4b2792f88d27e87073cf4ba469e4dae111e569124f51f9088d8094347d2b24a4854e23a9f97ca78f86d484e9959e4a19418f93f1b50995a26221ea8d28627e5f242698f90995c444458a53c74e2d313f3a8518a344cd5da42d1a08eb4cf32b2824f546257652bedd74cd42b50e6d88897c748ea949790a8d808790f2a31358e8da857086ea3a9fc4428c85889a4214da8ea94444f24750ae19091309ac4d1aed0da3a66b1125e4be16574578ee32e10dd3a8aca7edd2aa698e91970c84e2b9)
(br 54
(k 7 5 10 0x5f62a3429e260715ca348935c24439c2246e1213114688913e8d21d731b13626d121372111ab111ac541852c84909749fa9616d1b5b91b24b4b859e51eaf23a88a162244760288cb44051144c24d62348e8e2872bc4d60288c25729711a10b09112870859ec760211247bfe4250ca1a5b3f13613f4315a5ccad1e39c6e9a513210ad8e94a113090d6b921d1b3d88843a9c24a7143a6d62d3)
(k 8 5 12 0x26c0e28d4183c9cd3614a7487558984859e43b4f2b947abc1c5ea41835a3512080c7d1a8357856a3d72a3202121a0bb5120e21125f809ad1a48480cd47a90190c743d4176021767a6b4692f484eb4147b4c2248d7493f29446ba69227f218e834a14584e28d5ca5c26b1b4389746c38abd1a0eda49cc8da1c8f3c81c46b5187126a849ace60d61c4e70923eaf2fa344382f1cc4342546856283fe428f15a3a8629451134a343a8519451134962850b24d8405ea354785111f114855a7908f90887485da28687588e911f21889c5a69f)))
(br 88
(k 8 5 10 0x109aa919a6841a7c43a9c33a6e7ad31ba34d422353629d063d53d0e2ed4f94d1233ece44dc2cb37110e2148710e2ca8d4e3746d1ea8d4d89f0da52b4d0648c34d4e34d3e8327e91859235829b2bd244384696546658a324284a5c285094bbec9091b2587db748dc653ed332d060e2d30979e6329e9641bb334fcb0cf5a66d4dbfc4fc7dccc7f9f6594b89fc6d212429f11b7f9654628416e4e909278c94122efb2cabd968f)
(br 82
(br 92
(k 7 5 11 0x19f3f0de590b26b086444d621c909ac50d3db3c454ed310a9a8449f6424065e4048d88525e57118e93d0fa970d68ea3cb2524871e48d9f53ea308ec06aa4bc88b2e9a215119e92f266fb08eb4e5711ae88cc0497d7c70a2246470db69a404406969f9e9b51d14b466024f6228d9a87490b0b09f85b069227cb6a321356d958693a511ae91111e9f9e9b47f84b8c4d2859114f9f488c76428b)
(k 8 5 13 0xb710ed30a3439060bb1d3f888a9cc14588ec04b3711d23053d8ccd423443a6c21d429f041cf5d311698fb384748e99ac45460be53a84889192848d9a850a2efb26a52c7acb6b30ba4b0516491424450620d4609f90912a312e1429f69a0df665834cda11ac180cbc69cf41a582445a7214d8a3cb41834b8da273504d968a136cbc8e8195828ccbd3d13d4288d60d2e6b0108ea267b1123e9ea7e97a264f49ebee663d499a7d2f13f3da5c8516ff27e4051d2c90b0da7f88d9b65e8b5086b284359425921647642af0a5c044f97a2d960baff10e4bd217fa842353d44c45a68f))
(br 70
(br 92
(k 6 5 10 0x35a5c8c8fa4f4ed25e306574b3593d21ca5a82ed53a2c0d69753b844066a4ba7a15b4b15a8c8ff9e8769ff332aa36cbe9697438ed282ad4ac4455b3d4bcf24d5d29f)
(br 127
(k 7 5 10 0x8b4393622d9e1019999e8b4b89b232711c2c52294128301384b35d0fe4051622244602d34f92e1e444cf5366d060ab51610147d2c13ec5349133d4388b8982b6264467a8cc6c99bec4f4a244d8213f0980d2d4735)
(k 8 5 14 0xed1c22223065e9b8089f26d191c2f538912450ad315824e602232710834fb143888b89ab4bb35226464e29e8d344c70a233d18884a8c189493cb4d3e09b93c04cb2c888b4c889113c8b4448b2888c538c241642c98682f50dae1b0a3c0bf351f41652f359351c50ec510e282a49e488ba55a4443c9ccfa16c97ccd1ed31821cd0e305d2834f83c8ec6b0791b9246996e8322216f0167a2d4e4748323a89067c8e7a2245bc2683491124cc7f2b5826788f212e9256c511d88873608e2ad4f841b048c9d27145cd470935505a623b016793526acf479654627b1110e749112230136a7c74a9210ead27ab79ab05371b)))
(br 79
(k 8 5 12 0x10e5d182751da4f4ad38582852227d1215693d27ae908b6989b73c8622709214447a95acf769e44ad464cd1622d8a444ed12176a2279698791d44aceb2711648450cad2f69bb4e1b0a3c184a125e4dc04ea3d44f66ac5709410da1b64e7da8456884c6542cf7686d26aa33a45c4c21b451ab4e9348e91a66d3c88e8ae693ecf6231b10e9981119ecd4419f709428e13ea8d8a484568ad519d426d5a22ce2464458fead90899a5e790fe87282a5c8542ed03ccf6871169bfc46ce22231b4791b23cf248c69385113e826a5156d04a09a4202793789992e7d13314e966d7fb8485a3e0fa56c7c57caeae1d3358dc4422275388439c542283194bc70a232b3cbb516b9)
(k 8 5 11 0x27ae70a19a8464faff27e1f4eda5ae516a311946cfa9b1fe45822e7eff9087fa5ca313551c6e2232c2866b1b12e6d11b53850dfef54292f1ea8510a8ec7d428b7684588b25e88d851e4648cbec8ca2dfe970ad23e362828091f1b2c901444831068f45a8ceacf095b2d1e4ac99bfd460a789a849e93d70a6c4d4b4a671db38229ae7e73a8e362164dc6cda1e44f6669b2963b6665067e1134139ec28f22644e969f94130666ff1c26781cea79ec44e136a9226c38a22a71bac19ac6d16b7)))))))
(br 75
(br 132
(br 64
(k 7 5 10 0x10ecb19ea1222938872359eb919632d4221d7232c65a174d19622c5d28e56cf8c99c28d3e1947142c9f90ca75590112f9fa16ab65c74146cf768b10ceed97876d0433ccf2f07d97d3632584ab19655cbc6799655d364ef5073994509069d9a8e78889fbec7da6895a9c418ab53d3441a748991353a5642d067d6489aac33f08f6794d85c844bec24be960fb2f9fa1d9725)
(br 85
(k 6 5 8 0x202994493f389ac1c4d690893a7f2176964141939ac93cbd1a0d688a35dab90859b55a2b449d5a750da2e8d6852c876cd42ea265914e3d519359b4e2c9)
(br 88
(k 5 5 9 0x75acd26568f3fcc10cf3ed1e07190a753e13b25324da831929b)
(k 8 5 13 0x6d12134c9456a564048c9ac99a2e5e11e3fcb32b51c742e95a2843999e32ed2b61ff2115a288ff389ce662e48ebfe2222ca5c4c4fd964dd19a5cbdda22c85c65c28703eceaa356a221f4389da9d678ed5ca7c3fc9d4484f8feff5085d7a84ea0c7a895a3d3d2e90e222fb25e276432b9f9351fe4de5eed496968b6789d29642dea6b26e1bc38a1eaa1445d1d2a59bd1e730ed9792f4753a13ca59bca0a3a88a1e6e8b65a6415a8b4e836b2d0a242cb1b4fa20c47bd44592f36ab47a892b3d13399c532116ad0909f63244c42d1e4dc855b2d09d9a856d2d3715a4d90b2792f95a3c4d99e9d90c94ea0e236d2c3e9130fb1936a7420c9b90bfd0ec911e29673256ff2d844cd4ff6089790ec94d92b3a54b113568fa2894938d14648cf53a74538cf9abfc3885176ae5168d))))
(br 144
(k 8 5 14 0x2e421d4a14a9d67bb45c9db130cf9289eb3c52cc11cf1f52cb66a0cf8cc9426d3ae764893aac9fa7a22c91a950ab91239f88f32e4ecf8ec0414b35678613ec295f611f1967852becc912d8cb3d074ba28dd3ed5626a4d632a5156406671d5cc2c50e4e106dd58927112c914a9fa2c7d8e232512458711f53e7307d92a068a14b3d3749288b8e91d52b2c4965641892a0cda2c6fb11d44cad16cf15a938dd58a3c6792b4f8c1939cc67a4a305ba819b8ad11d9ea2492a0422d5ac95585059f3f07d4fa8c2951629495d36b20db3f2be86ab12b5589bcad462be4e14acb286ab156294cf95a2e7f1d5cc448c8a30fa34a6d4a4c911132a14f897a9c3fc4501648569a59e1a51923222e7aad0692b67a0a541a5b4b8cb3dda0a5a5c6428258d2e32cf7a83a96c2dcfc4fe568b0cf9f8ab80ae63aff)
(br 150
(k 8 5 13 0xa167bb426d4a6786d21c9a8a728d4ac126e29546cfa583e8a19fa8e3aff0a59a89b09b64cce5e51455d05d214b4b09791ea5a5b3ce10ff9e92526ac10469ad2747b3e5ec98c8538f5478cf65cbe3b011c2a9841a941958319a58648a1304ab528f519ec992d2e5f0b053bfdc22820a58ca0d42ed678305c31964c4c898cf9383f875678cf45cfdfe32556264871f6a324693867a8e6e7307f1124ed06cf9fbfc8a4ac9592b679064fd17133a66a1bb3711e558ab3fd0f3d24e58493c6593133a4db11)
(k 8 5 12 0xb73f08922d448b14a45ae46488314a65cdd0e524c926d62748141aeb3e6ef526eb18ec2c1829b5888ea759e182b143860ba42742968add67936b1338f54bce93e812f5ca1c43b3cceed7dc648f9418c8859022766aa513a0facb409ce85b264a2144fa8c54e5e176464cb2e3b01097ae5da1db19898e92462765e33e4b1927e32d3a0d73f1969d978ab51c760219f2b1829b0b960a7c2bcc9558cb748ab589b4558cf16cab51820dbacf58a062327))))
(br 147
(br 85
(k 8 5 13 0xaf14190876c84da046b4d1e6b11ea740c2490c44486123251d80884bb51f101479ad0214d475111728ec84ae8f20c1da8ea3e422220bb3d8ea8e8f80b4cdb3f0aea7a90bd42e4f2132795792169c7602406222268926c1a68283202349bca088908a990ba8d3997c20cc9386021bc2e9ccda57a383b6234134c88a024049f5c82e6029f51919112282f546941474df0169e0cd6024a22374fa040dc62a750242840c86226d0795ca24a19211438e9e41cd3e4690a6d0f28980b4d4f230ba8f8809b51e11d35a3d464745cc85a6a51f623c479a7212c44d54634e429f09f2a91d5188f11d478a74fc84b169a0622dd)
(br 79
(k 8 5 11 0x2b414d95a8d4a102b976c642b52b5183fa8c469ae7a2c438a05ea5bc9a8fe7d93551a765a4d5191fca096c8c8813e9412d8ed0813e9ae363b41c55b3523a25aad9acde56a367c24237415181e54f1b0da9b6997228c9b6083c93d9a9cc2d93d9a88f1239ec7636a36789b2bc8e9062e5f618292984609eb6d1825cd5ce935a8d4b010af3a4b63a63623d1f24658c6c47dd24de432b698b928296c648e8cf9aab45c92d608b9205ba102376733767cad463748f1ba51646e92c46eb053711)
(br 77
(k 6 5 10 0x3694d52c6c265122c4c91932d60c248e8c124247847b4c8dc8e3a6d4c84b51225f2d609e5924bc7f26aa352c04399216482427d58b7582494a51351599fa3d3223d4a14a8d65ba48dac4db11)
(br 81
(k 8 5 12 0x8923274a349919f09202588894c84759e8d266464054b4919e295ba4dece264a57489914244aca46b3e133502253246b04584b61635911b359bb3e1226b1b23c8c8996eb048eae447890cde3acf88cac538ca478a514299375822428ccbd72fb202404e10718491923b1b80b3d1a3ed623ec3ee6a33e3b01529648087aa651223b115281f8a795c45ba29afb26634cd68f5c84cc4458bd58209d7383e94e5d23695d65620b6830fb417a8449066b2324cc6ddb090e79e90946c044dd356e9324dc9995c459e81)
(k 7 5 11 0x1a69907f4ca244c8791331d102b18488388819a64e6cf01f9ae22a52024051a37532222c9192266221332ba3cfcdd2951e132c10a1409232123f4e9fc2651252a3d9623c40b4c648dd58a740c13fc65f6476021fc8fb2c194da8ba3f1b88a9506af0b16083986752911a6c6c2c4562348915df79308cbee8a1eab18dc8d92679110f24eb052311b8c91b2572188a942b91a1f6a140ac5a6a7)))))
(br 141
(br 156
(br 64
(k 7 5 10 0x698b9a6855ae62e2aca72bce73d4043860325091ae47f94e899e891995c31d11d7f8cf88822546cf14e44888a8d9e678c8a5a9c22f119eaac9e88b44a8d72ed29a14ec1a58539073d9193d13e20ea7194750e132c15196d80897b0616f5)
(br 88
(k 5 5 6 0x3749ec743764a8ed248ea4a445bb2124a8e8a1274ab26e426d)
(br 70
(k 6 5 8 0x3fce2e105c9c59eed1c31d051a267a2e446546899a95506b29d733d36c441c2a49ce5b011c285a02f5)
(k 8 5 14 0x890ba6d1165051144a6c698fe1fe894d83e93d8ec44504ff44bb4406822e582e15181f5364447aa9d92c114ecf4588b1fc1538cbfdea9b36a1c7691f368ce5086d40433c84874d8386427d26a4ad9e8518a4f4f58e9da890c170965461cf113b44067a12d3743a6c67a8c6e93d146e106953a431160888a8d9e7d1016099e202c133ce69d222324257119ea6cd61a5468945adc1dadd428ed44876a22850a3889da64a251623a2e6229fa2c8091964a7414f11349593d5928936aac314369f6222e5da46485445820fb11172ed67a7c6e95e3d439a2457b05364cc8fb7499b042f9a6850f5509fc968f56e84976a25462231d3b4dd18a6ea02242ff14996c2deac127e3fd1e1ad46cf4583d542d32024b5eac1142cf4f850b04376567fb3c3fdeaab0fb458fe3d4dd1fe7f43a6cda99))))
(br 165
(br 69
(k 7 5 11 0x485927927a4f8c57389f0c59eb9c3240485cb4858deb7192a7ab895bd48094e85cb485cd55ec11da3d532dd14d0e3358488c89f29cd7573fc1c632fb768a780b3c92885b76320ae2f955ab85bdbe7f351355359f258492f484305930908d4bd570b7a8892ac84b3dda494a0cf60285)
(br 79
(k 6 5 11 0x1410839e855d2b35ab68daacd501056b863219f4180cb452935214a0c059f251425c9374b451c854a1c59eed)
(k 8 5 11 0x52a3c8d1127311eaf0309bc768c9539cd12468404c2372161eabd1eab15623d62202cf03497d122c51e6b529013d43d50135b151aa3182769560ed44a9c55a0260a759248c285da7ac846ec95621eb010c980a251a28c3e8ded30a769a154a8314a5891a3989926a46ba55e08d1623d1f9250f32d1d33585abc649015285ba24d24b50146846cf562a7418dd14e85c6496a4238616f5132266429fc242473d14b2d648af70c05566d2328493d8089d124e61e55e1ea6ea644f5629a90130909112c939a9c2c49631616af41823cda6b202612125060243106af14e2749ea3602424e7448f545dba735594116fa0cd4a69f4678a533c7645c61132ff132cf908224e64cb3e12ed07f425da4269a42582f529a80c954681)))
(br 183
(br 57
(k 8 5 13 0x85885d66232d1da3a51a444d3156fba9cf418b3d9bc742271196888c750b9bcd44056e23a7955862cdcd3318d340d04475ea84972888ff0ff9a903115183b557091468116e36a6a40c467a27a7da22c990d344f85ca7ca7409370b34184827b53535c31927b010a790e626cb3d3689f13e595133d90c465a1fee104c903099eb25ea1c319227110adcde7a39e2616e4f90e31cf51384b166ac10419373d137909f622204a362847572ed13645c444853a39d4e8ba055614122735889a4f51161166b2ad0210e21e829bc45a71d4cb745c87dd5c4493a26b194fcde422ca9f13efb1124de22e79e899881acd3ce72b227a5d8e94103ecf4bb1d80cdd46cf)
(br 66
(br 154
(k 6 5 11 0x2ad722ac5ccfe3b1119e4dc4fb4d83090ab5c8b9224559135b33e3a29c67a0453b06126b1720b99ec74d6232a120cba4fd57211064fd57131dae9067d54448899f99f3d8e89ecfca533dfea3)
(br 158
(k 8 5 12 0x29444a6c5b9620be492e48a23d012e642a31014d9461dad31dadd5591a26c8099ea3182d3529645393614a9b3f8a52c48708d294d63fd111ff6d43a6c4790eab699b42647dbb59e3b47fa76cf28884d358223423d9f1d8084dd12cf2e473889768a726e8915653ae63b2115629d4a18a60a9cba29c15d82b7358b9132b71564d94e690924d98d0e6d888c50d2ab1fedd0b784b04738e7bdb3e828b0ff588e9889093d5822db0105b80a8d9e9f15610e3ecd627cab212e729a2c73a8c6e91152b4d4e27ca52aca31ba4454ad3478d310e16d1e45aac6ea8d7281)
(k 8 5 14 0x242f52271d1ea928ab1655b90615d5773162d339e3b3f0dd1a6edb298b371254de16889012222c4da0d6ab172445baa34085691eab1cecf90cfc2e502808cf4456227cb714aab90cde3b550e1485ea324dd92862a033f146cf374d38ed2492a324746ea06225252524b19182f558892d5476bec849253b6da7fcfc738b98ccee434d23219f1d808b9888ed49562212ed495d23fc51b3d2519eed1da146cf116ab88b764341)))
(br 154
(k 6 5 9 0x7f6ec8460ba4438cf908e1294cf282306a6dd8cbfc9ea7e2b4bccf58226c9da9dba5049bb746ed4c29dba2b59f552a644cf63a2329eb05c22a69ea245191e34c8153b754b11)
(k 8 5 14 0x85867cceab1913f3d5da555bb2112b284e79f8529b444a041b45296ef526e033f9b840aea80856b3e433f09b2ac51ab4c5888ab294cf80cdeaa0b19bc2c1a73f33e6f01a4c748e91d5299e475bb251d2056a8ee219f1190d566e44ccf5c44dab3219d91d5c4898f585d66932d1722e5ba124b9448fb08d9ba5a8ec069223c9da94b99088f1f42ad92890ce125124745264a7d47a946494a8d2c89b0d24485bcfd1a83162445367f0c98091d888997486e8fb1114b19588ab1367f4381328764c0692d336901222d320288b053e374a711160abc5290111243c454e222c14fb4c478aca3b11405a6ab29e8eaa6476b25ba4aa340cf46784cb767a33d3e3fc8eac43251280cf4b21bb193a48e92d67c06923b476d6cdd1ba7fb3e421a6c12231d49444bb41a7115395647443a7aff51b750341))))
(k 8 5 13 0x4844ee9b112424dd09748a799d330b1324cf4d8cbb458810ec94d99c55ac63290bd448592246ad708cf1a655ac69b2512b44d1619e8b11120d627f4f9012e485a2c34e033f559094dc74538c14f8634d820622909448e9130155853945175c453612c126f2125e8ec04a791f9bc451644447c0464a6c2cb114c847529111017ab253655a2e7e0d6891ba31a0ca51ea205da112832049591a8b888d358a9c404da3d435a241ad1ea564a6cce2048308769ac4568b13e8b11824141a7c2b82bb4d0e3a4c14fa6cff3d))))
(br 144
(br 81
(k 8 5 12 0x4784dbfcfaa5222dd10e445ba266f52b695c454a4f1da13e7d2f8f51daab4484f957116ece48c89f80897aad4d8489948c29a838c9eaa57fd2c809014e8b7294997f8a514a419014ca7452932ffa589f13e21d5ae11424ea64e61624b6b3116e89fac5011334da5657d17a5bfdeac112b156e708b4aeae9f889112ae9f2268b0d648d1727a42c06b6ab073ac92323d5d52884ccd3f2b8eae480a122728123e7e1ff334593725f01137ad92d3b4d61da837fc248489ac2434bb50313a582c52f4e89d3b50223b3742c242b48f23a56d5e6f1106133a6e4dc508857a96e7e282f502dc6516eda5bfe56cf)
(br 105
(k 8 5 11 0xfb9791d9fa644463aa509d4193f1024c8a531cad1e2029d2469939abc30602478c120288a268a4644ad731152962a707fc8d321238cbfc60c047f8dd398ff36c46ba44460a64599ca6c3f83e9f69d1197da223d9c84da3c15b3fa6dff233092b0e9888da9b212889eac11024de22dd39a7c48ca58c8ad2267a4f5ea2573d1db4d8488fcfc4493e2063b2380895d044fa3b230e244902dd246478b90d238b75175d1726ece622ab)
(br 87
(k 8 5 14 0x9f02ea7506ab13eb90859ba9d418b9458e70dd4d9069d2e6661369d047906fb4eac420c8b036cf62280cfd12ab11623c8b44a6444d5647476a6476d34c145864a9c64a7506819c880cf4b90adcf62e282c92c4b6cb1ce32485a943b54a81a2889559728b0b1528b14f53a304a55846092d022131742d5683a593c4d92324b01222265da895588111d47aac31a941365b4e6233f08355c8d961baab5c98444485bb59252d6e3b479133135591744423e1223e22b71118fa5627afb4eaae9a26c175064455a9f2e5823ec3ed3e55c45ba5141334144aac7dccc172ab80d2e4673)
(k 7 5 12 0x4e99216eff1da855289eb9c9e85f0fdbd37192258997dbfc7094af56085cc2dba27c52c2c448c9538b71928ea9c3d4b9aba7c7a9129939941474b942c247692b14f3da085bd0b2b8ebfd9e282282997fadcab0b955c4c474cf5b8ff19e3b47fc7512b74c84de22b723a99325362e5573914a44444815c8e897fa644dd1e3d495c75fea55b9351928f23aff4d844bb43694a0578ec45bab955a167e8b))))
(br 132
(br 165
(k 8 5 12 0x9aa3d56af102a3081142b7769412051b4d1359e8a313258935ea13a39b9e5ac111e518b960860b854108d13ab760cd45b83fb3d46ed958830a9cfe6aa30accd5828b28228d82679ce5b1306913523e2e8155851ac413aa30fa28d0e0e3554f91a73708ff275932d6083b4f3570715393c7f9da404b2534ed4093513340bb4e6a367c64a69564ad5e00cae740a9c9e5344f9fa2c256a6a05622742e850a75ce819aa8d9f25)
(k 8 5 11 0x3d455e573d1471d1ea2226d1da819e937203338ea643b62e4ce3b4d1579593708dabc4e7a10ec97ab043b51d0a719ce28728e66cf0e9958c11572b89854d57171572b0cb8b8e995b05a61d23a632c124a3ee7acf060a349974abe676f1564c89bcbd2b6784de7a325eac127a29d372864acf1321f495c959ea39984ae82ed27a9913d4f9eac169816e6b2067a2dcab142cf92840cacb5c04e74be3a2ae268b23a4756e4c9371da8113d95bfc16e88cae6f9367a8e7e85))
(br 150
(br 57
(k 7 5 12 0x14633ddb1913e1332b5187d89fa5b84cf11e27c55b250ed38c891b4c69cbc4ae66a38ebfc678e9468225d28da09c225ec933e324be3b011ba0f297c65823d59e4648ca255f0b182182e12c8ed42d5f13026582fb9b8c195860cad3e08b89cd4a73a4898e91b5575757889132515121f4db3d1ce95917aeba5a711)
(br 48
(k 7 5 13 0x1ba4d823622e96583a8f236a3c9f90ba5a0d56af2224c9194450e2031927a13eaeba657114782da7c444991119edbd36136c105b48d367f4fa1dfe232870928a59ea1cdb1123b0155b4c0fb015291905b8e8894741c51a4dd767f2b08dae942fb09b3a831a6d4a384892942db3d1a590fe5282fab5829f7f89f2031d15d5293f1113ec5080c669613e5b95b3d1e444d320211b016996556a3)
(k 8 5 17 0x27c2251644d06ab116264d6748448e2ff1fe6743b4c092998884fc6470c05134e88329633cfe870fe474be31a643ea7dfe21c6ea0c898b28955a8c4c9196088ea66020cf8cbec7095f0b13274a7b014e888b3d331d295a3a998dd294445326d69a6c234fa29440516752c8c133c88899cadea5f08d70964469f6ad1829b3487491132a6d323ec3d532dd11970b04e2a37f880c7423a9969c4444532dd222a547885a268318a8b28c2268f2d883518a545cfc4665e27b238095914ea527a6d88b4d5620c22e26ab16e26b0144d3a26cfb7f91155a8c9a9d28e91d89826dfe2ae6a8b1f627a897f8899aa8e233f2224459220288a2438a025955826add8ebfca0c04556b29ec4532d39c830546ff44c3d492a268b14a60a0d5f0b0c9479ba33e0226aa515ec9608af1350593ebfd46c170c66964f)))
(k 7 5 10 0x14acf296af3a4679622046e96c9e94a2c46d6ea6c9c873aa92b6e85ca067a8b282408a8d753629442cfcaeb3d16f57fc746e89f375824bd9e162c15784e90a2b4a506551ae64627d9eed7dc64132c18f897a754b29f5d918c148c70c6422d5e2bd9615ec960cf5ea2b26489f9bc8c858af9a84ecd592a5928af08769a6c5184ca167e890cba7a7a5795d2e49b51c8c196b926f3f116a342a963b01))))))))
(br 98
(br 81
(br 136
(br 154
(k 8 5 12 0x13f23e27c5351b17b7c6c4cc9c8da4e45d6f11b2708b8da1cf61178da4f311138e91356cfd120ad175121643da2d1a618ad042953229422d4b2b46844889ad9848b89cb44dc52cae5a4e48ad8446e6245e3e890893acad1a202b092723693cc5128d10a92ab6ce29c2629f266368508faad3e47c9fa0c567ad309ed34892ae738d92d5349691a899c93d25aa527a2b45d27a5144d048da7ca78a52133f8d88d9ee568d8abec468a712341059a09cede2c7539c8a7cac8dce4939f71396824d571d236a794e7da362add)
(k 7 5 11 0x9fca43fe2a0613dcb5394c93f4189e8e72d4a51afb27e939274c8438fb52cb66e4f444c55fe5cb4c529394fd320733e94afb9688d8ab74529120873dc54ca26ec11154592b96895c55f6a56988abec2155a4263a650ad4487b0c2fb52cb55607d4f62a9f12d9ea95ba1231522f272dc938712483da2d0a45c8ed141aeeb2d22e0f635bee5b3d30aad1a59))
(br 138
(k 8 5 12 0x9695ba08ad8488f2828945aac7fa3a2564d9684281666b3d2ec2497a262265a8b55b848b92512580a2e5a25a7d22c9f1172908da534b228a790f177fcc5a612329096c069a2448a2241e69a51d060ff3f8dc8f127b0c141a7df6a51fe8087f9847fb040fa6b7fadc45aae8208dc8c42cf4c29f1ba55a2e3a203233ec3f956245f6236ff11e52dfed30d684aceab112224befb30a7c5084fbee3620c21d4f3da847155a2e6a1431d504528b784cd49a8e67a8c132ca44268e41824994f5389094faac70855bd48e8aba08fb2ac5b9aa253eff228a50a5b0cd4809943ed3e53bfc21249a2e524a4f511684c75420a530a1c25f1d45bd60224c7f927097087910a50c242850a3cbec4762e20d1d5098444c5e4063e44d268ba0aacb28d)
(br 142
(k 7 5 14 0x3fc14f1b9388510a5932c040eb1b4491370846d12b74c82291b5ba266e3fc266370191a844053a48d5a4c830bf54ad3039a36997f89924c34e62a5262528892951615ba0a243ba849b9447a87544877528c533491a61a646d3e991268b9887b2b4b7a2682457e8528a592d3c4b5ea25f279a91b23693c8d3e9927e8da2e024b4a08854989309f9ba16b68984aacdd)
(br 132
(k 8 5 11 0xad143311a65bb04938fb8d93d27a28583177f8f51ec9390a3aa249e9274f5125d5584f4baab1a6c113a3fc3f66e5f988699432d60916521a7313052d1010894fcc5569d9aa644f8893c92d1261ed0b3f509594d424e7a96c4c9b89356897c9e7a127279682166b5b3dcfd56e11822795ba58b789893938b709f49c9dea52cc11fe3d92760d767a304933fc24ce67f94b0f73f55893b06bb3d7092d1652725a73039dd5821222c9eca3b067b5d9484fb4c42bd42029ea9f3f559ec25a612629fa593f93a248d8959ccc618c8da4e9f69b066a8d)
(k 8 5 12 0xc13f9641832b50ccc3f87d2c87d2529aa65a63049a9840c13fc5cb34b96c6c6996e2b55613ec18b869b0424d57131061d5a616e773983b9ad571b13a304dd8d80e677608dd0a33155c6c8b294c88dcc4a4949928dd46e624524e98d3449df627c4e93f2707f27e96d36083748a4c53e2c8773d49f490dd3ee93278dca54afd04e9de46116a17a9231c24bca19aa7448dea8d938a57e85296469a2c2354a295160a54be5b354caae3e1414c897b84a6a965a12d4caac265562169a8d7ad263701)))))
(br 87
(br 137
(br 85
(k 7 5 10 0x112fb07946d041751a1762a50513090931073d4688d1741ecc239cd513110897d88bb25fa4c498ca44ad42c98492722e9ea34b19f64b6122a3274249ebee6a89889b49e8e21852b8892d4543f5932b508fd143155293922aa51417ec744b496cfe7a3984f0dac90b25d9cc45128b1f693917222fb13949d13417e84e53d9aa52fb11e0be7a3f48d9165d44d062a81)
(k 8 5 11 0x1faa52745b1090fe5b3ed1a4944ebed4a39c6ed05090436496c29d1a4454afb32cf4426362953a4249d3690b216fb40a24508fb14e5d8892911e44c2c6e8817dbf43ee3639c92d564f1152839a733512746964489b488a82112fb3986d0fba9a82819cbf4a28919e89d284ba25a274919e9b66309649ec2df459a8fb94829eae4f88957273113756e4a41f6574894f1b09aa346da591b9fc249cbf59246cfd1ce4a5f71552a2c4e495c9c52c55ce4e495c9c88a82fd0989b64f096486494139bf5156e8fb2565062ae72722362add2e8a0a3a7307364c241028b8e9474ae52112e7a0c54f293))
(k 8 5 12 0x26299ca4559414c5922528b2ac8b9ed4b2d12d2054a2ba98a5a92b84122e73d9291314b6868b55a34ae88d4082ed751749556a585c5496923a691b4942583994f237aa35c21ec8d94d92a759232c4954d3691a4b436c953a7b52c049692d5b8ae9c4b70ba4550b5bd051a3ec51d564fd6f2d7095d28f2d0b32507bae92d36cc59309102a0873c9c409419386ec9e2ec914d45e4e102d315640b9c40d362aa57e80612ed05568d0b09b52224ea0d7662c911249c4e85d4688d49d1f3faeb86133d))
(br 105
(br 67
(k 8 5 13 0x631fc45d1d7e88b23e2ab90dd14ac14589f040a6a99609ba738d86b0a51ae963f53a47452c5503171099e840cf6961024767a1b64a6ba7c6cfe1066d13b25039cf442995322964a4b08dc4532fb1ba4454a8b27a9c2141866e8110951ca68b8b88914e818d81314690b478bc54116a52062a102a78d852d1c408e2282819ea9e2efd08d9dd3a0eec908548e2a46d17a0a3697011121165d171949c42f91745cc48946c243686d468a527253d0d1711278772944053a5322e7eab)
(br 60
(k 7 5 11 0xcf1523c1324f2151b12946d4b157e915848fd45411b23648fd4c95c8a8a52342362a81359be960a7d2e522062a182991cea58dbf446a2b099ea9c4750213292c6e02125368a7505031b09e11729a6c5c40c75fa22e1cdfa3d53d8ea04a588dd054b2f97329af580a34285164086f7fa962a0aeca48092f45d051b1519252c2fa2c52ebb2946cc612ab)
(k 8 5 13 0x4588b47a9448c9d6482e91e7f4c91122e2371588b9c8ac754a22b090858d8b99596791c451a2ce3762efd04c916371108d29e8b52c5502a72362046ea6f177e8496826122e29cb23248d36c445062a45464a83177e9174de228142aac2ae360a54588522cce50636a71418b82951642c5ee23748bd0502ab7e846d428114140aac4a54260a944f956ff8a88aa9c053326626d47aaca39263254e1568d8aa2c2529aa34a74fb061222aa508da64c908db04faa50e221491a4885328dd8b8a58aa05fa11ac984a9c205fa103150db091fb1742aacd72f)))
(br 69
(br 159
(k 8 5 12 0x1151157dae48f1ba282185922b2e7c1c6c9ac26962632945456c2440884b06364ad4a1bb1b43c467a50421e37112123749d2b636c989adc8d84283364926122850124b418a8296fd8da3b012b2b79290dae19289b974938ec24234ae426564747da04e19e873a5a58603472ba9397c54f212f8e8fd2df1d8dc0426ac93851d979730a76f8dc24236720f636a350a18452a06b3111011f6a12b911283598f896d1c40a4e5f154393512d46d049892d9787dce49ccbd928e83ed262fa0bf436a5e0db254bdc24f436a5ee109396a266a22515234455262fa0c2484a5a10223cbadd1c217443a4eca6d09e47a250a9cc4626ab)
(br 141
(br 85
(k 8 5 13 0x3f4a528315262504a727c5c8a8a5cc4a5a4c042f861374a5298dd08153d3c14b4980cbc528a540840a9e7a39c296934f97846992184309d54b492627aa13351fa2960281a594c53bec9e8715a6490110b17408e11fb1d448850997e880d065b4b1b6624b4fd25a70c04566028e9854a10152892cb5c26d2825b959296a125b0152d24285fa4a5f614e8d19446cf682818a9e484a6a889578e939222a5a947d8e123e81a0c56b23f5111fa889265b13)
(k 8 5 11 0x8a95a40443c554a8d22a4195ae72ae7d82eb04a51027f43a841ee6a2275788821e2aa10872ea6a21cfb88a353e404e708188bec195ce309ea3ee034b25229aacd249690f1173827e233d44c877dc554a1cc202fb14288b9ce639e627b1cebb949292f50f64becb01a5a940f6790a12ea1e964c4a50ae43a4622dd64a9c5354a4a49bd050255c4cd06220a70734c94a6ba5bf4f20c153d5e264b48d2747e91388a25921499d840a969a132c11ce8129245d0230433a04e73d94840a6682fd2564188ea05322254a504a55cd0e2af1f89c45bab7))
(k 7 5 10 0x3d45cbf46490936884b254e5ccc44d65e1cf018b8f52de1621c993ee12c10a5c5d4e40485addce4b48e92d47603690cb9b88f73cc4c2a509f489023cb742dd5a27a4389eb9d6e811cee10e7949296ea354e3ed574bc73a1d3e23c538795b92f47b9c538875c88794bed4b15)))
(br 63
(k 8 5 13 0x1424182c8597da855a9f1ba4f6762948d7d89d3245922a8114b6e89d13a657d864bf42cc24f33d0a9cad42274591fa817dc4cf629431b241b592f5099319e48a9322754b131ce508fb1ce7d98e6a0c2a5324da28464a4a6d1094696448d4a0f592234b21fb25409e69613a27532dd1322969a4eb9c88a342886930a72c90c97e9238887ed064a872461cea5144c1368b22647eced02799e820cac52bec4d622e7899ee36a7)
(k 8 5 15 0x3b9139aa64508f2910405029d7d823a796e836cc4a0a22dd2129d64cf506a70751dc6d308429e41cefd60a05321f643a84834f8a10879a84e9e502990a140502c90fd1fadd4c82ba75923246d3294b10e91b25ea835388109ec451d6ed4c928819ed3445613351092c902164819ed048e8fb425c213788bed2511b09368fb2645463a88a9d02445251118abecaaa27099a844d5a27e7a23ae1a49644c8995091153a0682511fa14f4d3c9151ea205334997c04405f64c61214ef51297dbf4495fa4dd238e9447d9254e64701408f5046cde63099aa755615a93236425f63ecd69f13e4c91346e4622b3d212e107ecf48160a65f644435a229f6e8dd2466d0ae23680a04f69d64a9c14f018da1208d36c04455033d358539649186f29e2a813c88124c48ce2a78988123e47647012521b59309213134eaae4e73))))))
(br 92
(br 110
(br 138
(br 69
(br 64
(k 7 5 11 0x888f6a323646cf653d1a2169ad3d42cf23a11b29a591151adc1b4851c41b653773d823ba51a10e21e531b8592114f9a823a167a10f4f9fc463aab0fb958a58fb2b5181b653613ed3d2424756e479e47d8faa399a7c898fb99a1623ea31468fa4622266651294ce96a30a39991a9f60852d4e2871d55cf42ae7a7353d0b41)
(k 8 5 14 0xb71ac8d95e1e53e7d1a655a14a08afade42369395045392b4fc84fa34c36a42ab42c741d2911131464392691a0ab66a1427da494b2dcab36836a827d34830d04888e915677509b44a622286927d22bb421e7e1bd1e24d5e2968eadd464d53142c90c741ce43292ba28e6a21c95a8e8e34e863a4572429ac767f111229093f2450e52c8f24490a2547415594b0d71f256256a388abc44890ca51d3c816e52fb51ccd3e75282506623042aca25bd24389b65215653c6c3992f0b9a82b499b053eff071b094eb73b4f227ca5a1c7e84f488ab8e89f2b491a0bfc4aebe4f93f14f1b4389f35c467a2568dd5c8f91fb187369d0c95a374f11f55cfc526362de670b748488a5ca6ba46d4b2629ccfe6a2733f15a3fd224fa0aac4fe82584e20f33f49ade268d))
(br 81
(k 8 5 11 0x4863a4453e7d10e2b68205b57ca53efb13f13f4b3ecea4fc9fd2c55c6c15e754fbee6a048ce33f4987144512751427d22bb414f235b8fb4b853c750e4887b0b69089f4463e79242715689111e13d0efb3a91116c74d2487282126af948e9a49649587716f2b88c84fab106090a6b3f56e13da7855a0c449592335adc48e3a855388f27c27ec27144427f293894188995da1c4fd08edce822aa5bcfe57113e83daac48e562473f09799ca488d04cab10f21ad823ea7df681)
(k 8 5 12 0x102c14f95616e143414462e2224f54b9a9b43d8fb46881a0d2522ab8d9cca19824a4286b2ed30696284b1142791433f4984090c2c4be21bed569707d4892e2449711e597d84b9f55b3ed4b4f839bec3ee232111ae9090d04ea286489edda23c389edf6b15584fe4629d3f95c443c83d8fa5f588b14fbed26af081428e9046a1e8224e22858b843a04469022050b1153849c44a094e7d8a71f438bed26af0815389c9c47b0f6817da5d62d3)))
(br 136
(br 147
(k 6 5 9 0x29c971124292ea50e62453e3a4aaac48fa7d5e16220682295db5114a4d6433b4b9ec4b85066aaf8b96512f5576955588972871712ea790aacaa93e53e3a0eaaf2aa5563a817694ea3)
(k 8 5 11 0xab095d7d4a3ec46834a16728755a2c0919c846a2e7f3589abc4dd4a2c66511a40a140f35d458a714e97afa967ad307b6987db9e7ea309f0ab89d05162c52b53858a8225e6b377d855656a323e9595a44caacad568b15616f55d051626b3915558dd546fb9f827c937d845ab682730974f8a745c4fc9389bed1335578574eb412c420895d74fb4ba95a72113715b21aa8ab102a716ead15745a2e7522e57a366a147370a3116ab9bd5421d5656e2e2a6e725648aad4f35b78518a7368ab48845aad1b359c88ba941d423d12694588b4de2eab0595288baace623b3d22eab69895bec4848734a2eab45a9c4594e9c83da2ca7b796f1f4a78ea8d0b1b))
(br 126
(k 8 5 11 0x1274645b93ec10d30c1a5a2c9e304489ac873988b157270ab359493ed0e738d839bec4b93f4587d9755f3989cd44f8a73c946116872ac39d1b99a8cca28c51bec21ce64bcb733a9c4f92227c8745c5c25ce7139aa044e8814cd134b85d204632ac2849d94c5c9888525c4bca503196989bc6c23699a06527d25298a26fb518870a7a5a67290546cb3529e16527a1e9329a5c6c4ce6225c46a1443ca503191659ac4d16a5)
(k 8 5 13 0x4ac79141408faa314a3a861408da284a542a2c14eab458ab4e5471b098a9452add162828b8d852826a739493a2874d52ade668b26a296669790c2c5589f2be4e282ad14657c6e2609ace5164d497ccd471b7f92b1754ba8c9b89f36a2c505169cc6c4ba370b8ebb42ad0a0a322e9a42a044588ba7a9b49528ab8ab29e968b139b0a8c408ab3a96f2ad066a0b14854a14b2145ccc294d6506421da910ed29ea54850e8b55c6e1719))))
(br 118
(br 75
(br 138
(k 8 5 11 0x1130f28b23e93893d2696116ad24e268d1121ce520d66d2267e5042828da4a24ad938a52c4529465899446a24ad9994d13e50a8c3c87b50ac656fb29628450d267e49c57889a4cfc529494f94928502a32924cc56a72236933f49ac5f649c589461646d5595f11f43aacbf3f88c8c9a884cae9248d5e25f4d0ada0d264e08185d0427df6a31f6234ad49ac6664ac56abc9a92b504f22b50e8b2827e8afccc58caede510a33588b384b6959f69719)
(br 82
(k 6 5 9 0x222445f73f12faf8a70a26b9587b89d2ca593a0f258d342574d3cd25f63f62648c9fcdc9da462ae6e6d88c9c91a1608765a0427acb36cc41c2792c53a2772f43bec65c2e3333)
(k 8 5 13 0xa2a134121319113708da3863250a7427e814987ea829e944d61225b28284cfc8c90b2131928d2d0e52c8cc24a489344c9e268d19e21e664983ba4d3a21c9da7b110633da76b146858c241f4f2465117dbf4588b14684ecfc518f31d162af1313f6333349d748a234144f69d2841ad1128aac445093dac4da1fa8b0dae907b36ac4439467d4091142457889c267e12638c755a4cdf6446463f422e270913b91c46ba450f224d1a44df6446462c4671fa11713848b1a362293ae9640b6af89911425622bc55623233ea068a4648c8466669397a169111657a4e15f137e88b24c24d16ab84a341ed9e1fa5d498679ec57a4e2638491c754b1c33343a766a65)))
(br 85
(br 69
(k 7 5 10 0x2275752c4a5373a889d2c28313ab91328e967598c248e94e8b94b3a8790e675a68814a49e90ba59854b1b0a5329c244e960f6fd0891d683090fdb2884dbe831d309359ccfc9f9312525848d9893e26075a39ed463f51b070d36ae4ad3ea32529ca5627d13226af1d8791472b14994935b2c4c98a730b28d2e3223c9114328e6a8927e9c8f206550ec27b89a34524b212287122a39aab68315)
(k 8 5 11 0x22b1989c24988ad8a9e491a2a4a4813a82e9d4db1b22a3891545d124fc9310e7907ba493522a24ee127151272304998612a114184a6a8912223c8aa26925048da13199aa7c4381ac6b41222a0c762a46ca08e65544a04ea14d3c914448618ec8c3d9238ea054aa305b9390b3d9233b93d0893bc4ce61cc5888174d54ca142919cc488f61cc814493c1ce12e99a8465fb1307747891c4436a22526730b3dac4e98a88d224468652b9ed0b24e1274d8c919888817da8c84849d5d1b2ab1198888c9e7e081aac464611e4f8ac4ceaaf))
(br 125
(k 8 5 12 0x4bd4e4fa3627c989558ccbd130794fc6d3a7322626221c2969219edacf97c666621c4c4c27927207b3cb3eaea78d9414c49896fbd93134a7c294ce294ad9fa1d138aa2c8c91915b154f8568fd40c9c3a8f315898409ec498a128291a168d3dc5562af10220440a23453a86b2044c5fa612624993e40c9d4a2944f89f589313ad243194a818a849d26750f61ecb127e58a04fb15508a8a4c529194c53f4997c4647999a1c3385066644e7f358a9334454a8b1132d8879992f3a89cc55622668752a04caa3)
(k 7 5 12 0x4ea4c9f46c4f879678a5278a50f29f14a16c1e6de5f1f53f4b8a867a2a9f09f256a7a589f399b6368b1623aa6a21649c4c9cac62aaf0e644c24c7b938931263dd862ab157c8c44c4fd2c4fc6ce652c46e2a45626534a6c56967b57853996a50ce8715f134587508a9a88dcd4eb31049cbc499ecb62de960f69326695ac41ed261c562813ec55460ca73119196fd1e54a39a2e6e26624c499027d8aa8e46a1))))
(br 126
(br 82
(br 69
(k 8 5 12 0x52c98d7494a3a53d0ea10c25ee5e4bc7b0a146a9749030a86bb1d0a732e9608727d2cc3298b88d11ac128452697292b28e959228a7cbc97d66c62b2a7cbd0f318a8a71ac4490aa311b3788b4c4069652e524d443ca42853598a16364c62644c2b4f646a162227c46d313da1c4c6ba19d46899a62afb12b4dc9bd9d3d2568a92b1aeae456c72f69827a9ca7cf444cdb1127a97a53158d83eb0428dc41ed2f20a044de026d021d4ec15686110f49b8ca6964c44fa1c4fa8c278824ecbc51c766719)
(br 81
(k 7 5 10 0x8e97c8db9c10f2923b71988b7475031908e438674cc19cf349698476fb51738c10ca1ec65448a6d2cb735a06322528ea046997cc31722211460d2488964f228b1d23e93c44359e5ce12e25c4b9e5824524e4cd516992e818c9f427d124bcce21c4cd0e4bc814499c535024ce2b7d19844d9c4390a7b2368ccbc948f25911599888a32794ba7cbefb)
(k 8 5 12 0xa127450bec6093a0a6d455719a589d26b1322a2ae273f2325244053a6d29a814549ac4cf74b7d9374542765f19029a7e877d8870ca6b4f632cb99a5c8c8976083694b8da9e62104a8cac3ec64c11829d0818baac2626d8ca5c4795610224a1460a754e4552f47c46a33334bcf4d61bc4495613b4f35a9c2966b9989dcbdf60c2284db19444ba0df3365a5c1752e9e91526e4ec753d2ca4cf25b43ecf622e20ca6966522a4ea241ad4f4f046a9e36042a05564f8b91b06d55c5e6e08db7c6c2accb278a736c5ed33d23a54c60cbc8a2ac99a5c8b9339eb2cda117559964f19c32e669740c650ed3)))
(br 70
(k 8 5 13 0xcf4993d4f9153ec2166aa6c25560b7359378b9350be6d7daae367322a49dce3051d2621cc3993e6afb89abc13c852254e4d48527a4bc80d2ca7150859e91b05f359b6624d5130904290e4936a9d56d304ce3293809012333340a261031923234c3053e5fa5c565210b2b2764ee3ea710a40c4e2234c9ea9609355a7b2773844a5697aada7092961232f69a9c131449765e4fd4b4ee26fb9aa5c13e622ac9fc450a09fa48ab988ab2b4ae1a74f0e3315389f4c65f290e7118a80ff38c653f150938c8974fcbc889a73d3589f1f6ad14799c6419d338c9630daaad0da73d18229d9e4b8b71338ca635d1565bd262a19e7dc6c9e8ad7dc566b4b43860a371123624e7e28f3f88bee268b)
(k 7 5 10 0x4992e6525e9885bc0473cd4ca9d04cd2e9316ea3739a610ea7044c066e34e328b55a1429d4629c974388713ea33ea321f7153c88b46c1b54e46c36aadf71316e55a8c3ed9e5186d559750b1121232ea247e020ba7b1ceb7508d31ec4bb9c4b8f622ee70f7093687b89aac3d93d1743dcfebea38882ea5c89adc4562e2034584aae3a81)))
(br 138
(br 86
(br 105
(k 7 5 10 0xa31c48d11a22c4588b519468223e1e62e48d2fa09d642ff0938b941538934244acf21c6aa8b243413a8591232cba51b11097518a37d88b1167913db196535116116a7749b62228c3ea3c3ecc6930fbb3a5c45c9347cf63fc798ea2e42a50fa1232f90a7729d1a17c17cfa590fa77215261f63dd9d2eb1)
(k 8 5 12 0x2cabc32ece97048d06122dd1357885933a0a7a4a485ccd0e0e72989d245045b0b6279450f354590b1fe9f1291ec459f582a50f684926b14bc649394649c975389ac244894a246528b8c8912222449f270de9fa5c2c44998612a31211138d8479fc74c242d1321642cf2591578ecd4a202acf66a10e5f2270ba49447f8b69fa451a8ba0aac05b58a8e9a15f2113ea30f2536424fc9313f919252eb110e5a4a2c649186d4fe9a9a9252ea5058d364e998af2c85b12e879aa36ce27c55c6c3dabc0f28f21d6d2c856643332ad3ea33a92b27f211419fca428e323fcf246e229f10e27f3589a344f899a7f2143a9516fb))
(br 105
(k 7 5 10 0x149081a693142867262854987d2631d51c5c1f4ca1633d28e96534878dccc28521a6921297193e8cb1274f46842cc63a1ec8d21490d34a1c767a8b1622c52e12eb1428b1058cae9b191824ac959269b213e92912e8712eb146bec3692b2aebe50d1b12f2b7d94d4f458c8410eb10ca8db0885449239ed9d4e0f257d1b430aecf51a24355a1c7c3c96d554fa1ace94693f06529ecb5f8ecad1711)
(k 8 5 12 0x28c1b4655584911a1fe7d609ee9619ca3146a5c044f482cb99a5c5183dd2c183356589385ccd2e25f5d226a306b4f901559290379568197d34a6cf69f1b11a27a43a366a10a9710e4d6fa8d85ccd171913521511133338b11572b9fd3458a9633c654ae7e2c449e3367a48b199a344fd0e24e321ae567d4b84fa5c652664ccce1ee7e8708d40894cc6ba17d5d097328f27d908c1899a51610295a5c88a322048893f4648f21b699546fb)))
(k 8 5 12 0x13315f2712757c8c13d1a3a52624e9f25e24e9f8d9ed46e711a1e5099388b927095188510b1b06d236221113aa24849855da0cfd16ab08510a938486d146851173f12628d0a2872753c8e22d3090c9e222228d8484ada71109faacf3410f253c9c7fccca2911469371b495a434558c24ca1572119f0b27e2466f29e4f111630942a5c276022471121609f8cced0b8089e84ecf6330165ccd2e1ce93c5c0c2e746e03335190127e2030b8daacbd88736c651625625d1b24648e772753c45a6a5)))))
(br 86
(br 138
(br 101
(k 8 5 13 0x2444ba22791f660a227505bd0511524f225d0e8d13e1eca527cb2076b3ce69713e8b232279e65e09e3ee7e8b1194fc67d2cb23b54b22ce6974385907d964fed3588aab4c50852ccc52c9eaafb90ca41e44fc50c84feb10a1c7d163f91f08d97a3e371da284fa4f63e7f3c88f9fc474da8558a7c978fe1493bcfc509f4474da8558a4da6ff0ba1dcf229290a7c9ec4437a942c8b116252c5e928d084966820d26d58a15a623b091224a491d053da4911369e45246d9fa1c8c9113b49fbeece21679216a51f71192c852eab)
(br 96
(br 69
(k 7 5 10 0x7b74cd45966aa30913a66b291d237642388a313520c840f31b9e97622292ff4d488a6a1914644442cd6db0946a7c285f613613f298c90b535cf490fe998eb35088b9d199a9963652c9b149a5a26972969789f948a726e6b1909b519299789b44642d313e8993390bedfea5)
(k 8 5 10 0x42636af084cd636a307dc853d88852dfe75123749234ba6c8d9099aa8d1acf0ff1217fb4d2e3ec87087a4c6c3ee421f6911f6972cbfd4634c91a344451b918a6c8c69bfcb3674dac49189b7d850becee21c42d5e5390b99cd421d4610e594d9263614e7b11a1a7173d897485f6a30c634ece25c7dc85429b7fa949a846cf62226a8d26a1bcfb909d47d8b121c74a35365794941294294f31105d48d1a48d6221d0b52d24468e928da6212e90e73d21319b38e91bc1751b0950cd63608d3c9cca325a90a6648ca7ccd46fb13550c58a15a61625914b35a588c8d31da943a92394ac6927b0b16991f1631b3fa6dfe9f))
(k 6 5 9 0xda8893f27e7727f114784fe434b7fa5c368b25c49190973d24fa0b7252864e48c165f63eeca8f0439d666ff4ba6c566367f933256a79088dc948d87b7fa9c8d8ff919ce7d2ca8cb7)))
(br 75
(br 101
(k 8 5 12 0x70a746d09da6c2c1eced24aab9f870c947adc47a8939296653090cf9985766ea53b53d7e92953459274ed85894a4a990753992f214e2c924e13f273ebb6124b4559b622791370db3d9686d55836c9424d572f848fd13e398736781cd32cf97c26962d23853afb11d3686d2744ed365f0b059948a4917413a9251223a91741228591b44663a608e48e93d3a1417dcd4a29199a96423b3f709b4cb0999a1c1e4ab76896ca494957410c99f89925f3f9a824d56e1a6c94328d3505ea193453d4fa1eb410aba0cfc9fa1d26ed27a126ab428cf21c348d320cf4cb1d8489d4a44edda7919e33cca94cce16099a088b8ecdc938af26f1d328cf929cc8f8ed49e461b44c8693cd7e7e1e49388f9ee7f251db1d52aae2321)
(br 100
(k 8 5 13 0xe226d83330a69087aa9e5a4b52169bfc19e8576823e828b26aa889fcd682ab26a25a49e6a75a08cf28245929cdfb13089d2e4a495410929ec94d0696797a81ce52769e44dac66625a27666dd0aba58936ebb6430b1fe8988f15f419084ca949b0993a9cc4caae4e2947fa1c47935558e7137e855c8d132272713614e8b8989fa9469cde5685885a4f454dce64ac95cfc9955c864b1110a2288b76892ac436c9c4ae4b3f55842c85c4516216af3d8209ed3a42d561ecab22c941a6a19796249c3ccbcb155bd4ba136752143f90a10e8555c95c25bc45cf43e89ad54790b236a66877e9d43d89b22e5e1ec3d98d9e52c8b250fa38838a66e236941164f233d3343bd4e709)
(k 7 5 10 0x90bfd1103bcfdfe88d940ef337fa23231212422ca3e22145fe84a8c0b28f8884fd1f111eaff90a127b0ff4b6324841d53eaf8889d13b2d42445853a94fa29e5aff7a9090ff3d89a9d53f110cf44dfe13eff948af88843c25139aa348c9199b91114f197fa95fac1)))
(br 105
(k 8 5 13 0x14309282a71fe7a857d3ca57e82c94afd9286d8488523e2bcb236a9525889e491a124450992ac493a3627727888ab528a2abe7e464479ec23e8a28a7b4dbfc499193ac25db212325351d7f89324e898494949416652fd24645dda3f5564cc4fa7afd52c64458da25693a7aab44c243da4a47d4a26cdb113c89a863929134d0fe88c8c88cfc1253e9ed363b5563d47fcfc3fa23234c93c27e7a2ad3f929097a9e413d161361853e7abfc9293f113ca96421e47fc64155559e64f11424424fe4250b1d1194984fcdaab07b4d8ff21888ab84c9562cb23249c4dce721889192ab1158844536c90459ccea9f0593feba27d1b46696a504dd331d9853e0f64597c05f94d24c27f07b4581ecc28b3f9954aa37e87912d4841472d48517197fa95eac1)
(br 96
(k 8 5 12 0x146e709aa8c8707351c453e7515d7f8e78881cd3e871497f8ff948af88a8c8a04f6968b51b9e6a8d039cd49d2963c827d2d0e8b5386523e874db243d853d2c579941f71b9ea6cfe445130e79f93c8989f4b458889338d88bca5f64a6326551a9416222e669b09b2c636ff8c9174d44d5461297fa6a734fa340ca875388746536c97e9272baa32144592129c9f42d545192126d9228c51c9d3f3588b744d89b2428b7f8ff485ba11210e7fa374b45a9c46e9246d0e46d0958a6d92f5)
(br 100
(br 69
(k 8 5 11 0x2321d427a15ff2108ccbe5af521247e4227aab2de579092bd4e730f243a16367b236a6a220f31b053d2e36ff7a829e971b0a721637697ea94a891b889110e25b94f4b4392b11ea5cb4b79112163f1b8989315e7b1562751b76c2c94844d0485a96371190b74225fa28f21112fd89847abc4caae121c32b096a94f311ae91b1fa3f6822be1211f52d7622790a08f7258883f9ee1213592c26972100db093fe8f4b19c4cc244509157130477ea262426d8485b9b6228728289a1224b5f88876cbc7b909e50b3f)
(k 8 5 12 0x4246e8ed448cf4dc847e9b415c7b0f6794d8571e4871b5568511e445094d8ab0f6446429b3c86d1742eb843b632919136e892b3e13214ec9c4454e4d81ed3a918a72ec644784cb3e6e26dbb1109d92c26424649089b6ec44678db095889d2de7ea223b24e2cc944f61239858cf4fa4865a2432d3da6e367f1fa84826cb21ed1f5d1252c9ce220da76c2c23c6d3dc269626afb1f61279abece6fd050ca48a12947d14b223c3994147964a093e6aed29639a463f6924fc73c9d1f25212424376236f3992393a4e262168928a7324a7f03ac45ba9b1ba3746edbce693a4c1cd3d0b67d93e6a15ca5c243bc2e8a2745511b9191b7dc45ba11e4eabe5b14337493cfd1e4fe3649ceefb0f2154ef4b929ee42af))
(k 7 5 11 0x88c841bb1d14b251ce88c9d3609994a618e87d7abfc11f3f0f2a76ec449588ccac7ac9cba4fc2546b112624c3c9dd56679110ed12676849cde4ab184a84588b1849234253efb3f8fb2941254c98612215f73f458528dafb1338c83da64ed84d2c4a6122741e5da94a64a57dc855ecb))))))
(br 88
(br 122
(k 8 5 13 0x10a26cfe26d831b0ce29333174fa05067e7d9189fa6e6715409191335389fd04a0cbc4dcccfb1560a8c4ca2a0796ea6c1dc714dc766664853c5582971821da8d297195781666f1d0b240aaedd1329d26c8c936c113626d02c922a4c515419821f529304769029764abe6629a7d3746e936262afa58ab42b26370b04ea5d062525d2529594d2ea05462049d11e17dda28e52e9b2723649d02c13e8c151c814ea0c2668151a344093a27582978c89d5584999e4b88525dda12eabae91424c9b104fe49ca68e25364e7d136c15787b27b434ba059309)
(br 110
(br 138
(k 8 5 12 0x3ec1c4da7d8da6cfe1ec7f8ff107297d85d475acbec9b999e42052906938bfdf62ca368eb594dcfd2e4a43ec6c21c910d63da354e504a09419cc6443a364fceb4f3e89b23646ccea729e50a7e27f4f506461c6667d40bfd46cf03fa7e2e0fe40a7c3b9029707151c6df652410e45948fb4094914f439644fc46ca6921de66817fa8cfa20c7fa5c4ba049116e7d5384a54522c8c9111953a044083fe92517da344088121719be899bfcaf0834087742e931b5b9f536c1)
(k 7 5 12 0x28c368a551c6cb0936608c18dc2c25c45cee274933f8a0a971b25e172564bb40fea79e80fea7a4a727da284e8613393649ccc524fea5c6e17191564785295647986c2608a730546698c11932527e29d92a54b84da94408914dcdc494819d8814da3c0cb5d4784855e8f3d9291f5214d88f2449755b2427c81aab064e141aaa4e7513b1764293a963711))
(k 8 5 13 0x5bca4da216830817db051a29c8d14ee734c8d92e46d1773c2dd22142bdf68f16e1f6cf19f1ba69b43f8195f68f578ff69a354213618247a6d9e7f14d4a497bfe3246cff67a8c29a818c88d23d96af1118d9fe65b4cfa09b266e97fc8c23e4f191278cb2c88b4e3aa508d0be2753750c248abec8aa4649447c5492aa67d7d88592747c549392722a90ccd1ea5123928fb52a7632af1379089892552a76320f2a57f824665494fa24c57a328152c9e220ab50a148c86d55cc61209f42c642d8b0c8cfe4650aa115e1dc9f9b50aab8ab4d9611b98a840b72acee32a15430909d3693914f8d9fc29cfeff918479fc4e956d31429709bc25437542c6402aa0636af3d813cf7214e92345cab4288da144853a9785c9592ed)))
(br 96
(br 110
(br 81
(k 8 5 13 0x22c8aa9e46d17112668885163735117117388b1f682810ff8a820513117da7c9a87d22d6e11741898b7244458fa20683451493ebfe321333ebfc47e662a87fcccfa811129f024994fa4f8308aa831164b84ccd62f3a56e7d40ca42de8a7f848a044dbfd17358a824636831122253efb044abc8a4088a9145062a815b9f6228d1653a8754c66a0654187fd051335899310caff7a849e6265252408899a9d62299)
(k 8 5 12 0xfa89bf4f51ea3d502991234c9333c81f6234190a6c14135cae220d74108588c8636454ff1d30b9984490d3e4d496840a167b1b14b9f8a5cc4ca237133abf421e36f54c822e737e90b7ac6c7e9d3334ea2c26b134683f4e675296748a189a3444e22999491324426b134889ac4d427b089b2542b71154d9351358aa862674a347a93526afd89a6636af087454ff9a93d22aff09d9a873cd5171b5b8978ff1b07b9a8f50ca4ec3d9034b43869d2e5f358dbf53222d350ca13248d2c9e9cc398a5a44ca879ac6c45897cf441d2c4ecf697d263614245a5f1b7fbd49494b438a5cbdea1164bd2dff196491525212256d0e8a994369021b48145873a1c814ca16373d16d4e4858dc8622a7))
(br 122
(k 8 5 13 0x9b9ec6c698ff0a184b4d414c9c2a701ac9184a8e6e28dfe23253a5dc213243c6c9391912f84a068a22f337f9390da22cf34b06d8487b399172f02bd24da425033d8da9caf649f429da6097978d3518de3214628cff8db4d3225dc29d0579b59212f3d9b81964d9194fcce6a974e919147171170d3a79f6328122e8ca7422b2f508439ec41a2c9b2bd9213e8713f3514f3e840cbd4f4b081a6c55a71b7e8d312e69096b2497539ec52ca72368cb25164cc8a91599a6da622c3e94b968465c28b8ad748accd2f2f08b69853c652e1334d9ddc321026e2b333e8990cf3322a8c9f5a6a37f89d4544b90225e974eccc26d9226caf10e7f50c6e16a5)
(br 126
(br 82
(k 8 5 13 0x69d74539472710e9ba5c46c53e76339ec3d94b45cbd4e4bd36c929614f4bba84bd37539984ec6c53c9d2f2968708b9787b1a6879ed3cda27acb40ca4518a3939194b92f45c26df71b11622d924e9641ad2f939171171ba59b465851b9e2e47d1723e9b9bcd4cb0107f22c8a09b93cf54b64a6e46c65a372d4e836d3ca7bfc51a744dca5c6d0e22cff25c45a6e5e46ca5a1c7f9364bcbe9ac914624e6d8d8aea8dff11099d3c490a725ca5a8dff492292f0fe8711622caf3dd3cdb2907b2354649d5112f3d2da9eca44588b25d0e1ec6b51d348e818c9f47f9379487f11a45cf6ff13e3f9171b4384bcac21d3e4cd2f191a63fd2e7b2324dc874f931296ff46d4e8b03299c9743a6e5e12f194d626a1)
(k 8 5 13 0x4547d88325c8c9427364c4c4c90e1b499898328f3374d91357840a6d012264d9f516b70b72321f48cca696ff1422dc3ec46327fd74ea0fa4725e4f093c45ce633282dc7d0875acfb299988a9f43fcfa2268273a4c648a136650e74f4e6404993293e890658d8654c91545a866a2dc45d4158c35a4488d54ca16e8916e7d16e1167d38ca62b1940a8c093841a8ce67d8cd16521ce814042528bcf5196991646421cb34539913939942363210f19119329371b39add9211752d9284995311463252f132a38f8c92dc2251aa38bc040ee8d5b91b25d1364a866a9d))
(k 8 5 11 0x25b0b24248546fb0af28d217d9dc3ed427484f29f358ca2c0fb26d168d5085911727b4d4589b85d24fa1f428d06870a796914466173532c6c978d39a91a12ea7296137354bcb432a360234c6992e7b0ee4a52f8ca2c2696d1e4f68984dccc13733b6cd65f2d2264cc659aa354209b90890a6c8d51bec971334d890cbca248422c973dd2652a12920834b0493dd26520a7a5d765f193ebfc20d1a4f442edb2925e22c6992e1ad1aa37d8972be174d3e8831f43eb9dd281))))
(br 91
(br 100
(k 8 5 13 0x409847a9194854285057041c850a59449ba9b080a242173144bb444662dd10243bd5320dda0c4c87508cf04f55c8736bb45391af5489234043f502dd0dda9a8454dda2048bcd5fa8926a679333fdba424dd90a6d3a7314b2742151b01027a9d1a4e9f59e2973544c274799ea268544846a724288538cc43e853a343fcca90a7632cf085b2a32465417e921083a5c6e168976836a3406d46a667e877a8409ff1b1358dc448c8f5223390a0bf4c34b8da9c4447fbf62642cfd9993510a9ac444690ef58da64899354ce3211b39ca44d49ec94e642a67194084966a730de3bbb6429d6ea2c769ba222dd92909a581d632a5cc498c24dd9084967f391413f51208d50cc44c64289a5bb48d846cd6722832b1061cc9d28557397eb7626af)
(k 8 5 13 0x46a7a48602a529676a460fd1e4848fd76c65127322e859012728996a46775591742c85a0c8ec845588390c8c44a96455d20ee41c2e4319528ed08a9e5097688f15647c554b2108cc85097690b2962ae950abc08f091205d3298ac2c1f6971b061106891ff1d88874bfc9094b4dc8174c2e66223370898ea172108d8c8810ee8d7e94f85d2e36dd45845c54404fa4cc20cce1f49e8b11b7e87d8aa66818ca3420e6210635cd50220c46dfa232fd99a051a11b9fa6f111113ea163add518f51fa42dd2257091174b1fb335188b1cca5a661cd2228d1338bb637190a508a4a4e6e985899bf513518812e28b29ca5c2c52e62ed26a4d439ca502fd8db753a2663fdea15f9988595bfc4249fc74b71b76884bd4b21bb35113455bb411ea0ce94bd62a8d40a8d42cf))
(br 87
(br 100
(br 137
(k 8 5 12 0x24b3f06d3da842848ca255624a8121292a84f75309aa067a2867e4652e8d0a750a7e2852ea52464f523464fa0e68c94b464ef25039941419d66249e46039a5d84aa9350fa39a59dc51ce691c64f6415089d2ca5d09d154f69904cd2e630b135988bb190659ea32fd44bb49392794844d06420f622e3649c46cf6558fc9f350969d4da2727d95c899aa641f49aa46368d156484fa13d1e4852e4944c91744cd64ea5888469c44b9644b4ea6d12212eab1cd121229d194264e7531f67b9c8fb08b32ce4730fb3d91a8315b7da249f3514211656e367511a235224f9ad05fadd)
(k 7 5 10 0x404ed1fadd132202974e8fd445bb25236222971ba45e03277ea94938815062e28a8d1235351b1b808af91ba6a3612f512542d09768a0ccc07b53d351b1b0fa1f5224051b091123e8a39127b4693308955cb54b0b7ad2c23c09f4d47a76321f4a18484b8a12971b4c83dd2c1e4e68bbec1e696774ecc61623646dce2ad1b24b273dc45bb21))
(k 8 5 12 0x8a86512755c56129088cc2dd2ed09f999258b9314661220494933097a8811238bbd67a15b8ea6427d330914d8c9251333bc66162b73109aa26630b0f24fc65f6ed9084fc944b5570974a748ca2a29a8d22f15808651f4999191338ba33277ea748a915a4a267a2166995b52d57170ca22485a3e3222f5b27c44a330b509118e9ea5d22223280a753e0caab0ab30bec55c6455c56167990849dda8123c7d28a3b62a892628a840a3e66112ed88c65d2a5))
(br 110
(k 7 5 11 0x10ea1020955022050a4ca742850a1fb657a89895c871f7139a8a726d02910a1a149d5bcae236fd4854f271115063e52ca14394114b0b21642c4642085a0c4c125a3a6b391359cd0626fd08549442922578985948683119fa2c29e5e12f53cb5fe0990ea89969ae261231923289052cb4ef2185822e82fd08b34c467e44496c4e4e97)
(k 8 5 13 0x212a126a9391b49e033f07da2e899cc8bc066a8913522602971421166512243a84f627ad3117699b4368f21e49ec4e7e8b44871135a0a252e850a7285a613c29e034b0ee4282ea14f6a10f69a827c653542a2516a5142449239382050e916989112239a25162448c92185a252e1ec3dc8c48448e4a194811b4f71b398204f71393a8449cca42e6a44e32894e8911a7231c48c8fd27e27824eca25cc4ca9ec8516892364fd1627e572627390822677459ed0ea142bb42242861287a59271fa7912580a160a7a5c65fa0f30193a5c53a16698977e853a172d0d2fd8da2d4a20c7ea948ba12286368724e205422b70922e84d34da45d251a68dd6c2048750d35fb2f22e49c918490920440a444ca9b018dcf50af5))))))))))
(br 79
(br 144
(br 90
(br 92
(br 112
(k 7 5 11 0xab41d351163de363dc4b8727b36a944fe0e2bc2bdcf43958e727e73c1c5754673cacfa1cc3da5c7556c441f5378893f27f6d1833d39c4b9ee8b9bd1183c749589f8f21f69b8313d3c9bc51916a527aff8383e9ff07a08791b412f4ece28b7f9f63315)
(br 140
(k 7 5 11 0x5342672f6788f8a9b44bb747fa1649dee23ea31cc93b3cc1b7825ede8fabc53a47273de861168f08351a2a838f74bbfc25cd212734d862a25dee3dc790f73498ebb233e86907fa2c9a714ec142869785860a4e1f546478a86911b519161a4c67d0d29d8284bc9e60ccc6092f42e8630666970692e93a6ea8e6aa5)
(br 133
(k 7 5 13 0xfb0fa99a5c8e89782bdc1eedd94929828c12bc928f73ec148ec043765250e3b8f40893b7493c962225d4a8309d3e92580838a752e4944169a1c63a8112792c455e7b202474368793d8f74790d0247c6ed0e221f53323b0152a2c829ba143b69c63a4741f4ba24b27156f738c16b237412f5f939ba8eb9e221f44e9ecf71ee8b52cac9a9358a9078e8971273dc943987b0867d4b9a48da0e939358a9d622ad)
(br 147
(k 8 5 13 0x26f35102ab14f2b07b1b612528ad0a356cec5796573cae232520e29c83a56739283995d25a18834e87b4ac7d8f7073ec149ba4a15e7d829019e8975687b2b5f628ce714a979598c07b3ec142bcfb157d89f89dd647ba069b051379dc464a1253dc455a2db0915e33c9f8a64e93f3ea5c0ba7d4b9bc6093f8e8739f55e81acc144fcf6518975784b9ec4959eaf73c46561ec8a94b8e8a30b6519d60a8103d9f60a8ec8c3ec7da8c7b9187b2bb05888c60e71)
(k 7 5 11 0x570573e88b6ec1d031504bc8e131d03ea5e5615c15e7e7b91d20cac2d9162bc1d020e63dd2f2b0f70791c142667d8a83a917154ddba06d574dd20abe56474135171525c67b9e0e2ac4b9755b11111454da455ba0adcfd2e25d371d2ff34a967a22aa307d9cd1520a2d5a08b22b339fd0c6ecdc9793f4ea232508897686305092869711b889cd0e1bb1123f1545ab4e335)))))
(br 105
(br 86
(k 8 5 13 0x24a7dcbca98b1c96231f071888fb9bb741fdfe37623231821da9d8b919233231177d8e14d838b8516c17f92312355c5c6e8dd515571f23eff8893d2469b56c4951fa9c2c2b6ff709190fe85b75dafb0a78b8a0d6460d147d8fc44e6232f5444c35d129608c123d463067a4a48ccd4ad87b0e68b6ebb5f618457bec465f71785894b04ed1db197fd2c49622918fa4450b28492cfc3b61688b751f2703e8753ca3e220e67123c1cce2ed0f25591e75a28fb4d47d8fb9aa2c7da2e7f9491922c4cdf61d4514d9c40e31f4dd6dff15)
(br 110
(k 7 5 13 0x538fe412e822e8176d14c7a2e081142ed4d6c3332c2409fe7f298abec299424651e49c49ce2818ec0452c41a3e73a988aca440858a74388ba81a29f6570b08f496669b8a72ae4e0e6479e40e65d1f68320a067a11545a04559292ae3ea79588f2ac38ce43e92599c9c9387f39cdd3711)
(br 62
(k 8 5 13 0x1273a48292588c7c11f39c96227fa6c4464b3d08f9c47bc15ff191064589b938f524f1111d8090120b1f7aa0423b39adbfcf73f08ca56a349e4a1ec537d853145aec661627210d39a6c141851d82bd5022164f0bef51058c89b44488cfe4a61479050ad984baf51058cd2c8e9054f426e6f1d7ace5fea51194040e72ea9ce6811d817bd44e902f73d8445621ecea730793893d9cbfd372312f2870182873ccc53c9e2212f28a168b1192e927889e4464ba26e2223288974e21371124f19589cc2b67b8f91923a88d54e73991905d538c51681a288fbd456d361375b8ec0452e5e0ff4553677192024cdf64cc7f9d8f5247611ea4cdf65dadcf5ff15)
(br 80
(k 7 5 10 0x80cfc36a94426522872936bd447901a59593d44a484c8d3248d634b39cb491829a6455ca65d1821ccff36a6e0215d919cc2ec9c1feb617672ff7ac744782ea0c5287f94cf67f24629491c65fe61a5840c2456d371ac8ce642d3f213292129fa465d93bb45285b93a6a1eafb9488cbb51d2968e9848cbec58ac245ca5ab73f2ecf5ff15)
(br 56
(k 7 5 10 0x4549683da2a3576a6c0994fdfe6d1234cc7537010da539110e147c5656115575564c9b53725083415fe0ea8324e85a3dda554419feb10835b90305608554b7a692f76d8480bfe2a20426f4376a6e47191063fe3a20d3a13a80c7e4e2047fa7e9d1fee116595927809ff1d608ed0ae80a4e21caebfe7699156a79187fbb43fe3a4fc3fa4f4376a062af5)
(k 8 5 12 0xda4ec144dc7448d362748f25a9b8293476932528a52744e9333d299151daa58c89ebb49d2954e2233f22276c54a54783992d4051e6d212424833d94aed4dba41f6818a86d4fc3c876d250140c56660e1ae9b51d3b41014e5fec1087202ff9dc8c9a99021e5b377fa95361f64386945b048291ea509a09a73608ed479e4455169c9152ea054e2043c8baff1053fd1b40ce5271058f8fb47e724049b14382bee4ec12021edfe47d0193cfc7f876a3d292c2ff3c845bb4458865d0ed9c8ba4140c5506f5))))))
(br 103
(br 86
(k 6 5 8 0x23e569ac742663e1764e8d839a4e5547c442752e25e32466960e33f7dbb42132b24f234d63a12795893caeb3097691b26e9aa367307531a3e22a3)
(k 8 5 13 0x1334ed071020f3054e84d50ddb1926a0f3054766e1b5030113a408692041168149e2b612984eabc40a2ca284ea2e867f2670b2024a50185c9e0e1da4054a8108b52935296169d8cb7483845cfc998f64cc9d3b42749e81459c68648c7dcce3293bd48094340632466362227a9c452c641c6331b45a9c938f76e86d14a4d1f6102a393bd47b829cf3333987b101a5a8c444f27393b74aa46452bd442ac4c641420d64a6c44a6a02155ba514dd88c1c414b60b68aa066a1050950ddb190a99099bcad464653f45bd4e28f10b1fd061b42ec551610b370da42d0a8b8d841e1642d3b2da0c318ed388a51f638cfe2a8b478551fc6e85d2d8ed174a67112e15471458239742e9c4b6c301055f0b23857c9caa116552130711657bd4e2830ed2d8713b45d579ed02a1))
(br 97
(br 110
(k 7 5 10 0x11f08f2ae2f11038c7c9e4fe0e0c18ec067a1cc9a957412873788ccc1c4fb4093a27444488cfce2813e8fb216ed0e28150a5c1572f8c9112224fe0eb7464faa3142478fb40696407263ec50a060e102c110b38a752e4653d2961cd11959f67d518732328ba7439880a953a7d26cff27)
(br 62
(k 7 5 11 0x444ff2227fbdc2993a4dc429a5fe7f202af8b0d7e567d8ff10b3f4590113a1cd035f24efb5189d24a817bc1c8d85d52ca5cfc9e0beff0bf1b4289ba32857b863101409ac31c9c23cc22069b195189ba730109e0fb51c94d29d3fa94514ba49501288fe12993bed462967da8e7e514ff101409fea324b1145c5423a22296321c5c25552914a94a0480a761620439cb47fa75f697)
(k 8 5 13 0x295151031d11b429da4c94ae90813692d14b7745602295d2184ed264a522a8ec067a531024153a2b72d74893c16030704ec160e1c29d202814b85d13ae12058220440a74e952c64408a0c5d3b458e14f445a5e662dc998fb428fb3a672c10fe42a9636f52be859f64062a4ed1b22222ab77485750c9ecddeb3f458810ea631c3152b649df70751a3c41d374784f2729ec05fe26e1367af53a67e1069ba1636304222ab36c947687f9b65ae90996094b017b8fb08560c6c7b84f25ae99f9371398dc045aff3fa6c1b4ae0c6ff23e4ddfec10574dcfd074286d11e465fe3b50726eff4da147fc567a3050720b1b0a50a54dcf51942bfc93a05ee4641748e1f65b38a052e42c839199e8309c50b4bccc7aa6a8c9014d67a7dc6c8aa160ee564550b7dc9ce6a1)))
(br 86
(k 7 5 10 0x3fd4509738c24938a1d85f71512710ea32f90b9d8209cc9394383d5483c54eb1d034cf5273789726e871370ae9b914e2a31292336f5191f267552672b10f37398754652f2d7fb849a87947c93cdcdd2b86908722eaa7510b8d9e4e711)
(br 77
(k 6 5 10 0x4ca84808995093d10580c750b1b2024ddea9691514e9b91b3fbd44dd0b018ebfc0d67fcddea21499808a11e9552643f932a1369013d53d0ff7aa0250cb49a26e792c5ba73)
(k 8 5 14 0x264e90d2dd0da4153a295d207393a05ba08188b744cc067a5325a5290514582a76021f729050d022a9c6536d1634509fa068a27f5b94c75bb0725a16355162709e4e6554154b2a54e8dd40c6445a4e3ec22cba799b89fc9c529b43ed62709c53a2dd1d0ba9f91f0d69fd6c70bef06590dd41483c767e714082e9e4175058ea149ea3b398dbd4404f59d8592327a9348c97ce63d4592744067a28b238c9594465637491ac6f5405f673939232046e93b277b8a51eafb46c17501938709eb277d91f12d8c9eab78d9cc203274ebdd0616f0113d5bbd44089ea154b1909d7089d8084ae22b7465ba1f6e17accd16a70fb8388e8ba858d86f2325d1ea1e45da0a651612f19232fb26a296328b7f8fb4ad0724e83c747a9192324d3a919127a0bd4bb0508d9763a839070833d0bb2d84a0a24e5d0a66d7aa64e6a1)))))))
(br 86
(br 105
(k 8 5 12 0x12712522cf28f23624b27758eb0753ca2dba7305f14f353992b237319b92b93c24bf87688b6e9ce3e0f34547444b7495c964f0b0ed398309c45145bfc22e7e24e712868fa2c24f113ca3e8a22cf54ae52232717fc541fce23ca464be2a42c93bd488c54494827b26e93a4a3b42ac462a24a997a9e55614e49b741e5da3b69b190dd1e5da4952f0b4e89923a91bd445a948e9191e6461da79529848b9191fc8c93e6a1e54a8ed2c529da4d849a943ed41465268f975163b4fb2b71f3fc55fecb23226a738892b1e44ecd449d112528dc265602fcad270926624ce68b9b9d47fa963a38527424499332668b8e9491171d4bbfdea2c4712227d9d47d92f39ca41e44b9dd113793b0b138ccdf6051299d41fcf2a545bfe2ac1)
(br 110
(k 8 5 12 0xa50ff1129c4bbec3f8939fd5e1da969c5561f67f0e21e43ca5e16ed4eb2c22cea8884fd17071613abee2a24e22e0e2827f7dc542166f8b8494de824553734c748a853a1e463ed26b11359bc44e61ea41d1991ac53ac10578933790b45e0e2a08b41ceb158e91707149c944bc55624dd3f27f15014d2e4501ed2e93389764a31889074648ca8c3ec88a2e168c9191ecd297528eb14a9715650e2a52a2cfb0e23a8758a849abc8aa8c1d64123f153aa2caa15e2bd2e5d0af3ad154596d4dd827536c466ab9)
(k 8 5 16 0x11b07f6787f10b3fbb53a7fb2c586527f885295eac1119518a5458af232a322252a2ec244446516a592ae44555e24e4f2947f893d565315608e11c26d29441ca5458939d55f155c9bc294fe282ff2127fa6e7323e24e7349ca44548c9f67f7fa95821f71501fe2afb9abfd96a11f68a83adeb09456464549bc962248d3a1e41ea0df4b96c2494becfe424be750e12128ecddea7108b83838d549acb6121c3070e3097aa7447ce242438a2e6e3ec7da9632465c2ff60841dea99216ed1da26a465db09253077a9c4849074991976b859629412b9fd5436cd622384308f736a9633251f68c87d1e49ac8d19528a0c64309279fbed63155ca5ca08713a8e11413ac464a1fe1c52eb10c250519459d62a1da851da3b50a26a76a4f097a817dda798a9c43b616494a1a161288b8596ab)))
(br 110
(br 92
(br 82
(k 7 5 10 0x4650b1194188b9292aa0e4eeb0f610cf29a893c944cdee5d28649c9d7d9ee161e43c93a7b8ca5c5b87920632446661125b41c44a4e9ac458649df6a30d23787dc5e6a22475c5d0522e4fc9fca60a83adc3dc51c7e0b1942c9e42c928638f9ed2e8b)
(br 58
(k 8 5 13 0x13327abc82a2a8b11545a2492a3e8293383899c1e962670775adc2670739875c153a083839cc41e8655e831545c2c55a2a30c3dc945bd060b190c347616274798c85babc9196e57d0422e171d2561d7434fd418389322d0b0e251c9df7298a8759ef25504495d70b0fb1f6a34094d91c9c24683579194591c27923187195193f24649a4b43578551bc9fc5516710c360925758c351925126eb57824b4b9bcac8ac7d16b782e0c3ed064645bc153a20a6f06f82a75d61f641c9392c446792b49c155e41cfb51b9c20d3a04f888e66f20a9d758893ed4647c8f9272522f1119e4991549d12fb5783ee7e8123e0da8fc2d03191024fd190715eeaf1f8aa251735)
(br 78
(k 6 5 9 0xe66b1266f2463ed5e2bc2d8fb1e90716c42eb23729a4d2e12f5f1273d9164f379c4114970d341216b792825ca67d9c493c8c92ade0ab1)
(k 8 5 14 0x16f111d24ad07389432b25bcfd5588883adc8b9c63a0fb3d91c41c894ecaccfd2947516714ba043c83896e41df68357ac457883a5caa8eb39839116714ba06232504f1275792e5d88942222eb10b75a2a8b1f62248c9124745a5d03352822bd41266a18a31ce2ebac418baaf39899d743da561c954af9392b24c1888b3dc2d2f11928af27e09b4320d16710f61c52e25c4b9c5171d088955464643685341adc9fa568385867e31889078e9c438853419465545a047d9272de0e8c9072563ae0eb74652646492a667de0d46b18a89b9027d9555748c257254987bc9503190d641d2520e7e174f2b72323ec498d73f256f738a5c2dd420c612f2b506df391062c4f6339289349df6af2324fd6e1066b10726dece241c9fa0c4189338c54419ccaa20c83a3220efb8a9067134a2e0a7d))))
(br 88
(k 8 5 12 0x959cc3ba04494a793a3e11fa0d1493a9e57052323f894c7c1dcfa79398369cd3b0b0538a74da95021272523293c2c3ea3e1f43ba328393c143b64e2dd2783bad3a136414714ea0d5e4b4fb0a74d8d692a048287910593c2dda4dc34aa32724ef57d8144fa16e57270a64193e4a9d3fb2c0f6974088324e4bc2ce620c65a953a10697039d0e2a52820e47054eabdf653b3c298d33b8f5216754181271073fb6d0ec281071949d41dda60fe837aa75f60aa8ca054ec1)
(br 96
(k 7 5 11 0x29c3f90e750f57d893ca4ba14c3fbec959333ad2783add373a891c9c7f26c938fe5d0ee30c26cf2a793adc13727829278892b2849b5bcdd0a7313751882b4c7d93c61a2e5554f273680fe4dbdc1ec9b3c8b73fc9e0a39c93cde22a742a0494849e4645a0c37adc7592b3f8811bda67d82a9bcb71f66d07f268fb32c830833d8ccaa811d6698be6993a9e0a9d)
(br 82
(k 8 5 12 0x89092c9e0ad320216d02203271da5b4e86b20e26a839ae7e26f1129616d3b079993c45c20c6fa9cce02854595e4951f24a1e54f270a39391f112a6a589d93c2da6b709b0753eadd160ead32560d72744adcfe16c3c9018c9010f30b1cb2d2e22c4d9fd0a0b6404b3270ee404b7359f54611720f3f27a2c7d9058c8fb69a8d1e11e4f0d641cde4067ab711941a5c448809ac414d6895ba8c0b72f24ea71131f82847c9e16d32021acd22966b5385b0d72720a51ce451a1512419fd3ac3)
(k 8 5 11 0x93c141760aab1014f5160ed7db4d4ec30f2125215027f2bd960e6814dc3b5293cc2da6b71277d963918d31253c87925cd305768a334c45a0c3edea9fa5242dda1a60a7111e40880a0acb3f92769a9d8639d271d673089278e78cc2c1d5ea85ca40e32574927478938d3a9c94bad14f2ed0f217da622c10b2b2575728b0d122732b47ccb3b80ee41ac9e434ce27508228c619bd123d451a26f65114e0fb2512535a9d968193c156e9d)))))
(br 82
(br 92
(k 7 5 12 0x9740409750c06672310151b9c4b90b12785a5c0f28b859f5f60ff9aa5c1ae4a42d0126a80ccc1ad2e83aba9abad166d0e15189728492c047fb85167d8cc5424cc351834c64466bb254b8aec9c0f56207ab1aec642de32830698ca5c40869318fb4944b91f4d8586122a835ba2cfa26ec3146304b745db63a1166f0459a4de2250755106538a7250f209e8b37add3b05)
(br 80
(k 7 5 12 0x18630e16ed1820858ccad870508c8721db0b69a5c578af215dab1658af22ad35b88da6e8503cc648e973dc5bb4d8681063589ee34c12b67cfe0a4066e6998c85855999bd168f13d8a84f62a236ed3fb4d6e232ed233050f7828859b85b2728a9bc96a6e639a8851da9cbde328b0832e85b27a5d3cb4c7d8f78c8fb69a5d861340ff197dc140ff054bcb44b9164dcd38b8f50857ad4c7799c7582ff)
(br 105
(k 8 5 13 0x9b9fc145190542d6e8f12d9593f18658c9c49cda42ca72b82a7446dda4e515858ff2771f14f278289d4e53b08f53a932f053d2d27288831162e904d34d04f419398282fa8e5e3fd3949c51a069aed085cbd1e4bdff1561c64102c309b409e6222a719029a756e22d1b619f461a3e16e918629d82939298a8272a740adc28e4a5390647b0c8e91f49c9ca4ea74eb060a1072d12e7d13a0bea33ece44dcfa4d47f419744e50611f1feba5d0c2414bb393eadc0d26193c9ac17fbd48288fc15da24f0b24e7dc153a11e4ec147fccc32dff170c64e5060a70b4e88b47841c6c418f2cb7fbb56e42d2725e0a62fa069aa1c647fcb40834ec65fef525e13aa71fe4ea0e72938ed7ac145193f0bea34795b13da6d243ee2e837fc558689)
(k 8 5 13 0x92c9c851f6970af7d91913b05929648080d69d93bae0a215195883d4f2fb1db191ea3b8fa1da892a87d4956f050f61f43e90b3cc9c9286d3b6324f4188cbb4e14ba755ecb11d1a87da6c9a4f517041935f7054e846d0b8b94ee711729c9b157483687f20d4f050dafb14e4b5f64bbfc1fd4e1657d9191f7278b94424f177db85069d7ab048d88b8a90b236ff0ff45516817687f224a88857a8ed12fa5a6e7d8cbfc125359f429e4e893fa744d9124052b10b1f4dcfe24a7d2264e10a7d13b251162253a60c05ee6f2362371907d8c82ec65129d2328ba5a0e0a0857acd51920229ced4ec9c4064e24f013fa8df61db19076c65020fb7a9fd3a8324e20a80a7616116471f6ff0fe9d8c9f52ec3))))
(br 78
(br 130
(br 92
(k 7 5 12 0x891130902bca725305267f9352ea0c304b20f7250f68f20e8b349bc535261bc97298c38386191622c9e6f15f61893a4c2fabdf697029cadf6b107b1dd06116c13acde75aa8ae9bc970aa3fc937dac63225ca714c1d50613f3d9752f350eb3a9bc4fca625c2d92eb119e29d665693929c449892ac43ae8249563193c90730c27a2cdeb7)
(br 122
(k 7 5 11 0xeb30c57b3c3ac7da8d06c1024acf41abd96204a31bd83270fb91893bb483127848cf2fabd9620c4bbec49e121edf6a307d94506a7608ab156a3619c41f491a0c20e4eeb24aaf659862649f97441ac43ac5f4f72726906a7609fc1fe46272894fd86405272723ee4e8325e7da721cc75a0e4ea760b4c478ebc082dcfe720fb395192b14ecb0fa24a7d4994eeb9384ac4aebeeb69c9cdeb7)
(k 8 5 11 0x49ccf14560bec515f61a58616f2784b2c67a462ae12348e71d661deca2a71277d8c32892b52c2de872784a2460851618af051a0c7f40b06121d651493c255ecb1f6246515393714f6710651a2e12c1286146ff28b0ce24d14e29d867d097839073b9237d88b0d241bec4187f944e2a76083ec64133434de3a34ceb3ed756e25c4bc64938519a6ff49df624ed34ba245bc1d87010d307f408978f2ed3eabd961c4a7618133276994e71127698288e7277586f839f56f25)))
(k 8 5 13 0x12d16ee90b728625cfac34285bb2c7123e6b190b1698c333e3223c24e77578d325cfacb16ec385c94678e1608ed4055e1371d646713fd6227e3fa0c48ca23d83f8f72724e27ecf27a0d5ecb30c49dc21472726645d46e10a0c8ce6b141b05f61f671203392472710a3b42fa8ce198b0d560174a7332fabc7d83ae470967ac43ed9e7f0c1939fe2c60ee14b8c330460c9c2dd2d1877d186818f86095d3992f3716e14583278ec047d89ece55611648d975d27616eb64f597395bbfda6f5))
(k 7 5 12 0xeb1ff1d16ec31d67f882a055eb122a23b318d94e4656e3fc709d622d061326d50d5404ae6e7393c163a7911b8e839c15061331d1d65d50add82107919345460a708ab0e675c14e250c74759f5628520a456523d5252a68f1121c4da8522a42a9d860e642cfe3fd253cb4c8a839c6d5e32d15196890c6eb3f9f43d66e8a8eb65a156e0f27fc548cbac2855e3f88c91924e41bd60aeb42b2d62ed))))))
(br 154
(br 92
(br 130
(br 78
(k 8 5 13 0x125119b7837c665e4967e4fc8357c6c8f820d5b28a8c24a7b48abe12232cf27b71109629098cb0433e323fe7a92d047f9f61ff6f8ca4b398d93c3052310695d5e124255e48c5a86edbe5691c64304a5a7a1752b0df2fb79463292c25d61065d19e75a3475d04a0923928512092362a444f54e5a88fad48d16e51628b7cdc1d6b31f41b0636732121748491f9fb0501202af468aac249f9d76138a5c24acf8589fc7cfb948acc9467ca57121633cfb94d8522216554234a33d84cac5a93d3992f1f6086e9f7390dd29867c2cdd9588f3167b251ba7d93d2e82e96475d9e4a9105bb16564f45ab9d3f8fb0682112494ba5abad1f08d3581cd8a7b7d89153c8e0327)
(br 70
(br 69
(k 7 5 10 0x12f22a9fc7c1ad831b14e304be183152374b2124987527abce20e212f158fabc2bcbe47d8267c6c5f2b02ac04a1106439262a29435a16eb5b8629ac249d418e8a4f62a14535bae9e10675849458233ca70be870511355e4f18229ccf8d851578bce31918224c8ad069233c464938acbd5e4ecfb02bec2e997c567e4fc268679c63233e564f42f93767cac4b6f1f61f6872462a399463653)
(k 8 5 11 0x12341a5f190ea2f89e3ba4491895cf52333e122034f16a2acf480c2d2b6088599f27222488753158267dbc1ae32518d835c64a195c4656a4f44564653c8f97c6448982388712bcae134b759cc187154fd825b424632eb848c327e1ae4e30e76c1093296ebb3c26be24491d9e929708496ce247c2fa8412e5d85c24ee45459cb645542ed22a93bed960518c93c85893c2df6119849c49d974b689418492162567184894768ed424fb4b8fb1f72b93975264bc80c9c93a4622ab58faac25dda50c1d65f098cc2c4bccf8c8838fc6c46c67a2a718cbec8aa122d44bc2686424848de5f49cace6af))
(k 8 5 15 0x5bc6c399232332555bac488eb4088dd84e20eb2aa0506a30eb1152991c67841c6d3f8ad8502224711bd228b11513f2ed041dcc26591d024946f4883982db3cc28324a9150abc06b91a3e9f8916193f7da8c95855cac95c7eae50488cadd61131f9fa2c60a223ed4223f3f23ea122abe2a1544fcaaa30e61cd86c11f64ee3e0fb9fc551248abe4edd0379cf2b28cae840d767aaf2e840a2c48abc578246b31f3a9118ac9dbac511b3790b6e850d2461c545088941cfdfa1ec939fafb256938ea40b747e9f683518dd3f4c109a7ea2c1864a465f6814ba941066912e39a840f7099391e53d1f9f8831cd8a811274191b0e623e361ec949ce4e55256578949ce36c540cf4ba07346cbab09c475a4e3ace64648dd84e36d1272acf42e92705d41abcea46c84a5c1348a8b38a85dab5)))
(br 81
(br 90
(k 7 5 11 0x511651521c888959d311758fb8aa3c7f8c1424ba3ecc145439c6c39a2f09438acccc84d2c2089b15459c4889c223a8f959334563211941974d2a5052b86321c51d465fe304608c1939da71848e1466029d052c963a47dda222716e89fc04e19e876b844464a12eff425da44460c55ba719582a9ed170e2eb22a75b749496f3751e13c60c5c8ba3684bace225325239763281)
(k 8 5 11 0xc527462a947e875848c512ead88914569110e2fd48c2eb15564247ea135573911256fd0897ea742671b445fa2962aad7d9448a956222ab6284263ae7222156ed8483abee2a39d828956889212e74ed043063a0c152a0d8a204732124551b949c48a8219d65540a0dda4cc92c6c3a8e309454109ba9d6bae707184a5d5a2131d0e16288b9fee10f6759c5da834ec648c89d9234ee3222d3b8f891256714a5f67518291a763063e1c5f6818a8a5083999d5390449d31f29f2b3ac542054ac31159f93f0e74f29e22a7522a5157a4e662568922a75babee22dd))
(br 116
(k 7 5 10 0x22c4467e8aa5c91a364588b22a4baac4bc8d1aed1ce454eb39cea454aea2ac146ab42b5178889128a4bb0475a7e3ad2e1227b57c464e25c53dd68b06d15a8d15a20e2f3f4581ecdaaf2562355a47a7e8bafc462add21244515093b762269528dd107273a8eb15ea10a123e4f2b1d643888c5516ad85825c8b95bb4e24244fe1225e538084ba7b0191c551ab5)
(br 67
(br 75
(k 7 5 11 0xff0ed0daa556c2c4f51a7695a4f42061623603195ac244664615b3121252c665f1513788873ab63a375253ed4a3b44751b3d2b44be7ab584846cbc30c60dd51a891ba91cf41b56aad8acfc52915a191192911456023ec7da34ed1db154491113a1068ac8d4a2341ad1ac15ac047f94188c7e7a283152831121288c94849418aa22fb5691f22a5a484c5460c056a102c1080a2cdacb52cbe3333)
(k 8 5 11 0x508750e2cf46bb43691ac515a29c5091b0962b0484876c651a2aafd739f69d1092231f466de44515466aeb52124f60215b1544501a082d2c5a5b0442696cf0ad2db2fa58ad4a557158c87123253e2a4f7d8aba6eed3f52f06d5a89bad5833d053d2dda1423b5ff4bb78a31911a464750e260ad48d39846d043888d28c64a5bee2aad8d9014547ea2e375418ad647e850ccd418a91d0ea1c483090b53ee2f15a5d3c80850b066e455bb3d0e13a93338846d048b9418fb743766250666fb8aab67e8b))
(br 151
(k 8 5 12 0xdd2d45ac2c84aac2970b4e86d2b612fb1231b2020e24ebb63252dba4048d10246d856aeb0ad22ac1998ad758809cc6095b159e88933d3315b3f7d91942c608710a28f39c2475a7e47ca5c6583010809b460a358b155aa2c8ca4a5a8fd4e83762a8c9c4917688cab48ea329d7083ee671905130616fd40460a7b090eb84a02b50ad84845424b56091945c551a1823b9166920260a34384f63ecad459b54a970c17e8ab496122d48e93b23808ad18a56c25f63ec2d45aa85da2de8d62c249ebf6361821cd4b76c644ec041cd23768409ec929cd6b097585096b1921624d1b8cbec468a1103197689f87349a358a1cc39a056b0911a1f695ce5bafd5784ec2c13aed3ee671911999925234815ac044963a4cc44a74af85bf42cf197593d7e8ed4e941568202c3b3a34815ac252e5d)
(k 8 5 12 0x314ed2747fa661ff1b8aa3430481848812028c9b456a362ab51198893352dfa504fd3fc47e22a5cfe2add10611b155a96b20c4463efd6e860c543056a4c5234ec045588d2056b099389d13ae72ac40a22b509133cba5685518a5a94582182e77e8b54c51526f5b88a3636732825567e08add11ab53988d15745b762a275158088ba34e71022b51ab584bac1fae14e9010ad45c448095b09468ad15a60a362a464888608c18ac064622dba1d7118cccc1b62280c954a22c6d4049d18222b1f8885d80a356a97))))))
(br 90
(br 128
(br 77
(k 7 5 11 0x27e375eec5036cfcf79985b414759baf793b4c23e6d10b23028c8cc2997b98638420836bde3a7506d7ba340deeb1ecc21350536a65a6ab09bcfd16454368369d51530c748e846c54c33d23e2362b056989e9b460a3447491a3b3f36838a358223b3fb7984919822358a04fabc8ca0862d46bb5b8ea15eeff0dd4c9829e93d1a6305d60c19bc8c42dd753939b42aa360a23429e4e8fb4dd273)
(br 158
(k 7 5 10 0x1270a52ca746085546984495232689733cdd12e678736e91482990e63fda63fc8e34e2e2764e1ac35cfd251619f974b2810c1428454ba816e855b4c34c409ce4e374c17bcdc398a560a74b2a705d23a8d698d30699ec8ba1909299353219e6e8f7213279b965028f0f70c139ccd0e4ccf723a214409750ed37f83ed2f4b11d4bcfc52d064751945bdc34e767dc9e6ea1)
(br 140
(k 7 5 11 0x34dff153ac7fbec2066ecf0c53090938a3419f1d2e8979995e16dd72f038abd1a51469a3d234bdd7051824e8a5212608cf306962960a8d0e29d1ba1c4dd67a0506454679c446933455ba8147a8c4e855906ff12f47bacc21074b23d42304cf38850b4ccf24aeb19e4bb7502f7)
(k 8 5 13 0x2aca310536891c9caf409cc8a85b22afb9fa2c6083fc8c51a4ec14e95d48d15409ac40849ce681558cf458811d68b2ace224e9d22a67a04d6a70c2455f60c24d13793a2b4b14b1d15560a744382ea6481398c138b75462ae57c9d2d19e57932264c24d07594b274ec960a8314a33c6798a5d8e8eb4e8cf0cf9fa2ceb22a8e902d336a3c8a99e33e5a454cf358918cf2acb49d10673b060a11ac1748c1204918c53da74a2ba4fe3fc52846aae2b1f11160a5f334589d0e2ab3a55e143230c5135ff1524660a3499bec8a8ff0f6a2c7e7e1571548d4e14f1547c142354e2172747ba5a62ac832b3253140c2a56099e27e5589fcee4f050559f86d30bdce94184148c828ab7b86141cfd8b1f03de4ec59699e6ec4425edd408a546c56c253))))
(br 116
(k 8 5 12 0x8d1054d87347a6447c9f89e9051eeb829846ea3229442c654e10a414d8852869bc255a10692bac93b75322b44a55b1530c44093b764a8ad64574daa5859235049984a848593b09a531fe4f50a411276ea648aa8a610da30a3c1a4da24e529a5ba9b888973744b9bb113881fe978292727b1b8ad6449c45a3c47a2e433691b455273aa944b8ffa0c2542c309391b15858a18284688db688d2867b050ea2b51a11b3d41c5417d5a4dc9f85d50cf60a15b094695e3610646c54418751a55b0921211a9bc6c9392753d3c94c64236529bb6828c240511fe36a773a148d9ec14e6234a514a14e8cc6edb0527e518ad46c25fec1)
(br 140
(br 123
(k 7 5 12 0x99a3cc31111ecf26e75b0410aff70945215022064606f30a3417c9e810597f9028526e359067510626c409ec2770283b3d0d82c512e678a1a3c47b15fe3fc419fe8160b7476884cf50a10642b0430b3ede5a44ba7b092464b93da5bfe8625c84b3e5aa113aa68a1968e1102eb25240b7411b6d94c15823046093c104b6458611174b95a376f13a52d1e57d571024796120ccd06eb0dda2d0d9e71)
(k 8 5 15 0x10aa303fcbe85518a3679849b851cdcff4684905f51bfdc22367a21c5f0d69b86f2fa349ec44bac111b708889750220646234e108da9e7a22caf4687fa0a8307d97c6d69a9e86818a88dc2443cdc3fd468e83797c9b0426367351a0c928d08dbfd0e850e136a7499a3646d0b4150635a0582c503fc519255a75608478a528e233325e4f441a8dff1540b7499aa64262e5c65a23c17da6ff0a59ec6c8a8837f91b679177d830aa61ceaed31fe97979d46182fbeda625ce68143909252af0810e642cf4ba19f0976c6e0aa118213aeb30467a3d46374cf1c2c1978dd1f68488b50b3c6e9fe2ab044259e3fd8219e8f30696a32126e847517330a596d1eeb6788160cbcba55d390edabc545c61260d2c20e52047db6373767dbc948694255f4311e85961918a596e5e29d2960bae0a71))
(br 110
(k 6 5 8 0x51873286a8a05a6256f785c743fd824ace223c3ecea87508ff07f10ec545851d85a6fb40c543ed061c55a0e2ad958999cd2bba91f0731a53257ca731503332c220c567b11)
(br 86
(k 7 5 12 0x7f91794bb452546629c25047fa52f75088506d21516e119e13a7b7b88b13396a5d46752921ace28d60893a4656c50c8cf6c57d95933c3de52252f721d32a10da1a5a6e192c2411a5f1c4e650a16182878f876a85f7152564766e49d5d19e7309bb3ce25d9288dcdd610c134946850d39f99e999e84fe7a75b4c3066e5714e4dd1d127479ec55556eb69c95ef11)
(br 98
(br 138
(k 7 5 10 0x236a70a0c6d0e20d46ff2225080e28b299a4459050305084c1434cf41fea79ea16221c4209754227f4306d458821ed074f0a788cf502fb0d6509054088d20aa12688d11b4091b050fb4591a4be3622d29c791446a5e2052725f1b82d354e584ae91f55abc4091b1b116213058dcbc46a8ce32b)
(k 8 5 12 0x7087b938e1036b867a4d9ee4a1412887151cac97943279184deaf690a71ad5b97dbc5388d7ba143d94622ca735a534b11b3d8a30f69db4c9d8309236939020f75864e8134828c6c286132504f34e4e49ea31f1278d93d1430992893a843089d38936698f9ee7e50c7b92ba591b4de4e27a38d47135925693c264628c1c51a4ddb4137419fbdc4fcc29ec6c5085385d4194cd22086d23537271295194246d274d89d91b45a744e4d28153846a2c5394c4109d4595b46c24e32b60c149296149dee3fc859e87bc744090b3d0e10f7938f738a8a5d40d34f649c82a6c9ea9d8311))
(k 8 5 11 0x11145c97053c162212782c4656181209b495ab29d1ef11b0b3c8a9250cfb6a4b2b1a6504fb8d8cf34e6e4dc60b4ea73d848859177dbb425b2945c8dcf5f71525a9e8679371d1033d92c250e0accf63a85bb41c241cde7a12e4a4f6cf30657097b89723715236455f64a69e2bc7f1c43892ec325a5363646e127b95b3c2469fc7dee23eff8a89d9f7290c325c609ccbb379385299e85212ed11e2888f18251209b4a094123ea58a8c184976373d0972e89723693cacda24e8d8639e974214c61ec3d916339588f14b1b27e93ac25d2994329c826d67c960aa1)))))))
(br 98
(br 123
(br 110
(k 7 5 11 0x17f1567326e608c193a6c0e69955c7c2ac4e53a09b809a4a5aea9e462952b27a56ce693d063e4dd1f2733b49ca0abc408992041b55ea1acaae4b0511e0db014683da028f4e9121ec45a9d2229d822743fe7a26a9c4e91e5154e5293d0319)
(br 140
(k 7 5 11 0x8dc944e88342a9c8914e474a0d761214b8ea9c52e3a4dd4b84aae03230a250c85c255e0bf0910928aae6e13a42d2c1374336c251153cc44444ec06662468d09b4698cb4ade2b70231cdc9b946ff08d51a761213b091020da814db4ca111b4291b4ea0d4ec10a1459a692905ae91f46d0528725267019c8831860ba60a9dff0528a9189d60c0696a5)
(k 8 5 12 0xab42838aae961559b88ecdd4ed36095526e236f35d91829d325130b374bc26d4ea18ab4cc8e622624ac91a56ad50cdc98a46ab92c2410f31448ad5bc9f9090d261214a2899ba5a22440a94469562ad39b4ccd4101b66ead4782ab6349e7e7b55c9460a8642ce614d28aac85d4e4f3169c440da7b509a62152714b2750a49e127b186849b55603d9329d55cb6c21567b294428a110ed33d98252c74245a61571f4dd426d0c18e8ab294c18f8ff4de468d4dc044fe4e2ac5588d4da9e4627e2764e8927a2764ea513a27496a249bcf6de46e4f410a79e89da829d24660cf4608c146a6cd21168152d763e14aac873284a66d05b1b556273234fca69d23647a6c2bd42528af27ea111e88a94da5053b3d9289129a38a247fa124e6c32311b53a9451884a8e6e4ec4eb4ca153b065705)))
(br 130
(br 147
(br 78
(k 8 5 12 0xab0de55951a7bec225871f071a794a8f82eb0460881304bf817aa0c7d87dabcfe3eda6cb1964fd8630d4a15723398911228490941b047a9823d6467151cdc145f64ac5b9ce162ac9edfc48b0c2dd83418fb746e906296cb91840a948fb74f6156919bc836991f0be1031b6991b41b0495b747da7a2acacb76532339a9cb086f20d02102b0c6c4985394a819e9ee9a0f6ab05fedf1ba8cf49d93d8d927619f8b7196a9969a0c7dbb2504c96e736e842eae99304558ab4ccfe3e15d295f634c7d9cd4e32c51b06fba7d84558ab7acde4701)
(k 8 5 11 0x29c42d1e2054e91276375156584a5965390c52836b754ec140841b0c20d861b64aa5142a78d9fc0c26d9284992232d4232c8593d02fb9492b136174833fbeca6c9636184929ea5d0de812161c6128d0da3ee7e73a2556af0c39d86e9c5f649417512831f684a344487da25062128346926361ad1e4b438974426228d089849ba406469955a8c29c1b4deaf5090129c4267a8d0813691f469092ea862a14e6d2128d264a78af29df7299189134c494209bd42af6e93710b2171f94a021ee5a992564b5239bc248d93d9491b4a43d83dca4baa136a9d8273))
(br 141
(k 8 5 14 0x2262375222285864fdf7151ea0a58f9deb24fca5cdc9791557945f64641deb229d2273929b43053244828c44c122c3edce84a0c3eca788a9420d5e20516a18a8a5224449830908150c940d328583091cede3ed098ad641062eb05420baa77d93f27e4fda69114e246a139d464a5136cf452838b0d397a8a555e5629460d04a0c563e14ac32574b9bcb45387dd2d4a6087dabcc10fb2fa462a4f45067ac30a71476dadcac3f98615f096094d2833d0a72fc6484cae2a3bb78b71ea4fc509375bb0441a57159ec243fbec20cfea728937256ff26e5b94929dfe910ff47d867da94295869cbd65a8d1259f871496a24fe8229c69cad824ac7d8fbadbfc24422e6e41b067b09279251ea4b54f2f9c92515955a9c9cc8c5b9162ab3720e1204897eb2d32128353b04e69d)
(k 8 5 11 0x1370d395a73111ea182f5418f5558ab698af7d82ae974f53c8ca0a029b855a2d635784cc8c4ea945295794b05a62ae7e1eac1182a715e9f9c42b33f55984a794f39d8273b7c7c34c29ce7111fe4ec65822ab5b2bc5592594b4c28dfe496534b9187aa97230a1368914ec967f090388a097512698f92929aa7a1217488b7512ab102205163fd82a56982841c6228ba7caca5923b18939fbec388714093f2836f27e0be7145a34d227aa125238a3612ab5793f0e2ab23c911f647a9422d09559199494b24709276fb7fa354715)))
(br 81
(br 110
(k 5 5 8 0x55a64ee186778f8c38cc040834ccb455ce6eb1108b8e855a2c1c51248bed1b15)
(br 125
(k 7 5 10 0x14b25f1b8cb849cc444e9115689cd6d573f13249c1c51aaf2f8af1ec4cd5656c9e1209d4caae032327238470a0e3214411b3f8dd2c9b91b4de4727848931573988a2449e2e386321338c88d93a760288a9413d2eaad125053d56841bfd4a2ac7fa0cad0ab35834aad068915a44901a59c51b15)
(br 85
(k 7 5 12 0x2365765a71232e111e9f9252329391930d064614193ab71715b2151a26e938895b6969ea653a5198c24466de24b6f93919998514b45153f0d33944a36ea4c499a144fcd6504f656e676f9ec449288d938f60c28d11a1dca29991c043894113da0c44ba424a0a7b11568ad203191193586941a2488a020c26b8b86b17e1251101919c51b15)
(k 8 5 11 0x459a41763642484bfc9289116851829d22a0d715848b7c6d099b835d2e021829d2673b08bbfd37848c180d2c30e224cc10715609ae131b2f88bc54305fe4cc0453cff8c901ad8ad1ff194041855a4ed6cd64547ac5e364a47fd243884de526b6086b4dd3b5795c26468d0419876f8d846d24838a841a3448ca44555b0bf3130ab420d2712b46c5636465fec1849194b44263623e568d23211f2b4683acdc42c945164e4ae2a5d56d9c46e7e4295b282838acf62209d3bb0602d3))))
(br 67
(k 8 5 12 0x1422849d5685695c9ec7d562b429d3a8d18245502a11f60e25f0a62fa8488ab62aab99a2c568c129c53a751a2054209fc25113d89fc5d1947e2a5327e4fe2afb5591514f1115a61a3440a124547dd2d3d27a9b7fa84fe2744253a8310a0bb3d8487dc5502a107b508710f629cfb28a850a24b31384814eaac222a71172d558ff07560c2445c554252c88c55f6ad39c6c42d1620e2e1ec80881298f544a748886d9993d23e1232c45c0440a862a85559192461572399c04174da26cab1574b918f51b48d9cd830908dcc4da46ce64cd1bb7c448093d0daab1f6818b88d97c554ed3)
(k 8 5 13 0x455090a714efb7388911b15111539f6a541c6c1f7099383d53a832ac2756e568e7425828d8d9cc399197d8b7b9ca5bee3646cfb848dd1f68c8a6b9c9fbed1b1b8aa2c6e88155840aae3612d8d93f7da35162ac42491c0556425f69d3043ec8f3054222a98a9c8a93498a75571b23645484c6c4c61337508809018cc548a8a0a848f84c6c80cfd562374d20246e133f7da2c1818dbfc49e630b7a889116ad08bb4cac45a948ca0432d0aff8a91d0e62628d47a9c4682fa36628b236216739b94e0e68d29cc6c184b4c46e321122848969cc5198a88dc65f628451485c6e6260a462aca0bee7e2ac55cfeb68d84abcbb2f)))))
(br 96
(br 110
(br 64
(k 6 5 11 0xf525620d2b26e4e49dd609d93bd53247c85a2a36a6d170521639d059388d8aba48b92745ec27490511727c9d123f5190832c92905f2cc7e4f054ea9c26511758f522d06a3)
(k 8 5 14 0x22331414419d41fc8b829050ff153aa848f8d31fc74936af28e4e11657a6c9e45c8ba2e2a8d0fd22f274551a10f1722a8b3aab41547b92f8aab47edd41c6322a8fd24649abd370546893974416161c8e94169e416567522282882a84ea991863a519858773892b22b31508e91d235c9c7489382abd368d07ba22749151a0d68b10f173aab65210ed315a21e2f4b09907ec5d5a75445a651cb44c84dc0450c154ef7136509115684dc14754892b2b482a6d1b279b9cc4cdee23f055b9115687f116890f7998d38b88bd2c4fe3ae945ab44cc4595cb630e2a1fa994b91d23f1556a8cea34ce92663a62e454e945ab452e2a4451509e9944a8d1aff133568738b90b7a9272dc3aa8d0b45c51a36024c420d468d8c89f9a6c322c4c88b41a8c738da91848e96f79e87f1a6959bc4a67aa8a6f2393a9e0a9d))
(br 86
(k 8 5 14 0x7491ad32665192b11aebb5c64979d28c98c938f74f6220a62f9d418cea97087a0a849595b154ba2227596a3613370d38888d0da2350a1cca28eceb370ba234a169cae131b13d25a504e18ca5e129d109a58937b83f89998ce64cd4709918873dc2f88b11737a5ba5425bc4dc45a6146752124644ecae5a5f15b3a9ec88a824ae1299a2d2eff08d9cdfe4dc7f529092129d28299bfd2e4cc4cd16a523684ba445a12a369bd48f91fac88fa7a23516875088713d28e3e9d7380939590e6f09112a72521ec572623b7f84ae125f0767f9ba8da6fd2321551a4642f85f2862ee99482964745d1648d42699d451909938a3216e98ba3484846a2d42235ce0e939a3484a32856997c51942469c4535a6a78d846a8c4c65e34c7122d471f14e29d4a9788b51c65ff15)
(br 122
(k 7 5 10 0x419cc4d93c379421cd065d0871fd42205016981ccbb1b20c759379392726f6f0aec38dd560aa71193f4b229c82b4c9723a30da6116a78d92d1372399a85fea50da3ac7153832e4e24f09179a8a9e36132a30a2519c4f70541830e0a22d46832024148ca470149d46892024f495c9c9397c36a0c20e4e8982a9da620a61a0d2e9d)
(k 8 5 13 0x8dabc9115e488a361846d5e9b8489b30c51bfe0222b2905357895d15d74f30c5789bc6d06554e740c26327115e4053246469946ff6193724e8dd54738b7a06ab1905ba4e6e2bc41bae373d84a2448c61ca4e60aa184ba738d84acbb4f424419414652b84c6d5ea1051bfd011964266e1a73342449147178dcf5120e737039c7e0a3dd058dabd42fd12e0431a936811234d92eff1068d841c6d863fd4f0527a40c55d21d27f0f77ea0a6d08ca2cba46dd221c61a6f317e88da9c3a86122c9794b0e0a4644594e53c53c669687203058abfd42a508db9e121eea72f61dd0309aa89714e45da73d07ba06aa3ac11a619ae6f270459be6eb721239e364669607f3d9bc8393a9e7b05448b707714628d1a897388ba25a6fd0f78f852b0d1f938c324e1bcd2a7123aca26aa0aec9d4f239ec16029d))))
(br 97
(br 82
(k 8 5 13 0x28cf708b6988b3589ebec8c87f9eb4d471522a216a2888a593af78cc1446cc24cc45d1a8ca8d02f51ee8d88d23c939370fe8acf637118288ec4493893c2d2212593a6f6f88a3c456163dc43456228169ba44ea9611ea38a8f74184491a41946f71468f13928dee93a760a28df6102834bc044e4749fc9723e2223c47a760222e9d1174ec9c828a347c451228c538a396889222a399bfc24ed337a3d222235d09780a8c52d1651bf480825e22d37484ec05472740b74368631bd164b48fa2cd37f88b9b49ba2e3634c1228f69c9c8c89169c6dd247c5650a2b31f8a8612564d494db1b25e0a1848ca3622516ff1368c8fd408fd415197fa15eea1)
(k 8 5 13 0x1ee6d224216d374adc8295614ce667821e628a97d168d20a9682ec04ed6992e45499a2a8d45b741f6736991511569a9dd20738da9d0e2133d4c4890ff46e62a77b8891a6a712e9f93f8dba47d956877a86d1f61f67369a9c2ae62f722a55a1dfa11f9eab31b0fd8d9eea711f7b8f74493d49c3a5068b8aaae0a8504bcadf62accf25e0a50c9733c67c163250c25dc221cf7a1c6417467a9e4e1ee718cc151241446ca3388a3ae8d3574db310a320469cfe728933c10f3344a5dea56c9e8d37acc48287fa3f330f78fa4f0544a5e0208cc06662c2811570193cf445d4e8714e4ace20d68920c4c8e2b7073558a748a031f93c141c501938812032d8ca8dba9d))
(br 91
(k 8 5 11 0x8aa944490256a2add1fc7aa323f493c05ba9d12957845dba8b2bd4ae925237446c555e2bc3ae223ad028b528a7101918b6af13248e32eb1d60a7919fc132a73f9ac7696e4edd4ec143f62e2051622c774e83a88e8b41891c248a91585bb44563a85b748aa2222b0b479272331528a11b319bc2425b37228dd1448b92d9b93ceb1139ab48b91f29e4e12b40da62a22a8b22a4562e8185a95d20618fbfc8323c41d7449e1630c94428938c2f53687f08393a36f540a9c4090123685a02914788b11b9e875c8d010994ad02dd939cd4e1239ca4e771daa30de8b44a760ad3)
(k 8 5 12 0x1ecdd22a6eba49391a24a46a4647dbb2721315558fb08d11aab8a91f939d653051a6112fd112225fa8b82a9476814d2e712664b509283194b9ddea0fe990972472720c047aa0c2e9091eaed2127aa650247d2312393bee028907f918dd8f8a590b939edf624f51466127182a743acfe22446944386129d4b9092251625a4d232fb27f091a629ad38abfc144475a73f9888492d465ea9738a744fc8493f20cb485a1242446666fb7a90970a752e1c3093fd166b9787d9153f93a276668b3ac889374be5a4bc4b4d622b3d496673f8492342c7e94442632e14ea5d0ead)))))))
(br 139
(br 98
(br 81
(br 164
(k 7 5 12 0x1222b582fd296405195048fbfd563fc49b05a6305015ac747d96ae12829181e912ff69849e46f55a842682891124b662ff0f596c8d5699212424f52322361c557277ac8cbe24d19296ff1239592d93c25122022dd3d49e131b21210f4b8ebfd822acb72625bbfc4996e25b1b52dff1d1230ae917aca62a8d1fa3065a404fb1fe809834b8c822b2991bfc1fcc17fbed1a232234898abfda6a5)
(br 174
(k 7 5 10 0x3843054b2d123275726083eb854b191321d55a1ec52bedfe2331d4eb4c0f695bfc939d63a41c1c5824ae661ee2aff7081edfe3fe3af540532b50fd389411194ec04424f64cc959ec42c54d2ff8e8ff4b4989ec94c8d32ab107528c17fa3a2470727b3112b38906c1849078087fc1c839013edfe559662a8d)
(br 44
(k 8 5 12 0x899bc6c88a3b332dea08832d58284a47271fb39024652fba2891d3c55d6e8315129888e14285d041cb69ea0a362b750e1107a0c761224491cac7fc1e2a252fb7e8e13043f54a60cde323f4a094d304a58cc76034b1562acff4688d488a5608b514a455fe8d7082950655cb40fe2ba263655a34ad9fe6995b20d561568346c542f91908b34aad068588cf42dc41884a1656ff5a84ea4cff698448898a90aff5593d1122ae7b2d112428fd8c9762222519056a15feb57084ec644191f4dc837fb4d4a49cf541c83a571514a2261224ef580a74809010c26b0f538ca6462150988aad1b71)
(k 7 5 10 0x4b51d173111722e54afd04955899aad063ecab2d5732725a8e89bab72d8488cae5fa14b19173110a55cbf672262ab13a1ea7155a0c558fb46506b99393c4f51d9b94b22506474fd5585ac7452bf57261083468b516a837f8ff10991a355715))))
(br 67
(k 8 5 12 0x185151f69e964b516a9d0715ab0c4044eb04dd8e8a12328d948dd14ec12867a05aa748b1d0dd5aa66b207a93d6b0707a9c56ac117242b7441c73cf4368bafb5a8fb5087d83fbeeb3296ec5502244b91228d9722b5566d1155a8a1c55ba811024dd722b55626eb52e44b62a36aae6639cfb8dcf6222b4dd0b25ca3440a854a8b06d4586d4649e3046d48d3a32c446326e9428b4088116c7d9164e8991117da04833d09d0f6ff8ea2248d03195a86ea7a1deb227b337fc747f9298493f1ba7fc76028d2323763a811124dd022241133136a345a90a819ec45560a68122227441a05118cb054ad3)
(k 8 5 12 0x91263091ba2e8f5918e152bec2d53a4ac2967efb61a044e8815a84ebd5071b1fa5ae2a232455bb11b78e71f68d17222252d02fd27881222b98ab74929ba296a2a04b98aad67e15a2b54a8d11a2355ae70e11f6818aad6368b14b5a8a541e321f63d6027ed2636126fb0fb7aab2b59f8b524c24e326ec748a916475268d13aa520e1ec4962a7eaae82142fd7d927156fd8ca055e0da8b099acaac38a7414ec1285162642651636d65564ed748a8a722442b753d0c18ec65fa816988c9153690120f1952a341024f83841e96811c252d03598aad4d72f)))
(br 90
(br 92
(br 138
(k 7 5 10 0x6eccc74abc3ee9a41849546812b4889da4450940cace3271d21d2af838e99592b20ca508b6ea058241c83a06830b2729288b1473983a5658440ce67a5749ebfe82e12463c883578ed20480c8c871d676cbc7692791ba4103072bf11a6cf4e620f61252fb10e7489a204839eb047d8ff60a8288ab5168d)
(k 8 5 14 0x27a99a4e8113345a944ce324ae4f110dd5687113ca37f9233ae0e48c9ea165852938d2c95a47278486ed648d92b93ba41ce6e70cf6221b4610e28d111a688f42eda444479ea04205d69e89bd34a127a81a5c241c6962767214b4b14b2fa4807151a0c9e8b446ba22d379eccca694d8487d9ee5e9e90944452a3c528f68151c9e32ed1ba204858f65d6084f602c18d84063f3346d16465072566ea021baed8c9013751997841a767a795790120ee11824064e4aca599c65471d13d888e985843c047495b0b8d9010f6e110151a944092b74c464f25))
(br 105
(br 86
(k 7 5 9 0xed119769e48cba43751976bec99a3a8cbfc39876d24a34284ccb5d216e515da7125b2314696b065709292519da505291461f72950bb516252a096448d8285d251b15115369255186927a2ae86a721236cddd311)
(br 140
(k 8 5 11 0x2c491cdc7594a7d8e180a7411136a9458b765aff14b7594a4cc3dc9dba8112b08195c45d67d8c6202b70e2ed2943ace71120276827ccdba814589ebb5012c693881a2c4556a72461da7349c96c2e5223b374f443cb5fe294eb29a3ae7a22e661f6a71ee4eed40a848596b2735352c3a5629d21693a054a40480cf488874a84e63ed3b2d608409d28b1ec1da39ac65b0b6e899ca458d1496c243b53d40c45d683)
(k 8 5 13 0x3ec8580fe8376bee2add1154b612e90e61cd420b18dc55072507fc55c2495271ba92a1c3ea8e3b0123a7082cc25d221445927474e6796e9090b616caf1b0997d885458dd3d8792c87b1e4daff1da22c4d368588bb372c9cd421f6ff26e2e9cc42a2c2763e7b3e91515640c44768399b622e91c211d3cb75030123a60a2a1e43ed0eff274758eb406664064e816e89d09d369378494b1b74a0c3b6360ba1fd4b157d8318e66d22a0dcba817fa843fd4d8a840c454a29a4454a8316728911528ee362943feba1b4b1102a5ac86d2069b157d84088143c45d67d20cf445499963116e9112bc8aa122df3788ba48a9f620622dd3e8a483f96d021765315052c565222add40c2c46cc624eed3c92d74840d25379ec25432b)))
(br 97
(k 8 5 13 0x1eac11ba454a549e021fedd1016ea96334b2361c2798a840c74b73048aa94b21c3330c13090a3ee2b1b7a87fadc2163333203276ecf42ae22839ea9392725af58dba41c56e49c613689ec45163ec404f5468f570c543a86b40a95468f0d6445163ec8b4ce0e40496c44495024962252d1b49e02a325a4e9fd4a4cc4e8e7276e8186928fadc7aa7aff23643c0428deae1133458e9374fb36c441c3734592540546818a9f47a96e3d4b72562de7ae18a87dcf64e47c7fa323863627b1d84a1452a3670c5516a1)
(k 8 5 11 0x854644090f11232404f53f838a047a91d09af5a89fe4e7b23a7488ea22b76e9114ce32267373edea8b10e4c896a7a7ac6c7abfcf625a8ec2c465fea545a8446a4621e221e4873fc43a74f60ff8e8ff3a91452612919197f9c452dc213e321eae11d71938a1c3843fe331d23a7fd64e27f519090a3a49ba524e31d11d2f8e93791d7fa3446428e5af57fb841b4dd464bf1145ab48a91d808b1275ba1d299cdc456022c5d31b074c9ce136a767a13b0110996ba422b29349298e840c568add838a320450cf47d911758f674cb42c48e9d6522c53a42c25345474e73349d02dd8c8b1384175624cd244c842e36b12e89eb842eac4b2384da730e1388e136a748c9278e90916e2670b8e9332671dbaac44256e70cf4b22c48aa3b3f38a05ea83))))
(br 82
(br 105
(k 8 5 13 0x16c51c4456a23310fd1d2524f3155083c8533fd255ac10959e542475d23ed4944b0c949157d861197378c90e1f6c311661a243ca6e4dcbead5187f0f28c9f48d88565a843d87f1965f49ab56210aa122a7d0f2ad23e368cb1494dd128b1968d933a594b8a924f20833ca2d1b3fadc444fa4dc7d8ecf2c39ebfc608c324a464eab16e8fb5384b64acb384fa30c2456e593f5129d0c38a8b77e843bf47ec74958f261c548e861bfe2a21dfb3d50850a571d454958c38ac45d224ea11121bd06af1d27fc746190a43860a0d46fd8c83cccc476162327988c9c163338c9fe107197e820e4e1fd634d4f622b705b9e90a74b0dba81)
(br 92
(k 7 5 10 0x4951985a740a6877e89311aacc5427ea49adfb1b7d8612224f5064f2031d04fbbbf413d3976bae3210f112c2758a5cfdfa9893310f398893dba8b119a58fd938818a8fda488ca92fd455261fa890fb93911999338e8fb4cc29a6b4088160d2dfb1941893c651d266466a21ec3cab51992bf5cea3)
(k 8 5 12 0x1133d22209f3d7e8fd11e2963c93d033d99b743865a3ee521f66b9eab45b8792c63216cb14e845b7449dba8188bac309623d47aac64620c6110650ac493ba63242c3d11a530556e9ec47e7a464e15891974a0d3aaf1d27588b1d2e75388a9fa455f68b1468a88c9d28b28c8cd251aff5692724f1923253bf442e4e49e3239e2ae90a3938fd1b63213393c6502f541893bf41e5063f517151fa7483fab456a1ce945bfd42c120242c85a15ea22a6d22a79969773d43c84f2fc763240442a0420c9e3f442a04f33d1d240899dee224451a13952cd73d7ecfdba4951908193b743756e16d3a40880a567d9032735cf46eba4fe24f2b14d809017ed2c7e8819389f97d1a404893fbed46c3)))
(br 122
(k 7 5 11 0x9789d99ab46e95a274dd58bac938ab1027d5881c666832466e8989baed9786ea47339e9d3274eabc226664b470bee362ad461c2fb1ba2362a0f29942a368b50b0c5887088b40a8c84ac53a106a309d93a5a9924e5684f64e4b6369d41ac5f63fc8dcdc46e3a99508ff14e810a11dce64393f4cd278ea6457820e16737585ba745387d9cd068193ac5bac1)
(br 110
(br 138
(k 8 5 11 0x8d1d2ab23a1dd2b94a7a2172974adc8ea52474ff2527969885c747fa3516c3262216e9949fe2bc8b1f64447169bfcab65ab4a4887a08a721c43d050240469a1dfe1d2732bc43916ad15a9590e32e5e4fca494993c2dd28d20652c1222129a59d48d3a58252d63758839119e9e48893d4a5d2eb1fa15b291fa87a58469e48715f21d1b1d9e8afc45d33f4594b23a889144987b97d8c979c43b56e22c48a4d1a0ae6d07b36c953d88ba55eb908120d820fb0b75875216833f839ca438aac5b90716f1f2869338ae55e15a13f989dc2848b3d7f9e4106794a61642d02126cb7fadc1117da0c811f6ff3ab05a6b1)
(k 8 5 14 0x12794d241e487a4a82fd12760c041c55a1c56e5cbb429d82116fd10b24dd7195ca0441e72172eb15f07266858a760d9e32b126634c7fa5f199692f7e8475825888ec2e67190794c8fefd2661ff1996806994b055aff2ddfa4fa5834ca47ea3210729759862971911158cac588e95091d162b756cdda72d23a97a0e1d6b78882b4f2c17eccce6233292031d0fda483ece6c137cbc4ac5bebb6788ac64e750e93f54249c93c2d623a4a5aba93ac4fd4e8a0adc7eb4c83abc7e84eac4fd699d6464fb15afda593c588b1369073f53b391225790b2624c616ed2053b276585bb4c3a4e72712740a329d6183a8989f6ed4e96f57c9c25e938c898bb44ec9e1649e22eb5cc94988eb4388ea84758a1127509cc9d1428169cf56e087a0bf411953a05fa9d618ad404538ad16e99a28a7409ff1d1379ec458285))
(br 86
(br 138
(k 7 5 11 0x2dcac5893d50ce91261d44294616b1a48a71d2a191729369cc45bfc4bd5e3f4d3458fb13145a3e1268558b4dfe4448d0b23fcd28555b2cad88d7f848d113cb4c9896291869cf6231b1a60b138b4e62ff2c8858df1b1a6ff126738e969ca42152673ac4176361a69394a4628dfe8da4b041cd5e088a351741559411f42c5da79234608873c8c146d74459b5f6b9)
(k 8 5 12 0x1070c196a92e900ef29aec648ea334960bf43f51a9687b3ae7a3f53da58fd4c4609dafb93844b8476ac4658af5ca34468c18ee14b232c1bd1ac1146658de5bb8424c4988cd2dfe8d60bf428ccb558589e44c4f2b769bb6923b458a6e1bd0770865a1ca325e7976899894bfe96386c2c17ed7434d622c5820a35cb9c24d82d370849851b4dfec17e8cb21665aac3cb4ddb493ad140c68c9b56224e8dba49b95158a4c8c9a6ff6083fcdad321d961d48c91975ac43fceb8c8eb438a5c64999d6872cb2dda27acb7ea141d4be42dd63f45b4e90b5883f5a69d2223f50aab658ed44436927979bc5787ea4e3f6925151b9c7e9113f51e45aad7325))
(k 8 5 12 0x439153fc2da7ab742834d6e8918610a895bcfd3a1c240a24225464042254749269d42931b8087da067b15046c760208340a8e323aa758246497839cee7939b048d917151c292a7572fd0ff8c8793acff3e9150858dbfc24e4de366d4288542dd60ff42ac4e98a9cd42058c65d67d051c650a894e842a2ad310a3a5a69d12d15661157279288d1d2ab8a92523292cbc98ba53aaf0a13e842a85d63fc07985c9e4a9d07d3c88722aff21281509090da710ebb796f42e662ae4ea18ca15a6b16584e88b12997bec4467b234688b20f2324e88beceb4515e83875c2d5642c93cac91a0efb3c82bc5558a232727255bae3223627efb939b4fd23642dd62dd2f579d5432508b43946524438afa4a84fa12945d851a1d3271d27595e8d91c5572ed)))))))
(br 130
(br 92
(br 64
(br 98
(k 7 5 9 0x8d1ec2d4c1444f71b3dc3786f559251422848ac9e16433d88d0e25b49811b295a9c47706f3d9f4e6af15647cab1867e2ac379849c9c5ee1ecfb2725b14ab78d8449c4389bcaca5260d2c3f4e24691d2085b5bc6c478c227a5b359612c21f56a6ba68931f65a8b66b38cfe2a8b)
(br 70
(k 8 5 10 0x2fa4444aac0be9149bac2d87b96c85d0d563b45f07bbb4e25b49a5c16a5b558fb3ac3ece25b05d2a9092d97d26af0d61bc1f6926b5b860c74af41ce20d2389343748a8e9aca60fa530b629a4d2e1ac3e85b534d6b714b2785b29d560be4529a57a0e4fb09c48e86b9f87d24d2e538aa2c1171d35817cba1c612eb2b87db042ec2476a12eb0d660860c761327498bbadf437b8a7a3a8b1eedd1ee458f722d269711945b05fa139609075ba2c571f6458e91ce5d3e893a12e91f65d2fa4d5e73)
(k 8 5 14 0x3dca69f42ac1f5168da3dee11e8b11e529e452cbeb57588922aa5d3546ed2de1834b7b8c18ab741db391ba737bc2c22c39a8dba13fa4a2c47e92a352bf42ac55a8cea1ecc10ee1ccfaa36e83da0ea35287344484cf451a227d0ae4e67aed5ac9c8a8de216530b22f8a69313f93c1d2e4fca1d2ca33a9270b09562a8b0937b835bdd460eba291d8aa5c39a0e55459f5ba0458ca4e731ac8e9234a5da1eeed7595d1468f4a4fa1828b1ce7ba9c57a188e9db1993d2c458732babd6a7106b518a5949b0abb151f5160de041359e46e9bec28b0d64588b6ea8d4ab7)))
(br 164
(k 8 5 13 0x5aa2b4d162ed0e724a795893748b745892f0b19cbddba22a8da856a1171b5298c28aed1ba55975ef0b0b1518a13a8af28458939a68a12248b3abadba22d4ab711b398c24fc28d2d122bd424545bc947548b14228a1459194b8cf28cea1464591547437d748a7b23a896292314dac974ed18a1cc9fa5cba23e7b919094fcf7212970be8b76a856a711373fca20af399754225ca176850abc3748dc545bdc522516283ec553f0b7a3e5d9fa5d4afd0ff7b9099f8b78d835a773f0cf8d8ff2de7e8b16eaf0ed2dc979f96d5789fa5dfa33e37293887fc6c38a37151267303997646af50884a4d0b1195b453e7efd3dd261ee5f2129da5dfe712120be935787fd05ee8d97417d095795f0a70745add228d)
(br 174
(br 70
(k 8 5 11 0xb720e8b12749a5c1cd3a83bac4ecba5b8464bb294991f2dd2922abc2ae4639824cfacb129769c516a10a09e60e16e41e53154589307949c1d2e2ac33ce245494c8c8a93578ed4a4276325d0b6424e605b26c6516b775a4448c53398579ee48dd6315272938861974ee18a7118a9c9a4d64653911d84a737106b93a3f41084a4d3f4b9097bbfc4248cca5264e47b9cdd72322b0453d16848eb143a7a2e7e3049f982dd938971611c5173f7e8711d631156938eb1f22a2f85d3884b9d65d05b458eb4ecba7118a4d5f11)
(k 8 5 12 0x16d46305114b8455424fe234d13f60cdd16a51276e8795a84b8f2b10b63b845c444bc9cf2315287dc9c9f9428b2223de32938a19bb7449e22b51d624d5ee73e98c608dd3053a244244ea08a9137a75d613a3e8ed489e5461f43c83ca4d229d5783a915529e41add66f45adc2ad222448b6e88b0931d60f3f12783bdc1e43ca4c49a5c8aaf3e88b16192962791625864e97129379d53a1f4a2bac454fa69075bb516451117682ec4445bb5d63fdef431da3b53a44488974fa2b24fe225d47c9d6a7114207550b0438a8c13a6f38abd264886f1827b9d450a9516c5))
(br 44
(br 184
(k 7 5 10 0x20eed424b6930a73d830a4d6e2444f4691193bac498fa629111f6a514a3edbafd2f8528c2795ba8c41ce21fa91628eb0a275c9c3b5d7091da75c6cfa25262c8c2a85d144e25f1ba1be4e8d891a4c9395dd6b74e9cc5281bd3af709d5bc6ce63f47ea12a0c769646c3e91a314f64fdfb119ca2c6e9391f56a4753a0e23dad4c613f9cd7d1d7e907504918932fa447ec451a97)
(k 8 5 12 0x93a742352224684add274ea4c838912d64e7b0939e48658492ce47e91a474e34b2d956f7122236795b9110c588a44848e21f54a93938488fb111159498229622797ea8c1c56a3dc2c56eeb4e87ec454108a6f1417bb74388eb24e3795d6e9d24620f2746d6ec54889396e792524e5417bb747b9da750a0a849e9fb0993b149c8793ac37b064e3acf711da0a1327a58c17ea752673252145224f582314468de304f2b7a0888cf46286f5bc6c2756e375ef4b399111820aa8db2adc8db150b09fc458afd9c84fe77391d618a849c67f291fa6293927efd46c442367eed8aa2c5a9611db150fab516193884d0c9cc9eca9d388afa451125288a9460a75fa4a47d849cfe2a911fe48d047ec451a97))
(br 75
(k 6 5 9 0x474ed22c9d0dd0af1e5bafd389f48c8fd183558488ca3a713ed09919071fa2fa45da2bd0916a73c9e228d)
(k 8 5 12 0xb0d04fd112468b7112c5236aa2b6b7a0c747b8f76e8459f4b1768dd3ad6f1908d489ee2234f0a12e9ec88a82935783eadd4613f88b7476bdc1bd6f1b458ff0f662a441bd6e62a24378ab14d5b8eb88a2ce28d07ec45ba0e21c5da3ae228b468cb122eb379f49f3908b4f4fd629841c5da4e87ec44288ed389e4fa0fd3c86ebf55e22279465d67d1621dd829d498eb1d66f18248c8cbad6e9d1eec5488e712691c241ad6f1b1238487176bdc17d2257c35c443b9ce915b9076094f2be933dc488e319a5bad1a731821226f2a8465d69106b3c8de895b96a0dec12849ea442e86f4ea258a2bc3ad6e9d02c4d6eb5b8a5bacafa0e73769e44888f9ed5e2be0e1229d759bca13e850a4c5586f282506122b49abc4e89d0be5b49bac1ac4263a5f498c10ed3ed26798384ea4417d225d3044e9ef4b759cd1b27))))))
(br 98
(br 64
(br 138
(k 7 5 11 0x1110896994957d641c5a61c55e50c88db49f8a79e8a73693f6ed651616c38871538719fa2d1f6114a8e9f63edba3ecae8abb0b741f56a0b51b6d388a1a2c4987b5a893235173f08d3887d07d2867efb1f6772ed255e2bca747447a16a5071aea3ab569ca45656a564699f45667efb268566931f1f429f4d14359a4becb0ab653692b53891d27271292474e3591a647eb22d4d33ed354f1b)
(k 8 5 13 0x47c8fa6e610fa2526f07d37d74225573f27abc5594e156dd39894a9c85bed112969c85b42ebaa527b4ca4919bc8ab0ab7fc76825664a49460cdcff16aacd0448c8d3ed26ba26f3f03ed763216d378e8aed664b4b3083888cb7702a7060c654e928ffa0934142a7475fefd398a53f492d6672f713d9f8fe0e2c1468af3d8892bd566988b29c469f453beca6d267234c9b9f45263b5903ed4f3d8888926e22d4ec1a08a08f5accfc92959b0a96936f4e4c20fbaca84b511a4e438ca56a4dc711ce9496ea728b04e71b18211192ad4508c130a9cf616ca730596498a526c5aaac494b5558379ecb51126e94e9296aabac915ee0ba1ec9b27c943eb2d5e132cb0de60a9c274dedd6985589a284abaac945a942a709b070992d66e2d45e4fbc78cc37add4ec103de043d9bd4e565567db74e727))
(br 57
(k 8 5 12 0x9187e94dac9b4ba9d1ba2d48aa4a6411493ce5ba2dd2336a349291a4c8ff30d04389324249b89b9c6126d46c444a6461bb2537899293252887122b2714d46c6d6e910b74991b2dc6f45837adc3fc73adca2a74886f09b5a915322b6611b484884d749388b6129a246bb199b87da8dba6b1095b9dca1a3616e919c89ba4c9badc7f93794d76127146b04608268e230d1b155b829e6e1ba8d8aade4e0dd939d4374ea5924a46e5246c9bc9c25aff8d88c87f3793b04a26d2089288f3a9b460bfc236ab237b853b0439cda2ad1aaf15e41d16f7047944a691f593695907123eb315a4c6cbaa1)
(br 78
(k 8 5 13 0xb706b28d125913f84929213251191bd161bd6e3dc84d764a4fa5837adc236360dea7b09b4b0d74518a35b91914f2327dc6720b2a51461bd6f371a6a714ac08a6aa761aec964e911164249fcb4d61ec2946f45cdc8cb746e86f5ba2445a9c375222dd1234c3dbdeba3da593f276f714a2d4a736c6e721fc8916edd32c0de7f3da9e4ec12469492960848e72c1144b22c3592bb294942de72576528d0d394944da71)
(k 8 5 13 0x911c45084999650c552f38abc2465ed306d1baa39b836a344696ad312213b22c551aa338cfc5b88b8a83aa454a14aa116a52b4cf716aa3a48b514a22b115ab4c7b8a19f838cfe2a8b36a3c46922474e24f50926eb5308a4a472d1121c5824dd6b09a584c88c96d1ac10509fd4e142a71c56a7b1375aa8deeff11a1c5ee0e33f1bc84c8c84c4450a228d578893fc7f8dd25a89236467111b11518a09378e9848f943150c22862a6f0dd06938a362b1145aac3f9112851a4883ab0450a966e1fe7b1fec13885ba444696e52a2d4e53488d645b92929b5950c94608ffa6860d666ea716a60922508f75666e22cc1116910fe29516a1538a688b5097448a34e3853694d1134108957a842352226d42136a10a2918a87144adc28cab9f8519573fa5bfca683ab4d1e1fc14f593695e5d50a96931b))))
(br 80
(k 8 5 13 0x4a44d94a2345755b0c46b045a9093f4389ba49d2cc37fa5c9182ea352f6587108c976db1532d0223556af0af9c9191195a838c652f29678848c31914ab1162cb47bac4094a25c1fd027b5a94114a244e2184fe29d274b4e582f71622c4cb7585b1ec3f9dab514a8495ecb4088130d57271151bb371baab93820ca4474ba8d10a22c93a14ba24cea3ddfe592b6388a1ce429e474b6e845bad6a7f90b24c594829b3de6e6d609ccac86d2af49a68fd05d2fa348cad48fa9516102768b69da1754b151ee32b513752b0d9e11f4dadc5063a5923252c8ca16da2d43fa943887f22e6e61249272323f54eff09a10a41538beb7399b5831b)
(br 96
(k 8 5 13 0x4245b9f616d5b4de12810d33f4de34d3751828e6e8d0d6459bd6e9d0b14e8ff424da4dccb1d653ad429dd69d0855b9fe4eac6ba15e8d15ecb23624f1d698eb3790a1ec8eca56aa74087f8fb26f0940a3453893a05d69d44c644093a2756e11a36ad53622c4093aa39b8458eea52129d65ba42dd198d89b9e47f96e8507f14193c743d9b50aa7398b70eb8c8e2a70fb4d84e51b69c654ea51273dad50215537adc69b2c1fe362064e4652716e10236c664eeb37836a9436d95a6a74ebd449899283714dd6e428992873924f373686b1ec93a44b88512c9192bb279ba154e29c6d4fc2154e29d71a0bddfe2462656e890d2488f749ca223269bdc8cbac5ba332737a9d3a08b49e82217272824293f94bad36b722aa313a8a94f7591914b8ed05ee444afc644ca329d2326d93a9d02dd)
(br 90
(k 8 5 13 0x1553724e6997c102ed6792569d0452ac449c6d8885b56ca4d643693fadc45a6e90494e7278382092f758817b89d2ba5d0ae15d592e9b64b6113f36925adc45a60da8110993c441848176a2319162f5679c43a5258d93722b1b45852ac44a4b136c94f52224a64623c94bdcaf758adc9494c8c45bb4da7169a6c09a6d6988b28a3093645b4dd65648b1a5112532311b45b3e4a1273dbac13727a0b4deaa714a0d68d296714084de7319888494e28124e49d4d8cc44f60812be4b2711e11d02206461034d88c654633c1756f251fe46e9212eff24eb730d0492893cdc1ce4f2536c458612334c948d93a46cc34102b87336c6c28e4a9d5b892a7a9d91ac4af93d0e252a3cdb1122a48d15a78a3528a5454a347839a9c4fc8e7128b417aa05a67d)
(br 88
(k 7 5 10 0x24edd1ba810e62f885c9dba49d5d5864a9d282a4a4b1b23652840d35baa71ba1f5461fc3ddba9b91893a0622040b74faa352b3c1f53a275ba49c2dcfa14edd408814287d1da369c53a797587113a7d0fa0b652c9d3add24640aad5e1d23e94a1e453c9dba811ba42aac49dda49cee2952727a2964e933ea75a6cb)
(k 8 5 12 0x71233230770aa389ed323ea0411691448dd1da730ff1b2324f6b23b5bad353b0c425124b44f6127aa24b223249cfa2332736b742f8acb4c9936927426bb253888d9f41be821fb611fb413eb744f5276e9272bf3d7588d45a9c3f5a63acd34993d2351622c849dcb6cb40889236f54f41b5ea49e32a70a77588a288a72525fae8a729e5664e7336c948392711b698df3d44b0d22b707b224235167d40822d4eeb116af15f1111222d1e29c4592785a3d2228c3f5154491542cfa22a859f6ba8b0299b516a740b4d6e524a74dc44a7427493c2da68f27e4dd463f43a66f1b248a327ed347c4586a5)))))))
(br 138
(br 92
(br 90
(k 6 5 9 0x585030909788cf420491b051a7088cb855d11a8197860a228d3867a7911f889da2229793a1630475c8d1ae91da295828891170884bb476a23270ed83b8502a3)
(k 8 5 13 0x1771b51a1f54a8b1db4d0da759565347594a6d4b8fd1d6ed21257d741ed4a3ac7b76a04f32f1da14ac14ba12a31da2be16b10ed2b63214a8b7e8931c44992efd9f8a54a69a20462c44a511b237191cbb54628c4fd2e284faed1091e52ead58bec212ab46a96305112c55e15a425db193154615e8d051c643ca35db0975c8c75abe2c462a8df6304a37e874a2c58a72469cc154f6811fa6288b28ec34f88845bf5074749392983bb493927102a3a7c4433e2220e5867e812c491c464a3f440a8cb17d8a320e8b1d228e4e2228b5bcfddb8f2d9111262534b76962970593c8fb55818cfa590b794a05473f040a8df6c112f499d2464ea8e897126fb5889396257dd34f88abc5b907768812235751929102102973e855d0d5fa7c45d28b3885152e60c9e16dd))
(br 88
(k 8 5 12 0xa1474205427d142494a719ea11a67d408e728d1ea50a3478e71254dbee360714b9cd822ad962330b25e182934bce72910a53d115bc6cab69ab452cf2466362ad96ed11e888a11423f857d34e25d15e7d409191ec38a328f5187126d824bcfb157250e938a6c4087f529274be120fb39a0652a1216475112043690288d36367d69ad45a8531f5a61a67d408cb55865860a9ce69318255a5c4d8a7608a729250ad5a681102659f652dd)
(br 90
(k 8 5 12 0x1091099188aa34bc23d467515a41e5eed0a57d852a13494690b08d56c24a5c6c235d210962a348b2939b049792f76897bb51d8d8758a5185a68f0fa76a2c52a1219eeb979e476ba652a10c58d852a347d9e91b25292a12d311a83d2c84cf4f216546e106d11a3e9e41e6c2ab18a3154f1b9e9250fadd0ab4a6ba27f1b0ea928fa8f36b4dd311084ca51d24a83d35421c2f523c47636a114e445ba4751b3e8c111da2a2c88c6d8a6b9e8376c2ed1072394b4598246c92abd8a2ba6ec2da7290d349469b75423d54e7918a8d919495d66b9792523a710a6975ea33c94c64e2385114ec8cb3e4a6e9f54681)
(br 98
(k 7 5 11 0x1223751ac123a14ee78d9fc46dce474a7469ba8b0469cd4b11d46c255e28b1d10946ca5a625223556af2325163a2846094a8d94b4eba2165395e29c53a2d1b294088b35cbc608598888f52845c4470a25560fa46cab388ab2cd6c46e3a1f54b53e5349468892220ae838b27194a35baa3)
(k 8 5 13 0x3746eaac74817c6eed3c8429e40dd8ea15a6e9398ed1db251d28d375160c6790ed8d83ebf440bd4f27353b0c2d9ba16c69a1329768dd9e869a0f2974adc0b65191e3a451c6c858be53d8502d35b86f28c4588b7483e9ea5951b4c1d94511f29458790d6a37d8e90a31dca45188b28c76292e985d85a68107d296a18c88f1f418cf2a109fd567a74c45a61fca37dc6d86a50e21c51623e7a079a4a3c374db297481e5a72f0a729aed11b113c88ec24999da889e52eab65ab411a7ec755a56ca71433327a7dd254a1c26ea1450874943296ea346994b4251a212d31f7118d883a3652ad3988907953bd42694ea521694b7502c1)))))
(br 136
(br 98
(k 7 5 11 0x1ba5cce49c85ab0439b753fb7ccc2d4ab9b82966ea740844acb379c8e7040ad45ca366ec139c6c3fc609ce6e5c838ae42648d999cdba12715733a0c74a6aa22d9a6fd0215bb335363a12242b75fb7110a39873969fa4dc6ebf4ad9391ce6f2db8dd4429562951a5c87311a7f6e8ab08955a341cdf61ce66ddb8cf4b2a3)
(br 90
(k 8 5 12 0x103251254789399f251f6dd409f46e8cf8e885ac855c9c9487d3092534ccc69a4b59aeab48e93749c36a6f2d3e869a9c15f27574ba81081519a67d928369a67f24e1563dc9d02a70d3409f5bab10e1408afcce9a11f3f162d3266819b8ab19e450e1584d66d568ff0733cd84759392673769a9c4cd323fc7b588733ca6dbb3d236374fe49c6d479271279ba5a6d3e8713749493f96a4f5d0fa46cae1bb3d13796ab47d398aecfc7d479b5a6e928608a84a5e3a4dc9bc6dc224b0946c0db2524a494da973dc9dd20e29723a07d8cccc1c47d4bc9c635d1c213cd62b31d1f67d57a0546b9)
(br 82
(k 7 5 10 0x1463ed868911d61ba47d8ad146c3147336e8973f461a66dd24bfc30df673892a4e9b9f492a3693ba5a68f061cdcb18c83ed86a3448579a630e6f2746c8d962ed748939e451a4ecf08b28c85999330faa37eadc698a34b869ba64e7eb0dba8109fa665b46539458409651fa7d9c82aa064edd519271d68d39d2eb9)
(k 8 5 11 0xa35cbb43a65a2aced1628193b7460898bb493b757224e49e16dd58d74999d207939e3293d75727e81572d9b84bcb5f66d1331727da68ff33c7d26693ae5475d6ed949b840b75822ad330daed58a1465933157275c8ab1023a8813e8e64bccc32c7b40957270458b14b9b4afd74af9161c52e1d453ce35faeabe6628c518b1aca5c2a84bac68606b4b9b4f27b19e559462c52eaf93ae5ba1fc24e735bb4c5ca5c3f8ab698b94bd744b86ec9c6e89f9193ea5c8a49eb35d5ca8c9b9071bb379695d1730719e4b8b734c9736cde665749716e859fcf55b25))))
(br 126
(br 82
(k 8 5 12 0x12679a5d247b8c34bcb41f4c10c194975a6272c5116205bab97bc2ca694d30c99ae662292a318a28d725394f3fd2e522e42e4a33d739310a8b0d0aa59e44cc99b151e3fa8da618653b4d3725230d0a938859785ccdc3f96e967926ef750c6c34d6e284459ad863fc4a5162dab58207d476664f126304d624c6bb4a5d720773c93135ae42057250cfb56b045c853a345ca84fb1b14246d82af2362058246c6e86d50b1422d4ec12eb4e5e1834b062a44c12ca74235868f07923a6106b3cb048ab90dd5c86eb0c45ae4fa0fac33741ae9ab9b8a05461848114e2ea8453d341855a185261844ba0546b92520b2a153b05ef19)
(k 8 5 13 0x8b131428e6262ad2da133d11944a8c16d423b55a24c2d90aa10ff949daad8c88512e9d2b67acb15613936bd6624b83fe9699ca50b6e8ff11b69a9c428d33692e6e9e542c31126e885a6c475fe1dd0289468ff14465929426928d568297197fa24a127485b74398848b2505294b4d67349937384a48a2d2c36c6ecb292ba7b8795093707bcdce7494bc75fead3a8e113f7f93b1d0e14ecf44e89322ce156a8deac116e3de164fd4f156ff1ceb74dc818d855c6c45846d02d31194093f45aac144a140abcbb2f0c1568ab37532a3948af2ac40b4c5685b4dcba205a629c40a742648138a2556f7026512ff55a8e3ac50b7a585ba2dba093a49cd820e73b9cc22dee85b75023dc4e88146c6dc2236fb76828c204a1a5ca6373f14628e667b82ebde16dd9285791b39cbc558ab156f740c758ab9))
(br 132
(br 90
(br 64
(k 7 5 10 0x23c759f439821cf4b6918839e586a12823889e9754360ae47599e478588d37bd543f85b69cf5424f45867a8d1461476d12e25d5651d5696715cbb453838a828db68a0c9c6792f38a9c58a85da21460a0f279ebd4478f67089d10b5c976520733ca842db4b246ab38ae63b25)
(br 164
(k 7 5 12 0x4b4b725b231eaaf16e918514b5828d1419e860c9d231574196ac496a0e4b56ee120e27a73608ab4b8c125c5055f3d3781cd82ad2369ba842961c66e7360b1449c73608a1759beb2285073ac628639b81c6b2c58db056e2c4adb0458aad379182ea7a9712f235cc7491a6e234c3558eb19e8520f27478e907b22e96ad50572ed)
(k 8 5 11 0x7146bd47687b27e718ea5aad08d14b8ea5a7338b1419e7125a25a718eb055a2c2234e2c162cdc60a462c28b76ae4518ad0f23ecf460cb5c24647bca494d844dd299e9511a65cd05297ba8483b85da504305c32d038c1c96b0579628e18cc742a31908ba5ae5ee515d22b5c2edb89643d41c573551435c8f750ca5da13ac12845b8f7156b1538d30e2b1a8c64a88ed1fe3ebdeaab98e8ad28424eed509c2f712750ba41c4c18c95974ac65a246a5bdc69ac45bb843dd423edc3999289f8e12dc1ed625d92ca43a5da1731d608a158e667a6d)))
(br 98
(k 8 5 12 0x2352529cab18211a55cfd1648c24df72923248d431d5796d4741271d2468d132a760d75a630446a2cd72f0c18e8999491d11da0d641c63a3d92998bfc1c41bab6858e8a8c74adcb533235582ae3b2328212d22c74e2892524b43988a4765b5d9b84c93d27b1d5b9ce9244839a5a0e74922c74e2c146a8c5392d4689ba84ab3fdc210a21537230717f84ed2c2ca144e941428b92ecfd1226ea8d0646ab15611a7560b4c468ff3f9162e44dd8291d7482246578f645d2454eb35d2ea863af7)
(br 122
(k 6 5 9 0x60d6c518e9658c12856f2714661a34568b7b0ce62b4c34bca44e8a304c50ad353a858634ca15bbb45781f4f6815095648c710eb3727440b3d2eb1)
(k 8 5 14 0x2ac60b4c6588d2c8eb32cc1a4d2c246c123e6e558c17f9372e434eb65ca8c8a26e5cc8c65a847591b60b4c65aac559437f8b10b1b7b065a97a48a102f9cda6c10a13f92eb1368cf1263fd46c10bdb06bb2324665aac5b8b17589baa6469cd82d30d31a68ccdca18b139d258265a5e8a7513d1bca107191a348ca748c9425251aff608a12ad963ac3ada6b15ba1434d961fc97678b90b991836cdda62e52eb12921d6b74c95d15455a366d58a863a16e710b93cac44b84b965961b56ea19483fb2dc325112698a1aac1e41d6733cadd5ad3a595326f49142c31a616c7327ee950adc1419faad1651ae4748156613cb2d5a1cceb0f746a16ab5cd14ea5148c844cf44c5a6a750b0c1cda61cd42262d39e946b70da758eb050bad02d365ac50aed))))
(br 133
(br 123
(k 7 5 11 0xc1102c5182314699f502b50999b8a2d05ba5283db74515276eae493927528a55cad64ae91822d64a494c1182b518230502c518a92a95c223a34ad439ae42c4e62d5165d092dbc975ca4c1f5621f56a2d43eac4f63145a8b949a5c629ee3a810b1ae87b40a95bb19142285ba3751912e39dbc26edd08629a5ea24768a263199ca2c374aca2d6a0814b8a2dbd1601cdbecb519bb764a2a2dd12eb58c8c572ed)
(k 8 5 12 0x3d8528db512752eb907d6e8735bb4c5059e1bb4598bd425d5619e9d3066e698ab20414ab9a88ab69bb5bb1d1962668a25cc11726094ae7182dd0b1a28b1a088114a2c5ba7d23c9ed38e8b9574529e457b9c4e8509868f52b4c1a6a15b8d30fa9d5889d079274a53da5d72dd05d6e869b76b22e4b1a6ad64ae905aa5dba25ce18e8934c45a8937d956af19e977a92514992a5ca488116b19157256e91d2ae62d376ccc19e97998b50b5399f43ebb5a60a5495a6ed29219e9799bd6b32d))
(br 131
(k 7 5 12 0x2c4a590228d727d102f70b952682116c14294124ec3186856e8c352ba4759392ddba286b9918b90cb7fcb425d722e5022dc93ae4b62b47515a8538b749692d67972b58e89d142b113ab714225b331472752b0c2b250a83277d8a32968b2be9ca821e6a627427f65a58cfafd4463276eae64aed2463a53a25dfe0a1a5dff2d16270c96662522de4add1ba8eb05d649430439c9562dd1ba25ccf92d164ef5)
(br 127
(k 8 5 13 0x3a439a845b94a0dae15aae45298a15b5914ec398949293590ab518e960ce65af516aa88edb78ed4b8c114a3866ea3a68e1534c514d628b796ae1609d20c3529834951962f51460fe79538811b572ed8d84090aa71464dad40da8ba586d8d94b25d6a0a3409046d5281c5175d102b5102a50b54b85a9740da8b5a9c6969cbb5bab914e52c53d14a56eb15ef190a56e95d9b8c54985ab7460a946edd6de3a4b7b0d2e1565bba43751262a8c22eba61a5e7e286dd4c53d2626ea8c16e38d2cf25192eb926e4b94626d824dd8af5998e91d34b17262aac9f9727aad63610aa72d4e90e2284c1116a52d4768dd2ad6a711da28cc1528389f56b518cae43983ea056a52d51a0b15ef1d)
(k 6 5 8 0x15a28d8a4bc8d8b993d354b2518229692384a6a964e46c2063727588c10371828b53a965ef504bd4f4d25ecf5a897c6d2761828cfa1b65f1b05192e9314f1ba6c9d72ed))))))))))))
(br 139
(br 69
(br 82
(br 138
(br 92
(k 7 5 13 0x3049aa0f010d63d94ee11570b1561adfe30c224ca4756aa31262d48d88ba4bd892c2e5e1c2889154995dbc35835dad273f2f856ba4484798e86b46adcde2843865e2f21c147334c67aff098d3dd24944f97c2ed249492a9c83cfc92a5624e0e41e7e5f15a25e8ecadfa24e0e6f0939994724e42ffa5b4c5393f27f4b438ff1a73f9085f1211c8ce479a546fb)
(br 85
(k 7 5 10 0xa714e653cab485a2442c88cf512b521608399c0441942fd738a12570b9683097c748baa4a25a6c329288830e020da43cbd42677e898c947915b2185b249792924b0b0a71fb498e9e4929254fda6875087dd3c739f687408a7a9c8123e418fb9aa8e2224c9fa3a24e9e791f6a30f2979ea4cd2f3ed1a8edbe02c5)
(k 8 5 12 0xc325ead097b2ec253deb2d24a648f52bb2585d2c538930c1b29fd4628c49616b557bec738ce2233d648b73a58630c738cec9202e1202b7b88fb256c31f698a0c9e94598a9e6a14ec918629d3188cb427e5f2567f6192f53b9c628c13f94953bec931b12514701618b5222c30f21e48d53b147498b2969857cac2574bacc940d6fd20e0221c8d202ac8c1469e58b45738539fcc10e72bd4ec57da04658e94f4cb1432d5a8af7d850bf461850d365ec5738e71fac3186202e15acbc5687eb9e923846198cb2a30c39e8da56c85928f0a3469863d45b88d70cf65a2b52111d5b91d50d973d698a327ab50d35a8a3609ec5a8c12b5468d7d8c12b42dc485a670b2e7a142c12de93071c2a18c9a493d38642f523a28d1a4744188753a356a50c41a34c961c0696ff)))
(br 66
(br 126
(k 8 5 12 0x3fdc2ad0fac31f6404818cae45599639ccb618a108d4088750a23195c846c450127aa10d228586c9186e7a68808cb408ff3ccf5bb3310b97887508a329df6445ba101979feab648e71074b61c6c3fc619732f16e4bc49d3d72873382246b28d724f5ff1115a23572e108d29b190f246cf488b75728127b4c3746e8d3a8ae502494cb11ab92ddc234cb730c34d728d0ab44d5ac9055cdc61b4cff9ea26dd8888908d7dae46eade020c264aac0c25f3c8c989b0d433f)
(k 8 5 15 0x5b9930105bd7c9b8109e496b916f478479ff539b81e496b90ff3cadebe5908d5c8a71ad6a819ec44838892de22ed17230d1e2b42844ae6ec33051ae97f91910e47ad44653ac127a2d4899b8ab2168d0a7439b4c18cae6031d1350c346c7696474c94050b9b897b0c8ea6b018cbd42e60e0cba4c6447cfc2e5d3395089fa744ebd5822249fadcc9182810afcf489ce427cfdbab91d2649ce8f88bac186e9858dd0c374c2e3a2dc285d2c30a8ade96ff11a70982fb7a84194f9bb76223d42363a64c2c7ab845a9bab780c6ca19015b87dcbe324fe0e193115690b1ce42d4216f3f217075ac063a2d4fb76883bfce104fdfeb55bcdc7fc645a8a760bedea3b483bac8097246ca161c2c9b8cb998c32031d42ede5cd430d699db4a1883d2edb599f84f47d1d53addbb21))
(br 48
(br 165
(br 144
(k 6 5 8 0x30cb92020af7db2dda2b4a17acfc2dc5bbfd96475730721620f6f5b8b7272c33f883adcd39f87f11d5bb2d5edd)
(k 8 5 12 0xb91ba2ddda172ed83c64306322e5ff1d0d65255e838c3385fef513d4d5ea0b960da63a23c30e3a796ec043850b768e1304c51c23066aff125648c36ec2dea4946ec745599230dbb0b192e180c6c314c137632112ff1fe57b2dda1c2c118643c2c8c8c394994708e1358fb51a3c6587b4d519609196188d5bbfdeb2d043b75fe28c699bc629c2266c311969ae50206b80b0c385a6b9b484dc206332969a9d832f094b756e1ea816185c91960a8cc3a38b930c40b7666ff278c31f6a318630eee6b23a5dd359b8dd3148940b4c224a340d7c5b91928459692d36087d61bfcfe4d48e870ae4ff9a88eb153540ce4928c9156e79b93d40889a84ed8ed2423d5a30ca4b2c30d926b7a8cb1a6b7928ab2dcc3142996e853ec3252c247bed732915649535284ab5cc067efd))
(br 156
(k 8 5 11 0x156595fe858ff3eb4d6e42d193ed72ed065c6586464a15c84f56e89186a127a5188143ae4285863849589e7fd9573776988908969adc89b0c8094228c50c95a64bc8f7dae67efd1072e66608f35d7c699833710e9f91e1a73f55cb5358888d80847b2450ae48f88fa5e47632812789ea04fed31ce6488faada634cfb285733f7eb145751b1fa69bfd6e2247ea8a32eba65619720de46adc69b0cb223aa723655b14b9111559723156e594396f2de9a8c311e5cb15fb3f0b72ae22eb898c311b619fc839d632d5f191725583fcfe6e5cd868eadc8e9865cb4e42dd)
(br 174
(k 8 5 14 0x172ed1db111ea1136ecd6233f0b726e2228144dbacb3ec50bb413d55c96d6205f61fe2356f3d65b4c508e147da64a5ba58450a3df6b99fbf428cc9479113b55616e60ca4325ea7685d508c988a3cab7583ed1e1c33d7fbd45bbb49a8ad70c467e4bcfb27aa7860a1d972910e29e22ab15a15b539ebfda72d0cb7695f253377e876a5a51ab62210b64cddea32c7691f0714e30d9647982fd11f7e864a3cd6a314e23caba49972f8c8b7088bfc8a29d02470afc4502cb0c32ddfe44502796e8d33fc4a66e47d2f3746593e32fd5cccc3b4f52be50d6e2231f23883986b765b7666444238695bb2cb9759114743ad6eed15a61a0e888cbafb75a721)
(k 8 5 14 0x13d3d42bedd9ea4a3766b110b9768ed88d1476a3a474475cf010f53b69319978f50e780c747a8b976a3b2b518ed3fcbb9964aebe205599b8205a6cb7695f205bb11132609ea196b72324dd6e796ec067b3307dbd6521cf5913780d263a4dc7da8e4a1baf54466a4d5012037319253dba80cdce718207f9bc458afb9ec6cb09137091315a32d4f4fd8b3788865bb4658d36e8379475f23c899baab62c4470bd4648ff6e953a3c66e23d4889eb3f3766a3b44691e3fd82f5085b24e747846bd5fee1a4cb488856bac9f87dcfd5ee12dd963d5864757228eaf0a3cd50185aac57b2cb907b5166ac32522e6c3b085c9bcaba990b474ca4451d53addbb21))))
(br 39
(br 165
(br 144
(k 6 5 9 0x20e749078095b2510b30dce42da630c27582b51075ac2e031d0b77f8d365bb46195627e7f07d3f9c3070b71067fb0bfd6af5089859075b8c33f9010f52df1d5bc1e7e2ac8eadd5edd)
(k 8 5 13 0x4746498657a3af51779795f1909d2e5db07070ae51a30dea16e3aff030d1b3d4d5ea31446abc55bfdba4f43155f6718b3729b438ec04584375d34f928dd1bac97a848cd470b25fe31492b2485b76031b18a2ddda32cb741c2ad930b7a9472936f1070729241c2d82146ff226ed1963d91a85bd5c32d133348a797a162b596192a31ad8a23c9f85935b14175063b91347b75861d432a9ccb2ddc221653cbc1e4a355b141ad1e50c85da65ec3808d31a6a708d8c88ec65a64fc3ea350b6eadc9c8dd39c6e9ce7d21683288836988d232d311ee713f65b74d6c3408ad29280b0c80b9c20cff1925e2b45bcdd4725ea78cb4d824fc4497d236735127f010ab97a4ad30795258229ca3bfc998c153cbd031918685ae64fd4fb8b7572fd))
(br 156
(br 110
(k 7 5 12 0x14f4643fea63fcb97e8891089917269ae89fadcc32c85126459173594383fa0d591fe1166ecb172eb89c443d8ab6487b10ea7628e926a197137ecfd1b61a4454d9629a9aba666316370127e7389b8c34fda6b93e96f51c3fcfd6d27f352c3430a9cfe0ed320337203193488cd347b474e72863ae32698c9a2d4d1321)
(k 8 5 13 0x3b4a7a4ae923aff44442c85cac20656e15cbf4808c92368d4058a23455b4e3a4fcff10b11a875caac7491142d72b576862c7c62b247f87f91f99ae443a5ec540b4c5b8b931556325973f7ecdc8088d93ac18e85388f46c46aae6e9ac450162880b0c439019f88744592c57eb9c3b4a88b2525fb3d448349cefd098cfda621c21cfb3d44c44e7f712c9139ac458b2d23e1ad2bb787fd4e7a42e5e16e32dfeed90841bfc9e8a797a05fa4f465bb51d1fa769113b4fd468c5739868ec7c738914191d31502256c555abc3f6da8ecbe6615360c745b9722e60eed0b976c45d719))
(k 8 5 12 0x26e8fa8c88888cf63218aab27aa397d53c66a37b0ff708a9bfe2225f0b222ab3fef72d2867f888cf483a174720f432172f25affbdc842228fd4d9644483d6470cf6d626e47dcf6b1136e88134d378fb2dfb3f12139c47cb4516a654e5f1983919304629832d18264c86164b448c6427eb76ea328127e8cae44fd195c88f9d45ba6556ad88bac205fa3a47a91d74c2c56840a7f350f24ad034d6ec46d2095c2d56f50b52ddfee103c9a73d6e83c9a6dd98c465a3250b06eb2d02fd9b96f2bc15767a4a872f14361ba46e9da3b5c30711e769ba30d2f32d02fd146618c930d563255e2dd1f118c91d23a908cb7ecdc4bdda56a22196817ec657333)))
(k 8 5 15 0x1331212e87f3fc3fb0cd61fac9305468307f5b857bf59260a9c708c330470982304fe9d18230c9369bfe327d27a0d2ff242b516ecb768d32bc55d242ae933d7ea240fec37ec043fd1b0cb32c842353ac18e8b532ddae90c98884940430cfe831bd3a03fa9c3fcde3628c519f43f93744e7e6d0a32c93f9bdc65a44d3f9ac44579379f87f2bc89cfd22fd26b0132844d5e4dd139fc44998de518a329edf0155b145b87f0fdb8a76be296c39f89fa96cb14b65b0dfe324559924126a30c9a9047f883619adfb3f898ff46dd207f4756e9918a91438b71968e9a63fd7c34d8630cff3f0822325d64abe42dd10e1db1b7d8a34756a474fd5591d3f5a60fd1fa89699ae7e23643a2711232ed1131b66e8c9c2fd1ba8c9a660a431d7f8b725e5ab2c225571b087998cbb7b4cdeb9)))))
(br 90
(br 138
(br 70
(k 7 5 11 0x182ad1ea830c1569062b4931b1ea2dcfa810f541bfc1f7610f31d7a83cb4c69dcc388e988cad723a5062e5111d62fa227156aac3e92f1f50e0d2c97d896c45d20d21ee9657a0470c241ae7b1122270ae65610995ca5410719ac455a40480a048087940aaca08a0bfe96b712940b85eaa7)
(k 8 5 12 0x10b10b64adc3fc90cd40bb1d6291e7905d08a2eb142bb4cbe8710b47881106f523cf225e9e87d5c97d0ee161a841033d7383fc05a63fc484ebaf880a0529698f5a5c74349338fd056e2b48911b7392915b211fe7aa026d0d373d24f28718a315ea4047d941a5bd67a2249eb9c80cbcda76a0592a720e23c9e83fa06026b10257d1d5c840b4c69c469a52deb2b61841c048088123c837ab8443b14ed24a1f73543ab59252c405027f2361f47ac75032b29626aaf8d8a0c04f57f8af40a0d6ea30fb5c91f0be88cada620d6e405116283ee56b90794499343081618e95c8e30b0ba85adc445016490b11d809e502c54785bbfc05d95cbda625e811e58a5f2565b91f2233d6291f6987c34c47cbd0234dd26725e4b488b163e315d623a2434188c7c206572f6993d4eab))
(br 66
(br 159
(k 7 5 11 0x1023044698a5f4186297d122048904f44bfd6e99062bd4314be34dfe992127ab8586a108f4f66a88a02224d3769091c2b91db3d14b83d24838c54c91a2256f018e85bc1c20622eb1868f222648c54c9077097e4a30c8090164b14409feb72663db85eaa311a1048780844e821072588bacdd2249e48420c8980c7441b75fe1bac32671d2dc8091388b151eab)
(k 8 5 13 0xb91128393c29c5094e878e92f26a97bb69a08135c760ed3212315358884063e4063a1ff1d7aa647a8ff5ba9d8244426612f53b60e46420288a9d6e2dd32222a722280a64d73d1564c8ab76ba5bb3310b7a8a330632496223b4a12643a5570b232264ab6ec46721571941c9e855cf5bb11998ab1725f11220d566f18a2164f5b899aaca364a3e12eb146539f6808892acde0f5518c35096dfe4249ac443258a5b8b785a22eb1864458a2233d5bb751f1b24a3b632838264e17ab0428dc307088a9d6e16e8f55b7666494385eac11865bb763721))
(br 57
(k 8 5 14 0x9d33b0c88b24908ed9e8ed74adc7399632ced5bc1c65870a6a5f8f8793a5fe112995b8c92dc5b99d4ec11fe0e2814e874852ce2e99aa16c34c8832e5560a720dd227bfc4e9966f13257e228f5bb743fcbe216dd4788d216dd5590b2566ea3d6e3ec445868f73c6c1ae0e29c87608a1769113746590735cbc539428726e60894ade0e88ba65a274ab04eadcab76a249e8fbb18fb3fe968eb042e61647cff23a32e529d5bc1c2dc88a52ab8fb7642d32226494e11ae911a42d9313558cb2168f5bbac55838b24b7448090a2471a5add32cb838a11429916e225331d109648894cbd5822c61f73538a643891247addbaaf)
(br 39
(br 165
(k 8 5 12 0xff1da8c8b956c842bd2b55909568cb425ea7108f196f584a04478fa3a434d32265c32107f89c255a264cb1437fb0deb3f0fb769018e84cc068626ef59687687fbb5a6226ff5bc867a31462a648e86b65ade120815cc747f83cc2572ed2422868cc85da3d502b72329e9197ab269a890b98987398aa346840a8c629d290a26928ed65a756e224929fe44adc384815bb143d56e768b73b666cb4cc1ca49434dc5ca32810b99fd263a27a997a94915f3d4fc4e95a4067ec59a8e12b4264b783cf44cc042dc5ba64e19fbd642212651921fe26ff1ea3fd12991323490e22494a163d63a7d5b8584e9b79fcb0a7b3f899969d0e744e124256ea796b0440490a74873a84e957217685b9573f29a539ff33408a48f59ed0485b04809d2205019eccd32dd)
(k 8 5 13 0x559c488c1c1c6324662274b043fd321d26994b74838e9738dd558a37fdec7d91138488b747db06a6444889eac1b5cfc30e867f8839bb53133433fc42d8242e0f2fbdc8457838642c31969941894a232d698c573829d6e559a42dc71479d455855add1e1db6114f119ea0488a02444f21c46974a65bb3304091eb70b77a9d29983847adc7491a44d3340aae1611f56aaca0adc2354e690712b64b4516e24ab7409f4409d22271938ae622eb12b274998385393b193a5822749ea65ba3249ec451239c88aac6ebfef6157431daff2867f95397dee423b47db8489862a647fa267b1113a73973a08c91379eadc5ba4aa0a65965cc76dbdf7219f91d1cf1123223ddb0707fa756e444e92755640532dd99869adc990e955c2c96899aa6ed8c8ab226996ec45d739))
(k 7 5 10 0x44476ba43b48738c6427aff1fec90d39eaadda1219ea8e2289202536224467a22629dfee123311969198eb04999335b87f11195b0c7f87f4e8419fd12b70c54e8837f8ed99a3547071124853a34d010a7c6d8a8744d32dd)))))
(br 98
(br 138
(br 85
(k 8 5 11 0x282891baa0946147413763a28216622a3449a45782f9dc80abb4133841c247ad34fd518f510add2de379750e24a98cbc928792fd055a131a49e4a49f6388a6d04fd41a8d12c91ea80a7a1c51225e9ec7410b1da7ae4f234c97bf53d3eca786d27efb0dda0c7cca283119eae50e811417aa020f62fd067a2831f1f62e6233f13551e7f4b438a0c7c7d87b9c906af202498f54194724df65f5185d4749fcd498a524ad730b14b4394f8e813cf37da0c065e8d)
(k 8 5 11 0xc30b94988e90ab7538fb519a453849a9dcee10a0ab4ba378229945b8874bd4e6d08732a843c8e221d2f36ab65214e5194106d489a696b70fb39d4e50875a8c36a9d5a878db244291e34c67438a10a1738c1175f6795788db2469ae440572325f6504fb9e9e413d99b9e3e2dcaca84fe87050c05ce46c87245932f53a043ed4e384ad28457883a7a9e3650457c44d35c85bab41ce811cea7c6cfea70d2304e1948f51ed023ed72afa58ad1010e28164881405ceaf095ca59246c57b9e02a79784c5492fb2457bec20dd619241bd65a4ae967dca5468d))
(br 66
(k 8 5 12 0x2347db842348c9fa8161a844eab430440bad3a11e4ea241c612eb648208de811014686b40a75bab7099698997d8b7468b707184bad9246c8919250636e10fb70ae4be3251ea30759116e93d1a2344751edd5b873b05c2a7102206364cc36bf49991f114489aa2446d132e90e6d9888ccbca0836b2497c74de1b450c751f097588fa1dba111a09119ea1d13044bf68280844dbb010891ba8d9ea27112c856a2422627094066a14f6e9c5024f06d64869475fa2266d8091388a3e7eab)
(br 48
(k 8 5 15 0x16ea314e3ad5ac914237489bad4e212eb0fac151a342dd11968ad0fd998fd8fadeba16f3f1baa5a266a9908d5387f43864a9c80abc53880a8c2e90164abe7e325d66edbc37451a853228d1a28c51a35c249a48eb2632f0a5b24fb519253756f3f075b24fb51abe6b1b0dd5b84467a4fe26b74c8f51422dd5a6d05d42c9e8a1368ad9adbe12eb2021e55e53b75928f1826e9863edc2b91d621dba578fd0fd998b78d899c04fda5b74eb53a0426b09223396984f4899ac4c4e51222539698a18e933a0bf48e82e9031d234f610e8d324db0113d69846ab2a344c5688344d1246cf6df119f92f27b311331315a325425065e89dbdd628488a34143019fd2c5084491b4575911133392233d222899fc4dbaab)
(br 39
(br 165
(k 7 5 11 0x7ea02ab2028d0fd55a04205567d9fa8913a3ed13101559668e34cab2272d1ea80a366a2bc44dfaab408f516e558c99ebf50944cfc39dc22dd32384a32dd1b0716e194a4869968cad32dd3238428f1970a8c4eadd1ac11222acaf998b7192a7094a049e982995b91355cfdfa08d64a9c11b3f43aae02dd)
(k 8 5 11 0x65608996ebf4469353d89983983090a746a5a3251919255cb5ea0ca990915788f56b24226ad2268d38aae12eb20247eb234c57b9e0e324ab758fd6eccc39cb79e84051ac91fac1518418b79bc25d60995bb746e93a578eb56b25963f5f6264b926681263091323ed4faca270155cfc53870a75862756e40480bec3591b2393337add3237496a6b111025b8af4cdbafd648a720e75c6446dba578b8b754e1ec4fc83ca65b711833551c446ec051a3247e8fd648164baa388a244c4dd808dd88a64376024fcdd1bb3588a347e912404648c922741a3bf67e75a055739))
(k 7 5 10 0xd33766ac30fd203373f8de4444053a1bccadd4cadc3246993197a34be27b111934f3fa9c6991a6496b8f89bc44b99f89bc444fd3afd3fa8c6488d2e883234c951abc6489ac041b50e1ed47114685f223310e2dd4c832692fd05d51c4512ab)))))
(br 86
(br 138
(k 8 5 12 0x2924d49fa6a94d255e8d039a355e43846cfdf63742254637b4c4394147c2c5188f216876ebb414511188a1d04fb0734fe831f4389109f97ebf1174a3556b91fe1734b121a5bfe7ecb10e47e420e23ac745052111f0b3aae5ba484749fc8ea9da647c2885c9467a1451174b4c57e621d35f8882928728ae682dd46adc263451467f9a8ab1255597475698a73ac65a844954675145909961740ba4f3caad4e8919943262d318249682fd978a495e751495194e5ec92d65fb1b27e698a72e8a58af9fbf437b4e9f2973857cbc1f6af47a5223c7955c861615ea48a17a82e97d4697ca46e86b26335538f542e931b296518a3ae898a9ca3a4bfd1ac9)
(br 66
(k 8 5 11 0x1bad31ba7111975890c95bb1110e38a34379a646b8443b0410f3f8988d1f669a4dc2cb13f4863a2247969830d052110f1121621d1322a2290bb5ba3ac89861a089f8f289ae622dd46adc5b8f21125f51855c7c709ce8f11a51aeeffc392111942e42eb0d3486232518211f0975bd4898f246d0eddb78dd11b47089518d31fa8937556571217f9fb492223d66216e8f75879485bb33278ff099b2dd709222dd1ba4266afd1fa57e232516e3fceb26a8951bd67ec9)
(br 165
(k 8 5 13 0x12f3fc769ba7e8dd64aacb720e4786eb24cb19641d6e1f7fe1c3b4be1fedd648e11a6c11826eb254e23497a0e6f19284b4d9623c505fedd0de47c1d6f6f0dd5c8dd4c841e5acb3051a266dd5b8c11217db7592af1417fa0e375070f29abfe7e036aae3b3f0e95b8e949b746e8dd9a892a52ddb0bb416f3f69b857244c7fadc5cabc7f871266b757b745b83748d3597d273f658739eae120e3792957857d16a68d608265fe9abd4525ea6d0ff3f83fa8e6a28c859e5eac11333b43fbf4478f321a28c17ab75926127ea0925838469d341485ba11ad311d3a91add1da4d5fe51e7e0eb3327efd6eaac838896991ae15c8465da8387529dbab708ec1da62dd336ea659629c22735385468d60935464fd2829fbd4524fea39499a94e1fc871faa77ab04909357a8ff8c8c1227417eb75924f)
(br 174
(br 39
(k 7 5 13 0x2ae7eeb0e24c875a08613a51add1a6235d61d48d6e9093ec2288e914e33527e24b11759ba7523a1d713266911fb11a291d1d3339aa355634c8d70ae43ac388eadd5b8eb22234cf596a66dd4cb2c4d4328ff70a8d1ac10e79f83883b3aa8c7dcfcf560824afda9cf49aa43336e895cdc4dd1b3508f9b87155bd4558ab146e792c45d6c9)
(k 8 5 12 0x2dc2f9baab07fb25824447ac8455ba5bb6f137192ab2f91eeb0fd5c96e0cb37c870e4bc8e8eb1831d9ac24889631826f1ae5e305d32db7b4c60913378c97d86ecac888753cd7e66af11e1463766a3764b2d1ea3a43fd92f5609111e47ac845cba5bb330ab1968d264c92f85bb251eebb79373243269e2dcc99b9945b8b79abfc5b8e7648a347bacfe384c90dd64cb45cbac7487aba65611f11af90b325cf33579373845f1c2af1fe931a66e87ebb556b911a60c234d65f49b2ca088d3a5a62263ad044d6228d6eadc519da6e870a8e6a1d71192875d052f7ab267e61))
(k 8 5 13 0x1e41be5ae911b22292c85ba375563ac99c643a6664f636dd3edda34dc24747da3a6e8d33769345222a2cd51ab92426e9099b9072844d622dd998446d72d4241270976cbda6cb1a67ab04485d621721243196e847bac44e16dd9a8fb46c4788f88bae4a1d7411822add72f7ab242e452526c18e86eb2c6eb2465a0e609ba650eb21361769ba450edb08c939dc238464bb4eb4904ddd6c976885bb5bb21a28b746c44e233f27e96870cb51b85d249b97214185bad93219283ad1a1ba9326642cb1d69f8ff51b25ea2233f1d69fba45067e465da4fda6514909d5bab914590a2644c84d0492c440ff454488f39c85d64f50911b139fb243d5c21baaf468a364b066a61)))))
(br 92
(br 110
(k 8 5 12 0x92ba49984f7ea344e50b98bb4071123399abf51ac31fe494850f20d343c750a338e947c5502a10216368f11afd0ce454f2235d28dbfd6ea711d2047547888c8485c7ca293c7f94b50c8fbf51d27cfe26126ff0fb7fc6ca5890bee2a4e4ff8882fa3e6d7ecfd0e3fc42d029111e11e532a91108f85c5522751110a0cce235d9a93f13f2fd7d0b8aa342348991f0b8e89fb4c40a36228574aac50cf61fa244e22449f9da8d27c4c29f1546ba5561fa74a341f4798aa4d6eaf)
(k 8 5 11 0x23211234e330155919888a307b5587b30d433f202444f24e4ab5093f7dc550221c439e4a3272a124a17c80a1d433f142fb708c10ca47e7e24df6e14e853a14a588f9feab42a1c3ecab43847d573527855c0455bec559b50b3f15e0ca50b4e6ac11014bd3d21d5625e4f539f71546bf43ace652d1246c9ccfc27f1327bad1a1fb251854214ba6a664e41ce9b0975cd475c963252c52d1a2bc309ecca4e5133f15e235571b27e518af1422bca1236973f49c55f6ed))
(br 96
(k 8 5 11 0x9aa0c1969652d0719518fb46c39c655e24451c55422273512f6488d2266a4d54f01103190d3649135b9cd3afd296759134187524227f1327287a2b2413e26264ca4850a894e842827a16224447e8e97fd041e50b1d40adc2de2a9a8ff99b254e1947ea6449a343a62a4d48ab254228533290a7445fa3a66b1b57b74508831f6a77083cabc4387fcb4f2a76484c8c926636af07964a9dba37470a9d0a3eca707343add3af5)
(br 100
(br 87
(k 7 5 9 0x518a350c54285023c8398f26d21228e32eb14e29d0229cf21c25f51c551af512f65847b2c4551e65489132269144836cfc92a72eb284fa13f14f1b2fcc47aa3228c7d27bac519497ac551aed0654788abf522236a74691511b01a5a424841ccea948912349f3526a488fd46d1626dd)
(k 8 5 14 0x3d47fa36dd4688d51889112ed10a23c262ff42a267e28dd6f527e102406d6fd1717ea6a2eb3142ccc479064693511af5b9c6e7a20ccb08f88bae26065a0bf47ea8243bd696dd4c8eb085759f48590b8ca245042167b3f44bf427e3990a817e84dce61a50b330e71b8091907d40bf48dc050e12542a72fd3ae2623c9993ca59131906f3991b09f3342c0642dd4eadc48873449210e73122647a4616085c85da26b3d7ea24858da34ca342dda1469fa24505eb157ea850a46525032a16270b085272216033f44bf53a4fc23e2aa108511f5390847d4e3211f5388935282b71359c893a5bf67f1303d50afd50a1dbaab))
(k 8 5 12 0x1256ea649f834e3f4911f8ec062a3fc7f91336cfc495028ec550a23c99235ea2142262a21c8f42a047f90e17e562145521c2fcac9a8d6eb0c7f87fcc490a5223c4394c9f9ac4fe664f28d4c2d84b5ea514c8fd1f44cce63316d03411fe8d6e8731131923f0b0e1504a0a8d12fd01ce6b014c9023f47fcc44e66b0107d7ea050e495d23b441c9f3f2172990b75a62625f1ba7fa147f8fd1eb212fa0c7aa2469851102891028710313253216eadd869d))))))))
(br 87
(br 98
(k 8 5 14 0x39c41dce7b0b5469f642e4e115fa11b414ad253f62aab1567a88d28292aae2a9311e1faab1c33d9990b2167b0a77a841a746f29dfb3d939331071d0f653616266a4c2e3214a7b2ae3af50834e907479251eb1b3dc06961571d11e8d308a49742e5c23ee53251ea808a12ed342ea0e0f72915683d06ce24d6e41d01be8f50a77ad0501a6a34142ab7aa031d2c253824e9eab80823d1a7b14e9314b928f5a0aaebb2f052b9c4894afba48509745c8ab29df68da0cf62a7913f2342ace746c464e3ed41304418ab192fb9f93dfb13)
(br 122
(k 8 5 13 0x8384a8c2acbc2c45896eab47844aad320c63f883b867a8f14e41912ed51ad40e2fb213070e21847141bad627d04794e2524938ac52628a5f0c2eb1d6534bf154188aa3c48ce241bac46e022833d7e88316f491fb192ea25468d0936496a126c9242fbad8c9146b5448b529a388997e96a52bed4e093d36324659291146b51338ca9506c12464d5239f8b54fd6e2427dad4992469fa74e210b3ec7da94b68f06a7da0c3acc616aeb5bd74c220e9d0f21f6829939864d1c24506132b5a2b040aa58b24fa2247da9d6a162fb52d343c921a09092669d58c8e4e2534d193010c158a03191920834ec85f6e1055ad51e1278ead5323ed192524a47b4c91d58ad53a710a590a12b7a58eb1d71914eb524e39a743191e3249a790ab52d239981767a5be9afb939412ae3a0a7a6bee32b111999ba51acb)
(br 90
(k 8 5 13 0xeb1133d2e45b9722c47a07f9ea84132a1a48e79ed2ce70720ea29a66089d266a32a6435b90b3ad571920e5c8c18cb84838d35589d0659faac83a8ce20e21a638d2e8acb4cc0442e66758eb6487d9549ac4c1fe9a1eca769a8c265f62949fd4da649c8d326261fc3d94ed351cf51249c49e32630a9c661614b290e7217db4d42222217194791aab5cbb45b87d8ab8fa3464a9d462571b0b17dcf54212b478d351aad722dc3896e8f0e14688d889e42dcfa1f471324326970746a8e031523228ca74e8fa3ac939f45293509d97a9643016588e921219c57325)
(k 8 5 13 0x464ee44992112a30fa2254673608ab32446546c132834d733d09fae5f6225931318227ac930512a39a8772e4a0a032f2023ecb7106c112b38592a144a8e2a4042b69393f9ecd512c907789b2d3afd1357e84865ea345542147232c244bae3208aa8dc2a1091419263ac83c2c83ac4c67d9292108d276320418987ba58e65d509d33521642d2f10b31a64fa122c958890b24e94e92750c959641ceb08d75cd4558a1588a5c1c39c4d354551b230a18a8654990b11585a4cea41c6509fbf6273513958c551afb5cbb43f83e9130b0fb1d146fda491b20e455d28cc2d06454899fb1960869c84534f290a8449e22e90e17dc9411261908a5a9ca194374c464e20ce12168d2233d99c6420d6250dd2464999199ca4ee941da71d24e29c42e4efb89bf596a5))))
(br 81
(br 90
(br 122
(k 7 5 9 0x12f106b708d278e10d68d47c1c46a3e232ed18c454ae8d47bac8c96e465da890fa454a58e17dcfca5ccc9e13a713f8fb0e230a244cd1a4ce32a514b70c551ec323e23e3b4389d44832c647911d4498d4e47d06c1)
(k 8 5 13 0x5ba9c23d434918255ae40e6839e9730707f93c5b9fe969392f41ceba8a671907d8c8b91fca5a3e0ee10fe11e5c88f1fe975b4488552834e434b83c0453884bace22ac8f91a53cf5121fc1ecfefb10642bfd4254ca5884a3dd623c4251eeb3283f23c9ebfc7544c659241c478e143a944650e47aad72ed0c92dd1a0d2c92dd4e0f25acceff0fea70ed3fd24c3508ed11e4750995c9c83a5621c43b0cfad3047d2e0ee15c91116e84cd450b8452c2ad0ed34290753ce31d08f61887698e711ec308fa5c1dc2237415b9f4478d3a58d31c4c944a36031514a52d0e50847602a52363f94b70c551e1c4566463860f0114e9d64843a9443870a1e7e4f0e183883b0ce73e9078ea3d7325))
(br 122
(k 7 5 9 0x651fc849c5622671b16f0720eeb50a144787f23c23e2a837586b3ac75a256e8d1424acfb8382349d7d9fcf60a78aa8416f152e8fb4e9fd121017ea671907e9948d47846934fefb52b0c648a5232ff14e4e93c4e9fdf6c1)
(k 8 5 13 0x8c87f698b7465fe39c93c6439e4e46446a3c7fa5b0e0212f69ae42256ec3304809821077fae5a71d087698b710e41b4cca7d09a608831068911280c8d6e8d8aa945091229ca108e94e46a3d43156186191aa11456481cd419ecd53a895b91f4ac2228f61bec279ed721ce4494e41c645b8832dc9e455133f8890c944906658ca358210620e3b190999954d8092534c8d2224069b193eb0c4392b9ba2641b048c861cf519698b1b9cee16f374456905bb4e9b19448e711f3286530aacfb4392520c185ce51083a5833aaec71947ae54afd1124551920f255889abfc508ea4266a3ad4b21c4387bb1aad4b190833da0e2c62aa28893a92f21c2c5068f52bed72ed)))
(br 105
(br 83
(br 138
(k 7 5 9 0xf274a349588d80d3c508b93596214ab97582fa348955c7c3256a7492b314a0b7495cf5fb2f1d23ec2c68ea7c6d423ec60ba429587454488094c3aca62d4dd1457db14d73d088915bab111b61ba51a7f)
(k 8 5 13 0xa1465011423ca8a3ed4a4259221c6701fd4b217da847591212797a95f649e23195abb49788d9a9196091d21c2790e1436d97ae41e51a4488750cf4274619fe9e13a6b39e7a53427b0c43b065f1952bf442a561379e98416a2ad6e6b9ea15218f92b14b37113213f89385d06752cbe42b5243117d8850f29d0f2c32828e91d8d956b580885196a52965b9969d0be3f8a2add1a0d67fa59e4618cba7a1c9a8855289d10a6714a429194ea824f618652933560cbdfadd01ae3a43b760223e0999b98c878dcf62213b1913232e96790d6194fe3c98443932264c2c113211943cbc43a9e7fa584cd04c210f1142b75fac5))
(br 85
(k 8 5 12 0x10f012e450a9450a8a142b11358cc2d921275286f0f65f9ea256aed135142855c880cd5122e44e97c2dd1a1c4a2a253a52c648ea9d2fc067e21c8902356f3d35861119a586b1867acb3cae54afd11a8090117d420d62f9cc499428510e2850aa52562251ab55cc54464775884e96b0143846ae421689438894cad44ccee1fa4cdfeb744a749e4647490b4387ecd4a522adc44b0c3a622185fa3f68a912224450e46493c053ab52f87e94a9d0439cd12b50f64283d8737ecd522b937b743f41ae028d2887710b3ba34be3f491a74de1377ec643c92637437a153b011fa10aa11ba1bd0a9d80d650e0df1513a4648727842889a4cac4ec64defd979150b92e861658894fc8cce53a186c942bf4468ff1bc8742c467ac5)
(k 8 5 15 0xdd449fc3ed6a46cfb1f73f42a840bb190ff015aa741216ed1562932424053a19685c1c859d68709e96e0e7f5092b29e4307f9087f9cc1d4a46d0b0eb9ea1c9e92b42cda7f02fac51a0d68d44885ba50e20f4b42d06a58a8b90cb52c644e8a507f529ae328710a4c82828939cd4854e8792966b0893fa343fb0d4b3d7e87f0fe17c7f8387f95c541d65253e3a7591b42c3cc0485a1d6a4289096a7321410b74a36523fc8a0eab108b0b07558a175920874d3cff05b7f91442ad63b153fa8449e6a46d358886b7e83592765cf4e98ea648c893d35015a9074a4a0c0442bf68a1fb59203212428084f66e737ea1e6a9d24e114f22c43091d429ac94c2d0e2141ae96893fa95bab7)))
(br 117
(k 8 5 12 0x465bb450ce84bd4beb1142232dd1ea464a176a156216246889b75331110a4cc256a8f0f52327aa74454234a6f558a84fe13a6b0d6284b50dd3d56ab1219092da3d9631424562275421d29d20e65ac51af51622650a478b122aa122ac53fb7526b7046572ed163141338b78da15722dc90cd582dd12b6e8ed8c843a964a2dc8d041ac54a5ba1e7ab588823572ed182f503da3c8d58894bd43ca9e735bad612a71258991546892d34496370b6e85046e3a6362333346d3f88b750a1ec1ee320ed53c4ce22241db5127c66168f09e44a356a2445b90a9d1231526a4d63e8a8910ef358c8a12746e91e9192bb4113859bc8f8cc2423c916e848a0c5aa3d623c842c2dac51eb511e0da8f38a1612f56483389999d0a4e846a524f29246d4b43846a3d498ca15ea1c4419e443d241e69f258ac2d8aab)
(br 63
(k 8 5 12 0x42c292f55898a5b0a57e89d7a8895a8b16e86111d4c944a09fb3d1535bd831362a9c7d8896e89fb74544f6e70dd588dd9fbed4a12b27eb56e844ad48092b62b753a6b13a5b5b8649bb5f0fd529920d6790d61ad3b016ed2c44852a74c17e91522b6f629211124913b256ebed4ec31325887da34dd08e9913ae7099246f51234cc94c279628374f28f2dc2dd129d0b61f6525bab1137a79cee947a94125b7a9e231fe4b6e8c53266e1ea8d1e46e98a4493511a3caa33d7abfdf60a53148e3a4976f73a9d871b)
(br 141
(br 57
(k 7 5 11 0xdd2265e2d4dd0fb7aa6a8d3f5fe242dd10afd13a44843b744bdfa9d509545a9c5920e976c2c8a9154285062a916e880c556b2f5caac4e96a375f61bac17f8c90c97a85a8c96e9e6023d5017dcbe4e2742ce9eb75cec31116e92b53d0ab90f54e87fa1c8a893d266b2f6eb05faa716a448c97a8ab29dba454f22240a72867b155ac04949295a88d91bd494a562752b58885106c39eb75feb7)
(k 8 5 12 0x37532c5192911723758a3d5735a86b2c69e0895a9845b96a58c55fe1e4852c411d42b7532c53da9c7f86ea743147d8f56ea15422153a5f4388924edd1ce7d9621632712b26b3d31c54859ce7da156aa11ce7d8e70fb20e9edd4889bc2d6aa547842cdc7fbed4ec3085cdc7dc554a11f015a87dc0442a85fa3edea216b127442d2747ad453810cbaa1216b547a15ba2c47e9254ea844556a11e857ec042c646f509ebf48592f7ed252221c8f42b759248c9bc749e8509ecbafd22211b115b9117eb740cb2f469da13588a344de22fd6ea449391508a9ae573d46ad5723f4a51425056b1528250443c44c23f53a3746e8c97ea3c7d97229b11143416ebfd0b3d07b23add429159acbd8aab))
(k 7 5 10 0x7b5383cc5489b7437626244f2b9559bc589822d4dd44c30592192f54056a3245c982fd6ed2ca18c34e8556e8fd3d582fb53846572fd14ef516a891ea2256b151725a8de1dc7ea9c466262c2f5948fd6497c6f4eb75572f))))))))
(br 86
(br 100
(br 138
(k 7 5 9 0xef1357c2c26caf92cbc34c92abe160fefb9f83ad372597a3c47d6e24b114be16504fb131afa5f0ba2aac3da16899f72916e14f31998198ecaad144ed13a4d668214a29ca2a3196524cb3f8cb8fb4cf62c6d31373114bb7c665eff)
(br 110
(k 6 5 8 0x2dc3f85d4791323dee2ae3f0b06fa99452ba9a94b1f26647bde17190e642c558e741aa899aac99cdeda11e184fe7b08f99c2d4b11)
(br 146
(k 7 5 11 0x47b842aade2ad4b1925e15e97d2c69a5c2ac731568528e97a0baddb0b0de3a87534cf234ca39e51b3d87915e69c2c498af85885a274ba39eca590b96a5e624cc9b1a650e172d15e2ac57a5e5b470699e65f377589725a10e974dcbc8d88dd2cfe12fb79d51b132ab709ee7f09133478aaa831fa68ab2831f7587b14a3dcf42ac47abee12ca143d8d355a5e7f11)
(k 8 5 14 0x4441c33f226c184d2c44656232ff26c4dabd82730ea1c27d153899d499848849c31388a5c23c895388f28b3103da8e5e5167f2b23209ba189b4ecc65e28b2f4c4a2cfe56cb04be867998a9c4fd2e030a6e5f4525f3575cde1216b1914e972926987325c8f8c9ec9ea373f0a23dd1bb2cc5fe14b50e6b5326a1ef5f428e14bd941ee865947fd245acf5c252c575bcfc065af92f35318855bbae2610a1e4ee5f0af57dee2be97130858c86b10b492f9452833589bae16ed))))
(br 91
(k 8 5 11 0xde9f8ff4462aed0d652c89213330ff9f9099993e0e9920e4dca588b74759c242d4a4fca5c246d38488a963a23e30d04a58a88ad04454e72905594d1f110af91d0a2260e0419bcce3a47e16a56eae424b0742d1e8f91f7f865c7c51e0e85a3c8fa0eff09da66a57f93c1d709143a9c1ebe2942ad4b0b41e3e4744ce3aa5267077f986ba2130b07f0ff43af852a4a8f24ab99fc1c29b3b8c8f51657ac74da1fc99c754a4ce0effa5883d7d1f23aa091d5052983cfc5c851499338e875112cb23ab9a0bfe2ad3)
(br 92
(k 8 5 13 0x44dfe710dd69d044267e23f0b6e90b2267d9c62b290dd4551e3acdd1cc7fa3e9fc5495a3e39905a610b6ea1485a3b1538c444fd264cc478499ed2f3f7d8a39270b127078c9070ead32222833f89aae3ae109720e0a1904da9788c7494897c2c8fbfeab156987fc55f610b4b90b0a74bc463a47485a52558ab4cf24bc9786d4b8cc9781f65e3383985158c883ccc898ef1f119559bc41d1e4641d49769c463e7b11169c748f87ba3d1f55c2dbaa5)
(k 8 5 13 0xdd2864fdff4b095a86ed44888c7dba7327a2248fd151d88c540de7383a6429d0a28e9626ca33892e0e2d320e34c7b7fbd52614e285f6650a728837b4c53a5dc234c7d87f444fb699ee2a26ca122a9b93799b4e3aff52b0419484a329d4b83bc244e91169cfc1bb139b9092134d4565e6f0eb27f29309fc455424ed4d4fc978a19fc55a6ff0fe838de4fd2e20f3f276ff69b85261fc9fbece11ea9a899cd4a125ed37584bbec4bcdc1ec7db852e9d9fc2423a8711f3dca52e75c447083dce137cbd1f6984ba4d3a26c8e89fa5dead394c1c7d89ec753f0c247697076983cb4d3f0f569c1d36ff4c8dd23e8a92f22b3383b4c9fa5efb2321bc9fc762337232385f627624e0e6123b4b127150c25f69bfd4acb))))
(br 90
(br 103
(br 140
(k 8 5 13 0x16d29a4bc4192e73369554ec24a2885ae4db152020f738a5e16dd2124244ba3d0242542224a125c4bc242bdeb5d368670f625c1bc973fcf671349341c4753dd2e8f4ec140db15274ca13b0544b241152ea9cf225d1211e8906d44a9c4487547a748228c9750c1a4c68302e9ccf23ed3746cc6a70f74ba3d021025d13b7fc554211e9d29c4e84e9a5ea9709e4783da3d3a508ec274d2671ef4338bb4224a78d8891a4c14e8695c8a710b31a0c57b044195e42e6739135146ed40882c1d0b4e8837f9734b278479722068b050a1c2c47cadee1dafb9998d2e2bc42d2f479727fd2c7693d5ccce2aa5)
(br 133
(k 6 5 9 0x14937497c04969398dc7c9285ca962a172857b8892642e62aa157c1c4c9ee1ee4091594d24a9c9542285ba04ec15ee970978eabd732b)
(k 8 5 13 0x3ecf6a11d48a92e8115d8086ea062225f438a9945c8b98a8fb4554221252a8480ae50a10b091f7152e501202202a739a2a406dadd40cf441430dbb118f91f27ecb80846e72a70ed1bae740a5df68911106d3dc164a1bb11aa897a5e6e4046ec45153291f0e6dd0816ec051208f40bd48a953828a9c94bb4d1253ec929ea970f59784f9fd2e0a9d22a456520f76107b5ccae22dd0a16e84ec15eaed1057a91195a0f1da19c449636a192b0d60ae7acdd0741a8c9e11e0ed206962060f2950d0e2a7f09913726ecb27a76125044febf3711f092be28bfdda2764a2132b276830a795894c1420e3aff9bd2ca5889958838fabc5050a26e47cae0a4ac8eaa3377fcfdea46c9b87396d4c83a371d80851d05290a59bc6c9b91d5293753cac52a368ec0439847c76962831199c1dbab7)))
(br 110
(br 82
(k 7 5 14 0x44c838ff5f2bc5787f13bb9b4e3e2dc54d96f7899130f28cd35118382ae3ed385841035c1e7e578af41e3a738d33da24579a6721023fc4c479728c96f8ec1c41d1f0ba593c40a1623b112be8fa7ec3318274de694da5c5594b478b723b011138ea3d9606f55c2d7285)
(k 8 5 11 0x23c47946508a338c0425ce21fd3f8a9351469fc54eb29115479159f8d31a68f12b8a9fd46216434b883d4c83a8c4787137a6ceb1d216ed08aa066a257151031f6984d13738c7c448e33f4b93f23d371109b398a38a91511b80a8c13e0e539a63a08f47d3b0b7689f93c8ea9c8a889a571d4a4fe4ac2526b8a9133f27a8d0211f3726e3788d95d5e691d49491522aaf3a8850899f93d02a3236479158fa9e22b723e4191e11e898590111d80a8c2047b44c44e2222446ab1f2224ae2b3f20250622a708ad1e168f698269c488c7414e2285129388d388871479d48a8898ec21e7f4327e28e3ed3888389ee8f85a0572ab))
(br 138
(br 92
(k 8 5 14 0x9f90c4bd4b83934faa31fea70893184294b47c2d19408899f5c234c7d508e113388a321a695c1dc27d1074ada641dc31d51b0c708e11c4408e18ca1cda27f1316d69a232b8eaac888d21a58657426839a5d341c94e11f0747cf647c20e4f47cfc8ca96ff618ff0d25363f0797b4c4960e41cf6e112e34d1f0b3e892cbce110747c2c7090b7d93d38633331c33f10288a864bcff15b4cda42c4ce7e83b4e3aa5)
(br 85
(k 6 5 10 0xe127ad31c22dd0280836c9501699947088893da64d1c4385ea23e42d5e8099592831411b4ca1d29ec7d2f69a9c3c9da28d861fe444ff27a7eed0de36cf5a689)
(k 8 5 13 0x13d95b9d2f22651e7e97b2c3c8204faa573adc9793f52c5d0d3408baa30d69acf54a52c50a8e0a226a376882cfe22c308726da642c4db255e26c858f676a7ad32829f8a569adc1bd36404a51464f54a4d1a688a7a5144b0c809dac9478808a5c058630d2e1867523aa341880b24958e78fadd4e5d3b420c8ca9da62951f14aaf2565290b29d1ed35b9191a73f2169723e405a68ca8d867d40d148387d5188f55483bed4a136691f43291352cfab729647a95d2504508bafb7aca4528a58a599933475467dd543b6831f7a8c30a31a71f829f414aa399a271d80864a9c6494252b4ca08ce07b20696e125e53676d329689b0cfa44c69cec9daae6776a8e321927f226b70c94d8834056f3311232e8232d87630b75e696325f73f23a418833c9122043db84fa192874d94232ca5b0d1d52b4e7aff)))
(br 131
(br 91
(k 7 5 11 0x739cc7f835b2c7fa3ca19419e87150cdb810ff3e9011c51e47c95d97029d3987f50cff47e72d31ce828ff959416588f202ff42cfc739114793a4a4ff19611144a65ce7396ccc0de73afa7e7f834a748ec4c525c2292f58e9f440a0d824151d23a7fa943f8ff1eb3f27a75974b)
(br 82
(k 7 5 14 0x14b464e10fe8307d40abc475fe1bc8ec053a9b1821a49e267017f86b4cd1e1ef058c88f44616c325e4cdfe3fc2e9028f153979fe7d25e3fc8f20e664be56a30de135323fcf234a6c8e82f9f4217053ea3a8fa491f42d062764b3927e4cc6b979ff4b27b4c828ff0692790e9d4d953274474df3969b2c165c26193a30c52c62d31870b03e9ee1ee3e4f6989785a760a25647c2e3ab9)
(k 8 5 12 0x1fe1fef56092f2971d5ca8c1c6722327160a6c5caa626c5cbde5e3866625cf50f742da71d0d3978e19fa4a505eb7d40869bd469a561bd365052e09d95d05eae1a393924ae120a47e1670a5c47a6e2210534882d4c8ea14ea9b13999933bdb4dfec31c282834ea7057a901039b4df61a7471a6ff0cb6997682296a1d1cff70bd67a0ff7d8cb398cba0b4c618c341b85250c328c97268719290120273187437ac153a5b4a0bd43d68e34dfe23c80bfe0b4b2166586f4d8a126ccb57929196ff52da67311185a5e5a42c85b9c50996d3186658a132da61a72f37df511069bd432e7f013fbfe3a99)))
(br 159
(k 8 5 14 0x3d40cb4ca3cfe70cac326027ab04768b70fe1a56ecb4ca2414a7d958d31f689808d31a6a51a64be86c31467faddea29461a7573051019a9c2109448ff74cd4e1b793526b472964a156b709d3fcfee976c4c768d3385135c92f3fdea3fc3fd330980c74809ea4954d82895d0d117689bbfc3867b138ece4528529433714a50a2586193015187aa847685136aace21f4157138eae4f5708a524a21d9305030d1e6d92d344c94a7acf4658a55089b8832bbfdea3fc47a96031d4d925113091570514a3b68f131053695640488a0ac352a3c889137684195dea4f499c7602ff5ba146497225b139d9130f789a76896188eaacc32228e9ea43884a0ab9113116188eae557433891123a82a743ee02ff222cb11f828829d51e4adfec31090ea8f92897a4a9d80b253626cf513d8eae5c297)
(br 166
(br 92
(k 7 5 11 0x51c6d1ff3d0224d3053e8ff8e9195083d84d34c14e14e8892223fc8cbde0a69232e14bb0c1e497368d32226d8eaac6987d12f2b8584b9b6228e8349424ec6414397d1c3d9193ec7c9ed310a479561f52b4bc2e0aa5)
(k 8 5 12 0x32c558fb39a1229d092be7d99dfeed21646e0a42c85c163e42c8dc154aa112b888ff4bca1855d063f112962ad2b69c2ddae914a134269cc618b712e69aaa742dce21ed1e20dfe3fc7b398710e28f0e2ff4b9f5c22945b852a84ba351461ee677f88f112d3558a1529340d33908351a054a0d2830972ea9c29d4afb05da989747a0592106ff10650a945294b7fa8d867d82838a9ca10e230ce68f14e16f0b23eda25ea1a148dadc47aae1289186268859c2f747a5c40a8630d42518cb7d9531a6838584f27a349028912ea17fa95db1921246dee14e8f2ae5e3dd0b10220556648a72adc32f14782a367bcac426368fcf45e32453aaca61069d23281057cbe0b4b1564ea22e9186279428552888a6c4ce129e84dc7e22c31368f9192669b8488f88b252f25))
(br 96
(k 8 5 15 0x1930114a4c9944d9f6ff2bc809199789dc05fed3052c6602579010a54ec665e1c244a8c5195c89a65ff4b21680a227f91f2172f202ff33880c7c85cbc47e02ff698e95787097c449425b8e94d9bc8fbfc4c942265363fd4e404ff5bc6c73936192895b889212a14cabede4ac28632202c953cbc9596e3854eff16e28532afa59cc749112666e1c288b0c1ecfac9264e61c2858a58ccbc386320c984a029b379358fccd3a3a464c048c8a553d2dfe9714a2953a3fc2249b25dfe1374539cb45286f2644da949a9d8084d02693da6a55cc145789d978a5a754a2bc1a69b1134b25dfe2dc4d9e4e72d0d34c83fd1fa98835193c9752a760a0bf1b27427443a6ce253bfdc2f512b2822dc9f373f89bbd5094065e2e44dd370126617ccb95851cce6ef57f840c447f94aa11feb91427fc4c4be6e296b729629667377fbd6ef1d)
(k 7 5 12 0x46447c142370544423e22216369b0829451eaf3ec943f847bb61612f370bb1913646d1fa9c9444aac4654642e368f828891123a66e8f888a5cdc998858d87f0ff19a5a0c1d2b727a96c65db137fb0c4cdfe25b0b0f729c53bd60b2f10213b3b7a88385a22446731f083a988310719a5bfc9ed307d7093d888a5c9485069409114e5a75d0d242e4a9d82869c463ab9))))))))
(br 82
(br 92
(br 110
(k 8 5 12 0x8f88fd752e0a727882899cc4447cf661c144cd1da5a7211c4de6613d070df1d23a143787d6191f2be6f23ce6225bc214c31f16f61c760ab71437ba3e9987561a528e92b23a618c32525f95cfc7ba4a3087b4bc7e0a27a54ef71f107479260f29ba0f1f23a5c3d8fb9f87b0d6c38fce622d31438390720f5f47c7b9a641c41a0f473de4a69112c382c64928793ac47a3ed34b8cfa5861c7c8e19f070c219f3342d5d1233c3ba3def0b)
(br 130
(k 8 5 12 0x1e4a723e19deec3079518813d88fdc586470d641adc8f8fb8a888a5c7d98715b68ff29224e0f2f09b1fae94b2328f9ec539191ef070d253a5cfb1acbd021871f0d315107a39078f825f07a3c66720d247ea70792d74c2d311e9296e1428523d863ec478d2c3a6c2c5b9074fcf724a3d87d05f8f9eeba25f47a593c4be322be6f9592f4949311ef7838329ee3e976987520e449bc4bd347b8e434d2efb069c1e7223def2585a745393a41e164bd3f1ee9faac85c1da71d)
(k 7 5 12 0x70d7469042d3632c321614f2514ea106b4b9075090747c74cbccb5d222445873d6984bd0b5d25e42e8632d07575d606997c95a74d1a69992faeb86326d0aed563e093a5cbe0e8584ceab1f7f90709f1f0978fbfc88ba4f2216e912685d654224c8f2aa3dbfd0b7d86910e135828111f6987fa5e5e85b86327d2025b885cc53d21688cac85c1c33a86103155091136aada71d)))
(br 97
(br 110
(k 8 5 12 0x1370144d0b1ed3741c9ba0a4d6264f44ae22949eb471ea5b673378d9fc85a6628f07698176570b09d51e0ed337842d02613fd7c4de564d90ba596d0c261c968cc1c276ae18c2e664ac4dc4480d1c414a195937378db3c274ab08e7d9585ba74ab41d11998a12564d4be8921642cb744a1488935aace636444ab0ba972233969c7c4dc44c7c4d8679444da5cb7d7d3a55cae0a16f1326ce934c4de3a55cac4d89b4ba73570f242913479573d8895f39c972144e65247e0a9d10628ad3a3a3e0f3f)
(br 80
(k 8 5 11 0x23f4d44c1372b2565f19e0acf10b8990b76880c650b2190b67846ddb194dd0a8aa041b53d21669a7f1513f828f2612f9151848a954454c30b37aac8589b90a476731b03ba6d9f3f828859a71d216ed1a66590b219b5d240480cdc8dc1442901999152ac643251d99a370b24a85b4cba8f26e25e5a107378f74bcb48da3e405ef052561831d99cdd361da3b5398f8ed67c6c1073125ddaf78c82f984464794bbb4a48839ec55a6ff)
(br 140
(k 8 5 12 0xff0857fcd4af8809a6c21130155889d2c5195752e7a897f9745188334d1e52dfe7d1564e8cf0814ea0dfef511e929122925f0bf1f0a5a372f85a3c25d4b97a569bbfcfa09e7f10a4bc7c4b85d28bdc4dd3952ca2a329644b3d3b050418cb20d3728a7444aac67937209071b8291f1561a72f47d848fc6e1613a3fbde2608e3ebdc9b913559a6411564dca6d4da610a891a67da5d2413d137b897a5a0c95a6e297376994b419fc8993d4e5470ff4b41c6dfeed)
(k 8 5 13 0x4ba1642dda05d9bd2d077a876a7a8927a7d1fe834962ad30444fb4511b4dc75cf550ab13626dd2448fb1d73876a0c41bd4ab1da7a81763af53ebfda67909b274ab2163053697808478f29713d55a25da13799b4c26d9e9708ea6d2f011fe23cc218479147bd8bad34bc1deb2d13608369cf512c907f4d90b2164bc9e42b251e216971464e497a9b4c6584f1ad2b28b253a2ac5bd2c4d91f4188fa0d831b0526ef4b978fe184978fb4c7f9124ac6b24b39698d326d2e16eff41cfdea27485d2c3f8449bc974e956f716e1ff39419374dc6e0305))))
(br 91
(k 8 5 14 0xff11b7fbb47f9da851964edfe23e17152ac9c88910619596697f91f8591f3b420ccb47cb2cedda691fe494d3077a88588383ba42967f7fbd63a4fc41c1cab4a4a5996ff42c3e9432673f266ff32c762ad31d22be6609ee96987d2ac41ebe8f06b29cfac18ab9c7f88f20ede33d4e46e024ad1f26e57e575d09d3ec95ce07d9c9da8340447d9f2585c14768cf998652ae3a2bcd313acf34873c1467c2c828f5ac95999c1c475da19f111cf079991b2ac5660e9d10792907998acd3390cb4790b67937216813c885d1c67c1c57ce4266cf83b2cd35d27823f5399c048091b405073490523e3a23c8985b3d0a41c9c91280929839a47693799c744a6670b107948759bc8f099d7502458891129d338eb2c4dcfe9f83ed4e3e8295d4a494a3a8f8388f85b4cc2dd)
(br 96
(k 8 5 13 0x1a650ba43fdd21fe9d80ccc1a64bbec2164f64d753a1b47f88536c65421fc3f87fa9a7421442a729b7f8a726d3afb80c144653a19e8f8d397a760a25dfe32c32da69d23a13667b2c678d397a3ea74e8a5b3c41a8e6f050e14b86b4eca4a6f1d0cb27a769b69bfeba0cb69a749a88ca3a974ec0421ef626e6a7089b5091d09b8ea5da6ff9982de83a74b6c6e5e2142f92e5389b37cbc3c9edfee1233057dbd423b4329dd214ed3217193e8a3286521348ca84538a38c9195247db2da67d13369c75ff15)
(k 8 5 12 0x53cbd25142448539ecfb3691c53a4ad31427d8fb418a19292f0509de5f2575c2c7d8a1928fb1a67a10e809949c87b34d0b4f4baa136c54828429bc449ec8e1428524b1f1428f95616dd15607733cbf0b958184baa128e51e163ae5e8f8c87d1424fcfa617d885a84318a5cb6367d92889a3c46525a68ab9e99e5d8a89ec4446cf7478ca7b236494112653dc7c47d0cc27f2661ed5644c5768ef71fd1f196e91325f0520a2a6696ece515033d1375bb436cd6a628edd1154ae8e4565e6347c648a8fb7a9078cb8596af)))))
(br 78
(br 92
(k 6 5 10 0x25e164fda6225072bed33788fa5c8fb746986b3788fb4eb20d66faba266a0e28392f1934dfe24c475269703deba717fc6447e4a50d2b61c2d9e34c304deb7085a159ef708f1bd8633c6f5b9cceb05)
(br 91
(k 8 5 12 0x3342c3fd1242cff478853ae27194942163fe331344aac398738f85351238c65fed311d13b8f94c4ed1d98b2dfe2963ff0e73286125a5cfe8e4f838ff55bd447cba2251b2870711e23d0aeb4fe0210aeb13307928eb41c75c047584f3267f253b90723253a02ff1077fa147a91b808e726eff2033f4494b8393d461972b4dd0b4947a8651c64a6f67c1423e7308f398aa9cf3342b260223c50e661bd550deed42a2434e3e73858750cb61bd60e23ec92568392b256839079f93cfe8fa8c0eb419f8738f9dc3b8de3992b41e9685b3e0add)
(k 8 5 12 0xff69a64e17a9352334b1ba80b4e0a1d41d60240536c929667841b4d3220dc24d4d338441e82385f66ece67ef51321a592264cf17d060d2678dd64ce537052784ba3a39c39ce64b9ec438eb7aa6e0acf07f808872b26e9a450c241fdbb2982b254ec127e4140e2dd8fd0ce6216dd429134146f1a640489b852e1767a44d465f448e11c2f506ec64df531c33d4188534c26a858988fc4e16890ff4485d3fe271923e9fc9475925858a769c148991f85b7592ab)))
(br 110
(k 8 5 12 0x22ac311509b7dd14cac908aa043fc7d92a703a8fe4dc6d92af1450cb390fb15519152bc399b43789bcfe82654d8af99427c6c8ac7d4eb72365ce8e6194e8518207308f85bb4ba1c4859760a4148dc2d0aab618104f6af0413d9827f20a2ec2c578af829f4155568564a841d27d498bfadd4e3ec13ce33f2226d16e8590e4fc8f11e23e7eb78e847c650b82a155611d83c551911583a844484148e618f91f53adc9a90b8a9156788f222cf5391122325455566d16d83a965062a227414563e112cf5387b8b72169789c7c474d32f9151a4456671d27cfd566520e8f94e4655623eb72844163eab3992b08f42d57057ba150216e4762a890858e87157889a6e4f099a8281858e269bdd1eab1a6618ab16e4f0a0ade2aafab8a09a7057ba8ceab9)
(k 6 5 10 0x4546996e28c7fa9dc220a9b1f6e1037c760ab742b0489a160b72bce652e17139a90b21651d1f1ec8fc2e26ab42823ade7a17525097859ecc31fe3fe268587161a1542ed))))))))))))


end OMA.CellWaveec5f2d75

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H3_R9.H3 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=true→c 94=false→c 99=false→c 84=false→c 74=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 xlit11 noRed noBlue
    have hn : ¬ OMA.CellWaveec5f2d75.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWaveec5f2d75.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWaveec5f2d75.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWaveec5f2d75.AtBit] using hbx) with hq0 | hq1 | hq2
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit6
      · dsimp only at hq2
        subst hq2
        exact xlit7
    · intro x hx hbx
      rcases OMA.CellWaveec5f2d75.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWaveec5f2d75.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8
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
        exact xlit5
      · dsimp only at hq5
        subst hq5
        exact xlit8
      · dsimp only at hq6
        subst hq6
        exact xlit9
      · dsimp only at hq7
        subst hq7
        exact xlit10
      · dsimp only at hq8
        subst hq8
        exact xlit11
  exact comp0

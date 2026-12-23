import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H1_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWave15d16018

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



def rootR0 : Nat := 0x1800080000000000000000000000
def rootB0 : Nat := 0x3028142002000000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 108 ∨ x.val = 91 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 120 ∨ x.val = 121 ∨ x.val = 85 ∨ x.val = 97 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 129
(br 130
(br 122
(br 78
(br 146
(br 159
(k 8 5 12 0x2ba409c4459366d03d9c5465854145b3c3d87b598ea0fe4a656b323a2ea517ca4cad977a58b3af90a7b67a8416e364ec14d233a9f4fe3ad3e10a3049d99d025b10a2469d94cae48d3e755187f16659ca65b4987d246750fa38a049ea3a246517c9b5360e21753d40c743893d36a769f26a50d1ef945afc2bf51504a8c6ca087c9953361608459b4144fa9f3e422d1e3e9ec498b60fa9f3a88f9f4f72713ea089a9b4654c9dd2224c12c7d499b460c741b4512d9169f25258451369ecb0be4e2d3)
(k 8 5 13 0x3d9166d1c43686d8fa6c58885a6c266baeb36a3c878accf47547a8421d1e3d83995f93a041ce4e1ce3f6b5983682793502a52168f4d91f26ca510bb7a1e8f459bc908478b6a55883b87752c3d02cb0c1b594195a460db0b24cb09eca72c214a9f48acc43ed627c7b52d6c2168fb0be64e5042cc3ed6cf75f27b238fb4c4de4648c8f9f25b69875a64489329f0ee75a04759f3295189f48c1b445e86f947c2d2647c526b71b2924890b47c8bc6c9b6b2372959848ca4938a2cb8f93ad1f94a048d8eb216f94787114214d033d949b5361326d20485a3c2044a6874142c9ab321642e6eeb090d0d418f88f9bbe516bf14145858d2541b58b3116cb528b11622c6a33d2925263b418b8cb0cba8cf5431f28ed064e0f7274e4938a7599960ca6f3dcf462e7a4e53d93a3ec215f39d4445d5e52cf))
(br 101
(k 8 5 13 0x2649082568f678f7212e9c45045b528478f6cf38ac405d87a94cf9085d0bacf38a2c3d88e974399eca5909b43992bb782dbfceb0fa424e2cf94891a1c3ba643e85b1ecbe164ef3952a0490a3646e7a1ee4e23a8b1ed275dd4a26446e7a7f1323dc9c4c94185c3d6643c174e21fcff0fe5b05f448fa7b40ad49e9fe1453e59a6646d313e2d45aa2433a9c1656a44819cf65f53975025844c8e623cbf6b11e8ec5c266c25d388b516a33a941c56acf0715aa05628d)
(br 83
(k 8 5 12 0xa30da48d3e51bac9b13e36851ad49f1b61a7b19e2e8da4746d69a2c33d462bb3f28c3e47f508731f522b32d86f2469f90e6d4d929474a3306cf2528eb4c26a674891d38a351619d3d0a233c3445bfc5183f93f2327b291030d9fb148693f2570f0e28d45889119b0a52a159b3cf73907b09f36cf4ba283274087d1c48fa2da6e91362cd1f0b33685096cf73f6093f13f40c7423c912da7da647d2326c2063a2cd3fb2b4e4e0e28123e40a85462949b28c38b4d1b1b)
(br 155
(k 7 5 10 0x224749fc46a3c3f8a09fe52811393792315537b06122350b2175d0a11c51a85c24da9b0710ae3fbac48dd6f95f88d2fc7d16a7f4fa8c1f29fd0e1210b4e5f2bf3e93208d47c5c3051e234e9a1c24da45d0b2353e9302bb06822245fcfc8b912c14f9177c84f9d67cafd462047c9d6710ca45df275afd1a8b)
(br 164
(br 56
(k 7 5 11 0x7b0eb2ea2c0f65d2564f95e7ea30a35a9518ea34449bc9d9177c875a8c932129b9185a9276b1d63e4fe4993723574adc767ebf1299183d9327723a8d9f92307b2bcfc1be3a99b593f1f22d646226563fd2328b2b9f9debad304d62e8b5f885a3b292bb2b5a91d28e6f21686a3a51ad672cf)
(k 8 5 13 0xb523c91a1a6f0a53e83d9f4de42d1ed3272cf2463149b1a67daa92b24295bad1f0f0a33b86f33d4a33c67a2ceb47c5c136916281f4f68123a95a72cf5a84dc8c8ece410c5aa6cda2c5671b5f8770ea3a4da1d4b35d505a73f13626d1605d95a72cf5a8214ee4d88539ac4859398c8a3426468d91b0da993a62e9104a686eb2365b5989b36822ed7430fb2339a057e10274cacb51194750a384709ce7221f2b74a2c9e91b70a65a6264e1014b2ba0b4d02e917f1b379342d546505a60de5d22ee9488e9216469d3170ff49893748e9699f459a2e6f07b69ad50211246a8c9311b3ba2e245461b50b49afd325f))
(k 8 5 12 0x26a49dd3092523989f25361518e123cb08f73f698469b536b50b5d84948f64eda6235465f5ac348493f26dd31f27e4ed464fc7f23442d22bf24e7d8490b242eb4c88fd147fce4b7c846788ed65d7295ad0c8795121b398e9518f8ff0dee11476b4c870cf4264ef2907b3b91227dc3395a87fd0ca1cd4516b21b6a2183518d92374cf62e4ac74c7c8bcf4a18d37f837b04b2265031da08908819eafc1ff398ed043a4a559894c76826f2522531b0fa5b077449eda61741763e7b27d46b513e948236433bafd662d40ba775ac7d4642d26992f90f1633f0d349dfca890f4767226b1f2a2436731d9f9210864857e37ce5335d2424348da1a4363b3f9c890df52b2c30d948589dc8ea528b06f9c97d9483b97e1a47cda7bb5921091b849a4ac86c767f39aead44ed35269359f93f26aa38fc5ce35b))))))
(br 70
(br 69
(k 6 5 8 0x4a41c5174f94e6d13919e53cfc4d8cfa4a1b29388eb0e2a30da38a9d02b51364288306f5a89b42d250217474c5d22a5)
(br 54
(k 7 5 10 0x9109ec51064293f46d7623c9ea11769904d96e364a5a61d6a7b58539ec52b2c44b4c34c4f53dac759a6278eb4fd8502b50a19e8559a89e99c74cfc4d4ce284bb9fd848f850ba42ed434d9ad45fe04fa8aec4184f5d99c3ad2611f435dcfe6e14a850a5286a2bb8dc5c26e86a489ba68d30f6a740871236538eb38a458a0eb2fcff294d44981fd27379ad344da524ac9b3ae6e8dcf54309)
(k 8 5 13 0x33c3fa94a1142489bc5d89310a71176835085d8df1b52c5c3e4418e29358945141a288937db44a4e647be543090a1a29222850a9913226ce221e848f69b02d8ff498da9562b509332e2e3ac75841b4d4a13b69a95ff410a3388fa7584d94451a2637092b8eb14a50a151e45c50c244254251042e86145370950be4eb39a7c3acaa48c71588933ad2224c194ce7b428a71061554ea314e8507332dd61fc1eccea312453a159eb10d3748cb34d0aa5a09451cc508bf2fa4c3152691053ac59649a1448ca50f68367a8e2e42c7ca6ccf20c4d9d647d9eb1848eb0fe0c5091fcf641a9c3fe360fe7b16c474be4f69a941fc2a9ed0967a8d6a81)))
(br 90
(br 64
(k 8 5 13 0x22460a529f0ee4fa644784f91e5db98a730414e9f86d35259588685b67a3c3e91e9f189ec49e9a52d1e2c4738d83f88f759749391d449b5322c49ea9aff52b2c60847a4e71368218414189fb046d1fce25b106388833e9ed3e534cb1966d22423d961ec8590e5b8d9f43e8da835292b2821f63b3b08ed1d1e4ad2387b2d4ed30da419121b54a24a399f45d0f634e3a6d538571f43acfa1ecba1a64136a9c1b64a30676834f895a830f13f2ba0c85a959e8b0ee7f8a7608830f6711217fa26361432514944a9c5a07b8da0cac8cf758c133d06712b275a261a20c67a844ecf623f3f4f87f0a77f8ff4b2531f8e9c4ba0eb43a12117493db3cfaa3)
(br 54
(k 8 5 13 0xc90f68522418c576491f07145cfdc222c1a67d308bf3898c5386322caf3f125288538bf3b9f8288a79fc5d1622dd68f42a7c1372c8e30d0715b61b214287fa6ec10f68770a6c5b63a495a646c9f7088b42c20caca428f6984945c6c29d164851f4dbfd82a508b23d3e10d42a6c8b1399ba258221c45d3e8ea3dc232c8722642990ff10a94c767e4ac3fd0647974a1c84acc2c23d0629c8323cba7b8d92921642ce627f293da3dd64a460bfc4a64a1cca3a3c7d42e6e4f29a46cff4291e23e1642c854cafd36a1)
(k 8 5 13 0xb10f61c6128521a8911b8e8c18693f28ceb1622c91ba68b186944fa9b1fe4863623a8f106a3182246bb08a60a0d218da14ba247213ea84305fe16d2923a7fce44e63b2111e2c67f498da9469941a485250a9ece46091ba48a5306431d2e91b214609361a99061252731fc1cdd68f4c823dd6591a6588a5608a5142ff1cc75a3cbb3d13fac8e60b2d34787127aadcfc95a7256c83a0965217fc748d9a61c521053c9dd61064d4cce5830d428512121ff1b424e69b08f8da946988484f426469b39885b4d1e7b21a4a4e61cd1eeb3ea7c6788324246d218688308f3ba9439a6cb2c1428709bc39b04384de75a3c5348d9be721bd1f1fe3a7721a3989f95cee434859dc9a854c88f9f41bc9ac123a23aa53ec85124744794e5189f7588ea9d9e7d07b3e867d256b288eb4cc34e28b)))
(br 82
(br 141
(k 8 5 12 0xdf1d1c349060b4e56233279d89daee837f94d48493cd53d8f836a8430ddc60891906bb5083da148b40842a06931d2c6d6a70814f8a8a063a1f6ea174a8d2521069dbc9bc2d3e27e7e8f1628e94281428811fd1f08123d1fa6c2c204a148e7f1d0fa29c7d6994227aacb045466f0b47845b2d029f36c949b96622465c2c59996b108122d969f378c111651a05210a340d2460949428cb8e8813eac49b8b10ba91a4c2c22ca340a7d0717)
(k 8 5 12 0x132518814593924228d0375a083d92c7410267282d31ecf48e9d22853223b511232a2575da842db3f50aa31f929b4092c5e7a33a159608736b053623d3927611e9f8bcf51610b1772536a6d4232c51a04a71469d8da5dc9442e3255e4242e4b4b196045a053f4d2821169fa8c967a205471741cdc8b8f64d8bb1fc27cdaa719e5d8bb21cfc4c8a3409171ecda6723e9d83ed742e9dc662063a27e2e8b419210839ac7c90c7441a6423a8fcf44791f41975164851f3ed05a6ff))
(br 66
(br 80
(k 8 5 13 0xa722e53a052127a2054eff14645df21067b22ef93189f1f2a313e8314e95d1c29d4627e371f9f88f8de775d8bb4793922f2127e8f976ff8e8539cc4259ea327e8dacc23b1b3baec476367f91b5993e23df2839e9744762e27dfe0737598cbb90809e9b31cddf27d24a758617c85d0e6419be160998fd5424cfc48d0ba69398ec9c8e89f3d87f27d7f3d13f9284767f255fa6c11f39484babb8d84193f8ec5dfe18c22c24aea7e9908f18e4a48e1285afc14ec139884a3e16eb08f2eaee6e6d)
(br 88
(k 7 5 9 0x8f0ee47d6699075b2d1e9f2927f8ff1cc4f8424e6639ba4cfac913f0ca4fe1a9959838b0447c2d26bf0a33b8a4c6d6628c8f1cd3e4844fbfe3a23c9394919636b311e2cc7b8da7cfa2cd2119e1967e4fa9e1a83)
(k 8 5 16 0x224388818b9b43b9377c92509bd5612734f9f415d0b3e8659b44fe931d70a6441a3a2fcda20c5f9b6123fc830ff47e3a43616bf458b324a45dff1d08b449742889ec6e1243492a3d16d310b498247258d89b9b9b48dcf61224a5b0ff2da4c9b0b6498849b5373d308399024d13785a3c28a3a309c516bf038c3444cdeaa42c95b4c92820cf66e8b479bc9ea4a86923398f94348d861459d51e834f88108ed767220682ff434498b5c6d6624d7e5f06536c941b44d4d939073459bd13370632e89f4f5218d90b47432c8485dae1a834c88f26e23e4e4d2d7191ec19486c3c8f21aec1ee3e27c872336b86acc27e2e96c1c67f1d8d8459c449e769f86b4c4ddf2368518c84f95c459cc8da7e1cd3f192ea0d4ec1)))
(br 98
(k 8 5 13 0x4243f9371179ea1a6f20d169f0658b83ac6c3f93f7f8ca849165d41a8c24c8da8ea22054e0a739a4c20ceebb1121ed1b424eea32e83a91f3726e8dcf49ba7a7f04fbfd2627c7b3f8835dc5c0e62473d4fcdcff4987b3f82e9ec835da9cdaa110b8688313e51cde3227c28e6f198f8409f4379b44d9169f538c109f36d3447a1622d3f351461f48f4fcf62e26e8f1f53d84a449084d27a519f66e1436b94893106731d6ae8949f61691048bad261bd967f40886dd42e8c17f93f106c186d74ee182912ba4f612cb18230636a34f890bacb5a3a154f921b214491727321758890e68360974759592568da6f39609351699)
(k 8 5 14 0x6d11234c6f36b849b83ad3e718c89d9f29b13e464ded303ba6e328b9c8af88b4fcfe4a46ceb0d395916a71d64257e9b1252b9ec6986f1eceb938ee9f14e3d88dc9c4664e814f9b49586749e6ef9a6893d3485a643b845c2e735d86a44326120859b495be4e7094989cd5484a721b64b290da5fc6d66077a095c84be442c778d9397f9b427caa368929944da8a67425f33d23e3e6124244dcfe6f5d489250feeb1fe8dc743f936f91fe1c4759543da0d02cf5188dc9423a999491d7f90b4f426d331d8d9b576a124a8490b2524ae7f25257097c87ca64419257ca7d9624c990e69f7589f24c9f8499565325598674f44f5671b084c6cae1364f106674089b20d1f4d06f2cd3649906991361cdd6e905f937498d91e1262ccf94dafe7a4debb254888da857610292b3c21b3f1036f67a0d46b1)))))))
(br 116
(br 78
(br 146
(br 64
(k 7 5 12 0x26c7d13d458fb3f09eb2e82790eb466de5067aa111953875c9c3b8b33d0e29b2b90913d59936a55e9bc24e6f12237cec37d6cb649c67858531cc3ea4e5b12785c2526424c151859a8d1628c9bc245064e6f75820a4493c3536bf)
(br 88
(k 7 5 11 0x5fcac9b2564d90f65a944fd272d86f3284fcb76fa489fc9e1a7b126478cb0b6751bd4a1d420c34f69f13e27ce6194ea49937424fe1d493032a84fe4ed7e5713bb78752fc50cb634e567f9fd24a6194934c8939fcdeb310921632a457e2162da1242d3b94afd26252529fc3d92b1653e9127e24d0b2a26548afc605221ed4a1227b9f87b5261a7d69887246899fd9617f290de123295fced366d)
(k 8 5 12 0xfa3ac8b36afca4a1a75116bd12b758a4cad661e559257493a87713db7c5c458f71f09f9ea329cc9c4a4b62944f9b5162cb293dcfda64648f91fb7d24938eb0d1d622eb637a3e1bc9b27e777384d8b39ba7327859b57e2cca6a7e75233271591335f4fcf4598b34588b28dd623f432468fa8c42e1b273aafea29104dc9ce208b379642ca441bcf61cf3d45873cf54e4d9b54a5444794a22d73411512c9b4eac105cbacba28c5fa4c758bb6f2287b17e930f6498879976f0de313ad256623c84a4c85b2c546de24c4892677a49d4daa1)))
(br 143
(k 8 5 13 0x408b93bb044fa9230549849332b16a4093e27e7d27d727b16a22517859231828bc2cb62249ec5cf6d3016327a694b19091a9d1a0f6d32843ec8d633d3688907f3eac53e48c84cac28612294849b54f1908d8ca243e89f4488945ca5a9c699f4f61fc9f91cf502cb1961ed4e9b07d3d88d14e9f528bf1bca34489f9ec891125ae7f5138853a24a522e52a3452c2c42d17699ed22217370b59f937aeca44ac5cdaeb22e6c73d60a2c27c77a489f2b6cb45d0220440cac29d02d326c899721642cae4568b6088128c19cad9cd02cb26c398de1bd028b44889972c14fca687d5ccaca287d8988b1818491634cfa8165895b05735f069a06baa68d39fd24f741)
(br 145
(k 8 5 11 0xcb4f4599bc5161a0fecb9eac443d021e46d14b9ec3cf61ec60cf5193fd3e1bc3f9461b4b68d21e129b0c649eae67e7bb5a9c17f0b5089ea94448a3958468f66d9ed65821eca4cf49f89b5f9b44da945fd143d93e34c5f8cb3fe04da7d58ad44f8526963fea33b073368b9588734fbac40887588b14fb2c9d85c9e53fb095b2c4cb7f9ee7a0eb40a7c7594e58a447f8814f93758a963317196858cb2f6564fc58d445449b4514e65d563309)
(br 147
(k 8 5 13 0x1c44fa8c38966930ada326f28d4a13e0e29f36c5c3fa9d665b162518305733d8488789389d05fb2b22e4dcde518b9465262d4bf0e66f14f190be2d840accde8cc5d3e14739ad4235721be33175883cae51944e82eb1095c8b55045053284acc2fd3284a4e6e4ec69ad61b0b2d642cee57c599412828987dac504a0a133744c2cfe234b5bac29d1a5894a5b478599dc4796c38a342ce16424e2794fb2c8ca1229485c3d964ed4e9b0e2738de2fe27b94bd478a1ad49da9e1e212b929c42572e72265ab4e7e0b987cf465865dbe8232e7b090e24f86595ceeb50d323e7e17d0234d3e7d0eb8c89f45eb62b6d3899bebe1bccb1971908f13e47cf49e9f59761162508e22c4fab52266587f2ce7b091422053e212712d82867b8987a9cda7b)
(br 149
(k 8 5 13 0x5294d10b6997e7db0a044f459a04a5698b31b49e9757e14a3696436a6d1a0e2891d6bf37a447fa260b2bf0b2ff49a16c12262cc878debf1676b11239d0b3e87d27a891126fb5a06c21dc930ca27e52eb10f9e8268fb5d949b5629907d0da5d508e51bc878b67713eeb196388cb3f8cb2769b3e9b45249e21f3d369ed620da51ce443cdb3d0aec654aacd1c4490d36c2d82b50e52947d0a53b88d45b2e3222c50875dd4e7b09fc5a8b97387f1be6eb5d74608304b28badbfc45869ac4fe52c45b4eb65d4b91a745a3cfe2604f5368b40840a24fb5902db2c3b9ca7b5883db2d13099659dd02a50f650916b987d04a28b36595730423361a3cfe2709)
(br 148
(k 8 5 14 0x7d28e57d0ba19dc11a8b5388b0cea765c6465a6c5890b9b87ed067a1630f4dd6c14a206c33b87848b9d0b9b89f2c273c3d4e4ed1317f0b0e5859630f4c8b1b593717f0b0df1314e1753752c3e82b326e0b986a273b21a49a173713640973414583d9b4770daa10ee715a851a4443cec43cba388e736a2c3393d879ec87a6d4ec12be9e86f8988b42c408af97e912bf13127194686d0dab55888f116bf85d74216b9b2d066e5853d045afeba576b33721a5757210d2ca2d7e2c35d9ecee1eeb07b11634cda2849634d593dd767a5147583ed2d173704fa048dba93d1d63acf75d11b6b36a9e323047d166172a3759164d8b90eb589f4960fa3f972bf0e253a6e7656cb92d4a71f4f75d166538c14585fa8c1b6968b4683ea045a94e29ecb4b3d89958dae1b3f)
(k 7 5 11 0x24d091473f091609260b39b67b170fea759cec235270b1463788d4788f1469d9fd0b5fbac5a83fbac4087f75cf61211aa716ab152b2c469419e86f29d4a488e7234e24f44fe2ebf0899e9bc38a35028b)))))))
(br 70
(br 69
(k 7 5 10 0x39652eb21226d331114e71102206123d83eca41554f3775af44193e4d88327e2e10b41cde12c10b244d824e4a748939272913289b16d0b4086f0dea095c40b2e6e0578882b9ec53c4d02cb7fa941d471609d63ac8f87b3accf3d5391313d1e5024441e5024e513a5d0656591964fcff0aecb328c132cef3527a4f5024fc7d4ab9)
(br 92
(k 6 5 10 0x27cbd759fc27d2606758a4434e167f41833a469314ad3a4c5c9e9d64ad233b93548ceb1d6815087307d05fafcf6571548c50d1739bad3f090f2758f634ceb1ee7aa7)
(k 8 5 16 0x45c53af444ad429d6a2051728d42103178a8cb21a0ff29b2e7aa710b3fc5c1963fd362ccf562b536861136bd0d31dc6594e6d9eac4f632cbd2848fcf48917a3acdf4111e539465e8a350c5c4489b136bd308eb1dc7f9366d58ad6da55075d045398449996a12c4fe4dc81518bd28c759fe1e4ee13c710e2eb72a6c4da2a28c388f27375a7d6a7d07f9dc3b86d889e4b61068111eb50b12da9da6a51368b86d29c4fcdb0d295a69107750879528a326c4d954419fe47a956a227591431231349bfc2249da0d461064795930cf527378bb044da160a18ad265620ca38819ecac23e3223c8991ec148e5617e5551e6d0dab117a465829f85a4c1fcda4c860a054623d26eb9b82063ec11378ca4630656932568f93591a6dff09)))
(br 94
(br 76
(k 7 5 11 0x89cac59b9c458930f2bb2f859a2d070b0935f9253951751246758fe26c8ba249b9b5171113620c4498423ebf1e4529be6e8b32814f3737bac418de27f2747cce89112499fc26dd64dc49afc6f5991f27a52cdd128b4081fcba8b13744d16894786711fa2a2c3e89b1f53e87bac44acce741)
(k 8 5 12 0x144444c18c8c11cea09067a8b0da30941208718c9f43d82e9e68220d2617443d667b0732687313483411662ce82830b326f259e93b16b9fcf632e745a043f88f498418369bcbe810f68f5d90f204919ec4de8257758411ec51482105119bc644de831f45a2426e389cc4ae128f458c1418eb12b2fdd68b0e24447175ad4fa20c791fe7f0ba38888cdc832ba1a1c43ec643785d9bc5d1e8b44a7c439122241ec9f3c91311112815987b10b408ca8310b409f421683338504ce819b9fe895d8831374adca1cf379ea3cb9032a0d821be227912573a164f4859fe83b1a049b913282834089bc5e228945a94b192b0f7417288b0aa7b388ff5280fb792bc3473bfc1961a445fe8316a23e2d6f7597f88ba29c5121cc309092b9bc9288948d061cf2536aec494ca4edce43d1f8587117e83b1a2d029b))
(br 82
(br 54
(k 8 5 10 0xa123c53c8c6092711e5b50ad45a8878bcb32bddc4585747cb62b35d16647c95a69f1232d42053e34e93259e90f29c69a7cb5aeac4182284ef257e8b113f1f23e7749ebb0b094dbeba32c88c94fd2be4fcc1acd76562725396abb14e5ab2c7ea228b8c832e2e8727648d3b45cca830995d8c152d16e72767ea2e205969f9ecdc7391e3b88b252794d858c7c0b18ccfc8cd356b1114e2232b7384190d633d5d88107995c44257113ca7c5aac596ff)
(br 62
(k 7 5 10 0xa32ec7f972672162b9fe5c9e4699463fcb93ca7c8c8a30cb2b9e5fa11f4b0796595c9ba7e7a50ca0cad6d888505235dbfd42e5162a08e70ee5f9f96f2c492c2c44d063e21c89a0dfe3945d99c4de7ee751a042d8ae5c94545c1dcf2fd2c82b9fe4f52ba593d8f9e5ca39d1726e2227b1f19420e8273c4d028b)
(k 8 5 12 0x8b163230a75893e911ce4781ee228b2edfe1ecff2ca24598994fce55d8e72534169883494a727d2209f41c9499518cb26e20e3e9f24ae7245168122e509194881de82cb23e1131f958c1182778ca2dfe11247a2ca110e5cb0423d2220c8b2e5829f08b60b9c8b8509e69222c21d37609e4b247c5cb049972d067a5d04790737858b9276a32453e1972b2971f07f3d93f3f09f60ae4a5a3227d2b9fcde4a305391029f2564f63e39d779bc944ae3249e2616c87142419fc95a4e67948c127a20dcabb9bd04de2ec1369f609e473976910893f83dc5cf207faed134133a054e1740ce93d05128123e50652d34c8408eb252b63c8750f21bd02834f8d42e5021e4776599445d3e057659e489a2421e8bb2e7a3fe2681a08791d5821d2521267a2251e2ef353283b27c5391ee54887910b27e52836097516fd)))
(br 90
(k 8 5 12 0x47c2449e32a70bb3ba841cd4225692a3dd69908b5388b2129f47851a2d1227ca0a25321cea114e50c24992ecf420d42225324f84c8e750956521335913620d42738831328b4fd3439d3239c7b50884a0c84a65633d7f90926c92828cf612a109b2092524a9bd2c508ba4ccf6129f0aa14e41445164db9c4d8849caaecdd430b479b43acd35ae8a51488944f20e3112221e47175d15320a34589949dcf11305130d094bacc222ce218444b9d464343ae82614f8731d6e55088c9ec8b0eba0a7c41a84ba1bc891fe73a8c73893a7ee786a6c8690d38a7c398ff369caa108fcfe5213e8f13e5711fb6a24b249c94cf5cb412887334c948a310d1aa6e464349b13e8f3d9dc8493e3fd094d9b5627d)
(k 7 5 11 0x8c8553049912247cf71750bf50d08c9379ea7e2e24e1333d8ba7c426570b23e4f64629cbb3dbfc32e2e42ccb4fcdd424f491122244de69a9c9bc5c489ff09589b44f481a08174a341538a094449e8277073758eb45afca0ac248e1222d7e834f92b29c8b8eb28891baccb3fa7c75923106bb9b8a2c25730b1764dc51a0493db493a6f3d75d05427d))))))
(br 146
(br 115
(br 78
(br 77
(k 6 5 11 0xb5294126eb4094b0f16a204a587885c3cde7907b87af4859f21c57a06f3390d1cca27d1273ea4419cfa37a84244ae22d3fa49267159837d6c93c2c2c50d3e8e693368399f48b10b939bd02bf)
(br 69
(k 6 5 8 0x6d23e7a3049fab2913bb141b4a34889f946918c9943e4bf9e852e26849d4a3489f44e6be1fd0fa591d1f27f0bf3063a84a4e7e1377c93749afd4671)
(k 8 5 13 0x4ac9ea82859f42e4fb430429fedf2706da191e0bd259fd7f3704fc661613e8ea144fa044fae54f572de4652b4f87f2876f9383fd2cabcac9e97343878a727c2844fae54e7f9f9ec3887c9c4de1b54e0a5479b4fa27c5392785a3c29e56f93983b871329bcb90e21b49fa262d9dd227d3db4c4acde29c8cc2c9e8388fb5b939bd3e27f2b0439fbac0fb3f75dbc12e1e21e5b378eb21d6c9c9612872b87c2cee07d42e4e9f02fad85b5395b19ca0a164f3ec3c21a7d2794f3f3dacc3d9425393e1ec771fc294fe9f5c8750e62133f3b90a0e6714095c1c438a05d67f5fa8c5f82f9629f0b13b85f2c53f3f5c81e4eec524e85877759c53211e50d0d4f94449d7eb309f3d8b124e49d62bf95be42829f289211036162bac434da2863a1b5a628cf65044fc65d60a25f0bf589b48797e812dcfcfa93)))
(br 82
(k 7 5 11 0x1370b21681216a1c9c2869f8c95111e2a3432dcf44fc664f6f09b629413e8a1a6cfcaf8ba0ca4fc9cbf49ccf502bb5083fa9c8311e4463227c5bcde8f20e7a8b06f458f29b628af99c518a34fc6c17481446be2db5ba0cfc32afa4085a95cf28b3ecdc184bd146285d72127a27eb350ce50a08569ce51e1fc3d8833fa8d3eb9)
(br 94
(k 7 5 10 0xe27c8fe0e286cae1e0714093c3893d8c9f67e8b13f49d0a0de39bad8a22c45c742fcda91388f909fcacfe1fce6eb14eb33ea64628eb2422ce6ea71d70b3e9351d6610eb95a6ea71d67f388a70864dd16f947859a45729f14b9490b49d3e27c45a3df21c4a8c349f9f95f038a148b3f11650dd70b10250430d84fa13f21d855138d6d7e9b)
(k 8 5 12 0x2ccdabf0a120566b91263053e0ee21675369cc1d5fa0e6eb0eb2936a4c9f8793d8368ea730da93759fc26e7e4fe5221eeb4fd02bb508bb23a8b1260fa958794da05761dc6145bac3e5597e92b46e3ac14c93f0a688a2c9fa6c2693b27e45cad4e49c774dbac0e6479d48ca7613e939fa0582fd11619d3613626d175d1361dd3361759f460a1a24e7e3ac4dd033f8c88f1d673094bace675508609cc0fb3f40a2d3e46c87a1a2fc86c3ea2eb0b60ae935fcfd366d48b143b8a327e1a0e2d34783a94e8f132a314e4c8539b4e28b608a326417e7140a1a93a7c8594e5846d06d50ac2c13da3c111abc3d4e4f4bf9d851afe6e8b75845a8c9906d508bb146774c89907927a9d16570a118a3ea2e6e17ea4a228b07d5fa8ce2819f8bf17e570718687128436a649590d9fd2479318abc243ed0616eb1ed36b5))))
(br 78
(br 159
(k 8 5 13 0x91e24c4ca44fc64cb8434f9f2bf18a33d7e2ba102713dad4289729f13f3d8c89ecd427c38c76bb1994b0429e922056a574aecee520c8d2423851479b4c8a04b76f2ba0cfc0d242ed74da5743fc7503293d85de936f2932915d9ec8df2a113614691146c51367d5f82057f0d27a5fdbe3a5941f6ca91ca50d3d95b48d3f510653b8fa2f5922e4b3ad67728c32a562faccf2192919dc8560845936c51667d40829c48d4e71c4c24939f5f22fc478912dc5c3e947234f8811f43e8cf2564aca3a5dbce2b507a204822f4e24a49f5c9e45a85d1884891e5d3687f40a843e9165e8bd36994f7610a8a3abf3e8811741ed02b55085fa7d7341)
(k 8 5 14 0x912e45cc6408f50c76de33c67d9cb98c889e36c34107b3f891091289027d4f83fa0447a863a2046f12639a923d849946a18edbc509fd9f3d48c5e9665c8de1ec8b4788cacd3f3b14a8b87b0aa3cbe4cb3688ecf59e29ca0ad53e2564dd341f49b316c227ea33d2322576f3dcecde27a585f2a0dac5063a4f8a09fd473b071aa9370b5fc9c9485c9ee4614d55ec32b42e6a23abf17e17f51484fb0ba1858e46286a1369ec52ea291c767a24448d243ba92408cb94c745f8bf8e9179e90b94ac27d29222d7e4f4f2b9a0c3c204fe2cd612b3213c91e9185c9e48f0ae90afc5c91e2e61f17a093d23d237c8bf2ae5ed84194daa12f61667f3c95b4797e16abf4dc9c4996645ae61737))
(br 92
(k 5 5 8 0x1748b0fea328414285a088510b429e4faa513da096114187a151652891dd53e22d7ebd)
(br 155
(k 6 5 9 0xc515990a6462a8ca897f2317a1f51e2f57e1f53d8bd04628509b4272a147b167a4f535146bf91be4629420b5184da52a3e320794c9b462a9a294c53e8c55ec3d3622caaa729395b21b5522a6d7f0b)
(br 134
(k 6 5 9 0x17e1e5831d06d146bf9fa7626cf685a444089b4897e3c89b26426d02445613ccfeea4e41bcbf9dc9c246233f42af423b3960847672c19384dca4585293c923519367b17e91a7e7eb5)
(k 8 5 13 0x29c4fe2e85a8429cde3e50b4c9f4a692b4fc6f2569f8de7b2770b509749d8f65087d1ed3e27d322643887140909509ec9f2ead45093d0a5a49ec09baaaf4f757918408c13d89b85a841dc4d9b522858c18eb1429485902a13d8e62830b08f609b536b50f21829b3893d3eaf69626c4d9b44d9ec519923263a991f216d5d8e9394ec3b9c51ea11639183fa3cbb26c4da1cb350a9445838a6cfa0f6a108ea84ba7911da09f450a1c1f53e26cc18e9c51e07b508e26d14229e969e97e52cbf9dc742d93e21d7621d463144f94f61459f502b50a19844d97e136bf36a44fa27c7b2569326ce226c4dafc52ad43da3ac51362fc9b8e9c5024744d951ae8991e4da7d32af67f29))))))
(br 134
(br 117
(br 90
(k 8 5 13 0x11d0fa9d05fd5e461f6334d28e9b91972ce407d87b2c9927ea7bb889a8c4fe56a77393f6111d1ed36204730ea39a748ca3a7947879215393eac414d9ea9e3a5865210217c4d87353a14b228ca39471329d131d9cb0473946256a7379624f54528ae53c88739c1ec46cad47131474fcae234daa744c444584322d3a1ed36116a72bb4b0ee4dd974914e26d83398785b1ec48ce6892568b0e626a514b7272c2a4d1cf645a7452458c768ea36793714ea290b9b9cc29c42e3ac19c879a287995a767b07708987a9cf642d3629d0b39d2d1e0a745c444e63a28c4ae3a7b93b053e23b292462d319b7d3429a9aacc4433ca74391d3b88d27d16272949631d1f4f6475375d0e73b91611e59154b128e29e73613ddae7e71)
(br 83
(k 8 5 12 0x95a4f4718b2328e3164646583570992053a1031d62d349593b93a471111d5884fa3b390fa4d87348d3f115e8256818ea658a1824ad324747940d353a6f1162c5ca2c69a88b9c4e962314ca4748eac41b522c523a4ace70f68fa6a74de0f65f119a6b14b910a16c7b28d3a2e4c5459c46286d19c5ca2e72910da43ca6cfd1d1226d339cab106722d731146d7419f29a388d07911ac536a3d23046ac67a8ca466f93839d233b1279c9941831d9ca261e48c18a3c8db519188d2a29d0510f281a8b167a30f274f491824d225336dfe334d2c246442d9e960e31d73ce67f6b)
(k 8 5 12 0x474b912251b142764ae6f4d5f895a6f4d37a744d8af9c5829d844d22c50e289b044fae6560fe85c666e314b949a342458a888c11229d0ce458a6d44c18e86348b14de0db3927e772732b0c5488fb6127288a24858cba59c51a28c4092348b1457cff1307da694db79234e617375f80e79db1522711225e9f42168f14660d2e7224c85a3c37ca458a274b28e91a4ecbb09944d4e22449f923616288d47582770c6d2c37c9ea22726f60a2448c28d22c5a4afed699)))
(br 115
(k 8 5 12 0xb312228d02891122467e7b13795870975134d12227a8144848cfcf620c44b844de5691a6b14a48b12447d535662ec909c244cba8b07345a75121769322c9394b8d8e21bc24d167129656e362ee4f59a8829637cf516c570a244fcbf9caced6991161c53a1b511093a8c749bc6d4d4492b172aecdc95a960de9d4ae9b0f59859e7688ca4525c31d0b18c859ac6722e6232b2c20be7b9c9123863a126172713dce48ea9b7f8c81628da6c649ece6576b9fa9c164a2888770eed33885d8634d9f4538a76989929d164dc441023b1367d0a76b3883b9c6227b9f845959539473908b28c1765fadd667238d845256d288be538a7aec8434e56518514d88b2b69b208a314e9b3ec4512b5)
(k 8 5 13 0x13e912644ecb14c92b256990a33d85d1f5164f89f3ca9e9a9d11e23ed3245660de71679722fc9f1062b94720ce28d6091f1c2b311ac102b9c2c132cca1171f38dad322e458d34a6a2237939122b12e676b313f4090f22c3e9ec204fb2b388654ad62cf0839d84d9ec419ff3b3388349b04a6932264e20decf4097227aa389f9da15820e72b194679b5637910e07338c75662359e2043e9c4f6272b35c87b1b49c994244ca244db3d0b99ccad622642c8de4a5629111d9e91d9c85b1666f13f2ea0e328560dad4e29a519ec2fe3a23b6f136bf8da5219ebf9cac428d02c10a79c87b11acfb091928c9ba7c469e6227d11d9496d23a33d964c8cf51dbc761dd6d1464e6576b28847cf7610add1623232c245845cad4e47546cf3e9c56ae5)))
(br 140
(br 117
(br 78
(k 8 5 12 0x48c5ac9c9191f3703db3c9aa9c9ec8c4684794eff3b8b84896b3b16f5ab2c27c37dbe76a79389f0b593dbcb7d2418a81b0a7a28c47a2c9fb7a9e7e1743f90248d4f0913d36a4411aa72449a7122e1968b1cea752b14959924898a7d9bd3413e38941519fcfa13645c2c8590b36872c2d168f2162e612538b9a09fe6e0b18ea532b26a9e92944d6a11e27c40a24ff6f8487d27c2aa29e6a7fb7c26ee7b05b29d6a22cb0a8aa79adae7e10ab933c9d99eb511e58459a16e627c51cde76a793d0c678cf3390b42937304de1633d0b9a1b9c4f473a3d2626a6d85cde12043a8e7ecf07336c2d6a11ecb14967a044d8cf1ce8f19e673d837b3ce66d0ba5c92339a7d4e33c4723a5cafc3893d44d82e714e498b985cdd1757)
(br 92
(k 7 5 12 0x81729655ac27cb1073b94fe85b7858cdecb5fa1a235d03eabe7f14ee71127922d4a1420e6a7409758a2047914ee714e1fcf629dce14f3724f43a0b950b3d21252847a4d4e57449a9d8a0fe9322ec522ea53b8175223ca4c50e12734f8470ff3714e14e813fb15168d)
(br 155
(k 8 5 11 0x284c5294305ce5a94d0c137ac49cb9d4a2454d1269d8a5a6d046294152b9cbb3d0a1093afcf423e174d8488ba8473a9ce54891716a8bcfc5098a7f08b85a3d4a6d0b5459caa88bf8595f39cb19e9650e7504b13f86d0fe635dd7ca0c2e861e45395d0b29448b169a7d0fa5387184844c25822454a28c519756a24cb50a54792717628c1091a08bb42d1e5909dd84e26094a577289314224d4f1722e45d4219a94534fe1435fc2d3623cafcf450d352709368c11f4196a5329b437891276a73f89b5fb15168d)
(k 8 5 12 0x84a84c52163169a13e27d42b5314ba6d14e27c4fa056a29c79589f429c0b7277295d6a62a128d14628c733e89f29c8b15f898a6cfd4e0de9f65c7422e267d0fe256ab9bd168f528a4dbd0b4f45b53d50974728b6284a75d8e527e2ec930951895a7b3f459f41ed969d93514ebb2fd3d9f8bb4f45f87d2d87938b964e8f2ce9aa4633c23cbaa7939cd6a44c3fafc3f93ecb13627aa714e27dcb275a87727f135295c849093963a5293932d6244c3da9c3ca243d90b4d9c56a8f13e26e4e17e7158881196e5509cd1b45282506ae1f49d836a3d3ba1a9ca19112ba717287160ad64e2928b2921362c4a1679f4a1c74e2b51422d4e21615adae860b53e88d2d4db5d88a9e7f29))))
(br 115
(br 83
(br 159
(k 8 5 12 0x9b9842263a791167e87fce63a6509f41891598654597450e3a536562ec8bb5b14062cdd033d4585ca7a893caf495879448b59fc792d9099b8314f2ffa68a322d0938a342ecf226cbb4889caecfe0f6b95184da9448acc38af4b61847b1749b8f6c507fa0672584e2bd459f4498f63885ca4cfa16f729f4509728dba85e9fc9f418b350c5be7695ae4a1a56ff8ea144dcfaa18ff4a6561136d29a419c4a685e9c52b458830a68b44bfed611335849b42e93e519360a2dced73d14a8d458144ba50cb69f17cf69d)
(k 7 5 11 0x1471439ac2452915319773718a505fa20cfd1165d52a9b3b27617a3d8e51ee131b09d294da5854d50430a833745ceede8f106a19450c54589d3fcdc88d5e5626c2d91622d020b6b34e81f51737a0dbe769f28a3068231462a369a2e6bb9b84285d91715a48bb27a46a2e9a1e45857a8b3fd9c4d69a3f4b3d35076f9d93b1fe86ff))
(br 132
(k 7 5 10 0x1ecb327a10a7d27e7f1b23642d66b928608f42a4260a0e36124911419ba14418670ce39a0d0a894daf44f8fe5351ba38b11fe5cb06860ff1b2e2899f91b1468d976c106d8dd364e12644cd4b196fa3c5458d345e94d8590b49b066e8d11642d364dc1c4e642d7f4359849ae444c6c44a6c4d8a38d9f413e44c6e6e8b9f93527f1b0939bc2c6f08d146899ba2d829d)
(k 8 5 12 0x44c9487fb84b34e8ff528ff14760a76272b095bfd4a257394e82057aff4a5073f216369121233f13ab32257a13946a458a48485a4485a054a0834694691216a560cdc55d1e4e8a527459cdc18285509272cf3b157b9c6c9dcdd4a83b7842d0aa123a9d17a23a894ea6d7e2f40ee9160a743fe261fb399ba944dd1d2765d26efd52852c6c296373d5e81dd22bf123370ce5fc4d3a8945845cdc8dadf4722226ebf9c85c93a9f3daeeb309ecddca5893d0819bbf54a2264f66f1b5ec541dc591422c9ed4a4f459afc24567374ed3446c8acdcb68279ed0ab97293711620d0a394fe225776f12b5ca37475285ca7c5fa6d7a1ec949551dda6fd2eb37070a14f6b94ecfcfb41)))
(br 114
(br 92
(k 8 5 12 0x2f48dce49ec547087f4191f16d70a14a3ce5a6a523e13e752f6c22450a0ba852c29f2ef1fa18510a2a19cacc4750a0eab348cfa1d426eb3859f485966914f89ea14a0926476564acf67d137a38859ec6d462849f8851c4f2b3237234ec2424c83608a54eca1a734b24647c9fa3f43a5d7c9d93e47a0cf63061648d97171153045ecfc9f8d8b32731d173a1cac4fc6c127b0ce494a971d9f8a594b8eace3f6b1c24e6824dd3f4fcecb624e2769f9f88528e3e5b12647849a7e7e45c9f8fd2c47a3e19d1f27c8e49c3f91e23dc24fcfc429471f2da8447a0cf6a714610a830e29f5e8714e47b3e8474e34357c6589cd06bf37196275c31f598aba7c8fa15820fb1f10a658fd4f9e48f8c17e8678ba0d4a8b)
(br 80
(k 8 5 12 0x27e7efd234584fd9f83ead44fb2e460835d87b519f43f9468d6783f8ef1d10b3fa34a8951389fb3f4787d48ce7451369189b282b348e922d429cf61ed6a710f649a921ecb353ce59e11a23ccb6111e23c9671081a2ce4424feb322f2365a742950a28f2b7e8cf196a5182fd468b34e93d0e60e6a30e6b32f9076d3e9270e693d053d2822468565a7427eda8d848bbcfccf2469d13e60cf56a5ac5a961b5cfc60945246d74114a4e8a3468fa1bc3891b09a493923465a7cdb4713e2d67f3b53c6cab852c6d824fd3a07fa294eb3272a57e93d1fab313d8aaecfa2467d1669d8587e9021cc818fafc1f6823f6c23f4e6b3246369fa0da413fb2d3e14184c54c12122ee46246bb528bb60d1c608c151a451b37)
(br 62
(k 8 5 12 0x8b10a10b1f2fd06911c450d118b89bd048d917113c846d676d0f23f85995c469cd36585173748a7c2cd061169f888454e622d1e85388889b48f88367a2d02a705ea6d3e27c4da1c4d9c4f62347b2229f15d88a6e46444810819591d949c4a08e640a8d9eb5222176a497c5da0e8222c918b1c6c8b4fc44a0b84ae13efd4445389f7089b13eb195e831b1a68f308bb07ec750ea708d504b68311647d773740a944885b10a48acc384912dcfd4e23f231478e88f0ae4f3dcfce213e9326c9b85138acc24537235f8910817ea9c1bcf622e168e9c59e9d)
(k 8 5 10 0x4749b89128e2e8d1298e87b14ecf0a367c251d46ad46091d2fd6a48c49a3e2e4a44190c8ead5360b3116cf41d1454686a2c754ebd08f1669f7091b26c699ec5162e3796b2308b4886f15fa28791bede7b70b3c9a3848dafe65c240df1f3d8e11453e4ee7e0de7b21248a359ea7aaa744688d3868245d460f685538811668b0cf2368a2149ca063aa75e83db2c59a9c67822d9ecb8b85127628b841965f4693970c754e710a767a453a65))))
(br 78
(k 7 5 12 0xc133c95955538a7518711f53d112227393eb3eca7b0cf958713246999717226b53d83d9f4c11261356a715889b256cb16f24e564d8cf65d7c4491b60a7ed3a09dc5aa822d493276d3608a714e8909313cbe7d0a73c96a71a68a72372b2728dcf67e9f19633c9da4e8629aa10f29b27a0f271a6b2e122267d23e9b5a9b44493f28d4e8984f9c56a4ec50d729ecd48b94ba0c7da68b)
(k 8 5 11 0x13f3929ca6a3e27d068b0a734c3b94d9ed05165d0a127e2e6d14e4e47758841a2c4e53b8bb4d3e46cae877a6c845d8cf4193d69966827d1820fa91126a304199c793054e811422862e6d3d86093f8b9b428d067d4fb1442a564584188b53d0eeea088b26c4db14b7aca4ed37a1d34da204204ba2869b36a867a33c4de829cd744593633c77a093f2044d89b2b9c4438a128d028305745a9cf64fc4de7ec527250e76d34fd342c67227cb1368a71169f40cf4fab5)))))
(br 143
(br 114
(br 92
(k 8 5 12 0x28f6152cf64f4739589d0c18ecf4609ced651d6b08523a795986369cae92a7058cf6920e2b39489f11d2c27d51c54488bd274949d44ea7ab13993d4face864753d27c91a75970903e9ed3a2749f07b176d6a70489eeda2f36b20e7a7d13a274754f87b2963ddad4e27c4f9e448974fb435989d13d4287759d0c4ec5c4283dc743d974175669d32a9cb59062fd3f17e83b6828cf49596ba5acc40a9420cca7ba19f5464f4215667d03ea167aa527c58452a14fa9d65d049e93d1cce153850636bf4f89d282cb03ad053ae15981073d65d0495895a1682e152852d745f8a59ed05828b)
(k 8 5 12 0x7fd443fcbdad7613e66aa7081b085dd851a584991449d2368b0916124f439b895a953f26e19e27e7f7510ea58da16da10a81106106a340dec9f10ecb13e4889b5f996734683dacc850cb3850b4d4ed044ca1251cfa7e84d89f3ed046793ea6c251a28c4dc2ca0ac7471fa5adacae4dc428f93ca6ca2cac918b3a2a36bf39891caca099ebf26c9b923958674daedfe1dc8509199e56a32123f4de8d83e9d4a0c6d461b484c8d36bf14525709aa81d656b33eb2d3b4926e0be53cac7b4e9631222c47b39dae3616b3f0ff3f69252d4f2b28a5a9827b212588abc24b514984a74419327da0c6d4648d5f1634914148e6ec14d941109b181edc283b5c6c7e8b1115419eec2ff1f21b56a4de46815d8afc245b6ba849fc59aaf410fe9f2474514716621d9e7da0c6c21487679092d7414769a91a75973d))
(k 7 5 13 0x7f4fcdc34d755cd04a4877a096a62d34369365049f22d721b49f26d8a9d08ba0808345c6cb341a69322126d22e9f628a0aecc55a88b1b4992124253e14349a0d353b3d27a26d17628a7284a4a6a44e7a4db153af91174f9f222c7b1f36b037a2d3e3e437d24f7174e8f909d9e84f4f659a76d6a709d2ed123b9512767b17508adcd4458d395d249ea6a8edac4749fa4c5d72fd))
(br 137
(br 115
(k 7 5 12 0x2722cc7b0fa5abae4e9d2224e5d61fc49afd17372a22228b95bfc1324ea6e8b5fc6c47509468a74e85aca446849cddd68f9e943027686eb1578ac6cfea30de84acc4ea4d7ea11393f94e11eb53d8eb1d6a749888a3c1829d9cc3c4dcde24c60a6f391831b4eafd16c51d624d6607b28cee592054a1e47f5e91113a24c9d75a3c4ddd6bf8483f9ecab839d5e5250c6097b573dc3d4eb9)
(br 117
(k 8 5 12 0x11ab508d6090a9d13940a2345093aba8e8bcdc51eda1f6524fe3a33c3da3d4a1fc94b3c2fe53434e92b1f33723a8f0851ce8a0e6879492928e1fc9384cdcda8d2868e86f253093b87b474da9daa88523c65967291179ccdc4788f3689ca536340ad41ce3a4a484a2f3736a348e8f93682f87f598db616586d0a7b8ca6869d9ea849e96ba593d5955f938459be8e4e42fe8645e72f9039a849622f3949a366ec50ee30458a22167412ea944a6863ba767a09d67ca4afc457a07f588f662cf40a2b13f849e87413ba7542212519169d5f8488f6a72121179ca4e6f3d212274ae7703f9ed4ebd1373f832d7e1e2732b1833d62a2d1ab9)
(k 7 5 10 0x37d05370679be9245c67d26829d13a8da3a1de82a11a60f25093b613d867acd4e4fc3c9ec20e931d45ae449d2b256a14e89cb1427ac53fb2e6ef91962744eae51632c50e7a6d5893d142458c55acd6365246d0a73d9629322c62d945a961a5a6e4444e962b59fcf656ff)))
(br 92
(br 69
(k 7 5 11 0x2149fa3a3cbf45054a2967a14e7f0e29f43c14f0f1cc84a7cf7115e84fa757e27c91141658a79cc3c4fa7e29e1f1126e87b151aeb15d5994a1c2a547941878ff21e474ff43dc2a714170a94f22757ee5)
(br 83
(k 8 5 11 0x28c6987b4289f4ebf4468e64fda64743d87b88cfc498f70f59b9c23a5d3f88aa3c3f54a2825d59c3c23a5d4e83898d1f3f698ff05d2d8ff3f518c10c122a85479fe52459bf61e5b498284fe4787f73cfc6086097526ff02f4285d39d670f3db94aba7e1cb411cb5d0fe42cf4bd0f639a761e304a4a144298a5d06721ee5a49f42ea75424444ee8688cf427cb64fccf394f60732250a7b88af4f23149f17a8509d28222622795e9ed1aeb)
(k 7 5 11 0x3ca1442a749ca7c295a62729d2233f12621427a74f70f59b9ca38a12fd0a9c89d11e3f87b9d99f430b39fce61e27cbd1466727a5e9e622eb0922749346e96142eb0ba70942b3b090b9c8a1142eb142b31c22cccb1e542a542b945083f889889e57a0f3432af234e81eebf430934fc451a0933e891bfd0a24c40a157ea31622466593f59a163a144813ea84758eb65a4627eb33ad233c8eb5fa75cb09)))
(br 98
(br 117
(k 7 5 12 0x13b27a9d4dca18c19ddbc9480df5f90cdcce4dd8248437d2490b2cbd0e65f8de814e92118239ccb9cca47393f21e8d3899761242485ce4551b37459371434e9fc609bc157b0b9d1649d3b0f14294894c8e733f53d748e8e79b808f2ea9d027d1cf5db08ad94ee72bb379c91d23b4314e29c9d388c15263b5d94ad49e8c114e5bca74ed1e862fc29cde9d23eaf09)
(k 8 5 11 0x9b224498a4a749ea84da1375b5a9214454e7b14d909424dc3693f3ea6d6a9f0b629e9a425153e865cf4da424849c491a1ea7045a9e876f4e84da7448eaf099bbe460a92b0824693154866e4a452d2430643372c24986fa4dad322fc8acdc3c8793696c4c91b06f9b8e13c9b536bb27e6089988a52132810f6e1a490b1478dde49908d43ec224277a4a74e23044f6b3111213ed766e8b5a89b1216088b4f420517119bde42758255c60cee530f0fe4d47b26d4a21e88a4d82ff2c21b4b23d83c96d361b4469849b961b5d64528f62049bd74c67d4589113e8b49cfd4ee7))
(br 80
(br 158
(br 132
(k 6 5 9 0x1f25d19eb528eaf9470cb4ed5e3aeb0eb409f24fd3a3e4da29c5ed9e7fc6c759cc9bb2d0a3e47c9b532e5)
(k 8 5 12 0x428aa3c9434e9ce32c52bf4295fa8572c3c7e8bb738bf19e52a15cb1b0e51969bd3432dcafd8789b8c133e8ee517ee78d9bc7c87f126c111b4a494a37494dcda236fd40aedce24c70aba5769248e6ebb21e48cfe36b2dca990da2eeb61ed3791826e7e50cf256c2f877b5cfe36bb738474f25d1ce6d26e732469f83daec87b2cf281246478f63b8cb535029d7588f0de28ccb40a7423a8fa48bb2c5590ff239c9b440a727d139058c6e726d1418e97eb611d47b3e9251561659edcab51f27f8bb2d67e3e51d4e94343c3687b52b0448ebb3f2765364633d3f8ea75d63fca6c6c2c8c63fcf73f09d13b298789d9fb05ce39cb10e7acce460ad649d9e52dff4110239d0a39cfa39c9c93fb0dacdb15073a06b232e9233c9dc9c7fd2e830f28a33cb5cfcffa48a38c167c6cffa0c75caa7))
(br 164
(k 8 5 13 0x1098ea7446e9a29d3aff19e1551e0fa7b1093d9dc3ea8c4569a5363a8f14e735a90f16136b3c90a76a3884d7d2951e3b432429bd353aeb0379dd3a0e69b5a91d15f159a6cfd6a771360f73f53a3576e710b4e66e32c454be73468599d76f1c21d4facb273234e8ff4548788d47b2c0eb6128e9fa168219e1cd630928e9fd051b1bb689927e13d1e7fa9c4dc234b167c6cff53885a3c479348dce56a6d0acc6d6a3fd0f53a769a17e8527f4517e22b3f7393f33e8f1b29a2ed43b7bfe3ae511b7fa7e1dc7fa16e5878771f22cd1b1676d288ff52b950a3e48dcdcbf57c23dca5dc3cde1768d11b51b847fa36e54c93f39c7f8ffa093f3fe3a87b954efd)
(k 8 5 12 0x1fb1d0a57295b42d7f371ca3953a57cf2cb05994b1b72890bfc70c76b6484e52ee6e3ac3e4cf2bb94318574f9e596851fa0b3a3b963643c7e9cf1dad8f93ac859cab311ba3b0446dcabb9b91d1663cbac2cccfa393787b95966f1761b5ca2169b2ec8da8d1a3fc7f8b38dd05fa1ca8d1c20e6c172bf423485b9cafb96721670f216afce5fb5d9b83cbac36887d048daeb95969913f28dc22ec59a143d87b479ce6d11e73c754a1b4e7468ae91a7e873add042cca507b51a3460966fda0c6cb091a46e73157291d2cce708d36bac2cccba083d9974187b953aa709bca4a3d0c59921147a1c74da9d7584c8a340813f2bc6d0b41b69f4a094e1b4a3b3d158da345395f65a75cb09)))
(k 7 5 11 0x5254e9f28f41282ff246f914e4246d6592369852682fd37a7413f538a35ad868a20460a77570b591ce66e1835727620597434ebacac9115a96926c99a0870cfe9226c535164d84298d32bb08152d25fe2f47fa943da747f87b4ead449a64be3acc12b255ec7115742fe37419b91122b371825653b0f26e46d1d4ecfc4096a5ebfd4ee7)))))))))))
(br 90
(br 116
(br 136
(br 134
(k 8 5 13 0xbf17a7d08d1f469538831d67d4f9231ff3317f3b4de0456e4614ebd99d146589f2f4fa24673cf41a54e4f90c3bd4e1ed3e6fc0e1c1fe7655545267078c92713e4d8bfabced3304dafe67459184ad969928c9f9bb942fc39d5d5d4688929a5694eab93baea351e2b72748d3ed31454851283a6e20f1999890a6644e5644e6e89266267199dc1c8e4f483cecf68b08d10e479b4b623c4f9fe5611243a641f4da58a3d760fe8d0299b51aa72561fc3f9de469965858a1c3b92773a249aafd462ba1f63244b4c1b51a4cb2c4486d58aed064a45fa527793314e698c90d3507d29cae4a5ce13e411ce5521a6a474584311a3697e16333a28469e4fb190ef3692b449255fb9c1e69a14f4d4494d163455650e494a2cccef234d87d0fa6908d8087521cd24968a790b0a4a5667b23beac44ad1648c9b5ea24f73f)
(br 94
(k 8 5 11 0x610c294d643ca941528f5d916a0cc41e68229452cae522865d9e44f89b469c6635d0ea1b5320e68326236a3c5f94e4d3c88f2568b26c4cd521768f379373138d344c883a6483a3d761433e984758eb999c53620f194584794e329e43e9c4f74508d72a7e44c05798995320debb22e8b44a3e821b46507b5d88990b1fd076345a24858f611ea926c8ba2e62718c836a3c479130b13242d135290b44a2e6f3509939842cda1c4f68f5d8a50a952a128f0a5a083ca9632132655f90c29cf7134587b4245049f14a42e530f4c90d3725)
(br 114
(k 7 5 10 0x26c212714c9ccff1321a70938a3c27ca3a6dd67f87f9e54a7d0921465389dca6bb311325f94f09aa87320e2a6568f0a54a656cb2122f95b75afc1ec9e14b191063bcc6527fd749a1ec32e57293ea344d92310b47aed320e68b20e3d9314d53739b4d1aad)
(k 8 5 12 0x133569d47393e4c4ef569622a46d468ad48533a2a3c41891cfc194f2a5658adcfc46b4d3e2be2bf0f4d9f4ad4588b23c5284ad1f4d2b452d76b62b54ed336ca45191e22e8f07d479314193b8bb4d5242420ce64ec41c2d1ed34f8b111ead13e4253b47cac23d5b0b11ebb14a4690b47b2cda27aa542426a69117529b67a2a447b9c9f5690c3e8a927d5a4689f234369f4d36145cdc504695285054a65548a505d9ed628f28a23cf652c8452962a93e92b1164189932ce73d14e4c88b4d8a50a59ea9da729073a6e624267a4ac8493671a684f936793a90b27ad32164f5a6a952a3cdb25))))
(br 127
(br 134
(k 7 5 12 0x28a84873c24bf4483e8754ec8e521f49d0695851607d1a5174b99820ea73384d348489d4dc8d7b210a99a887265764d45dca4f626a176872189eb2cef594a4136bb949099a9b4213351dd967b91ac4448733e9090f28f89e226fe69034d4d4e7d4583b9f5355883e8e29b13e0fa8b519361f43ea8c9b25ca44ce123bca344cd51ac1)
(k 8 5 13 0x4fc4cc24398899092307344b0420d132184a6c5394a38838ca5822648ba2444b06122fcc1232a68179b67a26c548579ea0ccaa5113288a5aa863265173693120d1332a26428b026e974d11b4198898a2e2e107310ad5dcde46e504793626e59a0b054a091b2cef415889d39431943289ca60834a748d0fe3b95c2ea0e82a507f3953a3951a464ae39506b1036b2d3a14d506b71714b5063f0b45a6662083459f42c87765a7448d5a32d3a999087b0fa08f4e9dd62a513a22c3f916cb4687713f3bac54b8524614b410999194b0b5db944e87d2754b210536174b4592128445a16995d9b652f5))
(br 115
(k 8 5 12 0x9088984a6c0ff5f8993d4cc80a275f17629cbb31cde428b13d2c4256d346d851e22c3e91eb111e1127328d1a2433d23517359b8609f46989b1368b3b851a2e667513e4d89b1f5162c2d315a4d9dc2b8d28b9a81c6629b14ed336a3653150b19e8b13b9461592ee526d2fd3213a770b65647b36a9452a651e28c1f5829d12b8590b39890a1279538a717e714eaf45067a1dc0ef413a9a53a4ac4867a22b3d9b9451ea503aafe6229b212570b15387d054a9945845af43686d1c5095ea3c1d5164797a21e6d3bca45883d9c57a9d4dc944fd2526e26e7b231122133f09b84c8d1b358096f42c44aec5257e4cca4458714d88b4251283853a6e46bd9083ec9416d094daec368a746b4d630d)
(br 133
(br 148
(br 65
(k 6 5 8 0x58a7d0d14223d3e7b0de22d7e1f447cc4455a6b14f875509b49390d349158c94215c4696d36c117a1e49b6083ea7d423046d182bd328458da5886d50c6458bd51ea5)
(k 8 5 14 0x1426d27cbd1251cb0f8c97a7b0a54785251a4cab4a1182528609ce6e8f4f84cab4184fea12629d90d4c64e3945b0739894b5d9ba3cda49c6d24e21f2321f153992743d1f3dd241554214287588479b533253bb4c2b4874c898b4c95a2b0f1ea5e8f52b4a136cdd1ebb14a294fa14a265a76f0a4c953a495330f3bb2c2fe4632d233b8cb29236c54438989b498af498cccacd5d1e55cbb3bc961e0fa65c6486d2c65d04438ef258fa6c0fa3ad322b4eb2949b41099478bf3d4da26d1a4555b312889d4542f53a06da6bd5322f48f27c9b9371ea6d25a757e4cc46c551f4dcc4e20e286a744e9355e8729b48a8a26552a3c4651e4963e4353a7d2321f6822f52b87a6d828b))
(br 134
(k 6 5 9 0x4fb0455491d1642990833d66e20d2b09b8fd2e724acbb09f60a3e3213ed39a9232960dacb91a743e93a22a834fb4eb2b126a27c9b054d2c3f8792ba0e9a8917f2390847d3441a7ca692147a6d82bd)
(br 78
(k 7 5 10 0x294919d648e8b092831914923499a086991665d06325748d2922643ba1eba4dd49137266ba6daca941659624e8f4fac662f50bf4ace243dd632c9b48c2fd0f4d136c101de1e8fa4895aa759369ed622c44fa577b28222d3258a3c1ee1e2d9dc21ea63bd0f3ba6d4a4241c5d6bf1de43c87528989c51ea2a6d7b25)
(k 8 5 13 0x4d93e7d1d656a6420d3e22532394929df554daf45e872b2c264dad343834d62989b4bd265061743062e4ac44cd57aa513580892af4ad98a65163d41b5424fac44593ebd29a4255a20c54a24ad4697b551254c89f5e9e4e73717e84893cc64250441d1e324043ae8251e6b197280b1bfd762e0bfa6d9e4f317a931132284c1aca941b48ba2d4a7d060a2cfa2628cb4c99887a6ca2c1368bf1eaa524252e626d4c8609cd634d2822958206d52c3d365faf64a34c7acc5192fc9990652bbc485a6425627d292ad07b9292524f5b9091949c93c9662bda2872845bd532eb08b464eaa5182116c1182d3529f44588984ab4848c18c9191d7097a8a98aa3484884c9c5fc966234c8cb04265eb311824ae4b595285762b3111952b066a6d0999892b14a5d45af66e8f))))
(k 7 5 10 0x24a9d13e731829881be83339e875d049bcc61211ec11073113714e4960d0632287319493d0a6cf54b210a78cb04574862daa5465065f9bcac9315fc7e4a112a51cc264cb290e23a899368893d961a0a3e6a8b)))))
(br 122
(br 88
(br 65
(k 8 5 14 0xc123c3e946465771b1364391b27a46cfac17084967e65a042ed464cc359f2313e23c51a059e24a5b30423c7367d34fa11e40b3d1a23c16d46810ba608bb8db867b170cf4544654b6d468cf07b8dd661a2a426c1dd363b8690219e714796c1651e7f07d6099e73a6c2c466463be6222f31a19ca2628d0a5908bb4fe473d8dbfc266922044ca86ff085a4c34862040b28d67c34ff728a30e61f5470d608bf3fd3f050cf642384859dc52aa66223cbf4fe934b8dc743d886d84a57f87f0b650aec1854681678a913e295524096c4c9fc861747b2949da8a8590ba6c647f8bfa689fbfe7b238d816d1b0d2169f14650a061205b46a945288151b3dcb29)
(br 61
(k 7 5 11 0x46a3ca119e3fe4626e1e710714789b4696446d42632161349d218a5107348e29d0cf1c5214e96d9621d1b11ea15d88547cff519dc1c51e42525215929f14e6484eca44a64a5b6788f29293a56948ca71252a77587f234a51fe8b93f4a59e3fccf3ea759681)
(br 77
(k 7 5 9 0x4fc2c3fc4cc2cca770ffb28993fe1a0f4859c29d8e9c432860994d21d71d3888eb84c63fd1d434608c134a74ee870de14a38c2dca0ff2896c859ccee8d1827f9258590b29b47378a3c8c535828db84c646c85a3c83886d36464add6929cd3e0b70d5841ce460e74985c948e88dc8dc2282ef7fb04ee7d)
(k 8 5 12 0x2842fce29f24e24e9bb06168f29c4084ea4b2b3f81a5250699fbad0ecf23ac15384dd3f7fa1c4a45b123759cd02cf3ea8c246774283ba8c3f8513ba34518ff54a1cfa21e7710f2425d3bc74991d687842e37159baa51ebb07fcfc91aba714c891a52cf1470fa1f4b7231292d925b7cfd9e774e8424e6771574fca19cc2528ecfe4a5b3ba74409250ff2dc6c23acf2da74eea5438379028d538a70a5aa63a52e37150a38819bc6d4b0b0b224a27f254e96c6f3b85b408294b73f0959299f96cee9d8c805d92894c954b3f3b8cc73a5b3d1ecb))))
(br 81
(br 112
(k 8 5 12 0x3fedf1b060a0677190a1428539067b40c545087b2963fb3d0329048e369b4c88b20420d02592ecf427c7f3d8a10f6819489f9fc4f60277c8e371d23a475de1fccf3984db048b45445c8495a6e4ad375bc9bca4b246d534d09b5d99e54a2a46e433d7f83fd16a7129458833db3d027d07f1027b918a0ca45381a59f293ed948d894a06462db08872423e8b29a43fc74e28b08ea9cfa175210fa45ce32967a06961c42b9a5369d)
(br 127
(k 8 5 12 0x11f23647d8246eef31040c6582174c198a9433d1646d4d408175034d6090d045a0d9e44a0486b067247c5914da9c3422e1a8d98b249f82051f4ca8450d153891953838d5e3ec19c8ef04ec8e7b39908bf27ea188b4197f1904d977390a953c6ea6abc8c2663e23e8b50d0610ea953d2e631d26e30453a743ec85152962fdca4758229c679ed3b1f9c85d3bce528413532448a53eb047794e0ba8b112c18c88b8aa069a044b06ba285ca5f08b117158fbbc45cde8741246234a90c453a431b3094214b8ea1c8e93a9913172a344e9923951a7b045e968db08bf28690872d36c34b45b3ce22dacf29c45c550329)
(k 8 5 12 0x3ac4187b2ea2c4fa3ec127e4ed4927f3160c343ad02466621fd1f14e8145ca43f8c59f93fa5c6c409590feaca0d3e20440c344deb2c18f87121453a040e2a723e8340a348dc7409f3dca4e260c367f2310a29d020a72ea2c409172946e3a1127314e44a051b170a52c8990e28d728469424fd0d4196c4fd092994113b2739bad02264584469668214a584d34145a740fa41d4d4a039a0e8a8d6488310641e8a8d14a9da0a062e07b9fd2c3f9643e8ca2fc3894f4b2ea2c256abb94c9bdc363a52d4d11945c1f4f65946d84529320a7a5a7452d3a296b4a34b76138a2c1954e16d06264468fa8b13f3e847418424f6939c5d75f1423ea821f4ca5bb094d08ba6c649589dd85d72308d1067ba194929c32a0e7a1ec8ad869b4b2ea0652cf)))
(br 95
(k 8 5 12 0x20c4ea2c7fa6c458c10e236a6c92838a3d364f24a41b4e16106388d256d3e1b4479c4838589b20caf317f8468d2274ca8b13620d162b642ff13629a8f2624e59f1f29b2545c2e82990b60e298a345b262838d873265361c44310315458388349c5020e2690929a6971728b434ca2d9e34cad09d388ff4d907431361366d38d3430d0407fd34866d4d90d2b49b91a1b69a71505169910627475b15168185ca494a4e49c36aa49941840c544c91ec103aea69947c3c4e89960c7d1649c47a3e8b0d24c9b5362af1b14347e7242c4ed6e6230412d5b4c90d16237311335d4d9c413e818a8a92642f95e62837f846a741b67e48416cb33f3891a23c869bc419a490a02651214e9574782bb0b21cc5fe714ca2d9f1d)
(br 67
(br 144
(k 7 5 11 0xa90bbab93d8da6c8da534b05d2167a50450c56528104ec8cc1a091b23646e97313044d8cb3f93d5dc8e3a992629b85f6081ecfb410d32a6471d9c84d9539c9234c6971d8da9456865528bb13aa5918a1a744ed4e8b8e865c2429c71a5a2e52cf23620c529ee9615a3fc693ed047f89ca9d4b0f0ff3e867d0e534b46d163fc4c8faa1b4c918993291d47c6d763fc91c6c34869106a73288f38b0536e1)
(br 158
(k 7 5 11 0x36d2c5083ea2cda9d09960c344e880a641fd32e5275965dc8c988a7409432914a47c898ea520fed35091f1372323a87d0c4c94252c23a9921d6d060daa523a9965b4e62264264a28b0d2e507d458226971d65a0682ff14b1321fe962854b9fc76362853f1fcf6475170c115269a5c7c9491d4a6968f9f5163943ea94478fa34aa454836c751e995d9314742466d4c8124da693eaed36e1)
(br 172
(br 142
(k 7 5 12 0x11219ea19289d3063f3923e2067233c50a9245d035392d048789b7f853bfd822948d4e865bfe363fc65a1a9d1fe3fd824e9b438a2c7faa61605b4dc8c27d4c9cd1dde43c4e94b43d52ff69cc4aa8c14e61e69a363048a9836b504a590f318cf47cc5fe13145d2c8fd54d394d0c14253a97312e9310994189938b4c8634c8b20ca90809c4ef4592969a9ca4a1a9b64891a1491d353929236d0d9f3f)
(k 8 5 12 0x10b3fc8b9092961737216a0840a1b0b9cc7c1c337ae91f2174d0ff699018da362a1329d10b9bd361213fa4b2464a061b230e142e6e3848fa16997f85494b0ba683b9171b1c47f8731fed3448ff23ce34d4688d0174ef491826d85a941b4f6e14e91b054b4e46c986cc43494d6487d8b836d343690f4dd1b21e54b4d1e1167d4094911e9908b3ea053aa585c9427438a659e2948b9ca2744eb4cdae13d833e928b08323d4e4d9b46795226c7fb4ce3314684e97445996434ca296992a4e33108340a861729))
(br 148
(k 6 5 11 0x30a6c8e90d3d8a736a2c23e1620dfe536821526d275c220c72c9440d0cca1b4a71fe9188b9faa4e20bea950b4c9f8514587f29d020ee817fb2ca18e627414a4f9fb9481658529f49f8692da9d16cf)
(k 8 5 13 0x7311f98bfc106ff69860c9434e4b3147c2c609020dac10c185a06320d347c2c418413685185bfe62a513626cf61cd31468a6c6484a362e3050d1529f845a9d020daa760c64534a69531b1171fa9cc5fec90e652525859fe1deeb1969d45c09d92a64e669c2c8f8469163234c5291a45106e598bfcee1322654b0b14a7286914b1f26662ff4587f29ca11161a645c2d4a7d11242c3ec954a9d40d048f8699b836a6e4626c26cda7b5062a46c45c7c47c9945d0426cda54c8e62e110f398ff698ff658ae8eb36cc6aa20c54e4a9d46c0fac145b3cad91f2a4b5d0e7222c3696c858da1fd6f2dd0ca998bfd4a32c1f5828b1165bcdae11a6384ff1b14e52469aa6630d232233672a5439c856ebb4398bfc14a5b6585b418a745a067e14e0f6d398b844c899369021533169c2c658e136b3d1f1d)))))
(br 46
(k 8 5 11 0x65cf4949234ad031d11618d296589d1a6305167d9c89ea8445e971d8da9427e522b456ce6822df4b4ac43d1645e973d8ea64116cb4e8272a51074ca3e968b11e29c1c60e8f14f0f45a763a4243da748122e9c88ec5e868b13a9ec8e52cf2461dc8111d41a64a0907297438e87120cf68f698678cf3894e7b0991324b4792967c7447ca622f07272a7132a541d4c4ecf646d174eea71923a2ba56eb3397f94328650ebb39a9c3c4e89ea953214eff60d0516e1)
(k 8 5 11 0x26d292535722e32e528113b6089d2b69ea3a7d9ca942833748cc1ab92923a94d6672991234c88123a0d323949fc206527b4e97652c4cc342663a3fc448b232c754a11765a874b94a7516cf0990ee9d0ca574e35926e4dc4fd6dfe7d11f0713e52d1f436992b11e8e8a73ecec4a4694e8652ba71ac8adc3d290c177bfcfb392965694b43cfa43c87caca9a2f4b38c1c264e64edde08f878cfa5c74e3434587d295072749d88b2948790f38a3ea65053b24614a9dadce5fe16527cda8f27aa18d27d9bb0536e1))))))
(br 112
(br 142
(k 8 5 13 0x1a648ea634c69a2f5b8dcc4989494c6465b44e89fd0e527d246b7859679239fd9e32a30fab788f28e5621e3e27295a8d496287d106a2c1c4a50653d0c4d94227f393288393f9cd4c45ca4fa8718213b6f4a67e27e9d09da1ca59ea38c8a726d430a73c8a338a7421da62a6a656e36a127e29c94d0cf2c598d2c4d8810ba79538534c145a9c9d12b4c87f3ca8d8a14e8710e81087698a73c89cb4d029d29a27d062eca9aae8b8fe833c9b5420d31914e5d11e699473913626d1b518a743b04fb3d041cf629d3743988bb1767d03eca67e98a9c4ec067a20e3044ec1cfa265764db16420a947ca44e95a54a368b898a10733d93b0151b9c3b88ca7a8f26cda18b3d1425197c2a454a2d1ecfa292307d67a2c9b4e82b4da8b13690aeca303ecf62a22d9e44e7f411469fc8e36ef)
(br 138
(k 8 5 15 0xa18b177a8c409a6a1116508ef51b144d8ef5089f0f29b628a113650d0c3fc8f4d89b90b169a6d1214d93e77847c4e02bd0a3739fe4dcaa81a72189d96733b0a724257b29214faf4a1d744f97a5941fd064da7cda33d41439771ec9f51941141b3cee434d2369f8a39b89bd76824dd1b29a17b397fa369b91bbe320da484f69b146ef1469f090ca5134593e2434d4db9d8a13ea309b9bb9e027d14e9c94d3e8810fa9f628831f41a7431fd066d26a2ec8310ed354d043d8fa2046d3ca7d421376f13f0131428e2248d622f4c1a09f5de1f4a304dce71b0da7b508fa8f11e102a76284ad1f61424fa8b1621f46d3ca6dcf3d)
(br 114
(k 8 5 12 0x4ad9f3513b2313b5519e50c87a693595822c5e0f3d28a0f69b41e7a41c83c8d46c5176ad147112362f48a2a73146c8dc8cf613791d741367b91a754613a4ce0e4c420e628769a6f1713e49e829b8cf2649ba8e771b09b8393f164778f66f27e9b8dc8e7b0114e23c83a2ce241d43aa87d45eda2470726743ae9171f44787d14a6259ea7459749484fc6cb629536c19e8690fa388651f5824f060ccd4e26ce25688dca4fa8b27ed309b919078b826ea707182568a11e48b1ba0883a6cd21f4a29458bce41fe47072924d88f41c6cf73d4389b81c9293db3c9f40d743c81fcae439e4812e860a042d902a52765d3ecf43c8d21ec3a88740a84528753d9391d4d27d67a754719)
(k 7 5 12 0x6922645e4271226ef08b89c041de9d458854d873a2cba11e77ab4405ce8b8981c4ee77a754626c27c899b63331137230791369d1468893589cfc518f228c7953d363229e467b023d169d608a348e22ef1162b47d89b9e7ac5))))
(br 114
(br 88
(k 8 5 12 0x7323d072fc859366d1369d13e4dc446791e23e565f843e524ec2d371d10b26e4a98867d3467a9b31137254e93149d250cf26636ff26aa6c5e7a3bd2b12395c9491a5613d3dc5c52a1e62ff13a958ff23d762467f27a31a1d4627aff41b3e3aa10839889b09b98c8dce12b478eb4dce61628c4dc2c1072367cc44ee97398e83da0c9d0e639e628f1493fd7e9b948ff216eb47423c997393f27e92d654591860ce5459bc4426c87b084d964d219f258eca4444f2228833fd2913654c44ea2747fa6c92c3d4b8ecc4ca212a313e4dd476f2a42366295a9c879074ace65da3c4ddd63fc36b9d2398852e3b494a45be52ff60a6ce30d)
(br 81
(br 136
(k 7 5 10 0xfe731368c994c50bf129aea6d013885105f3aa649ba324d9a45f907476127162a347387139c7b1e8e716838cfcbf11d4c8c546b047f9ed370d20e3bc9b809230469cd37191021cc73a04eb25ae82ecbf40c95198e8739d42da341c4691828b4cd1a1ecea9b8684dc0446c366e7d)
(k 8 5 11 0x9931462a7a252c5959ec4a51b310993058a1df4d11a1c4833ad2c6093aa198c741ed020712f8ef91c766211a4ce731d2969b94f2960c34132a18da1a4d4265422948d80d0429d254e8810e250a766b198b87fa3438932a10ef40480a36827d10d469352722ecfc8685d9f89fc04aebb40a0e4601ed3b6138c94b0875d4e470d07d53a4a2943ea1d822aaaea1a8d38c66520ea2ea4a65053a2c9ea32873eb04929298c92951c469072325222d0792d2e62712462333f439064ca863acf24a26480a3475a524051abf8483ac75c950298ca61a4c41773b929827d0bf4a5821748d989c43bd3113b253a87f4ca863ae7))
(br 95
(k 8 5 13 0x20240ccc4748e9d6668f1254e84ec764ecf0ad47899c1c9ac9d3f1111d38a3e17a2b51b317f84191ea905bada7e22d3040666c518262a0cad10288911759f4b09093fc4057b170a25e9d71118b1d99898bfe3e714f84cd1f1911f0121a8eb9cb792b08725ad90f99c441c63a2c2958875b20e406af3388bac47692474889f64a08abd44492894d2c94976631d38823e82bd2351180b3d5212532cc467a04808ff3accf9a8cf19e98c265211ea4cc63a714ea2c4741d51e63ad83a9415e9f41b4e68d2b850a1a21d0638cc44351ac17f826ccc8684ce030d759d45e8712c325759827d20215ce25648c9f414d16c560a36229b)
(br 67
(k 8 5 13 0x9942c7d0ff4d467a632938ab44ca8441846906cb07d459061c4ad65ca59e27434cfa3ac9ca946540d0452a842f5361f54ac185c6485860c2e530d1822749b928cf08b69a044588b53936c18c840c64538694ecc4ca29c53c644592923cff4db041cdd64d88b54cc4e20e71f27232ca567c644d88f2659f251967f94b3150c744c8a72662226c69989110f7612222f5829b2c2586230d3e8a50f607b86c44f29b04ea94ee3047b14a60c2d367d10d102bd11e86a64608f69b88840af49d282998b89b1d686a6616658084ec2c4cc244da4a1824d9d6631d50d6420d4e13a2ec8f4c996022331d0c27b11ea90613da94fa4c4a14344c9430113269262809018dd04988992767d608929f5032908b4e82ea2d821f49950c759e1a6a115a205430907d40c35ff3d)
(k 8 5 12 0x85c945089956d04bd033d334d56881928ad98ca44e93346a4627446dde8d858c133c92c5e520fa7114b0b14e504ca252a738c5c2950629616d35ec6415ad330440a6221271205a6e70991329b60c2e530d10b5090b0e2774c8a12f53e13e815388ca56a714e8d10b509072330b33e8633e568f3d90726225a168309d47850e4a7524b17509eda629452a9c8698a8114929d8a29cfac11192357a4f932714593111f8691f39836a651e29dfec14dc742049ba62c18c89d182bd0a14cc2426683011962029941c8c9890d6084ec3503296790921341246a52f42061329738810daa14c4165030d7f8a713ac51253ed04348c5a68c33118a23c4f90d47d4e8b26cb6c119e505fe18d024ca863b3d)))))
(br 115
(br 134
(br 88
(k 6 5 10 0x8f28c1c4da48c3b9b53e16c8d53b4c3bc8d51aec05b5dc24ee46c772c91e27c7713e16c4f9c69a1de4b230733bc1ceb12b42e9a9289f85a635d9b4fa9b)
(br 81
(k 7 5 11 0x1c481136c904d9c613290773e9115f87f9dd372326217e654c892a044693271948c927e4c677292631128c1c1944e90a775fbac4d8810fa8d5d9ec3b93623a4ca2cfe0653f8ff1de2666347318779d4ef1d03bc6dde1d49fcee3b355d82b9ec8ea2c2aa4246d3f98a027f2768aa72ff6493107b4087b3bcee4fc3bbbc3bafe362b75f2fd164503fb25163b9e62289)
(br 95
(k 6 5 11 0x5711129a2066a2263a536d6a90bd449292060e9d11e3695d44a64fe0894a53280a22264891d64493d8b3785a2c49492cc49ba7f0111a4c873909b4ae1bc52c3a9b4f25b0899ba2e169b)
(k 8 5 15 0x9913b3fd3a263734ad3ed30814791541cfa1c477a2495c1d3a25689538ef40477d34a9c1d328b09d29da6129ad95344875c7475ca6ae77a9c5ea7477a3a889d6994580819aa623b47b4c445322257a276996491b3ad3a23c4c89988bbe8e224988a940cd44cc44fe8b20c4c4c94e2624fa9d7a13a8111d4f54ebd3d836c443e91e41ce64046944cf69d024f312b4b62b4f73dad85b0b67f42e569f0c62353f2da9da60da6f15a7b1f43d97a8915a995d9112963e8750e2bd47a7c449136492117b318e8bd17b1d05e9c6c32992815a8d288ef9ecc432444af67695c869a3bc89889b098c69ca622a70ad288479c60e4ddd699458892641dd3223c772887513222483590ee22c920de1bd4c7739945933114e265de80cf4404ea1d65228e53d345391585c9592195230e3074cc84224fa5d8999ec453679))))
(br 128
(k 8 5 12 0x8989b08b5fa273b4e88b23c89116479741ed3a4787b75917132a648caabf5ecd417a8b9995f4fc4fd764e4afc45173308d9ccee8a0fb5d27b3528339045cce7b119bc549d883b2642142812944854b3b242999e851d045f8bfa0d7c519216485fa2c3260ea340cec3890b90a653a2ed0b27b3b26c1534c994714589913a989c536bf5ec940bd99afce66990724a4967e9dafd162643057f3b5185e9c4296765ec95364cc75d0c142819e875a2d7e4dd7c26e8651893cfd335f899c4c999254cd1649d36bfaf9d44fe0e2fc9e89d28d7e8192cec4fa264cc85947255f96b08b44ce21bca34ecee0e52a668b1d)
(br 136
(k 8 5 11 0xbb26c4de6a548b1a1337af9448da6e26ca37798c368bf3acc42a454d9c8d5fab4959474d6261366315236a64778efa68ef44d3244c2568b77aedfe899e8a316795a2c53946c11473f12b5fa26ad11a5197e2fe6a29aa35484cafc45c4d5b1b98c7413e7d458a72b2998983ecdc8389acc494a5699c1ce227a998989aab43ecf498856a267b339ba2d7ec518a26cfa26c4d9b42fd5a8b07d1b5364d46d45ca4ca12b4fa2c8aa0e9b10b3509b58895936b19b9b4e62fc34cea589f4296be2b57e58cd442d3e13e754588b29b0b4dc84a988b4a62626c753c9b51e1d6bf2268eb140e6eb4f92905b11cea2b9775f459f50325)
(br 132
(k 8 5 12 0x14e75c4c8993731089936bd29a235473311326d7b314489e88f4f69ab129b2950889b24284db2956c545681fd46a138923a4890d2490cf5df1d09d2c44cb4c99a3b074789f094a053a8ea8c275020db4d475328b5f929121458eba1a7c2fd023d85fc4d169d23a17e539768194a8cfa2fc7b075a057ea309ecd5622167f4c91d23a31a169947b4c589324744ccf502bb5088b044e524cb4d428f5684ea42c928c23a714cafc48d211b4fab12f53725)
(br 77
(k 7 5 10 0x399167d13138c748d891d8531389370571cce33144af4224399c6628d0ee2fd16a307d90875478bf8d93d2831b779411927183823d5b4915a6d08d38c1e621b43ea94c9929e44687306d8dcf42774d8d8779fc94fab1)
(k 8 5 14 0x14e4fca423e8a18aa7286527b0f641c94894c1e3b1307d3c9292530f8996349135588f646c5365650636b131cf5424f495a362524f1b4f7135681b4c6b10da9e88f23626ad06d9d8a55ea26622f43b8a10fa9f5289f1c57a8f92b4c2051a26289529421fe891fed3908368989b4c6a158aec3e8895287d29a510a68d539411414a4a33156844a945398c29d12bd9e8929dd0706d06abd0a77fa6f3d44840a7d8a4ec1c4fa9f27a3ba964a531527794d4767a294ef2b909291fe26eff1f57b3d0fa8d03786f98af512a928246c690ff5ece512a5038ca40eea97fb26621fec9a0ab626083310fa2167d408c126931584988d439a349bc2ce29f07f409415684de26750e218d7a8998aa57e8b09ba77210a745a04fa1ec4c5621d63b1b50889cf423583311821f517370779d63a0c75b17f139e89dc748d98c6d12a3))))))
(br 119
(br 136
(br 81
(k 7 5 12 0x23b1b08da350612b7f8a69fe67d5e373d8ea24102478ea0225681929f4043c359eeb13186902434813caee7e22c67cfe56263538dc644250d11295b168e20d773727e928aecc61a14f1b6293f2baaf853ac67f0d46d9f23)
(br 69
(k 7 5 10 0x7d2043ea94928ad36925af94456842994ae9907d0daa52663acf137868a0a255a276a708e98cd29b11d44a94fa08ea3e2aad1373e95b2519e3066f0d3cc848e91d98885cde4a86842e8620677252769bc364226c4d9414754e652b446867c76ca7d9ea1c4768a4d61a7f93d9d85dbfc5494b45121adc36bf13)
(k 8 5 11 0xa397aa710d44848e1a8953898a2492ab6128710f538a714f4589848d0e40a9c91a7e7a79132588869e42788cb3cb6b147842e4a48c26f0d3cc2c9e9907d3ca950ecb10d16cf20633cc6c8da3243e428144899132b1040cf512236331341833e4214e718cc4c388810b6bd5386d569e443467c944659e7d54ac51ebb11a8e9251ff5d3693715d51e47318691b47443e3b31036c2d1f252468d854c79a3c8e7f0d21e08dc8d4f3f2d90f27692cdc5761b2327cf50e0d27d0758aab49d8bb2b66f2526e1924f918892167d60c36420f31d03ccfe321e4b0a7b3f918c192c34109468ecda091cfcf30d759c436887a428f9283b96c91bac9d9259b95d566466d869f5629b)))
(br 142
(k 8 5 13 0x49464d0c87a269d2864490d8989d4067a7914a4250f478a1212878eb8ca3d6214199858c8d3b6727a13a284c6cf9188089ea06aa9d19ea12dcfd0ecb089877406e607944bfe7b411095887fa84f319418ad113311130940453a2642454b3d631943d1ebb0da30886c3c5368e4361e434a69e492a76464f0863696c4491b30cf50e2648709946cf2bb1159e84f91bfc46e02c99090d1b4529f446cdabb2624e6324fe46ff325629b1024c88dc059e46c9cc3464a6c1323ec059f3d438c98990f112ff01e6b75f40512c912bafa82cf90a2c8d8536322d91954a0d76212ff13f2dc6c4e97695c64162a74961a4ea568dc8d9ea3)
(br 133
(k 8 5 12 0x4c4bd2430109d4d8a510f52a7642324608991169d2b59f2104d93d32870cfac93726d3a26f191829ba6ac4bd84c944593626ccf5297a1430914a56a2c3048dcc5255ea6c0a546cc51246c8d4dd650e08b3e94d7fa96422948f15287aec19e19e7da6aee32830ee16d1a272ff1375dc6cda9b58c544d84493691d353226c91b24ac89b988aca64449315249960a6d925ed2cf211ac148426e6b59196182bd4d93113626eb325113214c93d0e246246772da74a3a6e8f11b9baec46576830b65348d06f1d51e9d0fa9188caa6c1246eba69e4b223731296a991b4d262a588d91d64da464a5c5451c9f233ba6d630d)
(k 8 5 14 0x8684cc36ce871422748684cc36bb3f27906cb02dc6e2a1623ed351b86a8c9285883eac49927a1c6085368f59989591822da350e536422344381f4a2873b91a4f58a6e1ac9090b166a3144fcf4ac8cf408c5608a333c1b5128798867a044db0499ab44d9965da26828d2822266207d60d745089b1373f297373ed363222407d31a250b41102505134d9ea941e51a44d06098ccc9e8d4daf413f306af5d8c8871f67ab18a83e9214db24a5cd49f95348e629ab2c3050e277132323051a8764846696c15666b39040a6f1f4648ccc4165033d060a6d3e056d2d169f4cc84f230498833e464f65d4d0e4c4a5b045da0427d024258290a469951d344c646233319f8659dc9ba0eae4d49b136232cb67a7421d351f536c19cac61aff))))
(br 134
(k 8 5 13 0x5242664b012a66088f0651c50e6d58847ac64f1927a27429e7a8b6087d0fa7b29d630f029d833d0714694d17e694088d0da328e2870e23ca3d633f8c84c50e8b0f6065ada1d16a707b588733ca74438e29987ca42c4e60a7a6898a761e731324e84c8b67ecb4381a432ac4a630429e9b4739a054723102136714f8c133d0e27c0e7299b8a98ca3c1c53e9b5888d2f44e6532729a4a53222a92cd41a5832962a2d7f0b2763064e09b9295c2031d4c946cf9f8790af9e67e27e9b58b2c575625764e304dea78c89b146538a329d62cf27c4f8a751c9c2c54e4f41127367a9e8ec1099438875d87714e449013b8b546224a3196b12fd3615c92a8c439465f14e9f3dcfe4711)
(br 136
(k 8 5 12 0x92af4224de15a8744ebe4cd7e8b2629a844d2398a257b0904d6b71d8083eafc9fc8e4a22c9d877b784f8bf45d7e669ecfca688b3ec963229ccb44c9193e44cde27c519957e2fc5397ebd9ac04194538fb0119653821a124543a263b3d043c3d4e28d7e2f422d7abf388bb28c5fa2c9f3ec96a6812320d221d4b3d21689891a17315e9c43993d28d0e2aabf27b0f45891cf4bf4d9f64b2910e44c1f443a96333d37850eb287878409f42653b42d16ad5f9172035f276bf27a408bf45c3e2a495012be2bf3f5888b37c64858a939885912990e24ee0e7545afc93935266730719995b83a2d7e01967a8753c644f69b2587d4e3a8f)
(k 8 5 11 0x2321954a2048f508812f4479ed3e325372908f8b87326e173718a5097642d1e45e6e136c518a44cb13edb45888f368c540d343eaf653631258b8ad8590b14685a244790b9b9066242c5fca44d52985cdcac8bd8bd84e231485c643e913412b24962f6140a2c2751226cc518a26e4a147254087b23aa32fcfc8e94645d290b18cc74e24c4a392a7d9222f151164784d67a47d5e331d0bf54d3a5087b28e5221e47256788aa2f310b18a846c54bd0ad8a915a6a2d7f3710e2f44e902204bd99a2d7f2585c2487892cfd4614725678a31bc9f044a1e7e26c4593313afd143d94644cde4fa749382657f3f47b3e3a47417b259b84c97b254dafe1701)))))))))
(br 122
(br 95
(br 69
(br 70
(k 8 5 13 0x71296f943ccf0f95493919e30cc6aa2733143eb61f29d80c7c9f8276d71f7c9454c4759f294cde17090f99b8f919c429949c9dc8fa33452684cbe60223aeb0ca4cb3d923e4a4848935f2ff56d040e67ca455a1d27310b298e74926832a6439aa50628a28b43ad856c54f933e9329039d0d9f353881fa9d67cd42d74315b5b7fcc61e13f38a74135279c53acf8c84fbe41cca247c7326ab441e023e4ee9da0847e82ad2b68a9fa9f9b44c6b215273129516b69fa6be66f17)
(br 124
(k 8 5 13 0x9f9bc942044991e4e4ab1d32b144989fc959241cc923e83a3a64c95527d11f09b17126712a4a20a31f122932a44a527179b842cde9911722f37859451e45c144da484533703b91e45ce65148934326ba4a531129a5d0e2e717fab452e3e41d37848910e299243078b839ab4399f411c5e729c5379288ecfc2635d3893923b292db3f92d2c595322664b3726a45d1e26a719f8c120e4851f4c92947ed6242b0ca62e711828e89fa1c60a7f178389123e6f4cc969624a8b917b2a666f7d328929a44a62e27f1792d245685ae7f25b292524b5b048996b7292ec1c47e6a0de3b9755a4e447d219a9dc8fa166f32a66829d)
(br 100
(k 7 5 10 0xfd27c36c5c4a63a9913e7f871264da4dd4127c456370b0c2ff7e832a4c42c871b05490ce21c672ff8ea141030b1d69f4884886140c948ebad527d0751b436964760778a9ff0b2883e9ccc222e7304398bfce2ad)
(k 8 5 14 0x86a64103251ce820caaaa8206d92c6502699482967332933254848c8269a539a0b043a8ba13139b95213493f8781be4a9d9a632aa9c63a9d1194fa82274a484ed74e267cd5021314e442c5ce2cf2a438ab438840d05360818b9c53ac18e827ce35511d2691d1dc6542b04194484e2694eb3d32ff0eb24a1d725555226d4e949549370b38cc5c8ad055a3ac67a743ace2a9092d053ac10714055504e4b2cf38a03191256091780d053a404eb549a63a21a36a3a8513ec50673ad1d3eaa41d6712e892bac48b3e6a24aeb2aa4963229365a0b3e529d4090d0ad94a1e107314063e4de13551fa8690d46eaa1fe2a66e3feaa9d948eb20caa98a71205018e9942688ba6efd0de23b0f7591767a3c52dfa4952933ceb268ff329dd3a1dc47a6eeb56d05330b))))
(br 76
(k 8 5 13 0x1fc1627d4e89336b3c49a521b4adb04cf90bfc4f8578e88d0ff0d45ca98ff1d13e4b518b7982a37fc6c49df208da69fc2346794c741953a46a6e2044ed04fef90ca3fb3d46eb0434e85053b279d89d15547d3a504aac6d0a4316f87825c963f4b10a2048584a3611fb791f9485f494cb414ed0cee042d14caa0a871f43d0e1947d127468409963a2044fa1582d34187d1f29d0513e53a8109d426466d0a0a75f20e29d408a10571dc772336b4d270b0b33e84f0a28f0ce32acc1f49e814888d0f9409671f5191b23432840996371d09e434cf0b019e931d15b31d7582ff428ff08f0c6f9929261449a0caff42b04da9b)
(br 139
(k 8 5 11 0x50cb10b148ca44a63a4a428a849d7c850c7450be4ba6d07d6094224ae51f25067e7d4ea044e91d2b464a7c728711f582b111d678b13ea74b73b093a052220449d029f4286d2827cc9c7d4e9092b43686d0db257ca74ff0b05d1227d2d8e610948a4c84c2e5248c8e9227f05d48c2e36103414747707d49be48d9cc9da36297290a4d04ad81db3ecf4b94d96167f4eacc0ee5d0ee819f860a449d18283679291073e8276529fd6d9e4fd828149849bfc3fa74608c92821f582814996e762ce36a3)
(br 146
(br 124
(k 8 5 12 0x9b09ba981fc6339d366ea112951943498a31298ea848eaa5d633c54849cdd414084fcdd1f4d85832a2a7327ea128c848b632447909399469a28652914d9f44dd26759372169347ab447ceb7288f91e73216244eb289fcca47426ca31f047974db37107a2c8d420eb3987750974478ee6914281a090b67885a4c85b4c9b43937216d306994941252a140acc4790e21c4dd024f94a6cde0b64dcfce520e42f2226e3a6527226e468e8afd851d94a84609024fc699666f2729b28d04fa9d)
(k 8 5 12 0x4f9360734da45023ad521825967e9bae9f475ab48d91b568eb1372912750840b05371b3ec74368de2b449a44a313959a7428ed71f948932cc2756636ca43e919368810a13e95a5854123a7d4ecfe525b9d88f0fa93a749481fd3b2940a8dd6cf06d4d8b11426f3289b24d0224d1d11d4fac51e24c329029b192c109f4784d8cf19d069140ac48e88194a84698b14a494a8566a93e81fcda935689db0433c504ce3fca63e5064eb32521b6629183a9b4c12d93b4a4fa930a499cea2464f408811427536a6d3b0b))
(k 8 5 12 0x26e8f8587eacd42851ca4f9a61fa418d5368d1a6ad15b137379084e6529b8f84e676b3678f947c49c9e9b23eb385a7428d023052948c1fe9b60c7ce6085589031d4e92109d94a47072164fe5242c91a4dff1d2f8811029d19e7c8fd85c9c5190b4d8a6a6dff231623a4fd4eca4568ad07356a4ca37f8949d47ca3a19e737592785a053a5fa489111ec10ce23d82b1418305371914d43d2627440b0536ff13a485829c8a13069a48490d6dd6f90135829b4893a1f2d34fc2e6e7d1424a54607f46d34489cdd62521cd064a66e7d23e498919493e8d4d84050294bad9e4dc9bc8426e7d275471f12148c27652a39bbac26f21b78a5ca41ce9b378f9290e29d91a6df220c59d0c948526ce932469ba6c9c4d8adaa8a1126569b48c837a1491b7a7d1e0ad275f2469b50e24c4ea7c24e4648c69a7d234d94cde1709)))))
(br 100
(br 81
(k 8 5 12 0x1233e4408814fa648b11f4d9162642d9068b7f8284be44a655b0ba91a2e7f8dc744c8195328ba048bbfe96a887f8891fe3a99112598ff41a6f178d8ff0cf2b994a945bf4538a78e89b3ac7599c9f9d717424ee42417c45ce270a2636994f89495c45d1294c7480a2efd0e144c3516c519e33cf617d52115a59f2cf14b94c7c40898d2e3e19e6738bfd1647ca70e69f02bc7d068b4c89b4ec8fca4405153db3c9f1fe47467bf54e33d0619e832ca2e8247d071068b19e19eafcfd3720253a4e9a20d3f2311f20ecf40be61246c9fc7c4fe3e3acfea10837fa36a70e69f009a30ced06cf2d9372530775a044f820696cf5384fcdc194fecf41a2e2e8d)
(br 88
(k 8 5 14 0xb307b38a4c4193e0658bca47c94959c94759257ca1b094990d04f19d020ce4261b233e4ae20439acc3ae4e7ca7cbb4d0cb45cb090f4993fa4c8d024ddf25449b9ccafa6e67aec952222f4d1f223e812465759c941cdd69f5487313f9d923a683beba43e9b23318ff109a6c34ce474ff39a6c86a4d827d14e3b8a08938bd84658ce2e87326d342a8cb1369a7748823a98b2df275c5d528d01c612a12129b9f4e62447f8204b717388ff3ea7d961953f0fa27d5a26aa18ec6d6627c6510f27ce67d4988da848d91b39a7c9311b5091b236734f9277509ac6d661f4476371754d2d0685)
(k 8 5 11 0x24e92991327f22c5984b6983fc74f945aa44d89aa84f62843fe7f4d7c8cb1169b166264a11a6a99fc6ca09524c8a0b4d42ff8ea144c91742526284cf5984dbfc8d9bd0a1f24cacc29e7e93548b322a4c9b5411ec8e8fef945ab43fc6988693532913b83b0b6a736853b4d52071539ec539b43fd4ecf45a344c8ff4d899368993f91605b53a4ad306959a2d521fe7d0faa91360cb3f8d89b7fa647c87fbe4fa1bc3f936ff1177f9179fc6e3aa1429090e2539b429da6a913623a809854e3e47cc04fa19e36a64252cf2786d4248ea738a2d1b59)))
(br 105
(br 116
(k 7 5 13 0x91a44a114956943411420de9d94a04509491239b906a11169da0a349b836cec4d4da870652863f2905d3686d3a9163e90fa98304a1369534d93a3c60a528ca764a1ca832840a25d45a3c3f916811490fa813a8379f50e9da0a942468fd3447ab61208f368a511e6d3fa84728a57e93b4192841a9443d5a7301ce6f27569531532752a3ca0a7662285411434b14a1b4514fc9c508ad102a5a0c7e5299)
(br 67
(br 127
(k 7 5 9 0x214a586342a943b893408cb348774285b242cb2ca745291d3e4c10cb29a94609f21345352d04fa8b23a236621068d4767a4a414e46a5cc6161f43ec843ec748327a42e622b735126f990841cc63a65ae826c2ccb2932914260c749e8cb4e8a53ec868299)
(k 8 5 11 0xa6cc43f62b67112265425041b4fb255285494c36c24948a91b64b5947cdc56d3a9d836b0442a966f0f09c9f53a4fd211766589d194d3230fa329431d4c93f48465c8c14d1648e426921e13a8b0fb3d9fc754e0a750a148c90a508a13ba3c265963d8cb3b887a9c609f5169da0b8413f45a9c9f853a3e4aa90819f91e8ea850a26431a84549168113254a3cfa32d0b106475168113f918cb22e420fa81a08cb42c338593e921369964b372422a49e9964b295288aa3c47c251a262296428e853c8c60c86fa50d749f90b9493726f0f90d0423e161eebe2843e9174b9fc953af9))
(k 8 5 10 0x2743ed4c4355a2a7434e9351e94750e335d15a4e9373e89a8e75ba18a9a3c3ba761f4109ba654211665a3c1fd32494db374a54a29c44d04a088f45a65294ebe42953b0fa1f49d32a66724de82ff1421328b07d328654ccdd2952822d1e9911650ca53a43c47ea6c12a73926b5d045a3d4a24c8fa2c8f5686f2531f0de7723e8b4ed05c21829ca9432e6b1918224d3a9926e26ebb09d9ed6d9616da5863adc7d379cd05fe5d)))
(br 80
(br 155
(k 7 5 11 0x47ab61220453a3d3af91c21238ba3442a12637ca8c90a3e3f6160505cb0b43a6d4a0a523c7d4ca6c5d0931fe9b31a1c1fe7d31a8df2c10e520d4a23c6d4c88308346b956247c909f48f846a8e2ae51825048da6c5dfe10a394fa44d044568272ac5c2bb)
(br 145
(k 8 5 15 0x7ca8c1267f0b0cfd093e892ac6824fc20cfb4145c7594f094689fcf6a6a367a040930fa7f92aed62749171259ec7c485764ec23f4145d028d51859976b1b1b3cce45c408fa2ecb19ea9c9ea4af927a5d87f047ec28146a8e820fe3715a519772558b3e7e28c73204ad0a30833ad468167d36132927a136993853f77c6c102cf4191d11f205474d7793946c41aec24d761d2bb4189fa8cc177d05323a4748b1569153a474d6e9a711d22ece99e8e909f8ea8d67a8c54aee9a838b8749525b19c1b4fac123a909f21271d629524fd02a308ba35520cf3d13d52ba4dabb53bfc8491f80849b3e4a1cc2d8e6b3378732cc70902a353840a8c51853b3d03352022054f1d0a751b86aa4249cc044d59f251f228cef23b25679f45983acce8151a9e7e2341353fc9562b307f5982bc94588fa7140a8c45ca77c8a751b16529d)
(k 8 5 12 0x47c74b124a47d76e912945c9ac25466082c64b294e8b31fc41c8440a8d121471d9cb3c9c9764e481484ce60852e3a52d265d9c41133b2ecce838b92b3045483ea0d02a311abb53bfc9f8fe4e89d07d7795d8baed6218a5d27480c5c7f872a7416cf681679f546e10933f94326d8a50c8bc64588fd3a5832524248532486aa474438ba939ebe458b84749624c49910e2ecba83098c5e7aa77c856ac5c361478b1126236ab1d0cf54d598e9d258c2c21c7d2ce2e21d4ef9162e14e89a82ecee3229b5b98977172422c5214c8911fc58aee2e832964745069658cc6b63d8b1958e95da9dff0f)))
(br 70
(br 135
(k 7 5 13 0xc2a907d54a2cada863fca945cf44589dac89ea2c4e5169da0b3c45d4a276822449913b4185ba4205961768309d659cd322745d99623c77083a6a04fa11e774cc2c455960e6cf4c9ca33d02ffa0823e865367ebb27e2c219c814287b539773f263517f94d42c8ca066e4eb2e2eb1)
(k 8 5 14 0xad1223f85914e4e4ca91528a745d3acb1379fa3610644bfd5246c4c5fea99eaec224915493129c13f1b98c5d8a4f42ee7a8ea654105dd162e27613077c8a71ca20d021068141e2ea567a8c22ea914b4c62ea0a75fee91097c854c5dfe3fc5da644287f16481265ff4105b0cea70cebb7fc5d96434408a0cad4ea30a31f61a2833b40a0c3e9d6730775dc1c2563393b410cf173b8831fd02cb67ac422d4e10939a440c22dbfd16a51960d2a745a759e22ea93141228b12281538245ff390c2409f430902448329034b41c5d4acf5185493b170a745917549175053aff7491742440a2ecb07f2a54e0ce5db2e2eff07314e07133a9c75c26465262ea322f430a74893acb408910912762ecb3bb3d6319))
(br 140
(k 8 5 15 0xcf12239b04a9042b05c208b9cbfc45b84409fe7d52c84408539f5c21d55252c9f12245d12e1628cf30467a041fdc204768657a58fd24682ff1c32967a2c2468194c943fd76262ff8f90a9087f1fe40b3e971752a8c5488f182409171034dae9b41034d609f4458a72821131f209228b5dbfd4ae914e23e1629e1a4342cd834b8e8a733c8f0ce428ba1fc85306971d5289296491aa44de8223cb259847d04b313b8e867a6a0616c121a4eec24786529a811463fa12b3a5b3cfab1)
(k 8 5 11 0x11231b04096f94588b10d45aed82990c645d1654d1e22c50517397fa944c8fa54840b044f5febb52a1c3e83a91f251964e502183252925486536cc6b20e560a2c45a068337117988459f642ff52ba44d8205234110211e5d9b9bc4da9d4a23c3b847be4ff3293714398bfc9b3d14e3284c94aa97fc747f85dcc55d328b353c350a33ca9152bb10d329323e51e7f0876799c2ed1e19f1519d024eccf86b04fab1)))))))
(br 114
(br 95
(br 69
(br 124
(k 8 5 12 0xe2ad94cc44c60f4321e26292d06b60e3314968612623aa92829d0ca8ea8a93a186518256d048eca40e29d2593eb725a5c5c6295a3fe92046ca692ada089d13a4a5275708fa08a91029db0977a2c1e4b2b1251cd3608e7d5484c552bd17a585527d09f292c10bd55d3e7146b149c9312464a1419288da4a44379528790ce6ad948282870fd2874b504e7494889f2c298d2ce2ad7f88d1614c4cb252529888d84848a626592d5c9491b0f01ccbb492af25488fa5ad3180d053b1f01847f2575f54af428a740a29f5e82e9fc1fccb1f548289b53a7d9291722ec11221366546af48ba929d8084fa528484f8ba342131f388ca9d6287909f3cc444792547f060ce219ceaa910e6b29ce4e454696219ceaa18d1f4f9c421a3e47e2e4ac45e626d929455b37)
(br 136
(k 8 5 13 0x11913380bf4196670d232405fa4dc474cb2586a144799e749198b89b9d48ea04e926f0d9984f9d485929f40fe8383880ccdd68d11b8090d26c753e8432049f4289bccc86936651194d9f51ac103ed06b60fb1911b019c8433ac1947da0b3ce61024067224a71244875b0912291a40483c6673334d847c944891b013ac99c1d3ebd08ca6c435224383846666fd0cb0d1333490d4fa1473898924e79b89f8ba3582c50e64e424666499ce820de792b6759cd3e3a498ccc86c1c86bad1aad)
(br 142
(k 7 5 11 0x31432a7432aa441d8a1d44a53a5490e4a214b911e9d1074e93e7509d59af63233cc54691927cb9073948b94a632a9069949298ca744e98a8d989c44658a174da2a4548a91c6767f75a04868714f87d27d721367d18a287298c9c51ac1)
(br 115
(k 7 5 10 0x1524e4ff1918b15126c10c1425338a88124c6093b338ca344564a23e3226e9f6291923333548928911c5d7194353a2a413b253fbac8cb05023049bc24aca623f6333346ca44564a2444e63211e911f62aa9032d060e9d3f89ac24629253e9014c4e22630154884a628f56c544093a59a6a9589d9dc6666bd)
(k 8 5 13 0x26299bf40ca7321b2b2633334c94a490d1c6664ce4aa90a92743886554af4d209d39c650d46c7c41d1a4a480a355226b190814e683254e85ccc423c47a460f4122a8d262ac91a2b6468dca191f9c9fe8208630d6c5c9148d8a941041a099441e4a7d232464d27167aa447d253f682679299890120e67c6467d051e33c4a59f192328d38a749b93b8c8531615c8b9bfab64f8388d8db5b2661f03994443ad93e2a9f5ec5c5c8651c51a5350f0ad4f91b095e854c359e27c13f1726e9ac7dd28d07d5c93746c35824344de1a8103aae47198af43a80e2ada1cc57a791034114ba08931c6623053320d3786a362aff)))))
(br 77
(k 8 5 14 0xbd2744084190a915e875509f45887d2c4c64365226e93a6a91c057b0900e741a286d8da8423253368711bd3b293a886ca43163aa103ae52733e8de9d40837ca437a75621f43287da098437a740fb41ad8a09cc3391939dbcae915ec94aca5221d820da8d17a46b162a4745ec5421a734690d8e8e9a0b04fa2f42f4c6868b12f6621434d0b1a4ba6466d84bfc4961a10d2674d48c1d8a0b38c9f411b336293780881929843e8730732b9253ed0491a66a0d9c821f48daca457a0c5468fd0ca2533762a34df330852058b250d22366e1292bcde1a2363226e43a36824dd0d2064a7d60c445e84ea863e21cfa13ac510ea18488123a509226d08121d427d2f4426522457a21d274741ce964fe831fa98a107952e3e6f102439f6be10f8917a4f0fa4997a19d0f3f91a764af9)
(br 73
(br 149
(k 7 5 12 0x4ebfcd2455cf292331117a508c5388c15cc7488875445ce2e49d2863a2d33f253617cc9473a2257ca11ce3a2c33d22285928ff05d60c7573410f9b09828891118250c745a2f4c10a12d849518fe5f039c7582b9a092c5e94225972162e73fc2c4e3119984a622ad0da4455ab1929843fe22103252223e50d3fab47c8a18e91d3e64a9d678ff494b91729d5e87119e51a47692e65309)
(k 8 5 14 0x5ebfc98a1e8cca48c8e99480d30d7f9cf2921b1d999f4252e7286ff9991947486ca67f0913a13a712863a0acc56bf33086c74ea1944e9d41c612812127d94cfdce2da4269a204244da5e93a71122ad05f8e8c265169a19f6533f7cc948e8ff4d49eca5d228b6d8c8f92c438a82589f29d1f345122315460e2f91f27d4e87ca45455687158ca64b170cf949118e850c7458c464a1473107f5eae424a6d6991d2c2a9c6480a3b413fa762e07192a746784faf53b171629ca1aff10a8690d568ad1ff413ec44888cf8b8b9274a13ec74b73b))
(br 81
(k 8 5 12 0x244276814f93b0e6eb445227509aa82eb408eb7ca748f8ff33c469fe7633c7fc7462be43fccf418ff3b092d05113fc6c8b170ff8e8eb5c8916285089bc9450cacfef9067a864a19eeb29a053a11f2532b3ace2c50eb2374d07147491cfe36cf33891a374d45ce6a146c2474a6e182e727467bac4f9334343990d5c8b3096eb4ec95ce751d6464c538a36520cf251427f1833311f60bfc418bacf8e80a23bc95029d0fe4759eeb11a23a715091fa0840a764b2b7c8754dce9233171199dccc3a90b250e63a91ac112222e4b46b16227d)
(br 89
(k 7 5 11 0x2227cc942825b1cc73ca4ea7d0252f92e9fc8732891c6c8d91b34c44959239bbe4e6ad0ea434588e711428f903ec9c88c35d68d9cd229f23648ce758843cddf2a123a4a5222124957b1b0e20e30958ca48d8abab71b919392821a477259dc74fe0be730de5b0ea771257585b3ea45ce1f42b929759dc4a4fa41e4a525378495f759fdf29d)
(k 8 5 12 0x4442068647ccc1f52b8e93111f2b13e0875495b19a9cce23072525093a5c88f2b4569431f53acf92c3c8ca3a475ce404ad8891d07d27ab3114f888ab4bd07ca86922a4a1276026f13a3e6925c9f68223c34ab45ea7cf9266475424ac7d4eb9c4753a23b19085a1d051ecf92c9c454a9ca66648ca150c276322869b410819497a50c94fe21c3e943848ad2844e94309929fdf3371071011c6369d3f80fb418dc7c143399071b84cc5fe46c92d6cb12de41ce93ea2e27d2b92aa411f25ad88d41c83a3cfead888494c61f6d60fb251414966e31a9aa13fcadf2d3))))))
(br 80
(br 142
(br 81
(k 7 5 9 0x41c8fb044088199cf447ca0c1e93090ef8d92b47dfe47d1b23e95bfd8a46c7fa148f8cf7fa0c2edfe8d97e7a991454c87f516be67c944c91b9883e9ee0e38430636999e91b282b91438384ecf54e7b3f9fe08d9f4ee29c50cfa775c9eddee70fa9e84f3bc733a9396783ea043d82fa154e5d4a38932fd2cfab90752f9664acee2158a2773967a75c319)
(br 88
(k 7 5 10 0x20f1b25624e0f09166256ff5da648d8ff99cc4214836787f9731f536661b47fa0d333d23e1bdf22ec9d67c94439fe4949327aa75cc3c8b9393b8e1958afa7f2b13247e0e47e574ba48ff46c4e5735923646e56a7989092649d28a4ebe48d9764e4998fbfe7a0fe9d13a95c2e4ad3)
(br 67
(k 7 5 12 0x1394dd2432d0a3a8f93c909268b90fda0a74fb071666591b7089b54c49bfe6653cc49c8cb2729d6781f49fa06729d13654d968570c641ce1e26e3e274cb2659e47d3f13fadb4df32509991a0e1f4479d487a6c48d9f0792865d4d1b11769923a9be41a7173b936ff98d641f429d3b397087d0c192be46593acf09e7cbfe4629c7d1964791729e7ef93fda60f29d1f2811fe991fe83a4b231d64c9ce1f3d)
(k 8 5 10 0x2b2385732b276136998f909126cf23638a665749117a199e10b410b35c933a2d0dc31914a4e93b286cf2a66f99849aa6e153cc423317408698e69356d330eb8b9370b3a826e36c113e0ae9f8d90b47b4d33251a629e9a34ccf4ea460faff106cf0d37f8d38ba7d4a0d37cc5c49646246ffa686f2d98d0229c3ea0c8d96c45cbe53a74236d38498a0de5f1a6a74ed35c22ec9b2942f8b45da36246ff14b1b1078d9f50627c8faed4e450cf8dacd333d))))
(br 124
(br 81
(k 5 5 8 0x9d1fd1511a1454cbf4329179ca358b370808994d91f26ebb3928b074685f0eb8b94d3b23)
(br 67
(k 7 5 11 0xcb80847b2e631726e9893d22e7f1179ecfd319c8cb43e0f231fe658cb3996226c54c9ad756d2123fa04599ce6ecb9ec7c4fcfa1cc1cea61cc9a861afc267a4d47daca144fd5f289fd962041375f9e9027d2bead276461599e99453a3c31ac2229f456cf685a75a725)
(k 8 5 12 0x14d09d91a57451179b89bd36571513a0f69d67cc4204489269d2287d0fac113e47b4d3325084a664a3862a45411f094cc944e8bb9389d98c5da6098c5d3a4c5ff4d13273262cb878731829b2be1f64acb036d362a14154e12cb8fb84af832b053620473759150e633c7c57ea7256598c75840c24a295dacc9597179b89d13b3115fac932204a0a748b2591cf44ce569b8aca4626f4d8792360e3f351fe19e56a3e5715a48a526e6d26643d4e2ee3f350959b5a69bc267a48ccf23e67c248f93511f4d87a9c418bb8393d11f4d87a6f17989592460a6cacfe739b9b49bab445cfe67a764ab1)))
(br 112
(k 8 5 13 0x9326e4ae46a0c243ec548b84ce831706f296827daec649b86d405324dd15059a6f0936dd44dcda80a66fa22e2964dd04fb1526453a02a0bf54a29c53a831511b4ec041eda639d3b09a6cf4ae89b46d179e8569372320ed3848cb0b35d11f8b8ad9acf6324644c8fa1f5a71b0fa0e6ad48828cfc8cb3d3acb10f91a1226ca49f6ba2930926a1f55a32c3eae6bb19a589b17233d3acb0d33c8ad2cc6e7a45a0917424919f498a3e8a92384917274429f6334b15a1fc8f87f699162e538fb3d3da1c4ed170453ec56822650911b3ec55ce2644da7a7d13d3ec541ec8da56cf4ec264610a277378b83fd4c95b3ca6033a059e52e7f3507b9a87b67d0d4e9d051e4777aea7a19eb6d04ea7d8ca8c48d353f88dc8cd342895a8d3a1a72b3683fc959067f699b67a034c8a9ba0e2e0fe8384cf62ab1)
(br 88
(k 8 5 10 0x3acff12b29b1f5988bcd5fed314d988ad8391b2367393b9c8391fa682ee9b1f0ad9abfdd2575350eb46d9f4d98c8c48d17529093fc91b3c46cb69bc5e6a27b0945c84a2f37a688d92b22eff698732128b9b66f6d1d2a09951a3fc4399f092620c67f14a47aee6f17039c263613784c2d1747d347f8bb7787f0c6730fe18cdebb9bd055b1506d27a56c6c51a764626cb304f9fc8c46e9a56c55ce4ac299cc2151e19e8f84ab45992b698cf84a761725)
(br 154
(k 7 5 10 0x931524ec645262a2b64a2748d8cc2c1a70998bfc808cf9289b1ff314244d9453bc051b590cba99237fcf41053a12584a744253a466368d9188bbf445d822362a7312b84c8dfe2ec229fa4e9ec48d5984a35cea31613f4acaecda23c3ad0427ccb9bc5d4a1098ca3c478a58b8acc5d97374682b66f231fa2b646bb4c91712b91c25fee9)
(k 8 5 12 0x10e8d1cf3d09ec5e371510110e40c561673874bfd4e4f474c5483a7a47c062e22ea324639d469ec04ac95b2510e2b5d27f8569e51f3fda64f4a37387495b2591c25334d0a31ce1240439e0f099e83e90e1fc5d8ff4d3cc255a26c8da8cff236879830b7e856c5448d9f19059c6e4673834d3f157fcf4658cb4091527319203598593d272fd7fa1c7e87d8c9fee9528237235762b490d37fcc44189b85c643bca3c6e168b89b41e1220f1b3fe2b590de4d9fa0fea58c923849fee9084a744260e426331b918c10e7152565262b237fa8d1b41))))))
(br 105
(br 88
(k 8 5 12 0x9332c7429d0a24cf22644ae52798e9b43ca5642c949fc42d3e4b7ca74274f223e73a74ca27c4f9bd0652c93848949c28899473cf421e889b5232b53c3424e1a4eca74689487a6d13f0d03f9964a9d22a4346d21a8d3b8991271532a0e16e903dc5e7a4352241c634980f7418ec5d3ab90e94c88d26250572930499b6621b49f9bc462e07b4883fce65ca44ef412861cc5c9dd224c9e43ba36124441b6770f0993fcfc1fd2239c6c234934462a276851263cc44da5b5387714e4fa144fa4c9fa762742765265369fc48887afb2932895d240f66d48933293c893a0c2c42c99276933289487f4cc2ce641c2c9ecaf9bc0da4532a4c42ce699b3c464aad)
(br 116
(k 7 5 10 0x2328b9191275145ce29d1524ea04244ee9191554891d0484923a0d255a8d12b4e95a24a772b45052594c3d6699056ca48bc652221f2b24719a0a949fa5613e505025f3e93510e4ae6e5f13f9bc5d1a11a53893abb453ea0429d1a49d2b3ea3d4a29c4ca6e651374891a27c7f29d327305dc9d2b2830b2f8bb5381fd4b4107d2362b099ba3d5b11)
(br 67
(k 8 5 12 0x91a748e9530d26e07980be53b2522a45cf64561643487c94384f29d3b87d11b98cfc196b4cfe6243646e183ae4405324752527e70c34839079192311f257cc043851d5c8f953cc53a6526e7c8425233785845df325436be1272509d3dc645263a98a1a24c298fa1f54b1729e32e10a92764af99f91d42454c35ff4b0f632899102a53e8932ed0651d3707d4e9328b8b345e6e7f20245e6e32c9991d7c32cfe1f5762e43fa74f61969d13aa72663b3f7091d2a49c916a51530d7f8bd274658cb83854a3c504a29d929f5f33d)
(br 158
(k 7 5 12 0xba7e8b345b841782b8ac611f29192af45381613d94e2eb95e88f23ab09fa7d0935c89f27e933ec5c9d91f4eccb59a9dc20de8f2567d7ca741bc867f88ca3c39c5c23cbf314f87b1ccff48ab44dc8b7f8573fc9d0bae13e8384fa7f11f1178fbf5c28b5ca947c8f91f251a0852d0459c255a1671b32e0299)
(k 8 5 12 0x23f4117a4ae830916626543aa9177ea572928223f418a94139c539177ec7e520e195d043ad263ab90ad424a79489d70c344a6c22e49da0841adb418588522e71166b904992cfa15d9f9ec247453db2e2e53a744593b10645d04faa570c64127295e81bc8ba2a643ea75f217211ead4c845ab45c9d5cf2913e4de160f72908f94cf71729b0bb0af48593af94889fbe51d15f47ce647af447c85a3d7aad23a08f29a757ab9a0c940df2529d3a528a70ff45a957214b4d13e47af45388d9fca446a860a31f45bfd5b31)))))
(br 115
(br 81
(k 8 5 12 0x10d08d3e4ca3fa9c759f419475a6e1ab112309b40c64faa508d11a658c80fdde65809291254caeca713d929371c2918cbbcff3eb041273f13b1edc2858c84fd2cb31ec1ed26813063a4748e89f8ccee661e486c6c9a83fcedc3190853d93f13b8c9edc31d5388da144f65242a042ce3a4760e4fc790519fd1e3675848852530d161948b14e9330ee419f44994cea9f0539d82c53b1b2884ea6f29758a73d9fe4ab9)
(br 88
(k 6 5 10 0x839944682c9d4f2565311bc989e4da9b8690903c8da534c9fc3f8ef868850da7f7fa4d5abb0933c894a36795390b09eca64a85acc94bae12b9)
(br 158
(k 7 5 12 0x11d7ca9c46421919879fe85458614faf43ace1498849f53eb911e11947945160ff53a2c464a28f98823cbe26d4f317cab41d6a75e84d87326d4ec540a0216195a4c9b70a7459880acd3a0fae14d856bbc98bfc3ea7c46cfae145a9430492ab4385f24dd82c5458e14d8a72b47c9363e49b3290114ae13e9145761a84cdd7699)
(k 8 5 12 0x22b2b13721f2b7e847a2c9b14d1ee56a78a959525078eb144e90b599234a61224c0eaff49cae3ab915a24c91dad324a427652e15392912995a9d730d0475c221e8b5ea9d8a4342f522b31c28ea4d7229cb326c2f6da22a8794e8f28a2d5b312560ee9d075608ee994793e10aa71f2ad040a9e569d3d8c12829d1f20ad859ed7a910ee1f4879ccc175a65661f46085327d2b5ea9c564776296138a641b42624d489742e9957aad4589d21ab0a643e85c944ee9f05ca7d821453a182eb4ca3d2606f75c343acf9b0a653725))))
(br 135
(br 60
(br 158
(k 7 5 11 0xad1314ea9c47531539cc4c9153048ca6285538e9465312e88a90a98a9ce68b1d6a188aae460c653142a4c197194e84cc3646197191028b931a0bf65229453a7486b0453ac63acf1325888ea9cb12d88b93ab93d87b0997ea9e56262bd2b49915a74a95161b536ff045d4e47532c113b3162893aae7ea2a9114eb11652aea189b99d054e65cc55a23ca527602f9)
(br 88
(k 5 5 8 0x47429e627f83ace299256a767c348689d1327159ab4568778ea0e4764ab9)
(br 116
(k 7 5 10 0x52ca414ac18cd047588b37cc4929555e85297281166528755ca443e94d49536c19489b8c1a4a9475abb191325b4fd4ec96830b17214ec19b88b50424d172b98829cf629d832986bfca688322e6e4dc92c8c3797739a2d7b11)
(k 8 5 14 0x4ea1a652468689923cbd929f445937858459dd074290b116e1b0ae4ae8bbd36564acb0b2d5a0ea91122ad13a40ae465877d04fa2169162973497e8f91fea7252a090752ae43d9f247c83a8749a0ab62a3ac7e865bf543a0c5ca1c2c458cb948949295cd7682e18c8265821ec4c94ec17eca48c93327460aa63da9e52e1868992929b2e45cc1c305faa48c117a8f2744e994838c1a1ae683191496084eca5c30d8e8cb08d6294a3fd5a13ab31f29b37ccc386763854a23541051949fef956a2c2b445572e108b56bfe8224c9d09370cec29536ff8ea9e62182a7116ad2823ac48d02c14d88123a5ed053a30423d831d4cc2e4b4b))))
(k 8 5 11 0xa529c91172a9132730672a4fa09b33b04ca0cb6141cb35cd644094a2949b3382dced522a47b48cf42a4ca2a6323042ea951626ea50fe2a67345af62229498a22bd7f845af45eaa417a6559a645c9412528b4d845af4811968f8ca9616e90da8e9d24f44f54f1d5c8e13fc679961ab109bc549b2628b5683045d47d94839ce328689d26c539164da1a6511e869f6b20a767c35624c4608e71914a26d82122a514b558c8a514a22d36c18ac2ca48c19b8732932b9883ea6e1aff0eb1fef611ea909112337529bc28845ca54a3365c45d28d))
(br 140
(br 70
(k 8 5 12 0x41c4883291e9b60c2c398732949d6593929c4894acb45b3c4f94e29d262941ec931cd3a712b59e1368b1414dc6c4a4e29bd0e167915f45e6eb0917262c1628ef22ec5b39013048e9c452c164e331071a5a4438923172531d4ea9c2451652a0d9ea30e63f909a589f9d87113b07305162a48ba9484af422c8f20d4a4a421b3b77ccc15cfa29507414db06164fd1711f3122e47a6e1348ba2ebaa520e5552b98af622e9)
(k 8 5 14 0x3842aea727c38a2dc229cabb8522c10c18e86d0ae7d08bc7686a770ae420ee10ae71428a1b8445a7f1753af4129608aeca5c28b2b88b90b2ba2d72a517210a4518325539374c4c14f8bd102a5678a51221292ba2d4a5d0b98f84fc360e8d891598bb46e6ec170cf467852b3e7e2a4e62a4bb17a1f54acf02ed0339538c112245172479ed4ae19ea1c21a85548409f54a3bc48b16ce2144dd72a503a8fe7d5c87d52a7c2ed4aef7087b0a0945a59f49140a959ea306d94841cfb115495d02ed0e1749f94d74fb0b528a908f548a71a48152a2c1ec9f9d837c8d77111821b48b8f87d548c11de8126e3066a8f52c2d7ae9))
(k 8 5 12 0x26d07136c10e632e92ad03ea6d820a4b05373385c344249b628eb56cc4838cba4909988ff8683ec344e82ed0699328bb294fa4344de233f0ca4ebbd3701aca1c256ff5d8ff33e6220c88a6c5d9060da714da641c48367c261ab1088c1c1c5329b111998ff2931d445827d869592b28323646cfb0726e7c9de9b808712564db048bcc495860a0299263179c898d160ef904dcde7e4de121962f1162a8ca083ba6dfe2b43e8ff56a4c4253a9b5e93323f41095cdd0d54c4596e9)))))))
(br 98
(br 115
(br 69
(br 95
(k 8 5 12 0x10d21b2b2167ec6ca587121a89378959dd2685c74948990997ccc60e22b351014e93186c7421a4da495b41ca67e22b2923a24446d5c26582fd94d24486ae9a90dafc4e5624448c341126f86a6480a750b9d9290ea3088d488f92428caf53a4a513485327f131455352428abe4fe9309cbac26582fd94886d4e3224448902bd8ac2e6f5d10b232c142885c645e9c47d488790da33c2d361221bc1b652753ca3d5a10d0baf92184f85885bad0109af9409e4c94c84083fc1d7b190ee7cb253b251111131d0898aa0ebd8c8c110c46c1ce614c1c51b2923a754087124437cdc948915ea228f568bd2051d1073c91d32bf49091d40c453241d0b0654cb0490a4a2428ea658283c053b33)
(br 60
(k 8 5 13 0x17b1b07da4a6243e162630f99ca457e92838a70e3572ba3894f4d46e631d0a7b08a75666229494a9d0713652cc5c31515a4c87b3854f0d20e29d263e8accc62a14ebd2661a29449a65f3250379c60e8d91b26ea5236ad8a93b8691b4345e8ef4c883a651e7115ac992c4c3ac54e1e855e9374d8f912b4cce71d12575af44edd70d4c95324b3746d4b210818e89b2b5f210f0fa98d2c21e8539c762a4848791e857ca9c989f237a957a24a0bac194bf492926f94c860a36a506f2ea6452a9dc33d)
(k 8 5 14 0x1033d137455f21330d41e3b5d13d14b1547894ce5df3304ea057a2f4a68e54a2368308f43e76a770c6444877a66894e91b43487bad3243c7ca754ec909d44838a74b62f441d7a70a748093370a943be7a3e51daea644057a3bc77ccd4a236bd539014ed54ca24abd28a112bd9bcd63222421aef44a644ad127ca747ca9d924f047d5e7623d4a0e190a9470a74de28b07266528a5779334792c8d9292261b5309da66a3bbd5f7089d3bd833d3288a8a78693192c3c26662ef648c11f26086f80a651a4f47123a89294ad1534dd1f1917a2f54a2455a4dc9ba9487a7a9d99953253570e18aa22ef538869c44cc864061e8f182ef4c9944543855a4e89937ce61e10d4ccc5dec9209351f35314b3e8469c55a0e2f94c83ec1cc14eca414a38c5444c351132886a25924351146bbc9f13)))
(br 95
(k 7 5 12 0x1fc8eccc3691e9987f3ea74274b62b50b15a242f929216df3294e9f64a1455d4ca4c42880922bd33841902bd1f4868ce9911b3985b46c444b624ce70d409234fc48ce71b21a8a99d7a1fa08f3c9d4a89bc6b292161842bcfe2abd36a4440929102bd0e66d37a764a9b)
(br 60
(k 8 5 11 0x27485a644c82067a9d5ea9c4e8f913b3d9f8f92051e252f921a1fe7ebd539ec29437a4a6d14f1d5092b080a4b0f299fc3e931434ca834c80de8192a847086f1ed1aa705f8690d408533f890be431a1506999eaec409233a8495f26d0eee14e8ef27a244c6234da5b10f94bad4e0fe3e8f91f2859e89ea0d02bb083c7447c350224a5ae1b4b3bbad329326e9090d135013b8f90c637aed021223986da691da1bfc369299e86d23b4390c3c3fe3a8d8db79538648914c9234749eca5020a34d27b294ec3c2d91d09339be4993b829c34f936a3e4a9b)
(k 8 5 10 0x304478c94c88f23b0f53a7407c9b51e9d929ec4e853b86321cc3ba649d50a4c5391b1de50d26674c8ff1fe6d46c408ff107759991b9299d42bb0f9928a4a4a7f4c8993054e284f60fe995d93c2f45ea4a554c9074953a2647c93a6d47894a44466869d5395f3d84e9fc3990a990fe274fa4b0fa3054e7b04c90a8126a4f49d949b51e13b2907336a9c4351d40a661eeb1321d640a650a3acabbfd824e9752713))))
(br 112
(k 8 5 12 0x29c48d361ec9b17a909159ed354e7922e4253ea311da1a32112bb0994290d295128ca2e2622626e895282ef4d99d2d36f9132a98a9a434d0ee997fc34989431328b8989d2464c5069ba5844c85df1d3cc3c368a69b5f25b63a13aa74242954e84d4c32e0e5366ef99e853a13531335693a9bbe47cc5429e322b465ce5f33d112275537ca331d8991513a8bc648e82f9153a3fe6ef911547646ef51a844c9161ec792122263a4ed1186a2e2627c3d87b3ba740a73dc74f29315f3d9452770d09f86ccd128b9081de469d244244f2a72641ec3dd34f29b1322653ea31424f8794d90d51c55fec9)
(br 117
(br 100
(k 8 5 12 0xad4749889b2629d92be44dc5443d092789926cf2212a123a1dc41e3a7384a64fe1534961e9b15f8e95f4de12994588489980909778bd45c9bbe64a794ec844ea4a23a9d132794993723a9910fa18ad92a7517130bd4a53a09d7ccde1219c0df0b9b839a1491a3a8180ccc42e6f0904250a7310a9d5e88ea14252572672339a7503254d9431298aa720fa9d92cdc4957a4ebe44ea761328126280a767f1d45afc8e84cc74489214cca494a124054b06580c8d3224a4ccfe2e9d3b91708d8eca49b880a6e7f5fa7516a3)
(k 8 5 12 0x46c3c4090d476321edde2f5178782a743a6c948c8991332587a86422641e64a9394c234f20b7374064e6f24a3a83ecdc1f66f25426526d04ec961e275099baf4a1827c34494ad3a933350f226e2abd0ea2057a1d51a4353a1e5094cca66e8b5fc2c4251e45ca1c24fe2648bc84a392826e4a4a67f5311337899d5e135f27e1469d27e49a3e4b179e84093a792727f24a13b259e91d275473f040cf59651a364611d47b044e94d8b974b59394a53226494d7c29c9d94dad1b1328624e961973d8b9e61e0de234fea10fe25247cde4a9d2121b47d2064a03cc2e6e91c953a9b246448570ca496469d4c8448653ecdcc6a30c621735099534fe26a85cc6875d87850e427f0ff092424f4fe0f2bd92d4c8a8409e64b0b9ba2d7ef9))
(k 7 5 9 0x22a2433584bfc4987b4551151829dff1550c8c4944a54b1590a230f13a4c89d26646265161ec449e51126227486a651215b3515a6d1335f88a2e26265092121ecee9d04cc2c44c74f293111274f656d0f42d1144a2e42c9))))
(br 94
(br 116
(br 146
(br 115
(k 7 5 11 0xae539ed029d0ce84a56bb0bf05d0c329434d2b34c87111e0d4e3190bf2089eacc1ce7ac1349953a083bb828a3d8254e826f04fb04db350de52e821374f9b66b3d1212e93fa2cad4a8b040ca4da29486c3c290e20cb29368b3408810cb455290d1656c528b332a2c4588b329c44587137a053a9b)
(k 8 5 12 0xfaa907f14e34a3c8145a9427cfe27d164d89fc8d771105d176ef27c9489c9b58226e6d9aa3d4a27c45a95530b099295162a4a5a586f137a9937b6d2e322ec8b4644587b94a6e220fe174daa508b52899296529b859430a5458a5b6d2cb689d2ccdf3d12b4c854d332352c442cd3a13a5995c2cf30f13a0d21fe769d599192629911f98a7c506521bd414eacd161324dbac3ad524d8459326f26e8b4108b54a7e221091aa4c409315150d2049bbac4c6aa6d4ca2c4dd16a90ca4ddd61c44c9fcaa89f949b45cc8d260714592d2759836a3e8b2868fa1c8108f47d16714da7616bf))
(br 154
(k 8 5 13 0x1fcc11328bc044d87324cff090e627e8b4088b14545cc5521fe8b11610b45d1485c5e62a93283fa9c538a79f99c8bb04988c15066e1fc47a7e224ec9f11f0b4a62e13e6d45c33a9a27e62448909046d40d75fe8b5286d1166913660c2445c36a2e626546c644f89b94ea55d8891b4409124fcda174d9212a71904fcde3289c2444d5b330a22cd36548615692b44d1a551521bd0111f414d9944cd4126e226626590933217370c19b99c7f93e6d06540d1632a545b9c0c2932a442d4349a64fe11f3739c1ff2199d5422eb340d044d9d68d07f8c91f858b34fe222223ad72ad9988f234a90732e4da9f8b9d4486622632173890a2494cdc2634144c7e16216b32262242ca08d254a244dd32b38b99516bf)
(k 8 5 11 0x24ee7177234a42fd3ac08697fccc468a91375fa2e163feaa11b2339e127513e21323b28ef8588b2ed0b8884dc8c58493a76670b117115f844d2706f5dc8d336b13791c25cf4524e13741988c14c44ae528b3a88b23e4c53283528137419891f14d98cde8a992564a66e8fa2d7e12b52ca44c8b98588352cc44d840a0d4a20d4f19024c8332a648c86544a2e62bf7f8690d3330838c89f13ec19bca4304814588b08b53c644e66e2a6a08de8b8ca0e1ea58b8b94341066f99826e17314cc9c1169d998999274ccc68b292621363552a0e14ac1418bb9993b539534dc5166f3328a4c49b419949994e4ee6ea545c65cefd)))
(br 95
(br 117
(k 8 5 12 0x4310b86a448590913792be53a7f222112434ea7c22325a8a1224a875484d66f091724dc4de026f328e22670143c953a22a80901afccc214435235127667274f9cc26665868713e839e6f01b1840c0410e4b0d9f839c9491a17378480e72340c0494931406131515339867204849ccfa22ac91cce3252461f64a2472588a170d489014cc86a030910e214ca2466f38c953a9b099d36422b543849291364cc3e22102446273d2533127e9a9f220507a9c063a4a53715280a04063a0aa4ada7e221533785ae62a44c4ddcf0921645445653399bcce1a5bd532029d2e45be1b0717213f113e67f411324ea5621329998426521c53b33ab88690da8a643fa04404ca38a767ee722a8e88e9ce22446170f0714c909998274da7f7c856d4c504fa454e28115298a1a1b5f265098c04ca38a745493ab985cde4a8b)
(br 69
(k 8 5 14 0x9ac242a6664dc9b8c31ba089b40c5446e6e7c837a462a061379159ed04718390911aa091b9e91bb0c5626ad1fa8d88f8a84ce6e8f19626454e213785c240e71b41bf4848fd999333989b44c7147c551331041a26899a891266897e89ddfc999028914d1d6163f94106f47a455a1527f091a6c2d133727a99846a455b1306a2b51a718ac648ea2622a2b66a7f84c342648ea74fe4744c944276ba8942e7656d0b9b91d167351312633d478ada3d3f1599c048d86d0ca678584305b42c431aa4425715999cd3e094292164ccf980994195f2714c88583786d3a90499989228f07ccc4863088989731479955a0e69b20e4ec37a64f9809947c9c53b25)
(k 7 5 11 0x2da74959cc425274ca0c4050a4548a8651cd07311153393d3ec642b9234753a4cc06824d48583991286d366f1526a9d04499e165ec9b9378cc2d064fc4551285cdd0780a1612212a0944610573386121994404c2711f2204c246d0b1cc0a4f91b4ae673e9150871b24e8f0ae7338a441947137a764a9b)))
(br 115
(br 60
(br 146
(k 7 5 13 0x2127d1022e909b2cf41ed5a4350b0f1027f0fa194baa515a911661cdd61030905f3e4e23ec85760737c9c44361ead45a6446445a14e222c90c2c505d645a9cfa9f0e21c4f627aeb53a74399218584e95b3d2d856cf4f61f486a643e4399043890d0aa71222823a93442a9ca2ad45a3c4c51e5293a14e9d10748a7d6627448a429f24694c25d6b9)
(k 8 5 12 0x8510b0915a5288529dc33110b191295c8d311e510ff46d4a8914eb998bf44ed2b4f8a7898a7026e4b45a3c7e8611ce36a726a266211f2b14e0519b92cd347cc422e371356c54a2913166859884490721112225669d1769090a9922648d1345522ad848ad2976b1949592b458b959a2620cb990a14599161764595d1b1553c344c95a18298a9c568ff44ccca091b2e64309428ff5289fa127b090aed330717609f41c845dbfe121068916420d13210653da054e8586870a9c29c29e2685b8c645066e1febb12b70a328ba687f90420e328b8d8e128295c6c4c48345bfc4dc25cad168f4f88b057a0c6d4a8914e26e8b478145a68f98ab62b3d))
(br 137
(k 8 5 11 0x1321f485548e63b0a52589d2e9fc52a368308f4887d0fe48c954a2b7254e9ec9590d15a91015d124f3790f53a74f6b32863284e8892754e7313a13b253f88090d9ea74949054e7b87bac29492d6eae574adc94ba14507125115b0cf6675728a948a510651929febe20f1913baea661c672ad15b2523292d4c56d5323b57538ad92c361e1950d11d9cd74868ad309379e8578da9c1924f62a8923a4d62aad9cccdfe8b)
(k 8 5 12 0x2754e4c5170121229d0b59823e030b26e205071b14e98994999c51719047cc512535419e9011826989b89f998b45367a8545c64fb1502253e752328584c342824ad0a8f2570f4587d11e328c28b528731c4b94f90f29c8f11e85c340a30946d0a0c4fe7d0ca714c8f910f75a9c4cacc0caeb53ae422cea20e8f14e7f166a9a2cca714ec9423aa5274a589da1c3d4e264868a5266028b4789d26422d328f0ca1fd76495334584c994c2a73890f23ca5a1e7f8f9214d347a944588b50c39acd0a9f042c261a14c41cfed313eb30febb92a64fa1337f97c4e93223c9d99a130128222c9d84a1a22c99a962b3710f3991b21b0f5d89d93ba6a376f43d16a74489f0a742acc4eb4d724f)))
(br 117
(k 8 5 12 0xa719e77ab42253a15aef3994c4cdde3bd3a9b09d4493129b2ba59150b9568ef53c467a7907b389157c93722a449cc80a7444a270d4384f65250c49cf5732512998be43e8859f489216ad9b845e7a8927a2867b10a8ba0ab48ba2245e96a75cc542b695a9e9b0d3cc3c12790cac19c4c8acdce647515089c25151178acdce6ad988a6a6d1510a0df532253b1d15f8e93a9bc849a837a647d8ec4e02202710e69f0791fd261fd2b3993719e85548734853e7d0fe45909213230f245e433739ab4878932048ea740c2814293b2343a6e4ac9)
(br 119
(k 8 5 10 0x4ec16cca9b13670d2c504659dcf439819cf6c12a67b190da4e9114f443646224da4f0fa5b60a344493624afd0406668d4da74ca2648524429cf673133469093f50a9ba5b244948d9144450a549c57614ebb4688ca1abb878428e6992444c6569364c4c1f43ecf53e4444ee7a85539311230d0e23295b256490d0f64ee7b1142e1e053c3cf71322a889154941665b88cee3248cadd4c9987cf52622aa711252a0c8a91153889112a541cf454d4ea18899ec3d7679)
(k 8 5 13 0xb942c54888650692ea1516892129b0853c842a9ea6a50b64a53b13142c348da77212233d45a7c9a9f24d54a0a77e88ca9d82bb0ffa18897e90728298bf5523fcc14d498bf54a8b17626b53458466a68b52976262a43f4ca9b1123290d3e582bb4390d11da5bf44ae1a21a7b0ff43516897ea1447d1622cff9887b869133e6564de331514345972464fa262b97ea949d3cc3c94822ccb1f4341ee6a86d650e24c10a54e6a9d44a2c5951622d4f0d12643516ad899131312429f44c54296651f5821e4834444fa26454a6d56433344c348683a9fb5343a6dfec90ea2874b8c88ca7e2a27c041a24f33d4fc562e137449e491ab6123fcb921c56c4c43a26113138095b4104ec7c8744d722831380c5dfa257430a589cc48988f8ac05f2d3))))))
(br 82
(br 126
(br 115
(k 8 5 11 0x15a4ae3b4905f116a769870a9d73310b9288c113b413ec948d89f15a6f2d9253d892a744fcdc70a22b959881262ff07d8d86f27e6ec1459373d172182304eb412644f676a692ba0c3e4e4cc45a3c458a79acde2a26e9da9c3fca1b8845a765107d4f9d5021bc3b93737a2d53418c89b1373b1373513a9a84313e7526e9caed034192ba420dfe3fe764945d9b89bc96a246498a644dddf258d877a2c3bd173509ba3741779197f9f5822333b0811fc20cfe9f9dc9572a3)
(br 116
(k 8 5 14 0x8f27c3faec3facc9ba2a2653798951304479725124a9b9374c6766522e4c5362e5168dac83ea5656a2cb30bb50c944e916b92ba5763e98845ae4ee24b394da0c4186f06537a44ee28502cb94925263292b492898b2e5222c939be6f2ba0c3c1fe2e264949699ac5e3e106999887f4c44d62f1f4491f133311322462f295055a26e9926e9ac9446a8e4dc8f08d949be1f4195b4ca0844cd50623ea745d96282505432b15b19646cae83311061f4a70fa77658bb20c99102a74d87b1827d136103419ea0c256cb2c8574da3517298783ea0c46a1c116cb8fc5c1f53e26e8313ea19e88146a9c4684f98d0620ca12354e1834b8bca453898aecca3fd0632ff)
(k 8 5 13 0x65837a1d1651851d0433a1c2e9f50628c80a0e3a252c124419a9c6794e22c91146a910e9b32d045d94ea1176131a09945dcdd162ed4e837f894964899bc6588b8994d518a743d0432e7e27c9890e6f19e33d46226268ba089f21c4ed131353a0e23191962245cd650f0f1313c87f065659e67a50447c7d42be6261322e5173120241d724d89b4189ba5a1c9b8ff4883bd04f226a20cdb37305762e43fe627945c4e1e15d3e51229d73311664a487a833183a1c47c50847d055b35a487f942f91664dcff4494756d066313089b4931257377c88fc5d1b3d84d516ffa09311f36914b7c8a748a845987f508fb414394114e28cc48bca446d126f044a7e2f1f3ccf5a6e1)))
(br 142
(k 8 5 11 0x92ca49d13a568cf0afa1d3b019194d29b4521c21ccf9e8cf89c06328d1f243c485324a61ef9409131297cc3d1ea1092ceca36781e4df4d0de8722653489a2c58b2e7e27e7683888ff28c4d883589011534113d0e46d468d0ff46e42a1919290f222c459e5731187bbc8d84fd0627b2551ae60223c44c6c9986d53bfe9a1072e682262ff222b999c844ea4a418274fab9598516236530517132328087d4593113b19276b9998b9065206cf0192a8cea1467fa2489ab492848e4247a868a0ca8b0caa3257237fbe4a2c0532e7)
(br 138
(br 115
(k 8 5 12 0x22ca32468d0ea459f43a54e4695f44445ba4fad309cc4c1f516e9409528f24a2353fae8e9146494e1ae9f4aea36322462ee66e114b575d292cee7a08d5d9fc4d5de1f4fea314646892cee7a830de9b26a2b9413f9411be764449aab4ea8b3293b10b9c9f41f492ba4b6494a692192885a094430a167545b4d1f370ad27691cf49c8a928c9ea0d0a4dc6420d77333e81f6221e642bb5389ece49e93613d42d066e7d0a729b373e819d065d0533e9e444682d39ea245367a89ab516ff09bd242ecfaa38c87d102508813eb067a56841936b144c4da627fcf42844dd24509b67a20c9b58d354e5044f5829fcec1473f14359a4d364b1b)
(br 105
(k 7 5 9 0x11f0a1d75171922221caea7e2e0a5d34ba8b2261535f8f9432a4ba7da0cf44283fce495a267af911a15ab19b846a6f3d6593d9289f13ead32c4f502bb539170fe8d2766f45860cdc23e560da54d2d2b9bc940da4f9173756c5e16e9)
(br 80
(k 7 5 13 0xa5b2c15a5898c8365c8c46867568852ec91a6e673e8ad534c19988dacc60a6c3d9212b5663053667242bb92c2c18d361829b3387b5d84869a9b9994eff0b99485cc3d17b1982e92463688cca576465254dcb91de2e632252bb26e4b6385bac8c93727cda4654e4648da14fa4e429e334d0da4dd3e0bb4d4d6833d7fb844ad259488f9b87d0ce9b8bb2ecf5c2f9)
(br 135
(k 8 5 13 0x36ba42c57642d1910b779d34b458859d7253a5367d22274ab4708eb5b4a5ab62e2b4ae9f54b07d2cd0e2b47d22516e985cdc22429d3650ca1c4d167d8cbfc74856616b3449112227b12156d042435f8891175a243eb8516b92622828b0ce17341459f6327c842c2974d70c64fb297785c9293d8ae995626d136b29527d242253193688b102445169b3ec2dd283098ca56222d0e48c22d735d88888a9d171969b87b5c99c9487b5c9e49b9135ca2dd6048ac62ecb2524d8ad8b89b45c2dd28d)
(k 8 5 13 0x26f010ce12988bacf6405063053619f0151bbc4f67e2e62e4de16e901e6973d2eaba21c5d538675044293e48490ae6828b3e860b845188753bfc1171b708a0a2dfe0e145a269a5d2164a64a6d1162ea4646ca68db29708e10bb4d7f84b06758b3e167d7788b29a949b4259f5d21825895b4d29b2309b48c838d8cf53467a36b58f741458871034d53bfc14c2ea1d164a43295b4158c2c48e9a1de204f2b185bac949821073745ba51b19)))))
(k 4 5 5 0x252ef1164787b5cb9c479cef9))))
(br 86
(br 146
(br 115
(br 88
(k 7 5 11 0x1fc38a146d2528691513af91b4b633cac4f89113a511b6524cc2c299322170f4993e27c5c8ca7f13e5b1292527f3293a9336b4c2642da4442a4cca1f43ea4c436164a4b6770859f4eed34eacc3e4ee9b03bc543b877a6c1bd3649ca493a661a6d12698be4cabb)
(k 8 5 13 0x9b0fa8b27442cee27450d1e613d8530a2990fa6545b4c0eb2969ae41944cc44da7ccf44ac389b44893a13b2911f113688f274fe7b6990f13a7b5989d3252619c4e911869b4a726a8d9314461a4eb25171304512cee544da129509326d85823d0a9f0917c89d3a9b4b609948929499943e92738871132913b84891da09f5269d5987110b868da21a412887ecc4c238ca436a828ea121e4949de1a990513a90d252a0c5486a64ca4eb244a66a1d535478eb1d75326e1fe7eabcae1b110e21c41febf13a5838922939595f133119b937122053374c9fd1e2263ba44714ebe516bf))
(k 8 5 13 0x3aae6431119e48d1d4c8264ff377ca84a09f248c8b90b87cdce642d211239fa849f8f24fe2626f3390be53ac926e0e247b3e3a069a8d4c54a4484a7e224ddf2444f91f2245378687cc9c9f0ea7f4ec2d6621a4ccb94f84cc86c75524f9d41d53e86a66a71113a5c848a12999bc2c5069a4e8791cc54e16999bbe516bf1624dc859cc90aee22166b1163370878dabb58c54275622c646cf5089321629cf68b1262233742951444a89218590b88acceb459949190d48cf23ac7592642b3e262565999f5f0f30b909cc89894c8d6222690a844fe6a1d61ab13b87b1232981f4b6b13b83eac4f6cb2429367a7592ef))
(br 138
(br 115
(k 8 5 14 0x13d26e23e92b105996d26bf1261fc8f69c4c5d9362ec9126cca0f254b4d1e6f01b57f3f498775dccc4f9761b4b14d88d3133f3246494957c9f46cd41df61a5977298687b2ec5fa4c5d8bb58a6dfe52c85137299117487b89b4d1f0913611f1b11a74885065429b5625b698f926c4d9b4e95da9c2373121209dc1cc25a666bf988bf07d1457ea9a0ca426f33548a0aa447a26ce2668f74c44ea2fd137c8511d28e909948e9888a744ce2d30c220e65488f98487125337262ff99afd1a4c451282444369413a941328ee6e11154cc4adbfc4a6630938afc14eff9d8a78d95514f1ba0c4d928b)
(br 116
(k 7 5 9 0x6d1375fa2c69c5c4d9a634d3e45a1a2129127c34e6e99aa45fa325266e8b9aa344a61e284da2ecce2848d13747d36120e67d235a6b117645c9b3a845a7c9aac57e14e288ca930b984a2c4de123aa3da6116d31168388b99aa51b11)
(k 8 5 15 0x2871d1222ed1eb10a79e89bd04a790c4424e6621d521228b2524a52247c2e49143d2d37a086758d25fe0f28b29633e66b18594129237ac49ec461e26c4f89f4d9e41be9224c9b99ac6468d2164863a17713468cb08f37aed6211e49b3c908e623446cdd762c43baee1616649c8d9e7d2422ae775d8abc6c8f679be824a489a34479fe27c30937a0bfe32b184a845fa465390f4dd078b88d32446a170d11ab922e22ef9368bf5cd8cce2428f242b91f33723a50486d36164ddf22fe2223c46c2eea17247c84c33322283c5c23df22e62226d3ea73c84dd627ca3c9193e8d0cb52d139a8b19bb240fef99b966bf849113e44451387a345ca6e13eb910b5ca362224285cddf2bf17e1fd0b45c8b97e739bb2516eb)))
(br 134
(br 115
(k 8 5 11 0x4a4c90e99fa27112229138422c794457e8988d58893126911de1b526bb22688907445228b32833c2c1b4c93f8ce930de898e1226a2cc5928b0da0ce65498e945aeed69911d3a43a6467916270932445138e9968a27691ba46521e7489358dae6a1118e9e43686d49ac50aa70bf51e464c5928e9c23a4a49d213e74c8e6e1634d98d14ea0db3729d1d28a89b850a136c92ec48848a2d26bf09b5897f1b08d11a7558ba66b09)
(k 8 5 11 0x10a24511438852133f33d628786726c19d967911146e8a42ac6468d10e8888ea4e4232c770994387b49b3c3a9364989bcd612b14e87b2527942d134444ecea216754490942d1159c8516c90bb1dd322c50f163231630b065ccd0e5883bd4e872c64711469091274e66e45c2c588ea42c46d751623a8b89c457eeb13222d7e4d43dac51a0b35888b2c51b3309322c21d663ad162cd63375fa661628a24c83a2d72bf12753b4e22e91528e91d258265966d2a43da2ea6246536529d14d999119da2c13e99a29364454d45bfe4227e931351dd0e49a743d8892127baa87b222ef9aa2e2629c8994d84bfda6e1))
(br 126
(k 8 5 12 0x2842752646c44bfc2a4df1145b248899e8794246c9306f88a2c22dff4b64a1c6787532652192b38e8c911b3d889e4a2850cae3a132d303aca68a519887ca167a42c85a641b6665b1221d52607da09d485a653ab31f29c91b449119e91d8388d11a551d4264aa504ea3ba49312da2453199c444cc6c2247d3ac666e8b5fb9c5f9ce3fc9ba8b2785893cc445bfd1a1e42fcc349099d24eb459482351745afc1fc44a2c9bacd7e132b31164ccc5a70b13394b9e6ae913a4d4f99b80fa9336a74555fe4d49ad861e37a2d9208f3d93759d5413a7f5991d11e7fd0517356987ccdc3d90a29cff1bc4d5130f45b244c9313684eae63a05145a1456d3f1fe8b4496735a09312630f2834b1173fcfcf6d3278f91499c9292ab1d8f83b9269d12637a143d9668b89b250ee1)
(k 8 5 12 0x14d1fe2cc49cae42c919e4ac58c65925f8b110aa1216bf4784669acf20ebf26a50c438daa1aab253aeb0859e83fce34d10b075fb9c898bf9e88b8c90f0994588b89afd1e2e444e8a28f13aea1e4f6468d11b95a262a3138cb25de1b44247f4987fcad3d12b7f9c516bf2661ff333a875ccc7fa2ebe116ff2366f4cc4dcf1104ca2d7e4c422e62c9099988b164cd53a1322fe22116bf988649328b89bfc5fca5cef908f0fa9d06fa2d9e322530f8982ca1494895b3d234ed5443d2646d171364929275237c88f1ecb31075ca4c51cea8da2dcee1)))))
(br 126
(br 78
(br 112
(k 8 5 13 0xb926220696cb26c9a91fa4893a526510e26c51a2d13355388706f19e6a891469aca6660f7350a79f9262829d95f9a90f9fa25171304fcdd12a380b24538a75ca7a2e499879b3c0453c3546e7053a26620db175c88fa9d179e880c5c4d6831b131a988ba2d734b1358b8814dd418dcf50e1127f05966a8e9947ccf516a723a0cab31933f9ac5c23b554d602161459013b9373fe7b3544d0626d3043aa6aa37839cb39c843aa63b551be66083c7e963e66e37d145067e37cd62e0de26b1332acc5559642a054ea1)
(br 115
(k 8 5 12 0x21b2b21a80c9c9dc749f966518a34d4465471d9d92b4c8850a38da66f2a704c903297488ec650b5f8c13e47c8b3206523a4ea5b26526080c74fa5b51846ca51d13b20f45948c12fe3b1945ccc9e91d133011125387560c654611d3a83aa6cdea10a226c24cbe7d3ac6422e32136195167515293a663b015f81bc7d408409be8a752529974d042fe6a282142c151c740f6a751b267607726c32a2d7e304a751b2429d46464e960a06522849f94960ba43bc779f582a301cd426d4d92913e59d24fa06d74acc246530723ac145afcea12646d46c107d51886995170710b3b9417485fc2cfa3a50d32acd324a54528b3f28ca09e437a8429c8150c75f325)
(k 7 5 11 0x24b4b328f2c90449431364c7409145a363214e26f594a61a8ca1c8cc4d92ff0a93a840b045fd16521128b4c8a91d4282d3266bf5988160840d068a34c3c89f98982bf0bf43cdaa11428192ca444865498790a2a969132ca4a582a9be03415992512b3bacc8969a6616e9)))
(br 70
(k 8 5 13 0x8715251c54899731d0a09f62a13e1f546c10a143850cfe3aa714e28c4f90e7511685548bb60d0632ff10a1467560887136c1a08a72644d94e8787c449488d8c1868a715253a2e32ff136404cb59438999824461a8b89b242061a252a75c84a54eb99e9330ca21a6d132c1ae89bc64264cb0199a2d7e1fe225933b0ff8e9312263699102252a70f68b648418933ea2d835d089988225ff318e8648819bc043057689102a18a8750c945a16333351b9c2664cd431594853860ca667159a860941aa9d4304b98b9ce3051f0cb175fcd5fe0bf419724d93750c544d8ff13645afe660b94ed42d31422a6b3378bcd444a649a85fcc48b548284cb3560d0616e9)
(k 8 5 12 0xa30f30f1024ca8447e321f49910e8da8626c90991f3251f4959333d509115c91d0893f881265431b23622e322644fa2e0220e9913246cfea192b248d87b0ff1d9dae546404b92843e90b458224ea8b99973111368392b26f1b4cc8b8c88b26645cde024d4a192b2436a2224c8b143317f93d14331496364061a995fb9c7388b28c3b91b8388b28d12996484584c444c4e3a8b3ca9c1a516d30891e546e75c83fa2a8db9c1f62a8dcdc475317c91740865c1c9b43895a05474b0f654df23e454cde62133538e8b0d0499a6e7d1461ed02a78a91b03faa683372ec8d9371473f2b8bb7ca643e66ea79ac4d42e1)))
(br 115
(k 8 5 12 0x4891a1ed92839d442b8442cee1dc7f5190b4988d26e8095544d226545846cee204fea31018ea168b12b2b90b2fa4ed617e85a4c155128b64a648e84cd44e9137379185994451a3622516992e50a4fc9fc752920e22c933eb24ea1bc93a5248d26bf0e1448bf17e6f4d8bf12270cfd171b9ac2470a5626e12242c926494a8b393289f8b39ca9a4cc74e1428b346c8c94d0693f8f73f64a8e6aa70b3ca5324dd3b41d232776513b1fe7e265261bcbb295885fc040d2bf808748e26f13b5f8e361949d41f5355992928a043b8759dc3b9fd4642d261d63ae566545a66aa0fab11468587d288a32cc51bad32bf17e1f8b3146eb4c881202998e823cdeb11d69914e2c5326594e94f20fabf0a340a6c4ad265f14628d3644cfa7b05f9bd3609b40afc4d92949ac5213ec1d9325)
(k 8 5 13 0x65865ac63a21c9a8c1a6c24a5a9dfe1828b85a1e146a71969991a34678cf4fe121cd3233c7b1321d69a9c8b14970a773e8899cd2633c7d0eb290fa0f6654693f202609f4ee871124c4898ec4d161d43e8eab10ce538de870c14390958a34484651be4a4a40de6594ac43e86f32a1d82774db2458a522054e1a4458dea6c74328b18ec3c5c881a68a765c8d1a23a92c9c92a52a32ae5564a94a2d7e26c99117191222653b929254d9292455d08b4c845aa733116a99f4b994c966ebf85bac3a8c11963d93342522589d51a246651d57e116910de3884596737173555f9d41e4bb9d460c7d7f25129252d392ac4032ca6ab270f29323e1d6652366e8b5fa6616e904cc8d964843b9f49308990894c85133ba2c43832c84ee9b649551134584c9f596c910ad30cb3b99269d35fee1)))))))))))
(br 117
(br 130
(br 134
(br 76
(br 145
(br 79
(k 6 5 10 0x7a9f42fe7f939ac4686f488af1dca793c368d643a58a72d4659027914e919387907d5f8f26342a6c0fa770fa6b5fa8c29f456e8dd1ac4da9c1dcfe359f57a73)
(br 59
(k 7 5 11 0x53c26cbf90d1d45129608dd0fa9b13685808469aea33f17e4049aa8adda79611027d1f29124c53dba9b9fc9c1bd3a315f2858cb428f538885488910fa5e9ac29292a6e7e21725a7946a2274f94751306b8eb7582536434b)
(k 8 5 14 0xb51fc3e9ca37502a30da0fa40cfd4648889204cb57a6c8ba56518a29621c656530fa571461f5cadd4988715e6f4d87f22e6b1222457a3751a4a4cb72a6c5a9caa327d2c3f86e9123e57e815185e9f48bc3d2613f2aea7279ac6f0a3afd0fbd8a71466b081a6b741ad027928ebf9fd95372722e31865395110fa794986b51890c746ed1446e4e46af43589387d2d36850d64d9113c91a5a43598d172962f51b2b87890d845858b2b0f962a6c44936b51017286b5ea367ebb2562f51a1127f1114492b4dd1c95a9cde1f4a8d143e8bd44a3429cf217aa78b9be9e55d171eaa588d8bcd49acae1e73)))
(br 137
(k 7 5 12 0x9bc5c770c6e72ca9a94912659d2e5a4b48923c599be4f5f26e4ae8a11b375d94739c46cde722b246af451a04859de96af0e6584c62732711d1e5274b3b937458a8927abce40ef519cd2dce52d2bafc3c58917a88439662a22a31d6ec9526272890b19391b61126778bd2c0b159c464f5f1988587cfc608c12764e10b1d9f89121685438428fa63137279fd4610e9c8873193785a1516bf)
(br 89
(k 8 5 12 0x2147110a4e8c127485a29044293a7d10f4acee0d677938429f64a2760ee70a2b04216964f9f858c761e2148b739943769652d1b11d39cef275e873a56a71465ae6e16361a590ac12f89b1832b24e83b9c95a4e2f48ba16770f8c136d2d3e4dcb493709f3bb793b43a142c2a79dc9c3049e399174950e27f173bd2e1e7902aa1e0cc9c732728b03ec8501738f943a157a09cd14cadd087328891347c99455a28558eaf42fa743289cb74898e89dc8449cbf397a86e9e487a2a15826f1820d72543c1dd230b9c86d28c1f57a910d61bc778586f07d6e9dc4f9123b8aeca9d93828e4e22c2fc86568dd1c0c131d965628c879d9ac909473b8771826d93c2d0abf)
(k 8 5 15 0xce458734e4eec50489dd8a510e74e88b9c8a2a74e643d0a1cf0f51488877949f4a2dd242405764a4718388f938854589fc4656304a6a3a32d630f8b92b22e8590f4dc9c304a6c3c95a527f1e82e9828f39d2cee790fa43e4a4465658927095c964e584a89c43064b177c89158d2c2c4e2429015d8a7c84b19dc3cf2125488fe0ee5dcfe1e4e521959214ac489de4ec573e0c49e2e26c5a9ea8ea249cb165624a95e0d5f24b3b13e3b89f46c5c4848eb767eaf83fcfc304b523add5ae7e7727e4e1f49f16a8111d6296a778b8ce96204449395dc5c4d837512c14089ac5c8545dce6e07f9fc1dce2751d0d69f272116dd29c1c1de4e428dd214376af27b2cac4284970727b2c6d7ea3))))
(br 88
(br 62
(br 89
(k 7 5 10 0x91119a889b27d2c4d8bf7ac9c4889169d848ca368b8931a6a37693f20f2720e658f98bcac518751ccfed34e9c495873137276ec44498d3518d3488930d338a8dbb39051d844f9472b698bf19dea1fc5f11795a7c1d8b649d2b4f9bd3a85)
(k 8 5 14 0x18c2bd362ec39ae5220e6cf24e4ad1739ba53a0735aa9c33cf674a762614e910e693a75a634c9d0b65cabc22e9d879cc479babb498bb11ad310eb50c63386b27abc33844d2b238a61a9c4a49656acf51a041ccaf6e88ca434d24f110fe3b64e42b2cf21da93b749086b398abc4476c1e4e79518dd0734e92b3c9611fdbb172bab510a6e92b1bc3997ee90e6a3b75734f9187b091cfd2b4f69a1edd21ec9f4b0bf969170b5a6c467a732364fd3d32e463e42d67f1195a14127112f93b0912fa4c446be44526a79596110596276a70de2f106b72713daf853ce75fad842ad6764ee361cc39a9c6e9fe2e2374f2b72785ce5a69f))
(k 8 5 13 0x24c3c93a49d0a9f2364fc3c9d432a4dba1943f89332a444989e8e6d33f94c4653d42865399bd3ab31ca4881d4fe730911bce69f4653a15e9346879040b4cbe931bd0ab908d408468de8189a3c34c4da368a4897212b5c9e45c85ccace651e4e711b412769b2ce2854f85c9c4524e2730da911215f895a0f453889ca8c9332a1566ed28a24d6647502126d3151609193cb745982cc44810ca7369a44da28c535a69107969c744de7247448c9c4762e3f922650fe8e86f48cada6e50a6b4cfe12727489b51a08c9cd3e46d666f1214663a1bc9f7a9c48c93906f9ccadcab91a6232712329136821a4c4994687126914091d24c4fd39b093d1b63291599950aa709b147392c8a74a451ce448d36718e8411234d9c50e4788799e939ecbf28c46a3a256cf253237a88f2ca9d020730e28153b4c129389cd4e0e2a742c8d3eb5))
(br 72
(br 83
(k 7 5 11 0x224399bcf910a2cd3ee50e62cc879ca3a47cc3c45d3f1b9e9cc3e9661f5024689fc954d7c84ecf23896c4d5ea734fc9da69d08b4e8c09e67e53511938b33b46f0e691a753e2cce508939a74857382fa4c4594d1ab90732566f09b2ee9a8d919390735ccae2639c89a3516c5)
(br 118
(k 7 5 10 0x44d295340ef578d9cc1c69a13f3f92c9c0ef2916711272889544f837a7e22853e89ba151144837a6c4a4823c93f1a73988894a72d393a7ce2bd26a1474d939279487d1bc57a36721c49f93f38895d2e4b290de1bcfa2bd1b39c0851c594fc9c2c92709f93cfceae71bc4fa3622b9)
(br 139
(k 8 5 12 0xbd172899bcd3089ce57af909caf5a61a6bd89c2c4457644e7224d136287f2270b2168b081a5a4d728d18a699f23151aa32163d87d24af91f249a172d698b9468224f269a267b3787ca4c3b9463f27aa68c5a890bb08f44989387b4c5c8c529a342e43cb4c74c4cf66f9384f69e1dc899f65a469fc1fcfa2f48b42d726f0f9a49260fa933cc3c37a3ce69d14d1f572232510e7714e8a8c95591f49eabf27166458fa16c889f4ee735e81fcfa3b87939af40f273a484aca27d92a75a61cc29b4b0ee2fcfd26b9468b91727313a44b4cde9f)
(k 8 5 12 0x1291a6464e6811c4498d33b9ca1dd3a04f83b9d460eea32723a53927371a5a4c498a6cf51b0e32d919cd3e2734b21566b91a65989f0a69b13eb327849a6d0a42ca4a724b4f29f39af47396644c8791ab908d89b16ba2569f2265fcb44989b24e570f11985849cae1e2fe374f39a2c21675216b36987c95128b4cfa26d1334cde3e48b1f27d0ee584fb4b26a28e6e34c5990e7fb7c6c3b8f64adce1dc7b1a6e73ec3ce62fcf917f132762cc4d4ea7785b4ca6827e96512fea2b09f41ecee0fa6d4f94721e77899be4e2cc5cb4c6f17222c8216480ae48a731a72707b24c899a66fa59392a2bb2232d3eabc1119d9f5a62764ae961f59947256859f6469f015c673eafd661766f91a6d7a29a771727b42cbf0f25fc4c51a268b0e618d5e43d364acaf899bd8b25))))
(br 78
(br 66
(k 8 5 12 0x3789f20af453a0e0aea37aa344f8bf26d164ac4da2c0ae73698aaa72c8738e42a88e46a9c6f3889ea9cf510b8d86f4dc1653f2353853a7c42da7354de2f49b8a04449722e4873785cb4c934586f27c13f272b89ea063ad323ab35386511d539643791a717cb0424e9f2889ba271d4581673b9bc6c59a3a44cf72729e2067e2253f235390f11b9fa76d307743e7e8726e878289f67f2392c0427d16535da22c45dc70629c73a3b2b4dc838b949495c1dce0fe5fcee1639598bf28e9bc6c875188e8e25e8794fa9e4721)
(br 57
(br 64
(k 8 5 12 0x12b33c959619194d93877b589394ba46791b4f8893792b46f0233d1322649cad211619596b9bc3eba8b067c4c4f97d82146cf27c4f97ce2b50b2dad661c54b4f8b3878698df6b1ee3643c8b8987f33c4f6fe1f69e4f5297aa7e4643c1bc8997d83570a33dc6c34d21af8f34d95a9c959d256c6ea6b0b5985d3041be3ae90b36094d7497c4d485cde37492694f0fe590fedd2b66f0a73f83fb4cb21f34929cdf3d1d246583370a4ace1735b584facc3a54f1d3c8e989c5c33d1643e4633cbf898aa4ac91cde3a24294d1c91cdcfb25)
(k 8 5 12 0xed3c974698513e879082395cc942e92d0ea57105d2069a2ceb4f13ebf928468ba7727a2d4ee9f3c8b5235130105aa7c5ca2c4dc25a9d0724dea6d09b5e96633d16652888b056f91579b8b5bd4ba6d2c85547434ea28cc5c67ace1363abd44b0467a2e144cf4587497c1db3d7a0fa3b47cc5cda33d1651116bd4984ac778bd143bb9c39e5639cee930da0f72b26a739ddda8f1268b2e84daf4269dc252f51eb513bbb447a3a4d447c74da5ec5c45e6e67a2d1a20ea3a172726aa38d38d90728e567b2562ccb646d2d1bb2b69c5c4669a3b4b0c95ce304909045a9de8e1b45a9dc5ad1e1625623e6b4d25b258b92b5660f4b095b4cfa53c8d3e71))
(br 147
(br 64
(k 7 5 10 0x28c519dc45cee890718ba4c69ac22fe4a5a9045189323ab392a6c0d73f6e8cbb090b405d219c83a8ca3c4e4a19638b4d267d14e9f81bd4f510de9b608a3083170572aa9c2cd13379f6c21f45faccac8fb139289f14e5a8de7b11a24a7f24a5acd46f3dc4c10cd6224f6d3037a9e3617e7d92accbe19)
(k 8 5 12 0x16105a8fa9fafa3ae918a1749da7cb33cc94449250a34756a893b86f1e453a253e7b20e29c3ebb453ae69a34c289f45985eb4cb31cae64b210a21ec3285ca4d1a7707bb8a246e82e526774694e2e1ecd353826d1a770ee34cda19cbd449ed6a27c7713eb926c3b84fa3c3b93e893db4c14f1d2e512b337b0423da60fe919a67b5e83fcfcee0dc234b6d311aa34f9662c2d30ed29c273daf42e88d768de7720e29d7a23a7f2eacc3d9a629d663b5469f3c84ae3b4d167250739f32b5982c9453e7d17a4f9073ba42ed498e706f3ba243da261eda651a343271))
(k 8 5 14 0x42c2fa7cacaf48d24687d344f91d5e88e9d48eaf4ef250f610b698d33790b769dc859f2b30af2524169a7cba4957a24669bd51b610919c5a61dc1aceebd92857a3427d9687cf43e87d74cfc3e997290f28996a1554e4a4d33ecac9fc96c28121e8388121eeda687710f7387da88a4cee16b316685b4e4b2110223da623449c3c8f0f62e4a8c74ee458b8b913e40b4d4e13ea31293bc3d6a0e29b2aed309a44accdec1))))
(br 90
(br 79
(k 7 5 12 0x1011f502bf0a72368b90c77288398ee4d468938873b11a4ee030b11a4ae76a70a2536227d3c92b56c4b5ea56e56510ae0827715c8d0f67585a3cad88d22c8b885229ce56a73881de4e572364311746d2b39a9d02d30a59cd7a1ac9f8a30f29b9389e9e4e7011a6a7469010e64053623a5953b045e8794d84acf273539c50a1d428e7e6b1293990b699f4252713997f1e52969a9d0323)
(k 8 5 12 0x12b2bee718295c749e91e8b10f4588f2c88b4dc60b147d9e81e4a67b22243d16339591d21e739cc879ce8b27e1461e7b44a044ed0f2521c6232b4683c87187a35161126d2364ee56e71ea8c93b95c7502d31022567346e3a03e99c4297cf6464f533c4067f1d1f4d68146c8ca38f2404c123a4ad96714689fc044751a92b0432d1a4fc73429c4ee4dc850bb2160243d674ac9b98ce689149a595e715ea6c1367d4750e0fa29e964d9c413c8eb3ce259468444ea8908d9b846cdc76710e239ca239cfa1c51b3907d448bf17f13808cf38a15160ae80a242b9c42023d38c74388899397ee73b92b1550706744abc4acf5388a5a1d120eb4b3e84fd134b579472157f1d07d38871838895786b2247d5fb9d02a3))
(br 92
(k 8 5 12 0x46912bd1026ea963d2464597a23c8b3e88b4484ad02d348d134283ccac1e50a22242af5132310a1ccc5214f3133d840880af5127f0b35e81e65689a4d028573842c4c932563f91942a044dd0f8991942a2d1aa708b3a88122d0a1d4629dc0ef396e9f48511622cea4854b222dd3e85f8f28142d94f6113579f449cee5392776a2444d4e8573a8c3787345839a2dca22c5164eed4488d9113ca467f22d7a24ea59e41fc7a0f32b39b741e6960519cc4449657210f3276ea8c3c9ba52ca5b7480851889bcfeb309328e4e28add1ba8139c8cfa0c1839cc5791676845c443c93939916c18bdcc0ff274991739c8d1a9f)
(br 94
(k 8 5 12 0x204205767d11a768ed222bb3c9168910a92857a25da0de8788ea26728b0ed24e1e216815fa1566126850c13990b2591a6c3983c8e6713e83ca0e718b8a8983173b4304a2c462e76c9c59835c8e2e1c5da7f22c4988b222792223d7695d1246c44cf4808aca266ad322f230c192c744492624d2591a6d0a9f25610b3fa581d35f4f9e64e0fa1f64b2b87865087329c421c93329e439e1e475268123a21c5e202850e71b444fa895989ca2c3061e15f32c3d1685088d7cfe4288557dce2c32723ac1127afc44f28907b204fe1950a215168d8989b1271d1f226e3a1fe961d31d5d8f9524b3a571d39a242264e5da34a293f5162213f1ba491b137258ea1646a7)
(k 8 5 14 0x27ca2a9c9cdc434c9b0ae45a8e8a474da810ca42d0f4091d03ca05ba10c3b9fda644847672a2b748f224df1711769a2d3e23ab3037c9d3e20449d23a2a7caa48c794ac890b7d3632818eb74232734f88122566277270e31d09dc764f1909393a5691be5a6f553a142f87107129c75460be934f91d27d1e27caea3a9b45a344094607acdce2a31cd161167109e899234da054e2041c4eea3089cdc90afd4639a2d12c5))))))))
(br 92
(br 69
(br 70
(k 7 5 9 0x4d42b8d69a9cc4be0227caf85a3621487a9c8aabe2629c53c4cd30e253a167e27c89a9c53a14488e24f9ce56bd0a642e260a6af13f15e97cde731362823a4c3992f4fd0a2be731309e42cde4eb4e0f17)
(br 66
(k 8 5 12 0x2429d27f130cf24223afcea304de08ebf5182dc3c34dba81538a31a68f13a6f27f130ee5383ca94fa4ec8f0f2bd046991387895a1f1337809f0772afd4644ccf5391324ad333c6f4e9ec838fa0639ba9e15c6344af443c6b59831c4d7a6f28e1ec40d248e444571acde0ae1e60ee53e82395c958898bcae0672095e22891ad7ad35294123c92afc69a264ecd66f4ecbc698de5f8bf5e88b90fa4a4a471ca49513a4d5d4b0b)
(br 78
(k 5 5 7 0x12123c9f10b084ea43d1ed308e3a5219782cd953ebf18a449135f949245d26f)
(br 82
(k 8 5 15 0x2825121e9ba248c9171670f899bc5365e42c6b5e92150440a5a15cadc1d7b2f0d696c2d12444a09448ca04fad31829086f45d3e0ea13e7d18c86921d4196c24e627470fa3295c6b12b69937898d344cd66f97d743b4b24fd0f10f85c85256e8c14944de8292b74c63b492b754607d2f6832b4948bcfda627f411bca0a264a411da64ac41378bd3746fa4d0434e8f2183823b952115b90a26bd0bd899be5e3527ec121e6089794e4325ae85b43c288f647d0426f2f5e9bc728a1c1e42c486e97a8920e2b91e7da0840cf458d2144889d24d6bd13d8c9f65e524e524a161a79fe0ebd85b4e72610861d56689825d84a08ed8cd0c95c4e6e309211841f4febd07d909112162227d44e5ebdb08b44be7a4f6824f4a0a56895ecd5a645d0b0af2f0bd1e62240840936833d17a8c88bc442228126d067ad3102112495ec4cdf15)
(k 8 5 14 0x73283153141bc4fcae223944f9bd22ed14e9098a4448aa8ca189ac45218aa7cea283071841eda615e6e18472d057f15061a09d48b87b3fa1e2834362a9c0b6938a8e69f40b74245da595410ea616e84569212b6ece5ca5117e0c3476ea04395da4987124d032f1ba1ba81ae90997921242bf242206c227b17396132f8a914395a620e4f4ac0c64f83b957e499ed461138786991edd40d04479ed4e4242132b39bb48b88a9465645c8edd0309ca486529fd1e0e4ec90a56a1d1cc61d4e6bf4f9f415c55378dd0e259430d04fa3cc55261ec4998443e228907b3fa1e81126090c46134122ecf399214462a795381fdbb5f0e23eafc4a4e241dba9317e17e71489cd3ebd)))))
(br 79
(br 145
(br 57
(k 7 5 13 0x2fd2d122848de7d0fe10d0b228928d4de25f09498ab94f3ba4c2e9fcfadd06f42c45cf22fe4a7148af40ee564b4a24b4e5748792ae1fe86979439487f1d27d5568f2b1824be1719848dd12da7a6a915388c9bc4f632959e62e22e5fc6c55c6f17a71b09834b2aa4d6535d92a749687729e1dcfe57232aacd6121ae2e8d)
(k 8 5 13 0x115121579ec1ad5e49ce51024662a8d22add2ba4c49c3fc6cee4848ab94d65857e076771fdbaa30613b9358a85e95546961305ba930fa749844a6baaa8a31fd490ea15546816e850e53115ec56562ae1e65e85a4c610e53e93546c5633091462947d3f8c1454e5a686b0bdb0c9d3a53431ce41ae5a2f4a52362a0e27f9cd845186b57d3e562574d18413b4fa2c9c7291b3913b3d8cc5c284dd224bd3f93a24526a706f2f4959295e9c452a06c210237d75821bc509227d14a5e8f67217e49af4c325))
(br 57
(k 8 5 14 0x6f06f8bcb42330b379252868bc652b84b744d5250de72c64465cb0748bb4488711146f1fcb21e43c9662e45c7fa487f1e5ba40428cb39792f8584f69f498dc643f8753754659c1c41d0ba58858ff077389115d7f43729f41bc22e453c8a78f3432091b5fc940c2bfa18fe39e5a1be124443ba4cf32b48af490a56494144fb3d3f9194944244da196c4265292a4241c8496e5edd24a59884ca5ca42642791be162cc7b11973891304489832b24251e9325b2dbe3617a83c6cafc6437a0e41e3629c6f1c632e520215e4b350deafc864e23c330961dd072e85125a0d72f8cd24486e697d7c667906e6f8ba748489abb452ddb07959078b87f0feed2121c4965723276cd6868d)
(br 81
(k 7 5 12 0x129494496731b49c4549f8c6a1c849288ad05ca513ea4edd0e5a09da4ae2e3b44ec5c3ec84e793835a743b8be1dc489633d8b872c5c2f8e98bd2e2a18ca54864e7d11758838ac5caed1e92522f21117a4bb4c2791117693a4452120e50d259092795d1c84827656dd939acfabf)
(br 89
(k 8 5 11 0x449bc495ce3e9253c9255e85b9586b06e6f4486b0be7d0d620e4337a264e9d027cad25395da3e89c9dca59d47d0ef0b49dce27492af43bc5ca71f4f2911427692b2f450ce62e404143613ecae4e15c57cba3a90c3b0793e848507af9f64e0f26b0fa3c9762e33a5919174466931b236ed2d89ed2480d1c20525a7c2ca7895d7c95d2c448fb3d1e8898ac1c2a87d4b4bd9d89da75090b240cf47b172e24f51945420440a2b2b3967a3daf94b53c4ae835f83c9cde7f)
(k 8 5 12 0x1dd5f20e93b9d23471127f2becb0739fcfa464e715f2f768ed09796cd71917a2846ba5c9428642252e523321a09db738593b1212087f038a45da5b83d6c3c8fe11a915390b465db739383c98493a2a8382367319b1d7c24a754e93f3f89f9fd4211f070ea3f92319468afc9c578ff0712732cba3b4c3190451fcee358bd3083e8c2771aec7253cd2e2e15c4b03cc9d3a5bc5bcf3170a10c27938d7cfe3305f5789d13a76d7e4ee70611fdda0be29d1a17d7a9124a9d9396e5693)))))
(br 89
(br 66
(k 7 5 11 0x6e8a36997c3c821a84ef0f050692dd508dd06e9ac8f3f518793752628c51a0458a4c6f090ee39c3fac4c6244a12e83cac5267d050a325f9f82f878811f5620d639c3dcea709e90cee5244669283ac43ca92774e86501cd2507909f44e84ec1e930b10f9789e49c73a170f219dd424ec40c3cb109cd7e562e85b0b72b39dba1cf3d449048d90215f9ccac7d58d254e6f)
(br 78
(k 8 5 12 0x879227725e0ba3e96c7787a4c9287d8992d0ba34c3a9f5234985892af42e8bd0b32bb7a468227e1d34f8bcb4524620b27149cad62067412128ba0eb120e1d64b0b909fc3a5622c452c2e4207985c84592e8711752f449bc19e5e1dd0b8791224244ed7650e23a62e44d1b25a1d3499bc5ed6b109bc6494c1c0b34969d3ca4c3cea494ba24307059748bb4937c2cfe730892e895d05073b907498770ae3bcbc45c3a905421ea4cbe243250511769a52c294f27d2bd04484fa83c2c15f90cacfab13f853e4a3c95c908433cc1c9792183a24df27)
(k 7 5 11 0x1ca513e8ed0754e6927d858ed111256898328c67f396e9f5627f0444eb2f518889e57a44441dce296e7222ed97a8c41e76524ed1bc3c91349ed7431a739198a188cb4e7253859fd4a8907123646d4e5d3e86721f2d0466725bb8cfc4a5192eb9472a8441e5e0959dc9f4f2828cb9542757697a91)))
(br 94
(br 73
(k 8 5 11 0x1ac496de9c89c184fa1e66e375151218a9e48a6328233813d042a8c2653e896dcc3ec95a644ce94686b125a08e943f1a6120e88c54f31728216e2a3094119d12282504fa45699214a40af2f0d7411ed2c4a65e22ea7cbe23153c80e23ec462a7946cac92a2637489c4487a463cc967e43c3d892d061e790e28d95a9c489210e9399dcf22574141dda1c4d3051a09e49bc4c0f23b976829090b073a62e0ef4b25e38d8487857d2ca3414844fe8290b4e4a9d)
(k 8 5 13 0x14b4450f11b7398c2263605f2b1868e85c8c9c91a454f22ba611f4a3a2e7137c4c141319f416cf627a1ee827d2ed84949c43ba5a1ec270f6250e21ecee45aec94c225e6307d92d9c85c5c3e9413188bcf5253d97672d310b4083331863103171138b831959bc85917909152424f889e43c87737a14f6a50af214fe34c95bb424492b4e82809bc678de9188b9bda62b202853d889bb443dce42448bb6cb2b45c48a2e8d0e5b288d8b9bc39e121d3738b8650ae5f1d224521189fe567b39a744ac8d21442a764625684a14809012290a9d8992510f95b9c227258b87195a14a4ace03fd7e23138b8329fc810f26f95a24e6a7))
(br 114
(br 73
(k 8 5 11 0x24e7d097c3e92770913e881274ca1955f170573b896c3c1dd3b27a094f010fa918dd272af8b91725f233190945c524faa124e8b94923e5e9d3bc6451d2f3b8a12bc5189d28e964bdba772de87840dbe433fa085854256d739f97c15edd0fe793e8cc9f8579f65a97b4e2e45c176c24bce73a98c87a4e4be9642c50c9ee67776c1c8b87929d023747b102af141749418b9411c5daa13a8b120f410e239c243a87332bb41ce1221f2f1414a61ee7769dd3a3a45d0738cd42512423d87329c7787ca41d4579760e9c84bd465d0a22e83fa8e7277198af18431a85d3411464f43295c27b0fa5b9d5e813e887a9c6310929e7a21ea76ea050b2b)
(k 8 5 12 0x1ba7b08cc244f43fcae13433d98c6e8242e76ea054e3e885b747d919cc34c5f0bf5f9e88115f9e9744acb2cfc958de46dd8485d0bb175385d3ea8c0ba752bc790a53f98c1d5dacb0ed3a895841429754e73a18176c231d0418c3193d2e9f682851194282c8e685b5a9da68f1461d317968710ba398739c54719768a714eb106f194e6195465d428738eb4312395a0e3a507859ec8586f9187b1dc4ae126369abc194e6a70858d84acf62f07b278e675a385f53a8cfa910fe1ac1f67eb5a168f0ea7f6988085d3fa154624ea70fa7521e3fa522fc7547887a9c6623c39e367f25897c247f91cac4784bd4da0caebe0fe97d052183c5ce634c1bcf61f4716987d51a141ee461f437a2e7b69c9c38869c1e2e769ccee9d))
(k 7 5 9 0x31a84d329a7f28c7d14e1f6ba26f3d8991549b141bc79214f634d4e22685109899cd421d44788523e82a703a4c27f32ac526dd0fe49c24537aece6262447f0f315498278fe4bda67b1cc9f91e1fe5650a4e0e42cd3247150338bf2b8aa4d5e8d))))))
(br 78
(br 147
(br 89
(br 55
(k 8 5 14 0x11722645294375825088bb74e2810ce1b92b168b10dda67d0c11d2a79ea324be263d47aa032f9a874c4e56890e25289f0aa45d417aa024f52b749348c93e27c9b979c50227c4f9c480a644cafcfa484a0a2ee90e23b9372f08626d8253053ba5023e602205833d448f44092127b29ad8a3ba499898dd40489258589947d0e92c442811d28912ed6204376823d4dd40912c1859cc8c827e56dd25719a6890bd5324048ca032f12b8cd363a44c9ea430183a143e63aa694a2fc5fa84e63d42aa56e9404299642a9c43f85538919188645f9322fed6859cd02242f510b90c1c5e9f24047169c750a3e43692f4adf24ed2b90a649da82475f22830b4ecd390afcfb25)
(br 146
(k 8 5 11 0x12224299739a7611ce28273cacba46cb5d8428902f50d3958bd4cd0469c86cb3f065d6cce24c2e93224d0ba5d84ee1dc4ca96b7a4c5f0f11d5387d65885cdc0cca74f0661d6166d6e90f14c19a4c8eb2d427f10a6e8710b6dda592b1f5ce10a5d27a79122216914c885a444c9e4fa7769a7c8ea6a3e4ba0da75488b586f0b13f36d0d0247448a7c4fa0e8ea04fa12240a42c199c9f10a1f4ddb087d102ddb29dd32bf)
(k 8 5 12 0xdd284658676ea049587769d343763213ecb90a1457ce79584fcadba57c9152e327114a17f5d40850b769a1fc5888a1ba7328a7c9342d04286b60e93c9dc8c97c3a5193ca7d960851fd4232cfb6189897a1e811b443c533a9fc0f36195879586324ad193ea7dbb170ee27d960cea30864a49a775f9170ee9f2829fa2e2535109b41a5891b09e458afdd22fd1b035cae2e9f0bfa08e743cb2afe2613e46d7f41959ddba584e50bf338bf8b093878775f94e029901e6e34127a7ad94d61f34d45c6b878508f287a0417696a68ccf90f22ec74fe4a44292c4287d4c84294502dd0d61ac859d9e53ea7)))
(br 79
(br 146
(k 7 5 13 0x20ebf0793ea4c5f921738e78d81f4718eafd47431228592145d9606fb79273b28215c9980859266c28dcd4166164cbe42c933214789d90a791222c8918b9cd4e13b8ca440f73f06d3ccad231709e9468242e02b0be44cc84fa15995c5c42af49fa9aacbe48b97b1b0ae25e8f3697a374a34cd84e2d3)
(k 8 5 15 0x209e47abb499135406163b4e60852fa654613240a8cd6bf0dd07980ad46ebb48084d56a2829a9053301859cc16b01859eda649a3c399012028ca56b5097c85ea8cbb5a60e935a8c485da7310a2d5f88c890bd51969bb596710cb3d8ed57da63a448cee48c91d54e735a64a0a42ed51a240f97aa048906b28b74791123893d4668a1e4824663a330799e8a2d86324066a10add90b2c3e5ea2c8f55a82ccd494c85ba3a57a73918486764050a790a24650a7122e4d521809219588d92138d1c2066a90c8dea0f3178c9cda6a70f623abf2025fc8ce63a474c8c48e02c949921134359c490b7546242dd0a7d6cadd0df23e49fd849990bd48e8819e858b2e2e0ddb0c5e56e90776e8792432353c646e89d95e321467a10b1d7c8289334390c05a67d))
(br 94
(k 7 5 10 0xb50d319e83c4e832b227171215391729ec22872b20e934cb145a8a7c8d4e136b59f9131269913f247614dad4ef0122e45d4e29d362d46f4b4a78992648c5a899809dc5394189c5c44e8f2b39ba40e2913c8979e68617f5117f61899a725)
(br 114
(k 7 5 11 0x67cfc7b25e33ed617f479583f9014be1e4b12274ab6bf3b9cc1ed6a4c8cf2d47b9f9198b8264fecb3bc8c8b8ee22e9f8de81122773e8a094183c2c35cfd2b1ba4890b2d52b399b4488a0b749a879a0c0616774793b0d73f09dd0502476331706f40a424ee332b53b4c45dd2252e91db19388506c32b07d409611034195ba44762f1965840941749dc3ba660293)
(k 8 5 13 0x132a31d265a4c6586f6092fa0835a8d610b5ac52f142979b6c27374cf4698d36586f6e8294dda0d85d32b029c6f69d367619ecb2468ea9c7d1a6dda292f14acb06d69b74a28d3a0a9ec319097d2d4238947250a09d33f2461cc58c8cdacf19669cbc92a5e6fb0c4c4d9321432334d4e5054d29a71089216022fdea99286a79f862cf451bd62e126c51479ed0c5394362d36562df2b13235c5c5f8aea32b239ca31ee434322e1f49995c4e4a45c60c4c206c28922e50ca1d3656c5026b6138d3e5e11e99a1bd434ede0f673d0cd39083c8cf95d2c142cfa597f130993e859609174ac1938b4ec32536862d34a18429f4519a617ea3a1a66b6f50db130c5214fa24c42a8d33010f21f5ce2fd46324bf8987d0e26d11e404fa99698a304cc2e02264594884ccfce2d31ce698e734d0b43b7c94eef9)))))
(br 66
(br 144
(k 8 5 13 0x23c33b9ce517a4593e41c97c3d1e0cf879dc9f3c89f2f5ce4b13e194a11f5ca679ec1f53e11f0f45919099aec0433edf253bc2c9fa1e3d53e22c41e02555eb1dca86f17f194044f97edd7290f0df6f07aa036f8e92c8091d39d7f0b3bacc4f8395985e916711eb1dca901212dd728f567a4c2f865376be22e6e1eb176782b943415fa8c5e83dc26320fe739b8f5678652cb371ba810dd586569f51840d25171bc992121f57e51e962849fc74fea30fa4c90f3c9ccef23)
(br 146
(k 8 5 12 0x34c9194669c5c42e9e42c9f8bacc5985fa0428dea714fcd427ca4c74e2bd27a28cd38b85fa04711033d1754ad7ea159860bd4519c66a13e5263a715edbc958b23e489cace22cc539c438be417f478e84fb75332b6088ecacb79dc8984b95acd43090d3a087324d0213280d7438871286de498a0b4e174959859dbc809c57b0f1a61f27d5189f3c8b30f5a0b75025047cb4c2ce12dd13e59825accee1967b19608f91a6bd1024facc7c8995e89f1f45ecdebb23808bd3e428d3b409091f526472c22f6032314628e12202a391a7ce228c44cf648d46f9075574815facd433f)
(br 140
(k 8 5 12 0x399dc37c044f54f23051c24cb97c6c1de8a34ca38dcac058cee373d9b867978979dc4be13130bf9e86797c6e6a2932f46e56b30a24043794e815292f1676b48c91b2e12e511e4f8b12844ad5faeb743b9f69a2ce0e23c91a7c29e6e91d340fa47a4cb3b7849cdc6f16649d8ccf2f84c5c22c48e36a722629e475d80829da69bb9445a1244d4eb326f179e88bc743eafc4f8fa931da5384f8e27d41dca23a7f23a97a7e2ed30ee4ed7e0ba6b22e1767a5b3f93b14f172facedf3f)
(br 128
(k 7 5 9 0xa2d04699434bdf2504bd0bf4f66f139fc745e827f02a79a8e514ebd9b83e9de1f2309dafc3b9be8213743e7b3b5385f5067e2245065e771133d14e8e93d34edf3f5e8378fb2f1ec9188b1bd4a312513ecf5cb1b)
(br 122
(k 7 5 10 0x29c2fe13490e66594f23109918a334e372b0de32d624ac3793e85963498d8b1287418eacc958cf2650214e6f9a840b7440d7e7a0de30450904b222c37a65032f14228d3f40c1e822046fa4c5c5267a24e6e52449cde3a24cb312651b3e2e29c770fa53b4e46f9)
(k 8 5 12 0x3f8deb333c69a0f172133707b5e84ed6669da69234e2e4dc2ce134941edf1b23a5e8bd84b0467883a8c539cc5185f65d7e7a28628d3d979dc538fe45d098e884cf428cfa77a4cadf21ec770ff232461e5967323617e7f43ce707729410771be932f14646e7a10f12c86859de5f13292728b143ca4d149b14e8b96e7a0a787cf67607353cf4751bc972b59a840df2f8b9179b9130eea3a7c3ca93179588daccb092b4bda7170b38ba842580f6818bc4e5e2275f11a394f6a1081afb0657099e884cf459c5c4797ee514672a2611e93102d31673727a0dcd31bd03138bcbc50ce66996641c69d241fda6a58b92f13f97abeb389cae82dd))))))
(br 57
(br 139
(br 146
(k 7 5 10 0xa8a7e462822467a7f69d3ccf2f65ee361bc9baceb72111e11e918988f9088f87a6f5d1460de1f4f3212170f5985e9e42a2b59fe8e1233d27a6ed069f1b69dbc33c6e53d1323cfe9b87d28ccf13e1bc9f53cfa7913e8f908cb48c85ace1f4b)
(k 8 5 13 0x5d32c959095266e2ba32edf2b256284faa8cdc23d9624c8fb7a6f0fa0827d235b0cf1b88f44cff4b08d2c4d73796ba49b81c532799583b962999a92f41e4228a16f69d3e372b4dc9ba3c979074be8b13a0b74504cb3e55f95827e571b9a867d2c4fa8e5e1672f0b397d14475831b2691d0f68ecbc9788b9b853ace972d037cbe9e1be9335b589f47bd42cd23a6871a488f2c313a088d2c52f1624696f979c6a22932b4bc728cf2ccff3729a1e4374f32f4d7061e47759dbe9625ea114b979c4a5a6e2e9e41f6968f9083b91edd41c7a8a141cca5d0a7a68a79b88f959c68b1902c922f512f7c9132cd96a12e8dd284282dd28636838a1979341be5e83889113199b9195383dc25bb6b09333e5f1314b89a3d821272f0f2479661831d11e394b3b5ac66f4b2d6a58c12c46b9bcb448d025469252e3a47c3dd33d))
(br 149
(br 183
(k 7 5 9 0x28c2f4fe4f91d2ab255fd0c5253e3942827d92a7c96d316612da72f0b1a48a0a4abf8d83ba2ca487f659bb4106f59c9643071ea2cd4223c17b09a1b1458b75324d472d24e21e4d3077599ac3ba4e5f0f)
(k 8 5 12 0x62af49494f53929a3c8c2d54241c34dd32f898abcbc8ca925383e9dce56ed3e47451ea24ad3a78c14950932469d5d7e15792afdce1a7470bfad99e5f1b07aa123da395b9795f2be7f17e1ba7db0c960e1bb4d91c84839254d68e29b451355509aa7e4b29a79570fa4f6af29af91324c134de17cd649c252109f4991313e9384d5e5e3a489d6c56d3d72a4455e5f09127371235392320f5f498932bf8397ca61f5d2462f62684a520a74fd3c484969c509b0d7c6e25f2529d4714e3765f45053a7e9f2917b13ab8aaa8a3a4499472594d3c919078994394d7cfe0e2c52133d2cc8487e47a5ee54dc84966919259a8b31672fafca61f4b))
(br 144
(k 8 5 12 0xada6b470b333cbc59cdc4f9660f2774dc92a52bf33c3b8bf4fb9e876f0a1d2c7d978d31cf431a639e8697d3e021e4978b346e9e2374f3bb4c1dc4793e23cef4f29a8c92f2f4ef09b7d0e4b0b26e678bf10172a3e8650ca1b3eba224a1a2c80b95664bc534bd84a0223deb431ea26485a3c1f602e7a1d74174995988f7ad2cef0f065878de4f94311e7745869acc9f1ea3d5a62ccca9925e4f8de8ba784cbd43b93e5f0ba34d32cb08b60b768260c60e8f1b13f5b2164fd2e4b071192f6aa1ea5ec24c09ea993b8a70ee7d14e97c643bbd53f23)
(br 114
(k 7 5 11 0x50d2453e5208f45cde323a51984c2c9790b12259a973d7482c41f693434f65e216b39bba63b0f0e24068e109a49c44cc065e216b39b8a094184b74244a4cbc48cd4e3190de5f8a0ace5f01b7c6c8caa21f4998d887d2c424fe97c65013b8808d32893210345749f53f23)
(k 8 5 13 0x4be8b130a28e292d76262c46ed063641d2f226496373d69dac5bd19a18979bc44afe2608ba0d6c50e3a73a9e1e4b23652e5a0993bd3e5228b6943e5f0b13d6290f25e4f7031b8089e86f27ab3246bf26894dbcaa8117e2268b5a9c5d218b1b24638943b78bf1c6376792af411bc0a2d8a17f1312f5859248d7f67113738bf489c64a43e020dd76d0c8ca4abf28a5155baecbd1b0ee1de9e125466d26f97c2c1de5e29c1ea9997a2496287691de170f5982594497a326f1a61098cd2ce7a1a3c4257e28d2f8c9251a6a7604adcbdeb1b192426ba53c8d3f3526e2cd3734e5e1331d2f23b8a1a2d1f2f8792d0fa699dc4257e53a7e462d70f21f2380884afc43cee8e8c50fb3da5d0c84909b08c508b60cf6bb2f89821d834325e4bd1f130bf4f83f96cef234b64af9)))))
(br 89
(k 8 5 11 0x1f4750862d9c5ba3ca4c8b9ce1b84f6c29f0fa5f9f86ea4c498fe1e6b04524cc142c5fb789317c1c4388d36ec5d3e26493147a0c4cbf619f86e8cb212421954165c945b879dc9592d3b8a5071584ef2b9292d0fb250a72b4859643dba292e92568ec951341c40a3a898a6cd52d859dc14f618989f0d6812823e6c25d8bcf5a67f22641c26912c17a9074bcc18c871086304e28925e958714acee525374ae7a817493d13e4d97a8112b909f64a6f)
(br 59
(k 8 5 15 0x1a6e913228eb64d21e34e2ecb12b748d38bb7465c9409395b4d961a7176ed1424cd385ca44c89328e4a17b2594d4448c91b4cfa1323ec8c8cb94879264f5a7176583f94c8b96dbb61132096b4e2ee9a48c909334c1d4bf173ea7c24cb2bd1813e87d12651dbcb2f992a445198a147177a8f926cc59290910234edf176eb043e9323d44c883492f91907f8c9e47ab4d9605b3e87f29a0469869c1d034d13f5be2ec16e8bd2567f1473fe0c8ba8c95820c5e7ed30cf0cf95e0d260f31751dbe4b212164950b0f616c661fca6cb0b519a6e461cadd1da2c8a6790c53c9fd2647424aaf2192d859ec1753293698e50c54c9255ac8cad98b17519c40d65d0f66ecfec25e80d6813ec95f313)
(k 8 5 13 0x6ec8474ac4858d383a3a11eb1749456e9c4678486c27d1d2cf9f89b996e921edd9592307b48593250d658656897c8cf24c6e90e19e473d8498fc2d8d328c7eaf358699ecde7d14625623465cf5a7610a3a0ba4d627a51dbc6e8cb2272b9ed84f68927e3f91a1fe26074cf4fe6b698749fd46a78ba044c89194f2bb088d09c46932933888b96195c4c9193f89a9c4ae469b748cf48c1646b49b144fe469b09b4989b67d9e4abd07d9ea163b5170fe7d518465da7120e1c6321ac9ed8c45e7acb1462467a85b4e4a7d4986ea4c991194681fd02dd9ea9c15c2fa8e561ec35b2c206c3259e89105f51d86327d28629c388bea3146294c98ca7a6bb0a26469f))))))
(br 141
(br 89
(br 80
(k 8 5 12 0x1fca527a2d92f519f41eb1710f6bad89f04f97cdc4ad3e9b9bc2c676bfa38848cb76ac432676524ed2da7cfe32616851da0fe630a59390b3f2731736885a144750aa39088529ced12f8ca4e2d729946e8dd5183fb762a10c33a9d272168e85d0864c9952b2f8998094ef529295819d4f3b49d96dd42a04879411278ba64ed9786f0de9fa386f21226e8576ac437a7c2c66e4dece376b7173f872afd2f0dd3fa925fac6d624b271ba136dd4cb961673)
(br 82
(k 7 5 9 0x37c544f4de1126f4f9620a79ecec9f40a144591153921928812768b21442c943f9392152140c04de10e7f2162174f40a15babd14e768a74883ca648886f29d02856e813e8553a04328659593253a45ea0a39ca1c51a6488a14fa2043ed452114e2152176c64379173186f97842944b0a5e5714681a0cf512d3)
(k 8 5 13 0x4843e893cfe02f520222c26e4e81223171ea45cd4ca4bc97c4656dd0899e93f45c9ec9445c8526e7b493e842842cbe6aa30da27d0b3d76a444f9024664e06f31a7e7a45d2113e818e88514f017290f1473192185a6c3c8da22c3ba3a6d9c8e5084d06c2814290b26a1945f729a626cdf2f39a65bac127e908909f4519950a051a0499939f4878995f92727a40a7cde857a89fa9c53d24768fa9b1ca36851d24fa996eac4428e251e562568510a7d10272872d04ba306728707727e6b42a2c42e1e44d2b979cdba0813ba446ea2ca08a49dd028506f979ce0226e424df2f25e9293fa3dac40442b761e4d5275fc2d361bc43d02282929953244ced4e0da3f98d0729c0f2379ce562440f2776997e7338c942fd2251c39cbe920fad39f93f92c053ebd)))
(br 94
(br 57
(k 7 5 11 0x851ba809dc53d2b3b92397884cacfec512f8987f1ac97c4c378389dc6b3fcadba4741dd0add48602891558584ae4b475f94f4959e19e06b72ad6f70110bc090b9ac96469b0c924653da70b209238b891326562fcd39084db9c308aebf08215c855fb4c5fc8ce210a4dc2c4e69e7112fa089ec8e9f4909b13248cfb55a7c86029f0f227d37a388927c95c3dce4f49aa2d2b33e261fd0f19f1d12180a7e46a7)
(k 8 5 12 0x1c40fe8987a949f1370af2ba949f3e876c84994dd128b15e2732567927215ce9b14e2444fad427d4e43a79350de3e8cb399286327e26431d2453cfed627c242854c96a43a7c04525ba3288ecfc53a6e474b6819cc95372328e39c6f928e78a81dd5e3b4fe8921e8752887cfd4e3143bc94469cf1524a4393f0dd9adac8ec94c20866521e9fa028942a64a3a5e2930f43a6e26e894293726b2f8aa945ae1ea745c4c8093f428a7c8cfe2149116a2164a714f92527e928bb390a0ce60e1864aa510e09f393f8809fd2714f4fe028535a644ed2524e42cacc69f3e8a513f0114b1309fd060e524719583f90a7d808909498b8af1fe82dd529ac808b59c845404fe5051541d21529014f98d12d3))
(br 114
(k 8 5 12 0xa3212ed061a0a4e2067a7d136538a346b04919462de9ed04738d6a769a945194e2353226e7d133230fa1f51aa352834d1f2708f269033d13628d4a28c29c9969c9eda8d1a64dce623c4fda6a70de9f26e4e09b3989f14a7726cc32d08f6992fa7cf6727d5ac04236825194e12f39a2e650e6459044e4831d4c89b11d4691e991375187f69a9d6222f2309fa1e32204439463fd060e4654e4e42734130a151ed352b74215393b59e202cf3d876b3c8f1324ae3a7f27d961fc9fa6c4d81ecfb395a81f53e85a6d33010b59ec664627d3709f234fabf0b5132a7b79471093fdbd7ee70dd4cc2c45c91a78849fd7f23398539328d1364759e7d23a45e460f69b10246c257f1509f9ed379592b1f57e85132a7a5e1dc234fa7f5f9cd46a1)
(br 79
(k 8 5 13 0x4044ad0aa116a50cec92b9c215360be9094f6f609358594fb9895c9492a42a17385acad25162f526a4d51b5512126b25a3b9d7e730a13d93d4853649490a9c37b2d4a1259f9ec80c556a32c5296a65c650122f25199252d45aa02493185acbc97a9f2127a92c5ce723119246c94487d1199aa34584e21f65e25f6d4966ab55fa8c2c491485da11e13361a4ad64a8092313b1da4c98ede524a8c96168f036905222158239a9c5388f97cac52c85ea234245dac9090bb632484a77aa95124bc3fa8c0f246ad436ac4e64b0fe1b54956e5e294f52822d4a5b0c941c56a7a9ce8e63192282b592c5c588b10fe49546a59cc84fad3)
(k 7 5 10 0x8908f2ab7464a644ee1f3919e43ccf3754a43d328506d21685608c553864c3d32731321bac5528c526473a96722950aa30a72847aa349f921525eab1918a5044cad324ad4add6989ba94a710a0a7b9cae7aa12472514e22592f55187a8a527a57b144690af50a0b14fa3d51b639ba8d1717)))))
(br 155
(br 89
(br 50
(k 7 5 12 0x991255e90b13293a05ba9b0e543912a707d226996e94aa322e216e55094a324bd0de2067aa54489e93976ac5267f10b09ea75e8e54c9214554a8b0a73e8c1139539daa19e824c3c9cea7908e54f682bd0e55053253b05ba4845f93db191629cf2bd1bac1242a1928e514253b049fac632850a8cbd3976836c644cba5ca91)
(k 8 5 12 0x24c4fce945a64278fea51da928bf74a44458c9495227d06f448854d89b0de53a25822149b58842d82e521ebd4889b12b539ce26e1685112243091fc6a1ce8525a0fe63849b67aed0fa53a1e85b95422561bae5858bf2f22652616375ca089b5a164e6f12b72a2e1e4bd85c3d32731821fc3f9069e5f8238e70f4d91529ca11363f8a0904de4254e29ab0a32a760a167a1167f51860a9c37a6ca08c19585f9fa664e43ca719c7f1250df3953cf43782f99d32089378f3410f31d53c9d7a0ce8527225edd42cf4378893fc9c0ce43dbb3d42b2d4a81))
(br 69
(br 137
(k 8 5 10 0x25f3d0c597a3474897a94de314c114a8146984235327309ec265e850dd608b5195464be7a13c3fcfc3789e40abd1b391023c91d0995fa36020faa32024487960a94992823067a2657e8d126859151833d978a325e2062f3d15d2ca36726b62be44e5122052219442ccabf2121958225b1d80a25322027d202895290f5389cc54b0912912d63e62e51539a3a948793f9ca9e7a053499f44b4ca42d7e9907d4087123b0132a9d1abd)
(k 8 5 11 0x4e4f91d23c90b3b12f648e98a8894cd8c8e9416789b1f473468c11eb2d7c8e917e6ec75ca132e5454478892b8e51ca2995d4b6f12144b3e5e52476c848d17e29c9932b96774309917a8119e7319e853c8469f499b1867ad47d07d5aa24b0ae64f5739c84cb1460a346291cc24e4e98a90a6551c5c1f55e2048d112610bd235f272ce46ec5423dca2034920246be447b94c2990e9375ca469499c8e98a88f08d809bae510f6eaf4c2a50c5468f91bae587880a34c924abd678e51f272c3c375ca8f4c9ce870b))
(br 94
(br 57
(k 8 5 11 0x17ca79250e2e9959fc1bd353282892d359fe56c50d65d8854992b2a2e90fb019683298c3fcac89c5c8ec05824ac6f28ea888d2fba450edea8b76128929e0dd8b9bc8bc3cca0ff23958679e487cad2643c2159f1348c0f3132132367d9c305ba2271d74c5c4b4c19ccad12a708d1832719e33e176719e09ebb24acf19f2f8798e864242648d55d772f33c2ec4f5764f9797e6798c236125f867c264b67055e5ebb29cde5fcae469b)
(k 8 5 13 0x8910b50c85c5c8ba0512a52463e83a54a6f44a6427e7d3b49fc8c6618cb504f46a4648cc6654ca1c080954ca4b8992b27b3f23446892b748d9f99646a718240840d967e2d6164e4bb23a8528215ec58ea04678bf40cbc2ec92b3ed7273192f29c3592f37aec2784f37922530bb2fc42214af0debb8e98c29c6f6e8a5272819286f3389099e5ad259f93cab9bc9298d7627e319ba9908ece503255785da650a6591a6c495279f89b24a4dcf43e93653a365611b172024ac5f469f4308611123fc9d923ca6418e0224701468852edba9b11a2344187a9d022ec768ce33d769b0f227b2333a9c9193d9c88d44c4ca4b210e9a2a724d61f41959251d2cf282185033d2269c9d28d8babcca93))
(br 114
(k 8 5 12 0x1422664e2333f0b0c65430b478bf1768f19f0f42d3619e9b0da48932478968ed8c8bb6edad3727318cf048c654223b19479370b16a33d4e4c842632a116a4ca3c67a6e164f119478bf232cf0ed3fa8499b585f9fc9919e9b8798ce74304c98c65508652332b658332644c88550b2c14d32654388587d4254f61cfea139817e7350c242732b39ad440a8e2ba7d80857d1dba994dc8c3a44db74531cd423742ed1aa14c8959cc50a056a3e49094555c679772f4e5432b2a219ebb40cfcfa23a8523a678994091d25a40a347d32ba42056a102b55392f1f51d1228d50c662ea3)
(br 124
(br 49
(k 7 5 11 0x24a9b0a3a68a3388bf4cac428c9c961929fe7e2435d9686793c4dabd020ff4312650cff0939a84424fa4253645d095194758cde2648151d23246870fea1a127327e84a8d42852264e64a22a871bc8123e2e51c931fc4987fa1a3e124e4848792e8faa34489b0e67f0f250c2ea04ff7f079398511399fc74caa34cb1423d0a49c92c8c93a8e3ca15361178ab1546a5)
(k 8 5 12 0x136c912b49abc5fa8c28d4228426e464d9e9170dec18ea149389b24c1bcc14c98449983278e8c1142539767a24cfac508591829d139ea159651a9413651abd4215e7114e45d5f612c28515ea110aa57a8af296020fe6b44c3f8a71f62a931367362a3414ec50a13f94e2629c0aa8d299fe462169108f52c94958bf858a51422bdea8d298a74242be729fc9487234d8a11424f44cd0d82851421fd82c51ea6293211f0b2867f50a34e60e6194fea11ea1fc39b04a7073899eb1750a341962e3e87353b15266d))
(k 8 5 12 0x87142bb0bb3586b3fa342367229caf358a711e6342846c8c8521621e132f0a15894b85ce5771314246850cbc509fca7899cc1855e23d0a132bb1428acf58a0f242a645da848ac2c4843ec6576b123a112c14c8c1182e958984608369fd423a4749826d58cf5ba14e4fd471829fc4e3ab10e619c374da535da8416ce203360984beaf46a4c0cd41508a5142b59e8a51421c53944ad63a2d4fa23235cbc9ca320c2e9609fc33abd1aa3))))))
(br 148
(br 89
(k 8 5 13 0x2447387f1cea339a841cca71418e90f264dab174b947493624e6d2567953843887c94c13f87f369cd4222c81256e501cc39a865709ae839cadca7501ce570960895c3d166d4cb740da872268b24e791099790f459cdba21e73748bf2226d0a78a843d169b0da9939b7443d1653932e9408ed0e742e1e7348af4278fe24ed34892525ea30a19c9fc3c9218aa2c93a44ca0daf5146dd0a77497b1540a94508ed1ba227393d4cab14992124af55190f29c3ca951624f2d3945265a27c4fcfddac913f39c4dd2c9e4087939af5227d)
(br 94
(br 146
(k 8 5 12 0x611113687f2167716a88ba4c29914e7928627a6d4da445d8792d4c210b3086d3ca4c9ca5e2972b879114cc4d227d09f488bf3e85f9a6913687d5a91334c9e710ee34c7cc8e7e0da614581b646614d8dd0fb2b182a08419ac3c3e941b19a623ad38387191cfd326526a4e44be56bb0c24ae728b898578c9b2a6c5255da7c2e464249fa6c26ca7308dd5dc3c14c9bb187f0c29b3b93595d2c53e172349a04959134ac42e469b4087718a4d5bb0b23a714c85fa6c89b15221c49f084d1e469b3188b48c42522f907911138adb7587887a6c89a86c984cacfa73)
(k 8 5 13 0xbf389399ea2c1fd32264e22644c9c4a7d0e7f071410e64d2831329d021234cd244cc4d2208d49d3c25f5d39a64b091aa738cac136615289ba496b9f88b0faa50e24da9299318710619fa2da60c2990614c9944ca052626c304f22467d308b25b0e615e7da79c44594f3ca9484a22504379ad821cd162c28b5291153a044bd26444719c91d12f49c3d233092321e7139a665629445a9625e71506724bc4beba7139a645290b4ccd626dd1022868b0e657a65ba2043989327d5e990872aad4e2204b508b39a7c93a46995f9130934f8dd4d9840c6b54d899499c49389b30994898c226c899bd7644c4d98516810c2116816e8a4a56b5389232470b4f8714c9ccfa50d0f0e21c53f2344d4ee9))
(br 79
(k 8 5 13 0x2846483095ce23ea8caed14529da4fe4b390a1768e95ac5417e50a5a7d53dea15e39946294a1a09f48b6ec84468a1768c93e8992d53b1f546242f516b196984756a7114a5a8730fab538ba4f90bf34deb21a1c9c9a92526ae91f2a126a90b75820fadd23292b05261dc929279abd49ac6490a4e2435b97afda70b1d226ca75296a294996e88c8917aa9c42582dd468ae9ca4892524b4757a6c575255a921579276598c6e8dd24592933e829c7d8c8519f43ea964b5d1965a8d35383ead452d749fce64b3d0a11ed474fcfe1f546284a71f435936990fa29d4a0fa774c8f6960fab12862a484b0cd55d93b750216b19484728991cb475ad241ea815aa9c1c43ba42a1142a71927d1ea28a7f29e5699a7b743e8b5a3c94e723)
(k 8 5 13 0x5192baeb14838cb7a9111e405d42e0e8f69985baa50e2424c6494810fe7321640b3d4210e7d1269186d38cac91a5629ca1c2c53c8d42f54692319685c4c538d385853cfc65d3e46f5123a38a11f67f2552881574929253b8a740c742268f2064a4241ce12639e9b44ac1f683134093d246a711713494f22269197644d1f2523a44cdaa750a942595d3b8650a277519250bf45c4d2b8ea6450d2785a462042657e71899152133d1269196cf51098aa3a7195a358af91622354a136611c532424588e29991853c745389919e9b38cfc07d4dad458a64e323136474ef0b16a2d61e2d523438611cd173d065a946ea65a62c526162992d6472b74845b74a727a8e8a49c49fa8ca73ead44f56a48cdd85869a9c69abadd93a9632e5))))
(br 162
(br 64
(br 110
(k 8 5 14 0x48411a52a2e33352432f12609f49cfe82395159794105d86145dbcafd6e833f90c1c52966264a5132bd9ac4c26d82214a569a2613e27e42a33e8a318242acc27cf227d624d52160b4d4e17f13226bd2022f62735151a1b95332708ecfd320ef490a75dcfdd24253d14b19728a50f29fc241f4f5938469fe6aa71ea994fc8c484bd8393234c991a707b78a74667e97921286e70bd5393323a785e8932f50a7914227aec5e8a12f50b4f1773f142214a75ec547aac34708d9f837ace5f13848e75349fc4c89a4f0714606f42ace272fa0cac48c2ee6a162bb91d7cde24f134788b0d3938a153926854f94111d23aa7235822356222cd329f0b52c641a741a7cae9a1a7210a56993f2b83841c1b9772ba5a4c50a564f52b60acc2eeca2ecdf1310a395324f89f49b4e5f17)
(br 94
(k 6 5 9 0xc10c25f19e59a9c8888b4d8bf0711606f45c454a2cccf1673f53c4c3989fc8c59c9d4e1832709995c8c438895394115f2f475324bd17133787106145a657ee9)
(br 70
(k 7 5 11 0x7cd8c849f241c4e626af2465b8ba844ee3a32e4642e6a142932462d64e4ad27b69c45296acb126a7729132270714665849c2e26af8bc6434e1652889abc85a95f22952f1a64f94a2955d83c9dcb0114e50891ac5f224ccb41e2ef5)
(br 62
(k 8 5 13 0x45c679234055ea1051c5c26e465193c6157ac44664645d4b1cd4618c9322e33e72a30a350e5e7348d76e522618c9ec8dca44c4c98c2db4d5e20e4f626224d6d35184fa171910b74a925916627e331514e89b9d16a514e6989f9c5460a791b4ce7399070a727e4f0116d58ce20e69f2f8d353c65ca4bc51c1c8ea731319221d433d043a8d2313ed39c89f33d0b3889f2f8a30f6cf15db1aed0b898b11c49ec445bcbb4d53c6429c9f9192f51bd62eb5)
(k 8 5 13 0x4c934a7608b319e43404a750a142862e48c29d462336591c5deab520e22f494256245459c4c89cac3e6468990e10b2759a9c34c2bf1397c45122bc8550c5d4a1165929c8494ea1123147177a87a93e97c5d42b52ecf442484a84997482765db2e2e1954f1913249ca1b954ee90bc9953259c04428a745d7640453c65ce256a717622d0e08b43cf495c662f132ccde1ca1fc8b5991322d4ee9699354a1471717649ede85c650111222ea12ecf56b1d)))))
(br 71
(k 8 5 13 0x16c8390d092d4538c116a2358335859cc588dd2128d60a4c429ce405119a87990853d6a4cc05192332185b4c45e7a22e49e86b13e81fd324990b1bc9989a842170160a7d1a42d2b34c6588731c4d4af914269ad60f6b52232d486860d374a43631a652d7743979012024051927850c65013b826d24dd4045096b1939d0e16133011831913d748c18cdcc2653d09985c05195ab4c6e84cb765e132e734e0239d6b8cd0e4e0a18cd8e2e282b529497ba44bc53a5e7319e63a18e723526a195b9410a52c1c4750a1c56a0dd28a1485ad53637532bfa18dd09a485baa50995265f0b6988590b37be6268b)
(br 94
(k 6 5 10 0x5991767a56a70c14f932596462de990e24589960a7cbb8b9170e28d2129b28224d82999793524e9aa572f89b744591314e0c72338a6cfa42c959c489a9d12227412266f09ad852b9792ba7c8d32e9)
(br 70
(k 7 5 10 0x1091f63a4ca84374e2404fa4c8dd404679e53620ebf107859015dcbd422029917645d09246dd3fa84eee510b6086f4ca2c919ea2872742c85cd6022169b3e48e9358c9c49188b3589324e91b95354db758214d268e28b883a65177295b217017cb05429f)
(k 8 5 13 0x1f222eb324e9ea9cba26c42646aea7cb88f222c3ca7c8ca564553c5c4588b4d8790b2c907749ca229cf29b4fc85ba850a77289b3a845ca74f89f76bd50a14685136b3012e56dd699363d50a9f3eac422c3ea6dca29c8089192353cadea852b653829e46b1a4853b4c8b8b85d42dca7d4fad41d50e3b50a14e41e42857386f06f60d7483c8496d26164e4214ba2d4ea376135d12342848d0ac1aec5c21593490ed3a8ed1d4425931d42c853e40493a5691a9c2472daf9f5f2246b5077289f4405822131d2167d749d5caa120296874942b50de509175abd4ba20e45c49cbe574912b08558d262e1d642f57681772f9587596c5d2112b8ba922c642404d34f8d37cbd44bc8b9266325f0b5db94fa44c91a7c1a67d1166522c5c48e561672b2c62f49089cbc8b59cd422cde24e5e3eb95ba99)))))
(br 137
(k 5 5 7 0xbb05346a4c2d442d7751939166f0da10e92b4cfa11552c0436cf51af9)
(br 105
(k 7 5 10 0x9915b92a949694ae5052bd642f90dd5292d25e74842cbdbaa572c1c7c8852353e3e48564845c84f53a422e42dd1f2244614fc954b0b25a7488cdad4e122e9102dd5289908592a95f2264852343eb2449522244f656cc6a5232277019aad53f271822be9f5a84fba45a8f9adcbd4a305261195a9d256c38ad4c649a7e772b)
(k 8 5 13 0x1323a5622166d2322c6568d5092b12595d2c4c8fae71ea102a74be570f087b9e57737c8b11023750a46b053e32c58942e512b0fb837cb1492a5e525215893edd102958c52570915ef58ca34538c50815d9b542204850bb409f562284508f57c9b46090a9c87d388a14d5ba8107130a7d1a5b0e5508dd0c242c9616212c5142f57c8812142ed027d58840b146ecf465865a067af546c3e2e9314abb8bf9789921ea58584061e4045d94e5b93dac678bf458992d5772f0a58c90f809bb0b7284592ca4bd47393f29a294fa8b87c05f229c990fa2651a22c4cc9dea174a6a644d93236a3656f91ba49cba2c4771b484a851a08d25cacdd21f014cb9490a4e538426334b11ae785a7ce60b12857ee51cf2109997865cac4b56b0125edd7281f5eb210fa4be132b7cc3c7292f3e4e72fd3202d95c9980a32e55ac9cc743))))))))))
(br 134
(br 90
(br 88
(k 8 5 13 0x949cd029d07943a644e89d398f611139a053e264cabf0f51ea3d5489194c65408d3123678ef32a050a088c5ce6711a6814f88ca04ef11d9ba46f546a9c1ed0234c8754833e4e33ce6814e86ea1c88abc45c8a88db0c8e9a13c4691529c8d2984b3c1ac5f83aa49b88dcde3a5364657c6795e10b4d22e879ec8e22ef518889ccd34f9f415e42c9fa6485ca49e71216474ea949651a4cc99bb50b4386e9f53e22b4710c2cf4da5c8c8d87d147438fb3f91c45de9b10a10a6f07535afc3c8ea264e24b51d131839e4ca42c1d57e6b4f8cf31823b31839e4752cb9445ce24a4272718e9948d7291d217394ac8c9cf3121f178daa4e60b2e50549f4812d885b94993caec7793b8b888d4c778794fc2d364318c4dd325f8791d4b23184457f075490b1ba88afd3e7399829a044cbbe268f)
(br 136
(br 137
(k 7 5 12 0x11f2728f3317667839a242f64667832a1527afa0447a2d4e043a248db3e8e48c48cbe879fc75330e74488b1173f1128d43d7d521168911642e4e6f02ed131d9fc8c08742aab4745afc2bf3145b9d33010de518ab9574c9bd5f96853d14ae89fa163a46a8e46ef)
(br 81
(k 7 5 10 0x51d5305f27da6711475f89f4eda71b03aa16622bccf15d8e91d46cfce211a4f4c4dce3b3f43c8c1f65227d3f93827cea7d15f9fc765623a474409f69abf9d9471a60fb4d5fd4d3b9289f13f5f0eee7129a98be2255ed3adc1c27c5dac353968cf8d89ea1422498a648daeb0646ef)
(k 8 5 13 0x29ce717779bc54b4c26e7e09b9fd74a977c8c8390739e9a4b666047d3553076988d2045393e574a2a1536ef91891ccc534d38da676f0ad0efa69f53e246ef538235df234da143bd4e404ef4daecf20a9c3bbc548a796c5d0710720ebb96ccc23b0754b4cae8bb2049b0d346aa67e29caea6ddf2343cf4379de26aa2887969bce642c2ee5a265bb079984f93546c9c2355307698a927a968793bd3c2657621d533f09b3ea7c2253f54bbe46e9069a7c1e53e45a6e6606910a754597b3307399a7c9924e09fa2ea6a9698459bb534b6672583835a161514c4e66b3a9e439a6a810d38d8999dc8b85891a3439a250ea925a4b63699262b085e8da164744fd3242cf3314b66611a790634288518d12bd2629f91a6e02bf)))
(br 64
(k 8 5 12 0x22c4ea261cc39a750e890f2a69132267377a9c328d68989acdd461c499a12bd0a7212a32bc8b3515e2bc298893988935a8e6a8d9191343c44d3a5d96428f258988d25737519c49393717f275192717e29d468d91bd652cf0a344e6a22b231375f91591a8e4a28c52c9fd84d63eafd0f17e2fe6b1317e0b2bf5850a17f358ac6e1227a1ecad8bfa8ced471d0fa2f97e1c44eced472983b9c478bd778d33bc448ef919a7594389922b4724b0148c4593a2730113980c9ceed35f9251594cce44cc06270b)
(br 96
(k 7 5 11 0x44e3a226734ca2489916224e6225dea72664dd3310e8906939c4d7a15d9188d5f8ef899cd3a12347513134c83ea2c44a649491745a3546cf0bf4d86eafd3e22c1df2343a529b23a749a69f468ef27c49c94d2c52ddf2374a6d7a3bc429e4089535de6d478a6bbcf2730d645afc3bd12478bf45c4d330b)
(br 128
(k 7 5 10 0x2345fa46e710a1f44dc9dd30b0874c8a91dd1a246bf14f1324e89a35ce3a44e512bf226ac95974a34748aaa5abf998e991896ce6269985cd40ea13ed3429234cafc276a39b89ea9c39a6426552a391b3e3628c3a8f224f3726f33137234cafe4b1d)
(br 152
(br 56
(k 7 5 10 0x10f26469c1c5e85dd344f9cd3217b4d77c2c2661627c4f9ce0eed1070794c936ef85891b3c8b8cf91bbc678a977854936ef919a70baca1c9f85f27da649c93cdc46c8c4595247672896789f46c5dc1dcea31ce39ca59ce77768679dce79493933dde4e61713)
(k 8 5 13 0x14d44d7b17089cde3628e0eed27ca6a261de2157b2324b296791b0a38da144f62f4d1125fbd495c1ddb5311a4a64a46d2344d0a4a48f2143990a996e88548d124a4d31da94a8e0ee711e4f94d77907132ef1a667854c8ddf59438dd1ba9b26f2313a2749f5e86d46b4d7e4e6270b1120bf3284ea2c9f69c2c4941bd5d3a2728951b3cd22b4358ee2b85fa2c8f738d385d34a6d644e61628c399ce7728a245345fa26cf39913518af1babf4d89b1368b4f9a5da1169d0e645a7c4ea24438ef217234288544a6d7a2eca91dc5ec5c44e6a2f51b1bb2b2bbb414695afdda9f20e46c4fc1dda21e3bbd59f1d123a6832a8e0ee7176314652f4e64dd230ee0f27377d2d0e5745e94d235f93989c2d3241))
(k 8 5 13 0xcb17a2344c95e9b2311e41d1ad31de91aec53447c7421a64ee4f8ef4957a7310f678949098bcdc4a59f0f3988da16a96988e9520f29939bbe461a6ed1a677c2e968714bac93e1de9934c3ea2e52e46bd85ba423c33d3a51e965d9de122cf0b12d8b89d85af46786ece6e648d5b1d77c4c105762729dc75298388d1525f26dda10c4d51a1ea8d94cdc77c8d9ea303bc8c5dc1e52091a8deb29679130ee2528728ea7232465190994b9d320899a5125dc5c8bc1d7a22e54ca5332728389f33e36a328e51e6694c4ddb61)))))))
(br 70
(br 137
(k 8 5 13 0x10f213291371528aa9c8ac25d32314715e4eaf612e710a2fc4e9261dd3323a2842a2ca28bf9ec258a26411729539330f13248ca8dae1ead65845c3cd31ce1170f388bf9ba6422d0a1c487a1ca2a658b5d4ce72f90ee126e9778cf1baef2ed3228eef132568992b4e7a3afd170b14e43c8b1cf478dbb46989118284cd5d230457b4e73171a67390b1ce91d1d17578d3028f61a2c5d7a2ba9980c8e7e14ebd2242b50a29c89a29ce2a454af5a6f9af8aecfc2be2f45098cfebadd77821e7e2b68e85a2c21e8a49e16ed10b45ccd7f11)
(br 81
(k 8 5 12 0xf519e9d0aa5351169aa54e15444b042aaa5322a5db272629486ed767617f3b0d33ed6c6086b45872b0532dd8886eaa488afddb0705fd3e2213e54b4dda1628ac25cf1b1524dcef589ce0d6ef888c50676788533d3a811eaa95394b314808e23be229b1ea444cf3e87a8aa6b5faa43f888d3cd69f4c8b10854e8358fb3710aa758a0420562e726ef984c8c408ef33d5252d822a4c14491d23acf5398a444102cf58bd43e53a89132a731646152ed0f94ea242744468b3f7ca9da717)
(br 105
(k 8 5 14 0x27c4e84e9ddd30b0ee1d2a988c1c0e29d3585ec9e7af90bf858a92bdf22fd1d1ca24474abca9aa60f1109f2a68a4062af9999f408e9f67a5faa5f22664fc43ccd53118384566e99ba4989339486f13add8388ea2a1ad0ea92b66ebf85a2c918ad9e8c17cc241dc898d82fd173b222755685f90f1154bb42a4a21ea9d40856a151552cf211327748f91119f888cfe460919ebe61ea943a9c9a8a729aa98887ca750249c274d62b54e85103150911153ebe69a2f60f4b3c8538c144a743e853c4512a9439294cc5695311425d31708745d4e13cb210aa73891522e9d40824526ad25656a9dca3b4a714e439f552b1)
(br 145
(br 57
(k 8 5 13 0x2f6029b15230480981609224768ee94dbbc5f8bf4da7c46c3bd37112222462a799e8f55f84f8e58895dd23d4a9588ef2c48083c9d2c177a6c205529f999f414d989d3335e8549b622275ea515f31717243dce1fc44a750e17a39c5e92277a686e9dd0e9d1ba80a6c9a9f29f5f81f44d9c50236cdcb9589352a299a2acf74c246e9de3bd821acc50d71b1df111ba4c5df4b43884a22ad07172a6d622743fcd48090154b3dd299)
(k 8 5 14 0x8713e6f10e18af99999f17152a700c4faa70aa37549ac3e865ab50e2f54e314dd40480c442a88936952872224467e87a9cd6bb172216b95786b32c7cc9d3a222810a22ee2274af54e7b18a3755e133011cab14882bd823049eef3e696074a6602538b12da4453a74629f2799390b162af8a8c51ca67ac47c94f1ca9933d632b04f9f827a64da870de369ad769b18a22a2e56347578e93153a1b4315155e8f54e0afaba643f8cf80c9c53c541bd4e3d4e913aa73faa59618a6d0cf72abc85842e22e5aaa441b9ce09960bbcf927d2c6784c89d40ba47655439532c127c9c7495a2fd8a5e867ac55f154d94c408a913a8113b013069a17a77a162231498a2a80d3442c445c8a75e8cb7cd2cf2122811ea3e61e77a9ca6c242f8ef88c5d623d5170ad2c4ff151ea53aa5d293))
(br 73
(k 8 5 13 0x3b483c4445df21165493a2a4cba8be5028087d0cf42c25830f1022129d28b9c76a222124262ef945426df25c8425f29b41cb2858785c98a517385c8778bc2408aabd09a69c4cb87be4858dd4263a0e23bae5db07a59e42764e274a91ea9acde2e85a224d51113a22d528ac2dba23a94b3e1ee91ce1db279b9075787d1f2512127cca61e39c7692973c1c426524a5f2475db0f9f8e71da73c1c424a77c81735183ceddb0f958af0faa9c3dde3d424576122538da6742bbc7694ea9152658ef9a94b29dca2174b4de2add06d15f1511d2be9af57cc3e2eb1)
(br 153
(k 8 5 12 0xbb08f58d148bc2458935094a4536b112213ca945ba5df0b15e0ca919e962ed0e583c446584a5df0b4d8859378ba3c838bb262ef85a6c29aef4d9db4b588af115778c145c2c93c45d2dd2164fdba17b0b8091113254c0454a2a76a221d5730745afc5893526ae9779350a9409821be2ee9072a762f096789f21c21d233d2c5da11758854a3c9fc3c1e22098ca69a83c2c4fbb4182ef1828f093cd5829b85a22e925620ea947ac5ba0874a60eed25aa3a4e1bb5383c457e73)
(k 8 5 12 0x9bc2c239cb1120e8b4244f9379e962ed26e4dd162c51b52d374c858c9c58d3e222c5dadd236425072373d3c9273747f2e562e71f241d163d4e54443a89d6e8e51626b93c1ddabf10958a524242c613357385f9633513784cf42c53219f3745ce5f217691132b176c3c949da4444ddda859e90b0814253a54b3dd22a5622c44ecdc72ce4959314389cc1d63456e87aa6472a743a552810995da44729f21c4a89d3377aac61f17)))))))
(br 95
(br 76
(br 81
(k 6 5 10 0x16f9ba46f9083d4ccadd0657a87720e653b5baa91133b833be42a8fa3ca7c33cce35a04769253d4b58914b64a657c9de4e22c404cae70f26e88b2885190bb50a9d272458929464e224929de46c5)
(br 69
(k 7 5 10 0x6b56954859016eb1444d8a2cdba1352aaf43e66ec5be95a652163e44a5ba96ccc859f31362888cb4489955b5d0568e9359544ebd4a242dba3750f10f5689d9b9bab311183ccc6e8774e95b1332aa49089fd1e22879351e47391b486164f1ce09f47859dc838dd1e61711599112230709d1b5baaa91d1e55521c2e663b499c44348729bc2e2685)
(k 8 5 12 0x860890ee16219be4e9d24442c80a24861124931a1436842d5a36a46723b4f90daf55484fdbb11428dd216910dd88a14ce8717a2429d768a90874b101278870f067358496974721c9df213b2540424e43a3c4dce11b5493c8d95552e4a6ed3c56889be53a948aaa5b497ac9e160ca46c9f5324a3d64f0b18caa90f769ce1ba48d3c7ac9e1643429dc194670b3328ce36c2dba0633cbe58a0fabd0de5eb15220ce358cabd05127e655eccc37479359331821e4cb0b33acc426464c5da27e99b0499a47018898d0a9b)))
(br 118
(k 8 5 13 0x1dc592243750a9b12524a9f3cab40bd93c2e4a8c93507593c95ba4490b1465ea7c4f89baca142569f839ccf29d10b4250a5c89da169aa2c1da2685568859b47f22449e4a23353839cc83907a988b1372785a153a51216448891e53e22c8594492a7d5a42c69b7449c59a16165124e2ccb0b4dba26cf3254e839e9a8c82328fa7b4c73a2ca30b54c843e84e5ba8544828a15361ccd321469a667910b266513b90b45c4c17b534ccf29f56885a2c99a169f08b3ea8d725a4459f4438e746516232466668b859d493a3249444d170b28a155311079479364ec8710e24e399e5cb4d4e8a90d33e90759a74256793993324f4931a7d0ab1)
(br 153
(k 7 5 10 0x5c9e449d214ed54dd1362a5160eb5507daaaa53a13a8b62ca42453627c48a6cfa5551525aaa8a9136816e8d429ae516bd0a96e849e76a93141d34d9b8b34964e9d8e89d26c9b935375524dd0a8b5ec04116734e8691624d4db3c19552073ab936856e88b1124b52242a6c488dd4290b45a7d7a27c21d532513e4592d92ab445a5abd17a428e6214b110abd4db760f11)
(br 146
(k 8 5 13 0x42418a91738a32269d13acf0c5275cf0740ca48095234c6793e33d3ac10d349c27e46e74ec04d2202791523a4749e53b0b40c749194789a0e0e641c8685166914f822e628088b40a143e907a9a46914d92341c44d73092262050a8b4e8919cc42a6c21537016786510a4e8f3211164ea041d4fa9108b4e94b48b4c5489bb4d170185af42a6461532349d7a28f2b12d59cec4fd555489f2e5ba2444fa145c95554a2d5a244a924e2a5299fda57b5383c4426ca49f522628459e4548f31127e5e8bd898650fe7d07f0fe879190989914e628ebd29a5722693d256609fa1eab1345a455a1a7374b49f83ed1d3fa5c4c5192d25abd2c25ecad453987354c8c51949204f215b3110ba4da4a22457a4c52d67c9d3af9)
(k 7 5 12 0x26f0b13a276172922a275ea48c4e6534b9bbe44ac2b4a23157b39a98a38d89bbe48a8bd9c894ce454c566ed385840b750b20e678aad1c9ccde171d22609f428855cb760f1109d9b894cde1615a2750e276526589be6ba8b113948872525ea3a77089a053aa30814e89d1f537588855ea6e4646d1322a51ce62b44d84d4e6854e9150e67f48af42e53e4dac69b23738c509b913a3c8ce69d535f309)))))
(br 105
(br 88
(k 8 5 11 0x12641c538a7329cd2225b07212b33ab941729383b747c896accf98b8534329ca733facdda9d08b9cdda09f7686d849fd26213350f6554794b4849117692d8bd44e6e548ab47688bd84732a53a205263b53b1da87aa82668ec2d3a42d23073a8f927c6e94d21f2b256632168ba7dda938a9f44ce164ce2e45c2569fa69f5f2266489bd09728489f427e6b095688a9f47ccf4ad12644515093a8ebf7d7c994518ad728f927a7d086ad4f9e431946297174f854d3c4e62e9f85c65da85)
(br 94
(k 7 5 11 0x1e613130f29cabc0ed389fe4222eb908990ce4408ed908891f4f31557a4c4388515f0b4986b12588a530744c496263b6430f22e21f1322321449bd16a927a1bc3790a8b242215823c9fcca2167f1da929cc45a5643cef1310a793891339c48527214f3075c8438c110f5534994aaa261db313ca15129d1091f4244fb2b262ada68959cc3ea121fe56b3262ad928c129b5b9e884ab4849527d2228aa26429f)
(br 118
(k 8 5 12 0x2121dd1e4481c43d2ecec653f89dc3d172105122d1e42d2313038a7c918b87722c1de9691073a5a7e167924a25313b091314d53cef334890b90845cdc98d2cafa1f1323685c84e628c4387921e1609f3c8e4e21ca8728c85c4ca3314280ea73ada7c92be4298489f53ea310b3bc4ca6c864e9d0fa1d6263d46d216754388527f130fa871ba5db087cc3c7ca168f24e0eb272ba8c4ce17134888b8df2508928a144ce270b88829e771b1ba4f87d1d44788ca3e9adda7c2e42a9)
(k 8 5 14 0x13383a744392290aa40fa71565134855241d3307747a1d174e9254eca5c5d5a0ef012420de8f9390a7113ea9242ad3ac745c92926a4a60edd13745bd5524ec8ba7c8c9f47aca489cd53a810750a945a76522421d64a48d2580a743aa62ad8eb9c9184fe6675749ba266750faa32662a67d9fa1c24ab951b741e4933a4fa2669fa2c23e66e93aab60f1114654d23438a32168745840a8c91a1cfa12343a158244c9acf435ccd292464feba1168599a1c3e9014287d1c4f34d038d2c95944f244d3f9493f27e244ba288af96a8c4fd2249e62798b845c9ac8e7f6143c953af9))))
(br 115
(br 94
(k 8 5 12 0x5ca2491c049188529cca8112b4f8992744c94c27c39a64e24ebe498d36464245389f7cc944ea161ad0b4fc1d662e48da9c2153a819e9e44acfa4488510a9f2a516425364a4329ba26c794fc2ce627e8509b6e89fd14b0a16134d91849502a721e1967299109838794264a9d21e84a0e0f29f85a15672109d0ee4e5129913d44889a9a56a724a4e44750a6f53acc3c94e1dd3a7b2568b8789cae49d22a54a2d5f13)
(k 8 5 12 0x3b4918ed246e53fa8c122ed368e53a89315eed3eac414e1b533233c8e52449b21e848633f8329fdca9358ab48892d0909d67f11243291262154627653258382b439a7e9a29a75214ad9aac416291a581d5461d69a739188387941d46816e87720e7316691a0eb14eca61213e2453a24e94d2d267929a12695a3755256499e5cab10af85c4c8d9291224464a949f4274fe3c9d60ea376ae4569134891326c94a4689a74de20494c84495f3134591d10257e26f9538929dc0e67749c1c42d23a68929e417cca43d253ca4e0f21022ccb397cc4d32c5))
(br 110
(br 118
(k 6 5 10 0x1ece3172261bd3246c44d1642bd0ea1c662b924a27e77438afa4ab95183aa8e23071339289b0991053f4d9891123d0e4de260fe1e53ebd90c2c27572095a66794fc560eb1)
(br 136
(k 7 5 9 0x11d44caaa26892265751342a04408519ccea0a791a8d0a24a9f10a3aa8e0eb90734993526a45a6d020fb2d15e458af29ccb35448934cc77a9c4fd2543a6d0abd12b48dca41c98c8cca19421e7f2389893c949391d23a6f9a9949f82b9be26855ea649f88b9947d9c9175d849d33379d44ccde47b960eb1)
(k 8 5 12 0x4a4a9896a6652ef042c254e2134d3da044e627311124c9074a4f2154897488ea6626c108b24244a7d8254845ae42434d3992183a74ea13b4fb04929caa90e99984fb0445ae444ce69d77cd445925548494e662ccd3a09d74cce0f2940889a2c067306667d74a6c7492d10a909e4fa26c9311c39ba5169f5e89b2ae8f1721522a53a5347c5c2ecea8a9f44a44b6971749955296498bb3ad366707589350ca96b9489b1426d1ea78b13a5df37067a78a925b5d77c8c2153644c306524c69a79398949293c81f6535739b065a2143fa4c8e98a7383d2d330b)))
(k 7 5 11 0x93628934b64b5327a216631d18a4ad0b091174e8bd5d853d4d37728b10a75e9632313658c750a80b3ca590a21c4de96996288a8993bc8c4d8bb0713bd2d32c56588bab458a4e9589b31895a9c266ea9d498712b49d59a14546a617a93196214e317a5b169af90a72c5259b8ad2c42b5ca919e9251627131871125488993892153af4274494e51de975348ae45cac52649626ed)))))))
(br 124
(br 78
(br 146
(br 95
(k 7 5 9 0x2f5230a29dcbd13e2977795ca4e70917a2045e9fd661fd230fe2b0caa0a64698a1a0c85520f2772a5490a94c87d4f89b9b43ba651ed393c2c4a4ee0ef572f5662647f121a0a2d522f467a8e4e1fc872b44248f94916c515259902679f4e713)
(br 105
(k 7 5 12 0x9ecfc5ec9c50847d84a13288f4a5ea1c4a19088f1945788b47a52f514a1414cc9ca72135859994989295081c53327478992bc8f13250d0642773c88f4bd0f0b050d84a392252ce299050aa65f297697b132523c899b392d242e553879292913042cd043899253e5a2a66e0e73727b4172c84fa2bc7908729d8449cac3f85d2a55e771262154643b954317)
(k 8 5 14 0x24cee93b3c28d29848b31e44d8cf3be668785840aa4730a6428e640a8cb38bcdc44d29147171de4267e2133394849d162f4b62c8c1ce2e969170fa17a7b93c4c93cb4de2f41ac3b9e57b0b0ad1f6921cc1027d9f9ac629e526315471715a2572110e40d86ca204bd0eea32e9172f4505523eb3ce713a585ec241e57b0b14b6287928d5e1f4a3256c5b1c5e6e113a59527d10162af41ac535694b6296b584fb1791b245e8bd919292f61215ac50a5cad8b2918a57af626e7)))
(br 137
(k 8 5 12 0x1dd0a509335149a90152aa480880a257a4d55a8597899192a29cc5295aa92021e57a21e3db3d5a85a1c7449cee23b491215f87722c7b64cd55a26e4de6a7308b08b4491d9208b32a25a685988879dc49c58d866aad0e63250a2154233c8495f5f4dc9b9275fab66b3197bb41ce5243ca12fe3a0204bf3f3be46739ec56a1e15b0914f2343dde7321e103215f90f42a2e861cf33099a2a673517e2855a43c999a881252c19ed74948999ac9c45a5622d5a20443a2e6a2f473a2c8b942819ea165ec5)
(br 128
(k 7 5 9 0x12f29c979a61472f5fa6497877d0d4e4f4a75e87acbca1b4c51afd321533f4cc2354ebd15d90a5e28d7e999bc8c21e6a968282bf4ccbe4e133354b6430b13d938bd17aa713569a649e9e4265ea4d58a87a183ca4c9aa5a3c9cc214c543842cf57a2fd2d17ef54cd065e3143cadee54b69b0f)
(br 139
(k 7 5 10 0xa13255a15b3176a1426e1e43c927589c49b8be8569cc542e521e24ca3958408bd4ae1e93192a342b14a2893628c5508c50ed50862a167b0913d2ce8a28a7318aa3649a71d958d31122166f45137126d350b948790f26ea342b166208f38a4c9895b2c53d9683995293252a39ba85eb2f)
(br 135
(k 8 5 13 0x42cf453c85caa10cf908bf162c99a87f22c3c926cf72ab425f37039ca66f09246286849e43ca04a139a9e7a5348488f4c8a50c1b6c24bb2f10939afe6ac5212a697a12149a1414f3d079a1c869a7362bbc9b99229d0a5e843a2c9e90a1cd4e790439ce1221d4ea1728a708b49a14325164d65e9187110e3ca643ca9c22d7e29cf2e5a19cd8b312464f4679ecb393821e7ad34289928439845a42a94cafc678b34cac427a91b4d0a34d5239a1e8611eed0e60d6d347dbc398a0a966e15239afc42885a0b4c9a87050975261164d2a6bf39b3c4996648d5214421e926f2350a1c4b112b24da68f39a665ef5)
(k 7 5 11 0x11d4b4126858eb245692f1434b628c515ae51cb2f09acddca859886d2967110229ce65893743a52a10874dce6bf7ac8c3258a1924bda64284fb4c50d364eed1925fb16622c454afc968b35f9494b5a72f17e1dc969f45fc250e2fc27e5ed34cc8c0fa282969dd32bf11b230b30e25fa7d32d397c9deb0b))))))
(br 155
(br 86
(br 57
(k 8 5 12 0x6333c8f0bda9a9c4bc53cc5ca15d415262a91121a182f642e5c094344e2a8b0a89c438a44b1a98b59e48ed6422cba98cbcb1a1854b3e264bca892f72a12bd91a344793521e8bbd423dda85a2e7fa888f968870f29b0c647ac46592516343479fe1222ecb24c45626043a9d6e1e4f0650f32f3893949642ef089cc48644cc68f45b246289321e5310f4389945c65589fe5a494a69624f50e46a1476a2a57e869284c98c7aa2ab1a69fe1210c7f315caa129aa088f394469ca7f7688724493d0c3ec8e2a4540fe8fa8bb62644ca6a8444ed61fe46918480a3530514890e9b5b0bd27c4d16bf)
(k 8 5 12 0x454319e48b91367a4c3688bc9672226cb27853126a78aa1c49aa4508a159843acc8798d364c45e99c2fcfd260e4b303961e4f31a6c933e86790d4e8522a3b55f898afbb41daa131b2e860e2bd2563162632567179c859c2c27e9364c5e4a7f038a5e1cb2f98af61e12597af61647438d744fc4ce87218eaa49f83cd961e8517f15898429e492892cc45142b262e8b21664864ccca6244768a18aa1285318851922c450c4cfe4250a63057a5f21649426d24a2bc42bb592a949842d7f150fe85a644551764ccc2be8bc85924bd535f98c45d9242d7e214f22142bebf1528c4d168f))
(br 98
(br 81
(k 6 5 9 0xbf0bf17e7f7282f974c907d44afcc67305fa642429cd1d7e8b8985fa2c5f94e45ca62a24cc908b6489fb943f9326350ce62e65)
(k 8 5 12 0x2b66302f9ea1c9902ea8486a726689abc143159188d27aa1899fc8599225e849b45eabc12f4ca063a204873690e461095f93c40abc808ca2bd93330a6a148e9e65e2bc43a9c3cc69b08d408a1368369ce469f55e2349f902a1142993f840a6489889b05cea742913494bd08f57c544c8a10d717478ca3d10f4c8475030f53a14f2931920f32f11221d4c5e9ce4bd7e9922aa53193d1ce9908d4094f15498b5c5494ad6529328d0ca4289494b15978992345e932659cb9cc909ad0c9e9cafe268b0862f6868583c9442f61e8b42884afd822342e8b287143849fc219093681d9097a90d0e13391c243c88d43c2d8243c84c8d133f9bd425ac22d7ae7060c4c60974da21ee540a854e42c7944c468c11831303fcacc7098ea844d8c189b9c3963a4a4a1cbd134692f50c44ed71d3cc3d3273))
(br 94
(k 8 5 12 0x4c936bf85c946994e325362457e26d0925ea7952d310b4592342d36c914e79136bf3e8324fb2114f3d113458899f53222d4e531924551a4951597828b26429b1254887154afe02485311923cc742a682b08d39c8d325e5fa1e8b80c551273113908619791d153551a653a163262e96d16622944852f4292f4ca16e513697c760217f3f17f270a912699304fa64c5c4d87f0fb2f698a2a728b116a95fc2e4a65)
(br 82
(k 7 5 11 0x20494a2ef522e7ac3c4550e26c632bce540890a866344d1ea1073a3e027a86d10e6550b04879618b847d7cafa1d178a89998c18d1d9c9fc2167a2521162f3d50cfe8125e8a84e6666389a3d420d6b5a5f710edaf88122e5225f2343c544be530b7a847a530b14e0d67d978870db4b3fc5e4ad3)
(br 114
(k 8 5 14 0xbf22e7a935079a1897a64cb0f80b0485a2e4f60229c98c75ea7385ad0a8bcc442e5243d328b99422d7e25ecf32c051a046d862ad329e4761ebf0979ce2e5fc9424e87cf5a7013eaa4267238a90b0ed87d0ccb28d9e0794dc2c4bd970f4c8791233188d10a639c9fc2a6d348d0ecb13210aa710a7f3e91aa38b824b5385ccc4298c33d4331b2c234b60fe5f9b4c6d34786d1ea8545c7d06d4c8fa630853c867a471792b2c2466d9089942a6c43899234fe33e2ea34088122e849bc2a687cf4f540826a04de17c87995331d10e133254c4ca1bc9e99596ed10f17e7f318bf051a14fe632890211737a1f2107a98e427f4c9f423e2e23c25a9c2f9fd3249c4b69a7f588911fd7e6d22e21e661ea87858b11da60d64bf3fa34e6a1)
(br 118
(k 8 5 11 0x2a422d520f5a623a5364eb12a592f5047d844591e85b2485afc5797e6f54c94496421173cc95222161b4b0b4cb38bc94fe2c317133550a2584e22c313a4c545f92f859211e62f250930bfa9a867f31bd4e6a111d21315508a19884797ea115e8b050b4d1e22c24b4ce6a97aa347a81c64a245ead35484fe9af51a622c588379c6c28f7aaa446a6d9226cd324a27a8769acc21e9b3c9331338bcf4929fda663044c24c60c7094d81b4bb0b10f1125f2e90e6369a3c4c492c2c979253fc5c85c9c4bdeb0f1129292f7ac55a64f44d98d1511e51c2c9fcc6f5849cd4285)
(br 70
(k 7 5 11 0x575fa64918d325323a78af116c9a0c54a68cf2bc40a86822641cd9ebf14e39ac6d70f0935785faa51622caf2868223c1ada6a922d330b1532c43680ff4d36a85a71585847cae1e91c244993f91850cf4b115223c2c9531d58a4c07f9fa8502a3a692d33c2bd1e9328e5f17)
(k 8 5 13 0x911229b27a43aa43bd26968879267320612b12464a433e1e7321723488670ce42e46914c88ea168b54845c5546bf0de4995243c4ca1e8bcfc929258bcb4c13182c4c6af057b3c2bd0945d9e55318cea3408bf1211be2ec110f498a1d34ff092132939a84548c12a51e1431522b0922b27af887c244544590e2d87892a1e16a91264fd02a1a6890839c84adad72f16c3c1cc9f0b102284e7094cb4c424fa0fb3f0fa8b548810fa6510991a1d362254612343b044087d494c648d155190f22d2543aa43e90f2031d32a65a648c24b1d31a1c2473f1026343b4c698d38a93f8b91722e7f18d02a30fe3691d21c539758214e87699cd4285))))))))
(br 148
(br 98
(k 8 5 12 0x4acf50b2a3257130c143860ce62f3d2127a925ae8cb1965da0457c4e7aa104dcf443bbc4bd0f135282ed3498a271d4c8a0d344c997312aa8a865a4e632f1de26ca798982282a714e2dbbd033d22a3050e08b53994e31346814e93a6cad1326289c744791a126cb8b8cb84849931a69b54f3d50c3c908bd14f3da093d2c72f98897a3453a85258a846a9c2671d958a750e42a112595a642354e0ca73235328b89b9c468630f3252161948d576268b4c8929b489a127b043849cc9592589a1211b09399fd4257422d1b150fa5751545c4d46bf)
(k 8 5 11 0xa7931b0a645849189b9c22ca942e62bf5e81669989af4549da1e473504459151ccf2915eafcfb250bf03b9c6268d2268f8a897a273322a6d21e132798987945e4a7d3290f4742ec5443e3aef0ba4f44be56297179eb4e3a265db1313f1ec297174fd0e7f2168f69c954aa114e2a458c559623446c2c28e4e1672f85a95a626423e16424be7d1fc76a461168d85aa57e1a6a1c9c53c8c91c244bc5f9b6122ec699cd330b25f1728629e464950b69a944c891cb492c24969030b5f9f542f5))
(br 71
(br 169
(br 105
(k 7 5 11 0x43c3249a10a52c3d42216a1988710bf93c2e4aed10b928bf8094a0c614f4d264e64b52180c3c53e4b0b50b949089917e06b1ea96de4d095aa6a208ba1c76de71099968a1a6643010a90d6879e8379f642a78783dc9e16f5)
(br 95
(k 7 5 11 0xc524a1f5ca1332556c44292ad22dca22d8a292c51425255aed3196f152769cc476df497a846b16030f1752434192c2c22eba1cc54a2c3990b459964a2b4568f273044aa55d56a2dda49445ab48e8adaea658b13)
(k 8 5 11 0x2429980ba6d49c967b171ea49c5392c2c1cd1a2454a6f0799290b10e65865ac527177a8531271722e7f628459941cd428519e8591749cc6f507350b14dec9262808999284592531bb41259ea84ad318ad4cb1626e7042ac48487958cf464c4d5a1e44250aa114942b24212855084585d31a159313769211260faa718c05ca2b5432c41fcc64750ec10a92b4e649a345491a0d65d0a9359271797873073428733e98d620a9399ac42a02506929343b25ea4bc5395b210ad14e80d3642e515a28851a6845ab5922032f0db1346cd4486867781e502991328b89c7456942126a112639cad4e14e848f32b1031d778849cc81121ae98c5da728ea5e8789cf58b0f)))
(br 162
(k 8 5 12 0x22e9592742ee6c908ba34439f41f502c564d2c3e8ed319114cb9c8484cb9d1509929531405cf119392d13264d2c2a445b164abf85d0c45dca5291711742cc485c948591722e8d57843c24af50b159244495c55cf3307694b251db318883e943251422bf2f54bd492a962a088bb662214870a652a664b2f03ec95525085064a80aa4729e5332785b4c4955239c4389ed7c8931b4d422a4428650e6853ba851a11aa90979bd53253e84be228a8a90fe99928428fe6350b4d4a0dea1132458c155c57d433d31b9c0fe6350afd8b13)
(br 137
(k 6 5 8 0xe727e4583f9cc54a2caabf1ce4248b5f89092f43b4d4b1514a21d2154a6210ac939c4bce626516bf5684fd32d339caba7ebf928cf494699942be2aa5031c3ce78489990e21e5e6369a1542ed)
(k 8 5 12 0x45c92d2c394fa4cb9c0993eb960214ee59893145e961324f54ec514e4c8793eb9472bb6570f24e8584ae9aa11e487878c53d4409da14246cc5ca4fdeb0f8bdcc39d15938bf85854656ed18a424ba7d1497694e871da5043cc8453cadca3bc8d7aa642fed62fc77c2c1e43ca36032f4c83cbbd2f4394c52a12132c5a68a51ca991921fd430936899116ef56872c24485ca64c0464bd4fa1217a9c5da6387d0c4269645dda42c56840a8597176291573ccc9884be42f51cb31a1829c8d50b9453542ed9592508d43d422827d284a53192540532e50a118e2af59387ac9c38a434f304469daa10a956e5e87099cbe4a1f5017284f97f277aa6616d3))))
(br 64
(br 169
(k 8 5 12 0xbb4c84caee02a127b0f34c5362e0e6a78790b0cb9ec5c84b9cbf928bf11b230a169c2c4bd1a3e850c867b0f80b94085142a99fa1c5f9429991857cfa46c8e1214126afc5fc8c2357f278588d0a39ea464f6564fc95a934b8e91d13f918a92be967d92b262e17ea125e23b3d53849c748ea6d924849cd3453cf49ec75428527290939a6854c8c9cc867a2641962ec927aa18e9f414143cf448d0ea769a9424d420d39eaa4a53588ed357e14f3522f1d58a361ef5050a1c9097e99918995361615e484db3d23424d42c98b8485331d14e1bd7657c909b4ff3d22e8d0a72433dafb9c21caf50b2492932bf8992f2da80852d75eb211923269a14f4d46cd429450a66867788729c9c97e9989c745088d0a1a1d0626295de07da188d9a9448e82e9cd428753cf61ec5)
(k 7 5 12 0xe723425e8714f2b9eb4c44d4222725405ce4f5a71d22e39c84afe4a23490c2e02e5053c9da613e50b2450a12d39e90b2829594b92c5c14126ace16bf15229b2785b4ca1860c968e24a99858878a892b262e28450c5e7b233e8cf50d2b09fafa172748c518a3afa471746bd40798bcfd4e29e3a4551746846a6c8b88d37a859208b9ec4c90822ccb1d89a65ce24b0b40492a8448e1689a657ec5))
(br 70
(k 7 5 10 0x4be2e72a8445a12c522276897c5c4ce2ee550891c2d8b310a948e2a49c93d6e162a6a108964cbccb8bbd41ea9b2235518a796493122ef5182c591bbc998a96791d4c862cbe1701262073c265e77508892657a22d8b13)
(k 8 5 13 0x84a8426942d314e16484a85922850969cf4494f55055273838ac59245c89c2457e26e713d11793a56b14f92b22e87287133f90b2174909f1313e9997b4d42ed025f4969a5b1750834cfe5f864a14d397a8626042a2d92a917e45e5a27c44cfe9927a8989f97a15a6a19290120217516a90a245c1e61629c1be427f8bc943cc0532a1728a5a645390b77c8c554509765e45d0958b2449e4228450a126304fc96169997b4c4592584afdea7d13654879485137385849f97a65a622d7e0d69b2a44d9094f9134cb9c10990d3d2f4c820a824f62279133214fb4cbf3e85f8a789c846994e77c445f9a64465a42cc512bd2263bc9ed7c4ad1397a663a24abd28c47612a16485386350c544c850cf6bf137390926c8e9232ea857ec5)))))))
(br 133
(br 94
(br 95
(br 69
(k 8 5 14 0x4cc10e871d0dd948a95c899b745068e90a6725a9c446e8dd4d89f5c839c6ea6ed28113e4a65a58453a0ae6931509e4e532153254e89cc949d0ea4e9074fccd72ed1353084f89f8a90ab9988dd1d24cd476ea6c9d22a4e93eb992862984448f2850a1a05371516a3a5662e5a7359bc24429322652508e854091d1453a48492d3c4691d26d1c8e8a92e442a764b37698a7a6e535cf250ca9bc752d054a75cf214d496a3a4766a8d24a5a69e0ce854e9314766f5d99c049689d998196824f0653f8dd22b4127aa48a8485494549e524ff4129299d5552b924a8090a9da3a5e22ab290925a727f272425394c93e6f13)
(k 7 5 11 0x549dc16b013ba748093a13b0148a7c3b88520442a74fe6b21245492a2a234e7495139ac25722e4d34f9ec888ee24a612444086732a14223254882495580c6d0a774c891085808d71b4f87490a225da4945061285809dc2161229242c95da7f4eacc4752527e0227c80d56660ca40865aa881849ac675991b10a9f23676891c6e03535a88aacc84ca44052529a052219c2d4cf531251b892a128533acd3a9b))
(br 116
(k 8 5 12 0x3b9cd3a4766ee50993e8990b939a74ef252524c53712639d5e3a1267d1de4aef09b6784dccdde42427537014a456cddca15299173099a8c155491a6e8893b4de3a94b961e8d14115325498938084da349909b5293265948930fa2ed12a515259a64779354965248c92c3c24e4aef1de6d5da6d02484468a9499fd7226f4513654ccd1113e24c99a78c14dc941f472a666f0117226c9b9fdca2645da6e4a0f29f0891232aa05769b1ca99a2c24e629f4304c98613370e69f13698844a666e80c3d16dd1169483ba7ce65144c9099bcd51225edd0fb250bb92912ef15321e4a9d4a536b5)
(br 137
(k 8 5 13 0xd31722e489aa8c99ba2c9b9376e9113b5a6a507d08d84a24e6948449ce4608da2c249ac066e990774c83bc253a55cad9b84e9eda65f0b94dc949014e9dcd64041928a9f50239c9cb4d72910c584a74f6089424d717498405522b62a4256b372029a87d92a66949399bb9d16af15a2b59213a895a8b916a1129939cde02cf22212db089d2e529abd0c3b95b250735ac569623b39049c968f450af2b51a5ac5646ef)
(br 144
(k 8 5 14 0x4fab4a1a96dd2daad8a7d6cf2d313653d32e70a9b089f0f299398a55987921e8756852c3ce74dc6c215ce4da746e840a6d761bb4f26dce2bc649a72f29a2e6974f0d343ce64fab4f30910a32421f4d929e40be7964b14890f20a29b42b74e6087c958a794e8e725a795c94f1ba448d356d243c879699ce9909f3c9cf1b0e605f39a25a69d76cc48a9331662bd8a1ed72e5738ad13b250fe4e83cb9439499412a47f45ae5a612624d7221c9369cbc1728b34d4a2a5267f17249a7dbb0708b1fcca42484a466b4e89f13a655c93509b9292d4d5254eb9c83a5e4bd4f4963755648e526b4f0738dc3c9a97222d254eb9c44872d3e3613b25266126a91169da78cd7355698a526a2969b0f008b39a169f554d93352c6dbb01)
(br 151
(k 8 5 15 0x374b91021ec935cb4c314fa584438b9aa97627c9354d044f937316e941237315abbc24a13698ad483452e5df1117283848ae4a09419b972dd28250e6e4eb244f83c9cc72d066e4eb4e4a1e4c915f151ba45687371baa789915e5d292795687344512d398bb44495a2cd262cd36264b550c0f2856e8569ce87377784f87b44b4c265bb291322648746937649153c887a342fb4c4dad51243c791239ab258a0f262a64264be4fab494a6dba730c15a9da10ac962a746e8af6982b66ad32e89f3b469c54f2b99884a4874db044daeca196b4a6969ab241cc399f536b504f9f4b9a788b1ac45ae55ad30d3b08d3888d3446ce324a1cddde1a6b90815cd36927992c249a909648a54244fad41f4ca0ee9f359cc376929b8d9355c9351669aa6e1e26c929cc126c926addb09254dc8c2153624a9b64ace6f01)
(k 8 5 12 0xcb250938a894a6612dd33c928814a49b9bb311320ee9b4089b5ac96130f1522d50215a7313239b744dad612ef040a66121bb29077a1cb442443d7341a1c55de374a0ae440949a0c760e0b54fbbca09297785cbbe9b091438abb66212634d731509f399311225053e7356843ce69114187a4d72ed0e5a784ec3c09fb3ace8f611cb4f3b90f2444ca7cb956c244f859ca5222cc3ed3c27ce677122ad84bbe4a79))))))
(br 114
(br 105
(br 88
(k 5 5 10 0x554fe45d5b090fe53c8da5a4e89794b176ec8457c754222f2f22e969fd5a12d8ba4c49c557307)
(br 116
(k 8 5 14 0x57ae449d1e4ed5256c444dcea37447d6d374084f86e94c599fe6e7324e4266e99a3c5b63211729c3c8f9ba05422844dd034141d3b1d0e212f4cd1f1108f9cc760e15da0a6b2780845d4309048c255b350a17ac766e8d1273e82a4dedd1baa14088b4557245422dbb21045ccc45a2b2fa69d497a1d1e20448d243e91d4e51545cddeaa5101a08735083bd0456a82b0c84a0a0f1d4e9414744041748130d064e1b490c1c92a0e8b99d4c203119390190d851e5051d07727e4f211113760e13f2780a04a79111417ac965e1544f2027724e4e8f24a24af59183ea7caaa3c49535a7d2e4e22271374505eb25979ce8a1bb2726a40a4709116274fe141a99174d47850a828f7ac94284469428f7ac766e990145322656b27a4899071a6ad49c9cc8aa2e6e2756729)
(br 144
(k 7 5 11 0x8d84bd5a8fa5a648d84ca3ca60fb4106e29e3739d2c27c3ed06cf274e8730e624c13d3273ad9e4506b68a87993a3d42ed08f08d9d51ea1294b095325f4b39a75db190a4a863a08ba689ca2e2eb909d93b754a1b51d046eab4d38ab404f479b69a5152728b4b569552b43ed053b254cc1c4e893a753301)
(k 8 5 13 0x129252252730d68f4c81434539a7ddb250994751f0722a0995093e6e1cc6521e54e6e404404ee9d32a3c9c9378e8731dab39293324aa9cdd1e167374043d561a09172ce6f2587a86b2870ad478990a11428f4cd3c3089f0d28f39ab4a094223e6e099479f41ace29d11ea1b08af11e8b845995326b04ca3d164f9e55aed9282ea3622c546669d8b84d116799d8a11429d23c5493a479ac52acd0eed8c8b9173410b93a90f1906ed05320734cc968b118394129438a644c9027d1ba22e6e0ea949baa52529d08d9b9ba9929a3c9493a4652948acc23d1a5054a103412a40fa81a0a94ea5245493ab39488f4a4389ba3ea049488b4782b5168f308dd1f503414c9ac3994d5153b2989d45884c6c1ce932959a1deb2f))))
(br 89
(k 7 5 9 0x9b2849787d7394f4bdba9914225f014c91932cdc405322c45ae5e996e8f50651ba4be6e733ca65431b0ca265bb2910f908219bc7f4283ed3c21642dd458dd1bc49849b9e0f2126a43ce7a6c2562285da53449d0414b2145b743c892a7dba58c2652b9)
(br 57
(br 88
(k 7 5 12 0xa996a5357211a8f2b66ee91ba2436745e8a0754465a1be3a127a5c7536dd6082e74d3a87f8bb7409e4fccceae71bb155cc1c1c66e5684dcde1e2348785364f294b6924a41c6934d9b92f11d27cdd0fa1a3d6a09f3aa3c4d8b520f1747aedba48d2d16542f5)
(br 116
(k 7 5 10 0x4de3a9d2b48889d3a8a91294fae502dd08f88ad449d1e9b88cccd37779370c237a6e8f0de9f608a6bbd02a123a8c8a0c75424a5364045b6671910222d1d38a748e91ea9133a0a6ead67a342b66e9491d4a4809e61e25f450da2464f3fcdc2b43d66e6d47ad57699)
(br 144
(k 7 5 11 0x102475169924a48e5e5bcef19e4c9de869d1da1de8b4cab4205724d8b94e8479c42a7416084ed4c13b6f47d358b2513ab6c0532e723a252815c93656843a52814eb74a18a49bb418386ec1d023bca29455dcb483ab41768f3694156d345260f1d4c86f143a2c95daa1)
(br 151
(k 8 5 12 0x1da7728699099a1ab46293714d849c5ea53d3713ac5808849c44d49962c061e0e24a48562a741bcca7a85d3eaa467a2233e3650e6ead8ca3414e3230453a583ba74514ee9927e4608f3bc3c3b49a2134147cdc27e474513e9bca4888774e90f0ee8f4c93e79a1ad44397207580ccc2b4a92889ba3cd63150f41468712042e502a921260a7e522b62213c919dc4a54fa0c2452d37478933eb0532dd04f27cea25b0126e3b4299d49e2b683094c9330ee48c9e28b2324e82993b50ea1)
(k 8 5 12 0x1dec52471924613e4a99137a184da664a27e0f1d119143250a9d364a13e758ca4572ed13792860a7c62925488c540a746ea65df2921e292b59b93743e0250460cddba4dd2526e8f1539b89188f1966eb5212dd77a658a37476d2441d1a9124687a0f1156832cdc4c8793b84d40bbc969399ba46c15087aa345aa745a832a82b57a9ba991223bd021bb372521dc9eef24b0f4cb14244ef26ecfb789aa8276c961ead2324b5254c84ccdc92c3e3a26e4f132ef60a869687)))))
(br 73
(k 8 5 13 0x31487a32465de80a344cb9c3bd76a10bb778509e462cd61e3fb748c88ea46bb50847642997387d31492a4648d17a7aedbb4522e938efa28f51021827146c642193e14e2e2db76962bc770d64fb0480c9dce25e8d264c10b1a7a2e215351b58b5387a3c0f28d8b883a64ee2346ea2c4ca050a2472f0e74cc864e9d1de3a477c651a7389d1522658aef162f56eca46e92f09d2a5baef948dd424296dd8b8dd8ac1d621e4077a5a77413cc944f8a197c65dab9)
(br 145
(k 7 5 13 0x4390c748b118a817a8b5568a1212b92744e94cea4bcef10c9d438f524aef949eca1a4e484e94069e176e90817a98b0f06e43b3c404d65789c90893b3c58d3e3619e2d4a68713243ac4679214dd3301329012022650aa126e80a34536423161edd4093ea64949d09d43cdece265294f8530b19ba849c9398d88ca34a290add40852e328d29e4debadd94b05de9b)
(br 153
(k 8 5 12 0x3a474cdc23d8b5d2a408154ae5d2dd09962b9c8e9da0ea4cd2e5a2c42799e23a6177a1e6e3bd29163372028c8b19bce43bc5b47d2d6a1d52111649c854f92977b05ba9b0dd3b9de3bd175ccde24a465deb50774687d11945dde8154b748b925a294f45e12a1a58ad2844c840532b52eba4509156eac66e264cf10709f374793767d4c9c84790e94b05d214b2920440d944693259502c16e8749628f24ac15abbd3613a13729778a92b66ee91d29b952b51155c915908a94dd1edd1014cb9d1653)
(k 7 5 11 0x11d2b41432173a6494850c84978ba792c24be525ba58ad07550884bbd32791420eb1d6eac66e8f1de94879738908ad3cd361e33c3be52a50dd8e8fe74a851a115a6a3c73942b94a5224e9ec67840c3dd21cebb1cf399089bac44dc99279e4cfb3a6c5a8a91528d22a798784ca3cb91731515a11d4a2b62add908994545495a4bc5295b3787a34b50a514a475cb75d28b)))))))
(br 119
(br 110
(br 76
(k 7 5 11 0xc106d1026121442c458323035a6d0a13643c944da1446d0b1113a21e36f560acc4dd0a93152749112af2989a2c47a6e949238d90e204c51539b95d43e8618b29506968723650e6e267251573ccdc26d8329a5cbc4488937c4e12748854bc9791b91b062273)
(br 69
(k 7 5 12 0x26c52b141e48ca2373499110a9274df471522e860a6cf34f598a0a535526b1913b64c943790b4d9985494c274a929dcc2e93a54c3e86504a7d351152c84308276668d08d4eca4e626a26a733ac8427ce7292664de2e94c5572e9054a83571524ed1cdf13)
(br 57
(k 8 5 12 0x2d49b1ea9d2321ea9d1458ccce2e2362e54599c64204a98dc543053e304c5ae92f22a44d0b3340c26828d1428b8754869a2427762c743d5424d913137094e89d236f50814d8814ec26e229ea5cd42168b09166f52431b0ad2a4586269d8cc962ec906d3d49b2344d8e9455253b89b37a054206d46a6c1544be327537a7d82305252344d9d421e8a1dca5d4e4a8110e305259792f296a2c9627193d42064aa2972e94e86f24c7aa0490c6c11b13329ea9d54ca4485821d56a0f2c12d53e16ae913e7911e2d5d34d21d5b11)
(k 8 5 12 0x9d1ea4f8a11bd0a1dc854ec8c204a5428854ec4c4092907737a8626162444f23694b162591b66622b4107d58d45525322e55cdf1347aec42892a042064b2910e196535d11b88a15820f28514c8e85da05d34d102204a55d89f24a4d565184868160ca6669b22a4850a1113e90a2ca7d94b05362850eb3081275572471318a4e97321429250da4ccbf5724a5c96d522a4928b18b81f4dab12a652650284eae91332cac66e24ae987a3c26f1d1f542545520bb4510f47c5c7d58a057693))))
(br 90
(k 8 5 15 0x13722b2f3a4979d21523a6e7451d33729ccc2a4c537c4c23a8894b4c9e47aac44748ea64f27491958ccca6099ab9be26bb1150bb3c90127cb51e4e8872c492b248612f9cc6c9d0ee46d32c991a6c4ca86102c992a2a4041c4daf51028d847bd66ec504f36a240ef3532a7444aa454902a122a4d509a0a22ad0ad9281c4da8f7a840bd454d1682505159ad2d0e2134b0f515b159bd0c2d315a786708d278f29b9b896992f524a98c468b2397896a6452e4a24b4b96c245095a2a4a18a833e3aa988d162626c99455d273)
(br 70
(k 7 5 11 0x10b2322c89aec58913889138c9d2ad0f622c4ce46e9129a588b7487991c64a648c1e68245c662615e87a3d371224f9173512624d5e21e3645aa55b151379785cd0452cef29a1a3a1ad0f9a92313591cbe0221c43cdc39c3c1e42b4e6874889357c8e2ac51262644cd064611e0da8fa59cc3dc8c932e89d13a2748ba194c5688b10fa1c258a734382bc994dc8c97a4d62f5)
(k 8 5 13 0x4dc96d0d16b98aa943983ad0d162224ca3c8e8b2735dab42653b49a46475152ec4e961283094c9ce8614b15a5b142ec96a643993309628bb314218af2e4438aed5e53133d9234d966a58a859a944eca459a522958a0e6854ca1c5dac5ea50c42a469b03a61e8f2124c9633756840c4d4abb1394cc8dc8c1ce12212734cd0e4289b163aa128611eb144e220e74b26ea5a643d8e642b3c1ccf3119289d44c4c88599a268b24c0f28b56848d84a1948530f2ad11ea59dd327311e4e82870f47d8445c6d320774ea165f01629374b4399324a4ee7d24625343399665d23623d5a1032f08faec648dc75293eac5eac9))))
(br 139
(br 122
(k 7 5 10 0x8123d0f10a49dba3e94227ca140937123292629ba3d52b110228582e918a2ec409c61e2a4815088943ca590f97ac59217447c3c205828713a5cd3e1fc3eb0502b16ea4c13487131a089932ac5ba4a426a525d12f4089f8d8244ba7d94ac592b3)
(br 118
(k 8 5 12 0x44c8c8af87925226af9ba3c9ba8a92883a4b1b24a9d4783e925509bc1ae621bc9d8cccd3e23c911228a84ed2e4a9f498dd4645691f2503ed263224e4b2f15292c4d162268b1628992544e8a7320e4bd5398a4b1b59b2407f42ace6225f3110ea114a3ba4410f1b50814d0f2524339529fc8788c9b65e8b32842932dd2432516615248459a86974f929614b62745043a84fe898438f30f4585f232870fa1f632b144d53373991312d399378ecc45a89692d909f54a3c86f2149f10a2c48952aa4288ba2955243d0b6997c64899131e6a24889f14a8991338aa6421e42bd53135692144c4594b3f9ad660af89aa543254eb4c4b632284509ce4a13552e333311954a1e99a4c2eace5e37452c641436b294fe48acd624b4b1a6f2f23223dbaa5c9626b9)
(k 8 5 12 0x69a9464854b4e9b2f4cc4bd4b4fcb42535314158ccede4a69f450a591654b4e42094b4e72a58eba474839cccb337858b7439858aec1cd62796ed14598b16eae6961fc1fca6a128249845ca69ea912945942b5166a0a362c572ad1024a64a1e46f06fa0a2c7f5ca95a71505166e52dd3191162cc4f91ad3023d173797b26631556834d5b2f2962c65a27c8169a5f193a5135a92f0b94de6b1908556c4d8a2e464a3c3251e224de3250a9d22674a6422a43ca4c95093a44c10f989dce6854cacc34e5e265d24cc47c74c98ca7c9792f253150d3979d34f074c551a89079a2a74428895aa666e1776189a05bb09)))
(br 144
(br 118
(k 8 5 11 0x1ce713744d5a63a8569cc38b4d329f13a13a856e8d33768e215ceb313e2a4a56e88514d6ea948d8d33aa7c388852766eab4a587a2d1e152a18d31c65e8b0ea9f09b4293e548a50ea2fd0a8b14aa987d4c42859a148f294ea1bb0f439dd3b191ba2fe8713192535a626c9f21d4232421e96d3548a7a5ed325f2d4c89f13279054c3d32d38d8bf13252b4ca9ab2a694a1a6ad4cc3c428d356845b4cea4ca7c17e69d369e49c57d16822951b07da9a363f1a6a1a1c9987aa51e15a7327c44cee4ee82a9113226a94589b2267f0992893350a1489aa566bf0b3a7941a389328a53cfeb3a5a4e24c97a1e8b24e5069e1cca29d9328f21e8754b4d3b25)
(br 110
(k 8 5 11 0x17f2f09d408c9928a5a870f2634f13664c94ea51d2f125a1911979cc0de793ad3d0b0914a295d234e52224399bd254394d10234c939dcce02a909ba789d9781d68226e6673838739159489d3aae493193013e81a73392c441a725889d52984a7c08f43eaaad30837925889d529062a6c9da1c3ce606f6489fa383da6343879d413b4387a1d0a10e9d2a454984609531d29e2a63627451eab1b3ab26021155c8d322ab956c448a8754e88117e7d54ca60e152532ba23c548d399d3ca72921c9ac054a8b)
(k 7 5 11 0x147253137492739e022e4af39c9490e21d6623d290fab945b4e2aa50bf34d1e11651532d37482651643afc459322e4dad3928bf0ea59916d309f22e9ab98a90f0a99d5924c8c927cf653422d1e515531478de0459d2ce69969c9612ad1365289914a294ea1e51d4b532e70814eafc0ca734752d4cb260247496a3a9908599a26bf21e9492d25b0f25a53d4387c95134cb2612c5)))
(br 154
(br 89
(k 8 5 13 0x1dab114a21c97aa453d41a492992a944b64e9d7a84889144aa49d9ea44d129d7690f22c49d0a9f1623b6764ecca7f56b4c58893226992267576911222991331313e27cfeb156b24588368655064e370fe459350224a997684ca131b5689925e44e62282a90ee84a16322b47192bb49d89299552202774250a0d65552d46cee9928215299c0c964ef54eafc698e60737ab4ca5439262041ce3649c6e80a658220474a7c29ab976a4cfe3a54f0ed9ba870f043a9e614c92954837bd4a940afd1617e8b2267f25e388a95fc9426502265621253a9fc54925264ee4964e815fbd48989f5fc053add)
(br 79
(k 7 5 10 0x8a90992a334b0dd5c86eae4ea19246bd5014cc8c6e8dd5c8f50eaad2622748da25eb5b6997456899768b50eaad2e4a7bb63211e9915ac97aac4306466e8469cd6a0be751ba52a2492a2a3d55b978a0d25250775ac064e8f69ba43d92f09e35c94478a96ec047683a8da8f6ea6e6613a488269d493ca50277051938ed24f3b4286137480ad5028f122409ec8aa6624a9da387522b5b97a2da6bf)
(k 8 5 11 0x1d2cf39c08b3292792afe3ab502664ea7b4dd243c879792725e87a1d1221c91d34a6a2d7edd1923a4ac8611bd4a876988756847a1c755f836a0443aec3f91b0a2d3479cc46ce61d27369d9c398dd202736997e4f12609e2090ebf24ae9699dd3223446b4c8725ea2ba448a9e4a68a2367225f3724b4f25345102468ad28ce5a6bf45bd439a860c3418e8a0c74b0cbe260e6b17a84590ea5d454116189b24308b4a1dea0c28b44d5ad3172a0847d05a6bf9293b21c8e85fdc4459857246d1d43d0446c49a9b5347ac434c89a24e61633744d1e25f135ca4632ed)))
(br 118
(k 7 5 9 0x11558ce48ca2b4d1139792f3a9370ad92925b4cbda74507f266858c837a6c8b9289d9fc8ca2685b69250509d4ee85a092d0b1162858ccbc3f838a2d5244d0a2a47f0fe7135c95a69d1153f88b9788a9fc8b9d8dd44ceab9)
(k 8 5 14 0x12d14f3fb4e2aa51161fda61275fc6e2a3a41ce6e1ce2ab10e60f27592a6612ad142608bf2850215a7329639c74a68d44dda67507343898d3525978989dd7e854c8c90734c8bf4e899576ca750a2b265e08b54a049d5fa14a580b744bd924e452c941bd0a52c9c649272c5bb45408a51a621d4a64cbc4093b64927116474c926c3c3eda49c92f98a135515a93cb532bf12d5f88a9f69e4be12b18d849e82b1093c74a0c95d2d324e206761f4474fb3b588770293ba14428fa358aad04ef274cafd3a1f496d2c4c952244b124a22e9ea93e8296996e92da0c9d3abf1021d29125a48a64a5a82814e88712fa0a9e6b52b4e52f5))))))))
(br 128
(br 136
(br 94
(k 8 5 13 0x9b43c4f6464fd238990711224a4967b2f5dc8c3ea464f65f0f43ad483a5e2144f56a1ad4ebb91852cf52f8782154d9ec8e664d42d66b2f93b744fc83c750ed311622e3a4885ac748788b89cd445c95323949fa449f92599a1e8b4dafca79612674f9192353c2159208d919cd6aef0a95a8b56ecfe7a4743bc225533f8ecf49d8651df1d1debacf6a6246654752f9fd040859193e7f33438555a73f8996d44c4c8852651da0d5412d4cd566224f558ead44ce622d53227ca9065aaa6493952b58ecfc262a92453fa088d4b56a5353f99b957f1b14e29d1591854c8c54c4da64949288ad06668b1224cc8945a7d7eb9)
(br 114
(k 8 5 13 0x2a44bcd33ea642fe662fc7197a344c859a64e93e89b46c9c5f92757676a682ee469392753a95ba3a45ac94fa25ee734c74c9c4ee5e39cbf93a368a8126612da9c3c6986ed0413e7318d6a71a9c9c18ebe83ccdd249c4960e06b1cc635a9c64f53152236a613eb52364f335f8e70739f5322656a4cc8752cb4264e20e27324e0e21e821c413e8a4565b0799a344c927529270e333a9b765e8f0ca2cd19247330e64b6474f9784696a1ba993ec8c2a56ad35188c843a3537330399164d1174d99aa46e87146ad57f1b)
(k 7 5 13 0x14d29b451de3be372311e8726ae715257d7248e1e39e6b151464b469a3c9a1d44092367cf444c861950a10a711a69788b5fa1ea641c97c4c1c57f5347877146891133d05f3288b448879e8a321d7e858dc7422d1a2fc1695f17f3fa9c4e3b35548a1a3415cfa2965b5348c9e93d91a5a224812461cd0e48d46a98ec6ddeb516a102b54782053252c6d66dd)))
(br 115
(br 94
(k 8 5 11 0x2828ea740b54ea7f258ec9c4fe4a15e818ac8c8a8851669d838990c62bd029b09aa16129d91899274214734e9ec4e839a761e8b2ecbc273239e94f286a74266a26c4d90f4589b64df64a0e6a723a992a69ca6c4c937279b8654b496a7d724cd270c94290997c8c29b3b8787384839a9d09919753b2104290497a6e4a23a92acd3a5c855439c95669bc764e2129d2122164a5ca7c7b0a98b5939ce8e9b91afc22d5225e8b116a52bea79a8a71322fce67f27227b390899aabe5e8b9b85391a48cb44cd5210d335283fd7d4f355c8a087f93cb490c745a8730ee7b21e8b97cd53b13)
(k 8 5 13 0xa6ccd7e42a74b927a92a2b271415363214b199192f14a50dbb0704294a7f9197f372763a28b13045d7c329d56b2f1134594b1521e28e7622c47a86b531b766aa914a4bc754d42fd329d0bea082ea848ea644e932bf97a05bab314327429d0a205424cd531d049a7c49a2e9e1d454e4697a161227c42a6ea11163e8934fc8b42aa43a88b32a7666c96e89d13a969138ea658a48c4554622aa322a9f91d3c2ce76a1c945994d2bf1345ccd4b2113b5c9095a93b2d5ba4ec5393b35c3c4d8ef274e84ce46bf21e2febe3044657e253acbd1a1723acbd1507d51845d36672113659c3c9da6659c9c4e87b5cc8d4a13b3b13a0fabba0c8c07392d3449d1f418785d8a99ccbba6c960f2f02ea3c48ce69da6c8532e5))
(br 142
(br 103
(k 8 5 12 0x908b50a19296a859f8a32845bd121667a4bc11f413250b3da4ad636ef11b91889d148b14317f1347cfc9ba5e1f444a352314aa39e88f16c9ea2c15e7a97a8e7f1b5aaa416a55d214ddee123a4b51d32d93853cb6261d33f0e99f8bf96c4c3a65b273282a67a849cc1cd16226894c9532427315e2124bdde6b0b64f4868742c8d36c91239e92f1125288954cf50e132a99ce26b516a50516495234d9134cafe36bd)
(br 94
(k 8 5 12 0xd349c484ca486deae8bf9388b116bf54827c8ca1a6448e5f0922d3613642bbc90a7f0713e495de16b33978d3839ac97c4c49d361bd4d24f2539afd3b5308b024ad4d69f3e8265a67d132b383899085458734c9f4ca21420a74215ba3be46994497348d2f24624685778ef97a1c9e8990e6c52468599c85362252112593d4c2ce7f0925e8a8714689d504428e2a92a696a132f39a2c226262153621566995fc6c4cd4d496462133d97899a24a91129d13a4cc9e9b27a97a7e4b5df1b4387f4bc4d9339ec6e42132b31329ac8c2cd3292c9d7e46caf8a99fccc97a4e2737)
(k 8 5 13 0xbf6289913a7b84c6c13b5d4c8518c14293abf93848d0a21666dd90a7c4c8d3939558d8a4c6cfa1fcf50998d850cce4209a6f23609abf9fa6502856eacc2cd166296a1bc7acbce613eb526f2f4850a2d44ea435d2369991b4cd3210e4fad67a5747790a1646ef2364584be366f17e654c91a4fc48e7e8713f92cbcfa26a23689a068e49d5c938a3116bf9f9948d849cca999a9371337524645afc438cb48d33139fd044fd1b9d822e7e85a69354bcbf4cccdba4e95f54d1b09f2268b9f9f44ce760fb1b4393308b39d7e5e4fd0727f3389a3d6aa9)))
(k 8 5 13 0x26cafa348a88d1468150bd411aa39b88d25a146a58ad0636b519628dde49414b3d9bcd56aa90fa16b3514628d3657468b50faa59e85a94b3d14a7d05a9ad4626b15328b50ca3eaa49939a366e146a90fa4d93d2d47d40a94849360e64da369a4865a998db942154e1ac8a90f374d95e0e684cd44b65f1b4c94921d25038d4ce6194871cc1ce126342a6d7e2041052d4c8812aa87539cd6abd0aa8c7531f5ba234dd2d45aa766a236732bc8d91b27e7a852bac511b27d0a13b3daead5de0fab516a2651a27f2509f21e373d3ebd44689bcc5322ab213eb75524241fc66990faa90fa494448fe734c89907f4cb149295e7d4988524a33cc59a9cc8496b154dcdc5f88725a6b1123f9cd322fc2157e734f8243554f5ba92a152716b154dc6c4244cc9e5a24c35c4c89ad45f9362435da9c266a09f5fc24a992a757ac9))))
(br 122
(br 118
(br 135
(k 8 5 15 0x16b2f023d332f3889948b240f651478995f826676185150999bac33947b4d4a50d6f17e854ec8424c69a3c69d84e20e67f0e6bb11e4ea4c27b1d539592351e4bd3a14e47a466ad34383f98c978aed309d1167338cd57e2a22763223735a19cc6e94e93589430c654ce6bf06312f39aa2516e942264ee1b4539392bceca1cbec22566b50c4cc94a1a762648797d853a0e3392652f132a1cee6e14e890995389935a3c56e5e878db4e42a90999087f0c6879da5e1631d1422865e26d62dd0a99ec959223aa90d72f0826e8a91ba4c9dc92a767f9fafd3ab3)
(k 7 5 10 0x9d90d4c9493758a7aa5858d4d1f4d1374986f15b37a9a961bc45d8d1e2ccb533d3b2f25e4bd3a5a93727c4893228d2f6eacd922434f29b2f26a51a429f69c6c6e8b11478d92f28e52c911546c49a3d93174f821d1e21d3d94b7437858caca38d93f4f49fa1c46a8e52c914628e4abf5484c8b148a4a4bcaf93f979f652c90a94e854ca4215625064a9da4afd6707))
(br 103
(k 8 5 12 0x8d324398734e9622141b4e949a3c07fa5a8c9e1fc3fa8e6e815088f0a5a665e2652f14e81589cc1ad025786ba5899394a588512935d2e6e81a6a8d6a117530d6589168f0b19b8e6265260fe8d51a0593170fa1334d5a8b113ae9508a33a51a4a442d044e936b10929cd3a0e256a1d32b506d26eb140a844c4e64c6521ccbb177292825ee9b159ba35cb2308524c266a6738b8a12c43f917431322b51a14e852d63a2668673728494df230e946a4c1c51a8e85aac4b22644d4e226a34ee7308d2ab1d39a2d3a49495897cae7a5f5493a45094e3fd36324f6422644cb243da864a132731422851a939b846a4c4d6d6734ec5d030f)
(br 139
(k 8 5 15 0x1161cd235aa7c498852a28e9f48d4588f126af83aa410d6643c2a61e8f27c5792910a8f03e8cd328184840abc57a3e1e931320de9942845a370f54accd72f11e13f40a534b2a6206b6166c1a588d9bd4b83c74479292183063a6d12281109a588f87e0d2610265a14949cd672f2623fa468d4c89796446c7f42a0447502931022144499c739795d13f46d0a818eacd4222c22c91a9a048f06d9e87327846cf5231b0b39fa370754a1c4f88f8489f9187f08dc761ea92129f1093f9524fc8ce611d40a143ea440be454288ea847d40a7d660e74d0cb1d0e64b47db0a3c32d0a23457886610e67d4088f54cdc5988a1969115e48915a6a35030903e88d54ca48f0749ac43895192a364b44fd7e521667308d38a0612a3)
(k 8 5 12 0x16a4cc6c8aca458a5211eb58d843b4d310e29911e043c951f5335946b59faa4a0a4a2655252460c9493a7f41428bf27f258d94949492aa652b32624ed165bc97c6d321c457cff430afd6cd6d3099478999ba4e7e2833f5242926f4c934264d62649a7d0cadd182548a4cf69a305331b59849a2ca1ad415e63a9881116a943cf4284934296ab177c3c4c93d9285a9326b8d89312543842c94ff1b548a0a644bc814cd152908565cd61323))))
(br 132
(br 94
(br 92
(br 115
(k 6 5 9 0x409fc5f88d2b4b389a442cd3e44cb34884492548acc7b4b13e2bae51132267b56cd49692db0c95226107f2fc5fc9448c6d3e0791bd23254e9cc44cf60f7414e8732830f24a224e72314187c4d4e85)
(k 8 5 14 0x96b1446d4e4989d29c93a6829e7b4176b94b78a742c9487a2e0e70f3d81e6228544890d3498921838ad2169a7b27a8391627f4d28d0419d31045358ce7957cbc3c8ea4be2aed15a1033d022d7e7a798a8979ac9f90f12b779ecf2a742c45261043c8e67d0484e75f8ba2c4462a894fb741e4f626b13578af1e62244419e5e4a54d359153c92f246959e622af49b4c44c3cc951588876d0476a2d3a11226b15999330e72348c453ebf22a455313a49a913569ce4629b15214124a6c548549cbc69885499372572f39d2c409ac398ad42824e834b1028583c4c39a6ae98b9452262449f3985929d0b352be1acd33c89f1234f94f2469f499e65e2469f5fc56228d))
(br 78
(k 6 5 10 0x76cbc28c4d3245d82b505b626ed5fa1439c43c5d822fc25eafd066ae742cf40d75d44cb08e62535d98c964613749cbc64926858bb14496463d8e52d62e24224abfa8c8c728c15ac5ce6e9)
(br 64
(k 8 5 13 0x11122ae72c209f61a584db9ceac9226b51a65f8a22c3374686d454875aa2445885888a0cbcb516ae7a4845a1439d16350e742acc7db0821cdb1d4493745c8b87344a1c2168a728e595a4b210215de6f8d82cc955f87843ce71b7391122487acca6835bbc449bea73322a0829fa169a938bcf54e5e44950b23161047a9cf4bb20842a5721256bf7293d25f298a92f085879775317e216476192c443788d87391a157ee74db7404d9e8a19ce6ee55389ba46e54689b2668b16f87839a6d772502a6739ba9dcb176e84749e8b26d7ee9)
(br 57
(br 155
(k 8 5 11 0x3c9ace9314748e96e9253a6561de3f499f426a513750a0df130dd60a1d6a62a244c4f233c3ca4c49cad0a3a52514ce71ce3cb753246d1327a791cf15226748e9226e70e99ad4e6245c3790f2360ad512a710a21e856491b05d93e5f233584298ccf46c9992567c8d7e9b1265f913133176e9921a469a64f22fc51512dd32497a3a9290f539e4749ba4959233c315123d898895d8e50ed87a9cf23190889d044be2aed12549b4cbf12624cbf45b2422f0f539e4499151ca8ac5ec21d499b95d24d472a2a9ac5e628d3089acc427afc17d131e5a6ed1131e5a6395152273146c5d22ad)
(k 8 5 14 0xc99e8ad958a4b4c5385f69a26621de5ac59a42794f856cc5332f6ec5c0f2c99585acbd1739c73a9c498c54c864cbc56afd1a1446297e999dd0add988978c2ad0c93051142a7c182b53e8bf42a6c3a4cfa38e9a78c14c5614cc3ed465e9992c8c428614688939d4e22e04588a355a7f11a2b62ecf0fa34d5a11ad348d120de46d76af2f4cc4c4f9323bc43d66e53c96a304b088ad85368d1661f65e4bc97c45ca5aa65ba11b231229b62ca4738c18e86b1229b91913091898f42274148afc4953e0fa915f8cf0ee99095a4b5345a9e1e7909b7792392b2489a628d56835a6487a6d8a4549b22a39c76c3d331313626d1787bbc4749ed96425a93173a9d1243c54cd699835cc6df2f16a4488990a9c48e1e978ef3596b112b52d6485ce855fa6dbb1b))
(k 8 5 13 0x77aba911847390f729e4b511645417f1588984a2b051a22c5f9fc1e65ee52d532dd31444937112dd4d8993c9251baed5983dcbcbf6987726c39d4e224a745c4c4f89ba6ce7448e7264d627cf26317e4c9254fb4d0a49477d0459a26a70b3978855fa6c4457e13756c4dce918a89eb744f5ba7f31411ae54855a62cd422c7b0f6b539d4e2d4e74d8bf27ac92345f96164c855a136c9628b0a3a22e664752fb7d0459a9c9186373943534598c73d88a6dba8508226cc9234899fc89a2d5a524ef166a76e848d36dd88c54931b)))))
(br 114
(br 115
(k 8 5 13 0x41e5e8f2c47d0939794f4be469b883a64999d4466821078ec95327947919409494949790758892c1cea41d1b4d23a83a6636a113e489254c887932790ba079a6c95332f47ab44c4509332fa1a662d43da82a14088d3744d9f41194693e5e26502a12b646bb08d508569fd331115a9624bc8ed351a7314231a068a4848ea4b4d4e84eb743f9374291aa1050a15463f09d92ca6361373722225f1b9889b13a23542319fe6f4d09d9289b13739a75bb2991afc9e8284da2ce859e95b1b09f5faba56c8c5b69a4f42ccea9da08a313a2167a738dc1d62122ad17f33093afcbc09d399d65f0f14743d2f2629e89d97dbce71b7683b5221dceb310ddb0951368576d287a5f4f3ac9652b9)
(br 118
(k 8 5 14 0x2ec519367346828afcb08bf429352a63c92f8db3c11f2f5a8f317399c53b190889cd6a5157e23c4444f919979c4888a5a6f2f38d4ce6b52564bc7f9bb4e2e1a72f54ca707939a5619e715fa74678cf95cde1e1cc54e328d1379790eb503cdbd2225f3747898a343ca462e55532d38dab43c875599074acee28c3aacd0a0fe99afc25f2b69c3c21ca287831b2e6f17478a993221c9997a7b1d26657c598a29d97c649e9316984e946325345dcbe6f1712f9594d2a6a79b87f5fc3ce61366328caaa3298899cbcbed304ccad3169a9c439214be3245c99cbda6cb0c618d1e08f69dac4bd9663428b323c98ac62a4bc1e6b298a9a55532d339cde36a125697941185262b49d27a4a541a5a448bac4e60c64bceb41038944fa3aa8c36ac5420fa8b09da1a6697c6439c3d7eb9)
(k 8 5 12 0x6d2344ac94c944a4a7a1b76a22fc7d117a6ba41d5364f8e928223e872f4cb76de3a49889923a9b92c8c8393626d1edd5dad43c87125e7910e38ad5323bc3c88bb4d2338cc51a26c912c469a644d4a3a6a999594f2fc4ccf2b12668d989ce3629a3cb4c29b316ec6c5fac44846ecbda6991ba4cd7e0e69969a351ead0932143e8a61f48ca9e2e23298d2cee734e8734f55a4a4748556a27356cdc4ddd22748dab6630f1261468e9c4e648cb8a449ba66246474156c651a24a4ce3a10a9b07f4c440c94ee7391a742357b09f3727646ad5f88109d97c74878da1cd3214622d7e734ec948e86905d40ca511929f449443cd5320e69988ab56a24c9ba8c49851cddd29926e18e624cc4ea8e7ab122a2c53a1964566ee949503230da4296f4ca7a11a7724a5892523546854e89bac446a4c9291521899234ef3347c7542cf)))
(br 118
(br 89
(k 8 5 13 0xb1699bb17162375725687139c95afd3b4b1122257e34c4c5925f9cc132bf4ed2c2fd3a16291116c913abf399155b35050ca4285bb1716245d73493e8b10918bcdc69c6d5b1512221c56943158d86ea642dab421cfe51a84e62853a26a9d143131421132f285cea35c9d4569ba45ca326299648589b42c4c72150838c645893ead13243e26c90b13686f43d1323297a1e6390a8450932dd0c6266622662607199cc51364863163135f931738239c428a84996ed142455a2b5623753251d4d14d2433d58c5d43373988ba5e1fd2f35b744c913b5afd3a85)
(k 8 5 12 0x1126328c8899e06f89a25324dc2d43cd466f0f569cc2642ea3aad648ad112568a742cf442c4d6a8f0ad0ad9aa442b46b4cd6a7197a261926ecc50a9d1454f5ba2bc43d5a734551ab901c66b193746e92629c930e35d3761e854e89bb755d039cc592324bf23c9d8ccd411d9218d7e8556c8421439a651e54c934e8a10bf398b52862add948afa53155c8c94641f5924847312b9798e326f14610a6358851d9e6290b9c53a5e29d2f8ca424a42c54ea0d1c8ccbe56d38d895c54b5051cac23d0acb9e839a14b1ab662c910a2744ad15afa2e662564ad0a9d07f95895d2e2ab94992b24238a1497c549e88a9c696b939b7448432e666f428399c56a244dd0ea24d0acb4e8755cc640a156ac5190b188a5f2b39b4e2e9f))
(br 98
(k 6 5 9 0x1332b08f9993da9899a3e5e4cc4eb74a8947378dc5c52c23cdb3da993309342a765e2a6638d895a655d1334109397a84aca5e2849913a21d5a28532731321dc3b9754285a1c863aef)
(br 110
(br 136
(k 8 5 10 0x55497a2f1530436889cc4979b4ea991321cd3eb50e62b44d8c956a164225e9b21ead21e4cc989b50a995995521e1bd32850992d4e644c4d921539cd0ac177c6c144a7428699d55a2b499a153e264569ec1cea64c4afcf6669f8b897d8c1b67a1767337d4d131210799ed4e1f4377a3c1ed16115748ef2dab52611624241429e5462cce705b569cc9792f36c553e29c9ec5453845c548549bbc48d2f3992307f49a475d8aa7d1ab91122564f9650a14e59928499cc45e7b152464ae2e8512392894cac99c5c38a464f62e7f8aa7c8a8793a93f0591b98c599de7942a8d721e438ca453a9a27e7b1711223ca35dbbd6a81)
(k 8 5 13 0x1132744f9d49b89f429431d11d09da5813e9698cfceb2987acc9481d48dd04e64953e9d129878854fa86422a68514142c6c4291594842a65672b0e6204a142bbc9591b5689f2b499907256839475f3187b43a850b218e83fa5e99039a15328107317c39a15329d0711f4ab292569489d2333342c864646499a6f6d0c64993199d04a09199b84bd035995c741dc10ea68f4f8a9aba431fc3f89f2e8dd433d2a64ac94a765e13e8d1fc105024a51339a769627c11b37a593151e434d14f9ec6c2cede9993d13e30ab5272f42d14368205268f4687320e8750c562ec9))
(br 90
(k 8 5 11 0xb134c8c911569cc25f3150d5b15129929334a5932311d2b4246813eca64a4a494a9e232b04ec6421ca78cb063a14ec142851cdc7315f99a3e2a15a959359ea9c2c4fa4c412f39ccd1f1938b253e28c7d13d50c5503170cf089608996493ce623d7614256ccc58a8e2a1626313e4bce2731765086d588a12ec8c9cea64f52f4ad1b51b3e3a1d33503c9cc899ea2b1b12fa191350cc62ec2267b0fa991350c9e873b7d4cda8f10e57d468787d92a0622ef)
(k 8 5 13 0xcf324e64ac8bace965d89339c27542e90e9959cf1911a41ca3cada62751b679cf553a84991e4cb4c478cf39afc458bf264e64e88b4ad4b2ab248d91b29d3e22cbb1767377a366a193212365f865c5d9251d5383850afc9aac6329f1a65344393d1e53f176493ab30389cd1a11e63508b5cdc33e432b09accd63190439642c9e4e624279309211b5633d64bbd0a10f3709959b9c4d4e610b5d50898cd5ce2633591b2451e267789907987bbc2fe0e9f4781e4e6d327d7311929230d33ac445c94e39cc91ce758dcd4889351419ac4636b3222ef049a3d4213f1b11ab96989b9b49b93346c45cdce64dd1f3164c5e2aad)))))))
(br 118
(br 92
(br 114
(k 7 5 12 0x14d06558d84499493cc3c4fa5e4b5310f23ed0516bf2665182974d0979d54293a09e61e24c2ce829114139a7413e9792b4ed34e612b39d35267927239a8dce0989d6a6730434cce68f0a396887a7353a0a2d7f25276244de1253a87f9d90c3f8e70e65f49a85464bc5190c5066658e7a6f07599a1e27d274b3c8730e609f4e9ce828f133a0851ce5339da2d7f19)
(k 8 5 13 0x5fc5492d4c495ba931279288aafc92b9e5a1e496c56be6326209fd2f074124e17f53a5d464a39d31889d42fdce4549ca2a7b6eca422a739987f498a5c94a514a8d8c81fe728aa4c2c53a736e8529bc0a588d7626dd45c5c09d50a4e4a13a7f28b1723224a349c49fd05ba8b22a143254e941143252ea4e264944cc3fd4e4a9d2221449f2c36d227419288aa4add092d04c67f95a2d7e1d452b9c8a9194593f22ceabf022a2cfadd51aa413f0eb2da585d87c948bc552227c3fc4c454feb149844cdb2507752a244e93e9373acc8a8a0a2a918985262715459152752627c44422682a989a2c3895e52c3e8715491c3f91554d7e263ca4dba09f92a4427491899edce125a0915a192d08f3fad92512f31c5666252dd2228a8899f64b41549254ea2d7ebd))
(br 114
(k 8 5 11 0x13abd73c944545dc95ce21e1ead08709f3c838a3449a4f5f97a759719099a492f9291e2372d2764bd3b190fe1273f4e93f8da1d96a127a0a9cbeaaad8893310e1e55b4d92897962734543191d39a84476a61dd241cc3195339aa6324c408663a9c7542710999ccf2438615485043fcc69a27e667350c951e505310732f8c19d4519173b38c644588b2982885d3faa43894285598855187d1cea114227c5b0d32b38d348739c953abf)
(br 94
(k 6 5 9 0x790a53c9f4499361e42fcf34d8889b2c289a4ce2dd14511688c95314c821e5e4b49ea2d36dd529944fd9237413e59d4e83259e856c92d4e830f4fe271b042b9c2a4fe4288598afe4a9d)
(br 89
(k 7 5 12 0x27f2913f439627f0fe9d10e398fe4ee361627f4ec644f88ca167a4fd0e4fe261325050f39aa64a092aa4e29113f48b9ca48910912aaa64a7d94b2489925a684b5424b5631da48a90fea108b5492d509f6520a1042a8657494c63a8c9c450a7e4c8989d63226265142a994c4c1fd420733f86f42a843e90a1fc731b65671a487107d508e27f54c953abf)
(k 8 5 11 0x4eb7428d322a2999289db084298ca324b3f8d8b525e1febf1594b2422d0a94892a75461453aa52455254a68e4f49ce6bf0934e84ec644655ab52972524a1435f94c55922745293b1906f898a588b7517170e7978862344fd1add2865228443c64999268bb745a919495299fc3d1e2b5252749ec6c44cb18d929143254ecac42a3a2864a2731d08587c95154791507543a8652930850fe738da8d924441c64a612829d11aa302162692d04c64e838b75460c68f1293584f4ccc68b2520dd144e250d4e4a9d39cad7ea9)))))
(br 136
(br 110
(br 92
(k 7 5 10 0x22aad22a4288aa24eaa32e6a0925a986342a945295f8a8e711651a96829993324f41929414a43e9032511618d46a51169382ad4e4a2bb298a9d6429f07f6983da154a11e46ab418cde0feaecfda61bc6327e99b4d0aa5459392428accc8aa4c1fc8acccde734fc5c1fc793d8891124515389ce42267a85458a192599895d75338aa2d3e089c493f1521526bd)
(k 8 5 12 0x890909f5caa310a465ca9b11d06b5fc948a26c8990a7c2669b72ac453e4a13c92a1c494c28b08b23a1536bd1ca4fd16518939cc938e67127e7d4fad4898a322e8969a5e5b4266895aa433d08b92844af48bb4e7a90d74c2428e50fe69d341fcc61f14e4ea514a2644ccaab110e2d65ea5728b52946f8b83064e6f10a5bd255684f4e54a8b139296df1716f9385fd3499a195d97821d825aafc1fd4a29497c756ad39f84ccbc4690e359bcae94d11aada0afc5054a5a8aacbd32d39c94d14b5d0995a6b24399b96a68f1331473dd74c216a748da990fa47a94a39321a73d1a75d2ed4a818b93f16b391171522a81272999cc60915408c139c5c1f4ea52c853e0f61ed16a526449a7c5a93ebf14a2964aa1899495262a68b99a6d7b29))
(br 92
(k 7 5 10 0x112b325e4b6be57d5257d41908969123d9bcaf87491a58d7e567f8bb4c5055221517266368d352c85162fc5fa7c1534122e8569819552395fa2e4aad024e4315127253c89f22a4cd25549432a75b11596ccd3e8b5f825f2b8bd7c99a434122e4fc19cbd165fcb4a989196c95a6bd)
(br 94
(k 6 5 8 0x3a96ae90bf878b5698bf1270f3ec942d64e2d40fab55fd5456e7e1f6a70f9299434d0e2fa26136e5021d6dcb0f748bf27e2fc2fe7e71a9c3e4a81)
(br 114
(k 8 5 11 0xe91f4748faa90873a8d356ac434cfa25ed37481c4fed356a64286bf8c85fc9c2ee872f163314655a8d17e2a44cb9c4f946b53e84756a711a65aa4a136bf489f49289f13b3e96a715fd1632162bf0bfa69c4504fa5883994a7d69d15d28108d698d350c3a65f33a288c9327d2c4e22d493d1451541116630a931ccd7e073a09f48b2645291ab569ba6b62d4368fa990d3b18d32bae799d141cf2121cfa10ea90fa5355a732d5a615a8715b4d5fd4e4a8f)
(k 8 5 11 0x2c44654169acc74c84878cb69d4c24a9caa5a68f19634dd239c54b4e4b1524a22d3e25e9325e996984bea6d38b8a91a68b1171310a73890a7c0a34d39aa57e14d484e6a969c944ca4a11713116d390a2f4547ab432ade9e9134786515369a3c328fb6105f90c21ea6d347a164a0e6e9093d4ce72512945a3a11da99c41f69b6192aa65611f5d1313a5327315b39a7c7494539946252cb69c544b473378515527369c962eb5)))))
(br 115
(br 138
(k 7 5 11 0x14a4ccc741276102a50a95aac65608cd8e82b13149295f89a96420fa8b11362a949b5ed146e8bf1f931959331420c21cd02bf6e85eafc4cce76fa4d05cb1b0bf5e8b1266a9314629ba1669192a66bd1a65f8a98989f58ad6560a4d8c51d3cfa29e51e56a9458a999b7450b164329)
(k 8 5 14 0x8b2824a4b132d1445946a5145176a528699a7c8ba0c849e837ae40deb92e9d65e2f47d062d34e29904ed4d8a5089d5ec9424c13ce68f6e92d5c859ae54a314b6838db6df254c84ea2d7b3317626462d14be13b532849696db79f44d8813eaf64a13d5b52b11f33399bca513610aa1a6d02bd6e87509d23c9f2ccea27cc66f060d2c853aa944faf57341908c52843994b285a7254844f6b60ea4bd2b0e28f4ca86924ec17f799d92b49dcc3984ca3c9da056b436e8a5824ce74b4ca864b45050a62755f95ba08535433d6987527c5095b6ed04264ff2551c6e3ae5))
(k 7 5 11 0x94aa3250895ea422532b5ac5489827dca8aa2c505298ec4c0898ea650245427cf32107972a2b5f22a2a4898735f9091d72936e881102495322e54a0d693132499e49da5c8453e8211644b750222c224fe1c526795cc55a60fe9313ec110e304e68f18b290209de6627c07d90a16be474993d4cd2539a74478732ccde11aaf16246d3da62f4c528224ebedd94c559317)))))))))))
(br 105
(br 124
(br 133
(br 122
(br 130
(k 7 5 10 0x96a4e869f4869254351e4cb042141f50a9f93899149a0cb652a5202ae949a0852d1e7712223e027d929392bb2f139a7a832b8794f23c2250add080abe7220442b76827d0ee35897a05ba11f6107723e9eaf80894d84e29902ca44809f672376820b2c10ee1f51e71b0c964e9d)
(br 67
(k 7 5 10 0x12520e5497612d3ea754b2308f9292d21325a99173707d5092d22a4567276a349c8a196a4a7d5488b24aa943d3abf01ddff4183a722822869b2d8a884cde521421fd4b371662cc6fa79cc3b8a927a3c508479dc609427d96a764b4b0a114ac111e494faa9308a50a176aa51a1423096c848a1729cc5088f5062a9691546deece4348121a4087c3950a735988d1f4878fa9d13b2911513b253ea95172f)
(k 8 5 12 0x11aa924a25a8b5286f22c459c440acd3b2912622d290a9379ba8f30847b746ea044e8a53ed05ca12d1025127a3cb393893aa48b46a6414d4226f4149449e8296acca524a2c26d494c2a19489d0b345934a508b5994329096cdce6142732065613a734f8732787294492cb5168f4c9741022051e489f493a35522048f5092509f97a849c94993a76520fb2511a6104ed76730f0a2ded53478ff4e44faa6465aca6a3c499293fc8e962a4b327c5494146a2e5e29a5d106a9182376b61751e8b11f25142a5a13299bcb42048f60894a0c4a5ba8123d520da8f1029326a202269948623cc090c489b64a774ec9d32bf)))
(br 110
(br 82
(k 8 5 13 0x13143c8b1127f11628b078b92f44c97c45322272f08da0cac97a572108383c9e0a8124e458b19287f121408f2530fe658b93213f2708792ac421c4388182d3e0e1643192c84fa1174687d45c9993a05129d25a76916445315e87f20c89a2d32ff14b4be624cc4fd2d2f9b881a792f2a65610e43d16593282050e205327924a4c9fd421fb310b1a7c942c5523f9ff0741ca48286112990a0a4f3f8bd030c1e4e92c150a133134a49493143d0e6125241d2930c85520fa4a6af331074495294c848992192c15168f)
(br 76
(br 152
(k 7 5 9 0x4bcfd0ee369cc2d70f49d7e3f4ee9d07f478e64bc54a3ca78ee733685325abf4e87e9fc3f5270da775fa748b2529e4be4e7e893cbe8a0979ce4e2c4fd08f3cc9e9e4b5275f8864a6507f2834f92a4e3f62619439a865e85)
(k 8 5 13 0xa0cbdca42889c0480a766a6909d93842d062225ee5969f44be823962225e89a15430913344e5241e461c4949e422677829fc1fcd68983f9172d8393e9620f2944c0cab138a032d54840c250a4dd2b0894092944d42fd14183937117a5c1d632d39907142394659493c388b327a748393796aa420612851613c8fd27e2e21444bf6261ca811532d838285fa9f959ce5e23d2d17e0b139accbf82cac5f87947c1c83cbe4f45282284da1634510e51516bf16329328c89f4329330de4fc9cfab10fa1267d0f327b09c53a1e44f0ef092128889da09a415d06a0927889f51e1629d5153712d8387f4dca9ac68a1e6122830593dbc84885508a114309439418284f89f3c9f5634f2520a68fb094111f614dcfa11e15d434b24eb114341a284f90aa184cbce725))
(br 78
(k 8 5 15 0x891da71252a784097c6b8b87d2c2891037539bf4948459c4459ac589dc9e14fa6ac486cbd533312f2b8a79c4948ee8183c842268db0a525841bd1a485023520e999c69b272664865a7e8939789988b839c65222c58917074399423ca0bf50e1a458a573313390c069b350b19590e25f2b94849e9b2b22e0d28fa6c1e42e525e44c206c32f25f498b90e4ac43e5f1721e8798a1449c2fe4e772a897a4f4120f218b889ca48791243d0b2b4582c4ef07040cbe0e95c8480927288a6c9c95bf503413ec148b836c5d053c849c83a3cb2691f4514b32110e0d4a61e566485275fcc4a245c94ccc3e9074782fcfa6d8ba0b21090cce9e4b46d5fcc4e249c47c8412717229e423cee1f4969160e875089f53441cfb212a441e96969134b4e67f0e6898bf96a1d6325)
(k 8 5 13 0xe5414890579288b988889e43c9f65e4352582a143c890a057617d0f398909cc8b9b5da1334091a552663bcc4c220a3bd54308e6793e8379e49687392927829f53eb11628b9172c65e2c42f4e258cbe6622c879a8710cb591173288b995134516225ee5389012c69a7d96843cd49ad4c22d1e23d13227173e88b1271732d16420cb611c41549bb96c3810cb45949172142fc77459274d51a42d345162f2f9892f24221b2d5fa2c969314a4ae0de7d39a7c5e894c4e661868226f2d17b279881f5315e90e710839dce34517e29f3119d4e428f92aa444c8716249c97bf4e7172991325a3c952ff2420fd3b9fc3c9fa9f20f2f8b9ccfa29aed9a88ba1c969b43c92d2050e7d7289788f9985184ca43ca6e27c3ca4e2e7d9292508f92cbc929130d85120e5d3e92f40c5c92902495313b88f83a1d0aa1))))
(br 114
(k 8 5 14 0xff096a64da3ec840feff1feb196d242732f0fa42597214c85148f4ccbe932b15e4853e54836a7c65588348488ee734faf56610a9f169a281dd14b692da2c8696991450cb6197aa51e0feb116329132489e41a6428f4e828884c8449a1259cbd3227c1e53e1e5332f9b9cc0ac8305d499cd32505210ee794fa3c2666e194994790ea913e47879245419794190871122a09e4504f3218b82cc1c13d1f2143a74fa0fe266c2870f21e47f0f2ed4c84fa6445d61264dab1132879b9cc439531e5328f0f21eca61fc6d2bc5892b36a4e2e05b1dcfb5b22e194790f23e9349e5343a75432522e214fa2661f49e8f4e899899d552d47af491a7642133272462664e13327478a0c9c47a465254f23efb393ea760b01)
(br 134
(k 7 5 10 0xa925e46845e5e9592b3ba4c1ccf29f3eac4488448ee910914465e9f5e889a4488a244959217b2f546aa7154892d2c92a2691262469c53a20c4693a1253ba16627122e4e99445cca44d3710e9bc953a7d58ccca785256325a58bf13e13e793eac4428892fe96b4a769a2fc8897f6909d0853ca7e620f34f48d2d7b27)
(br 146
(br 80
(k 7 5 12 0x1170da7f132871621dcf209397d3cb12d3618b87f0ae9f2cd323f4790cab19b94f12fa7da497a564bc774ae4e1074f24e48da62e7d0eeb482ba7e4e9922a9392f9588732cdd0a730774388752a3c9b8da4284f05d499dcf20b293096cad263f9b42eabe2e25a10a8f999dd0e9d)
(k 8 5 12 0x22e5ea514a06d3fa950e1e532b104acf29f5e89325a3ca7c498f34d5889f22eb30af8997ac9548b125b2107728d6c4fa5eb34c84b57a29ebd549114ccbc3c8930f29fa68794cac66e732421e46d4e454d843ca26855e830aa50e4846f4ca3ca9932283533c821cca5911643d04a24e4a90ee2cd143b93e27d67331922cf27a48af21cb254d2c27d333ccdc4f94b2d5893948a744c89f132b35341dd6293a14aa921133559592709927cbd55a79f408558a7c9a26495a7cf33739842af42157a439212c293afc7ea925a21a651e2674f24ebf2a45f8bf479313ccdc0ee3fafc4c995620ef210debf47cb53a71))
(k 7 5 11 0x4549788543cd40e6b32665f551134bd0a2651e4d53a25a52a66ab2b0e60e66d13e855e9274849691312f38a66e6652969094d93cd44be261a8e2854e890a5a4b5324bc486729d8b94c25b398b87f59a1d4a24e265fa651fa0fe6d4ca943b83bbfd324ce2e0e6b128b2f93a154331))))))
(br 137
(br 110
(br 78
(k 8 5 13 0x13d3fc1fc9c23e62494fb2f5ac9e966133b5ce44fd63253b8cc9e83bace4ea0a4b2309ec5e424c5fa243410777fccc1fdfe4f67f179c822f3f4e5622893f15307389f428ad68f92d2c27a89358815192310f919ac9c8994292cee4948bbf44964208a4b7e9cc35a7e4c61e85129928454ca2e59ce4ff2b20e49e2e4d4a594757c949e12f829f4485273e87ecf52744c5d0243c710ae31085194df3d5989087d47d1c87b060fb393f68f6b242379054a64a76d6cee7b13795a4a27239afe6210b2b4089cdac5ae6b312732987883ce5290714d52539d7caf9395295f0e3619287fbdc5e42042bfeae2948587dac3ba8c22f3f0eeff2593e668b)
(br 82
(k 8 5 12 0x45c8422f3d9091799a4e6f0bb4385da1cbe264fe24289243171fd173f1762ee4e5190f2f12f4c86b43844cacfe286aeccd0f16b309fd1625e9908565a1c29689359fc576663fa1e8b40cdc408874c899aa47f2670f45849e0e6f2bc598b399c3d064843facc3fd0c1fd328150ca43e8476727d3f854cfd0645cfda59960ada14fb2f204f6474358fe1036b0fe6322a0c506228945bfc206b210e90985525ae960fa3b47d52e8f210613b6427f3d8224c68513228f2131aa5964c41f5ff330813087d15cdca58ba1bca9afc85168f)
(br 80
(k 7 5 10 0x3fa045d9dc3f9cc115770910e3f899c5e567d04ca72ff228ed264db3507757cfe52d339489920f2947c9459907438bb9788ea567f9b83b90c7b42495cdc3987f65a650232d1e26221cc67f1173f9edfe85)
(br 84
(k 8 5 13 0x379331dd161cc65a3c47c9c378ae32e87333e85d9bced1071717a58eea1ff379cccd1a26f472961bebf1712f4ad332713f1bcbb4181ddfe6b5183e93d1e26e8f1063b9298391d5967aff1619ba8e56dfe47cfd173332d144c6524389920435cdc4488999bfc8a21c8f50c94865c851f33264da4e497ac250c409a653331162735d3593f4ad2f9386913941d8c94ace669932cd4868389439ba2c5197e7e97838a0c1c4fa1c44944a2dfe0ee7109e510e2145166347897cdc4be670d0e2918818ed961e4e43792b2ecbe97d164e8506faf92f4c85121c8b8688b948bb4cc87019aee5e1dcbf989c4a3871a2c851f25)
(k 7 5 10 0x8d0f24292907338d164e50442ce457a521c51f25a587f04dcfa6b5793743cfe739587323c4de3a416530f1391c49e0e28f9290f112ff42ccd1628c3688728ccb290fe4d43fce4eeff20a1dc3ed75961f65615e6b939cd6299)))))
(br 118
(br 80
(k 7 5 12 0x2be7f052a3e8e253151159bbf4fe6321e51822a7d13285879cd4e275152be8a93afd3f92c97879949fe099a293c27c54ff11aaf39822a43d1d0a6347842a6490acc21e2a3fc13cfa8a9950a633fb2c1318bd84658fd8bcf5fe22a71948418e68d548429cceebb24251dfa17e4e8a547d1c4e9fe7f438a387f59da457890d84fe9d0fd5dbfe2e0ee1b4ca7112532a7492a96527b)
(br 68
(k 7 5 12 0x30af4a38e6938a593c7e9327332852dfa872666a9d143478990c6fd7f89b99ca1c841bc794599733278fd1fe2649f43a59371469993a94378274a35f478fd7f8a5268ff09d45d7488d142f68b272ae5ebf4ca8514e215322355229490aa499dac529520eecb0a990a2ebf45478a70854caf421622a91fa296cb90a966e1fb310a5a2d4b217fcf45548da284ea16622152211a42aa6230d)
(k 8 5 12 0x79a2994a2a52a915f978a947a143f88b5f9522a6661ce4e9d0a9458f64559645c45afd3a274af24f69152bd09d2c9219e97f5f1fa90a64e617ea9264196615293208564a2d528f0c919333588e29db09f48a9461c47d4892552cbb5e835a149592c1dc97acc4bc7f959c50a49c21e5f1525e0f265318511e4ee853ea8c93927928a71f50a91589252225520c852c28a90a2348b216223248bd2d3f929f5520da4cd0f3516199d148b97e516564bc3b961958512a5175f99c953b0d)))
(k 8 5 12 0x45a64b11425160aa512524b298683e844a2e1b2f13986cac0819ea2432c94f611f2507d80871929ecee4343595f2595c9e0a9d11240447c9459a9492a76664be4e23d0d131267599ca243fd327da588aa6e894340a2991230d47897a650d14531a3cfb259583ea944487192a74f604de82a98aa244566e4566701434274e23ec9516bd0997f8319f4594da1fcc651cae6e15586a14b088f3e93711f01a0c5427f0d3ec957a1ec3f9533d21c1973708b7f99dfa2a48712f8a8204fb157ecdc4cc9f917618a91722e7903e91517417ebfe7a8912b3fcfa0fb373fe7a22e1fd0eff1fe478259fe57377ea854a3f44588999acb0d08544a9413d45944a17e8a8cac8b1173386cd40fa979ac8b9ee4e1ec5995b3dc9e0203dcf64f2f86c153ae1)))
(br 127
(br 153
(k 8 5 14 0x3949789cc767add54843a254a0a52a63add13a58c35da13c4467a8523a90c0423e5e10a83106a59eb7532242498fc2d1266e8dc4f085809ba773e8fd0a590cc45e87d4e91728c3b9129d08938aa5db0d26e23a7d2a68f27841d3b232631d3b96f20e2edda59ac7e91142452d2cfd04d10a718bbb662224a914654a0c4bd122f4a9b09c41c48322a41aa57a4d4714eb861a08d8a88acf50abd0429f67a22f3d48445e7a855e89ac853ae58091d1129f22ea5112080d1513171319cc755245d3a08144c5c98c75115285d11e88a7c2b912a53ccf4888a6cf63aa36ea2c3b55221445dca43a42a980880aa51e20c45e8a4062aa91214591110efd98a95121e458a341c44c9e5ca8f08bc1d620dae522f073ca0d42bb)
(br 145
(k 8 5 12 0x2ed124eaf48a942a509e9267b2ed42e504e562a13f896a4c52a726ba58a510a9365b748e97a0e5a593142a85bb0902761a4b443a95417ad24a09419c887436a2dd2a613ae50c64393af5376835b3585894b151c29322a22a859e9394842954942c56835b3d88b93e0632ba15425492d52b7454870a154af5659f44491d7a8f538884cc4849552965a0ff2d9ec1dba1031d13d2ba717a8296657a9f63b211ca085296bb396e8a0949505272f0dd0bf3bd5ebaa0ce5eb0fad827b0f3f8691e4ca5290942b743586b54bd5962f48e87980b940cb369fe420ca8943bd57699)
(br 161
(k 8 5 11 0x14b2228acbe82262a110add8484e89f50ca436c549790f0f769294c48924e2e7b117768a942452c440b141a667f0f10b176e83da948aa1deacb0ed988bd11545d46e58089901f6dec1979514a6972d2de214a927aa511e9e88342a663b0f1825ac575492952854a4c505c2152529f50f2f42c55ea2fc9ec4441c3f91f3d2fd3210f0f15c9354883d2c3f91f3d52c74729321133d5290e1f4449e44a53abf49c5dba8b)
(k 8 5 14 0x7adc4bd0f23755d43a2c4b6aa27aa1728b5cb5ea991ca25a7d7a85c5ea7d2f4394f549a663a1f49da0c842b699554286124244fd26cb4cb763a17b091291264fa65431d9882a5967d27e14a7d275175b0e5ad84fa78a9285da093a7a2e5211676dbc17e6545d6d331d06dad86b0d6a545c55ea454375465bd4f4fc24948bd2c62aed182384891c57a1f4609c5461c465b852d548949ad5b1c53a8b86cbc17b1d9f84a63a9d23a27843bd490a254d9faa43d5068aa95da1ba72a8e120a6a4d5b7a8ed425bb1d4c876c34a9ab6214dd13d6ea846eaa5271d0a97ac5596152274a9329eb0d1ba253217aab609d43afc4e97a7d49c746082b88142aa443a95eb1545cdc09372a867a1433d07f588a17e89fa4dca2c4459fd4b2d14a51526294449acff376e8275c22755932cb42a5db152161b17))))
(br 131
(br 78
(br 69
(k 8 5 12 0x10520a3057e50446d4e1ef50b2252f59792d4394b82c3487a5223e1a21f0525b0d3e87097e8922e99c3496a1a1c28506ba0aa72b87bd49b491331468529705868909944b65e4c63a23e429916b4ae1e28f3f2561ce5b6badc14a7ca5ea7111e0e705b091d42890b96670104990e23e0b2f7a84386534b0482a44908a3488fd60944fa05e9a49ec148490b94e225e2435347bd48288524269289f420a4f9695f909c65611e852023893c38869245324392f1f42ca3ca2e599c942062e20444ce68243d414065a20a7aafe523948f1f4719294d45c496a6a399843859949a4710e210f53a58713988724d535126610f53a583590f535483d5272939a0642dd)
(br 149
(k 8 5 14 0xf511272c5c7a8e58b9c47a8e54147090f82bd4fa1c27d0fb0d9981c54135bd5335b08bbf470c151245c853954210a6b159040c167a6b54e1f417ad249692d91929258a694da987f37c868248449c3d29266661ac449cc588814b4d64b435d4ede7f0f23955e3f65e4bd424e47f5fa4e2edd1624bc2426baf9fc4c89316cba4841be0a144654cb04d68f7a8348da7f6e82de5b3facc4c86ec16c3211273c9278286f14682966829127a0e68e9ac1fd214bcd651bd5328bb04828a52676b1459f8793987336d242587349965bab13e85fc8c3ba8c9186d3ea4c1fcba60939918c11a5265b13f99a425196b1f43fa3ab1485ca06d3cd4c24d625860b6b939ac1ca7f5f8b3073369fc16cda933e92ce20a36ea4c3b8fe22e7d4992d4325)
(br 61
(k 7 5 12 0x3843786f368a0b84b3c149e4e4b139cee7d15b3765a20a9ea827d93dac1c480a146eac443e4690d6cfb431219e9217a9232bf0d272f50b11eae18e886b852d91d2449e0a4fcad93dea711233b926dd082b746ece643413e90d25f491399787796852cf642dd8b8911443b9bc2887f3287f38acc484a21cd622c5220a26d2cce27d0e5a693f4386d0afb7b94b38ba864b4b)
(k 8 5 13 0x87a4a1a45487f27bd45ae020ef6b295ba894c872946e10a3bdc1497ace43c52c9ea63b0b13d49cc9ea6773e8dd0a2b960214b3d6ea643b90114add21532891c21c3234092321a265bb533b9f66639d3120a415171121f50b3370c3470a421c48114b231c3275049f923a0d6cfa1bc0fc6d52c8c56e4656e4e4d13fad92f4fe9e25b6fb59c532f5242486664e52d4c9392669ea049692d3eac47289340d042bf459ec862edd03487f23c39a72654cb043f9661946d24c37d4d1e517a87f15936a1c29a428f6e834d841de7e10ea96e92f12625b74e6b106f1eb7919532c12421fd662cc1fd66c107f59d0692513e87f0feb308e394f282a424141fb7562374c1484d2304a27d07926251368de8f38c96966b))))
(br 134
(k 7 5 10 0x9c9fc45e5a733eb743741b4829cdba7d588712257a41458a341f64a3ca0abd48abc23582043cb4fa0f27d99b7562a3092c9c32a5e43ccdc21ac95a2dea052e5f4d99d1437926438a2ccd467107d21d0b5107132ac5baa9)
(br 148
(k 7 5 12 0xa914aa126248e9e56d4232d410bb4cc9c48516196b391cb54af50714c93349492a8c1b60a1ac65d14a332a656249436bd4929217ad84090c5eda65a28bf10f4f7a8b1929c5520819794c1468184bd44ae1223e66485ea6d508459fc58a433303fbf49940a84485161172199a3d4add)
(br 71
(br 169
(k 7 5 12 0xbaf5049d2d212e8bd5fc9439443a66dd2027a9ba6f548729017aa34808929c69640552bd28a10936a83252a31da5b75321325064a0ca99152a0c9696f52420875498696dd529ac1f57a09e9e5ca21d1b0950817aaf92d2d4a7b0e51ba651126ece48e92590d2d7a4948089ecce4ae51013ebd45064a15ca7ccc4957b4b90b755237487bd452dea92822462bd6ec854a8b)
(k 8 5 13 0x20a7120210aa56ec445294b1ba988a140450b76836b071508a1445bb2f728bb06ecf5334b7a92b82c9c4cca52124ca85ca2ec25ea5b6d2dea4245754a8b0a1848a3a95174b0a1728549ac8b52ccdbb2103e8bb28f5d38af5323746e932bb5086d0876e97438af47a87a9c4a0985ba6b22d521fc27f05369ba6b0e790a2d4a1320613e97552e50bb4c87154af49086182942a59583c87a52af42623eaa57a2847d4cb942f48ba58509e6d6284a7d765edd99c94508bd928994694915252c95165ac3d925b59de4e1ec3763b0917a990dd5e86edad5222490b754a8ba187ad043963b09054cbd32534fd428af2a42c8a93290a715e8a149d4b2595815e79132715ec944062251d2f15e549f64ae512f0f2a192b766745))
(br 64
(k 8 5 12 0x5288332d42fd21220e7a48421e5e578993fcf5962fc32e473d2469087d3da8602e507d506729392349d3d8486b08587a2c9c942998e822d4f549427d13f35827e8b2795e6b65a9642f504fd7e3fc5dca519171f47f0993f87b1fd0acb5093308b8786b93c741174f7ac85521fc8725e45e673d045a661e0d69993c741fe8222c459ac449fe2e0fe6b43c854add12b7e846a422c2cb26449917b09f67ae512b65885a492b10a2fcbc51a5f558ebf5422422b29e91b1799b9602132aa95ba193f51e7b21065d1c82d6c65a0b3d3e90546c8dea28c7d09196c7b8b8734ca144841f642938ba66b112b06b4cc9e3a15cf506f458a5a2e2e6590aa45d87f95a462641ad33278e81fd16bb08ba78a5d1e2f6190a95bb45)
(k 7 5 11 0x24d7e4bc3f8f2cb4ca8414d92afc319754218d521fc9792ccb1061fc6e6b4cbd41f54228497a664e106997ea148290109921cee2644cd6d0127a85ca141adc8dea8d11a0fe773e8771054be56414ee7d195325843e961ad9c50112644932264fb2d29a15e6b4cc9c4986327b17448fb215483fb943bc243ba6465a143b8635883fabf5b90893979f542dd))))))
(br 135
(br 149
(br 110
(k 8 5 12 0x99aa445a94b2a5a163599ec5c49890a2d4abd1ea1e54a8b93926a9397a6426a9358893225352ab215494d10a3fc5ca6a2f2f508f542484c5c27b0972a6a7acbd327309994e9358890a2c98853b965e8d54884cbc58c1434a62654c9421327f27a2735f90a2d4b29098cbd522626d262414fa9358c3420b1714f591f5261cb2f29a5465f352533d1eb21548b148458a427f121848bb49cbd420859bc5c429175d8bb949bc485764c9294f62e7f1325662e8295390a2d4a8122e9491740850cc4f20fa499c44a62e8108bcc50a799794d2644ccc415331948fa8bb957e0df3126335295625352914aed9087d14a3ea040993bce4fab127294c860a9d)
(br 134
(k 7 5 10 0x429b4fa12736c54e2ed2721e51a589055eabc76a6e1f5625f8589552c4e2ed97aa42c62a22482a4497c25ea1023d65ea922e82ac51a117386b298cbc9783892e0ac11092448d76ac50aa706d82a6614d76cd4f59b87d1eb2f2723ec14e21e4989313866a1b4469ace17acbc2064e24f4d2b92736c154e9d)
(k 8 5 14 0x2f45293aa9a9cb68a92954e4d47ea6a85035ce5163f86b47a966eed0fd4ecc494921478a0929988aaa15153ccbcbf7e842d65532634d13a2645652742902a7a6ac449d332104ca14a08cb9ea054e13ab14984c85b409e51f2f0933ea9a26e7f8bafdca26a9d2529acbc1b5cabf04c9fc949c410477535f8234e7354a65f5514e212732694d0e71722f2f9b8a594cf5daa1282287410379c4c116853ce71b6b8284f5328d0999ed045054e4e66a5d1419ec165e4e460d347697913ac13849c9754e10aa711a991824ccf6132f09d9c83ea649ea3c47a7497c254f21a994d13d27a599cc849e96d4f532505c254541a6cbe6ef5)))
(br 161
(k 8 5 11 0x13590aa445b943e94a384a51ba9907d548dd52c8516f5032b74e5908396db219e84c8a990aec215c252841a9509375328b7a8e513590b747091a2644ccfc8b6ecc45d8ed22d5220a8b10545b2d4a1764bd97214cbd6c28f2021555495152ab72116b54afdba0fa8724297a9424c49dad831135b9795b90a65ea2ca13539cbd3211739cbd12dd009f5b4ca2e5ef565cdc429da0ee15c9e7d4c42060af5b582d72d8292172c047091a9695d1cc49aa452d6e424145d24c416c220a7d42d6e5e23c27afc80847a163b05b5bd45f85fcc62e21d172bf5b90b75169d)
(k 8 5 13 0xdd27a14a3ea655f9c8e13dbd44e60a166a57a8979491673952bd6a61bb3909cd6cfaf50a09f5ea45dbb613da75292b62127b429760b34e91a9e8a95da9e5e2a4912524fe2e8d65c34508bd22ae58095518249d524d53b611c2425160a970af5768997846926651ca29b29275bb311ba139b0cbc6eaeccb3284890aa68936eaec1f526cb3bc35624743960281202262551119ba95ba8f07d49c34295ba3f46ed35ca9d21a2f44eb96024745511f392744463a27662a5222ae9e5ba22a72c050d137889378eb76b68b02169a1e5425eb751e11748a9a8386aec9b82c6b224d03376eb2e7b33)))
(k 6 5 7 0x4f5258aa944ea020f7013e91508d5dc2542e524a09997c96122752180af453a4a2450913e4ec957b0d))))))
(br 122
(br 133
(br 130
(k 8 5 12 0x116830dadd47b0449d024492d1ba8dc948b47a944c840a65ba494dd0dd0a2379332593b051e47c3dc9d1b44a749a85d9c892a9444b065a27448c8cdd11ec1a28dd94cac524fa0e72b6087d252576921b43ed26c29113542c048d88db76d637656c14c8995244d67293ca54a43c4be1e4b1322029948899409dc6e9122464a10113522774cc9c19692d06de4be1e1bc6ed064f2b12b2573b878a5cb49dc04961bc4f89e99075a3cb4a08aece5021db39aac3cef494eacc3b9da5a91f30423c38c8d0223c8160ad53e1dd5b166ed13e41ceeb51820e275aecb45444bd0339ad9da304815ac9d3b0d)
(br 67
(br 134
(k 5 5 7 0x3040ef1b8ead46093126a2ced04a65eb34581a6631b08138ca56a45459a45daa9)
(k 8 5 12 0x92b752324626edd0eaa192d64929172f13a0da77269316e86e93213d4a8f1329d928a11ba7776c6c50a02286b32d11b6e87d7e901036b7532769cc3a5398ea05295486eaa6992524e4a09fc9ca830fa9a054a19425f1b32b7443d2f205ba55446d2f4cbf50aa11322372f25f0f3988b37502a9087c96361fc6ec3c376c2a098502a59aacc468b53747f8dd40d463a494205bab594814ce647c9452c7d8ea04a0a128d508379173505f3e83e97d431d11f294e873252772f26d07127850cb52509d23e4b412892d36c1c7fa1e4b68e4587d0e68f2849e247414a42989e8fa588f32e5edd1ba3e92f50acd32106474fa20c7db0a0445a444288518532272811856aa10fa1f50a458459f65e4e8a5861a993d1e1ac2d93ca59ba8b40d054ae5))
(br 95
(k 8 5 13 0x2ba4ea94193115cee183478ea64548489d4489b533290fa45952246521f435a2c8d827cb68e1f46d879414a64e774c93176a7449e1249c4e932778e85064e9d94a0430898904989850a1027b11a915086d11d47a15821fa85247390816e927274e8244ee375069915b29212375322654281102494fd4a447e3649492d2e4e53c2464b27b3a64ee1293ac949cbb4fe3f4515fa8523e8cce5169d598949d450bb440a5a5352d6ea2c91883092a7663692032d5988313a7711e41c9c479071b4044590132a05ba9954cd44e9821492b6972913154c555d45840a3c409829f26260cec8a903295a9db0d)
(br 116
(br 76
(k 7 5 8 0x1312470929a44c9c44923848ad93cd492a625845686d46cc66a4c61ea91294689f5693524f374a4da083a0c9e0e08350c74a586d13c8393ca54ae51fa569021233126265103414e839d5c97d2c48c9e52b3)
(br 148
(k 6 5 8 0x4fa343f87f40a949d0b3166e54e9152968aacd4b2520e5053959872d047520e91568b32ec9a883205cb391031552a2c3953a0ee479453e2854ab5)
(k 8 5 12 0x2b450c553e2855243d66ed091848da1c51e2461a8d09ac251a284c15050d3ea0459850a24b55489a86d54c9c50516e524a22c87aa6560da8393d4d4a26a9f2a4fd0e5848b5958b527ca99ba3d0d468425428d18246682a54094449ce511e3e8fd3a038a3ca28aaa44eacdda11260a7460a6a54a3c24f351daa9479454a4748b3b44495272a745a9528f1230d4687e94a2a4a1304609caa53ed3c938a55983fa95cb4140cec117378a8a6cae4a137aca84c115260a2c5995950c963a1194252247d0950cac48a2b0d768a54dc286a2ed14aa5847a964afd1252cd4260c266a23a6f1830949c1cdfa93cd44081bd03494eacc4dce641d1e23d761fc45a054a0cb17cfb1d0faa14eb968275)))
(k 8 5 12 0x4551b3715e4cd146e9090dd50c54da375032928224a8b94acc378ad24e8f368a6cb491c24938c2af3a88b1168928423737989ba8f4c87524a274734fa6567352723246492c56a3516454276773124e9176c3445941288375029f5a9354a53a23c32cdd479d423d16915287d08b0e67d20e8fa090411f2d52832ca5666ed848491e949c532e5045a3d5a22c929da8f5492b282e5040d05ca8b528811274eacc2068222c45a054ae51920fae540aa4ea102b508b568b54ad3a2bc93a56b528295a9256a2d4ae511a40a564ac9392852b9483ab516a902834952b9516b39484591b49d1f3108d98caca4acc26f296e9291296ed85023f42cd1641d1e4111e25a733ed2439845c1d1e611ba24cfa81a0b95326b)))))
(br 127
(br 144
(br 76
(k 8 5 10 0x1390caa913a24d52cb11d5060e21d52bb0a54d55214aed4d5160c21f6729f829398fcec4b5c24fd39349239783290e3a2952308736aed6a48c60a0a61e47394f841a94474875ac8c8f9da47454ec2bb0a541c7e9f2d54c6c41a5e56c835a8a12b6b511e41a963a14497a3e5263a7127e3ba0e0e24621d6a6d19641a942d5c3070a59693d56d6b1d5493919638cbca093f9787f8fc1c529079e8329b4c1adc75174b)
(br 69
(k 8 5 11 0x23e9b88941ad43063a0ef054a482a0e4f3893927e386632f1c23867f0765a7425e71768e1448e183aa453e3a83915948ad931184db2f2aa9fa3f0770ab476b0694883b85052b4504b2cbcfa56946922ec8ea533727e369152b835986b72f65870d4d06a50574548a9f43e91241a8d6a0eaed041bb672895494b2a48f85dad8b565ce53a0dacb12d7087b949c44fdc22906591f38cc4a0d6dc232c5d769455a23eadcbc82856cfb05b0d24b0abaad8ad15a524fb3920a56d8576cb0bb2e85d9ca0d4b3b)
(k 8 5 13 0x39481284a904f9ed5a609d40e527d2d394e847926e527e9f5689fcb552e11394fc1423b394fd064b51d548a31fccb0fe834fa9441c8f569394e8bb47c5193b4b5291f4fd042b74b4ea0a56c1eeb62527ba5c744565220e96a34089d1294e81ed3b5b40c745183ba964097c4795b3e9c53ae10b0a1ca12368f2f82eaec8e91d3ece506a57290d1031d0bb47b8410f1d9ca955227294a0494830a0486ce60a5063f3b1024163a4c43ea950614b1f56d531b4fad42b68cce53e22441a951f12643cbc089a9a0d6a56e5f3b075418890ea44a0d4a2840fb3d41a9427d0689adc6d52ed)))
(br 114
(br 76
(k 6 5 10 0x9eaec405772d0a5d065a80c7c24c6e916879da470f0fa4f8a6c8e721baa4a034d14952b865a9a84bcda7120c9786b40b76531b1293889eb744784735a0682063b7a8ca52ed431d)
(br 90
(k 7 5 11 0x21c3dc3c2fca31f12343e822368f11b43a0e62a50a13da3e07b8dcf646296870734e850a1eb652ca9cf5071b08b5fc7e620a545dbc8090e29452d3d071b08b5fc7e5ae10a33883dcfd0213a569b42a451d8502dd102204879fa0e372911e51851c6cc60a39fa04274815f863519c65214abb0a5ad8a114b318db7414a509ec8bad9310faa55dd2d0f1d)
(k 8 5 13 0x11f9ea5e24c42a1c91ab44f6469d2892345456cb4da2932d27c8f88735cbd4ae112fa88a11b450902a543c745f8376731522abf9d87f43896c5442c8d1f70824cf6a30f6878e88acec96b855a47c17d031d4e84f50b1513a28e3e7b23abb0873090228c41a06966b52d0420dc24bd1f4760e21c8e86194a348ea52816e8a59ba4d529386731f1024a4e31d4e88aca48a9078f9074565f412521c63e23e7b2830797b855a23f370e13ea8c9e88fd04ad10a838acec15b2925b5d25e20e3f418a88311e6111a818ed2d4a8b)))
(br 134
(k 8 5 13 0x22b5b2ec35a3a4e88e93f91d24ee54497b85534b08f9ed3a20c8d5493f454429059ca2a7b4fcec385824a49a8bf949348f92f234d72d4e9072524bdc31554846cdc24c9646cbd5a32470ab4549931510e70a0b2dae9052fcad11a608c15188fce53a2fd5a5310e82d6c518bf54a0c32c83968a92b59247e0b5d9da2c2a53f9781c516ad25e4bdc2a90852355a4bd533b8abb4456b65d882a7596112c90895497e5125e235155189d11a9f829c44f89f64b045491f4a62a819d84a65e23662a925ea32a21164a4e2a3648cb0e2a382cb696b5)
(k 8 5 14 0x4151d20acb2333b3f49694632e0b1b106474b6276ed22d2616b1b13d96a321f53d8dd4c479068d26223c7d9e82d50731a5c75761423b67622e3a1bb2d0ef4b3173b8a84094a83102709dc29506448776ebb4529ba998d8709dc64a62234dd94a0c469296ea64374ee46d3b1bb29418dd1c26ea251715c195c3b6328e89dbb62a935181c4ea4b5c2a321c94a3a20487384dd8aa2c0bb9ec3e461068516f51b74428513490146842cc5018ed3e369923a4bc44b862a11b152b2a5ca4146dd1476138c6470cf636ed3591d5645fa7b0f23e8e8874ee1f5d23a2fc4fe473d8785dc7c9893d52865c8dbb0faea642863a37443a333b87843a0cada244a542dd8dbb66aa9))))
(br 131
(br 130
(k 8 5 13 0x9492c20e52a5256a593f24c50c9e7b3ba74949293081acfa4f51cbc60827f018da15324ac65c9c26502494f71b528cb13f6092348c94060a2e4a4ba58cb0df2595d0491a4a524a5c85172f023cfe4a1f4709b43ec853252493dad031d2929083fd25220ee809bd027b4eacc978b30ea59837d6c9347d027b4e814646cbe969d458a5cbc3594ba8a34306d61c4b5d451a22457e7e7d3d95d0f67d10e1f4f65f252cb97a044592b253230fb2f40a8d6b0d)
(br 112
(br 151
(k 8 5 13 0x274285321326b5a856a4443a645aa068a86856a644395ab52c2a084c923ad9026b5181ec9a6593d0e7d4e8928654c8712df1d133255a84e8bf5a9acf74b28a2d4ba0cb5928224ab536dbcd72b47b94a084e9ad321d89d658914a64ab3125485614349f85acfeb62655311eafa488f92d2cd62240beb510b2535a3c434fa44a8e5622596a90515cb4f11f25a585188f9c6a721092d1642e5262b0921496a70f5a8a5c7487a3b6f5852915aa4a9f0d23a13e9e652527292951c8fb94e2b5aa84cb94265ca8f2432911f7292990a76828b)
(k 8 5 13 0xb5c9e573d1475adcb4b27a054a667ebf13a5253213ab3a5cf4d6132e52a4bf10e95a434ba3c6c204a99e92b45c3446e7226424b1b9cdd57e2924954222d5a4eacc32899a088f2fc519f56a23e832722fd1f2550b9498927ae8835a8af10f3f06b43a3e4aa9a58b54c44969739047a0ca95a8a4b94c3aa64b1b9e92b52c5499432d3b4111ea5857a0499132a9418431468b38ad6435314728ebf49d662d45aa7b0124e284b32be729d0875a8932664b450fe87851aa4a12d57f1b728990e2b509956d145ac6c3f85a43c65d04654c8af15f4b5a8ad9ec52c6cde9d9080ff1b26d261b2313a10e51a9491aa64a0a52b6434105295b21a0d0d160e32b1064588b3489fcf445907538eaa56b29))
(k 6 5 10 0xcb4a44051e52ed65185a90c406a66b43c6c4c88f4a4be51cac40494c9542085359bd2907d0cb3f439471b4cacc25243a3c43a8d6b0d2524a487843c3e3694d256624c870a33d89165c2451ad61b23)))
(br 130
(k 7 5 10 0xc6aba30cec10997a15824841cd22425832f4c83da4452502855292713b939172f2765443fcfc778dc741f5222727d4083bce6367b4eacc7696a16637cbc429122152322502b51271172f408459c44590222ed72f42b054e27e7b0f61c67eb519648c3ecac3ecfcd6a707bad88d9587b13f40ad646771491f54e10b493b4f61124fcba40a9e5eb311a4865e2349ed746091a859da2d3b0d)
(br 118
(br 89
(k 7 5 9 0x3a94516a91d2256a797a4425a999080faa754c867654427f3d43b744490a488872467aa797c6c1fe761ec917491d57c9911629e3aa928623a7d9c91d54a96421bc27e7d90a64226433b051538a752a2c9d9ee5e9d)
(k 8 5 12 0x1394fc9fa645dab49786922ae926676a51ba2ed32454dd2a72b2c25da2a6eced5a374a9cac4e5ba4545174ced4a8f053a96769b8ada773f14e4c9c2a5a981a54ea5ae8e69d15a4ea561921b5c32f085584e21228764838a2a8d569550e244aba2350b3f4eced170d1764e86ed4e424fd3d132529bb218d84689a8726e9e88390c6c9e853c6e428914208736aed1b90b766a11ea524270a24479322648f0b293748ada7423dc33713f485c30d35cac29d1e10a469baa70a590951a69c28f3585b2423590dad98c4f54e1433dadcfd0f1b978449c44c8bb11936d867e8f1230d1ba4193547afc285ba2328f2b31b9f89186a1c25e7524e2a09e57448931ba8b0faa54e89f93f5da1e360714491b3a415e9253d84db3f4541c4bf29f1b9c83e8e25f95c9c9a6c2dd47c8676a9))
(br 112
(k 8 5 14 0xe592c6c1424ec05ca29e1b2311b11e7b5a891c6c4fe4a7b3e88b46c3dced235688b8692304b5333548e3616c5a8ec839d9b552bf08912d3a2448519648cd69d2568b53899092942bf489414e9ec29353ad8a5266368716f658998d849492ad4da6b95a3c232810d685958812862aa713a23c38a74f650c852b7530334785d262854edbd4a8aa2dca46c8b11653a1c868ad9345292d47ad6362928b1325aa3c4ea9c47c96566b54cbc4c847c9d5a4554a14ead86850d773f182182b54c95d52a042bb2f56c35164ac295333b0a797c349792514e899f8a79188f2768352d4c4b50e49492a7e1854ab54781be3ab50de8fcb44bd1f96a95331b5492724ea72b64bd1e2654ae526a2b753ae93139a2c968a54586d2b71da788953aa53b21)
(k 7 5 10 0x1c662a914eb3167431324c445850c9453a927d8dacc60c350f3d0c143835a361c662875485491b50a1caea369959cbc144d61ad2b5990926453a6a7313f92ce429e7a468b31669aa9d0ea98d8b511aa7122498eb2f0fa1f46b53a1e1b23)))))))
(br 118
(br 127
(br 110
(br 84
(k 8 5 12 0x8995397c651d2844751685ad420d62a5083162939d91985cd4a89620e2995042c66e434e3398e9450bf4187145ad4a594ccc588e21b4589566a2333b08938a2c4666b0b5a820d63192254b2d13fa591f26f3fa088d2327d232466773f589292973912643ac42835b1ad0f3522652e333f9789a8b18bcec34887a0a2e8715282476a21dc56d04adc567e253358f858cd40a551a0cae2c4a690a8ae5c456828935cfe331b)
(k 8 5 11 0x11a9913b5f88ead5324cd3a50c96cf54b3108f50905588b51b505079286715ad7f312664548ab2e96a113d263433d87965ac62e9f14d3c8e20a2850ea449c5464a53322e9ccc53a14628c9d99ce44ce7282a7d630d1294644be529912922b195fa0a9f2264653f513888a9c4535061dd3322abf38a1409f8accd1622a8f3c90927697a1622c9338c550aad0854186194a948b9354be3625e9b9e4a5a3e97a2eb584a6662bd))
(br 134
(br 68
(k 8 5 11 0x9f26b1713e9ec7c47dc31548456e421cf351532187cec16b3b90c2c20d1698931a591f9e822ebf1508345a16b590ccc2149335821e666b4e80d651499334e85a99d4671458710bf26905424f74b2425ec2d3e5649122a8c90b1175b5ac844388545b85532f2662a48da5a7e4bd1fad88313b5b15a54c54ada770526e998a34189d216a9adad6424845e8c92348556c544cd5b4e88b20d46b59881c4a345ccd2339)
(k 8 5 13 0xa3146b513b1dd96297213ea744592f43dc2394729e52223e72cec24ce34b90ab424d3e070d6d5b2f728ad13a56c84588fa4854956b96761c49d4847789838ad48c8a59c69a9d196b1232484e2385191f65ea936cfc5d8e528c47a7cf20f29a9333b9caad4888708f99d3442d3e7326e8b93b4cd6a52c3fcedcb394e93927c2b69610e3f93e76e54694b25f091621dd6a8ba9b33428792269d09f3c8514ead45693f091624a55a2b494d2e76e53d8e516a42842ac4b538a7c3965e2d69a9d36cc42f43cad4e225e0f73938ad5463844e4ee4ec0fb6d9fd2e322ec9c9dc4fd29a5c66c2715495509f24caf4b155498873344c9c94b0e33b97cc4564e252d3e1e49baec3cb94978fa0f277219451e0fe1fd1671276a5c652721568a5a7c10a7d4cc1fcfa933b8a311a7d5483dd2d3f3915a11a7d5487d4fcbd6315))
(br 152
(br 114
(k 7 5 10 0x2df438acec8aa2e474b0c5470c7e96456767b13b8aa3a8baec26685234ee13e8503197ec26511d3d96722f1d22b332f8710b6519448d419deda1e41e506429fae10c690d344566687adc6c5d91f3d82fcce2e2427b11a479ac2425f47cce3605fa19e422e972113b9788ba1cdc3d8851ed3e4ed2f25222ebf43499c62aad)
(br 94
(k 8 5 13 0x6d0795d91ea50b5214da21411e735a9b53a711353084198444e6a6d107095a8bf10b32bf50a1ac3889a84b89994d64f0d21a56a2f89abf626732268ca153a029cbd43389063f8773f4f31508342d7e464f2854f88313f0b0853c84f18490cf6268b0fd3c9174285110e44ebe65309ad4a890730778993512454e21c48f5d94914a653f83bc4d2224c6522a329358cafc4f477478cb134288f19417d3e8508927cbea511646c45d0d3e47c54f2ad)
(k 8 5 11 0x89a74a50a3848712748aa96ca8908aa66715fa26ad0389b53a20d4a20d1310632c9e2164f39a64232cba6897a6447d34e6194b532e729d033ce50616b616149c879aecf596a54492f0794544cad4e226a2656b5322aac9272f65a24a688a9c44fce289a76967b1968c92f1953245cf2a556c84106e14288d0bf70a14be1969910a1cd32b110b2fafcda05354285a49ec4693a236e14297d5a46451c6c70c55124dc2fe6f1527b3310a4cd6232d5a28d122c4cb96c6e2e0831aad49a94d2371752a248da2e11e734c9175354aa122a22f15648a5455421ec5f5a85f45417e9abf237173cab6429f)))
(br 140
(br 82
(k 8 5 11 0x1132d3db842b47fa58a3a9a44186c2276838589dd86264e5492b5133064555acb0692269a5867283a5c84488949ed4228e5aa182fc7c8b116cb11fa687d9ca0c4e50665c6c2869b0b90a7c8a9121f69a20c8f2968908344ce445ab4a22a697842a0e366b10689a2c2f912429e5c222c42a0cad48af45350689a8211e6927f413089d8838ba156210f0b10b89833a8d068b13d27a52d0b41d34a21074d22b3fa09ad12a9)
(k 8 5 12 0x8295a5a9c4196714e8791c55b210830a165914509b69617ea19a8ad0715ace4389074b90a7c51873488ad2d44eb2c8390856a5a8db8419291286971720a284eb214f87526a852423851f491220f28570a7408b34d2cea2448db850a9f5e87d14620e6a9154a241622f5122c50b2871b52d429f0d2a99a822c9fa6a8221cc36344c4989cac76754856946b3d35173b054a2d7613e4f09f4eedb4d3cd2e431516a22644b2c429c53a2267b56832e729d0faad908588b18ab2c50d963f52915ede09d909043891d56879509d5274b1422c8fa2427f65c6d3e0e24149a90ae135a248a87d0a67120e968da7c2166a4862aad5e889cd48ead40ea8b4896a890459dcad348b1083519acbb3ec55533f))
(k 8 5 14 0x5ac8490a8c828855ea7c46d6aa91398b94106b54d3642a52920e2e51ca91848712764213d8bc242d4cb458754f8a91ccc62d4f2504b518c79adc85124744589f184f32913e3f9172152854a34658e646c90b2cfe9f0f60a2a5d24cba08b5296cb90a2e2aad162536de65842d7f4d29246cff159a8b51cc52a2a7f908489cc0e73d84a144bd3d8e88390a9418cf60fa46d06aa1d53b2774da4c55ca20c31d6c1473ba4c5552a117a7e85294116b6154c6e421773f45416b212ee7f3d5091d23b3f07bb0c8423e4211f21529218aaf4a0831a853f4845aa2c50517498aaa55b13)))))
(br 133
(br 134
(br 72
(k 7 5 10 0x774e841562773e87756c6c9a871162772f6722c43caf55b271064dce613a87256e9446661e50515a549ce4e09f74a0b3904fd15d22b4f31110e13f0521e731bada24a9a5e29652e4b4f3b88523c894f9250dabb1624fa16662967910657ac48ba7c24ac98987b494f2bd93cc4394728ee1dc853e88345ccab121c3f9394bd3f058d92f27e66b3)
(br 88
(k 8 5 12 0x3ec543b8484fe439ddba29e879883ec14aaa0a1bb4f0dd2b69f6b29e1f60b558d90544e427f59a748a91954822b55a78a7c562e7f1ba3c8798aafcee93077126713f86d41898c650a20c7122aad106bf0e2933c824f6b4eb7485095a374f8c8f3153e93316629b276ed2c99872a4c394e683a5a322d45aa333113a41b74436b133368733e919429343882166737988734cdba293378a9e62e1263c90b451ba4e43cc9e9a24e85979f60a9f)
(br 152
(k 7 5 13 0x891b9763b8bf4589b9049b9447711222c5f3caf51ead0f21e43c9c56a0f2b50b5369c62e17e852248888b0736ea1472795ea7c4e5139982b4773c8872cb33b4c940873bc963623e6614d209dcf2dd06d8d8892328f2325e9ce4271a78929e4928530d21a4824f479253cafd1310e46c6e6e05fd2f2ab506db491b1b978790f27111238c5c49893b49dc958795f8f644af64e9d)
(k 8 5 14 0x4545b62b4d14d2331599d2443a0a1494be0a9d1924bc9f82d6d665644397b2f8ace49c8ad93905266b5074d3e66020c168a7793a7405a8f28aa5ba08d9fe9e9d0bd82a7d675113e13341b74715a9150e5456927d1121175b3c94d2ed274b56865c6449c8b829ce464939dd1e710729c4ad209e482839a2ce22d41f4ef05ada249787320b4f44cfe44ce71cf193490544acc9d83b9e43b9a69a9788b4cd2fa58479672f3988f1129f93b753a08f1f69f1911620ce749d2c464fa39cea4eacc8c8419d443a3d6a89113a593b4bca6d9ca6a265592823e9f3b11f2f8a874a2453d1e23e6623e5e27e96715ab75532126626e49d2f99b74ea17e49d2128b2f3ca7d7a47c4e6ab27027cf3459b83b87739abeb68910ab3569332ab270731c68a1d6b33717a2bca2a6e4913cea4e4378b4832892f43d6c998752668528acd5311))))
(br 152
(br 94
(k 8 5 12 0x4bc448f23f4cebf0895fa0c45d7e8725ea9a949aa5e22c7e9b4ad5fa4c8fade27e5e4e52f90888a1c9a841c7e4297a64cb1b2264bc44abd262b5212422155a794f8b3122ad08dc856a418854de268908fd34f289888ace5edd4c9ccb08775792d2e7270bb8d8b0c65274f90871444374e28508538a2444888c5435c9cf2ad0829c86e8d67993a657e0a3092bb15243610912bc37636999ada51117e46e9e224992791b4fc9e5e8f2362433928885598792d4850ee23d7e1fca59ccca42c94e216abf17e2fe732d0e31b25a9a92d52897a724e52fa59174b4e6715ac8452e6a144be1cc8589bf5129d)
(br 89
(k 8 5 12 0x2141fd424b5336b0aec54fea507f2b5fb3514210e292877e897c5e2aa10ca44a650a058a862b1713e9956890a92242654cab444e2e1136927e923f53285a29cc5149294a494286d315a79b5624565e1624fcdd1f22e2253245c269ba9930cbe6a29ea590c6c1fd7e0de3f9d36f8b848562738f86d1fc44a643fa6717b4822629643493da242252127a3e2429ca6e4f5fa2c4f8509332f7ea14964e450bf49a92d9288589c5c9ca2e8f92242a64ee9d)
(k 8 5 13 0x22aad1d28fa5ea50da569cc4286eafe5a9d0654bd325348925a9916127a952f4781ba89d749cd1d7e2265e4f09e2b63e4bd1e734ec8424b273883ca3d5a4d50a23c24c9296a8f909c42d4add164279215ba1625ac8411ebf5aba45f8bf4856aa1369370e95a88558842c9424a8558cbc4650a0dab197934429e5421d21ec2fa15636b236959e55a7312d6e92710a92b74f23749290a5f10acb38919266dd2d4429e55a4cc9c88ca96bb2144a762e23c39a4a710b116a534ace6a117e42a249a91e45cad4443690b092572d39b75329f)))
(br 110
(br 144
(k 8 5 12 0x43966a125e9316249ce249cadc94285272b3ca7c2ce3211f41aa5122943b90f2550c6c448289dcf21fd4a43c30a95162d4284f3254f87d06b4488730a95130bf26677388a7af53ba994117452a368730c95528f0d21a4895287944ca79de8a4cd3521f2ba991353c348be1d4a62254a56cf29f29e2a61c479929fd3e49444d7f174593e9628443d161c4794f92c8f96611e8b2888f1e4ea8bd4c3c9358b88f8290e7739882a264e44c38ba48fa27351168985547c9421c9f3e88b90e6b44a95529d)
(k 8 5 14 0x2749988ccb5275892f26e16b1923e779683cd264eb125e18b939e64a14c799ba84e64952724f2d24eb122a51515979271153c8939e62eb13e88491ae92828acbd42739584dc8f8aba44b53249c939dd3ab19aa7c4455d4585fa1e8b4c843a84858d8b121e42a643a8614392f44c899b50aa13991b21e1c48b99c649a88b2928599935564a587c94aa82c62f49a58a58ccb53ab3047a7c4f97e28abf9289925e7395d44e215334a3c54d1ea514a61a0852cb427e5e7304f9f51f5388af42c64e214b122e7dac81f563154963a10a53d07250264a18b8993b9f64b2d058c5e4a97c568a2149304cd44e28b0a12c5138b8714c9dc2961e87051c08b152c653a54c3ea4a711154391530945475433547858c9424a879ad049ac6636a9))
(br 89
(br 78
(br 146
(k 8 5 11 0x8b1ca7d0da2b43aa0a7d4ca7211345ab451696416727d28c84256733790504f90994ee21f2b2a44ee828cab4729950a3942fca34925aa6cacfeb126aad9359c889ab4265cab121ee939a44968a9b092146505c08770f43d8ee959cc8573896d2c99d1c96c7e2623f4b0de2fca2a923e5692b3990ae7a685fcb49085fdae5aaad4c908b14aeaae521e0e759828f677ad9c45f88992cba488730ee4f3d845ce67b4ac43dd29090f5f9d4fea1)
(k 7 5 12 0x2448995558c74a0a5689c841fd7e1cd4b898a4d2e5a44c7b07d17eabc4dfa2fc3f6973baa9fe3a44e42a10293393bcae0a22c514ea2961e7f8e8a0aa51390ba432ada4854a43c89c843aa0a4e5ca714594d1dc4de6a44e5a53e4253c52c3ca6cb6ba4f29e48702083354b6aa899cc196d2728b6ac6aa242512a6b152ce4fe5b505087d2562a525f134287f3a443ce7691623a596899dc82b952319))
(br 141
(k 7 5 9 0x2ea29532132b1aaab45696242843d554210e82b9425f6db59392b4cbaacd5222452d54c20e7254c854b192420a27d29a43a849b885589424869f1911726562ad3989d87343a8450a644666a728e5ada44cb25)
(k 8 5 12 0x52a44465424bc29c3d228704e57ead3a5323a48793d4a8b1fa1d48ca1d4211587c5c5893922ae98bd7488af54a7f1252884ae4b2d10f0f0573fab52222eb116274a444651758a0d3e4bc7113ead04fd555ae94c92d3f42b4ff130879178a9b439d32e542ac48a85866a912ab0f2925454b9ac25153aba45062a9790f1fe2e45429bf6923f5ca2326542a1d422444b62eb1122a90b14f92b97828ac692991215e962145521f52f4c9c490ba4484a24f88b4c82b8ca7f10958c7c72cbd22ad25610b2b4f83fa432ba787e8bb132c2a6ac63e2654926a08984a16936923ee5978b122e4ae5aa91d25887543d244bd0ee51cf2192a868a73)))
(br 82
(k 8 5 10 0x1129107f54e22bd05ea429f56921242659292522296aa6e514da7865a26a64fc86331b03dc5c43aa5622a454c3c1528b87d6c32887a08a0a2c62e91528989f162a90a992d4e9b199084f953211532a65190845c5d231944a744666ea9887415ca4954d272bd22b131160de510b552e90c249ce548c1656284e925a65d4c7494361050d1ec313152454a9b09392f4379d2a987830ce443aa4b32526630a2a184d227e364e49c883495534da9c66428f)
(br 138
(k 8 5 13 0x1270a9b0cbc4bc50a26ab2b038ab57a0f2ad1698bac53e1c4ad1f5521631707573c8421cea4ad0a1d52f45cfaa950c9428288ab57a2b47488d22d5a44c88ba51345117469f55225f2b11d74c5c4969621e5ee55091956c388755092b3ccbc508fa1f4f224aa12b4798bac434a5626aa13a80f27db8a84b6ac62ee94f843b94cb3703ec5d622c5420ea53d0ee5196415064dc50db66a9f8cc6c12174ad407d42d84e217e7192af53e1199aaf45eb943c9cb111271dcf211719b0c855a0fabf485130e5a092d25711484e2445210c25f3ec949089cc85413ec644dd3b8894590ba5521748746c959133b8e3452371d082484722b26d2325357e74cd4b0c84ea9f2829083ac947743b95428f)
(k 8 5 12 0x9f08b90a740f25f22e45a44e622c794eab49085f8d81ce12b172a8416d909c53a075b6c842b53990a3c2736d90c6d3e244a4ab45a9c57b1917a485422424857a7d232299caa112f5e8bb22e4227e36ad398e52424bc7772a8422c9f7284593e7913ea190ab51e1cc15b8139c844164e1c4298b1909f44854993ab4e69f2f42c4da11cee1dce20f3171455ae54ec941fb358b89aa42ad1214c8795e888ba55273142828b550474b9c4f9e6429d8f88f2429d2722b49daea7c48a5e20c7327e36242732d43594197a151e214914eaf426e7521522a98c814c42ab6ba9f10a7eaf490ac217f119baa490a820a2a93586f2a48545a7410b0f0514e95b21389614bd7a2c32111174cdd527395845cac24cdaa9113a08bf9c9132268f88af495a265148993ea1a4847a649d2c23e8af52e8aa90ea9f74c86b689)))))))
(br 137
(br 134
(k 7 5 9 0x244e915a48ca487859ac5d3352622bd222be2f4ada48a7216af3145858a8c488ad2f50b5759cbc08559cee3e1673d97842acc4450a8927a5dcbe7e192448b159a9c70870d26ba9d878c913fada8c2c5ba46cadd467e9d13f4eaf64f05)
(br 126
(k 8 5 12 0x4449d15a0c35d528854ecfc1ee960bf50c763e4c5490d653dac55d4f2b9788b1fc4c54a44456cc5321967f50c74439152635d45cbc32d5a4753547c53cad4247caea1e4f4c9ce6e4bc1ed0a2b4b088523e61a59643da32449b6773f12f23e9799c9788f9eec2755081ee76852644ca455b358d8a3116a708b2863b3707b8f89ad165e17e45e3e4b1ee967323226a1bebe512666224a1dcbb1d077494989763a3dcd542854eacc5954a294aec445789d3ba449a8854c9372b3475291b1353ba74f610a9d296825148dd6419532bf97cc5124bc42a445951621498a64e7370fe958529fd321e459a6a7348c6c2ed3b9b89fb84ee5153788a3d5abd)
(k 8 5 11 0x12f44a644c8f6ad23edd06f4c8994795a0eaad6ec8407944a14dd12b3cc549aa455a26e4dc6d11b93a3d6a8925e17e694bd0add4caf45fa5e43c518aca166b2f8d885162a702b4f67f3a92f25f3507ba4a1c3d865ac66f1742a8423677428e72c4de8787517a285128510a3e9be5e9939acc4fd3a1ec8923c8d93f448710794791b4ace72f6ea644be3622a4ae8a43a251ea5093a96329d5e8b10a193e5e96a6452d161d32f3994a2f523290bd978a31129125e999a87f0fe7b0fe28cf73b0b151c54a09194487b2c4ca859fc6c4fc489b4ca1b4b129271928948914a5d35d8793513f3dad6778da756705)))
(br 135
(br 130
(k 8 5 12 0x14b25394598e524a8545859ba6762cc12d67253765612d59ba48ba3f3b0c2acc1c56677929210eeb36ecaec29d1d225eb30774eba446b76572910620ca75989d1327d2424ae82a513a58ace4a2649d22e9792f4caf5bb1b1762c50a244b10e53e85ece4e29d1621f4729c53b4d3d89d2c5ba2748b448b10f6214fa215ca9d5987b24a44ce41399dac566a71579a89ad450a2cc122450f6b12be9e779ca7636272dd24e1dc6d238b39289089c9dd627d6ea74214dd2251609172a74b159a9e570d)
(k 8 5 11 0x4ac8a8e90e946d854b370ad8a9cc48a741f4aeab42833d8da84f604ed0aa78ccbc428854a4ae4ad1f3d52b9411e26f15459253dab4117378ca265e2b48ca245684c935132b5faf42951d4589114f2f95842a1c3fba676284528e94ca2c4e65e9194891122451323a523293982650a0ca4543cf439853c650b2f8d8910f6a1142bf272e94eacc569162b4a18d839a1a45c99b5a2c2644c89942cdd7b1b4490d0b1162a125e9908558a9ce72b10e2843f8e558a44e60b148c344c90d29d635326e4354f2f42c6d6621ae92221c55a50a144bd2b5e81a656a70719590a9945ad5bb09))
(k 8 5 12 0x6b0f250b94bd15a5087b2f428cc2b332ca4448729672b509cc398a3146e550a7414372ab474899449292cd42730b18a9d228c3da4448ca69b0da5c242c62a264b5122b39493f49d3b03992cfae9166505279f93f9083ea427ba18bd2ce77254e93f113270a393cec1129d2c64e0ef4d22c29c53a769a8990d2e1b050e65188c93b529f44c8999789da14274f74b3cab412f339ee8219e624c47f24a4f51a85ca4dc36a249884c5ca8f9bcbd7a4842866b190ef0d090d0d3e13273123375ea245e846ab451c65ca13eaa95ab186c542c431a66ad0c61dcf62c47736a85ca1cb3d2de3b26b434f8ad13e8904c9cd12835ecc6122f45284ae2ab10fa53a953e0894f92152a0d7b190da2944cd664227f213889113e484da7d1213ea957b2503bd45225a9274e83b8773ea744f89f274fb3f3d8ada7490ab6bd44c360b1b)))))
(br 114
(br 127
(br 110
(br 69
(br 153
(k 7 5 12 0x5341c8a987436536108aaf55a52cc45c883a78ee20c13e3a88994989deee505154460ea308ba76024545491b019a88b93c9aa3414ce28ba7c45d3f092b24c438ce53f155e9174548ac244f91746cc42a5030d948812d4262715ea7c9b8719c8a0a049aa98e88f1e49c820a05394fad44f89f46ab622bf0a0c263e4c441c045287e9ad034127e2e1e44fa062a11e610b5a0a044c9de3b3d)
(k 8 5 11 0x93a0cb4949030d09e454aeadcdc9493d14d96a7271a891d23b4d1fb299891527498a5b4d22b39a0c7c5866e25a153615ccdd0f0b25a11f529f49892923ea340ae4ad7e85f8bf5488798c5482c343382ab01504ce8d5fc7e72184519f4ae8f25aafcafab6233b2c25865298856a2a52cc50122a94d867a4550704ba5c7c252818a8a5129389d63ab922252d074463e2963a7d518a0c5454c74969154748e91e62931464b42f53f09a88a9152812746122a75a084a57a9f88c7d7e1c5011464c8711fca38ac7e0b43))
(br 76
(k 8 5 11 0x4ce2f0147c12d22a0cfe999411021de82a31538eac4761467f1622a4b11da0c829053f946630431fd0614733319de3e0832bd3541283050e21687d2a51aa380c6c1623b83894c7c80a1c8891183ac5064dc509073ba1c4b60e2831f4de22b120e41c9e47d3f2f39c2c5062e2831b48e0a4f51b2aaa8c8e1223c216670b8889ca5e6108fa988fa5cf49f9532db3f48e835b8e877222a0c6c829394f55a7f09c9fe0e213530822e8e68bd2e7a838f911223610f244561328a0c767a8f22248c8d3fab66e2732311a5060a212bd23c84d067b1b42e026b)
(br 90
(k 7 5 11 0xe61e4ef0b0fe7b25280a740948f6971f3d93947c94c35119d8b1858771d44c63a791391c62eb150a0c27429441e3aa13d8beb64e49c8fb1b3f883a848893a5093c809014e9de1687023b0fadd0cf60a19cc745e94b31223018d92921a27888cdeb2872228391186cbe168f)
(br 62
(k 7 5 10 0x2051e4fa1280af414a20e7154a06a228d372720b684a1ea30750c744093e2054a4bc53e03394ec143ca160a399c1d4b112368f85d408851159da0e215398ea8d4241451cdc1ad2f1559cc150a1ac40c6d47075288b90b23d0f1517e8b841c2c6b4dd0f1d548406368fc153b41)
(k 8 5 14 0x13f162a10ad17f3b318b11526b3ba4c2fe225086b528a13c852a3a632632954a3c4168620ab3d0c294814e852c75433d09d5fa860f2832029d23aa19ed4c2941dc839ea84ff4f8d88709d4f63e7b0fd9e8a1cc4da9313e5093d2fd0a27ab123ebf17f0154a0e7610d4e9ac42a3aa11154750a414a9bc8a5266819e8a58fd069621c2d8f6a11fcb7a762733b16f8fd2cf69d298b0a0c2c6622c454d06969313135852c5a7b56a94a58f205ba7c6c79236a088d9cc7562a130c5c1e6165844f07940a0a855c89329a8f0a6cc50abd17e42cf25049ba2f293094d4a4e28d5687e9d4531233fa1c4289ba1d1a28c4394d97c1d373ac754309)))))
(br 128
(br 76
(k 7 5 10 0x1468d25a1ac18f2646d76859e9f42de872833d1054290520a6521ce6368f82ed1b9e82ed0b3d289f64606b4795b8f83faf48d94d85a3c87390690c2652168f5e8bd3eaee4221c912228f14d9091b8294d4151e7111aa0a848890ba091120b1f289f65b07)
(k 8 5 12 0x45486a1450e36738831ce9fc1cf610b230d220cf7151394f63707709f43e93b3887b20a8d0829c31b838831f4f6819cad43849da366220447e0a7d9187113d3ec8c3e8e21c57e45c8b4150b155ea7c41d6a235233e8504fb1bba847c6c4694d23446d0636505170713359e768d97d7e08f2e86b0ba872f9f44585f3e96a214cabd16a08a7397448ee2bd4d4ca819eaa410e38cb49c9154b5464e67a7d708429dc9991f41e82a30a69cc3997e3646c8fc5cf6bf46a849ca360e646c6d6a46c3ea143583593f1b9ece42986b5f94d1ac3ea831b9e97e4627a82c8c358fe504408eea320a45e82735a9053ec6c90c2c23541998bf4163e47c7390a2e0e1431f50a2142d51b70a0b39c29dc5091b2360fb1b51ce5c24849192342ce60b070429f6460d6854e6364d49fc8c506ef1b7087d40cf4f69d))
(br 152
(br 86
(k 8 5 11 0x358bb2fe227148424c969f129359295da3c234b93f8909fc5fa4e7650d3b11f9d893236da7110a9092249ae4f623449a42715dc5c4f87b48838a44176535ea3cf24d54223c27e2f1b0589c62e7b46c241c4f6242e1479092ec1469a7b46ad422b3b5fa422146d13b8aa42a59b9151152ecbc5e911a686d9b9e49a144456ca9d98c214f6214dae106d144d60c2473ca957217b212671112f10b655e93388c54296b513f2d7089f222855e9b4a490788849afc83a2f21709ece28b)
(k 8 5 13 0x4dc2ed399da0d0911a4548891b3383aa41c24d1c27145a749b8a94185493e835892909f479c51ab50915483ccfc429ac42a3d4a50c4888a915429e48ad048b1b0932f496274da17aa90dab1295073b8b81e49342ac61238425e8eaf60ea90511b57a47c28707348e2329ec6d70a7456c8fd2cd61e44e62a510da3c984a647c7f83a9516b911721422f6590d84da0933888dc5e2a6d9689dce487273174e84cceeb50a99ee3624d77178e81167a6d3f5c223c2da1c20e3ab50429b67a908b110a6d8ec5d4a20cbf0b6871fa2fc46d7e2fc7f41a6830c6c7f43c242671b2eeda17f35564a0ab32d8a828d0620e671b236bb8ec5d1aa1))
(br 134
(k 8 5 12 0x1170707197c54910f22734b4860a22a4b5fb4b709f41e5024e60a4cd1570a1440888d84e217f3b9c8791068123a419c6961ed230ee1ed4b9fa46714fad45ca9a085a8ccc56e67110bf998d60e13f38885a2c519c623075a899a2ce127228ce22b68742e2227c0d72f5193f337097cfaa91333a877948289f60a41c0bf395a84feb739829f5021172948838ad48285ccce9b4b15b5a88b828414fa713dce64241c47c90cbd3383a2c9093d9191f4852309e45a3e42cce0e7d70a741ed2229b0b15b3dcecad8713da362224c485261f48fa59ac47aec1c47a13ab98b9ec2891f21253e432f085388db3383a2dc2ad1265d93f888bb4567207ba5977512771111a41d3b39298bf2b4a5a7b150918f82b6a74b9787928cbb99c1e1248c27cf623ea383a0d6ab1)
(br 131
(br 92
(k 8 5 12 0x1dd2d1c34125afd0ad8ac8425a69075484ff1d8d852ce6163842957a565c3150a55e8499e5c3219987927218d0a8727ae122a9c91570c8428e363a93917452902591428543c74b389fa8c488a29da594f27e7f27ea527a9d8dc16827d0a528c34962839992125a6909d2c90b4103ba9906613f89d15f8ed0c498429f67212648d2e5b6116f8f83727e7713a1e62a1e4c3794987f8dad73d3dc5c1e440a8421e5e50ca1c5e7ab13d8b117a10b6558cf45193d2b563418dc244e94aa79157091f909092a31d14b70852902295c361a0c5413e97219794145c8ec7c5050f0b282274a58ed0e7223e5142452852ded59708a5a0c542b4a53ca8321999051449123aa9242ad07d8284f2867f30a965a8b)
(k 8 5 12 0x43c548fbf4588c72d1c245521a68b1969534cd077f0a6cce2a4cc9d90d6c484429f682486662691f14b2d1412c62e52c2c577178fc241ecda045709b562063a0c5d4b150fa2c4db21132588851b4ef1d41cf44856209a87528fd10e214c6a53843f4ea216831d3e92f04393c77a0a3421c9e10a7b3bac49183eccc3ecf636e184821e366314d8483c89e7d0f22ed626d8e9c53349052d062a2832f88915127212421c341509f438642b513a4445e93b213c9636d2f8b114396845c2e5f111170912d1b5320fa6d1773342526212991ed1721388a0c545288f52dc2117a5a4d620a5a0c549987fa0c86b65f9e9411c31f03d84c9e517438f9331c24cd06470903e9449ea968258c54294e14785d93338af43ea96e14988f1628594d38e153226442d32555c27145c8692ad))
(k 8 5 12 0x13b27c979215292d1e53f4f0995183ac55627703ba362a55cda4545365f093dafc14da7a964229b2384846d042fcfae18ad541b50614b36c25c22ee4645c50c426368336ac49a87d3ba062a4749da7c476731703ea7d178a917909e54b3d0bf428e64545f22e6b1178add435a122c62b3d22b213f9211554fc44a5a34223573c86b26a95161e4b522a091a6b8613490f23593a1dd1a242b5ad81232370c26925f2524a5214469a2362a713dab4484289dc518ef3308da1450afcad3187b454ef413e8aac8c7d0ad91a44518bf4f50247562a18489d0a69dede7b0a6bf52113d50c54f73b8b84ece4505021f4a2505531509a5050519eaa55506545610c235d2e7a4b45129e456427956a9516b9))))))
(br 131
(br 130
(br 92
(k 8 5 14 0x91b2d1b20248490d165e274b3242a59cc2c8f89d4b6d64fc9d8d89d8594b0a530cb457cac578e61cc3ba4e9649126529465d10b4993b3921ea5a162953f8d83fa9656857396723f4b0af2764f0b0af498c228d032b7485d0fe43c8342a948f9d24e480c9e161ecb38d84d23e8e9f487cf4e995a74df410c625f0b1fb2b0c34b4096225aaf489415e4279d44288527bf421c8e9fcfb1b03f8fd2f941229f52642cad460f62161642c859f4fe8752812cfe21c7f8da8c4e4a21dc4297c8a931610a34f858717491925ee17e9cc43865428af4fc9fa14ee0af9cd1d3f4bc3fd0c9e7b4ec5c9586ec54ea25e5f8ff152564acfe9793cfa1c2fd4284f696e125e506570f484388a19edc24aca3394e825e613ece48fa56e1085cbd1540ba54a8b)
(br 78
(k 8 5 12 0x525170d16a2656623e8b4888b1168fadba445d4148d02205fadd16a4851611f4f27223d4513291a0c9e16918bf09cd1e826f24e70ad423cca998dc0449d1b48e72749ba2028c919709341451f0d5a91b29ecb8b9212428c9d32f2021ecdd208e911abf23ce6405c2434e98ece516711ba4e4206c242a735b0512b681a293f4e50ba79c453e9319739274fc9913291097a4eddb0a05d2272e127a911037723ee714f23c8ba9e812462f9335d9cc2e020dd8ccbd1f2ce4892f4e51743119476722bb0193c2c375d32b0816ea3255493c061637657451ba8b8dd9593d8f80f67785c041bd02dd93d84809011fa816ec6e827d)
(k 7 5 11 0x24448a3c0a5a34a27d3888d8d86b09f9f6730140ad424c912d45ad15d2b108b7488706b27a8c8b3e887282dd8d91b42c6128253e374908bada9e48ba422cde46cc2dd47a948592b42dd2217276e88d24e24eb539911106a547ba41f49e9391d478e6dda288d22e214ca598429fc4f50a413e89147af42827d2727f80b763699)))
(br 116
(k 8 5 13 0x9d23c4ebf48b8b514252d1e5108b97a73179088b2e62a11a52d4315ac89d0834388123e6719056a3ca20feb98b8b321a0a944391a48a2e5aab22d32f14b3911a5ccce2ab110e4ad1615247d422c4a14694f5b458ae53a274b952ce62e0dd40aa41fd3a20d52458284fb27b89d48709d14f52ae67317a0c74406aa24f33a994fa287d0fa83516822432b0419943e906a10f2dda296f11fa9a0c47b7683278ea6424e82245622ec5dc8ca095d2be4f0b4c82661727061ad8a945ccc23552bf045d754a7d1525294157c5f16d48e82a53ed15020a35ad153f0bb5895a2a7515144590246a474d54cce1a4fc2b4dd4c9455ad4c264e22a50da9a2c6e8752665ebb0a90ee57a644cad682264a291741978a911a5054b6114a3ac66670b1322956a2ccad1f11)
(br 126
(k 8 5 13 0x8b4e57f012b410e9d8088548ae42744e88f30ab53214495a36990bd9887d22cbd92d2cf24943e9534fcff1b5194109950c9450cc4929728f898cfe36a38e90d21a8f17a276822b33113b413cab44894b516827d09e24a7b3ca8423d4a4ac929ed7ab997b9c2968f928a10a1929f6362648695992880d7e7a79092d2c95da672690a52849d2b224d4650c944e8a192ce6967b1014c8855084ccf495892afe36a1399014f53b418b8458fa56d314ad42bf0790f2a35c851cac32c9e47d67254c5434b8e9311494e9f40ae738690d17b25478990d29d21a10b6392a3cd6ad08f95847e13490754885347c94f6a109d496964965628c6521e13e976945ae65ee104e84ca851f25a085c87303ddbcee534793c14ba79f53324a8ece53a4b4dd52d650e3745c9499ca9492a72bd06ee44bd9282853325a2d065f0b)
(k 8 5 12 0x27b6b116b905acced69d27e4683f9aca0a0d321941150a4fd0ebf4ec6c4857a17635a644ea8e82e726649499cf6b622c4e91f6593d27a9da0ccc2849d16a54d3a50ce4f62f4509224cd333d27a9da0c6e2e2f42d57f392673d21e51a7a9d07d1be7a56d7b17f0f49cf6b9054d3c5497abfa6941122bf9ec6e46e10518b546ccc22d521ba3ead5475340845afd1f1114f99823d1aa109947a76721532ce729d03fc6c2bc8696a3d324eaf6430b))))
(br 128
(br 133
(k 8 5 12 0x2769d0bb1730509d37c6eae11f45ce44e60a85a39dc869412bd72272bd4163213a2434d39cd474a0a86c9c4c942bba7c8c908e95a83ea355222e90cd429e71a291e0ae8111b2887b15d033b24f413ec153a4cc4d5d28d10e16a46d166a77508fd21f2312305d39ad68288847ccc3989f418328ee7347c9e6ae9047a764e5166b054cb7454874cdd320f3212f48f89993c153a08da4f414ec1482845c853abd23e4144295239c3c82c7e3655c414f327127a0a670f07990c7d3a993b845a745053b4ec1632b3)
(k 8 5 11 0x9d07b8dcf44c89dd4d272129a4eafc5853213247ad5d22457f1113a8a891a74f61faa15fb841f5721275c9ed221667d2d54e11a4f5ba59c6d322448da4f4127690832d0c37465a1d866a48c24f5f2887d48c5e7a47d2727b3b46e827b4ec140f2a15c9052d53a1668b9982e65b0522b219d85c88188d6c5e88aa066b211722d42e676b3a1c163e19ca79ac1f6327b0bd40932265772109ca1a9d70835a757a4ccf646e7))
(br 126
(br 133
(k 8 5 12 0x13ab922ea11730d0ad4f9251163ea453a2b695d04399253cab414139cde524953ae94c843c9433ba41d31d07d39d04f29950acc5857214fa4cbd5a1725051f490fb05959354a4474fa14b0b3418eda4a74f09194ab414d0253d771f0459f5024dc3ea2d760faa1282819ccadd2a5079045985d23ca355a5b48729e998fa814e84ce52811841168f94d3c748f2ad10688c7c1f5761f54182881283053fcad4a08320a045687323c252e939ab66e0fb4f07d3fba52f95d041065f114c94f494791174950f2f282928610e692a2e7f9aba542dd)
(br 115
(k 8 5 11 0x9d12229dc30d1c24fe0a1464ee0a81529f49a898a3459a649d978234c32921b113cab44083ea153a14e9dc141de967b48ae4529c2424f62127b51a8459a322b45395b310a742c667614eb30a09f5675d17292a1a859584a566992c24192b0831ed5d3cced72a59e859a9c52cae0b0f0a1849052443f906264d629f268552c4f4569234b929ee7e146b91c2468bd2763da34f2ad11aa1989334c4262a75c9432b047d066e282999e85b3cab45193d4197613f055393d2844150a4167e7da0c654b1b)
(k 8 5 12 0x2cc828998ba945087b469333b1d2102a52660a3a44cc1676311c265888a64b308146850973173fa9656204a114e56a3432a6676790ad14f34a949920898a95c21d29e92b8ca950219647c445c81654aa78ba044c54ae13ca2c5c8a15fa7a82870afce914152c16561ed312ce7607b97a0add2cc8293253d3d4087b5ca94f22b450a94b3488e11c2b92844688f97a0add2cc5681a8fadd40898cec7f1317092b82a2d72464414fb2b47a96ba611425989bc45ba282e1988a728482a649890559a47023842365e2760add12215a911ba9988ace567324a274a58c9311ba0faa58c9370e67956cbc3762ebf888b915b5c9ec9fa2e3d87b50afc869253d94952856cec4594f2b98cbdc229f3b1672b1119d91195b760a85)))
(br 115
(k 7 5 10 0x11b488e29f0da539391c49da9d669d13e2153a2061604297d3f6d09d9c93ea78da944bd6606f38acd1629a1bc48cae1eb353842acd622960e28d9589f09d3b9ecfb3f5ac344e83ea763e8493f06f38a740f7418f8a397a121cd4e9159849d4ba0cf493a7e17b418d94185c6421ea71f443c9e6b3f87d27a9d2148589ec3d4e6b47cad4ab9)
(k 8 5 13 0x5753a9452a2cb30f23e87d282791028b52ae42065e1261f4f71793a744887b4567e455171f16611729116b30fa7b4e84eb7448ace4f0d22a2769d86848a94a8a74999ec8c4f65e24cb122e7b14f419389787ba0c9c2cc3e9ee831db78919cc3c87b3ba4c45cf69113a4bd1552a2d73430849225cac5262466e967294c9270fa58b7458a82b34e8b31f51507d4083ea062a8b25ea0a3d4b2b04eb768a8b8772c56a2ce7208d408faa51174e852a2d721414eb7493a94fb4f116651764d6462644a54193a75ba778f840a7420d172727d5050248a96320fa9d12f3e8b91f51ea513a598b923c3e91e8152d044e62e2752659ac421eb3398b393a46570b))))))
(br 116
(br 130
(br 134
(br 90
(k 6 5 9 0x24e751273a88717c7b3eac444d2b1134b27873a264ea31134491a0ae225073e93d46202713053a113590e27323e46a9e1e8b24e515230e2919de169f)
(k 8 5 12 0xa714e87a04444fab914e256773ea4eb110b45e0e10b3dc5cee22d4e4e4244dd85c5ca71174994f0f10b3d87b42e2e1f52677588a323a9f1468b60a3448d621225cd2c38d662e2342e471acd2d164ac27c3d8e359a5c7dce30491a7eb12be2e5825967f170fe978a79facc8f8a2b065e5667e8b8993f07d409632b0fe0dd469c5164f5033b12b29d1a1026f23a7f27a7b59873cacee0fb2f22f2b0608a738a351640cec9f3905988b3ece65e91827b59a6a442ce729ea042ce9eb1959ce1e2443da7c14e16374eeb106f43cf61ac359bce7a58dd958934bc4f90144ce616810b38093f27701166913a83dcfc49ce563251264ac49cecf28988e9513ccec8e91d545821734fa6ce6171712f59840acc8f9d88989a9e4e9d))
(br 89
(k 8 5 13 0x116a31271b53eb126495a1628e261be4e42c22e26a78a92724f2f22a2667e44e57070f293c2c42d1623b599f9030f94803d9cc5e168128c4462a792229c9118aa2d72a52269588b9ec819c88397f2f17f2b25e2176f0a4caede819c8b09fc1fe92524c2c96176fa5c5ce6116526963047f9594991c1c3fa5e29c58c94ad8db5d9fc4c0ea564de1fe576fa486f1163d9fd725855189c5e5a1fc791c43d845ae6773f1632b05d38871458a54481c5625049ed74ba7f10bae9dc22871a49ec658cb5391d1146f3ba047b390bf97858a272fa18a7918a0c2e2e2e47f22e52541acc2e5673879072b63dc4c918449be76282979be2644c48c96171721651c2f93910341229614fc2e2e21e12c734fc5d321c43b8e68137cae4e9d)
(k 8 5 12 0x2267297860d3e56376764ace70f0a56086f0b28094e899cd236127227b1f4e4e64f49ecac52a7a27b2325e8927aa53ece61e06b53865a9cf33d25e29683130af528af9cc2e4e4aca4cbc2247d85ce45265e9e83dc1e727313d9d8cb304acb76570f1269586ecae1727b7a04538731070e6b0c5526af29d1a0d61ae727f1961fe16875283751aa71821bc734885938860cb4ea9d060c2e964aca4cf61e42c6088742d030f9c846cbc1f6570b08742d029ab043e91b118aa9516b90a59d852d14899583bc949c8299f46e9de4b2711a52847a9445b768a14add4545ac9e53351275287d0fa47a9449d4a39b768a2945296b15948dd08152ce43064aa08a5306722d4afa28a537465ce6c3274ecae169f)))
(br 133
(br 126
(br 82
(k 7 5 10 0x8927a2a8b4941fc47c94b624aa4ce43ec55172b27224a6d5c91d45502116b9143159485c9032f27291116142b9a79fe6a06f204a33945440a7c5c9fe56b305250f150655c9fd42275224e53e13a9104be967d6093c419355cc55160f2830910f9bc5c9fc1bc67a99222e4ff3907f9488b9989f26f4f1732928335a586b274b0a2c458fe659c93c2c3372c27d4686b0867f5cc550317)
(k 8 5 12 0x2623053a9f09f508458a18bd24928a5cde2e5bc50d5e56734e8479dc41984a494228447895a3cdf5339a7454ce65091d2fc99c553530ab652750754d47d509295044f14294a1a45c1f682abcad29399d53a810c24893a1baa10b926b1d1f5431540856c543b95b35869313044e8569ce568691daa842542569cc8b8dd60a1b4b9a9d44dcbf23c896083ad2c7d50c553e8d20e2253a252dd4d502257311022b4e6dd08115a284409f656736e9d53e4a43a84d6628b3289f23b4521e48ca4e6ad0359d5251226539a756699))
(k 8 5 12 0x991134cd145f929a79d43a9320da99aa9672708baa55e0fea5952b9a78479bd291069993a948ba4e2ba4f094d54ea102734e899d3c2b652bb52a2c3288f1171721d4aa990b74888619487d528dd16b1108747972a505acbe9b2b5488b10e21c464df2945a95661654ce924bcad29696b98bc548ba6622a49ac5522e41fe2a2a4ea7d22b1711a5ca2d5a0b143a5265252939554a666754e84e6922343b9a6529d14d2b74588aa56b0d0929d517938c1116b39989d2b227d3388c356a26a8d2d447935468939d53540a849d0ca22d179a88ba673546aa48e8b58b88f0ea4c432d1553279aa65bb01))
(k 8 5 13 0x9da351f3f548449163ba361a035a3d1aa987ad45c8b32124cc868a1175b11e4983cc84a923516b98a897c8490a1c8992ba988b47a642ee424864741031d7d72a19299983f91b2b8bc554a264a512954d5a4ccbb5287f2649fa962e8b6e84ca3c5291f154bc39d4c8ac5c4c8378e2994551ea95a899ac4267455cab45d8224ea7d5481dc97a2e6675a2ad61b07129519322228f5494512945acc5985485cd3cea227234cd1642a58e854a9422d6a0ea8b1528f52d145aca62a2c4245630922c474ea1d5169d0ee4ea224ac8b94ad61a48c9dc9c07591c362211e0ee8986a366ab5808a129440cac22c994fe3a455299992d2e6562949d1024ea2c2955db087522aa5a4cec4e94b2b87acc568a724a7513a8194c35fae7)))
(br 115
(br 130
(br 134
(k 8 5 13 0x10b29c8594eb104aeb307928224fb0b042e9695a4567254faf42ce5e93896d652f8f9211672f27f1f49cd62cc4290f37c7e760279ed673b0892ce73278589cacc226735b958908b94781c4aa48a3cef0720283acc244f6093cfe426d588289ed3e1d49d96c289ec0e56285599f64a256851079ccb49790747d0b39897c1d3b42e734921642d13010fa1f4b316644e1e73488913854912147e770103ea06731344d748e8753b895944fa52c770fa90cbd6627c6f20e3b9cd232545881065a58714ae5a22e261175b08137cec36cae1eb30878e1959bd662144e6b2216770f12f9cc4d168953a741dce213a771163f89093d3a6d2964847125a5395a9e7e0f6234e61de9671051458710d685ce5027d0e2908778da8e0e1248b08b1ad75409f49092193913ac8751113a9dc48602813ea8c9091f2432b44c4e61e8145a9d12b5)
(br 94
(k 8 5 13 0xdf2740893c4eb29d09927502ff12b27e82104358279ae82a54ec6c5bc914e84ea4489a42a58d820e369f848ff20d13113529944493a71458b7cfc8d88990853e4e4915e44d6145ce502a510620d1e7f9214ae860a541d06369f3ec6447845b053a2430709f528a595a7e2644ccfe422bc57cfd231b3e93f030a0d290eea5a3e0e59a645991b47a7c37a42214429227783837a15669d38c94266261129f0c190a661627685c849d8895aa424ee7f2713909145cd6161166516a43d1f45a2410f27a2ce2154deb39ddbd3a042a26768b08316a7122a7d9da7ca193f11ec19da65ff0127242c3f98e564ac3f92d3dc967e11297acc959019ec1c42851958f61c567254e88513b250f24e9062151e06b3793c8109e613fd054ab9)
(br 89
(k 8 5 14 0x8105d9fa0ea311622cfa20e4f2920d67d909e429e6a40a1572a513b8f9590de45c7d4e1027d22c3e92d709bc37916a78993523e4b69290a568923e42c52ce71fa48e11d6569085853b8fcfc2156270cad21a09f4a58859d92f1ae2610a7323e879be56a75c92b27685c84899133ec9e322870744c85c7c282891ce6a273410912e8914cd765b0f217210de48533278092d43c47cb6912969dac43a91343d63610ea17cf6b90da13cee27277879c44588b1b523350949945ca3b073a87ba1a773f08fa2d0b1173bb0c849fa8221e734892110f399172d0ea524e2574a790b87d249f58a427db08912b30f94cae4a9d)
(k 7 5 11 0x1f407d7fa8e770112b30851ced065387d92a941132b3b94e224774ee0242d2b55c304e3594ee4a9d09d106ff9d841b06162348d853c6e32a514e47d169d4488329c4e5fe23e168d9f429e3629c8dd0cfa9d0ff9da164ec449830b4ec044e89d13a778dc964214b1b0948ea8f0da90a7582710a25389d2161e68aa53ec641c53a8da26569f))))
(br 126
(br 81
(k 6 5 10 0xae90199cee3e426368908ea741d64a5ccfe961721131122ea75b05cc754a4a67f4b1334554a10a650f64ea7e7e2149bc566b3b8facc8a94e449110eee15c84a63f4b1f494c948da9d3b0d)
(br 151
(k 7 5 11 0x22a44891444f2ad14e214a770a744fcc953883d3d3a81052a2ea61169d868368ff52a2c4c84f45837b850a8f11610a8acc51a13798a2cc2795690922a8fa2c4c66a3c9349988f2be125f4489da561ac83a7435a94de8f14b5689d4ee4a7b5caf437848c944ca2cce24a8b0b998a1a4c453c34f33b2a653cae1e274488752f53b250de27ae45ec9e8f9459985ea533392a2e0eb3)
(k 8 5 12 0x2940ee9d2e69f2541c4f86f1f04ec960f3f1591fe5f5284f8bf3108f97e62515688f4257213261153479444893ab992af446d5aa0892a37413e9272b24a496622b48ac7dfe24492a2ca713192925574a78face7642429d5b1513148a3f2594c34408a75c842ae42251564a2d5a4a4a74e894895c450a991322328145a944ae3e43e822648194a756629b151113ec7c4e84ec3c8a91f87ced4a47d299f93f09933c7c949295ca2b0f95acc9da22404ad8a8a742c34f33d)))
(br 128
(k 8 5 14 0x6f3a93b64c8453a273903eced2364c941113aa2427b3544cec85917135488389992c2c50ca99689d1f48aa2e4b3b09fc953a40cd44ee4e4589f2ee862168b1169983c76421131314e89a044eca364c9451a262bf1393c461ab524a8e92791892c1c4b53949eb7234e8a6c5441d6b0b1fe4d54d2170706540975128b047c8f1056b3b2470b3e8ff26a8acec54a1a23e6b0b44a7ca192342cd68e885c1ca190b35a2483c756a11f3b92a648395241d3523a9920e44ad525858a1a2459889458a1a256b35167259da76420419dd07858814d5411ff0745aa456e6a23e6b9989e87b838414493c08289358adc9d0d3d9dd6a214879356093dadce499c1d169d2161c49ba12895a921183378ea6626bd)
(br 134
(k 8 5 11 0x24497b844fac4a6923ad83a9c27735a744191256885c853ebd20e41c83909214e442e42894f890a2428ea24b5c24d2b610796d2cd6714e848cdc11b4b979c55a22470935130919b842cc51589ab6ba8b0ad5d84786b0915cd34ee4f848cdc13e5e7145ab6970903fd2d4628c51a0427ca2b19c8a32269d0533890b4ee729f9093744e2222a9f13b13569532633711a2355a42c46ab62b1308d28a2220f214e95b4f9e51e0db13235110204828b89aa444ea253445af6429d11a0a6ceca68b9b95f89a8d12b5)
(k 8 5 12 0x830ad8aac49a8a514b3f8e889ab447889cf43a9751211b1356a2c8988d98846d033d5084c5171356ad44588998811a249d8fa58a0d4a0e28b56cfe2aa9050836a0c9d86741a251623c8327644d1f8ca2c42e3242d069f3ec554a117371398ac4c4ccc423c8fa7e2aa15ac845d852aed134588913544a7c1e4911225fa293d24446cc66aad84890aa420d1e13b9ea2d4a277214f9f447921232464b516b339ec4d1623c41cfc134c21349da0c97a6b139ea2d4a22c83041cf516794fa2489a7e293090a9899131c60e4d65e8b98ab62abd)))))
(br 127
(br 134
(k 8 5 12 0x7d22c2ed1e5349085ccbd3d09f4b99c1c2b7334b65e8945820cf2454fb3b25a60848552752b641c54418e28544a2d3ebd2ca10ab90f60f74b3990a897e8278fd4fd2ca90ee850857ec5c077b2c1cea27c7742cccfa19489a5a4b62e7325e548738b8a999cd47e82e8ca8954c7c8b90544e1e1f43e996668545a74274a9152bb3a891c3d0a2147727e66089a14f6770f69110a931629f8b88f12f44aec659dc42a669f8492120f172aaa6a5a4fc7c5dab641e122a4299c496214969d5732f2baa592f2e843e9ab95fcec2e907556424bc771146d25e26b2f9fa0e75215733309dcfe6610b3f0854d55599a265e2755d3dc4d16ad)
(br 94
(k 8 5 14 0x60a743884ec64cb45122458da4064627d8275047c05524ead421e66116ad09f8b91399a26621221ac9e8ae4f3ece45a8524fe4f4591708bd4c9e8b35d2c22c3590f3710e83a991321e5ebb8ca945284fa0c4ec4d161168511b45ea614b32a2e5ea55c8b92128f08f25e8b8388b98afc8b898aaa96cbd171356bf4848b55f82951283266b99091927f33202b5426ca11ead262808b508544a2e329d34884a24b90bb5aa3c47d1926713449332128cd244fe671356896c4c96c44aec65728b9788b2b6890fd4291b10142a2d12bf4fcd4459331171aae4809f6ca12d45a628909ecb516b9978b91727d09ac4d1627b193e81ae7f3323caa83e9e5195bcae4fd4b3595529735a7896cf48fd56668b5ccbd4a1fc20e6620e360da7120d173111620c85242b53893b4fcfb192b61c6768dc053f15)
(br 84
(k 7 5 11 0x45cc421e7f01043cfc4f84bd1e5d26e4f9b66a4b49f9fcf5421743bcfc40cf44f82b93e5f9f9f6024cc9f09aa2d17359213ed048889f4fe5b311122968727a4b67e8b25a909f65e4f445c9245e7a7da0ae54b15)
(k 8 5 13 0x1f4990e247c5c8b932e771982a748c91f13b30c660a04ce7b4d33a24465726d22644e321967a4ed33504a5c640bb5fa0cf63e7d8aa943da26ad20e22a7d203332656a232429438f88cc8485b287d2e483a2683050e626a4f0ca855cbf53a13d8fbf44f62a7ed0444dfa41e2a8f896c4c5cc7cfa20e4728641d971523e2ed3547e7afd449ed4a2231320ea08a0ccd7e1776526a4d67a41e674189bf55a07952cf47e93a691421f4a15a88da26fd54d4a4f42867afd4e9ed03172221393fcee322fdfa4650182939079226e2a51433693d2254b311373ec062a05f419fa4548ac660aa511982a749e856ec240cf40926d8ccb56a7ea848aa7a4153b0111b7eab66a0a67d22a22b193ea94a6a2a4e91f9691f23f2d277153ead4999315fab6429f))))
(br 137
(k 8 5 13 0x4fc13e7f4110e3054e4bc9ccfc3593f9c84f39c1444a153a4fd2f52ae45081428765cfca59b8509ec50c1c9fa5ea55ca049c92b9787f4bd0247c4fe7697c56361167f0b0a2e773f116454fe22e195167f9f9178f9ec9bcbd7229497a445292337569652ae9b9178f91b9788920b611173d9fd1fa59cc8b91d8fa5f394eacc92ac24fd1b64a6e4dc2cce64bcf71b48899c6c45a3c122b38d88f9bab445a5a4fc929e67612d9dc949fc5cf64b65eb95284d6834b0659c89aa250b0110e2964f215161447927f2d8bae53abd1122247b1172f5181cd928f1113982b9ee7e915689fcec53c5c52e6a52e2e73012c5145cd51298a153b0d)
(k 8 5 13 0x4ec044e853cbd732b0a55265e80a048b895d75310f68b5f844a742aab95693a8b97c348baa64cd1245d334e89d08b27656b9045cc54a2153a892b65e5747b10d45cc43d84545a257ebd141568a52465209382a8c2791f3d93397a95725f43990b4109f051b53a0f6b92841ed424e450a16029d0a9d7e7a2932f46cf6a5408929fc8fa367b13f929258dc1492ca428428c91a5d26374124a21ca32668b5ccbc45932244730e6949d44c82a9ed23255fab425e1bcfb498e84760a7d206721058dd043785cc14ff1739a756624a8eae40f7175c91b098c75734b4ea1c8b91294837a15294792948afc959162444288ba9a3d5a5b494a62651174eda5732f5e8519594ed2c929a42b6962767a7b0ad5fa7a99ca41934b149aaa455a1027951852e8a730b9379021346517516854ecbe1b07)))))))))
(br 93
(br 130
(br 114
(br 80
(br 127
(k 7 5 13 0x18d1723e41dcea32828086345c31cb49da2efd83a0c96842bb4be1b4ed0f67d2f64d1da2144c9b4fb498383ca65820b28527e60a9c4c8751ec839cd1a16d0a026cc673a0c1c17e9631b3cfb490fa4e48d3f88d60cdd4633c369073e867c263a5f49cac2d49922e4ca369a52c95c240749b1f612e98e9012561153641d265a2f26d0fa266569fad458c5c4fd068b86d4ccb67b23)
(br 141
(k 7 5 11 0x12f0ef1947c9ba3f43133231193ba3e8314629e324aca3978833741ba853e84688d39d26125a9dc16b6339cae3e09b6ec244cbb45a9378c8776ea8c839fb9c3767250c6ea2f41418834788bc8c18d46ed678770e69ea141ce825ae56990f695ad63e45c534e7a09da11f17a1a0c3b8be264b53b69a1f51790a8e7f07)
(k 8 5 14 0x1211ba4263232e561ba8cd2d2652e862331741c2c6e8c6304dd39857a0c2699645dba134934788f9343e91f26d249791fb1b2c23ee73eb74e72b132748b52b8af2641dd6ae939c8e0e2d48bce4424b53b91910757ceca5d0e2e8325e931ba425d323139a594b49850e0e8cc5d068f083c668e95883a1883a4e41e2e959646e9dd1e52c3a89597d233ea04405233e9dd5e0ef0124e1173eb769691c1c769ba91cae5e286831966e88392b6ed8e2e810fa469de3e7385d141d28c88f55e2a8bd0c5a8ca93c8e1737)))
(br 76
(k 7 5 10 0x1070710723246c11f48688f46923137478aace441c1e364f48ba0e46555e810a7f41c6c4fe36235ff2313f839237f848cde6740a94fb0114a4047d162839188f16b491065a90d93c8e0e1028305fa5847c9d070714597c8e16e9)
(k 8 5 14 0x143404dd20c41a9c518dd0e643439c04ca2bdba8b4da344061610185a0d0210b39a2c859ce237418098423741236dd30a14a18652c6185067385880907391bae7080934e620c49ce6dd3ec2e823a4959cedd84a05364fc8fb74ff1299f88d8dd0d4ebd2860ee7d07d80a3420e1a4bc83c051910183a1cfa81518ff0e97fc8c1f622808e906a7d30c1d36b522e2352648c6d3b53620c5193983bb4ca21223c6f2121de16834d9d5d213739c2c47c5dbab126e91833d1737418a30a2832464195c919842d67e9188385c04519068b83e99f4329caedd8d8af1bb2b1d32305f48e031b1ba28ce137636e70b545936918671f4b506f9b95e5aa2c4e60233dbb1741c2d02116385028327a235064da2f230b191ba5fea5)))
(br 124
(k 8 5 14 0x23426642f50931b58b2b24a5ce4e234bd286a124ab16ec2c2c449e82a16ec4c0a56e9213d53215f6307350b762f2b11a6e95e4cc8e0e2848488bc054245a344ad125884bec64be1273095a43638b87e9fc8584a05422472f52b76162a32f12f8ba845088f27e8127ea58bc9c16195a14979dd430989d14264a74958a2049caf4b116229d253c8fd43c92c8d02a50498c709256494de812a844cde49646815284ae1255087cae12fd085a265d09395bf61277468a5c2c91a9cdaa16e92b12d125509b533231ba4251a295162852536c2deb2908f4187aa0c4097a892455e518e728d0b14648c4e4a5386d2268d0a886faec4dc2c52f532304bd9689ec5c474bd122c15392b1cc871824fd0a36bd5332313253c4e1f0d)
(br 94
(br 115
(k 8 5 11 0x3b444cd6362568dabc246371fa4a021121be5f1b6ea6c80a6409932d067e375071de42102a51358cb04294ae0ce6557cfe6e2249bc245285d1cd5f411bb3520e3bc86c6294328e6af1dc41d3251c21c1d5e294998fd8e168311241894c1d32294ee26c5a94e630a76e9cc4cca6561ec208caa716a125129b0fa44840a25369911f53830c8487a6dba7315e375da43cee3741fabece14a57cdc4d89b264c3219fa0e3743)
(k 8 5 13 0xa1c3c45e871b10646e0f0b2524fe37131155394a45c9b48c6453932087057dce730b41c1d230d27a95841c6d3628a43c674d91b318a091e267d1e54add0dd318dd498937f88690d4db75438788321a424849454de827995a244fd021033f8c87910d9793545d6c2066e204ada131143cfd12a706f4087fcfc77878810ef0f45845a034114e45a0445a3aff44a9421b2f9690d959454bca0c75162570f49d4a25296984a5cae0e1f488a6e8f25eb5096a4f454de828ea0e7e9989845c1c426568910f21d122972f49d0f1093b88795d168340a6c22d1222d0620e520ce7d0676788387a2d02a522622d062572783a66164fcb510d878ff42c43602895a84bdba81106ff84a6c7f840c343e902ff4d93f23b0f041c75379fbfd12a71134251221ea73c92743cde49e3a43c84d9d2b85a6646e9))
(k 8 5 14 0xb516a7d2861125298676093a594141d1e0e14a837fbd40f71b42c8ca168352bb42658a4dc775289929616237372d480a644c8773b54a1de1683b189949b9c5284cad4a57f84188c9965e0911e5066585a95da2649ba362458225b0b52823c8385da441a353363048a358a42c23457c2d071b528730e6104fe8310f85a3d33437a88ca7a7d242c514a29542fd40c5c9789990826e1eb17493f18a2253285a4c1123ecfd6aa3739170a38bb14379131270f3e9ce24c1270fa4c8e2e27f074ac8790f9fa4c10f6ea4cf226c428faa38d893a44534f29385dcc4989321e879fc4ddab10511f48087d58ba6461f4ed246e90f676c4c448f6e751ad4ee41c60a0e7396a76c6c768c108d60abccf4d88f25a41d1b1f4cc2c3758a4ca4c76844885a2532b574c4d170d))))
(br 115
(br 134
(br 145
(br 76
(k 8 5 13 0xfebd07f5ead45e96b0f16a0a27923b0f146b54093113d2d471449cc3c843cf32b3987f2a33f35a9c538713383394446c2438cb4d69b2423c8657492185a0d7a1f52f17c4d92671027d3e43572425684dd44e297cfdcaff11d49862cbe4e19545968af25f2708932cb45e11196c945152797af40f29397b14e2f90b5388bd7494f978852a6c51368ead4e59085aa248d16b3d0b52134d978b59ed4e1e2f45ead43a69e0c537d265f53938a786b1372f4292f92af4b093653e42c5081449464dad67f01)
(k 7 5 12 0x43c1ec935687319c835ebfc708af0ee9b5ec046292d5683c8bd96be536137013ec940492165f0108580a049a9013752140ba53626d622147d077589d2931251c60e1c43cc95f29b56c244052212270cbd5a25e8d3e47cab5521e48da571d20c21502225d29b2357aa703cc757a468ff20e8d0ee4bd3b3fd02895183bc3c468389f57aff037cbce95ec0536b5))
(br 149
(k 7 5 11 0x26e893752516a3889953bfc1624bd230f76a4af914e5352d14f0f3f51208154bf5ba3b5251c2a70b16e862c3d4e4524a2be5e1da8d589c5f273112548ff11a94a4476cc55a04956995322a6420ed4466ead749250a59c5f2993c8990dd87bb43b9073193243c87d555392ab421e1e67eed3b9f56293)
(k 8 5 13 0x77cf51d0b19ac24909524fc48891a6cd4728dd77ced62ed1222d49116b314d8bd0fab16e8328f2b516a4da9d1209944d34791112654e29c9984cbce60bd4c8f34d07d6eac50611144a643bcdd84cbdfa09158a0c418650f2a75acc42f4399e41f4f2b14d952dd76d4c13273222fd538dd0ff07768dd11a4fc2467eef418839dc235baef3ebb5621fc3a8754750a8a961204888778e9d44b4c632a6512ef5aa8c4c96224ee94842d5322f4f3314488fa2c938e977a6dba2a4839de9903abb55241d32e91363bac4908bd26419522b198858bbc3b562a96ed4d0615eb11d290a2c2a4eaed0fe77a64266421db255888b1d2994487f6ed4d270b)))
(br 127
(br 94
(br 65
(k 8 5 11 0x13320246e328d2664cd12a50898484498e3a536361f280d464699042c66361cd121f4895287cb15327913953936263514c8329128b25a991ca4c9e61626a8904d9453f5289ca9662ed8d81ba24a910115d16a518a09fb960f01314c214a62cb6629999c84242ed9da6e26c9b931a2a64c21099aa248ca42a5a992d23287a7ea713f4d93f4cc2646112a709fc1c9197ca99968a9923a48d1f1fa89a991d2ab219ea9666e9)
(k 8 5 13 0x13d4588b748a73cc3c14f317689aa26131b0efa69521e6362241c4fe991128ca9e560fa3a5129926a26a8998a6c7e9354f61260844a64265de9b1123890990a9e631b0c53f8a70a92665ae909974bf512232a7608c57ccaea673212328e93c860a04c63e49c8db1d27f15469214b47ccf4748be792424852d60921989945a8f28939819432c7e02a50ca5a9520e98fc054a121329019aa940c35532838c851d5aa649e890e2358289152466e4d25e7129ab414d3ccc55a196024850924335748814849093596ba48d12b989946ea745ccc52a122d456c24628289ad12734c86514d9e9e48eba40f2b531a567318a1f4f20fa2032132c743fcb4d60fa7912ba2cb4979f2c539a648d5393f10242a9c9093f7c93f80a6425f019fc2429d099a8328995ac042d4c6a7968650a790a02144e72d3e84666b0940ba53723))
(br 114
(br 86
(k 5 5 9 0x1fb1b11a262790993c833c7c88c1e5e6345ccc1fc999b562930e28a81fe3f494c61323)
(br 80
(k 8 5 12 0x63046cc4a63bd071527b1d20e214993867a3b446b044ec469c309b99067bb0c6c7c899a6831c1d318e8e13e67b2322a454fa41c2162b3176897cfd335e48594b9587d18a3694b3ea6647490753687531cc63a0a53862b3f09e1b4839f4c71b049cce3b2b11d628997cc8e7a7912346e1257c13e76ed8aac44189e24c83998a726483d3c7ccce7a18a85a577316a4dcb394a36d2449cf5332313d418c11b4a349cce3a26c2969a14f1b9ecac24e6656418d076152e373176829a644f63a455da6323a474ed31a8c475828385326e733f93cfb21)
(k 7 5 13 0x1321f54a0654294d0a5a6c853d45974295168d13d117212054a83088aa488a660e0c6a36095306b51cbd210858acf54a7d998a50a9708e152860d7483cb53d4c9f419d4a9b91c0441848d6a794d840a931d1f241c83a063b3d0639996f3e4e64748e9e5272f0e641e7a41c9326f238e88da4699c743f93d474f27d2561c60e5263a46d079e974c627c8532c5)))
(br 124
(k 8 5 12 0x131077a04a9a0d46a111628d42851261c4e641d0612198a0e8342bb4405165182863f3d1db214188083c8fd44a2e7b1570a944291d3f50226479485064843990ac108d1ce7a0c71d979e54ec510a20e710dab1498b09c45388d389ac5384f389e516ad097cb45088180c853214e295331d568215c2a7266909079e907061328f31d40a658b2304594b2f7e849bf4528ce0c6853cbb5420a745ccc24471458f2ed24614288cf6671d5684ceb2a720e24e3a23a937e8fd21e29e673d14e4ce3b2131a658b2b)
(br 84
(k 8 5 11 0x22c46c46c7667519f42668b8a89305f499326574ab45187487d1d28939c4656101919fc486668b0a148c76a38a9011162648094f3d91c8418d12226621333380a8e3ab5095a4d1224d4213345850c752675295d21de6714e2243e9126777c6d46fd20e41d1a24d079e91556850c7452c85d224c2c4e6122a114a7d51c6c52cae32ed033a8cfa09fc8e029909fa664699ba63a0ceef1124544ca95df1b11d99ba5fa41ca9a7e1df3b58c6490a6e4750799ba5da83)
(br 119
(k 8 5 13 0x991da9b22a02cd8e433b7689962a0c8aa4c14e3f583633988cbf44458a1631976cfd272b18a1da794d8b518a76a9c264629da7953d8ce63b444512c51c2384fa1e4991fa8b448a711240a658b3d0a5131329b5dab14181ec832c87b42a84708fd8c932a50f6ed031a667a23a8916662b551c6c28c165468d5087d24242a2a4d43397c7ea0cdaa17688913d4088f89ea062a4b63a5344a8c425d28e88d0e93695d4e8b5a89e8fd4490299040c75329313d4084c9027360890a531536a9d8a474a6a341ba9a7484d67b1526b1d3f512243014fcfa8b08e9fa81299154b4fa1028935a8c5893125b1f2031d26a4069a2055d4d5c3159e84d67b1d748ed23ae9276164af4d102a390a0d4a29448c544f62b3f0fd475122462a630e98e8b18aa4d5b33)
(k 6 5 8 0x8e86d3b536256709db530da95ccd4eb5222a98ed8d9153844d62a8ec044b6024466e4f51d40a0e66a5))))))
(br 141
(br 126
(k 8 5 12 0xa6a94a08893169a9911a1834d049a69454a2122050b414cccc4093623e70a0d4a54c52d8aef2531f4cb942257a112515e5321dabd18a77a64e629444a643167a144bd44d366622c3748a1dc265ca265df3d0a798899284afa0caec6731120a79ad352d26b419e90927b498fcccbb2f2624c65e29e3e46492c1c496cf37099328a726aa1318949f4ef1f098a328d27cbdca224889327d2346e87544aa41d48d1dc5da684f9ba846e8a1083309413e8c1229d49ea66c614244a666e8128210763b8a5224ac1225314c995dea3)
(k 8 5 14 0x12d4cb044cd42a57282228941a94a124a9b6ec84142e5142dd41ac407ba49d4708acb862a7d0f68d5083e83ea6d43151322667a2353323a474ee40a8e2a895a87909b97c6429c35cc65e2d44dc567a895e8890ea46a8c3c9121dc4768247502895189094498a3a632628e9d536b508da688d2429b94a844bd122252f0a24bc8a734daf5ba13222d6a588a196285224926356c2472892a629b779193942324c99506ef5887727217a2f4ee8392a9454942286779cd36dd137319089b0fa0a390a6d6a374908b33122a1d4164e685a6c644fc39cbe9a4be6225331a19dd4216a22c926356bbc5183d98d5a2b63209b31ab49793320c419ee9aa198b944d9221ed5a2144f6427912f39a6dbabd8493d13b8c818c8aca5ba7f51aa4948a99fcac4954610b41d9e864cc0f671469253fa8c28e76b28be839fb960eed))
(br 148
(k 8 5 13 0x2c5de3bc98d35fa1ba58cc5f30f1462128b3a57a2c45a4b12bd27257ca43071212c6661db3527ac5163330b1569356e8ad0ba9962a4e1e43ca690f4c860cdd49c3cbb2f03a9f4499dc37527375088acdd5a2657ae97e890a4c768dd548edb9c3c2d454bb62a16add05aa6ca13e5bb4190d8c4586eac4af4986e8f938ac61f3383cac879322f450e0e2f612dd11553890c1d32c50c583925136213254cac4e2ad7cc8c2656a2bc995e88108341cca997e931136dd45425a9962909204a96ec848a883998ee40822e66dd0a79de6715568dd2657ae90da126ad7289b0e5308fa936e8498933b87521872a4cbadd40ac5df0b)
(br 64
(br 169
(k 8 5 12 0xe9374729452c5bb1917a998991d2bd608bd277336ec944dd82505ba0a174b76170912f12f3a537354f57a2a5124fd2124288a16e5029cbdca8d0e591cf48f8419cb379193342d2574827c2d3f1369e899aa66b2390af54a25e88a1f5f23e90a5e11690ba6173b0ca5293627aa508b8fcd5d243c39a8646c8c87a129b97af5bb01046a8612133238082367b11266709212836d9ec3d8a284a90d68894445a421626388cadbaf90a320e3e47e6e0bb2f0a526d7a87ba65620cdd10660af616fd)
(k 8 5 14 0x314a90ef3a4a39da944bc45ba4c64bdcadd8089e9ba3bd462f450cd5d3637ec7c5a845cedba1331125f4123efd7287ec95f21fa8cba57b07142529330a1b49d36314a5ec65fa49490c7458e5efd11d4857a485331368b6eba60f2b09b5e8e512b83b144f52562a12e17cc8c2663a6e86e8ef215e8dd11d529bb218088337447d06bd7e9414448adc51d0a560883107336ecec74af5df0b132508dd22682454374eab122a24dba132835eba6161d2396223bc52ba63b1f1c220e3a4fc908a1a8e7f1d5a82873f8e98dba2344da76dd14a2849ca962b3d729352bc2ea3b2f25e4f032a664211299212a797d9cac89b9289b26b094e64229432a4a9974cfd7b231ba26445a4ea55ec2e02044a8dde88c7c35852da49ac55d32b2666e8835ec2dfb37))
(br 155
(k 8 5 13 0x1420fa44a642ca856fa088ea24c53952112574af602146ef445fb1f099358549d4bd15250c55d32b0895a88d07d50936e127a4da65ca2bcabcbc9a9254cba4a7af616b1d4c937215ec8c5e82993725455de1153aa845aa642448376845bb4ea1f532a915e1f4894caf5d21f4e558c2c284e58f86eba48ca7b159584c9d31f0a3132295d2a92f63f1d1c220e3a3844867f1d5a8636e89b23497a65ca26d1d4bc4fd32e926a2bd3613226e873f1362a532af8ec857b23808e52628abbc418ea132af95925455de20c41a668b133458ef41a657ae90e54651577ac61665)
(k 8 5 13 0x5e94611a7750851a346eaa44c88d264dd97b96021428d08d50932e508b8a8a36eaa4265d2bd7ec7c5b6221db2518a314e3114c92525e8ba68c518a2469b257cc1c4d858a8458a35ca21491235522d446476c85baa91ba80b94143317691aef2889b08cc5507a4aa490962e513624c9b1252634376a86422a445ad5d2ef3a8c53b476aa4808b14860ee54c89909992c844d932e95ec2c133070dd84a4a37462a660f2f17a316234f7cc8c2f5d2394548dd5054217a9b1263ca85d2ef76891af43ca84538a75083ca9e46c57c826250da6c72f0ed5088b375525eba5fa394458a93a9332f0dda088d2641f5325f97abe0f2b)))))))
(br 110
(br 124
(br 137
(br 82
(k 7 5 10 0x2a7573f432dfb2522c3bc90a4e7b3787ea2506486464944388721516fd27a57d165852320e7f21a9c5c22e660f28b9083baba4be676321e87216878c20ad8fa1ecb516428b329174cc4908b85c950329)
(br 80
(k 7 5 10 0x1333b50aa90c277107858778feed2c66f42c5c768778490710b21a283ca14859559e4950b4f442823682a983d14989252a85d42d862e8f2820de7a27b21a28de17487a14429bc41953214df2567891a141ed0a4519ea594c1cd0a7e8550aa3ca164a6f1fa3f50995892c867b530791750a49c550ba8592d862e812c620484ab49a89306f40d8e66496130b2a88d22e23e666d125b1a058b29)
(k 8 5 13 0x1167111f172243886d1167344af458cca3bd4b92843ceeed43852e66654962eb11334692962a8c379250da614984a66a5122e85459172521bd29a2837c5d0a8b3891721c439174286f2bc42e62ef46877c5c1be2e8d40d14205261c57a43c344e52517a712a91f5442726fb1a2ccb29418a0cd47795e4bd262bd232028d8b8ef45901099d7e2e8b3784062e550aa6540d1410abd9989cd2e2f0d448bd0de8386f0de1be173346871087d8686ed087b0a73419a86f9295421ce22f487a1cde45a1442dde1568224a15ce2619f869459951ea921e49c92d2e1607992994554a285908650aa2126937c444ce6a45cf2b1b0850dda0e25599cd43888f037994e28b99c9652ad)))
(br 133
(br 88
(k 7 5 9 0x868a529ae590d2d0f1499488fa9cb48391a26e1a24293d452d47bb42950653c73286a2b96961029b11723ee5a9a0e4e26c4dc3441883a1a3e5b252625161a4bc369865225743408a2b94a514b57129528412c292ca536654192f21f2b117185de87a0426b61494c21df458b9952606f98d44e52ae05d2a8e6793bab49292925b4ba29070de94c94aa45d25989951f33)
(k 8 5 13 0x12310273213292948788bd15124955a45c62a4b2950a4c28689a2826725b0a03457284298a2164b0950892a855a8f17a25a65081224ca8b5492511ee55090f4cc4cd1729528e523c9192906f32a3e5a133969950f0e66f45aa4214e607762d1420d9f2584847c965aa1116a52ec842892f948830429dcba730774b4ba8f02aa0d0f8b9290db2133ca649439a148bcbcde815081bd169b131297250a6449ce6622e395174b25a98c3e868f568569251bd36495214192d4944184d91c83a1c851729529e4419094490d2128d2257a20e21e93a5a2c1bca28f5688b224494db532e68788f2da4c92c8c9188f2d88923e5a22e6d87d0c2ae6fa7a3e4b61e83548830de0ce6f41a054a87))
(br 135
(k 8 5 13 0x1423c8a7628b17ac5c27321458b186845c5d0940884a044f69a7926a45e9a1da71ac838b16132f18a212a1315032126a7a936b139852cbc84c842962e8498c484a9428a7629ce8610940d4c76850b16132f08926d8a45d427922eb149cac476422892f848a92b280a95094389fa949fd662e4bc5ea6c4c51b17098af446a1e5ea78693f4e49ca42a71430994c8c52a1218b1711da6d4d1e2b418d02a126228498a2e96c50bd24d0a23ca1629c4f24a46283cd66a70118a8ec365e2564991e1bd0233e3b352956333)
(br 119
(k 7 5 12 0x588a7978bd84c3460d622c5420e2a95e84b65ea90aa50d26b1328989cc33a424986722c33a0cd6a92b439a4229c3ba3c813ca850a1021033dafa9c3b9634847940a858a0fd14cde243613f5068152c5c4bd7a29c97aa497a862e52c58ccc1c438a2d5a1467ea5e7346c26520a1a594b0b1afc76671714628ca5c5c398df5342c25032b)
(k 8 5 12 0x8b9175794b9789322f2f33c09384a859e1fd4307950a4e2e5b40840a84a314539909518c515b2149dcc0b13f88f6339884a35475f948578bd3c9634b0c62c64a76a8e1b2b125444a2c5d1e12540a85464346333c13ce62846b51a34868c590a4c93a2210a568855ec26428fb982c59e5ec94678935ec8490897a82a184c5c14258b3cbd92846949978af49a3c5065e4b552589ce2f451465488d5e845aa502195630da5851aa4b1242a5061479461c5624a54a6522e51867a8d422432952d04948cf2b89faa51ebd41ccc72872aa4e6578af869172f44697b0d10d4497a45c90ca542378483fac444b148d212426be212898ba042a94524aa93294a42490c5ebe998b114b6793ca4c323)))))
(br 118
(br 134
(k 8 5 13 0x21c909194ace6a721e438779078ea5e775192b1de730eea311b778276678dbbd078e9073be5e1d4830399451e1de8b3acce169b3cad449a16226932268f24e24e2643c2ca224d0b06f47cbc08f97cfe525db08cf2d451cbc93a3608742d452620c429bcef45c2e42a914610f3ca4e5645c3ed366621c8a933a8a4e161c48d90f15133478dab523620cfa4991b46c2d521dc6d07747846d2531995367922a1073b21e634d8af11345d5e6d151929178a9e5267d09c9b4ca2261e4fa938ba35deb1)
(br 133
(br 84
(k 7 5 10 0x1d28325a2d85b42a4c297218ba2c1f5624bd0e8d08d22e8210e71a888b3e91750cdc2c48ba1c45d0f45c84e61cc1de1e8741c6c589274543887121e4b512a87126f330e2e94591910616b199aa2eb18d83ed042ec4c3095138a1c8ca2e174fab19682d0ba44d195acb43787743cba8b11d1bce641c6e428f)
(k 8 5 13 0x2868dc3c8791e2268ba3c073174f34347c3e42ad1064861ea52627493622ae90fa4ecdab149844521a69e4b9845ba66e1e4774dab49092f297218b84190b172c86d26e6ea139822e421455a1b48d07790a6d42730ea5289b22e7750845ceea51364cceea19087a8413ba844d99562838d8398431b4ea79037a2cc22ae4ee1e22e6e6174899c842363543e428b028d164288964f2ad242506127a86f2a699c3cee3d4218939da6cdaa112521e4969a773c83ba856ab147bbc25f152e7213882fccc8521e999c66e1279b90f90a22794781c51ee910647a1d3643c8726c121878ca7941c6d4abd))
(br 131
(k 7 5 11 0x47c4499a5610eb50b143d84418e2a6ccc1628399c5d1e4cc97cfc498939f91345887a3438a2ce72b948a30be4a447a1d6a8325299dac588839988ea3e262345050a505065f51cec518730e6a34691345cac115468b547a0d6294c5e36a909b12679888ad26ce24ac713291113397936714789b0878991395d0636bd)
(k 8 5 13 0x52a2c96921459cc2a56293038a0d522867a20c20e760fa8f236a2a95894f0b1a8a9f3d054a0eb65455710654ac6774322e4d93556961277395296d29c29e7a7305acfc1c6df2d4598d535390c6c1d4f23d61e484f511f138b81467b5327f432a64dcad131212227953c5d6a3d47a9644dc6c2153608ee915374ccd134987915d389dd1a7307ac840f679458b27330a3c5184bd0b2b4d890a8c3ca429b8d84d944999c51eb5093a188f4c4ee3a61e4848acbc9090a214b27488d26f63979ce565152b28a94d0c5051e979de2614d978f59493358c28d0acfa0c8636a1779532328b2232b08f3cab44792126e979de734ad4e1850f4da157b09))))
(br 133
(br 119
(br 88
(k 8 5 11 0x113086a34da40a6c4547d548812ae174b2ad23a8a86f1d224b45b0a05caa99985485a9beaf3389a3c4363a5a8fa2323d48bd3e36a5469151334a62a8111d209151bc45482b5409dc4a4c247bd5420c236c943c90f1f4c2810871b07d3aad45a8289b6a6475670f2cf99c353683099a066e0db571f9290b217d0223a5142fa070ee594cccc2266125a0c55038710d456673722b0f8b88a94412cee19477479e4fa93)
(br 82
(k 7 5 10 0x112e90a795b4b94c8446a1e7b2422048ea5337748512259e08b748f329242748de814dccc22e96998a591196a668b94c4c9988e8cf08b8cccd13457493b0af3323245e43453c840ad4114b57288b45e3a53e22104bb218d888c4c286662425d20516e90593e877099c3dd257459e65283)
(br 77
(k 7 5 10 0x36a8499886cce9a21a22ce73306d3aa840de8b39ab65224c2d61b471272f889e456a524341b63aa493322e52ad21e106309b652a13a90921a349f44350623e1287a257a073133729b4de0e62d4a4faa10394ee7d23a6199925113451ca95a4a1568a7384af502e9)
(k 8 5 12 0xe9226212757498484884984e655d0f0ee698ec849ba260dab52867344cf31109bd051312987c84ba21e48666849844582f6c337117432391e8974a4c24b332c3438a937499151021a51e46c87a2c87a4cbb1d9083307d236528b2ae459bc24317409155e8586528145a0e2626672cec8e925475ca878065396831d30ccd26bd74aa41cae91cb37478729cc3ba0e361b4748e9998792c86d3d4e6830da3b9ea0eee911d164e63b9eb5737a3e521bc7d4243ea13134684ae3b2122e28b219a91b484b0c4e821e5131f65315041ccdca0939db94fae90858ba262a675485178e9212571311a20cea6f94c2502a1))))
(br 122
(k 7 5 11 0x2b4608715694ae52a29891511e5122a71acaa426e522529b3292529e9316a468ea22b171d682a1398834dc4183ad2e823b15396a5317075509172d4e64f25aa4926774780fa731ca1fd0f8da0e2e8d10f494ca9323a20e52474a9ca64a1de6a1bc4550eb50939ce96585ca0de738da343795346d0646e867d8ba3d52b1)
(k 8 5 12 0x50884a048f5e891d3ca1a8a9a88345c27cce9a8152c849b9174987d45d0e2354248c8da1d4b2f08090253999174994a2a413686ca69693083a35520ce8152a0d0efd0b108f3f582814d83a8b558a6cad11d5886f20e751f502a109b3f44dccc20d0e7d40a95ca3943ca944dad45283bc8d37271261cacf4d8772b51f3306140841c8d0f1123950273a98892054b015e88694b5110d5a88711d5ea3cfae51311ca7d4788eccc729f5021061f50e8152c04ac92b12541a1d4afd5488788307741cce0ebd20eb51214a60ead2664861e0e241cce0e33c3293320e0ebd10f21e335e90f419f502a90a24d60213341c84fd9490f242878a23144c8790f99a6c878fd8990f1be66890319987e9be3e4061e8340a9516e9)))
(br 136
(k 8 5 13 0x1f4a5a984cd4abd8985889b5eccc26d6a2d4899ed4a12145a9452ad57b29039ccd62162772469b5ac360ee9136234c5399539788d31452a05460e944af48aab4978fd13a6c3391aa31264f4a346ca44489e9d29b5e84dd12a35aa0612107171370912b4d68226e136316a29d7a791361094dcdce72f10a50cea50d2f5392f4da1b2114f41ac422455d6b7116228240a256acf9b835a86810c53ea12514a421b2dba9d506a38d84794737ab48d91a1ecb540a8c095a2f6352a06a614aabd0636fd1125884a6a68351c3626ef)
(k 8 5 12 0x4bc52c6c08f988236674d35cf446d122833327cbd4e44c89ab526304548a5a04c199cbc4b5531386bbc4189ec5e46102a57e840847aa4a55ed04fd1fb0f25686890a128104daf44dac4fb0d918998a55e9f432899c854a8b94c1dd21438ba52a5046ac64647b95ea1135491b06b41a054a06f409531b94bf45e94217a26d5a4f52f47ccc9792fa98a151c6e3a1cc5188aa051aa117a3947944d1aad94c242256a4bc4bc8d89ca41c52646c75520472528399a8c28cfa9b58c35decf)))))
(br 90
(br 119
(br 133
(br 65
(k 7 5 11 0x8d1d25ea6ca121a444f2265d2284242752661ae9a6a242356221a75748f50f281058c6cda410399b4ba4850317236755082c6361de66752f537152260db1d1f562154209742d9f5022c51323a86c847a9013ccb532cf10174962474a6a23152272d29ea589932833e9b194c474cccaf217f83b95c87cc4464992b8e52ec84328ee26232bd62eb18d91508a9194962e6750ac45e9e502a5)
(k 8 5 12 0x8ad2ca5c848899e8a9094c9e48aac47490d908e91b43a51299988a98a9370b137d5d9f331d23a480b3c5ea57312e86d2343ca424de23150593cb3d5a1b43a50f8abb5421b4112e936cc48094b908f2cf4c9ccab9570994549eab8ce97130e988887c84a1c462a1ea85444a0a22ad22e50c8e9d55a432262271d88889c75028914b90b3d523d47490d8990d3a69a890f53990d44b3d322027acdc92919a5ccc7fc4c7490222b4b33e663fe268952a2c4d53174846e931505ba2ba6c64bcbface436af4b43c23b3126f154792145428cc61b4729a2634d25e653ccb42f69606da69e65a271d24861a23b213a4749b662504e9297211d4bd8a9ce669b))
(br 137
(k 8 5 12 0x5191550bb451c448d070c665e67911454cf39c6c4bdc25e8ed384bdb08cf2c41133f969622251a712585ec44284b25eb3c679c6a68f0a9c959e4be2a810ad3144791651cb45064222c446ca8908b34cc65ae9af846c643cc5423444a9c66730e18c9da152e18a88d9da2e962621c67eed0e11c4d246cb51d11d1333d44a322a4449b4a8a76751d33596c440ba52b8450b3c663b4768ed67d049fac6772105d5eb069cc5506ff03ca0d17388a8bfe6a15ba2a243ecbc378399beb60e33136a362211a22a83588b13a66aff0995893b46bb6960cb3b4561f0d)
(br 141
(br 81
(k 7 5 10 0x10d18c96a6480a9446863445122342a6228939b3c4d912264be1dd0d23d2c3491a1cc50912638e850912632f8494fa214818ac25c22248122e8d23a9889ea148ea258a40c242253197c3623370995489ba8234c5c5f8a807e7346aa429b3d8ea043a82fa1a75548a6a2b3d435031144888c04889c21eb2d8b85d2343491746aa6622fbfd4a83)
(br 88
(k 6 5 8 0x212436226322270886aa5323fd4213188a6c3a91998bfcda26249131508e18c93b234857abfd4a4349b9426338486831cddeb172329aa7a99bfe2a83)
(k 8 5 13 0x11a991da888a0ceced4467a830ed11311ab82ba6ced878cf1db0d29b0f3987aa342054125abd8882ac455289088d8cf580a95061da84d2e5f53047cde7a262485524c5330d768107379ec05c333062a66124dc9bd0414a99a0b849bc7602099205171d2029ba83331fe2649ba3d9e7314225aff1eaa13688092d7a832a667aff52a0e424542862aa5a6f090a5455c22965a18e6f01979741119ba1e5711d23a245694a9908bc461e2f512a706d249da7f876c3ea69b3181372f9ba971508d2f5fe4344f50d04331af6a71d88a24213412c8328965ea3d32cf39862bfc2845ea244b63280a948b5325a45470a944054a449167a4648990d04262ff3190f4067650c52d04628bd448a5226824522e4eee7379ec750679)))
(br 153
(k 8 5 13 0x4591a4c682284bf15224464e244b3c8785059e9950c568bd44d362e2249ea4acf8ecdc4dd5343dda1328905696e9a1670ecf8ba3c448a325e8ea85c24bc1f4bd8c8899ec5d9e811159788ec548ecdc9792f8aa05c301031a8d6225a9926e11a8141a8c4794d9bac44792d1069944844d3441a64f2bd8b8a34dd151473122ab123a8ac3ddb0d22e5062a4c61a1131708d8bc3422481a0c5440c767a22496c7c62854903419ec544098a26e622067b1d1316288b9ce970d519091099ed2c84c744aeaa3148a98a899ed064233ce521b4b23aa5a825d20223b0d1c3159b90d27b1d2a84f63a86b3dcaa326226c4de62e586ac672096c542a5035786d2e5e29a89096a257a4d54a2f45897b3184c7c56d2f44c35d2ff)
(k 8 5 12 0x3fc2062221b2d8b9113d41954aed13da09119fdcc448ba294465115291488d04f32d7fa1e830892a67388a2e0f258a3e1f430b1a98285da22dc34b13651cdc4bddb312a617b1139a3c23aa10899ba8e2a1153ea4a2267aa367a061225a3144b532e909974a1353449cc222a5813e972da6a24e6272cf11a2355240a245b05344cdcce02d44cb4afce40aa9ba24cf63096c4488c7512464968c59ec44316231d9b8b73f31a8dff2b)))))
(br 127
(br 114
(br 145
(k 8 5 13 0x95a3424242e529a9448e97d0e061909ccfe9920274819d6ce925b0152851bd486d4427367a09417ac051a7d03a479a09573197c848858ed3725f5b909c4a0917389fd32ad0288b13a4da7315a4b5622b6f54f63a5f3fa848090da69214344ca73019e8868bd45e02993290d11aa0c043fa62868b3a7b4180c5e0e4c4175c24ccf452e634d2b64deaf3908da0a9a05d58d6c5886d33d3e371708bcdebf3f7a87120e4fdeaa527a58a84218652e86541d7a9974a0c2b81a9c52b278abc8463242474ce4a490ce4e93ed6c4863b370e93e8f3015289599c1343e85a63339210f2639b8bc8693f4e66e1c2f51c27d0e68d3893cda9b)
(br 153
(k 8 5 13 0x15b3131428cad4389f96d1e5f10e284e952a9c236da9e93f2f845cfb6d22f3d52c04295361c486a6274a7b3f43829eef2b0d25291a14a9b1d265438a747cfc8888f9e88f435d3872d93126274a7b3f074c46624053d52a6c484296431153caebf2d12b29d1e099839c5161368751823cbe0b19095b8bc1c949539084dd363b313893ce74b0759f86343846c3446a3a8f015e43294d98c1d51e26cad459173991d22cc731368a91467d284398279cd0ead67821dd2a72828885321dd27d2854b37146508469370d08d5387550cc4da25a4b5470d1179e87598a859e033d4d3190a849e9359092122f3d40c044de224f53790ba54a284a516b9ecb423a2c889d2908bd45d6b243012436d96cfe0e83)
(k 8 5 13 0x12156a72cf0764be036307a8f550b3c749218092d7aa96a62032123e7a92183ba5168314a4c90129c52cb50e0999e90f53398588dc33d0e4d8bea3a588b4249fc1c163174fe524742e8aea50db3f90bd462a6a48452953a6bd5c33114a839594f602234c51434d98d042430127aa58a9d3caef55283282c4e36d36890a84f552d4c295c2548c5368c7739890107980a2c7a8f5b6c5e0f2d41c6c4c93914f63afa6e14f4b05950879538a714f4b36cc43a4fe283211636d83d8ce6272af95f9087326c4d8f65ba59c4164f6a714211a7d52cdd472b)))
(br 116
(br 94
(k 8 5 11 0x4250d4ca240a58ccd516032cd642a50a9a5cc6a68321e4d84b45f4ca24e72b09faa5da2b6a5a2d3f9a921106a54361e20f2f06944a62a70a9a0cd243e5e9996c4c949091074b9084269b2109984884d2e5e14d90d2e168986884c866a485112a61a4bf31132405364fd070728a84909a6888a9b0f97820d370714e9aa630934a265b330834b4436b72f26a399a4c610640666895292d1b46309e859cc9ea167f27e85889a9a0d324cc339f44cd2c3693f38a02404308da71439092a70b41cd454e4241ce21cc6d06d979f54e1332f80cb53723)
(k 8 5 10 0x26c4cd3644c41a6ceb11113568891973136a644193214b5395bd49e90b4d8f5217314c843e26a73d889a9c7a8ca26cf52ca65a987522685a64828352bb41361ee42513c9111122162ba0e669b3a8f50732790f2674b9789bcce1689107074cc349193195a4229b3325e21721838ad2168391a644d666b186843d1f2b14b1914b217688920e8b1ea4ae0eed11610e5f5693343d1e41d06990e21ea9dcfcfa2260bf3f83a0d32233134acaf876cfd070747ac65aa9))
(br 122
(k 8 5 13 0x8f08d52e7e14e4482950b0f318e12244b4cea541c6ea61c31b1079693d53d4b8da0c4b6630d25a474529c3538dc84406a64693db99372431941cfe468727e90921050cb69b1708db08a1a6cfd064c4a9c5c2367f191124c517107294ae124bf3f41d2c8e88d53c8e361325f11aa511a8995a8c1cc9ba8cfa455074788714a2472d8384314a3134f9199e3717099918a517c4a4ae2fa1f511db198dcfd06b1236434e6296830a587cac56e1e07176a9c43ce299096b8506a52ec6ca08a723683a592b9bd8e428b)
(br 112
(k 7 5 10 0x4cc8ad74266228acf452a224042b53dadccd0e15a5287d2b48388cb62614e25aa54189ca9627190f64cab6428b045d2f9ec554208f33e27612273106990bb55a2833f13f97cf41321fc3fcd4bb1332cb602a904b17c9793941913226870833c95cfaa501b6a6830fa38c8d0e9b8c844d4b5309b9192310e26ce32d9f92306543937339acbe02bd)
(k 8 5 11 0x7319e3a8518c52d292369089092e7f158981fe9713283079eab44781d67ead9092b27f2112b20d4420c8f9fc3c20c95a8e7f4b38c342a71b4ace62854628c8d15a870c246a3e2654c9d8b0a772d9fc4c3494b1b41c644c899a5820e7e99908a710b41a64a9a6ce22144d8f3212624d9c632bd06922ea58989ca94799089994ba6a6ca5a6433d3229ca92cc861a26e14f4b869333113344cf21cc89c3cf7215683dd849987ba5cc487a6e2b52b3c92108e41961abd2e6652c46c5487cbe270d084c5c4dcb4f210487b1845cf61ee622362aa720ea989c64e28b)))))
(br 118
(br 133
(k 7 5 11 0x1cb071063d5074c6974f29650854c54df2f09b5e8bd14243c8345aa62a294ad14abd394cb3708bc550717b313987aaa4588a13686552872ac498c869e7f0f552c3d071b15a3d50f0711eb2d22f1b5497b378a8711ca4662e838393725a9925b21132bd98a3c8992108f3888b23d07075491513799a3ca5cbd3623c41c1d330d)
(k 8 5 13 0x11708f9f88f56897a9e2a8b0e93c88f4caf422d1e23d5a508a72f453c369a2b4a16792d19f0d1cd431422a4a141853a2cf629c26d0c10457908b115d528352c6deb0f0a91432d8b91113d8ea85ca0be41ccc20d53131d2446662a4a189cb42c4e93987143c729523a5164662e83998bd13250a32a989d851e14b19050d867e898899430f95aa426ce212d97a6495a6dd2bd94850c748cac44ee2650d0438af494ad65ecac116cf142a3a589fcec3ba8506e529e3d51e28425af5419fe97178d84ed62a9276152b11527f4ae96a322228ce21334b43d11979172a497d2d0f58cce1b07))
(br 122
(k 8 5 11 0x45c51cac2650d72c8c50e2e0e7174c91d86c3c5283ba7e3d94b1b909432c496c5c4192145d0e15c2c62e8352c6c4b64280c8d52e11524188308330d05ca0834d9c432a661a14b43e86a909bb3c39c8e822949980b94478712369998c36b24a487929425ca86a65d22471f11a294fa2641fd2d8386f1954b174188d22f4305250717a5c1d1ea90f64dd1e096a3e970733ce614a9b9183387396b3ca914a295531714a508591c51a7741b95630b)
(k 7 5 10 0xb1a3610e91c6d7b17099cb48f97c449193652891936bd0bda78bd40a964250c50c1c4cd02a521a434ef2397c2c23d7a0ee9983ea3e5abd07d4495212f45a25330d8992307791b9426e5a5eca43945ec045491683998a912f4caf42f4a99fa0e268f0b107d58cb6662575b91c360e22294a2c20e9a8ca222434b4cc8347b9426c23e9b4b3888f265334189991c345284d54a42513375e89986c0616e9)))))
(br 80
(br 124
(br 145
(k 8 5 11 0x579748d83bd44ad328588b9330746b944748ea7b136282362e4ad330754dca8113d629135692511a2348b89932cb5622127f2be424b49993c1deb290815390911597cf58a1072d0832e88551860d6cda9908d51a9dea11d3c98c28a5f0915a20e5a266859e9314f673170712127a9cc9e0ff2107f58cd55a0e2a31fc29692809e483968369c449b144e6b6f58e92b40431a0c2fcbc2c4da4863b399ea65caff)
(br 135
(k 8 5 13 0x1b642ef2521be2a26496d0dea25b4312da1bd5db0b18a3b6124d476a9ca618aa72045298a3b5213284dc844bdda797f93d3f5026307924258890cf4f285768e1628b17a9cea64243bdeab125a84915978ed4b4948c70958ab44bce64f4f2c549cac808ad1c28ea5e9eb144294a0c715296aa9ebb4f24541bd06a503ca4cee7fbb563331393f440c76a62b5219491d3fc9591d569c5c21e484a15610f2ff10938ca5db13)
(k 8 5 11 0x15f2b8ec1c58c2c77877aa5461ea769dd63171da39472ccc45c9972c2d624bc1b5ca2b6421dc728837ac5c1764aad58c2ea68f1079988bbd617292424e49c879a6d2c3c83f9b56363398368f34b1631d0a6d2d5b21499092a454c747696341dea29dcb17518ed2649086d4cd4c39656932a683859490f28f0989b451a5ee5388a312f77bb44ca02e539a344d872d2e924543cd55dead0f2a51621faa922eb14690752a0e66ff)))
(br 114
(br 127
(br 145
(k 8 5 13 0x96cc4a511b0111a33d064f5271d08d1827a893749d63a2032d4bdc213d80b849ba7b1d99874a6c4d8ec810c13191b3b20233863136e952902cf1461269093385c75d27509b8a8853cb86827d046bd47a8f5709f50627b013c841a96424f44e5072d58c5c5060e26e9a29a534c74909319e9b3aba63a2c4e156c24229354691718b3d1413192631541163173fab64203f97d5a6304997d5ac58488320e1367d2969241c845291f25ee13e93513d384fa9b27c065a09ba59cc498713083ca4cfa6309b398959c5266d1623186309e319c5364cc319e4b149d6c3984e642634d8c551cdc18b3d0fae931a0e3a99)
(br 150
(k 8 5 13 0x26642730f6234608da99047d32c1a9a6ce74b20e20f172c831c1cf2263531eb1758a0c3c89093d321e50776c2c8d8c11fd3211b4b0f24e563311d2242993cb0474963633991d0da70907768e9779e48388ed24dab1499210f71b099a6a0e132c141dfb1722e678cf1fb4119e8d26e3bd27170fda4bb49ba64620fa931828d05f27a0e9939c75472b03ed651a14620e99242a50799eb840af214cb04c67d4d836ac47791d384be475d27511d749f467875609212c8992c4e11c24dbbcda794991d2c4264da790b13c94d1e146c11c2305323aa6c778e93bd3620f211d2a6c7656931621d49e8f0e2548979b5628d3994b28cfd27ee90e9294ae9b14a58a6214b219fc1d0733)
(k 6 5 9 0x139476ae8321290862a8e3b2b0e98089e91423582a32c62e45d3d0fa5351aa327aa0ac62a0a556d0423d5ab13b6422c45198ca90a33391ee927a60b163b33)))
(k 8 5 12 0x46c23e5a12d1ecfb1b51b84107318dbf447446b3d0245474a4d1e4544687947b3e6645499946cf0a0a147d518a323e5ee18d823a46e82a33e92f0c6b176c5451881998a38db3e6f0907d9191d4cd1e0a32362f238d88bccd2b1622c6668f051b3e5652c23ce28398c6c1074b0e6a38dc65db071da4cc3a90141d32739687d918958fb2d07d4644c8fb2141a94a4c743e8419f48152c0423e9220e7d92841892d04eb1b8c8979d4a59bbb4f22668f23a810833ea940fa992068b231194093314c267598e9d51e20c99906cf107234ccddd220426d0620deacf2723b4e626c4191e8bbb66715047d260e41e4a24c8f24a20d258388349682737acb423492a6e7329b1b7ac8d630b))
(br 119
(br 118
(br 135
(k 6 5 10 0x11d09ab86369482166a90c6dea0a19ce42754a4484e64789aac447da4484827741c6e9a7b0b19a8a1abe425484ce16af384da4b51711d36ccc8d9ba53150c62be5215c476e2b144c8990b3bc8636a5)
(br 155
(k 6 5 9 0x74c6441c841cd1d748a533e432b1d3332564991574bf41e4589f458a162a12f4dcad1b67890a5ecf2cc2420d2d12558cccda079588ff36a0d4a3a47481966317589b62b0b)
(br 150
(k 8 5 12 0xee8f08d47cac0fb1b3ba6252bf424c838c80db154c4e74b0a9c64f251a0e361272114b3aba4679411ecea54a8e5645428c52c853731049973319d4a69d27d67890a96759894b2b99bfc8a8479dc419f43b8779294327cc4a590892cc4499066d1f441a94f30b2160e6757f9153e846c6ce122a7313133cea1f4234e2859b62a1d8c8fd2167ecc452c942964223e167e9b4ca2525551a484fb0914b8bc2cef13)
(k 8 5 11 0x11342c26321859152627389abc90842c4cb30904fe26598494d7ed4c24ca6a8dfb29146b1aae44e2a4ad131639da0e42227153c893242a58fd0c68598cae1214a83242385472b44e7eff27e1de4233d461f477152a30da4d50b1472f8a836a1436a366273a587e98c42cf27325e7ec4cde4c53b1469127628e9a4c49aa634b53428c759ac25c3670fa2a54615d624eca6cc6434f07529451a45fe162ff65cfd071b))))
(br 126
(k 6 5 11 0x4dca088d8c95f9888db19199794d3045f1027ba597717c409ec4687554902838d89926260a344548a93d1a8ecde66a3053c654ae9097c668313)
(k 8 5 12 0x99b8423437ca6260ee58c6c3384699cde232673ea05070b24289846a9c4b5364b4a0c4e327d41bfc8d840a861de422bdd28312d11941cce5313858e9243332828bc4c90a5a4ca361b52d9991989a0dff1d0993684ca955e13289cb4238b19bccdfe266ff1fe2c50a7b25e24e668db3c8d91e385121268f46d9e77848949624a48f10a8dd35c2236632267b0ba226e12ca3d9f099291324c8d98c1b66623d2914b2835794cb62611a730da933ec2c12131a6c15cda933ebfe2aad25a4b6424b52f3b88d306120838dc5c20e66899be2a4744765f091471511b5393228c89a9e2a2652f84cb5fe29c0ef2d97c04228773d92f08b2d8ac25c2c511b7f870a3e23672ff1294689911a1ecb28396844a64549f5c31b51849c3cff0b2165270b23a46898a34b21ff195182b66a8531c6d62f5)))
(k 7 5 12 0x22ac523a87bf446ca312b09e53cc66f137e833dfe93748a30ff7491751c7410626f4f9cd65128d0fae17a91b1ea8c91324c74a0cceff0e93f88ea4c46e3b2b464ea46d1d42b3c7481455a0a28d95cde267a895a2f371378ba5a8f46e164844fd47190be8d8939f88d4fe33137fc5489a169789288ebfe9273a59258c85186228e372d9590f292ff2367f9d34f9fc1ddaa9))))
(br 135
(br 70
(br 122
(k 7 5 11 0xed9da2c2a6021848daa4e75311729dfe40637230ff7c8910a5226a6ff08bcc6b30b54845d16ad11276aa445845be53220c1174398d65530b3982661af91318d8ff46eb20d64056141a5a4d636ff9eaa6468710d4fc8cc6c7a4ac3d955260fa9310b1b0cf398494991733e470d3b88320e25a837ca643e92627e83c6d06ed096c6cf9a988aa3d1b0f947a4c7c9ce8625b1b286f991c5d52b1)
(k 8 5 13 0x14afd27ec53e4628c5868c121262d36a7332528589894d37a18c1131a6be61a2630d21ac545452a2b11129958ad21b1522a8ea62c5a6be67a790fa1f62a3e50949ac4948c54344494362de45855a3058a71a9c4c22ab18b83c9c6522c3150a7488e222b2f94be5163e49a99e5862b2f54949266f98388f0717c9cc4251eb177838ca4488e2115389ce528b11b38bbc8a8b211d9ab3cc24a47ed8522a98989c906a51138a915589131630b52bbc679132c54a2c62a2373541c145231556aa63210b090f224eb289d44498ef998f91292b9ee265844ca6f132660b2ad89a1d52911f209957899489b4ca1e48bc250a2c2579948b9527d8aac61aed))
(br 60
(br 118
(k 8 5 12 0x21a23e4a7d1f2454f945a9c8690a2230792a643b849c1c24e4a4362aef3eac444457c951e4887167890869a6a14526570b7c89110acf1222459e08e857ccacc62430b08595be48897b372122133d256679cd7a23ccf90c6e86222f90e2435f21fef94341de822c5de8f0e977a462a51042a22717c9321f27fa6f1548b3e664ecf90f92867b10a8a946424953224f1548af4489dc868f63e50d438654dc3b9c6a20ff7ca1e8221c92a3cf90ef1590a2e26ad122998e94192b53cf9949414ac15d1941c2e3644c41a26e108342af4a091b90a661167d89ab4418878983ec4c3e8ca835eba5fea5)
(k 8 5 12 0x80c5c1150c6c148a9c9986b1495895c852da9a224548aa1499a265e46411345a265f1552af44cd2f25e8922a5348742a9e1a4554a4ac89bfc5ea27292529889989c7408999d35364cd314ca2621c44a6c26e629997c358af91133aa2a1133abfe1a44d01226ff5284ccb44cc3420c48e3b2d4c8ea20c609f54aff5eba444842cfb150859f6ab254887106f9e84cea673869178aa254e1f30d1d244e1b5510d60c95321ed25454488a6d0d1e44c4442444687253d852e5277088d851f438ac2c47686031d36670d42858a4299c5c58a27292270d8abe55a2628dc3486a2b4b11e11d0690835122c1539174cb842b62a2b49990c2c9086f0a321568ad256a9a3d4e535132271d10223b299088ea63330aa4a6632ba6cf532f96291123a44e52f910226e66053409dc458654453247519444fa5741c2d4aef))
(br 82
(k 8 5 13 0x2f454ca9c4d7b2d22e44d171505e9964a4b5419983fd12bd89bf43fc0af2da994f7fc6e422c50b16215c2465ab170c6c23b4f8d94f9e91b4388dc5d62ff54bd4808a9c4c91bd5fe4450b1138ebfc8591d7faa64214949616fd0195170b7ecdc5250b7eca454890c4d1654dfaff5eba4588b17a91974888ba57a3a496aa489a167a91942dd28b9083d636872228b87ad044f63670c66428b2489e8aeba4624cc847481eba6424caf4caed1622c622282893b67a1eaed10b2ec851309176ac474848ba617292b858bd476c2c1765a2c53d36c842661610d623b421ac6a6162ed9e8245dae90ed2c523530b148cf4af371d223a8aba61729328e9222fd050c868b8e9338a91d58c2d02ef27a8e8c57e9214c65225b31404538a94c9399688785bd5fef9)
(br 94
(k 8 5 12 0x3e486bb4435da101a9a1476cf4409f27fa254e07c99642ed4c90d1fa2a68522e323f5154488b21b1b236fd49552e125222aa71418aa0ea98c91b86bb483131023fcda30432832c5ce6895387c9dc22a36895491122b0b0999fa167d15319048ccdf30d76a1c21741127334d83fd0b45a6d123f5522a490a7e1bc90cb47fcfe3a6111642e462a526554c899a2c90a0e47647650e642d16892163781bd1689b2aa4ea2131929c88884983532127785a469b216a925a30a7e4cd162a6739ea664ae9)
(k 8 5 11 0x9bc4c06f44b86271b0f94c87ca647cc055226d1913270916a99091b0caf91dc4ca0ea9588e11c2ef04d922c18d8c129b0b2cac410ee136aa4faf51d23d4e94590a5050d838f57c93d10792c4c8ea16e907d899d2af20e21a83c4d231b3688f1b41eb3b534f611eaf4362aef0ee1de1209dcfe0ea98da1562ed2a62662e11b2825d90a2dea11ca70d24850b60a64328f544496a22894c9adde26c4086d4da24708e6424870ff8ea872131889a424a4809ccca5d45a65f2c5)))))
(br 140
(br 70
(br 118
(k 8 5 11 0x43c5447927070e63fe0e24c99c54579270786a2c678ff8a8cf07748c54f2ef14320e733c91110f0b2630797b9421e161facb948245fb137f841a171b728309950b20c165fe50467c6ecb1328ddea50cf41ce641c3e8cf39c6e7a0ff45a0e67ab49f8a59ea0d0e0c20a595bfec27d518cf1feb2a951522a245071229ab3ce6ad89aa48da2a20d178387fa2af506a7d54909272ff21a27a1b6620fe7e838dcec14b3398c5ddeb1)
(k 8 5 15 0x519971705287d3cc2e5f0108b22ea9398a522ea94191722ea958827f1b4191b9187ec5c8bca54645d62a97fbd44544ce5a8a8ff84af40cec699aa4e625aa52224257a22d52504145faa506d53af51141c6d339e852c2d3d08f678a75e90b52cbc5e87b10b4bdcacf07d08b48ca455cef418583ea830bb1c555a7324cf223d0922a609024251547c2c0fb0b8a9092127fc6dea8322a217157aa4d621830d039cdc1954a838bbf43d4969635286560bf5fe23afd88cac3f429e52f50893d55252a0dfe1d4a714aff88c6d462942154e8593546e12bd12912f5ea52a70fa4495b417f92f1822972999833ac43d94a6fa0d5e17151150ff52cf42374167982296ff529f6f2282ff14e2254a20d4711b1bf626ef))
(br 94
(k 8 5 12 0x45a9453c4c36890a73235391b4d445a272d52d4c45c52c2e427eb941967e2be1a282435231b9e94d297350d210a7952d4dfe2947fa1c548a53cc861622a3f4a9bfd16a720e2176121636a447fa4e7d8aaa4215fe384caa589bb4449172266642c8b9fe44a9c7688985a948685354a458dcf4f21c429d82848ff9f867a7f2510b5499f151887f88afd329114249fbfe364123a0899fc454e8487d112a5859e626ef054bb5fa29476a1313778ed39488a5291a6c479da22e3aa92464451694a960e13fa9a945964254d52ed11152a9c4d6a627e9b84c8dfe0faef1823bc72d84fa15cff458609ccff84877cd46721a19dfe8b44a6c769073951e10d086e5328eb0745aa40a5cc5daff908224caaf112ef99a9616e9)
(br 82
(k 8 5 12 0x3f4909231d31146dca39454ca5db070e5748e52c472ba5ea1e429b4f90c6ddb0b14b8b81126551c5c9ec06664748ea262640444c53cfb537ec44504a214691329eaed8d92d1167d0fa7687d2b9631b067c556233c76c55d20f2758d94f0a98a9f51d4b652651298a935a69298ea0616ef2261b5ea19f610cfb0b2c6590ba68e119636797687909dd2eca70c4c818b88dcfca6a471722c3f516e9045a374d909534e67eed5492d11674bf44852db792d9fbb4a087aca47ed044dcb4fa1e54e1e448a8cb10f6968ca51c85db1b0da4552d3e898a14e91d34d1d27576c2c296e14fe368e9411162a25a457ec4ddeff)
(k 7 5 11 0x70bd453b945388b7a9cac51138884b5ff4b23a3a616757a9071412827583ba48a8455167574c2dca43489bfc869ff1d1fe3e9131213ebfcd2a083aba433a1e171513f3ea3a21c4cceae985c1ddaa911529e48c6dde1dc3e8ef8a9177faa50a06d8dc1c9f8c7151ea49431bd67e1378dbd62aef22e043329b4a3778ff11333877c2d3b18e371523a7f89dce431c36370754a15dab1))))
(br 122
(k 8 5 12 0x1dd6286b942a62e16317a78279c55e07719563174243bc9e5223e994244cc9e1af91ca395324290d2a63629f4906f33eae83a590d0279c54346e121c532e521a0a2834caa5630b0a714f2d438a5202990a526602a30838d91b11b398e29b4cac5ca2c443c0451896be53f4183ea025193f41cb49fc6e9e99080d362a5341f34b4c931a6a0c58b2e5a4a496ac5011964c6b7358dc5c8da024c43688980cfc9fc6d0e2028951a9d52ff)
(k 7 5 13 0x1631f1098f8612660ec509b14a77a789913c869de5e45c8bb3e0f0104c824ce2acac62f0712925299609f44a4fa0fac11c5329b869075040fac19b9171099bd448bcc4e24f07d137518a47127a643688e9f41ac61a4a65829b6283ed246125f3110d8b89b137212714c9cc9eb156820e6a97a645489ab14a94ca8ca093226612132a32794d167a0862a669aa38bc1c309063e67e18a9951a6e02ff)))))))))
(br 81
(br 141
(br 115
(br 134
(k 7 5 9 0x4d4a91ba1493ea064a1dc9bcfd071133b892c1d027b5ac1426e2a4f8892a60e41c53a2448a228d276516e284a22dd7eb240ee7b0b11eceedd8291d2c61220a7b1628290541c64214f67ea0a8953889107224f69120e0b658c153e375053ba7412faaa26221f4772249dc1d2241c89989d5dab9)
(br 119
(k 8 5 12 0x50b948c846cc6661f4a5a4c543b9414483b91299888a0d2632dd1252529d06ba084c9de534b6e87708d35a242062294b762b0909d94899116328329cd32836e88d26542252a0b744cc39a65ba0ea99132a1a4a4a7709d94cf488915a689d47e53193e8a0d2446c5446cd512fd042ccc40a9c9994f1d7291d4cc428813da9dba1521e63a8976813b3576a241d5ba851026e83aa25db4b84891266851da1ce6a2850b4d09d48ca5fab9)
(br 114
(k 8 5 12 0x9888d0fa7ba4a84409413e8814e8399d445a056add23a6e8dd1ba7d5481dcf67d50bf41f439c25ba5a8771378ac24b550c1445498c754211a8b23a996e8a723a46a845391d4cb760a2643da84505ba3864a7d11a4c8f40a09968add4c847692266824517ba08bf70cdc94a8e979411ba993866f810ee1326b29c9f4b3e9cdfac10e183870c1e828e839ca49f8fee111d709ba37553337e91f13d8ca948e91941b7447c7f3b94b47d3e0e1428e67f078288147494bf4106dd273199fc154e1bb0516205d9fb760a8520e1ed2241c3da0e913988f9d50542d2e124e427ce60eb0754a0c398a0c655224b0723e733da45dab9)
(k 8 5 11 0x2757f0509d829db191fa2744ec1498bf5164149d849da8914982905266fd52822c64419d5dab9098ad444ca744bb5fe10a9d1254e89d6eb060a2d47088fc1d4a848b69f42e4fa84a763213ab92122129d8c84eb057f4392c14ed4fc846e9422771d5c890c4c235133129441d42232a54d572ed116468ed5c842c6405d53d163241cabc662ac99fb75fe29c8ca0ea10a78c94113b40a9ccadd132282a11133104cd0652dd32afc222a7429193b54ab9129508a55c8a79893b2828b1414c4caa76ecd5faa9))))
(br 119
(br 110
(br 136
(k 7 5 12 0x116831176f0fd4249aa83153ab048a91624675448752471540923032a9e3b4311f2d9167542ae48a91254c8e906ff25e9ac54ea4744748384c5502b50538fa9fe1d0e418b586ac49b897a8241bf50aa51414248b41941454a714f0d4258a8d0651d5fa29dca08dbab958a4748eb150a077a9a0cc1cdede14f9b8a7a9c367299)
(br 118
(k 6 5 9 0x13a4ccd421e824caa48e89d2866a0fa870fa50a35525b13a52e430912fb9c344f6661941626553c750e224a0a2ca9a594b848b10e643a74989d61ab9)
(k 8 5 14 0xb5474a526a84a3a2c458ccd822473322a263155acd706750424cf418f8b111a102c11e42d85b1f995633f53a1c5d6de0fa22e325152845b051a22d351531d26a99b05034d1670c253d0c5393d30dbca9b988723e53875a0a2c58b04a0821cfa8d458815394113aa72828b5cd245285946b16961dd062667d1153d56246a9e472902f9ce3e9187720c4f69650653092471d62a645051611b413987d2949a8731fa7da0d2466115309f48aa843d91b3509fcd632b12d9355043e8b107d33a06834f282504b122b612087d076671ce9f191159a91923232d94466d60fa67a7c55630d9182934b3ea9458a925ae4715040aa6e629440853a35521034152d24a0a4a528a998a6696fd11a0f6469cd3a0e6e54cc26520eb4f13d5493da7dcc1e67a10a2267aa9a7c8c5491314e4dcc53226c23487a7aa5630d11550c263acf)))
(br 90
(k 8 5 12 0x2334d2624065a45647332469923208ccccfb15849eae112d808a9cc61a4d4c21330114f0d9c8469379ea25018ac44262f5a693530901a089ac2499a588d8a8ff21a235fe30b044de1a8911a264a786ce496a6f15888a5bfc7fbd47fa723fd09a5b04809ff231064750b1570b144263212fa2ab246553238691d23a8d8089291d0ff8ca062b09292549165051a10aa90b22952f54d3c2c93726ea554cf63b01032d6453eb31591842ac6222c5238ec34fa13a81262456123b51d1031523b01328ff1feb138484bb632875092342491a2227a96cdc4694aa98ec048c8a913f8e9966e91c3512cf)
(k 8 5 12 0xa51ca52b8447c897e8a6a0e22282fd0a7d4dfb290a92d83e9649b94ccd9e4cc26e02e514e1828b9ac9f8ab1426d321ac59628c586c44a79ca26c54c744d89b4cb96021329b14e9d86b3e468d04b998593051a1dc834c87ec24235fa7aa9e3222ac5182f515241937339188e93211533d3c8e9329b9184da660222b1d46612e56783fcfa1330107d8a88ea6d0a276330967b94f521222532c570898ccc72bf44553199a96cf2963fc8a0e71f3d8731d47eccd0e2a43a8c21f62b0967c65daa1)))
(br 127
(br 114
(br 110
(br 76
(k 6 5 11 0xa913cfa388ec8b116770f547cbe388ef3920e8f8a7b38fd12d09958573b9cc8ea0cb3a0a849ea504468b60323)
(k 8 5 12 0x2828110305095a160aa108513cea2fd029d12335961508bf1658a8d071438a0a053a4542060a0e283a1a157233c506c3150f64ce8685509141e50e19485204e64fc82a149c92b54a34b608132ae506a712bb78a1c7652162719c8418eeb1106a59d4419092563bca6968139838a1d52b511a609025144ee2a48d9e80d2480846a8501a7ce60a11b2b1ea2672bb0a044cd1a2363ec19488d2145a90a83183151833988882882cf19e19ea1c74849fa9fa36ea2873982c1ca58c60f6bf52cef1f20a33d522748520b392a57e2049fb3c4e8c126c40a74f729a5cae827d14f9987d20a9d0fab94294f23ab954854937311524ac9b2da044a6c24d9c450c53c769e0a2a59cae441d0215d1a2534127b06962145d13a8a88eae50a752864cc41b0a9e2a4ba1731533a041f55220235aa49d27a357e102a90853a8a940ae5068b))
(br 95
(k 8 5 11 0x31498a66b923a384f60f6815c87ea458a2044050273101408b982a153b092024cd1d5c8f52034120e67cb5522042ed041fa773d91da1ae50a0e280c14cf4ea2c205ea20e98a0c475ea81b68e127a8113a27503391069eaa602b5054c55ea4743860e8ab16da33c7aca4678fd839eae10ef05a4933115a0c1c293558aa531f5c9f42d5ea47d316287d18227e3e5060ec516af50e6212b562cc6da304cf4cc19f2b50d047aa2c6284f14f67cad4309a484c53e164414e2739c952b5055358a93383890535d253327a2e028d)
(k 8 5 13 0x754387d21d9ea90f546ce44c8ed2663e45c8e8754cd259e23446aa54f4b0e68a87d0ee755ca0c40682285011424f60341549064c49891d7a8106579fc841dede243418f9cd8a13f43a859f6d1162a67e41a9e96b507b9594e13f3dcae9247495a9c42a3e4ad4e4fc4f3ed24b6609732733f13946822d1b392bb048380829cba8508553a84a089f8a829cf6859587687727e831f83883c7d434b05d42876a7e2a0853d9960223e0ba7f4f8f41fe3a8583a0d730527a9889b41cc51ea9911d609ea7da488d20a26cc11334dce4a9469f42353654ad49e88516a46a6e7254a660241c8a8fa2150999a857323)))
(br 118
(k 8 5 11 0x106a72e44696b35232538a720c53844c6a8541a2593211129089aa0d729f11223a7507d8c91d1db3d420850ece241ce6a1648509dc429c5350e63ba261c5163d47310a7125cadba0bf192520e68914a9f9f49f88b959c59edd1356eae466232a12321f4468695ac659ea713321ceab9282468857a858a1c3ea34858c88ca366a1c42859e8d14b67a828ca1656dd2d82462a50a43191438aa7ef51617a8aa1c50add0ea252a09f4a5113358c8a56eae506a9)
(k 8 5 13 0x13d13b050b982bf4275924056a50c2760e808bfa1d060a09d8389d0855c9f6330590a2c2fdfa1722427d41a9464a760a27a988852dd2422b3322499969293eafc2649a464fa83629310fb2109a93b2d1f6324ac60a633507da5c858b6d20b015aa7c0ae4193d4fe26a12829fa5b015a931504c9285faa91073057e293151062fd0b05041a259223460caf0611ac953d2c5f829e931d4a59227b4f17e851076f23a60d2e0a4041128d649ac46982a791a062e4144850ab50896480fe8d2062b1780c8c8a8c120e94c7e429aafc0e6c514a1f672b59083fa3505454a78a582dbe2e834f82eadd3f5324042f8fe8d5a82497c259fc27d1d429fa438ba0c4fe961ac35c5e4645c4697d6a0819199c919326b0b72b2524a4fd408814c85b95995baa703f51d4291b17838b510a46c5cbe6eafd52f5)))
(br 131
(br 118
(k 8 5 11 0xb917220ab99facc3a93e4f6b64e573170714e966133251152350644a7d921d4398b11d5070507fa989d58b75730d13a117194696a10a8e8c741233255087f4ec22c878a8e64e53b41c148f8b627e87a593f276a9873a0c7c7f3e89fd043f93fa5b848e9cceaa15cb944285b2328538848c6494a76f50fe1c50add07f125eb171c248c350647c3acfd4216c852261c50d6e9f45056a505ba892859e11444a942f8e2309d495a7e8ea84928a89163a174a1a0844a7f4152b7572a9)
(br 122
(k 8 5 13 0xff3b2b71792a849280f68135cfc5497caf0bf409527f8b85487b408a92bcfc5497c4081dcfd527f9dad4868b5a79294ed275fc8c1a55286870a142bcca2968592a649c93e54ad44e61a16a6554cee3a4948495b5ac3646256546767f0588998ea1458a34d6a90b33f87f11a4493cd681122868bf53e7b2313e1acb554cb62ec904fd3e422b74f8687f23f2529f4923e9c82c6a36d5ac367617e9d0a7ac441a7e7a15b3dcfd7e85020d4a7fa78c917c908b1649ac4690a195067f9fd2c5888d6284b11a566563314a9e84b4b4ea833fdbe2f05)
(k 8 5 11 0x2a495c5c2621ce4b5354d041129f142a942b2407f9fced6622440a844e89dc750aacae62f0508d2d97e2849cd043e96aa52828b9528d9189d4f44f4babf13a1f67b19099a685ab3cbf9ec8dc222e4b539a0a848b8a0cfcf605d3fa0d3eb90b99d89d4ee8213a4693d42ce62e8b0ca48d1739a641ee7a1dce6b58291d153929258b83eaa41d4faa1a0b84968859da2e3746e8dd3984d90b5b2ccfaa1a0c15fae5)))
(k 7 5 10 0x4fc8308b4eb2454a844585ca2d52bf1162e51f1933f548cf19286c7c8eaa6325523b86ecec8eb25173f23e4746ec34a99f8dd414414f621dbb3f2a59e47a58429ec8a88942c7c8aa2ca922a185159f9520ef0586ae506ed)))))
(br 137
(br 124
(br 110
(br 69
(k 7 5 11 0x415131f2bc12c6399bfc25321328a993ce208538c3438ca4578fd8fd4c4343ebbd0b5f239014152941842c7c308833d126274853e899ce4e32b27e216be47c8f995321c60a899bb144e83153b29908235faa91522053b290611c58a1fe5d28223e3798995fa99a58afc84a9abf0d07f54a04264e2a99059ca767ebf)
(k 8 5 12 0x57c57c9c93c8c54a4e2a4fa49c9fb15330d24e2658b2910664a0462a744e9098298a24ab104f0fa9bcfc8ea967d2c39876ca6ae0f285274284a594bb64e059c7ce61dd0542d5c928c64260a628a1142b3678c55fc9ed60af9cc84b0c14fd162948a54083babc67a74fb250a52747790bb4938896288d1cc3e8cf42a054211233e0e811dd3b09a59ec4a6724feaa769531394eb3e4a105448a92757e4dc9fafd3341081a589d5fc95fa55c3d98a314afc15fa33c62a643899e2fcef1321ac8a4f40a764b4b27e18d8a13b250c635cfd9e858489d4244c93a264fe1da92c34468814ec143fa668e0fe25aa412cce9d67afe4e272c50fa5491c598cf0cf86a535f23955133512a4afcfccf9b92e672b))
(k 7 5 11 0x849663fc933d89922d52bf1922be2259e285fec976a1408926aa15fcac0e2c986a2dda1ec8b82a340e192b9cfaa5093a0305738774ad4221a2733d50c159e2243d87b5082162e8945bb5922648ba8293296b312152c496421952538871aebb49e8b5fa7486884c8c7f93f8ecad4256c44a1a9fcad7e2fd1611224b1d95a85dec5))
(br 119
(k 8 5 14 0x47c0abb762b3373a2c2d6432b0dd8c81dcf72d19ee976846ce4375027b046b7427b9d828b8ad2c274958224794a4f74b73ae5da4ad8a2352b29652d9e8aa0422e6b39e969d5a84ed2c4e83a843d2c8e455cbb41828195c44889210f68194894d2d72e76ec243b6963b656266830cf7f89d2e5db4b8c8234ea8b0cfa5a0c1728520e7f116ebf48891122aed4cdba919ce20c4283ca1512e74fcf603eb065f11046cfe2211d99dad06dd39d161624a4b1999dadd1dab50f69cb9e970d)
(br 118
(br 84
(k 7 5 11 0x4b52b11693ca45f81447f9fb7434892d04893aafd16b92564ae5a2848aafca55cbf4418d6958485123891abf0a51fb3b33a0d161fc8b11a6ea76bfab9212561ac9e90d44a9a2e33c6ea4c5dcea6e92e56375071fcd72d28a5a94a4d45fae50d8a86b256611ce2d49accea2716ea2e960454ea4b96a84529438ab74538eec908953852b751920ec99da0e7eff)
(k 8 5 12 0x5cd2c2649d3f86ea7526bf0896e99224b4b739ac20dba23f27739296487d112b55f9ec4192d1733b09d44ccc615f884a663bafc99bfd0a4644cc854960e9d1fec90ea8290928a92c1c494fae10fa615fae6961415fa74ff908bf27e92d2c9086e9dd3a8507397f2f64870afd731586a2c214be21b3f6788fae52b142588b928612dd09194a1ac90876e8425074e9ec84b759e47a58b9434cf10720f1514afd29286c7d727f1722159f3322a26b4b0fd308898acecfe4161b3f4196b27684a6b3314b84c7dce1ce752141fa753d87b42a52a1039a26564ed47109a392c194821a4e35d0ca348e254cee8545a757eb3))
(br 115
(k 7 5 11 0x17e8b2661bb3345bfc4154a29447d16dd2132724f059aacc2663a4a55e4748a8b55f8b999cee02454277155291d3a48a8a92af1599cec989d34b5aa2dff211162d62a4f6125c8b522d5e1ec549324753a4456a8b5f822dba992d5fe82853929112995ace459c16961c25a9ec274b53dc164f0d)
(k 8 5 12 0x41d2e322e60a2fc2d4fb1590a2c4045f87d45c556aa914b6498b0d13a9288512542a049bacd722247fae45cacd0612b22e6a49d4b86a2444a15921eca91669d508a921a22a3dc35055ca2d7efd09d0b16ec34205fa4e8fd6eacc404fd4689fd0495c1c83c75baa967919434204a9468a950bf44c84a65641a044e63a8b9988e94b3f0659fa65331fa4754ab954b742824ae53392534b45ad5fe23f371ed270cf14a6b9ba342847b67a744691d2366e2248d4e860a95728b16a11a4f4584e91a194f6b116a2d483589de4f0d0a78a8a7938a50f69d14a425414ec9d9e20c9922a8b13265132a51324ed164ac2790929e467b5094149cf29d9face0ae9)))))
(br 149
(k 7 5 14 0x394aa8266130d64bb47a9fa2fc7ec1425a1d48550bb57e829ce8a3f4bf22e1eb172fedf054e8c94151522b33948e91051f2bf4eb9421431aa43aca43e931474e5aaa757e64bb4e34900e29d7cb94398729331c8aab96a2714ebb57e2a50d1fa84a15921fa215dabf1ea811db290cf7c894b3dea4cc428febf76a7543251c222dd23a4e101d4f73f0bb1f48bb542b9)
(k 8 5 12 0x294173178290552ba49d99207f3ed14174ff0d418a5929092130d2029d2123269280b3e4ef5109268f93e87cafd3a4161a5c8f9106384d73b19e3857e9b99b944c94a23e7d2941cb4912f27a53258389b86a742a49293686a757edd7c8bf084a653626c21532bf9ba0454c3486972e510a49e3aa51c238493c74c13e88fced4e10a4961abf4ca7602e717229dc239e1a13b01058983252b2996ec353611d5cc0486b74808812c4f96ea6e662746e82754ee75cc3696ef))))
(br 89
(br 141
(br 118
(br 130
(br 66
(k 7 5 12 0x67b74107214484cc853aa507b0a589a76414489f3888cc2c4c9944c8734fc350642c996eaf43889f0ff2b112225eb35135496166548b241f53e42d3227d060933d64ac44ae2622719b88b149484a57139a8959b53509dcf60ee56583190e4913633cbc1b54e25f216e89d9286d26a9d1127f89925839ed9ea1)
(k 8 5 13 0x7b1293860e4550b58820e16bd44a7c1d572216e52c50e4ac8ac447ac8512a526a67a0e1ed121dc3ab94394fa4910b449b4e61dd3513b4183e8ea8385b943b9126d8aa844182eaf5124d835ce441c44e11c2385ca7522a4851537a254a374b793d64cbc436430b4ca2c44855388896783ecad7229e7f22d3b42c1c59e7b6e84ac70cd5725ac709127b679fd421ba1ee0e7f1e93b1730742c678b11c6aa3d0b93db76720cab92250b04dc3d9e2e3755cb741ec72c1d72a139a74a5a1e1742e9d4821fd15119729ce0e0f69583ab866a7f0713fc559e27d3529c5ec9442e730d20e22c97a2e73264da1c2998690d233392322d9cc9ca257b3d0fe9f96b97889a84f6cf648b1194b908b8f67d5cc54294fe3d07d17a99859cd0691))
(br 110
(k 8 5 13 0x31cbc4c65e992a44d913428853da74898a990a2c15a7543838ab450ea69945871129a59d53a0c72f01cd7b3d4c93a6b0992485098ce6870509ee2e13650cf4569aea61422657a6397850cf45e92b9fcbecb0f12f4c8504e63db3d3b1342c24978994581ed0ea1136b187bd41cd32388a53083fa848ba95721363da7432c22c35174e94a7f588a926e17b318ba1a8508526c9a10f35aa9ce5e0c285274458fe21e8b2627f3088565a96430b)
(br 80
(k 8 5 13 0xa921c4c63f3713a4dd0b090da21c4de6a918a8832323b548ad216131316226e85438b1485930b098a325d978878491f26f2f23e4de5f098995327c395631f83925056a3f350ad77b949b591ca4d6961bd3ab11ca3948cae66a3d5318bcbd21859cc4191910a45e2a83b89ca4741ee7f4b4390747c22f4f8ecdc83a9e9ad2c96a6a928870f539c7c36b96aa3954ab14861606f369354567ecf19f37041cee7efd1474ec839fc1e267f07f7a87f21d0a3d43690b3d66b790f65b10e91125588ad45d0e7f3287a8b192c5c7a8b142e4b3504ad0ab18bcf4928a7898a72e89a87f95a156353399131ca0f6894287b1353dc4d3b09678fd0733a85d4183aa0c769d81d4ff4b3dc4c5289ad2d3ab1072c2ce626b0b0673dd8cfe039d54eb0b54a1d730f)
(k 8 5 14 0x3be26bd172588b142a7c39444af4fe1df154590aa507519d0e89aa422d3222445a9444d1699328991325d42ce64ec37d4c21cfa3aaa445843a174154a95730f0f52253e29c10b92c3cef3a95338ab43853597a423a84fea68ed2e26227353d490c761e4c52185a651644d2f1621fe97531397acf452e1a43616535620fa8b8995c899122c443562f53e83ea64ea731134c8fd1326d24a8c8a9ac6730d3e995222b4753d4418833e9cc21ce21eab11ea7f1622c506733ea44978e210f39d4c385fa8596415476992a6715692f44c8c857244e192bf50b1c243d0ef53ea2d5242c4ccc443919233133e912910bd898ad41d9e71232465ea3d436c1d3eb10e2174839074de2eb14f8f54c9241ac839075ea1d363d51d2430b4c9950ac9))))
(br 122
(br 130
(br 133
(k 7 5 11 0x4cb04264ca8510d4884ccd44cb7582731125893e5294911f39b053249492c7c92a1f4923f0d0654294339c5d221f1324e82fcd5421354ca4492a8672264a5275967714b2964a106731f44f8ce9926a9d073609224c8bf2026f4e9340ec99274de33daca58b89915b1969d8bd461b27)
(k 8 5 13 0x24419542529274e8a5242a129291274fb2503da843da749596d2ea7c3e8a6d464a1246541ac50b17196242a124e9d03aa45622fd3a95a427d928910fe850809f67aa11255f949404de9d8b96d27d1f4c9cc4e82969e6f13abf8e8f68b13a424a53d839a133512339d2562494589821ed3a6b0a113a48ac4fa7f23a5289d2871d21a8e93f4ae9a4366ab14286339c5c246924aec62df4984cbcee27442a924ed44102a74293ac122ea10275235b928c15394921aa4d2e7614e22c8e9fc2ea7ea742b062e7b2de21c7badaa218ce62576f8489faa2852a3794254f2f1424886f2764f4e8cb43440c244c8bf4e94f49428a198c546b72f1324e94f2339ac67b0f))
(br 100
(k 8 5 14 0x1423bc77c95363bc1bdfb2f4c9cc45d3e2fc6d509fc53a2ca5a160e71787907109a5c3c938ea49e7643e9b0d21b0b15124a73878734fc5d620ff171231fe93250fe1fe2f0f09b2069213622d034986c2d7e9122e1c34b2970f9e89e99d3210b41a44990ce45c40c2e4a8b5f87f10191d5c458d2a74390b12d8b9292527383a172558aa4949295f840afcfa4d8b11021fcea87509231fb2f42c4085fa0cca404fa43c3ecbc8739aa40cb0f8e845e526585a2d32dd1534393e1f4a5aae99548a9cc4e145ab41534d26a61929078488788735cbc1de9ecbcd6734c854a848b032a56a148e0e1029b27f4d87c942466b8089f8381ce635787a663a1370929245a4b3b04c4ca7ecd57e998586527c23add4092b4c9ac4093250885a849f8a8219cc859fd22bf1220e70f979158ea1c3e89ac74835087f4fac62e85)
(k 8 5 13 0x14a0fa9987ac42527d4c87f4ea5edd0dd4c8a10ca374e6997e880a463944c50f356ea665e26426c97a629939b7562c1091a4858a449d10faccd64a2449d10a4ecd6121943f50d32a1428432943553750b6d08321b4f29b0fb488326c4ea1a65aa83e9358f81de933597dae5a914c87d2b43f64a24a96ca62ea103eca64a848252b1939bc5a52d93a462e9d3f8ad10623349a7aa4548a92029d34c744e9351232954a042744c43ba74566523a4ec3ed227448ab441996aa4049145c6d122ad968852524ea6a4f26a20652656ea6516bf14a508a489990c5c4d891116a92c27d3291705b3e9fd432524a45c4a64aa13fc8d7ee1)))
(br 119
(br 110
(k 8 5 12 0x9d26691a6c919175c840b3cad5081857a654d91103c9ac82811318ea16654c85887d35a6444d328322e8692f14a8f9be1687548214f6cf4e99c8aa3a4850210e7e9d59221d5a44490c2d2f17a7d084a1622484289e616c14d86b03cb3d03294e92f24689831ce4a7cc65e650999e65e9b0a78b88889b2b9f488cc6a6fd25e0d672cf41acf29b2b6a70912d4c54d3c856a1e122a44f10a9b97c2d3273085848a727a84d062e1e4274f6a0cf45067b1715554c344e8429ac8bd2d3309678a50e684cf421eb9294f7170a744e1a26c999ccee222b4a9056d06129929ea094111e92a515a1930d4c945529e4568a29cb294e929548505534f52c1f48e9969eb952c86168b)
(k 8 5 13 0x48952e510a44516a5035a16222169f39af4484b10ca54c2dca2c48522d4a1847344d7a1cc4a5257ea1b4b262266133d0bd72839b94908fd9ee4d0b1115a122ad5e85ca2c11d5ca2e428509d26642731325c80eb2548af4e74b72c2cf30f08cc04274e597a12e122a729152b452b950e47c4855297c8c2c4de7b67c2cce2b49081f582794cb945049b7295384b84e6a113da093e4d65e21c45aa42a6029988820537011435544e3a043c36724052f1fa9b4299c45cfd09f350ca9b4490d11335495322249f2462649199e5e9b42822c344d9f489489cd7a2431d090a4a790869f10ea139c2447499a7cf210f8ea850efd1321ce82a90ae47d0d9da16272399117ecbc52dfb4106599884dacaf1d2230b4c88fc44386d68bc350b54a2d5ac9))
(br 114
(k 8 5 13 0x7b1e522ad294a0a651d0dd2b4a95f89926654afc98b765f1112f488c16e94114e29e132f50c142847092550afe3a2e48e94227d227d2643e8399076f50d060b070990add04f34b9280be7320e12918280834928a4bcfa734cb0430456cbe6f416e92528243a645694f4263f2f13247e1226c53e9307a0c15430b14233c5eafc1f67a2f57f237085293a4f5424ed714fc734189f10a4b4faa12742768e733782e483a1a949d458734cd060a13273132a90bf548992a63dafc0fd999d57ea939c440ee5fcbc14eb94fe76524bf0ee63978b197e22eb72f3da16830587899294a11425289929452b757b211335289d4c89d13a2134d51491d04e6996e899508bd13a50d56332f25e2e49ca84419ec4e506294f28b13a25edd5ea6443d4a1f5191ba855093a6fa0c161701)
(k 7 5 10 0x13d24a21d5a21ce74b0cf929454c49f96f54531a9c963a26c91054ca45092254d527392ab682bf19e8a82053eb93f8b91413781fe2f2b39d253b0504ed1fa5a2d5a2827f22a8b149379729d8289b9fc9a86f424f71f25a1cd359bcbd4223a4c9414fc994589fd2e4a1fc84a444fd4b54a2c9787b4bd09508a0914a09ed22739aab57f13)))))
(br 135
(br 78
(br 130
(br 57
(k 8 5 13 0x90bd41eb4997ba497853c25d2791621bafd2282850a489754e13d161d497afcd62647c9622e5cf1f073a850a4c8dea72581e441dcf1f5c9bc1746e292b98b9fcf72b15f56cd6205161ba990a17399632d12264faa722c960ff2b07967c1c8f90d7487e9f5da890e75c87f3887f508e93b562653dc4c405ca14e4ccf4539ec9b0b929eb7391098e8a73d8379fc37b3d634b74884932b17ac8c1d4fa23b550eea7d2422ced328e73b6aa16250bb4e7a4cad72172a1cac5cbb64a2849ba4a790de4584c9e686e517237a5e13784d0492a64f32b1ca1d5727688126cde03bb2c3b936128124a913cd25d22b3351cf211297489abf5966d16fa19439095d1d252cee8128721ac81ee96b9a7d24996e9172644c8f245d73598094932deb0b)
(br 69
(k 8 5 13 0x1722e582488e70e22e4e790cee9239cf597cac375d20fb5b73c4c3d935484821ec7aa6490a4aa7d26570b0dd25e86882f539c73a44979c65639c5fa448ea5e718992502eba57e9105d1bdd26e9c4486770185d7485895ba495c958210b9aa5675484484ea4c9c5ba33c1c4f65124a7ac2c5c8b938c4cdf4b0538f7211c5da7a8a4bd4dd7c90d739960e2ed21ae7898a0cbc5fd24a1b74768fb25112b8c046e901375321c4bfa4d84405cb37202a7ae61685)
(br 63
(k 8 5 13 0xe927a7b07a9bc765b093963617a91722f3974cec1633f33d0d7a82286f196ca3b0c186c748491737ac5d34b065378e99b837ba49dbb4f71309e13b21542ed082e9229091bc92a1af51090fa4f5cbb5623d507139215ba7ad25f20f4728417491440982f91020e921692b937ac4d61722e4e3611ba33e9213ced5cd2c7e8cf13b38ae424acf27a85da14a504f23d0ed9d93dd242494bb41050b170f942d7dbb6f3dcac1d542425419585854393d06022849cc8c50a3aa714195895d2e4709748b17ab2c7a8e93788fd55da4d53b474799b83ed7436ce46ea9479a793b4a47c91d72cdc0cb37749ea1d33726aadc94db27092d26c20cae53b66e8517e7a8a11eaed20ce4861218f8a7b764aed0b11e9230eeb1a4ba4aa955b0bd6970b)
(br 45
(k 7 5 13 0x29c0fab124a81a4b740fa33ce27b409bca68a0ba4e72092583c9c1dd2224a07726a94dee924af540833ca6ed3d4e73ece42521c61a6f6787687a9f56f1e59e7b4893c5c94114ee70e2485baed14e58a1af5208499ea285db258383da846ebe414b6f929baed162f5a4a147a8e93b83e9dc7b3d50acb1021d30d1736117339a48585ea52d6174a04de2c43da449e14af919e498f65387d86bd50b23)
(k 8 5 14 0x2fdda538a537a243e54219e85bb4de7d099142f53e87392ccb29c9b142379ec0f2413dc2d135d03ca4cd6284739e49b0d638a4c3795f7c86f3d65ea7258dd02f53850ce5ba410cfb08e51426ebb6df493d8f5658a706f739da7b898f914253bd6463b4930cbaa9ba7aa4a496c34f4de168514e3a4939d8a19dc936589b0ee891263d4ef39212494da24d32948939bc9c40525196f5a08939ba1616431513a6462fc49a6c899095c961929ee564d596174cb26c408fa7b2565cd7c991e89ba469b1724dd234d996930b13e909196f53b476b3c822461bc77611db6fa49ed0b63)))))
(br 118
(br 137
(k 7 5 11 0x12b1ac911ec50a52959fc3288c9c57e1329d9c5ba8b1337388ec1cfd9d81d9ba1ed435313550cecfe1ac4959e7b1ed2c3a8a51ad12142754986b3f8388fd9a9211c64abf45aa449656109b0a84f65f86b065509ecfe4650d242424e2bf45a146eab62e46f1f237d755317e3748fafce2466424b459292647eabab90fd35d4c1ceb9998e75392e561fc46697291728faf420b3cf673)
(k 8 5 11 0x121266e91d24cce607332ba5fab91491f27f2928b1ece990972dd2524a4f990929494849143f8f54949e7b7487ec9484a4ae90e684ac572a107f4d652267530fea17e90921355212285f329389096e9414fc1c4d329142fd92afca486592892c85d21fa732122863a1525eccd4192ba49aa72528729fc3f8fd1739ac5721dca4875476967f292459ba0eb493889a8509d6934b9293c448753f8a094516a924a09b429d452cea7f50bf57f0b))
(br 124
(k 7 5 11 0x86af416c849ec24e92bf56829c99d34f2cf50b94f5117588a6ccc12e864c69a86a14f2204995fb747a880a1a5d10a388712d9e57a1323c8e5949ac376529b5fc8c2672b4041e692a172845a64a57a83993194ac458a422cb31429e414353d16999aafdbb0b06ecc61a0f30d8e89ea1abdb28914054a39c22d3299b766b13)
(br 133
(k 8 5 13 0x24abd0a56eba43c9359997a26a1e6c2774cb94849ca4ec4314ae59087b24b392a5d224abd1ca1d573210ea6e9ca2064ae926ce60732928ba957229499932ae8e72974b7516ef03bd264a4dc5ec9480951506561332b92cbdca24c77224285ca1bb5992ccc929fc246522459e0ba651e57a1dc7f0f219441245174b3a88906548a2d324f1ba328a6a57314c88124a37a863aa90e5488a18e91d0a11e44565c9502102795e8dd0e53c8dd329dd327374bf445c49a666a0738bd244ccc454c943993335588fd508cf0864be6a9926c504fa1f5fa7f075429199a87eb04818ea2d7ef5)
(k 7 5 11 0x73404ef1ca2a61a4365254d09133138e8296527944dfa1ec52cac658cb3f884a4a811d458b74e62c449562dd2dc8deacf0e25490d848e629ce905b53af5de2647b17a5b0de1cb413dcec9b8087b21b0102f54e7b779cc9a88fa7286c057a8b8990d07d39a8224ec11e67a2f472d04a0c965e294b974bf656e7)))))
(br 92
(br 118
(k 8 5 11 0xfd1fa6b08c99c369f5429111210950d4c50cecf67f03aaa4a5418a56ea2c1d43eac5425483da94a94492f113410a582b751629c3aa4c7b0930ce5d9784f1d3091cc839f4425d26d039c14ce5d3da85232b0e54388305d3e84249e6d1ca26b5599a1ceaa14885885d0a9a7d55ba931ca6e90544a94495ca24e565248352892d25351d282c240c31558a0ae5a792b1d21f60a4394941495ba4eb550fafd39a84fe1d452483a088388a95170b)
(k 8 5 13 0x394394fe44516a511552853922bd738a51d245a66116835ec2dcb010e637444c345e853a4ce986c8dce2f4cb888438856ea841f69e485111f62a484e929f158e9211298aa043a666111aca1c29a75b7c8454ba69ea56ea2e16ef09ab9c2a61642e2a88849b9e6add40873cad7a39c87092b9c88ac72f95a262da1488a260a8c5d0ee9859fc67a2253c36a568085119502e985a2d4afd0b14983c873a49fd4222d7a2460ca313da168704aeba79279492062a8b52829e6fa0c2c3a8fa075454ff0b4387d0fafd42a8447495c24fe2c50a932820eaa18494e9112107910b3b65c054a8b72849b74958fa53862cf72b0e51be161f50b1caa7959cd4219d26850395427d08549a9e560fae585a45cf05))
(br 134
(br 72
(k 7 5 14 0x9b918b114d58cac24cb61263f8a933ac4764b4e684c8deac912b2572f117135eb9c56a4622e261138faf5ce2b4969f4991975717f2f25f2b7abe44f4b1648830a99aa2a92b2626ed0c125e4b49799d627c9f5ea265ca0a5b2516ed898f5076b254e24d360ea4f45994388fe116f5539ce5705)
(br 76
(k 8 5 11 0x1e531193331ce99cecae8f9216669b125649823b4c14284d592a919e851052fdba215da4b9dc4c7c87d5487d408e71f3312263e896b117ea91ea7cb04563b42c5baf999cac448a7958f532d6232464c8d4b4ac3e483969cacb549cc978e51f2653a5261eac9416761eb1725e32642ed1317eb9c97898a14f20cadd5fbe4394f539e423d58305958ad2aae712f3992590bb43057a2b66a30460c7424d7b3142be48e97a76c16268b)
(k 8 5 13 0x89089bb64248471649fc7a913769ce850fa2b46ecac56c24ed25a2123d7a92b769f4fe106f50f273c244accb3f9f40b67f95bb50ab1246256f5256f94281cdce8b0ed958779e4b61943e4e73290526238be4f32b45a141da7f3d8e94e482a1276cf5161fc3be9a749ce4641439b9e56895e87d0ca2da1562a7105388e7408710e2755687697ebd429253e5820ce3e612bd22a848f9998791023ec547ca14b6c191a6c25add19325192214a8a05ba214b6a71923f87ab2656ed498f90ef64a4c8e8f564cec7aa523d592485da1ce98cbc6eafdf32b1ce266ad10a99b75f24952176c4d16a9)))
(br 148
(br 57
(k 8 5 11 0x7c9f43d9d34b075548a10f67d64cac32d421b48992b92b9c7ea0b0b4c88707e99cca991f23f532204fa8b54b747485fa45363b47ca0add1fa82ba4828fa914caf42644c45538a2e6a3e52310e89ccc2f64a43915446430b77885c7426516750bf1631748917157488b1227b1228ad6c4c8bf1324d6a6f91ed1648caddaad03e86eafdf32b42d524d891afc2fcfaa92c41de691165d85834c443487b45be47e869849170b269620a0d243e9fe56f95fab5220794dc8c22e9a7e9de222bd0fa4bccaa96e94b07d1baada4bf64a0dd8eaf456a45d30b0a77c9591f26f244a75ecad32e5)
(br 64
(k 6 5 9 0x1154649e8b6ef20e3a84dbf64ae9152152fd459073f5d2a518226c8494a8b16152be40f9a5a2d4afd3088b44ce93f42169b60bbe2a08b52849b2c4996c44d968b2abe4658e79f88745bf552dd)
(k 8 5 13 0xbf56841a65ca21c770b07d4c8a23b4ea9b10614ae97e9131cb3d7cb2c29d224c899bbc82a6a49dca996e9315eb0449a423748324c99c2c6e9321ca993ecac49906cb7c85fcac5fccdfaa90694d83aa4d521fa1627d7cab439cea2b5f282b942e836c1592ed4896c54892c2d220913eab445d26dd7c8ad15a91162a12164888737a95d224483942325232b769fc53a168a90544d9206d76af44c511859133f498c2cc2e920a6090b3b442e0abd10b49582e53e49e4747e9f33130b75321f4308fb6d1bb312443cb2c7489ca4abd76c1c908bf4885d0e597a644c88ece49189d4c9e2c2712462af91d22462a3943a9315eba4c21e5de455f30b5689cc849ca62610c29cbb47cbbc839224bd3b1fb532425ec2c9e484859e442e2e918aba54a0bf568899c49ea276125652e2652ce5baf91f239e5e1f2e55fbf5528b)))
(br 155
(br 57
(k 8 5 12 0x72c1423a4d6c2996e95af91ba225fa3f450962f942ccc5088b4c899415d20a7a9a64538a70997eaa453d2ea68b76c4c4c8bf29c8284890997c45ca457e82149144d4f2f13db1922b1097a15ba14f2f89aab0917e1bd4e4242e87fa9a448afd768fd4b4bf0a9a6d92ad25a8a90aa108b5fa5e1332f50b942094e2425ea9d1617b334d884cbc53af532dd7ccac829de284bd2b5d21629b2443a4eaa1728b13a47293305136569d21ba9926cad72b3c8283a4c2996eaf6aa0bd82a6c7288132516a90328e944af506648ad325ba9904acde8572820ceae574876c1592a17e8a10d624add778dd2850172a6414f0dd3291cc2bd10e37ab5328b1de5e821d5acf023a2d5abd72a44f30b)
(br 64
(k 7 5 9 0x54a4c8b899a8849b2d0a671520de415094a7f04ccd5214755252a2c116a5142797e824dbab1023d2dba8b85bbc548a92d8a923a42616a13f8a94585529d7a06f54b2c5b0a0c16561e6167f10b6ea2d4ae9)
(k 8 5 12 0x8a8e58e856a4472a1486b123a729825eba4264f2265ba64a2c9a896a84fe1115fdb47f5e8e9111749fd4aed222245da192918985fb94998a574c5c5292b3f864c4d22ed1da8ba2633a0853c445390a48bb44650a4551713978285db138e84cd0a3f844532bf45ab407d3fafea2a115aa5856a2e5ee51823b5224ac5e850c954a8ec5cfe2b4ed14154a64548dea5262bd45ba616fd085d05421ca912224864a8b5044fc91428feb125e2868313122284a53f9cb0b76849ce5858b6910e550837c2c6d222bd529fc216914454a8b74c1430435a9c9317b339584767b330f2dd65837531978dd828c121a64aa887accce1620c33d360933cc44375271799cacb60a195cf4dd262831971d3f8a725f133bd312661c4e55e8488f3152962e1749ca3abf4cab427b11959138e9312233d44e6623a899c45fc44a5a27314cb7516f9)))
(k 8 5 10 0x4ca2cba23a39a2dd242c3d9367377af417a495164d959190f6f97782a90b4d89b39a2c54916a574bf41ac2e9053217542548a908784a84a53f852a66e90e62a4de295d2fd090a3a85242899fb355494af945b7414a14ec945cf74b3f89b0a71ad0a6714b64c24e609322dbacf0d6136b114e35c24e61bafd45b26560a11756285142174dd588a929452c94dda59fc4d51d649cc2158206535afc95b75321ba3e87d1397c9ac9abf548e952a2e16f5))))))
(br 69
(br 153
(br 95
(k 8 5 12 0x9d1ce4a6a64a473929aaa5aed3880e1a9d1eaa2765aed92c1c4097a4d44bceebd4e96b7e84f09efd132265fa654348e961376824c6d224c379c4fd3ba75db1304f09ebd9b93737427983254e8bd28a2babdb7a76022a44dc98985fa155021fa44994814daf4056670eadd32ab40ca695e8245fa406ba990fd32af4245fa75278dd1fb412031d54a75d2494ad02b3389e0ce2b36a649786ea6662232a9888852b426a26aea64cb0d0b4cde261a4434d3212429290d26325a9945ba11390b7444e43250e72789bba46d10c6b530d245dba13c2790cca7738a75db0b)
(br 115
(k 6 5 8 0x3e5da0a29d4a57b2f0569d2fd858a92b49493a3e6aebd9781f2a933c4e3e6f1823749d2b6124dc32b74ab8f2ad0dd728854eb0616ef)
(k 8 5 13 0x10b729da77aa44762e808e53b60e3f4ef8988ab3c74bbe16a51119792f23a1be833715b0911f9bbe49fa5e0faa97cc341be4a11c2a4e26f86c2dda2053715242e6e426522a4cf2970b08fa0d527d86bb428aa9868a0bf4f912f70c362e129435526f8986f2424de4a24b218697492a1a793e616ad77b243f41b837ab89bcf4b5d5c529e496f94fca094b101506d62b6ab377cc7c86840bf50d64827b458baa5f2ef8985289d60ba422b551531704c94b292534132cddd2262991524ec85f2cf07cc943e64a72ca44c45760c35323e54a1829b12537aa4ab8de4a4472aa949bc9e9d161948472874d5ca96420c2650455494a29632832761d4a9296ae253258c95b4b8991d12937a74c108e104e645dda19552b90ca238f2ae88e9948320552a574bbe16dd)))
(k 7 5 11 0x7690d56b2507252869296e8fd4560a172e939c415da39ced0bd74a069213aed92afe0f2b00a2fd52ae5da7793b14b86bb42a43b696ad86bbd924444e94727bb48690d88a3aef6e8ad1527d1328684f044d2e62fd09342c253aed5f827ae42757e25b3ba589d1bb0942841ae62aed04754ab98a85ca6e7927ba60b13))
(br 147
(br 63
(br 133
(br 122
(k 7 5 10 0x12319e28307aa8ad94b242053e24a494df494eb7472ba43e95a5547d25aad4988150836944929744a4fa6929e749833f64a1a6123e46eac4949a4de4311d22f297490d1bdfa174fd92d2d3abf21a4a4fa212494de41ac46ea1ac14f82727d7cca542529250fa1f652a1125289252e92542486bf24a8e94b839bd3b05)
(k 8 5 11 0x58c95050773eaf48299ea112b278653c892ac4408812aafe929d2024b56214283404b16e8b90b942a846e9729d0b926e37a743a882a1398fd0b0c06737b1721bd3a1047e9d54273a09f42e4a08eaa17ec260ae5149394cb3a94a80839b950991937434bd23a3f509aa85ebf64a9d5f89d1355c93a810794f8814ea942f53e4ec05ba12b9ba944dcea95a74a7853e1a9d5f8bd23a2822b5fa748b170609d562729351066d395421ca9f0f289528bf172e521a36c5c4346d8bd2c8b8890ec8a734e9bc285ca5e849d040f2814fb74bd5c94712b9bc74958aacde3b414ec260ae9))
(k 8 5 13 0xb913af91c213ae57c8e210d2d881498bd4ebe64abf1ea4961ac913e093afbd64b05016d3b5f829537a8b91eb4b1ea1cab941c9676cb1490c994b2dea13af50e92d8a5292f5a5b3c7c89d13a72ceccb7a9f68221ae917e65b94a4996f584c8ca086f283372e53a1227b5f8a9b2c3797e7b508a53746e8a582a845089d6e8a10a744a9495822a4ca28ce9629e6e4acde9d82d041baa5095c25421acde9d82ac5d20913dab42949d3da8414235a6f5f0df074ec144087b0fa8b8b12fe4b5f4eb75f313))
(br 133
(br 130
(k 8 5 12 0x86af42892584a6c7a9f2728f52122c5cab937a84738e7a88e70a16ea02e59b84e5cebd86a6417cea4752b3d46d408e5256e722e5148386bd50a1ea728da448dd3d50a6f5089bc246e9bd36202bd202e5065418834adcedd1ba05f41c34ddb5bd532c10834346490d918cf419f5ea2727d5e8a12e4509075cd044ad721b5d3090bd80a1a9972a448692f7492547d422043a5026d265ba0576eb3c3e68295874cacf29f9b8f51ea74c24749ba99918328993bc7c4369a24a6ea66561dc7d0e2993ca7dce44c36b749ba4a26e6d6ea6c23a5f1950a1077a91774965023a512c10ca44ae4de9d)
(k 8 5 11 0xad13274bd4589213a4b13a81f44b5f3373cb0532e509f2658208392952609f41f68a8558b2472826ca220dd29f5e872ae4304a14c97b250995ecc47293a195330d0752643ca7d3ae97eb9c3d5021eac11f2bd4283e8f53aa0c3e62e324ea85508589bc7aa043a8f99087d1eb23978f967a15360f558b3ca484d944f2851454d5fa0f7251e5f224ab17aa053a0eae907797b9460813e52c121a37cbdca20dd2fd1061e433e26831066b5ebe41bd292e94d3e44ed047c953291828358bd532dd))
(k 8 5 11 0x222e5099a7d921ea2e4df5f82870abe282e57cd2454c9e99c957f2b0e9828a10ad4fb25ea0f6b972882a7c27afcd63a47c8bf4db96660c97aa029b67c8c17e915686f4dc379425cc153a0929ed22bf2f421acf82a749784f33d2b4c8569ed3add7c8538d7051220f7054eb3dd31322210abd4466226a9d375118682fcd627cbfa3a6e020bd3e4434f997d1c3288937c7d3a7b899531330d09d5fc4c8aa3a4d67a3757efd17e4745e9456e89f5c8dd09f3dae6827d0e2515ba998fc1656e7)))
(k 0 0 0 0x0)))))
(br 101
(br 135
(br 124
(br 69
(k 8 5 13 0x5d26e790794ce0c56a9eb5c7ca7115569526e8c52660a10ac50856ea64f29307929d8a0f253b1490a967a264a53687aaa4a53e8848a582898a945486552a9e2f216e8a5324564c58b8729418ac5c54b3cbb2108bab62a132c50991331139ab5ca22f216e9e41368d6288d4c87939472a0d4b059b84ca340266132b4286145d4b3d6e9e5ff43143185174c93110d38a2e27a655a529311fb3745507b5832b75261923766e266123750d98c5c72931628c533c9e264c233e2a790f218a4c9e5ba1e61a939e9014365f3314a2647ea52a53c8ad13531838961aecd652a926a828b0d2d379493799a942a32b39893263378e8ad1612092665948215530d0e329af871234a594b292536b7fa65bb13)
(br 57
(br 76
(k 7 5 10 0x651420aaa1898790ba3c98c3c9dd0ac50f24358aef10d578ca213136289b87d9492995c241f4fe8fabe0a1031327a26c77989e442cee23b2f0f33d1179ecdd430942b748485067b2f25affb18a92350511a9aa5a3fceeb18588d0fa6ec24b584f552b17fcb686f512f48686999217a846a865608f9798c486864f453d0dbb1714e4bed652e672b9b91747c1e55a082d3ca67114b38c25516ecae52e5)
(k 8 5 12 0xf51154da341032b21263445360773ca6d1ac509124c3f9067104766e7d49a143b8932062e8d7a9330194b4ee539fdbab110a57a2614e6710b8b88f649f410ab18ba35ea11e404bb2f72895ca44a43e994ee2c49395ccc9788f0e53291263a188995a9c29b2d7a88f1434793323a5d49cbdcb176eaa40a79ac4d3d22626f13b4a7b09235fa1b497909369138eda447642ef6292b1378f8a70da27c24ff050c624c4f3fb141767a175173193d4cc84cac41517209bd02856e88d22e4ac7e9f4a19fc8586f40a144f8285918c3190c53a04f33772a84588f214e4d0e52c9e4a229c97d0cc624cb118b2f395c20dd1e54e4249129e26636788d0f24f522a71624bd09b59fa938b846bd41632d1e656a70636ec2442479a1c5dfe11ab144c70cce1a0a950a4c3ca2a4bc631dc97ccdca910912c4fa262e51ad1354a3652ad))
(br 63
(k 8 5 13 0x509232920c568ff09cc15ba23dea7758a4c2862624489a8652284ad15af5063a1890ab6522a51ee53ed0420c435267d58893568e51cb431134789bd0c9bc4c9f5d18a20a8f246816ed2c588b144d1e44c6f40a15430926e4f432a0a896e8910ad4898c4283c9233d318a1708918688d94cfe46284c52b626a706e8f5a6bfc5886eac542184f383498589314e67add1621619e9633f418b146bd44f4e509ccacfb056eca43d67e0dd9fa148627edd27e18a776e9c49fa12f5a5c36461eb2115a42deb370819e811a7741bd562ffa183fd423c8a11e502c50ffae84f2132b8287d4e481628a121b0942b762699)
(br 87
(k 7 5 10 0xbb414562e1cb1741ccc99c4c0c577ccd061eb1706e9ae2e39507330c71347cdc5882a4c72b4c858bbca922a16c5391a2677468989ba3b9533344d1e132a5315032909b24454a6646256998994b1baa931470c56670d)
(k 8 5 13 0x4344d87713d0b240d85420badd52c5d1f331094d8791fe3fe129b0a19ea122c4fa8fa198c11e7d52836a3d42830813d933478a52862b652e508f508a15287756c54f22470d07714f0d9190b53506f558a44434de1f472a9d1e0e58b91791cf411a3ebd4b087d47b7462b141aa424e5620c36a4dc220c12cda938b810562934092b3d4126817aac429d8a2354a24d624fc45c9395917919e5bb3d14f137f88144c3cab41944149ac61a394869ff151234ce1a45c91c3491852c5e873d7aac43f543134882461b2344c91a266b0dd204c63846e9b6561bb211bab18b8409bb171bb130cab199a4c528dd8589cc5c9bcce7a07d45c7746b747090b2427fd0e2ef558a0d5267)))))
(br 119
(k 8 5 12 0x126b11ea142adccdfa2747e9e51a8926244943908932867b58c74aca367a87b1361f4ad3dd2ca6926a986c8c1427b7292386845a648aa46a92de46cd6a527e48e1ac910d7294a3168279908931ec4295b0d0913e82a4ca6742bd562e107eaa454a4e762d64622aad081a091546ad4ae8b98aa94f216a24d5b434fe421238aa949da6eb5748b558c44215235084786f40a858a174a11929b5a8253234d9e55a1291e69a2d646812869aa52287314a4eec94e85088d98a8f449cd3208ad3e532315294a0c5a8f611f1541abd4a4444eab429452a46b588c7419481338f64982345aa76631b91bd43692524a20d53332b65207d54abd1e2b57315588a514a9d08354c749487d5784469aaf5ac5450d3a918a12a62a0ee831022a53a6752b95d30b)
(br 114
(br 130
(k 8 5 13 0x1071372321a26646e910216a4f5074312f25f4125f3d42c6e0222d2323c1dd0645a05d2a510b0fa0fadd74cacac893d65ba0facf1021ec7d3ccf51d74d0ce621b1d117428cf41ce679121040a432b39ca4fa0e290cae12dd49846c5c1f6a245e4ee991a7441c849ed3a27441c40c75068b52ae428737057374f27ec6cc60f62ba655c9439bba49a8a0ae51ba7c048e91b172e9a187349a473d8b9090409f60f412921ee829324622a7f498b92b28bc542767add39ba656a1)
(k 8 5 14 0x46c4fe372311b9189d1ba8f19e991431334f3b93550e2ea585c840c68f5291b50847a948da852246c8f5488f0f2e14e886a648aa3d5e50c2643ea9666e1237114594319e0a1c5d3b356ec2c4684cad5ba8dc444c8279ed3a13b1750b84e72f2321168308cc5ce69d0e6ad9493b04f4e8b952ca446c4f50d05c22024ea82a513a52ca67afd1234c94a11a4cc2c39a4c3867f2315e09d49c5c39a640e6999a84ea4e2ecf4687323a9d047a64e70b5a9765e1322963b43434a1a4648ca56ea744b54ae190bd4508f54e8f513b414c8833f47ea754a2a646266107437acde3a073468299e5033311626c7713a4b99a965226e9084eb3e8299242ac921a0a9423c50952838b852a85731d11719e33cdd1f502734e9270ee8352ca6164bc6e91552cce22e9))
(br 122
(br 84
(k 8 5 12 0x274ff23216294454fae1117265fe9dc7419c4ca3e2e117659dcf50627b171c2235fe8b42d261ff2114e20d3224c1b6c280cf59270cfc14f1b2c2a696d1b17919ac3888b0e691469231022ba0d4a0eea51128d8e931246a508d41aa22bd1e4ec5e16e9117479c22350712b858991213f9f446e168fa1b74e61327704ca3e371727650cee8bb844c84796c468fa8d99c8db7414a5b9b8dd8dd0e2f0b4189d12245d1a5b037a34b6a713224636631218d88d8b84c9fe7e8391813f7f8e7174693a5112b154e62c2ff339174689ac2c7f4eb7526b1)
(k 8 5 13 0x9924eaf02369b1958a443d89167849d629119e93867ac522af4189d2646e89d26c2c4c8b51353acf39d0c4289114e8533841abc858d88d11aa72964295d0a6a5386c27b4ec8c488855893a19e991bab10996ea74e6930dd9b88d7f86e91a479d84091e990dd2960b1b1924c8c5265023248d9581ad1a854ea4ee633c2759e49d84528a567926137ad9ba9919e205ba9d0f6a5aec144554a11a734eba6863fc7fcac7b14a7f867a644567a0aeff67a96768313a930ee1854a6e9c21baa51ba9d67d0e428b2760cf4cced1620a2046758c5c1fd62c90fe0714284ea14ba8d45ced2609358a449d09164c2407b82ac493a353ab5053a58b516a859f95e9913a2349d24cfe1ac35c5d5e053cfd0948b24b51324e9c35d2789aa7b179388d132b50b59fa433d42a06470d))
(br 116
(k 8 5 13 0x226995abfc20aff4cc99889374e6995a933132829055a882b3d1a734e80f35d1f5fe2e62b431292752280ccd4a0fd4eb747ec94112af4689324e236732311a508993c909a19cd3b050919dd3a29c533384de161f46f1373790e66fd09e8df3741c155e0b629cf29d1ba282fd99a2c9ea540c5c5893a1169916248c408f53a44c3ca04b1399d4162dd8989d91916b57f86eac49c99f13013d3ab1a5c8c4695e5643c9256ec4c45e4f234ea041027349877236268b82c3452845e42dd85847a342351f3f2d6221161dd0645c20517191062051345c75baa50b18c92b08d458b139a9c20cfa0e71195a427f969231cc91d361ab57f92b554a088b262837f89ba0e16a514a283379987f90250c4d339fc75faa9)
(k 7 5 10 0x4148993a276024c489c862a8b162a91225689b20a772574b2a53a0e654916a78988290a770da1364cc8ceec53c89941c344e8a549452a2e2e13a93828ad27652e6a4ecf29d1224dc9fa770d4991547413aa767cd4e645818d1241e574122a5051b44824d37209fe7f1d50aa626fd))))))
(br 141
(br 119
(br 145
(k 7 5 10 0x4fd6a9d13a6b101509252024554ab56798c028c2dea8d5887fac446616e5508630859e91d12985bd562a91ea2488bbfc54c467a1423ebfc1f5524dec6f558c554a830da18e2a4e9339e86d1922362b3d3c87f992b51018e8633e8f55aa1642494b511a24af55ac55629b02a5628d3b94122a4e89fce532b53585ac553f4d901123153187aa7c4d91586ccc0faf545521a7c2d06af)
(br 65
(k 8 5 11 0x58d0deac9212245da99c643fd424447aac552b513b998c9285da0cab50b18ca445aaa6221adfe13ec90677fad44696aa90f2a110a3fd6ab1989b45489eb250a13243b25ea0918cbf426516264e6ff0ea4850aa17683f5169f116992127ea858a22ca90c6508e687222043a0bfc43c2dda243090e6ff509e56a89087508769e485942875a8318a9858a1a0ad4468797fc645a8a947abd6315216404c186d233359ebfc2490f0b5a90b18d0a16b3d1ea3d632b15488ac04454f2ff1da88846cf5217fc65162a4589012330b32c555ea5)
(k 8 5 13 0x12922b674dc8691522f0d76838aa437ced928b067c742b5233926cde579371123b59e3fe722844c95a8b42b242951643843a84b64266eb5a198c1faa922a67ab68210d97b3e6626667ab4a9836cc65e9d76885a6719232266426d0e13c885a450e8908597533978632250f155090b29743121508274919abb443916c5208a90ae997a9b44f5fa858908f2ed0999891ef50eda9bf6964044290efd0f30b37a244a51a22d5224298a1a7926284a1a99769194242250efd26e48616a9c353a085279e42653a8756b3d922668f18c087a9d2dfe6d13719d0e2232d27a4e9092c92f42e42ed3ca24284c699846a3cd611486bb5113c8a143c545544b49ec74ba8f54838a3c408ce8710b869094345954dda794e887071459e426f0d404ca1ad128f4cb3d6a73)))
(br 114
(k 7 5 10 0x4d99f2320a8fa0c2660a3b44553f05419fc4bd427aa0a0a0a656b01678b98a9265eb2f1361413e96d434ec15ba731da3844f5424cb3e46464466a6ed1422d533214185298c294b576a0d16264485330b19f1d3840fa2d4a24c59f53a584cad42790ea19ebb4e628416a9d264ef0b08b08b4c9fe9e0f25c9fd3e0ff4f2825ca7c2d4ff3bb1a0c5ac8e0b07)
(br 122
(k 8 5 13 0xed0458feaf37b7422e2c552c90b1549dadda99cc2661a6e91d1231722a215629f2a627c3088d39c5d62a96489f4342346596c5e0a831c227c54ac505162e10d62a4e1418e190d3d5f2310618d0a4a4b5414a993a53b74e60a720e97530e60ba9920a2335342a95072145891b242160a4159203eac69f213fa0d3e0a5b244c9318bb74e64843384ed1a6754dbb17418236633548490d3c11b1729e7a67919ac264fe16a7f2d91522edd047b76a74b3987f4846ea643b87f9fad410a8d33c5d06b154bfc215054189d132dd548b513add20aaf08a9436ea3d62a9054a945793ea9cb40cf4f54b7562294af27e0a838b8b108f20483a7d535889f82a0c97c8e1b0b)
(k 8 5 12 0x454a90cf39d2c8bc1422ccf4e88b26e37a85531318a1069f1153eaa5420429f542045aa4e74b56bf4107214fb159213a296428b01f64245e86a50c59a9fd069f82bfc3f89941a264cc10eb5398af41c2e3225e219e439a0eb10833f92f1ac3fcace613c730735ace439c2d629914b2e73339a269d6e8af2964e99f138294b4141baa541cc4a59ba82c1c6e94b9f82244c9e6a64fc8ea7eb589d2c16b314c9314654a837fc849789d82815e733cd4c15a51a98919ec64a9b750583c35160b610ac98398c96a0a4157222ac94161a22b051928ac3498c84528ea8288ac1572af8593126a4d573052431916250e0a20a2e9b6427f7fa0d3eed))))
(br 87
(br 137
(k 8 5 11 0x992c32111a0fb3745ccc4948d45822917334cc34388633e92b12f99cd51a14436a35424943ed5c1987d92ccd327311226673a589951c26e8b44cfc2a5174b11629464d144c91a2962337448a53bccc668f086a2d6a11b0d21b116e80e6a99aa351d42dfa14a0e6cf40d2c1ec996ec360ae913214b4cc8498ac4a5a2a91648996e8a8ac60a26e99d74425234b04c9ba735ac843753248a0b0d4587314a2b62a6311a4891ec92ae57d6b9984851ea5ae890a950d13273a5b75f2ed)
(br 133
(br 65
(k 7 5 11 0x11932c549c88f8aad47796a3bca29d85ca632d465278bbb4779479687727c39c24434733b93f15aba4ef514a7c8a13942ea1ab508f8aa95de49423ce72d10d5a86d52c65db210da3f50229452bbc949dc77cdd6a0e5998ed8aa34948b150ad4455ea23ddaa58cba4529572472707aad502a53b8b12c63e9623147d938c52c4c2810fa7484662b351132776ae53f05)
(k 8 5 14 0x8108177a3c3a476cddde9b1319087726e8f2428976b242941131774cdd1e294ef40ad435a4211a82b964e3d6a613a2a53222a8d2dd3c589294569e9b77927172133055096315ac97aa7c2d666102b590bbc87230e5b187d1de7aad5021d433d92814d91912bb1bd419f338cba51a3944c62e77bb423c2c472ba6668d30c6423c8d08d54ac5ea1ea4d47cac51b1776b243a61a4a48d23c83c84e9729deb503b4f29990899ab81930d4cc8474cacef9991ee61eaa90a196be425ab1132e595d8c3e8e52628cc5dda465d21da991d32b072a0474aa51a1d3294cc5ee7333784d9273e423592a97aac445666266993956a3b48bbf42241be2e54a36671550ba66e2521d2b514f749274bee72b72d8e0a73))
(br 119
(k 8 5 14 0x324817e854cfe1a8318a2656a22a889e55a4741e4e688ad51238603431623a51522a2d475a0c248ac35da28458c75011930d70921204c97cccc326127c9630b53261343318e144462a2a316424cd1164be4e72b1061cd15a18a10ea13774d4ce73111d2c66e23d6b1508aa3542fd08aac56b0d14a40542e10b18684d4e6a6bf512c910620d022431539858a344f4a14091ec564be6671703d5628d26688a05f2153211153cae6024948aad416ab19f8b54d87d2b48d20d522c62b3303cb152d6483b94d1522ab1468331f24da35325656a16a4cc84e1a6870cb4b592d2e1b23)
(k 8 5 13 0xdeed10d7685aa048fa1a285730572a0cb186f6e8f90a12a74b7cac5052a71f39cac708a0b85fa1d4244b69d0dd2e69a8b16a13ab535b94488e124470a748b3c9623949d1ca9108358b746488d5889d325234b8b865244099399dd62dd3ec35da3952932462929092d2ea695a834539b75f33324e42462ccc50882cf54a20aa120a8d1435372a05f22ce486a66b192a9242e10cf4188da285aa0a434e88bc85c34b1522344da74e172858c24414f6b586c9deb23))))
(br 69
(br 153
(k 8 5 11 0x8ea2e80a9498a2a4c44ea7b3f7e815e6e9d1d2a923a0eee98bbf59e8d23a1c5324761a25e9d13b6b242455318bc35dab519e4f456d6ccf8b8854c4274facf8491d3f60215b090fda28fd23cad62c5df21522b58af925ecf0713e5531f86b248a90d21add7489d4544bd3247d4b4ead413b17b2929a0b74aebf5da26e0a533cde3e2af551570a3419bc7cde27e650e66f2a44fc664dcdea547b75f313088c05ca294869225291514a875c8732142e90f4b44d3a8d7684be5215d34c65314e8388718ca75ca4f427d2e1aed5a9111118ba1aed2a661cde6794b2788bd148f99f4b0cfa9c851395867c854524329a0be5bb07)
(k 8 5 12 0x20215b094059343111648c949cac0ad76d2c21a87a5b75263b48b8a98c88cd8e5ae90b5748a50cfa9ad5ea232a576c85061e4dd958611d2a91d280c74978a9375d31105690aed64829dda855a898c5c30ba42b50af96ec2437483a587ca62799bc5686ff0dd499061e657071fe215da09929e5aff14e29ca99ff21436964f447c250a15b0d8abb56a29c434668f08e3f51553bfc7fa6e14e4fa587fa6ead8abb59214a4b552152633fbfcb0a0e23e122829d90898c249986bb4479353fd5a4944dc825111211f17b0a0451ebf31117a29174091f2154898bfc8bcdc7fa1c51d1f2152be5bb13))
(k 8 5 14 0x1d28a886a64375d2a91ba0ed6edce1a45444c15729f4189926a9cc145ca1a4240999aa7e6ee516b0d82ba4235322d61a2c4206ae994360a16239454a75328d2d5d2f591893099728a9c348290576ae53e0b57a8f54fc341729f82b9676831055c84ea7c264e190b941ed6a296c984c35eb23839051114ca0b2308d24a4cb75d2810b9434fd74aa6260dd089cbcd6b7c153ae90e941bd454ebe1334b9789793add20e16374375db4b89913089a760a2664a49bc16269d6eba4828993244ead616f540c344dc4b429e6a9d67b2626216b50cf26616dd26a13a4d502dd85bf5d214911f374bd6274c2deaa9105297538f9534452f9993712f838993d59eb50f597917142549411dd3283067d05374083ea35524d542fd74b742846ea650610720572a120e958cfc3a744ca0ec70585b94e727)))))
(br 133
(br 73
(br 135
(br 69
(k 8 5 13 0x1051ca3f4f540b043a66e3a652bd1821d3375ea24828c1949331fa7ca67298a8235f20f3374491ce6c50f95e8f5428432fc42b058a3149ba0ac91fe3bafd12992a4415923bc4850595be47e9ea60a158a5fa742e9d2739373d521648fd454448ff8abb4f50f58abe57ead0754555a26a8909ad057b15275da2f4ed08976d2c77c54f213a60c15151228cbb48abbd1ab90f91f32938885ac951444f53e57e4548a9d48aa24156522aabd98985d20959cddf299085c99476ba4212c538c144ad7350e424a5d20d3211c6baef1f23b57e556421cf2182a153a414ad0f9949353e5fe40afc958e95690544832c1443ab4762975b20b2b3b8e9779cc11da991d7e11132c7512854c87e9dab90ee39d64989121db2545498c7572e9252449295cc8552dd)
(br 119
(k 8 5 11 0x54c5454b74308ad225da152ed6e9cc3e8f51ea91308569b50a4e454bd494c96b21848e9ba8122aaf5cac47c95a1cdba0dd92dbc54879264e6774e8dd9485b0fa4c9cc4c90914c994ed841f24e4fa734eca58a085a6b9462a241f4f31513a256858492903a9034da1c249aa871739b7573211da6e8474e67b12939b75ca1daa915a45d52730ed46abe2a1e53924b312243c9329d05b1128f2c919263256eaa57ae9)
(br 139
(br 110
(k 8 5 12 0xa11ea8111e850fd948e54084857b2d3951ea91020e2814294f54a744c57a548fd948a118a6b0f954ca502204a94e99c2c51e2e458985d23a57a275524d5ca274a4a8610e6ee90b62b4f6ae876ac62a1c46554d3c5891e408b18aafc928f27c82c4c25e9533774d2c622f47eca4264a95ea3c2c57e8115a39552b92e9fc4284ea3c76ac55212d58bd5057c90904ea85daa9266e55c828a5321084cde02991317c8e580aa57a73)
(k 8 5 12 0xa9109449f24de2aad152153153fae4276422e553191722e53a4842c51e5caa62b25142284c115e0ab1539ae60a4e95211260bf427582306972509d60c157ae90c53a6568c883132475428f09d3cbb64a3047c98353808af1cc3e9db1515ec15cb94398589cd521848aa3441bf4958f915ec125637b58a13a5fb5340943050983379688510b43989b457836a8582e510a174fe112c91f24de2a8d57a0458aa51e0b1988730e68f97be440b053af5))
(br 149
(k 8 5 11 0x1fc991da9b9322656223c84cde0af5105589322644cc147f3990520a4ca050add1328a95e1413eca4285f26ea64e6142535baf99087f121389ba85132494af4d846abcfa8120a578b110538a34a118a3d8221285252fd0e68abb44e949204b62c5231ec84b74e657c1572e51ea76847bb6423b56225efd1156e8dd1ce5eed5caa44c90a5484253a7917305172304ba424305ba993ccbdca1254e9e44ea6f050a96e8b91ba993ccbc3fdba4255a4e842c2499274febf7690926e5cbf457a1305099308ed1642bcf6b9399e44944e96491c24febf0ed264fe132ad398ed54b75d2bd)
(k 8 5 11 0x12912d43bd4448b17aa042858211ac11eab1579731413ec8456902b939b94495da588ad374ed2bd72a91ca7c894c8dba26edd20206d4cce5eaf95f8ac9eaf91eae5588bd0e574a34729eac13e55e394a10bd1324db9602395eb2329e3a4b1a1876ae5521db2126ee95eb749684cc860221deaf9398ec729055e9292423fdd2bd549013944960a74af4405f21eaf99c8f4375da4caa53a0f3191ea80be47aa02948465db155cb943257a1f480a6482ae5ba3d490c05f29d0ba43892ca432992bd308749947ab2532a9398749db211fe6e92524a3fca32324add2466ec85d2bd0fa2b62a6e858944dd5cb942fd322666225a4b6868f7abe4fe77)))))
(br 87
(br 130
(k 8 5 13 0x749ea39d332724ef9172e5073a664e212c97c9ca6d04d96c84b05d2bd26e8682f9073e9cd724e852d1919572837288d0c130c9dea31462a0c49dea7c9cb4b18a9d08d7a9f3370e5968c11e47cc4e4f0d3683a61a89a0c1828fb087dc39072e507631157684190944b05d34b5ec5c0e21acf2235122e506e93d45c88d3c9862e0799ba4a20c89b7ba411b1574d5c2534f7ac8e123a4831068c846c662a23430a0e0eb92422457289768f91d2732462469639c34419154dd6122b2173b149390d76b2483849d0707748e50f2910f286ac5da14435a249c92158921a5c1dceb93ea7c404e9469924348aa342447146bd58a0ed648715e9cc3b6274b17b372264b4e744ce70d44842682ed107398e2454ca41c6576a35728b)
(k 8 5 13 0x2c4f50b13ebbc8a87d748bd0a95eba5ca45c8bac5ea2970d23c0754f9e696454a989ae5da22a813b476c4c455da791da7aac48387d4cdca11ee560ba51b192663e62e212f9ab87d588ad2461e52939b164241c5ea248385f8bd2c86a0c8ba2a1b663371074566224abd30884cc49b9865e434abc4c41a3e426b09b41e4a2644ca4492c861a791de1943e64a7d8bac5da10d038be4c28f8b90d1028f0f692ca4fab17ab249088aba51a395623948cbbdda4cc8a83ec5666ef13efd1152628accdde7e94652225150ed8691522b5777c4ca6845a1a89629234e95749c4e9e4274f34d809db213a8768ed86c4c839db2130532e7))
(br 147
(br 63
(k 8 5 11 0x3a41ca9f749634f162394bd74c247e880c8dca1cab113f377689f1d2e560a8427e4a86829f4b92c5c9491792bd562c91ca256234959e53ee97e84fcc41ca7ba6ae5dae710d83823df3391f286c1dea2347c9cf2b45c3690d4fa0c4f8990da8f72a858220c86bb43b53a48c1847783a0d32e95e90d0f284a7c3c91720f0d4fa744eaf44ad82e70bd8a90d83bb42469f419231de1a4551d959614e45093f41272ed83b957305065769ea1ea74a66468a89906d8b93ae914184a2a608b1274ba2749986bd502274811824e840d05328f11796a120ef394eca4a58a12892d4c8a12744ea1b17264daed7c90743484ab484d7440a522131121261568929b43b65707213234eba57abf)
(k 8 5 12 0xad848ee41cc520eb1828f91f277125a5c5d4245c9922eb1086d2e2eed64cbc8b8b1162e5a58a99b9172273708d54bd5923e47ac5c5e9ca0e94caf4929ea2661a6d8b889be4ef4b030656995ecde0a22a41582e51da4caa5ce8f202175ea1ca7ac25d21cac11ca7d22e41c95cdceaed50892d2c1ee5ebd15a1f652f5648e921a3b642262ed1fac1749d474ca5ce1419bbe47a983170595cbb41155cba44a5f2f51cb070c54e8ed41d73252d9cf6313a275ea41c4dba5ca1eb3784c8e0a9f))
(k 8 5 13 0x3b4c9083ca5f2768ed648a9c05cf211ba5e864bb51213176b7572790fa1725ed0c991ca4de560b2cde52bd0891de96993085ec7552e9054c35725dc774dd7b136ebfc0f2f96484eb14e97385d11c2d9cf4d15a11eaee96e81cdba3ba748988a9d5d2ad22a6488a8b92b4e6471ddbb5721bbc1ba1ae029d3fe6a31442a7642234bd172ad20e3b82e4eadd0b96e9dd5a610756e886a357315748ff09d3b90c3fc6b428b98a8dc36907374c22e438a6a4dc9b9c5baad8a886ab46ea744f82f6aaad8aae4b6173153744e9ba4561a473bdbddabf))))
(br 57
(br 130
(br 135
(k 7 5 10 0x3947abe4496c6dd0dd1baf9628dd4a480cdd7a1332126a97941a5a7447e6a3b642405cb1b1d292ca6c645423deaf908f9a87ccd6d272b74908dd7c91d23dcb5b23a8d8f564875374485bb554eb3e868b1ba4d5f23e58a9b874d24f9037a428ba4b7474c8e532b)
(br 147
(k 7 5 9 0x7e86f0a2796084cb05ba9f14f394de3951e3746eb94204fa20c7aabe52f93b86d3951f2bc39d7a8f958f5494a0a6add0ed929cb1b1f216b358f9357aca53f63086ba4f510d7c9be5e434f56792f13525a79236bd80b948094d849457c8b586bd42350d5a8c1183015eba53f23)
(k 8 5 13 0xf905e91e6e0f3375069a748ed4844a5d2e5a1a2c7c8b11e4a120ee717a45652e9a1a469f1d286a424f8748e98aa7c749dabda180fc46cd6129f91d5c838f5495f24948c92d465ca7c90190d14a194550c739c6da1d31fa4a4b294591f4849693517b214b4e36d123aba3f49282464c5a788d1d2bd0e5749eab511574d74e250448cfb4fa4a4b294f8f539c83a3e18b1548e9f4925291c96576322a768c111b2325f397a8dd2326ebb57a2bc83a7cbd24a22dbaed9085793ef529e57bb45ac8e1a48d013742644e69e8b80b0417b0145b3dcb1b)))
(br 94
(k 8 5 13 0x2247d0fa50533232464ce1a4ce5ac9266051aa99e46b5236494c2456663bd1921b335abb44564658e660ef357688f13eed93b7411eed5a84b493945da7104fc8e4f017392f1ca7c89f23ddb276e9250c180843d1e7176ad48d93587a4e0d2a2a15f227c2935387a3ddadd27c843fd255a8988650faa18ce52ff6e84c6aa0cf5594b75061da830b62250613199bbe3220c92aaaefa5ad446890ad512404fd52c8c8efa5d1e62e75789d25692889202a2a4a999887148d3ae726add09d3888941883374ee3043d8c14f89e109a7b74ef5380ad64e2d41328f2326ea256a4f2622663abf42bbfd29418a1a256a4cc98bfd296ea2c9288f1ba819991d9c86194bbc7e96a2764a287554949d9184a4ca99071405ca8d6792b2aa4795594ccc262ff4a532b56e9de1ee9)
(br 116
(k 7 5 10 0x3bd4116b191ca1f5022d5eb271623f45545486ad51a510ef46877a34516e96a21ab55790d13e72bf64f2909d1019aa444760f6772877a3477a745883eccc274e2e546abe3224aa189d0da13b41468eea645b961e1f58b50c7e929162495034172c9c0de8194a2dbacf)
(br 88
(k 7 5 11 0x3b43e8c1938ad9abd47684c9dd15192264775ac9c5a9331b7ac342567d2351504ec952da9d2c5089b9f5932719e4c94d40c3dea06f92827c94dacf1da7ac3dbaf90f55a9230654cbd5ba25a93bd44ca4a1434689d3ad4deb0f049e4af537b759ee5)
(br 144
(k 8 5 12 0x83106c511622c894c92724f53099459e58b010c518a2d55a9925a41c7e368784eb744369a9980b9462a020c13ca654243c4e9442c2814eca4263274a4999e53acf6ebe46082dad4408408dcb6dd0dd33d9212d72b053279b18dd4a456a64182e5182dda7d043a8894c94b3cad64626494b94444995a81d6232356b255e374991118da5323878a114f678f933d5ac90f218246d0d91a6592b52b24a5820d56767856b3c67b2636dd99bbc988ff1bb53087b755a7945877cc532ed)
(k 8 5 13 0xc908d91cd42656b0d10d4cbb4132c587992103291094ca15baf91411ba990ceb5918869bb23296c199bbc94891649fe24a1dd333176845c3d1f05be932d8ec1d0d0a16e88b3a8dd6789f07d09e8d94b7582fd3b5ca12d4ca84a68c594c3ced18a1964a27c40b3e4e1f462a2c45cc61edd7c8dd1ba8aa124c440d145a9594c5330d6488ca5ae51425a95b15a0931435db1b15a264e52368cb75834d0dd998acb7532102dd2630d948dd1f34d0fa6e8c29960c95de48c949327727c8492b3bc3c43532ed0ad132b5199191830d37840c54a4902dd3b4648755a83bad5323b467b26670d8dbbe5e79))))))
(br 69
(br 65
(k 8 5 12 0x18a11dba90a642375b33afc1fb356786eb965212926a94bfdbb3313980931485fe0679dbf6530f5eba4394de17a74ce472d5c7a88d252bd74d2c72a0e749bd023e5390e58ea047292d7cd0c6e925b1ca61e0dd5ebb4f520e39583398dc145e860b96ae39446dcb37878e53bc7c9ca90bfc62c345a93386994f23d533051328ed908f54ce1a675fa1474919829071fa3e490ba6970f948ef4149aafe361dae53e43e4cebf1db0516a87ba6863250d14a3a99452a04778ed868c97fc845aafc1de8d1de87a94b5948778728d0eab586ba66715)
(br 153
(br 33
(k 8 5 13 0x294854558209a428878ab048ee514aef14a090cc5fe47a1e717691577823d25289c4349130f455d2b50ad8a87ccbce23043b4ad436972121a1d5da569e5dec91253040c32960bfdca4a42b5932509f4d778529294b4ca6118a5293df217a33e0e2522393e9ef911eed115c388f0c1ac8ed86c9427d3696ef90832a049d10223c7fd0c496a70f28af43c8ff0e232c3d7b5d1823fd295e984205831574b74252b56e93a1944e9a515868329c41c53a69112615e84c9534e9ff211153a86509e714e8749c44c62add7faf429add9886e97a4f88c35dabf)
(k 8 5 12 0x1db250748d2b54c9213a57a8906964be4809da7498aa51d2325121d26497e9d868bf3247297e649c672cf0839ca6990832a2426a3444a64e21f32114a134ca99031225d2bd408791c43e832a64f21f4e2451194457e444fd1e5d22745faf4cf909a419f217c8bd275d281aeb743959e3a474b3c33dde768ef74c651a3b5921024d5259caf483bb57e20ee5132f92fc568895e8ad252bdb0ba45f8a52251e15a3e54b4f94c85ba6119e33ced0ad52ddee91d23a59f0f46838bb4e95a83c9c5921d4679db21182e96e88d2d421a795abb57f15))
(k 6 5 8 0x2750e6909d5a8ca710f9628f924a82b9696791da1d2ff5e85ea0add7286d3b480af454e42dd7c9843966e10ef9395ff150a5ae931565f23a43c93d1217a46ba672cf)))
(br 87
(k 8 5 13 0xc52c44c90277ba43a87511f253b8ed0eaabc85dec91d27289bbb6a622a7577874bbd12b504ebe5ea284948b58682064b4b72bd6a61823047b0d4541ea7d94932b10a79f6521dd33217784087b13281aaa844f89d16a9f8289d2d562f539c4356a2d562ef21c8c628b116af577894bd45aba47708d74af47a8e51b5825ebbcca1f3051090c22d85b779f56274bd4748308f936d4d623d4779298cba50560b943cb141de06b053b985d2bd4085aa7c739eab11ce82ba4768c11e47a9da77829052f43bd12b57492916aef3d5051eacf588f4778e91de7d408b50cab191c561a83)
(k 8 5 13 0x2f4e52ceb9a6eef1215e9ca2f45ead5df2308772830bfd052fd7a214bd77a0c3a57a264a4b945a8ca5f93974af6a62f5291559c82f6b7398dad5de09d225d2bd3e47c8b13a52277064a45624e448ca5d2ef9983ebd443a66e50c130844c84929124a438a7666e927af499982729295ecac17ac12624688ea36729d748455d3332421d3339ca7646ef2991b0daf90855f843305d2bd1dc9497aef418e91da80b9458a02f90bba15ca3e652215292f4f94ec8c3c8cf3e4bd48a0c2436f478cf2f6660e5908e51d2dd84bfc829055e9f32991cac275d2183159c8bd045288a13085eb062a310ed64ce4863a4588b17a861368611f458bd43cb750224ae95eb05062821254b5ca7943b04bd17a2347d4944087da5b7474af583291291ca7a93c7294cfa2f49cba458a725dc7a94e964f2164a9d91bbcb70f)))))
(k 0 0 0 0x0)))))))))


end OMA.CellWave15d16018

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H1_R9.H3 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=false→c 97=false→c 91=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 noRed noBlue
    have hn : ¬ OMA.CellWave15d16018.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWave15d16018.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWave15d16018.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave15d16018.AtBit] using hbx) with hq0 | hq1 | hq2
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit6
      · dsimp only at hq2
        subst hq2
        exact xlit10
    · intro x hx hbx
      rcases OMA.CellWave15d16018.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave15d16018.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7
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
        exact xlit7
      · dsimp only at hq6
        subst hq6
        exact xlit8
      · dsimp only at hq7
        subst hq7
        exact xlit9
  exact comp0

import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWave08cefc26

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



def rootR0 : Nat := 0x11000804000000000000000000000000
def rootB0 : Nat := 0x2428542000000000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 120 ∨ x.val = 98 ∨ x.val = 124 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 118 ∨ x.val = 106 ∨ x.val = 121 ∨ x.val = 97 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 81
(br 139
(br 126
(br 82
(br 143
(k 8 5 12 0x13a89a5d242e50e868ef0b66727513514e490939328874acffa8841d258224c834ecccafa6e9993b4ce1a928ad22456cdd25908891564f0a596c9e7d2b22ec99a2eba2244598eda6506110e893e9ee73132da5c85d1ee423fd4ba48b6a0cbf52d2113a2a25bb6d1e5229319999250899088927e965956d369ec90a4a496968b26e6e0bb0f74bb6d7c1eca3a6e63b696e73032b608977ab34b05756cae920832746352d1290ca68e11267038a4ca74b095b9aacb99218c952839d8632b49b0c67b28ea8a9315136928ad26e2ac910e831264392f8a9591162a4b1a2eb2939096d949966e2bd2b49489a24136ad9b95f5598e72eb)
(br 129
(k 7 5 10 0x31c52d3e5f8578f2c7aec8451ce249d122fe933905b4e64226c9f0ada1afe530726e4dd7e4cc90ae449cdcca3fd064dc44a869bca42e1e44f9f48f1523295e127373ca258e16c478fe2b47737266834dc6416d162bc9b8795fa4d8e17f5311e3057f5b4d8bf0d69f28a4f2736d0834f9ee9725)
(br 105
(k 7 5 11 0x13317c8ca4aff1069f13627e5622d2b5c9fca2822ecb3308b639ac22c899dd1e264bcba9498acaddf1110644c9f256ef05b4f94c2da7512276c73cabc9d83ca54899589ca54638d67788799a568955b642f8e217d124652b1b4ca1fc790ff388d66da588ca4aff6389f28641656ef4586cd2c2fdcc5798e6b05d3f9251753920e71224bf4322a1969620aef21cacfa93)
(k 8 5 12 0x1515cc3c439fc8c87793751a0a73110ef0b695224ced921e5fa7210eab19c9d44d246ca7643495c44d91689520d373312f5d95b93849a2caeaa33b998472b649d33a48ff2bea25b95890abd275f93b4e45fd44459b24ecd91b29dd748733bb8a09949f27622e4e5b2fc7f845388fa2bd16365194392149d12ab119a889089321ea265b78af51d17376384487b8cdbcff0fe5f9217f96d2fcff299165b4b69fcb68fa9f3fe7627cbf1fe4f91227e0a310f27fa4a4c93a725ae4ad9a5c4c224fe2ad1e1568f1fc958ab4784190dde20cff493b893bbc9c865479210f28b77cdca491910eef5587f3bc47912c91163bd72659b90c19d561c4ca414c9053b2994ff4b498458ae7924a19c573c8219a489a325744aac3da0d5eeb))))
(br 85
(br 37
(k 7 5 11 0x950d29d1122263e21c9c9e58e1b2a0c94928933e9ff1fa589d145b6d6e4e13b1f1b22263e8b155839552aa7d56d0427642ff99c4c8691592927283532429cc4d0d448850fa9356a3245539273138fbac338a121489a24ae364225b34b359191fe4bcb92f82fbfe96891de8b0892f9f52644c4293c438a183bfc89a329f99b4c6c926998d94a53308777a4da72b)
(k 8 5 14 0x7908734a741a512419b45493e2850619d0d49864bad12752b215a93209723249589f8cc4c3fe3359b5a142b50a3c8da0a6711134515a43626413a8415128cbac8385f49a3f130d989cccd28b23e47e2282888aa4ea7d06493c24dde8b1fe9593949d2b458934ac3bd27294cda66d0efbb8c9c0a148c8bf1dc8345829a2d0aa908ba09414e592113297f88920a365fe870e28b2d86b1c42673989b248cbfe569d3482d2841de412a516751a649d2b77a168a08ad30ff8c8ef889a4a10ae38a4222644d2f0d73329c4435c64d2855c91f2732b16d44d0489a3e15b13a0bac2bc5f97a66d315e266531469a8f9434cc99ae5a7111218f8aac866613ea0a0f3369bfcfa31))
(br 79
(k 8 5 12 0x11f089194d235a4c4187f3044e6df51a5ceca5869276661265b1274ba8cac17e69448955c88517e6924ab94e892c7c2da5582610ad9995e1c438aa50a2168a0cabba25722774b1122fd3a275832710a2158e1272ba5d442728963937496971f12624e6e2259243519304b62322e995073334a2c49c8ca2d722668fcdd5244488aa4938ba54c65060da932424e6971f5f9f4a289cc4e8e1252c93c24cd241cd6532524a4d67d1293492530b069623cad106af0b64949530b06764e427313a395c9b8bf9ca8a0a69306554974fa4957216c929122256f394a4278da1ac35a4d7f3734d2c2b4b2233271c88ca0c5463337328834942dc1d9f3b45c0c44d1205b44cec1fd123ecad5e1264ae766925582d3)
(br 91
(k 8 5 13 0x88887a2a24a1106107633492ac104a9135b34a744650606944a0d76116af12a24d16bf93841aec368f24187920ef61fe6e8b998349455b672891121fe830fe299a5424282fa247f94d266d07b8fa0e5f8bf17f1f3fa54499336c83fc85338fa2e97131195788fdb44a913459488320e95112255824eaec839218fa6c8992a44d0a214952e5261e519514ba56488c4cd28b998854951f23e449ec8f92547d377b1124eaec256b224a69b6a8b4b9c929252890ca4492a0fe7b30d2c1ed825b54253a6caca529290f2fc3d9fe968b9bc0c4665225e8943497c6494a5e47af877a247f1124e4ff0311967a5e4bca6930777793914cd2a12169640c45c6457a6c950f219d16818790f28b57a241949e4e54e3bc7793c8e851611a6b6a38fe53a866eeb)
(k 8 5 12 0x35a8a42aa44a88b5147d549744193b83a3e8921e0fea1925516b68b5f84e63e712732527254db48fbfc1ac2fa2d5265a5a4c4654e46495609127b1120d242994892588312ac12e8578fa832322a4852ed641218fabd13473a8a90fa89464299211fd164dd4e6549bac1e4eb4d886d14869a481b3d1656889a2c81abc5f91386d151208ba6a1a434eb5685f9d436aa68a4108b273035f881a9c8b29aa0c355208b36afd12690be1dc654e89295e8b42ae5261073b1163fe932b15245d2c1fe564594ed3042c7eb204dcde3e8b54bad0ec9)))))
(br 134
(br 153
(k 8 5 12 0x297071b2444fe2944fd2dded310f4bc9d8b930a1c87ac60ff4b29a4d4a2348914a83077a594987a0e7111aa71df3110e43d2652e3f095b89d8870da8f49c3d56bb095a7d261de935b86c94a56d24aea7624cada151224d5b419788d23e4ad26c110a212854f8a5c2526b108b43a3e29367478b14fb242151650512b7032a835d9d89dd063ea528214a4f8f941479671b22963e4f0be4fb4c9614b4156a56ab9c8a6a14a51161ac2dcd66722e821b33b69a2410b4dafcac36ab495821cbe4fa25a6164a2b64ad45aae2313)
(br 156
(br 143
(k 7 5 12 0x25410f519d9622d73705894a4396ccb3b2eede14b6b1ecab0f6bbb189f24c38a6e7b0be15a654f8a53d96c226da42ac6971326e9595618c85031c248293588ab04d98c439966e5583298ebf5d07e0fcc6589b54aeb)
(k 8 5 14 0xc6fb15a43d2c5adf69f15eb713e55836a2493a5622156850da43d0a1944fcc4899653b4d26305499271d6446274d5b83bda613ad39390f95a4c4ab3c44889898793ed1393adc8a27c5d863db53f1111e6792b14b95db4d221422626c7988cf2274984a4c898fb44e4eb746889832c4c8359424578afb690949cad62034d6db7ced8f132261dc3b855a4ce26d75c9c11344b4e2243cbf2c5113693b2b52d443be4e4ed3752d5a4ecc3aec3bee7274486924e8892734a24a5adca5b243f8c73c93b30a957e4ec23677450bf3da92a50b73c949a6841589452746d1954b277d846b645ccf2af1062bd12cf126b1296a493757a95d747))
(br 165
(k 8 5 11 0x93113a395e2571349a7c226af227473664eb708fd064653460a9b8147c24c9f6cd1657071b20792964e1de7b44d24324499ee92d97d88727d1569cbc6055e1f65bec63edc32f1074ad15b28f827edefb1d617ea514a877d9ec2fcf2d39d89f0bfb1b0460b02af0bfb395b3b09db6c7e820b7c0a7416d147582e9e43d926fb33a945062a3ae3e5323e5b864869529fdf69b0186f2a58a84eb6626bf0f64eeba3ae2a2831370ab69325)
(br 162
(k 8 5 13 0x18226cbf15f419da6e15eb70c96ca8e524d9afc964e27cc913e5efb0939386cc9d370d993d4d6e51d3b5d45b94a7707957a6e4aeb0710a645d7e229784c69b5124a2227b3ee4f475fc4c4ed5bba8adabd3615657df634c58ddf6d8989b3bc3ef0b5f9bd4457d1c50477778ef93d6e222344f8af3dcec6c941add660f2315b92a5e151b0936952e427cbf2c96293246a99d685358bf1d68b41c528cf75b068e26c9f2c69517e258bf1d6752c5262ae461d59241c308f325529ac29b3775d1c504b624aeb9b907ac9254dd4a64e055e2acc948c4fc1c29aafb8cbdb32b)
(k 8 5 12 0x8fd0563163a0c1c5c9374ac4ae8f6d292a094904dc8e9341c1d8c48d5e2b43c8ad52abcae9fede2b5d73b92a5f152622e656161a0bee5f0f2ca888152294f6fba3c96762acbf136eb0649e45fa95f73b4441c2af7d8ad0f613a779ed12fbadcbe92069c15561dc959a6936096eeb03053f3b06b9d832d6e5f811b8b70ee28e9d6496e693cbec588c72755e3ecbf0895f8ab63df5263ec59262ad2232b42c4e9b27)))))
(br 146
(br 78
(br 82
(k 7 5 11 0x27c1f64f050fa3b8bf9b90c22cd61fd1e20f5d3e881afcab3bd2c117033b8fa2dc7c829929b1059388f4585fd2d374f95e2fc5fa6e0626c5c9f63e48cbf0fa4704e5b23e23903324b6313b984498bf1267d10e3fa6c624e448dd624cff81c7c5ba6cee791fe8383ec7cb61f42181c92cfabf0ff1894d264ad07106bf4f94b4c54728f393fcee71)
(k 8 5 15 0x5fc4c93bac508bf17c9b2dc0c2e91989ae40fe7ba5a4e4e6924e52703735d8d5e51d4b9188c9ec5fd045fc9e262ec89939b6c7c45b66060afb1ce45086b5783cd96db4b0f3270afb3a2aa5c8c98927a691923ebfa18952fe97032d9a4296695093952c1f58246a3e06cf126126439dcf21ac3bc8d7210791914850bf9da2c1fcaf9191e7734b2417f659392b396723e8369a6471a7392872711f48d2a1c46b4686b42939459a4919f496ab24681992484fa40c774641dcc2c95c8ab3245f8bfa48bf9bb4c325f61df2b69c547d965898b2c4e9a67c9c4ada62325fdac2fdb3297d8a4afe274b08b5fa3e4dd3952e522141ac9f4b47c0cd29f))
(br 86
(k 8 5 12 0x45a4e4e43cc8dd610a22eba47d1a630be47d4e938192707b26ec92a517034f849bac48e3f391261169375c9d57311034458258ca5b064624e4e20622d52bf4f91f559f4918b28966d21c9da3576126bb908bf0ce06749d9626fb938d9116898d943d1c3f95e3650f2306d23c9f07d1b475396d6bf898a11139da7c3eafcaf7da4e96e10be1d447d267d5f8299d4b616c2dc0c44c4fa3f032db056240c77a3e931b42d89f2569346abc4f8da40e3e48d0311f4fa4d1a13e390da1b63e932db04e22823ae2b1f23f0306b3eb1c298ee14c7db1c63cddb28707f818c78fa6c0fe7d31db21f6c75782dce43ed2c26e6eeb8f87b81a2cf2a5)
(br 70
(k 8 5 13 0x3ec26da723232930ef958e2af04fb4e5620f6d88859e9b2b41c89c667747176759750d711838eb4dd6c91a5e2bcb79fc515a6526c6ef14d9dbae56123a2a76a49aca1923a4a775d1a64b4dc540e4324fe57b4d079d855bad071d69b8fce47594909f9dd1df61566b286afc547d9c2324c14fd1e56292a6c4e323ed372723275829cae0a13f2b7792b26cd33bc1ee322bd375da487da0e8cd1e76038a94daeb2b7071d69b8fd2c20c3cc8c8f4d89f14baecdcadaa70716e479fe9b948a5ce50705ba1a6e50e722736da5a6e3f03)
(br 62
(br 166
(k 5 5 7 0x1032ac47a2ab11154994740c2dc46b655dec499035483dc64ab579472c5a69f)
(k 8 5 13 0xb0d1c2fc69cef06b0d8c2fe8614a5fcdec21ace5a0c842fc9fa389f13f47a0c9c5c90349c578b12a5a69f33cba444d92226cd8c50d47889b2d317e56eeeaf20641e272317e2a5a69f52d14678d31a6bf4f91f5583ae3f473654a1a74749d6339103678bf4f8cf276898a969a7c93ac68e40c589571f9193b40c438691ed5ed91d62c6722fe871f52858c7d2b0d940ede679038fc1c7293e34cfe8f9dc23f4752afd274b11317e7fa0c218439db4d3e2471f55881a329f0712469325aad7215f2941c1f6e14993ebf1b236672296fb3ac2fe8ed39dd84438ee8c8bf9b90c27d268c8298d340cb6935f907524d90c149c0c96c70c734e76306069b02d87b60a4e262fc60a6e061529b2add71f5281de8efb2964de0719060c7e0647a6c818c10c7234dd6d635d))
(br 54
(k 8 5 13 0x26d03232ab11522a5326c3dc6506b70a608abf14e6222dc234c539a731384be47c5d2ac5f8eae1209633ac97c543b94f030d35b4e13385fcdcff4b34a4ca1849b4c9667824df74b10649b4d3ea907f498709e4ee24c4a69749173038c860c0c20b4d36b10bf9b87b9c8a1a6ebfa589b0fe4f8f74b137230f655bac91956454a652e321ed4b3ec22b4d7e93a494b17e83115a5a3c1fe2a9b20e1fcc75fa4c758fb4d9de761fc8313652e0e26d3960c8c4187b4dbae3e0bf1dd26459e43b91e2fc7722cf241c4da2ca59268f2d906c181a948995634c4704760b3c9588369a7d524ac5d28aa5a4d0329623aac40e6241903349632eadd4228e0b65f4f94f451477294769ae5634d)
(k 6 5 8 0x22c1fd16871033ab3c819a61a44345a7c164f21d59ea117240cf2b120e2dc69a06b105b58a7e8a2848392c2d89f6995e539881ca7fa3bed7285))))))
(br 138
(k 8 5 12 0x5dccca0c446c86cd2ee64451211a56cbdd737084a24a5a488f21e93918a6a4ea59ec44849a2516a50da3eaada743296888a48a4a349d04b60a95df335d844a94b5d2c296838314ac185d107833e87d07144a955b5575c7c49c933e88d525274f93716393d256e4ec93c8c49ac45fa4e49d1291adc1272724f23ac8ab3e96d08977b654aada190f14a295362daa556cdc0ad52abec72388bec12777a94136795d8a54493b07da4d2e476d568bb1d64b11fa8a7421f3b528a55dab65e286ab27cb115e69a942bc9f0bb44c3eda8d14a4dc564e28d0e2a5b6ab469b0634c6990f3fdd45de0d1a14abb56d26222fccf12643bbc1a6ef889fc888cf3887b1a4bac45de0fa93444679c444562ef3f8eb10e679c41fd62efbd974888b97d89b972fb648ef10e4b55a240e23b3f87f458b14bcfa0fab158c274fec17da7e9b2b)
(br 130
(k 8 5 14 0x57a4cef3ad130366876d89c9c8390f29b4bad857db527a3cacb694b89c7ca189d2b63e48e0f2120e5f5074e91341c49d0c09387db563a1d24485519da3e3aefa8389d8a75dc3c26e1f03a198d5a09b3ca3415a534488918e8d2b4f22516e3255a15634d933b1a644cd321a4c1268b26d6f0344895a4cb1add426d12624c4994d56194a144c388be4dc0d6e19ea111321a4c5bc0d1624cab17626e06b73b91340d3e9da6cc4566ca1a765a18d314eb1c8e9234c274f6275a6958383290927e8ead09b94e791d616e067119227e13475698c26dd613ea98eb9bd454781d366217e57ab43bcbf36d34535a63bcaf15ea75697f4917e818a529d5e5bcef2fd411dea729a65499b21762344fab58f31a396c31cca1936f2ad5e2960629ca6995266c85d88d0f2ad63cc68e8f89a5739)
(br 166
(k 7 5 10 0x2355e5bd142e4ab69849ced297d8b95b627210ab33e664ec58a0f3389819e5dacccc3696299ce657111722856e1fe3fd72ab69815f7369a142a6662a50a5788d18e652fd268b2564cdfe28463cec34d5f45ccc96ab89824d7f3b0a742ce44e6aa15a852a5169f08d4d88b4293326c8550ade0731)
(k 8 5 13 0x44c442ad13390e24287121e85b2889a24712e89ca850e17449afc99a764ee221c444976725b2722f93129739389399bc0c4ee5e17672fb4f93b0e1908a123f6d9cc4d621fe1317fccd424247d498b188c4d56ad08186b88c6415b91a6f03988ad89dac68f1388db51b4523e23c55a7c5593ab98c82b5575311356ccc8989b81cee624c428b297d89389abd3b13189c7e5e23f4111a56856d9526136a716f3781a3f192ca33c2e606b72e8aca6c5dcec5b9746399e40d6e71468ab56cc6862124c4ba89162790ba438989753e7111fb688f9a4348f24505f26e069b89f89976629d2062bd471471076b1775f8189f89c7eda24633e06892069dccc49c7e628d2064dd138f82ad1313126fb949f6735d)))))))
(br 125
(br 151
(br 134
(br 82
(k 6 5 10 0x182930614fabc3c982770ab9c82bdba7143e775d2961c69218e7241da66d1273b90724e7755a7424c77ab83298c3091132a7c1a4c6936089f1a4a288b9da4da7330b13858347)
(br 73
(k 8 5 11 0x14d12a631824f5568d12a46b2455913648632bd623cd64b091610f579e88d6095e56cababeb2b706314ba0a26b615695156855b87321d3ab91575b93951e6e0eec93a817cc99c8791453b574cc1e4ee17e7211b391ba9da0d6d5651c2767a4ae6f570eac928f4b43c243b9de4f442d34c61e50e1b436cec1ae7615279ae909369d42fa1d9213a49e274d2122bd09899d49998d3e49c3393a57843a1613570ee13b091130fa0d6c35ccd5669)
(k 8 5 14 0x15f230bf4a8afa59270d279458eec902f33dabcdcd3095cf66e42672634295e212633bac42bd121c5b244c1c622639c95b13a13b3d348576cdac57c4e4e56c1c29d6cdae962751107320ca2c944c91a22444ca84838c45a66399a7c08a793b83bbbc3cd350a23251c9d289330ef47aba145642564f3d3cabdc22244252a7708b8790f55e128531adc9d8799393b49c2ddde6585bbbe27571458893b8783cade4f83358a293b575d91107764c24a485f0675795d9222c3b879579ad6f27077448574588549d6f0fad8b71a412acba0aaf0999aac4e5625cd3b878634aca293abbab8d916e85275091774ba3842c4c16f57428a2c8d97091115891364b4e6687)))
(br 158
(br 132
(k 8 5 13 0xc92c45795729260eae4f3ac53911ad9d7375895710a0f383578e675649ec9b8ebae8af0eecb64a4c35888bbd1225444a8450a14abcdcc61794ad5d131422d63c974509b48a28ea11e53b277092794adc9b939af8afc4e6657c70a764e9f15a1df113750a24c85116a1468c1d6cb5c9c24e4e16e3d8ef833ca2757125ab99624d5e3acabbfc6379228b71275b5ac0bf334d450a4e4f731de92a263bcf3574e8851967944c1dd2baba743c89f8988565ab592ab2266995f2672503eac4a394d0a29d2713a48eb177331924bc4d9651d0f14e45ccc57e671315654aee2224c95c942b656a098c29cad31c4eae87)
(k 8 5 12 0x1b23fe763864e3653b0d399a1e8b251920fa939385c6bec9a2842d16d21f4dd51457857a7d632794c4c659fe2bd624e5455b9270c618caf589f66b0f0b71a634d523c88b30a1d0a2bc45a845ba9e4e1128711643a349d15e4488945adc4e89d99a7cd2246214ef270f68b10a1de4eb12764e93b2764e9f3e84eb0411acb4591c5095e14257adc86304af58c9dc31918255c10ab169a1c4593e10ab7318b106358b4d0f33ac824d3958cdc898a72e2afc4e6687844e72b169a1cfa22454a1446adc1a6514f8af3d873152d3368af15e42c4d1ac91de0daab324779d46c9de67a890f4589f11aa769a1e8b11))
(br 154
(k 7 5 11 0x162177234ec24236570f0b13fe566ec4429b59a5a4e888319c493a742757f2584d6c0bfa4c96128894d10e9d13ae18cd1c318672ec929770955992109b3aec529626343891a4acb43cac9a719ae89f394aa89f729c5ba37469a4acb43e9a13ee12335f1562ad4242526bb21e2ad266ca953b33)
(br 146
(k 8 5 13 0x324a5a4ca2c4456c4c568ad8894b0699e69b2783827d274b14224d3a13e9d5fd26135b107212eba289f16ee132c1d781aec6697292ae5354993a0e888bf2c3274441e55a2fed757848708bfb5d5c55e3212643d76134b0d383979849576e907a6d145055a52612536332718d1c50cdd3188cd765222c87af8ef162709dc296bb23142584a1d74eeb720e574ee93162525ba41eba63c184e9276044ebbca7490d36ec4469a7627c69c468e21db3070fa4693b4ec6452e124253aad1983527441b248cadc2754a12a635b88b5591c2b49d649cc424ee52895232a15bb84ce1a622c5a2953a8721288add3733)
(k 8 5 12 0x1c22dd5f0f0afac8af87c842ae7207752ce6ae1735187c441966544895abe1e0a524d5f291270f908af10a1c6577d0712af474a56e4cd494f974948e24af06579614ac89d1eae43d33a4a3613451451a733b98b728a9318e1e2c49f15957adc4285bdbe8a9315b18d6f0f90d341de92a3855926a3d5e261575715e8d0933590f3351e8a374a6d14658b129d273306e8ab2c692777f8ad08934d34b14987713aaf5bc3e5219759070d2d5f550adac89365aab331265145b9975594c3e4215f290b313099976923868e2b696870539c2ad43d5632e5)))))
(br 127
(br 146
(k 8 5 12 0x48c8492188cac6594a2fc55b2c52d1686424bb9188c94b474843ead213f4d57642234235829fa2dbe76c727a53454992cba28cb19345a18438934f9633d9b9470faaedbc1f67a64b2c214529fc1a54a611527db7a7c12a46b04418ee3e926a94fd14afac7219db4c568ad15b41918278a5319fc52a4e6e15ac90fe7927424d4156c8c1827d56b2e76514708b0b24e13c98e31c504f2cb516d73b093126ef3c85bc454131cde7a44c2968a9ddae8f5710a10aad1929d4393e51c94c545dc446631c5bcee9f9d8951ba46adc9e9a43b93e9d4989da227d15aaac84444aecee8a1cc9f3e8a11e51370cf47a3842b6763bcad172126ad7099e9b21388930c13bc543bc449dc8449c4d4b33)
(br 136
(k 7 5 10 0x3ec3c2955a112b79e84995758cf5a645489cf413f451627d9eb4e77210875be7a2c4dd29a6ea24588631624bd446739855c25133d87cac908632b54d29b375262a535ba484b12123746e9cd565bd772b2ee226a969a7e7b33)
(k 8 5 13 0x935247399824d4a6318e58cee471527622b370419e67b3b908bb9193b08caac8ca6e798a870a4c438e149cdc3190e24c4a89356aaccf3b9ec845466a0773ca1c1e50ec90793b926ab8ac8eaecb1ba1c2ad9e8a5126b7a2a1e524abc8e1214a4f56e631de32452d055a8726a56aac558616bb832b4568c613a953ba4eaf2328a4e89331c3eb2c52d8eda1964988952d555b298a86595b292c611acbae8774ecd41f4ab63cf633430998f2dd2ae46dd68a4f65255c9ecce6a1a62ac9f9eb2e3218f4555c6ccac5566a9ecce43070275bb3313f4b06d70a66a2a844fa8acb11a4dc8d659561dd6f0f9492b0fb3d0e1276cb9ec4c5c9552e66707908b7127130449f67b3b1560fecba38cba5a1e9bca4648a4a75824f49ed256f338a8e127b3b28a3868e226a113ecba5ca44f45bd2e1e51c65a2a6998e77354ae334d)))
(br 145
(br 79
(k 8 5 12 0x26f25434546530715c4e5121d4494fb29838126227d4a66e2bd6c94a2284af6224851114e4a5616bf472bb1c52832a4c3893a7d9486ea533509d3e84ab06b33d0e2949cb45af87f11ac11774995f2989d3eca4a2a96764949ea4b290c188a966e1299cb94255824e6533da3c0ca2a2a9c85bc564a1a66e7789ac1c426cf259494522256c549d9270d22a9d90e9d52ccc1a47dad9519a8c1a29411834552852913949f44a42bcfaab83cd424ca293a7d94cf67327)
(k 8 5 13 0x63285621e442c249d6481a583155293975cac24a4ddca855889d495924949d52c0c4ee663654a4e45097652d5e5615a364693c88532e12c9294c687142938854cc1962275842c36af7b319273b84e5ca4ecf44693a274d35d08d728514e99606b72524a45958907574a56387d0b641a94ee465292524ac0c384a54a4d6775b83594b570d6234359f6732755843515ab92b20e529ae069549abc439562ac295513c9494ebac285624995727a187d2bea2adc49aac5152657cee958ad6ca964a2b4385b33d28e3842c4a770a4cad926ab51e7b392be294a3ce55b25899472bf4512733266a28a55055b258693d12a52d7c52adc53b1e22ef))
(br 157
(br 79
(k 8 5 15 0x1552072b21a5569a89b2c6ece421b338c83e8e36d1baacc0e57110950f67d698d31fe962334595837232d315b154ac6725115a692b0c652ab456c344a858964fa12a3edbcc6295552422152a18cfad395838a94469f55b1592831ac60a931dc68b3d16f9e9630d33d8acac95a7a568833a98e3753d10aad5792b374a2cf5a72188cdc4553a1a44e962934642c52634c546e56c24cfa95c55190952c526c11b23ea7423582708b13e9152748cd1cd38108d20d4922cd3147a5a565fd149d8688d1623f8aa32a5929292b66093a19469904499a4a6214c1274422bc20da6608fd4b0d9cc9c4e6064d6320fe8c8a90b73d92c0c464458c73ec9606bf319190d93ec95272569393392b0449eb6af23216caf3043ea764b035287d515474ccaf845afd45388c12d93b031039ec665307)
(br 67
(k 7 5 9 0x8a88b4ac92c1c34c54f255c434855cb4d3331b245494b0c7152a5b2a51622c62250caac454a29442842ab656c93f9294e49ec46660e3294ac95a5c326a232517112ae2a27d58ce42c4fa22d0d52ab5270f)
(br 85
(k 7 5 11 0x17721a648953654a24ca59ca0f2712ba889c94a499ae4ebf0fa15b292b70d838589dd9622d2b9c921242e112165904234d6692da659519c9f4554e20b136d5673299a856a2c104693c9dc2b44a9acef2b6482ab299ac1caaa664ce1b395293306944c5411acb31cf6230f)
(k 8 5 11 0x1c33d36470ab44655b271723acfa24b653193324b1110d31c55924650d2728aa1ab121a755288b4adc34706ea1b2b2570712586895c960ee14a893b24818ad10d3595a5793b8516af0ad12a5688b36ce4821b436a2492a74d241ca8d5c4943cc368f277090d18c81d2c6993b3552afc0be1fcc6305393b8fcfa0ee6927b130be4e95b77057cd4825c8fd924a42b59721095abe7256d4d90b748c90795c340a6376737395a665d495ce653357082fc1c2b513111164b9351d4bf8f13957832b74f25b495c35823f2564acda374c13b92112b388716e95d3760f2970856a2446cd49bc34dd3195d4b0f))))
(br 163
(br 79
(k 8 5 14 0x5d0adaac64938ad18ea5cf4a5ade0613d4695ac16589d524a4b052b869294cc3491ac13645687d9b8930b6368ce66cb8a9454ac89a0644c46972c1a4c9e334d1458cc1c0fe939e8ad27a99a4d960afca67b094364f3913a999196993d2736f4ac2c460a964e59e662133308d70ab62c54b27498ce920549f55b151818aa3246507526533310a3e94b3fc4d962b49d17e3f8bf3e8699f5330a556cdd1715267076cc942121627d69cf42e2d3a2c4e4a4d49e871224589f69a2da63b7c545b5baacc0e562954522a3061a495ba632274d22aa68c12268b31d7e6711)
(k 8 5 14 0x40c3e9dc36b249b9ba12b86a2b375890d2231511b256485cd942164ac9a698c2f9ba8691124f0d649d444dba294959827d58ca44590da09251b21b27192c1e56e12669292b889253ac92c4cf24e49bc94568da874a6121628989d86c944ac8769c454a24f3d1b32508b92c345964a494fe15a95c96ae27b3927a3cc964f0970bbc8c8495c28b8992522292a9b57252a2a96a5095496961fc8c9f6aee19590d15a4ed3430445c96320db792b61229a6986b84869c24d4eea593afc2266322693d250a44c41cd277266ab9ba63508424c7338890914d89ca411a8ba69134ec6606173191127724a4dc4293c8cc0cda112453bd344de4a4648cacf459998c3c9079284ecce32e12325360729b7852d432922294cdc2268aa845362a85318abc252733778495171314d3b9291129345c9d7eb7))
(br 91
(k 8 5 12 0x9c9459ec849ea732910aadc4c486ba4f48a9459ec861e1131528b3d044c467b1377d0c8889d8a8a2c467a206425033ccf64a53489a073d94cdc24233818dd1116e8ddb0a2488abb3d3189099418cff114f89ec445c91332c0e1e2e45067b0910e4546614edd10e42d34c6a177ccc4e67a56c94ce66a28a55ce47e0794a9a49c87960a94558773fa1494824a7cf621a428494952a7755abcd72729652e9a52e52044d569b29878a0a133d04fc4e7b299b8a70f69ac0c86a7c5f95e2ac44abc9e22420e7a27a5d276128a93d27632af4f9ae4f6b)
(k 7 5 12 0x2433d21c2b623071964d4a2a6acb09ece5171190c3c495424f8abcf450d4b1509c8951ccfaaf35977117782ee6b57524b18898a81dc8777c244a9776d9ec461f2b13e366b64e6520ce7916b9c95a4548adbdb2576492510d9cabc8ab654b27094992cb2328a8bb9ec461f33)))))))
(br 132
(br 145
(br 79
(br 62
(k 8 5 12 0x1072be9b90594c9483d2c1955a15a83abe971324a47cad98c58ca60620b394450712ead899ec44e0a948afa0a94c0e6e414b94e935a08970d24baa4e32b0e2276729284e5ef2b8995b1ae0e45456c9535428b109d9a95b82cbc25e5656c94a5a4aff0f7958f742c4e922b42b54592c4c92c1e222b4a5a821251b1525f058faac576524a60e584b6ae45ca1c8aa524562737a092b12f072521acd20a75d3aaa4e2cb)
(k 8 5 14 0x4e9ec3a90acb06586342aa5ba4e9dc4446ea4cf6275112a55665a2455851125a3a0a710e2656087114738b06fa4bc4bab6a8951a3d5e1a1ed292e41c50a51492d7d292eaa5ba51d2908d3882d9c55f0524a82d2444aad3b2b12609317ab63e24d1f0758f93149652718188924c41e6292c0cd6374a490d1d487416ae28e85444a3d26bf130abca6da4a53a26a8d4e60a415721ff29929256ec0e562b46d27495a4aff0894e91aaf0ea46c444c498c1e662748aab498b75ee850a0c350a164514e841a748514986ac6b2262dd1d444e966d54c7d562a4224c70705490b5183c34ae885494988c6226525d54b744c60a8a84488555d5c5588732d2e3e81941495fead6594c42842aad3a32c42a246591f0720612a35cae922bd128d15e81931c2a74a220e1499a9138adb6562bd928d20a9a882c0d829d1962c48f83c36b261))
(br 85
(br 86
(k 7 5 12 0x7507343662929e44b91e3fc92905266b0eb929152831f19621d270f3ae1a850a18386d1c4525510632fa930f4990f659ae0a12f43e926d868a19271f1ae4a450cbada264ac87ca60a0928d8a9493dc7f8932f9c64a7d)
(br 149
(k 7 5 10 0x1769708d0faafad9394546ea2b5149d5c56c9ad451a868a5cbc5d6af2909d35d6d5f070cb9a8cb94bfc9aa0a4d55b2851a1c49ca53354e849b2ca2849cc5975b86c3c4546ed165e1bb45508ad9f52514226b394e9256ecbe921ba7713a1f50f0f0a146a3c255ba3743765e71ac92511b3926a8a9149aa74479c4faafabbdc49a528a887d061b1f)
(k 8 5 14 0xeb1ee495fe49498bae3e6309d8687d1d68d0879c61a853184ecc475c35253cd4c878930eadd50b1c1f6ba25e6382897d15ba25f532585d84161f5b18e69ce5264e4a8d76868d072d0c9e9d988ae98c3eb1d058f949145a9a14526b70f86a24196ff6e838c1442cd53a928a4863a0d6c42895216c2cb3ae1a4a475c347fb746490a9d20a92a1ea09f63e77142a195707d4788f35d6c55e6a56ebb433b83e89a9f55e9323e976387105b1c4c647a1410aa935b7409335d6c75a295b9a9f44a83ca630d253353ba770a0d344ce44451a2156504aabca2469adbb4511a4ecd49883cabc8f2830f3891f2830f42c36a307)))
(br 91
(k 7 5 9 0x49a242be0e7b129263058f844a0cf64a4ff24a82c7d370320ea2913448930a1309752a2269321e95868a4d9c94d4c4dc0c21e0ee546843c1c3c90344a548785b9a90f309dd3abb14228638a6b3115f254e844d5d0315e4da551a4961aeb)
(br 100
(k 7 5 10 0x99a8a55e87250a71b53a1e4ad0af89c34ea0af9ca4a9d06d4bab60a20f0d10353907136eb57a342bd031b54ead319ec8695a17c495d71f43d1a3ac6d0a928783aeab487913929135687f2bc8fc3f070d3a81e64a9d2265793987ab60a9307bcaeae8882760a9344449a3f4b8984ea4c2b64b1f7590d20e42ab59687)
(br 88
(k 8 5 14 0xad2521b98e31d5b751122066b469155695c949253fc83abd8e20f0d1073e87d0eb9ba6ebeaf10d1f4be184ad5089b57cbc309394287d15aa121a859b8af24b032dc7cc629c95a5cff10653875cad078695a850c63fc20cad4ea13692b0fb293b9ec4e4eb4ae3e5261e494a3a5f0dbc897c351525681c948a43caf2d8eb10d75c7c86abe6e27250af23fc359430792a348a88fc1e4a4564e7d22a47e4aad948892342d9f41f61e630f23e9dc0fa797f9b5c22246531c929f41f4eead056d261e8f9b60a93196b98fa10f95c442867598cc2a129285468791f43ec1c92a155a0652b66ecb4942931f65cbc47d96eb25f0f07965c1e1a87)
(k 7 5 9 0x1030a72ed42578a2caca2c1e067b15a509761fca08ada8cbc5090a56bfc4a53356c1d968714595828edd38d15358392905f56b2c44d05569f42b5965146090a9595a9e1e10fa1cac9ac1caba2a5dc95fe93))))))
(br 149
(br 85
(br 127
(k 6 5 8 0x2c71f41ca88899ec441ac93a4c943be7a5264aad26a839333de4a9d11f9888fa14713e892bddba0677bd8c19e3f4b4955acb)
(br 136
(k 7 5 11 0xad2aedd4945b51b3511e1ae729988fabcf44cc4fa66ad9295754c5d858a34c956cbea4eaf2f9ec4c0fa509ccea9280dc8bb6a3444d0e2a2da5262a8d9a8750ea569dc46ab624c8797b4c46849a36ea33cb7579ebbc4ce6a1428d0fa11f5f11ec936b2e7b0f)
(k 8 5 14 0x5265ef71eea49274cd431303ebbc83c7eae13d8fc1e662a458a1c4392e56a142a4fa8f7bb2c1ac4e99e0e8f8af28a5e67b252af1f27292c9dde4f49e8bacf69339272bb8787d0da1b543070fb0f6792515e2be3f0d23e1b4ad08f9eb4eaeef0ce21b5b085bc9df3d15b9c88f7792c21d0b7d10e4e84e89d3ecf4cba4da6af130a5df429331bed6e0a2bc276b68b9e827a6d6593d4e6ae45d6e1b0f97a4c0a924e5e8589a3e21e7725e8f658a9038c3d52750e236a561a029cf65e930ea25cf224c3b914da3dd0f0b23742b2d5a27c43a4caf4eb2497864cbd5e5d819f5731c359629250cbcbb169142cf92823cda1c50b2f86871153253eb2dee21c1dd63250a17b89ca248b498a15da349ca4a1c525659f492a75de2729d0c624c8523e1a4e425ca6713eb2e1f35)))
(br 103
(k 8 5 14 0x9da4cd43854f3d13a4d6da2bdbb0727a29c56edb3593ce4549479a939272896e8a115e50b74a79ec4427b5713a27526bf52e6a3fe52052eda7d4693b353245491a1f4a4a3e4e9fafc941c477c7cba28f3d4d61a22aef2928a90f9aa749b84ba144bc7ddf3d978539933d053a4e521e453a4c63aba3457dde29e531f13729d413c8858fc36721429ebbd0d92bac0fe58579879d552428852c51e214579e41a6ea14ceaa908749a2d4214c9f0b63cabca59534b83fa161e88aa512224b58ea1d6f2a90c93f88790b732b94c8b075548752c434a86aa2c48f42a9cda21c8f1e43893126225f0fa29c4ba25c389e43ca9cda4948785d98a6ca29c4eaa900f257879d66258a161a2141ff2510a36cf4eaa72247f842cf63e0e297c3c9640d3ea96e82d93e8916d7792e349451de5b25d4b3aaa4449111e477a1e5b9eac4facb)
(br 79
(k 8 5 13 0xbf12624d1aaf28a9e90a57c1c3024ea14972feae25cbf4ce93250a4d7e4a2936b2d68d292699ec442d8388b6226719488547d5c468899f56349928a4c9446cf422a8d376e2ef88b4c2546d31e8f96c4695932a767a25e6a1c215375afcf418d292767b1f8389a8288d25b9ed7e230327a4b94b8394724c434c621efaa4bdda608badb4c13a85a384bc949babcd627a1b6fb0513a3e87db4afc8aa524f60a4a49ec14fb3749d5e272f24a1299ed2d96ff)
(k 8 5 16 0x10d27a75c7c8890592bbc889d620abf39a1ac9093812b252ea0b573eafe2681b84508af2e8a151cbb0969ab2d0e10a32e1a630a79e8eba38e489a8e7b8898a73d24aada4a3e0c26311f75ab54221a4343cd24db596592c658a749627110974294225d2514e3ea1419d4ea13695e47c509b5d67b24a5e4c63bc532728d1f4759b48713936c167a4941dd972921c44cd705569454e436a1e1a93588eb141ada3e43f070d27244c7527a6d56892a73134ec149e853cf45790d4b9d44f4da57c16267b23e698ad658eb0dacb478ad27b112af4706d82a4e268764cbc50d962b4afa34cb92823e7b112bf2515a2b436aea2155b0f20f4b9eb2d6203f887a16be23c47a14da2155a75296879eb2d92ff))))
(br 137
(br 85
(br 151
(k 8 5 13 0x99d152511f8684a9431f14293368a93e89327d3abf1dea096e515ba08e7110b4110e99ade1a1c4a11ba86a144e4e522a2a22a633746d388dd1ba7142a4d1125a242bc18d121ba2a934684ed5c1cd264cd97790932293a69d24235264e993691055095e2bd9218e734999e4a5cc37324bb8cb1936bbe86bb98a16992e7227422e668723e286d2b707d4b8c613a537789d2362a10e75a0a4c358bed4cdac9428439f5490854989f6490f570326f26d1f4ea2826121c55ef2b1468c6233d06d588e20e333658abcf5422e6635052623e7b10e36cf6222af3d0da42a7c4292588a2d92ad)
(k 8 5 12 0x13a42d5c4a61e1b64e934cc9e91a27a8da08890458c67121513416ec7c839336584fcf44cc4bc7e7b4326307428869967913e8f89f65b255a24a9d1426d28645a365215a2921d5491938b4fd5e7b1f49c56a7a2b5173388d7c4f449ce5de3bd0f087a4cda1b4879433d22d1ab7948ef9293915e2c55b42c352593857e92a5c9421eaf110976490e32cf743ea2a5a1425d0a11a8310e7d888c442842cf56e11a3e88d1f46d43cf6228926218e7a0bad5d0b3da194b21ac992821c45bdd0b3d88ab63f53))
(br 91
(k 8 5 14 0x5d0d26d3db2483057d7d3964a7424cda0d66d4e86ea4c1b6ca4124a434dd1ba41229fd2a790f62e8eb3687f0f2eb31a84579253c911538d61e4a12741e4594995e2f829370f63596229c8b3c8bc458d64fd7429cd7539486943a34928eb97875916870790f6c94a8eb538611e4d62fafa144a57624ae114287a5c1c1c5ba19c7b20a452524f9c51a114819438f984318dd459e434a0e7f2e8869e43693a274fe2ec2bce23706d498fe5d6eca483a1c5dc167207b8fb749e92f758ef50ca1d1c7f3aca35f1ba86b850a15f46aee22890d224d1218c319b5420c6819fdd610d609746d1a431905818249746d49a22890e234a7516bf)
(br 79
(k 8 5 15 0x24a494e1a4cf4889294466ead24e4a63e49c93a4e4a88afc444fa2265222492ca44b9f55a495111121931f31dc43063f295f9ec22349938af9489d22c94a933d222ad0fa49d16bfb59274a44e8a944a0e075b27a1d52655424e533d358bf30a0e103bacf41f63e873845f663059c81d552ad165709298fafe4b4b15e2250625cbf4a4192ac8fa94cf44bab4224d2bfabc7c9b89d12e7594a4ca491113a89418c9225a61c461127275fd6cf617ec727b1107547d528524eaf065b185d20b275fa4d160ea9703ea1eae58c43d5e6e08725d5d2f1f27a18eae0ea0db8b82d5d2e931a62a4850fa6b1921f50e4b192934bccd972f)
(k 8 5 12 0xeb13975a1c0f66d2a67a52e4a1d6635785b77ca4272eb318c1494ef36c149290d05986ab63e5f892a74928719cab60ac913d2d8c714b92a4e8b5fb8422a9ed654215a9e942888fc42bbc41e224b81cab53d42886974a115b9ec44ca635891f2bc25c8b9e8af869d457c159228455d3325b2d4728e1e4569b469b1c69c4596b12221171f758b110a4bab596c9438890f32910a29d8e194a78788fcf5d68d10a87865639f44ddd6af1059b9ec282ad8690d4384e67a6d0755693a8b82b25272f))))
(br 129
(k 8 5 13 0xb727a2760ecf17638bfe6615a648ad3249f65bfc949294167ab79bc944f85fa6c2868b82845c164b6b5b84695b9e9ac2fc82d6d1683cc44f4508fabfad95f2928b47c959f272529e8c1829920aeca5973d26e50e5325325fe4c539273290949f5ca82939419ecad841cf6522535b83a2c9284de7b2965bfd3e4e4a3929658538fb479cb9498c14a994b83850893a5ca57f250bf458b16584151665d7c1167db5d1c92a8e4947fb2e978f2d81f506c114260ca4839e53b3d67822d9e4e52946d749b8a1d76be2c483a34576969d94c942be22a864a4c48924a9b4694329650ebf254ec144592582882a551a22cda20c31a8472a54254a220d9e85116589431174b339b4a38796788b184bb0b279829570be2ea794ad7ca1d2e528d2d892a6c45a8f05297299b8b9095a38a767925829e4bb0c14f8a5d5ca3294ecf56f1f)
(br 117
(k 7 5 11 0xb74dc4f65f3109b98e722b78310f39648214799e9d49ea4c45a1c0939b98c21c93babbe7ab197864ce44588b3c84294d263268624c648c9a1cf62a4f456d2cc992cbd561de2a6c72f00c6b14497f479cc3420caea384dd972f3194728e6594742cbd165655d10a54a4cb988541d1dde273472ea4e68eefa5cf42fd162fca927a933189d2a4939485493745cf4bfa3c959f1f)
(br 105
(k 7 5 10 0x3dcbeb69325220b250f72fa5a7c50893a193921a711dea6ab1255890d3249f08f2629f9391127b2f92aae66f709ea84af13d94a4c4d996879786583c9d4f64450f2f649432bc578a5c959608f35d6c9ed0e232f55c1c9e84bcf29b9293d9491511b25648338d32f55865cbe9624a9e88d64a6c8892524add38aae66ff)
(k 8 5 11 0x9392bfc1e48aa249ea36be3bd2523e778ef9ea348f93d92a75fe4bc31c7e0e47c4c653450a9cf63e9d87adca0849ab488a1b4510d4d4ee9d8791f4949d22a92ab483a7a2855ac77faac888ad27a56b25ee43d261f4214fb3d0ea24c8aad22297c3d5629c92a1e9311f10f25ae9252aea5c7e7a23f3d4955ab126218e3e23f3d3688521d5ac918e878dd18e10a7d77cf40db3d22ab63eab7f887b244344f63ec97b94b25e0e871064f52e1ba0e9f10e0f294d065e5048f0959e90e21d8f1f7b8445124365ec787aac27d623dd0f0f30754845a4cf7253076e892bdc4c5170f1531635924e3eef9eb3e66cb)))))))
(br 146
(br 129
(br 103
(k 8 5 12 0x12e27aa74a87e9d55241d16276958a945c1dca4ed27578ff4443191e4189723c8329ac5ef452669d865d4e3e284950e29d1065254b54d171f5f82849d5fcec5ba3f4b83cc43093b5b505368498a596d16fd2966b548fd4a83f60f314282de0f314149ea0ec120ec9469050e241c83ce5432920e8f4e9a43dccb3a907358839a53a41c8394b8fa4c8cbfd1a16c9a93d8fa5c948f74ba7d5247ca5c1c428b647c9d627d)
(br 79
(br 62
(k 7 5 13 0x6147afc5cb94185294794a9d11a235ca2953a6b1b223430afc89a5c2a4a55fa0dee4d4a97288314a4191b6d0924dd72e5358b913a41b645fe0d16390b9498bfcc835cdd5e364bf4e897152bf7bcac41cb1238e54b9067b0c628b375891f0e34b0e2a97289708f1ac52d7e76a4835a56b9a29c4958ad5767614b5fa2cddee2945c94a834ec8ca683d8bf568a935d5d6f9d854cedca5753aff)
(k 8 5 13 0x94c7c1c45b3a89d14b6d8fc8c47cc9549fecb0977fcac10aad17e833689d34856a529310723662851525fa0c2a49d28883529fce23949d0c15f9d4182755fa3c4e9fc14a7160a34d629420ce2b910a6902c5264653a4651b577fb04499294f5fee50694e842d7edef72dcec4a8c14688518295276fd23423cc93487b20a835ca74a20b73b3f4295829520a11e7720e769d5f9841a57e52d27121568909c6561a527129516df2b35cdc15a710d285318ad20ceaa909bcc4e21d5521844a5134ace2694eafe768b))
(br 91
(k 7 5 12 0x26c3c83f98c72cc50536a84a50ee3fa7427898a6dfe1363f2533172a346c89515e853185f8955cd7c75c8e0a6104f666bb0799ba469b7f848d773d046d4cf291a6e3ea726e07952b64a5cc63e1b25fc7c8f97e366bf37318bf27a5fc9c0e29d5cd7e0a8b)
(k 8 5 12 0x13726e15cb61f5628f12b9babc4e4fa03fb6b1cdd3c893a2c22cd29d64afc2bcfa47caf2759247c7b93a56c83579f54a3ac2b6a7ae93da297783abcbb9622b54e296eb29c7d27230955f93626cf69989b1375d0ee4d9ecea0976ebdc3f438974955f9e44d91a3dc9b99b04c626c95a3e91b0491a749d88dab87b2769b13626cbf9d9acc6f73e895a3e4ee427926623e8d38b042fc7e9083f498919ad2b3ba74a610a3955d3aae49492b25d293387522294a9dca48c4d88dae9ba25ca73b7bd141d5823c86d1ee8d1ba7530a946082dbdcf67d58826cce2951331a3e7907b3ba7592ff))))
(br 137
(br 51
(br 91
(k 6 5 10 0x47d5675a9620cff530afa5906ef0d22ac694a86946a2c979265384f3fca7a98ab3192f45c644194b1071f4a834a7516bf)
(br 127
(k 7 5 10 0x63c642b52b50ccc65a1c4ed2e930ad8f8c717e615d8dd54c2d98c3eb1e763de56a523e23f659d89eb4d96c91de1f4da285531063eb1e762321f5199db4d962224454b3395ac4296323dc7bb2c9356865a1c5894a93638e129af71ef4529a88cce560e28d0a14651ac72544791a464831428d63da4c22c4588c72fe3e7096c8f9a4568ad958d6234ad8f91fa0b2cfaab)
(k 8 5 11 0x15af72671f0ad7b847c1db20c72f96e3ea5083116ad8fb245788b2c445ab63e930e11a445a754a5888b648af28b11069238c245a9416516c9b492b0839d8bb2b5b2a5116c94388d11a95c3495a9d272f14b5f893578a51061a54abf7b8a149c498a51f64eafa983eb743951eb12a64588f83b246e9115f95ea5af88322c889f499992499cc6e97e56c34385b2365924f4adc9c435a73388895c348b4992e5e14ba99052553b459a441516b91f414a3ed4d2a2549d44516bf0c62952f6383266271262a1459113eab63eab)))
(br 181
(br 95
(k 7 5 12 0x47aac41adcab88faacc60f2ab0ab1d4e2a563a4c1d51e12f3b06d348715293b1f41a7c60855c34dd478b7508af0835596e4fc7d2a13e8f20d3a6101c48f1f28b1155863a834b32464c7d2f25f274984c63e47d27499c43a8389d4d2a907134a753e1a434a556e8b18e22c95a58c79391f28aff02dceca3c7d8218c95863282c79d96cf29352893a4c57a22f708f1f55872a4c8faa53e7d)
(br 86
(k 7 5 12 0x14a72da49994a638a59583ec54f6ff28e2c65e8f8e14bdca930e232471468713dd0a2a43db94fa9f08ba58af2971f9d8384e28d5a40eb1f54893a4c3aaa6968b4f96c5292f15e77c7d261533107560a953e0638f831c7d2739538a505b52885589ec18e3e2c62aa5a4c54a7cfb230971b4c79894a729ee27d3a11eb108f4285b659e4fa28447c93d7c70cbcbe1f53e7105f649e5161f6d2ab)
(br 140
(k 8 5 13 0x4bc60bfc5368e49d1e931279792b0a9a295dfe4bc384da3eb04af49ac4a28af3765e445fe13a4795f471bb2f49a94ab9fe3aece214c62bc8345adc2a50a152856e84b91ed339447bdcda3fc8f394aeabcf7468931aca54e847cac47bdc9d11a2148d358af222f74798cc2384f745854b74578934452f270f757a2cfaab15222cea4683867a4f478a912ea52344588b3aae6c649cf70c1468c4428832148d289843a927498851d52754a2cb61d41d57211b472dc9c468b94985d54a2e9a0830fe6b184a2b94e8f715e4f0b957947889174d274fa9f)
(br 149
(k 8 5 13 0xfa971453bc58abcfb2307d9d94a09e9799bfc999ee4ccf74788b0c914a8d308f745da49c9ee9711146a3ede10a8f22d5210aef3fc1a4b6a69628f1160b2b1b4abcfaab0a5a38ab478529f486a46a723e5e25d2311eab1568b275de25e49e72ab28aabc8d5e9307bac51e358a511eb11628511e51d39388d68d1562e4a29db7860a34579fc548f758a3c15f49b78fe38434aa50a25323499c4a616cab24c1c5baa945893ac45793c578b1b6a7363035db5564b8b169d34558ab152857b9a62ad5e71274fa9f)
(br 62
(k 6 5 11 0xcb07296d1e22dde930fe24d5e25e9393ac450470a2e9209d22e3e5b24c5e18f1549d2e1eeef22d1e1262c5de5922c5c845ae5276957aac5788fabc72a5cb1156a91793a9f)
(k 8 5 13 0x590c19d91153ac4a49b2b71ee2bd0a18295458234b2b11b2b7538b43c8a74989f24d27588d924cab9b2366964b4ab842c4ab428ab27d1e2dc8fa7d2a10a7b538c934c549474996c82aad16b91c22c5fe1ac4a98c46b84754f8ff34c46a72791ee64da5562c4509ecb70d34e5413caae862dca9aadd623e971c236c8c3dd96ff0da47d923bdc2930ae23e9560add4e324386969306b499529f23e75adc4982f92c8f77895375b2ab45904648ef18e57588830b68511e1e4524f2510d2a935bbc9784ed2e3f531b2516228b558831061a4da8d1b275a2d6e15e4eae428956690e54b9fc0b68d1768a214a73bc8f34846bbdc27902f9df6316e8a23cb734845bbdc26d2463bdc232d41559d52620c2926b47d822bd928d0d32d845906b93aaa423e8a8511e2bc935ca753e53))))))
(k 7 5 11 0x116c915b1f27a4454257ac42c4d33688f96ca12bd1a4e8af05957ac4fb2304aafd4a09ed7e233395869b24948a74a68a1f51eb165bfc47ceb1dead1632b4b8790af8397e632567f8ad9196c3d847318af48cb70514b2ee8fc8c318ad2da96522727982ac4fa20a70816e0aad8f9053255f4b0ad525c2bf4bd169308d254a25f90713abf829c220c75c654e06b49d2c386964141c57c643491f4aafd16b7)))
(br 117
(k 8 5 13 0xa519f151b22e62a07f3b0ee6c9754a0eab91171525e28f0d3a92f3643f9df4782a952619252cbc11529e447397a4c1ce5e57558829572f1054a916bf5b88ad1c45a1a850aba9845c567a25c8f95845aa6329313a08e698aa859f2725e4c49896e4ed4a33a384ae6eaf16eef9c8a284153b57d2d4b47868930adab8d312653438d955cbc514d95b87715ad952bbc318a14a56e0f32b0ef3b0c2324866352877a4d56af8ac8c2088b2b5261a50e0fa4117ea96793b1b47d55843d2ca0dec1252658d0f470775fcec4988b26f4743857afe765d296a483bab6ea276774e8ab57c8d4a2969315a4ec8c9d93651d7ecf1362ac87298a95fa961b1f)
(br 127
(br 101
(k 8 5 13 0x3dc21c8aa36ce19c3398c773c88710a777baac1dcce831214f85767b15b3b4c558f790cac55e2b230b1909571fa46cee2a2ad210b14391a1dc17d1a79558aec55a73bb78c71d498a8455a54254d64f5ee18c41b1e2a8d1ef2b3389e8f78cd144286d5895d0db19558ab18f19059aea6d1b15a19849b87bc865645646a7152a29692b45c8ab56cec498ad306af238a923276c734e0e2a54512351e8a90c1cab93656885156ad9d89315b5791c56827d)
(k 8 5 12 0xa0c7c9986b10aa094def3d0faad149515ef1911a4983be7b5f1de835b8ad27a56846a84c2c75583ca5c831062b4f224d3b210f2444ce615282ac93a2c64528a599c465624e46bb1438a852c4452c8c5894b334d834a7b332674355852ccc29643190d250cf7465722fc63a6d4b159d92306b4f62255e0f33043d1622034a34a58ad26462c4a599a6c234ab10a52847bdd566d08f5598c2155677b388f13a7717f6b4fceca62c458c445888aa66a588a6c4b8d6a194913f1199aac14dee4f9625f8b14d8971362fcc6a5136b11629f888c714a970fd5293f478ccecfad3))
(br 131
(k 8 5 16 0x13b2fc3652e5fcbc9aa224ed115faac8fa5e47d2f5587f24d6e2dc4bd3aab30ccc1fcda23e43d2c8f9ca43aacea06b55b3d0a07f5098293129b38a13199d1a23e930ab23662c93c864d2c43887235926730867a354126a4bccf49d2d1627c9a888abcf7a6aacab9353dd563f696cf19e33cab7b8c112679a5a1cfa2972f12e932ac45a7c16e96254a112a1b542691627d82b3e5622d1f4bc8f84f9792e870c78faac97a7c24c17d1651cfb553f6961933155b3e66cb057ac4fa14ad9136959b24454532596870fa939781ad2995d7c8883ed1596434a2c44cf2f55b4c589964ac948af284f2cb25e54a6ca636418e8eaf22257db44992f319113650f4515e51622b125e31d2f5893ecb2acfb23)
(br 119
(k 8 5 13 0xb728a4456d8f8ab15670cbd5a24ccf13cad1271599b2c55a8e0a55490f2f08b4fc56662ac52d3e55a0b279eb4c588cb28a3a88f12e793dd56a90af63996930792a443a0d9633298b11622c50e2c49370b2c3c94947cfa0d279163a09f48a4e8e104b9e63e7d17aac34ec616e7908765b86970510e2827d558b11a623562cb0b6aba2c467a20ae122a2be523c9f43e93a455eeab56c8c49e8e1276327a51d974b91824cfe3e845cdc45a4e9acf19e58dc234c6993e8a2ed4a19c9d49cbc5b59e99a9624d7614a93127388fa5b4fe9f69d1c2ae9627cab2b5b20a54ed7e93238a89eb4c55d5ca193d3e8ab33c9e0af559773d34d8c33c9e2eccfb6c84a6c9e232b)
(k 8 5 14 0x135067308fb110d218e3eab33c162829f49aafc8a9b36b1372fcd22a4fa8f0faa54f886a7c4d82a4fa9f9ec44a597b4c5886ca950e4443191130cbccf65d0c86847c45564348b6784fcd4a525e9b14a4bd561dc7d4f52f4fc45a7330588b12087f348978aced3e1f50525d9e09ccec97aacd30d9a828ab68fb3725ed343ac434aaa1f69282a7cb696d1f68a1d4a94bb3e8e20a9f3648697ebb52cac232c743888a1cfa0ee9b4bd624c495aa4959627d4f88723ea55d89723c4ad3e5f50a28a792b75d14a6b579412bb3d13ead8fa0a4f4ad1494f91f9dccc2c53f45889f55723)))))))
(br 83
(br 145
(k 8 5 14 0x579de89ce4276272f12965856c667a364cb8abfc4e4ad2847fb2cc68721e2b47b4ae7250c49c95c3e0b39898ff1823750d0af2b3cc3d96930c16581e6570f31cae214235c2790c18a88d12b65c541ad83357086b18c95a865b22aad035cf4c60dcb339948ad829f5265acf70af90bac57b1c2bc7bc451a8198c284fe4a4f714290badde286754a5fe6d3d8ef1730f19660c144be930d22632e1a32d0d60d141f4a17583e95a86d5c44da66d65d7465ccd0eb103a943319e59618e2a4e43693946c3c57a3e1e43ca6b2f87a06750e21c55b054982bd399e9155698c57cac82a23033d887a22434f769cac55cb1699fecb43b247f9de3f90a20c4da558227b0f0f6868bb1ba957f850aee1e6320a4151b03046d05d6ef3c8759fd1f273030f22067b4da543650f75bbd3ab7)
(br 91
(k 8 5 13 0x46d7c2348377a22ff1df0f26293a72274857e8932144291a41034a54c651d6b20dde939ec2543ca35de47c46a0c50c3ea6bb105648d23653a2671f1ad1a24d0a8b9e842a2c4a542bb8cc4c1058fb054226e1ed06a10f21e4d295116859e87f8609a506a122685a6863026e3e7934a5467a15fa47c2e55d8f96c8f9ff370858c96b1172910a22e7a22e531f10b192d9a53a33c8290589dec41442cc61e4f47927b298fce51b0309487936455e62859ebbe2622c6c95322ebe116852859f379384160621479235174d22653662a0ce49494d8ca6a4661a4a505b5cdcae935b588d21d4213189a747942d0e1eeb)
(br 103
(br 129
(k 8 5 13 0xfd325354a41ec87a4dba4e8fd1ec549d67b2104119231cc45666b39468857e93a0820b1ae9149d3ecd4a3cc44e8fa0da7b94854d1d297edccca2c498a144eb042ae7b4e85b566bb47196ff142459d6939ec7c097659d482348fd1826d12628f1f7e88b3e9d552444209b47d5891a08b7e9ed3b190c99c86913ac18c8b10fb3988864c7c42c448e13a414fb4d29a7f92998ccc468c9415161274d20b3570882cd43590ab10dd1b4829f476939cdae1e4f44e4f6e523e4e5ca8d0b11e67299b746088d24c7b389f52f2b)
(k 8 5 12 0x4849a87d2349bb6c7c3a91b190758ccc40f32f86a624f48c87d5167a9306949cc5173306d1a44c6722546d349e4854989712f452ae324795490a126a16ecc4ea23e63085989a498a8294cd422c4d6de6398b251a24c9cd140e3353a88d2da5c46c14fb2b2622f34d4f419cb393526b834f6a26346cc656ff22a22d1522aa121a43672195fa9393860abc4acea46b2c4658227327458cb11a54d065693878b5c3c86865c542851719a190d9592cad9190317e9966e25d397790d95a4e3eeb))
(br 127
(k 7 5 9 0x25f133bc5698ca1846686376570f65a4c899331429e87b3662b1397887cc481cdc9e919a2cac4a61e4667a8a9e5968d13d44656232e115b29257118184f65ec72a68788524d8f4321e10a6d9bc0c3e9212229edacdb2b65ac43f51195895c860648426f539ea071f14387cc42b41e53731878a97ecad96c9)
(k 8 5 14 0x4ac9390d8fbac4ae6e25663578411827d2be3f030ef468af209720caef23ec1063948eba6a224dc3bed65b9cabcfb13093a34fd11b4d2c55e2724164e8b8f92b2724e5fb1f81b242bc57c860616c9cbbe26e1045a162632c284b24cd0a2b44192c9ba168f134390d1113e90f2b256f7222958f24455d31894d161ecb0794692b1394161f51304fa5790f1a624c3eb04d3abb2d0e11b2b12660bbc4a66e25c4a6722e61b375e6565e4bcc9cc1779b44b8878898cf713588959150bead11e4ad624c55a6d65a1ca28829519acae630f10f15ea0d3457c165643c47e625cc151624c58a66cb2660eaa927a1e8b438445632b08e8b3dc4d932f)))))
(br 153
(br 62
(br 85
(k 8 5 12 0x1112c64f5351394bb3e56cb19695a324f4d30639ec7e22f711fa588fcd6ae2234504ea963f3523e56c9dbde233da086925e8f698690ad9188731e3e394729dc34871a9b4e5e5f12633b3c72a7d970713513b1f2773d839212f71169bfc4eccbaf91913e9d4e4548b25346b429a4cb9789d172fd1fa2362aad8f863c3c8ac7c9c8c63958e17c44c55172f4984bdba931fa2262b1f528fd2bf4d23e2c5a6958592b5173d8891f0ad43a148a9a44188f25ca60dce63193d4a44e9acd29f08988cadff13)
(br 103
(k 7 5 11 0x45d8c3067a4dc55d82b19c44593e9b2b3dc24d1608dc49393f8fc9e9522a4e29795c3c9aa222a6baa3c1c3488fb2c4596c973a89727a9511943d3a9326aa6a358226a20e7a47eba4451e5b087ce65693d356303)
(br 79
(k 8 5 14 0x14d49a7488bfc4e5ee534ff4e838b9441a745342350f3d8889d1a65228aa58cd46764b0e24e89cd2c6ea75260fcdd2c6226b1115c91a13c70a4c8e4ec8897265215068b27a838839c5ca3f4ad4e8ff0b932a765626b114e44466e44d0738b9456a74d61071320e384374833abf63237424cea6589d2cafcac3dc275fb1941ccb3b45c0c1a62644d164f62227a42c4d2b58b4c978b16991123ee581921242fd247298389bc444bd264be234125e9d8a923a2c44972252a923b943a93b58b4e26cb)
(k 8 5 12 0xad5351520e23d1f2d9211116ec4e56445214da948891ab109d6e89d2564a53ac19a8ef1ba37491b04eb07698b91fe63b047e9d4609bb292224848cd15fa47e2b3b89881895c562747232456264d6470f056c4e8eef12b9b89ab0606ff7089dce487a221b47acb1fe535ba13b9c9fe261fc48d2f87a0f5b659e46592f4ae7a8ab043194d3f9de7fb4d6293070bbdfe3f47f3bc2c622ff959113bc49cbd163640b66315a8ba4bf48898e8a94ab19d8ef41cd91ff11042c4e764ecb63bd1152ac5a60d33065f1525651d8f1315b072469792f8392f89b859687))))
(br 69
(br 85
(k 7 5 11 0x23c429b32f044d6e5e8cc444465f070678f9070b5bf66210e9356a2b0f21a8885699e2b1f9d85948aab63f4313b8789eb263efd0b247db24f4a556c46be324fd1269d0ea454da4ed194e99c284ce4f683491060be932cc3424d42294a163844c563f5d0f21e46a1524f1530d27512d90893a8e1388a53c8a58aab65f13)
(br 103
(k 7 5 10 0x5f12aa3c1c0a633a34a291fac9762aef0ba43cce4c4be1593282d9c60e5d4f8ea4c51511943e633d28e9d92b98c3424e1e16c3fd1e0efd34aa444475548652b24f5b834a748fb06ba2ab21034aa5961e5ba38507190d26e84ea3d832ba3827d973d3741a4751ba9f32bf44a86741895c1ade6303)
(br 91
(k 6 5 9 0x630c71123e3849e8c687a1a147089793e8618d6b33b64948efa388fa53371df470c633a1f2fa091f23f3723f0f8aa4c729fa21444cf487bf4c64dc9f25298c3c9e3f431ae44853e87cc47ec7f0703)
(k 8 5 12 0xfd8c9194c4c9659151faa50b2c989c3c339152a33d89c7c445a64de06222dd22ae189889bf42b626e177d1c7791f18f0f89889c3d932f12f8390d64911172f73bcc9698e13bc36592325a665cbc7e95a27a470ca988a51655b0f64cee26871ee1a5076592b2320d34b26e6b32a56930c1958ad3f48cb04ea48652a9819112224e5c24b15a444963b05b3493137460bf60688aa4b78609648e11d031c29cdbe964e47e9d46eca66e93898ad0b6930833faa43a952446be2a5a75127ab98fd9893956883126c70ad88d06a31f2be549a6f72323dcaa965909ef31145555fa93c64cb03172a083f995523f63f079d894c1c435eed308d31871294c9548cbaf85c99449cd2a94193b10aa969c4e5e9f))))
(br 85
(k 8 5 13 0x3dd191ee69c1c89c547f9076583fd43597b865c1c89a0e4be4e8569cf4699639c865c3c4f8ff95c4d0a44e321ef0f0e3079a8959c4659e40d28589b4e2a8d20e1a413f1383cc50a56d0f44e721c252c3c348711dd4b079a88784fa16272f8aa7416e851125bce62625c9ca84cb11e294ff4b9dc90a160edd10641c83b2ce22743ba96720f2cb12e4fc1c5ccd50a1a498c1c65a0e3dd079aa14a221ea50d3070ee83996710d26487752ce4cf0d2be8f8a4a745b98c42c6464a7e5e27427e2648597414ac97b4e0e18c3bb2ca9adc19e7654e3ea58784ed3f1327689c7c276271509d4f63e47c3f9dc85fefd069c4dfa2561a1ee10ed358889a1c32e0e1ae26d33dd1b3d3f6b243c83b2c5090d4a8879ff634699c9ea1af7a290f44c4aaa31f07733c343b94344b754b11)
(br 103
(k 5 5 9 0x3bcdd13e1e5c30d21e04fdae8a8d28a4fa561a27dfac11823dd594688f4e9456e88cb05fb03)
(br 91
(k 6 5 9 0xd91b2e12be8798c8c89d0c141cf5c22633d0c71f0ce98bfd370322620dfe18c87386a20ee5d11a32b74f2194a110e8d1423bc872551b3d065439424abf582254254d30310f3bb8489a1d3abb)
(k 8 5 11 0x11532414588c4cda31c9e9215cb4cba183453851a23428b13889fc46b1c7ab122a648839fc38a2a8d37409e5b4792b3f915978d31766790bf54a6312e44c4e93b69bf4b650c770ee7ea15963052b11360b2c4489d879febb70877b4d131063d2275d0f23fc60c553b898c122a11ecba2c447a8d083b844edee8f658c944465cbe270d588ff524d92566c93b11e632dc4c50c88bfe924ac6323e879dd7250cc789aed4a87052cedfa4ed0d4bdee4ec9d9a447a7a145fb034e89cd6488885289111fe8569cf42892b7b9a70d588830accf6771f0a54ae1a0b8a350f3b9ec4416d4a254ee4ac7734b4c5651a47c52c644651e514e95912a2af194ecee7a295117ec0c8883ac440ba7f89c3445572fd4a91540c8aa068f1c21ae5e1c48fa1c9647c9eb4e771346b2d829f))))))
(br 69
(br 160
(br 137
(br 73
(k 8 5 14 0x42cc443cdd94cdc9e843e0b4b27a85b2c9c9e9ba1570d9cc7c2fe6e5261e8f90f4392743dc217f2720a24e94ab6930f20a88c7d57531398f907a58cb4e42f883b84ae6b1721f5127088717244dd54b0510d1569ebf6bb311c23e8fe3388519c4e384a52b8a514ac943ab61f3b1397589cc14e19389ca23272d82151f9cbae6e4e47082e9fc8ecb20a4a672af47e9613e7507f2e856b053f291274fc148a9123055ae15fd1c468659b97e4145451337528bf0791d5299b97e4f556590759b956851294f66e5f9054dd4a0a62ba2556c7b188f99c2b5052b85ccf464ab6d2af03eabd12ab75905129414c7b5afc0bf6344aae4e292ad1124554b5d26265d0c7599763042d56a21f4528cead8adac5a61a17c4ea944e69ac99d969a4d6e1f2f)
(k 8 5 11 0x8fa9456dfa86b242b63e2b5b227a22a9cc3d5b1f648c7052c55d71f97a1c1f55e26263658a5abe0e1fb6d436723dc7ec9e222d6456b6c72224dcd365911add8c4468f27978565398fb1c8fd2c436721646b88bde769f21e25ec9428eb05964cbd5e15b2f888a514a86ce493c45ee4144554a894bc21cc915aa54be1b392720f7519ea4f118faac25446c1c97a4e2ae0f5908d2cbad5e23490a72eb1fa5b6734b6c90f18c98855baca4c3e5f5b1d63ad0e225c3474293d2536b1573915682c9c4490a9cc3e3eb7))
(k 8 5 12 0x4f89f24e4288cac2230d05b86cac86aa59ef712652d3e3dc49a434b6789f079a5a4c67c4677072524acf20c62764a5e27a7d12b549fac944414c98bf552930fa06949c15828d67c3c88826ccbaea230d50e5e2ac9f139979970d95849956a5c9c30443a94ab88cadde2232f14388aae0ed319e1399ba4c67c564e1315694b3b02765e8998a1aab27a9795322a8525f5ba4adc8a87d2355e4d50d16f314288d262c965b3c49e628685ccbc15acb9eb24829493886765b3e5693878a1b3c9d8b94d6873d1565843bd4a498b92bca955a240f2ad0c761529765e21c54b3d971502ad0b599cc363eeb))
(br 137
(br 151
(k 7 5 11 0x9f1b257a946cadc759ec32caf4f869559452bd6e5914a1a76f0c18ab2caf4f81a62aa555b1c2de622dc5eceb9ba1e720ab7ebacf61a4af2acb71565b94b518ac7c82a1e092b92958e20aeb3d8bdb1c23ea5758af0ca9f032c153f7b63cdc1e444b1d4b0f16ebf0fa8690f44aae2a93)
(k 8 5 13 0x2b456b648291f9c89bce6520ada3a0eaf1122b42ba242b62a7da5c7c98a720c7314e512375318395b0f9d82e95a8ac3c5f8bf8ad1dc2930b93d8b97e8a9112b910631d7e7d8f849b2c57a0640e9a5de0afd9b90315ac713749b2c81c1e5240c65c8443852cde524a6071f9c9071fa2be6f2114a3f66e2fc7bd7e0f3107d2b62a0faa5224ad14a419fe965bc2eafcf79cc7e769f083cc5ee1d6fd4e63e15f0723e0fa8790d0fa8956c7e76fd057bdc569130f9d90d0f6898fce54a43c9ea871f02270f4b8f89c9fb7714a872722731f4a6d63987cec90844a96fd8fc5526ab25229b0f10e9ec1e6243d5f0d96ecc6862bc52e536b17e4390f414b6a9b29b5a4e6e21c1c29d498e13749d6c95f212723da96365bb29a393117e4f60a4f5568915f8a8469742e956899ed0c9e903a3ce63eb7))
(br 129
(k 8 5 10 0x9ec1c9ea6a52e62cf26eb714329a9da86cf878cf14d3856e0da4eadd9f4383856a949c849cedfa9f2de6f21067cd5ba3842be8a5449ae0c94dde62cf263438783069a94a7c14afd4489b14375a24c6b79bc64a5852dfb294166e415354e5922735b15b9b9f5594f9312628d112a50da4c4ba3f54a631499b935a189d5cc156e20b6d1fb39196127472d93a276b33d0531265f6093a2bd127d135ad869234dda9cc59f1f)
(k 8 5 11 0x22aad0a98ab3c23424e9665296cf8fc1c94a2a23e6523f156484c4ba0bf1f348eaa967c3c9e91533dee3852f262194d21f5313ab3e1f4314a13665c567625e9311997aae0ed32522369a2c6cb4e59e197630cbc1cc65e284cba192f286c919f35436764545c832cdd0f3b0939b90611b37152878acbc9e93943865852cedfa14b3797a1e2ac92767e83f4cb3b8688d2a62a2730f9889ec3d153eb3c2bc8915a4994952c367657c4994b0d9c89e87d5483eaa513159783bcd452a6b190694d43495ebf15a1aae3eeb))))
(br 137
(k 8 5 13 0xaf05b56c546e912364694acbc3f8bf47cb63de5622a8d254f6ff1151fa79568dd88856c14608c156a93158fa1c56a1e1497ec3e561e5d66e8792be3e2e4af22ac117e8f9e52a17e79149414f26b07141672485fa3f5825b63a4c4f5154688d3d9153648a9153fb2d0e43c82cec42bfc8a9e49d0c7a58bf8ab0526e11962157234d521baff15311188850cf111122254aafad92b2724f623230b244572730b25ca149d10a25f5b41416d133d6388745442cf4b2794989cc8ca6a14215fecb45421643117b8893bcf710a18d5b1507956c142be5e90816d1a7956890d5e233d8faac222bf44834c5511549275c95715685097d3572932731f4e9472ac32e8ea9698289566b0a6359fca694588ae55e2bc215133926e156878f88590c45ee9f)
(br 145
(k 7 5 11 0xadcd5114548f91f15b438abaca58ad4d443cbe0e26a8a87990a4e1ee10ef888d344469bfc90935ab846abe530765a7ca18454f343878a4c545aec68796b42cf6222863cab54529625d973508f11eaf87c465622256d296ed1413a579c485ad9ef351963583cb2d5a56c8588cf60e52c87c447b9395289cdb61f3513e21c9d4295a27af71ef3b88c563eab)
(k 8 5 14 0x19e878c794c1c3386731888bdea6678ff4fc7c12688854c55ef2f43dde52d0f21ea920a10e890ea87ab6a2ab8fd0c3fd264f87fab4f75585594777bf60a52d058f8ef888829fe9311e3b9513965e4856d08763086fd396221e5fe11e7110a414c7639aaac396221d4498866a82b3e1f2b09d959fe49c51dfb2b14993893aae871508ac9d56242871529f0fd979214beb64867aab95c45de0f66ccbcfd12b439bb1119657d2fad9ee23c9cd0e22ab83b4c7795634e2a26a9ca4c2bc54b2e6acf272ef8784ad9f350af5865e18ca9678a198ca955c563eeb))))))))))
(br 101
(br 69
(br 91
(k 8 5 14 0x8324d772f056cbd270f056a4e1eeb02b54f2f7d88119e8d23e33d076b13157e424bcdd6c9414bcdd4a98c25e67a0a799e90546a9c8f931131174f2e59089ecc65e4bdc24253182ab61f430954be1e8389321e49a354e08970a4d3e2132f48490a1a19483a1ee540912e11f641ceba98e11c281325268756ccc25337a983193747d33a9a6c1b50292ab4ba2126329c879257589894d92d0e42ad3c9254a46785d94bf413ea6224469e42266e4f57847d0f9891fa39e54f3d4a83664b37084a6d124943c96b57cf52a1735d27a2e6d32546887d0d5b1f82c0c1ad1a2048d10fa19e41050246a4d5a10f3d0e111b3111b1538843d7c43904f22530f49ab5b22544aa344092a2551b0511f82d642343491a791fa894abad5f13)
(br 103
(br 84
(br 129
(k 7 5 10 0x374fd0ea950923fbdc4acf247c9aa3e654ad2e4447d5384d4eb190a73ac953e1f7190d28896c7dc3c3fbdc9591f29b196e89986353c65297e9e5033d1337e84ce525d4f9332572525698888e36db3d0878a7a3cc4c629ea6dd2662eb3120bf50321)
(br 153
(k 8 5 13 0x6f0fd41ea6811921dc8792e3b9cc3b9a43b9541c4772a89ec3c269dcd2534988fc54839bb2111e24d0b3d379e43f4ce154c937883912733a8791fa6ea4c3f6b21567a6f34a543f89d9252e4449dc3d0254c8690d8890cdef712e26c9e13d123a886992fb0391fe77214f84f13e3dc39d3e3fe0cca1bcfb8acec860a99952e7512e330ea20e9ba99bce63f443e9a771fc37912534ef3d10743c771d93d564a18aa54398793b955296773290f8acbc958dd20efdac90798c85265d)
(k 8 5 12 0x10f1ee465f675886cbc8cc8486a5eeb39d4c8a911222819788abae3e28a6515c8ca047b9bc26b193a8ce1e464811f647e2aeb22af72424c5219aa5e0fa7ea0531a0898cf43f4f28153c3cc743045642484ce2133d95bbc1fe7a4365efb9f84a5092ec549ba1afb12e25cfd25e25ccb091254ac36c71f7593b30721131575fa0fd32cedbb3d1ba4bc32b74aa1fca0bf52f4849a08564877374fdb1cf46ec84a6791fa2490d269152aa544de429786f2c33d4bc454ab219d86911f9ea6b6d11950c568621a9ae0c9092f75d1460cc1956436d7d883a233d27b2f849761e93)))
(k 8 5 12 0xdb03087c151a930da9711520e81cd483a4d1a12621e66fb11a414fb034ba7c90808a9749c544ac46663f4a39033d0ca9092a9775849d4d4704f2042da867b3710d1ad2613e672f1154452922a4acce7a4450d0f2204ca6d2324acce5ec17d9051479ebec42a226484f622953a814cdaa14083cc651a978188890d64a5419c324933d4a90927a95069299e542931459e8dd4146e94d369e54281133298649e67a50d03829ca8d87a9c7b9d61932f48483a22879f4e64bc0fe9b8792f7d9f487a76255150df0f31915b9bad062528d1f44452a135a6c645c9024ac967b3f0a73e84a5130507d9ea55fa112224de3ccf5d61315768e51e7aeb05daed66431f12e1825d2542ea04878c992a347625d2520a8d1252ecf5d61d6970c70f3ecae06af))
(br 79
(br 137
(br 151
(k 7 5 11 0x7d1a61aa343a8c93e93c3e835549741eeba0c6194eb0d13d3a9f41a90a8d9f85d4343ea9da64907b609a66d0de1bdc22b46994cea34c444ea3327929089389d4948553aab4ba1a62352634c94a4c33632aa5562a292ad869c45c95ac92485c8d3a69f4db33024a35724c5594dd5a414508d73715d20e7146ae5262345697246cdc21d729734cfac7)
(br 157
(k 8 5 12 0x324205432529a95c144ac5d4683890a1c47f30a34186ba5d50d64648c9469f4369054484929b194ac41495c44935910763892b1c972970524a4d1a1850714c9f925349ac2be97053eae419271b68999bc72a05c22da72c94125035d98898a0e39470a5e3f3310d70892905833f498711fa7dcfc454e33314b9b90c868ea27b3321a142e8c1209b4408e27d93d22a5f99926b239490a243682f9251a8124a4f541998494b32157b24faad0650925f1687d5dd921f464a9b33348631373287d1a5fa7535929125211fcd31f61a8fb8a8fb0fd8f9d5033f192324720d512554485033d1bcfe2631f3acccbaa9)
(k 8 5 15 0x3f44f672324c68d11a14319aeabc1251ab92667d8fb208414cd0a4cd3924ab40ba3da57055081c58e256328cc928d5c8388154e23aa5cb2638cc4c46a1d4e1c2dac3247a2a9ed5a3b090b8447c82c19f8e1998694fc31b1d4e14b82bf4194924152e1ac839c5828d5ca4c104d21fa69b888508269a687f0933893144db440e6f1f2e855065999a4ad0ae1122bdbb450fe3547cc65d948651bc1563e5d3aaa429b293ed524a521728a92347ddb62a4845ca1c445525d7e9391a6a0cac2a48da588125d8f2905497539aea831f9e93d2972b41d4d4e60a2bca91055c8755494c415725497920cac25d7254c1c54992ad929f41390fa592166e0c6548fa41a3a9da60c1b7a4c1c4ea4a4faa9222609ca4985cdc339a383ac463e44488b9525afab666e7)))
(k 8 5 10 0x4ad4b1c22b33b43ccca589ea1a75276879989ea42d310e84cce56ef2969f93f27ea9358c78293f9588c8bb5911a4f4ba9307d43ae44a54197a42a999c1c58e6e0faacccd0e24c8accc5655a87252494a99f919408ad0d331c466f219d81a67e9324217552d307d27aee27b193245690d3ac467649cce5efb060a345ca521a54ea98c857a046305696456d74c65d9085687d53cacb093514e5cd74a78bafd3ec7e0b03))
(br 115
(br 84
(k 7 5 10 0x13d0697ea54908411dd121fd15296b1c3c52e1f13a092144ca2cbe665d13f47c105130fa089ec3c12bb1cf61f417582ecf41be5f4d14197c3e266313d3be621dc389bc792a83f9e4d2751fa20c4f66652e1a752764f5d6638f831a9c958953aa4c4bc49a8a4ed4d98cf4eb33878219bc2b61e43e1a750de99c444990f5387599d3626c9)
(k 8 5 12 0x7ed85df2b1532e90f4f5c33322a8783fc1d2a093209fd0f82a3424e7e24dd644446b84a987ea8526879984a9821d50575a4c4f5273387821e66978a6b948f90b3d87a4c8fb246992e8f83da04fe32497898a169a9387a3626a7086d667e7590f11fa589ecc47d87c1447e961827f9fa1c58d0e0eb2f0b1d06570587bad2622a6f0eb0c98a87d8889a978fa1c1bcea1bd0f358ac93d1fb5988836d662b1f1118fa823f4de10298cf41026536d64ff0743a4e661930f3ac0df3343d1a4943ac7c43a5e4f41b4499ececdf3311a2830d3ac3d929704152f2f08d209fdd64552f12f9e8acd262244488c94ea70c7e660834108210682416d72f1c23accc8aa824a5cb4b87a4e26ad))
(br 100
(k 8 5 12 0x7b9251d70989ab48995ea72264f43dce66d5684c6434353c140f226616686f739892b648aa4a4f46b84bac27cce261c4ef23e17e4a1be67139da5d5a1b486911a188d435f611b3d09e99ab626d953a1c41488a0b2f7788f9bc299092a84fdfb112ca1d05899134148693d82cbe1e0be43cdf3b09e9be1e4365e6b10d4567e454e24ed2f89a1db20972fcfcfb0ad82c3d4e2273f0ad75c7c15b139f8eb8f8a6c4c536266f87cec196264be1e2184f65f0f568717e9d55293)
(k 7 5 11 0x45439c1c86a32fb0a137a7f131135097327a86bed4e204227474b9b444eb244d42d956a1c26638cfe262ba82a361e0e28d5c882a264969607137c4e671f18f89a1b3f25690a1a071468f60b0f568fb07fa6a3e4ace31310e38ae42328589a3ea711f8290d7d890ccc4951f86a424ad1f9ecfe0e0df253ec37ccc24325a5c7c4f525072972f92514192becff3f89ab68e93))))))
(br 62
(br 85
(br 105
(br 137
(k 7 5 10 0x1ac9fcbcf715549463ce65f3306395e5e4bd1518e918fd8a9ac9cbde8231c9ca7c1bd8e184854fd06668906d978fd0de215631553892a3dee111494d35f99cac9d88d35831e5f3999905162289054e0a7afa5f2b2669f11a4bd2e21512c7a084692f3dd1f2b08997b1c2258e20a6d64a7caf3d)
(k 8 5 12 0x26e2a26e864f51118e4f84fac6ba9bad8469629b0f33d49846c54d6ff136b48d2889050df4b9793514d54c4666f713b5344f48737c24b4a4292847cd45c8d24167a6f97c55ef2b0a924a2262a6906f4ee4a9ebde5e52c484d74f0b192c44a4a7a1ae4a149929ae9f159195b14fadc84918699796f29af7a7c5422ab192c44496a62a6af897b5c95119ec2656ef26aaf839702c797a7a1265f18e7bcbe4a4f4a90e29a9555753997812e6b31ea66fa7c841bea631e5e29f530be254df2f1ec966624af71257ba1c9e895ad843d149ec447bc865e6f242af9581e68321121a0d5c3cd2c11b5d3cce4a5a43450754468a5866a82d443c98e4969f330b163921444c62bc8720b6108a293ccf64707))
(br 99
(k 8 5 11 0x90c3d071fe25e9383c949093d1ff21878839dbec0b64948543c55fe1f64f66b2187d0c1071511558c3df629b25135728ae95d9ad66a72183ccc4d9634196310a10b3d3cd05264244d5630f10e1627584bfe8625e4d4e30703996335afc3e671f15a24c498617da5c854384153e611073d9b44988393eaf3dc944fab421e2a3be6a8558856c1c16e0f252728f85b4860f3d0934695b053cc8c4b93324d620f257ca41e5262c6f3254686d0aa8513f4283c95cda930819092ea90970f240c94828d9e8630c68500f31f7f97ce68d20a1ac4690682975692323f532672f0931f8a62ddac4251556890d350a7ed0415ce61264fd04c64cc2b98cd621c931265723e27b63498fd3dd034129e0d1313)
(br 87
(k 8 5 12 0x47c8fc3c4860a87cbc90bec47dee879f6831579791f3de5647d0647c0d682b264b077e85860a41656f709ecfe22fb90d4c0c67752dde10a631de31a3e1e0a7c56c6fb1df2513e3190f94c1c4862253d117da0e44418d0b4187cf4d62c288d8c88bbc2529521a97070c6958588872b8a84790b419ec3eb610ca5882a5dde5b08d136952c62a11a4a9c60a10b419ec3e3f2307bc1873879232124b93f2912e4bc1032524d2d3f3d12f0934b4fa24d627b25109a9cadee27c4f89f2b90444485a0a263f13)
(br 75
(k 8 5 13 0x90bec7e9150f31f90a4c90890c55df2325624dfa8a8ad8fc4c15b3f8a93f7d92f10a43c7c9aa224d63f3f10b09084cae3e7e9e60e4bc444854fc7e27331fa9083f4a630cac94bee7a3f672424649e5218f8774ac24cf343829052b449a7282cac8acfe270f21e9290f0de87c1c8886f42c7e6627f3327f5f11f37d4e26f71fa24e2a22aad1098acadde15a91c449095b157d8398be938392b14efd47c56c56261271325efb2524862a8393b8f90789cfc48ca64155aef0cf234f23f421c1d2a48d410db0982cae1e47c87a272b1153f5ce4850f9587922b5513eaba2b4f7da265313e8aab42547e0a63f10e37d5c5563e2a339b39212aa90c7ea7411d90911f9fa12534f8792135395c1e662043091a472435314183a560df1f425bb331028ac4dee71)
(k 7 5 9 0x1066b099cae268f2569aa429b06b918891ae261ac9511f1334848e7a29a6e3e5b135116da3be3e4ac2ba42206971f4d9cc899254d4e61ccee48490cd5ba2151112b2ba6b21133929167a47c99c944ce4a4ce574d24a95a662566f40c853622295ccc95c4d1ef7)))))
(br 79
(br 105
(k 8 5 12 0x12b12120b0995a4b2320a319115ae46ef07b8aa5efb22248412a7f31c8e064bc657da9c929f60fcd2534318ae18c9e5d90aa48289c92ba398ca6c16423ed3b2763ec77cbd0e852664cdf74d8a921276a69b47dccc90abc8493b7d89dbee667f8891126f030c73d8c7319473bbec90a223abfc8a85aca27f0fe6d95884cbdf68184d9fc7526e45677557f95e4ab10c60c6c99e8a39bc146427f28e7b4494e27ab69fca3911484a38fcff392143692524aff3f90a49436cbc3f28e44a14c657588714842249e75222224558a8a711e4295e7a15c850e26da398d5313)
(br 87
(k 8 5 11 0xfb09fa522bc56c64448adac4960b4b7794b24a8285523ec7486c66320a9e98ea28a2e264220a71135b6c86af2983c8c3264a19325959058f87e86f589071f23e2731f3d90512f4d95c868e102430759bac44f67e949ac273299b92582b1c51d624a60a7f139516532191c0c47e8210c389fa90c7c2168347378a0d2c2434b37cec90c8cfe0ff290c9a5c94b196bab86f63cbc9289089792cf6f65749cca45699325a5cec376c6176da496ae506425053f0874b3fc8cd6192408b94b9ac7e8e24f485a0c7c2966121683473d8713742e96251c613233d64a143fa34c713)
(br 99
(k 8 5 12 0x12510e21e1258e4b231622c425e421cb2137cbe661d4b12421b4b923e90aa492a7ab1b198c4492e549632991c1c42427329999fe462c443c24c61cb331524e5630941bec51e3e4944152531cf49292f29918b126a1c55782c8ea21259b93726ab982c8e13030a5a470729a7ea244967a4cd25a69b449682975c85d1059c9b41567a852123690a6f5887528e0e30916848c9e6f3a94c1628523e84974ca0e35107197c24de63548a69fe1ca6f9d90c1c4aa175ca1bd3f7f8a91c4389be5e15242d8c8f93f3fd2e465306d2147a505120ba6f5498d5b13)
(k 8 5 12 0xad0c9849ca47c84bbc24ac99d92991c1c862c484bbc8aa22fb418394ba3a94e261ca5d05d2990672d1c19562419ae06255052464acfdb27f13b839f64444f512fb918fb115b19c6260bf1332483835c1c86d922a71999211ca90a0a718192341525088cbd217da260ba554265644c81d1c909fb331038f9ec534aa82a4e0e715c8cf1d4839072131f0d93a9ae672f08390c7dc8c41c8691906819fc84958ea4a475a0c4d5297))))
(br 73
(k 8 5 12 0x43c9ab3dd639da61056993d639e51a34c0da516791331e9ac142a9c43dd621c64cfcfe11a7f23e8791f44cfee760836cf44f5218386d89cfc90a0b0f059608e51b4e2e720a2a86b21d0584b252ead13b39c8fcac4ace7a687dc555b0f3f87f4ac7dc3c2ec244261f35758eb20e6d1079f8828ec8398cde494877f925089a6a125d779e424a6d83875a1c27efb36d362a8529a4451592a1222242bbe46267111251df3d88cedf610aef09b9289ec96233b7f890cfc4fc7e18cae872b74d4160e7f6988547c428798f994456ba48d1320ee12c73b9e891bbc3062b0f29a4867b07adccc3c9070db3d6089491382cf482c8e730912325e47e9713102ff9e8216c72310591b4c2432f379ec97d2c1be46415a61fe965783c958eb1)
(br 88
(br 77
(k 8 5 13 0x13d484819ce2672947d9e0c70f40e465d1ee3dc95d353da7889848cf99c441d440c8e060decf7bc9426af72671141c5f6130f678cf0da16e4b037f88fa7b0f0a73788d4ce4a1b66b0391b04a6a0e20441e427b918f744439c1c53c3d9eaf12f4ee4a1fe5b9184be0eaf05af73d83fc943793f3fcadced306d97a3e45441c96767588323f2387892bfe0616c19f1fa19cc8fa0c4f63e3fc8c8aa12424c18fbac3a892d0d9ef70ea24b297fc0d523aca9b3c758a64844694e454558fbacf7235792324620b2395c245781fb9cfe0b6ff548510df0536c95a657)
(k 8 5 11 0x16d2725b948a90a2552e8514291f1ef152528abec40cff2567a541ce5b6090a648c1186c234d450b60df03a388551d5233d5e39d2369cf4821036798c44cb602bc4cb663309ec1fdce33b4c0c27b919257fb1d1aa72da10448c823d10a22641738759232d9066a299e95e0b6a3cf48111148e063f8e78798c2d902af07b91b1d4e494c13fce720c41925818eb10660c3dce3f1ce6322a3ae660b72581b3d528f))
(br 103
(k 7 5 10 0xfb43ce63f421cace23eceb0c70f27a4f657030871a67a8560a9c3de6a4f62213575a6c9ea5e3e26675a564a3ac8f21e971ac9992e888998de9b25e4af740825467398e29721e27b09758434a9ee9b3aaa47589ecfc7b20f533988791f75a6d0629c4ac949e8978289a9d41ce7aa720e714ac7c4b892cf49294e8d318973dcae06af)
(k 8 5 13 0x4bab407131c541e4c71369a9c0926f1ca592264943fa4b099193d99a1c267074388740a6d5a22aff27e8790581a5c7f8495fe7931b1c8753b8421c7f1131217b9cca3c8cf64147e94c9983e6d4382c8873cd05ce9756843e564d67644d024f5353ab9c25f1121e43c90b4e0f3d27a9a93fa0c7dce12192875495a6437fa6c3fd0f3dcde44c3fceb218424872b7b9bcc68f5492b48443c8c27b098993d20b03918379e5ce972063dc9b12a12b2b8788f7b9ce6f318255ff093dceaa92462a45dc12a4f979be7b1373b4d4e44c56c147720e4fd5a12ead89883c866a47cfb0c70727647c8531c4e7a224ad82c8d5ec9))))))
(br 83
(br 70
(br 105
(k 8 5 12 0x7f43a229f010f3336cf421cdb4588cbc3c99224b1108723e5e8acad56f740c4393f9784a68a939282b66da2c96221fd570b11e4933a95d43d161a41410a87a2c344f67e4ae2ae77595907f82a7e07232524165e24a828df2306d43b241b92eafb9c2d959204fe9f11e19d2e1029f42aac2589792c3f98dce14c40a62854f8970979b50b3155d365612f99c448aa1436a84358649b5020c8391621950d14958f29c89f18e999b62239c9f4284aa1c43b24e710a40a7c4b911368f2ab0799c857c46b263a2904559474fc648c7aecbe7231c999b69a2049faac21d429f42cc67b13)
(br 129
(k 7 5 12 0xe5129414f2137190593cc4c288878f6798991f26d2b2923e47e8f055dadc7089e8d6693f9250959fca48f902e15d8536273d27cb163bfc43cc647cf63948286f9e91f389e4414f6af4bb3c588b1163250955b93970cf45744f69f593796223ebb5bc14f213763c14144b228b47144c6b112a1fe0a1c359589bd5f23)
(br 137
(k 8 5 12 0x12b1ee6d0ff709fc7b91f102e124c46417d033d20aae7e1ce813240e2533c86d0a679558499d5924195a5c06936d3435a1e7e4cc1e43fc8cf6495fe8170aec0c737a2828cfd6310575a0495863ac9be461154e4c72364abc4be9ab6897a2a4093e0ff155895f590be3587f4fcc55a25e1e55b5d05b4295b1513e54d562a75d70c9454d43a28698ad3632252ff0f29312624b3f3387f96c2fc647f926413cb842f8a6bfd2f35aac318473588549a7e7ac7)
(k 8 5 12 0x1fe2bcbb7b8464c2bb7d898c3c879254143cc3dcebb10f7f817e7aff5592f58b1e86632627582fbec8fbac7584aca73d3c92b82c3d2e494b125e58c3ceb63a4c4b8cf7588c855a067a79878878792052eab7b90f21e23f151419ec3cf29706987b1d273317620439d76699e80fee131aed0e515620d2759fc7d86f24e1e3ec8aa1f6722a49cfe664a5d6971d67091913f8abfd0f0a1cfe8a0df15aba1ee731aec1a458c65f616c9794549d8dfe15b0d2725254f98c1455cf61ec73c8fb1024152937bad5f23))))
(br 66
(br 145
(k 7 5 10 0x15f1315ee11630910f1516e425621e469a7c6991eb13a84bc4c4990f4da5458b1dc234cad18efb18e31d270f55842582eb2628a93f7593f455ced343c341370d4a8ab21eca3ab749f96e34d3e25c4788fa2ac46990da285b0b6d389a7cea2866927e2b6260f33187a5c13643c5b8694cf2c727ed355824d82eb27e25f0d738a1a4a6d89b4d0f3d)
(br 137
(k 8 5 11 0x51c4ada4a39ef5313e54d62750713787592f3f1253acad261c24b40c55b1d3ead04b4396e08156d0556fd1474a96e262d34f83ccac47ac4278f649863ac4b69f3a87f27c7393e753649793126240965a392d3ed3438a1b1c3fd0f4093e63d0484873698ea568d91b2409b50f2f0962b52e4858f5355cf41ec54b9d621c4ac9318c92ec706d4fc8f50b4d565b87592f3f0a93489eb9dd6156414bcac70962c74981a5824b1fe1ca7f96d53030a64e52f58b1c13386cbd0221c530d24b3f68e4344f5526d98b4d3f4d)
(k 8 5 14 0x24c27a70a5e2b330c10879fa4dce424fd1374ad094993d99c359eeb22aaf892b3ea619e15b4d49c543856319a382dd799ea6b0948443899cf59f159b833d2e2bd3356c2499821da66d4844395b33acc665efb26ea1836b4d0e1ba4550d9e84bc36a6d309f99e8a27f5398892b4e133355bdc5889eaac2ae4a933ed8eff058b3cb725e9a90227b2b4bdb2ab0811b2a15594e66136cf19e5b94d33cd9a192c9792fa19690a19b6633d9588127a3f53da1a858eab398262a92565633e6f3d27b210e758890aac98b3e7b3525619e79988fb90854b9d634d0f2678796c9394b8b10d33363cbd270f0c79e8b1465210ad58bfd3e1c3215b89ecd458c942c4b71f09e99ea61e43c9ed2e1bb534ac4ba574757c859f03)))
(br 86
(k 8 5 13 0x32448c633ca1c578ff2ace6758989313cc3c4c61e36b1c7b93d445fe4f49eadc9e89eab879ce860c9989c2ff81881a1eb721eab99820b212430f0635d95e6f989e440cde20b21329fc828432ae626d91a0425f1320a40d13989b58e3ec918cb131021ad53030c11c4439b4962c48ca2ac1242a991cccfe9f06b3c843e6279379031ccf6109389b489a121cb2b27b0fa790f25610920cf6a7136487527a7da666d919e556971d61cceb548849b4878828d6c9369d52e93)
(br 74
(br 158
(k 8 5 14 0x242cf4245b89767c3c908b733e1f6112333e060f2b733e1f390b710249878696cc44248c128834ce6493a8a934857924978c1438e19198412664b4ce6791e851081a2a627515e694dc34208af3486c9842051f948308f31fac9041aec233d036e9a440855a5caf156d33cc148a304d31a69f0794baac2bc4b982418fb3ceafd1562acbb1f6365ee25e791ce7f9fe1f4331860b3c23eeb60ac43fc4bc44cf248a912e2748482c93981ad9e67304348ea21e8f90582eb498849a44f9621cc69a491c848d2426620a2871475896e4fd24348757ecc48e2f2ca222e727c8fa1e936087b5d8ab4b888b25b241898589b27f21e176695164a32672790a24f9134144f9634520b064627c4f96f0524a0f7114945e25e42cf818818c189a7c1be4ae724a95a26ab1927d86f306272f2064350560857ceb4592c8da66d)
(k 8 5 16 0x20491cdc27ce101b4b2978fb3e06204b787cd4040b9e7f1f06740890a8f1f37c0d9efd10391a7225ce58890316e67c3e624951f21e40e3f0510f2071f82a042ae1e0ff98d663e757e867c7c4be1e2adef330e19f92f10f3f6995f47c6ccfdd60f24c4ea490f225ca32f87c8e1a9b151919d634dce24d39879ee2bceba39114e4e716267bad0f3de6e33d399892315f473ac69b9c9192667c3cf72129ca23373886797538cc419ea39c4eb451473a87bd16832504b69976739415161e58ca2d4def2f446f222ad3162eb0eb91a664bcc149c3c4e6a65889755bdec227ed327e10e67d863eeb20a24c49c8e5f0f156f70eb25f0f3dcb3374d8ff27cab1fe90b3c3d93e5590343d9f6115681893878ab19f0343e6b39097679fe12ecf87c45ba304d30753fa7c2630f102e74baadfb2b))
(br 84
(k 8 5 12 0x6d0da75069c45ce1cc6eca5fe8127a105028f0de3a90d1cefd4081b4f21c5021e4eae74b9111cf0d06d898f704336c4dff4d226113a6cf5ee2562067ad37390d1b6466347b24368339ccea1fa14ce67910d759fe18c3943c8d4c67387a6d020c6205630347b3c7e851368dd1d489b1c2265310344e9a436384be274d26da66d408b11f7331fa36891a126d58c0c26f4d369f7133fa7c29b3d19e6b368fd1ace219e389cc104ce650c72892e7f8ff878673ad9e6d4090f097beda6639b43f5cf2913d368c67f86d3961f4d0fd9993f7d9290db4d0e3214be1e13d37cadd6cf3c9192324650987c348cc4c1e8533693f43cff7ecf41d66394d253686d4961a0a6e72664c63ecf7e9e4ea93)
(k 8 5 11 0x4b8d3438791ee33cf28195812f3d87b3c873dceadd0c7558ab828ab1e5021fc4b96e7903cc163e2de2669328319e43cc1463aac99a7ceafd0cf2ac822ac81b3cea2dcab12581b3cd21d52e04382aecab07129b3c63a7d020ea22b043a89291556c709e9d58e246eb43d83050531f8530fcea22afb2733d0d92986c94e7b312284945395bac9eb1cd3349e5266d01a74539c350206786a043c8a29fc4140b4c25e9386b1cca11e69b743ad234091e03fc8c9345088c4e469f69899cbc75c8d8f0d3a88140c40a6c3ca4c39c1e4df238287f1bc60a7d022047581e5832f7ba6d0e1e44be12fb49b4ca7887d341e67b0913d415024149b1cdab1))))))
(br 132
(br 86
(k 8 5 13 0x8aa46eb3d95eb71fe50cdeab16e55a140ff9e9d448c50e7aff3a9e58e871236482acf2754283caec3fd8e5343a6c5643ee7e6d9193d1cc39bac36a1c8a90f2364899c9492a148fa0a4e46d45436c15927127a445154ce2682a2448c6b828439bc4f4dac904337c8cea7955a5c3ed5e1627f2241fdf6876393d2a49793dacda420a3aa2431a16ae4145b1d4feaf06d031cde7aa94486d2241bcb60ea539f9fe46c78995f0c73fca49eaa6062142152ec90da3850a1533d4486d156850e19ea24de3250f7d1554485343974153238685588763cbe7a7599a7c48c20b233fc3cde092baceac9548319740dce23a8ce10e753fb85761ac929138f9b49eccc3689f1933f43e2627e0b230359de1e0eb334f88521c998a0cce1a9e9d43a8be9c4db0564cbd2e93)
(br 158
(br 73
(k 8 5 13 0x35aa59e85257350cf958bb8fd4c5d92b698589e58f2f12e1d41552e896396e077449114aadd761e467a1552dd06344833d2eb94f8c10731e56e609a66327c4fb1d424bc3cb4c23cf2c718ee15892f11231c7f4fca40fe99bed2e4d5290e72f8787925eb90de430ea3ca5c284899491faccddd6cf549743049aaa59e10f3f0a967cdc678b79fc1c678ab77cac2ac55c967f130ab4b92521d8f1fa99510ab8fb1c54e6ed37f85d1928519e10eb160bac6786b10f22a255697139558f6c713e1e5055888f224ff2670755b4e5e6d)
(br 79
(k 7 5 11 0x31c888829b65e56c94a736f7d8a924a4292954cddfed319e2548515e304da3fd2a42944478419b53735aa64a2dc20cc12560b5908928953298fc0c2d9a647d2e051174fe952156e10c0f635decc9ababc2850e1b45d222a944b1c64882b24de22424887639d447911449b4aed397c4c5052e7d96e0b5bbd827f25d9e44c7d9ded311225441912515c88354a5e5f33)
(br 85
(k 8 5 11 0x1594ace44cc4b9d65e25c43e6a699334b9bec643895b4c9704bc1d0f95cd4b68503aa1c3485b3aabd4244c1aca2af23e88a5d12495522a45492f1f12e5b8b616d4254d531342b7423e4a0ee852671111199a268f6481ce5e85266255359588f64c461e2148f9120d664c4552731924fe222161b134b8aaa0c44a5c2263e8996c2ab4344a1d8e44c31deea9cccab897222efafcac4789523c929e50e10a6b10a9522221488906568f64cbda66d)
(k 8 5 10 0xc71a69b11331abc5895ec919234cc758a1c1a634d36a9649030b64dcfe087aec94dad312981a3d62ff1524dd0a18d061ee49606a94783aea6af0eba99730fe752626f99aa536111449dc3250a50ae41dcda1743c8d6449cc8f91fba8359ccdb033aaa52ecf0ee449421375098c26e3c98d42cf4284bd075323f031373f89889bd4e527f35c4d2a1744d887418829149b3ca543187b4a52a1ec1ed1243d06632ea8576b7))))
(br 110
(k 8 5 11 0x4290328b2338abc2623488aaf5b9e42165e54c3dcff036797648d131c207b83a5652bb5b8254b6af106053279d50ec755a8428b2f1ee5165ecf5792325313071878958f89189383a265da2aed6e2bca2cbca9bdc9c929252c72bf33aaa8b1355a2487887a5e5e3dc4790b1322611398a16830d1262d8f742c9420e4a0d66f42889a14b624c8522624d8e44c42c36666f389a444ce21066d92915561c492a523ee66494d22263e5d2ca18c4494552cff292ec4d3ea9)
(br 134
(k 8 5 13 0x18e57a7c4bc9f57a6c31d2624c9186d69a6e9279077879a654c97b4c699b436aad264d8af2ad2e44cb14fa14578af15e2be0e6b099a3dee0da8726da657cbd6226c99a5c89abc4b96257c8d3e20f2304dbae468998cbb5b8a999c2275f7b84c4da79246af838794cc1bcf26d97b4c1c50a0a227e0e6b1d4da9755a543f8671fce244c6998f2f4f88f26c4dcdc7da2631c9995e8597a7ebe12e4feca4a899d2c99c8c9fb1c4a96cea25c44e465b36c9454c26a6f7bd8e664d499cbe1e41c9a92b1dc9b26a8f91c3cb68512e12f2f4989784992b612672f87c8cee21457a1e951e43ac7e0e25c4ba4c44cb6879be56715587591f4bd4c43d2e931534d91e09737d044bcd5257b84991e7310fa288f9c6829797ccd9ea9)
(k 7 5 10 0x24a4bd2ecf2dc7d9364151349883a4da6ab16e25f3526a8a882c7e863aa5c38b4d56891122253e247734989b13e4dc4bd56794dc95a660ac4584ab918679742ed865e263239a89b0837d8693aa7c1fe774988f2d94b12e47d3c31cfb49c1c8aab1ee1272f34b3e4aa9)))))
(br 125
(br 79
(br 105
(k 7 5 9 0x14d8a9338c8dd9093b10b2f0c24350a24cdb1920d644de2a204893f893369552274d6e895242dd09eced262564a6db6954455213d80a6892e9ee2697abc494c79d8839b88ca23599992524b3389831a4c449026e93326e31a7e9336cee42495132328886f10b13a2cf499a4add089cce8a41c365ea9)
(br 153
(k 8 5 11 0x35b0448e7a37491cf5526513c1132eb75522b5c2535722a4dd0d6ad1526e88956d8c5485d8a9c4979230e1569967e4e6270d2a89d883979ac42c4c41a5582970de58856a5d0e172879189fa1ca0d7c335594112e0da812268d25d1c504619fcecd6163471624548aceeaa2a6534f27658836c5519accfd06c727a5c923638a6ae4c713b898a2c8e7aa912617572639567e29ab9226a97288ccec58c8c94a2741137928cf888cfa6c55827f)
(k 8 5 13 0x10d24c2886b548870a254a6a6b0872d9fca649c8c6e875204fe1fc6e48c3fa04a649c4c888a7c549085354ca43dcfe464bc12f1767a812523755289a293915a48e7b3f909ac48e7e7f89abc9089e956324366e087298b110d5c56243d64b67f1722e4a65b539589452bc304c67fd64af6391890d2c40840c95fe4853b48cff3f247370ad948b6a73250ad4091b296093d4e5255cd4d9f92526e9292554d14ac95958ce6c60ff290fe2da811fd5325a5d1e26c712e548accf4a29632927a8cc967e4f44f642ad12e9cd1e6e4941027fb6cf440c84a88c19e935a782167ac13186ccf5199fd64588e53287f306632da56ca44fe7a2be433735aa64703)))
(br 73
(br 105
(k 6 5 9 0x4948a92524a7986cec4ecdf2f13f8a854974850c64be1a6d8c93b22b4d222dd09ecde420cb378a8254ba21d4d36c960f6d2a89524a8d08cc351531a1572b1)
(k 8 5 12 0xad1378aac41e44fc8234ced924ec839159ea548ca1a174d27967aa49e921568ad6093d3244fe7acf27e0ffa1cfd9f4b548e109537aac0eecf9a8ff3489acfd29b6aa4e6174569153fd62c1242589fe254174d27967aa4ff0f0fe06d8ca1ab16088ca2b3b22a5525e15b258990f8ab248ca42183194548a93f909767a4dc92a561acf54bac369123947913d4aca441d2a25e4317487b74f263509192a69f8e31309fc9482434e24fc87976424346f43ab5c2bb0718997213f36a1c43c8ca4a42cfcdb1313b44c855a1299b93b253373593d3740e333a9c365e455751bb3f90aa59e2832f0e607554939a0cbca0b3cd64bc454db334388513386dfcf33f27a1cd333593d4844be7b393cc3d5697))
(br 75
(k 8 5 12 0xfee52bc3fa5e579ec28f3f2a33327e394a72356a1c4bc9fa5f1308725ea99fc8cd6204730878a93da98929128110c9f772222a4439191512390923219c4df4f43c435351595487121a049e4d5111596ea068210c6e9727123357135878dd4f6225567341a8cbe66ab0da24a8c9d49ea1a811539b84863353979cc92892d167b03578a1840a1b53979cc4493d272a99cd2a454f333559434cc3c879869440e2a09ce5e58c2ecf41e606dd90a041ac7306b8c919399767a12a73869d552cf)
(k 8 5 13 0x67073878810ef233ca26af091ac453e467944cae13d94d8d5311941cec9fc4cd610e67106afc3e66c70e53f8374fe10a813dac40f27b9f85d1e506cf579131e49088ce25213ca0c419ca16c4de06898e13c9ec8ca0d02af5b89099c9a9219eaa4445136e91346abc368d20a6570e33342894c3c9fabf333981e61e570b137ccd06c75582328aab53f99aad0ea1043dba8398c835b8908feb10ee0dd90a0c81a1b237091520f6d2824bca2c94bb3d20e89b7652b7092cfe7a28a8114187a2289418b592581cfc5667ea9cdca9cbce6cf5790d25e4fc6b9087186aa44550610f40b3ce648c9193590c45136e92324707869251136ca1f3912383a27219eabd5695))))
(br 146
(br 41
(br 70
(k 8 5 11 0x2c54d0ff33dee9b10744d7241419dbe069f182338829fc7b99c3383495cda93508536a6e710581add36bb0e132498931649e55a4144cceef7126919137b893999e55644cf70d6226819ad829f5ca5c508415626d4d94b2220f27710f137fdbc4edfe675593ed315677897c1da627c98d1606324ab0ea16cde175033fa7e2610567c1c4159f0316f1333abc0f2979888f9e4b74d91319c4399e36b04d350848cf31544c3badc82b3d5eeb)
(br 73
(k 8 5 13 0x10e670ba4c43190e4d09710d5272974fe4c4ce25c33897176c6bb1133fb642858eb11760ee5d3bd136391375aa4aa8119e31cd606f82aec27aa17fb1cce2b4535423055a4126247c56b0697050c156a1cfe750ab4082ace19fb6431e5e31c3862625e0ed99f97447e7a4b8ab6398305508c733c6399f3f12e25e466b0d625c7f4fc4d52304436ae7f8f61dca11423fc4e96c7589b4419ca2270d608b922664ab52e1033119ea92e5d62261ad56a92e43fd06b163a1447c1b67aff10590b9c5dadc8c86f839feab5086d0a170843c8c52cd713a2b1d620835312c435de1bcd69705563ac48390d4b91375b255279)
(br 79
(k 7 5 10 0x1fc63a044f431e3e87569628501b4fe42ac5fe25c34e8e86bbe660ab2d864cc55a8510e3315a4b839662ad63a062634c8129a67a16076f0b93fa8a246d921415642972625c9fe6611522b4b57c8c408ff33106d377834a044a68ab112e2046b588812be42cf8181d4b68183a93d5a852061058e1fc7515d423944156a0626a9)
(k 8 5 14 0x13d0989be06cf1fe365021138f92f7ba05522bcf63f499b1c9aa2699bdcdeab0cf7b857b3e061771f1773b7f888ced5227f0375a0c4be267f9a63fd3326a7f9ca4f2050a34c4463e7b9fec73393f5ba1c10ed34cc81adc99b3c10f0706f3abdcff5586321d6e6724667bad420eb40adc3fd8eab15ec95683fcda21c6f1fe5b40b041ce55246a7c14fed35884289fc7c40cacd309e13c8337ccdeeab266758278ff337bb3d529b0ad428850eb0af75c0d0acf3d8289923cab50e036c4e629199224636cc431c90bf49a114da6f549e43b9922266499d7285558a106f13199bdc3dc9a77558eb1de81c8440e62f767aa50297))))
(br 48
(br 70
(k 7 5 10 0x1074c4708a2d0c821ef131ef155b58e07340d150334d36b1033c1536b71de41da620ab7256414f6cf81945119198a39059ea54c69f899050734a89541606cf3390344c4dadc81b3dd6af13611e818987323f133382631f39a543991398bdc999e52e48d3306b9ebbc99bdc54e328392f27c33c44d7130d623f430d71333835a33137bbfd8e1333c9a47f9ee9990750cc5a6ab)
(k 8 5 13 0x15320c415d61fadc0fd6e698da15320d9eaf86ac43ad0367a5c067319ed5e19ceb226dd106bb10a5d88999d5f5f13d5d90357c1475a1d6e25c41c88c0d5edd67a841d6cf57882a0c819d6af0eb579a420cfd40875a055e955b8204957bc34709026d20633abc4ab4d629b13d8987ea843bca18439dbfdfa19e1a9503f4ce6b5ca62856988990add21a69886a548f8999d5e0fd3c8ff19d061077e9d47ecc50aa1638c91b21b46c99e1a20ed32868997d99a05fa954baac20d7248c8cc4d8e4dc4b8b960cf6062c5a63bc286da254b17fb4c34d1e1c2c14a84b95e955c8975dc6d208998869721aaf2dad39584bae45cbf4478fd60946331326e88c0ede9f))
(br 129
(k 7 5 10 0xa91bb451ba608a90a93a9459495536ff03c9faa6c8552c9162129a2ac5524a44a4aa2155a5114589a421032934e7aa97fa7c8393d3f83ca155a079366db3d26d761d6b788d2b6da27d29247053dcdc4d92354c5b55a4dd7cf71f57adc5ac40cad525b854e42a11fa57e42950429ed424acad5e4ac359639092b7b92bbaaa52ecf)
(br 137
(br 86
(k 6 5 9 0x2dcab0b76ca1c9715242a7c9794d888a972a4c2c864a5cf36d0bb2356e738bb31c9993ee53dce72f86491a7913e810e54faa4d73112e1266d20576e1)
(br 149
(k 6 5 8 0x42ac44cda63dd2eab1d64b87521556a901a96d3e3dd56af0ab5489f4b8935d92324254a7c7baad5ea1042aada61eeab4b8935d8fd1263acc61926339a525d28e64d35528f)
(k 8 5 13 0x126c7588974f8852e5526b1522c58e34d3e8f1523aea634d3e951424bcb74a857adc5495e813182a65eeb2ec3588d18cb12ad421d6b74aabea61fea11fe5788d3591e2bc935cac44997258956e16384285b40b1c4b8975c89754b9421542514ba18d154688121552af152d34f90413e6995eb10f21e52e2053ea935855b1c578c718d56671ee998854faa44b96f0daff63a4d422d37b15f5315e9f1ee4b8ab699b44b86757a34a9a665b8af4fbf52b07023572970f24ba4cd62c51e18c1fca3c855e5dd4ca3887ab9fe2346d5c849d1c8acbcff708932147ba0556c750850b1c12e6babd4c47ac55225cd310a1fd1aaf10a409444ba4c408d62bcd334aa53f19)))
(br 123
(k 7 5 11 0xc7a19a65518e436664ac7f4bc97b4d36871522a415676d34dbfc23ea94d8268b9869fea9958a92e40a94d9b62a12b3d26e5f3b22a1e4b253d6f21a4d89523cd2a997cada631c8898f5f25e4d54b2bf4d868d388aa666ab2562849b2a52ba18a126c86a5c47a1a9584d93cef39aa666cf)
(br 153
(k 7 5 10 0x4ba7e2b1f0775ba3eeb0d352e8e4f4c18f8a7a3470cf4ad918589e458e5e24dc2ad86bbc49867cf5ca27c21c9b67cad82192ad2ac48e9e3255225f6b5cd8c4fa569792f86b052e123a7d5d8e09b43ac44d8950f52355d3c5882aac5365343c90ac755cbda707)
(k 8 5 13 0x2b5febb27a8c82860ab91fe97ac60ec708cb1dfe831761febb49cac578ff5d85dbfd0618f0713da2976ff498b18e6af0e63fd26bb95d4c1432152d762ec2dc90b8576ad1112b456b85772b7783caac8aac48acbdff431762acb10f61ee7a4f65e9320f3963846c54bb10ee718e9cc1eae2ac49c1c43a1abb156afa5c8c5486315277cf42a65e9b4363e2844f5b253d3612a7757ade46eb15624d62445522ac88aa51e25e2c68f154a84989354aac3c92a2a488a5e93a2ac4eb17210f4510d4aa7c3fa6d62e79184daacc70b1136ab8ad144d8b1548b146a4215248563478c8908daa90b1a3a145ca7a9513e26d628d8acec2a67a1368753c499624fd8e2b237f89b1b353156c70b9296a955849ae53925e43d15632312e5783c81fcf25536ac449aa53651ca3dbd5f1276306d0fe57d1d622c557454acae0ed3)))))))
(br 153
(br 55
(br 85
(k 8 5 16 0x25c152693cc5491cc44b9dc5452a48c399370d14d2694d21a7e9ccf37b5488948c3ccbc3f50d4a90d2e4f0504f33d988792c4a88434e4f29786b1c9a8a6cf4e5bb94d2633d13d9a92e1fb4b22298cf4e6952c6bf2b0ce3b8679594f23e23f5938a5656413f1f9dcf4b5cbe83514b81e6474f25e728ad3cd058e1b4acb751913d3cc8c3741c6a7454b8971c4388d28963cbda7070fda0a562252b548dd2b44f1029f4ad2e27a4f4f24f541a886ea25cb2f638445ba0e2dd83821496dd4645768b3d4f8711456ea258f2f69c4c2250f1a69da5e466d687a26852b339047cbda7111579c869c1e6b5d21e889116cd34da12f216b321464afc4dba54cc91116cd64e556869a3c56a5c13d2b4a9a64ac1cd2a0e6953cd4d2e6399c4c4a247881888a091e696491309b10d9f2ba688f2e423db33138aa61af7)
(br 79
(k 8 5 12 0x1931386a7a9323e13d02a92e448d02215264be26c7152252b106988c4cfe21a650ea43626ad12ab94b856ca50325f1363886b1c9727b230c92e52e2c58e930818993d819194452927b0327697c4d8ea92ad440b4dd29aafa6e5d899138186d13b98ab44495b0763b948f89dc7cfe47c7ec3470a8e91923869fdde1c415a94d065e4aa5c2ab4197a52c783919075acc8e06c113d435de05d479a62625286bbc2d8aa9cc4d62d3)
(br 86
(k 7 5 10 0x795b90ea12624f448e1a87708454e66d04ae3f15ac94198b9d92971035b816cef0f40e469b18247e567785361ee73bc4b9dcaa23e21f4d9e92921dcae798895b949e90d77947959b4879214b9ddc293)
(br 84
(k 8 5 11 0xee44d722e4aa44e625d1217e9599e91343e627927a7e91144e9a7528a989217eca44ee7a47ca6c56b63744dd263fa289bd148aa3c9d93791a6caab1222204793b92b3f4e23f443e576b21e3f4ed1e131388ca4bc3c9dcda4c4d207334e5f0d2ad3441e9a25cd38683b9e5fa0d3368513c90498867879a67b3b49b24208aa3988922b3d4a93b40c88d8e4243521444868e2c927a86919a99cdee0d3031de819cd1e13d7395448460cae0e435d612995cc61e95071112738f8869c469838399a61e794980aa734a8a685d6494c279ccf30f0b6325213fc1c2772129bdd36cf)
(k 7 5 10 0x10321e81a2443c38c4d261b472a7a79235ce0bac10fd60a1c255828d10e4f52624dcae11ee4f5264f4714bb3d7258c23cca711c24390fb1b656ea127a4ae1a2571f41ceb0ff0f4992b4549192b9bd6c4a90f70c353625483cbc9e87f95a1aef2ba20f233f8f71bb072aa6da63dc8794d838ef3062a0ab3b21c77a46e19e88710ab921ee186a4d8eb1)))))
(k 8 5 13 0x1113f99ea1039904879e8878693d639071233861ac109525681444e186b3d36b11c2439421034467a7090743a6d76b7012d427f0484bafd3888f9761a9704190e5d9e85d44b1d7218222b592e8699fc7b3d113b79c24dd07639a70d58a7c58d233c8c94ecce44d0d7b8f710d97834b251e324469fb5908d2da3d3f1341c7b88d89907236b22268691a8148e6279698a291970a34699ee2051112b89a1e51622d946cf441d2a88b7413c27d131f8984fd060e444a0a04a0d461efd0f2206625c8812a61cd07b5a229533c352e08d868a110e8d9ec4491a220cf0d388dd90c1c2067a8691125c19d07411631546c3c4f6b21598fcf62208988a5c38912732324090d2a2accf6228797c4d8eab))
(br 137
(k 8 5 12 0x5ed0731adc3585458e9304bb1d0add448f70d33ddbb070fd95cf4374afb4c95aa6977b92d2aab18e69895234468dd3f5127f21a17463469848557a7c2e487cc443e63299e8758688fa5c95a3c2633d878ea936483ca5c21f2b3892a18e4ac63cc5fb3d3ca4c4452a44c7c23d4d47d2b868acc85baf75583ab1c224ba0fe5d94abc215bad34faa44f5c224ce20829325c0c64149aa4ce18e970c74b904f212ec9085ac87198a7d5ead)
(br 145
(k 7 5 12 0x469e425d729f18e18f0d18f0769883c34f223e49c352eab24247ed607f31dc28d4f4f24844ab74a28790d75abc21f079481d55e6b1724a5bb214f81e61e41d0f0af3cc7cb70d08583b7556a9090a7c4baac15e814289f548b712eab3c906b231d0d0a9729433cc3e6221e712973d09360c35c2ad)
(k 8 5 13 0x31c4458f070793bd2e10aab63c3c428a9648a9455fe15e31d5667121558ef33aa61e8319e10d1df3d3caa526eb176434a9649ce1530f21e2a61af7558485debb3ac21a97558e112e4156833cf439ca427b0d1cea5bf4ce950c9208773bcd25b490bbc97739e5530f49cac41e4219eaf15ef7177110cf578eb2ed363dcaf1eeab398fd4f47927a72ae5272195857873d8473a0f3b86a0b4b11155905a5b642a5ba208af5cc863f531767b824cb739d5abb3de3e3bcc70c954bde221567bcbc5491a2ed5b1f8a8631317eaac2da98cf49e93131b24ba0b1a4e632b7eaa423f0570842a4e62ad87d0c8a94327b110dd18f0d1374b55bde5e838fd0fd6495f4bd57070892a6422aca977c44738951fb4b558ab7bc3656d3))))))))))
(br 105
(br 126
(br 85
(br 139
(k 8 5 13 0x792749f18e88a0452dde4167e8b226496762aa889b31399dfca29335261a11199a2c63976af28ad98995114d6c8a99e4864f252af95cbc52cbccbc415df3995813ddf393b83b8611be5e4f0d989ccc77a4d13431394a9295788b0f237bfc898877fa84afb2845a673f2bdcf070da1ac79498710d6bb09ba49266c9e50e3647d45817cd28b1f57244c498814395f65102257495295f39508496970704dcce5e5455f0d20e41ea61364f1b26f2deaf25ce52a67226a99139d889cec1be5f435d8779722ed033b0da5c9491767740d2c2734b77d0dce7b04fa6e9652db222aa1d2ca296f19ea313958a2cac869254d844d554d95c5413a6b89821a9e56838448ea6b8cd465e44c539cf2f22643632838d9af9bc83bfc408aa4388b2551997a7e6685)
(br 137
(br 66
(k 7 5 13 0x9f3e89f0d997d451257064d344acacfa6b03ea7423c9f97b24ae254ff12a3a9932f35c942249ea05112333b9f91911e0b937a24e26313c25cc62259240cfc28559278b986850d35079c813d928f1bd128b9787d5943e92e897f8690aa8f14244889286d72f142872553f330b5ae7314087d0fb3f9584a99c6d1d4508872084127541959338ca065ea7)
(k 8 5 12 0x8b1b24e6564ccd94381f6726ccbd16a526645a841e54e6e810502579bcff9e8a183a544cc99c46ae56c4593fa8d06763654950492b74a089713a4bb654e6f97899916a1839c46c897a95420fa2052b3da088b09f9dc64648956c9433d929ec295b224a99ced42272a11031914240cf5ba50499c640fd1952c4429656d937a3c1f6761b26f978af444889d68b15e2be5e7b0f24451627a88d0d764bf068fa088b12e25c8ba1c4428a2254445d165ed90da25e6f13d163fcf23fc6bc1a3e6689))
(k 7 5 10 0x4ecb6ca4388a2cbd4a06fa2cbc2049f97a16d60a5a2cbe4b1525e4e53d42ada25f43242a5a0c449e850d132f888a52de8727c508f319097a4e33439292f27d1199bfc56e5e25f19a18af12a22cce1bd65388952968b7395357c8682126e74bc7392927b53578509d45c9bc94a968b2b928ff0897f8ffb2a4c97867185fea113d0a54bae6424fc9cd1442a52ff92b9e6707)))
(br 79
(k 8 5 13 0x119233251ce494e73084d92b254be7625e87256671709592c0c28450c949991722f4950984638b58f74750a2e33132664ec2ebbc764985465f118bcac8b9130938bc0d821ecff14b89d1c8194b8994c52e268b093609133d89345c5d42bf25e0ef258292f4a83ebbe5620a9593653125829ee060953183f94cb72b0a1226222247d143259e9ee26af11943a062842840b5023aa165f6b899034d83ea1c4bcfb1108f3e9270512990a0a414a7c868f030872d88511e8b3ec4c4a84f97c5e56a7)
(br 82
(br 139
(br 61
(k 7 5 13 0x1471727f08b1fd729321a6366e54c6192a6c8391989895182a791c4aa84899bca7bbe962065093c49939819fc2e64b159094b1df539486ea25131ac32a0c3747e8708ba788b24d126f97aec3f8daa486d524de50c961fe221b43698542bf26e21a8ca067624c4851340a26224949d07a3c906891026f1f6a6af)
(br 51
(k 8 5 14 0x6b2967594ba79fc374de484c6256dd4a895267211424165663089c85126f4586310265081508d7191534092f31a25064ac892322c69dcbe564952b8a92b25f0799b9c8386b194c2037c4e666144b650ebb1b212b3340c81aec4e43fb652b2b31a9c318409bd123746f1d6a70fa37d4d2aaf0873686b4a85d8a73692a6fa791128444b9e5e1b481a55fe9b06b22a1124dd265f33b58af24a113514ce332f7588b23221a89464de8326e761132f1129b2325ccec8391248445a25debba184a673530c645a735122b05958bb0fe4b11650c6b63ae69693)
(k 8 5 11 0x1e4de950d629a0e39c739434acad4e242532424b1ce955d9fc3f825bac6553837a255e1b57e830fe205764ac41c6b3f87f36aedce1fceb50a1c2fc6f17e4b3c87f17e379e42a895afcf24b4a85b0d62fc9679286839fd8e256a7083d4e9695afcda9312b4a8319ce953f8bf4eceb12b5396c4ce8654e5688aed0e2664b12a2569e0df1997aec40d76bf4195125640a1d0520b6129639dde12a4521cfe20cdebb12f888899fd42c74583c87f45a22872224a6066f4d89b2fc5768e1c47929663afeca253192ed0c4d9161f4a2afc964ad255cc1c9286f06e5258e4b27482a2c8e28b2b464ba86cbd26c1)))
(k 8 5 12 0x5dd065631c50977338cc4c888a72ae6f8288ca9e0612a18ce32522c4ad7e4592c23e6616543cce425964ab9838a0c144664b039da4c5062250492c54a0c4526257414ccd90a795933758c745a845783098d7e284508bb1992869459ee261268b04b49abc458add04f624c438f6bb92b660f2f12647828aa7a9e5e878a8a0a1e222632113b37c648cc960656ca092a5c8b999c8519126438de4d93f51d4b09799a821be8a7515399a1d2a21ca112f4393f53e0ac145c960ee712f88a0e2fe2617e97c6440e6e9dc843650e25e2244643413e83f867439310cf1337aec88a429b998bf0a18997e142bfad9ec44c49c557207d49c658f3b115a793bb08830b91c5266337aec60887087609bea610ec13092f07d97b058e206c14aa6e4aff))
(k 8 5 11 0xa5cbc378813d91721eda20aef2572f34a748c87fa1e4a242ef8b942b9028a5461e7b419589ea232b0ea4aceb28e7598e0b253e85465f5320e62e7e9bc0c2d7452224a52a5cd8e5f2b8babc88a0a16c79478754294314795a3e0608142cad438ba9c8a86b0de7b9081ecbb3b2068b9288b24c44d16879992144c89a5e04d9d51341909f44986f24d0a1dd3b250813786f257514d88911267215271757849a2c8291347cac43a754ec9))))
(br 96
(br 79
(br 125
(k 8 5 12 0x2348997e46c949298e594b8c468a17f5f4a6133d04698c83a39192fcae27a6d1275fd152613d8acdc58cfcff3b11342858a158e44cbf113a2c34da4ad4f0da26d2b3f3fc5c5891a2344f2fc362fc4090ab12b83aa5642ac4fe16257232435633313a1b5625fc96fe53049c94da21424eda2236d9dcf44a98f0d232889378684a9541073da3a6f09929b56227426c89d6e770d529ec9b91a23537868465269d17e1c4b1499139dd747fa4e9dd34a4c34a2937849279d9374650949853c649bc2542155a2cde233d3689b23284a233d05dae90a2c438ced2688c36672f)
(br 139
(k 7 5 11 0x13324a9b24a4cc5168f25a68a8c4c88911a8a961b3b2ba4e893d1e5628a99cae1a4ac9b588810b645d1d7e1fc42852c34fe612666392c469264344aa34ff2b26c7f6b26629e564ac99ced164cc1753345c9ddf2f16249449d634d3683fa27451133f87f88926a5869251fd3a7b)
(br 137
(k 8 5 13 0x8d91c2414e4a06f2f8498c38947464a3afd0646441afc52cccc22c45494c2148da38ff0924e426ae778a110a54d5e5ea70a74cebe4cca7534429c6ae284429c446d24a68e36b2982148da3c24a79798e564b21a9290513a1b50e919454e2fc8d48e121ce5097e4cc999fcbfaf9840d252a74fea7b59094949294e2475f11a4edbcff6b298a710a2950e23440a96be50509829851e2844ec64284eb3d0dabf0d210ebf528abcf48ca9666619d96c4ea7a1426d5f9190a136afcc210a5110b2f0979b542bf849ec536569382ed142eccd525f854cec929fefe20a5f9b452a751e232a53d8a913386c4454a142b91a2fd8e36a865e8b)
(k 8 5 12 0x10b3d1ce3f88b99c551120a29e23232661bc1373393a141be77119787122c2766d42a232f14e4ed532377c3425e9b7b91624681a6d4f190a52c5261534b2233b1624ed53237784dcbc4dccc8888754c8c2c6da2fd4a1dc2feb76b20a9b378a2afcb5936a929cedee2744557e8c85fd6ed613a88d6cc22c44eafca73b0a5ae91a9b7f8919bc4252a52c1420d624ed7f5d23229452c64da9d236072511a29e222349e91a11b0929c4252a8f2feae5b14e84a4a29c4aa53099e94d0939190925d5e0a6d8194d24b572325264a5b22a16d92d5d5982c8c5161a23c58886afd4a611525392cec5390d84886a126d34884cf5432f7b84a91a3de9a12b3347a5f1527a236930906da6854db41b563099ec45df2b))))
(br 115
(k 8 5 11 0x12313b529634724695a4c22aa53e81de568d2261174746a964a4909faa32b52852c4c3e8b1294a6294f73b11a0a7455894b2b929fca084f5df134193d41c4e84e9753977c4e5604ec960e89a951733094cbc41cda7f4586d0df3d54883a2c1c65e6f4e897c544148734c9421e67171168b925454175df174aa851a4648390f2522a44495c5666257158b84ac8c8b9c422e0e19e2a8792a348b91949515439174960a9d52aec45e9e4d63222f2f1d7135b4fa24a2062a872264e54745657054e91540c75c644551797cad2608244dd61574be2649cf6566d246899177589cd7d4d12f8a9273d959f562a7)
(br 88
(k 8 5 13 0x1850d10e81a54468ff81841b1d0a2347fc0c91a161210d3f8a4a1a7f84c8e562348720c8692a3bcff3b9ec43907339d93b07392bfdf6970854aa2e10dabcac86c450ea710e8b8fb0fa1f51b257f83d9bcfb23222f5d92bfe761f67fcec4fe463b86d8393b235fe8728a2b27fa6c5e2213f2364aff05b37a2e117aec95fe6d81a6c868a4cbe460fabf818419fc4a9571f88ad364ebf0f62228a82ba961a7f9f849e4b692224464a2961b575fcec9da2217f5d84836d35114267a4cc632570986cbdf6254468399f57f2548d2f839091294cdf7152528495d22a4cd36873e9234a51b257f8fb24648e52276fb454fa0da9b46c94205363fab2a281fc54fb4d2ba574951067929241ea26d5294984c362e93)
(br 134
(k 6 5 10 0x6f06597a2c979ee9b22ebf09bada460c745c4cbf8b83dcfe811172672f5d94e6d2667ba462fd078b96d0f1113f9181c53f9997e2fcc73b7d88708797c8e0e41d5d4143fa0e82cfc99cbca8afe2e93)
(k 8 5 13 0x44c8387fa4c53a53038ccd45f9174d91320c2fe2644cbf26e2e7b5093b26d2320c8b818838bdc5d7f652068b9174be321375383c8d272509b92897a2c7da6e2a0dafb0bf7dc543ecf31914b91c1d264ed2309726e46f7233358184451f2303cc957e9320e48c8acae22870bf928c74ae2624d111132babfb8c962b3bb69f443a0688881a2c9cc5e0a1bcc70c231d169dcbd118a90507bc545dc5e7645e06414a74f1233f9054990e40c934bcac52c91c152621e2224d1781c1c33a0641475a1d160f7444f643984819e58e10e6b2070536a6e4a8d0f724b054d83fc5d7e1072520414f239a845ebb05929b60641d1721c8c87f83a2c43843c1e6a45c40e4725829b5269d)))))
(br 131
(br 85
(br 66
(k 8 5 13 0x89d3421d4d5ccd4126875c86f0d645a4d2b0d24625e6b63a9e4ac49a5c469ae12dd172425ba496962b31195888a3c73cc4ae31d251fe18d2fa9c25260de44d8f4124e2a5ba2232b89c241b562548de11f5f15f95c4d4b0db538489196c63ac4fb2535cf4739139183cc8d8e0d63ec8e9e1d41ae474543444cdac921a4ae7a2468f8996e121ba468cf0918e324c7579237f9f46389a1246396c44cfa4d1f9be4b5b0a2cf6222226d48d1e4ac4ec8c506471137bdc06b889c43eb1cce438870ddacd948ca4a0d725a7b9c374d61c5ce20487324649a4db2f4786ec8ca09bb170774393a1cf2f38c9425f4f929254e8c91dcc79e84ecf435c95ba611239281de9f25738b10d6439a6227d7f8929318bbfc21ca593a79a7838b1dff5711312edd4f5fe50c649ac21e1a1f5623f97c44df33)
(br 56
(k 8 5 13 0xc71415792f25f5b88cac24ca59cca4040a962341ad9ef21044abe262b72b8888ba4cf716da0a9f5b90d341be4684923b288711e8b508bb14a2a5126b14f594de9557d1422e6db28a09f446c5d295792145dcf05109938a7cc5410c7a0d6e460de932135b3dc479b6570d1412829c936462726713991a4eca514548a94991a6b8889d2343c9f449a2dce142c7123828a189d5c7fb9e5248c91c45ef252467f8ff50845a4c3fd269db28485ff4d888ff2a73917246d34899fe9d738950db6511e56497ce5454aa8408122e2655a6c45ba4fd2f25e2a72fa2c461b33)
(br 71
(k 8 5 14 0x56e267b91322d4f3cd343ca461527d234549ac5c9929511a799286b0d69711a79848752343de4b4da292445a7e4e5090792b976772228ba196910946a8492a8a49b9e561dc9ec441f60a35881081ad9f52aaf12a12a776e8fa21e22a921a49449a34116b67b9f6ae799196c44450c948b6e911246254f2932464e41e6732f57a235b25ef73ec8421a695490d49497ce4f21394ab7430a354210e81081113392aa5c7f87d64aa48b8883ca344588610c927d73ccc91a124369a48d659292326b4d2be48cf25366229499bfc93b2c95424cc8b0a5508933cc95ce3dd2b48c1932f7b8613583eaa50f331161533d6492b43c26226d)
(k 7 5 10 0x22e8d25c4488937a2c4852e12e6331e5f2308b3e9120da25cef095888b2133d43d0c2427745e8629a29a9ec94929097e96e70adc8416d1a494814ecfcbe21245ccebb7fa848b9179f88d29b451ceadc8422edd44b1e9618c2249d35aec46846c46b20c66b3ed6e46af))))
(br 82
(br 56
(k 8 5 12 0xdd11786a5486886a75023ed2a13a4347d4a9ae460ea8bc342762e8173886a5e3fa2463905a798c3e90586a04f6af0b618c549bcd62fc6f0ea39e0a7d3da3c4a64a374a17f8af20a7d1ee5fc94bb097c9652fb3d83dc15ce970637d83fb757e22e4ce5f0d102dd5d8dd5080da7f86aedce871f6a3a2248463ca4b2cce2e45c9991a595f729a283e8fe36a1c36a4248623171524bca91fcde11b5b63ca64a1f6870af95939a58a5d966717869390c747504e70c63686d639f60a93)
(k 8 5 13 0x4443a8e7439f4254b9459117d9b494a74638b95b457c8c89d04fa2272f39d1648d130dae705dcbe829cb662f050c71ee3de9e56ec7219782bd2f7dce6524bc22d42871619cc5d191f615e7925e57a241e88b2ba867329a292324622d5d909d445ca445a22879ab7473a2e9c9f62231791c340977d8fa491e51a514e78687f206bb2066c94297061979420c27d46abcc624c2352a227170fe8d50aed1611a3eac449ae44e50d4991a4d9e58e24c49bec50ae44988b24cfac71721e4d61844bae429a3542bb1421fd269b21a24d42bf36c944ad2e49c91c45521ec88c8d8e10557ce4a2c4440c4bdbaaf3d9374f3e911256b99989d1ce61246c9284bf0f61267b63ae44450ea99291139d168f))
(br 88
(k 8 5 11 0xa12121027b9be061031106d6ea84fe9b20617e53509034d848c75888979b5436b8483fa849086d50cbdf69728e86a4a3e8fb1e49b0a3b7642a1978dd1450b27fa3a9aa18babc1b65e0dd90956524f6121f74725e2be472925e918af1b4fb05928811ba550aa103216e9e43798e6d0da908811b69a7f8ba4c12a7f738f664923324436464f593091ce4387f44cd72b1722b26d3fd0efb4b843c3431d341f6635c93d12b39a38c7359bc289f6639f52685)
(k 8 5 12 0x948714e8710e29d9f8713fa2c4da661be2e12aa58859f97d16a912b1f52eb91020956cc34e20c72328a276429790b2b13a13a714ac94549724ac429734b86921214e52e53b17378a59059594d29652e0b6d92d1c888635164b5b07b9082ecac791ed4592cf4faaf1174a93a07792a5497a74e245c37a75720fe16c82a52714a89cada56c9751e8b2b12f38aecc72512626e5220a415454aa4db22973f214ff1757a343688595899b9c8489321e4a7110e10e959a8ff10f3304f43b664a1f49a9441f5b32547a6d5244c21a8d8489aa7a7528f053ec8c86863a6844683214d4fa92b9c478fb389210e2639288507d90a04435527527a6335a0a930548fa46b652642c5d5ec9))))
(br 136
(br 71
(br 85
(k 8 5 12 0x6ed0e4215936a1c5362b2114e224878490921d1a4fcfb3d9591549444d14494da871bb21054c968a29e433d91bbc496764f49f99bfc868529b47d05336893db4fa9e8fc2e67a8d9285b4fb250da3e85b4faa718cf646053548fa2a5374d07d9acf519089a2845d6c54cfe770d99bdc2664f22dba4cd09468538df4d26691c945294e27f5b4cca0a732f42c3656266dd8c87514e8510220686dd165548a13a8439ba45d0e66172855392b4be126d1423dca75c9ba4ac4f90f2f84a34549252732f84939429f67b13)
(k 8 5 12 0xa6abc2be56a7113578750412e67a7f08210d34984d643cad4e8d09187d90bbc46c4d5e087959b413d919b6568d539274ad33136ff24c3683ebfd368754b244ed1621c8b53816e76690c66f1ee44a2c4948b1136d2a88984cf49993344e4a266554267a24643c95366d1ee25f134591395845bdd359dc34206d94586521c2e8db254d9f5529f08acad4e4ac9b9284fa267b89f5fc947b92b9a890cacbf9298c4ac7ba6e4a873e8bf0a192abc8b12f898ff0d31926cbf92955ba21c21e46ef24636897a24a08db2bad8a91528799c4c438156826f13e8b9dbde1aa5))
(br 61
(br 82
(k 7 5 9 0x15f233ed3509231d3725242205565f8fb24289a242062ebf578893dd61459f4227479b8fb1b218df739978fb9a81fd3e2fe8f210ef4b913459130fa4b8fd3f2792b741fcbf0bfa2c4c3f98458a266d8b8fb1f63ecdb2f11313ad84dc95ef0d)
(br 88
(k 8 5 13 0x3de4e530554f87f4d8c27512e27e2628727298f78684b94c29d14298975c9b67a8510329889897818deb914329d167a12e36d15368d1363bc9b28e9f30839a7d0a7d0c21b489dcd1a28f1309717b4692424a7c4b93e6d89cbe7b0905cd1e7e26d0d02362b3b4b87f4dbfc2150d9da4c1d4aa4de123ea7e4a07d9ebfc27d5e5362a1f67b3b9093b102931094352e6d4865efb13e1bd261f48d1844d81f4b214c9345469ba86e0d5e24e9f13e11a4149c350a224dd2fc6e89cb750d44a7c286325fa4c8696f8aa6cff17)
(k 7 5 10 0x1172e48b92181abc5c8509131357a340773ea5c4da2489a355ec90d91179b94d3747d7dc848b8868bb173fc4c3a84f6126328f172ea855e9f022d42efa187d0892ee76ff17673c5d0e11a973593d4944f5de1dea192cedee2843e88112335ae51a425433d10218c10f3d97d16121f48b1b28573a2626ab)))
(br 85
(k 8 5 13 0x12525629d19495634d1730d11224a84b76565452b4393914c92a564ec93d0e2f4d0a78bab70d5886d0a7358da7d4ecb58771264698c4b88931aaa6babc242a43585b9fa9e8a09fac54f453ec8e7aef092cf46ea1e5e4fc3ea4cb19d89b2c41736535cf666ff21a9387707db5d34438c234a6c31cf64a49453925468c93ecf64627ca08a711271a2836cf5732f13e3e83b98cce2a47d04f3199e7a284a94dc945667e13d5ccbe1b1999bdc1ccd6998286b7556e91727ea70d65054f5b2829fcce1a1b44fe1aa714f5b17212e534fa7f33a68dd8c8a0a5631cc8897a1cce9add1168b89f0974f966670d44812f279d51650cb937ccc4ce5f0912f8484fa2c8799a849f833ac46a4382cae61a4243a8ce2844b9044e65f093094d1aa7084b246ece52e1ccb11df090c758902a7082849851a6b116097a7e66899c9f67b13)
(br 88
(k 8 5 12 0x89d35ce49a9c106977ba32206831de6344e7a10e27e4af71068694d4fc4e6607e45d25298aa9f2dcec498933f83b889a066329ae53324621e7b094b889c5c899540db2fafc24448ef3693326757a69f53e48c9f1730d086a5f5f24a9ec8e264f5de87267170a927e869b5ce1f53e4ce2f4d53cac1b463a1b17538a1a1d2e276a90da86c5c4ec399074d369f45669a8685729a7f3e9591b47d436fe5307d9f8c999cbd3e12f3b273370ff1712baccfca69fe2e47d9dd5c4ee7a56481a6d0c9e8879993d4247d36cbd26fb)
(k 8 5 11 0xce750635c9172ecbc4d8a75ca1c86a8a5166e5667a24aa6cac50851accf6264ad0e1fc9b5792307f5790d53cad728d0848fb3d5492f07d73a267d8499aeaf3d1fd5ec907f25e9dbee26226530a66904dbdca66d1198992524b337b9f43887ba6e4a4ed411ef4d08799a27452ac3422cfb43913b8895d7e1221c21e665d3ecf55222f0d1f411a8b8bcbc1d445a35424108bb587591bdc7d846d5e5627e436af2b91a1d4e9f)))))
(br 85
(k 8 5 11 0x1172f29b050774a8469175b82c349d94b4ec84dae7a4244f66a2154e9f95bbc55c6d378a550824ea937c35b22947d1522a66a2a54b0d12a1bc54a6d4b159dbdc14e8528ad9b48999f4a76492921a6f528548eb6b3644fb267a25e851eea58cc4c9f9131364989b3cc144266644e7b2f1364142da554f4f75895c542d915548a7415933d778850ee9e877469e49f89fc5676426aea97bc8c2ec9f0c6214ee1bc859e8a50fa8d4dbdd199d83ecf4235ee2149b9ececab89b7bc2424ca2cf4da2a5ba3ec6646374234c9a28ce851ba27ef742c66262f74f13e9b0faae93f2129e4fcf44f9ba53c26e5ea7b75ee9ec244fc4e66ff)
(br 82
(k 8 5 13 0x20b4b20b3b20aeb0e78aa0b233fc738e71ceff3dc91c140fb3b90c0eba3ac91b9e1a27c7390591bacff40ca74f20a29e2621d2329e2e4df3b8a837a471522682d1ca652c73c5421cf78aa26284a76d468a4c5427e5243c4c5c8b9bec153a2bc8286f899ef3b1728ab9e1b2b0c67595240c379d4875c873984a93e887276a94e89318f3b1294ecd2a96ec649487d43a6c899fe5782b96cff8180b73b4f98542bf)
(k 8 5 13 0x82881ae4c6af1d60a19ea1a9513d4352aaf95a9c498eb5086f08ad3dd621cb7231d695a4c44dd6a153853c3421606214c62bc51ca6a195c4d728d1364589b1d48b3687d024cb6953489350cad4e0a69596c7b87d81a6c1aa2c3bdb22fc3694d2b2d87f92381903949b5365111624ed99789b91898cd5159d88b4ed2b7783ea6dfe26c84afe0610b3b05d9da2d03899a5529f0ee3784f2888abac3e91a635791509d12f49c2656ef11695c4d4e48d3b25f091239d92384bac4393e2e347364a795c4c0d29b9dbfd52c9)))))))
(br 93
(br 91
(br 137
(br 69
(k 8 5 14 0x14745c88906ab23e13db20cad935a9c4688d242ab3c8ab83a547e91f978791ae0e1e48795e3cd94e18ca943867a908839c52643c40c86069d0828187ecc63e1cd1a0dc8f9b433a4d560b31f21e8bc0caf3788d0da1b5b2ab093a58937088d35c342ad49ac88d6cc54e2156d920643c39aadb34308f4855e296066c8479fe0a86c5cf2ad15306f52ccdfa374534ba418de7f111528bb212a62965efd5785d2424c4a5c1d21aea95b21b5332674d1559789d2ae66fd3488394a4cd566906d1a55613f55b754ad9a186e90da986eb6642a5274ce05538aac1cc5d23abd2689)
(br 74
(k 7 5 12 0x6d08a7f10ec11562adf62aa044948a5964279153558ab99903539824e5251572f2063f984a73c8bc41883083579e43da7437506618b8ff25e930a58890f1116ec855e837d8afabd4320620d5f3926711849331ec3ca4c963f441c445062e45c444fd8bc8506af3fa241e64291889284909e4963f45792349b74fe24a9d1427f27a1ac79998a13f916121024307faae7e871424fe22819fcc307)
(br 64
(br 78
(k 7 5 12 0x12fa193c56c7caf928af9e42784f8ca854e7315a44a1c9185f2b63e1aceb23e75c8caf9ba2b63eab929391ba91e0e2e7b09091783975421c5ba930929cc7b5684f8c92f54e7a21cb4ab477cf63e2b44f15a484fd8cc5d5e43c8f9ee066f)
(k 8 5 13 0x2b43767e464de418869b49b1120ed91063f87f29821e224bd41436a667378dd08bcbe1aaf7d82ae5f1710e55ccc7e8fd286ab88b74c2890dd3093f45cda0f26f444af56a3c8897922e113176c9ec3591936a0d4a20c3fc7c379b258e3e7912f47c699c99d4e0d6531cc610738f9e49f8d21a5b21e63e67558830fe3388f20cc317106fb1066f57a3446455c867e0db194f4f22add60dd3ca0cce40d210f3190f2ad3784f4f2ab156eb1063f99c778f26f998673f49f8f31908d3394d14d9c99cda267393ccf54e156ef2bc19d120db193ca0c7f7d907106232831ba8f9f9b4569067906d908fd8c87b5699c3389e1042431fa5cfc79299fe2ea12428c88ccfc8cd4e965693d19c469e5561ec56906670ba8c833a36962355a1b47f99d56538b867224a112f3390d43ab42b47f48c8b8f32f2c8494cf17a5abdf693))
(k 8 5 14 0x13a56a4c4187b1b2379e55a0d26714e359e67a8d0f63c890a0c7ebac9099d420deab4e8790ba33c8439873104f24549a241767a819110ca12cf2d9528ad07b37a3d3a41d051061044b3ca223f11e20d826910752888cf54ed94686f13f34a2e1ff171e51aab22e1a6069d4488d0fd8ac64a691a306bb3d037ab437c641be5eeb4792114b194187fc0caba071941d1b2511a304fe1df2141bec478e6418692348f0ce19e2a83198609fc9623488a9a5350746cfd57330839ed1a0ce60a34fe0cc918f6dd0666f4791941c5d4247d532428ca0c3889d11e8d3caac7f8569fea62751a465061a4895586ea32a12b45095a12d1255119508ab449a48b1701bd451227ac1508895688727add4ebed266d))))
(br 145
(br 78
(k 8 5 16 0xaba1c9c9197093998ccc4266283ab639e6623eaf21ee12e91907717cdd44a948cb85319089b23c849ec3d87749aac53a13294a90943c3fdf69320e87c7d0f35121ab8fb15aa78c89550d2f8fc5429d0e1269523e8726717838fb22b0f05f49cce5f0d20e4e6b2194a19499c986620f33184843e073112b1f53c145660e60a721d71543c40eb66ecccde2670720e20f5f81db486a06e17d873cfc509cf332630f1827390f8fd0c818b2a073187ce54f3d1ce3ed263ec93ab91f40c738e7430ff7da4cda06f09999090d62052aaf21255d0e52d5782cbc848d645e9e26d1920a4ac5c4a9dd5e5b06920a793593d1a499cc4da40c348791ac8a774aa3dd725)
(br 74
(k 8 5 11 0xfb1833528e445f71513641c9b308a3c5c13e2e6157907207171172229b30d15822ac81845a5c5cf325105849357d8529e64a4144e613314486d0f2a720a40c81c96b620a5b21e3e614d81fd5f170f70307f8488a9383db48390fa08797f9421fe83558eb928a7ccd1515e2bd37112bf037d90313f20763484f247d826d53cf490a664be128b90947c908a7d968b630635091147e83338391722e8386f092424c63ea787b7420f1757883a234f11757becaa3ac1ad5e7f0ff090fe45c8b9c55efb448a7077839f69328ea7a921deaeeb1418494ba7c5d821372523f070d65387715e937d87715e4ce3f078b9c4f30d)
(br 70
(k 7 5 11 0x1093981b6228f3587355cbc29e5229d561574525f15093558938bc94309f68bb7481a5ea7b18a5144398c2ab14e2129355cbce2791091be1e0c136943879448b8c3078f909136c18890d0e6796ca1c9c841abe6255c9893fb1c0c55e062f9296d2067953887c7c419be1305)
(k 8 5 12 0xfb06d88879444dd038bfdf66d49aac2e8da2866127e6d908d910e551742ea22811266d6ea6c3791521e8398c839e65e9092541e0a0ebb1a0e53c1443eca8888b21106308af41e4a24b0715f217d9767a43c839098798c1ce0e0e645d1f07389e4888412287dc1d172ec85baa10458c921293053ec90a0d3620e41e4ad90c31f43882a04791118ba24359078f92f88a1e1a1b27908783a1f2f21e579076ca232108ba1d213088bc94f2811f610d3cbeeb208630d2d218b9ddbaa525e2bd2624d0e21ca1424fe11138c3457c1449a0b251125087f2bd26fb1424151309228811f6790f220a79a1a24a110515f490db2540a6c9ea1a4c47981a3cde06b368ab14a294866d9fa046c90f14ad91ce4152581a05360a33d479e54ead))))
(br 153
(br 74
(k 8 5 14 0x44441e2219e3f351117d8a0bbe3f1523ea2a228189383c9487a1247c9b8a87fa6d0792921496069d053cbe1e1de112ef9c89383d962e5048795629e2e43e6b398fa22dd0a4c563e838ab23e92917b3d8c8fa226724ac111e4dc0cb18ce60a0cc219c40a6d4e24c47e2e8308a13cd2ab30516fd08a8f82d8a88a9748ba29250ee44c447ec54d247c4087f1249ca054e375030db1f4d98ebe03197682812341861e185fe8343887d0c43ceefb13187a2c3091f3c9211fb410d28b448fd4098c4bdf621e1e7f91525efb22b0f3ba0d573d07955855cbe2254d2f8f888bec4bc97c45f6670f221d124dc5d06263171068ba6c4588b07145612453c8fb40aad270d)
(br 67
(k 7 5 10 0x25ea1c3c56bfc3ad5a2871f4ec941b284a5f0f3fd5aa7026c7e4a21f1f0f2d95385b3643c8e31f1f621e505826f97d242048f9e55a7e87d9be5f255298c878ad318369c4aca12ad11e848fb2f8ff0773cc264a9d22832ab516930fb368a098488bec30bfd3629c308676caad1a4bd1122e4465f0f0fd8bbfd4a83)
(br 144
(k 8 5 11 0x8b40cc440cba6ea6c53c83d543beaa5da695d4d488a045362e5d6e829b17ad9b48b93d9f97662a10e247d4e3edde22c5a20ee54948ba074d0e22068f539443894b57e4a5d98892a4c40d3645d2681225c2ad0ef29add4091f45c81d3481a2e5d1ba13d562b73d44903458b6622049e9748cb9d032620e25b4087fbecf29370a74175060ee8885d6ea0d121069b13692ab48390792b74f29f883b6483b9c27f1f7787992ab447cba47dde39d02fd22241db2dd459251165d1fa7fc0d3aa5)
(br 60
(k 8 5 11 0xdb0d1078690792a3423c8ba4dbaa104b22d1aad156468dd41a948ba0e2131f27293868acd762a41e4a9d11641e4a39e2a28eadc348394586b662f4d23e275558c8839498bca5196e84693b1f21f198a89b1fe838ff41ce6ab1f6419193754ae19290f0ad276131714a4e89d26c7ca2b645588d22e9d84a4e1b2f02363eada096541c29dde849f71520f190a7778ef7fa0f1fb182aefbac93f70c569a454779ce81a9a5124a1de1223ea798aac2e939408ef49b853b3d)
(k 8 5 12 0x23c8b1564da249898226c6ca12a7288ff425568d23287883c652573a7423c73a2c73b85021bc0dead4350241ec68b528ad0da9b1637e8833388345a9512364222dd4d8e70ced953944529154362241d0d6cc5c39cce4954172861425126caad1a21eab1cc838a78c8ab92b9d3a30460d351f2124251e47ce14090938ab48f86f0de8f9cf634588fa2f631c506a511f8b8418df1523f172a90745c8b9867e22e9320d820ee6110645cc24508f1b917309c612a10de22c778f88f508e720e84ca40df1f45b84e620e84ca4a4a1f1749a74bb2f)))))
(br 129
(k 8 5 13 0x419453854e136a798c6441c40ab4c6a1c9457e12273293854e4a55f92c7c107470eb20cdf4d08d2741b55a224539e53a46d461f438b88357c6c8d9a1c5e4a284a74d44d8930ba8313d92a05421092ed0cafc951a5b13d7ea2e8488ba0d5f92d8c8b8fd55e92102335395f92a763f0504093d41e522bf3d82cfe4a3f4828a1c3d3b31272a1a0b258b845e72fd1171372536892cc5fa0f6772253b050afdb64a29c94a84284b67f84cf63e951259c8af9891929b31a390509331a0a8b1fa9cc5cafa7a4f6a7258f91f0a6a8f318b8a6895afbee7a57c2b54b1f929e44a94a077529bcda1c426263879e46f56a2c709297d91f828a6cc67a57d1f92a768721)
(k 8 5 12 0x9d14f4d9ea1a51633531b2364e798931143218cd0c6c86f3650e5092525f494d9254352a2344bc9795b25ad914778d946892c844843fd2e4a79a994d27171113f82869b2904128a8738642106791dc6ea2c32a7b3994a4c9e89d4445167b5390d0e1e54d630a12aa93a686ea8493a1d2c838ef1de8308113a83a555e93a5c949ca224e457d2c9ca22252dd57d4d0649428a7157a4b65253534988ad8e87218b84ad5c4e4c1409570da6944c44ab8c136a848ca1243e8221e770814d94e63508a2a249ea8b0f88d0c57887284950898895e512a3178788cd4457844c44a33dab9412a30f28b11a1a0c318af43c57c26521026710fa0d262e4a44ec843b9030f1219486744bfc21a770da8955d5d2a2b434a745450933a250e2332143c849fe3fe1f4911619e82af21a56633573ca4e5efb)))))
(br 85
(br 86
(br 60
(k 8 5 12 0xfb0ebb5d3452a1243d1f869c4829171f72552c84365de365fe7d897bec6c8d93a882c850f40caea67314a236122049ec7d4e27aef4c43ba1e6f0898f88bbbc8d8a8ef92a965624a8b14a8112552b65f743073828811168d92829a129d112a514e8d2d86f0be890de8f045e634d2692152a2d421168d14b150df0d14b4314b256cc4c9886d20f254350222c8fcf46fb589dc4c83c650920e8b81ca2e26e5456b21550941c84909338e7257f91f08bc7ebb432264bc633bc343fe9e53cde2732152d138fc954b330a56c86314b3911e52a4a3ed1310d3a91552d665e55e864b0ea7da8692d3cde24b310634696c4c4a54b8a546b654f23)
(br 64
(k 8 5 13 0x29c53cc4998e19091424e26539cc2791e1052623e8d24ce61539097e4f1bc2097c22a4d2fa4c5fa66e74592444cf73787b9f6086a71be22a54383792c7e94b11266e7026afcde50d152fa85160a6cc498c5e2644e4ae506f89cf4929165f09190cdf1147848dc3251c2fb04120e29afd168bd2c3fcce19e2e22a8722a6745c7d266d22e45c4f62733509ce4547ec64508a216c512f8eb227332ccf63e24291cf50f414898e7539f64f50d99cbc899139e8e78288fc4d0543d0dc207316c4d17035339132fa2c258715f9bc269dc5f8390be4d45a4c2892f899337e8a09360a0b64d92c7e629d)
(k 8 5 13 0x7f899b962e3dcde8f020cad261264137a2c019e426f9590516a506f19cda19d178291345c29cfd7e22e7b9b51e750f63aa34869b21b4086fb6ca5d0e1ec899242588899db30d2125294f1546803b1167e7fbecda8709d8b8a58a8771f63b9b64abf498438eebf11b11086444c66f0839176ca23255f8e1456424450d97bec22a47d0f70a4d0f330da378670de19c2a9bc829717d262362313459c44e863bfe6645882c3c50c49bfd0f3311f97a46eb8489d13a6f08798d7e8b0da1b5490be378d9999ae5e7bc348494b1538852d0c24e2e212424e69329657053ddde2225f1bc4262245c37ccc8497cb2e51fe22309468d90aa39613114bb1c4a486cc62e0dee17d9b45291122aa56c8712221fa712097c6f49a2e2689)))
(br 71
(br 145
(k 7 5 10 0x24c3b92a20b2b0db1950887115524d1264fe7a5fc9fb74469bb758c89e9426d235fe2349fcf54f7586d7ba0490a6615f1722e45d4243308770934a8956ed961307043538f7379138693313d9fc4dba0c2dd12e44d2530c251b11)
(k 8 5 13 0x45c44892cf46f409111b288bbd17279073c854c3c868e1779ff2507ed461f1708299c879e51b0949cac9d9218b850a0490c5dba2568ba4e1208a6d17e1d66c92e2e1b49f9b2e1afa043792b9786e92e2e931de4adeeff9294b48449a2f0d14e2252b8bd448babc43c9093b505135f081508716cc5e968b7e83667f1717286c94142a79592545ede7b9bc13d97d151b0988c4c9793d25654d3dfe22e45dfe8921e8b94b86a548992faca2dfa3748b1ba9a88b3494c4247929a843c84099d0d394dd8b86ed9612938388ccf49e84d67b3fa79211129395bfc54884a25ba11b0949c1c8c8a10fe564590d184a0c5c8b6e88b2548b92a8d84c4e2333))
(br 126
(br 56
(k 8 5 13 0x4bd4329c52889438874983da54a0a4ea71704f9789dc3c7b0de2786f5c91587cbc98a1e24d0f97d05161bc438a527d0d2f2869792e2e262a90b2c7d4a1b5261066763c946c852ce4621b339a5c5c24e4a57e6217c449bd0f9795d4c6428b5f892a77171264c61e8b83c4c8fa227786f2bc5165e8b87850622ef3fc92a235339850afc5f95152ce4378a5a0834c3d16890a57794c43e8292897a9e2273a18873fc4ba051716f40a9c9da5e4bea688a2c2772f14f11409be262972f0bf21c3c21d526f0ab8e72f89929838b97fc943387719d1605533a050e3657e4e6271749cac49839a54ee47cff9588ba571311f278e73bcbcaa12e89043c1e5e1b626a504530a5424c8ba56875290d184a74a99ea222439d4b21081739ac954e821e2a12b594849f1f1b24bd2650e2295c4c8fc1c17d521a48717d114a89389c3d1733)
(br 61
(k 7 5 10 0x538a788bfc92a2f5313a20e8b5087523e814a8a513a5391f4aa04485164c53aa19c91141c2e49d73c5d134328653892cbd1f54e2eeb172106b9339424e8a74a82569d224df410868e66795895484286568ca76a72513b174085fa8450cbc5c93db4c7c9d84f63e67afd2d1713)
(k 8 5 11 0x24cb929c4352a23e9328a8350c5c3fd8e8b92a0c26b1fe8ba550e29450a9d1712a61153928a163a2e694189ec7c508a72f86f5c850afeb72f17e285158fd2d17132223989523e77498a90ff30a550e45c37c4c528d247d721bca550d2d172b11923313173519789d22c88c4c2a5068704e9ccd20e66924c8a1050d126889ccea544e752a563e10f0710f2b7fccc4849508345c563e47e0e7f92529c4aa1a29e33177594b2bc4352b1f08ba563e57c1c3594e4452aff9592507fc9542c714e5086d5043710650cce5e8b15e495fe063c565f2522ce7191174a8ff22d430707fccce655d4e3752a3654b35cae2681)))
(br 131
(k 8 5 14 0x424516137325e13b214ac3feb6516df2fb9bec84855d7f214a5f625e931212fa5494a121093992e1b50f558f909117115fcadbb430a1446be4be122228b222932be2e2b73917ef710229642638a5a4cdb650734593b7bc444989d445023fd1a21c7fa34c35792c4c28b2110da2d46ae242af4241ee45cf28d6394b3dcdb2526a11b416395136c348a0dd319dc3ca5c52a2e8923e8b8ee8724a5b43cc7c92bdcc622247d0f4339a34c32312f9f8a2a1e6a1168708b40c969a23f3f22c84a3e5153f15739c4dff254686142488d044bd17aac7c47c7e4fe5eab97dba24c4ee1e2548ba76878fd2c84909a0cbe1a22d2520445a4c596124bd4a2964a791ce6b4eccc8b945848a5c5c4a9ee1baf7a287ba358f09918af0d6672fca2c24a589584cfd171215081425fafa5e81b4a2e267b)
(k 7 5 12 0xa727a4251aff27aabd4c4f63e22c4f6724fce69577d0c929258c8a79ec8c4952f1b31727a449179cdbc1ce4b576e8225024a96c40912d9868a12426f0ce8c8a1116819ec948cc5cda45c45d2527d1422db28713d5092545e8a4124622cdab922edd27b1f021e5f3da2c251b13)))))
(br 82
(br 126
(br 153
(k 8 5 12 0x26c7789b8ad6423eeb23f51305072f1414188345c8456820d3a9b2e91f0a133c66422748b15a8c95d2b6833b899bc568ad9d889125a9a0e5e20c81a76422248f867a8a0c41c84c6ff1163789705a8b0ef45c84a6182494ba24a5d8fcbc8b91f1bca1c5ccf2141b9c45d821426f888c15482b4df174586f08fa0e71b2a7445dde8b08b117113a88b1167f2566f8bc4c1dc6f2a88b1bcce117071069b60cbcba1827f25620e1a6714b3052150a2d2a9311206f159b41726f3688b3aaa42a88b8385523f131fa048f8379dcc6616083ba0c930c3631060fe6f49883c95ce454b0c963ec13886b194204ca830b9328b9448630c63b3889b1ce3510265419bc548816c9ce8b25622db231984ce87)
(br 137
(k 8 5 13 0x978679da24126751b28733aa457a424465e5686710f1195a044aa1a12a40a5c832a41bd2e419d5fe27447d4736c14304da549d43686d2a4713a84e9b60a6f498d91024e88ca0cce6f43c943389c9ec6ca1e5ea70ce378a58de891639793b0549887a5e4bc1c1d5529343a2c958d90fe930fe23f396c8b9499946092645a869650d2b1120f6ff1fcc34b2d8890c13692b229fc9091130a1c305263052a7b5f82bcf68910e0e28733844a0423a2cf64304095e7f4494c548e248542232a92428b449394acbf889254aca1d2d729337939296126732123e58d67a8cbc1b4e2bf14b5467697c650717)
(k 8 5 12 0x12f24244ac6ff12e2a32f43c3c4b91641ce79094747c87cec225de7b14144b9e0a2fc4be1e871053797e08738d461f1731d0c778ef87838c3c43c44de25eb922aef14190bfe4a5153946432d04546ea54e8b0f2765ca1e9cc144bcee87afc2fd77b69051bcbfb186725f6fa985d28a6510e11349829bd734b8ba4c5052624e2a21c31e964868e52e5e9310f4329e3e090a6d42579bc21c6f9d88715c19e5e6325e13caf228ae7b3b88ca3f2f5ca0c4bc87328b94182dcac979365d2987b06f2f0c64852f4acbab913b9290d2b64dc949c95b97cacba1c50f5337a4e2eeb20a4152173853e8f2b12aff5389590548676e715f9092195a3eff928b6afd4515f8fc848291990cec83943909435fca41fe4217f29928834843b95abf8fce62f03)))
(br 86
(br 146
(k 8 5 13 0x459d410d3fafd26459b47b8f60f63ed2690d74ea484908f6970ee415822427f1de7e484770f6292ba4c829ee4ac88a5e8bc4c3bc16c60df171f68b95e428b36a843787731cf616c44cb6971ee494680873f36cbc4b8f71309247cb61fcee23f030b7170ee45c779fbecdabf4987d9b4318eec1439c4759153f87f26c1dd7522a1cb62bc7f1829b0c640ce737a2c9245ce722e2f9bc909ee2d8c13dcde9b1f60fcde1ee6f3ecb68736a044bc53a347da2c819be2e25dfe0a77598e8d3d8c71ed3b1f63ac6d9798c378a7638af31a34e254c3186f8986f818fb0a7819bd37172667d8414cd034dbfe4217ca710253a66e70aa3ee0e1bcbed9043379dd0e79)
(br 134
(k 7 5 9 0xa48bf88c5c7dcbc889161ec3dc7c9ca57118b887abe5f132265651737889cfdf62271108acfeb32f53c8c08988c4c608c13bcbcde0ef2f22e25c379ac1b5025b88c4d0f3312b2926f3691705b8bc4c7d8c137a1ce21dc82915459251293)
(k 8 5 12 0x43d2109343c4c1e5de1df43878579e6266f0ca1bcda23473d04f2a712f408816091f48c9cc4cf226c3192137a2c484af37a24a0b0487877c7c75a1f493188b23e1ecb6538991326290d0e0679ba8485161dd0e7912648516891e879139b1df4909135f6724b0ef3c9dcdb17033a1e6621d4e7d82fe2f2b1ee48656485f72323e22e4333888389df2b0e74ad1f53c8c574a7d5422d26c18fccc21d1622d1221d338cc4e5e22cc12251f0486bb1345cec44ceb3d8a724ce22266f21ea743889a2ca7ba889cec538894662687aecbc898949bdf616d112223191990a1c3c902319ed4f23077a88acccdde5b40f36d90b65f61c487a66ef2426cbeca61f6a483390f90975dea106337a3e710fb779168949c5e8715)))
(br 96
(br 134
(k 8 5 11 0x17e2fe3f1311a53851e0aeb37c8c41a0e41cee0839ccee0a4ad7e43d1511141cce5e19c338839cc14bf10644438a0e672f3784a8af82bac8897f133dc5c9593344e2e44c7b41e4644c7f0de419b47b8952fe265b8883dbac8311f20f173092f37c8c838a4c3e5e2772f1b507333ba1c2da72136fb2fc8317e7b24818c8ba29251a20c6f20a4692a22924da22c41e2efb0bf9288ac94de9b0537da0c22d0e41c95229dcf21e447d0711f83a562e41d0f4b2af132767d9078bcbc8992f3790e51d4918551e971f8bce4e293)
(br 78
(k 7 5 11 0xbf1ee778bf55c4990f43149a0cbe570f08725f0f45c1c22cc31925214f2312b498a7919a6c30514e7d8fb09395b9c7d93ba1db61e47c6b127131028799c541533b27f1f8992310620c775fcec1850287ab9132fc1dc5540a1dd61d61b4e220c7e6b1361bd0640ceebf08ca0ee71dd0287c883d934134c277103bc88fa7723b09b4418772392f91bae0b25)
(br 70
(k 8 5 12 0x4a447c4ae1e83ceedb412c210f97c4d162f32b8b845d272b13689c8df61fe6714137d5ce7113a491321d0625f17116878fd7667151238f9059588725e9d895439866640c8293377a076321d173512bc6837c8c89cccf715d209143fc725b3687b414f70c6951ce6b0de88a6cc240c81c152f0d6ff036c4d162bcff298531acc27b0af82833c7cff3691f1164de0cf2930759ae5e2071f0ee47e065b829032466320dee6fb18e112b1722a4bc958bd3c44dc25262e15f139c849c4edb2b0e74b9130ae9549c1ce208b4d9e4379c44aa22739850f25)
(k 7 5 11 0x1ec3d9c48991307b8fcbec68b0ff81a2e0c618d7f17b18832da6c41e3e97919899173843fe2e71276a19174eef645c579cc0c25f5721a3f135fa4c49897bae2e52c30c8e0e1169389a1c5f8930ff4d97f038c85ca1c43c9443a2e0f351163b8a5ca6f209fa3f258ba6c932d883c8c8fc4d0f05))))
(k 8 5 15 0x4ad13112f71254988b2731717f258994f24a9cc5e06dd22e4bd3f9189297e2fe2e8111648c9f9fe2e8989c3431c5c93a77499132fcc22847722687142408c2226a1578953c82849a631135794e0a8d28a52e470d08fa4c61339214e44094c29a349090e613c8449dd5edd081c96429d8b8d91b3050a146ca490d0c4b92173c0c98850c5cae8932bd1b3b928a2a971722eaf6ec4d1625439ccf3b15d4686786a1c739035f8953a8235fe97318bf438638ae99e66ff266e71ba12f330db1311f368ee319e431afe7631d2f206bf94a4ca7251423f8af09d7f92a2757e15f45595bb294983398c4a67e9343bec8f83ecb63ed7f6d49844e967b0c68715e63a4d1a15da5a4d3a2544a863579ec47cc6872961e57e485f61532113b8fb1e4a2cb4b2fc19606fba2a4dba10f3324624b5d2bc299fe96515f69386c5ce307))))
(br 112
(br 86
(br 73
(k 8 5 12 0x43c45c4c89871879f72b227330ff99913465f75712b8b91743a422133f10e2042aafcf71722f2b0818ba3e264247da1291c4e7a247091de2926d89c5e0b3911f1028f8988bbec849164862f135f88fc0cef1f6a0a12506763ee47139e8c108987a2c91c249fa724ac4d86f26cc61e3be431782d0c4cc5f96c873a81fc5b2cc4c6c85f98cb67503ee7ebf2d9050fb9f96cba6d508fb0da6c83dd2e5684afd212564383dc5c8f8ea50475a1d1d1617e8b11647c7b19974db133887f0fe8d10e99b9c8b87b8fafc47cda23c7f469ce51c7f39cb627a7f47d7e5302d97e6db288710f1948c4fe32ffabbed0325)
(k 8 5 11 0x466672f53426323ba93348eba39c1cce2d935c344ce329194e3fd0d77cf43fa1e3987a14398c5e060ff1729e47050fe43447a2496396464c49fcf5fe424a745c609fc45b64f7131ce39e0a918a15362620b5350c82c8c9192e1fd4313ab839cd6c199c94426464ac99c361e1fea70815398c1fdca27502494b713125a188153887a2e6f0b6a728c8c21b1789846c95ff338f9430fea71194f50d3790d5386b92c8c49445a9cc73373848d2f1312e28f131bcfb116a797c344788f86a25b287))
(k 8 5 12 0x4fcdb3d7f85b3748c85d9eb1c9f83fd7f4d729b626a10730de53bbe8624c1bd4241bde46037cac5336a86268d0818fb9184be1f174d88123c7123e9288f95c1526af468389dc3ee3245e0a1de1a6d1172268b8a9032732339e0b0f03b93d349bc4f62ae7978ff037c567ae735ccc08397cd61e3fc408da87c8c22ccb1325e4be1a9ecce3e0ee5b22b1927a14f154f633330d61ac87a66775c88153cadce8723e95884c8c424b6abc7c898775ccae0a0a26d0ee8b43a4d3ac1))
(br 70
(k 8 5 12 0x22e5794f5914eb915f2308b1ae7b0328a4a8af2757240c3fa551622f231730392845a5413d169d0930f649d162e22f2340e4aaf38c1c3086345a2e1454f4828b135a29852a273170e6a6c960a1c446515999ac8310e2070f22e3590f33459a4498831066d37ae53a4ac83a063ae472520a20d2610652e572514595c552b1757b041438290f1710291a9c3f90f330714ccd6530a78f89322eef0ab9e4c6a79587103ccf62aa79193d2f21e4ef9ec566641ac8869c50511f75a672512f8683cc3e0a4f66620481d5d33929bc4392310e45d0f21eff21e92c8c8279318379e502a710549887c160652d3d99a2e62ad)
(br 139
(k 8 5 16 0x12b17f0d28448e4a1fe9a5793a28481abc4e57e549b448cfe52d2357c349d38c1c2bd062566f2a68a276b290825e9c9a6c62972bb6a8422cd21dc8340a760a2a50e43495abc77aa42ea2d2a1132f12132ccc3b92a77a0b2b5c840a1c21a2c1bd164a841e56555fa84485d69585cd8c40bae5eaf05577841cee5545a74e2256890da1c51140d16a10ef204ee1df435ca74f6fd1524ac2e60a5d0b995aa69a2569508740aa42fc532a92582a85fa4cc4569221e4a6920a92a1e4951937ae53ac12861fe0e22a1ee972b5f9230de5f923bf9c499a0aefac90f3ac50d2f37a1c0fea19be06bf23e47d4244c1662ad)
(k 8 5 13 0x17e304a1afc5d318470f25d3a90747e0aa12625b57e11f40cc60aad18213a3bc9090e7154bf4a390f4eb0497a1a0ff1fa5898d0e1ead95821d3ac112f50d0ead91820a2b914dac10ba1c582fd17e8297210e829a5829d038a1eda246a198ab64a364551de94aa494a749593a871fa2e6568c92b22b5d9e843e9a389e54210622b2f3ba1d3ac12b24c498c950ead999bc908ad0fd484eb117789d2bc3c838c857f63838b594d5387856bbe4a2333f28a16d56b65459fc960630441ca2cbcbb4d2422332f60907484a98d2957eca49784acf58247c97a7aef2529521dfaa90c143a744bd2543ab6668b)))))))
(br 117
(br 91
(br 69
(br 137
(k 8 5 11 0x21c56a2ec914e2252aab0ef6490232481a4a4c10aa6c8447c962e262fd4960b03252154ab8aa0a23e4aa6b9c3494a5f93710282c3c3ca3cbf8186313a52c15cec11319e86d235561568908598c355a5284f6437715a131a0aae7a85a188d2b45fc14468854e842cc55b3d9788f13f47afc2fc20aace22948ba3cf2ad92b644291e0d263454424f2348bd2a2948f8c937263054344260b2f0f23786f8286f55bf512102389048f14a7910538a355aaf)
(br 129
(k 7 5 9 0xbf0a54ec8493881516433d0954a61e0e6cf26f5d19f339088d26e2053b4d8bcc45393727642275274dd7f1915a4de120decf0d9a98a751454d5b37adc5e421cf3f13d2df4dada87270ad8bcde0a2b4408690e6cf07167c9d371ca757f25)
(k 8 5 14 0x2ac6f0b97e95b2121a95578ad6cc5c57a6a2149a4bd4a4352b0f2528692939d2f3661e7312584921242486334d1539e9539088cd4d05a6cde1e0af9ccc45869a0ab4dec36392c14b98fda98a9c944664a2e5fb372c86d112ad274495b2c924a1e55e4e976c22b4fd15a2b51940d344e9750b218b88ba55052a70f0ba4ab3c10b0f3cb064e22a8b89ecc61f5b21e3ed5e15efb3d86ca74cb53112495b213a4555ad99b941282e70e2d91731987d8e5e930a3c9c55a832f4e90f399272128ccbd0a505812944f66b316cd0c9284ab3e4e0b990bf62e45c93cf455a832fa4894c65ce46493cf48ba3249e7a45d0da0d24e760937435b333)))
(br 87
(br 137
(k 7 5 11 0x97bece74e894c5c4f64b3f3f89788d91c5c4962e0af3d97bef0614256c941fd1a7e95b17a3a04568612c51e6311e1ed1223c89adaac2b456a34b20b28d21a5c86b3ca24558b13194e2e4949cc8c949de9b856c962e2b51797a045592f44a55f615b251253c87f1e48243433a352f44a54254f2428855698e1293)
(k 8 5 13 0xab10d3790a9b0de1366f86a544352a2330d4dc3c778712544f51940cbc94bbdf60fd9bc843c90a630b21ed124dd390ad90c94a2cbdf68111a408fd4488143497a262a958ba4c3ca1226efb40890cdd091fb170fb8b87954e6e4dcadc5c9f254d931242fb23239e4b3f1217d93d928c7373dc0c4652623482a4e1a4c498a12ad4f67215a2b6ae55e8f0927afb9784f48acbece2122748d829869e9b15a55d3a45c45d0222a812891725467670c2634d9ac9ea0a28505319fc2053a31d1c214c626e97bed020633ca2a9b4aa4e4b23))
(br 78
(br 139
(k 8 5 10 0xa0a321fe934b0948893fd1d42495b3130ad9891312a52cddfa23c7715b3f2272913fb2b3e4b030a78988744d15113a6c3666ab13fa487e90c9514ea6a5e8522aa1998294f2fd01ecba4347c96069b2421ec9b90c9b98a2a2972706589ccc40cc61a97832cdc2e64313032c4e670d059409731912189a3222749227338694dfa1648f262ad464779365c89b232692dbec3483c91536d84864fc56d04b24bc479b5361727f0b6478b93fcfd2fa594e4a93)
(br 129
(k 7 5 10 0xb98c90994cf535242484539cd9e212c194929073b5cc43dc260a09b7dc846797f199ad0c90867c868e4665214a7944d3d99bf48987f1cc349e54e2536d4d5f74d08f3c87f2468f828479759e4843ba3d7e0ef092b416ca60a677478939759e394981e6468f2a6bf4d8349e49fa04528b99ec148c96f4666e26c0fe6d3c94e7f2912a93b3cf725)
(br 137
(k 7 5 10 0xa714e81266ab14e479ec2fc8f92b640f65f5392a8510e1ceb927f234787f84828ea143c950256d560431ceaf3d0de21b4d3f4ff5f23247a133f3d8ec242a127ad94385d27a23e4ad93688accc56a9d0210a10aad539cd5611256d1c2b64ad9262568ab2252a853d82890b092e47da0484a3d26ef)
(k 8 5 12 0x14da190da9c9429a81868950ad92c16863b055c650d9986f2664be2a86aac1734da1c164a772121de4e1dc3baae662132f24e4265e7712127b0999a5eef49bec2a6a7438cf3b853cfd3625290a9d2f131538798cd0ce625290d3497a4e6912ab925f0949c3c095a5a1e1a82855cc51913d55cd43f92a43cee21dde1deaf152626ca1305a1919172878ab4ce13351cf152af0597853ccc4cca64cd574b136129a7d94a7d5e9651c56956a3d5e5f0925e53ce7095a7a5f573b8a7cf4a577c542d9ce5cc641fe9e285de51d654242e67e6ca9d57b3c164b23))))
(br 96
(br 73
(k 7 5 10 0x2973d9fc4c46c1436a0693a6c97895235364144151b2310f29c4d43091373192716da6ca61e4652526e9b6791926c2c69a508a1abcf65efb10a3f47ecf52a0579e9030f2324656f9e8fb6786987c0c92887b3d3648d45226439a49ba53099e94d28450c8e333f36a9c49458a9cda0673dc94ee11e33c2a9e6930d19e47c95360813d86d53d1442ae63317)
(k 8 5 11 0x84cf433df7031022267388992984906073d4aa9c438fd8b923869ce24a37a3492a728f81a948ba4e2473910e14e9e5f846c8c29d3d7325a392f414233033783491a6d29d2c46c265223481c6482c8c4267e39cfe53c4e7aa10d242487089ccd0e5d0fe424ee8d509cc7e863379250c66f4a8a098c3ec9fa9e7b2327a29e1a79428529339bc648b891c24d2246849a4369ee932550814f5387ca44cd029b881539330bafd52c64414c248d4e48c919e51e5fc96069b))
(k 6 5 9 0x2da4e1a05b38a4ca1a6c5c208872190d408e6a70879f8f224c45c49cfcda815083cab54b251565089b46821e730f677a69134967aa13787b2b42b64228435a36266708d409e54e85)))))
(br 86
(br 73
(br 151
(k 8 5 13 0x4f4fb19309115849f64d0da13140a748faa5921929d73c943686d4391312589d0489c55163ec44cfb631f667067899050429c482226c713a08ef8aa2c4c626928649df3d4963e414b1a4c252e1cc779154148a944a111619c9b98a06f2874eaac409139e9154144291b134581c4c71392895d4c428ada2a8b2ea362e2243898d4a3f42cd347ec5c4290f45d093a8fb1f5021650f424959f717459ac8b9152130f45c1592af)
(k 8 5 15 0x10516c415ceaf21a43d4e415cf4d14d3e90f15355c4ca79894784811aaf8b80f62ea355f1773953365571311e40842c5c977388952a1c36863848a3c252eb1869090e2a728228e95a466d84a5c1ec28ec93898c7aaf82ce454d565551510a49d5713a08899d50520a7b1de8faad164148291f52d1d4e1cea705f19d0eab090b26a6af8bbf4424620fb71919318b9151159ec8c29b572478389d1c47c5cd614b3ec8d4782884a1c4ec148aa3f174d8319d48d10560a8447d5e715287f20a9d0871ed162141f4da8f13989c7d82a709cc5c1f539ab98c8ba06260868b1368182abdce27e8b23e971174ec1414c89d5d3a44cd97786725c3bd5e3e47a1d5725))
(br 85
(br 145
(k 7 5 13 0x3c847cee799894c3ca9c2128d21c1392fc251ab18f8fb0ea49667095093d1dc44a84da136554290d1de50cfa2731f53cf44be9621c7daba6621a236131f25f33a7c94f2c70533c915495b24948a90992cbe6644c504c7899f41c54e1dcfa7916d46a1a1e64b098fa5c829319287da5e929ce2629d0520b2f0ee40873c1c967e0fb3d14f0520b2f1de42447cef572dc94f29d)
(k 8 5 11 0x2ca34849d41b50e42818d0b094bac48a88b08b89c35b27121a23e8d4588f94c434fda0886c7d1a8b2089ed0c8accc8acbe12790734cd3a08b97c4c0fb4d2c81f4ae773ca750a4c41266313227150574be2644e2f256c8595164ec84cbe864f4496873b3181f5133d1164f6732f89a5c8aa129292599822e5e8ba26269d8fb2444c4953343a843e91f21a89299dcf224b1f18e3654e44c2f077299f4a78f9e52e20a6d20a31e268909fc7e261418f93e6611b133d91531c3be771fa18d9113779b43be4263979e516a511914e8ad0e4e8b84fd4e85899132272545666043a167a92c4c1f4a733852a1d1715052c97392732589c5e3e45c8bbbc4bce65fc7c4cc42a9ce71326625f137388aa4b4122a44e4abf8f9f45397e14f4387a2e0a743a162614efd22f258fcc53a81))
(br 115
(k 7 5 10 0x11f928a3c9626c111e40c91c5c7d4684693a7d40abc0593ca3502a70c91b48192857c5d1927a48e0648cc7370d60ba7752831c5d9213aaf40c94fa20b0f08ca4a7f1ed030328692c8d4e9b10f899177e9138a93340c8a89d5fc4e4a10f9590f4d98c137258c9250f60b031159792f51e4a15d0a0973913751e727b53c4d1a24b0303cc343d90f2553c4d4a8b)
(br 82
(k 8 5 11 0x11b2f25f1f2425784d998fb11e47e5f3789b1c458979b5424bcf240c3bd25829b0c61538ba0b491b214e3f259783eca7a1c550d1023651f3c8d7259188f9330ef53bf94ca1cec3b9156c91512f258f9154e429905454baef63cbd16871f60bf8abec1dc532262b1fa184868ea708753c344b86ca9cf31518e47c47cc6af8981eabe0a11f4d8c75794c40a0aa73cc964623efd12591c143e91622d1221c579f6471523e47d2e1928b22a92c7d5f13979032071f22623e0622db2a724a11efd11b2581b1c8a9510810a67946c964620b2510d4951b132dabe2e7b)
(k 7 5 10 0x23c47a6c3edb208ac7ca74321e24b13113acc55b32f4588fccc8fc5c8f87da488b9f4d910945ca71f92c8d368720a2fc8fa5c6c9cc23e976c88f4143e9f68157c4e5e4dc8aa066c8298fc948a87d829059c93d4bc23c479d7071309d3e884a768f0592abe467b10929c47cc123ec784cbc47e460a72360a6d0e29c9190d8fa6c1e64647b1c2a94e52436ce442842cf63f2f84a5cf6b1)))))
(br 96
(br 73
(br 103
(k 8 5 13 0x1394bc040cf54f391f627a9cd4e1357057cd4fa7d82beae8d84cbe1e4e62f2b26e2be5e54c54d424ec160614e692e4469045948e9ca562f252da4d92f4390f9a89b21c97ca5fa12b4e9333cc0c9b897aa50f099ec7c2aeaf2294e4ec4a97254d4753d5c2e5162e54f2710e849575cc7e7a1818babc2af2b8788b29e4eb982c34579521b47d538830da3ea9c54d2cf24941acda3ea9d0e494458faaf09d3b8fbae8a935ae65f19)
(br 88
(k 7 5 10 0x1f5330fb1f43d090a72128d95c1447d4553853c65f64ac4ae5e13b2aa055efb10f9a947a6a9cfa15f5747c8298ea48c78fcbe133d0478953d9bc18c959da362e18e14f1f1c9b453a92791f621c414da7953d5d4a0aec7d1b1727227a6d43d5e130d)
(k 8 5 13 0x1c58e7b1d48791792892c5dfa13623ca7b3c5e1a9509d08fa5bf62e878a7045ca6792466f63d2e1a8721e2355e48c99bf6331314111793ce61a18c8b2731722e458daa79592327693a465356c9f923095abd1d5f2b13f91a6e4b0524a7e89ad744966efd8c844eba9a9251f41f6ba5d7ec658e12595c647e887aec5c11b258bc7d372f018c7b0c7413e84294d17139e93d44c4f61f05018c81ab881979f42050a8d89c944169a7ec5e564a444e532512b97c5e322521b69a7ecac4cdfa2be271923e2725321c82913534a2226879d68a4136840a1c43a9a5111f39916753ecf54ee7)))
(br 103
(k 8 5 13 0x3ec40d1e26b0f39c43e871f13523f2540c0d16a910fa1919232633da844d4e71ec8794d162344960a7b8190511f464bb3d25506af119a18b12328799823f3d459d43690d28681c15167b10d8fa1c99886ccce62c487116654192e8e10a27a414ac0c508b121cda8304f939338f89d25606733790d1193ea3c45895258b1254fa75143879438fa1c93a3e2149d1624a9be067b9a88c9ac87085a99e447c58c643c9a43588f589f6067b23e10f1f9e89d8c9cc3e93a8340a9c4096242441c65050f60f72534909a49bd421bc4d65f0f21e5e42564b6b4be2e0f717b9a0d5e07d84cf42be7a8d1424a9ec21dfb591fa21f4311733b59bc2bc5b14e869cc435255f94ed645ca0c34f68114387cd63e9b)
(br 88
(k 7 5 10 0x4351722f03294848e74790ebf123379177387d21a3e9068d3dabc1f43aa151e14c86a150e0b6849f442a0a2150f0d1059ccf4f621c47e1aa69ee2e1b44d430a04fa8f08fa27439e87d479cdcea713337a2e4347d93746d3423e572308bd369241a472f57840cfa4e66b2910d29a1c41c5c9ecbe3e9b)
(k 8 5 13 0x1fc3fa2c89906950ee8c94e25f332bb294153640c4168253a0c8292341925416069b1134788f97913418adcbd136390526f2f4d98e2e21a9523e28e8cc955f1314f2b87f3789da368e4943c92a24b03368bd4f0513b8289b4a91f2be262349b10295041abe770523e4655f139284960b5d15e44cc70d9cc5c2fc40a2f493b89b51d4245d132268d11345bf55e4d42c75d8ca26fd8fcbcf64948fc4c53e4a51e570508bd3e4a23c531fa44e8e7b95a32af03ec96262268c935939f482a061f6272541afdce2fc23e2e0c641c5d0f9798e5fd248993611713031ccd369dc5dfaa12324d53a7e91744e665fb9c436668991321a4364a835f8fd44d4e2668bcbd234dc7d0ea5))))
(br 126
(br 85
(br 143
(k 8 5 12 0x25c9d12a0a53ba54529f52eb911610e5b498af3a88b106af52a845392552925579172943b9cd3a143929dd2e791424cd06538a112e1cd3a7908aa76662762e953b88b08b9da84959ea0424e7e2766645c879d92f1cd0d09e4ea5f173b85cc4c8a88aa2e5f3314a89812e7313b5a5f174491514a98a53255f9c42245cc668622444ae6265393b4349ec4e4a1d5138b9ec86820e32674566626c8a89713c9e92e54c55173397829cfc1e6965565f151027b2722b2819fa9e2e85)
(k 8 5 11 0x3bc8ca2ca4a77430854d867436b75324a50c524f2ef8ad044da86a70851de1a4bc90c650d458cf21b5321a954eccc4a53a2b75302055ee7a9a6e4a24d33266871de2053613a939388f52e6695869331067b08599a9e331727a11622e6f1c5029d998638c75069228450b1e332f097a4ec7a49c43ca3d2624c22d12712722548912a38a4e5e6f5793f1de9fa9c4c5df4113f92d4ca99339f939a4cbc4092f2673f3988f11f17b2c64a487b8b88b1de5967b410f717b5a250b13))
(br 82
(k 8 5 11 0x11f1258f892c7d8ebf06f22c92d4e26af0bf8f89750a7687054a0d7e4945fa7719818a74cc434ea2a53b43a0e3ee72061e48b0ce40c93a32793da054e2845c88cae5431311e16d3703639130899b94f3b93711713a99ec478f61ee0623f2f04ec863e7b3ba0d5f1703888f2dc5c9288f94d2f8b9e4829050ba7d9287f05d8f829974fe6511e4665e6f8bae58e27f1f173370790f27132d1c0ca79a3a5d4e464a388b819250f7474be3e20c19d122b245389e4a8912958b92c466062566f24b2f898414f2e712a3887b3592b4bca66f8bd4d5e93)
(br 100
(k 7 5 9 0x97a4c929ec3d9748fa0608b35c9438c7d2623e25ee78aa2c8f5f8cf0638fa1c23f258bd848ba3d36a901ee77258188b24c3dc0e3e26c4dc0c4960a0df1f97a0c9090595a722e47923f211030544a4e2e2248b27a958b2a152b9288b4ac22e7b4197a4c9c8166a69344c5e26af)
(k 8 5 14 0x2051f17043c7ca64792ea714e29e6e4a547909054bc299543389ccae5f5325e4bea2b98babc4a91622d1f12b039291708f3b9741f4a23ba552606726c7c4f4ea27a7b40c0c82ae41034a9a4f2438819ec9b0a19a4f67921d029d53837a3ea714e43a744388153cfc3ea2e21c53a063e9b0a7818206814bc84818758fafca639c2052f1f9782594c4385b0e629b9d029b428219e453a7b0347a2c5663e1f8496068fc84a645e5e06b3c847e7f3d53d5c1171547e7a204b99094c45a2f2f4288ca4b031199792b17206a09035390d14f198b9e4243179b903243172dcfd1e935492f26c33a542064a466e68320a205368692f8ca4c4a89d13a8112a75b189722e45ec72112f8b9e492917978ce9549c7c4650629c8f847e7a8553a4ca62773d14e93339190de4f64a90d3c53a431f3dc0d5ecf))))
(k 8 5 13 0xb08694ea9c1fe464a881cd48326d02af14e25e1f67ab922e456465161a15c2f48c91a9e7a9521a1f67a2147d1151a8157a4c364bf5489cc5c4e92f1733d8ac8c3e93a45c205cf3d46c4d5ec923240d5e4384153b2717e12657c643dafcbb139785c8bf3ba7449882c4d02af2268691382a2dce234a726c4e846d2d5e52e33130ee1bdb28c937038b933136a922e1f489b1cc61dc1ed428d94abc5493620a2bcd277136a9358a943a7646a5206175721428b0d72b093cd5093dc0d4e2061ec37a4cee2067b0e6934aae443a9d3a103272774312b25695938b2d2f069305d9e86f5f89e9bc8bd2d270354b3c1b69a25f338a81dd2b3386a2e4e457c644fcaebf8993d26c8690c27f33869659e9e44cecb090f24254e971364644692b15077c54fb3d49abe46ab)))))
(br 125
(br 91
(br 87
(br 73
(k 8 5 14 0x45c9492109546d162e87d4c89894d4e7a22721228cf4592148c9ea8a2a683909ee073713d27a9fb589f26a9e95b0328b2345eb72706b5881fd3f274de264649ec9dc213d89c9c44d3f379489bc4c4866ee127a526821ec8b9bca6a612b291ba454bb2125245cdd9e4e44ad051524f0f0839c5154ad144192a428532553a4545b568894a4589024e6e65b129a6a0cbb218bd2c2b52744ed648490cdea654ddf570899a502445290d73d45a42224458cf3da2849e53212b656d1345c3e8229284d2c8ba4e51653213d8691445f0abbda7b53abcbc485239e93d2d94b2324d08570a744962e9787b13a5b14a6c834093d20f0d1a421b4b8b8dc2da3449d4b86887c360e424cf9e9152a2543743769b298785169b2912b2512a7f8bd2d2719f3727a44e829095126f3da2cbd1679)
(k 8 5 12 0x1dc4e9ac3b8d75912a1394ec86535b15b22e7bb1c4c4e4b64444962e45e92889aec627b2104aca64e13b2112990dbe6e5781a6c4a927ac84a8fe2b643258b856a04ab24f592b6535ba8c85d22256d6e4249d0d4641e54a86ab4ff1789a2c9b9258b9579189cc5e2645caba4f511422852a4e4f24d53944d6c8ba2692ca5ba45481ca44e5622c6535d1154a9372c652cf468aa9425d1174688d3f89f42ac40fc37653638b8dd1fd42792f222e9fc287f8cc4e9a21a950776e889c3e1a89087c344fb75126b1213daaecf978a7c8d2f058c3d1a25e53497d261f531424ac0ccf291161164fa24d64dd4d3fc4c19d372af2f678a13f9e67a83))
(br 78
(k 8 5 12 0x11345c1ac38a06927722a13dba54ca99de669b1193c9212da814e6520d27921a2db4994d4cee1732116da696d49eca456934b8b9174cdde1c327252386436d0aa9ebbcb69322e51d491258ba12bfa58bf0811a57f1712a9f2d837643130caa494929ca4938794a6967710d93921436da2a76d22b4ba4c5e1e25428e4b3cb74328774a913a4a7e667f084d2ca9cde524dd433762625494c251399865157179390f01763284cbe8733156504496128ccbe661c31917e97c3e52931561aca1a2519878879ac424e2bf49c4e928b12a4f4ca38494894db67a9ac3c27b21b6a2ecf3384fa541a502bf28e70865254d2792d84ac85332524866a16da9ca67b0f1264484f40afd364953d10a45e4b1309494b2d9a61ebf1020aa819e8e14962652c851703)
(br 96
(k 8 5 13 0x31ccc3b84ce5e634291a671115295329d114d9290bb4d4f5420baa122e9521aa6ac499cf4b6830a12e89792a9b868a5a6d1a5b5379e853653172da4c4695d14924c8d87d365222eb12fc67a0c5f8bf58a4c898bf17e9b40d34aba6626c8b8cea540a364a0f24a96c938799b92a43ea691a6c6796b48c91d1cb5a8f4d2da4c33d424f91948c67498952335348d365d1292d9234a47919d264a5368d9ec0c51cee247494f850ca4466a66b87852a8452942771374a6469f998525632908d8b923115a6c5d6225289d2d3f271133491a43c43e9a77589230da46bfd3f33499fc9e840b3e1e2153e4a48987953cbc20d4a09f8cc4d0a534e149c9c86a322167a4f50da08a194e4ab3e2b33a4831cbc3583fc352a67cce224cc4a97f2922644cbf40c944d99e49d474a8cf46cf6068b)
(k 5 5 8 0x27ca6a8f272862427156c3c1572725f0f4552a2ad1b490a752d5a0f33d4a8812557f03))))
(br 86
(br 73
(br 87
(k 8 5 12 0x252384a5ca64a4542962a71071708e140c957e13e56e07251df3715b5064a4962b7f1de43ea7579093f0ea4694b1bcf67f27e205373dc849e83f13e7d92b244de9645a96273b24e2b2d99f89fc5483a7f3d9088acfc39d5e27230a53d852c95b20890533664a7170a2c83939495c2815f84e9032527e4fe4b0790c5c3e8ea2b3392e9259093922e5650989d6cc193b6ca132521e0eb13ac845c4e133d649394954b2f)
(br 63
(k 8 5 10 0x3bc4b94a2962f251027b27e4cdfe394e3070971bd4b2e8811025d3d8394bb271279e89d3dc0ed7131ca42484c442cc9499bbcda4245505524b032494d0a2148160ac448e721ed6b88891cad178a852a1c9a2a43e8b6b121e4a9b0de52cb6cfe264a43054b153890320621e9625d633f20645c9e4a25255c7b89cfc44cea70c9e8e081b2b850d0f6294e31507b708e15b6c2818a19612c67e5314a7b93c962ebf)
(br 69
(k 8 5 12 0x10e52cbc51c8bc96724bd0eef0de3bd1221b0f0ea42cfdb20a0cbdb33f0d964a2e2270d16589cf6a64e452c36770f43aacb6a2243672266e11d64a4543ac94819159fc5e4213a72c5c26f034fe764fc72c5e43133d9474860e24288a7e632765e9f1023ba2a18c9393b87b84948f63245da1c54e20da9f21b39444a390f4550f430979f917939ec9e8f6435b2938c987cbe2622e2849d908086e12edb4175c2a16c93b11364adb53b4cfc8b91764c0c8b992a3c9e4abf)
(br 75
(k 8 5 12 0x630c192a94608ff18dc26b0494690ab11fe86836a1c4fc6386905b20539fbbc99c4d124cc37bbc18ce68d05590a14426663bd126d58aac9090d0f73725e1b563259183d96e264bc8a9070f747486ca175b2731ca3668e28f65435099c9218396e4e4fc5364ab127a4fe77134860613989c352524b0721a1753b2f99a7c90929485c22962a27e4fe8e5b14728f3d9c8e11c2e5a1d942da5e51c709ce7e7b8992f50c21883db563532762c6a7691629789d2129f0b1a19ce8f270b19dc0e4abf)
(k 8 5 11 0x29d15a1bbc83a7c2a5de10d609b27b4f81dc9644c7e6d2757f47129608c91f5291dea0aad3b2f14a18ce11493d13d7f9ad4e3847f90e9d5581f53abf090cee229c89d29f065b4a524258b9687172d85921b512261c60e2adfe212c997a74a939c3c22f13214a907b2aa74734f8814e5171cc408734fa757e0a9214aa1ece69f24ab10fa3993abf728bf1475397e5b3844090a5b5521ec429553a41c849b27b090ca6db2339a7e7b03)))))
(br 85
(br 153
(k 8 5 12 0x44ce113e91a5e44ce1879cc4092b3793e1ff3b87a7444e12ac88ad65b20f438c2438912558885291350a0438a245293f9285289b25366fe8736892ac427d627d22a2264391558945cb59428849bd2324aa52aa4867a55e4aff3cb1c5890d3c92f2268ad648aa4b2322a1c32538bfc3fe261c2ff92ced0a22a294f2a721a3867b1314b256c8b1109436268988a5c25f133250a44c8aa275922aa55090f21e9299d43027c96263261b2f6c92f071539071b32f92a1c9d89ea4ad997c4e228b)
(k 8 5 12 0x97d3440a842a8979e61a14eef89870c353ad921a70890c4c438a2408815090d6c9cd3b0f226205420df4314e29d13acc84226a140c3dca564a51258885fc5e2b4325e444b227b0d19252c96d31304f61b1397852c56870f6ca2c2c5fe494c60c6b18891516293c94379fe4e5b24f622364e713358369bd2310936c441ace6294f2d953a5c9392129c77cf49d8bf8bc96a6484a710222e2e22d4a45e521ce4f152529392753cf493c96864fc2364aff0de565173b27a2256d4ecde4554aa124e9e90d9c8550f2a592b644f64b118986d2a245686ef04f98ca19cd42284875b27e14a796c9091633f88a9e46c7))
(br 69
(k 8 5 12 0x1b2366271710f8b9250a7a3a1a716ca1c4fe4a44c89c3d7e10d87a2249487afc436b2a76ca1e5e15f130a789a1c29e7e4fe4a638bb243f9111339fc4d8e365030c640c63a85b3211412ca631bd8e1bc509755f138b8af44e5e25f3311257c4e1a21f4318e1212050ec731c5e2aa524a455259085f8529ae2f2581881d1c49499c4503a392c5550d9ca222d33f2d28140c3253b3392cee261b3150a58bc0c2525b9c9174454e495111278b85537abc1947a1cb2149eb23962ea13fc4cf64850d090c5e0651e67258385321ca149c4388743525889134f484e0d4224b111530d6ccce5e9f)
(k 8 5 12 0x1110433fa1ca50fe4bac40794bd0d62e51239c87b084a1d0ac9182b188a5f3d10e24e97588888876cd0c40840a1e86a58a934578c77f890abc4fb1cae45c9189f81e0c27e0640f071918e398af9191781934d64448899218e811b54a08143a949b43088cf67f2324645cf648491a120553ddbe76174fc0cfe27e4fe764265e872429392383a5e9f1538883b92131a5cc752bfe672502c67e731620c7099eaa73309f88843d0e2ad97f8c70b690c0e2e2bc790da4fe2a928c924ad9058d667f1124e9fc0e7a7b115ac852c55b34391852a5c8793f3861ad912364abe5ea7))))
(br 96
(br 73
(br 158
(k 8 5 12 0x8aa06424af35cfc9b909368733fc9c81a4e40d239f94ca2a6e49c94ae73f9186d0a6c0d2736a9e8e7b24e9f875579255f89fabc9d4ac1ca28212a13d9166d93845a9e672f0773c81d8f65b4a84fc4c254b7033685b12a8507f4a8c68d081d1e9a49cfe2d9b6b216c879b48d8492951c87cec2055e3d9114a43da5e9b2ecdc3f87f5f85b5783fafe8e2be5f4d3eac44f89f2564fc9ce62352e15499aae7928e3c9b48d2127d3f87d5382363212b5786cec409074ac8d5ee10f222e1224a553a91140c2fc3cd226e6b24a9506b399d4b692a257574be6e5d549370ea4dc459030f429ac435159b9067912bab90d28b0f97a555e1b42b2599b834cacb68529a25f19c19e4369113aa554ecf)
(br 134
(k 8 5 12 0x1c2a508170abca890f4d857b3c77ab87713f43d4a9b3392333c38a72236a32b2469fa1e48e67418384d82be827183b844d89f3d92b83c5e969544c4f842a7d2e095529c33b57883ccc8391941abc418814aa6cfe55c9ca943fc5c9cc1e1eb10589e52e5784b8ef470a58784555d5e959587f22cb08b1a8c5c29a6d398953f84a9fd4b4793afc17f450cfa29cd2e28acf45838ce54119e77ad94525422d3f3b14e58d3445aae22d2a3cb3e672f)
(k 8 5 14 0x11453a945892f83a273317e44c83a2ebf5289f4ed171cd63030899a53e45d135383c9542fe26e158d342af135384aa9c4592aaf6784b95f2f15f130ee18ce2bf20e1039d9c57e40e5212ebfa3db54a1472d8fe299142fe061ed5f5d17e4bce63f91757d35627d083a55134f94b12a6f0952da6d4a0ff999cd622554b1035b57a344cc16d72514f84ce0ecf4a8819a445ce2a55fa7453892a355e17e899b4a29074aa353e2934d2ba43e9ae122e15e8d70c9562e52264a49f5087910685588a712aaf0c64583fa6c772872913b8798edaa515e24e7fb684acb6af0ee2b9fc3fd1c3fc5e9ab13e8a50abd2e564d857a6eda95057a0d3f130e622e9557ac51a4cc1dc5d67a54528a529afd3b15)))
(br 77
(k 8 5 12 0x25425ea70b73306f818fe7b9183ea1b0f2463d9fe2e267250b7491338ac45feb120e45a962fd8e31e0625eff9993b8695d21e3fa0c408c652e66ff0773f8ff24e869fd2b238aa9431ca74188d28b290a7399373fc9cc79192929aa598e46c94838469ad8e06b4ac1e473d8187f12b0729a45cbe669f1192a485284509621625167b431628340c448a92f88888d0c9da232f40a2e7e088d8e4a1fcf7374bc3f894c5c40a765bb1a0d5e2c4a10952ea6e29e7b4316b9489da0488d0e5e83878792543ca22a711a2d91186ac666cf)
(k 8 5 11 0x12a5394727b2f4bac4163174be321dc8a8ee7b57a949795908570d34496064462a735893d2849d2060fb3d8893a655388d14c2562e20652979dd5ecf14749e261fc6d5892729a48e7b03328454bb7f4f4528ea14a6d18e1fe670d2d86d21ae1a6ac4a6119ac96c9ea1a9391357d144649ec2562c73d8a721a4364e0ba444cb0d0ba42a7666972be5e9f22e4349bd14979453d9612068698d4e44d8f175286b22212c4ecee9b192fc294bf22ea70a18c9fe267b1030eb3b549035fc1c2fd3d49c490ca5f8a1939b6262b33b4440d33b8693aa999cbd3e08daca549f83e9d6864f840cfc819ec204f343539452070757cf48889288187cf6061b41a67e7b50afc88888cfc92906af2489f10288a9cda10711878a74ec4fa851199cbd9e8b)))
(br 131
(br 66
(br 85
(k 8 5 12 0x43c978959279192721f414ad270d4a84b89743d345890f43c3572444204e295256876ed4424d41878f221e69282af3249d4a9621acdd18ea19430c67322d274d90d6c638c74fce61f49fd4d2691845c844e9210ce3ec3cd673242204e7430e72313a48435c3c91c9ce645a4d2a48431c54c9521a9a466b126876ecf4869192833b4e92f43c97a1e9d399532224bd21b99034145879374b127a6ec858e5440951fc461e2831155cdf5313aab911a0cec8494f3793f23242485254ebfd2f33)
(k 8 5 13 0x246c912a9f25ecf0879290329686ccc91a66dd4f84092b0f0c6496773367aa45784389dcccc6a94f80c70f4388198d3ea925e4ad0f1ba9ec8606af67a2c21d3a4446313d88a2c45884a7add95a430f14590a4a4d53a0b64ac95219ec0d9e22c4ec853e24a9514792909495ba4bd0f86aa57225d624944ec846e84be1e91b74f258840c343861a9d4ad44246dd4a84ab84f215792d35922050f4e86b24e72aaf4d0473583b4f91748d3f70b76435b0d640959a694b19355192799d903103552427967cf55e93))
(br 56
(br 85
(k 8 5 12 0x90a222864e730dd958939390d87a2c4857e2525fa4c5f92f2fd2617e93459b64e2cb6d095a55270d87a7421a6b888dd4841bb1197d4526970814a84686ec44fb3fad99e0be9512a73092d5d2a8d30654d2f86c3c459534a4e65cc929cd3a255bb214997b0f35714f949296ec8646af1162bdba22c94d0d7ec70dd4a89ccbc3fe7e3fecb2149826959a6a1a871ba2961a102733ba56224849dd54abc949d92add1263791197c35522858e07349c3494c943c90d1ff259dcbc3fd2e296ca50c853b33)
(k 8 5 14 0x2bc4a44ec0d5227321256a9254979cd5ecf24a678631b23651131888d0676a9998631299cc5c358a967afe069f067c853e4852e439291cc4ea2c459174ec84434f24a67688886ced1145925133a99339ac842566a9d8189492a9d25e9093b948a8d14b99ab7497c361ecf5483864a97054e4ae14b8adcd57913f70c94db4d12584a7416e6a4ea957e234cf19e8baa45293a4962ebf13b45ccfa88a9a6b6d28aaab744eafe522224451aaa94b86d150948e8248c92ab691b84a9a56cfaba5488973949395044459f5107395ca61e49c92d2c92b25b32f0b944929294fa09f96d3eab83868b0391d6c979539fca5ba0f295b3ca99539f8e51cc5cabc8c0cfb2d2e824d5c37729a4a647274ec855e93))
(k 8 5 13 0x5ca7cab02064ae145b644a9032420ed254aa4d3e12a8b55a740da53294ab049a84e6b1a988b0ff4314758942734a84f96311127475c92f1cc4fc8c4f9729393851dba12b475ca7e06970bf529620d6691121556290c4556c712f33ea624b1719e1299cc5e428b8188d11ab10e60fb2f938b1486060dea50d29d07d5c85b449743eac6969f0b93e93544a2c54e7a25f2713a4e4fa4dad84fd2c67c0c6ca8b5327a4ad9f5792a05260875b2c69b0b116281a98399729f93953aba4e46af)))
(br 61
(k 8 5 15 0x27a46ab6ab2562ac43a367aa711a22e7f5293f03135558bf02ea8642b9089a427d5ca7c90a26ab19e1372ec54aab1a6889aaca504329d56d929eb9091dd4b9a8ac61a22c255568117ea10cf2e8bf84ac67a29b3f28ea52122426eced729f25614258cf67e2c4e6cf81a5c5c845a1c4397e90a25562e492c84bf5283aa5c9e955090754b855a349784a0d62c72ae14c388baa52561271544d34fa0ee5549aa95135b6e8376aa9f8938acac0fa8367cdc4d95181846a1b3f55d273b1598684d9f446aae2b2327248d1563a43175884362e935f8930939b853b1e46b10934866e2433758d545592120d036782c54e499d4ab91cfe7a55ca6c847f0a122e4abf46422d2624c40e76815893f5592127e7f4fcf62636428a8d6cc342adb33d0b141855d6c2c52689cf45599e7340d5e5eaf)
(br 85
(k 8 5 13 0x21d0d09ecbd2a227531138691b2f27897a4d0ed926a48c5664689d461a0ea86d45656e8908cfa1cad13a6890a254f56458c247d9ea5c3267a4a91924664cf62629f230a944c959e8956e858a4d1b5724833d6c89cf4116b93ab7642af2c2438af455621729712e7d11a4552eb1a692f106a9043a2d2f4510e9592f0909784a342556254e7e20cef5492e7d9ec3c58827b76421bb2114fb1c8f061a48b954831cc46c4cd626c589cc3fc58cfe7b1353b1c1ace64188745a1a53443cf44390f3392109294e7e87a990f50ebe10e21d1b3d4365e8b6c8770da3593c4a8b1298dd436a2254b92c7024d21a458d621a28a54ce10e674983588d43964a73f035a349ece65e13dff131129c8b94f45cb76423898d2e4f4899a4226a9869816e95450d0e8b11a3fe26376424345091a734399d8f33)
(k 8 5 11 0x29a21b198ba9c2547d8babcc905cd0d621424b9dd5ecf03eac67e29c5499606454cf2a42bcfab1298af97a7c6c92f4355212a7f57818e6f0f07f2eabd9221a14f4387aa448506af67a6c9795e0638988710f0d29e672f4f8812e497abc4be1227f33ac8873e897cce1aa967a2c5382a855a6a7d626c89509b4388767c244f843c24329a59e5d17233c1959f3f45c355229c9e8dd2c4ff3f14d58c3c4861e484cf242b19f94c959218b8959f992670de2a59267d5c4fa1a376a233ca2c3cc99ecbd5e93)))))))
(br 129
(br 69
(br 91
(br 146
(k 8 5 13 0x29452b64a68c0d7d9e9d15e2759e2878706356cde2e4f1436c8a614ad91c84e95ad92782da6247a759f4b20e1b2ad8f90728636592ad0ad8fdacc611e9d235192964691f0e27f37ab62f13131a68a6cfcafc7e9611fa596ca613f8fda51a1729d1025ca367a1fa8111f90a7460a353629a38a129d56c144e992326620c29d11a64a6c5ccf60a951261a46c95aa5a585d47822e457ea549091926dfaa526257e264dd3d39686ad318a513724dfaaf3660a791821e427836a7eda3cb655a32445e627113623e9b2aa040e22f6c83f93c38a7e2e45cfd679a53abf)
(br 158
(k 7 5 10 0x1434249b93784c7ce723241e3f532a69b92989887a6f530709be27479092113190b3ca9a9e675b20a60849c4ccf838b9a191f2a6cf998854cc4a9ec4e68e13b43afc4e134b2662529583857d1c1952657e8617f0983ca44294e5785f933af9fcfd4ec9e261724a5fa9f262ad275330f2a78c8d915a538afabdfa29db36315a0fe792554e5b07eae60a1ec3f4d28396d2a44c955fa763f6b)
(k 8 5 12 0x7115e5281ce0ee14e89d9997441d9e20f334253a9506d6c8cf4253abf11a4255a19e8d4a80e73126e1e9d031a2f3140ab57ee50c95698248444d352623e895f8af12a29c9599a759e2544093757a9721112bf9484ea544eafc13e695fca42e69657c843d89d25652224b990c1c908ad5fc645784e9869613ebf948a5db437abe4214a2fd3b4b8ccdc99852c7c93abc9d9c837a2460ccd21ad84ed35334845293b39a5c4e2efd15d9a8a514a8d6c935052a24953d8bd3a2bc19d4a1825bb5ca5fa26e3668729898ad21f4d3f467826d020df0f44d134d8ba9622f4d1fab9b5a766305)))
(br 103
(br 126
(k 7 5 10 0x90b249292a9307d3588f82a7c23e9307942cf6d62544a9e60e494ad88937a4c82a76973dabc1e58223e9d3281074f9289d13a5398c141e6321e44ea5c4e8f25b8fcf6d6a727a1036d909332674b27b298f8930d28f08ab90f2a78c84f9026913d3589e9ad7e3912ea7928810791213599c40a3f063927aaa87725cf22433b0d69f23ebfa7994409213282563f3db5a9e62a9)
(k 8 5 13 0x6d72a044bae43a902a71292d9319a8a728b170ba50e762166b2140aa45f83dbde4a0a6a91b40a65554d3c99cac12f2554bdc3fa8a514fa50afe9a1475387b57c84bf6e836ae45154f92a56a7276959213dabc39943408a2a04fa14e5b0952ecad0aa99ec4423ebf50883538a714e53e4b1923e9e91f174d24f43ec9552bf14f052d93d13a2767a959985fd345fcd4276570513b99cf61ec10954e83599440a244d5251196e9e69624b2b908670ce2f99484b067a5d0fe05b1274bb692595976420ba717ba7d521427921492a523dca5c5d1a710793d87909546b9c7b9bce249089a6893bdce70a192d2ce27f43c2a4a125650c945089342cf4ba1ec3a926879e4b68a13da566f6ec855e081959b49eb04496724ad029d2421ba65a2a121a4ad9459d93d1ce96812972b92aa57f07))
(br 79
(br 131
(k 8 5 13 0xad0fe3a96b4bc4c2e4ea99c84469fa25d12204909c41fd1a2252f135691112f21384484e2f75c9f41fe124cc27a5d2dcac95c86e253d6d1a69a172732134b13d84cacea4853d94aa499899c84e22b5212427d2b61c54524e56bf929212634b2bea5c953389b9c4942f9f55a3743195f95c955213a7f4fc5ca5c4ba7e2945d28b2b92aa4579331fcca1c51a13a92dfc4a4e24ed7d2e7d89852eef250714689f8d9afc952e7d7b92907d3195a23e57255fcec988534cadd9984687b3fabca9a285496c9d4e5257e9330a157a674b2675b908a593c061b6c95b247c937ecfd7f17)
(br 71
(k 7 5 11 0x13989a3254b0489889cce322433d9589eb046c9f4eb11042cfd521f505a5bf41ac92a563ac457e0eb25274a99087d2329cb0457e66304eb112963064f25899252971382b9c4e8fd364fa4446c92198c949fbf552232c10ad3584ed75ef25183115fcec8298214d99c4c53b7622274bf14e4e97f19173a5c4dfa2fc2b54f210e5a59fb290276caafa969e4455a828814444f2fa10e535b5fb664b17)
(k 8 5 12 0x848999339cc4d82126757e892c4dcf4b1138b9179284ec9444e66c11264854b358aefd2260ae3048bab4d62d92db47211789a7aad09ec4e66c126245e2660889b04d6fd32cec5494e16dee1ef3310989c448494789853cae233d22612e7d7b8a513b2bb78899ac6c9d5ce3662f255688fc9456afc92a52205c22e4eb3d21239c9ec9e265f9b49f9099392715f73cf48f9532589ccd8229c5cb04af85d0fa7595c441ccea9d91f0af304ba578bc4c499292731f8bafdfb6b2264669a27aa6cad3b8889dcddfa12e39e4aad0a11cf2536b048f97415a5d0de6d6095d7e91373893a6f259dc1526414d920b210d964c9492a42369b213c4bc84d93ac44a79cea59139d895ad747278892ebf4fa184532235b14b0b35b5697412790ab64a27f5b4ee221fb731823f55b3b9bc4c4e9822e53b7ec162e7b)))
(br 115
(k 8 5 12 0x486768bbf47eb2445cfe1fcde9e88f82ab49ba2e23c47cf61e2576b23d824f52114589c5e22252ad1127b45ca50e21c50f498793fa360e41d4b11b292233d27a14b469c60e37484468a52362e2b4529f65620a8bce49e974f67f929052bb213249e9218395b3da56937eabc1fd0f11a226ad70cf4295820b29356c16d612582cd51e15f4f2324164b3f056c164a4a6275b0fe4dc90c142c8e1429e55f2b3da9c54925568c10e23a8b245e96ad2563f49f93f94cad4252c8bcfc9f91398994556732b56c1d26bf)
(k 8 5 12 0x44c52d5f4510f56c144790560847aa432b04de20d070a90fea16ea3c4e5fa20490bf6da6f1454687715a89079908c17ea84de7b578285ba8f15ad920a415fac1139829fa2b66e7b53a944d8a71365faa492abdfa15e5fce457c8498c149c853c845f548a76cc955a15abf15a6737b243d93d0a560c14958f882c3e2e064c168efd52c8bc3c538c170dfc52838902ad3f925215119085d1e437a244de262434782b25fa7b12ba392111a6f8b87f0defd0f32126a95837a24f64952c1d5e06f9289cc7c4e5fa658bab57e93)))))
(br 77
(br 91
(br 78
(k 7 5 10 0x2630f10f536b68fc148c91f9c88f9866efd098945fa3867a2a69ebf64219c5b1bd2b331059893d4163e49d3599c24408819087e92398c1436aa691cf4f23f5350b71f4aa9c4799214d0208f1727847c844088f47e427b11e366464f828a528684a423f06c94ca73694457e1214d4b053c8c91bc3387b37d7c309264ce465b4a80a626944da4852a7911f12779398ff2da057f25)
(k 8 5 14 0x7ea4a539e487a0a2931f23e14b1930cddfa12a20a7ea96bb1f5389ea0a8d153253058f9b61208d9ecdd4d27a295faa69e43f66e959984092a24c20c7e0a8d0a6ac4ff46ccc56d1f27a7b378a4a667929abf4084f84096e7e6314b1713d319e44dc8bd6cc6bfae83dc7c498930be3f2324626f17ad94349e3f7b829b45f853a9430cde2e2945291f37cdea6fd92b045151a4a91f828831bdfa26e8d84846ca4adcfc94a7b2314d5167a1bd5b210f247c94a2f5b37bf64aaf))
(br 146
(br 82
(k 8 5 13 0x1ce919ec7b9233cab41456cbdcf6485ce47c4ce766723ebf1530c63bab4f3212864784a83bd7642753d88f31bddfe970478f62fcfef74087f0ce535089317eff14e7fab49093748d4e7b3cb1c8b8909bdfe0fa0c7175fcfc3ebdd1ea90f73e9424b84ecfa67379232fc2797efd13e1ecbf8b84f918bec61ff5d11a3587931917338aac70d6508790f2a112650e355a45c7bbfc3ddfe8f0797f91a6722e7b95b829eeba6d0bf416bafd9b8bf297390a65f9529f029a34469e52611e630c75d3ec8c4ce764ec186ba7d12a8d1f8bf23247bdcc6ff28614e3e126bf14f056394b0935f9053bd744a97f497ec5cb6c10ba154d23088bbf4f709e41c15821fa414dac117e4c62ea9479171b44149e7eb04f69d)
(br 79
(k 7 5 11 0xaf246f70a9408a93fcea21416e46a913885288852047b9b32136ab4368554090a46b04739923dd5208128abc7b9022047b9b656a9192909f55a2149560c1c918735698e102c90833a815623213eac4568618ba855e14224c58a0ca19b9b43592afd609ec1026d27650ab58e1426d2148d608408732472b368733ddba530d248c69399bc1b4c6379f5528f)
(k 8 5 13 0x29cad10556a744789aa46513d94e0ce953cabc0f294a5d4e26e7957a3452e2e9191727f238889bc8c93081bc8939b924409fc444932a893126511e4fb214788f23e7b0fe1ca7f47b9c90837c855a0f6379dc2ea663aa051eff4b8631bc135262c25d379e48b8c67d5487d0fb3f0de09384a34549f51f232ba574ae9351aff17e1373dc7c8f9be460b73f7f83d84dcf7058fc8cae83dd34fb173fef66d0a7919377fccd82b1035c5c90bfd5212721123959fea942829c843f962e70fa5889d82a4c14e57c5cff908af8298c24e421e42ca053a5b53152d52274ff8f8796c8812627909390a3eaf13140a74a20cf2139d2e6f5692312156b641f5024149553a747383eac6468fabcf6c9)))
(br 126
(k 7 5 10 0x95d6c2a642ff12bad92123290cedfea515e2333f7f919486769f1315284e9532127612a6f9495d90a95fe30490a3c549833b4fccc3d88fca52a26ec9296420f240ca449a148c894cae427b73a9c5f89583856954a909583abc5f92ac14f8b693b4315a57ce50764840a842fea27f1375689bc854e791074dcd64fd1ea906b54894aa51e204f69d07741e522babf8cb054b17)
(k 8 5 13 0x2c4918b1848e7aacd42755e3da544cd3e23c8515242ccc2a68b099192114a53563338bb7427e122562e3dc4fcf55250c8d27d4e27c6ea9457ac44f8ff2a5633315248d630913e588af6ec5d1e4f4418dd2c64248e121bab18babc4f49e9d458d3656a73dc4470a121ce919f5091333ea13119b899a7e588b1a1bfc2bd2647cf618e23231111e4f646488ac686e75393d0f740b8429dee9f1fe3fd4eb17289d0fe790c991c24528a5919ce15f1740a9c7b8479fe132b098a12934ed0e0aad10526882c5d5e45c45e0aad20a9ea9d2603796c849ee3e4cc99cee2283c8c252a713f36abb379abfca6a0b175891148c5768691a9d33117a1c154a20e82c8c82c5c428850a6bdc82a232345e6e7b36a9c8392349e7a4e66ea6ccd3ec1))))
(br 146
(br 149
(br 103
(k 6 5 8 0x9713ab912e4d696a914b369523052e4154b297454855e0f67d4ea7c07f34a74de25d4e56d4b3055f39)
(k 8 5 15 0x1532314d898e5589524f444e536d4bbfc2b50a24f0714c1625b91858c8d4f3f24709548ad113589727b0588e36956ca4468ff898851ed6227b5782856c146e9acfb3f1624f5ff094b90914c52e26296a54a834cf48d82a3c81091cf54b35962a915a850693f54e20a94d5c53cfe464fc9f9edfe730de414e24291a0de6b7ea5d820fb5b2ae1a4de3ecf45492a1cf5789ca423e262986b14cd21ac7f94c399f55b4d1615364244dce2135715a9ecfe47054ea7c568ad3fd2e2770714a8f1ce9d93b1c4813ea12ad4e87913dab858ca6727d20a1b4fa0fb6d949ccff0a527d2a4bced82bf137b89452c53f20e9ba7e5211f3709793a6e9f9e8a6dc49a87d1e41f56321a6cf4589fa071b38469c6ef07a2ca5ce5254b14b9f9ec4f66e83d1646af))
(br 61
(br 165
(k 7 5 11 0x1234ec148296223f0548d3a1542aa044e93d9fb64fe530ce2f945478479a45c94c4fea6d93fc5c2b50a1134794c851cd824fc34cdc728b93fc5c5c94a1f5020b6b934c141a51e1f55a14d72514ea7c34a123f4950b67d5c8951fa3eae582cf0c152858e3f2314a83ced1758b1c5882e4e25320f450b19ec853e1f44de8b3d409071078f94c829294fcf58eaf)
(k 8 5 13 0x94d1427cdf192a6a68a9c5e7245c5bc7e86ad2866394d55c57d151711a25e9b0713e2046d60ab652b104eaddb22a735182275fb3f8f83ea7414ac12de3e6d56c14b6907a293f8291f4f82aa0ca288384869514a7424a32917220e13055b9135b49389f4b945579d5057382ea84810e641d3a9528a939ad9f3d0fd828e72dccf369094f8b76c9052469f638e74fc919cf37578450fd4859e9d06d58b1cee13d579bc57b9c649459ec8e0e4fc85105378899626d2d86f22648d6248eda5b4fb044083f9c47d4fa7439e261be42af56d6c44c72cf42b4d7374b882a265321444dfa97608710e27d2943eae53a12e4ea7c1c53b2167882a94214aa41d4a304fab16389f2b72110a41937214fab113e5320eada0b230f21beb61e44fa5d238386b10a7d1fa9f9bcf55f3b))
(br 53
(k 8 5 14 0x13eff04fc4d8257b9c57c8c919dc5895e2be4707047b9d23609522743a952a7105919cd3e45d2157ab467888bfe6e1feb13989bb04608f2a56395e13d9bbfd3abf10514a9d182c70fa0fa4e945051625960b3f29a5d3e6786392e3cac41b5823ca941e54a9d5f85699ea917e33c9f37b0467089cfc5887160c1d3e2a59e9713e1625560b1c7223c8ca746094ccf04ea7c3eac582bf19c30442ac4215621e54a4919eb907d2894a9dab8ce9712ec77fcec52852a74c71cd3e54c18e9f83ced7e6780db3b5f99e398cec1075298e627f3d67aa48b89f838838833b60b1c734b)
(k 8 5 14 0x17f4d898289f53ae720e4155b2317e2e4bf4eb3c4ea0a13e1fb1f4e94e522c44eafc13f136094dce2332927a4fd3a63c16462fcc113a63a34a2b962e2fc2e8815f8de9d2a59e3913a2b57e678ce44ccf15abf0bf58852afd82c73e8b10e558a7ccf1ca6088f3058ebf1c88f121182bf4b94c12eb94e92a5fb3c4690a608c13eac5fe2c4255730713e30442a7d633d18221562ad07d568529e58e0de5507556a94169ada96727d6085f1f43ca953abf2da5293d1cb13071608693949d13b212e962534f8a967872a5c568569bcdac115a1b54a9d5f8e4588b94a63227ca911eb19e8a129a14b354e83eac6bac15fbfcb73b))))
(br 132
(br 149
(k 7 5 12 0x42cf45ca6a9d0e2970e21c47b37871a2abc14b709c55e252af9ac8ca597ecf13d3a8bf67c44678b136867db51a2fd3a19ea1cd49a8da9d8283ea5c7084a8538291a4d53b574f96c379132c4b64dc9b96d4e6d0534694e25cd65fb3e7ac1025c29d2eb19483696c9d2bdc3479e84e94f3d12f431299cc8e0aad)
(k 8 5 13 0x2fc829c63e5327a9ac1c949479e93d82ab422ecf83aa456a6a19e30757a3c7e7ac10e25798211313888af22ebf838712bcc122e91c1e966b1ba20b1fb085b898d155f1326ab18381753f134155a05cb3e4f0716e253474fc4c578c75896e27cc71b420d2a25d425896c36a75820af378b154d2f1356c7e7a48cb118e91abc3753d4fc443bb04588e113a57ca67a06f48c9e96d3ec182ab6b627a839079c88fd5c3893e7f29adc414e2ad15a4de8a4d427ce34583abc10651d2a5b0534f99e6d9e93928e27ca3da6533d89b06967b))
(br 83
(k 8 5 13 0x44490cc45783accd0a43ce77e8e760cf4214af73837abc205ce8598ab42b62e44433ce1a19e45654545c304db27a68c1a1ac63224e9f0fd2b42c68f3d40abe2623211331c82287353e96e7ac11ca14ab127a2960ac136ab48b9311833d828b733c5bcf4f24abf63e31c252c12be2615f2118313ae8c732cf441473c4d824855eadad9ec3695e3fccf2bcf615e6b1399eb3c33cd658d350a384b12722a4d658cf457c155a11440d34222ac9f5633524e534db050757087319f3312f0f22644e66267351e96cfa415335e46919e23e9996e6a7d36cf5824f54d06ba684a9d6222be425352182b9c548971cd3d3c9050b94fcf5824848fc1439ed67357d1dfb2b)
(br 139
(k 8 5 12 0x57c145493141d5e7918ebf1073c92107947b1d7f6d08f4f98211e9f7e8bf56bfc3f55211efd14a7d639948c89f37451e3290bf55231c8cb05622c4829955a2228f07d3953aad3057e0fd47afc4192ab715a7d09c9a56e4158241d52cf20a8d15a8f82dcf2658cb96965b15e17f31728af4645790add8885797ea515256d5e274af56c4c5466e9084a67e2e58e27d3a8fa5c65fa15f21394639522fd5efd2963394b6392325290d6d4b57db42fe7e338bf639960e6b056c4d232156e2424fbf4384b616d02ad0772b60a7e91f172fd20b2308da596ca6b74e8ad464295138c8cf9488cb3ccefd60860a94b1638b11198890758d149c8a6c8622dd22644e7305082a268922719419077384b14b5b9bbf55e7b)
(k 6 5 10 0x3045492a2b48f588ad4e89d9ff1372847e56956083f5ba389e59e5b08d4e8c12752e1949ec444667ac1639ac3044ba7c7e99e9d5c8359353fd82c7588b1274e51fe13a6f4b9ad5a7d)))))))
(br 85
(br 145
(br 86
(br 99
(k 8 5 12 0xa70ea4691f40d644c64a2351514289c961253d0c2c4f717d1a4d8b13b9f44141edee7122e5b0f72da6d0245c898fa9f4489b14340a950e6d21a9887d4cd1214f591258f91f3bc2562970de13d8aa9dee1ca7bc94285ca7b887a79bc92a9e6224ab13ea1484a32839332666f509313bc286123ecbc47e2f07829411b252e3f5941e1a2842865b98a42a711a7d9e88fd2c4294b4d9f48f8ef9f88fd0e1299d3e4a79)
(br 75
(k 8 5 12 0x53c645888529c9336c94b69050dab1499254550520a1b50f1f3e83ecf4369636914ad922b2153bbc529413e8436d3518491f4151506d2225bb490d6cd454f1310d3888aa23098991345489a7f094993f2421e4de0fb3d14b150f26f36bbd4f27098a4d494a61243488c54988fb3d5381e54b1520f0d036b24793ecf4530f2221ecfa45482ce48ac447d3693147d158487992bdc8c90f4454e3650786888c3e2a10a445ee712127fa4e4b33)
(k 7 5 12 0x14f130a7436630f14e92bdc4f87d0ee798386ca9dde29c11612931ca27b315390584d0c10b1397877456ae144f27d26645d0982828c4c8486f89a248fa048aa624553d27b133ea1c3794e3ea1279a18794cc86c2447e7a829f60e5b878e549499a1213d87d265e242591059ca6eb25314e9283ec3ce5213050e3252996c29e7a4260a2328aa9d2528892a1e496ae8520a928f31f3e9cdee9d)))
(br 91
(k 7 5 11 0x53cf36514e283672433f4ec4c11b319ea1a41c2862e9b0f2438814d499cf6721ac82a34e25307120e9541612930e5a99de44d2644ce5a19cd3b0f20e374c63763e2a69d8491f11f31c4c8fa2709ac8790f29d12a44e7e254dd31c252652cafb749d20e4e84368a90d3d2a4324e21421512215ba2053a6b20e7918a4c8289d3cc7e2eaf)
(br 131
(br 66
(k 8 5 13 0x6f27c47cfa21e1a0d27d282288f284c34b70f064a1e90d067af70de4f886d5c44e132b226871dc1f46f3c84f6866f27a7d4aa26738789f09f9a94c1f49a47e7a13f33929cdee9d1ba9a90952c9297d3ebdcad88d6e9c68a21a9e9ca9d13a2c43898ca986c244d45cd3e7a7d878dd07da0cf642af0b99a9339289507d99c953a2431328223573334943c847cd5927d9e90f21f1f21292a4ca789510eb9a0cce1a9715b495ba1f5259e95707d899bb41153257b925485621c43ea4b3d24a25c8d38c34f2c7)
(br 56
(k 8 5 12 0x1053c9dc9f0de26b09959333b9051e4414f27739c3c2346b1e4a627ce6f70954e86f2561a17c9f21a3ec3ce62848f9cc374de4794139c95eea91260fa44e129347e1e54d0928b257b8f72743caba1ee4d4ec9488a5f0d99a5c89887a4e121b4dd2244f8b69847d39a35ee05f46c5c529334b94b24c399264d46c941413bc7d2e46892c7c294df0f49c34f2c706b528909adba21e951e61a3dc9d05492695479413cc361209382b1e2e52c533743191f13b095491f212a5a4ed25b15b4690523f4b49b1e4a4e494d3c2da819c831ce420672f72574b2d8930f28d63c940c725029d5e4a6e905ee2569d4a86127c6335cd4fa11edd1f422e9512ae16e8a5a6a6ea54fa6b2424bea2254529e4dd3784d6da952e4793ea4c494a623446d65ba4949adb4dd3ebde8aaf)
(k 8 5 13 0x12b2a35727b1106d92a22f709e9e55207531d6c1dd2add07949a36128b85b2a28b8be9510f2d98c1095ca54792d84948a9eae4810beb121d6c102952d8ee484528b94a96cc6f73eabc4e6667b80b6634685b3ebdd5e234929419ebdc868b9a0cce229711f1091de3e44d3e5b7b9111094963e4953d88bdd2e2744ec244452e3749d0f71fa3613592431723e22f21588432b64a487572af4b358dd485111bb09157898632968a58c95ee7d57892a04235022db3944bdc9eac4449e58e7b)))
(br 136
(k 8 5 12 0x9587bd05df15119899ef25226dd057c5d1212fa094f4577c349791f578af18ea79f893172a71f4454fa90abc538a7a2b1dde1bc579f453cfa0b99091a5353cfe1e44c539723e87d0fa632d87d64dac5c952152873e8c5ef3d08937444c34ad89e47d026ca348fa7f3d5791923e29e7f3d4b88690d1f43e9567e9708752912242a52ab1c8b91529f3d22b273eabdde26c89a24a525c8a8a0a049792844bbc77abc9da5eda8d04ba36b225cfb3d7b9ec9e93d7b85b12a90b74878e21ee7b14524e2eef1ee812da344849ec3c0f51a5b589252da4addf1522610b4187cf52a0c65b22626e4b6d24292cf5ee7d57884a341f43e87d18cfd092da9d331154951a56499ab28d0b67d9ebdd2e8f)
(k 6 5 8 0x409b4425bb572ae388409b54243266525ee4f47d42a5c9fa960fb3f9e8319025b8c93d27a16c8acf526a5d15de021a04924554925618c7f572d9f5eeaf)))))
(br 69
(br 86
(br 153
(k 8 5 16 0x23e2964b3b14e868738a0cbc2865ba0c7ed693449410de2ab1f97a4d9212149502852858e06f95a8495a764bdce8172825cc495c344ed2f25c94428498df4144cf5b24103ac351597921456861f64a13426cc416cfa6d0b61f5154997c14d0ac71071c32f7390f49b95023248d31c24a5f53a2ad93887120f2b14b1550a1c379421cf31728a514a296865b11e4bcdec96c92f11e436833b256a114a4bdcae79c816d4a4097ca0dfc8bd0c29cea1b25f46826a5c21aa54b97ca72f8f96523444a956e791b23f486b64b2b962e1928f0634b8fd26c7cb993aa127a18e7e4790d494ead997823dcb3907516cbc1c497b64cf257393c27ebe1bc2fa24a549464951848a1accf4820e272a9c6cd044f55fa0cec4fcad0e22440b942951238b649f11)
(br 108
(k 7 5 12 0x2bb5308dae94b05b9e6630fa0d0c44c445388911b5d87a7f2f04b4beb22254a1c444cfe222762965ec72829ec3c388b729512a0cfe62fd1599da562773f989171539f9c44ae7e11b3b8fd66724f52b888498934f6bb0f2ba9ecfe5f0d2824694b1512f4443ca958e21b1f10a388ea4f1c33d44452a1b699f83cafca5445ef25)
(br 99
(k 6 5 9 0x4399c468a6a1c5c97829e2e5310f2f40934978de0a6411b421c539b4e222e9f29cc5028505b3c8e20f21c42996e3e495ee39b6844a952f8aa841c4721ca1b67a410f792a950229486d045fe0d1311)
(k 8 5 12 0x24e7ba14939058790f46a4c2f92549cb647c27a1442c9dfa4144990b27878a1c7c9f9ef3b1259090f9d89ec24436930f97a4c33a1e279ee852cb24378c911f93bf4053a1c7d930f429ce790fd88909454fd16e86445ee212a9c3c7e9219f89e8ea1d50b411cf2b8790526890e23dc188a67d4091f434a107d92b24708593ea04b60b650a3e1c51f5fc9c26293a58810b64f429178fcfdfa14183919071a0955fa3253192d9424d424fcf79dd364239c37a84379421bd122261ae12124292f414fa1bc7d44b241ee8f94ce657cbe214aeced1fc1897c35c214143a4c3389343b9cfa8187a74046cee4aa17b94d4445089340c5e423dc39eba8112f4088143a4e1ee5))))
(br 126
(br 153
(k 7 5 11 0x13f07d5c9131f11f4a9345c897a24e29327e225158f96b878bb8c909f49b5d465e12a50d131fafa1410b171c54221e44a144bc964bd0f9ed048789f8c91929513159d88a99caccbc98a263e4ac21cb89d65e09f598fcf45149f1988aa4a490a2054e41d4216e454a92f16c4bd02a12a297c7c9e9d0d25088306125a54b722aca23d17958a19d46f22a2ab2f279c488a5e29552293414ae2e8f28249add12d9)
(k 8 5 13 0x8798f2f15e2dca19ec9c2bce649d0f1119fa1f51a0cac47aba8891923e1f3b1414a88f4ed52508730a5478e6a99589cc3c52a860e2a5214bc6388f5488515e8f3ed04578c93bd0a25c5d135b08a8d2870df2f06943c3d424fc365530f4a87912f6ca256e1e46925497953879159390721e9fcbea258d2b8ba250a4844eafd272570f12b87cec9082fc851295c5c156424fe4a21f3b9588792e8221f2ba8c1c18c6f448be22341a88bf127a0a262b2f38a4c6c840c941cc9e2e6223e9272b2a31912a4555f4bc9c57d2e4bd2b6cc3d0a4658ea70b94a85b2149fa967b3e8348fb252623c8faa9284a62847d14208a955c8fb2525e49ed6a7208ae9f490a627122e4fa744feaa8ba543d8714fa857e2a6932734318f2f14a9f9ec11c6948526b70f21be864fd6e4fc9fa149e25c5d131f))
(br 136
(k 8 5 13 0x31c40a3e0afa2c9d3f20f3b7b9f40f783d150229a8cbdd2e41d8e8d1123e89c9ee14f4d42a051ae512b9c94163877d364e0ea63d052b2560e72131cd9a0c954d9fb74638c727eb71ee2e4fc9312a47bdd7e4fc47d6c4967ed995c348f8d9978a125ea721d8e10f511ec57e4a57d4190cedee364c70b7afa8a595b32524a63c242e50a31e12319fcf452483a5697929ba2a44b96e2a4e7412829f91f2b8686f4fc9fa3c95c1c4786eb94823749e89a694123ee71b25044693ca8e0ec613d9214f592c75143cbc1f437b64e61131f0faa929d7c9785b4247d53a3c2782f46ade7b33)
(k 8 5 13 0x1091ee8b8853ed34739b253c347b9021d49f8bdba13ec93ecf4268f75484fcccf73787d15edd52c640c6d91b24f542817bafc39c97368fa2bc57d05ba274e713a73d6c5793b5089da845789d50a06d2f73d8509cf330de2864213a12d033b92bdcada661271b57e9db2857d2dce39ca59b41bc37a5c4aa76830f0af46b1e0a50463afc4698eaf6ea4ce212f252744ed3e4855edd13373cf48b899da47ba5e4b4d047a05ee1bc5449557a4c63a4247a05ba267311022253b651123eb9e7b4104ada4de7b42c1c53893838bf47c1c5273f9087129ae721447d2b5f8785346434a0e951c447e2e89998c90576e92415d1a4a87125e8949c3c4992a52c855e2425310a41a34bf23e505265051f4ce2e374a0a0a9da186d10a9d97a25b2b7))))
(br 99
(br 86
(k 7 5 12 0xa10538b96c0818b96d3e8903ea228152a1c46892b648d1058fa4a848ff0ff9ed0e6637a850e792662865e1fe8493337a850e22309449111f51a7324a29cf22d88d036cf612898889993d4354e1ce4a796ca5c27c977f89f266a13789750423250b9497170a225e9cd3502266f738a9c4cdca283178683cd042da9e7a41ac89f266ff45c4edee4b933509bc4f87927c73b5a9e621fe8912524b394fac4fa85)
(k 8 5 13 0x233171158ca0c1e4d64650ea50a54f63e418411fe53499198b836cf54ea10528a54be2f1f43890ce43c8dea14985b1267929aa9927b5aee24e5e21c364ae3fca637a4e8717448f72223f4de1a4faa925c2734b22e6d26625925709f4f20dabf1fe7e9e5423f47354a4c3c9218b83a96c57c5ca2c2449a2333213836ea242be2e41427c97253084b9253ca4c398733cabcfa8d839c449492a9aa7469ba14d34b741be668bc351248444a42439451065092cdf331ef250672588d2085b05b469068a34a9e7a1ac7d0fb250a6cc54ea122e50c641acb29e5514983cd34fa50490bfe2e897e94d27e2bc611f435a723ed4e4b572621f435d6e4a484a69256e9c666ff0fd1f53e4c488d45121ef251fe6b46d060e85))
(br 87
(br 146
(k 8 5 13 0x2329f95c6cbdc90a32485659e89f4647b93f3d3d847cde9512a93093a2ab72b464214d654e3e10a9f6491f4bc28a15262ca8547c47cf67d40cf5fa54d5b0f293127195bd8c254f212b393e8a10df3d4086f126bf073ce5262365218c797bc1ce241c7d09d5089d3ea047b8388ef3ebde228d3d8afa570d222105028d07ba48817b9f4528f73e9528bb7488c251e5b07d4b88f945395027d468f710949890cfd2fad9ee7183849c7c3a90247c93b48813d9bdfa374930a27d07d9e95b39e0f2112a8f92613ec9298fafd42863464935b9cc3de7641cf721b5f479192a6935b89e83ecf60e6b095a351ea52dc1f52a11e7d40a4dcf4b)
(k 8 5 12 0x4850a24e0a9d27293a42dd11f2d8891ec39a15bb11129a5831cbeb68fadc938951124ac3c958b66bad83988910a7395aa4ab8719798d26fd105a58dd9c92109337c14e2428a9a3f210abc86b74d16390cf6224ac388734e9135b0c64aea293089adb743587318c9fa6a15fa7d1194688f2fe1a4c54b8389356d0d5b843503391511134586c45b22744f844adca5c1c62dd909194aca091940c9c2b92b4e4a0cbc1bd12b712b4999c0d689089add344a85b18670cf272d8c5fb1710a4e485499390d7450b6936e83250f42d4e7a1cc85224c189545d133912a11b4549c1d6e374469933d1ba47e7a5b1399ed162309))
(br 75
(br 153
(k 8 5 12 0x364408fa39cfc275b2365ff2b08a3646ca22ff95824add9fbfc27e7673ce49fa5673a760e7123209f4d6e84491a3ea7c9fb667a22453d145391f37ae61a0e2810874ea7c40a4c3c864a24aa5c98dfa0a6711bc43e762cf4197ce421d3e49a760e851090da4094e7e2be539590d0893fd0afd0810f720a34a6225ba84c449e4ec9d98c3ea252b9ca3c978793f46f1ca2a43c53cbc9e2c497c3424e5e4bdb33d0893fc9e53677119f89ec449d13987b9c1ce4a9ebfe56444e71b20aa6f42a126b13d4261e3f65f3947cc6234444e246dac1628ad650a2252588c241c2425622a9250711dbdc8253429bc7f87ec4485223274491f10e85649f53ead)
(br 132
(k 6 5 11 0x1430b641c1b55aa4a3f2f54cde59487ce4a98b71f64a14b290a20b0f27e2af2b1d4aba5763979b443e7a8f89e875869150d73d399b65ec956a4c15b499289ecaeae4f4235759ec968b11)
(br 146
(k 7 5 12 0x2ae9347d11909396cab44fa3e276be24c88cf5fe5b0e2324b1569758891116288ab63e731020ad39cbd2614aad25f3d6c839a76ad8fda44a89d6c8d9528ad8886d13470a7b6b2051127e14b5f9587908a529b55ad953837ab456b9c868ad39cbd261ce57c52663533689d4fab63f2708fa14a0c453e295119f9114adfe4453f21a4694523e7a57e0e23448622b15688fc4456a0e41e82533e96e76f7)
(k 8 5 13 0x4444e9fa1c43a9655a0737eaa64e930753c9392da231f10d88bdc3f45b4f622428454aaad13a814993d13d4fcb64fab63e445ee7d27a2951f07998cf61a06d64a4c3cb64e649c42cc4428e2e1090cf52f649622c4798f82c9e5b273a193f1b27313ae727a27a8521ad99391f364e72f9c895c9c95a044294a4fe570d0958d997a167f3d88885172364e72b12b9e9e4206568f90a9d042a75de1b273afc9c8f88142cfdfaa7))))
(br 78
(br 123
(k 6 5 8 0x21450c244fcec4adfe13e4b1de7d4083da069b2527e0e70fa994243c9fccc9595f13eb4a04a52dc967707)
(k 8 5 12 0xbf27c27cf64cc77b65ba14f3f24aef0a72992a9f42881254bf23e9faf88397f5b47d41a9bf4448d9225025f82054ea19f8bf133508896ccbdbab713e1e42ca24932889f0dad924d921b2892284f8e197ccc70a623f692a7284932bf1f40ab47089310da0a055a1264fc6ccbd4f0d7e89320c9c9f49c893838852855b09a58ad41c4f1b28fa764642b65f0db4cfc3f5b24e5cf2b99837a4c2253f9ea1449cfa4ac951f4649021f526852564ad26719989553bf444895a1cda224e59d9092766d6487d144324fa6d49839e564fd39a09f502ad2d81f473cae7a8512624cfa47c7127a855386ccac5950a8fcfe66fd14e8488ca9c84919539b67e23ea7225deb7045848a72567f926a1d25ca47c21e66513692b0e142a9c57e3e7d40ab4e70f))
(k 8 5 11 0xce49844c452a6f09e3bd653ca9c9e8950d2937e9312dc3f682075aabf6566f998568fdb29cc2da625688d9599d4f0f14e514a715353a673d888a2cf488ab64af70229bd2a4989f13e7d14288c1ce247c8f91f2672baf883b265e6f11f8882b94e5e83a7d0a1f40fb3d429cc958954ae824ac4bc89ab899c370f413c91f1ccfafd8793f4ad3d27e99bfc23c6f928495ba71508a111e6313e509cd0b0729a9ea12998531288690d1f67a8539c45eea9)))))))
(k 0 0 0 0x0)))))))))

def rootR1 : Nat := 0x1400800004000000000000000000000
def rootB1 : Nat := 0x28140000000000000000000000000

lemma r_bits1 : ∀ x : Fin 216, Bit rootR1 x.val → x.val = 107 ∨ x.val = 120 ∨ x.val = 118 ∨ x.val = 86 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits1 : ∀ x : Fin 216, Bit rootB1 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell1 : ClosedState 216 (rootR1, rootB1) :=
(br 109
(br 135
(br 92
(br 73
(br 84
(k 7 5 9 0x13d13f72cad1d028d5c89898bdcee322242bd1739a34631523e3e4e79588923e379552a0ce51c7e8a2db374cc379132b1471f1121cd1a318ac44398756191330cde2bf418f9410c4be1c4750b688abd1f758e145c8f9c5bb25)
(br 112
(k 6 5 8 0xa2d2452c644ac74328952934528abb2ac4444452c34296ae54d133dd25760ea3296432953298e5534b27b5784aa94dd14a6e8c54725)
(k 8 5 14 0x9e9ed2f11155a44869f24be2a45d2f22af95fa742ea222661a43696445122552f0593d9d62a455117cabc97986272ab488f925e7cafd3a0ca451dc32925a597d467113b3a9224bd4d244ee394489f25322e496227b1ca226262bca60dc3dafc194a6bba58f92ecdf2f4587b10e7d0c2bb092455124546543911434755d9dc7284cd544beaaf9394ca4be2a13226576553da2c8e4bc55a441bb519985f1119987594a519c852ce676432badd2993b293251ba52ce50ea30c23e44bdf2f71233faa913928958a39d90c959534765ef73b832cbc54d13979ed2525f1545aece31922a256f725e8b117374aa8f08b164916e8f66f5d925454456927d1498acec0828b1665e3e62243525249d43ec9cc368a26f118a8eb26f1158e4b1723e93c155e8d)))
(br 81
(k 8 5 12 0x529dc8fb9ca0be41e62214a77869118fd242731f55a4422e7555a2c079a69dd4a45cf613ba69dc7b4585b4348da2e890bb47e764566679438738793ba944aceeab25e7b1569101de767555a2c4acf66e91d8f8f91f3332228ece47ccecee1f3330e5529f33b73a1ce3190f686858cbe3221c95246999234792b4f928a508958c3453516869cb199d95e21c99923a49233a8754592ab588b8416b2b07992c8c92a57150eaf939c4548abe51bb991b95c7d0ea9)
(br 87
(k 8 5 12 0x3aa2c8f1123a93b530448869d4a8951dc465ba890b2794788294d54a248aa1a75458751f23ca3c5488a22b2f3aa24e602c9e51e45522274eb4d079ab91fa4c14f71324a8c84e9f2771f28b5b90d125434f6e1918448bb7092510d5c93be48ba3e47e4e21a59709ece69924a4dc44cbdee4f4ae27a9fa242a64add132f9a9825479ad95b2b97625f5b2ee1a1f437aa41e6b6678f9cc8d8bb057228f35b92a3e7b9188c8999baec868dd5dc6c91a3e2b9055dc96268d)
(br 69
(k 8 5 11 0x1f33d16e4322a729f26e8b721c64295411bb1d8d8f9294bf2de5f130dd468469415ba1c9ed348ca4a9796e31998528f62954116e2fcbb709ee1b2f127a092f1767b18c96274924a506360f2b716f1b1ba416364d3984356f411414e8ab2dc96271f0754158e2456e3ed1f5593756ec631c6eaec8faac993b86ead455d14469ba47e931515623d32439dc2acdd5a82dcde2a2a45f292dd9294c559328d96e4399891054a456b191255496d8711)
(k 8 5 13 0x1411dc2270573a2446d1925f1373a3e9112a14c52c6d1a2221cdc2950a608cce4ce8dc7c8d9dce68d5a88896c919058d85b96495889cd22ab1ce1dce66198e1867912b46e22735d8c331c61aeebe1e48a932b5099398a53caec44d763e427b9c7cccd864551a918c89925455c7c4a8dd3b8bf8f9cc3989988aec61a75c21f21e5133ba756e0b74e89d6ea367327e48a4624b231254af071511b4492b8aa458611a911232311f8d9ee524f212ac716e70c7e7e8905da362a2252af939c44267192d976e754a1c7b8dd464f20f7234658e41499add3a2349d18e2edc3232362dd3b139d8f70a2496be49545709258c954456562ac6e9de4a496be8c9e4a09233c82ed332a8953c9cebe8cb1c5ba4492a2a2ee461448bb1c8a912255f28707922666b739aa62244d190b69d2a5ce8f)))))
(br 73
(br 97
(k 8 5 13 0xfd0e259ce426cb10de204ceb33753a3748f3f5762ccdd1ca59ca522590913389ccf49cd264e7ebe482a2a1c4388288e31345b964e890f60f6889451227f131bc4fe761bd0f114888e8c2b122246a042362a43a45760f9508e522d121bb1d4091ca4872a2676224ea8d13b7c85f122876e9c5471917655c95aec1547523d773f2c895b9512224a288b92965bae10ea224e627e892d87d8b289102b3234ce4ac3a96c39844d04b646964be2343abe47b91345a242528933accde4452b06f958d54ac37a46327122a5652f95d2411b3b8ca524a44ec565f13094d5d66a2c95ca4adc2a9)
(br 95
(k 8 5 12 0x2242c902d51122c5f24e458dacc62c4b2970976a86abe4aa9d163171134483da5d3212e92c4ce2434af9c899454f91f24c9553b2f3f41eea62a844caa7b14add3087b27739222899ce7e45c8a8f66ec4d161632b04cd44aa8acbc4c90a25e88a64aa7b4b83dd4d1326429b1522a4740b555e44431a043d93b4be2a8b0b222b2f44a5dcb19044d34f60eadd03ab766e6102a964f6525191bb111ba15d032530cfc1d529092cfcbe993da2d761941fd5c23f37308a9c44aa992821cc6e9027baba255e10f1323a1626510f412c892ac4a8c76ae3f111155320e58ca273f0a11d88e9547f372c9ed2ee1)
(k 8 5 12 0x40c944752558d444eea612f25456be514556e82068b250ab519c9648e9150ee37ced62f93f40bf2b0af9ec4ce64fce23a8929d51a4442442aa6626f911ab33789d93b8ea1c38ca43892937cdc378719dcac253138a82362b1d18cbc45cde38a5247503256eaa4528470f73924a8a9ce7e4dd1d7b8a4a7f2f1f31d115a4cecaa27695db438a944fc471f4958f6a54cc842bc8d39a3a8104695656235598aaa5aa23a45676551461bd1aa92047ca2a916ec649591920b2b8882669a525ba1dd4b2b03bced4b199c949204375033f0c625357283494b924898b11f88f075a4a26312ca656e86f4ac32a6e4dca615657531199fc4cf6591172a7113da6437aa64ae1)))
(br 93
(br 140
(br 157
(k 7 5 11 0x4542855e0e289aacf208d6eabd22771332931397889a94d52d50d8da5c1bb3f226889e56e122869dce78da1c5247ca2a6e8dd1565f299c666354e714aa16192f0816ad945296aa116e29ab50af65356427c9de268b08aa44aab86261e4a161a3c09a6316a71439212434d0ee35642dd8d87cb1c8aac44544387aa53bb74f2a3)
(k 8 5 14 0xf2a327e385161e54649566a112245d1aaf06adae7e534a5509ce52d2f5192959c6c7c92ea788d2b2b159897cdc534fa23d8629567495086a9e4355bb1b16a245ba7c854a445864a8f9fb0c8d91b9face222cdcf2b2caaca5e0816e84b9567f2523a1f255a788d3e6b2d52c2204916ead6222cc8b12fae88b5a8a5495633f3e542454454de8124aacac5cf33092a84af3984ad565095e731bc5987caace67746846acc31cfa2843a9e4bea34b83cadc0d55bbe4e639d866b1ba39e66534596d14257871374eea50a929b3737622b5488a3256244991d4d5b98971ba911f848a8cef110be8e875d352224a9958845d34b9cfdc2a11254c88d37566af3dd4c47a662c43dda65e26455a344de9a0ca52d351612e8ecce7ee112e4589e875a46a74d4fcf6b5508469cc46aa49122a243539e9659b82362a739fb555f13))
(br 84
(k 7 5 12 0x1671d46abc46e7a2921f67a11ac32a8f3571231b8891b2848da1d460aad52851f2b11611a22ceb611154591a2348b9e9bc22c6f3c88b1cd1add57c4c479164ad0e28c877596616dc223c46a2c755084cc8c89bac15339b851add10254d1b46acd5f25)
(k 8 5 14 0x454264aa0aaf92667a14958be41ddba798acac474775a851a46578ee954de370d057c36b23e51597c4c3aaa68b8fa39c73956720aae71bb493c8954cc94354a4c54aa4549791521e22dd3c85796197c56262644ace428d6621c59c5dbb4992d7c39caa4a48aa75222849989bf4149999334ac44f223d4230c77099a54eeb18688d264275ba6ab0c52cce4a059949bc2c9e49088b0b273ac88b17652dd037652593c9154850d16b299d8b1a49dc235ba475f24145aca4f64bd2575a8626b71ba45e4a4955e44c21ce2dd11e274fa29425e4b4f38d245194a30e921dc919be2622c619283ba8c8f0ee9d6ea0412f25a4925578459c422cfb49052c4d1681509265224688cad25116a2823d031192ca42268b508750af91d3d1e25f330fa2be1b2315650c4d2f492c89192392abc48cf692c4532e1)))
(br 97
(br 80
(k 7 5 11 0x3866e8711b94a223f5f23e4bea302d652e189a2c27713438790798883cc451b948897ccad4611f134595c8d8f2385254e8b32372b23ce6524a4a226e9497ccac525bb255187c94b1914a6ea6c21c5497e3647c4d173325252870a1422c54a1e7eb52531b1c252cbe325249d14659aa64af7)
(br 115
(k 7 5 10 0x2cc1be328724e8cc4c4956e4953624a9b58a742dd122dd222448d43936b506344e664daa42348c91b89ccd0e5b24e21c9395ce20b1a4cce324ce4aa30e22766b097d26e7338c91908986d34aaaa22a69b1529b1b89852cfa57cf3159287127a3d82253b2f8ac4d6a8b)
(br 66
(br 164
(k 7 5 12 0x27419c91c94f29b2561bd3a8f11a27eb727f2f89a2c5a92b3f497c4d3a0e32b2565f519392733744c4de7689c9c22ab54d91e444b520a7e8f99c9e5472b2bdbc14479152b52d66b888b35647ecf48744c89d044696640a23159d88a9e44bd361e547270a388a4aa92da0f31543ade9a28c51a2492c8dc33322a2671129b2f8c94d2461bebe7d146b10a33db864af7)
(k 8 5 12 0x121243372729bcac7291d23a8b549f313028e573926f4b9092b7cb7423e6e9c9f30d0fd598b723aa9449f33d09ca44438a55ba2c6ea3c3e67a5291f973589b23c599bb3d1ca871ba3e56d388a3a7d4c1fb6da8cfe671913a9b83ca750e2732b4d8715191329a274eadd1532526e8988f0b7139e829643396e8792a64b8335826e43391669cc95ef570b38c91908d6e94d0d6dd4db1c92893c85baa33c8b71192fa8c1bdc28ca3d1211972cdc48d0edd7c91908d39936b31154597c37a242252226ca39589b1465f9295d5311))
(k 8 5 11 0x1233e41964add0dd234ceb51ba1e5f28b08122666204790614092b4489b21cf33309b137333c8fd8e8f10e6e84396d022d43885ab8502dd8c8710fab17c847666dd11e4548ab7676b10dd8c9164795cf21ca7db845a9c2394fb1944a8c3c9f21f2e51f8f97d8e58c92f1caa69127cc66fe5bc813e45bcf45ac64396324f472c666616b43c65ee3f16e6e5542bcdce14648c96c3d8f249f0611e6f998fdba910c7338e624b152d8b31f259db4399c5221c4438e5409353617c9d9aaf94583882d2f922a308128a6c2fa4a8b2b8399ee4d09a2d86f38a446a88acce560e5456672ba4a8c6a86f48a2d12a9))))
(br 99
(br 81
(k 8 5 12 0x10e21e57392565890d4590d0af2b3cc9cfd1ca3892107990a1c4ad4a29aa56aa05bb190618c82bcac873c91951453c6752c9502225ca4948a87952c6563490718c91943672232e5246459e4ae54486937397b879153211c40873cce4bf6f1523890f3312ba28589f64a232771ee5ef7a4a14a793b1ca918c8891023550edd9586ea4472cec254a8b7676fb1120f3516ecacae22459e4725465ee48cf91222451add2924964e54d34489021228d729c44564a495192328972a1e6711232465254688d465aa4643c9ec86a328d4883cc9519408fd1199788c945ba8d44abc1123898c8e28a1e657114941c54a22cc63cce4be4d91d3543c82b94ca28b08d354aeaf9389da924ccd56ec4457ca4cedbb398c84ac446ec9422a4d6abdd531f)
(br 145
(k 6 5 10 0x2a4929538f831a36be9b1ee9382b6af92bdc4453938c7d367b04c95325ad88892531ccd2e2644c95244656dd4dcbcada723c857b95321ce564ce1a21c73af83dc941e502dd4d9528f)
(k 8 5 14 0x3dcdd2b6fd25e1327b9e9196a9410dd92cf5f6af27e4fdee1366727e8f07e2251f8395c444867a2adee25f3d156f73b8dd1f26723255bde221524da04194ea82a34494f62a5197ba655e26f1909fa65caf927a9f89957b74265bb2527e7c8dd57b563f53232478712e71997872c9c299c447a1e924653d23286ce492a5e13654d347ca1ce60a54d9c4a0a1c8abe4a749428928dd9c9c44e5aa92a1e3e3e492d349fa2a12a3f6a9c4264a61542b8ab338ee97a46323ec355f32f46a2c244ae9c4a28e32597a5c8a8810918cbe5ca1e4a691da88798ba0448a65ba9b1363e5320ee99132464896aa34e64fc48b7492d34122dd8bcdcc68f2525855957d524b84651f370918cb95f218c524c628b3f4f5492924d39aa4245ca23dab1944a1e2333)))
(br 95
(br 84
(k 7 5 10 0x8f85511d0a891ba5d0c62162623b11454e67510a3c85d39a3c2ba5e4953a45c99a262333310b138acbd163acdd47a049995e7ca64215662b91122315059912a6cae234124a46492b86231d9985b1c27316f150ce1cdcab31295062659c963e87)
(k 8 5 13 0x5911d94a249513211f4cc64f6b307ea243863e6aa64ce2228908972a84e68714d23e89c85120f27ca1c3ad1e1e50e41ac844d12224e6772668f0114e68999a1e3a44c8b91245ce22256e73938a17ea748c92a2cd1247897c4c47a3f19094a54e6e14088cb5435cbc8f4c8fd2cc3ca3238512a115b89a3c598633f4e1ada3e993dabc21c528aed354254cf72f89887598b30e1589cc4569a59850b84e61c2a10a13cd4c4a47197c4cf643ad8439cc43accd60e1398a4d351910a50b8450a72a5264c72f0d533a1e669712f508a12bc863587b2dea645d2f04298d2a4753ab725e2650e970d57282556ab74491940c544662e2644ca756edd9982665e2bc2be5e7b09d3badeb6430999790d4289d3f4709032fa488750ccc2dcf24cc7e268b))
(k 8 5 12 0x731662ce4a4745b4a88950ccc0c73f268f92d889d04a139c7c3c86b1e4b608d92c44e68f09fa6673438730e6a946ad444d124a41dd0e4a43db9c831313343c7eb244c4cd3b89b9c5993b898b399a844a4e64a93f43c7e3a9d11e44c45ce68d50847d1a730ee1ccb21cd1a4ac4cf2af0717c8eb0e2f9268dd23444e2a755788ac4dce13935854d4caf929cc7c9197291973ccc4ec1d5d62b89dd3494c96b65957c4cf22d43767a39c4429626e744a2c22a4f51311999214a47c92a1899fc449d43cce3e2bc0e6a99ec84ae84aa25ce27457a6ef98f87cabd1f9eca62691)))))))
(br 143
(br 99
(k 8 5 12 0x919474508951abc52a6c97a6691c64a2a4a49537051619f93f22e66494929173310a265162450f3fa189b0ab48d0c4fa6e14a63a1a2c448a51366346abe2a4648c8a68b1453ca4b2386bac1dc9f08b6597ce61cc9f13d8893b8a889a289128a43c46725f5193320a24b5788c8c91843c8d3f5f4d93312f99be452e5f151ca39472cfe6627e272e5af99e47118c87311a09baccce6ef9136277493ca7f2327e11a91ced4715548aca2c5653622c5ee6e42a6ca611a5f11a20438ce6764716d2f88d21ee65b51be45c8b99d843a8c43a6e8b2313748d0e204389dc9b10246a2c46ab27524687af840d24a51452f85b21c3897265afa46a39dc5686f7)
(br 92
(br 81
(k 8 5 10 0x454e522af91ca7c8872927710f11237057b97c2c4759145baf87755848ced051d6792631b7382add68ac449c855a7eaf0d2ae57d41157438a8f788be4e3272461de1a435ce19c7bd0ca19167928ea19f48e1164363a7911b4493c4594f8e9437cbdc2571d869f239e366343893d245262af709f9593b4be2a91c34939432868b758752acaed0deef938c6449a467c8f724af907d2d87b95c9b150b6930fa22487388f23aa7e22a9)
(br 87
(br 73
(k 7 5 11 0x15d8ad0c9f84fd1b05a1bcca1846c164f131138688d829277c882d0c0dd239d686f312550e2a4555221b1514988be64f132dd5ca587d2fde64148a22e4fe26891153de8622ca9898de6e4bc5762b430ea414ae95315a1bcc8aa863cd3121b1593953132dd142ab11899e64de321f27d3190d21b051ee3ce1b154691922f1522a456226b54a444449ba2a7d868889d5524de32eb)
(k 8 5 13 0x5149d22a1f249aba54226233791310d8a9f2633ba446e8a99187d2dca9416261cc9f9961e4549d4b68b79a7c39a4649df22470d0b789a7c7296e44e4ef99b92748c734ea645c60a8699619cf332e463e52726227b0d75a4e8ad7e26112ae9dc8abdc4fd2b05a184151511528b2c9fa0a8ad0d16f30dd37abe3ae1a4560a1d6779193f0ea5b22b05a198c448898288919705a28f32d96a73bc845c4c8983ca363e54f134598c3ca2e1279f8be26739ba3491844ad55d22844a7cb61135b845d5731d0d1b49113a1b960a2d49b9e7153aca59c323868494ea48c9c8abadf27b))
(br 69
(k 8 5 13 0x12f50c82a1a54bcc2adc2548a1be4e1286a9938e12a67f13262435ee09f2dcfd534525e4e4938b8a57b84fc4df22be4fc54f706f5bbe55249cdd16ef922649cf98696d3b3312707137bddca1138d9e6a59432da1c229e69353846c65c9e6f1310d415121cb0522679c362a275277c9bd6e55a44a4a66445ee50c9ec9c9ec6c4564f0d8984fa3693c44438a1c9d5649ca94fc54388712f8712a53f3f79ad4a18ee50d4e2669f96d3e4ed3317e54c4c255563dc4499cbc5f957437c84fbcc5591b28b11898a71ed272711113ef35ac661aeb)
(k 8 5 13 0x4c4e2f70989c5eea70e6b71413e62a4983e51a3e4b31553bac3ac799d73f06321a45488631be761d698a34eb1b2221d43aa1de691bdd56244870ea2370d758f37ba354e11b5913f4692786bac1de365f88d24f0d759cd3eb51262270d226f91e6399c4a70759293b8a875cee1a2fc7c9d69f38a4e4e1ba7529c7ba4dc20f637c4c489e61be36735ba745b83ade68d21c63538eb16c3e45f21cb6734f88e91548bdc7984e9d5d622a6f7ba7d26a9))))
(br 95
(k 7 5 12 0x263211311265b7cc944a53eb50eaa912641451ca0d4e42f91ba395f31122a16ce57cd0e260898987ba1ad42635b90be67e2332f99a2c3d89ca2d19868a1c9d3a0eaa2d249f3e552eb1328692124a4924df214a7507b529e44c5f2992a875cdc7cb7632121264f74325f4b1ba9484a9cc8e8f6939fa1af37084f4faf926552af)
(br 101
(br 81
(k 6 5 12 0x11a55490843a6c8d9c9e5f210e8d59819e76f98693103cd15128d82d7c48a4e262812463208b1943aac3c87d4488cc54b3869150e54551a262e58cccdf2e7)
(k 8 5 13 0x24c9f93aab16e4ebcc8c85aa35662cc2ceb2b582c6c4a49491a8759894d54a1131229bc2c82cc64de55235261f33b4a53624c999263cd4f27097922798aa6d3a08ca0486f311a1bc873a86ac4666ab22a9b0b64682d97e32222a19c48c99d0eb35abdc829ba1ef0520b31226998484a29344919286f748c54989438993909149ceca1c55eef97287bccc2347b93854e4e6724f5f2a6999bd6f130871ed221ed3224f11113154fca2f327e22437c55ee4560b435aa2c4ca3220b5746a8605b8284d39a35660de8d2324ed1a4845b939239fc44266b225343a2c14266b248dc30d798afcdc86954908a0be51b3790d2429fbe66eb728a82ab27c8a4ad493c349fbe66e4155f59a3626af))
(k 3 5 4 0x48a74908949ed22af)))))
(br 137
(br 87
(br 91
(k 7 5 11 0x2549911a17e7e9bd1c8d9219f84caaefbc1842c868edd0793585368e912421166bc19e66e04927a9193d6cded5039a24861ba8f21a1e52a49e0a89358ab9cc7d9e4229bcdd11611e97d362a25e8f3d8de8a08d45a5e790791123ca3cd62252f11b473db9c434ea434f23dcddd606f3b98c15cf23e45737a2c86a2a28f0d829ed22b90f23789fc85babb)
(br 92
(br 70
(k 8 5 13 0x57e626e8631527391d5c24c7b7382b98e46eb0f60cf5f39931495f73f2871b1126e86324eae1dc7b488f311619cf6a75ac9c3a8e6a18f30913dc5df646dce41517378f922b511e6afcf47ca1a459790d414435418aa443d86f1ed120f66f53ad64e15ca2cbca3ad45a8b5938dd16b51229ec29d6a51c195e65721a7ca9c8a639181be4ef9176dd1f66e89fbecf745079464f6eb92d8c758bb9d8f921a593cec60b2eb246979ec98a5f1b7389dabef937444aa248c22523a4c554382bce8e3747995c5c4f618cdea71475c4ea3ede64f09ec8d2a24c7b37c164e0e75f2764546a7524b051263d8f93a964318fb454eadd24e4bd1d51cae0e6a0a4a93c1526f39f96c8a8f65d91527f11499154c41d62af921aeb0ae2d4ea15e4e09e7521aeb2d6a27b2c853c54539268914e829ecde50c7b22a3aa7e933e5bb37)
(k 7 5 11 0x44d1622f31127d0a74c4f648de61227b122f937a641d5f20b6673d8910a248c549286b164b645522f937915445e6931ce1ca86ad4f6245f2144f94998c9382db95f6126455226f7c9270eb3e87d488914cbe4c71905b3988ab742d9cc4464e8a9bd1249c88d14938378b6898e893be64b570eb44c54ea1f4790f9248893c892be42c94929c54930f39fa4e4468a3e62a892d9d53ea9))
(k 8 5 12 0x2643c9330d1323745e09299219d4124be7c93293085498f21266f4c95415c58e434711540a4df21f27b22a3ce42931e46a890ad4f6992ac64459310b227a98d1e42433dbf437932a906a9e53e2d47b12a2d642f34c8436923ce52811633d94e9931891098d1e42455222632110a919fbe41aa794f89128f21242f32366f4c956324c48ec642448cc767e397e82d8be8b03e96d127708e945120f2d53a8970f723355e62ae756e8bc7d87b9793b2cc829ee6e37416e4f453f68e571f24891215c44932102b5799ec3798ec61d437c1437a44792d83d98c3c9d43a9221ed336112285048a6444914a6319be6ea746b2c3c922204489272f0ea6ecfd52123232772f1333f20a2867e1ec54c56ae1254cc368ae50e6284eadd469fabb)))
(br 93
(br 73
(k 7 5 10 0x3842a51afd232155c20ea2a965fabf1d670a1a7e8fd2a8a93f53a8f1626e8375f8b13742766e7b47c5c21c57389332a6ca2fca92e82da3ce61725b2445ca360b3f0ea264e62fc4b8bf39c64e225d1a1bd52869fb2f)
(br 80
(k 7 5 11 0x1ec7510299292b707b729328d1164c49722d32548970999b97e4ba2c45826f5d98a6470d265e7b5abf4529527e854892a74e5abc844588ec953a4c5cb334784e916295cb339788b25c458b73dd941e48b25c7b928ea5d12e2a51f230ea1d64a2a48d729ce7ef9)
(k 8 5 12 0xf930c46b74468b73861ab11213890d70afc6e97f1717e434dd21af94781f86aa50e28d0e15890d2f2f1f27e87b30ede4cd0d588eb46499b84fd5f83f6de8f2fe2e25cb73e425dc2fd97d241be8a2fdfa2cc94a5c3d8b14bafc244aa72a762a44babee51624a8dd57d1a5528a79a8a3cb6374b308da283f5bcf60b733759ba8f1babf8b8fd13b07737a2e66f9079288917088d588f91c20ece23f4ca5e5e2e458532b512e910e50e570887a196cb20e12c96d1e8d24ab711a439254ba4210e552c5d6488993ac9112e10e9125dba71099244e6b71f8792441ed224b9c4478754383aa1ec2a91ca3d89e8d2dbe67f11)))
(br 75
(br 95
(k 8 5 13 0x1ecb1145938fc589fa2c6b624a8eb8490a4aa97987d0f97e99418dfaf39785256ae11211c3495abf4f6224908b144b85194288722c7e921709052d9ec4beaf5b888a50897eb84496ae2761ab10f64494724afda4a14588b1398589cc659792528f213f4f6a103c8ab574bd62458a4cbcf63f6b7119390c438a913f2f13e97c44e651d2f31852ac444485448459dd32e18688b089889428725e990a15488b4c89930850d5512e17eccc7ea5e07ec44f71923a8291d044a14876d79829311908857e9648ca7cf6e19f8592241ceae828590fd414b29f3db84978e52744ecbcee264e13dac64e93)
(k 8 5 13 0x224448f311468d40ea99a8a320fb510851f5176d112485329d112428448e29d1326e956ab37708414b61125b9bb8413359d1dc37f8d933075989ba79dbc45a9a6e9e66b0e51f4aa1214ce14459f4494fb331121f5161f4f76f7090c4485f2ae750fd2c9edc29393a7c45848a64e28d9332674d224931ca991677d8998690da49c64e524a4a14f346c9b912435374c8d51a089b491a5b14d72a44535231b13a2248dae8274fa9986ccdc32f090b853e13c9f359262642665e1596e9ac934fc9c3a92548532e10e64bc7b2795924d3f197d85b21c13d121124543889292594697c2149e24d422542229f3a90b4944b85fa122850854c522711228d24a4752546b75f33f))
(br 69
(br 159
(k 8 5 12 0x3e5568988ae40b6890712d97328731495baf961824e42f93757e264e113efd658e10712dafc16d3ecb5ca7429c439254f96c3a838a2af32da4d7228617ca196d616abe5863ec432847c8fd0b74144c457ea917e27a43082408f682b0e9241421c711ec86bf5083d828add12fd081236be5f6584fae42666627aa942afc4cb74485327b0b96e9ac489025487b5ca9c5066628610cf6bf102a7132a49aa4cd7e55adc9e0f6bf30cab2fa2622b5)
(br 147
(k 8 5 12 0x3cc2d4ee35622b71261ac775bb0c214258867714986b0cde2dcb7b2df6112c308961ad4f973cbc237376186ebac7caa4388f63aca979937a487188a4d721fa7b3743d9aa5b0894550ae565a7c3f51227c992427b218430fd1745baad129d0e57ca84209c251d254be1a85a48f9143a6aa43bd6c758eb86cce2228a388b53bd343bcbc2dcc6854cc27c7b7290dce3e47c99497a431522e829ec14572484fd7ca7526bf)
(k 8 5 12 0x50cb744446889394cecb0d55bc5c35517444888e76ad7d6e57c429fa9d61a3c508370fbb7b95961f25aae4b71fa5648d72b2e6e5648d73a7c275264544884f3891af96584eb8452bf5860f9214cf5f0854e90da68cb7c94afb39d6f2f0d511ea144a5e07744ad44bd12e18692f147a4cc5157eafc4666e4457216ee70f6528e53e9aa45553374f8a6ab232dc30d3f65f1b2224bc9325f115c85088ebf66737131738a99287cd268657498d25fb470997ecbd7eeb)))
(k 8 5 11 0x2fc2e62232c32d3ab708d5a97e7e21442ccd7eab0fb275962e47ecbc378fd97be57e9307937449be57e0713da4d7213abf0f949ae5521ba3dc44e52756a9f055b2d6a82891214cb0854eaac9e222a7978e11ce9d13a54ae51e09f5aae42fa5ecb39c6c50855c452211ea14e83e522ab4bc39d6e39d3a24c73add528f1337389321a2fe4392b9e4e39c3da547987539a356a08d46d3f2dbcd529f5c8990a1449ec204e610cf62142190a7b3aa7c16d4219c9985b50cfd128711e4388f21d4221b595250a1561cd6e7ed1c79cbc40a0a55c9cee9d1e60aef34284f9cd1e13e284758ebf4dd43aa57eeb)))))
(br 141
(br 87
(k 7 5 11 0x8685484cc15c2f7908236868cc5505435222cdfabb0e62063216699112829341d5ba7946b2c9da4651de6465433ceba263594f84fd6a54c66222560a28cb516a910f34f8b529d1b151274893e29d1b231ce538f35b8a74de32eb11a22a9f22a8d8c8f35b9c2890b54c8c616a9918e3216dc25b8b516a892ec8b8c648d47465e6a7469ee1ab9)
(k 8 5 13 0x26e4454e44537222a7978a10a3449662261b114f92751ca73f42f85f439173f092a354610f192870572a3dcec31152ccdd958b525f237b84ac34829e40a6c3469c2f70979c6321baab12b0d8bc44ee26e4be471124a494a57ec5d4228c254619649998bf42fcfdcebb14346a4a8288916e618b152d472f13a465235d879b85468f868558de2ac4aa8de72b0a311eebaa93f089549bd6b1908a91991a45761c28f2472f05d3ca7d462ec5d9472f1ee9f5a9dc2dd562354e12a37aac978dea714e4a83ad170d38a7d6a2573349c91a1af75189f13f2b5496e2223c24eb54fbacbb1620e29f93a8c27e4e27448aec5d97c28d4e8fa1c15ceb922a51893a652e12ea34f88d8292925253cc5fa11a9712f0522a2622652f0d9391529c58a8c1cd32978ccbdeecb))
(br 139
(br 87
(br 73
(k 7 5 9 0x14b92b848c94b70c34fd1024c9fb431432f87b48519449ba2cc8921a44c7449d1241642225fa7b70afc44846c54469ec6e195463ed0d262631cb19073a2622a920a8a9156e8fa45486c14f68d4890d2a48294b24b3786a35d6b9)
(k 8 5 14 0xb95249c8bb97c34125708c77e9ec9282bc95728dadbec486324a492c65024c5126a972a30e13d89912570a056b1ed76b328e8889924e1455fd6e7f1192965092a35732f092b84b93d83db84495728d2bcfdf638422a8d5ca9e1a3ac1d68d5c846ae4736311a12170cfcf61728d2b893ae54efb98bcc1ec92a342652546c168e1532524b0dad8a5354799111f4a92051e4d9468d08d338889545ac6512155323c9ed4e07b4cb848c8991332570c357621a633848cc9c93b9c8ca621e4eb868539ce9fad44558e1cf5b5ad44a7a6e246b64fc737dd162252453bee721d7150c7ad95c56d8ea72ec4548a95d8e730209e54e10d3c94dd67b92a3573231fa1edf624e63bf68e0496c6b94691623546fb10a63bf4428c77ed1cae3f41ede627244a3546fb20a222553d9270ae19cf6fb2930546ae54e2cc90c9459bf57743))
(br 99
(k 7 5 13 0x8f4cca78897ed0c4bdcaa30a549c8d11e4699d62829597ed2423d126e875d4493d153779858a9c7b27697c55464e4f311a2442a68a5531a3c47937a2d4447aec468793da4e2447b0f6792ed1f4f918948f66e8e55452f93a9cbba184a448a46a747bec5c94e7ec645d9d60f28f29d73259f9510ab22d6b1914d4893729a9142c366711)
(k 8 5 14 0x46c456a4456e4bd274cc445222d5567712255a4d161ce4ea3c7388d49c148c9235389988f9cc342ad6b1948847a3553117584989d589f63ec732f152444a999a3d46b907ed2556498a1149a38a743112534f62527b908b94ea4c4bc7b50830a8686375273f2224551d86ccd16bf0f63ac999dc9ba4d1e11e5196f49ae452d245fb9c488bf16b4999c44a5828e77631274b2933352cbe3252c99cbc1ed1e59c45c22551925f494456e09123e7f430ce4896f2fc49a925249992cfcf6e12863ae4a378730b69fc8c4c8f27b126eb47a360a2654910ebf13a1531d599bc2866e28dd71913aaf89919e4a24d7e14b28e4b2f52b85fabb)))
(br 123
(br 140
(br 101
(k 8 5 12 0x129055245f3119989125c4bbee9e6f03cd6a5507b98a0439875518a4c55e68d93abc4a6621e68d133215788d24a992663ccf70d638989bb590f688d0d6a0f3311721fd348e8dd49ca49988d2d9f67551929186b50b54585a9ee1b4d3742a90a729292649ef948933144f3079ad4e5aca644849172a4d2e2c445926b918691127291622623546bce2b2f16a1ad221223da4d2e1ec871324450e7114e474c343ad44c91d59a5c9e1ca91286b549c2d48b10e973288148ccc49859a1c939584391ab5a589316a8d4bc54bf3f)
(k 8 5 13 0xa34f85488551a7d872723a61ccc21a913cc995c90d4c4a5a65772f25e2964aa11e6938f91734d9792b0a35cc9c2deb995bcc29a4f9f849aec49ae51f438ad241e74b08b1e75da1c565e494b9a6f1591848921a1c5423e4248c8d7623486891afc54798a1d74455e70db196c548f2455124c8549d4911951549d344996a5192f3cc46d0cb6132911e449d269b2712f24526246a624e873708da8897a8679a362b235cabc18f3728650d7231c3dd8e6eaf0b54dd4f5f918265caf90b92d533239792f01c546e172c8e7214f4327cf90854fc8c5a9257c851a9ab591ae64e4bc7cd3c4f92297925122e57cb1c2a5499292f5a8526d653d1f257cae6661733318e2ec9170a4f551225d8a75649163b942450e2ed4e10e22d4f3d4492e10e85046b849f495987084f1c50ea1246bb26e47646c73dad67f11))
(br 136
(k 8 5 16 0x8997ad48d13e204895a93f0b59fa249ba771554b0ca1a9a51529535121636d13ec38a8a94f6664fc5167f3715226cf73d91b1c5a857a368a5141633f97d551208d23d5228e87238aae44785ca3e9e25cf99789712a27ebf3312f2f4d83ca5c7c912c316a518b1a68957cae64f0d146978996388b24d86116c70f2bb6a85896c21e461e6b107996e474327d1491887a19e425e665d850cab2363a649ebe51a22a4b89727cbc51b0c0993d98646266919e5aac74d84592e7912e9913e51b0e4e1472912e57c61ca4a391aedc223415d1aaf11ea308d57839a358e385465f25e28e4e15f3bb1c6397d1b15093a185da2b49468af0999cd1ac72abe5724dd3353c2529f918fb9093c70897c8d46bb146b9133438c31cd1a8e8951e415d1aaf5cb1d5325)
(br 134
(k 7 5 10 0x4944991e3ce9e1736517259d5cab861a149f4792ccca38bb4982fa8c5cbce7665cac5789f09737cee6628aa79784ecaf5c9311acbe2b5f090b2c49a7e6632c4cad65e0858eccc9d9972ba8a6c2d53e5195513a51a7c2454e51cbd2624c469e55e294f925e1465a9deab4924a224a597ced86146790f22d4fb4c9ec49987150f297242a991551abd9727)
(br 130
(k 7 5 11 0x25409546ae6cb4303cabd9721494a189f4d93f7093f1439fa345ca7e2b2b04d9774308d5ca3c9fa485d91f435089b1e68d0f64688d5cd0d5e0bb468b970cfe561eca3146c31c231d1a0be8d57ae64b23)
(br 161
(k 7 5 11 0x5ca4c4d8a742c8c618b324f4b658b949ca915329498c332c6a07b439c44392361a149f3f11a2c451a350a1268d5d849a35728f1e6172236b331046ae6ba92d7c5198685054a8d721f2b90de8d2a5761bc37952bb07148946b94ea4e763941469b99526711629b1e68d11a4d9262e494cc5166f65cbc4bd7224c811e5361766f2055248d492b2a4cec28cb6af949ac8ee7524613e922e451d732798bcd1aaf)
(k 8 5 12 0x13b19627c8532e8e31c79cfe772b10a3ce7e24b3757c8c9b861ae662256aeae5e72f0af9d9370f930d0a3e479176b957c96461f3254c41e6af988d65f5f093948cb959372524fd7c2153ec3918934942055ec7051b2cf27cd465e9b03cc967629725a49250a33cd3f491464dc379453a930513e545245264bc51e62f346abd721224b8f33893c275722d2add2e632f131798a314b98bcd1aaf65c9c1cd1a7d826e46c79288f10e733cc97a8c28e4ac34292511a97cac495f6c30de1473b9289d97ae526a9))))))
(br 125
(br 87
(k 8 5 12 0x8d2dc538a529e42e111a5b84694eb9224a570d2c49439ae6a63f42256a731c3210b949d0e7f110f33d898d0c860f67cd35720489569ab9499312e45b538a1b2c49848be69ab99fc6408d2bae415d7311b78ac9733f58ce62348e94da2a7f110759283ac768655c3a9234346c5527371f22867b0e13d8a39895ca69e651ae6de0ae8b29a536427b075409f22e4f6a35389f9f2a6ae52624c658e15ca8e1a2aaf30f34687b28d034328648526bf16a4a93e4ed414689f4ecf223522cb075245e628d3e1e673155ab946754984994179a451ab98ac9c868889e53f4687b1321ad233f435c22a2afa87274fe321329387349e2b5b13f468a98a8409ed6aa7639192a488a3299057075338639e4ae73ad85b53a357323)
(br 136
(br 159
(k 7 5 9 0x4f89fa292f0894fcccb648ae44bd4e3cd3e2b67b22b335fad4a28457e821c8ab58c81ee462427b7993c3593d496661ed269f70893233332545565f5b15225e4fccdc3255fa5c27b33a9ab2564fd0d69294ea9a28f32b31911a2666b44aa57224a496324652542ccd7e232b912e6e8b91accc459256182a98c5b91a9d1ec7)
(k 8 5 13 0x1524e5732f0f92d88f0b69f5c96a172f9978dd0e116a71a8cbc1ba9f3c89f97ae5463f4790892aa4c354f937838956a2374f34f1297088c9c6a32f23221c8fa884cb854112538d465ebf4bccc4865632c1cd966f0b93aa3e664cc1ed2e3e497549bc91865c8c4ba143750a8f132871f2949c66655a8827caedd48c4d90d1ab19918cb7c88ed9438b55bb333c9455bc358209e455244c7631333ccd68b0918cb99d452f4f1861fa48c972a9ec0fcaa630553196c8b5387554426eee1cd0e7922cb6d5c4687958a14356be1bb5f2a4f23f99a3c1bb630d6658c32d9e48b538a90d6791e6cb99a7e6ec7))
(br 138
(k 8 5 11 0x116c718622d8e8f0b12de664954330e4ebf1ca538a919c44b951e2a4f99f82254ec711251a3c44cfd860a9acd1c58ccc112b1559254bc9d7e22c58a3c44cfc9f9364789d51b0c4788723cc6458f34bafe76850a94e93e5189d93a06f45bcd3f2713345cfd721724eca1a764e8b2321ee4e975fa4c7e98e4b919918fd25c91b1e6e12624b71485e68b07d99926971162748b32a8e4e22c1ee461ede6970f61ac8924d2e13a932333345a7e7ecb)
(br 134
(k 7 5 11 0x31c1e52e1473963a549388f638c71c2975fc944b91a25ca73c83e6be539e49b4789cc957e494358f3a791ec712abf9da144ec9d9384ec9d2a4643e53b27618978f69d1199783da764e8b0e29989f93a8d729318e2724bccc638e14bcdc499233dc9d3e1f28b0f20f299c65f2a304c93ae19983ca752393a5e5ecb)
(k 8 5 10 0xa6ae53315227d4613ea361899a5d7f270f316b4d93852afe669f8c31ca28cae30d2614abf99d96fe25ea31265a6669792a844592e0dec718625c9ebf428bf498639bc3cd8e3cc934bafeda242bf25ea312654ca9a4e422a7694fe669711e4cd275f8bf4fc7c9473c9399fac50ac7928bf11ea35ccec15666266e54883e5ab334b83ca24a3a5c25e672314e26291b1cf624c4b4bc9d3e0a6d0e424ee668b091242792ba99b9512172652445c923337ca8c53e42484f95466697978398933da5c45897ccd2e4f1236387b4ba7e7ecb)))))
(br 121
(br 134
(k 8 5 10 0x2947522225d971909724d3211ab55c954a7842cdd1a2157e658a0877a8b1c6391151c65727909570a7457829e8a8f3c857a6411e7da49e6a22948e94a792d6322bc796584e9dd5707988aaea319629cf211e7319629dd679a888f2d5158cb1c0f347a8a3211f3d0f622b41a3d45193eabd732312e2bc57a2453a6e350f2cb0cb6388b24d5eb94684ed96c713b6399628d72790659274b22b335ca2c20559658815654e2aab528e51c932d893a6c5572af8c8266aa970aad2e324843b4cabc4cd461135508da387b1bd4f4557ae4294219ec5c8e74757afdc32f)
(k 8 5 13 0x12e10cbecb040cbe3a1bcaa27c8ecbd16484a70918ac9d5f19196286bf9f89d32c2753e24d5e9fa5427e4e1e51b2b0639e4a282bcfe4aaf468af93c8d73050795c93d2a58e0f2a7758a30a254b1c51996152428b5c1d44929e58f199989f03cd7c7bb188f0f35f99b1e6e1334b8af5c91563c967e0a9a6ccc3f58f372da48d8e3ac13eb575cce9f510fd439322929f54854a7d723f42e53e0795c9ad1e8d11e2e53e27c8f39aa58e23b5123afd11d524895faa52f3f9588b24a278552322664a2c7373db853e9709729e32af13225ca4a7e7e5554d11b510994fa2c53abe320eb2aa7c4ad2e3ad3f3f58b1c2dc4cb1c63a2cde26e8b156459265f9f8b5246c70a9152431bd4412b2b5a8934ad533f1d64492a225521d495519e432e6616c6549a322a66e8b4f85194f5f12624c7b48e871957ae64f11))
(k 8 5 12 0x4649715e53d3f0e27512b50e7e875d96c8ca4493a4aa312f27e97659194957625c9fced63150bb28e9e4dd5e0f2a34d92f8c87104ea6416e8a7d3d8b151ae42652e0eaa34fb2e4f0d11988882a14c1c44978434e311a8ccc4fdfa4fe234363851a7ca693b4665e934142ad4b0f6e70714ea4d3f0d12597892aac538ab45d0c939f893152738f22dd17330953c916a34fc45722ae2256f0d20a16eb586a1482a844b93e2a52badc444e89f23b3b09d58a1425d625b8792dc434fc461b330f644488bf45c8f70545d0d7e49cd526725055245aabb12a13247965a199c4f91f3392ae4a895e9292f232b15d92b09d4fa5e77029c951aaf5cc5423d2a23d4e27e4e14e8cd3d760f28f07927cafa7d14146794fc9d7231c264a6af92c344fe725d84fc9c4785d98e7924b3f8893950d5e8d5cc1646eb)))))))))
(br 89
(br 137
(br 63
(br 97
(k 8 5 12 0x828de892361268b9d86b888490fd2365882cdd0f0b150e7665d7cb650ca1cc470a23092129b82db2ebe4ee1f1946a443cc8db55021972921e32d64879192767eb2c91c450e32c4ed9694d7d02672b256479c46ba54d09408591edca1292ca06434348ad440881458709946f1eea6116651c2710228b4b6597282296c464f61bc8ab10f7425e681428891233581f2f81f21a0408a93489251ef5342562650575884497502174b11a844a7dca5b65a742056a1e7491e6770c67990285468a5a34a18e146a4c379029b9ee2d419d6abf9fc451626e8d44488a2e3650c4951af32861c34b1fb3f33ccca5849b94639dc3c2b8813cc8793d0a88c6cb6a9)
(br 91
(k 8 5 14 0x9310e4fe2ad91f29113f4a53a47c2e8fd4982cc96833f6c9948d1f2384914a53a0873f2142c6aa9d11b4648a46e1a7ca45b215f2ba747cb654246cdc6f07150843bac11d4467e6375a2446e22509bc4591b2088b90e5984a3552d50ce49837a223baa4274ca13b3b87b6516174a90674289ea850ed975afc8484252acb1167744488895444f63b996890ee65a2291125658ff2231714b493da85c22542c8598288296455a4a251904292abf9ba3e8691f44435cce2f095888fcec31a773f1424fcf7172762c62e4ec92c5c47c9fc95626548c35b2223171494960a4749dc45258bac51ad3)
(br 101
(br 79
(k 6 5 10 0x396af231197991244482cc441697291cb5150abc48c90c9562102388772c83ba043bac45351163252da74828219f51210c8750a5c95a520c6499e882ac484957319f646514a2c841047b70cfdfed3)
(k 8 5 14 0x25c37bfc518979f8a3a5c8c409ca52ce58c89539472c643948750d24b246ce544a34458f93cca34685192472be50e142b51ec395468d448458639fd2445be43fe927c898bce13431217f8ff3cd3a21e3a48e131940b542448d8d84ab64de2935125637d2cd30571bc246baab8fa84c35a71f122424821d845212952350f3f91843cfc275420ae9da8cdc425224853a5b057218950f6912423ba74b6f7798bb1191ee7f231bc708899088aa3447d6f247058ad0c46c9444925254b27b041154b26fa4b4dfeb1292022a863ad99f8284ae9d05745942d99b8de27e2b11d2e90d2e15c839f20b1828dd766f1ca475332ea5e76095d46961c22c50f099faee460a18cbdc6aa8a23417d63199faedfe93))
(br 93
(br 73
(k 8 5 12 0x4342a6473f13f1b3511b2fd32c5c8b892b65c27b08d548d94c53312eff0ae545f24c5b21cb5f8cceeca2a243d091dd2e470721a0fea620f5f2bf510b73f339074a4a89539fa1ad90b1a8be4aa464a90de122331223f32b655e41dca0fc839549fb95372327084955f0f94d4e4617c70a32552522c5297086f54b95ff571051ba0e07f1d03f57c861e4cc5fa663f52541697658b9071051ed5e57e0f4b09ea1df2365495788784c3c438a2c5c87848b10827b03dac6930982cfe4743)
(k 7 5 11 0x286a510950a346a872a86864bc8c395193e44a522d910982ac6864fc956a8a1c2458d1450848b64d557d2c488e124ab1508912541564ab16cdbc2c5422c4b58c858a846aa93118481552ab16ccfe2e7b1572571b3781ee366f2c894b854a2367c9152ca3562ff0b21c5ca09738c244b9667e1ec2fdab3b0a9729099fc8c9a48c5194b3da46e122a248b207e5fc94aa46d22444a33eac5b287))
(k 7 5 14 0x52cf610f72a851641d2b14b839bc355168728a9d890ced621aa8b08952a4ad39f8891a69524294876a115f5320e354b1509846aa8e967b8b81be9628cf6d5142448eb1127b9ed46a513b8c884bac874bac5e613b2b0b64955f4b12b998b14acaf20e3d89557b66971706c88ca625915e9eb66ca1b34170c1c57bccb6070966be4ccdf07458af2228795ed93dced26bf)))))
(br 105
(br 79
(k 8 5 11 0x1f41f64ac946c47cde3e8eecb2c40ba7765a248f889a39210b28d0652da043ea2e456126120a8d8f68964abc649020ee8158840c4492b2cb114122b494687740b24c2444e545c1f5964944a8c5184cc963e112775b89f8ae484758892dc168e4366677242224998f9ed969d212292a303d9649eab24b176493a26ecb2dc86a573d24645cb78894745d23a6d24b09050fb25a4b2428e4a2fc550ee2964a45a48ab45d0319588611173d9173788b9bc3ba84b7771651285)
(br 61
(k 8 5 13 0x10a21ad9244cf3b1224cb9c8490da2850c26ae6c8d94e8283098699d23231562ad1624b23205464949191b9da8e1a25642c914750e928b8951177ea1445cb24351728886b64a59ccbe9133aaeb71767284104ad66ae454accc482fd14613b51b251628cb142d16922ae28d9277044a2c77a39252542fa44265629dabb2c4f46158a8642ff162225ca1dc22d33259086ca1a855ba2ebf1224853249490d1c996490d7384cb662eaf0af22c85508812c52a1fa852428b8c84ebfc274ae1dc3bc849eb70fd42afcaf448af24622dff213f5321dc3ba244c984af12a85648af15e990f72f95e3fc92ac5765bc65221224a84f5b88b2442f922b786cec25458a461b23025516e19292586c5db33f)
(br 55
(k 8 5 12 0xa98b8a5908774aca2c8562275ce4ace72ac3fce735b252e7d1438b8a58e9ce4a82d858c15774346d3a8101b2fd8ec5ce73386cd1c3f62f5f1416c8a973838b64256924d33c7d6e28ee7132ff0c94a9333b65a2c6c8cb95a1a27639c5c2a56f0d8e8b7256c97388eb644242accd926ca549758a144e8ab728e52a68a1055ba766209a8b5284bcec86a76b748c82d1c32e92ffa0825c928558888a1ab712e7fb2dce8915e25d9647c9dc356e32c4bb94496770d2bdce176a1997497f93b15ebb23e9dade2e8d)
(k 8 5 10 0x772762355e5fa8c214aba359611a5f1424ed965745842a341cd429909dd251a634b82a5928d24a6588b4963a990d648d9650c4eb2c96b13bbfc5152e4c889588a29ddfe13b4687d2364a57c345189da352e20516ff64b9c2c52210d48c7cbe2462f858c85fe9d3b8af8d93597c17ce2224853590d51ce6133253ec7d2e24a4145f0ae67a1a2c8d86b2f92523655e92857f88b1d68909632e928528a4363a7d8fa5d92ab0ae4750a21b1f27e574891a4453b0babf1ce0d73f428732bbfc39885132bf33c7d1620a9d0b131a148f8551c46ca74ba47c32c74734ca2c358c945851265528d13f8d8ff1fecb58a44eeb7))))
(br 91
(k 8 5 12 0x10d4dc1aceea915b3da742ae66911533597c869223553a3547754c7c2461a0be8f91f7faacd54e91f4dc6f549cc1ee768688907713287649ad5224c499dc3e51224d867b4e9222444488d35aa44a494c7daa9d39c3c3b91b17f334394a10f0f4983bd2c42a126a97c1dcd649c3c888e621c993bafd523649f1261cd3e850ba4293e24e1e2157e774e80cd274b13d22eb15350c9d9412973d8699e3e0996cd1dd64ec9d22e92996d922e738d906f54b24cf1f0d54e8e712586c75b2bf1370e2e72783710a7393d3aff9984c9949d90aa90428e2a964b6499cdc6aaac3b86593e6e55843921a4cdd52ff1322255210a6709d328aa771333bd04224ce3292586c747b6cafe7e0e76aa741246f1dc434ce3ba4d9239c24e433b6aaa48ea4a4c9259488c91590d0e7646c21e871d2764ee87152424363b2564b661e8b)
(br 84
(br 73
(k 7 5 12 0x8b1bc4fd431eea0a8753458758f345a1cee7111d228a2d94114ce2926b57c8daa810d63cce10af79954de02b3acaa6b3ba3435a1e5793b3e49dc76ca0d6672be4619cf37ba1441dfe5dd433fe7e3fdee41c3796c72892b969a13d8ed7caf9ad0e2244ec9652396563546b246205ab3d286e59d99e1ec31aa08a43c8d4343cff3890f3b83899cdebb)
(k 8 5 13 0x8b0971ceeb438b53b84388671275169907d4ca8613267919fe1aa7108d918bf3f1c2bf1464fe461021ad1b3b6a9dc06f92955f23f5118e848c952370b650ebb10773897252a0bccde2663e63e9fcec83b9d0e2145188ed448ecfdd647636872684bc7c51bfc2648d3b88d4b98c4682cc75b248c46a15fe20f2b11b42bfc4b88533cee1e48c9d9f26a99c459aaf31fe6ac6e3e870ff4b95e7990f43486bcc42bfe366f3587110e21e4a39c38a05aa990758cdb273a541d677102a38f8a373879bac8d9cd5e8d1c2959fe07ea355e6f1dde63fdce8b2bb241ac8d7b86b13b43d431b10f42a36f74380b56a4e88910a518799c428d54ea8628443e76418d97c17d4213b83c3cd6871fe3fd0f83a344dcce5bd2b292ff83a362246b879bd16c3))
(br 70
(br 93
(k 7 5 9 0x3e425e46e51ca22dfa0929712f23a3b2c48891125489199dc450f3f0971bd2624c6f50813d22871074b88b37a4e770f1ba6a90f4c824a8487a64de132245ba7b8b86124526af07b728e58d89fa644c9225912239ac48d8a2a65166f65806e59928e11c2cb458949c357729bd26ff)
(br 100
(br 87
(k 7 5 11 0x1232c32547c92c5c7988f9947db0c349182ac541ecab4594a4a49427def2945c3dbccbe21f253ed24398a4d0c3b8e7175a9438aa247e929659298d88b124eb3f50d4c86322e7325248de67b5195c94a1a4c5172770d3292957daa4ec309163ce3f492770d8a91525286bcdee93)
(k 8 5 11 0x10d107758858da7c2d8e6890e61ce450cb37965160e6950e70d4c8fd1cf0746d3e6b10906338be50a0c62b9c47e9ee3e24a711ee4ee1e45be4459c30d43873a3f0910af74fa8c8f8f3092876591507d2cc96e209f35b2d2a4ec83b9cf795884b9c84c7c3f63e545ce15471225968721e45cedf239c45c7c4c88f8fcc2cb0e2514faf306192b861a32c6584d3896230d643ce5206b659864a7d1467e93f8384fcfc7b9c261658ec659ce923f4a4a1af30612a84aea23795563250f93f6ae27d2383883ac6760e33f1fb4979a14919499481d956760d75f1bd0979c552697))
(k 8 5 13 0x24cf9509454cc7c7b8e71ce9321e3e1f23ce7e5f75a4417e3e47dfe0e74c97dd61331f4fd161dc5f7bad429645b9d23439237f81f512e54fa8c394c22488724c3f5f31f48875a7c436664cdc31f021dca91232b52f93f3f0be21b1f3990d46cde614c8f91cc1c4b6398fc8286b47dca9f2366f44a5c2d8993d87b47d0d355e621a6f0bc86c7c2d8fa0fa554c902572253eaf0ff3b887a4516077488449dc444d69f2dbdc87a2d6ac3)))
(br 112
(br 93
(k 7 5 11 0x3663b1722e16299a5c1436532222999e88e9b29925c88a7a91438973650515f2d9b29ec8d260d950a644b91d4c8d91ed228727cfc0af3f9d8931263712642490c44265b3253dcfe2ebf0a32b9622571b1233f3d9290fab10bf908ab965fa7b4992313f9194111b48ac50e651fa909bd96ff)
(br 75
(k 7 5 13 0x24c5888b107afcfd273b0e22acfa155121f49fbf4f303096a99d05560aa7d4fd2421b1d998359072daae7f3b3b88e9c483a54558fa1c52b256c87110f5741526c90dd9f8414934ec7c1ad121f49592926254449150f3fa09511571f06b0fb25558a3c7c894387d0d9869fa6549cfe3a4cc1c4928722447c88d1e363f47ec467e13325999f53ecb)
(k 8 5 13 0x870ab618c34e93c2749d932c955c7c4163e51c4ac7d2217dfe649cc1ca934e89588fa7cc24e9227709161a1c4894220423f2333a642465f6ca559208cc4532615f9ed6af71fe23e939984aa4c49827bcd0ed99f91b1dc659fa16b210ab7ba563e0aa950654984aa4cb6254499c5565f1325050e15438a54595593e7ed96484ce122129d5a81ee129d27cfd86121558a1c852699b944fcce12707a08ab0ab9fd0e3a27647c2a8ee938bcfcf6d95fa2c224b7a053e0449025b65a7d92224952041cb3b44a94448f610930a048988a7d7ea3)))
(br 126
(k 8 5 14 0x11908fc849fd25129727c285162049127421e7e879ae32c30777589d8e8af26230c7cf646c90c748bc45769927e08b3f4b897095474214ce389152f3f5590f05f879493e8cb378a4b2d0f38a4c287251273757c5d76177332969fc943795e8926447ce645ca1c3c22e7b44cfd16ab5fb64339172fc6587b5fcfc339159dc3c994588b27b1f08f9add69f5a818d3e6111647d0f439c4879e62770f4393e8911727cb621e1e815184850b1b282f32640c238a141c4aa892787d0fa710de39890c7490d06665510a476431b35aac224b24863a13b6595447e76857ca1c1aea641c57e932b2a6cb9f95723e4491f42d4e369f0452fd0a455212a899c7c4750f3f659054fa4d2e23f3d11b4bcfd372864967e24e82f31324fc7b8f88b0857ccf5273b0bf24c9f9f849bae6e9dc5d5ec9)
(br 140
(br 56
(k 8 5 14 0x970f32d8e54b872d7d469f0ab5a8ab8d946ff1ee276871eeab278d51322adeeb57f8ac926974fcfc16c21ccb0f488d511b06f19d270f6ad4c4fa1248b953a1fe21e7e8b15613d0e22c48912777f93ef70c21850b0f5ab0c1849f12130a656a224850d9214e75308142a7c559aa7990a1d6559cc7399c75bcd02774e8729841ee81618378ef3320ef755a747384e9dd115aa65163cceb1114856a994b84296c572528908544a95463dc395ee9d07fc546c9ee861b28783a2c4588b1f25b9da5d26bf0ee22291528309ec50cf6e516b1127e4fe46354186426f7fb2d3257cff24637a1e7fa1c0fdaa7c87b7f86ec3cafc1d173feca7bafd26bb)
(br 49
(k 7 5 9 0x7fad4589fe9113eeb0894fa8c48d322153eaf08787844c3d6ac31124c89f7585a8ae7b1029357827dca27e128951879926894b91d1fe4dde72b0a55195f470c320e9f3093b3acab4490f25d633312e57a4d0abf)
(k 8 5 14 0x17e2e87bafd0a932921ee3dd863f05dc3cc27b1ee41d1723b0f5d9dc43d075da5d3a1ec7b9538799c6f0f67f93ecb29a1cc5b928932f86f3bafc3786f1ee935fb643ba5d0ab112621cce1270f0f98e94a49d0c9dbccee2c46caace6364b5126af3d8bf274b56189daac5abfcaf15e4b8977ca7d96891d61f4974987d21e3dc90a256a7b5790f1ec9187c97cf635499b94fa935d84ba7caf1fe4fd2e87072ad4499ff21459bc48490ad5fe730ab50e7e27691cfdca2d421e7e8b1eeaf909ed96991563dd621268b3d85f1ad5e1564f1268b7f8cb4ecff2764cdce4a472ced263950f0f618931f4770770ee87588b53d9643dbe57691)))
(k 8 5 14 0x17e21d2aab0b63e5ee9310e1bc4fc37d4d12c94a8771ec758ab4863a67196734cad47f87b0ca77365323fd263dcff10f0f61a443ad32364772a67fc3d563dd2648cf71223d9271f0997bbfd961ee7b0e52d9ee9361a74067a9b0d3a3fd32354878649046cafcc25f11fa587fbdd7e879dcf646c524d9308bf88828afc274b25d3bccc848f96c86164c7d56444484f94cafc3e59243439172ac99186e515661a74de1ef2917ef91970906f999252433b87b54648878788b9dd0705f229ed7ed906f1f25d6193b2523d8de895fb95268b016e62e71ed120b57399c739fe571298f93b7c9ec1ceff20b0fa4865215f28764a8c3b8999f899378d91dc529114c9be2e111364973f2226f0d916b114cc8c22d7e1f27787ced0e41c2b2d54e8f98ec3c10f099f86f122771326187c8c3647b1b3655fc5d26bb)))))))))
(br 135
(br 157
(br 140
(k 8 5 16 0x932edaaa9177173e48d27ee51768885daa5f35918ea303ba75aa2dcc35483388b5d8774ecadf24ac83a96bad55cabf052c6cf6184e561c847288fb55f20e549b0c16a779f87b95aed0e07f7c9399fb0c2d8875d87f338b53e4e53dcad7e2a4a5518a530cb2987399097c2d48db96ae2fd1b1ca869f6a221ae52de5aa46b27e850926bf17f2b948c7186184716ac846c92119c8763ac457afd4a3fd43111a69ed1b5dcdc738b55087b0aba198e0935fd0d86e53e849afc49aec24ce24a552c32a810ec738a2490b654a19ca8cfc83c549f89d0ce839f62b592862a843b1ca3102bb2fa956349132121498f61dd0ed538915049a1c2366b9ea35aaa92c4aa4fcf91574f5aaa98e858be438c84a484389b5d9dc7a1ac5fa8d0a81528909ec588811ed2622c90c6d0ebb09ebe42d67b2133833a149343b0d22dd)
(br 134
(k 7 5 10 0xe730e2b490874a93761c6c28d2a618c955c73a8d1a24648e927124647c6f63a560f5f05192a3ddd63a2945198f5b958ac94b2b152529653669323838af10e4a962d9152c38dd448e8a94dc909c58619229642a8cde36b7)
(br 149
(br 63
(k 7 5 9 0x1772a2b10a1d2562550168be9549a2c163513d852622a1ac50e41c3662f4349afc588b1146872187b20f499f8fd28c455fb4345b2490a6e1caf91f226d2686274f63f5112429ba6c8614b43087a1a4d16c3)
(k 8 5 14 0x324455164e90e12a90923a4aac6aa1d8e22d931f09d324b61cb8122a3770e415875545a4c2d4d5458d58a8f957c49a7642bb2de2c435ad6c61ad160d9a1aac7290e364b1aacd67b03f35b0d8e4848ad44a1a2d9224c255054cb9c204936ebe44a8f98a89522af94eac5769b1562c50e41d1564883a2c266b2e520e4f4aa28d175f09ead6ae5260e1ed475135858b252620f15414589549ca0e1ba4d1be868b5da343b8ddac8b517e519c44990e31cde95838c30d52ed0e41c43916bb468e511a9549d662a116871169318e30c5aa2e7a911867d88861ad45d91549d0cb0a8ad590aa4649490a19468ba4b260a214c90aa2a522b5051a868b648552456a5f07b458264ce5563a567afd))
(k 7 5 11 0x87a1c8426c91296422d652c323a90c6c416362ec5fbe6522731b1f3290f9416463e6533d4a88b163591ce43aecac845a66b561ca45a8c90bbbbd441fcbb5aabf3d948bb126c30ce3f926275767b82c8e930706722e86475563549094683aa49ea9222cab90d0d92136ab1435585793d72d0cf6c7919290fe1fcb6a910526f21b0b26371f))))
(br 145
(br 93
(k 7 5 12 0x1093543de8a3547b9ece7571095894241622a30a15a8e7354be2434f22273db488cf52a1f284a8484c44d96e855294a9c2482905a9d1693431220aaf9a7929364af87382ac69307049a54255b31ba8c342a81568a3b0877ba6c9d3e84d9ce5796421eae57a5451563499c951294d59483da54244f62554343936b1475b20f6550aa8d25646c35320aa8d27a6a91a991ba1c52a7ba4d5325)
(br 100
(k 7 5 12 0x51521364e72724fe8a39e3a82c7c3dc9c8ab14705a1c7cbe1ef1d4acf446d2aafc3482a3e2d41552b290af15e853ec160e1ee54cad2120a7d3fc8290595d1687492664fe3e24c5887f2c69286a6c4da1b1d6c89346c6a8b149a34588958e88d9495173a6d2e47ca1a373f25246e7e1273f43cf48f94b11a5b4991f1419fa4e3a95548739c48f9cf1d518a90f7490933dc14185ce8e8e74291d46a8d5f25)
(k 8 5 10 0x1252564acf6a30a4ac4ab7b8f7afc1c474f628cab1ee7b30a6c44aa4559493653607e9527e58aac4d838aae7e84a1e3e2c46c91a7fa64af87b9f88d26d4a877bd0c2d9257b82973339ad4293257bb1d1a1624096cc71335a9622ad0939c92ca522674d843b752516b49048b756b1124a41492ca53a933f89307f3786b1fc2dcfc4952b33945274d0d59e8f792ca40e29b3f895c44d60934d849d2eaf252231b72a1d52c3)))
(br 149
(br 115
(k 7 5 10 0x2322c53a2449b5a9ac4895226d62930891c60e8b1624d92a5a82da4d5224c21ca4218fa2c4ab074b89345b244f4aa2049da9882949589dc0712aaa6a245a1e0e08ca04a2d25627713a6f0aa4452287a186112a2667a550a0d2dfa8ca2c82a74f6bb)
(br 97
(k 7 5 11 0xdd0874d81166f83d7cd62c4a6ab2536a70799843d7c1ecde5ad347e89da1c14ff490bf4e6522a74d2be3950f29338848829fd629d10e22d92a9a4a4c21e52205fa5350729a4a458d4e0f49999052a4829052e9526749a848c8b12ac5891a7f136c712149aa47e4141628952b1c41612b52121f642a937858a6c2c50f1b048a1e321ba915a83949ea150f1b549fc21e321168754a4eef11)
(k 8 5 12 0x159a1820c450ad90e27ea74379623f4892c50a8f88cccd1f0d5389be22123192325dd367b50db2c701f52e6f4d91b1434590abf293057eb245662208b4adb63e23f491fad912a5886a963638fc46861ab292b3071167cd0d935f04fcf71b5d84e9fb6317e5887bd15925088c9fa7b1926342a8c414f9a0855ac47ba158e4943dc147c92599a159343a4bfc7cab2948a8d64588a994c243767211a589bcab99b1c41559a1825563598d977095aed4c35551aaca612bb888f91fa2b2bba18992a9eca1922126bb5289cd0df250cf69524a528c91438daecfeb16c84596a0b12aa158e0ee9d13a22d4a494496df1958d4d767b09d29454d16c93f89d152c9499530b14ed7d7743192234c913abb58a8e9317)))
(br 141
(k 7 5 10 0xe512990a8421c94b96331112e4944bc7d0a50cfd1fa6f6c8f753458c4437a8586365110a14e992ab26472a421fb1f4aca56f530a90a6aa67ec9928bb2a5290bb9f94d1773f92c6542ff142444d91398ea9b435d84ab661a1322a542bb12a2543da64b15db664b17)
(k 8 5 13 0x27b4d088c956e83a1c1fef7949250f792d347eabe87bda6c4969a3dce543894c654215392ca692395cf4b10d2728891183c64e22fc83c544e907bb907a9c669216311162e51ce3fe929d92aac1bc3f8de93a1847562dd2aa43a44a4a8e323661a4fd497f9492932914645d15a4c64588b1a1929536932573aec26e3e4644fe4ac9a988cc8427e6329449cde3a0c652d343ba64c9232d59086ca2c8e992850ee2f12a9313daba92296234d045afe3a9992d4d6e434a1a7e152a1a1e831f08713250d0ed95d8872554964c95ce0bb1774b8cce4648a16a84eb556f3720a518e71ce51d459223ad9222d55bc962eeb)))))
(br 141
(br 127
(k 8 5 12 0x3f52e1fca312aa91fa9790b24aba12244fe25ca990b4c11a4152241652244829c454c9642d35b858b4e76770a97292546562156b1092c6556f76182b29590c7c23aa94acf413ba9a54a3a18a322e9569cc455d3e6986f549418e8a3486632564a144384cc951724ae512558c85a62a49293d496332113116325908ab4a5ef57618548712a677251164c87f5897c4a64a26494a3323162d32f9ec1f45d4c9054698c5889998921232b12a64a14a58c86ae6f5da84245ba2350a5d824a8d12323319fc0c6929fda69f4a8bb081928d33ba44709fd622467f11991aed0e2349f1766313e43a84254a9c7d16284fe2c4995d9bc7e85f5a8b57baae564a451b24e11659c8b19d8ab34e7b1f156698a3648b71223eb4d332504e9469f4a869a8d925a9ab31055a4458a9ae1928f7156c35a89fd64a694d408b553533316ac6642cb)
(br 123
(k 5 5 7 0x414c92a270bcc9490564aac0a99bc44949054eb2cfec3088ca56a454d90af82b85929f)
(br 121
(k 7 5 10 0x71548fd252b52f89b8de4644f65658c26ae852424dd224dd2154c44fec31fa3f64a988a307d54c95b21f42a52b5912a2352ee14144960a4964248453cfb259ebf63e1ec86c849f9467e87f82c955ec9)
(br 131
(br 74
(k 7 5 12 0xfe4b835a1d5295b242d49c93bb9c342a5c3256496c2ae129293b4ad1798a141469f708c61bc24a9e96dc2975592918c3fb84550731bd2e3f46f33aac0df1f4586f3fadea62ac970714393c7f03fb85ca6f9d8e191b2c648589fcc93d9172473d439230a89fe2ec9379250ff3125224b4ba3a2ee107f7083fb846fa9a46cb4fb64468de4a54709970c353eaf)
(k 8 5 13 0x30cbb23e47eba8d0d95dd2ca34146c9924ec5dc5d0d17677ac84f8e186b2546214c382dfc4e91f5485893f10ea96cd4427caf828a9152d943bf451cc48294b548a921ca36c86f0ca8ba7c919ed5ee16486cc642c5422c5b27f086c8cf6af5d858a758725162162bb438354fd3589e9710a4890e414874baacb78f95e52c6aa5d230b6b73f84bc7c3252e25cb52bd330d08b4c87f2de0a25c5aa249d88d509fd0ee53782ae7a24ae18f8a39483f67b1f82d4c94c8c5b9598c855ac41ad2e879f8919fca3246af3193d14628dc32b94d1d3ecb))
(k 7 5 11 0xa37e9b2c91fa868aac363e9f88fa7efd648d98ba1c0fd92cfc7ec7d92ab0fd659568884e5972b4960a2ac86a0ad39f92b4344c827ac93eb2d2582b4e8e1b2c98ba7c26e48c249286321d0a58c34495a705122215053b8ab51c549ad0e5f9f84aa0ad31121cd0a9d4f90d41486c5c9fa8e21ab10cb58a469a29f0d9d90d243258b8cb2252582b4c659fa2349db2c0659da467ad9868c982cdcfeb7)))))
(br 123
(br 145
(br 93
(k 7 5 12 0x16a92c444dc059a2d0d23258888cd0c48c95427b119888709a658e3311122286b54ca84f61ed114242c6920b1a4d161288b849091548aa42c62a24623194997c3e8911ba8d24a48450d266ee13dabc524f61025f091709ed26ff)
(k 8 5 15 0x518a195ca54d8a914a5b14a296567f7991f0772151ab11f219c9a7f87f3654a9b439430877ca247ca3edd06192830c9622d91094951a8ca0a34c56d22771f28ca15fe12b511b2a494d8c97ca494d8c9b3259fac46c9fe14af911a72c9407172d0df234e4a3f095184e252e325f8f9254c49b46417d1a7d073129258fd0d5e993d85243b9f50aff1624660e4544da32857c8b11fe3ed240f695a4b4c9b92c7d56c7058a87154167e7f8a356c45686f98f85ac24a18ae50d513dc144ae8614ba4d0e0b299891f11f95ca48f8a8cae5247cf99ea54b284f88157d460a20a95d46534983b249fa962951138816d6aa1142ff1fe4fa6e6e5951513f88b941093dcfe86b5a482930526dff43988b583915286535571122223288a448ca2210affa4a3562c707f9f848c55ca9d2964daa64ac3))
(br 149
(k 8 5 12 0x1cc5ac650720e8cafc828286531f83a7c08b3dc657e215493647097f074fd1c4153222b1f8c815c7b5a97d1a3651f2326cac4fe1292974750d1b3f151588cb2546ca969e7f638a910a8d1c221b474697c416531f0c2588525534746851ac50da792925e3e7f6487b2122127b5ab842fa6e4985adac8aa950a3763e214499294f96315a4c644caa41ba9d5889d499492d44288552a8cf67f5fbcca1864d14aa8e194ce41ee524e47cca4e226449ca5196ed0e3e50c28dc3212870907d176e192c669227e4296a494b59b8912742867e1cc7792a14b555c6596ff)
(k 8 5 12 0x4a6d24656a7f1261f471438b59bc7c4a62a32e3221aa9aac466a61fc9b27294a043f8c926cee8d20a949ee93438fb4c2d4a98ea921435b32e4225c08b70ad69224ca98aca4a2850b2db225c99468c37088b54c948a93f26e5343838992d4a9088ad5c27b2ac095459fe0a2ae52c91218c8444fe5b03893d1620a5b3fcde86cb8fbcc49492c463e435114f95323e92c75fe464435194ea4c8cd248cd0c16a850b54f85a9857e718cc1ca28bf2b75186843cdc49afc9b1ca5a8b538aae331107346886d245893f48c45ca4643fa6ca4b953a2aea4a343966e83b855325618398d30f934c9b11142465f3538faac1c556234be1632513f8c84fe329172a1c465225aa13293fb0d9733)))
(br 127
(br 105
(br 157
(k 8 5 14 0x9b1ece29f89913a7b65c8410a7d58a7e1f4489369f9de432512972844885bfab6fd50e923f44c9932509d5892f6390c7c1057ec863e2153f0eea6c86622aca924217e992b97612ab7324ff5312a0fec951a34264a33d8909ec7f5083dcfcee2934542ac64b1715945c72d0428d621dcac9ed8e20ac90cb3786fa2ac4fe14637ac6c65041be0aa5b7d2441473a8e92fd8f8416ca225ca0c9519feba224a4b2482d06df4398813a4dd7cfab14a42554690842d1562c90775baa64b1517e294529ee422fd3f14b21a9949454a36e8659dc6f27a810ae378913bc848b8b3c967e122528a11dd679fc9643791023bb756319)
(k 8 5 14 0x8b5ba143263a4e62e28643312b28e921ad890946c97ec7c253495f8a99084ccf42142aa64a99ecfe3b251923ba3e1629ec7cfa0fab115246562851564e4b113d9ca64f71f20a3f9462ac8bca63e1ecabaac99a6228e8aabdacab8f73f4284da5ca373b243d8589f5cebb92840a8c51a14193310e14151a5fb09fc910912ee7e41642510a3414e7a48455633f0c982d264a7d65c8c2dd0a12517d62c78f8a4b1d1913a134e542c945150b053b91f0c992a14de102a31bc2bb1d3622e8c91a5085fcccef4917e255c28282badeb60fda4c15571f4582c4e71f16e20a58c7ce63b891a54df490873f65832cbf9bade570a18bd1c3952249459272996389912963d6d7e518b14655722f3929329ac8266bacb9e92945494d160b1f3d9170be92c14a10ee50a2c4151f215929b09fb26524a52382b2cff43))
(br 93
(k 8 5 12 0x12e5888142517491fb3127f1d23a7ec949988d4fe3a24b3f8ccac2a884c1d5228c4388751ac6332313a1fb498384cb944c89d4d9c2b1928909ec9d41c3da7e7291939499a329d58c96560fe3dac49d3942a5ca4bc1e46a107ea5e2a354af953251254ec76ae2a4fd8384e5498ba12e113f58c6418692524a6ccc58e8a73abe5d1faaf8e557dce1fb5fa4ce64b07958b10b192c741fd631924284a0a4164a27292d5d2b8c9ec729194b858d5cff0791a4c458b19f9fa13ae190a2a14958ce445a93152be9b83d91d3b211222bed5908932bf2158cfe322c42ace51d3f44ea12e11aa1374cd4e425183d892a4cfe5251b3f58c665621d3f0552451549921132408feb1102a36ac64292b19289d82b8646cb)
(br 153
(k 7 5 11 0x12127a54cfd091ca5589eb9536c71520b146aac9b429214a4fe4742de2a15715a4afd2145b0c8f9094b91f6391f1fa4ea12970f98ba3e509fc7e45c4a8935fc7c2ae120ae8b6e83bc2692c72e61869b379fe8615938c24426a6aca2c70a820a99e98f09acd24ac8acce52a1aa8b116c7a4c5c3867a13afd0c342aa57e73c960e1aaa909f4969245afd472b)
(br 99
(k 8 5 15 0x121152272874bc244d929a1b940f6bf4c88d55a2c2a64a2c5058489b1622527babd0dcb231435fa0a505ca4e45fd0d16286b54e4be3f6b6465ba2ac559cb3914156ce2465ba8bbd858d5c928b1abb964650c2c60e51828ce28945872ce464a328b27325bd858c643f60b259fcacad8a308d58b96f61fe7f23a491917ea31aa1331fa2decf3125bd97b91b9425c549ba6b21907121afbcd173f9d9dc193492a68a908a32566b0a3959e608db1bf4c2c906f1ecf37ea32894592323f3926c0b192c8e2b437281dd56f348c4ec9289dac633233d9fc0fd649532522de641d192428ccee566b9fa142569d923218c92309cac559aacac2ad2259c7f4a94621c951bc8fc6563438488108ea3443c64de994586b0d61ad0e910d69507b48cfed512a43a64439254a87f2571d4551a2149922a10eea918cac67ecb)
(k 7 5 9 0x13b48c4564648e420324c67f7cc8e12cb1212a4e70e73db2656484931933b24a4ae424866f49798911fc356329bc842044cc66421933743ad5962767ec1c55cff2320a4c44cc9642163154169222afd42bcd2f3f)))))
(br 131
(br 146
(br 165
(br 87
(k 6 5 11 0x4d94708d45ea2c94f91741482b2526eb08124d7641451b9d9224c6caec5d9268d20a8b9fc82d3ea228e321ec49b25c21929354c8c3b8f61dc6f2188cafd2618ed907b5fc6451b245faa4fef3)
(k 8 5 13 0x9d85b90e4f9fb2c8b8f94c849b65c2bf2321ad6d4667e2dd2207d4fb2c4cafd3aeb11a11a7d4f951385922948bbf44f9e6e15fa8c3cdb26585faae660c9268951fc8c4d9faab8fb1c8c88724c8bbf57ebb0eb5b89db24bb4389318f238f8b71c22b9f2875f8c737aa428a81af86f51562708a5149a892b9f964e19c8f30879dcfc9dc5c276469d838676bf2dd263227c1167e87176b128a276461f68217ea3708851159dcfc9d58d2427f5f5456228dc30d061a48799868222f51588a324c49afdc2956c8930e24ad44544aa4db1c7988733a8d9215f9dc64c922e3650e8b17e9d7c86aa2c469f45ba4451887204955fb85527f))
(br 153
(k 8 5 11 0x4ad3ea311973aec25d0e545965b89f959fc5b857738c94289d9dc43a5d6232c4291a2a52ac7378b713b43a5c659623950f233f89d1fc2a8eb6ca5c4bac41b27d65a8d3f670a922ee22ad222469a2934518685888bb14965c7e761c31f0c78f93e55177511462658e5db96473d0853946c9856e394d970830d52a117637b66aa2ee323845d9f4214e53e8e44ab645d91699186a9888a90d97e8a3709532b1cebb9487f1328b186a91774e4fa28d4a72a7f1938676bf)
(k 8 5 13 0xe529e8f8469f53e385932310e5f93f2b0a3152bf07b5fd15e63852914745147570e151a52abb2646af052afc6cac68a162528d95f858d446cc5cff2bb7858858d8d3d9cc8e3ec71ce24ebe45d5f1175888ba65fa54afe5602ab65629cd5c24d2a55d36a2abe46bb09d4b8a351464a4c64b9c325cf1757839d5ec91fa155932b4f87ecf63e27c4389d3fadca38b79d8438e7a895656c95fbac38622046dd632bb588bf31d860c9429059db9c9e992ab0e7438e6bf758ab12627cd6970659ad2f5357c4893a45adc9e8a492b3d324bf4b83dafd5ee113d1b28baf8a14b97e32c4bb2425c7d5892ad9a98972fc2fd6f059d9fc388c34a57ea97987eb9c468bb438a979a5c5050a70888a1cc354afc4e8c93f52e9f070ac458a1e764f454d54589295fd44416775f799fe573f)))
(br 101
(br 145
(k 7 5 10 0xc72ec47d8e51976e52664cd2e28d3e2ed5f51212395511465d8553963f339e8c718ed5588bba5c645183dd2c6757b845d8224fa6307d318709c4768751909232bb5889f28c88a1ce11c246576b117624c9f72cf66627cc713e3dabc578e10ee7cd46624d1aa12b512350e2575149aee967f)
(br 149
(k 6 5 9 0x9731c63b949f9469f18e6f18e21ca34fd4428d3e9d851ca49ecec63c163efd27e3787d51b843799255d1f4fd262233f10ee10c61428db786391d63517989d0ca408d92aa2216d3b5f0d975cfd3e7f)
(k 8 5 15 0x3fd1c638729bcfe097439fe7e57cec9d949868c92ad2a29f4b4388b2633f2ac2567f3b7eccc3e46aa9f4b086d7cfe0fed51cb599fa1c43a8e76072be6a63e4e59d89f51851977492aaf9588c31225dc450f4f2229e85db9cab58cfe67191164552a9e8af22b571763cd162d4a0c552b3f9d8b516f1508a9f53ea316e5269e355092fa959fd66672913f8ca8222e8e15e86aa745156116950d64a8a132cf52e5bcfde6464410ab488ab7088b5bc44558ab12e55d4dc34199833882438679eab219c4f73a7e8b0b51598cc34aeeb0cec72bc558ab46864ccd0e21c5ac44a4a5223523459e8c782a5c5891a39413dce5743a8e771f)))
(br 74
(br 145
(k 6 5 9 0x4ec9f13e27b1f99a5c2161242696426667f0a99987b072ce4f73b8f9090729b2a52d9bc546962973b8f9ecfec72ae24e964f4d9a789b1267f1cd5ebb)
(br 149
(br 164
(k 7 5 11 0x1ab333aca31316cbf43d9539984fcccd951b84a91164cd263954a1e6eb589fc4a5154b8eb14715a884bad53b277159fb248485fd45621175f5bcde2347f4244688d296233f799113f4889fa6f27e4fe7645c7d56c7054c55ce444d93f4a95f8af8a59f89fa4cd98acec295b257c18612bf58c5cfebb)
(k 8 5 13 0x22e223cdb215676c71263cc54663176c858b64f31118b86cac526bb22ec9af9fc73884a5339888e70a973d462a2a4296773986830aec649513f4f6851fae70f639c7b4c8bb49b66621b2e11c23e613119eafc8b8d970897424aa89728e2b5164a7c8493b9ca524249dce529269094a49dce4e2424e1212395c24d1c2265522c4933f9667a1cf293644cd16e19892920b3f1f3096489fcec7eafd8e4cc1f30924c84a263f3926684cc62e4ece709f51ca473864a8d3e2ec498977386395676c946cc62a27c9cbac45cfe2ad15af84daae3ec71ca2948bc257ebb1c26a90a424c744cf6236d))
(k 8 5 12 0x8d0fe2ddce3251b3b1534d8c94553e2bcd92442dcecff170fda5a625268e51ca393efa31d163f50d1fb3110e1622c6b25922264a1e2b491fb3d9dc7c4293f0f6c76c8af1b315045a1eb33f8b8bf1c34107f5f8925b9173d4c415475a1e9227ec998c563e15f1715e2af4363c546389722d562a515386773f94bcc3f67621b3b16e50c43956b7a38b73f45fa1e77498a8fd27e9f19224d1fa58c92d9fe2e294588b16c8bf3f5261fabf73c54a587f3f42948173963155fc5d7733)))
(br 56
(br 164
(k 8 5 12 0x364971873311564bac425ce3faec0b51de2aeb6493b1fd774b1920eb33b24fe4fa8c88843a5c84a8de61cf3b1479c887146e79dc7dd63f5390c7a28529867f29157090a5308529ed8e51509a5c5c6a947a88aed1d59ab8b51cee59c94728f5d0c3a89c33b14a42d667f1112624d162d49fa2ce56a8a97393f159594745c8bdf455a8e88d441fe2e55a84354e54386ad4d2631d568b1199daa688bac5291139526bb16a30884942b588b0e66bf08fa148fad5e60c35a8c94bcfc64b1e5627cc913f171932b758468c93fb1e4705)
(k 8 5 12 0x849872b1091531764bacbb22a50519ae85d916e754cfc152102b598bad924647f5dd2c0f943c25921413e50e3db24fe39d1f4fa8c9491f64833a8c1373164b1d0272c1439e7227ce78a84fbac9caa251e1357889092b315999090eba29099fa67411ce204f98ba764edd7398f84fcac559e6c70c288aec51a2f33948c90c25908551a04e513f949f21268b708a3799d71f0a35da7e3651f146bb99c5e6218f3127eeb22e1d7539f89fca5527c9cb3b14630ea6186b55489f30eba72cce32bf0f99d93f31c9fa0af38f91528cb289327e2abf998a2a832312e51a7263c7e1a29645947998bf0c9acc34e59dc54498c7798a30d9af9fdd7172b251825e7ec979c7c4b909518935dc8e637f))
(br 29
(k 7 5 11 0x3cc4f91ac90a3abde62fc57946c99da045f857afe7e09f64a14325368175c5c5a98e28ca90de559f4518a32fd5e8179ca458915648fd14a10a870a54fd0e6b9dc657e0fa152815fb9ca59621262d4a58ca057f175d8e71c24248554afc37b1d87330215628d638974f85d8c92ee662c482b243e93ad9a5d3c0dec73649da594babd7cff23)
(br 145
(k 6 5 10 0x971ca848214f6c92053654b1c4cd8e6f20a425524098e25282898d2e9f51649fc3254631c1c34b103513db260aaf)
(k 8 5 12 0x1c27f08952933708c354afc30d5220b4338421473cf50ea927879d64a0cecff3f13f5488d2a4e15aca45b8af12e31e0b3f7988122442b24468de394fe8718e324fea39d8b531c28c8b548a3468a940bce5252c5d8977ec142358e6f081798bb276c9469fc39dfa5490a2a502bf95837aa4c9186852774b28c4247f0ab459be8e0fe45ade76428a940afe67151462a6810c9a99aa7f758bf18eab948b10acc56963245da1c3851705b79fc638355171514709a5afe5624c5dc24a34fc8a94784854b9cd5458a95dafe67170ab458934b9462a449957531537e9ecb1428a94084ed2f3f648b10ce4fe7645aad8e13b8aabc2fd2e45cfde624c28e2efd1923cd4a7f093549628515622b3b648a95fa05d71f)))))))
(br 121
(br 143
(k 8 5 12 0x8690d5f82049b64d260a4142060ac910d9dafe2a354a48e19d9ec2047d4d9aa434e106f9da7afd3db24325fa27c4fa04264de7b70b2e424851101f642cb9ec36aeaf24251521458995f8a91158cb2e1a13d4fafc8bb25faeb24224d255f93b1161ed935923abf8a84852627dfa972bc10ee14b8873f4b79ba2c4f9523f44fa76e14b86e8f609932ced265757afe2208b2bb24b7055648452349089343a65964944aafc1feb2cb5793d24b212548d024a1d2ecb45b861a2bc1c6864b822caefd57b260b3f)
(br 139
(k 6 5 8 0x21a6cb245261236592a30485fa7f64bac5887b7e9212643acfe84ac6224fc22cde52c3da54fefd6cb1c3554614a7f1bd2a10d23662a36490d0559290da59ed7eaf)
(br 145
(k 7 5 10 0x10d3844351a21a6b5596c84a0a4850d4168e9fabc908a0b859649a0a436125183f89fc94f705152a7aae9fc355ec90de2134f20b3f04496c82b2cee243193dabe8e105a5882a64de50cf6af0aa54886d6d5f4f07b579533f2b8a5212b1086cf52a43509588589f60b3f15e20a2bcac426867b9fdec294fa2bd5211a7d82d2cfec7)
(br 159
(k 8 5 11 0x1dc7ea4c84b244753e1dd3a2648754afc132b57e8b510a6b4688510a3baa57ec7162648c94986b1114cafd524441f5571d27c5fa4c4757e2d50e4f9adfa971114982d67b111921aea30d0d705468b57e886a75c215285055b0dc3471ac3b8d96495c9e8b0bf3b9314751a1c2c924246aa61a27b1d4dc639299bd5c58d2408e31a063a21c7b4a8c750562cb848b121b3d0b1a48b14ed868d8289f1b24fa545a92e8712ab10957e96b3730c52875d442d959a4a4b4358b1c9294a212b14b8c35a8c354afe227f)
(k 7 5 11 0x9f4349d06b1ab475fc24868a4a7e123654f64d2c2753e1b3510fda090955562474b1546bf371b22746358d3cfe20a849fd9221c5495442a0a7ea74a389f0feb15088cac69250d512c623095fbac2acfa2c53228c5ac450e1962657f4f434aa41486cdc8c864c551a9b8c329475cdcff5f4582c53788afc2683fd5c2656b518887f65d3e12c7)))))
(br 117
(br 139
(br 146
(k 7 5 10 0x2a50d41486822dfa55be6422be0a53043d2daa2968ccfc5093240abd762bc98a77050933591f43bf592671261b29d4f9391fa69c843266e4149569cec6c9aa08d7ececd964d2cfeb70e74147393e1a685204c615f3b34c9da3f4b8ebf592a3)
(k 8 5 15 0x14a69c3431e3ea290b092328fc4464c14214e226e7f1ccca19248bf4aa39c8cc7d1184a1c47c932f884cdc6ca22d326e64a4cfe828fd162850b18fc44116fd8fb250e03363a1c31c3f5f3211a6b18f97c6493f57c9cb25267fbf94c0c24ddb2933298e415921934908598abc3e5931f4d85dac421563098c83fac42563e5260ac96991f136951198fac48c8af4a8a143be5aa1363f92b43d7c4663eab095d7cfebb07f58b4e220af8ea551911d8faac2148923aa5ad50ec97e99c285095d8235a6fd14baf8555a73b7e94b058d1495a5b4e13392121a7099c84f89fa4b4dfb2b0e7848a4a7e0a4843bc25ab3164a8c4983b8b19fb4c3550d998d598a753e284589096ac64526a6236728889d245b30d109415a64ed53a685d6acc4feb7))
(k 8 5 12 0x1a70d12a12b157c869a54a586c74389360919ca55211033d0d933afd162c5a7110634355e265a64e458d249e916a4d0c45c3557470a1afe5614943afe222445093b1d464a19435faa4698ee28cfa51d022fd562a4acd0c548a3a1d050f49848a92c49284e5474384b24849094e48ca4562cb7c854afc1ad324649ca22d358b2e1ae715524e4a14b371523f8eebf09d3b91aaba189717e8b24c45aae2211657b2c4a92692aa4588b18889114b5aa644ea4c28d22e765c6455b4e1a2962248ea5556c7081518a928c1ce71a4a428b43b25fb3b))
(br 143
(k 8 5 12 0xfd2aa647b21a1edfac907b21d6a21d09064bf56b591fa265cb3d99b2c7e93d276fd658fd4248c88b7e8fd4a91911145bf67acb99a5c50e1239450df27119222e7afd043b951a454f97ed2d96a31621466513f35a55920b758cfe224ac9d90a4ec5bd6e8a24596b103eced96a39c83268a1f46f1dc6cdd676b1136919564ecd9116c9afd2e4a0955bca44aa6422ea39ca86c922ea5949918cb888ab0ee9128e86b1848149a5c5d46c97e8489293dd0c274913bac425d1a4c9092748aa12a358b2e0ad3)
(k 7 5 11 0x2ec9f2bc494204ceb15d88ca8d3e1932557c54ab92221c4fd35461a6a31465d949a2d3ca692aafa58af1aa05b6aaee7eb18cc249e93d163250874c9615488aac6333f5d919518953255e27c57d5c58d3c27d4f5194f4fc5158d34649973b69c34125a5abd2b64850e966729636656b10458f6fd3087ba59192868cbf666bf2bd7608d92ac4928af28cd628d438489f7eb25a717))))))))))
(br 99
(br 121
(br 101
(br 79
(br 60
(k 7 5 11 0x247050ae35c344ad73110ab92a0a5150588a1a12e4ce0f252228283ecf487230aa0b2553d925445b32b3fd44928aa1566e4352b0553dc9562d31214ae22fd27a2e45cbac53e9b3392891ae60a15458d242e6ab2b1212a89526f055cc96224cd312632b1418387b4a8d54be9b532570584c9c8882fa16b221492ae5d615425f53a6c25ab19)
(br 66
(k 4 5 7 0x41cbe8cac49887d22c4ab4e2a1ee322560ed9)
(k 8 5 13 0x15b081224b72f097c151a6324e34d21ad9ec0955c9ec699fa7d2187d1bc87086c84fa4394e664f46acdc94cbc2e5099e8849f52999c9c3087b5c90d2344862ad93ecfcd69709bc64a6c9cba49cc541656119448aacadd72f17226475a04bb272b94e103251133721a629293ae3253cbc2067a2258a3ad4f2735837c1d0d1254662a6ac848c927b5884cbe5257c5ccf432b167e6b2329791117cc59fa1e668b0b605b58abb4f2424866357319052423ed5e5222c84bfc4560a1d61221ea34f9591953c5669f29999052326520a9729a45897849fb2b13383a124252a2570958d2457c864e4243eb64459292090909992ac4aa7b12145a266e1f48e9d6892044c8eb40844c550da5899aca1c938431ec8ad65b295123868654363a8a85b10265a893d1b24c9ee4ab121a1f62a3547e9a7294583d8fad92229992c867e7f)))
(br 76
(k 8 5 13 0x1a70513fb0a5203fcfd2b3d93c249f93d919231454feab27838afa7f3d95c446988b3f845cfe223fc0bb3f5a9fd0e4ddf71d0879fa0a3ac93cac7b9024f55e3dcff3f8888d25e25e4e4bc97c9e7e2f83c94438950f7b1c960e1a72f13d4ac9e1248d2782cc4494aa7b86aa1e561eeb52aa10eff6acad021ee50ceb40ad6bb190ae3787bcc4e21d67f9b87121c3c9bc1e646af2460e2875a9fea207f43ad6330d09513f8ead475c94fe263059388b0eb07b3fcfe4b1124b0569891ad498b563321)
(k 8 5 12 0x7ea548c921a086ca5496454743de5634d2a107a9ca47b48d3c2451d1dc489ec8e8793da9e461fa95232911197ba3656ff06b428f24a92b43888b64224811e67a8d10d5aa44bf3f07f485ee25e4ac9e0e49c7b9ec878483f92f93c242f91b194091d0ee3f98a14f2f93c24468ab9f8f7a4c544b9162065e4250f194489512a25425e6b4687b3fa5e9325095a487f4fd4d93c24425214bc64f2d503dc8c3990e90cadfe22a8ea3462a1c3c9254897e7e02f9e646ff1a64494b10ad33583f3dcbc7591a3d88d224449ecf249c3eabf23319fd4eb1)))
(br 87
(br 61
(k 8 5 13 0x14e5fc5c3fa461fd5b94c1c0ff0764c944965e52e4e3549912352cfe799f8d5132bf8b9231eeadca44c8c53cbec7b94f191239f9ef25b896456cadd0e5252e4a232a74965e50cd39385fc5449e625f20a264ae4445fbecff259f898d6c3ca9d118ba048a95b949292529e97cb99188b94f2927b237d814ec940c543ac62bde132315b2fc8a4269b1798848ad4a714e818cd747b91a41ca5c95318b94b34e4e3dc7bc1d059189e87f424f2d524e56e462133169a7e9a1fcf728c28d27849e43f88929889ada7c10cbf4488297cf24147935502a52d9250d391c14469430fcfe235470764d2444972224a4a469291748d252d9e54a4c823e4b2f64c347d84cbee2e3ec8692511f0d97b25a624b2f7e94b4c49e82ab243fc5e4afb938a5132b53563321)
(k 8 5 12 0x3f932079929fc469053fa2ec97584c6424aa244493327398979053ed028f1124088d3fa94255277da7cb6d3107112c5ad8911e441cf28d1ee3de4a3261a3160f5b9d8fd1a6811128d2949f7da8c3f892a7e7e1ef1516f37ca68614f291f698a8c379257e8a1a534b46a547d9318c93f51dfb218b8fb29652c41e827f29c6a7927690a9629ee628f732d91727df6a307f8392198c148394a6aa564e12af720e3dca54546a3b1197591521a8abde7614e7910dc5e048c909bf9d7532987bc54524aeeba1d7c839098c9412d84ac3450e2a62bde77730839446c94ea5469070a78bc358a51c5c94a294b6f721aa78cd2e5e8b))
(br 108
(br 69
(k 8 5 13 0xd32972f10f4317290cac10b3f486622549293f4a94527d4b291450fe7b0f6a5b08294f67fa1c85f64a427e969792f4ac942543f9ee4b3f7ec5c50e2e23c99a433713711f4390c5c4c95922450e42a53f892cf5214fcfdf61a72127a90d34909552e4951acfe57112622e92b7f92b4bc970a7a6ad2854f93b4cc87266f7137a5d343088748d74979ff4907fa192f2932b4edff2152c644a83ea22f7222929e44454b433f92f1ee4a5439ec451a214aea92a58cc1c21d2a2264248490cc63a25450e6234e66ff10e7d87b12afd0d4bf3f55812aa1cc5ff410fd9f9317f9ed9246498beca320e20f499587fa1e629546883cad3324a496433f4f93127c988a74f8d65f15)
(br 85
(k 7 5 10 0x99244889157ea54a9a2e4508a34e431d22a889a60f753a24918cd3c8c919889237b9193f48c8954864b119384a9ec7ea14a284acadfad305f1acf6465120ab21989e62e9f11546891a86266431d0854cd2169c5e624c446c76564c42154f23242295217bcae32ff0fd4ad2a24e7b92843a162a1ec3d9e62e23490cc4486631726290c75fe1fb152443a91122f313c8d4bf3f)
(br 61
(k 8 5 13 0x52c944f64f074644b88d58c543f87d4b92f8a9110979fc542d83ca3cca1f69325588fb0892dcac98a0f49454852560f27fa58d37b9d43e90a3dcea07f4385b95bf42dc1e93254f9647f90e29dee11a4b986ba49492a5d921539e9540fa434bcfc1f632f70f738a4ad34f9141564a13f7fca43c9a649cd358c962e49c2d9599393d7ecfe2208697246d38aa54928b1c962e8892f0a77d88ba7efb3fa3e864f47d94b2f9159dcc458d4b29c95a61f4454be1e64a9f1a67b9124ecfb3ca963321)
(k 8 5 11 0x7ea7c464fa54a3c889f6870fd14b197f8614f81ad2eff2590723a8d22efd012c4496c66a5a4c646a7923a8891113f0754a32f71624c84493273117378c67f7d846c544690a3c922a53588911b1510ab11fe2fa942456277518979cc1fce71103fdccc73b1fe29437a7f11959ac3593f4551a4fc4ee42ff58bed2e4842551a2565e235f7150fb4cc451e1118a9cc1fdfa26e9f9fe225b07f3987d07d9288b96d2a610c62d9e54a12753a6e6322e5b44bed3ed3))))
(br 136
(br 159
(k 8 5 11 0x555072430d04f5d6895584f4be7b4ca544cc4868aac9fdf60867b0993da7ca8b0e57370b649d2b848ab3ad1213ec354d24949523ec9bd4d120f6bf529292928955b141fe864ae4e2a2fb12a2250b2b9b9170f20a617cf67952c8c50c42bae4f0726e50cc543885ac921214aea76414be7952cae921e417c5fde4f63ba664ab108d589334f87da7c7da3d861fa871fa8f0fd95a7c12f2b93d1c2657e5727a09f4bcadfa4dc9d93e97939acf60fd4aa6444a9435a341ccc61adfa8f10e7ba7d16b9)
(br 69
(k 6 5 8 0x2451d0f783a641e5715ca9441532628a52d8a5af9fc1557222444a1428d123bae5862544aad4f71dc3bc75328f2323f8892928bdbe56112529fcf79b844b150a9f)
(br 149
(k 8 5 11 0x29325484759491534d99ae44c847a7ca9156995f89922a42d25622a4558c314b4f439c428ece9ea04559621ed0e9921907292a526e4969b270754f8eb27a559283d9c4872354ab93cd4458946558a93157e244b511a62ac48ab0c9a2c45198a7115275858c569e873b8c53ac62dbc314f67f11262aac6283acd68f4684dca3d26a27b3fac4b70904fd351220489528852b2970b76f0e6bf052cdcfe10a7f39a7d62d3)
(k 8 5 13 0x16edeab1a6132d39083c8a569bec5f94750cb6ab94c5c2ac2647955a8675cf6be27a1e546fb0a5628794faaca09639ebae9f23047d268613eeb2122049538aac589d749838eb01323cb4e8a9f58aae4b270f2495a64743cab20a6972250a9f08529484a258abf0c337846d250a18abf3bd3d561029f1328f1622e67a5517f09087215627909a544a29e562ab121a4b4dd73320e49e4248c163494790ea22fc83a422428f93ac4f202dd3e0e8f7b82e4aa3c9f68f6182c69254a3c2251a54bdc23d8623d62795189107b51a245fac5a73b0d311f4d08f69c8e764f47ec844851e7e9e42667a58d4490b0c25c52a669f58b4df737))))
(br 66
(br 164
(k 8 5 11 0x6195345116225563aeb24105fa7eff928a5bfe322244c5234dd129f86b1448dfe4ec46bde5609545b4c46cec5b53b95bde62157252624591aff8b834e56c31a698cbc1ed2e909f60a09798828e77317b84aa5cab152660f7513588f3ec960ec915b3ca429f93f146254aa34d132b8a83ec8c16c2f92e3eb25a72b82849e4a790f71514b9562a92b260e1ecc525e27e5f1d6a50ab4f9f6460f74b3ac92aae2ed307d18aa39193d9ba261a2ea52c8c529594edd61f4a569cdc618559acf3070529564234d02ff256ac8929f4f247bde32b1)
(k 7 5 11 0x2433d04bdee9fc5493c85933114e628b14dd2b1625a47dada56d344895b15530d14e9b9370fd9787b4fa9e563ad3715643ad4925343da1af71fe86b4c4fbac146f78a96b2b2fc6425634e6eb186847b0c4dcd386ac44a93190da512549212421624adad072a9073ec949187b8aa4331648c30ff908ff485373c92521a9769ac6333b))
(br 164
(k 8 5 12 0x1ec4ae2ac30469cd3b1126f6187ba0a86b25a63da3c938d37b905a5886d5c849a7331a634d134b0c57b8ff3ccecd641469b0c6a94a95172192bf2da24988b13264611f4f2da1e56314d318a52984f6a302c5726b3192b21a8d11a9592b35ac5a6295d62fc46ac471084cbd7e58d44388711f59258984f6970891c5fe0aab12f909162551852a4653308962bfc495237fb4c464505127fcad27aac254642451e6684bfc91a6624a6b7fcfd2e424ff1fa8494d8ccac1ff25469338cc1c4ce0e4fd3d53613270d5a78eb425059f840ac5ff233caac4264e2a37b14d84c9c3552550def07af92b10f3311a69bdc64889528953dcf68f1d641d1a12c89529fe7e08d8aa32a513f7e93b12b434962ac922a496862574b8cb55fe1fb050eb84a0e46512d521ac91fe4650d5c826c650d44a965e8b)
(k 8 5 12 0x25e2fd2f2a94726223592869ae7e9713f3de2a224435ef2f4fd221fc7947b0c1f5923ac929f6b12b67b4bb4c3892f4383aae51e25452a470512a23e0a5b10223ab9318ae6b3c82fb24243257fac5a630c7f9ec44ac49288986b14438bf35aa5eea3075bf4ff8c8f72247bae60e15f83a2af70ff439151feafc95ee5f23ab92c8870d643ae51dae8d510e64c551d4a93107f69a547fb564227ec90be4fea20aaa58cae61a8b)))))))
(br 97
(br 136
(br 125
(k 8 5 12 0x47cec558a923e8e54490d8e9f230e28393911f3b123b3d8c455720f3596ed469f2b1ba9292124b5124b4da99392ac8715d8cd34839436e91914e9ba6d8c4d9150b240b750e26ea751958acae4dd1bb2948417254caeb29ed447e8a32b93d1bad5359e42a572f79dc3c1bc1fa6e1e26c4e49dac68f6f3f8dd3e4790794eea2b1163a19a721478790897bd341fca53e2eca917628ef9548bba1d8c58a1af70e27c842a3e1b5143cdc9289c9194495d4e232792528d159a3a9cfe02aac4f69494731cf47e9a7214788122469c8444a5222556f71ba3de0e1ad1e794f84a5bb3d28b212866e89dbdd72350dd3c93d55519488b55cce50f3f)
(br 131
(k 8 5 15 0x1bc2ec7e26c97aece32924e2a576205374d2b24d8b6919a9bdce2ab0e2534979c5360d54faac9793e9b7b823e9b432c655d3d2f5dc8c929258c82cd251a22d724fc3bb54978a37cb74232bb3d8f722ceeb94888b055c950a35497a2e4e28cb66328a465220bf451566ea44b28d1ee22d1e9b408d50d59e88f294be6b1496ac9c7bd0d124142ec67414f787a6c112b987817343aea930f97a8c50dee2f8de8b3882fb544690aa32529f8de8b2924969a2c64e46a3c8788f6aa6cf228d533b0514151a246794d86f5492706b87a6c82a7c7e1125d8b54965282a344faa48a1773ca6c51aa454cfe9a2149f2a25d94394cbc43d3f93c14e32b)
(br 123
(k 6 5 10 0x8742851a1ef624a7910ef94d8711f238c641e54b2555ccc2ee5e1cd1d2ae7e524d32db430488a546da686bb27e43d3fb3aac9483dc3dca9b92c8c34e7e34e5e25f43292d31a626c7f23aa64b3b)
(k 8 5 15 0x4d9273584be93515dcec26df2948a31c556354852a4a694a2d2bbaad244f6aa4f5aaf902d5775597ab33f306e59dc648288d559294d94f54ca1cfd765253f29a5da2ca49ca9b1231faae67250814d8394a27b14689051a94a2812189fc65221acaaa42510fd4788916a8c408811691e9b0fd28846974be294de8b9d81c516fd12252a6c4f6b23f6928d82889137211c4449bd560e5518ce398bb3da440fa2c99a248c953770551c5161c4a9449be9a25f1926c1e4aea90919785a8e58ca44e21226b469367b0818abf50e1768a94a2ed728d1724546ea2b5d2c89b49e424a49fc65ca911fa465222babb468bb0912aac69a356461aabb11aa305592a6dba1c49186718a354a7911a8aaa40e231998e5354729ab272a4d6891f8910a5589cb1914e1569a919ba1ac35a8d23529e45269a8c8e2891224daa50b2b))))
(br 66
(br 157
(k 8 5 12 0x6f10e7f13f918791fc3ca3c91cfd632524a28e560fe5b10e1365b3fb96421a68f9fc544487cac64b0d0a36e9271c61a1fb15272dd958f911add0f9389596e8e44167e7cbf41f63254833a241f90ef938895ce5bb8335897d246ea92376731999c3c9ba3a8a84dc8c4de5f159891d22a4d9a654cbe1a293151059c9f2b192bdc22e5e2c67e22d4f4fcae22c7ca32791027c88f7d89b2d95667146649f497946a9358a4cbca325e64a6c4667a97a2c87c8c38915464ceab07955879459be661370f0c926e6315495ef07)
(k 8 5 12 0x9586e9d5259099c92912e51fa4aca6ac43e522873fcfc379f221cfe11e4fe566b14a7f9281bcf20de7958d7c1fe473f53c6452892b94de21e7e232394a93e64b238a872a4b2382bdc0eb231f69085f64c7413f3f64c56621361ad56c90a999858cfd931507f9cc164a24a3fc8e32ff11e29a8f9f95f95923125648e2ab99892ccc1f49b4fc8def0708b4d855a62d303a945929b91891c962a27f4d12155ac6322332f069d352f86ccc495564962a136794960b237b819d36dd4344dbdc979271593dca248cf29ba687fd0c8c8c9928fd57331ba2ae824560a5ac8a85526e9aab3594122b4d998469c47e826cf651a6835a360b7353cae1e038d35166f09b648f724b5738aac4f84dc15253c92f2a897a0b0f38cac146712a482a6cae193510f29b99833a34519ec9b7bc8e0f49))
(k 8 5 12 0x25e84ccc3d8ab46882cbd3723232426564644251951d0d561c51a24a84ccc4963284cac24ad3648515488110220466613cc8d360d351a13331fa848710ab9fd36332b45bfc559524d88f26c4daad9222c6f1eeab38854cfc9fc94a8851ae64ac90a34164a719580b67952a8c4cdfe8d13364893d34aa8f047a8c79218812732f5d8ff4be667ba6e47070a3a38a53f83fb944851f3f92890a8c698b13f858b4c3fb96be2427f9fc9492b762a08f3964e23e7f258683f9299fc944d97213e4b2f1219792192c142e339af946454468a52a4df5f97c35ee105ac83aa35ee8b53c1e4de1ba459943cb26be8f1490df0d938469bdee2ec8b054ae62af7b9cbc234558ba8b2f8fb47cfe0f3b)))
(br 105
(br 127
(br 101
(k 7 5 10 0x1c6529cb75151213d8a216f3dca53e20a514ccc458857232102a3a4aadba8ad0c6ea2a4748aa2e628c8574f645a66872f1219888fc84990f6b18c84aa1442a2451ac62b3b0849e4956e83c95d464746c99c3cc941f51a4d8713d83c9ec8aa76234793a99ebb1f5582664a7f2829ea923c845929f53f23)
(br 108
(k 7 5 10 0x1210a1d26972912e45cbe164a1a73796ec7426c566767b16256452d052aaba18c94ed2197c540953dd0e524fd338abec9d89517f3ba18714ee5e0591e4bf5d099adc863a2772122a4a97f438bcc448e5e45d0a1467b2868908aa4a155621442d256252c4bd12dd112116796ed254b19)
(br 66
(k 7 5 10 0x4742262a11b438b81fe7323a68ab0bf1d27697c5445a771764cc4828a91318bce48a41472c55393894326305263170988fb2f828588952ad0e2b4964c7c14a22ac67214a6ec5c729c4374b18bd24f217d5228c3aa6c97963151464ed165f12a4e60a1ac97cee7e1f515a4a5c82915a4897c551d9f9ed93250814f84ee5e9fa042fe2e9f246518d6ab6e82773f929156319)
(br 59
(k 7 5 11 0x1152432512e20b254d84aac492ccc588b192bdd572312e096754588111a750812895d3625430a6c3ea5c82929a1a2cf64947b5883da6c24add258953da2d32262672473907991864cce2b43028c8d621ec44984e23f4928952c6871564d24b2a7299c85571f242595233f66227f4903db244bac6af21928a1a24a2a62184449ee4a954f63dd1ac90ab8f84ab264ab18a92126428d2227e4fe4325bcac6333b)
(k 8 5 11 0x28c9783a97e966b102469323243f932a52ba6c248492867f488754484ed47390d6a4cbcc64752550d328b24a287156e8574f2c98e84f5221151a234a2732328924239a729758aac524ea4588ab25fa45c254535597ca49ca8b9c89b56d150c94d9ca32692574974ccbc4d9298bce646232a50a39c8dd396520c55645146526524c8a3559c4494f24a54612a5f4f556c9a18fd28a25e893262b5b246464b13de72292c98ad0c52932388909553164a6e767b)))))
(br 123
(k 8 5 12 0x3645b23c84a1a9e8c93647632447a192112b0d454648ec649154248f435190d22290a65361331114388ced1e1b35b1053248297eb71f1114c89dd763e3fa6c226228f919ec9183dc35150898a9d44acf24551f64c150a4a41eceb0d6c81da949b0a94dc8c929120f7539bbee229f11d54cce4549dc7423add84d4d969f8dd3653e092d3cdf3b0dd23b5f65c244693f52c46664943c88ad24fa9f07b3ecfe4645488ccc94a0a29623531493a8888790f63cac4ce454fb4992c8c4da7224b5b0ee3e8fd4645426cae2447e7b65cee3eab)
(br 125
(k 8 5 10 0x32d3f079295332a66f1114e1d52a9b84baa49592894a54a6ac5964a4a74942b33f93b2e321c4296cf250e229dfb2b2724548158cde234714607f296a7908d924a7f4a99c17e8b8893b2a67357d0cde12a7f12a255bad917f111255887f1c5120fed96e94c494aea34f8bf2c4908d6244999284493f216eabc4fcfe0e2895289ba7dba2432558c4427f214f84c53f216e8a526452cfe9f09f868e64a4e5434ab64f717)
(k 8 5 11 0xc91973113b6484aa654984c7c3a847a5532588b18681dd5e24b473fd3e0b23053c467e045a9e233f93825e8e7b222792542869197d620952dac693091230be29677393c85f0f73b445630d8faac65a224461a4ac95c548cac498a54529561fd970d1964bccb959574c52524aaf64c1646434fd27b1115b2571184d1c3d879658cb86c8ca492b25532292793a9fb2f8fa7c46a421053f99d2f45858c4458c7c4ee3e675589923e5f23e444993fa2c40a222124d8fa6c0a6794886b44932af3d8b1091c45627b2660dd254f3098fcbd3f17))))
(br 145
(br 101
(br 127
(k 8 5 12 0x28691282a2a8c4d9218caec8289b414a4c66724664220b4913b8cc86ea790b12329f26c8626c4d87962a1c7c93e7151c2417295a1d054a6be4a686146bb4a63229c43a6c2f843a34ce0a22fc14629ab191da8c5b462d260a3147cb5633753cd2c414ce414c60439f60a790622db2ba0843cae9309629210794294e494bb5899c27caad58cd8c0f2998c87f1566708524a553da541492ac94c58c9e54e4acc51aa5889943c65773f)
(br 131
(k 7 5 10 0x12f0b98295149e5e511f488a5293a962971f4ab54b10993f87f0914a8f2d54b9bca58a589158c669e52c272c53894bba9e458c263eab12f998b11944313224e79948c74f3f89715e21ca45898c7c8a5c64de2673d1f34bb692f0b190e5f4d8482dd7c9e84dc7ec66324e16d2f4d90e8a796a84d9e44151a94a8c0ae79b18b92248a28c7b3898cfa9f)
(k 8 5 12 0x25c909e50910553ac492895232b1848578793fcfd1f869094ad210bb9ba4f2f21a90abe0a990fe43486a5d6a2326358a1c47d5e9f884a4b1923e43a6cf20752d875329fc25527b394e27b3f1331920a3ac9cf64451f21abac9c4f52fa68f9909ed36792187520a90a64425124151a2e4ca7f05558a142a898d161227a1f50ab186893ac60a7931a7c7c8869199ccf43f9113c8b3d4666b10a7b183e9e61b37379110b18ca66871629e8244aac5b18e5163518a8d5266b11324ccbb48c86326fa788cb543c9625151520a9c395f23d962879f87f1271fe427b579151462e62b2715e49e2a8cca42c5d621cb14291949dca6327a216665387d1153ec841f4cab11aa1635143458c65d6633fcfc4f5d6154b90aa44cf51a3ac7584f67eeb3fd443d94727869251f2d58c9e53efb)))
(br 85
(br 143
(br 161
(k 7 5 11 0x8e8993ad2c52e33072ba2c53224b3d6c8d9496930f1299e8d951915494a4c6562f918a41e96095ce6beaec3c64c1e7a2330711da2aae47519a5bfca495d24a878ec3eea790a79e92529c62d2c2d84545e5739ac4950a5628e28787cfc2f8c58783c8e2c53b89504521d464a87ca350f2ddd56309)
(k 8 5 12 0x2549ea965f1ee95d5c849624f4b13c8917bc1c17d626308a99dee36495095259e49ca8b092fa8c92853338308fc6a94cf214ef924aff0c93cc1e7a27a67125a5be46c8d53cd25ee4a4f910538a644961f634241aa4d5a8f948bdc8e8e292925539aa79b6a6c4b929518a31aaf738957414889453ebdd02215112daabcfc8889f9f64af72728294f095887bd2529094db5092f94b20b294c4e30714aab8ff3d8775194b94877141a5dd5f226c83a0a710ffa48eba5dd498a92f725c941f5ee2c4f9146d5878f9838a320f4b8bce4f2c513b9c821e927fac47cbdeae14bbaa9452672f75184dd2c58c246e9317cbde0f19))
(br 108
(k 6 5 9 0x8d52c3c58846922ff52c6412152c64cf171454f9459f8b122a954f61e29d197bc441ec95a3a12aa51ee7ba899e1e8cc94454a5a9d3f7f8a72931522a9112a48692a507b1c52a8ec961f43)
(br 136
(k 7 5 9 0x13d3144ad450718a37495a8838cce0f4f14e9389950e4a4f6333f0f2154519e5aa1e51742a0e27e539494960b5703c9554e7b75a7c234c55d88905584ac54e414266a33d25426e8250d77498384689b48ca44d951a49e472a664b0f1361ed4e13e1aa9f4dd260e29aa2a930f0f21e5aa9f18b3f928a510a914fe32f7)
(k 8 5 15 0x7b2669b2650520e19d0538905929e41be0e87ac41c4c5878f77fa8c83a9e9f862ac46719228e9f2512b468a0cccf74dc1c92862a8c8d0f284a557743878729627318b331368c8235636992bddff490a758a0e24a83c65ee0b199c1e9e1193cccc98925232793ebdc434f2eb4f892925399f48cbae7e1cb430e54d8f962ccc8c8a6d9e4af77f91943c87d0d052424cd05929e48386f92ac44958a7b8c541c2bd0e1ea39d90518a82cac53c644f8b10f6c914e28c7b2943da6ea228c9762d3e1e4ccb18671e4e6a77f93f0717c83ec64a2ff7bc944961e39439a9dff4321ea18c920b2b5046f2569f2b8710f2c999858a7c46c3c3ea1ea37bc1e9285))))
(br 93
(br 108
(k 7 5 10 0x11a2928d18a1c19cfe9503ea35461fd2a610f64e4959fa4483a223fd361ec959370fa884bcf7071370fa184bbfc4d9f7218c9e425c877f867379072564ac3ea243e8619d0714f83d4483d0cfe0df4f12f3dc1cae96545692ff8cac4484fe1624c52a4c60f5f7f8a7121889ff5721f2f378b107332a548ba7e26d4387c950e4bc4ac3c4f52587d0cf699)
(k 8 5 12 0x9fc949893f92c144167eeb41c2e4fa146b9a1962235ab0f16223e1e25481146d50f78cac4f607d51925a19e4eb0fa4687387ac50f4921e20a4c964fe08fa8d0c47858d76123552f2c6a32b12f11a4c9cc4c92f52a9e86f727a484b1478b1a8891235ee0ea8f0776a91558d469efb3792f07a15522f92e43e6868b83b17ca19dcde790eb8c93d4845ccfdf643ce59587c8511c4e6b9a18a51fc911723dd2f8cad49a990f9478f225c792c8528a58b9bc758eb8b9e49a14b433b84acfc4abecfe17c3dd17524ab258cac50e4bc82c3c53cfe2c632eb11e454fe9e96197a323160e4bd3d87cac28c828b895095468868f3c8711ef3f14677488879e4878793acbc245f2464f2f752847c5c2ca1c7f20e7bc656224af70e30f232484b229ce32f27e238b5388872d4c64d4cd0cf711))
(br 117
(br 61
(k 8 5 14 0x14713e9792f3381553ea73c886a0a416aea79fa14938849542154e9f04ad4f174f505a8905849fe9e4f5212a3050fe9f1324787dd0e420f2a19d67a2d44c9732782a9e7e13f4797c444d89cd2ec6222b19f846d2c9e86acf673113c9258689f2329913e1e49f8b85f2550e26446a5c9ab184c7c4da9a51c648c94d93e489764223e62c249284cd461b4b14d3562286cf43756513b7da236d3f89953c84f24944c8524f27f64d44a4b160aaf)
(k 7 5 12 0xb120a3ed094cd631125e09ab107e798f82c67e8511958c451e871392af3f7c8afcbe124bc8f25e376420feb98293d416a220b2b8485f1d490984f23f88882d5c58a572f1923e5625520a0be55588ea539e50a9f20a0ea539e412f3c98e664f52f416a21fc8f84c44af2ae038d7ceb094965f1f4f9090fe97897cccc68511e4ce5f1124a19ca49759c92f14e96797c862be54984c7d0e9b))
(k 7 5 11 0x8758c4fccc4469e22ad97f90c27e4e222dd0c983bfe6644486c9cff538ff27d2a1fc9291f3343cf455ca78ca2e1529f13eaf88888c74579ec7295f27a1c844de42286a514b1d438532a454c4490952d94fbdc538548a93c9cb4715145e234f43858ccc539219982ba2b3372a1453933529333cb65fe4cc3da32f713d9c94f9988ca34a9485ef114f829d36c918a3da7d5ea3)))))
(br 101
(br 127
(k 8 5 13 0x4842ecf248516471764581e6328b37a6445a3a06b45cfe3290bec2aca9cf64a176792c632534464b1539e405d8c9bd328b14e26632f7232588bb232a71324654e7b37862cf48ca355763959cc46441cf20f23e64a6746ac4628b148632fb0ce7e8234cf1f4858a22a90a4632ab9d8d54844f8dd13e8b10e908c5356327919d2c7e90720e515ba673dd1a5348fc1d8aab95a8c7b88ca069a29c26e12811e4ea2256247452df31f1ee7dd4c1aaf98c8a7b99f67b0798c8536a719539bd3215c994388ea9c8a89111ab17c84a51b4916248be6ae4f4f20919ebe6c62c42c6c57ccf6131f5591f22a8f8fb4ca1c53cbcc621c46a248e831a1d098ca047ca32792762327943a2ab110a0fb1523a0fb498a8752b2489c5f31f1e6ea1f2710f248aea12962be6c65f84aad4743)
(k 8 5 12 0x125232f72328385713dd63acc7532124dc5766f097bd0ca1ac47d8122452fc7cfb518974544f54999937a1c244d91207b7c871316121c437a362b433985b51bde5e870676280fe3f53276a39580f938a463207c9c52319af9bc889ba15f3393b43b14a9c65f31f998628891f2918c921454c50f9888f9395321c52319a79bdf603897e3f2b17b9d98c3f4338bf3b8fa8c379271bc8fbdc8fa8c3dcae2f91f51d4ce33383aac1f63e54d16222754a42ae527d062d352e1e41f27d4bca5472f99897c64429194846b3cc9c194199e6bf3375844ca4b10ddaca43370aea3a8c25d3f07f9fac68e4f444b144bc66a6224871163c92f4751ccdf69f))
(br 117
(br 153
(k 8 5 12 0x25e1c5371f1219c8c54350b3723e24b63097a4c265e2b3394bc6294997be4315f28510d4656d1fc462e870713ecc62fc1c65e550557dcfc3e4e29592e5fc24a29211c5aa0ea97292dd929e4e641ca3afc5ac6441cf28d1f69b075838dd7d9cd0a9f0ae233598b862ce5157c8671364890e909cc2871f4fe422257e7102fdb490c949fa3f496a9e42fd16116892d4ea2341ea049fa24439199fa44e623f212fce207247c9ed53c936222773f2224364ebf47cee56483d044f86741d7e8b0f94698a494918ccfc5f85662f1fb18bf9f94c49444687213c84fd25622329f5f98d0aab)
(k 8 5 12 0x15642a0a0e2bf27e9f2ac5f93e15d572588c9c49c855f8888bf42c94414b142c9d3e2bcada14a493e1ba6b5f9ee5f07083a2cbe3ecfe13f2f41c90bec7e2ac838b17d89f55c4422e0e26e6e41d57494293107ba383d8d7053fcdd5f1720e27eab14e9f08b1e458be44fbf62e2c449eb69f22eab83d250a2fc4667e27e7f7d92f41c90becc717092cfe2e4fcbf93aac4b8fb25f2ba39251525522c1554e7942a7e22730998f95e9b8952c447a94aea0e5d8b58491f29a657e1258a84cdd5fa57c4a9454cafe120be325f28b9dc7d0e2fd1927e29288d1d7f270d590aea3e4163493c96e121171118a109c29e54ef90fd88c867a4f4bad251d053b167aa4c268e1f32119c2f9e419cf2770f99097e8b9dc7d5743))
(br 125
(br 81
(br 157
(k 8 5 11 0x62a4aaf17e3155e2e5623917ed51163257e23cbf32447ac4726a98c4862e484a1a2e2a2c6320c5729ac466426498c1e5f24e5ca1e562574291914a648c9458f948446672572c4f37522a1c52a92b94eeff0818c883a148962892c5c7cc44a51f4e245d1522e8a9176ca348bb1492c65fe18b21112770ce3b87cb14727111a7ea561eab05b3c86cae666375ee24a5711611b5f72c544e48ba3c65fe22a86973332428a8a95c8a92535d0e3216ebde1e87)
(k 8 5 12 0x1251fb150fa8a88538a4b19159a8852ca46399c448e86acac3ca2a44ccc4490795a7c9292b0f889155052b1f3272228ca564664e9f6c9274551908b95c444961a95919454416c84fd34a6cae22bfa3aac99892be492c1dca14345c544e44fd3657196cbfc50e424794d14f4311e5fd1d162a290aeca751c94d14588b1839f3393c93928b2b50c43a3c296324697e4785c95d3e8b093c84953d835a7d4a295f2435190c690cc46a796c8c549445883ce4c535a7d5f17))
(br 153
(k 8 5 14 0xd53e69e478f92561e23cc69b24a4960e4581e4a22427952a6d0a48450d17156cbfc47aa612b074d85c88fa3c646e94f839077fa6db29f097928792c60e434f922add09b7f8ff4fc4bac6d32523a17f47958bfa98917c8ff3e4893c846c54bf9f9cc2964a50c52c94ea630869d64a394792c4bf83ced0a3e46aa949e93da6a435327e2957f3b27ea69334727e90b74af8874da544c8dd9c915376da21b412bad59d8f727e12ad55fd5ca6d0e8e25290b7426643611332524a5760f19a984958b217c9c6222429b07b9c68f191f27f90f1f311469258c8f923519bf99c46955222951f32586a2a455258cd5c8c8770ee1cd0e465253c9414a8fe1e46515a39157fd0db2ab)
(br 161
(k 8 5 14 0x87a2c3d895484a2b5447ac6221ba2fd16876c88f07ca65b21fd36870791baa5444a59259089c8f33f52b64fe2967f4d9eca610e5fa2c949255f93f21d620bb9f87f0e2bb2fc797ca94b190c441314c890ac54b3f3f90f092db5622727d52cfd0e17b9f9fc4c94a47854e8a893fc8415532bf45b64c7170fe6c92a2148cb64f2215ca1f27921c4649522a87989454647c92b1594b6516ff12b18c4ae8e4fd4e731624d8712fcae1e5173b4287c8a79090b1715f95d3c2a92b510e2255160e295a8afc316422664a41d2a2c495a4257e7a732be8553c3c438909cc855387b133252557f3f889250b29f8eeb12fc5f842ce453a24a587c8445df245c8bc85323fdba2fc2628b5fbe41f30f4fea7213894c98a2222e2a28b292332b7f8a724248a2495a424ad2145c549ea4ef9879cdb2ab)
(k 8 5 12 0xbfa3c9ca3c64ff16b4f8a73dabc6ea4e17f274668e43c95c65fe23c4798c539ec479217c8f958aec51cf6339fa2429992aae2ed90d513edd95a8e1ba4aca4376732b1459b86eaee9f218bc442fc7bc1d564844aa436522e24b656e84ac5e0e9f57842a4b1923226d570f2521ee3241dfa374496327e9ed7355977176c8a3a2c539214d9ec958c5a797e14e83cae1e28b25242928fcbf9faac3fa6e2fe9a4dd2e4749ba7f3d485ba4e52b4fcf783a7e2226e21eab0bf83a2e768512587931153252c62e4941ed3ebf2c63245d5790b64b587127725838a2c9492ac5218b92524a7b4dc9ca7f074fc44c753))))
(k 8 5 13 0x36532132d98b93f1110716c9ee9a7955c3c43c87c1d563747b1ba3754d3dc5c8aaaca88b18c9bb532b22665e2345f9c51755c1e22099a1cbc50d1a08d266867b8b87117f1555c3c8c907b1bfdb2731072c4f641c16297a9c3d5621cab157070a7a2a355baf70be6e9e50e087629e5570f9d8408dd11a2aceea5ae887536a279424234c59782c6bf0f55c1e22097a897f2f12a29452aad1a295073cbfdb2a324aa6a5e23218d0ea39d8a54dc1f9bc8e8a5928a515952c662e28e768718aa68a512aa4d64e24f64a28c7c9c632ab88837a948aa3c928a545e86454e6872321dc7345e86ab6c86ca2c0fd173888d21ea33baae0e485310718ac1dff33))))))))
(br 124
(br 97
(br 135
(br 69
(br 157
(k 8 5 12 0x750d64888cc4d4687090cae4e0b5522a41c4fa9d8ca8421d724f65622a8ed9626fd03d8935191c28d521cb499382adb58a5d29a6285ca8d52899588f29a8918b9129aaad6423ea21aca3b1cf63311051b145197d262fe92215ba49d4986ce4aa9490df5589862c4486a2351959655d4bf9389307d49afd133de521d43cb143ea145765214329afaec6a8429f4d589972a99ec1c3dcae544fe3753d0de7f27a90aecf726883a1c2453a354aa0be8738b747b8e52e8ea3147527411e2a91439bd260fa571644854ac50e252b7542146dd07b90c4c5188ed953943a4c9ebdd0b43)
(k 8 5 12 0x45487232252d59b91d4a5baa11ba21e32157197b9592ad1d9ec44e72527f8a1d2e2b4910e378248a243a8c6228c51a1c948c9439fd262a46a9c447cdc43b740ceab5358b4950854c54e52a63798cb18498931e4bb6351a1c0dec515ede48559285760dec52ec46ab888e5296711caa58e59ed25cf2b07d6293a7285d95472a442445b8719fc8533a6a1c1ca5d8ea7b22ac9a6a53494993d21c7ba0f291122255262d342d691a68909c490b15562428ca451d43d945dd25425253d4a48a98b3313d99c1dcf13))
(br 84
(k 8 5 12 0x2ba1c44dce7f0fe48d273f08789894d4d23499ac8c9155c8a0a7b079183acfc4393d4a6ae6f28626bb11d42893508a749ca1af9634fd374393d94bec7d8a6c466e39c2ab14a29b0a79ea9a2145b67a26eee6f14628eb24cc99a6c9faee9a4f646878886726c8891199a1d424cc43aec53a6dce39c394a24f6460fe33b9e82870e23389b50855648bb1fcdf4d2ae4f51373ca5272b0839733f23a72a142b2e5378e57390a910fb3384fc6a9b95cb6a1438e52a6286562d06b3dce589a15462563f9ef374d86b17c6f1f6850ec338b0c4d0b3f10a37cad273b)
(br 49
(k 7 5 11 0x27c4d19119a1b9c58a3311142898508a1214f2fba18e7524526d69b998a14a4ab24e4dccc449223947f738910be244ae795084653d3cc74899fd0b3ba98892446ec842267614b3b6e9535ac1c4f24ed0e311fe92852b24846293bbaa1e7aa4865224ae524389e50999a8656a30de0aa9b28651b9d0e29c9094a50b7522bb)
(k 8 5 12 0x1267ec5486a7284a1414d2dc6526d511e29522354f224483a6c48cfcb610e792c5ce26c4d91e3b509330fe2e8f7530fe62cfc1fd2226e132b4983caac62a1c489362467e5b11e23d56a110e5b509a6a4c3c962e71133f8e241d362746a9ec4ec76a6137114f49d95cee86bb0751f68538843a1447ccd360e22ecfee70ea6aa849994a50d394e94384a149e29493a52231aa3aa4c3a9aaa1136194fe85a99151fa871c4849fc2929d3ea12a107f1c6121e54a8595a8c6a88f12690a134d0b949cecaba191503fc4e860ff13257094a5273d1564f67688c65220e229e32910e213b8cd0d3a50d132871948b9c628de539f61f509277193c81fe274313b9ec652285279190e7af88cb9d562269111938a8e774307f51899a76a38cc4502e5))))
(br 123
(br 157
(k 7 5 10 0x2748720e9b136548a1c4d767710a9c99618b21a189183a2c8684daa60f4f11622d5222c839260932591aa4bf3f040c9d26548c50b6aa47b1268a8f74389c85161428b1536151afc4da7e4fd49938bf4fe2232c17291afc945195f9bc9e1a05b3a89165a2c3b9294855f54c49cdd16bf13a1167954cfe267f)
(br 145
(k 7 5 10 0x2ae9d136a90c555a14548915d89b3f9dc4e5561fc3fa8e9226cbb28c19d36a9509294989b136a90a21c556a33bbfc9e89314e558933fa053a16293244a4891888874a6867131576142bb54cfc498a141d360faab14994a4d3a0859e87d38aad469f)
(k 8 5 13 0x1262ec9ba155220449aec5ca4e252e52534338a74b632c55a24c5143499c44992724c49b94e29d06fa18a162aec2db43458a19bd76a99082158a2527122242aae4e9f0773d9291421d4ef47115a4a2284d0d16bf51855d4c54a8438b2c3d898d2d0e4c52755cfc658ee494a5a5343388339bd52ff48805b40d252688a2c4987b2153b4b0438875f48946cb3fc4c4453e2147fa4c27d3a5ba58ff21ca1a0e28e4a8e95594a8419e7e4dd097fd244fd0f114589157c38a7c4f84ed5d299284faa6e588c643fd46c55591157ca4a227f27c8ebfd360d550d028b0459fd229f88b2329188b959733)))
(br 81
(br 147
(k 7 5 11 0x634a48491686dad230ee7f06324ea62247f112a1af95b4243169b112868ebf14aa8a122743eaacfd428754a5234985b18b4d28291aae229f09d94329af8949de4622d7e24a15d0b2b0ea314851f557234fc1c498499ce961dc3bb741f50a122a13398d1e1367113a851520ae433ba4cfe4fbec294930499c64ac9156459928f0f6459fe26e7)
(br 127
(k 8 5 11 0x12150cac525424ad272303f957432872948626252455293fd0c1c4949fe864258b410ff3991d5c35516728388d53aa2ca18793f98b4d176ab988e518acb9483ccf465ca450aeca193927e52939187b212771525f0fd89894bf633490fda38fd23245d1cae214fd0eec549862ca462c8cfecb95d2c3894384892aac8aa4622a3f60e6355d250a09d389fa62a46654992b256670f24acce810e2771568b1ba0f284b1556635088ea4afd50dcf33)
(k 8 5 13 0x2042b9e516876587712b408713b994658793bd2e467f0c56592910e1a87542cac62adacb9191110acb9985b1fa628710e2e50b679b6b2e969f1121fc4ecb6893b89d4254209e3fa2c22d8aa1a5afc4952b5f9510ef250ef230a742cacfe1fd769c8544ee7f0ca1fcf29f12550cae96fb266253090ee54d2d7e1127b0ef4b0f6658879987718d7252c31ccd626514319645d7e6618c52c9562793fa46e70959de72246494ce1dcf2c5042cad5251c49997290ab4f8935fcac98a521e51f2362c26ae314e709318acb918628ef5755a7e6707)))
(br 93
(k 8 5 12 0x9b286aba66871629124aa182450e7f588998753fa4e7b3f0a6c95155084556290d3c9e862d364214add3fcfe2223c4862222a88c86af4f1218a92545542354315572188cfe46fb13d9289eca6464765623cb15091d2c526ff2aa9f89b99891436561528123255d3f3ba4417d52212a9408426228f48a1c21c9f96e6646488b5522799e919136244c6a52765b8b79f963274b799c9563071165089112243c44fe1fc910fe790fe409094887f0ff233c9dc274eaa14787edbe0e3948b157549166f0f24e95245a85fe24c435573308723df629679116c52a6ca1533d91c844392110f23275265b1231d51e2464590e7988807f53a19622aea1a1d0265499fc2a5f61527f2d82864b4b0a93f96eca2a61a4f41fe7b43286a991a467f13)
(br 69
(k 8 5 13 0x54cac729315b8a1c767a15ba6c9643330fd9587eafe4e0de9d9cf3d99899c648c893939fabf4ec1c5b8932222f99c73d7cfe445074f8a139dfe35473a4448adc5b9527394241c7ea86fe350ff509ce24c739d4ba4b286839feb94e8810cacb50c4ec4fb2cdf7f0c5a6a8607f0f3294fb2eff370219fc07d949fcca9f6584e9967f73d7c0e349a1bfdca14b2fcff3b2977f222b716e999079dd742163a2164a24a44adc9ba4623430ff3f93e16f4d2ca2edc4a21f4650feb943843adca48654fbf444b750a15671375429d9f8e729b071cf290c65952518a4257f4d88d0c19cb21743f90737afd2617eab5083ec95ce9d1265344fd264a1fc47a122928955966220ff4924a2d737a68a6a255711a1b964f13)
(k 7 5 11 0x2c49185fa7e56a914e4789f2fc9fc8d262fc49aa542fb2769e898a74275cf2b085a4a6dfe44449b2d430b7358f224c9f27e49cecb6a9126739fa09e6f09ee73582f93c9f2da76264fc3188f2796250c58c962a1d56549858a4c9ec643c90237926a903e93cb142a7676fb04f2e85b1bd1223cf623cc639e52444358b6910b688a7c424de94a4d522c47507595a4ca588f1ee56e74ec4e4e7f))))))
(br 101
(br 81
(br 79
(k 8 5 12 0x7d22a1fe327518a20e8998c44c97cf58b0942ac41dc314ee35924ba124973f48d3e82be322353312f0916d8a4912e2da14ea890d623a413282db94ab46855b94579dc7509342c76327ea0444d8a1945b3a8d99489c99497c548c9198aa15d644d071072fcbce79991320f232522534b7f9314a62642b161222411b311f6471311222446cc626631f62124f898526af138fca5ca711118384bcad290eb31899137388a9f6460ea394c6411aa729f46ea623ed451a4849ea671f4c4929fe7d7e82bb963279)
(br 127
(k 8 5 13 0x1391cf3b1629c9e448d264688d4a88ca450940d8c908638a81fcee47cc74318b21ba8439fc468dd3fa549c8ab48e3e21d0a63122773c8795042ac55a464f4be638fd0e13572760ef3b1393b8c533cad56f709338922454913c893093959fc2c4fe9b0f2c58484dc242ac93a1936224794699c49879469fd2a15c6acac8cd0c489198edd4354fd12319299e46491f4287923f5d0ca853f8299e498a15370940826d021e43c9d51a570ce278d52b873cecfe870a23a8429445f256215bb190513391f424851744a70a512fd0ce22e48107d22a84fe17c7546a4d174b)
(k 8 5 11 0x4ac839077da2c7598c494ca649253265641ceb31c8ca5892ac626e7126173191199d9434c529a588b11ae599c4dcf6f2bc75a8641d8a52d1648cc63ec3ad8a9710225d1af71f846a5c5893dce1dc18eae18e0e18a8b7b843676c51ca5558b079c9232967722dd65f13618d8a44462c4c62b25167293d0f2f1ee214c93f923247093949e41c9c963848199e67642484b151591bacc63aca5ced1641c21d2f83a2c9725241cabbacc7234988cac4a087f9c8428ff438498c4693b0fd99843a59fd928b738fd20f2b0e727a049092b213132f98d571f)))
(br 123
(k 8 5 10 0x971b29b18a8cd4c22d4b5d9b34304f4b8971173307b5dd0ce657c4bc943152f0d122378a8b9462b252f139da1ca19362445898a24a9146c4d76ff1fe4691f0c59fa3f130c54ed5f3792b4accd2e20499a6c2664ad3337d4dcb1948aac5552244448c565e52d297f88b4cc4f6228acbc94a761233b888918ad0d1a0ee911b2ff4d91f1ca91242484de485762ab334b94322c2a90a4f5cb5348cbc37902ff8c861d17430774bcfca5a528ebfcfe93)
(br 87
(br 137
(k 8 5 12 0x1153148ca6445499468eb0aa242554cb563218c3cb558a077a5a344887746d7c9b93190a64df230f21e41fdaa449bc1be9a1bd4b949dc9b8508f3373f98d221bc770fe488908fed53c98c0c757484f21fd23294a87911a3c86f2aa5532b71023e8b73c8c52841f4d63143cb54b7570811f6ae3556f219487b1bc791d6b70ae8d4c89908597bac4582a9e4b68d09735881154b6c53f4ea0ae8d2143e92a1d51ab907d1e90aa1123758459be42990de4fe6e4a9194c8eb23e8d3f4ea08d91bacae79319570356f7579b98c1746ad2e6f6b0d652ca5c84de075ab831d5e420f28b9fd7c948b99885c9199ed35293dd2cb61731506ac6565a684cb54b6cf4b9299ee6f471322667e4869614357484fa2552175c8cfe9f)
(k 6 5 10 0x10714e7301ae7a633e87fab9531323c9bc3ca7e964848cd8c4c9ecb1a7df6136770794dc243c92144676d525e90a6426cb6464864fc79233214c84e63e4351b5f27a98d449ea431931a7dd723))
(br 75
(br 137
(k 8 5 11 0x4cc2133373877498438ee99af9fc22aeba8892a2c49c563203ccf50eeb09f3362cbca98c51fa629333b13d2358ae710e7ea4c629ce25e4f3d84250f2f49bad171f276484466a27f13b8c93dca02fa36768b6487f0fe97c644858a7eb24f6122711ca7f116c50fe3f45f45a1ca48264febb438ef2303ba463262cbd26123751dca9c7c5398a16dfa48d0e4f55cfc3e8fd2575911622e4a7da387124e461acc50ff23278c51fa7d1573ec8e3e0ea0927562cbc559fa1f4a10aa0ccfa871413eaad8b1f998224aafd0fe3e9254cae5d69f)
(k 8 5 12 0x25efb3acac822e7e97a1c4648b1b32f9fcee0e21c9782465e5da9cfdf62332f043b165e2228710e5f9d93f1f75a4c09b3b458456332f4993e4244991162a2c950c545cbca092a222c545cf5ce2ac8f89dc7c4ed171943d643c92a08745c7e7622c22516937394124d3f3d2922e67a24c94a4a494458a27c89265592e449a46332f8389ec445cc744594286a22c50934581aea32f252934fc65f733126ab8b94453d4bc37899979dcb1a1294965355193ca7e6624c1e53e1e58a4f49ea3b2fa8ccc3653e21b3d3f90d62824d233d486333f7d8193333b85b2550e4cd332f27e3144c58b4199cf5ce126465332f23e951321ac798c92f49a7dd723))
(br 93
(br 127
(k 8 5 11 0x879fcbc909361bd273b1191c4f23f47e89128a4d0e2c75390cac909213c9194887923321ab83fb544245143a4e7f232623f4ce2dc25f135b9542e526fd3287eae4d90593d8993988988b3f3f9551a11a90a6cb73ca54908235ab4b126b13f9224c43791d46924ce2627f2268ca4424633213c89184a042328d9582cc651d1ab21090b565673a988ccbc8ea332b0b91be333b498338875bcfc908939fbec6a92f8a9bc245aa24c8aa444c4fed58c9777e894c549ea62d55bd2e268b)
(k 8 5 13 0x870d99789793f27eb18cd2e7693296119a5cbcb9cfd6e39c17dcf3f09173cbd273304a472a64933fade6624488a8699a2c4a93f0b14467e63a1a1c3b862cfe8223277488e52828b2329137a4e5efb2761bc458489dc8b41cfeb7af89113c93045d3490a4c458ce96b79f88b1e49111646a64b716e18ab08e52c8593c93d0e0499ddd612c38a649e879fbec12a8d4396c4c91a2350223440a64f224caaa2ad9458aa9aa8b1265bc2515489be5f1309b3ee9e040ac527192367e26437a6c4bd3618c8cb9532873c849a1c6f06aa665e16315354de790877586f4dc244f46e9c686456333f488992552b12b3f1ec41d0e42521759073aebe2656d1750354a8f29943bac9e91510d4a8d562e79f98c0eab92128110eb1328751ca81315423ec4f4eb13212c512258c648a4ca4cff23))
(k 8 5 13 0x9592b43a4c1ddf649843c1cbeb709b93d49a1e868a80877ec96969383888a4c8ad0df61ec7e92a870fe9782366f1d4c4438878e8879bbf5fe93014526872669610e9323b554566eb78990909949cbd3d04c93e5e2191907f5ba329918a3fa1d270709124c49a7e3213f478abec979498f838b9c3f90c8fa8eaf8cc5c8a5d26536b24d3f1325e2649793c6f5b88aa35f624c97a7c4fbf497894a7e4fb5926b783b66668b13626e865b809b3c90ebf0d4f88aa7c5b8b797c4c22a9b4393f1f4589347c9f93f8893f0a7bac568612b11a8c8c19526085afcdd6f133f9091433fa32e70998fa5e0c6671fdce9b22a54e66117199784de426304399a428b0a72f8a6863afcdcff3f073a2e672f89adc4964644d0914d9b9f6496473f3f817c8645c665e3f46acac9789fc664650458cfdce630fe8b8fa4d22eb))))))
(br 93
(br 145
(br 161
(br 135
(k 7 5 10 0xb112f888a39dae4b68b19d93b52cff49021ea2558895f9dcf44bc6a9733da888710e777b8c584c1ca4a7a54823693152a5b22342a4bf530b659475478753f87108d2da05563b498b2a829089dd463b610b1276af8deb90fe21c6f3ca962b490958ecf4ef13)
(br 159
(k 8 5 13 0x3d3fc442354ad90798883ca35b25b1226c84a9c438a74ee2451eab2ae1c5d64246ad8622242992ac3cb1542264ab6c9ec3155613c2462262a3cf61e46295245642758a92ba71205231112f2d92548a12e712254b650e4308d4795712aeb55858c5c84a644951558a1c8991a4c8a74892513248c4cbeab88872a641c53231462c4cbeab509cc486225c915b689ea423f92543c45097596d424488e24950e9905f928353fac5ce63165929290fefb8aa3a848a91c4408e2548a91c5174e96d21152d92a607f6d438a99eca4db62e7f24a8e85f2da421c4a96c8652a67506552949b6c5cfe4f5224505f389523fa662693)
(k 7 5 10 0xde58c4c8a82c51e6f89a0f5f2825049d396434f2928491e121888ee7b21225521319fe9e23ca88b184a1c4c6129914a254b3b650e366be445094c99e5eeb0de41d091be9e3ac95b9c73883b6484b9d0e365324f97d2c244a1278571227b111aba1cee54c77af94915da4cc65ef7)))
(br 84
(k 8 5 13 0x43cbd3d0414aa8c8493d488579bc9d877227113796d1ad5092cbd3d37933425ca25499c95b2991073fc928873b8f722b5195cbe9643d2b242ff24a3bd2c41d2b44e1f519d82765e25eb88ee2652e564bd4b92dec4361220f0d5cd44a592120f4b7f91318b0787db6821dc456a22a2952da1c9904cd86268cb548c941486c311089d2cdda085b5b43f9132d92f3ded6b9b0c967e15f0724a52e0eff15399cbc41cc65754b7b92f0df11a8c3ca9aa24ac92db6c249696494d56ecfe7a93)
(br 49
(k 8 5 14 0x13915e6c99d070939c9393fcce2bca0a930f83a6c4c6ca6a83cc3c2649bb29560f5110e283572c626e7284d9dfe4344987962c1e1ea3028e575f1f74f3fa1e4644fe567fa484ce9e424a587d260e4ac87c1e7220e7f10799d3c2ea99526333f92ac4a3893839fe20f4f3fe663ac3647f9599c869627b9f8d51023ca8c4c89b48c1e1f3d1fe43d46256a527331628abcc6332118a2bd7215ea7529aa3fc4dabc4a95eeb498a73eca79b29b16795c3c3ac9a14f2b739ff190e73cb147298a18a792e6a23ac339d7113654a55c9549e550e55d0f13626d2a19ceb52a1ebe43c6ca1c9591d9e8d598d4412b3d6ca1e57843954af1b331a8a6c495d658a6690c65332f)
(br 59
(k 8 5 13 0x1572da1e438872c5114bc2a8b1529ca45a8a3425cd60aa8f5883f1ec58a3d5645d0f190b13552e2c51e3ad0e1e4970f243a958a1630f0f2874d90c1118ba3d1a3546ab744699c3561f07559cc10f5f4be321e58a43c3fac48789299562874da8c7b90710e1fc4ea04249b2714a91520e7326c7f58d4484b161e12e55095a889531612eb0a38ca740ab578c98a87978dd2c42e50e20563190e5365622c4fe42487628408814ea1c3fac632459fa4c398931bd3614b49cf497c54127176ea963291)
(br 64
(k 8 5 13 0x1e46f08f3d83d396263567b1127a41c9558946e71ca375f6454e59595721f07898838f4ca931461e51e3788f44e2e23ca75590f73833a3c3948a7f4988bcc4e55781c4733382da3e22ab0339ab2b1f8af4462e399bebe8d156294e7438ff475263551d398934753a3fd463551d1aa8e9cc6e9563fd46a50de910de354912cabd1a0af48cf443d248b8919e8b19fc44a78932be970703796c37a654ad53fc644c5258b82c9d64862e79438650967f15e3fb95ce15e3fc1c21e5e4cd0f83a7432a452616c2bdab2f0f76a9327337a6c1bc1bc2db9d3625e4b439e54a127250f73791e22eaf498e7273173cd7416c49498ab37b9662c5)
(k 8 5 12 0x4699c7914249437a851a0f331314378f22ac7998a36ae5b0a1478994450e284e62c446532144e28749ccc4bc9b98c84508552bca14c8a1142993984c972b102aa5d3287499fc5589b5291911ae7378f710746d45621468d11aab11349663175087f54439cfe4a4739c54b194c93c8a8f225707256eb16188c4c6c9ceb1264959f61623896e220ca4f6570f83a4caa3951515643c8f3d9073f8d94bc455889ecbce54c95438915539e44c8e6264fe424f2578a4c55b35f469070a59fe0e26443e0e7fa887905b3ca9546e70b6738e74c8389543393db2870fe1fd3204f4ff2b83c3c43cbc9da8a4d3695))))))
(br 137
(br 91
(k 8 5 12 0x6f97a4443a342a8710aa579bdb32508d4388f2448d57926d521a1fd5e0aa651ec4e8fe8b9c5269506f978919f8991e491999653fc091a6cfe42a4c3d260de8d0de912641334b2442e8c597c3e9a1cc8aa4a5d909e55e0ba24a5532832d2cab296579be62990e64cc7ed2c4550f0f1fcca4c52f2bcde9115e16452c96654388ad0c8bc9642792523d95f1bcaa26655928930a2552528d8a9c5b28b05d0de4b4685110e8d0ca9d5883f93a655086f14aa111a23428a2cba2a4558de1bc6587a2d0ed93887f21b2f157979bc4a8fe45d3f0e6154a30f45d4c4850f398a514b256caacf21bc99c3c162939f929163153561e734352277)
(br 73
(br 151
(k 8 5 11 0x1dd591fb5518a22e661bec63f47e9deaf3d0de43d0e2130f629317ed040de7587ac6576134305b438aab65630b1266575739d44aba320cb618e857c3d3f9d909948fd18a1d52f3fb189924440b14244af87aa69a1cc48c2449551375b225d233f07b3ab324667e526122fc4c98a73a8c3ce35321e4b90f102c52e80aaa947cfc2a52b0f39bac2e57e292bf39845c3c8790f3dd2686455fa23b0f5241627739c644b8defd2a877212810a2950712c2512d91d3790fa1975529d)
(k 8 5 12 0x948a395c3c4692562892c36821c5233f1334585f8ef4b2e857a342bcdea97b8a1c740eaf754c84868a97b8fd172a94ecac2e9fa3f4f60aef74660e1233d10e234bab2c76868b0a98ea1a3550d20ea19751614338a346a8dea97b8b92441eaa486a3a554e9de1e44439555bda1a7f20e242dd87843db4b6a91524c50248446acb25a58552cb14388572c4f621eaf199fcec3de621ef31a99192344b8a9b6c94234e68f0e7079f841e628124b19107a5aa44395323ad939bf65652c5f1ee7e94c5f9fa7b1192c919a5c1d16ff084d2cfe2e953988b0c75212423146291a51dbe4b4b9d883d2c32afe8f262475faff99861eda4a696bfa185590998c1c524e61658a3fd532524aa4965495b218a5b262929fc8ea4ad93284c4fe90898a4a7f6cafcf74320e8c85964a5da1a467f17))
(br 85
(k 8 5 11 0x22c90bdc998bf3989589123e675f5bcb71718a7b895234e62053b3ac62c847e11a7911a951098b9d6812d89291b431ef1948cfc468713148c87962bdc6291a7340814b213cb147ea3417d8a7145a8445ce643d0d468997e91114c27a1e732868d1253890f15452dfe4561e7139bf516d911e55d531ccf21ab3b21f3309d9faa6f727e8b88b1029daf9cc5fa1e1b33114b331886acfc36666a9c3ce7433888b11631204459cdfa3dc4ce867321a8f21a254d51ab5339c3d1a77)
(br 67
(k 8 5 13 0x4696c3ace22c44f1bd1a7e92c589ec234716a83da35631708d9f8a92f8b14797e11add0e2d52c61e0a96aa3c7ea86589bc1e43cb54e27ec3c862a45487938c3d473b0fd5f90911ab12d88488d48d7c2aa650d1988d1524696ca1b06eb4348b079394b64f5d64586f2544796c9f7b258759fabf25c1c4e6629fb953d81cd49a8cac5be932f0a6d86bf330afc96aa2c69208f7d93c72a9c9624a90afcf73f8b86b071b7a5c4cafcaf9559f97e395325d18a316a30d0a38e8a9102c590bde77110aa287154686f0358ce763ec8d262fd32a2c929614a4e2194fd98a55321942a8654ecff458917ed954ad9)
(k 8 5 13 0x409173b4343953f46ac42842fe226cd0ce221a9712a729c51a7ea640ce814788148892aa4c58688f11a4c9fcba0914c93118b3352d1a5d18b0d1984d2bc7f0feb115e4ad2f4ce222a5b299048cce226c95e8d398436a22953117642242afb19bc4c87ea655e072a86620b6b1929fc8c8b139c8458b667ebf1fa3f5b20e650db27f9f86ca5424a556ca657e525210911fc8d3164a2443fa1a9919ced2957d2cf7170e522d4a2c68d5894b2a44885f92b314cbf5b2ff)))))
(br 153
(br 127
(k 7 5 9 0x4eca11397ed2462915476ca242715089eaa5b2fb1263f51e475ce3f490a944867a956c89ebf6932b1b2314d92884393afd8e86c9ca4a824d6f4dadc5e43311fa4d9622dcfd8a858d963a25d3d2c452c551d50897964b108758c544ec75cf25)
(br 139
(k 7 5 12 0x52cbfa3c55cfc376330f26220e79389316ea845c9aa8e92f2e6aa254316c2aacbe1a09147aae6225f552ab1927f3183cec5368621f4d9592f8685954ab98cc44a68a5c1dba45495868a525662d910f95a6221f2b13fa1cc52a4747295fb28a34bd43aac649f8e54fe87315cb9c7390e29452a1cfe47820e84a1e5f4b10997898d0e7ee7279193f4acc3e564ae2b49)
(br 135
(k 8 5 12 0x2a4b12545c9563756f3f2824f4e72ac24365158e90d8484acfc62a0e41d2a8b9d8a1a5424ca3aac1c51c65ce0d528a2c86a866aa5484a8d56122244e6770a28b2124252645cbc8a8dd49a556e710fb948c518ae79593f25e8b8ad344556e45542738d522a40a8c4ecaa40ac4868b98a90d8ea55269d0ee51895897b65f7551ce97a766c9fb3d2766cc352a28c849272f2124e87751b9c1dc8b8c9473b5c92b50c424eea30e686cbc949198acee9287)
(k 8 5 11 0x444c52af3f10e488ee4651f5f22a0fe3bd4e22b724a18cf2256b224ab150d1c6c831ae492a86324745853d6a98b5115943cfe232f14f2b26e8aac65633f9d94323c8c94d92cfc9fa961633f14f88becc7475b858c6462c954f119aca124645bc956249cfdce297490b1bf64ad92928695d27f597d84d9c45f28d2f110a243919a5845942fb31adc3167a2c63213c5f9291949546e708b8887ec9486c64ca274356222de4a276325f48a4e5f07))))
(br 149
(br 73
(br 135
(k 8 5 12 0x8aafc7b9fe1dc8abdcbf9db54446122ab141dc995f8ff232464b33b6a97c62a2a204fd5f96228c7fbf4be31462c844248b62afc44612a338d6c5281dce2bf6c9155890940d244669a84850e93558b854a322a67ad52a24da53559db743f83b9ee55459091ee555487bc648b328f70329fd0e8b528a8d244e8a975cbc7b92f2fcf7459533b8aae44548492f17258cee2b430a52e516fd248dd2428abdd095488f1ec589dc3bb9c9d9fc23e2e3d84e5439dac4fe5b09e9fd6287222948ba6e9c4aa42454ae53a95)
(k 8 5 12 0x43a7e628a5132958891d0bf2c67eb98ccbc5189d24ae5ab9713152518a555630d9f8a910da5888d65627f1fa3f53a1734b50cfebf739253f486a741b36f316233997c1c09fd56a30d0a99fc5676454525031903b8bea9c66af4b1498ca5e5ef71f6222fb9c8fd15983d26961f620547394787599cd90676cbec8f1b25ec6c99dce6f9785c9b2454ea408dc5185c94749077458777eb646e4551d0f68b424ff4b5fc5c04aac3310b945d55fb1d040bf69319a5849632913667e364fd9c8fd15392c6642ff))
(br 81
(k 7 5 11 0x1225f43cf72c484909408b90f29b528fb1fd0f588d92126ccbcbf162a4909889430f3dc5c49502272a56cbfc2c4798b8f711c1432f9e54a195722c438a048b0f9d80b76f47c5c2c7398b9f72f06eb54a8a95153ca130f88a1c6c847a84ea3143194cf23f41ad1e8d4086ca548492e25c439dd8b0f0956cbfce2ab)
(br 161
(k 8 5 12 0x4ec172998784469a798b9ec9c87f1ee9618a7987b9c4ecc587852c3c5f1f6242c587ce4f209137bed62ab1518888d2226ca64f62130f25e212ac8d512ab13dd461f1106758b662e3142362a910e248a8445b644457f071626289924458a342a96295888a4b154212a71235b30f559cc9f8912853f55873b647393d97a44255ce7f838b11cf2f08b6cafe2e234a705f9ece21e48b0a56c9627ba8c5c236b2264aa25471526121c48d212953c85f159486733b4593d364b148aac5888d628554ab9c2a52a8b873978a79f8afc5e1256509159a8c5c9e8a52a446956a33b269492a2a4c5c2949b17d493ccecee254c573a1e1e63)
(k 7 5 12 0x4447ea1b510fd48891292eba68fd24abab647e8ff6cdbc8bbace33955c294d97fc840feb1a8826cf24c9546aa469a294ac84aa46728b1aa2094a434c5354a5ba9e488a9309388912db3d25e8b90c3caf9f64be2e2c45f8fd7f9498baad4241c3797f1722eff6c853c3c292254ff511aa72ce6226c90f3bc5c4956247487a54b16cbfc6caae285ee3545f8d51ab59ab8d93546ad5cf66387aaea673))))
(br 125
(k 8 5 15 0x4642468649cfc4988ba184ca4c6ed0d2a13b3902958aaba9cfc31862c44d95588b1567913a6ca5452b16a7439088eadca9cfe530f02964b3f24331509550bf32c943fe4b5317e90cc4988a992cfc6e93f92a63434993f1439c8b0c567f218892524a495273f11b391264e51b31053c567e9482c54b3f58e4a24b3f98d0db317222264d97f8a71dc4e6a2b727a1ca48d364225e7ea11167fb64c63744590e399550bdd64c6879fc449894b121aca626343b6686162d91b2ff03ba95516ca1d4656488ae4811b2ff04c9cc439d46f0b988d455221d6e14b256291d23a730633aae6335718a142b7314474e65cc66ae26db26514a8ea22287553fdb24c4274ef4b27ea5a1c5b94b8c91da8a64868b98cd36ae7127a445aa1dd6e4fc8bcc68624ab98ca45272f)
(k 7 5 10 0x2942acaf0af9fd4c294e33b90843d0c43a4c4987ba49ce5f192ce2433b0a5a4824ccb555ccbe3225e4bd264e546e70e6b191eab25e56c9f9fc2589546abd261cf2f51d2e4a136e707f4bcaa950fe6c95721142545b2731ce55a8c425464d890c952fada4e6317))))))
(br 117
(br 91
(br 137
(k 8 5 12 0x3ba7447a444790a28e8509f42d344687f7dc5d5e15e7727c43a2e8f4e9472ac8d01e96542224eed5489ec1650e47820cfc3fa440ba776aa75420aa84b544f5aa55a46222743c87f4793abf6c84e90947c3cab3150a7315226f174e91722e9d4f89945c3250a5454d8bcdd5e54c5253d9382bed6639bd361e26495132889dcb8919a6890d361e212915598c90921a685cd964a545652334d9b89123d57179f90f4f439cee4326e7322e3dabc4f8733b8a11c5529d22a4c95e21daa9110e8b98a8597a4c4789f12226491a6c3d494988d11a950ab928774aa44155f624d22d58891513b4d18cc573897c544fd57251314c8afac32f8a947484bbcfe4abf6c88bb24324ee8d05d908d5288c631515849e55e14493c5455266928872ae7b1d27b0916323e4a15e7904fa694423e7eab21ecb3107931b150a8b)
(br 139
(k 7 5 10 0x26c3665e57a2c1ed5f471b212a79579ac7d8a15784ac85167f08d459215388521e9bc84fe7318a3546aa74918c8275aaa136663330a9a9652d0f256c915a48fb5245d13ab126ea4a621654b92a55722258a93)
(k 8 5 14 0x9f54d4714b9289355caf8acdc0635ca4eae4e4b90791c5ab512be232f0eea98994588b5587f24b110f645957150ee4f44ccbd17332995310a8b0a117e772e84353a5b4f8b12fc1dd1f3308b99c551128d349f842cfcf25faac993986a890aac45afe4b111563657f0d24a455116a8a9a8825f25adc44e745ccc428952fc42cfc42c662222cab8ad0cc618a4fe3227e2b4d2544452a4548ca151158b9c14d58c348ca4b11162c59fe7f5308b4662a445332f49c9c5c942444fe2e4912a4576228b8c8952a4739b22555e8b07962a14911f6a488cd366e7f122246334331862ce51d1722154e1225253a7f10aa7a1c64e6243532aa266a72f058d364f0d12225f155cc65270f)))
(br 98
(br 87
(k 7 5 10 0x5193c4bd3644d92810818fa941373727a768d25e14e8d9191345b9c2fcfb1f717519250a32628d2eb54e729a468a514b1744cbe264c4a54ec85081269dc92a12408855088494a293c98e467b0fa0aa751f44250a6b2c84bcbc2dc5d121ac97a2427b2f849d5521f445d2f8f86b42cc50293)
(k 8 5 12 0x1ec23d1f3caac930a0c7d5621c8faace621c90c3d2f4989339c8723e47dfaab89a2c24d377e8928a58fce61a48c790939b87938a961e1268faae2648ca3a471f354898449563e10a8724e7b2f8498c7391f39d0239c9dd0c7323e92a6c8b94ed54385513d97c2484a9d26a90791ec9888f86a5f3caad1628e0ff179d91328f178fc850f24697c24c6020c7ce2670e22c4891c4ce293392928bc7c45d1238cbe124910f44cca0fa5f4492f0fb0f22e879571f3888785f8fce48924a2c0759ecbe12a94990924c4390f0e31f043cbe2644e3f3d8498c4388798a1245cfb13984c3d262821f4c68f55a2d0a10aa105755891cbd0f439e4285162ac97a1cf3250a1224ce43cab45810d1f3ea1cf24c486c8c4f5531f8497c9ca1a5750d9894a06343c7c2b71f97a4c91a3eab849c4eea3))
(br 92
(br 73
(k 8 5 11 0x4aabc87a7e998a3959fc27f3b1169fcaeaa2c43d52c6416e3e8a9154aaa44a889256ca4ed1f8ac9c8b9578f8afa591f4b828e771545eda4cd3f28c578a4c5d3f4b13e5190e3213a8f27c4a87f22e9f89964ad93d9dc7c9d93f5594d45d3f4b93c944fe3e2567a44513a98a5a8c519119ec7e7623e47e973b14b8aa4a950a508d4fd2e3227f4b92c4e2efd1525888ac64a5bf63e848712748d2968f8590ba1b91d3a5b212a49f71716231a96a4d353e25449484d44eaa9137899158fbf42da4a18ca313f4d8ac655f2f)
(k 8 5 13 0x770a364abc9287f4793a5887752b9c8f8d6119456268d14b226fd92a655e1134cabd22132772553a7b11a44c4ac252e1332346527226af3d88ca4f1323d1627b230a98acac45c9d4628c58e3e1472b8a857a8c2cdc6264cd1c99873d454995c5dfa2d67ea7423e9d0af4cbf6267b0ee57a8c9391f49d46e707b8992752d471727e9e93d5191328d53239282cc9497212a31194e88b08b549d4b71f1321c5525187545c443a9193da4651abe5e9f22692839a548993339ac4aa0e263494424ae1131524675117258f9dc3f4fa388f5461ce22e3e5728c5891322e3f151317388b14b2acfcb61131f7e87e9351139a5522ab))
(br 95
(k 8 5 12 0x43d4610c8ab664e47dfac922647e32b105f49db29906c962730f647c87b65928ba185d1b2589cc3d83bc7c92a2a60d52d964a2e265448f91f87831c7c3cc3d928b9da1c47c31c4e864655e0750b32764c4d1604acbd2512b098f8750f63a9c498909a198e26c951b9c21258d277398c97a3e283110eb512764ed9518a30ab2f27a15e4a1ee5f1f39c47d2eb189a7c4ed1d878afc463e47c115aca5419ebe8b8f91f5464ed951838a544651f9dc548fbf43667e11753939412873b8fc953aab)
(br 146
(k 7 5 10 0x11f49cec1e6434d020c9dce979718f88fc8d564fc632aca482752e87a3bf44fe461471f43aa53e23a9312efd57c4c73ac691889b6447a4ca4bf55614d499238f849c9e929d4d823e7f132469b22a9357813a57d869615f4b15f539cc741ce9b93cc54717)
(k 8 5 11 0x6ac7d372543ecf48fa6e2bd379e88527e616871f4ac741ab1f908baa72950499c451a565f558e82bd375512726cee47c9b5192f0bea357b56631715e25ee78b93d13d54a4e5650d3d25e9c851d7e62d52820a38b9e67218ca32ae87558fc24979462adf6282a308921d264ec7151bf407738a1d460e28b55d0e3e24cb5d642caa310f33acbf448d461165555d0c8b8553b9593f53e50c3c905472ba4c545262e49dce24c8eb9e1e2a4933f43b87791d0e3e0e281152989d473a3e8745c98a1227b0954d365e274263532b9312a9151238fa8ce34311742a7e22e898fbf5564c454a1c9e91554c7d4908b2764e24d52d511f2243b8e22ad262a474388ab494f50afd4f83a93f2f1023aa4c9ea2a4f5aa8d0f645d264f5174fbf55f13))))))
(br 125
(br 81
(br 92
(k 7 5 10 0x4ed0dff33058d0e2f2707554897aa6560ffa1db4c75717e0ff33c4ce24cc58c9cc610e267257f9c475548492a4528ea8b0433a8fa633fcec52824ce31507549aa6a213c294fa44c3d171113e116930dd93a7cfeaf)
(k 8 5 12 0x12f127270fa44d84a929652d4a29717499fc5792627cf20f24328e2acf327318a514b8ba4cfe52d53252623c849d2cfe54a54528aba767d03192686a5499170770fa8ba5d0c1dd3b2724eab12593a7db27111644d0e3c83cb652a5850a1fc93b6499c54e245c4a9393891599a2c1ed367909545a4c3aabc822ca9509dd2d364be4f25296495362cb2593c34428851125452642c9ce252c8546c4c3664f1798838aac2762638a1c4beae930f613a6543939117430ca87498929ec43e8650e4a1fce28742cec4284dd2d2792abe3ac914244521208891e54a4cc58a4c728f2af04f9ea14fa21421526889043c83d589f54e042aacf2215627d0af3ca964a09f10b134389ca4c3ca148359055c950a499f43ca94e2c5))
(br 87
(k 8 5 13 0x5c9ec6c8c98bd4c2e488b1456d51938c94698b2f3d8314fe7b4f8132289ae5f0f0518787f8b9ec9ba964dd4d87d4d6f131259188bd4c908a793c8d929b1163e917465ca464ab85b92aa4ea0ea4893f2524e8b8b798a32e52e88b49c14512116513aaa4b7045276a0a364a1fd273a90445d522dd3e5d8987521e3fd2c23b53ab81dcecfe6f13a1bc3a9175121a92c9e765b4a840aa4b70ea11792d2d3622e855b9ad9226f0f1121ed03211028c95714f278787d2049fd5c4a6da53c3e7a2148bb24890e53ea06426b1174dd0a11a494fa416482894b4110a24e0d1205b729f503136289522c9e8752c8df3b1392c92f37c5c1bd2f1213dd4d162048f1908cd2d273784c9027b8b9fc22d1211944dca7d40b157e93)
(br 69
(br 73
(k 8 5 13 0x4ed3f52c952a69d83fcfe2221ea7a1c4c4ecbc1f512226557285554b143f89f5492f13f3f22a55c3db2c905521c558a2b97f89f9384124e9089cc86da8e9561e21c43b550f88adc41c4e6aa366264a8c5adcbc4be265cd0c628d91b329a981f52ec52dea997f0892a9ee27199d83e9b2630f6b29216cc4e86591432de261729e9444bd078c96e877295522e7f6cd2e1e0f7530aac52ca8c8fe9d1318b84ae5e22a598b9c686d99f82e49c889a19545b8b9a1a76cb1710d4ea2e48492a76961729d37cee4ebf)
(k 8 5 10 0x872ac2ae66c5226bf0de10e11f2531a6d92850ab15721ac94a4840e2d539c3c4c92743d56430899d9327f5fa8444d2f4f97212a9796c3f85526b556e3146f1725fa1c998876a8712445531ade1e2fc42a7e7e13e4488942b142d87387ae52f111252b315a18a1a1c8aa34ab8987fc548aa7cab9992f50c8a9c486a2aa72ae1e44c21f1397831c3d324faa41fe2e14b3f931979553210d564bc2665e4322e7f87d0d7ed9))
(br 73
(k 8 5 12 0x9d18b21b2cfc629172e53b2f11e1b3292ae5197afc4889d22691a996d6284753fa5aa42563a9d6489d22e53aa572172911923262e325360aa8510ae55baa4173190ea408ae715f8438f71d2456e9d2d87d2448b98a648c94daa44d97212a551b24660e715fa74e70f01de4e254871de1f3b45d9227eb93652327e7fccd3e1fe253516eaa44c91743899aba756e12a22e959588ba5529a891793b657e7f1579783965e635887d16263559371272ed353e2267d08558841e7e6327f114f9558a4ec9da74448fac51721ce2618e77511555b49dc944ee4a43e5f136293b132448733dd4e333f1510ef574e843572599dc9d7e97)
(k 7 5 10 0x24e49d3e0a137c8c43c3c4bcff92ccd2ec5095998873f92310f3312b0f4e827e460f7233fc9c50dfe2565f0f6cb243154218d1722e9f112bf6c89ca6c55172910853659244d7e9d0c94e88512a2a93b432fdb27387844cab190ff99863226550ee7d07d9293389ced0a1548d2268988b152eab)))))
(br 137
(br 85
(br 81
(k 8 5 12 0x49a24dd1164f94345512425272711215c3bc7cf21131f93bf43b8954e9262752712743448458957fcc449663270733b84493c31458631deae45e4f436c9c40929f9988ad343ea7cbf0772dc7e4e1dc22516489f5fa24a45115498f44888fbfd2645612630e73aa7c1ee4b3aa2ce2b908544885364ae2150949925287538f9311272521249cff6c9158f91f42898a146343388811121ad1d3c8e3151d43fd3b0a3258ea15fac907b445121f50f17e0f2a187c244247d47a1457e121f4970ea24ce23e99c4f68709878678bc7cc60a1a3cea214a097cfa890ae8488f4288749486912224720d5425f8f9e47b8a18790f4388fcc4115268912543e830d2f90f133a5885a9c7c9e71458929c41f47a58c443e8751f5124241f52f1f38a153ec5)
(br 75
(k 8 5 11 0x11154c99a231f09583d4453838922558893f43ea7190e2279114fd0fa9845d7ca4d4ca494992c463f272a624d1f458954884493caafd1339891f1268fd4e4a1336ca2c359dc1498f9562a5253d42a241563e2250a9f7eb243ea12212711f61e3fc873f512225624a53309f93c95ce22c246c9989fa4f27e4fc498fb0f45d4d0a1348d0fa1f50a4845b3f4aa89888909544fa14b12663dd167909f428b596d131113e1e49f0fa8b44bf63ec5)
(k 8 5 12 0x1432770f1211be4e484aa93133a18933e887a4e4eb90a11268127a44676f7908222a6a251f2b2227393e66464486a69dd0e1ec521e7390f39e32911124ee1e4a5255b92b093131a9c7d133f7e8479610e359476870f3dc1e67e4ad1d22a2251f3311d44cfdfa214399e48ea244488742adc2267e26289999c6868b64b64928934c87744895116990e6899387bc8424c893bc3c57db21173b87d0c365ee3644f8fb1f398733652727388950e7257e9250be4a9444281fa4cbe5907398a248e91207744956922927d07328a2e4afd648d554c932642c285112d53992b0f1b212a890de0e65143a14d507192b66be484d96ea2d6e9d)))
(br 98
(k 8 5 12 0x84a142d88f96e76d54385b11f25e829785b8bc2526a912fab9092161e284354852bd2f84d5cf62c45497e5b067448e55890f21f2f84a4c878415889308797cf612a122e7f9232468f09343cbeae25e871267d87a165611f2dccc0ed510fab1216570f9d98c90a662bc3cafd2f3d88505f1ee969d96c285519dc3d0e2fca597f1f14a3ec3c578a19963e2bcb60189fcca2ea84124be895fc5c57885426a62bd7f2f49a2c848fa0ea5b4289e9044914b9ec24429f5620c62f9f44b9162d9d44584925e9a64852849848c4b76b4482a4ea1fb338ba531f13172888c5e1252c92ca63e932564c54b4584c62e8b8fa14e29f)
(br 100
(br 157
(k 6 5 10 0x15111f8abdc8ec3c4293d27a8b98c45686a8a1cea22a9320842a1c4a96142a4e3aa912607e6743a964b91d2261efd1498a899c96624c4878ce57d84b092a8ad463a8d)
(k 8 5 12 0x9e90b09022a4ce74088712ae73c904424ea11624ca31d4250b610733a8854849389fa5c962e1732b1b2267178f9473d9274b43bf4436124c4209125490d4552545b9ebe17d2b23e44a7c328b6738f68b4393112b1d1ce47697258ba349884594e4b7389890a6b2624292c3586b10933a2c96e73a8651268510949909428ff08522d4993b9c9e75a686cccc49e5e22d7ee70d6215129f2960ca50d279289f4294d1621612938b87709e22e4c5fe3d9d48ba4e968b1234289326285a4cad0e710a9ab957105ce39e1e23f2339c73d3442aae1129f93885a6dacf628f3d22a8d22e73ccc469498b893127435f93173c9c7fc3d1648c98a4a8508b4993142d248b97e7fb665663))
(br 92
(k 8 5 13 0x16c1e8927d0e7249940c65b729c42b88f1ce439fc4887a8ac9cc6b112a22cfa12a5d25cfe12f4f632e50ee95035a45ca4952a5d09dc7cb6755488abf447cb62252f3312f959539dd5c738bf8ba9b273183aa3e510ea24a51728514ed344ac84c9d7f1721e1dc3f8f57e0c6672d87d0c6454bcece223e87cec8f9275fc5c7e8513d88717e28d942fdfef7459c42b92a1242ba95167f1163f5fe3f63e11995b94a1c26ae4245fa2e4e6332a4c24a7d258f61264b22c7a4ad2e2544588b39d52750ea1d5161d69a712d93d117314444e8e7248a6a4c49b748bd2ce3190a6c962a22e714ec9c4ebf4ca9f)
(k 8 5 11 0x24f093fc49e2e2134b3f9ec8687b4b88698c739fc8f408e70633c93b0ee5f1e9ec3f63e15f4b49e2e7396d12a5022e4f1f15c95888a3ed51168a9264e893184bd2944b955224f2507593c44948ae52e32e538a7c23a494490242484a2e4e225fa22e2091418cf7229f44e9d46ea04fe2971949c1dcf62aaff45d0c9293a12f84d0dcb4d0ff4968693c5c5288b6e822cb74b13add8c83bb74255eed9a8cece293)))))
(k 8 5 11 0x41d191224aca511a9587919232f792895072cf61e99ac443eda48a56f783a5c4f9273fcc62948f9437f98ce2a30ff11d424c63cc3d464c47b93d429264e89d11e9311e752628551c1e4e2ca8ec3c2927987a7423e47cb7338391f10a4ac1e1e974db24588abc966627b077f8792c4e527a86e461e27b111119f8891e4733bb54929f5ee0fab12842947d3b9e4448ea394fa4248f91f3e9dcf25f1ef2507fc252652449bfd2e29452bdc22a1b093b877214f74f9c546c5)))))))
(br 114
(br 101
(br 131
(br 81
(k 7 5 10 0x1127f0893f846a567f24a89a122564f556972f70a1c9c889468851168718e32087236968b21214632468c65f8f891a3f0912350899b9c864908b38ae4fe932ac2d898c4d2e0953f9943f9f4174934b9c5720b6e712f70c25194086325c2f915469f5120fe7d26645c64f29f)
(br 73
(k 8 5 12 0x2e8711bdee49c37ac71f1b94147c95a5e8fcfd2e39c25cb225d3f629392dcbf2f5dd149788c97dee0ae4f4f737cece722b2f13d3dcde21d3d27e82504f797925160b721e5e5f5dccc9784ccbcd616e8c8dc9d919978879ec7c26509a992f35c9d1626239cbc359654be2647d0f3f1dd2e11a2367e4fc46d4e3f3b09ea644c6a63f9395327a4fd0f338ccbdee910973893a4fe662044ba7f531ce2ee464fe76712464ba74af84fa5c9993c149f93f1328bafbdcba22c431729d4a8711ceb90e748e66a112b73a5d0e7f)
(k 8 5 13 0x26c3d9fc0feb78da2c47cdeaf0c54392e5b83893a57a6452e7ab716a46c95bdcdeaba99cc35473cf46aa2d6e1bd56314279445365e13c8d439534fc8aa321164fb9cbeb225ea5a1daab727eab39ccc27a8c893c952249e8a974c94b12546a5c9f88d2d8bb4bcbd0e7382b259a39cc84a5c4c498c65ee6f55c4c4bd760b595cbc3cc6c086993dc9d2e0c68fa3489a642846a96d2249c4cd2cee23e630674ba99ed5e2bd2707b39d32432be1bd275798cff2311646cfe39c1ae962647d31abc9388293d4669f1b13b27219fe46045379ac46a4e8b12327f2f11257e0cd60e22e6b29718a8cabe8e5b2468d8af8872393a7e7f898384b673a464307f222990fa8989a2e669f)))
(br 123
(br 97
(k 7 5 10 0x2367103fca6268110e51916829e4434868878ccc65e2329d04f899e4948949fc5593e32445299da467e7b09e21d464bd1608b3cc644e9fd7229a9d9fc3d90e3f93c3fa5e5ec3fc9c9b9d9dc21c6f97a2d231514e29ca3978870c5899318c97c4ed0e7f16a3fa067e10e9110242a8cee1bc3fc151689)
(k 8 5 13 0x45892c9cacc6642489cc48a66495156a825d1b1303c8ef15518abcc626d59da1c4e94b4892e1aa972869f9c48a8894b91525e7e8d2f81228d89cc44889726291469371f3787db5447e0a8a97c45a7e7b113af80fe7e7b234b2973f931444989731509786886a2a972a89d1f6971fc9c48848bed2e4a62a3ec7da1c8a90329989151165567e91286aa90d12237bed0e28c4ec5653313895722445a644588ba9a44ab191150a24bc65224144891938c549228d128d97a4c1ccc522319a9862d4d3304c6a6c589d7cdeab))
(br 125
(br 138
(k 7 5 10 0x224bb12aab11a9708d267215b9474851b28d8621c6aadc9091b51b0e9e7f1a6af08d6189189790c6556498d530ca38c3429fd0f3f043ae4b61e451ae6462e422c3cb4e8e919fd213d9311f5230d337ca5129f)
(br 140
(k 8 5 11 0x9f8dd1c508874853255d123549f2dcbc246a699a4e9d9331864b8f67f24e99a7e8e0d349c844f926a112749a2c4597313e5b6985b579ec4ee422849f354b69797cc413b97c4d0e51cd34f93b4bd2630c49cbc21c939dd2c4a6962865f5d186278a1a58ab42cf5122433b1259ed1ca8821cb67fa3c4c5a98629cb72f3dcfc24d761fcaf0afaecbc24d2e24c875d8bb57e3cee09748a66132559bd4390d3c5792f2fa9844ebae124424d2e57ddca8893122ab9ea167e1bc51a4d3f23)
(k 8 5 12 0x4887f4b83dcbc21cf67fb4a6413e97b8497c9d2e25f271691c3619f89f939fcf6b90d398931264262793dd667e13f9e9336991c845792754c24e5e61aa69109fa5824d174d37cf48d9339b91ba9cc51225e8b05b1fe8ed32461fd3eaf3d8af1328da4f2f097b4d1b37a7d2f2906f5c808b97a1dc2b90f20b2871bd328d08db84de1fd3234cf29f4b83896e2bca5cbc3faee57cfdc227d2309fa3a469513b2dc632f93ae427e7f918af2972f15e489233fcfdc2246af1fc978599193c45a564e9913f6284896f2f2467f10a9f938536b32f0fe9f699e4f70d)))
(br 137
(br 132
(br 79
(k 7 5 11 0x2844bd168c92f535a6790e74bcf20b625f6f69a0425ed3b79e6621a6af28e465f24608a318f28b93929111a4c8c57cfcfa1c33328d26891a6116d52d84c65337222b5aaf2714d458df531a7233f9ec69871564b60ba7d23e24d0a710d679519272b25b2534517234d33511321f48722a84fe97)
(k 8 5 12 0x2a73f088a24d30f69324e9712621c994492f5f3f9312635344498ca63ee7099899a2e4ee72561bc8745cdc14599a4f2926693d35135f3f83da467ec31273f824d47538f84652731a046a88cd0ca9cdcf6995785792e9930cab07b4b8bb25c953fa4c3f97661a1e7f230771bca14984598c4cd16c3264a6a6648c4e8cd7648c91d5d4687048c9d16315335d946932f8a353437946c315e990709f54687146628c537a4d1209373a2c4988cad532bb2bc5355ed33d88928c910aa9e96a0f6439ac38477359f522990998c893a44aa2448762a4d2f2f))
(br 130
(k 8 5 15 0xf297469a7450919231e52e8aaed1b4684bcf5c229a5aa2c468993d94d49a5e4e12e5a4df2952429c97a2a65a72f23625c22a895198c4a4515a74973a2d1a1275aa5d3249c8a88946a8d271f29a2345c9ee46af12e21a69a4e999187b49c44947150f29707d4ba65ce1cf570994592a91c9d262252922b1b09373abf27619fca69454b8b9264a6a2cc6264519e451a243093228cf297468389129727a98a8dc2097a2a6448e8a48e7a8914b9893d3e93d253232ce1069731ab853a7b3129323a29e5a625c4cd4515055cf3312af29a3a46d30979ea6f1b1319485d5c8a14563e42c9cfe9f)
(k 8 5 11 0x8724c49c8c499161bc933f9ec439261ecfe9714649d2e28c8b8f8314ce46cfd5649c1ee5ed321c69a2a21d2e7d4f8314d32367eab1370a7a6cbda652c29c7f988e48d93a7eb27904b9f4714f87f08b31a7c1452e9313eab9389328c49c8797892cbc3f93138a7eae9723e22e5e0b73f3f9edc2b912b3792f70857d2e4e4dcab9f81fe4b3f08d9f89f9fe4b51087ac843c94fe21c7f8d93b0e29f90b844987b73a3f274b951242e149c485c2bb11aaf02c90d2e5d8bb1ce4fa5cfa0f697499fe4699)))
(k 8 5 12 0x93a7c27cbf4b07f44a9a4f64f2924f2f1864cc644a469d343c9474b4f8c324c879784ccbe33230d34c652439191155b8892664c5223749b4c28a9969a5e5e10f41237292873f25e7a09369a2449a864bca49192e8751c7c9d8871a6919793e1f48728c27d46798a855a443f88c9e53ea34b8d309f518a348c549d89db4e5e1f4792667a978f88728c28e3212e51c7cf28d01fe4eb9a689d1465125d0e931465c879a687d43a7c8c91924eb54b8498fb3d3fa66470d07d69a5624e8950c25c7f93a4ca19438da8c4269213f1b13a7f0f3454b89dd262a52d2b296b796e515272f98b4e3f05)))))
(br 97
(br 135
(br 73
(k 8 5 12 0x2248991a7b073224d6234f73f08d8a8733d8ec88843c54ca0f66f738e6226469627b3fcac7d89b0be7f958511fc9b91a7433a2a0fee13d93a17c9222617f2b44dc27b8487f05d2da745192926c7f2875d11b3f48c563219c6b0e65151b2b44a0440842d64ce3ece60d65d28c439ce560e2236926b4ec73cae46227231159196c16e7f3b0e635cacbe113919ac4a4fb9ecfc379157dcad12a91022128112784974b2122a35c927204444de1447b73cac1ec252a99e944ce2433b39cbe3844f4ba5137c4d1223313112d55294150c4ad534d29a50e270512594b549796e565522565b8aacee32514882a65e4be771940a1e2a8b)
(br 115
(k 8 5 12 0x1375328626ea65713610f3b11f2b17221e574bc19ac35889958af98d1e29b2b274a555ccc5392311953a947b27933277131ec4cd0e50d4e893189b13c1ed6f3f4e8894a422b139989fc6d4e8726d525b14a4ce4610d4654a4499ea650c496867b454c6a313a21d0210e528f71b21a9fcec9e50ca18f22467e2332944c6cc62da296b255c5f929ac52a6c5c8b948846636873389ea7f05a19ee567f2121fcf21143c9295264e51448890ab99844cbe764eeef1952888d242a6aaa88a9a6c4c8c94152d022bf4926652696473cc962a8b)
(br 66
(k 8 5 12 0x113212424ac2a6572f8ad848492f41482882a450958d35133d12b8a843a9e7b190e145632282a7051c8e965f54c9417d52496324fc91c94a8ab3152b34d95c444449bcf45862628c8b9eda51248d1125f15548b2a6e9109bda686acd453d8ccec4389b2c48489b3cc8c1ee9b3c9ec9e2347b1c48c96214a790e14bcf63865689a693b0f244cae2a635184127695944435c23853b4ad0e3dc4ad0ea328c8c8954852cbc4ee96898a186f97dbc3986b3794b3344da51749)
(k 7 5 12 0x37a44244c61351689133ae92f9dddc8d84bd4f1baecfc21a7e5354945855a9b292ce3ca8ca991c945b559459025655224e434886f17c2f9fe460ae3f902a6a2c4a54d3891942502424a6a2cf2a329a4648294dac9fe6e2c47f92a44f65281be9a4a66e1ed4f55109518a355884905379fd1749448c1912870fe0f27f478acd366737253251194889b1360f34944d34c6a30ae1fcd611a5f225464daa47f2b))))
(br 137
(br 69
(k 8 5 13 0x52d270fe0f309478d303944afcf74711a9292524a2628999d3492889949c686ff0a599884d6e4f2f2360cf5f1463dafdee112a9236e12370597cec988f63dc98ccdfe2fc70c250524a29a8949666ffa1927109a694b339787bd0c2a5ee242f7a1afc14b499991b82cbe7685044d0e2a48446c5417e2a2e54a7f07b709691c26f22b5fa1afe7617f059382fe63431524cc9888994d2e87497f95f2324ee2a164514eccc5fa1282c9e5e930d634d2904098d13099991523c564b34d0bf23c47decc70925305938d34364a094d368f2714a7712784a0a49e528f18a948c5464a6c9c86466672f22aff8db9c40884a0447a44b24dcd314984c9c3fbdcf25144ad7e42502712e32126e93afe26f0d526e24cc8dcdc54c48ab771a1847dee932784d351206f1acc72724e9092782b4c2d830934de7f0fe49d3e1fd197b9e54b11)
(br 63
(k 8 5 11 0xa927e934aca694d51c772524a69b2573c6c439263fc5450547c46564dc51dfee7094a3dcf318d97c204be7d84f96c6f242a6c444c4c64143bca5fe2db9e368906f448e7444f21f67fa1511318234eebb07988c6e0a2ec9326e7bc4652a50e72788531953071206473f17e17391aee7f2b8881e51f3f24c319a651cb616cd3429cf1b0f251a372b2f9235247fa4c9f9ef1112b143bd98dfee7929ecab85b7b8c611516dee776a8770ee5b1ee5f928931461dd4afb1a63dc3189f57519ed7e1155498c4987724d4abb1a6fb044a152ba392b9b9eede20aa508c9ed222049110d2362aa942a1c3dd53aba4e7f3b)
(br 81
(k 8 5 12 0x32865408409133131a140c7570931b70844c25a6770d312984d0d3355831a8ed328e8d8db9c38a6613ca927663ab810ae13dcec149a1a1676777b85f05f3c9128524a95a3c528e12667bd0d0a0867d17c52ced1277a3afc10e5210c98a1646112ab29a9e9195264a8514b11a3a7c499314a4226628511b988a1a24b3cc652e711a2674da1d24921ec34e36850c52351254a4cbe2a52914d54a14468ee4cc55cc50b492461e442d0cf6e792bfc236853c8828794c6562c424e565fa2d5e464ac46a4c5eda68db9c34e622e61b3b8a824494a047935b4c414b68d23610d1b82885279c54a2134d0eee10629acfb2ae73b4d1b98924999a6262215a64b9593d446365f0999dcb617d3335ced120818484f17f09629098c8a770d5c4ed15b7af6d30bb9dc6cf72f)
(k 8 5 13 0x2768517c7718aff25e24622a710a99886cec48c467e8724a18ca50eeb5888868a555a441dd12b573a3c2251a21d5212213d52879d89f13e1ad12a910e0f65955a462227c44b849b8878c89f0d68792a66a910e3b843444a99f9fe91428773fc464be3d9c29d09dbed4337aa526f7109428494de851ddfe0f2779f8958bf2f044c6c428d72b979bd4e224408409acef67494a3a8a4ae6e1ac7b0f677a6b9c48a742934d27f05888559dc95cdc3da75ce79089a486b4deae424529ad228547841422612ab3cc4424a3cc6eae2373f2373311b3ca0b572da153ed3043cfd2f12f1ed0f3b468709f44864679478528a710e528873d93e7e8d061409233ca3e2207b46ac42f82f8f66f959c41c51a0de2e9c4c2771ee222f78ca12810de2d88d8aaa526bb))))
(br 123
(br 136
(k 7 5 9 0x4fd2f46ca912227c27e374d09199cfd8a13e299c4a793a244889122d122675dbba7e52479244ab16a2d5c228c89a48abb6d76471903faa64e4a44bc9e793da662a4a695691176244a370cbc4da7e4725)
(k 8 5 11 0x25f0d09f1125da349b829258ac8c70828f0f439182e6373108b3f9695251a1bc40d3427a1d521fd37258a92705f45cbc938a997d2449e5e49e36b907b9c97254c961b3b24a28652ce60a0be44cc5258a84903cce6472509baa6462368797c56322630d028e8679828146793ec962b23a48891136b24a29254c950f3f112a51c20a3a19de464e438a261b050a326eb254525548afc8cafd0e93159da140ce3b89ecc4de438a5b2c665e14b0d9981dd234b2ec244a8ae49fca45cd264b152720a33992887b294910f2f50e2b19918177433bc8c5c87b92c344c6924c498cbd7227e40a87290773fae4274dea992c567693))
(br 127
(k 7 5 13 0x243330ab93f053c855a244cd564d9e5472324291c944d91684cacaca2a0ce0fe5f28e0b2314715109a6c6e622a5159283f85f51c8c99c24266799b92392c56928505dd9d29988276533116e28d524fe524a523a4c962a117210911467728c8c5d9172b82a4c59d2991894929389e44a5a629b29a1a8e36052a7e7fa194394c6e564ccb103fd5c18cfeaaa9b433da8c28c819493f247493cc564ae7)
(k 8 5 12 0xa94591e91067448b9112633fac447853b4d3b97a8c9b9122a49ba258a1558acbc4ecfe0f67f48cfe3287112244a3112b1a693f5590e27eab17f9fcbe3222c5f52c2351243927bf893a267f291279490f2f98c241223fc9d7211e22eb727448488b52f83dd65293fcfe570525e1ed462e4629a6890a344d24a226ca39d82764b3f2322d54554cbca5a8c8c8ff1b4392f1467b4a42a519979514667e8784c8c5b93d0b7988879ecbd4e3844e547239288729a2b2878d9fca8a4aa38a9151721464727123549275c8878ccbc0ef315190e2eca391890a4f238ad5d264fc9f81fd7e93bf8bf92b4c699315f8b9172a597a8c2e672929214dd256992510aa5cbd470d10a26f4324224d7e9fc95a634d2b162466424ac90cfcf72527eb93fc5676fb)))))
(br 105
(br 91
(k 8 5 13 0xf64a65f31414a684f9e54a2946327c3d9054fcfd692d8a52629b8414d7599f9e4fe0ff3f2944feb67b48c3427e3646e2a18c4587b488673fcee1a2144f8f64c83ca9517451298d9439d9fc1328b52929424f69182c7c9d81ecb2939093ba491b949095083da547745c8d9173dc252211622cff432764f943210fe2864212a7f27caca846f1b0f621677173c87f0fe39c6c3c9ac3f87f2c94245c8bca52213f052433b277392531b3c9ec4bd524f87945a424ec4ecee45d0cff150a1a72948852b9e4f613516a58f846cec9487990c6c2421fd2198d24f254c54489534852915390c5cb22867f1319dc5c90a531b3c9ee4aff1420fea14a62e2ae798684f9c6322843cc343fa52284f31717e1fd2252c64f61e43ca9454a4c54abc3d8b153666464459e6424644a942793fcee2afb)
(br 95
(k 8 5 13 0x4788f9fa9451512a30589fca28952261a7b52c5c27a24e8925e92850898fa848fc949082a8bb6944c451649c45ca5052224963f172d655cab88544c16b6225472f3da7c22495869138c962037abe260c6a34292aa58b89993138c65254f8a512197a25251131525e5fe764eca192c642cb194a495528593d84eca3aaa629544c5d26fb0a33d85f11347d127d9250a4552127ae112e3cc95421ec8f8f214213cf27b90a5d6214319d127b25c484f2a108f292a38aa154a4a494c543b9024ec4e917438a9438bcc48488ba284c6966b07b45d6e721ec1ba2a8ba1c7c8ac9526ff)
(br 93
(k 8 5 13 0x1432870915f2f09922c4cabd4b1712e12e8d4794911f11058c442c623593cc367eab1252e890cee7e15e770fa3c8990f34982cfe46284264a13fcfc42532af8b84969a9913f4796e5e7b058a854a4642554b1749bec9992f0f33111658a320dea726c8b27e7f3cc354a4149bd2c98a0b433d846c3533125589254c9173d8954154a234b1257059f9fe360f3254bc4bd264927a589fca78932665f0991b9c264a59084cc862614a79989151624cc865e162991625f1c22c4f244c7d0c7574c9ee4a48c1fcf214a79a6899a34e31b14d4c8994a8791fd624bcab0f2b18ac95ce45413b050f7172763dc85022428aa128197cc4549628bc9526ff)
(k 8 5 12 0x2ac89071a2917359452451b2f27244ac453891122a7978972b29158853d1556791124ec89a49495889722e894f8a49e42167ea4a2e8955897c8ca725c8f917508a128cf625c9492356e8a7b88a369f28646d42214a125694933a2a2622ab84c4c54890cbe322854d4a53e11357a7c48a2e93448a31472f1121433f8c93f8ba4c2863244a7cf6fb2368b9170a11e4beab9888fa92771564f8911e51f0975593f138db9c8fa2e939482531f3b8ab2c55950c6e4224c52562ab0b146e462a53e0e7469e5565f0a94f89f908859f8a94a6369715624e5227ee709e9f8e7493c9ee4aff))))
(br 93
(br 137
(br 73
(br 151
(k 7 5 10 0x14491a64849159987ba98838514eccc20612a38c9c494850cc5498292e2c458a949222c97124a287d8296cb28d0b246502c513f2d93f3fc44549a2d5e461034d1733b0de2890917c25572512da762aa9)
(k 8 5 13 0x55c95d4c98a2a2e5292428b5f8b124a1c6521f52990afdc24a4af46cec0a3431d86a9c4493b821eae774795f232564cd2b2bc999fe7655caf2567f91c1c1ab4b989230fe5ccc6a641c908e10fe7b2569325959071493db8516ff2224c499c660e465430954cc454a18a90abc4c68b6f1259dd2cf71718a7082cb8532494d58c8b12771507730a949da128c97e662641dd62e1102c5286ab9aa7114a8d2485ca333b0e1424b94784685139a3c76465f7231193dc5cb625c3dae45c8994ad840f6955cac40f74d22a3dd0e47091c25f93b414b62eebf3fc709632312546458d464641d215fc5cf62c5532a61dc45074b964ff3f11a41d3f1aa46cee2a1c4a11bc51aa61cc77469445187fa993f1326f6a97e46a9))
(br 61
(k 8 5 12 0x8d38424a5acfc8b70ae45aa5f1904f275c24bc2ca356224627f0997b84e3490a529b378b89924b430ef232869b937119a39dedf174787911683921a98c5a3aad175f8a4d748cc6c4c884ac4b0a649ba47434698b4597846ac44688d5888f40c2440c645591e92a32790e224b233f923a187120425cfe5970a32999fc440ff178c846c654a5c88d246469fd32af0ab1fd1a14a7f242c53c88d050e7f2362aae1245c424f223d1aab8c92150c8d0e27f83148d4a48e127f4c83fa3495a2292a644fe47190236233f91a2e234a6a7ab511aa397c25c2a1)
(k 8 5 12 0xd5142810f28d09929622234b59792b3f890c44212e15886523532a14788d102a507f35a655f230e15894a24ae14cbfc3c8b17088123d1a4cc99314e112e8483c9641f6c69747a36221f43ea9440b148d50aac7088f468e123529af858c9458cfe460712292c11b05abc8e5e2d52f1628d0bea99d9194ec9592b5a92b4944acecb75f162bf08d3c962ab1193ca949d895a35624ac8b97a5c4785288f1fcb284d7c3c8fe84cfd1a2948f079ab9fd6255c1de8a6f97c8e2287)))
(br 145
(br 73
(k 8 5 12 0x255459093d486ee0e128a3d633f18a8ccbc3f9459f86f3144e947199788ccfc50e6221e332f84b9c5885946a5e15e37a3447a5e592e6620a19f6932b0de5b4ce524b92d8b951c962a4fe224f446ce51127e5ce5e4fe23630de5ccc632f72ce50ca4cae8a9982a657454ccbe05899458944ef57054cadef2f4784ac5d5e4ac958f68f4ccff0707382c5475f426933918b2f958c52ce2c6bf491370583884a84b90ab274c223492948e784a066255d2b1362e5531545e4aff)
(k 8 5 13 0x1fc9fbdc4792f3d84dac497d2c11ab147d5d0e1632f0fa2c53646c149593f9dc55ef492663f87923e0a465254ccad9519587d4b9ee5e25e77050cb33f9489f93cf24bd472514aae93f9288fb6c65ef1107f5288d264264be5295c4bd324698dfe1dc46bfc1e4868f1fe5f5592524a9b25f2b2368a84cc84e246497c84b1abbec2ae2a88a86495fe1525f12b21a5e5ef737877111465c224b114ccbc4662a26488b86873f0a52665f071328498aff3da8426d2f0e74314a1fc86c8532fb379051fc134ee264c590bdcf6af0c54b8c54383b2bcb54d9471099fd444d89fc35333d2a2b13f840a6c529629707b5aa64588990bea92487126d6a8721854a1c50e4a4ce329920e2370d26d333d12e4d86750cfeb131843cbc9287d318a5cc61254bfd46e7))
(br 153
(k 8 5 11 0x4f408f5ba8636ff1f62dc98a4dfe464499255bbfcbf1508ccbc4be32a17d93b1431b14246e63157fa9425f3b25f11438c51fe8d5587f0fe4393c3f9dc4665e1fd7f177389294b43adcab13f3fcbea11192c57e25f735b862afd5711398b112f45adca49734d0f2152bf4a91b4657287043a557e1dd625103cadc3ba1d62a51562dcab4a93d4bd322fc8c932e7438ff4bc9f8ab45b9e1216e875897cc64ac2932f2fcb3110b7398b12fd2fa1c54478811c57f1911725f435c9114c89b8ca9462a7e2caac8b758cfe762dc1733da6c95fe524a48cb250e2a1c549d8accee2b199797d2707)
(br 141
(k 7 5 10 0x41c83a8c25e33110f64b91a484977d9072b298c847f92b263733dd4ce63ec83a42ab20f17a183192b84ac44664a2faad46a112a3148d08d229fd2e1ec3d98c2556a1ed050952f85aa54b6c14f6633fcfe8628f074644c60f432132f125a989c9e4c654bfd46e7)
(k 8 5 12 0x7f5fa4c1fd264bc3fa4c7ba1c149784d8b1868bf1532f8aa8e7623255c5542152292e15fcec5c915468a354843c56332f49bdca493650a12263398bbfc5fa2aa280beb188b9cfe03fac692a12123fc44e61fc4dc443c87f3b87b18c8bc2542b11253c8ff46aad464ece7524b9276a90bf9d924524b6cee4a286e78bd14468655885f45c972934b848bf5c90911b6d54a8c8b90d9f93910eb103baca0ae7ab9fd270714a4556e28d172420ff315b89792c6422f4398a6e46963155087fcfcab9ff2b090a04acae6631714a8b8c54960e18c22d73318ccbd26fb)))))
(br 125
(br 92
(k 8 5 11 0x246a0c1ca0a4e1ed6f2f24e1fc7b918519ee5f1913326687838117337f8a38b94c51c8e871503dc3d0792831ade2a2dd331333f92e18d47257f893a5c58a8e462a47b1531313a224875496f0d1125650e16ca331c665f5722a5592b2d8912a5ee10e6f22a21e1eb724e4bd1249cb64548787afd1646443c3c3086317492b843dc64b6bf4b845c8ebf21e1ec99bfe4ae12567fa5ea90f68791797c6546116a514628d4a57087a2d7e519ec4a8c21ed512c8a324e970ce4a122631662ab13fcec899193d96e26497c4d3e464e15184fe0f2549c3da82465139890713f83d04459ee4b3b0ae1526f4494d4652529a92916533dc5c225525b84baa416cbab792854a76332f25e8aa2e13e3ebdc4acfeee0939ecfe50ca8c95531337c8d26af)
(br 95
(k 8 5 14 0x1ec308894be269f10f8990799a1c113330e3178adccaf0630449f5427b1338ca1daa1ed25152635bcec5b9330f6852423de2692a8516ab1193d897a143c844b850aff11321512226428fe891e471a19171c6327b5287918a0fa7b3183c95c3cd04929ae768508998d1224a7d8ca85564fa8c868438b1abc960e1030d2c8a1c4c988f681948899f48a8a30a3a5b844598a27f173fc4cf681089947173d8a325eae22a4548ac3cf68b22a1ed4aa31c2979d9c63224255252e121a1ee424850770a5455c9231462579171173b116d5c39292534d0f721a9c4c6a921258854b8490c473519c51293)
(k 8 5 13 0x4bc8cc3c9993355a8421e3207145cccb18a9194a4f6931259196e3fc89c3d56162870c6ab079929ed4609728c7f5b266558b11ed364fd2e2ac3cac5472510d1ff254d858a1e975592109790c3c898a94be4a3f0895891a7f51a16762a444d132113e27e7b5582067ae192c654248c247197b9127b21a9287b0f72589a7cb7578466aea322e48632af27228c812c4a9aa64a146918c8af4344688748c64a3071021fc8b122af2c9ec54ca115321d2329163392c8439149da1a949c552972424e431c852951843c64a9ca42bca38c8a9abe534389a2526c5)))
(br 85
(br 137
(k 8 5 12 0x424839bc9091122309449549da1e50c8ac1d2620e850e715e8f095192121e43e8622e9d96e0e4ce22892ac644f89f838f613383a7c445ee7b4487b1f4810c63b94b13b98a14f6222394f94b27c398f4968951b844596a91848c8c48917534989522487a44977384b8bf45a4c4952ee73185b2d487a449d8bf49a2c458e73da362445b8398e321166121c48e0a7d12e435628927e8d815cb67b27cec8794643492a5d629370ae444652424e7448850f6a122243c6b1ed0a43d53092b121e2c492853187d2153e8910a795188dc24424f2426570705ac1e3228c7b96430c254209ef71ce8f3c9ec93a12252e78d837909b6d4c1e9ee861bc8105b1bc7a5d10242473c9cf65f88a251642487a143fd0f738e78891927f114990910b1b13e0e517113ea24589462c61e232226530f739e52ec5)
(k 8 5 11 0x37c1c8c8a192c3c41dc29894e1cd121cf331ce10e5f50a7c9d96d44c3d16484879cd2e41c94c3c888589e5425f07fcecf21e5432551b145aa86254b1465464cc8ca8650d192699cb525c23e8ea373ae4398734489cb85092144f4fa20f0f49a247f83ea161e794b82fc2484a143e96a24c7d478ff94a241dc4d42a842f90d0bf091f4ee7951858bdd0f0c644ad458a32a309533843cd67b0c693ac52e2c5473b0c68c8f743d1911221f0793ac52e22486ac51951a4d7323))
(br 81
(br 141
(k 7 5 11 0xa12764a5fe491428913938889c444650a9128472534a144a1c10a7b45c53a1e121ec8744892c8c8fa4a871127b3b92f21e226899da468711283c5cc6b12261c63e0b6890a98f9c4ee2a48912e25e2625e4b6b42a7c1057fa5e631ed4a3856225e8750cb104396d529f8f90d27258d0c438892768752c65ceb9)
(br 92
(k 7 5 12 0x17e464c64955223e5b1152dc1c226561fccb532b854d2dce1234551f289c445491a2b1f2890947d2ea997a4c1e6620bf49c669611f8a95c8cb9e860e2e147e5ea50f24acee435c2b112e8b9c21c33148c70c969618c652bc3c8e25b45a7c4e8e21443ca943893b24a8b879fe864ed4b25e49c244ae770f8c85b16291a564667649450e4b2349c3dc27b)
(k 8 5 13 0x8b22b1912b999fe2323fcedcea525241c89549c20f20f72d92ce21e4c68945a7c3848ac64fa263194084fb84989290af3b8ac647391997c24e2295570ae73ca445c248a931454e3190a5a0496262494fb85129321210f84a0445d4a8924279117848889e529529c68621e890f27f126a5a2e1f4a59d9c6320fe7114b40849d2c49cec4338c6497c2421845e8693a585b24c7342a25c27b10a1ee1252d121427110f22e5e4bcf6390979ee22894388542413d8ca152213b91ca4e249212879179590f19e768910d13b70c1c921ec2f915128b1113883fc3d2e48cff0b70f2b9232128fa5e5ea9499211e49188710e7b97c25330d6224a4cae46486770f5887d27ab10499fe6b1ecba1ec8d25cfa890f699907a588942888a2484cc5292d9c53ec5)))
(k 0 0 0 0x0))))))))
(br 84
(br 97
(br 131
(br 149
(br 81
(k 7 5 10 0x4d9130f2fc7f857212449ad114f9dc398ff3b90e1d443b14c61febb17e433387fd247fcf52546caea121215d3e930ff06ebf218fd1fe77358224d6bf0e2213491a86b5fc3cae852368889346e2a0b58687d1d64a311260c93ac94628dddc86235152467710e8da848aa4e1215c388d67548c849150c99ec26270f46d0a5f)
(k 8 5 13 0x4cca49ac888d603cdde9b3d99a6c438d61ae669313f738874dc6c222bf93856450a237799c3d0e10a4e91128b49978890ba5f60e7b0f499cc8a8fd4982d48937d3448a92870de9388821bf49391c1ad155a9279d92745525508438e2b588afc42492b869215d421ac4ee7a578893d49c3c628d90f2924553f21d142db335fa245713f8890d27f11224e24f48da668927b1189b15ce8b1ce25ee73b91139cbe3fc7e8ef2f4d89d0bf134991311116ab9168fb39dfb2f149234b9739494245c951b685f84cf417dab5988c3d0ebb))
(br 134
(k 8 5 12 0x8b2ec56cbb9796c7b9bca0a4ca68a6c95c28527e1ee6f9989fcbc22cde5fccd0af348c3867e1c33f928bf798385172f1491c3459796c25e8b319bc5350aa0afe6625ebb91c4425e51897c3d234d91b9c9989118c5c96e1e1cf2f4fc31c3d7624a6b7b90f0def706b649c5360b92dcfc43aec48bdd261ef3f0775c89f96cbe0bebb73cbc214e7a49730f2820eca0c950a73afd1639c73a2c5250b0f12542afca08634297d473b)
(k 8 5 12 0x2456a2da1494bdc24a857bbec7b8fb929110acc3e222e5cf3384aec878859d9412e45aca5cf1b1f68d9113edee9f2b645443c66263843856b093cc42497decb6771e6456665065e51487c95c285a487111356cb6773cc5a8418a8bf92a16762128127a8990ab529222a97a1d0a216770f1022d8b53148c9134ee5e872e9132467a2d8888ccec38912852522932f4f6668dad5ce8b10e43dee3dc877d85b494bb898bb09f9796cc90e12d9771384862888dce268b116384b73b13e2772543bed0a93)))
(br 68
(br 149
(k 8 5 13 0x17c42a9c24df6142878d9cc44e664368a3ec7d86389a7d8ad309fcbd1b02d67f2fa48714fe23098991113b151429f7988cb5446d3f8eb9dfe8b1f67f85fb149da15e622d1522b271173f8883c9153791523c4422dfee78d9fc8884291a9f2fc12eae8dcbe122fc42a226b09f1a6bf88d3484911b6c55e60f27f173157d94923284a53237fa8c8494d1cd4210f11538930f2a725255623157d86f424851722f8de933587f0a111d265f8fe10b114bcdf7710a1ac815a93b6a97c9791b9497288cfc5b5465c8910deb988c55170f)
(br 134
(k 8 5 15 0x5d1440ee8ba3c8445c9c49890c4d3b45c3c4fc9fa1df64fc8b27e8789869ccc91c3c699370ea5b0be511bc9313fa09dd1713a49274fc2f9461728b4fd270f22a9f8935861e6994121f4918c4c5c915358428e516f79d843d4643e965b12743e268b73cbc34c5b9a73b0a6b15a65dc38cbc698635fade7e8b8989792f4ee7ed37d88b21c34e933b7bc443dd721fe262832f25f13a48a31c44de5e4be274942822e7f211a61f7219fcdca6cce22f30f75c86f06a5b898a342838a7c910c6244eeb52162221e2fa2c4597493a1ea30ee29c9d9fa1dcf1b)
(k 8 5 14 0x34c84d0c69c4516f70798d949a5bfc24c7f1265b9d850a1c5b8d85cd7d2907f3cc6c5b915978352e6973b45c3c8788d3f8d32227f2594b21c8524cd60be798b5456caa11415a83babb4197893172518c843e9ab750cf38ad248e8b923648c645cc561f3b0c6799375057e69c451613f2722b0f123a4824e47432771b87d2cb71313b2768225f3b2ae53cf6322333b948f3226a10b6454fe9f0f2a710f4993e4ecff5388bec22d1b7f89120440c6e1e3fc0b73f87d2ca590f2dcec4f493878949dca122a1bca15f8ff3b09e9bc91456770fa1840b1622284e179a2c1fe22e1e9156c43cfd6a13e85122a162c6e260d32231b31a27610b58d91146e533d12628c7fc4cee4a53f231ef15044c6b61a29574467a4f6964f4878f3bcd14e1b2cfdf721)))
(br 138
(br 47
(k 8 5 11 0x2e65eff25e2e6770f2462d48ba1bdcb29762e696247577f93b0a15dc3def252369d815d16875089f22c45a84458ea932588da7c5da4ca59268b3b85b1235ad2c9b9431b0b52da373b46c4c2ee467b8a38790f3de4a1a69f1ee53442cee868b11622e7e7f8bb116177234999dee772ae69845d0c24d173b7ba8e272110a1ee7792845c3c24b49afc4d2646c8d94d4588b5acbdce1dc7bc94ac8b9879ee2edcf2f0852356a215471b9dc3448d2628d298d851a1d19979515661a524243618ead5fa2d51b15597bf5ce22c50d167f11ab91161f65e90846ae6b31122224c4990b513fa8e1f2b)
(br 40
(br 149
(k 7 5 10 0x10af314e214e7438d60b98daec39e3634de68b3b869a1434d0b131a653b9e5e4f1222ec4f245363ed111cebb438499769dbec4588b42bcebe4448514ee71729d979bc15d461dcfd45afc4bd722e6b22e4912347e52d1329dce1498888b5195ca74292722ca30ce37ae5270f)
(k 8 5 13 0x9b10ee711b4090a630b244c2e65e35c3d2646d1373a2c4d88b5b842a2d7e126b0c4c46846cf7439d444c9e13de68d9dae65e7724a21c9b428fb1368531826dfe3c8898f2a39397775126d31259795924a91a19250ab499dbdcee46487ada7ec94a1879879ff372324d23a1ac6f49893adca2a76bf13335692ff3bc4d17211ce11339e37332b2f70752d8eebb21e6b4691b09d8fceebb2226b4884694343bece72154e475110979d476e71ac7ba4a25f0d3dd7211ba596cd309dbf56e2e54b79d26264bcfd3dd7e34c5bc853339dfe774590f0ea0ce3bc4cf746ae5273f))
(br 149
(k 7 5 11 0xfd06498dfb490fe2d4c951851cbea2508b52ec5868f1d4bdfb5725e1bdfb3b28e9d86f5d8a3a22878d8b51234ee4ac92fd46fb14d4f86f0f33f4583fa8c37a7e8b9d88b2927306f9d8a3a4ad50a11651ad5422fc176b2871499fc8622f30ee16b2f8d8aacbdfae7)
(k 8 5 12 0x48e6eff3dc498ee4bc69d6de67bc949b83fced92fb09f408a313b4b1ee5b94b79a2c1eea364d5d0a0ee6f13ec9498f722cbf1169f5087b9dc518b524a8b7b8a3b79fe771307f4bd0e24c8526693c94f7266f3a483ba272f0639b85a9467529a8ca1e5f1b7385d93b4f102ac8acc4d6b2f24a1662607716526755c9fe770d05c9e5fe7b843c6cf7172f38685cceca2972fd44434e5eff1232fcfe4883955c94ceedaf79283f96f4b0c921e961e56e8b0c916cea2d5233b09f05b79a2e922369f05b3b8d68b5aa1422d0e5f88d9d53ea102c9d4b650a4e2610aa7088cec5b488f750a1c7fa4df73f))))
(br 47
(k 8 5 12 0x7f09d236a74291b5084e96cbb49c3c8dbfc16abb7b8a7126bb52dff1909316e1e29c93a189d0ea444b6935d888a1c33a4e77131263e8a352c9fa1e16cff3b1ee4e86a99c7ba8d26bb89c84525462344be7e5b53870acb2527ea749849cfc5952f49c3c3394b51976a713f4293e51b4e2634c87c4c0cebb49862c3d3f53a1dcf0d1921fc4f94597a8e1216b2f738931094be96a37f873a9c889767f16a469425147942a8c42686146c91fe4a146c96aa4e1f2b)
(k 8 5 12 0x27576871c2f727e2a6938c846b8622fb0e78685dc45137092114f1b292f707153b9d134381d576488ec5d8f744d22771c43ece638835a362273a9e7e4f0931de261767bb152b7d91112797c4c2ce2e469d14eb4d97b9e1a6f136378a326d0a34cf71494ad02a33b93f28d130a392ae526ff14b498939091b4441c34b2da22a709d2da4e4a52497936a71723889b3784f1c413d0e6f53b9c26dce29e7e4e91313b3f26e4a938689b2521733d88aec7386f0ce9b42a9c1f94633a1a8886773a4e570f)))))
(br 73
(br 93
(br 139
(k 7 5 10 0x2450f14d89c440eb45469cf0712221ee72b30d3883ba3573150a2cae5e1d55e212c5508730fe7115e959d47db14b60ef2526e4ec88cbd4b92a54a2a4b13095d16264ab651aeb07194a922450e0e28eb66264ec9129289a349787fa59458791d699164a2120ee73468af489074ecab2f12b9784593a83d0cae878a88d2430f4242b30fb2c7490a2a43e3a84cbc07f1de928d8ac1d2add)
(br 159
(k 8 5 14 0x434eb24a48d2b2888d4add618d294adbb0f24aff0dd99925445d63161b07057bae224c8dd94bec48c4ebaca1116dd87850c44759bb2f7d91d455ff210ce4ae0e41dfe4bc95c1c91d0e1e1cc2fa043547e4ac95cece11ce4add7232f9d47588f17d2512b88bae1e11f2f838eb2e48cc8df6452d8276464be570f25f0721e91bedba8708f95897cae120a24cc35ce5041d51aeb21a8a8ee510e2276d54be56dd8792f0bf257f888895c465eeb11b1522add7d8fb3ac8d3fc39d3ba8c360e951aa46919a985917c46828954e23ec236572339b761e3551522a24a8a9ce1edd9091511ad50ef3b1216ed4d22f70979c5214a91d41c1561e4ecbe2a38442450e971d2f9ee755085f0fe2fd0c289028f0ea8888f7d9144ecec438e22325f3a8511c42f9d4388eb154ad3b2f2d8e10e614cea3b9451b13)
(br 149
(k 8 5 14 0x3ac44c47bee461d67f297238391573d7ca891a354be3562a2429d7588cd4c40891234eed56e838a1ca0a5492aa64a43797daaf71aa1aa92db6a6505729d05b354be86a8b09918459444e8a3070a20b65f83a55cf0f14592846c4c46c2446c960eff21e43ca10d88cd35ce3553217c771a6c521e89899a9d14a2222b7c4c51572511114f6262544a96d725f172289fa9d8383791b130a8bdca2b90860deab945729d8a90f0913b91a03f289dc91234ab15062d52ae1dcbe951f68993b2930912a7ba125587d4c1dd2a40a75ba11efb0289d50e1dd1d4a911b19547e9f61d5723ba749e840a1c439d4a1a4c25d72f)
(k 7 5 10 0x11324b0f13b928c52465f070839079295c92a367643d1321e89adc87a2608b899453ab997c541d68398d13578751133797c628954ec1e1e2c74552c5c8b2d9e274d05134e9b5308f464a29d97c8c21f2f474ea5b52a1fe6f6a89d758714bc579253791597bdc389c21fc39a555e4946acedef0f6e84e95f1d3dc5791d4ec3c7d9ee87c443dc47a325f379132530f6eb542bd8a6a90d8e90d15efba2cbe4721))))
(br 98
(br 117
(k 8 5 12 0x2328693f23f0742420f4b44e4a44e3f0da0bcc9f851cae324946995e1a146913ec1990f0d119a6c3e433b24a8c913113ab847cf49ea9e7f25878912768f8a34895c44e3e9fbce1a4fc648c951b5613230a7939a629c90abc4ad467f0fda49a657a9913435cf170d320e41d1e29b5122f4987cae8a43c9fd056948842d641dc69cad3f288d340a46321a71715948a2efd1922aa7e3ec9157c3e421cc25e92524ef412268f92ba4d1425e269fcf6132f)
(k 8 5 12 0x2bc86a8c4383896c4782d9c6da2464b2b518a314657cbca3070a338a244de8a0a3a28af0d21221a9f51a25e65651726c2469fd2e326b7fb4c519170d73f578af21c92a1aa30e65188b9ad5e5183953111a28f3698d3519c51228c4fc952343457a5213b97964d643cfc698751542bcea5da9892cbc2ec3d234fc8a2532f0a29565e6b28d3f214bbec44895a24a79382da2f27051252892d9755e22eaf091d4c4896d5e891235793b9f9294f93f97a5df62127508b9d89f8b84fc5d0fa696c4f88987a2f0725e0be9f2830f47c1fe56a184c8c2f92f3881adff2b33841d3e43e5f2b84a5d4713))
(br 92
(br 117
(k 7 5 11 0x1e63108f89c35111dc848ee4251135a24a09078882ea7d1722251899c445c799751a2264ba2ce21dc3b9c422efb1222362f0f979ac3cd3e09d1e234ee0974fbcd1738c4cab2521a448b728e824ae5e1549bc5c7992f95c4d1b1512b2d8772bd1a951462f85f2124f9cc4fa2c3f91557a551a25489a828b11335a7c425259784bd5f133594f3f0d653cacb675)
(br 125
(k 7 5 11 0x755151105d2272f57d044fa5c49e8a55d5125e28c43a5d064b0709d99a4f2313b41d164f90726622e76b746c547b8a2c343893f25838ab90fa5c95ba12a8f0fe7523488a7e2b2b1234555e22caf1cd1a22aaf037cdd5f45449150ff2522a92c3dbb17038c948a4682dc8c893a82d8ba8d091d052546a5445c75928754ecbd5e4446e8fe504e3251ef151d53f3f)
(k 8 5 11 0x39c9791113f2305197c553b8f96c8aa5c2132f9992f1ee890a32253e5ba58af11b151ee5788d4b92e761d49724a3b9230727699a5e4ee3f154589f28c9784aa362a2bd124cdba8b8b8af25c449ba4952e6b1412464a8a857c54359eedd468874ba2c4492e24b4b3991338844a7c2b6474aabcea1ac57c95222bc25c8b35a344f8d9579d62a5b9f83764a234918abdc1ba6b4591f20ed922a8d7ba7c8a9090e29f47cb6a30ff27efd92848cbc8d8aa5e56f3)))
(br 100
(br 117
(k 8 5 12 0x4ad3f11f8392387a541f7171e7239f9073cc874ae83132562473b7d94b4bd412aefb89891a8242cfd1f11795d261f451ce3ecd320f513893b0d35190f97d164a41c9fa489f12b4922644d2fa8d14698ea49d0fa4d66571510a4bc5bc961e2c2fd95869d84b0bf49d93b959a7258bc7444e2a20a3a474751352f13e4ee8b257d84f4a32de274d12aa4cbc5056e1ce8b2587c8447e8a2a737aa94547c89a3f5525f3d9f94555497cf48393d97c7e5709)
(k 8 5 16 0x4bc97837a2def1f102204af0d24e1ef1f51cac2b847a8cb70721a43646147070e226c9fdee1a4345195f1fa2c565e51242116a786890bdc7b92f84a8e56972461c475518571022465728c5451a5de61470d0a34bbce124349d89f25e9dc7e562932b23b3b90c55eed307f28d3f9284aa4b418685bd149fb551d8a857c5c9295997c1c8e886c751e4fcf757c8ca2fb0d69589507342a8d1e27e8bbed5e12b0d256f728a86c24be27c2124d19d024f89f8fa8caf0b7578cc5790d7d9bc3892f4ed218f97ca28af1e66b9193f8e9ce1472b08fa8eb30d979462a2bc13ee122af727b0995a8e0e0d72f0d68d08a46945424a2c3c84a771f3aa8d2f13))
(k 7 5 10 0x878c821e225992c3c4a90f070acc761e46c4c8c94229dbb213ec7f87dc5dba1128b1e70d0979c5bafb9086e8dd8aa248e9d4799bb5710d2bdf62973f7fcf47f8a5bfc8bbedbb2f3580d6af8b894a3b177f92f84b752ad3)))))
(br 93
(br 115
(k 8 5 14 0x4384dcbd46eb2864ce2a26715a790918a8791cfc9481aca5194544a9722fc26660fe9b12a4c827e5fdb46b434385265e5c8d61212aaf4d98c3fa8e2f0712f5188d69853d6c3fcdc164a28734c1052aa309b438ea4a8710593fa556a9991c344d86f22cf25651927a43e23070be41d1d9eccd0e46494a332312a10e632a30d247615ac449991d1b32f15186cfc4bea221cc70f91cf5321fc7f9728710f41d161fe59439443f8410b28731bad1b2b)
(br 91
(k 8 5 13 0xd997c346cbfc469aafb24a9e92a1c321a1870c944862f433988d4641ce5e5367b3f9982555e2be5f1d23b2511e22a4a9755f217db74908912427f1213f9cc16a631e6324446325f4d928770ff53142730951fd5e6390d0e1e244909fc3f9cc4263252e1b338bbac3553f0fb31cbe862351714b8b8cc4688b25f176cdac6e9176a90922e5e6399c1c5855e22db22770f3b879758af23a22c95a987714c6c95e8b9dc3dba4953751c1451a1162350f2f1229791b3b6cc561a364244fe35abc47ccc424a2bec9e1dc7348cbc97925a5c1c97a4a9d88d6cb762e1e40a28b38b643f89ea3c6ea2cf2af1b2254e123a11edd29cee1e699dc5aa0e990f24a828b6487ced07459d42d5d69b86ec3cee1073a8888cc6e9331d38ad5b287296444509cd3b8388690e75086ac2556c9ac77142737596146492a13171b2876ea367f13)
(br 67
(k 8 5 12 0x4961e97892b751b23063838f78986302f98e563ac4b89cbe120b30f01e656dd87a8cab983232b59f86b2044667f1d23695a8e1f139db5411691566567d809e71398388ce272f05b899338489121f3b958fb27f138bb560e4fc1c65e8c9344fe0e27e84d0e1e226afcfdf64fc3ca4251c3e764cc4249aa34843f89fbee4b138bb55d613f979c44ac918c9349ea3a25e86bee8a3dd2f2fb8647110a29c49e469072c28ea4a90cbc928c64cc86a3a92c4cab17759170df0d25448444e7f3d11b0da29138ead525918755142c92244c593a93c9f85b2d61e7f97dc2d9)
(k 7 5 12 0xaf43d2b20e578916e875a6645d24a384887c8cdd37c5cff1fe13b8bcbc15f0f44e2f256e8ff0c61bb094ecb629c29ec2912c3091bd138890926f2f2266f57c5daa8d1b212a7f759fe0f72f843e565f269bc90843e42d537abc14e0beb53fcf5fe15e5f37b664699))))
(br 105
(br 91
(k 8 5 11 0x88cfc35913254ee44d372450b0d1f61d428a54ef21113a2a328889ea764f65e4ec22ce32f2367f1386b64479132248d13e48c943189f5f846c5e268511a494894853e26692c4d16758689dc5d0964bac57a7629d291c29dc9453c862e23a4a4891ae8a99a2c8d8e612589934366265745824a148e91942b64d73f7f88ea66a4bac2268b4be3f4584b7422c23e9b130af89cbe8a1e644e9a779988b0b0dee8b130acc4d173b6c8bf2868b2764ce3e950fb5fa7c758eb0ee494aa352f8b93b10b13116dd2925261a1dc6b2268b6eccc7f97e1ac474ea97a2caca770d89b667e27c7fa1a899bb4514e9502aa24a21d6d923b3b2ea3c889411bb1d3b8550de3b9747113e2584baca3a756ca2e4315)
(br 100
(k 8 5 12 0xe70e74db15030d2420e14d9d546ff05b738e75784286b46bfd4624b2b21a53c6d3e5f04ec8f89c941d49f899b227d1b8fc85fe8482be269f01e4df2f578af46bcc29b3b37867136a322cea2543aa8e36e786a5c4953e27c8dc7c13f618f873cbe3b1784bac579092b921525fe3644595cff97852d4145c34282a386c25ce27ef339c1d68222de647ca0a36e784c343ce8b494094f24aff1fe1544790de657474928a736440abe1b2f08f24e9b22e1a1b30d8db9cde12eff22e29dce1cf2f1e7094bc3428dfe3fe863dde7494688bc3447e1223d1786c6c8f9132276b23f2f1ff6d2ac953f15)
(k 7 5 11 0x95a148f9d7093fc449196cbec448ff6ebcc458a29d41ca15123dc225f6714ddb3111ee2528bb653a4ac79bac97a3cae1f4f712efb0bee13ac949ba2624a75908fb3fdb2758956ea6424aff8d88f5152110b2f3cc1de8a1f729248779098c3a85f3ba8c0e3132a91784851d15f607589955098d8849c4a37996d120e31339c9095e1f64a4cd211212aca622fb2268488f2b1463ec6d2ec5)))
(br 81
(br 79
(br 149
(k 8 5 12 0x2f974758776e8eb2ba04799477588b8f88122e221f4716cc543e83acfad922c9417c114be63448dd0ec888b713212eb2ba1441c22dd6d93e88516c3cbacbe750f2388a49aa790d61ad2e718f85f12e716c91320e1dcc64303d0719391d232b97d0ac922284a261e65d0ea88c4cb618d1f10944c460e1fa84c451f4bb1421cba12ed91c64a2fe2a45435bac7706345afc7905f8f9074583cd1b45b651fa596ceab9)
(k 8 5 14 0x23e6282da16972f2120ba5b112c552cd62965b45ccc2d97e6285b4b85cc7ce71935b23e79d2e2b1322a928899785d88bec929250869ed364e0f27549488c9d72eb0ba22c79107459125b3a8e16491f25c8fc258b1b087455413a823e5da0c258a1cf091e593230638f89298df61025b1d6263c8f33edee1d71f113474928502ea46758d713a49e59216c7bbec6488fa5cee48cb71b62c847387d39d720b684c4c44e122228fca4209112531f84c4cb6c52661e68a4462ab944949226b923e898d623c795ccbdd62fc424b617f33b6d6c3b9238fd2c4291f11f84d2e5eeb1334561a92c6cbf17))
(br 100
(br 67
(k 8 5 13 0x1f64b887d15d7252c22474b21eeb0a23ab64ae475ab132767992e4bd0f75c7c39e3639e9a1138dc7c39ce2798f32af1f89cbc738f38fd14a69e647e2699c262a1cf4123f494960e18c8fa26d9013e5ea78db9c2274b849de470d296436367d8be49486c6c86b9e4626c436923864b4b24b1b8391d4551f23e7dcedd71712f758d5475ee3848987bb860e515d72f22ad5a482fa343de3b3b22a4850770d250a1093f50b612123f63a7120e48e2a455d7491e691a9e3f2b)
(k 8 5 12 0x11f23707212eb11684b5489a0e8a84592f13a28a488592c1ca4a522164b237091f84bfc8fa9212e7194a421de1a1e4a89d68ba287722643683231ef0770a12f322622e1a3ac1fd278dc3612e70793cc3cd253611d9dc949792541dc3494289da36ff09b22e8af308495d37071372323a515e6eb8f84dc1c41e2b4913b8a89ec254149e370d73a0452cbe2365f11f8da126383892bac84a5de60758db9e1a0cf491138e91f92bac918d98d88e8f2852471f3197e2e8d))
(k 5 5 7 0x6c9f4496264444756b13919d489a324acfb4b92543c87a127704bcbe131f75b548d)))
(br 77
(k 8 5 12 0x13d6cc6caf22e6a8d93fc871506f6ca2a5061a27c6cca50d3892f25f3310d4390e4b0715e05792c84485b31b25e25440ddc9e4ad0d8d8d593a2c47d258a9253ed2390abca22bc8dcac46dff211298f87790b541dcaf1992b1f9614952b0ef0d3791f43cbd2ef314921f1f9193d4bc84c8d3e25f0715997c55097991573821e5e50497c55e6fd2470f90891b9ca28a2bccef1f04acee877e8a5cce0e90897c3c54e8afd0f287c9e4b498bbac4bc7fa2ed527e0e15f2f22ed527e46324af3dc7b8af3de4b077988bc94fb22e45e0e1de128722e47d0e25f4925e52dfa8fc5e4a43d2324623cc71790b25d6c5)
(br 69
(br 121
(k 8 5 14 0x29e4add14e9721c8c9157f83e8e241ceb3f4391d41c92892a5e233f7b91307589cfc1d49e4fdfb2723e1bc3cbacaf2f5792f113110eb46e271f08a4491f1ac83a1c29907438d7593a8e21ac282eb2c86a753ccfc88a3f2b2da7c4655e2842dcfc44420cfcb67107f578f7888852848f96e4a16ce3074fb142362a43486c943c8ea37c4c25e4a25d2142626eb08688d20d164a23423e869668e75539450d52ccfc3a9030d127a09aa46d26271557b2415e4462745938d93ae6e20e7747e6649447e2b1b26eeb297338686ec741adfe3cd2c7e86b1d70d4690d10da0c1c578afa5c54b69511f9bc4e7e364af1fe868d929749899138f95c4a90a5113789bad92b7)
(br 117
(br 91
(k 8 5 15 0x8dc244ed3d079292716a9455c98caf9cc42c9e230721e8490a0e66b4cd6a5241e9e42d4a788a1dab1913b8d888afe0e3743f88523b1110b65a998c2c353889ce1f251b22fe221dc578bfa4c265e43e4a12292c3d3713226e758ca4ad90715347f5fc46a61dd1110a2fe2309258c90c987a6eaf17e25f2525eafc761ed915e21341494439127f5fc44c71311b15e793a888ccd2a26eaf236260b9a68e72724b4124e28353928a6c9c6cc968f131b2889378e888c4e83335fc34494b093cd62143cabd2a3985b2be8f1074ad652f9992f057c468afb122a391d429b33789c5c9d81d4fe4cc3db2282a2c3c18d0a57bec8790f3b8850ae791d55e475b3136482dc44374c627f5f89abdab21)
(k 8 5 11 0xc53245c90923d9313095cbc44c242fb6c8ce5ec95fa1cac9923f48f919839138692f0b588c1e56995fb9c898888639fccc22725b59130e73331d1c446564464e2664cb664b5383818c8f96626750e61112c98e7e495f6d99788bd251f0bf42c9492bec8fc24578632431f39e3639d1f1364857c9457c6c2272b8a87f5364a1e457c4e374716115f09a0909a68d995cbc998af8992b2bea62bc7dd1e36424731b32b979d4578f27d92f89c5d729f))
(k 8 5 13 0x1fc39afc448dd6c8995f98c324c61216ca657eff1fe326866e897b848ec5499a83075fa1c6e86ecf64a24a25cb2b9112a11128597897172898d86e94e630b21e45c8b9364b26b256f74b9256ed4ce60898da0ec52328a9129299246515087ac9259798c839257bcac20f512d2e1a3c3572d905f98ca0cbc3887183d4d2e514bf08ab944c4666112c525e1bc97ae49497297376a6af0638d82ca1a6397862abea608f9f98ca744c46269f0fe6e8dd49c94a2a45637113184755f5515edd898a9a760951d5731131c1c44e77158681bc854acf49d9931537642b7)))
(k 8 5 14 0x872649f8d9198a4a15e6bf1aa24a874e88708d9ea3a43e4ac9125a0831a3e5f494283ac7492a1ed550818d128f08a3a87996d1ab90f249489d0441ebe29e1e7143b562217444922572228d1b247afe1a282d907789889d361e24b1b6cb243c8631d542d590888a3499cbc47447cbe4a4be92c925e8489143d424cd2104d3fc4e22d58badc4787f5085b88889c46121f44b96a11e5b25697929741adb215c24b1324a5d1e4d6f32da341e51a755c8494b31722e92c1c438790ab07a4a1412f53929257db659224b0d24f6b1074acae6322244457388451e44ea5e4a8725e4bc86a5f270ab11a4911929727507792883b244ce824460e872b85350a5f2e4eb130ea1ac753c8791d50215c4ea229fa1b4d089c74b27542d4c2a8755250a509334ac90a4a95cfe222e4436829d21a8e83abf6233f8fbcd7e9f))))))))
(br 134
(br 105
(br 79
(br 60
(k 8 5 12 0x52c8fbaca583b0b71195cdc4ac8f9265f1314ba4c9439d125647996c3dd1488a6e3ecb7330869994eeb42adc8a8770eb7997d0a1d6854e4758eb82a2b4920a19a283cd02650ee1bc31bccbe85848a30f3a4c54414fe31bacfacb13788a5e8b89eab31b0a756cadcfd33888891d6364cd4b8bbad6e47d251d49f8589fcafaaf1f318a5d14eb231629b87b97bed96d9115ac8973e91315789a36e71134bc7429dce224fb233191f11f4bb2c3ec8cf7558ac96c52e62a324614ecb2474997d143bbde0a23ea311b53b9c5268a44d2398a262ec9)
(br 68
(k 8 5 14 0x28d2311630986f72d610a409eeb6234e222e6e5bbcc4b90a28cb73888553842add2afb1ee12e938283bbdc82c45867d2224dc7b79885365f6bf0638d845c464e2557eeb14e3ac14e661274b9bbcc45cbe922fd0910a4fd8aa59c8a3424999574921337162a7a6864d2464a542ddf72f1d7052567dafe623ed05192a30a7492562bdf73702d9fd62a7a2c5c429338b8619d7418d8bf236256bfab83ddae928522eaf9783aa1426e85a6b845f91e0c4a16676b459175588575d262313)
(br 108
(k 7 5 10 0x3dc7b921929f491a2e70a54124ba09639cbe6f11b2f89397cc67322e919dd0a06f20a1449d2f65c54fab10f6469252624acbd175f8970753dcbc2164e0fb3f12b3d918953abad96611ee518f71c32f48cf648cf74b822c75979ec8d94d9384acfc8f90a6391bad964856e71)
(k 8 5 12 0x52444d0a5287724cf6b7226254fb213134b8953ec3fa13133db2c44eae8c93f3ed1308fbcd26bf3d8855287b10545e625154b390bf428e72bd4b1962a04408fb1f6614b824a9432a2ab71e63e84752b1f0fa474f34acfdd63cd37254f6cb3f83ed244fe3a8ac653a29452996294519d7172f984475963ad6e391ce27b753087390497d169a0f6cb2dc73091e644d4962865d262a46d2e16e7f141ab9cdd62fc3796ea5039c9c86eb9c9250ab11563dd2a2ad021029d1161bedecb102af15ee704be0b2b49bdc8d925566262065e52d1b8bc543b8cb47d3a32d5e275cf232f91f2572f11a38830a74fa2467d57899a3f2548cef130e20ff2b0ff1b31b9d2e12a1f64663019597373f88e86390cdea60e3253865efb0ee4165ef71ce4b902588a30e1b7a047d308411c24be0a61246979ee4bd16814ec4cf6c9))))
(br 74
(br 100
(br 115
(k 7 5 10 0xeaa728248e7e9d0632f91e46c3a9ad2e2bea723cb711b9fa74b75711f45d1bac91749445d4e792769798b645388245c7e4789721222e2b2f4940eb414ec9f1b8fa8c9193b0eb233d83dd2c8bcc64a48ca09d49f8cb18d2e4fc971d8ceaccec44c5e367f)
(k 8 5 13 0x12523f1d2664949fc6e3f3b09fd863e051d04cf1f92c8c22e763d88ed7c493badc5b88b32c55e7622c4bcfdc2d93dcbc4c51565847cf6abcec8e91d9dce5564142aa2484c5432d3d9d9ee5ef71366587b0fe4e9bc8f13f9d9132f4983f8ef57126891969dc556efb04eb84a2456b20d63da5c909332347b4bcbc22c90a75c212f3f2d315acc7c289332823d96cf26f12e4ee2a25c2769d8f9eeb27f658550b19f8aecfc58c563f593b828b842c85f40cc41fe464bcb747e2a4926e1ec594e85f27e7b3f95526f31622c64647d2f13f3b93f8fbccbe0fef34c51317))
(k 8 5 12 0x2dc4fcf64847f91b2c5b83fcfcbf40bcc5f91391c243b83b9ecce8b898c5c1dc8aaad05e62be5e21442a66fb03d9fc732a87b42bcd7e891d60feeb49845c6342bad6e0f73f12613f3fadd96eb0fe70d24b239ca4c8c4889ba466345c9245eaaeb22ea094979a5f15848931c285077488e10c64942add12b11f63787b11f3dc4d560de162e19e9ee5e1c28d156b113f49bae4615713131498ab2b27b8db9c558b14be27175d87b1132f3dc4e513170f627e7b8b89722a7b97ac57ed9))
(br 69
(br 151
(k 8 5 12 0x23e7912e490f6910a34488973b0c3c90548a94528f34089125cb23cc7da127144a4c2c8c3448bf8f84245193a8989b0c44d12b7428f3122b765b84494a744e2a11b15046da52e6f2dc8f87bc852e7b6584ecca8289f9949fb15e65f04965846b2dee7d93daa9bd2649ca6c54256754ee2a27e5f8b81462aa714e14423d4e8f9d4929789d143894e47a8dcec907b22ae75d86f3ecbf1f6bb49829a973789f9f447d2f453ab9c7da7a9312e52c299d5ee147257d875277150af3f899ed924548a9159983da7442a3cbf9fc4d6ed9)
(br 143
(k 7 5 14 0xa339c738794080bd56eb39ce33b147170972c8ab24d13110ad8a5a4bacf3252fc4ba3a57e768b87b28c5388aced2f13738476b73b14e9e946e79cb24519397b9052727924c8a87b227253aa3a1134b9d47f28e76c973b2c828d90ea829fe96454a093b17f3f3d94b251224ec6c8cf5b4494b1189adc9f8a55b83ca8c5643c97d573f2929288949a958a414a08933dd599dc5435a564f4b765cfd92f3)
(k 8 5 15 0x10aab06f659465f8a524a4797f3b197375bbec448c5192316233b9f91122337121475b21e50a08988b64fe2246cccd7e11222666bf9dcfd6e2448513b64c9449c9fa4f4944c4587130f657d3f658af9fc57d966f648571926f23d5607193a4b3b226528bf44c442635f4fe76c961bdc1935f998a532c93126c910a8f9b8c907f65bec9b817d1ac965cae7ef308f8291149c30e6e444ff6f012e75649664a3162244453696c53fd7e26e70f3a48a53cd8a4e5275b8899ec7588987b3cb9d4a28d26c520ab70d939d12c91d6136e7529264ac51c5451a2592294eb5bd7cfe39c910a792b6429d2229dd70518a0eebb3d84924ad91256ca14495b27f5bc4e7e24d7f17)))
(br 64
(br 100
(k 8 5 11 0x2265f28c9b071559f6146711463e89b28e2f49799dc2ad3a47c4d9314ebce460fe9b3db2c27f3b3d82753b27f05979ed178991529a4262b2f27e2127b24253c565e3b13a47e0a416927d14ba4c5de6af23a29b2b2765e1dc8f05b2fa741ed967f9d8aa98b390a75789fcecf72f7d82f8f67f2bc3f8a397c1428d5e1056597c7b384ff1f0ea7089fc16629d79a4c8b87722a6f4d8a7478a744d3b12644c5c44ce48986329eaf1b578754e82262f3908f318ea13aa72262f1b3f898cec449d4514ea8b9139d81fe77318dc5546e7)
(br 98
(k 8 5 12 0x1261629345e720f39fa2eaf44924978f3558065ce45c9dc7d56eb9c9e48b9d62bb5722e45cf6215d7393c9123cc236633fb9c0d68f24a15861177993605d2db9d1e790799da155612f8b88575885235e64949cc40f357a3c57a26ba0e73f8f322f3957d14921ac57bcc739564ce2e14ca717e8b3902731b9b9fc1fe6ea773a6cf2a508532cc3049cecf6fb04965bac3d831abcce14e798f857cec53c15d6e70ebb38792f89897ceb53c5e7225e3b0f239d765f1ce30d0a578579ad27671363ccec918c31d693a68b12bc4995f4b798a51e475911a6ac62ea7079cf4be4d827eeb2f99424a7e6b49b2e3291)
(k 8 5 10 0x12f0a342a9c4cd13559bc39d4e5bd09899fc42956215265f04dc5d4a117739fe6e14a97d26263dce71ce9d0958cb2f7ba4cbebb07b0f61ed0af32764fc8979cdd26bf079a454e5591f4fce74982fcbc3b8ab89c8c464fe24d0b3f3d89b28c790933cc39d473b3f88fc244929cbe85415d6cb226488f324cea3eca325e84c4d0a12f47a13135d82fa143591f97889214f6a510a10a7b49cdc4292f5194b135f88546455848527454c5e65f1e6216324bd13849ed96e1)))
(br 72
(k 6 5 9 0x1ee2ebb196272c53cb9c8f8d63ad465d8a33dd96930f351a4a39c3dc4c1ed396cc95760939fc8d96b10f692a26c3092bad173c8fb113429ed62b7)
(br 68
(k 7 5 11 0x3ae237309728c7399e761cf1f5591f2ddd65327641569a28971867d24e7e2ddd628dee156d90ab8d96eeb73d6c52451c5c9f92128e3eeb5590528d2641449a2f4511a6714628e2e49bcd9224c7ba8d861d6ab13b211c3055b9c423ca36188f28e361c28f1174166270a756f13)
(br 88
(k 7 5 13 0x9d1468510a2dc934ecfc9594f998931133ec943e8f38fcce821b34507d9289b99d262e2144690b450a34e8f32c8a326c511374d136f313659a4a327d9dc5447d260be8d0fea326cf227464a4e7e234850c624cbe32c9328ca27d283097391f23e8d0fe9d89c8c798d973842cec91b9c4289255bce921473b13b91b9c64bcc6cb842fd3a64c764a1933b1932339e2697)
(k 8 5 11 0x12e4f4142acbb4b89784c4c53d86a308f5d93f4285fcfc2fceb214987bcfc44e7f2308d89aec21499a7e8ba7626b738b648d98a4fc44d2e47aec5194ba291f2f8e74b85712e23490a5ce31f75b1556156eb23c8a8de8d5b9e44691728d2623451a4c1e67947926519189da3c51a4c8d1139da2f311361451e1c5274d0ea4d83c9451e28d2646bce2a23c3cd1e6111e23e7e4fc6e2da74a33d89fa73531463da3a1fd3f65cec9288fc963a2ef3f47e7611f92c749f9ee471327a28e462be4ee3f2589b9c57e662828d48c358f7468cbbbcce7e1f43ed14959565f126718fbcd2ec9))))))))
(br 69
(br 121
(br 87
(k 8 5 13 0x13f4bec64fe429912f3d8174be484f72f1db8429696848eb3847bc65022d4378932d893978e7134488911a92bac98917a291f4c49283ba4cfcf614553d365ea53cb1498a5e4c9261d451a55c22248988948d341bc754a96c5362e15dd6795b8eb12a29e36631d73f1ee1d4f217c925a8bc898f62a2afbacea1ec954996c3d9d68987b3ae8e244709ec92a2e4f63eeb2b94e44c9549d8d1ab90e1979260f7470f7250811467914589a258a205c32fa68314f34b18b1b06f62c4c1bcf2709ec2669618b1baed64226c597a4c46d13179884c62624e764ba34a5ade2a07f3c85f8bcc46291770cbc5162644ce10f6c597c248d8cb8f897a4cb726224e5e8d89cf67ec9)
(br 101
(k 7 5 11 0x3ec255725b838514662a12f4cd542552faac556a24c326420fae1978dc6486f4693e794bccc9787f488518393b4be2a0932646f194e88f8a73ca343cc652ef71379993e07917313a2a3427e7a90c64c58fbac5b83fc4c9362892a3e14592b705b47e0e26290bec8fa425b3db853a17c489fc35a6641cfeb75a835a7c4993f510ca8f843a4e8a192a4a3b2f4f6662644f87b309265990b852f3f)
(k 8 5 13 0x894fc488b228d12c516e3dd3e23b451d69e8917bccebe27c9713f5f384b79fae452889cfe2e2add60e14eaac4689fd656f1511a4fdc297648971459ea7c1d73d4f9479588a9d69f35c6499a8a4eb8435add731f0978d9332b2324fef7af85c84bae4fb3311a62bde5e075ae53ab79f89714d5c8c57bd7c4bcfe223247908bd2ebe2964f97d744fe269989b64a5e923ac4ae326108a52a8cb70a3af8e11f52e7b855274b79fb241c546c58f9dc8c9122242f912a37088911f3c912a362a14257371474b1ee3dc87334f85193b19978f70979dc548a9224f657338f8eb5444393ae12de7e1fc48912a3628b718a8f8a597c7b3fa8c0f71f70a5d9293)))
(br 97
(br 135
(k 7 5 11 0x26e9ca04389199ea244541ee5f130a324ced024647122b3311599862ccc7b97c4d134922a449156483d94b51b26265045288d4bc4253ab5d34f6112b78ac4e92315071462e60e8711a41c5f2c92f11537a3572bb9da4c97927a6a0e1763b8d88ac9e9224e51b264a0a2ab2c997c542dc49a4e7b6493d24cc51932744d3626e7)
(br 137
(k 8 5 12 0x93097ad4f68aa042ad1a0878db9c918a92f15670a041bd96913dc242de76928cb197272dcea2dc97a34a21d42d9c42d67e8d2dc16cfe28e5ee11223e8cb2c91146c9cf60de7f0fea352ae4498cb11a519c58a275c22341093ac9e5eb51264bdc29d0c58d9ee1026f1664f4d05c96dc223ccb5acfcf61645a91b4098c0ca514eadc425468d8ab244287739d6a1c2b912747b9e362145fa3621666b510a51b141eca342b844f531738e7276932797838891122b7bbad62289)
(k 8 5 13 0x4248710e9124e8910e1ec8748912c510e0fe8d51b249787391e9117eb508d5aa167e28c9f9461969135ad64e04156a6f9dd7c5cafc7090532c65ae56b3f10e4958abb95882cfc37b2c2d4be47b9e3627c21cde27e8755cf4232875c87d7093b384319643eddd0923cbc439c238476928935cafe670725e8894a41c4bd969d27884ad4c932843b2c9fc452229413f27ada24127aac565ecb8d898ad41bd233905f2fd8a8908da8d8a1bc9326f151c49b87f8ab2e4ec922a2673f22a529fea241ca522a2ae7e5920e8d93ae676f7)))
(br 137
(br 91
(k 8 5 15 0x197470e15dc6c5f84ea4441592b597c9c51d5e0673b95e918d83c9fc3fa74288e2b5109738a3bee5e919389d10a325261267557beca495e49aee1f4d1924e890c448fcec908e2636c82787148b64145b279212488f34d5d892d34e129b3765cfc18c8fc6c73d34939772fac97e4bc912e438b25261d443cea5d92f6c97e7910e558b90de7db2ce714ed9ac8c9276d9499c4498ab93a44f62b223ecba4893988e72632f5ab2465ae48d959978e7afb64a31517e2a7175a8e18d81c67ed98888511b88ad49387549abdf6891122975926576a52224489b922af658af20a92885a69e449caf32eb284a458a0469fd961fc2ad36229111b9b91aaf5c8a3c6c2667e8b8e71614cafe8f250bf1562fca7afc867e23cbf99c45b2eb)
(br 98
(k 7 5 13 0x13b4bceb13f3f92f156498c52ee10a397a9248c24415d639c379cf2f0739edd6518a397d254a2148fb9c4fd1facc6d56790876595e27c29e4e93196795192f25efb11a32d0239ccb38ad43c947a6a8cf61c493099cbc979bc43d64932c8439c259468e721cf22d449cfc54e631b05ad264f4d38b2d2ec90a08a396dceab7589bafc559469316a51d262212687a8e5e89)
(br 112
(k 8 5 11 0x4ea4cd91419985063f1b8791b0aa1ed2b256caac4fa1e1ecd9a5a8c4981ee7f2f6c84ea54d907724caa0f6556cc95561c424e1e8913b8790f4265e7b51b244844fcce2243d2609fcee4a7b4bc4287b92aadb241444a1442abb3151afc3f8ab8787f888ab21c7b0ce71a48b94445ca1e2fe2e7b498379c4264a9aac478a2469d41c6a6659f9ec4ec164f72f3a843cbeba976caec21cb62ecde0fb97c9c908fb9d853bee5f3f3d8b9176d9282364f6870194ba5f9fa4c5c87d24e6624b5390a7d2ecb)
(br 147
(k 8 5 12 0x2229909973b2c27e930a349d2437c462e1c45fa929328f1f13da3c6c5f8772263e538552b94746c455624c51abcac95357c6c2352e0c7150e23c9ee8ecb0593d8eb1e8a291f75a5caa0f71f5ac453e28c4b87b4fb2c3d9152fd2e2661237a4e5eb91321471f55898a8dce14731828e78b8579461f43eaae3e454a373d1e36126ab15e44d4ca39eca4863578a32974765a7c38996e7a68af07ba485ad3612cb26214ecb5a843e9b09519c41ecea2b2cb4ca365ec9)
(k 8 5 12 0x49a5c8f94a4ad1f75c452f12e52d1525e4ac9043a9e8a264e75a8936c849bdc9d93e49ccc4f8d949cfd2e12b2b1731f1b36175b2c21ceb4c86c9eca50f6935d89f12616d3eeb01e4b2af4f91714d2ac45267b0de51a957239c1ecde931373c8630632dbac438de3c9ee8e9f6589592b3d887aae36d914145d494988b9ed5e51c87b646c8d943d573b8d87f256d90d95595e24d3e9713e95a4aeb14a6f88ae43f85f9f93f4dd2610e974f89973b2d1b51)))))
(br 101
(k 8 5 14 0x1530c69917651a669da1c47e7a4fcc625e379ce66b7065105176a6795183db643ca8c51cccfa9f0389258a4bc21e7e7f6c89f198b925e9db644a8a22f1b25d9c44f8cd1a4fc43ccc6c882cbd1a5f1b20c33d99a7d2e11997897b66ab3337a4c628628fa970654bcec8aa8d0e1b2970ca2ab194bccc364aacce326f0b24151a2ecde4fc11a9183d7cff3b49bdc31490921498c59ba5c5067b070c651d1d3e46c93a4c49a2b335b8a307f99adc5051527e7b3fa4e761ee874cc48d4c37a4ca991927d269716a628a752dc229cc61bd267b97bec1462e52e2e4972fc7c2489bbedb2364fb4dd1a7f4993723a9bccc244b2244ca3648d4984391a91999fc83abd6e20f330799fd4c998a8a3547470b63a94646c51c872782ae53eeb0b597a0e2d5d62448292443b2482892eb49846b2546e7)
(br 117
(k 8 5 12 0x27c4fc644a87b0ef3344adc4de320d699c9492c3d6ed906324aa38b85798c38ccd6e28c15cf349102388bf45c3c95e92850908e3419987103bc3e827951c7d5620a8d11a8120e2bc46acb3f4896443d2b14628d571fa09411c60e89498911225597c7120a20a912c90544a4dcec5212528952fc848952fe66519dc43c862551ad913d9992751c7d5627b110a3236a22667547d178cb6483a3646546af4f8d924e1d4d6bf17e5798c3b9113667a22ad95fccd6e444751418fa8c1ed6e558af46a544de4e24ab721e3f93f272cc1526b9)
(br 125
(br 73
(k 7 5 13 0xd923246443b1622465b32f306888c51929514ab9b9c5c49c31a82550de20f712d90e9507f51a957206f3dc9d921644ba7e7162cec5d89d9ece16491922a3dc5c8a92e9fced729d1720c590d052e5286498b0f1fcce176295731912e44b165e32487a3246421ed992b867ebf07f2fe7ec53d8950e2c512a3857e256824893325495bdee2b983d4c648c92e44566622ab987ceeaa2770f0ea64d555e45576b7)
(k 8 5 11 0xbf12ab512a3d827e5f1b5c97643c4fae41fdc2955fb6417ed9a382fcf6af20e2eea270a964ac3db857ed98b85f9dc2fdc22ecbf8b87bafd0f558f714b5cdcd3ed913229dc214e7b8b8c52e53eafa99cc648c9388b74a8c54650a464890e6bb132264e14aafc27d2eb98888d0bf7082ec9ee14bcbc49676384ae46d0f46aac25e970f27d5c879112e14957e9f6cccc959b22fc70a4a2327b5ca7c5357e24a854fc468e2727b17e42a96d911b9cc462e1b34b1b28705ca96362fdb2630c9538f752d0e7b9790f11a9e9ec5f862a161eab0c9929195ca1e76a3))
(k 8 5 13 0x1e45ab9c8e89570972d904aad4ee888c911744c3db27313d8f8e11848cad4ee254f76c8e1648870beb545d8b330a527c9238455c3c4f9c51223eab157413c8af15ec507b70c3c2627546b9d9227c456331f13e578af46457b86bb070ab8c8af70c3d72a31c212a4bdc35b6c8b516a977382de1eaf20ed9398970acc3d2ee710f6c9cc6287b5f9ee1fc5fb160e3843791a838bf8c9c2b939c9da3270b661e93958ab2e4a091e5b8e74922e212c59796e930e19791d5a9198ab6443d5645c28b2f38addb21734121e5ba545c92a0cac52fcbc8c98abf49c1e66bb)))))))
(br 79
(br 117
(br 92
(br 147
(k 7 5 11 0x731621ee7e9312a52c75a2a2b23222234a3c7c1ec5d4569ab13c86b2c51f23e738da5c318615588f87a630cb8a94aa5d348f9c4f20f2b123e738da8ca59132228f9cc4c92a7b9f87b27ad91cc28e8f1f8dad41ecb1898431462d63dc4cb67f3a83dc953212ad928cb58b85b84cd5d9731829150f2829335726258c6e469d)
(k 8 5 15 0x11335a5c1cd6b3f20e7393d44d2f090359c52e791572c9579185b8f87d3cd26af0a7898d939846e12799ad2e1d42bc4c93578af3c92524aaf11b44e4a0793aa7656e72564967e46c588936ccadcf1112e318a6ce415db28894d4bcad4605b65a766629acb1471104a9d49765ccd310e73a84bddeaaa5c96274709d8989d5191b170a33aa2a44c25479a59ec89843a589d0e4990f34d9fb2ca39293d44c3cac62228c9f8d9a7ac53d8dc8cff510798ba3617f1312632de62fe273f11b2d8cb1965d3ccc40ba733c87324c8d893a6bccb7334e81e62e8d83d9e627311174994b7987b236272557adc958794ac2aa9438ad62215e79294b58b933262a309d9989752ac44448d5acf64719))
(k 8 5 12 0x44c1b27999858c4d0a7323f19146132b52a91303ea164a2427b4a842c9495398b5d355129aab998a992595aa26351b64f21628541c4cc953b2710e1e47b5b9090ca3e9e4414867996cfe4251914791a564149198e4e8c9e54621421c4a9d67e262952bc4a8e258a14c7230933f898c8d5e1c5468d0714ea5c1eca3a993303191b2ba887d98c209d64ea3a3892a2a7d1362c49ecfea24f64f4514ba885390e4f31919e5b2cb))
(br 81
(br 60
(k 8 5 12 0x27458c4436562fb12a0ee49588c31b0fb1ecba3ecae294e2212950e7899f7451622c6228fcac58a3f1531c9c39c3f9d54a1075895e350b6528eb1f8ac647d85292b319117dae632bf025e3f2589882d2d091b224b1373d3439e3639d3a8fc5425c8d2f91f929864ec912e3e87512b4ce8ab12563e94b39e2a1f6464325c8da885d048ea2432465f4298c2190a15c653f9d425e5604e9f69a7f8a8fc0fb074563e8d939151f7312621960e0873aae52f8ad6632cb)
(br 56
(k 7 5 11 0x1113646b47c485c2456332f20e8c917a8ccc32dc3411b25c8f332e32172a50cb42a5dc21f112365960ba7b224b55ca746291b4ac8cc7d7247d92f71120975c98b1349849b0c5051298a46c5a492724eb92362252389b163e24ec97384390a631c31311f89a5d9709)
(k 8 5 12 0x4287d6cb2cc90b51fce13aae42fc3b96c2d91f191fca5852c6c83a4cb6e13a883b843f91b70a5cfa46c293232dc248a8c532b2d624920e8c88d8f39196e1212f93a331508cb9d0a4ec1d961f655636cb6c83662e4252e46cfe8d648751ce3f22a8fabc8ac2414b153e8a50b6479d4c71924a838937987b41d3a3cd5e0b68f25e36e11fd726111a528c332e321c2cb113709ee120ca414f646c9c35a1247830c94f6e164a0461831ae48887d978bf8bb8455917adb15e625425e93d5572af7d87f0855f8854eb842d897848445ee7b5f85fc262ec5898c322a3aae48d8750c2957d91b30cbf89b8491a362bd1b89b16ba1847510949c4c3084ac6e2ec910949b0d1a89)))
(br 87
(k 7 5 11 0x9192a05b89a24409c244d12c929a70913a585bc4e2a4642dadc5b89d3fc4cf6b949bec83a462548d2f8709d5122242ed15f624cb5384f616d3f38452c641fe2616c7d87b174b71349a258af32e61acbe18c31c9c29bee46495230c531a960c616d2ae121cbc3c9455c8790851e6c73d12f3fac8fb1f7983a9fc6f13246a5c5b879264fe7b0c24b88d5b87b2064ec90988f6c940b1626cb)
(br 75
(br 101
(k 8 5 13 0x1073ec29ab90fe999e87d24df7230d641c438999ec7c92cbc21d332170bcc92a56648872648da8871628c524c4c9fc4c4a3c7eb25b0993fac62e4b7691322645b132432cc85c3131ce7d89939e462643e9ac649332123e3248fae53a4be125b091a54709233f9f5721f490b843da467f4c90e27271724843acbd3a175e64bc97a4c384fa4853a38526fb1262e49093daa9f49370bce7e2745c8a0da4c27d2c6214333e83eae4862645cc9c648433eb853b4724e628af9c25b12c1c5921dd7225b793f097270ea4fe4ae13e94d49cbe273305d2633f7d89eb9e46099a3aa61fd1ab914110a43a394154cfee123e28f1f0fa6bab895d4cfe264872789c6c97882d4527073c9c867d9188fccc35d4490a660ea7b1fc8727899e679)
(k 7 5 10 0x70b6513112c509fc6491c9e9a4cdc2b90a6cae6e126fb708b4d6c8fc6d19070a248db4a4d72f30e21c4c2234f224ed92568fbcc468f31312a16c615ac6eb2227274ccfa1258fc4c898793ec9d923240e6718d87390b1b89d658aab))
(k 7 5 12 0x11f1721c2c95584be670761c9c2f8c3187335c8933880e2f349ae632f70175727b498936185b058c9e261e4ea7987d1ce930b6f301f9f4f3238390c828534b6b905b98c16260ea93919ed967f1ee494e1093c94f67f03d9ce4e3de4abf0feb97d9231511ee4648e370765b642e6226c9118c8bf038a54f68bc4c1d4f6fb9386190c6c9e67b3f888c1c2ad0a2e622c320e9b111628c5799edeeb5)))))
(br 74
(br 91
(k 7 5 11 0x4bc47d57130bf559154991524e270f1133cc79c1c7b658f31733b0b97dc1c5f1177d9ed267f2264ed962ae1e0f3839133db2cfeb507b8482da4c45ca222e79899ed720c65587728e65a23133dae52249d1314ecb5abac7d875924ea0ce2d9d51a2e40ff3f79c1c838a5c95e651c469fe26eb65abc99a1221c839fd322443f9094ea4c848849dc9131ccc22a7f46c4d62bb)
(br 112
(k 8 5 12 0x83a244ebcc43cf30ee5b288774482d9dcc213130c95b2ab1e621f2b498398ee6155a8c4d85260e43ca29b141878a0cfcd98daad3a1411ee0e146261124ec4e36ab13f4e8513bbcd2e1369da041d4a2932424cc98c6ce2d951b24444f64bc42a5f31519250e627e7b3f95357a4ca3a5e24e962250aa37d88508583a8c47d26af79afc51891c6c9315647e363cc32a4cfe9d0fea308d79abe0e4bc4fc91a75267f3d83da0e84a44558dc3b91b2de873f88dd4e3e1bc7b2368d11b3aace8797c4c1851a125799dc428b93651b1f558f31413a8cc3587f928ea454389d8a75be5f130c92791f338c9525519283fae5f7232823fa7a1c491ac89d19321244a2f33dcfd2ecb)
(br 147
(br 101
(k 7 5 8 0x29c89a5c29e7f2323e1d48fa352e1314b9d464a3546e7276919ce28c518f69727e29c7ba9c947389739cea146e79d93e3eab1ee45546454b91d61d6569d8f832ac44fd3d32c8c3a8c9329236c9ecfe93)
(k 8 5 13 0x1151152d91f1fc978f71552a8c25d1a7388f98423e6112818e3e51226e72aa5c2a93173a4447dd623e7383837cec9f8a38f97e36b52291f0c29720e23e513d8a8c6d6315276b5089c7c595aa3428f1f4b91f39d6a44c3d9be22552daac13952c8ad55269d0f61fe7624e46d94d9253649d9133b84d9de467b25e2969d7da4c4c64a1fc4ee3e4c4ea8ba3636e751879236b50f647f129b0be0f6d94b82b9316cd4c3ed3f9cc756a710b245d1220e770c6339ed6a44c449dd2e5555b245287b95915294fe1929d11f5198c28e4311558529ec5190a24a7b6caac588f625f074ea4df62751f13a48547470ab3189d51b9dd6bf))
(br 168
(k 8 5 14 0x318b28d23a1fc4d90943cff2373a64398eb249098a8772129d4d88ba4c4cc4448dcf1b08ba9526246e78d92446e13153fac43c90722f2bac84785f3f92308689c6eca44e4a9998b6443d17088a1e0e45458c1e2f2b22e1845988c4d762623dc5c2628bb64f6937d85192589b9dd6bf21258816e36510678d96499a463995d6a424889cc1d50e444e7131620778dcec92c5e26055bae7e5b162779184949a3c2771b8988bb64e623c7b49c3d761cebb22a2fa4d5e1ec4462644c899ec15622eb9188dcdc6ca1c6c9ee2e46c2648491b58cfcc72373aeca31232227545424a83d2d4a3d9557645451c8c519edf62c4446469dcac4966e8d75a4cfeb91337b95e25caf4689718c6c8de1f73f3da4c24e4a24e5628e364945192f311314add75f89b9c0f73f588276639fac42bcc63ca65d63646f13b264f73f49c8cfecb)
(k 7 5 11 0x11df6455d6930f32883bbcceb448596c8f21138fa1c899dc958eb2fa1e735aaac27b0923a3cc94fb126f351b2423ea3838157132c96f79cfc378f3b7957334b9392969c9e449cfcaf75b2c47ce74b8a30931627f9dbde0e2bc757588a8f38f8fea30b5838acc1df70f21e39d960a33379a5d929b)))))
(br 64
(br 101
(br 117
(k 6 5 9 0xa71371f0f226e120f2c58c9190ca8ca8e768721227536f315e990993184cc8cfe21c589fc8cc7c10e913fc4d4e2571f4d92742410ab131c7d46e7232849194688d090cfc439d8536773f8ca458a93)
(k 8 5 13 0xab1c4fb09b97c1c2c4870b12fc7e0e1252faaca747ccf1b23241d36f70b60c393b254e20f6f4d9051ee75499fc4653a0917b83586b2668733c6cbf3f1224c8877b91911d8ca743de328d33c7d5639c3fc8c0f67355c9c1fc9d3dbdd4eb50f624e0e41cb51233c926c506f4ca127db865e1326292570c8c264589fe46e72324656211d89c8dc28706119c3d9fc62ce4ca1fd1a939faec739274649e4663e1c2c91c23ec242ae4e246324650f1f0ca708877386315c6528e91a76e7219fe0ea31320fa731f662c4c3848d649053ec8cf613609d90b84f6c918a708c5898c50e148cbcf627f250e1a58918ccbe0e3b1f5e6af))
(br 93
(k 8 5 12 0x1091151a94b4921224d091133387744e2e39c4543a96927f14a8482960f23a48a592a6c47913246e74c820a4998ce448e0e28dcf0946ad4a38eb25f234554a46ca6a4c91a22a59b94d047cbd87490df115ac644d92227a46dee918c85f46446522234e33b1d61e6463de6221e7952d24ee1e5190ee8d57826d1a2364aeb21e46656122878db0c4f4878c93d25f493cc8dce4c51927223482b9e635715e8ca4526c51462127ba487b48d5e0f6994982bd4e2bd32a57d81f88f3b83f9ed26670651ed269942626e1)
(br 97
(k 8 5 11 0x222f717ca49cf0f11944d0e91232a49ce0a8b9d8a878d8466425f077448e784c4cfe8f1c20e1a4cfc8ac24592fc8787f939c2c9498870e21366149cb70f2364ad1b439fdce9d23244eba48c84ccc84bcc97aa20f6bf84c4c3fbde9241d1921216d0922af724d250a384939c2c9224a095341e4611b2f89d248c91241dc21ee48e3b27385933b4990710a7b29c49d6a898890f24a0ee9b439259dc8c84aa24951193c4c83a622470f8491308946a3c899fe4e8cc6dcea3)
(k 8 5 12 0x1ce39c9fc6526a70f711a235ee890be44dcf3155ad444dd603cc95227b3ad3620a53c8c44c4c4485b51491194f2f35292323e91c8444c141126b9fbec82bcc44c4d26af08daadc223b25126731263d9fd3605b132678f88f62aad6a22e9187b11af729662c4d26fb08f1d85f13b2112f908edc2315053dd2624a06197d158a7b4dbcd5e052d5f175aa245785179a6c9d95e26c899dc388719dc8cf647d5622e5365f1315e4ebed261d51f1fc98c948d8f71373c9c44d3a9d87b1d5261e6a71e6114f72557b8546c904cabc112c527527137d82584b2da74a293b7083fa254a4953218b1313f2dcec89a247098a52e2e7b49abde612579932af0fe9d7591914a214f6e13ac1edc3251923f90970c4d46bf))))
(br 97
(k 8 5 12 0x32e323f8318632dc24928518a41c70a4c65a6cc2c91560c2ab8d8f74988db850e0fe4310964870b2526613aae43de324657218c8c8f6e78491b2266547a443f9c22ac7f1cc528eb190758db857246c7f23648d1b3db144be36e12fa24464b98d87b8483dd26cb2272307b4496cbe112c93f9c4424ab838fb11211a8947c4cfe0629ed134b20e38d441d47f3891309519512121731139d12a311239a1e361c48507144cf6892349b11a316760a2cb4da45eeb50934262619519067a4a35622941c65e1bd2647c644fcf6e10f61fd198d8b121c3fd1c3db86264bca57b884a1cb11631983a357216e8cad443a265514a7088716ab98cc6c91c249d8b98cbdd22bb)
(br 101
(br 73
(k 8 5 11 0x44dee97146274a33dcca39c9386c99627232f8245ef1339d2e49c2c62a75cec12f2789b9ede7f11d8c838a8db228d921338ec652e11337aec31462b24bea324e62a5e123ec5f22b19097048d2ce23f938ac9230729715122978cd5498936bb7bcbc1ed7631462c252e316721cc9712e83c653a504f74e43152e48e66bb04cb64e2157335b913097899d5c29d1764387146438a35ee912f8468f721279a752e5d0ca0799153a6521ac4ff3f)
(k 8 5 14 0x1073fad4758f69791322679c544cce679c1c3ccb6264f2eb3fa74758f605b3ca343acf2633fa440734cad48c9332fa767eab0e73f8f31e6f797a6c97843cbd361ec4ee2a4947b70ac47d8739987dcbe26b7488791cc9f8e71ee5e9146aec3c93644c7b033319e5221e6b72461fde69b648649d6791ee9146818e0e75adc28eeb5bc4c4fe4a1eceb898709249d0e13dc865ef315179a0e09f273d8790f33f465d7234cabc898bb27f133d89f9ade61fd237381adc224f13919ec4bc21c4e4ee711a13b3311a3dcfdc2f3648791c21d470a763a3251a0fae1234def31d69fa46234b7b86267b1d693821c9c1fe7b3f91b9d3211438521998f356c46cccf25dce727cfd569724e4649b13631a2a7f589561079dc643cb143dd8ac905f8d90784b850ea3))
(br 93
(br 137
(k 7 5 13 0xb122e710b10de798887916273438b54244ee370f38a344686738849cfc24d3a18493126712364a970de4989310c8d9bcaaa504793b2f9f89310d1b29a5520a9d879ed7225e75126488934b9311560e293246a73f3dc95b284b848482ea4db210e8d58837c5ce142522524a4a944551e48b64f2b7)
(br 145
(k 7 5 10 0x518ab3cb6449887c6ca59e439a1d1ab916a1363eb669253c49cbc6f2574b5cc648484da942965e544866f3cb149285265f0936482843438a4c14deb987b844b926063424c3494d83c8934914ab94689dae4d904392d24fb7085cd3c73c5632b1)
(k 8 5 12 0x46c8ec3cf2ab0658cac4294fa9b14a12475ae48a14a7938a345c8712942f8d992adcf23ec9b58a440919092192a2eb7759cc5c9ce4d87948887a4445572245c27b0573fa32e758839e1e79031ae632b138443e367d838c6dce2e422ab98cac677734381e676162526126123279a9c3c87a1c70a3d56a313f9d85ca3a4948ca8ea74b23b3b8781fd467111951ae62e28c45ce16cc95f61c243d46711622c4e16cc945f849468bf3ac2fcaaa545632545c2b995a4c495f61469328297878fb43d6e1b2fb11f070a5ac60e7dade8e0adc767210eb98dc3c8c8f2297515c9511155cc6563079d8b718a9712652493588b98da944954afb22a5298a13a84c652614a42522630be935bc1e5e11a529e48aac428c43d368d27e9328879529c42c519839d64fc871628d52ae62f33)))
(br 81
(k 8 5 13 0x9731ac475a4c1c52b3ad2e46c8dd2c8dc7c739e54a47ce70c67f04796d1531c6d622128f0eb1fc7c4261e1d65f2270f8f9c5572709daadd623e71087388c2755a8144f6ab2c62a4bc47cc612646d2e45389854b192768d84ec4c14a7b2ae771b588af13b330af9295d52c6de6e104eae5263ec8483acf31f4255647d4a63938ab3cc55830a941e54a6379ae6322144cde6b91097990989a25c2bf048ac492294b1123588eb3ce83493c86312684a444cd4b798f3758f324cab0ab8d98c55a96b68905b8d8aec6d4a46c919498f91f8dd0556792f80bf1b31822d754a89097a3e93079b85134931c2421341559e4e2c51c24248f212798381e50e1c47928861274713dc95f60e333292524f221c45e8a892f843bdd0938b143888912709274ea27666e17985c9d41563cd2509879c4448754eb8626c9)
(br 73
(k 6 5 11 0x3eceb043bad6e9122a13f82953455ee713092b0bb1311af72a83349d924858a36490a6470c4c47dc247e32f35fa5c3849b0ca3ec5f2cadd9213164bec5b8266567f7997c8c8991b3137da5d7e9d)
(br 77
(k 5 5 7 0x1e6c9073bacaf3c83cc3cf364d243ed6a3cd2e71)
(k 8 5 14 0x47d1913238448a35722fc0ee4247d7f3f6488924a9162abc2644cb642e88f265729d11a2298a915b88d3145c9274cafc48885147235224eae626b73dbac18e4a1d65b21e264248497c13c6b2d941226e7848730c73320f23222afc4e3eb90c2464eb10e82c8d7229a44b9c84a34c989a3c1cd6e3dc13cc2234d6671131451a735ca656a44c1131387adc44e1ee110f99849d6f134484cc95d6bf4e90f082ad63e47cc71b10f4491f225c24fd0f47d1a2648f9c31b0aa758e18da24e21550f162f70d6e1a6c4c9287b8288fa34f247c93d350f358d911246c3d63232bea39c220b3f1c22ac7cb647dd6f316a282e12128f8e28d898388f346d1c8ea8f2b7b91558ccc89882c1d1324af370b244963e3ac3c94747e0a7b9c4e62c4a49e4a39d65f1417592b7b9c6662947920a710f2eb91b152eab))))))))))))
(br 139
(br 74
(br 105
(br 93
(k 6 5 9 0x292a52267b03c9fdf6dd1ce3fcf2524948f28d39c7dac4fe1313fc6d2f0ce2c6862be5e936e92f44c89bfcf6d9)
(k 8 5 13 0x47c8f9643f87f24d5e9912623e53df6dd9c91f4ce520fe4ccfd267438fa2689a48891f637652496caaf1ba55a0a4a6271f25222dc23ad63490fe2ca48992267e0eb3fbec3d89324a7f7dcec4e4f69dc7c8a92582d25624e5290dc3c9fc4dd39579219dbedbb71226988979e53144e924cd3107b3f9338ad0c98c4e3f090e7988f3a4858bfe463650527213f1b73c24236e7848519fc9da964fc7dff1514b8fa0a2c55646d3e24c7f272426971f14b8fa9d47232f8a1c54aa91f4e90590b84a1a0b3144897a7492a5e854ec4953e49676fb0fe13649cc65e2c32f8fc25d6c903fcad4a6c931828a3098a256e8ea2dfe3644c51228d4a931622c54a7f7d8990997d9fc45512851e47d929a19297eb64f64ad3128697b74518fe263138f9ee12bf))
(br 93
(br 108
(k 7 5 11 0xa51659cc444c447cae0e4c65f1514a5862227f072c31113220e89ac4319e54a25689ac4f7253fd4457892ac4fe0e28727e7f156730e258a5e2ca58cfcfe6315e4567e936e96d4a41fd462fc73589591ec389dd271583895a7619461b69fc1fd62631210feb131890db4454e35949b748a94b2234f929ee1f430127773fcac518771fd274b5284cc945f8b24a5ff2b09992c4cf6fd)
(br 73
(k 7 5 10 0x27454c8da4c244165683841656a5a491107b4462b492228ad64b21fc7b4c887c44408b73dd2612b120e41c7b588e72c3371ee860c283cfc7b5f852d749183fa2e771507bb2888db443e57490fe97cc62a0f73743c3fcf659929551a22a4557f2b0a2494c2495ce44e774b07f759153d965fab9)
(k 8 5 14 0x20eb1374a3087b74c618eb27906358ae458818e0edd3c90f1fd721e55908f43d1a4e5716aa043f8f6b184d24558ab1133dadd2202dbacc349588ab1492aac4848b7558b2ce5ba912c89295484ac2b54c8773ac454e70f113b0ad42cbf42966e2d50e7f5c9090a352cbd1314a84d2489ae44d91a43c9b1213f93f2dd0d4a44d0f3d897bed135bb745294925e899135bd55ba5511a6ec54f3110459e4660916ec3c8289126e6e2452587bacb29321e483d0c8490748a6daa0ff0743d0546c8cc6af07bb0883abc92c3d3626c3f84dcc65e253551093c87721c7f5887f5cd244c8875ccc60e352924bdd691894d542a97349839431224dc1e625104889143cf22fcaa5921e91c26867b31846c24b925229573250fe4da0a07f2ad6a8184cc546e7)))
(br 81
(k 8 5 12 0x4c4791c371354938498f68b949335260e0e2a8a06630904294983c25c2f3044a2a94d2d25b88889fdaafb0f62ac499eca2184b57090907b4fad49c92529411e3a3ace661b8bf415e614fb848a1841cf27329092e9fce107b0eb2e9fcca384c2384a2934eae48a88d758eb8f90f237157392907946e5239e4b0724224eb992bac1e749acc56e247443e3aeb04da051f4ecc5aa3849891b7097c3fe6321287051731521e8f8ff6a90f738b91ce8fa6dd647cd92746cc6c6ca3ea72fc964645423662eb1132f95d5849b75c7e12c9)
(br 87
(k 6 5 9 0x21e9b9e43cc4c70870a4df6bf1372629bc4c262895b8e6fb23e8e9310fd92d8d321d725213314551af345846bac75bec838fd7d830a7c92a34184be7f759948e8fd11aebb0c5526b9)
(k 8 5 12 0xb73f512ab45c4c41c4db25562e63e731561928b99bcc3f9271f67f425622dcf30fb8a8fb879459222c43d161627f43cf6fb5ca4c3197e376221fd3643c83c4c41e628510f8eced1f0c647c18cdf134591f23e7739ae55622d09046a2d73110c94586496e8b9fc7de6b513a0f7277989302f31c6c8a8fd489cc154f64948a4449885943c551a8b558f321e9327c13f1593aad921257ea2c44844d16873dbed7ed9107889118984bd169b4548e9573b1234db9c22d371f1498a84bd3e93938f324a4fa4d6e47c73892b9d267f4da748aa4a4960e2371555b65924548f9b2324ee3f47ed8cf6b51ce39dfa910735a83da4cfd0d93987b499fd3a9f08aa4a9d995261f61ecef1148add72eb)))))
(br 79
(br 105
(br 98
(k 8 5 12 0x11b23689a1489a8c414813cca3559098dcc42060a7d8898e2491213f8a145a06521fc3fac444cb64595e0a116e9216e7efd2fc92818ca94165210b2989c5160b3133f88ca128b309094287f2156222c2c9fc8ca15027b1464fc9cdb69628c578ff51a95098c83ddac90c6e6210a7394c24251aac9fd2ca71f1022fd05a4cac88bece21d54d1fa5f25e5fcac2964251622fb9b884a2c93a664ccff6b2423f9eca4a8a42a8c0a399c46921ee7efd0f61ed5e2574942cbe2689)
(br 100
(k 7 5 11 0x115415311ce398b73bc4c97a625248fa42fd2932f898d4758a32bc3c8713f4a685a48ff6c89fb9d4e24a0713f692a395bad262dc9592b2474b556722274b92a8c2270975cbe3e5f07f3f63e226fda490a51498bfc53bee2a44c7585f4c4fd4be564be274925697c7e0a89)
(k 8 5 13 0x24b1190a2c92c6c3c852b6485162938c9370ff398f885242d9459258dbfc7e885849059898b92bac4bd316e92124d5e24a591272f26e9288949ac45094e2c52721b28375459bc84aaa5e14b219bac622fb1210773ca243c96285085589cdd61e43c8de89459650f244c44b10a4a5325a5c7c286964247ed2e6e24aa110ab19f9fcf71324e3742997c3d93f449116ec4d16454365499cb746ec4c6c89fc6525499374e492c4c42cfe3e7ba58a313151ccc0f2a5998a324e9247c1e69a8fa93332dbce561fa494fdb287b24b3f88889495b3471399887b9f8896c8d9222a592a4df6bf)))
(br 81
(br 92
(k 7 5 10 0xd916b1123e246af93d14226222963a16b0748e33332463e88cc9d13390be23e93275d641e8a46423a9d175b2715a87111b7e9e54a1d68d9c4988895791b1d622e10eb446aa0ea8b5ac648b5d24e1fa49e12ab0871167b3aad41ae96999fa24b4b4ae4e79798af2961e4ea890773fcf2a505d3c9ee26274c92722d613190274ef2b3094b16b2b1cbf448cf21e54b7ec9dd749)
(k 8 5 11 0x83d24fb1b2711256cbf4448938992f44e12e114a233112f870a2479a48a6a24458a540888b85124f89ccc112e1428499ec3569288a261209d90b65f727131898791844c51b1312b7e890bf48ea3626357588fc1485071384fd45c4d1223698c1c90c4c41e6292b642d612256eb7ec7c3f491a534b49e2608f9e435d9e8afd75d24bec91e63da36848388af91a365f6488546d62444f346c3ce930923e8884251f4c69231799078d97c3247ec850a222f32631f0f64b2d8a5c7c4bd26444c242d26122343a96c7f57c4d12c5))
(br 87
(k 8 5 12 0x1ee5eb948c6e8f61727b204ba224c990a4c90905989ce20ab991925115a4c143e8ea2dd92234ba11b255260ab949bac0f675cfd7224c84a4e7b23e7916ac597a42f303ca94dd13f2e512988e44fcb7732920ff254867f4b45893ad4fd0b5ad8a4d1696c53d842b241bebab925e79a945156edd1922dca532a4c328ba2d4fd2281e516939fc92bf4b20a58ca048ca258a7b7d8a59e4a69099892f7d91113a514eb5d4989791998d742c916b51122c9e4f6b91315256e20e409ac909026549b25d713)
(k 8 5 14 0x192fb1ba2641d5f6d93d9130559ee274984ad41ed72a486ebedb29d05cc456a172ab6cc6c3d93a48d36050c24f6c5799fc7987db250a3f43f572fb499ce39c429ba284e6fb1ba2e4f62160e10b11222dd7dc4c23f2942488d342f9299fc1d8a5cbcd6a3f42e65e3240ea5c4aab98ba473dafd2612f39ae636fb0294c2466e34b3c93122a1e54b3324a5265e47eb33f43bcdb28b1134e889a4a9324a49c7c24d6e2de0a49443ab3157ed2440a2648c7ec4e3e22afd1314e86142c1692b524a24d2583b65922c43ca2c6c949899e645923415150ff1f364e62c4929498ab245b9252c4fe07f58c54aac66ba6549a74278e72c8364e69d0d93183bd252f8c9d51e47cd9468fb45ad572eb))))
(br 64
(br 93
(br 164
(br 105
(k 5 5 6 0x414b107b49bfc50d1a222790de8b5289d314444f245a94f713)
(br 137
(k 7 5 10 0x933fc468875888d5588d2d54b28c1c3f98a5888f558c549baca587fc8ce18c820a4c2d5420827f49a2c6aabcb2354413c9231fce10af45b546a8a71fc5939ad6127b0839ed421e4de1250ef233ca3562a5)
(k 8 5 11 0x7f8ff51ac4479090f6937fc14498ffa98e75a946bf14a49855ac43fa4e0f6f107156773983d957070fe7751915375274b0fa163438a92551458d0dba28ca6ce4978a1a1a2d4b0f0ab3b93f4bdce08773c249a50cfd1562fce76ac1ca252ca28bf4be13434645888a9d5270f6e8458dd3cc3cff24241e5e2727941d62631311ff393ca8d4b330ab08795f2f31a6ea614a4dcbc4d9fc8f9986a94b1908743d367925610e879e5362d633095184d232dd156c549bac52a3229e9993347c1c8c93f7087b49bfcce464a31fe1f61e9b20ae14e8ab1ced5157310296aa624110f4d94243d073b87721e9b51a94f241d210f30557858b5421cfeb51aa2228f0f2d54d8d58cbac43b74a18d595849cad43a58d558813ae156e1f2b829ee1323)))
(br 115
(k 7 5 10 0x9ca948290569a4614f0575a52c512b48e8a0f72927226e5284d54e3071324fe721e54628d4312691b14f624699093829473975c949987b9fa0e49448d74b1125a9a76a375892ac647191469185f9649b38826ca375cbcbf11aa1ad61210953ad60b31)
(k 8 5 12 0x262113b4cc56a991230fd4c8b539c4cf64944dcc5d62fc33ac4329e54b190879bcd51aa599c869a9487b553212f87bacd32432314a3f4f7138cabc988eb92932244489fa1627baa994c58ca4c24c92849bfe635315d2864bdc269c4e6292da5323f451c1c62a4c5f8932c60e2a62be9705156fd75c96721633f058c94f6931370ff4b75bf47ea9a2944ebace26ec3c2d4e2122b52c4aa8d592d2e2653d3f2967ec4cddb8c1e333b20e4bcb5949150bf28e52a513925e9952bec426561372f38c1eaa4247d8699ed7e53c52d565f296e843ea2515f6314dd4fd7f2914a9992937574375c21bb5d52afca7951929071d74faecbe3224a990e1529ba1bb3383ca414b51999552d67f1912b3d8b516b4d6ec262711)))
(br 105
(k 8 5 14 0x8988d3c889a34c62321bd12e735835a2479089ca5192fa44f6a507f588790f27f528a13ac8887b39cf2a52be6e9b11b1ceeb588670e77e92435905465ce7952a9c3794e4a51a22639d4f3f226828a19e65f9f91375c7d161050aab20a3f90523244bed5e232b14292307edb5d6492472907fd964229d631948a4c21490a6dff312524a444c849c9f6da39d1f22a4553a89aa8a2c54518a397bac2c62aff287051464bca3758fd4be0b2b24313a4821692ff0ab26cee455f7212760af24e6eeb84cbc7398a1cf0997c4ca493b7f8ce28e8629ca4a4e5f0598b243cc1fd3b309ed124c87b2261fdbb1f45911232855187b262448f7090a34ec8b1bbfc4287b9f88962bed26bf)
(br 95
(k 7 5 11 0x428e614b3d9fe2607f50a2c934e83fc4c0f7257083da158a9357bec42497a7efb0932da422225b628c52267f7d894a4a613eec61fcc514a4252749a59ed5ef3064c943d94b19429290f61fc9d499c40e4d53dc96961f6e10e229484b84849fe934b2224646ac26933379884ccc5285aa261327109649c44787b84b8427431d344269a7b6a879529fe26a3)
(br 100
(k 8 5 12 0x44c89c7e3aab23a53829d1648e1e5111f9293125f2ba4bad369d06291222626937d8458e63ed1f28a9b2ecbca49f7211f69788945c4de644c1d897bf48d89bcc83882c951f9192f79a6c1958a1950718b2f828c50cc1f88d91996269375abc544e247c1c676fb2531344894b8509839451c3071ce0fb57d153670c8c7d855a97397e88ece40a4710e2857ed15ce3f63eeb928fb1f6a711b131132a76d708fb4d89baecec75a264cceb4dc7c38a2650c92bad1383b9e622c48a8fd22dfe296af83bcc70a4e1dd053f51252c94cce0f13092cac89c148aa2623ee731bf68a39c4bd370598bae92a3)
(k 7 5 10 0x39c4651f33a4c459232971f3c8a9b9c8b8ca6c338f339d160e794a4345123828eb89cc556b520a1ceeb4d9212146aa6c82c8cc61ec10b19319514dd3106152d24f6eb8985d1f67b1163ecbb2f0c618e5e6a879224d53dc4de61122ebcc91890c8e321ac853d912fb0b616c851054692672235122623ed226b8cbad26af)))))
(br 144
(br 137
(k 7 5 12 0x6f2ec518dd5d875a8437a258a9306f6297e225faab093488ff6c89d126c544adc4fd433f5122bdd6c907ebae4aa28792244488952bf4578ab51d4d8a50c6cb843f832a64cf651c2dd5d95c798c97ec748f9b22dc4fdb2ab0b2cfdb20fed951a4c24b31699251318fb4dc20c67f5aa657e2bc579431915e792245a8f24fd12fd629253f5767b0a3285fed5)
(br 105
(k 7 5 12 0x28c28dd6c52ec5daac9893f75b24111799fdd63edbab71f63fc6b5b8525b2ff5da943fdb22263e4fc2854a49bed8a3fc88d0d761e444a4c3ecf2a506b1e54abbb295c6e8dd9b864d0ca196ea598c7424c49b146caddd61c4a716eeb295f72f24a6e91f27e6c9fca626452e4a496c20632aa64fefb5f8ab1270508949bed8a365767b)
(k 8 5 14 0x1264e49aa505d93f28d4b65928ab0a39dc95ff1b11d18a7b3f8792acd95d885284bb14a216628cb6437499889424bd761421c67e3fafc97aedb34331943156dd0bb55afc6cb24e61120f32552b1444b25464744886f2858aa50c53894e890388ab3f6c919b0889629ec6cb7526fb137464f210a559e48f9538ca0a13ba993b519fc49abdf77114a8c88fa94f282849cddf75962862a4cd512624d5e2be926cd4c519b21cc39cc6923b2a606549b152f829531471f7e97d92eb015f4553a24eb0533ee6275914525fb2f35592f3)))
(br 164
(br 105
(k 7 5 11 0x38c149d87f3d92f4941fcf6ff6cc4c4dc449fe7e295fe6e9e48286f2843f8ff6c9ee26364f2bb084a4d460415d6399caac378ae9c8e71892b82a94f217c4c51f22a4c28d058f8de23efd23f05286a32f8fd4453f1be26ab44b143d87b25e9d5bafc898979cc97ce5d639ca38a93110a8aa35fe4c449bac3789375cbe0ac9)
(br 117
(k 7 5 10 0x1dc88cbc4de2679053a267b3c843db2795292623c829cc2a9e492d4c3f60a0b59fa3d1f899ed56b91464288996efd16f0522682dc5120d54dadc79a94879aa43d1f55a8cf2c509306395a8d63928731ce24e5f39147157e8af2ac43e569326e28d0e49cbe0ac9)
(br 121
(k 7 5 8 0x52c3fd0eab14b44d573f22a2ae7ec9131afa5e4bc5165f09a5abc8987b3ca62a687b2664cdfa93aad724c46ac5592a323e2ae7e424648ab8fc5495c1d461aa3dc9c95c1d3f8990720f190afa2c265eb5)
(k 8 5 13 0x46a8446b6429aa53761e738e7530fd5f8c6454dd29a8a9ee1f430de4243787b3f86f1fc66b9828b9438e71ec6e8b983d2c3d8dd1ee870f5fa4c7f9564bcc64bc55926bf16a2fe334b26c4688d5c89b21f433cc54a21aabf6e8871ba374c67952ccc49e665b85b9fa896493f26692bf5b246498c7c21420a251f2720e445aa0c527a248490eb93dcfd6a424a69eca50933547b2d8571ec8f55a243f90947c6accd564bc2f94270c1c58db27b07f9f4939ecbe3ba2526bf03b9147b5f81fa4f44afc8f95c4963e939ed56b924e4a512c95187fa574b1aa7faac498935f8b555a965116a6293116b3784898d142856b09b18e124ad91aa55a6eb59f92524b07a59ec0df1114572465b23c86f70a957713))))
(br 44
(br 137
(br 174
(k 6 5 11 0x3d9a625f11b0850d77536e888a3a733ad3137573450b98e83d9b2bb8c81ee5ebb94ad41cf07948ab1769311a22526af39e32c52222dce74461215eb731652d5)
(k 8 5 12 0x4bc69b9c1aa7325e5cbac6a8d55fa26c24ac7b374c5a6c4439ce18394d448b50b56c9ab456eca42142fdb3456e81fac9a2baec31d1b2133456e8d9759296a8dd3ad110b73867ed90eaa685b9cca6af5c873d4473649452536928a3f6ca7b5dc9428a5aabc13b3f92b65724cd3f3849f97c534d95bbad9247cd90af364f6fb5f83da4c468ff3db657628b2510a92b64e769cc42ca5958b19a8a52314852ca3ac73c25aa2458b19a6875c9c5d879244c52142eec33b8c83d8a246a4cab5c9933f929610ab5cc949287924a915dd349f86acfec289089948bb92c1c6a873c9592495724258aeb1224957610949abcbf16549894a4a5d46aee8647525354bb07994b656e0fe5facb4369b768b71))
(br 105
(k 6 5 9 0xc91561ed76648ff5bcfcdd16e3f484b9d923ad8a212425cec93c8379ec5f1763ad6f37192314bea7aecbc95a623ad1f2873153862a627b192eb92c1498893132dd8e8993d862a4df6bf)
(br 121
(k 6 5 7 0x3242ddba2de321735192abc4753a1736522a2ae4a64b66968718a47d4e0a78fb255e23eeb2bc57a9ebb2f)
(k 8 5 12 0x4946498a1b2b739a1c88a724e60e92c1420a8d1b3315c9610937fcc416ae7364e215e49a3424d1b315cc1ca241c82a635315e31a1f431b243c774c6a604f5fae488919ae8d58ac3e8614d8785cd34ff0504561e7123afd272b3d93328b43494566232b252a18b58c85fc44accee575d16e1267f438d55fc1dbabb192235724482fcfeb90ab5cb64f62dc5ba1dba1765c94e2ed6f2f0e236572bf0a7448bb378712e57f5331836592324bb43d2c2657264cbc5589d289123646ad6cf6bf3982bd8a5d27e4762a1fd1d6ea1c1967e8a9121fab91159f93f5cb64f6bf49bec7ea3217d921cec9172af05cc9622b72222dcc557a4c9b972212c52e526244c94d86b1cd3323257a4d6f5d97887aac55992731319fa9ab8959628b94ea4e0aeb))))
(br 34
(br 174
(br 68
(k 7 5 11 0x64adc4989357becd318a3ecd35b97415649c244bdd71f212499c58a1f72923aeb0d97fcc5923248ea96ab5ca8c9489338863146931bd7250cfb0eab769afc528e19889786f262bf83a84d939e322dce1849610eb0fb5bd865e2e667452674d888a59c269afc51a9699b165313)
(k 8 5 13 0x253111aa708875a8b508738b849214b1be26c52d41be267096a498c8308ab0be9324898dee3ec584a8414abb0ee8991f38b1438424ce2a362926522d48f91373b14739465d92632222d51aabb07b44d5e2de3ec584a443753189829627111133d8899854b19083ca626dd5d9070989ecea611a65a9454640fe49bee7f313d9456e9c57ed906ca8dfe5847110f12698897c263e5f38a8dd6c90a2a12b77594a1334fe96b70a56c9265bbec8f9313edb2ab0dd6c852b64c637526bb43829632651c27521e21c4bd4575a4cbe19447d564f3d9c5463749d87588cac3a89fa4cf6fb5f80eb97d163f091319f84952c741c2b56cc645b8fb46849bac5f8de7b3894d0de7b48c4626b9))
(k 8 5 14 0xbf4e49cacb1916a2d49220ebf2665faec2fd0eb58c9290bb89c65b2a111941484b556e05b7ea9469b9c4e60a519258a174d9256e714f4b20f05119232e1528e14a509252d93dc4d76912c24de7220b61272399464ac913f0debb8893f8c89fc7e3a091b2a4c8e8518cb651fa5824e0ebb828912ab194946c8d96ea742be4a559258391d1febb52bf46c8fa3ecab398af2469a3654a1be0e365bb458991d0f641c7b2aa4c6c889a4e0e7d2757e17f19092a50fa236fd9291f2d63307518ab18ca9d643e89bd151a2448f95e8db288f11b1f39c4c2d62212546cdd5f0575ae416f75276324ccc9948b718a9121311a686ac2484a3a93ae4c9a2829b195aae4c916a89b15462dc1d6b788d14b0ce60a2dcd910a1fe8aa31274a6264651d5c84ec9cdefb26e6e86ed1488a134d5bb4d7e89))
(br 137
(k 6 5 11 0x12f39c17e3ed6e69d865e586664ae9b11052ae4978b516dfa890a55cd46aa2dc990bb52ae6c31d0b9aa89bd2cb0a6f3f1d62360f335a8e162c64a1a7e20e6ccfe320ea17eaf6aa661331)
(k 8 5 13 0xdd0e795d444ada623ed3a2c245291f1f751aac743a90762c642f89b0f7195d832a4d1f07155a360e2ab9fbcd72364c90d947cf63651f46ae5091722acbb3ccf6132bb52c744acbb3dc66968726e172629ad261cec94d931173192a642527375b8509b2630ae464af4454f4316e2245d57a4df626f1f29c64972af798b917243c633ca941de567b5d86cadc5f0d95d84f5bcdc14a9fbf48cb64f2a769cbc2951913157897bae3f09628366564be3e7123a8908f97dfe12f3c97e13316483f5d6c91122acc938ad41f67f3ca9572a31724dc498736ca2271132b93d8d56e8dd99818c93388935ca24318a33f84561e4667ed92e5267b7d91d0d94c8937d9eda6bf)))))))))
(br 144
(br 79
(br 137
(br 105
(k 8 5 12 0x2adff25125558c924b2b70bf47e844b14c9a384cc941eceb92b243dadcef1f16e1feb75887b2528b0ff4bd658aa106292575d1dfaaf12e758975592570945948c507b628ea4b8375174751afc1fc755bbad121ec8b1d6b74c8b7186dd3cc44445ba116a79389514b9faac1f4896484b9f492a755624a9770d1dfa2524c9ec40a8c51cf68b1294a8be2af3113a45d1c1e4827f3dd6492a2a192890f2ab0f299a29f5fecb)
(br 87
(k 6 5 8 0x928ac94d94c9df66ab2c7d8c60cb146ebaf98dfa1d75f07b9bbed6ec914222546294232893aa535312988c8df6c5)
(br 81
(k 7 5 11 0xa50f7389c28106eb847b9fe37452916715f8ff6592503191c2256364585b6191918c8883aa1516e15f8fd0f6f72524a52f1b62a24474897e895127771ee524f68504b9850a63708612258ac91f67ea3a464e21ab111fa10eeb40b2cfe79)
(k 8 5 11 0x891c2c93ac224c95585b08970bdd862dc44b84384f6ab10eeba4a147e875bf446ecae16496f1f0b7588bf40879afc3ce323ad6eb12c8fd252b70f6e164a4c58937354f21f67b3764a2646a9125b24e1ed6e4c5c2c9459273f5d6cb0992aa322365f1116e9fd86314d50ea6ebdd563cd1103db869216592850fea145ad4499fe51dd63ec2644cb867e7b3ade610a92b84448f20a68dccd0a0fa558f847cab4746dd6fd648a10e19f93f3da4c7e8b22831b3feae2147d8f8b10c23aa2622ab6284967ee118a29a5548e4e18a9bd4d239fbec9896522c4aa25c2474495c3530fa495c21e47f4764bf59697))))
(br 117
(k 7 5 13 0x92b4c5262a04c9e5a64bb2e4b270e22c68b2bcc69f89714149545ad892df6c6d313da2d7cf2097449253cb757f1f24624b2f24a97b2c97ade224549292565cbe32fb1a60fed325e1fc9b3e9e5961476998d490d36589cb4c34cf257a66473104c4f2cb93c95930523e4153d6591fa488d9f64afd)
(br 125
(k 8 5 12 0x79a668d87b928871bb251931545b2c3dd7e9b9ba22e22b522a22c7b92f8ca4e7b5f84967e536471546c9e8938ca2d96d91924491529a8aafdb21e4f71ba92b0cc58883fe363c9f493b7596a309999892a5f1170a4e03ab85b2b5496321298da849489b9c5131162892c44175199fa4c9293f62a332f2322858b231fa979199384cc94fd4567ef365a5c454fe9794691891c55924a49492e0decb44c4448d971962abc509962a67f284cb24a4f5b265bfe3620436465d64feff14a5b94e6594d92cbe3224c92a6eaf142c30cb9292599bfc4cc52d969329a63e9630ebe77938c326299b2e7ef38a88d8a7959534ae4b3f18a92cbca28974565222a716c879a52974c91519679d14a2a4d120f32668a619f5593ccde22d3)
(br 121
(k 8 5 13 0x3cc7c49d2d16047d6cb6a514a3b8dadc7fa0a2adee375a62243c8fb1910222a595ad250a22cdd464d350845d24375a73f0f32508924a7969cde22c329a2228c9ed6a2332b1538c8e19f9ed2e22295b848f83fd3b2fa587e9c47929af795c65461052865e505290aa9928c508dd49622798f850cbe967b20a0ae8122a79a488e86ec766679888891129d1fa2062279222222dd94994b72b69afc4fe4a3746e96c8a94d3dc953a2647e9125b22a45470cfe22d9458a713359089a6a2a7d4144651f8a91547e22495ba5d11598a4a7ea0a9d0dd20b570fb538f9234a4fd28b119b88abfc4aeb2a2a4b119f9fc989194c4ddac882a2493a3e17e4b153e9e5a657d191fd2f2232320a264811424c8dd3cd647d88c7d5e1598acaca2cdc1f5571f1156e8591564b27099928998fb85053f52ecb)
(k 8 5 12 0x25e4a4c5b212542a5d8a1b2e11121c52542b15471b16e4991b116a15a89285ac6e32206928518a466569351b0c4e8d54f4619131b459150cc65232792620bf3195aac1e6332351b2c9187912a5fcc44d9fc1f636978f8acc6c496367f07b92956b15083cd648ac7c26315acadc3aa2a47cf645666bf6c83647f5b9051558b4b0b7ad9292dc5fb86968b24a9b4990522b3f1e470cdc8a927192521e470a4e621e4ab8ac7c44c6c1fc9398c8d96d30a31194452f3f62898a8c478c922492a228f15e44a9546c58d911093828ab8cc8c928ab8ca0a50a231b6182ad8a2aca592c446287d558c54dc8c494ee25ec9498c98acada6f7)))))
(br 74
(br 105
(k 8 5 13 0x4c8af44844abdf6b70cb11293262c91566493fa4ac5ee49423d9224b719fbcc5791d799259daddf7150bb3d88ea8e23e679db2c3dbf5561e46f23aaf15f3b0514483da24eefd5bc4c4c4f6247314e891588989ecb10a1c7c49a4731648e158a75ee4bc98a7449ac5d70505512e98d4cce1467b22d7e2c41229fd044e9227b4487b58adc8282a9ecfb0798a879154a31f799613843dcc64ac93b823e629ec6c98a5f1525e27b758daec58afdb228c558de154ef310379e41be5e516487f58c54358ee244de2dcb133a244592226c9122c489dc8a8c927a5d93c82b72883bc4c5dc545b97731ac9231dc82d4c1fd928b339ed962749887f1dc7dcfd631547526ff)
(br 91
(k 8 5 14 0x2ac874282e9fd962767f2227fa5e8b5abec324649dc917dbac1baaf5d88db2cbb7f89104ee86c98a8cb8dcc493b748a88a9e5ba25edd65aedf61fc136773cc3c889aa9112587abdd663058aedfe0989462ac91babb2bdf63243267688bec448a9a233d7d8c992c3dd693112113156482263f1527e37b756a22445592930f2449bacb07dc549fb7596b53f858c1491758770b6196967f0f21ba6337c7d5ef3079888ab1d60b28745b24648eb3d875a2479559dc1e4fe8f892b251b7fb2c23c759c30f64a4d3a2228b0f68d82ca247d9dd16c91ba0597ecfc448897ec7c4fd4eff45889264fecb5a8289328908dc74de3cb74d55792916a992925244ee1eddbd899659e57713)
(br 93
(k 7 5 10 0x2fd2f13f9192f1dd114393926526f714a4c84cc44d9438266c31112339b65564e44bd3facb64294c29949c3c87a2626419d633f21f1b0d91b279879ee4608acfdbafb0b18a8af91c3d267f21e2d53397819cbc4ec3e4615e97becf70996c8dd7b93b0f498b157d1513a9325e4be2a8db65fe9b132fd)
(br 101
(k 8 5 14 0x24c8cae48cf67f2c4fd1aa24d1625e4a1923ccc60a51c49d273b19251d63438abdc24c70c8cb1097b870add496220deab0de4c67e93057d0687238abec0c949925589fcaf939292622c693270932c6e7437b9fa25cf70f75a89924d1607992aad2f1f127132eb459157b9fc2448b438891c23864aab4b88aa4cff3f2463aea68eabe2204ebacfe2bc978fd6449cf24ecc60af3156276f78f8993789315e2c67e494ec45526f70de3dd4e0c6995787b282930de9945bccfe0b1266be8f891a655e4bbcc364fe91a4c54e4a1113d92e31c963eab939251494bcfc1baf31bb5f3f8a714e8727a2d92e7f9fbedc227e8112e25e92510a3c7413b419fdd512e17ec4c55d1b9193b28e2a7e8495f67b1131b1564bcab91a8dc2ff)
(br 100
(k 8 5 13 0x3ac17d2624e0af311579a9c4287b49a8c92820841475d6ab48e1e49492cec4fe87237d88b28c28e63057991548c7d89d49bac989317b8b2a96a34960af33f84bbcc5064afb28e48c45aac51ca7b2cc5e692c4c50d5692c3cab271fe4492612545c4c97a257e04e9edee365164b97f137983d96498a4a5524e44a14398f3a4889d0c9d9ff1b9888dcec8d97ca1c3e46b521e898ff1472af1bb2c4e629d0f64e90f44d0a10b1b448550aaa71eef30ff4950b1b2ca5d564148509310f26a14f68110f4e83fc0adef233d97d0a5151b849d9e607b3fcee4a1e450e632746c0f32324cfeeb8280793ba742925179a2e2b330f225e6613b92c55f6a32ca4c6464bc6dfe25c496a621c4ea4e5eeb13da196d75c8e1e9b)
(k 7 5 14 0x384364717b86cbddc2262e17fa4c112224f6e14582ac9cfd4e888a86713f4429ee24b316cb8546ab0fe2222231325f436c9ed325184ed0aa324e146e12a731448a30f798810ea6552167ee149cf6d955821442ced46e124e7f8a0a22e1133314490f3dc7090a3fcfcf6d949bec0194f68b4cb64fd4380f70fa9b64a3c9cfd55bac4996a1324ea4c7b3f9fa1629710aa32bdc2f3))))))
(br 97
(br 135
(k 8 5 11 0x791ba384f6978872bdbc5b9ff1322a46462d0451b851245592324648c518af73ca8d0e0c551a244488951b767b3b0bb9da4a22a6a9e48a96a9ea240be3593d2ba25468595c445b8449ec52a44ac9ab158c86eb543db243887b6eaec8a93d6e8c564a8e563848c8c992a8c1ed925dadc4549e8918ac648922ac99dd0e2693056686bb5a8f21e4acc667e4645352989b1512525130fb191371105a95d1931936818a8811e54a11e23caf270a55da6dbaa1)
(br 127
(k 6 5 8 0x1311e67b2268909894b1b8cb54932261e546136a34283badc456961e67f196ad241fb1326e8dc953164840d2d464c431c642c902c92268ca256acb)
(k 8 5 12 0x50cc95ac54a516a38662bf08f2c82d68f155fc9c075184ef490b5a39267b648b73c911a1865c545f83ab85a67b2ccfc5262a898a4b24a5939155265e4ac495931507b21d962843a8d6c95ac4e7e5241fe868924a4be924dd4917d0a13a7f65b260a1bae1044b8557274dc8d97193a6e7f24e17c33a183cc94b0915accada73f88bcc3c8649c279879659a72f1222927b2c8f325829493cc9fd0c69a4a32e332f8a84954256c508a115cee861429179891658a51469309144b2cff5f0f638871286e14ea6e50da632cab34c9e2243da6e20512b50e13db4cff3f0a14e83fa4c3ab4c3fc55461429d07f9da4c142c544b4c9486a9fe7715a1831442b84bf7718a1c4ee3fd1c386769306755a52a13dafe26f7)))
(br 121
(br 100
(k 8 5 14 0x4bb84d9070c950a0a74bc955efd26e2a697bad962769bcfe3e34d3f30625e8eeb27f1fa489f885a6885a49f64a29ccb1968514e4789b4b85f0b39e51f93b2c3d9dda60ea792155e5309b2b8f68798c1493a7e6a93f4cc99d0440855558ab439ee3e07b9d865b4dff4592893c1499d1c14da629cff4dcbc9388faac976990e7b0fe7fb56631529a0eab5a49317d8a3318b5067150af0f6758a90447e4a7d0338aaa61cc499d4821e4fa632ca1f6c2126af0f29f8af75a5e92557e853d0c57a4c9394b9f82ad26831515eeb5b842d944fd4142a249f8ea2ac46cfa33a0a5c4edee1dcd90cba6dbdfe277318f8970596c8beab9f9edc313)
(k 8 5 13 0x12652845512474f3116e8dd2954126e224e2ff6cadc9f92e34d1d10a4fe2a89044c468a4443dc64ca10e9742b847b8a09d7373f9159784be2ad37f91123a50ca10ab11af9fc455a6ff9fb6526126384a2891e43c8a7448711b2eb06f4286f50d6a8922d4c2e9d66e925a28897092548d043fdb21bd131d5b8814a47914e710812dc9c3c897498a112479a1c548cbfdaa1aa55384a18a19ee4a82837abcff6acc492a3e82bac5b94312ee116b1d066d58994528f2524e21dc3650afd0d6b1d88cfd32cb))
(br 127
(br 101
(k 7 5 11 0x3f493a9c1431926471aa2d4d58986aaed266f12541526d31fa3196a3793232482974067135a87092f98b4e0a515b8851a70549a2428cf2057a5bf46f648a594b9fc4c28b4d6e1bc9799469a32a69448cb5527151f60f2a726e938c85d27b2b5d86ac64232d51c305a5cc4a6bdc24df68ecfea626470a8e355159baec9b89324ae17dcfe260fb97a4c4952241526e107f8fb243ca65a67b)
(k 8 5 14 0x113334fc33954a5a8c2664a49546e12668f9122253ab78989d07b13ab70f61e52e44bf626ab26c559c24d94926e1ea3428a70e153bec51a7a5bc4db2c90fd112b74e8d513364bf4989253db85461ac9316ab711224c89126979d8879ec8ccbdb2e17dafc3f4f64ce5e2a6a49652de27190e2a48b20cea52b8bf5253d0ea4cc4cf6e14984747b0f68ea656a23a9952ce47085754b5322a43a4e332f0a71c3135293316e13313439ed6b1b6caec1fa4fcf6b73b817cb32516f1f29a4fe4b194984ca945962a574938ccbc5865e4bd32bf14a4c88ca3e7b1771538a26b76c87b0f65f112166831324a07b51d2cbf1f266989390f73b2f828ceb4117b52cada973d279467b89d248992f8ab6592d3))
(br 137
(br 91
(k 8 5 13 0x19637431bac933fd7ca1a221bb113aebe9dabc2da9e95c64c9683270512c93f11d98d1d414645a8935581ed6acb2894c9d9c238622156eba0cf5122144eb2c0a67b0ea61a4c541ce9210e552ca3a1de8eeb13b57c57baca63867a896485554c8895e4f16b1d4c8cb132af0a3bad5ec53cbf44489ea24a58f9431c3256c81e54b252b74da49651b24ccf63a4f449d5f4d9486e9aaaf05957848a267a5ed3fa48d9a18c93646ca964b4109eb66871daf8d929416ad91e576dd14a294bb8ad049e91564c744f63e27f595dc6c49877298a0a243f9767b5ad343c87b2955623279578c949b56770f)
(br 85
(br 163
(k 7 5 10 0x3b9ec6f0e164885628bb0d34b8c53dc44708bb6994462b549e8f0d9478d5958a14662a465273dafc26576081399e4888977588fcf4fa896288f11f3f24e1ee7e7723b3b27e53aa61547d3dc7d9228d2b067412631d192315125d9ed7efd)
(k 8 5 12 0x2249faec47a4e2fca70a747cfdfa1e447aec4bb2452a7b4387d047e89fbde231d0bf315eed50971b25254a92b861e365192221c44cad5b2e19f94323e28d26632ca3651f29d6a92b849fa3efd6495f19c7e8fd8e9aaa328a9290f49e83431762ee7e3863e13dee494d523f43bb8d9379ed7e13d49c3c4ba86326371f11b87ca44b85b6932727af74fd131162d4c24abf7098a29249b249991ec57e844512c527e46d3f50cf6c98f842b251f4445dc941ba8f9f992d314a46d12111378578fe1c2fd121436d2cda4f6c57b88aaec6a8b55dc642fcb529686e105714b29b694d1bc5a87952d06866ab161f3b))
(k 7 5 11 0x1fc31592a3018a597eb252ecb079628d9878997eaec17489628e150c365c21fe7e879ed7e0f6364fe0f68570bdc6ac3c2261ec50fd8f8e187b25463dd0f05d1ee1f7f057daabf17ee17b8d510ea5454709b2dd87d0d761fc3fbdca59ef1f23a3f8fd474d543cfd9693)))
(br 135
(br 91
(k 7 5 11 0x6cc948c9123651f53d0c5389b6ea4a49416ad96ecee86bb2221ecdd57838a14c632489454dd49bec274573b9b24e43c9c43a8914cd4c57d7cfe3654e3546c9c43744dca5b6c95b257d4cc66045757ca490a2fd650bf5d4f3256cd4ce635454e7ea737526eb)
(k 8 5 11 0xc91327dafc2d5b2bb14a18b4964a8c13464a8d8a584c905926897224e2c57d88a945232d56ed0d76931113ec5fbae86294525d6c95182b7437da6492854ecafb70b2414a638c8a6cac9fd0dc2bb3d919324284a7528a14bb14284c9122244beaf62bac455b24555922a3ed0e638c8a562aed272f1d638475b16c617ce11115291f75b15461e4135d6365f74147686314fb18a670e16485f0f2a511fa0bad8aa30c9315d6958224e2c57d8c98e9196ad0e761266308dcfe4ae1165494f624f5b75afc2d4a69c6322945ac64528ef2570aec4ec52d0df61468c97c31a5c1e4ee50a963646cb2a32a375b16a6ab))
(br 125
(k 8 5 11 0x14147cfc28d7e31543271335f83a9924458b1b0cebf9fd4c5062a1fc49aec49abc1e4fed30dd1bb1d3f95f53888af4664eb714a25d7e18a65c967e126f711ed39b855afc3fb2c2bb1d9b8378af9b8d39f9ee4ac90c99285315e9311ed39bade2a0f34d12617e93378e12b964659562b925bbcfe333b16e9884986594d6e176d3295b212eb503ad97436cd15336102eda693295b22fc5d8d3b0d1533258896517eb527ea585b9eea50bddfecae1a6c9443a9c4b850cf6b54c8b2ad41e4f74d3ad6e2b2c549b2e332f)
(k 8 5 10 0x175091afd94566cb1f2b20a3a4a4e3f2f03bd650e2bc9bced6e4fc224f65668f1f55c6c928a492520855a39ed2f8f8979971f1619dc9636c925e2dc3ccbd964bc51cfb3b2636592865b24b7142ab1921a6913252b2ca4d8a2444914a409e52b15392b26370511208955b15a64bc93658498a6d0cf6cb13b3d8bb1969924e5ed3929490ab62a84a9a4c51852a8d0e23ec555c6c4c8a34387b49b2ca18cb5d895a3c4967664c7d562ed26d3828bf2329313b0719799343438648df4312e3f83fb56873b49b2c9295650c32e772f64b4e2af7)))))))))
(br 79
(br 105
(br 130
(k 8 5 12 0x23c64d1c4bc942f97e8517e524815190922442b0cfe044b867f497ec44324a4a2a890c93ea5e8e28a5f454ab94528b15b78eca2a2a7d979572967f0c9a39f646cb045a4c534fecb4487921491d14991464ba462465f0792fa24b7091464b9459187f9f83fcfe9a0f2a52468ac2491d14b74958bcc25293316463149ea8a62cbe3e02fa8e8a91cbc494eec52a64545b79afe92f70fe1f51207d7ea5c52913449fd8ae7139030904b6493f87f0fa790f23331889164811e4be2157e2129893643246931274f6365164607998a044324e5e1153f98c93a2c7da3b2c928859792591d2592eb)
(br 136
(k 7 5 13 0x115524659e41e6798a88562ac40aa6ccfde62847975875cfe4a495862258b3d0c57dcbc495f614a714553d02a96cf23ad0a1d62d9e475a16b33f79afc75a2a26e3fac5e661850c24a507f3ce6e8962862a244cbac45a4afb016ceba4d667e0795296e6ef35f984899d68a986292a53657e102892958afd)
(k 8 5 11 0x94a9549292c508f96c8fa8de664c548d9ba49492a2abf6cbec4957e3cca3628c511d6492b3f0cb3147731132eb8d895146bf29251ee2978a4a0546c98a8b0b244de934112a528894658a32d49224a4c542e2cb524c6eb64d1c8c92538692292bf315432f89bf45268a4292f4a497cc6360fb23098cf68a4f54f2f6588f98b231c2385298f98b2f7b898afc38b144557e1c58b4912a08ad268a631127f58923454f2cb7983fa3f230be1e4c64ccbc18d0a0b66347cfe0aa185e65b3cac4292b12665e45430a15e6bf11f91a8e13991b2ebe0fe25e8b3292acb4cb25d709)))
(br 81
(br 64
(k 8 5 11 0x26619527130e149c1c41d6a354f2384d584870c248adbd0a23527492ce3749190ea23ce36194d5849264546142c441bb09398fb0c235a12f305744dd64c5091e71f445ba718c816d271308999c4479913464c220e2bc4e92f712a2d4932160e0aeb50ae856ec25c2bf24a415d6234e1898328e20e1a8a4e273120f2542892c1c415267b91a253070713da2c534f72570c4c5460e49dee7ec56921d7271053d9c63ec91aa24e9a426463552f6e8a6b84fd0aba6c6c6a8a69c5c2dd7f8574cc4269648d2708265186be7f0858484b3088d2e893c24ca931c27d83923082d4c8e9191a8c9e443bf5d6cb)
(br 74
(k 8 5 11 0x2247d9e4222d9399c46cbf436422acf0938889bdc3b88583c24c2e10c216cf220e0ff07aba4edd20aeb38884b84388dd2a645613273c98c384e2448713c9fc82cb071948f74248f91f8498d1a3ec32e27091f61e512224e2ab16b059385f11d98a4b1b425c2c90b6328618a90547c1a8eef3324f24451b2a7070932dbce12236610c216cf2a57e8659073c9d43ee4e2d60ac93f85b2364487ba365b529051b31b0751dcb72583985c2b9)
(br 164
(br 60
(k 7 5 11 0x41d090eb110dd888ff1bb07659928d15f2bf4183885356122346a8f461a16232710a2fd096a8b992c641fd7244e620ae898cb999fd2783897889c1572c975bf42247f2327eafcc312e44b2cea17c9195c4596c8ca224bafc88b0d4a1717ebac648753fc1cf71ef4d07f93c44444c3232cb849ef238a841c18ceeeb64bf60a1d)
(br 56
(k 7 5 12 0x17e894550520a49e9a8abcc89a9aff11f224899e74b27a4e3f87f43c1c57d056483ac7d7eeb089455fa20a891c2ab7f86c9d45aa4a47e2a3905f2260a2e64a31838fd414b575a74888f34457e0f393c457217f1328a2fd6b0770c2442aa69284496c17c8a97112c50893b8e14982fb850abf7991322ac908989b1646f7)
(k 8 5 12 0x49c23e0ee10fe445c2410d641dc27d02fc24ee62821b2cb93eac425e75c24ee12425c931310a630e11490929b19075a2d7efd1888d10ae12497cfa51c89b148c98a8b2e8eb1b2ab0625b093d046216ceb42c243cd7e62bdcea89097c4dfa1d4858383fc4ceb11b272262e64e5b1d624ebf11ac383846c1dff6322a2150575b251618a8923458a1441dc246913a58a3c4cf39396c8990770862a1562455275cd8e121923ac5b5cbf4416627f84995755c4e0ee14e83850b474945f9724a48d314b6f308d6487d62c8dee61)))
(br 174
(k 8 5 12 0x2fd071123cc46b14e20e2c53ac248e80ba715cad632d920e41c2c5d687aa88905d849c58a425aa3646c9ff1d1d60be932631b7fc64448f2314e1abc24eacb212224388eacb628b511b659d43a98b098c8c917c24ceb45ae4839d6cb7ec7c838eb3887e994a69e6c30f2bf5286eccc1fd731b2356a225aa1bb331c4709fa6ab2ceb1106ca22e13a91958897c645cc7c3f89d3bb2c6585f3ab6432db3113082127765b1432d1647d566c8bf356226119618b4b0eb84cf492754491941c49c4c1d67fad632d92724cd6b1120e7990728aa3bf5d71f0b98f85cbf425e3ec565c6c4663e4745a97f196cbdc839e6948c5172938f8e112ec56595f32c3a8cb55c7d1130c24e245)
(k 6 5 9 0xcb1fa8503a97d96d907f4298a21c7f0ee85086329b27d65ac43ac9ec1cea186321254460e7517e7d709fab90c5a59b22128cb54c2414e1a2870c153a4143757ee14650a89)))))
(br 117
(br 90
(k 7 5 10 0x1533d98c41ea67311d23e89cc532fd0d654c3a93313979092042aa127b79c644be0e1234dc7e122271d7e830a160ac90d64a8718886124688a6438c14ee12f3aa3c1d6368d6c9111ce88c4c2dbcc898a49c60a13261319e6fd0e24c8993ac64f61e63ce92710fd79c7c2232f8cb6516b9)
(k 8 5 15 0x21613192261e4e647c738cac43e909309192e8309acf61ac4c9fc3ccb2fd07f224b679a54164fe798888b2231901e4ef2f79bf63e44dce11230cbc88a1242492f314584974b122284c1526b92a29792f2164a24d1f84a0a2fd1341473a3e41d05499648aa7a89a82438429e60b497eb248487f3d8424b67f898793f4899498fc648d85b45a243ce661faf38f984663f417d168497526cb27a4a8b127e95659231258cafc1ecfe48e2a46c4bd175d8cae5f62e5474bc454544aa95658a9c9ca8a7a955cc447992f25ecb4d84a972f393c960ed90953ba2a48c32ac6122370922a92c1d9248d49113126e783c94658cb91c55720a0c944aae5e70722679a4a17341b8892ae5ce38c164e14991c55551e6bf22ab9172fb8c8292739983b964a4956268741447d499794713331126326274982ae5fa9d))
(br 75
(k 8 5 13 0xdd0bf54e671124a2fd72d920e7fa4a27f116293f163070a58ca2a88d35729323e8981dc6ba4c4dfa1cf1b224738f71856a7d8e744627270f7a49498a8610e230d656b190839de3646d3d9991189bf57220b3f3fc429632511f7b949829c43de924ccb17382dc242d966231362aac3c91f364f622c44692710b588c66b20331fa6b22835bf4f6771fa4692f3db64fa504448553090513b4d0e246e14b222b4d115a6e0e93272ae998a8cceba3dd574ce93190476e288cfc8afd498550d6b911db8a2293223331511ee88d2667195fbcc2831b9ea0a1fb4748c82a4e0e0f33d1564f6228d27afd1118c8526228d3f67a3f52b3308d23e7e9660a234554ac9de60e25b0e2770e22588c44547939053cdfa515336290c0bf6313f93d15332ea4c1c50e49c5c9ee0aa99e62745c96c84ccebe3f4264867b0b7232b2f39f9fe26cb)
(br 90
(k 8 5 13 0x41442afc6ac4c6cbec3d93a4546ca76b26abcc42542187090b6b988879a55b21b2444d95c8852858a14285364767b10a36446ae52b15ac87710ea16ac6c84919a690993891cdcc94d842c4c44d0add619fc439aa374979155fb6421e3637667117d85257e355430761893b7493c54424509325cc450e1727b82cfc416921fd426c888ae4b63b355e6314bf1c4c920e41cfea105ccfca708153aacf71139e268b13637418ac95250b130866ac8d5617e812b245ae48c97e8502c9ee128c8615fa848cb65e6f7)
(br 108
(k 7 5 12 0x9196d191197b9fc9788d94b197ba2c2560e3f63641dee4442cc6c4f5fa4f51b3f08cdc6969e9e406f52d2e3283bdd16f302367ef31d8ff7baac1ce367b8954948911b4a92792c1c929233f917157db243d83dc65ee22251e2ab949516bf1261e53d16b57e4b07445e6113078d87fc649988aa227f47c83a7b33799e516cb)
(k 8 5 12 0xbf03da4d72f31e65c8b970bdc6e91f838c92e4b641c83c4d1647dee32c79ae48923e65b74e230cf33ec24d72f71f6798f35c9965b8c88cbcc83b24c310789b2dc33311f20a935c842c1c93648fb272a0c1d7e3251f8d81be26c339c0cab90f6c98992782b2c649ce0cb1322b05659f42e4c935a4c8992f8a91f5cafd16fd1920b173c1c6e9fe1631520a7b73a4c24b195890712a7b5c85d3c8dd07b82d643b2b283b9cb713125588f237525154772dbcd236591352484879224facb0b96ea4d867f)))))))
(br 105
(k 7 5 12 0x97a9c2edba47cbb91864c8c4f65e0ff3f58a160a1933b1962a2aacbd92a38a92524abf7d88fa0b2311f11f2f8483fac447cbe0ac975a4c479618f8c911d8fb2e1232e2a46cd908f36636c924637b2e26ab1624c5fa829230feb1848b10459553146898a3546f72624c50a47d1597963050fe4f50a1d6971bc589fd97096489d14958c5445563095fbcc2ee0ae7)
(br 93
(br 115
(k 7 5 11 0x75c3c7fa1e252495d70fa8a6c2671d7f85f21c5d2c44d8ab4348e0e20b432632f099d1c677ebfe361321625b24b49a19541fd6226e5291236544eba987941687598798c3f47eafc88846d262a22d7e9f9fe0e4cd23027696fd5cc75fe1c43d87b919fc3b8712e431bac4c9ecfe5503fcf6716ca2c5ca761e93)
(br 73
(k 8 5 11 0x2fd1522af726228e124c923159aaa632f6cc1ca0aa6266464bc83a2d159d915ac86ec46130f0d9919f64cca57f838b64365ba375170f3b8828552c94984ac43acce1ccaab90f6d947a3448cce222d97d92f2c4d9162878790f365fe9b11187847bae5e3b8511fe9905f28a74f645452d3997c1c9d832d5c5997c4c4e4979c5150f6a545c3c87bfdb2fd0b98aa7e2c4eb2fc455633f83905454588b1759498a88aac48aa367e550e22c85f5ca2e1e44c65bac4f48da5c1c5c88aced624c8afd250584c3c3d8b1888b18a8dd1d68f1627b2a9157da0a143aec3c88996eb84cfe463f46c8fd2e4b152a35fe7f)
(k 8 5 14 0x479cc6ca8ca0a6f13039b6477a98b5366270f051a3696133115f89911e455b23ba361f430916c88993138b6532fd1322653f278d52d4eb4789d932eb3561e41c589962661eeb3f8752642767f0541c58bdc848b9424538b13f96c71888991334f0f33b6cc3e872321e1627b8985889127efb27a4cc3cc74316a265fb13889430fd9613248c44264aa265170f1961627f2d51543c4c897c556351468997ec4e76136b110913325588b1425222e56b11084a0e633f87598d32cb91a1c518b12d4a38388709d21e47074d9fa46c2730746d7c8d91bb7913338a51558dcc532fd6cbfc5f9b21aabf839091596ac44d98791323ca9c3c829bb3b2b28984ce265b478a5564a3162fb87c441c62a7f8a514a9ec44a1c561ed946887c4438a2613d94a831b7f82da951587b65faab)))
(br 101
(br 63
(k 8 5 12 0x1131ba7b94311b1b0c6a19133dcfca18b18d91b31b754e1928d51bfc4c962264796e858bdcf616c8723e7b758473743248f1524e4242369729a1bdc58bad4e4943dc1446c5493c252ef3089235464fc57d3b051493a887a8c25d7230c93ac8e11b071c26ed2ceb91855107759643a875409532cb743a8a0c9d9224ac9113939656222a75cdc75c8d72654e82bb246f48c55e9648e4a4dd1a37c4c938713f427647aa9567f110eb9d8474ed239fc55b29311b318c91055c9ed26e7)
(k 8 5 14 0x1264ee4e4ed22f7156a304ebcd364153b07b649aaf339e4e276ab7ea5c2448d7b9472f0867b8475eef33f52e3ace7539051573b08abdd5621c7b1565bd533dc9c3abf52ef314628c9b75c8c116b531b9e3e3dca31d67b8eb43841696eb2128abde869b23651b865e4f19220eab0898fb9e3644c1bb294c915a1bcdee23ef346c4bd3689bddb20f7559cc22c84d7e66f32261aaf3998d97ba345451b55bf52e6f1b22354e2742bb747e9baa713f14edda1aac11b436e88d3f54e18c489b2dd4d99c4e86c95dba21d4e8b8d8d906c96b29a58df437b91b1c219d1b4b09b1564699e9707038a343651a70a4e962347b9c47755b743b879156e126c8d33c8d46ff))
(br 95
(k 8 5 13 0x494478f6fd24a588f73d9ce8509339c2c4e63f525a09564e9d21e365fe0ff11438474e6852221ccb18ab65562767b27644c44389252e8f737911277254285b3fc1c9dc54948d90feb992887cee2a9d49bec265fa23efd4ed0e2d493c4c4444d5a927899928b73bac4987da4cfe7e84c9ed6a4bbcc08583b859214ae110f70bedfe23a84b85e63651f0c2455136cbf47e9092da22263136c8449cd0ae123e3762247e82294d91116ed047b1133de2a2148b1dc592949422afb6c9ed1dab82bc44f3849c5564c41fd164e8853fcf643e5f07042c7677150e21cc9d112225563ab65fa1b2ff1ee8495d1d1121ece23092dc2384ff132127ebcd26a3)
(br 100
(br 81
(k 8 5 11 0x10a1fa6c75d0c4291383b84455257584f41489b865e1d63e38426cee42bae1f2314b898d98d8a5c4c1c4e16cc6e0e2971391bfc4551684846c55090a245a136d4d91346c8dc95097090513b2524aeb11f82cc447e8e5251b1593bcc87a128f88ac3c8f97c364426471f2fd0ce2205091029d07189b644ce1e1451e8570aac8491a13a41145c21e60beeb84a365e08d8abcc4551a1eef39397e3e57c9dc5408d83d7e76eb1d63d884d04e2f33f8b91572327282a4aeb24b150a2194813fa743f915424e12fa161e93)
(k 8 5 12 0x24e1e48e2ad911b5a92624b1324f156cbcc9190f9d83f9ec87ced6a43c879438d81bce643cfe9392c1c91c55b214423e7f83858cee2b271b28ac6c8aa128d92542482cc42c6771593a5de64144ea1c4250f47e4647de64f1b21e67210f6c9ee86415e613323739fdd69b10753e4e7b8429bc70d2445c7e664ec82b84524e68a87791a6e1e14947de7332470f082c7de68992522b4947e6687c9d2e43cf71ee1ce1e1ce274910f828e13d91543cae23c7fd0e3a852a64f50f319439192922a8b79c7d6a13d3dd0c8dc4c8dc3c25d2387c9449d432a89758c55b2ab))
(k 8 5 11 0x24a8a96c630f639bf45c48a0ef531252c9edc217c790b3114551a8b2261ecc641d2311a878791510c22a6f7995c3b88d9bcc6894588eb848d7b9273654f0f317e233f02fcfe864e4770ee6783c7c88883a47432a9233ed1b0f39ad44962679925212f399a1e0f72270f2c889c46126b11339e4a4cc36b1a890f0588fcce731058f9b207b5a944b6f320e23f1b5a9132d98c19c83a1f2539c8a2231314111b1128bccb6559384c63f1b07728bcc8d91b79e3c89877475e61125509ea35e689946225b035bcca2877ea5c7080c2777e9948a48c8e91d7e9251edc2f32d88ebfd1f2128f9132dc9c15c635a912494a0c6c2d9dcc2e15584796c4782d984c6fd0a0c3cb6e10be1f9fd26a3))))))))))))))))


end OMA.CellWave08cefc26

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9.H2 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=true→c 121=false→c 97=false→c 124=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 xlit11 noRed noBlue
    have hn : ¬ OMA.CellWave08cefc26.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWave08cefc26.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWave08cefc26.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave08cefc26.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit5
      · dsimp only at hq2
        subst hq2
        exact xlit8
      · dsimp only at hq3
        subst hq3
        exact xlit11
    · intro x hx hbx
      rcases OMA.CellWave08cefc26.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave08cefc26.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7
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
        exact xlit7
      · dsimp only at hq6
        subst hq6
        exact xlit9
      · dsimp only at hq7
        subst hq7
        exact xlit10
  have comp1 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=true→c 86=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 noRed noBlue
    have hn : ¬ OMA.CellWave08cefc26.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWave08cefc26.closedCell1 c hn
    · intro x hx hbx
      rcases OMA.CellWave08cefc26.r_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWave08cefc26.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit5
      · dsimp only at hq2
        subst hq2
        exact xlit6
      · dsimp only at hq3
        subst hq3
        exact xlit7
    · intro x hx hbx
      rcases OMA.CellWave08cefc26.b_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWave08cefc26.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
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
  exact ⟨comp0, comp1⟩

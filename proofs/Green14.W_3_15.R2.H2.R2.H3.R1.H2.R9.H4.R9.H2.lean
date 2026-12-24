import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9_H4_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWavec8864ca0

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



def rootR0 : Nat := 0x10801000000000000000000000000
def rootB0 : Nat := 0x5516d140000000000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 96 ∨ x.val = 112 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 120 ∨ x.val = 108 ∨ x.val = 122 ∨ x.val = 124 ∨ x.val = 114 ∨ x.val = 126 ∨ x.val = 116 ∨ x.val = 110 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 134
(br 125
(br 129
(br 103
(br 74
(k 8 5 13 0x7314ecb0a7ab96e55d133887364a4c53db68b0839c42bd1a204f2354e24e8a76499d260eeb70cf4f13aa3a7b2b04ed1e0e6dca516250735688b5b93e416a24cc2bc9e2dd3fabc8e92193474fc4988b4ad6e11a4593a24d936783cce526d2561074ea9b5119224d5b338e8bacec49cfc27526458a8a4c10d27539989d6d820c8b32ceeeb071162c67e24c499b55a546574d94c3c8d9579d9334ed5a4ec9193b88d7c162839dd5e7a16e2bf2949cac4995a24e5757879112ab7d24699d24948c391a624ac8dd5c83126798ecf45dd261ad162c4b2dde6624e3a24c49adc49d5e47418388ea5693126324f22651e3262224eaf3b14a20ea5578b941c7b49a2e9f21)
(br 130
(k 7 5 10 0xa708110289248a7216a2ad13d3c91b2153ea5049d44a8cfe4613a9314a51d4e8b958a89519fc8c3551d4989d45a7b2b24d5c6284fa265a4ac9315b692bb199e93d324578932155a2154b699f9b44ae9e4ae8321)
(br 106
(k 6 5 8 0x112a9106a51de4f8ef9994755d33266ef379e49f89dcb45bca4da4b452ca61e14a4fa0c5494144a7a9399c4c4ad1e29441ce69f24627e6687a5d06b1)
(br 82
(k 7 5 11 0x9ecac215b646563570ad4462653d576d8949f48cd5d633314113f47948a0c8db60f246cae6f9eda44fa26116959b5138dcb49992b29ea4ddc854f820ccb0720e850af83aae1269f4112d41ac64648d0f44424e825065624d53079a0dde67079488f0b78791e0d71916e7962a2c23e9e43c43d6e5733a0c9329e1951f1114f1927727a79a086d58d5e7721)
(k 8 5 12 0x4a427e9b3325adb1de8389712f5391c8443d2d197338983da5c9f23db620440a3e42ad0839d841a6499aa6ea2eb4d05bdd69b0f8982de832312e96c3c8e97253627336d9331b74129a24d6e53483adeeb232820ee8fabcee424b447d546d8b199a34589416dc3c4868244d52235733b56a142654e265292353e10b4720499c8448d099f957a3cf52e07399a761cd1a9f266a791a3d81e63b571ed62976d8af07b4b8891b6854f9214cc445392e233214ce1e0579e6433b11a264f33333d3425d235888c9345383bac52e799d911097102a73ccee7b57418a709f44ca44e932b725a4689d5b94f3d25a4b43ca656edb4588115a6d14e25cee3d92d5350735c844cd3e4a55adb1334fe23130ee0f74f41d3d5787b27a8b539e526c5)))))
(br 98
(br 79
(k 8 5 13 0x2d25a561afc9c51ed32d25646e7b1926f212a224d3d95848cfc1b769a9cdc09b44da60a53d47479688dcf52b0b952cde424f489d1c29f2d26c39a56435314615b139bb6e67110db90851d1e5618d1111b4d99c749ea5a14a16d4d49ac4db0ca96a32b7233079991923327099a88b99689932c46420e2254ee912227b0a53da0c4c919a5a35473b0cba392e46489a37060de2dd626dd84ca2049106965a2c9ba560a241ade7a9526e848278ad9bd369713037d34b0d1e4e0f632ab456937119bb6ed22dc4b907398835bcca5763296ac46596e88c4c9b92e0b769116cb0e65126f2d32b6e6649c54e6f1127b071132d9087113393a6e2243b9c68f690a50f689b4a0c388954de5652a354729)
(br 91
(k 8 5 14 0xf3212660f2a33b8fc136464af4d90a0414f513c94d99c744494b295160ee9125458a4ca5a2ca712a9b3c84d9949b848a8ec2554189d2564ea9c1a4da9b2670740ca40d29913a52ca516242256461124ab5652a3252968b094b296aa2cf213b90a6e8924616e5a12244a8e5361242294650d245a667684cf506ef10f3b9374d834ac5220dc3bd6c8288cc1502933d9334dc53667534ec419374d9375d8bb408a32b99c91cb43892a2c438a2c9223283255022e60e933c88dcb40e353458589a5069126e9b32abc52e5a48c418a513a6945812b5f90d355f279e8ef0ce389362748119c88b55175f25a4c91d4db6e661294e9ec4c899176af1338544a0c91841ccebe9b9b8485324a8912555e8321e0f295204b64cd5e9b2323c92147444bbe0a96a2e762544a5276aa2c4192d45bbe8e6f)
(k 8 5 17 0x4a4ad83b9ad461332d53bbc518a58894eaf14e14ea3899a7c465a20c4ba94bb6a9bc235462c4970d5254d62c4ee4b9e42b4ce9b08c9e546a78788292a7b2b42c52a5b29cde52490c644654a414a39b8979fc443c95d1e4e307578951cc4a9774f11a14a7b4185a4f6830715891913da7d4c89252712b9e451a0a8da68469c60e1e4b4aa3050add3cf288c843c8d7074088d0e3074aabe4628c8d13b52a0e2ee9e6fa3a4c1579b93741a769b196ad3792d4cc2b8ad0833ca5d6225d1aa31575194d99c742944bac54629499a8d074dca61edb)))
(br 88
(br 106
(k 7 5 10 0x8346d5703b9addea32ae3d89b0ee8323d766f12e10aa928d0f21e83478732ec5ac1ceae9b24d1cde930de22526106a55191907316ec283112a3083388e70799a7c4a5de25b294888f5d8a313799a6c3d9270f1124a547247334dbbc2a63a1f52224e1e8f3c8572462ba665b08eaa51ebb3790f04fc6e6ea326646e6e23a8cd5d1e26f290a394a474724655e33337787729624e67198796d06b7)
(k 8 5 12 0x133266b71b641cb716eaba0e9315e5baaedb99cec53ca7cdd3f919073bcb713e8796f1d0f22a456a9d260f2716dcee6655c57c5bbbe664fc98a3eaf232131da3dd44c6ae20f499384784ea3d6f579086d242a9212424da8d8e9330da1cc8d49a246d96e0e69344c1e5241d210de4bc8c2af51a791ea9121157a8c8d529499441e924263a20f3313649d5e4615f071270f94a36ea9520e3bc77d5d2d8c919a39210da9985949aa44e86d14f499df33aba5b19b2a461e456a8c388f3210e22a6930794a9427c6d2ae954984e88d51cf44a890a5527794c92314f528b7abd1e3305))
(br 93
(k 8 5 10 0x2bca7a942354a2a5ab3d15f0520a0a554cdd5e330675288f15ea5909515189127f51828a31bc44c4251aa36a84e9dc356f220e326d82a3e8e9312220626047cde223bc48a3e8f13429131414484da04fa06d47a251aa36a8ef2647789d2fa2423d2614e77c9c194db37378469b5335182b0c2b9362be460935790fa99e424d1313428ef44c89a14a388f4c86f3bd13054e843e424f52943e275326e9492187832d355f4152889aa42965251c3daab7)
(br 83
(k 8 5 13 0x10f0b72453a56c4c26d6e2b54d91c8448d4626eb787843cde43e3ac327c43ea693568af9584fd1c5ba4477c842b4ef909bc488af3ca6e2295027cb74b44c9589f2de9689956d23bd49909132762926f4b66f2188a94659de242672b455c4d95ccea52a64fca388aae95499752535324229516484d228c909472ba5444d0b61a6bbd6e12645a1494a22a5042dbd114da54295161118c9e6a6cb4fccc6196e0f6ef45890d353e27d5a484579ecc311377adc90a669f5e89108b57a242dd024fa760a167779bc244de2426f7789196ca39fb0ca38829e55e20a799fa4ca49478e933136911e4a2414479cd269f1261229b34c3d96c4ca3ede4a49dd9ddeb70659d9dea384fa0b5d4dc4484a7e0f6ef5bd5d2a3bc909df57246246ef9089b267658895c9f8b7a472715e77c46420f2a4adeae7b163a3a42099c665a6588a7d4b3d)
(br 78
(k 8 5 12 0xb7186136b79ba5adb05d5ba4449d3e3bd6e48c5b9274fcf60f211de1bc47b0c931374d8aad2d732189b49ade1e27c19d5a2b61243d36c95184bb0c47adc87891c850947a4c4996e9f0ce04f61a7b2b13723908485872b16e326eb3b879be0e950fa4d93d297410e239292c9908484e28f123909be0ea517a4854a4a90719c33a550f09587a8d2628c5188da8d342aec94a9bdb64c434895988db4d99419c4a995364ed16ef2aa215b614794d34baa0f0f21e914a8a536c43d5711a55366f5b885056a2d96518db2dc84a8c5696e52d476f288ad16e9549d34908a324e959dc1d3f33)
(br 106
(k 7 5 10 0x43c9b0e25c92e25e6e5ac9ba467e9f09f1f5233d0b616f41b091e5288d4cd6f2d29ecdc488b73cc9d3f1313e838b74d8a91364f9e4da2dc838e69f998c387a5489913a684b97c3cc4c17d165b3e8459f448961549168911295122469724dd3f4aa7c586828fa587d2c244a3612a3)
(k 8 5 13 0x959367304d96c4d9274ada66d4fadc4f89ecfea6ad26e9583cb6cb79987990abc2bd6e2b612a316e186b74d8649b55b0f2aa2bd5a2bc958f6892a2aaab4de4cc4fc843d96e6d4d8a34cc479476fa389b9fc444d93e878895185727d3f28c6dc3f1e2dca0c242355e87d54878a33cb6c69dd4e21bc37c3c2a70f56b6c4fd3ea36489ecac378a31cd3d95b0c4795f2313e2be475390c1c9e913a9844ea6ad1b7653692790889a348c89f4da0c4da7f53ae9532df212aa26ea72d0a347848a5b3d4fd1c255373f8889b27a6f0de0e236a6cae49d334fc860ea5))))))))
(br 135
(br 73
(br 148
(k 8 5 12 0x971c42a5466daa63fab40fa9da088b1165708b6da5e9a1767712e3ea765a2b458a5ca0a7f0790a942b456c951629c9dc1e4e2dc519215b9dc908535f89b3ca05760ee4095422e8240a74409130f34145a346dac52ec522625c3eaed622ed3b51889a949da8d162c57a226b7053d869622e265b2d2aa96989a5b3725ab954b545197e19c19d366f20c5788b33d4c5786b2fd160bb7795ade9a4248b95ebf0ce57a6c33ab64a1469d1b6c317eb71462fd6ed50dba7a662f677079385b19ca329225667cdea21024329247572dba5c94b397a2766634c7929e4eeaa9d93c1cc24fd2b27e9596c2d8c926f5584c94276ce2935590c1d5295)
(br 153
(k 8 5 12 0x3884cb6d3a851621f53aa50e22953ac508d4294993d342742a685bba2e96246ea0954ea2e4f0723249e9a4652d38b54899132c4e25446a8539e4db1aa5fadd0a354a35dcae9a2fc468ad34a5ca486dc26ca8517e338bf5bd4e4aff0b11b69d428bb629aa3243b97ecf0bf4593b938b92c5aa54d761728997e8b0b097279a58b95fd4d0ab713a9389d0f2c54b8792da2fc2cab682b91970942b6e9a17a77193530ad4a97ecf1722c4a384b6e4b1d)
(br 103
(k 7 5 11 0x204a915a9712e529e44c94a56afc1368d528a52b50a295574dd2edb0f2275161aa991aa891026a9e50a11dabc85529524a12f371079da2db61ecbb898c516e22d2a891963dab50790d6c6d84bb6c9694d8997e13b40ae5b6852262268554c409fd7325568ad11a810f28b08d5ce043c8ad46a5d8a6a89d1063c895d5c9be06f60a73ccc5168526e27641cf32145aa52b51)
(k 8 5 15 0xa915a5fa4a5508d7f8a95897e1f4893ca1498895a8d410b19bd4dfed51762c4a34b8abc9d2d448ff848a69e44b6af3b1453cc764236c45adc5d92ea308945ab492a43071464857677a086d06f368796aa548e84ea433b3595a8b22e0f2a313a8b41e772705f9668215a839ab414484a86935d048d5c92d2bc2bcbe1452abf1728db989be049086b418b946d2c908b946a2ea62b45895abf8984cadca71625396c40abc3556e8b3ca14a088ea042dafca38b8797faeca089091753163139d8db4842fea7257fa5ea2c5))))
(br 103
(br 75
(k 8 5 12 0x20d3b0c55687b0d596a0d63290d594aa430d626f17e08bbfafe6689bfc48513428c594862c8462c4e7652513132c31aa18a5d4ea0e5e810e24284dafc32cee1e5160815d9c4c72f998a49dc9d93b4a4eecb8988529a7713ab141a943c94545858a14c6294569ee262947d418b91aa8932d8695094994289c42554a8b9788ca94ad65894a941dd4a569ac4a92d569ec254f61ed5a103295288e264b496cdc2952d97cccc626c1ecee42a74952528ca9506db)
(k 8 5 12 0x1964aa9c6184ce5e772da6c2554e46c1dd932f1966352a2c12b135385298c4e9ec56abdb61b61e4ee36ca607952cbcc7334d832a0429d029b61819532b72bc578af2de0e9507f4c94a4db6d0636c989e46da949287915d2a998795298c528b72967625ea598a0c4bd2a5282553652cbc3c89b6d97e8199829d6e52cbd078145a14102ad5383f8afb3a5f334d897a5a0a590a16a663458990ce6f25e254de9b61aa41f5322fc52c4d1a12f99a944cd4b254d91345c486a68b85797a6c41b2c41abd0210620d4a252a53c97f330a59785298eae4855f5345899a268d2669b0650f2710e33344c45a0e5e26c97ccc4bd21a9a0d1394a94899331024654b2f41a74eebb))
(br 98
(k 8 5 13 0x8326c52a8c56a1414a77a9aec4d9626f0fe2369229d9612a0ee2ec85a698e5f334d8264c6266994b9dd46ff0d51368341d1613695a5517578af1aa2fca73b44c3583b494953b84b4ae1a4d68b08926562773ca8c0de224d33b20516204ee83938909459792113337cbe927714a1dd0299abd760febb11d2ee424ca2c35426881378d54b4f32f2fd1622ca694d97a6cc7330fe13a4c9949dafd17132769b89958a4229c96ac299ada260ce264ee8ccbc8cae42328b53b56668342adc44c32a2685132630254ef2713a859984ea16268b24e0f289a650a835b840a0c4e9024aa960d24dcc6b742ccd36464898a4c4c8c9df339691946a944ccc620d36b14b9274b44c855ad9349396329232a5099658588efa5a64b916257308ef939e45687f52519658ad26c56c9e5a8d0910be5d3b8979254a0ff9994a774c8cb46a5d46db)
(br 148
(br 93
(k 7 5 10 0xd3116ff30c65a745389d5b9861e4fa1876b1a69993331bfc1bcaa26c554089b274aeb797af43fd96030e966f588f3755ec9423c61a265e226b73b8c31122251353add7ad50cb2a72f968a4cbcde14644d16cb08b1a66f0ad26e666397af5fe1222e6712ecbcaf2922bc389de5f2103b9166b97cb56ea5)
(k 8 5 12 0xef25a8f25a971524ba5abd0ca25c46b2d5b2512e2a4da36c578a95b835aa49741cbe5aa505b54816ceeb70f65bcb546d50434b9965786aa5c5b92e77106af448d313620d6e6d06f5babc83b2d529512e34cde2f5860973bac5fe23c6193620cc34bac5b611689af41a73b458d344cee1ed7b2711683aa56e2a54126654b24518c9ba8a3152b783cec44c19d3145c9d6ebd14d84962152b1328a325d5a28cc383b2d2a4cc8312edb0973d94b226976db2c0d6d39783b9ed134bc8425db634c3ba8ca4c9c4587736949938b7549ac20cf69797cb54a9d054cb56e19640b0d5a29689adcc30c34d897083a59e4732f5e845902cb2eabd928cb0f2bd16e97c845ea429d04dab42e8f28b97cb54a5d422d224bca92da322dd132d12d4498622d135baf5aa3fd2b2b44bcb799a6c26d2ec308b2b8a38b8f61bc4ea0586cb2bd2aa7))
(br 153
(k 8 5 13 0xa9af45293a8b13626d3a6705e98c17e8131a5d7629440a24ad17ebb15a9d458a7212296927112aa48bd525761dd63254dcbc0d261458ee15a692ecc6a31129689b1aa3c8a998a2d7a13b3ca2c9da0c14d9da2d13131172f428bd113429135ebfc549224d9aa2a7190634297a9b29228ce25e9deca1dc428a73c98c1bd7ad544cbd76214a91de51a5ad50bf424fe4ed0741885152653b95e9558806545cbd532d11b295162262622c98c9d2abd03584d254df2f458a0a2e261ac7f0d612e268b69a145d85ddd56210a4ecfb4d8989512b271931326ca3979dd3ab706542832a4a52adcfe185364741c4ee31a6d2e12ea551897474aa8a317b1d93844c751311a9b428cb4bd3455512328ad4b8c925d365541dcc2a551cbd3adb)
(k 6 5 7 0xb5af44c512b717e3c84ea8c6aac56e53cdf170b1a988990285a68a9cb5aa1127909ba9962d324aa6c4d7aff))))))
(br 141
(br 103
(br 69
(k 7 5 10 0xb715223305242a90792faed4acb1121728d3689f2946d8283c952b70f2a590a149ea0a5149e85cc14c72da3857a7b050855c85cc1427e5e712490517eb936d1c57b26a67315ea38d516e9527e27d4a25d8b210bba3afe220af532744c9e4408d53caa41e4ee2a56e12a4b4ba945d9522424b88895649cc628a92d8c50e29b16e89428a50e2972e8854a98e5f33)
(br 97
(k 6 5 9 0xad06d468ca9509532a7c3b847a144864a389dd36bb0256232b4d9192ec96ac42c513274daa93288106f82d151a7f13e414a2a0b514e84fc15aa153114952a97)
(br 93
(k 7 5 12 0x8511982a4a7720a3785747a049683b9bc9eaae4f667371632503ca165e714d8176ae774bb543793d3e87925e82882c94c24b5624de7b230f22fd0a2fe23334d89ea0482c952ea5039bbcee2651e48c54a14de0eecb0ef514ba741ce7a1ccd515ea5998d5474528d55fd5efa424a915277415132921532399ac64a2249e962a91965782498cee6f0653567a2fe2e82a06a28d)
(k 8 5 13 0x1dc42d144954b210b1a4a5a3252d9289525ab154854a0b254b8ef2dc6a888a94968cad52495ea925e7a162a915a928a92c5aaef111199494b8a957a56a3230955f8bf4292d12a90962774746a8d54ac4552077133534aaa45494d5e0f297bbc3c9dc548a97794c4a8ad90a5e634bccc6289f94d97b56924f4c518b37be90511ab12a64a0ca97b5427642ad778d52b4af38835553111378babc5490a2a6221bc36c5d5f510bf428a957c952a73137153478985690a54d1c25593533184250ab11114952aa909786f9ea5552274a92546f589cd1e25427d0a20a85162a94694c193534691722e9fdf419c452a735792f05296156cce8f13105298a923497a04e75312f779510ef0514b3d29c8d2ecb))))
(br 98
(br 79
(k 8 5 13 0x12f5cb2ca4a323cc6e3ce7eaf05fa2d0a465172326557838bcd5318c3ce8228e5e6b113464ca7f141515123cccb5b0af97cce5ab712f96897a08cb5c92f0b197b2c2749797cce32a517e4cd622665b2124b9362da44ee26d6328c9992e464eea59693317213a974b632a51499ec4d974728e20c9fa6ef3b48899479bcb6660f6832a24fcae4aed6f351857994b5a0c56a6c5fa9a27b37a8a5af308d5ce04e64b44886399d4c96d1cad4b89fd4c22d1256c4c4c8a29511639afd0b11)
(br 91
(k 8 5 11 0xee4f12d1e448e5a993bc9c4c93625e88a0dde194eebb1322ecca05d429dd061324d1766510a444774aa0e9e1114a84b48a7793a8d7e7f0e225a998988544cf24651124f2d232888a351c90d4c38bce5b4f3f8266832d25a56e83170ee133c4cb4f22741772db4a64cb2f7787724e4bcf6a312d21533135fa2c26e5a4bc91a33275189b10a8ba5a8b798bb136f3328951227f2942eaec42977170f6147651727934cb506af)
(k 8 5 13 0x4460a7f26c529962227f46a8c3f95a12eef1fc4467e575195e2544c9114aa8d7e4fc4467e1dc3f8fddea312abf25aaf9e83bbbc5254aafad89b106af12d162af163279184689da09854a2648d88a8e2e08b5f9a4123531ad2e2542eac44ca95467726eaf0973b846dbc3ba5e2228c8111151a2d5f5b979ec52896a343bd1a738885894a294f35d3b858a542c4e616296d1c9f2f0b129429516959e9fd3625439852d74eea35f951172255179fd744887925f338c84dd2479a8a04518a3173459fc44a8899cfebab10813d93345a955ef3)))
(br 93
(br 91
(k 8 5 13 0x5251125f650ee2a65ab12261b49b293459784646e579464b56118b96c649b1ccbeca15e0f29bb2cbd633309a4ad364dcfa247213b92f119329629157cf41dd06225521dc83518b1222791165195283091122779e8419dd626fa789b1064dd2d2a4de8911614a8b26e66850deab8a50df57388a528eca5254d9e9de5ed505d4189786f1951f215491915e8b52841a462467a59477a241aa5d449c6672f0893888941c8536bd12f91986415a62a49096599a142b92f99af4ca9d)
(k 8 5 12 0x414a88a8a6d7ad50ad6595e2bc8d3545fc95522744d89b54b55255ed9c828912a5aa929dc4795e15ba4a45622fc214bda8dace625a2b4a522afcaeac49b857a4562172ad136d55fd445e8a51cd5e4e8bf19cf6462742929b2293b516980dd363f116850b152916cb13652822692b1489467714a245aa224ad82852852d265ab13b8a48992a6a2b1429fcc71706f0ad969fd52146d50a36aaa62208951b544665aad3b9471064b89d899629116292c857ac3))
(br 88
(k 8 5 13 0x45c9095e5f15da083291e8357adc27495a882652a48d9751bc8cb8cc1425cafa0a5a0972c8519ad5e65d74a4cb63228c7f282968a335cbc518a49b44f96ea397d9552a512fae891d24a49199796c4be933796b541375d12f2d29216682a90852fc64137490852fc665ef3528972bcbf0a33f97e17a9b37b56463cc799ab4f2bca7a3a25a9f97a4ad32a648e9e12f37a955e2549f698d551aa56f331192669f152c30972a54a44c9fc8c26cbaa96a85fa963226c47b0d1a77a48c322e9ea328f1529f6584e96e0bf91c951a9525e898f39fb546a93e4bd2561a141bd361aa54ccd3e13e9fb55254baf61209f99af44762e49552cb13f6a88ba542a52b2546d26a227ad5091a25ab5109f6a84897d2f191aa58c5bd3c4b93d275532352d265b47)
(k 6 5 10 0xa9152a50254dea9025ddf2f37a953651bcc51a2632c95648852325cbcd4a9f097a94954592f25e1a72f4ad950ab7)))))
(br 105
(br 153
(br 79
(k 8 5 10 0x7fac45fd14538a34992d24d632517e32c5965a933fd62850853c88549844bfc3c86596c94232cb499257fa1562bd13732c2fde615a7151ca52612624d9727538488a965c84194da276f316cfe5852f2a50b2d58a945b94a4750a3fc498a94665a85096d3d190979699506a5588658f38ca95469d2124ec378ee42a4d962f4852fe948935e864dbe77275b85fa5c12eff2f89323a855bc25e61bc7728c4a56e65146ff928831bc4e85898d09b7af4938b789a165e95)
(br 91
(k 6 5 9 0x4847fa4c458831fe1be5e8b5d962a50bf8e8ff54865538549314299562951261bc7f959573cc4292fa7cb47f12f3890a5c8854a9bd1612a6f1fc42bfcee9d)
(k 8 5 12 0x7f12ebf056a5d7a116bb29cbf52cbc2944ea2e5e5f81fa054e5712e29d024593a12f210f3451964baa41e50a4ba2d4a5444bb2d2a6f0a7378bd888a3037b2e5ea764897b2cbd162a906f10a3586f12f294ecbd162fc97a75532d52bcc294254a95ea252e214548f211342a2e5aa508d25325568ad1524488956d5d160e292cbd36bd5d854af4549dc5490a22637a5c9b5e94f15238a6d4b2d4e86b1fc9b12e1129754835a5c4baa65b3f151259e625c0dea990a549f854d4e0f254d9467758bfc29642a68bf938cb28c51a75219f814a4ad5c2951707a79bc4092a7f08549494a555a52afe1607f5897e850a9469625f8b12a642a511a458bf2a642957988b14d5f9071dd63251e6295465fcb42a57a1166711697136a95283caaa8b136a94ac85fe93)))
(br 150
(br 133
(k 7 5 11 0x2745fa145c8b956a34274b1234ca44ca4cbc23482ad1b50aa9106046a2506a9888ad10a93252428933e94944a5dfe24c49aa44497535ab51ebd25e5fa4a828890fe4141448ac456afd0a9f12e24dfe0ca6b4783ea5c49a3c194d623c6f1621bcd66597a0d5214e8f13b89bfc4294552417cc6214df5720b4b5d9490d61f4c68f53cbd164bc7f414252ad3688ca9e9248506b110a24e8f49afd3ea5)
(k 8 5 12 0x2271120ab7092d4e6eff1fe82892d256224c526d68d5fc5c29e3214e9d37a221dc9795cbd5b92f13e5b89f56a9e8a2dc53ab60a45c2ecb72f16227f118b8bb11e27d4e3ea765f1922e106b797849a5e8305b9f65f4958aa54b3d0f61dcde27cbb7f80d68b9795d6e176ff2422348b3f90422d3b4ddfe57568b5cbc97c857a1226511328d3e712762e66e1ec53a6e7f11296468a33f824d5b374b92145d1654bcc3788f27aa33092e1042e92e65ad8a31233d1526d358832a5620ba8b5385ba0c488ad2e6428b5dcbd4b29))
(br 132
(k 6 5 9 0x5691b3711a53cbc979942f441d864dde6932f81b47f95a4d6e4bc9f0b78ea4e9353a54838b741e4e4dd250ad4f8a758892ab52749a559603264f2149a557b29)
(br 147
(k 8 5 12 0x10523ab70935fc5c618b78ea2e14b490a5a49bccb978a2c144746fa6a544fa948e93e29456a4c32a7ec2cb5388ca45211268cc1454a2e24c32a7d96a51261dd6e45d4948854cee429558cf42b4a5af65e27d3b4884fb2c5b8d60d6915e9bc5e9072de42b113ea70e6518a3368bf297215b86f2de0e934a82e5169d0a797c5c1e54e25f2158a7c4853abd2769352ca40c94ec860a11ead11ea90a4a2d76a50812969291428970b14a8aea714a8f65814a5f14b41a2d765a454a04a54bcbc2555a6487b52a3d7a28a256560e69553841a942e60a529768ba79bc3989528b0529f2195a3c25295242b95694abf49853526a517a6592fa48cb1268914949afc3894e2f51279b0d1449892a4d2a24c92ac57a4954a29458c96272110a214ca25449a257a16265658bf11295a4a453f0b)
(k 8 5 12 0x934489da4d0754a540de9354a94548934453e30ca59fa9c54825c9f9ba5ecb568b15e837aa40d67722552b10a956a9c20ea99fa4d2a22c831bc979ac41ac41e67e9301ecd6cb4e94e0f238cfd269752ca4274a49f46706f2c54f57979070fa9d2789f11e9d13ebd0ad33a4e9609506f49a96ae1124ed5dff3b13a296222049f658b112a895ecbd2e224bd1929d09d649945ec9458a5427d9658a9440912a794f95a4d530b12f6189fc152613f49c153a29aff42c9496e2dd072f07d54c957a222ff29f0b1221966f418bd4b841af5160cebd0c73f94cbd4abb)))))
(br 93
(br 151
(k 8 5 12 0x5bccc418b73bac46592d1450a19654a64cb4515e61896c9562ad10a459231322e85d578a33ba0d6ec5122264811534110258c66661bc37d6c2dd47653b84496c8b146489de5ad506ad9c53563259984b98d2308b116653992d22cc7337f812e8512e91a398c15b4542885484114d62150745448d51aa49495226f15a328d58ca058629c5f2672310a489211de5b3e848b5512835baf41bd166289d267653b8a91dc99937548ef251337fa2e5a2b45693a29b255889b22cb17fccc419524dd5a44d157a0cf99c8d5e8d)
(k 7 5 10 0x1131139fc8cff1965f9231622c55acb24291d14ca4dd2324e2de474719e1269d7f8cf2caff458892756f3342d3424d62578b19689948d8a149a3ac523099ac5fe2c646655e9494b52b12396ab44fe471325a1dd8abf0a949a8d1b250bd47927ad84cd12a9948419944b51299af4938fa25b29489dd6224d7e2340faff0e74740a4c1f6522dc93a39dd46d5))
(br 153
(br 73
(k 8 5 13 0x2b42b53aa31122b53a51c4ec74be970973e95756c9489831a256229ab122d5a1f43e91356a2cb74ea1441cd64750725a44d3b474590747491abe4e23a5ba7caf056a763a8b428b1196db0854f89f297292d95724b0790afc4d89bbcc38917575689f578ff0fe9f51a34e62649ba249d089ab8eeb11461c4b13b84945a349f824a8e4a83a7d2ec501bcda9f3f91927d2e8984fa24c51022253e975187f2964ba8ca4a4a9496c2156e58d357ed513e5f85bafd1648ca6c7483975a6ca55e2fc5f94e5195c51a7ca210a569fc91abc928ee2bd211632983db441d3e9d157a38a91488157a0c578e659652bfaa90717c57a2c4d9218395e8302cd950a2169abfa08bf1258eaa483a4a57cde5f92541d3e73648949b648e4eaf0abab64a28c2babce241d12611624acabab66e0969f252af388bd649127313757aa51a95)
(br 91
(k 6 5 10 0xa9a5e27c69bbb1435a741bd2abd06f2458aaf13a58897a55222757a106c557c9c4e8af4a89ba0daaa9058a54c61524fb550620d5e3bc26a547792af333c9692d799aac519e44c6b6aa0c62afd1685)
(br 81
(k 6 5 8 0xc51622a6472d192314e6af162314b10c64e89d0c6c52da365aff0954e89905f25ce28d62b6c6a809a8d38cb452c9796bfd8a25e6dcb53a9f)
(k 8 5 14 0x29c5e9b69f12d1230eef396ac43565a292ff1aacf92aa5363fc428bef353890bcc1bcdb79cb45155a36d8a2a51d92b2d3e7f13a12aff17a4a9bc329aa5fb3d521126590a9d09d428c965ab44fcd6bd4f8358b4cbc9531bfc7f8cf658ff3cd0a811fe5e9e6325969f53a2c10a8b54d9e354b179897cb489af43598a8b0b11029b22e5e1632517e8b54b3c2feaa116d594bce8e2fc65b3c628bd0d55e8d6a79797e314bd5892431896a6cbf67c9646071589dc6aaf43165e3152a5f82b48d9fcb563250950d64a98d7a6784f856d550b212553a8b7f805f5f98d0a4957a1c41c65ec596ac5b6970b167858a14c57982a536cf6483165e588c579cfc6292520e2fe4a9512ec537862cbcb1679de462240d72f2f92507e55652735fa55b6af))))
(br 81
(k 8 5 12 0x1230833b8da3eb54568cb25d2b3d0c96589f9dc9f29caf22632e6e02fb24e7072ca548af46c967e29e4e934a82dcfd2717e28e8ba5a7e20cda46cb5ab2925649e3a978af1132d9489f49c9394b49d6e4fcb412b3f2da4e8e0f62b67b3084bd62db39d5c2de52a3a265ac578af4dca65f4b0913b92f51e322746dca54748e5b2741827d222647b2ea5a77048c9d3ecb09f568891c4db2ea4d2e0fe4ac4fd2e8eff095d1ce2db1fead8ff48e8e5b2bc388ff6d8510e2494f89524e9f1b89fa269f4ba4d1ac5)
(br 87
(k 7 5 11 0x4bde6a712b79893b6c95bcd260f32ed556e24d4e9509312691cfe4a49c2834b41adc9fc8c49e46a708d9b92348507939259fa4d2b2925e9e892cbc9348e7ecf1e62a60d72f49e52835b92b26e56c9b1d26e243070e6f39fa4f294985f9254a93f93ca646c5)
(k 8 5 13 0x4a832d935394a9c4bd3ec50c92a463a9b3c7985f9ccd51e62fe0e9594a4ca98db48861af46598b2118a29d965357a9194865c754727a8f1214f89f13f5313ec35e8953144fab59654c6a8ad62a7d27299b89551c5e88f1269f9ba8f298983159e79ca467a52811e631431b3cf34589149458a522c64abd1632d61d1c458c519e8b3992979bfc174e65f877588957991324ab161921196c594c8c918cf908b120ead92845b3d0a10a892fdaa13f210b183ca52362a4e7e971aa5ba3a1b7574b8db12f92b0c47a4c275266dd5ce63021b51a16ec35385e9cca797a567a1b6a3a7b130db09db5d1d271d14e55cb7a3c8d8a44c51d16d529a2dcc9b29226aaf46d8a9618db4f83fb0d5a1b68b4a89f62b2c3f839a253f908bd4fe0e36c9fc1d8a14e5fa542c6d62257a916aa4e5327)))))))))
(br 121
(br 105
(br 83
(k 8 5 12 0x9f1124f84fcb48b351034092913f2d979292528b1169f9096265162850c997822d0f2f6588b1ac4fd144088b35cf63e31c2573d9a92948a1e060c332ca45b92927d0e31e2b3d25253cc78aa8c4f8c9269358ca532f96854c7c23eb70c99785b9ad5333aa9940fa87658409f4a98fc56429d103858419c4654f84fc54f245481d3c1be071f0cb20e322c915106593ca7e7a2444ee668fa531503f906658c87f94cb491a769481f67b2da4b1d6208381a7c9ea928a90b2be8b4b89f99c7e4211690c5447e4207d45cb69212e6f18e6b10e35a2e66cb23210263c662a8597a942dc9a117418a89d9bc2062a63a429f49884a7c244634fc5ca4a528a921ab8328974d9be661419098e7645cbd9648490d2448d3e06099cf51315103648794cc9b22499cacce2dd522a4731026749c863e95)
(br 138
(br 74
(br 160
(k 7 5 13 0xa92e441ab67709d9bd523fe43031354faf41dd5213e892e45ccf441c9e32c3ed6e7f212d9350fa28a1c3b90ea927d8e51a744ccc640cb70ee618593eced5220d3327e908cb999de52b11362fe7e42d062dc4f90731c24c95e8b1659fc4a47d13a3ea8c51ae4bd998999443b9867e5b85fbfc4d863a0e9e6f1467d9d885a75169313e20d3f27e7624c6191a3249390aa516242a9192485529d13a49ae56f1f)
(k 8 5 11 0x8b27a42d063fe6625e8314f3f926c9b8cec61cd445885a2e9e22e7e2344196ec95e846bfc7f9bc31e1614ac93f89fcad268b0c737b0e775f1fe9789b172891270b27a9f126549f4aa9922f51224e168b99851952c90a98f8bd97d55872108ba786f22e9627ec3818378b14fccc4ae968b658cb0bf53d1b2329e97d54a7a5e6f196126ff4beaa8b0eec39dca495929638cb99827d7a8d4489f18ccb3f85f2467b2669f32445e56206664aca945a352709))
(br 82
(k 8 5 12 0x8308d49ae49d84dcbe0e28d071913b499965551f4089b0798fb2d3e53c205368c9733b9888714b5ca4c25e87638794fb2e5227c909c459d3625cc75ca7453d7263838b1d1a2fd3e933789b28cb91264089310e6763c64fb3313525b3125ac94a50627c99ca41c53e9d10652ce23ea4d9628c1ec8d63a4d731712f9987d24d9625c6f27c2f9f44f91a3e9fd0610347e327d1066f1ac8b8f213a6f8586b46a4d728b)
(k 8 5 12 0x4849b242428de8344aa4448831fc2d9173890645cbe893ca7c418cb4f8424facb1c53642417c7f41a127d49ac4206491361f59631c8741cbc27c83a09413e89b27ccb215489b20c3fd367d18631cfa1267730c7d1bc6427c3fcc2779989f29e7713e63c5ce3295893d48499877909521dc459c6327d5b88b09322ce250453d27193ecec3e8714f94127c7d3b897a97331f43b92f94d6c8b2d518b724224d8e2351611f5bc84ee6b2329094f4860645c959f4771264bd217fa2d96870ee45845adc3b916939da8d729d)))
(br 78
(k 8 5 12 0x8914ab914b0b14f5061650448cfc245164fd874b94a54a0a322dd86b11221554ad76524fcabc7d7253c3ed76333d14a25e970954094a9f858588c941d04369624ab0e3f1b16e45d4a294a7885a0cbca08b78cac63e13f1714bb5a142327d1194fa0e2ea58593d55c588ee459fc4494b51cd420e2e32d2f38a96532d25e326162a4b952821d522a471498c92a4fa41c2260654d54979578fca4de95a08325531f13e5e8b1c0c5baa63e9561c845eaba2bab126a4d6332f428c327a59ede51186528ee7d4b84fac441cbd5224c2e5275507d4a8930c9659f54a9723e2c52e116c9b187d06b16dfe8b20e25cee6f4a8650978f9f45c9bd4aa9908adca4cb26a2c652163294b84d19645ca6962dc94cbc7f96e94ac55265232136962251997a144ba525489f13e37aa506184b719663ca4e20cb45b2421e42a93ea965b33)
(br 88
(k 8 5 11 0x26c978ccb42a5361fc99c252f45091b59338489f23248e1297aaab42125f448cb4f83c9f52646431c2499a7c4492d4650930a4d5a852328f89dc643fca4a99691f2325498f030b78c9532d0858c82fcb7a4cb42590f2154cccfa1f46112b5bc645699330ca485a52a90b79532da4c6e2ea52666185b93f99d768242c8bb0d1247c0eebf9988fade8b1b1872154921949230cb9bbfc5e9297f8614997c555291dade1295)
(k 8 5 10 0x8511a9717e9f13e0f31b97a42bd29e3385bda46496f418d854cecb74cc54a2cc390a543c89721425d9294a555a25c8bd2c3e8613cafc4f92e21e9645d7f2d12f2152890a7cad13e2fd5a850bf4b84b8974690e6f548814fa55130b15242484d155a1e48fafd0a1c5030b9459ec378da484a338a7c4b89f818975fa431f11f4b887a587d0c3175f88fa2e064ce430b5289f31c859f48b08d309465b82b4ff4f296ff45c24859031ccb3a3f3b378a93fd0b1531f45c852a93)))))
(br 95
(br 138
(br 74
(k 8 5 11 0xa33f9f41bd07330ff588419fd6e4c41f5525cd06768502cdb71b13e3ea5e820fb1b5bc7c39848b6cee4a4b92f92307744a343ba043190220451a251a5f84817e122aa9d97652b10a394a944ec8fb6c85a46a9a089b42d179483f9026d97e128d3083fa949d8736393b31d8a46cdb236a9106076b336e833b3fa34deaf1364a58e4ec4a6767b5188d129639295055e11aaf4dcecde07fa595542e67291722bd374114a2355e5197cc293)
(k 8 5 14 0x13509328e8f2b13e27d47330771f6522129726e4648c4d9225d2147d1468d3f82158eaf1299d897599f52625cb10eea30de12e932972d84db5128309351851cb44ac5f51a4e131306b518af102a349ae49484b53f4b84822ec749ac48488563a7c3789da4d8e2166f45d02af0c2a341863a7c49a8e26c5151638a3418931bc439460ee7f499f4aaa5b290c5578fe3ea0c46946b99994b28c94846d1a65549fc51ae62ea5))
(br 132
(k 8 5 12 0xfa7308d44984b71121379f95f2b2fb5448c7b4b9334289314149d9c2252e1272b638aea649709389cacef4709f24cc3336a86dd1c6dccc91a3648d336dabc36e8e5566636c6dccd0a25694929308a6d54c6db578db2b430abd265f1b61de36b74aac46d9491defa568735b8569414f9cc568995b856d1c5b8db2dd3e3739a16360e6870e72d24d8e2dc266335d16e4687f25747ae933a5cb427e6e935191b07b5891a959dc11b1b2fa555ec5)
(br 141
(k 8 5 11 0x2829dcd48506dd16822a56e9504ca5d66d516626c832cdaa45c8ba6c32a0d4a2bc4cd062162e133119b97c5782b8b337d95524dd4b3b4a88515e2bc7b2f941266420bf110f64ce7679a2a54254c725d66d544c2c25db625ca4c5e8a36d310b254d04a085bd067f2108d44848e76a9308771fc3f9663dcfd33454a84b8894a897598399f5361ac9b2264d92c4dcfd334715e5265a0ee7d256ba1ac9b13620d324ba389526e67236a82fa5c4b5198fa6c3c952639f4488969947d26d531752ac415e4aa6c2575d46a8c7e26c2f936a5438832baa308da088d8c9cd3e27d4b25a27ca30a69b3494111a69308afa584fa0c9b1062bcd25342d262e36c770db8c8eea510aa7906b70ba1fcd21dd0e1fcdb294f6c713e1ec419113da7cd250452a7e1ee461ac9e453ba8d32c5)
(k 6 5 10 0x3e92a931553e92ab10a3994429267d5893d0f649c2c5992624e526f041a65621feb124e767d4ad0449a162c41cd570d73b28cfa4aa4daa2c485835934b942a4d4b33))))
(br 100
(br 138
(br 74
(k 8 5 11 0x24233837a2d1f8bacc19e06a30ee1412e98e7737881a6c0d6bd9e8488892ed04ee8b5b81ad333387b4583d97d870351a745b8b747e2e22eb31964d867136a9a0cec2ce7ab73793d2672114a469dc1756e2356629536bd166cb4589987790c7c23552cb619fc23446967031522961611b07a0b1e76274b321642cce7f27a1649eacebe1649eace9e6f0f22c82cd06431f45a4c24c4b9173f92d1214f91912ff24d4607b44b1c3f90b45ccc37a4c22e5ecb11622c9790c7e7aa7)
(k 8 5 12 0xa750489a62930834988c9ec35a4c0d63797a6d4e8113611726db6af498a2cc54e710e61fc975991b4cc53e5e499c44ee5a49849934129e41e65a49cccde0f2aacf5318bd6d5e0f64861644e5e810f6c707f4087b639344d8c74c44d8b333c84ba35059dfe5e89a424553a2465865a2d214d96e1fc8f99681a2c4be7a81b1d4e17c2f517130c389a2e45c61b1c506268b96a8c28e068b87b6387f20c7b0c74193d7a3fc7f25c4b8c2bd45a9d129d1b61dd961b67115ecb9487f1c4cb07f4d95e833790b1fc31ca346d5446883afcc62e1198f877379969b09eabd067f16516262710932bcf6c719645d5e2bd212ca2d4ea5))
(br 129
(k 8 5 13 0x4855aa7133949b62245eea62dcef1f0de3bece54d4e1dd6e1bcff3bc778b737e4d173390a7423e7b49851d5ea35397a4dd3f0b777ccc26e1b5125f9fa8c8fb6d3b35037c2d3623edb1478590b99c84fa28cdb1358f9ec2742bd073390c2d2625279088bbe162bc1066f77c2e672153a9411755908c7253758582dd37211170b3388b12153cdf0b044d06431f498c728c5197c4dadc4d9464edb69fd04a086d958a35067e8b05f5195377b0c3b8b73e8770ae874583ed4c43a42c37785bca422642152ff3bd04a7afec337ccc29f31b58ad4de530b14194833adc5b8ce89aac7d3a0d628219d6f214d895d2d16ff04d8d642ef14177c2c4dc639ee220f341256a59ed4611248d3622cae9131ddf2911695c7d4e95)
(k 8 5 11 0xa2d2d12a70aaaf4a932a7424e1622c49c2e6607b9e83dcf4fa9753a94458930939daa53a4ec8b1de89cf4399524cd7a49cad4e4f5330f6bd27a4588b3fa4e16950b706fa794b9fa2d2a13f65cd41ed16594519ed26950b706b65ab66a2429b061aa516cb329652f45e9268b152b74accd3a32c0fe9d6583e9ad7b3311622d3a48425281a5a2d5e31d4b4cd7a650de256c708b25cc7335e899a2d969553c245e8bd4b8b309b5499490ab43e87d4b8afa583ed1c3bd2f3390a94a594f26c9a5744da95179ea54569174aa261614b2d0954b92f0fea54d8779cd6ebd17a4a85ea6d4b0b14a12b1316e618a525517215485292b3312ac34bc7d3b1b)))
(br 75
(br 150
(br 78
(k 8 5 14 0x51ca3c55212122b49b999338abfc486071f16214f2f2c6322c49f2d7451965f16bbfa2e1221238ac491c8484933486ab2f639212b72f0b1618ad2c6671926636372423be2a4ed034c8cbb48711652ca8590ccc31c9eccd171584cfc27d4b99890cce06212ad9a8418e2b104dcceaa2cc14f33aaa2e8f2f8aca428261d46360a5a2497a0d8f159489aca431d171584c4c20d62554aaccc8b8485891709213350e259c5652db21642d4e4bc45a5e9b1063ba649bac329020e5f1540eab199981be5e4fccc3b8de53ca4e24848da645389b999532907b02d8ee43c56672faac64faa5)
(br 82
(k 7 5 10 0x2070b0fa3fc3fcfb6d45d74485361463bd3641c646dca62a42c7110b3e8ff11a9f0d70b56c0c52e5240cdb47e3315498652331b1036da6d63330fa42e6625f4b163338c95518e2173d18f2f45d7d298a8a3a3e3dcf47790b99a23212c606a7)
(k 8 5 12 0x10b04d9fd22452141de1154f190b38988b22c262a27c4d916a72165889322d4ec742a241226da27098a9135489991963a1427b138493d8cc554e7d1419087944e360c63cc6c5784be66b5c6e8a898593d12faaccc9e87b1ff5590c0c89c254e47ca73fc8190361c6429d1244c42b6cbf09589944f94e428556424f612a71b653a521c55517e12b132ab42356620cb3858791091dd325f23248c63c653246612835891910b152322f917095388ca42af18e24d0aa7049a0d0ab13890326e4dc248a90909f032ea8c49966455462c4a70b3359bc5056653c8cca1169dc0c598a3778b38fc6cbb3d2c28c877ca4619618ccec54a2e068d828d663fd3e2ccbd359248b84d2c28f338c9470b131d24c323e52537418d92329c5f28e29cba8b84cbd12d5)))
(br 140
(br 138
(k 8 5 12 0x43a1221d8eb31021df032ea8c90a3e20d467f13142841a1497d3612b115e1f490c7d7241a1228c7d1627113e16d5e831165193eb999a4c116891fe8f9f5262c435ae50aa708310a934f96225e812154e3546da664ce12ef0e6a586390859c7c59b567aa744881212ef13320e7aa73eaf42c4b91f42c6d6931e8450673bcbca72c6521df232972f18e31e5e31d633b0c35389f1168d13e1f4854585146a1d724ec9b1264f9c56333aaa744f52f3e9261c48fa4c1feaa47c5ecf5de22d969b13e83033cbc93aaae44da1631cdb1dcfe1fd1f499f6661ff3b1de4eccb57c8c2e642588b11bddf332664ec8b9ec7c5e90652ccb22d5e52eba32c9b17a2bc968b99cbd4ea5)
(k 8 5 14 0x79294db0a5a29873b0d529665a9e473d14e4bdaa29cd53c849a644f4fb5d52c2c0e29d659aa32e6f3327614f21579472941ec4ecf66f77a9e7a22c6d95f47282931264e8831df3d2c54aa7948a55045295f47141778c324d3f378589314aa709345a1cb1186294cb9bc863e2429d11b3b038a7d265e93b35087498932aa6d863d5642895e93a0ef9ddd562851de5564247d4e575625744da169d3e885abc4a66e9f47d26a513e5195f47d2609ec8ccb7558b56670310a4989b6a92f9e8aab2c5e8db4289b6aac4778b1126cb1ba76670911a6aa5e9087d354f21e452c846a8bd52cf43e9aa89859092949ba4610b3384b55622f4b117a06b99cd65f812953b1b))
(br 132
(k 7 5 10 0xad27f1522a1dc7158b54498a08ffadc557a454a083d8c74132ac5aa27ed511a58a8a13657ac5ab3315e2bdab29c99240d5a0830a6cb131ccc12abda6865aa6831597899a744d93e7e2a43568e0e29b99ac4506663568ea724d5f67)
(k 8 5 12 0xd51aab112f6d81f67a9d65ccc474d523a6a9bc6abbe7aa7266296a507157b551f498ff4fc4d9de4f67e2a4b952ccc9994a994e826e92a92149eb54106358f6656aa656217a5899437a3f3d0fa5489394a3ead23ecb27a3fe42529629b13a484ad5292a0a54c9bd379ea3e7b53c0c12a52aa5362a4d50579337793d90995aa9958c6c2771f4692619db6274931de94b6cfa1b677a34931aaa32069d837a76cea90a324c9d9eae40ee9b548cb5c813a694daa44fe7ab93ec840ff469ad462968d2c46d89d65d9ec223457ac416290a55ff3b1de2c55f674dca6661642c465ca496651468909d23e90a95733d03d5e921206a354899c0cff94a6d4f15))))
(br 70
(br 145
(br 138
(k 8 5 12 0x27b3f0fa7f87d0fa4487738bfd624cc54d052ac722e5492a2be6f13a4f2129181845ea29d22e107419da558eb3016ddf335889136ca79ff3b8c87fac612212911ce369b112206520ff293e88906b7f844d2ddf290e220c418e34724c242961f6768926e52849a65a1c487282ff1fe449f462891255ff09818892544a99c4a9fd26a307faba8a2ae9547e764ec93114a90499c4c620d031912a41895388ef2d9962ce934dca4b38659733d14f94a54db9d9be662a499ae4a5ca4606c6244a394d9c22636252a3418c5658c75cd462e18a58a0c4498a52c4a94728d134d19d9e12af)
(k 8 5 12 0x113510af49b543fd1f499627d0951b6c506da74cea518ab14d8358874dbfc589f54612a891aac51065eabe22465b14de7157ccc5995e2bc4d95f3b58851d553a0aea362a642954614aaf0fe2a55e2bd333b15214b499f88922e8357d45624b4a5c5c224d281a648b89997a6c8ca5a10644d24b98babd8b1b1559f9553f8955795514640d36ff28a4aabc2c6aab3a766626caf15e9508951b565207fac6069b07f6d9264ce06a3020e5a9b03d9b4e293588711294b4e241b1d464aabd8b09))
(br 138
(k 8 5 12 0xa7c7c4fd2c5c9128714f8f89fa58b92250e4ed625b13d8f8c59586d9c459a0e769108b41840a0d662c458a453620c3ca042e58a48a948f8c548b6d3f1b23e0d6b96192f3bc9d8b621d16a54d8790f29318a6a8c51e5021e526b92769e8871e51620cfea51164bd4adb4fccc45894ace5a06ba5a2dfe52cef18acb1334e85135ae54a2e4a5bfca5065a2d4a871161728b52b6d3e1729d1728b0b9a7a7c7fac43f87f528a54fb6d26c71264d8b1419b60d517e8e7936c448891fc931971f3c9b7333789b24cdb26618a912fcbe1229429b2f8f9e449b6d16af0fe0926aa2d2627cd544824cfaa5388a3a2450444d2e670314d8dabdde294c5212890a7ccdde4cd3f030e22068e27c8b3fabd06a3)
(k 8 5 13 0xd51aa0faa5ae88314a7d0af52ab696136d544c2ca58e62e50a52a74419b636c30e972da28ad2961e6ba7d52ac40bea311f88a829f9b857b1c40a7d0627ca34c92f0536d96c97d2c23e5b4f95eb9136124c75c95e4bd468345b14518bd2bc5995f4b15e855892f14753cb733126a394728f1b998db97a0c498935198f3762c2426c9f28daa13345b6c5791f13331d3e6b9e93751b543b90b5751652c1255a9199a952631c45972a5026e668b2e54a8728d3a15b3315e2b6eb3b25a2bc26f2657d7666a558895abc6da7c4889b2bcf26d9bc4fa644f89b5895f0926613e65488a5abc57ae4f214a9b1269f6da2c9d8574cc57d1d0627c7fa65099ba8d8b03)))
(br 138
(br 81
(k 6 5 9 0x12d1f42eac440a7c1853e551622bc63ac44ea7e9e4ec53abe5ec5029cf643975124094f3eb54408c5354ba36c58c0cfaa5)
(k 8 5 12 0x1032c458a141f5629b15e27d6b42a9c26c9f818855787d14e3eced8e9316221c58abd261171f25eaf122b120657b2d362448b0af1552281538b72bc49954135161348799a041cd62854fb1442cfe588639f484abd2622490abc46d863eac5360b13ba146a86a9dd0a894f8890fa0ba8942ac418e5d4488b3e8ab3d53af44d66631d265e8c71353e10227d7b3313e27a6f5eb1c5e9765e29723283034ce4227c24ccb94b1ca74389f46c5e93e24c9dc8d8f5520663ca5629d09b8595e0c64fcf4fe1fc4ee0613cff3d2dcfa18c3ca7c9090b4890b3389f5cc0c276919eabd4e1df3d0fea70fe90a7aaf0fe1fd5e2bd4ed50269250214e653c8795ca7c999224cc5ca7d3a17a5ca7c4ce7aaf53cbd16a5))
(br 129
(k 8 5 12 0x13d12d9e91f90a9c6dcd48483c87932c854e2ab2142c90a9d1227c53d1d62850a74f899a7c9087b07d9eb1d4e27b354fd54ca14127e675542a744d93e518b30f29f1023cabd262bc3bd464f8cc5193e3e83b9e4b327d333b58b5410b48a9cde574a710249849cf4b1a7c2d5e4cc45d3c8dac44cb6e3e29696cec58c2c519633306d4493a13aa794cdca793358c7d3ec51624e9464c52d04f95e2ecf6175d0a34853e9d4594f1469d29f1f0934dc2d322bcd527c5790b1ae7a26546c51361468b4fa741955d77ac66642c6b2bab109d9989bd745793f339e9245a67a58a444ef2628f314ec27cca4ea633dbcc854ea5)
(k 8 5 12 0x52eaa52dab230a727453b56473d29624d552829d429311de42cedab3315e4294b6a8539cc63a767a4846b10ab10814587f1028ba589b58b545e9962c431d635532853a2d0a9d9994b4bd4715e589813989909d26a7e9626eb142ccd8b090f26a885132d516551eba27e9627e7aa518626daa898584fa1428cbb95791a644ccb4f213f330b34ccb6d6d514642a95622c443a8c5790a2bd029f0895789b27d0b0915e16e9b4083196c851aa814f90b0bb5d52a2c8f8c727d0a4b50e10a9f85a658a0eea31464d17a13599a7d462156213eb109f62a8c9b6b09948a953b1b))))))))
(br 119
(br 135
(br 97
(br 70
(k 7 5 10 0x28c898db28e474d22e37aecba8de21454d14a3918a992837a6d96b10d6224a62834b40cf60f6b14d844b6e0a10b4d173491362c5528c8369ec54b2ec3459dc7c48d524d93a20648dd43f86b26ccb99df447e4a44c8d6244c44d7b255dca4998116a935c0e9644c99c0d02197338b84da97332aa9684ad85967f152998b96dd064715)
(k 8 5 13 0x355131f0b1054c8d626dd4d360cf5314558aa40f4a90338f5128558a26a7a6844aa42f6262dd234cc43af69646482a2533243299da9daa32c8f8b754a24425364a63e4244d9f45baa69a0c29b65ac52a2a4177358f84aa065244e66266bd136215b67f0814d4a78fa52bba99190999a923a48a2aa48946676850bb36e9e8caf454a32cb93d353a8315a4cd292532507b8fa554e4a4b5c9ca9137a58549fea644c659528b938a5adc81a9c1be4e652966d92748606205969594835c4c818cb93994439035b9969599d353ac9))
(br 109
(br 93
(k 7 5 11 0x23d32283130913f9173352899295467905e84cd467713bb8ad37a5c518329857a31445e5a22e3f4922b190269ee3e990fa22cef29529091354c92984a2e7b0ee42484ca4cab14ea0c12d89c7e8217a2f6ce1136517b6ba2cce2e2831f09d22f458dcce768d)
(k 8 5 14 0xee8ca942557a5291746abc1ed5e08333a5422d06850f246abd36266af8aa244a50611e772352e2355a1dc20cd21ad0a995bb144a50648c46ccd2e4cc3ea2e8322e25e66c923e276c999ab5365ba74186524a632252454ef61918a512a8a884a548fa650a424b6835b8a51153d884cccc68d578236461a461196309fc1e92530932426e64964632c613fc7d074b1338cc553656c52ccc4246f9486f99a6d2eb10448f3178d941a98b13145888b629e48dad8af27425c8d27845ede6125e82c50a52355e45d2591c54fe2948a996c509129596b1099968c543a5c26d0e2751b8ba3666a3))
(br 91
(k 8 5 12 0x692e42c31f2e6820ce5492c9d95257a69aa89113348a56ab144cd929d083a995320aa9a2422a674aac68254c256a6892749494a3cac666253532a654d121e49558d06ae9b25a316361aab1116c529e060d554cb46a96235445b144dac6662554f033ca8c4495328c519ec174ee4a6a6571172a4ee214fab114e20889112949c6a6bd1121dd532bb150645ca99b44ce32b145422d5e116573bca42a683998a90a7496a72989af499a2626423e97170913894f29a9b14f2bb)
(k 7 5 13 0x4cd1a4551e47ca73d89d15a494fa4cac44d8a591a9711aad62961152949944ccb60c63c99d1a9b589bd962064e9f46aa9c2e54129e0715062c6e5a1155893b3313aa781a1d47231524b54b6290528c829bc456469d2360993dabc829154688291b61478a52c28d57d6e4616e6629546b16585883b9e47b51c6c5885289b09db0a0cdeb18dccd7717))))
(br 100
(br 129
(k 8 5 11 0x2f44589b16e9916e8b33a544ac1422c45dd42226f22d66674ac2c44e6a2429b07ba5a2c22d3389cd457c155a2a72912990c440fb0baed5c57a2d4a2dd2753c3d87b2dcce890b6398ad42e22c3094dd6224444a4b6792428f8a595e52675ba6c438ae44652444b68b4aa9c2550556905079a0c854a294954153e2521b60aa525236844d3e429545b3c4854a82921414920c2a72ae469be760ce99a544ee66775b882b3c84c844a90f3320a10f33b3a6c82935264be9f65821e66ad242255219486b06f9da544686b89996674d6184ce52586261fe3fd3f3390830e67139a994a594b9d90b13f4d999211dcfaa519e4ee42a58c316c3ba4521aa94b16f099aa54296420a5989319fb3d0babc15169d)
(k 8 5 13 0x30c3d8ce44616b311330e762cd23858619ee3ea712354a949991f2a49389554cbd869d07f4d91f56863cbd2d4e89721c2552f4d517b389f0c221ccac322e4aaa5169d6589d6d93d12ebd30ccf0c74aa5a6da76270909d9275ecd4955984aa2c7d6d8db1b717494ad13e2821bc9e7d9097a2bdb6a50a22646f548495674f111aea6c9a10415d36a545ca7a3e65873222b332cdea99ea545e9174aa261624a3498424a7d9683e984d29726c909213993e1cc184e73f4bb2c2469b8884b9bc0de9bb29332473b22e7aa965a544d92113d37ccc37a2d96a5678bd1335ea945ea5447852a6c52c849567845a950e2543f90e4aa0d3ecb06932ca54b88b1964b666ad4fb6d3b1b))
(br 130
(br 129
(br 97
(k 6 5 9 0x21623ccfafab49393d63a742ec631b4b32429d33836acdaa892c69394b98927464de42c5a5333d21696cc6461be228d)
(k 8 5 13 0x4ac7c33eae0bb33cdebb1912104aa6d075733896c7daa890895c9472e65a1bc5ccec4f6d61be8ecf93855d733b10e2952e25c2952f6b93b3c4ee430ba78a52349f890a963ecf16e42d5a6aa26828b23249c255ab23a889b136579466ba388b116d513e2dd16571961dc3b91a1dc97a8bfc9091196a7d466b6289add45b8cb2de7b510d548513418f86f4dc22337909378f99c88cb46284d99d2d3793d1469ed34c541add7648d2d27a968b3b5b54aea4653ed211a4a93ab326d8e53d6990d345063e2e6435785a64a396b4666a42e4633c47c9e421ec4ca5413a7b9ea6d8e26462a0c18d32264a0add2a7951826a7b5193f2703db14cf4bcfc18f3d27b5b3d9372304cb164227a7b63cee2216e7b42c458cf1e67ab923e5b93b088a6e76b733a642ed0b4c9311368ccec46616915289f19e8913b8593f194ea0eaea7))
(k 5 5 6 0x13ab330c6598b2316630ca52ba9d8c89714e4bda5370b))
(br 75
(br 145
(br 141
(k 8 5 12 0x14a9b0359e5aab30f2cb0f217a9b52a1c2f5526aa242f5661193ca35966d8cb152bd4386d9f45e85eccd666d9bd13151198a8cb4c8194329f54acb13b599bc52b6e669d24a2f4998ee599bd522cc4c9ec818ee1e4a4af5666f6aac4506922a32d4385694b2d92810ecb5286b295472d4cb1488a6e978294f229553410a554a7f214bd9653c65c54628d29922a53d3222643514954650437a4b490790ee51a654a53d5b2d15a10a6b529f5b6cf)
(k 8 5 13 0x87222a528c6aa5eb303e86552a1d3a4bd332229962b2c5389513a88a94d53789d1219e841c8622a73d86aac4af478539339d9bc4ea6a0999e5626f6adac5e93b48562224953c90b2c50e6759921216b38a54ca1c29532c513d9989950642cf658d507b4cb14266822cf4165b3c5892a2c47b62a9d470325e16259cce5065f33b99334a65a1ed5e2448f81894af494c948706f6a84ccded5818a8a321234fa59f57b6b03ca3eb1162bd37844af50e674bd661aa4a51a5b1dc448c5538679f5ab0351897d2c5188caf65f3315f256d851b3c629bc3789b13b21586cf3327e52eee2349991acf54c959715))
(br 140
(br 109
(k 6 5 9 0x28abb2c44ce6acf0b3998b33eaf49796232d9e1625e99683858770c63b916ad17a429f666a525e5892f2c66709121458cb1368b0ee7d998599f49392f8dc244d8674491b3eccd7b15)
(k 8 5 12 0x162771356788aa965e9db2c99a3e8884e8bd58ace76454355671f13a5889d29451962d54fccc2c448d4d0651aee5e15acb090cec52cbd97332a6a367c6c28c90a673b4f8a752c5353f5dc542ecbe2834b45c7dfe3552746c4d6664853a52aec1bd21528ad0de90a9492cb09f528a56a90932ebe90a2c9996222c52b56433b67c0c215aa32d4a2752d1215166644506851622bd66d509d2c4658fb534185a65e9b27a4becacb2be6612212d4d966633319627d163ea0ec6a58d84ec844388f4edd4968afae88721457a2e9619d622831b10b4d909314b40c68b5c845c6d5e65c86c6a50b28cf9dc869e16252d5d6b99b5606067a950608541a953610ebd599f4a713e2955e2165e8b165ab97a1ab0332c3eaf6d62e49b0b28b25ebd236af13d4bcdecb52cce2b0b))
(br 109
(k 7 5 12 0x5055110a45b141f43e86f56af48f5d8850871dcfaa56788510a8b6293534d241f4655d87728d9e2cc59ccc52a9e329f53a1dcbb0eea362a6444e823145b6ae97a94a5a76671514b5d8bb146c508b97a76661772f15b5d8cf9a8c50fe9d94d4e4e4cc9f25e4eace2709)
(k 8 5 13 0x89c0c99c6e6a49622294c51119093b039da7c8191340d4a40d1b267139a851cfc9fd3ca7c6e2218952c85130a5354c4d3c4cc6e43039db3c51a4252c94813ea53569f3b90c460628c94c0c14ab90bd5dca6af1589bfc10a8d12531af44594a5ec55fe11552ccd9633c5dccc4d56614acf26a4a54a7b5dc562631462ab45d84ed9cbba4ccc678cf146c5a7c4433cee44d1620ca3a784193ecb14689aec51b3e820fabd176ad13a519dc9b0c626c8b3bb3e66a58dcbc46d0e2148d0b94595759d7daa1973340d8a10e9b25e584b9a5c55037f853b55258884eb2ca0841d06662972f2973344e525cc5410e7d2924fa2c65a65065946f2a437a7c5953743af4af2ca596af2110620d7632c3797aa916d30d25372f99c6c3c8914ca822533b88c0d4b0b))))
(br 70
(br 145
(k 8 5 12 0x99ac44ca4a04cac4c70b6384ce2eb122ec557b2c2a54b496161533329254a672558acc529622744eb1c6aabe1667a6c3559e5754b2ba21e5a99628b10f63586b22496c5eb699b16ce92a8c628cb23d86316764ec59936d514a94a669d15ec5a593b1664db5404f4aa1d86cf23252a7457b167a09512aa999861dac0cacb4c89561b1c4d95e2bd964c48533cce9b75588b11aa58b3c4cb15470315e2bece11f3f9dc5e95eb3a242c7790654ad859755548af2076b18e57d9d7226c4dabca5925598cb578b132c45d62af4dccc224f653c9528f130c281ac5861f596274954db1c13a716583f9ed1231c8f1132d2bd3607b448c3585370312738b2c92136cb92a8e5215e9b162c7186a31b64e8a54d8891129b32d46490678cf269f54626d7a57d9e3315)
(k 8 5 12 0x9d2644589dcce5b4507d12f5d93a8b4187d33d461f44595ead172851361bd6222db636d459d83c9be5ebb99a9426e1628d9ed50b1116bb97a36137456dc24518bb28e5e33c65b0c27d7a658bb13d2953a8b8fcbe66122bb1b6b317636d7b670915d8914ea2e3627cbb09d5ca14408fabd1865155725f4799b2c528a54f4db45abe171513a31c9b8a89b2669f6a8afa2c13d226f31c4598eb95281f54a355130b06f52b3cf21366389b6a8c752c2d1143863d344cd4a5ca1c1373b6aa26961768aa94479066193330c67672ae99ced621622c66eff106cf35467881618cf1168490458a13377fc554703))
(br 82
(k 8 5 12 0x5e90a9b0853eac428d229d23e2f4a0c7cfa28c90947651161f54622c3ea8c9b3d0fab15b8a9d044c92f0ae7745cf5b62ae99cbc3c8853f95c6587d589be16bb17a07967a2d962368b6d842a2c1f5b61169197c6c8d8719783ecbc65ac59f330fa6588b5799f0b5d87d51c5422d7653885d5e661767b368bb44437c2c859155d9652227c998fa8708baba9e9633ca746c274b2d5d4e5d94104f9b5175767cec458a79057623d4e4e94f14f9ea763609b3d0bb4c93b45b3c4f5229d2c69d88b2e90aa7abc2e42354428bb4ccb27d29c27d0bab891d045f683579085bd5c7748c543394e12336964fb5d588a0b3c26a2c5b8b167899ac4cf1f9f54703)
(k 8 5 12 0x81a244cd13094b43985da06134513e539546d82ee132f36d1226627cbf0958a141fc24512b74d858a14894f85ba154f1512f618aaa7b4d918162c337cbc52d7735848a3b2d35162658c717b2761cbc65acf23147ab88545837ac5770b8a82f5318aa761bcbb13e8b85dac1f62b2308acbd4628ed628d1e2f577358d9334ec484f7232626785d97b6722e160b151d9e47151764f93b58a142653358851a7d173581a74214b19194b17a2f56631d3651c8c2248b538a722d5f0b8a88aac45895e37932b311558a8e3622c991169f116a308b51b3c4c9212a733123998790ce9990ced360873eccd4f51ac606d5)))))))
(br 105
(br 153
(br 93
(k 8 5 11 0x10ab90c21857245cfabf24c21cc21acfa9b0873e8b92d3110c6975f8bf14d570c32f4da044992109b2fa7885c852f5c837896c46424d4da2c46844d0b96ae48d2c50a24b2117e496435749ab4112b7908b78988b07d54ac45988545c4c2a69b2e54b21ab8b30970b19d9bd661bd171f06f548892270f458569128ba0a165e9d061968613c96203599e9e8b5485312d94846cbcb1849944be9e9d59838a2c84a52459ac52c845488d4be53132ae214929bd2e27f5749ac55a12938ac44a4a958892ac643570459bc9a0c23e9166f29e87928338a5b4ca4e32f4d84588babd2caba2b2108bab96f1308b5b86506b969142daccde06b45aa49731cbd12bd)
(br 78
(k 8 5 12 0xa512f1321ca087d89dac54a9e2cc42a9e8b11510b41899dcfab70a09f422cee938aa8c0adb2a2eaa24c649f4294fa534b87d116b70fa4da9552297292524a6973508b549721bc714da942a56215a5ba2e268596d5c9491fa08931535109b54e3e296b7b2893529f45565252c24d2f55a98a90938fc545ca96828b90c1c9490e26cb623f4110f0f5484dcfc44acc85a769f9689f08d5552d9daccde25c43a6c518874db1c5496eb33e85569e1c537151361526f1ae9e53c9b2dcb426d4a2b495294aac5452aa6421c44d9acada0c7c2525f378714092d12a8735af415b1329e5b9ae5a2dc9b41cada0a15172f)
(br 88
(k 8 5 11 0xab9848ac8492a8c1e497a248d378a925ceeb31314f87d5292922449aa52a5b15a153495b831e135514154c860e2f4aaa5e5e0bd16e9584c1c2964297b1e966b12e1f52625aa8a5c525255460e226ae93638224f225a652550ebd5982ce5f154fc2c1bcf22a71f3e8792af314f9350c32527c3782b9c4c2775684a66e184e26526f152929894996884a352e4a62a54c957a22a87c248f889469bc549f42891a42484c7cca61056a2a4bc961241d4124265549dd2a9b)
(k 8 5 13 0x4f8b9529494a55b1329e56a0f2117a59972136bda58b329459af60e20ea50ee9f5b84f9dd2d51c545b89f4289d9bc359362cc9b25a349f0d645ade3e4ec42a2c42c2d5a1665b9ac96a2622656a7e9613513215528b09faaa6c42a8b0b11313644d2f2f598b74b48d54822e5e974fc557a891522dcf21524fc564226c505730713e0f2b98386f4dc84429493e86b5c93ebf52845a9422e0ebf11622e96a3568611532108b1174d5688fc56c22a60f4b02a755a594661296a98490708ba59259da8e2a8d2965ba7c2a60e27c4fc54a990c2d2a93))))
(br 133
(k 8 5 12 0x21c971a8972a572a5112648b327c56b2c9629454a4d729508f25c9312664a56760b29720ea91265960e95a09f44bd7a2753b2b456c44498933c85920e79a0ae54a296bd24c49854a4e82b94aa2c24cb129e58aa676152551262faa983a54ada0c9410e8f2b54a4848fa42894a9190b9536433b058d2454d354a4ad04fa2b490a541764256c2ceaf214aced170308f38883b1d72173214bd074e92a2e483b2c9d93e9308f38af424e7653cc283a564a2a2b90959d8295728ccee434f1194e89dc96be83d04fa2332f14f5c88cdd65e1275f92ced171511913ead4288c9f489ab54a0b92c55a8511e324fa52d7e1fc35a2d5aa5a084bac4c903eb1c6d5cafc5f87f0fe6b2fcc227c4b90a6958ab64b2d)
(br 138
(k 8 5 12 0x10e7d4a49f0d6184654d8209ac43a8ca89469b3eaa42327d27697a2cae10e44d170f46aec41c8d14f45a4a83ae63e226b9429fc518a3a589f2327d0858c851c64fa8ba6929136a923e485365fcee4a504b922ea91315ca2e0e9313b4f877478b14bd3618f2914b94c5c1fd3e8b38890936bb25ea6a97091629bc64fa1c5094bc426b70744af40775ca4e425048986590aa410ab98ca4d1609dcfe434f10e44d8e10e6596ca99091fafd04fa0714d84c696b913b216327da7dd65e31c8f8892a6827d45c4988ba4d968fa2e0e9d29647d26424fe2524b89346a2c47d1a2352647cff09a689f9319d93e9309fb2d3b94ac64a4a50911f45a765e48484af44590e1734145d26cb18e2dc9d45c7e0e95)
(br 143
(k 8 5 12 0x16e13a4a92c34ae5172f292a6cec1773b1268b8289d89f45c155a12e9f12e2a69b549f441c35a74fa164795ca2d4a52d4d2ae54a97490a545c1d2b411622c5522835359482d8d7612a56d0627252a2105449132544aa0a89a889590d3490a9632cde52d3545849913552c69357a0c0ca9864a369652c5b8b945cbe9e54c949934b252898bf4d69357246a59239acbe820bbabd045f8a92e57629459976ad1769758c8e4b2d24a2144b9254d8a59be92bb9785da248528a4bc956227c27d63371235888b5dd142ed6245a142cd7e5552958c955a2aa94ac4b716e55e83032aa0fe4111a6d94d2d2b09)
(k 8 5 13 0xa0c8d1717e5e8b92825051aa989c940d67d91c0ca4843a6c889bc4da2d521e5725042e465a7d5d3a4957b21153458b15e86d525120fab12269287d19562bd06f22d362226f1212ba2c2ba1cfaa508b5291232a35522421857ea55ccb49d93e3b846b2d762129325a84ac66a2ec4dd630992852e5b170b132cd44d838aed5a84c957a45c8bcd53a2fd1319617e935cd44918bb658499e5722e488972bb15a9345c841c58e4ed3e24c46aed118b8bb4bc1215dab5961b5215ccec0653dab5771345cb44d95a2e45ca26bb15a9345c0d4a48454adf031520d6a9878378d74181a2d172068b81dd0f0f21e909bd52282cb40c5b9559ba5f4b84ac4a09250d7675490f57c91d35070a99da2e422ae8d16f412c25ba2e9bd2e121214d8c4a0a2c5b84d89b46d5e6f0981a4d2b29)))))
(br 129
(br 75
(br 106
(k 7 5 12 0x1e58a254bb0774cb16a2424b98ac8c4dd8b2d1098ac641335108584d264621749968a4a6632b10fa232a5389194f9162a41beaeb14d9190b1918b98accc4f972204fa2044f9ad129351d2c9691648ca3cb49b8b996c7d3305052a2d7228c1e4eea53e84783ba22b92554a8b28d9e2cca4a66849c484a55622c41e532a50794ca8c84a6d8a0999b9947d0a62cb418cae4678b93e89b458b3a69c57721)
(br 136
(k 7 5 9 0x96b6c2e5772114a23329ab92d25a82cee4255c4b5059dc869e8b11252921217192a2544b9a7cb58a9912152a324c82a27b9dc851929f2d62a9c5689f528bb628bb0d34f3382ed8b51898676d84f91ac509f90a954633d3714e89a959333)
(br 166
(k 8 5 13 0x954144aaa44c86b3e81f6672956b6c4d4999da8caea12a88a526edb948a48e29b07194ab4ce2421eca36da13150b642d7a584f3293eaec44ca789b9b7158ca94fa1171913e8491f52ca55a931b62b48c9193288556c848c95b052f8a932463931ba9521527d949949999243cc945ab62644c23433e434187ca433c7d0f647a2e43192466dc24e24247d15a85aa52a9d12627cf2518bb1765ec545693e87a1424d5a719084650aad15a2b51622d267110a4551a4c88d28cfb376d95315b4122a8d3262628c2e90946aa52a116cf11abb19e47d1646a4e0a8910b90a0a22d0b49824d13210795da643264333a98296433b1ec44a1e8ca0a8b6789b09594ab546a7121298ce0f69b33c204f6935387726e8fc6447c8fc65761dd335199c298d63b85294f1985a4d32c5)
(br 73
(k 7 5 11 0x13b38b1494a12ad11aa311518a71a795a14e774b18a0f62e61751312a0cee9e294c556c84274ee449214a55a17252c84c518b15a7c3c1ecad908ad1dd622528a932a5212c55188d276b113150576859419dc849a8c727c8b52937504f2506534b2984fc8567190ad6d8529134e9dc894c8ad22446572cf2b6a7c7d1705)
(k 8 5 13 0x8d11aa928e3248b99af419d16152954dc7c1b7378a8674ac2c1c5720e2b93d92944d661dd050de3e88733a16424f6954d8948e20eec93ea944ce420a2c994ab5b69d0955481e632b92554a56c46a960a0894aced4612a89105328633ba949987b0de3d9dd0f94ab5b6cf0a5212ad5186f4645492b0b59846c2ca4c7c4388d37ccc8ac2536b121e132cf27733518589bc46c2536c509bc64de04a55adba09bc4ee428ca0a8b288a3136225332111622c8fa664319046a251f4c92147d1345c14ce15a2651245d04274a56dca4136a52ccbd90c8c5953b1334190c64fabb)))))
(br 100
(k 8 5 11 0x20b0f14a1855a2568b4aa8c0cf3353445a5a9f8aa0a17a8b0b74c84ca8c4dadd16674aa2456899658ad0fa1ed2ab74583d9bc3d9f4294fa1dc9143d16cb0de1f56e43c7d3da553620a568849ed2a8b265464ec9fa6e4cb2c569322669584a8c569095188fab47d6591f22a8920aad8981ee12a34aa2c529460faa56da0a23e8722b0915d529f59620443a2c47d6e7d21e2a4ee6f4aa6eae9d051a5652252ad41427d364a516a526e12ab72428b99d4c48e4226495878a54144aac30f45b3c4d9165692b1161c494cfc5bc8d365713694929849ed2aa3a684881ecfb2945a9495a0a9514a8293b4152a6f26620a9b3384a4f29551cde22a7)
(br 70
(br 81
(k 7 5 12 0x48daa9b2c458b3c8cc54499524a8b38c94712a96ca6924b5b74112a4e8a7a4e2a67a2c4de5a33ca08c5a6cac6acb61e0d5a4996bb162cf9191923288cde8e990fa2652a628691368b112a98a831d4b44d05aa0810994a9ae968912aad0da4aa6c25532570b13e9378aa1e4733073a3a5609da6c566e31462924a58934aca4448814d859a44e24ac564709)
(k 8 5 14 0x4242aea52a526c72ae3e95255c44aa52a315962ab29129314f35718aad4dd2c2b44ccc4848999da54a8a8226c5989326ccf33506bb1521215ba4c2526c5abac42ae36a4d4a2653e274cb43852836aec9bb3899283159dd5d624453125b3b0a53e93288cddb719096a263e4de3231c25a8959c7c63aaeb10b34888936aed33050853d89910a7bab84ed0456856b6e8225a36953514caed1e162bb0ada6aae2544ac54829b6cf1b6bb252968958ad84829b636d775737d041bd761846db3ccf33499152644a895a597657c4ad2cdb8ad05334dc3c5c92622a916d95725a55e829315765aec4eb3e0a0db416af4126c5c86f4cc822af4189896a574182aee1e8b))
(br 130
(k 8 5 11 0x1aa356a2bb2824dea2b11378f89dd754d908a6a4c33dae625865ac5095498a55d895a54a8a959e8b1164b53222c90a652a54d2d26347121a9ad253c910f6c78cd358aa714a244816283bc7c47926cf14a55ccf65a2c8f885274ae276672449f126c762a9e3212acf136b12d6b326e21d3abb1662744e97d768b09b3393aa74493b1364984aabb3b2a3375894d13f1153b146a8a0a9c55d1288cdc969126ac8ea22c49bb568ebb2829b8c56584eaccab9aabb2f8599eccb1669545c7d326f)
(k 8 5 11 0x4aa8c2c546cf0c5adaec2e646277216a89b29abb13616277519ac4990298a2e2a4dc23d275b62d3c948db5d85b9332b6785ca14551156dcc6ae28c4594f51852a4c3ea8d9f5f0fa67a65aa0b749c542652622546cf4ad045fd534994f44d760994aa4c8b548315329314a5d52a8b5b84498ab74d91526ca0aa6953154602c4d76b518891153ed85264588b22a95a8e97416accc206965052a1a499d4c95a264ca944c9152244ccad9ea9a541a52642919a9b169aa7)))))
(br 135
(br 101
(br 70
(k 7 5 11 0x58858c5c678a832aa576314c68f09d0f2b12d8b16787922a8298d769b15a54a821625b1622a6522a62a7f13295aed1e15c3daed17132ae2549595263d2e46255153e90555c256528ac4d162b50520a718b854d44a2cac5d8ad22a8b8985caec89aa6562f037ae6a294cde4a931762c55245e7631456cb517177259487d0fa26467aa52b2b22e2ee469ba888ba469b4662aa3)
(k 8 5 13 0x177510c5a085dd453293054ac51e0815d93167a9462ac53612acf0cf4c8a59766f18d8b2b095a8867a544ab16622ed029b538990bd54a3c1ed768b18a3d99e12acfb0a9e2629c53c64638ee991625d88b19d9e22caea5057678cf40932955182a657651292551562d845892a38c5c315764c50a172853484ad9e8582919416ae12b29296c510a8a9a467c16c34122a1465dca6464d8bd176c50ab2995c9526791175195222c4d9f54a136a324a6112aa95389da8c29e42898206576551aa59e29c22d4ea50ee29e269d1234da562ac9))
(br 93
(br 94
(k 7 5 10 0x1532522c529a4c8c6d9621bc195365684da9d126397ccc0c2ad94897ccd13132662a92f4b893267530d54be66a94492554ca947895cbc99d4d4e790448898ab6d262629b2b42b6527125e4a563499194b0ad6d94c4388908943ab4c72f998ad14997cce268d)
(br 73
(k 8 5 12 0x2a2bf14733043a2e831316271149898995494b2df3b277130ad90aa3536d89922a4ca04316532b0de94b6e9e36e1218c4ea2c3c8792b49d2b91546b6c6aadc2253223446a04faa399d346a91a3553254858ca446cedb62644caa41fe76a9830a648b89b6e83571720f68b15a2e60a812526d5f82b6268b0fa5f87b4a55adb4b84c95c4ad570d65208b6dd5d72a50815c952d53c8db12b94cdc6d9c494909519524ddb505256173514266e524589b70938d4d1b25)
(k 7 5 10 0x12125f2314997ccca8925abc4caba4a0fb2f9987d4ac4bccd46db18a2d2bfa88b90f69724a2e676790f28484d97f514c98c09abfa8a2aa991915089abd4455ea29925613b21ab89d8aa2ca92a22b6ae11aad2fe93258988729c8b04b45adc4b9b65a446aa4b715aa9c2454c62a1d7e3151b499798ca994e36d4b115a6ced1612e45afc17d16dbb594e6685)))
(br 109
(k 8 5 13 0x4bd3a504c52b48f22d7e17e13b1533cef414944959ead0d627532b14bc4c14d2f4e86725ac50c542ab48b5f8ad2e61f57e4a55a2343498aad2c64a670d64e9620d6a52c57f2f4b846a56bd4945052e08d56b14ce0f246a144e916ad29dac4b8b1162413b84694ac531cbd37330cf297294ba2a4a69e2831513267998a0c541dc8aa2d1a9d5c894ccc45a143da5d5a1626942456ae484e4c0f258ca667151293d8bf5892956a5e4a17e8525c2b7219db3c22d095f8b1136a514b52916bf3084955a52afd2f2922692c56ae93172949339792913246b1415d2a254c24cd1a93a58930c2b112f99a944097349a543f93a55d2ac91574491996933465268d8a933092b3d5a6929e1f4fe174991f42658b09999dc3e87d5688d0e357b9a4d2ea3)
(k 7 5 9 0xc518b2919246c548a952af889638d545cccaaa563555220a9d2a444c55162ab1525633cfa224a76aaa44e9522746b8aa2cb72d2661aaa925d6214d99cee2a770d5448c7252a908dafc56821aab7d366658431c8b94845d5e2b411aa1ab6f63cce961846a88b46aa65693))))
(br 132
(k 8 5 14 0x11f12e1494695ab192d6c127256386a9529489d24a8d8acb5464a45ec544fd63254ba6c928a2c7e5e2f59224ca309392845a4d2ac75fcac51a5e24c51d345e85ec56cf2f15a4d854c569a454c54394929224d66ad588568a98acb5472591853cbc2252f2f85255ab192d4c9788d0fabd0ca114a34bcc2ad92acc2f65e4bc6e8b058cccd55e8931216aaf6fa24c308ca59ac45994511b150ca37ac57b2f92c8d2e4a428ab392c7d4b26e28f2d92cac628b315a46c948b8f8a915a8b4281f51b2549ccd7ebb19e2749793e8aa5546cb1366282cca399a54cf11551a75924cc92a4cbb092a4d8e955f85e8bd96aec5e9474b149495622152a649491464e9c43884db164b4f96ccd2edb)
(br 138
(br 100
(k 7 5 9 0x1131322636e969724a295b644d66c7097a965a4bc955157a44c45a352112d97a622dd5590af56617e0ee9b254feb317e1fcbd1573f9dd36a56dccc8986389b3fa54459369d3b8929fc45a765a1c49d08d4d94b83a5596a3)
(br 95
(k 8 5 12 0x36c6da268b252295721721f49f2dc1e7614149676938594b25e24eaeb39189309352b6c5c96655cabae527251668b89b1c2cdaa47c3ea5c935291714adb226a922e96117133140c610eb9899f54adbabaec498b30fa2cd77250b76a8b9255268b89a8c468a0d5c5da8c8fa35261b6953b83ea5c9f31459863a944ad0444d4b2d6d9dc3b98e4945d9bd8a22ca34aa4e5233ca311a19cfa8baec2356651a555231ca5c1c22d3edb09f22d26a30a3205172ae55d0edb52aed7333)
(k 8 5 15 0x42eaeb319644c89913a8a743287b24d12955984aca536c71624bc0d6b194af445d12a919697accde1524ddd4067b0ac57a2a683333eaec639362cca996853226894989b65a8c32cdb4996636d761b6932cc5997a2f4b3859b6bb0db49a8cfa1474b126519639db6c2752659c2d171925e0fa45a96262f54b26f0b2769bb6c2f51214b5d3e8529f4bb13a8945c4c44e821dc3b99e6613a711665ea2436cbb388892f5666f0bd448bd5d9f45ea9e761123894f33216b32aaa0c4d172f94897acc97c2c4e8fa45955978b33bc4d72112c717a46a6c29d122bea53ba8c948b929d8a113295eaec2be7d8985e9f52f908204ca4ae35520e25328c2c27dabc4c2167dabc86524bd2115749a7444a5572b3918bd17a9dacc2f64620e9f1f453d728b29d2614190d5cbd59c2c4de7645b6e3297)))
(k 8 5 11 0xb94a8e6494db42a4c65ac42c4498e6a34c87353851a65b6c50a565841d274b1ccdb629bc4d87d528a90e7114a859c2c4dca54e29c28cce95448a707d54ccc89b6c3ba66a34eb2459888ace1612ab35883990a9f26c3ca8d8a44c4cb1437a54519cc8981649a7d859195886b20e41e6692c2d728549afc14ea39d8a70893192543842c454b3312a1e4d2b31721f57e3145cc66ae14b4b4642945cd46af2383a4e162c42c6769316205d3bced8aa30e22fd6229462a6e5e2c4c551ccdb61660e6b16d893216b33e8a7572ae2c495112c59da8e2697)))))))))
(br 130
(br 129
(br 86
(br 92
(br 144
(k 6 5 10 0x27c538814fb3c478539d5163dd8619c8f94ef73ed26d30f642847ce29f4584f9d44ab3cc611b50c9a87ca1cc4ea591312ca051eb5032a2d7627ca713e91beeaa3fc88a4ca70f74fbed1297)
(k 8 5 12 0xa72af351f62bcf742c7ba8c85c3e86102892742c8e740dbc6188f246cf7d8cf3dd6adbabcc4a38abc7dfe22c52a4c8524e8e85ad863e752c85a85da628b7fc7e6b4106dbecb609f7bad45aa1e7a3ec539f621cf75a8fb19eb56dd5c879ee3ec67ad5b743988db43c6199f1f030ad59e30ca1ad5ef314a833ca3b9cb6851161d67a23d1736d9eb59ada422ca31c6ca2835f9e82368b3aa7c1d576a3b890f46c8fd866b2d1022d5b61237dbdeaa4ec42a9c8b28c27d9eb5b28a524c40a8c4991b2f89f11ec35a8a787b3c43d19409df0b093ab946f7308ff59c7fa2c0ba731ed6a474a37b8ef85a543bc73c668f354e861a54538af5aa04409df670ef4a94e518813bd6a5f18685a2e7b39))
(br 127
(br 143
(k 8 5 12 0x9b1b64d86d26e6e9311a11ab34b89d4c48d2253e0b236c25261b689a09bc32e624de325888d131588dba09bd12872422d5219885dd84424b5b09065a34ca72cc4b836e826f43aec539412250a33d314e84eb4d6a2cd227b1093691942642426ae93c997c4b427ec30936957908b336c21d3e5392e7b5a859d0c5a8bbabd7e82750da908a52d321a089329c2ecda611769d13e428bcd4c5a6af5590a266a29cbb32444d22899689f044d929d5ad3444976224bb658db1b4ce1b51949d5e628b)
(k 8 5 12 0x54d3e2372b9ac242733589820612bb958b516259324c51218b96adb9889c8bb878c5539395acaca184bad5b64fc25d6adb2c890b6d120754bb6d933108d4c45a94f394094b46c5a939a0cae4319b2b3c849392731b89853a8369324969418dc26561766d14e2d5922d673130c9968a336c9d842ac5766d9cc5e62234bb314a086dd043685f49b9d762d50962897276913141d6126d58cd632093424c91934d95d545054d27757b78a0aec4eecab18b88f34c975355749c645a84eaec36ac41b5621766f29cd2939caaf3190d1c4fce24d41b51e205774d9b82fb2336ce65648427f37a189bd0e6b1927e4de862148ccfd93315a898a73230b540c649d8a395a2213e419cc854ef7))
(br 141
(k 8 5 11 0x449b491a2e4fa541bc4aa7cdb471173d95e27a9fd4c44889368b540d1d3ec50488919e9be2e07526e6f36a3d86bb0a0d3c4e65b472d93d0ee25432a7cd74f5789696c4691952d3d2e1944aa3d861223694789a3c8ea5d76cf13d0e3358c89aa3e42272cf1369f7d9390de4fcf49ec7d1961bdc9e9112233d9b88b0fb9e9b462861c4e6a8f13d7da06d21134e95e62d844f85da8d033d0479b67a13e8b629667233d130da9b92a26a7522c28d9e6d89cf6121469e88b28e6aaf27228ccf9a9b632e7)
(br 155
(br 115
(k 6 5 10 0x13b4d45c8bdd46292da3862a3cda22ebb51c8bc2c2d6c33d408294da8710e9116236a3c5d98a812cce485851cb42ecbe42ceb279ec242461628e6251e6b19)
(k 8 5 11 0x1768528e46617750c98f8a326e8e55cbb4661709136628872ce16b52463689ea748c912738f88d21c91a3e1609c9b51e6f5db0c888b14ed53908af519211030ba790b146db11e90d0c9fb256a47c8fa1c5d9bc55e72102679ec2c42c754a90b1468d4086f36a4c54d0ba18ab9578fd4cabc2d269f8493d4644f8919b4cec913d19eaa2726d5d9bc27d4624671ab9112551a1b7570f623e476dd54de7308499d2207b64c7d19ab99586f70a8c8eae5064212723283214b89714e498479b440996fa330da0cb5340d4440836a3c2951e4f994662467b10a8f2466193e7310a81a8966724f47bc84908a99b493a567ac30c3095aaa4def2312d4f896a8c8f49d1e124445194e1b55f2304f8de9d0935793e85aac8592fb))
(br 78
(br 176
(k 8 5 12 0xc327ec90a316a9f53c64919468c89fa049f53ce4538da4f433e732327b1d958a7474127534acf63f090878784fa052d13e30ccf19f1334ce5195a83da6c85a2c4b63e13e6d93b0d9213f0923ec324630e7230e121b6328f19e2726d61aecdeef0de122bb6791628c45a72c94f8cb1762132d67c4c24c9f84996424c989dc4da36cef14ecf14e5d9bc33e260cf29e873928e7e9f40bec95a2e4754725689cd45a9f624d8a13efb8ea067212644ebf274761251c388c54894751ce462cd632e7)
(k 8 5 13 0x47d412628ba3f510db7daaf2112109193b9ca0a8e8f8475f757959beaa23f79045d7d6a0f779368b58e8499b63f4d12649d9e24c57c65c7ef26d4d5860f645c9dcf579ec249a91d8494723f35147a1cae422af5513f6193b53dd429b55908328e69f12a9367bee62c90a353531408f79a91d29a6d14e2c49f7783ba44459b5cf35848a72aa4ee9aef0a1cad9efb90c64113217d8a19f72124e7b8918f848c9c7dc8687091f612e73c4c90beeb6242fb7bce6aa48d1f25a1037925e3f09113474dabcce67a2aac914632587392424ec9dad46d9c890a7c90926485518eb3d92fb9888489f369461b5a6273752eb135a889ce5ce8109f538b51964f9865ad7c5a9b5de1b436d1dcf3509f538f77dc863353))
(br 71
(k 8 5 15 0x1d4878b62edde85204186ef379b48ba561ce591759891443e6a85538a1c9d2377de40c5adcd65a47473c4c5d986ef09f9aac50a186ef368539df0b23af710b6791d22c61a445dc3d0a1f6779bcda3dc89a2ecf30aa712d445a88bc2c5ab0d2218653bbd2b3d12ab12cce445c44df6939689ed3439e874707b73c4c7b853a7c53a4e8efb9383bebecf2822563b4711d7bc2e564e4fb91c241cf130ea2346d44bbc62946052451656aa7408e714ef79ac642054e146619ae262ec36a7ac37786d0b153c85f649c91a3afb10e47563130bb368b114adb4b8cf5acc43ee5a25d461766536877c2d6b3d2c890bec1adf6b123512177270975d849c9c8b73c4c1165a5564690bee1211aa32143dd4645ad43dd0a0f6f75acd41a64fc2c7bbed4f211165a867b9e263ecb5779b63353)
(k 7 5 10 0xa30d34fc7c4f8615188ca8e7eb5051abd925a849abc57c2c69a7e3224c7b2ee3ea709f26c85a36125abbc848bb45a7a1171322644eab19938b516ac522e5a9b662e716a2d6765a43156b394f9194f45a8910a73dabc9319ce64633c2269f678af53ad423a714f9766d98829cf6f72724c5ee9f143578c59cb3e42fb)))))))
(br 98
(br 140
(br 115
(k 7 5 11 0x9f2764e04f4f96c488da9d10236b5673470a72c4b6274db3d0af41848abe2e1069d4c89153aec2454e245217d89d244ee242164554f93afb1212756e9923aa740823e6e7b216910d50de9d41becda930d546e4224ea516e5dab94d13b354884995724d1752a7e2623a8f24245c8148a754e8b)
(br 127
(k 6 5 10 0x1373728e6588f5acd42056a28c3c897276c740a9c4c902b5a988136d341851e1b53629c9b0814ca4d2e286a737a745949dd5e621159bad69a147a1913a6cac26d475acdeba8d)
(k 8 5 12 0x21209a9b5a89ed74df592121024d0da48a3caeabd370b12e5189b5ab6c1be122d45aa12a33aa7c28d2e28d6ab91461466d4689b588a313a4dceb434f89d26c5188d48b6c909469f05d235b6674c88d275314dc4dd9c23d46750ea27d3613663136796dd0d6a8311f5deb237857936818593ea72724fccf172db24e57e72146b99fa7dee5345a8b54693b3904cc7411ad5a68cf4e9b6738509f29c9b9c895a7c2452b4f93967d0e3652d7226c539bc37a574d0de9189b1be73171222dd021768336a4d3b5da3833d6a5d065b3c93a7e366d16e12ecb6785b1228d4f88d27c4986fb78a54f9b53b5d12336953057b2d9e5b89b4fd3f1baea067afb)))
(br 158
(br 115
(k 7 5 11 0xdf5d3ec42ed24ac9d0ef4ecd6b28b139295024a8a5274955391b0839cadc4ea9d164751b07952a2c5ca9ed25b04e636b12bc0ca899badc4e53abb058d5e6e4ea4df60f2a50d244a7c8d91b4f9594e53b57459b447836ce53a27d6d132950b7a4e6b4fc4e36b5)
(br 125
(k 8 5 12 0xaf5a939a6c8c12a3d5884ac8c4dd5c915b8123237785b419641df23aea5546d515e0be5b8b9275b852a5c32c955788d52a2d9e14789889658419a4892d9b45283996cda2951b5d05b236ba8108d1b69a2452b45cb6954fc6c528db2366aadc528734a89ca55aaa32a6b52e90920c6d9092ba84a25465aa545a8b59ca051a196244f6af22e36ce6a30b13783ca2e7b57a6c2253615e793d89c99562b71592a739578a339a4cda29426e2e6590951a34328a3ac857e571146e121062f9a420cca06f58a44e6599c9b53f3705bc6eae519320de3686f29cb5409a6721069f12636d3ea3226b711d3786f499132562de36514fa56129d)
(k 8 5 13 0x9b13eb911f6d922bb13ea30af858a34a8db8fc2412a7b9f92e4544ccd4678b94dd3f2b519372543791e9910612b30a66769f4dad48f8de53c31cdea58593ea714e4263e09d849ed6e42c4b89d1029785b1c5899e2bd3f096588d113a58a6c4d1195ad44466f0904b9ae27530f21a53a2754e12736a7612cf1133c8d541adc1f89d3b96e1628f2dd6a2c45b9ed4f235184f851a34b72ae9f8a85bdad098f8abaee1623e9923e27d13591356785d5bc26de9d146194b54e8cf21640d851ab9113ae889d765693b5516ef)))
(br 152
(k 8 5 13 0x8d16e31c859bcb740a742e49f2430b4b89d13a9f5181066767a8c4857d4ea5ab945d3c2e65a33c6f29e32a0d3aa709fa5846a741e59e8f95834840a7c3badd329d1025842051e85a972b4f88f28647d2c40a5d9eb945ad4274b928db628c3793e9d53d4e25c4853247890a3a9f5ca8c1bcc73c89ba3d329b5abdc2869f8588112a40d3c1e5732b538812dd322244842d53e6d47d4d1622f370774862e2429953ae576e710f1bd3a242892e65a13ab9121969e54e038a3d574eae45891a2352a7911a0eeb94f92edb04aa35693ca6d6a39c73c848d0f64fcee4095709f37a06a209306f47d669f4d90a745d51fa7cb532ff)
(br 149
(br 156
(k 8 5 11 0x53e6e8f1eec706f4ab545aa043d8cf8d98e2548131cce204c74985bb541aa957bbec4a91eb536d340f6cf06928d9f435a89331c3ed76d512671378d51157788b87aec4593737a4dce9d1022ee7b6389b8a7126b92db9c5d890add0f9b98e24ce26f4e831ce34d246173237bd751b552462466f7b88b8595b1464f96a7d9b65a13e7dad4538f7478a7216ef5d9bc5b8cf53887a2c459dd7613f372e526e74e90b4ec25b156789f2be168b3ec5c902aeb9d1b61)
(k 8 5 14 0x22c519615aa3451a244589b3dd6a08b5c8de9d4f84ec55cf350fb519474d63614ee73ec48ce7a7cd6c32d0890255ce3eedb1b14affa3da69a1ce8926ab996c442048da2422d1227ca1a656a0e75ba2444d0cde9dae84588b329c4539464a8b74d8e7458c73fd2629452994e3592244fa8653c1ec7d96a9fa5c6c16b5fb4d0e5ab9b68c72ae1cf435cc74264a38cab9ab829cde9909f1eccab9a1a76ab21048d1e5a287350a73fec32d5a88f50cbccd44dcef4885ad62ff4484d95e2bd126db0cb45d8957dc745dad62dc77a2eae2ec5ba9e869d378ef28ea1d7477abb61236ad8c74ac751b09))
(br 143
(k 6 5 9 0x5367d8431c58553aca766b6b05bd865b09135083b09514d9ee461433ba129f16a9b6dbdca6a4253ca8a766a50c4dad44fa9c32e6e32ed63c86da446d5dd865aff)
(br 125
(k 8 5 13 0x27d126d13fa9c8c5a92a09f84d84da28f171aa5462f4f09545daa77aea9a5741269554c5b946d54e85cb5456eba91136a346d564624653ea67b04fd3dab4d0976794f16f094fa7416e915893e29f530b18bd1d1a1a45d9cf5d4ed86373906aa8e1205b40da67629caf2b75f08d3893acf1962e6ae2e53a5f428eb68b38d3e731d29e46cda4245bcdc16cee4752384d744487a591094e87b1d44996e895191716f1b4f9b6b654c9c9644dd6226c7b348a9a443da8cf2b49b6a222629f478dd64a396228d1a4fee251e6f090b52cae6db2d2721ef394e855d733bb684dd4cadaa21133b46c26e7753aea742bcb99ddb6860a7a76a739aa85ba752d2ba0ca5d9b55e1b53e9b22e14a9b4086f19c37a4d3a2e51b96d3e6f21)
(k 7 5 10 0x1b41327b1163dae676aaa7454eba1ab471733b90921a6c9c44885c85723fe125a427cda4566a43d6f3916f09b0cb43c891a1697162235770932890d7487cb413e9d908cb11abb13e23547431fe5bd865b0944cdc96a728493513b794c840aed4e2dc8d84ece66ae74584ba7c4eb9c8e85190f4ecd6f29925a1169f73c5c96c251313)))))))
(br 92
(br 78
(br 144
(k 8 5 11 0x29efb0f7698f732cac48ccf7da3e39c456bf391274795d5c29dce1ce7b7786dbddf7430e63b8834284fbdc42e2e29328aaa3b4f2172b19e25d962d58e773489f24c3ba3c959f63ef1aa538853e8e650fb499b654d0b3dce29adc41c56a215ef59a18a7ce46d92b67beeaf3121653dee45e8e3dc9d8bb3292baadbe8613228e73a654f3eccb658d895d544f9175710b73a87171eefbbe8bb18ef71761d5cf471ee93aae186859cd5467845a4c7ba65a6116715a936bb19)
(k 8 5 13 0x25739067996273116e3de621de731d0b53091d48c9e906a39c87716c41a8c2474b9ead63249d2b08da2f4734ce46796e958478e7479b81de8e619cc647b89f22e3a27c8b5a9461a739639344552e3ec91ce42dd4795a47192d9463bc8c9a6f763d548b5d22a456321327b2ae8b54cab847e9e8b166c78ca5cca55d39aa88b0eac305b13e7145b3c4f8c30d28babcf422d0e23e87a2c43e3e993d852a2c1c516b54fa5dde0b53bb3c50d1b20d465656b3d73cd406dd0e36f7a085abbc6d9ff4123a5196a20d1dab8a347513318a87b92f551ee650ef618735a9f65d19e7b91d9887316a774f90b0ce3ba4cb72e9849e8ba2170f328fb418b542c30d8e653d9467295))
(br 70
(k 7 5 11 0xf70792373b618aea04aed5d169f11e2225b4f846c8b4fb6d9eb50c34f926c7050d3ef733eba26498932f704ccae8267d752a752168f82563e4bb0eae2651f87a244ad16232cf5a92328337137a0845d0eae63a7c8a45c8fa624c5de8b4089899eb526277b0c98a3e33dde8b4ac5446c8dc7c8da7d2a458499162563e9fab822ddecf262f7166255ef1f5a84dc20479acc6cd64c827d269561bdd8f3d)
(k 8 5 12 0x15d2bb6d0993a8c311baca428b2144ca433126ad416a772694319f4f07399686a73ee4246cc210f7794f118a8654ad851f72198a9428d1247c3dd463dd3efb13267a16e73a887abd0a4c4392631525aa384ae16757388723c4ba15ef6d5a9310af49b3c6194f36c49a26ae22a758f8678a3abad656f72722569f2d89f2ae939082af31448af2d6572167bed2b1d28225e1607949b1d4e22c4c8992ea5dde16c4c9dea373881061916754fd5c2964d408f72ea8daa236f711b7ba7c8b10b0ce830f2c37bb1c2629b92ec37ba8d2a2044595ea712a29629495af93516cf11e4099e1e425cba8153b9c504ab903694a8d30993ba549a25ca1887a0a54418c34a8cf4b91b48c91cad0f5d2ebdd6b3d)))
(br 140
(br 68
(br 78
(k 8 5 13 0x39c20c6f10e5f28767aeaec3b8de0f64ca2e6a106378ff45d7419bed021de22dcf3510e3bd3669a056e19e8109a9ed16a72d8cb3ec4f50e2349e9bdf62646f45d748f91d33eba22e12b736d5c5b8cf137a1d76be2dc13efb9ed74da911061ec95aaf67aa87b7390b4f82d8ff649ec7d9229f458ff10b3da86e75987b1ac4b92c3d9ce3fce7ab8e7a197c4b9061bc833db3cc3143a9917368ee875d8ff0cf32a3c6987b32aec7792b8ab9d6f2126e187359d84fa451622c32d16cf3dd922275517c408da9b22b3b46822dceef13d84916cf04b45a7d06a3)
(k 7 5 10 0x2c49b826c24ea23cb133e2ea313b59aae0e353256ff4dc3fe867da6c7dced46810be9d895a8c1bddebb47884a8c2edce95bee3627b5d9b9097f89babc7da769b1764d8837dbde226d13e8a91517546136b71665b27a47537418ba4549b4ed1aa34088fa3a47cfb23e42e6f09c2d34dad5))
(br 56
(br 78
(br 170
(k 7 5 10 0x23cdeb7124419238aa44a32122dcb623e41a9d8e20c8b29c3abdc538cb20e12cf51841946cf0a37d8c753bdeba810a39599639d068f8a710651d75ef351ce9195314eff24c95a7cabb0dee2dc251cea312e5b9dc0e751a0e8e8b0de1bcee4f92b28dce2967853a963f21)
(k 8 5 14 0xb39bd743b91622d2624d1d1f1864591a4b8cf2264fcd4a541bbc9b94e2d4a79f819e39c6ad4a747bdc22aa314e1eca745c8442d166d1cb9c5356a56420d160e56b4d848a735565408931bcc3102a718630d26538379868f106a719d9c5a8b58a8ef85cec122cf5194e8b0fb418de13e45a0d46499085a8a724d0620c810cf7da4c6f14ea506f30d1e31d4f6719840c5449b3d6e1ec3786f5ab3d0b458e40da45d2cc726d6a5044fa162949f13e49d1def374185547452a0c90a6cde49ae934738b18484b94ecb26c7bb0c17d4e14ecf48a2e6a29c26cde1ec9f538ef3ed6e8f08304b41accde27d4e2dc7d89f41a9d16e71f61069f378a71ca964265))
(k 7 5 11 0x48ad4a78aa94092b509f5a87dce54acf14a93268fb10b23eb74f9461aa8fadd36b55884f934610814788b4fb3c51936b10614784193426bedee26d17858f731c5abfd62a5ae9b4478e76ac7458a2e16a28c836793922d2715408308493abdc3de360f24db2b3c2bcc77787f96b3f9189307f9d5ee2cd27419bc544d8da3aac6ba8d))
(br 78
(k 8 5 12 0xc332c1059e1ed968b26c5d9dc4588b1cf6b5da0c32d3e458a71dc7794e8b20853a7c73a2d065b1768a939778c322ca76788b9dc77a2c6191345d7ca71168318a440f6b384a2e1069f1967b538f76191527aef9db1c4d852a6c1ed1b37aed063ec996588f03ba65964da9493a9d8e32c2467b5d9cf27598731de49c7b73acca6ab23b91526eef3eefacb0c99d87b598495285b2649d93784bbcfb07a0d3e27c4399248a9c47c7733dfecb1f69a94f9d94f3eeae53c95b3dfeef45c842953e32cb726a8b86f7daed1e42c73cf424eef37d94938ff3ba44196ff8ba35661971716efb4d8b32161bd769cc5c16d3e6796233c6f5dbed0632484cd4478e733df68482953eef106e79ad5c2cc8f2dc3eefb5719eff778a9c7c4f976cf65c85166d)
(k 7 5 10 0x46d1653c542ee863ec4caee72589b442d3229c539cf358a8fb1eec71f654c45b9d764ddef3936cf43ed326783dbbc265669f1f69b588819eb544f4c251c5984dd666f1f69b5d93b58cf53231c29af77d8a5028d))))
(br 74
(br 152
(k 8 5 13 0x29def1d0756787b29deea30617bad4678b57ba724542d562994685abdcda1dca31238e8fb9e8cf1ee993bad45796a2bd3222cb5196166da9a3c55e4e518f77d851bdc89ac6722c43ddf7511f76d46cdc2c33ba78a516adb23ec33c91f6488fb6d11077a6946c9b786f1334153cce14a6f4448e8b127d873916653b2491a3e15e2bc55a69e48f8e88ecac9b36a65260dea70b11533da9e4629c9e8a74da66166777b1c39d1224c9096af7368cf4553922a890897ba651aff08b6d87bcec90d4cffa187d9b67b30d15b58619b453c3ca34562620c5b9b6ffac845e42fb08b36adc8b8da7d8a730c7da873b7ba8c1756a3ec8a8b6b56d853a7ef78ea05929d)
(br 132
(k 7 5 13 0x1469d146750b540d4c47cde53853a3c23d3737a74a2c3162538ab81b5868b5aa763eb71624dd5e54c3aa6e4d8fc2c275261866f3a92708fa3c6c89a8f375b93754d4efb1de6d85ac9d861472b08fb78c65123f5306f8fb0c34e570b0af8fb6c23cb336946932f91f2570b222b310ba1abc93a56a33abdc2c436a7e362d45793f5bc6d0b9382ddf685c9c23d8651c6e6ee7)
(br 68
(k 7 5 12 0x3dc48cca24d1fab8f78d841bdd47510af678fb223171cc5ba748bc6ea227447ea2b109326e47d3ab7a89b6ae1ee9b0cf8d8832744bcd64e264d50c346cd54dbee47511237791b73c55477919e08b4e9b65616ea1a7451a16d57791b26ea77d84d546cf15313ad5918a70c3368a730d224d8fbbc9b89167beea2146e78ad644c885a65ce0b7477da2e10b48975ab69)
(k 8 5 12 0x5189116a9f13e244de7b0de24c49d453e7309a8f5891d032cfcaf37538b567bec31d62538d533ca75b8b51636319e31d626d958b11aacf07b588c753c8e4eef14612377c2c3ee36cf368639aaef14e9b1de53906ba15f1b8a861926169546798e6d5043edee564b5678ef63904146c33685acac5aa3ef72368361b48578cb3724651e3627f1b3569acf16a0bd4654d4eef0be2455e5189f2bd1d538a31aaef61bde72790b1469613dc9196f393289b24c47c5bce56265ab8a89ceb115e59bde362bc2576157c2d1e39c45e3645e6e77ce4a0ad2f75a877a6c0cf239b8fb8d9376abdd462828eb556f033934499b6a31f23e28c75146d59188f99d620ae7b1bd4e0db5113659ca89d6b32385bbd8e99))))
(br 158
(k 8 5 13 0x1093bc42547531ee1ee9b2bb57aca13370be6185f16313738af1eea3425f71b1464dc9b9beba2bc4da8e2e46ed209f36acc7391bb4abca9a6ea384a048d8c227c77955061dc53a7c22d8644d3eef22a51b9eb22dc41a8e1239cae96f5916c09f779cf51418a722aef08b29e6ae7ac895b3c6b1274fd0d171077913e4688b73d6612a34084dcdeef06f77cc42ae9b9bc1a46f6199efb22e0df2767b9ea3790bb3796f4595d11fabac26f6186f30dee09f459873523646eae6f73d64939ce49dee358c31170b09f85986f739d6627d6f0936a74041bbcc38aa8c9a1de91186458ae17cef1df15bc88b41a8cba2dc26d6f691665b0ba4d891a76a23bed2175611de575f69baca8d02d5)
(k 8 5 11 0x1473721eaf0ef5d84dc2c3bd36bba987b951b692db8d666e1765ae3f2d11f2ed97177f9b47da045863ea6985ba90b19ea3a790f48427c8141aa64d538ab99490a645985366e6f5d8bb859b58628c53847d3edf2111fb78a79084db0c77986a329ccf5722a28c9da16a790d0dee06d32adc9b90230cda6f0bb368bb1775355642f724645c5dd4e42cf7d8f71936f0a353d4453cdb2d08aa0592878db430bb458da2ed214cd5dfe9d)))))))
(br 123
(br 109
(br 86
(br 97
(k 7 5 13 0x5b1cc6112a8d0de8da32910675c89139a244491a3b9394d830ae48d24e894fcec8d89d2349106f1ec9a430aadc53e2637117250c534ecfd0e5ba5813cde9f93835a75762448d39c7c3bea24a8952e53a0b26727536232732729088e96ec29d1352dc6d3e850763ecf61bd224652727c7dcfd1fa286911f4fcda49d2ac94e84c4733a87516c93a1f674a82169b57909bd7293)
(k 8 5 13 0x13f2bc466969b1369fc8c2547fa5d9227f370ff4b9d632b313f4091a02fcde22ff4b92b11a889ee4ea309ba3d5e4dd361634789726e8f06119a04f6af1458c8ef21633d8e729b9186924226e460da9b13e1d52f219bc44514ab9348f3083092424a4337a98479b4a88973a91f2128abce64749f897909a41de429f1199c87b9393712ba2a34e6af11a4f8ef15e465c8236729b9bc454644447aea326a22a7370b957dac989344dc8da9a3e731d1731913a55c93924979b87327d732149bec26e93abc9bc86321bc26c867f98452aec55cd2af2369189f235473b2168790f0fb3da564ae1e90d941ccdf579b93b12e50cdf657fa4e7210a6f06f5dc8c3a975308759189f909cc4aa8c7d87521e9513f2137a4d7325))
(br 92
(br 78
(k 7 5 10 0x61a547d90f61d5490837c1d213a91d0fb8e883a570f37a543eeaa4ad0f0ee95d54df21aba4cb0aaaac8c30c791a3ca3228c311e21e8e93126c1cde934a82d58e23cbb37cc6433b049b0c6186f498510de9387d052a27cc3155619435d9bc4993e50d8698d36431f)
(k 8 5 12 0xb30fe99132a314a93098a644cc4546c51322aa831266f4aa2439885a655e574444679d82bcdf413ba556a1267f47c3fb0c1d6166f14a2222cc87206875d4c8af08dd06766108fb0e83274aad4bb3d0832253e46c9f95ea35a81e45a454839153bd5ca29f0b38fa1c61a2a454a20c23fa7d0655c8382d47a7cde93079a5857d2d6a5862b311f61dd3e185154989f2148a8fe59a4d0620e0b51e932bcdf394ac740fe5b8f87f2cd322ed4a10681115619dc8da7620cc31d879a19371873b46d8f110fe2554b2d9321fd060fe0acb6956183ab0c5139c7d3e1fc3fc941d64a7d9cc3186f216869901d6866f3187f39a555e2332b2573d2771508928a9f7da0441c838ac838feb36187f0ff112241dd1e15e0e7902f96e86af37a55268d))
(br 74
(br 146
(k 6 5 9 0x1270e63b84f9be7a6d15e8d2235d08d13219e3aa39d8c711a614ecb307dcee3a4ad1aa34991d07e6f25624e3a6114623d3d49a655f3915e2bc5789395906a36385a9ec37a7c95a35ff09)
(k 8 5 14 0xb528c8911a9913223cfb13244a3547111092250621283295371f10246d274c92347592226821929b9ec77b0c3da6419d32b3132b546e221f6a32825067727132266822742fa8e132b4987312326bec11b85a0446a3e869909f23444c765693c255e0e63ab0c1ec911fe362363f88159d456ac90da1ed0212661638af39a642bd8e132b33ac263f3d1f65985193457c7423546c3256888205467715330abe3b693c9394544e91f6f1075992761c7c2ce725167b116489718e990a3469e48a8b38fd044d8a388becce0b57fc543bdf6618c3598793fd6b1122a9c8a688d31a8d022651eafa188923e1bc8f36857c9e169912751b0c8888f272a38ebed2731))
(br 98
(k 7 5 10 0x20d3e4da6418cc2a524abb079308894f89f106c713541a7532a328618e994d8995d8496629c9b49ca7c2768620e6a99519a4046935069f24622b4d7fa6d6a1f6891126d1321f6912d4db3d044cdc4496cda8d51c44274e213a8c935065289bc8c4693a83212426e21848d26d2c4ca95362642650941a75771f)
(k 8 5 13 0x6d09b41c7c4c8a515f3d308af15e2be4a2940a348e9361b44ba049b578fb23e7d9b54a3fca309340c7c1f6934084916a24cbf1502fce51e6123675aeabd1a0c29f2ba42a6c84c742c8c2a51022d457b1c49a8eba20414a93ab85198e935783cce6775dbc9090a39ca371d0f20f2a549891b1c24c8dd0e8e8f57d74c22323fe135d3aa364a7102bccab6c44da54449a3ca2a8d022cc30d6651c44328ef1defb40abe320af79424848afab8cb110e623e6e26d462b35384a067a08761aec8ea2a146c35dcec479de3253720d464244250650676bb8fcf53a89)))))
(br 89
(br 73
(k 7 5 11 0x2e43a91231e4b0907f63b0c2e6d618f4b5398613f8fd2cea2bd3992a5426e6e3fe4a61ab425d864ca746184ca557e49483a555e14f312b449507a3d96430b07f92863a3a795386d3248e98e7f9e5323fd255693a3fcb9095a18c718eaf92c251b2b)
(br 136
(k 7 5 12 0xada29ec212ad26e8a9f15a42512ff05698e694d8b92b5764f52f12a545157798e9b6189b26e40a24b51de3bea6555253bd219bab431ca72648ac7e7a2fc63a623fb38a718e993a85fd764a953dc8c449214c84c84bd8d93359e8aea345acd6331b)
(k 8 5 13 0x122b526456cd49a90952ea69f3fc5ca6a22b3d27e13b159ac66d614556cfe120a7264a5b0d3126a541cd86ada88ad12e4f696ef2aa63ac25ccfe4b231090c92654f4b9784a96a53c8d0e34c9ad05090756989d4754f2f4f89908d4caedff2b16a12e512325ca665e12eb50b94ba65fe4f464c844dc4ea5ed73561c6c232ad5a88d081468b556856b26cb37958464e28d09b8496aad153849324956a2d52556c7e46324c0cd49790910220572b54bcb64241acf2b50b556b266f2b4f875237251024cae44250203ac8e7ab29e4bf4ca544f8815aab4399093f871ae844d0c4dd024c9edde514c70feb50899b8899e87f31e4b0995a3616af)))
(br 99
(br 97
(k 7 5 12 0x2468fa9c26b1f146934e91a2124fad43689313677aea364a712164753e222aea7d1a21c46d0f1f10e41e775d1152149aaac853ab923e8591b495112a2989115cc54988ef399d90709ecbcde4f4f64f87751ceede20f1113f1f21247673252891106d23622a36a95327aa5937232ae83c2c4d6d627a790eeb155ca39886d146b907758ce64a2c42b87920d729f1626f83ced2695)
(br 105
(k 8 5 12 0x14f1f11f53a745a82f89f8fad4da136b523ea74e825e4ae7e85aba775d272576128d929c44253910b4cc1d262342469b5a9ec2fd6a266824be129f8f91d23e29d26476727913e24d4ec91fe1ee3e26c539e50a4e4855f90b23e6d1464fd631d49a666221490c7c8f90abf085d44da932162c64623b234ac8ec2c95a1765498772b685a7f1d9dce4147479589f26ca3c2c9c8b195c8eae8fc264a9511a4c93a2654e495fe0c68f0c62351d4845fa4a6347cee164450e1323ba3e2364b3b12a538a5276430b10720e9d3794e0ef0f0eebf2424a93b0b4ccad26b9)
(k 7 5 11 0x31441ae519111629728c95d2573d464c33913b48d5e1b43da3b39276419392ba7191abcc32513211b2514e9e93d3d8954c8929c49511b496bac546abe462350911a8494f6709cd757e4e44e4975d46c949184e53284afe56133419893d11b39424848af4dc8e4a951074a94d466420ea9511e6f4c9215388d92ae5270b)))
(br 119
(br 97
(k 7 5 10 0x494c90c956a4b372424de322b44a9964b0b07927a896a8ad5c8a32e49ea241965e0739ec264aad9b839ab4568d54aa9c6a8951aa6dbba8c9c8a3262896aa6e47111622e4399ed5a2553a172ad13a6aa554e2b44c61e9d12ad54dc7c588c95682567aa76a8bb048c7cdb3d0694d8891fd3ead06f9887b4f442d0d92954e831a9c8f89d908469e47f88a7d733b)
(k 8 5 12 0x90b544650649676851194695a08d5a8d54cc8d1eaf2165786713a6a86a90d0a7b11a234ce29423672ad9b8a76ac44234f6af9190b29c2367216c3da6e46112205366d11262a76433b13e25d8a25d4a2246a8f65d53c444788ca948ca350223c5288d2da06461ec4491a444e629503434fabd062b444ae33d287450ad4084b8e74527aaeb5623231091399e95a4c939516132f88a7d46fb0a39b8ad097a188352c4492cad9e5045cc8456c9423d721b4990c75314a37a0e32286ad928a0c85259da14494814684251a81418a71328d11ac511ab931abe16bb))
(br 79
(br 149
(br 105
(k 7 5 11 0x368939ea547d85f63b5784ab44255a8c8a336851a553214e4d0ad84c7c53a4c84896a3a9a0416e161d509494da54c8c8df093263a0c229d0a950a764a72ad0a756a267649485a9c92a433b0732765b153848c2a34a8539cc8556c745683cd352a15a4f52b5784885c264a6d49a3c16d5a2862665f1f2163263a5b538a1a3eb51214c676fb27651a252a9d)
(k 8 5 13 0x57c2c97a7627657d16174308f173372d94d41c49cdb43a3846ab4b90da41e3a41e4273a9925107a5ae48397239d4d5e475219d8792fc1b52a569bc4684954a6136853dcd0a5b1121f67929d2a3ec8d2fc9b89bce64a8496d5a8108d1926d10957cf4b1858a3c8d84c952a4949bd5c3ee8b272ae29e8b81569cc369095693d26284b252a9d05b1fd2a276424e4b08a2a3d43379cdf62b54e2347f4864ab985a4c5c92a588c91922d65e7b9b92750cc0abc5c9278e9250da629633990cedf6a3))
(k 8 5 11 0x2948ca643984bced5b2504e927799889b2b64a2e44aa3a798db0c8c91915e9d95b258d9253242b6364653a8561850d87312ae4268f19495270b2a615b0b0c39c9ff3b98884c2e320a39cab64ad32722e4f241d539fa6e24c2b66f630c5369275311ba18b151848c2d2749dcd5e31454e7e8d9554942e52f6d9789314661cbc42d4e6ead8884e9533bcc42e55b2509b9b49d418a551b1676fb27620d118c8634c8832b22fe724e55b3b92864ab48389ec1e3e9d15a2772531c6d8622484ab4929371f52c4a8ad14b438f84e55aff92ceda735))
(br 149
(k 8 5 13 0xd5468f28398c90921379cc67a145f879678853185f9ecaf39bec538b1136bf9d909212a78f839a9e1616c4ea6d0ed309b3d8b557a8c9c8a3515318e8379ec4eac642424b13544c4528d5379c423cd536de6aebf2422e5532c6724dc46ae4deaf9191d50450e7a0da51b564b09a38d5494a0c74324f72167931212ad23ea70c24255a1bd2353a3c4296151ae47d94784840c26a60fe6f5ca344eac5a62747f13b0f11e87a9c5c9615281b4ded310aa396d1e2429c92192ab6cabf115479154f4c624b0946847533613c8731725387355e1263138938da1b64226cf29924a1d4abc951b09a383c93275085abcdc468429346d4c89cc94f2d51218e9430ea2fc1e824864a43d6522b4355e9ab937abe1693)
(k 8 5 11 0x973bc942664a4c52557811e6ad3d4f3115e5cc95270b16a2c64a4ed272762b54d85a9c42d3307173254984b8977f8b949d273b8fb4c27546428ad88825e6e9b1365f9319d8c9224c5889ee4626c41abe1610a2c4a09bd1247572af0aed0d5e2b52588a6d9e0de7b13a5c8c924f31a887b3ac8c1e56598a4b0b1724fd3a928ad938b9047ab4763190d0b3b49bec648c949a3e50c226221c437a2526fb3987da7ead09fab5f73713f44a744cb5662236b11aa4991b3ba8c8dab64a13b3b03bcc6772308756c440ea6f5685f1fea61e67e214798586f0ef3f262799da4d72c3)))))))
(br 119
(br 135
(br 86
(k 7 5 12 0x205cf4344c37b6c2b33b25a90d0cdec30a7408bb32c43b6cd244c971766f44873aec8989d51b6c28e6ecbadb14898cb9192544db6212bb0bb968196c945c9c1166f44aee6a426aa9d03da750e538cb48493a4250d129545ae5871f11646840aec5886d2721368d92a057753318b527225b3992a6ccb9188d494256821d450c694288f5d9be4227295b0ae5870b)
(br 98
(k 7 5 12 0x5c8b996d041b48aa351e0e72870b4ba64b1216af418a52c48babc485321bd1a9791b2c528815391320c20616204c62430b41d0d32369092c2449328f113459134cae65a1cf1110681172a5468b29bc1036137c2c5bc4c36890a6446c24ca424ee14373a648d44a0d3abb1aa2ed1a439135b852cb42990944a345a8909e65ab907f4e51a424712d438cdc4ae9f3196a75b6a3)
(k 8 5 12 0xb109ba58c39cc2c2be160b19cc2d328d14e85a742c58642d0225aa728daa23c42e4641abc61a8d1a10ac31871507b61a9c36d06a3216518b75388590665d0e2e06f93c841bc37c2e5a1bcb75be3e6d61aed3a891b636d3626e5790a9b0a718636a6d6a3254b2d1628d8595313684ac41367393920d5f0985a352b2526a1b64b9ec4b4dec34e8db1968998695468cb17713112538a6a432b2de0fedb4b496d36573119649cbb1d5559a9154c52b614eb0e3e12e4850aa51028d13229e5365c8c254b6cacfe53847a546588f2866f908a1a252b314eb0e16b9)))
(br 138
(br 92
(k 8 5 11 0x14b5d14e5194a8118628db6116db11136cfeb38f8c736d9628c8b2d55e9510a18aa321431528ac845a967b5d26cb44e66a50cb312f3592ac38f8bab0c47e8650d2d5995750d2d4fb6c26b2d61b1c22e865284289247e428b61aecde44cb30a597b2d2e9d091c65961968b4f91348d2e36d2b48d5e0af6d8cb36caf2ee2f672321fcd219f1938a2c6215edb45c0a69f6d9668b4085aabc63a2ecb18e8f96a16aaf0f67f8bacc32cfe63b0c8987f5991333a2d2a8d)
(br 140
(k 7 5 9 0x22ca714ab510b4d54a085b9d4e8144cf4578c722d963fd122bca30bb7395f672d42ed0639d13598e28b40a3413551b9e2639e1622d962168b16644d7622d96122bb23ec761cd4ca216e71021de421ce835199c2166773a45129d)
(br 98
(k 7 5 11 0x11f029a87095aa7c13b2d1dd6a9716221337246c757b2c226a75b94a47c48a2c73a0473c9c23edb55e86774e884a744dd438b8af84d9c48a2d1abb22e4693548cff212698993108d2762f3913a7fc245a8897fc45b627c34c5c8484393e9d8bd0c58c8c9711e459e42f8c745a3596a3)
(k 8 5 12 0x3fc9d0835192b638cb13eaf0cb9390b30cb35919657cdc6791e0feb32b8598a3479fd5e8d3c84b9469d1972b0c3b08c3638aba2c28c51a053b6173c4c4ae8a28c2ce4f1f4eb6c65845a3d5f0b84cf445d0612b6d4686a91796a344a851a7ec396a76b24bd0b0de5394615e51a0d024d057c2e128bcdc65a2232d4645d5e45c85c266e0ff672df592269587b0940a34106e75184fd66ae0de4fc9c9713e51b2c3f946e74a891acc41aec84b6cab845a8d0b41b9d029d08351845a9c459861171341a8cba106a304dc7c51b9d4f5940b567a89))))
(br 132
(br 98
(k 7 5 9 0x9f57994a3a743796e8b226a188b8f838a74774b96edb18e15539a5d5a27d5ecb16e18f35ad88731e2227c5ba74ae88d88bfdf63fcb0a2e24b477f81de4f614ecb5b626e8b8db33e4f3d0cf27e4e9765a8c908835191f2428b4e9372864863e9d26e835b89bc444792d4ea271742cad93a11f0b57d751abb)
(br 86
(k 8 5 11 0x24ea309f7d92761851bec93b2d633d08f9599624b5344d2e4448d1251edce39ea71351b3c7395e2be9d4b873093a7516c395849c52d6136cf5161033d59a76271f11e1a53659864a3c4689f9e873a5cea23512b328613e7f12ecb11f4339d5d5f0b146276260de8f28a89a5c4ba8cea1bc2ccdf1f24e3fe4a9ab9d6213ae711e2c92f4ad1fa288f2444d98e6e6f6191111295c7c3a9122c4cb37222a2a3d1a28c39cca3795c7386339c3188fd14670b57a3502bb)
(k 8 5 13 0x146cf2c42bc638da9b85cb418eafae8850af85d75622c4a367a345889a03ac2d5f5d468e71f620596cf1871f04d32d8f0b4e88113642d661f6832ce4244e6a9d32c6425efb256cb67a3e1213789bd3502bb85897a4e6d0b323e85abe9a814685dda428e26e71ce36e4e519b46d9455d8db1273daed062ec2dc2d2e28c20d9ebb6592713f7dcbc2d9474322693d5dce811115190b57888a8c85abe565845f1772f15f2b146578bba18dbb7c9d028d9ea24599368f88f0b337b1e162bd1f1367388f136a699c95d0d5f0b4689726e4bbecaf11749e6acb0a2cbd2b9f98e21c64d14c72e94524a4969713738e757a9c16e8b4e98e16e8b31c16c7b16e8b4e86763ace2649caf2c439e4e9d15f2b6589fd141cd6a2ce4e9d6dc7c39e3e166cb638418e620c73a1a3f5728a9b833de433cdc6dd864b4b57c2e7a95)))
(k 6 5 8 0x11628d32cb095c2d7209722cf225ca34cb2d8b2d087246315069965864cad861975d194c51192326f61ae6169d))))
(br 125
(br 141
(br 144
(k 7 5 11 0x4452d3a84aa2c2bd2a4b53e75b2881294954b4658c932caf4a852b2c5ccb53ead92865ab49d30e32cf0819b84b82e67f2539a06a60739b56e20d6579224889255b84d4fa3a4ea66a233c8b99ea517645cb6b714a9f02e65a972eedb110974a8cf4584183199516a54fb2eb6c5)
(br 139
(k 8 5 12 0x11ead9cc94528b744cf45a491a6f5124699197399ea542bc734f896995162bc649cc815689d1873713acb1373f93732cda32d02ad186739165784fc4457c8c9d196c939a567a39c2b4e2b93247395e39eb264a444f8b9254579cd16b592b3c39d46445aa39d3a146e7146cb073a8e6e28d973d0a312251b9e73255691d147255c84188165a7444ab4a18833fae516bb11649522222529114d8cba1a2c458a53faecc632c49536af0aea6d5e959185f27cbb26eaf17226cb2274da474329b53d1114486d32d6d3e15e88a249b4a9fd061745f8fe1fd4a15d5e2e6227b08d1c4be444fe6315a6593d969590ae34ce4da1fcaf0b996bfc5ca96ba9f0ae18c9e9fe9f6581667b3988a5546c5)
(k 6 5 10 0x1cf3722496d1c738a39b8a9cb44445764ae7a9a2c88a8e8ec50af27f392151618a4954a28747445728b3191161b3c578d3a38b70fe9f0a34fabc3fb9c5362347628215368b12536b0d9e95)))
(br 105
(k 8 5 11 0x88a0488a254f3d15a92a1249492d1e5a97c2c27526a38399bc4e9b498a161642c0db0b4793da2a4e129519615a9314e27d5acb858cb5d84aab46d14ecb3988c8dead2161a54f3b0812f849ac449a8c85d153ecb4e8cb1025accb9896b0b5c88905ba75125caec5f8b997c2c13a2cce55a25e9d44a7e5b1716e408aaa255a29e45d2a4bc4b9bd3ecb17352ebe25e9e931971913e4e50225c13b394fc5d9613e9d26283883afd1624b174fab44e88f39a55275303fa4d5a14b2d13a52a0e934588f0731123d5693a934aae61721)
(k 7 5 12 0x50c3f858d1f5951e5b27088cdc13246b564a9bd1d8aa30a3408a9b150b39abc3f82764e13b270bf92a8ce6936293f49c4dd4607f61cde4f57147110a32a6939babe7a11e4f9164dcfe9312624c92a3d62af85a544c8a34991612688cdcff4f89fcdc4aea6af09d49a5e8b6794f176810cb56d1439d769d85c849684aa4d27578972464f4899fabd9e49420ec25b86d15593a7c49cfcff51a758adb)))
(br 115
(br 89
(k 8 5 13 0x132b91323fc4bae63e5152529e4bae616950752de3e41ca185647b27a65771f14f32c2e329d097a75122b31f4f45663eff5688d23e9ea75732d036ac52a1130b15abb4085a8b546c2c4baed7216b1f2c48986f8fd5485921264b58fae45691f28d122566f11ab55ccf42c67a1972b5063f194ec9c16933ab44ec863e3fc4a8ad13d40d2e2f1f6988ca7451851c9d2f4e92f53cf51f8993713a910a799cafa5a4f3d26e69c6425ad592c86170911a1078bcec4fc4e7a23e41e564ed644be270908d51ab3314a8ac92b486aa55493a4483a26a34492b2444594f2132a74574c395a363315)
(br 74
(br 149
(k 7 5 11 0x56444abc8a8ad11e5c95a8511f1557c3c459412ba89c940feb14c87f5ca3e3629d1311e5c85cab49d30925264fe275169387b2c2251d22d9e172732dc2d4519ea2e3e2744e96111a995c89d45c7e1e29c53d662ac323a14b0b46e7a2946dac8a724e49e7a9d11f45e7b1b4485ad4c2c6634524e8fc3c9388fa4a6da9c844f5631b4c82768285030d5a1bd3a858789d90a4c93c2d72d3)
(k 8 5 12 0x34ca7196b92361a653cf48dc562709092a7e160ad93b2d3b0b62e5a66a856a4e870b2b3258790b10b9ea34518a39ba262a1a71f08b0b681698d30fe6994b519d49794b47a2e273d848b5d4485d8450cd39e85789d51cf6b230cc55ccd46299e43ca349c6299e33cc59ed66a3258dc5c13b1f23e33e4b1b61898a3f0f26245445c7e1f3b23e47d8a41e4b1b659094c51512729d122c422697313694b4ec7da6315071a615e5fa4e87250894988f2e5a61a6b98ecc61721))
(br 79
(br 105
(k 7 5 10 0x1091b4296431f13914b2147c2c2c47136845c842c6428309990a9c93c5c29d17408cb1066f24e29909c53b1922a32ca79086da19278b8a714717117b091328e4e45e37359e91a891098990910b258d9271131b9e9591132716a494db1b8f90b2173d49c9e90b93a74566171b8b90b27a9d145659392249d8586f58c9c368b58fc6e56ad)
(k 8 5 13 0x2bc4e9131713b212322bd5a90c242d537568890b6ad4e84f5129d8a81b489a5cf62e2946a93b1924aad1099a917355133d13911b095f88d26a8f8c91713a3a917194484395f091025787b36c9423d5992c5d5acf20e8b841a2633158da8c1218ca2e4e0894ecd517518a3287352260cf51c5e4f1909bc9e7a28e2ead848ff1629927a15a234ad40cf64b1318a5051f56a2c568368eac51193153a0c6c556d0516162c50c59cab64a07151c643686d67ab613351165889922c22d9ea34e88109d4ba648b62c8467856a4acf51c5e36cb))
(br 69
(k 8 5 11 0x42c85c265b25099294da22442d1b5d9941a6895d8d314b1f9d8cf10652c7e36cb0d38fa5634e16a74ec643555e3554e54c494a76aaa70b09d2e71f418a592c6d7654c95a3e47d1952c6d96c511a29c46b3e7229d130a749c539c53ad38c889a8c8d87f5391544d4644c8fa4ed38ca751227454e1e29ca9a0e1610f52c9636bb126237211270f5290f53b2d8a47d3d2172726285885cad130f27a858b0c2c93939a5cf627090cb5d8c5838c5186bb92c6d5b17)
(k 7 5 11 0x43c8498a2e4a74255aaf23629c2574b56a4e1ecb10f56885a7413998c3e16ad16a8acf54ed31320b946a4d12454c52329141846b4c464b94691546e7a83528d318a44c754e23283196538a76988acf427b0b84a4f1941a253a08729c2994f534898c1dd96174a650ccb84a4c21e935c94ed356aec3a814f4356c3c2355b1b5d8a2ab415b4b9ec4c9e850ccb9cab64b1b67846c6e2aa3)))))
(br 93
(br 109
(k 7 5 10 0x369bd0925c49499499254ae5a2252e096c26bb2511787a251aa306b62822e4218c935fcb422a8b40a3572a511fab93744c8dcac899138fa258a46c46d666f5ca740de938b8a302fca6939cd4e4a22e27288d4e4a9324b13ad8b946454d0b2512d25e4a4ad130b9ab92f2542d1c898de92c7e36ad)
(k 8 5 12 0x46c8ca368911a5c865a571b62d74848d3a984265689c453bad892844b3e570f13992c6eca4263e11fbbc251bceab44e92d2369d4488d1a70f5c931257090cb1732d92c6c92832d272b84c7d5a1969d1a632e32891255292b23e24c8bc7e32d34eae432ea614165b4d4a4ac574989d24c1d57255ca6a4a2e557a59ed26d38fab6428b12d5c898cb46d448cb1968a8cb455098ca243fae51a4b51514e658a711acb32c645186f25665a2c8dc7c9390ae53a4945664b2d1968c92d32e4b1b2570924a22e8996a3684c7d5ab3))
(br 105
(k 8 5 11 0x1359d852cd5971923211765a551a2155b25063d5e4b09212388cb8c80ff3b65c653a117a5b2c988bace64b3b56c844fd6607f56964e2849210ff3998cb4112cb08d59cb51625e8d838a512a8ba345c93b908b141d2a96a76622d49a94d29f433b92113b2772145ae5260cb350b2d3e772165a76331513a5ca4a53612294b99690915a226a5ab4da24e4b2d8b89d11249444a7d5a2953b1b2b229444d85732d9a8a514a9d14a045ae4ad49a96769716a2d452b2d3a2952d13a4aad66222e1d5171925f55568970a5255329302b92e935689699497d553a8b5cd2e431f)
(br 109
(k 8 5 14 0x93adcac9d93b52e62496572d276276774ca748989749899136b512ea5a4aa3a8c3c12f25519251cc10f2b3c8e74b659590bf24297acc965a4d45ac4c2fe5b25a8c6c4965a25c92cb5470912e038a364a4e6972b5184bc4c37892a2c928b94aa354a4ad2509550525959bc0c33992a5d5a9304e55a93928a6d2c32488ad55a554614ace656a3878a524a8991e52afc139a1cb64a4b6269709511acb628c5838568f246b2e3221e8d09756cb64aa38db3c0b942a945cafd268494b26a11256d852542c4c9288989916133132753e7313ab38dc7c26d6a13640ad58a27caea944894ac59688f93b44ef2c50b99d827d16535aa5b314e8b90a38ccdc5a91f4e5720fe8fad5098c81fd7262db51798a048f877166b998a551b15)
(br 101
(k 8 5 12 0x14a8b827c954ec859246c5437851cad9e295358f846a2c9925a2362a67d85720a34eb3c37a3e8aa7c8f84cac51a4eace3224652a6c4a91746a8c0e66f56873212ad0fe8d4aac64a254495464952a4948aa4a958ba358b1b0a35693111e4f6292513ab926315458a326249917a8d2c2364a4964228223516931922b4a39c98a4e52536d9656cf046ae62f154ac3c9691b1732d8f87324a879b41731743873498a5c85332d6292d2324ac544b6464b43fc544b54e7349b14de232b112d4c941119a093b92d74c2c509b30c3c2971324719aec551ac7)
(k 8 5 13 0x3fced8a9d2322e4954d516c78a9252b4c74b488b3c4d633151255f92e4d4d22e49ac4e221332b173259691924a6b2264b65617e23551137214bcb64b476389d4943988989c452ac58da8c1aaa326a8b0839fceeb509ad85732d0b58cc8e2a25a4be432b04bc8e131f051cee3241c8ca9c9694625c4baba8d83a2e2715639190bf56895236ba2352f2508d38cb48384ead5358cc549a9623782d4b6718c909928b58a89d24aad23227572994bc7e36b3))))))))))
(br 138
(br 140
(br 94
(br 62
(br 127
(k 7 5 11 0x970e24b82ecceb169a6c92943698f30feb54b8a1ac4971624bbbd3642cb5162243398588b4b90b73d7d4e0c792b4c9716a494ef0716999d629b091ad61622c9779a9efe4b24a6d8db528a5226b34b89db6c2c93f58b4c79bbd36771256da0612587a3cafd5d76227036382d96a1e6f744ebe44e0e42477bcdb6b34b827ebb979257b848bddb6b3166798f3338ef44ac5368d)
(br 121
(k 6 5 9 0x3f8b14192f2c5de9b1b61fd062941d48d6d8db40acdde9704090b77acd2e0feb51628312e2d52f24bbd364ac09777cf6670b53b542c96225c89a4d4a1fc4f61642c819ae669727645a0d4ec7)
(br 119
(k 7 5 11 0xbb0f761a4e43daa63a9c9390b4cc99a054a1ef1b2528d91b43c8ce722643c2d6626681129978378eb2f25e21e82f708d97c2e36b36da5c8d8c72665dc6e5e2ccc325e94a56db23e296be4a5b7237b88d1630f0a75aa3723112b78195d23648caec6e9e4b08dc8c52d2ece46ca724cf436cb189e46ebaa59ea5c6a8bb1fd1b3567a10e58c6eba2446a99c7f2375d14a0c25d2236cce448bb24a36169b)
(k 8 5 12 0x11311b5da9439a9c69863ac49794826d6a8d24a4dac44d8aecdcc758d7e4646d2314e46d2e09253ad4f6b334e5e49c39ca45764ac726e41e3611f83c6c7f5aa5c2d53d2b92115e4a9b1214a52ea7618aead447892a3e9e0c740d36b5126d3bf92c136574795d8d823c929b2bad363cf4a6aba4b85aa3d0f4da361618e8d21e63ad4948b55284907f3bb1c8d4d85aca51b4bc9426d6a12341468a52361d65eb59e8930c31ce7e9793cddb6f7))))
(br 68
(br 83
(k 7 5 10 0x1ceff899ee4d043daa8385887c2dfe1ff217989abcc619e6977bdfc5d89779890aec4ae42af7bc9c5366e4bc63c4c73c0c638576ac2dde216ef274c712f4bb55e6216c71378f9d431cba2470b25f373aabdef3d)
(br 97
(k 7 5 10 0xb327a89a748193646d2132c3fc4d6632c31cd7354fbcc09b5d1e95d2b83517c85a7e09dbdd5e068daf8352cdb643c43d2e1ad1b236754f8d4484d62ce869d89bdc2349220d7619c87a0d363dc7f20d3eef)
(br 69
(k 6 5 11 0x13a51d334fc4c16daa1336aa7e273d13a4f8e75784e9dc81890abc6aa7ceb3d0b64f85b31c81d550a6adfd0618e9f65820cfe9d2424ae4e9f89bcc26c9f909b613ae727e2644c89acceeff)
(k 8 5 12 0x9f9bcf448d1a122839ebbc9e89b909aa2bd8e1aa46dde65cf44f98e8d81bcc4d8af5d89b24e27abdb636ddef705dd5e6e18eb13544d0e7abcf5de063a7cd73d0cb63c84358a7a7d8e6ac0de733137a09a65655f24edb4b8af34ca28f357a5c4f9451aa9f3aa0c6e39d651ee1b6f3418f36585d77d045789b6995931c79a275f1e6af1fe63b6d2e24e31e82ef2269689d938599be5ef341e146a1eebb0db5ba6c127377b9b6af0f32789b34dee9f2690315781c2c4fa17130c716e574d93a3a83ac6c1d4cf0b4690b2160de5f6711e4f90b1b9d52eef1339b89f2ee3626f3381b9c4e842eae356389b0754b8978989d1d507598dbce7b09))))
(br 83
(k 6 5 9 0x2ec3564659ad42c536831de44c9af30856397642c89b9c92ac42c449c861679dfebeff1e623d5e2cc2bd4a9364bdc2d45dd7def27)
(br 69
(k 6 5 9 0x9d2268d0acc4d3a44c40d969fa089993e9d15e4fb1d03aa89d2269f18ecb25e204db3fa6c9af32264ec798cb2ecbc699cf133b816693aec4d1a274c9354354ba3f9dc40d768d4d9130939fa353eff)
(k 8 5 14 0x27c9b1624fa3434d3e34c6d9628d4dbfc27cb146819c528d4dbdc27dde34c26d5ed513ec71b703798db0db1b6ef46a6dee1361a691a6d7624c7f5994326db6ff0855d94a4f897cad2336cd34dbde4a1628316221c4d46bbc4ec4fb2d8e1963553721268d52746da3606f3999bc3789f3b87f2269d5983b91f210db3b9fc40d1e19d1ab14d8b108d9792558c2c46dfe15e4da3616b31664d9fedb7789d2169f0756da164bd0b10b4bcaf1b236ff4f8859fc3b91a3fa7c918ae7b4eacc48840d1a23616572466f10b2b9ed3a46cd31fe478ff23246ef12226e91bfc19d1b0b2167b4e926ce25ed38786dc8c7fa46d313e589dc35a364a9b7b8912dc1ae765b91a93a7c3dc3fc4d3a1eeff49d3eb30fe2c5de274851b67f276484f74890a3f8d6fe25ef71feb146a6de6b5)))))
(br 129
(br 78
(br 64
(br 98
(k 6 5 7 0x27c2ee42e70bb8596af70e75d93d9996b3716a2366b2dd17131237b899dbe7a13ef733d223dd3d33c67c2c8996f9eb9c52a7)
(br 68
(k 7 5 10 0x1330f317642e713e7fc4c3fe275526644c45b9e4239c4dcce1eb710e21d0639e664a494b9c46bfeaabb0aa1ec675be7aa70873e8a3a7713aa8e73cc39ddec310989d551a21c29dcf0f1169f4193b1863508b7fd0d92a3)
(k 8 5 14 0x2d45a8bb4d92c5a9dc2d4a727b3c4f9ce1feb55994f1318e53827c5fac9294ae87555abdc3d88b4f88b468a1a7c39acc27ce6775a82aa9dcea318673822cc3779cf3d438b320c879ecc316aff122e78983da0dee3dc5a8cf3cd067b1ee9ec2c2ce2648b9eba0cebb2dc355764b16e2ddaa1eca726cf45d89a779089e98452867c8c26bcdaa830c24cc4dc8a3be734f44d3d09bd3c8a79c8446e6f5d2d845cd44d67acf14f9a94f9dc3d06e7518b310ec305f9e877b3c77cf4b68b0efac89abbd8683a8c79889b0e0e972163cd862273583b4c518a3678872524a56af74861644cccd349ad647527a26bcdaa830ee116b729e260eeb329cbfa0f210f399cf4d629c474389d96c4713f8d8338ef359dc1c438671fa1e51c33ab33b0ea84cf59e8351b9c927d)))
(br 144
(br 69
(k 7 5 9 0x354cb2dc99b3c5cb0c3d9764787d2e54b0b08951898927475c86a9ec931229f2683dcf47d0b53a84fcccca20d4724ae54af314f0a35293e27de66b9d84f6663be9e4929ec507d249c5aae705dcd63e29e7d4d44ba175fa387987d2e672571723551e898b906b87a3e735fa58972dabcad464d041aeea12f75538e715c64ce497b6d3e76ff)
(k 8 5 14 0x872e447ac424d720f6ffa7b4c49838ae54a9713623d623cc9b42c7d2e50e0e33b05d48cf44bae4f6b50ff2b8b9324f6a7162518924484b9f4932767b5cb0c4788f25829d4af31de3bd1f0b4ee7a6f0b949897618b714e5abfe260deb10754b8de935d8093a08b4fa4916e890f653a8dceb31621d487248a30beb32ecb63fc9dae43dd3da624ca54b8bb14a5dd044ed8f33378b71df2b141a6ced6a770f33feb20e35da08b516fa09945396a71a6859ccc42e6671041cccca64972a730efa23cc91fe7b4ad6e1dca709e28d6a391223cd0b33d4e2d4726521650d1e10b52bcd06b93a83156a53bfc4dd069993d53b9e769f))
(br 154
(br 69
(k 7 5 11 0x16daa29dcef318627de6b50ff186ef4d8ef1ff4b1e6699cf3d538b54f46193d738e7538ff1ddde25cb546c9ea9cea493e8411fe87b4c5a85abfd4b395ca1c25d3e2e58628f6b16e9f2565bc6aadf599dc3dce50428f43afad5ff130822263a924fa1ec47a7ce264844a7c5293ef3419750d629cf69ea24438ff4e54a3a8754182710e3a8ec43a4c9d9618992229289f5cea3)
(k 8 5 13 0x83176f7106b11927b9245b8b144dce1bd06911de588cb44e830f29e9e85d8cf4bac5de16e932edcf331133e8f721eef4dad4439078499203a9f56eef0875c8f73e98aff5a90929e710d61ee267d73a8c20cfa9c8a32447512299ced624cc3a8f73dad49eb9d8628c8987b51a44d35b87b922770ee35475249f441ae526b3069a9441b549212683628d344e7264829dfea51625c889c6cfa8724c29dde3bde634dfe7b1a68db0c3a23c5aa82a78a724d4144e86ff878a3172538b15abfe76c708396dce30c835a893638e72781ed4f3d18eb90b5798d3538a72d4f629d9612979ad57275438c74cc41cec9d89731e125a9c56229d4331429c83a18b53d85296c91286b5389d5ee14a48924c90659dd3d248e25c9d44cdce588e79ececd61047f9dc1acea8f324324c21d4e2e70e20aa751cf3330852972755aa0d469f))
(k 8 5 11 0xd63ce868716dac9d43b8c33a87b2868763b4c4f8f60ce6b4387b0be8742a5c4ade628694d54828d12e0e7458f6b24887726e79a46ac9851ac50ee39c45bfe263fcc9212e751859b1c9b98a22ce644d313b8a737bfe86890a72ce2623d621ac3dc4c3dacc9fa6641e368b518b137873a945ca1c528679250f3310ec74b87f97da67d13e5b85b092972442cebeb57f8a724626d66678104eb434fad5ee3dca696e9f2268b62943286b506a388875ad944f986126f316aff45a35720495da1c89adc3cdde75226b11720de754996e1a6b758acc1dc930933fcb6758984920e3fcd67543a2cfa31))))
(br 70
(k 8 5 12 0x12e3bbdc8f1169b0db33e864bae426814a3ccf2eeaa36c5da2d7214633d1679176493ea944dd364dd4624426ea326c9a3b93ece1969727c4dc9ea32f8b939d16c51b611e9726dee25d9e23c8399e493e8cf5c8db17225c9b136836dd9c27db644dce8b628c424d3e26f333dd5e30d4d1722769f35cf47fc4daa08324bdc5c8bb89a1e8b0bb26d8a27af31cebb359b7335289713e6b1b61b6973e8ff13b4f9ad72cf08b4b879b6c8b4fb156a0ff67ad42d6aa23e9a20c7fcdd552d6ba7d083a6a254681)
(br 62
(br 82
(br 174
(k 7 5 11 0x16247a8c6da6c8585f63b4c6d847b6e8223c8185a5c1251e19c919ec33c8f26cb70b40a0c4990ba7bcc8d827ac51e42c58add363cd1b458f30c30b0f33d9dd2e1168f1762dd6a3cc8b51c6d06ef0b14d9160f6a31629b10b67a2ebe10ea326db631c638c72bae5a61b651de49b88b6dd942ec9e28e6f4110e7b90236d9f0b4bbfc2ed46226a3ab895a2c8388f41a8e36176a31468da066ee7)
(k 8 5 14 0x1cf5528e51d0e39cbb5196528d73391ee5385729d6a256d524d3421c8553873a9d0629c588f353b1da621473a66779333ba5d762c4971ee771622d56e2c61e5b058bfe1e592826287fb1cb6494d86a972971133cd2ec74994120c1ed2e20eb14dad5b62d4d519e25d6a44d0aef1414baae1b6cf5abfc24a9a8d91b10f339e92b4ce26e745810edb67bfcf7087779ee77087bbd363dccf478fc77aae638b96296a53ecaa096d3ccef6aa5c23c817b82e5b6409d46b1fa0c4e449505fe226771268b6a83aa0c5dccd0223645b3c9347b9d473513b41c28c7fbce973917283d5d6a47ce716242eaeef9985ccd4738b2cdd075741e9e25cf3136ef0934b892c72262edde3bc4dbfcf27718e41935779133be82a3a6863c2c9dbcc5d916ef11651849916d53cb9c5c8936a88f11e671de8b8588b28c4091649739367b21))
(k 8 5 13 0xc32162269b937249d586f7046dde874591b2825b55d38bfdb6cf26e4386f16a6c184813d83a92e5f618c31fe7b1861246dbfcea5047f3507e3bd868167a8c438b745894a2e6607945adc22e96872422050f652b8f31e6833d8ff48445a047fb3e16a708f6385727a5b46d0f26e7f8ff1fb6c8da1e774d86d9ec871fe7303b8c659a0a3d46b11464d84d946f7418b9172a31b6f74b845a049b0ff49a9e1613d28e6e53ad411ea36d9e6835884a516a773b14378ee1bcc7418c73587fa4c4387540a2410eef67ad52e2c458a0c5abfc0f2b558bbd3628e8316a2ed06811ce3cc79ad489b9e662ecb10d63f41cd40d6cf25c5b86b67a0e6a10248562ef7984cd164bcd4282b711f3b9a93b90ac5cf3d12e20d622c56a3bc5da0c4addf4f0b2b59088340d3546d5))
(k 8 5 13 0xb124c8da2c7fa9c15ea74ba4229cc70a75b87fb3d175d26897136b11861e49da5d62770ff53b3ccab510a5192e28d4e42c8db9d16c511629e6e63a42122af28e97089b0d2eb30b177a6c36d06438a740b1c26d6255d6f7bcdd6a1370b1622258ef326ee7628588f30b567a2d069726c40916c508b1de812c52e08b2dbbd3617c409860b741cd516ef51a25aa31c4eeae63c8445ae455e6e1d43ca2d72b5146146cf2964222444bcc23d1628d12e740b549b3d16510ab097452dfe2c68ef35a8f329c798a3269643cca3538f30db3ac2cb12e972b50949e431de67f9654a1e41ecf242d3409f8dd3d06f329ae726b16ba26cb10d531e661fecf53a94539e644dcec5012d629726c77a8e3cd2e4248b41a8d122c453841a459e655a86abcca71ce538cb20c73a2d9e65529766b2d))))
(br 119
(br 78
(k 8 5 12 0x7bae47f85c9ede62430b99a5c3cd0b2264230cf39aa0c678ee25d1208d5dc4c53a36f31765986b4f8871bcfb0b18863c4c5a8b589bfc52e2644c8d852a1696977fbce6b2d25e7f8ff9191b4cd7626af7619e71f051de67d028eae9bcf65e8122655c20d222c666bb06a448abccc40a0cfaa38dcd61244c0d68b51c6dfe27a58ccc8908122e7aa7162bb1624e53d0fb5d48666b385b9c4488d9ceff45821c9f998f31e7337384f9cf1b41cd612107352430b43d86cb)
(k 8 5 12 0x7f98ef3539c446d0636d5e3cc8b0b937b2c56502e785cf41652e136161e6999966b2d12d278cb5c8c72176f099aecde71266b940a341fc97cd499c7cee1234d9b62ec2e5770b298a71730b79a5c3f91e834288d858c6e66bb03dc4c91a6b1b7fa8dce7d045a468da8c8d8a5a9de69714f2ba35fe14f90a5a8512e4853d45890a5d66e705ccf50209bb1a4a25cea295173d90abe16d50c64f91a0faa726a27e16830fe9b7983fa6d863dc7ba6c3fe3691acc2353e4dcff4db6c97bce3e15f4592f79a3651d3f146cf6d88d07fa2c922c9f4164fa8585d7421467cbcc3328db19f2f30cfb35968b70b12eb6c2051b2309f9a88d40bcc2951625c458a526c84b99ea5a0e28146c2d5eb5))
(br 121
(br 109
(k 6 5 10 0x44c7fa4cb94cc968529f58e28e27d0f094188d98f1328e979fecb2668146b145891a26c7fa689f28e50e2614a519f413f1b30a166aff968ff08d4f936f78f8269627111a4d88d5cbdd5eb5)
(br 99
(k 8 5 13 0x2be57a9c538a549d5eb50834991229d02c510b2c522225aa106a314e816294a3544f8d340a949b3d16a10ac52945389720d464296a1954a5d9a893a9c13516b50bf20c9a1650ac5aecb42c4859ed4e22d4a0b5909fea71355ca944b98a25d4a779d94714e6292f52cd421d16106b16288d964490fe8b0921fd170b52d765a28c832265187fa9d2e2c506d517e2fe160f6d390a95267d1aa505fe44c7b14e2e50e27d0789a2cc92429aa0c324ff90861c4e6b3b428699f497a2628c8514a699ddff35968a52c429492d30ff1f52f1308790aba13ba086b3dbfda6b906f13eb9249339da0d260529ae5e24e0e8b13ea713e2e65e29e4224ca52e6ba971624d53e84a0d969d13e1fc44a7d26316762fca3a5f091eeb95783dae43e98a1f4c545cb4314de13aff45b2c5c8c5498b9106c557a06ba8d)
(br 144
(k 8 5 13 0x2e425e539f5fe21624eba7d5ca2c27aaf858af5989f268a72cc28d167d7f8a50ff539667d5cad439d2e518ff4589b12673a2c578e70933c8baaf45c2e7ad516a358cb0cb99b9cfe50c2de836f14ab98f94b1975d978a71cf3d12e49ae616192a30cb97a9629676d37f92b12e9312ecb093b78977fc4c93b9d6613c51a2c93ad425d960cb83c9c7728e8228e66491169989da5d6a25c39d4e834cc9265097b79fe1ee4bdbe8689093898660fc751c56a20ecb13b8f99743282934bae53e9d)
(k 7 5 14 0x3dc9b4b4af25a52d0241c3b9371b1cea33eb5489883106778d8b539d4607f3e92e937ba74294c57f85be12e71964cd2f2f096ad5063fd4e10639628d34484bccc4bbfd728716a2d52f8dc4c4191220ce2424d33b92620c45933849c5cea314a226834996b1c63ef74ea7c5192f4e8935cabe2045ca349690946b555e3541465c96d6a69a74b58c52e54a3dd262fc57c24579eeb91462d58b1340a353f2b))))
(br 123
(k 8 5 11 0x2bcb509b858af28d8a8d095b4e3e42c85c2442e42b949a74469214d44dad58648cff27c4d5234d9214d53ac38f8aea3491a8d5e29c8d2e43fc7fc7da62fc124ff21859f48588184885c857244c3fe3ed33ea7526c7046d2e4fcf48d3a88d2365f20c4bae4ee242910750feb995a355e3fc9a92f26b239e9d441a46485fe173434f9dc898979a9215c85f1fc42e42973ea4d3ab3085c85353e846a7c4690f4dad49a9352469b5aa963e2349b8815989726cb99e8810feb946ad55edb)
(br 109
(k 7 5 11 0x92cb52e0fa7723526b110a1bd1a9f12d4b93732d1aa30bf3896513fa6a051a4d465c4c23e8146ae5160b1d9677210bf1739d9dca3a6d044581dd8e28697519165b5d3ea9428d62146b1298cf4689b1fc6787d234fe77a68b38f9612db4713e850fa42ac33f0738d93644ca1a8f1b3b877628b31728b26c2cd1a3f98a166873ea5c635d03ba6cca22c226cf3da5ca1a6c9d9722948722cb6a33ecd65ab5)
(br 99
(k 8 5 13 0x8d25e3192548d4a852425741f51b139688d13f8d936d517257562354b9918b11168d89a74eeb310e4f853cb735574484fab95295d1121139aa94b13edfc25e6b4595d43ae42275d4387d589dd3ad30d34e8a50bf359ecfa09d52e260fa9d0a396cfac58dd746a8a53895d162c529ea53e91329ed33bcd65aa30fa468b12e53a0d4a517e8114b21858909c49295d28e42165367d0b128cfa504a0c8445d75729d698506af210fa42d4b5d14e3e9215290b0fabcd053a97276316ba8d89a4c0e35d96889194aa93ba7c8497a8627e275d4e862c944ea2d1acb)
(k 8 5 11 0x14eb504ba952609752a4c5196a59c85db54b3b09da9546e78989b13b4993b10724a4d72a5699f44982e63e930e224d72cb093388535c8a524d973b698d306b5ca4e1612e8516aa0ceccb14650676e789a7434d4a25ca36291b172899dc89b9c89835a2d46cb16a44b4d3a39cb542c39d16cb038a2eead390a7c25e518a39ca3424d1b4d4085d176176978d8fe14e89b9d467d9aa4213f1329c6a8fa469dd6a11aa326e9b0fab114628d374da048d9965c91b1f48d8be659dd6246c45b4c910d596ad62644c6a8bb3ec8c29f2d2829bb9cfad313e27e5ab551cd4899134b8b52241633b899f5a62dc458fa935c88b14e899f4b1058b9cfad3226b551c853ab3))))))))
(br 92
(br 121
(br 90
(k 8 5 15 0x22227d4b210858b32152a9c950a74b93d27a1c4bfaa857a233d25755519294bbdc42a3e2a2852be56a740955504429ac20d3ec54a82067f4b13e429214acac5faa31f10718a95c0c91c7d020af40b152b6116c74438bf52818606873154623f031666b4b84ce170314a3d842b55160f703103a59a68b439944bd4b458222d3459a412da68543cad4e7d05b12a8191f8989f959adee20c4a8810f740abc8b9b694c0e969f62a344f86da7e7a505358388b48e5613e21ca59a88ba96434b12a1b69f9ed044aa4228e52c867a91bbc5389a933a3d2cbe2b24acfca3a46ef43841c2da2e6aa54fcae06167231039ed0451cdb9e883b0da72106f22e1bcc3416184f106614fa563e9d)
(k 8 5 16 0x2824fe771f07b1de63cf54ea52063fca789941196a927f3b8fa747791f99863a4ca92ccfa15f3d13d57cccc78ba3456dfe1ee3d8f73491a0957f9dd26c74867629eff658ff4860612143a2c85a8295117031264cc5067f2143b2e0e0a349a6640d861474b27cfc65cbc42d2aa7849bde766f959413dc4fd2b33282126ffaac863e28c3da4c3d8a7df6168b049c861614e83a7b218f90712653c2e567d07b21cca4ac38a5721aa9314bd5212f9a87b0cb99e4642652075545a7422c1ad2ea94e822cd6a90209bd8e9549a354ad30fa20dee095859f44b92a8d498a32564688da0a7daabf))
(br 119
(br 90
(k 8 5 14 0x12d26b1113d6a895a0832a7d2d4e93588b3c2352a9093e12e635854eff081ac95990811a7915940c3edb39a792d9590f13b4f9884ad044794a25c8f40a374b9ec2c23e89ccc96a76364bc2563f237b82bed66b09d45bfc46d0f23818af4b49ccdc206725789d98d3c11af708d63d7e22234204ea9f0813ca1e061d44a91a3f57cf616b3222439394444e8faa0c8e06053a1e9f0309d43829e9f03a5a2c13a7f22287628a54d6671b7fa8c12385c44fe08f2552d2359f0311f46bdd3e3dd462471f0459d5399a92b1470f91c0d3ac325a1fc21def1f1fe4d65a9d59833a355e4b44588d4b4eaaf1615063645bfc5844090e52cff3d5991161bdd3e1354c65a770256473d88bdd46db)
(k 8 5 11 0x7522481d742a517659868f1118591b47ccb20632cff5d4eaccaf0f25d9610a53ea8c2349d8dacc4683d964aa9053552aedfe08b2269d06b65a9666a98581fc6b46b5418a871033b9ecfaa303db14fa16762d04a7829495accf6cf3385b2e469715228cb710343b541970bb6a94fa1eccb010a65d3d4b6d3e92121d3b0b4b825cde12ef75d857c0d170b197171135d95edb2222073345845f1e871b68b4eb0d1b0f))
(br 123
(br 109
(k 8 5 13 0x2a46f08f9dd4b2530c47d4a2bc88a0c934691f4748e8a5a4c8fc853a83037a4e0e24d2a8da09070d641e828d61c3c4863e11a4388795c7c3aa75661dc2ccfe8d5782ce628d0ee4863e598531dc8f9ae0623487a196c4851f619bc378d28f92123686832064fe3e4f55925f1f5991f2530341d2c10e364f4c315159c6cd6206c328881a0c8fd8687374f820c43e626140895a545b1d0ee50d37439f42968295895b0a7546b5)
(br 97
(k 7 5 12 0x1319db4c4e9074453eb512e10749d051a25c1dd768d91835a4c5993b0653fc7d532327687a5c9d91f1273b63b4d3a1079da7c12e35c8e96b35acfc87849aec47d7623ed39ed053a28c496230b13a2765e518774dd3f3b5ac84ab88fb1da623647c954ea1c8da0e2349612c4c4a681a5840d7e6e9f2629b83ba549ecdd3ea31294091b41cfa4c59e0d27d4ea5d6b03)
(k 8 5 11 0x2cd0312653c8459a062cd8e378b3166c717659cae4a8d24a958a09419087d25d273b5183ba9453d4a49a745289346cfc4695f2b5dc3c5d8bb46895a54bb126a33e9aabf12f2054e4ec38a4c41d272b46849c7d2b10e51a5613642a920e95895a4e76242938fb1c85907a092b4f4439274341d8f033e897cec276938fc84858ff4392147485a548e9dd2648451b1c63a1c42d2a13b90c7cee93a09f443a9d3ad313e0af9ba7e5646c4f54b3b21cff0ffb0cdd23818a30889bd1e09d37a3d1a43b1c42d0e2168753c0da640c3fa3eff23e1852a27e7fc0c9092b1f3e89546a1c9087fa174381897a16812c3439b8acc0c11b598192c3fa3a81a5a7d66b5)))
(br 70
(k 8 5 12 0x32c5986969a1c24da634c43c8cee5fc946997f071a6598a5498204feb35a81a7553ba75171317669832d1349c3c5d821e628587b4d1624d231161028b3588b24d2a12a8b43b4d8e227232d40b7132549d5ab1d673f0d3838a1cc49f52c598895daa50e1170f082b316641d26d34a84aa4c2a54abb5fc5c5a90f29654ccd0e22cb54a88b48c1f469a2d534b1165aa563e554b0cccb0a2c274eeb589c0c24c49ccd766382a526266954944592b6189829927170bb899268b98a9444a761e21f132fc4e8be9f28212b6199acd6adb)
(br 78
(k 8 5 12 0x11310e89c3c89845a1e9e486169311390aec4d66620f1349acc2164acc69e0ef3b4844b5072da2f1b10e459133bc0d462548b91b8f935969fd6625b13023c7c952dc0cb318e113abd7c51c3c5989dc3d4773988b38f9dc2566228e97076dad45666a4bcb59091f42c24d8e32cb590d2e0e22c4a58e97a1c4a832e5e8763dcc8b89309345aee431faa87b28ca90de1bca383a2c3b91b1ee2e02b411532d26a909218b8699999516b724245d962a65a87095a18951968783a4e62d3)
(k 8 5 13 0x51d3e635d2626aaa46290317ec713e5f9e431528f448449b6cd624b2114adb10f2d89831d26a303b926a36391348e424b43dc4e06a520624d66d54b90b2424858f2518e40d2e4843dc7c9a997614599447cfe2424aa1d27076988791ecf08ba1d5244d1f11f89a15b6bb07b5185924a7b42d8e4948f8c6bb061a8b1db6930a38bb557e12a21d4f1f0fed319e1fd16db11342d2e21d4eb3266314bf8ba42266879ddb61ab210ef03898a0b6d1183a8d6a7d))))))
(br 98
(br 129
(br 90
(k 8 5 13 0x73a345388f12a8d51896cc536ff09511a9692b234b773a2d5e4c5230f646cb54620c46a55371b03cc2c9acb6362c49a962b709d9aa7d461b73f09fc8d2a15e4fd2e564d63f1b12a3bd4e41d3ec77989f13a3c87906b4fc4e368b73ce44f52a1deb70d64f5de9f9a91d256c23bd1e07d22d9f35046abc9f95bce367f9473bd1f1fe590c79589f89cd65a16e95136c716f1f9190b4d4ff16e27a8d4a83fcf69d1fe8d4fa8e6f091624f87725ca326c4dc954da366215f3f1474b41de627c1ed4e2ae6f296a79085b8ee794a8b728f21838959890f27c8d89a2dcf29)
(k 8 5 13 0xa33dd8e0a32bce2f3ae8af15e7ba8d2b09063c5ea31f0a399bbc538b18f8898988994a12252a514a46a8c2347751bfc2c852cccf30b77894a94658a73d9339ba8c31e72a7c7e46971624ccbb1315289546a2e16094a2dab335b8a316e79117468a789ca5ff0f15e5386accc2566731418579629f0b13993a9512a12a5b5b9f41214fc2e63171024b69e9ea261e50f1033712a2059f2995a9d2629c6a8d50af46a04f33301de572913a89aa91727aa527aa73cc857627caf2729d252234819988d4891b5288112967cad4e1075d29c1bd3952cce7a7900cf4ebbca795ca6aa27ad53cc8420f335b84eadd12469072668d29d1b0a75ba3cf2950891e44e89d7793f335b93d53c4d16e7))
(br 121
(br 115
(k 7 5 10 0x11b23689162538459cd5f2911b11b969667246d1244452d6a8d949394a42d4998899ea2d3b079aa7c12a9f29c4ec1cfe244a724c8d8adafe668327c94906955789f1334092a83abc4ad5e27b3388a9d171723616b1b43822d5e53ca52a1134f6725294e8b12a4cd3d2f82054b3d11a9545abe16ef)
(br 95
(k 8 5 13 0x26c98849a241e6aaae8938eca6b6af09b9996a2d446824d1146a8e662bc94c456b673989b46c469262168324d02af08d88a8e2e9525a42494cb66a2d5357b896cc4424898ecd44452aa588d46e5b2b51a7c889114c65211fa0894ad65a9f14a7f8db6c428a50d68d518519f44ccde952765193b27733469c526424af09f5acec2d47d4d6132d2161dd5e0d68d4f896a448d519094b427d6b3b38d6c4a509ab88bd54662d6769595894c7437837ca5128d988a514aa316a8513d9d94684a4e26c7)
(k 8 5 12 0x18f290ff63895bdd36b122677a2218e77c452aa3109958a377abc1cd5e7b8732dc22ce6afa59112731f13a2be0e8fa2c47d4e12a8d57a062e47c44e5a8fa7447e661a4ff7ba6c94a224bc4a44e9c4d27f95a8db61169d24e21d16a72162c4958d89508bc6d2a8d45abc7f88d5784aa3622a3779390d684826b09778db899a50f2d10aa712a41c45a551aaf6388d095ae91b77abc9e8c70db38ca60f3b2731f2724251a2524acac46a16ef10b9ca53735784193928d3d9ac4e774b1614d4599c82349aa76566b26a7fbbe1294cb53eb5)))
(br 119
(k 8 5 11 0x42484c440ee9d8494b2d09acb53ab7096896cf5173927a11a9ec7e964d499bfe5b095aa7c6d95e1fe9aca54a14a2223dd5e8146c2e1e04ea051b33236224a546c2dcebb15e2bc94a96165744aabcae95d4ce5257a5cff9184aa5c52aec9293e5dbfdce2bc2351eb11454cc834aa961ecb10e4687b1128d0fa295b6777f87b14a7719e35a346392acb07b1dc8d88bde4610e46bfc45c2567b118d81ddff2d6dc256a36e1ea3)
(k 8 5 11 0x2fc4c5270b12987b2c2feba17f414441468d87b2d2b171366581a56b352965f95924b1796c6ccb51a7c12d7e46925908b516a96cc496c9498a4b214d84965a972828892596afc225262251a0fa935fc4d4628c8992b2365b1c92a26948a1a6e1211aa304da54fa968b1126929f52f298784d92625424d2b094691b4a44cd4392c265ab1126494eea55f84b6224b5353b896c96129724a8f92989884a34234e2263333bcb4e69f1253192e4a484c7c31c9bac4fa5751b2599a6c4d89f3b88d88884c965aa35ab6c2253e2d4468e6af27e5610957afc84ad457884a351192c8d8e27c27e560fabf63c6d465d89b0f2a521252aec88a8c9ca22971469ca4b0f1464451f84ad5b6f7))))
(br 146
(br 123
(br 62
(k 8 5 12 0x31c28d2a7917651aa47791b6d8db4454697090c4463a4e161363bd0651aa5762529347db70f0ae6391111f21536bb222a354afc7f885cdc889119fbfd524ec8faa58ed315d4da3e30e1e2fc61c7c908a346a4d8ed51de6d89b30c2c5b6ff90842d2e6d8db51a043bc91966db8f84dbbcdb88a561231c3488138b6c4d89b6dc4652b5061b1d520a963b6e5610eb34d8c31869b11b6dd642ca452e0ef5d87f61aa41b68f5d92141d8679054cfd86295763bc9f9ff234d9071869b6da5e1e4ac91c244244bca43fc8d36db09b0d248ec33f94b0c1c425edb4d95e524a63642d237facd6a14a21d522d6c28f2762d5364ecb1242a99fbfca0893618b18486b23c9b54b1da6bd)
(k 8 5 12 0x1de790b594835ad612810c71aa930c718eb35a86abbcc791abe5231e135d0b357843acc48891949a536137291b6798783d8a7c7d1ab312395840cad6626db7295a83da569f0ee95acc48d479c81853ba3a36529b69af442c8fb4d52217375a84db6c28ddf291a65190b498c710763b4cdea9051966af9586d9fe1b6af0978f9ac8f99c52511a636d5e7184ad51a36cc350461a82d31264ad66186774b849b6cc38792141da6791b627da6136612164fa86715a859cac6d9870f20ed3186698c37793cf32928a6385995f5d9584f98483cada60c326e1634e573729a26e1694d2c1658e4ae8a30ec3235ac257a95))
(br 119
(br 74
(k 7 5 12 0x18e51b2ce70af31c9992263a5d962564db2c1968354a361e73c2c47cfa14659a34a70fa39c87c451b0b3c89b944738e74dc412174f1dc9ba69f436cc3288e210423d863fd46513fa3612b50e736cee253234d8af8c39bcf49712e36c95d5d6a9b11b918af44cdb959e4186571b72b3cca6160fec3088a6c61ac66e29c1cd370ba5ad612bd)
(k 8 5 12 0x36d2b574b29f354a512925aff426ba16adb28cbb40a346d853ccd760db9cad5360fe9f1b72b1621067f6da6c738bb1b70f3c89f2469b46ca616bd18e6d8a77389bcbd6a36c46ca0b6d6aa32b20bd96c6d66097295cf335d8a339d974f0a3969590b16dad6664ccb30b199c7c5eb2e469b7f8618c36394f87a3495a9c5998ea08a71fe1fd0eb3a7a5c17a4f4acd2dce9759b549e98e2f499b9c2ccf49bb6d2eb50bb658cb0f2bd94894aec47867d3d2ecb54a946394b4e431e66a50875e82a652a565c8d2e36cb10bd94a961e2942ccb51108fa58c74dc47d2e12bd5aa6e167d))
(br 62
(k 8 5 14 0x13b0a32c646e712a4450e44d4eb51362b8cb17607e5b41d46b146826d9ea34b8a3222bb69aa4439622dc58acdaa25c28cb2a59c8a3146bb43c51b4d53212764ec813557643d962fcae997230b35acb636234b115d3c963592424a88d146b154a95a7172422c5a6254b15a889946a5968cb2d65247cb58484bb4c9b28d52c710763863ac50f14ee76590910b5a853b9d173346c8990790a5d6639c22c8d318b1498972c4a74f5d843aecb143c21daa48616b51239f8b390a5d3614a97097962a9aca122429729d3c4b92619693589dc9ca7e4febe4e4ac95945cceab07054c5c9515321b293b27f3397846a42bb11b9d92343c35d9e5b3f58a6da6bd1361629b8790f226214c6bf1964b84aa4d7f29528a326c51ac49b937ae95d888b30fe9713358a6d7b2905ea6c1fe7e9796c256adb)
(k 8 5 11 0x13e36ca74d964d5051a72c70fedb64a94848f4192bf8b856592b56d92922852b6c45a4c8494abb40a3452849b4d3e1928d88d1627769a7d662d40ff335989fb9d774f5392f2c50f121858879fdb6b51212c6724bcb194b4c4cdb653b2536bd0cb588659461bd26a96389b17ea90a926e1e8b6d845946cb246931a634c9f5d8b859b1c519671722227ceedb0db38ac41ddb6cf5a829e4643d26cb09ba7d262129358b4c87909588e743cae212b113e425624fec3336990f6d9dc4cd662cebe21645acdce51d3f18e1e516234b189d549f94785d7da7070db9988d46c9727f33918b50db5a9661e1b7332467712185a9d921334fa4c84a52b169a6d7a95))))
(br 152
(br 74
(br 90
(k 8 5 12 0x43c19a1e9b85af43f84dd2e0eff23a2f51dab88d11dabca59e11acf103167114692b5ec2dde4acaac0c679666195f571b71d7b8cf1b639d4641d667f16653af5fe791468895728c51c6d9e45c6d9dc698db5191f59c1c51b3c34c46ace0e41c4db6cee23eb32069b53af469957175b634ca383a75fe4443c96c1e51a88cf434d0a1e48729cb71d09fc0e5221c6dc7ede059d2d0f031419ec7e361bd5d4753d888ec9d87fd5e262ce1644440a8c8facdb667097819119e9130b7034ed0deec9)
(br 78
(k 8 5 14 0x7f98689196116505b6ff81986a9216152db042aa562c37ba0c8194632c83b1c50607430b718f03aa9352dc29d8e518f683174488ecfcc71262de3e81d544b96e2dcde65548c328e29e768913b43e8221ec332aa5ee058a6de75511f42ebe8b2aa85a2e2dc8715293a0c1c9fa2e27d0750c4ed3f1744809b379dd626554ccdfed30d326c4f9ce2e40ccb538cb44c27c9b378b745c0c5487327e2e1ed3345b4c9632c37a6c99a068b0734da059e136b70d3549bc4cc6590f8195d528b3b89f14e7b14e81518931270f0d33bb1c4b946c318630c7fa8e06a77b8858774b83f8bb3b4d9bc0de9b26627e81974ae772d90b3fa2c4387563853e066f2588f9be4ec315f459071dc839fc45a268240d86b71293dcff3f87b40d8ea720629cc340a8de6c9)
(br 94
(k 8 5 11 0xaf15c58c3c8f07b5389f3983ca9d1f5746c479061ce6607399b2e1639c1e54ec314e948799cc2e1eef23630c4f9cc85c6c29e85a7d12c7699330fe73057448b7999113fc6c24cde4590b0f74f14a42e234553b1d92f30a74490b12677196a73c91746881883a3666b30b34485bca41bd67593ca2dce2dc931120deb33cc1c50ebe2360f170b13cd12253070c2b307f1da7c4f8ee9fdc4f226d1b3369873a5c4bcec34cc79da7c889fc16c4da1446da67f4fc5c52899d545bd7d668b0c7798f39990e42d2f88a9d92ff)
(k 7 5 10 0x34dcea91a640dcf411eec9081d06361eea9698f31e71b64934779e636cef7f8570a3778e7799fc819a687548d3126ff3bc41c49b258e3be1f0312624de617e561970f778cf18e9ea4e07333791b1ceef136518fe4e52632469a064faebfc126c92fbce2e1e614640d9ee78d89312641cc26720ea37faa4778739376d1267b7f9e5168d))))
(br 94
(k 8 5 11 0x30c871533726e7314e5045b9e5168f22622cae1528b47c1c61c6c222c38792b2048f46dce1aa8db9c1e686589b70f85bbc6a863c0e9689863c0eb2266a90a799b55ce1c41cd9611439937122744fc2ef3450fe42e671b06f0de833589358b1da6226a718e31db61161e54b53cf617451025993a4bd371b64bcc52d5244dce39c6db26aa297551a6e712138d7e9e36c235364fb24a191b32e0ed38b94b484739931314b64bcd4e16e42d4e2268b2969f698b729c9f73869a7c59abb1336d1a1b69b1370ded33ca7c88936a76493436c6da268b64849c4e0e14ec979d5666ff)
(k 8 5 12 0x7f8ff4facc379963bd1379845c4dfea918610f43858db29c47dde11a51ced8e10754c7db6c37b881976871528d7fc3c459526588148465a5aa985821e9ec781887d643cc619e685aa58f0314e31d522165e2a49ea9c9a86963b0e873b7b8b72ba96d0c21d97072761465f277139fa2e276f390ccdfed313645881a052f5390309f22b2c40d02a714e2372d899968b5181ed4634e3e0ff51d0e06a77b83d902c32268b081b0d0245adc3fe0628ccb4583fd470363a9de6c9079cfdfe152f310f0b778a0a9c1768d9fb0c2758630ca346b1c5d8a946bfc27442d528d61bbe1e234f70de4b62ef35f846dac236a37793f46bfc236661163be5aa785bcdced5)))
(br 74
(br 119
(br 115
(k 7 5 13 0x14b1b2468dc0c48d33a29338dc2c506068d9034ea243f84eccd2e598a305ba37232da7606a90f33f88fa2d6a2dc22eb317045dad6b359985aa272f16a1471341c9c5e8c3379554093fa68cb22eb24bd6f3309d93a3ec247c458656585a91b598589d32e5f33a291713acb40c59c2e6e2d44188b5b85b22d5ef32824d666cb1164ea8e3709)
(k 8 5 12 0x2b3413ac2c549b6136b11970b999bc294f218ea5549f4217334e8a7c0c4daf58e3cc529670ba2a9c42e3615e888c728e063354917204af11b63d64579e57a8d0b12e937246335e83eac48dc2d3712b6393f8d8fb2381846d9f0308d579162bd238d8af9bc2c2f63623485d148899f1b91d64f213f1b0b22351e11f178dd8405d5ecd6f2234bda28a694d5ea7447c5ec217a3e8af93a174d2c3412f3358dd2c589798588bc6c2753ea30a24ccb6c32f8a3206c3206b15bcde12b5))
(br 123
(k 8 5 11 0x272bd0f64de824e49d61c7c28cc75493961a3428e82bf18626b1fa0837b0d7a2061bc9363d0424e7623ec31869390a755225ec747c4fa3a47497a7e3ea72421e57ac39c88108946a7e12d30db9d89f5e8f336e3e2173706f25cb29f093548db51a7612212bd2131d12113ec75ec4c24c97a7da60f69d79c7d4e1d455d1b3f9211219d96d4f1f61b249aa8a6382367f839642cc83210a236c69c4cb3515ea222d66db1ca5cdc95c6c95a466994b46d86134418fe590bd40acdb7511a626f3511a9a94341b6c978a0a7686d34f8c34852f3b8f8b0c9c2beee9a961a3cac296bd79a6a47e064d44f89f51d1c57cbe5623e958fec76d97e12b5)
(br 121
(k 8 5 12 0xa72f464c2c1cf33acc7c0ff17212b55f8a52d44dabf1f698bd2970973c1c84a3e52cbd2b30b14b5787f84c1c45c7d6a731ceb0881b4c13f0751b9c3f996b2257791074ae7f61504a0941476c223b6195c0c5a8b73f95b978acd5422e7fb7d066689b9e124fd0b1229f8c326a7b958812831f0359fd6ee70e75b9bc4d92e73996c383dbd929d11d11a5fa3b3f848af0fa64913117384aec34b3245a93ee789869d063f1b2062970720eaf20f035a89fb4cbf44c5f90317b0769d651244c58a22bf081d7d0726b4e1214ebd14a1fd7b0b2462350bafc445e8bf85c4c24d4a0b2975a91161c1d92c7)
(k 7 5 10 0x25684ad4bc88b99909a390923a8fab93316e45ad437aa437a260e44c4cd175913ea32564fe66a914183c26c29d081ab86f45d3a24ca304d642a0d5cb69d54a133710b458af16e458b758c256a07584a740eb094f8a967c4d471b))))
(br 106
(k 8 5 12 0x40c5193f54b0cf31034d9115190b28c858eac354bbc3ccacc2dde0a75e952f70bd5393379881a66bcaf4174b6a901bc0cb60eb035eaccdeef91a5c8ba265194125a4fcceb25049f7bafc22e6641c52e6b41040ccdde13f3383d65e60f28b01e5169f8dd041bd522353e1169f116ef04e9169f89de6824b44ed6c6f2164588b5bbbc9d8b7cecb617a7945a7eb3332824583ca2d1e16f41133a0933ac9f42a65a1355bd06668b77a8e06e7)
(br 78
(k 8 5 13 0x45c4c9589f8996c10707359762dd164fc89d5cb7c1cb73314b839414d66f2111e475212434113e8d83a8c0b783b4c2dd1614eb759851c5d3ee7a08c76488191b0911f8b8e736eb2c9161849550219681b4c4f96ee716e39e16c9908db4b42dc8d44dcf0914ec95ebcc9da3e44c31d53414693b48427cca4ec1ca4303a0de44ae3e8197a32d65a628c1ec4d67616da69f8f97aa764bdc1975985843cb48b943618619ccca8d91979236468a932d64438811771bacc2c4be26518bd05d2062757102a341842e2643aa4bd10f3599c25ceef)
(k 8 5 11 0x7945cac4ecbccaeaf3708f5483a9e53f1b1a66491f3984f9e481a0d138d853ab32310b4b93ed30938388b44d4ec963bcc9b847cde26226c718e31e26c34693727c31c6a42c9788e7b0ea735992b1cc3db1de6a764824c6fa091ac7136b307f63a7da6f718630cd646c57bdc57de5364dc9998ef32130b0af29d1e4cc8d6388d2066f29cea266791338d98f4111b3cac431e068dacc8d2e216cb1764793f37084aa4fe2127f5781d52e2ed1b0999c6dceef)))))))))
(br 142
(br 123
(br 90
(br 129
(br 106
(k 5 5 6 0x1029705b253077da7c1f6814f8949852ec311b4f88748e5608195a7df6a3)
(br 62
(k 8 5 13 0x4b94e1448994f3b4eb2431d62591092c8c74a4f33d246948a34086f11f4088fa06c3291027d8b3206aab0c249d882206261468733e562aa6f9093f84d253aad04ea8c8d98e9b19e63913909669223ec784b140f73f4b94621cf327e3d984a31e6a717a579489b638589675d147350de4d8b1439b48fa260a9d7696c39fa053b190db12e21d47070b343cac21d665384393ac34b93e7e0d6c309761a04a084bb0ed3230754eb6e3e2748da5d9eb919e46485a9da612acf5189fc8c8cc2c5e9c5368f)
(br 183
(br 71
(k 6 5 11 0x98a320b9164725f2233b7d9354391967a8c071536d33b1699d93b3dab4848a0a9b3b9e89dca4949ed5a514f94914995c6488cc616d321642ce29b)
(br 92
(k 6 5 10 0x186a315e67a0c518a36d99e77028e56812568da345e3ecc636cee1b7491b63ba548d9f68112a40dd4a29f0b383859cac296c32d9a73f7994f13e5b12a4f83ba7cb7418d92b4fd4687)
(k 8 5 14 0x36c9f26c27d4653a049a8f333eaa9d01d4b69f4391b07146cb675252293576495346e26611923ed13526525109dca42d9d4349f7134fa8c3d946a74081c444da65f3d93c3b9b64a6361c5e65b01dce29f2dacca70ee464e2a314628d0228ebe1ec9b113948810ee125ba589b20632874eab42433d4fa9613e9b574b5a6b4b638519368d26a8ca0d3a0fb4fc8cbccf641a7c41a9d02c507db6d5e6789885068f699e9e4a587dc6cee83ca4848c9a4857c1e62243499e87913efb8d81c9c479262611e6a794a048f85987b538d6f395b1c388a59f64f03dcacb6398486990720f3116d868164a74be1e6c75046795f0f74b5753f1313d4fa523253afb2363147dca4f2648794a494a8253ed35712cc67695)))
(k 6 5 9 0x46c0f69d2fc243da765388767ca44e89da0447d3a478cf2568fb252b6194ab412a7b0f64db1c4da3e12c527a1023ba5652a093d296aa90e36d9e95506d2b9))))
(br 109
(br 92
(k 5 5 7 0xfe88acc18e4eb7abc47d669d21649e229f03f87f3ecee0e1dcafb784f8ef074464ea3)
(br 62
(k 7 5 10 0x2743c830af6521850247d3ab31624ed333b849296b3133929857a4bc9fd748f89faf4ff330f20ef2992877092bd8cb0d8e14930c7c599dd3a9b09d0be778391b8888cc444a8be77b783fa742553a772331193a8c17b259493d4648ccdc5e9193ccc329408b30c383ced3a97)
(k 8 5 12 0x1290c784b144b93a25c389371f94ab4103512233d6484bd4cc7276124ac84a4f1f94a544f9360af27c57a8ceb554094b29221e531b11b619197983b985468110f8f90f2ccee9d5688ca0c8c91984936f310fa493aa3628fb21626d7b0f21e28d3f8393743d8f451464448f96e627912e67851c3d3ac924e0b7518f84b97cb35e898abe1625cbd87ca49592b57842a04c72f88508383a5e1f094adbc4d8a34084d92f299283ba8c4291a1dd3a9b6288109b8f90f1c4ee9d5681fc6159af43c884cac92c1d7a14b839863e0b26151a0428d929d07f41b1d2a67)))
(br 89
(k 8 5 13 0x27f4b42c24abd3c85ec1e531b17a27cb617f1f898a715e7904cabe161d53ebf0ea3e86319d2a3d938f302d9ee3e85a7c988674c863216670ce99a493194a545191f4a9f4c247cbd0949852b1b14e2bd7b0b4ba0448c9a9871f4d82df49a5b0c5fc4420de6af4ab1c1f6464f89f10267212955e9090d235a124a626ad1f44b8ad526269a97e3e9d09fa089f9587f27e264aca493e1047735c4e3e25c9f08ca7c418d697b7c2d5e2328fc9c3e8d653a5e22b9)
(br 94
(k 7 5 10 0x9b14e11a9d43d366714e18458c64a3ca5372504fe521e6498cb0d2e46c48e16592468d92358d7458c243786f61ca426f5d5898e06f24b0e53194d9f41e5099e88986f8393f4913a27458c9427df73db7c241852e524de3e87da3ca5864248f06f308c94ea7da6246c713b0907da3ca53695)
(br 99
(k 7 5 12 0xaf4244f89d2154e3ec64a589f2767613e4eced7211b4cafc0d2bf2566a88a7e262be328311e4e94e11f8ca74fa07b919dc1ad925c87d29c6b13e4c98430ac692854ab4c216995c85b2233d0f644e36774a9112222b2e53ec30aeb14af308aec650a12aaf099628496bac531a164642487a1c9f109439f5a64a48590f21f119ddbc3c929928aec8c1dc93358c9f5869b)
(k 8 5 13 0x1271026497297081186b94b96c838b17da26162fb9389b3ec5cb0d2e770b17984c8410e57219eb94bd44b1619368511b4d9462c5e6af14e047c250aa76993621267abd472b20e46cd5618ad0d2bf1ab0717f197991923c47c25a631434e9630d3d34ea3490c38db24a5c64519a620d8a34d1ebf3562634c4d8c38da17070d356955888504c38d9e73b173114b8ad30d0b130ee28d5a1dc51ab59215a8526e2234c46d2a5c8b956c457efb90842c24126122befa8125e2162735216355e69b1373eede11b5353b7d9dc7dabe4ea31921be4a0c640a144793a849dd2a26c40a3e23d0a5b212929dd5a49451ab4b15fb4e569f))))))
(br 98
(br 109
(k 7 5 12 0x28e1295047c1e12971362ed4628c951e85cced03ae909147074b9f49d9620236831f41a75764949d13abb4b94527299ab5360fb2511e9707d589e488a35470f1252ba23f452490358a6c1bc7f5ca7c81a8d1a1fc92897a4a7510928a15629f1124962281a8d0626711267372122b484a06b111885a0a3c814bc645693a4dcb14d8959fc41921819448188397dbd3e27c0f68d88d14b92062129f46a7546fb)
(k 8 5 11 0x899ec3d87941e169b05cb3d5e4cc8d937b3a77234d91151bec2bd3651842c39c255e9b084bcce6a35f8cf067b5457afebb2328df72b089d2de695840a6a06f95c24e6f311b44e764dc99c8622a35f8a3113aa83d2a62e65f5588c85f69f01ce128d578af9984461e27d7f390734648788c4d464247d14627d0719089a55065788908a8d1f4234fa4cce546bf79b1c848bb18e9b28cfa41c5d8f71f4b89d27c4d93aa7b1c5d9364f9231724563d744da668113627d469708f136f333c99a7cb614f5d14f3327e1613f5d0ef3513648d76814ea0e320b16aa6c408deaf0955895ecf146222a34844451b9091151dbca24ad3b272b92ab3327222622a36aa7df703))
(br 106
(br 125
(k 8 5 13 0x29c5c94e2e4678f6ae131368e624b092dac57e3ca4ca31124d8274b91ed5d2624a9ec2c4d9473b3caa454c6f20e5b4994624e769f2a61869d25e822a69f3c81cc794986d4dac4a49c64a4cd0913ea9cf41cd861cc4fa4693044da65e0e7694fb0c14444a7d86972dd252abd1465d44fa8cb6226bd4e86f0754ed3e5b2a44f8894ba8c4ac9b44a665489b51cf52a25c47a8c4ac975192b5545b52b3c9b483a361026d3c9d4b61066d38a7d7303)
(k 8 5 12 0x4d9870709b588909dd8642484cfd1227e5d5caa426cc32e642152952e63f0314e424c3084b0cff1f4a8c31f64abd0a34a86d548bd4b8bb152c3246979f8a5a245041b58695b4aa441d87211869f854b0d2a979884986d92aec97042b0e63215cc3c262771319da4c98abde648d3112e26662b14d83d933135183ba1648499424264f30b57a4c858994250b2c55e9b01e6535d49a12a3958494f29310b26526f30fa3c90b0934cc4c4cc6c8983d49cc5e6b12761139da4cfa12155d271339a8d8e13313256215324d6261032b84bcd3ebf))
(br 94
(br 140
(br 78
(k 5 5 8 0x1d42675d58d5426d141bcea8d15342837a3cead310a89)
(br 83
(k 6 5 10 0x24df623e1e710814bcd41c64a4508f10248d1e6f7d93715b4525e5b1e67f0ff132165d8f343cfa8121e8f4b9d430c85a4ea623c1c6a74504fa29bdf623d2e85)
(k 8 5 14 0xfb21e42923a2913928409eda640c92a6f2337aec63838a36ba43c7d2a887b1c63a2491a8a8788963a3d0a2820f353a2a3c398717d9373788f1e4638da6f42a255e1cc93a169b8bb87a3447cd43cc8f46817e8a250e6c3699d438a4e1bd2739c9416489a2889588999865dd950203b378e48911aaf47a155a931332da4a1123ecd492cce6e14436cde750ea89a284ccfab34087d2466f0ded31628195edb47a5c34e4a618fb0468dc8f849537dab6de23c28a8f7dab4a22062c41d68a857da3c4ac799bc35a16c328a514f6fb39842c92752166d2151ead18e3aa25269f0b11624ccd310b0e73394a36ba7111e4687d11a71949164a04fb4d1f2521e712250a9b)))
(br 146
(k 8 5 12 0x99a6cd3390b34a824d155a12b451762ec95a2a3c41d2ac758c2446d865d861c6d5aa911ba490936d1b9986d9071cd666727223e12ada2a5c48d762a4716189b0ad8daed1312a5487f10f1b5683692536c3a49391454ac242ec9356aa5b620ec3095578c354b6cf214e3ea0456c5dcfe8a89a3d2f0f2662e241848589269baa48790f61a67296d88dd5c8dc3c55d1a4a68a712562ca5692fb1261268d569092264ae17290424928d5681269f95c2d2b453982ca12932565062684a7c4e484d752b4986b26d527d63939137918939ec2449ca424e53550de1be528487da57091457dc2d269f10f4686f3eaa51ed3)
(br 86
(k 8 5 10 0x13329f0f0a9998a961b4cfb088cdd5220e4861e95949454ccfb1f644cf60e6fb6da3d2e2a424d2b2969d5424849a052a1874587937548999c42ed270f1455dbee524cc8903a9f75384a542489bbec425f69544d167a227371262488f84d14107a29258612623c764984b4c34e1210a8161c3e928d12e23df60e67b2523fa7da64244bcd442e7a95598424b0bee8a73103538591bcfe3ec6f10b2fa9ce695149308e642444ec2fb47a1526c9)
(k 8 5 12 0xa90bb44d4e9709ba4c49a7ca7a2bec6189352e12167070b27d4b94b18689085c2526af1b61ec44a7586978788f31c30881599620ff2b102b3164ea87c25a617c6f12b399132567359a9d924ac61d2c52d13371931b2569b91b274ea4deab5719224c4fb26ab212aa1cd921cc41ece935790734c1cd871132410a5b83a4d3f452266989702ca5c8940a9d8641c2bd024e9849ba15270f7d879266af0c2514f229c59a4a72971271cd4e6d8a7099d2cfa5704b965037510b1cd4f4559b242668730864a04fa4a533226c30733094547ceb094fb4c40d1e3265e42c1fa52818e6db28a1ceae8382c9e51e9357881c6c44553619a7450a3c6e0651ca9c468a1371190dbc3d92147823e8a738888196e0e934fbee7a95))))
(br 100
(br 74
(k 8 5 12 0x4a51b47c6dc3c47c24e56d312b1bd2628d3b0342cbe87c248183f8e69f699031272ca3c4790b2f9cd26a70772769f518850aa4cce75143c23d5298ced260b2c1ea29312728e0f3b9587b23c730e69f2eea36d839ca49d09f3984a4de9d9dcc606fb21e5487b1de922a6db8f91309e43a16361fc55d2611449936a28540889a1c2a62685a4d1f0893685124c3daf77f2d87b51c0c3582fc0cf60812794e6b0fb819ecb646c42927071217dc0cdf3b1b61fd260a25f1bc0f6a2d24a28742c3d3a27d0b2370714e4fbec8d8abcfe06858d38397ce6c3)
(k 8 5 12 0x2163ed461f69d69cac49a12b32322251fa4b6c478a4c0c9723cc25549704fb4d4e8fa8859afd1242453c0c4e676d308128c9f81b0c61a6edb4e8599fd510db9ba248988961c6c21d4644d260d69328cee30c9da569354907464d32624654f030dc46e6621d87134f8c3187376da74ab350de44d2b7d9214249b91390bed3e1f67b2262fa760628a8491317c4a9f69838a04524de1bcd6a9093a88a94ea1c8590b41e763ed45a88e644d0b07dc0d0737ced3a3ee6e44c98becabcde369f6183880af539ba4c24c739ba3d5e515214fbec46ce243e6f3313a13b1f46438bec378e7374f8388f68121e8fa742346f3d843a06af3749b0db685))
(br 70
(br 109
(k 7 5 10 0x83a7e1f442aa63ec32aea2851aa6722172b5cc944ad465ac3db0e8a215022e41ed8745256a34cebb190aaa1666444428a354ce66e22319a280e281b3d26214889cd5f570af8c89f2bc93378a8a050b455cbec3889b30c93378b62a44db0c9e30c479024aa24f70f)
(k 8 5 13 0x4964621e26bb21e30c47c3d764f17289849c3d764cc49c3cd6d311b92a1216d091578dc94e642475125899472924a41e471bae923232c32465d8bf39c268a424a2892a8b238f85fa6745889cc84884a267b92a067eb307328df642c2172749bed7255d2325240bcc550e607379abecf4505f9cd4949885a469357c9612424a321224d1392c64465332334d2a7074990951bec928494e729858491d4bf075389292af45798a392a4e12d34f824cc3092465d8d32521626c8cabe4a13ebf849cd661d43ccb33f8f351a54216bb24e4a1ce661e693519547d8d399a15532b09f5c8fb5485f13f13049c253e8f13e54ae6aa1f6b90c35cccd0a28d1b2e45cb4c5c9579990913f1b51bed2b03))
(br 140
(k 8 5 13 0x29c4785f4089b11e17cb617c8f42a4c4d86f27535499deae0baa3d0a2766a9336b4c1d59e1d526970f34b85b24e95bec9ac944292515347c266a3b6986d0db0326a4289bc251125693a8cea4fe4ad313a42889cdc712766a97498999a74b2123ec496ca589cd268f8fb4cc47ac50b2b5fa7c27c99a4d3a11f84a7c4ac494dabb40a4d7e1367b0bf8491192a7da6b309f23c47a4e4a23c935c95d1f63ed467b0a33a90358a3d2edb)
(br 40
(k 8 5 12 0x2a45ca23331134fd46599450a347ce5b725043a8c9354847c95b70f216102932166f9984f854cd52b89a8c4b90b4f84bca526b392afc494e624a739c89594885a6640e9f2b10f42d532549888c944ac842153689c0d864cc39a6661c4c4ae524ae1688c953e2cc4fa67350a721e9090f99aa52620e9361881b0c88ccd3e752c223cc354840d26c35ca56d2d30a93a8a94a841d26af2a6aa33c5c92154a4c2a67328e5b499469f04ad4572545530b959614a4b95a444e728504eaa5299ea5467871254854f9610714aca4df5581961242a8925b0aa44aa4b3913e4995195ae440854cf52b691279d899a56062557243c9bccd2154d544844ac0c3d9ce5240ca347a5db6fb)
(k 7 5 10 0x1c449952103296dc944a5262be1290873112a96da069517247d3a2e44aa76da2cd0716709588a74952636c4ac24f62a492b6e1e0e29540c24d524cd210e681a5652db7da5c84909598a91529b15295618a9129838b99d92925709928a987a55262048893a5b24a949290e69584a4c40aa53ed3)))))))))
(br 125
(br 98
(br 129
(br 79
(k 8 5 13 0x7512e4486942d2409a2155b478988515a5ccedb6810a2225aa25e5252d729513a444818d894a6c4a4734dcf52a0955b98c4aca5622ba8bc642bb43a39398ba2e2620e8b4e489a74aea7251e5a1664eb925aa18ea8384ba867b93ca5b6b51b60734aca6862dc36d73439c84a8b516e9549d032925a22d6ed5a681434bd768f131964a55d53edadb0224df5594895ca6121de72954eccc1727505336d3a714587b4a8b9444db1aa24cea3546aa5a4f44d1d2e36c2768e13b3d1b74f3bdb47b418691cc8ca4d1b0e24aca51aa325a146b74c828d6e991276dc268645c97226b52aa4e62e4e60e9da994316b4b27a57cadabe5137a72a1c9c5aa731715b54e7a2d6870794894ad4e74448bade3650d072bf4922eafa722de3639e0f4b0db5a9657321)
(br 109
(k 6 5 10 0xb122495519362b49995a9b408935c8b955c5cccd214b44cd6e56d13468a349ce53b0f1264b9720f6b51729305d38838c1d57378710eeb53dadd3acf)
(br 74
(k 8 5 12 0x57cad73512a25468633e8f2919e16a3ca2d6e1e527390af3793916ab7147478488d3c9dc6aa12355092ca6c4e828cbab54853221e4a5468d448a7252af09d5ab3e5628f814a537492d2998b716f094e90926c87a8daa0a749c3c53b3c5347149a12af037cac484df0715f0938826d3a6f4494341c81354f2b79485bcac2d8a310a5d908b74ea2573550a34685ba52a32a89cc6d295a8af095abd1228ca72056e5aca42dd5e16e8b67c6e421aa6f2d85b9bc44b3d3b3d)
(k 8 5 12 0x932dc499c45b9069d16e28e28cf64d6a92b127aed2652524e224c8b99f1b136136519369a38b5706b10af518995a82c59e9726cb628d3a28c2da0cb33d15a24c9b5b8cf19f2309b57ade3633c5187196a4c4c8cf2f86f0de5d38add3b210a7678d52e56e29c53adc53a4cb209967ad45a8b53c9667a0f2b789857adc4e8af3ca4d4612e1ce978db3c2e9465685787967a5d7222e5d28ccf25643e872d4ea4c4497233c389bd3a2644dabe36b790a2c24d5e5352b53887a9d362bc37a7457ad429d6a799e894912b789850d5e2bd6e4ac1bd6f294e89d28d54274995bad499a0e8d91b2c841d5e935c9e64281))))
(br 144
(k 8 5 14 0x12f2ec4f9435794349c9c2835baaa5e41c97b6e5248c88a7e6e730a35b8cf0ee37add1628c4a4e2b76d899cb456cdca4c9c93997070cb94cbd3e9d2aa2e4771064ea6c252779d8c6a35b90722e35ae4519729d498cf15e25457a24a988544ae489a74d6b711220e893c8790de6b0f2858fa975c8bb0d62b4ba974ea4d16224b126cb2844a8c7a932e4898971467749a75b650c5ac2c2bc835a89926cf2b70634b8834db6c50d291364bcdeaa1075ca145cd54f29340c3c5a8795b89b1ce26d9f1112e3f8795f9ce25c58a6d9f2315e2d43d3b83cabd364444f51add2a2d47389eb9d9f112660f2cf2fc1370f419dc17536afa98af177111472b979137392f1ce9926d092b757136bba483c976772665fb9c5d92a51abe7ab745889ad4899cf1110a2165a39c8525ea31e8a34eadd3f1b)
(br 109
(k 7 5 10 0x4996a57547272162c49399695949cc6585ac9ca3a8e921272d5469f24e42add2a9d1362254644ca30723d4a841d6c1f4b2935c8a30b735a2c34a6c28cd277146450de41ca349a553a2140eeb55ba742e33331a5ca9a6656a6d030f)
(k 8 5 11 0x58a4c39ccc6a824e6eb12fce72728e49839cde663545267b3793a8c55e8e13e939389316a27d27374a54642c4f92549cdc41d2644ca55e2fd2728daa266b72d53a95079a2d6e0c65aa142656b114d89b0fe739cd5e4441ce22f316a57a22b75189ec44298fe2044a93d9ba5f1139a6c51e922d65e51d335fa2c4b44c92d4ead56e2554911a2d52a7388a8d3f1b0795395a24c53dcd2a25445afc4a97e931964f0af4189326cf21e52aa74089f045a34794082dd2a8b2ecc74315e1fd361e4254feb745bcc8796a204993c83fadd6226caf07f2be922bd373713e9d4aa0c65865846dac4c8f75ba4a54ba2d452430d06b656de72d27aaf5ba8e3717))))
(br 106
(br 129
(k 8 5 16 0x4a423c9f2a8552f854955060baa989da4204aa1357b4d2a21ac89af6829d0a35d899678a324f2919e33e76136499b56f4708f4d86f43d265b5884cce424a2ca39132c529a49b428e7a28e66814e82dac44ba8c8794628c17b69a38ea25d9e24e1eb12d840a8d3a8314617a8f0daa32d296a669f3c89f28c518bd28eb14f96c5d8a34fa750713448bd33c5b8bd87a8e2dccf998a3ad4cf16ea3ccd3f1305bd5c4dad426d6a9f1134f9b529a48a5a3c24e769f04fcee8f4d28f2d5eac4e31925608322cda49a7caa85b92d49cacb6a96789333c2d8bb36a3c9926624ca08e62868327d1d9e9f89873a1e2eaa423c97b0824ec22d2daed46b9256b68976786f1268996c49ca41c4a2cfa48b1116b728c23d4626c2ca7d625b11e2266613e8951a767a95)
(k 8 5 13 0x8ca9c99a244cd7649d0b12f5344ac424f0ba4a54266bb589274cd3e176b11c64a4cc5ba2c44962bf4acac2c53d37a6e2eca35c8b119e4de7a89222b94f94939c4dac410a9b31b3d2a2dc9786fc0b3c5fa82bb16226c5fa8cfa17e7f28d1205bd04feb10decf4a9dc28d7698cb46781fcbf40a8d76e78b9171633116295097162959e8b598cbc999339e898da5334a89e90792837a55374758a7d7b1b20e1e44bac63211ec32fc25506cf0a35c897ae5532d162187294aaf62f0f))
(br 90
(br 129
(br 103
(k 7 5 11 0xb125ca70a1a0cb789a745382d8da61d1e26165628f25223d2e1d4b14e9f42bb134453e1293da75b6ad15e07228653c6507134453e485160f616d45d0e8e22e0e9f6dae49493a9085ca745cca6aa11e994a423e774f0e74ea530714b16e9d45cae920e623d623253a36c47ac49da1d5e622d31b0f32915e2dd63212767a95)
(k 8 5 12 0x136db12ec30fa4c52ab705e9d5861f4955ba3ca39474788ba04db213212ba8b95da3c4d5a1171320edb5c8ad2774b4252a9f0a307d25516b787913039a05466d814d174789ab4ae94f49c8d6dae46496e36e86954fccc20f2912da3a3eda2748997a8f3e8b727495a3d290ee4a53a3992957859276c348c418593dadd1f3d1178da920e690a3d33314aac41f63243c5888b93a7e6650c95b9c4651eb7117899624ad722048bc855a4c52b22e9b4aa7e520571ed2ab712a8baf43a9095eb9c4aabc908731ad021e47316e9b4aa7e7aa7))
(br 92
(k 6 5 9 0x22d1167c6c2be160952fe1f0b4092d08b67c6e8f17088b4e1611125d2b0b61891d448d9ecaaa2d9e4453f2107b6793adb)
(br 74
(k 8 5 12 0xb119258af4959622c4ee32494ac57b2702b64a812568f9e8e79492b0b21cead40cf457ca54e0bd4d8af17a6395a5273090a572761a3d621ccbd0519033d90b9d3b091622c4a3578a75e869afca7408a7242588b198861c5d5a45cb15fc2d1e42464a62bd4ec3c525ce0e29f5e85b93ee7998b724f47242992921cd32851095451e54494a13254fa46bd16ea1a2e4a536af5891748d112228b9cc88a7c2ca5c4c87b45ce631a2d9f1b)
(k 8 5 11 0x4b433e935536c58933938b12765a4a49489f4ecb62e2269d0ea4dac57ad3102205b616e9d28aa75ec3c588812c4af84842ac6360a740c3ca38bf67c6e2e136a7094a7e3691ac57a2041b653096dc9487a3629d02246b12669396287a9d7a20494c25b60ee9d19e42c3c2061edb10f5888f2530f53af6327d232969294452d848e74dccf8d857a270b1139d853c25558889ba631b1474364a7e4227ce70bf4f8bf87c2ccf1214b53e15e8187a9e2e33c4d92e25c9b3ba75b6ad))))
(br 94
(br 74
(k 8 5 13 0x45d0b1495061642da70927b1b2166d945075a789f4ae6f0b4a55e42ca3a52b16988bcc4a4d1412e75a390992ac6364f4a3c6c98aea22e8f2181be7a46ce69f0e28fa3ca6065b0af9b8c94de4e27606225624ac91b9ca5a4f3d0794989f648c95268ad3858648733ca2446c2ad1593490d6588bac1d26287170aab744e075594c8481a36212af1454955f0b19281a9d021e72b40c4d8c953cbc24d293c892c24b6af0a3c24c9a1846bcd269f398db504c910320661378614fa245565227d93314eccc206adadd3a1035ba74ae4c44085564ab461a069b5394514b81cc525425262dc5bc0ca98ad9296254d25408c94eb6e663244bca440a6cb4a42b8cc415e812751215e811929d4dd26170f)
(br 146
(k 6 5 8 0xad5dd145267a465768f069ac6ae1b72f998e73241a51b3d2668cac55b09071579232bc99a7d631b20e2ee5e4662e2a3538984bab43e8a9478ad2a652936d836a4d1b0c354e522330b42a3d630f)
(k 8 5 13 0x58526388db2ed1aad12115edb0b18d8b187a352d1626d9024d2422d899cde1f5508f1b74546841e527913e5b8188f23441857aa66f458dcf5124f44e96c4eccc2c4e2d30b19d89d978ee5a65a2c458a76670f10f8592f43d4e1633334c4b94e96c3e522069f16236e170f4793b6527a42db7458c9212040df2990a3c3792112f2f2428f5d89758b4c9988136c58c1e530f11b2055229c87a36521b68123c97962d30b19488f96c3e33652529e8a754ca9cbcaac84d6465b745569d432ed20b6795d835ccd3a44c58a6737879338d896a132f44c4eac44f8b184953204b136e1f0b0db408aaac4894ecce322326b090a3cd66dc2c47823d528d1099792f99c64d6bb2128d90921f1947ac55a85)))
(br 129
(br 74
(k 8 5 11 0x4849c933a0a744e92e46b3cae84eae529ba854972cf48d1a2269d0de3681bcc3a8a761f2921e4995139b3d933104d9bc2e509a1a7d3a0e2d314751a435d2124854d4795427c8f2aa9c30e42212934851e2426f4253e52c619be1e9d948b91cc27c934e8b94b8c94a4df2125225d730f67d5414e8f2a8da2248490929d1ea30eb1b2d8aad042c8aa33cda8f206422a44865222e13552621866f212184de9f44d053b3d)
(k 8 5 13 0x133237692322e53a0a9b0cb5192889f4b8bb46a8c4785937ac49492e24c8f196978c899ae51adb098c6e5b2108187847aed4627c8114e29cdb679434fae4b611b5d204e22321dc9f998932061f130b92da8c44ec243e5237b6d3a11ec310288a7c8491e36e52972120e34150e526f90d54193554e97219ec93588f13a9f13ec908f0da7bb0847b3cd69308d478a94988f43c64c859e33c9f99d56261bc226c9aaa7c8784faa6aa28f13478710e2af23d72cf6d890a7490a3d6285))
(br 109
(k 8 5 11 0x12f534b45192ecb12a28cdab123225c36c1cea1b43aaa64a2fc9b15e4962e6f1926d4aa4c4c44667298d3c5c96592864abc979ba9f53498ab89d4d84950b4b4799d870b12d8989505b3aaa44a91a16c9544ea2850da4c53b4a931648549bcb62a52e9d49b3c5950242d724e53a10b9493b6512a19d7e4b85555e671921c6aacb37e0c7227539a089726c6488536a4c4ecbc4948d4989d4d89b0a949abc8bbf94ea733)
(br 144
(k 8 5 12 0x24c8b42cb4879261270f4289b84fb3e376515385865c6d9e9564cc4152513a849aa4448a94988f49c2cb4eeb41146445162a437893a053ecb0e649d452c82c9ccda936981ad3e67b2e36c94acf404fa5de737a5837bce4e13e75097798c9a58f393a567a1263aa2483a7d9e06f4ed5cabaa72313acf25a9f998409e6156ca073a8a047165a545c812e9f9ba2e93969d5a624c54b0c4090749ca4498ea0ba934e89b15224d73574ab3e1f55)
(k 8 5 12 0xa313379d144bcea64a9c2bec294c949395599a221d4a357a7c276662c64a555699e90a4ce224a44793f4102e9cce2496168d57a5494a0e23449d1e9313a5f9d67a3265e0c99ec2c58a7b094a93d2324f677270b1466972d4fb4c146579d67a51433d7e855c85fb3e4a2c433d72889d49ed145f963254f8e72c46195ecf4ac6c428c94a82c9615cafc5f94f3b13a29cc997b2e8a2c45f8b0a7d9729518b915329126a3c6413ebf2c4de2fd2761049aed7e27562859694509f65a544e525a392ab117e648bf5487f2bd2acf2622fe8a23446a0546bb8d88f09d499b4aa8648b0a4b4b49ca54619ec95faa4494bb5186334cbb1255d93942a4d7e81139648da5d55109333e7246d964a28c37a9caf24c49526cfaaa561f17))))))))
(br 121
(br 98
(br 129
(k 8 5 11 0x58a6ca320e26e66af1b636d7253c58c2e924f44d93edb408a310aa71621027924c2c26e3e22f4b1467b10958d5d3e5b14e48c4fcd5469d41c641732b578b914f40cc54e09d5cccca715e2054e799e853abc8b08b4f56e5b4ab9c9d84fc266a09b3ed867213eb92729d9ea520b951936286731ce634aabc29e7a31d294a9bc9e87112a9fa37090952de7f29a5a7e5613627506539bc9394e2c616af0b92529ea0d465883dd0db69f8c853a049512ab113a1394ecb53e2729d4db6e3eb5)
(k 8 5 14 0x6d8a34cafc57895ccd3ee726e39e564e67ab515e45d8f0b09d0d7354f9b636c6b4cd8e2bcdb0a320eafaeb1d331b628d8e31ebb194689aa751b09d5b8888b796cdc9d222444d62de3749958439d49ecdc16d2f969ac9d13731c6e6a9f0d61ae6a48d622be5ec718e2da325247d8891b26d0adb037a2d0a2971b579110e6af83a556a354518aea3457ad4e65bcac5b84acf6223548893c2d52a4451a7351a7c5b8a0a7e36db12a25b5b5182ca555e1270b2b7079c824db7071124389f0fa44a8e6e44488cdd2b2b39b1d7f09))
(br 90
(br 92
(k 6 5 9 0x1210d257cf48d8a1cf490c46069f242236909be161b69e92995cfc959b69f26a919239c9351c4836dc7e069d14d13f112231390891c7c4a65639e420298f503699ea7e06a7)
(k 8 5 12 0xb108ba1458abed70b21613b2d102858b90b5eb4c9984b936b16a93a0afa5a9c589b76d94c0c276162751193831a9c4297b3312e5e9030b8489d14e4ed3c10e834e9292f54e2dd626dc7e067d2062648da0663ac6169487395e7910740894b1d2e41e4f3b2362bc5ec9d8e8b11b23739137095e895c24174e71b578c74a606b115e889a649c40abe1249caf2531f81a9c818a58afa7c5bcfe570339e129d9ea548c91b34e922fc8138a261cd2e444485138892a7311335a2e2533b4aa04fe2568fc0c2563f6109f42c2550e49c256873d4fc0e570921247c7181c653a25442a2c4a63f030854593d4a54d93884a55a647c8ccf48ca740eb1f4ad032981a7d4ead))
(br 106
(k 7 5 12 0x4a43dc2d7e95057932955f8b396c6c2bce71ce2bc9739d4e81043a24e222ce71cea34ecd425d62bd0af17a975889718eb15fc2e330904aac52d8f84cd3e42c9993390cf52a1f42655f0b5ccadce2bc4f95e932669d252a30af85a521364fa242057227caf2aa4c5ea767a16c4f9ad624a427d3b3351a0c94a161475f1732799859dad330e2b18fa5e3303)
(br 86
(k 8 5 14 0x9f97f2910b162735fcac3a8975389717ab1065a2e2e4ba76665045e916578bd4bd16171916248473a5b6585c6c4995d5c8b9428b9919071731f23f2d08a47c855c8b14d53b194b93d28caf046985462da551b09f2d92a04ad0527758589753ae44a85b5c8a0cfe5208b49a5428a8e0e267352664ccb6a38ca75cf0305f9bd2625c8497a93389091628d90b84d251a12640a9c9092f83a766a4fc5395fa0cf49ec444088d9e849a36530927a5f93d2fecb0b13a22cb112b5197e2fe42939493d22ea0c861707162968b181c7c2fd260fea345858a5d7a17f11163094f8b181c64ea4241271785afc8193727526b14288b28c2c445d169394c8455e5224d3a4a5622d3293689f90c0c2068b2529f28a548a9398bf5ca4c3f903baa8b6ba088bd1424cdea946c2c4690324ca714e2fc1d53e5fcad272911b0b39c252ad3)
(k 6 5 9 0x8590b8d91f23f2339e0623429e0769236e79ea2499a3e206a74cd1f4b903425ce4e4859e42c67b0969a54538b18583aa7c3aac4db99899cd4fa27c9d1361f526b16989b27aa710b42b1c58a760719)))))
(br 98
(k 8 5 11 0x264a710219e66204f33d0b629e1e10aa74fc4c4e8a728899272a73c8a714e6b4fa1627c790fa4cb546793e5787950d4f2995c844f8995b9294ad5e1e40f4e613f33ebb2b3cca54e9526627e9d1e5021334346c29d5f2b90aec11f619c899252a79592911e53a066229c4f93b330a72d853b3cfab5040a9d6a799e9572d44f56b1b0b78796a8f0af6a93a11ea72d8795acac8795e16e9eca4995ac1d2a2744ea9c43c1f4c6b55ba3c9494e29c49904274835dab8b7998ad2532d20f175aa7e2616b5713e8d826482b51324e9175aa7e7b131335b85aa748fa389f28ecfab84fadc4aabdaa576372b08f4a857539a5a56795783ca524b5ac1e428b)
(br 74
(br 149
(k 7 5 10 0x8b27a9493aa713a4a5866d02dd5445b2433eab294e85130d733313a8d8c92829d28e1f6d2a794af4998af15e6f8590b10790b3c67933153214ecf51615e2a6d3212ce99cf44793f5993d1bd3e5b0fa9e9e526d50f64593d11e33cfa33e87295396109399f21a4b244ce8690ae53ab5)
(k 8 5 13 0x4fca3a2c5188b0b74f91ea3258a3a3d871b21e32541102b51690f37cec9f86f15ed545a4c3a823e7729099a5b54d6073aba1c9e91e1ae7623d5aa38d890a7aaf13a46c872767ab545b3c479161e48b6a84f88b11e45ab527410619ad5ac9172b50a36493516b615c9611925cd041263ba8d5b5187ccd3a2d42da2e55cf73d13d9484996c2748b9ce7a7bb7a7c0409276156a8e530f538a72364f4f6971aa1927b23d5a51c6ac8444a767aa30b927ad5a58d50ce6ad2cf69367c4c21d8624d0f47887c2ca9186b94690b29d924a446d168908ba865b2af0f94a9d7a236990b23cae4438978d9575198437837d1d87290ad94a9d6b31))
(br 106
(k 7 5 11 0x2a6a29d1334e8a94984eb3d761665da1c4f99ea30ad0445d522265d226bdba9e445d334e99e2645b840cccb69d14f55e6a0deb30aa9fb4a267a4f441933849329d08bb3c6789d4f89f45ccc369e6261333326645a7c9a8da45b3d068951c645792e67827e272b26b1915f3d10a99166519f52655d3506d9aa8c2bcf24ccad76b9)
(br 90
(k 7 5 11 0x27a11a1d50ea308703936c4d468f6783a9033d075a388f0879ea2c8794398a8d032953846d0ea30e32927b2b19e5259228f4914ba49b445ce2ae93b87a065210e55c99c3d03611033d9cc4d3aad0446629f5992107713e39478a31469f99c4c4a50e17d662353f2b4e87d27a9923c27a874c88dabf134b9dd9e55451a536110e1ecf451ab44f89f43cd62ccf71308759cad4eb9)
(k 8 5 14 0x16eaaca45dc6c428bb8d833a0f5594cc42ae6f9489988544a7627190a3ae894a8c67946874790708ca054f3d20e4244a4e3072da8c55d1652427e8729a588113e4cd031910f1dcbaa9b0c4d3a089a75525750244e87612ea27d1a13ea92052ba1d2d72237692d20da936795799a0e4a48ca9c28ae4bd867c6cdf699ea1c468894a60e16632a3b2843d5c1f4b64ed46cf0504b638a243aaa24267a870ea506268f518a31b5771b186679762ea0ce93388a30a79eaed0e510a9499190db3d5d91327d4e5b3aae429c5049f5c88b53cce321b419ce2a30c367cae962561b58651c1c14f3fb7c667a1496189db0e1e325191449f51b3c51c22ec30f9ccce269d9a86d18633c8d5cccd070c347846b0d73310b629ac31169f4e88d2748f2a210e5b5c93a9367c4d0aad))))))))
(br 132
(br 98
(br 150
(br 119
(k 8 5 14 0x81a5c4594e2757699094a2df6b718e5687da654e1ed765b8468f32224bca53e8b11616d2f3daec831305d92e635396a20640d16a7678ff06f4bad51a24490a744b80db3d81c4512af12e26a73798a2cbc5851f0313af345ad53e226b51fe1e68b2ed3afb5b9ac2c22da7439b1d1642d968713e4e8b78783e95a21e573709f81a3c908a999f0308b21d5a95bce6a0d28b07d79a1d6e9d1f63ee9611f2b81bfd6a21ccf0879489921e66ff1963d8cb438889337f9d53ead4b92f45c47d1c2266e63844cdeb71109598df622f33a4bfd1aa30f63b8b62168d87821f294ebed6e09a94c999dd169d1133988b1579a961979ce4e9f03b9cdfe44ca19fe979dd3a975a893d1d0f0779388721e3883fc9cee69279477f87d095a7e4e9d39ad44a67a3ba5c0e29d0717dbfcd211f17117a3a66ff1179992b45e8e492da3546db)
(br 121
(k 8 5 14 0x13aa315e24d468d0a715b134ead42752617f5dc285aa2c49a521267bada8e264a494afc31c666a44c4de4e58888cf546fb27a22e9652ca5d6d3d5193d2762626a4d53f9ca74a59119f9cc2833d34c9cd6b5035d6daa09a998d6912228d39afe569f0a71119ba7c2353e27d3a51dfea31feb15a89d2922bd1a35506b107d9b851d27374684fcdc4fa7506a38cc0c2573f35919a392714628d635d44e523ed0308ca674946a8dfe1c4adad449c94add6b1313e48d4644d6e16f5d22bed3adb2664ccd636e8e2531320628cd615f0b36e8e2bc4910624e2628cfb77aec651a24e8ca266b0af09f819ae567b097a4e6b89a0cb9947bd8db09ecacd26b9392b0d26b39a2d6a42c4fdb71325657889d6d4613f6328c36e265f9c913266518919c53711a58d1c932b39df57ec7)
(br 125
(k 8 5 12 0x67cbc97a749788950d2643d2f5bca493a2209357c2d621fe735f8d514b99bfd4632d2915d97a749f8ff99a4a27f531257f9194ecce5f6525e0ad4bd4d2f9b8892a642d2f4316f2f948a58a5a5e66a37f9d6429f03dcf49eccc999cd3ea38a3a7ea36a9471623122658da45ae8ea328e4f4cf8993726eb733f0a6d13f219486aac457a8c136d5588af519b6470312f12142cfd1616d2e4bd4648428cea28cda12f90a7c41a8ce2910973a921aaac65226c32d270f2421d6921dc9346a5c4d87d2865f243254bad4a594724d2e2c7251639fd2487ccd1aa37f865234419dc879069b2162528b0651c4b697a18359cc939de5e9f1393f891a36ba13323a3a8c91a2624365389292474937add3adb)
(k 7 5 9 0x47d2532c3688ca9d2e29d3665b1c4d850e8f195188cac415b3351e56a35a90b4dc51d0c26d631f4bc0ca499625eb10bb28e5f4732e322fc2fad63e28cbb17616d475d04de04e6b515d63976bf073a38938589b137219990b2e333a1a5e4adb))))
(br 158
(br 125
(br 78
(k 6 5 9 0x4fcb71b61a56aa32ec29d9e22c909bd6e11aa32d45aa54b2c853f03132265b6cb1b62360627d0320665c1cabc2e4228d2a93)
(k 8 5 13 0x27d4390a67110cb33cc63bd770b11a32c5d9b71185cbc14e6f08d51c4449abe562ec2ae8d79a8c51b2caf77a0624c488f3499b44ac958886b2550349a353e13e6d13f2132cdc2c4fa1deaf09f51c0d1a1d49113615e81a253e652d48192f0ea735782175977abc24d470346d74da123791538189f146db6593f13f030ca9fb2e0e15cad88a26424dcdb26f3f2429f93f1dafc2be4e46904578ef0af77d0e9628c579bc8d93a242e9212348251c58c1d552351303122209032bc51a3512734aca4445de444af09ca362212a5d146256228d57bbde612f031034452e2230357a2d9e2bc88a2c22d3257bbc5a8a3ad65303252264512d5de54c5796b29819256e2a62d56e51c449944aad6072919632e6f2f0ca5ac44be85ac44eaad0b61464de06912a62fc932b2569588a353f1b))
(k 8 5 13 0xd29f09f67c6d0b13725711818b707547a7ecf16eaf45c25ed64e50331cdc9387357d0636a313e12e6316f1fa0b6c2429f12b5751ac75788308d2b3378cc2e064dc88a3267c0d463bd7612fa990620e06a32068f89f63ad5b6f7044a7e6e36c578894fc0e36224499468719737638a74e89d24c46e16af44c51e07371b615f47146db8d849a8c85abd8f494681ed8f4911b9a8a3778a763827e365f4a9cc12b5b93f3f8da5218e6f09d5388d275069f8c8a707b2228d2fa8c3bd62b70489d4f61649d45d062931146a7e6f030a3c6d29a591b0c78c9cc0e6958da534b2d88b2362731b27d4131d249585abd6a4fd1b044a3622732964a4236232b3992b7b9190732551b118da7c0ff1944636db0a38c84f92a8d09592b3746a8e2224485a355e257131633749b1d7ef3))
(br 146
(k 8 5 12 0x24c850db42bdc4d8733fd3e2169f4889358bec518ff0b17bb6c5bbbe6a26c6a8f791a5c518db7fafc6d84aa4ce2fbaa86d9ec6909b6dc7d6a3dcbf1b636cabd1dfe94bec639f636dfe1fedb4284bb6cfb49c66ba7d10b146b5146bf146f708a2aa738891190bed3e1214fa522ec88a5dfefb034a1c2bc9238857a2275a1a7d46b577ab424c4ce22979cd7e4454613e579c427cb149891a4d0b57d7449b552a445470ee9709b88a8db607385abc5188c9ce169f0919cd5e51b1c4bcee28d0fab8bb888a3146513ec85c64e623f395758edb7b8f724caea8c888a349a543691925d2651b1c3ec974a8a32ecc09b6fa2863b84949c6451beebadb7f91b236db1116dc3c5187fb6cee17651bfc36d3e2554612b0b579ce5615f5d56bedde8d)
(k 8 5 14 0x1e62ec5dbdd2e16e957da7422f23092256472b465e609591a322931949bcc4fbed465da3431c8f7b8b72bd7912f7989f7bc657e25232bbc3bd4e9711b6d97631dee31c46db6b779afc1471b7784b9fedb23646ea6f3428a31d47fa364ae4628c9b9badc20ea38d92b91b3e06b504dd321d563037b8f714e1b67b7bc652e3cc5d839a8de6935fd74fa27c127034fbfcef088a8dde20643bbd9e23d333fd1311e45a2f031469490e40ce21119ba9652e66871fe4dbdd0af34fad4232773dc42865ab88516895bdc49a8ecef34fafd5a10eef13e55e0640ca379c646da1e36c4fc0dee77a5c16edb7786d069a4a6483a56899138b88ba8e6e9f19e2569f465e68b0693e92b465162372b7f889caddeb781ad53b35))))
(br 106
(br 146
(k 8 5 12 0xcf18e5f8951472b538919192549363afc4aa5d62b30a99683fad4a92692317b33588970c78cac4a94992d16a7f2471b0fa468b5162bf968bf17e9391b1c2347d499238d8b10b191a5b491cf2199a5d670b0b3738812357a021c45afe933346acce206b4b94624c49946e7588bf10e1cd7f491fc73a8d1ab32f4fabb16a04d95d5fa4d5ec746955123958bf21e91cac95aa49b85891c1d868d4a846a4c2434749b1c25c4bad57a49c2cbb3ebdc24d1a07311a934b4e29f049d635d3e84a526a346a56562ec4ccd6a72c43dc5aca5361ee25c35a2cea94ad54e29c3992f17699bfcae9b589f446a557afb)
(br 140
(br 125
(k 6 5 9 0x28d4928f2d08327e13649cfcdab191c0c95a8a0b54fe4e5f0a720ccb2d589450b4ac52b32cb61610b32cb666bd)
(br 121
(k 8 5 10 0x4b4818bf95b1c5553a328fab31364ac4d9c65b4904da2426ccb219694931d03a69b43a9363e8a726ce724e499ce9744af41f56a09f41c0c9bb9c4c9f5462f44f97a27d122fe564dcb56228c1fca341b9c205169b17a24caf2425e9475a935174b08b3184fa2d0a17a852055f2b53ccc485ce12ebf4689329ebd448b10c72fe29d3a8b26c8410e8b428419cf474c89b0ea1d563475e994539032068d599134bd7a899687d12f44aa6bd08b5788b18e5f211539c92f4bb1ca78b157c0e9b0b)
(k 8 5 12 0x93d0455e373507d1068b519370fb355889711b0be6f4e899328a19bcfb2119ea35dd1c08351a269d9a84fd75b6cd5773302bcdab19b8b32fe27687211662257ab196c2c45a3628c25a8951a34a4a5e061025157a2352d5faec388e79a99e39cbd5dc6c06d4697d462364bc842f85740a8d761c4a991250ce32d58c0e8e25c21cb15ba6c29d49958b14854d8194d8dacc818751f425e429d2928d5992110a3fcb446d157abb8f8236bb59a742fe56891034389b8714ea6d6a0b543af4c75386d25e9d25e8959d342752629cca26c5aa2e0614e9b14e936388d25c458b14d8bb539957a13b6d2ae9792f1a92f5ea2497a426559cb616ff)))
(k 7 5 11 0x112f70548e6b3859e628dee750f3588619d5ee3de3e9721642d12575624cc2bd1b0b799210a6c85e64ae165f7bafc859354ce0646c2cd7a40d3b33838b38fb9c918b72469b998589335bc8e062469d09791bdc46c2e8afb)))
(br 94
(br 146
(br 123
(br 90
(k 7 5 11 0x1fe29d628507b30d2e8108f24627f23a3ca4854d86da6c42cea36e521b6757facd2e7d2521fe9706799cdc32c8cc60ee3d995f64a458a53231fe429235798db62570b10b9ba534b253235988526c4f865a59fc638871ed666b698c726e65065a590a6b18e48d119b9fd8695)
(br 70
(k 8 5 12 0x4fd330dab327d270db2ed5214991acd3609359d5c34d52c7ae9f44f5860ce4fb0c57cae5e27a811272b858ababc1cc7b3f918c30c37d92b69cbc23d024ad26a6869d26b70b10a4783b902bb0ea8fba85d91ea1d26b723a287da56652ba8789726634eaf47bc906521770f21626e1ed30279850b4d8731ad662cc59cbd77230c2185773f0489cd3648d6609191a1f495dcadfead11e0d3a2cace6126899cd5a18cdb0ea39a4d5e09391b1c59bfe92162670ca16745289fc3fdb636c1fd5b0b07f06340abe1723102fb498370511f95a4a60e7f598ff13ec7699845295)
(k 8 5 12 0xa70b14db4c42a5c858b11633f91885840c2e661ee469b0f642836aa4859f93ec37d8852429723c429522a64210a47d1e569f69891aec21f0b99a469b15a162ff4db4c3da5cfa42cc31764fdb6ff1766d987451763fe664fe8b2324631e66a590b136a92ee4213e8f2541dd2a3d95b4f2265123194eaa281f5629b1664dc48d62ff4d83bbfd261ed2b2570b47ab42c50a56a7da60c3a2a0450dfe1b68f58a144283da3cff49ceaad1f52f19)))
(br 125
(br 88
(k 7 5 10 0x919bd768f21ea715347885a3e4634c87c2c2ecaf337fa529b0c2932ba0a2915aa544cdfe25dce21e7b09e6f096a6e66732164b924308a51a042bfcda398cab45aa520a454d594291aadbc8ac8e63265)
(k 8 5 13 0x1cccac327a5a8731fe3fe42d356a5c418575688d4aabc444578ff2a5161cd2e6b5688d4aa7c24234caf15e7fa5ea675358ff23cfa3fc8f12149ce69f1494087347abd2a44c399f49515a43e26067998ad879852a8d94a4c204879f6162be4fe5e4fd6b3d05acbc52cea1d422d6a8127a5e7b5326687ca62613626d168115e4ae7e2bd0230c61a533f978752173d90854a2c39c7fcb51632d26750813aa1666ad04cdcf3f13f5aca42dc96cbe66ff4587b27b211263792f7fccd2e7d3584a53639847d1d16c928e7f842bfc25dfe3996536b54aa9c26c7f9f6160b7539f44798623d26ad047ab5865b93e261fe8d232a7057485fe5ba6c4788f9e95f1cf334f6321d43fd1ea946ab44b65e0a6cbd4ee725aff998ff90994d6bb))
(br 119
(k 8 5 12 0x7d10f43ab459848abdce2be1e9513e568b095b331934b599334b45aa1e656d82be9e951ea5c428814d842a6cae36c36cea32d0e9712d6d92943a6cfa30ce725d5a266c9266975748da676713619d4d56819d6b396dc3c948c3b08c3568814a5374b4a9fc40831b1c18e5f333e90f4387d2534b43d2a4a4204fa1cf614a52b0b59885266e761a9c0de8d949296d99123c4d9f61642c0fe6556b0c27c5993e4f51f9132b2dce4e4194fe4dd8ec3296db08593d367d5a8998db216c39c8e46186d48ab436d367d8cac48790b4b842a5c8d9dd0f0eb19588db12ee71fe44d0b49d2242c644f4db4784bb6dff2d3e836dff3311a7f90ba2858a6c97a169799c6494a1623c58a5db70f059ccc7fa8ab14bb9ccabb)
(br 93
(k 8 5 11 0x484428973aac47387558a562c6171908f3a88f1222a52d999ae5e08f249d4299264ac734d985628d14e15a751264d8aeb1698754b84bd4c2c5a64bc2e32082ad2472b15a4909fcb6662b487a5b3343cbc358c23392b54ac48c8b187b6d1a7d26615b2123ca382bd4e5a4cc96a1cc242a6da6166db0569d6426d89fa15624b073a2e664be7e6d984408813088f92196ab4ea0d27556d63534b84915b2b09b25c91cfe6609256a7f3343cbcbc8528c887d6e56153331cf5b9fac425ab34bb6d1a65)
(k 8 5 12 0x6146d749982a4fa4ad2b53b2c8451d922669b4b899a6d6a46566db19634d6631c2a4ada4b4cd61527d2b44b8a7a5dceb390846566976d890a5c69a7c9989791acd2a7505692f0b9088ca5db64dc59c8d0f4aa4c25a5acae664a59625c48e5f3310a738ad87a1c97894c8d8e4e49787a5616a712a1270f4d93910ba490b8cc6d6611f1b2cdce1ccdb5a86523c9309692b334d85265a73d4d4f859198dacc4ab6d2e26d0b2361a5194889f2164fb9d0a0ea492363583bb9d660c2734dd4d1aad090ccc32a676b4d9267d26621ea615a7307f308a51a0e69b5aa55a6b1)))))
(br 154
(br 140
(br 123
(k 8 5 12 0x1130913a96ab324617e5ed31264b8894eb0c4f93726e5f398a1c0e7e2d4449ec7990f6193d4fcdc2d4fe50cf35390f44a76260f64fb4d1f4b075598af226b33b87d206b35a8ad0ea2c55a12d129f69cac58986187233ced623da630c3ead413ac34b8f30f69d5a926ce26f2f16b31e66c387a6c4b8931661f5fe47a5cbe534a9a3ddedb11e3289d0aa21e6f32ac443ccac3a68ad26e36cf643d866521e2be4741a18ff26e53c8e5e2c48521e48d2fa09f41569a43e5e2c47aad186535fe0eaad9795da6bb)
(k 7 5 12 0x113103538db2fbfc63a06ef2365351b1b6739a72f7f840ccb4d39ddebb0fa286893a94e23632c85761b673c6c13a655992f89a5c3e91b3ac0c89aaea722644e5e36c6d906918daedde226c740c1958ecb1df4b79cf453883a2c53d4c55ea6894e89d0b18dab44bd4e1b6bb4488731d621bcbb4e99436d0a5d8c79795c978e72ec39cca9d8dcfdde18f2118e649ac13ee732a75e733))
(k 8 5 12 0x1ff3308f9190f89889b1c8f16627e57696992344c4b889b0d3b0f5abdc46dce698ef5d88dbbc77bfc7fb4c0b14baee363bdfee7998ff7bab44493712ac903da2d6b135394b1e72b2a613f139b8977983dbcc59b6c4b9134dcb2754ab244f84daa416c7b89a7cca23c4f89f479b44f83da5ceac95692b186598aecad3e754ab4dee45c799b72746c53adc2dd4b998db7b82de96b30c789bcd4e3ccf756b25de2d4b1116a1a9c1ed6e29d5a2374144a7cf32de8185b9844ce0665448505127558c1c4cd272661fe4ec309740d4e7bad89393389acc8b92735b0e9609599c9d96162cb8d91b04ecccca895dbbdcf3d))
(br 86
(k 8 5 12 0x3bc39e3e3ec8f44d844b89729c4451a4bc2d0e2a71113742e7b2f233217d84fac53f798f309365c3c47d9647d1953a2c4ce6e13e8cc2cbe27c9365b4c17cf3a59337d88fd242932153a2e16972221de8d97aedfe11abb3bd2112e8909f6984b839d3ed336c65feb14290b1df1f1762ee668589777a1c3ed4e0aeff43963190974388f22d6111e27c97a666345a9c8591e46aedf629c5892154e16971628d79cf4cb45)
(k 8 5 14 0x10b12ef308b8891135a42fb13f485f655dde242fb10eef478b13bd8e1e685bbc42e522ec978974f92f57c2cd64dd0b90bee8a7522e25e8e27c97858ab84fb4c97a5db5fe51cef0b1b5bcc2ec4fb4c79a5edaffa280b77786d7fcbcd62ed4758db41a6ff3cedb45428a714eb10972c54e25cef0f3afa9dfe750ff3a889a5c4911f3d53962b53e8872c4909b70b0c32ec4f90e8ba39031337dcbcf337a74818cb4589721d3e2eccb5890f10e58d7d4eff22e1fe8e50cdb858394e8bb2cc40cae9f0dba59de9717650cf3afa9dfe750db1b74d2b94736df655c1b74d5dc7c34c4eaed4b1b76150cae286a745c2dfe42cdb13e5789f699334bac49989d9084de8f0b58b9de7451653a83da5c4925e859f644de73d2154e3cc43a3eff0874bd153a29c40d069d1fe3ee1e26c7da0d3a3958ad4cb19))))
(br 90
(br 146
(br 123
(k 7 5 11 0x4467a9f15e6788f4449ed0d3eef24611e854f823dde9711a51eca8585a6c13efb8893793a8c15a85959112224ad0b47149959112166aad4f98ed313648c4dcea94abe169389fc8c4092b94abe96b313d8891f445de4466a25c214a3569d447e7b374094b4d65263b0c09557ca696938c7252a5a567a12eff18e7fa551a52c42a6ca30757fa5cfadb)
(br 127
(k 7 5 11 0x7b25c4da528710e2152915a97a68ad4ad1a9512a4d88d1334de049a1f652db09f96856856ccd2eb34384b52eb36d9d44cd7e0e21113a9ccfa976d92d51b3c1f56639c42d374d17939df6ad4a92b16e2b50294bed46a713626cd254ce7468a326d652df2125e5ab1)
(k 8 5 13 0x2fd9e969c4678bf96839a0622ad23615ea72530b9e857ac51a951ce4b8ad0ad4fcde66678ad15a5792d45b3e5e1324ad2b0f28673a049e8712b497a7ceb4585c845787d6789ea54cfa280e2b14aabe52db14b14b73a8e2627c9713e2b50212e93a3c73a067b2f7d81027d97a5c97a2c234e24c92756b0c4f88d9f52edb088ab656257538987d6d849e7aad8da8d9e26c7114b26e3663a5439d4628db67d01ddcea34798f2f588a6a14968db14b8dcf6ca2ce9aaf07f429624d8c710a751b65a15e2cd2e7512e36ac51a711025998e21c6da04439fc23c8b678e75991b6d9d52e16447d2c46934b14d9f41cc97237210e74b88f619d50ead1334e447d2c4d89f2355b792693725c1f63615ce715a81a6d2e7a1373d0dec715343d354e4acc71b626ce34d58a5616ef)))
(br 86
(k 8 5 12 0x16649d173d1862921c6068711639839bce066b4f8399fe3bd5e8b12143887399feb34b9d41c4778909cde6243037f9d51648442c73c0dfe486528b43935214398a59cd271fe3fe42fb2224865214dff03459293ec459f713699d53ea71119e9614a495bfe0623c51d3efb122256a31472f3abbd86cf0b389897a2c4d4d32b117aa9161a65733618899cc59a5e161464bacdfe186ef099a8dfe9f7d826d867f14687085bbd2e1872718644d0eef73a2c1fe4eb312135899c85fe2568ccce6a9f798970ff518de8b33c4788f9ec909bd16c312b348ef4d9172323be273521673d249e86561a45161e6c328c898f34ad863cd366936a1c89851a1c525ce8b368ff1464d5e6873a83d9863fde68734899933898ea8b38a7e069d)
(k 8 5 11 0xab8facf19e44d3b1709f9c53a4ce266dcbc51d4d0cfabd144cb1e4213e27d4e4d11e979d49084fc868e9d3888d11a2366f3d10e9d25e753ec2c12ecf77851add214e8abbbcabaa6a3a3ca3a7616fb04fa07373a88527b370fa4fb1d4e106db13f3731d6231c63c2c4f92f332423e845c2c538fa27d5345c849b034ebcc6992f6d8db55c31eaaf390851b6c4ad473ec0d9e1630334c77b6c40d2f4594b55eab218f89d206ef14e36cea1b6754b964539574bd1633ca709f25e8e753184bd169734d0347c8616ff)))
(br 127
(br 93
(k 7 5 12 0xa30ea5faa4aa84b4d2b3146e73aa1c3a95225cbf59a4c47da6146711f5ce0769314985b9e3212199c7c4bb9cca0e24507f4b9d65ab10f746cae25733408bf4ac8fc8c88899a8dce96984125ceb1093266a33097d0de495895424897a5b332224cdcea3189d69239c8891b02599d033373a8dde5242931195afc7d891d2491ace66a323e24687cbc87a8e92751ee534ef8fde48fca5528d)
(k 8 5 13 0x99bbc90888ca52ac90e645896ccdde8d0ce4f83da2d7e25e42932422663254f114a9622143accc9981d667119092aa745821f0b4697e2fe5b2b2160eb2d99c8526fb1922c491a6e3612b232469b1624aa4e1ecb2464b421e5a739d6660957397e8b0754861697498cb48c499fc25b334d8a4b9c1a4ea90cb616466369758848826d6277398499ec8f9acff2303a834ac6ab4991a5c244733d88cd2616073589de56bf7bacc958e79999e3dccf5f896ac44852625a9f58bec73c6d2e4acb133cf746a8c4a847d2a754691907791a35ee4cd1f32d190eb2d073a5c15cee7324a35622ae216669b129137334fa4caa9ce0d2916584ceab5b4fac66a24c4452e216f74f885c65267525aaa8fb4bac642d3))
(br 119
(br 115
(k 6 5 10 0x2672953c4c21c43999161293f92b334bb2c4592e42d62b311e538236534b3ec42997333f916c303798cfe2665643331c6d2ebb0bb9a87dd1c94a9c949298db3d1e464bb07b89a36252675da3502a3)
(k 8 5 12 0x2ec8f1ee3da6c4a9117ba7c47854cddee4a8cb25b2f3a8cb94b0c65ac44f888bde1632c65a7e8613ecb4b66623ccb4b47b99696cbc12af71525dcf66f112ba8799729619bc7d85d8bb40d4d3716230dee33e5afb9782bbec52586bb88840a144dd66af1369682089b2bbde2250c88a555efb136438b115e95318a923c47a14a4c443f92a8161c3e168d2524cc5dcb45893e99bee5e11ebb0ea97b2c99a232d26694a22fb6789f32d1910f2d25a4b4d22559623d0a6f19e33ce64b50f45c46169704bc7c4bb2c1529cb0e1e47e9644488acc87b2eee7f4a88593f1109588a169b094c3e222667f8fb0d4e21c46c948e73343b2d9ec9))
(br 123
(k 8 5 12 0x34d87551a61f65256323aa817e734de4642c2fce34794a4c5150b49abd1b2b126252d36189fa669b1294d9119fb0cca23f2323f2910b49891a4d5e94cad1aa9065889262550b102935f91f6988f86157d0c42d5e8f92c30c44858af8c873095ae986468108f95e460f697abe573705723e719184aaba42c24f1f2338abe572946acc4ae162430b4b92914995acc9591159c2d7e4bc4cca346ca44f66e19497cde43117d92f21697c8449a5f2b10b49a3e48623372221b54948616235491219bc465e8f06d95ca5a69f)
(k 7 5 12 0x2667512955ebec3222bb2221870f97891b2d118988d5fb3c5391391888b2652931164451a2be5e0631fe1667a357e234252c96192946a4d4648c1bce64787f0fe8123d1a42c2c42d26af1333994e266c921e57a3617114a867ca50b1272bcea49cd35897f2d0953f94654c9baa75999c453f2b1a69994d2ed8630c1d66e9f679531933397888a5a750c93acbc6484a9d4b147d4e1721))))))))
(br 140
(br 123
(br 146
(br 94
(br 73
(k 7 5 10 0x3a8ff48cdb37894a7cb361a34919fe21586d3075a287314a39d1652fb0d3253453888f1fe7d9bcda2168f3fc7fac50a2347da5c6da530711a61c8c4b93e468592ed1e1f64939db4eaad058aedfe9c831d8739428b129f371361bd7629c7925e67290479630b69b1c50d6231d378592e1247546bfeba7d)
(br 97
(k 7 5 12 0x735885d9be534510e8529c31cfa18e7da58699295a9f45893f5d98e8d33838a1691d2458ce40de71a2aed2224618e7d5a93cfe34c5ac2c34d8f2f42a6c8d84292d8e11ac708daed949a3a8525f74b07546d76521fc3fa34399d40e4ea8556933214a1cfc9ece4ca9f26a29e1e1fc46cfeb30fb48ccea1cfe8a2d48dc9cfa97)
(br 109
(k 6 5 8 0x24648d437dabc47a942168a073aeac4de2c51a1249f9c4a28ff4b18ea1a156a9b0e62345a9fcb14d9661cc4ce461d4e66f568b508a46d332192f93d74fa97)
(k 8 5 12 0xaeac41635d08d1f6bb232794318d0ab5063486ce0ca4a4fb2314b3377a5c0e7332c499cbd3e28b4728b4320e52c39d1653338581ce672946c99a9c4b86f39ac457cf628e97378850733da054f4591bec7f8671f61615df63ec51d1e4b87925e4226c57a36570ba184694e4ba3c2c52e097aeac51aff8988d824a6d1b570b13e8b1abce42c51a3ecff958a7163439fd1646bb0f652c42c2cd61ec979bc7fa95760ffae9f4b110b4bcf61feb14bcdead4b8b10e23ecf64a4de4de432f27227e7dae81bceeb191bfd360e34710a588ffaea6c428ff3f8850f67525f439fab53ed31624467e26d1b7781375dbbc44f641e5e25d1111ba1ad488cbd3e27c19696b50ea0f23e92e82970ca13e7113f432d68a27cad12e7daea361627c3ba469b136b513e2ed3626d628d0ea2347da4a5dfeb3))))
(br 86
(br 109
(k 7 5 10 0x25d2325699c3c398a31674f50d2eff11b4f92e5ca1493893a5c4ba1493a369224e9f11aa3143b5ac64f4094349c9f927a189b9193c46881286ff5a89f23c3789f42ad44790a971c986bb112424cc9b3784f13e855a88f2467b4b92b13339ae51a4e4939f64f24618529253657dcac525219c891a05297d813d0345888b5222fb2c9ee86af1338890f28f2b44443c51d1e72ff4683d9d4a3939a1bfd2e93)
(k 8 5 11 0x4cc516232310e10b238895f0b09744488c2e26bb1f6236464450e44d9ea31234dd0a24621c216463da6caf4588b0c99873468c0ccc97a4343445f61ed111fe57c6c88bed4616a1ca144dd0a46c458644495a147f8ffa489b88cfda612f131fed315e4a6267fa172b1137f837c1e172149a7c27cc39489f25f2313f1b8389b13ebf13e9709758a35fe085afd3e61226ff0c399830a3439b0e4611aef85d16221361c56b0b2222d6169f578958615d92e46bfc0dabb234977f9d526b3))
(br 98
(k 7 5 11 0x23446d34a710a53c4436824757be8a4c29582598c17e4d40986baaf0ff2be36a325e46c2043987395a355e4cd2117e46d350b0b4d82bcff8d92f7d9b48da35469f12e4d841b1c732e51a09b5a8a34b9f48784bd0dfe8d3b86d13e814f413e81368bb25c6d1363fd3e8146d1622db)
(k 8 5 15 0x4bd326d15d43836caf5d4d88f0db9784933d86814b9f41b6fb4da4e36cb11629b4ba3431c23d4763c2eca42d1b2c69a08d09921c48e86a498e8ec7266ef85a6c29e160c70b2c68e25623cffaed1d3ed31723eb0eae850699f69f25e7a2cc7f8ff4fb6c598a1a4e9f28db66d5c85c8a725c572e44dbfebab31fe0de814dcaebfd2e4dcaebfd36db3ec4427c7796204385d0d3e9b2567792b93a8c3d8a5c2c1d617434facc2e6ba49cb98889b1d831c9e5cd74aec4686db36811e9b85bbcc70638c7a3d747585acc46d66db12b0e295c2d6650451e86756dae51aaf))))
(br 98
(br 154
(k 8 5 11 0x997f888a1d06a30995196a26488c4d06f3088afc9716b3714a8316a2d4db13518ad28c5789b42d9c2156a09b42ad4dabf16a446268379a7c53d22519624f933176479f4a7bcccf13a9f418aea7c4dd1ea309bd743ead6361ed7697067d3cf64cd3e1ec2d53e23cf66d1f6ba833ac0c3ea8221cbe18c4fb1d6a43c51a9f1107d51a9f0309b8f8f346d3f27b818883ea8e06b59b840c854dad4a32946d23e46e2253ca78249eeba75819f506db)
(k 8 5 13 0x26c11b49292b529d5e0fa3d857d74c31b518a74cc99d245f9dc2d53e0774920d1aaf79b1c3d82d34948a345184dad66e0a33ead457bed062435323ec7539ee4628c5194e4c96a7b0f62bd4615d8da0c37cdd368d79875048a3506af13a4695d0eb4f37aeca78a7cdd1e4dd331455e9b859330db3942c274f61ecea26d1a4cd5d2665141bcd3f0314626ea31375a9b425d6a12eb59b97281246998bb16aada28559c8798fb91d147dce4f7498889b16a998524f6b5266733aa7d078f84693f3724e15a8109b5aa347611aa33ec4dad5061d45191b33236b59ba4427d6a7d88d9464dad4762ec8f1464fc6c4f89f51b1d062d428d064fc4f9d56a3f9b9ee06db))
(k 8 5 12 0xb3a1e930feb31fe4dd8e126bb56836926bb52887a83374db4c3ccea23649528d3242bb3cc52b6d0f97822721aea94f69712f43cf6588b10af27e0e891379186d97e0f3d1b634cdb46e0e77a087113ef309497d2edb25e52e92d31de3bd4a9b999bc1ac9d0f69f479030fe3d8ca9d2063b8ca9f13e0b277cbcfa9703da7448a7e9627d2f67598ef09e46dfe711de1c6523fd3a491a70f4dad4a59236493644d032d450d3989d2c40d6b2b5989d13a7b10a9b25e2274b3db249792f4d881d2cf697798908afa0c8d2f5da9c328fe2874b4f885444a5c3d3613a9cd2427e274b0570e6b14993abb10a2cf1125f0f9ba6da621e29d02399d4879e636ca5a9ce64bc44ceab58d9f42749227d1213f699b827537335389d899952ec3)))
(br 129
(br 106
(br 158
(br 125
(k 7 5 14 0x49c1248b5d85a9ad9e0595a8a3c8cb777a8c4feea16b392c96d620b72da6cbbb18991363792477ce43d9462dc35a4c928b4e84fa8c588b1165467b55d8a14613e752dac42ea5a5944d24938ef91816a6b91d369233c1469d77c8c5d8a31de6b4e85293e3596d8b499ca045d89f136ef58827d06b11de99a265abd)
(br 115
(k 8 5 12 0x3ad3c283374383eaec8b9add49a867a7e2e5b1764f84eaed4137812624d3b4f85acc12e4e9d69ebb3e8af03a93b4f85acc3da4c57855ceb4f3789dd3c591233a9438b9bd02bb4c8598af26a643bcfa3ce5aa50ba1de493ea75172117a498bd0eab9225235985b2bc1326b0d67d4e89d25c258b69f58ace764fd572af2129f351321ae6a194de8113abd5d85dacc89b14778f3529f41de6f5993e890d6282493e86b44a75173317613b350cf5d85926a819dc5c799022ca6433cba3cd3a8b4488b8b29aaec53d334ebbc45a3c588a522c4593b22c93759ab3cfaa3)
(br 119
(k 8 5 13 0xf2b31163dabc2d506484bd59929264bd3ea5c1ad0e13b2dae53e27e7d0d69a84d32a644191b1e446cb646e426b5ca7c9082ccd49dc84eea5458830d694d2d3551b3c5064227d7a27c4c8f2975980435b89ab5909e5360c69b1352ca8c42cb22dcf24d54628cb77508da1d460632c96c7908390859063909e4b73b4dad4fab10610c2572049e1168108b67cd4921033922649051a046f7999f57042ca3909369e7b4184c9213d9ac52a1d2e9d0f3518c309b9dccd022749f5e93513e4e9bc13b135988d275469925a28d3a8b4188b4d4458a340a6b33146459dc96af52e89)
(k 7 5 12 0x17293146abb14529735184fa8cd62265a1d172186c74cca3a4a04448799baf42bd6620420453374e84fa6d62b511f3e85ecb51210224213a998dace3e7d11651a24be47c9991fa0a4d72970c73588109d5aab2b38f8c51479d8eab117aa0a4d5e4cd2d0b15a84ecd6676d28224c58cce0f3b4f857c2c45ce41263592457b1cce1ac6726ec55190b45d249986b9d89d45cd4858b12756a27c9d63af69e83))))
(br 150
(br 94
(k 7 5 10 0xb516623536bb1664da4e89826c4fa5d6af311e13bb6d1d3efb41ac44857649863ada2dd6a13e8399c4d3a1330eb477da0c41acc9b04f936f35a88f0eb47147479373b7ddb5627111f6183be3e9f0c377a1e9626c99cdc378970ea9f7da0d6d58861a74c70b75ac7dd553a4fcc713a8b4fcce2689)
(k 8 5 12 0x5d96228d723ccc344ca423ca5a58b558c2c162639c489949470e2c38593c2d68e2d4b185cac2c5e622efb2e48909361b1c2c4e2b594858c5e167b1125d8b151dce518c52367559d1f1468ba79478bbfc5b8b59494f30c3689932ad59e3cc9fdacb5cae6619467ad433d6ab7a58e70cf4e89313e5ba2dcf338984caec4bb148b84fa2c7b418c34ba254647c4ed36b505bdb4de8bb9d633508b20c46d1641a6475678774e92b257474cd1773858ad48b8c32ab178f9ec2cd3222e8323f3758995e64ed1b1731f11bbf8b967a2d17052c2d3a0e29b588b967ad5ff21))
(br 154
(k 8 5 13 0x4da4c52b3c4a5cebb17655e676914a49d2c94c4c129bab9d76272b5106594a43692e890527f86d449268767a8c16dde0577f96e764ccbaa1ca3ced465d4338cf518a32d9650616e9314f36a8dceb11768f8b594851d3d8a53ca3a7651ad4e758828c49ac48b41d3c28e4fe769b58ad4db4d0f349890b9d760e73e8575acec49c3d62bd1ce41c77d2d9e3bd332656239d3389899a049488b99b9c9988189a0d4628d8a13f779dc5da64778ef67d2c2533b63932b11de2d4f699c4c9993324899bcd064cc2e68b99925cea3099a2dce51b147a0b777b3c77906a388339e66a31fe146cf3be67131133cd069913389b167220c9914f73aec529771f1dea0ccc738bb30c999ce5d8e71cebb249f47a226a9ccc5b916cf1cebbaa9c42ed3745d3373b16429d)
(br 144
(k 7 5 11 0x106a0aec5798620e3e04cd1e76a0b9d763fc16a839dd3d9e4d04dbcd6a20c4dbbc26ddf4f0835aaf4ca13651bbd411664ee8e276b31474777d3cfab1028dcf3ba78835d8739074f073cec83a7d4e161de9720e3e11e4aeaa3911ec307d08b77ad65620c8b04dbfea63fe8e7d9dd3c3ce3f4138a741acfa01b54a7945ced06c5)
(k 8 5 13 0xc518b132260557d96a2d44196a4f9dd1c2cddf0b589f4073a3a8d1262851912112ff5d98b4742cfa81087858c51f662c4c7d94f16e20e76fb44ac6926d0938590b1df294389dd1c51de6b512e878499073ba3bed62bd05abce3e0b5d5e26710b789946890c7899121458a8d0b594877d5c77a962633cabbecc708fa6cb2b55882ee6e3ee4e2d4b726e7f29519f69247cc5051b0d128d23e85a750242c77c7c518859067d106c5a4d3c4fd3b4e91f28c9dbcd6213b79ac4cab50b68cf77cfe52fb36dd427c77a6c73a64fb09f26de637af56224c5dc4c7f8235df4b06ba5d1d9ea323e47d0b217754091328ea34ca742de763ce3e29e49cec49c3e160579da6c9dd3c519830db631df3b4d926fb1061e69b3ecda5e9e47d957a4a668eb13e90b44c51bcc0b6b3ac4a5a0d13a3bed8b39)))))
(br 98
(br 154
(k 8 5 12 0x27cb122228d734f1624ecf626d02a712d588b15383d8facf056c7cf69f2769b6d9290ad3aa3c678a723d627d51ad40f7374f8b7015ce6b79ba6c245299b9729f6d8368afa984e9b53e8b1327b5189b9f449a748fd4ca789b6d8af519ec9b86b28c1ad1f5acdcda2953707b35a66a34ea7d06f30a7b484ea9e661068b89d5393946cd6bb1764cc4e89ca3cd73ba984fd5e3654c35847d3ea73b53a2e4210f53cac2766651c53add1e277691179dcf44ea57471074eccd3e8b8989cc4d62e7)
(br 150
(br 127
(k 8 5 12 0x751628553a9e5db9c6d8b1b089f2ecb3a3e4dd1f6dd3c8f89b2c5e717a489b22e26c9f299769109326de66d09326cdac7aea34539370b9217373a9edb611a6d28e51cdadb0dba3d7521162a74dad4908c726e2c6870bae937242a74d9762d69b8bb28737a3a6451e6eb56da5ca594e22e5b22ecb11136cdc5891a29de6b50fa29e9a50c5aa7e6e1731b90a5e8e07d9ba344ba9c9b9622345b9e43e91a9d14f37aead652a3)
(br 115
(k 6 5 9 0x499f67b09bbce66a704dcb93da94da791174f8751642c9ac8b84ea7df66d4989dca53345c4c4b8af3685b53827e1642e6629e527321e8f49ac4176539ae7642ea62ec4fc2e863ee3721)
(k 8 5 13 0x4fc06b52d3e42485733b13d4ec5c4ed4628e365244f89f959b5734716216f1b3a8db22653b3c46cea9f228931ec5b9436d97233c7736c3d8ee5b249f433c8a892364f44fc6ec675a4858849b3c8ba7e2616c89a4a442e49d89d49a7e4e1b651ae67e7b36ca42f8b11234752d9613e6b0d67b0d74b2c4db06da6cde4f52b4fcdeba29445d5eb104fa966ea322e1f46fa693d3db6e9242d471b62c48fb6d232931c1cc0eb294882ca44f66b4f93b16213eb1122db3989eb74d83da7d47370ea28d6e2dd62a75a846c6d6d91b0ce8bb6e931f18e2ddb66f16216b1b85abc4ddb62c84fa954b1662e1b72918f1723f4fa489d2961d66f2915e2753f0bae9ec6381cd629f18e59ae83aca4c7a4a9d06f3)))
(br 115
(k 7 5 10 0x27c4e89d3789f7989f16efbaba0c2dd3e3eeae1f6810f24fd5c9bc848b8fb94a6e6d3da4c578993592906b4187b57cdcdebb16e579471bc9e484d61e50646cb789a2c0ca834e8790f23ccd73309ba74df214094d09d99bcd16a7)
(k 8 5 12 0x4ec9189f3685d53a6c234a6a8e922969f13f3d9074fd3e81b4abb2910649d6e25c948af65a2d9e51c4089baeca53f1b2462f89d8b529c5b93c19d266d89d2d9e4ec499acde2945a9472920f3b129359bd3e9d14e47e6e224af588a715e8b16e1606fa7d2422e9f3910b37d74fa46c99cdc3788f927378b9ec2c5361169157c2c518a33da7cda18e6f2669f13ea34e84ca16264f66f10622d4e253494dc7c24562af0da1b53a08393d0e9a0d6810db40ab4ea9f5a84fae45ca4f1710b5ca6627d6a8112622c9da526f4d94628d17146915786b0d6b929a4de765f4fd2424c1e5479ba524a5169b3789b1228b2530b5789336c6b4fd751af3))))
(br 94
(br 154
(k 8 5 13 0x1869718677cf4db1867fcb425dff2109f1364bc7dfe931fe5e45a9c54a27e662d4c316a44d753389861b9c5ec4d9415e516a590c7c4489727c45b9e4333a98cb106a5116e72a622dce899ea7432e42a984b98713778abccc8d93f0de8305f1bd4b3743cf44cc8da0d2e1942f8ea7d5293327b4d4ec85cebb18e619fe3fd3373899b9d0e4cc43d0655e67590ef94c4c738cb294ff8f8e799c86a618f294ce2254ca5147a9abc9894a4f04ec7e66276b4995066b27630d8e4cd5708941adebaef2864ec4ed34a989d5dd0e4250e662772113b33abb9e7aa7053a673b1d64629d3e247330dea74b89f43c3581f51f3b4db0d6a0c38d8c339a5c237214ccde1d4e69f0bb0a50620ce29d2ae25e5295a9c43e5215f9dc868e8f7391f1760eacbb4c5c69810ce28f0e32943d36b516a8fa9dfeb1)
(br 90
(k 8 5 12 0x12e83a3c7c2d29f9ecdc27ce2ff0b38d888cdc52c6e7aef0f6236ef439131ed663ed0b4788323c35a671338a748984f8e4fb18e1ee6f3d21e16d3f293c8f31df0b5782756efb045cf4d622cf2f39982d1045911694847a2c79d3e7b5310e2c9ec3fd0e11eef9ec2cfa1fe57266451f618d16439947f9e6751e67da269d04fc4df72938a9c54e769995912edb9484a6769f13ea727671a384f92e8329ca3818e8e836393f3b798d30a73e88f3894387a6dfeb1)
(br 82
(k 7 5 10 0x7d11e3ea2c7f8459433abfe3e0faa19c46d91387a3cff94a4c484fa1f67194837b9c7d8fb90c6c2ddf72932832a2c45a2275227297faec479134190b1f67b2168f249551f699c4ce29d1211ff1f4a6aa252fb116e73e93d08f389433cccb215793d13a216e7a19e72121644e530f418e74444b8654f58e106654ebce66a7)
(k 8 5 13 0x47ab41f63ee3665909b6bb13e998ad23e7d994618ff318cb8f8c385c6c4f8658fbce42890ca43a747f89f1f631e728f0fa8313f339dac4242e73e879c84c75783e8e779c8463a3eb1418f331c2dde7533ee66a70ffa78ffa584bbfc6d89d6587d73a2cc33ee360979e9e47fa4ca3861a5c939e879a5c2c4f92eb127a9d7980de9f65cf47fa1c3e8e26593b2529eb9cde7fac42c596dba1851dce2767a24c974f49d99bcc4e894cf4b687d0d4e75089488db9988927c73a9cae2c2bb21f2947851e2e53ca427d231f7f9294e921112ff12e9d1e648490d7cdb7fc7c28689a253b3342848536ff13d4848ba0e3e5ad430d6f399a74899398b9172a747478ef43ca1cce524851f11348597177faec799217393d0f3a9c8494c3c79b1d0650c9e98ef399a9ccb55))))
(br 88
(k 7 5 11 0x27a23d67a3d4c418fa50e421f467c851f3b122388911c6ba1064d9b4f32908326d6e1cdb620c36ca4c71362c91b909955e0393596e2ca0ca7276164db4ecb74194f21121266db9d846e3e1b652835b9c53ef31a610f4751821ce3474792928d4e16e8723ea3a869a984a39b67d29c3c8393690b11f472c9c536ff)
(br 103
(k 7 5 10 0x13b42c7d4449dd84a7a771b16147b0c54c4ecad1b9aa8ca39478d8b0a428f2762e1612da3c9d29ab09644ea87219d8459b67d1b64508b36c925cd244e95e45ca3cec419728b4f9b652fb14e0ea4bae454e6a2dc4b94e31a59f50e29c5cc6e426d86d2343683d96529baab546ff)
(br 83
(k 8 5 12 0x8b1364a4c6a50794588b99adc47cff45a1c7f8459d4ff6483e9e4a35b83ce427d4388b08b7fa9409d216426545adc3cd1687a995c5798e3cca652c573cd0e0f24395c90bce3e2dc18e5952bce7a7b1de1e6751e67a3bca4ca445cce264f452a87332e6424ec7f9d47fa663cc9d93642711e650ca5d4d164ce2650c9ebce42654e9292143582fbfd0e7513579d2479888bcd0f3356a7c294799d53e13f3d13f5d3c91f13a9f09d4593eff9089b93c39bbc87bfd0f0b)
(k 8 5 11 0x839e8a5ac825e933da9c7c21d3e15943d263f290975993d27b694fcdc13c52a5e7a5762215ea5177b2a768b2ce36ef056a1d2110ed3045c8572db4f92159bfc6190f5b84f54a6b0f6a34f89f2265ca1c5ca8c4f89f51d1dfe28ea315a5193d2773735a7de613ef30ef2e477a6dfe09b528fb3d79a1c7fa867983da6c4887993d169f268a9a36ff22ef352c863e2564b953908ef4acb711a4a4ae9b36856a7c27d4b21bbbce6614b1b15a31cdaf31434f89b1062e5169f09f388b97f96d4a46cff45d1f2107d5289f418ad295de08f4dbbc45a42b97fa1e169d)))))))
(br 135
(br 119
(k 7 5 12 0x14d36c36d0230ca75ec949689d5b85ba7458a9d7ad5092aed7a356766dccc4cd4a23c52ca57646cea1864bc848db6d6a2bc6195e21511a2d3430e4246db72d0c3478634b88f25d7614e9b222c343873a3d62ad12e25283528a730d0e29642a6c9711e4baeca9842a3d4a4b52e756d89b23ca7abf3958af64a2f44087d4e92153b0dab0b)
(br 127
(k 8 5 13 0x297211469d1437d8bf28c5dc85aa8b0b51972524a16b35569254dcfb2d518c1ce44b51a4bd4c4bb1526db12b5192b5d89322249a5db625c4d92f2d5a84943ea6b134bb1c9a889a5ca589758cd55a4bc3ee929796b6d8a36cbb1ce4965e1fc7da6d62d31252268d24ab15d91324ab14ba4d7b2903a926ad928850a7276a6936a8539a72d11b0812929792d0d36242a19534bc9526c51391034392b558e04e462bb1028d25ea600a66d2355abb25ea72562a4db64bc498db4d94e2c445cbd7629ca1d252efb1360b1a1a6ce226d4eb51761f6b129d26d50ad5d89729d362c6862b5a60856d9a6ad1b69749c957b0b)
(k 8 5 11 0x2765b5318a294933e8bf5684ca6c4e9322e49d5289d49a5c2958abb96c2c3154690896b566224c2ee5b21568a3274629464445158a9328cb2c855b2540c5c8590b5169a14a812ca27ecba2d358a26c8f10b47a4c21616888a5aa70b9ca0424ecb215690b1362c47da488b2bc57b3d72b52922649328d72c596b6c5892e50d022046194e38a665e41d6af4b859e42b52e1d52949b6e8a24cdb079499b75312612ea5979629d11316f2f4eccc539b6126af58889d4c49b6c4994d2e1bd1308b996aab15dca65a23c42d62971175d8b142d1e44d129d0c341933898934cc20d129758a9daabd)))
(br 141
(br 125
(br 94
(k 8 5 12 0x89071528715acbc5ac4c96a2625cb744b54948899791327a896accc2bca38de8332cea12e59133187479789b7fd9d6a1d43acbc919fe9b0ef4189b44a5daa15c0e29f998af071a3a3e461369fd1dff5d1ff2192ac458a662753325f213a8e71ce794868a12977d4ca9bfce7133458af2dc2bd6e7715e57a984ea0ed64a4458833bcf2b731cbd4a4f45b8618e279a2ca49f8999c5632316251652ff928378ff58a6c2c4de28a6f4191344a75aabb)
(k 7 5 10 0x5ccce5ecf19f2509d2967a0cf529772e56f3397b145899e51cb9628cf39c9d27222dcf4d2672d6a87fa6c5792d7fa8ccf25a2a67325aa315b29aeac64a0ca4eccc52b3c7f99f2513a7f852cce5ec590a7c25d9e3fccf1337389726d9e4fc379b44f9373348562ad9285b88951d243e8e725b2f48e93330979133d07b51a6739a4ac44b8e73c858a5d234b42967b114db3daaef))
(br 127
(br 146
(k 8 5 13 0x1436d9d44d9536d8db3aa14a384fb4d0a31c38b6c5191f211b669c2e5ab108b15d3ea5ca396b3c738b39697628c77678e785b542fd0a27da632ce61a6854b832dde90a1cfe32c4ba8cd32ba25cc234d96b30a34bb6c25c59c8ce732ebb290cb7796625db70b58852496ad444ceb214bb6c91946cb678bf12edb17e779536dc2c1bd6669b2c25d46e75dab40612b626e76588d0eebf090ab4ee9751890843a156a9b2269184c9dd7e1f43e9dd2ea36385aa7c0fb2daea8c5293e5d88528f2d12da3a7ce6bf0ad5181fa48ad15a63428399acaed0c576870b1466068690d965a976db141368fa98b33a859a5db612ead1cea51a61952e6d92b36cbe897136d3bfc868f6528a5151346ca57611abb23c599a69f16617729918bb27e911671b5769f9c52969a6c4d87994a5d62bd)
(br 106
(k 7 5 12 0x4c9b42929944db4519764b98a2ece29d0978589b5aaf42d53e62877a74c518e77843bbc9d5ac2d362249d14997a5c224f31f5989733d4653ce72cc4e92ebd5dd34588b32ec71116e74e8a347ccf5acd48f96609b63afc59ae42cceb1f12167a2e9e26c4d9671f0bd3884baf5670b33d6b2d)
(k 8 5 13 0xc70ee525b65da3e2ba7d5fa64888db12ea35cad425d76226651a64dac56abd09b16634d36bb3beca1964b8714ec7c51566bb0ad0ea7126a52ca5761c6175d458c714663a346dae4519ce5f92e216aed2cbf0ee89a5db625d1f17e4ba175d63a658a36ccf136598f334d0e89a74799362f443b1da6b109f34cea3cc5e93ed3588db09f6d936c762a14628b96d936598b36982dbbc23cb616e565982e50e5b6dd1c569666dca546610b14f8a3598a3146cf6d8949469d26a5e9b61e48f2cac4e217b4b36e261361d4bd59c2c51b3dde73077a6e3e2ce1613ab313ab94c8599d42cceaef0e6b12862267d77b3db61b71362a5d6b2d)))
(br 121
(k 8 5 12 0x2dd321074f518a508346abc46a66266a54dece2cf37b28af42afd8e25a8308d9ea649389acb49ccf6de2fc9ccf63eb512263a5a2b66b334fb14578af4589d30c25ceaaf0f20e29d52a7c1842fce27557acc9087d45b1c458a54e8854441e506af15eb33abbc4deba1acb545b1452877a952e13e4bd0a52a0c1c4ea1fcad52d751647c90d95860659e93a8b0ea27d628515e4f88b4d9cc0eab148506106a5778779d4fa975aaf65a09b96cbc3aabc25a71172993aacc0e6b50975ad6a5b09d52a153614ab50c279242388b34c9d426536b157bbc618c316a8b4288b2655ec716644883162af4d840bbc1d4815a986831868916a2269a7d4baf5ab0b)
(k 8 5 13 0xdb13625d76a514a10aa5908593c85ea950e17aa54e88310aa515aaf10620d4a976d93b091132db3992e7513e574ea1d57a7959ad427c874d92d0a543a6d0a14a589b46d94b2d14a294da36cea26d62715789f26c40acc3992e6d962511631767952cb44f9662c536711659c84bb6e5a36c6d9d4b138ad45d85da952e16a872c5367d5e84bb2c398b34b9d44b96653ca79bd967f0cb4f837d3c59cdc6e52c48eba5acdd5e2cccb2ec1cd96cf4bb6c36e72908bb17adb47ac55b250b1162875e92d4c93a214af15eb117a2154a57a345ea7a9089d9c90a1e4e6b510e5887d2d50a5783d5ea5d36d5))))
(br 105
(br 94
(br 127
(k 8 5 13 0xcb20f1322e22ecb44cdabb1964e54a2ec52ce6771f157b2a2625c4d9265d92f3b5887d13e4b926b185c94aba4a45d0e09731bee5e4ec7d85b45ceacb16a1fc3ee7e85136b59d87d8b69f3a9c4598852b53e0bb149f536498fb2764ee7e9b24ce3255894b2767d97713276525f6444a4bed772f0ca2d4e23ed12b19494b0339b6a6cb297490799d563178f8a504ea96961b6ae4ee5e55cb1a9897a9692fb242484ea27c931267158c941c47547847ce29d59ad6172d)
(k 7 5 13 0x2b3532731f061c7c63899a952f2f15d389629f85cb4a290b14585a3e4242c898b79792f85a3c0ad295772f358b514abb899330654f8734b9d4b558ca44862651c2166b52a3d9651c5a93ba3921288a50613f330ca51c27e8f33aa9435aac445d33aac4c0736f2d2bb2524fea74727f33aa8a3ac49b14a6d10658ccecb2f389211138b9762de6755216898b2cbe668544a765afb))
(k 8 5 12 0x5dc9c6590b6490b216b949c8449c47a533fae90b2168f90a7c598a4acd628589319626ccb27e76b10359d49f49c2e42ff1215ba1629d214f9fe4bd0b12f25eb7538bf85c5c858634bc90a7aa7479494fd11948a3ac4774ea7c94852ca54e16d3a28b0b909334a5112d69092153890a744e9bce256c2d3e14e8b14f1163bcc51e5e8b9132e66a31c8ba8c63c4c7dae6ba172a31354fc4cee0b945c863e21c2964a16ce29b276c7588439662c49d3ed7451cb72185bfe5ab5))
(k 8 5 11 0x14a25d96275ab330fa4bd2e2674b2669704f9354e13e4ba9e7a44d3a8b5a84092f4ba9ca68a71264bac65a4b4974e9c461853a5cbf9e9f5ab0b0fa09b618f31166f359343c94b3d2ba21d2e9d968b12742154a4c93b2d0fb3d10e7992d25a3e92d0a976abbc3ce5a5e84bc956a272d532c24d7adb8f84ea945393aab8b3153269134ea2ebab50a7a9962134a72c65a0939ddfc4d9275f1074d8fa975ec9429c9d2cd6a2f41f52e9392b561624a9b16a518b2cac89cd6ba24a9307397b6d1396afc0fb2525b2f6d897cb44bd4e92a6c55e761f64a9385a5d8aff))))))
(br 98
(br 150
(br 129
(k 8 5 14 0x1851292e56a20d374a5f62d4798b999b9cfbb89b422d3e172a527df613d56d169f5a84dd3e62522fb06b4f92648b9cb24f49e9129f2e420d3f3709f448ad14a569b52614ad545b9c4de666388b2b4b297b89171228b25c5ca52b52676d9ac4c45d1a1069b7d9312e56a15e2bcf62e44d4fbec27df6972c9172d44c5fe9706916a6d98d341a459225f645d8e2d5fe0973d9f45a9b5725b1064b939136991fe6d5a84f9065916e9b7dcdee21fe2b56b139aa8c2d4ad0b936cc5fe054eb7392c89e93256966e33713e27e9eb97db6c2e6564cd2e2642656a14656a7cac8ff5c9ed2f4f778172a535cac2e53235453ae53395aec8991b95a2dce136519260da654fcdc32ab2990a722e7b5296515e2b42b66e9f378834dd5513290659584ceb248d46a52169e29f530ef3190b37aaae5f721)
(k 7 5 10 0x49489a4a24a9b5a8b924b134b92512e9332c46a5228d72db878ef121a7a6427e421cf2195ccd318dbfc5a88b87d5fce4b2266bf9abcc5688906b5d852c2d2eb99084cc2c31a8dde4e5290835b946b96d844a8cb91394dd4717146113299ebbc051a7e6f594c89913252a5c67a5e8b14a9f5c844937299ec8636fb))
(br 125
(br 158
(k 8 5 12 0x3da5c731124e4da9f14a2955e538a50e66f4f82268a8d5d9454bc9f0b24a93ed551bbc4d87326e9b06939a7d5a1448d4dd46db163235399195527e424d82251a6d0e75789f539cc4c8e72c84889f65abd126507b91a2e2545bdd42eeca6d378409ec3da4cb75782d9945a8a5909ed3e9b9b84f9ce13e899bc843d836a567216a2d4f6af0da9f90a6e522529ca949f07b4da8dab0306d2569225d29a288351426d6e2253e6d11320cb245cc28192e8132817dce991175184cc852f77132146691ce9912a9f9cbcc4853e2649f4182ba652a9b5a88945c5dd442be0626e7b8b9031cc8305a9ae56954fa6c4ae923bce615e3bd46256b54fd245192a999cbcd1b1b)
(k 6 5 10 0x46c7b946ef09b5a855656b91724acff16ab990d34fa2055a1024bca47794540836d36a37fd24578db83ae51a1734d15a9f3bc5688d2b4e69b8a35cb6def25))
(br 129
(k 7 5 10 0x132949294aed227c90ca55a0994d92b51ad45abbe1e29d4d19e23e2e214ad53894a9c5389f5ad34479174fab5171373cd479846de6a3779071214c8264ee7b51bbc15e6f998529bc8babde653dde8d0c69f851bbe723be42b591889c5c9592914e8dd452b5706aa2cca1acaf26e6f46ccc4c81eaec95a2c53d764ad4e7daac844d489a42811132483ea9cd32922e79a431b45ad5cf3d)
(k 8 5 12 0x132738975ac6c4a52b0976dab64b0f0bb8d86593b6d8db5dcd415adb0ad5fa146daee6b2b11a4b92109946b1d3628d965d84a52e5d9f44ba52ad14612ea34c9728d6dc961eff0db2929f1f4e60d28d9c81069f409cc2053e1eca31f89f11a8134ce56a2d445dde8d9197d16a8bdbc2dd322d48b88bdcd168d4fce5ce27d170ada8927b2ad422d3e0bf4fdf62e27a44d2756a7c15a9f89a7a8b5ab9e6af3046c3e4a4f52590856a7c4d53e4e58e2d44955a9f3dafc1edde63c8c9984ce1f35b481ed32c74689713e3bd33355ac6d4624ead0815aafc26b1b5f91b91b1de65d8970ad5d8994bc9426cfa4195a26c56a5c4c9728d92c3c9aa7a25492d349f8c725e6f3d4c8a35cad5b6f7))))
(br 106
(br 125
(k 8 5 12 0x97ae44ad315ccb409b99aa5120f29b25d2b3d0bf2269bcb43c9464ac4ae5a1bd1b3754cf51222e8d0a395cb572bb11a0de8d1472d4488b9bc7788912bb68b2a354cb57217e4b4a354ae45497a42cbda2a564b0f15208f95aeeda33c1e6569986f4f8548d6bb4d847a6d46899ec0c4a839a8d722e451a251a224468b29f5e8b92343c8a93785b2340f6a34fe527d4dbbc4da924a54e26ca73eaf64a136b5149a8bbca2881d24b20bf393c89b09b41c2d52951360f27b7793f17a655388d97a792ea651338584f37a35521e44d9948d2363284f3784893d36bd4fa267af7)
(k 8 5 13 0x2d451a24fa2d65ab919e8b96a2d45d99e7d9a83ca2c25d5227d1b3319ea34484cd2b45b3c4cd1622c2bd9f2bae9bd2b3d0b530d7248c28c51a2516e726ab59e84b52e2e56a48cb54dc6c30ce7242618b373a54638c35495d1872d4da267b0312d49492a9d870f85bbc172bb05dc4e661335dcac56667315ccb6361ce1162d59f5596ae60614e2a666aacb48585189fcb666895dcc42e52e255520a925aa395a66b95dc961eff09761861a073d5c87d2d4bb22626b134f8894949ccf58f375f830ddf310ef2fe1725878a73bc9894e18e4da34a761a5414ec377ae426cde3e97a146c75f89115e4daf51a18e4aa8c2f51231c7f858659baa4518bd54a5d86204892544aaf4779f4548a94a944619954e206b95acf43bc9faa67a08254a6d7a524b9a295b27eef2e42e4a946854b1e0e42d7e95aec9646f7))
(br 94
(br 146
(k 8 5 11 0x9ba6c26d2f290974a856a5c53cc6af3a84bab576db10b12697a6c4dcb41527590ab5a629c137334b89788d6dccd5abb16a4846da529b4b85aa6c850a74da5d2a525211214ba1c648bb24d2edb56c2e1eff1331f4d613656aee4215e18d2ead15a0e52a1523eb6c4d8af42a5616930c33c87930c25c81a9899cbc3ca5e52434aa9c4a4f2bb87bec21675a28ef484ff3c846cfc1de9b46861136a71666d91e975ad24576aa1370f15daabecb54a8e43ecee3e9e652544ff12346ca4544b27f87f21ebb949f552f7)
(k 8 5 11 0x43cbb02255b2169881b254ef3099cbe1e45c8993397ab5a6ff094a7d33329331e6a76485a8b561c3c29de62d473598972ba739eb252a36c9b90f998f353b2487a7a12242d541fd3e6561b4d5af70d37d8fbaa85791e27da62ec97a2e2529f819beaafb10353bccea4cd0f039becff3aaec77a270b988244d344bfc14e6f44bec08bb4e27297f897a2657a242bd13297daec999b643c36e16c93a91344cc425e0646c34e8a29ccaa90a29bd13297d83be36c979cf55b2d))
(br 90
(k 8 5 14 0x2b5fed31de5c86f4a89925ca71a66d92119edb4bbfc265b62652a3bd4e254771f59e2527d4bbee9a484d30a367b6c30c97909b6538c367bec12ac985bbd5b0f093a7b5117f5d07dd5e7a42d5d4d93d3fd9e3d27a2bb2363d253226cbf08d05fc8d8e4fae9e652484ff051afc9f8f69b9192342d2e28c13e929b0de5749e8c28134a5db7293e848c9e810aeacc26e464bb6e5269568a3276878ad7db0c5193761a7c2646d4289f61b1c69a462429785acc146ad93835a644c92331abd0adb5cbdc6481167504bbfdb6cf27b0b6490427afb0db3261636d9eff34cc55a2cc4ad164fbec7d95a988c79ec0c20c90a2d1b7d890d9436ecaff276485f7294c477cf606cf1b60eb317f90f77863cf6060eb3d07598bfc6dbeee243c6d92eff03ea5ddf3d90c2d732d)
(br 123
(k 7 5 11 0xa90a95f93b27da6ff21e2cda694973451522a469ae436d7345be9943bc97926b3918b327e4a5662527b2cd3f135f84a53649b0cb31293489b54a7da6152186811d5732115257652ef7d8a2a532315227c4f8954989f24cea6f5c8a2d7652fb6dd5469881948499d457977231261d5770f5c8619fc999bc5d85dc7c13e1edb5cd45528d)
(k 8 5 12 0x11711754ae45485caa66625c9f0935c89347aa61624c49aa577211175657615293152bb0c90d22cd929712e4f926a9858935d9d642ff0c9428c91268b25c24d72cf126bb9094509b2fc64a550acf126948b92a28d40aee2e0debb2ee37a430b1762053625e6312b2b99b3c518653fa0ec311a478c3518cf1467f90a4d5212f330c9a288fa98549be52930814d92e152b949b3db630ca314628d86bb24212ec9186a9a2853a6d0e08f5792f2308f61aedb70b77899cbc94c5c2575954cb42fc5fa8e56324bb0934be92a91922a65e7585c844cc2a6668b5f843ccd2e1524592f0b4989328c51a7e1a6669767899cb496a5c516a64b6668d5db6dff0f))))))))))))

def rootR1 : Nat := 0x40002801000000000000000000000000
def rootB1 : Nat := 0x15069140000000000000000000000000

lemma r_bits1 : ∀ x : Fin 216, Bit rootR1 x.val → x.val = 107 ∨ x.val = 96 ∨ x.val = 126 ∨ x.val = 109 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits1 : ∀ x : Fin 216, Bit rootB1 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 120 ∨ x.val = 108 ∨ x.val = 122 ∨ x.val = 124 ∨ x.val = 114 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell1 : ClosedState 216 (rootR1, rootB1) :=
(br 93
(br 80
(br 148
(br 82
(k 7 5 12 0x21e971039b93799a2c9b9418388b116bd8789720e87a2cca30c61a4c8b7fd94879fe10f2b98c9710b43cfe7fa4cfa1ff372667f925514af0f4587161d3c254f6254feeb2368b81aa2d4121f359989121e194ee8b6191926e879170ba8b3b8bd8c95d06ef0ee0ef32a643d92f07db9c3cca495197fb0d2e14b3e97c3ec3c3187b2fbfd262332f2425f15d06f7)
(br 94
(br 146
(k 7 5 12 0x4ad0311ba3c1452449d3c870f11d59ac681cdc1df450df419592b5065e283619b91b3ac4252ab3a7da4849098d89a90e1e4766e515090a2c66cf1b3990946c12659d14870fa7d4c77a363bc8e9be324cd1b7389323a7113a32acc8ead623e9f33879dc7f8abbbcff8d899c651ba7897c75ef3b21255e9e53dd609d499dc87a3def07)
(br 74
(k 7 5 12 0x499d4831167b212771d220c7b738ef9b83d99696186ef1d30f21873a661239c0f6e79883b955d34ba28c33a44590643cee43cf6e79ad3c4c83b8f7354de02f708b2b68f0c27f328f745c97a36633b84c8994789bc2d268bcd475c265673)
(k 8 5 12 0x474329fc38a5a4ac57878b30aa718c895d6c96cde3a6f2668d8ca56c5c47843126a9a4883a0c83cb5d22da551d31d24632c34243988c9cc749dc1ccbeada5848ab4de07773927618e473c248b847b0cbe30dde2242b96cdead3a8e7073190b387d6c50cde4ce1e07b599870f9884b5666f8cbbccb450e798931569332b441d4c99883a99a447b0c6187780bdc3b8911ccfe30c8b89d618d506e710b398ad39e2f372a87791696ba4a7943838879dcaa43c45933ada86e784c0430e1e21e778be8920e53ce22af0f80a2dcf3132cd43fe7628e93bae6221f5339ceb95849e626523e860ca3996731166e9ad83fd0c3987375cc436c65061ec1ed66890b393c644ea234328661cadde262990552b498ac26537d066f05)))
(br 76
(k 7 5 12 0x8b20c479370f66577841c25cf4f1063d8ca5787b47bdc4b4af80847a2273cc49bc94479969e2173707f2bc57e1612e79e875d7c8dd2c57a6b3739e56216eb0fee7839cc0a628c2ce690832a2c7f9fc20253858518d9ce960d27f153859331bcc64252a73758731bc25487cc6974d22e21f4937cdc50d0184c85dec5)
(br 58
(br 97
(k 7 5 9 0x1ccf707347bbc47887a3dde6d107928e441aa4879ce1d2733690f13ae70be749b4de3b83997c484e6ef47ab47b9ce24c2fbde1e0be275cf1d928858e73997d5246c9ac1c83b9c3288f839cdd29511e39ad624e7310645ce61dd1eef1c883107a7a3c8d92f49e164bc8f839cdd2dd)
(k 8 5 12 0x6124297061978a624ae91f92f0f043ecb33495d2bf0dd495ce90887a8b330db25749526f073c1e4a2a61245d7e2563ec2c73a4a6ec5c6e885a129537657073f87bd3d0b0bf95917adcbcde730de1473199a12146950da6941e4a424b18de9dc95ee254243659bccd2574bfc4147712a154d284bdc8e85f8585592ba4c215474c2cde3dc878f6dd1ee7488bb75126d29a3c9783ea8dde40c37899c2d179b9cd1e125a59ce531126f628b290739a3c1bc37c5c7d39a25ba2bc779ec56c6599843cee32bbc7f51d3d2a2a4549cc8d8a9426e64dea6ef3a506b7))
(k 8 5 13 0x13595c241bb2b4f4dac321224c77a749561bdc4480e4aa98b9cdd21e5f8ee95c252a1cc54e62549126f6286ec8448495a08dd255d28b0959a8dd10f3ba56570982895c842566221ea395c256e5d0736e81dd3a552a64a2a44cd162249ed3c50e669e974a937893aa63ae76282750743dba8b2430913a20e7325631a6af736c960a45c45cdac518b1d5b8dd03b97d261cd1e23c2d895bbc8f399b5ba1ee6d3741cd1eef4ec158669)))))
(br 76
(br 57
(br 155
(k 7 5 10 0x929f4a0cc498d242aa3240489d566222731828aa9be226d202145017bcd42e844c640be7b30cc44d6630132814cde8ca0c98a327b91980a3caabd22644e021f656222f79e9351ef2f578610eb404ca5f03dd3e6259126199551e951278da26808ff8c898c8498c660a46c93a374f484524ab19a087f97c959fe909bc80bdc9584f2566fa7bbe22c5)
(k 8 5 10 0x42c83880c469e51e5f451112bd2a4458a262506129529a2129588b16564c5211ff092261bd018d8cccaef12b20e95cc68a4ac95cf44788f49cc449c95ee4ac4487b2434795bfddf051058d8f7a48ef414828ef599bcda19498a8f0512647bdd7a4bc4191147837c84f6f762c648c8629bd258593326719283258b84952b4183862c66564c499cac82882cc58b2118a95c6485a67257f90524a6d02ac65067791792af4175172c89eabd4784a54282632422d3f87f2328328b1636e7))
(br 127
(k 8 5 12 0x90ccd112624961248517a39949084ba8e6628261d3ea32b089cc51218c90d1e570522e0f75188cdc6194a52d2114737a3c643090717e17cc544cc6361132f0c544a5f3107b1fd2a25c7f62cae222570503da5c7f3a875a4a9424cea3d8893fb16423145e9374858a6f11624cea294f63f92184d1e3228e4dea3050be3f8de22d7e3ed064ae7126908a36286f12b4aa4e624ed2b26ea09f64a4c497d24a4c945183da95263e97e32f7)
(k 8 5 11 0xde5e8fa97063578be3794377a2c9292e4947bc3d139886f18a590df5d1164baf63220af71ef3d28e427b09a2187b6282f8de8b20e832e81751198b151222444c4caaa4a9accc4ac049095188b15de21eaf18a26f43528fa9712a242b9cf4c54ba0c41841a360a6f7b86317e2fa2c5f85f449ec22cba6f0c64588b37a02ef0fa2bc8083f31a5cf618cdef732c6c20a4961653368834148b9fd8a53d2a4cc878bd41d948ca2e897786f0aa1ed2a9318a4a9214ba0dee8f)))
(br 94
(br 140
(k 8 5 12 0x514513a8891fe7529c244794b3892f3fc418e68f3ab0c1c5860733ab0ca222683510ea898a0c6e5f3326e18684cbe364249724a7f7f93723a7129e4ad1d414e65112244d06a240e024dc87a5e0e277a0c6e66e70e6194f61ce66808514ccea4ac82a0c9dacc38c954124b0111b9792b2ce2ea0cccde141b292b4cc8b93ce68f61bbca29223b83aa4d1e2be7323ea63fc3ad244768325298ff0f6484ea97619434bc4ae3b2508f3a8c38294497c44416a60e2558dd04def7)
(br 132
(k 8 5 13 0x3ba742a69d3bbdc4ea0ee708f2566f7b9cf452ca256f720ee7269d41dea60ef53a09d6898f71ef1d1ef4183a544be86095a2c3e56237071658dd0c939352367795347d0657050957fa4293cb68e03aa3e56ff032d165f13077c6e86e7256475414a87514495d068b0f99ba4b7a4e998a3a5f130ef82a75d626aff26a4494599c6dcf311133b8777391739cca1de44ca7c3d1e65a987b0899ee5a3bd4d1b4ac0473a5e7b90507399a76a639c3fe5b2ba39330b0ccdff2d266e7a78ff39d05908f739e0f25)
(br 116
(k 8 5 12 0x46d410fe4a895a0c748991d7f859a5e37351077f87b256ff4b8779cd061a4899943a9b48d9cc85c151ec324e194829a65a2025066ea5908808daa512f80883a4cc2958e86d2026511e4bcff3094b1d0ff52901329a66a8b03acb61e05538b0c4d4ab418d935808690ea34c3c4be5a516829ac6c43e824dd1b04792f377fd84eb1d999bc515338788ec3c77cee3614b4142c3b89752a3b6511ea288f1fdfe39e5e739587b22c37c3c18c7f4b84766e97d6d4314d161d51e6923a5290b32d069f25)
(k 8 5 11 0x39c73839b9d877124a1ccc24ed0473a6a46c529de6639d378bc049a91e4bdee404f79bc443fcc3908ef3fd4a30c4590b39b9c7b9ce23a899dea69bc066a3fc4b53b4f25a1a9cc52c864a691318793720f01348808737b9bc4d6021ccad9be628b1138094f1ce73989fcca1cc26f2f3997c7389d83a0c7392b888ff1ce43e9f33989fceaa911e475210f79bc44de1bd01080cd51622c6fa0cc4ca12b34c8437cc60a89))))
(br 82
(k 7 5 11 0x1053da5c40dce8b0973d93d12144e6b0145ba48e891b293507b29a7745964166664977861890cee82e720af78c8c31059ea2c4063a476774f135099a4ae79adc4ea1868322c1fd0645c844dd16659dd95d31b0f60f6693a81ed2e459664244c45aff217786d20a3d830c9e753ea5c29e93929fc5466a8b7489ba9e511163bd874b292908c35beca18721a587b22cef2cd1c237216192f49bde32ff)
(br 70
(k 8 5 13 0x184a6619d40eb379951d282613184de1ef717e7f93b1d3a8f717f1d8093d3dc89877cdc968f79b94c8b8e799afce644d317f9d622a900c737549de82d04de0c60cb373be2f35809170ef0a71339aa62289105288a9a087f9d445d53410db050b92f2fc4ce2e8f3dca38a992d043dd1e4ddde1848936c16964f49bc748b848cdc9bbde0b412834909bcf60a26f051de82a26226d0473083de4a23ddf7ba0aa4df19282506ba0efaa994959257f88946cff889d5520eb2b4049ed04aa87ba2e8f46e7a3ac452a09daacac99c3c52ebef708998877c6ed61ecff1274edaebe1de83d243287b41ede9d20f1b8bb9e6a22677a37410ff92925779117bcd488843dee8f46e7a16cea4ad1b236ff23a475ee8f30a560b09)
(br 130
(k 8 5 11 0x5d1fe8b11ea2c5c8b8da0e66d5688f39d253ac649a84a8d341459351ff710da6992ba41d52a484c510b3aa551e0f795a55fe555210ee950596e87b4aa26511ce11edd1ce5f9ff25908e79a9a53b0922e2752574847a4a758c91b02ca3ce69d0f6952361dea312b134e9742563642d1147889a56514e9d612b711e0ee614f43088f9e94493a56754a8ef24aa18ef93bdd3a1279e925a89b49eaa21cc479d66aad23646e0e85a55d21d632c3)
(k 8 5 13 0x1137493a55093b9d52c51d24258ab712a99a4a41ce7848bf536322fc8b9be6e212e92127492f0f21243c9ba1f0b749bc24333495d2bf4e8894644ac248ca12f710ba3a1242d212429d2129599ba51e2332521f0924a4ce424963225612e712a2561217f579289b913b892b6126e4dd472199ba5fe20f0911f192628ccdc4a9333993ae71060fc8987314e668f4eba56e275094649892584a32e710b2166f7f90b4787fd343fce2e74aba586750be5f98a2a66e3141ed2b2b3ddfe1ce7f82f0739ec24f69561845e6e61ab47f858e2f1b07337cdc99b9d6ec534873ccd130df1917e37cdc379ee8f2120a398ccd0973bfc9b883b2a9e4249e87d07a8bcdd12dd3983da12ef47adceb11)))))))
(br 110
(br 70
(br 140
(k 7 5 10 0x2bd3b2772502a6764355eeb9994792c5c2bc3ecee5e1f5091534d0a945897116af99cec84c5dced503ea3d12488971333ea8c51badab1111b4887f2228f51844a8c8a22c44a4ca33686508db9e12a3037a45de47ab50305)
(br 132
(k 7 5 12 0x70a0c418751ce67170a2b8470a5e5eb32661d482a7b0f958a925687c164a49443c75958a992b8692931012465e25f1b988408812fe872524f3182b9c50d3d0952dcb64348fa38e117f418dccc4a875708b36acae2e1d48d93c436025fa447bcac49def411522261a3aa4ae19793d256930c64792b7b91446e4e46c7395a560aaf0b3958894a84acbd1e14691555051534aeaa958d931262a4ccdab11)
(k 8 5 12 0x186819946d0debf11522e659ac0425cfa22f3510f45e9e39afe6e4d45347abc227534de6a0df0540882a0622ad0730a6771351e04bc05aa7d12629a3d5e1260d67511b8a9dd1e3126e8156d243683ecbd460c7332ba4ec5e6a2831714640c542bd518a9332bc8bc56ab0d708951133a9c31b22a3a8458ba3c8992a7311744e6e45d334789540ab47091b4ac8dc048ad0495a77333ea8e228909dcce2a0d3378b841b55152824950f08b9ac566e2670f13b41c55aa2bc99b9e366315a819ce8798811f3d4992725f0f46d5f251124951e4ae2e236959559bc5d5e15f374c6060fa89a249bcc5599dc55c2a9)))
(br 106
(br 123
(k 6 5 8 0x15e0de934e89334c843b86f498239dd4657ca4498a31468724caf9491b152932bcdf4112b518a913b2b12b0ee506bf2f90d252625e2527d95a4d5f09)
(br 115
(k 8 5 12 0x24c8ba5680a127d10184a8c0ea95db622458bf2be2e10f8b87d3daccbca8a8b8e65217f11106a28a32166739ca41474f8787b8bc050784a54244738b845cde910de2372ba69f6422566f27a4cd26bf0973e93b998399de2f01349334d44cc5fa565611733349cc8b9175f8959ec1ecd29387820c752ac5c3b9270f37d3e520f74f50c48ccc8bcbc45e5e24c8d9cd2194c1e129d1164390729e6f4989310236a1d6624e949fc43e529325645a6241e12874a9091028b08145cf421ce611b39ca61261081328db1921e4bce643e9f3141aa42c7151ee2e8486f0de544e68721e7b9484588b8cd64256528cc25522829bc6c3ea4e7f21224e66425338cc3d4689)
(k 7 5 12 0x95a4c499fc3b9272251981a12a303ac25263b894cdc94829a4e664be1240c43a24738b96c9489384a0d1e1ec8945c08f81d3ca72129e1de4f3112d8bcacde9d22e23ca0a1e0644d19083d1c41cbcbf090a0a3d2f2f9bd26a90934790908f99c5c84a4d2a2428bd241f5333ac2522af)))
(br 64
(br 136
(k 7 5 10 0x1f494929426569507d2a9093a85b9290ba332ac542d9ce4be569992125f2b849d5121873d4a48792f43e3694c2455612894aa8c8aa523bd178c89508f99a2b17095619152562f292d89bc546190570a3cdead)
(br 148
(br 115
(k 7 5 9 0x3e9dc4ccee6f2ae831264188b54b149b8613e8378ee7d4ed943e8838b90f1d54618a930fa8b549741f58a1c4378bc95c1c308ef2d9dd3a3bcb328c5185f83a0d2a7306f39909155061bc459f421cfb155486956850e0f090ef298ef21f338a9f54689)
(k 8 5 12 0x8921c3ea5c071b293387bbd1616c8ac1c878f7596e25347aa44cc83a2ac347ab405e551d4973e837b0c43dc2a356897a66ef24a59859cbe670f166971d258e2e830aa1556615453999bd3a43d1710f519f495b0d2a21aeb1de8da1e1d69d25cdf331ee107537790d41e5e1146756c9443d660450a5132f519f43855ac39d9dc5689515a8fa788916656ba65e4245495a5f12545509a18ad85a3dee212212a92fcbc213432d85b5687bc95528f1527f8389d24aa911ee118a3164a1fcea23d07658b8a594595c944ace30924a274aa2b456b0ceae10f616d3a4588ccbc2b45b2ba5f490752dd96664354929e1de676592ba61e93))
(k 8 5 12 0x4e877856cdcdf410e77795b174486f18a9d98d644e88f8d89d4583b9bc51cee8392ba45190324a8ba3c245ceef56c642754587a4a24e950ee8d95387a8c49e7a2c6a1c9d129d73c2482a4a45525087cc4ca8b5493a226894b92b46c92892a8e670f24a1d53b170929868f569250fb0f51822a7d87ccc41c5d3b3b3b92524a54cecf70973f92524aa947c2c494a947c5c86a2a20b452a3159588b22ac3989492a64b0f498989d49b931878c35188945d531509d8bc1606e1)))
(br 112
(br 78
(k 8 5 13 0x16f1b28f139a90328c899de2a7d0a9cde6a4a616525458dd3c8da27090d224e2681894c2e9ec313b90a5a44c7724e1a16c2dc0c89adc1c952939bc5c8d893243039b8a1881d6edf378b827b21a0cdcf71378182a6673749c2c81848ab4754985bcb43aa4e5717af88592d24e2f45085ba509b29d41419bc8606126ad8bcd69e6f26626e8f8990912e44d1e6961cbc113333491306f44cccee26aa310951a272d22f034390940c21e5625296a3e62696187d11736a3c4d65220c3794ceb4f096ba4a2ca4da548711a4a99aab43ecac949171c8489bc99984ae12f492564c65335349dd270f)
(k 7 5 12 0x7d2bc07561a3d0f7488d9d612a30266758b9cd2624c849cd468908981888cdce624a7310348a4b0b1179688f29f1b81d04de4590f22e1bd498da440df1b44dd242c90c4cac90352d0f9a99446e066f3aa3d8622642dee2bc7b113450ee08e7544ca62e7303694e2e1bc37b0c87a521be4b813aa3d26ad12932a26065899a489844e4a698b9b51e1bd12217252527d252929a48ac0d0e11e419b526a9))
(br 130
(k 8 5 11 0x206479bc3786939a4c2226947c5c498691cd1ec322e458ad4987308f749a4398819d51ea361a444888f0738aa8d8615e73126c39491b07395a87292520733ac9d1b51b9c49abe129518630d2609593cf61211b9edc44ee62248e761ca42533d08377d0dcf093a84f5535f9cc1bc8e06d5fc95d30311ec31ee14d7e0de538787b25c29afc3dc84c3e5614e766f3b80b65974c9442e6e8b9cc92a12f747a4cd29d0735684e91e3986337ab62e10f73a8e122744f5cea35b91728c89a2eaf0af848af8ba3d2689)
(k 8 5 14 0x5a5ce1a6e26d07d85a1e1613eb9cf7248930a64b89341c8e7b9f4d349069739497bc541ef0fa989b9f5ce1c49d987311c8f72fd31116619c411d2641d86126eb298937b9f4d3350239ddd2848e230c61bbc187612c32d9a92e8f22e49afcd3650bf3485f9a64a1a6ca43c6f7b94942cf747845a0ee939839e768b9bc4d5d28b4385191649b9c519164990b47cd447907499ccac8930e68f34d9586ad0e60bf7389374a2c39e1e24ce6c3988b31dcaf29e53ceee93e87384a541bc45a0e7b9cd26084bdce693578730ca8f25e73ccc73c2546890c39891b0e6a32bcfa28e121466122e8794843a5509489122528a8da39a243bc4ce2e551cd122262aad34857a543194628d0f1b15a08384a25461f522212894dc73a1256a1d2a730de28e5277a3ceb11))))))
(br 115
(br 68
(br 106
(k 8 5 13 0x3124be362553d87d04879330511d4a9531127a152b0cf4ca12b3d8291b84c1c0e6bf43c46c2494a662b619c96bd1c4de9720a42e4e1be1e99598318de8b0631bc939025f07f97e664b4599449c25d6c43cdcde10e3febf1184a355212b0f1669bbfc99933aac241072f11a99bfe3687a654731081a763a1326f5762e22a8b8a5a66874bcb6a33285fa1f1517e518278ff3b274992ac5d1b010a89098ba1e83109978838ba1f011064057a3fe929759899af47503197e668105f408ea831066f212418959d4de9322e26f33267553793320e128d548ff21f1722e404fb6105541a4e5924e809019992720333aac254719)
(br 70
(k 7 5 12 0x43c87c7443cca21eff26f1d8a9bc8785f8eb558da6426237a066e0bf99cdc8ea542667aef22a25533318d89a9df4911599cc5ff1112a166998a5cd6de498b828eb3173289d97a0aa34bbe2f3521e1be2f154ec048a9054088eccc82c5c2e404888ff8e8993feaa7525f1505ecc5330537c6449e0a43d270adc5e6b014e931465fe2229a89d35cf49ec1c4caaa28e0b1922215f0b9acc63709)
(br 76
(k 7 5 10 0x203210b7c9e130511946e6228f319384d4243790e52c6120642e6e212afa9c9ccb3182af48888dcc4ca1fe4de4f3182929116a3cc4bfa58338815ba0c9490f0efa9c9e63052522f88d9cd5e83a0228c5564f479899612950d21a4de3f890c6d19236878750d26537cc5063bc409bc415de41c853ac5)
(br 94
(k 8 5 11 0x259d43fd5a910c20be8091b2b517551ca5c7f96612d0219caf39a542b41178ed246b558a8ef1df1523b4b4d5311664c683094a8a47789d09d9ba2c93c25d22547312a1cd5f0998c149ba12aa8419bc1d4df318a88a9fead489153bc59bfc22cea59a052f1906f117194b88b404999164d6029d34893921153358dd0c548accd53b011434152f19848752cc1be063bc6159a5c46e8242cff2c7292531b9aaa66265)
(k 8 5 13 0x16624d8aff1663298a28c1bd06874ec141474108a6f20a935692b202874153a6915220aad4387d4246288b426324260a937f893267112124590922e0a9539898a1295033a2d2b29329d45683feda45eaa9d4c58a4252a20f0916e611e86f099aa66ec58c8ef0ef84a545186f25d8a3bd2a290de0dea962c66220711c96c1be661be824ec540e66f4e8ca0ca3788b1bd06a98cb142d8ca21c439162e4c6129594895a74568674ea2c9e8ef446b228e331727a98849ddf3d4ec260a81)))))
(br 76
(br 74
(k 8 5 11 0xca829d4536373d11b8391b5f8438f72d3291c7f8af49e161aa8387d3c3d90e5790b1531b419cc409060ce8da62ff5fc448b9aa41c8b994e70121e8d8bfa090711b83c2c46d86ff23a9e20e670ff85a3665398d522e73808934054f1467394d2c6a9333565a41d3d24a405aa47bd894c1caf12983bfc4a60e810af45946652e8b70c6af0d68795287a78af11b3d12728d4794894abe4a45e0222e2be172910e0d75351d5f1b9e99445e960ff478dc1ce709)
(br 98
(k 8 5 15 0x1bc9d21c1bc5f90a322421be327f2994f2071715240c3c49d2c1bd3a21ca7a5c7f528631fc62275272116e2dcdf199e813b41928b49be57210fe2fa662dcdf1993863102872de2224c237494046f5b9fce67d0b2438873285b9fc3fe36730fe1fca61fc43994e65907f5b9be661165d0de1752e9d819ac4389090f8dcc67a4449892d9bc2c0f64f9bc5c98c6d7e4dc40a066aaa63222eef4045fc4490a6e1f5531910132888cdd7e2a4550bf9bc448dc9e33a32c8a0cc498873a7c84bf286878409f6831926253e5226f0b3999429f272988c9649893193c84cab7121928a91232132a74de83)
(k 8 5 13 0x1aa6f14a21c6f6ad3c46daa7311b1f9de4245e9ccbf470de5eca4518a924ebd378552866f26e1bd528d9e893a52bd1179bb5666b320e5f8bd41845cf6b31195ea42836a85365a9d036acc838cb54b22dc24a9d37a343bd4a24a554e8a36a9649490b45ce6a9216778a52f83f3bd472124a97892a765226f0310f338bafccb010ca0935f94a32a76822934194893a5651b544de22750a0c0ca36a8ff23449e421fd46d53ad1c46c7b398ca528999037b17990d1c8d93b9090c2f8819ee9240a4245d666f6acf449c1564eb31b4df298c8a541c4a65b4f08d2a9cc53c3591c8622e556429d0a58ccdc2366eafa6897949945267a9493d5564222f450438b9ec9789745e77218cb56027d)))
(br 74
(br 132
(k 8 5 12 0x20d7b0714b83c944953b2717e4d60f1b11b08d8da4e2fe23799894f28e50d7e4d49da78de4b0b23646dde17b1b24e6a87fa3623799885fbfc1d4ff46c74167710ca773992da7af64b3307b8e8651de53c3bd4e1f2d4e897c1c1fe9687a5e99c5dab010979ee2245d274953a21c754148390714673ac8f68d8d846e63111312e88dc9441c9ce70540cf4205de28d2d8082bcbd07b8db56821472782cc4828a94387b0be43994ea58d4b1de8340cf417f1b82c94e654d431438094417b7112681a2a7b4110f80cb69f29)
(br 148
(k 8 5 13 0xef126af25b3307b5f95f1708328cae20d7a28ca96a8618fb694088baf4d51483e857da63a81152d5288e920480b54aba672532d3c2f95e418af0f6d50a9a3725829d57e0f6d515ebd0a32a451c166228d2275329cc8b88b45c7d4988725c9296e7b096ab57e9312ea3a78bf1165f99c21cca5f8653555222ebf598747797e2fcfb6f39d2c9e95211b3bcb6662fc93202bd8b8770b33dcac8312598952bf2362cd0e2451635492af62e0be756199430e362ccc395c1ce630c74d14879d2910439868a2aaf40a348c3e0241d5274cb69f35)
(k 8 5 14 0xa0bfe9ea51fea78e6bd2821cd7b331fe6aa2c30a2ac32d296c04a6a2e097959f4a2355150b1cf5aa62cae831116e354b7878469ce361d48d8e8730e7710bf8e98c6a94111aff8aa3b5b11a1ccea834588a9fc8ac6c21e2a11b839d63a7361845c618bf9bc74e68d8083a9f439a3a2fe022b42eb0e633588aa493a2a2631b5e887d047fb0e0a0faaf29e99c3c5ea0a30c95ccceaff8e8ff25f1b0735e95182a2c4554a7d07fc74ea1ed7a0f64997c3bd027f99c3fe6e838619ecca47bd88da56c31fe932e8619ec51a5e9e17a653985e964948dc5432d354125a10f4192856c6d86bd14a23715618a592c14b215e8aa2c8a882c1c653a91d5e857c2c3ecae6e73141528b8933289d63aff1333bca93a857d457a08b43aa4af2e8519d4bd39c6e6ae9)))
(br 86
(br 148
(k 7 5 11 0x24a17e0e9326a712d2a912e15d22bd0e241ca921d3a20f2d29283bfd265e91c388a94992d9aa4a2a441e5a25c978a66f7fa4c8c9074d65a28e6e12f199284b9474918aa94d4e2873a93512532a5c3ba6a915e9034f)
(k 8 5 13 0xa51d44d51aa90f692885cdd024b43ac940de8d3092d3a91d62865316b2692829aa3aa97fd3c0ef45a3552b284ac75a79a44550e22c28a4cea15d1aa97f93111a298512fddc469a5031113a1dec38284cd17153fc1f50f1b52861a1c8b5e843c6c25d439aa6246d1daa91b2631d96ccc8789d8ed3cea4f5150fa4566e5b137989058a99502e915d2f5160f6af17a6f4686f43888a2c82a3443891379051bd1a276a54144955e99af4cb658d8a0cdc5297a0ca8b18cec40d7a5954a498b7a4d7e494714bd1dfe1166522b371231b18ab29374149ba37418a8bd474338be0ceaf17d2654d0e2d99d850319))
(br 62
(br 148
(k 5 5 8 0xd508c99502a91076a8831064f2058a24c41d33909d65a49438845928e9b28ff1bce681356829d)
(k 8 5 12 0x8726646e824cc8377a9422d0213777a2c41a1d4aa94440ff43d042174f8b9a54a1471b3fc519337fcd48ea76132514a54822e6a14b8a8af4dd171754a34e641c37d3c9689745cd220c8754a953a4ec550c62742289e97a79172755522e4ce2a8da49a48e8469562e45c8d998912365f096ac04998d24968208780c94146021fc8185c844cc81a293528e6f1510e204ea4748ed3d0128da42367f88dc961e874ed054ae9161195026a9473542455e6f0a36ac24519fe15e4988d7418d2611733c25460cf092bce68111b4ce22a9468ef10ed5087a0bfc21c819b96d28e87a67656a8977fd3c6a88728ed546e8224dfe4717b41e768b84396443aa68245c4adfe8b91d9994499933bd88b8b851ccd0f41238b1bfc2433b6ac048e9d733a7d854b19))
(br 98
(k 7 5 11 0x2768bd3c45d261dd161df171020758da0dde8b22f012cd24354ee43d0624c8323841b54bf3fe9e24c45927331438b8752051683b0c6492a3a4b52128280b546a8778e9a692126770d24960a328ef17e71196968b20638835a1d7e0ef969c4ee329be529d08724e22a87b56821462e93065988bf8e8bf2caa7996528b3889d0ea3291d1ce322047552a2c49919438778fe8b52c5d06a9)
(br 65
(k 8 5 12 0x84a342f45e996524d52984a7446a2a46c4ea36c3a4a9484916454755e91a11bb0c944be36c352891040c251aa31020ff2714593ca57a4248486f45ce6d546aa4779213bd15b08ef25e754f69ea532c6421f096a834995521a49ac950908c8698bcdccaa94690725a771522867721f5349612651298b92f2a75584b549aa4a54a353a30ca91378bb549b8c30d317548ef20f6126f178c9954b0106f204755482fe0a28abd329bc978817797e205160752a9dc82afcdf250ea50c96d15255e8929d4a1af49ea4a8182c253a1190eb1b7789d1024e893aa4cb418783bc6c17a658dcd65e8b032d944f6cb2f8db0d4ae9)
(k 7 5 12 0x1ce02910204ea9354b545e9094088112640c943b97a40c24415261642a9dd026f74891126d580a744cdfe41e6a107979251ab0f3b8d538c26022bc6f10251c943d9338489737bbc25e4a2062e25c5a25cde35481849c6328d0ca1338b94c465aa46522711338baa51a2343a8778287520a81a36484cb370ee328653ac950ee912621daa47484a1c32c5d1b014e821cb319126464c3252028cc5d4abf))))))))
(br 95
(br 112
(k 8 5 13 0x7721a992120df314486f4241266f9ba261aaf2c21d439abd12a90ca1114b6267d3a892a368b9cc8ba4b1311739925899d51e4a4550e68f0394893343c99c5c54c4cb64a4479f4399bcd32d0ea878753788f3e917114381de2686a242633744e5a21d3144cea0733a90b46cdeaf92aa51a23426749898892921dd462e1c48987cd41b46144e2e4cc0b3494a6571739845c8494d141b4a645cf73523487913999138bcb5fe7524246836a26898bc14378537fa532549ab4869524ce5211b24448ba4af493b83fa642664a4a4ee2347f99c5d5e24a6d0fa92d3c928f70f45c4a4da0f7293092525261388614a4a0ba436c94faff11a1662e164c24c84cc943d97c184b2570da493ec3526a5)
(br 116
(k 7 5 10 0x8941445a524642a59f2d10f96ca66675099c865a0fa1c666758e89282864736c9606870838486d92a4e0a9d2064649ac1526274af2824d4594b92910f3b95c5a6870b0a9928778d87794d050f030570e29d21e20e1a51a094f041926530d206ff8ca4cfaa5)
(k 8 5 11 0x113039ccc65569251338ecc53a751115495a49492925424379ccd31d11392a120c32581c153a87232404ad3489ba5f250fa4be131357854c951d06d4e88e9bd1226a6124e8e9bd533120a2a4df198190949c85951266579d65e8f1130d88a344a65a18d0e2072919e8ca344a52a20707439864a4345490341a751925a8c883b15190930da88af0879bc0e4b293ea9441d1321d3a0ca4bd2b290f63291f25135868890ea650cb0121b0946c4d5e2a454ca485c344368211b37216bec9cde9d25224b571254e9a66e8720a20a85cdc42d8a4a64aa93781f8968929eaf095989d42177b9b8951f69f259aa3e06404a929e950899a92b2632d4ac362299)))
(br 130
(br 68
(br 55
(k 8 5 10 0x504276133d0d22f682276133110f8e9419590993ba425c811cd5e21ebd3855a25612b5eba61eadad97c5ea1e5b9273de322f487c0c5ea12e94ea0c5995a2752b5e86913d4cd748888334c5c19d66166ff23d5b419dbbc4a48dc4488b143ae5331126578f75ec649498a236335d4c8c507398af443d7a39acc3ace981839906e95ea740d3035e92170847af434c85dead0658c893748734d4810e6e156840cc4205d71917a2946abe824f49ec4431642ef17a102af75c662f37)
(k 8 5 11 0x9317b191466110989884c4d0224d5a08174d0c479031324d5e8b0d28895e1aa631d49a7089d063348b38caf5de991314e89d298d522640cc540a74409033153a618b91638424d11425ef0f1274dd2a0be953d82f9ec1cccb195e8d2ef4ca0c4657a15e26f133bd6e3de1e13aefb5cc66a2b29acf48992b2b2819eb844dea223e962f495d2c4cceddf198b8898ef25713b7abc8d90f46e57110af778ef93c648990f3de2216eef5ecc6128d))
(br 74
(k 8 5 11 0x20c0c2bd27a1167532abe6a3dc81994929ef0741cc424b074c91143dde1df3b28c16e764eb0c8793583a22997b847676444ff61bdd2f29146495135784795f2b8b84097449d3a43e52117a1cf62251c5b9333d96a0c519535788f257119ea35de51c93c444ac970e68f46abdef0905799503458ff618871867530817a9d2be268b30ef62bc3d95e838ee8b1fec32e8296166189d84af5030bd529314b61261dcc43e3a275166191346e127713a61c1d06e9)
(k 8 5 14 0x294ef08d47c0c4251a1de8a9ee8d59abc20d32294596969994846a52990e68f7baf40deb34b84a503859150ce5d40c1450f67af66e8b23677b0d4a40c40acc5e81de569dc943bae21de564d499374960624c5ea05666f10206530af48137896a4e9320450d2d25b2732af61257d474ecb894a24c9d9dd020b3712948f3d92a0d3ae92062132b13d4790332cdc3bc94f7084cace6ef4e84cc442d8a33bbbd2e14a7f13a8f13226622f713a26e695286919532ef41b144e89d3b894cd4ea24c709d5164ec47cdc9a9fef730d11117a893b77925a5847c948a859c5cc3a5bbd7b194695b2869d89da76432511e3dc9790bbc30c9dd0c95a869da4e4a07348d0447b0ddf291214764a2cc61a3c49d868ba45df1908f1cd023fc77a3c9161ba4dead)))
(br 140
(br 70
(k 8 5 14 0x8aa76529dca08a099612af26e436aa15b4b059d8e77379288f09b8269ce974727ab449d4122641ced5289a29371132b51f4724b157f90d09b9964a990ce54b0c548599964b090acd552e56525c295949602166ad11b41aa62a6f97af41dc8d9cc913aa031109bb3e4a40c29503510af24d4a6accc11ead4986accc4786d3dcdd5e178b85293286cb4678cf97840b3c5695215325a0a3e2e93a59014952d077ccc206675f8b8d597abe121349b849cde2eaf2063a917207376a90332aa4deeb08f12556aa47f94167d25262cc93a5ec3166995e8bd4942be560a34ad1e75a9c7497a4a4957aff8492b15361cbc30d7a26ecf24abd49c74438eb11039a3d7a22a8924aad49aa4194bd1d8a1cdcad1d6220eb538eabcdef7)
(k 8 5 12 0x10e88a06d509394893409417b861cbc84873454deef5e91722f296aaa49794623ca6d4c7b7b86f07b20967255e9130a994c0daa9913b7781d26d499f45ea2c50dee77b0cb29d67bc744759e44d3b276bd77c5ec25cca18f7129c9c5d86434436426524225e5186ba516770c35492f6a836c3d171864c9d32f86a4c6189bc3d160e2c30ce4b4ca9977af696a50998891d444949c4a49498ec955a4bc243413ebfc3eabd4a224569bc478651032559a64c35e81412c9f5fe126899f55e81a9444d1620cc352892ca48795e5053359d942965e94c350211da2cdc32a2d12bd748256a3218813d8a34a4814365e57a942265e25f330594083a90512b3378b308159c941eccaa54caf5de97))
(br 135
(br 70
(br 112
(k 7 5 10 0x4b48ec4c514a29d5522a445552652929ba3630ccc9944cc42bcca1339695e65849172bc1dc9a28d074502766741aac55130d2120ff51c24e2212a9097cccc35496c771fe52a4cfa1d457875a588db0ca48d33337aa55b25)
(k 8 5 12 0x52d2652caf54c9410ead34b0c4d54657a644d53256856b0d2b11088c6d32297350a937cbd862b33592c04929014f6a607b49843acd7b25a5849447a56e29309318c92354b623d352a72fa2abc3b9452829aa561a24e4abd95c2417a954c889a651211e3ed249986596a64898089d4f41d501578af3894c809015e90d4c50157994b58831c53a770b313a695e8d689848b317b25115a69155eccc2f477a588f1dc2f692892ce67350b35e8759e8adc348da1b8115b86cb480af44d61a1dd134999c262e11254a0c3a84498d2ab31065715a4a84a90995cf4516133144a045483acb54628cad61a3e22ef))
(br 65
(br 116
(k 6 5 9 0x40a742ca9452cf4968550b34ac057a112bd859258ec243e843995c22373112932c1d7a0fb2912983af52a13a4a8ca40d528b12640c4a6064994e7a2af3b25f0d839f54b41)
(k 8 5 15 0x52ca47d038c054ac318b4112a18aacd053a9d9dc4086a93295548d552892aa6aa30d0915327461a96530d0255872952c04a221a9287d4c95454b54388faa511e3b89d15299a4a5444895496970b0958e949436533b14b53a0a4c26a994252a4244ca8d8a26434aa4c380c4429e518a94cca44b85bca45bd4c48892d4ccb2d9ba94d213a8124a27516a53b9414dd3b0ae9bd4c2ce366194f102b34dea695888a9cb49b884cb66b0104a6a7092027b4e9dc4c925244e24a84e9c461a56a21949ad949aa524a676c326a26aa5a4d4e034f0693289519682895ebbc21d522a5415e81293794c849dc892a9354544c97a3bc9cca9d08b1f43ea2e419494f4ca961a0714b4a6252bd329293ba964ae1))
(br 116
(k 8 5 11 0x2b442e069524a1032bcfa95a0a0425e773a82e9ee1a4081de666f10344e1a6504ecb6667556b848a8ea252b324d0226684cb41f55e814ac742052f5790b47497a3b25b484990781a745192681ca6821f4810938e8d29990251266898929ee06650ad103949f55e2267d4989d3bd0516a5125195662048f4e8812269d102b34a88ea1c772244be1618c3b9132f9988d8de4ab30653aab4c212fa9d6ca0c4c1dc5f49d2c4492a24ca2c4d3b0945819652b3077195669d2b432a24debd)
(k 8 5 14 0x2124a434d043ea6676264439330188a8c8392524b29568992a6a5c26e607194d3d0920f252135521a4ca125113ba9983929134195a4c275260cb295e853d5e0ee9da0ca5113e8870ee4452a812561965ebd84892af532b321a2747621c7b202a5103114ab0c4e89b9949d3488f2123d984569666f5e844a74af0ca44af53211e2052d51896a8cf75f266505666f948282a9c2502a3095a08a0a2502b388bbc44c714e899c249310277252498eea51263bc94fa0ca6f4341c6061f45e996269d4488daf44d606236bd999bc194e28b0a51f4c2282454487b11624cfaa594c342aa89a889d46c1559a9d65f5999c4c2b7132161d48f96d4c30a36479a69210d54d274194c955ae1))))
(k 8 5 12 0x2bc80af492a6289a220bd4d6269da49a480a1a1f50d7f8c588862c467a316561a457c841be670132a644d47fa545059f0d468c513a6921aaf4c84ec345991a4cd3a8099411aff1672f99a557b092924d44cd5abd4f6ca1bcaf2f457a643e86f569a69e88862c9e122f415f09a9c9e1b290751a49e8d20349d5ff4999c4d5a252ad15e0a9a765f13848ff949943e88b948651f532a58682961b2f2122967a23d5956c2c16ca53e884accca10b34d255aff92b847f8c3838459a4c38d95526a22dfe2273599ab44e8a3274b6958e840e527d1fe25f130d2ff999d4978899a64222c40d1334c84ca9d70830917331862ce122c88e9d43f8cab330a54195254183aa1d2a4bcb22066534a757ae9))))))))
(br 98
(br 76
(br 115
(br 91
(k 8 5 13 0x11f0b10c274ff270379943d93840c4434d04c243c8108f85d14496160fb85b764f292989893185d3440c4442e621a64a20490a1f332b70b37ca4928ef1b10bae912478bf33855e233342cdf3781a2c445021fd1e090afccb3746c8f8198c10d0b8787f8d840b75370ff1b0ee1230b3785fc2cce3fd4e4e51c2393737c2c9b911408a9cc5378599e06832361bc9bc6d06093a0e376326e94c0e8e16427f417593f0ef2bb3f6e93f3bcb3418d8dd93d4cd649492c843b9255096f098b76de4f6d7530fa464ba83a0c6c958835bec7273f89ba5281c6425e7794813f378c964478a2464772633d35a56dda0c6c23c47b76de4fc536025381c466624b3713322dbc99929938aecdc49e433132a0e95a7c06199a3dd6494299066f93d3e1673)
(br 95
(k 8 5 11 0x1531722e6ac9c20d52a5869034cc6168393898ca4859179b984378d24c4cb2726293ad40cf0b2af373291747aa6668b1068c82a51e638389d06799a2c45a86242a931a3c93a0e16eb1161fc438fe1baa945ccca64c52707d4c5baa941c6c2a46b479264c48b9dc8c964948cea94191b09bc856a41096a3d1b888a92374b949a494a0e9ba44948a6cde162a51e4a48da0b2126e8d88d9574ce6e6988a52a932cc51703)
(k 8 5 12 0x8d84bc6cfe24e5345ccc196164a51b0f624e914093cd626e6526e41d232d45c0c3b94795937496064ad271294dcd70326e9586e94eae34cce224cd2710e5124a4dc95a4f2926e8192b93cc5ba6b13195a5616207292072d83890d04495379e9258392557656431319092a2636f257473bd2c0be7748877ac96636730d20abcce068d994e6121a787a7523646e8e3ec8dd146924e49cde24e6f3acc616650433291ba291b98c6506a9)))
(br 129
(k 8 5 12 0x434d27b2444fa8e5b1126e4cdaa294d5286421275fc845f82dd7f3793cc61654c358a32452737051922939b88597ea592c84136b5242a3a985fad44966eb785cc60a28c4f0d69b0b78290b2168950a3c28d6acf10b39a0a548b7232cf5a9bc458928fd3624e01ba2e4f339bc34d24c45b8b7938b748cde16bf94bac948286232d809052374b236bf988b706ac64a5cc546dd04fd2e5252632b503e99c33a7e6b4d926bf2292d2530108337637314e85b97c549331265f51bfc07b889ac1ff196aaa5365b9bc46511338891ab190d3113591725253e236f1acd541926bf0f64655920269418206321231994ad4d64c448ab228663190734d80ca6945ad4d71199a7e6ef3)
(br 136
(br 75
(k 7 5 11 0x7b42c0ca7348a7c27e6e1ccc7253492289186a8c418ee14390c6d3e20d524ac6503a9ecfea105d13eff3f9dd46ef26e3189bd451b435094187dc64630ca830c641841c6e324d548890874dd428693d212a19089b9f40e5092f909779dc8a2124249a83101489dd3e651f628a3fa0259508910667d243093b9cd46f7)
(br 84
(k 6 5 10 0xa09a58e1374dd065ef713e4382a7314f66e4fd05ef1909bbbc69519024647793f809a51626e205ee9b0817ba7cc7378f712f27dee8126e4853eef41bec8d8c79b8c70833fc6cd2bf)
(k 8 5 14 0x46c40820e36f33fadc27b0d524d220426e5ef705fbccff1b25ec7ac89f09bb1d0609bcbd8e86a0d36f798ad44c56a1fd067f882bcc979374bd06f7638771df71137419454c4ef0d32a8c778f73bd4208dd052f2f89ea19b8499f4a29453d9373485597a840692acbdee1546999995f60fb7bcbc4f89f2f8ff1b418379fc13ea19bc6c4dca18dbbd6e20ac746d310d644898b1c1ade73313e41c6e1a6925e46dde775a877dc48d9373ee66dd0fb978f71ba9ba56368311b8293307d40c6dbab71373cd8e28ca9a6e9f3ce66b5c09cc516664a463ad4de4194916e2d6ca1ac5ab3d3f2906f459461a56a12b3150cce6e091a493737c6420e1a9b13e13f378294256c82a328308a2d53f3732a8dee4dcf70a9a7c7b9dc34a2456d1295cdce620af743c7b99e3dd3f3732a8ddf27)))
(br 73
(k 7 5 10 0x10f1053988492b94b561e1cc424ba44a5e1aa30aeb1c63c5d4a31c33b547fc5c5b5bb0d51817662dd13782c64e620b3118f1907d8c8d526e6a97d42a3938419fc6f22edd24e49cd641c6552f319e0fea113a83938213291988c97e6e05f9bc65aaa111920b0739b754620485840c943f8e614c9537b1ea651b7552eb)
(br 80
(br 57
(k 8 5 14 0x13113798c4d1914b8dbfc4bc978ffa69d6623ce5a202551e67fd2632d512aa691b2365263284a8c5e44c3adef199b9374bd2d266b726f131f689a362964ac6d0f0904fa1c9b956931979896a548c93734919212594ba8dff4109f8492d26f192c91325a43c252b0528a10eb78d843a6eeb1aa4f9d441a6e77899cddd65d0eb2a81997637491888da7c2e94b209e684a0ea34aca44a494dce0a4de5e194f74f91925aff23297b5493a561edd67bc16623ad1b1deff09f77a4e8dc148087dcac7dc05df2984c84256520de9b7594f44c439656f0b)
(br 75
(k 6 5 7 0x7fbdc3b94631d065d109779ee3de166323254d2d4660a1ff09a09644186520ad5518831fe6aa8def21)
(br 147
(k 7 5 9 0x63c6420d8f411060ba355ef214d9e4878de0965f1bd8e1a437b1c779953e4844844f85c4c89ccd7e8b1de3bc3dcde423cd8e090bdcf65f0f743e6246432cc69a909ddaaa316e4f861136550a5a08b26906979a7d8e232f323287a8c1917e43c5951d343ac85aa7f)
(k 8 5 13 0x26f311ba42c799b87922e691ee5d63d0444d0b98b543ba3685ca42e87f478519d5aa311060ee655f81966f2f5186a9d4fe28dde1063ba6c3b9fdef211aa7b883638ef18ef345817b1c9092199bfc32834cc4eed50ee21f314aa43295187bd05211ee3ecf67f22c7b90f9894a8306abad712c88c8969fe2ed53fe923541dcca6abbe42a327d2c5183a92a51cae7a3fe5a07ba8cdd5d8c90b9882fc7fa561ff3bc490587a8d2b31465aa0838d8f721e85cc58e3cca37fd245f87bc6d063554623e129507f28c3fa3c12f41bdc9fd1e3298b1e921fc63a0c35636a34adbc8993d8da1618c8728e5617e8b0655fbac21eb685b1c106a37b9333dde641e171b98863c24318cd768261))))
(br 59
(br 157
(k 8 5 12 0x242236b779a2c328b73385b9e50e3ae42831d63fe8e48666a30a36e8a3c1e4a18ef71ee3dd0620daadd8d831d476f3bc95c141074f51b561e0dd98b560226c86a8c52d04ff051c5dd76f8c98486a5e43cdd51886a2c8321aa318eb54483ed230d1df0fa49172528bbec958c792c1642266eb29213edd22bce3327087a0dee22c6312f46c5f7b922835a83eca41148db76624144fa025990921041c6e62dd6abdd4697)
(br 150
(k 8 5 12 0x1aa9d405171275b84bc3c4be130d51ca41ab2f20b17a58830d65b9bc8ccbc46686bf93bac5048da132f5a883236971fe4265e16636734f841d2c375298d9cd6e094c3484cad17a58376530d21a4a4e64a53b0993d1c6a8dd1bb419486ad062e1214a636977f9fc6e87f93132d04c246cff2124251b6eca4e646c86a132921aa690990bfd2f3351bbc8d84ac6d062fc232fb1ce661068b1ba829ce36b710d0a7cce1aef7d9470d5a3a630d1fe355413fc6dba82a8e96282418a32dc8ca7e527f0834d9171070915fa4c65461074f5bd1e4ef3)
(k 8 5 14 0x1071b099c6e8246d096ebbc4cc99d2c4cd472786828cd54ec25bafb1aa4854d274d586841a746aa4b0d1220e66adce631b6e848d34c78c841a7c8da4a9d31c5063621a232498da5d234d5abdc1cdba2fc5fc342fc8b199384be664cd6f1b7785286f48ccc379bb27465f7291aa1ba29531a5cbe1a4c46aa67410c64cce72907377899bbe82b70fe0f26b5bafe3617ea528e1ef41998d51bcaf96e48b764f63073a3a6616edd95a1e32f32320ff294cc86a124ce5202f9345d98c6e9a536329751bfc1fdd67d97e12b6eca499cbc8d88da4e817981fd1e4eb7667415b84ea3675a0c4d8c7335a8d501fbbe4efb1094ead54717051bde5e23c18f3125d46f7a081f5464f10649cdd51bbe530f)))
(k 8 5 14 0xef0b723cc646de6435067f106a32e20a37d8a320cb577c5c2d5d70b16a28c3fa0de71ba48a31fe7993d84d04518a327ca61b4b116868f36396e51d2b21aef518c73569228ef317e41c2e620ef51c3414b0d31d0658d1b7988326d474994c9c1d5065943aca56e0d645131169950504520c9e9961b295a9cc18e398399aecb292da84b5536217294f894c9d1325289bec8b92987a8dde52494a2c45c4ca4c5c4fb74237293aafde6a910621a835a8eb51851bdc51c343fcc744a0ab51e66f20a16ac71470da0a0cc231d1b0a37b90620dab0f5484c546d580820de68b202a31df0f10f4589b2ae894f56a28e5f2d4eb51c3441877d261e27c9b28c9ba0e1b271f68d86722cef87aa6533b)))))))
(br 82
(br 140
(br 115
(k 8 5 13 0x814f8ff4b846cd69f45c0c3e9f622e8e1d50349c6abecd683125819aa930439849713f374088713743d063621c4f90e8b24dab3304f8ce8713e8b1965062a32d522d16e4f92e2dd1627d964399843d16b725c0fb2f96d02494f6237250d73745a7e0640c7d35454a3d277713e17f171253e80eaa9a3a7d3f45c6c58e765bc3c1f63613f45c162b274190f3543ea3d2632d2715287197171974117e4f9645b93e2dd1612e816590c47a4e6761)
(k 8 5 13 0x11332c4891511643523493b9960fed549913096a2e967704ce4e9f45b2ccafb22e99922123493b83eb1d2626c3ea4e06bf1260c2876386d3f84a4da9f0c27f45a848b92f3b89793e8b8d8cb1171b196810a145cde4e08da7e9e9ba2c5fc5e068305d8193344c0da7f23e972511e505366124e405368b5092f11e1e50e4bcc3250ee23e067d5f8770933fa6c8e93ba0b3c9491323c941760624f41499f41dd368b41bac28d0e1031d4b820e3a977d86d3ed42f7))
(br 148
(k 8 5 14 0x15341c3c49d4641943171333f8830c7334b879143939432a4d32d10d0ee9f48810ccb4341b2d46fb0f250d0612f43283333b91b127ada36a320a51d3f7dd0c3ed3e2a4791a6833365893d0d332369f50a2c54a1a9d83fa1aa33c8530fa10c4365a5745cdd061a47919e8311614645a0c45a5e5a21aa320cd22dc1965aa311612f2d51c34f2433b83b8a7330ee22d3e27c329f52e1948754cf2a305f4b827d3cfa08627b3c878fba195c4f90f2bc05160ae791a4ee13e21a8ca6836588313e41a2d434b29613720e4f4f4592510623e6e63a2d42296a121a41c0c96925819f57eeb1033bc8bcdd163be0a2064bd2624d039ba5b175f8c70655188b63c5c638ef2fc329fe2ea91433d845d1c9314b1df2da78a114265b29fe2f2721a5250d2925264e9f9d88e8a19953e8b65c55f6f3)
(br 84
(k 7 5 10 0x4bc73947331e68795799cb45fa4a1f6c73c8c718ebf0fa47b9e5b1d11d5f91709f65a04c7475f60fa9722e47a4c5f8bf8b84f995f68323611e8dcecca19449c5d968b73c844761e5f89723dce2fd1d9290f08d9d50623a7565b9d1731067a5cef7d97e25c2ca0c9309765cec27b1b26f1765a2dce1364bb2c87bbc46c8745b9e6341)
(br 164
(k 8 5 11 0x8b13abf0a33b828beccb4b88b50bbc2fdd62752581820e769d0933b9f52e0d63aa7cef0be4cdde7745b9c5f8830ee91475f623a4851d7d946d21171d508639ec44d3a970bf798c77dc765b0123a1037392f25e7b26f577dc76d21ce9ba2d423cc63bee5a2845fbcc4f8eae7989a42fdf63bc97c34ae22afb133819f6bf1157dbbc4ba068ab9daa4dc0d74f8ecb4eb63821dcf412b21ff4f126cb73c9463877778569d5ce8b9889b24ec70873eafc679fe658cf534cb7d88b50bbc4988340d6e40c4991d7e46cff1aa144eeb720624c8ebf21b9e4279)
(k 8 5 13 0x73c74968e78ea2c31d039692f144a2a549bb1e3afb0c74ac946394b8684dd0d02102e72990520aef102e745cc481a161cf1b29f0b18f27a094123b3731c8698e537d8c7494659f63fca7a3a9796944658c7af8931f6739664a2fc43b9ef3413e8a140c50a0aef20646d96e745c8431e4a355de40cb6739251aaef16c8da5c930935fb9c8e18efb7b84dd2efb137a0bbc12577c6d2ee765840e3ad5206c722a4cc92cde06bf0876ab9e023bc3bd968b2fc0c31b65b9c39cf38d98f2d988b8c744ec9420e4a49d030cb77a2d025f80ff1b4f90c20624b0345a7d030573cc4d359)))))
(br 64
(br 84
(br 115
(k 7 5 12 0x222752be1f53b290de8b1f61be16222750fa44a3329999cc8d8fb85a0c4a51941a3c1d6523f91d8b94b1fca61fc43d2e5f45a4c1ce4e40c7521ca78ea2770724f0b6e87346d4f2071d8cca51644490a321fe771d0e61cc8aa323f90734a2e7e58d439388ca4e07297d834c443f91b1d51646c77a6e8b1468249c8f08b37816ca68bb8c2dba1ba6d21e3329121aa92b3eccb11694cde828cc76669f)
(k 8 5 13 0xfa27c8799c444da5e22c45c553e354937581f683117ba0c26c979984d95332e334149506252a0a0ddf0f045a169b3489b27c2f88b79a4c4ce32cb22a8789e925b2c5c8b499977194b741ee2dc663a21e9706f9b86f4193720c694f92127b3703ab2d124dc749d899cf66e7d4bbdc63834a7d3799bce2243c4f85d9eb2c4586753e1e930da4d88792c7d65a241370f9d917564ac9944b9f59612b08b9fc1d3f3b2ca43edacb3884d26c454ba419334fc99adb414d9a44d9967da4dc41cd964453eef0cf1fd262668b27eb19ba7f4d88b2565264f3b2931119f194fbce52fb))
(br 90
(br 75
(k 7 5 12 0x39c7b881cedf677067419337391d4c423b377da63598292f18f270e716cc433c7421eaa7d06f2168715365bbc54ceae7988f78ed2440cde49dba3bc39e67778d841c2d9e638f72168e96c418fa504e6cb9bd66228904dcc646d07110a087ba9c14a9c7506cb7bc64248639d889888832173351d961cc839c410ce67712b8e907388e41c93a1f51642c3f8df3339b2dcf29)
(k 8 5 12 0xef0e6e740d121039da0a77a26621e7150e67707d2247739b9c09e693e837b9cf70394adc8992773a063de3a11439a26ad8887db9c819ee69076238ee42cfb1dd0625687106f36e89d97483148c71cc938e64556c46923dc4cc97a6ef726e4de6673b7837bde4f11049d3741bce87038c933116832227307f15b498a87da447d8ba692664dc7f93c662209128cdc4dd071981bcc22e661c44dd226b1f63ec9ec96860b4839bcd65b26232a2e061dd1b0eb532568dccc4dc39b084541ce210cee5139b9e529f))
(k 8 5 12 0x3bc47850deecb11f034d863116f303be4f41889cd0337c142531140d254d863bcc349cd03081ca516654f926fb2524647dca49b9ac11d7dc153a5b25243881c15268b4fb9c40e5212594c0e0a22a6b1bc94a669d9ddba4ec1ce0a8907d1126f06f45d3d251123bccce624b0581ca5ce1f6f31f66eccc738fb1338ab74d28b1ba88845c6c3b90b0df29a9c9c3bccdce732663549bbec4a67b252326a8e73373c0d3e252dd0863cce67706f2673722e8b79c444790579c0d36b7)))
(br 106
(br 84
(k 8 5 13 0x44e2ea122284bdc9708bcecd228e476626926e3fcf2444de5d50a6c14d0620cd2212891ee838888b21f3b1cc778619b9a47791914e2e7550a8c465e66e919232f31270ba83bad429ba09193ccdd43d1608b94946dd3ce120f3399bc254dd999fc284fe0f23f8bf29455baa37da4c8e8ef9488ea85e646479a32a1236e7012e52dd8a8f38c8e74643dceb1198873a576d1ef378e9be662845091939bcc439193ab9c4cd1350899c6c98a26dd2368a91b99c65e62330308cca6829dc1ca393f99c6dce2d0389749bccd424cd192070773c7516464dd8487108373c640d693106e78c87588d1494845bcd2688c241fd293cc9d44840e4ea1a0e49d2b79ca4e249d33106f71474ccb6733ac75f69f)
(br 81
(br 80
(k 7 5 10 0x46424e7f8c91930c5c9b8fe7994b46c1a4ee9bc9dde40cf34988792932bbc279de1a4cb5d43a2c97a6e4dca5cbe924ad332575f40c97a66819a46ea8a1ec4995475a4a26222928907544a4c2e8f21ec3d85d3bd3c8e9cc399e482959487b07b8ed2632fb)
(k 8 5 14 0x11521d290fb1865a49c240c32d848879dc81897c24ee9f2ca0c22e424c425e8388becd22420ee499f4b2dd22a0933e9065988bee922630513396c3c4365a4993e1e51109dad87b41cb5defb9480eb2da38931f74b39851ca27793b744fcf621ce68321a1f7117ba5e12910f61f5ba1b4374f6374ee519483dc74869033d82b8e6fb4350f49ca4f22232b222610ee5128e1114a53e739596c1ccee83087cacb620a4bdf7117ba5e12951de8b8ef878455df0f27627e0640dd71941827e1286c443bbbd2e0a0dbddf1b12e5be831912993a2d09256a0843e567d94cec1171579a4c3ea6703047a482ddbe8249d17116e8ef1ee77cac4f92e3cc9c938974fcbc4188ab75194f8d33b10522a4561f296ea4d030754153e12f0521a657791522b0f1272b12625e1f2f16f336ec45f689))
(k 8 5 12 0x24c8cc9df61f61d64e6f0ea23e322ae6f94a7c87999cc4664e46c93999fc41d17a5a3626255d1982a4e4e232938192f262632ae8da7c85a368799a2c2628c9fcc24b5194bcfb232466373339849a6f291271981bcc9390325add75844e4e7f1f6254368ca0f7037d9032833337ca5ce91061999111ba41b9cfe1068b81a253e22c43cb4454fe44b9c8ba2a21e5a532765fc4c252696e897a52dd12999bbe5a216eb49c1ae57412024052b94ccdce7304aa5b2925a39ccdcf034e897c1c1fe43271070f2321fc8c9ee263addf171413fa061bd3646481877c853e10e553bcb26f39ccc8c87b8192949d333fbed42b7)))
(br 130
(br 52
(k 7 5 11 0xa1a7b091374965246e1224e79ca509499b421d3a3cd3640cb091414392a7489e165a594fad424e8da441ce7a892c863d649598efb037c9eb33113e7789f206937dca4daad07da447da241de9d9689ecaf0a494a114292d2d1b398659269d0839ee164f092c90314c2b64a207253ee52790874888965a0cda13efb22432ce6b50ef448c41d68b8d9b41de836592250c26baa3)
(br 58
(k 8 5 13 0x8eab45a95b5911622d5a5a89149465ab409b2151ad6b3311ce16a7dc757951895ced37c48fb1f7031467da4eb2217211feb5988911f645c1cd4656becb59bd64245469588a243ece61ee13e22cda919ecdc13781a453e22408f81a2e6e9151d66ba1465ac0c56a4c5696b31045a8e2e5a9ba9190c6418f214b8419df214f81cc27e7af350c6d6e09f95bdc7b89387d4c9f85b65a49cac49879cae5b3fa3865cadeeff2ba4ae3a498446569f4ab1c959d71b51c240c73989fa4efb498b544afc278fb112b58186d2d50939add421ccf30da79a4d5a0a1aebcc244f23ad12b70898490f3b99620d0743cae1e5275315a488918488dc252a1e44a9cc8a0ca79459215a8931169508b7588b77c85127b0a15aa1228445a55e71d518a31c43bd5a484ef2549bad52249093518970caa37d8ef45a253f29)
(br 46
(k 8 5 14 0x88a5c116cb849094e865bdc65b1cf28721223af34252a9f21e464448fb4aca60607781ca44a606894f849cdf2939c23afb94c0d3ab70735b857262cb43871093a7cf765c253a3ec499c44f89388c252a23216cfb94c744a53e3fd27092124244aca50609fa1c84ca25dff1144a8c486622544386f0955fc6cf646d3f3d043a5c5f86f499cd2b410de46e7a093639554e8bf24ce695a0c9c0c7a0c9df60b7a0a2428ea3a58a34b82939a1c9395c84a0893255217fcc61224c2836f4fc6d371412b836bfcbf3d88b73d1c5a93ef78c9031f6a3037c0cf6951f61b4e6830a38e8ef1deebae8a309da1a552e1bc45cfd63282848a38ea0e9bc847591b2a71d4257e9539a1c418574591d3985710b0bebf3982fce6954b9ec36a0c5fa2c9240d2144a7c37a0624e6f037a563a8b7382fa2cfb51a4e52a1)
(k 8 5 15 0x1f6a31967d9251ee6f43ab41cd464dad4104da0329cc97b6a845ba545b9e42b4a136881add2b253789706d399210e66d5687951a4c28e4eb71032a92112b258e84aa85229f7d89b12e05b79a553e2550e71022a1d4623b614d9e56b29137475423acf711e73c5cfb48c6420cda0967f28ce22361c53d4fa8d96499435053d0974f89b2756e20c87a5d472d12e9348889a5c9391189a7c94875a3c93ca65ab703de2265a7c93938c74ba8d2a0cb3d08e16ce620c738591b2fd3e0de73499b44a487518759ef6d1ef5546c77d1c7da373f0fb3d92675a168dd2ce61de63a7c939391113eef4bc84958834f91d4387b28c20e3663a7c93939131ee874ba554309))))
(br 136
(br 58
(br 84
(k 7 5 10 0x2fc3e889465fe3ec999f66e0e73777a5c30a127d9093ed121ee90c74329a49e8f715532cfdf70941873d5d191337dc243bcca46dce46d335f9a5169f041c2441a8d4245c12a6139ccd7e26ea143dde1bc21283212a151c3c99c65ee46c29b1b39ccc1ce669f73a1c2629f45c98c254215a95cddf6252fb2244488945cc4a1bfdce93)
(k 8 5 15 0x29a2e66e73ec7d8fe9506945a249083ce071b03a7320677a4ad44a84793163879adcbf8d88f999fe920fb959499bbcd313dc2264284c6c7391e9885aa7c9b92abf09f5a8595fb9e37333983be42b51061130b4cc4ce92f339adc939388f1067d87399a7c23ce6931215ac6c4a8369cd6e5acc606a10b231d1e3ecb510e7308f99a2d3e23d271f62fe927349ab4438ef8b90f849094dc77c3c225e71941833de620c20d13373bce74908977c856a20c4190e7d0fab508b4fccc1fce62264eef6e84ab1c4a95a284ad499cc26e9f44c0df6a308c9ba90a2487a333327e9392b49e5a878877bc24226520ca910ca894fbed460464e67d2c8ff11ee799d245091321568890ad226a67314212d28a8439848bf1464f1fe1be6ecf44c856a97))
(br 52
(k 8 5 14 0x2fc3ee6e571335f832c3c4fd16f36ea242261e06b39cdc81c35e618e20e1a8943ad42829bccce640df64a5ce4340ef3b9cc399370dbe9031de73b2d256a0ca7f093d94caf344a7c7b8ef4492908ab72068309f2a9de434ca897d8438e61cc81849cef9bcc6de2d86a256aa30e67d97e2d45f9cd0e2fc5186f63bed3e0e6bf1fe23e06e749ab48e89f2691d5185fc2449bece645c8ebec49a2e06117751265d4764e24c24d37799ee999bc46d7f0911b9baa24cd1da4c0ca08b702b4df37799ccc7a4c9cb23ec56a4c49e9e45d124b494a5b333993d2667326f27b2adcdaa110623dce4a436a0c3bc99beeca2d9fc0659ba373379a2d4215ab188b9ba842b652116a12b596e74984d9f4e71e6bf1ee43c7309b37bfe6228dde15539d7e5194c7397e8b8d86f56a850ea9)
(k 8 5 11 0x24c7dc752912e145ba49c247788b3de320fa6527cef4b897212650f763954937d8909950926684a7c1f6558192e936ea241848aa8c974380e6771e6834f92477820ce6f310ea990b939453f094aad41294b8f339c252a1cc8b13339bcd7e4cc950de2d4720e44a4a0c2636bf4a9cc3790922642424bf4aa5d0e22c4a481bcce6950e63fde6a349a844586517e7db3c358bf6797c22de665a6d121cc5b18ebf136638bf39a841ce661ce361cd3ee74380df3798a842574110f530e68b98b9d26a9)))
(br 142
(br 52
(k 8 5 15 0x8317e3fa7c7da8c49cb211342489ccce72d40c1649f9fce64c606f35f929739469d1267d8bf0ce9327dce13ee70f24b4debf98ab41135fa1c3ba561133181a2673ade921d7292567b9e74914363a92452622530392a6e3ed3779add362747b857948871967322d7498a524dd2f112cf1f6f339856b3c4550ef74ed2546263591030fef7a4a753eb50e78092d17f2b848931fc9b9ccc77d84f126bf11e4d45839a6c2eafc1f621c27a8c439ce565da4c24b2a117e28413799975428b17e2fe6e3ecea830a1136837dbdc1cd1e42c479423ed7f33458750eabf41b9d3e4c449cdf372664ae5e28549939019b87f4ebec24e79a6cdeeb1167da4e49c41cfefb20e50a2c754fb9d261369d0a3309d420d36276021365d3783cd3a9b45cdc2b73398c3c1bd422743791b1cd175375afc203334fb9d0ea9)
(k 8 5 13 0x891961cd06878c71cdf643c99879939eefb4aa8c7f9ce40c871127b1033cd132909f9068981996731e6ff5193eb507332d6a11939b2d2e206bf478e70ff196735aa8c73a5d0e3ed3311612945ad692f30ff22e6681b9d3e2d3290a4926532d11e7f8ebac837a3c3feb218926bb1949ab41bc2fdf7718088718efb90831df721448e70bf39bec25df7210b51ce5fc06e279226921f67f94499a6e47d763217c8312721d7e6f23c26e43974de9516a24df617d2e45dd72124e1cdf65a893106b7266eb908399bd2a790de1bc1ead43d98e39bee920e6fb20e4289948a592e3cc9694b25e5690a1d46512432984a845188c9cd2e2fc5f907063c3dee5351a8499b9d0e2068317e2666150a1c4dd0e41bdc7f8871f68339b9d3e39c75b1c1bdd615b6d7d88cc9c41edafb739cd26a9))
(br 79
(k 8 5 12 0x8320640e92b508199663331492932b5ac6c96c2406b93a5c50b7612ef065a5c9bc9e168c93d42cad0953992e25c926f9286f242650d2892b41966610b4ccca739888da0c4f6166534aa5161374588b8dccc243074886b26e654b517030be26e911a542735ab9c858693f84b643333cc2a65a4ce16694593314754cb448c642465b2151869109a5a8c4650616a69459090cb84b7547272b844a8c508a996bcd8e2931937485a6e28c7f99909375263bd0b34cb48392741d52e7122839275f90b1de3be5a3bca30954824d530918f0b34a84e60d69124e3d925839ce06fb)
(k 8 5 12 0x1cc6f0e6112454bad4638ef398734bab4285e620c459cdce22ef363aa426ef35a8a187841c65370eeeb2b8dd4643bd064bc6d070fa2132d22c3ea6374b528450906399195acb4f6a30839bce640c3dc65e642450bcc3ed0f11939cacff978ff464f6dd518524e72f45c45996e75683fbec0df0b73b2c349ceff117349d6c754a4c20cb6278839388323e0642c8191942e666f0c62fd1224642b5053266896ea5b09398dd16a690a140cf7210b5349cc5a88cad496c25e614244d944a9132f7d95d46b7)))))))))
(br 103
(br 90
(br 68
(br 81
(k 8 5 11 0x4650220d379dd85352c246c2cc659643d3588dbc2d91d2c92940838a04649661a2364263341195960453499484a06229721a476c24dc409fd5e1948d93b40d05964350988c9c4bc6510938a06e620440c0d064844cf2a9bca4af236236691027da0c448d91b3ec0e1af315e4fe0646e2211ba4c4452c1f5036194c0e3245c819034ccd457927819194cca44d6831186bac8ca2e5066a2324267b1710220683278287f0e6908fc424ca3ace68126249de649c4ba6f1b50e4269039a429921281a0cbe22ef)
(br 75
(k 8 5 12 0x12f46c7111112abd86856e230d7f99c12f9bc657a52498a549acde234310b408206334ba993b2934b0d353979190991a4858fb34a0697533386925e85d2e8683039a66672a6cb848ff133869371338699d7b2f8c85061a7d9dccb50e422673b031cc686bd898bd11a235967326a151a0c4c50663435e98e36040c6cee41d0c9384d6a3418dc4e22ef08d399021972144488bec43835cee42137a49ce23135692146c204d311040cde22fb1119b941939217dc4e7a0e69911a2369a1d49923488914e74907364839abd33210490932fac9fe296ff1fe911ce6ebd17a50c8a1cc2a98d1a818c81ce5e37af42f61297a643597e4511b3e93709e7d8c8672f6128d07d426364ec5f91445af6421375f91622107414dc3897e45949a61af3)
(k 7 5 11 0x8ea5f1323a4593586845a66530311b14198c35331112a4cd1b4c899c348381bcc3f87f41846de74b041af5e7272161be624348334c0d1646c5ebcc9b9130d6691dd0eeb39879c9c1f61a989314ac0c4c6067b12746c94c349a2135589881c35e6236bd779cd3ab70409ee261fc50c8b37a26f3939192330d07baf8df290de4c840ca4a7c6cf612a8b86bce061f72f097bed03130fb94a54e6af)))
(br 74
(k 8 5 13 0x41af49b93d40840cf4e60adbc979a5c6e06e121a53c81a49c22f4878738d8de8d146234bdbc9842f4c3510a3468a5bbc23546ffacc5662792162a83b9cc1963615f3788cf43989a9cd5f257088309fabc0c868e65183f14b8d9dc8dadc86afc2de9ea3bc9843dd2f3fcbd30d444b5273de1a49c22e9703296969ce373d98a642f47717a4f4ef430b3a1705a1abcc64444ca227f0ca1dd02974186587d2bec2430834ccd5461f45ea16818af9b91740cbda5c94858bf938af9b8bd4769731758a5a0f3d4943791140cafab9e5c226465cdc7d10225ca4cce22065a7a5e7357bede729)
(br 86
(br 75
(k 8 5 15 0x11d1258293b8a8871c4ea44c79c153b210410d737399134e8750eb3707770a76424461a3cc898750fa3a9ce36e12cd2425a630d6738d92121e777f81a48d1f6831b0fb117787d22aa0821ce23ed044f68238471829ce3640c770873ed053b3512770a2a0fb25a08709d66e05b0e8693bb853b490ee059709eceb218984ed043886b469a41ecb2185de4ee227d86b247fa0a888399ec43a3a710752ca1a7d6488eb2c8ed243e87d77c351b190e63b8730d6874887b03dbcd923493cfa196a3119828871f592f30a39d8399ed5e10f3181b84e329)
(k 8 5 12 0x7139ca4759dc948ee9d115319151c3294088dbcc939138a88da48598c822919a4c6e52813dabc4de2244dd613c4fe265b8188cc0cd60ef929a423677d24d2751133b9e4819c4e61921e7414d4b70d25a526329a8979e7414d61a734688dbac3acd2f31e67d8f375c0c2baeb8989496d11799270b725819ec708fb216e1579214a40b70598bae06386227340a7c3985b25277b2cce44438d4481c94444a640ce2734f88123a196614088dd2e933110d759e4819021a5e60f67f85340c95c2c91d632e961f49bc75e7194690727f030e18193340ebe5b08cc0e7e1f4929251cca432c7d9fc6cb74b0f3398751df1588a760e68a81a6231529c6cb62226526b1b3dd973701d6630370c3d0ea3))
(br 62
(br 140
(k 7 5 12 0x1920934988c6c64ca489a06286637b8572da219ede63ce128109e164ee22c43906f38182b8ee875f87f2063ede68b57a940baaf528ea0ca5b4381e503a0c34849cd1a2349488d79c0c97c4502a30e604b473799ee367fb240ef2f8d9fea52c840e82a50f39e8f30ec6120671a0a361a2bd1114640c9bc45e67b2350297)
(k 8 5 11 0x11b89a5c8d8c93b8899641ee361030f649dc3283bd2502694b86951b844756e2044753a8dc9c969cd463847090e324eb3513a4bd924b5c2591c2814bc240e681a056e2dc5ba1c4dd5e8b5294b20e22f37ae9034dca5a2b3b12f87c1d0269518e11c23850e52d241ccee20c9da8dee814bca464841832e670b4392716f0320697bcd17295281ce7a8d0ca0fe3cd3a8b3482073d529a503290d31151887c4c44dde770979173d25e7764c4427a96cbd922833d46c24204694182f51834cdc32cbc8b0ca8179ca52f0d))
(br 56
(k 8 5 11 0x27440a06650ea29440c253a43d031033b949dc50dee44dd644c5341c3f92e779d92981a7c45e6e41e5222f2981a8c506361d4a57592981afc2049ba1c8d11b21265a0bbd461467994b2914a64a52774b8f3253270817bb2c949d7031d6324938ef6f3ae762523bbae069f0949dd021949a8a790e5e7752a5d070d11d9d94749de61fceb2c2938204a594c9de7034f852a1b2f4a53b040ca64f034b8a514a4cde7035f846a4446852d048d77a8c0f6459483cd0e454754a46d0d4683ac9d3708da8bcc1cd41798f72940a5d9719)
(k 8 5 13 0x94a5c5e8bd2073d79825c9f8890f28d960fd2728c444c993bce06812f652242a527e5964f11146cb1164c8750eb7943d2ebd9ba0c4b8818ee995f89f1929d0554e88ca5d7a810bd98851bace643c1a676f74b85baf64e2333181a641ef412045a1dc694b897216cb1a64e232f381a95061023d929348e69709b88781ca54a44445c0c438973dbcd32bf1920699db25461845b8874d1034469a9f13bb09e62f6322f6129740881a7c94a13352f53a49c87a5c949a49393d0e65b0917a4f66a25e1be4f1128e8cc0cbd2a96f314c8f70968aac227d2f79c841de9d4ccc44be2b19069a9893b2cce49c81cf5d64dc96cbde72952a0ccb0d))))))
(br 74
(br 125
(br 148
(k 8 5 14 0x932dc26c9352c546589b49aa44456e27526126a5126a93fc3c3b854a6cc632d061152a48679112275526f49bdc4948897a610bb159990b1e53f0cb1dcae1dcf243cbd32ccb4b1e7155290b32c9354a2c294ee1bd1606526d4a0653b936a55ecccc613e32e1647465c2e86a5419152233f065c354a40ccde697086a6ebd06f40832c957af75687907949a6552730e62052e4cc49d0c4993f1032f39b853624c731264cce6e1378a0c5486d3c14a9786cbde6af282c2952056d061f314f69615a7b27b410798ee14df03)
(k 8 5 12 0x15344c3985494b4165c2c294bd1454f4e6af9f9414362af3056cfd03898af40d13052662a53a54ca491554a3c54a75ef1d11e115869e447a0639a669a12e39a6c459038688b478e699262895e8ababc5495f371523ba3e3b012924dc4bc3ca0a1f039888295215a976593f25c9fc1607312ca2e15e970974dc3439a6444c934789322e2be17452a68bcdce6a9929311e49288f039c0cde9d98aa49b87344854e162266e7309337a7553498eb8426679a49524b531a68a18734dcbc50e5e99bde161034ccb47bcbc4c8899796e112654f949a2cce1a15f1511647aa444d5e1e6479d447d64895691354a5c4cc99b855e2bc37d44810f34cd2eb49d41bd5e4ba255a15a75112972824563b6d549ce6f11))
(br 95
(k 7 5 10 0x1cc4b65f1326647454a36b221b354c88ecfe0221b2794c0c26d325691b54c4426d3e0fe9326e1a0e71b2362a63a2361b333792d153113e886a22eb25286c0d1b4cbcc399414c88f117378b2ad498a9126990e616e9b87ccc8d87399c343fa2e99c4e22e1)
(br 135
(br 116
(k 8 5 11 0x386a6971bc65d2c28b0b236c652432b86a69b23a4544de0a44936cb4691d2b43ccbc40886ab48146ced2612945a9444a8d071706f1dc4a49745a950620e7d899534dc469844693aa94982060e2251a9314a4c498ced364dd12cb51d040ee6f578bd15f5b32d1645440b2d46225264a44091552c353617a6308931a2c46cc66f0bd32d160decb0debd4d85d20432a94ef7115a874b88ec54cb06749d2c46d5e499bc3861a196a332a6d1b33)
(k 8 5 13 0x932a454d4a106a5839f41968328e5224d53251494a526223492163790e0cb52d8683294b8318a53c91a24cdf3154ccc5152619ca9518a341a642524ed268226641a3b498994b2dc85a6e83054a752649c7f93aa9818a514a57a8c931522a4ae2a5fe2a4874ec0d1622681995334120622d5e8e92921e820ee6f16e37d849d90bb98ff4ddc4f22b51b339887b5048b9e4458af24c49d266624d278ba24519079384d5132781a649d8794daa640cb09611bc9b3cc568329868468a38688d40a4c236a946854ccd2eaf10628e5206a8d54b2e4ae1))
(k 8 5 12 0x11109d54c7426ea594c34bc86f195522757b410cb5297a808bd50622283115487fd0c938cb2f6670d153808a59ec6e52ef2522f499cd5298d821e3abd7f81cd5b331f626e920625e360b3272f90324e3de6e5f286e957857a36f340d6e17b0b40c50cbd7ba5c20697569bc518b73b85ec2d3609b85abcdee9928794f42bc6f4f512e113624e8ad863a2bdc21232d19657cdcf2106bd0eb49ab49b941137251133765a8cc2126ad0b9c6e86af37ba62e223790cb7fc5481927888f340e3b4f0cb70881c2c7989d81a831d98a248ea163be8246d0b9e8733be4b2903cca445d06cb24d4a2528a841c5d36cb5189bc5c4b8e70b57ba51705))))
(br 86
(br 125
(br 75
(k 8 5 12 0x2f43ac84aba22494779d64273222445de31a3c3a91d5e8226735ecde220999d4e7370ea0eb33479be421e686cdc388a5bce6f311133ac86d27922a4557a23c3aa763a13a7508e9cceabd90889a344795344ce63ec943187d4e91324d0323acb399d5c20793acc45e9338a8fa18c7d069989cceb3788aa44689bc751111137af45e91d31a3cea40c5e9579bc749f93117a3a9be6f2182a242f66620a88888a253331bbd1e1960fa52ceddf411131186c641c4911e6424944fc79cde4305348650a9a0c95c21e442d37a99cc44a4c9ba864351599bbd7a1949091e690c64ee422066b29e63869e4229f44ee421e499d3c3e9273b869c54b29)
(k 8 5 12 0x39cde229f26e999374cc445299b9190dea999af4e69b07399888a3b333392f43482a2b293884860a44666739b91d23a4091245553310bd8e90d4965f1946870cc4a9a9f2950c399113a91d92ccc4565222b21828734362254d151c63b3737a4c2a50d3782361a409843aaa4ce475291027107140a348691a7721a6f7b8934dc3c283332349491a71338869c4de05a9d4a4408f64f2629f905389cd3e1531347c0c3d9224cd3644c4d8933a89392aa49dc0c4bde61bce154d144d85b1931549cdd0226c9dc0c4854164c561a0f6f320a89266358f33da44456664cde69b22a4151540a4e524947911508b2540a6c11e6e48529799131d5253e9172a63dcdcde9322a1524d5645489baa62e6570823b3737d648e9159b91579aa66224b2f196f38ca34e6af))
(br 146
(br 75
(k 8 5 12 0x9323b33267291439094394c148d847c745eca66617aff414a48fb29a1c644f434d0e364f6261d505908cb0a5a49dc8da4e999bc4cd133b9f6320e27b20a4ece26f0cb19673649f652ef1133a818e92753484da26732267b658731fe590597f90f869c52644cf70ca99c3c1a4f71b3b8ff0713b927431968e8af5248d9fec938854a76650d2ff46cccde29e349943ba6c3fe5aa30ee49c4f66f33659cc253337f835cd61e9313d1fe93d7c3ad5499926bf2668dc3e924cd1b9d90d3fd1b21a4cdfe4ee36c911b524b232d535996c4cfae1)
(k 8 5 16 0x15e3dce69b23ca19c2930e61ccc20f6a304a5533752c8a731f53627c87a8d0e0ea1d65aa34784ee1b27069a0c5d1307b40c3d2613e4145e9bc9f939cdde13e45d26a9127030b65043ad14e628a26e16810e685a3c5150247c64c21cc504e6933ed2c2057a4ed462a55e50527498a324d0b23b3339cddd6c90a91ce5a4781f475649cd2623aa993f89a069d13a7d26a52e5a41454cfe068f75afc26ce62f4c2475057b8731ff0f7091b40c296a324dc30f5483ecd42f4939bc9c8bd2d030a9758ac9344d93e6139bbc1029333837c9c498dea9578751027f94c9b87ba594b4d985462af370eb2726c46ec63fe666f24e8589ea8e2e32e374b39b85920bc936a64fa367314141596a32b22be5e5963a165a0a0a932bc57a6d022bd52eb1fe2960a17b338ebde328d))
(br 139
(k 8 5 12 0x1c2730e9232a94688ca2a6322622705409ed22af26e3a49e88aa34a73357837c9c3ae8a4d4778cc578cb1352737d9c4f66b5164ccce69b2929b88f26c52937409860a14c1ff49277371c32f3aa3c9791526f0534a059220a26e1ae113643d0209a4561f4922a14d0539cdd5e434a90ef0e43e9d4b73596ba4578cb49e760faa932e9621a399379eabd371946a8c9391d28a1c4389beaa52d059221a735f851e071382949075a4afc4de0a52c999845643a936674911529933399432fcdd92a322a8990d3788ab2464cce6eaf12f274a99e9150ea52cf69228d052a437a1a32503159bc3dd244ca5cdc26761898479150d204a99bc64269458c88f1ce261344798ca0882985025f0bd5ccbe739bb25d693)
(br 153
(br 55
(k 8 5 12 0x4a4ef08d2f63611aef9aa7665065548cb799de4851b749d454e524dca2b8682136713dc26c8f32cdc6622b5522a2bd3671126cb9d9370909d52eff7489b1279aa5c242754d52f1b77b241d5373991e075aba1b0349afc55662524a491d54d54939419a893ced1a2248da1d2f0d7082361a1d6929726c86a4dd30f12e12e1552757a35920efa2c9c24c975e99737a084b922bd08f649945e89b23caf159484d8b3cde827bd1622184cb0f79b824e6ef7479d63b19)
(br 62
(k 8 5 12 0x4dc3fc7fa1e520d3490ea234e6a989b843fe1aef11a46c39c4ceae9034c344988986a35c2136a50b649a7a9723a4f54a4762a8d74c3c40d4a0ceeb47870c4c44cee8d398398ff1ce26e121ee949afc1dc21f0d52d052e06581a1c89a3cc619486a2643444c4dd2a8cd4812363a6263a474c4e5a23e2275398445e677222eb0f386abc8e902734d865cec4d61e4d5e62949bbae274111d25a93cd626e949b243289b4088f01d96d2ea3079a5dde9b52847afc1f9133bce6973a89b0eeef04b9dca4abe82f320654c751a505131228d1d425dd2a52260e28d79c552719)
(k 8 5 13 0x234468ef3504de1aef3ca942a489d25c27791b26b13749d4478a4d052e26a9326aef1fe4d447c6c4d5de97a08eb9bd26263aca308d39a2a46d1511f353aa5c11f3589a4dd21129ac449a9c224c8f52ca44683cca54b2d0971ccf3b3a220f2a594cdc9691e27e0626eff1e771518891e41e54a96c6c8990b22296c4ecf354bd061ac911a234ea2361a42c98a22eb47888a3c88898c451e75086b26068d3985150c86bcc2362a53e1b0310d9ac4d26bf0c6234275024d51b0d0e218e6e97518989d42361aa54d486bdc524ea5248d8aba526234971dd370f1494de2223e3a52c65a34778cb46c3409b9db250219673469944b9263a63a3ac2fd264bbce2275a284989379b241c5e63cd928d8a832a830d026c8acb38a34812063bc9b3ba3c7b8a08ee7186a4d4b19)))
(br 62
(k 8 5 13 0x3fe6b490eae92524a61a1527588bbc49c8f2a23aa4ce60e2932d89312679ca4398739bba55e3a47524c9ac0d2ec90e2bf26e276ef328a324c57c9c26cee3dd266115e8ec0c2bdee77a5d4a2a69725aff0c23dd9223a54dfe88bdd2f3708ea4dfe7112eef3ac641e65f1e6a324e89bad26152eb0e2f357837c9e06077445d69b0a59e91224ef31d30b4dabc8190357886bcd132222bd0389cd4e6936484b503a8c4c759130b6f381a1c89a06935f9032069ac6c389030e31b86bcc24e6ee9119469fe4446993832e6ac92953b8dbbc23c155924d5c29d2d822d44e60ff52cb60627aa514a8acec86a2a4f4e9196871d28d9a8709ad4b518d87313a8ad9e4f134b894824ecac90932986a948d91b83955a8cd44b9022270d081b2a1b2952ba61f41)
(k 7 5 10 0x8ca4d0b08eba66eaf0938a9074edc3031373989b9cd1e4dc9ba455e4648ad24819d34f13526b2dab945a7bbc7091e112329ade7374bc6c818e64dcd62f6764a4894ec8aa6e8d06379a455e1e6af22a9b915779cc79ced364dc4697c9da75272721a4a4ff4352e4d50549882a4dd30f))))))
(br 82
(br 62
(br 140
(k 7 5 12 0x8dbfc518834bc34eb106479e643453d3346bccb70308f1e68b7d8652051a0b68723d7e1d6631f6f34d89299426d1397913205e73d1368988dd348179bbd2e770d64544de3681894c9dd279b24fb4588b11b434a7611528abcd1a3cc79cf52eaf12f8a89789799bde822531525e574c28aa0741248a308d43682eb0c28abdd1e43caea06f3035a1e799bbddfe93)
(br 116
(k 7 5 11 0x22c75a965793c266ef6589ba2d5e49c9c7f865cf48385a36504ef89a5c358be20f270598ea5d26bf08124f4141881454a0c35465048ea66414d897c4c2362a44d2f331373b3b91b3248a91d49c40c56c28d2269757821a2c8e8534f6823c91aa3173103332ba6c8ea264a51b44e82087294f666976584ec543b88ea74a0a4aff2ca5d270f)
(br 128
(k 7 5 9 0xa946c944751e23a54a3e2a2648191397a6f590c218cf354a072932bec2d86da58535489b11620d36572791b3dc494d243d969b0f345894a368b81abccac923654dee4551e494f343c4cab210396c350b94becca97)
(br 134
(k 8 5 12 0x9b999848da5c31bdc8192546c8dcf52e2fc1866a97968974dc9b8979c682613c8bf12697065418674ba753210b30a2c5766644d2e81bfc22697658ee8193c1373321e932375d309132273346d2e29f6b46e074164b8465a0642cf249d33779031de97ccde650427a825727697038997334ef1a7916120cb0a8e82506a699bde1e26c4d99424dee4ee831509ea4e1e32ca08e37199a5d037d899d0417e6620d2e93cb479a4c17cc693c0d7e116af126282937b89b24ca0cec26cee49a1f6f999843dd264bde642c26e77410eeff99a5c4cd2e579272726a79c0d9329)
(k 7 5 10 0x2376521649e374f1962374f30bbc4084d9848d9ff2d4b89724d320d6bf10b8d8ffa49d428d1a43d1325a89c2d2ecb54889a5d3710f659334deba44c899dd2eff13b89827a5d971b64b8452d067d97e20454ec2971615494b40c97a4bec2a5c2bf1de8194f4b8a5bed0240c51d85533da085793c87a3677a5ca19379993757aa420d96505274b40d9329)))))
(br 116
(k 8 5 12 0x44c5fc6c8dc645f9073710f9490f85c545faa44191b126759a832e0a24e1e9d4dc9c24ea223493126770a33f91a9b8789311a499dc3b92643cfe9b12524d378aa3d9210f49cfe935f846a8c338ee9303fccd26bf12621e50e3a933fa6c2066e2fd528f09b7589dc3e2a32c8e9d69393a0ca71711712f0f99897498cb22eef1fe45d96a302cd051999a5c4cd7a23451996021b4234af3365c3d360578bb2c15d967508ed2c65cde2f1525d1e3bc4bc2c9b825cec65bbc9f171378b84b89b93c2c4ec1c9bc5d7b0504a48e93e964a64f176592949d075ec6419d7a205270395e83caf4ae19d034b9485ed2c5f9b812cca9d10292d14328eaa3278bd1c3414bc3d068b)
(br 56
(k 8 5 13 0x1ee9b136975247f8939b89313e8726a8f1465ea1e9b9484bb2d1b12eef09723cce3dd27731fe77a6e82c90cb438cb8d843ca44a5969b32843893798f34db261a2342db2c5fa0623526eb0eeef47c642d8518937596d9240d2e4a451cdc49c3c8d25d361fe9312981bad7e17aeb43c4990375afc8789393875af49e436068329c94103a8847aa6534f648c97790f2bc9370a0211e5b20c4995f37136ef08d49e930f86846a8c8693613d0341bae331721a648f33b9190f364c352621a4351a938788327c1e4860fe433497a9b24a267191e55220246a3c9287994c34c2937b9370f386a34a9579298192121654e1f292768f2421e44cde715a4865ccc99cec31dcc999e6772674f0d29b94c34418219a4ee5f883086774dc941fd521d5294090320d1e4554186c652efb)
(br 50
(br 140
(k 7 5 13 0x23457a7c8193e4cde6970a7ccde68b1015e8f7658bd1eecb1eefb0c6972c87705b51b2c192a365a524a602a91337dc545e891405de46a5ec2117339d6a3a5a3ca5899bbd2e1fc973ce764cc25c7f99bbca19e7015e8f7097999ee4311643917998a0ccdee13c1dd2f3379985969b1f64b92943ceb10f4bcb4ee3dc9721e5322e938a1a9e46c9de68b6589724ef35e94b24e4351a4cbce0683)
(k 8 5 12 0x97887afe62611134b95e3ec85a0e062065f881afc9741a76422168305ecbd3d41c3c0699ea0d2e81bec106973ba06bf98a6446c46d9651dbcc24cc8788bccd16cb2bcf78a883818b693b22e7a3de6f152c25fa6f2710679c0e42c922e40d3e1e7331e73b4b93332451a5c8591564cd51e0459e66e32e1ec912d25a7f3dddefb1961a5f61e68b0859e5961e410d166977cce5a974d843cdc92c0d7e3dcbf1739b887a2c79bee771517e45cbd64c9c8784342d3243d169728e4966a79c0d072910b2072146d9242d0f136bf21e42e06830519072f15f0b6491b237035fd3d3211b64d0c64887b2d36a31d6298f721e85a5d328317f0392a2e206216834ba649da4a97b248b9ee8f12e7b8ac9e5364542d8995ea5d07370fe0ae9b3ce9622c87a76579fd5209090cd296a86833cd2e81ca5f701))
(k 8 5 13 0x22c4fa047da6c45d160338aa4d3a24e8b4d8770d31547b2421e8b6490222c630c628e3281478a30f213a47bbcef33069232799de66fb13a3ccd23cd968b4da5c25d134988c9b41ae06994389724c5f3bafc8189d4652e43c649198bc9c92c0ca60d24f64e5190b1dd3b0321634a5d3259493a5c93869338c98bc541928c8e42bade7627ae193c0d168317e26c1b5328710329932830794590312f8a9e506578688b14c22b2f1171d13255a5c642d88c9d6518f6960b687548475f6f75ea2ac92fc7d899106fb7ba5d1f01)))))
(br 78
(br 146
(k 7 5 10 0x115352f4c910326681ca56e325466504a607055185e8930debd4dbec3aafd52711261463a28c6520628def419490325a97a52ef649f426d7a2533d12e08165a8d1a9b87852e2e52e3645d0621a8d11739a044b61e694da8d92226b722e106599691b20c93a1e9b65a8e0a2347520b2d2a57ee9)
(k 8 5 13 0x5fcd484a3432446aa59644d0f3ee06652363bc77c9d163ee0705020d1b03146505c30f9a83855222d0f9ac0c0e713555f6bd32893c248d1135bc0c3ed1a24ef340cdebd82cc425281bec0e6894251abf5b8506068ab848a9157ba3449e1210626cd3418a884b2c81bccca26b0344b25470d089204bd2fe8226d9212f0d2a411a37aa61ee111765b244c61e44d6ebd0b78789f648b75ed14ca23aa90ca1dd1a23acb41c3c3e8a946afc4ce368b906c93a8650ee4da3446afc474d2c911d4693324d7e32c19749a58bbcf66e8f0ea8364c5e2a24e13739af626b726e20e5a49d1b43c4f64f09089469024f483a1a6f1765a8e0ae9))
(br 94
(br 87
(k 8 5 10 0x6f2a4389324dd1a730aa46837bde0a0def7929d2811921cc8aa8ac924a3dc9a9740879c5415602e91d2989c51b0d26e24b0920499869374cc4edf6f38c8734643fa32a90979284bc9437d0cc681948431fc3cd16991313991925c739ba3602650878c91ceab1b10287cc44ccde4768a2a44b9cc4ce37552661ccbe89d15e7193a889d5479d14aa86f46a5c97839c668a49c809e6734db24899ef0f2664cce644d0d2274579becca49ca1cdc37a8a89bcc24e8621e8ba4e6e2127325e26e912e42d1312ef39392981cc60a89)
(k 8 5 14 0x1e673116fb32a24808235038cbccca8311a20a8928a37a0506454096d966e658cc9de6758455e72722e0caf393a34106817488cc5d130539a6c456823263a0cafb0fe21ce68d0811537d9ccea930459f70b2128702337884bcd1604797a160b3378ed4df6733a91328a989bc809f70b0c63791a227551138cd15f67332a5d1223689ba41ce3646c8dc95d2454657b87342484ba4a0880a364a4be664548989bbd2f19212456320df190ca46d13253338cc95dec922a4664a4648cc5424ec24b83693342ccb6139c95eefb478267257b9ccaba1e204999cdee6f0fe45ce68aa3a0ca57476524543ccfe1bc3f9ce52658c81bd166508f1d67392869329c602c91d204de334179898cdd01319011ce166544a5d36a9))
(br 87
(br 68
(k 8 5 12 0x4dcbe02c910d8bb848d84ba6f1b2272f86d044be1f310f609789a06f38da1b192628c95222ee13990f036b25e71923a0f3399b436c6593558d9d41ce1a1ce0245e3209e7b232734d913404409414cc644091d44ce6fb798e11ec3d95c3ce5e45c89a6f1d7d893bcc7b8c9ccea0974be130d07364886b265f0121f3122624ec90a965d05e71932d142272711345dd2739b865a2628e6e4bba63625d012368b97cafcee1a126a987cd48ba261f7131d237c9d0225c74cd6361cc9323afb0730be93b7c5e6f05)
(k 8 5 14 0x21af310164832666f38c9944b9179aba414cde20b732b245e9f379a90f808e1282989611bdc3154d61a3dc489bc86bce327127a0a6a9928f709b0d8492d51ca7cbc7dbdc4b89e93c979955226432aa65a87c6c53c654959243c7bb266b0d14f9a8a975cde024d49392e25c4bc066ac9049996819ea2b0f74854a1a2a66eeb0c91222a4ea659e92584cbc54a131d24e8088114d54c04ca2a4a6c6cea5bd7909dc6d52538abce327d1193e90b12f27bee0232d25125648c924b193ed150215111570b24e32504ccbd337bc64858a3454ae39c066e4650119270899c5e1246493a668a465272b99464a6249d2735070d2464c241f67370a837926885a1ec980c94349d210f42dc2711d3491e7016484bde6c98cc561a9b))
(br 84
(k 8 5 13 0x650cb0306f45d9681897c251d23b150cb648f79a9960212e6523a8aa4c1951d8cb2dd28f1924948ac760219428e9e52428d2e8dd85c3250e6465e6282fb135504e713232f34b8970f38d8ec43e661c3614d636535196e5a0654791579c6453e37018185305328ea641c839ce9625cdee12265188a8ca978d91511b649951f012260a632a8e1ee9659f451632232f33860632c498e93ebfc8199645d335f8977d9cc9e839bee62e13a90114649c3e6a89)
(br 81
(k 8 5 15 0x1d33510922925479274d884d04cb0d07fa368b25a23c9ecde2a11d47a4c50e3622a5be96579bb2e6b17749151161127527a6536c6c8e9379ac5e021274da12a2994808894068a24e13350831c66a49c4f13799b2d37158687524c8190338bac479179e93b1fecb4dba64ac920642531449251063286546c939acb47f9258d87f96f9bd2c17d124dd1f1b8bb2dd305102109409f64a4544bcfa44c248aa6e1a263411261948165a5d157b87521b152924961b2d1098690240512930da25d021d449e2e8922a7db089ea4a6d09ec5e0a92a06964ec2ac34974db2dd30f0f341a3a26f5d25c3a6127322a92d04a490540a2452dfe3ac75d2e2e4cc75d2e128f498a0a645051d1d9f44561a93a0e061070f20a93c5c20912ef24a20aff8b87fc5eba41430c5c8ba25df4b08795d1620a649947fba64a43d0d1de8f8ba6d9719)
(k 5 5 7 0x12512f8c883a5865399dc4d61a465e70326e8690d9688f8e84ce2a8b22e999ccee9b))))))))))
(br 123
(br 140
(br 94
(br 75
(k 8 5 13 0x752b407554d3e569b9bc4488937abc4de8257d0c568ad8685095b4f4dd0d378979cc9924aad57a4c329422a4a4abd274be12415321fc3fa848d840d24cb9591b17e5e26e6e895abcc1d51a197054483aa841d49218ca6c24aaa6f1d40a244dc4dd0f53ac8ef21281979956a2526514293097bbd6a82a2532b30892d6222d4b296a75948b50655aca5662943c8439ae52652aa21f1b50d6a8912620512294b5508ce820de4350f4516a5789b84bcd1a24ab31de37c6ca4acaaac345a8de2253616ab38d85f24c5aa261b6d242554b559d4e5e136a92b4aa9bc5556a8126e8f8eccc59849e8a552a649686ff5088696410329599334d994fe29424b2f24f2932acc7f897bfe3a24eb30ca8794a84eac3)
(br 73
(k 8 5 12 0x4a443499a3ccea51024cd1ea91614792b2a4a6af20254c248087344a645788f2bd1215214d5efb152c3389e424a535788aa25524144955efb054e5e677f87fa2a548e74b2fb0d5a8d0e6455221c51a51439c1482937a0c551211efb24e46c541cd1275548a1b2ca1875938734565ec30799cceb3315e46929a287fa6e94aa43a91a738ec955a6f24a30cb6133250c3529e58e30c2a9be4e42475548fb1bc3fd1ac30ba2651e4cd3724ec36595423df6234de121939bc5f619d44ca82a28c708da7c945048d37b2e562666e3ec3da64c39fc14e6a1)
(k 8 5 15 0x122ad07350ca994a84468b5296770ee3987361a3410f94d2c5acdc9e27f0139a1c26e77a1d6a89011a87a5c94998a24fe02732984a64f435a9fd4204f9b887779942350e19477ad4ce414e6894cacc26e5749ce284894995320de9156837846d6a9b9ee8623646e86b53ee2a910e65a859c9c7382a6512af0bbc55335792f32ca52bc57c543ee2a3faa45291b3331894cad2f1121be9e9ba5f530fb3a8469d4de2348a9bd52cb109469374cabce68f039ccd1e4950221c86a456a2d432a651a2a448bcc54abcde1c43fc2cc35224cad44a6562534b599e62a527a188ed1437ca666a13f85066e0cf41938e7450af3bdf7151434ac50cdf37578cb50c14a19432bcde3cd330c7a0d0cfe26eff21aef14147656998ef97d44aa9df0f33ad5129b)))
(br 82
(br 101
(k 7 5 12 0x25c99a3cc71d4548549c48a9312993c144ce5223ea71d2a60b2833cd2e0ca813aad4828e21925943886a1c7f87721d4351c9487ccd362bb5f47421d05328a9a0a6540a8cf34b8266a09c61a8ec3c50937a1bfd261414ba8c50a4c94bec288ea1429394ccd1e6114d8e887a1a9321e194a19fa5c3d8a93a90f435274b10f2ba6e5229a2a6529346dfec3)
(k 8 5 13 0xff087879c48d061369294de1a235fead0592f83cca4ae1fc3cc3d8e50494941879412830f9b84bca543929e5fe7d1328e83a9855a43cfa1f43e96ce21c51a8f0c31f461a5e1a47a0c8e91d4992f24a4ad329307f06197a66529b0c99981e47b297da7cda0c749cbc61bfc31d327fd064225c404ee3c9844988318e4c863a6f2b3fcc293a5838bec15d367d0c224d8ec913699ae9b4a0a5e30c49d052f21b9a8423d4623d2625c7f5a85924c3f859242f31fcf6a14c8990a3bb9d44561a63a4c49c744b86d498a324d8f290be1c52e234fe12f0d49bccfaaf))
(br 70
(br 130
(k 8 5 11 0x2a6af0cba5acc578cb2bcea1c4cb50c6c2beb27fc94598ef5089328b1b28e8f578475134165cac658a35089914227d126f57cdc3883c9c5668889707f8da6eb30ea92a8d96451961fea18483aa85321c426e99b9a847db2c7dc45461132b06f3acdc1be6e24c7522656731f68d9431bc44a666f27579b414c849c5663ed5a0ad378b544c9c2b56b3788832c94b323a24df6ad019c969ea252eb5658a9c9c9325616ca35a87337a255e81)
(br 136
(k 8 5 11 0x991d68926e39b1c265123fc24c765f3ebcc3d84898c4ba4ef34987b282f344abc639332245743848ccde6ad132af8fb4496f1e61bcf340a5e6e0f3658af26f027321a406ba97998af0614ca6c6589936bcc4d857a05e68993861c6c31cc72f0de1f5e727aa9944ca664ce8a25d221cc612ba6584f1ccdaaf2aa4cd554dcca7faa4de20d370730ee8393a6e9903bd14a9328c9d252333799d47f8a326c99a1c4ba66f386830bcd023fc48a1c99a6ef3568579d67b13165d546594628c2bd332f4ceba136cb13637abe4e32cff1ff0d0cb79a052f7b12e639dd12b5)
(br 142
(k 7 5 9 0x26f4b0a3499968f24a508479fe3fd534b65d1c578cb2bc9a196895a8af292ff24e1bd5e225524d093a8d262a55e7d3ad3429f334dc9b85d95d24a95081bea737153338a32b0de47ccd9687049a7996126579f64e17ccb9b8cb2be66097c24a2ff3a82fa24c732d6af3)
(k 8 5 13 0x2d417c44aa486acd260dec7508869f55e14373524a3410735987328d415088f1ccb50be8957a64132891d56a23c2a507154982fa249393737465426ba368890e67d549d55f4d0ea92825dba759795a494a9cdd4d498994bc4ccdc54d05424ac9ba1a52ebf4114628e6e4dcb5a0d4d96ff0a132c5acdc0da549d54621a639fd2646c32ccc18f872d8a94bcad5f4703097c4c8c2b350836a455e455272f14265a6e51432a8a9910709a38a1142a4a450997df41d55e49e121271c5234932d6b4d648519278aa4c5496acb065598734548ad24fa1cc3ea4f154985ab2c998b7cad156ec348aaa41025f5a9150e6532a82fc9e134944abc54a8682f3))))
(br 90
(br 76
(k 7 5 11 0x10d0ea17d121d5228131d291de1df0d4d86b1dd0d4187516626c9a4bc835925e3b88dd342cd027b0deefae9533ae1b3144c4431e9225e42574a0c844258f49a1865041a7cc2c775a841e66f3d97306559cde5e242650ef44a0417d024dd1b26f5332d64909f61be6f4393850642652628106b328b344d649b86ea456644d0d2eaf)
(br 64
(k 8 5 11 0xeb4d25625d12146973ec7423a6eacc4886161cf52e4ac8e9540a61e7d03dc3cfadd5186f374ad4fca40fef349d464dc2aa0c8eab53e3bc3aa0c3a9f43aaaa0eeef20c7fbcd46894bc444748e95498a1d2751898b7494929ac9943d8712530f25265ac929252c30f75125325a19fc0cf1d374e2444c3329d4519091464a61e45a09552aa8799e3a894bb2c798fe4162a26eb30ca7f0fa751374152f5987f79c5522146750b29b92f2569796c32a63378aacd3e13e65115199f48e85923a5b59a252eaf)
(k 8 5 12 0x2fabca11421fe9b3e84b9222b9f6931110e10f112bcfa2a63cc392a8ca184551950ea34482261b1112986b2c88a7c4491b9083ed04378e21e66f3ed361aaf48b242455e888890fa224aea327c26e8725d964511214344abd2220c449ec44c75462b4a107143922494fd26522929125c4b94948cbc448835cd464f8972287b28c9f14b938af8aa44488ad4f926932911215e89aca430515e27c97ac84f9bc974884cc44cc52e8707f1ee629faec463610ecb485fe75)))
(br 86
(br 58
(k 8 5 15 0x3e8e6af073205f6a32528e8fa1431d1f5468715e152a1438af10ea110f1d10f11998af1de897da7c47529444e60c2a144546324dd1f70557a3c50d421661ce229f998086650caa93580cb53439149f15443a6221e3aa939cccde252737d854c7479c444456699b24fa9707d978616e89f97c16656165429f19227e573305f4b8c9579f465a2a20a94c9465d3e5627c9996f53c2c88e4954f54946571db09bc65bece611557b2426e9f30a846f4781666e4a4e2970a34b854a8428e9e9794a0a41687257fa4c22acb23a0a2a994a850e43c3ee5217cf67307350bfd26c3)
(k 7 5 10 0x1cd26fb0fb499232107b3e86d4550547851a0afb0ef7da7c1ce0a6f448711f43ea250e222870f6f327f292430502aca4e31549b245789121e9b2be5230c94bee220936e89b166af32ca64a0b430c59abc64a4ecb298a837c74928a393a22658cb49bee0a81))
(k 7 5 11 0x1152642659226652751414c81f502993aacc8a932265664948a8997faccea05f504409d5327d0ea1d60a12e7d4cacca9b2a4c5052784922598c954b2c4249587537a260a20a911221e6914cd126f093a2529a29f59249ca0c949bcbc79a241bd372ba1fe4e9f36c1447897cdce6224da25e7d07318e5e8f16725a49d532af))))))
(br 80
(br 148
(br 146
(k 8 5 14 0x7511b55d3a265ba9bcd49b8fb20e7d4ca548d9339b88f2be937daf43097a1bca3a7e9da0dd61878ecec518df2b42c5e9cd2616a9911e368c72be73498a357cfa756e8bd404529f4528a52d89f9334da949faf4ae47456a16752bebd39a4df61373315f99c2e6f5d1619f8618df1d50d3b186379e4ea4d431ccc1e8f2c352893266498870ea9d61ced7a97166256c71ea6a0c23a83ac754a956586907f4aa66924cd2f09761c6e762544ac75090da6911b5a9313fa643283994dba52484a57355a8399266d569d40eab54192b4cc15d370b4983ca548315785a4d86a54fd2c2169312e31d2651b0ca594b99c740cb07618935684f0de29a4d3afb0eb27e163eca314c072a34386f49ab63b373a885831ca6938ecdc398849cd261bc9347bed7aa9)
(br 125
(br 82
(k 6 5 9 0x20c8f0772f82fb0cb693136578af26cff2712f3b9960da42e96934f8cb18e63478618c612f879dc866d1013baf53661075618c342cd52190b2a647a3b015e8630c67f23e4297)
(br 106
(k 7 5 11 0x26c2665e4f8993f87b1fc9f18d24137015263a4bc4c8a8cc5bb3b1ba974449b98f1d4aa8c25c9b978388e69b4784991eaf9cc3786f4da5e220528f12e0ea9724e4f078e84fd2e9143c30e5e99c7602bd1492935d1873d27b110dd4de7b0f348889cc9f13a8313e7f126418f461a7a1be224f61e759886f0a59d58651c9c07561d2e1e28c9f99cc63aa9)
(k 8 5 15 0xa4c3c7321327057c26ba43dde24ca1a1eef36b74518a3a19264f642ad05f398318e6c7478808e46f0f219602c34baf42924ae7a27e96734b89d499064f6d218624cd30f12625ec3099faa402795d3b36b744ed25924c8809326d3288f49cad3a84ea5c8f2163b89b137114fce693093839d57b4509d9fe4e908504e7210da1ee42a36e8411a424cae38851329cc516ca127378ed2c9dc9c5b67e4fc9dd0e4e4bc855a224388b7cde3a47a4d7b050893a8419127513e42e969903fc2d3231a48c313230d334fc9c4f93a979087725d7ab50a94989324e42c4fa5c85c9e7a518289f43c57c2d3242c9d23c37a0e2167361a4c574ef015e8c321693d144ae6220e57107a4c2e8a7927a4c61e85a6461aa4ea0f254a02a49d41ec6fc291e10c794994f80af63a95)))
(br 155
(k 8 5 15 0x8e92b6a9d546931aa1aa933a89552a5c6a8879baa33a89b52a3c518ff798b33543a524a28726280852cc61626e229f17a48454c3daa2f4549952a3ac5491d3a97a9515e153114db56666f24e4b99225c808b328c5194e7e87548b2aa73f1264f5533db251103aacdbb0b9a85724c754a89aa4e4ba8daa24d3d08387c054a35487a968224c88c843aa541125f21d46d513680a96667d093a562210cb30bea31064d85f51cec14c37a669b2ccdb4b0b39a97a97878730c74a98439cf43eb7423c9f99a6a2bc532e72faecc61699082a5e421473f0b3a9c2e921aa52a7f0f1670b9e899286167357fa1c3da7c1aa5f518b3a5859947352552f0f6e92f0896a8893a87535532264aeb544cc3c63490ad5a64e146d58794b14a6ad4d4385cd44ca5662b5)
(br 135
(br 84
(k 6 5 9 0x257494f44cd3f95d845e986525013acd4439093aa5421e620af98d04de0710e252d5759ceb1db0cc586d5)
(br 75
(k 7 5 11 0x991d44cad4519661aaa32cd6a2d6121ab2b1ab019987509d348eb3d2764da027d61865acc6accc59d4c4cd9626692c30ecd44ce560755aacc8db0ede265351d50749875136319261947b1d5874f80af443851356661843daf56a12441a94519ecfa294194be6a9d421c9d32c04319494393a35480cd43290c793ac1d8618c808cb83b0cde95)
(k 8 5 12 0x95202bd098cd4a614f173b10665a3c2b430ccba7cee620b638a9437b2e56930872183794b2b0a595ceec69b1262d4f6262b5194ee0f642ceb3107d21c6d0eb30fa264ea2656a0bec3264da13180cec4c8dd5a9651a5ff2b9a8838753ca4c498413ba652aa307f4992b32c38a0277202bd20d8e32cad4044a9015ea1d862025ea4c830ae5e9064bd0161b1c4ad319790e434d83ea1c3b994418ee5b07b329fd6609543b0c21cae9b09ea1d865b03f14d322544dc058641b1c7a13252a6ca4856d25de12253808a510eef14b011015e88716a7b34a7536c3080af45a9d53a4f43a9df3132acc9f4b)))
(br 110
(k 8 5 11 0x7d2bc15f45379352cc54a5cfac906aa541ed674b1ab413e935146d55aa1c25c368fac95784aa0c97518ff2543d9fe7559a646aada09fa1c1d6a2e6d54d415d6a9ac1cfb210fa5683e92a4fa0d6a13e5b0615a9526f133c09337f8b50fa9516b21b6941a2a5e563544cd3e6f0f2087278fe9b6aad41850e31c6a9fd3612eff1367359a66630b049a55322827325c324da4cc2c2566327828975744cc2c65c9c25e7ab51279e841a872736d94eb09)
(k 8 5 13 0x6f25f5d0b3a9a5e2ce9e18cb38ea5d0b12f8596f06337a5e5ced29725f638dcf4137654884ba1cfa1532cd2e872563a1a43fd9448506d509b41a967b071123553218e9909757636d5a48859852b311634f94f5982ce5f498e87f2369f32c1ff1b65cd44b96f265661ec59cac3aab53e30ca99bc4d9667f13256a7e174910620e163fa56634b22253d090d588cce0253c1bd2253e86c30913569224465a967b0b1439ac260e28c57bbd0706f1f63618f2152cf6824753d13ea98ea6a8d58ed24264599f69284bbcb2a8a2a4fa30d4a1aa52d3e3b01a5b2413a44c865627f7314a6d16a1bd3285a5414b41b7b2c1b42953f578d8734a87f2be6f65c1e7a15393c442de972a72765c2c8490b4ec85d2d27619b441d262656a1071d51849cad0ba592b0df0b3983dad43c9bc85a76c34b85787584b2c1bec657d671193a566305))))))
(br 136
(br 155
(k 8 5 12 0x2f42f512b528a3546ad163a2d53d90bec1cd7a991324f5aa264ca20c1956a2ca8cf3448fb4988f4d4b6c6c478fb80c744fa6a4a935a18935686d2544ad2443ad40da5f21cca9951cc4c21e6a09f48596d4c63699112fb39dbc17a732d44c96a28daa891d6920de4d9352355a611333295a4d56a26a2ca8daa8998c9c046a1daa899881bdab319993d27ad50d5256931d06f26dab317d8579468d1fe4aa1cfaa9)
(k 8 5 12 0x1350df272a2849d449d12122898d8830c3a29cc4c9d43e986d5648a2a5e1f4923630c5169e356675f979492a4518d5236a99981f6673d24d872f87c044c9aa27a61046e7b6f4c8876aa266a13d30a652a3560a30c4ca6c35535b48b53fe933b1864d49ed3d471b0b5255fe12b4f16ac3266366aa5c237554683290e8d4a9333a93310643b0c99a25aaa987cc4254a912a8fa48d54c666414c790824caf732ba9885e95e930b17a1967a2f6bac915a4a8632f42f6baa0c2c56865aeb268a8f089254ad8750eac9a287530965460ee0e6894dd257a4c430e7ac954b565efb))
(br 142
(br 128
(k 7 5 10 0x4fd3313b3b2f426a979db5453e6626aa59d8c72957b4b06a8d275a48d54d89d2a2d513aa9d5e761496aa6d7a3254535666fb11e5188d57853193330ea1ecbd6abed1208927a34bd2662f5f6d52953737)
(k 8 5 13 0x7d07d4e89d9db549d97a4edaa2f4d583d546485253ad5a08a51834ccd27513a9db24fa1135513a1469da0d256a54cc34142756a0d29d1aac9aad060e14b334dc5e89d5ad25f7210bd52d3a2f443d2cc7037a746997c3e0e0a34ecac6592e13b2f6194528a9549af5f616a750755aa24146b56592a3a9e6166ab997210de9582a742761e0ea8f1524fd964aa750f07aa8619057fa8a0bd7da0b2b1fe2f51f33b09d45861e7d84b95246c3d0e1525252f0f25e47bed7a5860a9d0a317b334e851a5d057f9a64b0912a308b330c5acec18d2a933acea3ec4d5aab54489292543a744e9d6b509549a3430e6a2d4f228cfb349253ec7d9a526495d67506192e9d282895a96d28df6d5a4821e820ba874cc43b0c49bed3ad515a9989d0a36accc4ed8e4eb0e1e1494ec944a912d57d9d55331))
(br 144
(k 8 5 12 0x12e31e8631cff410a34e90b4dc7dab420e12425fe2667d20ec397d54ea46c6e883b2843a759707032aa53b014de6ac910925f1b4b92f06944d560e92955292196ab071324d6130164892da66e25c9ba6c30e925a8a1a5e8f92c2df6bd1f649e823ec4b863a373d3fd05322367518e31e0e4de373d40592a512f838a795724587070c3488f33ed54778835552f83d059242d411222bb5f2177d349273cad44eeba9aa827d6e8becbc4ba766ed514a598fb1bb5326852b25093a8dd448fb27e7db241bca0bee57092648d8376134195844bac54d923ab766f5d3988917a6493273354518c9216b2931a9c24fe2129b37a764e2f424ea624f1e6f13ac90bd7f849d9432f1eb2dbd3b091fe3fd26848d598a652f05)
(br 132
(k 7 5 9 0x1410efaacd4a087d3bc4f4c2959aa649784bacd53a0847bbcb59664bea6979aaf428cc228c2767a5117a32d3a934bc14979fe0512beaaa5dff0f9a8bd27e42e8e510a321693a3a3c9592baeb1c2f52eff82c943ce822a54120e9ecd5922f6b7a4a6d07d86d29a4cfecb82895ad42cd2b3513f82c957b27)
(br 152
(k 8 5 13 0x10f6387f7f8a19645d8dad430a0e0e6932ea549286544849cff434a90f21e8da5446e0f2554a341fc4a8932567a614ca944955210ea98592515b1b9b8610c2c32244986112675061aba1e4a61aa61e5284966e3fd27a4c2c9b91230ca32268255c4498e1feaf4b047dbe7add4de871b166147418da0252c6ecad270f4ccd44c8976195e4d45786925d46991260c27551aa61e16add4dc21d3b411355a9866909a9359da8d6a8909f7990e4ec9f13e6f998871359da0d86a9127379354b89a9850630cab8b283a58438754b8971fee6a30feaf6e94b14628d06950a64ed073587841cbc57513414d66e998db54a0a4e4d4d52f24ba4c41eaf2549d3305)
(k 6 5 10 0x1bb372744ea7b0f1aa0caefb09771124e8fa2243e93b492ab765614a32cac6ec9e7a27e0f1b09f9d899b2a6629e7b1941a4f65cccb71137a4832a3483b8b565e12e9b41c0d2a987cd64b01)))))))
(br 110
(br 87
(br 148
(k 8 5 13 0x1434ad3725c43cea15a6f1f4754b882a8c8a8fa750726f44b2449e2a50c93c555215a79039c555a754b83f8ea3ecf3150fe1fc7593c252a20af34cc26e5b8aa6628a2bc1546fb28a82c25129f087b54da0f21e667511096ac3c1d5f7154a84bc3c2544a9d5f715569054344bc3c4dc3e9528f0fa317dc5512931664cc50d2a8915da987fa1cc64e2c6790fa0fa6b3c87d9286f4a87d88937cac1bdab2fb79cc51e561aa7da888f24c5aa247d99a5c4cd36254fe2a61ee926b0d73b3ec9e1a0fe4ccd61f4893986d1f5926f28659831dcc8a282651f4a0accd6105229cd12978d88f4d4478d5b4aa30d11e4aaa61e99)
(br 76
(k 7 5 11 0x1312be82c941aa4d4ee824d6a24d50944a4a354894c64f0d093869aa4bcb324e4a3553525f2554c3c226860ea97cdd25a4844cbc354ea4a973b89e73d8084b8d73b1d61cdaa49c354e6535675d35cbc1669743e7b3598859a441f5669706a9de5e730de7f09b9f4659a8a31474370a26831b)
(k 8 5 12 0x10d35666971667b0ad3c886acd2245493c252a9f0913d8a90c98a9532b152435224552b274f8488d24550f5498c43499c04faf324e49c8acc4f249e1305469fca887d4b8d51aaa9878354fa56a5ca990941212e112e56c164a2a470c949591efb8aa4c7989a9945061a8a89324f339a85191549cbc7f3b21a328651270da092b09739c34faf36493526b41127a18738da67373eca2c25c246c4692639cdc2a628d3e49cde42fb25693c260a8912509799a4b49469351f5921f46523c4ab561e0e197b1cd53249ad262a324d50489f5931b12e12e23d26ad0abd666e897dc164212a6acad270929cd8e1014ba45316acbe1275)))
(br 73
(br 84
(k 7 5 10 0x12a6a97c4c90942c994a9312776d12a3ed12a36a9311c246a54848879890944b56570f27617c2fc25ab211124693712f432f82ecf498a36761ab312b23566227456a044493ad59dca5f7150530a709b282bd853a2b456d247922859a753207f23e165320e31a0cad709410823fcfb262531ab851b25)
(br 86
(k 7 5 9 0x75af8894d440a544d4e27530ca4709312cb2b25e530f22a22ac919632e2a4ed2f0590951196751974f09d9a52f21102a29531974b4ac3c9d8952c281b983aa5443cd281c1c5652fb1c213b4bc1482c8407585bfdc349348e1022ced2e309d4858612fa041dc453388f1bce60ea4508a811f640c2d96454379cc1dc8a974f9a65325)
(k 8 5 12 0x282890b69526e4ee9e5965f2b082c251b251312f86aa247fa66521f7311aa17d3212a9897df72987dbc9789a9dc89998d526ecb9592f12b3eb544ae0acb90857df677929cc468812348288121ad594c3c84c85125049a9aa5150205f1de76d586ca484933251c2409ab213ea5c448206529d9293113b210756588f6487513e794a94544ca5f7151098293192925868994d4c926b0f2662670f3b87f9d5320753f8bf0b14b8593317e5f0f4aca44e87528899aec94c201ad3246cadfe43cff4ad3a411320eb2b308929c2612a894a821d65f093e83e925a5cbca78fa53e972b13e7f92597ccd02774b846c962ab3)))
(br 101
(k 8 5 13 0x42cf31e6ad11b859094aacc4dc8aa305187337ab64a08951cae1305051bee62275272762b5f637c86b22832b2a72712b1fe7349d3ab3848f31079f90b87a0c879330571bc8a7392ab418e861cc653f899994de4cd2e4cc7d47aa43d839bfcee0ea1ae4a733f8870c21ad0e399fd2a2567f14f21e5649c21d6a7132c2c21cff414bacc41e1241c4dcca8fa990508a611512da6eff1527fa0a8e52810909ccde1fd1513532a3d52204750ea9159840ca53326693c249b9293fc871d6135324e43d0546c91462a46f9a9278a91b80935166b88a37d9e4958b32983cd2e6f9aaa6628d)
(br 157
(k 8 5 15 0x97a66614ca6c4a49d4c89925f150754b8f270c1d069f0f34f8f34dab44a44a62ad57d80c2c9263292ac344a4c932c543e91224a25e374130889494fb8aa3c456be35515252649130d4952eff1aa5a9364a4fa1ab312622d656a9ca52e263298ac3d0223c8312b948a992b6aca56b0f24a43daa57e8315438d52427524a8392986c9c32498ca5017d8795ac553e3fd450e14089d0be21e9ed598c3c3853187c6c41d743e91b114613292910d94c3c9888b1b6aa5c8da1a4353f274ca8c3085860e613195a0b556bcc193073283898f152c283c356a834f84ce6b0f13e09e21ca43fe4a7dcc4b89ab4940c543fe2a79a66ad0ff8a8979093e13594c3c4c6530d4cad53669)
(br 89
(k 7 5 10 0xfa4ec243eb243e89716997c25c24552524aad0fa27d5a22a9f3cad6528105ce5f09708ff6491525e9727cc9949d425cfa4ac495c32f84a344b897398c225f1b43d3a0a0bfd2e879f410faca048e46a764a24f2f434759c21061a610c281059408c29d5a892a74ff098cd53a94933495ff0f21e3ac1f6536526335979257fc6cea99)
(k 8 5 13 0x24ea390fb994199a6cb182747b4bd4e5e436669f1e643e66ad24a2744e9f4c2224448a3094f88a8f6fb64927454b50a3091092bf15449ec8da1daa13a8daa2d52364c61e5164ae10faf310998898c3e5692bfc3e96a1f4b5198ad9283dbec3dad454cff1ecaa3ea5d1587ca5024acff03ec6d27102977087fc55aa5907d409aa20484b564e4a4fb8aa2435487cbdf6c93a92f5047f95393c2425e664ce4a274c93544ecd417d533dca64f0d0e10e1309ec3565f732e63547f2fa4b41418730fe31b552f1b12995820ca44ecd4f6274819787d4bc3d32a3))))))
(br 90
(br 68
(br 81
(br 136
(k 7 5 12 0x8d9214bd094092f6acf4455024d840d26520f74925e8126daafb07f9a90f439539484aa6a4d61f1b14f9acdc8daba873293521ca1ad33720a4ca55fe282ef26e75cd4aa9d74915b614be195de4d47dd2454e6b373d91443c879ee6a776a93d1de653fc97897bbd071510e82897a987fb2c5b7715593c2503311f64dc778a897e6f1bb792f0b7cc54f8d8991064dcee5f411215466eff4b8af9ec9da6e4f0d)
(br 157
(k 8 5 10 0x236106972568719cd30d23a829f64dd1b9e834d044bd4134b261b2123a4c8206570f4dc8795d4ae3b615691b26a4bc3e7a10657838a1ceb22a043acd29908a75887c550e455614d4eed586ca453e1e11afb2f84c9ab2910617e6f1b11a1fd026ac76ba0c68721e90cdc164634c9941fcb232c9646c909fd0f9e88332d0e8121a07f2fa1c8a20d024d4eed54b9355042364e94c8b591555750da0a1c21c5338838c3d0621e419a4593b85957a062b31)
(k 7 5 11 0x43b249a87d9a64e991921a5154d6525725624e3f3bcb28487f12e8ac3e521fca9c3c4ad363a810f61fe1249c9ac6ca0c252e3be2ad50fb40a1a3ec3b88ebecfe81a48650ee7521a8d20a3bc94d0cfe818aabc1ff051519ab244a62a754389a88acd53a21e9b287157fcc51a0eb0f2564ae7b0509992e1f2910510f1d9888e98e526120a2830515f1db089ec152984c9d02cb)))
(br 87
(k 7 5 10 0x49d1b11b93a6449e529ba6c2f4ca4084cca50d93ccc4c83f3d89912f319492f4dc6549c468993589932a5e362f48d2661a1fd150b24f4b69740acc8291b9391b0b637a052e26c469f4a08812128d3ea5e1af3)
(br 77
(k 8 5 14 0x49c9899c18d3394c3c93c84aa8ff476ba50e6a20e1a8d20e3fd21a190f99933455219e8ef20e79a0e1a8724e3fc7fd746ad2493906829e64161e4348acc46a90677d66777b46810d24cbcff43cf6672de4364e3fc9dc349e6f18e7f4c8d5267371aaef1323be7631c9bd0e6a0879db543f93ba1b1e933108a25de6778c741c34d31118e7f911aa9059e87f90f63cc51acb18e07a5721f1d948eb1de3bea28799c1bc84a5e5e4866ef325213b9799e4e1df2f21e25490a53377f9de674bcce1abd)
(k 8 5 13 0x1945ea044267ef310b2550e06994882bbe833d21610e71a0cc502831022642644ca044cd2e538f2535f87831a341c52b4ba04136124344261e9d20a665e0ca9712ec903fc9e6210e619490f8e8949853a4747790985cf443887a0cc52e8107f0d626f052da5e628d6587f43c87c7420f0f40c2413c973ad224d52912f4112925ccf0f84c357a2368726e12f4d123358dcf44248d4a8771379399d3254caabfc4c9940cf53aaa052f3112a3e877938ef1023cd1a7d4bc3622b3))))
(br 74
(br 148
(k 8 5 14 0x27cc70fe519e4e121a50e369390d7d87f2823fc369628c51cbe1e992866192520d3e13ec331d021c29f0fe51a04f211b4f91b61887d5c8a50c61b1d0e614ccecb1a1a49c1fc70a7d36fba4831d027906f20cca4d8a33ba642cc4f4eb24a7cba27cb34087713e61d5c4dcf7274c9ac4edf625e1e7f98c4449c4b9bc9d859926622773d494a28782821c2a9fd664747d519849dc9c988771f8de57c308cf614253a123610c39e933262558791d92c24fe9740b2c264c626410e2a81598510e45270aa1a0437a1a26df7273fabc85a1e2bc57a04c647553598772bc57a6df625c4ca1e87030a1c6787ace0e13a1dd3643d0ec30f620e8721acc3199c93db42bc6f358973394b75a44438f61ad2252ec30986840a5ca187910b841856652cb375c764abd)
(k 7 5 11 0x18c25cf621f1b31cfe1032757b8444495882b2d1b3130831c540ff1d8aa34474c246e2b11a49e413731194a487f57cf64e061c6cc79a90f10f9ac6c1ff1b9ad467611463d25c2771c21f77110f8dcf6631130a644950d21b3d17a6b10221c929258ea059626b0d4741ec6f61c957a9d4b85ea6b0d1c212b12e0a81658378fe59d24b083fd2d67255ea764f09))
(br 86
(br 148
(k 7 5 10 0x38a962967fa1a4f879a4858de27aa4c4465a1af33da5c3b90f3d8a5d24cb3790f59a4426e6ba990f25d059e89bc554628c71133a5c942ce1e13e75a5d24ee0f30f09a9d47998cde22186c924a28e62ff0b34b9ac51846c8b614b9d5968722a1dd6632c8aacc45566af488f30530eefb6191557c9488893acd5f371119ba9613c07b4b3b96ce3494f8711e69d13e79c9cb78ee798774f9854681)
(k 8 5 12 0x11a7504bcd51a18e8d1468182851c751b26b1543b2c4de3630e1e1871582cec3ee3a4ed43051a75032713a9782c8421e429e95d09f30a06631103ad664e26d3b8e8814ec439217f865acc65a8c30da503059883a902fb4344550331889e49a8818e88d27a815789f04eb2e2a8713a1473b3aa5e423ec63cf49ec348aa1c27a6186a5e22c90973a93b4e89f09bc762a8713a976486118e7512e9b897b888d22a8109f40b0e7621e6943c766231cef09dc9d332988110315519e73722a77879a6ca30799ecc23ac9c1bd03159b9e48eb262257d0f52c1d55e98cdc28c919381a54b40a7cc24bc6c4d9434f92e12f0f3ba75c349))
(br 134
(br 62
(k 8 5 12 0x4e9849da5c4ba760ff3d57cac079a0d25aa24420676971414ba75932129a09ab2d2ec915e8d9e9354ec244b86f40861a5e6a26ca34bdaa07f2050ea325e40a5c52cfe10692d854a9b1464b8c39288719335a49de7610e1dcde9714609787a769a811364b957388aba6c51a1dfea56588126c59a5c529fd5f2926e0f229f3743985462772f13b9798446c9d3646d2710e3094f7dca44ec832ce9e49d3b283333bb252f11)
(br 56
(k 7 5 11 0x1845748a93b351074399d1a25c8aa6daa13b355234190d242353b09032e569714a610779789dcbe0f15a0b241aca55788126e875187f21ea507b43cfe814b8578874ba444ac9d4ba049387b4eaf566204d513e4b8d53f84fb5492a94ef3b097529863786f21e8114661a94cecb418691e41e5253b84b9870f65a9406f619ed2249c19e96c334af53729)
(k 8 5 11 0x19225cd284a8c4e88184d4c4387f4bb0c2229f4889d5e84f92e12f2948d849b92988cc5021ed092bc938974de63114cacc798bd4392221e9d0fecb0879bcc4d23cc349fc61a1c9184814b319b8a565ca4f20919bc9c9890e614ca6c4fa8226452c944b8fe6903c9fd4a25c7f34d86522748114610e4f5286114b294099d960a6cde52811274ba449392f49e6275a6622830911469d9a89d2647db0c791e6264c27b0698a8f226aa0a757a49426c9d327f4d84e99cd513a4ccd40fe9d485324841568267648971327f34cec25d922766a12ec9192a533b2d0659)))
(k 8 5 11 0x1417098e4753a0fea3186971f64be969f9488a93a811e44b84ba053e3cca451894c1d3e2052e699d8e11032923a1d6529d0d619482d0d2e46abcbd598ff4a46191a9d0e1638e194897b1cff0a24d54b299d9dc46abc4e8c7a490f1867f94af53626e4ee363ca94639333fe3b0921e6384bc6c25e37599db84518e10ff3fa95361a434a6c971c225c51c3cea87a48c30af85cdc145969dd2e6a13b30a8c299661de2a9d0e21876127b49248872cc47597613093b0c327b2d3a9740ca4fb25)))))
(br 125
(br 86
(br 148
(k 8 5 14 0x1331027317a1032543c61bbcee10333578811a5112bc4083ba04d288984f250c5797a7316f12267348958889112a615eb0cde9b0ee2052a44819c86953a8cb0eaaf8287509161b2c4a8ef4d9dcaf32897a2592a31360ae8128ea59ee860eaaf24a3bd1222b613aaf4e60ae61057b0994287252ba5ea5325468f07503d8df05b0d4ce61d4868699d9213aa8d4a970956194616c41d1592b0c25e0a63a8cd24cc4498ea312a4b832a5cea735789526e63a249dafe26cef3188a7ca2877b085ec94436c23e946d22429f82945075a5d842a52a1d64a17a951eda44a8a9abe6e26eaf0c22553a71b785b11273af871242a9cdc39b2e9f053795d4f41bcdb7914a52c734fe0b610ea4d21a112671127337b2c43d4a13739a571d8284eea6a5869c59293)
(k 8 5 12 0x12e794ec1cd525c42bd8ea9468532a73712e61869549e6771d27e24eaf18ecbb887511e6d073578af65a048eda4f2040a563b3b04a9ccdeaf15ecb44c145789dc3e622162630b9baa64a3244a89554cc63ae10933a832d4dc223c5491f435e849b2d9225ca88eac938485a1abd97852ccd378e92711e4b91225d273f13aa9d0c54ce611547b26ca2a6735e844a8c37a5d9625c11c7132cde8924e8ab2527378284493a24d2f0523b159dc8443d539b8a92cb5112622486759084fb0c4aa4c498794b9d439839a54de899784ecca2a52a2249baa44dd46c93acbc0a31dd1e49b24eb219e826f459dcbe1a4150f02352624ea6894aa0a4de2b3b0c765a6e20a89b48c72a73726f15549d66311))
(br 87
(br 74
(k 8 5 12 0x9787f4d9943faa43a835ca54a2aa8940a5c4a61a13f298488ed244d8f3298aa8c9ea9242479409094a61a1e55216c438aa4c92893a829911280af61a49c49d254cd0492af4a48934de4ae18580895ec36661d454a24a8cdea72f888a9c249393221a4e0a0f2a326f330ea44889548751e47715289a4d4e3a4ac25d37410e212e9ba08a932899132773cdb427c6fb197349c140fa8127e124dcf20fe54c24ca0f32f0cb98a927537d4e5273)
(k 8 5 11 0x930e6455270d2660eb333987549c0412f250734c902659987349a6c4991126e4de671d1948e91d9dc56028903aa5d960164af37478fb1508f8a9fd4622b0121a22b619492519292ca48ac04827d49a94478a30a2733e823b0947c0423a97d2537809f4ea1548ec2439a6c8485ea2b0d4d9c41cd37808c986909409f5261319b8e6e12121471d639d44b877398934364f4523a3a9015ec544264e49c37a128198c15128d))
(br 81
(br 136
(k 7 5 10 0x25c3e9d4a91291374ba04ca4749dcbd921642d13f290a9949d50627f3182a242a464952650ca9b808a9434fa18f3b13b4dcdc8a93b41c74a090941cbd128d2521d4186c7a4c746aca6764766626c6513621a991d4cb6d112194892c90f065ae9d6125b9789e93d3a85f1152fa7d12c709777a6e6e95)
(br 101
(k 7 5 11 0xc9a49d42268a92a044793a2a4c3808999476197128e8f3be830d3886509d32b0c2770f9ed04faa507d928c752825e1f3b21e3ac25869508a98f294252a282812348acf5130526e11b310894088954ccc52513378787f23c1fe66a914a4adb498d069f1d)
(br 157
(k 8 5 15 0x87a040fb0f40c54449330d0fe1fd329b10f2668243e3a8ab1c4a8ca6382c994c74c9924750f45430d2f0d2022034f94d842ba6cfe31c26ee213e97ca64a43d159890d809e463887cc50132a6480b24c2a523a225011947d87843592599384dca463b262a9d09b939018e9290cb3126240d84978784dc3531262654062ad50f213a54d84e22024ec546aaa4b21298ac3c8a9fc86a2a839652a10d6aa641fe521dc8a9fdaa23446c551e793e8951018eb544690d5247d11a9512e8ac05aa35262468594ac15129308e87f8aa3425e1e234ae9962ad51294ba424de2b3d4488acdc9f953292348aa745d6528a9f64a09f4b8fa1f4caa522ad524e0c28f4dcbe1a2df0d086952a52d24bb561e1fc2bc3d37291aa14b6147864a42a5276da8ac760269)
(k 7 5 9 0x109106224e6990c728699a08c729a813cca4a28c74494d3cc7438499a0855475150ea5964a7427d4f8e864c351d9390d24e28c265ed511a53452ca61a456022532b5544c89994a4b410d5529e47090184a34fa4244ea64404eac911a86b541d62a455aa0999f61ad5b0ca48089d26f013e909192d54487f0ea6a9648d4ac769293))))
(br 82
(br 73
(k 7 5 10 0x19d972922a6593242d52468659dcf33120e2a51a5047d4e89b22a658f34b2661de9625d862a4794d9c4368c24ba827d94c948a84b8f2999881f532979084f9e43c9f44f936086cb0ee659f592611961dcfa9794c344ea1a1de421f43d9e4b48928fb4b3ca5c2187b0f73da58574f5962cb4b3b8794dc3e5223c7f079218d54b94f25e66771521c4a9998a990a6e3b01)
(k 8 5 13 0x15c09747ccd366305b4b93140492a429924a184e2339214cca536c30b221a8aca49d4d907099409d44ca752e830819491e047986651c6530d2662742765f2961c940d633cbd8625c47984c7014d87f20e434868ee15325839c6c20d6972ca7c404ae6a90786a6d0669101202759491e27430ccf290c394c34908309dc8f94c0440933869292867b80a5d36bd12987887994d61f41c66228a654ee530f618086a9949254c502751de9d41885984809290a994d2e7a1372bc8450cb61d6972932a0d1ecb))
(k 7 5 12 0x4d826e0f2961a764a23c4d92961a760211f010fe20c7363a24399364f8425069f1f823617319eb544f6164784198e994da56221944a4ea9d24a810e68d1020ca31ced1a8f6586f0de63a3c399154d8474e60654dcccd72523b1547c057a4744daf45e91a08f8ecde2a1c4eb0111d39819e3a8d8a88d6aa243f819e1e9b3791e1e46f0753783f3fb0daa0de47465ca64a7911d445968d39a5526a9)))))
(br 100
(br 86
(k 7 5 10 0x2bc44bcc4443a9bd2e224779d55e73087129959fe754bacc658a99ee1a43425c611de530f95a4c9ba1606194a9490d563a12e14a9785ca61e4bd372a70f77893cdc52c8421ce244843994fa12e930963e91e43d3732d266152ca61b33126ad824e1e37ca59619721aa8931263bca443887ca6af3518e43e5315a490f445de4ec52c8438871438933e8cb52ca61ac3)
(br 128
(k 8 5 11 0x1527d50ca1d7c354bd848a51574eb0e771d1522f45eaa687290b328d521474f9b828d32d509712ea93eb0e760cb3ed3ca912624ca93eb0cb3a5c3c20d96196a525d5250cf35785bc52d3e3b3b04ba959729618d50faa552c15e79d9623374cc6c1cd262bc39a8d125143b97a73598579cd4b0734b91151a2451a0c548f311b799cd5e7da788d153570e68791aaf1523988d59af6122770d45421b4f49d2c455264ee0e444caa90773aacc52c5f4983ba6566445527d61cbc479114751221b35ab90d514798afa2c6cca32ca58cb32a3c9ba8d3a4a494c348ed2c94c3c8e89757d557a274194c2890e643d1e23d1aaf6a89325c4b8978798497a6e2973b296cb30a3ca58ee30c468d6af329f54b33)
(k 8 5 12 0x21e498934160e9922a4d622b32822233577abc024e412fd14ca990cb3e87d455260fa658889384a35662444893244dbc8a8e245512931124550949a34a6a520e6654cb5457e4e1552651459a5c4ee6f2b1e63b8f32fa771144849a5d27093a08499ac9bc9d324d111499379389bc9c939fc318733b9ad33296a9f55e1328326e4ca242665e4ec99798309c457a266a05b4ee8a611e64ca262224e128d26626a514a596293354561e50441c9d159da75464ac4ca3c61a0c95887126994789eced1b26506590cb958cb619c44e8c2838cb18c9d93b30a4e567d13a20cb2049a5e82836184bd7c99bcc30d279da74fb2111e2bd3232d8624c25e1e47b2c127279d89325d96c3388973bcb6a6e14b3097d3b61a4c25d0625d2624c8f1de879de6625d86cb0939382fa4d2eaf3eca54b0d)))
(br 135
(br 84
(br 65
(k 7 5 11 0x25f090c39da3a18652ca5964a5de951414244bb0ef64d94f0ae9b083b0e7761498a514183a359620446a4c356530944cc42366a4244ab0c658570969eb2c53cae9361a965223446b0e23011659b84ad251db089b212529c61612a75236afcd49bc2c55e362826114a51a5ca59725)
(k 8 5 12 0x26418695d8652ad2220cb5190e2552619536a594c04378ea24c499d5864c95513643b0d5a06594a6ca089b32d861aa554b31252a4899598810634da959621c8f5e830ce2a50a59488fab8a5186e11aa55272511e3a8a5112bd4d91b24a812656607f32c04ad1aa409331108f3092540b2d4610e1373b3f86f65cc4096756589512a3e996360bd4d9953b010204ce9d9483e99c8ea6b1b0fa1bd2b293a97b25619011aa892aa28c37a764aad49a5c888e11358489383a5692257099e8751262370726b0c2766624caf84a24aa8a321d86ad9888f4549e8999866f88c6e022b47f95a80b2c1bd373187f59abc2b5fea58951c2adbda4e4a8d))
(br 75
(br 86
(k 6 5 9 0x475111272912965843ca5665250b3845143790f4f95882ace972949c9470a521667526294a94930ff49a34c22f465a4cdf33)
(br 82
(k 7 5 10 0x24c809f41967198b0c2bc7d9289b49492ccd3580d649d8fa2664ce4b2f80a648d926136871961aa711973186d066620d32102cb17a7fa6c8092611499a770d659c41ec3f3a9015ea55860205873d6589357c94504a0924439e6c20934115e499e4e30d2a653c953cc04fb29)
(k 8 5 13 0x11e8909b9a9270d20a32e4a4261a450fa448692253622444a4e1281132132778083b8a0ca6770d3e85061a809f4868839aa644243ecf5031144b544d8fa476121f67624b2907e4260a6181fd063a8108982a359654c3c9f477c24408fe80b0e229513357e52283094145063a4dd4f8593342c41b0ebf2940853e36870c3426aa818881f65341264476124cca5a675f948894ac1dc963ed0502cb0fa19c7f2564a45d2be7f83d24a282a4d3a0892766a9929a83c242fa0e9320a1f512cb26a4149598a0311468274a0a04a3092a64ac40d4e130723a18ca4a048e9fe511026784c9440ada1e5221fc408fe650ce8984c34929258d89b1d9091fc469dd3b015eacc26ccb04688d4cc046a884b54de953a98e662a72f0b7450329d51a7d11a1ae369959899020c35aa7d11a40a2526af)))
(br 138
(k 7 5 10 0x21b6327a24cb34ee1a7d29652e922944094b4b26e0df459589310249ace967994c949887902fa54f32926209598a4a9b94a944d596a489594ab696137010c756cc44a95b291021e51a2628d56d2676c3)
(k 8 5 14 0x4ed360ce6b0574acc5267904c4f33b11a9361ab4264ee17ccb4a8ad17b450be953c88324c8da1d1ab310d3b88690d529e44d6228d43846cf44994a355070da085f0efa4929808874ee627961841a240ca674ac449312a4d5de3544da54f2774ca8c3499632d861314c8571de52952027d07715e520fa25536505972986865b1e4a0ee4dca6026149830d363ba4c92892a6d8759468c31aa0ce954c85b3ea4c21a4dca4c36593d061c221a6c1e4ce0409e652613789ea93292f50ec309a9972992841502448c37099d1a9356875264498993b9843391d14483d04c21fd96951023f92965894b2d5a4344c93d7a79106498ee274869254d602bd2792510e953fa35674b))))
(br 146
(k 8 5 12 0x7f86d0db313c8af28eff84a3425e521d44192f2961a94518c328e52294378b34bca425d6709499295ea7463849e82af13b4995f314c90b27c20e3aa323a41849abcde7310b26485b0c61a0d4a32d674b13e23acb518de1bc3caf41be373b61a5e5212b949de7f92751b2c4a4144fec34baf450d2e2869785a4eaf84a549a9fe52cde4ed2e0939da742752697908970af52d57658979dcc4f22c73718650cc22f54313a50d2ac32569337d2c27f3b5184fd2c9d97b3f4982f6969337a5e52ad)
(k 8 5 13 0x4dc39a04889112cc9babe9e9904bb54cb938972356649d5f0913249c41a22995191b4dc4466e9924f0957cf40e6e14486f3bd8615f1b126354df2944532102cb24f2b8492b127434ec0b33d8734689b1662c673bca26832788a6412eaf8586aa244490675252b314628d06cb075063a1dbd2e1d54337abe4f090a7a867f93a2226425e7625d97295292712f3b51b0e62950ff49e6213583c847fa7693cc4de27e77c847fa229dcc4f20e232c754acc46589f7786d14f4db2c658ff32d2675989be52ad)))))))))
(br 128
(br 82
(br 125
(br 121
(k 7 5 11 0x1dcb717c50a7c2f832c553f3f1159d88ecb53a23ad50be7d49a8c45926af0f64747b4a91627d3a27e8b35b1c9b91521a5f8a9a9b2d4fcccd609f35cfc4fcdd8e1dc2ae9bc7497c66921e61a936a85fc746aa644fa6e09f9dcb61b294ea5c4b4a11aa4569a9f9f850d4c64a3a9d2928e84fd262ad50a9d1d2e51cc98ac36662a422d8e8ec862e7f)
(k 8 5 13 0x8b6492e2a49735450a7e333304aa6e662669b3f89b9e54620c519968f26d524b865a8c61d7c19d8617ac90f67f4d95e970f0a39494b13a27652354d218d7b334b851cfc26e526acce332f0f208f61ca494a75961874b1473715c33a3c29ec32a6529d142929fe1e0fea357c5ca688b28d924544fc0cd608b3b90341945328106594fc545f8fe2fe2b17b8b244ca068b82fcb2c98ad341644fb24ee40d7f1d4e93145c4ccd63f87f1f87f53c4194f3ba7e760fea38bc749783fcec499b44996667196a85191549abc2da8ac74455263fc5d474b0af4593e22aaf4983ac643aa2b1d51ccc5253a1c49f35a2a8c8512ae46666d58ea2e264a6a75152924edab1d27717a5c0d1ee7))
(br 115
(br 139
(k 7 5 11 0x20c3d906a30834cd46ef19287919998712770f10f5190f45ccec222ca3065a2b2c298c34595e5777a3c5f86520c41846d3e0619d168f61822ccaef13565a770f0ee4187141c649951e570e9478e93b874bbc611f41646165a3ccb3351a744cd7e01e62aef3e92ad511aa1a3d4608da5a3d867f26e1fd8620f1504699c7fa5d851e93)
(br 129
(k 8 5 11 0x9fa3d948cd343ea4b350875f9332caacc953e6b0ca4f84f9ae164950b24e9653c618974b69f2110b74c966a4cc1d33592afc5664a9f1319a932ac9590fb3590a334f9ba3c0b2a3478a3d3cfa17f214c81966a2c9214769e8f6193d53c6189aa2c5fb245b6772da7c84ac84bd661617e3eb266b25a987d4cd1513519210eb29f35c966e9d05086b9d835abcfa274418ca23d5e6b45c849d86b5785a6766b21d171da78874ec4fa761f42ba869f2107d2fd931d0fa23cb249c6666d5)
(k 8 5 12 0xfa9081fe76c992a8c9793b8ca4aeb0548fb3530e4228c9da2cc38e8c3097a5a3428e9607d49d2ea6c9051d2eb29992a74498834bb545789345843a36663ac579334308b153a3a3d5223c651426a8d5a7cf52f339093312623c7f29a7c13f334ea5e4b0b0a3a594b0d222cd627b2d3fced864d4a9a333ba780ab3522c2aa4ca625cd74f232858649d4a94566a22b352b73ba2b2e6614632446d24ee1844d5968f1f67b331461ec3266a8f618c907f9da66c34b84b9f447a4c53e6a4ca0d532d14b2394b85a6b254e8c90da97c65ab0f)))
(br 135
(br 116
(k 8 5 12 0xf2498934b893126973eca44553d21a9b9788f0f29b126a1948a683b91b0d09db9d162a4567b2f09b8188f4b88195d43293eccc2a737b284acdc4aa5c81d2eb21526b26c5ea7a106bd4da2e5e1fc9d13da9c0c9f89513a8b4ba6c12b5928d2e532526622c7b7783da8e36054c6ca6a32b8571471b47885ca494a8c4691b54cccfe27a2f65e8312f8a845c2e06c90a3106779d8a9658a6956068d4e85493b2f2521364aa3463692c927b378a9552717)
(k 8 5 12 0x6326715133969332672d34d2414699a5e5a99266285864cd2e32d5992b24147373281a676c34789b23c51a344c952834e8234a111b5932697353f86313a2744ea2c116c932a328f6589e91a9d4db0c57a32d599c5c22c15257a59fc0ae7f4dd4d0604a90cf66527445cee579fd4612ea30a12a49716e29cecca25c15ca67f5ea6c57942d599821cec3f8bd32cca142652f5373308365917106574daa432cce22d1e14d65a2cae22c3da3c834e879122bd3fd2d8729))
(br 140
(k 7 5 10 0xa91533f14254c1c5f899afcba4fd334fc0c1073b8384da3e671d11b99889aa4d631ca949cbc27e8b4189fa66654b88b1fc3fa8e9612f3397865d2c45a5f3329611e667f8bbbc4fa2e2f52fa39292529f99827e3681d3c5ecccd62a44bccd173f84f8832fe9f030a4d3e3652e2e242a1999fc8189bc0e9e5b4a787950a2b0399a4daa1f454cff1b1272f0fa4bd420f7293fc5d8ef3)
(br 95
(k 8 5 12 0x103a5c544a65b1b21a4b63616e6b46d0d94bac5487511a4350e6b81896ccc4dcd703308a5c6c8d9599b8b8c3423ef623d2611b7b31cde6a2633794c0dd32513790a0e2672d8990d24b0746e520cb2d2bc3d8a5d3cfea1858419765e12ea5cbc40e1b2106954c4c12e659694b1fc969a5060ff4b3dc6de69915e21d8e20d3a2bcb2a3a1c62a3db1d2611b15064c552650d2cfe0c67f15e81a4c2934b99854ccd5e26f1b2374f8194dd317)
(br 100
(br 155
(k 7 5 11 0x7d18e57c5c4f9d627e9725081a2c81a4d5e45c28e36eb47903418c728c8d98e3bd3f4b0a3418af3eaa4469424fc0ca74f2262a63626653778a32bc49a2a537485324d062169326689952af3e93315f17045d26c7a594d433d11e23ca7c0d4628c53e068b3bd3e2068b0f68f0b222e06779d55e6509347a0645c8bcbde645dde9b)
(k 8 5 13 0x3ac8b88f5792913f21759213cd8ea918641e4a9720e8b9e71510645c4fd3c3569f3b9081accb353ae5213b4f92c0c22d968a83fb0c54abc9f09344dd68f2d8929f49d2268f3bc6aa2af34bccc4e92553d8e54caf106537782bc8315e538dd3c8d89b40c4bd369786ccde72d09f8d87513a932f52e4fc9ad3e068392129e28c7790a640ce51cff0b4dccc63a5227c4fc2e8f257583fc6c498a38dd3c3fccde624a495971b778a1206a324231e5e9311b4581963961a2c53d86a3478834bc28e368f4e84799d2630ca3136276c386c54fee9077186cb18675458c33fbbe2f4b))
(k 7 5 10 0x4b9ec4b8bd3d8f318f4b0e99ac0ca74f18e27c97748e92669a1d70b18f1794cf424b034f849606e909f79b1e7a11eeb4da4c46de642c61c6c8d8f38ed2431cef8da1729a582658f472362649363bce064dc5b6530d46c475364c89793e6594a744a53a14f2f6672f1161f435916653ce67298dbbd2f2d)))))))
(br 106
(br 115
(br 81
(br 139
(k 8 5 12 0x43c075a299dde4be1f4b0af576761ec4d69e870a11427d0f28943bbe976f122254913184d2a8592cc95055a7a3c47929879dd3a2e64ec20e3a61107839f93c46895948a79566b0f05343935468318da872128daea3d125712a32519478872e8b311a4cabc8f2c20d68aef398c94e89922a2647e18515adc3cef0aa1b6b677a1c22a12cca6343903454849b51a8f44ccc4cce6254878739f91cf60eec923414c8d64a262a7f)
(k 8 5 12 0x8a83ca253e24e5f1d22a25c84c665f3f16d6e88f9795527d6d8e86d03edb5327325e3204fcfe768913a3e827e7749449662b3308f7d91d23a8f24299b7822d3e1f50f1d1164c8ae4ec869e1f64651a8f11e1f4e649abc44844b247223c265227d9087d10e9f10e485ba8f8cd3e6645453d22328934cc9dd3cfa1f49f4cc841ed21a7c666e13744c54226b2224931b4fb19027d3cfa13e8945c767f0302552e24c4487d1323cd149a6d13a95a5ca69e4d42e29ad3ca34b8489522c9492a7d07d11e6d12e184ae9594d3c4c86d4393b12a9dca6062cc954b89da1c22eb3358aa26670f))
(k 8 5 14 0x10749d2c14c8c9578ebece61a5313084788f7d9ccff33049cfcab91f3339846a7517031267d8909cc90a441d48b99c76069f26e39839cccfe54c3fccc4751222d377d89ba24235427399c0d3e1131503fdce667323a224449ce67034eadc4c57a22517a58890f6226534b4553a3243d8bd3b8aa325134b4c94b21299a74b64844bc2f65f1da5a164d48ca261f0909e93511abd44cbe1f334bacc8a88d17a95264e626697878a12128f2cc18e9e9713d4c93d4a966738583e92e07d9094d173b08b9d8a7a427d8ccdc3e92e4449f4584c91a5339ccc4a93750cdf2904b9bd424a81ccfa6f4ccf60621e990993991587ccc5269e4a6224a52a4a43ec85330335847933859ccfe4cc99cf42427d9ea5c1f66a8ac3c8c94f252bf4892a2427b4cc0d26af))
(br 121
(br 87
(k 7 5 12 0x22e8d1139887b90a649e859473a3a5e999089ea644bcbc9ea2a2864333afb2494929a3839cc51b4c947a789107d39cbc254e7298b89ec851722e90d5666dd1094687b25d322128d236b1a4299a389917a8d28e27d2f4399c644f8693251946814269a7c5c9a9324a91989d7c4a86f46afce67f2124c91a44c1f643551338aa35922353d4841f62b2f0f24cc4dba1f4a3c0c970fa97a363293)
(k 8 5 14 0x17a2f417a24e971997c252eb30fe4a4dd8d84f27c8da9675978a79bb1b07f4bd16475157d9a676464a3c541fe9e9fcec4f89f8ecdc2d90d4b8fa485228acbd262368a899c55bb3f2420aa41d3e329f81a8c9da664bc28e7f3d931aaa641667a3eb241dc99a24be1ecfe59b744c8b2964d2166753e8349d5224cc9d9093398cde364bd314d45f9ce2620cbd14640cf65e9352de7b2f70269146484ca7d10307394bed46137035fa44488de4d8a5bed462f4c27f8b87b0f655e666f12e4cd122fc6125ceb3703fa8c97afe9631eae99bee3a2f41cc2f52efb9788927a592f6676d09b9ee925ec744b87b909f632a1))
(k 8 5 15 0x448b33313d4c4ea1d486a252f2f133498aeadb338883bd3c9dd14498a13dd2c9d87b4aa5e1f29098dc4988c1cf652954561e42450851d752b2914944c5666b70224864f23c30ccd465784843d8751ed294390c7f50d2c5e87d51543338c8514e6af6485be228915e519162f41bd4550ca66617a6f0bd99cbd331913307b2ba25424dc5957b2636464b70f245e5e0fe7b0ff4f25e9992f2cc65424be22a37d826a8d4eadc0fe99a2542b311a262654aa6a4c432a5499cd542a308c9fc3fa343f87b4cd12a1599290fe1fe533551d2c2253a445471513526b11519117d8a12bc46566bd1422f62b3599a5e1eef)))
(br 94
(br 75
(br 50
(k 8 5 11 0x2526f0de7f07fb2a525a483ca4b4cee4a21ea7ca4ef9a8b2c852507f26e4b29b69a45a51243c43b0e533113aa7a524cca7b9d079290b50c0f363cb4d2949d6ca13af342c9fc4c61a16e7266266c373c3e6b0910b10f77a169b1cec39887dc848590661ca431eca85a53252267990b7382eca61f35849292132109bb6861c6eca276622d32f90d548da1e97c941bcfe1fd864242658f1379cd4d2a92124a873a64953595522c8d0d699129b284b459324d51b0925246c7dc86aa21e8b9a9a439903359bd12af)
(k 8 5 12 0x45430dd28c9d441cd28f2523262a9b29e1f655488913a936af1862462a42e4a24479a1e3f9368d8687530c3a87f1a8e726c9a8d0aa993992524ae908d83b9c3f8c3425061fd3624b2f11ae73bc3d3ab318630eaa034b0d3ae7838e71cf0f3b8699290921e30e5ec723663d3c30c7a7986f266c347c64849550ff252068f73c1ceaa11f641dce25efb20e122a19ab9c3a96639d07508e65221f2925a6190f41cc3312264d861d3e0f1d74873167072521d55efb10b92a6a4d4772e89791a9b868afa7c3c0fec74a43aabcee43c3f98e4e9453651d3539e0f2d84a542324d52f77859a75cf3323a4dc46a3d5efb8a8e7212b31098d837bece68d4a92f18f3111e46abc8cc248c8b312659c1e1e31ca126eaf7d9553cc8e9e64d6523ce367323e666f1331354cd1ee757a2cea89))
(br 80
(br 63
(k 7 5 11 0x10f3bc44e6a2ce2e39c26d92531bc4b56e4daa66644c8490b92baca79cf3312554c3ea69d1ce8b94f09b32c1dd616ee713639c9539c5e6626c92acc9993626e9632984a987ca494a3a49616474f38b8694a51d27f1342e5a8cb1c50e528b91921f1723265aa8b31cd0f4a843b1cb711939ace4b1b)
(k 8 5 14 0x2dcb330c59987332122171b9294b94ba44986f4e8b719644a3cd22dde6135a79128f24a9d0fb3d89d29e4ea3d86e727c0c494774e89ba1c4aa4a7b5b84a64a44512654dbac4989d61821925848219a6629b1179a93584b0c113a9cd4d2057989bd36893283db9d2a8b13639e063ec8186f14f81b9e6b2112a649f71d21630e07251354744dc5cde22496ba51e23a979bdd76f4e92f3ed570ca4d9f73f0b797bac2324668ee747873adc92a6e7f0394842d13175552510eeb2cc42c8915488a173132a6e6e4b479c6490967370798deb74488f25e23e666f30ceb55166951865ba325c529186531dd3b258d9cc45883a2cde1a489c74eb438a3a3cea05788cc479cd4318e675448af8f3a59dc2986d61a3c4760e26f1d8b94b055a5c5c2334b2abce5e6f05597c3d26c7))
(br 87
(k 8 5 12 0x4548aa24c72660e6953a895152f3449941bcfe4783d91e654c87d903aa9d41335932cd43ed371544b240a990bed12194990ca08e6f1951295398911229aa2439a56520554c9cc7d92a4c89532c0c12b33399fc212654a9d44ce2a64873133032aafb32a251ee7166424958d91e21265254478658ca1f1b0c98ac34fe08fa79d7371d24c4e30d4988e8e78accc73cd43a8ef23a4dbee2a40c7b328455de39eab1723277a648ea624cddefb39cdc255f681917262fb8ac344263287c6d128d)
(br 84
(k 8 5 11 0x196ef4782174b3f88b9fddec94d865a3c235299888c9b48d849071fcd2831ac94739111c6628c89b475924648f111478fb21e23df7315ba251b151922751612d2cc24779a443d6e2970f61861a4d8f4f21e948c34e98f07213194188ca361bce62327346adcc7449d405b87a3731265064a4fb2363f93587a0c34854cfee741b0d161179288bcd5ce6925221ee79ac2443dce39eda3bc398fee7112fb98adcc74787f0693f9d30f08b24b093784790337a2cd621221687d4e4a693fb2411e359a487a2331aabed3665)
(k 7 5 11 0x103206890ca1168f3988f49606e711e8788981bec329ce274419166530809573a2cde10f9899d0689818449942166592b9ce6990ca40d1a19499a351508ba3606e98784550699c3d037da6c648468894c9cc1bd254ea16e7758c98d8951121129574c349a90726e4a0de8311a225cf351ce46d2cc22668d8aa761eb3)))))
(br 70
(br 154
(br 135
(k 7 5 9 0x8bcec2554654a2b3326253e67451520fe6551d4c2a5061954224ab71062aa8cae09ec3186194c24bc24e221d17425129d0835b8b32d92e28ea61172e9667fa588f2445089fa8cca61212488e732e4a9713a2be1aac8a323d4508a3b8b31dd3b5944c5666ef)
(br 155
(k 8 5 11 0x4bc2be171d192978a5c2e3a17f1322679c76ba8b1e617e0f68957bae26990e77583aeae75579310a93a57e8717e991930d81c942b9260ef50a3c11ee95088f7395c53d1e93089122e950850994897388f49cfd46136ac8be0aa566b649b9d1ea30b627f73225d2b70a4d8de63a51e5490b5bafe063244547332bbc478c92a8bf1461a51f0374a4c3e9ce1ce8a1473b8a9139f959146550a334ab2e981a255f17)
(br 134
(k 7 5 10 0x11315e11374cce2a44c99bce5e11139adc3a66607fb1ba4b1a262aaf8bb741e72f4b9032067111e2a9a48a9fc5553b998c0d55454562e895784969f032663a6971751b2479a2a75a0625c89a2e77598e906a6922a7f21244d328ba255ebf)
(k 8 5 13 0x11d1ce133a7b9e3b0b0a5d5dce8ac1c65a5a3252d5792d75c4c9995b0cbadccc326c2ad89928abebe1134909573a8e9717152a597e297537389fa8c51b9c648935495384bae3a8a933143ab8c999c9455e6675cb424d1d54d2e162163a5cf251531d1ce39e2a2b244952e78ed860640c9692d579876115e419091ec40c9f4c9d57eeb898c9206bf10357d7cef0693bd5e127031df33115c08c38edf546e709d9deaf20ea5a8dcf458ba3c819de52d7e52d032b285b25097384ce06bf0a99d8878595911ec313b44d860627f3b42cac99244c0c9e113033db9c849095fbce3a17e648b728c51dcdcf03206c38a85fcb41933381bae2632c648b73797f033bc61861aa5162fe0612223ce30711e848831fc8f649940c4ca8951b9e2e9d))))
(br 142
(br 74
(k 7 5 9 0x7f798f60a3a7c1dd32d10e9b87b1173f9bde6bf07b5f90b22b0721261c5dce3ecad8d72d21de629ef33a484a22969091066f79afe3622e2bdf6891e69b23644d163ce2ebf9b9cc5f8e917ea9378a30fb579dc748e973c1c49afe128f)
(br 138
(k 7 5 9 0xb34dc4588999a7c9b91eaf17ef31d23ed374d8739cd6632464c6c4ec44ccdce8f08ba4dd3375791b0b34ea373b0935f857c5dcf37a49147383ac5c4e8af9b9e6fb4491726e79bec08fb8d15cf070a5c5e6e0eb7199afc9a20e2266e4cc8947b9cfaa9)
(k 8 5 13 0x126fb27684cfc4ed474b14247ccc18666eb11225f097d9378cbcc9b85fc6de64cc1bd0e8f1610e6579bd1337ae8798f381a7c4bacc5fa6eaf0794f87957d748a28c519044254628c8da6eafaea2474a84da2fcb0a228922ee9050ba65a15e8bbcce95fc6c9d54852e9f0b25e9fc5cabbeca78a99686b1d24bd53175fc6c5c5ce525f6968fb17f1b9790b0e75195f173ee6e8fb287d0a1ae8e475a3c1cd3e12e7d578451cc24598732bd1e790fba4899d75d6890fa10739acc1f71139a24f2a9a29d499a6e0fea109ea3276af47850d1ee713f41d27834edd626c45ce6b322e45c7f64abc8a42435c64a5b9ca115d7391722f4b11b8b9cd7ee93688c97e753a55325)))
(br 136
(br 138
(k 6 5 8 0x4bc1935f7d8b722e6f73ccc3ec9b5189b3ba3c5f9336ec6c4cd3e24c895793326277a6c57a2e53666892289b1cec4a252a1f73126243cfb779bd5337)
(br 162
(k 7 5 13 0xa1044994daa31423bd5e224649126d519cc2446199d748b92fab8571463f99676a916e12e3f99552858bf5be2e0fe8583f9966673578a9878b71ac969fc21cba2cd2f0f77899266b3133a7d745fa32a91ce96c2dd66f10f2b859c3cd675a6c7d91b9689f25c8ba8c28e2f1b9b84b95289117ae844a8d92233172331b16e3ecdd526511b8c87d519374ba4666f3)
(k 8 5 11 0x7dcbc8c8ef379ba2a65b1b09948851859914e691a481f66f9e8fb12eabd3e5a7d54cdc0fa4b5e757548a79131ddf731142ab9bd1e1526b1227f2ba54bac2652f39b7426e7d5489998bce361173985781adc4de063fabc1ae6e2b87f3491b0c73726f6998aa41ccd69b29e5f8ad8bf34aa66ef332d549b90f8d8892a88716996cdc265df1b29a57a6c2a46ba7824cb5cceaf4d9bbce62264549f49f8e62fe37592066186ec0df61ccb7d3c7996fa784cdbd36fb9b8458733fa64c38dcc6aa95)))
(br 100
(br 138
(k 6 5 10 0x10f14692a74466073715908ae792821e9ba689b126af34c3451a6e23c518bf549968ae799c5c2be1a22ea973cbc518af15e9b348a30ee3287744abe8a21aaf2774545e5ef3)
(br 146
(k 6 5 10 0x46ee22bcca2bceb0b055278af28cca14665acc5c3ed5f2bf3727e161369dd662e1373745c8bc6d664514352d470ff3b8b8994dc9d9332f75aa4b88b8936933e89b2bddf0d)
(k 8 5 13 0x212a3978a343c28de7039bc64519422cc50bce7a30c232a99ec244650657d1e5e30c549f65b1b1521d254cce2e1d22fcaf798af9786915f2f279b43ea5ea98d8f30de525e71b969331493dcbc425464255e8f8c844c57d64a6a76a999c5c1b5422241fe1a695787f0daa10aeaf2789babc5095f2f54c6c153174786b236a997c64cb5508b9ce32284899986d051bcd2625c1f65f39a255f0d97884d544bc9e4be133d22e1deaf596360af39bce328919625ce65755e4b47992e3792d534e6af185527d3a8147178ca8442ce61bd19232a93aabc458f322ee7518cb2bc2762ee7398f30a19dc642fd3d1425fdf54d739199dc5d53330a30f389a2e7314235c24da2be1a15e30ccf711ce1cd5f0954cbccb45)))
(k 7 5 11 0x12d22e2a43e8ca918ccdc8c87f77c6c8c9492a65e4dc918b9190579ccda274af54a1b2f0e6548e799c5ccb5515e2a484c4c2a55f0b75887c6499a331773d144487f22ee75491726286a36891ae060eeeb0af6ec4c57a370b45ce695)))))
(br 74
(br 76
(k 8 5 12 0x63a4c75a36b307b63846d0f989d4caa30a349863cd4aea0e2aca5427383acce44488b9d16b70771ce9f3aa8cca15449a13294d44a66e8990b4de36216eb43c3fc6edeb70bf868ceb3ab98457879889ce2fc5fabc7d8dd859ce8f22249b1eae0bee7212af0eb42d5e6b32aa446e161ee2e46c550f67d26e7d9ce26f13ba91b23749aacc62215f1326e3bafc8bbce6a27c2173798afc4f89f5fbcc5489f5189f2246b23cdee794c0c848ef20f4bab8653d82175b5ce62659b91328ca11dc4443fc6d4657bcdba25e32c4441a8caf7d825e8b9be8a2bc4985f3d12d988d6652266f1115730a5a27e2269f092162bd17456e8ef1665d379171670ba5ca5ce73)
(br 58
(br 136
(k 8 5 11 0x459ec6ecf4a288accc2ddf6a198a3abf16e25c5f9cd660dd32922fb4f845942911f6194820cafb0af37b9ce61f69f4bd14732905b92948bed3e574398f6a32dc16e3cd22fb4f9969e22d4f115579030df1d26eaf39a4c40c73378931cdf69f5f9e44987359881926454e6af7d85b0ca81adc1956e1e46581a8d1622a24d8e2448b328fb39abc39accde892167390b25ae7194de146b77d863bec4592d0e68b43afe3a454faa9)
(br 142
(k 7 5 11 0x2cd872983ba4849137484eed28491b31d86e983a6ea1084a74a5d3cee2dc45557579e512fb0dea59033d8748e9509dc25e528ac1d3a40c5b93f0701f60ee95195f4f4788f0e95184fd2d67071691c8f21e6528939b9c2a606579ce31c8d95399a6e732068d833a3c4dd423cea67399d5c97a6e1de6715378af0f2a915242e8ee745854ccc4a6670316e5792f2af3337bcdf6bf)
(k 8 5 12 0x4faa6ef13f3330d0b107378e93ea1629e9113132c2e6ea1059a84508a15bcde168d897c5de6bf18624ca185b744fc8189f9f99459d5e0e2ccaf0b34fa5c57a4a2dcafa7cdc2de9e19432afcc21ac5facea733858b33bc99a96a7b0e2ee70519ec3dadc40cca1dcc7a7b0e2e14da7ccc286670913f4b37616fb212266e713373aa455ca198c0d6e3a4c7498b70f683152a324c74c2c0de8b5495e3bc32aa49351b9c438fe52c971e54609ae754b0e9e2cc9310940d6e8b166498af206575b9bd130f)))
(k 6 5 9 0xc313d51a2a930a36e9fc2fc39c5d663ec4c57eb31f61167b49a8c732922e3749f51a2443cfe1cc5fc745091d5f9d673d5d1543863c7526a9)))
(br 78
(br 100
(br 81
(k 8 5 13 0x1964bdcf211498d8619cf1729f2f909d453c9f94a5e252cb39c3d9dcaa22ee70aa8da2f493ad144ede73522e47497ab3214d5cf250ea1ce7b0f64ecef0f2369f2a91d4364a09f9d9ce6521e7b9a91d11f1701d4ef292ac3c05573c5cca43cf735b79844d91724d423cc7b9a84cc5ccb10990917a2899c5cf39aa84ca1ce7d8e98ba3c41954838f38d8e91ce658b9fcea4b445e429ab9e4a7323a2251d9a84d95e4a0f6484cb35107254f89bab3171133587c0c3ecf64751b4dd2522d0e30c8ea66fb0cb8d844b9df73f3f91d3ec266c3b79171f7333fb9d1e116874d41de068387f1dc459a5f73b4f84791283b9e5e4349b8892b21de8a5973ccc2243f965cf3b1132f11e44cd61f15)
(k 8 5 13 0x2671d438f324ae9499542132123745a688b3ce6a22e9a9a4154e6e7439942a8533f90b39c299a485885c0ca655499d443c4ce42696e8fa11e6d1a49d822e1ec3739f49e04c9cc7d22d5c8ba52ef9286919639d7e24ccb26b0784a0c87887299135f887a4c6195584c1c348fb2cafc5f9e653ab83bd868712e8327a848387f458c7083cd61e22ddec3279f4ea1e61cc8ba0dcf454743cd36690bf419d62a24281b9c3cc3fa841ccfb0337a6c1ccd24ca3c135799a5360d30313242e8ee75f94543c4a61e56c7f8bb9d868b22a6592926a94b9e1234a7ccaa9))
(br 76
(k 7 5 9 0x2434f0bfa4b74488979da0610954c5c8bc85ce651462fdd628699c5dcf4525a6e836994ee13c550da30c4fa0c209cd52657388186d739964b29077598519de1e1270b207132268bbcdba1dc22cca194aacc56f0304bc4e5a4851781bcd7f35)
(k 8 5 12 0x2de5a32924bc8ca1cea35091b10b3992e25d0ba5a8666e9061887b0eae0a68321c9e61508e71ce8b1ce9f21e43dcec332aa439cc38194f266bf0b79b8978486ed3e66e785828dce65063d3e6e0ee32a8dce19552a116e2dcd2dd8b8329434b25c2dcca4f461a129720e4f4ca49aa596296a3a7b9e1f3513eb4851cd481996a93287330c61847368ee77cd49b9dea950c94164494b3077393528a592fd6629ea910652c94c0cee28d0325309206c383b9c3e9092130759a5c74adabf968b71299bba413c979785922ee92de9e7715574855e125115292ca5cf07092a1d5224c2a91e7314dd2bf5088abec4b41d65b035b84788b1f4a5a2a2aa3e0e5151b9c74874cdd0e1cf355b89ba3c2067d954b7a79dcaa874a8c9373c1ceaa10e23a5421e63ccef579a85107494ceaa192afcd31d)))
(br 58
(k 8 5 12 0x22a8b2064bdf63ed154798e26a53e5e734b92f46c25eb211f179acde220d6732ba970f64ce1f3594abc1051b4588b135329f6222375d03996e126d06587cd652a31ce879350fa5987da8d1f499b8a38da449792f8993d31e2e4b5098d83ea131bb282be2f3731e6a0c26932446cd264863c5c9baab1ba794ca78fb46d1e639dcae85b98f179aa26220e68911b236779ec242248d91b3ba7f5d849b43990f3d9125c4977490f22eaf3490720e550638c4fa8921e43d5e69c0a633594a845f91163a36368b731c79c6e5e46c3987351eb248d2445e335d9b8732375d2cc5085193d122bd1e0849b9a49ba24e66d9486922f4f16e222bf08898d5e6d9ba3c526628b91397b1c0df113984c6931179c6eaa24c978c781c44638bf17e619bc4c8ba9e22cca94bce6a99)
(k 8 5 12 0x194368aa129799953e26a6522a9f5ba24a11464cd1526a654483ea25425d03fd151e43c973ea2a43c8b2766b0831f81cf0ba2ca4fe9f32836cbc24cdb29073498279fcfb3550840d3e1cd352a93b2527b1dc1f6f33d954fa26a45e6e694bc819e67b0fb8a9358193340c7e9f32abc22c4568a3dbeccaa344b245f8ee3f959047279a5120cc358fe39bcc26c6b224449dd5e7b3e86125e7323287b9c27b2f0e6e79985cdf74d89abc42e524bc5fd9e6613eb779cd42526b4b835cbce6444a320625de6af9aa24ca99))))))))
(br 133
(br 68
(br 90
(br 87
(k 7 5 10 0x21acc5b92a73137424e6fb26e4a537398b31119b963949ce573d0814b89546c4de366b142286867b818a1ca47b5984a6670939cc48687b8988b1ec2baa194cc606eb0910e70526e3e90348ca44f53627a911ce0a7b6487326c7b5e89510526284d052b1b26a26c4dce717a0c351ae9)
(br 75
(k 7 5 9 0x10f94b2c87a641fc755e83a9bd0229e6f3990f21f3d41c10271218cb8794343dff3159b9c1971b13c59c84ea40ccb12f484e67564903043c6d2acb4691320c598d68d131329d4236653f9314a5ff4314349d334ae5e2132b10f318799d7ae9)
(k 8 5 13 0x43c939090e7114ca6c6a87f1024ca2b0f88adc2dc5bcd4ea3243fa349388d87a6d9621e43d3a6721e399fc3f87f43d3ab70fe1fe4e2573187a6d7ae92220b1cc57a674d852c94a6ed598af49b8aeca696889ba990f61cd8ea12788309b5069f0d0ea263276a865356ba14147693312ca84de0eb5d23a2647594d2421d8e8688724e4cc35bb115fbac4594331830a64951f68b13a2529d265ba4c4fe735b8a5c3c4a57e1029587a1d66e706f4588b0debf5b88ba6cb7027a2d6e8e8b71064389522d6f3709ba2d6f0d94afdd643ca19bc878ea46afc418954f422d3b3187addd303)))
(br 110
(k 8 5 13 0x8288d12b4b8e70522849a06e14a8e123c708670c69794a4c39873498935f84a5c2974f9be6640c4d58e8f21e20596938b83a91588a3c89a7c27e0a445217089394a5df62b3051d224e2e1cd03829144992ae120681115888932089327dc27545ab4498ca04bb2eb335127094688d1338aa7c4f4a0cde2b03087ca47321ec74aa4dc22ae368fb2ea4c4ac95ca527096aaa4414d53d88d9aa833f88d1d482933414ea6abace619c949327f26e7d83aa7c9929a2c1219ebec45a064e504998da0c26682099a0c1c4ce53374793310590c9c99a428fa79cdce1fc4f8754ca2c1fd3e1a44364e994590f3ad364324f131f68303e9d42cb554216f9ba6a754c9ce22b7)
(br 130
(br 152
(k 8 5 12 0x11384a966d13b212264192743d662dd1624e5b9667f75af41aa6f59935474599cc4f8a7a6e6f59d2dd624cad15a9f09939adc568738485f99c971cd32b39388492e425aab387b9c39c284febd84840ab41fc37a5d670987b2c7d8934b86f2a6930e759994235961ecb373a064e12a254de12a84b9d3327116738991ce6fb1a4ce6af137938af274579d2ad40893b849ba1e5b4a82562b4717f274dc4792a58ea69bd3d160f6566833727427507211419389573ca53303)
(k 8 5 12 0x385171c31315e2bd02505c2fb0ad3795325e0e58d4b7d9278482dd172924f1375893b2c205579392765a06ad12624f0995abdc33d23a95857cde4e1a66a475024e857cd55a1cf0f1ce81ab481adc49903a187350eaeaf4a90f1d681cd419689d053d93a741973d15a57d0e6b1b11e9e82b57e274735b9843a206b71d687acede0db614d41cd66499bd5f378b82fcb31ce9f2be871b09da0839d0665a767b2713d4e8974f44a96f5ed061e11e8d0734a9bd5f2b8491314f5e9092c35789d04ad8834ecf412695a78bf14f5ec9e8220c40ab67a0af4ad3e87292265f894a569f35135569035b89a95c8124e9aaf416e3a955789d4fcdd16e9))
(br 125
(k 7 5 11 0xcb12e4ccaf39d244de2294a133d15d999379e8791113aa344b95ebd98c5411d57a06ae49e122bc27d062be6e650fe20d2e84a0446867579ce624dc1be4e1ce97299ea544cd16117335bb5432e522a42bccb64ab67a039a34eaa926e27c39a5d96ad0ca195522a52622e9b99465ab44dd49868cb98a34e6afa28972fc39926a927c2af5332881498a2a1a8d0f25251a9b941868d49eaaf5339abd2ae1)
(br 115
(br 152
(k 8 5 12 0x1d4536368d0833282b6a95799516bd10222cf221c10f4937c451a1969725243e828b5ec544f89743d669e850566872f69621cbd2c87310e1745ba46226510e40843976228d10e2cc2cd0e21c678aca50341378196225345ed066b1b15e15ebda0ca6120e620d6e7515ebd458af1cc6515e39a342dc7f2bc73a0927102399be6f754ca5410639a2d6e4247326449d325b509bea5d660ea41adc49ce641d2eb3468ff4dc611494b97e990f632a2d42d5)
(k 8 5 12 0x12e8f1cc4688d3e87d3acd4af92ed50d53c88e9226f266229509543c095b6ccd2e1f55f53948b316c4a6223387d47abc9385b3e88f302ff99a5e92ad242b1927c0864c54950a199b56db3d05697b35484a98d5255d729a493526b2128650d418dca67b0712b90a7a23abd948c909497c94cdd92ad26e566668d8a915115b08999179ba36b227481a0c7457859d0e962dc79244df294a85791ec9192750ca9514222c45a563a2bc4bbfe12bd1592decb9991b0bd8dd0e1240c50abd078ba366ae9))
(br 116
(k 8 5 12 0x2a43ad1445cea44d2724e57c749f4690322d7b351c215c793a8e10f2752693a4d43fa84af1412833745e6b0346afc5e9339083ad265787589ab426d16bda2951274899038b91345ab62a2848688193c81a4e6e32d6683c5c94a062be26ad11622ceabd9ab245e85ea5c0cb2ba36c2a98ea562a67a102cb192152a13aab44584bcac8b3284b84bc25972b21af68a153374f4709375659213b4d29b3714d9ba051b338a846acc10e61b7af47f91aa7a830311a21c16eeb17308cb0875bc0c578af819acde2f517371094684091acb12e4c43cd16debd30840b2c2055e6b37cad2b0f)
(k 8 5 12 0x93a6426c6916d2f3307d22d5a9321a568992936f4a84a90d469bc2792a999babc948af274578af2fa36821265f2749b8af32af68a25c752be7a0bf0d07395a8a7556b244089d5486112b115689340c2989da2ccc2f5368b0a2ccd1aad1962548b2652630a6b2671581abe630f08d11397af4939321bcc745b56621d52940c2b42a62657a36624461a51c4e91386a666b410af8d66f468af08d57cd53213257a5653375f93d4a452542d515a5ecd46a91124e49e6f355692f243279ec4d92eb)))))))
(br 73
(br 86
(br 148
(br 110
(k 7 5 9 0x3850238a7cbf05355d02a926250cc25fba4324e2242fb0e2611cc45897afcc2ff3a83ece28b0e15f98696972964e830acd02708359844e9d4348be54a05960c34f03a8f661a7afcb6274c3458e10f6285353a8a93493538a752f0f)
(k 8 5 13 0xa2d3c7da5c34afc2569e14b4f43d2e15e1ca94955fd042fc86bed4b2d12b24ea58af95d6d072924aeb7453a94b40c57c9c1175bb0d3d4a1333ad744b84bd869f5392b2424e81c5d7e2f425cfabfa083e9850f21e619d4528b30e75b3ad841d4818a93454e4e598a5a0a1e1541d5351ad6e965f0369f48b5288b22e75153579f66a1d4818acdd9222c4d5fe971161f43a9852f4f0da3aa7c3aa6e73508951020df532569e8b08192a6f93b0e0ae925a4d53a285d215e7d24e9d6483e867b0abd020f68b152af07b4595e47a79374cc476af252bc3ec38c953a2874920a50c94ea970414b614ca2812fa2d3e58c4ad03330f687a5d96e7))
(br 116
(k 8 5 14 0x93a07170fa4587d13586abc8b9b93547447c5dce8d09726645b9c5e917a4cde3a23c4591ee71168bcde6aa11499e817eb727a28970be47a964245ca4c342268b93a67458a9152675f13b1773827e4e730de3ea5c8a9345e9864362e5fa588ea2b3322a4d57a8b039bad039aa2b179bb244dc9ba5c9ba2e2a485c21d48f2261d68f8ba366add0733e811e6146c5c45d1a0c273509566a2342bd164b9f54a45d03102e74ad043851a2949ea3682564a2d248bd6d318e864d7c476c29bc5e2b0f10f8e89512a4ea0673938adcc4952624ac741863a4f4812764f414586f23d8653c4f61f2b2824f440d064e9d0adc0ea2a5cde2f05)
(k 8 5 13 0x10f15e2bd1e2bccb3189743a22e709f7387327dbaeb22a4091d3a84fc541ba81219d6224444f93a1d51ea1222dd758999672d1114b91e0ff529f4af0969d5fe8ba9afc4092a5944bc94eadd7084bbfca9d7c4de2b1113e27d42445baeb1fe6e837a348790f7f9d64ae134d2432c8723a75102234cb3190e08ba4bfceb1173925262e708da0b75d61ba1cd1a951617d86b3fd1a2bc970d69d030acd2e43e4aff969d5c2a921e15f7123c1bcfa4789d5ed1540c5c1f55f1173847d4c20a9f2dc4c07347c5e6b3709bcbc8f206af8b8815e84f89fa9d2e43257591d07330a341ec7d24e89a2ea647a949692da8a430524e49d4523e221bc9595e730af8ba3e5a1bc5967a22d33a4d4e427503da5d413088d348a92bd1e26e9ec9c30e1e19d27579d5020aa9f0eaaf39c95c2c9)))
(br 80
(k 8 5 13 0xa0a349535412b415f87527d524ce1e17e9d262d59390304a89097e7b316ac9c52a7d1641c12a7f93b2ce60decb07f4e9ab3d1aa3567a2759635437a764e32e1f2b1ba4c63a92c1d2ee706aa3ce62a4910c2bd04cc157b31054d0482af69f253f8a92a7070be4c50737b549495229f336a9fd66354594a624b651ba376bf41839fc375258b8988e2a912a739ba3c18c5b1893237cbd8e2cc9b1312564f070475285494b41839840b6a583a2d3eeb13e41cfe095b09fc8b308bf26e9f8183a9366122c2a85b54c3c61a429291703084c3d7a30c8b1175352a5dfe2f4a90bd848bf99a5c1857a1968eccd093ad1483a545ec944b97e2fc7f299162fc93c1c9537c153a0c30f0c2496069f0bf309fd1e13b3728209a758ea3482a6e1fc3fcccc3958554daf4e6e9)
(br 110
(br 84
(k 8 5 12 0x4a50f10f26d929d08f8ba34426ca09b6386b87d95c258484902c94e83a4a0d7e7a630d274c5c43ca631c539eb851a16140838a06af2910e31e0e59840a2ec94da743188f8ba348b251064c5f623c57d0fa2bed9221e617090f31c1aa3ca0d7c74c5c4790f21e7f1ab851b1505f12b33c3ceb59936d526217e8221f2b12b87c24458a7c3e57296a94129b3d21e20e7b3118e1170fa78c73ac7939ca53245445d8f2917c8b12b4c529a292b8ac3dc295)
(k 7 5 11 0x7fa8a26dd29515927a9d8bc541338acad2a42495a65aa1d34b1254cc81415d3154e864a049991a45c38ccd03153fc3c4f8be33825652749366f27a19d372f0b2ccd02a0895a79fcc2eb0e986a521f49d9a9aa2fc8aa128d354be08170a344ca764a2427106fa79fe20430a75d32b26e4e94f6acf4275d2bf3a8909fc4f8948c27fa7cf4a1a6e2765ebfa58672564eb2c1bc8d4e86140ba61e97))
(br 116
(br 130
(k 6 5 10 0x9b861a548113e234fe5f8de9d938878d637a752eb30cb9e903478590bf23e9e2ae9d4fc0e4a40c8f61916a511652859cdc09a7322a3d1a212451bc94a6d2aaf)
(k 8 5 12 0x274819392957a0e9515e438753c8cb2061f55e8f28a94a688f8b83eabcff2061f55e8f9a883254a513ab31613eabe3a8d12e8a92518c7f86839a7b1721a8193f2508f9bc555e1fc17d074ba0445abd7a40ca78714d8714fd2c418fb3707d3fa7440c4a52ec34187f4d88b93594abca592e7f3ec343895e8f52b244352e45449e6e8aa4b0d5783fa353a1ac939fc20c9d9392757894d76071711a2764e27b155786b818833fc9d4b9f54abf0f22553a2341852a6491a81274fe09293b2b30af440a352e22c479378aa342362a4a5369557813a9b70a5423d2b26e4abd1fe53c3f8cb47c54822cca68d5484aa34326522fe6e47853e07311962d9ae4a5322c5793613a594b9f54b0f))
(br 74
(k 8 5 13 0x9d549fc3984e9fd864fc9c55c99998abccc8f5495793abc0fe79639095988aa066f22ca7c949386f92c24928c737a655f0513330d522068f5794b2a48a915578186828318e7954cc4638798a8a52a76154c95360f2c718e8aabc4689d988c322a8db0aa6570f1275991688894c555ebf05995f4f92857a9f258482f64eb309b9babe62eb15e11eaf5f91515e992a42a61e3ed5357ca65683896abc266db2b1d63ed5e54ca449d5e5fc267a3ac40d3db0abc3392757c264a116871e4849096a90775acc6a8d5318479d46f3c927848a7a3d4394abc849d62a72b3a8af1d65d59894c9c4253333c3d96a912b3ad662fc5fd041ccdf2b57a6662e7)
(k 8 5 12 0x2fc57acc41d2e9d0ff5f846c54649851ea519254859c153a252791478b87f2bc4da7e52c906147b9d4a45cbd059c14bd3ccc457c251aeb045abd9224e23cea3262aaf12eb3468971539394c368ff1ff0f26e87947a5b1d36107a5a6e5b2930f479854ae104f4dac915e0da7b6487b4b893a5d0699528af0a5b26928d28241d1b1510307f4d82dc951e616489b14b83a5df6a5389d70d0e14b8eb4e84aceaafc255e26457881afd3a40dff210fe57927239ceeb0ff1ff473f86d878afb24478510f3215fd1c6b6382d85b908ff2cb1d2ee1529152828aa5c3f88f16d639fd924552728e89b1d7e1fc8b0f6a79652ea53ae1a7d))))))
(br 78
(br 116
(br 129
(br 146
(k 7 5 9 0x1ac1bb4132a7a8f2dc45d1e7f8971526b878529ac19e1eff21a6c1f4ea4150e11ea520a874d832a1c20ceac990875234a908323687219054da94d6bf0d223d4a20a8f298829215a90529a94a78a99ba3e7a21c1d505299a48291b22c529d64e14b0d14aa99b9ac0a6a59b8a593a0d7e9f)
(k 8 5 11 0x6f324bfa59bb3317e2fe42136ff0874591741afc73a7e53431c28d9170c9a4cce2a25ca115930c5c5688b45c5bc357eb594cdc5287b828bf0e18aa3445536dd9988324e94ab420e968d88393afc6e88716e8b87887117295fccc5ec5fa6f7546eb225cbf12a9f4869b4f5acc420d6b107215a827d1b15090a0d3eb57084da2c4a69226c87242835f8526962ca0d3eb55289bc6c4de4e98ad493c5e0b3d2521847d4784aa6e6520a23e7b0f5b85bc14b50835a8955b90520a7093752a0d16650e1458e14a9372560aad4f9271432120a8f09594bfc949331532798c3d3643493c143e87d24218a6ce209e484e246cb6b522e1ac962a50e7d41a957f41))
(br 94
(k 8 5 10 0x731530910e1949994cfe44d2a39d0f47adc938658790f4188d12b8493320f4b5ac9c41865a58a5d3c52ccb27829ccfeb310619c3f3fc7fa581865e8311e2d4fe4bd0614cbf9032192d2d9249c8f8292719c324a13f83899cc254ccc308a9939094bee6514a992a0e1e9b0e643c2aa1e9523e5614193ad48f1070f3288120e49cfe46ad48790f4091a615992f1275a91e2565f3324a25f254592f106415ad2c93a870512fb987f598329fc6799c3d3697)
(k 8 5 13 0x1ba47d2d3739847d2c47cdcb32aadc1339b8b387adceb1d24a8d049517335fb244de96137378feeb39889adeae166b74ac148d9161fd6e2a4949021fd4211f4f99adce620a93a9454c1c4dd52234a593afd06125a59ec1ed3e731074090546a5d66e711e1c2a9106b33f859d3c84937b7846ace9e654b80e74f4b84091a97afb745ad04afb9c52a3e662d439ccc99a6c2bacc1666520e1213d32c252e9f938235525acdc1fc3f93d8c468fe478a54bccc418fe4b87f46ace1ecb)))
(br 115
(k 8 5 12 0x4554b0b383cd43fa9e4b50ea917f0913528aa9a48acc5ec24a6133d0e65f8b31fe0df21939ce564845968220ca91667375ca60e4249a86920dab21054d05450a0c6d52eb839277dca67aa113713ecb5250312eb394ab4106bf8ba12415170409f5528320afb0976484f87d5b9cc54ace4f2b9088127c1fd3e4ad2e6b16e7da2c9392b9991e2553e1fca126683a3d6e7309f1971b3ed528313e75833a044cd2f0f95ace52dd1161fca15b8ad4f88b1021acfecb4b92727c20493a64fab71299591e4f92b5bccce613e5fc9d434182651641afc5296e10e6b52441b2441a657f210f61cd1e11b45ad57e4747115f2fcd625e86ad4fca60652c831274fbac4f827e1265939cc3fd3213d93a970511abd8484c9f45a88138ccc264fb4b94a5d6725)
(br 112
(k 8 5 12 0x11e4f8fb4bab4b0c14879164850e1134bc84fa26c43a5c1ad2e9f56ad4266973261a2564bc9f41ad5ba1526f21c4383aaa51612f999ac359cd2e9f5696c1069b648e22d41fd6b094aaf48a8fb5488f084a0d66375527f8d8418833ab743aa1254a7e4e046a3e26dd6383ab75091156e8953aaa44dc529874f8da3c4a8e27d884952dd434ca3ed5a9f4b9312b4469313f9311fd2f330dd1bb3154a0e1ecb081649591364fd256a45552264dd1411967d52b261a08754a548290f0ea9f102204d3295aab449d3e4d93226e3fd1626e671554b766303)
(br 117
(k 8 5 12 0x23a834fd5c2d4ad4f9cca08f617f319392f26c21d3ead399a44d925324febd16e4c464aa53653c2dce6a7c9431d52dd478a925441a530d1414ca0a20a8393c9452cea6e95264ab53e11613331b7c8450464a35360deb716e674583f19d07270a9264ac89b5bc9e620955ac945a83e9ad4b0d94cdd7f0301a58e40d16875f82d9170320c1b4459ec62532b629899cc5572d892953299b88d4d9cd1e0cac90fa2b0759487522e622f64a2f6caa914959a26415138484a6674f928b73e9ccfe0da54ca420a7394a6ca48b3938649b4953981cd456ab75522a4326cb4f909212a6830723a64a422cc9b88da0aa5278d8c942484e060b251522a60e638a92345ac742c8b326e9b99b5481a1305b783ab542cd336aca50593cc4dea1)
(k 6 5 10 0xe30915230c8f5bb54292b5948452a52f29254a3daa6911a1cd860d254b543d8a937b248d4d88f1fd6e1522a652d54ba848791e25c3488394aa53ecb)))))
(br 63
(br 80
(br 116
(k 8 5 12 0x829d4c925649e664969e29f3329af45291395a6a0bf298539a9d495a54a59985ec251d0bd39c968a8f07551451683575985aace4e5951d5046e94532882a7c46afcc22cc5aa7c58ce2bf3acd68612e5a4a7434cc23a7510ebd21acc45a6623566bf9289aad43ab24a084fc260a2cc9f17e919aa3427c9792a6641506a59ec6c504a0c3e4a03a94e86505671b9a8c921ebd0a9a0a342f4c29b99bfc55e3643e962d45aa7c3ebad33398a5ccc4bd0ca190739dfc9653ceb0ea27d062d5674b0fa2cd6a9719214cea163a59d56a739e933296950bd2ab24368ea267355a92b951353a8750eb1d5e8a1a571d4ad84c2122b50a54da0c3a96ab32be0e65aa0e82122b559c1e4f29)
(br 117
(k 8 5 12 0xa4cb4938458c93eb5493a967b2128257e86a78b3938d5282b76e8b350d271066e941a4d3e7b2906ad264e4f8d51aa83b74828b3afcf4e71322217f4d4c92d5e85fa54424969be2241cbf4c9d45fa8288a3473af68a22c51c89986de486970911e136bd39a660a16637932730af4c8b32ddbb4f6acc41f5925e8e71074b49d4a54c46c74bd988459069f12a7314b2f6ca27b5d2a68f82d3e1253c52839b1e425ed2c29eb38d85fd4d8f2717a2f4caa9a08b345c99905ae85ed05522929fa5d3e5325)
(k 8 5 12 0xc91335ba3c6483ac9c93cc5115ab1c49d335b89892a995a893a7c41adceb2916a2647b4d9335b9334b62226ca7adca78994ddbe62d512514a9f0b5438612a53e65ccca62bc9288f5f8bf5acccc62dc52a7c4f89787a4f3d15232edf074182a6c20a69f5fe4a1529f282b783c6c7d9051c494871ab84aca62f6395abc4f85066aa93544fbee7a958a095f2ba9c9c1aa75989679286adb47dc94ca23c92898d844fb76535f3fe56355419eccce6e7)))
(br 74
(br 115
(k 6 5 10 0x40c543286a8cb432f97e65aa44f52b8a97e25e86b50c2548e9528529953e8313183895ca6be111a99d55225295a0f2d4f8a3dcc35c94b98409ae4a7dcf4ab93547cad5e73)
(k 8 5 12 0xd513e8790f5bc442672940952cb0ff98845d3cb64c427ceb33599f6257491073125626c4da0e62a98793d4cc93a2a7528227b0993c149e92715e1e11efb1070f46aa5961643ccc43cc941e4879889b41e4b4b24a4a53652c3d7a454a90ca5f894c54a98798c4964e5f92782acca8a4a4949283a9be56998286545df67357b8449e5a2129f2bc53e121cc59c9e62bd828a96ebac49e5220c83925a7a5e361cc98c1c9ba5893aa3452a31b09b3084dcc64f298285ce622dd452830995acc49c339856641a6e1e49d1b4248d2522a42cd5f94d3e66252491227593b7459892a56b3252b593c144d883548204872b245670f659290b2732522d5178a86f39c142d48d8a9522048d59c3d5ee9))
(br 110
(k 8 5 14 0x26a20cea0e6419d6221d41d63693a0c20e0a2567d20cea7373a644553e4543e9d522204968fa7511ba7881435d28d10948824994424ca9199a7d96b303aa534f4acd22c8c32cd0e13d091078db84278fb84b552230c732cd021cd2720e834f84512e399fe94b84cb26a4590e425224c44fbecf3114d873ccc185276184139899985270c249cba7388a6c208732c87388a0d32b5047addaa0cb65708438cae12d87313339a3c3567a41d2739a0c0a6654592bb2afc196529f7387307399a6c999c2106e136a7c4784f61f334d88f1a429a6cb29b64a810e93291b598a2057329334c48dd049a53c63a675f9ec945166628f1b49c8dcce831570a3596a9)
(k 8 5 12 0x136af39c106eb4daf4a484cd929b5e95e16cbd2bdd611f3313e8373a948d9860b2975a8593fc51d8ea923663a94b608f318ae2831b3798ea9658a0a9408f31d3d7eaf758732644ca6a3ed432368390a95ce7d04ccde4bb25960e74157814f99a05362348aa2d5ec95e823d7e6113364a5c1334d9c592bd11b99abd4a264949472d95ea575c34878c93e8915f821cfa2dc8f45ccc22f65082995169f8da0dce2fc2ce368690d44c43d22b3938e6af24e4f420e7ac9073649f52e43d054db2d6a1fe7d0e68f0a91529f8da0c194733e91743c65598b35061a22a631cd1eaf0814356643d5e24a0df4f82acd3e23c0ea6f5991b41c3d52cb4688f046ccd1e2dd0611a8f20e1ea918610f3aaa493a950741832e1e82a0e1850532a048390f32a356697092985664952e1864ccc345e4f295288354a6d7ae9))))
(br 116
(br 75
(k 8 5 15 0x9f26684987452521ce3a30d4a9521e9b89f39aa447811ba7cf6ca92b2424f3d94ad6960fb296ec84828b59ba661069f1221bd92b3143a7a7ac3a592f1529f0c682a5e20d3e4a5051673732d5e4f351524a8a941d064852725219ccb250ff5ac7e33ccc1c52564881266ff8e8568874acce52612429a838ccc9386538a4652b559b9ca787d1ba657f91e143508a927ab541994a18194f7435aab53e2a447ccc46d52419f41355a8b2524dcffa194b105a79ac93a0e36b55fc0c1cc47a94b21648f9a86b2848f08f9a9067a0d443c87ca52a548c352a0461a3e564dc54c9449e0a2a4c352d1452861a95033d2124cd1e4cd27a7cd44f933a784330c709bca54a8911bcdd186a540ca4cacb05161ea1308835a9272570f0e77fa1e2973526a5863b75bb8ad1948d98ccc3983990e5725109a190646ad5664944199586bd)
(br 79
(k 8 5 11 0x20f054dc2456ae720a3748d20ca9a58a4ad66e2349558448909468654ac8d5a944a973c9c2945494b2741a2c8281ce4b053796aeb1058d8dd236bf9389ec9c93b758609173ca424ea7cc57e713742fcad94a9e17e719acdca188dcf64e17e4c48b32cd66e835a854e630526f352b25660a20b1b4dd4b3d08d279272633741afc5a8b5529421528310552a06be20a532569e0d68724e0daa52a66e835f90e4b03)
(k 8 5 13 0x97a3673017ce6a1488654aadc5f8e72dcbf9b87321eb71cf074a90f24e4a60e7350a0c509fe2fdd629f052dc0a7cde36a52d8ce0b7cdcb6a541afe0626633c0c5e94240d02b71334a97ab387a1c53d5a254ad7f97a12a45d070f0831f441a061ea95b82671d73aa57e8b116324e7a588b39c3eafe0622c8288ba7c0c4c53527b0581b0d5a2fc4d4c214d870320a415ba41533496066588324a41d2c4d60b03619cd428f)))
(br 110
(br 75
(k 8 5 12 0x398a1425aa2052f1069f88840b2dce2065918669236830c7a4863d24b61ad2188afdc22fc32d0283073a6b072fce220e8118e969a6927d1862672110e1d9588324e9f83a8652b50caa797e909370ca73486664f44dcca9f1292631b37d3d9614ba1ca46a94b49e533d0ce2534ba199442438a7ab0ca4cb2529e26250b564e354ff242c907da9ca6672b73acc22c8f8899222c6314b439437face521cc4f89f34c4496ca5f616a32ea67f8b534d24658ffa4a6623cde45b2427cd24865a21d2565ca5c2ad)
(k 8 5 14 0x2124250e670ff6586f0df27739cc26b278886373814e6e8dcc6061aa8dc0cd61163549ebf418831d6938e66b1316a8e61cd06e75985aca45a69e22d135f9f71105345927418831f492a5a8f39b9d6e992220f311386920e6871c273a2e521d6819659999c8b206398a1c45f6c70fb39a06c347ab42356e2361324f6a86f9ebac39add063ad0e09ea78eb839cc63ab51ea113756949509531064097416e5d989947d9499bd85ceac949106e710794a84a22d450a647da5441d064aca65a22abf0e6ad2529a929888532b4a9a0dcf2745888896b0c7394ab429b858e1328395a732124c52788a041bce6c7093cc57e29693ad5062642a90e4f5986f1351355bb9e626524f0739ca5d650ca1c5431d6a2d62b470b55a6a74f18f2720a4152798c945fa0a9a8998815ad242856a99888b570cde069f))
(br 117
(k 8 5 13 0x23c9528a96a6ead19217a48b554216648a6ae711e0e648afa6f7392796a8653072220a945b2496c455a4b41f5ab2119282c25422ca244649f5aaa10b32a5ce45c27d06b550ca60f3d20a1f5ce53d1e16d50b9ca98d88b23c13f4b56c14828872654abf09f39a858e0a9b9d2b054bc50a8a302a154e0aa5d3e1215ea50af82a5417e95a79c44390621e0e2870509532d2d3ea194c94839354251a54837acc53e06af25a2ccaf32a0e9f09f818675993d53d5f052268196631c4c91665548a913781a655ebf4a8bd0bf4790539d3e29e8f29c9427d033c84fb9d528b22296839911439ee92b5568870999395e7b1834f5073790e4bd6e51d4f16aad212195325a93c4c8b594894cf482c1cdf274f9cc27a4f41cde4387b5b95ed5082a353e43b1c2984ccdc57d3cc6419092126d354ad39a3d4331)
(br 112
(br 86
(k 8 5 13 0x30d0307b4a56a9f0c340d0e30d034799c3fd0e40d1e0819493727a46cb692b53ed3e730735a9f63ed2a1ec6f0f71b05fb08a9379cd1a12afb40d1eaf20615331878c9478a91f71125a82c0d3e2a44c4ff54c457e2b67311b96a1ea912796a5254cc4a992d2a45493454a54e6fb57a2c197592af610693e85f5e8697fa34444fb9e88897b459886f27c4fa1ecb116bd929944c66e0cba9cdc2a72544eef573feb32d54823e273d0399ed5e15e736594546d5d0e645af6a252c5ec6c96bfe43256486924ac91c44456b312ce1f6a92895d152cb2f593610af5e9219ecb65221ebd1319b9255154b4dd9228b33093abea725969cca79130e75392a3c326225e85de5b2534bfe9297)
(k 7 5 12 0x1a6929f106a52f425cbf31846a5d66af0c318697b08bf5a863cbcbf18ea90ff5f8c70715fc852ea52d81bd2ea9041a3d0f4ba95967d08b20c45a1d4923663cf57e25d6608f52a5c41892a5d2759c14479530f6593322cfb2cd7a29ea5133058184798c2a6654b91b102973194f81c3c194a1d5e4a49c328e72584839c9481cc5330510255cca06799cac2090554ccb3d39bed5e95))
(br 86
(k 7 5 11 0x12e6122c43916a38a59a51b1d16a234b534cd457899a363a14c9f9aaa44551e4b94512efb13e8b11640a373d5482056a458972065643a4c442d49ec953e23cce16ca190c59a54a7a3d5e2d417acb16a9f3589f8190c5a98c2d50e3e844687337facd2e49453d528708f998479acb581abc8d854cc60629a7d1729)
(br 74
(k 8 5 12 0x7da0e5fdc4354e6a104b98483d2d1db8892a8e15e8f96c145994f81c76d27926a8e88b6a91d1aa6f1aafb1aa2fe3a8bb8aa4818c61bc1bafc37a0a31abd16167271fe5d3384f8deb30a6cb4ca4b432b54b2af39a64998732a4990e6919587926411abfa4c566223681a649692b46cfaa99ec44988734f88b0fab30fa735782ce6635459c74e66117e8b1c8730ce45afc53d16b75493327c4bacc4f9ce96286af152830839852eb30714b952cb12e57a7c0cb3349d661955e733786125c4bbfc98a7c26265458faaf12222e6239107a2a621174f5baa66b29050ca126ca6629295d4143ec0fd326ba99cc9f2864f9335787b3987333acc57947828b3948b322d43a7c94ca2a453d435798c4b86720a9740acc27d663ec8125a409ac9f579ce7b09)
(k 8 5 13 0x2cc4cd2740ad44d45988fa7c251a9f0a220c8f34992a51664d47fd3c46cff64c8454e9e3ece3295a8b2b254a295294c9f420d4a13e7b5a8bf1069f92883adc9887a4943b5aa7c928a94fc0c3796e24484909289314f5528d4fc9ce62126308d26895c9d660ca9928725819ec4c85146898a349a4844c9f64a735792917a31ccc9391e3540e98e6611f530ff6aa6b331ab2739cac94c1c19566418bd19432e67611d8b31968f0c6252b5599968654831a6441acdab310fa32cca32e3620d4a2a43997c2fcc4b589a4866283acdab3d0ff296864143e906a59088306118e9f435ec952ea1)))))))))))
(br 138
(br 73
(br 125
(br 110
(k 8 5 12 0x2552b9bc444860a4ad37889e44153a3894547b2456642890e24851e23d921cc39e66879dd0713f829073a9e52a4ad3f44ca415982c85124841a68290cdc2c8ab456493725c8f0734788b25d3f33116399314788173cfc6192b0f94ab45689da744ee6eaca8b416489b09b79cc5aa28a9d1654d9594c55a8113626cbad594aa42b53188a2e242c982905112c9a29110fa732220f2751f642894788bb261a11e6911e752a427cea54ab41cd5b2ea5652af)
(k 8 5 11 0xa30a5354e22748ca94fa2352b3303892a7f2b666bf12b17052b54529f494a54fe0fed50a36aa244ec8d51a544e88b94ab53e55d4d22656b242b5928113b11743569051e52b2957c9c2a446abd1220aa096c99c4495a9a81274a094120a5d98ca52a4ad7915ec9192811929d0adc16632956cfc4e917528a5047ca552d58c9414a44795e52c64fa4151911141663372925249ecdd1e1d4a354b551211d5498c44c149988f112af2a66f1117e2bcdf294a864a8aaf27a9d1523384c60737064c44eb3351892d855e8f11e4152a2c258512af0752da969f40ca55ae7))
(br 115
(br 149
(k 6 5 9 0x2532513d8888f32e520b33bca64a4d49aa33451ba4b8a92b6232961c3c5f8bf938a51ba59ca4568ad3bd161e11a8928a94ac29528a949f4b1a1e9ea3c585d24488ed852a2228d3ea055f17)
(k 8 5 13 0x45c3e8bda8e2f3722e45dd227b410a34ec5e43071aa14d837f8952b42560e8714a13e81568a54ac144a89ac155a6fa0856a048f11e828ad94dcc3b92a28d5aff61cc45162e2b31764832e2e5261e1c53aa5a08a31662556556c3e532513183929929864f49ea4a9d4a62e15b2915b1908128295949292b587312522daa5ca6c3259f83e94a4a55b4b0a394d6c5f87d28e322b45f9468b98d044797f170c9a08ad52e53259bc0c2952f878dd2544a8be6315a11aa34a85195b296e9d4254dd2ce228e93f293113a865b76530f98828e93298c8b19baa2a3c32eb2b0a5e9d14940d1e6a86723dfe12aafd0487b76533125e204c9192ad32e5325ad8ad56c2b693110ad2968251d410f29594cc42943756d56a2ca619d1e1f41dab423cfa27d5a1e48d252dd4494d46ff252535552bcbf8e9456ec5e6f33))
(br 116
(br 135
(k 7 5 10 0x46cc4568a514a56b244e95add2bca494852b2529b8929046b261a6f59cbc4a96f468479e48d89c7440ab2648959dd4a324a5040a7652b397c945795238447b249ba3a51c153a4bc416c31d4a9594749e91d9bc1497a3ac95688315a5665e8eb24a492a25e83869e50552863cf443657510cb103335466e4167b6121a434de4355eb31c20f6b306b614e87707764d241a92a81869fd1b17)
(k 8 5 12 0x45abc9d0af95a944748d45893c3586ad18e31d5197854b1c47a5f339ab7463c644a94a61c1413f29297356e97e254a58284ed29afa320e69f82c9c47952c761c1c6e9195789b44c4d5ba8f6192912908194d7e76c383852c64c908739cd44a94b05193330a55fc966f03040a3d4651c86d7c47935a8cdd5e11a18f558ea3d3a2668f12f94823d874986d2c23d4620e7b3752857d1caf88f3bd245792f5289da8caf8ecdd5a0eb65092ac28d70aa423e06ad09b916435934908b9ad851aaf6e8c7146639fc528b1cac46cd42971db0cdd468f2564ac95639635466eaf82882a7424ec725e40d8e4951e454351aaf08ec9d16818c921a8d57ab4149a5cccfe4349ecdd0557a957f17))
(br 121
(k 8 5 13 0x10d21a7d2b470d542b49d9998e4a61b1715a112d52361a25e6f98d040e658d435797e4e0afa1a543c85ea5d131345c142053344d1a11a7528b1744d5a2fc0e2ad57a2c998a59495b15a2f88d15eb39d9bc112af89a2e832f2522bc26e5e28d128d274a2ab6831786b245683ccc6061e456aa62628c45cc450e63030891026491aad458d51ab3f1f55f132761133b8693b44cfb2fa08a91521294f9d445a228d56bfc57929adc349486ab25293acae6628aaf0895248b57c362edd18e09f94ab4579f64e252af978a9093abd7a8909711a9f939fe2be5ead11a1aa4688d6eabc2355eb397848dbc44844b557a18e714692956dfe4e6f1ba28daa374835746a945aec9d1a7da0865b246494b29051a7d1220457a5cfad51361aaa53eabe2254308d6a9f55e15ed55fd1c6a9161f49b578d5a1cbe6719)
(k 8 5 13 0x116ff0af378af458af15e40c5d1a890af8b87b2828d0a0ca60e2362ea5929332bb0320e40d1752913290af2948d44c2948d9dc1ce22bc9da35134186b242561a4b90d06f6391e9557846a42710e22527f4a98421a7f3c9f54abf1fe083a09e65214b4130c30d068d548af17a8b0cb28cae5e88146ccd1223446a8c528950f6a53c8772bc4a92ea3a0ca46185fcde82c9868a926e95c5c504bd528fa2fc51b0d2b2992c3c4f9359f9351862068729b294b09794a6b3f9d829a7c44a3e064cd2512a3cca427e66897f8649128d4943c87947883ac3294ab0e1e0bf1711aff27e4a5fe975994122c234ae92c3c4ac22cf73d4492a11ec9112951130d46c5d5e282610821051241c2cec3171aa344588b2e91741d2b46a5552dd)))))
(br 63
(br 115
(br 81
(br 74
(k 6 5 10 0x40c1c4490774c1499c4427f31828a4c6e220ba890e62095e2049f2bee60e62aa04209d4ef310818dc1e52dd27a32c7108946ad465ab219552c39889f2760f35)
(k 8 5 15 0x4fa745a8e94e9c4648929c48ca4a65528dd232a94681a4ea9d26a3a52599a34e60513aa7474a323ed528d65a3c274e22c89d235ba13a5913a46b767e0eaa91bb4127f1714a2cc963629427d3a594d676830779a5aa4e93d10e20aef6a843de6533126a205df270813386743c1c2534b98859329021022c2cb43cc45cdde65cf6b21df316ac6c9e88123662102693bced6a0dd94cfc3756a20b3d4e84f69749116ef0b794b75ab277d93b2d441a3464a4248559b9cf62e1025516e648ef37502b508db267a7da74a093f98898bed19a48439415acc443c65de2dc3ed3f296eb544467a21c8ecee623a66a6ea366689077b562211a89075948d52748d99bec46c1dba3fd29928242b5949d424a652392126b1b5aa949993d4fd3b0755486522d2e368d7488d2ba4edfea512199921224862cb56327d))
(br 153
(k 8 5 13 0x17e4a4fb250c64ad9216494b2d2e35440ca4204fb0ef2b94add3a4f9210fa3ed1e6311a5fc5c7d85f9966295ca552dd1024681d4ef294b887a2e27ecb476368d54864afcb717e5496e734e85bcd45f90c49477cad1ec352ba46497a1cd2e0657db54aa88f3caf432cb7398c68d54843afc375f6b7043afece5b9cd3a2dccb22c77a7a6492b6e8874694d3e890b64e94a4ad611162deb6276565d13a2d90f45b2d523a48117e444caa911a891113c9d24465246d2eb53184fca443aa4548a9889ba7522e1f91722294ad55e810a947854c4454a1c6a8d1254c56abd39a545e91a0cb1c636bd1f644b541f68f6a8cb225275ed045f8bf2dd12658cb4b8bd3751f29548468b76aa253e5254113f1b58447b0c2771b3e90d4b19)
(k 8 5 12 0x12b2dc5b8fa8baa42ca7c5493f2712a27c95a089f10295939450faa2a542234920ae94a52ab59588d27c94a55f6af21e17a2fd1a4c42f68357b0aa427e6aa58d846a1e2747522e8d5f83ac6c3785ec1e37413ed6ea9119b29195fa944654a14a2749537c6e820b794c9df69fb1a0c0eae98d892ca482ba52a3a4ff0651dcd3293e92b0d27d12b94add3a3a44ad19469f41d42de6a8d9888dc467a2748d98caf88d439ce56955488310c8c8b7c6d1ee91fe2571b7489da374112e438c9f474a554ac3)))
(br 140
(k 8 5 13 0x13e26c4d9c54aef296ff0ea27daa27d1a354999c54af309b8696a2d60a27c4fa34638a36a93e27e66a579cec9d8f67d8d53ec3ab75de2d4fb0b540a564ad3f7dbbe0a020acd6a354fa5748e075a4ca4a5192638c73ea35f61668d05346a244d8f64f88b6a9c42c6a1d265226c45d0e82dd37c9c6493624452afc9b5a8a51aa49e828d3ed1de6af0912a5e622e0a2bcea186911fe3ac140b6b21273dbcd22c95a8a3a66292c7938af49cff64bcc3bd462cd3e18a570546b2c15e9123c3fd6a43d069b3892712eff25659e666f448488ef44c9c8d9fe2bc246928993a2c7fa562944d9228993ad4122af25d121aa974dccde6bd)
(br 116
(br 87
(k 7 5 10 0x8b2570511657cafd0c12a8d63ad60b1308f46d5218e8d0c746d7d924ccc9086a466a0d30d3269231eb28d6e9471df3d08d1bd2b4382c5c3248114621a96662dc94ad421a94d229486ad5133d88f20489a963a1c25248999c5c0df3b29a20447b2693338bc351b0f)
(k 8 5 14 0x27430d3ea521a13699d2d3a21b1752b2441841a956e2930d10d6490d46ccd470f0ca83886a8e1e44ca5a1ea3448a5adc2ca8c18f4383a7d0630d3f0a39fc1c129b29c54641c3d36b5051ad5ba7792b1365bcce1e1deb5324235dedd9a8c38e89d13ab50b36ea045fc744356a4753ac9051ab228eee1476f61ad494847b0e1ac9a58810c9519069b87a9408330e1aa5a58b36ea362e5253d41c10d51d26de83b248d95931e262df598bc1452992524bbc362e13a43546695a840a8cb212b170b2ad4955191741a95370f9d9dc235521274bad60a1f50d16a4a586276862d65705778a327494ad48289d8ea361ecb))
(br 110
(br 136
(k 7 5 10 0x27d36ff46c8d91b458ff57e66f324e4f4af03f20e7ea38d9294f42bd464fa2686ef04dcc6520afa1ca62e2dc81103432b226e629f1461123f27ebed599bec21d364c45a8b551a24953d8ef618fb27ef34f84fc61ca566951275aa5c4fcef4ba8e363ed8f2b)
(k 8 5 12 0x93b0c1d4d29f1634cd3eb7089648c6914989744a8ba55408eaa31365bc5c8b8d508144ca546ef09b598750d57da05464fbcc4e89f54861a541dd2eb53a894a4327828898b593acc26b3146aa5e61e69f26a94cfc4ebfc9289d3244e91b1ba089f235fe256c31fe8d87a8c22741107a0a62ff469331fe3fe0e89a2c46c953ea970b2c4487d0f29b09f89917a4a444faa5aa0b32fe36a90a9a0b5408d348d554a2de73511a3cc16624348bbeca188b88b99c35e741648894344c6831b1339ac3c26e822556e5cc894955946c5dc21164151743c8b3787d97432a2d52c902ea2d1235552435054aadc9392b778988752e84ad7e673f089648eb277da7e52af))
(br 119
(k 8 5 12 0x354cb04b936bdac83ad5c2f61b499acc43fe4a1ff253489b21a7d0a5869aa1aa9b3e9e4989669211b9ec441852a46e2244432d465f43cc51341292059d2d2b5aaf512434579942f4de152bd17aa541d044acbd6185eaccc3131a4cce8279948c388c3c6aa9a434d5a0a2e0faa51251f54b4112a19552cb04dc9d3e1a5411e67952abe522564ae628910f94a5622fb1fe137410c3b08c395d0e5225443d666f11a7f92726d116aad44689f445462d48d57bec7d89d13a95658d588cf51305)
(br 121
(k 8 5 12 0xc911a1468d64c5c88ad45f96b131aa8b93388865a7642fb0b68b563c457e8993311d95b1c0ae3bc9d3ea0844a056b297d8829457d8af70a267a950bd8983fd3a8b9a86a91b335f89fca4cb09f2bd1d4455231e928d292d57d857c4cff135939bc1be66bf0a9a08a98894114a2ea7ca0d1c658526c69fa7d5f279488d11acb1472daa44fa958efb4acc4a49171974b948a5059a251aaaabd7e11ad50d599ca457c5df616a95865d1e672114a15f176aca42be365244eca5337f88d136bd2664ceb6af8bd05930d)
(k 8 5 15 0x4442359220a8d4a846b2422e0acb8390589a242a533879130f3335e8bd574579465fccd1a28c898a37fa24c3046a225ebfc5ea97293cad488afc4d85b90646ced463fe2626cde28d295a8b8cec4fe531d1fe8d9984acf32913aa961c3d2b31051a355e04194b38a94f365037abc9b25e66294296768325d4741146c39488d5f8a5ccc4ea7cc31337fc8445d22137175988309b8b9c54a11741a253a28ccb46d05930d2967f89552e52152b35f8ff17a26dfea909b52e66a08bd61ca61e23457a943fcbd0ca815a85ed9445e8e9dd642bd4741529c59325)))))))
(br 78
(br 116
(br 153
(k 8 5 14 0x2fe9264cde061bc65a6c0c692b516e2dcea40b761f291c20ee9b4093717e7d52c5c5aa7a3840a323eb76fa491bacb262e2930f0755bb745b9c222c779f54a2ddbb170b76e9921934987ceeca69087a6d4a26d296e90f64cbc14acb64c744c61e46e5e3850306ea06819ed648788f5183b8e30d52d262e03aaa61ecb8ea349b821e7b6f4dd6a4f51a1168d0bf9e828c2c9de7b17a4ad6b223c4594abf0c2a294946c8da6f1747a8d922fc5188d5fa43378e8bf1bcb712b8783b9cc45adc8d8b64961ea340b74568484ea8f51b2652e7)
(k 8 5 14 0xa313d51a944a89f44e42256d6e109f14695a63712c8771c439e4e989752b050a5959964fc51cde0617e2b4bfa4cdc57e9307026c0c3b9ec4d86b459a4438354d916930fb28770a5cfd7e2c28320b47a19470c2bf9bc0d3e5852b29251cdc9d9678773ca4529131067d358b72cdcf2f0e7979032772f6484ad970f16a2d4d626ebf4fc0ca3a560eb035fb9e532529628cb3958a3a3823ac947a1ea308ec3d662930f51a8e779d84688d41a6e11b2782bbc22d4a474bb9778d95c9b9372bc15468f23a2768e88ececaea526e436768d519670f6588d97e830efa583b90e1eb30872067a415377788356c92c3c0ac99596a5236968f2ba8dce13b4195c92a6cb704fd368192c3c4ed6e495366f0e16e9ce0e6a94688d136a520a7391aa32ba3c4fd36324949848d25359adafe0717))
(br 100
(k 8 5 11 0x4bccb39c4dc779d846c5d9645ca0bedcea303ba6e66196838b899a2e4ce06a34493b14665cccfb25e7dca425ccb4d9034888351d05e70d256506261acff6592524a8e8b4378a340c5c8d86930d965964a870c3ac93b30cde9583aa064b2973ab4348e740aca4dcf39a8256c373cd430dce819496d90834a2c3851e8d070a3d1a26c4db5434995166f13e293034da043860623dce872b227dc21f69f6591713efb73a0d524dcff0cb21494103417f8734fccc4cce620cea234757db2c409592df1b4389dbec7da249ba0e8f9083aa3c3ee0e832667da2652e707b27c3ab9df62b2e7928fb20497892ca5ce75999dd46dd)
(br 148
(br 110
(k 8 5 13 0x9f26211e26e1eb727df73308926d2e282ff27d16f326226c8792e7d15a8f7db0c518a30eab72e69f9996510651b54349d5f6133979d47d9e66921c28c51cce1e25cd23fe824cc86a66f397a0443b54599e63ccfb99871225469f9d9dc568e13d8a30578791efb3a92130c4bbcd0e1870724ef312a5184aa8ceafb4fb2c8d881419374ac1dd613e8727514b3b92545e56815996128a43cac22c839f45ad1e9224e7d16e568ad479a6c27516e958b291d5a4ac4aab6c28161877a6e5fa2c44a7c92a5623c478925fa2d6e116694f9d4958b745895acd2e116b74fa06662c2811d537103250fa5687326f356aa2546e7)
(k 7 5 10 0x30c5485199c5b9952b411464bc34b5105959411fe49cdf0509f9f89f65bee622fc52e063ed4ab586bcc32c65bee4a3ec2c29f658bd61cc60aef2c224451379071bc9593ea58de815a8b2a044a8b395ad4152fb9b861c165761568950a59ccee569455ed042b4bdacad64ae7))
(k 8 5 13 0x11320f050bd73c9441e0a18f13226b76ab746585bb75e73107db55ba294a0b9c22e91565cedd9086aad45aa82e71369d9175bb741bb3577cc4d34913e7f927379335f82f67f417d811ab582b2c7d89aa0a695248d9334b81bd2f278296f4d61f595aaf5de13b2dc73a056b1d15f98877a8c9f22e4c56a81acc147da1abd9089f13e99b74b70dd4f91a59b2cbd16e4850337a2e2f446cce1e1f4b76ed65c2890bd475f6738206660e69b34b55ba4bc2948d998a089746af4779414fb2df6f3081994bf798bf32e6a6ab76622066f19646ccc6190665a5445cff23c9f658b29218ba6c1a536224228d29b4f6828711e23c8345d8e8d26e4c67699823ccb314cd169f81b75c2a9))))
(br 153
(br 106
(k 8 5 12 0x1192351112f8ca624c4989c48791997bbdceb30988877791937a5dce23c39e62a68e739a2d6ea90b79487f97b4117b191195eaa5e63ec6f2323ec8ccbece9777a6c1d4871ceb34b8fb475110f246e521c414ddf2925b9c8194d245ceb745a7caf90f8887fa32f38188711645d7db7a3c4a53f9894116aa0cc4a3c666e075a3bed170ea9f3fe924d12910e21cb739d06625052728e1d6f650547a490c4793e4396632ef2224443ecee9227e521cc7d0637dd8c9493f375bb75cea3)
(br 94
(k 8 5 12 0x1de8d08faa90f1168f3c8734688f11e8b8cadc1cf0f4aacc5b88d16a46bbe1e3247fad5163244dddeb53ece69b1164dd36204a08cf0d8789115b48448aab4986b244d9432da93190e686bede61458ca344da62b577854add1b0de811194692a73232324778e6597d91a8f73abc2361a8c88ecac77c65ce39d1d7d88cd651d5a88eabcff3847d88f8cb9c50632ef0d8b521ac912a658e421d022be1ae12527f8b3ad8b34a90f11f1b65b9c1be320e743d06622531911a32dce87acbbc6a1feef1df0d05b9b9373987322d1e23c2d4e66786abc379963aab4d297)
(br 70
(k 8 5 13 0xb321a3fc70cdd529f06b5488198c3590365aa51e22263206b74d99c2cc8f568bf1968f137819ceb7548cb0de4dd6f034d9cc709597494510d79d06323a4acb24325e7412689ab9c4c68264bce925647d8e78da6f3d1fe3ede7498884facc7798ca09c30d1e631a6e444e7599944d9114ed668106354a3c70a2273bff0e4344ee1a40ad4d2970e21fe87c34505c3370538692c9a26aef21ee1659491d31d4d5ce4dc7dc4439b9d6e0e17f838d05499dc343ee1a9f2923a45a94ce21d317222e19b9de8134a8c43e1a2042d61a2624b4099d460963c9bc0aee18699d361dc670ce651368f2988c9dc8c9470d12e651461bdc279a04205468f2d9373bcb2a929aa2211592f304aafcdee1098b9d198d889b2488bed19a291d4466e7516a3cc5ac5d02691ba46488b76be2a5ce222a91d3179badce6af)
(br 79
(k 7 5 11 0x38428d020ea97204dee70738f350e82819493f4dc9bcf622fb24e579160aea98c877a2c168519d632e74089dbed553484dc4a8123d92ad129a28af348af28dde4ec2221a455949accaaf28ca62a47da1a4dc4332abc798ffac9521f73765a5cde1fec91022dcd32906940bcc3fe26e12b450e524452244414e5343349d516dd)
(br 100
(k 7 5 10 0xba8b07121a4446d1622c8f4b9d4738e73aa8c3b8713789790d799fe731ce814b865a1d1d23b6d26e46dd215f41869a5463fc25c9b0d06986996e910f74a1d36b51ce40cf339831a5e730c643cff2995c1c61e8712f39c5a1363a46c87cdc38ad4d281518a498c519173705a73837d563a250d274869739d51ead)
(k 8 5 12 0x474b31666f23a51bec1bd173986f0c297598fb5b546e71160b647a2cb30ef3e8d2a373ab409b94cfae7206e1047d266f1151b742531d39929598799c479834bce524a4ea3bcfa73098ca5ceb34b93144433a326e898a6ee729ca546b51962827fa5dce21ee1548e72226f0a973c6451a040faa373aaa6956848546e70a373c444a5110ff73acd2e29239e43291de43dd23b9a546751ce1fee74b83fce2e73bd46815aa1c0d66f2b877a2cea15e4d8de81475f63848b5f81471b8886f949d451a05ce147314742b91146c90ca546750953bd46815a84bc154ce194fae7518771214dd46e740ca428e4222f414853d4ac8bcdd5ee10a3959414a44083ea8ceb499bc45bab7))))))
(br 125
(br 81
(k 8 5 14 0x7b57ab49b9de0f66499d5e81040c3e22d515e2530f196ef31888adc27abc81b54f60f6af13b8893743cc957a0420622d521d6c16cc765a07471499383a927acc84a58c91d64e4361f296e95c15eb70fa7b9083ce223cd5e8d07ed5988d515f0d1023d845abd6edd9489ec4495996ef10222cd220add3dabc8640c8c8155ba9f94b2e8e1614f911acc84486b210343a2ca4888dd27b3b45d5ef32b99428331192810c68f0a0aa66347082d8c6eb255e0fa6719293abd024329a23b4d13b6e9022c8bc53578812351e2bc46a3e2e579b840ab415b3749d5e430b540a92254b716a2d52e8198d2c2064e20440c1eb24fcb2ab2ef0ea40adcfadd9488ccec910dd9da6e8f25227c94bbe634b22e3d916465293a87b4fc9c20d3e1ba971023a87b2692f5b17931263370b283252dd2bcfdaae7)
(k 8 5 12 0x1a6225ec3cf340c22e7e355ba43c5e91a6ac45de3bd0d1de6398c639d46a90d259ce8d2224a61e814bad44a8c706b4a8bd39a1a8d4b88886994b1d1ead23a3786f4798e55437c65362223bdaa8b2068f5b90f23c45adc20d7a6aa3a9b4087997f4720616de66b20c98881b9d19a391d35a3d1aa9075949526a95a253472b67e49c458819fc4c52daa834b9132a42a4d6152cb93bcd8e12b2927ad515a2a6633712a6b152dd81a7c2b898c167e9588ec4c56c3bd365779a043ce8220b139391d1ae5673a284db245668695c4422c98a54ae26273adbcd8e45e1a15d1320a14132a45924f48b27b3b7388297b4198c0c45e820ea4388865a560a1f53181a2622f63ad9ce6e3755b1ba4a8e4ac86f9d8ad15237cc66f030862de4f95dbb430731ee4e4ae2e3bd431ba4ad24a4975102efa1e0c25503172b93fadbce52af))
(br 90
(br 81
(k 8 5 12 0x39dde693244ee62348279a5926511729250e8311778a0bbc46ddf3773b54578af8b86ad242be6e2bca1c46634177877d2c46c7fced0e5373a04468af4bde68390d3e84c60673ca4c93292f15e88bbc1f652e74081de22ef1de1ec770826798b9daa4dc949d43a50d34b243bdce1df37578673bc77c5e1e811de262e787b54875b08693d1a3bc4dabe2e484a089ea331bacb24ca4850d11aef12ee77f87fc0c2d87d23abcac8dd3e85321b9c39e0aef40894c0cef1de3fe62e76ad1c6a84edfe2be5e698691b0988d3050d329b0c0c1ee6e235378babc8689594c3dd2045cd2af9bba45053b2932933c1c32e367f8cb26b3bb38bcca440bfc83894e0dff3b338ff2924d6acc5ce57)
(br 75
(k 8 5 15 0xbd2625b4de23a21c8198b9e830f4ac262bd77c6c7fcec17a88c6cff77d0c4bdd31323635656444a1cedfe2f42bd024657b4197bcc4bc86ba417a88c9daaef59894a0a7391ae981825a2e264ac4765689cfd2f798d5242acba415f2f86bcc958d5738c7749d426cc2888d521e505e6c73490f3fdce8702cdaaef98921226ef86af4868dd4f65e2bdde1deb373a04875b25e40d0e0e71326b034691b739654a48d21a2fe32d51aa94dac5ea4e2048d3e88748a1a15e8111a7d236a190d909a4486ae4389d05e7470b373865081cc6b245348739d48e90d3a4d2c7648a0a32c703be32498d91963d643a99d7a0faef2fc81911465e6c74684c57aef2065ebcdaa6b)
(k 7 5 11 0x20609a37b25d2798f309ecbde6c98682073745b24465e677af636464799bc3be22b732abc33837c9ce61ccf357839accaf0735e95eef15e43caf59894cade71d4081cd66113829cd5f3115e838732bd6679c751a9510f0f7032a2692068332d9226a690cb40e6ac74685f9cc20e063564f1912f17f4757c35e621c65a1e1cd5e8d2825790d2bce6bd046696bd93b55de9b)))
(br 139
(k 8 5 12 0x779aa8b24e7317ef309574c0c1ce8708ea1d026f3386f0de7397f27398bd17b0f4dacc355664f4ef2b874c0d7e07346afc87acdce0454da1cd509b81a0432dc28d6eaa423d8e1cc818e68d11a37a1c73a2d7e434659cc829058d95d66ad059d04a4bcd92414e710373a0439b255a39c869bc82adc1cdd21bdce814a881a6c22d227510d1bde6b76e89b1ec5f9039b9cc748e7779f4818dd23755a19de2b72f4ee1a1cc8d905b7a76b32762555174c0e6e570e179870c34aa9635466ee9398dd3e85496c81cdca74746abc778a8857c76c28d7491d1375790d2a2e947a34d56491120488903050ef888c986b54862344a55a2351ee711a029d051aaf64c3439d9239cc99b92a4d4578af4168f592b24799608b375793787893cf48ecddcf6146ba4aea3)
(br 160
(br 62
(k 7 5 10 0x146e716651a0419422b85460adcedce50d3788a8d023cc57aa411b17955022228132a8d6edd039d5b40a5d660ef798ef43a5c3b91b40e8e5bb749393b2de6e9e94951e32e751b54569475191b4392715e2cca4a8eaf93c65e643423d969eaa5c28d)
(br 55
(k 8 5 12 0xef8daa47f9522be36b30ef2af2f8d89b25cc793bcc16f31738a925dde2a470c0e6e18f0743c87aa6762f454acc7798ef3938548e65786eabc54b86073720627d8f0709f39dde3cd5f270a5a6ea981c3caf8313d548af868a916687c357a0af15f0398c1420d530f4a8ff27a4dd53036e9272bc46d52830acc3e620d598c3e96b316e2b495a58af9d89115a2dcad88cc66f03738d50814bd5ead25ebd24f4515a5ea4456859af46e886af97c35e76f0e7978bd25ead638bf0dd9d8bd3866ea91cead81870aa42a5c30312e77ace1e0913393b6ec34234e79bc0c4353781c3d5f5b)
(k 7 5 12 0x127ac95281226778e1548a935943129a194351c1489a0657b868e9f0d2b704b738f609f54946e798831add2250d0520446e0a2ba7c39cf34faa440c91738e79badcbad517e21b032bdc29506a324738d502ad0adcc61e192ad4c454cbc6491b232a1b2440a5e8eaf7988e822896b798aa481abdcebd)))
(k 7 5 9 0x20a9514644d6e4a8a193ea344ceadd0696e91d26ae115e4ac16263744dd9335193291224ac1606e904fa8cd5237116e850cd54fc9c4fc4e0aef0cba395e0bfa3c6c8da7d061aa9f0b73eabe0641c40e6e27cbe93e0e244751027d908a91f5038cd1c3255a204489d5ba1ff316a95d46e7)))))))))
(br 78
(br 153
(br 75
(br 142
(k 7 5 10 0xff4840ee9384bcc95937798a915287c4dc22b32113e0894fb2626e1aaab42b56a2aa955492d17b371375665a5fbfde7310ad6484ac3c16677409c56a286bd508930ff5a8952ce522857a7784c941d4a514b2111aa912a92a6c49955928ad09596984eab37f8a3a3c1d65ab389896a6ccb44c2f4e79295ab30bd5085fdbd1a19c9497f25a9a4e1ee9)
(br 134
(k 8 5 12 0x59af4499925349685b87acd7b09093b2459a65df210b52350e254b35e8448874db2425b2f1676592af5deff044c84a6c257a26c658cb9d8cb52c8592f3157969962656624a87a6cb35e8bd22de73509aa7c96cbc2aa9d9965aff5992d13e890d2e91fe9ab255a21ecb24274a6d4ae1096a26bd08d43bfdd246d3714a264a50a596a7e272f14a4b456ace26ff0ee4d88756c3dc20cb64ab4225324bc7f32d9256c97af4cb84ad5e74104f92549b744acb496bbc61c3d664b43793e3fe4ac9568732641fe136da695eba437881afd3232d02f35a8ff21c65bcc6587796bbc32d022d4d2e920627d0f658f313e79d85de13e87b2c4fbbee26507dbcd6a25ef327e5a1a49f13e74ad47d89b2061f41c69c54b29)
(br 137
(k 7 5 11 0x14aa1aaf2d37496cbc9d90996cd53eef17a112bd97ba4bba1e1953e1baa907d64cb6c20fe4faa43ecb6aa2348da7dfe13d3e89f56cb65e10f0f1933d0ffa0a5e11ba0b247fac25867f2d4fab4324ea2cd32504ff4981526565c9c2d865d64cb6f25eff4fb766ae1)
(br 135
(k 8 5 11 0x5eb2d310bd236b3778b329e27ab5978c32cc32e9ebd9ac95cf0914a2f6562922d64ac9103a0a4aa51254daf5fe1ba751921669b5ec965ee912f2b65a9b97146c43bfe62e110e7d8959594f3ec65895b255a17ae759bbe9214a40cc343b86622846f2648112b73895b9d32b3256c310238481a2a6a2fc33cadaa936e8a12d45a86945a94952be22c93a592f598329a52f4daf44a8e76e8cb52a05d230c1de5e3bd523bc49aa4d7650a497b2f74ad42a6be61b2c5ea9e0812b65eb35a94b12a5e9022cc931acef5f65b9e4b29)
(k 8 5 12 0x9ad3c74935a78a514acb35a3c388c90ee3a9293292938b855a4d5129f127948d54c5e6bf0d22f4bf27cc329461ad6622f4e792bfc32e7a988e717a6f2fc448e75aa7df63ec9f4bc4aca4a49924f5cf35779310aa9a54235662f30a1598ffaa8c95a93d9abbcaa89f13f2909f6ecbd6afb908714d452d7a39e6b270a90eabd0ea2d57a9594bec508a16e8a7a2cbd969d227c2347759d3dceff92c24968a29ddba1932d0596491a7312d2f51ab37485fcc42550e48531137649ce5a2653f2b798cb375370693255a4ed9611a7159cb5de08b94ab4052c94d73b77b2c5067e2a5357793e731fe121bb8e6ff95b0dcf1b)))))
(br 129
(br 95
(k 7 5 14 0x3ec4d5d71343489854cd50d528dd6a83fd17a49549a9f6ad1179bb7479c3457c35d5e6b25648b51ff25049d05e70d4cc84265e6254753cc509f6a98ecc421d4a32421a8764c944950e3a94152c85fe32493c862ee923a2dc5ba42b5126a514a4855b43748b52550f988b52944584d9947d52cdc958685ad94529930d07727e6b73c764b29)
(br 135
(k 8 5 12 0x1850ea35ab9c61864c4d2609594a3afb192326530d11d4a94b314d82b626c311319d5a932d91d08d294cf310dd56b0c2943e3bb2c2ab314a84aaab31328955aadd160ad94a3afb26a4b5ba46c3410e695a89b2251b3151b849485aca494cc444a056e23c94adc5b90c5b91e53125648533751a674d8a110eb520410d18692875aa4ac9096cedba1dc9ba1d6ae112924a9b649294c4555aa948b9252a836bfe6226d2540a3546e9)
(k 8 5 14 0x2842d5028b192c32863cd1d3993b2631d61d3caba6e3785a9e7570355432147525ab9bce6435250c956b74ce19c56a4d864fc4d9cf250b54766226e1a77032ab50d9ba4a495ce6e99d46ff24a5b92d4a44ad05d27d8a115b1d14f2f54926643250655296e5662ee97391345c54b54996ea3c7d893bed5a2b64a0779ab249a9554d55a4d512e1355ba28632642eb2422ddf615a537f93f2c2a492ab51274593fb9b766ae18992913794bcc12b29328b793bec449325ab7415a44e7735295c2c9868b0b249494193bec12b295acc427ee794c963a9f)))
(br 84
(br 135
(k 8 5 12 0xcb1868710e6194a2959621c8930d7a9b12a505ce235d22048d6ea4c5287d112bd5b97e15a98b8445c56ca48b93194994aeef618e74bc2567acb498709f444af4374a2328c95e88750a6c3a62e44c4dba4ef2bb2c50afca68b1d22dd7e262e122e0ca6194bbd8612ae113d33acd261bc7d14abf23acb478a123abf17a3bca0cf55ac34396c5b8b316661ca5de12b310ca4d926dd7089ec5c92a4c50d045f9668d0499d54244cacc951b1d74895b0dce2cc39d356e8e71cedd2893150a4c4a5cec32821d63a9aa35967f)
(br 95
(k 6 5 9 0x22d3d3ec1ba7f799a445d0e1132990e758e894c94750879bbcd924dd132627523a74c944c63a8bacc45cca8b46a847d96608f22dbac91d28d1d24a9d4e6e7)
(k 8 5 13 0xb723c37832af5d2355de8b0755e832c5d1d46846c248ea3731799091668d779fc23e3645c3ce2e6f2523563a8f7591732d173718646d967588f10e753ac21d8632e36ef09f9b88f11632a7cb71309f8d93b75c955a1fc8b9aaeb1aa84bbc1bddf2508f77b2c1bd16c350b24143297795f7f8b9a42286825113e49a644a8224ff45a7c27d967f9ab86260e146acc4a5de132949cd1e354a7cb4feb78d83fb846589bb396f2b1164c834cf6766599449a540fea13993d5992b20536d58bb7414235525979bd364f8b70a124abd4d9bc1972594a3a8f0cb479129f458a0cc44a9aa9889332e4b2924b1d3f8226c27f0569cd3f2f12b1d89bec09f2528b93bbc105261268f27ce6fb8488f0ca50d0e3be56c32ce2e1128b30c4748d9b94111ecb9e87155c5b93f3f959ce36e7)))
(br 57
(br 115
(k 7 5 12 0xfa3aa8e6ee92ae555d3250b3929255852926a2cd3592df42869b559385ab745aa841d52a2be254eaa36e8c94a4bd50c9d1d17e8e84c92a659497b257dc243756e2dcfe4a4e90e9a38efb39fe5a2846aa24505d33d13d5a8bf8ecdedf1b19621c59af5122de459619099416acb64ba67a16f47b2cb3296bf9b88f186ef1492d4fe93afe5717)
(br 125
(k 7 5 11 0x1335116b212822f46497ab517b2590cbc132dd928bf25a9f5aca44b5c3131364b53e127274954628a92b2542435255e8aa85727d2f5ac84658bd9893150c9de621b670cb4b5ba7521a65ad4bd0c96ea84659425e92b2594c24496131d)
(br 95
(k 7 5 9 0x1473f92f89cb4117136492524b098e898a5b1b94a84242c94a4468c9236ab0923684cc5424c486ca423542868d598c249b95ac996bcc24a2848d3ac749692564ca6363248e91d92a1c752ae21edf1b7f8c92d44a6922cb296e9d62ee9)
(br 110
(k 7 5 11 0xeaa194bbcff1de13f3549427dc211c694ccb4b7a4dfe3245b8cb5aca5e70d0b7478ef0eeff2dcfe1e74f4dc4c6e6b394d3cd29a79fe5a32c74a34a323c97adc11aa15991e6f4dedf1b27e2df2d32ebe1dc9ba7dfe49d2d5ce5f131964d828526c9204cb12647b0d5a2647510946a85662342d5323a51b4b1361669f9fcb6282993bcb4959296a90946a856f17)
(br 100
(k 7 5 12 0x8ba8c0feef27d6a3cd46077186cb77ad5170d1fe3bccb1de8b8b9490ea8f26eff51ba427dde2a8de1966e1de3fdc3730cb37c090d055a48a324ccb33c5e9624c45d86cb4592d46c77b0c95b2ceaad22e22e6f10f3732de61471b0cb3ac5dd210ec346c11a25e6f32c5d36bd77a26a1042696ef3ae4f25)
(br 90
(k 8 5 13 0x1de74cbc518a6c25de28dff5f0b2568592557a6f23a8b8235d2ff2ce469d2efb9886bcebe7f10d5b92b4354611a77046ba4ae5b9fc70a7c27ce184a535f2d81d2e13f91a4d13679a54df6f113978e97f8811425b9fc75a7ede2527f24e50c253113e585c3131325e99675c36be0bd868ad28486af62e4bc5b90d97c5e924d142137175ea54df41059e4e08d4dc965eef065c9e7af31d23a662ff848799fc84bfc5b8a37f870d267ae90b7748cb9e8939d2bd35692ef8b9291414c8ef46c5c4ac27ce34146cb477b2c7f83ba35de1de9b3f85b917599fcb630cb31297f9d60fe5177a6cdebd86d2c798f316717af85ec5dde23486a8c51d2dfe3851d4a53f37)
(k 7 5 10 0x8bb5454daaef26a45c89a42ef6a9a4292ef44e6a1fef38e8953bc79cc47fc957b0911b6aca4948b0a563a23b17095a0c248e872b79bc7f83fc5ddf4b5eba44848bd244862ee95e88f2544ad048baab218e8a33cca4874c85495191d4ac5e5337)))))))
(br 147
(br 48
(k 8 5 13 0x26432adc39ca26491a930649dc235d317a48234ca74c5d9632452995410b56491ae99d8892344992b4c51246ba57a9b0995f8739dc739ad3e3bca09bc5ec35360c94d9bc64a7d26eb08d7d8f339c32886ca6be252e9738196767d1926e9ce811fc3c94929252653a5ceef3390d19286a7c45d6a6e942285f6ef1ce504e9324a1a485aa05961d30d9d875294155924f56a8114a9917874b9ddf0f3ba8c6a851a626e95dc210246a8c46addd2081659cead136771125e9ce3badc3e129328c98bb2c51b9c64946777784355ac30d5212957d88b9ddba3a50973adcde24c32b2c32ceb56b2444b9d3e1176eadc930a2a12528bb9d7e8b)
(br 12
(br 63
(k 8 5 15 0x11d59ba4598cb51a24928992f61a7985e8a374bbe2e0b374c5d13a08b728259c5c7788d74856dd2a334cec5baf474b2e1eb516e519362922d6533b3b88d498652d596fb14628dd245d293a5360691de1e1de1a9b0d23bad4fa0ef37a6ca48e965a8d12c921e52d0f94840ace2e43c4f88130e1f293cd96dd10f9488d5991749afc89a2e1dec916587931a0887accf3a9af612424a292ae98ea84948931dea3748e903aca5d2a38b9431354a546ef2e2a4bec9ac9612e7)
(k 8 5 13 0x2f4264cae70e224a51598e73255a930fa0ca7d5291a2cc46ba57a9b12f0e95e9426f4d83a4aa6f4989f13e938981674b6e9295f9dcbd86bac39c27df70d0e14093249417c3c9f648e91a43ab25423bc84a7cca431ce1bafb1c30d4f8a54a5de294529ba4d4b1c5d924a4a5326ca45d297391c651d214d92a187954ee3ccdd39c4a840b744cb24ee234c3102576588ec95ce2524c873a04a2dd136264ee44b247f0f08d65828ca494c5c9aa530973bbccea3))
(k 8 5 14 0x798f398adcc305145d4a21a6f61bbc448cb196fb86a7c748b745dcebf10d4c8b34f8c90debd17b0d4d86f27d26eb0ef4f82b5f69f2b90d094d0df62661a9f0e70e78bad54a212dd12532b9d32ef3ba8c79859af4f30c35ec349d8b35ec5dde0b374c5d13a08f32931717a5082f6522f52984a2e9b1129fa5bbd9245c89a8479b2dba234b75241a5c33b13ecb7d894a2f4924d7e286c30ef74a8c2dca37d89f132a377c25ce7f)))
(br 183
(k 8 5 13 0x20429a4c299268f17e3a44330d6e871323756e32c2c95ac3478c3438219dc1f54a46b2c08794bbe1a10e44ad41da36621314485343ad48d74af5361c2ad1ce197292cdba510a49d53556b248d4999c3b8b737856b24e74f9135f8e706b5fa1c50d135f9dc5e92612a9f102b38d9beae14c204eeb321a1be2e9b0b3378e74fa4c6e21c9b91e3a63ab7149a09ce9f07d3bacc3253e932dbac12ae94783ba8473ba5de4dc74b9c3bcb673a3c6e850d24e9739de3627d310958b850a55fee98e9414d44f8cc14cce4f88f1173bb24b61e69f7dcee1a2620e7a084a9128194b2c5e4d439ccb297799c284e71921945714ceadd948dd476623248d11a4a9d5d28f2525085b284e777a1c2932f39c204996e942ef948509ba959d44396a154eac9475d21d22048710e9b4d5924bc95d25ba2f708a11c3411431d989de1ea3)
(br 135
(k 8 5 13 0xc30fa29acc14b3b3b846995960de890c977a1c1da357a9b0e214428b756639c9a840ca4a2dd0ea32dce9ab255a9311a6e9410a73b3b9ce1446511a535e9291647383b8e165a6d927d528cb1bc8117e93098b7652196ef64b0d5a1366f2fc98986bd17ed550a2c738e722ee91d29b11a2346e9d5421d4dd9d94d1e4c45aba44792a25502234e293064a830d8b8b51942550251948e98eb2c3a67a3a64ae7338e71ceef4385a942ef10277929a4ba439d323750d2d5254d5921d1ce08186ca51d74ceceea30dd3a87d2b8e9498b724cde0ef46a8c388715fa4d1e0c92dcea7d294ee11aef0ef51cad0e5b)
(k 7 5 10 0x1ba5f84f97f297dc34479fe2dc34ba5de3a57f171de8688f3be2eeb1e686826cdd2fdfe92c347d8e97fc7517570bd147297d8bf0a394bbc1954679cbc6497e4a429a563351bfe1a24b2f1d2ff8e897a6c3a5fe77a8c1170977877a8dd2e715a4d477a94479fea3868a374b244988d4d881384b745b762e67))))))))
(br 129
(br 146
(k 7 5 12 0xbf24c86cec5f90d4d88db1c9fa6c3a90d52afd6a6b26e2fe369f105478a599282cfd3e15ba0a0a2c35b414d73f4dd7eeb047d85462fdf64fc0fb619fc1c474b6cfd464dc5bd2c9f95d162b24d4ca12e4f10d5a513d90f3bad6b657c43cfc2369fa1d6abf15a4fc8ea54af8875fab7069f3581031d56b243fd467313f8ea7d26e7)
(br 125
(k 6 5 10 0x32d532d32452c64a6c594ca4da3c4dcca9f86a941374fa055ab51862be6f13e4f4de89a096a9509f40a6e28c4497f1d17eb508937a56922fc6f0bf5ac867ae7)
(br 134
(k 7 5 10 0x524c90ad4ec87b2d92c314b26c24e1e1ac9326e7d74a5c184fa74b2406b759f66ebf52d0427d2226e8726e6f27e9a1c541282695e93728220e7a43cee5fd2c1ecca10f659f4d243ce29b528a0bfc5194da08a52dd7e2dd3e0fa38a94b7377989b88badadc26483a4ea541a7c9bafdd6b5)
(br 152
(k 7 5 9 0x61865dbc70cfcaeb51492f420c95b7b856b4114a4fcc38289f8bf82a544aa7e12aada5b856b1d2b62eb05306cb067829bc5e98e518a39dad682126438e215cb79bd1252d04526824a828d0f6f56ad5c30f)
(k 8 5 16 0x1ce3856a9123a6a85bb54de2d5c34108f6a8bf5a93b605351416a8955ac75cea1092505921d493cd61e27c43d6a754d44791655d3b35917499bdcead12a2553e1431716a23d434175840ad416a50b54de4d142831aa208759a85537a55cf3d045708ad9b9431969bc3e0a0eb358d2652421c57e0e24f59612e691c6cb49879f54a17f371ce2dd7e651415088173a545f93d136c90b790afe82a58b93f2945f94a1d0a55f8834fc6c2396e1363152c3c5b88324ea55f8834fc8458c952da35a6c136419546ba0c9c2465a18e6b254fb3b878b70839ec84a55f91b06ba0c9c4b44a9f61f3b378754b4950e245a4f214fc1c20d3e27d4625c418e14aa7e8e17f078b826d4abf10651ce29f90d0c15ae14a9535e8bd3a85b9cc8b09e9e9ec4a8e613d476f8b8b73fc5b94abf90cdd6ae9)))))
(br 135
(br 73
(k 8 5 14 0x3255ae10c906b52d04fa8bba41f4ae52905294860c3569bc2b48347838a7aad37d8cce293413846e92a1f4e270cac5fbecb628432ec214ccb508b68f5183da3c6e877568b616c28ccb569464ae714a4a88328852c359211c534acad6eb8426d2a49437cae0a11c23a1a8b12b17495ba26c2d8aaa3649051741ed253a83b9d63b4924a1de3abd0ee3ea5542e9a583781bd35a4ab592e12be0eaa1a9898d04a14a94f4de0ae9939841ecfa22dd21c43b94f95b74388754164ae959895a973503bd4c7b30af5420cb3ad1465c944adce5664b3524b0d56a5c25d96187495052a1742868b2b73865c9445a547d8fba7b55baa9)
(br 97
(br 63
(k 7 5 11 0x19616a34a567d73c94648c970c34194b52b9fe4f52b73b7432441b861a434738e7409ac4d9bc3a83daf61a989952a1cea9d5c7387565995ba0b53e8655e85a95d970d0e7a58a4bbea6dd27c9c4c5c24adce9724a25a32b2cd53852aa9)
(k 8 5 14 0x31c06965a4e71408713e87d3d85a94a349f5366712a6f0d28687d285de2d477a84779f42da54c28712d3d86ed4dce1c47d262bd70a5c10d45bbee6142a30968f7d83da3d962946541847a8add0a59d87d2f69f0d06f7794222dce2044aa3d973d1ba2b59632c568b5658e19f99c779065ab56773130839d023da8c8b20e4e39ca104ab9c77ced0e0ce83276cb45d8552284408f6a321c51a3c262b5a49960f6c9778ff1967b6ea6c5a8655e8ef50a0c4ed3626ec60dd38a04739ed472707b518692045097a7b4d8a126cef1369543873d2c388714da8d1e4c470ad5066113152d364c433bbd0ea9b795c4d8e74388f102cbb18872d84dd4c65d8c26b3d525ba868349973d5250d30aa68b938952765b08722d5a98b85526b))
(br 81
(br 147
(k 8 5 13 0x1427727a376926a93c1dc6ea06920a53bd26833b2824cd4c978f61164f5b84267ae72128bb2cce4bc2947b418a545d92e139c50a763f142a9bbcee1ec525ce671de2927b25aa4cbc0f7496eaddf61bafb9d9dc5f5b037503492d6764242a9c2fb086cec66b50e15aa5a3a542739ec3a4c22256a52a0eb6282fb25a2b5925a9d22d5cf5bb189da8440b9f065243bc353726f4d095ad8b5868fea657040ba4ee1de659a4ca39d0d288c92d4dd4b43a875a4a841a502cb7d8a103aad692e94367641c529df0da98991d2b50e93ab746eb242d5d234cec2d43ab7502cb1639eb9c327f)
(br 48
(k 8 5 16 0x255d2a124ae714a2959340b2c1d2b52845a9169220c3b8fa1f55ab54091d2920ea650d247ab64ae70f64745bb9cda4aa84a35b1ba4bcca13d3db752d5a84b658516929dd3c525d3417387521c5a8da7b508a139c65a0c3e9d214b416590722f3d7399c348e2205361d2b5284ff39c52657930a52d5c29b3d96e0fa891d4648b75aa0444a645e0a18bcad53779dc3e87d3483556add20cee22477a0dce2d48bcd542872184aba48e8989ddc2106374ee874349574ad42055a4492a0a1449ec1dcaa816ebecaf6f)
(k 8 5 12 0x814344d50d65b8465b9c3a90e2dc7db746485bba56b493b81edf6b74d43aa6b49509960713ebbdce32c3a8d51427b6ebec386f24f50da68e16e8dd524a132e62b52bdbc979de192750fa6d508388fa1f48a5053186a941de2e14541106e92ba05965141a47da7a121b43ea05d33d1025e6932573d6c5a9ba2941a5d2b520ede1925ad24052e9a49a6760a2144ae81658e90f6c94d4348c91a4eb495082836374cf465c95ce7f)))
(k 8 5 14 0x651f67aa531c2883a57ab516aa5b7a6cbf1d21bab5b7aa65f90c17aa54d97e7f0c750897af4bf1d2a1ad8296e95e97eb5b798410252ba5365f82b252ad5d29b2fea72717e386b63f844ab2e95e838c34e92f54a21c3d8751d27b30af54216aa526432d4a6bb9a5c295965084954acb39ec23bca11aa4cb765aa9075204ee293532a64243be62bd266964f13240899204ee4d984ce2d42a9bc738e7848e9258bd20ee737a04994b84dba5272a41f5499387d309253b9974b1ce8b8771bec61d4991bc418ee61a58dd3bc86a63099390c5bcde494ee0fae74c8834ac449bc19c6f74874cf43e87da0cac339972573a046e87d92a648697ad89949c93d8c409525b1ce97358449bc45e4e7b3543791d0ea775e82d6934116a8e88b956834b9388920450a4f1d4bba4feb3))))
(br 147
(br 134
(k 7 5 10 0x166ef166bf2768b861ab5dec902253f0770992dd17a5fa5a2d3072f66a951865e97e09fa5a8c8325cbf969171f65e845a7d96650c365861499f592a52764c8a52f45ecb5177482dd7a59d4c51e5abf052cb54b2973b3ba7dd6b5)
(br 110
(k 8 5 15 0x3549aa849ab2c20ec3acc141d4a90c35b8a9378954fcb428d0257d862a53ecb028a8dce30d2e099205cea314228dcf4312a32d46c33f851b9c4ab2d3f3f03acf43ad0d6a2d597217d8a10ee812864493d598226876550c143aa55df090d639d6e29331978759d4e912f0716ae73f814275286e73fa8dde1d32d39d7e17e8316e29e7759bac59a5c5b8eb5995c798eb599ac324b7508ef739fcdf1b0c30ea73acdde0a4d8cee152d550a6c3f986b77d8c90fee732e8717)
(br 116
(k 7 5 10 0xbd2565b1b01266f4ac1e3b0525a4b6367d0a1c1441a94a1b9e36284972fc4b97e9312a3254a7d20a2ce476c3054a9be0f4105edb450d0e8227c29692bf09f51b9c27d474b13e2fc9f41b1c20d3e3583fa0e860e6bd599be36b5037d0dce26c8eb2ca0afd4a0d27f197212cc59946146e73ad0d6b17)
(k 8 5 12 0xcba1a0432d3f6712632e872110290afe658bf5ac5ca19f64ed868d8b2d0e2eef07f51986384bf1026f4a92d32428df60f66f1467fa588b28e86a125a27d921ab2d1aa1fd471750c6dde2b49ab24fb16a2372d11b3796b4150bae0f49069a48499bc896493505fad46aa868349283217582d5962d4519535b152cb508c30eae72fc3aa7c27d97674ac24968c3089409613fa8dce1867f0aa5052a9312a28c50b0dcf5ba4997177d8a515a2c2a3adcb465b2451856b0d16e71666487f73c6c4b52b091ce518a344c15df3d10520a970d2a1658a10a3418895e943057781ad06eb2fe3731))))
(br 141
(br 75
(k 7 5 12 0xcb142e910906950d04fe2053ee7099968389fd732f612ef0b54f9ba2944b5315aa7dd21fc9f3a5ce14a9f77a0c2547b95884a8662f325a0eeff40932414734f8e91c4508555ea5440b74de4143b9cc992f4d61ba3cc6ebfd6a810e95aa7c509415e9bcfeb312a6e83996b4708f398dd3fcff2b73b0c598dd779592f483038a54ff5ab0dcf25)
(br 84
(k 6 5 9 0xd5a4bbc3bccb568c730d42c90c99293179afc30ca2a6a613bc41d8753a497350465a5763075356c627dde83256c39eb9c4c895b9c32a666a4a8a132e4a2cc3f91259addaadd)
(br 57
(br 165
(k 7 5 11 0x354c914626566dd166285471728e3bc3b8a3778b54a9fe92324204fb412cb170a79fc3fb2ecab5748bf0e7258efa990932d4616e2ce2e81146993b9fdbb2b1e6515ce2d4a2b9dd22dca2cb4c9212e777cf41dea16a96a2857f310a113ec97790930c4aca320935329595f94451a7dcf25)
(k 8 5 12 0x3bcff6e8ef7388711255dba92add7e15a3bd6f57c19ac9297a5044fcf42dd872b3a45051e13d47257384acf49ac252513e4956e4f5fd1c3e8b737841d06a3648cb212a10bda7c942ccdee9828e90c33a9328313228237a05665bdcdba1259a907a9a8cb7738872cc6a8e7928d51d5bab75f9fc355de8289f28d9225a7496e7f26a9f5a81dd02b328c1f4fe47addba3a48f13e2660e376627f0d5a48b36ebbd0641c74a62bd1860d5a09fce959a84de1ab410b583cb41ab41a48b54252aa15f84fd464fdba2a661ad46e85a9fd42a3142b7a4c1c618bf3a56a30c3ead4ea0955ad045aadae9508a9b74ef5bcf5cf6f))
(k 8 5 13 0x39c569cecb4c42854673850cfc6597ea58bba428e9e648516929e9fdceef26253c73b0c73a66de1cf2ba384f5ce5082aa04e2328e71c265c254f3aa8c5198698adc3890930ceab33fb74594c97796528e585439fa8dcf251de6387b17e831427998641a2c738baa39f8811864fd472b0cb73c968e3cc5fa0c1bc7d5a8408995f9ddbab31424f89f3bcee197311e674a7c7988777a8420596c905b9f4ee478f33bc7f9df8743b74b64bc1b50e8f1d29f1baef4186ea1c0ab436e9493bbfc44a3c23e2e12a9f5aba4ef73a8ede61))))
(br 75
(k 8 5 13 0x43437527431418ea56e9107a1bfc416562b72f4b4adcde1af31ba1bcc93768624dd21d2869c4dd30dfe20ec37d92b4f46592d979519b897a5ab513efb0895ad06770d79dbc24c896487fa85ce1cc39a2c5e96629f6139ad5d222cc3354408e73a8399fe9eb56e830cd2dd14a2d5cf4f7d8619f6dd828e7116a116b2b0509d4d58381fd864fad5f6dd848499ce5ebec77cac548816187f07516e8ec32f449accb683aa56121ccc32ccfa205279373c1e4a2773139c3987345ba474bfcf38ecfc2831d434434e223abf508b5659df0908b4ee1b2f799371bb212b6988bd17a9592861a84bd95c245e82b527539b8834ec5a93b52cb4a3986bd07152a4e5f0d7d8e92620e24b4faa0a4dd31d14a4ec52a4de661c35ff4b)
(br 84
(k 7 5 10 0x39c98a4b091021e7471e6409fc937d96392c5c6593e254409873d2b5ce13ea99cc4c902830fe2b53e936ec1c12b176e9317989f0811031741b75f6c70bd1dea195823b2550b24908a1a0e7ae726a2773592b760e10e7510e7d24b1d0d54946a8ca9b50b244ae0ee7282496ca0de4ad3d34b554273b762eeb)
(br 57
(br 117
(k 7 5 11 0x2d4127053692b0950807f82a8d430977cac285665f8bfad8930dd3a91d4bcdea1102e73e953149a0a1a56d5792caf03070b7379e63cd92738b36e81925aa8e5751cf8a09263746ad06922dd7b5b1d24a859cdd6a3a5923768b2bb78e912559b9c1dd3210d3fcb56edd24a37ad45b8b74783bd25de1268f9f86e9493768a2f52b2b0a3a4bbd253fa869717)
(k 8 5 12 0xfb1e71d12584cbc7393d7489317f637d8e792c5c27cfea38dd798508fa7f1866ea4dfe0751fd4309778ef11d3764286bec2d68e26c933dbfe6e4c495a623be4b090ef92c365e15c9912a4c994869494d55a74a4ac910d4949e1970d7f83bcb4feb507f1d67a324810ca75748711964ae711e778751aaef1d257278a4bec6485520c953aba46abbc195cf253fa862e3ecdd256196b59e839d3efb92c24749e71d2921fe9e2d4508e15ac85d24764b1716a4187f7386e9d5f62befb3760a4ad073ce3a0b59eba47391e284a2cf4fefb8bdbe7ea3))
(br 48
(br 165
(k 8 5 11 0x27ca31de75cac51a6228295a3c2b54727a7c4de62c77d850cc44592632449a8546e97fc7426245cbde60ae4fcdc4949e4ec6924ccf2f7d9353241c65a74ad5fe264c930c4c97e930a5648cb5abcc9bbed8e75c3474875126e17d852bec73c94a23cc830c35aaf43a88ea0dd24f5e6a117e23abd3cd429363877a6cf310228433bbd062df2f3bacc6e942136a13791e937584ccb477b2c52932659943b8e932ca4cbc9e3a5feb50cb2049356874cb4cb0e965bfc74a3edec9092cbc9e21c3a4ca7524d1e3a474dbddee70ef9a98e11f2531c328a4d6cd57793ca23a4ff1d6255d28f03bd2486efb7a854717)
(k 7 5 11 0x47bec509e71d08f4194337a0a505fe799f624cbf1266f04cb76a2264939dbfc5a85ad466ef30bda8bee1a224b537432546e919650bcc3791efb8bb1c424979be0e27c9317e6ec1e1a5044a9d286d446e8891cedd40d146494550bbc418a151a3e2eeb))
(k 8 5 11 0x49612fb131b4bfc6e9e63a4bf32d0661c5c5a89ea0dd230dfe43430d1f177d856c7420d6b0d2fde6c7090a861213b86cbde64ac8e9bb212424c52597c241a53e5365e32c9da5f6592c35f63a4988a122dd31d196265ba26f2d0cb52ba56b0d7f83aad48eb246496a10eb53255a13638ad5d32d1de5bcee0eafb1028e96ae92bb2c4c9028495a2d5d24d47126a652b64ae70d53d88f1fcea26a750db1d928c90554956e7574965494e911ec30fed577a862ea3))))))))))
(br 110
(br 84
(k 6 5 9 0x1cf170db0f117426ca053abd85c22cb170734dbec8a2055b25083a28e787937505c2951091b60e4aca0c1c959b6324652b27a0ba4da7cc41e6561126d2fbee1ed5)
(br 75
(k 7 5 12 0x5161f354843ec87a127751a24578810baff222f35984cd0f4adf7090e64d4632fa64979f6af44861a132121e263357facd42751ce5161243486bed0f6a8fb5787511179a1a5f1e67dabc1d4bab34c90f1076ac85427d0ea26a75878e192844914de1d5160e13a4c2751d86f4bc44a32ff27f0713f9092144bece6ad)
(br 57
(k 8 5 15 0x1fe329f89f9b8d52970d97889132448f70d4dc53e124de0b2b0264ba3fa86562848244cfc928508e73bdb6221aa4aa648986ccdf625e266334b1128c93f8487d13341424ba20b4b3bcac494449325f868449374adb623337f8eb105a08b67ddbc4b4e775cbc8c8e730d352a719b7cfe0ea306f5f86ac665e0ab45111b7a5415475449a62e41482a248ba543a9454485d4352b337dabc7da324de2e3ec2f97e899f8ff465251fec31333b90544bed4625e6f0954fe22fb2822224534c5d5ead)
(br 48
(k 8 5 14 0x1865090d504a17f88cb552f097a55031775867033a052ae90ce19daa28a8174d2e1eb30fe1aa5f05f6ac665e4cd3f4bc97881b296d4adaa9fc441a92513244b56670d7d89f95c12a579f9fc7387dcfcb68f26a266336f8389b9cf3f25e88ccc113114a96c61935446661c2b997cb64653373dbc4a905266334b7f8a1102709fe54dd33b07386d61a84a610f091027d1d250954ee510750c3829b499993355089ab54814151208681384893ecc31d27d02b9aa793f9044c8c3709125f4adbe1ea3266799072f93323307478e9196445c2517f93f2044a88174bfc168e18bd2d161a48123c1d2554792b05770cccbea30ea385174ce6a4bd2a38470b25026708b192777489ac14f64cc770ea3b92a671d28b7f85b4c4224ce7747823a6230dc25f26c828b66940d2e1ead)
(k 7 5 11 0xfa1f65e06b0d7d9051324ac35fe105448a1989c26d10544925a487fb9e6a751860e2c32a861b84be951aa1eea67d87a8c8c840c5c8cbfd160451b4aec90449b4aee112a82a04618811f645339a61ead)))))
(br 74
(br 135
(k 8 5 12 0x8361cc42bd7e61c344198614b0db4944819521a830ab57e112a941d0452d338190351481d5e8215ca36182ba9430eaea99295740d251462953753869e435512938a11bc6a0ad3390f6f18618735b7c169614689818a326b0516682b2e4a186a940e0e06f658b6ad1aa1a837b56c2a995b9c458fa4d9ce1f43eb1d422b49babcde0deaf0c841d0626c33a04f2b31cea30ee145a9d3e0ea130882a2451c1c419423115e2860e15e792b451c1f075339e06e9)
(br 125
(k 7 5 11 0xa12125162f4122ea089287f869e4fa352570507f2fd3da79365043dc45e64ac2dcc441dcf2584cfc3cd421e6a1a485b4961228ca089f276d57998456e5a53cf27386ccc658af1dc57a0a89142bf739379e8a18f31e61f228bf38c5e921444f9e61b270ad8e856afc39a7c33abcde27c448392887311ea9a09bc478718393f889070f69b869e5c303)
(k 8 5 12 0x4242868bc760ee905f5189f8884f45f410e9638bd75cbc31c51cce571d8bcdca99664960613e39c960e52c4f8418de9f84c9ca0c0c2b4de0de9f88cade60a315a51dbc379cc61cdf2783863cac31e56737fc75d3050ae45d0d3690d22e45d4ac73093111122e7535656c72821be0aaf3991d0a517e6f0d8188391d8b94b28da457a4e1e70da59e479879639162b47939839c1e4f4170afc28d02959431d707141496670349e3a23ca1a4b1d15a5195e818b89bbfcb79166189f92c0c2b51e4c8a340c5e96256751fe2860661a57110e9257453ac5e6a15a3bbfc3ca4b030675986711ea17f8459dc50a665d81a571115e56c5c15d6622f4381c1cde13f50bfc50e7b0720a1435383c9612e7)))
(br 86
(br 146
(k 7 5 9 0x87a96bf2664ee96fb10d4b81f4929752d04a58a38394b8b8a295f9ad4c972a61ec920e4666627c7fccd4614717040da43e902cb28c3e9643c50ccd6525699a7d2e286ff20a8123ac9157a18a3478a5c746940a7e06e7)
(br 130
(k 7 5 10 0x2bc97a9a0e81af52117a908cb2965b4097110787865c3e96e714a649353788cd2c6f7fbce9e8b1fe40cbe12765cd41c69e6d73b0c243374f81169fa1c864e0f64ee561ceca7126f119f8939039b89fa59b449d5e13f032074b2da05cefb)
(br 82
(k 7 5 11 0xe30d0fa1c53e4922e0da610ae718794127c92bf21e0e29f11e7b8681467130d4d1708b3e8e2fb21e93c1caec915e25c7564850c0d179b8511b42dafca1116972fba46597e1171d4652e4bc57afc979337fa5e1af3)
(k 8 5 12 0x730de2da61c84a939cf44bba417cc20f33a4c3334b91e117b0cdc4485590952fb1465ea2e83ba4e6a107b9b8939be0e3ec8f8887088b184a4b84868187b24a592b3d94b7f9d20e20be5bb0a048f7388123a549bc3991d54bced21cc819d26f83c642857a1f479a24519840db19799f673648658cb458a14b50f4bbfc839f620ee9969cc74a32196fb25665a92e78b828440b2692e7232325024387d2c7da5a45d920f7490de4bb2e32f33ad148690d41e9e117adba41d622146e98bcdd4211774ad226e7322e83ba54222e83ba65a755f90d15b0389be4ec386c0c23e5617dd3170abd24a49d58649c7524e5f74c1d9203aa8662ff146938d228c81abd1f17739330c326661d4e1ac917e7f9d498854a3c3acc507a492b2965765b9e1f35))))
(br 82
(br 116
(k 7 5 10 0x4143c8fac907f3ec3c32cfa1867121e43d5e659f5921970f508ac4d99641d0f20f356497f0d1199388b878232752d8eec30ee7d7fa5c4150f9e94312e7d5f89b87d5187d24a53c1c64509374fa1f3d1319e92ebfa590520ec921a92a2ebf9a8830f24199d3703)
(k 8 5 14 0x97a4bec4bc6a32cf71713e20e2eeb1921fca9c3c8b83fccd277d82a95c4d9ee1e1fd2f79b24c2324c3136fb818838f6fb09ba774b7dbcd2f0d07dc1d1722e87d2d922f4f23ed2e1418b94b4fb248375c9425cf625cc9a094b40dd63242b8389fdf60493f97d7e0fe63a1e5706b879ec4dd8e3dbcd92610f21e5f626c7b2bd920bf375fc0c3b887b24f63fc7f8f72d26e3d85f97b25e6978683dd74309c43fa0c2dad53083ba1ad54b822e934f15e5fb1c20d930d3d90325dfef38c9f4818fb07fcdd167dcc63a31d3d8b87b08ba7b549f09f639b6321fc9ba3c9ba9681830d3ce2c71192972530a7dd6a1))
(br 106
(k 8 5 13 0x2bc999f6a090f9585ae67274ad417589724e81d0499cade6a91d651857b243cbeceb10d4b8f30da25de72757839c3439cac2fa5d47194c9f44649f0339d4df2743c8793f21a84cbc9ac9de6975983ce67190c988847b24e71e6978cd243acf264c344ce5e82836c6436a1af36497d4609727cba43c4f93417cba87d04de06f7397d162f45ea0c3a8a78e25d79d25f71954a2487a4243e660633985551d2429946a97d90343d1d27b2109a7314628e1f3321e23a71206bf83a2c2064744d399c4a3a481c5164fce69f54becba2667341c1be0eb310f3fa8cfa0ba9987554c6454c0c828bd08b4f9740df5726cc68239c39d048ed4c399dca0c9c458fb3d90898aa6330775898c742a8ba25f411fc51ccc2f8de3dc9cfa0fa732d6b6a5c3a4ac4c4e69f26253eda6f04fcce567554c65e6a1)
(k 7 5 11 0x102c921a22d02af11797a3aa90f215f0575a24828ff1852e125878ff61a5d020399348790f93a2e0a8957ba441c3d83da5ceb0fa286d20ea38a7c9cff43cdb0511718697b2887db4c24dd1718f0f929d63a49c54caf0f40d4521e8190f30ccc4b9fe25cff40e32c326b172a837c149bc941d31d424ea262550833fc760a47441cdf2f92b1dd6a1))))))))))))))


end OMA.CellWavec8864ca0

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9_H4_R9.H2 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=false→c 114=false→c 126=false→c 116=false→c 110=false→c 112=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 xlit11 xlit12 xlit13 xlit14 noRed noBlue
    have hn : ¬ OMA.CellWavec8864ca0.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWavec8864ca0.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWavec8864ca0.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWavec8864ca0.AtBit] using hbx) with hq0 | hq1 | hq2
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit7
      · dsimp only at hq2
        subst hq2
        exact xlit14
    · intro x hx hbx
      rcases OMA.CellWavec8864ca0.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWavec8864ca0.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8 | hq9 | hq10 | hq11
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
        exact xlit6
      · dsimp only at hq6
        subst hq6
        exact xlit8
      · dsimp only at hq7
        subst hq7
        exact xlit9
      · dsimp only at hq8
        subst hq8
        exact xlit10
      · dsimp only at hq9
        subst hq9
        exact xlit11
      · dsimp only at hq10
        subst hq10
        exact xlit12
      · dsimp only at hq11
        subst hq11
        exact xlit13
  have comp1 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=false→c 114=false→c 126=true→c 109=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 xlit11 xlit12 noRed noBlue
    have hn : ¬ OMA.CellWavec8864ca0.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWavec8864ca0.closedCell1 c hn
    · intro x hx hbx
      rcases OMA.CellWavec8864ca0.r_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWavec8864ca0.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit7
      · dsimp only at hq2
        subst hq2
        exact xlit11
      · dsimp only at hq3
        subst hq3
        exact xlit12
    · intro x hx hbx
      rcases OMA.CellWavec8864ca0.b_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWavec8864ca0.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8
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
        exact xlit6
      · dsimp only at hq6
        subst hq6
        exact xlit8
      · dsimp only at hq7
        subst hq7
        exact xlit9
      · dsimp only at hq8
        subst hq8
        exact xlit10
  exact ⟨comp0, comp1⟩

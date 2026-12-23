import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H1_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWavebe82d062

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



def rootR0 : Nat := 0x1004800000000000000000000000000
def rootB0 : Nat := 0x428544044400000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 120 ∨ x.val = 110 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 118 ∨ x.val = 106 ∨ x.val = 98 ∨ x.val = 90 ∨ x.val = 86 ∨ x.val = 82 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 88
(br 139
(br 93
(br 91
(br 74
(k 8 5 13 0x8f04be8aaf249dc3d46924a0c7a94f41cf5a18553d6367f07aaa51a2bc9d1131b3b89d1490aa5d3fa240233298cfea9679334bd217cd8418cfe18ceec1083a28af869f2276a620c41eda7f67941227590833fa24879a45049215469436dacf23e4e8aaf93bce43b8f51f2772d87ca42771d6f53388ac1c41112f520e525ea14191bd5b64b626553fc44318633f820d5e20c55969fc318633fdd4ba1fc3f916724bc908aa34e5f2d096d1c8b397c8770d2137233a9233b96c4862a6d22a3b85b22ac1208359828d965ea53c7a9232d98c47a4d132a9fe22fb145838c12369087f1d59f117a841cb416dea2bb214ce8248533b6c44d226d073044d5ea1a434a6c48636f510e3f92d91a664fb6c46521fca7891b3e924d961839a44ee824a61f451437dc76720bb2d15e24cca99a27451a644d1f9c84da4d1fa1c75f261)
(br 77
(k 8 5 12 0x44488cccf26925a3d53a87123a28f9446668d12d093999d65305b96b0cf22bc999e4444f2890619483f3cb94ea630c37d88d1e494c8e8a12661061438e6185269d0a28c949222a4ca49275908869397d994418c3238786121a464b637a3441cc27510f49a76667711a494de1dee5998870a1226b6550ee3e54243b949e19c41c37c34ef3b1123799f2d3290712646e22ef1875b29244c362a6d0ea4a69a4564a1841f9e477b95264949d1dc69232751f680a8a406664561e495f255a4891c1c11b2f8ac3c20e0e4561ecf9d850b94ac913150538a9cb650e58a95b2acd43c894905ca3e4892668adb4aa8d1120f315ac9d62281)
(br 80
(k 8 5 13 0x639292589be44ee022041b95e830baa34aa7f7d80f9ba94cfe1d5153e4f68d11529b25878e5455f68320d3c2733324725879494e49ca760253443e6a48e2b490da90a3b257d9333e44761f250d992c4c9aa4a4e68e4b62afbb0846e7248d3b0124a2750191c3c94a5a7292d8a939036c44d32143e6afba79dc298f9338e60533b8e6559a8674462a1a73516d88c54da0df37242fb444ea890793664a1b3255365227e9dcd441c9490a74d25553511a3a8752362315ac873242929b68a286a6ca49f893698af48c46b4e8b257c8f9272691351a6660f3113a8889fd1a2772d4d413c8b5b36d647c892b4cdb4572c1c308d98a8908b3293651e19c3ad152ac451226b11222db3951a4953af5)
(br 71
(k 8 5 12 0x394879f630cd9219dc890b6349252aa043d4aa1fc2abd5ca0329fe0e55408d943c530b27f07f0ab0f229ccee8d1f67a926236730aa0a72570a4c3ee5a3ee4a80a321437d9d775299a4f229b3b10f92c64809b2554086c9cc928ee39a9224d2528649c567641d35455b2551b24dcaa15e650ff25898d92bc579b23721f3ba1c748da9af546aa49aa823ed352c93541c839f277998fb3ac3ba0f33b689abed2122b0f70880b6ce512d328a9a7a0e43ceec109cbee4287c94d20eea910f54b0487921a0c95ea9d)
(k 7 5 11 0xe523f2511b7ab6c3bc53708ef1de776183390419ddec34082099454872914ee7f232204ef6199c19ce5a2902611de54bd51a41c8a8c31867932c3c208692a6427f0cab19611a5caef36a4c20e8a154ee0dba19fc8306f11487a3b35249cd5e7a818caaef15e339743b8879dd153c8889863f194e61df333acce8d0ee14e3e0cb130ca39c3c7e45563779b52689)))))
(br 96
(br 112
(k 7 5 10 0xc641c3c4ee1f1523e3ee8e15efb2930f919b7252063787f20641c3cfa43c87d149dc551a8f24a246af8790f10359cd446e1ef5998469333bc3e2a9b1f611981cd4da1de46a6c4ed0337a0e662a446881aa50e9b0f554a0c8192954a3c8da064bc9ac6d067787a7487899c64fb28611e3bc96524ee2b0f2a8a9495ea93)
(k 8 5 13 0x43c8da1e89579fc1be068322a23a8d24829a34b49a67620e1e4b487cd52581a3c4191d3b86f26a4d61f2b4492b24b191064111e379471043b937404a6559d823e8a4587a251a24b3521f2b1198791f9287b0e68c9649da1e899a9548892b2251b153ea4c2770f779151339dcd492c0c419270f54a743bcee4d6864a62225a7f1cc1fd5241ac850cfe39a342bd1243e7277a29392530f474c212b237115fcd49592b46aa4fa9509aabe7746809a674487319c4d4cf3b99a351e1f43ea3c368db3ec94fe234959fc46a043f9b61e0d340a1c499ea831ea43db68f4e9230f28d0f27798c9189796c978ff253e933222491ca79469dc97a1e21f3521f117792d1ca932b3113f9b41fc87956922b30f8882ba3c1961e7f998890d24ccafc3cab498aa0536c3))
(br 71
(br 136
(k 8 5 12 0x1dc102919f8f599aac3d4ac87b83841b6deb43509fc36cd20fedb0f58d94e862767722626ef0cf488a13ba6c4993324d0243c4edeb336d89310f49b6cfe0eb0d0b648a053644c831b2136fb8ac948d9eb3b1870f779f4928ef8a9156d836e6a92d746dc557226f3b1030f36c09ea09fe7e87c943f8f94cedae50d97d8ef879b7152a8e513b50d565242a95d4199b6dea8d0fb81899bd5b61f31312307106284db2cbd68609399964f9468fb24313129a1bd5de95)
(br 146
(k 8 5 13 0x13fa2c8c7784fd5303b5b644352130f39126154933d87f48d2c8ccfe265148ccfe47471de3987abee862a47a9fd459187b50c90a74a7a863647d2466a51646a981b3c499ea07f3cbec8c87dd8ddf471561ea469fc917dcd44da321e5223d4790f2933fc8cee02ca4cfef540dca25249484d924213715879b2792061a5267f1b2464794da4502c32267a850b0c61d1c4d9f3230f53f87d9092387a4cee2d651d06fb0f57dd0d1328a3d61e2350e67c8c51d617d9150ca8346a4d52e103c91557bbc7f8695f4dc8db0c3bc8c57891abe8b1587848573352a43fd9606db)
(br 131
(k 8 5 12 0x19c4dd3c46bec338fb4dc344ee8a14527c8c8abed36044a4667a29548a845556672a9244195f8ab651a810928c90348d524a450a049d875a5a3440c6420456e5b030d7239daa46e206a928a81c642a4a09de6681cd6de2044a9421ccc30532aa049230c50a06660fa956ca3440d33366762066c9546924aa4ce1431b06996883509eb331525f907030ee2cea981942136e512924a55eb233fb3c2352a395721dc409fc8c8772a68a6515295489332aa0f6ab48e8b291269c8a92ecb4aaf9)
(k 7 5 10 0xd90aba189ac8646fb12a153619a94380c0c728fb4091543ce5a18a1434142fb3bd8440ca140850becee9b9ab0c22b3b8084ea1e3fc366a0e581921236762254301a1899c35dedb094bec7dc850f9aa2ae126a05d3ad0c94a07357292d13b493bc4a487a3492a9708a6cec486764ed0620ca13f91d46d0c9694313ae1092a99092180c0db6f5))))
(k 8 5 12 0xa582451aab8dd0c9a85d242812bc0c5587740811a5099d02ab67b0c94832d14a38a3ae53a13b4749c963212a5964b3907548d5e284a7984ff2d083498755092ad904ace4aa0daa11de8b296985cc94e524a2734748a74439426146be4779f21bc8dbbc9092d3abe441875778bf2245c88927859879f5b61125b0b68799e7d21e8aa068d3babd2208d3cc3cf51023e887bd4ee5505a778f52251ae5498369727d21e8d2422be1f151a61ddde1851a1f512752421a526564ea22b5946b947791215e8dbbcfa4d4e51851af55085911b77b3d2b11))))
(br 105
(br 91
(br 74
(k 8 5 12 0x4e6765b3ac7d9071f7474ccee16c7dd1c838997dca5261ee3e6d2429d86d4185fa1c22a0cb62643ecdb071d61b5f6894988720f1b2366f1322d86f90beceea901ae0e9340835a4c7d8709843ee5b293297e5b4386d1ac7d8613a46a5b3b8f91f26f3da7411339186363853504931ce5f63e4e91d67da1c3ee023add349499293e49cbec266364d44a4c3397d9dc94a2a758f7075089bc6c72849c1df641c83ca68a184a7bec932fe3a8708a3e5150778ece5f60ef291f6891e6839297dbe4ba185d2559687b8f9fc435073f90775883c841c3391c3213fc6d061214560e7f3ad261f6831d60bb297d9fc2361a24ca19fdf66521a05d949fdf6772d91b1074511b909fcfb0ee4b60e28a894bd0794be4d6af)
(br 78
(k 7 5 11 0x3fc6c1b5ca3a5021b4d9438353f87f8d9ac1ecaf0fe99a4c3dc7dcab91261ed724953323647e4aff728e91f6410f674c1d02a129a4547fa34f61ec50a36ff3acfeb313386889ae4e57c8f30ff397f836c949cbfc49cda613d82da4aff9d8a11424e61af30f6358998093f16c7f1432992bfe3624b3944c9aa7292ca5f677)
(br 70
(k 7 5 13 0x2284454e46cfb22245509fd02132ff599011271d54cd43691b3f82daa6665389ca665d67e7f50b948da3e1bd1f1e652e3f693691b44c7cc74a794f8eca51f3fc9488a7e222eb224f229eb30b9366373f2222d967292bd420f3070eb0f23f9160e8120e3ec8a77498a0c7420f5922bfd53150d93f9261077fa4c21aa9b0a0ed920f1f1153f9267ba584d525b0bfe764a457c35d745)
(k 8 5 12 0x88beceb0f61fdf647c3d91f2d875c4486790b33ee227f40818d117d9ec444f6af44a7c5387b3f8fb152eb4480fe613dd2c1a4612fcb73b13e2e4fefb222a2bacf29315e2bc83c7c9223e7910772c6e662cc41aa49ac6db213f3575a643acfb1d7070b67f09f85cc6d067f7fb954220e2532d7d9fd323ac1425b409121ecfb419e41ecfb4187d9eceb44abc23311759f63ec3ecb68150896bed067f4f9d4445d62c7117d83c9ec3f87f8aa8efb23e979d24d44fe6b1988a044a47f1ddf6894f86ca3641cf64bca77da0c75a242224a642fb4191113524bed127f5083065a4fe2239475c4652475356ca1c7594b08931cb4224c7297d911364e5359fd320ee0bf2ac94f20fe613dd2c46622308f73b044cd46b88bac1fd32928eb969359089aa4a7f1424fcb68e22492aa4495427f8abed266d))))
(br 96
(br 73
(k 7 5 12 0x4d454a34959d62fcc39d87f17e13e5f9596cfb8a8fb0eec3929143fd36759338881b4f68fa66ff267019d82d8e1b3a77338a87fa6ceb256758fa4697c53c7c50dff3ba290323f6909b9da0f45929541fe0e339151f621e0f297081ba7c83907369dc7f0e91d0ee83ba422829e8b292aa247dbfc449078f816e66591fb84be19d43115a1b867695)
(k 8 5 12 0x1ec409069d1320b73fa384a96cfe28e254818ec6c7b0774ab8506bf11f81892d1c4a9fc1331912b6f3dcec999354944a9fecf1b7facc758ef158812f87dca488cd48fd14ca0b7454d4da444ef13536c0cea47c379f7031de79c45320b7034aa9c448814e87f7d84ece4929b43bd14449f6226227f3d889106fb0fe41a520f33b1f7252ddac7dcbc1ddfe8a89c9de3e7b7092b1f6811f6ff1fe8a8eb2d0f7032571f14924e8fd54ea1f6959fe2b1179a7c3852a09cb0cab35b492da290720f2d4466641c99bcc41dff2d28699c462a28a1de6aff45426b017fcce765151111113b653fc564a9b))
(br 95
(k 8 5 14 0x2bc318a3cacb608b1b41a544451f95a7c9284aabc7c9fe569315e244810f949a54c24cc8aa06229b1264044085936a4d2213f1110327c4ce229b3aa042bc6b4cc409fd361027f4988fc95225d79ba44fa4e24c24af913b889d4ee9157888a0257a6c4a502494da93254fe7b222495fe202839980deb3255071b1d857ca49d859cd623334d90720e1bc79894aa60f670d99ba56f9a29943e90347cf24acb315ea947d22256f96c89b081cd67e8736c94368834a441b65f27535875136364ea4464e790eaaf3d847e4a4d9b41f5b21f4da26e1b49b92cfccaf9255262031b23647de66d0635786b1edb29486b2289b1eceaf920e8d86f2071b4d8933da54fe99)
(k 8 5 13 0x3dc1c35923091166d71141cf6f90f651d1b115a3a367b3bbcc3186d889d20fb7ca44445f27f1f3332231f4ca9c7488d91f92bfc46dfe494f937a7532b311f4c8f9468ef4cc59c7c8fabc7fb6522ab0f295849532f9728f91e65d0535f29132a64c63ba4c11a815389f93c99bfd3628a1b4d69b107369de933d821db248d117c93372a5e4f093368fb26ceeff266ef4c89387724c9cc4532748a48aa96e6ae999bbc2adb21d6664cc4ca4ceeff4887793c4097c499b24952d0ef9a9f4da994e894a6c11a815387517499cfc7f925889b4998ea814dbcc469478d87b4983e8ea7713f24d0e6d1033aa0536e90b222686112a78d8445f2f309d8ca569a91495b94d6224f614d3a9dc46e5a8888994a026d4da64fec3))))
(br 87
(br 91
(k 8 5 13 0x23644ca6460949d52a5b0f54a9c27f2e42524a5ea614ab3d064544a9730f49bec7d94513f3aa7c7da54b620c3fa552625425527454d8fb5cbcc18cfe0cf3786f2227390a2536101434e68909fa8b3767839a26470f4c8890c623ce63fa6444a6cea1fc4561e23e730a6773fae53a49c495432324f131e60ef2367a6c2267e2b7231733f8a84d9253bc3c4c93646c3bc3d7323678a9284b952e3e7346821a88914ca7f24e51cb64342ac064628f27899dc878de9b14127e7a9fc86855a2a6c8790d222f53f98e46cf4ab6c13f113d8934a8931b654a3c32a6c8893649a56521123c91a9322a08a9e48a6549a7c1ecea8ab6d72eb)
(br 96
(br 109
(k 8 5 13 0x91cd602399f4328a3903b7a34fa2467d9fce68f097c3cfa43d1e0ea8f10da09f4fe21f3503cd1c70a6f1f86d1446b9448c5f90f77cdcd23e9c2753d90147c9a95d469ca23e7d3a9fce6990799ddf687891c3e0248d0f15287cde2a9b1119a8e91458c8734466a592a88aa567f3ec8a0eb44914115121ece52b735808e926c22a262a5500b745229e5123ac1d27f3aca6453ed1d1a9321a194ea46c9ca364beb70f1474cd14ee4e49cc352b127869279cc4c2b3738a90da0a572308ec6e03433f887ba461132672066f1e6772827f4d9290828d0de0c29b236e27d10d4557e28e5f43e567f4991f48c8093f8f955a296c89826e473f22b2779880ce44e6033f479018d9fce695)
(k 6 5 11 0x43d2a2465b4183fa1e9549bec384ea23a614a806726696934a97c2d870c8d2a753f87503fd1ebe957582da0c4f9ec49883a3d9c2568e0e12d9d6954997e8af3))
(br 103
(k 7 5 14 0x8ad2d354fbec9a91b031b636e4e27d1b29e834d89b9f6dba1848b6e071108dca44ad0c54837a9d2b0f3985492b1b246462a56b2451b039a543baa5b2fb558809f67f16392945558254fe9ba18549253f9ae372307f92a364448d8ff253dc0c46a5e4d494c942766a92cfc4ed354528a446b6391ee1e2031b4a4fe736da6424f0f06f3fd0db6e9)
(br 95
(k 8 5 12 0x49a3c54a65033844843fba62a4a4246c7150aa52d1b94dac8d83baa5563e4f7472e89b1dc4da562226c1f25d2d899256f93fa5526f3049d1e8a24d222222227d92a4c9b222514c24448a953f8436964d8209f53a7f27e4e8ee47d153ea44378968b27f4890d1149b23e81cd486a1f153e975d251d0f1e6384ee7511187a4c8789e9b3d93b26a9d25e8d9d49a9140fe758094346e221ac9387ca4928d643d251119a9c33b4992f1c2752c670c95e646e871503bcec7526a458087d03acb5e6e112549a367f86d1d1e47c771018da22f5136752528f8a925454915e62a48fc3494d364b45061466530f0e90ef352288dc45ea2e48f9ad3a12d2fbcd1b4ad2a0c72b0b27b3a9fd32db)
(k 7 5 11 0x12d24311495571f1f6e1095d1cf62962849d4186cc942ad1515919ec47d473651aab3b91107b88c54b79458fc644eb853ef326a799d23ac46cea911e61fe4a79236928754e925a2a361a4843a9253a6970d28a748484f69d92c0e3e1270f0911d68d888eb1f72124a9d3dbcc2989ac35221fd654e8acc34879cd1ae9092d2df611b0d13a70c94ee093b1cdd431fc75a1e8d44a3e2adb)))))
(br 96
(br 117
(k 7 5 10 0x27c730894fd5483b0335099aca547a8f55394f3d52a1b4a70f53da552612af559d1c9a86d86ccc102a71031ed4e465069f3a82a6831f0b749c1e8a4748896c2f86129d6e934abcc4c87b4a8444e73347825622a38673ce3e65087cd53a222309952b4a9fc17d2a9a8558ca4d6612a2ce6a444446569549c3c77923478fe21b115bccd36db)
(br 63
(br 141
(k 8 5 11 0x3fcfab320241841b6d7e951272ddb624edb1d236d552dbfd669d1e63853561a6c7998623c9d6d927598599942526d61b94a4c953616e70d3c195364a8c372bfc5b9c2fb2d8f313a265c2db0f34cdb6bf1c23fdb6c30b7aa85b7facc7d93361a4a9b3bcb46d97e102c35393529aaac3d3630c3d9de36a2495aaa991ca99894b0d0f32a6cd25247fcd429cea4a8c32ce8e26c958ad54fb1122a539434d8790ff549f49a93518d52952aa70a756622444a6c41a643c93ab309da4a0586f5)
(k 8 5 12 0x101202fb09d6186d906fba384556edb2b216e8330e8efb3bcb42ccaaca51579c447dbd44183a49d5bc8db60812dd3adb5992b256c31062b2ef61bec10d322cd354ab6c30d1216edb1b695acd2a1436196d37158888329695acc91a2209da1caeb2c3187017a8c324adb0256967b4dbeca29392ab5988cac52d863fdf612a1868d9ad2db70124a52ca5b0e462a49b0c347cfdf618749292acd2d459594b4acacbec9590223c7dacb0e871549c3c4b44a8812fa4de621e40a4c4092d3d5669d6189928670accc3958c3143111a19b4328f547a05870f4d91922249893a693a8f12b79a8643cacd252d093a6c451ebf141254ee234952d899a688f91e554ee734eadc43c9c8ffa490f2366a5528646c55260773491580adc05b9a9de930f4e9013bd394b486a1e5fa4c5fc452ab324e3a5190861dd3b492331187a6db733))
(br 135
(br 45
(k 8 5 11 0x53adc3e9034cd1e4cd6edb0b73b846adca19ec9a89a9de76db4e86da0c8894e7b4aacc445de3bcda2cc206de87266834eb0c29d43419152b3330deff59923385018184ee2240d126721c8d95c3c8fa0af2936a9c7784462a7d598ef369033361a6c46870b6d2a72872c35373d63a1cb4d0db95cd62238430e8a3e88117e6d2acd440bd6325145652b391eb190a91868946cd6021b6495f63edeb613a4889453ec46b0d11a18c34466b490e16d9f62571136c95bed0238440a6d87598a8b72332b2028ca46c325654a32495c2db12570bee5293)
(k 8 5 13 0x137351392751ec3063405362669b598819239da5215d3a4a44092995a254e48c225ca2262b3b11a112812ce532b499ec24e4a25f11958b30a5cd676a1b96020f5a5b9449ace2a394434fab31de6d99a6d8620c4a906b713325695889350cb3b266418839da74eeb31864d606194194da890ca7d2564462aef21893c54479663bc86456767724611a3bd2b6312ab38ac4503ad8b327423cc63a51977846a76927726a4d51da6c0ca4a6a4ae9b1199a6c1de6a1563246446a25861dc3ba741bcaa6d061288524444ecd4aa954da4db667))
(k 8 5 11 0x36c6dd6cf51f63ee026d13e2fc0dd37116dccc7d8f5808fb404da3fc26e6ae113226c83adca4b846f2d27e4bcff1bc444d8e161bd6671b1ea8e9599c91d0ff59cd68e14e4f9d46dc963e089a551f9cc746dc94ad8936d89f0931c29f8c96c619d68f3523a126bf30e6a1fea71269fa383853e7b126db8fdecda2fc619d47097e3856661cec4657e2247308d498e6c347b6c36d275f9373d51e1eb355744091e5b9da6e6703))))
(br 78
(br 91
(k 8 5 13 0xf330c749866b09cc7d7e2e472877749a49ca5b1386b6c3d89b79899c35b61ec0f7256cb0cf307924689a4a9ccb61adb1422e586fb3fc9c6d8509ed8621a4a9ed663fd361332e65a7a8f6db1b2478db2db0c3661a1b30da686549cb91eaff92accfe0ff2526680b6c8a859b3d3386a0f2d10761a8441d8659b646d8479fd861fd32f539c6c1370d09b92bd48aa4a454f6b90b0c9486cecf6405ff1b5989b1722e4872324a1ee6ab326a3a499c548a7302d9dd673b136998929fd6639a85b61ec991c2266b2494fba4939232196028a99e76930814388aa4c49cda674da840fe7b2066a11eb7ac71b92b640ca7f59880cd53216540b664af561c3c0f2934f87f25a99285b6eb)
(br 97
(k 7 5 10 0x26d03093a0725408819fc49606ff07f40e4a813dbcc6d8d9256f5928f5266e18d87facc933647084d64ab387bd4e619e671c2930e136a1e061f46c8e4252db3ea4c49a0cfe990f53f8252998d96192894c6c253358dc94b2f524b03728e12664a5477090309a96532f53fc6c818f540cfe2c6932cb1587c95b68f)
(k 8 5 13 0xf31fc498e1265f639493c9492cd4f70329aeb075c7cce1fe6cc940d2eb43eb31574886cd48fc9532b30e61cd568190f0fe5313626cf61b2a933aac3bcd98d893c94fe4942e64a4b4f67f7f87f05b95a32812568c9bc8ca9a49d72364aa4a4c27b87acdd249446ce6ab12b0db3bc366a1b3031530f9290f7a88190f6dc9443e6a2ac8d92c6ce6b34c854a4e53ca921adb3fa6d1ecf24a3fd36938969d48fc96061034092549bcc93a061dceadb3f87c8fe266a94dc0c3fe3612b3381bcc3a501818cf27f0312581c3d520ab013d481a1ae921e594f581c94fedb4784983a86b2e64a7a8ee831ea936d9fd32bf)))
(br 84
(k 8 5 12 0x2dc4cd1edb16e6d8db878772449b133969b2e91fe3d47accdb68f1336dade367311b3a56606d35adc4a892974b796c6de64b4879a4132958dbd5b67f1322649b7f9011066b25a3ca6c3fd365509b2ea55257988f9014dba43ccd68da6446e429a91b4a9453a6668f6dc0c9692d4c82465a6c877365324ac4c9dc5352147933484ef0733c6d5643c11ee9999f72d47db643c6c8f23b8ff364e71b04961e1be36774692ab71221fc254ff0f6c84cc6c4ca330f3bba56623a0d639afc3fd964a8f24648cfa464e60ee48ce7258dace06cf)
(br 72
(br 117
(k 5 5 9 0x4d606a708f55846a36753a440cea8f539347491f4bce932887ba62a9321a5363249e2af3)
(br 108
(k 7 5 10 0x4fa4cab0e60f62ce4f2581bcc47877a571b5591525453ba49959b3c5590f11f038c874accfebf10f598b329cca11eab3a8a6a9caa29af30e94eecb251d6321e686d1443d03154694521f152221f311968f3246ad9ac1dc8193bee7f2510d2064a8a881a1c6cfe18c87a349f93f46e06e924a1dc7f9f859a066531817f6992c0dd2991f692a323a8653ba3e6ac3)
(k 8 5 11 0x81a4c20d1b818fedb27cab1b63a499888c9dd2db27e4451f034d90323e05399c451e24dd2db3fafc41c83a22738d887a6c1fe368f25a4dc7f88a6447c3fc466a1fe5ae96d91181b3c8784133d364690351c24e1f2f1363b83fd367796892d3492cd6071b13626ccaa389ba9c3ccac7721a1fe6e9b99c453214e4b5ff1b13f24c8d8893f24c27e5bac9fe75969fc93913969019aa4b03748731d24f1f69a9dc899379990d8d89bcd5b60c7374dc4446cfba69014d9259ac0c318ff11b7d9fcee26c584bf80cd49ba031b26b25819d51ec3)))
(k 7 5 12 0xf6a11d2951457cb0c25a9961bec0fa454cbcc142b7a58953a6560f6932644ccad8633c24a8147932c37dc3c14992cd58608f8c97f373c861ba4f308f8c892a3e6a22213f5f92c9c4ccd6b66b19e0f553c95860dac34cbee7f0313eeb0fa1551507b40b0d1a33d422fc3e8eec34c8e92fd2b1b))))))))
(br 97
(br 114
(br 136
(br 70
(k 8 5 12 0xa34ec558891ed3f5dbd423e7e236a3a393f34ca3db41fe9a4ca46671325611b4b9256989ca5e263fad91b12e699dc46deb291351dd0626c959fe6e26c899dda7334c91b14e8a86799a440d68147a8d56ff02ca1d1e4ad1d24d1229c89a6e95d4489a361eca359e5626f6f15195d669a87097479662ceb224448a9e7f3ba644c92624d133ba389b28c51a3c9f93f358fc48cb38e83b965229913637cee67031121222dd460b37549d26761594c9232799a530f)
(br 54
(k 8 5 14 0x3dbe52ea7067a5292c3c67cdd2e5b8494b6f951a6c25d4e40cff4dba434e3a4ac95c3c879673b0a332a1d2634c32887c9d4e7b4b88e8b2a1c9b3710e28d9f6109b494d9e434c1be069b9d91b6782b3494dc3d470ee2430f4db3cf63bd1b2567492b77b3c998e91e44d67a6d46910873bcb20f633bbd224b8ff46c46e8f030d64391d3d9254352665122698d34981fe663f1a92510e49c75292ccad4e34c69ba448929438d34999536990976792933c94cdc87338439fe9b1fe81a5c8e26e95a9c1a6524a50e9b6089b096cd487d0cfe9726a7fb4c4384b4738d9fd2f1d4c821d373f90f4353633ca1aaddf1d21e3bd9e44cef55a443bc4399e77c0c4ee870f8e9033bc50e770f4891d4689)
(k 8 5 12 0x7e7910e19d0fa68677aa24125879593d667793c86344a6c818819ce661ea6787a644394e4c95d94826d32ff9983da4c4fdde3da6cfed30cf938cf4d84db051246c95ab72912b3d87b67c0c298c11ed0e4ae53133f899079acc544ee6e0bf34cd65653d0f2987a5c21eef3d83d6527b4d88f1432d91e3d0c66787af91eb294083b899d85f243d130ee99ac8ef23c3fe6f339cc7421e9ba190f77bd4f23bc4399e4e5df0326a77c3c438877790205b1bc0c546870f319ec50cc643dde48d0f2533723687d0cf6f544a8c5188f929357f881cd5de13551c3e2a12d81a3c898ef81a8c8193251cec498b3298abc0cd34c90d225472b1324d499b393744e771ba3887a6e69a6469a8cac834e5a34dd36125b590e974206a1da5d218c81892c0ed2e959cd44792b9a92309b479e64e146d349e264952387d366691)))
(br 129
(k 8 5 12 0x3fc6c479220ee918da649c91b47a8c1459290dafa3d1a1eb252722243a9dea2a30ee5451e993f87f1d2245328f21a92c3d3627e5fcf428d1e26451ae44e9733392c3e6adb2726992b26cd38d8a32668f11eb933c238f54688f4da644d8f634c974c8b79234ca459f1b16f34e7b4192bfc11f2792be4929272e451e5b1b4b8ef0ee7f28e234fe8721e19cea2ccda678ff33c3a9fe36974c8630c69b136f909ea1cfeb909ba99de791121f7479ac6c438ef25a634493b3fc43bbcf233c631125b29e6783cc8dde87369472667dd3d1328e7f8896796ca8a8e8746ce5462648949c4c84498cb6224209133d43a6c47912939d42093329b2b1273944a35831d)
(br 135
(k 7 5 11 0x1364ba64225354b86b4db04cf09b5192f46c19f4391a5f1549467932164cf0590e69d13733b4a664b357f8c10bc9754660a241067f28cae4cd1a2dca312e6533c22547331fa663af51b65387923cba25e4f6529907d9b5324f572a35b9353fd1d4549197f2912b9484d9a45ca8db7490998ebd64a29d2b26c36d1d33a2419cf29592944a358293)
(br 127
(k 8 5 12 0x13303ba529369adc6d9364a494bed2ec11b62534348c9192997d2c495b630492a6ddf337a9231b7294983fd2455a53251ea92ccc9996f2f3ba8c4b8f24492f4acee13f1de92cccb625d67291669949895a5ca1a5a3ee5e45646252b712997a36961fc9b099bd89b2ba5e6505d92a828d99a8deb1d1d257cee9592e05f9cd5c276ae7f112226528d51860ccc11f336d89159d0c4e4ee24a774cb4e5b130cf4d869a8d124886726c4dadc4896ed33a87f2dd6d2451a33c4d52e7f58c4c87f4887f4bacc34d224484f0f2b34d96c9584c9943acd5361728924422a65a60ea9b14f998453fa656e779688ed0c23e933511e6091371146ab12da193db483fa661fc9712e678eda66a990691653a26c599fd6e29e575189b13aad9fc4b8654d8972748d3fcd423546b74cca5eb1b)
(k 7 5 11 0xa3099a8d271d1823052e4dc3b9fd4623497c9e1a7c849ae5291297ac6c94b0408f2ee974749c363afb0bf1333f17651d2e7d84bcbdb68d132ef3b84cb4ca6a524a4fe2527f4cb6e5a1f3330afc94ca598f9a8d5c3eeae2751e60cfc23d7611247aeca327623e7e4cebf0d8ea344cdd225e11b4d9cd5c3a6670d51bbd2713)))))
(br 129
(br 146
(br 78
(k 8 5 12 0x1f4464b6cb1023d47a94d667f0fe778ef50a8c8f0b921f5f4781ecf5afa3cfe1e5394d8694e4b910f4cd1e1f4b20bf3fa3d72751721ac9ca3cfe999ab6c26e76678cf40849a4424d7ed31193e9fd3244ccf5189b47be41fe422fe3229b2706799c65f2a0bcca08792043694536505e624c49afc4bacd322343ca6c1b6655c9fd462365190f9ab6d1e21e4b87d519343d469b292f3f23d9e0ea9b14626d1f3544e66ff)
(br 72
(k 8 5 15 0x991198da8c748b932a326784ed36356c91919493b64f22e4e923d191de47aec438878793b47b647788f25e4ecf2a867067409f42644d99ccb9a89923c4d99d194b994938994d9de21c59a6c4ec9b33a5cca6d13bb493bbf887918cf47996559f9199693f27e651b47489d9eea61dc4c8de3a4ce6d1a97915d77a64cb3d69c443e8afa6d964657e0ab27678a79334dea7191394459f279687da5c33db221c9e0e7110e643cd5233b92d1d4c68f26acb9f87d1fc4d493111359dd7e6ca65a6f912e2d8da25d662c6d919e96a5c96c643fb4e2233cbf12e1559ed929e29f411f64f1b07f4d87d93cfd02f31358d9191358d995724649ac6d4611b5f84cc6d366d1133d9234d9538d9dda626a5b236a3679354b666ff)
(br 81
(k 8 5 11 0x7ca36814cc3b8f50b24099d1a0ee36cc6b91731d3ad4448c49a063223a759a849d7d230fa18c9e81a893723a9b09636d90811518c9d63a3a488964476be7f8ff398ff2dcccfac126a7f87d49d9e0879cc75823fc4459f27968ff06b4dce92287f5cc440b66b748bb3286d98d73352360c6b93ac76a26d0f936e76464f98e9613040879edd4ff193be4615f576468dcf5fe23b5b25c7ccdc9ea363ce5b4f2222333d103518ec3c9b8cba891a1dd374d80fa6b9ba6e66ff2220bb2388791d463aefa988f3fc3ebe43fd363fc93328ef1de9343c767279)
(br 75
(k 8 5 12 0x297cb643da6a29da6490e924e7e338cf0b66710e932a82d955828108ea9c889ff0f10e4784094c7b799fe7a3e40f75d5cc448caa226449a1e8b1d6c88f3cc9cbe44d8b9bbc446095f478bf23e76db136ff999e43d66a29b4f8882ab3dfe598631edb64451d16c5ca1f3d0b60b6b97f82dbcd02cf0464f33f4da0e3fd73333388cc753b49a347c8793a496be49e3fc2b621a8f4d99e6adb3485f9542fc6ea0bfdea4d49a9f67723260b6c102f323e322668f7c9563a7509b438a1678873e60e36c9fc45d2444339a62fdb64cdff352674526a1ec7f4cccf8891b1fc7b7fae41266543c75322cc5b09997536474ce812663f84aea32767c442e4d38885b8ebfde66d)
(k 8 5 13 0xfa1d4f53b84dea27d36a6410f1d3c83d533232ccfa23c9a93f919dcea47479c6c88a3a4763679222798f38ecfcda9b03dd4cf211e264db1da88512a236a667e9314221c2d949368ca6b4d848cda995388e9b47b1333949844532870de2fc6f36a6c23a6d5fa4db21e6671d2930e9368524daf33ca6ca291d2e4da990f3474da3a5261f4228ea7711d4dcfa6d4cb64fed301e63a8d4d92610e8d1d4234aa2063a798789aa6c4ee931110e1e4359cc74da0e6a70399f51a9319632cf227649c9dc8e9a4363a48c639a9f4247619ba34ce9b0634d9199b8319d4d24de72234cb26a53e1adb39a3e66c10ef23e763048f4383bc7b3aa3d4221ca686d306667d08d1e4439f442552324e4f20ead91e51f1d3e536bb)))))
(br 154
(br 78
(k 7 5 11 0x10ef94e4811763847ca859e33c67d36362573333cef0873e88732aee72a307d2cc34b84dba690f0fe4350f3f9cb2c9c88da1e7d5d8db2c8ff8cb04599237797e53c4bc9c2fcdb2b878871c2acc1c3fcf643c6c9a1cc2cd1a9708d9643be466b36a1c8d9fe7e99232608658a7ccc2c9330187c8c65c844dca4bd68e9ec6db68f)
(br 96
(k 8 5 12 0x5513f49870a4c8cd76663d507519f4385261f5326d13223480a1c9936924474aa222469eaa31ea7f9de4cc7fd25371996cfa434ff1393ec44ca29c378b69b06f5a512e1086acdc21f48a9921a46d3d88a3a8736d448c874a6d47ab886a3a6d0c65da6c3d666971330a7575d88ea32bb05b5dccd2f4f379190da890bbabc444ccce21d3788a65de36c80a648d0de4b52e7accc46818db6653ea8d1f3b09bbfd460df1d27e3bd32ff5389fbfc8ea9d2e2031d23aa6ccc386368e81ea247a93b4b96632a3479d44f491c044767a18e0275ba88ca0440a4c599333186b26c7fa254e4999c8e9190cf4f9ea6680a5caa07d31a8c264ca9b08a93111318e1499bc3a88e98c3199532a713d88a468ea1cdb0f)
(br 81
(k 8 5 12 0x7f25680c3c46cec3191d6c90126f7f248f927ae1839273fdd27507d1d4c68684dcda3fdd27d09a6588847cec23cfa32ce4959966dc3433cda172749b4cb1193836b3c6cb2ce908f83be6464e4b09d4f58ed446786319db641dea2653b10e489327708f3e8991243e63329595343199e6712131c1c28f196dba4ea4e49ca0e9098cff0a6474f93291110e3aba5767f36cb43866e08d6d9d4a3942e103ab6e6f6f47897122464fb2314b95921839b59e4ac8c96ca993d4cbd5ff1b)
(br 75
(k 8 5 14 0x2e44da042c90f9d90e8d3065361e43e7633d0265272077339b572091498dad31a76b0e61fed33694c69a766d99c43c67a6e6d5c9ecca990aa4ec993384d89936e5a3713626d7e4ce5b3b32a3c11e48d34872a88708f9d9dcca21c24d0e99368871724513211255266a3a469a24c7b439942eaa299921a39d5f251c51e32909dc909b5c30712b3a8339d428f3f4cceb196d836a1c6588ba49f8da4dc5ccfc24532ff9e89fc6424633574859e12b3abfccf4865a4743abfc4c9fc3a8914091d4cb3d7f1b)
(k 8 5 12 0x7fba487b2c7f8ea535f27492b26f5b3a495cf433e5626495cf61e33c8f9d99622671378890d9189b0754dba44f4cecb8ccfc137119d8ff3ac6c538ee204ca3a4ea136673a4234ca4ac49a34ab11a894d264b08630da9b33b2c26f2788ba67e119ab9514f67f234dc4cafe367f1c227b3b3fe222fc8ca7a8dcec3fe36754c821ed65f89b9fcedd20c7371371fe458da64e93fb4c8894202050e9b32be44893b21d1b1113f91875409370ea6150c6d1e0b69b1363fa1c4d89b439b449b6dd2bb)))))
(br 122
(k 7 5 13 0x46c8dcb412f4747c84205969591b96bfc8c9191c32106d9d63238642794b546232994e8a32060e27628e9b19242121479669da3b86361c32d28e2ae6f99a9b1960c8ca789da42894b94d53db212144b84ff5193253440a6c992c21b33d4aeea4863696a8d964cce1037ab3338ca05831d)
(br 162
(k 8 5 13 0x3e4e109770849d344d9474b90e6d7c9ec7fba41f63a4d922cb08ed449b3f87f3fc40a9da65454738440c7433e8e3fd398e9b52ef315134c4bcfde64364e0a397676f31a7139693312b51851a3c7fa389709b4ba3e76f3095a8d0facbfca385d9d93f318cf938bb998792566307b3ca5c698972eab09e4ba7f1364889b4b44f4ba3de665be6323e4439d27f1d2d309b479d2bb1f23e4f22caa6c66a23a483a6e5aa3918ef11a8f1dc791464b83fa5d661b426c59cacf2f92573fac901175024adfef30924d8f951b2e3a65)
(k 8 5 14 0x5d18269c8c79a4e23cbb11e9d14ecf91877c8e830d09d136f37c8e90995ca8c8d8ee274e940a46461ec2da8c4e840c3d466b26c518775c8a69dc47a0523239d870a3c197477c98c7487908dd1c6a8f518e95d88f60b6c748a6b2ce948a066e1329d1823053b3d99c6423c47dacb919e79d64ba12e890ff44a6c2268e3ccba33e46990ff44b04da3e4608baf320e25c5d7988cb05c3471464c99f2312eb1bfcee0ffb0b2c3fcfe70c6c4dba5b72d1fe8d8d31e6970791029b8c8f69a19cef2321e69a8f05b3c9a65da6c448f91b5e6972e8cb4c847d1caccf447c0440c65831d)))))
(br 119
(br 81
(br 122
(k 6 5 8 0x97d2c1ec744a65e0ff43919250f2c199c544a43ca345593e569192948e4311115132539133d8887d47666444439e48885b9268935966470f)
(k 8 5 13 0x7508736826c26e6723a79f64a4bd271220db4f0db272dccceb0d0929d6460f3257d892ccdff1525e2de4a7492b2470d10e4489d9cc3c878da3ec942765249494b6dff15229293ec7f91d94b4c34e3a28f137c9ff33122266a1d463a23db70f12587892c5519232997f919227257c86d10f36a645b1253cd363a16ca1bfc5152595c3e535732a4c4cda63a49b8f4ea4744a5ff550876989d95c9626484274fb391338e91d949d499a53258784751292c3c448ab17255d865e4a64aff8aa8444929498ab21cee469231568921c9599e55d8c4ddf6d336843904113150f32b43ae4306b28d086c9ea2ae88d2249399f238a8434db2712f43c7a20493a1e991a68736cd44388787c548e7d229290cf95c9c36e3a9587f49e530f25233e4f2526e1e43cae61e678469045466e7d94c54cb11))
(br 105
(k 6 5 12 0x126ff1268c848df2772862725126e9232c1157256bb0997da567f09dce4f62729932a466a0791f536c12561f491a46ba0ee3f8fa5312b49d0cda9949ca3c864a09b3f9ec26e6e55bfe2b11)
(k 8 5 14 0xf51b67aa3c3f9291f51e24c499423d47aa86967b1299d892a4e46236669b099cd5c2485f21c33327292a4e4626c32ce5259496d6f0f2223d666194226af291251373599bd43e83e91a4f057949b4ce4ec27b299a86d9599ede2526d135948da7d3f895a1c7d836c8cb729539354cc461ec10938688c8e13fa4ca10fe86d444890d6da7626126e11136dca47a8f31d8791d4bc4943e4f27724245539449b52649490c7492be5431313a475ea12570cd4f9089368754567e07b31a24f31d0894789b3a81da3e7226e4b295087909cca4caf912594a044d8832247e6d49c3d6e24dd24344d5eb0f2927aa75823ec3067a2849b94c3c4a5264513f4a52619c7da1e554d8e948c941ee1f1525612286c94f59f8ab26efb8a87add460ced154a61e8d06119e7f24449652c17d87f7a824ea27b2768f879f622bb)))
(br 109
(br 135
(br 73
(k 8 5 11 0x111222518acb843facd827d11259a3460946444929451a4449597f290b32fd1994c54564889827d948564d29d4ccd4fe450bb9488cc94949337f8bfaba751e257392523ec9596102206ab292234923a226524a6be4752b709498cd141e49ec669a2be9b466524adc32507d0da891f87d0da8970cd582551061e4e14c8795d81644a672671fe6acb1367fa522c7292666b254e88909d3fcd432f0e23c81ba87f203393cc654665)
(br 101
(k 8 5 11 0x135434a58650ca7d21a660cb4d3fa6c1c2890ca3aa6cce1c226c454eae1b7a2422ae13aa3cae1e44689b9b5361d44094532e1c3cce512670ea9b88ac351a8f9988e94d46c649a9943c8413a8ca9b22a4a51d32a244492599a5226c49e8a2036f9a994516532ba689b909f4fea31664ed350f23fe524f0f21f47936ccd362049b5b88d1595b8b0c55c2652764947999a6d1e1593862a92c8c4f64a455c21f4959234352bac9d4b24ad33351c22c8594c847c4c9a8659cd644d5820b27d92d3cae5ad1393ca4fe9d)
(k 8 5 12 0x630890b331ccd2e9911e5dadc29329aa95917194d5e2a202971f49e87d8691b9ba3c1375780a0e6ac122a4a4b7cec59cce6a0ca434ecda2cd4d3f93526b3b115408899a99407f4d9567a26c9a8bf3f996527b136534fe46a3d2e2245c93507f273e9149a848cd67a1f49ec567626a939f652655184497211cc13e87b1ac4b8fb2909728e573332cd41f4da172a3aec9533110e19788f9983a9ec4da3d3a1f44064294a3a1323193c5f4ce5e2671d40494cae367511e1f667255182532b7083aa4ae14ba8c405128f24a4a5250aa2f9e90144add76a1)))
(br 127
(k 8 5 12 0x991295065a26c46a762a272938e87d26c9988b042649e8f5099132597aa0d1e7f4ec6c3289d4786d12560c55114d87aa268ed944b626e925ac13a8969fc494f546c453210c810ca479fc225828ed043d4fe2532d749827525a4688d888f51ea7f8ca667e2444b6ea7f1822363a1225b2845fbd66b8309d3fca47a877444f53fa6636970ce4a5ea29e324de2a52eae252f51023bc55119991913a445eb332f265929132949e5ea3d52f1b3f91525628915af9d44b8f58c87ac6c7aa6f3388a651aa3)
(k 8 5 10 0x2672f16f011279290d4988dc04f94e9fc4bc3fba68a4bd0d0fee98a95f4bd3f928b722a385268f4e92d041cfd6ef950aec24d1a30448a2b1b8c89babe8d097a666624a998db8488c9e1a14247cfc32c45f297032adccb0ee1dd36c13f895dd44887f36a652928ea0c4c8892960c5497897cb61a4543b9fd83274b83aa6b2f2564765e4d6030d08d9bc54286793a9371332f8889ba341de467f8ad5c4b432b2cfe494cb8ac9d46fb)))
(br 124
(br 135
(k 8 5 12 0xce97142bb0b9284cea319605b93c46a27d0e1838873856e9d09719e914d8fa4789d12e1029d499ee0e13650aec70a756e0f69165826ca15baee8a550e10feb328c8688740aed6e1c3591473b09b9da6428d0e81839436c92b1265911e910c618c31a04f60c65547a5c1f4c626c8f33a8e221265913d9592b2ca444783ecacc61fc94caccea365894a567b0f6106790bb3f5baec5b87f95a8c948fe1fc4d8fe819592b2527931b2e8a65127266520c6a31773f1c21ee569d9a9290f6556521ee429b6c93506d4d9fc1b5361fc9e4a51350cc61c3290db3595a8d9675)
(br 131
(k 8 5 12 0x9a9339285bc95b29d13609b50cac631023e895c9542470899986350aad9e1e40fb294cd3677075196a23ec45968759998d1ea325a518fb26b2b2c9351fe329de523847da3224afb24aa170cfe8e0fb92cfd2624f2b1211fe753baac379fe9b99a5c51847a4c2a8a33c88f48855246913a9de324ac1b33f3292327643994ee8f4d84ccaa8f049995073f5baec264911063e8fe7e264264919fa0c439467d6c820cba3ecfd42122650a33a865a2b642dcbe4a5fea10bf43a4d0226c99cb4ab09721d3225c3ea647f3f25a266aa26c51d7e9110e4d9f64ad916e2dcbe44c26e672307b26caea389b99c95fea109b4c92b5f8bb0ff92a667e9336844d225b9bc1323d8992aeaf5b9189b99bfc7d8574d850aed6e1372512299cb44a6b745070c9450d14f24f4ccfceed3)
(br 137
(k 8 5 11 0x4a5273641fe7e5d15151b2c3f93f4b84ac3ebfea2a365d54698a13cccb368f31fe2656e25ca892b4b9fde6d90a314d9faed6e930ff0fe99d4546cb32d143f8bf8c895ccdfe4ac9592f532864e1b46ca741233d708934463219421cca792849d5baec888d93f8bfa382e5f67f14249b8532176654e49d47a5e7e4cc3f90e20c4ca1d6f3f0d93f9472b0d93f97e2fe4e9f98c93848bfd461ed1109691841cfe227f222ff4c8a10bf3c84521cda995b9dda725)
(k 8 5 15 0x12f3f09fa5e8f2d32c12f3f1475f899136a3cee7ed30d325caa5c94d165a394d22595470a3acb3f4b52e51d46cf09b4ba5a7f3696134c4799ea33ec9e4b112564dcbba5857e5737698cb1224ac7d6cc967e28c4788f519dc5245189d479f64ad99389b9fc5baec2649298e6ed3132099a1c94ca5d83fa8e4dc94928fe9969cfe22fb13f4b9371292066e1033799a6c4dc3bca4cab75184dd32b70aa28cabcf4da27e2fd326d49c95a634c518ab69c944ad9e4acee26e4dd2ceacb8c93f12d9a93d1a73f92966994ac4ac69a6c4db3cab92cce22ff))))
(br 89
(br 135
(k 8 5 11 0x1ec3d4facb246456571107932a6c9286d27608f2b1e4f7150c69d831cd5326588a440f311958f50cb111ea8d8da5c9a88ad649c8fb3565816c6a7f266462372908ccd59e94894c948ca53359cb2c49467cd5964645fcd5ea997fa749993246c195972b948a5919233359d9542327f49932cb06799a6af58e81e93b8aa04929b42669b3e849d367d8a9eb491ea368671b5324684d99c499367f3ecd418e6a499350ca6d4d894a6c23652456ea933f88d4bcae22c1)
(k 8 5 11 0x8d55dec55a2b0d25629295c544d92f253f84b8b713a8ec862a7f80c9c4b42fdc29792886a74445062fd364e9fc1c25d5f93b17f119fa5e2b1b0b73853a2230d0d949de69d3f915147929823642366d4c9963a51c46a5b3f79c3449c468fe2352786cfe4b114bc4c26d1313a959251d295c75114dca582234b716e992522dc4fd2991b2e4a7f13a3d53206944d3a247674dca4fec18d895a644951d44536c125228b2b6092b3d53226c47432c45367f79cfc54c95d1e322053524a8d25a6511979975d245440a2729608f54cc6d2eff))
(br 59
(br 121
(k 7 5 9 0x8acfcfe9b1c21c24ccff47af8e12669b25a4cd367fa78acc544b68ee126c8ca065ea308988f70afc45632465c32da39195251116d4ed064b657479991d4ad592228d2221d490c56b29b2765265a455214b6b2e19fa5c1fe9e4852d4eca4a225bcce7ed3)
(k 8 5 13 0x8d0ea36a6c5189728c51a1cda1f42352e69a449913234cfad910623656699164a4cc36a5c34cfaa310e9da444888f25c43a45b32532c4434c24ce7330d39f9b5821572f0ab8da3d460c197ccc93147ac9273b4bb849c9b209351897468974c9b45b8bb11a979f9a74532925092d451a1ed6e25da66d3a82ec4c9fe7e2eca35b896a64ab938b749da7258884bccc99b042fe771b49c0fe9960892a4d76265222ac5fc6c92a3c4b532c14bcfc0a35bccd3216ea316f33a093faccbdc31324a126b71c25bc84d95d83a8e147c8411a999f9a6d94b88e9c3472729b32c6c9233e8ca51d263848dc752e8f2dc12f3f2286ccd44b9d65a993f8cb13292cb4a4c6c698265b33532c45221371d075a3b84196227f11e11e653063b5f1278e8d94d88d9d5c24748dc4444977233fd3c49dc2264656088ecd46ca6cb726ae18dcbd46fb))
(k 7 5 10 0x8788ccd5254eb2c3f9d223443a6d46d92327490f34d0e464c16594b4fc5f96f2529a21c7592c3db31d1334b93f7d9d241c1fc9125cdb3f6c85bcfc5b8fa6d0d941ccf36cd48a0cfa8b64999224ce3224df73532c4413b156995912f8ab4d194b8545472588996f3))))))))
(br 121
(br 146
(br 84
(br 95
(k 8 5 12 0x90a0c41883698d30b31ccbb658da5c968db81a6c1ccba910819dd0211e4534a7451cf741869968db0978e923658f8125074736d5e25c9104b4b906810fe476661069f8fb6e066508723e1226b819031ee81accab3b8d4da20657d144dccc51491599dc598912dd1d3b8489de5a2463e36e068332a6411e23cbaff2a907266ff194a088fa387fc6d9e5b0992e92b7f9de5a28e7fb4c9099e3bbde763dcd38f8b310e4189f26ce61dccf2da0447d338ebfc8f8731339fa7d9edb8191f1231b07755d1c81b6d5e7d)
(br 103
(br 62
(k 8 5 12 0x9b2366c9fc3e5366cbdc2334d91c0c29b2381a8c27f030ba736581fe7f03598f904b47c0d474b1f61fe8e1fc6321a4ea6e461367f6dabc28e3e14d8cc8e060b37ba0ecb07f358e61aca8c6d4703a583fd1c1fca7230818dcfedb57a3451cfe15c9f9fe4618d2b53818e46af02ecfd29476467f4f81cd1a7f29c1fcd69f6d848d223babc534ff3321a15ca64c9cd3614d839477cb646d9227b891cadb25d48f91f91cb4d7035191c7f9333fe065351d15e8ebec99946ff14111f3fa5c0ea240e4e5b)
(k 7 5 11 0x4fc3ec2d93b233fa7c4e91d0b64cd151a16d22af05ba9665399f65191d1a43fa3a6505381d3c81933196da3c3fd2251453e074d4091b122328db4ba0495a1cda32c2374d48c0c8746a9c32832a454640c8d438fe1032aa34474917b86781a64eeb30a71197c94caa122f70bab2a5c2996c6a0aa694e88c8fedb29a8113ba6d147f8ff539f6910d93fc74ca9b))
(br 101
(br 87
(k 7 5 12 0xfcfe9b05d7da3ca39b29928e3ee46910fb1277d9fcd29d048c548aa3f450feba1cc299dcaa10d539fc830f90fe2dd246a514914c9de8e8d23e2b847d225b6c8991562d85b32a3c1f8af8fe962d9fe8e0d2431b2570ba7f0a715caaa38a3c34b620d22206573fa349fbee46484fb28e95c4c90c0db67d)
(br 63
(k 8 5 12 0x5361a6dd1441e8b2d2328fd444f883d34f3030a9933af9adb61e502a3c9c2a281cddfe1367d16713afbdc818409b4409b62ba693e8fd36102532468e9b4534d214c7fa0c8a10cd92e9f53e11426ca66549cfc2ce264366e2a72d8191d2074f9987dd24475b7039389b12653c9b24cca435137089b8e94c44c364ca69b0bee7f6507b9048a29c9fa446a11e454e88cd1c20be449d06e1474da14f9f93e20d269121a29e9f81a9c28f3f93becca16469206db0f7469611dd1e5d1b63dd1a48c774795c359156d89d91a7cfb4b)
(k 7 5 12 0x23ca711f409365bc1c5391a2349b3c849a7c2752647532ff3b91f13c2433b474da4bd269f2caff41899132a725e7fa6c919fe9f0e65591520d3f4b3eb4c2049e1feab1fe9b3e8931cd1f256544e6ff5383eaac3e93c8ea563ebfcee3651d26e9122636c5590d4c9dc734b47bdc5389123a9b28291a9dfe1f44e9dc830774093347d065b4f83b9072d2ea2d93a69474a2a824fe3a91d2d1f03)))
(k 5 5 6 0x47c538fb4f8f94c8ff2bc9f9ff1d469073fc7da7cda83))))
(br 105
(br 79
(k 8 5 14 0x2ba2647629d267922253919ae91109ca4e1a616235d99a3e9108fc45061a488cccf21744fe231d2baff3f9111365b13b14f3788be447e230d489d4869fe499069d1f27f887888830ef233fca2445233fc9d1fe4d88753a465a0ee551b24529d266d0fb8a83f9b4918887da4cff23e48c46ba4449993679207393e4aa247030e9488fe1fd0649c9b3cc45b27d0ff4e89ba849e9f6a7498fb0732da426d1f2d941adc21d3a40cff1330cb1f9dc4522206246235d4c90354c99923111ecfabf)
(br 124
(k 8 5 13 0x24c4bd364f17c4354e1e449cfcbe91096438530a21f4f24b15c9fa22874d821e3b3f499fc97895d0cab9fae421c839f90729e4f10750cfcfeb70838184a56f3f0b796d148ec342ea3b0349afc27e7f469474184cc443f88358e23473e897a9f2323347538245072f11d9f9fd2617c93a76a313b49841932939fa5c2a8533a8939ec909f4514f707a3abd7224c990a124e7e44487484fe6d5b8819947520688a640ff473e87b9f4654ca4d7e6307d24c919f82bc8c8ea4cfe27b3f14faea5227f116cc8c9687da2a222c71148d1d5e12f3f29e9f826656630f6246227da3abd72196af08765d3c2769f331f72729613da2a229965cfd6e52c49cec24cba475114ccad7e77)
(k 7 5 11 0x2673f11f5189157ae426c979f83a922bf8fc447b92b5f9392725d9f8ab2fe3e9311f2774f29adc1ed22576223fc7fa4d2e29e9f9fc5267eff1d22b911aeabd960918d8f79dbfc1fc8a1fcba935f91f07ba1bfca710e4443e955fe23a525fe0d50f3f222793f8318578fc8d4ecb09b24c2bae45cbde7624c878eafcdb03)))
(br 87
(br 109
(k 8 5 14 0x48c53a3c28c81c8632b90e1499294dafc0ee8fb861a1dc949e48a0f6b951a645c834c8451e42bf4b870d1c8aa5e7b8bfa3ae419dc2a3478e124ea7194958734791491a3b4d16c2433f4db3c4ad32bf3f9d41dcaa21b472561f77b53954fe1191a9e43b9234553640d4e552962ad4b1bd1e8a3e44b8ab1d1323d94e264ef45678f907b4987b5384994e551195854e79ae9130a63da4e8f455ca3444df23e51a2dd210ee2c9277d9fcd22dc8d5ca74a388a234b653d270c34514e74857e464516e8a5515fa2911a7d745461a49e27473f881a2a9b3e64221a9d1234d933450b27c9234d89b4ea8d9e53c499e491a865b11b272ba51d4651df21574718c8aa8e9390c65721264dc8413303319fc499034d888d448198d4f13a49c7c8d9f3473f94d7e7d)
(br 79
(k 7 5 13 0x4643f89b48be441853938485b28c9a491055a6d22cb96c444d829cad3f6c886a6c48b2e5b2313690adc1330d4853612299115489329b0f283658264f6385272b16e24527215c994499134b4b95ba7420cab88911246f70f6938c89b09b20db248c4443537236791121a90a6c5241fdb32188c9d967d)
(k 8 5 13 0x2235d0b6246465527e5be8b470e63dae49587fa3b3c091af99e7e2442dc64e19689fc7425d4e916783d99d722227b5f9d43da5648c6cc45364452b1219d9217bae495b3e324ac9b444418b6b9939f4488658ab5cd1e8a12ecf4d846d149fc44a28996797323a88b9149969722ad7f47708991332d0fe5ca756e1972b07d8c91a7b14b8c8e18692c8987f8c8913867e0a3a368a7b119a3a46c607b89d1441e8ae11462468b195cc8c4665a0cf4da467e1ed1f93c4446addf224495c64aeb2c5148ca4596cf1729da7e29f5d2b8991231967c460677)))
(br 81
(br 103
(k 8 5 11 0x3dc1f3030c2d93299c268ca991b621c32d444788f41bde068d1f240c993290d1eef93a9194a44cbdc81c6cdb1d20622259b653641c504a740c0c4accf11938b3166d91274ae5b1110219d66479324ac91c6d4f038ca4450a063e43e503037b8f74d86da1a83c7d0313e222db509112cdb24e488b6549819fc4345b13791c6d66445b69ba890713659e5636c57ea259a4c445092d88be44eca6cac8e2d90723d0703938f9166d912b9692ba895d05b6dd46671114d4688e234b64b4a6bdc40a349a2343fa0d1e46c8d9aca7abf2b31c0e327d)
(k 7 5 10 0x47c35c0c7cd1c3c88f1b4ce10c3591c35cdc8f96cfb11222db13e27e264bc19606455b69f3c92f1269126499a066d10327d22479d416d1e1ed3e2673b3665e7d31c64338868617ba1cfa1e423cce750791ee5b479f67644c12b3ec6dfeb336d4249b84184ea284da264ce36c9f3c91f3fe3621b1b438f91214fa7526b7))
(br 75
(br 95
(k 8 5 11 0x94cad1b4cc3a8631d4ba1073b47c0ca387b48865a29fc486920f66d8c886a0681206dbb19031943d9b4b3488329eea0c0e8a9b12624c0b73b89bddf2175661338c95b4ce763fe92756db843d83fe069b46d661fc8727d2246c4ce223fe069b4081acff8186b1ec32a45c33b0b33491d1eeff81a6c4750240e322cdc31b3687f0ff34a6d3a530f64b43dd6703368819726d3191d0f6f91270328adb3f836acc3fa660d7339db6c8d9f24ed1b599fe0ff4721b336d9dc7c84b36a4dc299)
(k 8 5 11 0x23e7b0f670a7c958be232832e8e1465feb308fa0d662ca6d4643e5568d889fe6707b2adf249cab207192221ee8d7fcad674309f90932256b327c81a76321dc2447929acd1a930ee23b2b50a360a195c444b656f9938a71425398c8c92b49e232d04ebfcda464a1256a740d0e061517d9fc07fc0c9b2d9dc6506154166075109085532c0d4f2723a26703a285520e771928a5164e5949ba65458ccb45088ec651e40cf61fca6a3b1941d0db60559f88ca465b1111196c3449e2223a90c466650549223190aa53e054596b6d36cf))
(br 78
(k 8 5 13 0x2dc5cb6c4d8b75cbe44d96e49cb76d84d96f0d33c6c24e9a485b2658cb19e7b09eab0fa9f23e4e2521063bacd22cb09959ae51a2446c9f48f1b64845996e5a509b253094c55b6cb25a23d26bf4dbdc41c919eeb2c348cbe459566ff20e7cc9e5a08393c1db2016dfe911f566455b6f713f20566505136d8afb642de0e8cd3643276587c8595b71ba0c343a4db86c7c8f881256937bc4d7e7f27e469274f88fa4413e7f15da7c6523230db4d8811022aaccfe24f3f4f890b64fb4d1b248c3eb6d1e1fd1a364db1b2814dd05961ec7f8c28d1b27f1279fa7c466461327f6d9274fa3d9e2768f1b6478db23cfa48446dfe49a443692640bdc3a5b640ccca69b1323a486d051e3e479409fd7f03)
(k 8 5 10 0x2ac6587b7ba7c2e83da059ea69f2b3067a04f953839c453e3dd66632223dd660da88a7c23d3ecb236cf81c647c93f1372787d504b6810a74fc8e060837cbdd9e9b07d889110fb3f9083ea7d662973f28489be5ee26c8f0faa5a8a790a729b4340bdc4089f264ea474da53caec44fb510814451e23a6d174446a27d4f89f574439b44768629a04bbabf234dcfe062a727036cfd37111114dacc9588105b95c464e9f0fa0b3230839f951659f53e0cb3f47c0d9e7f)))))))
(br 138
(br 125
(br 159
(k 8 5 12 0xa9102125527f0dba1952222732a87548a5c6c89590894abd1a4443cd652910d2d9594a642af4d929266276972beb294a6d525d1b6b9027eb2a90a8d1d520d92296d51092364bb6f4fc9cfe1b68d0679dc732eaa4286752e943889fd5e1dc888952ec84484ba9324e2751199a7da6cb2964ad232d8495492713e49cac4ad2e5bac891b6d4112e4a8db4dd641fd2e25639a4ca09fd5ea9ab8408f29f06b699369719694a7666c1)
(k 8 5 11 0x16e69c44578af67857b3d534313b175614f82eabc318ee8f1a62bc7f2ea546991db08a4cec2be3b612ea7d964ec8ed857327146a7846e9f4114f8dd1e5a2834909fa4b066625cd304dabc9734eb25d2824ce92c19dc344a4b951816cba972e4235464a53ac19984a5829d1829711a4ccfe5ca8e8e2529093a7f2bc57ae4399465783ba8c28d5e55d5f3b8ac9e6c245a4b064edb0af4d89713e27e9eaf3d8af27d722b22bcfaa329e2974f949290a74a89549d1eb27f0af27e9e5b275832b))
(br 83
(k 8 5 12 0x5944a5eee92369385bcf63f1127a9524e8c9f43dcfe4b87d51a3488a3e4444f5471f15e2bd972fae84b9234bd5f01232b924e48c91a455ecbb19111ee51c8c88c9c328a388c7d66db09214767609590c6e9166c1504608c1a0c6ca38c133cafa7c8e5a2cf4f1493a98270d1cb0d06664654f232a3961a28b0d166628aaf2069e1a6cb0fac1a0d8c2a5ee51893167a2b2da68797c34436662872f197411228ed849214199a2428d6e69cf623210a36085c8d365926b207f6d9245092f166a3b0ae49389351b05ee50d271d65252193a44af0a3af92e21d36cf12e122db2a8b346ae44f91b4385264e8d9fd66c118293b4e232b)
(br 62
(k 8 5 12 0x12320e5d1598eba420f59749833b0bf3b89b6583ba6c9128e763a54907f60ca52a1ccab21c9390e9f88cac48c51ea275136579a615257b3d473b748ab96ccf2e83fb4cb9305c30d1b25087b90d51d649dd24969966c943612e87fa8d821b27f277490eb2e53b4898254475d7d472b88acc13f0750869c1db243496ab36309f699528ec84ba36d0d1b694d8c95a529d74827787a49b25193f2b25fc7da721888698935fa6c17cff6da8c8c92b36eb24acff94a7583330a921a5cc8c939272fb6d5e2cdb2524d920e47e76a90d31b68d2f84fa444897d67610db5788da267754896a76a959afcba09f32e4e2fda72103f99d222e546b319607f65c9d3f078889b21c57c4ca4cec2c2a98987f28e92b30a917f492763edb23e235a60775fccca28fe57c8c2be46525033b54c358341)
(k 6 5 9 0x1290911365fa5e23211236989127632136cb137491221a749b18d34653a77748811d2952329d60c3424632514a2d85497483cafc9d609fe4fc4bd0c48d249ed8c2fd2e51c8622db))))
(br 74
(br 125
(k 8 5 12 0x23a0831fd2794abe0f2126e99c34839072744f64227a5bc860f273f87f2dd1d435a649d11222839fc88911aac84175559082e9de2623622d91239087327e4fdb6399fc6ca6626234244ff3f88cf55ecb09d2a5361969d024db5371b3f90d2424dc442a91e1363bdb48f86cfc54c6d2e21b2346c9d2525bc8446cba7f03fd0cba5ba0c838d94c92d3646c8653f914549294dc84ba7357b3c25d47889114b6b232e3a4742f8ee9d14e4f9cc2a48d88a493ba5e6646c54a749490d14986a4e6ed33684916e8e91d0be1b53f3386b4c1dc6b4da5c8d92ba7889cf67e44c49c06aeaf2d889cb49489ecfd27969330ff9f8559996e223fe3adb2368384a5365b13dafcde232b07b8d91d8093f99c34fec1)
(br 83
(k 8 5 13 0x18c7592796c4490a1a0c69b0eb2788a44a5818cfe7ccb47fa3f1d819234bc97a6c8f8ff2b86aa48f8639192b47c91a574786839a431f2572712b6c92790c8e22af09b8886cc8c8d9cc358e7035491140c88c9c4ae4f1b24e6b26c4464e26e3606db1a571112b93c6e6e2369b909ed2e21a9b22249d234d9cd5ecf11d4093325e1fe669b2c224e732b8687f0ff0d5bb4c889119e8a5b2d1b0c625eaa4d9331665665b4793c465644425eb29cc741ce66638193926ca2cac978af8d86d4493915f53446575523a4747bd14da32caf3f911136939998e1ac1)
(br 76
(br 63
(k 8 5 12 0x4d9965f92489877126bf8085923e7d88b6c3de26f923e8d8b746d822dc35a231346e5a26c968b7a2b06470d0bf6d8bf81901386360af5f9fedb15ef9898db164234625f9f622246cb224bf093a2891d15c2c186867182698935f96489a22222699dc24e5abfaa9f4e1093809291fe7c92795dae264ac67c8c8fa5691b061b45c79144d8b74ad2654883bdc83b3db218c818d71d2071b69a1c26d964ad261d45ba4d82257130fa96c4426e22cf6c9011968d8bf31c0da737)
(k 8 5 14 0x2dc70bdc708e13b89b32e9e4f0accb4acc7606d3166106574d8b70b79f9fe9b3b88896eff16e5f4999c0ee571972f13724bfd360ca369dd3e7323e47eb21cc6799e0627f45a080bcee1cc7716d14f912b6987351d1f4ce07591f25648d97f654391f46d4f594498bc808920a365a7a1cee6d07389895c1d9ed99685fc4c2fe2619745839648f893a294324db7019484d90e771a69b90e3fc49cccda759ac21cda968b725a1a69b36a1cee1b6071b8eaa444cbf236237012370d17a6cee1a427f2367c6ce61566747473a292b252accb51d1233184dc44ce7d7583e4c7230ee4b4e71312b39c444d92388b3db2af))
(br 62
(br 153
(k 7 5 11 0x11d23b4505d1fda64ad1d1f361548a3aa539aac34968a99086c9a649d567307123110cb4f84ec351117536cf051e1a40e3a5d20f3b54869d14699ca22bf1111a670a0ca95f8cb1fe773a4274ce1fea917f0d2dced36c1)
(k 8 5 14 0x20e4dabca91137b9114dcec2ca22bf1a64d8774a55247d1157886a6cea2529b1475484dc35a7456085d2744750d6090d7096486a5247e76a95f96c88888afc88976722023dc5fa3e765d54a44174822bc30b3dd216c3055f072367b8ce514babf19ee92f9113044f90d4dba4ea7f1072ea764ac9cc1e522425d0eb139687f49c57d562241c83cb48190341c459ed90f949c80c6c3e60f459488088fa3c0c41da6203279492920e6798327206a0b4cea32d037cc7c9d8c194c6e5a059975531b1397cbdca49529cc7c5487caa42eabcfecf08faa5c2c1868e9202af0f79db05292527490d579037cd14609b44e5f236e0217eaf1d275286e6152cf556367f8e92d3e47c91baab3c2fc3fa4e67b665a911d66c883aa9232d841c83d0cfe456789b5fabc93b06234f))
(k 7 5 10 0x60c7426cbf4b9831125a32d1d88be4608f91f2306469b96a3b0305b4453619e9ba09f21a424d7ee109191b4e930d23a142b0c860e0cf4ba3b6d139b6b4ce186d5448886b6c9b23ebf4b93941c3a53670c358345)))))
(br 162
(br 42
(k 8 5 12 0x4651d11d9b89747a346093e0fe4db04d37f929173210ba9f84db065290aa60e47c23edb57aa60219ea92724ae4ea8a7c9095e33d533b81869bfc47ccb6dc0421c5f9968f5486cc649cc75514fc0cb092351c4def34d8c87b2e42ec8e0ef9a789107fc75190fe7fa6d82db11969be4819298c9378e8bf55840e3abf27e81b2d1ea91196c9194744063b4d548cb69a7e667d23e33c8ea3e97b2e4247c47d5ecb6d812b49acd82f719e977f84699f190a9918a967c744697d9087f9ec8c8459cb6d9e23423caf4692b466434d24223d531d658cc5065a1b64224689234810979092336d52cf8e92606a7)
(br 83
(k 8 5 12 0x65bdc47c97549971d196db0921d647da6cb4f92147c47d5ecb6dc043ad822de3a47d265344fb04534f24ad1f54bacf707b98cfe0c72b3cb4d964ac3325e8f2329791f4ac8fc8cf24659edb57c34a587f24e81698d33fc53cc67f2be460a98cd44f90db3fd324511f438f96d91f7f9273e64765242a992193d34f21196c8631cd533715e1195798d532347840be4359964b9477c9e4a384ba3af915f219398c4895e8d133a58ff232db4b8124d93590d06a7965d4646a967827df31924224cdb8e9e57303)
(br 76
(br 134
(k 7 5 11 0xee678e610647b2c930a3d95967975aa45994713f23153416591f137417bb045b9523b8b3153035ad9ea3041c7c960971f23e93708a92667760836c64a915236ce67767a5c4fc5bc7626126bf0f675a5e3e3849fd743d83c9f4ef4791913077a3c7c398776599f23b18a0b6c3badc65ab2196771bb848aaf)
(k 8 5 12 0x13694c1c5f996ff09f2fe564648fa8c23656977facc25c4bca6ba4cc99d744a6ba468a35bc7e023ac5fa5c398fa0bf8fd748aaf89b6c658519dd0e11d4bcfd66061b8cb428ebb1922867a8c9d91923abf3cb4c8093b8c8bf17eb38ea5cdb0316e32e0e0c19da5c659ce264ecb72b30794893127370b79b92eff8e9190eb11aaf898bf17e2fd5e45127378fc05b61dc33b3c99a5c94c1e562a31f28e0eeb3678cfacc64678cb8fc7606a916b59854b2c20d2e59897166a93cb3c549968f8c84fb2c67997471a665adc9317234d9723838d91967917e65bdc5b8cb8cd7626f9))
(k 8 5 12 0x1469309b518bf4fd2691196608cf12e8f6da3494a3a43582810b340ee23a61a3048f8d98ed7d1a27d0740c2bd3e5cc864e41ca88af44c3447502908cf30416d5e33d46e986ced364a490c0c51e435f2432712b435d24b50d60d448ea1a41ceb2fcc1ad841abc75afc94b063e25f0d08f51ba59f3b5484a656e906cc7451c365615280c764e152d91b6af94d9c17447d1e0641db20817ba6c9f69be69e41c838cb4fcac3a55251c0c4f8c14088f28e8f0d08ca3a8f05b67a8e060cf51c0db3670cb6994623ea36d8a310165b4d3e5f0d32a61a21aa311e51aa60e3040d65d4f91947aa48c9196d846b3e1aa32291f232db2330323e4d88d26ca96789b11f40aa57f0d2dcec1068ea8e066c883ced03a69035c9070810be3fa4c3ba7da70d65be6667d))))
(br 58
(br 170
(br 134
(k 7 5 12 0x992664cc747ba662748e888cb54e972bd9e2669d6594125a8d947110af28e7699c76a29b23a4c819e3e891dd722e45cbed3a11c55e5afb57adc4b84e97e44cad5e141ab8db53abe3e0b94ca744ca5e66e111211253ade3617444a0465a9dee44432d3e4ae22a78f89f1d28113a2253e23e8953ade66d3)
(k 8 5 11 0x44c70bfc386272907f182817fc748e8cb3e8a4abd3615d4c9f73f132af698a8cdca72054993c44404bf4089683fc9d5efb5b8a71a66c89fabcd37d8eb53956232125228c2d9fe3a2522bc60a5e3b430a3998a78f8a78dade0224f292b32d0b794d744f87f4e92d4b8770fe7b57bee262ba991f64ac95cfc5cc7eba3ee42af0fa679360998dcdc53c7d6e2641365c9e66ea793a8cae92b23a526cb275384851da1b3df69788b6ca789994857bee424849715e2bd967f8993f2865f8fb1f6979f9fc4b53e5c87dcb60e29cfb95b4e22f9))
(br 109
(k 8 5 14 0x4da3451936911722e53a50c18e6f1948a3ca1a3250c8ccb536609191231126f0d5fa5c9b83da8d724fc8d94623e6f0307a27f593685fcdd230126e25c4b9fc8fa467e25c9bb066617f4f0af146b9aeade37119e91316e26e7b8cd744d85f9e55e1fd2f0d0fe26c7f5791326650e8e4ce6f194b89712f3315e4353a7f6782de0389609a42bd1f658af26657afe1a89b843b886d847f4e83ba6d9e1fc9b5fa465a9913d24623e6f2d22218c31c6e7a49c9b96a442a30d8dc745445bc6e3a106b7889030f220d6f118cae54616440e8f2312331a4446e3a2466348b3c5365e4467ab957857c7497a669b2364de671913250c96863b3a933788c9d2ea708d5786d096a3e671d23ac14b84bc748ea22b95189f85b99d6499c345655f130c14bc74fefb)
(br 124
(k 7 5 11 0x4744883ba45971106b5c9378ea522465a2bca319628d7248cf432dc32da38af24457a3a0ee57c667ab99192d1a696cdc1ecd351ae49ba5a9188a6427ce157888a7da612f1d6791115f1d5cbec133374ce1a15e6315ed313d4c95ecb918af1273184fc9d36cf25acb048a7c244ff4765b4e22a7)
(k 8 5 12 0x5ba74971363ad72af1194895ecb25a4448fadda6a7146fb1a68c8cb5356e59e2213319274a33585fc452f330ba26c4da742ea5e7e1fc9b4789b0fe9728c2fd2e6d1969117215ecb7087fac891083659fe4628d6e9d4c93309d6995ecb0ac9fd5e5652ecf7d9dc4b8bf4d8c11372d13647a74ee1970d0a332c88cf6ba1fca396914968cb4781fd968f91a748c8d349c99a4e4521b378883f89b35c34699364f6335d91a7c5c92e2e44ba253e4757e2fd366d4c8eb1cc88b4c698d34461a911374c843b4d8227ac11826326c32e3ed31389ea7c4bb3c99c344f4699e53f3788832e6f11112c17f9b54f03))))
(k 0 0 0 0x0))))))
(br 109
(br 146
(br 81
(br 62
(br 135
(k 7 5 10 0x67d145cccc5ca8a56d3393cbc2e45ccce4632c58d422667965d765ee11d22a6aa5cc74678cfada2a33e5e33cef232819ba671113a2a53604e9d572775d919525211330d7b8b949e660b9aed3e3f3519eae840b2ccf1035f4d82eb2d521e43cd75c329)
(k 8 5 13 0x798a8a8d0cc193c4474976222e924e4d6a29991b23633e4653748bb3cd269e4cccf4dc343bdea1fd72548a1c643b926b97089d2a6524744d8f93289b53ccc659275c8cb7ccac265499a8a4d3d1a205373b86bdc7c84ea6499be6c20ff338892724e46abe2a1e42a454cee53152ae4be671160893c5424dc215f273fcad72fb1328c9f2888f70ca319d31f1233a69f5b9a89f1f29abdccf9d85d98c19ebe8f27c4e9527a891bde32cf4082beeef747c54923a79278cb3e370322246511a48cf147749728f9a8ef1ea1c27ab2e367d9fca49358d89aced9e8d2c8c147474a6d0247c47b3d524441fe525c953151ea13654a06765463af70a967c0c0c27f153611c2b941835274a955c6e82ff))
(br 92
(k 7 5 10 0x8a5b8f6a10633da645b881a1e3f8c719498831033d98d326522aa69f64c87d9fd6e9d10307e653187fcb54d21e1e6460a61bcd64e0a6a121e777fa74fe484968f311176289273fe5a7709d9a8ff49e5a40cff1ff3da1a842ecee3fb848aa1eb7418ff2871b10f142ff8dcf44ea2214c615093c4b4c2534a27715e46d42631f6878453c94221e613bb851e75)
(br 122
(k 8 5 12 0x909fe792063ca744e92f0f2fb8a9d48c8c63fc7ba0d322653a2764ce227911e4184195cf3193ad744752323b4f818a4a6a9d8a9a79490be99a1a0c23d1aab7fc6c7d9194760628655a76f713b297fa04949294e8a1a47192e24eca4c250c4088f3a99e2211e253371bd0c2062b3b2324765657c40ca676f711a23cce0ff292bccdfe2643d90223506204919cd1f1981b3c23c83948751e62223c7f4760614f8d8f2234329d4838cc0cc2bb)
(br 112
(k 7 5 12 0x15232cce7f10f579767b11b1ff19659e41ff470837fc6c53abca13f83393d8db2ce608f7f90f99b2cf2452561e52f4ee331507912729298a10c64647f94cf2cb1a87f13e1e5968304d4c9dca1229b42be1a4b457d0c5dca5ee1ddf60cb94c542859e07f5265a15e868365c6dfe2ec47abc4ce925255d94b2c9586594652fb2661e75)
(k 8 5 12 0x613e487a647c9e43fd0354904082f78686333cbb8184edef151262663f0f949b42bb198192f8784cc34ff10303a085794d7bc0c65a5624ddf0d7ca341f343318cf0fe4094cce0e94098d82464bb3c823cf22ac9b4ed0240e36530f6a77289b196a708d9d3557f93b81d0c7f850a36362dc9f4094ee53694720d1b13b4195e4ec6d8d8635d881be48f1fe778ff8d94c41a9d9e8d13b7ba364ec935da042de763bd03299e4ca207431fe33d2f85434938bb4b8bb77be43a68e33c9719e2ed1a50d6e832d94725c7494b8ca3c8ca6e6f7513646e762883ca6c4688d284e65b0ef4dcdca646c289197bb2d4e6d25210daba3ca8a04a1c6ca653b94eb1d)))))
(br 78
(br 135
(k 8 5 12 0x2fc811613297ea91893ecea9b1631768fc0d333a88fda533350eaa496616ebf9a89b2d2b19339a9cc778fe4c8653dace9e89ca419eaf548e90aacb0f3274d88f32c499333ba260eacb2fe9e7f17e478936094d1d45495d969b57c3069eef948999d45d9964cd1e590cb2b89b67aa48f8f747ed299182658cb7f826d1f495fca45f826d52cf4a5961267f0e659b3c418cf3fafd33a99a9f45462609939abe4e132735b833d7c7f13d58e92b7918af077578cf5f9fc264ee2fcfe8f06b284b39e8772473d4ce924cc52523399674f8fade6ab9)
(br 129
(k 7 5 11 0x970ea6582a9722e6a28f67a349e8fa44e760d23ea3d9ea91722e5f23e4b99a89ab0427e6acb07d54a66f66d0cb4f89717253e1a8f4688124c2ecbf9dc4d5253c47cd5373329a3d4694cc7baec9a8d2cf5493965c84478e90ea999e8a0a64ee0ff89a653e0d27aa3d9e2268f23621b4f47cd57e11b41d042aabe7ac8c9c8993fd4f47cd5967f)
(k 8 5 11 0xe926af52e44b982ef18247a3e1f4997a8f5b2aa41dccb12937b3d660e6cf4b9fc32ed25c8b9a183fa3e463bd431432c997699483f933b2d245bae44799623c7f99ca5f620c7f0e7330fa1eaa999afc3fae44ee821fc50e933394b040fef5a1929143419fd3d8db2dff15292a08ef9183bd1e3f88f26cbf3ad25399a8c10f940bdc1d459a488f7c8cb7d9fc3a5363dc7f679355dbbcfa1fc93bdd730d17e32e52267297d8bf17eb77c82a682ff17e7793b2fe664cdf7291297de54d23fc51d295355248c7dca4fecb2ec3e447d355211ef93fafcfa59451eae4fd1f2315e5fd0c4c8775d92350c434a6165327c9fd5e8d13228eaf7cc9c9797e2bdf62843b8559e8f6af7cadd7313)))
(br 75
(br 96
(k 7 5 9 0x34887ce52970bec444de3a52934a8a810a923e6620cbf87a8a43c2cc964665a7721a87abdc2990e110350dee63578888cb4346d6619c7b903878674449bc0e66631437b8793bb85368d08ea36060d70f5790f44c9994987b844cd0f70a657e43d4d0691c2bf3096d0675)
(k 8 5 11 0x3ed0324e81d0c3387320dfe19c46e666f87ba43d4f65083d67e7f43c70a1e6541a645492d8d877ced0622af746c90a0e861ea3d642610f526c88d6dfe2a486d45f673998a907f8e9d44cdea1d63a730ca1163247552691522a4e6266f926622c64c250cf65581a3c319064a4195de831caa10f647506757493910d3abbc3aa348da5ae108d3a8751fc8d67c0c17cea834785d542e92320ea8d81a3cdebb1ea51488a06757484da041a89b26b037a90f13b8c8633bc4dc2754788193d8798c7f2327fbd48d92d89a1ee11f24ccf244d0f21e7aa0d5215333267132670f709941fcee19449ca68a0d6ff0ff5992665709b532bf))
(br 93
(k 8 5 11 0xf2ef0f63693f1fe7ae922687adc779ca43c87c0c20e1ee160887913a1a856e8d0f548dee384b0bbc2863867b5746be62644d032063847f969dc81bd41de1e1d6060eb0307581cf4f5a1a354244c8e9ef0311d33e0681067819bc89a063d4de8d15e89a1e16e067d54a3c43e523bc05d2057e639bc0c2a3293dc3dd221e591c27720c41a343de52253152830343cc63dd0f709f5820aa30c4c2aa1ee10731542aa047e43489c3dc2650fe185562270f709f51e93)
(br 87
(br 62
(k 8 5 11 0x60c8e5286bdc778cb3d83cd1cef86c4c265724763e2659f031ee304a8b2e460b27ba18658f74747e261ee3dcc7430b97b8ab2a6af230ef3e68f13479351d32b464bf086cad197b9f6c14996c26e461eb292570d7b923196f549df62644368e8f28a749297db049387cd1ec22a491a529995b2c24d3221b4747afe2611b28b2c2657e7ac7c26682cf819fc4d48a9ef19478a3a3d7e4d47d9eaa911526b037ba6d97211d24bd2306a653043992b65b3d5218c48cc6570c6c12fd1e47c319fc77a323dc73959e44bd2948cc647c8cb3ce6a94c8cf4d427e94ba59f5340c4ca52549291def7319960aaa92659f234d888a6b2b46422afcbd84535b05270f)
(k 8 5 14 0x65c8d031f61f74d1f6cb9187dca47bc8ce6222fb50d0344c7e8f08f5fa4c778e1868ef898b938486cd4f60cfa6c0c86c4e8a2e431afc978f25f9c28f0f25ca4e1e991722fd0d4d8b90c6bf8785fca44b646e1246898631de9ab90a76597ef5246658cb3ba6cfe3bc91c35130c10fba6ae64623b1b0cb3f172f7818b9286267f206898ab3393d15719a19135fc8418c9933889a657f0f479d426cf27088abec29b231b837a9cff030fe8fc4c1bd3654c3caa0dea722681d0c7b90353aa63623a2a5f313a384350f708651e43f9ee735491949a3c1e5ee3eca23dc8ad16ba3ddde9b608a950c990a98abec1d29b3989b2a454adc4da66470f2361bc3da847765c0d9e40d4312387a0640e871b04c9fe274707b53889a3c81a26771cc7b1d8a73386f2067b103319fe8643c39a3c7b4995440cf62328f499e5728d))
(br 96
(br 73
(k 7 5 10 0xb30a1c65fe26b3986bdc26a635f89acdd37030f23843c96cd6465030f26e28a54d2451dff197b87b0d667878299067f26c828d0692286f3c88cc3c8891981afcb60c655caabf47c4dbdce64348d1f67f9ee3fcf7ae9144cd0f21e36cad964d91e282f729954fe7d)
(k 8 5 12 0x27b4921e474e11f4fecb2dc8790f0d30321e819f57e384b090f709944ed3d7dd2d968f03eaa5ee3854528a1a55333398465c2751f4fe1f432c7c878f60f27d3b88dd3e3ef71ee46dfe735986d24f454e493bec20e3f0f5b91f11b879fc548fa1f507035fa64889f63bc40994fb1f64a567333f91f0ea264419d4a2777b87511e55102264d220cdaa981a7c998fb08e87d88bfd67333f87d1662232335d6c4451a2471132cfb330fa0aa7da683286f3ec45667f8787d454584db370f20f228c8c2b9fe87accfa1b491906679d9dc1f652434b1c56ba43499c3d1940b2dee5251d10246c3c0de634084ce066e6d1494683798c40cec9acdcdaf708ca46445fe799bcce069b))
(k 8 5 12 0x47bdc8c86d3f91923c5b3ecb4265fe87c7c3f91953896c8c3e96c1f4e69f47c0c1f6061b47d4d89b10f32a0c41c0c7a836cd6067f4c8154737fc6d0f1321a4408d6662059f03041bfe36879350e6cf819f51ebf11b2322671b7abdca28f787a0ce613c6709b27c3c3fdea0be4dcfe8a7f067c0d3e5b40889a1e991133f89981d4c3dd0f97c9cb28f521ee1b0becf21a47f9062048381a7c2771d7b8fb4f61e1f6f71070fa5a4c7ba1e2a91d43d0340a6cda15c831061bd4f031063fd035399c0f74cacc46cbeab4183c9348d8557dd2d1e7319e1e6960826313f59b3e3a1f73311f0f11f1b7087fc55ea7f4687bc5467c0c992267b932ab11393a069f2527f839a06060fe4b0fe39b3c7b95c8ea6b2787a6c949f62642db3e062642049e3987ba0cae8f05741963938b19cd9e9b87d2cfacb)))))))
(br 76
(br 122
(k 7 5 10 0x3ad7f2f135488ff5f96e1d4a34cc469450f294d2d46ff2669a8914d493a8ceb0365c64536322a65224f2d07fa3c6535818a3cb5354a5fe4645b9532915220c99a32e14bbfc488ff035fc6c3ecef5792f1ccbf4b8972864d47951bbe4e07f2fdff5d0a33fb96664a447d333fafe3711)
(br 136
(br 114
(k 6 5 8 0x13344c3f9641fc59cccb24dc46cdb3921f29449a43f92309793cde1e8192340ca1a5cd212395c3c959fd22cf)
(br 74
(k 6 5 8 0x1fc6787f1ccb24912733ce6252969d56d309a426d9e55d7e7d0b71fc2fcff2d2c95505daa8a42367f5f964fac1)
(br 154
(k 8 5 11 0xfe206635fabc21e631d65b9ccca4cc9b90f94a24eac11374b48fd74ea40c47d1a319ccca20c19d378f9ec5583998c833d9d4328672388f994f63f9b546b910f3290f23867119239cc7505994996656782c6b93391c2c994da43c3fc6c8dafc87a36cf578932aaa311ab3059598b38cccc26c51cdcda1b4bf8cca5827d15e1267714659c7dde236a32bcc610f47cc71b06b3ba3eaf659335f88da8c57a6d9e0c71b2bc3bccc57b2c46ddecf27a99d346597e196a38f89b67cdcea91)
(k 7 5 12 0x23297304da48c1ec3eba25c9fd765a28e1a1439bc648c90d43e6ebf0cb948cfb1a6eaf304d21fc4483d934daa35c881c9c86ccc5f8f9a189b8c99f2d09b679722e44d7ccf5221f68995d2865e8dcf4aeca43687343439b04d243c9fa374347c26d46cf2fd221d2524dccf519820631fe56291137c9438f92446c33c3e7aa35cd46aa75))))
(br 140
(br 58
(k 8 5 12 0x50c87cdc9b887cbd7e97106c121e4bc0c72f3dc3e6e3a49b9d32f33d2e69060cee0625c7f0a74bccc29e06a396b847588340d46b910f8d9f220286cbcf99684b94f1b3e48691329f0d979f32d9b8f70639bbe69a91051bfe5a0f787c6d5e21eaf11a149c2a3658cb236970bf3eb048a25e5fabc5f90f578a33dd4781b04b90cfa390325acb7b92d1eecb06326c0c5291a691f0f6878fac1206318b9308732066387847c0cef23465a7c8193d6598d22af073578c181a5c38596948b91ee1661eaf21ecbb5a8e6f35)
(k 8 5 13 0x4b91f87ba43e546b91462774d3bb043fce620699a5223dfe359cd523fc3b90f319e451df2f751b2c22687aa65240c75c3646af29e4350f57857c6d475c8a31f2f72e6a794fb5c3d961ef0d14f51ccf9dc0c948a919e3dccf41a449b0f1ee3de1a24c51b3ca7cec1dcaf48b2e1e2fa6851bfc47e02eb18265bdc51c6c12f67abc235eecb398948c6af32d46146cb49c3c878c121ecba7c0e6e196c114f8fa3632cf97bdac46ccb9fbfca78d25749fce63e4988da7e9165c3d66224819f40fa6d8dae4398fe5f83fe768fa06bf3eaa4518e6478fe40c95dacb32ba11d263d1febf3eb047f9339d8c18191b34a5c8b35))
(br 141
(k 8 5 12 0x1419191f26f619ac0c7292b9a8e523e95cd55207359c7dc2ff033e9f233a65a9c872cb465d0d2239472aa47da685b91ae51523ea5683012c249cfe584b95b93b708919c8708fe1fd5e95396820f641a7422572a328e2763e51ec26903eb3cbfb0c0c2dd66624b74ed0425ca308d51b2c8f955659553baccda1d2b39686f0febf0aa9de765463f394ecce6b0d0e513d5b686a912a9994f12b5575ade0230425d3a7f26aa97f832e6aaf2aa9a93ab7059c7e6abf878ef1de450e62fcfe43d5e40552950b35f8cb33caf166bf9588f8cb95a74bf7fcd4fb29)
(br 134
(br 151
(k 7 5 11 0xfb0244c7333b926080a673565a74e70f0ab172ef4e93526a7d11e4f9374560bdc99899b84ee20d2d679273844cdc3135fa5c809357b8e50b9aaade26172730dc9391f51d275bc4e8a24eb9172fb24f1348895127352467bd761eaf24693a0219727998608a2dad968fcd43ec97328771734f06365d84eb277b82bd1a2ddcb451967d8cb99cd61e0753bc7ddea3)
(k 8 5 15 0x19d2ac1146cb0a32bd6e14587cad1f23e26cfb96abd96f90f71d21073960cec748c13a6a21df559c9f63ee5a77087d56a67dabc678772fdd24e58303139999361fc274ea28ccb0343c43cd7331333a8a3a8ed643cc6fbb0b2e4e33c96ba48781f546637bb040ff6ba387307d3fa8c4ecce1ecb95824d821825ca25476b0b932d461459cc0582b30ca43cfa658b90ef489941fcd3559ca763f3514633d5e3ac2768f0309d8fcac2dca33a8b71464e9fdca7714647b3dd2385414d4758898fd143968211aeb075c4e831fa2de421e57d14ca2bdcb4d6089d0f28987923f13a291347d3526a7548a1eaf0ee47cc626c4dd14f2a311e245353a88f26c4ae26af4a9fd9723))
(br 137
(k 8 5 11 0xaf4aadc398bf4b8e50a934c3c39d1465a455e43e473d0b714599a5e7643c44bae3e2bb550fe1948934b941fd122547d80d155e0838091f12731abe5ea910675adc24d8218d5e2dcea7f5f84e953271278787724f0f0e647e1e95a2abc4ea4e13d23b04878fb2730f22abd2a7f65ca425df640c514ca97129a2abc938489ac9557b2c578834a8af97afd522062fd2e757089d1453babc254d6fb5b8cb24efb0ee759f7291821bc8f65bfcff2d)
(k 8 5 13 0x9a8cb3f83ecdd52a32521fe8a0fe3f9a8519d454a7229caf329135d65bdc14665a2a6a224fe4d51a1fd7eeb19617e32c20d96754ecd6021fc4e8759eb2cbf083608753e4ca5fd0c7c9ca4dd2b3996c0c1136b9589eabd2347d6e2e5332567b8919ed5e5e256f711f1fdeea307daeabc3854648dd59626635939aecf4acaba0c1274fecba7cd417f591474f29ecb17e1dc914ece66b1f809233bc3a4cb3ad541955e0caaf60b942bb2f54830507572a6aecbcea09d5bba42de5eab92393cf5ca27493952951331f727979d449d9649e5e1ca6d1de93a75d395aa849a6c832d6bf10654ed68909daea4ecb182196454ece66a6915e20c59d3d822bca99789d15e4eb2c4ab04ea136a6c0417d4628d5e4e89d93b2e6a7d065aa49997f358089306baba5e9519735958a9adc5ba72b30af5b9535d8fd16530f)))))))
(br 125
(br 96
(br 138
(k 7 5 12 0xa19a49d93b91d04112a33e923af843cfaa34ce77110cb474c650447547439daa4968a39592d07328d8395851d7e67111ee9983c9d46598d472312b4f6ae2bcf255d334b8630b27527a65152234f27d51ceec60ef2deae2872b4cf06752562de224ae873b2dd6424e1e07d40c3d464dc9bade661744a9372b29625e662051d51a268729)
(k 8 5 12 0x536521e4999de3bd2e698884490329252618e84b8e11f5461f69b290cb1967b9487fca65b1325a5194340c740faa3878692267b11aa9d49c93d9187f23e5a27269868934f420479acd349382ba6932a255f1394826d13370a92093944a34948c2758eb9432e4e32e6626729059accf6020759ed6450e67299684d8893d84ea4e569c8a94e67b298795725e49a25398689dd5c24e570f095c3e765b03fadcb244ccc106b244ca6222dd2916e95aa42873937a244f92e24e7b9e8af958a1c053621e2dabc35a5c249cc4b8f63847e6f44cde3a95))
(br 101
(br 81
(k 8 5 11 0x1393684191220e726d7089d3dc7cc3499a530f08994c44fa2a49d23b4710f9d87cd34fe3f29e47487d75ee630878c7113eca4cb3513750e2223450df27f8e9c22444a61e51e3ae1129476664a64e7faa85463b4715e2248f24d848ea347b98c4e9fe6a7525a2a4491031d818234f33388bd43187f3a91d1e51a4d42a51e3fd1c9a891bd692122890fe1fe42f5c4d0cba47535112ab1ee3c8398533eaad525db093726e4ecaf9ac3e2315)
(k 8 5 14 0x1550499561f350ab1ef4344c543f8a1c55ee11ea1c76061fc4983f89e898abdc7ba3a4fc0cbb751ee27f354487f1ee893687f468478f787896c750f32cd423d9e3dd57152ed8421f351e41fe4e3861f29a68594ca43d0d34a54708349ae1a4a49187cd6729d093c3429cf21dd9f151110b71568eaa4bb1544c848882ca342e91ea98aa46464d51124f0f27a1949a0aa7b448e1479277ac86061dca911a5364e5709cc84959488921e955b88aa248ad85526b8987513590a5243d2f1219ba1e4fd2f43cd75b70a3c89897cfcf72d8494453987a548991533c8e99e1151587944aa8d3988ec3c3ca87271154b67e50e4f1303c94e064544a8534f9ae4e0a6a9b3c484a69f9fc8cfeaf))
(k 7 5 11 0xcb5b286832c6730d2244949a65a4d49cd04aa0f996cd43ad44e7330fe4d67f031069aa0613d432867f579ec2a61e11522a79abc8d5eb713e27d2250d9e48c3a94327a251e26a7f2464462aaf5b88921f4d0b72bce525a99cd61a4ce1f2f08336921089a39b5ca0c70343ccb390fe0eb2d9a84fbbc3191443c7e6d0b79d9945b9de2dc7f0733cc3c7e13cb71fd5e758ac4546b9)))
(br 83
(br 101
(k 8 5 12 0xb092f0df1ba6bdc2a91a204891125b6789ab3ec27491d2328ebd47ca373523a46e6a29f1d7a9f4909969b030a2cbc8d4568628f4d4741ec679bcab352328ebd48e91111321112459a88ed35ea7d1ea47545b39943588ece5c29521a4366a1f286a6a63a693d8892d07e6f0de2c86f2294cfe7581abc46dea3844ddfe798a888a3c445ff1511b23b03a6a22f53e8cf0ec7d09b67c54da28b3926b5f23697895a5ef94d61b4d273290799c88ebd44666ef9a6816ecf270c650cf93ea3d9f030b0d2d1b6783fce652ff3291f08f9bc4433e4e11e46b3eb323047be46f1d2328ebd447a3648c0b22498d1f3757867c9c9bc7ccf3522a8e91db091f74833c643fc7e068dbfc237354755f11d9babf752488d8f58cd749492b86a3a35a6bdceaa3)
(k 8 5 14 0x8688388a5c09a8d8fa89868338894e4f72b10226cfa4548a9237a9f4a1a826504d4b9d4ce50c7ac8ca1dbcf3271233ec6e22a315220d2e11a3bceb1f23e4b51f36ce44b4ea9ca233307b4b889122750f2a90f611f1d50a34b71b51bfc4d632474c623a49549194882443a956329709a9b632579ee222474d0898e98c96b943e89190927a6cd42264e2872729f358cc440b71f46dca394db3951c0c818819d62226b0309a9d606e5748eb11a792be6322a81853c45919d435c0c40e6e435219198e368f2068a8fae957844512630e9444e18a9f43fe2aa68f727303319941df0d15ee197895c351d8d847abc47542ff09ba474731c0ec20c64bebb1ba683fbfc23e6a3fc0dd223cb70f21251e7f079958b60b69145646ef889d546b9))
(br 62
(br 160
(br 81
(k 8 5 12 0x5d09d2cb048f88fbbc631eba4ff086b06a30305cd448e13ee92259f111de868cb0e98fc0474c34be47cff40c3a5370d9d8ff0ef74c343fd9f1108fba511af87fba44cdd3116797e6a6517224ca925218423e6e8faa6761842ae763de6e8faa5fecb2e92325e709492473794870964a99dbdc4ee3e126e14cc4dcee6eff60855c6c1feab1f2773788c54097d0cbb150592e8f72063aff11303658ba95f1508fbbd7648cff67a2622f5)
(k 8 5 11 0xb0abccf13bb0afc2a454ced7e1c30315e5f2aa3862b3b5d9748a88a98c31afccf5785f2543bd22cf5d88aae4af2263d5de3bd9ebb47c4422a8190322715449154a4c25d207115792d0ff2f8ff15f03a2994a29369511e2ad1a1568d7f8ab4edef1507ba6e2a45432c06eaa68d552cb13a40d3613a7f678479de775d8cf3fc7f94d2fe072d0677791f808a981aec8989b3be1a81abe8a44440e8f1b2a43be1a2a26381aec8193e0b62fdd66333d5e19e8f0818c25331a4d77379aba440c77881aa57f572064a63aaaccc1dc88a6dfe869fd2a1eeff09b15e4dbbdd30da2874c3425a77ba61a0eb9bd4606631518196717e1ae19a8598a947c4a5667f8dbfc3843b964892d9494351f1de5f3fbde2ac1))
(br 153
(br 96
(k 8 5 12 0x252951960de7f4e90d23688c3c87afd2ab32268da1e254a22744666b033a84a443e5265548cc224ea0ff0db89cd961445494c1fcea7302a6770f40ee2635fa3c748a69de523a6323845dba52a4ec4661af7119478635fc0ca89ee5fbfc32e570f9a8e1234949fcff1c23a4fe4452f5dc3e2a931119a8e94a8779fc55d4d86a22eb23a86bdc662741961af79d84ec9d7490d2765e4553588888cac8692b9a9969a6729a1dc796594d889fe1e9b10f253270e99dc368a4344993b0f23e81ba4ff11986a222b7033fe7649c8d18e1e651d20cb5bae87f4e9d66a0be7713624dc2ff26a56e8a13b35a48e1aa8e11c30d1f91123c774092977c3e2aa3)
(k 8 5 13 0x23496aa48788912319869eb351eb4d1129d9155c81851aab1ea34a557711081cd65a25a93c4c95a3b0fa2867c3e2a1eb1d1ea90c0c4b41a8f527a2c4c4689a9951e4ac8ecdd370fa6843486c0c194ae8692995c3e6b4d4eb2c137355f91d43c4d49dc546790f399951e43d36cb11e8788ccd606bf548890dea925a9312a12a2ad0e5a8d9fc0b6ab4882acb526530fe7799c1dd0309587a0655a290f2a449bbe2a46c8c8eb039aa3d7621e1df4957653154eba44e9427a8bb4363623af722b0f13580cbc1e4f77c8cb3de5f0d1fe197457bd1c8c9131b2e854c7454d6c102f58ec0ca2870b2e3a05165cac4a5970149e6b0f1de1d5722e5268d93528a4adeef965c369a2333b1ff2d1265463e5343a87e678188f7fcd48d84dca494a761f157484d9d487aec8791c9a89b7fc544dbd622a3))
(br 81
(k 8 5 12 0x2224459e9b182e12421df2f868a1c7e22b912993865c742bd8249d972987d1428ec157891d44af7781fabcbb276c17b860c7c465213a8c18fbde020fe47596e93043dc9bc751f757f8892a2a9176a38cb57ba451e1a23b479d82d98c8e95d8cd1ceac18191f3bc9bbfc67c0e22194a923e4a45373252ef23248e022be534d13a18eba404809ef4d1fb2c3a8af8f8c12bd2794c461f350a98191d679352871b2525d63aff29a908a98ec0d96236bb0fecf0bb8dd7622f5)
(br 96
(k 7 5 10 0x21a3fe3a8882fce6ff94a54246e9869298884798d5781cd4968bb7485dc7d3a7523a969d6256aa23ef7107030b33b90341881aec8ebdcb75721a8191f2330341bae6b3b11f4de3a2cc9da0eaa29b1d05718cb3166654d88319631ba52b29a285793723101a684dc0606630ee52cfe2567f6589b274f6b31015489bb986977a0e6b0f)
(k 8 5 13 0x7a8694aaec0a6911728d1234898e3e6785526e52af23a177432a6aa40ca192112224296a0dc3231531d81aedea2bca88cf8191987aee228f08f3f95e1ec779dd76096c0e8f2321e43d7643d5f1d08f8785fc3d5f29a28ab23ebf20667aa47788fae606af147869de1227b075488752e9fc8c8ea8f81aee6ae925252e764747ac6dfe4843d63a90a3c7ca7e061214a6567f07bc84fe9b28a0d4579a8f79ba3e1e03d51ea98dc0474a424866b031559482a6024ae534d9ac3d3a2374329a7ca6a0ba20323a69fe3a8889aa3ef990c0c4a44ecd5ee47e064443fc051f91c3d5ecb)))))
(br 153
(br 55
(br 96
(k 8 5 12 0x8922240840b966e9b0593c8890f255aea4c4444ba52694093719640d2e32c65d166ee1449948e8e6454823bd4310f9a9531b59887a4c4542a99e1f110aa48e6f034d9191130d0a97f95987c55c28d087ca486a1e9d9642dce64a4fe6513b8f90f9495426cfee19a94911f9dbfc9489ecee5f0f8aa74478224b6eb11e7332d3e1c2894b9d43b92d3188ac04749130d20259c7e765ac8a98c4550fb588798c47e86a959cd41de633f83f9ff1554d64820779dc7c9d887d2541549d31513731c44aa4b440cec968cb3acde3a56447eb30f10f9bc7451481d25130d7089b849cdd2b8e8778da22ff2370126a12ee9a4a220fe9b4989b26f3965c3e5295)
(k 8 5 14 0x7f89786b3c1a4731eb4d54afc54a322749186873879eabb119818396069b2e481b3d22235771112e23c275667f0fe1cd2f291374bc4447d531d7f84bc6c4b99e1e1572d08f81b9423dfe46606a92024063e868558aa757e1ca9308a9fc8f67a75722444b62a970559a861969ca9311e4b52e24444b95266523223d4240d0d2529690323e1a334b9d48a85cc35de9d5dba48f92a43d9e25a8f05347839a3eb6a15d87f1e4b91762530f405434d1722562612b8329e1fe3e6587ce4898cf0773aae61a22ab91732f03f34ca61ee94eadc46935544598732351f1bbf843d1a16c73478f74ac6cba4d4f523665a6823e370f2324dc0dd2cb))
(br 96
(k 8 5 12 0x8aa4c8a93b3283b87794a053a1d71f26af7053253433fbfc455970f498969944350f4ecd47792929311879497fc552eb30454ff709d52e2dd3abf0cba1a3a1c27f1262230f3fafc24cc7392c9150730bb229fe553bd143bc75d2951034445192f4bcec1cd7e1cd2f29408e5194f24344a5d30f1027facc2929ac3e529d3b8ff444e11fe87a4c4452a3f3fa6c729498a8732349d9a8771d4d218cbf2328d0459d9292268cced26659568a4a48c9d63a8f)
(br 81
(k 7 5 10 0x7cc7446dfeb921a96877c35724b63ae908d508799b8479773d1372d48c448c91a3c8ff2765cbdc3bd26799c8814b5d34511e3a4ca082a13f8484c69b23a8f3a91f13b031224e4e14ec3d7623c4e994318fe2ac9d4785b23dd2755ccd45c83a91acb0eab91115b9e44a5d29d8784dc44b97fc5423b038c87926e22f5)
(k 8 5 12 0x26a7f176ef22a79122244bf0e7354bc645d93ab909d9a831cd6763953550ce431835254d23fdea136754e47ac652240cf912d4660697678f52521ccea7f1ea475568d5dc443a94940e6a1376513681cd57e26c8d287492073505b3fa1e12735136755fc45ca23c67bbc8a99e9b09b86d048790f5fca53a0ca4eca44789b489d44b51126a88d25fe0eebf19e1ecf4b84088f3ac64679fc8f893296499de7623a9a9dceaef0930ea8f8c8752bf233fc0c8d8750938ebbc3ac651f0f5dba4436724548aa069b5052974b2c43d1e2531314528c3d2a0aeca5d223f359cc3d3ab7))))
(k 8 5 13 0xbb43423e2a224bf8f8ab860abd772315e4e86560c7e1a22b3b09740922631ea8d88bacff11f137b0c8c224b63fd0e2a47c8f8fe694761a4544a91a0d31560834c55535d10d60a0596f712a0a932aedd22ec4e92aaf09d5dc056e2449508d80d5d971307b9cd961833b0a1b062a894b8bb276a90f73987757b2d221eecb1c218d761cd9e970cb166cf7f88eb2c8ab3e02a9468548ab290e97fb3c8ab84469c2455ff5122a395d2455833b2724e5721a602b74e90116630455aa5961831f5f96f571394451e1528f5f8e113d8aaa596910b38895e3a47fb04cba88a92bd6e7f4ac6c3969e5bccf5f89bcd57633c679768f8888daa49d26a4eaedd223470cd43866a23a5523ae14a96c23a8d31bad821231f3d4474814d92348d9c4d89157a34968122af8fb842455ecf19a559703)))))))
(br 127
(br 105
(br 146
(br 101
(br 84
(k 6 5 9 0x498575333f05b4f9b4ee9108a116764ea0c7b89b4f89f1ee77559f44991b4750611548cee2cd1a385066d244df65)
(k 8 5 13 0x2e226cdf5309b2d04d9fef228919498499feb73f23a4fe26f70ae28a574fd27471061333da9851926791268ecfca29458cca64651455cfc5195e264649b13d4652691113aea8ea39d9dc21c990f26f9e91d0a6244990a6379e6ba1e4998dcf4db030da5094515d232f9a29e48ea8cb78d64fe8e475ee475353d9b5325845868a791232376f29a84ab08e8a73d2f85f0618e9943c94d0ea34683b9a53a13a551ef410ab6106d274a32c83d9b4a3b09945188d8ae6d14189bdd32115354e9dcfa4f5192325523eab0a64ca5a3f82c93532c6ca4d068e283137ba1d22b31453c9354884666a914e88ca448c85b3ca6cea3e83b9a43e4826d126a291f489948f9f42613a488917c8933ccf448a7b1f28a4e8a2c8d133fca4aa4644fcda444fb490fb1323a4e6773523a4fc2bc66762321f6725789be68e9f))
(br 91
(k 8 5 13 0x24e66445335b08324ea625f0796bec5093a445324754923b537d9dc1fd3a4c9074981ce7a8ec6d421843f8f35311b308f33f4189b9fc3d9f621d32133551dd4c265721071b50cfcda1332d2fc2a93b4b636a1278aba4c994cc4393a47496c8d331b11d99bec4e946a28990b64991a7933ceceee50ee2371d46843c6c7727653508b91fd3a2fc36c4420d3347ebb3b0ee9da5a384b98f93b23ae516c6d32b30834de767d8932aa7c106378f95d9da3627c839148d11d23735b2995f6a9)
(br 96
(k 8 5 11 0x7d8439de82ef10e0a63dced3e1268dc7e06bf07f1f88d12d48cee9909d266ce6f07f094a64ee6d35a1e361bc8f83ca5cde4393308d4e89d4b94cee4b16114cee5b9d88d0fa1f6ea1a6064a66a650a4d3d194e954f6b30672d8610fe575d5de234348fa1bd1b49043d5e06445499988d4665335598794f81a4de9d0875185b4d51d999f55213a1f55349126bf13b2f206474aaf712618421d664fcd488bbc8646c998b38dcd4ef264289de613bca4da9b)
(k 8 5 11 0x4f50307f50922b32462adcb0708a21c899ecda08a777c8499dc4f66a3ba442c877359b5ca25c48b955647d2d11b330de439b48ca362367799a743dd0e8891b0da7b3ba4566992264ecee5244c8a143c6c25cf33b5989147c2649195cda48ceaa124c8daaa23f1d89889cecab299ddcaa304f7285b166918889d13a46cca912326d11b9daa426e769f222898910673bd147b8973dc4c51d23119dbe4499ee0da444f35d4d82446d49c7cd61b49aa4454a6b1f8dc0d32bf))))
(br 76
(br 114
(k 6 5 9 0x8fc4497bec4de3a23a7741c8ed2e3e1fe226b0fe4b51123e32a0f35b689ea1e3b1b07725c8f91347cae912268da3e6d24646cee1f67f5b913559d65a0eea3077519d425c879793d227618d9b63ab9)
(br 74
(k 7 5 10 0x11f9ac049a8cb8f8b740e264d6372d021e0e8dcd4d244d1fa2ca440e3621c43a4c775b81b5666f1dd971d0aac7e6a246267139fd145993536867999f65a13b1ce3e9fd16521dc99d54809013bcfc2fe27038eb04779471368ec0c137378ea26f96582264f63acb35be56e7f)
(br 154
(k 8 5 12 0x5bc7c80a3b432470706d4b8fb48c4448a3a16733c8c6c6591f8881ed671f8d84ecf71fa791f46c1733d8dace663709b28e5bb2c5b8cb7bd3e321974f8e83b8fb43a5c165969da44489cc8e986222dc4ba062453359986373f13e5989f399374b90720d53291f2142cb19627c99dfcd22729faac044ec6134ca63e5746c9cc449b447ca336ae49687f9f9f62228ee12ad454a47ba7a32c7a32e534f8c86d2fc519195cbbc1b269418faa917e2e67a8cace36451565f84d9fd96123191f7112464ec1cee25c88cdc4bcfe06444a123648aac51b05de23e772068e9298c919b0b2ca59199fcbc3e87d23291b1894a7efb9bc453e75)
(k 7 5 10 0x122244509563bae65b112261ac972fc6ca6c1f5969f9bc7450a2255982ef1064d8831dd9626c398eecb2381ad6e9da260d6b78eb2d661dc4fc74498ee476b6b70ee16673899294ec3c86f39891a7976324dc9326e4928e3acb7c91f048d1d237cc647cc760745))))
(br 125
(k 8 5 11 0xe503f9950eef1338891524c2862a4f7283f9d48d86522a898891d9ca1ddea323a1333fca622475295485853943c7496c45f225227d0c4b5724052d20339438952727794c6c3f8f24b6521fc9343c75cab712d24d3b8a84aca426e5213751ca6231577b044b49fcec51ca6225563a3649f23a46e7e41d1b94cd55210e21d3f3f26e24e7e4d4aaa7a9f26aa39dcb41554ace653132524a49325a9ca7c52d474fc4cfe09f9baea1de5a7551c75f2cb)
(k 8 5 13 0xab4445f92d8189dd6566838750eb1506926e5f2977b042ce2a089c0d229f3a894a7ab341c96c4d2acb13b46c9a9359cbbd4612f27f378e93b13ed99685b2447c9fd559a97496a364de3b39658e12067b1967791d8ca1c519d4465154d83d9bc4ea3e775989fcd4da26ab351ced820eb1126eaa88f94589a7e064e4770fe695989da3a27c5f9a891a766ccfe2a5d54b2c5492640c9684e9de76b311d7b9de9b12a932d84e89b34accfec12761111dd83157791b9aa8e827d0ee1d5de59a722ccef3e81dd26790b6359fc1268ece51135be49d889ca51d9c88d88acd6e40446c9f949154eca33eaa44d84d4fb2d7091144c2f9be524549aa724d6231f44e76b31433a91b1de9244c46e927794bbd8333))))
(br 81
(br 101
(br 84
(k 7 5 11 0x15c731ee3fa0c929b43c88ea1e475ea933b91f3dc4f0f53c95c40dea9f419943f9031032b33915494f230561123252c22064acf0f2992863d6367c899599452368fd2e57293283ca644ccd5152462059f2536a9c1b48aa524753236cb43bc6e6afb1321b31347cba226998e9132972b948cf13329147478c1949166a0d98dcb417d331d4a5ea1ea8d0ab2d8ab7d8cf4ec9f9ba53358aa4a7d)
(br 129
(k 7 5 10 0x1fe3af511d48d1f3509b9689ba3e6a545eb410fa1e47f0f26b468cf0794d9d5022233d0ff2d19f4505b43cd4daa70da4dd1a1c3370927084da1cda384ee4d9a83bbdc8ecf5ea9913a23e6e23e46264359f4a24d4815088d9d48f419193dc48d0ef51f4f22642b9231bb3c8da2646cf2870d6a2aa6244f26d11e8146848cda5108125bdd3725)
(k 8 5 12 0x7d3844c84cd75259495522b29a5892c651570cd41e50e5bc8d9ad4e46c4391b53c8dea1cd3b27648d0e790fa0be5d7aca64a23af710e739588d9cc92a8224887125ee2653a4d0d6248e7299a843a37231ea48c87a3a7aa3656610539592991a9c89848ca6873c846e5725949f4fe2333522a7a846507354c843894d3d9f232529aa0e4b1b70acc3687f3e94526e9b3289b38491919a5cd4ea1fc70a7c4dd16d628b2b23a465669183fa0440d16570f5384b5233f92d709d4879233f8919fe5b357d8a3b84a3d8c708ee2c28d1c3072eb193cd1470cb425b2b8c8ab89bde4af9)))
(br 92
(k 8 5 13 0x13a9913a50c3e9e4da3f166a111b59c544e8b33e6264445392b1ecb30307d3e4b324e4b134399450843a9cf23b83ee263f1ddf21f6d94f9d4556662666d27621e372509d106998dcd56624b1313efb7cadc4ce4604ec0d1f478c87712d89a7c5066b033a8b38a813b7b9de2733096cae269f1423c9150f31b504fab392b84237110ce1b6371d11b368a49b623553a911296670998ca748c8448b33d9343ba1cca2ac47abb414cc17622591f62ad32aa9b4eb1b9a8fb1f6650da44e5e194509b6376104b9f6870faab8dc462aef21e2253244c81a9c4dc9d1d6269995843a9c276aa9913259d0e361b42792b919d41e4ca937d889bec1b5330346c4989f3a8a144d333307507550d8637157789910e509260db55126779e666fb14220e6612d3a92d32a1d4e106750ba774cc6d6ee5)
(br 103
(k 8 5 12 0x1fc7a92d4963af707f99c3c2853212517e567d5489923dde1f4a112992bd48ea1f2b24a8ca664ce1f3b59c8c3e8a706553b66a61f453d2caeca52595824b1d50d4c26ca14c88ea8496a6c4a63ea953cadca1f43963aa127aa787d438929fd37230e6474919288e9ec46a454e125baa3447d1aa73e96d6608f8eba4222754892b0a946b644ba56a18ea9c15711488ab36472a863a9905b5387285b36c75432506d1565b157112866a4cca7c462a102a1929f5df1b1ee1f67647945475ca1c2132758c8a947683351524f52b0b3284f2998eb963646d2b0faa194f9c91b13953b9656ef8888da9c2647d4f637410e6409ca5d27a272e5276561f4918dbbc2a6a7a452b538faa9102205de28648c5b53a44a78b67d8d93d50c59c643eaa676371522a448c641f5021f5534f8da3e4b03)
(br 129
(k 7 5 9 0x1c2a708d95a662649b9689b11a2350e998eb94a189b9b9378f91f9682da1c99a6e3af52763d446ceaa72460b71b4ee8e276f5999f51f351522a4f25053221c9b4e9673a8464f29b1d44788718443a65368d8e91d47c408814d9522351b8fd04fb25)
(k 8 5 12 0x14f25a7096c386aef503cc54fa24b33969252029924b337aa6c92a328789f1027799cec4a64a4a5358f8709e5ea3d63a25c9f13f1199892bd44464b292233387cac2343bacd320fa5b1553e9418ad2dde3bc2363ae507f9688d88acc1c2593bc92aa6827d95c4c4ecfa132779491f4941e50e32bd656077919f49183e9ddc3250e13ebd43852d9291d0ca877acac1ed323a499aa9251257095e53355988d1ea9b1357a888c74da3d49aadceaa70791d4ee2dc9a995ea9972825e4ae12528a9f40898ad04fb1f09aa6cfb110a797892d0c4bcd63e0f666f577c6c7a8f54f92b26c3b9044a4b649c74a08898a8479fceaf5729291233ec54929158dc45defb)))))
(br 101
(br 129
(k 8 5 12 0x13e7a89b609531d2b26084a91ecf54cb45493633e7e1531d48d1f3522226d824e860cb5523845165aa9198f5274475b29b2224ea7cea46c4f9fc2349b2db044a833e8a489944899e9596aa4df41232398510ca53222793f836c659e08f9a9544d4da8726c3aa1ee1609611232d05b46902b0b3d52a704dc758208a7f10f39c755213796889a3f2d1068f994e6a9a28a3c646092d13f4b69e7f54c75ea1ee8da6c4f9373d67e46d1e7f1199f91f1199f9b4e6c123210f7aa0cfe4fc8ea328f1f35339896d4682a923613e8f1230f8ca766a9908d4c91b16c8113f8e9b5368f847a341a4da40a6c1fd9e2a27f4f8572053653122205361663596447d24813fd044653627b19143679370f9f87d27d1f354e83ca6c8f8a714e7347cd6990b6918739f8fe23e2067e6b1227353b3c4891e23c19d0216d1e19d1aa767d955325)
(br 123
(k 8 5 12 0xab6cca50f4751321e43d1d6093a9322624d4328b133fbe44d4a483da4686739290f26ea7cd44a4532d923258c92946c929f4fe274a711d3686dae9439aa640ef251e4fa4ac949f53a47432a572954d2a7f093929374ca3582b326e22695958cf20c4acee4a4feb30ba8e91b2ae6a059aacba918ad04fa44c8986d95c748ca3a4a496c7656f52321eaa0d0cfe21e8d9dd662bb191eb0f23f3b119878fe47e831b4187ac650f4aca0c6ce7354c839cd41fd1b8e895cb5ea1fc4988ca1f4346c96739aa6450cfe3d48dcd533295386794e49cfc7aacc4dcfe244da167518e95109d4995159ca61f2b4ec2584c9dd261f4a09dd57130419dec621f67a19f22451b53d964aa9)
(br 135
(k 8 5 14 0x48c60a6430a4c4a4fe60a9c4f65629c9ba6e6a4f43eca426e993ac747d92ba1a47353fbe48e92913277a28b08e90f2692da9d131151331da19cc7d8b71ea7f4ca0c4a5f612af51cd32939f945073a2ca6560e6cf13a50c8cc6d0627b432569339a645384cd0ce613a9941d3c38499538b71fd06252991327349bee6a16c476875b09b91a873524627a735389f93b2949cac6791a246cf3693a126a712653d6e7f6592aa40e6cf12ae95392b4c88ea34399544c9e46792224cf3659289501ee9e9524e527f6087f2522a5353ec9495895c96524ac7b9aa653ab3)
(k 8 5 13 0x54c38522ab0fe2527f60a9d1315656d362ae261233f4192b3793f5384eb3c496af29095258994d96e1325392c4caddb33f16f131364784d8955ba667e833f9413eca70fba1ca444c96558cf53c944c8de3d5295392947d572b0cf146862329914e0de4f5f68f29ca343258a738424a9d67cfea60bafb1363bc94496ae6cca427532494fba1cfd573539aa446952122992750614346c947aa64a092d9a9dc234ee0da7a97d32254dea9558a90f2830f54a86f0fa95548679f53a1f48748c8cfeb3))))
(br 129
(k 8 5 13 0x991329724a70a7c2bf2d0654389746c95d20e511b2527a74969d27286d10e8d9288d8da5d32b309a9432cc94a0a22ef0733d88c9be369d13f39846646738daa532cf13a3dc3ca75323d44792e95c95262364184ed0643c951b4ba65522360f58d8653c99d529913b8c897888810f54caa44d5533b8d83aa5c9d0b64c9ee264f746676a992a3d36bf0469dc7e16c4bccc3691d12f25469c25305b3790f439589712e91a642364a2fd2336a1e3616c8c92e1b4d69913e223254bcce7611b2512a8989ac748991b257b872a647bc949e6d0957096d0f3d82a4da87a9c8e91dabd044ca762567aa663a4ed1a70ccc8e83bacc2d92b539b5524ed1b254989592ba0c744751a144235ca1947d40a1cb61f43ca7f1d36c944c892cdc2dcee22099b0c9450c929ad32f58eccd36c1)
(br 89
(br 141
(k 8 5 13 0x3fa4a538775492d03fd94d26f050ca4fe07f92a86865265a534e92d08d43a5c4ee865965a9d5c89726a0ca9b1365392a44205369d5fba439913172948f539c953ab723e1fc3f9be82136730ca5b92d1cae9379fc97b582b8de9d07d92a6c12a7f74cb6460ee3492b8992d74a74879ee9b095a9dca88a54f60df3325e7606f3fa74999ea1233e9ddee1447b1ea6f3fa6c8a9ea9525dc207d4dc943e8797ac3c4a8a7369cc43cfa2826f2227d348791f4957a9fc1a43d4fe812364a9743b045064a7a8f520ca912260a6dca2842ad064eafc94b066a156a912260bd4864951123472891348ab8faa45591996a74809354cdea56c9b37b04e623e6d12d9ab8450e6a8d10f2350ec106b36afd2e99)
(k 8 5 12 0x54bdc465ee24b4387ba44ec4da761eb71d216f0f0f67f4eae41dd6e55d360fa8cd0c27cb61f4a49cb257a94ca1a321eaa72a8931dea2077a4c64949434d6335d13681929edee08792a667f01de4b49ad9339d96e1ec11322dc994e8385413e64a72a652e12e992dd7e55d61132879ec0ee204c22d8fd2f3b60c4c07b4e8a92831396bdc21f435fa5c2352f114c87f1ef190b94ba64444fe6794c19f2d446667b82fd2f1187d0c92892b3d3a4948ca75ee7b74896c75112232950c46a522229f2223f3f88d2527f44687331197a89a8e192a4c3fbd6864a4a29359cc7c0f31992bd4f6f724a12e9999888ca444653253dc3d832b))
(k 8 5 13 0x548954cc8c495524ccccfe0a92228114e668f4b892cfc9aa648393f4ce22f93985bc3c11e7f88a5c475114bbbd0627e9703f9952ef909d3fb942652e1fc97728974fa4d721ea7f25a7ac8c2a43d532e58d9cc9589d151accb5111527293ef53f88abbc22b3bacd052e1ea4fcac50e5a23a92bd532e539ccc4d888a5492a7e5644ca1bd5ca29d2e253150b72507f9492992cac928998e8b749652e587a4d82fb2668e8f58888f11ea9232e97b89d0daef03bd1299a181ed36694e84dc8c9f91a7348b944793f3e88f27e7d918774fc72a7e9939aa6362a454a3c4e92b275ca24a7d0fa8f0254eef74191395a65531b5f88cbdc6c87c9ca998991b237152664fe4af946a5d72ab))))))
(br 103
(br 129
(br 136
(k 8 5 12 0x652451e9712e12265479fc4887911f3f4bbbc4a8929ca8dbbc4a899729ed22b30418de911510c275a7a864a24aa10b377a54fa4648c9a448a3a7d9fc308f6a11f441e723e8f9246423edde9547aec1564a08753c9632256a746443d1b4fec28ccf66a1f44aa3c494fa9f3f91d089112758e8fb35087488913e92112db692d9090efb21a839b27d3fa557626420d3e7f1f2911420fa7f4c91949d23250fa1f5420fa9f4483e9fd3214e3e4fa630cb3d485233521e9087d0fa55938a7c6d2b49d0f1437dc84fe9557b2c4744b88da449f195383c976833f8a1c9c9e9231b7785793229c8c9b48c95e2b3ac740b657a9cef3aa4432a364e519ae8448873f9d6ea7d9a8af06357a445da922ec9e23ece276d9ba8f92eb1996863579f64a12ea7a1e53e4aa706d20c3cc75327f2929c94725e5648c9c9e53292bbdcaa3)
(br 146
(br 145
(br 81
(k 7 5 11 0x3e87d48d2435ce44c86cd151d3fd44275b23644e94b4c89d6cbd41b54e29ea731a44ce2751b277393ecd4395ea544245673d8da56ef12b2674f1033b33a8a3bcd91b63a3dc2dd3c7b94ed94888ebdc7ba768eb64fb1923a21d224751e25b1b2ea96d151d5386c92d1968fa591446cd623741a58b38ca344caea1165a4edee4706ba893b8d92d8f96cfaa9)
(k 8 5 12 0xef4ea7c1b2ef33819d0eef8d92b46d3a47c1dcca7d21c1f4ce55d6bad848cfe367354acc4fe924767211d9caec4ca8aaf0fa5368a4e4d98e9fea2274f513a910af8ece42bcfe990674885311d9f9b47aa744e99cfed99a8a28bb2be3b3f0914e94f4f8c8990a2c64aa8d1024ca444c93aa284948abc3e9221949d0d67d57891275667f09d1225b1a8ca4742da44b2244359fcfa9f10f3186b488990d7353e89140a9d52cb11927c476ca1f44890365a7aa5962e4186ae7f1728ca748c8ad9f42da466a47491b2aa5768f))
(k 8 5 13 0xb3176578af54b2c3957654a3c5983aa7caf2ec2cd1aa965854b2c5c8ea2354254aed1e585191b23653e751619c92b548eae514f21cc621c7d5d9b495a762ecda5792b2766b728ad4735276939278f8af244b309720c7b95e9193a8e32197430999584caccf75f0cba18bb12257b2ca193d959eebf4d15f5319649e3e1ee57a34991f42bd96918cdacde14241aec4e9192329d1223eaa5669913a0b947666236767723a48aa5768f24221ec61533f1ee29e7e9cb663a4fcaf3e8d915457d741bd499ea436348b2c464c22764e256e514221d766d0af358ae3a574faa39a8bb08c9542a5ee915da3c50cfe287455d96558c123192ad3453d4d52cb13a538e51069dbde8a4ec834649d3ea8d02f9))
(br 101
(br 145
(br 84
(k 7 5 9 0x15e479bca7232234924b5192cd335116b5393f99c3c5463a2336199890ad72b4654e550fa1f4aa1545851a4c9b49229c25966491469925a55a88a32c29396186a9c8ecce1f3511e1212ebec993f9212425d0ba7d264ee3ecb323c59a64de95)
(k 8 5 12 0xd91b30d11d365f62c31da29249c9458687dce451b663a1b2951b3450af9c8a16cc76a28d2426ca72525591617ac748eccc4046b413e8af08d3a890a05eaa353c9c276424b49d3b851ccca7a284fcba0ef1d9cabd2ae10a33a8fb2e849d4e2449dabd6c40cce9a0eb751025d95f0117518cea3ee025d4489d1762ed126d0af809f4368b6aed2b2c93f2ed12951f64cd764853a559c8bb2b25093f4fbec43922a76ccd4519359c857994519d49ace54f190f54648ca0c9f4e8309dc245c26b5789f08d3288dcd4da3d4f2870fa4f83e934da15c2b9b49f3c9ad460dae12027d15e27d0647848d344f91e9d9a9d46ca54ae8d64789d1e4834f8af4abd4fe99))
(k 8 5 12 0x4ad272eb1f0a0a8e0e13a8f10f2ea555216443ca393a3e0ca9d4aee7594cc344a95244c8436857a64a7878a71ea0ae8f4ea64eb190a74a896a8a29e8e95908990914ccb42dccc538a3147474c8ab458c8548fa57933514cc50d337dc8412275538af1ee3aa45331914f0eae11c22bd2b39538a33e92d2bd331f9abe43d5324783aa7e824d48f2c2750fa1f48da72fb3f87d09aa24fefb2ea557629c4fd477a9dc9394d9f8fb2aa7c133437a91b29c6f90a555e1ea7d12d4c9744c8c6584da4cca73ad1c468ea18cda3d44ad432cd05321eae13ecd5464844cc7c8fd1c545f2468236fb44c86c24ccfb43cba4ccd454e8e3ec8d1f65d0b618d4e2cd1a2377f47d866a55132264fb2e8b323c9937a55531d))
(k 8 5 12 0x9ca55f6a79fc59448cd5f63eaa5191392422749fc8cee54552fb9ab847d94259552272fb4ac74464549be6a4ee3a26a1a492475b227e8cd44e6a927a405ca9191a643853a13b21578952433909ca54fe0ba9554bec5483fce4692a52a7d12d2a5f6f95dc1c7c9271c229b2d05d40cd577231ea51e6a13aa2c3454cb69b3313554d04fa4d444cac9ac643cbe470a562a44d35c8d320999195f45050a64dae113b968b6c65c22672b0c71f7c9f448e8a8e83c8318e4db1d53b96721b48c85b938ef8ea9c2a429ca13ca663ae52725ac86c9c914745ad42e14c886c9c1d5cb1d53cd636a3))))
(br 125
(br 136
(k 8 5 12 0x11b9a9cc3d8a1a6e367f0ea968f9a1889778890e63e52277286810e606a61319d5360489965a1ea953fccd06106ef4c84865677d0c2372ba194341c3cf6970fa3f92a1cc3e8e6919fcee4f43ea048377841a5423a63a1890a844865a834a9fd9649441bbc778751f32d0572ad0cda9b087a1c8e43c8ecb5061dc8720cda1f26308a833fa556ebb0e607f9fa66461cdf207b9b9cc6593f4dc8d3e4fc20e7f23087a24f53981f4f59fc8cfe990949de4248c6141add2aaf)
(br 91
(k 7 5 13 0x25a7770cce1a7f0348a79052a6343c22a7729cccfea909504f4ac8cd21d454c6c3aa75c223c47a7422a9ac8e361fc4764261ba8aac850d56430c7672956588a9a49a93a7728694bbc9289587be5422741560ef908f92aa43082a98c773f8610aa7fc490d9ca565a0c25d7aaec4847f2a45d81e5365dd5e1a2249c93946e5295909de462869190730a5506af)
(br 101
(br 84
(k 8 5 14 0x10d379cd32156a198c43455c865e43e524863a732e89edd459541274ee2a2af1fe0f0d91a544cc9784c9b33f0ba236c26caec5dccccb2386899c8c7ba4699c860e2746523b6115e484254aa490994e84a5329d3e97edb078d87f0ba1c29d57899539ce1f35107a4a8650c4ac863a2c73f11b0ee8f5d92111aaf08f2d95926b49a79f4bb7509f23cfe2ac3647f9fabc32a440ce7e18cfe8f2ed86471510f319432666f12247cd4e643c83be48aa7a83ca40aa489dc41d32364a67d57c8ec609120e7d91abe7646ca8ccc46c3e3b25)
(k 7 5 10 0x13943aec15e5d918af8e86cc8c2bd125d12383ce66a7f05927e224aa5d57b8490a2a242e148d5e9f09d0924a93f12a7d6cabd1a4d49512a9915e2644cd867f593f89f2548d2ee3a0fe9913a0ff2d4c93e5652aaf2edc30d17652ca5cd55e1c3339084a92f4fd06af2ee1a11da188ed0d06bb12941abe1ef9))
(k 8 5 13 0xa187f7ca6c34a1a1cdf23dd563853e9d0e11cd3eaf1de4ecef9183bc8c8e8a936469476c21f27d475373386854c8c27d3a52cab54bdc1ce660494aaa50d028cd5524391aee0e1770707f47439b8470a5c1a53670a74ee6cc349183e923238a85d4a892a6ca8a4a77969256caa4919b22871d13a50c8e2aef8da3cab899906970799189fc8db2af8682bcba7312e8387820e669703ba5dc32d07f3eb6497a7e36646af26a365530f928a909f4e9250e6ab54bdc26b234e843e523d646d94d9fc25f2521f29398a92441e6ae2550d6ca6e46af8386d384399c2953bc15e7d928af26a839cd2aa912a4364627f2327e91a555e4a44ae526f10d9f91db290d4764b2306d196c33554a6e3699))))
(br 135
(br 101
(br 83
(k 8 5 12 0xc649e46b309599e6af901f6221ce43430d6958a4a367512b1a9f4c7234aabc46a561e52b3180ca95a37110f32331a441e6468d5983199432c8c8d0654dc34468e60ae65319355366611c58c4bb599e56f940a8c90a664ce56102a316e465337c9ce5e12540a8c29a8151dac53666f994933266f909b379f40ca735ba263a1f4449028d99c19cdeb311a448454950247636a307d339c24651fb5a4a2cc928a2554fe6626644c7636739a88926c194c627e994ac51a6cfa264f24851d1bce944d84a4a4e1d27d8a8819089a9f44ac9b1ad244fe9b4592a4646a9)
(br 76
(k 7 5 9 0x92a6b232744047991abca1a464ac7357a544896e5787d155889e546f910d123253b88e87d9ad0cb72d69b398790259f4ff2b51aa48e87b1524e9de6a464a950c2766a7b3984192c7a88d41cec41c8d46b3)
(k 8 5 12 0x12a475234d9470d03c96d76204a2cad46f905ba0c961024696e831de762c30d1dcf591acc2469ac353a1cd521028311b26ce6255065d5d840a6ef908d549030d0817c83e69b354a5532b5188a8913baa4b09ea0b70d3ba342750d919fd667d1f21e43cc341fd2b59a85762ce5b16e4d9cc9188dc8cfe4aacd526f03eccc7491d23a7d6cc8c28cfa814d93a0918888d918f53ea8c08d3b9076391a756616ca291b8eacc912528e8af0fe5d91a6c1a92250c2b91b3f9454889127467235782349d3bc8d6626b070c60c70733cac4ae4691518998a395ca51d12b318a399a873505d5791b15e3519947234d9f55325)))
(k 8 5 11 0x2a45389aa9e3ae523a958a31467d91891a6cb728d5221a54cfc26c9d8689d13a657c8a2a8495274c2b703866a9d7c8a93ea8e66bb039aa56e4d4fa0faa38891b1473914711958518f54dadc28d371109172a1b1b9193d27af51219e9ea3d6bb4b091466232b2564d6461b2658ec6d4e23a9dcd52323a0d272c6e46e927245472c8c4763735509eaa314d28d1a1853a2650d4d88ecf636b70a713699488955d88dd0c1ea794c8fb3b51c46665443ecd40de7b4e9472b0a195d14518b72641ecbfd4e6aa18dc7428c6d1464c89b48976571113a1dd522a4a1a6cba0eea91ea9d5b88da6cb1a7426cfa48a3a5463ea94c84da3b11136a1132f551c8e4ab3))
(br 131
(br 93
(k 8 5 12 0x5c84aa82e9a2c344da5a13b6da0a72e525729232908919cbe47c8586432d4a84adb5ca25694936957ac448d972244a1106508ef394e9297acd49d89d2ae66146ab958a2c8c2742453b3599be47c85b848a766af9998e591d9c9189abe5472b30c9448cfe364f6998236a251c9491933494afa46d951ca4928cb99896a8c2e88d10d1e772bc49533a693acb91cd5524ac9a92b330752bcc61fc4d9743fa3cee077abcd43bd16822e44db645169aa94d64a514a0d8c1e68b4d29a28e6a9d99c8e1a7d)
(br 101
(k 8 5 13 0x4fa8c94a9618c22aa547233e49490d203391a90d05395c9e222471b06c90db18b790ce46c96f114aabc48822abd1aa937d042a488d0546436364a4a9958518a393ca45194d35a36a912928ec6b5cacb5c3646991c24f8e612939c6c4c93e1cd5258ca2aa6524edf2afa989d2a41b29dc08a59fd194d53e28a514c68d14ba29fc26cde1fd1a46e6a7d54abe461113eb649489398c4d4e1abca4fa9f1c252d365144a6bf633e81ee81a2ca676f913548cfe256f71477ca6b4b3eaa547251f24f84ccd4b709b3fc8c16e9aca672951ea496529f4e9214ac4684a90cde1bd36f70ee3789aa4b234f86f24a49503234d9fc1022e9334b4d84eca494c6c40854e531b9a9dd56735489b1f43f8489847d40be424b233f91248c9a9154d6c24ad4b929141fea619c22aae574d3eaa43c87d708889f27d0919f4cb293fa7d4733)
(k 7 5 12 0x15272c8c13e4eb95ea2644c8e62664e690e5338e54ca747289992840cd4e526a4d6ae90d05253baa5ee152952343b8949cc8d24d143ea455e13e3951250a643949a18d1e18d432505798d3e549f54615e2bd2a11ea9274ef35091548a9284af3184ca7419e661b53a90aa4ef232423a53a15f53246999dd211472b54ca636ab)))
(br 119
(k 7 5 11 0x24aa13ea8c548a17482ae8325136a151c8c0baa328691c95431b26a929255b84aaddd204ea6cab6ca8e4636425c4dd36d98eccc91aac5484cc663e0faa71fc494ca4cc75b2b304cd254d8a748e9f1d6ca8e370d0f53d82c9f5460797aa8e460955dacc1e4329233aa9e3a2645594e2acdb353ea8e3711)
(k 8 5 13 0xb34749a8a307555c65332308f918fa0fea9136914cc6c5f8e9286cb07f9ba8d52252a115294b2d661471b0777299649a0854a8c274519f4e58d8cb1434e8a927596b30659fc7d2e8a14087aa053aa395ca41f5364e814d373fb28ab1eae54791928494b94548a12ba9d94cad472392c5428c92ace5609954aac54ccc256a9999762a54626567470a3578b3167336ccd6365851b2361b32b59c942354623d3506f2a33f36a5553336584cc59c95472b1521fd259581f4f226a8d5989599c959f502a30da5446f4a94d0b34ad84faa999b2df30d))))))
(br 112
(br 91
(br 125
(k 8 5 13 0xaf13e43c4fabc5d182f554831aa434d5e60a7cfe89024e8e5b23b515484dcee421134f926d325a9987f89aedf221eaf2521f293abaedde790fe2ed4648513092b4e670d4f850a8c20d461e44f50aec4d4494ef2987abdde752467782d9d432a4c8f4f80ff0d4c9d4f50fe2a5a624f470ff33868a32769387cd4ee9d0d228d3221c609edde13b3309d5d9143fa6424d3a5191b265a7070fe24c9d32a522743e65f51143395dc3e6a093a7d067f1263fb044d8a15ca8c0ef41995263bd420f30d4daec226f93f8872665e12141c4d3ed3929b4153ba9331b3f93a4a47f16c9487c8f53d9ca0d5e2bc49877107499fe670d60894929aa8af253399ec844e9393f93b90c4c1bc893bc35a695)
(k 8 5 13 0x24d760833baec51a66370d15227e454653cccc1b5331b06546d327307f4ca74495062a6a90df218d90d28207f4ca55534511b4ac8646af6586f01b66acb8c8931262426d3fb2e6606e99126266cb4c893509b64af901b63f254c847e4a99a58998d8891354c8da8365aa41fdf21fc3d92965a37210ee1fd9733379329569c1c998a14c95350ca9153230a131883778833b832a0c4ebe4c3335d84aa649993f126777caec4ca744a92324c31a2495538419dc4fc4e9dcca731254d60f1f4caa5970f095548952748fb4c3baee1a3e432da69f2741dd962a4f90ff3969a5445526274c14a986660ee519de750fe6086b69a55320e66d0734c824e1e8f099369fd96a91f25081fd96f94cb4c0fea91de610f2185066d49822be542bb0999d926114ef50896a0ca13aa8e4b13))
(br 101
(br 129
(k 8 5 12 0x2324767e2333f2335d998838fcd424f3324f498691f9089693d379d6321322555f1f07953933191331b47d9a92b217c895182379d41b6732d0fbb09323049936aa49c8874c8f5549467d8ed1c8794f1327729e24448a64ee2452a8f15e575322544aa66be7f9e857a644692aa70af539563e29e7728c51bec0b6a2984ee3052a4fc993d44ca54ff4728a1464c9dc609229547844a8c9fa9c3692a993fcf447535aba8b1f4390f47c7ccf44c922464c1aeccc5d92129b2d54896a45215792d245219e89b132b318251e5aa999bd4998a92a848954da2ec4cabc2be1e14e29e7ad37ca443591d1226b41846d06ea47c9ecccba20d32a932d1499854c851f5992147c90d1d5e4f53926c2c921a082eaa49932abcc643c60c7c3063eb323aafb582e848c6e7aa947a54df23)
(br 135
(k 7 5 10 0x770f929b0d3baec7aa8c2edf214ec14acbc494ee2642aa6af914e95958994cc2347757be44ca5618c9957a547a841e1a634ad1a12a9b0b6494d6af24a1b506bb3baa4de266650aa28e6af912b4687a9de660f592a343ca8d4e28d32a90de0c2c15389d2ba993fa552723)
(br 125
(k 8 5 10 0x488fe55a4649c949282cce52b2104fb4e3a2ec3b93ed34a6aa09e9fe72d34a88713f6303ece53e97b4d3f92be428d5e4d44187d7a8af0fe9f0fe939fc955234c4996334e8ea30912a93f94abc4bd355189557c8df22bc930da92a8c175255586549526a90af2c86f1a6932ae4a556af2ea544bd5e4bd469f90c1c24e7e2ec2766a13b3551aac274535a63fdce6a9f09d9a890c1d2a93998f910e478791b53f2513e7508f08f49aa4ca1469fa1c4967e933baec8993f4a84dd532520e9549889a0f33097274f9fe8f0d)
(br 131
(k 8 5 13 0xa315f450af48d2428c55abe8f4102665e9d5593f49ccc272609640d30d067216985161a46e4323579be820771bda6ab0de304fe93999410feaf4ca5424a6b0df335584cc9426525a3cfd264bc49843b4e5f255189511997dbc2aa8e3a837a8e8d3bc955ef906b55c86a576312b210fe90c6d5e23e830733d4ee8d21a1dc731b64a990d33385d1124c914f5048c84bb151a634d4626a731a6a3a5c94be7d0a0cac255133d0da776986d2462be76958d9bd5628c1214ad0533699bc28e1a23e6592a6526a92522528305324e964949d132c1418c137d1e662c6991351d48a835789324475125368ea9912f2f9339493312599ca4d649492ccc9aa2a44e820452c9752f9e64b57a39f5469f)
(k 7 5 10 0x13e9192611b1528e8f22a28e4a9f3e85065f6111bb0a661ac468ef65929948d93b99a54dea9133978a948cfe0da999147551a641fd190daaecf5a609f1bda6950b60de0de554fb4d2b559984991ea30de24d0ebb1431f0934f91f4bd77631773f1339789fa5e873023a8a9368fa1f6729fa3b4e4af9)))))
(br 96
(br 73
(k 7 5 10 0x37cac8cc3426af7599f48a881accc241c1be06b33ebd43790769836c95f6226fb4f92311a2c87b47cfb135994d474224fa276224a72bcce33358195491891c1da609995bde2650495cd4a0a670703796e8e0993686f224b747b4853a66599cc760621f2b2470d28e9b9474a6869cc75f695)
(br 79
(k 7 5 11 0x1259db4c4a91d1462d9191b4972547e8f1323e8c8999cd4e47d4b0d6538a331cae8e2af3f136f51394a86f3ad1e3a133328db350da2664ce5b193289d7a92a4b2662a5398e947137338c9be770312a4e50712b0d37832a5a3fc34968752563b0312a40e26d328e8efb)
(k 8 5 14 0x10da0cd4ee7ac6d4643c89c357669847d2b0d1ea0a33ec35768990d7dbbcf72f0993289b28c2bcca991326d17643d364f546f58183d6069b1157a90f125879f6af40c81a2af53aa8dde27435a644954653bbc539fd6621a990f54cacc43dea81a9d2a4b42ee3e6917689892aecef8683ea1aa3838a3135868a992aee1e770a283835aee1ef523a87853e1a770758cbdc51cf44e5771f9a85b43c77a7aa37ac0d0e4343fabc81b4c1fe1a12b076986d43d3323a2371d31a54878733bd0f99bd6069b09da49f62744ce3220cda43c7d1b537358188d3ec4187711f32c36660ca4791f469ae4b0f0d68d92d7ac0d52bb23e4749985bb588da6d773523e29f5712666f581accdf23)))
(br 93
(k 8 5 11 0x1432f08ac4c7dc8e1a0919f81be92fb7ac8e067722677a0612387a06f520645557413e90307db0a1cab03792646f57daa41ec7a9f5560fe4ee3313498932760fb3b49886a42ab0c23fa4e8f130f74fe2628f3f25ab0c4c24e930f86c8cee21aab049d1e1afb05b484ee1063fa426549c4c87824ccb0d7d89dcfc771574b3ec8d532510f1ea1b4793ba1c479deab21f3921e77845626879de1b2f3e92d1131b0a3c34ee4e606870ee40e46753d5f64d47da5a872567d8a9898959f495a26f746ddeab10d1f35f25b2f8984be5b0d7d8a987c8c778ef7aa4e4aa3)
(k 8 5 13 0x46846c94eeaf093c4cfb7ca06972067da7c8696608a21b13599b64a27c9da36b321e9332881acd3a2ad5e025d43258989724c4968eaf83be4919238dc0da69902da7c4ea4df621b2521b1b3ec496269755a3c2069f3e8ef21c40d0f3911b8198cda10d598934f9e41fe26598792848a6d92850c949d04fcec86c8c93929f62a44cef1df1511b8191392925142ef8ac8c46cfba38ef258929b428f0d929de468715e81a7ceaa30de4f8d327e4a20ea90777bc4d1e036aa60e59c6c0ee955591b4bc4c959f224af923f2f83b4d32bf)))))
(br 124
(br 91
(br 125
(k 8 5 11 0x96c742ac3c2a9579289909f294aabc27c89a852710732cb5460650c6a13f912a399ae425b2172857c449cc8d210839792f43cb52a15f1115e72c8c8214f99c8c496671129b0f252196650ef3bcce4b13096c46464a6276d2a887494e513321e4a72a34186ae2727f4a491a1c9e950874e52a1e4a8c4c3cc3d26969963abb12a254a6a67812a8935c85cc9e4a24a29a938ecce1a2521fd322527f0ff4715eaacbe72951422868e1529f9e8474fe4753f473bc96262e4439544383fae5332525e2e47792a344bcc618cfe13e991fc5863a799299622d3)
(k 8 5 13 0x10f2306c8af35c8cb96988d13a46d3451cb99fa1c610d9979729925a21d2d5c8438cabb10e24c6b0873bb2d1a15e771ad32d3a2c8e4a51430aec499121fcaa54c27cbe9614283185761e5590be9312a5368aac9fd96d399c1cb29298e84e994de2748e89d37aee461952329a91aa43995e2a4af8ea644a43b9bd761dcb329aa70f29954ccd970f06f255a62541fd5e1fc3c995a745658549295d89f09f65a65a7450993f88eca57613e4a4993fb2da6959987f11f32851126654ea8c3685ca651a2e53a09d264a27f2be96d313a2754627ca11423ba341dd729d699ec11d3fa649991d166a13fa5e1427f9fa35a61dd5ecb23a4e89d8689d37832d5c47d2c5094b57d344ccee23357a2d8c99a765210236b643b93a6f43aee4b13))
(br 101
(br 105
(br 137
(k 7 5 10 0x7f57a4459a642656627a4c9dd5e4965e7b02ccff454fe4a1766f9d8b7a8e5e8706b4455e23a953792f12a4ad226f9992f1233f0af35c8c1b4fa489be4aab0fa3f88eaaa6d1121f4ae26e7f4ad168e48d290fa75ae8a3c74a3a7f55037c74fe957d84acbc534ca24450d54ea4a8d41bc7f328259fd2b39999234cc3ecbc8e83a9450e164b3489213e83ca64910f27d9cd1e4a9f)
(br 131
(k 8 5 12 0x14d999250fa3ed025d059a2a667e7f132929259586f99aac4cd56222329467d0cafb14d3e8d91b68b25498731ac7b5782ac36a6cafa2c9449bec4881bd4c761228155cccde147519f428cfa24c37d1cdb4553c5d8939fbed0f2f25a9a8ab1bc55d3e662bc5792f57cde9125e51d5e7d0378fa9126ec62ec4d9fd0f4f28eaf82bcde8d948469ad560fe7d2523ea350f459281b6c69cc953525a4bc96abc8cd3e4a9aa44438ab57895244a792a7f152af9e85193caf97d153323)
(k 8 5 10 0x914fc438911273f99cec558a6a4e6603eb649e9b04fb0cae4b2f13b9f92524b474f892a4c4492d9e89ec86769f9b93f4cd551124ce7a9115e928bb99c744f67f5997824e673b1334f892d84a685b4fccccb2f86bec10653cd63227afb27253c843c8ea222914cc666e4743cd348884cc767b6b9593527a4f5114650eb8a9c475b29b8a910f1d27a918ca6413f3753d222349faba9914f33a1e8a4fc1fc3ea1e7f1d6cc964703)))
(br 87
(k 8 5 12 0x9b02dd151b130b68792521f119d9258998c0eb3592925054c96a651cee0e4bd3f12525f2183aa5f64951924a4aa326f89aac28e760fe837d890d148f8a6ac26390cd44888e9fc919a92a998191925454bec8fa332589a7c364839566a15481823e33451dcaa6720e8187755aa64a43d6114f43e0e1126b1563f3525211626819074a66b253e93714e9b14f1920651c7f28e913b95d4d93f40c29ccea3a463325087a44c641d0f2a89143db3353a93526b6125b1123a40cfe0c763147a2c0d0fa7a64318d64de06a70776c84c9bd5227e9f3fbed2b23)
(br 81
(k 8 5 12 0x10f07d98cda4110d40c2ae670796899a770f21c4be1aab7b9f412c44e87233c8ce19d5647c9f14e4f8cf6313b50e5e4bd56f73689f22627e0f6329223d56f73e88f41d6320e2ae32f724641c83bde5e6d2861ef353650e2a5567d22c9451c7f8387f25ea71ee998783ecdc97cb5f62773727697933130ff0714d3b94e122774c8f7277439cc3e8a25a7d113a3a3c7b907a9cbc838f731c7e4a3dc7bc7c7ba9c97bec246321f483a6c1ac64f241c5160e1f48d8fc8cce23c95a872f28644d1e3fd1def2543891107434ba174fe41e6a107c390396aa64a7d02e9e5221e4c644c94a072d02ec94fa7954a64968919fd2f9abed3e650fe40d4e48840c8cce277257b84798d561e43188326a7d919fd3e75)
(br 93
(k 7 5 10 0x2cd19287291662768d1e61e1e44d4eb03919bc4694309baf8b1d7cea58e266f9191120f231ee6f4391f25f2b13f8cc1c21d634fe864bc578cc4d27251063f92920694c95521fc478910d4fe18e5e5543896925a6dbc99a273f1299fc8c92887246b225487887ab9552d8ecbd26fb)
(k 8 5 11 0x7713d91c0c4c92353c3c15629cce599aa3411b3b1499acbe1a2669ac8e06032cd5272f21a2666b2387a6c4aa4a2571d0eb354f89ea8a791373f1365383a94433a1e7f352224d5f621d4e28b374cd444ac4a66a6f53895115330f919fc8390707dcfe0e89d1d260fb3f0834860e7d929919953e534a70732a289a563a990834765e10732a0c8f99e772514f4ce0e21a7d0fa6f4a86f23a831dc3b91e8d0ce4ac773790723e967d92aadee0fe9b23c9288faf98c990a7318b62a87d98c5b9a919125484c66524a5b91a7e06095358a731d849914d27efb2e87f4ca4e1ea9)))))
(br 93
(k 8 5 12 0x2e46520eab23a23b394467627e8d11b075583ba44de8f10651d264855625a999227704d2450f039191d246438870de77489d44388748a56223948ea3c32bbc4addeab02a50f5f47c8c4d8a8a1b2d22296c766a48446c4dcb2f51bec699de14323819134ac20626ab23e40e329314724c8d8c88348818e764b65e972071f1264393b475c9860e3ecb916643c8c4690e2a4be0ab29cadee284a989872c75f72f1724883cc74fe1e47ba451a1ee48aaca71f2264992b27556ef5185ca0c1851aab1ca4465efb02acaaef11a0bb3f2ac467644457d143bd266c8ab246233f97827ef78c91d13a5577a4c1dd1a2355287a3c4c274aa26c9c954ca2fc7ba046c9ee6f43c0c9f8911ecea27e2273f1031d30a35560de912063ba3440e8a7da6c40d1aa943c8d1f25)
(br 95
(k 7 5 11 0x1031a625ca3a7e4e2bc18e5ed383849abc2a5b21b27ba453e2bd270347c9455ec287824def2525651431c64a957aae26136444889ac974389106531a5d273b81812621c936cc74244936cc46770322228a6d929450c67b03e9b5b2516572597c1c4968e4952f4f83e90e59c96562443c8de88cec2453f2f3dc4da699)
(br 81
(k 8 5 12 0x1eed32aa34e8a466ba4ecab1ca9399c4c5093b0ca9d4992d12713a3bec8c89f958d326a7d25d564d4d312d97a5c4b647477dc1c3ecda40c6989f81dac319034fccc97a0625e6399becca0a6c9d33130af4fc0c21bec2bdf61ec57bed3e7f2267dbbc539233ec7da1e8e99b4ceb1109f8189f0faaf899433ec1269d0f727898937da7c2668a478a12bc7b95f4589c8cfe3ed231079985766e99cee07352064adee3dc819ee6507baac4e752bc647d83dd22650fb968b67502d328da7d4f91155c9cc64bc97d1ca381ed5f4731c1c06a6397bdc256a13f95d274276474757c4da725)
(k 8 5 14 0x40cfb1943e881c9444d567d2a849e267daaceaaf24e818657db4c48da612eab0ab4b83a92d3b92331abe8ed3929250fe9f7dc1c2364a13f3b4e89f28f0704fc1d3a937d83de4a49c91cf6267dabc496269755a3c25caf318fe224274fe9f1de244c6937d827c8d4e84fcad2f1313a46c0c44c87a5b2b32c456604536a5c18cef4889288cd8e3e913e91f113aec9489d1431a451aaf5584984fcd6af91c0c3f92307d3dd1d5f130a893b31abe272f24a1f72d97824e4a24609d3b8c72392d6cf747578578fc36a5d57070da4bc3da766d244ca0927b29c3b922ab3a92f096bec7b979b40f52620f25918fb0f6539d6f2910ea7fa381dd226f1267f99c45a699))))))
(br 125
(k 8 5 12 0x25296cdcb18949fd2f69abc319322bcea3691d69a8c89835a26c648cea27679113335187f0a6a10c61fcd2890f294cbda62933d20c9186141ca4061279a65243d291b47f0f594a863652515226a9ca55ebb4ac84ac875a6816d2aeb24a1d572a3112469593a86d49836a1d2abba394d2925cc945d85ca8ca4a7da6750993f9769599c3407b126634490f43c554604a9ad06af08f224ea4a9294bd234dbac1d491c56b2a36083ca6c4de2a892a64493746e2b2924a46d25456528d21e3692f21f3715f2194a54419418e889ca490cdd2fac9d576ef)
(k 8 5 12 0x12191abc96824c8396cedca246e592aec92893998991ec49542bb72b4c3d4a1a65ca132a30fe4cea653c92a6e7e454f5a4935132bf8db05670f12abd89926d4613d7a94321e895c89aa86650cab94ca8cbb8dbbc518bb4a8bb0d336a7c5ca8c3a8659d55e4a9bc398575b2af6583aae492cec1d5071b51a661b130bb7796615e3f9d53e1829f0ea1a6754f92b0d9986528e91a1c225a67511927f231672760bd45191b4a43aa532309594acd830f5387a95e51a670723228deab30f560bbc46857c74ca28c1fc7991abcef3a837a46af4ac3532eb))))))))))
(br 76
(br 103
(br 84
(br 89
(br 141
(br 142
(k 7 5 12 0x156ff1fee93dc26d250f29490dee52c35c8c2dcca7726a379035f903b4a1cab338b71d20ab65bfd039ecfc7bca4e66d1fe95873aa85f21d3b08b2f85f3987343d4c1ccd6b73c9293fd9681a8c5f8fa22e96a2cca3a4f72828bc049fc0d0ad9123b29236c9234d5ee365312a72513f92c8c5fa2f35a58a1d4cff48cb095399cd46592a4253f42b967b0f)
(br 154
(k 7 5 10 0x155206a3276e10a5a326581a442fe62246cb7f8af8792717f1f17f3123f0d3dc22cca6584ecc49aff2bd4c9e9b2708fd4093d1fad913d365fa33488bf2053a4a851d44fb4121e13d197b90fa884f9887721e4fdfe08b7f9dc7332cf5228d)
(k 8 5 12 0x84a3484881cec9fc3cd3652124f4f7b59094f484b6e7f2512284b94245535f8494e6af6dc5c98880a44d227a7317e43d3a212ef9e934819b73f928db4b44eea73d72bfc9e84693f7fd4432c9f995fe32e133d22f6592b849f87fa7b252689fa549fb9602396662124d0a3c8e0608592935ff3d27e4693f72c0522254358be8510b5503ecb64a1942451a6b42935461bd1727ea8c8c0d4d21bd2b016c8bf3847d070cf51a386ca650fa6ca541b69146a15fb411331b48cc3c2050fa58fd505b63fdee7d0ee6d8f77f97f31095d2cdba89df0992836c050f1de7e901aa9f443eab314a9332330f1467fa1e7d21e65c25cb29)))
(br 135
(k 8 5 12 0x3664a7d12591c248c8a8abcfb3515e11f2be8a5d92ca49284ec95fe32ce527a2bf619fc964614b728e58489ba7a95b969acb12bafa3325949a495865b6e4a3a4db8b93d32ce521b450ee29c379349e9deb61ad0d9fc964622c0de8b26c0c22cde36ce6af11622cde39b2c398b7458f7659de6a4952b073ae923a692392b2e528d08fcc51915e24e66db7e9432625166a84cac394f319276196561cc9bcccafcae9b2965be49e97e1ad1fa593f212425d24f4b0d2e4a6b12a849352973f92a6e461f4918de3b85f51a141a4ca3786f3e8ee4f27612a6f0ca5f49816f4d9b85fa19943a4ca2065f42cf49a8b1ca3e898cfc7b9f4720e6061947da19cd971d)
(br 129
(k 8 5 12 0x4ac1b4df592ca4b44ecd656bf0f7468428952fe8a4911aa3a0c342766b190856c9411b2a0cac6ca2e3f1d22e8c91917e8cc5c4694b7cc7cd613d2fc5fd6e6b1f2b2244d62fe6a256031746516fd1164acee4748e8818c9cc8c9199e9dc8e0a29967a79c6445a668fc76963e51d1948e8d923f3d32a54de1ac469e4a0a441f49243457328911e51d8ca8e46cb046ced1f52df223f4b8e88ca454123e3667f1d918f323a9188b468ef3d4388ecfc4767e08e9ce7e776591c849e68ed2c6c819e9b65504d91b2ad8cf5735c8dee2451d0cc848574246a8fd2c2b8a8a7a6b468812827d03139a37022128d27b4111a204cb8126c8d4626b2b06b9a99c4acba42a1c8f86d1f28e9f48ea14d6a31416c8810de43a1869282ff1ff1d42845e62d94ea2d7f25)
(k 8 5 12 0x1a480943235faaf0ce47d46136a391bbc65a6632c8e84d9adcb2304dc8d0b3351bfc3fe3a4ae1a0cb9ac064e21a6549c3e43ea1e1a2021e61a6b8ea14d95188c91991a3f011d30d57bcc6589d96891a464a3960248c46a9a12665ccc58657477c92b19677cce522bc9486d9fd96472584919045dadb23664b2b135a8bce1a3fc42b64728930da771cc2ba6ece2132b2fc8c17f47ab9b209aff12bab9b33f91c940ab929b4ee3651610aab42666cb24a21d466cbce3af7))))
(br 95
(br 129
(k 8 5 13 0x1f443d1b4b9948fa149a832cf5f223ef90d2425f33d2e90907fa09a6ca4fc948c86c9f64a0d97c9fc1d84b38c7e565954103e99e82ff07d388797fc76361f4408e23e436892453ec943c87e8fcfa1f41f9e69a651257b8ff8e8a0bfd1d22a14d6a328a13b253484ac6c4ec9448a4af7a08429a4274ca9f1b27e931928d9404fd131b2c969e2053f418b8389b23509f838fd0917e9341bd22134811be2f4323edb929946ca55f208b310b29591f41c6cc6c869513a2750f7c84d2048a41c3b8d938bf49d2024d2f8511b2431f24d489966a12b26bfc7fa145184d10ad9a1c6e3a8b)
(k 7 5 10 0x4d450516435ee45c92a3e7d11f38a2c1ee7d379168521ccc9a8959f6520faff434205ff356c92f5045bc74a6892936829783cbfe3b2b42a8c11709034cb445c7e82ff26e47e1209d34a2e1e5399b6c0fd929a43fa1636254a0a141a51d429fd3607d8da566b11d3591d95a1546f3))
(br 91
(k 8 5 13 0x8b8ff0f0f21c60eaf2661a434ca443d177e887ca60e934aa2c1fd5e08eb64cae923e46c8dc36821fe3a1ff1d1317ec6d0794a5516f308eccc0d28b9ec6c41d5f234aaac1b214e1f233b89490f39487cfcd73d21a7f9231cb1d87ba483a54fe11f435d24abcc396523948f1ae7a2671d21f294a9a51643424a2ae6b3d8dbfc1e66626b3d8d92f38c1c2521949fa9e5e7913f97ba666194329c6870f39b2c1337dc2453c5ca615f45133458e71712923d1639823d1639bf6031b32826639994d28f29e321fd230ca1fe6a732561edb21a52e3a8c884c7db61b4674646c90a1de858e99636116f30ef8e8ca23b012fa152aa3)
(k 8 5 13 0x2530721f639a8ab1f28e93f94886cdcde25f3f237079ad4df626afb092cfe3b0fa188dc244d52926c94cf61f636d9cc0e2659a8db8f897cd6324ad2f0ba2567e4913a7f86852e8e495b23ee525d24a254e26f14ba3cd60ef324a6d92a4652b1196d87bcc50a4d10f1150a47d2b3d7c88788a8508526bdc3fa563a2447d8d6b493d1ad22f71413e8e28c88b23f4543ccadb073389639ea566b030850e4ee0852691b949bc37887b94e243d367f6d885043389dc879fd2a43cf305712f98acb0f4294cf24f48dcbc4283327cca3ba7b3f127a081967edb065a69e470cf68a29a6507732cf5230312f3b86da7e8526a9f99425e65a69dec20f29fa9c2469a779ec3c54d6b7288ccf43ca7c4ad06064f427e076b13f299ac1cd723))))
(br 92
(br 87
(k 8 5 12 0x246ab2223f47b9232355a7c3a90a8d8fb0e23f8911fd27030e2f37b8fd21a48bcdd28b0f63f5224287cbf61e2232b21af3748f324645a14798428d72b9194124709b5c95eeb32222dd117ca1a1cc7b0757ca1a8d928b74366a25e435f23293445897c5d0335870c0c81cd48cbe4e73f097a350d7b8b711b0d8b87b3860637a293523297be493a228c881c6455c466a444ca71488610a69d0f93ba143da222347b1272b2c9163b9d4fe3e53d43416f117ca1a22c23914eb551f23a52f1f355868cb450739789ecfe464f5234e92f12b9fc8dc24fc48ebb2f88c948883a9253b8dcf60929453a1bcea2cd1a379591b16711137274e76b4963e1d449a2c22e7f259ecd61edb)
(br 75
(k 7 5 11 0x25e42bbc4449e97e8b87b0c5952b88a1e0e64ad26ef21a112c38888399a7e5e11f1d7bbec1dd2b88849e772513f27e477e97f117c82743b99c9311b7eafe6a451117ea161af304d5fa9d3292d24c3693e450594e8da2764a22d0a1c28b43c6d27cca879e81fd261fcda4b22c359169f5f88da1411a8b7f88c9173f49c95ef03)
(k 8 5 13 0x46c4d5f30f24a4f90f10749a6a41eb31722eff45afc4d60e24e11b257bc1df23a42fe6b1b232f786bcc87a3643e5e116937bbec43e4aa091b43c4b5163fd0d8dc95eeb310f1f2fd4287f03fc644ee96fd49be64a06d9e88b32b0c7727a8f93d8787311f7ea1e8b32a4e6a1e6932463fa1446c499fe83257b83f89f25b0c3fa4c3f83f8657ec95f2186ff18665098a1e4b328ea710ea7f9aa2d7f0323e3de46aa8ff1fe7f23e5ba4ef9929253ecaaa9b098b8730b7429fc3fbdc5faaa1e697d550a3cc22bbe6a0ff4174cce1a1ecb329a9a97f250732ca3f090ee1dce62fd161391d4ef35368349d45ba14ff0d8d83393138cd491c341fd7f1b0f64d51b46898a35359992748c3127a930d2479dc9a9f2bf3fc960621a434eb55127252aa0ce452364d8fa0623e3f9ed2f49cd61edb)))
(br 80
(br 87
(k 8 5 12 0x10f0ae7945911222e521e88be43e61edb3fa8c6d8f90ff358395d49e22f30e511aa2a1edb378e521e951f695b6cff2304a9bd1613587b6cf607b22a14519d437a55c22471d27a4ac45351ee48d468906dc3cf7790ea24e7b6d8f93cd34fe254a308ed452a3b0613a88fb6cf77294c2567248e8a2027b8f66b0738c0c10a83bcdf221ecb72846917a2a1e6f2ae79a1e7711a12329c3d467f6dadc4a91f9a84da8e2246c94a4e1372591c25ee1ec4a9bc475ee53247250e24ac7d3383ecd4f6a3818d98b87b394a9a2e950f23e45d42a6c3d9161dc7c9bd0a4d53f2572930a361eb3)
(br 89
(k 8 5 13 0x3dccb11d369de1851b032221e63a3dd3d99c6c236ba445358dc3c43cf93bcce1df1d7b87bcd49511d1f28587a6c81bbd16d90831fe72a349893d46be6063cc4dc8c95a46f7257334043d8ce9993d495ea10f5f0f20fb3b33c8ca7038e8297298f87d10af993b6c7ac0c10b3d7c8ff8e892a6e532b1024a5ea728671b91d42c8e124748316e4d89b93bcc91bbc3d8409c4ce474a703888670339197c426969bcac918339f66a1f5ca1ff257087d22d1a532121b50a0e4570ae6d72a6e361c47b2343e91b23137112564aeaa16e799ebe4aa84dbe66216f3d8dc7446a5607d46cae4b2909b3e901368c227a45268671ee7b12aa2984458f626cfa6d94cd61ea3)
(k 7 5 10 0x1b4972223690f7c843911223252127511136a5af533caddea308545894cac928e30711691bbd46ab1563e4fe41cef3cc0eea626e46888798e89b0cf0977c6c8d88746e12445e61f24b1fc1c51a8787b6d46b7)))
(k 7 5 11 0x24a1e61a9f13e10e40c0c86a2efb1031b7e956c3093be50d8389ac7c3f516ff8187f2528b8d838a1b1b55afc868a38d9e64c596b707cc349190f45c5bdd5f3314290d43c8797f175048b8b787ca43de1a8bbe64a45d297a879cc50d13132848994e30322e1066713938a2e1ebf21a43c45a3643d226538bde6ab3))))
(br 97
(br 108
(br 78
(k 8 5 13 0x24a81167291130db3181bfc4590d9882524b45d6486cc57e2fd5616e98c350a206599030b787acc813cd343e8bf98ca64a2dc81116988bf40ca5eb172622fd564347d14d69848e96b35bacb314285b90e5fc5c388813e85fa2d6f071022fd563f441c9d6623c478439957e2969fafe628b5bc4e4af91461470317eff8d817f315993122d6ef987844a04359f6112fb4f8894088b5ba1c266b7459a63f90346c9646c98b4c0d44f4a5334583291d670fb490393afe2f35)
(k 8 5 12 0x2372d20434e5a0963a9e48bae87d40c5c598c77f9312623f4fb2510ef58bca431dfe28dea0cea72067fb4c878698ee2eb74290f3d487a067504db1c5bc5dfe29e0626cb787a15022dc40c5b9dc7f8bc81acc9e8513634d4e26e1f2522e46cb33cbd4db1d0b714e2640c5bc4e3a52d133e8a33a91317c819dc929f45190f3fd361469b5b9432dc2de2e9f16eff69c750af90ff45887a2efd7a8c7045bfe3ae9368c7063bfe3ae90f97fa068da8ceb35))
(br 128
(k 8 5 12 0x23249c3c8dadc5b9cb230ea2cdb616ef5051d0c5b9a6372d72bfc43cd39d8877a9662334b3ece51ea72a1d4f1718e598126c7539d4da46487acc878879a4eab714f1716e2dcee2dc87a6d26ff72ca444d2614e938b8a6a9e060d32c8d336c0deb1d1233f60632cff0874fc0cd641c874bcdb5b8970fd43c0cff5988c844bd63a9f20627e5ef341c7a8f532cc78e8499972991bfd46206126b79da1c6389331d46ff03accc8c8b24e9fd962327d49899a728b5b95732c729194ba4d66db87cd4749b636c4399d8221c6dc3d2e36c8d4591d069a9e3b0313e43c6d60836a1298aad8f170a31e502147432de52db1f624ec10e94bd56c78b860d746390f51c244b98e16f0f51ca5b7651825658e1feab25dd243db626c81c746083daeac16dc3d47353a8a341d0f1a626eae206370310e97c5c7e87fa531b51b6deaa1)
(br 83
(br 148
(k 8 5 11 0x77bd4424fb368f57e9d48d9d21d5f20fd7fc451b6da5c74834e2e879b4791a634c8d9e879958d64a3fc7d9e4256798bb6ceac7093bbe220fa6746e1e32c46cd336cf48791a53929511df2d25b1b12d7f9df090fd959de256fd7cc3cea3fc88a1296bbdeaa303c9b5421f44ac95cc61e8ccd48a2329ac4446566cb32877bec9332c84a6a3ceae65d1c9a91945dde27afb63cb4ea26a7d25645df60a37dd94448fa5787a4c25e7d0eb1d87b2dcac1)
(br 158
(br 135
(k 7 5 11 0x6b10351b1c638b751a04e518e1fb035c92535cd4658b7146cb728671e465a06577a835b2cc70f265c0cea31c43c0c438f2e5428438c135c0d7225c32c879a91b0311ac750c7448dea4b98e4d4ef1423cb1cae3d51a09a8da44408cb9a869197232bb04ca16ea118e284469de7eae6568ddc50b111039a8fd25e220a37e9d45ba1542f9)
(br 129
(k 8 5 14 0x1df231de871fe468f33a90a1259ac651d0ea9fc8c1fcda07577b4d1b2b298d31fa88bbc919229f0ce24b2342bfcca6b0e94ba563e44966b19146146ff95c466e31c1946d3393aa3919ec93891a6b258c9351226508d8ca1622db07fa15b6728698972fa162224ea38e88e9d4496de871b651bfe6b1b0ea13f197985c93f53ed63bc874666a6523227da62132b77a16223ecd3232698d3498e128dea751256996613e9b136d3439b63a27c3bcce26c4d9b4f3330ce494dac7222a391b04449a63f43cb4e4a1fe6dcd5ea494ff1fe36c7e86351bfe6b1b07a926d3368ff51c74ea18c1b43d99dfea34687fa8c4fc9c4fb4c88bf50aa1)
(k 7 5 12 0x3e5463ca8436dc2147377c8db13e2169af9938c70a37c8409d58ea18e83e50b2716649c75de32d4d14665c75ff091f296a46799ff1907963851bd47ea7c3cb4c51a347e8db978f59fa15420fe9f0d34fcade61b6a325620db6c70db215fa1253690adb1e58e4acfb26e6dccd46a17f8d31a66507eb4e564fe46850a331e46494929b4a6a1656c177c441e5fe3fdca2832d030bd5fa0c69751a85b71b)))
(k 8 5 13 0x1658cc0c48d030f12591a2f4d21e43c87b86063fc43cdaf54dc74a109d8c8ef34d0f608ef0efadbd48d9967ac64a13ccbc7c8932224db1c3d5266587988b9428a9acad42f98791109b32bd48dae4f9136c77f94f1967c94d888e126ea632c9b91c3c11a7ed2cd63d4318ce7d081a6a6a654dbfe063044ec64879fef521e7f8ff476b32b0ca0da4d195ea9b77a8c1cd8e7791b9b972e911b28dea31c7a26a3d60649d1b3aa5cc60ce18dfea311e1d61218dfec72229289bc45124446b8cc0c2169a215034e9fd72db)))
(br 78
(k 8 5 14 0x1b6cb12644adc21f2589832cc5b6b31de0cb2d2151213532c0d133fd6612e730938799c3383f516659688942addb64d48c9fef50e10f52399e063fc5f3d5de26a590ca676d9f546207171c21fc83c0c9747116194238cb179687c9947f42adc1b65a11e8b81bfc5b94d7f9231257cc0c819034fbce323e446a3d3b87887adc49526126855bbe4428fd565555bc5c429ca5364aff8990f1cad3979ac1fe264adde26aef26b0f384ff45815df215dca65429271258987fc95faf938444a468c8fd7c8ff0ff45934cb3581a8c8984792b45bf60611935c0de627c1b6aa4649d9270727c56e0f039ad662ebf09e21e8b33886afc3e516659690f2fc2fe5a6717e7f4288f0ea70a5644c9cbfd0f3299c4acbf2c9fd2621b39086afe6b2581b6d7333)
(k 6 5 8 0x1dea31b67e895bfcef638fd256c73eacc7f9fa1fdb6598897287f85f87b6cb31413f966e53e87fb4ce523222e1edb11672adceac1)))))
(br 109
(br 92
(br 123
(k 8 5 12 0x12d13149e5f0911b4b4ef0d09148e9a2629ea8df3190e140e364f497d36123cdf218ca6be61a15f1b0a347e4611493d365f0912f9688da5f41077c6e82633bc344369a4cc57cf5f319b2a1484a1a1e66b4690d7c90924f0d97815e8991c24449c30f1e67cc64cb451038d94f86a32e515e989314fd3a4267a0af28e8f09256256a331c364e1429e93d518b34ad3d4ec268628ca2a9ca1a06ff8c824d8e4344910624d5ef923224a7cea5d2120f942c2457c3cd63fe373da688d1471908d918a397c3dc213a419dc3fcf45789d39438915461fc41a8dff1b13aa8c368325)
(br 143
(br 78
(k 8 5 11 0x2de5a17f331335bd561a8511a7f8bf86c943f87f7f83bd54199553ba7a7f2de122de1ae505b9fc99cb4979d61ae125a42486bceca16f3d728ff13e3bc0c44e8e0ff135b87f9fc339ad1b3d1162864f283033fafe4af903a8bf92c6dfe0de1fd7e238690af1c93eaa7526646c1ac9b6b0bfc8d56a246c23a8c95cce7245868af20c469347ca244f96b4c5f23ac41a7b3f9299498a3613eeb1b64a0d23e67f253fafe064cc267918d851dad339c914f92a632a7a2d3535fc961f35)
(br 68
(k 7 5 12 0x4e4368574db110a336be67a232f905198f8fa0c34889f20b75fd061b3742d944dc4538622146708b79cc3430509868b77ce3ca0887abc86c6e233742d5428e1a0af22c35c345232e51469f82688e32a8cda43cf97285b845a7e7ec1103a290d758735761eaf2869790f88b1c0da8b116330c27b2691b0fa512075b2361ff5d8cd0cc6a39b90f20643e233f106c70c620cc1143466bb1b228f972a8d0f35)
(k 8 5 12 0x8511a0deaf42acc1ec7d51828ecb0d10e15f6bb2be50a0a198d5e51cdcea21cf972c6426f357586320631cdd8e46c88c2446c929ee6f035787b16e751658888708e7b9a9347f823bbe236b26a1d46e3690e63519949a8f926a737285fd0cef13379c649e919609251de86cdc7b1127a8892524a495f23d5789ecdd82e110d43e5615f2f8c881a1eaf5f8135f2ab0babf4897310f37c6437afe6f353a87312f9abac8b31c308efae9ca24a244e30324b0f9aabc465ca43e6a06738845c64ff43cc3352690312d7c84965af91ecdcc6a3328b315e7c888cf49ebe5de6512d26f0d70afc133a8c362227b3b167337cc650a93)))
(br 83
(k 8 5 13 0x2068d1d69322225b37819f64c4de4886f49b1c81877aa67549a8c758494ca6b81a74384ef4988d0ff929032392d494ca9d358b309d86bacc737a144962224451a847ca169a3e412d0a6b4e9fc6392d8d8853e45065aff8483a9bc835cc99abaa30ffae95ef32464ad2351bbc3fde61943f9de85246753d837bcd5f1b889271c21ae4a2bc7f386471111aa183950a7f13a24b6b1150a8da08a324e7fc966b1b0ce5183fc8a91a8d0e5c4a7cd5393cc9cd1ca7c6c15e8d3d85799457a34c77303a98d5e6b9bc66073d)
(k 7 5 11 0x21b310fe7ccb48490d3e51e27c9d97e8b899dc5fa4c3e67a3bc5b9a4f99683fafc5997f1386a148690d708a6a830d42d545b87f498a38185bd061ae51139d92f4990f3fc3fd0b1b9e87724c5b8b32069fafc4c2debe25ab727681a34d73d7cc944792543516494aaa72554eb0d3b91712f3bc365a21b1743d261e69cc345dd7e0febf35c960735))))
(br 96
(br 123
(br 154
(k 7 5 11 0x131262a913a0b3999af0a2769f011465784bc95ff1b2d652d39928af0f6a11473111fa78a398c04a784ed84a220c93b2923144f648e5f251ec3c659010fe9d3e865d14809f4c624c7d2368f578cb24c1ac93b298d670d0ea53d060eb03709371121eceb033e8ff32c7f24d522ca1cd1a98b2c3ea4d6622421e7b59903478a9c3cd638512651378192b54c318f61e7503d87887dacb38f953819f55f19)
(k 8 5 13 0x11b26228cf64fc94214f62cc54dd51a28e071910910184acd0a2669f2743ca8e0657525075aec649281d4ff4747c255f231361367717c631e596495264cc32a3c87a7426e128524a8c84da16129354892c3c93c34aca6319123928549ac939dc8922c255f2f11f9e8af15f2347e8a4bc8510b458c91f03ad0d5e2bd0b7723e2128fd0d5f2f10f49a3eff4ee4ae107d5484bbfe36147650b32fc7ca2c8e1224c4e9124d9dea312aa288dabcfe0bb454dbce1b41152262a9287018d8450a193a8c24d662cc51c9d3e950a14dd145955250c96124bc72abc494f657bbc25526a98794510f24d661d50f578b43ccb3a28a1b952f579f63329))
(br 128
(br 154
(k 8 5 12 0x799fc498931263f8fc4995e819aeb248c7fcbc40d5e2bcea3fd263d25e4396628d2648d2f57bccfb191464ba322348354c254f686c8cfe194a59ec17c8b2fd27530af4983aabcd624c978d6af3ec66d62dc54c0c919a48ca34519432f99c3c5798e15e65218af94877234fa284a1a8eafa289993387adc18d8e31e8e3f50f21abcea22c469dd034e8ff1663955e7b498a12bcff1705f9ac935490f5b8469f46551855e6235abc359f45156e89049a8c97abcfb191165bafe6e194194d2bf07f9993387adc20e623ea8d3a234498933ec645bafd671f)
(k 8 5 12 0x7b3e8a998c4c72c6c5486b084d4d3754a168b1921a51d3e21e6b09b54a1a7f01fe9f31ae9d6ca72c8c39489578b37f8b32324c4ea4249310a7f9cabcf7171475785b8fb57c4cd6212593a8fb2a41ad6e868bf5493b094293d0b79cd15cb2f08f91999a1ecb54897c4d5e32caf449532dc46dfa1fa449319ba8cdb653a8a92cc28b315b95e126a93f44d94244d5eb7ab8a37fcbc3ac84a8c7f5b9fa9f04da4e867e9ed2a1d43ab2c9312624e860caaf16643c9b4aa4c5b4521e5488daae755b889cf489d6686692aa466ba22f43ad9f5cb29))
(br 143
(k 8 5 14 0x1138784d2831386870abb1128a8885fd55c30d228e12061ce270d43e6eaf0d22157e57865234ce4189f10f34cdc4d457d14ca1dc7fa0915163cc8d2664267f1739adc5b87d213412683dc3c7f91b5ac7b879f4aa90f0994a8c43dca57843cf643450a1c23a1a9a9dc3ec64496a654e229ac3c8aa310d5f8faaf3f84a82390f3aa24959b966af708eb26b0f20c4250f95a5552930b72cc7d43417f330fe895bc244356ee1428878b7aaca4ea2cc7d23617ea981cc42a663299283797f1b0b20fe3e9646e226ab0d05fbae4a51c0c2267207fa9a8ed61076b2265208ab31467d0b35497f3192c3e6a9d)
(k 8 5 12 0x2a4ff1427fd0c9faa628c57bee5f1115e13d4acc5531314159931548951fabf12a7dcc44a9457ea255f170b3169ca262af3a8519ff2f0e67b3ec645fa723e898a8c98a2cbf0af5f9f66a2cc49536464af1e9f5ca07f3ea8c3e8fd44abcea44c226db2b041cc5527ecbc3e85f9fcbe7b4ac3c8b8e18689ec3c436462fe5ab7848bf28cea07722683170bf1f5532d0e1112695bc345b9d6aa0945fbfc658855985b964ee32e7a164e7091517f88797ea9979f64a272ff257172b240e4b0f16e2fcca1c265b4c366a49444d6e2dd7e5995d1fe87cd4ee1347349834aa5973105bc3ccb9aa26529d))))
(br 84
(br 95
(k 8 5 11 0x27c75a3765081a7d0f3522e22e3e2672f45c8b8478dca5ea47c4fa0e6a650af2444ce7b0997897c247faca6945d1fa0a1442871216823d43cd0e85349fc42884a1682207179a8ff44c9ac3c8b8cb2d0fa9286b32abc0fab31d72f8d87f4be2ef59487f20697840e4a45bd93e6b24a45dea4d607271177a827a59b2a168211e45bfd1712581c3e6a699984bdea4f5290348fb033fd064b7d27a4be1227b0924b0f9482be4f3140c93a07097cd9408f1b7f93380875a1c8d931929fc114fe831d68da2e06151a9a632587cd63e9d)
(br 99
(k 8 5 13 0x8b94d1909b57a5443844e46cba6a14136858c9311ff190fa2bd1a11991a3c7d11a8322c264af713632d273293d065b2b2e4a1f27d03c93ef72c33d929969a234819f5251ee24af7579350c6ff65892c8c4fc9ca29451033d7c9259acde06650839f881c8cfa1bc830ce299064d7ca16324bc3ee070109557ca62e1b481a8c496466310a32a0c1f32f27b2532e3c40ccf378fa9c29e7a29e5223c719a8ff43c87c049e8dea70fe8342894c3c21f5328e532b28e43d2f2ccf52a21ef70e71f06f419464d1358c83f68b2f4d61f0107ccbc929f30308510b5397a76ff8ca262564d65e92bde1e10a92a9c838fcf4ca93)
(k 8 5 13 0x7f93a73080cfe2697102236ff27e4f359094b92947c20df30911b24d06ff2fbdc4652e125afa5dee11b354e9353e5270f0e24d61e12989c3d3a47c32c6cad86994a6b0f12f23e2624a4066a949961e9d3988326b1912993bec9ea03130a626a8d80c3cfeb7097c249e9f303488652ce1e3d4a0913979cc8526a7d93526afb28aa0a9a9adccca7a9f6021293c923979ac7b93d47e524bc8fc9e6a734e92947c8f9f648c26e6f46c641be6f1f81d142831b318359bd0a11b013ea454e08ca34c637c0c0d72321f354ec7c1eb1b14f1981a1e465e604d38c7d0f7cbdc44c56cc68d2a24d89b72d064643c1c6068cc7c26e1f239ac04348b24acf53887925637b944fbd4fa44c89d0487a26f94aca4feaf)))
(k 8 5 11 0x50d2907d7c91aa7256972dc46e222535d9b87f23651c4470935449352234326e8d8de539ec0d4e4d492c6c143389d495a56530925224b29277353ec3dee44d0f0798490a424892127f72c8c2caab290fa4483d206318fa1f4927b87cd602af111425fe262ff45cde18c45106855383aa6c7ec4c298e510a6f97c5e024bc26e4613e719489370c95ee23444b84469c2444e117de4185ee0ba73499c63e44439cdc379460797cc0cc6a72867e92a43cfd25498a1f779a913136164ff234f8852267529c2c92b290738bcd65f0126a24af94d60614644c8c3a83093c4be532b929c612203394bc3953597839cd4fb2b87bdd5ec7))))
(br 91
(br 108
(k 8 5 13 0x44422e3a0af23ccb418986983931246f51ea8b7faa41533f3f93d93819552e98fa2212f879318daa5ff3543448c69838af878af9787f1453291f43c7742a2caf8983c9fcaf50be44fc4d32885098a8e6b1b7f88dc5c4fd16f94eafc22d7124b0729a10e778e92f0ef1321e8a46cadc7441a1deaff54826ee932841994a38f8750ea51c7d114fbcc5f89ea666513fa7cc63a4ce362fc45c75114fbfe6a13f22e6ae924a22d0efd1d249545a0c1c5f82fe62a98e85fc742fca18ea168a2636f19446cca24c9f4eafe6aff4462e28a13e8392c5c8b87110aa18e86507750a151798bfc4450a22c651c423e4e2fd169d928650ca2da2c1c418714589791e6b39839a3c8ea2c3990e1fd426d11e27e4b4588a116650eebf98a764a13a3990eff13f3ba6215d431d0ff419126942c4df2d3)
(br 78
(br 124
(k 6 5 10 0x2acf313192925226e112623e5e899a666d307787fc1e5a22df6a3212338a6bbc89cfc3b9a757498d3212fb969ae664941472589acc99bcc7e851d473d9288724f13042cf66ea379a2e3eb9)
(br 112
(k 7 5 11 0x65c644b428cee49c357225b1325eef0fd69c5c2e496cbcd65192f3cc350a0bf133bc08b89cb5a7170b92262628e830d10d5c9d6aa464699972f0be43d7249a8e6b33055915123a84e5fa86d94ca48c918ff8dbbc506364cdfa1969f83cd67a32c8bb4e5e196853c91b32d0f1f)
(k 8 5 12 0x10f0b387a2e72c044265a54d021d29eacc51bbe4a4948d91b4ee4ab972ccc9991f1722057e34ceb338b846e3e46c8dc7e12b972d04778ef4be4a32c5fcc489a9a2fe626522e0d6d39fbd434b9553291311fe361ce1e0fb46bd5a60898fb4d72262cb1970f1cad397880b4ccb438a9acc4953e46e3e46dfa1526b11f35a2cb999b4d7e166d317e2fdeb1b0651de939984fcec5997f1b8fae5473524a2fc5fa671b2ab1f9891f59845c7c9691b0d67f5fcce2e0b285305312361467799ae61a1fe83c942fcea17f3192c5e52202eb0653b87f194d2bf23628c43afe3e2fd41498b323e22cca8709f45da6758b38dafcd2c111917f0d21a939991b3f48da1c434775988b4fa8c5193ebf8fae66af3)))
(br 128
(br 121
(k 8 5 12 0xe91fa3ecfe83a562ed312615f451369f8b8eb236266a2a14b24cc99c6d2b1713f17eeb42c363a0874595e434ee6505f943374f9d43589f24c3fabe8a0ff1722e45caf3288ba797f1f98877083499ae3a959ab04498d620ce624d2a2546508553d3c3290abf988850d67ea54d217f17133aa8932be8a46cbf9fa56521d21e5d6518cb4dce66b0eb1fcee8c94621c419fd7e8509374821cd6d33b842c6d7e958e8348e224caf1a60e5fa549b8cb398bf348cb53857ba4a3499966aa9)
(k 8 5 14 0x28e6a24c4a90b331f67f8b91711a28ceb1b08d51cd5cad30f522659428f54a87ad746991b99c743d51622d3e3ed1b8e9644f9331eb1b8ea562e08d4da8c45c1ae3f334586722e98a2e76d39a90f21efb25e3d67294c6dcac108cc4d664a5355197e4fc9e91334ccc8dc7ca2bd44f68246e9a11d5050a4956e7e48cfb9ad5da611c9eb4c69d1494c3c69a1f35658a321ecb538cb4cc9eb4c91845a566aa32264a53522d970f49851a343d50a9ab2cfea9))
(br 83
(k 8 5 12 0x3d4254c70f01e6373d254c6ff11999bcceb1f22387fcd5d23d4790797fcf50a4f49988dc3e7a8f1e4ca7321e3fe36137271523fc6de644425527171ea7f7d824e1a43622950934a88cc5e972975b04759ea23f113fd0f5984a63a47d298dbfdca3cc26df7111e71f868fb11b8f914e11ea1e52a46c8b11778853cc729de18cef44bec889118e91197c6c429e63fc10e4291622ef25ae58dcf4214f3328ff1df112223954b7fd047fcbe371f5ca8c46e7e4f8fd05ccf622f979803693e5e8710a897cc2408543cf497ae5f3117d8259fc9f23288bac549261d48950897b06232947e2ed3)
(br 143
(k 8 5 12 0xf93bd46ab2ae88a1a10f45995f21467ccf55e254754f5823e421e3bacd16c15fc4c09545b066628a1de822fe3aabc34117335cbe54641c3a516b957bcc1fe3fa2c1ccca70c3d52cb1c24f5291e6495eb079a80ef4b10ab9359070d6b945bfdca1d2772fc748a941d2aab1fa38925a092d2525fd048c97e1ae731d7fd2c2fe833b8bb4c10a55c5da61ac429f245c4c55bcc3584fa83133ce1a0ababc4c5066a97c6c50636ff778bf22c651e625a77127a098d5643c77d0cf345a15f2a32824d44b511a9e457ed35c899a54ef02fd0ddf1b07ac6ddeff14645841cfe2e0a38dafc4dd16ab8958dc4e1af308b7f86708a52cff5f91110a4ad06268b8bb4d8289)
(k 6 5 9 0x3b8773ee1232e0e2623ac7f83a562ed304cdf273879d621e8b226879fd2a1dd170d22aa5d4ac1c8389557bcc9f84b1b4a33290745d1d4abfda6a90894582ecc47f9d687acc978ff8ec5d2a3edcac1))))))
(br 121
(br 95
(br 84
(k 8 5 13 0x1347cc0c1467d5991d26d4483ca49987d5186d2368e9f6064ecd2451463851d328911949a84d5234b36c0eca23a3e8b1bfcef1f26303a890715151c7e532524a3fc81c6d250692cc36823fc6f0ef330b2a38ea148e84191d40d471f1dc4c51da891d0ee41c7e7735328ff1dca31461a469a1e8e7fd050b0112526a4a83ec949b03259252148686f81c6d0626b032063895c95206854d857a544087598c87a0840c76a285809fc434809a447d339dcc50a23f5310a57e544295f31226690de3ac6d1949612c5991fa0d1cd365928b347c3fa3e99c0caf0db3106b3e9311597b87f189f606578871fc7b91e3f92cd24511e1ee1663e775987d419966a9d)
(k 8 5 14 0x4ccb583d97e6e3dd3f2b0f7077331414d5ee4e9f4ee2771f2743d8e19da55270d0fda0a3a3dc7b94149cdc47e623ea766b030ca818f73d8f7112fd38415e36959fc3f91d7ba6c7093b4d88bca656934aabc7e92e2153b8f8194ee3ecd53a0d68ba143ad0e3d92b358088da3a70a548989b8691f25247e823d9843da3a9395d143384e9f43dabd461370324cdb357bacc2329f22e27d1712f1938c0e6a2c74725c42b043fc23b91228eb3551c0c26afd0fd609ad46304654ba7c2ad5e26b0351be440d460c1869f2a33ba4c698224aea3153a8a3224471929534961a770657586b1fa7751a7e6a26b0329f2b10715195c0e6a929c5f29d8f8ab07134e3b0326f0d1564de320a39da4e3e28e3a1271da286b15e6f0ee57d1c1d5462449dd74ee9392be5eeb9))
(br 92
(br 123
(k 8 5 12 0x28c36c74146e189869aac24e8e8b8c8af226a38ebe4123471471d8cc3450446c4c2ce46a7c65f22bc3860624df2a38e89bdac4898c8d86889869a2c919a6ab8cbe4a888c96b25acd33232a381c74a88a7246824bc9bdae330db2a1411f4bacc4589f358972466db8c0e3a17c44cd67714637a4df211b1d12b1ae3a11a698d34bcaee3030de29d1b0d0b328cbe24c7d578ab2bcdef942d141268b2762620f410a370cee5628c49e362469112ed3b8964939a634c9994685b89231517fa5c53b4cdb1d8187513aa3d0457d461a1a63491f429ac2755e50c9d42842a5c429aed66f1a6988a2a8d5628c1f48f8c9a70335c8c28e7622d5f4708f16645abe324cca37088f69a4df325)
(br 143
(br 78
(k 7 5 11 0x46c347e8fd7c83ad1b418684ccd6f909f749c28cc34eb650e186d5440da6868a3c4d332664b1267116940e7afd7cc948d8d309fb58ff46ccc7f9a691818056454fdac59c6dfa3e475a7e5e0fd458fd12220c977ecf6069f43903434436ab2f0899b846dfe77419471fe834dc39c6ccafd34d4735)
(k 8 5 12 0xf997845c4c35be50a971134592f1952e9f13e1fb0d1faf989abcb8875304af9a836c74438874dc368ea679ecd6061ce1a0e27515e3ea1421cc618cda1f4657ecd5f2a30f674863518e90f63acaea39b83da8d0e28c60a1e3a272195659a91915e6531a8c3692b4287fa22445fb2b22228e6b1b32cf5660ea1acdac14f8444cf3d2bc3d84bd444398e56a37ca9c5784ad2fa8ccc57c0d462ac38875608c11d61a4cc558a8bf4ca677ca8cee2569744c4895e0af7cbf50b3d598709acaf23a9b83f67b377ca8c438471ad46850d62acd3519d51693))
(k 7 5 11 0x778c92381a7c979f23fe0626a464d7034fa8c0c6ff518a37c93e48d271fa285ff1b1fe2bd1b88cac9f28e1a651cce22f91fe13a3a9b44e851c74daff08360a7cd615f2310e5189f70a3b4b1c227c4bbfe232b3d8af3fc7fa1c1d487478a9cd451c75fe6d8dc0e7aa7)))
(br 96
(br 154
(br 123
(k 8 5 13 0x4a4809429f12613b2b65897b2cc70d1c2a793e3844fb4c4fcdc6e27ca1a9e872869bda53331c0cae93e197014a54e04ea0596a7137658d69b11d4aa4cda26c9f196a724c6589727e769d998cb544fea913e54d4f46e5227c86a7447e035d1ff4f9d89f0c65f11b27632750c6778182a63f3b23e47c59ea2ff8ea5e4a4f72b499070da14f9598dff0350a8c4ad260fe6365903434f6153012370db1abc4fc9e23446652b59513fe9e6dab8471968d0af319f68a0da94a843e93a7751894cac57a6d2a13186d44cab3)
(k 8 5 11 0x1949d0be6d06d81901233034ea7c7e86953acc1d5268089f1194ea3e46602a935cbc197195ac8ba524a5fe3f63e935982fc6423a24759a6548fe7d0d365a754e0319b47365a9cca872361039eacc9eac6af0f729498890fd329131f159508ff98ca4888e110f1d0878ed66073d5384da7a50a9c4dacc7591d4586f1372fb187d59abe02952222be064343861a4990d466069d9993126224e32ff11b1113b0794898c34498af59c74578af4f9d42a65e4c53e465fe5799602206a10ce35a527d11928a748e95250cbc4f52634d07808d32373d225fa41c98cf6529503ebf53a27cb357994ac81dd069d4dc4e89d9ea36062329d1dcaf4f9d63ea3))
(br 74
(k 8 5 12 0x1031c24bd363f4a2b85130d070cbc70a261b6312b8682f94144c35c24b470d96221d49b1968da263b37057a66e14762212b70c4443c76073d23a1fb2f0e181cf48895e75328b30be7741c4b60e959d41fab341e56504369a71d81cf526444116fd70845b86c6af23aa344c7c26e8a26d122a53f27a2bd45b5c4c28d361269b44c344493d26d662a44ee9e6d43c0e3af708a24c45989032067d92f3fe375510e1dc5995e6125f554dcc7120eed30b39f89381a6c26e066bacc0448e026595e07780c750749880bdc2bd3693599430fa8ea848e95247489a19a75504995f6b21d13459583f47eb4d4ea10fe23f457e88fa9da69314b3f851e03459395d1f7457eabe2f29)
(k 8 5 11 0x2a61aa329c8690d385eeb310d14f43656b37b9dc2332959870c354ecb0e18686f4f92321ab3538b3435eeaf0834f93b0fe9ba1af74d82261b134041fe1af711224e5e8090d21a7f7b9155e475191ee8c89ea1e229f1527588dc050f1710143887968f711f75a1e3a204439b67b030f21c2792667097e5e10279099d16f76b505ef0d538a70d68bc042063af7043c0d4e4f48b45e0247c4385130d3dee6d22680bad668510227488a9eaa2aa810539e6baaf8b86d0da39a7c40a3a119369c3379e9e4a0a3af71eeaf11f448fd4e8899b8af404504fafd23ae1aaa8e0675)))
(k 8 5 11 0x1071136c9252151626b0107d1760ed94f86c913444fe364e32b0fe0c67d6cc1d2aa1085748710e21e496471bdee26a9189537d8c8f87311fa298e0645538850f7929fd3a071328710e6459963f350c68e84a52a777c9250e2f995c4c03fbe4de95a292f2461c4de3fa565a3dc0fe7cd84fa5d92c1db2a90a7709133ad5e44c7fca45ac1168d35d050b0103b92c4f358ff12f1f1257f87fc949f1d369414b48fcd42becb2548bdd5244c89845c0ca64e9c48f88b8187cc945784f24b1d9f9dc22c63578df2b89aa5b2b3))))
(br 112
(br 123
(br 92
(k 7 5 11 0x8ebec6f20e9308b899de1319198606968a6b4df227713051aad3b89bbc49c0cf9b2a144650781855c1df241d0325b7125ef932d1449a4655dfe2ac57a8c4f9feb3958d3085518ff5991d49cac49849c4e7610a6113b43d46757fa2d8e4ad5714622c214c2ab69c1c24c49985660617f93d4bccd5627c2e33d9dbfd2751c4df325)
(k 8 5 14 0x9392acc4bc28e97cae7b2584925899094960eab055cd60e34cb324c89cec4c5a69b2ae4aa91fe69a0e11f9a92b4c47aacea6ff8d8febf0fe40d4e0af212a9959df2320e8ea7c465fe26a691de7b2bc848f511e878eaa647034d87fa6c26dff332747d88fc265e47c63c0e46a7699130ea3ec949e93e0ff98a549f0a99791e562867b77bd4235de4fabc0eb358c95e43854c7441a33354f857632237194bbd48dcd5ff035190928a89c7441da648c42c95f641e6a1317a9a489c7656a90959d6128389589b1c48e122bc23cea28dfe7b8c8fb0a74aa1c549462bca39cbd63b034982563b2b0bfa3a6a9f09cd466a1ecaf125677a831e4b1f8989d84c8ca2a3e27f358c83093b1b11b2f84b97d3b197a88dbd51f92bfd66c1))
(br 143
(k 8 5 16 0xc6d3017cf526b30e61fe83cf5262268544aac5988312523b2b3c99483a5526a911757821e851d53d3c90e4acf52473d4aa9c2a4f24481e68f814aabd261ac3592a932ae35a9da62072313e48d3d3d9e439a1c546967d27a21c7b2bc919fe57caea29520691a269d036a1c27a6f36a2e06164613d422d2381cf52a9359b04236b334dfe2d60aca7ed73532bf51b818ef2bcd39786390742a4c25d26b3438932144f9266518e3a92d4e8c73f49d7ccf44f88b34d568989ae449889428a7224e648cff0ff9ea4d6643c895793518f4718e9ac8c26a7507b1cc8a7963bfc4ac3c256464bc4fa5512af24631dfe44d3a4ad26b36092343c0ca7963bfc43d2a2560e0f2c7262425fe83a567a93095cc50a4f66a9d54b2c5795608b89acc69ae526bf)
(k 8 5 15 0x44c7f90f6586520d3e2470344d661075525e41bd4879194f9ff3551b044f84fcbeaa46446e6ab308bbfe0659a5e9f3589321b551fe85206233034f9273551ae443ccb6383ac0d1715232d8e9315349bfd8218e7cb2c5cbbc2361e8888d26323a5bfd4648c888ea43d52c71f645d574991721f1d7a81ea93309fa6b13e91becb289ca3a617aa6e0613703272fb566222069f07937c8d96c14a8ab10924aef13f0d7db04559a651ae486a1ecb979231574bd1195b0491848cfe51c45f6ef0a307995c4465aa58e44572ff065aa460cfe3a2544dcea732e6223ec8e8c188b2c1ad721f6c12e4ea0fb60c752a93a3895146b9465fe2e5111ea11d51c452ac11464b55e4d52d60952cb91c0e7aa7)))
(br 124
(br 85
(k 8 5 14 0x11b235787769b648490931885898ef1f4246677f9d42af237fc7d2648c42877474eb136ca8c496664961283822c94b3055ceed30c29b92c24469a7079189dc94494ce494fad389bdc36892bdc3795d0a20e419468549aa44cda6364af4a889b641c50796c7c41e6aaf5192b18e11f334ada7090de57c1c1f5a7137b9132448facc0d66f4292a9310a09e37a142d73595a544bceefb86813c731fef73ba1448d5e9589b6552cb232246d33fe7a2bc3f67a4bcfd2667ea5d131307d07188abc504a1cf5de7ea16260ff9998c0c689428673ac4d26a38f92349c4892b7f8a2a8c9eabe471908f9189d9be261464fd2d359d44ed0a49aba4b4d73d7fb4c51927849252971912625a6342c25a72f097a4ad34981c48d57d14a2d7434ebaa391c1deeb91ee24e75057c664af70fa7eaa4205ee4a8408937e88122ce3254eb6626bf)
(k 7 5 12 0x8692383b6434db2b3116247076c89b7b87d8651fe9b65a5e40deea72621a6f725e5d3e8ff45c48c834dbdd0ad954b1c4d606698d33a80d76b1a66d81b641f5a69d07e838d34e99552bf113598fd226a33b9193f4495ff13125899faa38181fb034ecf54e3f45fc1c439fa1de38a5e75396261fefd1fa1febf92c4d3aa303f67b254eace3e25b0715e49e4a48d2723245c1e06a311a465132268d4eacdeeb9))
(br 92
(k 6 5 10 0x45c0fd69cbd2e2863ea82ef0da7551cd4898971ada60c22f9d48551a4c39425ab38dcf442ba52ea713355e4a23325959caf7)
(k 8 5 13 0x9d024e3a6d54bdc53c4ec94ee46c9d9ab4c7284f25a8b917aaa56521c44aa63179a93529c23e678bb6432e8a1366d92a6af7468531148520e1a71f3dca6730e929a9c7b9352291642a253e05d9fc2513071958ef898f74c477a570992ca4394a734872b4c7184c444ccc624a4b4e31f83a2335978e928c7787769a54185eee50779292a7287d8a3919ddde1d449cf4770753b9f5a6451ca214448856cdc4ba10ad92783b846cacead9246698ce9351d342548b4988511a9553ace3a136474f741a142a3138093b9a84d4d277948cb0da59d463a950a6cc420c33a6c9b1d428672765d45c434ab6552c709ac6e2e1518e851a145065b2595bdc7a8fd3482672d95c95ee3f495cbe369d12b97894a5441c5c4589541947358db6552bf)))))))))
(br 97
(br 80
(br 124
(br 58
(k 8 5 12 0x36c43b3c7e823da6d908f6993b3389889b650eab1b67fa063fc3dc0ca634c7b09f69c5de6206db658db4ac23db73324b171554a48795c3dfaa724a4965623e0e4acef1fed95588924e4ccef7fc7414cff3be4b09129708cb1550c74d2467a276532b7ec3d4e12b8799c92c9c4761ee13bc08995c75fe26a25b359398e0eab67a8c40da645d234f5210e29e8b99097440e5adb3b89192381a2e794d8425c31313351e5624d2b89bbd464b490887c254755087cad23519232b33f908acc84aca46a3a1a6c1064f24b139f848c84495239e9e440921069a7cb68e496464f47b4c48ab211eb918c4e972489c438d649e27487ae49089b91d6547358388f0ce4b496ccd1f4f0a39234f90c1c99895b86520f61bd272b6dc3c23c9348c5c51da6988ef45c3851ed320e9d92c4dfabb)
(br 66
(k 8 5 11 0x107899b66f2628110737851aad03251de4ad0251881b85b610ea3206d30a35b8fb1038ebcda6819ea9c3fd5643c44de66f9387faada61137f9ec31a8c6591721d072dc3d6e44c9f2d6fd21e45dfe6590f0e7170f20c6ff69c74f6b72e92b44c3ba568385d89d1421eb7aa90743c89a1f550b78bd14ab2109b5b91643c9590f4dd0c87adeea22c4329c4dade7e44c8bbcda71d40b647993a53855855ce64e7793c8793a538a727a04959665d9087da5d032230f438ef1fe44493a768f83aad46cf)
(br 146
(k 8 5 12 0x11f3d28d0222f2916e28c63cfcd39acf48aa725611f138390344c2ae27079993f13f31c0c698e12de7f1327e2ad1f079e88f1a695c4c5b8d3899470794aec228f324f030919aaee7a47535384256ef8489a902ab83ca546cf23a16f17a5881d542284581cc6421745bb4c69895a055611ebb5bcfe26d919e44cc7146cf146a79487e92790c0d1311790a9db27d038c1d164788b8988f6d8b74384fe9a3ce672120645d37311469ec24899b63f4873386daed6e55408d30ff5bc24425472b11e22ebb5b917257136994c11e691293d8f2519b5a645c93146815bc1c8a9d)
(k 7 5 11 0xcf2261c53f27317253135b8b703c9c6531383aec6c8d989889b65fa365967d1b23ecb719f075d9071a694a3c65a0e9727863a9c88aedb61a7070bb33e233d1760b796c7622890e11c27183ca54606351b3c65a0f293e89986d708e11b2875bc3c0fa40d34708fb39518cf43c1d3a12ecf08f5b8cf102b783a746c97467887add3a870b7a66b74e84ae1eef5db6cab35))))
(br 112
(br 93
(br 109
(k 7 5 11 0x494235ea5bcf71127e998754ae124ac3b877949450eb4f50dea8f7ec5c5b9fa4ccfd92c4c2f88dbf4de226fd0fd4ddeb1b11136888cdcaa08d9892d9bc6dea3ad447ea22224b7cd6373d47c0c888519f64a1128f2a83c8da4769e534acfd3a89b96e8909d445472b998519f47e9d449506275354794c2773788a243d9250712f8ae7551cae530f)
(k 8 5 12 0x13311f1522ac722222b1116e7584bbc979111d49dca4495f6ef0817da3622b1121f6797c5c8dc0d1e51423d370f1177d93b29a3aca61e3ee5eef5b9e4204da3a9334ac4acdaf523a4a64a753c826d2b929d6122ad3716388a4a494eb0912906e7592840cd622fb0ea24a468eb4b9492544488c549c939a5ca656036a4cbf5f12644ade670f7782e6373d12327b1d9c88f8dbd423c4de8e67cd6367581a8c63831d4677389fa2dc949c44ae5e7ea06aa109639d448cf442446d472938cae4a12b97a1ea325efd1339791d87bbe2b13))
(k 8 5 13 0x20ec71dea313e48c899ed46b703d64a75518c7598d31723ea1c7e88f63c4c246b777a8e2a930db1dea3408a4a2edb7e8db047b6dfb1741c28dde5bc896dc3e6a41c2cc8b7ec5dea3bc5b8e27eb6c4092d7792d6da141b66f2290212e4521e6d89b8ba04eb55166f521e779032570f6dcd666252fd1fa8b1231fb2b89acc9991343cf608584a8e5eef8aa743ee1e21422efd7da05a640c32e1e45dfa8107581a5c3ec7da147da062e1fa7581b4c428b6c73c84ec3c9592911a48cea2150925cae1ec711246879224b2444494b3153d8757d875088c565e812523d6229798c33915429253a96656ef5183a8929d67b2f4449f8494eb3d93842cfe229710a0ea639587988bbc42c5c5193765851c75119ec0db6a71668791b1eb3d8188b4382e67b034b8ab06324a5907ba5aae570923a2162210b1140c0d46cf))
(br 136
(br 93
(br 70
(k 7 5 9 0x2b315084c5d1e4d60ec712555884cae2aef22a3d61e454f53ecce4d6063d458e571511ec12526777a8c0ab849c58e40d17479297796548c55c267f1317227a8bae4da2dc6345caa11e87ae50992847c5deadb)
(br 62
(k 7 5 10 0x29ba441d167486f6dca46d90f77c9427a1e22c7b778779edb6f510f9087b1e4e977c540e996cd5121d251bbe2a4944addef524a7accc558913182ae56ef1230f45c56425d2a221eef9483ec9e779d3290e9699032aa266a43c8787e9a67b97c5c97822e432b3d9d251bbe2a81)
(k 8 5 11 0x3a4c7047915f63f4229ee56ef1335b91340da643c7dc548a91e9177c9423c23ddf2918f3d3c85ba3c8bbbdb6f5039ca5de31c4494f0ce8931c0dd245c5ba24878e99dcf41ea8327f378b89992e45d3c499164387ca5b7350db5c903748ef11edb0ef18e06e944820cb931cf48b9171d36d2a8e98ea248a26c81b4e4a0f68b36c33c87bf6733d27234c9abbe423bdb6897a869a3c9091f0f1d245d367eb1c08f8bc85f6524e912228edb5995bbe2a5d21e1b73f778e98e869974a32420c68981ba66a43c4dc634d9fac7029a1e9b2e8b7228455648253d5997c5c29f1728df63f4a32b27b95bbe2a81)))
(k 8 5 14 0x63a3447a2e4fcfa7486d4282ca922868b90a158e3fc918f595bbd46ab11a1f69f69894a3546b71a618ef5598a30c77aacd021fa9728cfa18ee91eaa34691728c63acc22d0e485663bd467d01233b63c1dd21df2951a362a931294f469c5431e5231dde23da6f53c833a4f0331cd37488f08e1126347ca49e89ebf51ec76d8db08731b043049f8ab4cfa3d440dd3351d21ed276dca43cbcc3a4ce36d1ec71d23d52b3ecf2d302d699e625e2ddfe77ca5eaa31b6939e63cc798ef7a9b5467d2ca798d3558f322f1b2ac84bd4638a3778a32132f69cae2a2dc6388781b4e7a854093d21c27e7a9110a11f176db1c1e71d36a4a4a469a52ef8a8849ed0a7aa8d1aa70226572790827e2b2724e27b354f97572246ef123778ef55a0546cf))
(br 142
(br 64
(k 8 5 13 0x28c51adc458ff3bd4613674bbd6e89014dfec7749171157da8d6e931d220675206f31d223cea63938db1de428ff6dba58e2347a9037996f4d1f621e128513e84ba5a625284bec479fedb093d3484c94c7032526d884d0d124a4db7a884d5c94c9656ef51a9c699434bc45c5e2a454a89d4459166a11f2128b1789845ba44bcac4d4ce1d449216a26984d51611a679faadd2c716e3ce261168527e45cd5d3177f890c9c79a6c46869bd69a34c699472b4292792a9e0646ccb1360c65d65acc538679f95914ef58bade1ed91b28a8db0794dc5cea4f477909469dc81903aba6e4a3ec7d9b681a3c1b72992a2a1c48aa6ceb0f1338490f1e495c264aef5181e6aefb0f24853618c5d44c3c848948ee1edb0db879092d8da49447936753c833a267611e92c3db3175b889425d2bb)
(br 70
(k 8 5 12 0x10336c69d64679b68b07f9d58e22db6a318e80831a52ff1830f0e969bbcacc0d4656480901acc5db66d077498c71b22798f135d8c733c87853a1e06d94288507789b64e94587da0622a8987b1c1d31569bbd4634c8792381b643799e49a2c3a8c20a71d9ed0aa32c860b1c5b8c131d2631c92c0d77131f622e1e22606a33a428e063a6020eab95db6cdb7121e1a6e9808c113f6cba58e3a4cf1e60aaff74b651633cd9049639038d9a62370367a026d1fe878e977c55463bc449036390377a8c23c225826f8183aa7ab926e8987b6d7735)
(k 8 5 12 0xcfb09e46c8796083174d6431cdb5966e594d99292d23650e5a92bfdd3290155a7251c65210a38c9c6d92743d46b70da9b8f3958406ae7fb058e21cf381b4eb25910f147035d843d461130f5db6d6e3ec6083cbed6f170a77d8a37fb1c4fc47aed7223db303698e9214215d2c70795b9d2bb0f23a62a1d31533d0aa31a633cacc55465977dc44b86d5186d5d863a8c81aed821472d1fe8ab0410f9ed666e36d066d5c8c712e870ff63a8db212ef312e2e30115999bbd462465b63bfdd3351f68785c9b28f28ed32022e66adb8d8970bad312b256a7acc0de636c63aadd234c879132530f77a8c4a61e455f62530f6daed6f21)))
(br 148
(br 58
(k 8 5 13 0x970928fd9a8f438c2444a571351bbc748c13a54e44c710892bd247da2a87cd4998ef8987ea9e1e84cad46c70959e5a64bbcc21c3ca9dfa3884d8872dc6c46cfb438874dc3d6e1fa0b69b5bc3dde10f0f27d8220424cce3ec7ebbd82a71098d9f60893cbed3eb769816d2f6087dbd5fa793a421dfa3fc5374aad8e3ec2cc1c7d87d839077a9c44569e29e8f7abf44ccaad0ca1a3e0f130ef478ef5b84d94f5bc3cc79290f609e57717096bf6364b414f7abf62e8f638872364ce1e7311b39b056e12e631c44ad279789b7f89314f2777c241c4fd8081152653126791de8910e1033142602b721c3d462de2764a2765623deb170f54cd6e16e8128ddf0918e2dd031304491ec1779fa13c9294c34cf4895b8a311e3f67a7b4acae20c1da4628ca72b38c3d76db)
(br 70
(k 6 5 11 0x1e68b29c45b3c83853904da12641d8e33d17171171b2a8498a763c5e4a34c31d57078aba4495a663a6621e8b182c7499255dc4c455b2499095392b1171544c24b2b84b3ddea3)
(k 8 5 13 0x3cbf45d8ff89ba45d94618e8dbfd0717f63a362ee0e5574cd45197628c20977212cc3a66a557ec547e8db538e91d236d1ea7638732ac74a26c76c85b9f65965e89c5c8b94b4f55787b6d761099ba9c84b3c84884cadde4551c9429cb2bf4f21131b31db646c8a956ff10977b3d46f522632cd91e636dfaa74b8498a733bf453ba58e038a6a4f8bc1c495b6fd5d88b46c19ee99ac547f8bb9a807fdbccf2b1de4b5177914678fd46d4ef5519f4518ef10f43adc51b646a2dc5556e6d83bdb6b751bd4e21e69b0874d8d925f0f5bc5c4d91345c8bc3d6edb13606adb1b69b87895964879099599c212679591484bd546ef92851cd487cc43ec542de9e2ae2a0e62accf17439b6551466d8fb236871b616e37658bbd5fa9d)))
(k 8 5 11 0x22ad32663fe2aef0d955844c54d98bb1c458d94062e2754e40c8b1169d67a1c9eab2778a733c5399f1b112ef1126c8752262ac77f853c6de6a313e0ff48c0c2cd4efd8d84adb2fd1a62cd8215517018b829da60b6c71268b83c5c6996633d1627e0ef38aba40ef397e87aaec9ca766622c3b81a5fa9d0693b912c147aee024e45cc941d5364492701060ce4898b81d4df2b7e92b05c9d6ea9e94e4abb878f522c7e8ff51a9c48d1711f3f818fd87aee36db0da43897539070db2f5d8714e88aa8c550fd8b8ef206ff51a74405760fd22b0f5ba750e69a487aa8c368bb2a8558a85521e79c56d25d448c71598baec2ecb78b844a2de60da5bc5c9f2112e40c5bc5d3a8723608b037987ec55fea36c9070975988b4fa5e0f6a71b31b8184fc560ef30b38dbfc155b20e689286d91feb30cea763c5dd281))))))
(br 96
(br 78
(br 112
(k 8 5 11 0x2e51942444c1c9189fcd6330322a4286d25abb7793f2f22e3f61a46c8da2c45ae60e7788108fa391948e7abb8190311295917151fb2987a1c21ab921298a5220d09409d6aa12f849722e51b0d12396bbc4b90d1f46b999fa04534cb494b2cfeb38ac4c5c9097782ed733b21355818892764f9030d246ef8a9150206770399c65ea41c659274f8cb879337791908ca0666458191c43d1611999c3e062670f2468cc0dde41c38ae440e5a894f96e6aa308bcb5091733307196ca445e5a8483ed5d2b99913257090cb95c3e53553a81becb0d21e9b01bd136586ae50a2ec4986925e3f9271799c345c88f4e447ae48da25770311211f830fabb32c51a4e520bb4497353d730d1972b99c3e6a2561473b97ae477840a6c4496e6625ab73f94709252fd0690a349a065248d2f19729449575cc3e2adb)
(k 8 5 12 0x2e5b72521a1370d6d8eb33079c4d668b90d1f73d11744a13716dc544f8895184fa1ccb23228e6703798bb177038b91b115ac84199c3c1fe2eb3087818e2bb20243c405768dc0d0e21f038ba249991521b33878ff22a9588b9ec3d2655c44a7b0f11e86cce06b96d8a722a8cbcc5662a196a779a1c8c91979a8d03350b365865a8d170a34f967150f3438cb51cd68e32d171df15899130519079a9c47245c1acfb96a9cd29f2122dd4f1f6ff34bbc24c98a0c92865cc66a711c84b66a6509acc4ca46c38c3cfabb34b6cea2cc5662adb1668b8b31073d26db6930a24d5464f56625671494b36db2d0329))
(br 83
(br 66
(k 7 5 10 0x84a1c7d87f1f6d39585b1192d9e6069f2063f8790f30369b1c4cc16e7b038c8e93f87913efb0b30f5bb94798de43c87c650e34c5b9373110f8184dc0e67193c8ff74a0443e564cc87a1e5e43cb71e663d0c31c7e43d0eef9e84ce2e799e434e063bcfe26c7f87884a6d0f8aa1d03112564f840c3c48dde79a5863bbc9598f0f97881206196894ac8a45487cc519409e666e1)
(k 8 5 12 0x24c81c6477c4414693998b311eef8ab84878878ef7a9b67a196819f479872bbcc60e58191d7a91cda0fb114a481bcccaa30f53f9465d90365a1d024548891140e32591de4f60616e1e8705b9a8451f72f318451ea4a48aa36381df337aa8d027d708cb126659f4f51024b49ec64f211587b1c7a90f48cb6ef51b847a93e1eaff26632cc70f728f516cfb6385dc644f9024f5c28711e40847d1c813fcc6a381c747d8fba390f27d961fe631f69f0da3fd092dbbc9e8ef3d89ea8df6c796ca4ea89))
(br 93
(k 8 5 13 0x7ab84445de328ef7a9b49d9ca12f7dbbce5889150818ac3c87a1c8884f409331491e666ef2ca80becef2f8ba3424c47c0dca889251de23335819d4978936d9df15708e51ca9b20e0fedb87cd487bbc1f66a1de7d728ca8120621eef2d8999de49c3e2a26aef7a87740c81881a1e1e5b11b81bd4dae11f618c43d031981844cee5b08f9a902594da4f49ecd63223e370370870c3c8ca3a4766b036d9d51212b7db943f91edb11970844a32e50da283234cdca57e4b4f0da1035f92c3e3a224a390e8f2762af199191921e8e4643aa261f1d9ac0c1e6ba0928c93d1e1127d9a8aba249487f95a1eef8a877a24439df0372c451aa3)
(br 128
(k 7 5 10 0x34a2cea9f16e2a26d85b31cd44bc247249cd328636b6c87cd4e594a8c3390f1fee54587524c36e927f0ea3ec733bc9c44c898b87f9ab4d3e3fd0f45c46ceee509a12e933ca2b1d0fd8188796c8b4d845bfc8bc0c25db70f498a5b2c7fccc8790f6da5cff355984488981a2b1d0a68388f1130f6d844c3dca0c72f41ca590f6dbfd9613f331263ec648cbcd1d81cd5468d)
(br 138
(br 81
(k 7 5 11 0x9322243cdb0b30d49b843c884d251e1c243cc6db0e13c8729e4c643cff459f59623ae920e4ec9db9483ba6da7d49a349ea6a1099ebd502093a4b6c8c8931691132c87b6c77a1e7b22b846d929779132763d222e53b870c3cff49a04fa474e105b228794fca4384633fdb63fd3ecb26a329ca3bc79a7c659e935213491ff7b6dc451a296ff41c70c347a81fa3622ef08d88b6d6e89)
(k 8 5 10 0x4d4e1049c1d16751133ed2e14c8bc44fe1339abfc889d3071c286c4c74c5d268d1163ed171b68526a3eebe3a62eb93f87d9e442913126668b1fe435f64d65a3a62e7f448851b61a4f50d28545a2536b7113348db0876dc450a1d289c6c4290f88b6c93a2687b2d1a3a45245662f0f34c45361351ff29659133feb28ba348488ba063a36e22854f870c4c1fd0f4384da1cff0dba1c5e228511d1fc9483f17d2e9f898abc4dfe4746dc45290f23798e9b87a3526b3))
(k 7 5 10 0x1f645a7c1f5ca0db84bec72a126996eff26a13ee163c1c8e86d41dc25b8e589c3ceaa308b1d2d34f92b1658eccc154f30f23212b99bfd0f9292b43dcb13599252320e35783cd441d3b3e9479a90f41d472a7133ab1c44c4ae3a4e626897f88c863c75131387b95468d))))))
(br 92
(br 78
(br 112
(k 8 5 13 0x40e5a2366791999c34969e62672f4ae4355389d47e8db116b71166d99e663f4869fb330fd46df65b96886a1eb712b87bf44393f07499330ea6785b25de628e0e7114621d9e3cca399ce498a7a27c5d6b68b8393d3589f5193d4ac9f08ba568baaa1e2711643c8b3d9950efd81cd444c89c844792e9f10d4867628c90c4d3e59a4dfb151de2dc6f06f5bbbe264c4878fd89c3479c86aa41c83a1d9e1e68921ea325a871e7218a81bd130d20687844c356f550a32571b86c55b685)
(br 124
(k 8 5 11 0x1771940c518a32fd1640de67122ee510e13738827e66718cc0de61475dc8449847b4cd224c694fd344cc23c0cea05b81a7d7e16d46718396148443481c85265910e41d0f5d90710d799ae66697ecd4439fa40de622c2d9d47e95f799ac41ceaa336ce599838c1c77a1d9e851fe4848cbfcdb48e0641c1c51e9311641cf645d1910f07479a44fd2624c126fd439a60e4fc3a92e8f81cf5764d481a7c7d849bf52b839072329f9273581a1c4ee0e7993522caba7e24dfa27efdb29c43fd168f81afd9e14d96c1c4bc0ca6a77132be48d1e7f837cec9da328f2de260b703799ac0b671428ff12328c0d3e227471079aa7c95bfc8989f8392b7f94526a32be10b5f8992781b6e6725)
(k 7 5 10 0x858dc548b91528c9441d3d42867bfc4fc1c6da0e1c52236c8f3fc0e4a23c44d660ff236da162a59079a2d0e4ccf3899150ff256dc3423e4a7e881c65e622e9f979153cc465598b93ed90fd5662e256fd13e7ecf5e7034390f08781cf48793d1fe071b1172730f99addb735)))
(br 70
(k 8 5 12 0x6b889b4ab22627e222368527cfe1671107ed750d89b85269710302a8e66af34fb3c8883ce7b357482acf38dba56611e10f2342c74479e64fc8f43c44559fa24e3a3f41e4673d88bbda621e81c6433a2e45dc2fd22e8181e63aff40e7ae908ba3c856d8359df2b1036d98ce19e90f1d21233f6dc5e2b1163a9c06d9bcd5b610e45d419bb6e4a45dfa22e43a4a3bc43e5e6dc5e2a40d25a3a3c9ea4a43d178a8efa39ee222833321cef0fd10f07869df3b2264593d455df1155aec4391111e8707f29ba66a10331c448b9ff2f04be3317429e4e9638246d338a15112221e6773fc88a1c215fe678551d51595ba62e8b55822e3a7512e07f7f88f81c4463cbcaa1337fadd17350fb478464d68b5bc553ed9)
(br 66
(k 8 5 13 0x36c16cdaef16e17c4496c5b9e6f63ee56e5077c3dca282b79dc842b2d317e5b8688b116f324f1b81b642328b6c9a621ad951aac6d90f4cc84d55de0b2ef3c891896bfdd2ef638c71f68690d74bbc49c0da6a70fe2328b18c7f6c91922477b4c6c91259a5d562cc3f966970ef9e9331f632c562ec707dc5d8e77b4d4e18c7ecac8d96520ed38689d94d86b4d8ea324a0f34bcfd66ab12725d56cf2ec444b9560eb19358798b6755185b6d835cfc95bbc7faac4ad0369a1c5191169bcc5598e6914634e06799d67a2ac8767be412688a2e422dc8d9164989d9048969883a4cb67586888a2c24e42796d888a4c889e5de44446d079d8bf45c34ef5599e0f64565679090cae1e0f27522f1199b1c77a5a40cf22230363b6d4ee1)
(br 58
(k 8 5 12 0x2ec891d25b1a63a58e931a68e8d38d9e674c0c0e277478593651633c2460ebb7caac4589ec0ce912674c558e18e3a474bcd16ff1e7036ca7c3a4d34987f2063bd4440cee8f08a1fcee935d88b1dc938a8c71278da4b0324a25ed389c35b24841ff1b9ad04ef1b2b712d778636c9743182dbbd1b3b9b2714487f8933ec94778933be120867743d12bb7c81dc932daec46d2596927151355da2a2770d0eebbba8969dd1b2e91b38a25c2a3)
(br 62
(k 8 5 11 0x5d8ca0b3538450ff274fc95b227c8b0db44845bbd56bb09222d56d313e59a5e2a0a313ecf9aa24869660f335c9d3ed92ec447991e145b651879afd9ef9097c4436a8c2fd2ecf06d51ccc4b9462fd9e44477aac46c88c34daa35dd466a21ecf2ec638513d9469392845966970bb538a74b9ec779b62ec8b3bd5622c934fa3c1ed7644d1b4965a36cef1de1edb66d0db36cd4779163689bb6c53bbd0e4f91622184928db3be225949a8e2ae1)
(k 7 5 12 0x2ac27e7acf13e2acb089fc5e6a9f92b641e6878ff51b666a650555d827e7a55678438ef5da8c3bd765d32be412f5dbbc3cdb29f18e519141fd3e18ea76d8b71b65ba9c8a08a8f2dc6393edb8a9a6223cc1a74388a9c21e225da8c2fde644d7655395f21111438da8d7735063a7c1c89f3bcdb21f4322845c1cef5ba8e231570834d6e8722a5bb6c4645fc45157996e9f0ff3188898c8ca6abb7ca8cca89))))))
(br 124
(k 8 5 11 0x1fb1322644dfaab24e86889bcc48e1e8b93d27ab389ade62434839f6c8889ade7a869a444d171362470f9eadcd331baa1449c38cdde6868812fc43a9c43a66b787cd42054616e0cab73c8a39a642f38b8792569ba9c93a8c3e93553a3c1fa795997f1781869a4c811274f9027d0bf34c23e7e1a72199a2cd2b78389320428d7eab03d8de409fe4e1e6505022062e7f0e2bf7eacc4788f3d84f4a28f0b2e0517a5a7ebf45ade2725)
(k 8 5 12 0x1030f598c5c0598bbf50e22eb71fea3458a30ab7f90179c6443c5d3e2ac870cea327e232a381bfc19dea43835afc99cfc46d4efd133a6a36ff5bc5c49e4a598a71cc41912678d9031fe378c869a9c44c847da1e2ef340cd444c1ae4a3f51e38afc38aae2e095afed248d2b51bfc4582627eccd7eff5bc5c0e3215bc1d3e0937fa0e0f2b7156718ba7d1a41cf305fcd5fe256712de0e9f17e46de6b309ba370f0a77dbccfd9a8b726629c798dbf5ea17f1b29c46d7eb70b33f96e5fa1e7992c5d0329)))))
(br 91
(br 78
(br 124
(br 137
(k 7 5 11 0x234989099ed9422ca336dc3330d65c8ab508892722a9171dd3d989bc4f49ed96628b6cb4c3f48a10b3db283fdf699cf5429515e10e4510f571218babd7659855c9d7e1ec81484499818b91733d84409dc4fcd245ecb0711a4cc94953073486111e9994e62d3508b895e49de628d0e27e51a2d7f1f5c9310fe5048bb09292151e691460a392cd2d30a39a481a58692ae7f8145afdb325)
(br 125
(k 7 5 12 0x32d965a43507349ca48499ada8689387aee6a71096c1e424f61e4cda685090c1ca249cd252c90c5e622ee1234d2d53c9499828e733312599c8d760f6af1fe385a61ec9cb4d2a438e1519dc1394a86992ca5a61546992d23136cf5d93e0e2544ab3c92da494c862e13653098a6b394aa4c519394aaee1ea11b64d61e116db10d6d890d366a1470792e0443db690a3e66b9)
(k 8 5 12 0x9555c1c929071a445bf52a9324a449253c869116fd4ac7c8b8732b22a5211cb1727e0e0e1269587a842154649492c2427933484958ba842854e8686f0e150a9e6b0f5dc8c5f87ea56964c5b225a9599a325953527292c8c909254865a1e45789594c5d42bb139348a11441dcf64588b5f9a64ad90511a492b64d629a6922e3ca4d7610a950613b87751a8556364366426b1fea310a9545cce0ed323e9994f4cd0a28c772729527b258491f23e1473d4a92948d1f72c2433dca8f87e9a494dcd1fc1cce1edb0a352d722e64a0de95146b917e36c9fa2d731f8684dc9c6cb4c3586b9a8d34a8b930ccc508a221cbf4089b1ac872fc6997e2bc4fd0ed329e04d228d732507799933678958f93310f251471f5c8908d334c95b28b8384c50ed31b222d1f9097f25090cdcfd25b3369a562ef3)))
(br 112
(br 153
(br 154
(k 8 5 12 0x3bb4c3fb6c9787f6db044b48b90d3788b43e3edb129518d32ec8bb6c8e0db22a2cbb379dd82890fea685dcbc3b9269536d821e69525e9e9534bd2b1f0a9c8434a5597071212427f8392f8d8db24e1efb7eaa41cdb6518a6b6c51bf441e2aa99211f686b6cd33b21a2431b7dcb413e7fbf67a236c12730f6dc7d161f7210a13aa8c2731f8790f7db6cfe1fb3d0fb3aa8d26b9045bcce243e720ef2f0777789f838bb87a8d8319)
(br 138
(k 8 5 12 0x44d3d11396c347e91f79a0f212764a62e4a54b4a88cced29898f344c89acc51a9646c51c66770d11b94bbcaf6521a518930ea711a6894a851c1c146858690790a2c7facd7241c1aa276519e1728b8990720f1f8b93b216424554d04558ab54851b05de2ac6f3bc6983bc4c6b55aa50a1970f14ed324277a8d2a1fabb21a285dea321a90aac45e7645d429b40cbc28cd621516254a31262764f63e6b45ae5e61bc9e9174096c215128b698799fc42a2d969f18247eaa0c1aa916821a4a32630f4d889a62cb097bbe132db083ab049dbf67adb)
(k 8 5 12 0x34c8b10794bf4305161f6c19ebbc89c34435723f4c14090d2122e662a4c5c60ca4fedb109899491a634d532d8b854cb5de4b422a8c878cb3986b699472f1121dc795cc4e1a1de89c242e5532d0d24487725b4f5cc35b68507760879a5e50498d3cd28520e34cdb1a6a0cbc21b592f9fb061a950d38b8cb126d3a98894f90d5192d1461cd961ada70d9792d42445c5cef1564f9161142e48b413bc3626283091493bcb4349171bd122243b9bd730d6d8fb20e97b2c8b86f1de8228e5eb990881114519170fb36e830922a240df3994a12a1286798451a65fa9883a1435860c7cde224fe51a088bb4e5ea91e64260e4c4278dba0a2dfa24c3bb4d42694a8690d34a8424e2bb77894c3c8bc25b6a124225e7786ae4eb55)))
(br 139
(k 8 5 13 0xb31fa87b6c4aa1e930fb7ecb425a8779887cedb71512d899b71f2423f521798449fd0f6d86dd2c6dabe3eb91218d92148c4a8794861e937d9230ee4e498c6cfeb30fd478fd448a4c6d0f5c9cdb6cf0f2205b64850f0579ea50913377eb6ce61e521499394847aaa70f9187ed5626bb1f60af4a94f4b6970d1fa2367f98bfc56444a56ca9094b97c1e2a2844f8a19796c4aa722249544d827f4844a92f0959bbcd42fd9483f8eb5501965a556728ba59526b1393f955908b92733b7e9e4548908c17ea06763f48a9294e5faff0f63051707a5a563ed3)
(br 125
(k 6 5 9 0x21e1074aa1f214989354509137631564dc6e46cf028502ef3aa4610e7eaa66abb0a754851c9c3fc4c97aa651c3db646c898951824acbe36a31359c865a6c3dde46e4329)
(k 8 5 14 0x53db64dd531b1a68d829eb96dc6c4ab4e3f0d127798a921a7ea427769c1c0eefd5d8d347c7f5cc4c918ab14255b2c27e6b1f1464863f0d799fe039cd6a6a924243646cb87a9c4d63626a21d3fa7c7ca7a3f1b14f37a5a242950b9486831b12a5c88590cfe3f0d79851b4c4c5fb3f1a7190fd4ac7c3f6822a50e156b34a85b2e5471b7f851bcc7e8f53f6523047f236fd9aaa48da4e182958fc34659a6215e63cd732183894b0460a544b53b3a84fa8d83151a61a4891d63e2550d21a533894625a8927693976a97e84ee2afd2534d11b8fae6434189894a8c90b2c6592917298ced46db22a94c4e1e8b21e2552f25f0f6d897b3ca3182868a1519d43065251a548fa7a6d8efa189ebfd66252a151c56360de8d9fd0f21e55451cb582ef01c62acb8d8bb878a1435472f898197613f9467fc564709))))
(br 148
(br 70
(k 7 5 10 0xe926a285dea31f63ed167726651a2a8bc4c29c8b1173f548538f289c6c3c9d289c3d66cb13e72a2e898b33941e6964962717298e5226b3308a914689acd16d30a7659ca246bb3bce543892c3cab0e587b2dd243c8d91b84bbc8db6546cf1318a87ec55661829f26229dfe7da1c59a8e6a22ae944c6c8f222b0774b4e2ef3)
(br 58
(k 8 5 12 0x718dc5c2843dc6dde44c1430951bbdf6c132c6c9ca304fd0c14592a69093254d3411164aa7e2ed314e458299d2c11fa3a646958b8bf12a3ae5a8fc5c65b653ef30a7cb499c5dfa25e810dea71ee122268f1ec1d32f3bcce1e07b24e9294cfefb24b1315903fc9646898eeca2273d97c3d961bc479134f95d3dcc41ee2e22f5580917077b2a5f330b1c95330f7173bcc61ee911e28439a3cc216550a3ca60739a9948d91b7e821d961e27e26bf459a44aa3e0e68f50c2582db)
(k 8 5 13 0x599dc43887acdd2551093ed2626d1f3a4b6951b2518950c2575056689afc5067a27b258789f4bcf513e749ea4aace7e494872566acb0ee4548acfca687ea269e99cd4e5458e57d8a122655394609fa958bb4c7e8254d2ab838a9878790e69b2ac2560ebb1337f8a9243075d95e462541a57e7306f50aec5f92ab312587a126ca8e360b39ec6c22e430724a7292b0f659073d483a4c24d76ef095a58f554e4221f313d65f1710e97aa5f6cf11354a2e0a69f2862a4847491390cec74a2f2520e32d3e1fb2143cd4aa16c32e6b5311774b052af31f6142413a448e2e7b17f2f8787707947d3d5da843b8e63d897aa61ecb848a114450bac22e9b50844e1287cf6fb2f0abcbd4244c97c3d974d2a89b0b65f90f2feca778a87e9dd3d2120a33090f653bb052a47c8fa9c8791f5f9c5ca0eb399c4cb0a384a85eadb)))
(br 154
(br 64
(k 8 5 13 0xa309b5386cbd64b0f11221d530712554bec6c8d9a08d99792a2cd7f1724a0fe95232a35987a9b2bf0f54653377a8c1fd2a1dcf54654616519116a95face360955993d12ab38da9c2ce3643a2d961fa3f47ea262a2ac44d3e328b11f17f336088936444a668fa55fb176989ec948910f4ce4aa97dbfc6092a136c12551246d1f23f410fb2a855448a10d20b6494db330d399cfc9ecb83c849291b34e3ebf5484fa4c4c5831f045a99363245c7122e46e32ff1462ce368bbf5b2f3)
(k 8 5 13 0xcb1f6bb166839b2a324a8d9a632c45ced52535b20ea8b3ecee152d3558fb34c929f6395a74d1a6ab978cb0a6fb11672a2e494a5c5ede394fed34384fa248d93ed951bfc3f572465b21257eae5661f63f53b33c7eb6552434cb1177eb65174b4386ccc546f32664cd3f9c84cd82f30eb93bf44c5fa0feaf5cbee2a1d647de6691e63fa4e7588b1131f1e63ad1e7799ae61a1c48b2245ce66378a744ae434912262f354bf63623f0d1159393fa19e647d01399fc8f8b959da42ce76eb19e524cf8d9e61eaa959bf4ac91f0eea1292ac93b32b060250493a766923e5048f3bae61b338b9590e6266535d91f177172cc0cb39b691f22aefacccd82690a360a2e891593f8554786f24a6594e4622e99bf4989972511250892ccd976139966a927e9e92f8a88b8f823cef4916d86cec5986b1dd171f99ae61edb))
(k 8 5 12 0x49428e670d152fb45c7e8ab1a68710f138a91333e4a34c8aa4ab93a4a32273f598fb1b2d3156365a6a93a47ea4b138b88710ed372bfc44e0e4546920e75a2ab945822b6145c4d6624ae91fa92c4e2e2e453aa45ca2ca31f64951f459825cc4c8f8359de660b99fc7e4ae986bcc2ce1229f097287d87db2e7a85065658af8b8a79e912fd8a88994ca729f3115efb9290922686c9429333478693b826717a49a509b8c544488b22b3334844c56131f608cf4f48d87f07f8db3c44c83333bc3446d1f19e7786c944f50a21af32d91722f0d75c5572db)))))
(br 84
(br 70
(br 148
(br 121
(k 6 5 10 0x15e8933ca7093608679dc53d3dfa8b12636516116cf53a8c9288ac642559e53c6c8cc5dfa22b190fe872329ba9dfe0cf45bf467c6cf90459fc4aa4d83177dd2c6c92a47e2f13)
(k 8 5 12 0x52e2ed306b305123d4fe34c3d64a9f1a71749bec8da9c47cfe41d2623313598f520e930d6d9698f52373d0fd4acd4126fd4a8951fa519ecfd968b0d9878d98386f496464d497a4aaf7d832c1c32d3483a542834b8f95d466af258984bdf6366261b31383d15350ca9a9cb4d22644eaf256984fc8ed2d16ff123a285dd165e3f52b071f63ee7a3ed3f97c3c1311e5768ba692a0af3b916bb92c4d96f909bd3525879174248b8394b42441c87c066a2ec84acdcb4d1071770f9e8a742547259187322cab1fa1961e43d4e14efd2122aca77f91f48e1f259eacc7ea8e1ca5721cd945a8e362768da2c454f24a84dd2a8b998b5a2cf9539234be4b0f27a1dcde4ec9545c1d9646c92aec4ce5e4594c9788ba5857a832f9287f12a8b112af7ea4df6cf))
(br 124
(k 8 5 14 0x45c7d89536de7570db7992f87b2c7d90f3eeae3fc9ac3d973d1094ce1e41de622d250a9d5d35215270f08925526af7d899c1c25f337d9ff1d133839ff1908ba18db29e66286fb1b629e7f338ec3d96cf14621c57a12439765e1b6af2ae4f66a5d8789ecd499c1e3221c4ccbb0910f0f26a50613079188927a24aac871945793d0d6895590e95898898b91919ecb040c4e33570509cc8789cf64abb089d663a36dca41e4a22c79a9c848f3538cf728a786a16a21b6cf1fea723a849fa9520e7ecd4559fe41d135c8a184c967a4f5411965d9b63f54f3544c7c44e6208798a2e7e43410e8b7fc746981ae96a383ba850ad343c5c5588f1157632c9790ebb3788e84598a0d1713a287f88b2ec766ad9)
(br 142
(br 103
(k 8 5 12 0x2cc47e6709097aee664be3628c4594d495773306f398a7518a350c6e12ef0ab519962aca152c1e546a714652d968b8dbfc458f229d3b2121cb5b929ac3b925a8829d433f9ec6d664d54d42424e5e4ac5d255d90d4fc9a90d5d895116e99fccc9f853cfe5e4341567a3bcfdd325659310e64aa2c8c8859ec2445967170b911fa99ae7a1a4bbb0c95b70f27e28e4e49c4aa833f748af4fc2169f1b6d88da8c0873bd049a53e7e8b7f853d9c45a66e986bcc2bd962bc4cecf355d8790795dd0c9787f6d8db92ccca615edb7988495f570b66b15e9522a429e52649543053a1a4a932362767999bcd16fb)
(k 8 5 12 0x45da6ab07aa4cd34062efb080c6d0e2253f5587f146ab7d852d26fb2971b1266ca9ed38b9144991b59996a729a7a8d38f9b247c69b650e20c3b92a9355a2c204c17d841a2d761162562a7f22443e3e4ee2ab911649492c4e3e7aaed0e0af7da24256021ccaf47e12bb55897c7cb0c5474a2a19c8fa027344b044067e4fd094191f2848f9ce6651626bb8bb6c7f90d1a71749842c36ae4359629c1134199ba422e7f1322622e66ff8f91314e466a2db24e2aa5411735cfd337488b4cdb73514613f29e66cb6d8fb3ac8bcfe2745808e91431034f748af27df76b13b4393374a3c2671f44b6c9994353e6a53e624ce3f172822967fa791f1d34f45cfe2a27e206da225318aba5131a628d1b538834d53f45bfdb2f3))
(br 160
(br 139
(k 7 5 11 0x759a6932124960e27f4f5386dc25131f0b33f94e2cc49b4d2a29c7f11ea4a3e957985c8b939abc1fa7357a25b71509acfdd289c045792f8d87f0fe9559849a55f624ea18fd9994cb329e44853cff1b808af7e9cdb6cf03fa4d2a0e709143298fd39abc80873254a292384a255f6112347e125153f1fb1b80d3db6bb28a4bc79bf66a1e64be0e26e83b4cb944a1e2ad9)
(br 121
(k 7 5 11 0x89d142625b4aae98fcd436501988d989bf4379d23a59e53ca7b4d4e48e2644e3616d9a9548d87f46d17138fc349f90d538b2bf474c3451c1d9f250d37d91b1ad4e0d93bc6c67ced160d9358fe8b9f853c344fe4f6713ba7a7e47c7743cc52a3651f2467ec340e641a7cc546494872371f0fe1fa931967f23ed945cfe262547f24e1fe260939fe2757a284129b2c24f1365a3e5ca25b715)
(k 8 5 12 0x8da8c2c7255d95e0b6cb8dbec8d8cb266abb59091bece2ecef070cf658a315e8f9189995efb10626b3d98c6dfa24699bee020e6cf2bd1f15e2bdf7238483988f9cd5e65a242ae3e109449cd5ebb0eb1fe2a80857c25772389b6c55859aada61fc28c1ace6b39eb3c0d6cf55c7e362ac8fb4c6e10e225466b14624dde6710e24d9e7f1464eda6377d8a30875986b19d471b538d327b3b20e5253b4aa961faab4ee7b330a38ac940dd3b364ab69c7c1cc8fa2a6ca8e961466b1662cd0e2e8cf5593432cd2fd9ec6c9287f438d977c4d16ff)))
(br 139
(k 7 5 12 0x5cba47a8e936e8ea70937d9d2465596db3c328f52670f6daec7d97612a5126ebb578e9195263a4db1d277a4879c7c799fc7db3cbba78bb25e7e9d69325e5a6b24fceb33cbbc796c47cfe8783c5409efd28b192c8af43c359d63ad0e7d87dabdb715b8a247e8fd34879bf7124c5d297820c3c99933b6a8a29b3f7adc44cd2f267435d9a5b7011a634c8cbce964c65e3cceb27e98b4dd2d9)
(k 8 5 13 0x19632ca3a6a9c98c941dcdf0704385d49955760ff15578bb8dbec0d7232cd9614d3facc20662a38d91f2766cc5447c4acf443e7b25288954948a93d8ccfd9ecb13d21d4e4cc3bb2c7352ca3679b31b4584399f0f19f1b1462e89db4c3fdd51f157dbfc1fdf65384fe2a8b678fd2328da2db23f44ce47010af3f5f619c47b4d4e0d70714e34bf53f45c54538fd11b7ea9c3f69241ee28b8ad2d2a2631524cd91163691f3590e69a9c4fbed4621b4d21b2521a1aca7a3f0d698cea729620f155c89991593c044aa024557307b590d21a4c49b956031f1b25c667159fa2dd2f31e633d3317667a2c79a9e3629c4cd4e083a7cfd338fbce020fe67b2c3fabdf633c155312e26f67c944191293bec15e736792a1773b41a2e1edb))))))
(br 124
(br 74
(br 68
(k 8 5 13 0x578a0a2caa0550aa8b49879a2c4bd7641cf367bed5f451a605f7d8f494a5acbb2c24e21f74543425a5a32e13654286b194879b6799bdfa5108b6588b1e6af10f8eb2c41cc62f8935788398d96bb22f1f3886f157578c6798a0c1d96968db3cc22d2643cc6fb8eb3c798e14742acd70965c7d0a15e41d962bd1f9ab85fa450319c5f61faff34d16196798db20ecb99a2d1710d41d160ca938789357bed9e116f322684b6c3186f849072666f049cf4d70f45b2e3e24c8b94313da2cce0e0ee938793345d2989a2c3f91622c94c3ca31dca19fc3f091a64bc3e3bd0f21269cbc654987721e8b087c84c67f6590f1298ba47070ef2f57bed765d)
(k 7 5 10 0x10f65842944caa704ce1ecb378457db3c8388999e697d8cb1bd09b087f09acccd28b7e89981163a857db3c84aec51828a16121fabb0633f99ecb87a9c4b3d2122bcde0825f9fcaac1d1634c47cee2265d83a2c1fd964990743cde45cf341d16cf0849760e1f7073f88fa2f4f286176270745aece21a499a0f35131a28f320f3337975fb29))
(br 66
(k 8 5 13 0x15683c24898f335a2c43e0e3f50f45b2c5188b08ed948aab8986f22de618c84a2db64cc7ea669ea2c4593d35c2596891966d8db21e196818ed44409b765328f31b64d8c897a42fb1f690b2c84b6d12116f336c36de687b2e3e3fc7f899a467987927699446d92f69a1e7aa70731e61e2428b0f30f998892130f6d844a8c2251707799434944f4c62ea42891256d9fc11790a2526af11236d425450723a2be5e4bd4590a244584598c45995133d49c3df6cf1254584854f0f0a0c1e42263650de2aaa65d1419f98cf389a2d9627f4f14399a2eff1161bc39a2e4b0707121cde4cc8f14398bfc8388ecce8650e4b3f45c4da6d9)
(br 50
(br 69
(k 8 5 12 0x4f6666792586bec44c5c175f70f177130a59b7193959e3ed075d84862e4860ebb3884b1e6fd44cb419f4b27f1d7f8bb1129e92590cce0e03fd368e4fd2992aee26286cf4cc6dc74232db29b2167a241e4c64743cd7d4e535210bb1d67cf4999338993327a89d160e36dfb2987b2c28c90bf6666d8a0a24db112a3798cb36c65c1dca23a7122636e9e5fd948e89f95f99b84f33d17e6d851c4e972992c7c33dfe242cb878d341c1bde650d7f172e20d35fc5cf38ec4e8a22e5a5331e6204ab4b08ad389c764ad9)
(k 8 5 12 0xfb659fc40b4c67897bec33e667dc1c5160e2530791c5d760bb130a5c4cd33bbec2edf6cf0db34de67f8e51e61ea765829e1ecb125156664846f89aec3b94e41c32cc694c4e4ad36ca3c34e662edf647487bf54e28cd311369b2c89a0e2268f8baedb241c4f9b73321e519b6a720e1561efb9aa2443cd3a5889d9420a0c895d8cb28c5160e0ef41b8626bb0e51cab29e43651fa5c4d7717298f334c87b2d4e4b425b3c51ca44490f4d5c24b62e1e43fcb59e1463fcb487b96525d20e11399d86ca41e5219f3325b07177139ec95f693))
(k 7 5 12 0x22e4bd969387b3c1332ea247d912a1b0aec34d1e43cfd5385099df623c4990f1a72f5dbecab35121538a71f66db3c8a1b2f336c7d89f6d9fe4e29c284939e915465946c91414c226d929cfca190791cb51e4f1f621c4990f631264788f70cfe27571f63ee2ea75d8659f6a70c63ed2641c3b93d65c4d1ebb10e24d5511e69838484a68f89b65a725))))
(br 112
(br 66
(br 138
(k 8 5 12 0xaf1fc47cf53f83f98d12db0d6d30cb478db518731a66d1b6a34490744d17226db3f889aac2245b35a1acb1133fb6c6f092362be422bd5651d962c24511b89d050913f336d84fc5da63bc9990f90b2c4797edb679211074a8af90b2c92891a272746e822131f5052199b6cfe6f1a608ea4e1f3f12387c85963cca36da9c329075947ac752a1fecb36c658fd435e74f23af55384aa8c21f1f5fb6c2d9218393b2871d87b2d9e28d651de9f23a5d0c608f13398d6425b634c8fb6e2e41e42474db1471b77915128b)
(k 8 5 12 0x42487c743fe1287d94868db8e90f2964fe1f1da89611e71725443d9669cbcdbb299469921659b621ecb1a69f288879bc8a891164fc659b7651a6659b643e3a651a6f553909107a0c8445a1236c6da9e6f6506b379165d1b632c93a2c37cdeca9f1963d5b61566f4dcbb1d1b64bc6592f6d92e8a1df2f0f38ba4ebf0d645cf245eab139690f1964cc3f8e757505b7098e94121e65cde424544c7c44825a25163bc519ac3fd7e2427344a2c779bc15f218390784c8d5623a39d2d210e72f2624abfc4a92f90c1d961cc47c9428c51a25df0911d848999be6e2fe4b0f6d9512bc3f8db45ccc97845d0e1e0fedb1128b9998c34a4df6cf))
(br 74
(k 8 5 12 0x15e32b040ca8b1b67e9bcae511fe8e8c13291420e1f166571e71d8f91341c6dc9c9494f3791b3286f9b95c89a131d659744751605d45bccd3578c17a897c85373f5961b67f1a7171963f90790a2c6588b0ff092bdd469906474450ee5d45b04458cb031b2d174922bf63e890ab1a66d1fcba1fcc1282fd7d9133f443d963063a891558388e9e4475e615e0e5d6094127e87b2dfb290fd0fe199768232c87bf4d243c43cbac18ec55169311d08ac6e0e1471b7f91d23b1599a2c3f9156dc5c18e5e24c2bd27578e92f41d1b94becba2cc0ff41999bc909661bd0f999b60a344cd43795e450ee4f55e43d4c9ea66698da2c1fd961299da2c45aae6645c9e9a526fb7eb3c8aa7a34c3cd1d3ca4c1ae467dbd5821b72f0db3cc43ca53d459a5faa7)
(br 50
(br 73
(k 7 5 11 0x1b441e7b2108bbec9fa2f0f1ca0e908ff41e7a7907f0d22771d1a53d47aeca652d3120517130f39f95e41cfb9e90f3cc8bbed3d534f21fcbb27a598b34fe2a8b89bf49e90720f3d3c94b112bb8b93d113350fe4f49ea43453c94df651c47de64562644e66b328a0aeaf7ea25165d)
(k 8 5 14 0x36c6dbd46d9417eb2c44db649c3cccd9621afb1e67dc9c699b71f133659a6815387d86f20de6af0cb24b4d129f0af8b887b6c495b7173f90f1e609694cfe1ecb1f6d353839b2d9e4dc92a0cef1291de461259fa2f2f25f69a1c3c69a463b83ca0dde1e5231eb438bbec12f5353f6590f34d84779fb3d92c4d768f1452e8cb21e8e974596622ec96521b6454749f0b62ee1e114fe5845d8ff3f93f1b73187d964a4f494d95fa6927ab0a3a5d8a88f2630f1291671598b3c6787f5f915608a74ccbb0d27f20f4b0a2ca5b70f92857262697ec7c105fa1064a29c43e4b8d94b2c2427ebecdb53bd50236c5052d609fa4521e20df61fc8fc85e63ed0f6dabc2284860ef32e87da2b213cc24289d048a737eb2c54dfa3ecd622efd6dbd5128b))
(k 8 5 11 0x8daccdb0f347afc4cd3e44d1ecb1823f469c5e6a7a9171096587711ecb97974fd8aa24146659fa459a90e1967347b3c1ea897d88a9141a7357d974fd22645e2a3d5fa0f53790f1fcf522d6e4a8350810cef1343c4f4909de265322656e524d6ca48c919dc92bbe3a224919a63bcd49e9de48cef2597bec2272f928a1c7429ca49e1dd0d8a9eb1747aec9e8d32a9251098e8f37e85110f5d9a49f92c54a623a5b03ba8a9ac76aebb13d48652d310f5dbd5f693))))
(br 64
(br 142
(k 8 5 11 0x1a6e515649515228a31967f0a3808cb9ea4d0b0923646ce965a9c5991715c931274d6993f4a5963d432d6693196a708f698d38b886d942a2c60a2a29c65a24aa45dea12f38a4c80b2cca24ca73bc7aa031742bec8b94e2131f8a90f454143259eaec7da9caa7a8f52248da2e47cf545c04879134f51e4cd1712545c3e3ebb1017da1ecb328899f68b17e1426f3ed17809fca742b6c6c946455f629c8914eff112fb2a851b646da9c3f8d9379dc4ccff539b236e0319146404febf42844cec51c7c8f8a7a3db222d260ab0d53b4c4fd1f4594593890a2ca71dd26cb1269d853e668b0e2d365beccaf3)
(br 154
(k 8 5 11 0x434d90fd3ec8a890a78a8897e82aa2515838d37da7c6991b11b35b2d4e495f6ff087c84aa242558d8552b92541cfb0aa8d9f71797b3c25e5d7d93f2091f0fb20a4c5dcbe2e2eccb1170f2b8d309f1a59651a9c7a85fc7cf55991b1a46cba596224932668bb65a68b0d397946fb7f84a5013a5961123a602458f83a5218fc05b28b1011a59626eff147016c89304574a2c45a8e3f410891f6939d92923274c059627ecb2524fe0274a2c448bf94b4ca38fa7de665)
(k 8 5 11 0x7e93b83a844793e53b6415c5dcbd1e4f88b87927a5f9ba3c6ca7ca619e425b7651fe87a133d53c946ca1242479a7ce210919e71508539f6ff49cbc4985b1f6f369a7e8a41c1f69387829a3d765d929547d9b629cdbb2bd47a91b32d4e32c6595c6987f65a7ca68d9899544f59617f172e8ef899a5160535da3c658ff598aa8b1760f2bb29d26494bb276fb1cacb459a59e12657126242cba688b2ea7c90889b2e9a5509f08f2992136516692ec542fe7f257985dc945d99f6527c3f50f5d9652fd9e8b12587c7c514fe7d91b7e8694be1ecb1175fbd5b665)))
(br 74
(k 7 5 10 0x1f6f31163d43722da63ec3fcee8b79a4c41887a1d172287143d16bb090e24498ddf622e59aac3cceeaf378f3296798f32526590e36fb082388ef49a1a5652923f3d7fccc869334a636a1c3d16cf08f90469bd50e22ef5196699e74f11669c0424c658f28b67cf50aa7)
(br 66
(k 8 5 13 0xf3114505b64ccff84a2e1a6657d8f31b67d899b6e2e453fc04d90f36d81be02db39b3c36d060ded36ca7c69a027a867cf61233c47bd5f646433e7b092427abec6e931f67f93f43919798fb27b33065a1c3c8cbcd2616432c3c8f996ff06b9e93323632c9399beca1c3ccb1527a53db645cfb90c059e21d172666590c5f90f59832cf4ff65b3c8994f4fdfef36ca2c8b91b3ed0e16d1b09387b2c425264f49ea4d16fb6791514b8ca1c80c85e619f3d464999173d4a1cf516fb08b67c05b6a7)
(k 8 5 10 0x6797614f19aecde33cbb7da3c45c5d9f7213f8a6932025862a3ec7dbcc879f6cb678ef27ef31766cc962633d7e4048aca4f30fe47aec4cdf62ec8dd4e1ecf6da2c405762edf61fc799665b19e530eb3bca6fb49867967614588b2ec45894d2de693929e43ecdb5390f5d8d3364229ea7f4f90e17492b646587dc95e6213256da9c1fec20db659ce4acf1258785367aed1e3ec0ee4b62e84a86c3151eac10cb87a122ac7dca5fe1a6fb10ecfa5899bfe26424659deff9ec95266d)))))))
(br 92
(br 70
(k 8 5 12 0x45c89a4c36cfe1d5160937d87d9d5b67f1b68982989ecfcd6f349a2e2a9f06d9fb175588b032c4ce945bcd263ac22d26e913e3a48e9e4899d23a4ca8b49bcc88a1e44cfedb8a8f31d28b2127d87b50b6d9eaf08b498505570d22eb38a8584fe8fc5c9eacc9ebe54ed306794d562bc5389357badde07f1ce22eb4f87fb4c29dde06f8bccdd2eb1d69f8ff748a71e423e4fc466a5854f41e2ae98bbcc798755144fdfeef13321d0b0d55c4d16d9)
(br 66
(br 124
(k 6 5 10 0x77855c74c636eab432125d022dfb13116f3578631379990e1168955c4c45bcd4693093798f36db3c6d8798ef6d836a2d1236c45bce7a4551888cf497beda6a7)
(br 112
(k 6 5 10 0xa30451a68753824da6ab21ea3146266f38ca9e1a23a7da4c44e2aa390a2c3ed5e2422671b4594f1551bbc0eea15790d3bc112a7868ef87c5546db)
(k 8 5 13 0x93a1b64a70fb1b24f54f1b30a2471bb8ccd46ef1462acbf498a33ed4ee52367f95e7db3c518d914e6d4846786b8fc3516f315e43d4250c44c5546044bbe124661aa353b6c798cf0ff1febf45b64226ff6c915578ff69a4d5621af327ab308b7f84ce7b0f5987979b6486b4d4e691f622b2107dc54d6794588b34ccf0892fd16d907fb64364b2872fd1693558ab2822ae7aeb22e43dd6b31f654cab156eb112f39090f33c43aaceb11b90bce7a8b36d4e28c4483c879a394135a4d5e1b2eb0c615d5e8951844cbf448f6ab242a78b8eb17e34d26ab26e44e66133499663ea3146a786a2c5788da2c3ee42af5584f52721242d929dd646c8dc7c43dd61b62647e1a8b017cf67944bec25a4d9ea1e759f627a5991a9d46ef03d8f33ba855e50c083a4c243dbed131525e1de8b1e48a2b85f46c2dbbcf6a751b6ceb11)))
(br 68
(br 58
(k 8 5 11 0x4909e05127c4c86afdb311049c862224c75bbd82a70eb14e6d1d69312183847d3588c85e6d945a7c11697c8622028c46268b6c86b3043ec759157d9e64223a55a6ed989c45263cc7d9063ecf33cc44798499e646eb1e690c7c91845c85e6d94fabc1b535778fb15f21435e62bc53a131f6d90d21b1321b2d24260a4c8690f60abca7708571f71d0ce364f27b20e8f83ee3b153cabc419d67d89babc57bee429f1130bf89c7d1653c348d91f8989bc6c157158dc7e1246c75c8d4e2366309f2427b9b9e5f6ef2668481eeaf372770f4cdf61b497c54778fd4e0aea187b1dcce8b24615c7ea78fb6e22a3)
(k 7 5 11 0x14ed314ec105f916f98fa8c4f9f23646ca7c6da9e6a5508b34e2211145a8dc31509f578fb1166da9c3cdfa7591336cfe3cc7d9b6918db79c555e9f888fb1f60d32169a9c7e8fe1b6f32426dc7d5e9f708fb1f618d1f49a8df265))
(k 6 5 9 0xf953b4cd91662ccd3146f95399e6ca0c2bde6126a377824cf2d3083b583ca4e46a3728cf6d857946770fe7595e9f11f4199edb888f336c24ddea334dc275))))
(br 96
(br 70
(br 109
(k 7 5 11 0xea1b6229aa843fa7c87a12a32224f8fb1e71722f0f5794113ba1c448ea12af519171d289abc20d133a9274cc8b3ede69f0f38e8898893d2255ea33fc5442421e128586861424e91d2210999fe2f594a93943c4fcaec7de626c34ce41a5366b87ccc3a5423f50f448b32664cde6a13fc5e6b01057898874d4ef2824d1df1151883133299121ed1d849d43f40ee692266b01279090ea893dc5d42bb)
(br 121
(k 7 5 10 0x14b45ba474a844588b434f21ac4c55e8b74a5425295458e98bacc27e1a8b844c87a0c3421d063a537178aa24a2826d13454a88ba556608b44c4dba62e9512a74c363a27a9f45c2bd461fe52524d21fc6b22e27e3f5d74a2e6b0108e9e4b345844c55f616729044916afa2c4c26701263299a94b137338aba44d87745a221dc8f9a7398e8eb2bd121373126613733a18459de971d74a562e93)
(k 8 5 11 0x45d07106fb2124d5a61069e92951a2efb13ed38aa2423b259e9a622f2521f35255d61154ac5df6116b324b2989a4c26d1625e894961a1e48d9072f284494daa377811733acc1dca22f471f6a31cb2322e3be2b091de4562e3951d30913459e42ea8ac25de4262e894aaec4a44aa7da6285462849544c6991622d138da1c5852b175984fb4c445dea31097783dc5da71f449451129512ab308b598299ddf6e5069c7e2f1d22e45c34a2da7358081e62a26e52e5044a55f60f212d1250a55a717092ca5d23f88b89acd26ff)))
(br 74
(br 112
(k 7 5 10 0x11199b6c8fa6317041de71757ca436d3e36d5e0c31128c51abc53091b645c429eda64447aa2d3626c22cfef35791110d93857bbe528b1b636e2309518db0853db4c1fa8b79abe3e8921e4d84d913454d38ec5cc242445e3aaf084c562647666b34581b512d30f70f7da4c1de7b519a626c3f5a651a4c3f88986a15e60659ba2443e22ef10f49c5df6a7)
(br 136
(k 8 5 12 0x14617f093d5674911d21e75c5c43e2efb3c8eb1d71784a4c13d8daccfe3bcf551879a3b3d4a5d6a7093758db3f8f551a242254e4750909ebbe128e9848e9e536bb1761bc6dabca72391545e4629c9236cb22a68b176a727a7e9645384ce8e6dd248a29f554f66e792081edb6898e9171f648dd65da25ea43ca12267b20e1ee26eb1d64187da36a35383d98c46c7b9ec3c16e8244d1b3da8d76ef011546bb3d93d146898ab6e1275)
(k 8 5 12 0x3f9c45395ea89e453907579248388b578db10791d1ca7a7a7e87ec5d13aecdcf2410a74f88b14f3cbec1dd1b729dea37f8af3ec595153c88b7495c1dd167b1157da7db73113e28dde2244f4419beae9f05b459edb7091ca0ef29237177d88dc5da60fea712911293da5f64cceb989298dc5de61d25662b3315f1722e142e999c3c4ceae4f4898abecaa850cf657c5eb21167b45653096dc743a566112d38b91b5383fa7c8b8a33a62a9308735837a7cb71f7989b11784c545191769c7c9d9762130f45e3edb0e94ee2a1470d8fbce3a1f628d125d9dc8991769883c5df64748f9fea7112fb79a4e5281)))
(br 66
(k 8 5 13 0x48c8cc4c3c8a1698a71f669a7c5fa2629ce6b33487d936930f2a740c5c499157db941548b23e6d0892fd3e21d4e4d9a4818b90108b4f97e8911f8ca061af30455090926e2a56571147ac88bb8a7c5c4ea3ed33799366980b6c115b62fc22e6edb1d53e34c8b2bd261f69f13e2053672879a05669317e2fc1fdb669a4a262a3cc349e6791d6878eb1f8eb3a891bac759d4d6ef21e45da72f048e1e77cf63624a8ec3c8789b91bbdd68753c44116bf13f1e445c4da61fc8b6da253e07f898bf22de62267f6da7c49a6e2a08b869e43cb4c4387f86bcd4ee1)
(br 80
(k 7 5 11 0x598d38f849ace527989b88392aedb64a53d167130729ed33253255db6e22691a63a5e61f6d31137d8a775bce5223f1388874b4e6a236a31ea28d77117288915e75844c4d76053965233da0c84a2547117791722e88a53091121338bd26aa0f7179a9711338bcd63b0121e1ee2e0c27b849232664ce2e4de26534781a46f94a3b1707b88a530944aedb675)
(k 8 5 11 0x3cc708efb1ccc1a5161d28b699116da7c498bb0967fba4d2a7126106938e83ed26d37085fa7c21cd21a506a79a9547583ad1f40c44e1778a74be2ef50fd4d8fd1fca728e3e7a875cd426d0e3bd46f507f22d154f873539a6222044ce2222d5edb1ea204d2bb07e2ecef43a9c0bf9ebf4d222cfb36cfe17e3f9a5a6136459b6f357a7dc2650eb3a4499d28b2667d9231cdd6ef5387908b4262215e79709eca188dc050f8e82be531d7d887d5612db518ef0d2f322e22de6af093368899a5161fe8b9ab4c2bde63eddea30e944e5223b01253079a90922ca788bac424849ed5e40509518eb1017e9d66945b6d3e75)))))
(br 93
(br 124
(br 74
(k 8 5 14 0x13334c469fc8b84e6ca9ad6e667ea4247c77a273314f18e2244c34e66898fc67c3e72fb25a978319fe7317228d3266cf1fa4ce1f172e9dc1473367a2e13396c25a7070f65148fd567245dfa53d2f0678992f7d92f8490f25e7e91f17a788ba3b2122efd34984ee22671154516723892d25aa2c85a6fb11a23cd2099976ab09699860f2920e2431355899c443da530f27294c4e1213f9898d4e25e7712f89953242638787f34e0e22687db489b4cef391021dd9e0f24093c878fe43e435331c45f73d)
(k 7 5 11 0x8792989bec969a7170d37d9b6146fb14f0f1a634df70722cd47d8d34fe3a2c2fb8b8908ab810f24a424cab9e915a7458391730222b640e147915a690cf44bc34e7e7f27e8f8bc1e27250516661a4c32509efb8389c9e62ee513387869b662e55d9e19c55a52fb06769ccc115b3178990f44db621edb0af878a3839166a0d399c1c7d93383b3c69c5c84a8cdb0578a75727e3bb4e7a4fd1783c4e4a36dca8d))
(br 109
(br 70
(k 7 5 9 0x44c044a895564d245d130f14e8b9cb09139a295d9982a8e656e67177e88088c34c944e60299c5e1f3524a08353bd4448831ccc309558ac9a42aa66892c6729ea7788794c7329cab093a93f1133b93544cce2f11)
(k 8 5 13 0x48d1b49446ecb1713f8bb843d6523862646c44888a054f2f0837a9ee2efd22e11e3dc5e6a2665304574a2e8392c3c1ea8322e999dc424f63b845d06617aca4538831ee133d10f1ee2e3a47b848369ed4f1d3488b9dcb1a7a3f53d53ca502951232531b5391b28650e367b8b91114e3d65b291c31304de674910699ca4d220d133dc5dfa0aa393a48f246eb0a6acccc3d93160e671787892c8c8993f91814c6f2597d4451925a18a79fc7c4fc3d9fe265351b87cf4184a63992d4a83d44ccc44c3d9de5a1fe7a0f27b21e8f92b849984591956555335a48fd2caa538a7287174a9cb1d0d2448f55347a9d72553898a4b5d0f2953dca61275))
(br 112
(k 6 5 9 0xfb1f69b26634df72f44c97a26277133792511e147354493df62aefb133879f63ee5e7923a8d813cc71114f1d7da8c948a38491144c4ceaef)
(br 136
(br 74
(k 8 5 11 0x226839a4e511d879de23b0f9e851c6c3ac8deaa723a3f92327a4569f1d20f2f318474f28127a4be460c73348e9e693b8236f59aca48e9397acf6a622a8327246c28eaf2fa79dddefb24699894c3d1b1023d9072f11b4bdf6899dc8dbd5df092860fbacd4cfe1373dc56463bc7da13154191f2729188aa0c96c8e9efb3b8fb48c4684534838a5f3384c54454f248e127b8382db5394d65ea084a3c7f3dc1e2717)
(k 8 5 12 0x4a49aa247522a20e5e09e3ace72f3a9e44960f1311b3982288f153c92574a262371523626b4f7da6c22851bee6a8940829d12731f626eb23ee3a1f6eb979e49da86e904d9133721250cc72f7d8a73d41e65f098da8ca68fd2386d44c4cea125455f70910997c6c36a4b1346bbc908558eb09519151e4e90798ba0425f598ba7625f0945e461d26115924624e8e6974d9474849c96121a717accbe66752360ee5))
(k 6 5 9 0x15443e02594ac5c7d81b25597974958ba04b29251ec7dcbe2e20e714a925454498c29508da8e12ef46ca425a8a9a5f63d44a686252f58abee2e7291f0fc8d1471b08a9d6424544569e774abeddf1d)))))
(br 105
(br 124
(k 7 5 9 0x7d9e44e5f64267a1c47fa8c1c5027f83a5465a2e2141b443a151a2150211d929b44f91d7990e8588cf5f6a70ab428a2c960e0778eaac21e3a29883a148b25898ab07f22c9444c81184f629d1355a162ed9)
(k 8 5 13 0x18dd2a73fc449153fbec3f8fb1f707948a70eefb8e8eb24efb1275388e9e5f7154f8758897d9fc758934bdf68112753879226578f3377d9d62321127539c2111a4c9509213017facc46df622afb519432124263e938e8872667aa4c6593313365c25270788b9427c863ec81538e1448e1394814987ea3a810fd7db84a74a870a2474a5488b944f9cc758fb4bca620c49cbe0e813a8909fa9511ad91f63da255e3644c54b44c616c9dc53c44898fb53b850a3ec9341c891f63a4933bc744843cc55f642480d64d97f87b12aa99157d9251f6533ba7e520e93ba7e227502d9163620e9544cf62542168b0110b157d88a85b4aa7c7dcd48d9f616c533ecef1d7989f2148a9f7071f68988a044dcf67d8813a8fb2cd0e8991f20e53ca441e13154ab843ad66202592731d0c32922a1de52f34a92510775bcdd22551189a34ff17))
(k 8 5 13 0x90907929fc42accff08587be41d5b612188a124d4fe9f246e58a81367121efb047beeaf1d3a91d46b6e026cabc7f82067f331337cace1e3d4f90f67cc5cfe1e483bcc41d96e52360753c890c5d0f45652837da542243a91b013ee860c70922416d87a14c6771293b90f31a6c319fe462aefb79b6d5e43c3be528d1b71113643db6f911a46d117790f6d91141df227687accdb29c947981e4810798e9d5e7116d894cc444a521de893ac7636a720e1022361e9b5994b22426d024f4ea27a75aca030f6d8e1202db08933bbc1d622e58dc2546cf)))))))
(br 103
(br 92
(br 136
(br 66
(k 8 5 13 0x116fd16640c9f92ba0bed16ef0b3122738d8fb1f73f1437497f1b0e9779d516ab07ea2de61e445c86064ad0320613d3c9a5fa70a2d263e4419e64853d819ed42242ef0e222cfd22aef3844997642fb55a5c3587b798ab3b9031f2fd20624e40cfb7ea247e9e715348fb08b1d455c21f6e106f70a4ceb214583fa84911033f86b7ea4d6648422e42e124207f70c6cf649d0f0c67f3aa841bcf629c630c7433aa441d6421f7433f8894e46b1167b02cc3cd71d70a4db6af)
(br 58
(k 8 5 11 0x9fa2c47a66fb07b3f8244e2bf1174ce6b2145c0c5f91b1d28b48aac1167199845ccd260da8f44838c84116717dbe4db0f61ece649bbd2248477ba43bc41c5cf21f5227b0a8c94aa1dc8bb6e9a1dc6da467f99a3d42bb26a26af927c459435d93e4224d1b1c2244709e516fb10622e1e22c45c3c3cbec3ca0e430310f26efb4989abec87c9e0603ca26423f88b48bee86db3d81f69f22c47d22639a89f22e4f2114e4987da26424f493c548f88baf9f73548b6de6af)
(k 8 5 12 0x4f89f92a441b65d4882ea3c286db4588b3bce18a90f21edb40e4a7b50aec4f94213efb2e89f10390a848a09f819e73d2064fa464a3bc9f3862a971b62fd2e3ecbf2edc23ec77aec4fafc24c50c66174b67b57b6c27d2e3ec3db6d5e45448bb1765f8f3748e94347497e9f1a8bad9928799fa9f2cc598934b92f5dbbc22d5edb1423bd2ee18a9f43c88b1ec3d9214bc7b7d8449a47da4a5d79a7d2e224971127089159891225b6930fd8a9223ec6d8833dc0cf344a7d5e65)))
(br 124
(br 121
(k 8 5 12 0x10e13e7d29db652d2703083a4d0a92bdc4348ec0e8a41c6d8db24a350a1ee71216ca1fa9308537915128b21a153211b67bc350a1078f9b643a2c3d87d24c4f926bf388bf8c8fd0e27590c0e6a23e439b68b08b23e7686bdc106a5a7d0e4ed7e4ec7ea1c4aceebf4993d485b70392a7427e4a13e8322e6609fbf64a9d26624d7e495ee5510e53a161a10a4fd1a24dee8b0939292513f92a4e3a496333b15210b21359164d4f712642a2f172b81a5c27e4a1bcfd4291f41c83c9c4594792c64ea24c6128e33919499d4fb0fd555453d94b27a52e8e7b256a5a4e4a12144cd444aa5f72f2e90d08cd14b67d24e24e7624e572511a16cea2344992783c850a8b7b91f24aa58892148f21044a368b0d12505da29f4aa484913ac65b6af)
(k 8 5 13 0x4666627f430fe8eccdfedb05d99bec085359a67a13550e9edb3dc2367aa95d850cf48d4b89da4c908ff46a1c24427e77219a87f0b69f49afc07538cee42db4ec0c0cea92e88d2322364a8b12219c8b4681eed74742a9c29e6a24a9d258972e89d07b9aa2d3e1133509da5c8a850a645c9ec950a5d49c8427ca5a3209d22cd6434f4594e4f49ad2c25c9d22e7b3b92a1c26a9d459354f85948ba3e4a9d49afe06fd10e1d4a90ea9f5f87b21c21c759aafc42abc964b49095232d1421cfa1ec439c517351ee21d1910efd4e8c4d2d53251068b8424b6a920e8e8549892a6aaf1164f897a6a932ec8492851d0aa949a1df646438c7d330f64ecf746890a4ccb451425488ccce8e4ed3326621e771949c943a89ea4c30a5aa12067dabcba40c1c5261d6068b5f90311a8b3ec54438a2c8aa943cd57707))
(br 112
(k 8 5 13 0x3fcaf0ea7fc0c8790d21b030a192c3d5edb2560db31aa5fe22c9725efb86aac5d809346cf62af707d08d9eaa5eebb6d85dc5df61f686a42454919dd523dd2350aec24b573fd522470d4eb6c1ee6dd5d215482fd52ffa1aac274a19a890cd52f038da3c09d3dcd499aacb38d887242ab1218b890c5cca931269090f9d84e927218ba2c448932be2e9f7d88ba348b9941ec4c50eff459172428949a144487d9127b07b4487da24d69f90853a373d019cc29d45c848f9120ff4590f7d9ed3a6543cd606fd0a15789d0e2879a93526a9f2bca907b15265a2a6a51d0a8b49887099c866a9f07ba3c3dd1a8549aa4495214293524c24cf27b4f8f726b2145abdf611b1b2463dc90d0e368f17e8a8bf8683dd132390a14929ee494f71272142abd5707)
(br 142
(br 121
(k 8 5 10 0x29cb30e240cea07949c0d1a8b10393a3240c4547949a7d1a9720640e4e8c881c9c125b73512627eaf0d2823ece3213a8fb0f29ac0c9290a3dc9a9ee97a2c351aaf022d0a870a742a4c22d26ff6c88f0ff36cfa8b0f705398b6d16133b0cacfa7112b4587dcad26858a9151f72f21ae913395a4af705d819eeb3049bddfe7d85d0ba65047d86a32524a8581b6c8a88ab643bcfcce24cff0ff379dc3dd266d8ff9fc5411526d942a2d1aa9)
(k 8 5 14 0x1ff031feb30d937aac1e481b6d52a71de3fe06484ef55a5c12750db6a1579d47f94b25e063dc40e462466b18c8b7f816d4f23a588b7baa5663ec269b29fc8c599eeff5587310f9f8c62ae31379fcab1167fa06a7084942b33f8a987abdb68d17645df63dc4ce7a692468baedb610a931b6bb11a9727a22c2d94cbf42aa6060773a86d94d1abb0ea6da9c7f8bf459433bc6d85336a357626b0d50d2eab092c0d7e4557621438c555640c7bc5455cd63bdeeab22a24b0940d0adb46aa6368f176504d906dc3eb3153e8930f722c9777aac43cf72bd26b34284c54177a1477884bbd42bb3a839aa43fd163fc8b25dde246ff10b7954c6c878853c9577b8f795836a8427b3f1c93ba0a163643cabcad5eb3141429158b837a1450c6c8b7f892a143ca4e1e43492a2b0f57b6d1ae9))
(br 160
(br 109
(k 8 5 11 0x126a9077435eebb1521fd3b031432989dc543fc953a0df1505b05babcf64b0354c6c059a7636ff92ba481a8a123b191335113450c644a4aa292422d679c9399991f92a761a11f45a4e2a3252c96c47c7738a44b0aa415345929691f69138abe2af30a483fd3d5754c6dfe237612363fa748dabe064cc53d2f9ec6e121dc7f8a750c7babe9247d3d0c6ff0de3f922f754c6cab95e47d522be92f38a899bcc3ba3c3fa8f5f145798f331824bcd47afabe1a85)
(k 8 5 12 0xbb3ec8bc0c07f81a1cf727a3bdeeab91822d662cd2335cf45588b2a566f77f83de2a1fe4aa90ff7baad1f1b0a95d90328b257bc1c41e6a495fe0a610b07399257baa6464351724a0a49fe37254ebfd66e908b3dd521547baa60e1459188fa5e7a8704e95255498918dbde063ec438f71ee8b9faa44c445d25eeb38a89713b46d2e6b27e0a9a79be362bd1bab8a91269aa2e66e907d5992b256a3abcde5144ee0f1528b2b49bde1af3))
(k 8 5 11 0x4fbcdfaa70b31530323dfe27de72522e2be0e2363f667175d8a79f5e61b244cfcb2c6c4fd3eaf7d89722ebb12e3f5b2fb0974f952f335cbc20624b0354aed1e46ca7116fb2cdfe2cc538a79ec0c970519ea2de68708b4341c62f070fa4b916ff8d8ff598b2aa45791707133459335b52e55d5f0d79ba45d85946aa922e9d8189d06f4ec3424a5b2754f038d850c6d0d7488b3ec2c35192c0c1c6063ee2a49436c0c53d164ad273386a74a281768b4f86895d5d157dabde6db))))))
(br 84
(br 93
(br 70
(br 81
(k 7 5 12 0x26e369fc659cc3dd1e8f9421428fbe48aca60e2841fd43158d90312381acc4dcfea192c24778a0c8e06199038487eca440e571d4a82366716e071d4a42b30d40e3a5d728cb237292126cc7483ac246dfb418a91b2c24be8a226ea175ca8dc8c23d96f743c405caab91d41ea221b51999753f683039a8456ea6722a87895c8c516467f83b2c83c7ca0c0e4a7d)
(br 101
(k 8 5 11 0x5050f11524bdc949414743bc3c2c76794c1d2a43c839cc8f9790f20687c75ee7d276b0a0e40e821dce5253153c88fa53071158e89a9338aca5fb0f4a895c3dee8b07ecd49a9fa99c3e524d5071314dc6b9a9375052b0d9181dd2b352868387d7eca62a40c86a549487be266a22d0dbc8af2d9434550d9b9763afb0af83839abe1e45491c1c4d6470f28a47df246d350824fcd2a0c8e3b034bcd641d0f21a0de9181be45993581c75ef25)
(k 8 5 13 0x36d5f450e6133839755640d0e14357c5c44c0db67d11f10f1b0e641d0e6945834ccc9ac6cb18d3177d881cd41266a773ea543c8a17b91949492a748ba85b622a20f638b86f4d636d93981a492a75fb1722e275fa55cf792bed2622e691b2348da0f9b08d4aa5311b6c957a49cc9d89dc5e0e7920e45d1b7ea545089aa32fd8bb6e661dc3bbec39ccc4253d7d9197bc944247d3b894a562f079194145c8e8de2823ddf636cfb3529c6c4d62e0fb358dbf49991d21eca276a223a6d7b8a2be51d266408f77c9194242dc74d2652362aa3b419ec96068f)))
(br 64
(br 124
(k 7 5 12 0x1291f735095a852632caa45c8cc0c7db2e7e23cbf2066f7bc949d9035f898c95fa9d06f0df0321242490a6a8b2469b0f25253e5e9a89ac84e2fb65871196499042ea44488717dcd49aa32232898bb960e1bc43db643c83c866a8b7e8d926c24ccefd26622e0624df61bdeecb1b2212fb36d26212514a6fb36e6617f4317e3ec6b3516534872db81a3c869039891f1975f84a8e4a65)
(k 8 5 13 0x1155047d90949cbc24d1532c84918934bdb3172463de124253d7d8fb0ab8085d7dd0c48646438d81762a4bc936cc5e0e8f21e989251271f848871b3411de509b32f3ea8c4ac43e5e41d0f38895c1e9a25645c3cae65a286f7290714697c3c8786551bde4acb0d22368f274a085328e8e6d9f48a08f34aac16d660ded93e9162a22e930db26e4b1b24243c936da2ccafd12f21f4d08b8795c22bf4ca48c97a8c87bf62a24c7e94228646195268f2424267a2472f87b2c508a122a8e4ae10fa10e7d5182a86b90c0c7dbdd9674883ba483c9517a09333dc28e1f531962670f0cb87c96cae106b659d232c65a07413ec8c16581a3d7f172b8a113aa7a8b0728b0f27e6594528a4538a4afb065acb25878fd7db842744999dfa24d3347c5e5f35))
(br 124
(k 8 5 14 0x1c4890a3448a314733479b445dfa1dcfb83a543391e1bd090791744d4ee954584bcbb2b84c3c32845a530f22a4225f0d109978f21a52b0f38bed9610d4a8559a8e5254d24a49a9354a9544a9a428dcb09229c44a44b697174a94728ea5c2490a9717a291712d08990dd52a45c949c68afba190f0af8792990bee6a5d83887a2e4590f1b68b9a99481890d060e1c61e21e5d23e28b4b839162e957e82068f6d9a43dd9640c5d36d1e20640e0e14269c1a3c8a6d047b6c95bdcde45c65a2e96109479c5f66592a4c13137d0e0651847e4a10f4ad0d17037e84a94f38a2c81894b641a52a9338bee0e87)
(k 7 5 11 0xa19cd031f64068691aac84838b6ca1a1e072512a909f61f72112b929b5eecb14340d0e4981ddf7032aca190f150657d83499606fd1f61f6399a68606f3ba1e460db8b8ca6949c951e1e490c3d9624c50903439f546e1))))
(br 89
(br 70
(br 81
(br 146
(k 8 5 12 0x384399441cd418e93b48e0628e5184cf439a5650491c6ca2c0c9ac3c3863b099e9344d4e611670bfc45a8b034267a1ad53958570be7d05f3e9fc86a12232ff659098f8b0d447ba8a84cf6066b1b61f59647ccb7f9093fc8f8b0d04d723819cc6f6b084b8410f1b29d954248c3ebdca8a7a8ec3d9648c84cf63e6307fd062a1ace19e853cf48a915a7a7b4138636fd036c6e7a22c22dee539588dcf63e46c1cc459fcbb0f3dd9729)
(k 8 5 12 0x6d90a7922a43c8cc0d2b2f9354adca43c9123a4297e366b0652f88a9157fcdc4350181c8d0f3f91520643bdde623f157e92923a94caca0a52e50fd94a3a3dd1fa0c54a08f7b59fa4ac8a98ea243cf794cd6367d0ba1e4ae40cef1031f0792e8ce96232ff0ae15dfecb14242bcc9d89abf50179c6e6e3fc8197c328f2572d894c6c2365f3c837331f24edfe3dc2f8fecb9ad761e8b103a6951246ff2560e6db9e8c60d7533cc750a3fc809599e8f31d285d309))
(br 101
(k 8 5 12 0x809f44548ad2cfa3a4ee50486a3f6337abc8a847dfb154a90d74a2c9b93d8c83fcde3a1f4348e90628512682494fa7f07f37a2e36ff0aa465163f47ea3685a09413e51d0a79f93f3fc8e4a1ca4f632f93c87d1bc0f937c7dfa8ecf52b0323a8d89527e7494e461e4492463f4e93796c4a8729e5f227b3b536528bae837b6c4aca43b8fe9d87f4ed2a1fdb6f911b4fdb646c398ef3f74c766646422cd3491173513f34c74e927ab39199f86f49e6adb92c3c878f94a4e62527334915988738e90f0a8c35159b87fc961e494d67f0ae22b29475251f925359ccfa1fc8a9fe9995c3b8cc25735a68a1885a6a4e6627b434ac4cd272927b1d92c3d16f7)
(br 66
(k 8 5 14 0x434a1c5c0afa1b6e2efd04f4fe87819ee594959fa80b6e2e1cd57244379fc98bf41ccd645a1cb28c64c64a7eba42082dd5cde17c329bce6db3ddff1b2463f5156d82ac35d222deef3087929b6435e6f909da7f0f24a55bdc7f92587b6c24e7b2bab822e66ff43e860ab1beaeff247030c691c3c3fc808e66243c28bfe7a48c37bfe82e924629e1f4b21e45bdc5790e2132343cfe0c6a09fcab882732294e5053d0e6ff27b011259ec3cdedb8d94114e36cde1bd174f14e458931fe8b9f995e71d)
(k 7 5 11 0x1fc8a9b65b26a296fd9494b2633511f7fc762a8b0fe1dd1622aaf6d8819039388e94ed27f11545a45ef250fe57879abc50a631b3783f636ff22af34588dc3c998a18d88dc3d5e6f1011ef158d87f79a2e3a434aba632520224f017988b48def3522a22dde283017984262b2b28e50c6c929b450ccdee24adb2a71b1174387c74a6e9))))
(br 64
(k 8 5 15 0x6590179d14194fa28aa387a132512565b8422e027b8116cb9fc642759650c6dfe11649542a387cd422ca3a2909928cb7088b27f0d24f012663a4918df3d2fe36ff19645bde6a284fd1d29d212284cb70c943a49ab2d3a451b2146a7488a3252d9147031c29486f2fb2d1665b295c8a85fbfe4a0ff13b0f6d847116657bc95961b725709a47ea4a1fb153e8ff1b6fd0f745b2c959152ba8cca24abf05fc7c2ac0de6659f4458718a9948a88bd3dfa3f67a45dd2459ad044f612364ff9588fb66064c44c4f247d0f4f46412c8b24445a8cca11faacc50b3d08587b6dfa0a33f66214e7e8a784a167a28e6a12e428c9351ac4f5faa392c0c1f48b86a3243543232652127d92bdc4a66a4a47f2445364294a2c51894a8e67353284c6573329b0942c3d964949d09d49656496322635517f2514628cbfa893b358fc0c7bc35e6f9)
(k 8 5 12 0x6ca2c4a86f45aac1f52a1093f9210de9545c3c928ff425259594d0cb25032c3d170d42666f749b2c949b2538d945895216822067f3664a2549f8f76ca146c8f7a5c9526f304a87d43d060642484c743ec0d464fc4ac6d0365b844ac8a40cba18d0a3fc33c3c2764247c87a3e859e91927a43e62366868ba588f91f3ed2c4669e1f64b3b43c0dfa244774ac0959ba2c0caa8ccca8cad0b097b884db452e121f0d21e529216127f12b6c86917432a169a11f4accdfa4cc3cd76868b87a4d9608b7bc34a0a327b8909be3f030f78688505f92ca5a2e9f3b2571f81a1de6f9)))
(br 95
(k 8 5 13 0x404ff23c1eea1a3e523652939a04458774a91e12a6f0de8b1ee531ee7f9cd0ae107b974ff4288b3644ecae97b84849090577296ce209a8b9287d6cca502a32369991d45c808e71b1658da2efd34a3e0ff9ea031b10f22e87c95fa22c4551653045cb5fe47c37d951523e4a21e6e738db850adb119287656d8ff2024a87347b6e3613a2ecd4224ba3650f070d9a185d0ba1466a654fbf44f89d05bb2a1e7e5052524e9f7eb6c84916368479163ec94baa37c82825326d0c4667edb2aa24265a28653649d92890d0d1f071278485151f3eb664aa3125a089f8b8484d941df3434786cc941f64aff51cd503031fe2063ed0481c941f6069f6d90324a494d27d01c63f411438fc9606877c81a5ef3b09d81b6c47c4ec95f24d9bc928f924b036d899caca0a1b1b13e496a2495f303519f502f3)
(br 70
(k 8 5 13 0x2821bc26af794c6e0e4644dcff1509ec963b0fa198c83a4a4a486c744565243df36b7d91b2375321f4337844bdc225ee4abec46ec64494455e53079a91924a3ed2f8a8458a3358dd8db6730ee2d87f1cca743439bde6a13583d2c7496c1cc8396e2a7d10728a2d94cee4a5153ec949a93f97becba1a42dc7c25d2fb0a571514f196d88b1156dc7c2d8929174d7bcacdef30f78689ec7d197c88cbdc7bbe48fa3629e32db9a831b6ca28737d9747d94e85098d05b74d8e89e9749ea443e93527b4553b6e4b03053cf4f21bc8d94127f252830143e9a4953a7f6d8db5589511d819298383fb6e827d0a087d879fdb72529cc624a7d9dc9487d9762a790fa1f61e27f157db6cb723)
(k 7 5 9 0x42a82db2430d3ec388a19e88590c0c869299288936d0a3ec3ee427923edb12547db67d81be4047cd68b9a9949091f6da1606e121209542c85f6424254ee2972f4850b2306da14779188941c50e432f39bedc20436af2f7d9cdf2ab)))))
(br 80
(br 93
(br 136
(br 58
(k 8 5 13 0x51865a45f28b87ca6e132b22e97c8c3a52f7289b1fc7c93c55cac484e255c5e863a472cbcf99accc0f3174a9171464aa6b337cc3c2247997865acb43071484184c6912ecd5f223a489967f1357c9c52afb26628e464dc84c949b9edc24ce6a2444489370a867b8bb6c254f2257093d8630a395a43591f634851b2df31d1b612b83d56b271a187d8f68909728e4a27a957d9211846d9bd22f99a89ecadc3031f641a0610995a4c969eb43243033d87f46dd24ac671127d1f28192f061094fb378dc2546ef)
(br 74
(k 7 5 11 0x4f49593d7dc747b15608bd94daf59492112183ba62a23af93a43ea3aab0fa4a62e7b1268a81e9ee52719a88b3ec7da4c8a9edde5d20e126b21265594847a0c478fb1f71590a4c8a9edde691de3f8553e9357d89aa0e7d1deb2bee2a81)
(k 8 5 12 0x1f6892ac74928e5659a41563ae108b3c89abe5f6495461165d748ec1c49b24a7d92f8b954ba3bcdb1df153a4d28f092bbc6d9213d5de5d47877c9546ab1c23bc839e477ba62a3a559728db0e53c95eca38447c5c9abee5e13572a25f28122a7a81c27987c54879b6f5ae828eaf2b0a32ae570708ed0d170f12253c2466b3d7cc0e4a40c3bd268dcbc9a903a7894bd686db8b9ec454e574887ba470a8e3a1c428dde5d9782ea8c519cb2f558e50f56dbbc5d07aca5b61163690f3d494cd492db22b84f63bcdb1de39546212e1395b67b10f8b93f778ef8a8ef72872a8ce99acbd027d)))
(br 124
(k 8 5 12 0x48c5c046cee3b357b84767b4313d8ecd5b70313a2761e4d49ea571d47e4a1cb2f12d958977ba072584a8c495f609fc966a49484a6675518308eb333ed2b1d26a2052b2123a7093d28d1a07190a2c4867b259ac7e062667ba343ec4265681988fb1f66d8e9d424d16485f695038a2e662425d255f73587b2c72840cae4a103258184be8b290ac9d496408408ba754d89512a9116f4a52b4538c86860714ea440ee9348c944090f103212e871103214abec4ccac9ee719588fa4243e8b433d89324a8d48a2e6b07)
(br 112
(k 6 5 9 0x8bbecf736c6d8db9193981c6c81b2c879251031b23ab326a92c3c4e4b48f59cd3e3b033e86709591481249f425f2b0a8cbd031b77c54495b6257154951d779d612a3)
(br 142
(k 7 5 11 0x848f765b949292545cf6494cb23d36207253a5de6d1173d92943c8f2a8e977a5484909348d99286cc0c26b1b87ccd2515977c2546394425462247f3692b03658aca3656667091b70f749d484834a13037b9511a5096d8425b6530f7038d8495661f7391f68981bdc9ea520bb0305d81cccfb34a55960c70308abbd2a67044ce5ca87ccc72a5325103acc25468d)
(k 8 5 14 0x2071b0fb4ab2c929ca4ac1c21eb392844c6cfaa303d9592cc1d2b172361f546db1f6449211bca36c9077487dcbc9509097513078ba048b897954958d86dc3c25e5609795bbe5e8086d9c61e7d24a6d83f915df09519093ec4d5664ac3d9628aef14395a2ca19de7d404495670f748a2bec38834c55172122a28a714a83da566b1783907212ef12587a2a454ae46ddef704ce570f65871126fb236a1ccc1c66624d152367ba1c5e0e951071fcd93e90943d661022568aa046f0977a8d1b29)))))
(br 89
(br 81
(k 8 5 12 0xef08dbbcce7d0f594c94428f33c9254265621488a6cbaf9109939253fe564744f52b118191522a4aa2c7fc244d4ff489094dc9636e10f636c8ecac475eb6f708e526e4da57257c8ef031c9686f942a1c0ff298786d1f61214f010db09212137238a92326a16db7332471b7fd94ae19c708fe4111588888c0c81bd5de445c2a70798e4d9339f41f64a27b25948673d4339f495a1623093d89d22253a54888a7a1a14708632991124f09959114dc95f28120214d43929c223f01246e11c28e9254760623a6387a02599c83de47150e236c75d22932505f92c8c9bc761227b030e58fa4b0908ea6b0f424c2637c92b2566d23f010918595be57257bc544ee464cc0812e924fb2595c3c1ef2b92c247f9254d67a9587d43c384926d297152ec6e528d)
(k 8 5 15 0xaf4244244ae2a8d949f21099591b4951aaf3663a22af7092a34ff1b7f825673231b28126a84b840ff474d64225a9092d9588d9ed1c4967b358fbe44f4de2547f069a7c855e215b31d818932bc939259aa0422e7a2563f903339abe41a64a4a47cccc1766a275b7259592914e1a64aaf9ea361ecb08dbfe520fe54d17356c881a033922a1fc4ac055f29469034944aa528d3663a29c4ac1bd0ad9a7c74468870f8712352a234909c66b1f11f43893c75ef257cbcc125b2c6dfe1eca9c9e1e0413dc3db240480a2e6a1ff1b11780abc2aa2e8786909dcacef0f8a91522b5712b0f57ca51a24c952bc4ac7faac9a394809547b8558b9fc4953d6dc3d5e8d8eba43bc3d984950cb748fa29eef4aa2cd247c3ec944967b0345c45d0f4d89b429ed5f11))
(k 8 5 14 0x103225b71f10f6dc8c0e53e13ed991c549c9d3250fe28e1e838fb12b074fca440d5972881c9d2a3cce51450ab3529db701091b6e4b0f08943db6fb0a312b3d9c93527ee544c0d1a3ec51e06495eee505521e854484967ee584b6c953ac7425ea7879093ed3e1fc0eb09acc3db64b48d0ea51cd4b8a6a1d5464ac7606e11b64f94310344b6dca106fb0fe1fdf69f4a9231e48492f40ed6e5055a44d23ec51cacf2950634bc8f903279ecab489462541a5362248a4a9f61e0a6fb24a28e1f2b3fb6ceb110a38e898a52a3878f32570f21211ae587db53621228e4b072b24a48e9d5470f09fcf495d1e3a272918fc0dc22429fbcc92a420fb257b921a5c1c255f64a47551c3c43ec2ac82a9c4ae0fa7d9751212548a3492ab247ca5c3cae759ec0e6af9)))
(k 7 5 10 0x4fa3412b294084aca556038c7d1622c499273f53e712064af981afc5193d4a9e64ac3dbf45fc961e4950d24a1c49543e46cb21e3d62e51bf450422a8c1c4de9581bce6a4944963f0322e12b3908127aa33dcd63efd0d2408f21fa9549429d3f358fbcdf2b3))))
(br 112
(br 96
(br 73
(br 74
(br 148
(k 8 5 13 0x13f23e2fc27e56a744c4448d4e2874723ed323e1ee86db1b636d1214e6da26867584bdc4583ab6d3f998b32346da8e6e2cc63a9c5966f33888cb47c444ea32c46d0e8b2b84bfc0f6c7959a614e8b1fad31597eabde62a42834384a22af6dc5c22465a34de27f1f4588b45c8ba7d5e45491d042fc7daba2291ccc48d9613ecb95c25470722e454bf9988d8488f1968b5488b4743e9334582da7e13552ae4f9373f93b1513b4757e4f854d75fec751c4c1fcba1fe3a4fd964acfd111958d38b96d4e47511222db5194341c4e62f4b1faa2cfd5efb145ab90716df612399b2c8ebecde458a9a5709256fb5788ea62db48c516566dc248ea76449110e28d95bed4648c8bbed4f0f)
(br 132
(k 7 5 10 0x2a7451b71508932cb3aac7c8a90f2bc44d16b38fc441b73f09d9c9151a707a3a2c6d94e758f8a991b0720623516b320615e86a799c5c44e2a5161e3ac8c4e63e4f4116b39e8db14f3d9fc7e061a72b14659d1c819b73915e9b96114755959d5ee11195cdc29caf3a9379cbddf626ef70a96dc7e1f1d)
(k 8 5 12 0x13513e4fe473d3dc8b87fcce2225717579112233d53c7c14f1f9a8a32fe3a3080b4818bd4f1102f8191340e661eb037dc767b3922e2bc9ea9e3e2468fa9e2244c89c7c2ce66db11a4ce3f2b0af11a8b8fa63178a848e7a45cdb2363f11117598f54f4b3538599368d30c7672791f622e2a1faf31fb031033ce3e8b1031119fb6e3f173ed5e079a39643d8f2550878f45183d8e984338733d9548e8111f2d9472f91f1e431d1c8240cfb45488d24b27553a2413b171124ec366620e2a4f51522b170c73b883c567b411315063e1462d03bbcd078fd062a8b1374f4b221b534f4f21fe79c54a2a72b90d10f07620dacba20f4123caa1668b84ba097495a7a5145c551a276f723f031ee47e0636d1587ccc8ac5c32d1243e2a8b0b23c87a947154f4a2a721e9e90f7bbee3aa9)))
(br 58
(k 8 5 12 0x3dd194241a50f1703ba3cd284b6c43e6ab92264ee0e41c9dc4d7e22a919ec2252e8d7f82251acb8790923284bdc476670f08d4ea3e063dc7d9ef2b2068f1ee3ee6e4951546bfc448891729d3d93146c3db6a317e28c4f63e89819092131f6390f11b1711216e2a8b232428c443c87c5cfb9b847e920b73d84e0d3544965b6af11110f1f7f8ff1fb1fa38878b887a1d17409091461472387b2c878798f91f2234735891bdd3d3d88891fa0bfc3c91d35d1e570363a9c3edee3ed1a1eefb22a6d8f736d8e5944813a8b6dcd4595c83ed3dc1902792067f895cdde6f7539112232b40c408b3090891e93517e579726b288b28b0da425377f899c248c8892da6eff6d9251729d112c78982dbde0649495ca49d7d94d469f)
(br 66
(k 8 5 13 0x27c96972db10d7d9fe0ffbf96533c0ccb87a9c65845a1ea732c41d0f5491741da622c53c3e0679a584fbcd7e141554baa92fe2613742512a924a2262e43c8c94144c34e2af6dc7c4f8b687887902a718e22de6a94384fbcd7e21232d16a98988788bd1d3b11a8fd061a1118bc3e6eaf25624b0f5caa5b71512542444a7c92b1c5c8db8488eb6df6595791d0fb998fb95a7c1031d81b1d4e424848f353c54818b999899c0d0f5392b4de124adf71d12b18ea7698f57d93b21e8acac9b6dc9552f7)
(br 122
(k 6 5 10 0x11d3edeea30f74765647d0723a8725687883a069b99bdcde474a324a8ebddf6a90977b87b0ffa98f703519f445507549171177ea1ebb43846666b31f6a97b84fccd469d)
(br 42
(k 8 5 14 0x47d3e43cb0c5c36e1f0926efb8e929065caea21ef099ec764a4f4830777ba5213f079e9be6aa907907b40bdd4e7d0f7a891394a7a041419361218f07256f7256db3790f27a8f27ab92264b8db87b2ca61ee69a0c7da7ab94f8a91f6f711947b6d5e0c2464fb130813e9b6ff0fa1f612464a0cadfef7598b308faa55e53079cac91b4e0e20ea97dcf42e53e42566f72322bd12256a987884a329f2bdee1bc5308986abc8793d22612a98fb6e8a1e4869046d88c912db86abc8685794d129f0be36eae256f736c4adee4adb641378db0afa59b61771336eae5b22644d7733123928db8bc3ca6a98aa3445c425b6b326687902a9be8b31666b10f5cb6c8b93d849051a1c43894c3897c7d2068388cacdee22a32e1f2b0f35ca2b1f6dccc272772cf416dc5e6a9d)
(k 6 5 10 0x23aa32568e941869515046d9646d9a66ab92324c457d05721848bc26e20827f0db478ee47cfe0827f84879d1c4791f3fb6e2e5325616d123dc35912db209bd528d))))))
(br 79
(br 83
(k 8 5 11 0x11f7fbdc63b2c47e5625f2b21612d31111d4f232d2a274cb1a7119e8889e4435a72f998817bbec266953f845a244088b44c543fd1634c8b8fa741a71f9a91275348248ea7925440a23271113c83a9e6668b27a3f53a97911434f2113350f30d4ab4d963dc7f0d322cf27bccd0af31572d8f5172657e9114243f4f219679424eb1f4a86b1cc8b8b98e87dc743ac66ca792ae45dfa2a6852ae753c8fd1faff4ac7e963fd090c77f89d9ac643ed024cde71d7b89523a1d49d8ccd422cea4ac448c87ecd4ca464445fa8b232409e4ea12b889e52b471112668b3287309d45ccc88bf4ea222fd4abce7b03)
(br 123
(k 7 5 11 0x11316b468ead312b2a62adb092a0e2a999156990709d5493b0a9b8c7db71511983ccde608554c743d63b33819bc47d1a2927fa34fe1ff1f4ea2631c4a5025268e1528997cada6224851d48cbfe062932f0752163a2be5f1925e216672520624a8354939495671f0732524eacc59929ab94e964ccdf2b6dc242347f28e56095536932f0ea57c961213f92cee26146db10a9cc0e3afb)
(br 78
(k 8 5 12 0xfd3ec9a9f681b2c0fb99b2d2f2f08b79836c5da68708d13b4bc97334284088f7fa2e2b1310a216264241b606838f824f137ea2c1fe27090fe19517338ab6c0ca879a913999031bc89a060879acf5138fa2de644df644c4588b99c344587f23e8b99c55b6b91e6818db9991f27a95c4c8a87b4abfe122562eb30b906f19998cb8a86b1c4ea267197a85c92b137d8cb44d29232aa895b2e52750ea36cff65c5612a3)
(k 8 5 13 0x2a6667fb2c51b4c4264e9590d9982e4a651ccdfedb24e9982bcde9516629d2e2e1b68d45bcc5ca5232e121731f32d171326a25f33379fe4dc8ca6aa369895aa49ba66ff6d836e5f0d06da348554ccc518db215528b13557857a6c8b838af4465717798db32c65a8c349964b4ea42a2e2649cd31526dc0c6d8d31a72f2fcdb54ccc40cf64bda717113659b640d5f091413d479d148a152ff1533d2fc79b6eca36c6dafe6a2fc653693d36c839e6b93a8db20ea942a2e3e89))))
(br 67
(br 83
(k 7 5 12 0x84b4c51a124a9de8788ac3e2e1eaf7146cb7fcac778b3059a04950fe51aa62af5152857b84549d7aaa61f2311715265c348bc45a625715215eef310f518fd48ca3a383d4759ba8c4ad46f34744d4923d4779d547237b8bb2a44a88b3fed25b43c8b8cb4b4329eeb2fd8f822dfb1f0ef3ac8e7b03)
(br 93
(k 8 5 13 0x28d0f2122132b8790949626a90da0b98a87d87c345050f5c9ee7ac0d4623e28e83351028785cc3e6b0d4e8a2a24848f58188d23f09879bc8484943e3e08ed3ea30343e6a47d2921e5b11f8aa5277929030d70f7a9f55323043d1b090758192b26b0387891a3c929259ac3cee7d5188b24a5b084a571521e5b46c7c50513035490323e77135818a3849d49a9fa8b10691889112772066922e6a2731f84c3d3adb081912f51291a914a0a3e47d359491f43e2a7d256495158fa068d548751039a9ea6d12d8186d9a4ea1dc89c7d16fd1068ac3d3b17)
(k 8 5 12 0x1e6cb4351a4d865c252ab309690abf2af236d8b92621aa344abd5662148f90b7f2828d79aa4469ea3fc6da1a7d65a8c3d5521ec65a348ea22659147fa221fdea6593c869133b9967ad041248e197412291a36c779b7473ac254621edb8fa240f32887d34c55365c90f22c46cee425b6751233b909658773d5de22d090b98d9dc9bb2db71551a740896db1c426467992555c91896534287d1b5ea126069b5487f0a61b4ef250a79f4f53fa5c454773e91a9b0c2849157aa556643d41494779656d9d41ec47c746da57093ac0c14f8acad1b20643e564be36ff081a2683233ebd546f7)))
(br 70
(br 93
(k 7 5 10 0x7bc243fc3cb32664ce8a4561f0d40c8690f40d460818ac4c4552551bbe5e7b0a908f549e65e89c5c3f6064253a22309518b3212a909592f8fc255265a281df438987ecee36b328c7e86f2133d8f884acc9190939a3d5ea9928c48b9a0aa419c95c5d3a7710620cde49491c3cfe1173343d3b1f0afd0d0f51c445990f1fa24b093facc398a68f21e8487ec6cde8954abe2adb)
(br 123
(k 7 5 11 0x2148ec0db64952ea90f61de81c8d3640de6172548a944c5481bec49d2e25447d1e4646495875a198c4b9ce5f0908f9184dc2547a1c95b6af1fe3c847c752a31cf3095c549e875a1a56121143ad0c9b92b6d5ea328a153030ffa88a9a0c54fa11fa2a2aff12b22a45633235785497e3edb84857a6c54a3e0c27123e51d5f2384b6c8da8246c978fbfe4ab3)
(k 8 5 13 0x23acba0bcc8189545de64244fce6956dabc1b637b2c6d837b6d969754815226d2b458bbcc7e94309f8118e7ed062e0a74384b6d5e36d2932c6d8db659f4ae8db9e8db57c254647c799fe49479a5c8b6db2c43c46e2e46e12956d8db054b6e2e1b62eaa5169579abc9e8cb116f38990912b8b88b99612af1fecb6d89ebcc4f622db4b8af07e1743fcba8b18aa4888f39e8ff44482794aacc36d12408f31feef1f84466621f317fb6d963cc92a1244b6d5ea33fc54518a9428cb2e4799091fe86d062654454a1297152849fdb6b328e2a9d)))
(k 7 5 10 0x27b091173b90f212838fc5417679c7e8a42842a6c44dfa23e6545aee4a11ebb2748513d2fd171f8aaa44b90921299a7b11266f74a81299d9decb154eacc21f2925e9e8ff43e530907d8790f8491d81bdd2a1f4474ff81bdc3893d84a74ea23a7d27a4dc751df4304f95a6e7d44c462aa3)))))
(br 92
(br 73
(br 66
(k 8 5 12 0x34c54a5703090a2d5711145153252fda621c22ca9a2c5e070714134c48656a7549130af3ac8516f320621a818f940e8f2157843e6e1dea99d642af88b6c20e86b4d8e3fd131a7170fd8991323e8728de70d1259d8518a3579d5e721459174ac9dbf45191346c1c6992157946f3548ff43ca324a5465628e43110a3a8288c855e4ad46f36dc54475f60db87aa4c715e36d8f192fc227197ca72a39283ea8c959155186f28cc6db24a4554e1ad46a922a0de57d04579d6422bd468b7982265745243153ec48656519564ac3abe51663890d1d532583bdc0f3908f769a2cc7538f70ff899a65fa2d563fd213ecab23e3dc8f9fea795bcc1bd56a3c1d5221ea7226c718e5d051deec75f90d2a61e77c747795548e1e4c5257fbe5461bc9593af30fe77a8db733)
(br 58
(k 8 5 12 0x29829cfd03242f72da747d97e7b88b23e9d90abc3e89f8a8c20be770fb2da7d3aa315e485465d1334862a2fc16d3aa39a8af2ec1c31db61ec8d5792108d57b6d4e1f6db1fe81b1d3e15ef3087a89559093ea31e899a073d4b441c5447e6e13ea3998a347eab0d1460a79e9ed161953f213cc4443d1e7c83ca3d8e22c8f0db47b1d4e23d3e31c164f61651edb1e6479e55e0f95fcb4288ef3b23a1fe4ed7ef77c8514f8f441dfea10f2878bf0f30f5dd4d4725)
(br 50
(k 8 5 11 0x10327a224d39ac7c6dc547911a22cfb4f9354e87924ad322f153dc1c4e89aa7c9aa764227c9d7c8fb1847d9ac81892aa6268d21e8f88d41e4a495fe4ce2ef9338898d32ecfb253ecb289d2fe6a4d68a2fc4eb4e2b173dbf407d49676b31f63da7d2e0f3211b68d57825d664f90e1f3036dcd53a11a5b24a46853c7df2fd06dcd5125d5489d19c3c9ec7f87914ce21e4ff24b1f3d96c3c90e224f91fe8d338793dbf516f3)
(k 8 5 13 0xdb276d3a0c94519e431dfb350f329e231d04fa3cd20f36d94cbb34e1a06dc5ca32554a345d84f9ee3e2ecdba8921033559745d8db2ecf7519287109f5f9116dcd62a3dc8c886b6e3e14e4bc65eef323e4ee7afd23e23dee44c23eaf7c8972bcdb33bcc44d762bcbb2994e8f1075794e7b9ec948888f54883d044ee26fd8693320e7b1419e87983a3c3c93b89bf43bcc73592b1ff3d6dc44b3154692113f3323e9ebf4256718fb6c104b63de428384fa2e6b7ec553a55))))
(br 79
(k 8 5 13 0xf3579bc79a2c839b622c8b8f26dabde64acdb3fc544853b8a86f4488322c8957899a422ac79a2e2a8915e459d60ef7266486aa4346dc0c40e421f48b6dc7e6a0db908b32d9bc7d23e8b8a890cd422ef34be6b1f22645c1f6768323e8b79c55fa2427bbec8f93581a2e0e9d2061fb034e86d8f31e7171e66d9955e89121aa881d5c8bc866a4d6723ce0e117799212568b0d6a72431781cd5fa9d8f84ec4cdb0fd4ed164b8db1e46d87ec862e9d57bce2a7b08b40d4e276f30da4f54f257b8819eedb638fb0f38a879c54b68b1212431579bdc7e92141def034ea3c459071e7113a8f312d9992b36cfe773e925092cee2a7d20e7d9073ece217e773e9d5ee1217ec0c7da6625f21107458ef33389d445c553aa3)
(br 85
(br 66
(k 8 5 13 0x474bf20e7f8d28b097a46f346e1a1470d4860f4122222e1a12141e76455487fa8db733107319213bd1b3787c9a63bcd331cbc4b61a7c88b16586c6e83134bc7c4cc7c9dea38993f36c6f12d9992b234db92d45fe28c909bc95941909212bdb7258a8779b7451f222e2b2134c3cc89ddcde778f328b073fdf2970a0c8c08b4189ce47dcbdde24a8cbfc1164b156d92508cbfe4b65083928ffb7915f2a33087d3ec2a495d3e2a1531f89bcc36cd2474ef5062b1b24211721a28a0aa62b0744bdc47c34bdde63dda6a7)
(k 8 5 12 0x4941dc14cd248cef133ed1ebb1f60a64fe7b133ed1e1c48d91516a10a91c4445f6bb9a86da8c22269479468b8aa2446c50bed760f6bb0f71f0fb3f5761ee3e454489712ea70b63baec5d88e895ef519292121c3f512a902fcef251de27edb92bdd1e7eaec3b844c7de61de773d8bb4381bde7214fd2d2433b7ba5c22a3a25f0d3bd761de50a772f0ef417ba8e2a7d0a779a328388f29c9d8fd3dd7625d4f3d92854c9454a2448c91b6d0d92a2251dfabb0ef5d9114ba9e2a8d))
(br 70
(k 8 5 11 0xfd8babc12ea969822d8ea1226b33fc5422d4222af32252e11245bcd5e1f4a959bdc45a2a0eed31f6f75788b1fe8bbf5669d0fb69869cbc81cf434e5e34d1f47888fb2067d86f0de6769c5c81bfdfa25c7d88fcccd640cfd3ed06a92cc4ce224f4f720645696fd7fa2de6a725e9292f8a86f0af86c5497a2b112262a50e22ac71eea70dea9919134562f254783393a5392544cf72f0aa86a4a21e2b177eaec8ea4a6392510f2274345e4a8f5d82be2a45415ef729cf64a8f112f35488522e42c541de2a59bcd3a31c8ba847d8f74f47bc6646af27a8a9254551e4cd0b1122e11f1d81895c7e2a4553a23a869129e8459e481a7a8a9ec6f4557bcd4edb)
(br 78
(k 6 5 9 0x852060de858f8798f37f843e06ff3da2dfaa7090cd60643cee29cfb11f9aa2b177eaec8189c9396dc0d76236db3a897a82770ea1044730a2d0a36cfd1234bc1dcdb11cc34186a162aa3)
(k 8 5 16 0xd33e8ff445461a697034bf58e59a8436d0a3091d3e916a33fc54598b3509071219287d2146145bcd2e0c27d116504a13ec5436ca8cae3a22b213e6822927c8f32b23246cee3fcc6238453cb6e4a3fd161df2321edb7d8f925618db7251b6fb0c25d3fa146d92f164c246e82554a4b1c7ca3adb92897bbcdb7d92540c3e5ff2d1de1e5fe85459d546f707ea2a1de4a495153ea3d5210310d1292903444eafb047207479aa2a1b6f74443a9118aa24b610f9a9d487c544bcea8ad049791d4bdee5451187c94ee7d51aec23ea944850a8d19928d31b6bb1ec43c63079c74f31122a8e2a3288b0f28f34c8883f9e4508a192bddb616d16a33a9031fef308b79b6c458f33fdb622aa93ec4adfe8b03acdca6456561863277b6deea30f78a93f45b4d0aa7))))))
(br 84
(br 93
(br 101
(k 6 5 9 0x475eb031332a32512ba2aa31587cbc166586830d8ac4c9b93f426462428b0df23878a0a1222dfb152121bec61bd6647c47cde479543f8de1e47ea2cee3ed1e65a3c962693)
(br 81
(k 7 5 9 0x10623cba40aac7aa4c92892cb65e0ef253d55649bec8a8848a122c947791d3b88ebbd431529ef55592525f1322a7705b44c0c1de3af5439f4096123dd2389839c250f6d92644c849ef2b212ef212938a848dee87c948193b22a7d6dc6dea8d)
(br 71
(br 146
(k 8 5 12 0x2fd3d1139ea8450dea24677378a39ddf622e4d96c45cfb418fb8ebd491913699dcfa870919ddee36d6113f0aa8db6ca73d27643636919de26435f60db3bcb72d22a8ebd4b0891c4da6773eaac3ec869fb1b27e5087bbbd0d3f4ef13558871eb4344e2e1f634d3b3e8de7721e8bbd6462471506541aa34f1097b8fd8d8aba86273d246455faf56da34918ab8ff478982ac4e7a4f50d7d84f49a691153b8fb0db1b94b9dc4e7a550f736e2af54690f11a12177cee7b130731a4878fd1a6f27e3dd13a39298bbecca93)
(k 7 5 10 0x1570da4f522ab21c10e91a0a12db0fb1a63e8d3145f67722e246822428922c0d0e3ed573510f36e3a7d90f129454fa498b87d5590343c91bec87c5d1af508b6d88dd1c3bcbdf621c26b41909418db6e0609e95649cee83158991322a899376da3481a2a23446a1f437aa1c3ed13147b0b6cca11adb7aa4e2efd))
(k 6 5 9 0x24a495271f89cec29d3381b6c36e6632a4a11a45226877dcbc95847e5e7d16641a564516140cd2f54387c820be50265499254cc43ca47aa5e57c551b17))))
(br 95
(k 7 5 11 0x42c6cf310a0fb2d08a1bed28579a1c7f83fd4679aacba3cc10d51c6cbb3b3b95e0773e8af3795c7f8db939143f507a39377f8f36da7d0a10e21cab2ebcc3e88ec9cde54d1d459073cd3e858fa2423c28d1595a16361dc489f483890d062a857983e91347890d042774789c750b1b10a454ee12a4750a7737bcd1241c8391f4962a0de8544bcd3ef7)
(br 99
(br 101
(k 8 5 11 0x7f8cedb15e6f2663fc8493fa393f7f9f6269f0de1be5e4fe264241f53d22d05fe44c51bfca0b6c3fda6579bd1a28c6f07a9f676ff10a3fcfa99a13134f8216824bd134baac2046b81863429fa9f157098fa249191d428fd9e8858f91f7f89512b0f024cf442c7e3adb092c8e1e0df43147238abfd1a10246cf4909e490a3a26e659ea3edb0429e606ff4fa9c8f9233f529379234fc253259ec7e1227c9093548e7b1f129a991f91c24929ea515093f52a8a9be0e247150ee9524a899134252a1674316636e4b3b48e2a6f0a6cf64a48e2aa77f91529a7723a36d1a474a72522a1472529b2191a9c47cca4ac261e93)
(k 8 5 12 0x35a462469b84a26d322613d89c552653857a77230af91c2449c3deedb13e4a49da128b97469c952634c8a88d928de0bb0d1ff151418a9bd12ab24a4551a9342c1c899136d88982367e57d0e2edb47d1236d1325a89a5636e5215edb8ac5c1eb176d93b125a18f59db6c43db6af8a9bd26095235263fe7b0302fcd6064ac9288d57d0c4aca62edb53bf41fe8727da619db64ecfdb6895a861243c55c1c1dd2b090f59281dcfaff24a42cbd5640d3e6b7b88554c9292b09498f51fe8199c850496125795842c548abfd036da347fa1e09af51b68592a4d4ea3))
(k 7 5 11 0x2068aa240c70f27b033ca9c4487da24257157ea9d2a22a4ec1c1e54f0d031a9e2b2397bcc7a91d24b0f8f9312772b24b0f8ab6c8490710b098f88dbed3aab0db79883bcc838797e883d1d0b1f44881c253a9f1fe4e8db113a0a1af31478d92322e7eff2744767a4346da1b15798fd455fea746913282ff29b095584551f45cfc51cde1419e9bd2e4952123e1de773f2524fd478a97517133fd26b3))))
(br 93
(br 109
(k 8 5 11 0x11713a45ccc4be4a4d48b87be440a5e2cb250754ea4e1f29046a5725979752349291d8d9d4849098dc45de1ea7f8189a8454492b849d408b2b3e8f742493aac961ea31fa89902207115383b891899d61207553a46f72131b1233b9270f1264fd472995715dab9de7b139292547492a4c7a9fa14efd92a344487f43ca1bf4ea3d51d49ca62e8f1433e428c38a5d2b949f427a491ba348b9f222d0915f87a12a33e8248dd1a4592888c5c2c9128d7a888c5c3686d3bc942ca34ea7b)
(k 8 5 14 0x87bdc53be50318e2ce26cb1ee236f581819e27257c889c944451392814645aec2424a262aef979ec449299284c6770f8a8fd2572589c5c7c8638a6cf48f94c389d5f3136588ec0c848c70da638757c8c79e9de4b13478ef0f989a0607942623033f83f8ee7d779d546226cb222f50f918e3f62acb898f551ccc7b92b2573913f658534791f11f3f2666f3abe627259d91307737b1c7d8c789c447d8b1c9626cb081bed1e87a8e463ec1ee5a7e88f4ae4b138ba4c4ae1245492bf62628c3f51e4892b0a32dcf4db137c91323624a6d226268f256478454e83bc95f64951522a893d48aa22496268d9254565e773ea8ddeab))
(k 8 5 12 0x51be41bd4e950aa2462211d81a9d258fb6c212db4eaac8481bcf2f38aa7c9189525de634c4f95946cfdfe47c4b92b270694aa57151113c82aa2295798951a68791c0c46bfd4e44d26227292569188dcf5ff090ab8dcd44991b154eacc4a9038b88f28c40d971f21e8490f92bddb64248ba15153dd3e091a35fecb0c60d251bfd96a708bc7e064562609584cac3c9159284acae133d1fe4262a3fc9fc56571365a4d66091c24d3070694a8f951865a0ef9928cb11a91a5465c5612ff11d3ba46ef0a614594c252a44dfa15c839f5971f1117a82297c114db091f62a1073e88b1f0fa519097f891c26271565877a8c6dc7c83bdc5a62a888f7a3ccd0a8904aca1cbce695659151ff1142a9d56c7)))))
(br 109
(br 92
(br 70
(br 138
(br 136
(k 7 5 11 0x9bccc4dcd7172eca4943798f3282a4a16469107da3d8e18e931fc3f9dd829f27a5daac1f644aac799df3e0917dcd416e560fe890fe24c3f9cceb2b7d849c5e1f49778ab48c48d4ef38d89fc3c87c8d2f1e6772ac0fe534f85391a46baaf)
(k 8 5 13 0x9d2bc4ebfc29cfb5487d966714e849d845853a71458ab88b5381273fb0a44e2fb57bcc57a665653395ba422e6645d6625f0f5d8a4c5c63bfc8bc3d2611f99a7c9995f0f3ab044255e2ad3b544af42855aa445d2657c3dd23fc1f7319d943236af257318baa58247ce92a2851334fb042dabde71d113af93b286ff9e857aac7fd7cee2ec4e9dc7b8a98b88955abc4246f45cfe1bc7f4e8929fd5e558f72cc3fec3172ad4e858d81a49ec7d6624717579fca2a3e20d1f7baec7b839c5d5e8927645e6645d669d25e47d0e2742bd52899da7c9eb1a22489abcc650d3d9d96518e1555e891de2e9360844aa42a47d7bacc7589d2a4917b93d09ec7d3a6904e9227129a4d169f13a3d92647ca4cf50aa70a71265ba292714f234895d0896089d2c96c38a45ee0eb8b9048986abde741))
(br 93
(k 8 5 13 0x21a911dea10daa7151298754f5221fcf953824d7436a2d43350aa13757c0d4e18d43250da0de9d22eaf09d286670f1370da8753a2f039a8509b40439d67b19ae8ab13745cf922a9cda45ca71175094e7522eab2acd6221d6451ee81a9c36a84819338786d7ca742bd0353c641fc229b54244c818a7cf53387cd53a770ee40d5240d4e8709348dee1b55125e1546daf9dd192133d89aac49c5e4a8f0da286220af47d5341a28452e2a12a486821c72a91d69d81d0423caa52414c83510aa36d75431192844c5c438eb2773311f95a4e2e9d14209d33c5c45952871165093e3e1f429a67174782984533a4d5f0309d3d89d92931111ba87743c96a21ec54a37259e8394ac45aa445e1a9d99c3e6ac1)
(br 123
(k 8 5 11 0x3cc2129f36b0486a8231c549f7473cc4590d538959fd531b8e879951116778dc347d9662bcfba38a779857a2c57a9e371db2a145084fc368258c4ac95d0453a155f0d79d143b8a78c9712064351949a7d8243547464b8d455e0da10e958e50b5105359829ca68547a8e207518dcf55229c4e95f030abc0e7aa185794f031d6328f7c88dbfc1fd47a7a1407f54a148212ba289379c343f8e695aa44b510858d847a7c79a9c214af53c6e073d103a18ff23c873fa768325)
(br 83
(k 8 5 13 0x81aa49d01d6873513a4464a1fc446868b9ad3ca6e90fb4666a1e7034664a1f73524c92c658e4953a8f14d48a3a31e4a4451d195195162e558ab12703222eb1fe8b79a142bc8c8f954cdc95a75e63a4515122227959bcc2da22c71251e5e69d3d8f351410e4ebcc2a8b64ea0e4aa2887116f332d3c79a1aa2cacb28ef3ce3aa2c650b1f0858e91d8d9d623ae923a79a2c286758eb1c0873fc968223c8554c6dfe4d421c9d299ac3fe4a8e87fc968211642445aa6828742c6c03fa763687928af10e57c6e6ae908f504f94e848df34757bce062467526a670ce2b87536a1410a3dbfc9bc0cd62be7b26e4dee30331b1c3a91f48de650d2b48dde4dc45a14918de918dabe233d)
(k 8 5 13 0xea9ac0c4ae6ac124a40c6b9abcc8689dc5e6a1265192acc3cd821d46f0f23ebcd3e0faaf558929398b879154eaaf24a21e8b779568523a848af1dc44455c250b3db2857c4457a1443e3aa992875206a9063338f69b9566ae924a51d3d9a93f4943e946760858cd941394248b4557a262e0af22c44399034f94343d5f353ab041230d0c186d041d53e1f5231175871152ab458444eb650e240c86ace8215440e32918bcd475c9422682aba074557bcd2613b1e6b33bc34458eb57e1a2cdfe40e7b2510324e81cf64af921a46dd61451608dc34deaf3d8869bcce0f31bc3443c79c34deb360cd53b1f)))))
(br 124
(br 121
(k 7 5 9 0x10313e8b0914289f9d53eaf0c6a30854583ed448b518389d42a90b411532557a4c4995e0673aa4c1bceaaf3184f92510e858fc0d52a7053429370c71f51847a14a32bd261f4aa88c9f64a7124aa94f9335144893351a161af726a1ef250f792aa51e22c932149fc963e28693c962606b4fcce1a9d)
(br 136
(k 7 5 11 0x2bc89a7c266ff31a8c5785b287094882adde8cabd0a1d4929f44593d50e120ea8b32a4415751849198783f93d87c25de8551a4c638246324f9d49ba1e062bdde12751bbe3e0fe75214a399a9c929254388b06d89aac77a9c84a8c3bd1e1fcef15526a10c61167b3f8a3146ab7788b28e3e21f3599a44eabb)
(k 8 5 11 0x40c2a47f9988ca155d81cf45487581aec84841c0e7a10f09a1835c74ff8cbdc81a8644c28c0c428859ea4c206695d86d7ba1d522fcfe9d065212757b899cd53a424424779850a424eaf71093aaed560eb3d2741f5ca18d3b328ef424fb3a9c49d887aec77ccea6212e52673b8f9741ef0943c2ae131f549338c87523c538ab84bddde85498a11263dc8ca4e8e8505d3e84388af72323dc8ca3d0f4742984af95f0858ccb5fe087549b6bb3d0579c49327a8f28a747f93d47e061fe3feba7f12f7bcae8609d3b9fc6393881bdca1841d0e8e858c9d64aa3)))
(br 136
(br 58
(k 8 5 14 0x38bccaeab071848770ae8b55a8c6083dabca33e8ef848711dea30b679a267b45a7c1fe125583da2d091093fb049ab1d3e4d44d5e72115392c3c42842bbc8b09578af3043f94377a2c7790a10aef22c2546930f323e58e9317122fb9a89aa7a9bd6c758e72b11f63779211fc609f42a85b7784745a2686544279ec849c4429fc2bcb63887b3f9430b7093edde935192f25e246ef47abc9a909978eb2ba8c2466a15f1d1472f77a4d5611695ccc9fbec79c9c47d463ed26ef07d918fbaf9fd3f1507f3e884bbc1ed23350d23d9fc778b1cbc8c97e7b2a81e4f6ef0eb2acd48b44922af08fa1f5d9290f1fe12a34984795495a249a91b26b3397a4445a564bc24e5e5977c2556bb0aa48d3e2063d9fc48a4d8e3bc77a3c3fa1d7624447dd7192562163eef5781e449919fc868f218d2f0b71f77a4d46a7)
(k 7 5 11 0x38a2e7f3513e304fa4648bbbc90aad0a9313f448859e8652158ea715629cfabb021f1777a1410b17449f445ddea74983be42850ef42a4cbb5588b3046d0f23f9f53f1503695e855589a9567d5189fcd53e0f3579549a994519338c83eabc43e12a377a15264f422556156553ecd5765d))
(br 58
(k 8 5 13 0x11ebb14ea10849eec126ae93f87f21ee90e5a190f9ab057631d4e0fe690fb7287d9fe8622e324548940e6ac11f64d642f357a4c23ce931845bbc308922271b77a3d760e23de428f11b38bcd5eab1d24d58e126459c55e4d493bdc4d48b38a25829f24ab4a067d87fcbc7fc963224a4fbde4e40c4788f44bfe8650e62177430af21a8928aae363dc7f9f7594c4b8c6c7f8ff9b88f7d8ff988ff103579357fd1f0e212999e719143358fa4cc62147ba84a69424588b3da4c1faaa9f3f8890c242a9a930fb7b88f1774f84aac999274ce1a4ce1e27b1f43d2728f3384ba47b9422ed0955c6ddea3)
(k 7 5 11 0x5daac7988cc94ab13d92a9d1547aa423d563053e8911604fc551671499126517624dca305123dce92564d526c1038c855e29d52f38a9f431dee0f38aa2d4e1de4ce328f0ef57a24a7558578ff471e7190539e83194d82277157987bcf48aa5622e7ac1a3aa487bbd2685)))))
(br 96
(br 70
(br 154
(br 93
(k 8 5 14 0x43e361d4b318c9588acacfa935786f2cc22e763aa72714e837ac295ce44e840d0f29c949eac9d414c9e2673d9598d426923e47d157b86f10646c63509013e94c496366581831cccb890f250839889d8da2e1ea92360c695924935791d28f250ea2074709e872d9f5461ef15145531911f8885492440ede40d5263a087799c14d266f1263bd421cc3f9f54663206519d666890751672b0a62923bc070695a8414c29c0cca11b3bc3d660a64593c87cad429d34a3228465103a3d3c4ecca47e9e286569d21ea490f95c5428783072cc9969e8cc055240c731472828ece48a931fa8f881903b0cdc516c749ada841c903a081f6b7719daa48094120269c0a751317)
(br 84
(k 7 5 11 0x11f8188787a7451883bd86587bdc21dee46c63c0c21e071f0f33291d44c568212e932cc2262a8dbf4359268a8935998c3592f4b82aa853ef3999bc8aa0232d0f26715087a7c04fe4dd1f1968fc55127d08724e2a08a904ba32dc443e9e45692698083ce3e834ea2c12a932242548949c3e2a11234a4ca69fe02224578fe43c87a2527156390f47c8cc044660221f2b8aa4c43d013fa756717)
(k 8 5 13 0x41a3e22c2d9f423c7d81996f73a8fe23a8f28f251cc6447c4752f3323e659fe024544a9015088c97c63d1cfb1f49ba4a4a221429bb792b1fcfd799119d88c8c73323e11481dc6df413ea2439887a327d1038ba252646c49913410b19f5263f6b2045dc6c6fd2de9f9fdd23f424c7547d2513178a90d11319115b58c6224fb4111d9e88689387d8d3934c95ee1fc8fd247ea244fe3ee90f644c64574eb8c8771e7190e97991938d3e3e4661e8b0e63ba3243c5247734bf5122734348c565d34d3f93f0697ea1e9b4644aa25271780abc5651f2b27da089d4e47f89e98e1e9c8398cbde4a1d64ba4cb5a748793d7b8349f6021853a510d243d26184434d3497b87fba447686698098e660f350c048c8525d2879fc4a8aaaf8087f1333fba62a9306e3acee3fa762eb3)))
(br 136
(k 8 5 12 0x27c8bb944251739a547287d3ca8c4a9174483e8eb44d7eba1123ea054645c9dc3c4292aeb27aaf59a4c4a8794f43cbccee4f4999e427cee4ac7727cd34910e8bc256615f4ae9218d5f09518790a325687090fa3fcaf1e68b9fcafc3d664ac3bc7c2a859ccd2b3edb4f2136ff16717117599a613494989327aa4bcc23e464ec95bf5e677212a08409f443c2692474fb2823ed1f1e76da49f44fc26f6a344c54a19ca43e2a256794a8e522a4791744954929ca43c47c967a4ad0f8aa5c4bc3bd3c8bcacf22131744a555e10f1f24a9985316e6f033bc105127294115fb1c262a5d518779dc952662266ee512b84c9542bb)
(br 160
(br 138
(k 8 5 13 0x45e6245dcaaf1174ec45e87337facc638fe26c4d9f5260f73eabd761ff331fc4edfee50fe3512e4d9f5674922e176214fe8707fa1c5d664c443cf429a4d462be6314349832d0cff1757c245793a49479b2c492ecfa2cc5da0c8b9e71f0f33fabc12591892bf567173cc459fabb57824e7f89bcd9761328a4a3aaf98c8e8f7a4cec4aa1e7aa91e625c398dec74988f9bc3dd3737c749b8f34b9f5963dc478de930de9d5d8fd44c7e9431fa5324e7717286a29452a31b3f9faf357891a6efb0e71d10f0910d7987fab6f3276bb8f9f54689)
(k 8 5 10 0x109212a88f34267a3b90d22e3fd6651c953a212af10957cfc8488bc4d095790951d15131f14628d0e1461bd52ff8d8a90d2711f6890e20de9544bfe3a09a3cd666911f1e6afa2a261a2bf3d27b6503bd94be17ce28515e4391f2bd134584bdc9ca12a8961548a908784a55121ca2a64b0343443a8b0991892c4c1de57d15130d2be47cafabe8b09979091ca959120cb090e62591b1fc8a894aabc49446ca650e3f4fb28a2dbd1d44aa47e90354a762ebb))
(br 93
(k 7 5 12 0x28a2569e2e3259c9e423e87a8e668912a3942be9e792a29e84ece25322e89728894ace60624a44a0457a3e818890b3a5cae2e9584d0c45c818a5d1e2ee557899cec8f87d87a4c2064a276999f5cb0351c647284a85587a8443e3646c8dcdca6af40c0ab0f5090f24a7d57a074d318ab9bc45a54478e5454df334967649492c248486b92c0c419153e9a50e21343101a193d2b256b0c562ea9)
(br 138
(k 7 5 9 0x1e456687171435c451687174ac249d82be87598b88708fa54ff1784acc4991f12787ba6661345c52aaf24e12a30cb21e7a425ee3cd1721c848af7d8af8bcac43cf4fe20c7da773d276a18f759cad2622eb8d843eee33d15e43cf32dd4512a9)
(k 8 5 11 0x4248b93b45e8eaf0ea3ca8ca89532ce1e4248182dc268ea33a89ba8de62244a84ad1d4544abc8c89dc66cab38ba4c848a8c340db3f4387f8bacc8b93d3f8b335aa50a0f3590acd0e126d6152a4cc99a241fe9784d0c99947192d242557b8aa68b010931f44a937393c83ea73330c6fb448a6c9e1223ce512b6589781c96321cb1956449cea14672fb1279ca332512a24c754bc255e544a6ccc49e724ccff8cc944969a2851943c25664f4998879e94c21e131913d84dd44eea213e6f99898cedf6e52a25450995a548c88c93c95cf49ea56286e3513187d27aa10d26b43c9552f7))))))
(br 64
(br 142
(k 8 5 11 0x74a125453e42487ba5363ac8ba1315499092ca4f612594f330c65ee4a46f1263fc389d3093fd0c8b8cb7bc9c84a227b8eb10f0ecc27f49a6d2ab304b0e6fb08e21d367d729334248712e633a894bec7f9123fd0c515ee224389de2b270ee1c4897ba6d2aa3232598a35d9514a4a8cad262a29e8e293119498cb24c3ee6e5344d14aa10ea305b51c54818e544bdc8790f10ea38f82d22606bb3e90913e3ed367113d59909136718aa4c479361f69b8a849a068f21e849e69b8cbdd0aa9)
(br 136
(k 7 5 9 0x1beb21ec92a5c9f8489b097a1c252605937c548aa527d1299e8ef09b77d962b094aacc1fe2a455293e84dd7424ece164eb1584843a7c228eb551de4995f0eb55a1c5411c9b7288f96c772132f03f32a3f418a9f512a3)
(br 81
(k 7 5 12 0x1ca8b4547792f878f324d0f7d88cb2c4961f1f328498933d8fb97c3c5b4528a286ff13b418a89d3fd0f21e9b9289d45849937157dcc424c279de1e13a44bfc4492715a0889176950ab91e1e931454961f1f3d8aabbcfd12751471225f692c3c929271522aacc665e7d097bdc44bfe8643c50e8af71364be1e1f6a19c4ea92a759613d87a5425e75cadde195533121e274ea929c4a18ea4bc874fa263f09)
(k 8 5 11 0x4d99426e2a9d09d5f879bfc4587192c253f1f08b4f89759443dca7f097449f5ee4eb2c4d8e20fb4f9068908b2536a4c499ee05b8494337c7c8990f425067777820cef1b26649c5c22e554ccee49c3dfa13d8dbf48ac3c24b0f45c7c419129354aec4b87bc952643c2aa2e44c1dc35b2c6dfe4c61ee921e3f5264ec55cfe7e9144ce63653bc553a29238d0c9ebbc89a1e3e8a1d962e09bb2d0e129303ed05fe89a1e2cb6727b2784b2d2ab3))))
(br 58
(br 79
(k 7 5 11 0x7e863c4df63be1224b1322709508a9c4c3987377c252aaf1fa4e8fd3bc8aa766225c8fbdc2d8969fc2d9c52a44bbe12a312a286524948b1427f9a8494e2f709512aa37bc2463851c971c6129551c564e2124a546898cc741a519449425e5190ef45851bbe12898f88ea12950fb49a248e8ef848ef44a8e2b11)
(k 8 5 13 0x7722e7328425e364943ea4a7787850bbe1222d0924a1c613532b81f5de770ca84a240713ec3d0922a84f60653da12898889a9ee394fea18ea8c8790f7b8b2afcacc3dfa4bd131317e93122445e626912545cd2719ac3d0950838d4ca98fb959e4898459a4a194363a1ee58b887bf5f684a255e4243f84497d2f0f1121f64a1317ec3df61fe127b21244925455fa8ccbd4623c1f6739583ebf65e951297d895d8c34c562e1167b8ca243f8b63c89718d0944a8c7e90f3f87b8f84ce6e3ebf4958d245d093d9fd76a1888792563fd0c449d33528643e3250d1947935212889171944935081c268f434aabc74825e66ff224266ff958425fe9744d0ce21097f895d0df7471e41e65205399bfe6a25c999fefba1a84fe1c5098ca8e3a93))
(k 8 5 13 0x9b0e53fa84638c712e7d7b826e2a7d214fe1f48b5daa44dc2fc799c4ff430afa1acd0a13d368bb72d0c2b3338093d8786307f3da57175dcd54245c9593d2ac9426c821c49590f4dbee2a2bc9b80831d1e530b3439067a8554a4c4a4fe4484a64a935489bbec8b0fb799253faa40ff1579c9d0a9f16d4a52a51872a82115358aa12a34481dcfaa35d8592670921484884a8dd65f8a32fe2a894f8a326c458d61467d4262a5923226e2a0fb1559a140fb1bd2b2946437845a6b153ebf55e4543ea3b331cb190fafd51a2413e8ea3f339aa8526212495363cd3eb315e2cd369304cc7d3fca66a7287f3f4949f576a110f26f179a812e479162afd578455e63ae52af4fa24d311))))
(br 84
(br 93
(br 70
(k 8 5 13 0x99a2b091f3132264f6062aef713f8ec0dea8722b1721e22aa791553cdf3110f84cf4ba4f53322a7abbc8a853c0deb51248bad94a1cf444d57519281250e5464a8bc0c998af9193d2ec3e6a4053320245cfeaf089439173fc0e831b08abde028791f53847cce19cc61431d5597472d3612404878e584a849881f5ea8747c0c11f41c0d4f352764ecba2549db9607418d8af9fc425471ba7640ebf1f0fb0f0f984aac1f5ea456768792a8c2067f2863d47aa74d640c7f1ea9da3a3e2e4ed31206af22e1e1eb330893e9ea8f036a3e8f0324a99c3e362df1b0495266707d47abe261bc1be76af8dcbc9da8a1954528e4ee367db09254069e28a2bce6652069d9033e92a894accf17a0892c0c4592a23c8792c4c45c3df2fd)
(k 8 5 11 0xe50a74acf499880cec8abd4e53e8daab0a1b4889da4a0b96521ee2ad426d9ec948a94210f9ea843290f4267a93928284fa2848f996132f11f848931f44aca6284fa5d87c95461170f24c8d92b13b0f46d4246c4ea4c8b2510f4588b49995fa27b152840d27f72c0c43d4221e84cf526534873945a57e3981c94508ef8f91f0ca2ae67138082253d2aa848491622e7a9387ba42ac5b3e89dc0c21e1e819f64a11f037293b24b0324ccaa38ea047b8a1232932ac49a1e2616c57e9f3313f26a7b3b27e4f6769306d2067a8781847d262ad2b091264f607255188909d21e4a11e44926658cc0c49933262206674745898a748792c4c1948f45c3dfaf9))
(br 95
(k 6 5 11 0x11655a1442bcc799fc8f8f58d9e6067459e71f448f51ea65081a1d163fa144ec7fcf48b9fd0ae910a1966606525c0e2ef380846cfef524a4963ef394a04899fa7988907d44c0e3ef9)
(br 99
(br 70
(k 8 5 13 0x1eb09125819253d6134d20612626c95464749ac0dd26310a4666b171192671d7f935474475ea0d65592d36073d0ff26f3565840cfb35748af24a494ce3a52551c252612549bfc6593728c9aba6066323233c5d4f1f14e878f5848add347ad44358813e41acde4d328f926681c7481903add354ea098c81a1c4782692d312624098d4ea39289298c1572ba694d81c741f69a1464b0f0f5a1842d352529a536077553c6596f714e47e1224c95a7b0974844a76b8beca765874c5c2bdfa4fccbbabec7b89db2df63f62f371fa879a842bdc50e76cb22629e62fd0fb9b83fbed09226af31892abe2f610a75183ece6af7e8fb276ff14eaf06f9d956f765cf47b86f0c67d12e1eeab3e9259621caf15e7d7ea268315)
(br 124
(k 7 5 9 0x42a12cb1fa146ff92903094c967a19547098fa4c8fa122143e91942aac99a1293659332ac287099ea4c268879e93348c9ed0e128f23ea392bdc4a447e52499164a09b46652813e88cc951f1fe28b2581d3427b258184ce074d65a7c928fd2469a9332840e3a81092c744be32ffa69450aa7)
(k 8 5 12 0x1291ea429337baac3f93329d0a931f640c639e84da84b88a127ccc53e77037b90f2a2a6bdc43e8aa6c2421452deaffa6a9c479453d4818837fd354f255182aa9c55e0253a14809173feea22e8799612930fe14627ca384d151245c4f5068790f32c252626f1753c7dd23fc9f2766510f84a4c928ca8f94f10b3d296ffa6a9c7f8650cae921489a0644e7f4d31835a15570114d7a90324d3b3ec3994d53a8c9f8a229a55a88e64a4644669b510de7d98c35aad0af765884a9c43d139ea4c9ea2e1fdf6f50f53894e14c8e9f67fa9e4aa312624e2a0a353bfc50df71514323cb199ecb177abf43d43186718e4aa75188bbd45088f11e677acfdfa29c4254f251fe3de12f5659f65281)))
(br 89
(k 8 5 11 0x9723ef904bc94fe156f72770f428f743dca25c10b3d8f8a71fdfef707f3292910b3d84c3df29313d1faa72128794e4a494f53e884a9c3fdfa8992584a1e933282167b09266a7095c250a2530992bddf20f3429fc25cfef706f799253cd2ea71250feff7ba1e3fca687f4292b23f3392bdc2169a5ec5392c3e7a938ea045790f21e6322af33f85f2023c9ee43d0112514e8315319fcfa45428e3213f7bc740d73d2dc6e9aff12e3fbcd4e049c961e29e9aa9a3fd4fa09fca78d98c8fbccde8d)
(k 7 5 11 0x1f421515799fc22d033cd0af90858084ac4cf77caac8f887cee3a40479cd47ec54799be8221ef77d87b8f7a0bed3a22cf71174d2368791f48d1d1233ed060224b238a98c819277b94523e4fe47358088b4744953b418abccfe48c3fc0c4891b48c8da468ebd448cdc1fc9a1be7a4752380d3606631358091f10a4be8b018e848cc76313580d36321176311f45c74b18a647d17418abcd4e8d)))))
(br 93
(br 70
(k 8 5 12 0x262534244990344ca6f92461439ebe626ab45c55899d0ca1c5d12396122251711d99a2f0f9ac6c4e64a4be024961e4ec92c3c3f91b999394054e8911f72c263a23c1fe56ef15f8f840cf64b0307584c3df2a313a4ccc64953d147339587b226361a4771ec809233909b9d4f5348f6898b89984bd474e9d54392c4df2fd1ea7c92512a810feef39415cff1b51840cf43d5de14e611fe135f2364d4e5b79647a9ca89212224a6c26367513984c5cf61ea84c6c4cdf27a8a7849547aa363952542626ab0899b9437ac5d1f11)
(br 64
(k 8 5 13 0x13c6f027a8e124951788cac23e1223c15cee15c6d51c3e52425010950a68f87ca6364cc84cf4212758ea3c2567a7b889094948187584a8c3aa0289ba41467584ca4a7a26f922e7c874acb1d15c89a46f93a92b4a4a7257174ac46867f051d34a29165146f0df6599ba4a28999dca3a796b28e572587893224978f24ea8e1207d7482a9d499a9f252760fb1b99ba4ee1d5130f112049cccee713a8894784ad1547098e81d49d84a8df20e9848f41b54614e84a8d179591742447954ef550fa11e5594a5484aa24ecee424398f75195c9622ef12a4ac3e87bbed3e4a4bc750ea950aa274eab283aa4ca48b3a29f46f25878929ec3ad962e2529588892c0c4f53a2ca9d9994745c4c45c3df2fd)
(br 85
(k 7 5 10 0x7789795d49656ef51c2437a56539434ae2efd1de4d60215484bbd1e0a377c24eb1d012516953887abf444cf594a7a954782572977a548b9334abf445e5248d1b47899c5cae1de898ebd4ba256475177aa6a71051ca6360ee9523c2465ea384bbc23cd229c7d2366944bf4eb1104ad2a1231f24b2b3aa8d11778779337ea3e26f9)
(k 8 5 12 0x4253d3d405f388fe7b9288490956cf72587a8c55565495dee903f9edea1ec496629d87bf426b1f12b0f425d213d87ca50903cc961e39612a30ef84ba4eb1d0953892508b449f42fa543f4de3f87f2547d77c5cf64243d87b4ac5d1e4ac2abd44593d818558bcd445887cd4aa089979562efd13f287099590945dea45c4fd2b098fbbcba1ca2aba4819de691d31d23ef521e74887a8c4761e8f3f8e509a9ddd2553887a955fb3311e23c729fcf7170de23dea3a48f9ec8b87b23d0cfe50d3f2869f9fddf093ac449a9de1d4266559d81be27433bcea8f8884ecd4ef11f81c948f82f9142ea56aa9d5df09519030818a69d0ee5948f4eccceb131353a89545c3dfaf9))))
(br 99
(k 8 5 12 0x1a47c90a891fa2262163b01659d45188edbcc640d1707365946898f8928e2a32124d51d659093e64a7519657c53ce5f214f398ea1e0eaf923e12637ba343f5d222c49b2c29d3f97bf449e12a30fd0aa5374893c25131097b9093f512af65838c2546759485391f8bd0c9a829a2d262154eff0ea102854dc0420612405f64242d86342d0dfe89b2c74926989023dc459eeff46a8e3a23e47d0b430f746a8c3dd362248fd0d2751c240df333f527137c9171d7272348b8952869292b84cbdfe3d428d168d22f358fa4c50c9fbed963f43d4ea8342a9e22ab)
(k 8 5 11 0x1fc7cc244066a26b1f88a340fe817b884bdc3dd1b40a9c205ee44492a2281368be7a4d4a723a24a7f94a1ef795a5c212f77c8630c61cc31a161210e85929fd0229c80a3a43df22151b4050ef746a8c389fa15484d0c87bf64a0f6a746a740fa44c74d23ddf21131f1467e8a38ec0451a3a49e12f73a81a4fa7f0713f49ac74eb014f8f910b4d24a8ec6c2a89b9be371113a879038e8a77c853a26231f29e3d838a73357c8718e87d116f923659c761ef70819e73927e81ba474a263e215850ab358ec051aaf))))))
(br 85
(br 124
(br 92
(br 123
(k 8 5 13 0xa289592b91c244ae1b5569a1434e6625b23849d449e264ec27aa999a4c12275ba8489d4438eb4f9ebfda61133ba7ad328a1c4964f56543c66461f450877464464d335cf4465a60d719259850a3e9144f4ff35a4e4ec84a843b91e6b699d5472508a285ca177239292149490a4ae53e849c951a49cd324618448e4aa169a3c5f95d38954ea28a771066115e9311911ed34987515e46d16477312626669378930c26f69a5d0b071232355e08a71235262849ecbc48953231f4578d349a364a49424f4149627311168f24a93a8c4989337847a4e1ad33a84ae1ad308fa7a6719145929334960f2311622d5223c47c1da62cc8b8ca4c1b5079989726697b4c44aa49612297a66d32a507a79bd0af3)
(k 8 5 13 0x2427d1c47e91411713889072aaf3388459c4318ef45c4546750915783e9ac50dfa50d4134c4d2e3bca187d25dfe4551a144957e3cd074b91a3ccea1d4ce224871123f5e6224112fd899e66b99a5c909fa1fb219e9210e6fd35abd0a08745a123f53d13345bceaa3f50792a14a1a260ee1dccf3331957779d546931110ef3ee22851f6234b2a6685799ad2e06b3ac849187ea47114291179cf5a6a70a122851cac88bec22c1e6a285ca1131a707ae9139ea8434e2627a8f549a64a11691112227091172148bbc48e26099a463269c4c8b89148626ef88a3c126637d888c25dea308f369352488f508911160e28b48afcab073a8fd1f63ed0f3511e41e3e48c3da47139ec951abb))
(br 84
(br 93
(k 7 5 10 0x2fd032508a1233f1025f7d9b42284bcbe57bed269513a2bc89a0e8b4a88112a9308b4accc08a7322e934ac4ccefd0fb9a88710e8110e27af7409548b9077d8692271d9e9164a48d3510e493f4359ee27791948f71137bcee7b2546884d8491ca4fd4aa3c7288fa46a0ca64a0812992d4748b253690d09338c1c11f3bd264538c252aa3)
(k 8 5 11 0x89a4c1164a34cfaf71b2fd1ee7d8931268d1f64aa320e2cca63f451c8d1222e4be8245e7efd6c889a463ec94a78fa1a66b37c1dee85051c7c3de4a4c5fa9d1fa23c9d92b66264c5254d4419353e91251c7c44d2a08b2b47c38a54fa0fa505231f25a44d2b90a764af779afc428899f49190b09578fb25441c9ec258f1f4983b8811dcdb131fe1a6851a64852b41044b4e5f33899bc1fe6b9f86f5792f0939192a979de1afb6c84f24c9a88120c8a6d15e8d083228519c52a3fcaf42c249288d8f95e11b257f885449f42468241d13224fa2250a46412f99a0e4a4521a929f486a0e34e265555f53e6685639bdeecb))
(br 80
(br 93
(k 8 5 11 0x1130da9a844da6779193c4a93d898779d497889a18d39ec4c44e7a9547c443ec3388fafc951a3edde0e599a34ef25afb8892b08f256671f743979258fa34206261d49d2525f95bbe12a3013a7b95a562e27697ccc484ea48446ce52b1713a40891155272589bf44083b9faaf3d851613232473511ed37b8389352248f3a8a44953a47a054611e23e86713f44265ed30e64789138845234229c6121c5f63f11a48c48da67eca51e22d29114e255071848717da052b07)
(k 8 5 12 0xff1fef722647db242431a4b357babc3ed174288ba143a8fd65a4c8b8934f64a3f437a24499a64165b662632c6590944c7c3ecd38983ac9422627177eb650e1fa752140fa1dcdb257f8919ddde1c469c9492a87091233bbbcea226839074f5ff25098bfd2d9287121cef849d63e931a62660ee44bfd16851a67da4a7589b654651469ccc92892b4e47091a62251a0757fb4e4b130d38489ebfe26cb0de1c4494e28d9192506f38ccc9291f494e3239a81b5969369c1deec7))
(k 4 5 6 0x2ba4a494e23f41228b38c954713))))
(br 121
(br 92
(br 70
(k 8 5 12 0x2bc57c4c549177ea267d0af4f8af54c5410ae96995e2ccfa1c42a90a1c48599ba5161255492559cfc54b4c475525989145ba62a9308d9d29759829f1723f1b22f33889fee945a9c46cce4adfa46c44d05f625c75954749f6af4f88cbfd3d0a94284fcac2574353e2e23f4f23e9f9fcd622e923a475458bc4d16d9126495134555224d1324aff958850a8cad0a938692514f48c547f883d264b2b13f2a64a2152b898930d63bd262ab310a2a454a14174fa54916afa38549dcb30828b49c3682f7)
(k 8 5 11 0xd324aa911225c8fb4ca98a9f4465b24952625c8f9b3255983fd2e89242d90933fdb2a910e4ae2a22eff6cb4d168513e4355e28c3655e9f23e47cf757890a15b28b38847a149323e6ca2da67508b4484f95e45c54fa1b24664a970fd4486d485b234d2123a47e26891d2a72791529c698719fb650e8b42890a7c851669304fc95223f50ad92e8931194fdd65184d642d957a7c43853a27272a88ea4c748b21134390b64e226a26ad999a7ee90a38fc3457c51d4c54d47558f84f9f8a1a251f2169a2ceb11))
(k 7 5 10 0xfb0e905d90bed121d5b241c6cbed2aa10fb07bc1e6a174fd8a9f51aa924a1bc8fa4f2554925115203294e9fea123e4acff3eaa5eeb307d7b8428857b913492a22144fd44948a38ec95ee146454493507f9543b99e6b254ec7d02bf))
(br 92
(k 8 5 13 0x3dca70ef9c90e6d2af253a4396ae08b6cbbdd23dca71520a7a1bbc21e86a945b663685141395a61de74cb4d31de27eef74b65161b3351a6e529e3ec7dc4eae504d98dbbd46751126c8112878a9f52e14f1923e4be2aef0da0a72268610e6d9fa2dded91de45db225eef44b4d0a1668510a890d39786d42b64ba2862831377844a3b1326ae99f874cd6668b26a44c4287b4bcd622e3e1648fa2db31b77a8c89844a36a314622a851413ba8d131f10a2462e4b442a1c22686a345b65ded33ac448b88522a444ea1a48da3f134384ae3a8514e3a84d1d5399ac6dd2d945824e271525e22e26d915211f154ae262571329d673322a2cc3186b59ba54f1b4b91f2a4778a935a4c21e2213d311fb138bb65a624c21552e908f9b2a942cac46dd212554ba67e212a91532595d05ee8d)
(br 95
(k 6 5 9 0x3a422e5646e2e711178da0445db20d71b4789d0d9478e5365462263b130e5478396827d518e90faa34a4449b28f9a847946f522445d0ad98ec6d02a9)
(br 99
(br 84
(k 7 5 11 0x1134a9ac286129325e7e9253ed461966f24afb9a87bc943de4aa38e8cb20f15266f524a74996f726a23a22cd4f5659293f4f74542dbd546893e9171466b24d0a8105d6593f253136c84aa4c4aba61222613f33ba62ed912a748a11fa958ba4c358959d3095199689228f50eee924a7ab2c1dd9623f3523f15a0a24fa8d)
(k 8 5 12 0x3f48fb2c0f602e91d22260e65a7c0fa9fc8e6692cbc929123a47499c74c1e2e14e28c897db2c38913073f62a8d196255d245dfa1b6ca1b4a74f8a714e4f9f4224faa31fa225466d97892840c947e9a59644c9ea7c309a5d27326634cf79292b84a8cea11769bf42a883a54c244d16e924a7db2c49656838893d62a24d2584a8d1b290ef27c6909f4d9de75043bdcd933a34409ee11aa759a16463be2614f4309553c8d1309553a4a1cc6d4dcaca196629d253ece735658f507d4490949bbc0ef0949b4c749121f72d425de424d9699d4848c2165264489aa2db28d51c74439969d8a37d86991aa399869c5c69c2489a2e3e235293a48991346c5c19d464fd9624a46ca6570912a1548b7488d226810d38e9dd4733498851f61ce56cb3a54f11))
(k 4 5 5 0x234f713ad327e1f53a2349d6984e9f5eea9))))))
(br 121
(br 92
(br 136
(k 8 5 12 0x25d350489833d9a954a893d2466a6518227b5d8c88d13daea444597e909566a750de1826b45aaa27e9117e908c115682972bc57a8c5187528d828b9aa2457857cd582242af3d8af097299a46086b7ecf5160fc3ec9c715187d1460b6a3116714888b2fcaa750fa1f4f2fd12e4588f3c84eca69174a3527150195fa117353acf582a70579d32712e7ec54fa05590c9c4fd23352e8459540539f9b516e908b9588f9ec551a4645191a3a4da28ebb4f23e45827e5346a2dd21228b51cd4ead9)
(br 124
(k 7 5 11 0x3f41170312b465268193b26a4f49392c0d1e6b2324960646525988937ea8d3b3305d2a87557841abc2a8a37ed44fa071519d5160a31edfb3515e6f0ea28eee8b4494e146242970af28cea7d22ce335081afe4240ca7c9cf622d47254ec7c4686b3e8419aca33282d9aca7554ea464a30de2744e87595a4c6f8c96c4687d1be4e1263ed2e326b928750ca3a94271142389bd16f7)
(k 8 5 11 0x3f44ec94a70453052e45460c7dd618257a243ee2ed92ecbc29e7a4ba1c49448c54d957ba48fa2a263154f50e1c4a736449a0f1574a2c15e5d8f85453b95c4c12f512d917077b824a9d748eb28a8989c7c22cde24441d2325060d44ab4549bde1a24c3dd26af02794c829d13b759ee1d73b4ea3c358937db04245264389360a2e2b4111622d4e22db24f4554fad99293d224ca2968b15efb24229df7271ee368651fe8b3eaa62a2bc1f44a44d03a2a4c45a9c4995e544a2abc9d85d8185316d269792bdc4adee3dd820fb2da4d5e182999f6934b8a718214cb69345c544588b8188b8ab651a23e81aaa6d23e11621d4e6d81cd418293458770fcfaa321a4d5278a886c9437a2deeaf1217b95e11a6d45b64eb1d)))
(br 96
(br 136
(k 7 5 10 0x2fc51a2c3d97f171462a9550bf34cd4ea22e554a8bf4cc3f6265fc5c1d54650a2e3e931663f52a5f935518429171333c9bd2b592561547916669a4cf4fe0fd4aabc47516a344c5434cfe4550a3ac44c744cc7f8e9d52a1d6891168510a8e834cf2850fe8ea5486811d69993781835cdd2b969d67aa7)
(br 142
(k 8 5 12 0xeee9202a9050a9caa2ba245f89b7da7a3f87f4488317c699fe8b53a1429d1214629caa899a8a71ee1e454d554f511663f8598ff2b53c550a4546f3ec7491232e52a74aa0489913428e94a9133a474a847fa2674a548a7b8832848b877286572908b8bba62a3dc7bd0428e2a8b202fb35897153411027586f4dc5c4a8a345e2afb448a6bdc81881cad5e1ef0d40e77411428b112252eb0952d92975abcbe52c9512ba5c554245c5c8aa1a2843fabe2efb49a344647bcd47d89737a555e454205128b518fb1ee8cbfc42894beda693c5c74844c064e438a5d5e6f3514d93879698871e481040bacf2858cc0d4e75)
(br 148
(k 8 5 11 0x1170af8bc04f70f7959137d857d2c8f92357a2444a4e2e550ff2247ea4e2e41c2be4e24dfb1737a542628b9f851a96fb0de285268b95841abc9d1fe959d27f2564ada6938bc541ff191ff152665d4582da241fd422252b4b3a62f350d3aa9591773bd247d8af3b88b51d762a0759fd4224e5aa71423ac7ecbe923f52aaf8b84495e8b13157c5c699d634d3a1427b0decb3f889458fd1424de96225d26996a9e6a750e23dcca5989a8938ad2c75c4ca34588992b113498aaa5f6195354554e1a63a9fc4487f3ad2a9325e58dfa3f5a6116fd9fc7e2e81)
(k 8 5 10 0x4dc4657e5191908986a554f330a94ea2e3a4a345845dac4ec34a7a5e9388b5cc4aa4e7afd53c7c4366609b1bc0c4493b0d53bdc9196b8f8bf9983ad262e24d4e28c20d4e691469345c5412a22689a2c7cb594595bde1a0feb3226246958b946891318988113a654190d10f1744aa62a2bd1f2465988954c54a283f9adef3320223e894a88fbac226023ae3eaf978eb22a80cc5d3170ea2a53a2a498ba4510ea698088715257a8c98946e98aa2e6a8d))))
(k 8 5 13 0x9aa3408b9aba43ec4d1b151d21fc6fa087f7d9f2891257c85706f9aba51ad902366ae912a2626f94846ba66a4fc8fa9e9fd7623153f822a5d979d27d1218abed1212a0ff291f7358aa343e60e26b152b9d5b2a126a0797dc8d1a9d0a79a86923a8ab6449e220fd9fa5d261f43ebe5b325127409110df1f0d32775a9d42b3252808329e4348de0ef29454faf70a3818ee8900deeb2aa0e6a9d408d314640d3b1f0ca2428fcd4fa14d290d69d92bddf2bf)))
(br 92
(k 8 5 13 0xa90b69d44427492a76717b84e9c47b3ec1c9a87b8f84e9eccafd09ebfd4e12199cd53a88899cec5f9271726a44ca2891ee8b8f739490cd68e7510e7b2767ba3e0e07b32a249d8439ee3e0f71f0553dcf64a9d7ea2c22eaf29c2783f8f9133da75fab3083a751efb03f6068b328fa1f44588cc4e8e97848cf64a657b87e8fd49ccc4ce264665ee524e16e662fe3e41d19728ff4d4a6889d2dfa9332c953a1ca7d1521132b848e53ebdcba119899c49acbc24e2623c7f9271338c943e93b4593349e4a48d2714745c1e06f708ba383591735928424fa1de9345c452589c7ceaa3)
(k 8 5 13 0x4d5031fb133644b834c0d4e29d236cacc91a06212e58989185d92c1db2a908b425960fe65c1db27b82073d7da9c22f0341a4c45df60fa9b45e06d913b1b29b81bf447c9d9ac9d8909f5b29b8189290b217dc1c49a12092bdcd9819acfa495f6a326644d2927b091fa4291a84a263e4c4143072e9f441e66485f61ac40e427d92954319fe90881c75a6856c88527a24b3d32933a6c0c1947992a42fb53b2d52c7069a2c3aa0e49e07255186c89d24ad945c0c274d981bf41fe4a6273b365a607f3b08b92c1c2743184d9f47f3b92b66068f1037284ee7b257b9036ca8d52bf)))))))))))

def rootR1 : Nat := 0x1002800040000000000000000000000
def rootB1 : Nat := 0x4285c4000000000000000000000000

lemma r_bits1 : ∀ x : Fin 216, Bit rootR1 x.val → x.val = 107 ∨ x.val = 120 ∨ x.val = 90 ∨ x.val = 109 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits1 : ∀ x : Fin 216, Bit rootB1 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 118 ∨ x.val = 106 ∨ x.val = 98 ∨ x.val = 103 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell1 : ClosedState 216 (rootR1, rootB1) :=
(br 123
(br 136
(br 134
(br 68
(br 151
(k 6 5 9 0x4cb0c26506246a6bb0990de9b28dde1474126c2658735999531465583dad2c331d2455a6a246775593d6c28ca28b4a2a649a5044cc8626f3b3ea6c9a9de9d86d2fa8cc6c1)
(br 147
(k 7 5 11 0x54c53ea61ec9b9bd3451a6aab23f3b1325c93b28b856085891a59845bbd86670c932a8c9a8b33043fb0c727bad855a14559bc598672794e8d13628d92b128a48b0c29c9b3795f3f9ee9a4d14e1566f22c539fca630cb31869912ec18d853853ac6bf332cc4c8ef48b0cce0bf370ff033d95f2e41feaa8f994af85f9b9ed4663)
(k 8 5 11 0xbb1323ad5c3bd2259cc98e833acc832bc554c1b4c76af3505ca334f8d8c92ec419fc5c9768da983bd464d89b28d1a4d608a9aecc10b35d9935b9ac7c556b690935106ef26a1de973eb063613683136f3282a308d26c9ac18fcec578f38f83ea348facc778c98fd6c3be374d2688fa1c23303a690323e4dad9bd762321623ec6636466be6f1462b6a3908b30debb8dbbc5054626a5ca8de659c7cc737172214c3378a710a6f3e82e4fe11ab93ec66be29c539473511ab901fd2b515cace3e54cad9bc438875c8ae304de7d2335f17211aa326d8211aa326cb9282a2d7d35adc7c9b33)))
(br 89
(k 8 5 13 0xb913d5cd3ca2a6a26caca64b9a8d6c908609a48ca045ca64419fc2ed0655a344ccd537a8d4c4ca9e132546ef590bb4c85cd66a35729221caf5c8b93f88d8cd3e3e23aef0b9a79732eeb3519b877cf55127aa8cdc9ec766b1b0c228c5ca9c4dcd2135327ba89512a3358dc9c64851a1d4e464a326d3e13e5b3f84b9a4649728d24b4f10e4685591a4cd45731f318559921a532264a30ee5b46c7c6084aa3572649fc9b33)
(k 8 5 12 0x4951926a187190bbacd466f1b26e2c6a62bd321fd861d49b986b164c9c3a9192ee1c4a29926838a64418993898c24f5946499a79fca693253536b16183a86f4096fa6cdc3d87548cbc3895a995d8ef12a2b4eb270771d4e20f6b14a98c28d1a909490f6f5938ef484588b17ac9e9a4d64a5c4c8a6a049941851a04c95688ecf44fac4994a8af27c2666628e4e28cce7f5c84383da0632234873f962a3064a351911aef26a5cfa0f7274dc8704946c648ca6536c1)))
(br 158
(br 68
(br 70
(k 8 5 12 0x26d06518b979c7c4ed46f529a2e5e71d1e628c84ace0a27705778c9266cb102a1adea37ad04524c74d8fb4b85b25d5a0a93facc9b16679a5d961fc43a12ef1761a4a2d74ae0da5f1fcc71f51c548e945179a9c260a0df6f79891aeebe1076f8c80feb34a936517a9ec598659252e0ce991de7f877c5582973184bab5767723e288919665b31c8cbcd5a25c79a665b0b66314e3ce2b3f6591947c2d88343aed46ab)
(br 142
(k 7 5 11 0x254408319b54621c814a99c7d12a9b10e30c9fa1c30e763e98d93350fa25cce1f5560979fcd43eaacea2073f29a539f47f8cb5193f5bd4e6740c643a8a748d5607d55b24c33189b4fd9629d23166bb568871561a48e7d0ea5055622aab8daed46ef176518cb558a30cb538a323c6502a9)
(k 8 5 13 0xc90cb2154e42481518a33d8a70455195f4ed924da09fc849093aa6c40aa4418a99189ac3c4d9532361beca19825195fa083acbd5618c51aed022462473751a1c21d468161bbc0aec9a1843d04196875195c3252ab92120aec94247f94e67a99b42b8a7649f4fe2bb3b50c3d86d34b0536161849854ee83430831b545598488af099fd4ca19465153fa98a351448cfd872377c144a8a302bc1592953394121443ab6a31fe57682990872b8853da5686535054d92315647e12690ab978ab42b243fa12115211ca65de54834d25212a4778a965a04fa12ac91091de816191f50d92a31433bd09408ef64b2c5e5de5e4ad936ffa1a64daf5)))
(br 92
(br 138
(k 7 5 10 0x254539468705751a7c90921a0d0c3052ae115a558a34faa4384daa692f0fe54a7ceb251465755fa0a5e1fc70acc0eb639ba1c97aae360a6a321456a444289f3fa5646ef0c3276cb5493e30c619e68b27d5a2b49f3b8f3246b3558bbd44799675f0ada18b5aac27ed75779cfc27d82568832ccad3b8b355d763e214afacc53cbc2c68559c6c2cd2a12a5b19d5a30c3faccaf42c8dde8d)
(k 8 5 13 0x50e8b8727ea70ce19e862154e3beba19cf310b439f87f1664fa341ad3e06e8d1464da0a55822ba9fa9e471f26628e46234ab598ab5c4951e6ad04aa1c8db889f254d67f0ab5992356aa6a22544a99cc11e6608a791ab5c2048cea46a9ea248d3f27f33cc9b4818879989f266a79195148c468a7439573359aa6321564fe6e21c3fb2c4dd0e55a1636b312a21d4629e7f2377c742666657e8610e995d88d538870e12a50f3720d8647c990d646bcd3e264cb18c2d94c57d1af35586d2bc41a7c28cda750a3a185193e65999fd822bc54a7c751864f88730d467f0a9a8d0427c56aa50e4687d234a22343f89f559d4daa79186d1745da64095339743592a6d4386723f434189f254fae11561ac1b6caa343aa443d431c2afa8723438a34f9fc7996305b29cfe0a0a68527d8629c2a50b5f48c27cb6f335a356725))
(br 80
(k 8 5 11 0x8e93509734c8566cb23a4ab041ea9b464d228d76c3083548f3918694658608334a6c7f60a7c32d064f8f39483fb2cbb10a475973f4b8619945da9e460da1b4fecb0ee879537f95abb59a047098232c9b0be4fb84f5ac882d14f51fe1a65e909d41beaebb19612eff349fe86990fa1f41f76b61cfe5230c85186fb8485d1e63ccfa1f76b48cc71d8c8cb0db191054f8c3909a41a4f5a1a644b9d53621eb32128ecfc1a4dac13f83693f2b9252472940aedc27b)
(br 74
(k 8 5 14 0x3d427c4d4da44e109f1354fb053638470d2470c8cd3290f308b43b2c8f93e7b488539ec25cfecb11522aef51aed0226c92a7c4ccb627dde810ef1de872e89f40924879334f90f409fd83090b38f89f1e7151664b9ec3d9a446cf6917082aea660a0c10e3e61636b315660c8dde22acb4688ec7c02fa49a4f65688fa46289ecfae13bc8d5385388543d671d14e6f23a538652f9f648c9705b2facdea7b0823d84b51a769f0973793e05ea1974f6913fb2427c8b1fe5231cbb0ff433d9823047b06b3da86234a99ed4382b848d87f2ee461ec3fa7c3fb2c91aee7ef5bc89f206569ec384ce308ef5dacc708e12827f64c8ec2990ae3252e8a8ad05d6582e9f576ab1ea9916623b535589943c243e87d15a55acc31c8e3ac9b0856a1c65acc65bd48f8ad28e4657d3ba0c5692a9)
(br 86
(k 7 5 11 0x30d02e111a286e111a3593e7d4084f891a9ca68dc4dd160fae14fcfc72818ec6445a3a0eb714751a2cd2303ea5c8d30c75dec92469f9962cd23778874848cd14b088b979230f743287195db864a990758c88d2ec6191acb3e859a46bb708cb25c59a148b0bb59a468710211b3f246bb3a8ff29d0f198e83f2ec46b2c30d3e55d0f1d0c3a4a462aa9)
(br 122
(k 8 5 11 0xbb3d9f41ee932929212f43418a0a5dde0f69f1de1ed3e1fce14b9b4fa0a765dc4338fa34d251ac92421563ebbcc70fe4688d3eb2c599c226c5db84fa7ba4a44778c21fd2e518849ed8e14e410c79fd2497c252965a04539068a82342fa1e7f23618ab1867d11ab313e1b506235667f64834a6c4188d5389f32b243e91abb5187d0faab0da22c34a5cfac92928123596a906499dc2485de09e48ddec31decb13f778cb4d984da1c2830f69b06192eef11f91b85061fd3607b50dc20da8577acc4fd969b08de49a99)
(k 8 5 12 0x2a8b34cdc20d6e136a642cdc21467f0977099cba810b3658aaa912306359ccc4287b4f8cb53cfd022cc2069a12e8165cfd531d0ff3bd461ed2961829d975f3bc3db8425c3da8d77091872940846a044d89726cf6e110e4ccbacd4814b897d248110e7f51c244d5872960821d76a3102456769495611a55c54558ca9723b2d521ec51aa48112e51aec11a28cea7b24b040927b608e123ea30dec30f651b05022ec8554c76327d)))))))
(br 86
(br 146
(k 8 5 14 0x50bd450a6c4bd764fd86e10bb3885d9ec9f408710c33888d4093c40850c0d767d0c33894229e6f2465393d03431cc6422a8b24e9555821ea32563a61b841dd46714388722a8b0da2bd167d4f8c11173f2ec8a982311e69546ae41766d048d733fa8c74c34388725d3e12e45a7c61894c8d3e8a94330d1d5da1cba1eac70da6393c8b23a65a9c8f916bb408598b3ab8619462a6b06b43a2a5d4689f10e4fc7c1888d27d73150875d8b913621d771db2c8c973aaa44ba462e45f1035da5c3b8875dacd1a1d4b94f843a6cb310e172a2d46af2310f0d72343aed8623427b0ca29844144db1c35aee466711a7a98e51490a8ac73a891c7c4668ac70a66f25e14dc231ce2435dd0cf699)
(br 140
(k 8 5 11 0x234bb24e32e66b30cb37943938bb1165da8c3fcf6c39bd3447d77232aa0a191a1c99ae859c9c214bf23a6cfc4cd49598bb9191b25e40d0d3faa860a46a1cbc3049a524b3a935913659d3e5333043b2e5211a97196224e287c1846a254e2a3432072905d23693233dcfeba20644cdc29e533309b77089468a7266b3ca6bb3f1422e89913fac9ac9f9bc8e8ae51129789197913ef3a6c9d459b8b3306660a748d0e27d562a4ab46d4419cda2474d548c1172432cf23a89d429c973a89719c4308d5984353c7c46b1d0e14e7d55a267f1d)
(br 122
(k 8 5 11 0x91b8448ce2811161168718e7b488c740d3459a4617c59a527d2158632c639162cd23a49ad0210237d9430e9a1aca31546aa448cfa1b47d5488706f2352f3311a2fc8ce21b42ccf695087999495365227e70d251a7111625cde4693b246a723e10b23a4c550ea935859a7e9f115147374f9513da5c4ee928d30b249b9276583d9b68a29a712684de9a7149e521653dcfc50d141ee8632e4f2930859c7c618f72126e4de7e2363f23071a1ca57699149aea0a46d23146c32a24de36919ee9a055a8ce2c99384f146619151874d21ca552264aea9ac909997b0c6194d4c91f43cfc53532bb77843cfd1523e9786b9d8ff15e519ecbe2ecee47d574518e1774337d344b8f6638bb37d251a89)
(k 8 5 11 0x2d648c9d23075226d65dc7461822d3e755c82ee3b4d54c542b8c337a7e9188290ec38ad0c979459b86e1d49093e44953378abec4fd322ec9fd3e8a113457287512f12377a7ceab927e2473f4faa62a45419337598dc919124ed0ebb8ec7c9b830d23379493f1929f17264d0c9b0f393959102a3978a34faa63e2042e8cb3a9f4911371572f51ae5de14338acc892a5ca204a9972752a24491514625d5275226760b93ab845cbbc4f912c39bbec49e6e49c4fcfc93a25664fc606a62e5c337798b90cb8aaa44d843ebb1554a8e771f8ed549f93f17689a28b32e49bbe8910518ef4546a245daa5ca1724dd148da87270a726e462ec5cd767777091a3572548fa9f8a85188959c7c9fc8c46a4e1722e53f378d84d85cd751a26d873f91c55df49))))
(br 142
(br 140
(k 7 5 11 0x29b6739421eb3a9cd52f171a6935a280ea7ba6c9ea654d4591cdc2e5662858259c97ae497a9c8fd1479d3cc73311a152532354e25e752255625e2c4a62ad133325f23638a9204a8984b122586204753fc1f66e890ea9f16220d129b0eaa16083aa2c25d530326e2c4ca25c9bd650e55ccd962f29f137439c2a10ca21586970a73e94d41c0c2c453a2447eba7d26f59bc89b09ba6ab2c3bfc8cf73f)
(br 122
(k 8 5 13 0x65ccc4bc9fcdd96ef22aa8861ae84bbbc4cc7d4b9335989758841cfc2d8ab28ace3f514ab242c49daecfa4a8559629509764937589f5962ac18e9ab114d9bc550a48c855088712a4089baec813ec54e2a904db2e764ed52152b13264e09d9df5d64c7ca08196a941b0c3e952a39d94d99d3c55cab8a33e90dde30eaa3947fa34c9a6cdcc600fe2b518fcec77cdd7612eb10973e88d5487fa2e6ecb26e919ee7e89)
(k 8 5 12 0x58b2c4fceaa924e9fa1226c9b90eb35489dcd4810a72cc43a8d02a944c7c548a085598e66b30ef43855a54a33b9772313b2a6ba4edde3bd76898f927146ef11215289a68a92562b6b10ebb9b859c5459d3c32e7e1c2c13a92744855d4d37798653043bc5451a4e54a26771f22a4494f2266e3065efbaaae44a89b2ec58a54ce204a6ac453562c129ebb3e855976e1070a1c9f1cacc5392a13f99d44fb4f5c8a6a7c4b9d44a92eb11375353e28cc62ac50933a8a1d66531623293728499d45660eacb4bd3c508cb3a89758a6d5325)))
(br 166
(br 122
(k 8 5 13 0x12e20ac42c5960f6cb72a44287193249a228b12527172a641c4c79484fa0d628104f9c59224ecb24f150a365c641c587294089b05743d4c8aac2204e2c309bc550a9f548cb1967f2ec928e3291964a42469b70de4716185d924f64d4c9b429c835193f0dac9658648f6b11224539453966518978caa49a1073f14e5f2867b24e48cd650cf64d0f664d4493848d2f4964c54e28d0c3948999763909f91d7562137290359ed2e4a53ec936858c6407b539632784b2d022342fac446aec4f962324b161a1461861ca5024689158b2d527d0630deab0a39dd756228c2787f2b8decb548a32664a6362ac31d0451ac64ecb408cb17699055b25465706fa187f518a3408215ff434cb0cda46c1533fa193619c4d9ecd63be77230c6af8ef9d86d4d851cec6d64c9c53e76524c69fccd1a89)
(k 8 5 12 0x27f2324630ec3430a327ec33704fd8646fb05394723a4c142a5360c354a6c264f626ca94f8994a4265366b619b436a9e8d8494f21436a9e8d2862eca413350c7b36de49a997081251ac129e8129e304ef4dac4388a34093e58ca42c50a5d8812344b8a630c8aac5364765aa4fa2349f152a086d1f53e8a8a906d3f86554a7ceb61132368a9167434694314336a34eb4f5cc9425ca7162993684f94eb106391975021d436ac4588a73593e813e84f8ba8118699246234ce1b52949e8671051a049f949f5c22868d053a36876509faad1a4f89f549d57319))
(br 174
(br 70
(k 7 5 9 0x13ba1a24fb14f8f83bc8e2ab90e2246990da27e2a6f5c8c104d70a653615349182549f44c9c487847e67655989560ae69f250b13d8b31627b5d83a8dd8215679a0448ca799a7ee13893309f97b0453c8d3f5c8a71c27b0ea27b044c8a72869f9edc27114f9787d9a84f1ec5195657a2a25cb19)
(br 62
(k 8 5 13 0x8111227dde0c19d93e9b0f64f9d5ca4a434b9464d14fb4ad2423f3b4fe92586fa70854ced2f1469f3a9230a344c7e0ab909b608438e12c58610e692c5821d439c2a6c166cb162c199861a5c43b06774f94861a5c61acc22ac351b85520c370c542a54f4385197d3e755cc949192310315a48a7cece12c5521fd0525e5f0be82d2491bbd1221d4115258858c55ff3b5d92546c9289d93e9e9fccc0b18aa8c225629b10277a5e763bd1555cbd9632497996414cb44a6c309235d92f64b84f6f51231627b5d83d962a3608b12e4ba13f3d9d4184bac30309ec21d3651a0cba0f6a33ab05ca2473f2461433f3d9625d7a826d662c43948bbfca67e7b0e259861a84979faec2e8ea1d4b192b066b19)
(k 7 5 10 0x10e48df62872f0a99793f3b25f618fc54143434c82c686a18c89913c2ee867b030a658e950953393f286bb8c8c31235dd0d32717081fe86990ee34c541a490d0d32439194f9d57325069548813bd1247c4488321d533b5d844d15924bc324fea92043193f9993f50e5e89658102679792591cfc0c2818c993433d838a6c48cc9a19844b891921a1de60a233452b691d0c92cfeca4d169a1a3290a2532f5)))
(k 7 5 10 0x1ac09b60d248184952132771329b4a8952ec60d3d732528207b59a55320a340c244b946a0b24822a4a31373f2ec6199649ca751a5c648c94284dd94c930acc5880fa6393985927ba495b50c7f8813ea8c7fb2c50cc9938c3919ec4192e135327714652596ab2464ed464ec20d2a77a1c5512f5)))))))
(br 121
(br 134
(br 140
(k 7 5 10 0x4bc4cb74c726e14eaf97a94468899789f818dd32c4fcdc419093acbd634d2a260853ae69e2e46e88d5cabccb95852aac18361a78dd136c18f9f666514a9b2e6e18265ccc1c4f62251665d2e5f1d0f65288d206a544932256af608a68b1c54e28d2659735)
(k 8 5 14 0x11f1627d51a2426906990858e94f95b1c4b895d6532cb29a10a14d5e639e82bd3ab920aad9294527656afb4927a56d69a2c140b98acee7a1bcab0b34c98d13418f85ccec112c1173411731d9e8a50daa39dc7ca785b8f851c7c4bb2cfb3312b57828a1cada2b41166cb8faac2bd7253e6653c2d92e52abe5747a8a345290915f2f8a99653c4bd4f4ad1b096089ea549da3e67106c715159a561348fa744b9fca2cb4c94f07d608594cd0446cf62bc4ceb73b608954c9fcb193b8da3e3069e1827d0fa5995a342136925f598a9c5921035198c4c8992d2a53090312b3dabd1ac71033188fc0caf4c85848ba7c7c1be9eaf2c33b38b25133522a475624c899a131d19618d5f2b0b12685912b612c2674c835d04b1a4c7c27d1a163098a889295639acbd829b))
(br 140
(k 8 5 14 0x2342c53d3ea7c4d4fa508af13f5f81c8c50c8d2527d2864a4fb4d81a942be9ab911a9488d15b295988d2e4812c69acb0a2a8c4a68a9f6089b29a45a041a65e2254b9aa641fc95ca68ab1658308871464fa667ae10f64f89f26eb1a6841a666ac10a392e3f8d62be97a99a425e6e7b4c93749562cb81b7497a465492fb984bcd463a055e256998b354d3c319532f6589bd1431cc1a5a844f6a20b72b2e615b5db5cde8a2841ec8b9b99c6eaa696cb7f85cd149ed3d2328b2715254e3e26c63296a5a7cce071d18205fa69f56238444893a6cfab12940fb29ae87d09f568973eca69281102a48712266a8d15a14cfa2442da368614b08d2dd46de7b9588b0fb250f61a516a797b1c46ae55e26c5193652d646eb844f95f51cd4ae92170ae63e1232f21c47d4d4886944a340badd488dd28697d753646ac59715)
(br 146
(k 8 5 14 0x9916282d241ec8346935106a94fc0c2c62a3848b0ad8aa56522543e8f6812a271848ad4cabc5491629c3083fc167a839192952a8412b1d9494f0eb3f8489792f1d67e20cc653e0b0906ed46524a51d23a4fe52a1849fd0229d1515e41c242125b4e94b4a895539fc6e8fe2134d4dcf62068aca6ba9b588690d30542434a8a90869828971fc9d84d0d32204a11173f04dac5ba4752f0345420c8ea5cfe23a9723ab310258d361226e2b275484cacc598ad81c742b5531546b2c53822d3b414c887529030834fc142760a992064ae42a5938a7d94a7c0c20d3e40e46751169590335a95521bb411d44853e4f63e57c55c22cc13e5b59cf50927b030cb598cb15b1f55c5416d3e11f9f9b556750da959669d02fd250a14a8381a9c0bf3d458a731abd1ab9)
(br 143
(br 138
(k 7 5 10 0x24e3fa7c82a2444a6a11a5b58d24558ab8288d2af0508d4588d20e77494a8892c5ba234a91130556b2c2ad222bea36081129142d049d848d067b494a897aa4a2a355ac915a2b5922cd4a27c9da954914a63938712772b087b4a7e7512b3e844a144fcee3aa55488513f3f58460cf427e2acb71d4389542cadc21564482dcfd5b510ad4a941aecf4918ad06b56d7e0a2be57d0b3da0d251ab9)
(k 8 5 13 0x28c102a10a940b76a237489050912dda8ca5822b49991b515cc749e8b1659354fc5087d44952dd27e2849bac84d9433d94b04418af1069f70856cfd4154ae63b032424d894a842b6d2a2863a8a2421a6453912214214ae17c913da54fec911a4e8815789b99d4628c9dd0d3626d5a08751a6c27cd24c9fd425048109fda4aa99082c91272769b2a95750d1226543294ab067a151224216a33d3e95a15b5146acc1467f4293d4a95ac9a4856abb2109fa08c115b210c695b4852aac9f9fc9c05b19d2a89a0835b0459112951123590a13583419e8b322543a4a357305))
(k 8 5 14 0xa132c50996a911265cd42953f030b913f52d52089aad2e6a204948b14db74588a940a8443ae6a2cb8e897304438cb4bcd4aca4f3f15e2841fd5e50a55825444fd569724e8165cf4234d6b98484f9ba27d727109f6e89f5cb045644ab044892ac99e9ba2ad2f0e1559bd7228c9515264ab4dd2e6760ad46943b59633f26a9fa4a141ec1d4b6971368705b2352e5f2964b9fe7e0c910cdea726c184a8a34b69797b2c122236d6c92691d1124096b2f9479ac244d4a394d252a06316ed6b106f3a89b0c1949fd62cb6e84dca406fb5d151ac9568649c22451a6f5cabe2a474658dd3f2434326c65830a7e7615f2114663b0859a1e86b91721373f27e1213f27282859d8ff6585c84ac249a8d0de5c98cab85c98e4f8f5784fcd49fa6c4fd3f2750cf4a791527d4f9a83d89752d1b151733fa1d260b2b)))))
(br 101
(br 148
(br 110
(k 8 5 12 0x11916692aac26d061ca571093891546212289c48eab55675146a58891fc15ca5d9deaa0d0e365352512f9294d496a2a927a28c9ec963e12e115467f2ed0c4f67e263533f898d4e5e1467fa1c9e1223aa31fe3dacc3f87f2eaa61e14e8b286a31464bc97c6d334bc3e328128622a955592553860a2454a0c4e845449fd460eb190c62332f23325aec541f49d1129bced464954d99c3d36b1058a8c5365f4b0a3979634325e2c5ea2ccd31b7f89b07b3f8692ed0c97aa4147433f8711ad531f28650dea50c278fe22c7f2fa049885f3faa69b27848b326251a6c2c66a4d5365115d9791759116588b13f88b1627f2eaa61e99)
(br 140
(k 8 5 13 0x58a452509925c35c9435a2d02f5097cfd12608a1928a94c89724a4c9a49796691284bb3d0c3278a930450d164a2a4a1952f5103358872b2a19ee7ee54c80878fa8eba07b53a2c8e14e5f54cc42454e43cfc53587252869584591445aa41bc5f81a9c116a9819ae9af540ab4a998212e81a684592e23d741ed168156858a973f11249c6b40d34ce0a7535028b030d1651a055a43c6ba6a2443d12b325e40cde35a5d531d)
(br 86
(k 7 5 11 0x11f0ff8dbd47a8f51672147edb051ea1ed0f1511d8f9314541edea8ea0a12ac98a9643951d81c7ce3270872e8593a93124a754ca6c4f516206974c822e06a71fe40d4e0866751a24b340845cc449d12225871d09b09e8b61c54eaa9)
(br 146
(k 7 5 13 0x284589745998218295589f428d2a0b295338a130c4aac4fa1f428ceaa1264a687b4eac66a28c991022652a50cf44250258851a547fa12b3106990a38aac5ea50a74619092921752b15589f6867f0d21fe3f8b36910f2cd342752a1f692c10524b27d61c5562534c1175324748e8b13ecdc9892e5d50a6c50a3a1627f284ba0574dac43a87555881a9d029709740accfaa9)
(br 122
(k 8 5 12 0x46c7f9524fe4f1d20a166572c63642458a7e7d2125898c4fe867f938b14d97446d3a2573129681cfe3a71026d2a695b482ada714e8619c4339a4811fe204e2a98ee2449e360df1b549099f91b09549e37312e884db4828978d9fc41445c249e1ec3bd9d5e28f433fc9d3a99127456921161c4849f52e6f549091531507d2a62a911521bc66895893d3fc50d5e30d517fc6c25ce229cb309e89112973ec2502174588b1a18c37fc6d334d)
(k 8 5 11 0x3044a9522cdff2b20a182b18a905162aec553a50d2484893c767e525662cd322644d90f3dc15496091f4d48fc0c18d660fe50e579312b84a7583051825493f1ca33b04a5d364f1d4482ea7e60c9c0ba8730b2b60c15433d1433060a3054312760b94ba1038910f41502711434094364b053a156a90a94ceaf518e95713d9a93d3da869d0c354c754212461c3c30ca0de4c1abc1443cfe8a89ecd48ad0e0a9d0a3388a6a9c23e711ea8cce40c998c3b6a9a674d88154c751331))))))
(br 130
(br 49
(br 68
(k 7 5 11 0x34a8c4266a9923e4acef10f1f1bcb68d0a79b9090c33f97299212852688e9244c9fc29ce229e9a5b469444a9377aa6228c491467726842cd451cec29d6621c98df5471d0d243d1b51b0cda22b3b46c774699c2067a7a99226c6932437aad0a7d10610b1f3d89dc9d1b618a321c8da3e99a08811217aa62c336864a14fa3d47f89ba8ddf151729ec7d1b43)
(k 8 5 11 0x4844f66b1f28e14192a6eaf60851a0429d46c914140a669b2724216186c9d25609318acec50461d5e7a30676524598aa994694726e15eb9a0b05159383ac343aa84869dc2ccc14a861acd433d9ac6c43a9a4f44684310e9b9e984469d5821929513743a4eb98a87f08d8acd5672b0b94c8b93a8f50837ad34da20498a6440898985321eca764a541ca774c8438fe4d4aae41ed3223f5f0fe83348c11668fa644c9273ac24da2623d9d4baa19e8a710e10e4153acc4392b153e87aa92691313d4fe4c4f524a64495661bd31182754cae51b43))
(br 38
(k 8 5 12 0x21289a1c9ca294505b46d05131f09922a87067939c47f5188d10e7f59cac90a4e0a2994d90f304a2a6ab395c348d8a6d064e28649d669990bd48a8879a61228363a69665668620651b044184ea6c2ba8d8210e7f172348b92ea3567438f8b930c44973151327ac24618f60ba324f661d2caea3d0e4e24e8d264c907d4492b16695a35275cd06373d056e6a9e9a542243791217aa13434cc942744ae1a8d5c89d6492113593a42514c8ad2da569865103499d062651a12b30d46673fb044f5422759227443cfe514c9eeae0d29d0953f8ad4ea664b31)
(k 8 5 14 0x2762e44d9be6e13a3abbe4ec312a27495608950f69d98b243f95a0713dc843fc7d3a9914e4d87f11b2b8a8234ce20cea20cfea313a9b60d5c3d48b15a3ea75924ac4ad4655895c351b275c89ac9c1ed3b214cd345091f5c85c92a8d0f69d4cc943be6e09bab4a143a8c2a22e682a39ed0c276ad2873d51c544d4e252d353f8ad29629c4091a7d2dcf686b38f8f52548d061425ea9726c28cc38aa2c509151333d56a1a10940abdea7b23e14715286b312aef9e8b926c254f64cd861a7f9384543da742f9427f2dacc8e941608871fc3facd3a1571f23e1d52eef12e7f9e8ad10e3fae62aa39587d26a9ea84254fe2b53a14309a1a644382d88d47e967f59ae64a0fea307f4ca6c2ac8d51893ae587150d62968d3facc508a18483ea741c47f59a55922547a92b38d344953ab34c9ec6f6b)))
(br 142
(br 84
(k 8 5 13 0x11610add50912810834d88510a8951ac43d62a40d128d22a1c47d4b81c61e53a5c3752e458e46e95a1ba971f8209b4c6894087f0ce2e4fe371ea112c3338d73f04dcb2f58a91263468496068d1338788943cce41a8c4492f31a6d634d11a58a664fc3f84f6aa8144cc5862c46e912635188d1123d562a32622c48d4c65e4be7ec38acec4bdea19d1a1f52e4649b1471510620d2add5883195c97063589bd12ab1421ff374d93712f8cd344dd0ab0919a698c959372574d9e8a708b5395333d36333f448c32b44dd864dd5b551463ed873d8a88d0e24498c50851c3c8fc0d1220c4f2bb1561837a2557550ba454e226d5a54cc397a4b3f989192072515a50cf43e912509562b49ba8429b19409567110d5422556425062a7192132561828e5f1ae334d81cfd2e75)
(br 140
(k 7 5 10 0xa11ba10ea325d8275182b11ba136dd14e9755cbc1472b428ad29e9fc0e7a0e53d46827f034ba045193f818ecea0fe9b0b28d58d34448b1608609ba7521eab109734ce6e554aa98675166a71ba59aae9625cab1375192e75127519377fd36a62ef3310e55d2c61966958ffa9d367e67)
(br 68
(k 8 5 11 0xc310a7f2069b10e43e9a1ff536193581cfc43d664c49ea349ecbc77a4e97c249ba370f519574fe066324209761cec28cda9aa1cfe2ac4dcdab11d53609e8721e7f1572f12e3fe564864e1fc8d1d536234f5242425033d77d367e28c458c9368a3326433d0c936abaf50fb4dd464dd36c11625093628d5685319f44ec51ac451a1cfe1d47aac53643c4cd36750b687266939de212814849990e7a3fe574d9f91b098c3d869b102a71de11f64cee1e4ac8f8588eb6177cdc9ba9b0f8a9774d45866eef7da8cc667)
(br 92
(k 7 5 9 0xa31467521ec312ac91156189555c9c21d664253a1378a93759a1c438871f52aab3486d2141b53a8b2ac574aecdd4698a7e873abbc598d61ad562bd1513322b4b3faced618c569ac59a748a8673aaae7e8d)
(k 8 5 12 0xb3031a14ef40bd42c536dd083204c60ea81d550ea110a46851ac66e9f84e8a131cd4ef26c8d3a8ef09b6eb044d93146e6a2aa4ecd606a143e0c598c2275de93842bd4dd58aac07592cd50e04ad824967e9d12b609259f9d66a8750860c3445556952856224b4f1f6a6cf42cd0e16651dc64b2b27e5593f53e9a49499cf65f2724a49c25d0f3359895c9412eab4acf67eef40c244a8c312eb377881966959a843830bbd2eb30e2a35583f93aef25e40dea29d5b27a6851c54ef13b0d1dead0da428ef5687124ea722a874685910ead4ed34275de0c221e7e9738aaeb2304468c67713a651c4234979f9def523e4391f9384ba75dead1664f527559151069701dcc70f3fa8e769533849e9a18c1c61ab346a9c558104ef55cf5669515a3d9829d27a7a87f12795c2503aa887cf4f59fa5cfac9)))))
(br 154
(br 76
(k 8 5 12 0x11a1d46d9ec6453612588972cd524f4a92067f236848af9bac52a0978487b3fcf543250a98781ee970f21f3f9889716259a4459a5699d64458fe58aa426ca3137433a826e8ba19a5121073f58bfc25e620d687458914f44f5226b266b784da46867508ba1a24d21161d523812b31f3d89149563038cb74276976192b3edba598579ecdd2cc7f0ca6eac4c62746ea6c8faced61fc4bcac9b109a89c426cca2c52a26cb21fc4acfe9d38dac598a0a8cfe0eea35898ca30d)
(k 8 5 12 0x1672b38c3426e1a1f5824343883f9367d609a4c74907f59881a5cb34552aa91823066209b77a1ec153692890ab428750b38a859c54d6434ea91388712e234c5419ce22ae7e1a4c70f44c645593b31854912a312bac844a8c9b9dd0c26cbb216e91b09d6ea9b0f093a6cfa43dbaa907515f24e674dcfd3aa6c264a24485115418c1534fe0ee9121e953183eb04234c618cfac34dd244893a4bd3329ac34da5709868911124683d92265a68137452cd361a0aa9b245ba7513648844a8c339129b3691a0b2164f74d11ac18684da243ba45ba63112495baab8cac431863488636088d21e2769d9fb06622344eb046093b49143378fe4ed833d4a84ad628d161589334c54e9108d21cda1450f3da744c67a4c4b19589512a632c6c24911a144a99fc3fc54b14a8ef1470f12e46861d550f3b4eb04097469672b8a9c61ac9))
(br 127
(k 8 5 11 0x4fd63211122251658c648487f22c989d454e6e50e567b1094289b28ceb2f8c898a8b09a08266b34558b742bb43988a6a25ea4f48dcc4989ea5354e4ed2a8d2762b66211b4d1fdeaa90a34ee5e4ee3e564aecee634364854cdc11a859dbd4449ba4fd571958c5457cfe4c43691a7f54937a18ab2541f69a57d6653aa40de954693d236548a34aa348db74fe11ba19fd3a99a09092ac468dd51cec4693646e860fadd54d056325)
(br 100
(k 6 5 9 0x1434c53d0ab07d1d49a0ea4d41a5dde1d4c113d26a5c25d867b93c344195d06d7ad36862542b547592bb4315d4c686754693d10a214da46bd430cde117313aab55315)
(k 8 5 12 0xb930c4eca6cf4f5448af2ad7230ca6a9c8954c545ca3e25c18e926177c344fc897a8b1946dd13154c961e4c4b98b89d6864fea7191339e8459ed1222632f5172374f65484595333358ef4ec96122740df3d2693a5186854c942267a4e854c7dbb0908f9451a09a51051b049728985df0da0a64029cf65f93d3612146a9147196e854a8b0f0429b4a93d49f8a9a183dd0e927da6c264a2ac42cec84837cec5197c8d54d3450c894d86f20d52dd0fa46a13252b2565ba13f41b755620c9b136910a1a26126d054c95ea8da6c662a21251e32850998c8834db74469090ee11a7726e7d4db05df41048dccc630c559443d8ef1bca29b4c84944197d46ef24aa4a6e1228c246ab592aa758cd361ab1)))))))
(br 96
(br 140
(br 148
(k 7 5 11 0x409f45355f87a1c454fa1bc8ab750222562971629b22a9f09ad4d51518a1acca2a3aa37fc7c4f93da18589373f8e8a514b430973a93f8e9627d92c0c294e237532264fe19428c76ad408a31ba9923ab10dd4c96343448810c644a6c388de52a5cfaaf28a4c94a0a53ecbe3aa1)
(k 8 5 13 0xa2b7457a3615e8dd762a2ba7d375635922a4fd1f24e6e8469035d8aabe8692b844b877ac4c613eb14293f27f258188d0fab124aa557d344dc28e871f6e852c0e4aff1ba4546eac49ea66b22b35513e850a4d4d4615d8a84d9f6464f31abe9a24a9b13e235372b0dd848a9bee7a7b0b1a689f6ea144dc7c4554643c43cf6dd1baaec56b223493c950910226c408d6bb15a1abdc32f10310361a6c10e753d8ff81a8cfa0eb090af31d6414675249f481a251a16d40cc6890c68190d5550341a5c374ea9f0ee234246ef3eabc15cfb0331a6d6221a24ab181a0c818750eb03419c41d63e2c6067d5290f0dd32d9487c7c418836e8b120e4b034c95d1434267a9950cd4146752c60670851abe5e25f5326e0c67d95dcc5290d9389b27c3183a9f4f6979fc0e9b1d))
(br 134
(br 151
(k 7 5 9 0x9f18c24f4d3e8a4c9e7649ca0d253ec315e14a63388631f6af1928acee4e1413eac44cc7dde0c63eabc264f71f46a8c408a5429353187d0c9b0c9e7613aa54ca0c5888929ab1a491f18647ca69dd63492888515f09089b883ed352758d24c624f3b1471f0699d9378f99d329b)
(k 8 5 13 0x6308711258d3667090c61f49f13ea78a395a9430d4a2ccaf31a35735115e18c4f82fc267b03a691b2de57a36c99dc9c23f454a8988d29b0aa953383489da769b27649031671f0feef28a47e7a2350398c9d7224ec91728d05f40d46630999388fa8eae1276192b1fd473b3199d13051364e833a6cfa1464d81ddde9b319f44e8ada8c4dcc69b3e9a5620e2870a23e92b8a93a8d04d98c939367da4ac6124ac4ed1f2d88d3492711a2769db0c6c7647cce8313b819032cc3fa8ca21dcce40e369510e4a88dced3a27495c6d2e7d6491f26cdd25451909212ef4d9642ce56254c99d8a32963e674c8b1162672764ed92871360b1b68fb1ba48b105f51b2451887a8eae671467d9d91b146c91467d8198d1335))
(br 146
(br 148
(k 8 5 13 0x42481d34187091a53b0513a3948192f8f95e81518814bc3bb0d2e7511f4e8daa5083508579430f6e8a13e8a529ec30ea3fe569f38cd42643e93277a784cabc8ea86561c4a123e27cee4a9429d04b9a53187b7443d867d9a84b8dd2c61282d3c2655e425433d22a5089912ab157d1c534b336852a5cfa11c4d15ca6acd3a77a19fc3e94a0716e95b854f856a2b3b15aaf4b88eabd2ae113234884a655e47c4dec627d35a59448fd0e0627d421a41c606509850e09e9927c81ac5060e27b132af132a10e241542693f89aa94b12061adca9a9422c692693e8951c4b10fa13e958291d5892426a9d388529b54210f9ad24fa690a1369096ea64ee9b)
(br 76
(k 7 5 9 0x3bcb3090aa27d358491a9509d4681b546772bcfeb912e3fcaf13621e6b1f8188fa626d15e4c4fe9515e3a8691dd3ab98294d135518b9a69d4b11729d84d0c30dc22cd722e60a13d43a6c9aace12256764249ba54a0ae48489d82acc4688d82897cf4b184a6e3e67)
(k 8 5 13 0x6e83b8fea326a4569a9b3eac45883ba5dba30d2f56b844bcfa1f5620fa8d0fb039a821536dd709a40e250cd50e1f4a10a161c9cea29a9aa74a113a0ff3f2069d4fa560a27c21e3a21dba9b12e519f48e81b67a514fa55c215f4d29a710da4e92b050af9e91f20a97a7f854f87d1fd2e1f4af51b850227426a9da1d3ca18ee9b25e408519d66a7d12e146a4944fe954689d13b1d09a8693fa754640c81d345195e47e5eef4d9f563090875193e28c9f3489f938a30c2a74fe1467f4aa7c5989da75874382843a8c8f820a7f59877519452a9f7092f30ce108f90341a8c4fa1c826d529031030fe770a6529aca29f23e1452a1dd3ab30be3490920a4131abd1ab9)))
(br 142
(br 77
(k 6 5 9 0x4193b310d6dd20a7094221c6b6ec242bc84cadba2bb6d508e11ac6e9a6632918e388671bd0640c6d6e89515f31469628910338a122bcb144d344492b22487a853d14a30dc33194895376132f)
(k 8 5 13 0x20431a342348f99d069d2521f5033192941a8c40e4e40d1a3852f848829fc4f92f26aa395cec829c23865f1f6490332652951ca5044fd0e40cc6c99a83f9298fa8c518a39dcd4ce166518ee112a381b243ba0638ca423546102a33b99d2b31087648af47c519294a8c946c548fc0e4e25c98a1e4ad444acf46103ba8d2a9d12a2069508a71126632970ab442566206af4b84acf52b12b2712b20ce3292069a89ad5cff594f89e9d52b11f40c9c127249dcaf38ca42bc57aa7279490f40cc68951b743e93e27cea4c451cad4a47cab9fe46e8f2b15e2489f34cc44552b3d4689f2066d13ee512f46a564e15eb321c59a7443a8c25503aaa7e9f70ae48fa561728798a7a4ae364f475256a53e83fcfe25cc64f5312571b43d65099a92b4be4ea1))
(br 138
(br 164
(k 7 5 9 0x5745cbbc1053f23e715688d2565063f434ab249f8af3187f26cae9d44dcfc51936636eac46ea56a68dd1ba75a1864a8c51b76d6236771467d15e2c4fa9ea5428cfaa1b74c73513ea18b34ac4fc6c56d0e6229afb3e8206821f56289578a188d9dcfe12f434db74d329)
(br 143
(k 7 5 12 0x15a9b14a294389ec4bd73594f8accf537231de25edd9181a51a8925f314da0c569364e83867a7b21c9ea6c9da0856d449aaab1b4f951172ac82e4d36b57e864d44a9fd0e0b9a8a55c33d10e8dcc51ab31725888da5f3125f3d648b94c43483da549a4fcf60a276295735d08913e958287d19284a551b3d3768211255d3a11a959eb266aa3)
(k 8 5 14 0x64acc569ba9f08d849129b09f9ea524bc64ab33d15151ae6561069f09f4be56a31292873512f959dd629b6e8af95da0a8cc32824a53e2e6b31b0a326cce95cbc25dfeaf8972b35d97d0c2054613a673766a0a31129b33d765e57444cd5598d93504f52e63648a35cd76866998cec4a931468779dc469f51226a772533726e0c64b82a6a376532b131a0a761127b9bc6c1dc9b988e10fa5c9a6572f3082064f3d2373102e49582d5e1e7dcacfe4a5271359ba631b09ad1d1a4a494984828dd94d653f2b598dd2e4949727d08d5c8b14bdbb2b09a4d45cb865e324b931cf6462624155a811058482ccfeb912748ecf0946962951ba449414c4ad648a09fd735d12a225de1128d989bb35095569356eca686af)))
(br 130
(k 8 5 13 0x1439584e857a35131f11f4e8255662bd128db6cae82b9095a18acabc2555e9fd0e4627c26c34a6aa387cec9487f4251a4a55a3949f0424c6953fa357211b1b109469df4344abc3f90e55cf646d3ea19587526c2e53e83172a31c243e12448e143d73410fe4dd5e11223573411375790e12a5cd2cff6b24f29598892e5471b14219c43d44204ae1fcf6952743fa856650459b94408d2ef05744a35462841c341a888d9da5537438fcf427aa19a89ab0e964f47b26a8d9583f92921d4c9a8a1ac8aca8537032563bc44a36a6254ef1136d2289b56a8e3e274ad1737913561871234bba6a9b8f99e460891fd46af08957c9c3bcce84c8e9a2649512eaf1474bc0c3bd422964dab4a5578af84c8e8731)
(k 7 5 11 0xe1146750a356d0c286959889515a9f1275693551c7e071b01f513359e83b95ee156c3c70898a852e0953fc7d66132a10fa772cc4cabc0ee71519314c84a912af58cd45783da1caf51b8495897cc532107550f6a694d4be5677246af58a6e1edd11f9e898c8e9a47c8fa7426d149995e20e3f3d7087f13e7503fa652aaf12a2cd3e9785514681a1c7e5309)))))))
(br 86
(br 148
(k 8 5 12 0x50d441ea87132b3a790fa9c64244459c50e23b0f3b91d50b847a8a993b03097309fef570891a7c2a53f1553c8acc482c7e4ec90f54c90f7083fdeb191ea21ee18eadb3138898a0a8aa7d0fa4b0c8c8f5648671dc8f9c2ab22a4542a62af52ca3ec951854cc43d9fef52328a8a9c754337525872f045a861e3763220a9f09f2bd327b91891a7c4d9ee0620640e3a812648d87b59850a8e1ee110e206878ea5ea95d87a89f27a047fa643688cbd4771d5329b27e1f61ee1132264812849e22c7fa868ea961c949f92547d3f3da0a27e7b4be2a45429d1629c53bfc4ac55033890354a044955e47dfe4c606996382bcf67fc6c15e3ec7edab2c142a4ae2a65f15648f5494224a6a65ea3d54b8dbfc4c922246f5244e3051362a4c97ac558743)
(br 142
(k 8 5 12 0x43eaadd2333f1528c90d2253f6490c7aa7a878a928577230af458670eb555583d53b86c9ca938592232918559c4ef1f28576a30ca8a8ef1128aced0a45451a244de2b3b385ea17d3b07b8cb8542c30e1508a8bd43a893cf69b034089fa04ce4640ea8b21d464f92328d2ae108190b3f2fa357221c0da8181da448cc32cca187d44598c34094225c8513f359768181cf4879869189b17c51a1c975089726293c7e067554c942347a87b586ba9715e9d0875195e81a9d9221cc30a943b75721873710a61c54558d6b315e6eae46e1313aaa44555215f1577ae442a0640d3b22aab938b377b26aa3d450966ef08d709de81ae43fd1a3fc6f818385028b50aa5771b)
(br 130
(k 8 5 12 0x2242ce3ebb23e20661ae67b272764ad37173495d864acca782fa65771f9eb8414671439314686f10e4a93a21ce27b648ff53c91a8490bd58603dabe562e63f15b58b923f1517225e434f9f861c8d3f08b43890a64f71f1233785cd2437951b591545cf63e8d22a2363eef5dd0c26e460f6e10b659a3576085a1a85860de8190e8d09b91b1c2693a3385da868608b36a85c221c4fe466b1de9d7ab0d3214e29851439d438427cb627ca7214be8d9fc8d7325)
(k 8 5 13 0x24a4d12591abc434134cf1944861c650d5dbd450e4a2a6422868924abb8c92127e49576a991c0c2467faee360997aaec10ea92ba995da8653443aa44fae5bb0309d5c92f6ec3e4215f43262147436ebfc508c3879ea2edbb2f8c8c315f2323246d662aca315651a1572ff0c30a6a15864f978a4942c30fa50a3ebb91c3e4ae1123112ff8d85348d5193b61c9c4b986ef8693148c3d91a0f63ba34a4d963e3d51f9f91f1eb317fd0c3d51fa18531ac7718686861dc50db59d51a27b1f4c4458d6f554cbe2ac9))))
(br 141
(br 76
(br 110
(k 5 5 8 0x8fbfc59a87252322140ea6786aacaf97d34598af81a1b41)
(k 8 5 12 0x2545d94247d435cc845082ea473d81c645784d234c33481b4d22246746aed2a23e91b84c350842acca114b5715d275210be338831765fb4cf5671f5cc144a8a51feb30ff32a62958f8a1919529c495819051c33d508819c47fa85863fc4ac9ca69fe9d859d063e67057a3eb311f4ea960a7fd0d732512a5289f32a422be4649ca1a7492d36524c490a4a9d166254c24489588398b853b5d08352c94b268612e495425a52511b3141aedc33d09e975864947b2622e8599351a835d88cdb5134d7f827e4e09a832469570cf44f4a6c944953d59c7dc2bb24a27e6e2867a1067f252ffa1b0e0af5047cef2f5292717735598c317230c59ae67b270c647d463d64f2f2060a544c0d93352881952e52a7a4a887b0cc944cec5d8acb25671f022477a6cee1e106ab282a324eb38fc1429b277a92723ea35c97629af561cbccf0d))
(br 66
(br 100
(k 7 5 11 0x4be2a22a57cae3ab90abaad127f848c7c0daa3349227f08913f4948a542bd2f95ae62a47c47d13350fa106a327e2a28757959fe0b3d167186633f89bb84812a29540c4cd4da8bfe3a4dcb311a2367a830b5cf63a95046aa33d41d6457d262af5)
(k 8 5 12 0x4951522b05103308ef3aa464ae2b1d22a456aa22b553aa0aa721e1fea218e0ab31ba599574ae2a18d122bc8abbc4ae2a44aa4ea1f4b38288ec544ad418ab744ae2a951adc2ab0af3194320c1fcc6af0c6ab8a87f95ea71052683fe2aa9319fd668d11a828a91528d8a895c547f953251573ba69252824bcb387c85ba3742cdde890ef251663beaf2b8e8879fc55cec81c9c9ba76ef41419d06538632765f51cbe1aa514d7093d22a2ce1e5313e589955218c87a8c3ba948a8909dd4a755c94926b03206ff4563248c49491cf5531d23a24aa92269aff2321fd52598a547512a4c545369227b4344c15ea40c7ac544089f8ad24a6a0629af597c6440d4ab906741a3a1d45998e0a0fe530ff155187aa0c711667f52a261ac3))
(br 92
(k 8 5 13 0x11510d8fcbc6e85863e4ed762a3752192a1b4110d938ffa1d34a6a1ac921e4f63240c97c65ba2626ed04a10c3918afa0c3e4a1ba929dc1fd2aaf8ab847095290a2a86886c9c5db84ee27c9d97d2503aa7cbf2738606262184e1598229d5ba875084de2a4deaa9f0ea44aad5f1d15e2ec9f5989f5283fabca19588930c1fe63929374563e870779296149472915ae9254ed063ea5a184fa543f93e5913e8ac7e4f05)
(br 100
(k 8 5 11 0x98a3427681cd63a7107144929819318fa54818a72549da9a47e568d2492b11f318b30cf3752a24e24c447d2aa48fe98d844fa9e29f3757d34559052c34d819159d88aa7e3e7193c3420d024a52a0b31d4c51a03fc7506a5256c223450cfe2624d46a0c9393d45529a1a54ba11a2345d3fa0c18d27195024c4b146a9c14eff46a269a48c4483d91aa7a6bfc7f8e197897d463e0fe831669b151524a8952c87f2664ad52ff21c74a6a0a534cf0d103a6ca4e2f5)
(br 97
(k 7 5 10 0x414a7cec7f8a7032060f74d456930d22a53cff81c64266977f8614f89f48ca61fc82a52ffa1bd443d6243e6e25ef514197a1f492484761a0d24311a34cd662415ea531ff4338a2423a7123a94c95fe43e463844a61e4ec947085354c7662a1)
(k 8 5 12 0x33c7c9bd0c474d2ef23e1bb0f40d1f94c641de83468ff3bc9da9325092468ffbac64fa40c3bcef2507d4ee1e81b75021ff2521e771ff031de1073b7fbd4e2e11038c89d7a8e147cf57791a3bc770597aa34fab11fe23e1571f106f57f99d1a1f47fc0c294a0c54fa6ec7c8f93d4ecab7fbd50ea90a99287fcf47fc95c20989de1ee1262ef8e90f828e14a487c8c385296e9298ea5d62a120a08d7abfd0f1eaefa6894c7d0f2630d21e43e6a3d5df1d10f46c1481a0a4dd6252d84374c6778ff81853bfc86bbdeb4d2490322af522a8691546d048f8f56eca440d1a0ce8d3483baad2921e7fcec434bf0352cd42f8ee3fe063fcef7ac74e289))))))
(br 146
(br 76
(br 92
(k 6 5 8 0x43d0d15f4d0a62065326ea393c1482986598bb2573f13b214367627428dba2bb0591891c15673d8f99cb292f84a0648d4f246236af2b0754689d529de0b43)
(k 8 5 14 0x52cbc1c54a9b86cec38838d3553030fb9790977822e526d4f83b9ed6246412382a94da1f3f882c8c3da75664bcff27e979fe8d0719f87b2c44ba765f092ba7f87fa76870541bd4276974867aa11ba23487a0b233383ecf703a183d9c498b74ea30c818ee2bc5287b2632936c0e9a19e1a712062470398b74fe13f1f21e4167b232522364648cb13dc0d2a424b1212c350845d0c7fa3e6710a47cce7b0714f8871fcce4c48ba1b7506c7084c8c82a8242646b38f8439213bd063bd2b051234188d4ac25ea0a39192384c7c48e12f511a17d2b035484fe46f509d94a471f2129588fa773d5088f9ec45a843d90e9515d2748d8fa0deb051653d6ee1ed054f54227a5f4ac0e86bb))
(br 92
(k 7 5 11 0x43d760a1aedc5662a662870bb91aac4c50e2be9a40e3293843aec14cd2a7cc552750ff8c86e9d443aee1e30caf13ea0a573b8ab841d4ee386461c33d12b3fa7d670511d9583fb0cee22c8322a6521a1f67f95a1495890c15c214d90c1686779d893d0454849d3b4120cff4f28b198188a91d45aa44164e7713154a8213b4182d3e3ea5)
(k 8 5 11 0x690f594a943fdea8728443c7a8ff43d42e1212ef41ac407d879dc7f87d87a85c216309414376932b7792329a7d2528e91d59a46a140e328121e7788abbcd240ce12469596c25ddf430f58f99e123bd038ca34468a52f88f9ea8d33823491c74831f1ba1a4179ff5736c0c368388faa58e881c74d247d1af543aa43bc7f388ff1ea8d09d3289d7a9fd6227a750751a48795ce22c4a50da697a9fd5241470923829a48287797723348ec9aa9a2a31d16240d35ea0feb181c640ff3da08875250a2345262b4d475ea1d4318752fa944fc8e06a922a4549f7aa8e4545da047fac4ef293e9350db290ea54c744765f5b1298793a8ecc438612415de27a8587c8d42c3)))
(br 76
(k 8 5 11 0x4f420d36dd0ef418a927e4ed0d863854d1368927a0c6afa6ae5bb0910f9e8b12127fa35ea20c4d63e8927a43d5eb96ec64618855183bb0d3656430d12850630bea377864cce6b1f12a61bd41c5462b7273d5860a344bbd4a25c23e615ca8cc67709f1dc3bbd5869b2893526c378772ec2243e9b778a514a9e9369193cec146efa0a6a4d4a36e855ccc9da8aa30a377a328326d4b1f1de2264e282ef2962269b1961bd4cf0d)
(br 92
(k 7 5 10 0x2bd175514217d0ac304496e3e2255e2bcef42aac9d88511271559a4374338ef1d8786ea16321dc45abc61a162ae123a86895c55c2c921a3751d10b15436761524cd571d2ba47455a0ce242c54a08ef42c363ea5)
(k 8 5 14 0x1c4851ea7b08b1edea671627724e8a87ba48818c8ef22ae11c29d2763bcee1a4a9234beb17a9f42122c66aa0c36924c51511a93c36762341ed62152546334d528fc22e32456828e9093498c5269a474e3297aa244a6121f43fd2e710c64c5fe2427d3d97e3aa125607d40b861e1ee1a1531d02c9c663150dd12b6ec3dc2779d931464375198ec246ec34236125d1de548476323be1a895283be1a8958d84779231298c9a44ee3a5293b4698c2545eab33869294476a2475de813b90d2f9c63e25698c7454a320a98eb8495cd5bb0f27a948a90dd95ca63b0950aec26b1d388714f47089d9da524a44ecee631d4a820ea2a904084336a9ca195d36a0e9a20d4142855d74e214d53aa4cb1511a4a54f097a94d1d44ecaf3d457c264e47c4c4a5448afa69d416cee20d4aab9a9c61ac9))))))))))
(br 93
(br 76
(br 122
(br 143
(br 70
(k 7 5 9 0x91c24a586d27aa0a256f0521a40dc3390a1a560a20a6f598ff98c6c5b9750b7baa261a112471de72df477c36822b456c649d96e0fe632695689a2839ac29513f77956899ec449e86b2971710ea3d0cf612a56c45d620b1b1ec2784d35a1d6725)
(k 8 5 13 0x2747596e0ef2dd3a46cda693790517c349c445d6e27517909cd468913728e0638491a8643606b7a08b2a545ba240cab3708891529581cf470a74d22220da959e888ca55aa973a1c548e156dfe0d2e11d3411131199929236e1819111b47494a27b11449a6868b20a416624449fc14116a6ff59a463bd431538d905445deb32e8ef3853a45d6d12358c644ee2258911a0bbe1a8309f8e72582850dcf3f48e22272952072320a46ca0a0ca0a2662255039193440d7e6d9e873ce44e622ef1ce39682a527a3968288a3323869fc4a845a74e24448193f28b3788ab4919394de230d8c92124a6d0e6ad07145a75c27b))
(br 148
(k 8 5 11 0x2830310391adc45c9fa2f4341d349f86f889fe4849fd0e060f66f0fe8cbfc0ff5f6187f3dc0e9a6d1ca22c7b17f7d818819c56e9d048cdf4388838b9e2e46cc3187197f80e2c38c93f1b6868b18637a1c3789fd0e327b81ab4618999be222861169737c86061bc37a074317e3f8759c4df3309d598a561871254389ec7f186833085d30d474b8b8509c48ba0c95146147310a195d35ce0f6972b4243574ba968361bfc25d31349ce39d17287473dafc518389069761841b0cb30de2a5074d8bd3e36fd)
(br 158
(k 7 5 13 0x889fc4fc6f42622890576673b0891128bad9339fc8414d779fa893383f8f6b19fcae22ff09713970bfe43031314193f27ee18281121fd2b05a1cfc2227f99afdce53420e9afd0fd5089f9ed66284bf9284e96297121bb84956f2f966a6b3152236ff3141b85fe43446898d4d064c6b211a8311689a6bfc598b34a8551566f425131177c6c5b925a1a9e86820dc2afd6441aa60723)
(k 8 5 13 0x4ec94b18b19dc64a6845cddfe144225fefd113432769d90c0c496322127f77cac236624ac448f7217e8fd27e7ec664a42490afc41c0e87170b78c90592841c947b2f892c1486b9412a894951a86c24ff2320a48e061c47b13a8c9fa83166a58e14ecb0c9506872723d962162a9928a99597dfe0d23dacc1ee721ee2e835f92310d41c84a6841c65fe829058688361ce4419051068d9f9059188da6c94ff1b12114d77a1b1b9d84ea8c1632546d1a4ec250d9192522c1161c6ba2c65721167310b346963257093149498a269b1b7f846a1c50421d3aa390a32fd03fbbe9a708c3166fd90c6e2e0977f90d37a3437831afc953091926f1b29f25b2a1c1fe9726a2c3f5422bf234a9fc7287f4a87f1566f7e9378c845a4317a1a262333))))
(br 134
(br 115
(k 7 5 12 0xad5042b6961bc59cee63170a5d36722fe6e0ad2feae4de2f4d98c6c2cd7e2af592ce98967172365cd061f2b16e1d27b2245c9d2ad0b956d6428d6f4187c8c17cacbf65e7797e4ac0a71bb7a24bf3fd1c1731b8785cc6d233f93112a3fc8d6e29b317e93b0de848a34b8652e426d06631b77cf482945156b9888a313b44a94b0a4a88c8cfe0cea50e6222893fc8d6e0cea31123fa943290944acddf1f)
(k 8 5 14 0xb31de5bd045fc945468a2427f1ed4a49567052664cea613944bbeb6272a310f337592b4945c939566571b59cd49a935389194d4f6106b74d5624d49ad5e825064b2326a848b74d477c6d4a91cbc92837889a6cf63617f3b4ce2e5441626f75c5c5c858cf5df1ba7877acd231ec12271254c21d68dae51212a389841cd728da248a48c75cd4f74122e75ac63e1634d5135b48e5e2544ac7c22f354491f23f1374843c7c30d07178cd142ac8b8f91717f4d1138fc8cfe4cd5b2c6b31332ce3eeb9a92b48c468f6eb8c833a2c619fc4588b469bddeb91064593348c9a9deb38da449b111238788d0fe58c8e3e46d337e82e67b5947c918b999959122bf2a7339bc46322831b2474f43ca693a1470924a9da7ccc1fe3347172528758d8b72b2754ec7e6b03))
(br 126
(br 140
(k 7 5 11 0x1940caa53ad532922461861a962e27a9dcc65e1bd311fe45eca3acb3b896441a760ca3fe6f3129ac32a87f24a38b1d4a8194a841124693161bfc489873da689b9bc879332c8b71ecde8b28f1b94c0c3acd22367148855089cbd29759a58e1120e22aa04f74d143206a20a98993666eb2ccdf11)
(br 152
(k 8 5 12 0xe913d7499443e5221f1b9aa54255292a27fa52758d88712b5d18951cd61e46d33416268904a89ed365e2fca6cbd3b21d444157e8b898c30fe3dafc97a2e1e2052f2873b0c37f93d97d349ecd4a58ba276c34bc59afe1f298da8412a51256566ba4311a8b878a986f3089bd74ab448959ed04908b222c99a8d3d50d348794d146a9a04a93895743cbf9285d4aca636e71051435697e750ff50e8e8929a9acf41edff1316e2fd339491a21e7b0f458ad2533508b20dfe15aff40c4c9a8a39ec3da2492a0dfe4157f214e89d03dbfd064317f7f95328357899bcbf92b350955f95924a2755b577fca63703)
(k 8 5 13 0x1031c3214442a2e125672088d6c8bda6a28dcae6a2369790a8495895a85039a85f8acc0ef217d2a2754d95c3e5208b1fd4aa108952b9c50c4c948974889a9c4a1a8217f439a9954b0390ba44860644d424a49a929adc3d1312b46dcf6d06f949298888893b2b13b298791120b69899a5120d32146c8d86990a0c44cb211703908e7b4ab494a064451b7393743d1311640d3b21236416276934a24908a6c3ca6c6e562661ee6e8148626a14b88928495b9d673d1d646d3d3292a22cbf2cc56baca385fd0e2e97c4c45c3c59859ca4bf52c6c4149ac3ea22cc4a6d24d642a58dd5c898a530e368b9d73b5082362eb323615b1bb48a12ce7b6d236759a424271a0a95ce53cbf3ac94ad25501fcd3295fa960725)))
(br 146
(br 129
(k 8 5 11 0x12310e27e75ae51a584e511a9712e8b56c4443821d727146843ae53b350fe5888b328a29ca4ea1ca1a2d5a2c57f4d26e2969a254b11631915239cdb4d0da9aa757e50c73a1c9f9ec12e8b1ee9a1b47b39d0f4510e21c7ba1cc55b2926aa7837cd4b1328871fcb15f91a50cb9116bf4e93121c3ae867b56c7c46443ca68a17e3f8bf43cd57220c41865348e9a2aa6464d450c6446e1246e32bf084d369e9fd0d2e53ca7d34426be73cfcf73d)
(br 115
(k 7 5 12 0x4cd3f07b5699c9fae42e69a07b33ae51b513bca08953391a2b456d35df1b2465169a2cc8756a52146b775c3c468b31435095f59db41ed663583dacca669166a1ae67a2cc951299fd0c4abbe5623e31d0d7e2548fadc3dae55b050b34694d29aef328652374325c46ace7a13a8dd0d7f09)
(br 136
(k 7 5 13 0xe2e10d2950e119cf6b30eab9162286521c487881163298c87b70a84508eb87986b936d34998ef212909213da464d41945425660aa459034516640c24a2ced2150850c8c694252a1c2b3186254ce879b5733d2123d8e10a709598690d284cad2a3acb35ca34759414585496e45c3c2a4abd461f23618b325d1a22ee11451733d8c8b1a7f3d70bfc4f6327091648c59afc516a6eba8c3cf6ad)
(k 8 5 13 0x46a0c46a7a4f506530caa91631707113b314588dacd06bf1064f5722e4275724acd57f0515a908b310c7b0f6ad15a75cfc1667b5fc6c7e2873d06d70afc1027b70ab60a2fc59a7e87cf6121861c27b5fc6c5f8bf4f4aa2fe364f57246e430516e0b39a9ec899fd7f0fab84665e8b45c2fe7a45d87059da845489d919532542a4deb37f8e18489521f2328a84ace7a3843a54a22d3b531353d9673d5f8a911a46cf654c274f6b3a0bfc91a630556887c8c89ae43d972b30e21ed66532461525d598b34e9945c9523a46d08354ace7a4eafcd21539aafc54d7f0520a9090f9187b05f9b4f6e159cf40bee13dab5431f))))
(br 130
(br 158
(br 141
(k 8 5 12 0x256e726a44c8989dc4d1b69b69a48f87b2cd06206b7236270923e9b826a2491a0cfee90b497c1671f2c935c2ad0837f8c34587f9165f1163d9bc4586f17cf6bf708235b8e94ac1ee9b1329a3a50625e264d3fa845092b738891347f887acd232828943a34d24ac2da510e68d44a1c8791ab384a540ba5f0c69502ecfe574d3f86723e8b504a097491a9a2e9fc2ce3e8d9a82fe2226e5fcfe265ae3e7b23e20c6f7facdc2b9)
(k 8 5 12 0x50d168d12a50adc4d53f8189fa62b787861ade27290ef1cee987870bfc44bbc1eec63850f59c243fa1e2e4424f6a10b93dbfdc2425de1fe873f88cac254892e4a19f93f818e94449f94256d661f2310939cef2a2849de83a98952848911a21dc27b89877a77510b9488f61ee2695cfd6621e7b1c25bcfe461b41468977a7420ea681cfc2de0723748b71fca9ad68316e3d9069d083899ce2569508631a24a22b44d622895ca1c56abb23112224915c831cfc236267b56ace871f))
(k 7 5 10 0x3ac443d81d5c25f819cf4727e2562e2dce1a08ef90c7c39d5a1fca0b8473cae361cf1bb688da249d13fa0a42ad03dc84c622535242ad8ddb63eb91379a89d2b64621e56adc30d6f1313f56d0e52505350ff2995843cac9bafc8912277ab42ba89a0a763ee90670da8d2069d44a5611303275d22847384d30d3a29b0339d1a895b8e747ca1a543da0645d03a1b844690f45942738e78fadd5b31))
(k 7 5 9 0x9ec4c74c7ce71425553d8f95509dace373d70c8413536d35d22a4e156c44236227389d1673d8fc248989d8f93547e7a15ae9888a1a0c1a53a8923e9a8510ff43449434acf447e7a23eb712e3dd0e8aad9493548c5cd948d11a1298fa1c979f8b925c7b91ab63303))))))
(br 91
(br 68
(br 136
(br 143
(k 8 5 10 0x14128b530519cddf572a687a2c3a61a348a0c14ab937adc368a4cc872df3b43e3a45ca1ce4dd055d0687577ad4450deaab89da7a4568658bd5bb1b0a1c551a4f63a08b4914e33a5428c87a49d44f4ce54d43b7a1e454a09c666816ec248291722ea11cdea3d4ab2130520a7a9b67a2133d41414d52f54693b28248c14a091af5568778535089558bd4228ef28433a54d3096e850d37348ea43dc420cce54a2b3b1ba8c90f43aae3b3f)
(k 8 5 13 0x5486933c4c7aa2623686424f52664268641626a733c5c8dabe40c831ea0a16ecce275f8b9fc1ae1250d230ad3d963298ba3625286c6cff4f0ab9da7a55e4213b86cd41bb35a1c562e50d3755c2ad35aba6edd2125388ede6ae424a71ea29af5a4d5dbb3d122a18abd0c1d50673d8e6f158dbbc2a319b1a6604199d4edd8d86f2ac41aee615494f4df5b142dd8993d47477a3a12b139eb761248c246671b86cbc778252734890946d24095b0922ad91ba474a52186514891b84cf60a0a784cf4aaa67198e877a9c1fd02a16e8dd1ba6b1652c5bb290b19e87ba1b9c359372f82f9ee8622c4ecd246a0ddf1b16250e462c45089558b74ff177acfc48e9a2a50628dba454a988b9da4223b41246373d7788ad24236a334cf499a0ae91468eb766e1d71d376330f))
(br 130
(k 8 5 16 0x1fc98cfc4349ccc5de2627f26a2b58610639adf3146bbe925248ecc5421fe0610328cc48ea7e2347fa3d0deb1713d86826ea1ab4a25f9fc6c8b8adcc4a18cf373789ec0c468c39484e9467af59fc8c90874a866e2475b2474914a8eb9e1a48c236761ed431711a73944485cf1509d81839d2a517eca66247441c251b1ce469d2eb2364254630c61c8e06237094c5ce519ec3c4c5de8786f0ab2751aef236529d70fa487f1299bc3c8ea3629b1b9ecfe064743d9d7290de199179da0543130da4eca2434294a29ad8492123135684f4ce5108d7a828cf6c2492060bf033d83dc0ca891d8ad048655c94cfca6504488be7b27ee731ab6861547510da28e44fd311cd5a56e1a5127b6514a2534b2533fa1b9c4394e5181dc9b0d52d05d31f)
(br 142
(k 8 5 14 0x10630e9e55e5e2264f0a5a8917417794b13b570a093b3b338a7b762f398f9392721bcef8da348dac5ea139a599c77aa31b30c8f9d72373c3497899cdc9991541cc5de1fd19233338b91709d339a49991741a848b9193488ba04a950cbe26fd0a78b834d0dde1ad430ea53e470d7396f1ba48ec2374e34312a27b439fa47398fc2430863518a34e95b2b6a38b92328c9d758dd2664cd3551cc428e629d23246547171464c672eb3482aa744cd3a698f85191aadcc475c34236a33b851cc53d54bbc3f952234309a5464ee46957381fa0ca323656cf4519d4206723749cca4f6eb08361a671750c3c9494d17ce7a38838b93127aa912998840cc52a89a761e2b7438f84f2369d9c44e54d9e9397a89dce438d36324511350c9e0fe3ead094cc5135487b9c884aa69a272830e7408d33da197e7f03)
(br 148
(k 7 5 10 0x3a54d27439ceead424a69621fcaa1854a1543082d27a948dac4ee26aa511f4e9c4439164eba4d24e51f84b748f962f51739793329699943193d62e0838d9fe0609d5095d26645b74d3370773754a374d31912a4d53a1a495288e71cf1b54cc61efd)
(br 154
(k 7 5 10 0x38a731f8cb750313346dba3a450b766e0e78a99662fd077b0e763a48dcbc74d4c99941389d2778f88fa367529e29f4d3bc8c4bccec37391b0e30f2371f81c34294496e847ea2e90730cee740e1243d1739c3388324c6d4b4d86ac42adde739192761e424a507777944339478dcdc8185119e3e87186718688dcf4778eb0d077206a98dcc5fa8d)
(br 160
(k 8 5 12 0x47c87c54dd21e4ce361cf31226dd978899dca5bd62efd1ce1ec6b053389de1e40c226513bcbc339eb17458a790f73c8ea248c33a8d0321ea786e94428a45fa1dea8b743be2a3190ce2778d9171ce39d3b33ba473c6e3f0d1ba45d1f3d49ca5417c4e63e6726a948b917a6c241ce9ea98a6a8c9122e2f8e733a94931b86ac43493a3bc9ec7e1219c6f11398a9277293177e9171c45586791877ccc84c562e48c3bccf1b0e29d9d8ab48c4ea73178f9dc37c0e1a1bc8fc0c9883dc26867ec5dea8d)
(k 7 5 11 0x10d454267317ea2a26ea3dbe1b1b08a9dcce1ce672f8dd2862645455c4c8ab9e1a28486ccc2930d999de1f2f22a7a81fdce39d1b3bc3c3bcbc7399e1b2323220d1a297396191521a4cdfadda4889bf54281861bbc86c8d317ac5c3a62a28a4fe2b0f6e852c648790973c5442646f50fe0be771339799c89aa2999fe3615b87c8c4261e1df0973cbcad88aa0e764ddeb1751c369ab1)))))))
(br 80
(br 65
(br 158
(k 6 5 8 0x11d98c7c0b67b8e91daa91d0553a8d26d3fcfc488ddaba5e23a90d35059fc4c48822d449f92f749543dc6cda48c8e8a98dcec152638dc847487b2c894d5c39d64a940d35bb0f)
(k 8 5 12 0x296cb1744c2c48c94d2fc760644cf582cfc1fa7aa32a51fadd3f9052323d67f032fc6cb78f61ee3a22ee16ec246e83ab7612475357e882cfc566ae979dc7ec66263d44260a7ac741fd4afd8b87ecdc1d2756e8dd5491d4ee9e5322622f1d0eadd3883dc2492ba69a7725e295fa2947b8ec661f5121e58a2245dea8290523238c3c7a8f59c95450ca1ce606e5152207392a5ea21f390f7118ccfc43d3f3dc263a2a73f1043a6223887b8d9dc3b8411ddc3090699ca12f56ec7c536123746ecfe9210524cc48e889b76135923f4312582887cc5fa46c8dc25256ee143f9251bb092634d1fa92aa34987d3cee2369fc3c43e7f1d22e8dbf6324fc51430d0dba369bc5282469f1b709fc8ba128f8b10bf1d9fc0deb29))
(k 7 5 11 0xdd3ae1e5308ea4b0fab894c25ba770590e1299a67aa703921e40e86e1414a62264f3b9ec888be27a7ec447584e90ccb1d34891c242c62e11d21d6e5303206247172b66d34c3c8f903414b65f3da543f5d6444e115a4ec5c44e2e8dbf444c24a125f9f89d2b42751bb7cf61e46d3d0613ba763f053da4417e5247474b75621ec9886352bf5227f))
(br 74
(br 88
(k 7 5 10 0xb7031292fc8c2348bd84ee52487cee7a1745f7ac54204ee2a33b45cb68783be2e697ab74899116e8144c63a48b2325288b76f221b2321a6ec5c86c0cb64250d0e991c543197cdd7a9fc7a9238a83bc3c8791f1fe075f3191f2260a3233bc3c878ff0307f81bd65248d1340c912070f0597a9fe2e7b)
(k 8 5 12 0x1fa4f66e374ca1259fc0dea44c9ea1e3be86dd45847e06f52120833f8192587cf50e10f8aa1c4188aa0dde4746d8fbd6221ea7f3ac6d23a44c5e56841bbc7f0db1d7ac551aa91ea455fa434770be4e9ec4552915a2b63e7acf4f65d82a4487a063f491c7e22296eb20b4914e4760b3130848d391787b56c14b22067e832a9f312073d9cc741688d8f85267b156ec44d22743ac92c153a23edd8a9dc4e48a85f73aae3a0f7258288ebac999638dc56233d84887a74a7a971d21e0ef0fa59052cab48187b2675f87bf48ba064561e45d0fa58828eb87b9c7595b032c90f47443dd73d84c9427a9d8783fc0cb22073d84c4c40d5a2448e9fc4963a40d5a5f98943272b985b3ba7440cbe39c92ad91c7c8790f06987cedfa0b48d8ee6927b0988b765281))
(br 86
(k 7 5 10 0x29898bac40c87b7663292ca045388a92961b9d023d443dce3d63a28a739d6231554a2c86a2a1cdd653835c440e63d4d76188c5443d0eeb54a343adfa86a2a0f7193f5c24341ce4686c7c86cf4458be268e274c56224fd1b0ee9d11b91cf491a371f262899de13b232871b9ece43d9161ec8fdc4bae98290522230e0b230ba46d111dd03150a644515388205ce39e7f1b2f8524a305899ee5291)
(br 65
(k 8 5 13 0xa987a9436a2c2ae9e8d14a8a9398f915087a2f4b34a95fa22c9123e43d1f45a94294b136854a2e3b3f818a92943dc0c1dc728a59fc0cdb1d2a21dd5643d228d38c6440d4e1ed155184bd1d4e63f1952888aac4651f8d91b8aa95220929158c34141868a9879c54a14aa9459052c44a5fa86a9522e91093b9520e22a61f1f529110d2a50ef27a7ec3c94889c961f1f34aa516dd1115491514b0d48882a951a12246c441c5524551b1d8d88da945488d1b88d1c2a9988692728ea52e52531b52c7c46846a44234feb15292924a328e31d54cfe063746d1520fea945a948884d5286d8a8a558a349f8fd1531510d8dac47eca54a3da462ef5)
(k 7 5 11 0x234123338cc3443522e911745b7428e1a47432c3646e713a46a9e2471d8c9d22a44ea05ba82919153195ce811198d91744e2a466469186c7c409195291b1cf4745e6211a8ec644ea0ae91378ca948e86f4ec8e3e0813688b8e8a52344591b1d38c644e88b8c8919eba67f0311610343a944eb84e2236389a48b06d8ea35520ca4a42fc7ce23f91f37c0c8f863b98e22755b3781dc241961a633fc8d22f5))))))
(br 81
(br 143
(br 70
(k 8 5 12 0x39c751ea2246359cec4a91144c148284d1ea699c883254b32921052a1ccda34a26220f6f52ce4ae513d828e72327ac8c4ad7c1a567179c857e2b3d3d62220ab392c2427847448409a4fe222890897ab9c7ac8cc63da9c1b47f8698ba6ae5283099c86d21e43c8e638d8512af2342423c6e220e6ad495090ad4ec8e454b34ecc71b54a1c1a66286834a541660a759f67a4e55a25f1d2de20e76ab8c82ae36f51118c8b27d5884a94b46e2a24a4d6327d52bfd09549091de73c34248ef738f595c6c7a91d21e1226aa586ce445d35505057f9de4e54312b5110e7529646e0a56e1b6f09e829ff3b739152228ec24426230534d851267)
(br 67
(k 8 5 14 0x1ba8ac4491a2b050613b8ff32a942930f888e943487aa341828dd0b7390f6e952a242473d2e8693292b1158d9954a4081a4a78ece421e7b6e842686a782ba49d90d5545f22a73a1b4922ab9376a21f50d11b8a9a66b11449fc46c6eae54a44494cf4d221f1111b5291ea6089528ad40ce443c7a3e8ea2b503118ec641671d3484f4488e9a6561f41da95ea46c569ba74ca4729bb11072c0e5243e2353266204699cc763246d03092c74dd40c268621a8e9d47d086a24e7172869dea23a494a73037290d206dd077949ece78da966a710dd9a903948f548e2214a7115a6ea06821eb29099aa67d4f5eb113485cc44445131b1d2445ea7d252224f588cf4879453a8f594ab5ce2321d4409f54e276918fd722e55b1127a16d5a3d54a0b33ecf4ad2e85ccf4f534c963aa9)
(br 64
(k 8 5 14 0x892ac98a724c44467b154482d9ce16ce74a98c2c94b56d131786838c749e9178ea548893d504738e71d28a26122125150944c4456c960aef2222b66244612a92523743fede432b63a1ecff88c6413dde45c690d2a91f83f3d9212551927a233098ea0a2a64a6933a9c4a6361ee2224b1d2524a64a45e3b030dd44450e2e3765f1d44c64e2434acb745052586a940abadce5122761e2ac99919a89c475ce52584c7421a5113d84c549eb752a46c9e8afd053d6ec24a98e7adc35131122a2128988a4b05779dc9488793d22c7456e3b0d9c9194f49dc7473c3484b762205984d648ea2272c5c33917848dd0c689889052a7f)
(k 8 5 15 0x9185f548ef828a1c7446c8e9b552f51520ff88bd5065f1727734a5420a88bbc82cec3187188c3cd23bc388dd318869c49e2dc24ea1a4f50e9444ea1f4d30906988a0b1b2fa243a45d19ce24748c8e58ed8472c34348dd07ba39cf0d3b80c7379ac14dd282505350ff3b73c34ce0ee2de7b2fc0dca3bd3ae926a27494c3dba43c9aa763a3754146439dd21453b3586ce42a62a3be1a2cc9bba49d27681b74a99ce54dd29dc366a274dd9490d1d27f82c6d12a50dd7785f1d2dd3f8dd294674e8a910d7488e9a6227f1113e8ef16e3a1dee901dcc6efadce61b0926a9da520a6ef0497790f6e98cee434868a587b7488c54bf1b1de3b87f3d8dd47454934c64748da23157f87d1df1d8487b0f67f25e9588ea5e4be2eef4d6b6638699d12b1))))
(br 135
(br 132
(k 7 5 11 0x9ca4a9a91b0fa81a8c1413a693eb841fe4626b33a687d92ac41a51229b3558895ca51d4144663b3912b6ecbc2332fa98a9aac9502a111b9ea6246e3a4740f74d8dcd45893115b8ece50245c3dc6d1b518690d102b326aeb2b64d5669e871949f64ae7025672dd9581dce32f4ac94d141f52e2048d599bb3392892d4c6ecacb2cd4a78dd56e56ef125998eb10edd95d7e7b11)
(br 78
(k 6 5 11 0x1a4830d21f465256989a48e891068d262e11152568952830a94076219a51d408890a63749e81529c5fa5248aac43f51258cd492ab298c14588e31d778a106ece49c9a52b43ae5c277)
(br 141
(br 148
(k 7 5 10 0xa7c447ea3292a04a514f92c8c508979dca58c8a792ea139e4b4d021a5c877e8ad141a594b97bf47ea929acecee133b3bf42a50ead1029573895bf43fd2c3490c256fd4bb0d4331039a051d098a050ee10e207d12224a2a509798d024ed4a7d3b895b851d18654cc542dd)
(br 158
(k 7 5 10 0x22434c151908924669a4834a0488a0a897e86ec44b18c98c29a8925dce112b1089374ee8188bbc1a5122cc5ca250e46549112dd409254d4dd0fa44d3562284951020ef3b0a6e710e8ec44a2890f9fc22622444b14188123ab13f88eb9c0693e912b39ac450ea905896425662a90a68973811d12871199daccd28d)
(k 8 5 13 0x29e4d495565fb314648286918c959ed2e495050f63190d024951d58a8426a5ce3b31082a9b613f8b918d0e8bc35120a92b8c68756b9c44a0a3f6ee9192b26f19a681d572e14743f92a3843f4394495a32465067d6ec441a5194491d414c61d4e20dd959f5c2256630ea889c495b85561c20c4e2b90e297149319414ac9db74c289528953bcfd4941d4e2504ff4b0953493125698bbd12446324324a4960a5924a4451d449118cb7502272dd0e16e9144ee1a9293b8cd3562770b123b11448a123a69095469126d16640851448c49d8ab2c5125f4b846a54444a11a6c28902269ab150829a897ecc5257386946622313f85c9fa92b9c8ca3b11438811ba3b0dd40a5408eb99aa1c3762212ba098c1c66a615290d5063a891ba25689a6ac4ef33)))
(k 8 5 12 0x15c48ceb1126e599a40ecea1d56207663408811c27b0f625502630ea5f10271888811edce20c9dc643d944418be389667d34a5c263198e9d22ee89107317e88c93474840b74c307db8c76333b48c22a92904fa30cfd448b9172e10e2ad1867e8713aa249b2b888fd0ada588e94f52e62892b5667173a1c54c3491dfa4acc65c91d0fd989294755a75388918b9506567d7093123a1f5c2144e2b925c598be1ece24652f252fd30a254a23a8911722e634491441877945123ed3562272e10b39d85364a2c5bb112ce564ae466323227297cec89528d2464ef8e9c50277))))
(br 127
(br 140
(k 8 5 13 0x167470fa4be3b0910981a22237294443e9a4b10fd8da94be17c83424fe4542a54a58bd4475031133a24a589ccc44e696a5a89254a494b86360fb098188146c389721c5c27b2a68dace220837ea9481041bf6526926a20d11a8d4e76871624dc268fb2b88820e5e7d9d87acaca68b1a8cec2c5297a8ad4f492c5497d36776333903848a7b840b2817e95a0b334b84a6a04fb751863d62229b251eb157087d9a9c43d4ce7e935134faa58da5ca58b2588b18d91b8a89ad34a8c6e2251c8dc260621c0b2b32ba0c535532524b35098a0d527e9259e9358a99e768d)
(br 146
(k 8 5 13 0x889d44d636a50faa10e7444ea5284cd6652a1ca88739950e71095739067f9aae40f6a54b87b172ad0d2f543b843e87ac6c8ab844a5174edea7f41ac482a762cd5a22ea170839d030cf3b2cbf422b3b2cb865212a7399c385664bc59ccd2b389f612811c2157331ce9dc6cce40e2e256951333889ec6dce4ce067d84a3422a9504dec2f533a943facd1a40c5b13b3ea348a93b46dea6943931454a140c65129a7a7a4a62e9b86929498a34b19dbd506a9)
(br 152
(k 8 5 13 0x12b0295eaa9a5a2f291ea19e5e1294d4cefd9da2e272f512b7a90e3b51041ced038b94b1432f8eb947aade3d503418fd13944a350e1fb1504cdfa898a94c44841a948a8b28d38bd4ce9d22b0905f44838bd55222454bd5562241c5126940ca10a13fca4ea2a47aacc43ae43d4ce40cbe1a56631a254a14b56850c76a2a90718abbc52855a2454ab4a0a94b3ca5ce8192950bf50217294c0c3889d2a506f50977ea85c226a890a956887069ae8719a92c6309a99ce25344b9c254897ec0c2ccd2448ab0d241d84112673684d254a734d2c19d065954bd51b1b)
(k 8 5 11 0x4745362214b3b908a91524aaac50d363b332768b89729c549629ca0c61a67850b34d8dca44b91d4551133888c85d20e5286422763b331fa3f52e1425da6ca49d88d7e94ba88590b3294ec55eb371338e8512c47e87d7091af5055c75eaef8d8811ea7b23a48488bbcea2131b4091d1358dc448dbd51a89a69212433b1094463b331023d51a224811ea8d4bc6d6609d424eb331025687f448338fd3fa24a71b0e125ec6abc44276661633b88858cce36f58acf44d4fd3a8fd9489ebf566053d2e3a8da069a584545fb179d91d4a4e92b4a8a662a2894b91d12e84cf5022133d46acc226729493d45ea213550a5e365843a5cb372e6674d888ef0b2fd2845d0b28d0fe46ac41651ab323a4847ec76662247112e9ccde52a507d2228d5491d12f293891d23b3322e8dca48ea768d44d35eb2b))))
(br 119
(br 141
(k 8 5 12 0x50cf52a45494310dce8122e4ce5e15144c75ea12f150ea409173f8753ba25cea523a29e629281a5531d7aa3422f354bd4a5348bc556207744a94b6ac49b91d98a044088ea269a2048d98cf4589d25b4b694d13157388d099c5e9ab17ac34a187d7088acbc4acc69992f455cf1d4083d506671ea29b1d50a5c8a9155340ff4d86b9ca28958818d2e1f4a797cf450c339d4a2893d51b090756e8be4ad4f4bd2e03ad35429707aaadba4e537a6a25622324baeefd29a9bc349b95397b75022043aa824ae6e596ae892ae2123f40acc4496206797c2502dd9e92b16255d5c55c7ed8e7b2f06925d021f48d7acde2b11)
(k 8 5 12 0x135464544ab7ac7492925979254d51d509eb091154251224a694e9257a90950c14206be0f534a24b12052e0fa27a69449ba5851a2428958d7c4644088d3a9f6c72f3384a9123a92545502dd0816ea5f3d1124f40ecc69740858ebf3d46bae13110da50e220f58ac251a2048aa54a1a561a49e28298d6c475fb2bb7a2422a814a90d0d20eb0d5593d130908952909589150a59592b4962b4909e3f40a74ee2cd113f856a043a90d27305618adc3562890953b88e94b8aa048d5686313586933a4bf4999339c94ab31fa23afd26305a8d0d12e71434ad122b49b937a4a244696211afd9bcac5244d95bae2b111122254a256895892526f2b14d95bac7ea4b4b1fb3346bd4cf17))
(br 151
(k 7 5 10 0x58a848a88d286ab92c4408da6cd44688da6d0e4a058c262b5b86b9c548a7102957ea1b1b1437394a111286e738a251a538a4a4a86a127104ec24739ece2893b8fd1faa129e4351940c445289d94b518c93184d0d0612b250897ec344aa322751984d0c8c8eb294534a5a8c65fa86a0c7f17)
(k 8 5 13 0x1356e91952826add52a73191358cc26be23a97233230fd7083ad0c4657311282e16e8225bb430e1a0a0c15d072358cf48e91d8d88cc94286dd8ec6e7a0dd8cd7e664f4f507d2a64a386235b20e46e51113867a3a6461632512f1110d4952f1d12524ab124a8dadc8e6709a784c67a29af58893d27a29686f582931534b0d461a26aa5414acace224b9a6c368f1b12584d7dce0a52bd0c494a1bd50d8dc8c92925bb8f586a5243494bd6134b1421671b7a8b309e892c4a541886a235b73dbc0c37ad2dfa4c4acbf44466644656f5a888d12b25257051252c646464b144c45ca12a8d1eb1184d7e2e7f))))))
(br 86
(br 70
(br 143
(k 8 5 12 0xe54bc414c7430b254818d72871799c89891a192321aa8cbc4fcc743143318e63bcef1b5c9133d431a9c2675f33a86506368754c5421b4121aadc4482a231b3b88d9724d1ca5b53867207430e619e870510d3388999e860e7058dd042d887cfcabc8c82a77433191322a7ac6ce71143a2429cb986887878a721e7e03bae5562d7118c9df0d33bac4898e24492b867220438516918c90f05b37a9d1243c2d94491081a2651179051dd228b05b37a9d727b08ca4435a8621e638daa50e43ceeb3)
(br 138
(k 7 5 11 0x21c439de5b0faa1a5c3d62e4465e25dde494e7152f57f891c5c89cbea23bc92bfc444a97fb9c5493b7fbd67e671ea4365e1ea73ccc97d2dde222b93d8a9152f5186e77f854b9c444e797cce1e2e54989a2c4446a3d489a622268711333ced52fd465fe1536105154bd541172153433ac45df1b)
(br 136
(k 7 5 10 0x16622d0f1bd233321e53887a1dd6394544e71b59aa421a9121f513d87724a77a9dd6b92c2979198791345c26c6c87a3705378fd4747296c3ba1a2371d436c22d21e4bec63d67e3fdca3fccec722e2044d8984d1de3629dca6f9989fbbc8e8ef5cb9c759fe43ea23fcce9fb1c308770e6b98d9be7a89)
(k 8 5 13 0x1c2fd2971709770a2e6f23621a8298d2eef029cbd163f44b9fae129648ea3058dc3c0e286a5e2625d17378eb12221b1b31a5dde22c48831a5ddf1b87cec19d434490f51e561ecb30ceb9928911733f25c3fd0f9ea1a898d8eb21e50c43d2e7e1de3bec2510714b8de618d8388ee9733a242acceb926210e632cdfe2548b87aa63ae714344850d1259a67173792b037aa63a2368986ccdde1531d46454a4a9ca331b0a98d86713144aa63b337fbd4a18751eec250d1925cb207531a5c44e7298a322e49731e7a7b7f8970b93da2e1e3943d87b458709342a49aff8dcf4df03))))
(br 64
(br 84
(k 7 5 10 0x50d1b23248e3a8182871d3690c44636630e51f9bdce45410e2b1b48a9c43843e3a892f82d0d4114be37a242370f94b75424440de459ec748d817e1f1b7e84b0978b6525f8ecc43f6624be7a46e52526224bd1b25eef61c55ce8b)
(br 112
(k 6 5 10 0x41482c6c8b0a1a887ea44a19e88dcf4fd09e8b2cce450911285ba05f2267b3f516a17f84e9dc2f92588a861e47c43b0c98c7450cde539ee0729050e2643d3f92ca5421dc3dc0d2319)
(k 8 5 12 0xf64fe6229b3172ca437a3e45e724c51f94c74509fe46c929ee064941fa9c6ea46220ff9b93f92a2c40e9aa78e867117031178e87f8731d94a84e31911622d3d4890d46453949739d51221e456db2b2732513123698a25fe1498dace1e638293125e44d4f3fe5639d034e48188b9c98e62892225090345c663a0ce634744950f3b84ec3d2573c541dc8ea862e46dfe25450c6c3ba761eb321edd09d8d89d3a90f40c4a9263a22ca116645c3c2cd2212259525ce22d431b2ae50d170331cc652fd14e45a3228630d16e71432fa846e93a77448739f41de869122c599423bce41ce7da49411ce9ec76725148fb9c738b339e3f3da1a260a46c8b05f458774a853626b18fc8b53a2622ef)))
(k 8 5 12 0x7aa44b911512ab955bbc47445c9492a3b1f07d92cf4a4a4b2911646d3d495ff1543aa446e421153a1cf310ce22c752a1bc738770c7158da1d22225430459f47348aaddf0506ec457222209f3373a2c978c611375889c74e32f888758efa198dce974484f53173a52a96191d23aa711d2294efd23ab9094a231d11543486e74b9c48e861b9d16a9439d4388da2374f43dba40cea25e6f14224b1194c3cf64444a43b9eb410ee4c5fb2f0879de531d38a2c4164644dba915587b20623b033a8dd07b8886f818fe52970b2c65ea0f65f11f4f49277077819fa71a4a42910e21ee3e0f73f8188e8e51b6626ec0c6e8a19ee0a21e6d8ec7d3ab90ea17c3d6366b48aa50ee1)))
(br 116
(br 88
(k 8 5 12 0x2faa46f0de530339f55243416e2aef3ba54144be374690f586c24de890ee0c6ef095739453d632434868c71177a24ce40c2065f93543193da5c8f8e512ebf0975fcfe0623e9fc0c8190f5084be1a97849ec4b99c47cff338ff4fc9a8da7b5090f3fc7f99d2e478c847d2f8485f0fe36910634a99d5210931a443ba748a915b989d25e7a5d13a47cc64f4319d64e91f52c36766777a0c445ba1479fd34da3746e98c8a9ba4d4e586a951242486a952207f1b17f0911b818bf2068d87f4341a5c1eb153e91140dba952e8ff0739de2d288c70d0dd2d8f510d7396e460ee7a975064250d26a9dbbcc69533881a1a8911f46dbaa1094c0e86434b67aa54f67f)
(br 82
(br 143
(k 8 5 12 0x9d21e2d9c46e91986a9c4d6524a418cbe7d0639aa1edd3483bc349da09354942449d77c365e830da3bca2416861443eaac57dca632f844d4377aacee454f51dcba0d2ef266b098c18ddeb90637faa4ce8b0ba0899abfcce0e33543eca1a407e63868531ba3f3ba26820faa194dce7f21a113039a86e9c6522242a335869c68243dce870898984953b03416864352f2ba6eca63254c3ec142848910e713e91b122afd944591b90a25bb03077448a9c6d2238c366a7b)
(br 148
(k 7 5 10 0x10321e8191b041a74ee22d430fa4bf446d19395fe1fd05106fd08b92859d25faa10a65363224b5d167497e9de1f4b1fe46c3f6a63fca9cfcf6a10fe46dfa8906d0dabfa98ee46dfa1b47d729c6073508b13a389dc3d87d7ea861edd)
(br 138
(k 6 5 8 0x338fe89256b93d461a4621d331120fe8961c6c224fe54c8c96e721e43e46525311fa1ce9d77cae0a08dc65074b24a30ddee797897a46e72a22447125f0d8dbbe6a77)
(k 8 5 14 0xdaf5a5bfc4bc50c950614192d5c5f9ed670f25e4950da083b8774b84b9d49bced421672b1073744bf473c366a4dc9ba2c878f59fa6e7b0879fe1a4d66e8982c6c394494449cb65a6cbc92c154222c7f067419a4988a4bf65e779dc4c5483fa260a0ef0f86c8c829194164607b7aa6b197f9211ca50c7b0fee50a90f67d44cfe6b198187f1ca485fa20c1fe927b82a842a51290a33031ba415ca778a4956fd979de264e497c6473886a247fa1e0741112224f60ba7da19257ec14414fe4ec3fc35861faa139dfe1bab2c642a506a1a6e8981cd637470ef8692f8784965f132622e64b0f25f0d1ea13a917ed648695206b259fc46dce770e744dfa3d61a6744d045a40d0f12e44c43d42973bcbdba13b6ebbc4ae4aff2863948b1ba21dca718cc0c25dde81c366b33))))
(br 130
(k 7 5 11 0x3bcee950b617dce1d4833483eb9c25e560fa5315bbca198cba910ee29dce3d477a74d28913a0c6831fa7aa55221fc7e8fd4a93a274318fd34a55ce8933a1c419124fc4b9fa5d50b0c4a897488a74482552e9114e893f83ba5425656a189d81a25fa1dc22e367f8ff7ea85867b)
(k 8 5 13 0x9d0fa41a848fb942ae330f0717283d9f43da8587030e74b92b4e838994738ee7d488e7206a713d73aad122369750bf43bd4211295439192771539422a71a191577df421d2981cd4fa12155a9c558f691284539426d0a14566a7d9e9353bc94a5c9e965a1a6a2254e225354aa1c255deab6e88b13d45a8444e9a18e6a971ea6e9352ba7a8f594a2a0fabf9a9c52e39d3d0e748afd528707a9c4dd4a8a6bd47fcd41ce7d242838abbd22073cacfb1508b3ecf552ab2e8890897388b1edba39e1a71112434e2a70bf2b9ce2ca57112e79eaa49e9ba4b89e869a194cdd2667591b25f3338c35221cf0d0aa2f890cf4d2435ce5344aaceb11))))
(br 126
(br 61
(br 80
(k 8 5 13 0x1032c62688144c5c26889cc51305117225fe9d26a82834c844de573523a41692814492f8cc6c3a8754c44aeb698c3cb29318292f88c4c9a87775c5cd2524989bb35021cac414fb378894d41662814490f0eb2fe0a205c31301a4ee9d4086122d4b179c822e818e897a6e8188dd6335111b70a3225ee127305348630fe4c673050b7cbe26287139cb85033d0614188330e1e30c618bf30e87172863f88bcddff0327a8195b26edd2fea70f4592b40c928b395c5c988696e8532625dafc3c13e562570f6e881840cae1e9734b0d3a2ae55e1f251fea3a5f190b1cbe321fc6ede4bf98dcca98ff09298c3d66122b35296d293311027d61cac5fd0c25dfe25ca9b861e2cd43379473f82461e6f08124837dbe1e97618971842cd7e5d1eb2152d3e3729)
(br 68
(k 7 5 12 0xfe810f53fa3408e7f2f8ea0de8320b130eb8b8838d83f9be263f07fa1b9c0ff1b2f917034088999c1f51d0fb3d8991b7383ac6e076f46a9c46e524691340ebe234e79790311af57f92b2530312981a1c89883409311551a7787a740eb2f899132fe2e4bcb311941d4c82c4e1e21e43e62b373859c5c8d88b1855390bfdea08b7aa62ff117459fcaf9310c3377f93787ca606a5)
(k 8 5 12 0x4b8819ea3d4774bc6d4a3d53b2908196481a1e8dd252e087b76927d4e9a4818e239d160b2e71ba8187f73a2d4e44c4f6364a5ff030dd7094d8d888c6e1e223197fa0c27ae121f05a48e740c1de1edd94a327d4b8959c4dd0e220b493e9a53a1059898c4562213b0f82d240ef034ece445c4ec3d0612e1fcce43cca597383e85f3490f9bb762243c5b23643e633d81ca52a812524341d4eedd529164651514b7aca49aa32dd0dd22a469641dcfa81a492f4546ec46321f4166327aa0e5297159454d24547aace52958d80ab0f3b9a53a91)))
(br 51
(br 68
(k 8 5 13 0x4e8634a8eae709589863255fe1fe954e9a47f899c4c37bbe3a20c9bc4e0a44c89bfc3be0a534e92f46444c82bbd2e693b93312f131f44be2627b3b20b137786f465fe3bc2fd0c8b9ff3323282c4d4e6925e4bd4e99c76224cc17e62ff11b4ccc659bbc47662a91de86a743fe52a4a628ea55ce811197f8dd898633f8353750620a20e5e22c90a0e2e1fc1a9ba839d9a4ee106690832a63aef034a0c86ff7a84094923751288510eeef45ccc77acdcea50fe09598b9c8ea82f53187fa2ef54189ebbc83236950a98e9191d477a54d3111fe2552e18cfee7b087f29a11b4b98c839d8eaef3b8812945267a9d2543a87f106ef9d9dc7f84096c664148692b6f5388107553c3495998690973790e7d9ec46268d)
(k 8 5 14 0x97469644e8f55284ae82f57fca43748d5393122697b753a2fc1f6932f0fa4cdeaff4b9a44b94a46cef295ba09d9e9ba53099c752e5b51d3ad151ff2952c64fa18d3d4a8950c60b621c4d2e2533d23646c65072f13a10c5cd339798d2eef12a2749777845e529504389861d04593763697117b7870c4eae2373da0a0e5f493b83bdba46a9c21aaa5461a0778d9293ac9996cdf193e82571989cbc18cd2ef6ea5c9e83eb76523fc8ab1c4a4be77b74d295888ef20a186ff0eb979fe9d94a1a7d0be598631fcb29573a048e87d1ff293883ebd5ce1ce8105d1c55630d0e39d0228c548c9ce3fdea0697fbd506a51de45deadd459152571122a4745f9eb1588a1d2a1fd132323fcef7aa951aa9))
(br 141
(br 148
(k 8 5 14 0x11526a0b36d4b966a12923a897a66693b957818752ae538ea81738a9acc328ea18ca790e5697032d3c3064340cad2ec30838783ba0e9630e6aa5508ab1432e87fa84144b2e795a052b3111540c81a9c59a840453490cca166a19bcaa3ea5d0214297206539422052e653a87f106a11667752c645f87739e2a2ca2a52b8e89d3ba05664ac98c3cbf0de348ee438691dd874f4b81f5430f1494d4ee54afc25d42549754b2526212b31548bf2426f4b93b4754b55870a5d862fc3f8a930dff4b52bd430e2207fa1d95ea0c39896d4bc88b0e56a11868ccee1edd)
(k 8 5 13 0x2763acc41c22043aa369a9711ab32cd24294eaa922319098a35ce4342a5ce7ac747aaf259c44de1fc55c45ba29a9dd266a890f54690221a8c8772fcbc8c8b4bd50eff12513af541afc2a4897a9422a489153779a9fd4a4d49ad3426aa13d6d26923a4366a894652e25ea08a99aa94e16ed1ca487714e0fc3b9d52f118c91108188c65421fd410a1a55ce7ac742cd4e5e5491ea8d4348ea052e2ccdd4ac448684a9a66225731a4cd51351048a95598b87726e831fc295531d7a88d0ee25d1b337394908d476872b12a4b87aa5d1b37888e74941531d1c35998bd5197f91125488a5c54a3a738893ba957e4643b92b378888ee8344c87571132fd128ca5e5f15))
(br 78
(k 7 5 11 0x3d5228d1ba277314087703b8fd02285c29714add9c9310971dd4b4114a2961e8acd489a1ee1a49a4899319c88310f154d27752837486c3e82772269ca071d40826cec513d4a0a6a8bc351a8924a295ea2044aa634b8e8979dcdd0eb9792f3b8599dcc350c9414a8330e86f58b92524a98bfc4966abf8189725e7714225e7795b7412f2b22e7740c944ac1a52ec3509578189294c4ac752f3bcc61f29)
(br 69
(k 7 5 10 0x5f0dd8190f73aa46ea841112fccdfe0a94497c7787aac8d1de49455bd4863d4a10759dda450c45ba23aef20512086299dc2fdc2a126e232893766711898dd25c22333a7a048d81d0c879191dd11266e78a86f24a8cbfc2846589ccc2acee1f6325fc3d2e50d19233110d273a52466227522e2a73173a05132f)
(k 8 5 11 0x1bb39a1c5c92a5e1bb3970c4c3bc64888b3b282ce2f65a48dd8c8732233544ccc7a9ba106a540e3216743052a863292cbe2f2910f1a52e1493748bcd652835293526b1d10687043623134b9d421b3521a6e8d33b3b90f435cea54481bb114b8b31912f95a224453b8c88308397bac3bace2e2cc41a5ca98978caac4aeae23333979de1f2907f2567612987cc50d73841cec8cc458e253116ea25022869726a4a90f1df438eaaca191350c8a559d43b8831dcb6a508787797a0d4aa10ee2850625f1112941a84e643c44c4c89d0c54dfe30e1e4643aa4aa0da6272f4ba048751))))))
(br 80
(k 7 5 10 0x22d0924a2e67a21e8b6e8b92e86eca4e33527b1908b3e87d3487a9b49792b87b76520579fc0e7ae12124b89746e322243ac24feb1024b2b6eca6124f4bf45c40e1245e3e2fc84cf627433f88b39422c8fcbcc71d8c8dd0d351145218434269a2574325e9bc3dbb292124bdba2367d12cf5c281)
(br 74
(k 7 5 11 0x2370f1dc73ae404933acca28917e2fe6e4bac4869124248923a2fd2e81a19c4489022c63a21e816e891d4439e461c626598dda1a046e9177aac512175727f04167b09179175886d23e47e1217636510da4345b3fcad722cd0f10e22e4f6bf1333bfc44ebe3fd170b7610e621b172dc4ea22cd2b879fd128d)
(k 8 5 10 0x11e3211918ae5c33f21a6e8dd9e8338ca0423b3f8c8493088e9a450d233197cfe2270d3746ed0c50c25c5cfe43481b74aa1a4fb1940a24458e71d68aa0a5b5c83eb94a8c141fdcf1b44837a048ea1a8f8ff1bc84a3e519eae486a0a4144de0b0d8f86f2e430acc819ea26268d049488899dc831192324d41a444be3218c5265e14b84ee816e88313d81a1ec30aa848c33ba4442487d2444d7edd70843cdda688d9be7ae18ca04fa17e7a93c6d1ea46c5442490bd62a910a21f57e0da2fcfb2525e4de1edd9487d21edd8aa04e297)))))))))
(br 88
(br 134
(br 77
(br 143
(k 8 5 11 0x19c7b083749e7151338884d255371d29d79bac07b3f90f4cccea522aaf749032bde62128aa0c45d1d928657484d3d88957d7546c90f64cdde1569d0a3a5a665191b2c3b95743c9dcbd0643d034a83987f349033dbcc369d64de671712f13720e2f41528649f4898e8feba234529dc91a063249a953592f266b0a5f231333ac3a4fa6128d1a3a487b254b410eb28d1b112460a67f12345cfe9d998198b25b6729d51cd5dec1)
(br 153
(k 8 5 13 0x4261e43c97bd511338ef544ee3d43a60688b745454b253fa8c518ef43cce1eb553fa64908ee48477a4a2213b0f81adc908fb928976e8e9112b71d284bce063a5ea4dc8b912e588afc3f9173bd0f20629487875779dcce9d748731dca72063bc3c2964a496127f51b243e8a499c748b27f4e8e909777a24529fd9225e970fb4d0b21bb1774a744bd2a28df62562e1fc2887d349862347d3199ddec91355361e10d0926b2f25e468feef8b92f25f2314697bec5184d97c3c504ef97c5d93493b86f3cc1dc7d51873379370e67d5f98c2fcfaa5818759bc9f0fb4d04da487d9f64a13e7325c7f4ab2427d9245ed73788b048188c99cc108c9dd22609251be464d0734e8952127d292dd9a9198ed561e0ea91075a69f446864d34fac30ea48d1a22a753ba8c23a4769b0faa9fddecb)
(br 138
(k 8 5 14 0x1250c9659d33b19606598e56234892327d55e770f608a69d72774cd47a81f6933b07d2247796546af6080ef51b9e9b4b1cf2b16e21e8351cedd252c9dd349dba41cf0f11aaf51b264b1721212e596490f213255b86b09587a7428c58e4ee777b0dd243c2c88d1f4a2234289f54a146ef046b243ed36b70f3186e92f0f9d9dc0faef11a535093ed6cc6af609612962ad270fa74d36b652c928515d2e7a69d4feef65c8c95bcc358c11dc4ab9c39d3a7387861b9cf3232c14b95b27653b241065964a748c87d65b0420d122254f09518aca2ea319273c8c8cbcd5f2f)
(br 145
(k 7 5 12 0xfac124e0fec1778cb879e6c90fa4bde6067779dc77b2ceae91e63cd8230460a24a5865bbe4e87b269a3ae2216eef0c187d24f521ecb1df113cc1dcc193cbf2e4d21e3cd5e49c40caf758eb2bcfa6b28a818a2bbcce2bc2bd46ef3ed6d82082a687d5787d51d6d966324e5183b0513fbbc0cee9778ef5ba5f5b6196110c0a26777a8c133612b34d8795b939fd96e7)
(k 8 5 11 0x4bdd30f3cc3db0c799271470f338a340d868910fad8bf418d619c87a0d8610f3389d8cb273fb0dde4dd2f1e68194e6b0fe32d378193725e3fb2e1ec33d90324e95ba40ee9243e6e212e764a8c979375fbcd2f4d26e325552766387818cfa32e3b0f4de3214684c3e561ac65b0c4eceeef21232c1ccfb4916f0931c0c4a8c387865d36071d93877d6c1adf6af0c37dc9c20c8c85198e927732ede2bf09adc3e5ec10f39b8f34de569391d23b371e688cac8ec9d82eb)))))
(br 91
(br 68
(k 8 5 12 0x45d0f22e87a6423b173f83fc5e660f73987a8c45c89c8cfe4bc879cf2345d470914644ca20a53fa0e2f1b15b3f90f3bd231ce93d6d4649c97c6c45d277494b84a36a38a92121e3beb6a39999c73a2647dba47d4d23e67419130319ee6e6722a7f4a87f133a687b9b99c1ec9991f909dcce45442d34ff1b52afc26a3dcdcce4442151131914fe23e8799c1645a47e12504d27f4c89bc4419de64de2f1f11a11f8b9cc8a26f458883da22670f688c5e9a4d0825362e4dc536b6779d8eb0cf3388935476066351b041a532535378b9e645c7b1378b9cc22f4751d349a1d64dd1739a6626af)
(k 8 5 14 0x2274723250513a3c8c328e989c54a891b2c95e283234cdba990d2123749d62a2267f6e8913da741dc8d8658aa441833932a14e60699c84d58269399133b874c948fb74d69d0d224f1f0638f9ddba993f91b07389a7cf6bf0b2166364251b1198dc5522a708b8b6e952823240d1f9c99636a54891f0b3130d27f03a9ce272723e1831f5fc0d3e47c79dbc3688cc7ccaa5235460ca4d42cd166ec10fe394a0c6e3edd4ca0c3f83b9a4ce43c7f3d86f09d879eca089d9a892c24827f2887f4cc99dcc2be2626666776e89bcd4579d33b15ef38a91d1e61ee07091352065b419040e93f91535a29943a4fe20a3a264630639991d0c7359e99ca091b9188fc8e9f17849dd821b43bb7499c5423f032d8264ce46cb71f6e9358aa0c45d060cf37899ed7e95))
(br 63
(br 101
(k 8 5 11 0x11b08591c54a3b746ea7448e8e9918e29b091e6e98a89a8dee96e87995c4264a751e69ab753a7d21279a6a4448f863b79145b6086323a9a9330f6ea5439dea12331ba4fa1cf1548c91c748da732b12317cc7192c91328ef30ea1446731c8c2066357a36dd488424c995c952aa710f4753a13a674189da74fa2141d53a3ecec3a4b24250a1659242487b053b358a8a2906996e815f472c8a3ba4fa144e91d251ebe7d42932630639389910a418794e3a48fc248d084cd4ea9d3eb9e46a3)
(br 81
(k 8 5 10 0x212e721e4751172881b76376f1de2a60cb4dadc9dce670a51b484a3685a691b15bafccdea1ce88d34f577c5c524918f58bba473a894739c7acae361a53a7d06da687706745e67113186d444294ae9d41820a3445e2246d3442422e3b0598b9de6b4934a74fac107b5791d8d92b4b88f8cf3b123a78a58f9d4b9a9e8dc5c48eb2565f60ef494562f274185f15e18d8239cce4e457915a4b05118bc9c29e36288e733887906c105f53abc539071b8bcd512c9)
(br 121
(k 7 5 10 0x89020a94c618d2a44d12af0891649198d5ea70bf8da6648c3ecad5e256af4ce2e8f84ba0cea46c5fabd1f09127cfa2bd1f44d245344bb068e27e3e839dc641a6361f55e5345922e2ca0c6093e7d2222152e2955e89638c71ba9915e9d08942a5d7f51)
(k 8 5 14 0x46c8bc7c5f891a9cce48cbf5787b04544a94970958ba3210689d3513150898a883063419949a94749e9a5fa252ec38da145798615edd23e57a960629c99b762215e9aa4481986a514e89738751dc16d8ea791911186a5187230bfab8bf8de3c30e465b103ab84bb0e36f5428af035ccd4b8b88dc8d92a733895494849d489c4461c5c27d2a0d2c753c8cf6e926a23691d244252aaf12a44626223134bd7cc62244ba361f4bb9de1e1f444a16474913eaf0ca4fc469a15e5310611d4ad462644d5e20d871b0631578996d2a670c9208e94a9f42149d418637d82be8e6389afe7623646d2aaf8bb042c9134a82cc4c84a555e45c57c4c8b8f69512e836391b23683618419ea592264cc81c6e1289063998591a5060d31189b049991f8191f8b91b1233388b757e99))))
(br 119
(k 7 5 11 0x7d2248f8635799cc321222291a54c61dc4c893a3f351fa0d3e144891233398c4ca0d2ec10222a397d224a84357c9394d8ad6f032357b2c46823863939217aa235b448e92de222938f531d6cce2b71715b73c9e12893b823663219dc47e5e8311a1d285264ee41c8d96117a394b0d2998fa0c8b8ee11f8b8c6e9469f44253226433a362e1f4a695ba0c5d1131a2582a3)
(br 70
(br 87
(k 8 5 13 0x6356d1524660a274725630502111319e67b1d6ab0cb9192f79c54ae0b6e93243259660a04658f360c6e3e32cc11461d263609cc26a2fba4c6135460f3649854a184a694974a46267ba39f41ce8e658106263392e630f3a39cd82950f3a3837ba4a30a62235f898593a83ecac53799ed921bc37c541650229a750faf312b2169a1646313a39ed96a71563052e46d2f3cc51cec97879b06371f0ee17c7996cf645ce747cb81342497de67b52839a8dce1927b23a22f47c49ce2689)
(k 8 5 12 0x12f47e8e991133ccd66718e0359ddd30f33846d3574a331f0e9464d70f8ab2c87826a963e3050f0f6593e9614490f196591099e8c129632464b27ac7c30446e3e51748cb2c9f4999470cc450cec98f88dc7cb630dea892fa8c46cee28e99738670c98d98233ccc1465f472685119d47182339ae261ec7987b28b052a9706f3d9130f644c447a9acce47c3d94727424268a544844ebf3d11b89a262246ca37a99d922271f0a38ac6d96a7))
(br 49
(br 154
(k 8 5 12 0x6bb1c3ceb23f03019e2ec77491b21ec96588d92387b2d2a21289246cb4caac819030ce4450344b1dd240c8da069165a9c2bf3d47d960f71b28e2474d3e893d1dbacb81893a8f032fd321831b28e47dba37637030776e9091ad83234aabc5384ac3cce2fc4957e9921240ebe579035fba487b06ae1117dafc35c3cf62466b4553339cfb9792f0c135860d26670f8da5c8a94e0d287c6c3a4698ab2cfa26646cbe525832f22a7d86090a439b87d40dbb0f47d12a3)
(k 8 5 13 0x40c8fa54608c233a6447c8791f33a559625e8fa2491b2d32ab23610b231d2dd1964bdd2889ecfa37447cf6bf4c808ed1f0e7765b748eb052aaf0672bc9183dd1d12c77491b23e57a5596a710f33891182fb9787b3043d933182fb97afcd624663ba54e9707497c84c550a47cc33e94e56c97c3c9ca3e47e36c910305f249de1e5241de7688d6e5ec144a8c7984bd06e90cecb0f3a68a3c0d96af489470cf1f10648d96ab091658bfa38bf3aabd3222a8522a7d133979338784ee5e40e1f4d25e444bf1d60a2546304eb0c39999c97a8e830f31e72f1e7153592f27657bce8e4dcc11ba60c4666bf4b889112670ce4b9ec0cedd3ab2d4f19))
(k 7 5 12 0xf628f4d29ac151a243d8f3375129914e1d474a5f35998fb1335fbce8e971063aca4a5d7e265962fccb338a694d4ca8c23eeb41a7c4ce2281a5d836b117998e9266f3a38f38f86092f7994726a243ccfa9f29a29a4d21e8bb0d12a3a490f1834713227d831f41897222476a28953860a6597550a37493b798c318ef322ea3338a35787d09f8fa0d82a5)))))))
(br 110
(br 101
(br 63
(br 148
(k 7 5 11 0xa7ccc35a472744c15151d3e6608960c9ca3cfe2a12157c9e26fb02763f4b07d24af541c6d46ff11213fa2d35324a899ba41d27734d653a2bf2b0b71bce75713d13b253589931c8d5e051a89dc6526a44aa257d1444c744851224a594e9f5464647f952466e6464a9233732ba8cc32ba514ae61cac57cc3958afd164a57c831452ba8eb72327e57d254eccd370f)
(k 8 5 13 0x49c8a93526636ff07d61911749114c895c451d23b33a6c3c9e8e91ff254e88dc0c2a63a2a6470f09181d1e9a46c8fa37031fe2de4648e3f0f4c91147c8fc0c8186b48e2327798dc2da2a7d94f107472871f11d8f919132466b33d47e46af818a312baccf48f9233924a5162a5352724a90d7e7b2327a284959c8536b254cf69f1d2b248848a3f5f90cd61e630b79088ea46a7819f61259ac3c7d8952de1e63af8afc443123f88d644953a59135819357fa2a2449b1235f88ba43fcb64dc64ea4943aa235f23b332334724648ab22863a476670f21e0fe22fba6892c0c4892b112b27488fba52ab720657491cce223fe2a9b798a6d14f506d1a6b2488954cdeb110833a935879ff194ccfc26646274308773aa6444916ba57d0f28491a76420899ec451d4a92712393bec4f4868ec3d6f13))
(br 135
(k 8 5 12 0x1354dc8fa0c4aa744e854a650673095465278992781849e264d6569524e8cab68aa44c647c9d2dc8c91547e6a24532633d8aca648fa4e9539abc0493b91f2528c9379ad148ac74ce893187d0208fa63b099d52a3027a6da5b0cce20d462062a9dc9b83e98e562224466a226532b6199c864848ea434f2cb5d2b27fa3a2ba6391923112a39dc540fc3b897a56a24bc5e73b19510c75d484a95183ea8ca8d7453d45958a9929564729ad88e927948e926a92a527d4e99c398671ce6e6f18224b5503999cd3294e9de669b)
(k 7 5 10 0x4cc155571f08f9ce7e2463da9e4eaf0ab8f88923e7b57c4c2fa2a4554612b2911124f134a8f6b757bec9489aca6324a62aab82b97c3e8e94499d5224420c3d506953394e1f44cca546a98dbfc137609bc37ccd3644454c8cff11f31c6c13c9535cfd4e0c73523693a54464ea46c9ac9cee9123a475361be868923a18ca14764e2243ba46334723a47490cd4c6123378cc7d5f03)))
(br 96
(br 77
(k 8 5 12 0x454fb37030e1f3744a5c2762a4a456e464ce9a2b9f43e93519c19e532334a761e4548abfc9a8634cc761f69a0d3294ec3e767712a1ceaa5bc7fa488906944ca450e53378a8448fa4a4fea324a8a8a4d343ec96532387abc2563a1fc3fd0c2247f9187f95bce7e23a9d92a474c68926a998783ea241a4fb378a83ed0f9e88689133590a1bec4f66a24ef3cacdd126926a26b0f21e7598c6d448a4cd443e6b37349f6522249a9f443c6d349198e90f5bcfb3799c444748ec94264d28ec3cf62549d41919475121d28c9f44f5199ba266703)
(br 75
(k 7 5 11 0x1fd0625e6399844905470f113455f612f31ccc70a8e1e1353190f61a242da0cd33b25277a2a0c63dc4e1eaf0f3358ca3f9350d27f4c9191143519502464238653f9d48ca05061552a2fc4a43fbfe6a135b4ccc3395daba7b292ae0426a4f4c6559c83f1ff358cc75131124a4e63a1273dd648dafcd6107432322be871da391923a9524e0fe32a1a266703)
(k 8 5 13 0x2065b02282aba4ff0f3b8550453fa3a8988adc5e4fb9491d16f2989a063a49ec0cc64a470a532311b253138798cfe44d2b1c23f816e7f152bbec8ec0ce6af07fa6873069889fd6e4a445ce68921e709ec24b2387a2207344ca48a44c89a69fd5e9901a6530f2471f1ed6e9d08cbac1ae33034081de26af23b110ef031d6476067b2523ed130b3333f88a965c2734a9270fefb13f2d9c30341a7c164fe4a43a48f97cef0f23a4cc444c8a3c65c3034184663e2bd1f23f37252eb87d14778fe43c43eb63fa2a99c4503319f47f8490b66d9487d91987c450331c7512a3)))
(br 97
(k 8 5 14 0x129b7d8d230da7f87a069b083086a194a5c4b81fd2e4dca62213f8ccf48ca3657d473da5e06e90f53f87b09126e25363226576f4ce226727e1b54d889257a9fd364d487b84419fc49e1e3fca41dc9acee6624e830da893fc4412335889477a91b81c652e991327d93914a831339b933318418fe694cc4441a861eb71033a83d622434c8611946d081ba4ea44532773f870c6c878e18da64928b794a054244488c5488c3c3a62a512064a5038891187b948796e1eb2b3f903288f5a1c6c46494c45fe8799d1240c778fe3fd024a6a7111d23f8ff2670f33a6c94a74faa3)
(k 8 5 15 0x7a89526447d32a90e11edea978dbfc29a8b89b27652af47ce64bc9b999190fe7713b1f418830fe1ed2a4ec7c465d21fd2a1cd3a775b863232830c61ae327709798e26af0af31929275071f4cc3c4d91b13e2ab0f46e7a7504a9367387ca6a647c4dc5cffa1a260ea72a5c4ce9a9b2364dbfdd22521cc6999833aa33331a249f1d63ae524cc7f4de1e955b8103339ba5c99a7c4fadc758aca2aa89cd179f8afa5d5199a6c4d95f4b95f1ecb74a9fde63d44fc3d636b7419290eb593d4fe450d27aa548d93748cd5331109b9284fa049ba463215325998a9465258f875026a7e6b20e329112f3311b4d5231f0758c88dc65061d49d222913f9199989f07f4ec963e53748a926f1946c2a64a1844f246326b24a8993a27489c6cde7f09b448693f93b3306b57a364d48392c7d3303))))
(br 122
(br 141
(br 166
(k 8 5 13 0x7d0a9488a9469434dc9bc9e465f14e9714e25ca79f95e8908d13e19546a941815291268a93ed257eeb0a34ce6e5bd292e699d0e9253c5c2574944844a142ad0aa964851a262aef0b748854a469216f49146cb3bd1226440a4a2669f25e92bf12f51e3213f3f12e4d20424a4692830c63aca39ed6e77a84ba13f2df4944b0d1a27c8109f54afc14e5f5488977b2cfb0913f918972263a0cb91c64658a732e9ea1c768e17e91054adca2890cb44a4b1d1962dd7e5d1467d0cb17e839f8afa3d0e5303)
(k 8 5 12 0xe109f92cfc65c5490a3f031de3bcba0a1bbe2acb558cb196a39dc444c8a5819093fe4a1d3173fe2a9d15650d2b1ff6d8a870a7703444b6c569240ca9a7629e7e2ace1a8bfe4a8d1de565964c83864323818e1192a3a5c549c3211962a5463255670c55fe2a4518ef41bac4b9d6630efba97e50c3fbbe469915217499a3457c8d96ab88cf45b8ab6592511a5f12e831024a815d073f1d639a7d0abf2063fe2acb5482ad0a9f0eb54a068b842a7d568312540a9c3bc7798d562ad963da55920c64fd552adfe850fe4b94625431b2d571144c741321f4836187fc55967f3844a895928955087b24b2381add3a32c54bfc2a52e50cff9fc963a20c5f974938509fc3f986834c87d207272a41cc9ab7448e140cf73f05bcfc3e8ff274943eb0e072316e88bae7b29))
(br 136
(br 117
(k 7 5 11 0x12a8327e4a9f52723433847c7e7d3bd3e48d5e851494494f2bb2f0a99790caec7d06a324e24f49254c67b12741a7a2551a27c2fa0c5399c31abd0a47c8ba344f9432ac9cf6c70813385baa63a0f695152a1899aea0e3ebf)
(br 153
(k 7 5 9 0x28cc314627e7e28cab12254d3461a361209f212a33eaa47f865cfcfe9b21c546593618c45e9aab6387db2c4c9962a6529b3f897c5cff09dd6c97d26a2c907f425f6cb51a2497a4e12f1a4c60ba634cafdf62249b13fa19751d0999fa35fe97)
(k 8 5 13 0xfb3fcef1fe779fc54853a5d1a19d12c923e50e2a3ec73a5323a48fb5f8958ef1f6473d0fb5d0b79b9150fa454c72377b2ec6af117a684a92f432a44ddf62262e8d8ab1c8f915778b788d548b7d2503171121f552ef0d609f2f9f69215b40d0e2f29a689bb2e3b2713e538cb578b715e50c18d5ecb3ea448e9d25ba54538ef57a341f49522e9ba192910ac99184a907436390e2a20cb716ca6a2e5b9cc3ed06c704c89935b2e46196fb11b1739abd1204f94a6c5d23495b1cff09b29c48cd729a6c5cf62145fa64a89fe7b03da86fb948fb48c12a7fa19de559e9747fc74779f64c84122477d7d3b8aa352f3f)))
(br 129
(k 8 5 12 0x11d07f20cbb293ac3f87f9f8489024248175ca57f4d14399a4626e91d36323945b8af2e9cb3d08c9669a7d14a2de2e9d94ba410948ade525351929a2d743536531d9f9212423eca49fc75122dc94a126f23a13d4eca426632276529ecfd6e7f16e8ea329e83d8ee1226b3ec9d1909bacade9aaf91b2c4f8c32987f27e9b1375f6584db0d6e3fd231233198f1f27a30c9ba2eb74e8a11cb37a682758632cba9b13261c644a90228586b79fca4f632440d04a68e94eccc4756e5789b102b74eca54a2a5234749194d4c947330bf4c90951ca52f25)
(br 132
(k 8 5 11 0x73b0e4605399e661373361ba62e1cf2322a1f6c331956495332fbea3432e524c8951d665d05d2265230b740a3e2dd7d12aa17dca64a9d1d24564e12b8fd64bad0428df60cea377877c7dd663146448ef8a9d6ab167939599fa665e1324b9439f865cfe4afb3ae533d146659432aea325d1997889081a1adc4b8979987d51cbca4817e66cb97bbe4e146c314628c7d3fb2c57a4eb7292112c34689b0a365aa4fae73ae464cc5266664a8c49c46aa6862462be8727a391515229d1b4999ba42474914393d1d292eade2f4d)
(k 7 5 12 0xe663c944e8af5b88925e53542c351ca465829d974da894d32e7e0cb0af97a8d034d08929d960cb3fd0d5f270cba6cfe5228c9fb2e6719046abd9253418e473f26e1fe5223646af6592328c4a646af5bc54748929298ccfc50c8d8a94ecb638e94b91d2522531d64a9450e5e4942cb2cfa4953b1974b0fa197610b32546d8cce0ff254ec5546ff)))))
(br 146
(br 62
(br 81
(k 8 5 10 0x4d9dc4761e8493a7f10218cfe6d2122674d8797c9d8a9469112132f1f65761f5ba68b1bbc7794da8a36a9a092b26ca994c54ab94d3f8771d22d429514cc87a66ff1ce9da34ce11aff08cd3465a34ff0f8d89b3fc8a903528b243d231b4b6a765b53b8a966527f4eb0c45cce1d23ec7fb9cb2751353ee928486d52652693f8ad904810c228e510fe419aba51a40d0f1151f6aba1f29349fc3993b4e865c3cff4ecce2521ff3b52a74ff332069b9037491777c7d36c1)
(br 77
(br 129
(k 7 5 10 0x2bc94a94849e60831f8627f5292918723252a693aa529ba4a4857e7e7f6187730cb0cfcdacb1d2275861d35d1e64d4f31e72357b263e5b54d23e34d749a949578a6d242bdd26b288b2c927e4eb0e527b13f288bf9d8573186b21e7794864d75298f88f9444a55b47c6f5d2ae6b3989a9ec4666b5d26e1353dcdcd62ba8e9ec35a3b0f3bca44762e94c7d5ec1)
(k 8 5 12 0x8f9ec32de709142fb1de1ddf622acb79837b051d1de324d288bec4ec888b2c960bfc8f8a56492365bce667f123649864a490b24e6294256228f9ec23e83a991f19e66bf74894a2a5348673094d2e2ac325e4bd298accc7795b1b41b586513fc8d9629a9996b618fc9994d27ec94a586cb0f60fe664ccc64d495324692664ccc677888ef13b5565a3e6760c3c0638fc3d9650cf31e610c77a532387b2e2a0b2a98ae8c9164ae8fb2e470f2ae0e63f4a592fb03493d7e32646848a77dbccf60a692a6b2531f91c3c526122547e4242cd362a29b4994bed82af))
(k 8 5 14 0x8ab847f2dc248aaa43a4b69d14a40cf621442c0c40ca19e87b8cba58e0de324fe2063cc2d3f98c829523620a3596a70738793a13b1517c7791548d2a455ff1b09d8a84e91a7733c3d961e65b0be70c8c5493d84c541de121dcce7986765a358eab1524a4428f74d26b3f84888c4cfb938852960610391c6c29606e91ed9213b41a84464f61ee13031425361281ba58e9f19251d2946446c2446b25e64a5092748d0c94697d96253132321fe522324fd3612f312abf252296f349c91bbcba087ca64649de643c7e7f4e888ba51acb8a84a606e91d210f3fba51a63529030208525b84857103b694484cadd295608f32747498c74881109325e72b1e71953a34f6af)))
(br 80
(k 8 5 12 0x28c8ca140df03618ffa39ec888e148e1e44461c0c56d6f0f9f8771fc1fe7f212a9ca30c5b25c850c791a1e4290f4ccef4d849b44d64287899c3c948a391a3e3784a7441841adc99a6cfe1473fa8c1fd5e46d465f918fb136f323a40929a6c0ca386326cba4dc9b8e8814eabcf607b9fbec84d1c1c30942ccc39cef849fea361818cda7f1e6830f33194aaf0799fee11fd064f49ecfc46532fb40c1fd213292f8cbccc69763d0c13703ad87fa8e8e474a763c5c2156e4d87494c852426304b21f5d4ca6cfe13e8509b369fd4a3cc991190db090da1b66a9ccf48487f23284ccde71d31a152e3cd4d027a5cd32104dbcd3e0ae3ce9309a69748493f8d83fc6de6384909fd320ff13272536530f1134f91b30c9fc4e9b09ab90926b0f8f9b47d91315ba69ce1e5362210297c254b7992926b0929a43e53578dc74f6bf)
(br 74
(br 142
(k 7 5 12 0x1fd7e9b843cc6ab64a148191b25e9bccd7ef31117991f2dc99a6ea3a157e2ac55a9c549de9b65881afd373245490a50c4be867099427612415fbcd2e40cf3274878b765a0729324649272483cd8e3cd7f09324537910f6592932606593dcfc5593f4cde62acef2754309bbcc24799569baa5964ac3bb2c9fa3665ced93231fe2767a3ec8ba7536948709049d8492927c8b9172ca6d92c1)
(br 78
(k 7 5 9 0x6f204e911557923818f35f9a42ca2e1d33325232e7f1b7f84db24748812cce49e85145d37298189712e1ff15659035b9dc47de640cb7659ecd36d1961e64bcf65217eb74f4123209b596ab0674d89e9fc82f3b28cb524819ec3dca491aae6b09)
(br 70
(k 7 5 10 0x256a911199d8c43d2b549335d132246cb54cf48b8749dd171831b7f89b137331365981db48f889c7c60b2dfe1327b8189b0e653b2c6584bcfe06f3648a90a707320a6caac988d141dcaf4c887abd82e108a9c228b04b726a54d267b09)
(k 8 5 13 0x4ad1f9f96c1fe660bc5496d8e4d460b8636ff196888cb4e482fb0e746ca2c7c65d8c5e47e6f0f1820b7358f84dba653030e1099324cb65609110d2a2c3c4d4a3039184ba6b09428b71c2c121234a5c4bcd506103949a42c85b8dcd2324998489fc7dc365129324599f9492930391cd4f6252691611fe26e11521ed3216481a533f348c14fc2cce42fe7269b689fc4dc2065cfdfe4184d948d93294a1335369091278992984bcc6496344464c25e75b13e4dcbf136ff418bf32cfe0c6bf3244459226ce12232b5fbcd2e40c948cb2a9354445fca6126312f93834c441fd93094dbcce13dcfc3867e2a4a1d162232c19d6e2f2922a592196c977d161e0b73faa60723069a4a121e69b2e33f5b50964c54bb3d))))
(br 116
(br 70
(k 7 5 11 0x2ac25c8240e9a40e7aa715d08b9be0687d34da22e3bc0d0f2ca6c2dc532327b44d4e22e3b9653608b9ee7ea70b29b7fdb4548a91a903156a92086b8c9191ed4e0a34904b9dc73b0e86414dc2440e3245d4e11f26697209dd36a5)
(k 8 5 13 0x7f9115f8a90f66b41884bbc84cd50a9724626a7b5f819e6e690971969b0941a640e53b8b2295067f4d859206c307787a06bf2325fa0d2e1094dc8c72a8e834c887a0c4257e9f02a623453a869429092124fa649aa1506970454fe154f639d03153114bd141067f07b81a5d87093aa6e7a5d02f3a841d45522329726c2073f5fa66522148da7eff10a2144c99606a8c266a26a992527f13b40c26ca54a83ae853c0c6595b81a642fd2e32d36444a917e1d53641848771362fd3287b9c1e691c2491c3d36cb09b84888c25523965303179fc6584109b84aa62213e35c249f94b2981a0e9a6d0af253034d90f42494c54a186d5bc8c87879c8e125b5430dacb81851903a4a9487b062e9b21e4a436a52970da2985335a9606bf3f836904590f384cf48792781afc9ebbc87a124259681a6d069d))
(k 7 5 11 0x853044d86751ca6c85327b175132c79aa420d29954a5c9d884a6d962665232e8e2641043fb0d2e518a3264ce830679b87b65a6e7a5d13e40d361ec9f21288a9d8e1469907f54a6d966d2524cc4db2e12136cb5794d4ccb732e7f1d)))))
(br 142
(br 140
(k 8 5 13 0x21ea90c39f855cfcce5b12e5794d9fcdc4de6a0a7818a72fc7e81a69ec888a18487f95250c4433ceea249c3fc4c3da9d5e3fc40e9a4bdd64450312e5b44a0c979d713223375fbcc849132074d9f93727f133d9131f644e1e4f6074d21e9fcdd1240c7d8a514a7f87a074d24e81c8c9d88988a073f61adc9b923445dea314615f374d857cdc5766e19d1346a5c7f836ca66e16c43d0336ca506a344b044dd361b49f90aa7252a3137519139190929693bed1340e9a1ff559fd0c536a20b7519f9470c6a342aa512207471b4a3a4e89c8c1646d28f55a690b3f21249df689a0624eaf15f033d913918ff253039fd0d42cb)
(br 158
(br 80
(k 7 5 10 0x2434d0af424fe212638da14848fe2524ae125d4b84b9ec88a6c2570931897236573d9fd7ef310f384bea30f69b8897d890cfcb6a42732367b8992f40d0f44d86b720642887c9d11bc8a6c9e520f395cfd4d849090922dd55349273ccf73f127274d323ac884884a52fb25f1344d3489c8c819113fe562467f89cfe86cb)
(br 74
(k 8 5 12 0x3fdde8955b245489f6481dc92548973addec9558f71104dd368344e1e4a450d36c9192852871125e44c739babdf63844f8b69d81b043da5240df62271f0b7034e8634a444d5efb9b89998c266633fbec8d9d69fc4c2d89d23e5b94c0d7eb724643df62a448ddec915efb9d939049bca722073944cfc4db06523fca70a79fa24445124ec546493a2762a2bdf72355b2c4b8af33857cfc759f57e2ac81c8d960bf3f27e65a348190965c9ce11d6b701fabc9fa5cfe47c60cedc2424cb93860c0cfb5be3cb632c8fabc4b8ff4315e40d832738460cec0966b3fadd3a3fce149e6ef3)
(k 8 5 12 0x2262fb0c899fcef29c3266a53831c842069aa73dc441ff111f681a227b5392e1069b5fbcc7da263247d8c34d61f374db041cc5791339d347f96d563fcc30fe338c6ef4d9111e6ff15e3fcfefb13f6395f1303fc4dff1b0853ac0d4ecb087cdc9bbec2674d27663879d6ef4d8194c6445527f2266753adc548af0fe7b15f3729c3fb2df6304ab3ce3e1830f21e2a66f1147ca725e287099391f8189d9fc93d6d1f87b2c1062243c33d9596ef318a91d628f037d953432067fdb652a3)))
(k 6 5 10 0x4ce1e4912b1111727e9b7f8b7222ff16e4eccb8fc3ef28913687a9b290cb9993f1113d996951111c2f34a98e6596c9d95865a2275a563f09)))
(br 138
(br 116
(br 135
(k 8 5 13 0x88cfc738e7aaa5c73883658e7153119f95e912c620c694b8779969b0c6832be57c65cce461973397cfcaf48cf44ed2a2fc674b89db2d1913b65cf44644ae46ef65d35366d1de1dd7e32c32cea88a6e7a0e6af9b82ad5291048dde7760893a4699caca893377cf5969ba69f488992575494a84d93f418d522528cb3e89526c4aa5d8222f5b25f1357a349e89525c7b23527958ef12a3fadc39d2e32d6e7399895252524d2c10eeab12ab705b956ef2189b16e7f99b2e460ff2b1567d29216e55cce9a2bcab9d9de26294bf24694956cb41a740c99da26ba29a1133baeb2cce39c832951a2944ecda3bcb27f1de4a449e6759659dc4a596834e84ec8c1b69a2be6f114a44e89da748ba334d2cb04faa3)
(k 8 5 13 0x8328a34a548f97e7d12212f3f369272fcfa244659f6574d0af3ea34ae95f998a732cafd2453853abebf5d8fcf446451d0e6a0952325b9f89ba48e709b224c661bbe6b6d469491ce32de62143eaad532f0a3778a331ed607796cc71faf84685d5496d561972b79c4455933938eb0a34192eaf956efb1cd67a1f46911734d2434df43ce5f3d12a13634c8e93654e84895ecb077998bf2671113f9aabe871713fa4a332314b186e79a9e6446868c841a449d08d79cf44d85ba6cba351362fd527da4c9c2759624e44b2d52a4c4e9b09))
(br 140
(k 7 5 10 0xfb4847d9dcaf054c253626d22cb0f31e675a7c6590aaaa8d06196914dcf40fe9b659b444c12cc642536cba69091973f28a1fc3be12a365d350a15e515974d14626b3d3ab051a8929a4edfe21f3b5193b29a1750224f4d84abc2369f4289126d5ebf79818e9a94844abd1aa314d778f33bd371de5957a6d827d)
(br 74
(k 8 5 12 0xac846d6556cb07d11b5965bfc18e124bc3388957cec8795e225522bddeab65820e6b51192548a955bfe36324a0915e685046905922828d15f77cd612c10fb848fb5f90f1127b29d922b28da0cac833a6d92192c17d98e76112c902daa6c24248d44b2d5625612e3fa6d925d2128d79c449a91a44d1111165aae7a45d3a2dc5b8cb2dcc67f4d41dd5e274af5b95f2caaf27e57c5c3e95f2960d0c2bcfa1573f9ec45f62475f4a455a5248c93a6a2bc9d57646abb0b2c3251a0f65bc8c2bcb7aecec32596ab9ec461e50464c442a45fcecb67d0b79e8b73f8ab8f85b9fd961cc5957a35e749)
(k 8 5 12 0x4bd1b3ed0aa6da425d0a1970f888970a79fa3646ca733c44fec90e7a8873c6c1ad56cb2d877851bbcb62bf2f4aec751888cb197271971314628d96efa6c24848ab29c7fc6c848c646d86a314628e12c19a877abc1fcef9f857c9de660d242bd37146c1a4c3c798a4bce6606d2a596a789842a8c4db05df09a68a728c538eb43d367b0f3b590fafa9b3f39c778a32a4ea28c51b2ec64ce9b09889f48989221e7d15e73c269a21e1cd367d324a4a820a33abbe6b096093f3bc618ab7795f3ce8a9d9f44d8633b9562ac83186ef35c26228d))))
(k 8 5 11 0xe6a38a6c3d36c10e72f98e17d46206a32be9b609b411fa2d76224e881adc93897abe558788fd0ce181b045bc267a95087c8442672424f652c7d6e2551163a8446eda4e9472bd032e61de6661c4e9a11241afc9fc6c4fe368fbfc24493d6c50a0e1f2f9e9131824dc7c4cd7e1069d29b5f4d844d5f4d1060fe9791cf64e4f44e87b48afd6f0f08bafc938bfa187f899b69a57c9722f4d4e84e9121fe6a691364c8a7449541fd2e61a467b0394806a3fa457e4dd0f36828d863f9b6674d089a695d8fa3622e9)))))))
(br 83
(br 100
(br 86
(br 138
(k 8 5 14 0x8fc8d131022e4fd4490c468fb9188d999138f88111a637acfc988f57e8fd3fe3a738ff2266746889c74f6970cb296f57f8f319c798cf1fa887b0ff73bf53aa307b4a88e9facb0f57e9ed123fc7fc4d1a47c24afd73bfd4639c898c679a3432e26799bc3f5ce495eaff4bc6c13d177d92714338c163e1028f9ff4b1ff1b0530537f91b8f98c7d9ad0213e3d234e227cdb337a9131e72f20a79c7c4692f3aa362533726f139fbfd9647d1b0ff54854bfd177eccc2a6371373a2c7e84f39cfd0fd44e5e46d1373a2cea112fd0ea9b1e64b8e7459c4f623a7da2c518f31ed164dcc7270675193a46c82c4c3ede7170fb20a3b4345bf50245c73c8c184de504e2f322e799171cf2328af386d1c459233189786fafc369a0c23ed174379c4d1aaf)
(br 143
(k 8 5 10 0x9988d51c442bdde15f1393c34949de147515964f05129578be3bc40e8f27458a1c16a31d0e146dfe4e494c6c8ba53251c257c760638449e27510713a91213b2540abe0b310a2c5ce19986d4951d45c50e3a4f9253dc4e0a24e17c7bb6ca42a4a2d0e532511b4f8e11125f28eaf1c2a196cf70527252d2792892ce6871d81cfc898a5c1486a754626ce11c29d818819ec414f6891de206e14ea0481a2644d035ca355f23)
(br 148
(k 8 5 12 0x3ecf493a2616cfb050979989731e7f2520a4bdf61318ea8dfe49e2610e27f1d449faff8db2c978c79f84fcfc3f52f9fc74a5a8dfe4752323aa38b92727efd8dbd451a36af8a911b5493f12b25a1a5ca1a2249636a37f851a241be6628d3f8da5dfae708b7e81471da19c27ba6844e867b0f7374b8e75754b2969d0a98ec6e6226ee149c7091b9391b54cc45485f93c8d3e12521cf6fd2628ed0c4b971534f69b9fc0c909032c881bf5122263f5ce970e7819e649e268b0739f5fa893a8484fa2a749388fd44c4491c143f492d0dce22c754966e3f68e4846f1e64c6474793c0c93c4cf6206e10fd385713da2c5181ebd51d38a2502af)
(br 153
(k 8 5 10 0x434276064113a31d367d1254767e51a1c919de204a8a1c8b7a84ea0451a1c3be7e8b8e9b425f1393a061ff170ef45c341be4f117a8a30c6559113be2e8b055c45173f7e8a31de46cdf6722e438c737d4465877b9e2e55a2e3a891139788e98c36bd5fe44d030ce710d6f30f324ac721a8198e9b3898d1a4443fe2281a347fb9c97a421ce9793e22fd023626cb97c34ea0eb1b08ed45fa7792c89a1aa88ff19713338f3222435ea638da34818f55584340cb644c2a65e43659f4de97)
(k 8 5 10 0x10d3ec4ad434fe3aff11d14497d851621b2f3ce4f1325e47444a34fd7fc6c7983acbd2311a4adfaf38692b0c640c8c3f63612e6391bce0a5049707da0a5efd11d45bbc8e87ea1b2f3a8972e4516bf0d79a3626af1165184b86377c6e4a7e877c4c57c8c25f1348ddf1b86b9c47433c8d8e3cc46c4c22e2679a2490d341367577a4b23578af15e2bdf72307b32d162ac90abc9786592a2ec22a43aa358f139f891a248d20a44e7e416467d13fa184fe268b77c763711)))))
(br 81
(br 143
(k 8 5 12 0x50c39c82d0cda2226d8e852ce73fcf6375122207b1d38aa49188920a739b5d226a6592844ba46124a654da747488ac6e2239e3a0e78d98e1a065aa8fc79935869298e97c88a0a4163a4550d84a6d2a19c74a4aff0ca0ceff34a6d3a7b22a4be3a8693124ef543672212b322f2f4344aa764a8117219ce92a422622749b67a39c7b1ce3dba53a4152713349c2474f38ae54544cd61a751d218c46e565f8691b45dea20445d1b86acc88c5415287a88a9456364760731b78e71ff5f0e227ae9434be7521a40e46434e98abcc6e8d)
(br 138
(k 8 5 11 0x3ec7d84ae975146deb1710da594b0f57ecce36e724e424a5a13177a886a4b4b73d7c9293129692c6d96267257380cefd9b9318dd2c929258d9251a51745ccdeaff24a496222242249e8b0496469b1f9edce09f17112709ec2a26711a8b424449063f8b94d4cc98d2dfe817acbc748718e8a3bce1a7e879ba53a16439ce208a717ea24ea1a44366a459c445dd292a1248cf30f638cac98a2e8986d1d1a12f93c3445bd43d51a22c97c9e1a711053483cd12959a61a256437abf49ba2ea593a0f72ba3c9502af)
(br 148
(k 6 5 8 0x1f71d11d38cc4888e78e8e740a542bcf62bea67eba4388953d871408ff39c4eabe8f25152254f61ff4d2562a69b1d07b38bf5094087107f8da244a9ec549c21e8a936844c5c1969b1b7ea0486f5)
(k 8 5 11 0x434a590d979059393524f059192388bcc0f384d7e4e1fa811fa43663275787b2623cd1b0d4444d89b918f54c6132797bec2a42769b2b8ebfc3f512a5a461fb4f88898c34fd0289ee9a425313aabc1fa7b21275a6cbdce3cc10f1db7d844ae22555ea4941d6634b739fc4ac877aaa482a9612f2b8892573d0cac887535eafd7fc6c24b23a79112348ea236f7d81951236a7486a3a48cda1ea331ea634bc26063d486844d45eb5f8b9171fb1b2635f73879a5c339b44352e7524a869177aa047e90945d023f978a6c4439e9ab90a1a431b73cc440dd2fd22220426a06f312b209034d9c52f2526245e362a4a89166d4393145caa91745c752540bd5ff33))))
(br 101
(br 129
(k 7 5 9 0x49ca5a4623b091f91d37d3c7e9353f47e9371d438929258e8fcff3f1d213b359189ac8cca4c4329ec4966b23a78750594a86f24b23579ed361c43ea62e92c31d44c7c579121bc38936af3d8f5a084da4ee94953a24a7a9ec49637417e850d37311274a89754bd63b29)
(br 141
(k 7 5 11 0x11d0949668e37abc948939a60b1f0ab86cbc2a481218a3a5f134591f1ea7ea0484889a1a3e630fd999338f94cfee711a2362a3f431d0d12112225cf430b61f41f67a38a548d11b2537accfe50c27aa973c4d16ff)
(k 8 5 12 0x84d354b48c42686455e6fb0a647e46475f624b231d292a131579ccc496121eb099987f13a26d2584cbc258f697c9de643486884cf64f2f08d8884be4f2584cfe269712e3f52782a22223058f92726a8fc15d22349392788927849f64a25d4b48c12246c566b2f0871f8691521b2f1224fcfe4689f9fe7a09d3dcfd2794c8df64741992b20a892569d3dc9c489123cd21092c85e7419ebf49891252479cae2a102f31027d9ea3626af0a9999157f91d4a48a87f9398df62133d13386cbc7492f2964264e7b9289ecbe1b4d09291aaf93a3e4250d97c55e61131526e46cf48fccc7491fb091f12a486835f21b2f9ec9c474fd4483aa5c7fa54445fa899ecfe268b)))
(br 61
(br 126
(k 7 5 12 0x39d0346c26e4e22636e90819071ba491b40bd44b9360ce8904b9372f799a4e7869137491b3ec37acdeb150b2748939fd1318c2d9273fe043ed13445e659505b6d0c1d5e64be2267449c225ea79131b236e71664ad112cde60ea4989879a3502af3e8fb17333c6c8dacdeb3d)
(k 8 5 13 0x1a4de7f07f22e1b350e292c9c24a9d22e3f0320a1c53d09d11333a369b155c92b3850908fc8ca4c4d1ab904dd3e0a8192326e3e7d92923256a2c4c97c551f25691a2a48d058fa6c25c46c6eae28e718a8aa9bd238fcd61aaf1318d89d1273e9274ea2463a6e0a24f138688aa6b2f47ca7a3e4d64f0511a43513135791b15e4bd158dc35ce48c23636ff7a89f9849d1414d89b82d0c4953182c9c938a54693f4d88b5743a9170d44cd44e81f95492abc9d4d83ec9deb2981ba45791345863a1a4d4a93f1ac7ac6d134693523444d5e8dc351d4487a89fba48195e95c96ba7d9483d4da438a83e9eaff44c1246516c8d89a2c708614688d0c75d44b1c9a89746889bcc9b0f33091a44d16633eabc7aa2625446ae4fe212f39a84752a7f2268da1c6e7b11))
(br 116
(br 51
(k 8 5 11 0x34a1a4551a9b08d4de2a234b393446c4e1a8911b77921237057fcf4235e63ccb344845d366f94897bce7aaf13a48e1a09a31a341fc7526a440be751f5221b53a419e89f9e71520a2761aa54d93d0ea2bea63cd1320c5134c1446cc618c938b68b5294508b77d06270d44c7c3fa468f9119989b1271be368397891c7c4a91658c446ba9190d1333a08246371527e8fc8c31ccd1a1fa2288ba34da830fd22d122292a0c68d36ccdfef5)
(k 8 5 11 0x444fd1251b6bb1f11a82894a37030e740e2e5554fa1cd5fa46c52abc46c3fa2e233315e4d5162bc8ba7c7e1a891337f8af0a59490e0629457ca60a40d15468a54cc57c55fa2bc7992f57c543cd0345cce1a9b2061fb3f39c419291072781dac7e25c8b1278ba0d2397841a341170d41c9c9284bd07178a84fa0c41c9e52fd8dbd446935988fd9487e9d5251fa27e4e5b4e86d3f58e113112664314186905938752246d81a7417d121672913b254f87511218ee2455e64d468fd12250d126373c6cfe24438a943ccb337a24939361668a9bc50e4e39e36819fcc68d5793107a9b663291369395e8991373c54449330f39ac6e2a40cf5434da510ea3fc49e072913a24a9d82c7d4a09d94c0e6247c8f95ef38ad0d1653))
(br 121
(k 8 5 10 0x43499a4e49c92cccdf5f125a1a3611a1f52f2599bfc4351225f0d4da52484fb2cb2521a2ccbe7aaf0c61bc632189e91545c164e4449194b25053869258aa2e664e422b3d44d4482a7b278dc7c22d1a47c8d8af95a35055c8a515f2b15e40d294b94a9b14a1371557bf49988b8f90914b1f8189726c296071f57a364a0693fd3c48e13031161bc51d1a6395822e5e914dc5452933458224de234c645cd49b57c7e1a71)
(k 8 5 12 0x1171f72909759845a3666e705752929252a599c0c45c4ae9b1357846ede5991b4bc46670d12f8b9f64fc6f495498d87fc6c7f87f8ddce2a45c4fa4b1b8191b0ff8da5e8b09b3fa943f9168925e446a2458ab1de638da5e66f50a6d8e364cdf631c18e7534c862612259c6c5987f4bd133386913495290978d9f61d437c6d050eb2f89cf55e0ca4be3646e52a525e8da2e94a2414b298b9374a4a5cf6377311d8dacc0d27f4888aa7f3d3bc4088ebbcc71b4b863236869f47f8861f4c67f5288ba45662043f8cc26cc68b44ccdea67)))))))
(br 101
(br 70
(br 138
(k 8 5 12 0x48c578af31bcd193d4435e611f4dc366a26c59d6447d567996479d04f53488db9cfd12779c45d24bc48e7efb166ff8ca444b888dc43196f4d3f8970d27f4e8989314666aff14637a5c828e928a4e2273d1fb31a09fe3627f2303fc9dfaf32825069a1fc7b0b68d9be0b13578799648f9fe6315e8f8af4fdf631c98c6d3f7fd844a88ea9a518290516e255fe51a0c4cce890a318dfa233350c67f7d851bd52344c4be7a3d64a4d49a946daffa691f3fc1d55a4ba2de6a9)
(br 143
(k 7 5 10 0x45ccc43913638a79671b92bfc798f35497104a9b67a1d4b7259a8f31e62b49fdc4b6a9043ab479cf4988a99e9d4a2898ec0c4da6a4dc9d0be7126cd24f49b749038c8af244579a51959c3417cc239e9e9589e97c46d67493492303798a6dd221c3697c9886f89abc3184ecc43196e115112f944a67f11ba48a344e62918af3a85148cbe5b12746cc649d1b8999d1305)
(k 8 5 15 0x41079c4d2b110c65187da7e81c75230df1bac8828d6b34a88b10522711b7d24fa6915e2bc67124bf1904b966e92b23ec366a40d1b3d41248a40a5c898ff4d636b388a441fe06226677f89ac46be1fc5506f568b33ed342f8b331cfe17cde4d319254651122625c7f97e3aad15a0dead4b9f4eaa902f98c5bd066a3a4a698cfd12ee72363ccbe46c5f34c4e0a4fd2f46c4fd8e8daac9fa0b13889110c688893bce264d4631fee744e37050ce8d94b07f7fc6dce3ce260ceff26a89c0e7f1d28a2445844c66552271b4b8fd2ee2a63b1326afb0ea428e94942248b43c666b039f82de26819d44bd2e2c71133bccde3ed1310d29adc3489193486c45d23f428c7414e7e4fe274144a1c0da88ba4a6750972570d268897ebccff33)))
(br 64
(br 148
(br 110
(k 6 5 8 0x49c29b5193c4428e5e9f93d1472f9284cdfaa9cfd2f88bec474fa22d636388b9f8ab2e6b328e36ff)
(br 126
(k 6 5 10 0x47431e9e4649757cac2be6e4fc534a357a7f278cbec47656119a5ac689638c79fbfc7f8449d43da5c4f62337578c4c667f03098964ab14655d2c7f9ce0ceffa69bd121bca35986f27e51b9d2f1b)
(k 8 5 14 0x12b1ff314649f9fef54e4286567a92ba18f55ba33250b7256a950927152ff7a8bad2c6b8cd3440d2b3887519c1fe861f67f388af378ff3390e9a2a4b716e5495c25671218967f1bc5199eb63fd039f93f24b4d125a6a7e670af79cacf63d0a19e9ea1133da688ea24254a19e8897ace4899f62127f8ffa3cae87253f8f50693f9ec9ca256e4ad4929e9587d92dca82cc491897bee1295bd4e29d23a47d0329b3d39423a654bc94a688ebfea2f554949152a6cf4a693f0e29fd3606f5939f48d87fc6dea206472971b39d1607393cc67d17c51a1c2dcc26f2260faff2b8fb27e27f438dbfe3a67448a917c7d88cabe06f509d19ea7059185b93a610f315d5e0578cabc868b1fe20b278999cf6ad)))
(br 130
(k 7 5 11 0xa111395a3628662fd1317e863d9673271ce89a864c56e57cb788bafc4e4f09081cc626147349cf392dc50656fd8d8f39391114f8dadc798ad89c9ca2890fa276560beb75693110b3d28749348e74ac52d2759cf6122273127b11292738675b88dadc989572731ab5131f)
(br 136
(k 8 5 12 0x25f0d1139bbf49b92f3edba37435aa46ebf6c6c729e29b199bc0c535fe978b31ff4dbb8e7112a78f53f5ff4d0a17faccde3d6124dc84a32ff6ec6c46eea3ec92d7c7f9257dd0d161164f2dc7f288a111b7aa2481863459f61248c2ae86ff23a7ec4d8e1fc9ba2c91bec7e91d8cc0dbb3f0fd21b131fa899ce7faf8459baf339e9e24ae723a86c4e5e3d48b11d4494412cfe430afbd67a29aa93e881c963b090d21a4ad7db1c3fa06dd9fccc24e7d2b64a3cd271173f8e893a32b3868aac6c09bd55128b93bcdbb1f)
(k 8 5 12 0x1e727464939e6631378cc4c2134d939e77f037aa41ee9b27aa8919bcc63cd1b84d3c898a9ab8a348c84bce4e425138dcbc424a995a0654c59d9c448dd2fd0c1d62622d2131aa636ff2121522a6ea7f296c7286466268b7f9232e27528656632871ba2de121ba5f2968b25d5208b43a146b8cd36073f14d4e8dd534f339e1225c21c754e9e67f7e90943425d0da6c4e5e2a45bc248c87530c4c1f96e0fc45ade9a2332343c0e7f3312795a721128b2e22a47fa5a8e122a454cc454b1dfe2745ba1c54939989bc54c8c9fa4e3cc989c5534f0de49ed24fe7222d52ad8184398eff1e63cce227f4343c0e331f))))
(br 58
(k 8 5 14 0x8da2a910ce89089cfc9e2a4fe8b06e8e5268e2970fb6ea1ac74886f06617cda1a4e727a5d12ab0a32f91f22d03279232128accc374e922836b9d471b3f8894cc448b64d484d967a4f0fd3746eba48a7f0dd48a2e7e8701fcf71f4d889a75310fd988f640c98c256f3d50898bfc16f454c55b1f033c7d6e55cf513050f64250a206dd0e58c9150e13c89aac25d567d2aa374b22dc22d6e1ff1b2fd54da72844485369cb3d2062235531b761244c93c7c98ccc899573f8cd0c9f99d1222c3384f45a25531d0630fac70fa7ea5d220fa489bc8981155a712f8de9744844c0c7e83d94d3a7f07da253f2787b374fe8b5b88ecfc113359fbf42f9ba488a27f13a1cb1da3a8c288ad14e065193c48a2d0f29)
(k 8 5 14 0x1298190d8da1c18c18dcf1b3f83888e914ff1b1fe8f93d9ac0cbe1ec2748b8fc0c8488b73c6d6e8907b8187a83f5cf1b3298c7a9157ea1a2da44fe1124f0fd488e7449fd160de7aa5c3783897d2e8955859c24a315d8fa2c117376ec0c455162254639c504e7a18dda9bfc2525b6ea474f3fc6c2846a2471b598fd1197eca46e93648cfe1f7431ba91b2cf6061fa4a53d6ea847e9156ea45173f4387f0fd2dcfd0912a4255913f27e27607599a9143751695aa9593f4819299fd0e42a10fe3ee863d51f8189fc0c81d0d0e2467f1169392381c7de61ec989ba7f0ce890dd45aa652b70be17d8eab8e898a84ff1fe3f67a13b358f88fcd647030713f54645815566a10632da24ff1b07d63a3644aae0a69))))
(br 99
(br 121
(br 158
(k 7 5 11 0xfd089a6923a7c44215223ad42708851c27b34a7c12b7ea25fe57875c747f23234bf50a12745bac35897abd114586b12f57a2e324720622d5e635691d24a49613031639196311256d366f111f6978849f72923288bf512af3da045ca324592b113332131507b91d3c5466653c7b4ce47378886f1ac7f9ec2269b098180faad939d68b1272a9123f4fb0dd0243511b1848e56b91fa89229ed5e8d)
(k 8 5 12 0x8184a85031024f8ab46c44508a798e228487fc45171d0d625e45a96922360653c9f119224aa29eaba888545a36230d15e2bd42748af494a1958a1294578a5819f422c97a5c4fbad022bc712854afd20650c763220719093abdf61d61ecfa810af958299ee92a58cbf5120554f8fd0311622cf6af56ca438a32449160fe8d24699bec116b956c945c949af91d84cae222b4a50de8d14352e2e286fb1f74b9397352e5e8b02cc6502103277d8a6c647e94786a951222c4591222ce36107fa69414164747469ed5f15))
(br 126
(k 8 5 13 0x3fc88bec102ab2732b3ee23430894dcf62147b111224f68d57c0c112ab88a0a0d3110fa34c150a3ac3491a8933c4c4de2e3fca391a8311d44870a04254ad2ad1a5b9f8fb45c4431abe8612b2f14b3f52452a3a0cf3d3a60aaf89c549f822d0250d2e2e03fcd2894099c225020ff44a06227bb18594a58c9c444902af15a8b89fc5e5e0e2691022262f2f55c46862944a9ec9ba7c358a1c44f649d3752abe0729)
(br 86
(k 8 5 12 0x7110a44d1611f4a51193a2556750f681a2220a4108b899ea5340c445ca0beaf4892f226af4598e4e4cc1edf6af40c7da06266f515e8b31c7422e7dcfe668193f3888ba2c48994c7118c93f11588a44445ea19d226354a04828a92442bcf7059f8408b992c14ab1574315686cbc9286b22c2267e5b9e86b16e3e578ce2648c3a60b133d448c8bc4e1a7f9133fe3a2aee917274c8e0b1f26605f3dc8c18c55720ea550633d48c33c55521047faac8f90d9ec4d1311318ff0c617c308b9444ea1860b3d3dabe068d)
(k 8 5 13 0x37482a2c3a8dd7088b44aac559194586b22c3fceb9f8714594cda2cae10ff9fc65ba8113d8ca0622b172a50511f33bad068d2065c915232b92251a3ad15031cf63246427d068a915aebd4e26d2347d89ed8e464de0618c84c8d031492308b34d0c3d503a4b851921b75027b0dd9489b40d130d62983e9c4f6698287124a91cfd132462a454a0cda40c91a6dbb111039e8914dca4ea24289094cfd337fb7422f3599c343887d4dc149e8dd4163e25e266ff4db748f93597c362275558a6c0d1322226e3e27f1f7282be2f358ad0c1b66616d064451f7f8af466272f25e8990357a144fc98c7e4627e2253f8aa0ca19238a90d21a2249b1111236bd666638b8891113d512637f91f21b11466266709b8a9117f88fbfd064449aa3221a893fc7c84a3eeb918f5414af1133d819ed1ae9))))
(br 136
(br 70
(br 138
(k 8 5 12 0x3fe864193d79a2c3e91f4ad2faeabc9b8f39e877cae9b1b25e3ce4e1e6a8c9dd641445bce3616c79d8c3ce6b27059cae0a2ba56c7de6ebc08dc1fe361fe3be4e4de3653458ad49c7fa0b1b2d9231c49195b170f645bcd5e631de2ce561173d3fca6112249ec46e7a919337f94c428fe833a8fb246af2467f94d5b3f13d3688fa0dd612f49ddf4349479a360db331df1b29cf414692ad45aaca1a6e3ac35acc5363657bce5622c28aa55a1e69fa2ceb1e71b123778b379abe7a91)
(k 8 5 13 0xb3018f06ad9196c2b62727113578899ed173f1415461a4d4ad9fc6ca7935a08894667256d13a287127e3ce4ea1ab64aeb0fa19c33c8d5a48d3f8c8673a43cdd61e6eb4650a1fc74aa437baca63a4ce6b1d25502daa5d6ad928eb0a68b2569391929aeb3aa44af89f569131386ccc978414feb314f37bae3616c4fd4f8d9fe462bc57a2444cea3cc44e1b1f35bad5a1fc44d033bc89c6e7e6d05f8d90d8286f57acc414f384a3606d89d7c57e265b1deab4590347d0646c83236f310929f1ba6c14deeb428ab3a4578f38dc8c1071b79a249f85f0a26d2d837d5c89d7c57e26ef05720e7f0522bacce1e6af1e63cd16a888ba1c6c79846e6a5182bac2c73f92c0c2069fd75fe20aeb379031cea1c6c81a24fe19c16ca27d26ea194337a5e1170557475c36be5357c4cf73d))
(k 8 5 13 0x4342f87b509a4751661a5d3331191fe369181fe6add2148c9c2ad0e12f86d3f9ee7e0ad8ecfe670315a2b66627a7d13d22a48dcf1d548e71fcef369d6121fc3f90d3be461f47987da0cf477c762a691ba7389baa41fdba4ad378ad5491b9ec2758da8c3f91310a5690344cfb3d0ad3d83d9a63a6d9f83cceb1b0d21c3030ff1b15f23d0ceb3d6e8652b45327e2da6f1b13f8e88ec7dc21b51d11d7fcf4d3338aa2c0ea8507142a0c3aa45d60fa2162ae112777831904ef8f91fa989f8e244dde858e88549c2786d9ecfc9e8da3bdff15979d437632448e11ba9e886cf626ef429a516ab086a2a8375886c7d154583682467f6e9d4549166d9e94dd23743a8db3d1134541d62640dc33d459f4f64653327a1c49f9ba752da2d5a9f))
(br 130
(br 158
(k 8 5 12 0x8d24aaf1032bd1a40caf27e4e8b0929ed5e6713e10e9d3483f97ceb3a818e366f236e70fe2bdd61d4439fcbf034688f8af2fa34ce22c4e9fd270af39cfe2d822cb703236e71783fcb7031033fb9cb28d3dba49ca4a47eae48e063fc3a869a19fe36a308724621e8675778439d4819f5c22273f22a44cce434b71b226e712748e3603116e7e7b26eeb45c0c3ac869f51608b13246898c65b10344e928b3dabd1aad21a2868b11687778e949492d5c37c6c3f9ec1a64ab302d9bc752083dc6c46e3ef31163dc0cb226e59c6d0d3497d1a85)
(k 8 5 12 0x8d48ca49239abcc8ea1451a4e15e519c4468b386a16372b09ac350a2348521a2369253c9d0ce8d9a9c5e689127a1927243259890315731abe46112384f672c4c27c2d9ee4e24a7ba1c0ca185f4686722cea22d1b4498e7ead0d22471379874a350a26a8514911a42cd63ef34491f0d2534853dabc379498f91f59c5291b6113f46d250b1b95827ddf49116439219394915f43779d423f4323f1b03d944713191b919e622e9aafa4a355b15))
(br 112
(k 6 5 9 0x11d50c64465461baad8fbfc6e8dd7f83893a46c5c242750ea988a99fc750f4356842a7a1d55b1f272a2a6621e7b1911f4f51691c75e703)
(br 82
(k 7 5 10 0x2dc74e722a6ec7c6ec0c505de4aeae2467f0fe3bd2f8ca9f4999822d572f15620cea2ce57358fc342870315740e6b0d09a9c64a07f38c95ff1fa7ba47f845cbd579987da2d4215333c6c246eb95822eb2eb11611685acc6e330d8f845c744ea4a4764e0e29d9aa474f08545c643888545cce06f3)
(br 70
(br 142
(k 6 5 10 0x1132cce72571508b208be1ce89d0c493d87f923819050e3fd573d09fc4d1648c8f913133ed5e27c05f2dcf4f68b13d45abe06ad08b429238188b07b9e9166311f86c4d5ef3)
(k 8 5 12 0xe71ceff12327e879ec0c8c9ff15103b8877d5d03b58ab739030b38fa076b8c88face570d10339c81c7c81c369e1ce39ca31b1698dbfc7382add7572bc8db9ca70d23e7591b3ae1b039eba41ed1623684baeae46c8d86b46c9f75c363e27ca7c7c44d1413b1f75c960652d1b40c1ee8f0d046d666386c7c18e363a4853d897c650d3ed171557bcc56835bac358593dab48d9d73d818ef237570ad8d8afcbd2b2a32379abc8dc0c2ce7a27aebaba073311b428578cf3944844abc44bbc0e2af79831abe475156c7e1a09a3fd163fd573d1168d83dc4d0a3bd1357855c6dfead08934821a878fa2c47dd610f1f45cf50a1479e9130c645d7d5b0d57bce2b41))
(k 7 5 10 0x8b116ab10d4595e46c8c827a2e868781ab41ad274589d22e0657bcc376064e89d798a93be360718da12a1263030652d8ef4ea131faa8ef4cc4263f2307b7f8a984d85cea308b559031528aa2caf79886cc422d531524a43636485031ff25988f38ad548f8fbaba36455166308dcc5fe2373d86b9d4669)))))))))
(br 78
(br 143
(br 91
(br 101
(k 7 5 11 0x9b869c4890fe425ba48d12990e24490d22533350696e87b102671024f49935857504a67f91840a244ccf46e8959eb944a8409ed43258482b5027b0813dc96072904ac269e4a55a1fc9192981a127b509030ad9ca524a6126744c7443a26748710e93fa066d918758a84a91348d43090af4d90f50ba4f648c56c7414428ca6060713fd5c6789cc51305)
(br 95
(k 8 5 11 0x10f117a09151330d9a9258e9fc2828eccd053fbcc475259aa6c1bb0d0dd86cd44e61e8bc76664946ec341ba6987ca44f47787c7419d0f4fc86c9c9a3bc162616c6513e82ba44a5d3310811d6522666a137418292912a38d063ac107724e6f829170de818ea26068b10907792c0c6eb943960675948568e3570fea110e32cc51522e21d423ce1ac121a434821c48b9e65e6275540a263a21c39206e91d3311d31508b7492727e3a48193c0f02c10e72371340a260a73)
(k 8 5 11 0x474439dc10e813b8a4a067ae10a310f038488210e810aae93bc1437546424fe1fc43d0951d5c4a93187a127b8e894c94a187b89cf43da1c3d895439760aa127a868399dc87a2f130f39ec551a4346e8aa999a8aac265243c869c48696920c4c2985989a048690d5a6268d8e9311e76f08b28ede24644e4e67358be0a892069a8e91d3035289accc4a947231c3098a8711dc1c5d2a51121c54b358684ce2f0d0e1454830f21a4a9294d6ab038e8449cc435e63ba2c3d909288a08e98ad5c9bc9f02a312584c0e0a9b)))
(br 81
(br 100
(k 8 5 14 0x20c3bae4134f6065c3eaf31609312636574a243da548290f45e624a93d45c6596582a470f74c54286cb2558226ab922e94a56731d2b6828c18e841abe476762961ec11235ca666b0d1234541050545c7fd0d4a775c850d4aff4187b13e414ac943fc869fe537493d21e74c54134879dc35128d21e1452a196751ed0f569237489acc4ad13128a563a05160a544c4ea254f6ad0b23089534ba60a272691dc2bf33414d23b20c8d0e71361e29699c8e76870a20ecc27b20a569d61a10d485d2a5052c85d256a1c21c75ba6622a2e9529d42bf314a91d30943107037f9ee4a9b)
(br 92
(br 82
(k 8 5 12 0x8306927a2441512570396067fa0e2e4d427c0c97c349292f869ed3243c8926b0d10725829dc819e68285b3cd0593a7c9292524b1dbe935305258a91512192a2b4124a3aa4f1d0778a91d9ca364cc8da427d92cd61e26246e8325092c5cef1d818289239d92548cd28ad051d23b27103a78c18acd61a2571b0baafc944d6b6b89123a65727292282e93e96957e4b43829fc3062a8e88dcd51d8784ce37351172f13297a261a2627725698ba60aef)
(k 8 5 12 0xff48d151ff2b10d43e72ef0ef40c1c4b6ffaa9253fdce9f091c9543329437787b1fec124a434e277d54e74f9d42e91222473d0c60c3dde1831526b2709eb044596dd2ef11b13d3fc9d82e74fc14175217291b92a4e24690b94374ef25434fe1dc22cce8924a711664493d86c9c44a6243c48eb30d9ebbe0a224448bb414bc224d2672aa05e4748d0f2690f579ec436aa4150d1ba7c24f3d82844d4d2f86bbc26881c5cdd2389d936464143fc6f25be9fe6a99))
(br 101
(k 8 5 12 0x30486cec848ad22442512711127f73c142b5ce7f8af23a474dda0c9cae1c4348e689053224e63f3fca42c271224ce3a48abfc4d5fe1c61a511d27503993669388711b5d223ae744c14ae8d1ba43d121fe4a55a235d27133aac48dde41456c75351098ed54424fae7045c0d372960881a131d0ea22c143ab75424549c94205b60d56af1d23b030a18ec2498a76568a14edd30544a1c21e6944844aac7f5790913182cec46a0d0e99)
(k 8 5 11 0xa4ba49e89b3a64a1c4a393445ebf098692511b0d4c94926438a1ee94544d89b1c5d30d52d043f8a11c5278487d87875206a51fe879fc97a6e4b2911b92a2a07d5289f94c960626429e7d52c9452c561e22477a64778673e932a586cd43fc849d64a4a91a43531234a54d82b64b4305756c9c349ce8d10d97a52a50f39ca1249e529f38c744ec3494b410d252ca5d22951d8693708913e9577c248189b9b9094a8e90b24ac25df819e843dbca11de4fa544dab41670a4aba6621d2a50517789b4762e23ae71791d10f4b8184c9dc8494543938ac38ab64b05))))
(br 101
(k 8 5 12 0x87c743dc147120aef21e4f64a24b0f0b624b5f43cf72782923092cf47f0f8e8b93fd0d10f449ed1a7f089288b323a8320a474ad409067112b38a34ceab06e3a891c3d560389cee982a1a8b0ab99c3d1a08a95e4a51112195033cd2a7b3f8f313f79a2c328da20a51135288c2c920aa1278348dac145c0d0e9b1054492f4c91d0ae712cca9a0aef408b308a33a251a21a2ac9587c8cf31054491a734d88ac943a5128d12b5987144a04fe13240d4491a5e11b414761b13092a52759b894d7c4d93f4e48b3591c0c3266a3a95f20691cd53252d5b103230ce4c44dc96835f94c3c434b6505e6227258787f17274a362a0a4949879febf1326e54e6b0398889a3440a1ea5d448795981cd4264ad89a974391c14f6af)
(br 96
(br 77
(k 8 5 11 0x3fd1521250c9479894c8e1e12a5181c143bd164c4ad87b84358c23b892925a1c0e3a43c4fe4ae908b40eab0d349431d68308b82a1af324a3cd1703379051d607d3093e07251254349a26b293b9532252a1dc8693e070f3db244a4c902930f919fcd27192894a0697c944cd053bc55d20f67725e1acfa1dc92c0cc2c909e3387799c4ee9219e67233ccfe1e667459a61aa529206752ce61a4148bc36124f5032764d4490514b0d01746f05389ddd28d)
(br 89
(k 7 5 11 0x70a0c93899bfdc23cc5ca1a92c6e0a7f21e938ff43eca9e87f9290f0ff430e642657278e86924b432370f24a8691b3b9253392539c9e0a1a43fcedc28108982844cd61a20dde375c2991173b91322e778692584834917476270d0e789a370511d1057794cff3b22675c3d124543ce7a6066a8ec34a087fc6cff3b0eb45cef2510520a7b3fc3d728d)
(k 8 5 13 0x49479a4a4f26a4d61aeb24a70a1c416369190d999fc38492c14821fcca27f05ac9350ee9ac35d67307719606194e14c9232466b1c2653f9ec434712d9032667a22aa538481cd4ca8b08175923266385058dc4c99bccfe105288ef1310220b13194a3253d8e112975c94e69521a8287320473a2e4e1724a5171d12a40d930570ab479844ca67393852c35d65044a4eb491324a693273860683082a04e6295494192541434d4c8ac9c6f0fa4151d9388e94992c0c8aa824a515749f54a832522531d8191d8284a45b2532581a0c4a60682a2e6a9f3887109a46c4f448434d3415c90d37a643a90f2b85d4ca0c528b92d25c9a63a1aca187850c4c958289fca51d27f05a18799a51b04ad6637050a70f9aa1cfebf)))
(br 100
(k 8 5 11 0x21a97865206eb92ae449e068a8ef49e1a26292c0c22d4aef82ba48ea1a77881c15c2ad1c20ee894c898a1a1dd4a8b3add24950d13f3ae2643e46ef091cf68643e3ae156aac4be464bd121054493eef7495a0de991d27d5593926286a6486a0a23626e9123869239283fc15d221a8d195e6b91d27d21a8e8a1c15c2ad3dabc26323878a514a532464a4c27b818928759752b238a83fc8c73848dde695299c48e1e3a9ee1a2066b0a648e766920620e1a0ef0f40d2a7b828255d30507b14b278287594a5d12a7b81c94112919fcce5783a9ee070d7984aa068710e39d171524a81bac3ad034a892a424f309ed5a9b)
(br 95
(k 8 5 12 0x13f09f03a98dd728de8b0819be3a4e42ce372920ab94fc9c6e89f9288ad0c36a6c9f8282830581c9c11329113413f90f45c8ad6493892c0e872904fc0e4e8bc14e2830570818fcae1f517414d24f38a6d4ae9081818eb40c20a5f606835ca7e6a1131d1128ac1449471a8a048e9290e289a991d43a94fe1122560a8a9fceb0d243512a54dbcc3583a5130511b81cd5161130341909045c0deb29141818e9167418d8b31166d083abc864b0524a484929336e9253d6521d289828cd163d5254bd074326243dba3ac4bd4add1d61a5ba8b92cd4e21cee92360ab410aae919a2492887c4e52207412071b9ab748b8a9a9f0d9a9292526f1256ecd606206dd799ac6e8dd22a0cfe99)
(k 8 5 15 0x3b8ea7186881c9443c3682a510346d4a254713dc1446c6e9de269186d48cf64186523646e0b59398899951638446eb277819254343b92b4961b3575a648291d0f705939051058dc0dc2ad1d6528a582852c14458ff41845bfcca16e573538892c0c0ecb6830d2990eb9293586a5671469150e256a3b0370bcc56927415030679290997c8d321fc0ce8979a343f91b6e88bc3498c146f21f3f44a64e60e23fc143fa4e4fc49647438283bc9438a361de4b052ab0d24b0f9aa64435e60bc4f4490304d4cc4cee8d08dc153248de6e13dabc7f83b9ba43e570d9a8af2b30f82841cf427c7b3b9c413cee8d928709ec2453e12b2da6a711322666a6f46bac3e89912538a3450a4b053dabde6b3)))))))
(br 138
(br 101
(br 70
(k 7 5 12 0xf50e27a87e9645595e1d61e1570fa09ea71a49a426de6c91e63cd5e1dc298b275878269c60ae907f3591d11d7ecc48a2bc34835369fc578749a434bf4fe5709721dde4d4f30fd3b95d5e074fe5ba19053d498a0ae903f92e266d1497e9d24f44d829dcce890d63386d116ef4390f1fe4ed0f829fd662cc599cc389ec4161e49459899dd5eb9)
(k 8 5 11 0xb91733b286255431def57eaac7e909a1adc84842666ef13f4382cb04fec35c87ed247f8fe1f4ad61b04115d291949d43b84bcadde2629b06725cfb2b8784aa6d6e15a1852a876082c90ee90fe4f5866709789877578abcc5fe22cfd77d0c212b73d877ab50e51448288d28b02ccd4ea09a691d5827f1fe5adde875cc1456867448ad238910a21a4f68957845ab5257f83aa2c459dc3da261e07b9595b928575790d97bcc4389ddbd46ff0569d5864bc5728c3a8e73dc8eb60eeab0ad28877489d6670f4d844b9c878fc5cc1443636424f33ee7e08936a8dfe870ac90c18735ac965fa43c919e66912351821c8d36e7748ff3a572751255c9123ee8625c4a8fb44c9de63ecaf11d21b272be970f919ecfec9))
(br 122
(k 6 5 11 0x94922e91439487dd0d6e811090b794c941063fd069222e5911b2ca0cc29f652fd1490435186746d1622e8b2d964b794ab5023bd12c3)
(br 115
(k 8 5 12 0x46adc778ef4388784889c260ac12664d5052690577bf4415fa192c1898fd11328884c750264b067a95089a69490fa817e844a26b75f89b22e1354625e3db0c579273f83d9dc938ee1ea34dbf5930d0c39585bb0c44c77cf63a81448b326c52482a256f1394861cac91a1a9b64ab42b425612bf948a5425296092f0fe93a121fcb2a321227b09518514da54ad64c943e82ce7b3708d59cac46e769bc4e0a5287d10f3328e59c1459a957e112224b2a323489895235470f146087aca8d5afd0434753fa1f3b519251292ea544aa5f0d91a6d92e9)
(br 87
(k 7 5 12 0xe2891437e8fe97ba42b8e621a929fde6811e6235553ce4a24446965fa08d51c3c5191b1722e28e63257491d226f320a5ac879ecfb2692f234829e67b8991327650626f31471786bf445c2c9fd463ccf621e7b0f68d9b8a8cbc79a3626e944837a243b88ebece68126d5ac90ea3cc89c9cef829c2117929171edd27f6487b0e305027a24e6494a38fb05127dccaf2b21a893dbcd1ab9)
(br 157
(br 59
(k 8 5 13 0x1251bb31038a05bb591274344d61a7d3f93e28c519f61f491baa49645b8519a4349fc1a546b74088bacd1a890b78794b25e2667187a6d4a44c9582ba440982033acc96712dca5448831061074b87a945b8834fc15d2bf041a6e1a3fc7f9fc55c4c62f2f86a6d8221e891d69f10d9789587a6dd244d1d0c29b568892667593e26b338791c60b8424b312c90f3fcd212a4366b0f12aff99a6c2052a55e1a13f0d7e90f7489f45cff929fd46c909a8653a4fe83528ad0ff609fd3e13e2365346c141fd1ac15990f4344d26209ab05fe4be1f3126b0db98eb25f0f95a9546b9)
(k 8 5 13 0xe13ea2c1f5829721c598a1b04e95c9fc3f9134f8708e151bf461b04fa10245a8d2a29243d727f3a5663a470b042cc749feb93fa8cb73284fa34609c27d06f46acca73d10e0e29f758c33cc23566c14b90f10f3ea1d4630c304b6b30b97d8fb938e98792743ccaa33fcac1fd4610f438fe5061aa37e87f0fe45a7ab711a4f455ccec3234feb321e09a3ebf4205e72f3fcce3f446bfd0e234fea3609050fe48556c974a24928dd385fa1f67f86779c941649a1644390f3fa8e1afd25e91946295e62561ee96487d92f3f0c98690d79cbc45a6a6e8c992bfc74838cc4dd9a9313743791a438fae9a48b8cd49a935b6b261b0f21a4c50d388c314aa30fae91d2868e92872352c5c52bee925948b9fea5929fd829b))
(k 8 5 12 0xb744c7e96eeb08d5cc6c4a6364cdf67f2524c5298988926aa09c439adc94c4e36bf1fa17efd7d860bec7d8fb528c12de269f918a1afc1a49b6096e4f97efb94c9c425775045b9663f54151c9c5b820c8160c6d661067dab37151dbcfe14b1b11b2dd022dcb952d057f171d216e43536e98b8890faa59a852cd50506148e0a1170534a8d72ef0fd568529fd82183352ac11a7fafacca60fec91334dbf491966c114b136a5608b34cc81297577ed0455a34ce1d20c934d6d8323136b33d8348fe8122e434fa2526974a944d47b24b4152ae44a8b7c35fa3f47e9d424a695c912a53fb254606952ccc52c8c52cd43a94a44c91cccd3290a5a0afd6f0f))))))
(br 148
(br 122
(br 101
(k 7 5 11 0x4947f084cfcff1b24a1c67e1464fe467157891974afa4739494fe1239f9fcb70fe1fcf650d3d97c9d32fb07f55cb32873f8e807715ecadd5cd02fd08b61840b0dba205667f8dbfc46e620f7271861ee4f23af88907b5b89cc264e42523afa04399253da655e1438dcc5fe30c9e8b7929251133d4cc2450d0235c767f03)
(k 8 5 12 0x90a9437502ad10e21c349fc97a2ea59367152ba47d875c6d17399271a48111656cfc21c818ebaca581adc485177e87f07f2cbf6063f40dab79b86d38c0c818e792de48d86d99b75165988b22e1fb1b45dba711fd069928628df614a1c4ad0a320e961c55afd40c75fe494b4bf54325e19ca5033d26fe7f7eccc1f9fe3f5253f8fd1fa4dcbe66a38b87096e27e47370849fc1fe2e2043fd7e7e435bc9427f25409479087dd24a4a962efd8184bbfc1cc83107214c9314cc970fa16cb29f131374b253c71374866f40bf407b5686f50a0450a1c76a1adc27e06e10fa409124146d1fe5b97e8125641b84e20ffa1a24834c9fe36c3))
(br 146
(br 63
(br 129
(k 6 5 9 0x132c9132264a261cf46185d0cb1bc4c51d2e9ed2a5164a6c2856e4c8b7749f61a4993a6622655f4b93b55c8b9dc34935226189b5861a5d2990b679a054abf)
(k 8 5 13 0x18250ccc9f9fe15f4f4fe47050f36585454fb4bce96ab8af32ca38cb9fbcc32536e7918951e6bf27e7db2c7fb9e670905995ebfa79353f67611d5fb045fa933f050b053f8ec146092a0ca75508ee0eea1b057f09738a10b24c9422866b3d09f1876773cac26b43609dc30586658cb598adff1b14a2fe1217f091676095339e13470ab9dea2ff8d87fb9c9f1ff2b1f6bf99c4c2869e2bdf62cc5fc74508a5a96934f3fe364745fb9d493fc1ed5efb9fc5c899923042ca543ecac6096e771929b738c92642c89ea04cf650b2165316e8fa696587b16ea10d223b4b9eb2df6182c9166282710b35f9a4eea515357d4b132be32ca2324a50b275196619a464975362857e48d3316e6916e52ebf413bcc6930f))
(br 77
(k 8 5 13 0x7da2e45ec6af0e74edfe0f6c957cfc2bd3f15f09918af8bbac279fe26ec9578649ec45adc9d9767f0314a2943886269608579f48b10f0de73d7e069503dc3e4607e7b8185787d819ec9e6106f45965926b11625eeb192e70eb3aa8464abcff8b850bfd238293f3fca1857b25e72f0af73c8e120fac31862b592750835f8833896ea51860c23493dfe1855e7b14a5084abfcaf06f3dab5925d15e4edfe77818691dc0d30360a2cab0b68f6c181a943e903103459acb21f448c593ed2432cfa39ca9abf033da54a2c987d6c1fe5fcfe0628465cac369d4818a3206cb2cb26121d40fa2cb24ef490fa618c3528bf30e621f43ea8cb78ec0c1dd923a48b3ab2e1f33)
(br 91
(k 7 5 10 0xeb43d02a112a10ea18b8a132e1e651821468110f3b50cf42a869508878cedd659dc1024ccc5ba204f62621b50e9909f2c8389ee3a8161ab4109374e6eb01aa6e56d13999c4e703409330e69d9ac568d250c7440cdac34387526442626e705d389863ba3a1c461a12990e28199c0c14ce29d913738950727109e2f1d67492b33819a516bf)
(br 126
(k 8 5 12 0x1337f8ff9589f8e759666ff1fe52e7f0356a043fe5640cff2fcd2950bf16798d242fd423755ead9f9031923255e4d57f3f15e79d3cd61674bd3c4a89f408ff3bd5c518712553e1f59223ae714ab329273a2d7f879995718277186970a7bae761f48eb05ce9f163a487322dcebf26a3cc52b7682afa3c6c2fe364bdd62fc618dd424fc9fc6c51badce30c4c835a0d4abf818950fac957c5c4d586989351161c4a2436090352840b2dba2045fd5c30cfa30d5a4c57f030459655ae727a8d9f6cb1068188b61e5cd6132b323a2bd033eb243d956146598ba9f4ef4b37502cb08352afeb639ccb0a5b196d73cac285024c6924aab4a48731165381afc265661f5925b4409a596071a4a94995f9de670f)
(k 6 5 9 0x10907784bfc39e0a25dfeb31163fe8ec30ce1865b4b8a5a943cd4a4c91d3ac0d0640cad06981a649db0d16bf0ff4140ea7773c253e4143a9cf0f12e3ecad8621220d4ac11fe0a6698190341a657f35)))))
(br 110
(br 135
(k 8 5 12 0x2cc9b16e1f51227a46ce999adcb3348a31c3552369e9d451cd47089b2ccd3651361f5472f9d9dc3f8299fc43a8d6ea109b59a264d4a515c89adc528533f8534e999cc56f493b8b30fe9957afc3e83f4fa434cd3621c6f227334b870c4d393f51604f184f6972727e8c2870f6389166f11629737aa8b7b9a762243aa1c70a2ede5712bb99164ac5bc4cdf3350b0c458713fa264cd420ae5307bb29867122d6e4c4989ec4485538b0c4cd2e4be7a44c3d96677a695729b2138839986247493dd34ff2716626e69b285715a4f4d3310ce389fe2bcad86fd2262258644c569094f512c34587e9a43ec6938b0cfe1dc61cf472a5e30e67592b699cdc34a5f1339add024bc6926e1ee560ef6f98cd41944f5134e49ec345adc5656e16e77399233d8714f41acd208b34cf4a2890a33fce32b619fd32cb)
(k 7 5 11 0x14aaf0992dcde29444932af5fbac4d5439889acc57e2aec3508c30d298a0425681339c4408d22068210731619fd96ff1665f8b77d843916c3508770fe9957c5c3ed6e608b357881262266867f2661867f9f86506b4cabc4f4d63fcfe4efb65c24568ff458e18d92f0ff45b0d4216793a5cb73fc133186fba6a7b5f939fe7f65824f093d95d5b9233ecfe992fd5f13))
(br 116
(br 126
(k 8 5 12 0xaf2fe4f430694c8694b86f0df373d89b26ebf52d6c071a49d4694f827ce34952873cf430ab4836489927f21075388759bd0e166a59c54b4905266271131a09fe06835f8a5aac39d2e7565c6c29642285064a895958b32945295e73b245fcdeda17ec12b422d2f75b244889b24e3bafce2a5a4c5c264b3193852c93116ebf0bf4b87f1bcb7609d421c1f5367b08799a06973089b48b2448903136770b395afce2a5a492b0f)
(k 8 5 12 0x973b82cce32b52c3c4b87f22450e62a581d687174d9c54b0307b488b7ac92f1235b9ecea2dc8dd0c1315bc3cf67581b2c598ea2b44a881a559265d7d36283311cf3d9393114aa31224a8f62467a0ea7b50663035b8304afa58c1379852571a1ce52b049ecfcff431d639efa27ccb9ec9e3613e27e7a6d262951498793781b24a78b72ae7f4f43e949a79ee1ecb9184330465a244f8991dc2651343659fc7289fbec9c294ee0f73165ade2705))
(br 152
(br 126
(k 8 5 12 0x1bc40c81d5cb2ad0bf27ecb7f93f112224bf1dd6dab8bfac96e06951961070332cb217e99a84a0a7f03a48a993f50dae6a0de0ff4b658cb4ac878e8a12ca04505fe21c8b5f9a52b1b05540c9aa069913267448525359da8d0319ca1348ad2551d083b1cbd7e2b42acb7aba54224d21a56e2b4b70d35f0692393315e573fcad03411362560612b031a4959032ce9681449ed962054932c196974088134a85870f)
(k 8 5 13 0x5b81ac255d38b2c40ce20f6fb21252d0921355a69c59689057a9640cafa1d345144ab4998c1095a589512b51d2c28d2b433f87f2873f4db2dfe0f6c31336581d596c3a8a6c2bd92e10cb508618af528d2710c2ad4486192aa18b865b0e7eb787856d5c09540ab5922ae9560b8417e956089b1361c51251659470c94d89b378bf2da555b431022fc5f9c52a3acb20f6fb10f609a440a9512b781c742cb5b44c9aa867a40c64cd45061e2de273d26a8e9152a26d5a08972ab42255a49c3dadc7f4ad9421cd23fd123fd534acd45b881add5b1d2561fc1fe07679390f9acf59642430e4e7f0449ed5f0309b81bfc47606292891869989adc3fd964f45b81889cf5854d5421c43fd963fcbf81a047f84dbfcf6378a340b252ac127e1bcb789899282b72831d81ab68705))
(br 158
(k 8 5 12 0x186e71c239cbaa125f6313fa18e70a33f93559b2e36ff1963ae46142a5b2c7fcd43fec6fd8dc144c84ab0542059c6dfe7f65c24a6982132c365830d8256e73054d95715e0cba6d051363044b2d0224532b31821023fb04d2a3081508a328596c37ec3c2dc26512cb8493f112914be1e224afd349b4dc254a119689488c329681142753e832d2e60a8448a24d30f7e8508a141881242a112193a25974d121508a13cd2e0a384c9c34add135b20632d0393897c3c9550b063afb196608992ae90c6c42597030cb72c9cfe40ce5708abc3c9ca1e27c759646fabc0c51c61d6c6944c8475889adabaa4c156f13)
(k 8 5 12 0x1430433d8da710875b992890b31b4e2186b744c4c32cc14a8cb12a1fd47432669b7f8e11175fadcf389a84488914c9c2e515a25426b0f65a267110f4d86f246b789ab60a27f6d17e2fd42eb0bf19226d82759cc5faccee1427f2bd471709b658b3266c34b8c12da57ab460897618c33da86a619ccb14c55a9a5b52e73023b2d0252accee102b69f415a7760b84a551c3c4da6e4fc893062e30432d2e609a4c309ba68b7ad8711d4693f9ee1e3052f25f174abedfb49)))))))
(br 142
(br 92
(k 7 5 10 0x43c7f1428b21a3a94abf073053879fd1ab31137d909739274944347346d5e069f0ef4397e39c305c3034fab4496065fbcc338c13a8257099f9fc84bbd0e21e8d59b2c4acfe598691dc869867f2cc3a8ef2850e0baa81fec39e9fc438eaef738e71dc878477d90f3b886a4b35819ce7f26a87bbd4aa3)
(br 101
(k 8 5 11 0xc94c4798973ee9b092b250992285128dbf4495e6566263246491228492b2536872b2b78188d2b3130e24492564c0c1752e48c649437d92c24ff3f0ea09b3ec950d16f1327cbc448ad648aab261a2e64fca28107139d2e750ca44a9e39e9a2848914c92cae7e8784bbc2b50205bc4e1b3b3489ea06122b48d226568a34acec4daad9227ead2344d67a2373f98ced1214d77957090436769740956c93e8ad142750c9a687155c4c2b69a55cc6b30f)
(k 8 5 12 0x3d459ab48ba84494e22dd43090a53f8e72883d6728121aa577851a844c62f035b8710ef288ef439bd5a890819fde61c412b2584baca55b8b712e1faf322e89adcd3391023ad6f09508a50e2f3116ad08ba2e267e8e21c486aab130e26b15a227038ba2d0213681cc54ab744afc44c89add42204fb2270d10ea121a39d133f90d4f93b0bf9dc4c92b9d02599c91321ab71ce8121a436268d0e72fd1717eb789ce5124345b9ce70a5420475aaa7e50828e86870e2509d5cf2584b04b093b206e124a44d12c31253b83e92b2581a6d82277252063ec4fa4b03aa9ce9551877c3492bf41fa972dc4c988e126e769c86fa18206aa9f10e5bd3f4fb86260de4fc9c37a6e4b0309cc95fa037a2516c377b9d5ac9)))
(br 154
(br 134
(k 8 5 15 0xfd1822dd122fc43c33184ea4be2ea35ca945295621d0f45d820ea91c3c97c5d46c911256c08b6ec3e2ea59c88da253227b1b246f30fb3fa46a35c812eef4d9135b3cc26c893fa46a3648c32cc8d87799c598e4a76d1723bd121fc75a248b5707d648b39c994388715254a0ec8ba46ef64a6d82112b70fac10eb5b8fe995f8c111760ce48913e27d46b91828d112329fa529251fd7e48caac6c8dce5729915627d3227d8227d46c93bcec192fd5189f116a51728d13e528fd821c438a922fd12a55b85b85cd557f39585323cc3069a79a96465248d08713e8d60946b9155a78538793e30d46c92129992c0c59a92245de2c8872cd724943e91a246ef43b04778a094187a5e7d1f88708da6a830f33a5d9212e04d3bae43b92e71778ec5c87721c21e12971ddbd32cb)
(k 7 5 10 0x264a4c8c8b90f59cac32df7210ef0cb48c3d924a94218349112a51f681a65bafd1462945f986b94c851ae497648eb2764c8e764a9452851b9c73a35722fd32ff8d8a514b3918665a646594639c40d36c10ea55b2cfac9051cad4a10e990c352a8e062cc59a8dce26459a3596b9878e713d738ee3ade6b913e305462541de46a37389b0fac10ab2c887aad2a9765b24349865c87f65a661325))
(br 146
(k 8 5 15 0xff2e4848b907784d0e5ecb1099f9437fc0c1c6d22b6368788d40f0228c978cf0f5c86507f5c9dc1ad7221cca3ac872e4ee1d32f5f9b40ee7f5cb9612e703f95d0f5f88190373afd324bd0f3fc28e362cc93a8e1ee75ca941e70d52afa49d723bd2a48c7fa46304fa49d2b4f0438faff7eab6062942572722cb24ad02c12e49187d45ab4848eb4c87ec6d5a9f28656884b052aa3738359467f25e0fb234389551b0484897c269e9592b10eef1fd2a43d2f56a5d9644c14aa38789f468a543ddf230a310f7e9f54a44c51b9e132f07f51921528ab4bbfcee304979237799c77a1e0fa3a61aa59192f25e1a4ceef9d9dc48dde3ce1207d1fe7f2387b2c2369a29a5112b0915a52c85fe21ea52121febf3f91c0d36c9)
(br 134
(k 8 5 13 0x9116e8907523489b8ae426e5e40d247492179c0c528b38b8bf2444f946b997a063bc3992f2f65a643f52e5253d27a25e9b4bbf51a3cc77cec24eb99dce422477778e91463bc5c74cbd3749528ad3044da266704da961f230ab28e5f1713e14637d248bbbc77c4c7d8fd8989b102a38bd565f3b060a6d4a485e70321e7989b08d8991384a5e5ecba6b245f834b7448a2f133b9138199640dfa0d6bf32cfe244b91235bb2d03a693b0deb5c3c5192f4b83b9a5820ee4d0774d887204fac106797a5e9afd6485b8e916e26cfa779da070f16e28cbf7e85b1124d89b1c4b93bc3c5bafe7617efd7ac5c17eb70a322e2e9b2266e8bf5b86ec5d36779d89b7acbd4a45c7983bcecf58b9fc3cd729f13b32cae1d29b528672dc4d8b33bcee2f0f13644c4f448c19e87ec5c45e273b3b9ea12e5165cbd1b41)
(k 8 5 13 0x13d70bfc25f3d1d3414c9c3092460d31728e864c44b96f2f6584d227030b750b0dc21e6282bf748798feb970c0e42dd2423a4a19431d2a590c0c0dda1c5c989021ce7f65c9d3309a09c2f50fb9d86ebee5e32cff958ff112524bf3b9432f898e95242fe92a51422657eb314a2268b1fd86dd8b84a9a44cc6c5ac568a161a04958994d25636ff9884f46981a2c40d16972cc04d45a26074d16656b0c3e932264890dd74aca751bab75fa945988ba6cd2e113626c739967d4587fc0d3f56877a6d4a32c8b913819ce3cd968b11339e7a1a4a52928999ecb3b44b2642fd))))))))
(br 138
(br 63
(br 141
(br 92
(k 8 5 12 0x22648c3dace2e8d042c747b648449342c9ec26a76cb4682083be466328b041be0acb57a542141df4d45d0ab34684650a8d1251d69a22e8d42b0dfea907ba6a461d48f906ff64834bbc77d2d2343a8c8ea1a88911aa91928c518b6aac7c4f5558fc45fe23a292511a51ac189a7c27c3e9a5464d47d26ac18f88caa44ee3e5363335106a324ac34291347c9584291b618fcd42158629ac39a91b4982859d2c28d3e7524f2318630cee5f842a24bf9dc5e1aa5)
(br 74
(k 8 5 13 0x21d4316f57289767b05047e82dd1ba3e8b72ecf612e1012dfa6ec751244541283434748e8775196edd436128127a2bec24ac9ed06924c502564829053b945d21fe84d05714743fd09a0a3b430ff9890d21ab784c5d128d1662ce0a4156e20a510c14463a2267fcee620df117aa247a859bf43191125a2488bd676a946b2c2771f548fd12244cf60a47c851e6444ba4950aa97084188589b856e0bb131e6971ea7b084b750da088bc44f53d9313d4f344e3ab340afc27b1113b4890dacc7c3d63a1751b1723e0f6f54688fb2c7b28325282476a2859ebfd663d4cb11d95c1407663468893cca59ec852fc7d464ac958ed1f11a28e7a106f5a8bfd3ec9)
(br 68
(k 8 5 13 0x1e622cf6c918644488adc14e7620c515bb2d1aa92222cd9632c659cee9828852567f8c121493859a167ee9829a5864754310d2694942b0c938597eb2d922fc4c5fa8691d6e86ec44cac140859d453b0b608acb2588ec4c89c9c89bfc56c146a5c4259621dd2276450c6cb222b71ce50d2b8287ab2dfec3348653bcdd30d022ccaf262446921de63b893477b9c298ff2fb0c7a8c610541bfdfa2973d4c51f23a989ea145479d94dcecb468738cb7ecf47e9860e34993c351d23e20dfe524a1a0e2ef50e73888d196717fcc592a31e62830d22d461fa869c5661670d166578b393851b9deafda48f514b1ea838b9cf0d27e4190589ba5862824650a44cf3579cefd1ce0f717618288a4c5ce73ba169a20d13226fda0c357ea5)
(br 84
(k 7 5 10 0x4953d14b5d23a3fd1b1751811b257fa8c5be922ca3a8559bd4445d214a8d10aff7a891083135ea850f552a22e95992b1199dc4c52b9c8cbfc50ca345846947173fd4af53eb0c2c28b349293fc833a86e88271222915b845a76116ff37bd59224a7f9f43fcc63fe76f546b2c1c5ea898204a73344dce0f5439c52e205691eb110816ed0470a22c30f58898689b9d2224a938419c461a15ea73bf54abf)
(br 82
(k 7 5 11 0x3fdeac9045ba47fc65869112e23217692fd4353e13ef5649c43f5259591d3fdea10a52c8540bd44ed22e961acc173a4a522c3434ae6ae94648cbfc8c97730dd30d609f4245ea3ce321ce39dfa711ce30ce73b8e786a45d2bf)
(k 8 5 13 0x12331941222e93e9668d1e689a1abf07ec347ac5d66c907ab24e21a4348e2c9034ba48ebd592850d264a460d2c97a88bbd4cb2ca3566324325d222e3fdfac97aa35063043a48ca56a0c35828d0e7232ff60b0cfaa30ca2e8219a4fa39c414349f566c116691658e90f63a67e8520a8cc4d7e214474329a5665250d4187f9a4349dc70964fac107d0dd429dcea46488b2e76916184ec7d898b365a44828873cd05598e93eb051a50471222a1b74a0a3a5910d9d9fe24aff42b0c8e87b2322da1d0a3743dd1de6bf40841ba459cac429fef564a5c176328685d4350a3bd054681948d609051bc5b42c4d863d5920ba86b0492b241e735325d2385ea8d41842a44fa9f))))))
(br 81
(br 87
(k 8 5 13 0x6ed063e8c94146676f327a4f66a546564ad92470adc362e0c14698ca577c8c528d24f92a1128d295de4d47eca662424ef10994a5502fb060a235b91b9c50c8a4a9299889529b29408b34ac4a8954092b8287da2593277985351a52cd410327b594b05778868c992c8dce11f4ad1ae949452c345b61a235d226e4ac92e62f4b2562350d4aca1a3e3ac169620b2707b1124aa368f2b159a0a5611ee6564a0d24a591c7c26e1a435122830d38b25e64148689b1375192c8dce50c954c44aa048ebbdf7571054a94a2544345a1de2e894087d254894689515c4165689658a5282fd14a46ba44d91b0d11a40a52204ae2631d12ba8bf4a23f48121a409de2e896484d1d5730f)
(br 132
(k 8 5 13 0xe71df2b2567793586886ba5ce4a4c97ac5c22f438e83be7a5cd0c1833d73ba60a45d2564c7ca6a227a8f51eb5f7d8893ec3768261a048f8f58ba34a49ea88a7dde257117994d1f57b24ac91dec321b2373c9c4d5de45cc97a85ca571711a92bfe2221d9601a5034ba1c7446903111118bb263e3bce90f5a2a923fe7b110ff9ed344f52a11ac13ec95cf330fb7982251b350bcac33d3ac149abec8ea0b43778b592e4943e9d5ceef11d77bec4d67a374b93aa4aff99892b253521af309573a7e4611d3a94b1c60aef8f93544425592f320a3894b4fbbe5757)
(br 96
(br 115
(k 6 5 10 0x26a14d93bbc21e0b1f0694689a679e840bf4649344d5de115968d98a24a4a6294a46414fd11144a36f22051d3884126692bfd92950e29a9124a8b27d)
(br 143
(k 6 5 10 0x1665c8873e9a44391acb069af9050d2ff0d2f303e89f419a5e76bab8dc5c90d64844b747d88d5482931254756489512a89111449144ec9da234944acc3fe8e3fe62c9469348e9355061a434faa5)
(k 8 5 14 0x831f42cc3ea5e4e2ccb987cac74a62106c9868c99e92716655d0f0f9599461845d930d52a6c8290d7e92b799291e641a2ec97d90d4ac2fa52fbaf90d1f454592fd1024ad0e43592415d23ec8699c7dab90e1e11b317fa24a387d24efd9a8ef256106a577c9c2069a1124d64a830d8b86924e4fb24225931729aa58dd29b171bac3b78dd4fca5f6324811faa526a45d350ba4d5fac9bb9a4408a5afd061e52c47424e717eca41351227d2ac9b784db243eca6befb08cd2dfa3ebfc474695b81f5faa6d2498a33354354a295030f9d9dc475923482049b7d9df3d375120fb35255731107d1d58648cff4380d30d9a83aba60a48d0eef12b8292b2573b98a321133b263052bc3c44a3252d199dbfd1acb)))
(br 168
(br 69
(k 7 5 10 0x46479bec7487dcecee435257387fca5257ac5c32ec2415d292c7caf94b7789b79892b2446b2df632c1c5970510574cedcf2711f1123a44ac9592e705c9d5924145c91b4d24ac961b2e964347ecc474881a6a233d103190c93a45cc44d23f4cb738325d2a53bdcc1f5fa88b0e770f)
(k 8 5 12 0x74aa4a521c0d3110fb2554a6c4ee6a10f173be0a48d2b49ca49bb0f88a243491210544d5d0e4d428aa41f69a5348744d851acb12a3d51215d9dbd474cf4da7e81b53144ba47e88974cf4103279d8e93f696f5ca9111d43887abf512a51fa813bb2412ac987877928aba1c4ab2596224c309a0ed1faba1e22b92327d8e728e82bbe463be561fb3b11264b9c4947d5492b44902103292bf2b2bee949592f58b84f60b430cb73ba5258f9311071f2be8fc8c798c95bcef7dcaeae102065cc512e7c1844b9c6492534b2d874b0fa44512658e949492a3b3d64864a24afa9b3d1253ba9573230895c957444cb61cac222896188890f3d13144a7a11144d74d2e92559221d410449a622c3295721c49540cee1e43))
(k 8 5 11 0x464f324a495493b8a6a4b0d738ff24ac97ac5c4959211b617f8b9172e982c7c2e4778b8a69dea0c5cffa5864c7c2063f11af8929dccb196ef0929dd92ff7d8ef0ef7ad6d1f3fdcf330c923b1f24a49592e70954689e91b4d49586cba59110c388ae48f91f4d9a424aa5649dc4688d1925c9d586cb9988c91946b2c1969b61902196c30c386b27024f444cc50daebf421e0a52899bf5923251ae904aa6e9257cfd9ec46770f)))))
(br 121
(br 87
(k 7 5 12 0x4348912b86895ba5663ecfd1fb0d10d7e9bd12c921a8112b32dd206f74b2cfa8d2325948d5991d1d28d3e893bf4e90be6391a256fd64a6b0d44a9482893c65024687da4e8b3ea7c2e941434a4c9c7327e8b64a6c2467a448748b2c14f90d112fd1252ca7c44c75020639e85bcf5030926ae912344d3b32cb639a251a95)
(br 159
(k 8 5 13 0x5744dc945b92a4f459a35d2256e16e8bf136c9256e99d8fd2563a58f050b34493d112fd4db2420b3d59a36928509b276fd13f3d4a826cd29f6e842a5c648c92f8c904696ebb3ba4a540e6872529f60b7656246a93746e9a44daba7b14d44a344d94d3d93e12ac746cac648c91ec8d4b93f3d748a90a9aea7a9512e4a884a5d025047d54afc4f52e2353d59838a7a5d4db264b1108eafd522548eafcaeb25365253e192a4a544f89b1365745ba60b1f039994244f61f49da24d3111092267b1d4b87b266459a5363f4895b83a47ea252e24afd4d9a44b8734d9ed92166096895baa44a9d20c992a548918a5d1acb)
(k 8 5 12 0x109438c11128b5290d32c91864d7c3d91b6f95b05090c19dbfd2e27a20e333b4fb1c26cd28f947658448a54d9a48fb2f3221a325966910a65a34ff09a15d2a22d0e9b0e94650a4348d8fa944654a4aa7d822dc46d24928e98bc44cb84ccc3ec9b658a51929b0fa5289b6488926d968ba880f68d7493327e4b1116ecb8493d2be9dded4b1d218d128c9922326332e660e69dcacb3afa5c4a87ea24953da6ca49d2a51092931913d82ba50a234a4902dd34a7d8327)))
(br 101
(k 8 5 14 0x39cfc9b2dc3a52243d524247d12ac112e914389ab0c398fb2770f61a246189d8f545b0d129b27684873a2d3657a440ff4d9173f7a9722456ea934c44388388b9618b928a2d5225248d3445a1d361523ec849832794b0d2e75044c4d6e10f44b0d3609d9828987b0d2f052128f8af7d9fe29b3d29b0d2cca90e613b219a4ea129609ecae8e9829513a90e464c50d61a6c2566f44933038b9c7b74912439f8e922582970e60c19ec7566414972524460ab33da561ec914d2d8599f8b98992343c86c4cc644d664c53524624f0589ae4379cc11d0e16437a255e1844ed0526a2582b34a8c744487b242d8ee21c4fd0f1343d663ec99bbce6c14b8fb44d0f0c60b6c34b8895b895224f533cfc44d0f318b928a2d528d)
(br 91
(k 7 5 10 0x21e21f199fa447e9d27aaa425349939497d8713a51952b046e87ab74ca194ea3746ec74e21d4389747a90639d3344e7efd4886523b330657ea454abf07eb9c3a5ce39c7acfe228d54893c4c39dfb3f15b868f51ce99a6b0d74b0d4a8923a39d3d18e46204630ba46a2e260bb1310589ba53e08589b857e95)
(br 96
(br 74
(k 7 5 13 0x4f4e92ec144292388972e103f4f71307b899760a0b2dd70a7c4342cdfb3121e169bb1d449330ef5999c27cb36ea1a49e7a44c89acccf5715e4451d59d0d2584a043842cccf5750cba3ed115043ec4da865dabcc63a0f64d86b243ee224f95710933c4c06182ba49fa4a45c24c743578319fa3a4ba47c185131715d0c22e4d44889889ed668d)
(k 8 5 13 0x92ccc9dc4c87a0c8910f1fe87ccc7f9f73f0e727619f4898765650230d06448430e14d462384b2c33ed5c7d9fe9390520aef3ec46bfd0a2247d8897fb76224a461bec9a93bbdbfc7d9de49623330fb1be932715d0c429ec4a50d3488d11b432527392743516c37488ebec8cc4c21a858c9d2875f8652fd0653486a931311f9a9f74322e45d0f46676c307d2270d42afd72a512599882c9c92ccd23779051bb5920a850651655e41465429ee26444296263f4dd93d649193b48df61dc829c21ba7193a1626534190d02db333b944a68d5ca7c8690e1070d10db690d9893592375053241c24d2c88c90534c3d663a5927b1c2829197f8c97da7c86877cd67e874281762269111618e9494d286a1cfa434748fb50c2b90c4d50d43e9683389dc8c9d20e2e986a141f6763ec41bf6923a66a5061a22f0d649a54a9b))
(br 116
(k 8 5 15 0x27c30c30dcf3f7ea445358e7389b1374d3bce7848a8afe1e3bd3e29a9b25609ba1c5d169112e1b49709f45a46126961c442fd2e31d3614d4455793bbc42444cfe269761845972ef09115eb9298f7134fc14286fd4d841bf43d5fb436193321b237387b296af1fa3f4d2435ce434afa1b233da6e1ec909dd5c899727b87861acc48dce1f461c36969b17e1ed670f3383890f7ea6cbf22e89b0c5f8f5a68c33bc2fd125b7e8e71ce4ece77eb0c1fb175996ccf2721eb99f93320c89a7c9d877829ea20ae709b3f66626c779d93f26dce4fdeb1744cce2e4f6c34581ee1eb322e1ee86bf57a941114292ab30ef222b929a7c898c7a190a3da5e120cf172e4464f533aa4c71069f458954fc29bbc9fa9642931878a594c3dc5c2c92b0f5cacc12ab982c4d5e8d)
(br 126
(br 87
(k 5 5 8 0x1170ce4ae1ec924e778952fc5facc0c948bd4733f8bd0c8283da257f13)
(k 8 5 13 0x1062962622f433db1c39d3b4d8c3ab82ca6d133dc3c1f4a56193b1dd660c920e2e9b6399c3250643cb304099552c329959414a6a3af5a189b39c294a644afc59912c99991320c298f5073a1d525352afc44966c93889b0f54db0c2961eb31ea3d5124f8b34a96cf61494d9a492aa4999f644b248c9191f6a95f94c8289722593431f65998e1f68731ca609b7ac5c4dbec4a499bd6ca3fe3b11a19c40d2f54d917a1844afe267b2184ccfb44d0e1f73344c8352afc878c3409134a92524e77bd54ab3069418c9599594148ccece713b7dbd5861f643d66c91114ed6b87b0e669b33cfc3fdea3288d4191321e89a1d7e1948c825cfcff7a9f444d12c752852bd47fd0c52a0c21a91288f51ce1f5eaa952b0d362660a7330875cdeb4364a6c89a7ce227cf68b))
(k 8 5 12 0x224a73319c44abc48859a548e9ad521669525ca940afc1ce9b1fe97152650a98e9c5ea25d125442e92228844accde1453f3d4ab241a49fa7d5226c8bc244b87fcf4d220c9b1959220c2362e495ff3354cfdea25c424da1b536694484ba049385fac8e117e126912e896eb0c07794d668d548c94aae45f89713eb319248a6dea12e8115e26c59a0612916e8b311d91b1c43d1d91845d2522474e2c94a843d5b9e9096ea6c64895c3d66954488d11a48a5491a7d727b)))))))))
(br 87
(br 70
(br 143
(k 6 5 8 0x45c829ec7703ba560aad098a560a5444c52b059aba4414a199d363cc8b91732d56b939cfc1edd2a505596cee3d8513a482a54e713)
(k 8 5 16 0x5f5193c44cf66113639c9532d46671d29f9138e8ab88879c5c65aad727328aa6819d96a38785cc5c4d5451734d39c3c988efa49923cd7327b185cd845c944779727d2923cd1b959613ac5c2547b5187722ee939ce70fa58610eeb306a65a8e763cc289727b1fa278faab9f8b30957e8a5919175989545ccb51d866e28c659eca51dcaba18610f630acc4d956f308132c4a997613389b9cf613da8ede3cc599e6559844262e45c8bc9dfa65956a30e21c68222f2f3b893914c77e84ac5cf316eab9f9ceb657082b2e2642452c8ca6598b317c0fd17bcd565b4b8c71e6610e7178f31665726843682452f8f364a8cf613c79d0463a04638e939c79bf4a32b9440ee51a692b799093d42bace364c67e7ec5ce747))
(br 82
(k 7 5 10 0x1a4ef2dc0b73522e9391f08b358d87b79b261a710c986ba4435372788b88538a6aa305f95c8ab31478e8e9192a0c365f133b94326ea31ea8512f899e6c7458a321eb314651de65f10d278ca31c2f994b671105a090d64c4cf6fd)
(br 64
(k 7 5 12 0xb72368e99cab15a475fa5b899dc868f58e9177791d23ac77e9cc7e8349eafd3887d1ce95acc3cd271fa3f399162261d47d398b387bf4ef21d6c1cc3f7e8e34760a5c4756e2dc4f4faef739197e8b711d5ba545bcf37e91d569c65215c7aa3a21a2f738ad23b4ba18f53ad0f21e777e9c592a3)
(br 100
(k 8 5 13 0x4d43b9ce414f61bd2ead28e39c1bdcf69a68f325f315041d546e79ac34244f63782ba0a7b3d50a4146f6084d66271262cb8e8e90f66083ece291799361a9b21e798f38884dd472a07733a5c57702a3868f34bc22de70d4887d8979d52286bcc8e85f8b92f45c8bc9c9e12faea8e71458484ae850eba3a3b353ba8c4b87a9c51610a4766aa33bd0c9e90a8e84f22d231355897c4c89c3c8d91d21b2f899ac3cd569b08bc35e64849ed0626913791d3d47acf43ee7e938f51d66e4753f2c70f21a6c7d9663ed0d79a44f6fd)
(k 7 5 11 0x91b7479bf62209aa35c87d2269390f4ec79d1e56fd09b3f6424850f0fb219474338c743b8623e838b748ebf52b11659a44be220e24d519111fa48e227163898bf421288b7687652232f146b88fd3e8712635da1c7596751de4f66e3ed378e8f31e74345822c754639c475ba4513d7e9bb353a889cc47b21e4a4f34a8f37e8f31e695253438e9a479a861e6fd489d596b7)))))
(br 81
(br 143
(k 8 5 12 0x2224d07588c243487182c6c349090d31b82838a2d090a21c4d31b8897c79a1246e0a3fc9d8870f2af090f6504ef574d31b88a1c8e90d79941414a0c3636a513349e125bd058d89dc155727682c6c50e22444d214b77d0c8b0943843ce782d843188899dcf1b46b2c3a451e1a719a9362bb11087ab9314766a7126c1e64748ec9e2249e86632fa2c979178e8a1c155a45caec3dd21ea2e64ead2765c8f54dcf49da6b1d2362267a89412153120a6d434738bf2725e1ecf50bf2756927869c49d9114ecda1b41f49cbe4d4ff33a3636c90b7888b78e89e9d5050f61ec8a1cc955b93142445e9341a3a3420b313d86746b249a11d349dc7784546a1c3a887568b78e84f12b614699c426971713d40887469f5cec1)
(br 135
(br 96
(k 8 5 13 0x595fb290fd9a8619d5961029a96f31043d0662ef73d2c3b9351cf493a93526288d24b6a6b0d3487d0fd988fd9e9a48bb9d033b25e6583b9ed058890d2524f622fb34cacb08813b8889d4811ce8d338779dc8d3e87b129a490d34adc3bdce434ef1de9e90d4f4ce4449ecedf68bbf4d20d2ef3ea04875b10d348694085c99431b2c4d662e707e964fb1e9a48612a8d262e7b08e91d2fd444e71f6919fa4366a778b95c9491d73a2221a87648e74684a69277b9c778ef3e9dd022e31d444476624c6534b08198864d6e1a57c86cecb99ed042063b5503ed929aced297e8b988d24d333)
(br 69
(k 7 5 10 0xef2de962de76770ef888cb318ef6197c16f313bc5be0cee25e632f83bc44cb17d6c20e5e445737d82a4eacb09ee7a58cb103732222fb0e764dc1a5974b18665cef06444cb1564d93d27afb7eb26b6571864092f2e54a0c39ad247393d7e9dd921ba505fb372be1f5fb3d8890d3f4e90fd648fda49dc64b9c1fac93ab2f3333)
(k 8 5 16 0x39cb90ef4a62229acb1350cba0cc5dee7a58cb1023d93561c465645c5ba329ad343ea8261c444a592fd9d89b3265e0f6c914aef12f64bf4b7ad90c749fa0fd64cf49ad14b988849eb649c5925536c9739311fa4306d8894d3ab0c9883934a3596571414f5fa7489a93d7e89e9a692c93b898b25ce07e93ceac91ce8d658b71f4a48e95267a690d2b988ccc474b98888d65825f5d98b25ce262c94145cc44828829444abf51a262cb739373ec2e4c334cae23612b8e93f4e70fd648633f4a2cb2ee9e96795929117b1cec34cae6f1119697855894a5f313ab2c869059893177b9e964bd41263171417ea5e676222cc3e8bcdcfb21a3ed1d9ea3383111438bec39d8e9173112632f0c91350c73b9ec44d2c395dbc17ce2295724744add24be7afd64d6c8751)))
(br 119
(k 8 5 14 0x11d086a9335a5c5c50c3e9eb378890d52a3b1b13d889112058218305445862af518ecac46852c9d8626f23739111734d97824f05619d43f4eea529a88a06a249d1639d110be6586373a343b87d73a05821ce39d1a39d03270af99cee26cae1245c5594a5f0a52f94d4bcee4f1d23f4e73a902204e92e43a5ce7ad454a67222eb034c44ce2132f069978eec395d5c875b0a5958b7093a2d4a829de9249c619dc8765840882b0509939ddcf470fd1447ed2421dfacb21265d051a16e7520421dfb1b16e5343aa15cf098e8e92e43d61a5ca2c2da8586c6d4b33)
(br 127
(k 8 5 12 0x9ea633b1319db0473a3298a2e14b192873197d2c7e95da18cb0ea52cd4476baa0d0c598a099297a198c408fd52aa66219729296331b1ea739173b8690fd9a9d48d0cb7ecece73383d63298cbc294ad2063213560bf6633bb7821d0d3b1971925e43929a194b1eb4313546881235833b98846b2e336f8d95c8c919609194687ecdc54c648d39c9e4ee360c19dcc6af4710226f3d1438887134ae44091ac17d864c6c7e91ac1182252fd9ba42e7988a526c8d12a4f67650c958d87127626e2e6745b25eb33)
(k 7 5 11 0x10d2465cbac86a22435ce7a840c24fd3b83f5ea86b24860e25cc36671712b14a64c3676f30c110b0955cc622ec17e90d3ac64bcc658cba3c6d2e32479c348484db250986b9d1122e4ec26e2f5164bd4528a57a8fd4a9bb33338fc3261a8885b90c165fa22c2c91a832bb25ea10a4f4219292cbd5fac9758c914a64c35e65f)))))
(br 75
(br 70
(k 7 5 11 0x7493f1d66b88c243fe36c92223cd43648ff8dab42b65f44d86671de8790f26677bf66a1030f1ff310f3a091333c349fa1f4923643e6a06931cbd8e779d9791f6779dc266fba2833c3cef3bd26220672590fa484099cbe46c5b89b0dcec11fa89839cd5f60da67798f59793f105608fd8dacc9f963359414be6673778389843586b4fe660a23bd3435c14e6671661bc7599833a0a6135b061ecb)
(br 100
(k 8 5 11 0x79cfc0ef0d60c3c9fa1f2725e4361e3ce8e22679a2ccb17821e626d21e3cc9a73c366a20a1bdea25e6f20ab46586f0de43aad5b1da19c41e68789f11658f54290f608cb4c63a0e2e73ccc186a6c7a9135688ec4e1e4bc476270f3387fd0c524ef131ea569ff470ff3b8e7197419e8ffc3ccc349d23fdea8545886bcc97a9313282a4ccd1d11d89a4e4741649a699999c97a267fd0d822043a6670f25ef30ab4286947597139f9130f389aac9dcbc9e8837abfe36fd)
(k 8 5 14 0x32c6087127aef65839b2dce751fa286fd888711364f0719f87399bbd961de5b2863e98482cf43ea12286456ec4582692921164d6e86b22d0a3f456cbc3750b1d0eb0ff4bd1d99d0dbb113a816837a6cfd3e93f4268643e0a49c46ddf2f0fa2ce768ec3c1f5360e69b1a8ef1444d38cfe226922298891c3c7d93d8e8738fd348dd8e9c6233f218453bd058d84cdce4f63b3f0e24f4dd27cbe127565aac4d836cf460b75271f6305fe1376ecce1e9b07fcfeb705348dd4142270573ba44ce1e47552cb043e7684b746ec74c6c13ab0c7e8888fb3cc7f9e71121bf4bf3887e9bb290fa374690d2719d9dc6e9497e9df1101965282cc5fa3eb9d8281)))
(br 69
(k 8 5 13 0x6f286ef2dc3d8e703f418999664a541d62215a1bce3116387aa1a71648378fd3896e6915a4750d22647e3679c9c568ad8ed0ce2c94aaac8e8fd47499b9c426224f63a222fd48b2d6e1095bb9c21ead9eb2c43d5b29618568ad8d94988b9c8890f46c94bd51156b0d02a9262199ce3cdfa2670f3bc77a7a4f66ec126e659e64c6871d3484c61e0832ba670f3793377b2cea09a6f1fe4ce1e26e99bfc99c3cce09add1ba51378749117fa1e570da6f829a4869050518795d0a39dd243c415df27659d5861d219ce7869d43a4fd489821eafd10679c34e21fb0f659bd929b226435de7a9e64644cd2f86bbc0ceff618c382c6c6394d8c863cbe1af342877c149a9357789b1ed930d7490f1ea8526c214ff2f835a15e61dc4be1a8589b1dfaa5)
(br 77
(br 99
(k 8 5 13 0x13b50cb0ba42350687b2c618e6758d650d238fc447f841bfdea325d21fe25effb7a3f5d11daec8c26b0e2243d96431ea9d846bfc85a18255930f748a1bfd960ffa197e21e872142733029c3dd26587dd748ec8cf609a7b6190c7d90f918749a6663d49ad747abf47ac75923d51d0dd9d9a5864699e233f12b9e92b9a88d4a86e91a3744aa362f1174843aad97091351bb11438888618e9ec20e3a50dfa19d2f47e1a696481cce25713c399347fb2d1ac1)
(k 8 5 15 0x2fc798d24f1054aa343ab2423eb765c248b91132d1a2231764b044f5fa2629574899cd4aba5e26b31bf9f6414ae4360827b715b9d43f69274c148c9057e9d2a527a7e9d2c94295541482ba63e14b9ebbc4a90d7eb25ce27a4ccda75247050a69d666c31d2988fd194a69fa919eb248e941b191d9b88ecf69a20d1f82a35965bc4ad8657d1f12ac19190c26e695b8e91faafcf5923758632d1a292690c33490d833311a748b714999b0c756e93308d2bb25451863a91a7d1de3f59207d2b98d86919ed8e2209e0da755f923a8adc34933318954688d196446475b074a56224c597336499ce70f1fa438e71ce2a623513a85739c73d454a0eb2f1d30f0e9878e91ea46a3b111e6fd33d4592eb))
(br 82
(k 7 5 10 0x3cce9598fd0fd309ed7e39d6eeb10e3da2679b1c10efd63cfc3a4e70777e879c343bbf5d6835f88ebcc214e75fbf4648850e786b25fb0f5987b2c63ba0c0ae8541b0c3dbad6e6710d10ab38f9de0517e9dc229663d9843d85741a1415d0620d0a15cf65b5f84090d0eefd41afc3da5e0eefd22640c357eb70ee7790d8facccf1b)
(k 8 5 14 0x3dcfe1eb708798d477e9022344c491828b5c4d1b15c8d269ec44c813dbad6e0f71132c3ae2219d1b378c11419ec461e43c6f938399ece2c905b568c1088afce67b0e671939117791d7ea0443c7ac6c3be36eb39a3566951021967aa121e6cb33add1a1cefd20407387c451b10988ba5863d4735ba350ea9034c441b4e20de718db25d632c4293f2230f3893f93b24e62a441d0c2f8799c50e2a47d8dd349c4873f08138c258e324cb222b719218ca988b1c1a622415724fc9fc9c2f90a18ca2fd649111bc7eb25d71b20a32c4ab76230948815c5b43b1c444f363c2417c4163e25622ad1130933f2f824cd4fa4fcef2883fcef350ff9a91444d1f2faa43ecb39c6d1aab))))))))
(br 142
(br 81
(k 8 5 13 0x2b46ec44a18989cb3340cd2631fe87899c8e2248e86e715228309738750d23764e5f31aac82838d2ce54365e206e521e40e8edd1ca19eb651dbb0d9ca9454d57778a93bc861de7d0ef3e90d5a1c487c44879ce453f887ca55e43c8787d5699c1059dd84cee74681c60b092bd560b373aaf0516181b941c48a2e60a77c250ecb06d2f93645d6e0a7573a87f0a6b74082126739855472ad579c4369ba7f14b43c9ba89038c83aa0a6d1ba1fe819c55a81a1a1c349573aade5245c9aa1c989fcae869988959ea3438addcec121a21b0f339354354a65935889050f703a18a1c0f320bf1721ee713da190393ca5822ac97a9443ce2aeca55e2ac73a55050c1256aecc6964c4b91569599bfc9caa65868a1569526b3d88c3ea2c9)
(br 91
(k 7 5 11 0x21606630867b13f4da2c415e64fe2652e06af11a578a09c43accca0aab1142498c1536670fe40d3b0ab29222f34588b3a9111fc9b99d1aa9136529534ce220859f8f6a108644c3bb76a24167ea53f843e7f130c69f8e29b3983aaa4878de3aa6d1614a570d2630e29c9cc9cc2411e7e1a6728b81afc899161144dce7570e6228733a9ed424452f23536c1)
(br 121
(k 7 5 10 0x142eb0e246860c0d969b14a206222944aa6c4a9422a4ea2850311758450dd3a9c4a1ab450936c181afc20b274fd1665aac1be4e09fc44fe3eb2d4220a2e4af3d44d1a0e30510282b2d5621aa99ed4aaf)
(k 8 5 12 0x1d454b1c8781feef45a7e9555b242a65187913508eb0f54190f4ab1c87b25367b05f3fd4244c4bd4389aa4416862871350a1d7e07133a043ad0e1d6879fb25661d645b248795788c9c63815b2517432269fa35563bc25f1739a3477a855ead10d598b31667fa1839abc1ec8ab393821ce23fc94c3cfeb36487596c3988b9ce26af469131cab3509353ac7106d41b1c43d8e8d095878952073598a1ac94db0452dfe3e87387399ca182c9c4a4fe27a5699d021fd421527f46c3d661433790c5b20a73039c16268d2227791340e86a1578738fb0f0959b89a99e6251083638750ea5181a1c28a0a9a9052670f21e9f9039a94662c94d81670937c3c54a7e56d137f9232b6ff84b1c8788d89abd56cb))))
(br 130
(br 70
(k 8 5 12 0x21c7f1cca1932b3262237139b8e61cd661cd2aaf09a9b1579885308a5f5b9092b90922f31b59454c498cee8e0d33d4c5cea30e64ee361cc608e71b8783e9cd563cc4cacc2567a5049959a636b15608a93d0445c8a7543ce626e670679ed74f71309507da3c6c55a26f3398a1d74f73f57ae48d8be4d8b33e8ab2d93b2271b43c8da64fe2629d9148db9c8d98c1a4e72b87488ae5319fc988e52c84c61ee53197d46254e912a1f41cd2ab959d0440c8a5b49555ca33110248d313d891adcfe254df135782bf1339abc21ee7b0a6c262492923ea62e7b0a8ccecb)
(br 86
(k 7 5 11 0x48e92b910346cbe5595ef5244948a30997387babb2e621ea3d6429921e7aa068250c46d72a306739acc7995c338ab9f95f286bf59d0450d56598b951b9cc7270739f89fd0d1607388c3d660e650a042e68299578871034109e99cfa2db3d43d0ee751bbc1227b89824f1337a45162db410f6a1398458af3d91333d1422e06226af15e67abcc596b7)
(br 134
(k 7 5 11 0x26d830f0c19ac0c2bcb39ac6c3d52a236b311b52abe6a2956e041d15d30f26b034d9ec818a8bcd66515516093526b512b749b587f24e49e3649d32b31223bc3fd1532af2ae2651441afc57a06f324e22e6b1b52d4c28e362cd1b5fb9c515e65a6367785bc6c14b518dacd7e28a28d72991deb48ef28ab74cc4d8341)
(br 62
(k 7 5 10 0x59a94528c95998c116c95589ea8443d929b3dc445c8b94282167ea104d64a6e7af30f654d3611753558a55fba413d88a05661039aba48788781c8d36cb1022132327a812acd221c33d6dce4444d53d4291b889a47791b52d4c5b4d20c68510f95d754b4110e8d95b88b9d72a3)
(k 8 5 14 0x277512ba4d45f993513fc6d2302e4a13facc84a6cf61456f3f048c6d9254646212b71564db267e851373d95648d4254440d0e64cc546e914628c9895d92c10ce3f8ab349312acb72f834c6ca20bec10f73f0ee4251b247432fa8c50cf53b8deaf17e1ea33a08af98dce46c87325727f1464fe4e49c922e4d24fd4b7399c6483f8675987e13514a891a7e988b346e836d16b74d466a43c60c6ca291b599519fdbc8d8c1a0ae6ba992069f843bbc9f9329b132bfa984fd0e69739ea0fe89c6c5587f42cfc658a3609279d855c250a444a59279db04324d2852bd94226b38da062cc3fb267f530c64d8c151b9c6488b2363bacd3210e6910e738d2cb4d94b3d4aea3626e964ae4e690c64c5ce2f96906639cae7f1326334dbd46670b75089b9d5362868db9c40e6e694cafe7a6d)))))
(br 134
(br 154
(k 8 5 14 0x9dc6c99a769b182a31d656d463ad8eab0a360adc938858d95e31d3645c87519d4578875583395ee9639828d0672add24ee363cc8da72749355e609033043f22f472765cc6d46c90bbae67a31ca08bf9c95417e7b749674502fde74746d5e3cc71458771bcc9558c93bc7112333d4ca2cbd4610c1bde6af06f75c6c218f66759ae49a24e7b2368d0ce40e6e328672db414bd8e692d264888d441f8c7269ec63a352f2ad144595b31cef14619d66eb88851917417988b9792f1d6ab24e9dace36b931a64798ef24e7d74856dcea305fccea6f308775a6ee9a88a3206e94bc3a939818a99ed7ef35782da14992da1cf27b48e775a8c9386787acc318b7d8676c905b439192292759afe36a5)
(br 136
(k 8 5 13 0x4c93b59c652713628e5e156519a51628cc98d98c648b7348f60b32be82ef1164de5eb74cc4c15f89a2e4e8db9c7796e3acc74d843bbd464085f954f52ae9387ba8ae532272a0bbc8114644d5e50566c92724d8f51df8745893afe3616e408f713579541ec43a8c1fc879ca65735116df422ec9578bf0878d8399be4e544feb30aa1fd7eaf15eb74a92f22e2367121dd6b328a0f6eb10631a2e32374febf045d1582b70b71d75f54d2f89abd3213260bbc34adc21d062e4a35322f2f11b5cb9d46450ef2de260e25ba2c7796f2f39d561378cafc27aab778af484e2b925e49cf7454c8c931d363bc77d4c93b9c93b254675043b05d63f813d82734c893c4d6e3ac919d6c74d8eb226c746d561373d954ada6e8b8553dae44dd1739a542e4eeab5791b0efb791b9db05468d)
(k 8 5 11 0xe715e5c9ceef25e0d2b726d7e26d8e31c5798e9b25e73bbc5b7d117638dd5f82a86b374febf5b9171165b63675ae5de451d245cb726641ba6a23a4ef2dd5e14628e5eef07b1dcceb78da94798f342479c6c46d5a5b5593926445c3d99d3222e671ec5b56c4d5e2bc1c53619e26e94bd8e26ca31d699139a2c5c398b63ad662de36166b9a3bcc578c78b88745c579675f04d45d2b394cc4d828d1174bc952bcc14d8c154c4db9c4dcbdde4e451c6c9c9393a54aaf4689dba4f30ef97d6c2cddf1b1364e62e4e49b97abefa43ca31e651a1e28e76af0a5749e61355e1358239d0f1ce38a2ebe9b097a653643c9b608ab8d91722e9957bbe82c9)))
(br 110
(br 136
(k 8 5 15 0x3b8fe1fc3fe7aad5c93d84a642450e0e24648b5d26f350fe19ce243c35cdc46dfe849c51669043cc6693390f3fa1d32bf12387a6e2475d1e7355c8a0d4c39c6e127aabc3cd5e0453f87f459ac1fd7f1b2aa0e6659ac3cab83487f22c830fe6322a568222c7310f1cc8a879ec24f54c8398f70907b84b2d42b718e488f54c9093d4658f5b2a0682214c72b826cd4908e22bc8b4293557532c71273fd8e3cd5ecb15eb734aac06d22d54a1b2e120f627a7b87d74236870cc2f937339ec9a043d0636f331cd5720f73528697bbc3feca3d98c3d9f454d49a18ef06377d267b093a8a1d547d28243a7a3eb2d02a3)
(k 8 5 12 0x40c0fe5ba550e7a897cf4f515e3faaa9e9279f87f21c97afcc69505f3f8e64be7a8122c248d97e4584e54619d7f1b7f871147398788b0a198ca5aec6c518e22fc5c91c6586d5c9c517030c13d94f389538dc3d323a49ca8c28e730f90cd40fa20d4abf13b748a5c668650ca989b1c3e87d60a8dfe05ba8ceac10cb28eaa32c5fc6c51aa623713b2d0cfe2d343938399c47a8e2695ba66122fcb70e2264a52a56f2313dabaa31310284996a317e2655e1f5460fe832b44c88b5b95e1f546c18d8289455fa64a574d4e1f29))
(k 8 5 11 0x4c51acb0a528d1a235331b132ff1d20c6a1952cb4688d4cc0c609d226c60a8c548c151a0481884d4d2f63a667a56c57a5440ce20e70365a8c1ce7a43d8e2bccba2a655b291d213632d46752048c919a2a36ba2a4a2c6448d8e2327ba2a644fc77a2a34489525151aff56c448184da0c95849032068d568a0ab43da342567a12aad408950aba1a0d1aeb888ad0b3a1c6c11aa3166ef8dcc413fb28a31468b93ab653030ab26ea3075a8d1b3d3694527e358631673fa2ab42287b1d6a346cf52a5945195e451b45995e28cafad8a3a89fc3ea6c8d9662bc9ec6c8d8e745cfd32efaec4592f5)))))))))))


end OMA.CellWavebe82d062

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H1_R9.H1 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=false→c 82=false→c 110=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 xlit11 xlit12 noRed noBlue
    have hn : ¬ OMA.CellWavebe82d062.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWavebe82d062.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWavebe82d062.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWavebe82d062.AtBit] using hbx) with hq0 | hq1 | hq2
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit5
      · dsimp only at hq2
        subst hq2
        exact xlit12
    · intro x hx hbx
      rcases OMA.CellWavebe82d062.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWavebe82d062.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8 | hq9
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
  have comp1 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=true→c 103=false→c 109=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 xlit11 noRed noBlue
    have hn : ¬ OMA.CellWavebe82d062.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWavebe82d062.closedCell1 c hn
    · intro x hx hbx
      rcases OMA.CellWavebe82d062.r_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWavebe82d062.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit5
      · dsimp only at hq2
        subst hq2
        exact xlit9
      · dsimp only at hq3
        subst hq3
        exact xlit11
    · intro x hx hbx
      rcases OMA.CellWavebe82d062.b_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWavebe82d062.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7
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
        exact xlit8
      · dsimp only at hq7
        subst hq7
        exact xlit10
  exact ⟨comp0, comp1⟩

import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWaveb32f1ba2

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



def rootR0 : Nat := 0x1000800000400000000000000000000
def rootB0 : Nat := 0x428546044000000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 120 ∨ x.val = 82 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 118 ∨ x.val = 106 ∨ x.val = 98 ∨ x.val = 90 ∨ x.val = 86 ∨ x.val = 97 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 93
(br 110
(br 91
(br 139
(br 108
(k 8 5 11 0x4e63aa08d29792129a24928de2c458a1e7999a0c4851621d19408b10552289a8728224241232811e6268b4196d54c4d5032f0506668b205fb1344c4491899a2ec2113299dd4221c41d425d05591418c6b21459a418e422a48eac51a6516283923a7a0418ea61160e3bc34c8a552a7219290f194a743921459e50648454cb5430b5cb60f2312d20f459791d90ccc339439092f8e87b05f6d2420beda47e868b9cc4d12f9)
(br 68
(br 136
(k 8 5 13 0x11f292f51161a6fd309a44dd027b1562047f22c339164f107691e8ef23e40a1c31902771061a653409fc418c6279021a63793c7a9ac928b229073bd1f3dd04a1a3e99be43b899bacce0d329a047d8a6699243ecc64cc75a668129954fe23e99a5a4521e999543dbbc2790f4ccaa773cac48f8a4d766646e9e236ef08169c1ec72f24605357a464fb68fd28eeb3d92114ca6a764cd2327db48f8fe1848619c9990e5541d043e3e429bac909337c985561a43ca466b1ec3f87eaacd661137359337c93330d8412467438f6430f23fa0d2a09ed34fca69fa758589be661867e67133698d31a6539f9fd0225b5f2ba47dfb631410d2d33fcfcae9562735da08a0d750d7cccd1713)
(k 8 5 13 0xf51424b63a3d683214bc558ab2669c915fa3f433cbcaa690f51ea493fac49083fd04ee283212430fa190d1572f26e83c86665308b14b94bd42cb297ecb4ca0fe339ac0457ea565a5511622dea49a08810bc96d9ca54fe254f2459184acb41bdfa6720e19d2a8b0ef228ca7999a0c485f64861e4b47b0f25484520c2d3b8f510d419eaa924ac6365146987799c34999339dc3e5e4b48b25eaf2422672fa49dc899edfae111f13397858d0e3620c3dac444d571d09c848f9ea5051b29c8994d067f808279d6524fe7711b91abe1a4e53529b0d29247517338788b14e671678d88b15458e935b3489d9a42cb493ba74a73308d9b9429dc4dfadb25e226af4b6727e88993991abc7ed2490921388a7bee727ecb68e1419c921297393f8a3ce5fb138f91d227630b1b1d244654925f457ecb453c7e66f9))
(br 60
(br 136
(k 7 5 11 0xa68308b9ca464a52d7dd649fc4c47e5e51df223f2f3a89b20e44d4729936a15892f136299a6b10d397c1e53210ee14f3f409214b52a25a9cc4c4694f2394bac918b14641f90c770ef8da0d2394c3c41e5a3e64220c46461408cfb6a6d6220f2d4365e2548b4ee2733)
(k 8 5 13 0x7b10f29a6c33e02114228fe1e83272465f207cce6429583c7c3ed164d865418eb4acb4246814d8454193326653e87010614ac1e3e3ec7c9064a9360fef983c8c7c89b3e60f339696c29939203590ca69916195074f1061a638ca5f3074aabc34e3a7c8f93d8d31ee0e1df0f1142cb0f3ecc63ec878ce81a794c1286998cfe3e48129c1d0610f2664f298de814da8449453418835791919e83d644d88387b86765149d1f33907f3ae5325a4890c8d1315e4ce1f4d058ccede3ec255072323e1f3239fc4c57e3e87ccc3f3921a4cca7c3db71b19e3e4e2524718d877a1e20d9f3b121a4ccc5093a53a6844df261036d0f31a85061f2767239b6875c8c50c4c9e18c979138e88fca5f3390cf3ae5a9b10e45a0cca77))
(br 84
(k 6 5 9 0x7aa1c44d1677077283072528fa5a2bd29248f97e994c67f246496ca3f471949134ce3e12a691c65a1ddc221f014b51f08d1c4fe7ebd5b683)
(br 64
(k 8 5 12 0x551a42c64641c944a8951fc83a989515441c6c9d99bf4095a799c7a0a73f20ed30f9929fa3f5011faf9a799e92a12027e891a9f216790f3f50753c90a4b2336e922c50122c3f6669b8ccec8992383919232f90a5dd6826993b2f41ce241c89be64a1c23e52b331f3137ec7c46cf69187b418b12985b48c8d4d8554be0e2424a98420d2a4cd36b107f58d64b68834aa262ac46df74312a83a786110f5889590d3c99c1c9fa429b91ca4d248c30a7f471fa86ccdf23ad0f1368989b58cce3311)
(k 8 5 11 0x20df29b0f91251a21c4398c3787cc8cc2774d8830839fcc31104ce6b4983c7c0319feda6188ca41961e19d063d9a42727f114aa44420ed33fabc9216c31a1e2d8ca770c641d2d699fcc2f94aac43e44e4ef34ac4154d24a4717c9dc3a84069212672692287a9a54edb418f90f92c483c4caa771fa0ef0134b6d1a07b8887b83ac4698f541cc6418f7291291fa61b68d3419293d9a42e85594889a476d1076987741cc67f30be52aa1))))))
(br 109
(k 7 5 10 0x99a9c28299d2513352662254629e8b41ca44cd16112a71d22247799a2e3f0d0fe21c12a6b9f9fd4e86bac275123f83f94283929291a477129909fa47cfe830697792915628d055e3e43e470934934113b9ccce3e8945c4c3c89d448509c4fe2a64a13994cdc4a626a913b4a626135289a42891d274a67799a2406e7495d9dc84d21d29288940633210f34d3ba0d170f)
(br 124
(k 8 5 16 0x434458909fe861372d9183c952831363b8a344921242953f98490a2c26c69848cb695969fc34cff3f1b248e5a7730917291a62827730916ab99c1c409c21b279318e10cb1fa1870a233f0224c743309c48fa76670f25a1c32d91825e9b92cb6664b4b787743cbc50ebe112d397a9e2254f55cce2217cb79fc88a1c92921a78799792f55ccc97869a8490cb4fe4bd5f29839111532987bec3b8888876ccbc4bcceef1fa77448888ef4a84aaacee0953baae5e670ab2849e20cee6f9986515e2bd1177a24878af97933889ddf623f2906737a1c5591a83a864a15f290ca8cd4c3ca5447c34b6686505c223f3994a251713)
(br 136
(k 8 5 14 0x9cc4c96c1c1fd62948670a4ccc87ca4ee6134814661999dc0ff1b4b4c625f1b4b667414484ccc2770c2a9d5cf2fb27e4fc633f86320443d3f9187f0478dc3cc6893095d08931becf2a71364a853cfd0215e0af979de26fb44889bac5767ea705134cc6fb031a25f6952488323a9b136b10c6112fb53a549284ce5e4688d15f2f9c96240d5df6773cc344e52a4db944bd122062626c4be2683338a344e4a03ca0e5f1b53883097a265b471374d9473b92f25e8953ca5f6ef0fb8690f4cd2a1292833b83ccdd2041cce0e690831f75394899c1db2811531375d87869cce0e11d3f8eb330d3a9ca5f67911f4194116d96947a0cce0e1eb5350c3dd761e20c69ca4358ef337da2642204a98e9579e44ce0e95096cccfe19e3e54d4123e9bc6d5e9fa244edfaef0f21246725b5d44c36268b)
(br 112
(k 7 5 12 0x4942a506485171b1120afa08af97a25520553f51229e16283979e458a421fb4997a265a7702acbd06af86bec9d8af948f61ec57a2c0de9d44897ccc7dd64f2778688fccc7d8b199a24a18b199cec20445abc7d8b1999de9a92ca5de1f7211297dac41ddf72f06592a422b8fb1e5620de7797a0d530f08b4483cc343ca2c12997bee5a3ec2a8f70d3892d485fa893b896a254313)
(k 8 5 12 0x2c445c842c4ee22e7f0f10f4866643cde10f31c85171b044ac4ca0ef2f7782362a65a6312d34a2e0f4325e4be0f330534fd9698e9e87d4e42fb1254be3e2a40f23bba5161c66a2a51f86cce1e0a18d8a1878ab9e42be5f0f41d4c050d3e372d153579088322ca987d0c96ccdf71d25a4e5ca08174c3461153258792d1598ed5c948af2667fa0c1c0ef33838651dc31a24254c63bc1e42a915e0ce1c4fe892425266619c3f08a9690eae793bc35f723))))))
(br 109
(br 126
(br 139
(k 8 5 13 0x4e50107729d64968814e8918c84f24c3f92253548409222bccf3bd26245065334d944981dd12534ea368d029d36262449d2728cab33b4b526284244ef3b4b5072f27633c80cec5f854afd069d2422a64a3fabe862752d2bc95a4a9304e9de7696a0e5e40c94c9480cee37411251144994925234690d33b19f034083f99443a574112b94a544acba1eb29709f450dde97a0d524cc498fa1de930cf80a0ca73b077d2c95ce6660eb6f4be522669ccec778cf41a2e82694499c16c9d08192ab2246736534886903658c84e9029c8184c6699ad94819032355e11d1741448b326f030898d9028b102a18092d2fc5f96517f6330a4c4092d2751b30881a0acc485ea46c81b2d0e527b)
(k 8 5 14 0xa90772be534f049cbcaf948a77ca24a7933267410406a75fa784ea5a12ea3a9d3e66141a18893dabd019bcd453e66f9909332668913338d3e330315113348d95d21ed4133d334484488350d44a7cce5e1eb25266ab949117199d943116a97ad94266f5a485320e860a71f9a6ce4665e8903ba8c284f6b3a58389a43ecbd2e29c1f4e25714f2f41d3e524dc41aa44497e1eb4328337a3cd6071b055c939dccc3f8a115e539284bc0c206af253dd1df24052d2ae386a3251122764a2048c9f2712327d4b819d124edf26113a7d49cce5f1326a274a12bc9d828e76774e95f53948f90533b8f949a74809431b0893b92f23244cee36a30a34d52f12f51cecee4d5421469da5f2912651cd53a7d9983489d54cd42a670a04fa1ed1b508b35786918454d152729928872662842266ecfa98778d94c8d8897c82266e93949ed170f))
(br 116
(k 8 5 12 0x29c1c667350792748ca9e3f2344c92893999254ce3e2be361dca28e31f9a8a724492a7425cfa7704b9e4fa9397bbc978a13f94e434518d61471d54d1421d3335cd43d9064a4a6a78f8a90ee7f27e8b1524a4fe27f1d45cce27012a29983aa4e3a1069d15e4e8a325e4649daf9dcf2939481e4a6d7cee47e3aa3153232a25464647e3a3bc5184ebbe924504e9ddde8194c94143298d92f0efa2c749d8efa4ca4f2494276533bca53b333e8448eb332671b10e7b09d11967daca624c1f64b133dca5170f0e54968250525548a3d36324654e1318fa4c8c8729fc6344a9c2847a19cb108943d04fe0ea493883942da8d1263106224b687549f420d221dea221c25e9f218084898c419fcea484909374ce335f44a2e6b03)
(k 8 5 12 0xa8c3c3b9354051f87c6c2744e9199dc6e1f6126e4ed453c83bc7d3a2ba771c2ae8e1a29e4384ee9d87ce44b63247dde0ee4f0ee0ee2fc7e82f78089d87848cbe891419192f4f206f51ea23323202f5a68973bc2a4e3518e94d9993b404544fe2985d44c0e824d05d7090f3f92f7788ea5f0f9989d97682778d9f49a88ea6b1f758770f93b9e5de47c43d3ca88cf8fa0c91a9e26a1e4a9b8c7d0e2e49748ebe3dc8daa59e7d8191d4d43b972eb1060e2777587538498ccd265326a276662e42766b49498b1276063bc43953358f818d1b4093a21e3e771492c48a93949f61f25)))
(br 103
(br 81
(k 8 5 14 0x4dc44242889e526445216ca54111959e52a2227f59c3c1fc3ca56727e844cb4969e62303236819faef1ea52c33a3663838444676cc6dde2364bcec5152da692d8dc8c3fc444b9014aeea1b32b8886118e731d81895ca436552b109e1b24f4a6cf2f0be2c49cacd0dae92e446360beb34ec3c499faef1624667625ab11633991a22254a29cb398ec0e661b31b096c3440952e591d9c748e911a40b652a444817292d1b32954cac3942fcae464b417ecee546e0286bdc46e1a1b31b88bbc222814491b6c88db8441e9b2354c0e827d0c2469364446ca22ef05891a6c9f6470340886c6cf72464a63e88c3c95858d3ca287da7c8d1d8c87f46c916cc0d6624c8123487a0e4a50f2d9076c85151b23819f55325)
(br 116
(k 8 5 11 0x5992549bdc88855a234145c1c54e5254e4b0f202878fd2430f94855c1c77bf487c75110ef1df413e90f9290f20f294451653a18878878ec947e9258790143e3a43e228b59c6c112533b9b225e1e4931fc7e1a46c116512fe36b311b0e3652c5671107f4592a1367d1b2366868b5491b86c761e079aec344d919506ba5b66ae526b29286466ca484aba0855c86528b83ccc50d0d15138aa446e1b33878514c69989ad0c3fa5271a0c1c4761a23aa992c3cfb23)
(br 126
(k 8 5 12 0x243030ee236951267d88945835bd6832183890c6ddf2910e12a8cc0cef34890c6c2368990bbe8311096ccc99c35f646c107577dc45df2f1561f68b205121ac37a26820fb44a4c206962245d99a0e5e08b319276d1064d52932a3424c8332cbca795612d41d3cd20fe5d5074f4081b3037dd3d5211c831069da3513414ac5c498957792f11f8bc1caa11144a56a24ec41c1c878a98bafd3a1dc286af90a1f29035aa495579354a5eb172522441dd5e99d06420eeaf97c45f62242ad12812fc25c3bd2e779785593681061558894e89d4b9de43331298f89129f418891f15f539798c22f4b87ace36534a6d4c22506224d7411392366a87a549a925a093a4d636bf04eae4891134190b843ed122feca1a4a1975a797e89a0c460671)
(k 8 5 11 0x1f481a1a7dd642464a3ddf7351f6509358fcbc5c8acc35f7651524d4a99283fa1c22552958684aa44349dc225524516d2ac77449726190d0490935979218185f955021e425e793096d4bcbaa5efb44ce52a282bf4bc46666979f5cb1109d99921548a6c8440c4686274b91113f93b8c9e41fdca2452a69b28aca551a50cb2bec8ca3e4667688cce5e12a8909d90aa44a854a551b918449aca78757da54bf818e5274950b93aafe673510127624603394a82993639506491125c9d64343a0c5c2a93a2832b03ba24c20ee9b3c98ca08793e90f28a87abdf60ca3cbee422862e934a84395e6307fa194c2ba4be8b2b7d9258ba4d5329))))
(br 112
(br 81
(k 8 5 13 0x43cef0bf38b1c818f52761e44d0f7e90f889dc224f931e5eab007a773cd1e26878244e244503135589308683d7c9dd26bf0815f8ef2f0595f29d9dd26f712655bbc888434ee9391c3cc325063c4d0312b44e4aef22687ced2607b89afc446364951189bbd56126899fc88a529987aaa4c792c3e4618f131df1112b2670d3dc2fa4aef558ef1ef4f3d9de5e7d2222a4773c91177888913a3bbd56054a4cf244529a79fe464440fe1a7b90f319dc4485f8d8a93e45491341968ef88aae5efb)
(k 8 5 13 0x9492629e894bd178dc842fe2e97897d4686485264bd178d89492fa8b1e470f0f30324a496a281c4c1258fc4e76266a904ea0cee49656222c747d0f13978a911a3fa1c285a654cbc50e42226271f1f22a4a14ac40a241feba9389cce2e092c7e2607cd06430313a63c4e8e930bf05fbe64b1f89aac184893b8999ddf23e4896383ba25f6226226f9489dd0f2f046cee4b45fd9526610de227213ba75722f2612351225e1fd0f1109d40c3e524ac4b53990c0c3f844a0e762731f438958ef3349c4df317388bf091578f9a1cbc978a5d262f1b09bd4c4d5128190c0c50676978b9272f91021de5a2fe73178fc4cf6fd))
(br 81
(k 8 5 13 0x7909789cbc7e92f318c741e771f13b0f25eef0ee4e49d9787747e0eab11f9189d92318e5b07232f72769ac7c41e5a7f5c92f4d83884a6331340cee40c4bd47959c4c6931ee2448189aad7e2272f232253193ba06bf12f4ae0e47d5f4bc435029d89aaca7250efa3a5e28e7f25e8798c87cd42768eef3a90720e710f33925e4bce243e728994844b650f135ab90f94cbd0e25b330aaa872d4a4e25497c97bbd56fb)
(br 126
(br 61
(k 8 5 10 0x24c50643112424bcbf92c1c53c3c8fa1e5990e43c52e534312a939789343d7f1714b205299092925a7f4a82565a5f8439fdb3171479092f2c646ca62f4383b4c2731f8b90f1398fc5d0e2bf391414991f0899ce162f4790c0c55a6210f3128f219d8adcbc486ae2245f9de5eab08955a8e8ba093925ebf2a6256b39da5ed90934590347928af273112730309d485de34cfe8117e4ee420d74b51c59513439cc7c20c17656b31227792848a54a9a5e8fa243088fa2d12499cb662f13)
(br 51
(k 8 5 11 0x23f0709789a0e2542668932c4e3e08b4ac1d561b34f2271f43cec498d3273333083b90d37975de5446cc943a83bce5573389cbc287394494311344ce6061274b958a2cbd4b25e1de93a1a96d3948958ab94b4d0311f81a1ca28a15bda72f24aa296111f419a437a8422cde1bd0e899cc4db21124986f41974a0b0a4eda65065b211b24e945458142b320a2c9623445a846ca0d56514a0aac77a2c9c90da29752713044c3438d6549968d91566127713102499fc509128687120d26efa2a566717)
(k 8 5 11 0x129226ef21e47e425749d89cec778c60ba9743cef2f25625e933b8318ef2f83aac0ee750ef139d85fc1e520bf83ca40eebf89c7d564ec83cbc9dc4c94afc2fd262fceeab23e2267783a068730c94546062a30343cee103908af2675189ced26287534cc5065650626ef55888caca3a8a546824ec54a4e671313b0f979bc44a762bcd31033b929459587f0933fc1c25695698932bc43c66063f9689793b4ec8420f5981cb40c291b28a5d1c57d7489d95124ece63e29696b4e522ac4bddf2d25e9d1362e91f34c9d11227502275064f8993b2b32d909bc41eb24b493699fe6717)))
(br 131
(br 56
(k 8 5 11 0x25f1328e97ca431cf24be7e1e6329a8952fcec1de5e35890c7c3b9224b5a72f4aaac63a5a12917f3b23c65264bd291acbf5588188fa4e773509e43937190bf4652628556c712e48c6b5591f2bd2613d0e28b2b2073b5f98cc32512348496cbe5215e83155308aacbcbe15e96c8652955585f206499fc51d0f49ca50efb088c84699850e27687232932222293d7e11190a0c4e9033194f8c9ec2fc951d8951ba4d5e5bc88a04950f2205a619606870f25481db4d434aa4cfe27223293a5c8c9f95fa0a7303282486ab438f93f12396abe4b496a55a647e87399488c94124ca0c362296cbc329560fd1949c7c9f88fa52798c92d699fe6717)
(k 7 5 11 0x31c89aac899a72f12e468a63b83b98c90c7d7244cd35f984254fe34cf70ff139485f55889c645789524e1e8d9da2c40d1288929a290372963514444ff1340c44a8b434691112d8891392d1d298c925242485124ace458a96254d72d049d2cfebf09d4492331abc929139c92d4492d4a95e15f4b97b648988d9cca5a717))
(k 7 5 9 0x4844992d2829390cac53a2e29e6a91c3c506762474143c4b6474f2b94f9287f14f512a2b18cc0c2771f9c92f43440aaca3a3e8ba082fe3e24e8f2192869844b4e82494e5a1c843397e22cbf69ce62f13))))))))
(br 126
(br 92
(br 124
(br 153
(br 67
(k 8 5 11 0x13144dfed31317fa269913543dce126899be2f4308ea3effa790d8c8224de934c8970c29328e7738cbc20e8e4ac8913a654c8ff1fe8fcc451cca318eec1131328653ba74c2a309d2790f0ee654581c4da18b9c328e2934c825b9c4f2544ad467393b8197c39d1222cbe16c7fcae6a3fd1722eacd448b917acb063e7f09dcc5ce18d26710654e88fcc4e24aca5c7d827730c1c53d030ffb0c7d133288b8390d20e7639ca4a9eff95847d129516cd641c8191f83ceca89518f88f9948fa54c237b9c2276f9d86129f578ebfe6267)
(br 55
(k 7 5 10 0x1497fd3c770b64193289106525125d1593093b22416d1249985a63844988327c5d3a2868b049a2cca89053b2a7532194830d28910644974cf211a604f3bc5c8ba4d3a22c45a84934c89d22e0bb174999412717b2c652b0994993b98a24cf13)
(k 8 5 13 0x4aa642592641a8c096e71669344893126a2a65062544acec30a84934599c28d265450f559dc466424edde9788b13183899909467f1422869683112458a1b0a5e637f831a9c41a84b1ab2a8871879dd56262a313a30841d948ca24cb212421fe9620d66274ef25738b44864a43dc220e614bcef1330f49870d2441d5f90c95fe0b2c1e4a95bfc45c3d57350ee1266125ca7388834d4263514ca548b8a7a5d332183841b9c4192d25a25e932f7f98c2244b985c23fc2665f0d132652e8614ec8a9df17083a8a652a9314e24c8aa5431984ee22a9512a6d4586b227511168cc5506ab3384f0ef4a906670c622f2b499172ac3398d12194fe611fe32893338ab4192b3fa65471f)))
(br 139
(k 8 5 15 0x1822fe071f454b5a0a52e2a45446696a344ea234cb0c640ef0de33dbc821276fa2d8627518e8b1c7c2263f61147b2c664252c44cde1bc4a9fda6612429d18245812655e34f641308a94e89d90c7cb3a971592cec9294f276424362a5150f11324c774751319a8cbc29f0d2326935843c645b48b8cd2e8e06f41cbd0d0655192aef2924351220e9f47121a38369bc9303bdb632a30499fd2532ace971f75883d1c2fe0a48505a3c7e072d027489b1dae5a0df2d12d44d168e514514338df6d44d262a2ac88b4c21b459da231309322556a30fe1965e20ed3a3a1c3f90e11249d8cc644c498d7632230f3bafc1856639da6124339545fa3a614491586a56a32b)
(br 146
(k 7 5 11 0x10708b9dc4c4b65610d60a8c95b4e0e1fea14ec384ee1dd8252d169389984486560bf519a72b8387fcec8292b3795252d169389a748991345860860d2ccf3b0f64bd8250d2f33afc9d92f89bac4d69226321a7c0cc24ec43854a1d7f030939d8368ca3ba1c935fc4d3b1f12f5580cae12771f49d1c8ca8b2f898b1926a7cedff15)
(k 8 5 13 0x8195f899032267b8fcc48f83ba1c43d1f82a4cf641cff47ccf3b2628c8a1839630a4c3556709141ecee8789cbc8382576340ccf212c690a55fe47c27a1f311033d9dd0f4f21e4648e8938cd2e7619350d7341e633b8988790f86cd41fe879952a10eff5fd3e5650c9d9cf1d44c7394bb58e7a7c665e4648ccec8cc0c2bb4326b0390c1c34c890895fa875138882a2d3a50cd324303a7cac4465f13a38598ab286bf95a5f19103b2cb497cd42768e41d6343ea22fe073121a0715999c49a2c8c93b226626132d742cdce4b4eb13190ace5620c31a1c9a92b2181d3e3e990ab28f038f8ff51e2644c82b9ca8bfc44dff47958878c64548b1ce8969cac446564451246419d1689aec4e5ea7))))
(br 115
(br 139
(br 74
(k 7 5 11 0x28c9099c809f424cfa2fd0e6128a406420d3a7a8b3b96893146d9829510932cea3254063b4b0d68891d1b244db6661ec47444c14ce939584ec7e8313b6c9127b0f65666e41c89909fda71f028984328ef2299d262254f1144acfe20db24ed131f242226933308730d444992b3f87fa8b05a616132b646990669112a31f4f735)
(k 8 5 12 0x6f1f47b0f64051a530d33d8ff210fea30f650cbf3f9072fd0e10743c0480c84bf9ac0c099cecfa892989092f959752621e8921f335190149448602273059290c14f50ebf01328a1c04f7358185fc6c2fca8d76569314b8f9354ee36a3869dc8f837c7da61edde16130a248f912d313b3da74d624c9aa72272d31380832169c7e7689121525258fa760a43c8fa1e61107329059592b1b34f3799d0e1dc1953b0f3bd46b30934e895a22898d8bf12b3ea1d824052d05d3b871194fe41d0f1b5189aa241c2899087d5191b0fad943ceccea9))
(br 149
(k 7 5 10 0x6c9fc4e9d27b21c9988774cd41f5a64747b1fdd21338ea7642ef0e93d8a62a30392874cd449bbe66771123fd264463e132937482a84ec85331f82869984a799c308a5a675333c7c83a3a74d450eb310e1fcab2368713a44921708672750e6f99aa42a32529652e3b33059d0e59e3b3328b04c22248dc74224f64380ecc2933fc7d3295)
(br 153
(k 8 5 12 0x41c43a3e9d13b0125e8091b749bc8784c677598f828e4b0f0cf92c1c339471f9aacc9291d0a7a1e3b593a66b0311f4a91997897c6e9a33c67d144c8934043ba75d26f8e843f0a67c742899f1f21e33e3f459abbc465de1dc871fc5994e6124a5353b2071d988cf1326f778c48f8eb3094d4747fcee621b4954b94d265437799e5a1327f0894190743acc9888983a55a63fca90774b94f4966b031fea689367bbd3a2244e9bc8391d26512950cf266ca33c9944bbe3721)
(k 8 5 13 0x12126b1f0b38c943838384ceb38fb4c386424063a1c3472b288cb480c76ee24274d1c486e250a1f019ac0c4654623e7b1fda62224450e5fcb4a387b07687a7c8443819112428c843b3e9f3b276ff243071318ec3c90a220f64654f37c85a71f5991b2370d11b9ba032111b44888d161a17e7f27688a2488d3e431f4aa644644be331b698e926a87818ff43c75c7d66a705fa1c80c866a1358dd4c6c89cc148614f9d96c8292133e775f9ac0cee2360ff1f69a066147460903206ff08783b4cc3354a88193a3aea7054749b87fcdd1f699d735121a79fe52d2106769d863e2750583ced6725))))
(br 127
(br 153
(br 154
(k 7 5 9 0x7d2244763e2265695077a8c5f99cd211644aca6983c8443d5223f534a88bcacefa59772fd073be5f491161470346ea221d1d10643c6db2e914f818b31175f2a6ca10e954bcafc84c22a52f11653c853b25)
(k 8 5 11 0x89cb51145c88c0c4b9260be33a4d1254c9934cfe1266745c844ec54a4e2622b137791190911364908e9223214995ea60ca6ca235d14d33aa51b6129a87898a8e3a455de2264b656a310e54c1e2e13241a8419d16931c2a6acb2d9088d107438d977867286428b1b2908d998819d17131271796aa45b4b1b222f13469218da5e4e4b2a2b210b32268b448bf8ad26221138195177889c0cefb8898d2c31d3d524552a671532fa4a5b4b698525a8a8e3b1f0969962624b2f06150895a4cca1a512679084ecbc4e9b31b13a1a42d93b2b98874cadb267549151427f22e226273b22a4bca989a4c468a13f8e94be3e12144d5d2f49c75de23455e3a7494d666f))
(br 149
(br 168
(k 8 5 12 0xa79a4a6a2446d11a78d489aba708e91d287d3e6a65111519118990f63837c4d667d074c0e6b2506715f88d752589a348c86f2fe229a95d44cb5c3c9d9b3171673509789c467212624d46c726eb370d4c88897a791944488cd5121b288d752517ea311610e8b9ca4a9363cbc22c166318f9b34faea4a2fc28e9f3117f259ac745844cd3e3e8d91ba98d953d25979392727b11f25f35ada26221465985b25cc74f09998a263a95)
(k 8 5 11 0x1315246387d1fd2a5d1318192d9ad3c24d16e111ba4898c76064765b7925a24aa94988dd253581a7421ca940e3631ca924c53db42fd265a22f130de9312b031118992681a65168925a9c92d476c2484909943fa566217e8bcd692524a4cbc3e92a5d13152553b6b8453e5b1dbc9394d49c949829499a99c29cbf2d2229889529cbf1b0a5a9e0a24cce16333a4cde55a2d1223a12e8b3dc0c29cb637acc8297e934ec7c74895518652548792b4b12b13113378955599c55a8e2e2731322667538a69030667da48659a84313c8b87d279162623a7d7487f1179a9152a7b26a2ae362ad119c9038f99d16d9))
(br 129
(k 8 5 13 0x92ce490a4b37121a3a0b31117899214466e2368b98a4a18d170e929a2d25b2853e4b39236a3cc63a25c2990f25cca8b131448898ea54f624c33a248da2c4a8e92991229f394dc82d1cca7bbb90c2fe724969e4c517a393126292d3d199db1c4b5121124c48ba79ee4257429e622db3144d1c458895fd260a41453a9f310bf89ce63b1f0a9afe3e2fe2e17f1f07b0f654dde3f4f748a8afc5b1534f9889d153594c225d3a9bc842ef5fa8ba47499e5314614d262a454a75064751b43afe4b35)
(br 137
(k 8 5 13 0x44bbc9ba36b314997b1c44849cc511a885fcc63e4bc8facc97b1d4e0ce8925f110894a8c70ceab3e9533b25e9d98ed90ce41d2a14c3d984fa20a4c521a599c829ec8fa64ca9345d748ca4251c96cec4591537a84388e1a893b8a91d2b656e6347116a4cbc45cecc29363c94458a38e88b19c223515fa8ea6544338a3a0f6120b493da2c8ea56961566d2542358e4152aa116583824243996cb61524f68b1064a841c95475396812b5151d4c256a251a4c19c8713d161168ea22894a9ee6e4b551119b78a953547530d2b096170d967717)
(k 8 5 12 0x23e47dde0b67b59c14b283fa2a7b5995353c198b0d8c9e225275d45c841ee2a0c3610ce47d328ba260a9525a4e43d93e0e1ad0e25f05142414d31520e4163e99126a787f299ee421a47b2648ed3c4762a47d394d60f174a86f12a7f0d92986b1bcce4146c94cf68b77d2c838672332f119b291f46512bb94353908690f643a6b0729e44513214a973115348e96c86938a0c928d93ea8d5225c1ec894ca424752ad304d63e895594f4ba8dde4849dc7d1911d4191722c749b4613d86137a85671b)))))
(br 103
(br 129
(k 8 5 13 0x53c5fc5c2fe67112430522229e83106bf8b887833c85064b57f1726292c16a6272fb40451df7312720a94ed0d7f2502fcfa973b890a5d1619c406433b4192117f1b43d3e3a25c1b4ca8b0e25fa1c1951796897988a1afd059289545cce45c87389deee4301accf539097e29e670b353eae950da1f5250a938db686254a2a4a7d33afe3a25498843d0e4a6782c7ca7a3a101a7c750e494a7aa6fb24a7d96ca9a0c2634f8ea5e4222e92a360a0ff1754c43c999891b1c42a6ea9d92c757f35)
(k 8 5 11 0x3a48ccbc3664a14d664be1b0f41c9091997bac24e1a10e711124a88bb2c844abbc12f2f9089799c978894aa4ddf2d8e89bc549088997bbc2562a8b88bec748890d28b9089dd3d2177921444365de3bcee6f21e888e96ccd6660ca9513545cbc34c85071166c92188bbcc61b24ce1f1d235671b12f418891fc46cc614c65256668b0d61638a99d2a833490515654d06956c855c14bf095495566320ab30ca5952f41bac4186f20c32976420d922982834a9115fcccee083338ef416da2749787f2ce4a673297419e3a304869594bd83078a847dd6115064b5f66732a541dc7f4aafd2717))
(br 112
(k 8 5 12 0x95c0c3fa231325682a345f854afe264363e266772a61eab090d7eba24b2b2cb2111a9b9fc92c7e2611345d7451cce1e08986c7c4ae1b0f55cec5f8830eebf2ef1f438209773299ca31461dc6543c3c31d26968968a395b1ea2bf08b1ae260654399ca33f850899a8c4d7f652b903194869dd4b0cf0505d3389999cfe5952508724eee43512678fc4d1a28c4dd7e6cd4c45c6c82921a7c0c4ac959b48b151958a1194db6f3f9514b49ca5a1f433c969258c44d2517618f97f133dc5c47e769291f12d929bc0f71f33c351622c55c7c4adb26f5488ba4a45e5a45a1d8e4cc89b1c2231560aa4419133d94244db28b87895c445190ed911b6ca2df72f)
(k 6 5 9 0x8392f43e566109697d2144a6422b1f3390f51c34e0f1f30c5c8b921838890ce24c3db4cc244c1e3e22b1787a2c8b82ecae421ec7d0fa5d0a38b9de3e28c1f4553da2e2a12a9928c534773da2d12ef))))))
(br 112
(br 68
(br 134
(k 8 5 16 0x1f4771069922c679ce0de450a7cedcecf14122849cdc20d5e4308122cfe5b9bdcf479093715e4d5071b6dc0c57a564588a23622fb08b998932fc4995edb07aa1c3e9dd3aa3958a88f599cd41ddb73b8dc3c99a7613ba7b9e431f0fb126d3b58b339e3639c4ea370f0fe4687f21e7741d9d46166e70ee4ce1e835f8af15b9a85b99d248d8f5958932be6e7b235b7170ce3d8ee223470f7175f89354c11b1bb2cee1e08da4ccc9b8b799a5b178fc4c4ed065791722ea922e770673ba2c5262e549173ba8c539498b86745b4dce28c2a7174e91623637d2666772be1e4ac33aa52d0639696caf09dbb922468831067128eb6777d896b1c8f941524c79696c4e916468ab17e4347ca4a76504f66f8d85b2931f13a6f259de272f)
(br 122
(k 8 5 13 0x45cc707d33aa4599ce20c6390c59c6c8a0be7d54a8c5494f26b3729e9888b0fe92ff8d81dd068b0b6af1067b2362edb26e519331472b53d3716f47818add946dd24699fe7d97c2de5a12d45add5e11f2f8f4ee2932d07745c5d9e830af1b64ca2e2e2869995e3f2865bd1c1b6afa19464dd6f5b143578b745b3e07412285b0b6af22e14337907175783ac5e3f0309e4ea3623f2d6386f29d6646d1f29d16ff3d88dc5c5f23e0679d9be661ed4eb3222445fe8b88fa62838da2dcf21)
(k 8 5 12 0x4d52917c2bdb6a72668d94e6707c91a8316623606a78297f1f17efb22e2e88b117414ce813ea5b131330611526573d1e060ff95a9c54cf620ca3a9e0b038f8a74cc73941234caff8a8990ee611465390c54877819b6af07da04a9141b69df1a9d0f61ed3a8b8790314632aa41feb34c9167b1468d0ee2fc90ccd524cd16e701dd068b15e28db2fb54cbc1fd321ed16db8d849a2c338de3fcb732aa43ec8132a3422dfe5354ea09eca99339d933a08b6d0533a3be43ecee3eca0952d932cbe2731)))
(br 80
(k 8 5 11 0x31d311fe6392918cfb1f2d38bc949a9365385391714f1f33b66564ad0f29e620eed92cc46d0f6ccae4b05048c6cf62643bccdce19d2f63851c7b8b9332b7cafc1335195854cf7291533da64af1c64a1063fe4a7b12587925b29319788b494f64ac98cbc929ec93298d83da643d4f61072597ca62edb0673e8ca07540994598da95c95321fe9db1c8f8b71ee5a1667b92c5c98897d758f73045d3b37a349894992cbcce4ecb325a1fd2f92c5cf72b6c8552dad90a7ba8a72cdb3311a6116931991754c38cecce4bc8b34c7fa5e679587712e670f6d35fc95f313)
(br 122
(k 8 5 14 0x1b4c106722eb311a06f99c5dce8336aa443d1b9a98209d8f91f98cd43693b174c8a731c45d32b3a5854873aa637350fb39d330d15224b794cc5d7e024e4a41bfcae45c988ef337396ea9054a0e067f959738b32a7033da66424e445846a0e2e53d6ea910e4184ea0e823da65b6650ff3d88d5198224ad90baa756646ca0c5db7794c88728c43b646c95c6c8d924892bfdb620cd92368a905468d2665f85b518bfa385fccc2f9175fa0c8aa8e36e7549f424b1b24a0bfa1c6cf6a0c5c24e2ec70244b6db5386d08a36c843ab6d07030f634d0e10f03639752eb21107536d9265226c0fa970ea838187b8d87b8bb6d3271)
(br 134
(k 8 5 12 0x29c21d0317106999270f25e4ecf64cca888133cecee49c4c505ce4cc15efb35a0e5e39c73a0c915f83badc9389aa45f89b458db4ec598599ed7eaf2562cc83bc92f2fd9ee71489d21c33d064395c7b0fb5f89b13a8387a4c5f88ba08f697abc4860620e36e798a6428d9e146ab1bc89a2a57234ee23ec112f43a5a7508344e5e104ce9d2d91b107150768aa8dce49423f1749895a75cf794c9f420c36d0665a78e74d91b3ec4eccf909356dc0c126db419944e91353cae8e22e9340e6612fa2da440e9e1cf1b4dd663e4bc52e5e4be5717146499b622e770ee9322e36d269d99c3c9d88da488facd2622e4bc99c7ccf3b3bc4df271)
(k 8 5 11 0x73895b6c25cee819491f39d322264a51b1f22a44cae4551a7754889acc4ed2f89b1c97a2653d0e5744389e6d204f65e53233ca7a0d47176c8e711b3ec87b6cee2cc69afc60b6d262bc49accc721ea9887a4d5edb24ca4a08a3c851f8b95e4adce28f1739c9698e47c4b57f13599ce619ca641ce9da8dfe24ce713652c6d73b4e2e2344bafc184c15f83d9849599d669312259475b789797e53184ce2fc3093bb0c7d827789be4e325)))))
(br 108
(br 124
(br 146
(k 7 5 10 0x938b893b19ec4b9265b0b38391716f1f81c149c8810ee1b506671ec822aca72566f15e7b2d90745d67131265194940e3e25e9311f73acc8189799e668783841d2f43897cad265d15e51e3f39898610d33f9532b1398987b12b7799da68190c51ec281c7c5185b3f91f22e2613c438f67f69d2e2e95)
(k 8 5 11 0x26a1841854f1795c144e48bcaedb13096c7cce2064be671f44c2ad1247d0fa79ed1623e89bfc2068d95889899ed4e52ca994621f053089328e972b12f146ff0b70f9590c3694e4e50229d1244ce72acc258c2dacd13273033d8910ce812722ad3396985471f8ba542da668184193320e0f4b1472f8f92f878a1d7c45d4c43d1c185660b4b3459475393b64d4310f47a0db43a88b2cebe116a0a4e76132c743996263bc3386f9993359c4d424cd030b3458e70c2874cc3c10c674cd160877fa251f4c8871131f53c4d2b31))
(br 139
(br 74
(k 8 5 12 0x2263f1325e87851984ef250ab82a52206a64ac6998f07a09774152954c55a2a20c4ad333396e0f4151844e0e8120a41d13a0a24a087f4088acecfaa31021132ba0d4cf65241847ba4ddc3d94bbbcd44567626aa340ece08951d4697417abfc459ea24c4990cca3d55641c9a95381d3c8908a7a9a50626a2b494a0c0444a4c24deaab1129286519d0780844c0496a96f5a9a0d3241c5663e132837a99c9ac0c949378090726f3b469571b51b3c8da5e205419595b4bc449667b9a83db4c8125e1dc69d3d033525a2e94f1eda7598f88128c97946081a7d660735809612573725743292b0cec518a3308b346ca8b4e974125640cd3a7cd64ae7)
(k 8 5 12 0x8309141a8c2067216f13539ce106a3678a30b351b3e5220c14b8dd3c4cb3d06a37a88181529933a8d06e78099423b391398e9ee2621c8988999d03395193318e0ce8754a8dea11649cbc0868141846c6cfea3678b092f45ccc29e7229b3b4b547191a60dad39791b5186d0da6914636a649ca060a10f4f087a4a068325739f49288b4c8818983dcac95a27392561ecfa5d20e95a043b9619a839e0f394c90720e27ce5032582a842566f22644cce7d1d60a13334dde29d0f2f11a9788b31ca926e9cc75ff1311318f115484f1532d2191125e4be231f31ccea38c8534b190e939793551ccc46cc64991b51b3e0231c778c7a5819e82b367a8dea89))
(br 127
(br 74
(k 8 5 11 0x46c978a0a26368b0a399a224a49abd49acc63609998d0626ef096cbe8219e62c709b829418988dd4c2a44b9ee6a8d89b94dddd208ba893994c7c9ac6dea3a51b23f290aba262653e374198c0c12650894a82f598985114c9634cd030a7a493120a55a3683131ce505571b444ce1367505f0eb3155a6447e72204b61fd267d5191b2230344c89cb48791a88a4c7a94218d027d21e8291b51a229911189a9cf72b)
(br 62
(k 7 5 10 0xe94cc3a517130be468b6a323e33a2613654a8e3246dea08b73c650511651ca48d894c6d474174c0c8985369ed314f1319ea5a8e324cd41234a97a8a7cac899168dc7422cae23733679472974bbc8285f24d460be8299e0646626c7)
(k 8 5 12 0x6990e9b22643a9c638990ae8351bd48d84d666352269b88b2e995de253192824c88ccdd412368fd4d16f58186d236811191173981a0c53c99c769aef4d83489b29eef408d54ee90934cd1b74a26103194a48dcd40cf2b53c148ea671381889a9c9963a848c91323ea72831b74840c654116928a373511b47dd3050379a48f8653d8bcce52527134591b0ce19d1d08b1b9aba453931574cb2f1193291d232930f68ea373574893524a4916268b0a78c93508ba6c648dadb4174a05de28d0304099c33a2eba52683136394110624e5e4449d8e932d06266723246e6a46d338e899c751ba089d9965e54d1126e40dd34189a2d5289)))
(br 115
(k 8 5 12 0x2548745c7c22dd24a844a86e999c6c4d45389192c163e14698c7d410958fcd666b313250d3baea4a4ec2e91234dd21135151c742a2e944cd44a8b745c3e664d49ad05491421dc409064516941cddd3652624d49553898c7535999354dc9bcc549a0a2636ef29e518a39888b28e324d483d244d5d3652622544abbd4e4c498a6a4c5dee9a0a263646c3e88d9f48dba50221f4f4ad048d9d3351511a6864dc164b030fa19d12525252e9522cca721e43d67258284769e7d26a2cd03251de237353293592845aa4b31ad4c459022f8811a91b2a4fa5344488a8b2c629a53289f5de244b3929ddd246c2ad1b4965e67166539ec47e6a166a7a49374ed4792c1446e6225f1b33887a4cef414452b2b)
(k 7 5 14 0x4bc97c4c29e270321e116408994e64a4bc4965e5b50c4d8e053cd63ee9137255bc144cd124a8890ca4bcce957d829a2c409259ac6ca0a0b0759896a8ce92224465efb0811fcb35187f0ae8b1326f04ecdf4f45c74474de9b748e904dccdd211a7f51d3cfa3a452d6646d3d2a141378e99ac75131b77820d3247e52f5292809f48f935262a2a531f2ea36a311f9888d8391f7a88fbd67288a5492c1606cf)))))
(br 124
(br 80
(k 8 5 11 0x184db2564be26a72266d91541c9dc7d2b331131a92912d8fd1d2b1726624c995f93307f4c8ef45d2db7190de08b69d2c39e3e8bd0cca36837a2c459ec45e866dd94c24bd051ff4714352e2e22b170c347bd91c759b7652d8ff4cc5fc544991617f1f3d8831064996cea8adec45d266dd941dcc252d07948778a87b5f9b74fb187b07f9ed2e25c4b98c6d49afc4b94e25c9329c8e951298e896a5c939d84a53b49a274729b6ce325)
(br 74
(k 8 5 11 0x2a66dc3c95c1d1326b1f1264ad0753e5253d073a86b25c41dcf7b21e839038fd3cc28b11323a9c29641ca4516571522b472e8a3afcd3207072071fa7c5c20e3e36e6647c6dcccc236c8fd2e5252e2a2bd1f049924a7438e27509229ce31514b8b9498389b3be664cce70ea938f839da71741d1fa79848f2505fa1c839332271f979b60c67f2062e5b12e25f134390f17e8717f17319dc8b90f999132573b45e3e1a7332a82f88bc1cfe5b20ebfa3a4cc21268729c47e66698a39dc5e2b0d)
(k 8 5 13 0x12d4cc43d074b13b3b8812069941a8c87b6c99a2629d364723e27683ba87740c31a06a720e1dd0743e6681a0d0e4a5b74f0c22fe2e10f3b14625e8399a27178f9132669288309d51bbe5b170439bd073b3bc345197e18cbf6989b106873293b106652fe9e07743afc8e28c19d0e6f23a9b999034cd134bd4e06332a1c47d1543a6c4cdde09f3b8f9154da0e830da24e2a22b49a3afc20e0e16c83519b647c45e875d1a7475f841c1c4b906a3143292a1c7e06bf13381b6c3765147147170ef1f227074186da5c3ba1c45d133b88ba0e7531a4d7e4710639c4cd1573cbd0e3fc69c5c1ff4943c0d7e40ca5c65b74f92837a0c43cde21e6f3ba1c3f90210e699272f37887538a314999cbc24ca71341c5e1a71)))
(br 109
(br 140
(k 7 5 9 0x1010a17fa2c8692d39ca31729e4dc99d1e2f5922e494a3c5c8e45d0fa79171019ba86a391c8ba1f4f21c741f48d20e2e20c2fe2e3e8834590cee1d49290f2cabf8b9c4a4a1a7d498752bb290f699525434b)
(br 134
(k 5 5 6 0xa7c0c3ea571b113579134991324ca0935a49dd172f0f65790320680cd52a24c57c04fa99)
(br 146
(k 8 5 10 0x1f487a8222a8329aa45a5499a915a083a66a50cb69322a831bafc4d5ce525352a6e24d53247439e67353590f20a8b9a49a8af26735505536128e45e6a2871744e82bfbd91c2bf4394929236e99a8d628487aa6c20a7371c497a8623a719a9dc22e93389fc50ce24a53a4ca0c1cf35999ad7f650a59a69212b99d261e1fc83286af1319ac0c14e621f49db8ba63a525511527125408796d46819f53ae9a088b8bf8dd0c8da76a30693b9420b6a14aa0c87cd49dd2e534f)
(k 8 5 12 0x24e1f5325287a2a2362ea922b132668d87b4ae2e1074b1dc9993387a2f2b94a8412f1cf154a4caa94592b46d134c894a2c9b94d8d8aed36269950cc48e828dcf150a38e8299470f8ad2c8aa37359995352c87942a5c6c4d5ce266a34ed3a1474b94c769e19e73a0ca11658d91b9a91b22673c56c2651de9788314682103a1cd666772964cc99bfe3a2671d142a5ca6374f45ba40d2832e841d2d7e4c6361f4266ca4ed464d6a70f1322a65a20c7d13274a84229a421c41a2ecb4b948a98ec6e9e2772922a46c3ec565e4be522d29e53c4ecd31587cd6661941ed299a9a420e529907d20c41d64999a8286974f94bbc3487d2a63a52450d434b94c6e2f01))))
(br 115
(br 74
(k 7 5 10 0x47d1b0b641bd47a8ef41c550128215d062b295a37498aa031726e20e6252dea4d428cac9aa36838a91d80a2c47d064047ac7443c55168d8cf106777791b8181fc879ab4c77454127532488fa3735288518aa2e56e92362832d141bcc95018b84c5266195888bd496869a0b6992a03171451a71d98cae3e99)
(k 8 5 12 0x4040fad38ca3687414a4a0499919699012027d2ea0a2647d2324c8cf26b010759ad2492a65193eccd46494a091b0e3339a902970de274da40a0c506c65967641492cec82cada653428906771159a93b4d506cf99a2dd2ef0bf45e022027d0fa4188ba4ceebfa49412845fcc417e871f45f9bcdb014c8a4d3c36afe321dc0ca75b2c6c1b481a7c64a0941206ca5069f2574c0c13567a068b74880c0d0e21c43c54235df015187f0379c47d81a1d7e4047d0658fa641c5ea4c88126646e2af5404fa870ca3e91923b01819374651b8bafc46e824648b40c3ba3a22e361dc43cee3f3599ba506a9))
(br 127
(br 74
(k 7 5 10 0x4448d25f3317f0325e08b468f6a169d3c439112d916117334c488bbc11b4999c5e2a4bc1feee24e0e8d20e1f0fa446674f94aa4a7823afd2626f2950941141bc9d5ea1eaef23a3d6a63d5472b0875f90f2fe8217e878e8a33dc0e62990f507b8fa3735049a8e571d1033288da3af524ca28b29cea33c67a2c50d3e52e9)
(k 8 5 12 0x49bd5051193e94950c4ca486944ce216e32811253e8a14c8a6a75d20f61c50ef52e92511943afeca28ca9a1c28cfa14492a650f6709ad4d0ee9a7850c4c4a4fa4d834a6eca50535a7ba51626c539c4a489d2669e8c9f44e89da791929e97539254a536e940c0c25ce27a897748713d428e3e1bc37a2e06e94d9133d43d89b37ba44ba4a113a0c948fcd5d2693e929264379a69b29282833a5dd2632928283dc0dd289a2d42ef1d22566f388712040bb1d38a4c40c0c9913340cca8b4d86718c5197c27682e9087087319be3af50bf4d9462fc43cbf31a8e9e22aa37a9a4a392594892a6d2f3a48b8be17d0ea39989988fc962e878982e902672529b252a38196cfaa9))
(k 8 5 13 0x28c51ceca125e0ea8b5487522aa97aa1a9510309b81cc441a853214e1dd17131253b889976830374c141d2533b93149492cce1e4cc99a027d8381de6697bee1a0e274814e774f3ec6c7491b4dc7c24a970a73b08334c7dd212e6311683979dd0511b2332f3e8f54ac45de22c7d106991268dc0423481a5834a34fe234810d27f4d8391a4869118ca0506a341422a8da6c8d9327f54afc418505074fa48a307f3b90f5798c4560e93548418833290d266f5a0de48dc0532958b8f5404549294763e1412daa66aa30653686d3e9324d44ca3e8151a0a8307d4985d414388fb1d438a1ca4379a50619c358e2875483ea5c1ae3687119388710de9d34a4ceebf10e32a02125a0c5c1d441c057f1d4c94320e45d7f4994a5606cf))))))))
(br 134
(br 116
(br 115
(k 8 5 11 0x25c9a810ea10f44cad5e1d51f698878daa41761e40a74a29453a95d3387f23e9b2991b518a34e81a66d298779d4ce9b27634d032da1c464ef4ea8e9e7d0a5905362fd06136b74084eadcee1064099d662369b1d44084196c82104674b9266d0b78195e8d9a691298ef0ef21a6c8194c9ac6c888a6d31de3bd469d3ec945891b47c49cadb641d2a52d2b3b8db24a4952e5514e6d1b62a87148c95853819b64a539fe6a2a30f07719ea24ad3b2303b9d5071b2563c93f46d01438834e83ba8c51a1e9e7d5484bc0c1e481d3cfa777784bc8d0709737cac4fe0e0972c4aec1d2a7d95c7da6b9)
(br 109
(k 7 5 10 0x4ac770551327b8f8439067707f4c8dabf81cd429e99a5e790f28b3bbbc41836cd5261dc8ec643bbbc28a1b6665180a2b353e91b0ca4dcf71f07741a331d20735083778879dc1b4eeef2889331cbd16c108377847cfe779b52616c24cda126a340cff351271909d5789d4989341bbcfab1)
(br 103
(k 8 5 12 0x15324a49449aa6b71d1061467d5889328c51cee3b1f1464d4abacc8ca42930faa37b8516e707828a341e232b08f91d92c3cee4d48cc3d5e2a7052bc4d91608b2249a6f77c45661624cc45471b23e255492265e5451f08345cd57258818cceb1758a9183354ec388931f4379c53a47d7246c28e327d58c3c379371266f13ab12e63eef8eccc46c20ceeb7998771261c4b954b0440820eff533bade821dc24c770ef5160a6c608a0b04eea93e9321069d2563bae4275020ca9b136810b74e9de8226c7799b048e881a08631fd4f5887709a4cdea3bcd420e6719339f499758a6a6b3304649a8399ac447cb63b89d24c774d8931dc4eb06a207758b066b4123e978598db355ca660f23)
(k 7 5 11 0x8b107a093f25f0799a0c4d8eb0ee44c4c26e4b032061de273337ac46987922dde2069b047cee81c95366f1034d9eaa711f818809dc8fcbe268b5b8d32063f9de1a6672561de3e939d91307789a071f5b8d312e3bc4e5e6f1de26d6e206b3206779b52609b5ba04778ca9d17e126414d85b8c14d904ee6d3788fa268714c779a6879eca313b69887a4dde9d3ec956305))))
(br 96
(br 109
(br 62
(k 7 5 13 0x4bceeef20644c267353852f2dc7c384be55d4b43cfe939587f12543b844a8534694448d9e46e1e7788d3bc49b863e793b91d23b1f0aba4cc21ec30c0cc7350633b87b18d26e15fae42fe822bdde06d0db1f5f935c224d019aa64a493b3b8b12be6a4ed512c515a694d14649ac499c565f19)
(k 8 5 12 0x2261e48fbe4e3611f24ed3c384f224e33170f9464a68573c9dc2de1f0332a2c464678f70332a648b8f915e990af4ccd4cabf061202b7524f247c36bdc8fa26ef26a7790f3bd353184d63f5743ccc8788ac7c9389a2df2067a2c33a0c459074f25f015b8af779943d854ef31f268831ec7f9aafd32951de3f9190ff350ee5f91f3fd5c8ccbd2628c81cd49a8bf89d5c9ac6d0e2563ca4c40e9e0ef0fa59059aa348e86d0da3fafe6a2fc93709864a1fc3bd354a86d23e7911b5f9850e3850646c53469dc4be9625f4bb287091b0f958e10f67f5f91f25f658ca4e2e1b4499ec0f695499fc1fce15fa0d3210f031271911b8f83cd346da586d41836d347b2762353b1b26b2f879dd16b9))
(br 124
(br 56
(k 8 5 12 0x4d9946f0d31b66637a4c8792624b1f21e9315e81a58a085b9de4b1f01b64b1f3ba4e262271f2bc4390f3789b1066f7d9dc43cfb4d86f43d565ee125e43cc64bc793b92f18c26cca7743887172838973b8f74da4c5192b8994e4a3bc87a1c24e6677cbc4952669bdcdf3b21e778a39de611df154a84ec7c9f95efb1364a946ef1364a8afa28b2dbc4aabcb1a331f4988fa4c47d266143c1c69851a0585a8ce696524a0a7f1f1a64ad49093bbc7ea33989877a6c4d9066f1a6931a65388324cdf4908377cb48986f10637d0441a9e671f21e69a9eb0c565f17)
(br 50
(k 8 5 11 0x1fc13725254c30712f31bec438a7419339787b20ca35f8951a683c8c4acccff170fe778e15f84da1cc221d1612e630a99989d75a0cde3ac8712fa99d6830eb8b9f6a314f41d6e8b8ef1dea3a58e106143c1c77c5e5f330de1bdf64fe4a838e126b0797c8e5a7725aa39133be5e1463bd06eb0e19287f9cc4e2e25f3310682a5f230eb275067737897d3c45e0f2310613a8b3bc4d6e2543857e44d2a6112aa71c25b89d41861519dd0f1f)
(br 92
(k 8 5 11 0x47c898ee5149aa765688935839748284d60e5b4a870a74ee610de1fc506566f2e895a0e95087b853a773086b106bf11a7714fabbdca0c3c55e6a1de9617f2595c1d0f3b11595883d2e9e1dc3bc1e1e44c951dc1dcc29311336895a547730a1e3e0ef0537c8c308ee4ac3fafe2217f5134c54696770ba21cda8383c5c1dcde4e8514de770de7b0999aa74ba22c4ca74da1ec438ef3dc7c12ad32fa4c8c9de48c18cb7339a863379dcc32f)
(k 8 5 11 0xb13bcd31332310f4bdf613649bc8a782932b70790be5b9990f1062fcbc45d1c41d0f999173b3187f22e0a089de4fe41935329316243ca78a8bf0d3208d35f903572561dc1fcb6939d90f1271f91c1c43c87a3f23a4849c1cf769cbcc28722a2fd07a386d09a2c4c7110c6af107919079996d6e5844085b15cdb5513695895d56271128228aa3a4c48d5e5f98e5707a89631463ecc68d1d697a0dde22a82a4da717))))
(br 103
(br 151
(k 7 5 12 0x10f04bbbe22a321e4454643c516e68790f4ea2b3521f1949cac87858c643ca2c249c220632af4185f13a7723a4dc6526fb0af2e64a2bd3243e0e13365165a2cb41deaf1b4fdf723116446f64463211667246712474f9a84ed244da322a4549c5499aa4e1e1e4a7ac420d6e1628370cb4a7c444da32937d850532830f24b88b419dddf33)
(br 145
(k 7 5 12 0x2a2771573787f4a9350953f9365d206a310e4e99c4e89d9ac1cfaa91512664d3ea6e0de7741c648eac22a66a40c99418a93d53620e771030d6670af9ac1cfaa908ad35353e9339b86f2067d41c656210f4c875ccea31d04daddf6132a987d04265522661f3506b3e89b21c834c8309dd7325043ac458d4682162a99ac1d2b67046861929dd7305)
(br 153
(k 8 5 11 0xf2f50797aa0c8388151826dde773c88b98c4950f03137a490f11549f44450354a545890f9a84a96283282a4ce62e2c481adc81a8c9d8b181c9446562232b17dd5e3b6711ba68a91321465b549f48dae66a7d89d3d4930932046e24ca4bd4ff078b8871dc3089b9daa3410a94a93528f5d536560c6419f43e8f29b13754a5706b188879041ce63226f19209b43c881a1caba0cdab90b12e89936a543389d519118d9f63abf)
(k 8 5 11 0x11722e46e0b2d0658b9579588bc3e364ac7bc6c46d63173eabc8b89ccdc45c5df6163194e656f512d588b18b89ca32b12323ddeb1da991f05ca360a4e5631721e475337375a0c82888dbd7e11fa0afc46c161e13a92d5c5c8b992c15ee2af1d0b9928958bc15d6137abc74464eebf2563393788bddf69310549a764e53b1273716220676838ba3e22e276f73ec4636153250ca99081a0afc546827b858c45024748d04da0a1e5b549f44151a2229a98443e2f51a084bd463a9595a8c26a7d5885fcfc21d5228d257bd048c9522a52ab188846457aa4fab11520db1b0979aa8cfa1dcf52af3f41bdc0fa638c83ea1d52bf11a2dcf22fc930db1b2dd0e2ddea3ec1e4c34138a563a12a790c245ae60b03))))
(br 112
(br 151
(k 7 5 9 0xb713618d06a9153131412325bccd062645496c3dafe271f0f21554cde44687b0da6f45ae49b112467d92311a8338abc28c418835bccc0e35599c3c5b8a4ade66fb8c8b722c2fc639990f919bc4d8de10313439f55222c8321f35115419bd7277)
(k 8 5 12 0x1339f895d045cccca0d5e1e17e992a41ecfa8b12b4ce1e0e3258f9de2615e8fc0c9898d47e4a88892cacbf518992a45c9deaf13a3a4c41905104da1164d9e43ee32b10b4c0d33050999dc4cca4ec7938adc236419bcae8f247d527d58847cf6998285b8b73794f16e6fa3ac5f61ec3ea4c651dc5483dc94ef1f8981bceeb913224a37ae4ee930d640849626b93b9f441a561ea0da833bc6d6211332a0d320778dac41b5624e8f58aa1cfaa987c8c368fa2fd13234b122a96a3e7d5494110e2bac6921c50f2fc47e26775c8bf08da88a32568d1327b3ec4e222624ccaf3284d3ea64368ca162f524a779dcfaa91410de8d1413bac4fb4917e2770f3bae63717))
(k 6 5 12 0x132266f222d1f898a958a54298538772c501329e41947ad1c28e0645c7c89cc49a4e87aa0c80a563a1074091345c7caf97a656f05)))))
(br 112
(br 91
(br 68
(k 8 5 13 0x8b4cc2c68e4ed3390c0cfb1f6738770eea948c8cb98589530f4fcef130a91523d9cf69206828a958b3cde0aa6322e4520a51b9d3218c4d5024516154ac5f619f05206ef09a2bea6485f68327e2663f1345818c8afb1224e9bc37d344189a915f640c3c8ce834582c4c6793797420db6245f62447d9e4488f713379c4ef1b09d458630cedb388494c8992a469a2dce3ec37c8c2062e1ac6f45a0d5e08a8313a2989122bec289133c93a6f0f219c41abdf74d04541841a270f4582bd070f19c4b562797d896c4c899e4de5d0866d9452a65387896a8e530f248915f610c27a4410e463e62679379c4ef2f15e7d8f626f032baa7c8d1f738a745c9f92d0664b6db4781b9e0a47c22f3f3b9e44b51645cee7b898459dce724625aa3119489de8efb27e96c4c2a50e19e262ae79226913bcce5f11)
(k 8 5 15 0x88a4488aa421d3646d2d41a6454904928ba15d191f65b25b1b2674d1f3255891b079929de2a24a3f0f207967d5e8e12f7ccb666fb092122777c9bd0e2a48a97490cbc48a43250f20ef15245534d4585f3d47a8a9738ea3f15210e21ea7512488cc6cf51eafb489353229a7ca444083acb52221d3a991b6819ce795386d12543be48112f39d1620a408f943934da991f620cee22d23738991df4d819e5366507736e2e36c6dbe49a1bc7cc5e2a4cc7ac3c8799efb0777c9bd0e0c6db1e43f87f3cb94318aa18e5a4d0aa754c87f1b636cfe55206790db7a8ca8723e1e5de4b5b691039e5f1940a754e39c36cbc27f2f8a9243388736a64518e74b49d97be42371f1f8a78a915439e53671))
(br 81
(br 151
(k 7 5 9 0x2328311799c4c31bec899f61f72d928fb4399e18f1399c4456ca0bbcb3d1d32504670a9b0c562e51d4145422b193e86b265124f91b9c95a824b64a18c3f11b9aaadf64b4969259dc5c3d93a7d8a90f0837d89d87a1c10e44b1e264ec9d87aac3c9721ca5b21f3b44b6e6677)
(k 8 5 13 0x136991b60fb4da7d1c3c9324bb3c4ce6a4cd056d9150fb0f9183ec3e7656420c7d54d84998bbd43c8453ed12224b11ecfa1e417d0e3d88491bee9a2e4570af41091a24976dac43c9418bc545066a1033fb6d63472e89b07fa3bec3d9723bd0f3cc5ce2770ee4dca397552878cf2762749d9e4ee3d47d54d862e2255b11351089678832057f474cb9c81923739371132bd1c33e3689d9453e4648d1b9bb9d32235f62443ad4c9da3446dcecf0cf4b66e919de2fd3789d462e0fe5fd1c5fc5d53236671109339d321dc899138bbbdf207b4987573a6433c43d0e775891aa93e849cad4f077498937d8938b9ce44c3c83ba4ceb474547ebf2a2525262cf2373c3d7325))
(br 76
(br 151
(k 7 5 11 0x14e319be662a72d2831b0ba67ccd06ef1225065b1313626c9720cea20d724b4ab2fc0bcde10e90a66494199d124b489c8c7dccc22c3e9adf622626ab125246664b626bf1225486745a0c9b11282152486bb63a3841a6c4fcd60de654b86f09ea941d1c15379a28b929c96a6e971f91b9c47c96a2646af)
(br 141
(k 8 5 12 0x48a6a39444a2dea2255eab10348e42cf2a25451fbb90347d9e4b64613aa8a0d2b9ab6c7aa2e48551889195666a256db4463e8707541a062ac4ea0c166877a9947e19c8b33c20d0e5fcd44185f9b65a9b268bf5784d8b35f9b41365fced9e4c4af8b9944443fd1d0619e874d9c6ca571562cd9e22c7f6d822e1e9d2288911253ea2870b910e4b4de8990b3c1f4ca21c8344b6e061bcbf166458db2472122a255f4122620b2329edb818bf26e895781f4c6779118987d2273f9daac9b969089418cb77a08892fc95d04878754197f539ab6e3e7b089a38b933c860533fd1c22e8e1360a89379054d826cf34b0409bc9735c864611705102bf1219d88b12172d4e831f15222cb4c863e54c815fd1d06e7)
(k 8 5 14 0x5440f66d89937792424853671242459de544a8cb6264845c86159c4c89bbc7e12dabc4db6545458796516563afc9f9de3bc89d96a2672b89fcac4ae2644d66bf041d1e2636ddf330ef96c7df244c5cb6c87c8c2cc962cc3e8b9a8b6d7f1f3da4c24d7e3bd660cea79192310fa990f91c7cf61b7231deb338abc879795441d461bc9e646e704347c20ccf17439032fc488bf8bc4c2cce253d4c5157240cbf9989fb3c3ed9e8bcceca672b81be0b0307d3686d045934de893fc4c2fc9dc86271f3d824e7f1f1370f32b82837a574790c0ca886f90c8dcf11)))
(k 6 5 8 0xaccfcacc8d1b3bc485128b8b992c4c22c959243b9d4bf08b3691724845924eb135c848d4e3be2f0509fc8d4e25a7f8bc4d1351))))
(br 92
(br 76
(k 8 5 17 0x499ec888decf02fe3e95898bf1c45fa1e0ef925a534aa23f077285fc1c81881c6d7e17e0f593691141c28e3683d2c888838d89383c7d2ae71d62fd2f25f1123e2fd1114699cbdf68782467f268212aa232d2673f2748f8970febf9589d3ad460e937c92f12a237371b57e7f67889266bf07f2749dcae4a4b53343e5e9324a46d121d51b5fc0db7350ea2a9ee3dc9193423e639349dab8f693838892ba25a638f9343088fafcaa4ea4e5e23a9720621d268b22237acd9e1ec4d60647d233dc6c7b8830f78fcad272f6d86d2cc979ca2772f46db624307445671f73c64819b623ea373867c8433def190ab2aa262228f111f2518a3889ce266a336d271914611b30a8d5618e99be4e737a265eef)
(br 81
(k 8 5 12 0x7709dc5d253098c9782ad13118bbbc26a937d90f28efb388ef25afb1de878838b8a2cb5f6719792f2fc558bf4994c25e6d96bee223dc5fc553592be48792510e8d9f6464949587187a4e2e1f50622e92a371f4bc97892c7d2fa38309dc8fcae367128a7f9a92f25e1b673332628f8499e56247e5f178c84c52d8b85325556770ee23ea6a2e7755cbddedb23e2fc4389d13a713dc7e324d51151d5240dde36c969fc559118f91b87aa4818898dbbe821c44c69b0725a47e47111199d84d4ee7f0e21dcff1f75ce454854a5a56d113ba25de07130cb4fe1fd7f1b8b94f43c588b1309119a9fe4ae7)
(k 8 5 11 0x8d92422e79226ab44bbc45859ab6ae8b389a25df1f037ac4bf7584b9573f34c9188b29cb19fd4626f903fc0e6a1e5de4fcb324225526eb48d1b166d38f91b01fd4e8736d66a2e70d3499ee1a66d0da18d2e699850e45d2f22f5111a9096397c7c8d899a4e5f3567843aa49ad1c59c3c3952f4f1f248c43cd4ee21d2159c943f9268d834d27459787f47d0f17738932cc8d966496471f22e2ce46d324a45ea216d6624a619192369be42fea225e82cd459b4cc22351911a2ce321cb052cda71f3e923296d31a70528a166713092a3ac4a9fe9624d7f518bb9cf707)))
(k 8 5 13 0x3ec790498890734e722a28346c8991396c4418c92134358633f916a3393ed4689116468ef3888193397a2d2a1234c891c0d471b12a389590e29991c1c1e51629275134fa3883e97e7b9d44dd1638d94ae564ef13b51bde3a1bd63110a3449334582363e2831f2da8cfa0e3071f5332f6792f296889f41033fa5516b70ce388894dc33d2c38db62a237150ac93e5f1d236b0d0440c4191f8dcbceb113ea8c1fd0e46c49d2d014a848e0e8d87799e967551880a54249467d97a65cea9)))))
(br 142
(br 116
(br 109
(k 8 5 14 0x87a366d3d458c642dcef3ba3e1de50d7f1f3d5069d13a5f91f82a2626b337f8ef47e1e9323e80919bd9019193547d015c91308fd14ea28d9eff1de8cc3d623bc516c30123e7aa96ff0a98fc3c2c4ca0f2ef3b8a980c4c2bd5218d028911b26a44cfe0247e1f23a08a315323162ef0f52a6a5c7d46ff14628d198fc3e9e11346cfe0a34396c28e3ee75489dc7dde10eb910ec19ac0419cc617ca7a55460939bac5de0f54398c4bd82930f54aa8e6aff14628dce162c18c8b177c3e667d1133f93a21c43c069ea7093266f57f899a1d0546c5b93b80c4c9a91f28632ff0af3e895a783ba0d6e1036529f298cc3d822270122624dff650ee25e77d86263be1f3b2c24d4a1bbc3f9df733d83dbbcee4cd0fa7c7d728b)
(br 119
(k 8 5 11 0x4d93b0527e92892889a1b650587bac4987d4fc67c949f86f13b3f2eae60a24a51a4c559b251d4149c853f7fcac4548ad343e8b743e4ab1828276ba506af471b253a4a496af451061d5b213a7d58cfdff130b14d54215b55e274153c22eca22682224de9a915b2494d92ae6c921494d931d0c2768b9b93113644c04deb30b13e8ab6ca8d9e50c51bfdcf1b13b9f93f265722748d8ee46c9d5c9be1e6783f5142c682106a2a249ae51663e92f29d72a10299fd3228ceae703f37a8a4d490a6e7e33c33cdb218d9370df4d2bab9236cf45b641b4de5c8b94bd1647cb14e97323f4528d2f09d4d9311f5135772a4dff33)
(br 127
(br 84
(k 8 5 14 0x448891e44aa652597a4c9facc6c94511f55d2cfaa31ce6c921338e507bb3ccb35ab945928729341d6834b10e40b9c4fe4af527ed93e92b0faf507d9089b9fb653323125a0844b6662264e70f5599472b1b228ce73665741163259ac6c464a0a242c64a5b889254bc9921e8b49844aac991320ab45cfd1228d1b95d05b31307298e5e0e23598c6c844bd4d931a6c1345f72a6a831253c8c19787ab045ca62e531a4ea63947ac6d662232519c44c6e5626cf52747a936d94c88936426e7f2323e4de7e831b23c8d923eab2f87a9d52aa31364483ab963e19cc17a91b6c98cfa29e95c7c4488997a4ce726a4d906878b725737a293526b3faeb644c8750faab33bd51733)
(k 7 5 12 0x1330da89adc95a669b266b90da28c9988b46cfe1eaa346d6111b7aa2d8226d633595a540ff3346c4ac889b66a4e9bd62b30a34a899919292c6664c43e9332316333b688f8f5506363d6972b0fa50a3e07b8fac683230ea519615eca722c478f88fae657339a88f88b284b133ccd6ee5))
(k 8 5 12 0x112588a74de430f1567591321f255984593b95b4dcb051824953f04ca6e7e4fe83235489329f352225041375736cfd1192c8c8888b909214d9119ac6dee09b928e247d1b4598c9284d87745cce3e530494bb1b458a92e532b3236458b703cacc8b6cd0e832187b3c53ca093323808226665c94c3b85caae3e838784068640537235983e94f9f9164fc998813eaa647019a8a794f4d67e266a95cc051b14f50db30f90830426572d38fc1656e7))))
(br 96
(br 122
(k 8 5 15 0x39c9b1ff191264cdce870b750cdb050972324513a3ecd59e41516142992321c492c653a1373924a4c83ea1c932ae9b9cbdcc2043a6cb72551bfc5090617ea19a8a3257430c2871f68ba0ce22ae82a0d6ecf36c0c26b414ac4cc3a8de838c85894636a0d6e2871917e1f6a33938c0d9e2fd2326a918bf8f9fcb77387b8fa990fe4586d3c8bf28d3f17f33a8ce5fee510511ba1c5c0fb574d87d11621f233e94686cf028a6c24e3ecf81ce4f20f64591c519a6458ec1e4764d48e3e9248b9343fe5640cff9a89a6111740c8ba064f6791773d948bc05329521e2fc7d133919239fa2f0114fa583ea566a0faa3236958bc3dce1c4458269bce29b09a1e6024c5f61e5160f2fb22f129508b1ca8733881cd44d64b2322269d3e3605b9aa66630b687519f5fea9)
(br 140
(br 109
(k 8 5 12 0x5b426a4c135264ba6ea1226879352c458b3d1a40c5cbfc7fd1d2633d292533712f3b1f23e526b930c941e443cda30a1c9aa35725946124cb2a348f8e51b526bf3887b2027f101ac90f3feca9ca4d421030f0c64693c8790f9c9ed07170da24c89a06879dd722267f21e79103a38879ff4ba687f97e6e6d50a2c9990fac96247d1711f3dc3c2c4f6ffbd91709747ce751bfca6c3ca18975189aa8dfe3dc0e9e53c4950e7b1624969b03919032972f13f81c95ee7d)
(br 139
(k 8 5 13 0x814c47d9a7551627d90f9bc94519255f9033d91f09d38afd7250931262a3266bf7399f431fe50c7f8f9a1a1c204fab10f969cbcda1429fb4c4fe4b03b48bdd0d298792d3ec495fe20d9f0351843e86e71a74b1ce34cf63ed0fa1afc50c813eac4495fe679f6a30dd3c20d723fc26be4e23ac99a4a6d266bf5083686d898d344d52ff96a3e26343266a3266bf7391c8185f88351c0c9e14f332664cd47037394f2a2a3d9d131a628e6d89a2c3e8a7a39038fa05ff39)
(br 129
(k 7 5 11 0x20cdacf246a189d5184c9b57e1332306d9cbfc2a6865fb3e3eb906d9ca262461266d7f99e5b7ba84538a79a8a73787da8cbf53e860df333de4a28cbf0811264eccd7e6f7382fd033913a1b4c33510217228a1cdaa77f8a349436c7c107577b854a757e6f679c44b9622bc3dd1a9733858ccd572baa3951abce6862a4615190119ea32fc5f9bdce146a92ae2e546409844fd4d1ad13368630c699409edfe7d)
(k 8 5 11 0x1251ce48dfeb921e7b901739237f9f443c92bdd9e48c5fc7dce1cf23163137fcfc4cd2515e7112d4eae5f6738fb06fa8a3e48c91a8cb6739f47da22b97fcac7db94538a744e524ec4183b499d44957e3ee9e4ad137bca4b60c69310f9994e43d168727422d32234b6116994e8898d3a790f99d544cc8325439b41ed3224cb622c45b4d3a4b52f23ee7133238937b97c898c67743985722cb2315f7ba529dc4c47e46878af89a9ca5abe53e52fb14648e5e4ec97a9e1e89ccce2f9))))
(br 128
(k 8 5 11 0x1334d473a0a4ee366d13146c8e57e524d49b2bf294c899afd052771b5ca540b6b79fa6ab99255f851851e0cda3927e566869a89aa357357a78a322c9506f3c972772fdcf0307f3687d287179a83e850a9f55a19b440e9e55cb750e3e953c89f83d9fe974f2de5249492dc40f71f3ba54263253686d67d0c1f50e21cda0c25b1b6867f05b678819acee17e5b3fd1731899a467f96cff355cb6c759330fb23739251465fccdfe246eb0934dbfc8f94f91b9e7e16c43afcfb0de1f4b610e991f5474f0bf9996950c4187d438df57a7b9e0623f332fc418519fc28dfe87236533e8831fd174f6d849a548188d6da0c6793f5f93f40e9f3126619e4ca8c40d474fa8c6e2ea9)
(br 92
(br 109
(k 8 5 11 0x39c9312b0f3e414e6245d3395d2c45cf633d1722f2b33c7c2da1e7c8369ff311f32ba5849a1d3b45e3e7f21e81881d3c21ce22569310392a0ca7518b90310347e9ebf13323ea3a78a37bcacfa43c3fd0f3491b81d3d16a9115a58878f88b2551a24a99c4df233c19f255fd5c2d87d494713b8715fc7e0743017f25aba4c25b2b2da8c9291b95ccdfe0918b725679172363e7722e9889d12a1f50e6d92afe0629f17277151267397e48c5ad7135c0e9e99c943e9331f5465fc7e1f35)
(br 124
(k 7 5 11 0x99a874b21e2a60610f3322a81d3cee25f175fc7c9792f5fbeca794f9a9a623f2f4462a45cff17f033dea32b17e3dc4ea6481a2221c99abd3e5613a8acadf76d1157b94b7f8e78b899d5c979518ba673b899132fcaba2a28e665565e937d93b0ef2322a4569f2b050eab2ba5c5c1c4ee2547f9ce6b339174ad47338fd84a19332866d3086f34c5f8d3209b4ea0c26d06136da4e220c872067728c46c153b25)
(k 8 5 11 0x11f40c8f8a147e2f6122e1179cc7e072513596a0644d357294c21c6d81899b948d91b988369c63f039a87d0632d8a79f6068754afc494da46c9998c8191199923b49d445a766a19c5f10ebf07d2d9164bd269d548bf28c31ccc4a8871bd52f716d7286f548994952b23a8cac4991a2348fb4e0a34c98c3e2e2567f23f05729352672b17c48e567d22e4fe3f0f548bf34c98aa49292bac9254cc98aa57f3581b9c7fa6e1f635c551a10d353190f21f4341421f43498a1cd66e958b91f08fccd2387cd44991b7f92d7dc5c3f9118d8952228b05f4aa5e45646937d8937bcad52125439b4a1a36a085b9285b49916a90da255314151a50cbf54c7c2351b3b830a36774a91710e6d06ba7aa4928959f6ae635fcd606cf)))
(br 146
(br 56
(k 8 5 11 0x1cea31febf4091717ee709d5f8f7679dc13bb29b47279818678812693a530daa09e5b73909347e2e2fc1b6d29b81917036afe727bc0d9e53ca99ff1f29eb723e47d7f436dca424c5f9ef292561e16c4a50ebf8184e91fa7841c7d7f0f0f24187d165a9a0d7f036d86d28c438ae37a6c948875f8699bd371f04d25efb4da4dfea90934394e44c9fc0ebe2ae4d11a26d266144e762fc44e774b22f3f8f86f29edb23f1313595936ff999650ea4ce3e1a6619dc4c5b93ba3a8b17b094f47c43c4c47e8f1713645c7f5f91f09abf0814d8bf43bfc5fa3f1736d944d9265fa261fea38ba76722fc81a762fe27390b74d9ff3f13f5f94b2fdee3fe9e56c8bd3c40e2e40dfe69afe735f0535f91f8b859d361b57f3981d0e52f9)
(k 7 5 11 0x14e750b77c8492c2f969984222b0be4c28d0ff20e064a473a9cb0985f254881a6cbf4c9b47384c8f2ff1fe9da3f174d8ff1ce6988b175f858aa52995cdc4e903206e71ce7b9c87f86da07517bca48f9ce4a469a76073913a23e40c81bfd0eb11fe9da76d2a92088f9cf3911f878aba3f0f6d88b96dfea9b09f4818ff40ca5b6e524a49c8ff9484ace47fca5171727294b6e6ea1))
(k 8 5 14 0x41426aff4ca543c899a8a53030d394899bfca1c5cb62551738be49a9058bb6c81969207297f8a1ca5b64920a7f8ff8b88ba4c29e86eb22e0db173c9174accdf24cc67afd050f738d5e06565291fe7f1054a6871722db71f08b4984cbe56e6d8f913b6d93b7cc7e663e55125f2b1f2698febf8bc4c53887abe9e1364ad293ec82611f6a709b19e2de2e47c9333e524130881ca54e711fe7388b6d94f29f291a7398bcdcf243c819a7291d44bc67c561f3712f4984dcdd9efb5487f88381a6c40e52bf10f3fe7e1fe931529a8ff94afe2f374c83fe52711ee7d86d3c8fb4cc2fe67519cb943d8e22dc993a8e7266cf0da7905fccdca3cce499a895794c0c7d91326a728994ab3c8184a9c61ee7ac90f2fc4ca5444dca2652b519c8951434ab3e531719e06d418ff8fce4a1a269b8adc3d3730d65298b9394a53745b6d4331))))))
(br 92
(br 81
(br 119
(k 7 5 10 0x991134c94728e7ca4df75720a6d9f6f704e8ce937d8ff04ea24a33520277738f929eff1f2194a69e5ff2d4bccca691212f03a79ce25e47d57131514b9f32b4c8ab0fe8abfdf71107f32a22132266a2634b92b071a891588a5d5622e45d66956d9350ee97d941353bc3e861852f98a25cf1b)
(br 140
(k 7 5 11 0x4449aa3f3922e7da46c724621d350798b9fe062662218e9ac0e4ab31f652d2312d9abee5e4442fa4e4aa922e2761e3fca9396462fd1113b2581b9c7b8b31e8a3cb5f62669d28af7928990c6394f736a1c494ee1b5321de2e9d97be43ca1e224610c26d8b8774cc80c5c43e2e9397887b9caea6b032569b8e7a3a5e87a4e4adb)
(br 84
(k 7 5 11 0x5fa5446d11958919132b2faac46e968728e40e36db25e87a02e710f6d872d85f240ce725622bfe371704065b35978934548adb6221ff2d25a1b66b2f7cbec7b8a7c5c43c0c8f8533ac3db611f9b9d440e568710395a4dff25)
(k 8 5 13 0x47c97bec0b71f81b6c2fc36e67618f8654ac1d6af4f28efb20243cce5e1f22a26781a672b12f96bee2208736d464a1b3310ab44cad258dbfc7d836bee2240e4a24b0304ecce4a13ab38fc3dce1064cdce486066d0bf8f849bed2b4c65e2072b8db942366543acdfe4bc3fd1797c7c46dff2b0ee959514987745d3b256d8545670f23edb22e3ee6a44d25156fb297175f898a761e494818614ba6424d7ea3c5e3ef9a19c445c8bc8566729257c9213e44b5f272c7dce1cf1b2074f10392c7db603ea1e4ab1117588798f91f09a7d36acc9292595889c7d66951314ce9ee50e58fb9c36a6245d014ae360fb1f20e4adb23ef9a88db10392b9c958c6ff1f2fb07f9b64a267254ae23511fe3fcfb88cb47f9f6e521e25d31495fe8a9117dc6e6a7f))))
(br 76
(br 141
(k 7 5 10 0x8192a4448bcc481c949987f44cae6a2743da844ba6b0329e44dca5994c40c6d4aafda61f655a2480a222664ce434f22289ab9bddeff0bf439035988b2564957f033f859c4490c0c599ee6f77b3c3d887698d372895b4d2a1b5dee7)
(br 151
(k 8 5 12 0x133147969ca959214ae465550124a8799bfc7b8f74986d31dff1923e50e423fcba48c26a2625b1f5f8f732a1cda2671339c95bfc369cf19729c44fe863dcc713a7bc852650c729ee4ea87217d8c74fe261ce8925c679fe8b10147dfe1fe75638654aa4e66ef049d3449c86564443dbbc88c4c7791105d89cec8ca4cdf3329e2471189d440ca9395a22f77c8873bce505fd4cef33a54185f644d167288b24dde21d2b331557d8952467792b5798c844a8919ec8b50875466224cce58f9b5fe4ad192460f717438919ec27a1dfe6d22e41a561ff5143a55ced3)
(k 8 5 13 0x99a7f133dc7509d5f9139fa4c52df6cf06d0673fb1dfe2cd9e12aff1ec757c8ff256f717e44e56951ee46489a761eb32327b919233234cdfec749d5c1a68c9849d233337c83a86736be5ef3b1a63de9e34c7f3e43fb1d7f1f17e34d055992b12b82b4d2ae708fbfdee31c82e34752745089d4b9ce3dd9f51958f78c88707d0c66399d0e3d0fe17473c050e6d2757f0305d1f6677c87f24c24cea0cf133fbfd8e0668945890be49085fcadfec722643a2c7d3d844867c8516ef1420eb515f8e7135127f4a86391c41b4c4a8639bd12ef050e4248626ef44921254ea8b1de44c44a1df23fcc71fe21df31f4a8890d244db6427f1e90306b99bec1a6757fc4c40dce1c4a8a1cff8996148c40d9f657bc642549fa434faa921254ea24713a8cacdb11)))
(k 7 5 9 0x90a36116754992159cac3e89790c0c4b9258183ea4a875988d4a92b2ba6cc641bd568945c4c8d91b878a70909b54e8781b9c3a83398d4e08e7506f90a248d45829ac441886234d62324143a9c3a9214a88fa547743a2cdaf9)))
(br 108
(br 91
(br 68
(k 7 5 11 0x266ff3d43fe670125e4ce424dd0148516a90774cc5453248666ff98be49894b08141a8dfe465d647d1940667171018d93326280c6ece204993d428c80cce3622f013d6865d9089946429c4ca8e36536670197bbc3be364191f8b8efb39010990ee12516833be624ce025d908a187a90bd60b031f29092f484a910e9788b5591722e7248532f998890a2ca912f8b94345a6602133afc463313)
(k 8 5 12 0x152cf14e083a9c4e72ff19e4389b9185395329e2eff9cc0c44cd24c889a072310f4f40841a8d034d867a2c08743459e4828814392f40d37250ef33e86152a322e8dc869e24646ea6815392f40c46d03214da64cb01055a36ff2e9460de775894d22d521164c54b5493532132083539cc844e49ca2cc3055388dbbc14e929b4c21326d22dff034dbd42c44d9e50626df213331494468f94851341bbc8285394d1a44c2360af54188d4dc0cda45d2544c97a4a53499233177fd4c2c6328d408831e46107b818779b4de18537251253c87b36881bd4ba4151326646e076f46c5ceea1))
(br 81
(k 8 5 12 0x1ce4e5fe4e5f23e43e51b3930c5c738ab25ec77f8899df2f7ca648ba261f4f21de33a0488aa420627177fc64829fe0ab77bfe36f524253477b9e665362e3bc339df4f09999dde891026393377a6d32055a05de53ca79560fa5f32a6552ff16612da79f432a6552cf8dc04415ea0fe41a0af5203352a49a27240d52cf20677b9cfa2266509973934679f420c82b9cca08180b9c9a1de48d52cf3e90ea2103206ef739f265119739f4f239c3eb3e3725)
(k 8 5 13 0x77a26162898b181bfcfb190797f937828d38989b19e3bc819e5fe82cac7fc4e3644c1df03679353bca7a1e8b7fc8431d3653d357f8a9c85f32f081b3c45bfe42256ff18e45853a9f357fa6c898937fbbe5e89988811b51125ecf1f243e5e2ce260b37ca6e0aa19284d8ef97b9c89a36ff0a594f91a6c4bbbc32aa44d9de53c8b29e9b54c6dff53246206870ef22491a6e9f218d849bbc3eaa65ecf808cf04db4c4ce6a8b29eef15b53ea6a97fc6dea99)))
(k 7 5 10 0x1fe7da8c8b9f650c7dd3652b71f23e5f61ceff3ec7d9dd6e206739f43dce73e87d9347b9f65ea325eb78c929274e729e739293dd3126677d3dfea32664ad337f933112323aa2222d4d208e222c52e62fb4aaddeaa9)))))
(br 122
(br 139
(br 96
(br 150
(k 7 5 12 0x7b14d8cd4c83b9c7d91b3ee922def64149ac6c5b95239d07acdee467f125828837790526a994abac52dfe8d84a97e2559ea0d4438952678bf1fea9a4cd60f331fe708ee565ca3fc87548549327f8d863778994643faa42a50e5b0ca1fea9589e5361c2771ec4da363d93c4d9527f5f9191f6770f66d0e78aaa5060ef73d649aa641271573aa52aa3)
(k 8 5 12 0x58aa4518a97db84918a975891ac55928e36292a90e1a4d64a0afe671120e544d250c3be6673a0c4cca3779a6920a37fac44ad3388b9d53152224cdc24cdce4d4ef1de790a37faa563190ee47cfe8c8a30f6832fd1917e15df725708692365fa0e465ff65152e79a93323633c6f99d26222962ef238fa644ccd60a6d0e2106ef142993184199c499fc728e7a49e4ee39c8726b0545839d0e8b1622647751bbc999158d8bf28c77a37537faa4fa123a995367c6450c50e670173925232ffa5a1c1fdfe348439cf1b132ef3e8e752d06a30ca7389a9748cd2dfebf0ef73877b9cf2247014cc14db4d0bf49892cd6324644c9ec1f536691061ec8351bbcda1b4991364cc15161c26f24c1947d73a0c3fd031ce8aa0cfa8710e2368373afd529d))
(br 108
(k 8 5 12 0x12a8d0832972346bfc48420d2b433bd9e20a3ec3c5065afb70852e5a4169a3bcf63bea6ff043d84778434195c7b96b8636484949b44aaa60e990349627d3c92929b2da88832c5522a244bfc20e9aa9282506c24545d11599d859e95468cf0b13860a2a2cfa69f4828fb70cb64a25a5851a77b845349894fa69348d224439f5523bc2a34b948834c9fd2aff8da8c5188726a893b90545840e432524292d4c82d34da0a3268a7a0ea71b0ff19563239692d1063b913492a4418115071b969436110e5891654903539351b542414a944d351ab7)
(k 8 5 14 0x5fb9c36c96b9c6d91173cccfa990954684aa34feb70efa68712244cdce53268ab26adb54c9a91b96b9cfa263154a56106941d344a9122269b1146a8c8888d12d548a194d77ca4a920a0c404405b677c6e9a276a8a3622895192d2744692aa90a94692b295bac4908f6242329ed3a21e25753a3d748ccb4908f6152b1163530b154c8e5ab722a15ea2106413c91509aac553513e9294543eaa41f552794684ad53514565aa3928911f4949743fd153e84694d152b32d22a7d3cd840ae3ed7496bfc9dc55521f6532522a235494489d24a450ff4197e7b1ca77a36527124a2265a54c3792996a24f611292cb562b724a2bb252432da9896c8473c3e66998d844c145491b3891b4ed0544a8c2a6922660a264411c43fe671b90889266a30a93a95c226668a9334cb9c28ea27b3ed7622e1)))
(br 136
(br 166
(k 7 5 13 0x6f2a451889048c6d7e7b0998d87999a8dfe48dee2244695121f433ca8c4c9357bc6dde414a34cd8e08dd25467d0ef4cd468954b847b843b9c5fbfc7b8b173c64fa21e51e57053dc4c899286565d0cf95a36589ee7d77b0428c4cc1c74bfe561c4449747ba2c7ba9e363dc7b8e14d87136a664656458cfcbf14f37c8c45c1c74bfe66e5)
(k 8 5 14 0x778e26d20b49071929f6a3282538a399b949a92ba48af86f34c7d2ba981d666a373899a6cf7146ef247410a8a565606399b957e1471b7bbfc2fc999bcac85fc7e329a9fdca28dde29333099a564543c5552e760951224a891222646870a93a8bf0a95fccd825722a46d7e242918a98dd1c19d6654ccd322732312141a4a4866b3351b9c2cc90a2c921ca754c91b07fcee43151434ee3691bdd127b708106cf348f2ef10612ba4ccd0e05b43a8dfea90a31339d946ff54ba56213241dcc9f86191a1c77a42b709b698fa2dd42388a923634d3699284639c6ca57125919359988b5b923495214cb9c454a12488b3c8ef246b34c9ec1e5ce1f49f8e799d247fbdd520d38f8d395cfc9d9ef1b77b04db5d))
(br 112
(br 141
(br 76
(k 8 5 12 0x99a1dfebf2846c8ef8cd34465217f9124669a7d0898184cdded906530a25ff2d14222d562426ca6c3c905509fc6c96650a2dfe2073f43c2697e38826d1e4aff438549f45488cbfe5a750fa12198bfe5ad91de8790f4392d121a3c64339ef317fa75061570f1069d0a90e2ef55a073bb295c488753949da1e8922c919feb34e87fb94779357fb6c2fd461953ab33e837934a11deb326abf36881c8cff595b22622ac20e0adb9a82ce433ba7a742b2db82898a6b537fcb63e7b1062633377851e3f2d7292112d3acc5521f48b262a987a0ae7)
(k 8 5 12 0x5d48a0c287472ea246d87fd4d074f122364b1779b61b553251621cab1a794d53e8efb123136f709b21cdb5709ad74fa7bbbc4ce5a39c493eb96321feef2623fdde6d07fbeeae3fe66e53c832a744d90e6d05fd25fe3fe4a0fe87c8c15d3643bfd624cd15739f552c106dce5fe15273c3c1fc634d9156d966ff0977f9b6599864a1132326a2567111a639483c97c44a3552ff7d88782fc3cef5594f3bdb77702c64323a7899c8e1e8712d2724d2066d9c69e2674f7795116791a9b290a92c652fb11a2ccdb58cce924a4246873cacc94b6c6d8c62faa422adb8c833ac48d549364aff1251df0f99b9cfaa3))
(br 91
(k 7 5 10 0x286ef48c8f91604597507219d8a991bfca3beca189991c3c4c8aecc64621c3da763236c38c844588b44a745063e264fb099389291331f44d06432da18991b7190e32108b53a74504a0b6e3e8ccb6722c4506630f041a8cdb36c669b03)
(k 8 5 12 0x4ac95d4cf73ec36d213e921968ef09a308617f8b6c7dde7b0c2e736c142a4fa20aef2467baa4db0f0b37f87d0714c8185fef73e82cd32830fa4d9e53b03908c71b69908326d3248d3599c0c3fd1afb8c87d26c4d8fa48cee9d1513eb1e1e2533b29a94cad233ec2ac7b9f65613959bde470526625d2308d54cccfa246837bc54a88ee99817dee2a2ff3c9f533639334ad231fe4ae46f754c3e4aa31ce099a8ea6919b64a22c7f877739f448cfa739472b8a848cfa1f5ff157290f50c7fa8c4590620e864d5467fccdde1ed0526629e0b2306d2a53a2b2994ce5b1f13b3683ebdc9b11625b1f43916a6106539fef73d84d53a1e4fa7758c6606c1)))
(br 96
(br 130
(k 7 5 10 0x9ab9c4d80ff1f69b9d332d116698b74944ea2e6a2dceb1e52a2a28722c9b34c26e4a09b9c98516679a4929a62465763ee95b9ecdb0324a116cf12d369e42766a1ec739752a14e7b2dc5a64ae736a663eef)
(br 127
(k 8 5 13 0x21c34cf60f687c65261f46f4383e9a5362dc36c65160d29b0a15bc6dca4643f8991326d3ea8dde1a48a9d33309a9922c38afcb49698d84c98c73a1d467d54d3496899cb53616f2d0b787a2e062dc22e5b1f16f15728992671577d04116a91471911f4c9765a3a5511468cc04919234ce972d05fa1cef388614ad74da2a48b0f6714e858aa42cf017294b4cd53232722a44cd75ee74c7c518389529d25e4b0f1de28d26264f6145ce58c644ca728c8e914691ac64a2c4e999c6cfb35)
(k 7 5 11 0x1412c43189d06f1ef35a99b63221c968da835bc0c8a83ec66064d496a647d83b944e854ab253cce6a232991199accc536664caa6461152ea46184e29334c46cb7ac89925ab79184d2dc711f6821161d4fa699ab949691fa7887256994c64611ba49d45266680a1c47e668b9aaa60e0518a38ccd53a2c44d666a3a6bbc28c77a0e9e4ae2a9887d4c6461f44e8a34acfb339aaa61ee7)))
(br 108
(k 8 5 14 0x46c7d4611a36a0d6f03095958b711b1f8193390c1c878a0cb60e1332d9089aa8c9292136ade060f29940c80899266929332d4dc1d67231d24c89511fa185464a6d59ba61e4952333e06137250954948b95b3e0e2246d08b3d88b468a712550d34a6a34db035bc142a3053ea5a3ec8fa327d63854a0b4d2664d953252d3257354a89526b53548699ec4ad4ddf2d0fb12b9a92977a647da344a6a27d4a89aa341de83a6a649688da69f552a38d941106a094117cf6d30fa52d414c94f5047b698a30fa16d96d05329b151a0894c6eda8d95a54998ae5251a234f6c708da69214caa60e082a6a1cef2369094b548286435336a64415064841b642836983691b0581a2d6e15f8f88b8c91f8289f9532310e53d1719a689aa559e6d12b82891a6c36c64a9a69f5d2ff)
(k 7 5 11 0x6d8b37fa74818b324aa94e9bc4a8952327f0feff6d851a9b1509d92b6c99946ff549f4749151d24048d91cd60e22c51cb4a68955b84cbbd47291161fca37d8e999cd6362327fba44a69e7489aba51626a94a024e9a5331b6d91f48c28e5a4ce6b1b2364c64610e8ba691b1c48b9ac1dce40ce90ff74ccc43a36255295bbed62e5))))))
(br 130
(br 146
(br 92
(k 8 5 13 0x930f3011ce9920e1c27912143e566f6cacc6c83fa64aa70b1c47d7e44d1f23f23518819ee611164a9218f9fc4ab05a60c2bf0c2a30eaf90c2d9708611bc4cc7c28c6fa3cac7c87730921256a36cb841860e12a61073c7d2a7f4cb4cbb2d0b1518b107a3392d44c63518cf25a8dd1e5647c51a5474b6d7f433f845b64499b6990b6498f6365661edb6a37086c9325f8613660f5d0d9839d28b1076cacda67d041d063da66421fe8fa869945a748f8779183294c759169d13559c060e0eb3b9a48790f0d2536dc05828d)
(br 108
(k 8 5 13 0x3c9fd0708fb4c9b73a6438491a6c9b8739fc9b45984898ca1fc87b865643d23256e74dd4d322263089b3bbe44188348d37035ba8457d6e40d3626e33d667f21e9b226d395ba443cad8d5d21ece12dc4ca92555084dc1c878958a74d90606e91234d92383887cac73a6c48d36e9a990f206b76789192381ba441adceea136d346391b9089089b41df215461198ba166e120e9b36a645792375add4245c67a376d44c46e423ae57431d673873985469b09b4ac8bced13272b0c1d32d34acb428cd2206a4a8d62126a31cea58a358cae8639ccf08fa8c8b73c84c72c641e760db0796ce4518b367c8d360db0320e7b20e3d9174ac8b238ba4ac4ad2a26c7959a6676e769895a0427f2b06d8fb9d6648c3388797c4d8e9912f89a8dc27d)
(br 112
(k 7 5 10 0x1b64b5f2b71f21d4ba12fa8afc9c91b0fe3dafea3534444b66e7536a642767393b2358e7951911222a68a355ce79c9b46da5a909d434cda25b1f5f92d1366d508a195c5186d857a9afcda7b49d45327d)
(br 96
(k 8 5 15 0x8b2724454e790ef3297e26d2909cafd262fe0737a99233de5e2f31f73a64a583497edb17e8d9fee72389fc0ce74dc41c4e72e92721f35fa186120691ca6760f645984498f6ebb19110f641c7c8ed06b71069b2d85f8e724d4473ce491ca44e5cf530e79c91f94b3e6ea10e7222a14c9014ac4adce472072374d3425e73ded23246eb07f8b936918db4aeda4d4a8a10d317ea37391c97c8cda0c2950137534ca543fd37031ce254d6dba89b672083adcb6a128eb1a831f7ccb44a4d23bd3657495c8c4ae469c9e4b0a5af904b4fe617c84dc6d96ce4f28b4a841147958ef0d2772debb292ba969612c37914375ca6c6f950a3436c6dce66a1b5321de691063786f778a71169b349b477a05d29d)
(k 7 5 10 0xee69c7c9f9374fe533926eef08e8dacc818ef89d344ac9591dde47c2a8b7a8ce6069d17e20da606f519c89b4ddde4dd1334c439371b598ef16e91c0c7792381b4e9a34c48cda5b937032564ac8eef4e9bc348f62fc24ca644d23339fc28e363fc77236a391a6c29a46d38192b256477790f10612d47230f6d30de9592b23bbd3a7d)))))
(br 116
(k 8 5 13 0x256d90d9959239a92372a64898e70ff138a8878e78acadb28b2229192f25e91a6d4e4d42ec0cb31b24e536a711b9c91b268954dc89ce65226aff4dc41c69b9e56b323ea18948b789ce4f7036ca2eba6d09ba9889adcee34d6640dca4c53226d2943cb945826c7d032e54e9d22a22a4929a36e820f29fa36db23695a55cf433f92b23f0723ee76988acd49792fa09dc4569a145a6de4bb2b778e727258cb69b22ad3095a091f15d365350f46dcf036c8671fe1fcd39591321f2b53469a767234d13030fe1466744bbd627d)
(br 92
(br 76
(br 78
(k 6 5 10 0xef1a63bc1f65683a3ed373c8420e3e77b6c23ed38da0eb31de4049a20e932024d968709343a8ca0f6d346d0726c7c6e2371f1039abbe1e8b)
(k 8 5 13 0x3963690b9d2f072c8ca0c852620f2188bdc8b87f22e9339dca90c0473840e56e18d92e39c4ab4c21e0ee50db3486f73c6cfe24c25656d325683828cd26744db5ee11228ae7a19fc72966d324223721bc859b4c728c67f44d54a086dc6d7e18f21839351a60ef34cceb31ec843491790b95136d8f8e50e78bc84ef809f48b834eb251c6c4a89544c46561fc8896735838c73e523486622372b12a4ad0790b4c1be22ef7b84a8f483cc4a0a3622cf983890c1e620e73fa5472887075739fd2a5db0984485b67c8f98392f12a7525e1fc9a8b699df7912a485164d4ab2ee34d2ae7b09210fb6124639e867f02cdcf213388b3fb4e0e28c630c6ef0c220cef1ea5483a2e5e898f91f48c8fa46226dba19fc8fbbe032d))
(br 96
(k 7 5 13 0x12b47c1264d96b943f8a693a80cd4e541896a4c20cce4dcfe8d31841a744688d4ecd4ee12a50c7c284fe4acc421cee9d308831424b5f2630f9879d67737c5c21e561fe3bcf64d31a9c699c21b670c548f9176d91f4565637468d31cb4d257372364de8e3863e809615347fa0eb0d7445e868d95d3e626471f2e18aa34fe22f152868fa067ca761e8b)
(br 81
(k 7 5 11 0xdb8f89395844caeaab68c224cdb1b626f5d4b52a23f2172b9e867f1039c85f9dc758da1e31e26e10f72e921a4913968f7a68ab1e497887bae42890f22ad132b88bbc248ff558819857e45439cfae50c2586772d1ce47d0f21f1b04acddcee53ed0cfe4e52f1ca24d7f2b25e9c81f6c33b88cb49ca75c253496839ec689a699c0ce879f4f296c45df17)
(k 8 5 11 0x778ef5992463839d1267112469e5666f256234836c83e8ef9da24c73784691509a3144acc1bd122cd1a533f82ea244ac89a38224fe8aacd1a533cc5c90a062358e1f448cb67959a9c2acef44834a3ed312e448896981572b8ad75c2493e8c70a6254f2d90ee21ee195c551a8b031cce49468e52cda6484329fc2cd13bd8d99ca346c8d99788914597d0e421a5118fb4c5364288869b649ac067341458c722c61246195432e9fc125061fc3fbe4a6263132ad168d13196889a2e224b445c462a1fe952268b6c83fd0c59a461f68667117118fb4e2f07))))
(br 128
(k 7 5 10 0x448bccee7317083cb58e2f29b44c59c6cb753889a3f0746cc7a091b272a196e91d34438b741c839031ba6a362ed923617e5bcb63e47dde46d232a24da55ca2266d3bd4e08b4d90f277399a9354ca747384da2e721366d272653c85fa8428e6a654cd362ec1)
(k 8 5 12 0x8d408772351625a5d13509216e0e8d3081851b5d1f32d9cc5d46d916e41c4860e47121838b789ce53241c94cac41ea31726a40e531f16e44cf98b96c8f840cd2619c95744e53376090f46c889b2a713926a7560c5c4d62e709769a272e141c0ae95738e74d9511e43ca26a6cbdc2993e828aaec5c9144b84184da3e51a1b497a9a4b6a22c4919269544ebe8d8bc1c36e26204e14492f2c31311a44df3072223bc81dbe5ae18bade92a11170deaf2834d4c9411f32d0657c857cbc87946f94ca756e14e3e51796add4220e29e469c840e461347b41e2f510f639e0f1f4ccb4918194db1f9691348c7796f2d538a29390a9c0c9a6da8d34564d22652a20e692a69936a8b2d8ba858331)))))
(br 114
(br 116
(k 7 5 12 0x117150a33e94191c45ee5055d08722d415b4fa58ccc4e9353ec8e0ecf054d3529998870873ec8c1127d9ac643e9632981b6c88854c4c33c466655532153130449366711458a713244c3be672150ae4da2274d485294e921113111de266a79a6363be2617ea7ccca0a7f2b226235d031a4e4648c518a65060f338f9122571b25e4bd1311aecd4faff)
(br 136
(k 8 5 12 0x89c7c8394f150cf1cf153c87f92b7391f99c55527d0796096e1fe1250ec14594e113afbfc2d99e79246283338a93373899c7c19e66175472b44dfea93ed7420d135891726481c1c698cf384b1aca432b22e2251770c4e5a4ac991332d0ce7b8ef97b3c2fcfee70898987ba2e44d2bae924f6e13e8b10c199c4c588e129c60cce268d039e66bf67839d7e97b3eba15d24a25c27da4a849a89abdcf66793907b5fa25ce11fa8c5d1312370bdc7c9ef354689b14646d233d8a348e5ef720e4ace2cf099a0d7e1d5464bc3d9dea344b9c708e18980de9324ca4e73e897bdc204cea8907544f98ba8d1226cf70933eca4a138a36ba3e4e10a38b94720f3326a247d26e39c3db8499cfc39d37073ed6434c34e668383cbd130fa33c4c89951c6d1370bde5b19)
(br 131
(br 124
(k 7 5 10 0x1f68998899828ebb17a8942c18ca3424d359991234c7da2e711174bd4623ea31328799c643091f134ba3ece214690db533355ca741852a3ed7245e7216e87162fb25e21d171f0b78b923a4a32a11f68f8938ca2e26a8cccc8b43ae58225444c6490887484fe2a2d3368e721e32b94c88d12f8ccecfb17299119608995cc5ce32d)
(br 115
(k 8 5 13 0x58c8c22e3e48c7960963412b25655222d133112b438e21267f12ad32561fd122da7f0fe899994e2e46d4f07f51a24a79179791710f4bbcd04698d3bcd64fa4bc8f82cd2a6799b4c4aab27f2665189545ece34eb36d4cae44d8d3a087f4cd165643ed2542224306668b98c54588715f86b5194d98845ada8726a9cd04205522549a90ec145c544551a1529da0881304549c66a1ad31a6c5e6610f350715486ba6c5ca19172e440aa66a7d0a92867d5365a9991c048b84cccca6d04a7a2e5b667352461d66629b1711fb6d06867f29e4c94145c998f898d341d69ab6a6666d35cc844e91a4ec306674f3e93648440d0ec1206a3081a1d828b0bf28e0253e4669c5c28e5b3e87745d725b81074f8a9f58225f4f234aaa8a586772d2425562f6d38cce6b19)
(br 127
(k 8 5 12 0x4549d0fb9c8b0b4d732d09925e8b8091714222c9996c4c45aa449a5e13445a4e421741ee964d96b4d734d1338a81fc8b5baa47129e47e4625f233cb065a07b2d22aa998855abe2eaa3a783894b59d332d91aa60245491d9c2762a2475725f330fa710690b6873ea8e5aa922a0fb158f957484a592f99a427110e545614aa665ad35cd04469490fba4ac54218ca5aa4a5d0454c5c1f552992761c5821c44593445cb60c71f979f55333808a4a3e80cb49d0ce2c51f36db43f8933a92d4c5122fe2e21c6994d50c5cf61f72d29b3112d499179ddb4e24d149a39475269653d4948e5e524a0d847d92fa7dd62a23e55c7f91a8c97808b0a8f77909f57335)
(k 6 5 9 0x14228632c1097c04ba25f35389330eb412849ac0499a6a97c65827d12f9a83ed05355492f8ca644d65a5889512b2d12aa9989412364d55222471b6a34247395b85fcc5534d808a34bc97d663317))))
(br 91
(k 8 5 12 0x48d170f670867b8672275322666d235b70312d28e8648e5e15e9d10e10e4d36cb5c2fb15d12d4ce369b7f88b26e0653c46e2aff7d8fb1f6772527d86d2531f08b94a6e06c198a543ee2a22ef922f194687dc549c8db98c5c14d98c5e064c4e17d9dc3688abed6290a6c25ef91f63ee5ee13c89cc0db71996a842684d4d8710a98f847d53418aa540d35960834b6d4238db4388a92687fa6c6d9de360d257d3c9b25e6d9c4a18bd351a26d3a40c4be3e4dbfc1332f8fa062549b91b9c9993291899c7c4e66b1981b6e5b01)
(br 96
(br 140
(k 7 5 11 0x26a4d5b67088ab84f604ce7f031464ee67239ac05ce36c1ed261464f6789ac0db75319e519f72f2b2e7ae9f40493e6bb1706f4bdf2fb1f63e49a9b388e7296203339ab6c8b93b8abe5423dc126524a66b030f7a59019ab6c8aa6a81b9c2af031264994a2ae13ea346d9ce39c3db6c53ccc3d86d23e7d4ca2ea3818a3c5df617efb0bf36e067dd0c45cfb4188b9f67170cbdf32d)
(br 128
(k 8 5 12 0x44c46d36ef96ca4234fa4bc4bcfb1599cd49188d4be660a66f2fc2667645a6ca18d8932fe274d026e7d34c6d360a37fc6c4d4fa4b53581c8e9ecf0ff045a1e6b6d129a1c6e9e234a1ca45f87d8a843db6073508da85174d99b6c11627743b6d3c538872fedb339a89ac8c5643eaa66a2a523a6cce2ae70af94a2a9a877b9c9ca34819694e6761dd72276790779dae42fe6a2e662a136d543baa28d87b988691528d8a9369b17)
(k 8 5 14 0x11f6795f7fd7447cfb3fe363fe272d22646d137f94709b49bfdf71511b3c9f61fe8b27628c7a3ed532da0847e570308b4d88b8fbfe53312461ed336d94911377d5446e5647c8dd257f357f844cd2ff1cf598a844e2a8d22e45e3e1ff15a4cb5f2a10708709dcbfa1b6c8f84ca8c5f8e17d83aa8e574710e5fccdff1b0285b7312994d4c428e967b95849a8c8dccd7e08f9ddc331818ef385f67cc5c998a8d35b61073322e4bc45a2e7b7fd45c3139688b0f2e1097a2c3aafdfe2fd174acfb7c934979b612e49d044bea24be6a26649c7e82bf7f9f62ab9)))
(br 81
(br 141
(k 7 5 11 0x12f4641499acbe32fb2464c62f030992871780850cb180d3c949331f81b6c2822ad321fe2e69808e12034112e990bf80c5e06cf05f809722fe6a2fc1c65a58a6c449294c89b13225c44d2e9ab996bbc133a6cac54afd7335348113395c9f4992632981bfc1124cae63e9893146606e7)
(k 8 5 14 0x2069d1198188cc0dc247d037384b5c31312b9ac7dfeb9080c7e6a2771f0bf81c65ce0f71312326e0719709f448e2648e3212a937c9fefb0b2a0c9b3ee3211222467d35033b588833ec41a02db13180b9c0e335819c2bf04c4e2838187f73c7c2b88fd7c48ea32b9a836a8f2d70bfd731709d1268bbee624acdb1358fbfc0ab4ccb4f99992d7dc4c96915b0a627dc5d7216cef23e3fccf07fd866715227290f7b084397e3f4196aa429a26993ec28b33738db11a67c7c5493999b9ea22341769aa99dc5e0236c73a5b4f1b6f725a3e6269919e2752923e46a5a897cc5c96844d1ca5d252d7cbee332f))
(k 7 5 11 0xf90897fc4c969f61fe508e144cb627551ce898679f5523fc73bbd130119e33e6a226f9ae883079418f6a109e891013ed13448db551ce225c2679f65b190b6c7cb6b6ca69356da841be56e705d40e6a7092b40dce485033ec37a267dccca72d5c82075d3ea5aa11577bb3c81b6ca3b9e321132d5048cb6c1b6693faa6031b)))))))
(br 116
(k 8 5 13 0x8b2bb3f2c50709b2ce222cc95c443de5723094a7567333790f20e41cdad912199897978ef1df2f5c9073bc77ae565a6c451625f730e30f25e58ca44d97e46c67999462369b19c2da8e464fc5f9574327e4ec8e5ea91628d8aed0e22ef3eb3c54854b061e4cc26e1eb392895c1c598b799c3c1533387b05161173b2671125e88c1c54877a861e2569b83d3443cdeb13688b3bc1532b87ac53a43c69a671109b34e56951a634c146819aa1f23a78559127703bb066aa30ea458458cf0f1108b2066b01083112539fc3e66a921eef3eb9c9189f8ab8fcce6a4bc53c8d3a15253b9c24e6713a692913a5ca2c1cf2303fa331358ca64a4a448d82a32332f999f61edb)
(br 96
(br 124
(k 8 5 15 0x1c32512392bfc5bbec2a64a3a9b6255a63ee862e9fc3bcfb1b6718c822f1f2ecbd423fc870ff45b6d722e4918e3252863ca6a45ce3494accc1a572149229e52a45cbaa30794584dc8ca3caca1cb5f61c445c4d425b4abada691f625666458f5721424d8c83ba85331ee136fb4adc48125a1ef5d50994508ca1433b1c9022e43b9029512ab136e6609341ae488926952487fbec588ff8994c7b877509bcb624c8f9954763172124ca8729e47cee1df4947d364ecaf85373d85499589b10f49968af1c31f4993b39c77a8e2e7192a3424d5f17e6dd0c6dccc5f9dea33a805a3ec729985351c94ea718c88321c899dc7fb6c7f88fa2db643ccc3ed2327743b6c3c3b92634a8d729d)
(br 109
(k 8 5 13 0x172ff1fe9d276093b0bfd728d12a29b495c8b9126bf7f94d2664ce36771264eafe022570f159a5a362757f0104ee1e834e8654ad1ab929c5c29b178087f22643d068d1dd2a4cc8da6a7f2260d28d99bfc1de9a3da5e24dc21dc899ed3b0f5ca2c8794d29a5fbfc8f870bfcb63dd5e146f795843b3d7ea92927b8498ee51bde5e24d7f299288b2269313511a5b1c29ac7ec26526626b5749afc47c299dcd62ae7777c3c585c2087aec7c8f8ef47d2a77a0bdd7211758d2457a36a912325c97d0e675902dae4319a49799cd4a48e75492f48eb243cef0a932bfe6b738094514924d622c652205c3250ef9a92f87cce327d)
(br 139
(k 8 5 14 0x13a46a8e9223446ca502126a3275520f70f2be1dc9b9194f77a8c779e427f5d8890f2fc77a8c91bfe93292463ed237f8fb50cfe287493be1e0d2cf13b3298c18c6e4dc8f934fe8d1fe3ba1d46a93ec94978e71294b692cf26287cbd16a1099bbe92117350fe3ed4699917493489d1fe7391b4ce934d54c04a488b24d52438a95197e53449d052d2352f2fd9e2fc54a8c46a230f70ae418c5f9c65e292589fdf61a6a97383da8c3d87b2dc7c3da0e937f83b88b3c84ce0e935cd944193187cec49bfc56552e707f126a320d9e2be4ce23497389b06e52495cdcfecf7d87b28c51c445c83fc1e3e937fd751a137253eca0b4c1cea0cc5525c8a4d2dff3311b7384991b7396f492291b26dfe2921fd1ab77da8e5a95)
(br 119
(k 7 5 11 0x1f6a11462756ee1059543435145254fa3ccc41bde5228ca284aac4fe26d06fb88b3c458c644cfe26c635189b226e109ba48cf5c9a63e18c4aa6c5cc6e222e40c73397846ca52ad32531350bfc384fa958469fda614c3ea8c9ac3c524a49e4a9a6c0666e7)
(br 84
(k 8 5 13 0xe144439c44483b9d2b59998ff8985c8ff44419e0e88b9d2a8d24a2c928b98889b0774aac6460c67f4445891933a0e937fbec4be1e1dd7216294bec4b5297d98c14d0224b117dccc80a323ed36404670ce9695f610f22da6cc7236790119e3193318c31a54a58cf20a1c18df69b2dcb426da7117f8889a70713b43eb319405ce7d0ff23211a833fe033332887919406666510199887b3cff080a0cca10f333bb9d1a954585fbfc999337f841cccd373c1c5188b7f84fe6634bfe0eb908a979237f891d3c2388187ccdcf1912f7f87773834bfcd64fc6910ee799c04fb3507b9f6521ef2510f52e929517323468a48fb9190f175a4ca44dc464a7d0c65f891a6f497da556227688c9487a2e5e43c43a2624dee28d0f97ae5c222223f3599a2d310533ec3dcf2b)
(k 5 5 8 0x11108d97ae45885deda7f10f45a8427a627946ca42361e23622e7))))))
(br 92
(br 81
(k 8 5 14 0x1f26d1b636d269d1413183665e4be2241d25a0aa6421ec18eba21d532f10f4163844c6c99897226374d113117784ecdb2d1de9d0d31b12d5498e8dc8e6a4941e64ab10da4e82dacc8dbbdfe7b10612f2d6389777cbdc20717bc7d0115f8fd8447dfe87ccc14dfe0897b9a477a0c6c43d6216e820ff9da4dc3256d9f42373508399c933498d522221b69b2d6384baaca6b649694f8dc45de099bfd572d275f2fb041c448d9c277106fb438365fe36dde672028391f9287b3fe23510ff1fc929de7629aff6c8ff88c6cfa17e12a7f28869163332786d29bfc07f34c6ece24e9692bec17f2b888e192be65a0d23b8bf499c47cc953b17)
(k 7 5 10 0x12117e9348c978774950669a460de8bcac97bbe5a3ac44cad1af91665f897bbe36ff22e03eb669b21458d310eb38d86ca2c3eace2609da0bec5050e7d22629e7d43acc24d7e1f626c73883ea1c7ba4c29e873dcfa0fb4b8bacd9f07))
(br 108
(k 8 5 12 0x464458891f5668b94b8d89fc6d1ad30a5b4e2eff0485272b778d3116e13ec44486025d52d0ff2511b7f854c6c8d9128d8094e2e4942a49b809174448b83fa3431d35df1b4482dc1d1122e1163688a352aff7d82f9e45d11a7f9cf1b20e7d8ef39ce1b192b252a6bbe37190872369a45c2a6374d77833a5f4d22eef7391b0a9a6c5d9f0122e45e0e246b3464ef739c3253ea8c2a51a4a52d928e73bc1bd1b1726c09b97bbe5a65809252344b5fe43e8626c1e4ff588ff90a0e663fe26ef089a42771632d92be542146458485173373c04146e7808ff778ff8b9f288cb4889de7c94e46d4b3e5118ba3512b7)
(k 7 5 12 0x1272b2561f57f251268d9b646a1e2566d21e3b9275d9493b1368d1fea0cb5f239cff03ca36221ce8d4b5f3258b8db1dce71cf1b10f8b8793b8b1498710f76d9e4879dc3d81c9b5629311b77b9e32058a833b8ba1e5b10e7754c94faa31ce15f2f8784d9b41dc9b96be64a226ef0713c8e74593b0f07729d3a2864fe667196be632096a0c39cf30f998ff89bbc1de4a1067796be542b7))))))))))))
(br 96
(br 109
(br 134
(br 73
(br 139
(br 95
(k 7 5 12 0x4648c9347088a98e927d1393ca542c45cc75d22e47dbf84ae8ab123f1d798248a67d11d36a7474a82a4ce4595359d901649a51e22b354ac50515bf8b93a50147cec8ea622c23a6a3771d31d4c51f33878e91d2b122a7b939fc18469268799fc8a98cfa2647d23e794aabc494e54d8a69fd723cc3f9b4369ec3863e794a89a9a5274540f69b97c7cfac7)
(k 8 5 16 0x33e66203339aa3c9d9c4649d2266e9a0864cd63a23f3b0fe23cceba1e4c9146e9080cd5d31d29252e3f41a39f487846c555e33ce922ac93889921e8f92549c8acd59e1ca7f19e630a5d049398e8e8d22a7957ba463a661253fa759e8fb24fa45497c7c0e2e9469153cabc9b8979e48d87b3c3c87f454b1649052a0e2cf47c455f67f1f68791f63a35732b23a5888e9b52a22a7e9157d8c92c6be7f272829630f0e9a0a3a504e31f3c826506eb1c282898a3446ccc95cbe6b0f679dc1463a4d4eb4688d11a3eba5064d4e11c25451ab920e3e214830f23d88f2bdd27d58c64266c6748793241dce2324c3738a8792642551a5527331998193358ad2cb299f2712a43c8e254f33ccccfe23c47b3c9b895b587779a4b1f7583e984474fe4724a7287b396027907d47a358e9b))
(br 151
(k 8 5 13 0x18c5cc544d5450ef654aea6cf2562e45ca76c6f709d8aa3f1314580ac28c95f3f47bcd47ea26bf1357ba6eae3dcfd1fabf0e27ba6e83332924e89b809578a87cc551f8992b1f29ad8dee0ee9d2765cc544dbdc7ec4e8226c3f6274109d4bba48c9b46387ed6d2e31e26495357bd5e667d22a7985cc3d9e455133cccf7e91522ab98ca2c3b8f74d871325fa17f331627b939271fa8cb3c939658cbded222c1ed927ba6c26c4d9f592fd80bec8792b7b867afe4e4044d6027d7e8c711ef74d91f4ae3299)
(br 143
(br 160
(k 7 5 10 0x8a7d20c9ccac3e98e9990587afc21cba4ac3bbad72147470c9308fcfb350cf9a8879f65614c45c14458b933b3cee8d2260bf2e9dc3084d3ba553240c4cd8f133e8b5d5c0c2955f8c93bc3e4ae10792c2994a863c9463dac1846b9ad5cfa9b0c93b8648f91fcf36b4d8649dc33e3a9bab8299dc638c29b92870b1d2b0fe63a6cfa71)
(k 8 5 13 0x770cf3ba347cc643a48c8951dd7ef39d83fcac79c64546569504aa1ed6546ae79a6c3ce323a52a8b1270b95fd46ae465d27d8e84fa3416df2950a38c97eb92323252a8b17e5ccbf7483f96c5cafcf9ab9f66b3325a7c883202952027d1f3339a9350a396be44ed368cd745fa7733798254f735266f99ca644f835cd4e11c27b454fa1061ed1a9526a2771da581bcd61e7d19e4c8f919287cd4fb853b8649dc7b2bc1ee267f19299951829334ee26e15f8c723aeb0c735a0a103649863b5707f36a0633cb5cd5d6531354c8f708d63c0e0a7b09cc3c41ba4da082c3c9a7711a953089a9f2954c99d3725))
(br 147
(k 8 5 15 0x81afd2b1a45c936f711d1832724ac16a628e3b51594b2a6e41bad036783da7c27cf69b12e28d5f2b7b89da26f98ac9489a964561e3ae561d72b2328b0cf8e9e5722775f1ee970538a89751c3c27429a366a40c4bd5e3acf3e95f15f388a69f23a7bb3c309f226b1518e2549933ceed70f4d83f6073507d81c757f33119588a355c8789b4fccc588a34cce14f8e1454975fd1df22e4aacec8c8c627d3af70bfa39394aac63afb)
(br 135
(k 7 5 11 0x7bc649a8b90797ccedef2b22a26d37136f78e8cf1517bcee5741165469f2263192329bb3e3afb0728a84ca6c7b9155fae6622a757136f782867bf4a9b843266a0cf57a993181a6e6e3a47b8f782d5e572522a455fa1acb2db426e761c5925cc55194ae6a12a4b8468fe714dbf5f229ac91729ccec0c2f70c28f4d94d5c8e432536136710e34d81d044e8b18cba63b33)
(k 8 5 11 0xa4bf4589f2e1097454e3190fd2c45c9d3338cc0c41892abcfa1fc7087f9290cc73b9311c28aac7250a9c96ae495faaf1621f63b335fc4c7c8f98a8f99984a99e2c57e1c47ca565b33798f31e64759f571e6972ae274952e6de4cd3e4548cac51ea37dcac47433d7f2d999150974fccc1e47c9f58e2bc999f5fabf8989f17274a66bf466061628f25caf26df73711e0867da7ccf4666e4d47d26acf1373ee729b13e7d8cf4dc9433c8f3ec8eae47319998f34744c94d9bd4499a4b351f612e99a88974966b3b1f63ed2a4d4f326b573eabe56f7))))))
(br 123
(br 62
(k 7 5 11 0x87cec2326131c0c195064648d81a5c8191926a3f8f74f79abc4d4fe4d5de25e95be43fa66ae0b9466671d233358188ccdca89370ef5343c7421e668c877a7533350ee3bd324ac7f2750f418f89aa827f10693ae4318a0cad1a235624e86512f2b3fbe676a31de2824d26625d460d2a320d41978a79fde6f99d830d046520c1de769a8773be5e11c9d43a8c24832ccc45677517ca6af38f9414d48ca3e069b)
(k 8 5 12 0x43a7623b018190179a7c4666e2552e63079a5e3a2a34f4666a1f2f30fe3e50eb98f8715cc939949ac0676a31464d6060e30f0871f406760713cc76ae26b1f19e9723f37798939de80cec3389d2886779c7e5e9b0ef4f82699d3623a9b0974dcecc62e447ad25cd3c10ac73ca6e0611d33a8a34ce4274e20774bceccef924eb951c9413a719c89f13f3b2be4e24e58d363209f2029b9990619234c9d473b1279dabe5efb0810c67733c504f93b9fcaf4a832a33034783bc51d365e7c8d219c51a1e3e23e06654d8651de47d473fa8c26a023fa6d0699))
(br 103
(br 129
(k 8 5 12 0xa3cc42dc718fd0425666505333508b5b89aae51e504b1534f391822d6f338793305b5ba362deaf418f85cadd1b12f0f045932b741c7f0a770635788723d4622df64e4ab8e145ae49a8873ea8cb64d4b11468d0f3012724ca3c8e90132865a09f52e26a7d851b84fa31c8c0fa7151c7c22d3e162654bc9d074f125a789d90f4ca0d6e1063e8834ccd5fa07d35a5c4e8fa4ca0e4ebf04c93eca0e441bece2264fa23c710f3268fb58a0ccb19)
(br 153
(k 8 5 12 0x32573a4c5ceb21e870f20b117f498b91d7d9fd1e43adc19341214e2069464e3492332d7da5c0cb413e8951358c949349f65a13a991028d11a872563ea3172474b9798386323ed2e7d12f7dae464972799a65a23c534282f85f26a348cae4a7a563e47c47ee65b17329c3c4abec255fa7789579a5cee8b0ca45c971926325e3a6824e54926a2c524fa22d92389fcd20c63512e7d1344b8633c9c50a16e3cc4c9513cd5c6f232ae219e67f21e979e68b11e1846918e5e1d3498781f6468f0fa18df72f7791979a5cee9b)
(br 81
(k 8 5 12 0x1172c445c468e3612990f22afd49cca8311a585fa8e9f44c8458389fcfb418788ed84fd49e2e9b123419234d8ca137493e8830a68c9f4b72d0e91e6799581e516e9102993291720425679589fc79aa697a2c991d22c6331d0b1a89157ed0422c4de2e8d74933353eabc2c2e9464759de33468a0bbd320671994126a35162ae87a350e1e420533730e32b07932a2d2a1025721d3616e9928aef2821c4d23cbac4164a41434a6e830f0fa8290526c9d071f)
(k 8 5 15 0x24e2e5d611eeb3ec338f2995b9273ec545153e94992c3d2e1c23ca644c8e2504953f9f55e21c0ff1775a3c3b9f69709ac049526a2692a7f3eabcc645c4064a4bc80897d24fb254bc3c4c8a4cb51e1dca8d042744294dd3250d299abbad37230772467f4d87f578eb2dc80a5c9b4c9f613e4dbac3f65e0a70116eb9a784abf52e13f4f0fa26c666f1b45bcc2a68b979539187da5c5964a1ddf72f0994d8b726e832322e54e5e4bc5391d250a26c9911a09b3ccc516275331713219499b0a32fb1360e93fafc74a6cfa26df62dc9b45932851513ee3a2c6bf16361a09a676137232764d9f44ea64203375ba2e3e24a8b09b25cfa4c93b459a426cfa4c8da16f238b8918e91f64a4ca6c2764a45c99b1afe1e859392507f348791a50a49d1f5f9f4799274fa2c34a65d683))))
(br 88
(br 62
(br 81
(k 7 5 10 0x16c5062e1a48f8ef1469a774d9e4526762933b3be4a0ef0b68f3bbee8e13a6511a18d1e5b9992522a8ebce3ef913795877d1d03918a8cec3f87f2051aaf8b93349e3a22e7f246ef1179da07331338ba3b1fa08a7a37171366512377a0620c18e77158ba3e6ae929a3cc7f0a67d877abcfe8fa394911ea488f9bcb447c0e6622f3703f9ba6e3f19)
(k 8 5 12 0x650b7c4e8e5b7c93312d8bcd5924be326324e7084b21464a54fe12b3340c999071938443df23247dd5c959983492d067f47afc1450f9a7c7de68d3d840881a396c229e4227572da1e22641192612b9ec6491b779013a4f9899232034f799fc3f9dea79d29510a19432c4cfe28f2b44cb6193230c989d1c77901648f9899fc32a051a44d5711b89b244687cd5cb71530a3cc6af1061ac32a933318cee5063e23c0feae43192f3282a495749c8315721cccf3649a4fe49c91a2e3e5e71f759490e18fd048f89da74d73521e202e907e7999d349a87b23e1e47c1947e6b33c96069b))
(br 139
(k 7 5 13 0x3a474abcfe3da543f8e9468ca3ae263bc3fb1ceb10f1fd928c8fb1d6655b83f9958f230a49fd7e1fd8f33318691de6511a24a80cd4ef464ca7f11a1dee927699c64ca8151a3c0ca811fe761fc648ef25666613b85324a464c21de7f0fe8199a8c3cbae3e9b0ca8d9d609b34cec8ccb43bd19329514651d748e975c7d4621e3cd367f1192332d32a8df683)
(k 8 5 11 0x7713e1fd473b2fc0f3039b81fd927777a6c25a7726e9b7ca546487f3bcbf2069b9d9137083197e23e9b77be52a4b44f89d5fc7caf13e57ba4246afb08329fc8fa8d061471f4dbbc748af074cdd1e63a789a98d7e0f33347d370329c94a485b1b59222a70a5c3d8ee4650126f334ba6c16cee0c72d7c86325af99c8ef8ca3c8a9398087ca3251de6a39688ca3d0181a0c288635f892b2602505393488cc555e4049dc9c18cf33ba7220e3347969fcca22a969158786b3f897d2487afd2d2d95ef927211f57136f33fb252afb)))
(br 78
(br 143
(k 8 5 11 0x40c32a2c1848345ae41b469458f32d8f3a7adc1728ec3d6e47422a144cadcf33f81946d3e9fd06bf0a221dd243e2a4ec74a4aeb8b87710236c0c3cdf2eb30875a5e3ade6f90e1878fe2ae496070f27b2492a3a1a471a0ba4fa3bc64a3a4ece9779392694c33a5e83074c3d6f0326e3ad06f345a6c388e915174c5c408b928a2d061c4a09f3150d3170828fe69328209a5d28b1920caf932666614d9411251e67f34be42649a8316cfaa3)
(br 153
(k 8 5 12 0x3ac3ac0e3039ad5c9a9fcb6b9132428e9132775cadc8e82050f1d4281150eb916f3b1014c87f2af275cbac938872e4ab039a87d1d6b723a7f79afc10e799043696cee22a5104cc0e6a65478b94fa2c43d0e1925145c45cc9809de5c8e3354789911e3e4fe6940c504e913b87be5fa21ef97096cfaa306123afb3cd179d91d2fcfb81838c5497d044be8317a490317e812064ee3a1c6827d1de8b7488b90c23d461e67d4b98443c7f9d8f321cee819171ddde8b648799a4308f326a5c1f4d2651e6494ca384f34b9c5f29b)
(k 8 5 15 0x288b991c94a6bec5ba643269a324348f7179ad243e87d3cc3e994bf3f88dd843ebcd160e23f9239a95b3ec531239a996c28f0659a9f5460fb458faa311791c3d3613ef320c3f94c8d906bf21e74a6d0a3ac45c8b185724948b3487ecbd054cc6c2664625e838b84ccbdf70f05b3ed1b8e8fb4f91b2de5e22f2f87a8cef3b1724c9132e43f8ef3da660a4947d64cb426e461924cc8e9a0c94d933230d643e7217f634c593259a84fa34c98ec0c1f52e1c5131e646c899e6973bcedfa1e64d5de2fe2f1b1617d8f989c9cfe2fc8b864ac317293254dc8c7c9171f57e83879350fe7d1353fcac338812b90f45c7c9f4fe9b1e6b08649f27f958979de154d8fb193170e223e57472dcb43e90f4385ccd5418b8348fa38be48ba6ab93265a0cefd1f6f34d49acac308614c4ca205069b9d9dd4715)))
(br 128
(br 63
(k 8 5 15 0x5351d4b4aba961d3518f846d5d1f87cd44d4eb1d2f38f851ced534749692a27c32add06f38da2c82a1e14c8347c47e6b0fa982be96c902a90a530b6299ed724d5d25a52d64d3c4edd243d929b91c945f8d22468f23e91a6c89ae4953da648e896d5e46fb10f5f847c8cc74d9151ed1b262f3578544f24cc8d3129228dd335b28c91727b236e98ec5ca98b94f89f3a6922650a22b494b427e774d11a25cafa6c4da2cd2f30d24c53717649571943b845cee535c9468d0a616d729f09b3e891cec8f23e9dc3d172a645bcd92699a8b91731f1923ed7357136514bf28ab722e9b9d9352ef458fba63b33)
(br 153
(k 7 5 12 0x4ca1416e7946a6c5ca7c4688b2e53ef31e67e845ba6921de5bd5d0b2f23e3cdfa25dde47c4a88f4bc8c4fa1e1e68b8f86131c79a2cd32f4db244f89927cbf3b84fb258e0c981a7cb626c4d8ef5321e47cbcce0e29b16c4d90f97afd0a3a48d1a418ec98f8b94291c8f8c90d3498ac3c23cb91a56e5b4585265e9b11e456930f246f3043afea64fc0d2f35045a3445add724d59207945adc75a6dd31d)
(k 8 5 14 0x12e47dd28ea7626b2387a6c4babc0d31b11f87add0647d1d8185c8831fa63cdcd29f1724d96f1f79a2c2dc5b9947d418c91d65b847b255f4f23e4b5d69b918749929b26226e3e23416c97a8ba4c927353a78870c68547d7f352623266a8fc7607251364bca29c8c75c857c8c87cbd925163afb10e534ee1e6875f89b10f48ec735348fd11f25a3cc8dd611f2323e91c3c536467981a6c4b50f919251f66aaf3d8a6bf45b9365ae770f1fa91abe5e99)))
(k 8 5 13 0x5c9fb3313e9591f5fc4c939f6a0826e4eabbee7612a2bcfb5749c21e3e939259dafc23cb65fa4f2b899572271f26c21e9221c43d5cfa96d1c43d373b99be446d4613b3bd245cd3427c85a689b43bbe6735031abc77a8c77a6c16e772061e13643d2dde539296128c7c92a9b2bc15e5793bbdf6099a6ddf25276fb9686931c63bec70ddc89a3e52dde44cfb1f72babbe4778a35c88fb86c21def94dd04fb2307d2fc5f94c1936d96cae662674917ec9055677193e97e5b4bf96be5f61f23e546458f93e9194d4349f23ec8d365fcce3ef30d209b34cd4519365fd45d2266bf5c864abc63ac29b17e1a537330955794b5f936f317e83bb88f9dc20d2abf26c389366923e5794d3b8835f86147c694db24a69335fae68317)))))))
(br 128
(br 142
(br 153
(br 77
(k 7 5 10 0x13711e0fefb5fca417e711cc641fc52285591eeaca4e621ee71359e47f8a18b86b3e91713b4b45ba41f4e20e428436c9472718c84ba2c4b9f43fa845b9c5d21171f2ae9dc0c22c8f1764cd41e4bf818bf8b8c921447897a99c5f61351626e6b1fec91e64547ba3e7681a5cfaa9035c7d03458ff0f2c708e3fcfe4dc35c8cf23f06b63a5cfa22b594dcc295)
(k 8 5 13 0x16d1b274548ff64b1c2d9ce0e73fa8dfe1267518e4d4fe6b4fae47fa762de461ff354fa3c55c3a88d799a53e1fd6e18c22e3e73bfd2a10eff02dbfd0e13a693fa8cfa193351ff2d1fee717254aaf030c99a8ff968752c4c78198d1e2dc9a8d29f1fe3f83fbfd8e7d03698e8b3fa842a5163ed6e1a439e8f355190363a3ca74f06498455d42fd172ab92964b1c184a787db9bfc8bae3433f87d22ee97ea8cda4547fca4e916e74a1c45dfe28e86c94a8711464685d5b8611fc8d4eae43a8e21d4715bba4928f747851c953e184ab91f3dec2a39d847d1e2ec99a9dc28d3e31d1e27c8d18ea109d9b51e719a88f0f39a8e446829a85e60c2b936879ae449a844687b6c640fe878f8870d647b1c7fa785c9ac7fb1d3e232c71925c85d3f5d27f8b850a3c8cb1c4aa3223d529729a2e263a79fdf6bf))
(br 139
(k 8 5 12 0x47c9307f5c8b94a984549353f85ccd53a7d1721fccf9d9514663f4709b49687051e62a44792b65499052527b15212a8db2a4c156869abccfe2334725546af08f20c8fc656e274f31433f8854ea0d36464bf57cfc28c952968c9361fde6a127e4a93fa1947a5a4eca2324da8d1328f438fb1c4fe6252d3f7988f285fa11e4ed51519b4458c931cb65fcd49b0c74fc5669ec913a63ae66b99278b94a44a5fb3f25226e7e5d3dc0c518cf818a7ba46791ea940c0fe8f54abca60f6950953ccb6af0e21c4419fe761c52aa33b87ea0d7f1b)
(br 125
(k 7 5 12 0x152af9bd1453c9b9b87529ab9466f72d28af70579fb713fe5e2a49dd1d4f18ea9a6e6f4b126518af0af3593b4bad34f2fd5226f594a8f713735936c7a982bdfa9b9e45bae44ee9e44d7e3dd3a31ccf2bc57d3c92a6e6ea9b8d5c548f61ee9e22c45936fd29ea316d3694f5194f7e8e69629a5f99f311521dc9b4789b5fceeaf03)
(k 8 5 13 0x14ca5a8d1f12e25d530b633c7fb9d2d46ff09b4193b51bdc20cfe2a49a9357bc7c8f85b9aced460fd5ef325aa1827a8c5354c6c968c8d444b84baa51e1b49f3baa8771366b46451ae49db24325fa17287799ec4d8d75727e3247b7e8a919ec9aba5e6b0314633c2e4b62bcfb1f7993526f0529628e3ec71e73f7f8532a616d472d1d2968830fea12bca633ceef38d87b2765b23e13d1f988952a636a30648f7353e92afd81a2c5189b28d43758a94649b15e47d054dcfc255355189ac667ee7919431438fb1c8c89ba6e873f7f833ceca317212ea94d8af8cc8dee10685137b094c20c7ea8cda3fca1ba421cdab94a9dcbf8d88c89f4dbdca59355f898b24a1ca5371f058a6a6b8ccfc9f8ea3e836ced3f46c6793535d45315c86b15750ceecf15245cc5922e49d89727653abaa6d22a5358cd3e0725))))
(br 126
(br 139
(k 8 5 13 0x2543297e1b69e2fcae8f17e40d6e579ec145ce29f354c82b8afa7cbc74b9d2a194e72365747a8c778a48d33346e5e08799a8dce8b28e1a51640d7e05347887cec866910f5495c9dcbc77b9d4683135a7826b4f47a8c928659aa6c28d364965e779d9250692a5365f93592dde06193350d24d666ef2fdce9d23609b97a0ca4a4a699d81f66e8b29e29e654aa8d5e23c53e4a690a99aa3606cf14fa191b1424dcfc26c839fdbe5229f510b295cee2b67773d2ca88b79fa96830e7518559fd0c14265b2bce6a13628d1a0692562aa373976667f0fa16d06b28639033bc9474a52952a8a5ba68e93)
(br 154
(k 6 5 9 0xcfb2a6228d3b2c61dd4753a780af4fb8c0c27e6b53ecb29206b28a30bf35c0e9ec9928b8c9439d6192994046ced36693ec56670f)
(k 8 5 12 0xa38aa630f29a15e9fbed4d9883eaa43eb240a932d3e9b318d93f0fe1fd1a5353f338a94917e4fccc0f67da787d9bd3632f3069ab9328a9498c9652fc3ec4d150a987c9592264fb46420c8644e660a179c6c39e2b3345896c4c50c65f66523222a9b99854a3719a79f69b2f292a5a6612651d2c5144dd3ea656445cfd3f337d8678f6b29741ec9b9fa4a566669f8192f2fc1068b1f6924b52b4f2ca12a45a7e660cf3e96c1ed32bf28e51d3a13e459a4d60b6693fa0e9ef329e1a4cf19e99b289f0a7ced536592d2e364dc4d9164186749a5e2542fcea24e8b493dbec26ca1a2ccc2a4ca1373f11e508d4276a3a58a914254cdd36657d89b27e24c4dcfcd76392d94a49495181e4699d9fc3f89b5b86b3d8a92ba0eca071b2a6c3a42ba6e6626e767713626d06a1a9d3e1f29)))
(br 130
(k 8 5 13 0x12af39698f1f25a10753a18728f25ccb51a25a7b3956f1b23626e6e2fd3a47c89cb48d93a46d1396dec898958dce44dbdcf644d1f7391b4dc1966a9d043a6e3e0509b4cb2313b1f9a8359352a7b23ee7a7a641dea6738b94ee4643e3e0b78791f45ae44edd68f916e94687f97232428ea71b4583a9ec3d935332d4a83fa524e5426909f7798e24e7e54c54ceee78785b1dc9f8da2c1370f235421cf0f234a231c49a6cf217e2353626a74d2531365084dc8c8fa8c4ea5a3fe3f533d8a373a64db2515e1473507f2968f519b5ce28d1f0a1a7725173352722e66a6551b9d3a1a428e725ccd42bd9e2731b13fa79723cc94fe28d262bc508f2e745d351b17)
(br 114
(k 8 5 12 0xe799c548f81fe1f231464d8e743c7e9e13753126e799cd42ae26d0f99c8eb21528c85794ca38f9f4459190d29b3e9191362d9ace3339a9134651515711734aa48bba4fb35bea34103264818a37f9f63f4f0a93885c88da49ce7d8a88740e33339a85fccc4a89fa5f197d9eca194389a36ff94cb4286ff8d92f18f131722dc8d3b8ff4dc5425f2d5c9431b99844d8e4d9b489a3616ee72374f3bae5320773dadca1c4c468b75cc55f6267391629b0f2206e9137519ca3439c3b97e935c8739fc5f8831ed3693388c71625c8e2a30fe278b929afc28dd240e53430930fea13d9629b36d545c8b12e6e60a39ca348b11affa786d5f8a94d9362f4d)
(br 153
(k 8 5 12 0x29213b4dd251b6d0c226d2b2d17e1172f45d377d13b1de2c53723a485b8c94da540fa55d3723a4db51a0439dc43a6e47494ed645c4e71162981f5468ba3dcf6122ebf0f251a6d520fb5bafc468469c4469e5f61349f45a6c2a5463bc793b893126e907787ac5367da4d341ce65468e74e82e65a65254c213e8d2b64f86b1e69d8f89b2e479c665a275ce650872e4c996a551621c9711f7389d2a4a6a38e9286694b89d5643bd2397ae448dde8fba43486932aa6e65b4a98ca8c28c97a2dd2548a343c469c44eeb243d2e9d34a6cfb35)
(k 8 5 12 0x478a34d8fa3fd0f0f7589f65e19e6525aa343d3b119589f646a91929524a4ed19969311494da359207996d269a4fc4fe934d25a5667f3179896aa496a541dd5e2324dcfcfe25457d5d4629a7d25a7563d2646fb07f57935b08a326a934d84d4ef490fe49afc54851d24ee3a4c749a6c548a9146e7328af14665b98a49270f28d368d0b1c8e922be360af126a374cd428e4615e7774d2428d62a9b98a32a44fd3b91d25367da68e717f1b1525f9351529b4989da6e470f2c62e4659aa8d3b17))))))
(br 138
(br 62
(br 140
(k 8 5 12 0x1355644391f4bde6f918e9a9fc1f2ff63863be47fcd4ff7b1fe33e6a948f344ca1a3e47de625e94b1e26937c97414667915fee110239e1e7b8a4ac652205c251c7fa5f7b1de18e51db5139db84638e7518af15eef39cff2303cd1646f77cc94408a3a38817f83fd1df25347cc9ca395da6cb6f62562c48b49087aba9358ca463946418af12631cff4779be4ba50dee13677c9c31e9a850cf4b84d9fd8e51cec3d98e3dd46af91bec5193628ca39fd263cd352c6da43e3e07f2ea8dce21ecf1dc878f38fbe43e66ae7438a48f921f35738f98fa8c9aa5e4bdc29b77879c7c42bee4733)
(br 116
(k 7 5 10 0x95cd497c4c24dcf1713622693146e723dec137499983ba6caf3be868989d95f176793b49c8b19e93abd134997439e46948a31629307f1628fa68a4535497eaa3372b219e4dc8e928111a0ee7f51a6eef8b91f59d4d4a48985b63a95a8e3f5922e9189b1de3be46b1246e7a68ef94d26670f)
(br 92
(k 7 5 10 0xa1bec8f9dc55c709fc8ea55ef2b07b9dcc644c8985b7dcb51f5cd164b5251dc7bcad26c707f8f8fb133b6c7c3fd04ca14c91d252d07f24ca6fb0f93f8f9274ef1fb08ef2964961e7f07ca4e1ee123a4ee4af795a8c8792fac89d1133190e7f7c87f0a09c58e3ec43be4fe93238255070f1414d58e931137c9fdc2bf)
(br 146
(k 8 5 11 0x9b1362fdce79047bed3723226589065849b1464dac6474d25e5f8f74084da27235892d47c96a3f617092d15e51c7c8f8fb9194c25c91d26761e50a4b63e9b23e23f0f939f60b189d85c2bfa0aa418ea324dee1df5d2c65361f49588950c749ced7e4cc2a4fe20546f71fe1472f7b8c729b0fa49dc3f83cd75ee934dca47e85b0ff233dcc60ff131fb2f3dc548efa282d98cff2395897dec8723ee123f3329257d5e4bc8d8e0c749a5c438499d463269fc31887a18c70eefd18f274991c4991f0aececfe4ba4e26e15f891cfc9198f4109d3fc8e0feef91d24998fe2fc971268d27e25e66e17f84b2be979dd417bcec3dc4cd3f38b8449896873f893126f763c7d363ece13dc516be70c8c1fcaf91923123a49dc91abdde2c54515f617bcac4e89d3f87ba5c27994588fe413ba6d46f9)
(k 7 5 10 0x8f9ce39cf3171338fcd44d63e17f477dbe422d1339c7ddb42fe6687a831f5491f1e6fb0fe0fe71b68ff47e67a77c9740fe41d057e3cc93936f97d899a1e20de69b1f2ae91b3ce66bf8fdec3f851c7c7db3cf215e2c44fcfef9b6bee563ec87c7d3723)))))
(br 92
(br 69
(k 7 5 11 0x7f1469d18e67877a8d3b1f2363e6661f67f5194363cb48791b43c10f1f4ebbc3ce62e1518878fe8d639dc13e8d08d7f89f7d893c96926b4988b9ff5514d7fc965a20c41b3c51899a275d2da74275529a89519eff152fb2dcb4ca26a518f30cb337c9351df4987a74298e18791f2670f0a6b29fd6e1443387f99e267f63a34ef611f23ecf92149a226ff4d44fb3c574ee0ef471ae4a574cf26a4d1b19)
(k 8 5 10 0x28c5197e4d0fef916e2dc9b1d21e1343b995469d14607151be53a5240fe8d7089d28741a4bfc4e8c713aa37fbe4a7252621315f9fc47a8e7612b613087f0bf49b1c4e9c2a37f846cac4765f310fe5853b4987c5c4683fa8c1fd469f9591727c4ea8cc718e5345b98c4693ec73f96e5a18c8d11ab706347afd0a15233b3cabbdc23a7554a323ca8c3e56d5f8584a69f4e9172665327d1a07554ada9d13f2b15d49ecabf8e9fd26fb))
(br 74
(br 69
(k 7 5 11 0x3ec73a1c2bdfae90494198e9691328dce22e79a4a93aa446ba55e1e6a91fae967d843c83ca347cbf6923f4498a3bdc5c519267974896a9244de62b12f14949dfb4323a39dfb3328ba49989392be6c2770fe3cc64974649fcee9b)
(k 8 5 12 0x578af51b3c7990f1257eafc7eadcc61d2af23f7321e2ddfa774ad467f0ee4a494c9428ceee917eff0d85fd263e931de4162e3f49345e523e431d269b1353a84d9471f7ccb41fd3e16df22fd135b52673bf4588b748cf317a491b3f41369f49ca43f87a06357961b6cac49a6d1a146937ebe64a61093a089dca5fa2fc28c8e4fe463a92728649d0676f996849dfa2342dde72d1e69fac9e44eeae2fe825784de3a9b49aa44ac930bf4ae771dabb26622ae48e876d079c8c318931027f79be6db2b19e49a6c91849de6f99587c9fc3f98c50e52127a39fdf36d266b75f87124d372d0f68ba8213626cf29f94bf692fb))
(br 116
(k 7 5 11 0x1373309d4dc8c43c9f94bf4234fe498b09944ec8d464744c54993a4d7e07149afc1fcc64ed2551995fa15eef0ca23e8d91a8c4d927499378e8a326c419fc4ae4a934684daa4a8cec3d95f49d253b0f27611eaf24ae732bf4a7170ca8d93b4961e1d53e3f66619485899431cefd45c11d46771522748bb9ccb610e77ec650614d2750699c3c107173b91747e1f251fa3fa4a21e833b89d8f995368b)
(k 8 5 13 0x2053315efb1ce4fbf4518fb46cb44592d10e1fafb40c94ee9b07f7389ab9c4693e5b21ecf458cf3e47ccb5f68307f268f9468e75b5fa04527cfe28c22c3d2749165a1a9a2767724ef37c8e508a7b2761074779be49a079be457aa8e51ec51de6f9269fd272d2342bceafd7d87f3ec498999fcaf7eca48c8fb648c90b2ca526fd5f9149593a2363281192a090f256c90a34ad92cf4692b0aa29a6d3a4ec21ec6136ff9d8774fca4114d2106bf6489f24cf3417ed2445df626c47abc3aa4dfa2af4113e24dfa20c91a6c4da4e1e534eaa448e76505c22fca0bfca0b85261064d94c14cea25c4194e26937e87b8c73ddc2934683f6c220d4624c30a5d7e754ebe64a71)))))
(br 126
(br 103
(br 140
(k 7 5 10 0x20492a4caf12f4787d9d50610675a6840d460fb4fbcd0621e6d4d8f652650651f74d3a9031654985b6678515da5c96066d16d1372594aa63a7122e3a65e5469e4b43be5e75a68494db518e821d531d11d5493b524ee57d3e527d)
(k 8 5 12 0x141253171f609781a2d0e5055123a12624d374170ca61e0ca51a64578873ba2e37311fe4cc4a97441cde1e13751a3c999de3613a94c3ca1a3a0eb4326eaf9ac6cfa106770bf3b83ba5428e8e7d4995f43095579352fd27378bba42664a4e3657f84acb4b2cec3bbac3b93757d0c1373b2774f3493757a8c759c252c9fa4e26e7671b2a4e2e5944bd4c4d828a6dd333146af0c9a48126527d095949c48d7088312e26abf26cd671b2a4e1e2c212ea33ea5a69129329293eabc4e8bf287352989750cc6778d89f069498d6255274fafc9aa824d4a98e8994a84b93aa908720ea220ceec938d3e0725))
(br 78
(k 8 5 12 0x8da1e1471b9d84d9ac35a7e0626c35afc5fa7d2646c519dcfb250fa1070f1060c4eebf3887d40d0228c4fa0c929253e9073b0772dcbfb29254fc0c21f49928fa93a58ff1263e89712e8f45c3c419658187749c5d36e9026ca6a93e443e9216c4ba6c8183bbfd1d49afecb29043e6b497f9773fc5c66b0339c94c6c326c2206a9b8c769e1924ccd5132c264c77227d9289b071a4a2e4ed1bb683bbbd1b0e232c5ecb291ce4decb1d08e9f5462a48ea4d7e081b2ca443e631d4dc95d333)
(k 8 5 12 0x2a73307f4dbec595f6a125e59543172ba40cfb4a81e48370a561f3108b28dfe5961e5962ee90f231cb1a3a4752e474d6bf21e20c7936a6ce218e26dd71712f0f5087954ca586b2b94b256821ac36db6a671092ab9f43dc5dc22fc793a48187f9fd36711337f84dcfe06a14fc94798a9a85f61dc453e4fa17f3308336a844cc975090343d4b11ce325b284dbecb18611de064fc9b7dc941e76d998419e4b6d25f61e4459d26d92a853f19)))
(br 142
(br 140
(br 123
(k 7 5 10 0x9adb45c99e26b6d79c0c3394b4992933c588974daa33f09b9fd2d4f81c94a99533d851c7dfe4cc99894a6e7f2509b9fd36067d20654c25e71a5a8f25948948a10fa933696c94925594da4bd5271678a994b949b43eabc26e4e3ec0e9afb)
(k 8 5 13 0x3687dd0c7fc95f2a121e1ee4e4eeda50c87cde2e43c2d9b64a49436d4c79db4e9999c42965b25f3328c3f9466d7d9030fe9b929d2207131e7330f3b6bec3acc77c8fb3fd0336c95429f25263a060eae90bf79c0e662e450b1c50cbf5c907038bc7c2468f0da51df6930af91e3c43e9e28c96b1d03a3d34a78ffa3a3e4b667373eac45b94626ee9499659d83696353928b9126a12724e4724dcb2c7dd25326e2a424e52e938a6e6623c7126e53e3e7d12996cfc51aa70f7f820d4225f654984da4d530f097508073473f9b4b2d7527337d8459e43ca9e7da0c94c948788d14453d3345bccb2c94b61b453d3316f392da1e8b0d72543ae426af3b68a326a8f028ce45fd0dfe9320e2e06da89452992893286970da41d2df67129a2c6ba918a1c5c9a9634f7f9f606cf))
(br 116
(k 8 5 12 0x4e489ca473c7c4fee613aa34fe3f170eb2871b44e522baf307793a4c9d8fa2c678cf19e7d4b9291439288b50b3e362871755ce71373e817c8b430953f9524da2c4a69e7da5c7d462c36526a2868650cfb730ea1fcee8b07745a5c2a52ebf04b9deca0ea950e221e9e7d8f89d73a8c928932c48fa74fa4a49d45a6e66ff0fa20c49cc62e0a94ed964a53c274862bd16b712692a6e5254d4f093a9afc49a6c1dd254981fd3d462bc58a8d5224a934d9f4b089d51aa653d524943ba756e4949d4da2e3e28d4f23ebf26e19e9307740a8e3f2723e4e9378b93b23c1cb313bb3d16b723e47d2a24c49dec4e99f1f92a6e670f)
(br 92
(k 8 5 13 0x153353cc771f67f12d2d8f31e6548fe5b2991e8b0fe1a4879dd161f73b21f032dadc0db4d2573510eb72da8c4c61e27c98a4aa98187f49afc458ce4388ba8ce2082c5ce2a3b991727e561fd7e0b720d175516e1c5472503fa1e8b21e8196d6e10f458e25b519dc51cac0514bd074f3eafd3b1f11b0fe5051695828255253b935959651dd16937f883284999174ce6247e4a771251f506bf26a1529aa5f319d8fb2a325ab8678fa4e1e043e736d45adc22ee6116b7878268f28b2dcc42d9334e93e20c5bb2c94418fb468fb5489a94c3aa66a945d3c174a93e8b750df612647bee6227c2a53e750da3e9269d92afe06cf09a07f49a7c4aa8e4e1471f29a4961e1e72b4951a939dcfa24ea34adf6f7)
(br 146
(br 80
(k 7 5 10 0x36927136937b8f707781b3c23c5b6787b7b826d3e619b9b4d33924e6387f20ac73b8c72267f5f9054d90310349cee4da4c3a9fe7d7bbe48f8498faf90612a737829b53609fa7e0640deeb89b45f8ff9596e95a889b4fd171360f4829b44bbed7f390ff4a9371fe4936b3e8729)
(br 56
(k 8 5 12 0x10350c0db435f87c94336afe72430fe20c879fcda07f41be440cf66d9c8eb4fa6c28cfa1fca33b86120c7f9fc2528381bac54a0b0f4d87fd94a8da47721e57c9d7f1f17e7d9032073b548e71373b7c87faa449d7eb0a7624f6182be63e20b432dc4194349afc24e0645c24d7f03a1d2c1530f21f3949829a0c97053368534192f3981a6c2729b21ebf49c7e529d0c94986d2995e47e2e7d8694fc18e3626e664a434ce527572671f7f85055f2320c4d506770838f957273274d526bf151595268f812b539cc9f2625d529b879290b641a74648839483694e724307d3093a12ea921d3c4b9d620c36d0e5225c2d92e8d649de06cf20621f1f15303518ff95853df2971e4fb3b87ca748fa1e25e0647c8fc0ea32926627e06fb1f240d2e18c3f946f93c98536f7)
(k 8 5 11 0x5949b2cb4317e185360c29b4fcc4b893e98861b097e0f3374dc7c26d1a17e5b3685216ef91f33730ac4438afa1836d848fbfc26e6efb17f035483fbed92cf2564d927235293c826dff617c89b40df6f71034d89aa76d21337f92326e06c9a88ff1fe47d3b6926694d0c498a91ee937f87b17eff8f9291eea981d446484ae76b8ac5f3912087b8cf2273b2831f4e889ccc99c6c3de7626ca38f90562a913319e54c3d3a45d5721f4f0af46e1f2358b2428d359993389be6c27d)))
(k 7 5 12 0x2cb59165998ff7bbe47b89b1364bb3d0fa787fb3d164ac938bca43ccf20f2618b87945863d0c7dafc2fd377da6c4d9f69f94879252931373ca6c1d52f54bedee26e7945c3f89b5061e8b043cf2612b264d96aefb6789d90379ccc9c903acc5c4190f9b8f20ef0329e1fe7f8b87f40e66e503d309e672cf12b498394e3514d8cf7dbdc4d93e7b87bc0c459f76dae88b90d5707f67d0cb74aca54331)))))
(br 130
(br 123
(k 5 5 7 0x13743136931f21f29b546ba8d09b7c9275ca7424d42a6892be53a99)
(br 103
(k 8 5 10 0x1fd3f290fe9c9a43f9925ccb44989f5ca748d1d650e3640e5211b4f8f847dd3511729d9a9031d28d4089f252690fe4289f1689bc3c4da8e3ee93694c9f8a11d29da884088134a76823a51f20640e3e9d286748a123ee992d451a2e45c8b94ed044aa4a8d30c5c46dd2284948a0c5c4ac6ee6e99b90327e29b4126a8d81c5e62141b18a0d3c3252b518dcb44e8b95b8c92855ba7c0e4a1932513e8da7e1351a4eba4369de26ae946a844688dcd50f4eae63e8b)
(k 8 5 11 0xeb4b45189b16c35afc87a5e0643c9f498419dc35c0c44e1e4fa4ca627c5bc0c41d2c48e0649a6c7793640a2dd29d08b9488b748bf1f2226419c4fe0713d985369f9287714231cee43cc74dc945049aa2dd2284639dc3e58e9b92d751a2648b9921924d17419a6d32951c2898712fe86b909b4a8da06b3d93e956488d2fd7207a1c49b417cc965a0bf7ca4c496ba05fa7cdb2522d26e90a324e4a106499fc3fadc41926a34c93527c9345ae53b1f)))
(k 7 5 11 0x3dcb683aa1e9350c7c147177f89951c51ce6063ed624e44acc426b49508874ac6c4394950830d04a6a86630367cb489a362071b093bed7f1396a6213657881927879743f8ea36935260ef0f24d174d126819f5d3291d245c709f65a43cb69352bb433d8b6cd5d3038f89a8938ba3426aa12ba3891a7d2793522c4d5171bb6c0d9e135b696d508714bdf68d03d8a38dc0ebab69f5ef19)))))))
(br 121
(br 134
(br 69
(br 83
(k 7 5 11 0x4b4f26521474a027f2023a4eb67cdc2333767a4c80905a3874c04cfa7c0ca5a564c44a9d3158b83fc1498905969159592b52cfa791f295a3abc4dd398e885464428d29b9a85bce6261368189d699b4958af3c9fe0b1f11996919498e11071912e4fa6c8c9497ec6c27926069a7dee56d38f8325c226ab2b25fa652ca74c655f2f)
(br 103
(k 8 5 11 0x9aa3a5b4dc9ba6c4e91d81a0c24e6626a8d9594f257378ea546483c9852a47cb75c826b3f8fc041e4ca830f28ea545bae69f051391368ecee3e4e45ccac829398ec7e7e4ac49c666e1344693f4d91d4e6370123e2353eb923e1019ca6e366f10b37a791b53410ab2c551b352321373b47d3b1d99ba44a8af4dc2e4b62be32454a4b25fb5d0af8c896995fafb8d9692628abf495bee7e25409a974aa6c32bec464722689b0e98ec64fd4ea0e672f)
(br 128
(k 8 5 12 0x2bc9d0fe23b17579f44f99227c469ae5a1fcc70fb2d91f3792d1931f3fa0cd244cfb5786913e4c55f170afa692afbb9994818978f854cbc4396f1fb089347c3a51b3fadc8da96af8b8c72bc44e9b3f15f2f7d9dc3f58e1058d9bc9f91d82c7d6e2a48e88d1b63eb922a137218b665419a53e234368d22a5069f0e9349053b8379de3eb74e91b4d457c742bc793292a1ee3f0511f8e95e2dcaf16e774aba4ff4f08ec6e9e1bc146699a9963e5349dc753a23a5b13a6923b1b3f89f9fc1513cd3e7f1f82826aaa416371f11b7d8fd29f2d5249f2be8ea6b1f999ae5e9b)
(k 8 5 11 0x13eb907c8839d9f4fe2e53ea31a634e5a23246676d35ccbc4645c92f41883466cb1d9d91981ba49b88d8988d34d133a49a3f44add33311d698d230a8c4691935a7d7220e8d20ed30deaf0b61c379578a4c1da6614a88eba41d25f69a8c46e5e9b12f4d84c97d46414e9378a8ba4854fa0c95a66a891b8c91b29f059a869cd672b94ec7c4f86b2aab99794d74913136772271f7e8d326ca7a62b9133979dc41a272d26aaf8b96989f41c7d4627c7c94d4f9e4578a321df27d1521dd923d9610ee6b7ca543b95e4da2e4ae9a0835ba351702da352b4f9aba44f9f22be9a3e5f7133f8579f34b23ee911722f35a588bcd5d34925a8f8fd979f7130e9378e91ad3e2aaaea629d979552a2e944e3eb90e93e6c22353f27e7741eda20e97b4c7c9d2af8fa552715))))
(br 83
(br 77
(k 7 5 13 0x97126f927c4bb3d15081254cf88a0623a326933315f7596f391925bd148b9f21fd0e6d8f869994cfb3ac40e2797584de5b1b809451a6938fc1481a2e4763e40cb2c5c4f96f1f9a88ea06950b78fa068199ba427d26474a6a7e060719984b93f337cc74499510df6313f337ccd63e1337cc6622f712b10a4f7b91525a33266a489f19e3e1b65a4914f8ca2a0da67a4be5a6254266f98fa052f2f)
(br 149
(k 7 5 11 0x15f06d7ca5a81d3cbccbc415024ac7c8889f13e6d8198c25e3227cc71f72d0f940abe2a12eaf26b037b91b0978cbdc9d12e7110391879379b4888d21fce25ca7c2c622958f9ec7d87d578f71f2d30f2713683c8faaf0b145482de6af2f638850fb28b067923eb94f8b14552a93)
(k 8 5 13 0x8dabe8e27e3e46c4fc7e0a1269fa59c440c81a1cd61729f44440bad0608d9c6a30526ae903cb1c7f2bea34b3dd3c9c8838f8e12555e40c2563e47e066b1a64d5117b8f781903a584ca04206889e6729f8d81a53e7975a0c4a8b1709112c4889399ac16a223ef720aeb7c9ee9e6509fb290313e938e89f8a842a0442a7d0e28b3310646cebb39e43d89f0da8741c0c4d2bc8f90a47d267d58881a3e40caf4191f2365792cf68119e4763e9f7489a84fc0c4fa4c49cd6674b26a40d1106f27c87573586d137444c6b11112890a9f41c6dee2664f98e6b10aa4a6a4fc6c6990a127653c91d58bee5f19)))
(br 73
(br 125
(k 7 5 9 0x3f8ee1de96a312b4a8492565f96e7ecf14625efd2fc54abe965345fabe7f0115f2265fd1d464eda63e4a389fa6cad31a58b13f47e8a92554b1dabc4c472d39fc549787f0fe9b3684d9c467ae55209d3eafc5884e9f57e7f25e13a7d5fa8cee1a72f26c9787151ae53e17f1523a8ab4c8e94713f07a591d5f9fd2b33)
(br 139
(k 7 5 11 0x7107d5190157ba427d1a1f46490e958389f2557f1511128b475893112aaf8a84aafc4ab4e3f2b22a2c477ad89c913a8a349bc6419d2a56c96ddea24b545b092d4d693151355189f0fac7a8c06967b1064a97e748552a43a4e29f0c21492ac55f29569a6c748832549f088cae2631d1a418af4ad1d620614aac43b84f8ef3574d448c851ea27b89be63eeb)
(br 76
(k 7 5 11 0x1dca911d99a6c638959065d07e9147b4b84d3798417e45308a33acf911d95906672eccceeb912f44cbf7e9c24d8a2be45fa3b510de3dc5f9fcee9d9589b136f73d9f44d92d7c8f60fe9b17e4dd5c7bb287ca6cbf1fa758af838875f89bc75375723a172878f8514def9bccacc24d45fa671d1ee0295)
(br 62
(k 7 5 11 0x4d94b8cc74b114621c37b4c7f4d864a6d7e21c3a6568e9fc9223ab923a83ba4be95135958cf7591f172bf51826dd32352cbf3f85d202309ad2e7717e524bfa891d27f2b23235c54923848cb4c83a33159db1c8f8e16382f93b318ad9ad8f2f04a9fd373f6982775526c643fa6e2a51c4bcfc4bc7e56f9)
(k 8 5 13 0x136c907f4dcd38e91f7c823e3f4fb4e5e7112f6386b4f811d2e4e84e9c33b5f9aceb3bae41a7393c8771e5724bc95c7c445351de561fe0e9f1119b89f1ee7f69a6df2950a94bd3626d7e136a91d64b9dc2a5063ac973b935d21ee9f0ee1dc2a59e8f892693e5ee4041853ed397a6ce218c7ba7c8c9192fdee2fda634c34d7e8ccbd8e6b1d2eb1f23a47bb3c9fa69511d29d0774e8c63a3a4bf9aa221d33513f1d3e63f2b5c8c71d231e2b072fc9791d22b1f3c92f6483ca35d29b17c7b9a6476568a8d325f154dbe52a6f)))))
(br 77
(br 123
(k 8 5 14 0x1dd111398e9011fc3bba66b510ee5ce5e254809dcf22234d2c2a8c7440cd5522034d11d28cd73574cec54854d4434903358f8618189bc6622492a2a288aa3b3b0de439acfef908d1fce213e4a96c7f809112fa97aa41feca690fef92689892f19e26c75520ef1d74cecb2be53a3a434824a1ea21263355058ba6774511b9d91d81d344e63a152349ae022a53b3508169881237370ef1958c440ca7f888832a29acae3ef93e8256224dd0134ce42049f4766f190c61dd2a095439fcfaf930ccc0a2774a88e9f4978d2658087b25e6f11b0df113d9197c83b9be5f6323a4665e2a3197ccdc9a99)
(br 103
(k 7 5 10 0x11d25e3f89da1ce98da8c88ace1a492eb0950fa4acde3a1a65e9902c481a6a233f4bbec474fa10e7d5884e9f5d2134b10e2e91b8612dc408c287518474b64d2769a8b188a040e2611f65e20dd277092588474ee7930a552e1f4524c2526a311149269024aafc2142d92a773eba4ff33)
(br 128
(k 7 5 13 0xe920a28d056491d45c4b87137ccdd27723a74821cde7da5e5ea90977d88fa068dcecfab10ee46c81946e99d827cc2bf1461dea240c25e6a8e85ba79dcdee911f12efd9dcbe660f64d09a46d1f4ac1451cbd320f642afc9dcbdf66b0998fa2e0de5b4a83ba560a28c3ae468d9dc0d75f544ef3345dd27f)
(k 8 5 12 0x950fb2dbe4349463bba4748f93a6b64fc97cde2e3a428e2f5b22e3fa0e2a15298a3abf04d3e897067518a325c81308fc36906359beb72f1179c8b72733b8e83b9933b41ba6669d0534ee7f3e8fb0d27d4187d2361f4fe774a88d81b4b69574cec1b672f909bd4ce969852672f975c5e3e1025b13e610f93f9f4979153f80b6773f9f5d34915240a5a10319888817483fa7c96cddf616c06d52670ce88afc0ca69549fcfa830ee106773381de735b5265e204339f57e4d0289acb644433b257e05b7ce0c324eee93f84bd2e4f86d384fef930a5666b1))))
(br 65
(br 78
(k 7 5 12 0x3ec2c5f640b3c33c5cd3e067d91540c43c1d021945d3eceea30a928902102d3978f911f12f9d92c82a925e40da68105b1bd5234d03333e8812a48fbe4519fb2f4c87f1631b8bafc7590a3ac1ecbe7c897be4e32d8b8a30fd9f9fc8514b8c897c65c27ccb5f69f)
(br 103
(k 6 5 8 0x958ebac519154a93911a58c65022347f09a3fbae667d1021dc691fb2f9d84ac7440a8dd69915e2bc4b667195888ec647eabe5efb)
(k 8 5 13 0xb71f69f2064b86f5b8fb4f9944286493532bf13e4292f2fc254be4b91d11d548c64d5fcccfa2a51b04d5492454a8d32f70395487d26b17748a94c8b71133a55e1956ea9468bf25a652264c9dcd20e98dc5c7e832d3626fb4f89f0c619418c9abf2be9e7d0d209a4f37a65ee25c771131de9a1d27d9947d1ee3b9a55e45d468d0a30962fcc65b3e85f9f62e4cd137dbe40df4b8b917535137da7e2a7f08d578af3d8194fe9f2a2af8d9d619c8125e0db190daa98fa1c5491f0c654c44b605b54cce06384318ce28e8f91199cecb6a94aafc758a3c6cb64bcf728e75be4c60c6a9a88a909a8125e51e774d8c82dbe42a48146d4475c662eaf3e8548ee12d2ed3d2a7f1118ba8c9f87b34e5e9709ca23371393f91944497cb6665b32a7c9696e1a4653f93f22f2d8aabdf6b1)))
(br 61
(k 7 5 11 0x1c2951013de763dc4a90e490772d89546cee3e5fa8c4680a7477ca02406468d58abc28c4abf44a9fe0219430afc4a9fc28c9d3ec65ee990c63e451c7d014a869c7c9f4e8770709a737439846385f11a69c7d46226205d28d579f49558c5c17e322bcd30a33ec644f89f51a744a9fe2a0ee4e8fe15f2f64bf602fb)
(br 81
(br 62
(k 8 5 14 0x1528d1fc7c9d94f52e6b2f0be2fcd22fcc61dc455020f3192fa347e34c20e952f8d31028d1f8f943c7cbf08d3390e21c8d9dd3cc2f70d23ba9e235112228e8973bd449a0d2f91dc3bd3cc23f43ba6b531d23bc76022bc34aa44b87da555e18c973bbe62a7f1ee2a63e44dd6202a90ca812d8fe1fc89a04c73585b2574d115338ff4f258899fd2f1d21fe2eaf3194f05b464e13bcbc3f891d24758b7378c82599c9d96d531f43ac43f8b62fc70a1e060b66721d0248cbf0b670a1cee9d0ce28b1d5487f4e85499c8e9fc205d62d8953fa342a4b6872484a8e92064096d1a67256255d27f058aa4b6879d8af4444e84ecae9f1d4c8b3c8c5b2a71b0fe81831996375b10210f119b91d25c9609746a044b90ea92dcae66cf)
(k 7 5 10 0x4ac7b96d1a791eef92021ee973c84ea3f2b43ae4404953c8953f89540afc3a53e7c97e5885cc7d3a11d3ae3e9d0927c8f95f9fcc31723a3b867bf47c99e81329721fc2698c7e88e9fc9acf0ee8ec052a990b94fa5a58840a7489857be52a7f8a8fd2548d11d5f9fc474fe16f1d4a9de02fb))
(k 6 5 10 0x6b2c48b8651f43598e5f256661020fab9204b7334eafc588c70fa1ee7d34aa4953584aac5f69710e1024ea3f179b840ac52a9f0fb09d8bcdcca1f31525cfa4545b9171ee4ae2e9f2dc7d2a7f))))))))
(br 126
(br 128
(br 139
(k 7 5 15 0x2bc4aa4c40d0624cf24d4ca1fd2a7b0fe9b14618f154989514322b4993a7e937d8a706d18e794fa4c509fc349355c954639f42fe520a19bd35293683fafc3f8eaa39a99419d7231caa953d8bf28c939fd364fc8e9291b5493ca9c476261429fa59fd177314e52d274d4ca1fd4923e5fa8b29a9d1ca495229c53a84654f87f29c5787fad996ca25eaf09f99d262a0a73c97e4aa849fabe3b1b)
(k 8 5 13 0x7f5ba6457bec44c959da4c7da6c23f4f278999458e9f4958a852eca98c6c4be9b1544cca8b1164c811771a793cfa22c738e73ea8c2bd172f073d3ee252e93338a8650cabf12a07775a8d3b3e88716c75cbd174f2bea48ea524b75fcce3e2845ca9c5193645a7f3325e1a54e26c95526671505b284ca3ad4e1fc9717e51995490caa90ca22d0eb999c7d3f3510623ea34644aafcba1498fa6e9f09f8cd2c1ee3e4da554e1471f2321498fafe6a5d13526b598f959475958ca7e665645c90e20d4625426d3f335fcd429cca96c6c1f4a9a6c6450899d2c772851629c5c952870d61b6a250a2eda2a451cd4fa1d499116b95a52b1da7c0c7d84fbecd640c8ea92818690994ac74eb4f119a4a6efb3d889a32a749853e924d4958a849943378ec9c25a6b0d2a7a7cbc4dd3e9787f4fe5a25ea7a4c4d16c7))
(br 140
(k 8 5 13 0x27c738a14fd34508fac70832264cd068b328576665d2964ad7f4f3ebe44bd3611f2eccc2eb2f4d87d5fd3df20fea396c564b7331332a4bb1f2665fb9e2e2fc329745f8bf7c8bf1175917ea92ec7c26cb906b8fa8c54854a0d72bfb2cce061f27d87b8ba0c45d5212f8b9c5f265039f0b338eae53e9d022cf2a10bf8e9c53e1844a57e6d2e42cb038e89f7d9c6da4a44be2ac71168a8b908b99c56f6f922a4548a08fd7667157c974fa93116265023ac8338836a644f8a7c76968b5c9490eaa915e1c48351d3cfacf1293e8a13d850ca44dd06509953e0caeb07f22e66266e775c5c4d91604f1f9953f030938b88b14213ca132a7e074b438f91269f8985095e284af7ca2cc712713d1610e8b0cb2b7c98e47083388635088b32a7e5ea7)
(br 152
(k 8 5 11 0x19516c709f8f89907da7d7f29b6a4c11f30a2e9e25315639490f295927294fa9c5f87711d4f9c62a05b8fcd48f9262668f9a516a91065194f4c8b6c7667034e8499c44746a5323e63882c7e066553832a2c9d832c5516a911f5f82dc75060a93294f4f45c0d9eb91032071b67826d3234d3349cac1dd2647533038f8cf043a660a2b29f81c7ef24749988b8db3c386061ce8b549354ac5097f374cc7cea3ec27e06cf12b2be9ea713e979165788b8189f53c6c26e0654a9e10f0324c97d3d321370310f2b53c7e521364a4b94991d14217e4949ca4c32b0f21ce875482e9ce876785d31c43cad268b18e11a24d3ea19492b8ebec4f926524a13ca9e2a95)
(br 92
(k 8 5 11 0xe70a32fcfa4aedb1d04fc7656a7061758998979ad85462673525f51958a313595c0c9f2557e4151729e26e99a8c95afedb1d4e9031d69f0d24d4ca13b0595a2d4f1f1332fc476068323a819055266a8b8fb3c6392a3e4951f2a7508cf29c518a3549f451d4667a5499a2e5167e254b5a8e6a34ca292b0595a2e3e2b33f24e1525f9f443a0a8b9fc7c49a8a13f1d14ef9a8caeda44c51a26772fc2fc51a553f2b13e5f9f6cf1133ea9e9315)
(k 8 5 12 0x29e06f914f3508ba6d4e22f1f7c88b29ccf88de49599e0debf2a453be45392b3cc4453953358f9d45f836d74f93ae2e538c70f73f14f1b0d3248d34181fd3e9b53c5df60184929faec5c4be9ecf13646e5ea78fca48b8af15e77a789f0c245926f94d8f9137335f893d3cbfaf89b19f4f127111069398e7b0fe1fcf29f7d9278988b39c1ed7f1117e27e97290818b8bfa7be4899363ec5fccc7ca96d322c922fc9f2a58e931ce89a9e571516d4f9f61ec95be57e27e263ec2fc954f9f717226256d309588ccd7f1f2da7d8fb2671f5f9273e627154988ac4d4f25221d299794d89cad4ea1)))))
(br 142
(br 128
(br 99
(k 6 5 9 0x254233031535b999ac2543793e6b99bac3e87fa9e7d359f6a314e4a85b9a826dc43ecd6a22544acc62e26f537d9ec3fd26579370d735a787d9dc3589520b2996d3cfe13335cd6328b)
(br 139
(k 7 5 11 0x1fc2555efb17e17eaf7da4c369294f92a7b0e24a84d53e7b26c4e927539368b368fb26a8310653853ba62a8b1d273a4e9d3f88ca6e24c7f9a9191733530d2d2751dcc5f8935189509b459b41592d8834eded167f9f88192a40ca94ea6e673108b1b45b97e953f87b29e060a9989fd5f1b)
(br 129
(k 8 5 14 0x51d5c106eb22cdaa71d651afc7b83586b75d5d3e1171f14b5666a14e42906439b48fae4519729daaa7e3213b5724c2a5ee995f84384ca1e6a2652a1e445a54de4c53f5910e57cde0d2429853ef7132bf4dccc4651b538538a7339ae662d8378cea716cf6264564fa133351333b7b93c7b9423dcde5fccc7b8f7358953dcc21bc8c93cfa5b4d8254d69f12a548549d43b9ae6a7d07743a6546172872765b050d2d3e2969f53ccc5799e5c89e3da8d174f)
(k 8 5 12 0x10657d2abf0f754536236bf1ee9b4c86b0d6b496c578a29f463749fd174f0bf4e8bf4a8a2ba5292467bd44fa3a44edd24fd3ca191f74a6d1733146578bf4a84d8546965b2cea5a3f3b519f416cd60fb1f49caf52cfe0e798d2d468ba787f2fca31c44bae422d7222c2596cf73ea766616d2705b20e3eb90873fa843ae461d650ba64e5c8b94ea9c4b93a548a7564538e42ea863247ca311a2353a975cccd3f35))))
(br 140
(br 153
(k 8 5 11 0x8f9c4d323eb10b9b2a741fd0e47d621c4e740859d0f554fa9c9a9065396d1d5720eab91515c9513ad4ef93e83f9429b31d2b9bc446793e29df22e52d0b9b2be53afb26a22d4e18c831164da9cfa24c22cdaa714e678cf5b984b6833cda9f2d6f7aad441f4d629d6e755c853a6c5481457ea94194629e5b28d16b94e837d5c9b0813ea8c25cc22fd06274bf93a7d0de4f98536f70fa1f506cf2d655e9609f7c9857227cbf4c452d5d2746daa984729304fd3e960da87758f74da9ce303)
(k 8 5 12 0x3fc5c45c49df73b3f9dc3ec0c26c45d466395f4f3eac47ca0618f430a317ef9a5cde2e45c93a561149792da5d562e7126e4bd4b4de2e52df6a14fa4c44d420a14fbee2e0fb369e47d63869a7caf24ea17c84ae962574b50a7e06a71f63fcfb548ff9a89f14652ecb2306d07d36d2d0616ca728d174f81b3c5c97e9585193626e9b8bb4dfe26f277c86d5ac7c8a726eae22ca726e634f136574bb4310253a72b11265a53675afc4ead655e7213a712e69ea381c7c9a98e136f9888c713b3581889a1c44c20e9693438939bca4419f281a748190334e56b909bbe536a14c8932e436a8488cd44ad3789be440a6a27c7b1425c89d9acac9592713569cae9e9b36c0c1513ea4cd62e53795b1d4ef7))
(br 116
(k 6 5 9 0x44c8b2c25388fa2cb0961999d5ff352c22c5294a9fe454d31734f25221c9bb3e9e953fd161365c8b14abfe672b04a96145936939984d88145d0e3f17)
(br 92
(br 69
(k 7 5 10 0x14f445032c29d82d9469f0772d9473181a74a79618993b13ea78a3aac46561f7652660c74fcad273b98c54a7852e9f03999f61114fd3d1512a0f29f81cce56cf16e21d4e1ac834e835bfd05b0825cb651ccd3f45c899f33b3b89527c99a9e5193ea920a4e8a7a7b4e571f)
(k 8 5 15 0xf727645c28e9f3b3b84fa073322e7b2676b13299ced7f1f19e33d335fbec7b8a3369154a8cf9a84bc7c4b84ec0e6a932664d63ea313a1b64f690a3368f77c86d4fd44e245cfb2a23ed26a354844526a7c545492b1f11f51a6612e36be449b1d4ef769cac27c5ba76a3a787b13aa32648893f27d0335ccd7e27699afdf618e8fa9c998f74b9032148753b4c1524f9ef598aaa22d87fd4515638c713a5d13ebf13a2a6a247dfef722a9599a4c544fa4ccd33095147cfb0ee4bccd2616cd34ea8e576d1ee11749c54cf7d83ed275733c4c8a94993b455a6f70974f9cf33958d31ee4564e99be517133152f7498971f51722ea95190569cae3f6114618f17498c7538a3152d30b74c94f038f853c0c5447116e06836786b10f2b29dee256fb17e31ca1439464fd174ad26ff11a548b75182a4bf4e94ca741c0e6731))
(br 152
(k 8 5 12 0x7518e4fca44a4f2a714e31d32f707bdb652899158b9290c214e9f94841b3cb6870754a526bf157264369853629da6f781889a3489a2c5fa0621d157b90336b4d8f5d0a7bde0631c31d0f034ccd45487b9ed321e481a65331173c9394144dc0d331f3090311f1c60759206a904da1e0699b28a98a853c0c4cdee9b87fa644da2e7f6d1f626e997b92b47d035388fc0d330ba9f1172667e1333f40e769b09936917519177dafd26d322e40d9e4169e0939fbfc99ae703b2d0e5295)
(k 8 5 12 0x93266cf14e1a52640e4e69bdcb4d446992a34d057cc547b8afa19033e55b4dd36454f740da7291fe7b88b2562a20a4aa4ca710329d3e40d2af7949248a9293dcfe4151640c2dbdda6c70bf75899a6dee16cbf07b5386f4dbde06266f708accd369307b136617b8564c22fe2e7149c0cee1e48bca4538699e6ba4ccba3b4f89f1a63ba0c34c762d9152667e34d339d8d375a4c539d629c5f3f8819438bca4927b4a88accc7fcbc1fe7f0545c7c8b89dca46d22a5fd0cfe29d6f13))))))
(br 130
(k 8 5 12 0x4dd1f07b80cb45ca748087cae53a2567f0eb94b3c44e521294acae2a45529093127159aa7c4d527038fba431ccf8a9150b74fc7d3ab9ae8f9094ba51a7ca54069cd5471f5ca747488fa357211ab90af4dd1a73a56564c42e6628d81b3c274b907f46ba62a4b58f01a7a2c6498e8087b3e48f91b9c91f94cdd4d0c98190353543312528f91f1358fa6e06e9096bae460f72363c04da3acb94ac8f9d7033e53aa7)
(br 99
(k 8 5 12 0x25e2a6670111722d26a107b24c7ca9ce2152fb29e021fc4388b99cba3e45f9fc9a9307f438a71fe268b508710bf7d88b83d2422cba0df076991738b2449a5ea94acb412928ef989a2cfe29244d338c935260f70f9459ac9a935c88b20e932a422cfe55d26c908b9bc8b49ae4518714987b2768ba4cde2e4c929e649fd17494aa34498fb3d8b15488d07f46a2c3dc89a2e5222e92695092703598e5f350a191a6a2c422cfe77a6d243493596aa60252413e935d20213e574d1f6809ec25d268d2760d701146a926aaad74d32f5c8a714e91bec15ef715f23ae8a720693770af958fe1c294c4d3349a34a490228d52b12023dd5e53cbe324bca71165cbec53822e267f228b62bca72794b24f130a37dc8c3fa9f3bb6c65f27d)
(br 69
(br 124
(k 7 5 12 0x1377b05b3fd3ca7a34a785b4d9242665ae6b5909b7b0af51864a8c6b3f9765610e7f4d821cd67fa7cb444c9d4189792f99b9d4e10624d465f14e29e5e1073351c7c51abc99893438e78992d1dcafa59fcfb1913e5388fa1c94c4c10e899f54f473fa849791f51843ccd4e27d1a0ca8709f49a3e23f6d34a8d3ab9)
(br 139
(k 7 5 11 0x10e10e7f10ea799a849987393f3313a3ea967f43933978a4993350fa29e8326e9aa951c0446846a1e6625e930d38fa7546b907d518e71068d3f9330d351ae53a49ca313b3113b1b80ba470a5e1fca4c45ce1471f0c98083ccc5d252ce9ae9fd1a14e4912b8fa8c49e924ad92262e7ac87da0f49a59fe5a95)
(k 8 5 11 0x1068d1069f2264abec09a6b226b9126248fe954692944c93b9d2f3ed145c867b9d2a13f01978b9535d3330e927428d0628c4ea6e67010776793ab9329010774990714b57d3c74d74fe8d4a8cf28c3a55e7f1d220e322bc692c213b718fcce032f095274579fe0e13b4f1466980b9cfa1466910ea114b274e94191953828e3e9d5c8296a3083a596cd74f15226cd24bcce02654fcd474a2613a4459e9728d7229ce92262228799a84328a34eae53e47c539ec6791f9981fd534988b9c28cfe19ea915e889fdcf2d0678f8e9579333eca3678c9222748c93a526a314f549d2af3fa352b2b)))
(br 124
(br 140
(k 7 5 12 0x13e9313e8313a2748397a6c2753626c97d553e55443a86925c98419546134fe03ba0cca269fe9e53c49942bfa38a346851a4c5f88313ea332cb53afb1629793e1fd3aa71ee20cfb5785f926f7248f714f4f1a67bafc7ba561ee8324cb6afa289b136771263eda6633f8418c6a707f47c41cbeaa9b9987720c318ee7f2571f2be2055e0ee7fa3bed467d)
(k 8 5 12 0x2bc26c92931023b9fc3fa2647d3624ca30af4996c5f9230ec4d97e492d86996c95afc9b389fdf62bc34d3634e8e7fa79f45389b29d173fa6645d4629c57a4c99a8c3dd3c8bafc999333583bccd2e51a6e3e28c2bcb69992d4f2da0ee45cb7594d869db5175f89b17f47a79fdf72d07fa183fa6c25e6629e3b9f4ff2b9684aa5626cfb4bccc18d7e45c97136771f65f9278998cfa44d1a7fa4a844b8879983ba4d4634eb21472714e499472b0937b9471fb6825d3e93468a314629f6d95cd53ab9))
(br 139
(k 8 5 12 0x8d4c44aae407949a551a404faaf0e9126b91d28106f4d9621264dac5fe951fe4aa7da7331422754904e8fab11cebf41936a98085ba349326c4c53a46a7c3e8779993334e561dd3707748e909388b9c9487db4c7dc6c7fcce9226c4fbecc998cb420d6e80896bec64c1c64c069646c95c1dd28d4a9fc274e25c8b917280cd4ca2e446bec405620e7a6c04fe7d548274fae940896907b09111ee3e9311b13e73d265a28e938fb41e97493a4328bec9469fd2aa3)
(k 8 5 12 0xf3491297bba43dae4519365cdb41e4b98889728c5ca9335293292931199894cc4324fe5d4b9326db497da3473a221d4a764cb425c7f3292a2e4969425cc1c28ccb1912a51937013085ca754e146b9143291731117ea4a4e3284bafd421e52a27572fb0b94ea9e569f03f880afd3a831014ea6cca4045b9268d4a88d12646a5469ae45cc4656043c463e830405628d2dabc1fc41dd2526033b2232b58a6c3f9011371f978cf7391f2fc5cc4656a31a6222870b988a0d7e1fc67d9c358fe7725a8f8b988cad4613a4067f2f0b67487f8091195ac537333e88d93109558bfcb69709549abc49d1346d1425d015891b13ed35fccc296c9808a496c26cb67d1268d4a9fc27c2db47a4ca632276a34c43f9924ecb6b14a849947115ccadf6a9)))))))))
(br 105
(br 134
(br 123
(k 8 5 12 0x34a7ca7254518fb3d8fb2723e8fba6944185ea870fa43c448f88f21c11e6d2fa4e5705978711117a830bd441c46666f16209398bd5062c2930617aa7d1e1ea8f88bec4ad262a52e889f676c9082945bc89fc164b2b2321532e60aa795a144dc465e0d22da7c09b63a150e670f6bf115aa87f5f89798f054da4c26d0a49ccca78694d85f9a4854f85b26d0e2ab0514195afc0ff2582a6d266f0854d86113685a789b12e3bd36854394126c368a0cacc6bf499f676f9)
(br 143
(k 8 5 11 0x8bac444d114f826d4b8389b4fc964609fa2a6c3dc8c2553e1f53b139d89d053a2c9b34bbc29c515624d53a9b779bc52d254aa22938bb244e8b125e461729520c276968b5b92b2e74b06ba5c8d2624d57246b18193b2dd170a74f88b1ed2313a3ececa7610a958afe26e124648ca34f89b28e2e26c9f2545b3789b2552d12a25537176485fa7c51c5c92a826f2dc12545e6a6541b245bae53a4b43c8db2545c12d58c948b64826cb6b174a7c7a8f25cadd4e2e4588c29522c0e29bab89fa6b2591c0d2705)
(br 138
(k 6 5 11 0x28d367f12a255372d1363ec5188d4acb60e9348c7a83fae42fd7264cb626e12260c726cfa26e5aef91833a4c49d742c50aef8b8a313eb12fc4f97e9717f139d8937e8a0a745188ca9f3353bbe5ef9)
(k 8 5 12 0x23627c45a72f522643c465e3d64625477a22445163bcf2618bb244643292a9f9792b89b8449843a148c83ca15c2fb9792b44626f91139d8ef91849a2c328fa4dcee2e2dc9f1164fcbc5ca9e1267f5189aaa443bd65f0713e2e50b137092d17495a77130348e29f9688bc1d26a3149978a9152b942845ae526877ca749789f44e763be4654c75c8c53ef220df72f25b5f10a2563192b0749a1c4bdf642816d36fb49cedf213f2f13f1310743a149f94683a4dc20fb26cc99d864a9a8331a7c1f6834fadc29cbf89841a060e2fc5fcbc1b54eeb2da1c3ed2612b51c4c4dc1d0e0de9b649f62216e1c25b4f8b73788dc457e4ac0fe5b95a1c8c8f943cb54e650b60b7110b695c654e4ac2da1d4641c839b475b1d267d19241d26950a752622292818389f77a6e2eb1))))
(br 122
(br 138
(k 7 5 10 0x3ed1d1f69d0938e87dc752a12b1d0a78ebdd3e1ee8727dc2192fd49c3f94e97c45cf2b1fa29c4abee3a2ba549f5077089509352e5f190fa49aa464a227dcfc998953fd25fec7021d361a4faa3a493a0a49d43ca1d4efd01ed16409e50e4a9fc56e4621d4d998750873e9e6964ea8dceef)
(br 123
(k 8 5 10 0x839f6571252a6233b0a354a32889113dcbc8385396c6d81828e4b0744553232224455249497bee3225f194ea7c41e4612353a626d8289d87b14f23a69b429dde7d888c710412b2f63c14a7a6229d31a881f676c79c853a7eaf038eb242224463a7d4d94b07da89254ea6c2764a8c8479533b12a9b37a7e6a0c29b09b09d92a7cc2b496c4dc9da6d3227c9b1364c9864a6d8192527210e9b99c743d87149835d4d2a6f1258c8499466b1467b1262550e9b8e9f58eff)
(k 8 5 13 0x1c212f534971b73bf431e5f110a326a811469f8da0e236fb41dc25252313e1533597c6c4fd531d7fa745184cbbd0683907708a30ef97a6c4d93e1ac35d4e06bf7f881ba424ae741a660a1ff3720b2522c50892c160625e73a866a9f0c9228da3fc26dff1d9991613992a829abfc4947b36b84fac71324ec3cc94994daa4959ce3f5c22644fc8ce181939152c71414c93930c0dfe1936925a3a63a8b05d96a64748e72bb034c93439d034c9860a954983a66a8c8ef4cb9ce109f9187ea55c3030a3bf5df110664586122ea64989ad5d25918995b822cda9f7792b16e27e367f11d4b6563bc4ccaf026d73c154f1f)))
(br 138
(br 124
(br 146
(k 8 5 13 0x14b8b889a3421c9f4691353bf692a1256152bf17e48d2b43db4fb11095256bfa3947147278b84da2e7f18f2f25426cd2a37794125f192fc386861467f9189d99a6dff2d13e4797e514ea9481469f46d162e13723137117b92f3ec7dafc4692d3e9521fa554f8fd1ad2a9b7fa4c9584e9ec24d1f2b38917235422746f0fd43a8442945958e114e57d0e4e8b48589853a59f51622efd29648d4f4f2c21269f4687d45d3393cad2ae713a2c495968937e8f71625b62719638b3871b6a7489bf47d0fe58cad4618f3f1ef4514628c7f7dcb451a757e26c31e7e31c93a29f42c4a38c8935f87f4d8959fdce18ebf27df72d2669d136978c789bf52e2c44fb9c63bdc4989d5184ecbcb13e89d27df631c9d1f5ee9b0714987f28df628d3a444498fe24d626306153ee2c73eafebb3b)
(k 8 5 11 0xfb1f72d226fd2260b61fd173323ac72264758f2f3088bcae224acbf22e918a7b691a1fe872fe5b4309b3e8ef9592b89bf692a112daa81fd16a1b094920a7b22e4b65e8ba792f17f3b2465fd262623a47706ff17ea7cec17f618ec5c22f2d5fc45f6116a329c4454e29e2e6f25e9994f14f23778a77b845a9e2e871ee9395ae4919235081f516934e8b70fb3b0b918efb9dbfe5a20c41b9c39e669d050d468b7fcb65e1f489a9c3ea4c7fb9dfb19))
(br 139
(k 8 5 13 0x18e23e96a7d920bf7f864d1dfa9f0a364b1e922755208b3cd04b11dee70a31469b58aa4fb251254d44a50e5fd25fe27dcea1093126ff6387fa4d5221c4289a9f526e11269a91f3bd0729249d8696ff14e9ac1516b903fa66ef20c29a9c20cca9f14e29e928173806298a7e7652d4ee782852d061fdce8111a20dce8b83ba48d88d649073a44db2416f074696e3e11b295082dba48dcac1edd3050e97ea0ea373826d1b25292fb39d621d2e712b1d28b73bf4fb538e91d3050f650c92a3536ff28650d3626d1d64bec0de8d4d8a31ce5d1cee19592f39c378e13f8ec1bd1a9b10e8ba588d2c4c97dc1d2695)
(br 115
(k 7 5 11 0x2848d853c7e0ae94641168332931117074a843a8cfa2547d9faa426682a2dd24c5331134cd16e92a452c8dbf5d253b084aa8d2708b7fccc3dc8e9e1164d4faa312f8dbf632ef03ebf5161f5115485d2c48b4a849bf53e3f450c454f2b)
(k 8 5 13 0x41c5bc143ddd241c4fa471f1f683a4d2ac90955c9fa2333508f9372546849ae49da6b1f3eb1c92897a9e3f2b7b8b7045ae5529383b84255261372544c3eac6664cc3292a8b17228e327d1335092a9f9a84b52ac911a47cfaa915224d2b310fe8f87d49c64438e1184fe60c45c1c3ec6526b912a255922767d548a91269598883a554220458bee322541ed2a8b2ba2560e935ccfc2a52a2da8b2771f2824ed0f315c8aeae633351424a8919ec9a06945ae44aa824ee4a937e8b11430726d1a20ea6a34838d341119a690726e82931262a50eb13ed258e544255735513329a8d5c963610a6b1cfa28c4a8829a5727f9688b096ca5174b50d3c2c49f0faa6b1d0a3ed3550c64285117e895969413e8439f5621532510b194ea6ddeff))))
(br 130
(br 92
(k 6 5 8 0x5398417e3a19432a8d0392a743a9251d47792581a7517351ce5f8e717f1d3a8e725e8e9ce5b30a5411b25030cec30cae3a637c83787543c752af7)
(br 116
(k 7 5 11 0x14313f034948bafc8b881c5d2541d06195074a9bc73903a7a9c3bcde4ad074988d09f36a74929bc91a9c29d3efd81ca45b9de4745fa753e08326e4a6d4744191d17e4dc94da1064d40a762e0fe834d42750616c654d9b42fd3a8119226cb61629b49a54de27c27e365312a3683ca546d92a6d4e26c83a4c8189f1e4a64da9d171f)
(k 8 5 13 0x3dc1de6f94849a3b2964a7c3bc4dc0c532de526d123838939d8246934fa6e0652c0c25fdb68f2b1398ea140ae3f9b436a7d365f9614289b274498bf4e85b31c74df3b0b64ac36a6cc206fa58ce9b91c0deef90e74b5f24b59223448d36ff2470727e235ff3b08d1b4de3fcbf0f938a7c235372349891a6d4f03948b13fc19d361c60e3e4de8d2463e4369c6571d1624fc338de9b4686f1364ca4f2b8ecec9fa563e44986730a6d1a1063c9042aaf920a1c13653ca4da718ec0dee049cbc45d262fbca64778fd818a1c0d7e3bca0c0cb738ca4388a707181a6e3ac98f845ef264a643fcf26105b7e93264a9c1863af71364ac92c0e3a2dc27e3b03538f720e9a89f0de8d2fe06ff49ca66295)))
(br 126
(br 143
(k 8 5 12 0xbf2dc519254d89aa8dceef0e1389d25fa7c8c8e774874a2d6e11d8c9d2e71ce7d116b95197e17e64c94e94dc5c137174f84584bce29f4dc5dd21034aa7dc240d6e04c9addf2f119778a5a2e2ee926a4ac8b8ba55cea70a1afdfe7087d29c51d1c74c0d1617f25099929f44595d17f353e8d6b922e7120e38b243e883c957ee1638e711d8b92b73ba4185372517e4965e73a853e25e612651d030a6d3f29074cd656e720e4ad0398873cc5324d4615cb852a93)
(k 8 5 13 0x1d2c9226e10b711d75a7c2853f1189be427c4a96c4d50e232874093e4a92e36e71de385162972b26a95ae49aa56922868b26dd226c89bac4ad0e4092f45b9c4bccab704dc44ca4bce743a7e33171075c8fa38883cbd1745828df2714f92503fa8df23fd1745ae444dfe24b137c9138bcecd224a7d0d641d173ea2c8ca7d263bce909f8da0f250b29d5f22e4b09f63b1973a744da0626c45d4681be4819037fc94e27491944474c6c888957dcbc7d83a53f1981adc1f2b78c8f950881c952a74c5d4e22e5b4ff8c87f90770b1c3862e7fa7c0da9ba589bd8c9bbfd7e17f0770837d2ca3256bf4fbe64a7109f9292597841a7c8bafe064960e5b45fc95fea10bf7c849536ff8e881c94ff2a62a8c21564ae18ba552729))
(br 123
(k 8 5 13 0xa714f13053c0e56b913e5f89f428a327cbf9d8284f73b13f4386150a6e22126bf14f1266707d43a3cda1847d63a6c9706f2cb3f4dc8e07250711f4f6047c467e97a6d0e20626e7f234bd3228f030994968e97a86531908f1333b2530395b2425c40d1ebf063a4d7f4b3584bc0c1431189afc9489781850a6697193d93110e10f0313394a7ce24ac940a991c960620646c952a6f08f81840c0e3240c31e662bf2381c950e7d24a4a4c75089340c40d0f314aa6536ff)
(br 143
(k 7 5 9 0x932328b12a9b1429f0fa2e46b46491a4a48eba5b49b1c8c92a89919233291658cce45c8932843cae6328ba58a114271255254dc5c3ea321c4b12321b4e29b06d38a86bf498bf26c5ca4a2e47d26eae6d4e8a725653a648bce463895588950d6c712ab14dc959303)
(k 8 5 13 0x324a91617f8bf44e7688be47da0644cfb9d9034962e3ec81c5dff1917e7fa54e91197582747114ee797c662e39c5bcfd2f4e4928a18ca7c444a3277254392ab12ae8c851e32e72333b92a7626256c91621429f89824b2f49851a4d329d8cbe5f63e4739f4549175fae454893638a9888874aac5ff330a709f13ea798849a4a9f95a560640d1320627c5fa4c4da2f03388bf0975f89b45d3f0322663a9d43250a77d8a78190317f17051df6bf28e4a97a7d2645c8bafcab97e3ee5e9f2ae3ecc797a9d43197c8fb40c266fb13f2f4d851d2c8bbee32931361c44fcc48b88bcc546bf49a548c84f8da614d919297177da85ff29))))))))
(br 117
(br 103
(br 134
(br 130
(k 7 5 10 0x45c049a1dc4d91b513888b8afa7d4e7109380a54f33914e49506136274eea09bc4fa9d2622ca71358ba0d5e4d53726a25677a09bc45c4fc9d2691a9c939414e84ec9ea28b7aba4308614a84ea34ee1bca713e9d4192716e93ce51b44423cc24e8b7a3c0d16b9)
(br 116
(br 145
(k 7 5 10 0x504aba9e6f13580835b2a142053a135506ce8199bd427d4114f65ab84f0812da1ca092524a81b2d5ca71f0ce2c47d47cd249c7d1e5eaa310f4950221428a0536102693d415ca213a817a90a9b3e9573784e86d2989f42a6d1921e4fbd54e8304dc948bcccee29d3e13a774963a22e54e66b8873514066a11f2b22e9b27c9aa56478715450f4e9de8293)
(k 8 5 12 0xb29343786f3b94f331624adea16c5b8c66f99a6c9388d254ce1624dd3457d061e08d589fc951ea8f9ba8c5466626cb62b77387853a2e6e0b69f0ef659a87f29c1bca6a90e29f0e28790f3c9de829324a4fe6a163359384fd372516b12439a895158cd6c629c4aa4c256a21b562491368b9984693e7e9df410a6771de9a84ea2ca619cef610b1938fda089f2c66af5165a68efaac6676831657a90145847a2ca089f8bced0647c831174115e8f941a3c948c96247c834ec5d4655d3b51493c04928772a68251d2593a75262543ca6c8c88ba3c37917419dd3a932322dc934ea2e671d))
(br 95
(k 6 5 8 0x1524d0a926c947aa5427d2a594bc9864aa3276163193f67e26e3e2c49f266f593a0c255ea4947aa566625488c947913a7d5184a9273fcec3b9323e8994accd071d)
(k 8 5 12 0x14908f15e63918ef256a9a088f0ec8798e2e7d23e4e62e4643e9e4254c7338891f1452694f190f50fe5d198f51527d2d9453cd26469b1ea0a391a4ef534849e229b9c83e96c378b64cebaf510216cf3118ca0c49906524538b93089924e0357918a91e48308347a7e22116a909b4ca0c55d520daf59c9e63a1eb1723a149549f454994539e623330f223e66968a90fa5396c969e6232313614c8ba6cd226c9bc9c799c89691199bec99a2e4d646a7246136a7999f632835892712b2b0589964e83071a090f1368392c749c92b8c94d504f25052528b4d3288ece457a061e12c504a632a333b41c5c4069a2be6a4ed2b25b118b92d09ba68af9a9941352a834c84d92a47506992064d51aa99284c93e9d13f2da0c8d4767))))
(br 130
(k 8 5 12 0x2045cbbc1eae91df019192340c7a86750e46ef418f50b90e28f95a7c19cf29549a9c8d897d0dde2e45063af58191b0f588d3c51a3a284b988d742757274d0450dea2871b5cd1c77a3a2bdd32995a2c509514744a895a8abdd228c749114a92f3a66a9314747959030e94b52aa325a4b4f226a6564a0c9792f4989aa5546a3cac8eaa225f3525b516488b54422e9b3574cddeb171464d6722e561a391d0b6cd5264d55e8d9482fd471b136a79ea2e54f2313f948e748e6a08f73a4c4457ea393cad3e20c3d51674a8c0c2954994b518b91d45ca766a9f0f54994628d0611151a7e6a4b5fb4709b5089f255920834faba1069f4ebd5d3518b88304fa0d93172222565b237788b2a6c909d5c93593a7c474c33908d508e21c49564d44286bf8e847cfd3e91ca60725)
(br 142
(br 74
(k 7 5 9 0x13310f49a472514e17f250a38f89b91c0553350fd928a37a847a4d4e23e7711f3bca493c3dd3171922dc9e1b50128d7e1471f0a35b992264c935c9428eae5749f437ac0c648c99288f22c9b9982c68f117d8a1ccc28e86f50c94fc96072b)
(k 8 5 13 0x1193f51b2327aa8c5ba364dc47a0c4de535d2a65966f1b7eba49194e4bdf629c8304dbd4da28e3e57441a8e4a710418f2589b632fb8b864ccc1864a47dd2fd0521c59274c066a9f13a5185fbec8fc8ce222e47e1f3723e8b917879177d9c6321d48f93631cfc4e89b92c5c919659289b8bc3dd22fc49a6c9f0994dc8c26d2628d438f8a59ae47353ee02a913eae8a19c63e2466d29c5f8bfaea84ab92b29d0e4e429d744ecd506519c6322dc23d0e519c423e727e93e45a9c9d8757e83ec645f93e719a8a39f63eeae538999579fc6543aed64538fa4ed5138d2cda837aa021523b9ac4f89f4a41cce4da83071ae93e4a43e85338ce4dabf28e4b03))
(br 126
(br 139
(k 8 5 12 0x26c83ae9293ec6413663459261d44fbbd06f50195366324c2ca6599a0e3209b36a0c26e32817a8f513614f194fa0c7aa3293a59e440ce732894d3d064d894857d1e834f3e84193ca6a527d29a949372c2e74793627c814199632264a09e423a6c0e2e710231cdcca8f04f15d0213d3e5044594940d6c265034b2589f0735d232464e2819da0deaa31251e5ea40c9b0f2a31de9aa4a75107293289b13e9353a5464902379362927729c5d07acd6928fa6e661519abd4102f5478949a4fb4b12911b45d049da34fe3d52a08132bd51f37519472924bc9fa88a3dcc3bd2e531f26653c64b289b51cc59de97251164acdd264a47784740857975172f1eb41063349290d2aecfd16274750863a9943a91d036508f9f9253d440c66762c60d67e5b1ea8f53a7d06e9)
(k 7 5 10 0x24a24e7ea913b50d0651bbc14f598084fafe4b0313e2867780851c065e18c2669b37bbdd31b0af319260fb9792f45ccc4fa0dde0ca3e9744ee0214f4b276a332a7e0719126152a329c5ca4b1b9a8a381b9c54897ca5f60bfa4c7d722e4539721f4df0325e1f546ef8c89a943106a393bbdeb11))
(k 8 5 11 0x11f43c29c4d65a06d9fd3632ef80a1e2543266a27e32710da31a4e7789f165a6ac6328325a418b12831f3e8951659ac64c914f77a0e4aa381c8c1627f19258a6eba3ec4da3228e9a0c2c99a9b53e16536c8c1fc979b64683053ac6474d09f26c5d506a3a6c9ddf1126a7d89b2552f1624d52b338891940c24e5e26a9599c44da06d41a06a313e102794d8a4a049183cd25032751c4426c9bd2d2f3688109b239034f9b6a319a689aabb2f1231070351c953a146b7233250b1256b28cbee5b17)))))
(br 130
(k 8 5 11 0x10d3bd0374a0c4f9f22bc83937579bdd213a9f7a8585f21ea57a0c93749bd2b17032a57577c9ea40c3fbd44f96c7aa0c9374a9c2dd1d538b716f231237ca7c5b86f4fc0c26c9d91888c8c4ea229b5ba9c37a6a2069b4a89acac153b6cfe469b7ca4e4a40c931023bc48e4b034e84fc95266f1de27e0649a2c91891c0d36a774ca44a4c94e85b9ec831724e993259192525e92a4d0712f93c4c9a84dcb52a4b64a1949358c8d8e08d92adc4a87f12a5bd3e6a2744acb54e3a496a544eb264b237784dd5c4dce48d91b21f3b3b8a78987926c11ab93b94c96a9c9991ade1b01)
(br 115
(k 8 5 12 0x9fa6c4420dea8996e53c83a7c4663b035f888a7d6244d03257250e250d3908750a7e271923a5884aa2cfef513e1941069f8bbd54b43847a4d2afd53ccc0e2a32fe4a24e9524a464a38ba7d260e31944d4e24b35232a78791b14e12a6d3f8274e33583a7c6489325aa33f893162a72a224e7e7f88c5c1f50f8c90f8eaa5ea152265f2bf24a7c91d4dc5ccd420cf6818ba8c494ee8b8b922e83a548b9174aa8d3e9304cd07173281e53f337a92a13e93a5a9dfb1f09317e49cce4a05fcce76c9938a716d83cce3e2751f0c992c76463f45f92399c745189d459fa27c9325e8b99cd55209f64cd4acc645353e13f3f9293f146a9147358c89909f928aba7e66835fc760701)
(br 124
(br 134
(k 8 5 12 0x18c538af51c5c28e2e872569316e14e49226499fcf6952723ec4fcec538b712a9f8994641c5c4b52b8ba1e22650b626d2624c43d2447aaf2b8984199449887a4c4d3a0b66513e0b71943a9c2542dd232dc5c5388f8ba1e229b0fe18d1e26d2a9358ccc544ca26c4f8919259da2e653ba8c1950e1dc87518a09953f130874fafd3a4cc8995d2164627c9b99a1c2bb194191926e6628c8310620d468d10651a6e7317588c722e9503c9fcee958a91372591838a143f9474743899c641e58e519de7626cb5b0b390a3254f695bf62f4b0a78b891b1c99283173e8a310699147173bc4d271f)
(k 8 5 12 0x95a9c8b87f2a53a29eca4bc44e5e53a853e24ca129c2847d438a14ca5f5d0831267151c5e3e4ac89a6ea111311f55eab2f4f85d44d3a7116e10eb19191310ea14fa9e671922e51c93d2c49cc3613b9174bd3644c09b369c53f1994843a6c5b9298cc4d4e29c4dc7c4a6260eb1f5188fa7d7e714ec944be2644d725245d032a2d3f131364c8fa878c9172228ba544996e106a111e286323290d3f13538a5a7c5396329d2a29c1367128ca3a553e9392c5c264ba1471717e51a7ce23e94e2ca1bc37a853f4b12524aa14fcbd27199492f22e2fd3e711464d84ed4717389173ec644197e08351c5d3eb9226206950cb138ba9cb6853c5c7725e9b9289b12f638ee472d69d8831765f193e8a7147928299c50e496262335797b1d4212f8c8833ba6428e4b175c892cbc524ab17117a49743a851d1e2e9f4aa4e3efd))
(k 8 5 12 0x2662a52b0d3d4869ea2565253c4762719087869030513ca7d2a9b99a9c147a4946930e232c7c1519adec1b66a28f2594a7d26e98b826f3597bf44be5a14735185fa9f0a95764a87c8c4d9fb1104dcce9215eef136a9026e674954d34fa146526071796ac453cfa2a64a26b1f96c05ea136137030ee4dbf53e710ee45d2f4d9353e84c9ec8ba5e9b4ac7c9197e9d0e25186d1fac716191aa69654463a5711979171324d4a83ecd42467db0aa43ed173f87b126c7144fa9558bd444d3e24a9f21eb113e9d8bba44d89b49923998bf27c545ea4da4e4a28c49899a4e5f1f26613725a8c8c47e5e4ec4d986ae22c5fcee4a9f9a91311e44d2a9f24a12a9f99a4c9a935255264dc8d8e2fc9289b24a95b2a4c4c88fa6e4b232ae928fb11b251ea4da4ce24952a9f81c063ac9)))))
(br 125
(br 103
(br 69
(k 8 5 13 0xb70818ba0c83a4c16c8dc048d9f65214e652370125a49ae62efd1378b896c5e0ef51261751b958a94c51b2de071d0974290f7a84ca3280c3d062a42a50b0d4988310657a7c4fc04809f480ae421f195391b95c74106e10da52c4dcfdfb658bbd413626cfa1f4c7332327ea4cc220c93476030d3c91d2849994b8bbd42a6322a602575ea1df331198788ca748cc46668386994878f5a1854cdd272b2ecbc4ce5e928e1444fa45e5a4dd330831533396d0424e56285de3bdfe0efa1a0e2e8d8a8af2064a4e13c9dc999014a6066f0e14a60641d274b29f37115115a0d1e2ef57e9074ac87c5c7790313796ccecb11083998e13690f1726db290f3bc4cb844e6669b3089380cbe1a40c772372b21a4d92f46e573722a24e022070136b24a5933959434d841a656e1e453ceb037ebd63a95)
(br 65
(k 8 5 13 0x8ecc43c89533a04589193f69211ab1408650fa794aabc3392948c25647334b9292c458d24a7a54fe46434a22977ebbc2c6322dc28e1f5025b58c664628295119494b6b18b8b1033a4eaea196e0fb19588b111eabccdee6d06d7aa563a22e83a7c1b52667252929170df1d52dea957ec0c64833b269e09b454fec98383f9f479111a49dec90955bce4998206798896e5a29caf3ec644663a2ba9588911c28fa27719879233855f8358880c8c3bc952693a38432c6440a9d63330977a88bbd5021c2970794ba64ef0f092385622328121eb1162a7b28fd80abe5e04dbd426cef579984355e5f191de2f3338c8ef2671958c45ef0d)
(br 73
(br 74
(k 7 5 10 0x45424b2b8ec0c3b9370d20e41c5061b2b388e10f2fd7a88aa3b2b0718e91b0d7b83861a22ef57ed0448cfd83a568d2563f5eb1d8199c98a1a43e2a3f47ea9671838e10f2fd7aabc4d93343c4fc4452e5241d3f1508f8883d5ff33a185c8f798c56af1d9583f4cf1d286839437a88d2871d87d2e2e43c19e1e2031d7b90c33a8224b23446f21ea670e30726e83a6cc28acce1a7f)
(k 8 5 10 0x9b8cbdd330af23e331d1498ca6620ef73fc55171ee0ff0f23af708cc75ee8f3886723a710e24951d87cbc95a2228e9d263158ebdd72a9117839298c88b9b5ea14e6d50c1b672678e9392969f149388474e23936bf48e8854fa5d7e2332304e88f25ccc1c66653525959b6322327104ed5e56b954c75ef030a92d8770fa4c9e6664749b1de1e27d5e2664751e4748ccbd2e771fa8ec0d7e13e13f3947a6c0de713b8999c536a907199837a3c4dcbd3b191253b9524951930c45ef0d))
(k 8 5 13 0x494ef2f1631d11916297d24c6a91ea4664646471869150797aa54ef0ee1dc714788f1dc3ba56230d21bdc3d51d3c8792743e9a4888c6fd095589191ef258ecad521633306999bf5de4742c6320779dac6223dc38aa41e492958e8494ca3087d349dca68a7255ea3898e5f3326623b334a8163253bcccb287acccd26397c8e1a9716221552192b111e0664d88bdc476324764a3d5118690d086b2622195eab124a649eb1d4acac54e527fbbc3d4ef5894e6640499933b3c349281de4aef999f499bd40ca4f8ab678384fe2b598d822f15acc6c86950a91252562a43958a177bde467f))))
(br 73
(br 124
(k 8 5 12 0x93a8c31c641dc9398d470d11d1930d5fa069512f8c8959f5550ff9587fcae869387f4dc9427c7d2653b198e9571361fc51a327d5898c4b93a991465393fab849eca9d83b861b3308187fa5ecb439293317e2fca338d0c99a969793328f4b4bd429f8c94304bafc9a2ba4d2669f9791312ebf28c95cbcfb1972ca44fd171722e5472b0fe9b12992843d472b26d2a28d736d54831d8428e1a524eb4704ac357f3b29228d7e0eb610633f9612c36d27546bfa385861b45292a38bc964e2c34724e7fafc958bf28e4e159596926387cec518a3919659293f52c4da8f3350ca42757e4594923a5587893c9418e3a4eae54717a184eccc7fa8e5947fcb6872913e1629f998468fb6d165a3a7546a191328cb907d519dc2c54663abcee3315)
(br 112
(k 7 5 10 0x2e498ca47b853cb65319222147171f49290f0de8d54a5652fd125464fe2549d14992a32b1998958fb25282928519ece58cc8d117bbd4255522075728e3219d1311a1728b8793e8984aaa4abc65633b14628c6f58c8e670d)
(br 127
(k 7 5 11 0x253190b19982c6223d687338ea548aa262bb43101369eb195184a63a9587c5c52e6643e2e23c3fa6c4761e41d0f51c5e2a22227e3b3309d8789d9fc55eaa91ea2272d13658c76665340c6f5a19366920e4cd7eb91072929b4a91d7aaa62a25a4d077a18bf4dd360226cbf4e426e029cd0e52e5)
(k 8 5 13 0x3d44d9eb23292475523e9231378ac743692338a7dea06d99c440f36da48a391c54277318ac752b2b15e7e9291f4878b1a38a97bbd426d53011317b925589319489b2fe02958ec0c5187f7a89512a9f4c481bf65213e5f9b4fd12aa78084c63a26bd45f8a4d2d46246a3549c493af691a3a958ac5c2c4588b19cc9e760fb611c4518fc4ea665e24e29ca9288a94ccbc25f310e361548a689d41d864f3b7b93714526ca22a49b4ccbc7b8a3938833c89b3e9331375798cee022544aa8c3892b1319da3d46a92ca5196520e8a2c67212a8bb4c9e8e153031362fc5328c2554da39259d9fd63330ee54bde222bc99d8457ac48184ae2a0d2b199a3d464555ea92ae58a069b2265188aa5e954d947277655356327918a321e2fd5e53c0428cd22fc9a28ce220d074ac562f0d))))
(br 81
(br 128
(k 7 5 9 0x991279d89512b3b81a7c49cee63a064a53b2929dc9d3f230b14788e91d58c9e761960613a7e95c9d9232562a7f4fc5c31c9b1e69a2754d8a826e9a5b452d374d34b96763bc123b38972dc6e520f43dc6c4587ab722626cba7f2ce5c8971166b1fcd24da6b965aff)
(br 88
(k 7 5 10 0x13f2d18e0757ca74eeff1039da2e2a66627c50553231394ee8f1764892aa451e4a8cc5c2729dd7667111274f87f232464ef17a593b97cb5f30d02361a8fa385b8a89d07795f237cc54275f20ef2be46f98ac942bc57c5c1dddf477cc34f67d07a4e89f193171ca75418c922eff328fa2bc72cbc24f3b419c29f7b849e76833843c98e4fbfe66f5)
(k 8 5 12 0x254ee1a49da1e977a9431028e91b0f1721e5eb4b8b89f137110fa1f5726977bfc4f83193ef523a958b8a4a769f1372386b24266954d84d9949d9365d1f4ee27d6121a9b3489f17e951f55ef905cc34ff25a8ebe56e474708e1869252332d7ccec7a8b53e384207257c8f93ec76522dc40a6c8d25b292e44a4eeef13ec913e1ec9f256205373b3489dc643aa1a1d64a711f4eef98aa742bd2f27e3212f8cb9503119a693a9f7a91d0c74abd50d22a18e889b463c75ea31d1186a7d92f7)))
(br 69
(k 8 5 10 0x7ca37130f56486510af570cbc4d93e1ea3d5372f31bfc44470c34ca1f218ce130a6d2ab712f5242dc64fa44c8cbfd420fd70cac88877ade069b4aca43e8b71ea831f23e6327a976660691fe415ca7c9d90d3fcf932add2989a745b89f2de662dd065389b136ff088dc50799adc318f55ba9d2a15218d6ef90e5a68b9286923e52918e94cb450974429429f8cbfe271513e097a7cf22770d8999481a562e4cc9518f1313344e5a26687cbc46c4e9ae5119898958bc75ff01)
(br 77
(br 123
(k 4 5 6 0x2067b8cc8c25c7f25e6f9192f1853ef5)
(br 128
(k 6 5 8 0x4ee069f22a12a29d3f258184f9fe771707f5887f4be4b231624f98e11791ac5524b52a12987ccc0d28599afc4a65ab1728c945e3aff)
(k 8 5 13 0xff1fe3e4b723b599187cc8c2d902b73fcc2950f9318f9338f91deff4bcbc0cab7218f91f23bd6f0d3d4ba3fd7e9d12a445259f96e2dc386ae6f1f28f918953fe1e1eae13fd2e2224de5a41d2a2775d385ea9f24a4451d52deaff3fac412d91bfe3621f031ff198e92525a81afc81a327d1065fbf53a10333070d4e060b72d979e48cac48ba224749f0f936c5d2381a554f2913e10717286f90ef99bfcfe3e47f9029d5f87fccc4b8c96392d192f5acc8c91891cad178e813f49b6c8dfe5b47712791d0c87a668bc45f27f4a8b704a9dd6f3310d5ba0c16cf5255fe971079980779f69329c18959dccdfe102f520e2e0c986a3265133378ee7d0c9929ea0ee7cc347c9f69295919fd6315)))
(k 8 5 13 0xf5206949eaa711940c534ff33868869fc2670da796d2a435eab10ca1fcee1ea6d5389d10d32ac45394f80bf43bcfd35abc41dee21b2310786893ac62f3b2667bc44ca4452a23a4348bc764eb113b86bddea7f4fb24214fd89877cbc889ea810fe9f12f3eca54e05b107a0a7d5227d2309f2dcbe320654f9dc25a6599a5c255035b9034b4954f96e8f0d08c93f032d893c8c8dc5cfe20e97a7e66f558857c8c57c6455e32466462326d4fb95eee12324766612e3c89f8993313f2f94c654e4b4b08a78cc7409d3290791a7c4b5c2b73f9114b52e1c2b711129f2d32a7c2dcef27088a5b334fa5e8f0d5889f16e4ce22a1a543b93b86ac45084f87d2852e1f55f233a892ac62f6103ca8491abc5bd0e5225a9f9dc662af9))))))
(br 129
(br 77
(br 128
(k 7 5 12 0x18f2522c5a64aa783584692a6b4fd3e96157999bc49a657f3b14627e6626b4b15ba7d361e131a6a5b337a88dd3c4fcee3a1d24ec3495132a331c14e952d91d2558e2b70d87a4c41c3eaa42894e952d98e2754687029c7453a5b0d2d90d63a7e4b2314e27d251261551a41d3f357e91b1fa4a93c5885b4aa9e3b17)
(br 123
(k 8 5 13 0x4344e6f22742d86936904df25236e123a12b3785b25c439266f05b2050e7d0c730a851e1bcc73d9471d92be42564a4151901847936a64493d91958bd5c22670727f1d0c71be9606fb6d2d2623e639ec8f15d3eaca29e673f8ec95f32322211f4a9f4a77484a9bca79882663f31829391239ca9d4109d8f8a6a9e373104953c65ea4cc54853c6e524c825261abccd43311514c43ed35524cc43c7e724cbd44e8889ed4f198e8a712a6114e26d3446562a69f42a416ca343c666aa0a7424d3e1e48213f2913ea738899a692957424c792d8a1369bd1a28d294ec14236bf2184ba3c1c5f2679989923430a843eafc3d49d279bcda1267d15f30a9b236386f0719c94d8c944ababe870fa25e365398cab87d2ae6f47a4cb60a323095a7a5c16c5143891984c67d17e9951c764aff)
(br 88
(k 8 5 13 0x46445eba43ca782ba43e4da48c9d21e1de464f9b5d20deff2730f0da7d4663b251ea48c91d761a3a44aa46b72d8415d30d8790f1eae13e43d63aff3e86d1c2b703396cdaff10d7487d1c282deeaf23538e912a36a3b69149748797aa8e2e1b43c8829b5f2b70773393e9495d13b0f09f2996c54a8d0e255f227c3cadc3b99c1dcce931472d82c8c8e83799c4f94c54846a547daba4cb606774c14da52546ff0a63a49e1dc6d476d2525471792c7c41e5a748ff054bfd3a14f2314636bfeba410972084bd75929514f198e94941c96c8d1d2868cb848e89f5a44eba54992bfdea4649512d9d9398e8ef27e46c928248e924d63206f9192a6b2469783837aa52ba6b861b33)
(br 83
(k 8 5 12 0xfb1d11622cab9fa8170bd4386468b9497e89945e3a9503ca54256ae8791a2e4b4fd12a86c8dc22828dbd4338b663a871d25a5963afd7fd2c4e85b7f89d3f62ee918e1ed927c872a4c3a5cb170e94fa1b5321a5a44ab264a74c8ea227c6d1fa55d3226449be64a95091d5e3a264daf5151496470d308f94ec1423af57f87abfc64c76a61b4709bc9f21ab79189f16e3d647592a68b4390f474ab91d10e8b5bd4c7a94398c5c25e3a7091d0c67d339114756f234a8951fb17067a99253f4aeff74ccc928ca474fa1c4386327d0e18cd650e10236bfc3d93b23246f982887bfc04f37c7d3efd09f7e816cda9f8ecc47e83d9e48bbf49c85b4fc7486414fd7cc952a1e443c7d72bfc3fd3a3f53e91c15d329)
(br 78
(k 8 5 12 0x328bafd8bc645962e0ba8b82ba40a6f90a37cafce21a48174849c3c43c3e4dabf1177ca8ce31d9c8812a61bcee7c9c6472505b20a7490551a2e82146f9928f91523a5927c9f42a4fa749f2234146a30f1f26d0da9382c96462323d5d27c9f49b9fa8b0f62a414cce6d49c95fe3d4f94945fa0a2a5ea204bf8c965495d2fd292a38bc7c3fc929ff1d24af93e8234db1912386b24f93287c8cb19152f5ac83ec3cc90ca92be4195257cadc4e5eaff519170d207d33d4d5245d02ff5f91723e45e522530f928817abfdd333)
(k 8 5 14 0x888f983bf4829173fe92a123a8b90513e4fca5ccdfea1c74998abd051d7fbf52b311fa45d7e50c7d7087d475ff1909f7e90521ee512a2999dfee91f21b57e7481ee2ef91d2ff4f819d2b3912a9f0bf52cb61ee2ef92725fbfe3a1437fc747c85327ef946c8c3e58e4dc1c4a663bfcda9f82c940f7059285060f0d272f512a2a494a7cb65b5414758f2511d7ad6486ba494a3292be44b5ea2561ae109fc741c4c29f2969fa6af992c16461f3070db251ea2558e3d51da1d04389c23e52a494fd24ac7829ec3389f7eba62e0e94164a2153e2a47f5712a45dfa285ea1faa489f3e64a535f827e53252660ac7142284509e429ba4494db053884d3e4249f2610359e662994a99dff1f))))))
(br 69
(br 103
(br 130
(k 6 5 9 0x13ac90a33c8690da6706d3aa0d924348e9b44754f0f13672f50e14759228d0d14f4e54653dfb313ca544767224b3946a84468709861a0b74ec34506871f878a7a5498a75fab9)
(br 81
(k 8 5 10 0xf2f52723d682464a3aa63a45c54c76b31f1298c92540552253190bea9accd45051da783cb85ea3d421e9e65808e129a8d10e54c76334b0657388ca027d10173827cbf1996d64b6404232e17a88cb84fa5b05f152677e996968f1de4ac53dfb4b39ef24ad0d6482de831f45c5bc747e8e1648573cc3dea9526225b177a864d248b8992ecc48b8992ec044b6771924a98899808658cdd66a4748ed0420f29b688cca6d7758f87ac648c864c9492d05fa282e12825b9a5eb172332913b174b77a8368fb6d8cc769683)
(k 8 5 12 0x8d21e4a494cd632809f44e8ca324faf50a726ab91b6862e4a797331406371d11951cca47429e9f190a7a7c04fa46d1147572fd11a11b192a4fa2dc464fae17a8a71531b0b6b78e8a1994499f48d94f465fe2864fc654f8eae5fa3d494b94509077a8b78e9b428632465ea29f438edbca687d7a9312de3b0f14e50c3d502833282ea4cfa2631d14f8ec0572fd3cd2c45dea86935234b78e8c922e8ebd48fa222a4638e911474f52e8b716f1d869248690d11a5bc750e435921071d7a9b666234a19525b84caddeb1d4361e4048f3d4b5a0e80845e822de3af54c898b8488c34f210e4c5c307949bc98931a0a9e1dd0723b011324457265439171063cc75eb5910e41e927a9264c41d6630723e3cbd5c2a7d2dfa95)))
(br 128
(k 6 5 9 0x255ea9314e9f23e29c53c769e152651353684394b8d995faa74fc5c9a89adb60e44c2a66317a690746517064a8c52e9f25878a38bcd5fa2dcb896e5b5534d10e11e57d3cfa2a4774abf63ae7)
(br 83
(k 7 5 12 0x86adc829495b9b4708f91c305b5c3c21df227e0a1ea53708899d243a0a3926ae17f820e9e8cae62e09f82cc474bd44350e27e2f195bbf41c2fd9889f0fd4ab84415fa222fd70d1e563a48e94b29274a85fa9f21ee18cca41c34b1c247c4c8993e93a391913e7eb241f6327ab862e4ac9cbd4ef0875c8e17a8f549bf47e8e570c4c8f8fd7aba5fe284e91fa8f7383cae4216267490da5c656f33)
(k 8 5 12 0x7097c74a32ff1197cabc8292b9a8829052f846c166b2b7f90757a54838e9414a6a116d5c8970ba9554851a334724b050a38ca0b174688691a956488d2725b095175521f51b4b0d628e321fa5350a7dfe3f435a7dc31f0d620d3e384fa22e3ebfc41c15d24946520a748f910556517329ed723a48b9ec70a1c8b9dd6efd09f7ca0a0ee348ceff0ff1d5053badcb63e8f946506a38f8e11c2b91f23ea3e930e93e931226e126a655c898ae63a3849a995eaff1d28ca3ae710728c7c9199a90d89a3cca44c1b469195faf90832566b226657eb85729f1ce435d221c709fe5b23c45c877c89aa1dc2655cade669d))))
(br 73
(br 149
(br 146
(k 8 5 12 0x2744e9d53f1d0b18ea724fca34fbfc9c91d20b571394f9052be97237c9431198ed544fca0d9e3b510c718cfa11d63d9cee1f51b4d7fbdc415ee2547ebe49a9fb054f89d1377ca36461469d0c73ba3499a7e2a3334fd3f1d0e93d95125546fd7fca4a09199194112731afc12b5146c8e1a24e4fafc3586d077379a4b3ccd1e16c35906aef7143326ae5445f93f29b6a54a38e8f713a4f9cf3525a28def2706f3ba360acf)
(br 83
(k 7 5 11 0x58b84949c205ba3be4c67d2229a8cf96a9a6d21e52d417f833cda879864619f19a6bd48f9355347f93e73cc44e53e5364ef536c143dc1e59e5b8c92a27c2c63323318e524e6d50c739ee33e475738c74708b18284b9cab1a68e126a8cac6224449ac7e4647427d0f1b4c30567c34708f9898b9829350f56392ae11ea415424aa7c8cc443e87927ea2b97f9cefd)
(br 76
(k 7 5 10 0x385469b88fb8470a761a1cf331f273a3a7ec4e327d20a18f138e91d3187a975faa109aafc86c7dfa4750d318fd3858eb90a996a0a1763a067c7d52416871d0aebfe3efd988e13f48f9ec7ec75ea1c27b5441e5c28e9861a95)
(k 8 5 13 0x2fd0f0c77b8f56797e7117e19f0d87886a46f723b29638e17ea54a191f4a4709eeb93a5ca1c31f12b1d7a84ecd4389392e51acf18e47d72a6b861a7e9f47ba1a3dc87bfdea748e708eb3e32715f8c718e7925c2531d27dfe2348e91a6d6796d422fc50d0f7fbd45fbf4588cf88c347e8c9af8a1993319499f1d4a88eb3c4fb9c73afd0d10f7fbd47388ccd511679ea27cf57e839eae7aa7c439eeadb3e3aa11fa868e70f74f8f731b3c3894633cbb433f63ab9172253351eb394445c93594bf5fe23c8e85f518ed9e7391d23ea37ca54c21c2c71374791d6391f23efd23e9c831d0e3a4d5fab91fae923e8ebd546ff1fae711e234bf518791ce29a718e9b4b611f1d384e711e384a69ce713696e8e4bb3cfb33))))
(br 61
(k 7 5 11 0x47c58a3e0e31f86d0451c5c47d8e47d472514623eff63d2c4d4e2739461d289d1d2323a47dfa1472d476ab1709fca5f3254f84fc74bfe4b294067653499287172621f652fd07d7e8fd4c92323a50a7cf792be42e53e86b8697192761b4d6a18971d30503696d8f4b8f93b14753c143a87d7b9258090193c8d9227c4c696ff7e9371fe918db1929691917a186d132957ec7dc2f5)
(br 53
(br 157
(k 7 5 11 0x7e92386c1c6384ac3c4abf59ef50cf1d2fd2470d8387126ef77a9f41c2954f898b85fa21f23162e18691d3fd7e5044fc8c2630f2470da0b84ff7a8e18cccc1733531898bf4709414ac360e0e17b8fd67d0491bfdea33cff8ca6440428e6e38afc27e4707648390fd8c9195fca410738cd57ef77c8f513e5fca47abddfe2a42663a7f9b4464da5492e3bd5c27e6aa31071469fa5bf59f25)
(br 165
(k 8 5 11 0x262868677fb1c4050d37880a4a954caa423f254fa1afd1010db258e92519f1f0cf92ae433e4a3e9b47fa6e1de3e3fc7787a8c7fb1dfabf06d919397f8518dac9678ff548a09632304ac3e468fce5c2087a8d9f1d23a2663eff7ebd444c2553f25738af2a44f95f0d11ae7132505eacf28212aaf86b86463f54113f257cc1c5c9239289913ea7709290ef1d1722e63a99091a4a5b8e83f4fa9d9e0f2a31fa1d27ed74b611efd4f87d63a9dff19)
(k 7 5 11 0x87b1c7ec7c73c0499867ae6830d0ff49d2a28cfa4ccc75cc9436a661f2749b47c93e1f2719cc764a13e6383eb3d46714444c50131931404649f32538c766a18e3bc94378e93e975fabf28226ae7809d20da7119e73974e17e86f135a0b24a09631104289d58c8e82e186c1c3f4b1163078f9470504e31f51b3e3a11f63d1c19d4e24f3992b3e0a7f90f2bc5499ca0a67070e1a08e13ea8e46f5)))
(br 45
(br 157
(k 7 5 13 0x7d3dcfd1297ebe49893112b297ea1ae124a2e5171467bc94722e45caa682cf10a21b253fd2a4191d3e91d23b2524af70cf4162e928649f32524a398ecd4e2bf07d3fc4f99e7f9c4a9386463f63a12b230c97ec76823f4e10a1b1e8eb11fe4c5414fb3c7ec062e405051eeff13e27dfacf92bd44f9062268f162ff3a68e1b47ca84989c43a8da27dc27c984e99982c53e94be494bfe4b19)
(k 8 5 13 0x1174a473a2e6d1018bcd4809170dacf9288ba5295a1c7428450a7c73a56663a4ff24acf1d21069f92ca6ba4752912b4127ee733e62fd0a907d91cd5ce708397c83e63f2da093f8b85064ae728ef924a4968274c5dfa21c47e46e186c1c28d2a474da246e94e5fe6788e9058f88ec7e2effa191724a0e25d8eb3c3887131c952ebfdfa45c6d2820fd30d04f295709171fec754bd48b886a7d4e11e6111e0ecf24fa9d9e3d4e92863e93e3a44fbf54336d743f4e94f8a344e8f177f91d13f2524b1707d7ebfdf319))
(k 7 5 11 0xb10e2e1202384711db3c4f99e3dccf8889f33cb170c34495297c8a312b29708a59e48367bf44fa2e13a9f92858c35c20db4b1469f679d31914228423b393f59e82c96da162e1286f713e4a841a55fa0ce3c9dc3ca54e2cfa089f415d2f50c23692531c1864a4a8fb356489f18e8724af77c90f2bcc72a88e8a0cc59f17036cd467cc505518f763c94e2bf)))))
(br 103
(br 62
(k 8 5 12 0x632022f8a7c8ce743c1c5890e234be31c64469c22e88c975de095ae9769618c319de18cef2e99c46a1e464347a8f786d04309438fc752f2b1322c6321a48c89f47119738d281389351e48099486afc9a9ce588b132c6552071474e79a9628f1ce878d929077a6b237a87186d043cac43c92524b195487938c76564b10d26a52404d273a3a11a57cd4465fae7152b126a3d5fe3d44b9c49595c769e1c4fd0e28f9630d1621e46938896a6b23a4bd6821fb4153491bd49492934a8273962290c64452354cb64a6b141709014651a0f2e70f2e1368868717e9a4588e546c65020f54d51e610b147c6cc60eafd14fb6c742694958c34a7c042c61a2c45247cb196c95525b)
(k 8 5 12 0x35c7c434ca2751738a043bdea434778ef3284ecda5b38c666a1525b1ea3adfc4a51932cd44669e389de5047a9248c941388a66a4648cbd56261928fd464525ea810ce308948e4369866a718ba3c328fd3960226a9f06da7a935d26a3f632817a838cd4588db6721a36cb64a0ca814ca0c3c89a23e364741c44ad1a3b1ae3e79308b72048ecac7e8f53f47ec7421a655495f1f3c9ac0fda5d047e8f31d7a826a3af535a0d3295))
(br 88
(k 6 5 9 0x9f91c7ca3c6c194ef9984fc8d1b8fc947a846ba5011ce3bdff3321a3fdea61929011ea3d4c25b8ba3c5492b7c89d27687152ff8ca0221e1a20c2daa48b9e43bc8ea3ea943bfdea7d)
(br 78
(k 8 5 13 0x4147b1027111a708578d932831c22fc7ca1c2da05fa7d2328e88306536ae532504ff24a4963ae73e9170b97fcc47cc94205fef516827e2e82ba45247b8b8b29947d7c9171f63b1919209f38c5df32594843c5c8d24a1f4772fe3ae780d2c7f919738815f8750ca55cb6875c833c8c46602e710538be439ce240afc21e66b9082be4e2808ff1fe7ce4666539287ca0c20e66b94c864a8f0123239e0241d4956e77338b9411ee7b0e143be47e838bdcf6ff1de2734b92a322e5590b67780b9cfb350995c88d6483e97c3ec8c389250eeb75c8fa5b0fd08ab7309234c8b616cfa7b7f88bd241f666a19172641ee2e9f7ec640f6b75c85323ab70bf4f9ac7b38c95f31f)
(k 8 5 11 0x255190e13dbfc3bcce12b357f9ac929197085f9b411a679192e7b7f91923a871eae109954541465ea25c92cd49ac663aff3a9f47088f1df23438e14345c9931d4953e252711394aa3464923709399a8998c870c64faf525610f252548c9024ac7d1a53c4cc6e6b1d7f9841853e2649591843bf62e3f43e9ec4c92545dfa132fd17ea98ed2c98a8e7483e87d43d2cb611da39f4f735132495fa0c24c8fa4abf63a15f3b1d24a9d48791d30ccc3267620f3b7e93b14b9dc7457259a9adcf01)))))))
(br 137
(br 139
(k 8 5 12 0x2fcf91ff1d10da091d39dd23a50d4c443486aa682415d34b1ecee41499c7421a953d9fc2bcf6fd5fc7c4f85fae43a63a7384e70b0d495f27d8f8ef4647f9ce3a63e47eab1d17e5065a2fce90caa0a5f2d0e23b9d22dccb3b2182d9dc653263f0d99a742a4409528f8688c9059d8a94796c86915d24947b0a5ba63eff0c61525b9588d3bc77c7cf621c7ccac7b70c34fab120a1ca8ed45ce13e831cae79996f23aff11d3f63f4712a47c931851b0523a72849c74ffa38931860a435452626799cecb649c23c777490d3f4cac929a47e0a267618ebfc8e84aa352782b9d1611ae5434469438e91d739431de0b4b0e782c9cf701)
(br 134
(k 8 5 13 0x8a8ef3263e9d04e906f93eac41deb1384fa3bd014cc8c23c4ce567d5882a676709f4133889f5624ecac6487d07d58c45f27e994b6276409de4cdc29d065928ef236e13eac4ee8711a8e92b21c455fb3b7c8b9444589ddc2152f920a0ff053e488a3ccab124617f1f828357ca7438915918f74a87ba5b2b5c89d5f9864a172f94044151a708b934a75169f0bf17f1f9d8ef0775fc7d014c8954049d45adc1c4468e32522a40532951fabf6491517e9d23e4e9847e93a5d05fc7cc222c2fe3e45cee2a95157282fd9d83d9dc53929c49589792e2a11695bf50e4c8a0cacbf25c95a348f92b8abf6767d7c93b023e8f257cac425b2591892cac494c23e4fabf9dc55c293)
(br 146
(k 8 5 13 0x7fbdc919ee235924a51522a3ea35c2930f707f96cfab143895172e11faff49aa43fe3a4147fccd3a1fae18a8e17b9629f1fe8288ea542fe76ff8f820f3b4ab84ff8a92b0a09f676e17b85489d96c70a4dfe7d58b1c27d237f9c247c8fac60a2c4a094928ee18cc55ceef13e8f8309529f9d8954682328b25b9c873e8414b64757e6d0bfa1a54319f49d8ea139a1c7425d3efd3b838ce527296fd5fc7c2988a1a5722fd2a2551a2fd2b4a48fdacfb154985487fccc1ed2b9da23470a9b0c7d0e4bce727673b841dd264ae77238a9f5621949516b2fd265063e48c49afe767d15f54894a23458cc75ee0963aa0a4143aa4d7e13f3b20ca67129252e761944fafe3e4ec9da7dee276652fe0ab9115a48bf1fb2f8f933455ce1c441a64d6106349fc5f8da719d87f292ef589f53af9)
(br 153
(k 8 5 11 0x4ad0f14da4831a5ddeff0957fb9c4a9194e84387770ae4275264edcf193ebe44f88cc445c932464fb3b499150933e849c55735d7c89ba545ca4c3ba5301264708fe2e488bdd013187f384959d280a35267d7f88cc042a69a40483c552a8b1168083fcec8cbe4e18a9f5cee51fe47c9d7788fa77151498aae4526764ec65f2fd17223e23e8b4991f98ae422e3ee92628ab9dca093abdcc319559d89da74a76109f9dc65f23e51117288bfe571d)
(k 7 5 12 0x1f31518e2a4ef1dee12461fd3af98aae47eba47ca0a3a470a55260b9829dc23ab982a763e3fc98b9d2b232f91fe255193bdce262e770c6c1ce7b779f29d1fe9493a7487d1e57239c2d9cee14aa4e2a13ae91d31d1f24ea3b1f073bbc7ca0f494a87fbbc384654ebe57315a0a2c8e8e58c8fd1fa23af95f91d262ef4eae63e095be4fb19256648f95c9112e488bfe331d7b89503ecb5ce8cb960299)))))
(br 103
(br 74
(k 7 5 9 0x13241cfa6b1de8691a8b19226c64a3e4dbc87ec3e931104ca1f0d10d7ec5cca20a87a470d247178384b61a9952c4d4c73721b0f95abc82835ded317e88bc145488b74bf6c2105929fd7e152fd3242ba3c1fae922a2c729ae0ee7)
(br 62
(k 8 5 11 0x3a91583b9c45c65252527b9258ecac1d66a39d372a63a293078a8329fc96aa416d52b115e73ba64a4748ad248aa3aa922aaf80c5c12f1f268f73a454c04d273937202175365651124a40a5e9e691118cb9dfaef1112690f1ee43e524b49a8d2d875117157381fd37430ef94c7dd245405b4dbfe5b2980b94a8a1ea6847aa4a8ba64622d513de3a96a3e21e3a66a8ea2d5e4647923f2f137a88588d35177bde230d)
(k 8 5 12 0xfd43dd2571fa265527f13245880a2dd2e51d23093240487a3ae945c344c85b45882c344050d4596ccb2d10d21aef928874c864c344161e1ac6d2bba416c97c34ae6910d2b935171f08b2090d14f21e5eef8cc441174c9a4e7394fe4144fc9473a748b9313a48fc94cb0d40afc7e9de444c91c61a1de82cb47ea0a77b9e4a222a9153010fd40832bf44de0a4dd657e94dcee904b3f892bf461739c62e21a4365a652331121a18cda5b26a4144d5defd74b9d168f)))
(br 115
(k 8 5 13 0xe920e99a54195d28c9f47492a9f106292f54a89d9c2f526b193eb944a8e93d47ea3c889d270a55163f64a3a47fa6b19092cde9aa5933acbd4faef0817e8526762a49dd266efd038d65062d11f4b7a84fbf43286547a35d212d592474949491ba4fa1532d1ea5d20b6113b83a621d2fda4cd4a48c983a0b4b4ac5c11ef51c443ae66608f99bd5160fd8eba44d4ca74bd4a48c99290713e38d244fa4e8174c562e24b351198792d0cb4d24a19573357eccc3d692205494d63274c55de9d082cb5ea22f0592877bd44565a13b1574c5c8b91577c951e10f8baa48c9feef12577c7c087a4bfdde464a0bbd1754c54fab1)
(br 139
(k 8 5 13 0x4353e71578a97ab844f92ac909f2e61aef0695c9de4edea5243e8d21a5372507da4bd646ff19222ca3a7c5495c9dc1494d2dfe10ea97e8a1aa63a2351d0a5aa64f90552cd34d9d8a5a928e9e5eaff09b13e654586d09f8abf51d7a89f57b24ff010b6708c926a24a46a2ca6404b720536ff2024154b22b350b69b7f8b916dc2779d9250ff99ae4648c999c365a524991d3150993a5ff337aa743a9c2778ef4386306941bd40f4759a9de46ba47aa1a204c21c2f521f25405fe5b478630f2204ca87040995ea7f1921021dc9b337a98536434f50b64b41062af543aa42025b54a3a4ed4b4cce905b549e5ea3a5473dbfcfab1)
(k 8 5 12 0xb11d2918634f899079809330d11611b01265ca2c61b075bc144048b869010da38aa50e4d492c1d3ec914111a9f9d83d4fa87778f509f9d9231724bdea5bc3e670d09f455eaef4e830ccc41dea77877a8e7710f99bd487cbc7b869f56217e9f2748289546c944a90e9922a4bdea4943692e728922743ac4532f53d9f5eee108ac7d721fdea1192dae5162c43dcee8f9442053abf9287747d192328b1ea8fa321d64a3d532f70a0d25252dac55216cbf09913f250fa5463a957abdc17c7aa4a5b54ac656143a592987894c3e670117225d4d80a6447c50e52e912af57b967556027d7291f1310fb498a85cc563f4113e1f04cd360258a5c8a899052e92b9404fa92c565a1fca1c9429e7d0fe99a6c041014bd265f337ac8ddeff)))))))))))
(br 92
(br 69
(br 121
(br 108
(br 142
(br 149
(k 8 5 14 0x2a4d308facc37b1dfa31d1a7b09998efd23ed32f8ab2a4eea30fd998a967a3c52c9e478a32d94b16cf631d1a04347a8d5213da641454c455615223da75d0d68d37d3c12199a8c4ce6ea731844ccea314bb8966144755593d4354a2428e6a414b88b6a37e8891d47d5482358e153252367f5f20a495337ed2c479bc4fce929a5ef69f0be3390a4dc85534da0d236cc4a88da854689fc85036981a47da6bfc69cc43795d47d2d52f7)
(br 167
(k 8 5 12 0x13b1fe28b4d97a6f1705b43846ce4ef0326e16f1f11b014390134dee22eb734dd33f053a2b2f2f652e62ff6386131c92d2c74a96ff8b84fea32511a7bcc53b8182dcab4fe3f1719eb49a61337ed66624cd319dc0c635d1d247dfa2dc53a6efd15611a6ba58b774cfc7fb4e2e1337fa1c404a7bdcbc3791a69bdd8e05ba5a1c8f9de066d19e358989adfe1f511ac94323f110d6ff7481d4ceab7b87e91a6b0e99fc7e2e21c98a3e519de06a905b1dc4067eff14429c53a16077522a67cbc34e0631d017ed650e2071f0fd98c55460a946cfd3309f9fc44216662a4a5d74678d68d9fbfdd335)
(k 8 5 15 0x4856b131978a93dd7b8f92189d745b9131472f13fbdc7dfa3f6731729606391e97311d34399881a268d7b898aa481d0c596975d0f7928275d242aa47fa06b73f6625ee87339f85a527250939fc4ca5881d743c95f74d0e66b71263a4989ad6e8d8b881cc490c4cbdc7c2388d49855cfe3f17b99dca18a37e880c0ca8c5d350de4cdbb215b91f4c43f4a31722289d0d528922e286104da9b86ece66b177f81ed3f1726eff1377f87b4f9b4f24e44dcb3ce62e26627e971754ddc083b3d2e2e3fe6e40e3f5d5193723c8b9432634b7fb1e26296ff06bb98fd2766653492aada71714e9a9434e54b8b8a74e4929557fa86b2d2eba99b1e5e266a5d7411f4b99c0def19)))
(br 126
(br 151
(k 7 5 10 0x19c44d5244e2e5309ac6df613cac99463c4d1fae852eb33512b395262f730a5cc62a27d1f2968d8cea78b835a9c29eb280a0b1563d3c8d836b852a46c8dc7c829f6922a2e14164b2b236549392735d63a2f19)
(k 8 5 11 0xcfa789529227e033599c549b93708f99c454719262929374c4a5a0b259f842a0a9d1055b9ad1a4d45666210f4f9bc0d4f1b13ebb91126a692352a4cc3fe33370a753e4ae11fea79464acd6964d4a9d0c21c9f9abec4e49ad3cd24fcdeb317092c5c7b478a9b1dfe09e4ecfb70cc43d81c34baed1c9f259fc4c2a66a54c8b9ec3d90326b1751dcc28d393489fc5cf6772629a8a33490329c8d85b1caccf64fd3eb21560ab3dacc9f3f89844cfca4c0c4493e53e9253e4b3582c7cae939828a794f8aa66a34169a4cc82d3c63bfc82c7ea63fc7fc4d051117f8ff9fa4ca5aee2a705a79134709fd1481a7f4982c7cf638449a549c93f455c3131159a84fc92934a89512451a4c151a1bb4d07b2d8e113388dc4f2a30fa2927d8fc153f2b))
(br 130
(k 7 5 9 0x47c92a2a952564ee3e0678fd76a721103928978f9ec909210d65307bc964239aecbc224de12b9c91f53828ea66992c85a69d20644c958f3454a91b14f27e5715a493920225f4f27e571546c8da064fc7e6a8d)
(br 110
(k 8 5 11 0x2dc34aa6962a5ef072960ce42aa5ee8ba0f1907b27c51c75a87335b9330a1ccd6f77259a60f2104cd6f07a689cc7cf640c5b93f698634fccfa1d16a61a4b74fd64a7aca45cf62574b5185950f177d93928c1d469a6269749472519e106a99a4894fc8607351462aaaa2dc8d1338b85b4f9e48f93344c798b93f40d2b28da6468c6ba5fc50e7e21e3f531063c85544a7c9f88fa3aaa23cf60d73f2571fa9b4e422dc892344ccb2dc44fc84d227cb70c6e923427e427524d742253e1ec8d11b4f749566b11)
(k 8 5 11 0x12120ea7ba421e8e23d4e7b2423867e20eb799a6a464e195a7c34dd24d44fc1dd72f1d63a5a634e9e107908d38bc96ca484e911323c6441e2225e3ed3384f614c8f11f2b31c8fbfe5e10e74c5c2de22eb4fd745195d69ab214fae88990b4c51aa69a28d21126928978fb4c959211275d9d91f19e7ee13d9214ac3492ea90835193b2232b19b853e2324fc19d2c92e11a675893384753feba1a44b9127fb4c83b864216c6790135a5d534d979f4ae893b084d42885a296d88880c5c41d018bba427dd32b09383a024647492b4baa49b2fa688518e11d4f26a1c889113da5429e49b094b0d36180ba66a8d)))))
(br 143
(br 126
(br 68
(k 6 5 8 0x53a7c770a7318d6370d23b8631a50a4f0a4c14d224c4ea0e3a6709e1f4a299eee0fa4f3591d13f7c99441898f9055b2d24808a728ca1c5ec335909614841f53a9fadaf920614e7d69d260a39)
(br 78
(k 7 5 12 0x9316e770df4f09bc363616ef927e6719029ed32b8d88510aa735cbc5b94e16c672dc50ca9d96671928ea9cad0e12e49662a3933acddc95906a727270d0c9f2113e2649e3b887126672dc46cf65b9dec3130ce27843d4e664e4438d33d93f35a78674dc3b8ce5b05b3badc484bed3bba8c50d4e28e4a0a70deb793a7ef9a78a32dc51cad3f05)
(k 8 5 12 0xb73ac8ea9e5b11d8c8b7a7a1489a344b8d324ea32f8a34f8a31059fd74ee0f2971666724e33a8c1ac8aa55523d8909f26524e99aad4677b09031176983599e672f21a51c32d76ca4f9157cc8422b49b596b98867bb835cdc9bd443487f8f4c267aea8e3213f055d44b91d37b4c1ee8650d49af84fc7469c16bb790f651933af8a319ebb1513e2beeb97d4656930d21a47fce497a430d3b90a4bd214c8a7c04378694842370d4b9dcce25f4f42c5552cf1263d91b11b979477cc86324bc90c36561a48ca5682a1425f219592b4297da6a7)))
(br 142
(br 81
(k 7 5 10 0x9f4c44ce623e64e4dd319a98c8690d3a8b5cd4a8a2af9449032665b4eadc0ab2fcae1ad31332672b40d52257337c8d382ddc9ca062a50341506db0d62f84d16cc627c9b9d5524ac8697da64dc8196c4356121a7b2fb4d3a40c9b9371572b99aa4a2a062ae669bc64b093b2ef2b2fb4d275d)
(k 8 5 12 0x1f297ccc998a786bdc3d8951d3330e93de6653c9e565144fccd2f21a10a6bb594595bde32631332274526854656f78a83a4eecf29cda29cf612f53c643dd4f2b42a3453e4e5754f9f8510b67b36821a77749a43590d3e4d285998f94fc81a7e6d26e36c8ba1ae935ccd6e9d0ce3a56e2cc74adc6d99e8a0f27729e99a7e6b27e2774f9294f22633d2f3f40e8a2acdb10f110cf9fba666671032073f15636cd745a78db1d33199a14b629f032564359e44cfc2149f3a89f498950ed9e16e9544ccc53c899f8e92573f868db81d1492a915640d4e22f7b3289cc344b95681bde322647b90d4eccc2652a3a85f3dc1d6ba5b49aac21a36bdc9d42a9e56d3))
(br 134
(k 8 5 12 0x13329c758f65160e4547bd46568d20e53b8428b2bae88acce5e19e994564226ef914f117bc6413f95a55261a5660d297679212431519e4fba56e2666b1266786721c225564f7c88334ddc6794951459c94d68d42aa4908972429970837acc9099e67548499dc8ca9ca79359f8db29e6675a14829ed1a0da8d2366f0829f92527ee93596d6e9d20e1ba896d88922a930f68a85b958790f35d26e9f3598e321264f9ac9793e3e49f49d75522748dc556ea309c99d564e9050ce751569303da8cbe28d069d838b74849bbdcaa93a14f4f8aa732f8c81d4b636aac9789d28b2f2fa8c7ba9e2732f236f228d3a2754e859585f0853c92182a9d12d3)
(br 130
(k 6 5 9 0x851b727112224f6276f75149da5624af72fa8c7baeb4c1ef15ae84462b5da289340da68d27e5b93f7c84fc966a16cf934d4613f251124fadc7b90792b4e429d)
(k 8 5 12 0x74a9d1928c9da564ad461a54ed32667b9212a62229c88853c85c3773d849a8d3e14e9714e7b24aa37c8146939a83da4df31927620d4667aa488853d665e4452f518f6d3ae9f44992e3dd5229c9f214db0da24e0ee99a9472c2a8a5df20ce88aa449c1c8cb6c4ae8a42bdeda1569312ecf1a6a719eb71a6539eeba8d1471d74f7c869c8427d6e2dd5359748709ec46aa48ccd45b9513ea4af91c2564d20d669548a336ca79ec8d9adb50a9d22e16ea33b849a8e222a4709ec818f644df288a2488cae423e47c9d49d1f2524a9a935d909ee2750707928a90f719117908f722f2183b868a28b031121d7033e53adb0eae91394e97144c841ee9ea2823985263fcd34ea8e6add)))))
(br 103
(br 84
(br 136
(k 6 5 9 0x9726a570d3f43e91e9f1f61219bccc5566efb8d92b232958877d9352e2771b0a63de333311b86a573fae8fb2be9fd7421cfa3a56526a5e871d)
(k 8 5 13 0x83ccca592581892c0e8a496671920e4d607210ce4bcee2147d94d1a27cf71b69788f4f96ceb0f79793e7d2324067e3de561d2772166a8d9d89f13e1b733a6a3693151124c4406634d13aaecd63648443d66321ac851359889f8c84c6b33fa7ceca6aca0ef4b4693f498abf4a7ad22372fa48234ee9712e4f96c8d85b74d24724ad070fdae890d76361e6672f242f73492f1fa499499788dbac9da933374a366a4ec81a7e8dcc48ccdca9cac47a7c959ee0779dd76372facc343dd271124c4a7331dcce4290d4ccfb1337d86711a851a61a4914f998a7cfc49636db8092b3a4aec861a5b0934a8a7c04a7a0299cc67e2cb6190bf67625ca2cac2d92f3311f4f10a53c977e8790f28d2d9de071d))
(k 8 5 12 0xc9434455b69a8db2a2e986a34fd20e8ca428e8db1ee564d2e90db298db5bd746dcd48cc862a093998db75a3446db6748449be42b78694313f3304fc66421dc8dc661a877ecec8c8db868b78e8db474da11e4f96c474b6b79092121b05758ff14ea1d1c0ef43a5a1d057ec0c88a564153a445ba40c88c344f91b13e7dcee9b211ee4ee1b2f8c9254ac88b7480a0612b1110b0395c741b4ca4351d12f8e8e986d448e93f1595cd43dcda1a446cdaf747c64c643486d248a875895c94a277869354147588eabef7998f74164a778199c40e0a2d275c34d643481c94ee85468184da6b23a8c9192ca554fc4667681a7440d4f0190ce49f13f909330731b2371597849a6f210ae9de372f8cc35fa97))
(br 123
(br 142
(k 8 5 12 0x11ea72069ba566da8c3794b7f836e62c750927147370df338889f3fc4ddf3112570328a3e66e99945436f61ff0395a5c89b1cc71914e29cda4e893233131273b06d35c458e0daa727449a0a24c379f34f35b1d0a8d0878884e9a53e4449f13baf91147d7642111559069b99c8717744a3c1273731a7d46a90a39da0644488be450a074f1ff37173508a7c167681cc4ca10b4b3fca10f99ba671140e324fc2de6f478a315331a785165f5d2634f2a2a2be61a18e6f1213e8e4850518e53f2fa4e0b3b0be47c0e56d3)
(k 8 5 16 0x2143fe8ea318e42a34699215392f3e8853e51aa109f17797da69a4c60e0de7c8f9b694d34b1c0da63cbc54a7e562a4c783a3c4f9253b8419a55212597cada6a3ae92f1f25669a0c68f3e87ca151ac7a7cec0f9a7c9e4a27e9d89f3ac952183c443293b40c5187ca8e771312b9d92ba68a3147477cc1e4a28cf909fa2c0e3213f0312b4f8499c29f89cee42dd04ee4aa6c853a2bb2141c4edf3250a1c964281a75a62ac88d144c62ac72151b051a634c99c665e534516972f3785f4f84989342b1c27d46a92728a82725f518e9bd81f5465f49a4b2f11f3f0bdcbc7563d3e5623d12d39d8d31a65f23c82a7e0634c54c6c21e660f935d966f1908f6986f27d0e7514e2bf3369a26230d))
(br 138
(br 73
(k 8 5 11 0x12125c86a0e3db4c69869bf51212e46a1451cee1a1d241c8f5d82851c353b2f09a20895469174ae3a435074748d428f621b1310d9988983a147b25611946ccc958f75d63cee5e6f0f26d9134bd4644c892627b065638d626289b1d2a8d338a93f5118e87912ae10a31a721b2a74256964149563a360e2631313b2f26b4918e70890b4df73b8cbfc2a49d9389d1e4928f2db474e93d88cccc1edfa4e893a0e473ee76224639ec3f63a6b2d8e5469f)
(br 83
(k 7 5 9 0x8b913a68fd8290d226fdb28b77ca3c4852eff24e978798c86718f4f22644c90a0e5f19c7899c644fcac49e3220a8f27e578fa4870a0a74a3c9f2363f5a610b0563cbee6a11337d93353e4a0f9a38a7bf47b82a3c82a7e5711)
(k 8 5 12 0x11d27c27e32a30496ca4fc842350b358c89f1d24fa369e6b2845489ad3c6f5b8fb1d651d3d0a464e116e97c343a4fd29a7c2a33f4694619dd74f0554794f5b9461d68d26a70cac46d3d0b6f35851d3c51bf451c9490966518b33aca31d62dd476b928a7adca37e9a4869f228df61f30528e9e85a38d34d474c34a327c565fa38446c3446cd451be50b1910d5190d74c1e669d117a3834a8e664344c52ba394d99ddc45c4da39ec8286dcce1af942828c51b1e8e28e663ec7dccc47d0cd2fd18e28c7cc16de1f305a38a31f34707d8e9adf647428eee16db66921a55546f999a16762ac9f41c1f4d6fb4162289)))
(br 128
(k 8 5 12 0x852a48d35d2c51521b4c9c6388527d525151b3f0f2328a199428e425f978a34f89f9fbf4a58a38b8a744c340f2636392153dfa27ee60557ec848e8fd33b1d26a126a27e422624953a89cfc49a66a1c85fa06d13a97ccd3e3ed46db24e99c8427e9e11ea90b6b76dcfe3a09f5ba2446c1acb64f5b8e909e9d27d1b4f86cec8b8be29c7b4791729c2628990cd53e24b3f2368914e20c28cd67496d3e23c9f8dd3e1a21c2dadc47aa453a7e9716e2f8b7479de3b03)
(k 7 5 11 0x8ccbcff22e3f632a12be7493e3a5ff11232232856993e2231d26288b1dfe931ff032424650a34c83bfd464f9191f274c1c486622caf98cbf47c9197ec744f89f6d8aac6451c1c90db49e4fc51cbda628d0774c36761529ca7c4e632a317113ef921e32119b2be4b2aa6ff119b2aa6aca7e42fd04cc652170843c1cdb9ac3429e92be4d613e5754f7fd2c4f9468398895953214bc76069d)))))))
(br 109
(br 81
(br 143
(br 68
(k 7 5 10 0x274374ceef1de3bd3a3e49d729171deff0ab7c8ab7f9243ddde858e9194cd5d3dc7bbbe1b2f21a16c9d37477c36824849d13b152064cb7442c366a21451d15a1d744ca742766b0d82c6c243356e89f2742766ac910a13b353f8dd1bb1b5bd061a21eab21e43cff55e2c87dc63b39)
(br 140
(k 6 5 9 0x11510d8ba4c8abdc86a6b1b126117a5a4e3b3923a9788691d32cbcea4348e8bf3721a43e3b394988c9c93516f2f3aa0c819f212f7bd762a26aff6e8575ff394063b43)
(k 8 5 13 0xf71927f0c93493a24aff2dcea8320a416f21597bc6e2a24c77bde8246c8db753243c4ec14dd1de82c75d243c4ea1f1d9c8f72741fcfa2dd3a69087cd6ba7b9253dd3a3dd2596a4c16d2a5dd53908930e9499fcfa10f92a4d3b0513e3bdee3f93a2a499a74f72d91731693c9539135748c67d26a7c9de9d49c76c205b41bfc11cfeae87f12a9ac065a4ec145b9521a4fe2a5ee4bd3b1da799441492b24a21925109d506bee91081a6821a5d37d4c880d9487ce482905a5d0c0c23cc368245d4b50dd3734984d2744edc44e882a7686e92b90f27247480c948ece48e91d9c939b087e1e9d06614486415392730f2b9fd6e46d2f0be11cc28522a8e882d0e6ae9135748a1a760a21f338ed85de77)))
(br 138
(k 7 5 12 0xb715e020c71b8688dbbe92851de1c30d126efa68a91c30d1eeef428f707bbbc7f4d4ef4d1c2778ef808ef435ee858d87f08e77a1e930a4cd5de7774dcc24a3a5de654e87f27c7722441a769219477d0c3bd3a406661dcfe0ffa0d0def1b1337fc9424dfe4dcaed0def2f96d841f735a684d43dd365aff4ce362869bd34a487bd7e5af91fe3fe373b92857686f72673b07bcde5a8695d75a4e5f19)
(br 123
(k 7 5 12 0x828fb0ca87a090f50dfe7f20a4c61ee109f224ca2071d7fc6450e9a1a60a10aa98e8709dc54c7662384ff6e9278688510d21e821fd318eb760620c8f3bc41bfc709de77464404dd1063bcc25f8ea0a6596c6c4b4e18da32152ff8e94586cbc3f943478e10d27f4189f1334ecdd49aa4348419fe074f3285115c15cf996e149d93b41d841d6e2dd21e3e52d82b84ee2363e686ff1f681c763325)
(k 8 5 13 0x484709258790f8db74448ef308a22248da833521e8db859211b42b84b70d0d2369030ff9890f92a4c9aa4afb3289dc3c7da5a49606655b8e929b2d77c74496962971786898d0498cbd1925e4be630f0b74e85b9de9b1b072cd4fe46c3fe4b3513eb74ec142374122e74cd4fe13a694d415c20d126987a156f0d1528c92fa6931998b70be8516e3fa62698d88cc94a692598ccdf71d9d90d29a1ee5f1d0ef8e94f8cbfc0c654bfe9a2a4eba388e93f4d99832add3a1fe64a0c534f25b9dcff1b9684ed049892586cd48d94f92c760701))))
(br 91
(br 78
(k 8 5 13 0x96c14fb0ef1706b1a51243cee1d26b21e772d91d23b0123a92bec809f72d06b1f32823c5cf90612dc3c0da8d8ba022025b21a80a361e16d011414767292bec4d48bb751d9c865375d30f34cec8a94d436428bcb4a73323a8a887c74dd9988d11d809965a5050a21aef21a3f92d93d7c2361a8a88d80a930f3b91d50498a827723b3920b2520b2710d0cd1a2370d4484ca4af91f21d63b0f32cce3f1323e47e3a47c47e731d20a47c4348333a59250da33cd33987a348fa3621a8ec7c8fb3c67a03859c9d24cd279290111d99a028fce443e73253096cee4751303)
(k 7 5 12 0x87a1487b3c5050a0b68510b2d10a96c7c44d0a494a7ba63f3f25a20c8942c6c42c0e0223f4346c92bed0f0ca46d130367c742163e1062267f9687f29a36c212535a028d8cc543a4ee8ca864e420e328547c45e7223a42a0e3f035391940c4e63e20d0a2827f07fa0ccd033bc3602e5))
(k 8 5 13 0xcf21c25aa9808837bb94759030ff26ecf3494d1a21dde086aae5f1972a9c284fe4550f548a90c796c56262a48b9ef430a16398c419530322e43e661b43eaa60653a7889b1cee28e694548a92f7b8a199887c5626c78c9011c2f70a614cfa44aa429a067783d96c98cd444e5f1972a9c143194183ddc24855303a59194cc9fc0e6a9f8da3c4bcee46486a32405192330d97bdd5621b01286f707786cbd8e991fe8d8a723f03a7847e9ea79388191f8ed3c454a69f3f829c747fd948a91d24e020a6479fecfa7aac40ca69f5483faca651fe0a68d879dc47c46846c5d0520c0e9ea708a9de653d8ef24d0329a7d3ae9)))
(br 103
(br 129
(br 126
(k 8 5 11 0x474a926245e3a54adc4fa220db432a415331a7c6e3a46c8da9e8cbfc988776c8406774f8d84e6da775bc7696872221fe9726480adea63fc972dd1a16e890ee1dd1e978ea54348b73c8570898ea4c80912b73283b994184ee1a50a5b0ce264ca830da1b4b63fc4cc747711d5bd1cca874e9112731d4644293e888850ce889a5fe10afb13b3116da194f018ed3d2f212923fc19c478cd3a4e51d6cd3e4a23c92893adc8f19a766223b31a38a4a244492546c6c538690b33bb6454e421de929da789d4499c44ade3f05)
(k 8 5 13 0x90a144288590c6c4285bd052b08923687bbc84b6214694bc448b870a14790977fbdc7087747c863610f3510aa90f317838478d94bc8622dd04d4b8977788728679548256d946a9c0530ee4b2833ba7bbe42978d91b043d3e4288a5d3228e9712e54c446c8ef52ebaf706392836c866a95478fb13388865b3a543c9019aa36152794d513210ca8c9b28d919928951e47dc6d120b67748411a7743b66734b5bc743bcd22342354e5b061868e190a5e3625c9f0a72d9214b842a429786c6c6c8eb1fd3b254788d11a2350d9c90d92a756f05))
(br 117
(k 7 5 11 0x46cb7095cbdd30f095ccc93126379069d74c3444823ee71523e631195594e660fe53498931bc3ba0d3afd13e4ad2d4a8b72872f87847e66a185313e97a7c852f09f9091997a25fa1e445e82e91d2930a97489531895ba5269786c443f423656858d845d1ae96c9350779acbc4b9391df2b97a1445d0d749257e99d264348f11a879fb634188f12da784d88bbc1a6361068f2dd3a54d2f7ec868705)
(br 125
(k 8 5 14 0x2431da184d3662223b1b23a23b5988cce5683a544651199911a1bdc286f79585f0a98e904435c2072e1259565302670d9786b9094d2e638d8a7a5e7bbbc3dddf151bad9034c34959131d49aa6221e42f8f221e7baa47d43a4e0e8521e3281fe3a5f7b870c3c2990d70a1d2e990ca4284463b212230fa19250ca34a4b2d112851218e844d061b11998534eadc838d9878d927e36495219d91b2369d94e8521e4c636d99788525e484ce9306549b64484a7429e44852624c8f6ca562e43c90ccc2261e3bd2199a1421456e425b54b42d0e364d52f11212f4f2dc851999cb419c97c666622b1787a4e3a2dc4a93e4bc547792a97b6622fd)
(k 8 5 13 0x11f90c1c105de07244bf5522571723ae9112ef6c83fe3a1d5bad90776c843b2bf47e91b0509dc76024055223b0f6cc84a74311e3a48cbde1a0a6fd232f79089788aa343bbf5d3170b77fc85b212b8e9343e8e45f0fa2f90c435d23a60e5354ccc909325ac41672105a4a75fe7bd0dd22148891174c347b88d829324550574a748a90ad9838ff1131d086cee3a690998ebdc21a8d5ad6e10d34a34449bd0b050da14c6f3fd0534886c3c6f3fc3be671d9dba416e3a1e48e8fd0d3078aa541ddfa4761f4b0653ba221945b8e8ff2230d34c856e4749aa34671158ec45d243d2108697d1ae926a909eeff0d311069558e92d9213fdfa4cd1187c750aa91253a62e3744e9ba375d233a0883c5490a2b11414d23744d5fb331de1126f7e99c7b9fa1bc37aadde851319c912485deb78eb6636b3))))
(br 127
(br 129
(br 108
(k 8 5 12 0x15d9ca8c1165629e27e56e99ac446988dc850a05396e57113a6ba1472b11b90a92852725bba53a13f3516f4912b9c93ee946c141134b42898d2caf98c988596971722ea316547e96878cade7211a9f11a54d3c52e633911a5b8a92dcb62246341a163628c8c89fa731322644e575f3d98c4ac792d92b909d44650a4d5ba8788c748fa5623f471128da3f5398a0a2323756d95ce6220c72b036c4cb285b9043d96e8736d2e33390cb318e84ec69a8d3c8da2e46d17a488ed3e634b23f0513e2867b0b6a3a789bd3e2e8dba66afd)
(br 123
(k 7 5 10 0x384ce14f1b90a148c86d46d669923225c4663add53888b846ec653e8f2364ac2bd0e0a4749b92582d0d19106a98f88cb84834287f13b92a7c70a3e8d8f98c91b8e82bbe4a908f3098e4b712764666e2da1dbaa3)
(k 8 5 14 0x14f7ec84e938474b947ea2e0b74ccc63a1333912db2a3afd0b7272858ec96262dc0caa34981dccab72b85ba8e989949896c97bb86721d4efd9089921d4174a747492e2640cdfa670ca3a41f693057e869c941054efd04f7ea36b3909ec4c69615d0616d31131a5857419fdfaa34e87e8639ca8c538ce748953bc82bf5474b021c4f3d8ce9d7e9d24e433a75465b10553a5e5611b9aa8c0832dd3b3951c745b8a7a764245c8ba7d4650c989314e8874e6cb4b8ebf63252d052d6296396d7712b8993d9213194b5bce4a5852cf6a36e8692660b1b098db6425b420ea6a37c850df3171ba792731306b8b88dd3d39464cb21b29699a84b6a721121b4cc4bba6a5ad6950cd3b6abb4982bf5131f)))
(br 105
(br 108
(br 142
(k 6 5 9 0x47c47e97311178f8c74866339296486624bc9cc5e3eb71de3688798bf46393f2bac7978c71377e837d7673178980fa36bf6ba8711f5baa41b4f64e5465bd1f5bc5e9719)
(k 8 5 12 0x54c64a6a42429f446a421948d11b17a1921a6adc1f463a2e95236822350a28d3318f2f0933ec869b0702b8ab8fcbe861eca37d92d18f2f133ae96147cfb2183c44227175b91744e0e4ecf720e06bb2ade2f4b2ca4e44ed4b3dd3d47358c8314651f3bc0fe8b8c6bb1388b74969619088d4856e4848d888a311196c5e261265ba272d12a5194d4be2a0f72d8f88d4b626c72a6a6939bbc860f050be4388ccbc70cc4f22631514397c64a1c7cf64ec8ca3f630826d33821e6b3107f9dc640f2e14148f1fa786d4ec97a671526621e9f3523e8cc45de4443f91151d94a8a6e9cc7c2560ea69498a977446273322647e0a2ef13369131a52b2d26e12aefa194b3769e4dc55d0d05b0cd62efd))
(br 123
(k 6 5 10 0x6f0b6ab2871923a8c843c8463a3f1d97a64496321f225ef98cd0c36a43139692550c5f20b218f889a43391f216e9f251157cd0e76a310545546449374fe3311)
(br 143
(k 8 5 12 0x834b111bd8fd9da261fb4b1fa95639ecbda7689845cd2fd908fd48696b70d632859c1ca0c9490bf69e4749aa3105a18a1c154b20a90c44f6475324742f8ae610a98e9217ed945c63b39518fd50d21139518fda5d76321468bd0c72915639fa2664282d6c9caba0653d9e505bc84cd76434b83a4c12e51994f611c25a1a8ccfe6b5b84c96f2113b4848ec5e72a38c89924a1667b27c148ba0a416a62baa7c1696a383a7483842c1c77c462a4850714b8392188d760a22ea304cc8546e52629082ba8d0b054e9131df2f2261573597a14839070e13ed865ea5b9405b2162aa3978ab39448472a4299aed2e0f0596919287136e8671eca586ed26a619e6693262978b2d24a4c5e277720aa58ef998a4c152a29f059ad0c5b62a4662254d319a81ae42572ae0a17c55d0c7b18e672d9111ec37a644449dc16c26749d75fa89)
(k 8 5 15 0x1177e8e53f676242fd96c4d4f059bf626a988bc4e5a0ae243312fa8d27071fa379358c851c1d2596955153251463d94c7e872a8cf70716e7e8ef4d470be547194294d49498bf431d35a1c644169e1954f4669a12444cf60f6b31cb130fba0a54925b8394118f131a64b2d13b10f4b63a84416862bafb99851ebb330bdcd60b4383c44fe31c1f4a225683072624d43db1e86fd131227338389aa667d7e8a31f74720e978c789cce5a11e5b19c6393b09a3ccc48bc154657a1a147e87d7d8a926b0520a1eca67d83c45124154b20a7d94b7e9eca1a96a30be8287d889334c5fa8909db1e4a2875d7ec64a4965a590520aaba18a5d24a13d88bd2ca3a5e5247ed9697330230fae12fd0d4628c390fa8742c1d2715))))
(br 125
(k 8 5 12 0x3854b23a3bcf2891ca8f2dc89935083a4e929dc85ca0ef2de9a24d332d8ea74a5a361331b0a377a434d968a324c8dcb443e7652e5b4f14628c7791b26cb69a8972c04838ab07f3da8e361d47f1358dbbc4b6bb1388b648c83be9a4146495043aae26858d89f8a923e6611f3516d2a51f33a7c862210e63d2c0ff1158455aa66721839434d54b44c536261cb4d9da230f2c242883cee962829da151190ccd6e29ad913a09a5742d9416c858dc74365060c71b2dd0a4b454a6b1b48622891b241d264ce6a4cd1963a7d4715)
(br 89
(k 8 5 13 0x4f1567710e88a644998e4b5151268d1f2fd999014cc1c1067fb595f31e761fd0ea3035aa50a486021418acee1e21487cec20f153f82bbf51d44aa49690f9da7666b709296d0a24b4d113412333b4061e7b22628ce920e24e272d4e87ea641ecb6c70a92da8e3e0a99ba3ea37bcac4389da644cba490add3a11a7f0709fcde1a49d5b89d14e8942c4c96846896a86e53d9fe0f0528e2a11a8984869b0f728e52dc8d82cecb3889729053954e46cb60220c728b2d25fa0fd449bcabb0c4c3d9325389d7ec84418e116e7087b44cb5ca20c429bd3b058f854aadef1b)
(br 137
(br 81
(br 108
(k 7 5 9 0x4287b709f42dc96b862e52d8f050c788b744165625698d2d8e4b496b8443b1e2e4bc95c4666fd15f31c7ea8717a592137430a155646c4856f390f711156fd448c712d7ea7263c5e323dc7b8ce931fa57c935496c5491e7baae571d)
(k 8 5 14 0xfd4b47ea0e3f6924945b524535fa384b72196a4c7e8e598a0f3b1ca82898be5057e8ab25a1527ccdcc71f254d2e3a2a42d985fa6520a2370596857222a91f2b73bc9b9527d8e91122e7cd948bc15fa89b0c7c26317a19178290f26f4313ea972c04418935592507f49bf4ca2ad4b394c7838fd18f258c93b0fe8320a8ccdc7e8c78c96c4ed337ea6e934f89d2ba63a333b0833f8c78ccb5c211d384c79696c82a0e931f23e4b69091ba488eaa51b1f34331ca4c3e828511b4c67641455d863e1952647c8fcc44f9f24ad2666fd44c548790f20dca7c8571ba41be68615c87a4c88be48782899d567729a90a228924a2ae5b2b548909ba8a92b92cec20caf2d445c2287250ab5498e90cb49bc4632f7))
(k 7 5 11 0x1190f912d7ec850a9588a88ac864a858ca9c1f49923e43bf5f23f50790a4c8e841a15ee3f47ea55262367e88fc6cb66f1fab70c637a3d12a90834288eba52646c4765a8f449de2727d09997cb5c2e51de3be5e5063645c8ba360a225116e87722496bbc375125260a11e184ce9570cac6e8a4cb67f177e8753dd192246ea36ef1d27e8fd44a7e50c7ed2c7ec650f170a9889ef2b0b78891b77c863ad9))
(br 81
(k 8 5 13 0x16f2128e99c54728ab95aa6f71ef11147070caea67fa59331ee3f490cb6672b558b71bb3146506d904f414a99bab741889484152dd3f4374fd27a24ee4e4aaa24bf2b55c7c374466222c22dda66afd1563f96e16c318b6677ec1439505a59069d8f9830fe690b6b7119c18ef8fd2c0d24329aae2a20c3843bc7e56ab7bd7474a76445ee2434d416030f0a7d2c475563f48f828535df41a5a244b6967f8a90513a9cb9455933225cb2d80845c8ea1c7b3fd2c4ac3f60b17a38dd3f666ab6c8ef272e50890fd6c9a5521bb4177aae3e395ef43)
(k 7 5 9 0x6342a2453b948ba42d921e4b5ca25443e02e54482245b3cb954e3a4958a777d3ca5a0a23b05a393120b3920a8953c5c474f24a92b11a95828dd475d3416cd0c2ddca5263e11ea910f4292b70b95ee2a472a9c29ea98e92b475fad97485ba9c53bf453e5a2a5b2808a995c764333)))))))
(br 130
(br 129
(k 7 5 12 0xa4d7546890226929d7e81ed3afd53896a928951c5c0e93bc4b329129d7e8289de9d0ef7ea25469f07b1fae14e8a1d050d3b8a4a8d1d1329d25a4e8f64fc6c9084edae6234c6999e92fd44adc87911a391b08d2dc453e14687cae263f63e3f474ce43f63e51e727723a474a4bf63e895bb6442946125276869923ea34991b4951f2728894b9da3d3ef7)
(br 105
(br 143
(k 7 5 10 0x112ef1125188942c5c3f63a099aeb1c25a67aed8e5e099aecbdee9313252cce2ce0e484a088546c1d2624b4b09d4bcbca592f133db844bca329c3e932f7958990f65187bae87b28e1b113f5120613a890cbcfa671214995b48442c35126f14607b88a8d125f83aac18c958b896d0427683172230d44875117979946125a4d22e14126c5d0d37a344e8a7d0432a74a7a2e8d3fd0e0eb7)
(k 8 5 12 0x7ca8c49a232f8bcac16d8bcadfa1846953c888fd4462e890a742a9e1f2fd445132b55bbc9588925f419d8e52de5b131414485069e7f3ac8528242aae5a14775d743d88f559f425b435b9fe222542fa24e149c1c9794e25e9da7a560893dcfca28e99fa8f1725631e7e3a5418b835a8c43b1e5f4907b928a308763bf65e2bb2f0897ed1d5695898952144e96f4fea6494f62151b1728e484c72bcbc1bd129288d11a7f8b86590ade0ed90879d94f8688eb644c91e17c47aac720bea343cee4a264a313b92a22ab9386f12147aae0e2243e50a1c97c519434c532ef25624a325213e88586a3c722569928ddeab03ec1e1a50c1967641d0a5f5184d2429d4ca1e5ef7))
(br 117
(k 7 5 12 0x4966a1474d4945196e3bcf69d9092546c46c3c50546b786cec3bca3a9c4bd1e77a8d5619493a5e77282899ac44e5e484efa1a8d6f2d0fd518f63f65e4b49d837c5e92fd7c81f65e83a4c04d44a3cef1defd30a8d56284aea8ce94f88510a4bc9526cb429f37428fd3a4859d877a165a9d5bc5446844cf7170899be2e21e1670f29c966a1bc6590a7489a356ed9)
(br 137
(k 8 5 11 0x8387f43ceca49f243d0ab713b878429f495a9d2eab0e57492ba48b70c797d865a3bc4bc49bbe5a9525ef9a0a8c234634519de1ab79d92f146ab0a386ade5b010b73853a16e951158e93a24a9d455faf912a262fd7cdcd460c2a345c296a35bdec8a8994eb840e5a2d74aedec5b9d2a0c3547733b91b292fd3947c8ef3d8fd2ac968ab26adeba292fd8b82ce5a9521f0d0b6ab25ef9a0a8d131f0694687974844c7d4647d0f03e9edc24b51d5bcfd6647c92bf4224f23e855cfe2e7b23463cbc9f98e1da480de9395912fd0c246897d2451a5e19459c7cf7257eb852ad9)
(k 7 5 11 0x4ebf41fa892347cd3e7615fa4be62f15112d9099638a3448934e8ab09570a362a22e7b1bdb30720e41d56f71435384b56f0108370bddca22ea711a83242f76c88794eab11583adc1fd1f23f0f5ba744488f9edc2125a691f7e9ed1d089484f7075bb6566202ab27c1a62a16f2113b436c9fc24289436824f9571f1561ed6e07f3d9418fade030f24e4bc97a1c83a4a9f70bdd471b)))))
(br 124
(br 123
(k 8 5 11 0x1a644d5697c744492f225a70d0be21ab334c6f5587d1b46e9a6ab0d330acd0f0722244492c1e7641c88aa451492cce5a2b70d88886c4676d355a3c4454369a5e2cc8388ccbe3ad34983ba0e499cb1320e4663ad355a6442a1a2323ed7416e072d25a54d3bae91928669a332da3b7469c360e464a940c32b4c3ea2441c8969c3443c562241c20e274712fa289344e8e1a713207079dd749d8fe34c7f49d0e4aa3)
(br 138
(br 81
(k 8 5 12 0x8921455849a1b739da1e1268721b3b8993b57c9dc7c232a4cee270f069d1d0eef99899a4c151b9c7e769bbaca4cae2efd22e45cd613f2b25a9d830a76eafb23e47d3e3852713a3c941568bbadde25aeb7d91724e1f63eeb1de3ebed2649c559278bbac1fc3fa7cfa4dd33267478ebeec228efb45c55d7c7ec3c8b94955bbc4d5f69f95c444650a226224947eb1c7ea1a35a14434ce3bcfd4e9414493763c7e2613a2ae32931269f0853e89db08aaa871f8ca25d72f)
(k 8 5 11 0x2542767697bac2853e55c4c478fb1f6699ed0e22ed30934b89734d1e34c69a3eba7d12b778aecedf71d9084854e4f4ac958ef4b512eb97c448b897a1c43aac539261bd4b3d855d2d0b17698ab26f170ce13f3b479ac8b88955a54498546766b8ccbdd622449d1c2263f2f093ac88f99c55a3e9222444c36ba2d2d313eb2c664b3b89bf424b2109d96cbdd62148cc948b87f438872269f117d855a24771fa4e90e55c7e26b7))
(br 143
(k 8 5 15 0x5398c87065092cce26e159a5e1c21bc6544c4c3593aeb06b9bc0e2e9310e9591353aac55a2629d2b4384fe2eeb14f03053c5d131313a8733855bae5e0c744c4c86bae221668783a143961e12afd7589f22e27d0e27d2efd818a7166438539952efd899ec2744e86b499556655a64868657e886d05561dd254e84abf4e50ca9d81adc4963a49445eca657e8fd2acfa47420b749b8dd1acb69f2270d3a92513e7d10f55c3483b741f4ca0653fd1c8ba7e061fc194ff5d75bf4c21de6e994869d72f09f81c1c418ca0ca5ba6489a1e6627665233438bbf43f62645c8ba7e0f254e89d37420ca3b76070721a75cbc89a1a49cb76ec444f8eb40c89ccc4ce273b31832a4cb703d07a9332bbd321f443676eb5596d4652d3bc5592124275cb481c74ca44c932addf658bbf512a3)
(k 8 5 12 0x2dc43d264f96f1316f2504ccb56e75845e5ab769cbc4f845e26d31253287f16e43035b93c838839850a4f92d12f1965afb092cd4cb035ba1c6e92d329351f69dc744cc365e464484fb350b727e8edd0834cc360e08cd1e5ed31654f86e8b719afc0c9891e13e654eebe5265f1311322693a1bbc8190e498e1acc3dfa4ed6528eaea7e4aa308d8b84b93d5644d2f43889aac8b843626d355c451e1f423e8e4dc75c662f210da24c87aaca60fe215df17339171a68baad1f130112ab42c4da72f7e881bf511042b84877dcbc232fd8ba2221e072111d26286a250a21d034ec4d6ea7))))
(br 112
(br 151
(k 8 5 12 0x11f1fad922af708693d0a215ca968fd8f90d3954e2dc49656fd6cc4c4361e13e21d0b157b90f5047298e3950d4294196c54214c77eb6626a31fa0d6b742843a144b5cab7538a14b5ee46c9594f0f24a8d8659999db2fb13a8991f8391f2224696e484b7a6b649d10a8f854a568543bde2a45c9d0c789c544e844c5e271f11f44d8e4b48393fa4c962ed97e91322641c3596e4142a7426653a250742c545593a5254189c7e1ad3)
(br 139
(k 8 5 11 0x10b2109f83a06e52370d21e1ac87a8cae46889c0d3efd21a34c4fe26677e8d314b72c0d6ea7035bf42769614e6735d86260f693126aca546e92721086bf513136989ca5a89b944c94e468b727c9d419394b5a6fd81c7c1ec85838469611bd4b3dc6d662427f10e51a14438f6a112b51a4da7150a59eda634c9f504fa46a1e4b4ae8d3a8c944e60e27df60f6fb23e7dd3c4ce723ec5bb4e4b07a5a1c9298e4691e1b47903f8df0759d2cf6950611f4fe05f3ea7d0624a4a9fc4552522a7cf2a313f5967227e4feb7852a5499691f13f2a50a28cf231ca3a995c699073ec3fb4e7e7b92c4dfad9)
(br 136
(k 6 5 9 0x43d5685226b711b868ea20eb3126d3908fd89c7cf713e8f8a313f1b12a4fcadf64ce26d911a50c7b2349dbdda63de3715)
(k 8 5 13 0x4551f1263f442d1c49a862a24c2ad47a1c863ed31de878d94f82744ec863f075991f1537eb65571b06b4289f232a3498670ef96add4e0f64fc6db2fb08fc860e3bcd951907146484a36ece46c91e36546fd4f853a1c8fa370d10fa49b225490cce3efd5bc0c89a0e1d4a0c3d463f489a4c4c5137ec0d3e20f1946ca0c3c28df64e60721027cfc9f7e8d38690daac4d6e3f41129583accd3044a65258683299c7b0671a6b799a7448666897ec4e3e28cb347c59a071b095aad2b0f0aa9689ccfeca1ec24d3383a56b392c4db213f2508544c6cae94d0c724e7f5d86a4afd11a16eb31569521a3d93ea38d84fb952b0f65b9573f89c1c3656e1130d7e907155bba827b51c3e2a27d1b12ba2a372109f8d843d571b90b944284fa8e37152423a91334c4983696d3ea38ac95ef3b))))
(br 100
(br 136
(k 7 5 12 0x12b14669c7c154eef711e25e8da270d08bc4cce48546a789d9ec6745c435a72f2c31377bf63e08f6988f77c35ee891a645e8629c7721e3e3dc8ed54aaa25f611a1fdfaeb22e216663f4369fd46fba7827d476d069cee424741b66a9f51bec3f92f7e87f22f4f46c3e5715)
(br 139
(k 8 5 12 0x8924dfad32060fe46d0ea311b51a7dfa44c51b4e1a9d11d46c4bdfb0f5189f24a214c61358ed3c9f7ea8e07011d222474a65fa0d363bf4638c749a665e40d0d0d386ba40d6eb63849994498d24be6a8969bf4ce296928c70343444aee5dc894f89f1074f26a8981844d752f1069f75bf5471f0779289aa56434c71b23e3b92f1f69f95c954618e6b19c7d8fe558fb4fa8c495471f0a319dd6770892026523a7594ca490d97cad46937e84f93a274ee27c51cad261fc8d87badd21272b1f64ed3c8d91d7ea250b15)
(k 7 5 11 0x1a625f2143546fb09f7e8fd77c4c808ab22428e37157b89f9deab2024acbe272d22644d0d21e9351889a8d3e12a90c3c24cab90bee2a2ac9091b1311e51bee0211b77aac74b4c93897cad1321b5d69a8def3b0e90ab51c34ef69874cfcef1de44c36271f1fa808a37b84388980bf495ced2616c970ca8da4a575250db35319012bb1f7ea8d3f03)))
(k 8 5 12 0x8690d3fc5c4350b1323222642fb055bf47ec4c29f213f61e46c3dbf626a312107faec4e1a45dfad344c7c46dde2361e242135afccd3e7f23a1fc8551a25f6166ef125758877d9fc4f90f25a87bec97c6dde43c26becfea3a789513ea310f51899a3426a8df61d2908c489699fe0f1514e5188f4bc6eb4cef0b0d747f6983288b994daa72c28cd75673f898b325f5f26657e872115223f3350e2e23c99a875d90b4c2be22d76261d23cd75a6266a995dadb4c1dc1dcf32db888f2a67f29bae42dd83844bf48e88fb7642b32764be2a151a9b7566eb8788743c3c88931d7c99cec4eca38cbf606d9)))))))))
(br 81
(br 125
(br 108
(k 7 5 10 0x4ac0f73597a541fcfa0f71b3091120f1724a446e32b3ca7c19dfa46c42b765e34d1122e3d91707b9ac6e5efd4a89993719dfa58a3d8e49cdd08924e2e14d8cdc656fd1177ea749992526b337ec6d3ef31de5054d0957795244c449a45d492c31b2144b49993390b4d8e3bd3f4d0a99694134e422553777c44fa2a463c4c4392f54c6c287358d93e0b2a266b2d63c45baff)
(br 123
(k 7 5 9 0x12188c5486897a7e7613eb146e0611ec769c749788522435cbd5225644e433b4f8b14bd3b1629da4c97c642c64697cb5cae121e4664621b472660b1819b4cb198e89349c8aa1f2b13340e3b1992842bbc9292570c3c0ce8977c3496c665edb)
(br 138
(br 136
(k 8 5 13 0x8717e7f10a2087f34c742ab2d429f4968d3248474acfe6d25a7c92b257558e88722e0cb4f224c6ff13b96a361a4852924d3192d8badcfe4ac95b4cfd0897fcb526a923646de6969353cdfa256a93f426eff54cb52611c959925116d8dd24fe950976988544b1cb1a2e12b3ec5da62ac9bc5e5a25b431378e93796d844b842c6cff4f292897f8870c634a92895bbbc1f5622c6663e4ef0fe6d17e24e667d16279968ef2dc16ede89192239231f9fe369f)
(k 8 5 15 0x8b9f26dc3ca6897224fa4ebfc448f3698db4ea3c4652725d622dc79bf5274e90772a7c267072a441e969f7f9f222495c95b67f0a91f49d389419289d06326b941fec24e9b69a117a5c95f23bc27dff256d93b12e9f27611355a6b9492b1c04ea7e333b92be4a388cbfe4adb2dcb48b869ac4419fc20e7f34829a0d631716e25cfe4498c25e462249a8692988f1e5131b31bbc92b1ca08891fc5f9131b8eaa5fe17e44c74238a4bfd62c77992d13b4ae5a4ec944ebcdf225a5b95c649fd7309d9291913a897f84ea0cff47112ef6da1427e2e4b52b6d89d48c9f7f82fe1ad317e8c8953ecb44653e9d7c89f12a2551214c2766b334fbfe0e22e9d7e893a7c939fe6728e45d7e434ff5488f07d5f87d2ad305b20f331b7274fa75e693))
(br 128
(k 8 5 13 0x45c97cd44d57e40e3627c50e071b3fc749da6a639354ee062744984290e6d8e921515354fc0e2efd0c6638319e5de2ad6d12a5353eb704fcce5f350ba55933275214c86da6831a5cab42bbe5a484a92aeef275254993509f9aa747798e1127b3187f13eb79d8ef18d274d1522dc18cb74103f8ea53225de5bd36372d72bfc5fa6a6382fcd2a9868b723a0f23f35aa41fa95434f2632422dd3a9f9d9273f48c93b7e93a9f0f2a949bcc3f89d5b9de2dc96d04a61fc4eadc49bbd121398bd1c5492d5b8853f88790f49c5ec25314da189d9aa244be5b197292f1fe77a5f5740c7783fadb5749a062324cd035bd1cefc39e45ba0640cda9d29e195dea6833a4c28e7554d2ca687d535df3397cb63adb)
(br 153
(br 88
(k 8 5 12 0x1deb725643e0640dde87077b4d0ec704eda6f93f92d478f97798c46ca0ade22236444e13cd052baea7c9587f1263fa243f97cf22832f96b6c3c87f0ca92c0c289de49606889e48896e53495c95c32d4f87f3bd1b0b627cef499e44bd25708b74ed2f7c92f23db72d31b743ce562de060fa9d6d903778ef4b40ef2fa150ed363835bcc32cec35c0c930fe1fc8ca4e7636cb7496069d16f1b22244632093354656f2d4f8ef1b47989f64cac2dc9da4cfe77b4c4d6231b14da38dba786d93eb797cb4c71d2469792ba09431de939088d9fca6a7e5a4b56125a2de3a857c90f48449c740f2931075b9753e63cb5fe434a0a561fcb78ed1db6e5)
(k 7 5 11 0x10f19c1950eb711e33bbc23db62562dcd2f912f86b6e5a07f8eb2492be4195f2b70929fccadb819b47091d36ede534798f35051e144ff3b348f91c2711214b490cd5c2fd246709b73924620f5d7c9b725818f3086b6e4e435191b907709d44ae1a8c90d93984918ca4943ce46611e6652d91919527359e40db2894dba0a2533e84963adb329fd269f))
(k 8 5 14 0x83c94779034fc44429378192593927466722229f3bec61193869693a4c9cc0c819b49388f24e7f95b6d3a48c7088c912b788a7e370d29681925103375b73927311868439f4da52c9da5703ba90d16e8c8db93cec2996f032066d4e93b49c633bc445fec76994f2229f8dc7412f8d9031b685a0b861a07f7fa247f87f6d94b499399d8893e606538eb949c9d636e0624b0d3e64e21c7ca749782da75f2478c86911107b192da0c37622895b88ca365b0dd9cc0dc24ed8e25c7fa0c4f8574292b22265819fc21e3245e720fe9f10e4b97e1a612324ec8788a723e492b84889fe1a7d3688db84276794990a12570cae6e16e92be42368924b853e36c970f93e96d1f6f14311e1e62f1b283397088f6dd3c435c2465b616ceb7ccbcc72d))))))
(br 139
(br 108
(br 126
(k 8 5 14 0x933b9066925625677779e42f81acf29f418792dd12350866983d8ae4133895cd41ecce41d84d2293153ca543b90620c77428771c27943c943bd122669592517cf71f07b8ccbde61a71f035a54ee4393c3d87710f378dbbdce4e4a8c7446ec3357f9944f843cb63640e6e25481a7d0646c35a5a9db1c956991b09f958d3a2d4452e5647cf621ca5a0d3e4cc8c8f35d8e9152565e5f0d254c95e624b2f12d494f29f1edc20b31c8d38e91b1498d9ddc3251494e9254ce36255a73b739f41e60618e4569873907bf8671fe9f0334c819ae7644cd39592f27c3193eff1354f89fa8883a7e760d29f92b9e3624c8d9dc50dcea95594c9989d912d39c9631c2d3928ab0f62267659b4c4f9665bcb40f68782c96924dd251966a159439126510a1443bb850f25228b30cb3b3bd2a61)
(k 8 5 12 0x7f31c4fc6c3f98ed30d3a4a429a875c44759a7070ebaec968f2d24a495065982ec6d3e9d26e1565d48d2a612062154d8d84e9d7252564e4b49592db0824e975d13e4ad064a7903fc6e0e837088521c5f0ce2fc7c4991343b1c2cd472571f83a55a67d1de0f34f9adc23843dbcceb338acd24939de54d36360beb32363db848f8952fa22f30a6bbe364ecf6ff698889347f92a7d96c542a454bfc3f9254b5534b1fec78987927648446696532dd3b3916e1ddcf25818ab1ff19085494ee135fe57441aa4fb51275e614d2b484c729e5355208732b1cf610aa955bfda62626982ae9eff77905a1c84928a5d0d2b7fcd4a6847a9e8581859662457faa6371d))
(br 143
(br 78
(k 8 5 15 0x16e7ec4c2dcfd89ccc82966d31d23cd0dae92513e4d6ba71819614e5251fe3fc7efd0bf19533495f30325e258e7598e7368938ab4ca0a723e55d2834f92c8e964947f90d74882c8d335b8649b4f94cdfb139d9ac92a2a50cef829410ff7ea0c7f9f224af9828f91f3437e9962627c3f8fc92c8c48d66229e44c86d20a67a187738a0e063fc3f9b42660ab31054487f59ceda67b20a0d69f5f8f369cac4f8ef7c95d2bb253e49abce1a4dc30cec97a423ecd4368833b897d453ef306d4fb241b5064ec9d8771b80432db2d2d3b338fe3f32be5faeb1233a915a889a9964a324834c886a649983ea0e07352960fb1d8194949492c0e0b433886523a86cbdde08a891dc978458e903969956edb)
(br 105
(k 7 5 12 0x471f4950c78691d1e70d1b4be1d7191e475a0c8a0f386c6459c1cfab1222798ff72890b944ecceb38284adcb070952ce962ae5612b4b97c165a13c649fc649d66b167052224460b2320a88bbc9c8a988d761a21464b1ca594b7394b414beef7ea241adfe23b4b1ace53cd7e2ac4a86b06ba5a56952a4ca3f256ef338b1194648eb73a54fe276e50f641cfa156ff3ccc2952a4be93)
(br 150
(k 8 5 12 0x1b67cc943f45f9ecab7f8eb16739167071d5ce10382bf5f2891073f52b246ab7f91313eeb7387f2fc3f4feeb1d6ab7c9256da4c9292b3ad2f4e66a40cf920e9cc3632b10b73f6261f2b33bc4960ab791855c1c324b789bf6660dafd48c919e49295b2fdfa6b818710e3412b6fd09f7eb24978ab1562567f32a4dfaf9759031630d23299cbc434ee40d6f256d98448d2f21a7c8e730bf4d6273231fb130fd41c0cf63bcb720b2355907192195f2fd758ef1de7ec4c928f97e8f70307f4a855be4c93bbac86a5e92b6d2699)
(br 114
(k 6 5 7 0x1d26b1de7b20a9c8b71e4f70310d9c8b123a8928246526449f4f210d8ea24b12327491d9cc0d06db)
(br 168
(k 8 5 12 0x20c61095ac8f37c8a5bfc79be47c9624499c7f9e6ba7d17e226ab36c4a9351e67d4285ba54f34cc04979e695be66627292c4c929fedba5939494798f66da0c928929627d419255f9e6071d126496960db4493d5627299c4c759dca5d3c6dc650624b135f84c9b43f8711fcd6eb1b60da7f758b1226ba1b436b9cd683126ab3386b0ee4f8e999bcc41d259183f9ac448fdd6e726674a721d67f92b6cf30d0f34ec7e3ce1a215159a92a115325d74b08ebe5fe20c4193cf7130ef758fa39c73bbcc26722664913a3911779e51211d7f8475f26b99c4c4f9fe7c8793dc0c9b90618d9273bacfe0f7130fa11cc2eb1ce239561d6e708ec7254ca1ac75bbc5598c75a547a670ff1e64708e61229251146b0c265648c7438eb779e526fd)
(k 7 5 11 0x36c7140cef11220e4ed3388a72b18c8e977c3436e06286bf0b13e9b4efad8749e7332330398c74a190e3ae7639c5949532986024ed12fd1353bc58913153e81f98c4195719156a93be1a1eca5956454ab7590e3da4c107497c8f63e4ef75a25fa25e3bd2658ab21d2ef829f4448e78c92f3a5df0d192152ab222ef44875a0b2549bf4f363))))))
(br 138
(br 73
(k 8 5 12 0xa93fc88a4eef1234f8ab4bc406e6fd3389f2fcab09f7e92788cac48d3e7921a3192b3fc9590d989a48a67a88435fb4b2463da7d3af321a428ef4e9014c52f7983f9de790454e995d23949d0893c93b4924b2db090521ee125f0d95b6c87941778ef1de7d0dd3e3bc2551e77bf4ce3cc4ae22f94344f9de1f4fefd069224559de617e99c4a911255fa494f3869e6a20f6671de0a67f4be9687892c3cef919dc43492d85072390d1ac3fcae469f4e8954bc9f0ab479234fc9c3e64a1dc95839fc88bbe5aeb089274be41dfe0f65f1d6651132b7784e8e57e21a9590d7ebbc329255fb1c928fd77a54c20ff2b25e83b94308ca5f8872fc779fe56f927643b1c3fa0e5fa54fad3)
(br 136
(k 7 5 10 0x4ac549343287c994a63ac0fe6f1b10ad303f3294ddefd25e246f34f8bf34df21d6d31a655cce0e1ec3ca7c55be43c8855590528d25de7d11b4390f2369f4191b24a83ae84fa0ca60c627d066d9686d24a7906944843e93233cbbc9190e1de8544b4cfab11624f87ca3eba27c4fcadfa1624f9b4a924a112d319656f99688d844b4c7958832a25f2632360cb2b7ca1c34a4e08396be5d64ad378da7cfa7f)
(br 150
(k 7 5 11 0x831f420e1b2f2622552f8287f0fa7183d84a491b7f87f9f4448ff3ed260f4d08f5887f9627d3fc94958a98387916e46d3e7f21a9aaee46e4621a836da743861a36e5eb0984e22dc3fe463fdb67f21ab116e23d623ac631fedb3f99e4a770274d3317f8419dedb8690d072b4c7a4d839071f28d9b70d9791b1fe3f1fedb928ff12b6dc3436e1b2f0ff3e56325099dddff073e8ab41c3bcab6dc3497be4c285)
(br 157
(k 8 5 15 0x7d20e29962831622c441c1e364ea3c3289d13e537ea24698e91f27fa7cca4484fbfe0e23669bf4c27f25e8d8c212f6dc6e1a17e9d1e44f9f4a909db687f95897b6d358690d229c69a1b68dc351d1ac8e93e7f13ea184fc9cb7a5a743488336ac41b562450f23f87f474b16d9f5d22831b1568f24e5ba74524b186ba64a25623c97d451252c3e697774ebac1fc74a1b3541882a25563fe971b7e9dc8d941242c9808879e4ab237238691b1b6324ff0111e3e5fa36e5f0d0a98d87f6da6223c3c94391c3dd23e43f8b174a5edb869dee616792b4c4c5ca52d531b0c2325d30f192eba787cc3c6da74b7b4c978709dca91665f879e447aae561d68331c1f5067f8380fe6d3dc6d7e85)
(k 8 5 11 0xdb589f30d1e6fd28218c8716e77c35627905fa68f9868c9157334adfa1fe82905a69f477c356221ab11254adfaf91847f8894adf27d3fb4c3f47f3490da0847905a69f4778db41c35631b07f3d85f1842f9e56e43c3491e5ba243ccadb69d19236c7c8f6fd3384799d6249c838c97ecd4798a3bf656f9a89251ed2b1252de463dbaca1899c3d0d7492b92b6d3a03d7ea249d13a7b26a7992b82a7c4293583a4a2dc929fe1a4d4db2465fadd3b4124629f0d1b67f41ac63677)))))
(br 128
(br 115
(k 7 5 10 0x1e73320e4eb9421c930eb3306599cbdb6ef12f869518e8e51caa0a24faa92a24666614186d44a8ba4d623b5121b273d86b2744d53ae5818275df33135a5c149a9519dc344c6de50e0a4ee1b3910587c95b67f1374d6a21fcad90a791253683ed6e6a4d4fe9d3589ba6b5126a0bf3da64da29f4b28a4be975b929ade6fd)
(k 8 5 13 0x52d1d17e18d0d125639514fbf4c2f308f9b91d1532fa5b6c478834f9fe464a93f6961564cd349aa4b0d0b787a4f05918e549c41d0a254c2b71fa27cc242b244a8a916e9d1434cd35caff8d935275410a1a1682369350f34121eb74e8694c9355052f3eb947493346e8213ab19a89d4bc589333494d6f0d0a974a5e13ae94c6664bc214a644aa4a888e214349f5067f8dc75b73b0834d4b74e8a1c6c79aa41ade61ae4a14f42aa417db67f8da0c359e61fe36bf8e89305fd6cf2135ad8fd3a6b46c4ec4ee3a6d13a4fcd4d62a31d8db25fb03))
(br 88
(br 153
(k 7 5 11 0xff969138192d3e503aea1e6b1fe77b6c87c6c4dd2b112274f35d3594325b078d8ff6d8b0907b6a9b2122b941de7923c51632b71de3ca4c24da64189dce479c44f35d43cd61dc8343c958ee361264e49344d052b0a4ce51b3fb25b70d)
(k 8 5 13 0x46c256d39aced253e43190610f111de63a4da64ac6b3cd74758eb959372464395d4f9fe362153b3bda74d2722dc9f8d877ae8eb384939a414d0ab305bd75d2779d8e981a744ed4d9093b69b949c8d37c8d339469be67609d9cc66071d12746cfe095cecee49923464b788a7c4ad493b8eb36c257256d9dd261ec59bad1b889fc49e22ef3c83facc478b33fb6c6d86d9fe367705f5989cc648dd3db629edb1b6453b8b71fcd33b0f6758b78dc45070d29e2253e246831d7396d8d324669c46561ff39436322dc75875ace227f32472b4c34cf61d67f1d70559e460e5743f9279596524741a7b6e4b2d))
(k 8 5 13 0xb351cad9f24661e6b20ea49371cf439089f07394692ef9ac6c8ca6a384f996cac6da761d60e4edf240c41e6b3b4ae32e50f9988e93fc989fb03232d30b73b93ef30e9899f2818f939c8cc0de75d1f298c3cd639c87d0c7fcc6361f2fd95877cdd030b798c3db71d0f93b92f1931b4ac4f9f27d9692b498d31a72f2fe7646d3925e4be76324ee44d274b1a6f3ae85bc6c2de373b878219dcef112959fc4d51d3fb25b70d))))))
(br 76
(br 123
(br 109
(k 7 5 10 0x43c1848fcbe324523296851ceb1992be44e8a1a0e42101286758d87150e3e779688fc8d2f8cb948f89d9284e9ddca2747f13a4ac9cef3488fc95f305272a09e6495f229e53d316e9dc47cee2487742d05274665f0d)
(k 8 5 13 0x1fcc70952bb841c2bf17e7f898a1c951169be46383698432a248194331c1df28717e47e0a70bcc1fd2a2544ad05c247c6990724b13a3afc157a3c957e32a55f240c90c150d25e4bd92e1266f94388710333afc5f9452fe3a17f5d869c25f79cac395411cb2f708bf255e71b0bf708e10bf92be65619472a5c414e51f32570cec3e52e7090324af924b1d8ccadfe1f2d3095828978689734e3b2b1f28289517f0312e1b57ef98e8945f8b33487d3182565f2b49d75e66b12a11b72b861e2fc7c9f44163e70a56561f4bf1c27fb948c90d959418f8977f830a4d7ef931886891d05f23f061ae9ca4ac95a1f457cc641124515c5f9fe61415f206e4b5128572b84ee53ca798c979ba435f2829dddeab))
(br 128
(k 8 5 13 0x9521f0307b2748da560615999dde4229f1f9abcc968b34e891bbc614a91b4e44e984969233bdd68dd3e4305113968ff59849bcd8e2adde0f49d276fd13a25afda5b9c1ee3e5f8bf2dd3af3818ff17f033bc7e93377cbe371d25e798f344c8fc0c79ccd7e46c53e4f23055cee855b8b72cdd677c143492f174b39683f9de4b99cc240c91bbc7f36877acc49c8e3bcf63f483759dd3ae71f91b10a2dcb34ec142ddd6505663f43be9e6d33835906774eb9e1f0d1de25f1b5b85b92134a86ab0f71316e1fc9d1672da08691de7ba6c6dfe41d43464a0c0c9c96e3dc8dcee525a0b7918b7879d53a0ff411233b9852a4e44e9844e9259687f31cd2a988faddcf4f90820e5a4eadc8f84e9dc243432eb9c69419fc96c65ca0f6324eb1f4bc34891ba525225ce20c3ae3f459a9fc2e9124eadc9792d8f91b55bbe1adb)
(br 143
(br 78
(k 8 5 14 0x1230c24c4ce1ec9e13ce2f3038a0cf6ff1e6b712339c89a470523a7fccccaef07f648832331b282eb7382eadde70d24a438f61edfe1ec9197ef31fec98e91d07b8ebfdde11b3ad7ee70fec9869b4256511a67b7f8d31a6436726b10510e3dc1e831b73b9469877a08670ca7b28e194be7110ab77986995c32adc86bac389053bcca7b7383695c28adca18da1945f419edfeb306b1f4339ec475ce6d24602133a4cd61c43391cf6759dcca40cb30e2465d677418819ac9d9e6eb0d625875b9cfe6d5fbe4496ba09e3fc0d0f9a82249e7143df220c87c85ca22444df41de8921f2333accb08f324e42969310f34c66b7da7893a0923242326bf4f929de0a3248319241d3c6e8b72294f97a241dd9238cae1adb)
(br 73
(k 8 5 16 0x3f4c722649c9598de644cf36e8989e661227337ebe4429137e9ce17e7779c347f81e9dc637c9de6394b4ae063bcc71e7030c94a9563da88ef06b95c0cf308e2326b232ab3b847318632ac7af96e9210d3511d6891fe3fdde1fc75bbdf23fd8e11cc60c6771fd2a617e8ef18c3b91318c7e3adde610ef739e625c93518699c40e3a43495c0c8992377aae0a484a0c343f64244dde95738c71fb032827ecac909deab7f8ef1c44a825d0f2b3186338c0c4bc4bd1dfaeb7ccb45060a1ff070ef11d3acacce3bd2b3fc152a0ca0ae3b9dbfd8ed306b2891d4b83ea5df215c69a726b73b949a90343df21f30f4642ae563ce322ad4533c36a240c9ca564be330d4165a21a9a90544945cadb)
(br 109
(k 6 5 8 0x12121f2b0499ad7637052061ecb5cdc610e59abe632dd26a799050dd239d66115620dd6858d9cb0d)
(k 8 5 13 0x699df213e4319de2ce3669d7477877d866a1a6ef2fa5bace421dee71de1a984338ab309341de77558f52a48d037ccb49687b8d9e611b2372d9abfdde0619a9958e2063cd03bacd481cb5f2dd12b5998e4443eccdf20ee6b24ee716681bcc3883d598652971340ebaf90f37c8f395831a1c32984f61f4d75133895bbc3be0a59bfc166ef4ac4c3fe730396c747787719d666391d1ba31308f34c66a25a4147fcae62ef4a9054641a469ce6224dc73ced4f82db6423ac89ccc41a1c3287b4399c40d6599cb5f2fd04d3188e09a633bc9241ca0a46e7111514fd4ac4ea21cefd2272f1f282882c1c89cbcc35d9682168210b4177adc43d569396f053cca08ef4ab9e370d0710e287418d3144699edfe1f469a728d9adcee5))))
(k 7 5 12 0x3e4196066d2cc7983bbce1a4c5fe1f2b716e7f0e749bbc778ee2ce76ff898bf17ef317e2bb9c3f4e12bbfe062dc728ff59c4c3bc8cb9626e70e124dfe46491c95cf03879ac6497e40c937f85fc345f8db0379cac4b5c23bcd35b8bf799213bce57f8fd0ee41e428cb95cf1b2064961e19c33c3c5125e3fb261adb))))
(br 62
(br 153
(br 109
(k 8 5 12 0x4943864b0f1d25352570c348f91f879257fc5424e3e39d43979034564b190a98a8a98f8e18690f3de3226b0d455d3730e5112a97f9192330d7b84ec547bc34456932b79886bcc5061b0304eb9e3aff74845692f312b86bdc5589d73a2aff92d1c47e560caa9282e52330d7b8299c43aaa42c65ae1029cbc80c74ea1528f2028f97d12ab7f92f4940ff48cb67770ac49790d809673b10f1f87844c7d2523a29c3dcf1b08508580d363a274a098c4e94470a8279868931fe798a896c8c8f9c42390fa4d342466313a873ca1487b9e361628fa6b0d127150e78d8754ec75d2ef)
(br 121
(br 149
(k 7 5 10 0x43aa486bdc9d1fed91b28f91147e1a3654d11e44c56ee691fe638e134e1ab111b111afb64764d5110924e9ee9322a6c94d7ba5cd69f13a40ebe1ee974f8ab1ee978fbe45f919aea2a2c6221eebf2a2978184d1565f9dca897cff27c4f89f34c957ba5e3e0b66331c1d92e9f1a67eaa5b31d)
(k 8 5 13 0x31ac4485123652e1b30797aa4465258193588a7c4ee8e25c7709f38a4eba28a852764ec96062c53588be48084fb763e26a89274536ef019080d2678ca3f51232909c247e6a9d8188924a8ca75f2fd07ed44d3498a915263881aa6333b6c81dc638fbe490b1c7c8c7031a62753e3658e2033b176064644eaa31f7c8941f3111fb039289d40cf98f903156f98cd74d63f5014d6371d0758f9018e88cc6d3e3649d8893ccbc18ca6cbd1d6cb4c7e9253f65e2970769a549f90907639491274eda64ed3b191124ec7df3150938384fa263613b2f12fa3c1c4eafd064648eafc7c93b8e8b1a3f719a91fa283b9a672a4cbc3c9155f9393ba7cd613e6b25e2ad06454a4cbc9f35c644e83b93e930d34ecd4d6bfc8897b4ca89a71f0ea8c9d247cafc453b69bdc2231b8cac47c9a60ef4d70a76bb0d))
(br 115
(k 7 5 10 0xd316687a75010ab89896aa603210874953af925a465254ec0c3a90f8dbbc1c28535935968e11c251cb74b106525b24648cc3cd73b4e9071b29510eb33bda62933511947e4243dde9d36636fd12170889cbcd623b3921f19233079d90721e478d87f0ea5b0d389a726b10790907a0c6e3e4bd45247411524ed3981cd602e5)
(br 127
(k 8 5 14 0x1dc7ea269f0fd2a50e1fa878196c8084b9de260fd81c943f4e14b8d313ae892b8481bf52620274a4b2331813d12a934c54c0c931ca40ce529315a081cb138f926445257bd74495ef477c98cb73b0dd6c8875891d4e6961137ea4c49a1d2e2fc4b89d1d46ea22e181a4c2f8f75f98cd61fa54a1c49881b85ee50454c75b2632dcac23eef4b9071635d9186ca56a92d88505f44c5477b648a8951de61196026c87724b5d35c8c1a51e1124f548757287595830a4b1d5996cc61fc16321a7a9292c8c299255348ad2458a6b3b919a441b646c915888758e91f9a891dc49524a631c214d7e1ef25919deba6b4fc6c449264951e3f47bb8445447e373526aa40d250e8244e3a4d5491370b9429be4ee043386368fbde56ab)
(k 8 5 15 0x10f21e0ef0d43ddf1b10f162ef3de372f1154a863c3cef58a4ca0889a1ee57baac13a395eea8cec959de2644483a333b1199a9ca7ea226b8185f94c3be2ad98da7c3b8b620e95698611ca699df2b20634e5e8fcecc643c8189d899df477083292e34c4c2760f0322222a3853b2f11225cee3f47b911a89fa691fa446a277aecee262747bc444ed3a7bc96066b12f2b4f849647031473dc7ba5d0a34c34d2532b1d2613c632a44ebf42a61f0312f279eed32dcec24c4552e3b16e8f2b438e51cb0f12d83a271f0779790d4461e2322f8fbdd56f9)))))
(br 146
(br 109
(k 8 5 13 0x4ae76f30dd8d91b70bfc21f353f93b5488daa452ca8cb6460d31b7fa1e476067fa7873d1e33010e13b8e1276562a4a493b4b5feb10f995a768e14d91d1c536930f0e141a1eff3f896be4939279dbcc4edc2ff1c30f49c54879f23191b20a9d9a875548a926a872769e24c4990b351057382763ae70f25d4f935919210dd27a769e7f3bc7c968f98287f54887a7855a14a189d9d834c849dbe48e8794150e467f20a48e86979154165a24c8299e76e13b94321ee10b11fcee8521a48c70cbe2a0eae149e0b3b10591893c169e2c4a1c15ff2d958b15345769b2f115a1be48ec0e32f7)
(br 123
(k 8 5 13 0x2cc4fc9c4852b63b4c0d32b69aac588832771346e4247482d046e9533b8191d4145489582cb454cee56ff11558a4e22a3a9a55213f2b6c821a90ced8ed38293b17e2fe770d24e545b32b2569d9271c673038e89f2ac698752064f9ad533b88bcc2c458ce67625ef3226ab13e2c69a2aeffa0c6c1148d91b9ba7d7f3b908a91143c89311590aba612d966b104ad760b2f1261acaba4d7e9f95b84a3a8a19479afd3e25e7f8c71fb4ca29a7270a9328e1899dc828e1aec1c4e8899849d7988fd0d26274ff0e189a4cb60a91fc0cd6bf9d8a9152972061bae112a89d1d260c34579afca28959dcbc96bfc8c8750f3a3c657e4652e4b45fd14498939da5ae12dddc818d34bd0e7fd0e565845f8e13bd7469d542fcd647c9697e631dcc2416ef410c60c72730d1556f9)
(br 108
(k 7 5 11 0x40c81c9c41d0e41d8ed30a92c44ad531d4787ec0c475fab323aa98f8fd0d68eaa47e83f69869c168e20e95b4d2635b1e5e1e4454f21e48dc848f1923e1e63afd2228daa53ef3069c7dfa13eeb166d39091d20e4155f3b9074a9fe06e71661667707baecac3da5efd8992b25e1e43995bf5e6184931eca6a571b069d2e5e19e7625e55d3e7925ed395d760ee1)
(br 143
(k 8 5 13 0xd363c4c20d2381d3c27e3669c1c4985fa0e614052aab1fa19c8ac8c4989da787b5fb4e76169a1c0c2dacc9f28650cbf81a4245553411a61673917e9f4ecd63646cd32a556ff0eb2fcfe0c2771d7014a89a9faeb1fa4d4ea4d50758c6d3e2c4698ee19e0e9d59b9c4d52a0a99ad8e9e0698eaa4ea1d69f206939e45fb4d2640cd35892120a09e9f5f9c4d34ebcc54ceb20707968eb3f47ea46771e681c1c798eb1ad3e0d69f82afd3af9)
(k 8 5 12 0x41c73c8c1fe79708c793bcc91a9631c63bfc8c9c24aea29f1664aea27f3c84fbe41ce3f358739b4967f4ec4c4edfe0b72b3fc318da21493309fdf244c9dbfd8ed32467988f708fe53c1fd0621da6ff598839fcff2467726a86861435c2e74fc6c34d232229f3f9115891390858ced8e0699a64231c8ca7d2649cd358cec4f8d358c45e643486cb4a08ff90cec2cd6212e774f9fc2c5a61fec71a67b27eda9370851e76d31629d13e24d2aeb0952c5a64ebcc2fe764ec9f8993b25646ff7cc5447a0e167073f89dcd51b7f9474bc9a95227cff3b8fd4d69e4d6323f13ba794f9ac0de6043a429d9abf43584fc150d759fdcf01)))))
(br 160
(br 109
(k 8 5 10 0x80c3c1122a5ee858086510a89157618fc54879c258cf777c342761a13a4741e4ef0d3fc8e0221c21b013c92b72a4cb10d23290538a763ee913586903435c252428e3fa15130d8a92d2a5470a6c54a891f0d918e52a56112a54aa34f969fe0218c7f21e770ee384c2a8cb42250a4050da8c0c39444aa60286cedee4143fc343093a40dba1fe2a651622c5de21f051ca8aa1a7bcecfe7708590887caeba2433b2775d319ba0b75d8a83f9de8586a263f1b)
(br 143
(k 8 5 13 0xc71a6ef26a77a1c639113ba4c4e921938f777a7c3dd131077bb4d2a25cf72241dd131377aac195de4e41c67303027afcf6d3a5882a2b1304f2d888c550544b4e760e231cd44bbbc4ea0e274ea2a5bb7105b9a889698e50fe31cd44ab4ceb0520a34e2a9083dd0cd372cee364447ba42e51d31d03db94e212f1b1130317e818b0c1e5a759a9df059591b34c958896e91b48d218aaa48da4695854c44870f221442b76367744bbd56ff13544d3e13b44b4d664b4d377887c8c93bbe3a3bc75a74919d72d21e548ada25df1b139598b383b4e1a274a5b4c4f89f838753bc6dcae725a7ba26585d616c86935435572326a72c0e0e455131126713b86bde22f9)
(br 123
(k 7 5 10 0x44489b8474a02869113860e3a50d699152428ab8437646f989cec9388acdd074bc83ac29f7088ea4313153017fc6c1c2e5434ef8d8375f307918d32768ab8488be626ab01d636e5968439d2a98e93b3945491b72cb5c24b50d4bdf218ed310fa1bfc7c8eeab10f7c872c6c8dc0dc23e5a6873be0b2b)
(k 8 5 11 0x30ce5073fc90c74889d208570a0f1b2fc14759de46cef73842c6dc20f2ef236e1aec34888ef2461d313a5854d0e360c624e42ef0c6a995bfe3a4bc81c6c25d3e27dd65346396dfe18ed313eeb18e7583c84a283cb8490a56d3ae92b0b33f8c739da70796a560ad90ef868e53bd563bd352371d07f9682a6db3b0ea918a61fe0f2d8db95fe1d7351d70d246e5096c8dca4be1aa90969ca7b91bbdcf011fe3e5de1fe44bbda63bcf9758d358432bbcb093af913a23d472766b70c362625eeb24e49dd691d262248472aac5493e1568969bfc89b860e4d4e520e1dc77a161ae12262a427cff077292d5266a29f4912da79fca5a6b6f77bfe3715))))
(br 109
(k 8 5 11 0xe94748ca3aff25a8d87f428e73cc9dc6e9a3bc7f74c34878475533b1de828a9a6cb6364bc2263aa925eefad84b646eb12174c0c1131d54c6e8e41482a3aa69e4828a9a6cb48ea6ae93fc0496a1e1e697d561a3a52d25e9d25a4eb747f9d2e59a855bfc4050349c7ef31ca43d3ae98e81e64e891c43aa4e40465749fe0b1f12d535fe0839091f77828ab405034dc3fcec81a76458e854a1b1924e9b88f9dc75e610b190ab779cb012570d23a50e323960286a3e5ef7)
(br 121
(br 143
(k 7 5 11 0x223152b2fd41488854abb118a9752a4d97e869d260a12af712a34e0a7ed163b2b1fa828a89715fcac3dce63b03222152ab4389c88e87588d34e8610f75fa1446cf74391b4f91c456b2fd1ee2a3458eab2a912b2757ed31fc345493e58c87338a91fa1acb32a63b7505b598e75499cd3449513745993e7134d3b35)
(k 8 5 11 0x103167111a70525e2384be931b70c342a68e88a0a4444dc2ddc6232b2ba5484ed8f47a6c65fa2df192ba698650434788f1f96d532b8eb649b9192771d818fd09f13a4beae276063fadc766a0d2a93f61b012329d927a483a4ee9f05769a6b9dcbe1a23b3b10a8692f339a689069476769d9a8fd4447e9a70515269b6434e5f472226c8c758888c757e1526923658c44d94f90c436ae12ad9338d32793b18f1d5f888afd3e6b95c549d9052031d818a94149d8819b4c24ac742a45faba1a4bf54d4677159591b4ad1d0d39da228f256369372a32b1523bcee3a15269c751e22a4e5a73b978fe1af7))
(br 115
(k 6 5 8 0x9dc84969d674c3490893c0dfa0ff77b4c2a633038eb6426afd1fb0d7593b2764ecd6272e5becd49dc760701152a583ac444ebf5d627689089a5844bf676b325da71f)
(k 8 5 13 0x206770caef18e77cbc47e0646cfe276f7698652072b77a1c4e824683759d43c98e4e1e5de9f0889ddde8f91b11eeb1d6ef8081a52ad37baac4ee0e1ba9f8191b43c4165a48d1b88bbe2a27c3d93f0720efd24277c55b2152a8c6c46c82a772b97aadeee109dc64e90ff118193b69883a0c43b4e3612b88bf42743ca7e57050fd50e571d18e27683b1c1ae5eef3db4c152873f86bb7890a0e83152d3a3c6db22ac9ba5f4b25f3b0d98cc8c82911589477287f2934d4bddf1b8a84bd527283ad35df1b8093b243030e5808dd8cc6c9692d6e92da692f21f4382951365038ecadee18e2cd2f9d863b4dfb211ca395a639455b4c921cb611ca63b4ceb2d0fd454dd8dc4431e961cb2f918b88dda5ce60652d2d15f599575195c74918e950c58ce606394455fad39d8d355cd63eff)))))))
(br 146
(br 41
(br 109
(k 7 5 11 0x48d1d3fd3c4d63a428feff0ff8d88ecc6070f2a2a786ec6c8db85fe233031ce70bfe66b10875b9521ff478c81e646e70a0a7496a164646ceb26a4386d0cb354ec8e074f10a216ae4cdceff28246ea65069e39e0b0f3fc0448e5e09da4c8e1e12d70c6c0b1a1c6d3b36c65ff15)
(k 8 5 12 0x41c73c8c839fed32820b6e1958959fc7fb1cf218c7fb1da7131ce21d660ff5d0e73f9b441e1b2d4fc6c8191340e5a1f31340cd64b47cc4c96c0c899137f90334e9f5d9d83e65a9f0874b8d670bfe5641c4fbfe373311b8392d34d1b7f907868879d66d0f97f92b2572d1ff1b4f9dc549f23e5fe853f8ff0ff33a763e47cbf4d31312f0ef2d7cbad271510f4290d5585b967050a8d4e1e91966e77590520b0d8d89acec9ac8c4d5d607f86cb676e781c0481853d0eb331c8da7e0a31c54cbc18e797ec1dc246c82bf4b325a3f4709d6369f73b6421e061d6460ff03207234f9131d70140cafacc49e262dc696c91b80a7e0a0d72b16e6d2028190ab30838d899cd499cac3fc6eba9f7f8d341c1fcee4ed4349d27131134f8ff27e5657d132272b43837449bf6274720e69d7677331a612ba4d7c9586b33cee2675c55f29d))
(br 109
(k 8 5 11 0xf312639cfeff079498ffa383c9dc31a3e3610379c743fe5690be421e1eb74eccc464ab232ff968eb4b53b86879cac43a1eb74ec543b91d0873ba756e4d436935828ff1ff1db09dc414ee328f34f3f91d8cc042752625a933f88712ae75b87fcb43e56e9d28e4cdfe2549387c745b9239693b053b8950fe20343439944756e324fe2832d588b721d3a77a7c7c95a821f277828474498e63e77095a7d26719386ed1c9cd0c53e3b0325e099a1ebf477ccb6320858d8979de1edd2328aa0b2d708dd43490d0c375f28291c4a919329196ec8c4991d8fc3cfef7)
(br 124
(k 8 5 12 0x27d0f1310eb71262149335b4c83907918ff1666569cb44ac49d75a63fd0740e5a0b624d3e699d44f90a4bc32a7d26f316e50c9e0cf139d92d34e56874eccc4ad2f498bf868fd095a14ff3b12f276ff7ea4da62ac5887b3b2fd2323255bae5a10b5f2baa3cec9dbac166d32fe76ff28e9dbcd3b151279d8dd12713ab883d2d0e3764620e93b18eb12381c1e5a266930937992327733899d6771232debb072fd3b1f17e19479afd3e0e1a389569a4c48e8a93a870309510e70ace8e3fe472d958d312d709a6bb87fcb4dda1cac24ebb070aba2b552d83d12c07a8f31870a7cbe933a927226e13b91f3fafe7610e384ee3f1154664696d146e90a3ba4e69ced56f7)
(br 129
(k 7 5 12 0x15f09d26b01a7cec2766b230389ad3a1fd312968716e1fc6b5065a2dd3b3b8083fa373511b9abf5b2e724e5b8fd648dd17e2dd3b010951d677063429ad7f1f0a8a4e3e6cd766a24e9d3dc7baba8f0b7a7def2b095808951ee3e2ba5b47d3e3af32761c4d625c6b2dd620d74912e5fc6e3e2824509795a331d7bbfc524714e89f46d7e2dc328873b92afd6c8f30957fd0def05)
(br 134
(k 7 5 11 0x23f0f10769c8c4e8772db2d0933b9fc8fc3e4e14f97c1c2fe76f769c149d8ee8390f99897afc49c1c91c3e2ae11c23dd2a13afd384ee4e65627413f1f7ec04f723e709b57e17e7e8fd3bcec1e52a4f8ee25e8f27e0e1a73b5fa4c1d5a71faebcc8391b3b9073f89f12b0712abf0933889da47413f9de3e0f6f320a5f9fe02e7)
(k 8 5 13 0x5b9dcbb2d07f9dd2670bf434dee126fd7092d7f849e3af7524d979cac3cd3a384eb2760a4cc46d9246e66808cc8d870bce6e6b44dfa2031d16e8f933ae87ea4d1f75a7447e0a4ccd97ec6e6a13b0523a476ef3312d70c54386764165af70fd70825636fd79b66569f038822c8ceeff077739437fcec3fceb3b9012fbcd0a474fd1fd2a19432c1d2b08797cf22c4d9329ec6c8ff4068e3ce3f1b43acc43e3a12641e76dd20e4ec97c4db2fd7084ab4c699136cbf60a48d2b1a68a96221c5748add7bcedfe2421a73bb69358089f226870e5b2fd2323de761fb356cc75e6c7))))))
(br 126
(k 8 5 12 0x4844facc0cd3e9dc0c8190f366a64353e43c3fa1e5712181a269f9d92113b0d97b8481a924ee4227d3a293218a89f36459b7498a2a9570881d2c8d98c4ad032da1c90aae3a27c54e3f2123e46dde59b74878ef0e13ba75ba41c8da7655c7d2b499abfc968e135880a5451602989967613b8faccef6984e84ec1e6a9f3be36e713a4d4d257545978bf2b280d44498a3c86ee9d11f439b60648486a57152437111d26b4933a248e97e25f1506797c36c65de36774a890a36e14744ea37150d93c95112132ced264ec71478ec514a8a4e3a365499acad3ef306b33816e56872ae5a2ac89855bfd2b33d4443cb5261de930671fe764bcff3bd26d38a8dd1a60ee8924cb6e122a98bcc194da11f9699495d0c7fa770f2da1d3af9)
(br 134
(k 8 5 11 0xd346c46e6a69ce48d8d30c769d060f2316238895a1cab428214b191a1c9f8d85889d389dc8d9568597b842aca4a76265247b85f44a1418e77a4ce35d6983b96c97b4c7b90f42aae0ef927621e069884ec0e6a4648cbdc4986342949455413cbbe5e3bcb147c276473504eb849d93b87d04ee4ed2f8f9c48c84ea1e6b39080c750e11d0f2ac6307155a3e5e858db6c6d8ce48e3625d1b25623f2b8db6ce2077498ec224ee24d8e24d3e6b1ee19c27e3e4ea4df27116236c9ac6e2a2fc7ba6b030978e9f31f9598e3212624d3a7105b9797e857089717c9da3c9aafc8d90753eb62aca5c754f35cbc95a1da6f3)
(br 110
(k 7 5 9 0x41d0f21e43e73031de21566156854d63aff0e23fc8ecacc6f310a4d63a2144863a2766b398188dcd43ac761edb0275271397847c65e61ee4e86744cec9093ba293a277071d4f32ea4ec250c4bd073190755cb483a748791f79847cc72d83bdd0af9)
(k 8 5 13 0xe31b1c22cc4be36ef7f898935b0bfdb60fe9abfd2a36c36e5eef7ccb4708f92591e13e79be5262cc1149adb3e50a9d0ff439b63e4db558639b70f09d738f706d8ca77316dc0c6990e287316d898b6d56ff9c87fa32f91de2769d7cc4c2adfe27632c4c4ec65f2d30ff3de022029d18ddedb978d90b64290e0ef42c0442b64c771242ab1354fb247f85ba1c75809011eeab969319db6c27db2286ef87b9e360db8fbfc9a91b5bc0436c6dc7dfe36c4e9b335809312627181d3c4292e0e7388ec12ef9389ae071923e365fe0774ba141269d3dcb61f2a2bdd2e7181cade71d)))))))))
(br 105
(br 83
(br 121
(k 7 5 11 0x2342333397bec39c4ae2315222f7478fb21ae7978fd4953a4ac8a91595d3c1acfb8ca2b2f11d10e8ac347da0e5eb1097c363210e35d5e56f74284851e243198fc6c474256418ebdd1e2641952b468fe3e6b819b45883c9bc1e4deeb4981150b2b12542d3c4288ec9ca61b4858c9152231d95a3c214939294f21a21b19429146dc98d912665ad88510d428fd49090c16c2d995cbcd6c7)
(br 115
(k 7 5 11 0x4ec4c35c14b702dc14998fa671b04f3e8fd09593ce28d20a5ba24de47ce91d6994189fc5c41c7c234a6e90531bd1a41adcf22270510e4adfa41481a564acdefd9ab6488a4a27ea1c5dfb330fd8290643444c156f1f42acc4ac8baac8bb966614f4396e91b660620c7f214e92568da1c4388f95aac1572f08555c6dde8184969e95a162ed90839086b10a4b2addf1f7e88510a5bc661a6d)
(br 91
(k 7 5 13 0x112b7bec3ca06e510a8290d0857c9254360b2711a234f220a5899d0b1737832c14b588cc36a7173f83f47988858cb60a55a244847e93388a25d67f1b2464eb3fcfc486224762e2c54982c7e2610d9f85b91c6e06b3232214469fdd6232d981919222929fc9088698df649442a7f1d436273307f908509fd197d8ab2334989c55f26d)
(k 8 5 13 0x1332b63a4c97a3e24cf2ab18e31e5e1f4448449c5de7955c448892b8a92581877a3e1b232062074f7491540c11263779152258e690ce63a4dfb171ca11591bdcb392881b1e2247c95c5c8f8934ae2ec77eb847492d8aa3e1947e83cc44eb2b11a1fa713caac3a62a2663ee531885257150ded917c8f8e9215b3250d9a793217d2521d0b230d97492542aad66256f712f95ac4929331713248d2f2648f206978d93de4a3195a4d8f05050c762613a8ec65f631dee12f95836a1556f71ba468fe24d8e3dc1577b96e467da1c456264ac2167f237baacda8f9282ad1e6318e43a2e7f0ab898ab7b8872267ba2aab479b43ed0e45c43bec558a0cae1b13998495632b2567dc762a13310f3f434daab7ba162212b10b2f55c4c868ef5993a29290bacff171569784bd0aab89882cac9ba0aeb8bc55faf9))))
(br 73
(br 99
(br 146
(k 8 5 12 0x1ac8f83d985fefd2641ec8d20b2f378612673b7fbcc365159093fa5879a3d2f22e4bde6453acd61e4799526b3aeba1b339047bcdb28a9ee8719135116965c4f22071f12f79c56b62763ccf6612b67f0e247cf679ae87ba3c8ebcc1335b8fa2a22f15799ee86bf20611a4cc15ee1ef1506b42ac427f3b7b86f6cc743dc8eb660b2f79cac8a88fc8eba2bb1f11ef30c237c5f161e6eb1fe0fe650f2610b170a0a570fa0fac9ae91e463ce2a38448d2f3ebcdb27bad888c54b148c2c4fe8ac5c7b9056ccbe5707)
(k 8 5 13 0x1434346ccac95895375b28a8f91f2296e18fc8c4851508a853dbfcfb071fe435d63ae0e25435858d24f9429f426a6b5f8a69748f3e8793e48ccbc4be2a8d37c34262bf464d60df0d446571d79ccc88a624744ac165606595c7483a82e112e4abfc3e92a44491c1c4be7697aec163e9907cb750d10d455d66f2643ae3e4fd1f919ee221ec4b4829bb3b3dbfceb12a5fa562fd2b42c541edfed97e90d12f958a91bc37cae3ad9097cacce25f2b2e623a6f95afd0b157981c49596d044e6e6e10f20eceb05065378953fb643fc541fe2b6b162434f245442b64de2fc670e21e495649fc972b23e20a851927f8abae0f17))
(k 8 5 11 0xc9229bc3a682791b21fe71338991f71911f4cc165e970b12fdd245cab1f647cfa3ed62e1099afdf6ff83b948c88ea666b7b892a763ee2a8f3f8830618c843bee0e8517e17e71838f3157073781fe32dd0ca55861546571d4cbdc3fdfa1bc46c945fbede7154bbe411d82a3dee3f4588f70512590be60e1ef0522a8f9d87e9f67b8b8453646b0de8a9ecf2951ce0f949656f3358738d679758ff08ebfe423665ef37d833bfc8f8712fc1c868dd798ff1ff111ba3e52f99890c7e2ef38c888be447e1a375f2444a1a2f1f8ebce5622470c349092186bdc3861b15839bd56a9))
(br 108
(br 91
(k 7 5 11 0x4653505d8cc741fd3f2ea4683c9425aaea263e113214560e2228ec4c43c1e6620c194533fa749fa328191b83a1e4a0de870999bdfa890de9d23e3791d82a1424b5d7e91b1fa898889d0929e4288de654eac4a7c760a7f8bacc4191d43883ccc8911914b8cb75fe6b11d3a94c3763614d6ebfcd6838b88d47421e4246e2e6ec1cdea9)
(br 85
(k 7 5 9 0x485115488ea141e5131177bfc3a48559c144d5fa3f566256fd152ff1fe0eaa979d74df3307e9e6560be8720a855982571d88bcd53251fe24a1be0a8759905112fd4a82331d4450ef35483bcd6871fa829bd0b17)
(br 89
(k 7 5 11 0x41c83814c629d929ec3e89aa149d85341e4a7b4ec5c3e8f242a1c0899d95e2e20f2324a0fb258a87f0fe89888254fe12a7f9cc1c378894e44a9133b112613fc4dfb173db84758be1fa83a14fa2148fbf50737905266fd14f8b9ad0e20e1126f3c91f4950b052762333f92a0e2244ee4a790a7c96966b8b882cec2247793cdf4b8fbf4f6e7)
(k 8 5 11 0x3dcbc3da5e2547b3e86b1f435bed1a1ec9524a8ccbdfa4960a21d05207310819ae97190f70c26f9286f35cae3af3103299fa243190a929c95e61154a8952164af3958235054abcdd620e18f136ebfc469fa21d5211f154abcdf624a2a63ef311f79bac2a5fe0d2a979bed060da74c8c298549bd1e195faff07d7e92581895ba4fd4ab9c8f91f8aa3245463c46560fa5d152eb15248cf32b928a94642364e9f93f23c55f6f3358fb1f43ec1447c82c95fa4d444e4b1d36c0c276fb8888cbf5ceef13b7fa0e0dd7faa307a090722af37d8e123a3f5c24be86f392b1cf697))))
(br 123
(k 8 5 12 0x16c25af9958f935a5c1f26d224b62151135830a6442cac819acfb4b874cad6687042c0cf9478b312e59a644cd7e8f52cd6ff025f154767622b3b2164a612d911358610618189292b4298481a76765b132889ac0d26f5483f7c81fc0e960f249103929b44a96e76835f81b53a8307930cac4948ac464281821533035f89fc744fcda992671f959ad2ef30da4788723c439d489378a10614a9126f3c88d04391ef999c44378a892b1f7983ec564269132968839f63e614b863166871f22243ac75526f00fcde637cd14379665b13f0df0d88a4a838ff5986f0eb1d11e2554ccc0fb338892b3e5e64ad078a83786f83ccc358610fa6b99bce1a1047c8f9ab9848d929b50aab)
(br 138
(br 63
(br 91
(k 8 5 12 0x10d8fc4c7292a70a230720e41e2244df23f490859bf4d6ff1497ebe4c33320e7f9072861b4955265a162a129bfc83c45660a19ecc2ff27e21dfa2fc87a4c4df32527624aff4a8e54444b68e23a44cce22f931bec928bf445f624afba18889ac7e112eb3ecc62374f041cb637070bf4283f96a7621c5fa14c6fb72850cec92a426114f292969863707222495f2444d21ac53e765346bad661f21f3257da852b17)
(k 8 5 13 0x4ae4af9044be622fb0951421de7594c77c6d0a4798c4a913929ed2e1f2ef59c8c1c4ef042a1ce58d9ac4388f31bec88a0e24307243117d8c708f8cc4d21929ed2e276f911fa7c74a0c1c3f4de3594f21c9da4aa0c4c5267652444d04fb058da1444882a26228387c94c9d20e7c86d30c4d21929ed66ff075be54210ea128307388893e47f8894ae223ac7fc6e0e6f12b9d83eac66a7c8f909a8d31c140831ba7a56874286926a8508d75b25d2444a5a22f91fa47e2244642ff262142e1a58a11429690637073d8428f6e13ed7f17))
(br 78
(k 7 5 10 0x92cfcf3369ec418e53dc7c850ff478f325e3e11e4cd3f13b99c75e6a942afc91899aa65a1f3251e63e64a4f1ca3e64b3f2d87cc941f6a92da150e1f641e2ee53dadc215fe1624ee42ff1497f96e41e4341090a333b7fc947f9fa09b1f90c5cf6b3)
(k 8 5 12 0x1112228716620eb3418f31f41f56711439e48c9ca0be530ff3e64a8ba856646483b94bf119415fe06f31c1e2eb3419070c63fcd66d23a1053ed2499c35e6c712d3ee3241cfb72adc3fcda45c6118e7da383e88dd3e2eef2228dbfcd61def90a6ff0ff8dc1e66b343a14142f9928439bdd20f21ac35be64a8d0f3aa8de276ff0d67cbcdf653496be64a6d20e7c94918f253ede70d4289501b4c2f37c8532158f2506d4edfe4ede6fb3da5c438e5558434f66f5983e427bfd1e23cf91e70d3896c2fd1e11795aac6399d0e11af32563e9f68f2dc455220a4168206f63ac47ec15558bacc1be1a1bd523f46f5f86f59a0c1acde09e5b394f35f837aa56e8f166105436363e5fa4f2667e9413f4f343378f92666b47aad0a89)))
(br 143
(br 78
(k 7 5 10 0x3f50a2dbfc3e89dc746f54bcc3ae561cae78d81764aa979854bcc8393254b9d0610738a652108ec0ce54c8f3929b4f69703fc5cf6b71210b70706b5891b4960a8520e1ad0782adcde276ff1057ea0ee74191944c16dfb210acc5dfa16e2620f4121a24a4f7ecee42e720e4c8b70b786c1e8241c2fbf47f4ee2ee11fa3f91b3f512839070cafd3e9234cc14f6b3)
(k 8 5 12 0x21a72a14990a9709119dc5c21a82a14de1d7171fa4150aff3f888911738e14462f0d1320fe2968577cee2efd0b63f62e264504b67e9bd0a0fd9dc5cff053dacc3c86f54837a14115baa935846c14e71ac34accfe09a42c143f90d3f482d2d67173dadc434fd3c8868a096e0ab312f3bdfa3f470a0b575761a7905b838b786aa4deab22e4a875c1c4b50d449bc82837cedfe3ae2e8303ea260a4147fc941127f37c5e2224b0520b1708d82c6e0e7b59885073ced17415666f22e05b82accde112369bcf27b02161a8920a416370759883b9d2a41c41d059686b4163a95309fd6e0c6851e6639ec4288535895243253d9bd2eb1))
(br 88
(br 153
(k 8 5 10 0x4b483bfc9518e748435e66b20e7fb950a8722e7f883c3483883c362e633f889a7f2b1ff1b0ff8dc1d0e13b869fce774acc7f8ff778ff12f43bedf241c6b20e7d88dcbcd687868869bdd20fb2226b639117cc74418bf8887dcbc7d8d6c742c35e6970fb41dca11a6b394319cafb0c6599bd0a0e5509e47c907728b31671b2f8fb234d6854388906b7facc0b6a122eb37f8fb1117d98d177cc747f9f639cfb83b94428857c86d2beb388c34feb7)
(k 8 5 13 0x105237070e58e896d9e0b4111a3e90e2573546d0737a3b171fe1ff4931e0b2506d438919bc5060a8e84ec1693173fba483882bfe823a47c88dc44fedd25a7c8749113a4de7f9dc162e1fd1923246622ff088a34ff07929ec374639e46d3d9052368e87fc6cd6e542888be506bf1ca1ed2a1ec25a63429132262fde73b3dbe43589d9edfe79b1e4a134369ac7298eff276639250dd9dc45f27b3cdf69720640d0e10521cdeb3394f24944969eb3206465f31d07b1adf6e54291310a4a9cb07088c1d6641c9fc4df3250b318e0e41429905b9c1c3291d5086530c0cf6444d610b0575c5c8b84490e53e6f2d7c8819258bbe435b94da2071d4abecfeb7))
(k 6 5 8 0x3cc837cb9c73aa48b88ba163a215ca21c7f88720e1b3b79afc10ea94287f395ce0ff43aa43f5ce7cd9c21d5221c43b94c33f2dadc485fe41dce08bc1df23f50720f217f9bc45df229adcfeb3))))))))
(br 99
(br 109
(br 121
(k 8 5 12 0x23a2671d9a80d71781c75530123a2468ec0e020bf9988d35a1411b3f7d933589250899fbecd73b8a90511b0311d449252846d30db5150b66b7ba3c3c88eccc4de027bc96063da7c4688d8e923474358f68d3c9420828d1c28e8ff469ed0aa71ee232854692549c8aa360a11946a3c1eea2bf1334053e4e57e79868f74353b1192e98c2e84fc65ee8d0b64ee5640423e6e6b8c880c657e8520652d038baa63a93)
(k 8 5 12 0x499d489a066308c96e464362e4fe262470d4289f8bf8698c9f8a3cb61a7f99ac4818b64cc8ec0d7e3e8a140cda8c91d40c4fe3a4356216cf72314281c5cfe40c81afd53011613ae461f6a78992f21e324a71307c9fc8d8c844cfb3eac57e63428a89f31343cee27ebf45d0f49c543ba322845b2467712f4ce5a81c64c612f8aa0a87cac979038ec6526f70773f9191213fa9df20bf2467f86c04f617f1f3dc8f9ec8f87b5fbe41f2633ea152645cf708fbfcf6a719225b0d5fa4e5e99))
(br 89
(br 121
(k 7 5 10 0xd911ab19287bc8d0e1acf73f0932d9314ec4567695d7c4996cd62346d05b908fd2360a36954809e4f6ff0a7a788512687a891713947697251d6a10f6ff1274854f57808829a48284ae97177e9ec95aa31d08712a7b7e91721e3a256fd82d3db26f)
(k 8 5 13 0x2329329c1edfe6d06c963194391522a9999cde2266f4ec0a70d4cd1537c5dd60df0d2341a5263788d3cb2424cb6ff95824c75bbe3e7ba153223f0f14e385b3030e16c83ca361e474829e453a351f7fcacf7111327c889c952622670c962a6c8338f71f112958a599c32a263f1323a23a6127675a266e4762a40e02c907f07f3299d434b526544611d7192421ed0e899ba2af98b882a9c25642a9c7e40d053d96c9d92542c55fefd1329992b7f94f014f96c54dec975c5c8aa56ff3f91f1c247e0b2529619e1e3643f8e27d0618fa2b252dcec42867878e5414f73646c91546c94b72b096c562e4060aeb4988fa2a58b844cc144cbfc24b6f708a8ac62b1722f030938ff05808224f27f0f2e5133058fc8cf707))
(br 73
(br 121
(br 134
(k 7 5 9 0x70afc226b606b8cac5d73325e0f6bf7e86954c049989593f337092524aa93f6022fc2fd0b170b18395995dac2345b4799e2b3f13e22efd808f94e50e49454c06260ce8d0f29f588991f43d88ba027b2aa14429fa214fd9c9e57f5112b1a6a20df2b428b2ccc99cae324bc95c9552f7)
(k 8 5 11 0x1f2f710e49444df23db867e97125978851f67e1bc6b11935a14ce19c53a15ee8d1b2454fa28f25090b664b4d938339432b0a7a3c951b0516b92897c4ca4c944959285a88235c32511992a14ce4bc7b0ce6b2324c519a8a0a792a21e63211397d4657170f2828794153e97c95b215b8bcd475a848189f13e3dc5e6b2580bf42fcf65488d08d9587b5fa148baa49d8d9959175490e7e0b6fd0b61151b2b1011b351229f3190ff12b6d928892352b8baa4ce4acf91f295a349586ccae4aa97b89511b39046d2cd6234f63f642a70d64adb31711a258d60c62151a6b9ccccf31d))
(k 8 5 11 0x3dc4edeef90f7958953da642667613e478dd7fccc4154ed995c448b97e4edee22f21132f7708265638fc8c133518fb861b070f60a182cac254f699a387b1210cf0595a9d257f83cafc8c99c7b8b847cac83c5c89867829198bbfdb2133470cf1780bf48ba7629d0a22f2b8a90145e0e12d92c04162318b92f44cde45d1b152222572f4562efd64845e3e1331f08d8bac61b1123e4662b252a21ac56e7e19499496766713210d9b99e2f1322f2f8fbf5f2eb))
(k 7 5 12 0x53a34ef0a791c351541c8a90382892c0492c5646c911211781bf63e47c1f66588c8e2af911a2361a02150f1722325a888f24a9724a42b843ea367eb18a83abec8e91724a1e62e6b7ec0e0224a9711a3387ea2492a5cf26b06f0de8fac91d23b253c8fd0ba48686414e13ec952e436c8854343f50a3251d435635107fac51a2350a6702fa361a3f50d13f03808449952508da5c75216c9e54ef3))))
(br 75
(br 85
(br 108
(k 6 5 8 0x1254b40df11969057e91b2b0f3368f37d836bdc36a1cdea90f68787b2468e9b54e48d2b27edd7d87bb743ca9dd23edfaef)
(br 123
(k 8 5 13 0x29c70a33210ff33d524765611988b3e1b330a918e66499198886d1ca49985c2fb23607f0d889414546149472c1d11708e514e1851947cfc4665b2b7f87723c46666869192830d26c443789db74c3077cc4c779117c90f3e50a1f32f8f8f904cd4f517cc46323a6564449520ef94060a46ce98a898a563e60f410fa184853ba65ca46421ecf54cac8ca824568af992c8c2664364b213b84ae671911d959211c2359b67ef90ba958e130a544652b4fc9399aa63e27ea908d24c4649399aa6a30d22a9284f998999fbe622f3)
(br 103
(k 7 5 12 0x1d23a49991c3c1271f8891b8291907d74a3646eb12f3192721b4122b2f415d64050d1218eacaa89518ac443c9d63bba64648414ee9a898ca890d7488ecee43238dbbc0e2fb26a023ecd646c8ac65fa1f6790de1bcda4351145488bece28f9090f1c48d8f26f0739c63608ac44e78d94e6621e8894e467d74aa40c21864b1b06192c8cee494fb222486373348c3be4622b1d37ba65695)
(k 8 5 13 0x44c21f4f77c8c908ef8d877c6d1f8e887d3d1372bfc24287d3e4689c14e72a292a32255cef30f21fa3f5053893341532f91e6496c61e72175879c843e65b2f99c34c244ceb1213ad32ef083984e235be4c61d7070777992d83ccc69549053f4798f37e9e425f05759f6ef21e7db947f823e5d929dde6a98083bcfd29a147e9ca7924ae911a19cf210d95bcc7994ca0c1c92a3a41dfe7938aa40f3869c486ba66607091f79c34f2671e6e9929de2a930b1a15e61fa8527f153ce4254c515498acac5950d4284f8aa3f3f89888bec8688d4551f33c4cc647c691d221a3e71121749fa790f24065f2723e545ff1b0f27c92323701298f90e78094c8ac8e42236ff47e266d7786d414e720a74c55caa7))))
(br 73
(br 125
(k 7 5 11 0x42c44fd0ff83b94428f39989fbce2af910f3c8793589092f4ec74e213a7910e0cb3b3ccfde6a90bf8e8889965e242cf708f90e57bb860e1157ccece13d88a88acd489bf507418e126efd3d96c56413a5d90c760214d4e96e2b2711109abf57f159f86b0f3212fc243278eced3a0f23650d9a92b445fb3f1fe32906234d69d2eccde69f)
(br 117
(k 8 5 12 0x88a6647c92c14829337ebbc779117e92579a0a2346f037c8ea254666791de8fa0a79a75d30d3b83cbcc86ba495d048691a48486a56e94ec9552cf0fa41486a0a7d748e711a3ec160e43495a324adfa869e43292186a744665e0fd7cc64454f20833b4ec85e639c53642f3839c6662567920aa6a744eba414441e1a7d4e8f911af30f3869f62a41482cbc4e9219aa0af31e682c1cc2710f99d9354ede60c301829ee4a9f)
(k 8 5 13 0x990f913311998cf9283f9dc1dd33115f8f91c27ba7e0f3b0f939c3b2160e1054f9f5d213f330f2a77e8a1bfc47d7ef91ee242358f74853b25679dd332b1111c30720247e0b254f9ec7b890c7cf74564a22abf959194ec1cf21929ac8c8fd9d87e8c32535c344847cc0c7b3092b2568684c9ae072111f4ae06fd928545faff13295c3666bf3b81fa77207199d86cc7657255489da2a9d2567b9bc44eba7f81062a714ea0c22af95f85b9586128a7ec7cd92e8e10b72b7b87d0fa7c9c46c94e06153450aa3ca56fd469ac4666e4ad63257379392149c86b8436656fd9f9ec379ee3f4ff0e29d41890cd48cbe44966b5b1ee4d43c93b213dec23ddf32b08d1867e17e2b7b8610de179153a2fc30a1a9dad8484aa9d1ee1b3254e8ae565d35ccd3ef3)))
(br 65
(k 8 5 14 0x99b8499a7c21b644ce760a9ae8ff8dccd3e9d0ee5748c8a29d4f90325b3c2d8389ef030f781aa441e3e1ecfd81a7d3a27e819edb22fc4f91981ced9e10e9d2324b13f1b0853dd7e6b999f41217eb3cee990f67e84d63e7ec6e327ca9c588b123e3e6069d798d90e27f0a29d4f881843633038fbcd4e20ae712b2113e538a74445384ea64ee4ab9c88a0a9f7ec0c2c4a62c43ec1427dfaf35f858a9c9f8c8553f4a89fc9d05d4ea64ef0d67bac8a8f3101979e67f98e323fcf71fa386069d0d9359ec4e9111b31935bcd3e1631108590bf48884e94e06274889159acfde69f23a8691d22a455b3357ea559efb)
(k 7 5 11 0x2c523135819131fa4cc061ae71251134ebf63e2473b8abe458857683130d9929846c93a7d4f94f0511b11b8f9f26112afb5883691b8091b2370d30ac47586b1fa1f956024d4389f4a8bac75a4f078fa74415fa7095b207778086b275d6d91c24048a89d93b64d6fb4f90347c44656672564e88ebfc4756274c7c7fa3f25819b54ef3))))
(br 84
(br 73
(br 125
(k 7 5 12 0x10d3f47111141dc2f73ac36d113f490c1c8abacb61ff073fa7c8e84fa331d7e83f67f594862221d210e2791c24c6429d839192423c821cf2858ec44468b652e32fd0534e8f227c8709f389e4b621c469352297498cb4cf078184ec1c45c8bcbd3a11b151258ba2b4b2662dcbe7efd8789d12b90c449f89d9a9154fe22fd758e14751911242c44a08e1929334ee1a8a885494e121b113fc1deecf)
(br 139
(k 7 5 11 0x14c6c8f98acac54ce7748e90e93e5fa3f62b4395acc2025d74b6c1e7193587941c3c9b65367c0c21e11b0f67ba5b67f1137e8739f2559bc37a7de619e7119e4a93a2764e6f478f920f1f12b74b3c26ad9929b6dd1d23a6a233cf2494952224950a79468e91f36125f2b41d3b1519e3c8cf1252ebe53afd1b8f941c7c88aa4a3cba4e76794cfeeb)
(k 8 5 12 0x3e6432b44c7985553a74bccdb4f85b36d9f030429d323558852345b709153a5b70f0f93f8e91e436cd28f5588d1fa959a479886770db469fd9eeb070be48aa4b071fe19c4edfe7c9c60f332d844a461cee9298cf83839656e941e8248c95bfe4a5b04662af95986ca3c365fa5395883be48e9123e60f230e13e61a495fb2b2daae1e4ac3e51d95b748f8d70d06cc76564fc948c9d244495c951e23e92cade612541e266325a4b6828a9b32b33aadee222445facf1ba3c82ecbd214f90d2429f95bcc4e8f3869faf920e6e92b2571141e1b4125e5990706f2f1132a91f21b012ea353e11b151e624ef34fa75f223553121868e94e9dc2349d4861b2b67c95d66f)))
(br 85
(br 123
(k 8 5 13 0x697fa0f2d0d26c87993d12dd08643d0a4ad9e1b3214ac95b3dd22268cbe6224ac8cc45e71d12b8e809b113ad75e6111aebcdf30d10d4ac19c9b5d0ffada56439986eb85063752b1de88a5643918dd256ff444e91b26789d04799ba097c84d6f3868429d5f21b4798f9429d487b6657250d60e1909dc67ba48ac1c3e60e374ee42c96764cc47c6c7cc1e5a3a44343bc9666f31d63e3cd0d10e750d6496468dc56220ff44895b3c4ad9f1d47c6c8f91f8e886ccd9ee907cc36662bb1d4942250f3f8fbcc90a7648682495e622646494224bf47de70d99c44867d10e33e36282cf23a70c944563b1147892b841b618d9e853664a8f00eb334298d9f0708f67c44cefb)
(br 117
(k 7 5 12 0x799fa1f47c9be3e0fd16e3f2f0fadb0fb410ee47ea2f92363c8f94bdfa46c462a8908d29b1b799bad91217e91a92879074c8ca65b3e83badc445fa893791b17efb22e225438dbf41dd2a10b3f10a8d7488dc8446ba4506226310a4399c351ecf)
(k 8 5 12 0x1bc7986dcb6668fa1c14c8245c3ebfc7fcb69a0a6dba09ac3f4fa3f4ee3f4135237494d1a0fadb2032127e6d94c1f4ee3ee7e6d8ff3ed0d1b69dc76d22336523b0190c8c428ff3750d2776508a4ed7f15268dd21b5113574c54733347b3c8c91d4650e33c43227430e14785f3aa1c1ad0e0d6877da34a61f6e104d47bfc268fcded929a4351f8d8919fe8547cd62cc48ca68d678b724a91cbc4a9d27da3439d6644c7711329cadc2fd0ffa792591c75b223ad91b28f23a7ca242271b3e512b306cbfc8db3e3a3e4cf86d047ea228f8e51ca8fb6ce7808db11536d67230e9468898dccd9e7d07494d9e2cc7090e536cc94b70f)))
(br 89
(br 63
(k 8 5 12 0x6307746ba4e1088adc21f1b67ba51a08d88c55f26b1f2eb080c6d1adb0e96784ad9ee94682026cc6d9f0f1f267c0d0e03946957879f2856dc9416d9e438cf0898eb6c834284ea2a3e5c31709d8f82da162aff0ca2d91a2344963b4b8db3dfa7d0891ca955b8cf3fdd22348fccd0f8990f141838235d23e69707998f93fc234f2225074eb3e1f232d8a09119991187b3c7293a87bfc99891c3ccfab9ae560d27907ec5d3af9758d9454889117486cba446a14d6283491e422646444f25b878a8d04a0c84e945e0ecf20e46b84454690cf88c74e21126b09d46d243bd1b1542bfe366f)
(k 8 5 12 0xf908e9e5e67d19e5d1f246ce7678fd0baf9759bc3a64a7f8851e6748e923ef32dbac3791551dd2534e83e96c4752537ba59e7ba3433c67c5ca241c43e36cfa08cf057174f27d236504f92230d23e7cbf5d66f90879a2eeb09a18cce1e71f2e9f626236cf3cdee891b21acdb4e9d60fd4e99cfa27441cfd7388989d38c7de6eb37a0c33c6787ec4d133323e5059f2b0d9419ac74a4adb06b6c88919e79298833ec0c22f010709f506d97e88910acf25a6eb668222a89035d3de6d90893e84349b4f37b3e3b1b3388507cc351d3666e484d992bcdee87))
(br 109
(k 8 5 13 0x4047fa2a80c74485ba5449fa2f018ec0c8088ec3ca6495018190331ba48e8f933ca282e9ae662747d2dc7606f30d224b0f45d0a3ade63cc1763b2524a46d258eb3c8b91b11b4fc679fcbb258ec060611d7dc948abac9281764b1d80c0cc68f065125475e74f3e87c9654ec941c32587a162a2071d092a36853fc5e028305b13a33dbb0392880c0dd23dd1f0ca0735167a02174fb0379840e027bc947ba3e2027bc9606f320240e4ae941a7c43cd226667cc60618c81a1c831064748ea0e06538b8831065b2026789d7289d33e4b0320223b330854ce3b011279693342c54c625a4eb3c99c0448d1a4b5f315929fdf6b7)
(k 8 5 11 0x3fc70a3c7486b1c440e3213e37257bbcc739e63f47e9bc748fa9d8f88682dc7d3af38a816de673a7483a2a73b651eeb13353c99c353a4488e8fa5b08e96cfb1f13a8bc060613a6d23a0d35d86ccc13c758d86921440e674b359f5ee23c2163e0a70d1ac818858fa764a09f869d442a240de714fa7666f3028912f39989da147d86b9dd6bf1b222e8937823c86d945e0643c85069226857f85b26721889fc45d1d09a996672d7fc05f6b7)))))
(br 78
(br 89
(br 63
(br 139
(k 8 5 13 0x7917c07f4b919ac3764aeb23e8693391b6c52c1cb6c92bad1a3adb220b392bf258194c3586cd2d338993b1b26ec95d66f1b21de6681853d2d012024061f033d837ccc4560b0f95838895c7cbaf975bf43d8853641bd6f1575c1c2770d6d823b156dd2e1e22a86b6c21a8d6dcec2ea1445487c7495c35b693998998f24ac3946c3432a2a6cc15d62c41e5b305818d91b34f53835cac9590544c67cae97270d73312758bacdee90ba1a5d20ec7e89ba1f1d2e895b6c36c86ceceee94694d9e40c29c1c0ee8d29ba53e224819b2655b896c5432b644150d20a1e48d07406061fae16c94cf62dd3b20e41482c36764d62a174b10ee92851d27087ed247ea6b2b82b64df1b)
(br 146
(k 8 5 14 0x4ac8a9218d8e97b8b728d34287498d9fb3b0d61f6262c60ef910a7f8b75385bc7c2dc1ecb74f8fc6c3dc0c429dc3fd0a7bcaee2202a1ba447e6b070658794f26ad953ade464d50709f818eb5b8eba3b642e883baca30129c14588b1414fa21e6f1fe74cee4621e531ee1b32782c1e5629271105388b11fa91c14b67d24214483d1e0a3fdd2538db3c4152b53886a0b4b236ff2025062a0a33328315a4c3ca6db)
(k 8 5 12 0xf941491c3c86a424b6867cbac0cf95c3c95bae0a4adfee91053d87cd0cb64144ae0a415f25b87885292364a6b775c1c1956e4ac8920b076790d1b307708415cb3b29248676454b10ea14276e5a1ba5ff1b11244e0e41ca23f5f244c86be47f87949bf42daddc21079a883c85125b67ccc8299e33cff3788a91589b8445626ff09f8d9d64ed0fa0c1413cb6f9082a4df216dfe67a160e2368abfc8ea0acf049cedc241c851f29dc85fe67ccdfa7d21a545fe0dea4a6aff82899a36429bc4151b8f9edfa0d9a7c15d244cff12d808486372d7fd343662607e904f27b81b842165a8091d48c27dd701293136c889a467b36c4485b38c6c89a36fd8fc156ea7)))
(br 117
(k 8 5 11 0x1de3bd331b0ef8dadd010ee1de364056f0f1268f87711ab787c5c8084cadd2b9283b921389331f8390d49429e3f1714e2dc359be662873b14f358fc85fae711f13eb79286f19c8badc9dc551f09f9291750e3e5d10321b4910d4dccf1f8bc4dfaf90fa20e45e330d498db11a6b5389aa4c4191a8d8fcee224b70e22e9dc5b4f90d1bb132764ed593e6571522653dd250df3251264f8f98fc84448714fa3e2ecd4def31ce21a4cc9d2610da0c048bc54ee53846932775b8b7132937787120c7d4f9073a4b71275b925879419d91b0895ba9e5b010a6418a742883a256ed91f23a4a096c83a4ca641c32ade5a3e413512b7a4c54df05)
(br 123
(k 7 5 9 0x87c14cf1f21264f9c4fb073a4194ee33c21f1b3bb6d0643c87cac8ea36cf21e20b2792b6cce990ee1f2830f98c906850838f99d4e2ba8e91d41c85322147ca0c428f941c9c5966e3e5062071d3684fa4c499f4b6712364af3)
(br 129
(br 45
(k 7 5 10 0x1c267857499c48393e13e790be6b49bf47399eb70f63cc2b89f07388ff20ad923a82b3c19cd9739217f91d67ccdfa7d099cd5fa46cfd10721678cf2dce91496c9498fbf60aa7038c1cff498771f44fbe4ff9d82c63a9f09f498fad911a90c7de6292fd2dc53c7e0a0a65d1074108d3b906b10fa1f493c6e9e0faf395c159f25)
(k 8 5 13 0x4fc7f6b232f30e738a7c4fde60fa4b678ff20acf8786b739dc0d67179851d1b839c4fa3fc8e9017ebcccf4ca0c8392111d7ebfc2a9e7014c8b713b839196ea0c8d929ec3be0a365c223e550998c97c8386b1ddfa1fae16c994709e62e22e918fd20f238fbe48688fc5dfae14991b0a7448a7329ed6e1d2fd0832ac3cef1fa3f4fad901c2797e9f4961fa484c2195326b4989341ccdce1fa126531c27d6ccfc495b22b2fd8289907b8dcdc4d6368390c7de6262790f2930f24147949cac91c6d9e67))
(br 135
(k 8 5 12 0xe7267231f291a4c11f82d04f9126e7388930f249b9dfb2b1177c8993e48ca9d6e504a0ced2b1255b9fa808e93f5274b24a2656f33739ac749fa44c2de82195331fa590720e991fb157c8ef22e9d9493a647151fa92a562de471f0de0e5fa112b7898b791d8c1bd6f1b829ec4cc20e371f4c899cac868d24acaae99388e9e47b23f1b778792248b9ed6edb1054cdfe235b61253ba359e247054cc38921868711f60ae7093d064247d1b11b8fc960acf83841b3c92c148292524341678e7a19c449893a48cf256ff1fedd378cf39d4e8d748ff0cf8e91f2569ad260b250e97f9ce67ccdfa19e41433c8a1ec8cde77232a70cf20b1b378cf3a48fc1447e0b1b53a356e5b)
(k 6 5 9 0x2dc6ca3e7b24647cde47d6f05133429058f8809eddedb276415b207d7ea0c3f4771f9173d9ae7e1c27d2421edfa99153909bc16db735125908379ee6b058fbcc2d9231233ca0adb16ceecf))))))
(br 73
(br 79
(k 8 5 12 0xe1869c4174821c61af33f43d8a0904e21d4799b616255415b27b1fe83927105e64ad07679c4a725071678d949e0e41d3519f1d7ebec4686f999d220e8c9bd1e1750d0f386c1c8e9b63e633252328e92b868f9929bc678e183bece2f70e1898fa1c267c8470bddf6454194a7033d83d8f933c7b929743c9f4384f62ebedfa10589c942b871203250f71729c0dd27f038c7dce55d178288d0c20ab0d1b9c4a69748c94d869071c62b177990d24f0520a47d278688d10c3d9fe2b17748f90d6f323c7990d7c974fb0f63592b74820d1ecf9d899975f3177e8cf24e06e6f468f94d5faf31b61bcfe45cf30c23f7e86ca769abccf98c9ec1ae2a1864e0c23f7e8410de5b46a3c6d90d798f38a8fb67886b6c74b3e823cc47de667c844ae1adb9a9150d61ae2efd1b647c7ef37c861829c64aeb)
(k 8 5 11 0xf73491d8c92d11b0d0cef30ce23c993fc9657030f3929197e90506f8bbf5de3f48cbcc79c14218f30a7173c8919bea64ac3cea3254688fa348fc8e82e986bac2d90e43c3bdef2b1de653384c91d1e70d99bdc8e9178684cbdc4cc0e4a7f1178283a62e8386bac4bc176ae7f9294112521a3fb74a68d74c3ceedb09a8b1479057487b8cf176ae1cf4b19f3547a66560ba5307c94cba9902ba3e2e2065393882c0e86e96d9fceebf))
(br 65
(br 79
(k 8 5 12 0x530e782c9c7ebec709b26d9273845b79bdc2d89a9b4808e25b9287f23f27748e11f270c1c496321f32d8393b14767c75fa5b7d845e4e9987d14e99cd42e91914ce31d368929746b22e829c27b6c8a70e26b23e7b7e93c09f4b998bf484db6796de703091a4f05539275f8cf3e63220b271cebf4663607f8fb9c4ee4f058388bc541dd9f0d115436464362e2fe0b277488f0f23bb3c9999e33d170fa37cee42e70fa1945d8bbe48ac15fa0de5d0ba23d33538de550db20ae7364aa3716de6eb)
(k 8 5 13 0x12367c0cd98c8fd33cf97589291b1ece21511fa73198688f8cf2121dfb03799b481828a3e36748891e6e19088922a1959e8d7588f1d2709351d227384cf38c0c14392912857b8e93847987bd064a1d61a711f607211ce1c49639cea24f131ee3e43381d3e4a749fc9e14d1f0710cf9ac941c49ef3a7c0c32b9cdadb07cc65ee39cf92664c9c44751f8dbf606232f71331f4e21748d94c3584cdce7c9c4b67d7ec0cda1339ab9c7e8710bb2579be437886bf48690d9da65ce1330d0998fbe5e6777591f19e8bba433a3e990f3a787cc0c4be6a7c90f829dd320fa4cc3c0ef410fb1d92c0d9e2cb251f62a7108dd0c2ba150374836c0c81ba440cae859291522a42c6c86ba4259b4fa4d4f907c974ef7d4c9fdb6bf))
(br 61
(k 8 5 13 0x484384b70311a10191ba5deeb23e47c8f9ce7f8d874a4a1d4b74f818fd13581a5616d1f8ab6c36e4af9758235ff030e98f8deeb799b44362643481c14f99285261e29c562e22af9368eb14e47ce73f87705b308a7258780a717b0c5414c47c164b0175c8c538653ee1e29c533f9054951775c4c4762e0b67711e908fe4961e8723b17808451dc3fa263f036dadc7d9d21cea78d8a714ee90e753c6e26414404b63ec6c435272d8fae907f80c94242898b8552dbce064946cba42e882c04ca16d1e0e7a6c3451e1b058d90d21b057482dc144154e3e505329fe4a431177e8e74788ac14a09fa892d88ac147cc7ca3a0ee73fc4c414e77ea4a22e4b29cfe1d2a70f97dcec495b3052dc0c1b9152d88abe4414828dcca2da2f3544bcdd69f)
(k 8 5 12 0x46c82c8c429057493511f1d92c0c2363af311e2471f79cac3f877bac8a4cc6d9690d23af326a8ec942786d3fc0606530e121d32650fb09992c0e6626a26a9999c0cfe39c74c0d0ebf081cd54e0a25fc0c0ef01374b675a364a21b5112582c9c8a9052c6372320a29e46eb080c951a1f48094cff037487096c388fa1c63eeb0e2485235385d0b6719985f9c44760275a364b0379a7c21abf2294e4053311d5f90a1f6288f9474c3332da1e1e214298f35f892bccb68f0ca23cc29f75853b9cfb14e4c8cc4561e5311a1e50f92932092c54ca29a9cfb4f8534551f36c8c144ca7d8690e7279453243453a7c4c9b4663ec1bb0f2593511758ba4ba7729cccfeb7)))))
(br 63
(k 8 5 13 0x215170fd4ac94298533da7c4f9213f47ea543f52a9f49bec07d8888d74a4d9e6e8b708d47a545b9233da7e0aeb12d3764244d0329a1fb0323a91c3d0f1b22aeb5390321e4a44c819ec81cec44bad1b8b8f723b0f1255bd2c485ee47483ab7258796c7e8f71f490cee4a10e4fbf4d70316281a0e43c162dd879bdd32b06d42883a1e6fa0881b74a7a564ae6b1d9282de42891fa958bc6d9e12b1b25607b4ac6e7627c8b9ee0645c9d86f8b9ee26fd7083d8fa4963b0f3dc0f6a71fb4987c4c89a4a3e8a729f250939293b4f85396cf73f7ec0c4746f7483ea4c92a6acf4283a52b6b35853a06e13dcac3e883a832d5bbac484f21ed124750a48450a164a13eb71127b20e19441e82895bcb51d0f64b60e22ee14d42993f4992bf4de4742428732831a7c1bc9a7b44add4e242853ec6e0ab3)
(k 8 5 14 0x1ec61079a0dfa162835b9b46e87d9fb03256eb4984d51acf374499baf755bbc29e26257251195b9fb4f1ba44dfb1f7986f2468724a29e227ebcc7ec1d9e1132124b358288948c6e8612256e3a5facf133486267eb9c1ed1d5b892cd5fb050b116e9ac748ea472523b41678b71d2fd73873bf47d16f410ba90927258296e1e07b24a5b30830ced4b8c8176427944888a3721236a177c743bd9edd2564388736a6a41482882c94b6f33d8e921c439b48290e4150624b052dcd5cefd8190539c7982dd35739760b4d06979b75d648490bcc8d87d7784acdb1979c7453c15eeb3)))))))))
(br 100
(br 134
(br 81
(br 69
(k 8 5 13 0x7ea566b67acc2bd067515e536362bc67acc7399e837ec543c91a11af308d67c5c22f0f36c056611e8d9d55615e739ac752746ae90f740467901206cf22a9f3f91a835788d2064d87a9b4fe46cf745d1acf15245c3490ef33f8e72568dbcd9f15599940db351ee67aa423deed35589aaac3493243cabc5aa6020a254aac55c6c5983bbcce7a79130773caaee3250e77988d8b956e98aa543290123680a2b179382d1b7171e71f23639e02638cf8f88fb3ca6797e91b18515708898fd80a3ee73cc3f8e13d4ae404c2cf598934b46dc6d110f2530f73522e7d897bed13a3a3619e5ac4797cec406370f22a28f3b45e02fb44ca6fd12d126fd8a89367b847ab4d5689)
(br 125
(k 8 5 12 0x6d91a9d1036d840d3adb938444fe6d468aea7d528326a49cf28909b3cd7e0db3fa742232547a6c3b86d438a91a75d4fa0c27e36f50f21114fb4eba8958ccc494895889d558bf112b117e17efd44a74ee3f44f9631b152a6c8dea1253fafcd3498610fe7109d7ea244488d48b1c988719a89ac5cf37e9dc4987e97e2e48c3f88d4ec5d069f57c548b90f2fe76282fd0f35fcec7e8fd24e7ececee3f607873c88f40c878f35f91d3cc879e6b13f9367717e9f4e84fc8e360ae7f25f2725e35bf49383da25fac70f20e28dc9c9da2efd44a7d5f01044c0e8e2c447aac58d3469cc6768d8d32a48789f57cd44f8c2b19794713b49e8f3526a4d55e46cbdb61533326e0da635345fa4cabb385fcd637471622bd56a6847912d390cec1d449ac5521a6b14fcbe22f7)
(br 76
(k 8 5 14 0x978f27aaac1d5572d0f625a9583afc8986b598f317e5a2acc736c7f578f336e3689043c6d5221c549fe5a1d31b25a4de3687368db0fd328e2b3308db038aad2a671e66da0c5591b40d5341106222958d85fcd606572060fe4da563657b9cea1c48d8fedb44b3c0d6b373849606af4b64e564679743b95e657e8f326b630feaf1561ce9b5989b6dcb41dd665051232bf4c217432bf4798f3b18657e9e4135cf2d11d81c6d520d63d8f2968a979aac3bacc3d8653c92f9692740e36bf36c043a84721eab2ccc22ccda124a7846d571f2beb683cb436c3f598799ed7e6d318db06b15c95a54dabf3f825556630bf2ccdaf511247caf3d8579ee362be5edb938710ab8d8ae75083aebcc4be6246eba46e031d54bdc3f8709ec3cdfa44cf395afc799c2ab3b8339fd371fb0111f3b9012026144aadb69d)
(br 139
(br 48
(k 8 5 12 0x2349d11e1fa7922b1b9d81fd1b5b2f88aa3e6e46c9af511e4989f89a365989aabc8a8b37ec6cfe1fcaf15eb34684564a772fc46acd36115438feb369994a7a362360241c4ecef0133d5621c4f91b3fc0439d1b2bd1acf599c469893c044f91b91b3ce227e2222a46e025fa7c798ab7e87eb6c7f809dece4ec1a73b8fc4c4791f7c91b4ee1eab093c4cf2bf3188da3adb44c89be44690e9ca370f15b9787ecbd1e6787747c8f7c8389fa6b2b73b87aac8991b87afe6689)
(br 34
(k 8 5 11 0xd323ecf11e578fd5f8db236712366d1068f9e59e52cd32831b0e78dafc5f8d346d06af3fc5451c96cd4ee12d7a9fd1a4e527092cd5b67f4788d9b46dc9c22b1b6d8b346ca3b6e4e8d16622a654fb4d06b1051e6adb3f8db1256dcd4585276da344fb4d0624b151dc3f53e835786d1dd0f1e67f5f847cf2832fc588ab41b6c36dfa7774a7469897a560bf418dbf62a25e6d9c455bf42aebad38f8d338474a344edc247c9f69a0c49e8e34e3f13086678d33e63e162db418af0af525fb1f8994c3e5e649e367488dd7457a3ef912d89cee23233c9150d341a273b0d65f2fc7997e559dc9ca6e55b6d3a89)
(br 141
(k 7 5 9 0x2343aa3c282dba4a6a890839a87f4d5b6b11c223cea448bf4e81fc9f9abd459e46db58ccc33cd20d3412c5521a448abd3e33c97aac92a4e5049d9aabc4aeb2494832264eb16d8113353fac45f86d34d629f09b3f962a973c54267416d892bf55f01)
(k 8 5 13 0x4fc5457b3c8ac943e62b0f10e4485f09b7493b44b3c9ba4a33d12136e980e1cf21c5114965a4550114b83a255e2a47490f54d0444be5572329654844a4e4e25a8f276651629d999273a4a48af9dbf60212d5897ea909d28ea4a25f2fd8fc4c7e8e71fb014487ea255606a46a2525588fd01fcf3258a9c65a23434a6c469373329f2713b44aad3a2347f1621fa7548c543f9fb010feb326e1fc8da59271fce126f2baa9271c32f08d58a3f392025062afd9da255edb0fe4f89f4e925156af07f1666ba5887224579fe76e78a8b30fe418a94dac49d04f5596613b3b4fa263ed3))))
(br 146
(k 8 5 12 0x40c2356646d2d5484daa4eacf11a27d0649c27da71f73a0634c27da71f46c4dc0eba1d48d89b81d75d2b11221dcf22cc59b4c9b91857c3c5fbe4db0d32453e21d66e73284f957070e7438feb307f59a6ce31501c69f238190548c91c0c5f88759b9cf3011361fc9b818832fd3e0f27f3ba741dc599fe4e46846acd3618e8d043934ee9b07f6d8eeaf1261267f3b91b4fafc9d91b7984d8fe46d856267accca39cdb29f2323691c04404ee3cd3b6daac79a1e6d8871dc3fa6e0221caf67acce261)
(k 7 5 12 0x7f1078dbd4328a49dc9a9b0f7256db10196895cd5ee773883c87ba4ce2db0279c50e35b1c4d5ee57479a26fd11396b865e3dc710f74047f271e6fd8f8f741c713848093afd879dd12ab23643c888e280a6e763e47c9fc57dee405fa524fd8dc3db61c44b6561dd0ef91153888fa262646e033b4f8329fc7b9c42da0f3b0f27b9358dc3d9eb32363de6e3f62613f1b1fb137093b0ef5309b80cbde6bf))))))
(br 105
(br 123
(k 7 5 11 0x832cc59bd410efb4f9661f489a2d56890a922c06f77a2d133b55a3c25d620c7979c44483c91163a24e224e49be52a6f01846d38cb5f223e1b65e71889f5570709f256934ed62275564ecb312259889849cedde8945aae22e906b478fa1f4a7588752228f22431ce26112f4d65a152758f8a98886f13a5b12b1fa79f411f2b3a9128b18e47896a3e7195a9d56f3)
(br 143
(k 8 5 13 0x1171661666f55a240fb2f2a55e20a7507d3cc94abaa4494f236a5556932768b8a5b9d661f556157071573b0ab9d833a262f1313e0694b9114989dc5d12c755cbce2fd11215ec73a92f7e8ab1ceb302c646c73093a7d15648441e435d124973ec468239c4ec9dacc7d1675d58858a7f2339d37110b13e8b1598ab246b14ac1e4a22222626ab459ec8d92e14e7f14e914a8a73683f8f69114e6d0b63e92329d5d3e45c9da4a2744e9ecfa8ba7d5e11748a244548a99c7d3c9171eaa748a5453829c5d05448a5a7e49a25de8b55ba45387d2c2584898d87f4da9c3c9260de9144aad2a254979c49d1362a64b2bcfab154817d3a7d0a6a71d253a2516f3)
(k 8 5 11 0x33c4c8bba422e2e1c49f91f2b06f3891e898894f0aba569e26d272f79aac3cdd29d0fe4d87f8889d936ef498a4c5c56cd6c70971529b34a7e4f093368499f489638934a9fde6b12762bdf6738ab8d889112af3ec08b44d2d66e77e8468a74b9230db454f844c5d5e224539e41be2e8b59b9dd20a957cbc8d8b392b9c2cd122ccaf07fa5a674974863abc1855631d5e931667f38c5e0e4ac22cc20c307036984e33f1125ced32f49aac448954b8954d84999d4eb10711f68f5489327e29e5e8f242174c28963abde715)))
(br 121
(br 69
(k 8 5 12 0x9f87f7b890a265d07f2ea562a3dc1dcd63fa36021fc3dc0444e761a52a44c558eb303d9de0224ca728e9fa763e29ca39139fc7c9fa5e1762ac744814e8996cbc24d131514e1bc999dc9f9f53b1f7092b24c4e9f552ab0f25392b0ea5d678614d420c72a97b87ea0c1ee7f4194f4f152cf8a9351cf4f2648f809154aca714e4051546cd5d247c7f2a49a9842a51e3dc04fa3a47da2edb09db6c4ccbe3ee12269093245cba4552236c259017d9ecf214f631b7030cf6d83cb9d4f1b29bf512af)
(br 87
(br 68
(k 7 5 11 0x3e4589eec712f31d26a58709ee46db1fa3e91a1fc58a9c0fa8d9abdcab6391f46c7b92b4154ef91fa3eced66123809ec1fa7b80a644691b7e9f5b74f1563e47ea2aab639133f56623e49cbcb101d49a35b71728a5166a4ec49cbdfa67a2a263171fc9a8557e8ff011facf3b8674d4fd2ac22edb9ac058efb)
(br 83
(k 7 5 10 0x36c4163644c8dc8d4b6d9c424b2f3d89a9856646d230f72f24646e6a28a7b97d944d6471f6d9944558e8d81ecd2e908d3d9c5b620a3f4f2454a5c8d8e7b08f3184693580c8cf6db32d3c919594b87d1344552e7ba96db0dec7498e11b6709844894b1bd1b15598652424d0f2299039198c3f8e130a2ab31ee11adb8ab1cf72b)
(br 62
(k 7 5 12 0x9cb3cf71262566330ac433c49ac656184f72d063308b30c66180d144683483fd3e027b85b1fcc68f13a589f76d418f711f266429d55aa46d8f754881b6ccf3080f646d3ce292986021266d9fd3b350a38b6ab0454c8f6774e87713a8db6d9e44c898abd1db69d12e25adb469ce792422a477979358bdcc0fe796dd3e02fd)
(k 8 5 13 0x2343b87547c5c17e3f9a5521ec3fd3d1b2507f30a643b8921de2e202126918ac956613220c7f8aa448b9173f9a66ae90fd3dcf6053929ec4c8fb3db6d261d44562e7f1f6454f75f87711a61809ec7b88ba34c222697c941862b170fefb6d85354a4d1e33c9288aba517469fc3d8adc7e2e17e234c31f0ce1a4793dc564a935980fcb74b28e8fc6c3d89d1527f8d9bc709019a8988dea98dc5c588fe19c58a359e3f458c0552fb41994679173f840482c7cf252db7252021d315959016dc5d2636c256db30a4c4695301152f747880d8482d3c53e2a1fca98099e531071d27f8a8a5a4c8d80c5c8099e0f30154bed0671))))
(br 99
(k 8 5 10 0x4a9b4449e4538fa4e6972d2223b926a912d979c211f2d0ee4798c3f92d479529358ccc599494cc58956fb3b8a4c947ec5d26049aa51b2505349849cad4e087499bcee44d1a7196c54998db8194f1633324a91c0c2fcaa23d2f5488b9a5257ea4ec63ec97bf44c87d1ecea5b64a939f8979e44bcd6a9097c957e48d051577fa792c9195b156adaa65e4bc56ceb35998ab0f23fb6e9e7796c042254e14f2d5992f25e7caac1d5567d126995492b2644692f2072b53d3c3e55695cce6af7)
(br 75
(k 8 5 13 0x106152534dc949584d08dc7cf6954da9c23e9b80854a742a47b0f69b8fc04fa1ed014c8a3c0429d3626d531f8d92b2a5ee27e8f9dc309b68f91f514fd3dc47cfa9d3b9071fa709dc8b2f0ee0ab67b68db7e82564a6f09db6a567d5489fa921d3351d63f01095c7d2aa74d9a45389b4a8f747823e9b97a9c47e56f738be666ab12b09b4e9d23dc7cfa1d29fc049ac7e060fa1f48b470faa925636202db077419272f0f73b9ed3209b929849aa644cba4951b6254db05b47ddcd220c4da54e9979f666bf)
(k 8 5 12 0x46bdc13341bf57f0303fc0d363dd5614d9b99e24e660fb254dc0c23f259a84cc051f818fb0ca7519e4d48b25999fd7edb0918b616e027d0fe2d8c3034d91f127330933493f2574d81bf57e559dc23f254449528a19e92889f44e9f68092a0e49d0d33b3ec85361f44056519cde6906f34a0d7e26c469ac1bc8f9f5361f492c7d569d2c4cf08ab9cb1ae87d09d3791773d7492865174fab14d846a3f252424051a6f202495627d599fe360fe2668893746e4a7f3ea6c525115893233d01234328526bf453eac64ab314f928418831fe6e5326602237258f835ac44e83e9ad629b99afe061113492d09a717caac3591e0f996ac5661747513a1742ec7c7267559f419a65eea9)))))
(br 69
(br 89
(k 6 5 10 0x44c55bdc77a262adee890499962a39cfa24c7711f8ba258e27665184899568922673c55013dbf47e9ee154cf222f730a023f47e9ec7ba2f1b1ee45e26c744a64454e73d8225fa9ab3e36e9)
(k 8 5 13 0x7ea2633d0120a73ba6360e144a7c7494f0fe4ddde8988bdc265cf013d92f0ef23cea24d331108f8bc048bc5440642cf7d838512931351e4eb01079808fa26a8d87b80c147eb3d12e92023f4f644e364052723f13978e10ff1b30a6431dfa8f6dabc9d87d8b88b8779847597a253219e5789d02fd6e5e8987bf487a96ef74887ccd1e2bc499ea2bc70c3d129909d09d928f597b3c24cef013e847b6c4ccee4055f2f44bf4254af6788f1532f7bc45f62a497a4c54a2b2b23e8094e29d0114f113d8f74051e7d02763e558b8752969fa74f777ba47091f63945276f774a2247c2be2e532025de3e0c30147e5e9923c8f9f2579edfa89898579f48f20c13a53c7ccf77a6a2a4748b69d1d299b3cfa531251ef133e92a2228f53cac2a6661b5063f54ef50ef74874c4cb622eef1fa3bdb71357a2636ab))
(br 87
(br 109
(k 8 5 12 0x31c5d350fe45ec2ef25a5f8a5c5d3a3bc4686922e453fa7647010c624d1770c5414c35a76024d62a89c6c2a95758c3f9674b7787f1f541678710fa9d484274fa26b23ab8819acef33d049b913a38a7c0e6a2af350e27951e467b8f9232ac7bacc3dd2e3f8b493a771f09da08f717f253dcd63648c892472d117499ef271128fb865e991250facf9793914ba3a3c2acbe2e45c46c3fc5d1249c044ee260f77b49c7dde3bc4be2a154b3a5c5c455671b23624b1b5163f039a87d51429cf75b10f8bb3c26606274bf9294f3d449a254f1f03ca4d7e24e2e45cf553c564ee912f0a0915133b8b88f0894acb7357d88bcd5663ec4bd1219c53a4ce2c78989dc0c1f75792cd424d1e4de3717055a2e8923d8e1545fa75272f80822a457a86932a4c4c846c6e2eb325e24829a4d3a7d049bee422ce3623717b091746c9d9aa259efd)
(br 85
(k 7 5 11 0xfa8ebdc23c9d41aa425e3cbf488bdc4be0223deea941bec0c7389532d1534b08987b3e0e43d0105754a744b602790c247d8e894c892bbc0d34f35aa492c551f230a94c849bf41de968f388274eeef748610997e917265529d2828b8996390f3a4fd3bc0454830c45f6f73e8fd1fafb0979de614cb1d1313)
(k 8 5 12 0x9da642a4d6671c2928fd14e7bc458e7b19e33dce19f2b888c73f4fa1135b4c8a5c7e4b070b13dcf61fc97bf59e227015491533c7b9fb07083cedee709ed3e3dc80bf43847ea2b171254462e7b9fcca404f738a3c979153de0e4545de77113f4e13da7d26fb1ce4864639c8bc4c92c8cce444e70c6444e74cc4c88c8cf61c3230e15fa4c4b47791c04495ce4750545e26e91ce3852d91c1e962251d14f4cb3c809018284cc16221274b33e0f2307b2fd26444ef22afd45d13139d867ba4678f97ba4b070bf888f74960e6121e7b83d8c2991faa7ab867c14f783a2444cf645dd24960f1595892cd4e11ef530fa8a90580cec8ac8c3a51a225272644497efd80c5c1e487c5dd23dcfd10f8b94ee9448e94cb3e36b3)))
(br 99
(k 8 5 13 0x29cf71ee1631f91c1c88bf48fa0e5fa6420e80a6646247151fb017da6c9583de567b4c84c90358c447ca2afd22a4548ac1ce24550f40cf644d634ca4e760fe4c91537c1c7e84cc7e5a112fd33c4e2e41423b5d4153625b053dc7c3da9c44e3e47cf71109b132415627b1254a84a9632596a4e3f0791acc7b81de472d24697a247dc547dbdc7ba467b839153ec4ad4e439011552d1dd2b4984be2f1f4483ba4ccf137e92f43c1c32f89c4491849cbc4165f1396c0444893126950ea8ec151129644c1c9688983cbe4624c7d2fc1c29799d2677226271f23a474225df1388bdd32ab1139692d20645d27011ec49893c4e5a4cdef2f4c80f679498979e51245c4b6272f55c05fadb)
(br 75
(k 8 5 11 0x1d2a711f9181ed4f2374a6c4ea26878a6bd4a6bbe363d49ac6dd2db023b359da649b81889a3c26c47a76667d2269a84d49a93267036784ea1e4d80a65b6bf03f6773312b4ca4e1e2563ba4dee19ef523e47c949285553ba43b87747847c464e4852509d87ba60209f9edd30f8fbbc1d3334ec1e462a43bce2a74044e89d7cccc7b87bc3ec61ee6f2d8878b69d4564a1f2f71d29d88f3f70a6f47e667706f1faa78a91d0a647a7f1199cae262a51315229c042a666cf24248e02053999bd529b0994e88f94cda47ccf0f744c4f4123a89cad527d08f1c26399a26152433ea5443cc69393629af56d90147c91a6cf577a9e36ab)
(br 84
(k 8 5 13 0x930f52371199893032c9666195267f58839d33012c6069b0fe46d9e7b8e78a915067c6e2a651ce7d03e62e7fa5a2639d13809c5fa3f4f709b21e6b3883b8e79d86d43d218d99d9e222cf7b9340ef23818e77e891c0e37014cacc35822f4196a024ee3e7d4e883a5445e668f67835cec47d332313b04d44e77330ef1f3ea7480a3e1dc8dc1d2acf20e404711e413682954c825532778987ccfdf69319e1334ea027d20248913499c5fa3d53f24648d27014796e1e20c9d4ac678832668f7ac6cf90993881de5e0daf544cae993ac45eeab)
(k 8 5 12 0x7d92b6dd21b67f77a7c8781df23879f50374845d270f0779f4fefb207071499992724c246ef1994933cccfe1fc5b1be06e93ba6c0299dcfe9904ccd27e9dcfe08ea3cee7f4cbed2622e8306741a6441833d27339287d1071b4c8b12068ba0c39d0699939fc19c8696a0640c8f132479fd261cf1b19f0341bf5b64cc47c3c74c0d36bf19e3f57e24c224a64d9dc24b133b9ec1f49b6d8709367d1d2933b99e1e2648d8e989bbdeeab)))))))))
(br 122
(br 81
(br 139
(br 141
(k 8 5 11 0x22c4f9ac525fa6daac2153eb313e1c556950dba594b1b6838e8832153e13e83106a5844dc50a455784b2557e7f08f225fa23aff11da7a3d523fd2a2ac4d5129f5783fabc53e3a871c29a9124aa7d66d904bd32a92a28a97e7f36892d0c44b6c544fe4fc548aabd1a2a49f5342349f9dc942a51a4cd3e1fc896dc55fa3f427c825f9fc358bf3f8b30ffb09a4654581fd7f4f4caa41fd32958ec04448919fe861fc30c3cc653d434d50e23c8088f99a34919350c68d20265478469150623445449fdb625b4910b3523a25b49938899a9fd3e4bc938653fd3c29e8f40c429149b2d08253602161329fe9e4fc7552b1)
(br 150
(k 7 5 12 0x9b0994a92926b3b28254aae4617e2bd3ea5a769312a1ad1a2653b11b4b9ab3c0eb492768335ac6062c4468633facc388b19da7c3f9569575c1c207414a82cdd67f9fe2a2ac1fdc24164eb31c24124695678a909a93badb22346da4640cdb48e924d58c941e5b68f9069d8eb2cd12091418b344b3c522fceb1131f10623abf14930acc59a2606cf359b2fd)
(br 126
(k 8 5 13 0x59bac33c34875b3e9289558cf1fd668b0fe24473c5692af1123f859b6c5fa4c4f9b6892f844a6c59857cd512db8086726c3f9354dd5eeb36d063f0833ca92a08830f24ad3721dbc59ccca61d72f0af47cac4fc9427cca448fd2623a9b0838ed2cbf26e3cabcfe3acaf24c185d61574b8e9514be6a898f881abc244c21fc836dacc579c4598752466a23f1d1069bcd4a68967d744f912057cde3a11645a093f157d8790f250693151069f0614f912b37594b2a227e6f1f09f9291d9d8a790a8b29eaf9ab3c1b45997f35a8844acc93a5c06062025fc0e666b04cd3b2e84b07967d2c4948a43cee824face062ac6915e65156832829aa25f6d9)
(k 8 5 14 0x1b24c6674322a4553388915af858c0c808b18ac3c4492f45cce8640c7da5ed993d245597e15188aa4e10bfa89fe2a04d99acc2cce913e71a8c54444e94589597e71a8cd59e33c9326449901252714c9e42393f5106959a2e9a6d12a116a25f95d27d5e2bab14d8933ac93bed5216222e6649e0adb21eeb749351b33143c57a8236c2bf41819294d5b67f252b0aa69e2c4952ed2c2bdb32709f5ee062cdd64a92b20281dec1c55f4f26d464b1d12a31cdb18e795889511f6d9fc2ea2442a9a5442f92b157485f256222564a6b0832b93b4acfe21e2a34f81b3cd68b599034bc459f64558e0fb38a166b3109f7db655e8d))))
(br 125
(k 7 5 10 0x8307918d0e4d53f1b2662be464d49797f3388a3a24e5f23a919ac9a91d54c6d63290af919030a6d26528d13efd8db644ae366d827d5f079185793f4d29b1b9484bd564bd1b358881128b97843cce7735098cec9d962a99ac3c918935fa37038ebdc2563a1ee4ac748e91d4fac6760ff573dcaf918891131d2822a50e34cf74f8953f4589ef2b8ecec459a629b332762c6676da4bfd8e234112af9bbf5b715)
(br 69
(k 8 5 13 0xcf8a8b382896cbc2a46b97c452b36e3eeb04ac741572f95c549b89f1573b1572f9ac45a62351d4142a6bb156dbdc454891fa3f47e9a4ea3f512db559332241fe77494ad66ff0957f83691b43678a908973acdd70f106202693f51e255b211f2fb6d1226e3de6a891ee3f93740512db5790f101a4bfd671b21e0d68d43c46a4e1135d7e93b3f65b1d6788f93b67a0d0f7f87ba0c8fa6edb23e4761e11d7ec3d1211b1f41b3d5f03)
(br 76
(k 8 5 12 0x20e8786cc6c7bc4483a1f232b9011ee809b4fd978950837ba02718eaac6c9012030f10143cf6f79190f3dd9eb31317b8d33a89199f073fe5a3fe3a1ef314b47bc755221e6c91f43def2313943deeff12535a221e536cf59cac384548a9928f780a1e46152f77f83c867449ace167896c748dbfc25b1f9486d0fe951fb2d8eb3d7e2cc3f4d6cf57c0c57882bdc25503156ff12b052025d9283f97cb63e166a683fa565af706da192f7ec0636db)
(k 8 5 14 0x8d7fb6c6da6c1fa87bfe06bf067c3e721eecf8892d4442c5fec70738b17f9ae763ba488709acee5a47636851ce6dbf602b31d6698b18d86caae561079ac6d3e11aff0d2cf1221d6770b1739497f9ad0a34934162ff3aeba548879a9956634d8e1667f24c3f97e0b33fc6e769f136578194f29b4d446a7d662cc4c4f28dc7480a3f2d54c8c2e91a1e536ff17e2346959b3e0640454926588712073567c741055d7585268757293337fc54545054281c6a2ff16303ae8af468b1114a996c7c0a932accfe08d8f87511a653fa0c252a89fdfe8f58c6db62ccd908da349ab11b2fd026a6e0613647606b16d86521d675d1b607f8db6d621ff035f89119e8d10a1ad1b491434699566450824047142887c6caf202b38e90346c1fd9eb37ecd4c325)))))
(br 105
(k 8 5 12 0x49c1c8387dbde228f11d49888c148a87d8f92549894a4dd72f638264fb49cbd523ec40e4a829fcd91d2445f68908988a5e829b27d4fabc4ed3e839fe132e707d83899446bb051fa20dd23a52b154490514f0db058ec0c525258291d7ea7c4943bd2543a660620a1fd2a2550f2583c8db21de13e6d74c8c4cb9d4e3a4a09d2b3c8c22e66ff7bacc8a82fd4c82c9e0e3dc4aa52132957bc1c47e6624f077bcad5241c83d3c7b90508b88bde6b1f3fd66112ff1127f8a77bc4407b96a5488a24de082c94829c52617d131f3ec1d8e3641124a91f1b6cbfc98a3a06d96d763e9491f11ea792c1429e5e151ae8a78dcbe3e0fb3b7bc45deab)
(br 89
(br 141
(k 8 5 11 0x13b36c27dfb17135525fa8907f29e11a7f9da0d0f8bac438451d2b969fe4a0f66d1053dcb43847b9687bbbe3a8b4c9350fa6d0f6266ef438610f63b3e8f7132899ac750a45d4914f8ea764549a9962e4ec4d63b17a5a1dfad907f3a64a21443def3524a9f9194920325202405ee9907b4c9faa76d84cb649ac742925d29c9aa25d28d083225d29f8babc6da021f5b229f1d28e6d86758c8c46846b6cfe1acb122b2d24a77d3ca71723a6c887589bc5886c87958a1e462464463a877b9f50a2ca4b653530abb2a531d23a3dc671ef7b26c04255560da96c8c43c5cae203570be6d0727d156f78eb6532a9)
(br 126
(k 7 5 12 0x252286858ed2caf1d2ff0ce0d6e9458bf2a53608ba1a244298e4b18eb494f10689a1c7441cd68da5c5c9290154917a4917041d3e3a2362f4b439d33b1496c88bb64be1ce7b5391722aa9439170f242c55d32b048c5c839ad0677841d2c898f827e2e831d221c82122e904899d06418b9fca4a262a17e8faad3b15ee780bac8095e3fe2a293150673faa411293b587f24c89a1abe2edb)
(k 8 5 12 0x5793f2fd531d202475526c9f4578fa36c3ebbd4e6783d9318ed2c91937030ba3ec15b35d15e548c23ae02415b32d07d8787963867d360a1f4af9191511f339123eac5d61527d7b894bdc95abc41526eb4c846a2b0f2bc949417bc8cf7110a97387ba446386b54ac475b9e5a0d6a90eb22ec796ac4f746831e772d448b1404405ee6d0e72c6467baa4918eb31895c5cff638e72c5532d3e89540c40d8e51c63579f426b05578969fc49b1c4a60aaf958af81c94f61b43d925709d6910809e5d621f232adee3adcea90fa94854d75b2679232a4919527d80abd33070da22d1a0db45eba7f11744a6b1d22a8191524a244eb8ad1efa45d292536da48859aa355ee9)))
(br 129
(k 8 5 12 0x27c4a5b67d836ccb018ba6c498932562f071253ed060a98ba7c4f87d91a4c25a9b4b9ee0e08546a5dd2b10a92b92e2a43fba48b91780bf4a793e133014bc6cd6214990fd1fb1726602a923a0fd25e4b016d91d13e8ebf59eeb4182153e3f5b61fa9f09f83b1e2f014d883cecdb1177e835a02fd42b1d26bf15224d298297e0e3352a44d6823d9fdb60f6db0a71edb69914e112db42a463610a549254f8a9488b175a0c4483ea14919f6f74f88d54a4e0e07f3ea7c588eb235261f42ea344688da1c7d171707d948af9318ba363edb74822d5144cd453848a7d2729126bf08b0cf429168646894c06360e52917e2a66b01252898eb6dfaaf)
(br 109
(br 141
(k 7 5 11 0x17efd07ea3c7d348919f4d64d47f90c77c8d4e1fb015f88f11a74a9d629705f9d9fe1f51e26441a5efd1fa2652e6b096bfcfa25a53667014cbdd564943eac48b9322643f46a5399c057ea91123d8225fb014589911780a2cfe4163e2c43fbf43fa2e8d162415ee7d31829def050fe116861c48ba149691a7d54c0646af)
(k 8 5 13 0x202af1f63ecffa182a55e29aaf3ae7f0191c74758a5ca410b231274b3fc055e14780d0d8f1715e10a38d0e9215eeb3fe5a31c8b9f6af46c54214a97f92331c31d1aa98accc2a65a0853eabe0a39e2e3dcaf13380c5e5e9901f6462be2ecf7589f91658d0dfee913307d1b666cf7f811e8b80aa44d956224979c444914448c30149b1ca4a7e4a4896788d06b0aca486b9f97c17e8646d448a8949abe2e25c49b1c22d8e891171c293638ff4bafc24c23d7e7f1436387f3c94e2e1474ceca4f9fdf645aa411a898b895cfdf6089b6c5c95abafba1abe2afd))
(br 117
(br 84
(k 8 5 12 0x11b12a42b64b123e73916365561b2ab31d0c266ca2c43650a23e5f1d4f8b18b91622ed955ccc5f9561fc979259f8bf4be76851622c6768f4f813f3b47ac622474978429f5633573883b643a93e18c21a7d1eb18ba0c27d622bc9b1627d13e4d9571d8d81ae4b0127621e7d4d94988ac51e23b0f0a5c7c3c95d3555c053323057cbc535493ca7dfa1e415f153c86b26a0d0a2542be3b234c8b109f88d44454b191abd1e93)
(k 8 5 13 0x74cd441912fd126055b3e5efd2344747f235d37341abc839224b8910d94bd2748aae2e951224792307f7da54488fb353d841cb441d241f6773542841a5d7e1fa1fb491fa6cc948a7d07484b65efda49c52611b928cf9f89397bf507171014991249463418830c2653d86110624526e9414e33557a7c80847a5e2246c11e458b8fd1b482b3cde1fb173641332d41b3c9e9119e12a8fb3cc64b44950596b3e4649a5c4bd9e6c889112854984b89511f0593b3c87b644465e82a26868b55892a030522e08b2327c41c5e22b157bbc83907808202ab44bf408b55cbd124bd6311a1855c1c5f963119991124a88bf47923a80c141f46d22e1b50efd3888742aac234958b8ef1de8f0929588ac526c7))
(k 8 5 12 0x7ba5c29e53535829293de23271ee92c3d2e2030f1b34b2527bc455eef080bbe4e44449cbc1f69a47526798790707d87cbd5e23f5715e8890743c88bbc87a3b2b97a65eea904792f44bf5b20f78eccc7fb65174a85f9a52f24afd0afbd9fa6b2224450647c83d6cd643c9523a2a6994acce56f71ee26536041d3e2e87256f74788b0da994ab655229c7e853a1f234b95f0112a21c4ada68657b645395e06d42d3c29b3ba7c450609753cc646f777c6c1268f3f8939358d9fd3e08a92f8dbf517175589910623493a7efd948936ccbc23435bf44287b459f5264bc3dd0b3541a7d5e2963cabc5f88b2bd271504399dfa1f55ed91261f44dc6cfe578af24d0ab11358d8aecd5159182768faecd62246c21563114ae3af7548a92fc3f50ed92c49488b2527b7b89b839fa2fcb13de866308aa6e0e2fc8b1ee3dd0aab88ccd8efb)))))))
(br 146
(br 74
(br 142
(k 7 5 12 0x1033ac8b9fc7fa464456617eb381b3c959d6123a5a6e1e59475c8d56931b624688b3d5610f91aad268f015622a71164a49244488aa51ecf558db58a5c1f73b58848d37030fea70678f81e5de770ef3b99e5240c328ab3bc8e02934c858c447583ae026554a4d1ec708fc15561fc3be3e81ca54e1fd62d317e20695d5e522fc0fd513c9ac558fb5fa4c7d94f818fbabd1602081c6cfe990e759a2d9ea3)
(k 8 5 14 0x4584dafd9e1fdb2490ef27d8e133236c9e434db233c1fd2351c041e46979b65360fe47e461feee2471f4f879a4b64a8c060e26c518a391a4c48dde51b3c31ca33cc041e54e1d7573b863bcc3acada62644bbcd36d9558a312e51b3c3cca34cc057e09b3d8d337a5c7d58cb47f9d611134cfe31cab3d9be0e45c7112e45d2344cbaa917e3bb6c1c556eb1f2d3478c729f2734c49d075997e7f0973ba2e25e560fea95983faa57e4bd8e6f111958971fd36a71361ed0e156772272b26cba8b7987f27c3bc8c639361529bb8a2d4621e11ee183a4c28c712a6ba19e8b4d8a32cec71e651be445e2273c3e561c4a318e31d526f83acc24cf63cc921ec539d249698a49267f09363a3d521a61b6799ed4e554bac51b15))
(br 62
(br 126
(br 108
(k 7 5 10 0x1031f20f64fd16f9798930cf29c7ba7bcc8393ed39792f0ba791e6a90f61162a6578379be626af0ba3cdc27c9492c22df6179be4f213e24e92f98294908b33d850715f2b116548af1ee5683cec8f8f622caf7cbce26b3)
(br 78
(k 7 5 10 0xeb1d63ae42a90f646c8dc7d0e8b0ee9683bbfe66db0a4a3f13548a4cbcc3911139994733d0f089c7e42485053a4d2772532b45ce43e5e63bd563cc89aad520a220e7949a141f9ed3e33d13256930ee3dd3c144a63da7db6af099819564a473913a4ccc8789e9adec228af948f326e674f6d91312d6dccc89e4423ef3267034d8759e71f1e654e073341d3d521ac20db69708541bad3ebf)
(br 103
(k 7 5 10 0x22d1b126db02493c24915b61b68dc0d3ebf2a227c924289f19c85a4874a1406dd3ca6e9288932922abc83b222e8db709070eb36c8e7095ef21d679cbc55c9f298711a53646c4bc0cf3a7b6e023cc5f8ba2fc827717e4fc0c798f36dabe52a9)
(k 8 5 11 0xe111363afc385162fdd3351a67996644c79a5d7e451165788b249d43b97e4bd0309f5f90b1363883d845f9ee42610579ec74a7c921f679a48749e43c841d5e794fd248b290f24789731eae9688fb1d3644c79a0b291ce39e66d3598699e74f272a7ca55ea7063abe5e3ac79cbd0a36c42b1c4c8a8c0cf30f6dba781ae06e942abe6a042abe2e09339cf2af9dd845790707f6da0f5f0af738e76dd850b359089f13e558fb979ac578b38d826d8e4fa426b81c5c3485d1674b3f85d25e9b53cd6f315e1fcaf4b45995e4fceca613e6b0ea3cd1aafa78710ba6b1a48793f034db6d5301))))
(br 130
(k 8 5 12 0xaf4a422c459ec9f0af4fb3e524914d8082db4d62850d25784055eeb0f334b6d033b9160f65fbad3e9d1b213e589a61b258bccee79ae845ba44f97eeb0ee0d24f5fb6c458930d2bf6da6c1ecee4a48b0d248caeeb5587f26d621627727d1eef0e92bd3ed34ed247989d698ef13ad3a48798f3968f331d0ab10d3132db239031a67b4fa763e1264fb4c40d363cda74908b7991f27da6af09f7589f3cc79c7d361eda609f42944799e692b36c83d8ef9d87f3bc9f5793b27d66eb13e3bc3d87b31abe9e23cb34db6c578af4598e0fed92acbaf380c8425b277989d20e96a15a631c2c58eb315e4e858abc5d90bce3e0eb3bacc3ccaf498f35988531c9c2760659a6c918c65990a18d1e10a9314e630f6498b6984c6af79b4db2f9)
(k 8 5 12 0x2acc71569d1de3bd56545b62646c9e5670f0ef4ebec29ebf4cc0c8186cc4656d315121602206d35888fb6c67afc19e855fc0c478db1b618edb55d3c748b3289dd0b0111711e512adb611edb5fa748b3515e16d6222c2c4c6af6c89b3641fd5e4ada6b14289d2bc22e2227563331d64ae26d947be46c9621b6ab8aba79574dc0440e9e40e5627d335fac495936d916255d0f40c1cac4a64d8ff4ec59c0d7ecf8d89b246579563ae5e6b1a6045919e5569d16681888cbe4612995aac87accbacf09b80b65322bc44e7657a745791b4d90f4a43bc99c6e022bdf73b6dac41371b7f84fe47019d8b188b3c7591369b651ea9)))
(br 116
(br 78
(k 7 5 11 0xa30eb0336c4f88d87fa3546536da3c40db69b07f349e622a69266561ad4e4f81faa30fef3348f34cb6c79814c967975a0ceeaf1061a53620d161e43cbbc9b3baac2c4fe39c51caceb7e83aac4479a4588793f8411a5fa77242991650f3497e83f507170413c962533f915b6106519e4818a30a639909953ebf)
(k 8 5 13 0xa4b3c2bd6625c2ce1eaf34ca61e667acc4181ed670f3fabd171502be2edb87845abcae92387acc1d6b31292871759c3ebb2b22a3447d0f388db28c34acc87abd9e43d6247c5188fbbe530f2289fb6c52e2e28e4648d1f75d066b1d2c640e022366dc04698bd94c9ac0db6a7a7869927159582aa4c5791775b3c6d9a69b2728acad5639c95a4c6784ba4e0675a7c25ca19fc949278aa4d5edb5f89989f5f9e494a9c48b3c1dca724c4fc555e519510cf11a6f578759fcee21e3797eaf49ca48a45c9333ca70915399e11557a4e5627c9333cee22e9333d7e45a48958bf8d88bafe02af11b67a8e6a7122e4546d90f236562fe2aaf49887a36af6799566fd))
(br 128
(br 56
(k 8 5 13 0x20636d5603ba15b68f578970db57a15471d14f5f90a21edb23e7990f6d86ddd606bf4b8b31cedb12e67518fb09363966bf12643d2edb2155efd11b8ba7e4fe5a19e8f15e48dd626c6dafe368512646d0aa313f8f87f2ce064790346d465d8e8873ec25d7f0315ea5c6c33c932373b0bf57a7f1f758ef7d8a5cec46ca35fb3e071d13e147618d89b1464f8bb4116631c6e07170855f89ad84d25948bca49f93f35da65ef30af7d90643c5d20ca62aeaf4b44dd35ab84f8ba6b1fe83035f90f0c432a7c25e065d4d8439067523640cf2579ac06b2157e538d93587851c0e2e7fa7b6dfaa9)
(br 50
(k 8 5 12 0x1030fb9da1e79b6c47a7c3cb1c14c6da6d3a36cb0bee6aa30937e899a3c3f91e9b21e7394f26b4181bf5b64f83f53b351fa2766a9f5191d04d9fe0613f170993cb6c81bcd26fd63afc46863afdfa1b64f9fc43e9a75bbc4f8f3a388f9dbf64227c3b87775bbc6d93f4d1035f94318e585b723478fb0fb8ba3d471d11629c49a74d609f41bacf397849b1d7e07a8b1f679b1c9f51829afc3b9e63194651c4fe2e87d3d1e6921e996dbf66aaf1365f8cf24df62fc9b6d88da342374d4d9744d89b106bf33bf5e62fd323648b15e83057c7562930939799e2be46eb0b14e8930ba9fcee9a18f2f2fdfaf32ca3ec46de68d06391d5d5e13a9b08da369eaf266bf9d8bf41b6d1e22c8da341e57e3644d8cf45d7f03ba8fb36c6cc0e8b1d11e3cd1b13e33cce50637035fbf546a9)
(k 8 5 12 0x4eafc59855a6d3a2644d8996d86d91ba1a6cefa6cb49d8308d2776da760b21048cf6af758610fe690c247c53349ddb610e29f035fd7c998b14d875a158e31c45cfeaf15e8bcfd336da3c40cfba589d055b6e9e1b74f8bd2d27a08db2ac9b1ce34afea2a38ecd41b31736e3617efb48c8d8bf235f7170d24cd7edb4787f274db27e4fe5a3ac2be9a694ecbc59a35e636c46c5cfb518ab24ebf17e9b1d62cd0e1f675d5ca7c0d7e2ea64998bf8d9330fe63a6cbf7d9332af232460d6851a65e9b2fdd60fb3f9a43ed365fa15b68f0bf1563ecee53348419a6a2156690d6858da8e3aa9)))
(br 103
(k 8 5 12 0x2ac18c87a4c996d84cc7446ca6252eb05d87b6c42c6c8afd81875c1420a8f8e89b7eb6d56972ba2571b10a835584150afd0489adfa6723e3f5438188d105428b6fda491d2ea5b09f7e8538ea166b1b59a8c8e883c0cfb1f7154f88dc0c7ecd48190f8d94ca491b7ec1c46a3b2b23a47653055987ea344291b26f177e89ad8446cae1eb36dabc4f91b43869378b31fca323c9787f5f90305bb2c6d0a46c8d9b6ff4790321e81c6d464d8e8559b610f0f45e7e1e67fd9636bf2764bc9f8b8ffa483ae9f17136dba0c541aec626c6dacc3ce3e25e06bf9f821d635fc0e3657ca5faa9)
(br 83
(k 7 5 10 0x41482b4c26695bf626455a6f92723f48abe65adb1053d844d293ca4dfac720a2071739dfa09395ca495c4c24dfb0563acc4adf223b2b3e60a414f34ac8d2560d6938983dbce5efd6390f091c56571311d94c15664ac63a351d23a7da9e4a4e18abf5b6af)
(br 73
(br 138
(k 7 5 10 0x18f071d648e5e185b636e5636c31e86f35fbe444d8e6d8c7838c72265454944e0e6dabd668d08bbacdb6384fc5c8bb6d2f13e6b548ab2bc55a6c6d8db949139dace5628d510a34f9cf4913ea983829b6c59652450e7a086da0e53491b625e2679be57efd)
(k 8 5 12 0x26db62fca381851b6c51c0eca28d1a21e9b54c7440d4636cabafc6d93f475789f18e4fcbca32064ee56db20e40e3a18e41eae794fafc8a1469f028db765b1c3c5f9059dc1e6a2ccbf2a646b844bcf2518a35fa7c3ece1a290315e51b6ec70f09f7583ad3f05206bfb19059dc1e923bc4d815db69b87d9440e0e32a7d52fd0599b67b5f89b13683c8df22a469a6c518b336d5ebf15e8d8e897c1c5490757aac4bdd631cd355a6c13e6b7587ca3a94bad0e2a4778992982acc2ce0a2462e2aca325caf7c8af1dcb37989fa7c47451a7cf227d226b22e9b81afdfb1f))
(k 7 5 12 0x1b6af17e43c57bedb7490db2b93e23643accdea90f959843aa54631c8bacc59be47cbcd7e18449de6f96d8f3152504f359c1c4f89b5247fd0c229e56621d52a31d631c8bace0e79afc4ed4649de62cdfedb2ecb445c799dc875989f13e5788742acd463e51f16651df2f339d7e2bc8ba76b31170f70f59a6c4b8574295e73afdb6fd))))))))
(br 116
(br 126
(br 89
(k 8 5 12 0x2028b13380845abe52790ef338f6911171439ac6d9e4d60234c958a745e6aaf949c445c57c6d9e4fc8bcd6021a70325640d1b2a717a1abe528904ecfe67c5d4629da621e24d7e83ca48b9434ed0f8ec56ba214759a66d0af49915a59149d90a699be9208ac5e764555f1d27636d0f0de87a4c28e2f039bca43c90314e5b14e379173b876ce33c89a071710181b9cff458791bc405437794c0b55e145466b22e19ee71edde2bd1589876772144db427c9dabe2e2c3179a84d513170f245a8cd611250ceeaf13557c6d9e112e70db26b174489ac6d9eaf538d48b88bcd436e2e2fe6e22e719590d5e0eb44d2673a2c4693e2349ba7d5e1bd3539c3795141dce8344827d22af49c5e2a049cde2eaf0dead90f9bc6d9e65)
(br 85
(k 8 5 15 0x40446d4f3526d2b27622f1f69a245044bd3b17759dc25e9d9c84e8a1a8cd36d9d94323c898ee8957850ea250f0289273490932fce244c9fd0c143579471d506433b44db48a226226af97a2450e5215f1390db53253889c841de424512697090c4cee949170898bd0d9eaf3eb6c23765a190f3fd139990f0bb1780869ce445c6a832729a8ff909f63e24c87ccc4cc933e88eb3dff4304ec5ca19267d8fbac4b939133334e927133b91b0570ef90e053f3ac8090167c6d5e45469c849aa524d59e7d9dd0c8a83ecee67131a69a88d9a72922e2771769a373577869cbc45d5f4322f3f1538b9ff6d12f779fe7d90c7d120798fa2624c6986b1f77a249493522ed38f9f6568b)
(br 95
(k 7 5 10 0x8ab9c20cfaeb0e71354c8654ec5d4628c1ce6b8bce52623e73a2ea311f80a56933b84ea6f1709d8bc7c236a38bc053f0310643d2624c9ba759e27424cda719989bca499c0425c9bc0caf94c3c9b92980c6d32126a089323683739fca19379992180c0c18c7780a8622b2749abe2edb)
(br 109
(k 8 5 12 0x135809dc3b85f1dd465848505515e8654493d0ca62f49914948510cb3b9084709e659aa648b83ccdd03a19de2145869b171469f873c5e07358091589a2c8087f8d8a3cdc46ca70110a9d22a809fe2e10a4c88526a8d22c5d2645c8ba16268f10345c979de420ef179a824c843baa7359489b85b8bcd4949370b7179a9159e7d0f246d1724e8d94c4866b03a7811a93c5d2614d1743242485299bc0c8bc4d12a7)
(k 8 5 12 0xd30a7b2a4c33c23e67ced0717759dc81a523ad2933d2114969d3cfa2564bd0775a4c16c857588dcdc2d97d1323639c8996e765351877cac9bc54899471f69a24455a60898fb4cb64dc9ba0ea38d88fa0e492925263e47cb73b75a0e2e9f11233dce414486031789820cfe2572944a7c899de404fa930898ac1420d468d91b90b3c4851d1073544826b3b29a0c0635d9ba259e28c1f66e28c31d8d06cf24e521133713e44a0e2b17758b58a39a84fcd51317085282559a8a3485cf0111f4f8770d63786b1bcae47d3e898bca6068b)))))
(br 142
(k 8 5 13 0x4ac4aa6c6da9c24db6bf09b12367cad2a26a936d87bc4494923879d71f080c84fa9377aac6d89f10f3eb6cda21e4d9011270f8bb6d7e1fe87c84136938789333c44eae3ac7b9f6767790bbd569d1d6116eb15b455670fa187b822676930933eb6e3f0f08b879ee5889321edb8f8c5de1b7171668ac3c6dc9c89889aadee46c2ce371780bbe4219e95acca29430b9d0c8f3fd2e2e13f45d05d7019aabc9a93524ef70e736936cf5984db3c67cece71b61b7019a832b3c8346abcab4590f143404ff214d49394322c958a92750e1e4853513557a2d1380cec6d96615edb80b9c5588295f43a5895899d71f8ba8c9592947dde2268fc5c104fa53bbc45562b3368959629312625d631f4a8b30fa22d66651661633b89cadeed3)
(br 138
(k 8 5 16 0x2ac73acc1fc9f698a1b6c69a7c34d3e6f5789f13eb31662cc9fa887117e588e78d9feba1c42ce0e23e1e27e367f22a8c4a883ac566d33688da8c9513e4d4fe1fca61cecf224951079da231b518852227f69acc678b68f398d754923687b3cba0a63c9bd1220c937384d48a896d849bac654fabd1a15e46df43f88f4983fa25470f09b15e8d8093711b498794c4491a9382c46f83a0dd669a7d3b172268d9b646da615edb4e89f0f346d5eb3a789d4da9c4183f912f393845cfe654691122e9d55887c44f3276799ec69b9c798d3739b414344de691328f3146694aa35668b)
(k 8 5 12 0x57880d2516cf1161359dc5e0245d7e20c4fb4c27d06a320669a9d624ac4f94669ca427e3e67afc2984194da620d4640c2527f29b4d4eb1ae9b4246ef9a8809e52a33d7e1b6798b10a69f8188ba19fc3ad6227c4f8f652ef031b6e3e0d28b1626322e40e3eefae829edb3fc7c6d9d7174289bb3c27e9f2924cd55e13e7f0a1cee6aa7a148b8b113e6dae88522eb113e13eb13f91627c9336d766b1f699f433d438d9a60cb1f36c45b4c459b629e7787bbe521fc57bbc8186f28c7919f398b9dc499033adde29c7d69a7c8b0f253916268c69234c51c5c41845ca6b13fafcda9d))))
(br 128
(br 126
(br 109
(br 50
(k 7 5 11 0x21e9b08f4ca4c2661e7389913290d354129e8b88bcde1f358188ba0c8bb9d5245c45e43371214ca4d8ebf047afc3883eb1d1f1d11779ca5524bc89cfc94cdc44821a26cb3b11e0aa3bc634d44c5c8b97b9793b81845a249951d3e4213b8ebec1468b1333ba793b8ec0c23d7e13f549a45193b478c69e10327e0545117410a34ed8513171464a6065867628d29a7c3e6aaf)
(br 62
(k 7 5 11 0x4b487d3c40e1e9b22e8d92fc892d252969dc4dd04ba4ec42b1d12ab0fe43d36b314122e6e477222431346d3e43d57227412269f3b92f46c63c3c4eeae56e068791d0ce2da9c16d3a429162f3509e2d85b3b87507b42a2c3c877abcedf7214491746c8d98c8d9161ac573d83d9dcc62771d0a2459323dc844597f27943a090f3dcd4a70325e949298dbce9eaf)
(k 8 5 13 0x29c538afa793f2921e10aaf8bcd415f357d88bcd57e047abe9f1729f0a350fb5493f45c4da760a94dcfd17a48afa7c3e5244e5a12930afc59a8c4b91ea793e26d2653cfea999db487a2e50c4590355d5efb43c6393b308ef206af458ef03b411df61bb8e72bc73a77619fc5e6a39c4cc4ec3c42857a3c7729d3b179a91497a6645c8415f0f3d87b15f1d23a16cc70d29d53c5e6a4bc739473315e1e43db1d4e5f07b3c90a4cca755a2e421dc28e728c27655a2c28ea73387ca42aca399857cfc4fd5e73a2c28d562ac2196d5f3b8bc86da89)))
(br 121
(k 8 5 11 0x29c7d81c6c31d4f130a393949999274cd1222d4d25ec717e3688b045b9e5f4d54c5ccb1517e27eaf59857a9e062fc51acca7aa63e2fc5f9dc6394945cbc518a357a362f291335f853cbd8e2cc3ea9f2f0ca2a666bf8f845a8c24c519ac2b75144aad8e112ab2bd172f0a3146b3358b34d8892bd16e78bcd4598518f6fb6382bc9e3dca43c93789a9d160d2c721c39d173f11733b68971ec1ed56579dc9b07f26e7e9686ba6863beeea5d0ab3ed8e1dc45bed5e893e8930ee4dc35ccd4611d5245d8ebf1161ce8b4483db1c264aa8b7dabccb21)
(br 139
(k 8 5 12 0x790d6a910a35a7c09f449ad5e18e4f9ad7e12f1126b4fabdf69326a252794860624c0fe6526b076383fa1e6554c0d7e9b05faa55e2434363823e7d2e841e7f2144b1e2614b3eaa636ab107504fa2bd3e1fc484d6af0a0afe6a87b1d1231ca90c72bca735c8626224872a49093eaf8dacc9092f27e8713f039a8ab039185662a5365d53cce152fb13e6cc4d1e11eaf32817424cd6af7dcbc8d98e534499ac419671b0858dc0d5f2109f15623d5e5393fa993f4d90c4d128b15e40c94bee8e0c33513e29aa44c929b69b4d6253858d81dd56b6ca44585794c6795e8b1a96115ba08d5f735132584b3c193b11615eb39d9aedb214488f0830c69b13e47cee27c6d127354e9ae061ac56e6a9d7d9378dafc24e8e3193209f4e9ac8b13efb9aabccaa3)
(k 8 5 14 0xb2aa42428328d5f4f126fb0a35993f0cb2157c6ca088dd057e4b95e10fa5d05470324250490d0d5622451abc44a4c2fc51ced522fe374117e2fd2e2ac9f54ccdd6225410bf59832a2c5597f4154cfca388b9dc862618ebf24e5fa4c4d55211249a2ddf3b050e6ecf14f4f83599f4f0a78dd35172f157a6cee4225e932fc4f89f9da8e6aaf7d81bd168928e29e3e5448ba7a7c50536484459474f57cec14689a08265174f0caa357828cca993ed7ecf81c744cca326a54947432bc9989b4c89ba7afe3a116af1461d57f3390890aa422c22d125a44f9acfb3b90c0c9983aa0c90a65522660baa94cc7606bf0891133f8ea664d515a0acdd6e7))))
(br 142
(br 141
(k 8 5 12 0x28c588599c54636c59c9d7e85166d9083a79678502dc5c8b579175988bacd362ac8babc598ab4da6412eab3e8ab4d8b31f68babc57a761f516ab44a15df2124e5f8559332d13626d7f0351a545799e3ed3e08a69ba89f38855934418db1f721579567da78939357e25e7d09a52cfb3b22d362acab9f72115f1715e6515e50c91abdb64853b3647d94d574f226bf1f622d171f721a193b91a6d1e1213eabc505574f1943fa9e40c7e3ae4ebf0fe486761fd3b3e95322e7f8192f4ec7d195b29b4c891c0c5884d429b20be0bf26a16ab4117e4d99607170ca8b1364a8ca26c95196863662e10abf81a6546a9)
(k 7 5 9 0x2a463952ff14f4b8a78c35163bbc48cff54c4c548a945849aa55efb13620a5fa6d8e24c4dcfcfb7791310afb13a4dcccab8af329353b84aa4d3323e9ba8c8d52eb26a156ff152f715733458c71fe899d6a94c88b15749893265eea9054c8686db0a94c957357d8469513655333038a7e6a9d8499964efb15298b6e2ea3))
(br 130
(k 7 5 13 0x1070c783acc2ce4ebf1b64bd0724683a6d8e950f718eb33acf620f2d0af91bae5f3512a4b58e898a1b6c5995e998d89515e365661958e31d636b79a9c638c777890a8c25a1df4d4b4aeab4cc8dd603da665ac718e4fbae0e2ac55a2c5f822cf6afa1b6e364d56d15e538a346ea72d135579ec4a916254a38fe7d0ab96a9e46c779d3c938c704ea8c55abe6b4b44e0e132a72769b143369494ec563717)
(k 8 5 11 0x2fc758952a455ccdb68b13a2749d8a945d36e717045a8dfe2a67e53446845d3495a1a24bf6d89d0db234b11169ba488b0b15fb6d534d8bc6c639ce9a8b34846396661010a9d4fcd5d608d75aa566e79988d29a2a4d9a1cce2f070979bd522cc2ad4f37aa4d246831cd3353282a5ce9d18e39cc70c7979be2e28cc77d84da25174d2e8e707f5f93b4d98e599846397e5344db9ca694da8a362e7daa44d845b1e5a1161ecfedb4ea250a45c73ccc0fee78baa4638c77d8e7539b4639b653cb41471714d449173ee6adb57a34e2f3))))
(br 152
(br 74
(k 8 5 11 0xa3bcc8b1a679a0f1707f7d81fd16a359a34136ff0e743bcd1634cf323628da7078b828de71707f79a2d1a2670704dbfe368b3ef125d1263cd4e3fc738a334e2f070de39d4ef3968c728d1a7119e225150d38fa6449cc7115a7a3ed355a9de634c698d3bb9217ba660f0521e3fdee1ff1f1531363826d26ab699032072317e931a645869b1df6f70e226e46cf11643c7fc7ccf1a6f74c8f77dcbd4633d2b19e4bafc59859c0d9e40da69922e7d85593351207357b9032072367a8e371d)
(k 8 5 12 0x3dd568b226c71f613638c0d321667f11f8b9c48a3ed0317e9b908ab0c7a188b23e9b81c5cfb7c863a6487c5c4d5eefb97a8c6d9561666f579033dc7117b81d6c3fd0367d0d462cd031565991781b653308b6c9660fb42bdd5eef9084dd470f1470318c4589959a06d908b5189914f4b575661169918e06f79ac6c28eba45cf363a3a468f71f71b05f9bd670717e2cdfe2bc57a2eb38392d79d247991613f1757a3b212e88ba748d89f4ecd44fa3b2142c54242d32bd1625ab311f59b4c90a660e0a77c853a2da72d1323b92d45a75e64d4819217b9492adfe831b62cd3711642a0c96c7e42991b64755643d6623adb1070345869c1e2a1a7078fc5d4705))
(k 8 5 11 0x1b4638d9758d9698d33662f070e247e4634cd9a7bcc34d1f0d995acd16162389a72b5383cc446c83cb668669bcc1e4d934de71f19e6cc1cfb5d0b13651b1a71f798971e6c71b2d3838d318e2c4fe8f28e2e1fe9b19f390ba0bb1f4dbcc4e5a6ab4594334c1edb207b6cc6d139c869c7ce2f353cb4416561f67f5f889a0a8b3ed462ad1b157331d628e87170b146bee0e49d072268b20e146a97d87f45a35e625abf1f6a306f1f2a79691af30fe4688d8b88d7dc1ce21ec6382c58f2b41d667f1ce24d1e24cb17daa47d829de72b18efb5888f916b3518a322c0df07338959a516f3162fbb6a362315)))))))
(br 99
(br 108
(br 121
(br 146
(br 62
(k 8 5 13 0x34c2ccff132568cca4252fd5192957cbc7b9619784b8fb43d85a61aca71168388baf9fc9187925b0537d3d660d330a4cfb0b68b57be4358429fe4e12c870b643a8c7ca15a60b67f20f6b1f248d422dacc16c879692357a8c499497d87da1c43d3df2d38aac49394646499a8df6152a3358fd455169f06d95a324ad5e52c2e9ee578af9dc64414de4ed0f4f06f2a5322bc7f49cad6649c578404b75154d3c578af2a677190af7e92354447bdd532b518185267f1f209f3fd2ca6af4590320612cb628d0f4f0872bdf3390a893eb181c65a71d0459ee612d8de34c9909969c8d5e48410ed3308da650be578fb438852984f3696d627b)
(k 8 5 12 0x1b4e13f4588af9c9ee3687b22c2d916f71b6ee26eb15387bac47926e40cf7a7a1c053a06a34b7e9137ba2d671d15249c9fa4f1d099534f707598fd47428e3aa91fa22e3aa732c041b5f606d8ea14b60f25d0ee3f9b5263e46f2271d12d828f2fd07712b9690e8e475ee5d11e3f87e9fcf2d3578378fe852324983fa4cb73b03fa26fd7c8930bb13226a78ea2c1fd623f48b116af0f22e8791268b239bc4590a7f8ecad660799f8da44d153b882cb69ef922653d4e414f71053dd029a9565621cf769c744adfa4652b34c95bf6a629cfd82cbd56a10a97d83db851641da60f61ed62d3829110a714e55b0856ec23da64b169c165a4a422cff1320a9b8da56c94c569f2f27c94932439edfa95))
(br 126
(k 8 5 13 0x12d21c2ecbc27e0b150fa45df21f52d97c4c4489b93e56e5f350b3a5ca65615e1034f8296c2cd027b1469f0f643bee2a14e3bc14448af95cbe269530a9794f4385197ca74496d14e8912bbb94f0f633a9e5e958a8a3d4caecbc266a64aca797b8497a3a29d477ca842adf23e54e7da26273126297828e6a0f6fb9fc9c29e9f2f8a84aabc53e9b2f13e53e5ea6ce44bc6a10e8927d2a28c54cbccb358b8559135394d5462e890a357d3e3b011122a7171124994e224a4974ff5f0a78ed3d663ed3711253ca93e93732c5d0e292fb21c53e6e17c49a2e3a6508157896ced524ec5f26e54c063a1533717e527d518a928e7da34a72cc22ea67d8fb54a249b89bd754e11655d4d430f22a5ff4b8bc76261ac549949d8d324d5e7d11632a9e5f19)
(br 142
(k 8 5 11 0x105126215667f206d31ff132662a6d321c4d5fef7a7844d3221482f7166699e65645c3dcf622717599fc268a38baa45581ad56878b8ab53a3513312960891fdff4b8b855a1e664ce6e26eb326e23e96a11667d28621e9717899130b328b13428599b51388881ac44688144bde9b2b0d650842d3d667f88589d2c3c94b8987b22c8d44aad4f191521bc93093d0e967b1138baac07ba1c5cfe8b0ab1a50a29c51c9d3385448ab12755893d0c45cde9717050952ab42cce3229a7b0a38ba2ca905d5094d4485d54aae9f01)
(k 8 5 13 0x9089f99c0458a842ae023ed013d84fd53019793425eb12cd423ec3fa2cd34a92f0428fefb58a869a6d1521f7132e8459a459976022c4588b1369248092f2689f2c6da5d508fb20226a7b268fb0928ba5a8c8c855cce032f44d120f6fb14e22cdb6113e588459a6025d4452b2d1137d94e2a47d99caf1c33144824d171321c19526b15092920e112fb9a8b120e21df610f2945dd4bb494aa34469523ec7da35621168d508998fb89a93718c825aa354d36020a4ca65a69c647cacc924048cb84292d3588539f6678c87b22e034d429f45992d11683c5430cd51a48490ce48a91707699130b3939f489a6a2aca7abe8390789a2d1b49508459233d9667f13e3d89ba9c3d9574f96c9e0305))))
(br 127
(k 8 5 12 0x1314abf4375263e932d30d3429117d90129a21e5143b75329b0d64a880832c75ba9b4c831a6c4f9ac1138f99e7647c25b3b89bf50e5b3e80ba7d46d24dd26644a7d117da8c0f625526d3838fb2731d08d7dbd546b1096a6d13808f714f6996b1a74f98a844ce9e89c063a2a469a56224bb1d12a448ef3bc4dba1a6dd23a8b1de3bc44dde6993dba9907b6e9f645cfb8c8fb3dd1a464f569ce46e88a91a674581de7789b75323d4dd384829ea8d9ca554629c3bc44a354628699cbc8ca6da623a8507745a5aa314646a5626dd8884662ea122a8c91947c8cc5e96116f523e8cb765e890518a344a2e2a8ba5408d214b6a70818e91b175092f116117394999c499314ca8c51941283314c9dd2a22c8ec5c54d042551699232093a09dd1623ef92a25069629cc532a344c4dfaab)
(br 130
(k 8 5 13 0xfd0fa48c1e51a934a88f89b4c3dcfe8890325ee10faf551843cec4fcac43c4c3686d42c1c4b89790a55a6b122644e220fd4a9ea1fe4b0312533a571322a92870a544588b4ca862707069d3cf58186999ca389a1e761bc5792a5bcdf250530d39da1c4ecca7b929eb030f914e791a699338875184e6a614658d2ea32583c4c28e4e6985883fa543fc94f6444df0770cae2e08f9ec4ee728fc5d2b07404136f94c84dbe49da160e13687518838e18890796a543dcb16986523f0728dc27d3dc9646b31360a73da55fa404254b34c897a869a8ec964625a26cf67ab4c1353626c1ecb34ca5a9506d3ba864b237b829d0221f63308fd1167ecbd4655c49941338fd97a64a39288b0e145a8c9c86d70a64ee9525e1dc95cb5c245c97897cae2e4bd4e6727e4e443cfc857c91d4be57257ea8626ab)
(br 112
(k 7 5 10 0x2260d351c4cfb252270f24a8b8b3899252c44a8ae9f4a2cae4b1769c1c40d4624f3f2831727623494974858bc0c92b4e0ef511f4543fc962e0a5ce52a07f12a6fa5ace4b176989945c0893da544ecce5047b94bd62eb381931046c5cfa21e5ea31429689fc1d2b92837c9422cfe939dacc9786743c8aa925064b2f95845cc5250af3b115496572f5088f8a3266762665f3144aae26fd)
(br 110
(k 8 5 11 0x8bc1c8b9fa89089a3e4a25c47a4e0ed32524c93b2069f3e9130fb077da8c41df63f4438f73f93f2581a6c12f7ec1cfa1d4994488393ea37d83dc8cfb1331711e45d13131254984c8fa7b9189924c4bd21449ee2f0769abc44e2207933c4c1363dd3e0619d0f89a1e7644c549365187789c9414647d253d996764dd254dc464644c34e771111fa787934e9689bf62eb3089a184950a8728e4628c51ccdf64862e10afd1fa49c49a5efd509dc8e9fa1fa409dc459d5461438fa5e27c451d12f3ba3a454ca2626ab)
(k 8 5 12 0x11320689a8c47ca3818990aa2cccb3b1328709951899c2aae26fd22626e628390722f0325e2ad4e4ec44aac9d9f62e4ee2a194930994eedaab98c4dfaa111796881d3c9b20689a3e3a41c24c878bc0c1173b1dd662a63b99d560feb324e0f137e9152463bc7ea0eaf4982daa50e48c47d3b7ed850759c4c07b28e469b7b853e9641d4f9d9e5fb030af5189f48d36fb13b51e2e087b6c5d138a89187b8f79cc76770345e9e48c4fbec48c9dbde3b034d92f83b4cfb25))))))
(br 110
(br 109
(br 126
(k 7 5 11 0x282af15f191122a84c9e57e548891c42848b9ba32690b186bb29e57e618b8714fc2666e58e4aa49e425f2b5182aa568cd743ec96a6af0e28b87192aa61e9321e1262bcf624ea70f9480853b8851dd2699a0c4e5e4bc97c84a914281142fb1161fd524fc3fbed5e53282979431303d9ae1e90890abe720d64e4fe2aabc3586b87aa66b0305050a8928442942712b897ca5413483c8eabf30a4e2f01)
(br 81
(k 7 5 12 0x1330f071a8aac559cb2f24a2a63a257392572524aa98788d273192a48ca4a54c0c4ca4b0f8fa4c264718fa32265524ce1e43c264e2891193ed12ab9cc044c838516791dc38a3cc24d4992344cc651208e8d1e431863385193ba665e0f94a4c21d5327d92844a342665f010714c83e4e31f26b2f44c348f92692899c7c4c88ec7c853bce513195582e99c9949552f7)
(k 8 5 12 0x10f45d1f17e3088fabe867110a9b0f6428899233dabe3e891562ad190f70f918869193baac404ee23c773aabcc6f712e338f7232466466357a9c08972c062e3ae3e43c72c5c3093348c7cac9291cb2d898e58bd0ce213187ca4854d88554d52114ff0c22bcf2152672266109b9a5ee7994854d4b7cbfe3f5d12987c5c3c8ee1dcce4b6f210aa72289138cce32932268794e206a108e9350f7daa5ee464465f23e5179cbfc54ecb0f094889be5c27921444d31a08f67f5fc7c2050a1f72957a9c4d61a24e1e4bcf98c838a4c854655626c2e8ca9354bdd3325)))
(br 127
(br 81
(k 8 5 12 0xd310e34c85a096c34cd62524f2233b3dafc438ef1de3bd332f9689907d2fa2e26264a088d8997da6ab0a09c6564ee2615c6b0ca2b9252dceda611643a2422cee1c4ce995595224b190e29995d28689466762542253319a5b4c1c28b21d1222c9719d3215c92c64ae9257cb857e48d531394a4c0f31db58f51eb299588fdac87cacd62272907bb591f44e7627e567d0852b88fb4cf6995f92325719093948f9998f9488711f28c9dd3221d13135589b1ea4ae4648e32ab9791f3d434e3e8b0579994391a6c9190f7acac8185743e6643e566b08eccd361263ec4e761274d4ed2d276185377195afc214ee0c2670ce9911f89a04faab1034ac44d577f35aa64af7116728b30f73d87d548e2ab919f701)
(k 8 5 13 0x44a2e2645da611259c4c4e54949afe671f12923ed35f9ec2a5564cc2fcc35b698f64b49515606199aac92afc8cd2d26d38f92d394951419f9191534142c4e030717e52ca5afda624a5f8bf5992d22d131314b1533c90abf49c0c97854e4a795f88b07b8bafd12d38fbf481894a069b49847537030937b8389840c20c24d9da5d271f276f73db4d7e2245087744c7c8f93f4b6e701083a3ed345a54bf11622cae99c4b8e52551729498a0cb42552672cbe03130a98e95d8c83da471969919232174ef230a1308f910b192a4ef1392bdd561375720645d0c47d03a19ec1ed7e2bb13948ab05722cc343057309edee07b2157f1f7e9511571312a3cca622930617ba9d6699))
(br 112
(k 8 5 13 0x43c24a715786f15e2555f37c8c3d87b5f8bf95c5da70702feaf2524b0f5193b2a4ab83c4c10d88a553243e52a7014c8b7ea7c4be0e4c9175f9eda644415e7b90abe9789591c1c7e8a1a2d3313558d30909844ac8cf6b3246ab5382ae26bf0a71521f32144c5e064954724b3b1125fc5e26fd16687845a644cd32ab89c444c917132a98187d2544c8fb5f1522a5334ac8c54892afcf62a51a2fc54a36571769c1d271f0af3092b8ca1e2ac3c8f94c8f91f2ab30afe269785192b4995628ca5a4eca146b30c251aae4627c1c4c2ab13e0e27727c4f82d9f5f2935fa8e771392892c4c484fa24b3b89a7d2f1464d89357c8c0a93e8fc9799e3e4acde092ced26bf8984c899a066a24e4b1f0309dc7b4cabc4487ca24c26f91aae0ef7)
(br 123
(k 8 5 11 0x1132fc81a2645a7c266b6879372308d4490344c44ce2995fcec6985f91f44c4e1aab01850b3369cbc2ac4da4e762a65e15ea32969309fc6557231de6994334d7f3b898afa327b09fafa6c27d365787528c4d54626d32935fcee07252462bcbf27d259d9230751ad3f3b2469b09b9192349676938184da4cbf69893284979bc949259dc4c4965a4956d152b6a642d8f6499467d8f83d8c6990f624cb621461319f55e264a90893d8a0a24e24137c8d5707)
(k 8 5 12 0x1361132f558aaa8b2f28a5fc5e870721e2ac55c860f2313311aaf83957574ab4c89ca649c88cafca9928bf0ceab4cd5c3bd32265534151c4c22c8709916e47035188892d83a8c4588b7e88b51851a5eaf22d33135591103395f0751aac4c8995f8ef24a5f845ce512fd265561dc779325485722d56891259d9562adfabf51c4c9292d0c233995078b94717e4e43c8cf6d195fb173587e91a89132b33dc0d271f0fb47e220898bc0dfa34e5ea7)))))
(br 112
(br 121
(br 134
(k 8 5 11 0x14f2332f0f21b685968931219d9f49685fcb4faf95264a4ac25a6b7ca93252324fe920f291a8d12858b8af24c1ad2685538499f43e9215751717f4749cac4b88d0793ea254645c19d136d49b6c4ae9a07ea33b844afd26126d31e489429ae66b124a3b85329d2614f9dc94853e92236c9329d1325b170a7a793ce207d58ccc57926710b1a3836ce2af9192d2be5ea78c87f02a9ad266f09346a5454513968a890676234fe7d5492f10a19d266d81dd0b3f11a97cb557332a23e48d9692f04f38d2ca58b1ad9ec328612d91adb57c5c34d261ed5e46a9c579133b8fd4ec42abca326677b6a2d1315)
(k 8 5 14 0xa2c5d3117727cad87d142d3a5be57f25222988af92a9c3e88987d95d3481449f21c49193e24c58ace76a105fd7413ef75f9f67620542390bf2be2e968bf9d87babd6122ebf2784f966049bdebb135fcecfa25e7bd744693b598f729d1655ca497887b2d84558932ac9fa5f3b25afd42f91113f83f85b105268d37810ef720d449f92b2acef612422ccee1045f9667f2dcecfaa992836cec97a842352f50924126339bd1a7eaa4548af38913968b68850f6afaba9dfa899881fe26a10c22ccff4f089428bf38ccc4695e0912c69b3b0f948cb5663e4610f60ef2d598f9579fc484f615f477c88d33a4ce2093ae9b497be442ac47c8fe24d6658cecfa22c3e91ab32563e966b113e50d2751df29350c94428e236e4e071aea843dd4257a044bd5650c57d1db6f94683dc92a10ce35962853ea9e3315))
(br 126
(br 143
(k 7 5 13 0x44cc4a9c5c1e52144896a932153bfc458990f92d9fc7e14f2505b7ca2413250d168949cecce1f2264abbe5470ce8b3b8f95fc9445a244287ca14e211b470f28b44a9d571307b448255127b7a8254893d96dfe296ff12a16deb1729d3628ea7075449424d537297477ac5d27030bf11b0704cd2c2529b92d4c9f0791fe967b5fc5d26137171571353897c4c4f8bf7fd3c5f9351ed2a2349d90b1386c5d12d3)
(k 8 5 13 0x21e34e0e950d3167037a840e629587d0414295818a91a659a865606f2beb62be6e52e8f0317eb28bf3db6deb172a66994b052eca379c4a15fb4cadaca28cf6db8b8a90afa096da99c61f25242286db8ba1e4853126e958af1b7378bbd606a711245d25469171272b0de9792b8ba241c526093285373b7c943286b327612b3b45cc512ff6992f11253cc415293a1c94458a91c52549c3c57849afdea24c49bd5524a4a889f96e86af1470d44c5db628e50855a857f2513b498599f67ea9141ab859a2e7622c932629794e8586a262715))
(br 134
(k 8 5 11 0x22444df288844c4e5e9911305b5492b2969dd84f325518d30db41d1211aa92469d9e44fc1c1ada643db72f3ea8e66b10d33e877a267d1b717448d30935fc4c38a8c6987d51aa64a45ca908997895abca98bb4e0f1513652d13559136d8a5aac9197e2fd57131f2db49896a26ab0bf6d88b55a265e1ec3da5eab09f25eab448ab4bd3313888952bc97a245662e5594113244aaca08b18bd652a58d0512a2360b4b1568924a49696b191acc5893312a9949c0c448a907149ccc38cae2e254469f4890b33dac6462967b07d3d9168997b4e0f1f)
(br 146
(k 8 5 13 0x9d8777ca8c2c430aadf228283d443aa427ccb5331f096c8ea258858c8d3b12a27caeac4faa33c92d1a67d111126309c4da4e46d896ace47511d4fa7b2223083ea9da72f4c93b36c2acda2c51a2bb7938883966b13ec8df2f71ee0b6ff3dd462771147c548b3cce530720e4d497c1e524bcff8c88f08597c1d52f7698f722e465ee58bfdb6f5166498fa23d4234c3ea047b92624cfa23d435d1c92f07f11693a6cec2be5ed312f48d0f44db641c2beba6169a3c24c9a51d1348c698a690a4ce244c7a98490a4c1cac4faa38c826d46db035a3deed3107499b651a542263d51adb34d1e4ec19c83b4c82b1519f5520711941f6c25b91849d8457526bf89b6c4685fcee26d315e226bf4989e276d32262fe761dedaf717e58562933ea8df315)
(k 8 5 12 0x2c48cbdc2272d44844d132d8c88cbdd472f113ae91f116f750811b475595d91bde33112424648d0938c87146ace3e2544cd3125646b326288a46117319dc4def070994a8ab1ef11091acdef0750c141de7d8c895b4e2229b130fb290e22a41be260df5738a251b3123ea19339792f09f166ab8729c485b6a36773389c660f1512a1127d2a5ee1ee8abfdb6206116ff8ca1ef79c8949ec4bd1f29b49998a72329b94d42ccdeed38888bac4129369e4f6952762620de8d94a4cb18bc0c3787d1bd264a48d1f51224333054d4d1b1f1462433394953157f8254deab07b1c69a8997b4e0ef5)))))
(k 6 5 8 0x8989ccc2843ca35ff2b12a252ff539ec25b174ad42d30951ff335987da843ed2a7b69c1c4351a6987aa351e3e4868ff83a25f6a3))))
(br 95
(br 110
(br 139
(br 105
(k 7 5 10 0x4aa0c4aa4c40ba441e5a46c7f88adc225273c84b60ee55784abcc89893a5be4fe7b0c296a221fca97487fa0c4f9e42d9fd6e27c4ec9b27c9f2d12b2a65af34eccc41cfe2dc8dc84225e67f888a92555e1fc3cd1b3896c79abd3a52539394448e29f93a9f0b61c4262617ca64fe1ec0fef930a64f29549ca4408e52dc937f8429fc40c1c728fd3cbfcf624c2c53e27c4f8e4eaf3958b70793dbfe771f)
(br 87
(k 8 5 12 0x11b12b4aa4c3b9ec4e51b3a4aabce1adb090a7efd89907819c2089112a9378893a4ee3e47c9213f53a779faac53dc25989cbe5567b798709670d092ba4fe1d293a18a18589fcc29379c0db71f29693913385661627723216c931529d7eaaca18957e8494ee9d54cfc495c34b0b2c95fb1b79812f30a64e949c3c799415990f49bf5b7290a98986b141989fc3d8ee4ee4240cff357487f2ce3607547c0c23d5369226819ddfa0e418cee852649785b25919309314d4b1a388dcfc94a6b4b3f97c4d4f61fb3f3192125e94bf46d9560ab4b3dcd4ee1c49925efd4a9d5e701)
(br 63
(k 8 5 12 0x448932367b2c5d2db2023c8f98184ba5880ca63625b2b206799ac40d9e4a50179c6d6646d03202f34d834bf4232cf7e8f54b47ab951f3343c748f34963e1025065b25678a09ac988e547ba4f380c0c167257ea0640d6213f98c0c479fa4288529932f580c6db6a923623c42c6e0644c49933037c85f1bcb30814d903599a41dd264796eb13e5e63a47ed0c8fa66f311e1dd333519e24d1e4282670d79adc74a4d322142451e19479245fa24afd1257ed0dd2532bd9426303478a7a1b1b0a91a449d6d9f039283a4a7aa566455bd049492740e4a3d486a52e921e819ea89c951e4b4771ac89896c343a9de66535bac5b69d)
(k 8 5 13 0x26d9f1b0b2b3e369d10649846e028f12f80a155233c3bacc2151f330a92ce022a4b399cec12542915fa934eb6c808b1748e94652636c4191e1fa505d28721e8f3593379c04928771f2a1cfde626719495d2b11fa92966cf54827ca67112d4c5e636dd33313e4cdb646d9e7cbf4b2ab2549f23fd0a36cb1748fd36d0147c3c6d88323d9f274e883137405fa4d51f071204d7330e2595017eb6d063f4f31d2798f30fd87a3db7334da749f03))))
(br 109
(br 76
(br 143
(k 7 5 9 0x12d3bcd42664a6366b106693f99ea90917c8b32dc819f2910e27cc3cce0f34be6a772a5d6207533e44d666b71013e4869ae8e831f20eef334a4cfe9d2824e86b448f9282633f88798c3e92a7f4984e61a9b8e28921a3ce6b013d89d0630e27b79c0454c4e5eaf)
(k 8 5 12 0x24c9a96e7726a7f0ff12781ad30d0b78690392c3e6a692362771b7fd04878938986b24e5b9566786cbc898979e44d519929861e3fc3fc4c328451fa6530c3d2e1d3431074f2241fd5ef309734bfc549f31312e2dcee2cd5e0c257bf47f49c3d3b2904d4d72d8d8999fc2672f9aa5e1a0a64bc6dfe2a72509792cbc599065752f3b0495fa8ccbc8c8a9d5e4a262fd4665e454ba4e1e46d1907192854c6e622a633351a4435318dd0606cf04ce6a913fc0a948cdde7038c93526a99cbc4b93a26a9d3b8974994f57ca61e0c2af2527f12d5b854bacaf7e8ff410fda0896bac435269797cce2620c7b13999cbc408814b8955784e95f2f0ce3c9063f9a5532913389a52252eb5b841d3c7f903b29ac81b3d5253caf3fd063701))
(br 62
(k 8 5 12 0x11321a3d51e9d12b11f19798464a947c9626af1258d8ff79889c3d5e24b1343c7fa261de1e974988f1c425ef52ce9efd24b130af7e9d20e2fd15f4f92c3d3b2909d3f8a792e97c6dfa1e64bc6dfe09794ba497a143a5261535142d5e1e4d48dc748dd041ad5325031aa64b5b81b3c24aff548897083fa6b0310338a741fd0a81abc7f8f92a47c9fd3a1fc9357c95e620694c94799fc92883879414953581aa413a777989387849cd606af74c7c4f892c0ce90ce31a3d275891b3fc4dc3c8cc0d9e184798710fe7949b3d2e4bd411294d90f54a368f06b5493526f2181a1af312f4a61e23694c944d6070f5486743d12fd1fa53d3b8790390893a070f0b13f61f299289b0fd87cbd4186ba53b33)
(br 146
(k 8 5 11 0x94c6c2d9654bd0b0f0b628234d951e06b42d44730303fa6ce90fe1fd9e8f81ac43f87789a522c47ed4d26af054d3e521fc47a6b659993526afd7f8af0b13fc6c9a9358fbae1a0757c9fc9c9fe2ddf31f1ff331523f9d729898e90fe9abcc54b3c9d858ba4ffa683faa66b33818a4cccff23e19e7f99cd424e668988f1fa93348b5c4e5e2bd3344ea72987a74879137981d66b0322640e1e630fe9f91b949033fe660ff1b27640d0db2ccc72f35889ac34ff1350fef358c0d0f2071b6785b9dc5ba045b9e425dfa89899adc43c7c47a4e1f2925281be53a24c7f0fe3e51947c4c40d271f11387ca55e61)
(k 7 5 9 0x464a68f0fda08fd06b80a3e6aeb2723f481ce4595fa89a0823ccf390f381903478ab3ba266a44c97c3c4792b87ce44488f24e1efd94a749a90f7084e9270f948e18d870a6b2108a4d4d31b05d58949959654a66e24c8197c65e697))))
(br 121
(br 153
(br 79
(k 7 5 9 0x41ac45492635a74589192a53a464ff498d6970a94190d4eb4c545030eef70ee40a25522148907923eba93698831070321a43656d305541bad3a6f10a1e48569817552b1275d613c49a5c27a743b8f20fd8f9e526475357b8714ea8cd67d)
(br 84
(k 8 5 13 0x4b501146419564f16e809fc3dd46243073f91f46c74c8506850ff0fdee0fe6f41c0c5b8f71ef615266a3f80dceeab0fa29a6d3a46c3de370141e52206494fb4d24a8cca6ee40c558ee6f0de4d9fc26d0a3f8ee9d12586b3eca692328f91f2e935868d31dc7d4491b0c60d30d4ba6d9e2027720f3f23f350d39d9259ac353b2f07746d064b5362529b8381fa6e06119496061fc5b67a6c8f94d81a0cfab11323799e0fc890eeb112e51b3e765149b99e44da5518f855c7c51a5b2b7f83f9a420d12772522dc7bcb475c7cfe998083f9bc225d67724258a6c1adee678714ca8e071d)
(k 8 5 12 0x224385623ad32184994ad26971357b8890997ec065e264226325b9e63aa323224c4ae72fd2de9a112ab0d353156a7cbe6a9d04cc644e9bdd61faff16235a75261ee631193c83f9ad331d51c0c5887d3ac8091158a6d2e0fef71947b8f7358fe611199d9193c95d8dcbc429571d5184ee3e1bd0af729a57e22b1698485d33b2d297cd53a23275a5c58a7418e3aa31010a69d3497b1849d58a6e068104d4d3015584d9e43e8791fcc25b0713ca4da608134921818b188a6c41883679f52e0ee610f730aac24e0e4d60226c993861b2f0f73b92b40e622de3646d293ec754695)))
(br 146
(br 123
(k 8 5 11 0x899c2a929ef92371f26a8ec0c4f9358188fc4c9640c8fc4cee5843d9de772113e7c8f923683cd63e1027b2a424ca989be6763e4a8a731d81a8c5984d8ff032562a30351a163a9909d9a93581903408672c49aa8d662862ca3f48c0c4ea631f14b898ab8fca4a58a31de5b472260ef5d24d03908709dd2240d2d10289d1d473b7c98469855be42cc9a7b488a2ca4a890334e8b1d122429267b5191346cbbd452923a949291f34726de481cdc4986b7ca74fe132af081a6cfea91457c89b54ca43b8339fc549ddf20b73b2153e9d3784ecd49ac0c81a044feca1fcb29ee6a46c3fc7e52b307b4b8935187b0f6a34d87b479432274759851ced193bbe4c371)
(k 8 5 12 0x44ceb1fe77226236fd5992f2374f54abc0a3a2c1da69f88ca8cee44d3f5991134c89a8d3e9310d0f7695987705535a7c59abe7e4d6062233b6989ca1a0e26959a647ea4227cee2c70db4aa48d9664f84fc1e7f2907755855abe7e81be53b1f1c22a6362563188370be4a9579110873eaa5a63e51141c3da231329f1b3f8f927e531a61f43eaa55f4520e889fe5234c8ec0c7089357886aa5a73b0ee1f5a67b16e5983f548a4a45c294c6e3eb1276546564ac9f8884fc1d4623aa323ab313659bf43a50214d522434daec36361ff3b2569d93e931321fb658ca742063220532a3236122b12d9434393547495a874f3f842d9427ea23951aa606cf))
(br 76
(br 174
(k 8 5 12 0xa7c642ce7313146698232a33bc4df244d669312e466062228cc0c4dc6cd241c51c365ecf0a3cae5a818152e195cb6264d40f6a39692d89acc96a26f908dd4e6a137377cc0e324b41d65b2b1533b226f986bdc3b861063519dcd612e4a5466b6787716e6b4e8610c72b28a2dcee6b3f8a912ecf07748a74818af4a90d9da4c4ea06549fcd213a21d2b2b1522755f0d97869a54b30772bd6686bdcf6206869ac09e7751aac0f6b3578229dd4681a4c5485b58b9a8869de775f5187b3fbddf31f)
(br 167
(k 7 5 11 0xa32a5114744360267cbc444676791d0f6274ff0d7bcac272a388855bfc5589d758eb2ae7f01548cf26a9d5989cd1c7b868ab1569d3ddf31f047ecaa97e911474fd95c6c4189a915461d7353e53a46c489366913647d471d8085991b4187f0893391b3fc75464b0fe7c8a92ce3a9b7b91d20c8d91b33a8d9f03)
(k 8 5 11 0x18c69a1c4285f4e99e831020932b22225429ac8d8af9aa1a4c4d38193515f2921af733cd3959fc8f99e1fc8fa743fc066a0fa9d1fc759018dcfc8dcae5234c4ad5649abd2a2bc33a44eb599a4236819fc3fabc24e6ea3808971272b112eb1664ae5a1273981a8e3e26c4ae065792f45206204c646cbe4ac8510ab3434c8c0cd6a3137436565dc35a5671819fdef1d15e34e0e0c6a3156af8996954423b2b81c64257199688ccac4acff7749c3418c7f4992b55c4dee15eab26227f1d95c0c9a87f18d5e28e6349a8e3ef9)))
(k 8 5 11 0x2bc88bac69a8a446367f15e0a97ec6d3b290fd4d951819191194a5671b4e84ad531d23a20c6386a141fe568dc448d91b2dc0d46cf23a0a9708a98c8398ea8d3b9587cab31d2969589b28c519f3374083fac637198194b2771d2728ec6c20536205a64747b248afa295d3f87b28a0c685a8c75472b86bdc4390616d564a4b11523da255e1e4610853dd4da61570d3f42a5fb2915240ce3351fa40ce2f94e83f91d13b0d9d9e43191d8182e9dcb99ed3e891ee3884ec35a61d289276328125e2063a9491b9daa5471f))))
(br 103
(k 8 5 12 0x4948e851c65eeff146444d24a458c466628c4e947294464b0f01f5532b41c2568554bde66265411ca2065224a6b23a3ea42a91438eb950b5322222443e524be22817289b4a92d282ff1ff1d25a42d4483a1f290ae2fa529954cad462676d4744c65299cec5590196bdc48936122771414da15ee047c9a993e80924d4c95d025051d429ad46ff59c6c0b6a9a0854d0532153417e84ba642dbf526152929ac26292aa53216540953250a935a666a5724a112fd085a88f716cfaa98dd054610e42aa416e771b0c62249cc6e9e25493c6d320e23de321caa64a5042d9e51b03fd3d529996a8e3a0e2931bc428534ca5c9288913e791843c932a09fc4f9c65613e790f2e59d8890e31d12a464e2998da8e2303)
(br 127
(br 129
(k 7 5 11 0x4ba6c2a64ae9136534389526b0a924e9a9b928a9152fd89a742653a3f4224d699698d30fd2dd2c74d0d262e27d1ac1ace29d04b8b67d11d388f935a66569351c7c33893ab833aa5362766b0938ca6d1e1522ba6e361371b0ee25ca9153353e8914cc65d20d6932762149b1c98c3e4953a93b4d87927696be53907992dc4c6610812765ad3b10a25a8aa47ca3a9d98cd623646e3a574da6546f7)
(k 8 5 13 0x588a394c3c5c44ca75468ea3ef71ee2a55613a18d3292a4c2756e0fd3ba66971f276708ab03b985c2a2cee4af712954b944465212aa0cb45489f2a65b257bcad471304cc9e5b922e51133f53a282912f60ef1f9a91f95ccdeea95584da3ef70ae15d1f4a6568080ccef2b44aa4a082f9c4f6e55187b0308a972aad0a1249108595a3aab2568e90c55a7532f708fd46a620424a64f647c9483297d33350f63893657308618084cd044d92926cc24d427d0532574ea8d671b252535298d89108792add6249451c7426e67110b1488929373b1025b9394cc6d3ab32a6133293de322c63a16e4ccccb18d84ea644e96f69112a38faa66a4a413a838dc7c8e893a09f420c9f88962237294e91d0f29d91f4fc452733728ae9672511996831a644fc95272923a2cd1313f3b92bddf2d3))
(k 8 5 14 0x1570d21b1b13ed311227c4fc94f2b121e0fa9513f2125e261418685490ab783b4c899a6938f854c1c41da71358844a8c1eaa3a9aa4d343c5589f958ab0a32a64b2b2f22a64b219dc4deee104cc95ee1ec49893a085264a9395ca4126a39289583bdda649c1c526a315e5555d2bc9d51c7c4ad3b2ad12272a34849ca435d1a74583bdc69893579278f82daadee6f07f27218e861de32a3498a30fd1fa3ba4d467b25ea58930ee9d51aae3e1c33b257070e23b8c60c6af83aadee99090c44b7698699469d08c93f572329d51a4c558b349abe522bc7e926ab0af7e85b13e7113e559f53aa38f828e767d12b5184fb8676931225187757824d46e19daadef25898838275a68f13aa392889a65070af478af245320ee31cd5472549cee06f9))))))
(br 112
(br 134
(br 103
(k 6 5 9 0xb13fccc12a678daac8dacc42893125a8a0d3206399b6c937da5c27ca8c3c4f89913f41359414962ae704f136791369973a544f9172a61e12a991499daa31773a2636a3)
(br 88
(k 7 5 10 0x113226a90fb5488529afb69adc1264bccdf62bc2565f1f2dc9997744a15a70713645d190fb4d6d88fadc27cfa4cc99a7c7e85698f507912783aa4deb759c6c4a8856989d9f469a5ef99287cb4c4a8eeaf8b87d0eeb30a98d8937da5c498a62368324e2eafa38428b6d30dba392b69c5c26caf7c8af46c90a367d54c963e10e7d0fa4d9fc4bd521228313e618f9261e4a90fa7da250ad31f64aa5e66f3)
(k 8 5 14 0x5b83e92a7904b3eaa5ce0fae789a8c3d8a35793b89acc9da2ed30b73c9137cb6c3c8418a320d531773828e8f2527f1325a28cd395c5df2f30ca4940a395bf5f3170f3328d33ccfa833ca4c2ccd38d8ab34e2646c5593b6994751c4c87d3cfa2dc83a5e2ad5213f3b41da68521e13f1b9da5e4bc89a7cfaa304a8faa34fbce664b4e71069b08db9d064914628dce505513e46f57bf4b892f1b71b9b8699e66d91506858ba24464a9277135988b9e5a646db64cc9d8f94d8f77724adb798650d33e86dcdc4b8c265254f63e47b12aaf032c453ed3799e43ccdb328f34a87b4ba652636c3f8b315713236f33eaa4498b38d91b6d86dc5de6af12f27e660970727c4449a4a9ee2e19c9987d79cec889e67b0818b9e69bbbb4d131f)))
(br 126
(k 8 5 13 0x28dcf33079abd6623ea5850abe56f3256a0c4df247c3ce3e7d54c94152e78b9a6f5046de725578a97ab6c738af16657b9cde34d130778d9a62bcd38ba54428ab3cd5e10ad399cc63e8910799941988579bd12256af14bb2b4c584e23cd5e185a62c2711f547471b628e27417c888bec7983d90e1edb1256d8f3378797dabc9892b07da5c5e4a0f67908bc94f29f7da8c41d1795879a9637c94da3fc9581be8f497dc444dc51d24a192c5d3e27c51bfc3d9257cc1c0a330be693174ab4e523e4494b4be5e6af0a59fe2e0e28890a2627195bcd3ed38fa4c12b310fb25998675988924239d33310a94291773c95461fc3eaac54926977d8851f64c41c50a49c961e8da5db6cf)
(br 150
(k 8 5 12 0x233110fb8c87f1f6f77ac6c8b9f64794145e2a156f71b636e268f1ee3e4fef39287f059bfe36f77aaa41071b12682c4db61328dbd5f64c5111336d91f7cc95e6972223dcb38d9156d888ca5f63e4548a17ca44929231779abc2671b588b78f91f1327cbdc7bcc60a2c51716654879a5df32516e72849656f37c9fc262a97fcce2a3ec4f8a92829990bddead309f7ba2a264f90f30ff699e65d505f315928993e4cf1ee3fe2e39c93127417cc5422642a7dee3c8f74ac73acce50b64ad3b49be47c93b39e363e506798ac64fa1f68ac6c72a2a5d07b44dee8b8f77d87ba667d8ac65122529f13b90bdc3942644c9edff532669f7bc6c7bbedeaa3)
(br 62
(k 8 5 12 0x88867aac43d9edb42847c58a9b3b90bdc3ba3e47df27f79c941fe2a1f68f7b8b336e9af50537d88f87753677210f79d9fd337991b3cc43d06cf6d83c9cafb1e6db49a5c26649c4445e330724b058f859a6457676f913e8c9114dd070a988cee4224b51a6bd5ee1fcac9e4f920e7987cbcd339dc64548f715307aebd43d64259847c848fac5522baf37cc962ad311172888873d763292c6d9e1f6930f7110369667b4c93b7cc948c8ff12588cee4210f90cedf63fc4e5697f9ec30a7e3626494aa43ee529fa6bd5ee3cc4fa1f3b39c24d3e5b5cf3312f8387928711909178dbd4a587f5993b958499ec3b8f349a7c79a37179494125667a7d523cc34d3e1e73bb6a4ce77cc962aa3)
(k 8 5 12 0x38a5438c641c52b171520fef313e28f137c89f1ee485a6f99d8a329a4ce21f2d350c946782852ecf12b698d39dbde4b0520e24aa98b883b4d261f69767921153350a9276599ec51e329f92b4c5489925ca9a8dfe0a320c94714f854ce29f1fe3d9669913e9713e1ff534caa66b1b7bbd47a95e3d5322c41e5ea7f07b48867a44e2a32528aabe4a252fb2528aabdb654857bec838b38d9297dbd5ca034d666d8db94c564a710e520adb4b91569a84599b64999e1ca39526d33788d88d93566f74c89f33c36e3227e37297dbd4db4d)))))
(br 114
(br 84
(br 125
(k 5 5 8 0x1154c45884750a9d98827e66d32c5ea44c2aca38dcb602ff01eb154a9fe86db)
(br 139
(k 7 5 11 0x46c7cc1ce920e4c5ce7f10157aac3fa0240c818f5405067f478a6ccc3f9070f11e23e9a2027f41c0d6e20223f013fccc809013fa0c9a83591b534a7414e8fb0374b6c25a4ec1dfe3a499a756ed32064be5a2073744cfa3e4435cf1b04b739fe2a17c5309f889658eba48a84549bb6cdca70d12a224718cc0d9e39c89c3602a3)
(k 8 5 14 0xaf0ff418ff59c6c33cfe2527f4382d894c6cfeb74a8e72028f3a537031f27fb4c8183896cf7083a24b703678ab04ac871b55bdc445d303042a244ec1e6213e717ab4dfe16e5b73ccc3fd0f1fea310d10d8ecad463fdef03888ff081cd63edb7492d4752923edb1662ce0625f1121b1d2332951b3e3636c40d46236a340e9ecf20646d03889031561d51551c6dcf0d10f6d91d7b88e91d3aa8c87b6d9ee9a085250a83856e6a94c6deef50a0c6dee4aca38eba45061e21b1183847a8c4284a4d34121b1d51a6c10c5f254ce0cf2b51886a5f491125f2daae36222a381b3c818898d844ced6619ea355b9c7a8cf4788e8638fc3d0374b6e667d)))
(k 8 5 12 0x1d31b1222ddea39e0220a9d74c0ca482760f0574b4c2dc7fba53a3fda61fcd31fea113af52230d30ccc41c318fee92024046f74a6e0620250d1e7f11f12a869fd0640c81c053ab70835b929818635790d2060d6b799c042e886c9c6d4ea0cfe4a426e529d122af1034191b29b030b74ecce027f29ba5b615e5b8ff42cb444c342364ee3e8382ba5a71712e698285a6ff8386dccc6dc0c4e9fc7f88721a7b2927f4ab4d6efb))
(br 139
(k 7 5 14 0x2cc868db9390f22286a3af39f843e1a8ecec80b6cf38d9fd03041c3676498405255bacc8324db641c21f3b67c6c24e4a26677476022dc9d92641c9c14d2759c6cbb859ade033386b6c4062a2a31f86a36f33f84f05d94b6c5bc16069d11b24c409ede640c819f48e93a1fd227707d21e4549a07276dabc4952b29a1ae2229b1140ccc2a42a6667d88c5447e671d798912376d40e0ad3)
(k 8 5 14 0x34c4da222a56626c9d04eded36972bc4fe76d314b5793669cbc3ba2a26d9e1a62468f151fc6e1af311d46cfe23b1b548f30f33fc355edb04d9a648c7cda16f050a91b69a53c4dcfe664fe3ef339c3fb6e1a13729f33a6bcc4dbfc4f89f26e3f054ec0c414ff1fea98d843552cf09f2cd3b05054c359f33759071662753e938b383c15a62669b09b2bd2773c344ea3f05819bc4144dbce1a3cc29c14770b63fc3fcf39294cda9b8190d11e2670d33c94868f311d99c3c3ce1b03929fdb6232f312703126127271dcfe20649e1a8531b6d5e23a29311868a8c0d1d15f1192bcc2370d798f33383de2281bce4a9b1fe1070f8e847cce2adb5491526f0d04d84766e5b43c45533306d4f90347443c45532513a54e0607b929d6854fc15a67d)))))
(br 103
(br 89
(br 81
(br 110
(br 135
(k 7 5 10 0xf52333515f290af9491915f2946a2c4e50a7a88dbfc3a61b234a51a0ca2f9e481a227f11b9ca227d5889915220d327b99486a07311d288c6e3b331ea4acaf3d646116f50faaf9a83eabe520fe8110354c8c2763247d53350bb294688fca481a231907a8b69d8c903549f5622c44350a992c2a91624343d4c903549963b25)
(br 141
(k 8 5 12 0x214fd3fd2110a215fef70fd9b8e9038a86e942bfc1c551a7c0e463fc7fa6c7eca457850ecb3581c6479887214919fe06d930c9423a533644d9c40ccc2185020f2816c9950e23b034644345053b03a78d92064f23102db3389199c338472495c8f91d4a5ee791378e8f28535a6453e064ec88c7eba13986d3dd247426e1b717b8a7bcd0129e4edc253e3b03a587f50c444f29dc741e50a2363af39ba2c474afa78ffa0829311589358ebce6e151928b18cc0c929414769eff04ca6e83019184c87942a032316db64748eabca0c04818874d8d92be332321a2f88b3396dee0ca46a82fd02a6832d4769e40492ac63253c26ab18cc8d1d32c0e967d)
(br 129
(k 8 5 12 0x811fc48eb27a87ea0c2a5b34f8c8952462a6828795893bf44acfd6cce4d61b254d043899cb67d1525061a7a89888720e9f1d8c87d103412a28795911223231067e92b88d04779eb1d35a644ee32465fe0b71988879cac79c7c4e85b7f86116de719469213fc3bd326cc46821fc990fe77a962d87f6c8d9999e40fe656caa63a8b27623a7e87f54824cd4911fdb331328a091b231331d7a888d265620c9aa346c8408b114d46472b0b2d3e4620ca98ed2c47496ac5522bc9d46cee321745496c48d3254cac358f71229d2dc64e325)
(k 7 5 12 0x23f0d1253a50a0ba9b88c8c23299918af092cad5f1d86bdc3664e2a442d451f063578fd8f99410351ac89acb5ef2b868711629a994545759ba4f2b8890d44457a228fd751615f0d26a86c75321327bc341f64f1192bcc2d91d4c892c75b62a31d4ee464ac4ae46f50f59192d95c75ee1328526edb0e92dcac2dc4666ff))))
(br 108
(br 62
(k 8 5 12 0x8289f0634fd05fa7905b83929141536531714b1123c915fb1d81894b844ac9b94d244edc2207412dce646f51ce4747a9df231fa8ec0e825051d22b2312a2a51d2dc6e2f012461e62769f94c1e2a3cd2908a2933b205069f13345903a6b9dfa0ca6922f373bc778be17cb6a98ec64359411366ba48ef1de274fe692c40e4199de6945936312228125240c81a964d9fe9e4ddee1371d91aa4ca20e3de323ddc2779ac83bcc4094f2474b779192c4ff034188ecac2fc0c7394c709524dc8cb725)
(br 146
(k 7 5 10 0xd31d3f4216562a52d06996a6e0220e7ba643dcd60ceb723aef45c0c429025b7a93440a46264811a47ecee0e9512b839237a8538288284ae4653589fd3a26a4d5ce53e830314b4a45ba094b3a6cb1b7e8a5a068b08a58a74348f54c874a666a8321e3a65)
(k 8 5 12 0x953d47a8ef44c741de798dbf426d2b8383c9069d81873c7c26e823cce932c6dfa0835b91b77c0c4ac8dbde22e910e13b3b418f2f5153018ea6441a0e8c819432d042d9a53b039491f40c444663dd3641c95445c32b1d24049da0c6e0a3d42d9ce3bce72ecb62a0e78ca3f0306117e8212b032b883ba519328f39b92914983d04b71b7e87bcac3f906778792a49a9de898ca024049da0c3f69f4b7a94322244c6501a3c0c81877a873726f7b74a031b8ea2c7a8f58a93b4153a41d3120ef59684585899cb6b70a4cee0e9d1eb05135a093b449411e52a50444cd439d071932bf4106f57e8f5106143329751719a5850ccb190b1ba94da5bd44e633479dc760638454a565620a7ea548e84498ca591d9b99452d2b077eba48a8957e8798ec063717)))
(br 112
(k 8 5 13 0x414829fa1cefd54c1c16e3641c81a2e0a09941c0c4ece31b7e9051531520640e36fd4acc4889de1ad321069d388236970316cfa0ff589ce7d8ac643c89583a3240d157e8fd88844bf43f5123f4f34111b190798384d504b72b4581332499d1241d1125a6b26a0d3240c4151a2225f2dcac94a2219c4d9e427506999cc8cfa27691ac20674ea0d330711a5ac4fcec1e68253e774b41853e9679296892d8890fa574f341235b6fd257118bbd449c2345b7acce2e4443d6663d415e95a8d6677079194f50445c141ae9ab1818579124c92326c4da352b079587140c1b64cc8d5e7909b46881a345899cfa1c43899d125b8dc3420e6d9492d4c8a94a81ee6b1024cb6d06f50923fd115496c2665ae73e89f11a7b87ea7c30a360eaf11557b9ce325)
(k 8 5 11 0x246ef0654ebfc4ad0b1b0e728695cec739379dd74ca20e0e7a895a146721e195b616e569d089888892d91b1b868850853fa7440912670db429013385b277234153b272221ad1a4442fa364626c8d2dc6ca71704460e950f24349588a24748449e6232b10a254d20be853c83cba47fa3a892dc6c2364368301233293ca6414c5f4282fc0433974d210129d060e4552988886a325f096d2e3e9a9744d4bb0746826c6c8908b236365f2d9f552e5))))
(br 69
(br 121
(k 8 5 13 0x10d0e9548dc7b9fc27f1ba5bf44d901129495524a4cef713ae93f8409fc80aa5223dd110f740d3a94d76426927240d017b8f74063215242bde1a296404baa9202e99a874c6d0111ba5bf6528d24228486ba64a1e44696c4ad0d2e9fe9e3a5314a43fdd27b8f794d3d531d2361131b7e890c6c215363a56e2dca73f404909315489087d20def4d8c9190ba7fb2c0c8dc542432554cba21537053487725626e7f152021ad2a293258291981bf5ce48440e62748f7297038cd748d91b4da32414152658c85d50a0af795c948292544492c1482ca6364444dc149d9586eaa437a6441a0a46d0515299329dc52e322a4309527d2864a2567f4d47baa5ba5d81d3e3ad9)
(br 141
(br 108
(k 8 5 14 0x42c0c486a70f0aaba49091974a74d329155429d311074ca60f1520220ee11525592940532574a9291ba80a6445e1f531ba3749883c95c989be9e95202894c90b41a59412ca44cd41946e8de41caf331889b25419cdeefa7907119b2a0f532eca5d2fd09b74880adce91d24056e34dac3a53a7eaae82224bcc948514f4d5257eba6a7050f77790f4c852e07213dc7790f4ca86622150f21e5bc8487bddba54ca7c0c8790af714305928ef242a78093b0dafd24a9b112287318b89b928329dd1799aa48890fa9bdc4cd559d8348de8955bbdd31d)
(k 8 5 11 0x22a43e3a43e529514d818998790f8ed2c2250f42bdc13199c3e3a224a7a2a44c7622e911217c3ec9495548a94641fa90c35529510526a256e2daa10af4aa4afd0e54a853c3177a833b112ab90c3532e1119214a79018bbf6064947e9019dc5c92c761e252a91112bb3b4761eb7202a08b726e221e480aa63a859083baac7fa44ae9430f20216d0f7fa15ee4d43f47ec950a20533286fd9da6aff11a4c9fe13354c3c7fd3eca3fe031d122244ff1104cbf51987890a1f3b1279d96c7721e99728879333b4eca5d2dd))
(k 8 5 12 0x3646caa4153256cc1c25aa97b90d709b243cd91b2a9095484cee1888e1112e51271132170c34868e16cc960e991fe4762250c7f06f3f95220e6f20b53136e736d348b89b82a747bc75b21114fca6ff22e1751746c3dbae90a1ceca74151221a5f23e94a5552101a0aa5ba3747d1226510f20d22405ce9514f92c15b21ef1111a7f8ef88b74375de8391d1ce8ea1d057eb650a41c22632255218687aa444861a9583921106f52241bd12957eb8445d21709112a63a4a51d20e77a1c8924a1013cd0c92c1e82957eb641531d7b88eb64e18888bd2c88845e86654ad05fadd4c89510d3d48990888c352a41495053c853af513b90c3682e11174490e0654a44a4d25d4ec85ea3d60a40420e86f51130515d9885d928791419c8652ebd43f498d05068925d2c3c8834049cbd6433b8eb656f03)))
(br 141
(br 108
(br 142
(k 8 5 10 0x21499206ef099c3e6e28656dd26621454a660610a4ca1f21508add04ad94f45e072110f4cbdd13310f704da65eea9a08828a790a262f010794d90f8b882a849b2569d89b87a747b89b50e1eab42842832c84f3411377bccc1bcce3fd3d0e10e2b1173fd6c8bc043f6764ee823dc7f9abbc82a1ea744ba44d89b2ad0a272f7143053a70a142f73a42861e9b4ae6a43c9b12b74881bddba8520240dba872967b9f55325)
(k 8 5 12 0x4293f33a2e4fde7011d29590114b92ac4e92562f0713e808a49fdd215ea1102e91230ba9f5093a859286908558a8434a24449e72d1492532774a74de19c162f3338e942c9c58add4e29f2513e3fc9c9b07f0d29b36a14fb0520219c98c1c1be0e2626fa7887405334127d2a1e68c9f489076085a09bc429f4fe8713e4ca569606f8399c25503258287f41c57d4ca19070671aa06923be9f4114e9f20f050ee13a6524b4f226821021752244889a09fc3fc1cae2bc5b4fc5dd2fd24a29d2514f1179843c942c7231631787adc7e95e990d2a0a16962827f1413fca44d622f31fa1032992c3dd224b0f24af309b4e90e0ca6f3fadc24a614da16424d4850878190a7d081c9481a1f313cd293b90f4da65eedd))
(br 110
(br 87
(k 7 5 9 0x254991327d1fa8510a2a68cc3dd26f2228c8f7868f74364a29f172a70f283217e88d1a4276564050f484a6a942887894c3ca725142a588d0cb1d87c5dd27f0e234854c943cbf42a64a3f47ec3e2ee94686da350a4652207ea761edb232405522a61e21edb7e9ad3277)
(k 8 5 11 0x42a9c21e320f72bc64ee99012486850d22acd621c80a465a17c3bccc3ba4486997b8204dee92443a4de9b14b46c0cb61323791d42a1c3f487bdc8eba5327733879ba43ce967d0ee5443fd6325798955bcb4a5aaa1232d9288bc05fb031013487bcc448c951a07da8d3c9b8e90d40c1bd1a819031bc45b29344d89b1bd0301a0a14fea90f2749563a53621a9cb6ce924a8bac491921242852dc0c818411e56243cb7157193499c9690a214fa4cbdcee1c448491ac6072522e506421313c9ddb6fd1416d8651be5ab703eb6cf754a141bdfe09b92bfc26887c3492bf62e77a4ba4fe9d))
(k 8 5 14 0x15d08d4349bc74fe4ac774064a5311a10aff43e3a112850b6670448ee5b42c3e1a6f0ca2a4672d8770fe544ee5b077298349fcca4940ca7f87c34b73b8b8811dc3ba14de9d0e94ac895393a08543e97010e24461e950b623a41e1b3b2cb113f91121b0187ba4041e830d21f1d2da1487c45d3331fe9a82dcb42adef0d429f40eeab156437b90110a87202389dcce9954b948c88aa3482a430d579154e886c0c26edb8690d12a44d04de92abc0ae379c4f24393b36d122048726657a266240c37abd2a0fa4aaa64a677e9191078c89b44a7498a4a22281a544aa1a8937aa56e24a09a4a99d2186aa4464819b70d3ba749186f7eabd32e1)))
(br 87
(k 8 5 14 0xf724ea08a9bd8dd42c4445dfa7b87aa42dd33c0c3761e36492b860e1c3078184151ae10dd8c86ec9c3e9bb2392bccb74b22228a1f4997290d25a560e10d8390d1354492983a55fae10957e9218cb743f82661b071218692198bf5c2265ba6b81830c8490c7427ce99296c20e4a11990c94b6d979cec908777b88eb74e1358dd1b22a4dd878e72074390a6622254434924545095986d1446a2b4b8b92992873921869ad32e13660e24ae71131d0a19296c494b6dd7990f21e9904d693050f2adbd62e06f349fe4a20f1724f054e9370f73fc963ad924a889ee4a41fc8d94c94a1c5e1edd74cac25214f1f8085b0b71f2c6539332386bcc1dd0d7492d05fa1cddfb1703392b299e6523f4ee4762e4a48e88e9fe52e910a214ee9992c3dba1439bbf5c2db)
(br 108
(br 129
(k 8 5 11 0x26a59c9d8c87d9fc9492a0e4c5057ea141fd3a0b137a75ea21442c7542b702427754c953211145ccf4114f92c15fa151a7c948eaa44c63a23b4f92cfc54c7de646423b197b8fd2a67f250f727a647a9577e87baa48ea4b3f798495cefd83a16966b090a650650cb716e9d48c7ec1d0a1eb21082838b77a8891136d1123ec6552873391d099488fd32a1c2c50a8307ebd5074293e4f23a41d06065a7c95e60ca8713e957e9fcd63cc20e3ab70fe49441ade3246432907257aac47982764af55bc84b73b05b3f94e0ee9112aa911d918b67f9289523aa90775489527e4e96cff252e88ea848eb748ea2241e821ee3cede5b929fc9288ec95baa9428dd38424b1d374ce931c21bb1d549ad332b)
(k 8 5 13 0xe909d4b44b6969096e83071ea2764b2b25652e5226e4af328241c21d626b9d91d20b610912756ef55587d262838f34b04ec950a9b3f9253a42768282a4b07091275ea6e84ec5c6ec7d62263338e8a72631da0855891275ea4dba44e941b089d7a8f545eb64dac64ab72d905374416820fa671053ea764b07152991520deb13f9371520ff259f9769a23292c5c13669928a0a4b2737c153a2233328717246122b188a53256eba6570f0dd0ef929527d4289b23a4853623a4d50a9b92c3c92c45070e13d556674c94124a94ba43fa0a27482a164b079592b1118ea6493a6a4148ecd482d6cd62c64747d2da153607f939370595c95e6f7))
(br 84
(br 129
(k 7 5 10 0x23e670674a52b3112a5b83ea549dc85330d0b68c84c9599d8b195c347bc662213211a40471379fe826b13a448fa5b83b9448c489adee10e4b0a59fd625b0ee8ea64a591d12243ac4ce11a6b3f852cfeb12dc95e62cb410a0c5e026b22e9096dfadd)
(k 8 5 13 0x14b14b749b6ef296a092595c1c16cdd92bcc8c8853f5de1bafd1faa187ea3a9d23ae537ba4b77f874a6c46858ba44a9f536e5088ba4de394b72b83ccc4ae76125232350d1178688191a74de4ac8cd2c1c5364351f4060e444e99592b2034b23a954c84350191c1cfb412864662244486c8e0e1c48889dcc446a6349919bdd3337284ed4b3b9b6a1886a4c91c048ea3243647657487f7ec5c3ba861193fa35fa046d36470d4651d74ccc748276c277a5858ba53654529267499588d4751f23a12b29a14b6256533fa4db7256ec3c1dc2f923475074461e797290d0ee87c7417e664341a64b0f33a4c429224364b2d6e84364add21a8388ea1a929fde72d23279c44faf7))
(k 8 5 13 0xdb1ba4656f1111a58c1c2de06a71116ea6426749838ff1e72712b8691d2826d89b0b6dba4c34a4bd66620c9396e1fc3bade1a5b87c5c14d36496563d45b9392509a3396c4287f19d032b879bdd245c464505eb392dc0c5b9414ae4e1ea997b827ce33b1624cbd49dc36070708308999c362e2247925290cc4264810893794f4cc353190cee06fd7089b12d1d3235b8b77ec5c5bbfc103418b892b6c246b76dc5e1b2713224af386bdc1fc589192c64a5b23253c85e64ec40c5c3cc85fb030e9948e99d8b75884a64a8b91749646e921a74a2e1d3251fe96b72d894c951716243486ac62e2064a4344356e2c4ff170b72d92b29c95d3234d8b708d7e82d9dc7f5bccc939fa1624ecb6236627713152dd27f5bc5c3f8389fca62c4ce1fc8b9dd6f256dc3dba9d)))))))
(br 91
(br 129
(br 108
(k 7 5 12 0x5b23623317758f51fa5341a8c309350a992d2cba21c1e5065d7e8a314e4692123cbb1d808810db4b2732108ecfe730506f9da9650e3a4760a8f0b6d0e3a4ecff47c3fd17349fc9da424e63e675188d11a9182a0dea1358ba0c77c848b94b0fe47d177aa0d46fd2960ae450a74741837bbc56d4b41a0252c834e5ea5d9085d3cc748ec15128b)
(k 8 5 12 0x3cd362e29a53ca5eadb0716d85d1231b21b1111145c1d2aa90fb1525b9a8989eafd4368229af543562252f50e3190f21dd1213b7ea56821dc4ac3562af41858c5c86a543f48cbd48a1e47a84d8c838bd682db4ca0d463f441cfb99a7e36e6a2247e87720e954c996770d0774494320cfb1464352b3b4cbd453854cc50d4a886a54f23d428d224c9349a8ee31a250621a951312770d4a94e6521a23286936ba46481215ca832bd4c29dfa10f072363c90f314a83f4ef90ca44a895378fd41a64908675193a28c8ba541be93217ea25ea146830aa950fd4aaa48f92a790a6cee428f8829be368986d0516e1))
(br 81
(br 74
(k 6 5 9 0x47c1c637071ea2261a43517044cbe2ef56d8891e50d21b118db8446d323cd1b394448fedb2ba13de60ae6510f35a24798da2d5e41cef36deadd)
(k 8 5 13 0x678b8ef0f30d4ca0419c8eb7433c3516f321e0ae214f2dd4590f21a7988587b75320e9879143f42065e58c9deae18bb6c4b6668783cac493a0e2e204d97580c63849e878d8631018d93e46ef10124b0f6eb6cc21b46e865394ae81037636ef978e58ea1c2ba0d321018d8348ff32a7642d921e43493c75e623a88b941e65a3fddf4b0f2405076cc8636dd45a6c136dd7e842b7442bf5b6444e1236ef1ea2331b4349ac3c8a0cf0f70b6d3246c3ad1b9b9571d11b80c842031d8dbbc2161e3be36e103fcd4428afae95d1d8786cc6490dc4486671d7986b12115e6587890ca4ff0f390916e3531293fee20cddf4121e486027787986c7636dd458ef0af8688adb083868f57e96211622d5f0d8db84275028288288b2a63b018d8a4a6f0575b662e89))
(br 69
(br 121
(k 7 5 12 0x4dc2651f46db647dd30d0534487d9373eca68934c8424f213a4fe46d0d0ee46e1a50cfb909e52a3f4fb1b70d48512af11b6d86dc04ff1d33b8e8770af3fc74a780d3537e9960211da59ddfe4860f294a890dc41bd5f3523647dfe7d85d94c7512a91332324fd331be3a8974899c1c194ba46d0129620ca6d2c32d4e67076e9a453826e6644cc5017fc7642d9)
(k 8 5 15 0x1190dd4788ebfd074a90d3744063a9091782b65126312a8790d1ea4ce1a49441c365f170890ee95999070f7089ac344aa6e14d8e9d416e762248226c869d2324481dc4096e1a9b94d3afd999071704db944763e2753721dc423e3ba75125399854d1d8f82699c779dba5070f6eb6c25e74acb374063a4053626c80c147486522453a025390c3e8699bac5788babc4295f314488ba0c4487748432a229554cce1a08945c48513411132f41abdea10a878851130fa1aa4504aa6d88b82995435d06428910f50cfe7941abc9a832ca61e36c46c869510a8954ccdbafb))
(k 8 5 13 0x86abc4488ba25294a8552049a8f2958681e4aa890d20b19c9a4790ee4444e4ab418ba248a956ebec9b04a98cee13a7709d3bb75f61ea4e952e104e905ea8d952d9086a74d92a6465b878484ee1dd321530d92b84235ea54b6454486941133213b915c212b41297216ec1c24a185ba9531c6c25e9590844a0e1a1234051321024c8e42a90691fa8ba525541a55bafb57aac1d32512541646f510144aa42243d6423bc8e02ef04863b2380a6db2eb0969067f09941a330f7289b4e87f10a891f6404998d9d68f54840c347d88bd24a63ed52dd125328657aa5448cca48dea0dd58c8c74c9542630d245dd21f7431624a5f60792ae1a994961f23708f30998d853e37178082ae1b577d90d195174961f236e9dd5edb))))
(br 81
(br 62
(br 109
(k 8 5 12 0xf511743d193c9130d0891198a9e61b1b06d8c85b54c942567f86a327a83fc35193d4a495215e6516e330308f2d90313679998869a48c9d9454b6323f12d8ca53472ae7b83ccb4af86cbc0a92d8a996c0d1f1b1527a90f40e9b332e91921e1026711e5b81aa64add23e4d48ac5d5e455258d86709d8fc748c85f8e91d99bd5fe26c8dc7c24e837a8d21a53619dde9d11722ef541a161a0858b93391c54a086d1369d293274662f0d2331d12957a324dc961ee9)
(br 129
(k 7 5 12 0x3d47a87927441a14a093b42c6e1ae113e1b29da364ec96c6d1e5b548a7aa4a09e641c772b0754ee9ea5c6c549ac4ec86ccd5229ea98d96e9a18c6b9c86b15e6c8892d8873c98e22dd2367b8814e8a6a34464ba23ccb4b0d6969fc8c91e4b6965b54842c8c4e86b41a7c31a0421d1b2daa5b325)
(br 117
(k 6 5 10 0x1278bbd43d4af868a6a6b0d808a693586c45de3bc6746846e0a80cd4a9093c460aef09b4e832c6d530da08af464a912347e1aef15e33a34033a36763f4084ec3413b0d9dbd44e9eb194fa0e2ee9)
(k 8 5 12 0x27287d7492b64749011372591c5423cb63a48f0da654d91b0d0858689d10d4ec54ca20b496c8d920a86a6b373189ac9444c3439e1a7970a7c748f79587fc95018b86c91a4ad2543cb6e98e87fa1f1f05f12d4396dfe87cadba0d2575cf371ce6e9e473a341d62e4ac4ecbf178796e1aa91fe74a0229e9bba63a23ad9445ba3fd019283cc4488c5c888cc88c8c1d2513a8e992b9e1aef20e888205bb118c91d41525358e905b74c543663a83b7488a5a0cb11939237ba97255486b26657c6423912811258faa48ea362a24fc6e6e0b69b2348aaa446cd69f9d8a9246dd28b379593b1531b1ef2b26e4a1371123a2364d19622a999ba61af3))))
(br 139
(k 8 5 15 0x929da4a759256dbd404ec9d5d4f9fc57a3427677198684ecce8d27dea21b1f46449e1af56dba4809ea4ec92c0db63d4206461274e84ea35030d9dba5d65315240e0225b3b0b72526eeb20292b6dea1ea40c34234833393aeb1b24461a4e8633651a274a7a36462a465235ce4352510d40aa4b71b1ea839074e8691ca812143d62a4e90aeb0ca3184e994fe39d1b1b86915d28f0f572893bd47a9494ebac738b71b748c29b0db7a81e66e2a49f2dc6e1a49c7abac6dabc16e3a0ca46cdc4696e1b1b74874cdc9bc344e6030311a273373be1a272a6cee031b72894872ba472d351a41e5af511a21e77a727f1393ca0db604eca7236d97c10b35a8bbc2f8651e5de9f8dc348a89)
(k 7 5 12 0xf50756d86340b747a8ef36dba9b08cb6dea1de1437bc66068125246c4093b7fa87038cb6dba1ceef1badb4d84ea5b3b10a40cc243448e06dd4090d1953e405071bb0354c6c809ea2146ea05fe464919023ad3e06db11a50c9b937a1a76ff13a33c9c8cc0db68313a1fc9bccdfe404a91527fa02ef8da6ca725)))
(br 77
(k 8 5 12 0x3cc343f924435b72510d6d8349252afb0929fcfa27679125969fdf6a90ee1ce433dcfe474454fef324a292eb8ac6cb648c54a74de1232d9df0d40477820cb71f86a743787d494b67391b49477badb23bc40bd53a7f05d54840c3501266ef08da05dea775a5ca6e90544fa233118ea1aeb1e6444e7494ca3ac79cdc9188adfde65b3e8690ee6c8d9298f3133778ce6e651178d92d496660ef1b1bb3f7996df67f5481b32521bec3e96c7d8b616de6f708696c3ec95e61945d1b299c95f63edee435d6a94e87ac8c86896896c35b6dd30ccc308959fd524347fccdb7250dd999333cdb640480892cb636dd548b692f8d89daa479a5a54d2666dd86bed2e8f)
(k 8 5 14 0x4650d11b0315e7d092a32d981a9c40c29e0719798a723a09791a9e0aef1de4644690b1f5784f9f53b0d07aa05222143288522a753e11a950958286397cd51957c5dd2eb1ba8ca1a1d6912746c8d9465ee1ba7f0d2f54a888b7502974783ca8483bd47b89d2be0ee142bec4b94e29c9781897318a743486a330311906546606a74b98c8a91a868a4c3486a0c9c890a3a4fcd6618cc0dba4e8fb2a3032064098d53254784ae4a465253babc96a06929191038ca3d4e435f6972064b44652781a9cfb4b9ac49d4e1e53a837987d29c7aa5c3e89753bcc1dc46e3a5387f9288586bcd5e1eb0d4b98c3ad3a1eb194ba0dd2db)))))
(br 108
(br 110
(br 124
(k 8 5 10 0x93c940ff21458ab5081ae97254181fcd74b44c5c4444e62e89359174589910e97d3d1798bfc5586f20d521fc2acaa2ea3d16106991674b10e319ec3f8ff4184f47a2c1edfe2a427a2d1f7332845c5c558ab3fc7f40917112224468e28e8b45e8b2144c4c1028f266919bc41927252a98992d23e5e99041a665a15e83929034b358a5c5c9692d8b98cf6223134b4969e644503210ae3792516c4a69f213fa0c948633cd1190a3d1707)
(k 8 5 13 0x49429cdcfe20d3e13f194088143c5c2674d90a5211a44bac4ca964788d449ad524943a4fe44c5c1fd0623f331135334c85170723247d063ad123a41ac8a44c793fa0cae93b1fe7e4b458ebb4189a24b99122aa898f83c9fc9ca3c50eba999414fd337592d4ceb68983c8516116147358c93526a4dce98ba2d12f34f9412833f59c44145114489fa0ca5a9e11f438e88ec4e7e8b5488e9e41fd3e54ac40f6794086b5048f8d652cfe4545c4c2c63e838794fa848c9523c9432045491150d174189a262eff))
(br 122
(k 7 5 11 0x92cbc5186f91acc9285f4ec8414e8b8c853cfe46112226821954e9d90c0c14f1b2253e4fc9f0de4fc9d662248324a24aeb24249d1f3591f37d2e82b38392346c4a6473f11d4193f45d0c4ea3a2649f368852448e9b423c839da7e4f2523608348c94f645c7e0705051a0d522064d0a9b2a3e8a90326a2440d1d8293990a0d16ff)
(br 68
(k 7 5 11 0x2969fcdc116f345dd30728222c51c5dfe7c94353c3fd173f11754cc4ba88cb441dd22821070774c5d5220d3e8d0a3989d2293131358fb9d1159859cc51f1ff193a4505c25762313819131164beb7317c8794bc7cc4c3488b4bd0226697a768188c64e98bbf44d483c8d661ed231171f818135162750341234a0a7e2f05)
(k 8 5 12 0x11e59cb423ca581e4fe8ba188b9cc5dfe1073b28e4593f9dc4c175394588b79d2e071d079ae8da22c7b0d739408a5a2d4e0a741a1c4593988c4e061399fc4566fd1318b88bace0e214a71372474f3fa5b257c83fbe4811067c8f92ac466520c2f9929ee2e791077c87b8bcbc598409ee2e13f51e4b177cc4dfa133130877c8871fd67311668ba5e157177c8b29174fcc5ff4f22e2aca5a7dfe4eca3a77131133dd2e07198ea84468235068ba18832cc0e736c8506445668b14207f46a2c99d2d0717839198e907233037e8a711647d3c45a0e1e49f53d4f1708b47c0c48d179f8aecfc22d324762f43494ca48d17a786f4fd272932383ace0ae9))))
(br 110
(br 143
(k 8 5 13 0x13e8912a2830d44b84449ca079999329508941aa5c30709ac6cab53853a250714f0d4a8449bc5894622557075493ef30889fd662a48985358ace4a4bce54cbfc2c4fe2541fa0e0e254a9a0dfe224449fc40c1c1e5fa2244a5427f41c94bf5024abfcf61fa7b13e2bcf68910652c4499cf6ff9d89092aa71fa4a9528955c5c44dfe3a49f538fd2430710a4f90d20e3f62f2134bcc3c85a4ff393f626ff09fc5ca0abb0d74820bf4a0abb0d898aebf454d079a8a1c1ebae91acf590c45128b)
(br 88
(k 8 5 12 0x759250ca255132d3fc5c4943f9532d8b8254feeb4964211295285c3071422862609f57c4c1844fabcf74b8b827d07929fc16e2f2d7dbe4112fb4f84fa0c89578eb494fb23644d071135575c5cf244c92c1c4d60eeb46cb7a5a409171132d4fbecff11075a24fe45d3e09f4955f137c92d444889062367f50c95fe25454c942be8a486360fea12a49575c5e0e2729523624246c29cb4fe830813c84ace4fea18bd3c409520fe81508af0a1909fd2b071f23e4284c707908a11e4358a794d3eaf1034d8b8ff13789c8489a6a4d65a1e4a326e7f90a7e22897dca47f892bfc3ecca79418ff2543fcfb2d92a832265a45c7d91345ca62060e83092be6262365b7f8f92543cdf683839fd422248391283117418eb8c9129f1022cc1e5f69f41912a320e28450a0432acd1a166eb4f815542811d69f449fe2333)
(k 8 5 11 0xf509ea909cc85f622644df6af8ba7c908ff9d8ff7aa2c16c4ccfd5244d3e1e7214647cc4d168f2264ec4cc6d137facc748e945845c4dfe4643ccd68f22e8c8fb1177786a250a0e27daa4899134f88b0717ca8c549ad0a892263f90ab396ccc225210f927c4fc662efd2421ac8b42c35e6045a15130d7d8408ea448811d68945c842cdd607f8ba2516e92361125507545913217584fcbc97a25f6798892123211b1b50bf44fc445088bacc74a7c13f198ba2c4f9fa7988bac22e8b88813e7950c5c3cc4512117117abee52a7)))
(br 88
(k 8 5 12 0xf91742c26d4a543251422869652c50bfd3e39c8914ea159c6492c14236a98f903438a91f62d9b47d9e53e25a54c944963f175987d90e792454e24447e4a43aa52a47c2594ee722e45e3eaf09f7d8fb3794e8544c347f9157d8fb869052732d1527dc360e45c8bd3c8d88dbfe2afb10e2372d8b94d1ff2d7dc1d42e52063ce9e41c99a073b1073facc0d675cce1a89016d3f1f86b9c2d90d0838fd24fe4ea4b0537886bac48cf321b133589a9239fc45d67f5391340c4e8815786f11f8989f41abc44c0cf74b2062bc4ec7d0316e0b3b2668684494e22444a9cff0d8892349d1512aaf82bae2ee9)
(br 112
(br 83
(k 7 5 10 0x48c64819f689a845984293d168920a22af50fb43c65ca21c359fd6620af511182a25164d22a13efb07142c563206545c0c8cbedea9d0fb3c8fb978658991747c3ecf225f1f132e7929952a44c95042a2c89bef1b3144897bec8fc0deafd1237984bd12e7899190819788b1e5128523244c3ca1513119988b116952971910a558254d649d1665ac94b8c9e63f0d)
(k 8 5 14 0x41c8541106a4c145a459aac42bd68212f8c9162e4bc216271110af545c341fd162bd2a48486de412a8bbbd2666254b4c362efd232444833c9ea24a8b8da9f23c3690eb3388e7057c5c73c961a195fa794a8f914b949f317508f515646d0744c970d2223f8b30fe6b7390d0c6f927d0a2ccf910afd30ccc98835a155d86c5c9884bd470786842bf4485ce57421546f996c6433bd47a8a326883bd50b0d418551eafd4a90d25a24e97d361ae71f286a16268b44c5427c8b2a5ea1c490a2e2a47d030ff151166512247ca94589988ba77198f8f9409bce30d09c9351646d32f5598fb206459031022e88138c85f6f52367a8b383873c362628c8690d42c4d1626eaf4362f151f29d9fa117778692d73ccc9987e9ee2e04d559bc8b8d67f5995210a2162e7b4f90d122a4c147ea1b1345c7d129d))
(k 4 5 5 0x22c7f9f61c652133193a6668f))))))))))))


end OMA.CellWaveb32f1ba2

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9.H4 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=false→c 82=true→c 97=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 xlit11 xlit12 noRed noBlue
    have hn : ¬ OMA.CellWaveb32f1ba2.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWaveb32f1ba2.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWaveb32f1ba2.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWaveb32f1ba2.AtBit] using hbx) with hq0 | hq1 | hq2
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit5
      · dsimp only at hq2
        subst hq2
        exact xlit11
    · intro x hx hbx
      rcases OMA.CellWaveb32f1ba2.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWaveb32f1ba2.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8 | hq9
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
        exact xlit12
  exact comp0

import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9_H1_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWave8181c9f8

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



def rootR0 : Nat := 0x4000801000000000000000000000000
def rootB0 : Nat := 0x202081029140000000000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 96 ∨ x.val = 122 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 120 ∨ x.val = 108 ∨ x.val = 133 ∨ x.val = 141 ∨ x.val = 127 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 121
(br 138
(br 99
(br 100
(br 151
(k 8 5 12 0x28cc31867b04b6133f5493fa59ac4390a16a970c2a3388a915b4b6136d186a54a8950e25d41ac43f56a20e8222f01508e1186774a8ad30d4624eb316a9128cf625434cde970e161a8cd68912a9590d13435af61221a8ba94bd3085f96654934bd0fd1fa715fa9419d4a9537a4c2cc5ea84adaa880a84ad7e901528a30e34b57a2c4090634caf01cebee105dafb4e7a6f958811025ea0c4084bbf44b88195b4e7a6f14648834e7b33408fcd612b751272b546470d249ce2971061124ab867a3e64e1c424eba224ba6149e966f256434a5a5abcf652d16a7)
(br 74
(k 8 5 13 0xa7384385123ed4ec312d14ec39dd3c3ee662561c3473a8a79d8a71d69e6f06b27a7ddbc59d3e563ec29e7a7d9d62e7f6183ee9e0ff5f70cacf64d14e34c57c45d3e5622e2e7f6194f0fe116e11f67fa7cacf6a51165045065a6b699c245cfb5f896ad43851717056a2d864254d9e83dad6232b05750516fb3fcfc51df616b112233b3ed621bcfb53c5b4fe7d8d3a7a94a588ba395f3ec84db4ff3f3d89329228f490fb5897a7f41cfe8327)
(k 8 5 12 0x21a872fc5e8fb50e822f5490ad5f9f67f17e939dc1c5f9461463fdecfb45c5c50853b0c41a1cbfa7943166568599fd6a61cee0e2953d3844389351aa454d2470a2e2f2d0fe14e294c343d3c18562bf0fe282e15fc1cd60af58a0c52a8df64fc53906e114a51bed173327a1c33f618a521cfe42457c65621f622e9aa3212b1388499fca3a9e28ebf6512e44b0c7e9475789eba484a8ebe7b152b1ad856946891fa2227f56d945488b568a344b0c748fd1113fa1d459f8a30de931f67fa79ec2cc52c64ba46430d4a7f56ac69230c61d7ca7a8c24c7b57856a2488922a53fac54f2b07ba49174083d84745abd4e5283f8935789722c20516a756be5d21ec8507f4b88ca9242a0df62444b8832955f471127f14aa73d9741f6a74487f14e7b4bab56327)))
(br 125
(br 88
(k 8 5 12 0x4497c3e8893189152a9c3f8224ea9539889518f6af0852d88999838a25460a6254e67f103273da7c244fe0a5a6a222ea44f61ec18e8e224f67f538a4cac950a739c9d3eb513e245f2bf2220a5224e24ac9d3e5f83fa244264e54a542253e254f6719fa5c27e5a13e84c9d8a12e466b22749627e227f146266814fb14408814faa6aa266af22e2d49d40a7c6e266085999752e7f26624e972097b0b5a7cce229f31835b14314d62a622266c5275029f0a9988a940abc254972e852e4e4ba384bd0d21889fe7e83)
(br 82
(k 7 5 11 0x9f116519f44f946bf07b1ad3e17e4fc65114886f1f232a7c3286ba4a8d16c52724893e1ec9f1f31d24f179092aa7045ce41347d5ad24d21bcafb4c4ee5b277c8ac88b1167d5a9a45392ef9464539162b53e6b9087b5f89faa52a7f)
(k 8 5 15 0x1fa8913328642a924269133ac9079c97434c7a0fe890aa3fd2456d864241e728118a4ed433f9430ff318b8953144492a7f29e562552b18b4916a1a62058a34d6462d7cbb3d12aad18a2555b0716a1ceb2284815258a28d534f99c441fe7e2a65a15a7f0a19e95b110a9359468153e662744194e4e856cfd032110640a8e4ef91122544ae426f54813f2154c1c44953174089f2a4a713e0975a95b3f908549944fad43f65652503174a9fe2209d3fc85f2c31335a9a625c9f0914f93c2455e24f411172ed653f83054c5d3e4fd029d050a0c7308b57a064ea7908509a70909f69851e87577e8c314e7b5aa252abd)))
(br 95
(k 8 5 12 0x4e4589094fd048e870c1e833316a13a617c8a37095d3e47cb8484825a0cfaa958880ccc5aaa3393e54b2f1d23161224c96a942c65b0915b417c80932db1562831f29881267d70be65b7b8b9ec599525047cc5d264bd3322e2672f45d069d0e2126660fa74cf62e9316a2d60e51c80acc9ea540e27d4b5f29327a7b8bcfd621399783854390be62e93049be65e5a854c743887d3acbe666b049be4b59c827be62e7b52d2c215c221454a744ea4d6210d8ca4d4a2aa9f13e244e12931949cccde28c15295599472545d206314a918a05063e55549ac41f2389ad260717ca4e5e4e54999a94fa4448cb841fc9f749038c8f6b10fe3da956b3b)
(br 105
(br 82
(k 8 5 11 0x11d4993e24d0f4f087779399e8314ca9f3bc7788722d3f4f519210ad349536f081147349fe4251d7e232b1461473f3594f499393f93f57e23070a72a445a8e2214935ccc378fa50a2c46642a77cc9c5a8a3196871529c9f227af97788b659acfa0cb1ad0f330de26652cd6f977a2d8a4649507cc9cdf4f06b32c4b90a320d67106f3e91935b2df333499392562151650c6424c42b2c77a2cba0ca1021fa767b5b35be54f2f)
(k 8 5 12 0x2a44bd3aa310a4a83a4958e89d7cd3d523fa4c29e9e4fc5acae37a2e0e254a927ea30fea7a9c1fe7e28e9f1d24227b47b787f9fc46564e4a712a46437aa506275121534b5453b1133d53b865ec30465132f3589792f359bc2833f3e92a7f568955081deb256513331fc4ecbc46444cf53a6b06f448893f6829545884cbc424fea149af42550e2d4f62551d958bd4748ea8c44997119f89ca7abd0834e94ef92563f4ca30c7c9967a11665be8aaa7a156facb999bc1f309ad84492abd658bd1f25395496a3333a7a4c8e8952245aa0e763e4933d89da66830e674a9d168197840a0c7ca3ae91461d34d14e657c8f73b1d225501498ad88b2c57ca388cae4e9f))
(br 90
(br 82
(k 6 5 10 0x8b3f8459fcef538972c8971ae03491c24bcc241ce19ece4a492f1c33d9ccb465a7695865ac424a9c4e88b5393b65dfe5e32c4bcac4f92b58cecaea1b2f3093b1961ed3a0fa8b32cd72f2c64f19)
(k 8 5 12 0x13912d9c9a462a4e48456d24d3110fe1de8988b0c9592e07d90ce5194e8971de7ea750e4e4275d32d4653ee114e3e87b07e9bd2ecb44949564165064e4e21df0953cbcba25d2703ec9d2e891c214eef998890f6539f64f3d1961a4459f54e1de9744cbcd627a7f1243fc241ac2f9ed024452737a252a0fb272042032f30d6493a3a2555990d24979332d71d51e7b39a58af4ac044a2cde3dd94a1d068f2708b1066f4e86b14e574f6658b9d2cd74793cbe32bd2224451212a53903add1c1251311a49591df3d32cbe865bbc932f09120d97278489d1c24253b93974af9064e82a2e942a0c954b92e5a3a44e8e92bb2f3bd2f5510251dd2accfe961514eeff2f13a4ec979ed2e40c9c539039d98e32b1))
(br 140
(k 8 5 12 0x15a9f25e49877a8c97926a73e861974978dd3ae12563f87cccc3dd7c44a7e4e1f44994e27453a4cd75f0731dd960c74155477a027735cce5ebd13397853cbe7629d09958c317aa731ac49d9de1635f14eef9587c962a71629dcce4e27422e962f4f9116ef20845d2ebaa714ec30a71df4b35827cef269ad1621c8b126378ef35935973397a949d856cbc49ced3e2829327c24cb61fb0112e9f45cbd7a1f28b13e9311649a732f0fe40481be5268752a8453df217a58d1d960b128d3f4f9d849cec4094b49b84a58f9999339d81165797512fda0af484a969d93b31ac64e204868a72ea149d10e27440a7df2e10499f5f265853a66f99dac45f5552e8489bd3a1f5621bd261f4a70fa539ad3b32c4f933297412c2f906f4ed74ba8b938c306f50974b13baf65e83)
(k 7 5 11 0x549bc0a24b54b0c2a65e24cad93986f90a9a384fa7543938549874797b842b72f54839c9cfe20c29dd2857084eaa44190ae1ac8849dc5adf24ae132710653b84ba1f29d49ac40b301a48a71667212acb0ef359467d0fe404ea404fac354807f9dcf54f271de0a8c9cc73d539591c2a1a76672f7ca9493810e6f98d658621cef0ad45a7df210e4ace44989343be54aa1)))))))
(br 134
(br 100
(br 74
(br 63
(k 8 5 13 0xb10a769be43ec7b29661aa6732b16e257337cc7c8f8b523ec32574b4b8c322cafb3c5254a5f8f954bee674723e18775187311f33d95a661f33f27ad341e5aa58d329f3913f57df3331862c477317dcec7d8a3146b50d3a793f2ddf6f9a493f4b428d5f95a7eb784c8ca59f652ca5be5464c4e12623034d4f5f35f99c5c8f93d999337c8fb0f33d9d822c83d7e7e1747da248126a8d6e25c22e7b3322e998a791a8dc220e7916a91cfc8f91f45cf5a741)
(k 8 5 12 0xb725a8924c24d6e24cde2a49b619dccf186678c31861f31f99cf418c6f99b3ebe29d52282a770a5ca594b9e9f613d29e82e127eb7448fb0de505c3334989fadd9e8b0f645d4170848caf3f2831f5b8358f2708e13dcbc07b3c87b26d7e722de831f5387b22c26e8241916b76791f282e111fa0a961030922e7eb749a8c25d5a0e67da6d6a0f6671f681518f92dc7d9164923e37ccc7d92f45a8d264f42d6be22e672f27a9688b1173da0c7d4ed3))
(br 82
(k 8 5 12 0x97b4c968933d8a99794d48c64978d3311465399e0a73cb4c418e13f4f2af0f6134eea34987b28d0e0e23ec9a9329d221274b0fb388d2a91f622e9b229dc28df634d4e146fb23e9fcce768bbe4fe3b1466794e4c4bf28c61a2e4ec9cbe666773f83f9dd2228c9cccc519dd0e650cf29e6630c34b3c59418a70de9ea0c3e50e67cfcaac7c6189b29cd34d1c317098b3d0629da629e972f1d845e6228df23a58683262cf1317d87ba5919106d30974b97a9cca8b)
(br 86
(k 8 5 12 0x29c3b09b5392f7ea1c3f87f9987f53a5c1fc3f8f6734b87f25c2a54ea3438bd146770fd438775195526710c39d8e253841e66cf1fc1be92712065787f2be2e4ee3e48c2665d7cabc13cbad397a9d36524bd1a67e97a34c69a8e9a3d49a0445d464bd175387f28ca6a4e761a64b25c21dfa930aea32fa247e899d05a629c7f4391f12614e4fa5a1c7ec5d4627669a9dd21fa8f9c4890f62a4a0bf69615c9369a9e5e8b)
(k 8 5 10 0x13915f49181a68d34cefb4114633a5c34ca0add468312345d462dcd31fa699967a20c3c9ec8cac491a2f41a588b9c42bc47a6c64958d6d397a9c489412332f7e8a720c505fa4dced1212f4b0fd26cf447c91d2e82a33facc7e90926ca58f69a10f4711f1ed34f612e51a258634c28ece2be2f3347e821a68cdfc41b3c5363219d197e8418be8169a9e5e8b12e2a454a5cfe2a4af1a73949939247413ed4e0fe53a6c1ecfe70a444da243d8890932455e4da09a6799e899b2caf2cc32cee25d666b1365ab3c4988b4b8931665aa5c1bc839ea6eb68912e26c3da5d0226c41a2ce20f6e11364b8a595d165d44a9e5ebd))))
(br 82
(br 124
(k 8 5 12 0x8354bec7d98aaf14e4ec57cbe324f5f68b1f62332f14e815788cbed169127a0f25f9168157854bec61d2d2e4f45b8a7cf54f23699fc106d39791f618a4c8df64fd2b4b41273f7da96bf8ba8c3195e4bd161fc2765e8b3b94909d97a2d461decb0cb3ea6cb38f3494b41267d2967f13b5394b3fa043f8efa596714f2f9d996aa3be93194b845d3c65a925253d162afa7c8c4594b3fd1df64fc9e879a4abe4ec9fa783a4d3499fc8c4e8830a7bfd563252c5bd4f559ccbda733)
(br 140
(k 8 5 12 0x14752ca7cbc14e97958832747797e6619612e9bb3cce462928f9dc9f14f41c0c3ed06a30bf4e861a0cbf54a3e979d8af09777d2c0cb334bcee5eb1063aa8a5a634f9d84e8fa77a38a313662843d54c20ee9d3ecccaa825ccd2e1bca5d749f418a5d758a8b1551174f998811a641a2c96a797b8481883a7a3e10653a7c40b0cbf9c8538a334e3e3b9584994e4b0a5a054e196cf5a8cf58c5ad2d16af045d2d4e22d8ad319e498359028345877ac56a296ef61a8e5f4d)
(k 8 5 11 0xbf1175fac454676a387dbc84beab3370c844bda69687916232beecb3107dcfe461a68bbed2d98d244ad2fa587f1524be96bf23e2d65e15f99a7c4596b2f9e94f12bafc7c49cbd46d301ad3e618ee56fba6ce42c5c207d4da054e28c544c33fa2d6a204999170b33391a0c4e66616a0fe9b99d26473b1060ee835266612ea9978e13dd2d7e2ba23e7ba8cec9092153cbc8fa5e23e8b9988fa2c9581a65f5545ccd2626607d9dcfe9323061ce5472b3fd35a6e9)))
(br 124
(br 105
(k 7 5 10 0x4aa7c9fa4c3f8a34987f0a37da4e9a1d34da7cac4cc53d7d3e16e49aa449830a54fe256669f12a4f68a4ee66a7a78bd0954d9969f16e2553a292b7499f67f2313a314935484ea7d4e29c4989d3084e8dd4e9f0795493abd9989d0653089d45a7d472f)
(br 95
(k 6 5 7 0x42454bec4990991d2c52d2a26c52d067d1369558abc6293f1179fd2d6e14b8bd24954984ea0c7087f16e93919178fa5502a3)
(k 8 5 13 0x91a76a30a3a089124ca397d2c29dd2136538cb4fc8d6232d4b57851d7a4fcbd162747d0ee4388b4f9742c4ba4ea0547330a5d468e1c36b048a6cbb478f86790958d1c939793b266e926652ca594f33a3cac15f5753849abd4ba082f70a20efa49d042c481429475688a5ed56672f8c8af0b3a594b498a3709f42933f5894554c245188332d262a439a4c9d5e8af3bc9511977895a4a6d09588cb4fccc488af2f6ae0bd97a6c1f65e4a93d58bbe66a791a5c2455e52d4629ac529caf8b7a58b124cb72087957a5656162a918a24c9f9fd2a4f55709549cfd62af13e12a7f0feb1152939fa8e4620440a54b0aa4588a3292b1918cf1fd26c50935355e161081a4c6506b12553f4f0a94a8950ef49256a713f4da4c33e329758d1e66fb)))
(br 94
(br 105
(k 7 5 11 0x2a4b714b48e823492f54a5c3d8ef379529b25e9f16e4be324bd4125f19289232472f54a748493e25c9b4091f12b3b2569f5b84b8694d9f6467f0799d91f3d87da47210f2954f91915a4fa244fcadc7e426b1e48f96e48c7dcfc30c7d3e95a090922ca92424656799ab69f53e5e93)
(k 8 5 14 0x2245ee66a925e0fa73a092f54b8458c242f933162b9c0c99a771f9094f097330fe5bc8e9614f4709322e96af97877c8c7b0f6554cf619334ec9988167a9e3f2104499ea791a3e9596717c9d0b64da0666b111258858a9a81678cb59cbd2f190aac8477ac6664bc97a8f5b0ef8fc0ca384d8894bd9dde51dfb33378fd14eef4088193b2770344c856e4aca4bf49c84bdf68297bbc9093fa0ade96292b716f0991832d6225dfc4f865ccd235892397b3c4ad6225d2f67d3632b50954659e53d3e52427e92fd13ea99f8b127c525fa51d2354cfd2e2321fb3f49ccc95d3448c5c58a428cc8d5efb))
(br 112
(k 8 5 12 0x7d25ee90b153851cbcb10b149a9e4227493a0c8c4f87d27546504811028b022e825d9ec7c91cbd4e09545a469d13a4aa8c918919e63e25425c865ea7748930a39893f4f121379554e8b73ed952307da8d3490a472f54b4c27d063e89f1627d07d58a5552bf0bf4f8b716e7f14130916935789727cc3588a0a5e8b07fbe9854e1625193e17eaf17e9f3789f53851a7d16836285b88351a2c418de20cce1628325d2677276a3859c0d26145a624c514bd953a26c4e89777acc77899bbe06b111624d2e21c61a05a610e8b20412507571627f30a9c539065f8a72c65e0b727562535028377a8cfb19)
(br 160
(k 8 5 12 0x16e42bec7d96ebf276a385ac8dde2bd3f4ed6f212064bc7d97f33b389997465122bf0bf4989f8ce469f629550519f4d681296a3cbdde2fc2fe7f2d2965f8af7dc8d6f091032961f4eeaf149b395e4ee0615b65a5d3c53e0628e96ef919574ee3e246a5a8ca5abe5e25c5a85d2fafa7904d9e6060fa9b77a044b8a32144b936ad12e41bec779f4f247ca4d9c4bbbeaa77049a0d964be7625ed613653c8c2bd967da1491ad4f29f13b978973ec2fd24a3bbc6a3ecef2772f4198e6719)
(k 8 5 10 0x2bd2aa713b090be28e5e28d03206b39d84f92351d553a27c2a6661264fcec6e9d4bc644b9224cc84909aa9338ca0d3a4cc4ec4ce8e9b54a0cfa42490d2d2abf13e0793fa4c9b031c8d36a93e898848676834baa441a6619654cce8f194e8989952afb0b7b68b75a84dad70216a893bc9185faad26662fc4dad65e2b4152833eafc147234fad5d23ed4f47c57828d5ea727d6a3ecb50b557a9d2f2b0f20fa9112b40ad55e13b3ea0cb551cbe334d)))))))
(br 78
(br 124
(br 162
(k 8 5 11 0x13329cbf13353e4e4cd4f979330e2a791b4c9ea569984a907278b89713f212fe46fb2b650d2b91899a7df613f2726653d2b5bb4c1a6b70d69f29ee323b58e921c998d695ac44be023ed174ae424bd5b2672bac975ce650a7978d308b7d8a769a564f411d2958e999853ba4bf91820cef99a5c9994f6989f41ba4699334188377a8ed629cbf10622d4f6b2689f276d34ac1474109f41bee4222dd327116808b3a8ce953ccdcf19)
(br 176
(br 153
(k 7 5 10 0x1dea31468ca947797d27b413f852afaef4fda6146ef0a330ddea5a59ac77a7e096775293d5063e47d426043fa86a58c87f4bc61bbc4f5dea509540646a0cfda69b13fa093d28418acfc5a9f7d12f418cf5387098b6b8fd05ce2965968ea50b5a9dcf418ca2c5289f4fe4603fa7d0622c3fa7d4f3d3592309f26d073d5885295f73a7e7f0839ea7d46fb)
(k 8 5 11 0x11f0fb9f8a769c8c5088b738837d845b9e83270598ff27186a5a5852cbca58a08ff4b93b9d160a53f963277dd5c9e8837d8fb48d17a59234bc4bda63eca38ff171f74393df42968329e5f19528e7116a122ec32b65084fa0e46fb9fc8445d4a14a7dc9c34c69d6dcf2f24ea58e7539f72323e24cb725ed373a867a2132325e30e3ea19c841cf51f15b698d39185bd7c4595c4fa0e4e17f234be328fb9e82425232423bcd3978fb91df493869b9e5e2564648e3ea1127aed067ea3))
(br 81
(k 7 5 12 0xb74a8b73bcfb3d0fa3bd3345c7c4fa3f41266406771925e45d3da587d14a43c642e9fe761a4572b23be7b3345994778c30bab7af877cfe9614f418c81c4ba8b73a8440afca088b3849f9e89f12a7d12a8b29c4cd4b199781fd1d9fb0c3f93f3395b4c4fcfe2553e27c4f92a6516ea1938c5284a78b89f4cc459514fcee3212a509fc9da7e56fb)
(k 8 5 14 0x8b67a447789561ccc2de7e7f17a4bc38a4d164cdd31916b30e3a26c599373d47c33d8684cacfe13741052a2d373d2824f6b20b19ed644f6b2a54dc7c9ecae6609baea949da827f52c3bd36504979d37f25e74b3c4f97a4d0ef4d92f53a9517338ca5c59852e422dace762969749cd6504a0c7d4f18a4ee421acff3d24235cfc9ed2c77aba21caca569e14ee10fec59e95924f4f1de254aea9dc229d8b3d35ccd16e72128f89342426e3e9fd0606bf12653837a6d222945894f4aa4cb28ad2c4506ca9549cccfe49c13c9f93c7458867cfd37334b8a713fa18571431db68a514b3353c8426d7a4986b53d6e9545bec7d822cde9b12a9f0778a553d667a22e82490957d9fe66d3))))
(br 162
(k 8 5 11 0x16b2b2467392339d2e09b8bd05030925639d2377c642fcea0ef95895c8ceb094b8739d4978959d64697b2aa42cc4a99445b4c4e52a51e42b574840906a3051b0e42d3448872c495a66e734c4cdce34d33a3a2e210309ccca24f2f699d5522044fa5e73aa5fae111973853a2427e46a97d8e72d45542c6133f5a86f32ca773cccfe2724fe12b51094a854cfe42fb212145528cb9d16205391f68912141a4648d097d944aca121f68990d044ae7215f9fa6c73bbe12b524e58c652e224a0a7295089a088cd05f7210a993cbda6bd)
(br 183
(br 94
(k 8 5 12 0x16eaca249fce49387f4fc9fcbc9fc9d36116955bc244486f29d060de89272e13bd2e272e114e4fd2ab7458cb09a892828ecfc99c5c8ba3a4251d67cacff4b04a96c83952891fa93830a7cef99a0d2e0d6a721213f1f4fe768324ecb3f8e11339e9ac24e7f84a54565c249d2b17044d44fe4ed6e5494b2733d0d6b72a60f2145b9c1bd365b86f2aa9f54893d0612fb282548a0a26b2256024ac4ce7a7f25e0fe9b25e899ead672d32b249c73ccc95beeca49c99b9e8e0fd4188b739c40fe1425d45ccd4e659242046f27e4e27df689a093b13e26d2f331f6e758845ccc4db3c595554da03274ae5f19)
(br 82
(k 7 5 12 0x7782dd174b5ac8422e83458bf34e06e90b738429d6ee707d3fbec7da7e433920232c4b996484c30eacb459f48b87f9f8a7b2e4e837386f69903273335f822e3b217daa4628b1548811029f8187daa46595945b9c7081ae66a3aca7e42484959de21c8381ac68e16a1ad469f2668b4ae5f19)
(k 8 5 14 0xa92cc25e42cf1d20a75a8b59f9ae4206f90b9d6628552b71395a896c05ce40d2b699397da7c698b71ce5f943215485bc5dd27516e2fcb5519555489eb9c518b75acfe721ce8baddd28111740c4edce1bca5a76e75bc84be8b7276a325ee790a0421dce6e9031cf17a085b8b74593b8fb9e422ff2134c2492f51b7503594489b1bab728cb39c841a2cb713f4bd16b334c4e52a2550eb51164393e27c9569c0dd22422666183b9c439393084fc864edd34d52504499024ed3e4d8cb846e8b37388fa66ef3760216b2b16b17016e95accb56b037482de5b5929f412664f64ee7103a0a06123ec96c9c958973be4e81d5c3762e7dc8496a422074facccd521f67789795d544cc4fcedf677b9e32b1)))
(br 94
(k 7 5 13 0x590b7458e24fd3390a82e7242d32661e94320ad4a10cf5aa5e50d234bd424fc4aa8491a5e246ef34c8ed2c3f92f476469b9ead4b3391212c4e24e49fa6626ccb29e4e4cd3f7dc84a250aa4a084da473f1660b59ea5dde54b9e5e49d4129eaec8c5b9335067ae74ac249994b0cf81cceca13f335664640c5ac9c498c33ed063bd373358837a44b5266a5a5cd34865f19)
(k 8 5 14 0xe72d48104ccee756ec848b9232de06e92b251dce77a071910630d2e267318193122e48e42fbb2aa42e25d748dd0999f5864fe470307b91bbc74c5d022d52a1ce48e07573f4919de2aab139e2e45cd312f2d9fccd52e1266749431f733549fa49c15307a5cbc748bf548e99eccdce4844cd7ea916a4cd52fd818b50811169f99b9c5f92d50e4e1ce5fd2e66a93a62f1d16b8fa4e978fb91870ccc7dc8c762a42329b32cee619231a6cb4f90715216a34c8727ea59accb33b6cbd17591d20fb999a69f0fa8b28850df641d2f45ce56b1d9090116b2125e4068f1924e9798640666a977921146b51362fe664fc873ed16a90e74cd4b41ba62ea5)))))
(br 64
(br 124
(k 8 5 12 0x146f22bce942df467a4e7796e116af598ef34c791954e09b3cabca4a9c29d265fac58a15ca72442667f619649c87f4cd8624ebcd254ec94a8a0b4c958d34ad4ec9286938af95bec578fb2c8a7163278ca146991958b169a5d0c558a8213333e86a78a3ada0c34e9ea732869a9222d07330af33c28d6ea74882be8e8358c9e3217e7da44938cf578e9539445194f559e87da4eb71f6a799497d04538ef518a35f56212eaf95c669a7d)
(br 94
(k 8 5 12 0x2dc3da567da9c16319419ba255929b20e4f6763753639c5ac1e961ba6b24c6ea6e667f14b3d962106a58fd1e6572f6484187b3ea4495a556a12b679ec95a55ce20c41a4c26d123c9ce48c499e44d8ba89a0c84848f273a55f6af126276909fc97aa536d315a4185f0a957bed4e20c3ece726a9c539ae7a1f6af1f6a709fb4d36c3057cfdf634e3e8cd04418fa5494ee79084d93c1753626d9e83106282fda596a3f53373a9e5e8b0c339cfa2a449df6a7268579352f4492724c4923229d86892629da426e8b3778c90e777c254f2f2e83dbec8b2a445acc1ce8b0aa3f9ec9aa73c92f39c648c33facc164c63bd9e41c2c8f73b3fad4739867d91f4bcc34d9273da9d2a077a9cb5a4953230b5939370716a48c5d44c256297)
(k 8 5 13 0xf69f15a15a9f22646b516e3d854a8d3ebf15a6183fa54b716ea315b318b817512918ad3cabc2555b3f90bec3bd464fd1f1df233d841a8c9fc84a490612a7f07da49529357c5df64844867f1747d2729229c51a0e2f3345b9ca48c33e873a7e47d527d13ead908830adad89b91a4e9f77b4cac8893a844a5428ca716672b51df4d2e8e77e95925645e4212b2b14733acc1c4994e14e30d475944a325d6eb845a933848b516ac5ac88bc269a24c358ef2da8cbf5689b14eb51525b9de9590924f3d534ef3d8909518bafd36af0b716e6b4edce112b7212a6bbd6aa33e917505bab10fb6e94d56923282fd525664fd2315a6e9094a8b1a6ccc5689329d66af95839cb359179a1d34388af22e8648c579165d4dab45c453b767a49c53b749894b9382ea9d5eada0beca094f56bf62ec9)))
(br 94
(k 8 5 12 0x911863bcde2b59e971ce22444a0dfaa71f22a672930935793e127a3a2c61a254e26ca71229f35cf42b69f918549f479186a0a25a622ecb095c664ea713e917c841a5c2a55e09fafc8e4ea70a98b8a99f856abc969315e3586f0eeaf25a25f72108364a12192ad2d59e1a6cb3752616b3909b998fda5a0c6496acf1133d1f32753cbc6e88917d6a0f94d9f4754181ee8e8924c2256a6ea6d5e09b41be64e47c2b48995a9cdd0f227cea834bac43d87eabc1edfa91a9dce2bc27e6695bf453e8229df3277d8fb2b5a634c3795e2bc8a894c5ba48c97cf49192b48e12fb1f61364991c456a256d31fc8b08a3f8cf25f434bad4709414f52f93a9d9295)
(br 124
(k 8 5 11 0x1e41fd4e7514e950af12f41a7c9b1a67d9278c916a742895a8c3ee4e4adcea725f4112b5192b122739c54ec94a8a715e1f6834f8fb2dd361e4c522d4e85186588d31864fbec40492e753861a8c9395f69a9d92959e9746297e39e4e49ca3254ea12b4b9d425e66a70794aa8d86254a74bd2723212b2f6984a9fd5e1e4fb46546e74985194e46526244ba34c489767b2308b1534f738a969c9c5494e27aa769cad6e14649955a4996244538a75ba4e56e71264bd234dafd627d)
(k 8 5 11 0x2bc951fac31ce26c56b4d17210a728dce47d86ef0952462e2144292b412c9490ca4986553a145254ead3ca7c678e71f721459232ddde0fae754879079539747787dbf4f29515217f4f3cab53e751222b2791593c9d52a30c488a75aa2c499d2952e84ac5c28d0e2a56e8904aaa5ce22d3e14689a0a4dba13ea90ea34d1223e95b9cdd54a55fae124629cdd186ad7d89b0876ea9c4398652e5ead1464cc97c9d4e49dba1874329e97c9d5a958b8459330519d4ff2b61891c265ead093c045fcc5237392b14e8724e5edd54b244d8a1c2450d6a7d112dd579113744db264e246b51ba89908e70af91c265642473cac629234dc444da1295d348c97ead24609b2ec845191493a47493ca32dd4f8222bf4d95cb71d45189b5fa334d14e48d3e45c8ba9d2a48cb73eb7552b1)))))))
(br 99
(br 153
(br 125
(k 8 5 10 0xc552a7d471923a4342757f1952cb4102bd93946444a3c9d2a2fd5906551c458a0bd28e4f4117f474e91949c8ca4e650812a4ca4fd2ea301f4ff473e64e51ca397e328358c2422506579275291134c20ccb8888135aa48c94b274f88ebe4554debd1197c8a98ea953a12a3f0ae3f82d67e9539abc0aaa917a939e4d69f127578ad4f88915e7d3284b55a9f4ba8c578734f8a9143a0c1d19ac89fa14aed0c57829af53ea988a0d6321)
(br 95
(k 7 5 12 0x5889da5c84548a52d6970126b0912d0969f5092a53b351aa24d63410a34054a5892f07152cd5274b90c1c2766a5043550629438b553a5244e96a244fa8358cee3204ead6da830a52d697018ec0c14b19648549cc83184529ac23a136328141a753e10944686951520c32f8ca7c3590213e819089d324a7a0480cbe3288a0d62eb)
(br 105
(k 7 5 12 0xa51266486148461cf54a7f186255166f1461c2894e67a4e454c76429f13a708a3648c50de35a754a38422c96a51390873eaa54a9d90cbc324934fe8212e37cbe430712a4ad867c88b14630e7b2b6498b09090be42d4df1d09537b249a857e424abaccb8ea7e4f01093a964226f3d2435f3f8c59f921314408795686295a8b51c9d3f11)
(br 100
(k 7 5 8 0x4a9bc244ef8c9ac28d1625ac328c619df3d95c2414aef8c8a32549a8ef93dad16444294d609352cbd0f1975c048c8ee21c832770d778499de13d88cfcff2b848239f49387cd76327f011cc3193e8a09f418e329141abdd6b1)
(br 90
(k 8 5 14 0x5648130c13e6b08735b0e06e10fe20596418464ba75a0d3e1bc8cc3493c251638432e4f211de4f997192d64bc545967592125d068f0d06593f598c88b31c254e0ff212aa6595597c641feb31d80af496a3a083a0c9e1210677c0c77c249d041c65d62328335a7c848ef81a5c40d0990842a5e324bac873196a70af8ca0229d4d86d2c1fd4f37057bae2e40e3229ccb2073b90a0c1093fa0c9697a38ef0fa5798c0f327a4c1c8e8eb31c644f5de8b8cb938cb45c65c9e6e09725d66330940ac48091d1630d8c93916319232ef12ec38186925e8ec0486a9c8092e50b0cac9597796d2a70309721e076538b2e42a525665a1227ca498e4e4ac4b8cbaf88318e93275393d6292712b9e962c50a5658cb58c866e09f3990d448af21a9f41ac63311)
(br 80
(k 7 5 9 0x8b2029f206d5045be602a50c540cf96a8f93154b1702a6567cd3e0625eeb80c7477893848a928cc3316221df01444629f21fd7b094585520c1bd7a4054a8b29e405093fa4dd73709d0a72b5d69f7c92d4046293a27d27036a8a724c4854e09f90a9d272b20218e128b5e91131475c04c31d63f87f4383ca7c4fc06421d70197a4d4b19)
(br 75
(k 8 5 12 0x1411d33511632d3e09f4ec0dc24ac4bd264d612a76a90d32c70a06a7116658819954313e1f596a99ac054a25ea71037090941cfe4b58c8454a071d0bd32e12257093f86f778a34265e29c54af41f32d51a942f54e25eef52a2c0ca2e95f81cd51d5289f0a5359132f5eb2e023a430cba2a5aa27c895e838a9ce94093421daa2b4ba4bcacc0444c0d7a13ecb14e65c25035508b038be4d67d14e4fb2e42a54e853a0c539df2b0894f9de24cacc0503a58ef1dea79d9ad6319)
(k 7 5 12 0x912bc87084a9c40eaa0baa728c9a9d408af1d657cbd26d513b53b0c5195232c81206896283e4ba75cbd0a1f23ad4e05a40d3c9d9765e205464d4ea7c4f9522073b20281d2d4e116e9196b693b152499fdd297934a5ab28689f3a607554eaf430e5e51e060c277c0e7610a9f0871023cd653e610aca76ab096583188598a4c5f111488869f49787d40be526af0812e82f90daa9853a4453142a7dd6b1))))))))
(br 128
(br 147
(k 8 5 15 0x2841d67953b4c508a3699a422d4711121758106a369dad16f90971274b8cb54849094a94732c212970f6c29f283a38a13e4849066b49cbe322132123a4fa55a623347044d2e8f2113e41838a251622469d1d113da54b59094668e889ad6abd0cb52e322321b4a6a71119b8f94854b12d4e65e90976328b508a723229cf629d972123a1ecfe7908b8ca221174b5ae3a6b5aa944bd2614f4ba392e088a0d3eeb0fe52835d2d112254ecb05397eca22f3d0fb1d52a227b5aac49b8274d7533797a27da61e4a7a2257af49a8bd88a7eba06f5e87b13b79272a79bd4a275391a4969e53eeb25a215a6cb23a2c4978f29329ea58cd2c5e93d29e216a29bbe63b6b53890a942228ba7a7c5e92152ce4509115e9475885ec854b195ac144be9e7c8b575850c24759bc4462e7914e508a15e8852f6330511252a8c8b93784a5516c9)
(br 139
(k 8 5 11 0x5fa4c7b17e9bcc45fa32648c913abfa8cd45a92f25ecb8c8912c57e21cbd10e4a9cd93091462f52614a2956a28c52afe334b3d814a509fe9f4b4588b14a2951630ca5a2d46c910e3252615283328a53dafe6a2d48b0bd045a2546c92b861992a35386497ea349d2e5efd13e5757e4d59624cbd1fa8b0fe30d168309d5889d6a897d4d7a126a325e4195e8b50c64ac84f68e6f44947588c30fe539ec538fe8b52ad44e8b128cca12b1d14651d4afd3dafe9721)
(k 8 5 12 0x30c77ad48496a7b16a2c4bfaed2c5fbac21d862febaa788729c7ca4dd719082aa65abae3a2fcb59083ada62c65b1d18630e6a2aa9faf5a65ac86870702fc30d6b49a5d3dfa116a527224696930daa4ad44b822c9364d3dd6126596a229d17492b2358bd08722cd6c3a9de696fd13e518932c5d658c1acc68b2c597098c85894a2c54613b1982d2c9c84ed6c7e9174b2c496b509d82841959296ee294a73cc6696c31aa285195ec26432f)))
(br 98
(br 73
(k 8 5 11 0x97b543e92727e06b107f2be969787f58d1c28d4e2962e8485192f3ca9e322ba27e07191fa27e0717147114266ea11099e8710e3095191124e49e5e6b20632d039c89bd3e327d09ecad273c90d97a9d4ad309b86f93a9452b4d164f41e6728ecb44de720f26f0df2b8e8a79e4a38cc0c409517ca221031d256206ba6d8cc9d4e4e44ec645396224495a84b19ec9e13051fa40c52848cee07193e88cc0e2e1ee12bf)
(br 79
(k 7 5 11 0x10d4148891d3e41ed4a3e4a31982c9c25e818c82568740c6421e564dd2b4be336f3082572f40c6495c44e6fd13729e20cd73b828cb8bc0c9c905869052d495841677395ac7417f319b85fcc65b17818d316a5fc5e135b0f993816b4995c45fa2d469893ce56b1d0f7178185088958c5c0d6837c905378d30d248943059ac9c2fb3726ea4cfc284bb3995c46133d)
(k 8 5 11 0x84d1e0a40d1917f355188b9de832154e2a4459f613b2782a9d022a48ca12a343b5445c8697e13507090cb20e07190106bfa8c0e328115b114888ca0c445123ed5b41c2546b1139207198287ca721fb2f8c9ada63ec69c14fe465270bf3d94717022339829a486cbda6a74882fe3275c5d0e46483a324d61b3922e41497a6f1d46672eb06f28f2f8c84094797c6696fd25e82a967d85f698829e4d33d84668e3e4fb34cc2792222693d7d9ac7788edbdd70537c9d16a5)))
(br 88
(br 163
(k 8 5 12 0x49c9c2d6570d2561055ea0e4f112322d65a4ae9624c3d93c96cc465c9d060ee0ad44abac93d89bd250e4dc1854f3b41c65df031f66484a96aef2a6224ac9597ea98b89316a2b52f5512efb8c815aa716b39cfd2f2b0839f83da244198d4efb93c241df030af8bbe69640cc39d8730e62bd262149341a9e0a2770508cc14f6b7cac8c91982cbc9782b6bf5524f3f95c249792b84a0643495cbe32c34b90909ed2cf7175f870a549f92f44a5c446562571140e862bcbf25e29e564b8c8af28697939ec3f8730e74b16d5ecb2064aab62330540e96415039da0d6b21)
(k 7 5 10 0x4ac2cc5c839175f852c1c44c456a13b17044a161b117dc8416a7dc1c1f6f9a5c5e4212f2127f2b17e95c5e13430a5c5d7e41c24e965ac5d4a23a1e642b581b8416a2867b4bcae12187110839dc0e42ef1065a90581941283030fa5254a52682fb90849b247cae229c4a9fd4afb8b8fb0fa6b0833e83e9969a8294d45c3d85f539f56a8107b3e8fb1ed2ac912a7c8910fe9d4b89564a4e1327))
(br 147
(k 7 5 10 0x4fb4c5e8b54fd044f94f6994f3a44fa9e13953da6a5b5be60b1d1aa3adf21ec96d3c14b45d254afd5a85e8a57c8af29697217d81475f9594fa5d059317069cd55f959f220c82a54b54092f1429f3bc535f651c9520493829342249b9f59627df6635e92f12a3ebec2f4a334898a04953dcad9309)
(k 8 5 14 0x14952bbc69c748e857d023c842d7d4a7f088bf6de9f9087b09135ceccb81cdc1ac509cc5292cd225cd321b696190914b313843d8d384c446a96a7091169c8414b317e84892ac98485ec26222d51117b09909febe192fd3555e32c3ee4234e12c3206386420792d623497e8fd2b73584a7c505117e93922451c464234c4d53efd8491d4254dab90921a4157a7f75d7e6e1876f1866488b30edf0914a848d388c85df2b26203e9bda6c984a3b2f07ca3a4e87961beceb52e422128b0c6c99a8c9c0dc2297210546932b8883c9ec8b52ad427d1284a847d92b2bf2fae837a4cfbb788b30ca788924edf41a5b25fb17))))))
(br 129
(br 78
(br 95
(br 77
(k 7 5 11 0xb54245a89f170d5848ad93e2ec51628e8d5848b50a52c6b64f8bc0426ead92293408f94a840d54de2c4870815894a4f8b9052c48ea956b1f2464995242497409232a43a509a0a067e4246d2128c946816a8124fa6f2a66aa1c1f6a621cc2a90a3bea054b33)
(br 117
(k 7 5 12 0x84aa4cf202b72461528199885254de3a44097c91902b75aa7c4091f378435331f3bacc1942c335808578f9dd2219e75294678778fa64fa1c49f9cc2d4e31f40a8c9f9210ee914c88c8c2848be90c17c86654ccd48cc153e1844ce32812424c646a9588b50c52a532416628cd5e3a1331f23f377c8409349996227c9fdf59e711334cbf68283)
(k 8 5 14 0x54a966b334dc9bc64588f91267ca949eac66e31462be4a089f196ac5c24cde273330836299e4f1339ca33413e84ce1b3921b195ac740b527a0c18a9941a8cae1195a9c49711d3e8c546506a3678d314741146485a6994985a8d5141499a59e296667c93354c7467a02152b128c82a7c4fa4c49c349a266810fb0d52a6f192dcec4c60aa0828cfdac9a4a90fa27d314c9d414a713ebe66a14ad31465293e4c539abb149ca6a99aa6461a499aa40eb1f4cb4ca8a82fd908a0953393e46989f279bc628a327efd27a8221d3d242a969a6499921ac8c59cad63a132499313e506c527a4d462a65ab0121a4e5411017ea649cad63b3f1199acdc2c6020e24cc744985751b54da28c49b15024746154cce96155809345288113e48cd666712420b65898666a9119418a5264ce2d48c8ee7d0ba404ee9951b16766b)))
(br 75
(br 103
(k 7 5 10 0x25b2110e3554b1909520d03051054653e243196acd456597231fa8e87b3f68232c27d96ef9185ace5090f665c9e0a4d5410b705081828b16a9344089935453d0642fd8c9546a9fa528a514acb9196a3548cbf465a949e2d4fd4a88316a7b588a51ec8b0b13996c505398694b2127286ad60a71)
(k 8 5 12 0x1fa7b23a4746b5a85ab853e16a90a6509779231c2b5a3ac48e89f23b27908a94651d7e9239f939135486132309f84c65aa0b14dc8c58c644d94b2135b77884d6d3f219bc044ad2a0d674d542a45d909d2a54d896c767e24624e560a9acc8d97371162129565dfc4b63a162a991cfd3e1aa7e92d52c842964221daa16c9b58c649089f6e852b5633350a16a8b1438af9ac3ab2d3f2377ccc2e8ef416d620ab512d3a6822d60b5b9f92d23aa923b197e9394cc90d04549213f4d630ce624f172b04d909fa7b0de0e24a8fae19986914a43e2d869b6a9512cb19233234d44e67b1d2a24d63246643052424860a162e99f8d326c9b41868c3102b113370a94fd1a64987ed6470ba4f625505152b14dd6e6f1f))
(br 105
(k 8 5 12 0x13ee991c3477c84142f94e69f1d14e23b393e54a1bc7c922a714e99046516a73688ca9d222b73f4656a9f82b148c8ef11622d969f14efd909191fa55449c9d3f215e919485f230cb50a94a94f4f12a2ab2193a7c4f8d62d6df3f8ec042d6721124d94ec395870a3b390e14756a27dfb594a88b2a66f15bbca6ee115ba9a9413353ad8a9932c37e87d30c989328ca9cadcdd4b359095316f2316b3f26e43646a5748a727e991862465b5314e136a7bd9472a74326853cac5a94e9b52c643d91613dacad67e22d6e16a8329d4ae928e13ea730c29ea699aa84d94f5352c860a2b70517b49cf686a6f2112dada6e4b64605b1cd6b6f12a8b5b9348ea0a748b595cfe831f)
(br 90
(br 142
(k 6 5 8 0x52c8436c04918a1cce43591014c91f4094f28c51c7cbd7e9274ec5ec044b4bf1f0bdac82fa8ce24dccd4b190c5a7a3e53c99c9c4ce4e5f2330d5289f196ada04cf4367f39)
(br 160
(k 8 5 11 0x384b70e1a7883212242e174a9d3f3d17a3867e2468714e7e8e2810aaad88ccecb6465d6831c23867e8b4fccc45839a8e46116b7286fd9089c8cb4cc8432c5ba2eca1bd473dc264e13e832c505083a38a728e8382962bd8cb3c14ebd749558c84d257471d2828a7a3c9c7125a566563db84be464cf16b4649b39af54214e37a7ebd06f5ea6c9ea8e4b6d6e14589184a9036f2da8c8c89f96d2a9b12a254de9ba2d6f1f)
(k 8 5 11 0x2b31f82ba43f6b3010c58b8419624fca3afc164f09043addd21633d48c27d620e6b15bba60a1b43694f4ddd35970cb45e852ccc296675d7082c4b2a50a536b865b191162f9274648ccecb29019f8539ec9f9bc8d7a4dc998a32f6cb197092313f27045a8d322b73f4fb1491840c66a64ae1acf82ce49391624e49d7acf538cf20b0d08fa65c3592f8399167148d3e1173326e22ea71f137bf895a2e8f6519e20d3e4cd1923e99d662e12b8cc7c5ba3250cb7acb3e8ebdaa88cd1c30d65a3a964667627c4fd4e6f59027e66834cb85fa30c4f9ec1a5de43a6c4d8711019d9ad3e8306b7793627d1f33d0647c43a6c1ace14f8be8336a8c4d8c310eb7146818f88367880ced3e5b2027e88141880cec3eb0cac9a5de30ca3cae3e2328367a2d4b21)))
(br 110
(k 8 5 13 0x224544de153515387110ea945c7c658b7d65fa8cccc4395744a32c30711128ca9c506328b2423891248632c38fc14565124e6421de1a48c953274fc84909529509f4489f20632a399854a62fd11653a1c12a894e54f3d28222e6a9b8a730c7b22ea7218fb842ab219ca32137394660212a4fccd5247c3be42246ef8fce427e661593ecae3e47c4fccd071951b545047eb5495a9e3e3842631f9ebf447ce64faa50e4648f93948a9e0a26f350f61ee46ef1de3bc17d169f406324c445bbe3e8351a64808e196a622a41f4ee54d443d87d2649b3bbbc2a5329f2688bcc44c5de9922e13f5996aa67eb1)
(br 80
(k 8 5 13 0x5ba8c519ec10a5d5856e1f4776a96c9f8b30faa36ac8c2dca333854cfc51bf50f37106464d551836b0c8b82861a3b197e9390fb1f1f3171fab30eb8b849c5e12b72569b9394de3ec39f97c21c909749fa2519619231868cc157a10e919f45990e8b0a39c843bf6322b33590b0daaef16647d3361875acdaa12b8ca3ebd136d514e41861bbd1616ec5045dae3290c7cbb05050633335eba45491f4744db0e0a2a5aa21aa86a94f3550ea9106a088fb550f197e9bc146d58f8a3918b702f9746951a2c22c898c88b1ec2da0e0abd16e49d39368835e886aa0c36ac7c5bc74418837c89330e3a28e13050e284c8e7ecf)
(br 130
(k 8 5 12 0x186b72cc4889ec9cb375a9c4f8895b87b538ef47d364dc4f87326d12a77584d8b744d645390d3bcac22d1256b3e421029b18aad136568b32b642ef2120f6cf90887224b31129f75a9c435523e2b4da5382da7c8fadd8610962986ad119476fab7458c52b22dd2b8cc7d3623b2714ec50952327b53b3dd65643bcac1ecef53b3e424d0713d8205d6a724c4889f77a2d8a23ea730d36a516611940b3cbd13626df2a50ca4fd1f388590aea362a7d1628e22e3eef02597c9f13e23b3f2f95c45c7d46c54c89b1df4715b4c95b4fb1491a7e7793f48d6249c36c8d5b24e8b51b3e121231f19e4fc9c28d1d9384d3a448a663f8117a2f59e3ad3e2645e93e5d268f927ccf52c64aba3a424cf27e4e33d1d19f23c089f14740a46cf8cdf54e83)
(k 8 5 13 0x13d6653a648faf459b54209d6cf1d62f8eb20a7ce923e47d020bf1f1df5f4c8752059e40491b3c4598b1f4fa8c26445af53e1d69f1f2cf53870a9c27ca217eb233cb6bdaa8a71c21ed7a2f4ca9f748932a2185d639a7d62242d51212ea7c2e8963eac4628cf3be964848ea825f12eb20f6ef1212aa7e469901c4aecf0aa9f99845a7dc2815193433cf64c53e51d93b284faf5176a89f14ecfa091d13e27daaa9438a7b5447e429904fa2daa505325d09f14f6ab3e668151bf46a83e48b1171770c7c21cb199bbd3610e3dc7cef23e7c9d32733d4e26a99b2c205d6749bc75a9c3289dbbc2a6a66b9982ccd6ba13e2e1d71774a2d3e29e8eb3c2d9029f07e7c91f3d8cf4390d1f2592f9f43be6622e3e19d1d67a6546a5))))))))
(br 106
(br 103
(k 8 5 12 0x49c51bbc5183ea8dde5b1625182f51f41bbd3249e126b12a3f44ac9cc60754ca8ddf2d09577951146c58e830cf23abbe4240433a543ae4f2117a3bd2a3be42832421f490bbd2aa391a842564e3bd2e0f7275780f29590a8d861232d14195c9e12242629df2b090a555e2cb214bc9d17051338e8fd27a9ca6b2335827e731d0fa719dafc1169f21aa344838a9477a8c5890107d95bbd46894b82763ac05323ea8d7e21c9d8e29712e2655e7b05eccc2f6677f3889980a4c4d65a40426b2d95bbcc6a30a7d44e251d2780851a432d1f5de8b5084d5322647da0baca7a8e5089cc7dd7231fa5e88b2be97a08b114a2657e6722c3687d45902a3a7cec4092625cfa132810ef40a5c27dde5b9d9210994fac457840a7d634f7597914252d1ca3897a59e4505dea345ccd0719)
(br 88
(br 95
(k 6 5 8 0x13e505265b13212299cb612c51372d9014ce771927632519a891d23f211268fd05321033d25a14b21add462e406122447313214b213ea5490a320d321464fa84a06669b)
(k 8 5 14 0x3ac25a4b666eb4f8908f48f8bb2d519d44d8814f8811464fcccc215e812f451cdcfb511024c89b2644fccddf3b0bd15e505df79a385ed1e3208cc8d2157d1e13051322669247ea20af15e4b3aa641eceb179696915d2ba9b4ccf60245ca8bac8f91f544faa30fa11241aa341778794d89320c9b578994fcce320f64189526e46af2329f0f22bc692462beb279ae9f642dd11725709a39197783ed463e2129b3bc465d71f5988bc7d46102534cb09048d1e8226c54c265a15309464868ba9b99a0c24dd6425227d57b2443447552acb84778ef206971941877a7c932b6499ec3863e5789997b1923e99c8dde4b4c83d94710653503334dabc8c82e9d4d680a7e1297))
(br 98
(k 7 5 10 0x24c0999da7cd62bc2eab29f9984f94a29533758fa8c7c9191d71d1747ccf55e1f22fc5c930557ea6546a1036c25221744666e934242730d26a65470512650893518931323ea8e761f413d029923293232464fa0fa4cc66661f44d612912022453e999187d296992129dc8e6ea33591945c4890a9f1264288c9f48c90717529b423317368912333357a0536bf)
(br 128
(br 95
(k 6 5 8 0x9b88ca8e665b23a4244767b334d89b14a6d426da4251f26d22930611b54a2461210a1466d31cd40daa36ec6413f338ebf5326b)
(k 8 5 13 0x11f37a4c9513212e8912299918dd4741ccc3231176e8399333796c9191cf52a2127b22c3f5064892a6b0914d91684a4e429f1164e43cc8c41a7d2e26d23465920d64b9169f49a944aa9630d170974d9174fc84485fb1f6e89da96872760835ea64d649c86323bd3d2129e9de950972a89356d36035a64f2551429b4f86b1b4359e5df2191acc28491142993c89509599d2d161329b1327b11f485ba9117a9549abc8b849a563e4fc9b12f2708b4fc849a8a8cd4f71f6e9171124dc7d924dd3b276106fd64a644590620cfa4753b09b8f95c6ea7d326b12e50a4c99992535391592ea7c1165d4f85d41993492c89b8a79ae775924c8fb24da4266a898c84a89f4493b938dd8c89f77984778898f8ef358ef528af499f426e3e1549b5786e89dc9c9a6b4f86b0f69f77a6646a3))
(k 8 5 12 0x9b04bdd67a82a7c3084aa5d86a91fa265064b52a2867a82acc1521f66add3243d8dd7797c2f85d96a867208b51081a097450c8c9baa30525a4b47d50861aa6a3598ca8c649396e97e37632324dd17c26e46a1057cf5bae113d918952465af925a3adbb210a14d850a8c25cfadd9597b19998998f72d26a96be49b82bdbae12f843a6d43391660eb375089b82c8482a424dd471923226d22bf4c89720b271d66108cb7656ad93d26dd6b30dd103559095b3c93d5f89b17e1d4f3214aabc9e9d64f5364f4254f3215993d5fa849b87d0dd3e932558ca8e8293)))))
(br 134
(br 88
(br 90
(k 7 5 9 0x67cac5bc7c95a3e7d4b45063e51c4fc8c2bcf71faf88315e8fa556ee90b7a08b7a68af867d1d6f4195c2427e7624629c9ba387951eaf417784767a20c424b64ad5e9ba398d6f21043a8c9b77a768e92b8f890a0ca6a6cae92b4269a7d4b68f19)
(br 100
(k 7 5 11 0xef0ee538ef5294d0af3bc57cacef5d0af3bcb4fa910b79193195946cf053a54338913eade825043eade5b1f17e5288f93b96d06be17f315491f224388bf31a0449891198cf9d9f432a5aa58c89b0fb4147c48936a095a25c9152c65df33)
(br 95
(k 7 5 9 0x13d0933c91f3ac914193b3ad0a47c4dc848fbad2a9923206b33cec4267e24e6eb79e89b92b418f91d1029bd06a27d041ced373189f0d64086552a0d5207335a4c47532264918ca12836291d48c43a9427683409f4424c24c9219da553733)
(k 8 5 14 0x3bc8f94790aba15f47a58c59bc6447cef428ef4658a992ae2eb3b13f4f9987d4b68e47c28c5b68265a8ccc24575778779f59f3bb585e9d73351c4284749a812f449a154e15e933ed449088126e662153e2f47d67cecf255c9699457d3c33a424899ea75289b16e850914089127cca4ed415e94a27d0b191195290ae925a47e422f48fa16329982a0c15f99abd1f33899926af47dc24844294e21532677789f51d4d2928494e95295522465463ee91214cbbe0a47c9fa3eafa0a9da54a52a4538e9428a752b865a2aecf187512aeb08a733ea38d11f49ab427e7614e9340a144195229d2d32a963297))))
(br 98
(k 8 5 11 0x29c69a2c9915e9323a11d9ca95a73d1c226696272995aa8c4653e11940a7c16d02b58e84f82da0536474af13667419bd4a0ca831364fa149e94b27b5741c7532bf01a4daa75289f4489f1d65189f95dd42dd464fc20d234726cb5322baa5027d4b37aea044fad43d8930daa53c92226f5d14f9d9539bd4502a726aaea3e998c849a7c65a6ea50cf5189f52d3c4f89f40ad4409de55d3e9b8cf27d3d95a9c09fafda67e1bc9f958b5c767aa3a667305)
(br 103
(k 8 5 13 0x51d3b23f415ec8428d217783ec8cfd4d65a265670894c847c832a26b49af683218ca5c295461193c845bbca3a46834cd0642282a330847532a30a75e8a3bf65b214494d12a5ed04fd0950955ea66828eade7ab50814f81e5329527e4aa05461fa991324d5faa31519a9357ea95061025293d4cade76bf28248e62544ef11641adc959410a777de68f214495b16f2b9c8a3a6b230976584fc8c56a5d4e484a3ad4b7a9d132b8cc145a9265f94628297256b74a9354e4bf15a45a8c4660aa9e34c22fc4657e992824ad6e950bfa081ed26ad2963261b292b08b5b83d9548b8c92305738a4719b3a8c2568b9892b9cc1512c9)
(br 83
(k 8 5 12 0xa7abc0fa992f4aeef26e9f0a0d9dde9703be826f0f32323a7498426e8222e9e77a257a4754ab50ce116e1196e905745d3d5e29e619174b77b24a38bd5a877ceda613284dbc205a6892be562d4d38e89f1c24c897594d212e9917a4cd04d6414f62d68eef1de709a74f91cf4264a7ce63a4cc28e9b3928f2d11622d9222d2e5454b3574895c6430d2ee1908ef1d34d47451c994dcf661a3a9711d123bc92ae1246a54da56d39e9350795acf4a394f9e88b2966b5126a9bc644b68f218295114615b41d4cf32116a1ec8b4a8892dc5aa7c56a046e12ee117aeb13e7092e8bb58bd1929b1924d91690b84d312e6490210a834f8615e89cf2e916b51c4ab4dc222c4fad434d028516abd74cf6831f)
(k 8 5 13 0x2dc9909ba08b5a2dd2bd1352053e2469b5e8b327c90af68221c5490b2d618599466b2428b4ca5c7489f12161aa425516b77084fcf57ad313d5b91d12e4dba416e7da0c857a4f4eb4cad4519354f8a0a7c2dd6aa3959355ad161e48b13645adc5056e90a64ce2dca096b6196ee996c144b87b57919518a30af9fa6d6e0fac30fa812d65745a0ac9232a894d4744652e5f1194b8a55fd46662242bb19a6a42829c469a55374593547451e0b2117a8e85f3da6f194c85fa44991d6adacc9eabc2dd32a30c2598972dcb34dd164de7a8506f90890a653d2aaf4a8864b8474a42d32f8e94845f88b64cce6ead1a62bcd3248a3146995b8b7324d345a568293)))))
(br 155
(br 64
(k 8 5 13 0x8bbf44f8f62dca94d8a92b498bf45ac14c21f490b7490bf45b9744f992ad51d6c5053526546eb17e24341698e13f43e932544fd3da8eb604cd6d92a375a4c938c31d6f98c86ec5d279e8912d45ac8c5a927212425ac5c3e536464f945ccd3e3f4a0c85051c4325fa8926a7e9333a8a31fb35a89511d261698d324251aa53628c51b74f75b14a5a8996ebae3ea709e16d6e465215342d61256919485ba9f2962543ea1dd611930b74909f536bf9992112151bbc30dde7b05baa34d576621e64213352c6452c87169b24214aa7112485f29b0ae5d4f2a332bae3e3e45a8bf7cc845364e29b279fc267ab113d7c8a72d67226275afd0529b33272b58f81526d98afe2e11f1d63da9d4a2953e13ea5a689f2d55b0514d7593eb122e2af5d0a5aebae3e99afe32c5)
(br 50
(br 88
(k 7 5 11 0x1599695d4168228c9b325d71f13e5a89b5f92d5b93164c5c4067b2312e4857e12f190fa175464b9643742e9f5362832351c85de4c48cd352d54849dd6890833da5d7a2567316a9b11f8c8cb13baecc5216e865ccd7a2d527202ef9ec8d3e791d6a391f2ef330c351dd6623e50109f5a95d7cc867a1472a69b190677797e146ef43c84fa1531f0f248536bf0915384f6433b5a82da6ccb8ba7e5aa5)
(br 98
(k 7 5 9 0x829bc54a9c918572866aa31464b552bf1425f9c28288ca6482a2c8cc5df2b7146272bf4d88ba8d2228ca9119ae85f9bcdaf94186d0de9b20a2fa8cf60de28dd71f1431745a942d5460858b8993e63e9b1ad7e27a8b08b529126d212295169112d4c95b84a8e0a9f)
(br 83
(k 8 5 13 0x3f4950fd4ac04918fd0f6e18bcf46188b438549a5fa11669105a9be43cb0d4a254f90dec30dea91057c8fd1fb312f42ef3148666a93a8a917a6f20ac90975ea96a26b0da3f46d519eeb648450bf4242fda3a46790a0c64f24d5fa99116285f219c368fcf6a575c7c25aa55a89909e69a94da26a617e84dc04658d6614a84d9193f48ba9517331ba529f25644c8f35d9dc06421ec4b4f29b82845a849a8d37ca0a851c2b507cb4e46791215a92241499a44286c66d7c89093727384d33ca942b2798088922f59708a122edd4cbf67a9f)
(k 8 5 12 0x5aa1c64952fd18625d3e2d45b89f4c85d13cfd5ec85054d81332d61a1c5497ae916f053092d26a6e9fa991394ab25475b14228532648dd10e595412fa6546eb1524c8952948fa5c87618830c94a9068b5b854a0c5296d7e0994a89975c7c529173305ba649ab252a575190926422edf3b4f8fd30c3749e30c6e95cbea308b4253e266fd2e8a3bf52abd0955b9361b44a97546c944845a6c973242666f4d89b0859aafd32136bf6491f26d86a909aafd3226b1f46592a30fa0de25cd24b5f3334d93316b215f833c6586a50993c8f939890b75160c2294f31f1523a9099a9f321ad84ba645ead45656b199da7cd701))))
(br 88
(k 7 5 11 0x22edd28cb71521f4f23844d9273f13130af4969baa92deb612353b74b575c7c1f5361f497548eb08775aa490931484486133db3896c5df29b4aafc91a42384c53d8b525a6ea447c9e48b895247057c848ad56f5b4d8951194cb74b50939085249aa79e9e6569f)
(br 98
(k 6 5 7 0x464898284f612a17cadca992347df214ed33e9fa9904cad5465f8912624e451c26475b146273099ecae0a9f)
(k 8 5 13 0xbd2641429b5e89b246a34c8dd1baa31bd862656f5b142246a34cbac5f92a3c8792555226cfd0bd2fd362b49514274af45e97ef93089512e1d543214cda42ddf228532a3ad8a375a4c93865af432dd2f98c9273f67a2d44da542d4459d682bfc840f717212b787b26cf321ad9352aa34ca19a8b790dbe573d4f89f18634d6f2b89e4f89f4d85a9fa36984309574a97c5aaae9f3dd6c1435b909273c9217e856eb2dd1faa14cbae3ea705b93cada7da64b89b21c95136a3508eb52ca913e8fa8dba53ca30a331a844b94e51b0c498a151adc3ad4e29d3e29d6e851868b89f30d179e92196a55f249c5197e29f4d7ec645386f2fcf94dc5d921261754dd4c50bae3e1425d1ac4c849a85f35b4f826ea634c972b6b5b2c7c9f7ec846189730d6a3f54e22e27a9ac5e7f5b4fa557b01)))))
(br 143
(k 8 5 11 0x3255f1519a8c919351b9a8c555c23f546384a94fa0c3e952bf121544a8cc54ed30c534eba416a241429e0b519a8296a335909ec2f85f5a9056284d60aaeb249ead54e224c51d2829c482b74de14edd19ea313522632e90cf628bf0541a2c62844c85c2254aca9c628a553a0c44ab2486b66f829312322b67d9a9845e8ad82d445e9fa8915a20cafaeac59217aa9232c52428c899a093d48490993414584654b211c22966a6ba8a9da60c295121a0a327d03f41b157e9b)
(k 8 5 12 0x11d090a7dbb171de3be9628c98c5d922b2a7c7426c4d9528b41c85ba0a36ebbc358af658e92bd366f2963a477a8c4fa2efe2eb3ba7a0e33331ba3e63a22edd22ebf9091915e10982a4482a92b541c9c8293d1067b5ac868e4c44c69b17090d255f93ad457d3edd0ce2d42f536835785ac74398a52d63a834fc648c9194f9194180e67da0c84acc75194dafe66b11fa3acaaa73335f89914e2febaeb8282dcada7ebf395a899afe2e09f82a9c2fe631709ad74fd57d1c5791d16a9f5889aa3a835fcce32c507d5887b28d9282820d17431fa286892b438845d0d12bda0a0ab52fe4203ea8d4e0eb53c14de28c5e962112bd9087d5199507270af6587c9970545d1c4f94e1625a9cc2c5224fa0d9610e6f0c618cf215d468345cce32cf))))))
(br 117
(br 134
(br 143
(k 8 5 11 0x8b27c91b548126e9da72992832113e23a9d4095122e42a4d4ae9276545458b8a3088d466717549214b5664b48885f4c95d30ccc309115152154ced3eb12221128126e3a23a29b515398b399e9511513995ea291122251503332a35d4fc656225491af42c69aa574ad4449419088ea7e5ad44153338ea2c4586133a8c22dd23a44f517398ea9d4a4e42a62321272610e22247941a2c8ead49a93530a42242a5133afc4440a244854ae99ea9c15b119089fa6a8174d053ed313a2753e27c3eaa56218af927f1d48499a8e27c466caa99d8c52a5397ce45322c4465526784753252ce58b3b132f93c826aa94cbe66e4cd21058aa6429ccec4e52d4cbe52abf)
(br 103
(k 7 5 11 0x29f3725a9c88cd3e6ea7034a966e2969e26c4dabe822ae36cb5392de4654127cdd4e6f0a0a067212d4a9bc9ccdd1651c991328162837a9c5294d4cd03378cad42bf3f9b9330bf4dcfece3545aa24b14f4924b45acfc5fd956e2fcc54ec206824867ab7113814292d05bc450341266214c5a09a4b513f0907762858a5a9527d365aa645b84f9634f99c66bb23)
(br 98
(k 7 5 12 0x9bd2c57a6e24640985633308ea72a7a5853d7499cac8ece67ad313226453ac502b50b515fadcee721974b1417ccfc136a5102993f84da942653740a9c53df2b7379535e67b399593f91c144cc4c8a9185362ce9b999345168e1629b0fe23b6743aa667371220c67f282505f2790ef334c91952a0e46bf)
(k 8 5 12 0xfed316a242a91a67f52a6c5047c841be67a611f34f6991d5aa7c8ca3a23aa94c89bc754abf0e98b94b12374a6c8e9d23a55ea527d6a4ac186563a69e7f27da65e4f9283371e45b84fade5b230e65447b5794a57d3e295fa45c82cac91d3c95a469f5bad48e9f24ad4a27e9ed39ea9c8c94791932147266469b11129d525784e885525f244452d76a37f0f940a22296bb4f4fc6506544444c2af15d95a464aea22931199a7c0f5128492a12353902732153e4fc53a068eb715e106810874d85f41883a7d753f195a9090ff3b14990d1c544a990ccc53c13e6ba4ad56e14920d029b027a0cca2747313a6184945a7aa68e27caf9192da8c986ba9b2762327d21caececc20a54fc64988994a99622a999c8d7eb1))))
(br 106
(br 130
(k 7 5 9 0xfe2f53626ef321106598bd1cd37092329195ec509b2be564652b0835ec8e12287211f31923a4de332b26e8e87c95390cdd472745b3ca3a3a628a5a74449b6322544da25210cf9598b4727257537315f33d9193d059d1cfe0f6bd1268b6787b1f33d4fa845989f2ceaa2332b4844e91967a7af9269be4ea7)
(k 8 5 12 0x294919469d24e53cb496a664850621c81628a5a5e52d0e52d46834ec6447c27e3ea91ba4cc93a85320a143ccd52a7908a5a0452d3293b3c52a5e4dc4ad032f8b91790c7c5783fa1d4e0a790c9d160c36f050a9e43274f84fa0c13e835392b98a1c26ca7909ad53338cbf48f89513d4098a8e935162a923ab38fb9c9e84292b3d09b4acb63ec99889d16654854a7d3a13e7f17aa958b9c3b9522549f4e84dd1c4d9f562dd90c1c29721978a9067cbe6a9f14e275021029f438a920563179989faa45989d54c84548a912317419212a4a989530ac53e0a4a06de13f692c5064d5171753ccc90853851d9d3f3591b3dce2a44dc5c3f8a957ccd9309))
(br 78
(br 124
(br 139
(k 7 5 11 0x13eb12d6a312351cdc27cba27d624d08752e6629ca39ba945888723225b5ba2ac5064f52a464a95984de331f13f0ff378fa0d4627c399bc3292a12a7320e42519612167a7f53b9c5982a63f2126f1d0679b8a793cf57a07f51b156ea1)
(k 8 5 13 0x28c51b4c51a844fe6f2325a538a324c6f09528a7e4f6b13f698459fd4e12a5394453a5ad34fccc51eba2a66e09ba2e7f592fc5be7ea18e854a7cbf9a93528e97a2e5b1f0a328459d7cfea7858d0ca8a3b3b14a287217397f358f84cd4a28cbf4c9de462954f9783792141d0c96d3d4514697a2c49e42a7061358a72a448ebaa2c9c9798507334fc644dd9e4de8222e3a4063210a8cd048e8b790a9e5619f191379f9354f8b7a7820d03514758a25453ea2126a32decb3767a2c0deb31664d53e8380a645ba3a51d3d041b3e33812686f2649b9024dd16cf476d629e4f6566f27a9f52a9e4e20c9f8aecd6c30129e214fe4eca7cf53ea791c145081cd36cf25b339794117eb113e9bcce4709))
(br 139
(k 7 5 13 0x296106a33f84fb2c4fa6b1f54b9c4a8a958b753116ae90813745ea248fa64e60d45392b1f548a71022a2419b44f8fe8f8c281296a94391f51c7420d4614f5928d02a58cbf41194f53f33738b5152205ce5accd3239c4ddfa25ea116b6f4d953335e8a92044653e9eb9c464b739ad56309)
(br 132
(k 7 5 10 0x1fb375ea8415299282b15f88114399d04a19034773c1c2fd3e13ebf39e6a4fc854d8bd17e50dbdfa2c42cccae7285532f0b5998cf4144f8a973ac4a5cac5f88099f6f4f93333dcf3597c64829215881dceb3302de8b3f5fac5520a13ba6c959bca0881262734db3c5b8b77390125542285527f5e8990b27f26a29f3514f9a98553334053f23)
(br 130
(k 7 5 11 0x4044f82656f01b7a6e0b7b7c05673f01bd9f4174cac266564add227f5d08ea667ebd80c8c93a6a59c6449d3e10639c659e106b3137918b31067f28a3da7e4f014c8832f42866e4188517b2737b3e8206f4cd4c9aa7c4593ea513f230b748c0df2bbcc9d121072724e9f8cb3d4f21)
(k 8 5 12 0x133267410ca0a71468339b3e832101cf37a3d76420e62c499aec86b2117212cc90a9c2553ed317e2fd52a517a152bf978a34bc51b4c51a8a0d6a99dafd3e999a8592cc1650aa513e1ec2fc30a8e3e9f1532f1b8a59532152cd63217e9912f96c6449d3214e8b132539a69f99c84b7a7e1ce5a94e559393f16a8cc9ebab307134d1606f5a9ad1224e5134c58ad532bd12a2c5194c9374fc9bc7c4a96327ae848532d30a72fed23d4645ea8666a98ec04699314b6b217b31a0931958bf1ba2f5ce132bf5153f019a88fb4c69ba4acc044b60299132b523e17b1f74d063a2869f0e75e89f9ac7c73a4e2a4d313ebf8fa642a67e5f8d32f44f8d35e9bc5f9a6999789b39c93b4eca12797b4c54b9c225526ea6c4cafca98a9375164ca7e6b330bf998bd1966ea2ede13e6987373a042de4ebd448bd748b72fc5b9a6734cd064307)))))
(br 64
(br 155
(k 7 5 14 0x47c2c4c33306f27a459fd4508f9f552194fe8ea7b21539214753d51b9c8fb24a091f54839ccb43853a1e662d6a74bca2a8e3f19119518dd28d3d53c862efd12b9187ca3a7f232b55884e67b231ce17b51458b10f2a72b683216792313d91ce456836a967b2762c145e869985fa185ce07f73c5e7a0fe9b22f530f931a568b98429c0c2ad4db24fe2a57f3316e2fe433d5885ba67231ce568e742c859f09)
(br 162
(k 8 5 13 0x4ac136bd45873cad4ecf12b2d56204fc9d4f7ca9e7b2341c5f9ce9e92b678e717aa78b595ac429f354f94f9fcce47090e7848829cecf16a1267d73ac64e53c49e9227cbfa7ccc4f87d2d56253d4f3d91c440fa2d55acf9382fdcf350bf9aa7c20d62f999c6439c459fd0e3744d55f39b9d2a0fd73c44f99e82b66295c2484ad4dd03cab4b5888c9848ad13626c9f569ba5d8cccc93909649ba2dc64be6463e6973d58865cc42c6667ec658b17079739176e8dd0bd3cd6e8226ae70d35ed06622b3197e84fb4c54b9c2a6469089ebf4a98b9e4568b15f82b5468969d0469ad42b40e6e758d3cafa66838bc66231f)
(k 8 5 13 0xd302ed7e72e741457c241e5ba225cf1727a4648c8951e519afb7493b4ca786b13d2553e73af8954853d8bb9e2227cb539e133323a374649ba7f8b873c1c0feb76ec5e4216ec92d6122631710539e2327083d2dba424a77397f21a38af0f26489f739fc54857dce7f538b509a8492ae720ebf4f9cc8c83fc25924457e9b99ac45f822d4b5d8289dbe5338c89912f3f5314f516e78bb144ac529bd1624f2b538a4b9e122b453be45acbcfd15a7ecce32cf)))
(br 155
(br 50
(k 8 5 13 0xbd2a430932f91f254afc2a4f99a96aa324297890a5ea17c89cbe41b49a9f5335e94b2153921192b5cd41425d326baf951a2c4054a11f4bd3335242fd54853a1445921539535188fa8ed67d12f3192f45cb497d35f319272272bd28a1fe72f95388505bc9d4e18a52c9c990992964ea7ae9b6322fc5eac417ab13f9193e59ea717a146e7232a567a2c08953942cf5ed06430526a2f421542cf2c45e8a1678a358cbe4216253aa453af40f94d94e4fb38a995d1c5f858afe7f3391c24518a92c58a2c42a4bd3f8899eb9d4e2f4a9192a31471853229552c5152117215282654150c857aa77e8a9232c9106152e73ea8cb71622dca3a2a12c513252896c7c1ccdf6f1625287b28c7e7f73862c24ae8bd54a7b2116f2d50a9df317)
(br 94
(k 7 5 11 0x25e8f9424bc8fa2cde4fcff0125e8f882b74feb10de48d92cf08ba863e1fd62375964259e93050c845ad33058e8930894c9427f9189aa2442646c92659eb726647d420b750c85f25acb548c50be47ea671f8083f56a15f3fccdcf170b75a93573c8e122a6f907967a972111d9ecac3c93d95c8e0aa7)
(k 8 5 14 0xa71056795a33d6f21272848a319ea719f0510150a121e48ebf54e9913253a0a41612b19093511f4cbf62e951320fe993244cc7e3212f4ccd4459631f0755b8a75889311683296909bd331d808d313f91b248c88ca6d92b184aa480850c056e20d62264cf2a701142699ce2dcd31a6e7b8891c1517b5cf48f88339d9e8b14280a9a49e3aa9538a119f19067a2e3f4d0a7999332a48baec740dab7509394cc1509628a928ca714e4856ed314e4bd261756ea12429784cb3ece4bd171909345c7c28d6291c2420c3aa7aa116f475383f936c916e64aa563173e9331ac998a9285171f24e58a9e48d4f53c14738bf48d630914f174a884afc5fac45462e8c91967b255af9)))
(br 79
(k 8 5 12 0x2b64ac4434d2388888c7c7c891b9e121fae788a566639c73be43e60a851f253e0a16a5d3f4d3889e67aa708b828a7127192cea18ada8a6711938908e74ca33118f9192128ca7b8b16b4314e4ca0a10a83849d646cf1276991f6e84a97f3588919232990999387953c860a41482a552f7cc0490a3e1f31799884ab6864acad2675d8c92724e3e5271f31999c5ed63744ab9d261fc29e7a855b8952dc24f338b884b9e7a5d20abd17ead888ad2233d27f330a99982a6b31f2b3334f6224f60a7510ab705bd3d4e2334f99be646b1)
(k 8 5 14 0x1cea719e33d4e56c843c88fdbd4e1cea7678e733c73c7c8bad4809a6828d373a9d3245d9241d0910929dcf2114f2933393c5d629512a49d6e2324bd193eb4c8f91f80b741f5a6254a3bf428e027d73c4532147114bd92257471930104dccd213f8a78f9335fc44a7a2e47d2323f178892b8cd3448602dd58aa4808c520b014c81fdce97c04c519e955184dccc51a5e7d212c5549192144d97e95031a152626c91afd2a4d1230fe96c5c918e3094d90944526202a324dce4cc5193688c06324bc91a22955f9f56234ce70e78b90520ab737d7c4c8994a8953fd3c2560acf53be416b1125e8f927374feb113d8888b2432f48e0acf4d891c4456c146ec7c6eac5263e40ff3319e4ac8dcf0912791c442a74788a461fd3d95c154ebd)))))))
(br 105
(br 134
(br 143
(k 8 5 12 0xc09359fa7c4eadc5f96e282931d2b74589ad3c4295b412fd3e3a552e10a9254de4f6aa29c74a0aad14126a55262aa8b0a73ece512c9097cd6720c518a7b45cbe32a50a53c97e1745a8a54988b53b2425d1214ac99ea8cbf8889f16e2256a8115a4cd7aa6cbcbf8cbf45a89d952c370826e329f828bd28c9f0c33ea5c27d7a594a361aa44ad413e8a94fa9e222742768213729cfa8988ce47097aa95b84ed7a2a4ad88ccc5ea222542de724a9dd3fa09f470a22446ba17baace44dd5a97a0a2c45897568e14aa9d264f53b0f28327488ce44f49da564b27a9525e8b5389bcbc8cced3a97061cec7d0d6385068bb288b49aa54b21)
(k 8 5 15 0x4748ed7c8ea5a9f109212f9476de1fa84dbd3e109b7b0c7089340a7d132b13e295de10aa527c4fd3e5b2306d7c83790236935924c42d593097e8cb10e52dee5b2f10e2944854a5bc71225032baf94148c47553212124250a5be725be92215133d4f827e6b6723b4b13f23a78f93247ca42a5778cb4744089ea2eae4abe48eb0c7ea46e10a5952369f4761368121c6b7786121d163be46c9025be44bc849a215399e8f9464fd30a965e15554c745ac45cbc38a8cbaf91468e8f92066ac310237897cb66a3f47ea0497a2c45822e5f2d30a8c26cdea943822d2ee907aa329ea9499194748edac32e5f354fb848c8a91532390af43792f8c86f3a44bc644be329f7093917f97c666a116a92d63a48ca89074b4bdf2a54eccc4d65e4f50a27b2b7e9399691114621d0af9206662332b233110711a53e4bc4bd4f399acb54ac5))
(br 78
(br 144
(k 8 5 13 0x3b8296f952aa72f7d8cb049a964e2952e14afb37a2c52afd3f14a9f8a54fcbf1e86f26abf54d4e0f3309915b61d6451a5e2553630c96a96b7352aa554b55e8bd978e79a93f24e4c9275ecae83450a5264fa14a9b939330b74582794b554dd64458c32fc954dcd553538389912f4f94e25ea54d8a193d5395c649d8ee1873b14e990329ed335db0a5c4d94e5a8bd2de8216eb54484faba49a0ca74cc9e0b1f13e5b89392765a7d4e13e591456a0d24bc7d8614e9f2661bd2613e499a4eaa98e8778a722d3ee713f3f7c88309f26e97348e71437154c7c1cf358f9354e429a5d3e12e4aa7cdf3306f44ad44ec9f155accdc13f3554d4e3ec35e84fb2c77b9d3f2773717e9f8bf1273fad8a96584f45c1c44877147530ea7bad95916b5d26e8ccd429d2f059dc7c9f891c15de10628cb53db9d3f9d8ef14e9f65c9d3301)
(k 8 5 14 0x10154cd4f920229427f01aea65de3bcf9a2c144d5528089928254e6254c39d265b845d04eae94acac28f794c852b0e62ef82c7c54ca70b745a563e14a748dab093fa7aa452a62c58382fe96a916e9fa46f980c749a8a99264f8d651be5f7190a514f458372eccc528c54fa8df223e4be6a2571f8eaa42571d8faf417d4699be60e13ea311f4aaf4548955ec741463a09f368bd27e671d4a896a64ef13b8ca7d46f98089cbbc4dbe44fa571d14629c4593249a8df2464658f98ecf53ec50a74c86f5b9390f72377848a2c57ea65bad57a16a24ca78ea2c9a93253b2d3f010a55e8aea642d602bd052ad632ef9d85196ab71354f852cb6a73117a102a71ba53a2d3f1995c7e0b2705fa666a4d57a11da8cbc25e3eef12e99af632fd))
(br 64
(k 8 5 14 0x484909defd0977e9272fa30ceb2b6484fd3448519324da4650aad09f91d166a7cc2410af93f84dcf254c853f1104fa6df20279e6936f0ef9c89bcac4dc8ce61df454bc86221053990a9cbbc2253f3713e3bc8912f113e6572113526b554fc9e133d16e4989f13eef448e91d23a6a6898394d16a51d045196b5113b7789922656a706ea7e565049950e7e04756a7c994984fbbc4f8254e69f4ccad4f458284c9f439a4f791412c93b27a4f666599ba4c2f56a2b425eb6bda082725d9fd6d3b9b82f53628c9f2d4f7792a6a6891464d9335482fb0c26c975ed046185e8be7da0cfe8a2575522ca3ab74149c1c6e89e224a39619dc664e2f52e19cb50ce93a9ea7059089094e1214bccd135909fa989312eef518752769790c65fb1f23a445055393322222c8c8f3337ca9d4a2a5261225aa3f054f9412a32f14143bbdfac5)
(br 155
(k 8 5 13 0x1331864fc5e89b4fc8667110614f8f916e485531f27a2a6429f888909f27f1f23e52a2a6429f1214a842d5d2139df224f350da7ea43114fcf612a713d0a93e93d28f237ca66124f4fd13393a945a86d9e9fa9f88b1425d3e9387ebbc84836c264613ea31fabf09f25dfb2130e3f354c848e7a43a6c3eaa59214e12e52d46ef4c96e4b53d4fc9df249c919318fa54576760fe7b0d6a94b84d55244c7c5a9fd36153332135b1524c96b3b4fc857b0112b4f8f92829aa7e42484631094e656498fb61a7e220ad908225862dabd0f69fa0c86b7118f8a91de125529912b7e844656fd2229ec250e050c8df3095fa7d8a2a69f04c8a77cc767b6b14f4b109ad85abbc84853a4c9ed6e429f4dc8c8e890a64bdae8485324857ab504faf642c3adc7e0273)
(k 8 5 11 0x13eef2d693be5091371107ca6d3f90837a644da4c64ad43bc77d4c4abe592a72dc49911b5a7e4f0115242493c453e10997aa4849fa9f4cb144a88915a53c85865b853cd49a91924e572715a2d493ab633214f82fd52b712ec32867e854ab6429f8882a58622d27070a790c45c216e4bd53350b54a8752552d829fb2b13e14ee7053c15ce6d4a83aaa4fb214c85046ea66572718616dadc8683113f42dc9f9584fa2c999089f2b741889197ea4d7b1f)))))
(br 126
(br 147
(br 106
(br 140
(k 8 5 14 0x3f9deb306ba489f3ecb349899bec314499e6e6af102598404408815ea269232481aaccdde974d9311122259f4902cd13495e8818b8a4a95df9315e25cc953966750ef6784cefa53c9f49809e44cc4cc0453d1c49ace9214a97779ad172f1264bd4a5053a2744dc0413aa7958a112b4ba753747095a9d3b41aa850526b3169a38a7a0a844ae8e284a927c5ea6c4e9328b998a714e8b0a74eb3e8297b2c84282894f8a914959c051f64831692a6a6c4b98aa69f54a12e9f2969d8cfa0c85260ca3ed2ea70fe7799e89274535219dc7d02a3)
(k 7 5 11 0x4dcdd4321324556d22bb690934ca9f4973c7428dce484c9075205461494ab75c290cf54e628b307fb48b3a4a2c1753e39c4a9674b3d84a9bd36dd03fa8ee29a837cf536c980c5c16d28e832b998a31662ccf62ccaf27ca38ae996627545c04518facf7392b1162553e9d29296b3c59c052e26a80a8d9309))
(br 78
(k 7 5 11 0x37667350a14b4d24853225497285531d12a266660fb709333d90899049c843da8e3a116a99ab9cdd80c5c6785a9666b1335aa8d0228ccf19ea389ba2cb35aa2642045a8d9e819a857e4295aca67d044bd3773cd57b09073cce8e22c9b1166b1374724c4d926cf97824d462dc9f14e41a8d9f2101da6ce73f917978b751d9ebda08206ab17142283338ba8e3b19)
(br 64
(k 7 5 11 0x1192128e919476433747c97a42484a351ccb84b3ca48ef8ca220a0c26569508b4f84fb2ebf219b9191cf211ce951161f536a32324843ec26a7476791d1ba535df11119aac863e8911d8c941a391997b1429ab513e95a9a9aa9e133d)
(br 155
(k 8 5 12 0x11f23a88b3c5a94664880a6c67a5633e6aa34cbbc8c8c53bc4dc051f5189947c4266b0190aa41fd467083ac459e143411426796b8fc441ed425262216b498ec053295049d959e33d0947c4456a50c052a2575f26b1f11124d12b2b3c9a935a5c0642bd2024acfb5188ca9d1f2228f99f6526b019083156e28a6b099ea7c5354a2967a4cc5aa64b71099ac044c880a2c4ee22975a89b25c739368b52b3c80916404a92768b13b4b916cfb286f33c8ba0a9e424cccf2668907b4cc244c8998487b88c052a15588c7ccf1012662240612952d64445ae229ab3d3213311075a6c654aef0ef39c8fcd532465923249987f5bb9cc552aa5464cc80c244d6133d06590c286229a9cc4ee3ea9538a516b1167884cd603210dd9a862c654a18a3b18aa91529aa770188a8d3e65)
(k 5 5 7 0x2553d7089ab260317015d06a75e880b25471904ba6d4711)))))
(br 153
(br 75
(br 134
(k 8 5 12 0xaf121a39214f4658cb349867faf95f2b0996a8fb5e8991f6bd448205aafb04ed36816aa8c459ac4584492dde838ccbc8c81953b4fc445697e112bd4ad06422f424df62d51699116102fb5ea244087709f41bec5aa2d3220c9b14a8b2aad51026a8b54cd04c21f44d916c906732af42669227c53a2eaad544c665ecf13b9084593f37888979516acec4f97f118cc7c8c8a3d56424bc4fcb5c2424bf9a8e12424be32bd2425a94e5fa66829d)
(k 8 5 13 0x3bd471168cc7c4663f1122221c77a8e32811495487f33e8233c95132a92f63a3ed2b4f8266428ca9c4582ed057a8f8a716acf2a6226929a2a445997214ae229f3284d9531108b07fafcad4f410a5889118fa7c29a8ccad4f1d40cdc5e97e2249baf4ac9ba9f8f92d102cf50c29d43969d473c052b84819d064f89b4089f3c89935cbc538cf29d3620d3e5fca71362943a8bd269e506cf459598fc84548cf29e422f48114ea919f4b18552d068b14a0894094acfb3a6e5eef077a8d4f2b8cb544f9aa47477a43591321d48b5485fa64ba1376f448dd22d3f358f84188b44a6a9912b1f737a0aca9aaf45068695b56121376547c29caa936bd14ed52eb3c2057a7719633cd516facc7e767da7c0ef4190cac2df59908a52054b14e8b19e9b97bbe329d))
(br 84
(br 95
(k 5 5 7 0x9f1927304fa6e2e3981fd331186b1452c7da6d4a9d)
(br 81
(k 8 5 11 0x88a54c51c264d9c385113c9193ed06649d427cf25094d142c5888ad1d593370fa13f117d849a9d930d1926e845b9cdd448e1445351ba7d1ba891061e5927553a045092b4c512232fb2858a112225024199c95c7c07526c64dd40bbc7794b8b9fd4ed5077c65aa27c999a898b543766a23f314844ee9e486b3196aa9d0213141c650152897a566ec644666f01648c339c4654a648fc618869b54a7f0fb62a7e2265)
(k 8 5 13 0x30c21e233712a618c917a40a1b190954ebec19c9086b436333b4eb0e5e095c66ae9d1921e5429b8f9bc39d4a4dc3c90e39d022cb4b86a9d9229d0d1064d88753c65aaef1f61358fb7484bee42107193ec44897bec86c454e80c84f218a4e8a190b9d0e9f27611730a9d9245cdd3ed2a4349510973a02c30ef3ee5622e2ea7a589d21a35af453917c9b542553a4ac874f9115391165b9c26ca770853c5daadd1114f97a14f176aa844453e4753afb909fc3ee1a6a95d2a6e70ca53a6c484e186bee5e3847d8e780a650d0e73ab552aaf)))
(br 57
(br 79
(k 7 5 12 0x464232cf579e45094f41b9c7391126f179edac8c8d643e048b92a2d48128480c84539e480a550611145ad490a85179b97e9b14e1ab2d4a91f90813f2da04c551ad451b76be4854914709081315476b0d25258b1122244632dd11662a866e13788cf44de429373cac4e97a2df0909120612485337d868931aa274b7b570b2f8c92b8e8992d49ba7a792fc2bf0d90a541fe6ea70815a9495191986b1622fb)
(br 94
(k 7 5 11 0x1374ac0439c7dcbcbea70f24a8a75ab3c6788339c80c744d89d508a127440b3d4e35c665f811434e824e1afb53820c954eb0cde2d44bc7953c659f4b1ce26d6a29cd619426536b52852a7f1322664222c9924cf204d99e1a89067d0516e70ea089526430d67bed2aaf)
(br 74
(k 7 5 10 0x2bc95c247d90924347514cf889d43f94e5783c9baa7618224e77dc459e81049c5cf21ba73a4d12e10a5a8e4222cfb37449ab2a344853c5e9224c8b9f6a722e22ee753d0612d514619e95a2d5e0ef57c5c28e6f116e91d2134122c80b55424444dc0486b3d6a0eb21141afa8f2b11186b3df699)
(k 8 5 11 0xa326c4d88ca0c95ad5469d057d267a0fec95183f96aa32599635420d5e3fb24dd4da9c5f8e11f699325465791119ed52bc1e55e1069935546fb1862bc44c4532b50fe10717578b0cf49267b25030d051d2e126e9170cf51cdc3156b0d1bb354c89b132af09b8c84cc866a39cb7a5626eb31940a8daa14e8720286abd92ef083408af868ef21ab50fb86cbcd628557439170fb2d61a24c39d5ea78bcf48c857a0dce175f72f15e15aaf4989ba4cd55382054e4cad59f21ae8cf0871bcad90a74464c97799ea71854e99e17c4be42cf5399e968b))))
(br 48
(k 8 5 13 0x136ef45c8f888a056a7da54529176a8c909f7da94b5868a5029d05359589b8ba9d033d1f6bf1364dd3e8b8cb26eb53ed2a1930d12b88c7c498b528537179e87dc357f5d043586a7958a720c938bd2c739174369245c8bd048bcdcfbac897c5d1126e569372832f53c35921179ba9414afb86cbe32474cf1175299e22f591430921b194eb0c8b897b2414ac920e1ad58c9174663aa7a5a2c6488ba952a38445c4f8998bde60284cd53a1931709f8f92b22e2f3523e4062e84a55aa3544cc444bd4a15d410ca9f88bec28295a7e22b50ee889113283ec9d3ba647da4e82bf09f9fccf45b261a1bb193244661a192678f86ac35173fa9c283193261acf22e45d5970895d26221fc52676cf45c3ed1241a7c33e82ef8cdbc6791733c8b89899f418cbbcce26a8ecac5a88b34c5ccf3fd2d02a3)
(k 6 5 8 0x14ac30935e8871a4868838cb55dea726e3bdaa232d553b3c62a32648295df191197797f176a88cbbc77b3d0216b49464c93161aa3)))))
(br 165
(k 8 5 14 0x86a2eb710945c8bb55670125e8eb3c629651aa2948327853d0221c99b2b540fcd611683b2a95df19232c517e22cbf6a852bbc77a7427835993095994f295ded58ca3b019790d0b586a32c59585a932116e79a86aa2d924d45ae0484d35027f2429a96aef1aa294d58cb145f87b1fd4a1fd922d4c9514833984ccd44584cad461a84f62654f1d4e8b78fea507b32899508509fd7f350a71fd16c96ac062ea319e16590b542f66e146656a8a6cdc16faca256690b5633091aa7794928f3745a3a14ed51aa065aecdd16bd0195513ed766eef8cb3e5e13232495afc365697)
(br 159
(k 8 5 12 0x3846292b17e64c7e1a39ccf40c44254778d6990b5ac9f63e2762f0121a2de3e1de99192814d9f613e8eb165617e1030d315f72f0ad96c7c2d4fb62cad5e7323a22e45dab096287b22c0994aa8e6e4f5ab358088896abf21a1cd268093d1aabf98a64099374b545c066f5927a28c51b5602c98fd748487da8c9bafe2222d351474ec8439d3b2f809212fc4a93788873873a76a71790a2c45e42264c909b4c9ce022b6bf39c4c6d62858b3788a8e3ea915b5064235435419c9d4084ea652741adc351d9791d8086aafd3b1594753ab52766191d1162f51221c9ea2d336b9bc442fcb5cde22224c390c363e97)
(k 7 5 11 0x21a738c96a98a0e767b551d1515e98a26cc514f2b6ac649887d94739d4c51ce620440a252f21678bf0a98ca958b0d979114644be32810e1968bf648bf2aa14f2ba6cbe330d0f632490c654e09e7b0f24d9cd32d58f864b9c2fd46d54b42fc9eb26aa8c8790d596a555f0956aafce6284436428b54c7c2d91973ab617e9b09ea4dce8b39919284c54043263e45e028b54cbec6af)))))
(br 153
(br 78
(br 154
(k 7 5 10 0x1176aa8c45939518dc6188b2557aa115b55429d164fb56424341976786cfc80854c35969f91817a5d1432eb2e5e378ca5c45d861854614e3bc6551d2cd62a44ba9c4f87f53af5962a53d1aa3be7b1727a33ca327e9f272ce33ca999ecb97c6516e70be6a8a31521529f90d6cd635536bf)
(br 124
(k 7 5 10 0x51d052d2829e89527b2713f21458ad1324f53e6b1234fa54fe4d0a9908a91634732cfc90a464dc93dae7a0ba4fe2ec396a844f53e24c939ac48d3e2829f49becfe45c13efb9ec9d4653c147454f62eef077a8e7b2745b9c1372b14796d0cef9084ad042e87f4f94e97cf64e49c434b13ba6e4697)
(br 106
(k 6 5 9 0xaac849787f1469f2dc5c9f8a0cacdefb07da7c9fa4cfe16d464847f1472710ea945b9c29e5a49d9e4f82a537239f82c536bd2a496a544f8a738858b3d374195a5c5193e28c51a6e2ebf)
(br 94
(k 8 5 11 0x48e72b52467d8dc4fdace719e33e562a67e2869fd1c54a32939790d4fe469712652ce7a3931196750d2a1919fc28f395ae324fc98d1df649ca973a2c7389f8c8cf19f194d92b0ef2112f8c93f91a6cef4b895c8428656285362c5531713e8b9459fc8cff5913e29e5613efb0974fa4e4e21a48e7e971421029758b3c74895a5c359248b269bd36256970eaa1232464d649c93ad5164d1422c4a14bcfca592727e756592745b9cff41)
(k 8 5 11 0xa317e1cd471714628e3216a5f9fe2e81020d47274f84b927448ea9f0d68b3fc843f93e17e7f5189f22eca1ac91a7c51a2d8b0d0832fc972f83fa5d361fc3f9195fa6c1fcbf1d6ab17408938bf4da5c1d517739fd2a1fc958933fc6410283aa9968b8b525e57274f838a469f1363ecbf25cbe48c8c9265f4fc3427d6a1d4938c33ab9cfe49c93a434721b234ba541c4653f97e12e9f1fe460654fc8ceaa9b28b792b4ba7c4852e9524625d4313d8bba6821cc975a8739fc77a5e32812463a87725f19243234baa6b2b1)))))
(br 106
(br 69
(k 7 5 11 0x1f6891358c9ac4f90ea910a4192d4665e6292aaf21a9c9520cb2f7d94d106cf73992a3146035af68e33d024da589f5542f49f97a0df628f1925e96abc2f63221642cf4b8ac98c51abd922f42fbec8cc8440c5dcea7)
(k 8 5 14 0x12afb3244f87ca54de14e58cbd929b13e15317a58435629f02fc3562937d91713f58e052717a12d9fac4caa917a49192f94d9fc2462e9587312449c98aa562c92d2bf4dabc153197d8fb33c12323a4a82b116229cb18ca253612f53bec33c282cf14f2f26ac502515129b5e8cf25ab10a2af49bd7d632317a54bee7e26a611625f84ca1b1941bed3e2bc96854cb4ea24e5798d2aa715e2044657acf4d92729c40886a059e9ba0ac6569715226e2e3ecc9938f91631712b4b12a4653e970831fcca3ec49a7c7f3a86b0ea7f2b2c536aa65a06397a048ba0c4095e204fe10e194fea930b241947d97e5e9713613e9744b3c4f88113e4b67e27ecea932ac427cfb4197ec58684dc5c9c92e2fe6a1628317e41984978cc34faa3))
(br 134
(br 88
(k 8 5 13 0x3eca6d2c232fb5fa4c4093e32426d031930849a050a3149696b23c0a963140ef23232614d9f5537d2924b4ca2546152c26cfaa960592f91020e6815a9925544a93ecb0ba1f2a940bed060953f8573ed1c8ba32810c9988bf325022f4c918b2b8bf31d1ede730817d8aad1d4d5f8a2d954d64aa5360be2067efb0fa5352abf32526af25a3e96a628fb32477a0696194205f67d54a8c19d7a3242bcbfa0d9d2a17eadc8c4b68f2baf87c9944adf29554838ab42fd36958bd4085f8e3410ed9c3fa5e26f2b3ee825f8c919325de97)
(k 8 5 13 0x9712ef90fa2149f0c69510b19152f97d8779527d4ba6451d163792309b379f437a256a5044da328b3bd2e4644647da04d77d0838b93f2311674874a052e37c081129b91a5c8ca5612e9b91ad44f9194bbecc6bd1961f439a05364b8ef1fcd60633ecf50e09b40ab54622f3d06f3bd2e3f9352a4bc2bd4643d54518ef9e98d16c915a7497e2fc28c9356b2474af45f897b2474af5372317a324cb22c3265e5fbee336f398bd1165ecd428d925acae7217e9aa64f9429353bc26ce95e8bf3e50a17e38b255a611de3a5025a84ac6645c64ef3e8f94293421c45cd5322332f0818cba57a894bb3c29cbe0de6b4596b4e5461464fa9e6b06551afe6a28c51c8df2c5))
(br 64
(br 88
(k 8 5 11 0x28c5eb2c3fbec659217da328329a32c9b9e8b6cac136efa6cc64e146ad8cb2442848af63215ebd0af65d364eb507ca6d9e2d53e137171df270954296b3d05f26cc2464bf126c942ab45496abd3f927035b9dde7d07d93ad5463bc26e4226e4f3d25633df6505194daf52f370c94da3217e64ab4bd3f851bbc48dce7fa59170bd8bc643f8bd8cd2ce61f2951cf4b17e3aab465abd0a32473af55248d3d13f9192b8caf52f45)
(k 8 5 12 0x2d4ad1ce106e75e95a5ad4c6496a3ecb590826d7b591cf358c84daf68b2f0e708b4195b195eba4225de2248556a1cbf119778bf3255a22c93cf56aa309b22d7a17a65c64465171773830e56ad2f42bd46a681cd36ef9ec5c9c9462624d4ac9d9217a895a854c84908269cd7a2b4bd35c65f632477a56bd2d43bd929185a9fca5a8e2f550f929f35918fb8c87784fa1cafb3a2e2ee7a2851d04a095374af42d6a67c89b8bd344ae4f3d2423ecc9097908cf51a6ebe3264f55146486da0febd8cb9e6ea7))
(br 155
(br 50
(k 7 5 11 0x14e4acf433c9f9092a53553111de534a74a83ea9d52c914d93842cf5275392705551a858af90fa4b53e214a6c9c970286977da0d0a9f7c8a1be45b52e45dde4acc993cf426e2e3e50a48d2e19e4f4d4a824e9b28e9a7d54ac46794e3ed3e32c1d5969f09f192614d8b154cfcfe2c42a5632b143888cb1636d91cfd2e5348ca9c3a92774b3d16bd)
(k 8 5 11 0x50a54c512a7d13e5aa2e7389b22d9e0a195a7d8b1109b33dde1d5170a78bc052a22e7f117a6c0552c922e22ebf4d89ecae4e0be444954bcac88a5a3ec88cacbf56c853e2fc8899251cea5f9f552b112756896a9a750859ea6d2753850a4f3d628a68c9a191749dce7f25a26d92a924e4d83ecfec9a998c1c4954b8851f64dda44ddad069f58be477845a8523a684dcf4e96792711251cc76d2a62a727a6ba42574193cf48cb9d4e2a495c641069b67849bec41a6d3f2709b4652e32dce5a9fd62bd))
(k 7 5 12 0x73c5c4aa5e80a7a4d4da1cf2d12ea93ea6407d3a9962e6780b573a2dde6d11630c633a8faa92de4d4ef73a554ec918a12ac9192970a391d5445d967db9d4ef92560ff17117b3a6d2a1864bd0cc57c82bc967512ef9256324ea14f237c87cd3d43a69f552b113648dd24647cc8c918958bb9d4e2971739c4c4ca2d5314dc8c26d6a45ed673c6562bd))))))
(br 147
(br 106
(k 7 5 10 0x2562257aa717a3eb9c4f9210c6a75e89d45a5c3e92b06b5e84ec851697538a913b05628548fe9b166e72564bd362a55e1367d3fb247d9662f498a467e1eccf13f5ea46562634b27f2b12a9d90a5d6347146598a32ccf62cc4aabca3131978952ce8e75458b30895e89d90c64275160fe9d5989f8b335922550ea7f5ed2d2e26ab31660ff354aa8c599f59301)
(br 78
(br 158
(k 8 5 13 0x256a7037af56a14ebd7da6c508de930a71f2c57da7c12b415aa0a264bd2829f4189f1f2c57d84fbbdce8b012a6f95d056a09537cac41cfe0a16295163217d865d0c7d9973f738a127efb116e77c9fc4d5967785ea6d16504fb9089fa6cef27f7f12ba3c847393e1de5d58a5451d2a77a056a254bd1961975f95c144f89527e57412573527e7d95f4dbe4fe971ce3ec97b9d415e8bd25450d0239d4ba3bbe0a20cfb106a312e28d0624df73f0fa41b9df3612d64892b5ad46aa8f9b082aa7c32d3ee7051a7c2854767b5be4aa85196a9f33ed72ba08f9244a303ea8d9ee7095adc4ad6e22d9e5d7c89b2d72b1368b5ea866b37)
(k 7 5 11 0x39c4d89b37a6aef0f625d969f093658a0c65364ac95ad52e4652b32c65c14b13faf49a92f4d42f56a7393e4226a833e5463e4a795395d7424d96bd82a2c1fc8b5b877a567b20a25df224d7a9b12e4653612b7ca9c52d4eef8292b24e428b678485f29b16ab71f62d4834d8e705d4da0ea67f0834d83fa56569758d1c73a624847393f4bc9550af66b01))
(k 8 5 15 0x39d7a8b1929b1499a8e7749f45a8464fa9b418b52b4fe1069b0489f5067b57ac412a51a8453946c919228642bd14b5e86497b714a946659a819ea3b5be4aacac909f2325f6484c965845b3c67d9ed63e4b70a12c4c549a7cef058a4d3e7cd7e57411620facf7c9de2d412b695aac4428fa58be6d74d0c9284678cf7ca6d6e3141f59eef2554619e8b52cc49f32b538315436b095508a162cad3f350f91f29f628bfcfc27e57415881f56a7cd359e29cf92f412ecf5edacde33c1fd2ab129c7ca8d921361cc80a2d3ecf2021f59ea312b4fa9e6a650c95b94612e28cfb412974d5a89f2ba9acac4ad3f555384ac41a7f27410a3c0a974d58a067b37)))
(br 159
(br 98
(k 6 5 10 0xa3c8c5f92307b48afc4fad5630d0f95fb545a8604e73d8889ad6c498f74b0654caa454a84b58b854c0646a316a264b58b895cde228b)
(br 128
(k 6 5 10 0x96a6c9d2f4d50bf116bd4e8bd6acd4968a92fcb126abd4e9ab2f1ce1f5922fcc96a8a909f9b9ab355184faf42967f09f3faf66ae728eb5135739359b87f6ab2517172429b87f0fe7b26dab23)
(k 8 5 14 0x4bc5ac8445c8b984b645c409d464917aea6c5aa56b739d14958c92575d398a6ad56e77c343ec7dae94b16b1704fa047f5acad6e4addea312ba2911137afc85360a388cadde970979070d4ae464852303b9c61b2baf85261aa2c8c52e429184ac36575f5484a91749c3464cac7b05d2f4959f4b6a987caa44ba2f5b16a38cae1a25c64aa5aa1f2bf123309355317f0d20abd0eed50ae48ebe20c711527f649f44850db392f21b2b48d7ab539a6d5f47153908bf0fb57a14ad8415035bafa5ca5cd4a594652c86d6d2eef97858b24d517a40888af4819ba5c3249ba5df2a320a274814b8af08157a5cc986db4264a35a93a1f4a0ad61ab713251842a754225e9d0b54ea052e2b33d1461f52e8188bbe564d49a89b3545ba9e8339af439828af52e13a97b6a6a5756f0d039ac69220d2b2bcb786d1e46cf)))
(br 87
(br 165
(k 7 5 10 0x48c4b563171de326a61327d5883e87d54ac4c57cd5424cb1202a997a46147351df3d8bb9c22e932d8f61227ba98918f99592b2567ba9d1d9e16e5acac3249ab9dde3e45acad63179ea0464a6a9592b0b6153230fa3dcaeab4758848952b162c3420cb64ac9924e3259425e959357b196789ac5c0f6b3918bd22e2e7f051c5e9a2c57b198090d4147cafd8ad5)
(k 8 5 12 0x1aa26d632113526b0d17a62867a2d3747a989b4047daba4d6b6cf90cbcad858a6c9f6787cd6c27df2c50b5a6d7acf39854d6c4f8bd31a425189732c28e81302733ea6d62cf152c58689f15233c12e7d9ac046618d6b25ca397a3f9cc929b6ac8c7c85b8bd3dd1d622c58a16e1f4f69eac45b89f918b18cb3c5886f82858c145389afb9ed4d024d40f67d408610e94da5d7a25df20653ea6ca364b3cc50c925c91d3d9e1932f9e92d16ab71f22d4fa7ba3ac61a16c731ecc51224d8459c4429629b4bb3dab2b))
(k 8 5 12 0x12321a959fc95c8459c9a2fd2f9089955657191353be433d0d516250d3a6a8d52869d3bb9e5e1ab213be3217a1fd66d591c04918b526e1aa125332b1216acbc95cdc9abd8c8275cf2109a556432b77b3c4867a1069b0996a89d4dc04275364d497ad8a980c865e0995fbe40f6f95fa7c1f49d7cce44c8995f942a926a1023acd53ecf0324daa927e6a4d53a25f194843d89d07b4ea7efb356ac064609f9cad464905324a19c83553f350fa40bbd2e324919ab391aa97b2b3c4482c56aef27c3e52ecf9b89bc464218b2f4d61b3d958b516ab122e5fb542d62f810b51aabf8bd54555de12f90a2c276425552195bbecacf1414365626a39c73a06be7f1025abbc5a8b577ac44d4f9aab162f3d0b11aa2a53573c865e12f59b56462c43fb24588ef3d9cc5f9629d18a2fc459fe6ad58bc0696a3)))))))))))
(br 145
(br 106
(br 117
(br 83
(br 84
(k 8 5 14 0x379cc9fa4cb727e88a968e9ba738dd06513efb8691788ced1e222e70e6b7a39091cf118fac439d62444dd1bab15b8993743761286a72286228f99c8441841abc6f23d260650cb4d47a7c43d1e6f8484fd0650c740e69350af622f70b139c58a4c889ef6b2985d9bc930de4edf70d13e0ca9f9dc444f92a27d0f1cd6317478951ba6b0d643cea930a188a1a735bcf41cd4214f88a1f3b16e39cfb40c5c3290f509d67a08384a233f223170a195a4e3ea3)
(br 79
(k 8 5 12 0x16d2727a379624747ba24589ee99309fc8fa7a7b8739945bc749e9de61ae91120b3d1def79c8dd20af70a17ccf64e431224345ba45f64f42467325122336ea6c508509ec479bc8616e611ba2dc828eadd9f9357ba14b6931099a8ef308ef4647519e9e8ef88c84778f99ec1490a2284bdd0a48484bdc77a33059ca0c4fd277d9112c63e4c432cfcaba7e4853fafa6b097b8a14167a4cc48666194a14cc9c4252a589ee7113d7c99eef478e710550cf56e73)
(br 94
(k 8 5 11 0x13d3e47ba7a4f5f26f099d54de19d76fb07a49839924dedd12b3797633c9e225116e892c249ebe60b6d21a2249c9767f87cd43e53645d7667926112bb33c931f9394440feb18bd1c87949136f98ba7f3d3dc9c4d887a6450be450ce50649c82a0c11305339cc8784582ce49a27244c159e4f50d23f0f24e39c4449e7af912a4f439a2622256992253d82ce4f6ef0d212639c15123ec931cc414e6bba392124e5745da562289037c9d2a24d2750be4a4ce67ab7)
(br 74
(k 7 5 11 0x84b9c8f9c49e8fb1f33d8b88b9ecde3ec99be4e32707327a67268f933c1cdf2679bdf64fc84a0b210f7176ea6c379171767f1272ee2e49d3c1ecff3f0d6cfa383786f8b9454fe229ca24889115092706728e4ea18b9610de572c224e724182be67ab70664788f2087f4d826a3ce647c23e751ee56a3132735093f21e4788f37a644f60a47c448df054cce5baef)
(k 8 5 15 0x7b24ca316e1bd3662c144e891224f7229113dc44a6682b3c7b419051390a39ca642bb394cc15ee7b2ddbaef0fe24e62917219fcf64e53f3dd4643439a2eb13dcab8f9938899cb020aa853f95e478908af1e935361f24f62e3e7024d39c14de26a73232a373862d74e7112a490f8494b8c862ce44f60a937ccfc28d36416324d44849ec5ae84ea649ac2427ea38fc66971714582899484a2a430526682c669652672ef4193d4141333993393c46924ce32b1132908994647bc860a4fd2727b2188bbdba81)))))
(br 79
(br 123
(k 7 5 11 0x2f477cad21272fb03faf4a185e9e68eef9cc9450d3d7da4a41642495de2662a64aa11120fc8954bed7b11041b74ea112dd5e8121aec153ab1388dd2c492826832c952a737d8914944d225babd4d8959a95508f28a7492af4c91024e9432244c50244df4664fc1fcca0fe47a64db652743893b4392b755309)
(br 143
(k 7 5 9 0x4944dbe45764b1109b5ec244e64a7ca8650cef28635aa4c33d266112bd378f984cbc45e221cc5e8a9aea061531984a0ceab113a0eab11038ca74c2434b10dd84941819d44661281a753221b353bd2a2a4dd11981879549d512a3)
(br 103
(k 7 5 11 0x7351c97a8a9c89c85ecfe232faf9392725157b11a1939163338cbec4c53544927107458c8bd9c8acd14891f739a38272794a9cc8c88ca3eb24465e83999848c883142ef818a3162fb86a641cd254d9390e292cd5ce2c428e068684ec966a61081a75338c8b14da650709)
(k 8 5 13 0x11997a0c4864eab83755309979acb4a5449d117d91145d924fd430feef4c8e70e67127e49ade12374bd12798a1305286213114291193e2c9397a97a4d1242484a6493a4284c143d92f5488bb244be7e96bece76710540a061ec6f4888bb24e6b74d90921a276129924284c142bcec444719092140dde44497bed5275418bd2dc819d4222dd5b89519227f1154a0cc317032543aea6c3a95f2f692a99fa5a1922a5bb3193bee7a126374e62a43ca649a86540e32778ef4651120984869278c8c624f1944493d04c2939d8ef0596e8fb319118c9ccea8f0bd888c9848951de48632833acbe66b1))))
(br 81
(br 143
(k 7 5 13 0x1090778ca642bb3b9fb3d070d0c53e84a9fcc53a84e89d3ba0ca14c8c9232a149be462884b14ea20c58a6cc54c8a1374c54983a9b4c567c0c14d09206993b8999583ac253573aa418af9434f63e47ccecda5349b4086d548a6c65451f32d0c53dd8efe3e440d0254dd66e4d64a26c84aa52b1718a1f28c9f4ea25aa5a862e26e372968ba0c449baa123231672794c84ca859eef)
(k 8 5 13 0x4944ca541fc9b40890a6490c5d2a790fa3a87d2649b4a88b85069f7513321819549b40925139929213ac65de83222908792652aa110620d037d94913a7f8b8790c71777911088994ff175488315227424e7f0d7cbeca489b9de41be4a9534ff176284a8dd54c748311e1ed07171173f911a7854c44f99fbec928794a9f576444a4a0420d032529243e727d67cf433d3609b5dc264249492c4411dbb090dd84cad52534a68616ea644842555d6ece53305044a84fb1113982b3ddef7))
(br 91
(k 8 5 15 0x9d13a9c96495c241cd3a28aa5c5d368913a12a6d4d8cafb13a2257a4149549a84275ba24a9121440cde4ea260a26c03a96d263bc25176eabc8b8d6499fd2a11750c841c444a6c1fe6e77a74de3bd43056289d0818491744a6c45d364e52a26ccafb13982a422429d5e89caf49549a859e24464a6c678cf3e9037d94d436121f4891cc6e8cf378c939a6e2e81096c35117d844a6c6e8dd449ee2e0f63fb2482826c15366f84a548b92624d12a958d1c3bd3a22e9d3bcee22eaf162a507c9acee9d4788133d251762449d928816e9bc40893a04de2f65e5153967bed363e481ce4e709b77b24fa1cc889377d8ef648fb223176ea6c9d448415255eb3d4208f7d9ac81849df6bb8b832c4512b1548c921a88bec6e842c45121946e9bd371713a515397d926cf24a889ba0ea6522e7f0f9328653fd3ccf7daed2b3d)
(br 77
(br 103
(k 6 5 9 0x14b2430d162ef11144a3228eb6906bd8491912a4253940abe4b0528a13320ebab186886ac420e7e1e54b114e52a1578489bc2492b15ebec24e90a730507f44c457aa1)
(br 55
(k 8 5 15 0x7b29418c26a6562950e618e4e0fd76bd1574f6a655e565ae2ea90c53b884d1c548bd5db76a620ac58babc4dd7a18a3edef09445532f11141562485117bbbc57905588ee13384ac499a12dd1439085da8b09a3a7b055e8dd1119e9eefb5482f563092668fd5e0647c90bdc86ccdde132a91ba1024d84af484b14a1aec57962445032066b54888ac458a22fb5e89d77cccaf9ba1332182a2254921445def722e869175485e953458891190cf6fa49082af4a50abcadf688aa5ee4148f9ad7645d054ec94206a52e8628a55dcf44258b2f7d849d3aa3aee0af92061df11448448ef95a42bd08977c45ee073419758a1032e9051baf53aa1)
(k 8 5 12 0x58a3c57aec23d8a222af23d63330fa49d3f7d82652b3f0dd4cbbc648ef0fb3da593d81abe8e0fefb1063fc5c3f9092855f47628b1162c92863e132af1df314841f5de112a15ec447d8dd5ec25ee7b10364864abc92508a51baa908123f2581a1a7913d1628f818fb868b13de1263a683fa0c7c9412321ae8eaf0ef1f81877162fb869e481a85322124aac436a5e7b895928b13dd32af828588fb9ec143f8992230957b744463e3fa857a93)))
(br 87
(k 8 5 13 0x1f52b3da198c33d2a7723c589ee3dc9e8779d5ee192ef589f4849cec54881b672dd06136c140eaef7b9627d4c89943c264ea7d0ef8bb15427b1431f33d4889a90931b9d2a2ec7d1cf331393783b924f61f502912063e62e47cf6a16285dc5d3317a0faef3d840c24de44440e9264cf4c6910fe1bd17548a926a6384a55621093baa4888794e64aef7b887a12bd18b030fe629f4a127224b433fa559e830812d881b249c86181b74fa2c458c0c2c52f19f4f999ee324f99e98d0639c8fcb42661edd4a8979f42c60619e81a0ccc4ca5e20d031f8c848a0a832667920af92058a2126309947a549fa061072f84b74b584c9e51e444990f764887cfdbb091cdb48790f6e98a1e53d47cac8f92143d096eaf55293)
(k 8 5 11 0x1329533dcc107212429a91f1ae32778193949d2aa5143286833f9271fc18cde4199d2619e67109479c484899b087b45e4e44482c2426509a3c86867f4a88cb743e85d3b9bc369f21b4956ea3c2f6667b8f9a186f22e43e0a77629051de32834e87d1f61c4f2770fb3ca5424df21eca1d1d2a7f0929bcee2867f4a8950c699117466426f7ca0d4a0fcab85e9de866f24c2546ec268e7f24a7b881c856240c92a22f713b6e88524a732764c954f36d0fb3dcf32b49a3d52bb)))))))
(br 129
(br 81
(br 103
(k 8 5 12 0x1010fb190fac509a99eb6464eabb0993a891023c64fa9936863409ac3a912099359d41326b3aa253e1f4135135b2321d5c33b11247e322249c9f5df2b40870986894aa5c1f5c26283183e98ecb19122c5a484cc9c4c88ea664e1f58a6d8088c9d43e84d35a5dde126bb242102264ea4d35bbc8ea564167a4e41667a6bb0b852a790ea23c3e98e560fa266432b4aa843485bc25021d4276328130881070cf44acb49a990e14a8ef385027d07d368811f5c35b35899272611174f9b440adca08892552ee1061ab94a2743c8d6992a8a0a434f2dc5289d0ea7d1343e96cab334086110230d5cdb199d861075309b57683)
(br 143
(k 8 5 14 0x62ccc4dd6e1e49977c943ea2e3243da85322ec9949cd4265060da652866a274bb1764ea6e4a20ac304ea6e0b2596be44c861a651721b33aa861adca117737a6c643a90155e7e0ea552026d17737a693f13ac309f6eaa482a6eb7928891124e9ec4b92b4992b4faa420ceac51364197e2c4bf089aaa0e96b796c2461824e965dc256e49492d64495ba185427718a9706eaf12577a321ba9d314ee3152e3f14262a3257152142f7224eec306d4ad522027762a4c3d8c57ca7d3339186928bb2eb6d5b85ba263216e89778a130c7c89f9b9bb191ee4fbbd321924de12b74662e1094a837426bab73bceb41)
(br 128
(k 8 5 13 0x112315224f9ac508a11424bd3cfa3144bcfe127b14a4646d84877a6c5b9de950f6374ca36a258614a7b1ba932dc35912693e88c8db091de26add1f96e7d318c352c5bd745bc24eb4d1921b5398c8951d4566329f16e27633253089721e7b2dcfa27c87adc9b61cec478b14d9864f88309d8c8419858a5b09d509067b0a661a6cae3148796e832fd77171266e844b2487b74da0ca773746ed741d57e17f618e87d6e9b45d8572452625c8eb24f6559384baec3dabc49afe3213549d0f359dd8a2ecbf03c9acf6af4d8790c532a0c4483f3e64e1958a1dc4bc9c32b1490c66766b064d6c90cee9e25c35c9cc57b9ed3e1b48325cf7142c30973da7dde99)
(br 123
(k 7 5 10 0xfba4c9c6e95ee115e284509ee7a04ca0d3ea907baf87b4ea6e4b3904da0cdd1ba4ccac6e8c37787b13aef4aa845795977c9673050e1a08ef3d87950450abc26f355fa4c5f84d9e84a9531d0ea8e9b4f29f4c84ea849f61c841366489b419ed5e2929d4d57e37462a74106dd54c944b98a549d53f09)
(k 8 5 14 0xef564f90f227c3cbbc5dd742753f574c8bf176838bc840da914995e0eb2d22f354dd3f090915f9de3e53e26e9f7d85f9f49695f6784ce40f293478dd20d5e20a6b779179089fa5c1ddf68bafc27c4fbee7223ca91dcdc3ed3e8789c9329f35a0c0494b93e9935bbd8a4e4f92ea4186eb0e42152c39cc3c384a97d8e161a3c0f29b4a8fb26b4149afd773d09b648af23d8a0fabf5d8a11acaf1f2276322773913a9b9bb19309197da3c18487c96720d67d9b632464c9102bf84db41ba7d408af18abf36a441f41ad7e9d409353852b414984aa3c7791e255429d618891ba619d461d343a8ef4e8f962a643288f408b33c8909949d0dac5418f90dd18eeb19193172d826a5c2650692c652735cec4264e4963237420d33194e84d2720a51f9acca8362bed3f33)))))
(br 93
(br 91
(k 7 5 9 0x2a5622c52a8f119ab957549360bd448bd4951e9d12206d31cdd129b829bc4894a4352119f5d047bec465f665a3aa562075588919e99efb4a84282ec2522af15e4f4b10da8937a6c9c9397d91f84a560a83)
(br 55
(k 8 5 15 0x8959844af43e9c2b34b8a5125093195fccc4d57a4d5f29cc8506670774b84cc14da1dc70a4e9e836bdd3a38562dd059225c20da8362c15221ba29f3d808e3273861e3e425d622f53a7109d7cb1462a82283277ca1f39909ec2257a2429d1ecee464434629b522a514a3d9050cf5fa0b191ee4ce42e1368e11557a9d41827497708ed6757090c64e249880c243ca663ac64909c490a1e4bb857a3e43a9f29117e164eb211630f091464d613483709193dd2138af42ae4da38e17b8c55f9b53a8f12147cbf0835fa3e67ab89923e8317e8f7c852bdc598a5264dabf11e599095eac4479ae4a9b0f7049155633310a2f5072133858a6c495ee90a0eae1358cccc6ec8499a433d2421552158dfc48506f91324f54f35c94494f91bb219ec3d1ea9)
(br 61
(k 7 5 9 0x11911f4cacc8ba4aaf16623d3270c3c908af9e92138877708af0b34cb860a23c8493a4cc144e9395789d808ef218ca0c11291185622546d083a99dc9c8e13ec3c4a86936a3d3a38490ac44e42ac9cfa9157b742429d122af1f493a566e2743ea120e309589a480a3270af44ea551e97)
(k 8 5 11 0x91152488a91f532384c552a0c1b44f2be0e9b12a4644d4c6950ee9d07d1d831a257a1f444cd52a674b84d0e2bd2549097a4a8309c57e9d4787d2942555e4e5093e98c274c213aa536b841d5621d53a485322426d52c6506cf077aba3e2544a9570ef1f4da952e4849525d1ec305e87131a5c548ea679dc3e87ccec9683e8a66a62a657e5783825eb2375419eccc9092e136993c921414256be6141abc4a90512b411058caf506cf3387d95c265526d1862f5bb210e158a570f09d1f76d368b13bafc1c2a930a821c30533a0c4a895308484f21e68ebd58909109589548484abe5f7475496d1e93))))
(br 77
(br 123
(k 8 5 13 0x47bec36aa4af12e8f95f41414478bd27aa137850c744f54227b071429ad5c92474db5d4c827e7aa1618a11428f0b1319e436942991422857a126950de6d3cda64b010dd9998a829059d8dd12247abc4792e3746e374daa915f2d8bf36a942be0a294b6374bd998af48a4c54a764a49462a7b1f27a25063628ef274afcf57a5b1335ea4543392ae1e6822f541508af2f4528bd509bc2c883a4cf3413e8bd28226757163418e9072446f3e880d74dabf08326f0149a853225cada8450bbc50a7d872112e3755e618535068f9ec5fa6a2f4c66f06d3d8134dd5e9be0eaf2483d9b4952442452e5b4479b49aaf0816e8dd36aa448882da55e06bb29b5529305b3285f954fab115225d7a82a764b09)
(br 88
(k 8 5 13 0x13f1094f9099ba4c4f8de0bdbfa2f3b478c95bd1c27c6f8b88e9e53d7d95f1478ccfcfb6107d254bd80c942663e47cfb5b839d1c80afc4960284877a0c7cde23c5ba7c5b8d66f07d1dd6f1f2dd5c4b63e1ba4ecb496d25c21ba2dd699ec5cb4c96025250147c8fd5c49a3f2528e8f06f8098e129115e1033b4785e85ec94ce3849299d4783abc8c97e264f28f4988cbec64a322f613254f8dd2f4c999c48a3f571ba2057e8fc1c254bdb4832a3c4ecb6121f6332537ccc4b851cf24ccce990534f84fd1c2934727a051f179d9195b8dd24c499175f897212374f2af11740afcde4922eb7838bf15b4de13010e65b8b7479054ed3f4717e4fcceaf21)
(br 98
(k 7 5 10 0x4ce1a2445495e4cdf26f4b84ec5c27af98b97543210814e8e611f472786d0918f88f4f66f1757c1425e3e55c9709799c7cde23c509bd5220e6f20e47cf717579e420cfa24450922734f89122f2110757ccd0247c8fa944890740abcdabf)
(k 8 5 12 0x56c61bbc30c4b9bd1e1bc97779ac4b4ef37a542846737afc4e64a24a4b9990510541af448adc54d7e4fe0b25b285ea84495f217b259ca467a12ab720aa14481be6695125488c3496af0509c8fa91399262450513d5737afd3b1f067508509cd3e4ec488da991f33d08f9d847a8533213c87b3752a124839b450885849cc36a457e19c9ec5c0ce4bace765ba55122855b12ea5186ef22e7793c6ea544987311f27c5cdebf4e827e7610abf4cc1c5f8bf13226666799283ca7e775710927d2256c49a3cc60f69112325a686eccc3766a7711d1bd7f2710a4cdbb3d4cabc3b8bf3bc4bbe6660ee4e96c3c9b64aa50489bd5e1229f9d848834cf64a0f647d2df26f4baf4d701))))
(br 73
(br 144
(k 8 5 11 0x15f4b0578de6b4ca3cb716e35a4415f5511ea94f69633c30cce2da3e76bd18a2bcc33c85b13d57d2d1e7b17e4794b378e116e70a747b92b56d9e6fa083da842de028f16e9f43c70b3d865048caf420c87d2d1e6b06f2851f2b21e59901579ed33391ba1630915e7d2aa1dc6d3ca65224f43ea5d7a3e45799ee1a088f43c284decf04a966b133dc209d80a458a374bd549ae965041d49962a5c2dd2aa10af70b765707)
(br 135
(k 7 5 9 0x54cb42fe6a1c31f96be42b66b53cb712b25b4c04678cf31835a564e3256e17a2f6b6b11335d55e61a55c3410891dd5233c99628c517a49656a918a23d526b9e9253160a08f579ad7e414549ac3c89599c8f35abc38586385015b96d2b39)
(br 72
(k 7 5 11 0x5ea844257a3ed432710158b142866a2733d2030752b3c1c464ac4fa2c4c51033d4187bc241927cc1cc6939f482b14d6af12e33c1e60215e6d38c9c84b160e0734e9c484b15f6bf19247c67bec2bd07098297eb7)
(br 153
(k 8 5 12 0x33c1b4c90eadd579ac27e2baa130a7ccf2dcec67858b151924acf2dbec4246f5999e19e6718a9ca322329f678808b18c9851e5b9d857d2c3dd3e1d4b357b2433a3e12a330da4a9d55edd036c269a3a8b139afcd62a454c245651f19162839cc9ca32cf08f464a139afdf76d19e3ee4e47c9391e7dafc9dac63219e57a5456c758f89557acdc34111e4659e232670a63dc9ac1cb69f0ce1f4b68f9d81b55f4b0ce19e3e1c29ac1c3c89ca327936d2d5edd041abcce2b68f9bc44a7e0e9735884909939258ca7df6bd)
(k 8 5 11 0x119294a9202b30a9589428f27a4158a425610bd84cdc8c85bd36124064b3f58883212717ba7c7b8894643c9eea54fb3c414f74f857bdc4a919829331f648cf1c27b0ce51d374955f0524a848af3dbdd0623c4accecf1ee61a7c38447a576b3588f3d88faa64aaf3c82651e6b3ec7ba127ddb57e414829092957f5b16e294afa393549c7dd1f062bc579e6564157acf1253154a4a8849ad7f0126a4054a4d4385327b1c32b5789cbed2554bded26d)))))
(br 89
(k 8 5 10 0x1c3050b73867a43e0a830de358f6ef0e1a0a128796e9524a6e97e2a46eb84bfab92d18739878708e69512a20e97359bcab82a9ac7796e769f99a741e4de1bdde0ee9709f77841a556e5b9d844a7c4ca4e1bc9fabc6441bbcd61de4f90f1b532791423bc779353a3bca1119359e533210ce0eaa19e90f4f48787990a6452e3f2577a54f7010779352e1524d3383be66970790caa94bc1cd616c0d6a94b9e6560faef2756e1ac359de41cf3211693bca60e6c91073b5b96d3e1ba282ef649f4878b7ad8e6376d66f16e90a7c848ef9fa740ca7990847cceef87a64f6b1)
(k 7 5 11 0x4e44a94ae102f6d34717b3358c645e84ed1f47679520a5589ee531ed8a232cf152f736892ac41bb2584bdc4e5eec509296d1f1999a7c4252a5493e628912846767adc2853a256023ec77b3c5e9de2756e9502a4f26d3586b2a4b6894f880a8441480c8542473844e99e48632a50849d52a4e9217baa52e1ac13b213d8a535c040e3215086b52b3d1ec3))))))
(br 123
(br 93
(k 8 5 12 0x8795f0919e43d093190f6ecd44167a2630567a6c1ed7e538a741e8237612083d757e994266a186791ba17e9d15eddafc24e24ec4f656af286c312641d32cf4dc8433e1221e84abc38512a70fb44883c950957a4dba070a434747a4c49cfa48532af3c83ea4423cd2225869b1124961ee121e3ec9a99d9e2555e24e995398d2e245213749ca4211e48933214dc145383c91297a49270f2af075adc84eea9c443b8a1a4444cd4c64ac31a3e1f43babf21a1924478d7254dc2430e4250492cadc2286224c6979ac3cdebd21247811ebd36907119f85e947096e89ca632507720dbb0930c26a83ab89315790a0e86127672127724b2b479be1ea9)
(br 97
(k 8 5 14 0x4ed92a31433941c4c9370907970897a8cee0b69728d350f27112e53b867629c4be123ca5d3626b3b04059e7950a6d3f21030d74cf88a1e13597ccc324d62146f3686b1926d298c912a4ece440984a2a7290a14f70f03da2495286ba2850a70c4497a420e68921e1cd92412652a20c731324e51297d74516629cd34db0553836a2436a550f13a1dd36a151bbc225de0e6e17d90f1c21fe6a4f08122444c45c21024f4dcfd2e1129b121287399d9e44dbec974f9591124d539444f64fbbc498694e87799c9744a6d42bd27a4b85263a892433d9d8484654b9433d0ca2773f137334b93350a257a09788af4142bd4dc860e26ac90fe2867f4ba740ca7f4baf6120677784c93c4c4ceefa59ae1ea9)
(k 8 5 11 0xa31ba14e14edd32a7ebf250a750d3e13ea73867b110829bd3f162cf4d823d473941dc241509272376129b14e2149d84b153e14626c4fa8d330954cac079125b4a8666a98889f0489553e6f266a9848a9474368953992e2d325548b1224a90a293d1297a4c442da5649c93a2454abe939be92144162734f89167d06ce19e9701e936926f15f37a9c922c49d13a2c49dae9cc126abd95ba99aa499a869792c2536bd)))
(br 135
(br 93
(br 84
(k 8 5 13 0x4e40de993cc8449a8c5ba6224c4998630cf2750a596a652a30ca2cec3c9d48e93f29e5a995186ea8c3fb9c474f2c3146147096e892ce4f293095ce4f26fa5c7c079b39ce7f838612c498962dd0f94c9e47c9174b5626f47820c611acc33c8936e8dd53898b9cc3329fc8f51ccc8897a28dce4444a87f6e8632f4adadd07318b8dd2f45ec464a24c11ebd499e44c4953fb9d32111486864d2248ba9a0754a9956e83618e730c8f10a224c628c98b9ceab7538832248e8ac1ad12b70bd3c8dd498a74351741a3cdf3d)
(br 74
(k 8 5 13 0xbd1f453a2490a649996d9ebe454e67092864053d7ca43391120975e9949cb76020a7d6507070d61acfaa3998993e4106854cc867b3517a848519ee2e39d2e0c6992124cc5e6248447df2a56182f587392a71f8e858d4c0db0161c844c532146c317b31b4c5d9e2f47d14e8927ab0a62991ba90ce44f6c23592ef91ce6e90a80c264e23f4521a57c998fcb4498fa4c8dd619b44b4bf4c88fce5131d0d65f89928d1212ec349672cf9a9fc809014487d13ac314e61cd6b213a7b117738973dac46e97e938486d2bcbf14e1d586977c9c4a0a4230d124b480b0df24fc96be4a6c3498a9b018485ea3f097391113d1463dcad87392624fe9a4fc5186b1ec672b8fc25bab7)
(k 8 5 12 0x41a94518419be628912e5363e316b7090bf29d3396826a9cbf26a99a0d3a2670d050c9a995f8970829122ea509a99418992454f3d31851d0425d072d082c7e1220cde9d097528b71ec5fa4c3d94a834e934eef909ea02934293d1b44957e7d4c93d29d0144840526772a67b0369f29d13142602993d9bc3c92e41c80a5d0a2bc971bc3ea9c29cfb014c90d26b0129d12639386f0a7449ec6ea0a164851f562933facc4f50629c834e870841c04e29d1419aa649e2bc4ea1209cdacdf014c89ca7a6f0de9d0f631a254f272121b51223c894eade0a26a97131107693792e8907d4982a9f52216b9ac064e20c44a44cf3fc244494541921263019387d12e41decfe99588378faaf1c238488a4c88911b99f44b8e2929bed2acac493a64f2bd)))
(br 97
(br 84
(k 6 5 9 0xaacc425e7e9cc845b9926b2421aeab3b10a25d332b13b518a325e1fd934b35883cec4bd4e6b4eccc889460792269aa39584bcae7a11d147099f96c434f93f853cac79519ae971f)
(br 75
(k 5 5 8 0x19f0113251be4bd2cc33d2a7119e404cf27943598a514e1952a7b9d867a54e335051cfe66e1)
(br 156
(k 7 5 10 0x296b3404e104c89922a9e0214e6b99bbc5b89fa74f62773f404e14984f67e9527a40676b312ae110a3853a1f4809ed2a27b0544bbd4e5b014a6b95c7d014a9c24f53323c2053f539ec448f62247d1953211f013c9addea319e2f63e26b0119f3d202f92f49e0f60f7013ca8dde23e1ecf29511f9fa75660f288a54a312acf05777ccc528a53594d3cc06767f)
(k 8 5 11 0x1ac64a041ae6290bbc2cc77a9cd73317acf0d61ec59899539addf011662dd0633cb349909166930ef82a24448ef2dcda955396c64835b252a14d35cae3e1e5c24053323c29e3e7b2624489ec04f26b77a8c6484267e4c5de505f29d8f85293a5b192275665188f28c5ba1936026781928151a242831753a6436a9457cbac04a7294b611eef1675735a54c27f16e778a79d94105ba56833fa58a714e5987cacca094eef083a0cfd2b4b3f877835a554e4bd674b9993f1127ca9c2dc2dcb74b4e890d2c810954496d4eef14e29e2e29dde099868b329ddf3148420d3af9a59fe7a85))))
(br 128
(k 7 5 9 0x14d27a9385ba4c77a66723927a4f498c264e426727b117938a1c9e42414a3147339ccec4993526b093584d5cf093d8aaaf5351ac5d57a930bd849359284e9344f64f058b9ecfe17a691d45199c4c9ac1fc3fd557a496866f0ce428c239d462bc9aa9c508953c9fe2e14e950fe53ce46b929eddf4b)
(br 153
(k 6 5 8 0x4e44261a29c2d909869bd532f26a3bd2e21a53aa5260f258aa4588953cbbcde29c1faa44c5dee70974c8f92bc9c9f2a9979bcd74b0b15489fa6aa3738bf26a6724e9ac1d273b)
(k 8 5 12 0x4e9ec4e96c93a8c778de9725a909113e93526a9514da5d6c0df4b419614cbbe824464a6b12a2562e089324d6b73e87b12e5496c3c879b0d2cde7f04cc86961fc1557a6f24e4ba66824464a9313228cc9484f993a7239c93cbca0854c35219892120adcd650424cce21a90a2e5b5b92d4851158d46a99d837a545183ab2525358852bcb6a9958556f6132e7436c3311ce5b8ea5553224e998bc8427f055bce696a71f2296f9378a79a896be429e627c844a9c988613ea542d8da9d28e134b2568491d9d884a74a21fd7b395b9454e49cd2c39e624ee236309d9cc944b53216e7620c790554cb9c41adc4c9be9741778a74241d4b64e47535911a793f1ae4a21b4d84adc9288496c95cc52a2656221b4b4acb735a4c16d6e44439d4e5b95892ce4a6a1b09a59bd531f)))))
(br 125
(k 8 5 13 0xe6bd20ca92d22a4ff1914e434e60f6772f4925b84a9fd272717e0929dcdebd4790520abd5b8f91629193841a822c45ec14b6939faec3e60a264398b154a9c3e4a939a4e4e2fd7617ebb0fa4153aa31624b54151c36b6c5041ac61a27441ac42260a58c657a316ca12eb1125232834e9252451958af576cf0950f6be28cb112f37aa497867c1cfe0554cb15469f12e519622fd2a4907f0de2a4fe4ba4c4b87f2253ea30de4aaed322fc5dac59f6786886a4e970869329b53976951329f9412753ea37c89f06f58848ac53e9b1620ba9f12f4f8c6b18c8a709f35c644fac5261cc4ea32b11123592a244cf4fd62634da5c092aa6b28f58aed7b33)
(br 115
(k 8 5 12 0x15ebd0bd12f2f99863518999472f3ac9c27f191135b51849afc2fd475b938b78f9ec5e8f627f011bcea59c8fc5c2932f999178f9d5520eb1f5bd2c12651d34fa24cbf23ea327e633749f8bf0eaa1c85321625057e558ba763212e5198c1f54690a64579d64e4051722e7108bd2d2157c9c968771fc7b8bcd4b74a899027a0d320ea834eac45345b4ea3fccc998fe5bc7e5a28eb76ea54132758f8936ea8d522bc19ccf4fd1297075264913187554a0ca184c94465839fc4189aabc5ba0d222443aa0d3a2026559d0728f434cc844cd27579074952706357d0cfe2bc51242dd51c41a7f1f5ba557abb)
(k 7 5 10 0x9912b0113693ac42bc994dafc1bd2b4e8a923f2b4c8359fc3fa4d2b0952c6661f48949602505438fa6d7a97166c31622558624c4eaa44994526c30a4c635b8932dc4991f5babcea956e90d2cc629494b66667a64494f93187d59a4d7ebb)))))))
(br 134
(br 93
(br 124
(br 135
(k 8 5 12 0x414990ee56a6ab1049b1666267779e93329d178aa94598975e835879256ce9b4382549b58a1c6990ea2841a4c87a0af61225d2b106631b44b8fe4ad1e18cae792dc5f8f24a89517a6127506874c94f4cc43a5c8361c1c275c2b984293ae14b8bd3850e292a5292bd0937094a1dd7acb1535ea3c5295a266e125a23e66d31c2834ed04de2a4a508f438479e47137af44fd0e4193f82add4ee9166759d211f829055e9bc454a9708a95ea1c54d0e2460ab7538a90b73865a0b3699a94ba0c7d3357)
(k 7 5 12 0x13524c8f91fa5a1c1868ebf17a08f43af61261b4c2bca31324ce92b12fe0e45c1fd273f1622556e292b15ed5e2afb1322c33d2f54e49cababcde2dc254fe23c9ea8a99c45267928e8294f9e9bdf615c6f0de5798c22f1947a748b8937da5453a6a4144fe0b3d42843865549bd3a1633312729e639ebec9ec16ba49e5aa523e4f5521fe4ebd418ad07f3da540c683ae9f60ee419be4e96a957eeb))
(br 97
(k 7 5 11 0x951c22f44da3d63330ee4aa8c4f6d2d327f0515a2428f9bd522a51f36885112bd4b896a7b3f82ba4233151159b99e28e9f031158c93d28c9eb95c33fa6bec4852e2c4978485bc7da707052562895e93322e4cd334598823cfebd8493d2629ea0d52414133b3a1d369720e0f0f)
(br 88
(k 8 5 14 0xdea911524e6f7dc5c5783edd48aa3e761219e9218e95e2ce666f13a994b88f15e24c32aa4926f13f51aaee57db8449a324b48fc6449c85323a4888e993d1dd70523241c4d53a498482488f4bd249dcd41c51e1c4839dc66062949b1329772883196eb2133512f2714f8a94d13a20e2b5781c657a3ac9920e4cbec969121f5d21fd332717e81cd52acf19e2660a55c35a3c2eabc456aecf2ae2be0a40d2126477679948884ec54e51c2a9ab9bdf6b70ad994939e66203e95c7f4ca544ca42749094c47925d7b27083ccc83af613356784189553533178284868232e6749083a088332e66e9106a493374af43ea42a494d4844c9153ed84d625acb98aa5c30f)
(br 94
(k 8 5 13 0x2245bd148c829e8a89829bc486064861e7920a81b4c58e0e1beaead9090de84ba63e3a4cf3ac679c2385d30f19f092a88921f172aeadc8456887a0ead67ba68a2973f2424859f5721e43dc2e94e87db3c8786721eae8cb862a1c233c8896d83a264274d14a58af0f2cf90c548b4113d20ab704a8f5124c67b678185bb3c98c15d616f4109d99b843c8c6abcc61e1c2384f24c90354cc4e9ba83cb3cba961053a3d53753ccf47da2204553b8505ba867a4c2a6ae889bc7a89054d5cde29c20c9e749bce29d90c74b4a4220c4ba3a41d3cfa4843c9d2975391927e90a9e0a22274cfdd645498898a25c34d08370ba61e7b)
(br 112
(k 8 5 12 0x3a4296ae8ea5c4b87927467c844b8b78fba6826f08f909d223a930e28713a9fa3e59d05a623eb310e90914599271d0ee7b4b9f427e8754a9c9089089d8eacd2e08f1971d379b60a990976783c88f369bd3208f44c744fe0a519dd2651d2719f575b899132a3adc9e842d04792252627aa55b94128d334d72bec47d323a66629a57030a8caf331223154a790fa1f6ae890aba0e822b4a0a745195c4e9468719637a9666e93b8612628fc75530f)
(k 7 5 11 0x242fb34c8c91f3a4892554e2bdf610f41a54908a737c7533052663ae4e54c276322256efb8291154c37a6a20d6f410de889314464e7926a8391d4d6663ad0fa09270ef3313a5bc3cdee91334389d41841d041853641d945fc0dca4d4b72ba369944ec746593f5b95cef19528ab997192424bb944cdd643c7d9ae4221ea2afe6a136834844f63abf9388f242282654861e835ba5532cf))))))
(br 103
(br 117
(br 116
(k 6 5 9 0x13347c40c64105505029d5fadc5053d87a6a850b15262e2d62aa6e8313e795385ba9cbfa385293540afe6727)
(br 136
(k 8 5 12 0x2c444adc4f5128ccfc11f5f1624ad5d373314a0fab75f8b75a895061528ef3ed04b22dd3f14a26c834089f58cce322c44a8b758ad451d6e4fe3225452c64c2bf4c8163192dd4e2dd2afb0a33bd2a83146b3858cfdde4fd6eb544d741e54e4fc9fcedde22493105448a7589cc348b144cf56e8513e16acb0a739add622422d4a49857e44a7c4d95d59e2e1368f32d3eb1998b9cfc2644a9f57f67028d2a995fadecb27)
(k 8 5 13 0x59d4713c908b528ece879199f84cb168f0321e828690f29998a128520a4c94716a3ca6662277658cc9c2fe660a749cc558ccd6a09f77ccc59d4e5ec9cf21df330855f858afcf218ab15ac9c60d6b4518a3156b5d4c8b75142950226ca528b3b1067d09f9da8a79588b6afd332709bafebb1f8c88c97b65133478b715a734d89b5e9470bfaed9d3eb184d3416e50536a7276831055bda5125a4106c581841afe4e652d243e4e794c8254c6b7a38319035fb1527998b52ca5049f4cafc999414d8a496b475b89b5e89b4fac61213e9947c16e8126693a6c49e3a4fa0d4a1026b09e4fa6c8e89d4fa0d32bf09d2896f051339d8399bc93cdd6e2b49993393d9d3b4fac63357)))
(br 129
(br 101
(k 7 5 13 0x43a9c9f0b59f941596ae8f1de708b4b86823bca0b867e3854909d90d06ae9702f4693ca5d5a2b44f502a74290508cd06af21079a4cf54a385150de5ea927908153b252a4d45ec2440c653a10e479e48786f14b1999a128312ac95899c1e5c225479588b12559218aa713a59ddf414c9353160f2d1de4ccb125a9e93c9e8c94aa9c22a6b14a978794620c96a656225d479ed05c225ab14d6127d)
(k 8 5 13 0x4148287d58d5c53852cf52d578aba5c9558b8496b14578b1a3adc29e7646509a384fc64a39679fbeed253c255c2fb2fe6614e8ecc45bd061e504709e43eccec9012b4199b85f73d2fc958a527aa0abc57b1457addf72183a4c4792e8c90f0a582a5d2629c708e187ac48cc14ce16249b860ec3127a6941ab92d29a973246487d4b876ce093a6cc462cf496d061e1323c8793e99c2d4e28718a2d433b24e2532820ce954c87121d921f45f5b1194c8aba658a968a0d242c6eb193ea0c25c837093510253d06e116e70c1e921020e2813e8a6a056a530b13ea0e321c4a7294b56496cba8e1ae8e11f62a32462a5b315060e0a78cab6990fa71316ae6b9d85acf42b6b796d0470a622d4264d636a9e334d14e9a8993c8b126b093ed5e56a3))
(br 125
(k 7 5 10 0x3893eb10a6a6c2ca5d4dd5c2169a1f4c5b2cfe5e264a0a7e99a6c99cb562af18a1029b589195e89d534c5099cbe32bd1334e98ab124a5c20e32136a6c2459481abc65621375764884ac442562c52ae27d7e58c652e196b1126464fa4a8cc4dadd5f15)
(k 8 5 15 0x8a8974dccc2132b4b8b125d2b70852a2a831494b65e974dc3c93927162a0b26122944c946b50a34ca7a2d64e9704ba94506c2498cc55de4245acf4499490b131cf458c25024ccfe28c7d0b1519fd6a28d3304f539373d14e4c94990d944cac4f36717a41a1226c555d228ed62bca3ada0d63172822f3417094d938812d84aac4a0ba42056226dd21265aa07033f13214a834d9de6620aa09e4a0a629911729e4ee99ea14a08939c2a5136b174893a544ad0593150c5a0a7a2947927a22b4170a6a7d1324a9355ecfc3787d4c8990e13e9a48332870a94709327d4e9df162743a52a4d47f384fa2f4f26f16a1fd7a3ba64764cc932125b26a62d0470927384fa69053b867e385324d612c340a5e1ecb))))
(br 138
(br 100
(k 8 5 13 0x4ecb50934a94b6196a7714a5491223f19294a0a542dd2b09498ad16aaf47d4ea314a5396a14a9313ea7aa814ea39fcec43b4c6189f5aade92e916712ab7848b5a491f2dcbfa091209b5bc7c749529f53d5c25f3d528a730d2a32c1a64bc9c4d89b7ca8d4e07f4dc5c69a9d5a1a612f274aa9d4a1fc65966912541969558d356ae9a48c32f49ea54498cb5e85ae3f334ab84b1ace14b3d30d2659c59d6e5ed3a0c3c162932be5fa6c28d4e28c9549a6e1fc19d2ab528d3767848930a7b38a549a8cbf8c8bd14628d2b0917e5ac0d6e04ad7d46670289fd2abf1625e9032125497ea34aadeaefb)
(br 112
(k 8 5 11 0x17b451272122e29d4a4b453d15261e43ca4df36110628d26294579ec934bd047c8951f2930774d9be660d72710e4b28b2107910f2fa2be54e17b2f0a329e5ef9a0b4c4bc8ba5682505f248552c3025cdeb199858a8c3ecf54e254d36195518630eaae9908b10a3538cb61d5429d6261d363210f4998695266a709730d2aa310e52d075711f196af4b88fa9f4b41c6683031460479bd63616594153426ce61472f0a353d34ce162a30b151d34fb194188f14ea313fa08b121c637cacc5494a294f60fef943b2d2eef)
(k 8 5 13 0x3a453cc64d95510e8bcf6c21e49ba484dcbd7a2927d0a353d413587da5a0d6e12a2f4c5add049586b2828752a9c4e87d21d4e102a713324c9ea9cf34952ba5a6117a49e434e8229c62d5e768ba94bd6598627e16b37c5cbd99a0c438a58bb1421c69af4ce7f07d29d4621c9f10e3eaf4cb4b88710ea313a4ccde53a7cbd69cbdde4cc5ecfc254c55187f5f88ccec518bfa4d7c418cb319bd62127a4ac57a18caf17ea35bd5df6f9)))
(br 98
(k 8 5 13 0x242fb0f475bbc40eb690aba4b51125aa395baec84ca28e96cc487897a3c849a991268f9d7191f625aa51d7474c875ad428cbf4d90375a666224c24c4ca6a53dae9b1f3ae3288adc2644cbbd2e117a59bc49d464ba4ca592e2c493a8c8ea5d273387826d625b9fc49abc9e883a4ce6a32b6498bf4fe76977d90f3ec40a9c1bd332d14a58899829690db1f8c81eeea992d28fc64f21f67183a4e06e10bf1270b14ca5ca3490a34cd05f628aa9053cf447883205374b212a95893d529bc515522a4fe4ba4e1e1530f1df5d0f69f698854f49e86599d749f94b3cd144f43790f33aea94998a32a53a10e27d06ba51c5391e6f17e8fa66875889d17e735bd5dd6f9)
(br 143
(br 117
(k 6 5 9 0x1414444c89b2a54e3be8226aa9282e9093a595d5893e1529d1d29f0ba60ebab19fc650610ea910954a7c4c89921e7e12a994fac57ef9)
(br 129
(k 8 5 12 0xa717a34d2a28d4e931d225aabd05c257d2b3a42c68270c1d262255f41d869b1c2a0a7a38451c665611305ab92d2f42565b0518629cdee1749ec34d9229dc21de748ef3e8ef1a6e9538839d29b34d2696b2455c4aa4c29c83a4d2a8915e58b96960ae5ea9c2554e891632d74b86830f27a4f65a2d49d0c97087bb5a9e7e1634d09f9f8afa59ec15d5885ada5134d9f8c360e969b16a2d661c14a353cae32534a70b5a6ac6120994a97a2f451a56ca3a44ca8c74947655390707d33ba51258b24588993a53d1d29ea4c0ae674a93d3a4f689b489d96b8682b7)
(k 7 5 10 0x2a443adc12eef70b944396e1ecb7778934b89529aa914d54ade121415bd2ca5a1254e821e6c29526a296b7a0d5df30f088a8dca1694aaa4549052829595a5c1fc52a4c4c8975888525d12e1a58b184d361ec328252e12505095b9de30c0a774a5682e123a84aa61ed3)))
(br 153
(br 88
(br 117
(k 6 5 10 0xa4aa424f3ba684fc9e22b51de12263a493a13e5d1d27d2768a4fc21c9f031a3f0691a4c446594f133494fd5eba2bb110cb9ea326f13217b3d10b1965a7df6f9)
(br 135
(k 8 5 11 0x14e6b41c379495d60e9b07d3c853a0e9b43a8c29d463a49acb526c901e4ce41cfe9314626d2e26cf28724e0b74b1494ba6e5e2a43fd2c5e92a9b839bdf228c408fe0fe955687f3ea4c4a8673ea1d92b31c254828dc375a687796159dfc59cbe962a45edcc418e112ebda4c1c4a97a4255225d4959cbd36c304dad44da0cce45c4297a4d8b0b2442be5de67478e11c254bbcafacc7796615d534d3f84f62ec32cc59a7e7f14a4d440c9c4aa3cce0fa513fb24648bd938bd0fa7f709e5263a4a930c585522ce6a265de584f2f915e22e933c853662214baaf3bb84decb)
(k 7 5 11 0xfef930c7c9869b08764b2ca6842d25f2fb09b3f841d529b15e5183fafcaf83a4df661b94464de3ec31a5c29d494b52e492424d6335f07926c51a1d2eef20e20ea5658832f4925749fd045e88539c1d26af7082bd274d09b3bd0f6710e0c2875f94d17e871375d146654fced9303)))
(br 78
(k 7 5 10 0x10f2d42d61e23d0f8eb0c6193b136fb25cde4bda625aa0ba48bb2c26e5ec30e949843ba43b9bd52d31074d99609b97cfd869787b844a9861469925ebd7d87f1522cd2ec3878e93edd61666f08f37af52d13e5ebbc5e92612a438a574da5530f13e74bada6f9)
(k 8 5 14 0x45c4f5f6eb15d9d8ef1d677a150ed325e24f3d7592721c93a54ef69a7c9d90e2544aa8c97a7e122a44d95249ca91f56612a9913233cfc33acc5694133c5d969313d4bd52878781d26728e9b0f02a536a387a1c9f81b247c94d1dec98187ca7b5f0c214a699eb244b816d137fa59319ed344c88f21cad84cbe1ec30599869713d26c4abec4f4926fa6abc64bbe0607d21526e915254ce91872f42d143e41e4ce95095659bd2628d0e0ce438df6b5065e610e912654d2cb61f54b3a52f4da261ee106b27e5e2922a68b2f7c85055e0d627a979dd3cef37b844393ec9818973a49e9d252ce94bd664bd865b04252f2f61a6c9783a497408f267498951c2e92d47c849985c27937b2e1e5b41bd960decb3caa5271de9392788ad5d6bd)))
(br 158
(br 83
(k 8 5 12 0x1372d24e9f0a990b0c4d8872829b96b242d95e38470abc9f938879f8379864fc7dadd2aa081e52aa3bab869a30c30e7e5714a2a4fa41a5c5b8b74d840add3f0574c0c265352a58634c295369728aa97c897163270f2a92826525a30cafa5df27d6486199331a68c95144ada62f4a965be469d065e16ab7152658fa1f4a95b92712ecb52be44d84d9a6816594b5a89752b2413a449ed2f2062249da5add6625c3caa458a5e8bc9d96bd74c3c7485aba49f8d3514a49a73f4494534d53115b82d64e9f039c9d6ae91d3051451973f54c457a45c699530f0f221da73f069996baa2c4427da616e47a7c4f96b1f536830b0a067e5289b4fb4c4d94a5e9e64e0f34517b6954ba5f2eb)
(k 8 5 12 0x49cef0354b8f2122908cb274fd2afb0fb4867ec30b72a64216ae982824d5e5752d3787da552f493a4a79414795e2752f210f24e8faa370c0c0a94ba4d4d0d6a69f54102d9bdd317598c90a964d2464bbc40cce282853256e0debd54a4c2a54b989fd860e982a6c749bc7492764de42a54d3f87b2a42f4a354a4c7c8efa5952a69fef2c31df4115215361a586054da5bbc648a326dd32714d64aa6b64d41f4f2a349c5d970f1522d5d216a2d596e982877cfca293b2d6bb4913f7daa6224b4a2c4454926205d212a27d0aaed860b170a988bedf2eb))
(k 8 5 13 0x2a4af15b55c4b897ab95b55d332d05ad34fec993bec779865045bc9df6e521227620d6efb324fa14937bed09548a0a128f14937aa4923a441e5a4b54a534ef1275b9de54c83add5e633eb243ecb71197d9f6ba96b852223c23ca0c1dc2972af05908b727e9b242ef2321cc53536b73bc2dd36af649f45b90574cb56b0322284893d342933bbac456a0499389b77cc455623211de4c64e49d11aba2412a4d94f27a2ba60a0fabf24c2c3452fe4e49d45889ecb09f6cb17e4f94554d5df22627c8a2d85d32704fa149993c4493aae2753629d113e4cafb073ab9418894d9b893bec8293a9b4aafc748b394d77d254514e1cc9b276a6dd6932788ad56eeb))))))))
(br 78
(br 124
(br 117
(br 79
(k 7 5 11 0x50c7dc74415068b85760b3f3a54f3d20a4fe0634c43afc830c30520651d03929039099532475352072553c04152bf929198b84cafe06506131f2ae479260998ccbdf627e8f0872ba8eac51f5704751e9927f5f8ccbd0612a3b69ccc97a5614f059e9094be6745)
(br 91
(k 7 5 10 0x9517b411525ea9c29e4292c0c494a2cddf64fd4f102e953c145394227ea13be4b171321ddce254bd21d421dd7e2860609592a862e50d1d27e29ebb3d1772529e389de3a54f4512152cde0b4712a2f496a3a95538bd26a0c3358caa453d7e50e3251cca2fc93a7ed30c237c149a996c2774c88c8bd5097e5766f1d17a0a24ca3ec3054b44767e5fc0e4b01)
(br 94
(k 7 5 12 0x8b92580a0c829a63a4425019797542770a67f2021d2a18f91f3b9273f9ec5494a1a741294c2872022132f999418f92f2133324b01c08fb20c8fd0c298d6a926921202654154a6f15226c7750909136878792714953e4e2075750d5243d17a2a0c7491f33883a1a6cdebb20a908d63a4a53f9ce106e90a113d82d1dd32728aef3d90508350aa49fbbd0ea7)
(k 8 5 14 0x21c47e3269a8c4194e212650ca41aed7e1943f9dc8cc7d46991059e8da14e49543a3a7b054d8a727a29e0b5f1439ec3d760fe9b122bb13d8297629cf6fb10151b9c3b90f5d880a8dce87328a914e8e8a79ec15a64b443c9492d1c8c87fa49352d31992c057e4bc90877965321650e21c4ca8ca97395719443a8f255fc04538b4cd53d32a830f232464a392c5c53a4a287214968e4947da4a770fe29d1e3bca714e8f93d767b05b088524e6f28c8fa664650593882a6d1923f57486066d1034ce325854782881d1d3390a0434d0e55d035faa66ea527a50e1227e8725f09233174189528e6f0aecf60b2f7d90f0e28f08b86580c649ebed1ea95d88fa054627b0540455d1e55e3f0311e42506e721d7eb1))))
(br 93
(br 162
(k 7 5 13 0xa5c246288390869cf64a4cdd3152122929520c3aa12a78acfc33926132a984afc8297e093a3d2aa1186106934788bd3c8bd7cdf210eabf8abec9993309528cf492a65a60e2b15fc1c50642165070b72f4830bd1bd375b82c5c34ca79ac85152750851aca1699ed2a41ca941b0c20abd74a9e7a28541142a4854cf506c309b2a58610e6b2a56e24f210e3395ea9e2a4f42c451b865ae917a1ce9759c1e670f)
(br 169
(k 8 5 13 0x2648724299a7e16f258fc2482a4223e66fb091509a6264874189ab8455dc28724c5390e74c6461a863e1b4a3adc8b9210eaa316e956184999d7aa1090b0d36d31324891953d0e83478bd5047dce41d258a3e4e3ec30e42bd0bd7490e6d33ccc3a6323a63e2933993a449cabe4d5418fd5cde242414ce830da51a4c2a4ce8724224455cdf0147ac57f0302c666711d51e16e8516e8f3589310a2c46b5b8bf22e3a57aa12130549984ee18a6502dcd68f5385ba9c4db0e021ae66d3047c0532bf43901093af526e910143d5c4290e21487a4adc2f5395388717ae99984d89b82a1ca7a0a6b136b180a3cde0a259842d0d2a23c1951e29e9535b0e02d327a9a8a78e9434d4d3b3a84f6282414939ac7c30e6b0118a2a4a0a4e433d1354b6861c2accb45665b358f8a99eac45193dbf8a115228dc32d74ccd070f)
(br 135
(k 8 5 12 0x254b709aac46992ea5998a0ade126114a21c9ec1423e7e6b5ba9c5387127a654788f29d4224c87548b11628f8b135a142062eb4cd68713d5b8d33590528c829431da19ec9aa6624d5223d154cda6754a8416d3010a1c1d373d13654cfd1741b0c59882a3c650cb03166851ee021662cd0a6553830ccaa941a64a08831b4ca1b49cc0447a0e964cc28667157482cca31d4d5620c3a1c54117a1a6ca22877d32c0642162699ec328a958a3cada2eb79e89ac7d3d27ab127aa726a9c9399ec060a6f)
(br 129
(k 8 5 12 0x14241a8c4c9d24f4439273f828abadcc31864f5088712620e9b2829543ccd2f1f22a80a661c642484b734d2a27a7d9944a895a385799a84da28c289b41b5863a56e691c269a1d4e34c34d426d082946aeb71f65188708792a9225ebb1999ac4c215347054995633316e1955321087329b5328f1053d88ad3c3bc7cb623f390e98fd04762c4a0d1d150e221cb1a796c21d06809b51e47c4ba1c9e9194997ae90599369733892a6a650bd7d96d1eb199899ba4b10fb51e7251eaf5f0a12ff19998b19a9d34f909bc3793b4f642bf)
(k 7 5 11 0x1214fc4c84f2664221d7f070b319e6615373146a79f8e92545999c8ca8e3e4857e2fc8f484379195892128d26750b723c5b93e421066f22e8f5897ea924214390a0cde06f38ac43494338c851ebd7dc5423f07a5a4a0bf73c545b84cce4bfd060f1f519474fe4247c41d1e8fce5150fb54c966709)))))
(br 105
(br 153
(k 7 5 11 0x35a3d3f0d69f94b97c5414e5188f438479475f61897c657a6b0de4788f438975291930c18542875ea6e2aef09684ca5dceb356ca989759cbcd61c221d7b2f4dc1c5989ca6493519491499cd867612abd1077097a93028d1eef9cb0c478bd77a1d370f)
(br 138
(k 7 5 11 0x13d0a0ce51f3709591e3dcf66e30c95cde422cd5b0ea5ec9447a92c313b408b33a9f44789da867aa7a289f4fc10e3e9672fadd849f93f474fa61d2d46e712519452cde7a136a730e4221ca715f9eb0c4391937986bda289f08fafb0c1fd8653a1d46ef059add4e4e6824fca4d044752ac33d8e114aa48a15267e24e86c34d821d6e7d2561fc7795e86c32be4ad6e53d5b43a9e8b0f)
(k 8 5 11 0x14513f2713e4889f2568f90c0c478a95b823d2a519c854cad4197c3c53887a1c9b8974090577a649089b87d0487919414d649d0336a9d4a1ed271052154f034fb144d8c326dde0a31d73847a644fbbc2772113b8ca8d32e79382d8d75717a52efa1ae33214fe0609ca8cca992d63dadc9084f4a2959c89326d52c38781fcdebd1dec316624e0e0ca9930d461472739c4e5330f5bd6c48847c1cef11f0f61a6c4796e49dde2645ae72c3879eea611ea913d4cc9cef09b90c0e6f01)))
(br 129
(br 155
(k 8 5 12 0x19c2c47d1ad87571254dc7c93a56495f69f1254dafc20abf5b8b12de4a4f6560f69f7dcfc5f85660ab71371f233330b748c564a21cc324e7d97f411d20932dd758b059c84fa0a2c4fac3aba949088ad5d86070b0e733d9584fe733d09e15790a0d531513e4980b76135a7c9354ccdf60a92892e6b17a87126bf414488870ca1bd2eb199c95368f1065f862bed3e23e3ed3e8312662936bf52849a9426d42c314238526950c335a567da7d1ea3)
(k 8 5 11 0x51ce16197efb16229d6e4f44a90f1f23e97618a0a644bb0d270f24aae9f61f6674dccc998832fcd623299cec4ce4a41bed3ea317a2431704b16cd6a94f89f96c30adc90afd261153da8438470a54f69722a368a790bed862fc2c6672510f8a83792eb1999c40de6558858c5d7f014d8b111926d42c32323088c985064cc99c65f69f51a3c4898623216f0f1175b9b542c33d8af9bc4889129e7a99a3cbf7d8bf0b75fe04538b748cfc30e1e4d52141890c5d7ea5041e02a1a3a3c0de8f5e92522ebf5b81f56ebf17f3f0f637a3d22731178793f5b5224fd4e14f0f10f43a8448afe024f45fa94a0c3c929259fa463e2c4174dea50fa9fa1c37bec4388f5ea8666674d847cfaa50a52b70187a3e7b23223d364fd6ea118a5bafd4753))
(br 135
(k 8 5 14 0x5ba660b4b17b1512e26d7a49ccc99884a66499014cd326728cd61bcf623f43778999264b266255174996d521ec23f4b28cd6995bb9c8a8e1414a39c9331df3d27e2ce7a971461664bdb6021475999ce49088ba967a27b6935aa6760b79f90e51d64528a111f33bdcf49ed249989e59c1c808a51433f8a843cfe3e51d0d36143392921ce93308a151a5411730d0d261637f3fa0c27e4bdb6728ec7c5b67301167330a15492a599de5966657cafa5473c04efa1cf69614b3789b1fd069329c10e9b9c939a5c0454a9651c7ca088399c9f946a14dccea6164a5a0ca5bbca5a4c4ad270729c164aea0826e868327a95a9d43151665253d9ccce8ac3)
(k 8 5 12 0x1471f17a2f5373323e4bb0c4b8a38f8752a6664cc3d93949553a5c7d86e724e2d628b2f9fa7d8a15299292b10939bd36bd24225e5e152bd4989951a7e66fb0a93852e27d1945c8c94ee1518a49ec9d89f8c92b4ed524bdc2971c25f893a32614fa8e8a4fc1c2b3a592b52d41a2a5c4663e3852aa361819d373305eccc614b8755254b51b9c8c84be4ebd50d147394b56c23c9599994478479d52aa151b0dde2c55717aaba445bac29d80ad069f3aaae29c58a7e667f13e4fcbfa283d8c29f0a790b0c9f8d65fa4cea04f50c848cac44da557a9714a50d3e9682c632e713f5fa4c498831953fa1a7c107274f8abc65ce550ca50a8a126771069fb09fcea0c3284ff432c3278ba8df715))))))
(br 94
(br 105
(br 130
(k 8 5 11 0x47d3f187210f65d51e75a4e47d279889f06983a3c5db2c7ba066590a6447e0630c93a64ef2b24f9867125e51e7f257bc64619de30c1951d30d1e37c0d7623c3fbbc438fe4ab0c9f8fe8e91dabc95ef3913561935449750eb9ade5322666210138b0c7b85dd0d0161a242ecde65887acc65a6a8f2b75980a664223f032ba778b35a8bb61bde324bc83ad41c6423dcfec34941335949c3e7353242273538793e65844c9d192331f5a88c9399dbdc5dc3d8745)
(k 8 5 12 0x4fd5c9cc5447d764f51e2eb2511e92ce6a70325e2ec9ca3e0624c3dcd68723ea7071435d8bb9cc3c0fe4acfd864656a11f57119acad44a9be061a41bcd3330b734ad44391e21c8954b0e0e113412d4b4b0c4389b5a8bb47c9cccd875387b844b92f659762cc43aec13377a1e722731590d161e2647f20e8916a4e64e8f0a16189ba242d4c3389feb22ec2ee9f5d0f651d12b511ec327865a3cb396e2dd6b3f35c84474a245493a2a9f5a87b20e9bd6512951764a8abccd1e133191770fa986d1853522a5d9ba1e02e7))
(br 117
(k 8 5 13 0x13149c58aec929265dd4c589121df75aca430327a1bc4ca1c3f91254a9c9fa1eb724e4871e2a63e9f80b9c49df627c4dad6622564a49d254844867b0f74c5c51eea20613f4513f6993b3c6791d3791d5baed12256bb4c94313e2de5e8914e17743418a77ba664229c1769bbaa1c5a84c4f6b5aca249a883908a7a989f1fc4fadeb2998089895413eb545e6292d1c29c20d6220e7f6993cf5d305058cd4de0b1af9be8e47e2e15737ac59e10ee754865136a13f8929bc90bdc26365b0a6b170de9783ba8455d626fa9b3c5088773aa42d65e284e70e7a4c968e0de7b80adc7a50c23ee910f2f4d59e9b10e10ecfa3ade8309)
(br 135
(br 169
(k 7 5 11 0x54cf47f2cc1de278fe45eab4b5988099c3bcce61077acdee3863e4f1c290c0c708938190121ce5867b23e9c874c5eaa1258bc049ca02a701bd528358880d550f3323e27b01928cf9c8b1549fd8624aa0d6482ba474a032120a70ce44e4e94054e3863e4f81a6c21cee1d25b9ed422ccb7272405ee74a844e6024741b6028f4dc14de212e930c8f1c23850547ac506bb)
(k 8 5 11 0x4ac53c5c2d513151322d45067f334b9150ea5b53b9c3f94e2c536cf11723d624fcfe4ba4c7b8aad2d273d84bc256222ab14962e4cc8f9152dadcef73acc45d0e4c549424ce3bd17278e15262a29c7f24271549314245089a672124c93c778ef99ce4a4a7222683152865d4226eacf4d9c2972e89723f3522ae145c4953326657e7a679cbbc86c31c2478ea385174189319e750e22650e1c59e8320a41656415258b9bd621d28320e8710f7307770a5dce4941dd5d0722a8f6192b22b1716e455c22dd158ba3cf6bb))
(br 129
(br 176
(br 71
(k 8 5 12 0x52d212bab113b55666e91628ab8490a821c562cf1ee3de6e778ef328c34a867d1c92bdce21bc5dd1d3d41c141a4de67880995271d2455c2752483de3277b3e6630ca90ca9b90a5c1bd7626cbb27b173d933176cfa0867bdd330bb7b89320d0e4a9bca78e91912b1510f331b409e718c9372161a84416425b8b14855213193c16124cd15157a3c1499a772114e20b3f92bde32fb03d947279c44668ee109eef6187149425cf72704f43bbd961c43a562474da8722a1b612749ed36b5)
(k 8 5 12 0x19e4dbec408f6b51dea11d21bccf8e92109e77a64e93d8a94fa0c26672384cf20c33d2ecb09b7b89767beeae162cf3a42c59efb09b4387db3ccea11de2a4499f71970a5e66384439199d8874dd650118621d363f08321d9ecb0a78ba3227ce21064f4d9c27b0f6b75acfc4c8fb1478cc16ae30ce11ec385254d8e13accc1843893cf6a120a1b4ea498913da0e3e0764aa4c8709993832a6632836789107655d25829058f94e871221b45bc84ca4e4e27b0f627b1d2c6662a49b908b10e27b48a0cdebb))
(k 8 5 12 0x41d17265011421372527d6b591738293e4cc67a7e99a7e4b1924a2b31d80925a0dd429e325b919a7aba2445bdb682285059a85bb3e4b09070b0c4fb2c9b27837aa426d1ea13385051f3316ae174851dc28f27c9a8bbb3b3c7093e32c9999d9f31abc8414ebb19e2ed2325828ef385015a88c9dec320a9b0914ce7a8caed4339037b864224f3105db84df21ba89116e8cad474a3216f1f84c164a26b09464ac931424c31f0e95aa3257d1999a2a4563ee1ab8c32dcef12224a466a6bb1dec37b99c23d32930ef9996a5bb867337))
(br 123
(br 97
(k 8 5 13 0x242a99bc44a7c4489350cd41ed2e25c1b67e87278de1033927f378e8425026f2121a4a19fa1d9e9b2d21364bd13214b883ce443a5e9fc8542a903acbe4227e97c84b58ab843ecde598971bc9f4488926cb50974d8979bd4efb40853cfc6b0cf494a79fa6c2252ebb438b323e38a841c5426f0e28f91f3792c4d839cbcdefb3dc640d240912b58a899132872243d8e64be971910e224da21c44a6c7b4ee8b3982bbc49672399399d8a1b3c9c93936bbe9624a730ba9b12a2549e7b09a4e52a29459913752660b434b89924aa1c2477aa7011438c89980d744644a91321829095264a9720250e7692c556a7f)
(k 8 5 11 0x10946439b8439cbc39873a1a3c464a9036994e72b979bc3988928b191ce86cf12b379194f884a6c4f8e64bc659e931195a893c243be5e4be4ea7232264a2c2519a5880cbc7f93ad49ea86b3a4a2867f95a7c49e122652e9382acc438a742450c663e1ec4053221d4f1926d1e24a7713729e3353212286331f378a70defb7087329241c8a9be4a225f625d0784a6c287398a8937d9c4ab92e11efb4c8fb8e83ed1d379328f58c659ebb))
(k 8 5 12 0x2a4a58a965b9c3d9337d81d5cecb3fc9c058cce32cf7d8b2ccc4043ad959640567272962b33f50c3ac9d967f1f60eb3365aa48fa660ca4fe66cb3f8fb32d534573a5c0cf90b0d4212637c9492820e43074d9215bb3df6106cf28620d621ec757491f4396728a4cecae92ac640eb1f1d2909bd061d50ea906f3daddcebb152176a993a3223e8ca4ebb9b85daa44fc97a5d962c5771912a9b961a4c9e12292b50cb9e8b34bd65de292a0ac467a7f1907154a3226c20d771904dd069230c1bd06b0b9e32670bb1066f1068f73aa6ae1522a6c31da1c85f715))))))
(br 112
(br 135
(k 8 5 12 0x224678e999b2c8e8b1378cb06f74aee66267399a88e9d3332731522b3f4088e9f4991071f18637577333694112667ce4a0a5b1f0831066d96ccea703132a98568f651bdcb08a37ba664548307d35ad50339619151395188161ccd96ef0b725ea7698ef4ac8fa2b4345d8616ea32669b08769a9c12e3e99b0ea6505150b58fa2b2b0fa45d6253b2c4163e8ac0dd29511727e4fc77d4cce4bccd3647c47cde43897cacd6a722a23a6f27e5b99a6da63a4a70fe9314a2c31749c55961ef1d12d58b74438eee726622eb7538f72c5ba6f1ee3b847ac6062c62e8314e0a774cb63e1068799d4c126e909941a1dce45d3358d1576287610832c65a4552d3a9312c31da5c7c45e624be5a555539c865ce5072bccc3be2a3bcb3c76d2106bba9bdd86a9)
(br 129
(br 176
(k 8 5 12 0x28cb704f3796eb31265b9464ccef16f1f59cd46ea7223f57829d21ecc3186cf51a047b8fb99aa49ca5a4b5622bb4747ca38a714f397dc1467c56ae37412acfa08cf588cb61a5e662cc43b0c67d5c4099e52d0e531a61dc4668e4f19536b70acc6462c55ee2de3e7b5a8870934ee325b1338c93d8294b2562ab551cfc20c20d6349678b747c4bb3cfa16f39058c66ae2aecf99d243dd59abcd4de47c3381dac6ae6f5985b9f432a6482b0c5b9071f07d41b3c1d2679987d10e5b9444158737ab9bcda0e9338aac7515ab9bd52bb0fa1f63232d321d4588757bc6433dee65a5b1da484cbde6a414ef0998291dbdaec41a8c629278ead45a8d261905106b58ed1c5d8937d8bb3d8cf2d4998ebdcda3dd154a91d3dc8e91d7b94f8ad5d528f)
(k 8 5 12 0x51c5fc6d8ca621767b7ba3c9986d5d899d25317db3ca0c7c126fb678a4a6ca08498b13a96f3d908652d662fb47c1c968ea12b054788fcb41233f43a9da627e8fa6c9f88f7ba3e7b27e8f91f3dadd6ae914e2a5a630ca7294ca51d6a16b057799e176d31f631536b55bce47ba3e47ea63dd8647cb72b68f9ec99a3ec33688fd652a13330cdf2145552454549152a5628f2822a5771f1332a5766f748ef186329b49ead42a51ea51de2ec956e854aec1b60ac3378cc6188f12b1f6984aba42054a7d5a8c327a8f7dade7337))
(k 6 5 9 0xff2199c1d150a3a18909d45ac55d21462b69628e726d1195ac55de136d31364ba42c31a61fd2161c55521393391f10677a1a65151073fa4c1df4312e758a83dbbd070fe4bd9c2552e7582b0d66f7)))
(br 130
(br 97
(k 8 5 12 0x43d1740425cde9f95333d772111d87a7e1539ec3e56404f70bb7bb4c4f61f2b28ce44b68624c9f977437bc2469897ce48084c984a39ccec9c8a77d93f3eca39dc85ee9f0b0d2d391351329aaa739aac0420343a5c7e1e1ec9a8f74326a2a73fa5c6425d0a0d33d3f84d61e95a2a6deeb323e9c89914e8f8088f28e42255212868fa424f4485336180d2c2660339878929699ed2ca288914a9aa66973103dd0ebb2115d9fa9652e4b1909553867a868a2d6619d92f2cca33593b2843695a6f1442147f9fa6e694d93d27680a54509326d3dce5eeef11e9e92d26a990de47cda5b8f79ac241469952def1992867c848f96e26ef79ac242131faca5490a323dd1faca7eae0990df375b90f1452abb13e3689527cef9082c8cea151bdc8c8a19a919196efb0b3e7303)
(br 103
(k 8 5 12 0x1f665a9c43d4e9b21e938b575a8c6586f75d4c48527878c528698c9ea6691463ac51c3d074d8fb41ac451a2e40851adc37a7e81908a1bec4bd025dc3e723ac595d71774a548c87508f8ca4dee6592112584cd4928fe5141d50692bdebb191575396b2775a7c25e27e4e8914f2125ea292f938a5c95ef1975bbc77a421033118a9f8483b976b10ea9f13e814d47592558cfe321449fbec7798a69232314d2465771d2ae9fa7e7246484a33252721024fa0c938cbec55c6d49632bb03bd0ea35a88bc9c84a4a6528f5741b2ea703)
(br 91
(k 8 5 12 0x4c92f538b18f8e91d31747c4cc0447e973fb0c3c14e9f749592049926e4fa2f0912a26eb18bba44c90997c868e27e23c774ca6eef24e90823b272aa3ca34ca7e02eb10f03fa66029f9a887ad44fa66424ac87c7e8ad31099b887a9cfb909092c62ebb06993e8e8bb4cce4e99e8ef1263bd3629df68f2ba3a67b3f27e23d2abba3849612255d33f0da4252abb8f8a72ec47bec9ca3325102e928e4263e51c84c7eba3a67a47caad944fce244ad5024f484c7d2a7b0a391f84a6d023a52ab10c5ada3e49a7e6f03)
(k 8 5 12 0x3dc3ad3e47cf73addf691d607f75a7c27dd6ef9ac041cd1e658f71ef2f2bb0132d663f865a7e0f793acccb1eea332d85df211662062e254408b0c9e8f177592d27b2781ba43781fe869fd74b54f84191e5a8a1c85f69f0a39f89f9ec92aed32b37b92547c4d547abc842d6c2a593f476ae8f957a3d76071917655e0655caba0427e43437583797e8124a15c83137ae95d97c85f62868375a7c266869287f41accae8bb5766a286bb0ea26c7f92a435d9b8b32ec598e275a2a55ee574b309bc960610ebba1a563f09))))
(br 103
(br 129
(k 8 5 12 0x29cba8cb1d6bb1914624ceeb71960f74f92e3ad7f199f85ee424e57e32c77a095c273411d6bf51a7c29e42c34ccd48c99626441c653e197190cb9c98a5b9a4538eb4f89f628935ba651e32c691322dc999c892a66326d255771d102778b73bd354c8ef16a7796f4916e77a644aa5abb90825d023b97627d1e711359f976830ee3ed3e4d67e25d3557577251214796a2ecaccfc4093f77c94266967541b2e32b10a4ac6322de624657e5191d2548cafc9328e4a0a59cb147ba423dd4a132f78e8c320d63197d83bd0e2c42c5de8751ad41c6422c4ce12a425037d4949faae8b82c5037d338b155d25157ac9d6cb1951a0d962942aac42c5f6b7032d06575295d48563191599aa3a1f6b79087da941f75728c76326d08358a557753)
(k 8 5 15 0x49c498b622b432c5870f1622c5d2eb2128c97e28327267192429a8504af7d93c3c878e98cbad064544aeca464fa3ad06b116e56915425193894e3f8e6464b643c93bad07415aa8c2424ae724853965d061e1867dc845390795ba63a26f171ee75915b68bb11ecb388cb2ee4e1cc6f4d8bb5bc844d8eb8bba562951ee0eaa322ab11211fd632707758cd507658b1163092764bd418cccc4649d94b43286c311952a4e42f77d84744bce641ac6bb19041964e64bd622ca92b9cbf9ac25d69f12f4192f29536ef))
(br 115
(br 76
(k 7 5 11 0x107065c8490a5dde485530f019633211d625c3399aa6122b6a9242ef87887964599df212e8329178cc249793e4bc97c66121950787c86cab121e41c75c7e124650719624f3390c253e25f2107632c50ceabb8c91f5bc24998494d651c7d6e4bd2169c3d67412022d61e0a21464e9f25a598eb276cb4fb4c65967072ce5996b0f9084851954c066f1d)
(br 88
(k 8 5 13 0x1154648c9532125e1467e90c2487887aec75a7e424644254687add6741202041c8586a924ae98790112132a6aa92425193565947242a2d0dd69f24a23eb7a0895292a9a2ace137121e84a32212eb549de27f1514977841a02c354c3c4f843d2da1aec8fbad5309b8a1c4853e27ea916a9f8082a643378a896c0430e6a9ec846e9435a9522d49fcb5d34587cec3a9d2778e95484793349d3ecb0de8f87583aee12759214d490bbc2ee875322a3bd439081dc8f65bbc379deb32875334d250924ee91266191e11e3a477987154187723d276165aa61f17)
(k 8 5 13 0x32c14ea990c3c29d0a54a2f0912780a2a4ee1e25a25a9f75c045d9670f9a8a714e9f43c4f82a67ac341d02870a229c53a7cd229d337490f13d87966c313e87cec2cec387aecfb549d6420a93ac842ec870a7759d5524845a9ed3f019bc742fd06619333a519518a32424b88c96546fb2324649ac9e02eb34d3e2664392ecb146456420752cb2c8ac86930f77843aecc33ec43b4c27e4be6b3380bac45d9620cfe30d7607d41aed0e2668bb2dd23ac4991730d06bba9c3d52a5)))
(k 8 5 13 0x1764bd53210a990bec5da7e40446603354f9394648c9d49959897119359195893283cd53f2b23eeaa27d2f8089b3ec7dcbc7da7e0e41cfb50c8552f722a5d93d133b3ce44f6cf215484cc85662ed3d1433327ab314e272a95d8d32a5ef21a9c3c4087da026b548a72d5321326d13d0a735a64a187957484abac4dea95d91916eb116a2d53e994793908fab9d4af9012656e2649f8cad4969259c89b43855e42a9464ea0d68706d35a9c21f2127ca28f4cb4c8ca86a7030a95d84a952fb0a97da962a1338ccfc58a3c1f73132a822ec58a3ec307202464a15188fadd195ac960624281ac4a922a98bbc9093341cd45d8a9a28bb506422ec54cd6022b251d844093d54a962b43036a953580c961f17)))))))
(br 155
(br 129
(br 71
(br 124
(k 8 5 14 0xebb2c9c65c6448552709a605b9f4699b485bfc85d20fb5b9a75d928bd1a6749343ad6e70c16733d2b2415d25a45b8a349d764a15f213a68e0cbabc844da5c5757a4bc6666b11522c4fa38451c793ea6432cdb054244f87d4ccce721324fb2eaec514634cc64949b30cda1269b14a29526295d7399e835d5c0de97359629b5ec04a0869a1499a4dd22aaa59c84e6bf71555610a71e519928cb1f63ecc6a7abd74fa15751ceca914ac50a11472552a6d5a4cc32c9b99c943854e4f5273907dc854e2335d58d5d7b15)
(k 8 5 13 0xda6716a9fadc5d8e99989f80c641366d50cd426e024656226e66152fb32d4e454b119c1c4dd3392558a6c90bed264d43a963190b121c5896d5245509af93d9a848ac6334d2322853db4c9576bd1394d8bd5b94d6295d4856218b090bb8cb744266a2ee324264a24b659caf5ee16a29453a7c3ed4e254bd5dd956e2ed87399ec1429a9b58889242b17d92117a89a082f4c3a6c642ed5b212bb39a381f4bb2d6ea6f153528c31769b5bce414eb5186b79cc167a4e4dd2422f632b114672849a8c5eade7341139908e95a8933744a8fb6151b0e2ae1))
(br 64
(br 81
(k 7 5 11 0x4143ebe47c96e3e5c23e45ab855ea70c6708933bc2b5f29f58ccc9295a84811d5aaf276bf6487b30c1ed26af70bdc296ba778c9548f955cef15782adcf615ac918664c9464adc618ad58be5362fc439124e53f49b25d71f05fabe2dd190a75ba3265ae9f45497ead7c91714e1249ab72d43e55e9d8bf06135a7d5247caf4dab45f9495494192b75920b5a6974535de7d375c315)
(br 91
(k 7 5 10 0x2d4414da9b0bd9096b1507b9e85ac1495c567e26e3ea7075988c647e7e3e4829367a47ca54ed213eac4a388b9b4539214e60a52bec8bafd36414bf45c2455efb41b144fd221059ec9c4dcfd3e2c47b3ec58b255e0fd7e93)
(br 79
(k 7 5 12 0x24c414c99290524cacc95f29b0414b693588c97bbec6193b2a4d60ad2c64ac94dd5c4953631521498f711928c54588c21462b256487d93982b1424c29cdb254d905629a64944994f3bbfcf490926ad7c9ec699212433d13d7cccd622665842aac2fb2aea590be58acb)
(k 8 5 14 0x7d9965aa9cbf0c529a3e67ab165abc629f224e795e833ac4495f25794ea50a757bed0614a7922492ac48f91f589c3574d8e115270cf43193d70abc4c89782897ab8165332675752be5c2c5105358c53187d578829f3214dac5966f17e4cc8fa9cd311f23e44b24e134827b25629bab8e11c33f04f4dac5968707b93d4a0eb8f93c3e6be18b053c9cd6207c9f54ac5242b14b870a5ceb0de368f975c7d4e4544bb144892712e9fc269a1347d2d64ab122a14e44c167a2c4e51c24e60b3d65cac649c22c4e14dbdd5e7b1d61ed361785ea7a8abec64a3e9abac828f70e32545d7a1329113227b217dce5c22c41f522f7649ed5e5fa4c26c548fa970975489b25c3dc7dee25c99c7d4ee137865a1ddec3))))
(br 57
(br 91
(k 7 5 12 0x751f4bd07d498bd44c5427d225f8fab129c589061f5260fa931054fa9c5f864ad53eb1488d34493432462c153e728314a73298c829397ca7c9ca0a7c9367a14e415371f147848857cb14da2bc77b85570af7c96aa312664afcfa4044dc7c4f8a18fa4c26e3ea75ed54a6a4a2c52629c29df227e3f0513e1f64ab12d851c549e8da20b3d4fa9e5627abd24dd73f)
(k 8 5 14 0x1b55a5ab0c7c9c23ddde8fa6c3ddf6af23e1b55ea7125af85aa6e3e4955eb12326284ab842d5c29baf861992ad778b529c70a6e3e2d55e790c9508bd2c49f15e5f8c91eebd0bd3797eb14899e9a46423f0958c144a8af27d62c9928629ecb1162bf13e2fd92a1115405924144f91549a674d58c96f629c7096261a9e6f036a4d9270abc2a5ee242f717a24592933da7df64f48f8b147cde24e6f53af45fb25d77f08fa1c3e454af5d66f53857d7a70c7c8f91f58899ac51f709bd363e458b257e2a497256385f66f618649ec62cac185ee424bf58858c5501285929b4fd5c20c54c7caf7c8a90ceef6191512e6183abdd0eef22e254a08dadd49abdc23e43852b1502b4d6932027b36abc49afd922b462a4c7789356b0c4555ac918a19301314da45449ac4c556be53ea3))
(br 79
(k 8 5 14 0x8309ed64f711f4cd7a20a5ba6ac506324bd4ed129b0a97bbec6287b94d861b45496cd647c8334c185ee0bd84c963f054dd5c12b31a2464851d12c547e0aaf4d8d328e7da0cb6b716e14af96284860a64abd3622462be5a67b119454828a94d44890ed37ccf54e1193c96c90c1448b244666626c42aa67af95881594288536d867af962b2c3dc4cb160a4643dadd922730520a3142658b397c9767a0c37c99301192f71f2c5368bf26292b25baa3)
(br 94
(k 8 5 14 0x1a699133338b6a10486322c60a9937890c649520269a0aa543aec175121d6ef3d858cf4f707c9426720b57aac7c33a02272f730833a85120cbb0cfd62ef4381428961962f709987d1db0cce49596bb16282bbc3d84f358f9112a1aa8675dc7cde9b1a61ec8316a8ba2602243174144dcfca08416ae6f36c7d76b724e3859632cce08344b85761968713d4dade7e1ee5548727a6c9a9f2eb099b850537aee3ea71f21129b588385371fab99624221df3332ec5db2cde0fa29d7c0a66f4dc7d8634ce12d43e4aa2c5c26f3bcf6970b107d4d858c9506673789ca24835b870bdc4c93670ac45d9625392e414f72c537250b54b849d4f054c8b744ce4f6af)
(br 91
(k 7 5 11 0x23ea304cac5c2e52724e4a526c82aee3e326023842fd1f51b262a9511f9f91f2ec215364f728ef4143ed8a53be4c62250111f53977394a8e111280a4a3eca738672951c2a9041a464a47d2553be49b3d29a47d9211f9fb1470aedca3bcc904da9e7e5fbe4c60a74ca8c2bdf68310651d35527d157829c21371f53827aa53d86f61c1430e9a15f219eb85761ec82b84428a341be58a6d)
(k 8 5 14 0x24a9b8cb7469a4218d8a22a6312e5f84b9beaec53e88a89b34d4f251154d809e6d4d87b4b9bd8a18b1f53ce67a12ee91964cd014d897749344d84d9bdf626d7e7d58be4578349f29b14f53b2ca0aec3a67a0a79ccf5f2a513312f574d854a0c6e9574ce9a9b33899b74a6abc7ca6c4cce99e891a6a0d96b13785aa0c2bcf23ea6c25d5e6314e25d36951de314da18d2e4549ccf52aa50da3bca72bd1f6e8bb2d5219ea64f632c3956a3e44ab75629b27e07b2dcf432e7edd4aa9c1ecdabb43b84658cb4d9463bc36a8c1b546a70b2bdd0136abcf62243749eb10cb27a9c4dafc2247bcd4daa343b245490e518a529ca33d82a5467d1f33d4d8971768ca8c5e1b45292558ccc7ba8c254b65a94687778a915f4b83e9769770ccc2c52eb510e19d4e137055d9b4dec3)))))))
(br 117
(br 94
(br 57
(k 8 5 11 0xa90a2a9e4af922e53a4a29d6e3bc2c6872124a2dd255dce68e1125da4a07b50c9d4f397b8a73a42d5df391617c86796e24c957ca9e73279ec142843daed2225e4bd6ecf0f620aa139d6ebb0f69792f5483e4de9ba1ac68e29ab10f43dcb1678b154db66614d54c5c3dd361ce7c985533f8fc242651f23e9306d2c4f67f2be49dde48477c9df26f33d36143849274cb9d052a41be0aa15d80fed390865065909059cd1d129916a4e65e908b53e48904544a660a9b1214392125ec9848929fc1fd3293132bb82a856e2dc678cfabd4c2dd9f3f15248489142449fd6e2dd9f7b12a42512484e33519e132449273982c9d4f01)
(k 8 5 12 0xf924b3f14e7cce498a42054cf64aa77cc5c508994844cce55e48457c94b107b4bd259cbdc4c592cf4d9310fba1c84e92a65b85b9bcafae94392ce576484b6a6a1ed06bb13f3087b1fd6e93be43dc665b86f20e4f3953c1418d2a1ee29a65ac5cea95394725f1f404a39f6b112f4968e1ef3f8f984406a6414f714e871f26f30ce43e4dea94d8a91535f4d41ed5e2c4a1a84fe630e7b6a029283fa54ea835dc244856e2c55227b271262bca71df257b85964a6967ce60a26a9b324751621c8b173d1c4d9a71f25e829332dd13390e72c6667b8758faa61281))
(br 124
(k 8 5 11 0x143528a706552bee7305424575179094550e12b1064d7e12484ad3a62f3324a315250b1979f464962ad84c7c6492751a4217e90a643eb24da20b5d082a867e90a65330872de7e8f8aea0b3f92a9c20b5d9285bd752720b25538acd5e668f8ec04928b70852956f3912710640ce54a58bec4d96e938b7a28fb1bc49c9c23c833287d9066d40b14b3926b79ca9e0a16229d4b614cd450b1778a792d74748a792aa62f3d)
(k 8 5 12 0x11e998a508ca8c52afe7f1f7293f14e9314d539d429e9a4ce3eb1266a5242465ba06551c669a147750f3218ea65530105bac5354a86525e754d4525330ca8fa8e9ab154c249089ca32e513f518b153632ef808b139c2dd62b584b3c9e8a308549ac47b91758a5410e579d5ee4d54d58aa6120f73ec2441884afce62656e23d2624a570fe2b8c2734384ac9434d1e870ca49adcd73f29a27e9b8fbbe02c9121ae842563454868e9e85168f0919e0a73dcf56f390c9a28b784c5c8489951d6e50c16f657dce59f214a857c049c93962adca396a065aec6532b111958885909190a39e95b399293d2dc0b1b2d763240672a35ab3ddf05)))
(br 123
(br 97
(br 64
(k 7 5 11 0x1e5c2276d34f8ad26ce112e28cad4dc65ca34d391334d82da6cfb9fa5d7a15a2b5a68509b5694739778146ef43b4c9fa5c24287699ac13e7f90bed53110752a69a0cf88c841ed93355685ad0cd316a5689fa5d36cf5ec244d8fe15a5e909464929b67856bec2b6222a63b210e9a193954a32e54f87b17d69a6ddf15)
(k 8 5 13 0xa63f2a66f146e50874a8a3778793253e1bc43acebd39428abd508950cea151bbcf75b09f2f60a39456a7cfe06f5ec45c22422f613534fc888758a9215ea7d52fb05e91f54d4cde67aec8486b1c49b8284dc2501368a316a42a6c4492f4da7c2228564a72951155a94a22452a6d3e22a9cc052b3d13651a2a9a9f44e6222960a6d7791522ae10b5a6c45ca4042267f1109b1594c94aa6cfe221f6c9849b49c919649391c33f09b9c83f95e7f4d889f55246447d458cc14538954f87d9373f4b81fcda9f13f4dccd531104ddad3e504fb0fb4fdacbba987f10e4fa6ca6aa67f090fe4f87f8284fccc416b67f0e9059286d5144fda6778ef13f77a25371150ce57a65))
(br 93
(k 8 5 11 0x42449622295198a8874fc49d4c43a7a8f14f1554b849a8163434dbee4250d5711e295467d08f3ec4488a3a3a5632508f9f91980a65cacf11f37849c7c1f482ac4538775324a3e6f3389909927c7c958992a9bc49932af3d84ba12cf0a70de33ac51214f53136b14382a9bc4ad3244abcf7053288ab4c93039d0c3ba9829e0add09ed39fa1c3ecf2359090a149c643ecd4b6cf0fa36905488e2a9892c6491959bd1ebd)
(br 105
(k 8 5 11 0xef142928a1a09414fe3e2b6127b16b14292ab44ca128f24a25e3e8491e42512653da7c3be8e484afcfe3a5245ae8aef9787f49840a833f0b5a2833a2481a0bbd0e14d272b64990913f3fa64c2730c2909953e9b04849e874d92f16a1ee5e9b5e84da9cb523b2b2825aaf451aa62ae116a4be1208f54a9c456129335856c248f88f405324be1224c568930c35b509cc809015a861849953ebd10a23ebda089f80bbcf6c9)
(k 8 5 12 0x5749c897528854993982b84a182c55b434d8a115a85414a1c5526cf21267859cf73970cac42465678cf62850eab0923aa18734983ca94ad2233b11ea14db3e429f3944f5362aaa986f5390247c752642484a233f2122731527b119fa7d92a90a1a260a13c25d62cf112225529f1594489798c44a7d532128e18d2e0dea94ed1e58cb1aa4678a72a4c69740d26221628123d210284e64fa18a4ac6da7b11547949194a139a7c5644bd151258c143989f97adacf84909121a1c54338286f71199aa4358ce4264a25c58c266615f43384b6811c227d921429b84854c445888935c248892b214c88eb84a919e50a4f09b49cd26bd))))
(br 125
(br 138
(br 124
(k 8 5 11 0x29c9f15f2c56e4ee861969f13f5f999fc4f8c324cbd17b3349e7a1d44fd4e6330c47af432e661cd269f9085697b3f1433f8bd205269f27e54a3d629713655cfe1fc33a4d2a27c934cc7f9e957908a914a95152a71524aa4c2854a5b94f49c844989355e568bac51e2dc2b4d69f15249d26750c9568a79fc5d02af0837392715c549d456a871722e45c652921767ac94a8b750d7cfe2542de2e81578324c695093a19d452858c9dce61927499f4aa8c324e42ad4784aa4c9d95599c7449e821c493a059261ab53ea3)
(k 8 5 13 0x8f2a43e8754aaec4483fa8cbb95850c755357276848e50e69ca7d8a15e49d3f210a39cb956e0a323c47a96ae9cc742b432a0546256af0734a93d28547713a8ad8bc4552e700d6513fa5432858d5cdea924247c5d764848ba6c50e22a99fb0ca1857a6d3922e84ac426e228e8a19cc853e2d45b64220536790af408b723b4390ce52acf1265192a57c8112aa1cfe2e126a54cca4c74ad257092664a837450b9e7ea331ce552c904faa45ba3a5dd7e222a4a0c256249c57adc33d2f4323a1e622a99091732473943679638ba0ca1a669324e24d5297409092d4bb21233d3e4256290d0c2857614e24d3e9564c9cbd9115896590aa4e6bd))
(k 6 5 9 0x485773f0cf2ae49d3ef9628a9a3e8e1593a962c91115499f21125589253abe45494d1129b4a8971764ba3ca6c9c526daa958af66709))
(br 119
(k 7 5 11 0x23d2727e93b1470828d4a7d54833e7e292cf49e9a7d0f693af51e28c519fc09f58a8c4393e979eccc3f8529f4bd99a3df3150a98f843daca4b3e2a26c7c8f94793d658b10952d68f65942f951c5666c303ed04939214fb9d8a445218089f1462d53e5052f5e8a30a9ad9495ea24a49fd87111522e2549854a2948f2669561854cf428d0e18cfea53e82967a7f5ebe62ad3)
(br 93
(k 8 5 12 0xb714262c74519427d34c28552951063685bc863a2bcfa0e12ea0c4c8ea890ea4c9f54628ca391f51a654247c4c94358c9c4c8993eaa52ae51a614f1d0633eac44cb4d5228c5d12ab127a1b69a9972849cfa163278ca64911ba9529e1bcba4aa857b0126a45c47e82992cf4d3e8756e88cac428e9a99375522dca083e9259999d6251e42991629124e19ca70c6afa09276ea54278fe51d337493340642a15ec244c863534a52655226b59139a6a65ca1b493a33330d7212843fa3ed35e9353742665f9474d4caa46584192732e66b1147a1c853221c21cce7f29c31abd2a12a7f50af61265)
(k 8 5 15 0x1ee224e5338089a9535b848b707b70c5e2aa3093b3909212654f843986a7232465529f058aa612819f890ac42a499af4eb099388b84fc9c3f962a999c24938670ea2c4c67f1ba9f549190a90f27d7cd5d2747c5546cb0cb27a99b16424f4a7c86020b73da8414628d0e7d52a040fea518630e3a1968f3ea8c47865d84fe398409f5462773d42a9df2950a7478c32422148710f3f2da9e5614e1f54a8f65aa45088912a7f5b854c051ebd11d5c5f2484cb5388f2664863a56a9d520bd5a9ee029f8a897a9cbd17a27e0227cf9ad9ec0febd8ab2e12d3)))))))
(br 162
(br 64
(br 123
(br 94
(k 8 5 11 0x49d1ea712f95abc33c4ca1305978e113d1515e970dd4c8af13e4a733da6c49493579394f439a4f115389943ca0a4e92bec50e12dd4dbac1be5e5ab4c26da626d262bcadc4682213055888484d9fcef69c444c90939c14a1a221a6c98ac3c4656a455c3253dacc779c226c978dea77d88c9fc293193fa4da61433facc59a656a1631125ecf1551438493536496321fd6a770fe50d361c2955a8446eae153cfc47c4d4dacd2ec3)
(k 8 5 15 0x42449e32dd09b989392c5354a8990b5a185ad0d1941a4ae50a35abbe223be0a4961215b2125656a6c9e9155684dc467624e569f7db3c9f8ad3a8899589312556c65ca0a76ea1c4c9eda61d4369ba6114e2b4dd92cbc930dd4c8734564a7b59b8434e2a07d69a9ca34c92b4553e27c0ea6d53a1ed3778951ac29e5693282588a1cad262c46113d374c7153dc3d66c912ea085acf67e29cad3c850e77110ea83cd53e12f0f07b9d8a34d856a25c249633117289b09ba6c643fa1ec926a09a5709792c44fee1598892b4c90e64196b15b3b9cc44679c21a627d6a5716a832324667e7da684da931156c55dec3))
(br 117
(br 103
(k 8 5 12 0x4843250a48464cf49f171275ea562b490af48bc9e6226aad26abd137258f893b9c8b8a790ac48b8bd92b267b0f13d9c85bce6625944cad47791729d33568b15e9e69250450ccafb1622556e23c588e6a716ea377ad5122ba6d0e6ad1de8b93645c9fbbe3ea315abf0b7ae9deb18cc445688f21e56a6d6220cb52971f518429d53e2bca74cc4cadc4199258a6d7b090134f32714f4b568a19173fa6ca1c9e1e1d2951b43ed36bd5b8ad1de3ed362d5132f22e4ad36b124245e6229dde750b557962b7a38b503ca9dde571d23a57ab10e953a7e7b05)
(k 8 5 14 0x1debd1199fb9c938e7878893bc0752ba24ca0bd21a256ab71a60a47d54b9e222732709f9c9d2b7828399cf170fa4f90f43893d262f7d2721946595d0a126855bc15f33d06ec5d431928bcc61e2145e8893eaa43bd4e5e9e477ad6221ccbd32511106e93e60a12798856c5d92749f30520a8b96a988f9a7c44a98ad2f6fe1173eade9e18d2f95c268e22e465f25ec442f517a58bd54c2666b11318790f15e9ec5df2c50b51e5411272f152b1888dd1deb54942a563096487b152a31528bc244654e2a4b1728b10fa56a9c13d3aa0d46a98bc45cf1f))
(br 138
(br 125
(k 7 5 10 0x56a7d5e2a4ad9fc84738cf19e5bd8d5f17143ac9ba2be5615f4d8bb245794e428ea1613fd7cb722e50d92a309fafa2eaf2e8af24f1708f51b0c57adcfaf90a790893a549392741c852e233211192de427b24e8bb9d5ebd)
(k 8 5 12 0x13b258a90fa932da5c2b53e3845bc7d4ea324e4655a3e5193e85eb8451c654eaf13626e7e5264e15ea725c4b9347d7cbbc524fa45c998d6296a3778dd5bac5ce14958cec9b09514e793d9651dea1d65631724ee75e8a72b429eca2ddce2b4bd14eaf95ce493d059209b7792b170c94aa9c29d6e4d0b2539f5f30f11e2f45996a5eb843eaa52e4841f67ef913370c5d4607d7ca8dde15228ddf4915225e9683053af53377d04a18ad585521f5f224ca31c27b2873b14d2b592325ba9b8b82b47f4a87f47d2c3fa6dde5787b0c2b6922827d5b854b75c229d2b12b256a74dab59226c1c5373316a61d257a1d2afa9c57d864d14e619f5f212a9da9c29df24a934548934edf27d2922594988ab44baf5ce0875258607f61d257b111863ebe5ded3))
(br 135
(br 103
(k 7 5 13 0x242c525624c93a8e2ee725610a4c64f4d8b841a6d7ab10ad9a8c55394313284934909e536424c213597cac73af672504a317a5a8834c9312f45ed24f3179387d07f73af52f6526a4d4859f9110a3adcc62f331ca49e2e4ae5e24ea329dce24a9b3144a94e8515b8bc9d633d04daf61212d353844f5313ca6c9e17a9b1c23c87f5ecae721969ec5d0a424728ed6109b5ea7a4ccad2ec3)
(br 98
(k 5 5 6 0xa714e7d0a74ba4c9092f99b8490a4e5489315e7d7cac404f3ecf54e07953aa526d3)
(br 143
(k 7 5 9 0x25cad97eb71624bc1412f419f853ac49fa86930ad4d8a7779ecf2c91463256228c77d2c588b12da156e2764b0dd5896d52e7192538e7166b727a934287089b6495c49b9d52d326a445ca0e13dab5de445415e8accfe7658ca9426563bca0a135315284cae96c3)
(k 8 5 13 0x4444184daa623171922935b88c947c857888c94464a1ba51aa41e4c9578f90de5b4d9475b146938b83eabc1f62ea35ab2c88842adca93a91112a751361ed2b1712a8bb74afaf4fe10b171baa1cac4b952bd49b0c1ad5239c45e4e7b4ec54ac493b754616f05324325d2b107b28dde1ed6ee7a58b693c4b89751cfd1722f3b0ef9ccac92d2d864fd175b44c5921927d7caa4908c98bc9d963243ea22c320a136f9216c77910a192e765d3da6a70f988877a8c519352a592b30e14f6222cc28ebeefa5b0cd62a4e10ef45d46c34d93b2f53525e57d861fdcf3f45d9615f2a6233b0ef1fca3358b74b0bd83856a1d469b22245ca7cd492bbe961465eaa45ea5d36c3125778ad29b1715b3542873c5d119385b2223269a7d3743f89b24ceebd54b2d6333))))
(k 7 5 12 0x1463d9df110af7091116a97739270dee71355192728d6b0767b2c49856b864e8b8cb8cbec5e8dd25d862b44852ebd588b56788b8a5c5e3e67a8c9fa5c2a45bd2d4e12f4b58acc9f8fe4bd3f4b8a91fd6217b3314b2145ea5ceb3567b2dce0a99fa8c5e8c954cbc9993656c41632975eb3df70918a27e23eb356c4ba5ecb84a9c32d5232c9ec8622c573864a9c5058a93c45ded3)))))
(br 71
(br 94
(br 123
(k 8 5 11 0x38ac2a3c64a0a22e1075386322cb2182c9c142718ca4f1524e444266328ad064a49d09385ba0cf50c648299e8938a6c45622222ef1c22928988a1c88a4e5e4544656b0522a09eb5a48a177c44f6444849ec3aa852e454939262d677052861bdde27f4924eef9d877a2537114fb4c8ca8649e222228ca9d0e0e2a1678dd0e2a129cde24a992335319f2b24a8c8af7089b20e7167916821c32b222155054c8d384d0cf63750912e9928e828714d4494eee1879bd62bb)
(k 8 5 13 0x3e4c311765854b2c52552fb84ccc0cb4315f3fa5e1e41e8e21e979987795245e4e4c445d272799c3d96b120e39cb11197da5e12cf1274862e4fd3320b47848c344461cf5270e93a89958849bec58a65f2e514221c5b1066e9ac1ada67519e439968e374f94d51799c260e1b4a716da99118b8539956d22e284db117cdd498c9c1369e9071737893ac42c623173b893d253d1a7097ccce1ebb07b49d9650d491fda625cc334df249c5395297266c334dce0633d9fc3f8f949aa4a4893d24f24cddeb124ea7089a09171173869f412c853dcce2242f92927cac448c5d2b37aec57dde5043eb9cee1f4ef7cb4c448ef378e11a711a0b0e1e15eb74f4284af8c824c7541be4418a73da86af388f950c7cacb6193c85f715))
(br 124
(k 8 5 13 0xcb21230c69ade0ebb13e2930f45d2a5d8bb26d63330e1588c3065548976191775ac48a90f4165e21ec3222eb21ed3a4a9c8b95234d8609945e1e831322660ed322e7589969c156ebb4a831adc8ba7c878cb31ac427d4e3a449cde74bad630518618d6214eeb07375b4d3e7542cf454861c3d174292fae899c3c87a22a91d63acd337c9c619a63bc77a2230e1ed33aa167a03ab0e5a72c1c1a70796ccc309ca2858609b0f395323eca70a787b0c45cc387a648582887b4ce13acf5760eb27d427513e29d4214e4fa84eb3d629b43ed0f979d23aeba16eeb45c54c3c3be1f279e81e59618d4e992dd8a25451b0c699f62bcc334c8ab78a89b12b0f08aa8dce0f261979445df3d87b2ca7a2e0ef2cb24a9888c9154ef99bad627d)
(br 88
(k 8 5 12 0x25c297439e8c98a92f0f133136a0c5442a544555b6187bbc98a6643e22e50a99391522f338493f0eb27779310c96ec54958c914f0593cf43c9112233d3ebbc4b67a07990cf488bbcc93e8e14fc8a93398c5dbaa987b2c6798616e991ef0990822ab7419bb0f8b8e154867c1dcabb12a4455a4246484a99311779f4232a782b75ee13e7515b1199854cc498b243a92a74c14778b5a4895548c92f6a916a12a54b2486ef3ec467aeb)
(k 8 5 13 0x49ce52429ea7c32c93bad3e2846f72814e6d50baddecf1f61129eb3dd628450b9576b712b4f5760ef9cc3d861394acf43bdeead678e91d2bb0ef87b0c8ba4e748f713542863398a793bad3e27a53baddecf3ac143944ac85055d82a5770f1a65dc167a0d39ec3c9f0a151d6e43da672aed861a73d266222a93eb15ce0f7a6a0e6d1ee136399b5d69f0c316ebb838b788a559e991968398a5d9a630d0720ed39e8ef1861deb2dd8a893414828993ac842d4f615aa795b4c505262b63215a93133115db94ef7bb843ed1784861bbc45d96a987893c1449e2e25495b4dde54c3e7a0b75a85bcf62e2844a93549c3ca6e66ad4f85bad44d89f9ec45deeb678fb4aca085726d87173762a1270f1ec3d9c229da6ad1f42b656415359da7c2d53e2d43e93ea769bbdeec9))))
(br 94
(br 123
(k 8 5 14 0x3ac4bab44b8b129c34cb29b25e227d075ac4c6578eb978c314eeb778679ba933ba244b8ba257574bc5d829196ea6458827e12d33ec9a09b056ea442c458d7e2a09544b0c3ca6457a5f09828e10f73d0ef5a5124cd0c9e8c334cf34988814ebb93a2429d320f649a255f41132c38c9244f86f538fb09729d1229e32e115e53b262a2ec75ccc64a9ca09c2fb88830d9e970b353b242cc56a7c9a2cd2ad3849d42822453f197d8750ea4892b157084aa7c7918626d3f4913e6193f7da5c0ea913d915568912323cab44ca2a9b4fb4e23251431f63ed4e758492f57e2a0e26108959837d5c779754f5325653853a26421129b84cbc29c4dc24c29f0613891977b0e0a23227d5f48cfc93a543ed1293a9ca09a6619254d844a6c1eccea775bbe22a1)
(k 8 5 12 0x232938af5387f619a62434f24493a55771502cd2ec334e9606e754845b8c24654358a64589429126a1671f69a5577091270f64bd129b28653be62a618438c326d131569bbc2a65e4141ad2e9b6789999d435d9251c321465ca15e33d3f4306f26d3e50c4f9275b49df33d13f548a91bc3d89573abc48936cfab8cf27caf0dd9fd645dd7e87218abec98a421df3d7c8929ceb716ab1153afa833313e58854aeca773c7c27ca73a832cbc92b253614eb55bb3e1227c3be6226d132f24a90aec2929b97ccc4f8931368997c7c5096aaaaa6b692fb583f9dea719f2f14f5dbe4548cf5aa7eeb3d14e4f41bd12494dac62250cb716e16ef92567b5d89b136f958d1c448a1a7c509f26f418f913ecf1d27cac453df23e672a793cf60aeb))
(br 124
(br 62
(k 6 5 11 0xb312ea32dc5b9a624f177da4c3ee5e75890b0c77a2eb78a8b716eeb16f17037a84d3146ef618779756f159ea9c222a74c96ec505bace2a959338381ee2299d242649573a9dd6b1)
(k 8 5 12 0x22209f7da862ac50eba489b315de3ecd31365bbac778e769acd4e85097b9c29d3efb04fa9df6c91f6a18a877c5461c1da62ec50a9c77c5c53c15d6951068389f24e0f29fafbec3be2a39d4ed3136588b72228296e9f53bad0a1c218675c962f790d33a9e414eb175c152a4d2123ad179e90920e41e66751d68b895186d383cf576266eb45c4da6651d3317ebb72c1d6225f052133320a45e66950c320ab74290707554b0d2abb22e2bc5faed3326622ebf5db960e4bd3345cb692fa78a79ec15d6b126cb4979d641434d4227cb713e958b8b782bae7a15b8293475957828bf0a15bb960f2d10796ccc929d616eeb8885ba847392550a64a7986d3838eb82cf57641c1d5f65bc2488cf58a6d))
(br 88
(k 8 5 11 0x5b895549f4e50974a8b71327d59820d327d083494fab30bf124ce955dc2495a2e16ee733eb20fe61a54ba26a54b9c2a576b33e8bf569210de4ccbae14b492ab46e95a19e9b03aaa5ce95308b74caedcb0701e55b1172905186ad222e520a15b4361a5492212ad1f425f4912a829ed6672b0c4c97e7292abb3a82cd76bf1667d3764af716e29c64ab6ba14ea3a64c95484d65a752663ab252a1d429cb7429343aab456b943a9170ea8316ea73eaa49e96a16a8b8c99e9749229cbf324ea958884cc842fc8bab68e45e7a491433f9d4265ba568e94a86314ead3a93d5ba7e0aeb)
(br 100
(k 7 5 11 0x4449a9f7090a327c1f5364fbbdd6cf16645d2b4a9176e893c5c2fd5a24e9550a7c4f9baa97dc5429e5e4ac1f54e4d5ba7b598a72128a86182cac30cd53e0613db0c3e9a6619d711778e12133f02b6123ea543ea9cf64bc9f9fd86b304a9e55b618a09ec53b4ceb88bbceaf7)
(br 112
(k 7 5 9 0x1b532bb1864dbbd070ea51e32126ad0ad2664b175dbec59a0ed31321ed8a3ec59b0d5a09156b94662b49ec4497893728ad30d6707928c326459c6428c7dcbdca1e4a4c44b4c152b3d0c35989777ab4eaf70e74a8ea4e4ba2cc3aa55ef15)
(k 8 5 13 0x8ad343ad4ea114e2852a9312a1e5094f8eb12a931ca43cbc92cf0f25692a1de95248d31eeef50b0c4654249d2a14e1652a6d549210eb54cf53e4249509528dcabb1de15a794a8950a73cab53eeb678d30a373851a85cabb0cfa388929c549f67aeb5b9d44d9415d9d61fc5dc245d9f60fb1934def11618b71d6dd0eb54a544f4dd548d34a933b5a9c11f519d4fa23f1124309598598a09d4fb252423ea0dca41c699413ec2428454c7eca9ec452abb20e394729f622c57385a9b5070e788c5c7d9d6242fb14eeb3a85aa54da9f04a946e75d8751b4739f5d683b959e99089759091e444bbd5a4a8ef1df2f248538894d62eeb212106851d29575a7c20d4627d4d53bbcea17627aa777b4c4f95b1e5661b5420baa121248469c24ba75242934a89510a510449eddea113e1fd66779d55af7618eb08967bbd6f05))))))))
(br 169
(br 64
(br 123
(br 125
(k 8 5 11 0x4853913e7313ec315283870a540f6af81b2481afe729315e2727b4f83fab45794ee117a2bcbf70ccd262575d0838cc0c8c8a957af4578af2fd26e1be8cc5e92119e7f08370b9424d1170844de632bd17a628c5225c2254ff7dae8af15ea70a7a6a2429c4194e939e88344b8453b16060bd64a4c4867e49b0d52490e262a1230dca20d4d19ec511e24d5eab8af72b86062329f19e539434fa0c1fdc250d3ec31928c8bf1c2a7119649c2af2584aabcfe93ae89f13e83083abdc212baeabd92930de4853e475093fb0d5275)
(br 117
(k 6 5 8 0xa0cf45eb3c5192b27dba26a9f4a94967c244c96a0f6ef1de5ad254f111394a95e50d7a2548cbbd6a17add0ea5897a95849354244753f191399a9399eaf54f05)
(br 61
(k 8 5 12 0x24c84acc698a1c9d660ef4cb4e22bd0b38293f8190507d93d6ebee116a26612b18b519309a583faf45989f5ac145ec25a60a757a4c5a992a381817aef69ce434e722c45eb4e4f5b0bd5a89ca42a72d5670514647864ce54b1935b57c0c2bd7a50e9a28cc2063a6b2563090ed9c69919ae8d3938588bd69c9eb656439acc22566b58290516aab8a729d9c4f6ce4f444d063e14ec329dac98aba485d35b81869b0c318c258b24619192bc649fd660feb369af612490bda18efad90a42425612a5af4a08dd848efa58ef50418d5eb0c2672c9598a717b39192225c284d2d870f)
(k 8 5 11 0x1c27319c6495e3249f39cbc0c90e64252abd97acd0ed319e0c93ac265e2a454a7e0ec305a8ef32a6477924649d586212752129150490b0d9ea317e54a0e244cf3388f41d5e1de8708781b84bf69887b24b5b84878c920ee157a4d662d4b399c53d5c368fe2d59f091920f349548a7708a984c3d874b021a3c93152a32129f6490f2d48e89cc861ea77091f2bc731394f8ea10931cd61ec90b54a94b4e60ae123e8790958869a7c43c3d9247caf7092d672b))))
(br 117
(br 103
(k 8 5 13 0x10555e073109ac0c9aa9ebb191f674c84a48bd17ac99ac24037a6ce6322f6624e49cc85f632429ab153ad612b726a17b799ca864e51716b09a4c3c8c919ae89a9f44d8e79aaf61226b3f232ad2f6732512181931143acc8416aef92ce60a17b2516d495925aade134702d54e2fd3e7317a14d929381864ab429d7a27c65ac5933516221c8bac5929b84ccc908c527321819171d2a708574a7325878928a7628579bcfb3fce60b3d)
(k 8 5 13 0x44953210b50e6dd44cfc1b56b39054cfe22446ba3a454c46421deb51df059caf41bb214fd1788854c445ece61ee722e3bc8b9f65760a9b0f24e61e4e60ad3528d343c24e1e8745d6ef90de5a92715293c762210ed37c9114948cbec5ea234f73ccc1f642c46421059fbec254dd9089b16edd9f93fa6c5cfe23c950fe5303cc464220af99fbec879f5260a99fc44415f23e6235d0f98b8753e4850f2a988c854e16a5b53164c244fc5d64f492be22bd1d214993b74938e6b588c5ca191d988f99ec168e40c2b66b090639e93d64be44c6134d14d57a122ba93c45ce52464cf5f31708bd7c739fcef538126226f3ed3619d5ebd99ac48c8a78791723aae8589be068bccc6594129e1e39e2f3d7c8538cb9c9b429e7a2875d90a73471f29eac60ac5))
(br 129
(br 103
(k 8 5 11 0x2d48383f2b4ce3155e93119929254fc3e97e64cd4e229c4647da6bbe3e4145ab867aa321e43cce1332130e0e4248498ce1263274848481f6f2e187a4b3951d6c90890a9dc24fc9f11eb10d2e115e26719484eac52dd064e482a7a19e7e1ac67266729112a5fccc19c3cabe0f2149bec21c6290e6327a939ad4e245254f81d90558a3c378a61c279122c935a9cce0fab107924c842458ab50c21f44a87d4891d62830b15a93d2127d4898d5e0ad64cd43c95b312729a9398cc942b535939411923ecd6ba496735b021d5a676483e8ad64a1ca60a66d1f507332725acf546cb)
(br 98
(k 6 5 10 0x4cc99a3c0f2af27b0790c5c3c8735ba645a83ed5e8784faba0cb59086d14a7b09ca9d5e933cb845896a16b19a69311371fab857a1e9310f9ebe67305)
(br 88
(k 7 5 11 0x242a90a99085aadca98bb0d052b68b826aa4f282be45e8fb13d41d229b8b9190f94da44fa123191f66f09382a7ce627b174145ac1d5f470a33e451bbc87946a9a585aadc56a2e465270507149af4f61cc5055f0f192328ad8286f5ea443e4f2648af8ba0aa34dc7c8ca9a1368f8b91d2fe3aa133545c98aea52e134d648cb11ec308f4d98c1f5362326765a1caea7a46597177c86721e65c5d7b33)
(k 8 5 13 0x13ec309f61a8c4f8955b8c92dd467b11954941879173256e9b17e54907578c937464aa54617a74aa457b8469d76b627c708f2212bd1f506af3d93f43c548b79f9cc495923c96e17a35b24708d70f83abd369321e43cc3518e10a332586efa584f94c1e50e2bd921c26b3bd86a34d93f7d83799caf6595d15261a8c549c26197bab88cb0d474b1c22830f20a5e9b5171f2732996e30c21d5ac951a6c8496a878a0c3d1243c4d5370521ee93084db24c3519ee3e21e9b1ec90a7243cb78bb0c9cc144d83ea0ae9698fb136d36187b3ed6ef91ba0959cc15224e4a7a7edd5183eba4af909395ab867aa7))))
(br 135
(k 8 5 12 0x4e49c8a9b1cac28dce10e7f2a592272c91cea31fd6f4b0852831da588b94ea990ac451897aa421d523fd2d9228c84d2d6210ea34dccc999f247696504648a6d056f4b24aa984c7c54921a58bd28c6e92a7f4988ba6cf91df4b12b54c843269612a793f83ca5547395387f0a390a6c5aa9a26d7b39051c85373d6789a9119ed8c4d6c72b1f25945bd06134b1f23e6123e50954a8e3e2a4afbbc57ddea71c22735f77a8c4e64a599fc2a4c951a6e66c325e24d4628d364845b873a8e673912690882e048285dc5de6732b06f9c854b0d469b9e8254d6b7212932a63e17e6b08294e4f37a6c3e9262593935b9d8ad3)
(k 7 5 10 0x2a5de99c444989ccd5465a85496b3316aaf62b2c9f95b6284f47542b14978af65c6666fb18615333499274cc30d7ab55889aab5172f465ad59e1f2a314647e96b3117479622a4fe2b447af42bb278ba8d9ecb73939162a927e2f47c97a9b0bd58aa666af7dc245b9925057a5053323c65a1d8a097a9d8a2a454b159632e4f1115a297418fc25ce16a82b15ded3)))))
(br 123
(k 8 5 13 0x1f6dd13521275758488833ac65f69f0b52ba9894e7b75bbc6ea129508710f0f699095182b612eb0256730569cac29cad42656a14f93f21c28e1287cac43887d3450a1e122024943d32eb2224cbed520c265139309b4889f415a6150a7c1cd2b1ed3ed377b24518e514e40dbb3f43d7640c54cac728834caec2a67e2a4fe48453cfc92484a094f3f3abed2629c3c9ca4fe06fb34c4191172aecf6e10931431d24eb524f0515a9ac25d62829315ae10738ca7c909214e60a24dc2957d8a12b4509326d13280b944c87dac4e2955db3c15e6d6e94b384f627e908aec46671928ee1053a8e7970c0c232c9248a750aa5f62444f07584cada64ac2644ac468f4313f202993689987a4c29cca26482a1ea73ca1c80859632a138b3c50840d018ea84e2202abd0d05879bd76bd)
(br 93
(br 94
(k 8 5 12 0x48519037c168e09358a6c1bd62a999c24588e25b891484576821b4a998d5c1e6424c4dae92bab291d98ce68e1b448a5448ac455e6a9cc860226233df630d1712acf5099c1423e55279908a17482637f8bb74abbed626f0fb7c9ae66244aea9f2122e1ac8ba6e6626cd31a650ce4e990dd499a43419ec0c1f2749b4749629b4989634c7915a2aac4e9379110ca2c4e226b2136b0c49e724d4d3929752c68705808379a73329f730a14d9a6c30fe0df112ad067b0f)
(br 135
(k 7 5 10 0xf91f2374a4a0b2d2427cd0c7ccd52ac318612b0596882c5cc36eac48e95a4d456be47c9a69561ccc2853234c775489509934d2a497c84cc8420d522fd2af9137055892116f3914253be458a6a106b10c21b542990ca50be56e50d05286f969a55873d)
(k 8 5 14 0x499fc5fbe425622132958093d6eadc22f054ab3c25449ccdf237490c5d6e45d9e15a67ccc7c9322a44cbe5623e60b478493f27f472671972bec909361232596843a145fa563a2666f56890c653d8292d4748ec044ca7e8bcf56e484fb146509210a2484f2dd58c74509331429b56be50511d6eb945084fe3aa15b899405a69513653c4dc5df21a6511a6750a250a663a829b58611d809b45888ea8532950ad3b905264db1912a1a5422556271036a55322544aa0d62b7679415253110e2c4f245d4f54c847d8433ea446e8ea30c61d5e424e47d93331828c3749b46e9174187d488a91bb399083c9a6cb15283272dd36cf5c303)))
(br 153
(br 94
(k 6 5 9 0x3be06c334c499623f8ef1de2a61e87698f9112870731be2e45d6ab181a6c37884b9cfe39da6cb0c94991915f37ac458b3e06fb)
(k 8 5 14 0x9923acb06d18a9b75a8431bec3599621c439bc63087d7e7a6d62b4c5f8cb8b8bf45d3e3ac51b2d177c8cb3ac88d3465c5d4a24e5f8a95391762bacfb24e3e4ef0f9309b4d63fb2d32e71521321e821c7a6b9aaa419443aa4d6f903ed750eef75887ad44a89535aa5a63bc152a31fe12cb12afb53b2423a995a90329aef5287f22e0f5039a8b53e5dea36583e9a48e91764ad4818fe45d46a54d8afbbc8195f77a5481b2d4ec314640c4ac3d191baef61815cdd8190f0ca5ac0cb2c34d87d1fc1e46b3b8ce7cc0d963942fe4e2a6134d45c4d612222a93bc923bceac925a8b8cb1de56c5d92f9758f91092aef9afaa47c91d4cc65f6b102d547036588cac44955a4851958afc9332c5887315ab14fc25d615b1925424d7e24a7358c0df6cf))
(br 128
(br 117
(k 8 5 12 0x24a6d27265528dd425624245fa65ce2a454b742a4995f87b4a9351d5b9fc5491d39d055281b552c9848794c8a51bc2a47ac9152294a36713279212b11189b2841eb244a93eb11421aca2b73d89ca129f099738474d69564aa412ab79f8a33e83eadd32f969a4c778958290f485ce13c439f43bc9ec760a4951d35a544c86f126a1529b5f2a7053bbe0a848c909cad5df0516b3d26853d344e632a50b577b24146a1146b507539a9dde1a4358e6a714eb54fc14da3bc4994658d75093e85096a4664a55e4f0314e14303929255aa7e3acf)
(k 8 5 13 0x29c3494e5aa8c51be48187f0ea2069553871529b61e8c90326a9ec3ddec305abbd8616aef425920cb395eb4c5a8538ef1ac9ec3818a11ac77d2da67b1ca3949caf61e24ef9050d2d26bd17a485530f02f56b054b68eef69843a4c49a6224cbfd1e3ac3107a393920f0f1a67d14a6d142bd49be6069b0cf518b516abd16b2d698b11d43e8a96494b72a8c2a5f24b454c2592242f9242a92d5321fc6b5eb4dce14e5186b5ab0ca39a6f901b54ab551b3e06cb))
(br 158
(k 8 5 12 0x2433f41c6592b82883b9d8ad327e90874ac4509de3a6425767ea77c824df35d1f20cafb45d53211f24755239e721a650be67ea7888b116253be419eb5649d21a6a77ccb44a82d64acf778a77cce60aeb121a59d612a5ed2c319526e882c5d2aeb498d31069362837ce44851d4a97b4b03798e72325523e4951f285192a935b4c4e5f24e49cbe52a0f949adcb154bad4f0f20e9f89b9685a9f661c1e422d52109b90c1c20ccb5aba68e2a41f5f29b28c749f2eb0dd4d835abdf7214984186b65be43686d5ab858a43ca91f61f6a134e3ac31d228cd32f673052ba242fb196bd548eb3ed6e10f4ca0b396286d2426369be47d8f94a93f12acb5187d19739908fb1ed6ae15393f1866714e5aa8c2c43aa9c5399dc2fb2424c539162b551b2c8ea4259c3160b3f9cbad9f03)
(k 8 5 13 0x32e12a32428b8a724eb524a0a350ce4daef064ce5de4853993a560a84bac3be4a132bf9aa7e4c42fe634d1625fadc2657e294995ac95d616b2509ca9e0a670951f5062956aa36582f69eab9d5392ddf70315e41c48622e7698931061270570bec16a6d708539ac9b1a6cb908ef12d9c9b457b2e0ac525a11d98dfc5fdc349389de41dba157a0c6441e3a96cc696233411533121298c1df620add1f27b65ac60747)))))))
(br 94
(br 138
(k 8 5 13 0x578f98ca434b27a233330fb3d58925285269b1de2d5364b8b5093709de3be7a7b0fa4ba6e06c30930a12c9fc294f65b933378a56196a6ba5901206931de7f4db4c709524645496b273f8751fda6153332d4d312a5a9fdde1d4b11a677cf42d6720ea59106718cb3e06cb14f4fd6208c9e47d54c842c6664e6437f258a1106b12dd9e1872115226d43172673f9e91d2441f5365051d50b3deebb03caa67e1962dd0c5ece24da4f332f605b359c41d4e2cf9f8831f2bb12599c0f0719588835241ee324659f3f09104fc0df271a78911c67e2ee4ecb15e678f924f1d5dd0e422b255e83491623ad0deefb)
(br 123
(k 8 5 11 0x24a4967b0523227f1982ac42c521829051d5429309fa42dd9e871679212422a67671054d763325588a1c9c2a6133f232848a0d1e064147b1625b9fda40e2738c9090eb1964ccc9f88c9c6862067167c8526fb202294f616aef0b582a1c82a027b4d9053f90315b050a13693b37a7d262946f27cead327e2c51d81855eca9e8999adfc34cf61018ca65633f82892c744a88c9d4e2a112e7484c9541e63b5d8c8fb90ac59ebb)
(br 129
(br 128
(k 7 5 10 0x1534b0a94f87124e997cc84a69479094b0b631d3ebab12321a4991278cac490d1c9a9338cb0e2edd09e9ac43926194d69913e957cb4c09e995326b1763aac469a55f22543189126632b167a5c4ce32232993589ed64a78b89dc644bb2d9eb5)
(br 158
(k 8 5 13 0x11751d3f117548a113e7cda64e45e421c2af28e5bbf9393e67e931dec3070d1c2d4c727bf85b9fb2c47461898b2df63a60b691963746eaa697212a848532385f2cbae8ef262e122e45e42993a56ab124e3ed6e778791d43bcf2956586596e99908b724e3eb2e72cf282575620cfa0da539488a120c20cce931ba539bc494fa9b998651d46e96e30da7479084d96e1960a69a642a855414cf8e8d361a84da48492be44cc494826d1f6bf1d0dd2aac552bb)
(k 7 5 11 0x5b8f32124e1969990ac430eae30c61d5e423ec908c6972b21b5d253c5bcc642bb3a85a94183c743a88b93c5aa0e76506bb191175a8931531db4cc45953b8c8cb93c8563470cb939f6264dd3ed7630cfb0cecb1f627d96cf09514248c84e2bb3a94f0b5576337f0a6ad6d2534aec664f1724e197279087130c38aec338794947541b2e32cf0b614f90a4f5d41be56333)))
(k 7 5 9 0x4aa6427b0c3e96f2716a152bba78751adce1269b0995baec3e4d6ef0b535b9e4f011277d8dd3a48bccd761f620d7649cbbb2b3c49df649d9e49caf3ed77333a8c319e61aec3f854d2da649c53c84a91fc1fe42d365b9e0309))))
(br 124
(br 138
(k 8 5 11 0x589864f6067da14950a7548fb4f8a34a9e46586f588bb21d4e6189f186d308543ade061331474b69a1dce16231a1413e51a864e757d8f424d460a74bb0cd33d8e130c4989fafd63034d8d312e11da5a8dc21469309ea569b9c50eaa5044994a24e87171a6759ec3d961863197ea5186b713d4fe4251a9c17ea352a4c51d279e85386324d463fcf67e1375f99ac5f67d1361471924a9b588878fe7b0fe50a6d8621ec35d9575043e851b0eeb3f27e58ccc279193189f54a9df6ad)
(br 158
(k 8 5 13 0x32e6630c34cf258976994a9542ee0631481d2e662a4bb7d8b72ed8624eeb28f0305161c3d4e8524e4860e4cc9294e8512535a5453c15d64cc7d8fb30c9e69890d1d4e85176998d36194753a560640c69a54498d337b2c5d6aaa7176286bb69b0e1e3d13e3bd0f618af27d0a19426e2e9cb0c4164aeb528eb1de65c8450907698d34fccd8a0d34ab0c34d0a242c32063f942994aadd7612718a4f96e1a650a4ebb3f828ef27eb72423beba93a962eeb03a67eb7758d34e4a9658b75dc3c5d9271f632eff4718a3ae0b3f4f85d9d73f5bc0d4e6d12628e6626c32a8cb7618b78195d758a91d6b7698b728c8b89981a0c2669c92e45cdaa587a06cb628a59272107b9090ac312a43d86a38c351e422febb031f68b88b8a932b2e4240917aebad623ac5564317061d1c65b4efe9fc0c4e5d630d170a94bda44c9873965c3d4e7d)
(k 8 5 12 0x41d27177092422bd2620a6d1d42dd86958e8a92555a126576af0529e6596f21628ad4752158c0c414c9428bb1320f52ae71cf2709514a6d106a793bac2ff21a783ca5458a14a78d3618f414e61da52a6d9dc0e3a163030a72dda641c9ac0d872113293a0e0b790a64b18188329eb727e8728c2664e9f8831954f31ac5d75d3ec045392118a31a0d622a4a708b99642194a78cac5d614eeb13707698bf9469f106648a53250eeb1d62ed2f83b4cda0cb4f834d32772ff3b75c045894229ebb0a362a7c32df60fb19bf84ca0e9eb1ab87d997471865d9974f53c0c34cb1bac3e3a43c819197d90f5d9d440eae2eceb539dec523a8188bb247794e7975ac55b33)))
(br 129
(br 112
(k 8 5 10 0x23aa72b44891d36aec82b141263ed763212aad988cb1975d16a4ca54216aea98eac419e7d8e8ad1c4951f66d15a2bcda4ed4151d74ea2543292a0eb19aeb747dab42d59e838a38a2dd8c9f562f70a34a92d13f30d2aa311d5386525562b56e8cb2a44a95212a79519490f3395ac74fa2bc9918ab5176177277d851b3d6b1d1465db0cdb3d15228c61a04748499e67a95162a93e81d4ef5d204146c39ea5458aa5bb15)
(br 103
(k 8 5 11 0x142a74d44c8a4bae4eb514626596c50ea29c63a4a720e63b142594c8999a96e950a38c8950e6b74c899132958e8790ef19589f4519492bb190a7629a63a233651d6ef13e77b160a3bd491d6318811028285e4a1e49f538eb30ddf1958ab406b5fa7e3216f0913f1916e50cd53214f3d15a6927a1d5f61e4a365a7c4f5dec3829394643c828c947da9e32750cb318a15b9a45a90132eae539014d632142a75ba663a6d)
(k 8 5 13 0x9b2ec7d8fb49c74176999c9d33d13215b472664252c265bb3f0ad90abb478c8a74f5d2b10b516ea70b736aed3215a8c9e4909339a9218cb742fe9b8c8e699ad56221f390f215b4f8ca9c8093d404f2124aea02a38c9d42dc5bd1e7a13d69a557609528e4f4f26d69a9c32e8eb52de02990266435f15a814d84cad56e25c4bad54712e133335a85ad768e778cac63a14e87d2c52dde1ba4ad7d77390a736ba60ac3)))
(br 119
(k 8 5 12 0x2d59e29b5d45d926d12d16a2d65b0109f538b556bdc0af9ad2b2d80b0da615e6d262b50a513eb536c0453a02b71194ca7a56ac429b194e56a14f3db293940429e733d4f8b522e92d955acf75c141ced39e8e7197336286e9a6c97b828e66e70cb9994ec919629cf66d809212b5621924a808cae671ecdb4b242b109ab741b696c93593158ccc20a22ea52d5933d1465ace4db0161c3c30d5a0ad15b4987b0d62255c315)
(br 139
(k 7 5 13 0x2ecc9196e725a7492129693314a5a9dce2a43ea4ca090254a9d92264c980898ac5353144c49358935294b6102b125aa551aa49a8a3548a916254a04968a754a8d26c99983d94351d2c486962dd4e4d66681618b10839ab0ca95dc3c49d2156854ac54b262c915f485624fd92fb25a1b5d3059e8cf32666eb1964f44ab0e1e375657d85764ee709587b0c5495afb5284a8cb54b75c315)
(k 8 5 14 0x49c678c96e9331923252b5d8e874a9c9299f0182bac4c99229c36a660a29c476770169bdc9393b7b91d0a764b4dce1925db4e0e4cc75bdc97c0412f015382c47d3bb2e66e73861e1ac3ae9af71eefb24a495d6142eb7bc24979659e9ee53465b7421e5e6d25e0225d630f058a9c539767d14e3ebde2ae19faa44c8a1d9d15878d34f8c50d353887498699f4c540c743b88ec04659de667da941d67d8ea644ec9912653c9953c3d96455f6b1115115878a329da6758e8c31870129d4a07d07993bae031d4c93b0999eb2c9ebad629505a9263ac041d5a6c520e3d8e83a962a323a58badba9f738b13147dad4475ee464a1759b4758eb53ab4758eb368f78aa0e95678c319e7b9d45386ec3d864cc04b11f60f24cc05d63ec4fc6ed0df6b17ba7e0b21))))))))))))
(br 139
(br 129
(br 106
(br 93
(br 95
(k 7 5 11 0x12712a41ac44ea1c2551e21295318459944951e6d125ae90a45906634c8184ca99061a0a543bac411e77a0a750f35099b4941a486d26449686877ca941f6a64f50626e4e26aa7a44a78da27a0ed63f52114a49492d3d32650874e9254c88b9a8f952d0441a1249521a9a46860f99e9259a84d5fa9da7c9d1e6f)
(br 55
(k 8 5 10 0x26454d0e9d51d0f083a1936548525fa5494370a1d3add16e2168e4d431a4a23e6655878a0949b5cb4a8a4a96c65f64953325b5d26692cd499a5a2ce96cce321d42a6a63ad0e43476eac454d4f56c2a50f7d418f915e549e4aa041a46d72d24af97d83849a106fd2c9129d122244f222d129b0bd90aa5bb3d02ec25061dc5bc9462a0ca1a6f0910e4ddd71912d84a32894e93d13d3db848cc94929c28f2324f52d2429d70a0c134b25e8da894c8479434de4226f1936a7445879268da1b5c299093d0c4953d5edf6a616f27286af31a442468645847cdc835ba253705)
(k 8 5 12 0x13254cb41c49e8a9a7a565a0ef3d92be42a51e0db5192c64112cf5189b4dc9519e2a51efba3867bed4a7912a2540619ba4e9d4788f579ec8f8ba87a389bd1d5d08b4393380cf41473bd853a21d53219ab74968ddae92d4268e4b4a52329b95d96add464d43e56e550264b2cf9682969e63495f2fb087449411ed3a26c2ac04badd9e8a7cd42156e0eefd16e33e76bd09e579ee8f192ba23c2795e7ba3b76420da9d0da57b1470b3c9e83dabe8613d96b86d65d10a14659425224952d15e4d24a519849ba3f094a836c3c25546cf44ade0a83)))
(br 103
(br 81
(k 7 5 11 0x24452a2c96a2440a544ac142787d48881478952044f9025b9d84ccd4b70f21e53f7323a2dcdb050d2268c68145afc96a028c83da556e4644ca327b9aa84466663f43d916e1968910ea30a54488d28b5b8e1283192864cd754a2028907d4c88b84afc4ca84908992951636c666a24a276430f21270c14386764d4f614abacec90d04a89eefa11c551b69a276a5ccc2745bd9677217ec650283)
(k 8 5 11 0xce4948f82a7490a4a4aa84465f69f0f22dd42af1197d8895b9cc295f62841e5fafb47b0c9691250d1992892a555e4949f1257ca55f620a7104ab861eaf1867da94f24042be4ef906f93a6a6315ec510130e4282c65424247ea4220af9425221d47e9f4485f284a4683651fa49471489cc4d53ea15fa2c4656214295338a520b191b4fd4f87b20a9a9fa8c9747e90514ab5ac6329f7592d21e1fafb4fcf48790f5ba54628b78789acec13d4a4e8af5ea0633212fc424e12de5a27cb71422f53b1992c151683))
(br 88
(br 61
(k 7 5 10 0x2931d059cd5bb0120a7d8b31329b6ecf42dcde28df624e6f2bd2126b016e89913d9396f0187d6ca189b13b794c8b32b7434dc5ba4283849f6244479361672713e9b3cc85ba2cca50bd4d6c32125a59b1e33470ee639d64d4528fc8ea05464646f1194dd1c4655e484deb78289f2cdbb1f)
(k 8 5 13 0x1414192120d3f3b1338ca6a21ee1528a96496e174a523283081878891069f64cce76a3147232c74f88f51d6e2953d51bec193475b84fb7454a550e2336b0deb716e374ca4aa7c99a3ce64f444c7d462a4af1522a54687121549338ca7c87861232a94fcec4f8af192aea7e666341bac3ecc98389d17e44cf56e3743256e91192a3928299c48ca5a1e54a6499448c941e49e494bf5284fa947d64a1c649218f921929bc7d8912bd925f9212fc92a5a51b263eb7a98bf1028f04496e7e5fa1c20e8e205220ee6524a710ee9127e4cc8a792da7e7640481324fb09dcf5ba28d4a3ecdd40992474a4c044edba408bf52cf706571462dc6f8289dcd5016e8b710757c857f5b17ea88bf5291d23b7517f3b06f5797f6764cccc69b))
(br 98
(k 8 5 11 0x27eb7142af050a0a3c9ec51d3d3d9755e27df68315e14b0f2e8f92325d1192ea7d4215c878f9509748cb84f24dc48a7ca38919babe0a245350914fadc5bc144fccd7e8b13b3d87ea949e13e8311f3727a8c975422bc106678f8a1579ec448ba7d9bcf211f370f63ac9bc84bab78290121213301b0850cd51f27e0c27e420b79ec85f2849944c93580a12915fa6c2264e20c8ca253e1ec790f683083a49215fd754a46441afc265193da866a17ea5036a2d7e9f9983b87d17e6d4dadc909f24d532122b782817d6f05509ee3ea3)
(br 128
(k 8 5 11 0xba5ba7cb73b04ee4319a390f5b9ec598a6c65426489da856ec306f12a712cc41a7a9f6e9922dc9927d868b14210622d33196496ea326a7c826d4a1667b3bc84295353da8e3229f2126f3d10e21ea319509ba26c4dc7c4f86f2dd161bd1f4da457e9d1ba13a9b06f508f226a6f648a1cd61eb3a5969116dd16f0f9e93526a4d45bdd507190b78c9199ac3c27ea24ec9e0db5513b22cdb1d536321fb0f9ab254689)
(k 8 5 12 0x12ab311931d667b0284a943a7a8325566eb0b74192a2dcc926ea1a9a7a2129182a6c2de5a25ab7849355049a9ec50a9675cde32a305bd0566424a13f519518950b36ea7c50a8dd61c22cc9fa6a2966ea38ca0c7092add1f228d378ca84f60fd52c849aa8c16f5537c149b90e4dc8ccd49e13cdea106f4b54a8c837d0431ef72525afd3618e4ed3ea30aad4e42bd13b2450f0f11e9a896be519439552544da1cdea121254b744f94621c9f28238a0516294874dafe669d))))))
(br 78
(br 95
(br 124
(k 8 5 11 0x9299e12792e0480a3f194fa8c22ca5a7ea367874a824fca37da7c928fb51927909cd268f2421950f14637d064e2432524a558c89b09f1958aec519197d91f14a8323ca31221258fa056e734d94123f194744990ea7c84a0a3228eb25754a2827120319232a1a832790c95762824fe0a9320424d46c50a24b49a232a0c94495224d40add1753106029196869b52847a8d3e46438a948a91562cec2ea6d26c716e29492adc50cc552ced264548f92149d74465221b56e504a0a336552c95360c551cfc8f1151cc4f27e7e47add1737)
(k 8 5 12 0x3ec3b8de48459d4632bb11f8c88fa05d29b1d2628e94963e1629326c24d1f4fa2e6eb708b5b93f4085dd6c56e4f254c88eadcfd22a2ed6349125479769990a122a217733a09414d522296ad7ed244ee4ea593fa8c9632504b5314b72ec96d24a0a5a9923e479fa5b8fd5d89116e295fb4105da94e222d6ea79a69216e4c63a8b2ed33212a2295fa20a914195115afda4824df69f1219d858aed236592c66a6cf))
(br 130
(br 116
(k 7 5 10 0x2c27b26c3e42ccde9f36adc26cde22c529029f41b8452870a4c428e163a4ab326cde0639bc937cb850624ecb08fb0a6c2558e1ed662a32d09593acdd64d9bc14ae11d6499c53e16acb478913ac9b37a0e8eb1122408832952631c2966e2c4a58c84fcdd6ea33d84faf427d7a7116a2d54ee109f5aadd16295371f)
(br 146
(k 7 5 10 0x2948788f3db3c5d9218f91e23d0e4f48f47d869b037a431f5ba64b289f14aa38f8639bc9f1762ecb29c506cf9388f1bc39cb4ac9212c6864fce71f4d853a7ccf17647ce6a11764894193a866f5bbe4478bd13790ac4de2bb430a12ee146b1b5aa6839f8b1a1d459f19)
(k 8 5 12 0x27c1a53ec5040a8c40c2506cf1321478ca0d9ebb27a12790a6433cb19092119eb525c668e1624cd1c4f532839aa3c4659e6e88490998a6b5b3767e13632cb593ac427dba9304d5461ed6b1965b3d1e0873290f4cb84195364cac449a421ecb784a5433c43d327b41b2c8c962dd5d8a0c9c4c44dcf67f091195064e3e47ca6e3f5d0aebe54a5f47cc9d9e20c1f35b1bd9f27a3a3f2117627d0f27f1f418bb47c5dc3cde176bd27c1237d98d1c4f89f45a94528b14f844a0d766f32d46a61f68f0f95287b5b93f4f84f93e8e4fc465c24fa4526c511603dd749e8fa386917a9fc66a2bb1164d887232589bd76177192d4c22943d8835297c419169f51c7e6f43)))
(br 124
(k 8 5 13 0x4745dc545da1c47977210ba8a855909945d845536a540d042962a1365d26ee196ba42953618576a5852d758ed444f92263d75624cd3b1025283da06b29f5188b14645a3c5f66ea509380aee422ecb1102a305d9bc4756293aec064a23c9113629ca587a7e2f47347ccc4dd4a2c4a5429371d73f4fc7dd3191510caa38c8a8947198e89312a2544fa0d268f2b640a94ad95abb9082a716a0c845488f5b9513798f2d8384f0b761a3c2c6be6f1629f13e5b9621365bd044d96e914a84d96e6551c54908bb2c632cf92bec9e88ca9e7e26d0f21e496324f24e955d8871d2254e910ea9a38932ecab4f0de3a536734787daa44789ba5847c6527256190f49d1923c8790f499214b64e952324988cd0cbaa36793d4b48f90fa1aec4990f3d8879ed763a48747dec41ce91074893e7e1d68722ae9479cd6ea1)
(br 112
(br 110
(k 7 5 11 0x51d07065cd5128ca7c4f94e23d1554a544fc205976f13e40937377e88913eb2aa62a41c8c9d47b083d2ea68b8f89e9b411359968accdc6719654c419873d47dbe42fd0aecd4f643d161a553435da1c456ca153654990f49c45552bb2762a61e3acdc4dc1cde2ecb31bc90a0f3b43e6ab1)
(br 90
(k 7 5 10 0x4fcbacc44ceab210879895590c1c1767a26c1f51643d373343853902cf1033351bf45186d22d1e28d662c48b2cc1dcba40a8d0699146136b12bb21a388b26e664dd218fc645387716e958aa661ec3da2a9f5989d96c296670f27f1f21e6f12da4a3d360bb2d4c49090f98c5414aa3878df3325a4b55b9889f56c7d16e9)
(k 8 5 11 0x33d410bd3d87b43aec4092a2ec5d88151ccd0efd13351898dd52140896a82a345a644d94348576127154a962a9141aa8932d6b109358aa65a14698df4518ee408ca969ec47ac62ae9040dd54b678bb43832a656251c6397b3352c2948151867d2465998b18fdd45d99e22d3e0ccaed4c27a7caeac68e31d378fc86865744b61f3325a52c7dd31910a5d93620f312e84b597192a5623f4a94a847aec23e7a7b048aeca72e92a1d49558b3c518b19e893152a590a7d064dc83b3c24e0e9bcf426d6e2de0e2ec5dbf66e4f21e8c9219ba0eb109b4ddfa54a54defb)))
(br 103
(br 140
(k 8 5 11 0x8f8bb496de2ee6a991fa50a4a22d4e296b5658b0bf41126f48aec9a8fd25a7d06bd08b658cb1969f41a9455686267557e9439a8c3197435297416f1d4c88f529420967ed644d522485351ed3e9909a9958a8e8da5053ea514a9a8909549d9961cd3f330e24fa9452cd6fa8141a8c9292124a8fb288f378a332c32e861be4a8f5a84d07baca7c488913baec5ea6a204e64745a87390d742f5351cd9761a187b09d96d3e81929c506b1)
(k 8 5 14 0x8116e3eea68905bc74938815bd056a062a0d336187a8c0f6b77d88f29327146b75aac45d84cc9e4a2945517761a1847adc5ea254214e61bf498adc133a5bf4e28114b5e90fa1a247e865906519c4b714e30ce269529432dd634906f52c47adc3bb1516112fd31462d84f60eec565a656a282b70fd24ca1a94b096f988a75aade3a176b758d2429e3a13e53a049e24a8b24d6e62a65f72105ec9c2828b5bc1d6b09))
(br 97
(k 7 5 10 0xda99162a912558c644552643d0e2a6323f4349094651e4f2547e892a6d1e83a1d7aa113d254839fb211fa999a8810b34dcd49991e92c6562dd04257a5d438a3478456931d2b6424b741045a6d4a4c88aa9693255b93311e990a32d89b5e838a944f9a69223d33217e887a7f3308b47d1c8e92d8f8bd0a5205462f465a050f5399bf452c9632b5)
(br 140
(k 8 5 11 0x4f84fa3f5d52aab4313e8faaafd1473d93e28612cf69b8f92515c528967b5d93c49439ccd9611fa1a253622c4fe0292a6d4223e9b13799b2c999517ea1ebb1364cd974b11f4d87eccd961d427995772141a1caa92657465865c9ebb4126e23ccb5a89b24eff652b93708b4fdfc53d0499a6e26c4fa2efe54d6b658fba4a88bb499221bd3648437d45254749286f488cb63d76a6574e99380e66f47a6d6a24a6f23aaed1df6b1)
(k 8 5 12 0x136871767ed047ea6498962a91622874199ba423e4221c4491e26d0e23f215bd4cd24852524247c247e96ee9a0836c8489176485370911f5bba4f64c49e8459a66aa926e4744aaee4b592b299ba61ea126223cfd2de422dc2c31f23c479bd3623f435bd06124cd252aa47c6f43d3647d6f2126e23e695bcc4197273f48f91e284de9ba388f8d29b127419c54a1171f5bd05d23a4cb032a1d094786f0e643c8f639eebe9b089439d22cc871ec59a644f93647ea66990bf44fce621f010449a63b1505f1f45898ba4224da8b27e8711f369ec202894392b1d4dadeb2b50a958840898aeea6b714e2ed6e992a642fb))))))))
(br 99
(br 73
(br 95
(k 6 5 8 0x13d749f5623148c915a196c8398a36a6c8fc154af90de456862054622aa12c4e6456761d29f03ca953f072629ac04258a530c5536c9)
(br 130
(k 6 5 10 0x87c9c26e9fbfa6ce11f24a8835e83dc9e9a0f941885254429e4f7273867ab11c212ae124add1c2386963853e833d85e93e8312a0baa53c93f7f4dc7c20d022c5f2c5)
(br 100
(k 7 5 9 0x1414d492925b49bc7094619e4b1f13e2c44f8b18e9842561ea38a88727c973b089298af1069f99895504a091944d2c96a9ab117f8c9fae98fbac57a86439090794f8ce4b1074963f4b4a82be3e7d1358faf5d29b)
(k 8 5 13 0x11e41246960c65da3a145791e7d0da4eceb42a7c5894b8e8af4ec4ed627d74b847493e07a8f1ed339d87b1bc8fa5af4538f6528b309ba960259d2c47a6d8626cc570812d533d5e8439f49092a5486158a5a7eb849092a5389b10f4d3a55229cb11d22bd4e589ec9b988b112c8a93d33abc70a3d02bd41c3c4646f24b4b287372424866f47528a9146f909f3c84f96ce21e536a5618eb23e0e69b4fd0c4d8f93acde670f98a9368f023d531527a61d2cb60ce8723d370f08f0734f90f213a5362028fa5c657aa114e1e5198e8277214fa243d93f351358789ed0e4223e129b286097339092147c792968aa3d0ea913b9083cabc1e55f432028fa5c657a2b22148ea55531514e12afd3dc7c0a74aa3e9629c2c8f27b3a854a543c92aa79dcf5c2dd))))
(br 88
(br 61
(k 7 5 10 0x10105ea04f31f0856597b472625050228d4e14b3d3cc3c478ad314aea9b194084fa771915b25528912149509a2457a4aa0447dd21c57b354188f24f4d12a32d7a27c30b2ce213130b2d8b4712a598a57098b3d37c14a38f90f2a5053be6d76117a23df34793829d3ef962827c53a3ec3478cbec629c25064e21c385235b11965a9e1e233050e99e919a797aeb11ec39d84054f274664ab5)
(k 8 5 13 0x3845795120b6b1920cf054aacc708a93852a38522cb37a9c619f619c63648fb48a8c83862bed462242ea1438922829e42a5122981968e6314729a04917c83ca04474c69ea160a6f65a7c47c56b254612ab3758711bcb565a1c9a93329df25185e9e4870a706a25b4720a8643198e10fa5d57aa9399bc3a65a3167a25b474f49a0a53e842dd65a65233057d88151d6a63659868f1c23ed7a2549a2de53beea63ec8a9c2951c291b58759f6a909a2a5f6a7478bd196e11467923d0e17a2f6a62a74782b2c8ca0e41464c1e76eb0e262881538cb3ae8efb4f85713e324aeeb021592574f8b553becc683))
(br 98
(k 6 5 10 0x90879408815f8f74317e83a3c0f7374080da7b40cde0a4dca12fd365188107dc86871d11f5f88f82d341957e429050a6fb50cf5069f087a6cf228cb54153ee1)
(br 83
(k 8 5 13 0x8306596df6a9276404f71919620cf69b20aad06ea04f620a2a43285b204ea799e8797eb7596e111d1f670a55fa22499a14e13f43dd1cba2548f08951a866a26c4a8794787b4db74328a9152f99ebed02c309b3391e22465a3c47a0c8c865a3dbb35112419753e19c1535316d1e11f534494b1c2734ab2c3f4ce2248f7da0cde1cc790e94489b4098447c244fa026d074a051e1e52a174a69d3554d8792d5c33d3daf47e9f216afd1fa7910547c64f93859620b1923325142254f2fd6189f0f6b50f61ee3e4f4c3879e536a5135255462cca320e761faa37d83a62b0f27c43cc64aa8d36c9)
(k 7 5 13 0xb319225586a30a53c8c36e9ec5e9bacb05aa049a8b540c1e3a27c65bf4a92120af879ba81176b29b0f60a921dba9f659430f64a88f50c6143cd4438c387975370107ea0c7e9edd6143107192e9357ea85371f5e8a30af13ea909b99d667add1bb1f708b328c51bec578871466387a6c4a84fa0dd6146870bd41a85371f08725443af451a843190f0f4dc059289)))))
(br 155
(br 71
(br 88
(k 8 5 14 0xf93a45656a10a935b9532503cb0c24ccb54832a156ef9a683a97e829bc82cd420d2ab77488caec7d85bbed2230d6b471f33319616eafbe67b250a75b92624e6620c4196a7b1052d472cba3ba49b2d0f22056a1d32d16a9ea55c228c49d2c7b266eb049a2a8141c3ca18a90af5f0f3159295316f4d96bec24d36bf7c9f426df2314a3a6cbb82882d1cf252cbb5fab4998ae8cbb0d1c51d53595d8e1498a1a4c4d5761c48ab8526838782ecafa189b48d1d3d828a9454a3a1e48cc42a5020b67322b4349c85f630c831065b24a32cb66f13b4ce32815aaf45787b0ce532b9352675928e50e673116199c65960f735048c64a3a25364cca3d4d526f5d838aa4465215d9e49093667125909cc99a861a96d26057d8643198292507349903190cf356189acf4a5d1c9a85b0f25d93c3cabeba8ad0dc2dd)
(br 94
(k 8 5 12 0x418dd4aa2c2b8fd4d89b438dd16e9f4262a890a992a2a1f6736184866a54cde730f65b6589a9c43f49e2866a52a7c415060f74b4256ab745a9c3e4554154b0e6709ec2a64afb9e8285f25b13b7c936878084d84dbe64b3d0a1c85f2fb8aa4c3f4a943c54b742a5bb3d4387ea65094a90f126fb04f5b94710e5b9a4e1c9d4c5795315350bf68e1f626ea66f24d5b4126ac30dd578de0daa15b8e19e9ee422dccb0692eb21a3a260abb)
(k 8 5 12 0x890c2c50f64d5d33d1161969f0da9faa4415d620d16b75390504da94ad9086399d0c829465bd358a4945f9cc7497e286de3d89fafd361525b4fc56947157da7d26f91425ba6624c5096ab78a84da84b513628c9b509bb4d8089acf44d96f4d06d44c1576c3096995ba2d5d251c41a9721146b5044994399d50e25526dd7e87cba4fd2d44853edd8a90528c41596455274362824cc36ec85051463c8b730ca37da0b5113228cdd7ecf428df6e52422b61e286876e9471bb2109ea1dba57a9aa576e1)))
(br 64
(br 98
(k 6 5 9 0x43c0fb5d58c644f827df75da1c84458465ca27a6c90a2e86bf08c96b5d1e686e11323e53e3e53509fa7cc213f3f48c644d951a39267cab6864648cbe69b05)
(br 88
(k 8 5 13 0x27ca913e2955eb723219c54ced06374f61ed5e15f4727e735bbac3d8539ee1ec307b1f2634fc3dc3d4e4d47dd3454cf55e0a97cc84911217da0a5b4fb2c4167a26ac93e854abd7a19254cc5ba4f443eb67b152fb16eeb9f8eb0309ec9b19152833ca4ca38ac887ab63333308dd1e67a2447cb244f9052dab49faf46489fa390f99b7686465352329a91f2126332abc7d8ad82a325b2928cb7457a7a3263eeb22b0f0c97c8acb966284cce9a4647ca32465ba909cc9093d245f28c96c7ca32908cb2f552af92a6c828f92d4ba232832d4fa21e8723f1929226e663cb255aa3)
(k 8 5 13 0x7b1526493e192fd2d56e8b07b4a9d2c31c22f54d8288b3acfd64a6c61830d16ad64a8c548dd7088b12a9b0ad3f5164da8d931515e26d7a2f44a936798284f8a31d2fd44a2cbf85351bad921ec45a7dba26c45b244fadd7e0af4a936790950b74aa0df2fb15210e9b70b744d8955bafc2b57e15b0f15afd10e5fa6cc2255f615e50cfd45ab546c98aa4c262e19f8aca543ae971915f213c8a94d482b867a1225aa542627954dec415f241430d2abd98d449ecd519a693516ab72a4f91365ab247ccf426d52122c9a8c564a3ac4ce324f49e9edc279232295d6295059aa0c99a6a4556e46596c9748fb3a465a77192ca12127b74b74d8dd4d59608fcf4cedd3db8432d0e1d4cb74b25fa0f94561e832d4454fa09a953c96ae103f578a952c9b8f8fd1fa658ab24296677db0d46a7)))
(br 50
(br 88
(br 81
(k 5 5 8 0x3248a8a52de7a2dce996c3c4d61e2ddf2e519226c8920e1ea90658c57cd34ba29452be65a9f)
(br 61
(k 6 5 9 0x792644289929dca5798c3893219c29ccf0f112afabc9acfd36bd0b6528bb2dc5e0832da145399cbb878eb23e539cca537a54418fb9f959294a394aaf90896adc2eaf56a9f)
(k 8 5 13 0x3ec244debb06f5e837c84fa325229b1d6414a72fd0609f3f2fc6f4d82d91248a6d3f4d14e24a3ea95360fa2f50541a6d762950e26d866728e5784854ac529a5ec7c6ed1c5354752cec465f20de5fd74fa4544f95f4706b336e98d36414a6a0c3ed7a3753b122634494d0a990a1e4ed32bd419bc1bc9d9857a875dd0c6287ccf61e24499398833246e88382a555e1f586048cf5c2950891f29131a9c8490543dc257df29b095538a91527d4da9441870a0d7abb3785aa94c90912787d528995d9bd0e14a7914a64a444894a41925244c6af0fb7c8663766a0c57dbe4ba20a254917d98d4a5b4fb2c21d8621c262fba6a24399f5362bd5b18c4f89f3196c4f8a92955efb41837bec82a0d76b7)))
(br 93
(k 7 5 13 0x4f4578a38c9ec7d88b23883224e24d887d0c4d99cba20c28f53908d289083226a719828a3c841fa899088b12137a0c674109e695b86f20a54e32a50349bd06b7438829845b94b1f044ade0a6f1fa1e54a41532af3daf41ba7d844af5063dd0e4250e0a1bc232a55ed0c6ebf50ee110e16e8710e3d8be1ec3)
(br 98
(k 5 5 8 0x284891329094d8ca7c4167a28c8ca941bd4a28d3e6da193328c508a38cade9af90de4fa86e1)
(br 83
(k 8 5 12 0x82cf4a3b0c5493f8caf496a2a5667ae120b35232c917a4144c93d9fb0e6a2a441a64f920a4f98c2557a7c91982cfd6e23ef90828f269acd4417b211b533354654a21c25602bd22add64c94528c9618bd1bc32d2a51b255228c4f52abd20a658c951b0e6a20a6732c64a8e321f33d232a52b23e67b3f1166189b22d925453f7ca549ec149a880cd6aa414c926b558f8eb9fa8d6f4d1422664a1962bb5972a1e322022de8e8b32c21d1222d42353ee4227c2f4d24f96e9b14a43813ceadd4fb2c8a89f23e9fa567a7b708185968728d92fd)
(k 7 5 12 0x2942dd0ec316e14af9519ec2557a192af192b7a38a31ba2de1e9561a2c15355458f62a47b4f8a94d87b1fa9f0f62547b7e843986869b808658bd3dabc8aa7dc221c4d88b4f9194d5465d0519ec9aa2e3ee961821d36b512282abc6e88b117015ea7c464da1019a9b52aa36485568ebd15b879474d05ad1d1628d92fd09b70c54518bd2ab4d30d3613f3f192828a3416875516a28d92fd45c7d6e89)))))
(br 88
(k 8 5 13 0x374414928929f492b76875f4d9bc255f60c92ebe422c95369f099b2686bf16e6583eadeea5446e8a364aa43e96ab7a68bd17a3253f31a184d952931223dade4a4d135658b7082a443e9bb3333a6ebe28c3ead55e12afb24a165229b4f8f95f98c708bf7c8659d62329192b74bf9a88ca448aafd2609f56a8c5362a7dd0ca8a66cb648b520c5faa42beb67b17e0fce55aa6ceb5bcfc56a7a29d7a1366f54856be456d4429d96a990124d47191d61926f6587d51aa69a26c3e84d1f57a9313e54b264a26d3317b3123e1f6834f87d32d5f4717e548fb4fb243e87d5ea4e8679)
(br 73
(k 7 5 12 0x1ec709e42b54baa851a5448af4f31f15e51851a9ef98abec8c89b30c495368c9ec11279089829b55e4849b27e954fd0d7a09f132af3a9ec4fa2b4370b7404ad6d471f16e996191909b3da7c36addf230c1f65f1f69f388fd4d9ec37882cfd3f431fa3e67e4fadd7aa114612abd52c4aa6e0227c91282fd12a9b12afb13156a8e2ac90ad454a30beb77c8b712a6ea6d92bf)
(k 8 5 12 0x30c0bec3509ec2bd2a27cb74197e8b0de4a84d9ed5e455c211fa6cd58628cc31861bd3701648bd1fa4311632487151360a69beab0545c7d6e89065c6417cf632dbb35618458eb37d4cc30fd75986670fd8f8891e4fd579350eb3799efe7b0decb5e8dd27a87266af0a33d996e91123753232d0e21c6eb2e822bd1f3d87b4fbf5c21bc2f60a5099c2f4f6758eb5a8eb202384d2b527cfc7e88b748279225acf60a9f5b87c89b3e6023ecbf3f08937946af08b5ba7d92a7))))))
(br 71
(br 176
(br 88
(br 110
(k 7 5 12 0xce4ee669b2665a6624c64e7906598a6416e661969dcce621f450e2a99d649dcd642a9093d3535486763a85a68f3b1d60249ccb99c641e63226a1d6bb194889f0decb13e65c664227f439ec1419e422030f9a93516b474ce32c32764645d8839dcd52224f1d4c56a09598aa62a25496a6a910f237ad67ae1)
(k 8 5 15 0xa74cceb42c74758eb548cf409f41bc539c47a17fa3a6b210eae1aeaf45698630d96475c21f48c9193ea044c63ae141c3c29ca38e83ad3e1a5522a4de1269f1318aa8e83276618f4e31d428a348440b3c9293f8aa8e1bc49d4e49d26730a737b2e7af910f28c51c9e3a96b84fa0cf37c955a4c53d07d9ea4c4ee634713670841d1e329123249915acc857afb0952427d2b5262b57624e2b66abb67afc748cb14f1906f659d43ae3227c16e8e717ca142fc49e7aa18f5f2958e87db3c3ca9c759d270a555a26c26279a39c44d8838ca444d59e2ec3893549ce6cba3c857b05121254428f6b72924ce3281099a06323d8e85bb0c96b85191e429d6ee93e85b24e4913641cec8c85b4d9bc106a78ca057ab5))
(br 94
(k 8 5 12 0x6f2553edd0f213ea9908a1907217d84ab7602932669f882cf59620a414cecb378829ec749055ba2d06374b54fd152333316a24d5270cf696484a696a24c98a7e5b549c22de0a276a92de433d7da9c27dfa266a1a4f215a8538a765ccc658a7122cba98911427541c863216f3d52d2a1f23985b1b5964644b511962d56f3d82b3c2a6660994399683908e10a99ea1c38a5430e6a26b5fa78a965c85ba2a498b842a6b254e7a4f4cba1c85f6484a9b2e0abb)
(br 103
(k 7 5 11 0xda40a42a708b2154e3f55afb12d908ad4fa841b5320da53cf5c2b5132116a5b848094b36a656a95083119a5d3d42232815aa8c13e8b8c849becbb13e46577272b2a09a63a1b4bb4c915121494ca6d1467d22a4a92792ab5f2bf25a5a84853e7914ef9429590f63ad0af94a91d32c2fe9a4664b3f4b5352b214e2fd4675c9df21972784cf4da1d64fdf7191f63e47d98e9aa70de70a555b05)
(k 8 5 13 0x82b147d8eb82a9c2768ca0a852554e276bf4158a3d0935f880a0d05152fb5385fa9b194158a6d1f6628fb53ab4878fb2fc2fd3ea19e841a9c5f9ccfa3ec4f642c52ecda4fc74cec7c9cc74ad424d061f26d53b148eaee0ab72922ddf2374b5808409191fa792333587b2c5b8fd9ebed4e12a0d3356ec3c5ba8efb1fa498a19a93128df74f5db0c7e893126a33ea0a254910873292afd6e83eba56a2dc6ecc49689512aa96ea4e2a29cb5126a319705628cb152dd12d8a8a99ea1c49906a31229e89965c1576e1))))
(br 103
(k 8 5 12 0x2dd0144a845bad44492a12a58bac589fa25516163193f46ecb5a8f946527233251760c6a565d0e0a6f2962de4a2640ae654c8813ca2c16502a35a94d10940a8c27c4fc74bd65976b18c884925a5a2c4654a2944654a6f9088ca9461518b13144094b275ab2c519c2bb82a0c908a70a1a4e42bd388a7102b5708b52b5fa204a12942b6a250e4a4969719151988a565b860a414f914321121b28995aadc4fa7afd16e50c32a973d9086550c9ead662e14a848c64122bd378955baec4196a2f4de7358bec16e7dc7505085298c681458594df273f4508c576bf)
(br 93
(k 7 5 11 0x2b4f6930a94295a6f1ba4a921a3c1443962b72825b85b8c64a375fa4f5250da4abf5f6c303767b217d90f1234720a6ecf50621e8312d43b75fae116e2a490a4c908b74da8427add499e61e4944892136cc5470919892524ab790cf5f62649e87d3f5c29310eb74190f19627a32ea2a9a1c84909ba4f44387a1c48849e4279136916e92527b217d88c95492ab61eb11964dc14debd)
(k 8 5 13 0x52c8c986197195eba443cfb5e8eb262b50f91f34d4abec748e95ac3d6e296b570cf42dc4a96aa5878a31b45ba0ca6c3c26d26bf7c8a1c3c53a0c3d93632d0632c9b29d6a29b1914e499cdba484c387a1c878716ea557b010bf17e6f41c5faddf224d0770b1420acb33862cf4465973305ecc4a8c967a2f46ec1e67594082d6031d16a7d9d228ca992cf44889b378e14056a32d076f1873352861bec48a6cafa382dc2d56ec3b78c3a3bec2d4dd1225ac96de41e8e4cd7e0e2b50faa50f28114b3387a6ca689582bac863ad271966720a415f28ca048ca947d986b71963ac93b2d6a41ba47d8fb5b90f27f1980c954e494dd0e6bf0f270c3c578a59ce4a879ec1373d82bac29e7390898d35d6a3bed26b1))))
(br 103
(br 81
(k 7 5 10 0x13d1935109582c9c4a93164bac4a96a7b1c25a8e164d2c3e89d94e58c664e2b642116b592c3c2d47d27afc325050faf93387d1c24654a9f278829fae12b8369fac9262389c3051315469a296757ec6596495051093ec64f683)
(k 8 5 14 0x1310f229c64b727c4a8af2c45ba54de2a3313c9ec123193189098c4a9ecce4c448ac4829e42552299b244c5c2244898c9d4e60fd398b120a95319bc42a4a55479908990ea9539bed5e00fe423cabdf67b4fb2c29a797d841ce6fb4fb0c75857a544c58a52e32a73ca4c4c8fd132bd3283d996af27ca72e8c318a5d5a890bec8cd34f227c4fa244c54d495f64961ea782a2c5287d16e997c848b2d62534a194a15e449ed7b212c42bcb165b244952214b3b24a50d8a1b54b3d14e2a8955baf642fb162162bd908952c64b0f12622e1e27ca524b3d36c16f21cc5e89f7e84fabcba2bc7da7cf20a6a582a2c4152a3f5194153ecb3aa0c0deb727d16bf))
(br 98
(k 7 5 9 0x4cca1c8449865589433cc3c29e1e16e50d4b3d90bec4d89357916bf16a13657887a949e832d686126af26c5794f1d04da87217dcf4f2e12a29e88fc64f9a689326c5890f57d3626c8b4fd6c4f8afa3b2e8705)
(k 8 5 14 0x3749b1926ed2c262829ed5e83056ea2c93887d5b8af4dafc748a8b2464a0a6fad89f1925aadd0620a54a7dba14705374618955bad4f61163f56ebd17b051167e946c94da242bac92dd1d988b74193fa5870870c14cf3116b3f3d931147050ad51b253614d6494d8fd2ca58e1116bd325d2832330f99844af47db0c24b215e8876e9211f3257daa422e427c892c3df65aadc4fdba829d2e19ea9c7c86ec8552a385b9193e4dea715a53a7c27c53648f29316aa37595f09f2be0b270657d96ab70b798921474538b515e9141d768f191275393edd3d87337423ac927b0557d1c474dd54827efe9fd8633336588ea9448af447d224cd5e474de5355f109a6a452a47c9f1bd5ac923a262912923cc867afb24217b218f851cf6bf0527a1935d464fa4f64241e66bf2420f3213291999c3caca8e17e7399b7536b1))))))))
(br 117
(br 153
(br 100
(br 88
(k 8 5 14 0x535f29b09b174adae832d0a93a4c9b0df2b8ea0e25f3d13da9875429534d84a043bd664d9111ba9b44883d443bd029385b1cf3b42acc30896c1e76834fb540ce1d9bd2a09a892943a5f2449f484874cecde33a552612a3ea4c319267f126af0f91f261ae8a94b60e9f41b1c2a53731911a88ad7c87c885a085b3e6569f498c70b5308a91bb119d8657ca7d0623a5b4453b0af3a8850faef2a5f223b61446768316f4dc6e214a93788133a4d968f0a9152f925a7f4a84f5458893732c65dbca2cbcb788197a55f26f26e27af9212ad4092d4452acf4d8a931c3e4fa3e52a6f18e7f498ad2a42d90e3195a95063639d42a4de3187126e65aa50a06526b1c5489bdad5f319f47e16c954dd5af94790715a3565a2b6235115a15ac797949254ad47be53e73)
(k 7 5 9 0x8312ad5077acc4f9429b439d2fd2a2af95f4d827eba839787f2ba856ac4420c797e8899b8951f24aaa42f5064aa7c9a895145afcbe228963a4c7e8954d84dd2a1e5374dab425484ad65e9f3993d464791fa3f49b56ba4954084f5fa9f09f39ab44dd5ae90ad88a551ecf))
(br 115
(br 88
(k 7 5 11 0x27aa93144e9122f553352b262cc4aa92d25b2f8c94518c65039b3dab6b11e57cbc1cd2fb588c97b6b0ca63a29d66b090a99ea324b69a49c872bc465968f2aa5763213b1948a4e5ef9065cf55250432d3edd938dd0cb95d76321f4dd3e4b7893b753e730a939b2d1e1d49e974a094953832be51e5241cecf19292a94f5027d085a08f247ab68a5243fcf439847d2447a7e4e24e9f8cb75ab11)
(br 74
(k 7 5 10 0xbb0cb9b8a99a8992a86729327166539596e9cd02152d51761ceb2fd1533583c846a8a2a9abd102d57e8a490345102d59ac24478a514e4be4252d45522752193be45497647c8f27acb27a650f25491ea7a282928357b3c43a62bb29dab11)
(k 8 5 12 0x1110e6275762766a62c1c3154e4f8c53f4a59b82f4817eb3c41d0a9f4eb2c26a41a7522274a565893292132737e8d53e6329d5989320cc5292525194194962b555f2f023e92816a852b2c1cc934ca3c52b544f95e196a96284d475261528f53a064223c62b545ecc60e0fa62cf5190a727d1e96d345788f6288f27a8149cbdf204c51f5f54cf4bb2923f44faa67b45042abd9e29576d5889e40837ca951e23d3a15249a0d660e641a753e2944668a5149faa67b1113e574445fb3d0817ca14739fb2c16c81498fd0ea7c9b4e68f538628599095e99ed620e0f1f1aa152d5839fd7687)))
(br 110
(k 6 5 10 0x25e4bd2a54897a55df0904d9bebe2543fcd52763c445da5e2ecf22129d1fa47a9d2a0950ab499393620633115882049aabe9588ac4c62a43bd2aa71669d09b26a49cf20ea8f49e327388ac53ed5)
(br 90
(k 7 5 12 0x889194ea0c0e641a6430a95fa49d19889e44ca2295081474a0d343bd0b090296bb0d8cc45064444453f1939ac4a0810e897ed06123a444c4488d44ef21a74bf4c20e91d21da9cce6f0a4c46828393826d634d24ee9282fd13e4bdde04bede95d953a1de8744d05fb090897e844a7eb14dc44e6bd)
(k 8 5 16 0x1bc49a144d8910afaaa1459a74de276b227485030a75531f49902e90cb8e85d4e95963cbc23c576928586c443163a14e5d4e8930632fe93aeba66e14988d743bd2c429624e902136538ac428a7bfa4ebae986a949794e51444545ae8e4ef21aa55891d152c74ea7c529fa97848abc4fa3a88a9c86a94f213a7515d7ca0418502af0b0d064e86a95d22749a94b0d09398a9b7c98c9aa5e52a7ca2a2226cc52961a25e9f4ea0562cf025a9d3a7c8bb0a725aa45da95fa11ea51fa152a743dae9633c54873a4a042ccceef9792d12d528a598439976cfb5c34546eb1158b5429d1e18b2f6384651ea74f87c94c15ae91069f7ca228f030a4e97975f29d6787326cef02acf4e9549df09049d061226cbb1368724c24d766790bf57a274c53f41d49d77be454877acb217ccdc5ae5a0a793853c9d4b212a5fa88c65aaa1)))))
(br 73
(br 100
(k 8 5 12 0x4ac4fab45492b3720a293278ea6e5368a811273e9662148929b1c4488ea3c43d1f2b08f408899badc20df327268a90a926a1493b1d4a085479bc134de730e61342c92726a3c26b1cdf2b4a95d25426d2a7326a3a50941cfec70c24885b8fce6813ecf45b8890fe6d1f695568955189925e3fab44aa8e6e18492ab43abe427c7cba47ccae4e474ad39a54428a54f86f24e8886f98cad2b3d478418ada5bf420d5e790a618e561855123a8c5694b7c97a4150f74a5502cf0ce3a495518e91fb91b18e94492f1ba5e8a346552fda28fd464508a51f27d3c9d21f24729562610954b5119a92d163118ca14419094a9ba4254b21c4253f07958875eaa58f1f)
(br 88
(br 110
(k 5 5 9 0x994fc2057a9da5afb09d5d89d515530f1359ea5e52c17d7aa9153352de0f2121e5bc4519)
(br 115
(k 6 5 11 0xde9d1522b502c52562a66e21220e335d408a928c96c1d3b1f14e41432ee7374a9093e4fa10ab48a20df0f3ca4e4d0f94a9f51e3e44f9fc83a1295aa53a49c4796c3e53b0524e629e5033d)
(br 65
(k 7 5 11 0x24f0d1529d0851e55221aa962dcc8127a4e93d2764249e1afb13a2041fe4e7d62911111a686110a3ed8ebac729697a745367e818fc644e94d0f281131aa8a997a767a49c83854c86aa266829d7daf4244814d82458f276292723c3ca7d4a15e613a41bcce3e4e9309029b0c27f4a9313a4b9be43f84f8ff0d7cb1c31c30ba7069a874c34ff3d4291920e18496a632774d1c1f295378853fcf53b05)
(k 8 5 13 0x7d25693a5b0d2743e93a4bc7f9698a3149d8cd4c2750fa88735490d93af43e54a1f3270f993cf50a1ecc71f30d10f4d8f993cf52a1c41f351398f91548f1457c99e4e95276535f23a431caaf99ea32853149a0f930d140fe953dc9c44893a248a491094ab1c2c9221844d4a9454bd12735e88f26c4d89b9b9647109a8389b4267a954ec145484d29d0249c1c4e68507f3ed452d8687d4792f0ab212044c6eb275e88690d43b142a51e315033d26207b53a067abd879213e4409f33d4641c53e29d8ea50a72247193af49e81ebe48193b160a79))))
(br 115
(k 8 5 12 0x8fd2c2a5963e50595e0c3783aa62a79e8a329d9f5305bd9ecb5383fa554614d7ca3ea754cdc578853e55224ead0e654e4e9f24252dfa790e550a8c39a6a445fa3e53d1ec3e6a72b93a559e29c7906d65a4e2bd0af909ebe51d3caa58a8f1768f859d2ca5a489ec75522831f4c9058487f20a51a7c5754a0db53314bb82d44475fb1f8c82eacc4a9272e946cf056a54a36795328e33257ca74888dd445fa41ca3233610f651cdc9a9191475b88d163e15d49caf97c644e94b49d5a49e7b0508382a54a324e29c957e9e59e19c29d0e29cf28511d3caa58a81)
(br 103
(k 8 5 13 0x274579117ea54528bd0ce95398939f2952951e25493ba53b0514e254e9a987a504a88959ed357602dd2d36af08e136534ca9d024f411c4ab2c6712a99539cc12afd53a3c0b64d2555e07e399344753a05f6254a514a112454aaec5384fa9d0a27c93c752a7315e62a04428154df274aa3e0a7912a538bb529273ec7e8f94a88cc960abb1d24fa953a14ae913e3f52afb12a5389f52c151e08e478a2d2ccea70f217c7b17a6730abd028304b52a477c8238a245c163212a7d1093e56e3e632610879075b7cc9e5e53c1b4929278eaf449e3a951b985d20bb368c549c4e86128cda1bb2be4928749b63293a7c308f91f74f5b87c93f0593a551ea1)
(k 8 5 11 0xbb4aa3c4aa74538954f51f112121124aa062211f055db74b987b7d90518f27528cb10a8f5487d12a8f5b9112742551e4eadd764fd371d30d030a158e276e94ea7c06152b1c9d8ca863e1533708347c844193a4158e5488323cadb1e4f2f15b9391eb762be44f895378896e86f3990920a4f89f225ba735b90d040b1dd21427331df30502aba61b0f93850c3c6e881142b787a1c6e9f63750f658dd1030f299e5520b29512a444c2dd1ba414a2b75426f127167514c4f22a41e55e957d844cd43fc9c445127ccf424e8988d460b0d26221c43c94de9d5d854c248ebf47c9653e53b630c7838c725f0954b763ebd)))))
(br 103
(br 81
(br 64
(br 65
(k 8 5 11 0x10f19282adf3521228b1173bf4a287c95d6f8294587c9c212fd9b8ef0e99bbf4c36309d8c9093e83be327d7c9052d44d8d55bea3191391f24a5a891526329d4f4184eafd2bd2ca282d60a5919335135a29c64e515090c25a993417e8b995c2b87e9851f6121e1353d192fd2b8ef7cd147ca1e29c4cd345265efd8cb56964b20a5a8c24644860a8cb544ddf24963e3e45a93e7b45a59eca89510d51ed36960bec36a3191f33d0b273d6e4e23c4366a4f086c3eb727389272d4c92a2544b29383d9b426f2f528e44494ad5a5c65fb3b)
(k 8 5 12 0x12724b1924a1aa899a87cc964e426326d26a12af993cf4446b218c3f9d54b26a61849450c35124f3b8cbf429c951b64e15f451ce6e254a70ea30ab53da588cd154b0a72709593cf43fa5e3988f32e960a6ad09156b2d5b4f64efd73826e9b1909ba295186984298ad2326a8f69a4c44ad249da935112b45868951f2a79ec9e1e79087a668a7790f14d58d264e12787d162205bd1696738492b25623cc239cdc1334d93c3c25765a993b47e8a4acf60f3453991f4b8cad43f5121851e4f52a4954524afd08e24a4730cd4a5c7c4d5492394b26d312e32521f45c192f4dd3507352dfb252e2afa08f995d455ac9))
(br 100
(k 6 5 9 0x119112fd184f90f9a5a5420d3e3e473a97834a89a932959b9cc23b05529f249c52a0d3e4dc31ab498a571d4a88ca8ae70c28315a2330552cdcda10636c9c27dfab50e731a567a8f)
(br 65
(k 8 5 13 0x20a4cd1422e327e87ea7d329d24e1632786875828991845893d82bbc77a7e1249c3565e9b9cb4b0ae8689f5894b6ac7e3249c93d6c96c7c4158a13e9d4364f3d7c92f56c449323f4ef2c8994587b3f52a3f4e73727a20b213289f3e427cc27b979fa9dac974255aa2128cb553e494fd0e91852a56d194ec14ea0eb053944bd3a9f5890d2c37317639697194ccd482905284b1479351130526a9dcf45767e9792fad8bb8cbf5aa47c4f93258c645a8b54487b4ac161b1110f6a905748e58c88290574887ba61b2712a4e90f6ad2c962541fc9f4e919232e986c9c299325ad7676a5)
(k 8 5 13 0x1fa11d1f8c8fdac9744e93e4aa8246509228fd3545393f09b1cd44a8952135b6ac4445823cfe8b8ca944644aa95117ea64445122952a0db116a8c514e6d14a95a59454f448912750953f916a59b9191054aa945884c91727a688b3a54b0d116449274ab561e295111f21fccb5d8731aaa5a9c644a8e6a5bf44a9491f488a55aa47c9dce79116275322c44ac143d917592e88912b052c41cd12995b87d0639ba3d4a23c2c5130d88ad4458c58286293df212b0507f6294b9ebe56e3e45d08eadcda12b1d26e9ebe4ba7b0c2175f21d2958e9d53a4451e47c4b5f223ef98c9ec4a83e93a49e7a7b12a7f7cadc9ec45aaa1))))
(br 65
(br 185
(k 8 5 11 0x7ea32b7ba41fb3b0cca60818cc3cf7371de4250f4650252e0ad509d52c7965893c143090f5e93726e3f39d2ed615c6a8f25093cf69b06626cf61ed021ec2d5975b8683e60a1428c976967b033d2cbb6b6aabc74846562b5868a508b93c142c63249e0a9d6584ecb58b3da7c748b0ba67e4b4c1a5464ba6ba428c925488ac48683fb267ae993874cd474bf47bb18991024aac44aa0aa50f2729271d26740a9e968f)
(k 8 5 15 0x4a92f2557a4bc9164abc0da7b90a9c4c4c95789574ac418c4ccbe4218dd2a514e4d55e3e4b2cd44dcbc7b2763f43e65e630727b579375d27823a6c5394c7b309371f6c512afd14e2bd374b12f9a89794b3da6d7a29dfa61a2a04214a612afd176bd338c512afd3d87ec842c54f0914e4858af91355d8fd7dd24ba2844d57abb102a74484c9053090a7b15182cbd3ed5062cc5353d8fb0c66f204efba92d1764d622893e60a26b0574c3474830af430a048b25e331ed365bc4166a854f9351f282c944ecce4abf5769d1022c4e927cc2414fd4d57652cbb1fea28f))
(br 57
(k 8 5 12 0x93a3aa714e29e6e5d24e465964fa0423c9ba3a4b44ac9c4dea3477ca6d6214c4c48fb9c9c5ce9aef26e1b50319539bc7e8a7242fd2e8812622b5031915afd3c93123c14ef9369945d9fc205620f290a054f193f4defb08f5888f4f8811ca22453409543689d40d454ee720a265de2656e13e47c1458adcfd848204b797a64ac89f40c142dd02b10a727d63518cad45896e17ae9119408a4a04c2ad1376588f568cb525452127d4091d25af90632f4aac5364647e8957da3d3ec9)
(k 8 5 12 0x12a4654a0eacb64864abd6e8b2129b136262c918af95ba144a8952325bd35624654abb0b13c83eac4de1625d4f8a4ac45460ae90f226cb737be52a26f051273cba54b0d13e21eaf3c90f508af08b1f33d579636b378588a8cb4ca9b12a13d10cbaf94da856e4654ad514a0be909ce3150a912555e15e4aa0a6f15a2dc294db2732c3c5b87e3f495494369935d30836992b742bed36812a232c97ac4285f295b7877a54e94289b0b165b9e4e8f))))
(br 93
(br 106
(k 8 5 12 0x9512a888dd2ec844d86ec466a1f7511119dcd57a224631f62f6226f54ac40773db168e3e48889d37a26a30520a1f2910b182a6c738f295a8949092bed36f90dd4daa4579118287daa662959e8fb2a2e71ce3f4b76e9fc7da3c5b89b375121baa94795114ea9739bce7530fe4c9352c499738254997e92b54b9cdd1ba7f43d0e1127e8892c6a2416c62c49391305b594ca589912e421129b1629da887ea7492a6e7a6737acc52844a1c84d8e6a2944a898a54feb77d8a50b31dc951f69b2a67b113c8a91524c8cc9a94b3b2222334bb58fd119c1c343e58a5d9da1c3f4265f319279ed06a3)
(k 8 5 14 0x831639b8fd10e6f4ec7c8293a4443bd469d7ca941ba7309ec949550be6a60fef912a3bd4b4dce63bcf94ea8546b710e3756e414fb39ea226e7b0f62256edd39cfe222dd24a88c15de3ec26ccb77c144387dd7e422743fa84929969b82d443e64a152dd1df05849251371190cf4de4847da0a6f1fa7b15182c341be4283877c17029d418ef2a222c4443b747eb9c3787f13649d326f82c34485fa414de9d59af477905466a6394a90b7a8d4e9a39426cde2de9b530374df054acc61ba9bb59050fae7518b704daf4de1f49573c46a745398a51f2888ef528bd2244daccdf0526e4a83fa8d6e1fc7337bec534de3d8b34887dc454a3ed2a3ed7a244329f2990f94ca147ca941fd32584a57ca560a838688710f074e83eea6f91064ac14888a92dc548df11a9cf51eb1))
(br 98
(k 8 5 12 0x2bc9b08f5b9aaa12d46a89b5bbec65b9c38852cbd961f6814d9191969926c778fe638f96aa848cad6ba6111e26c3f91ea15b8cb7389b1fc579375b6aa1426df61f69b5887914a9b6a828b2dcea906540932a688ecdc82cf44167aa51cb4d7c821dbc549217ea9c7e93b5b738464baa72433115d8291950696610852e8876384299eb77f0a97e823caf87aa66221f217ccf5aa152274af7ca943e5ca26d4d1cb2d97ac45486320a2e9dc96bed36464319053d9dd5e119264c27dac54ed5b1a0c9a88b16a77a744656b0d5b83298c47847c84ae2747924e4791f9ba0e5ea51329787f2433d27542b77c852932f91128f886887504feef529e47c830a7a3fbe56ea11de1df4b2a5199a886be5195286d4d48f93c464a58f852be55e415df4b3da0daaa3)
(br 143
(br 81
(k 7 5 12 0x12d25aa502049e7b52cdc9f93b4fd3e4dd4a9d2849793f5492f0fd4491153861175869fa654faa6761945d25a1634d409ec4ea969611996be454c4542d51113f502276815896b14d8cab2fd1527ea04a51522a54d7cac66e424204ca4c89ec4512fd1fa39c64424102653f6b71144919424329357ea7b1153aa5aa242fd4d45653e39c653ae7021e32819b93709ea7cc3116a84f54d849533712d84b5562c9)
(br 89
(k 7 5 12 0x9db9c5a9ce19ce64261abd1f25ad0e4ab54a589525eefa29ce12ac764844552e71de5090ac92122c67ed15923f4ef8ca5b2f2121e4285de53a1e334b6aa24508fd7388cbf496be65e0dd6a9f29f10973af52a9d25a445aa088a55aa6f0791459da15aa9f649216e8dd1ba4ee8a0de654eaa5ceb1)
(k 8 5 13 0x3e65a2f488b542a5aadd908a518e5056abd1fac9748c709b96d4425a9ba895d9a8cd621196a95d2a439d533f7c9210a990b9c54b55faa70e9ae9191fc3251183aa432632e99fa429f9d92d12d58be484a1c4e919bc9ecb589bac63212246536b13dabc90a121ed096aa9e96054ceefe222853dc841033f8c9195283da1ab55eba425e54cd490a6a88b957a2bc9aa8a8105e9865ec7649191522f53f2f6aa248390a0f95e87b52a6c31e329f9789b16a9f4a89fa7cbd74a746ead63f8dd14a813389a8d52063296dadce103193d8331ed5e2d6838cc4b632f90618c9ed3641cc9222dd21a3d90997c647c87b1aa97d74c32d4fac6c683)))
(br 88
(br 163
(k 8 5 13 0x9b0af74cdc436a296bec20e654f9920a73ee633f082a6cf62a52d7da7ea229c9f1365ad4e6f13e32d4eb50de4fb264e1364fb256e7305316e7f93820f31a8d4c63398319963e64e9f109a6a9c5b8993e64e0aa10d6f2753934838953fa750a0e75109f65c9c908429bccb93bbcf2127779bc379de8721241e0a44439ab68a0432f9bc790b7a99cdaa9f12223a1f5aa955b88eb560e7f649210c61e4de2dcff2724e04fadcff276ac45bab3086a9f274f94e1baa909f8292d86c9c20b35578a7778a72d653bbd0f4b198d527e77dac3bd0a37552434cb93a7e7614f2714e1f29b57927242af375df4b3d893bbc7f20e18477b553e4743799552c924e88b75661f696a7c5306ed16623e65aa714ba8864cc553071314dea2222dd9a9eec683)
(br 89
(k 8 5 15 0x12f26e1e0fa82a8dde8706ab24c29f212a2887d05aa27c876eadc49e5e3756e3242a5276492782a14978cab74a86eadc834e9bc1966331c319cd2a49c93cbc0ce6f9389d30add3607cadce7428b7939bc938d5649853e4d464873be47789b6484098d6f0fb092d424938815bc3e5e5150f8898421d924d49d10ea9739f4409279783e48982a156e3bc77952cb1de548d531cbcaf8cab74a8749bab724e41cbd3a6f21d6c29820e4eef0e644a6cde1f32706f4e84e8de8332aa5ce4bc6152c194de951124be8220d227d648a2a4f3109b9fc45ba570749be0a1e46f12a21f11af8813eb9cdd5483c9bc205273cc14338a96ab75de2142a488d2502dd5ba9c319270c6a33c88316f2712a44506858284aa143bd3e4d8ef4283998d2a5d106779f59232498c3cbad3427f5d6ac45ba7f)
(br 81
(k 8 5 14 0xca8f1ce49c7f3c9f41ecf2294838296a1ecfe1366114b05095c46deb531bbc23df64d5cee524e1e4ae07f5264ed54481853549eb649c619d9fd069f20a64a423f82d693373ed6e9a87d9929b14eb71927f03fa3e768888316b539792f4d43253623cfe444f953d467e292790f2f93268b6f3089b16aa71fce61aaa719287a1c649122d54eb70f28296aef0f97d8f2649fe96077a3cc627d076f1aab590616165956e6571fc6a96a2d56ea793a042943a8fb559d87d1a43e98cf232c3f9e46aa7c0fa7f44addf620c88a9c888909954a8f11e3f8419fcca2b735539f5ce4447510eaea9592a9)
(k 8 5 12 0x1214f91154cec15e4f9279daa5975b12a03093dcf3b548cb37493bbd3e294969f36b4d95c7c9aa242d5778853541030f9db9cdd54a9c4aa9618e23dcea727e767f079374fe193314dc0c93eb9d1ea96586eaa457dbc7d8b53ec97dbcc2262c95495d362571113ec9009a6f4ab25f2444a48953f94efb2b24152b88ad47c90209a6f27c7f4ab26a29b1114f8bd9089f24240879544479f622a7739216e84a8269bcfa9b0fe8f64aa410244d6c448fa7f6484dc8427e43116eadce753))))
(k 8 5 13 0x27f053d89f1bca687cd76235f4d86f374e70892788937b2d521e484ad43db75debd0f61ed024862227c82abe6f4d888b75de39c3750e8f54b54484aecfdf2968e927f094456a08f90c45bab71de29b054f89d11e7ea95ce49c0ff2782e0433827e0b273db1c7c8a50de87aa5d3375e8215bb1113588a2496936f911111f0f43aa5aa830734087f7c9054d443e4a125416a66739bbcaaa6a3e6d665c9d7a1bc739baa910eef088c3d0f3b1124aaaa4099c7793f438dd12710a8977c14cf6b6a87ca5449df285039a75d23e6d681222891271d2515f35f4760a1099fc14bea12424fe222744392a818494f102fd2c33154b756eb310d88854d55f22551109d1767e27612f950884a0442503115a87c974254ff5f1114a9027c9ec7e952e70f61364d622893e50221d5283049e7eb77c84863ab754a85aaa3))))))))
(br 125
(br 138
(br 81
(br 100
(k 8 5 10 0x57a6c73a0c14a6386a3c194c650d0220450d02b74aa242048f9b840cdd362b50d938568954dcc4659454a856a7e63274495c4088b1f298a3c2a51ee7568ad49c47527278ad92a043a902b74aa9c19d6e528a5bf43aa3aa95682bc6aada29415343f44d34a9441d6e9586a4c888f94ae9a7e84f5689f2044f9362d51ea522252ca5d0e3a2dd11297432ea545364a2c6222877598887d9ca8d2df2ad9b8b8a5649d5af915f9fcc61a7f)
(br 124
(k 8 5 12 0x1369115e73a0d591221559e9f43cab66f1115a0e7419f473ab6aa1f4ca8113623c7d0fe958888f2a44a8ba254ca7f40b0c9f93f4089520c32a064e20d8a0ca8115b113fa7c18d8a30d3a2048f152c3b78939366513e40936831020f741a18bf4da744e893a7d06c52b90d5d86505d08e27cba6932907374344189f30cca92a74fea50c32e8254ba7fa594549e1a194a70955f9fd0213e1dcba650952ea842feca4fc953ab714b50c92a7492853454357e31424e8f589f46294e3e91e693c9432745f97424b27739cd4293)
(k 7 5 11 0x2c45894aa9163271611520fefd9b93b4b498a94f449a756223b610d24e87f40ab2fd26ea952c84409522d56e50cc7ac8c7161a1c3e3a31c4da4a23b37a1d243c8869fc9532aa54a15a7910fa1a843c90f5aa0426c49cdcf224a7f5aac413a34d256a3ca9642c312614e816189b5b8c312a9f1868f09b2de7a0b544addfa81065528b714aa4b0cfa294b77e8e756aa66e112952858f11)))
(br 97
(k 8 5 14 0x2a4a68fd4ac341525f498935ba045296e4485ba4d520a5b0a4df29d11e2dd3a16e9d2e8a9152811024da3cf2671112d50214e4196a8f1f29d278e527aa91268f11d295362d51e813c81268f7cb940ca6ea6ca8a9cf62256e2b46ea4c9894a49d850d47a0427686a95884e9374094d50d621e54a1ecb71fa8f88d242ed6423ea220d6e16e8123e222a4b2cde86f902b56b5147858cc7374356ec94a9fc44506275361e52112afd6790d0955ba4c1952a2768683878f914319553371f258c34fe284b71362ddf26906956936790f21dd6e126e53fac41fadd1e69221a7f7ca551ebb1faa787f8889b136479fc52d1ea740815b5927e9b3fd0c294fe0fe53a7c9ba4bf4ba27c449ecfd14aa915208f5ad250252820e86892a6221cc9b15a4094a8f649fd2a1028893d0a6ad64a3c4e9114196a2b593432a562c7)
(br 73
(k 8 5 11 0x121243250795793a495f2bb0fd5e895abc1e57a8fac8b10aac4562bd5495112b452be7ea050d649370bd9b95a174ad40c45f30f15a2b53e27d1e2a42dcfe4f9625fbe53a2fc2a53b217ec9c8794b0f21e55ebd909217c85ebf56127e5eaa4f94e83caf498b24a6be61b7315214a58c3d217c90f02d9c42beb2795ec8490be51e1027f10fa5a54374a8abc88aee1e0e629b24f93fac4282cf3f843e3a47562bd548b0c3df3219b94922cb70f2988dd284792b293a7e42bd0bd98a4ec913e39871106a14e85da84a48bd0a95eaed1e7911e1753abfae955324a940be68b43)
(br 161
(k 8 5 13 0x7d0bb6ecdc4d91e0f673ad8a99b85093e8313e27ca12ed6c9084fa6d06956382051213e83adc853a0aeaf15256d5f6108f13ea941b1d621527321eb0ac4b09414e8bea4e7325c848e89547add76bd24217b21a28af27e2cb3f39a2c9fa96830f2162529e67e2945fa761e5324258d61a088f3caee92cf15e4c4af678953f887a541cc8eaa44894d5eb19b840c744f8a90fe9f41a544a8bab163b24a28ad9089f84fa0d4a479fc15d3e5b8b7628c919241adcff45938cf19eb71494dd9e9b0c52fc2ea6d021fd1e6319e23d6e162b733d0283878b148490a3c08b259bd7a174319556f455d822c9d2b850ab4fe9f13a26cfe22c7f56a944593a6489d1fd4abf06f0fa7f2f61c5929f41ac58ef9)
(k 7 5 12 0x16b27c4aa42bd262c9121588fd4857a1636b649370c99bbf59eaf1f23f59e10226f217e9ed7a0bf4798d928b1fa12b6b5e8911f30d4dc8f58aec33df249ca2a9af915e5dd652a2bc40adc40b3c11eaf205ce23c5792a817e93aa50fd3c8b7395121ce7d54af45b97a13e81102954ebe6425245eaa45e8f92aaa988cdc2a2bb988c9a6c343f8bd41d362f5527ca756283)))))
(br 93
(br 126
(k 7 5 11 0x930836aaa44c98670832aa66e1961a2245b8caa96a9fc49a3c43e7a9513a4b59e2a4a3a4f0d1264ca3dc2294a4c64a3cb5aabf19e5e8546a6bd32837af4cf5684aadc4aaf42dc3f70cf42555acf0a1a884aa667ac3478cf0954189547b0d3b21)
(br 114
(k 7 5 12 0x13d15ea0b841fd434a87f70b0ca198629c329b5c230e8e9924a3789313658ea26f90af451c28e9970d64ba3845e8b156c84de1872d17a1472d58cc42f6b32132cdc519870d2862a73d5e92158803690edf473c890d0ca3a7a56c9477a0b849e8e2548448e32158af5262642a67f96ac4b191998c856e5442652b4706e8b0b864b3d3c8952f506931325888390add868f)
(k 8 5 12 0x67919162bd92a7411d3caa5c24adf24dc56c957a3e492af67a8f10a5e879376561ab51968950bf2c6d63e46aac56e6310d27b1195a4a932a8a5092afca624ab12551e9356d4c20c5463a934e9aa13d95c446a8935fc77120a9709f29305eac49549a3d5a4846e97ab115a163375e8bd9ea3c2f52a4757e04caf4a941cdd629d05edd5062a44aadea22557e0b74a952630d237b767ad598d0c86889254296b67f6a8a929a2b51e4853af94980d3319e875b5b54a10448d37514354cf6622644c955f2655ba8c0a55e92a830d54a9fe8617a8f2a454d4e2c50644525549112d34d26292d7d2ab7242112956ed0e7a147110fe930831387f20df20fe651aa32a0d2ab715a4457a4352a1e40e2a13caf488a1a9549a3ea2c3)))
(br 103
(br 135
(k 8 5 13 0x7ea652d04da05061368161881499e4205062629d20526102b73f92f09d49cc516950834e8feb11aa12a6f1aab72a8d52a74d13a4c9aa29cf2fd13f58c94276675385b119b2a4b5324a16d369d2873d1ec850214e6d2bc4b1fa2fe4a610f997a4a54e324bcaa9563a4647ca547cafcc29d49814b194193649852c6450a4ccebd2423da5449890974790f293338613fa05874b0a54592f16e31be48b0d55b8d5a1cc5062fd314845f902106f94aa752619232df34d1c2106894a89fb85f29d041986894a8a77cb542bc7c89526d927f568f94ea04b5861a04b75897f0da8845be4c316e24c41addf30d17e5888b52898a2c958e9434fdf29d16e106b74a825506b77cb542dd3614e8614e9b6184ca543c92aaf0cea749a067a85)
(k 6 5 10 0x5fc94384a52c973233534dcbc1c29d2656a4642551f4714e2cb212e9533ca050629d274b08112f64d4c2828190d8d06324659368125f7324a15340992174ca9b97d742664a03ad666f5d90d8ce6af))
(br 98
(k 8 5 12 0x10f4849389f26cfea3d242a5aa14a3557e0d2855ba2c204a953a6e1e484b10bf7eb5426e1e56ca99089ebf5ab436398c2dcaa3568a29d3d3c8af2a44d96a8158853a649f07f539e48689b7cac5ca44425e9b6a9e5fa14a3e56f0f20aae952af09b13e572ba33a9c9e0cea754a044154a9d2222a55d2230558b1e428309ec867e15abf2a64e20e85868548af2a502e77e886886afe924dc476872713a1e50285adb84569522c45794e791625742819d4e8521aa9408b714193afd3af987a4c4456e24c3ccbc5b919a5b9449a75c21425514aa90632961a2953ab70f2548a528250c9d3a930b163b94ae841a7c49d16a563882a6e93a953b217c85095452aa48c88b20df2b7020d3e8913ea988bf5aaa3)
(br 88
(br 163
(k 3 5 4 0xbda4c869cc50d1ec7)
(k 8 5 14 0x222a1b0c4797341d43aa847af555888519954aa91067c92552c9c7c8932869b0837cade423e49bc85462054315239cfe831f21ec39af51e86a4c1fc92b0e6e86a8e7e286c36388324c499cca19ba7f4347cb1e4ee509ba181dca95b9fc5b921395528118e152b76a9531365740d0d060a75b886a9d365b047b246116e3751e30a069623c4788f27b94224a1be56e2d62223d92950c94aa050a50d527f6189d8f9204fe4c4f95bd442054e16a648f930a04fe48441be56f4b081538408b50b586dd66263648c909d40a0c5ba9df32707d479865b8f924b2d3faa5462541928134adc5b946102b70faa33f881294a1be6966121a3252a192954095e1f264a5464a04fe8514632c9db08c91460f2a3ada9af986c9c3e65e16c538f929e3a852624c656a50aabd4785b08f2daf5022dd2b1f29597a5b4eaa5270f))
(br 135
(k 8 5 11 0x1bab7097a05f29b06e8f28145aa4889aa5b827af4b70f2a940a0c5e864aa4959885484aaa59331868950af137113086754af4269274ab25029315226d020ca817c89b09b8689b40adc4c4815bad5920eac91314a9f21a42a9d552b716e54820caa3ea24fd328fd1a592816aa8c0bda8cbd36044d46632f4456e257117e89b1257ea04496ea9514192c869620c13e5e9b06d0ca812e8329fd2ab7428c7204498fd3fa546386732d02790c9868756384a8ca7f6a86d324648ca671aa7f40a8d52c3)
(k 7 5 12 0x29413f1154906bd1f2528bd88b0c0e128d3325908f914a5e8518f36f7ca6d8e09bacaf52112d28d36102a354be4564ca5a92626492a4c5aa0546e19f849642495c2515f29393b9404fa2dc32704a9bca0b264eaf49852d32e712a31a222756e0a9479e52612a792d502e11064fe22d510227f116ab25460ca81324409928f13a514f26495b8891190cfc1034b92a221522a67f1190b1d86fd)))))))
(br 101
(br 153
(br 115
(br 78
(k 8 5 13 0xc51125488951b842c40a28b34a95de2a63b0111e498a512a49b3d7614961a1ce92a454a7c3890230d2a1068174b3c3b90e4066aef458e916a690834584b1a53ee113e0ca8f6185a9a432c65dea526a3a6825a91d8ca0546fd2869782f94515274cf6d7651de3bece3bd77595887791759152815e8979d477aec21d028b10e54867d9d7680d166b0910617cb322ac34587790230e6a0c2ef5da0c5e952294b68f5889e9412ee8abd11e4bd06b1106e14a8b1116a5106810aa504a0c65036f7488ea64b116220cbb4cd64459861dcb358cd4465864d45922ac377a9447477dbcc24247ec648eba5412d64e815184099c70a5419c8aaa56222a674a84552a67b7944479154a84098447dbdd25da0d270f)
(br 71
(k 8 5 11 0x88b3c2149549aa449a12b1081255261f48aa54989bc54a046ea4d621f274a4ca525a255ba1f43ea04959e8dd49ac6c2102a50ef2044098562832dc3c628cf4f8c543d4e3150f5487ea94a74a80ceb3b0c56cf10287a9dd28b0a9498549f4d24d44884acf5fb113a909454c314ea92d5921de26f11549f56243c74992fd03e9d43d7e83ecf5632727a779278481cc44a77e984554faa94092d40454b943388c994c29396f232ef80bf44764e778b50d22d6b2a0cf5fa1de679bc554aa3)
(k 8 5 12 0x26576b30de4c9262ed2aa90877783a8a0b84ae8aa6a9567a8c12b3d4d4fd62d9e9fa9c6787cb84a9418cf19ea384ac42959e5388321cac8a57ea23214f8295de8b14a67843a94b137a0d7615c831620fd4a2c50eef12a84962294a9192fd8aa7d4609523851b94222a372b8425546fdb7b3c2ed522ed46ef39cdc2c5262544a8ad152dd58a4c5b87874a949f13e464a91d217d52fd9f8549e61ea716a0d285538fd14e85438678bea73cb15163f484d6c1d5fb0715b7e83ea44e61f44aab47e994c34514a506228495311e4e9f1164244a91641bf4c22874593870cf43a89ad04e94abf4e6572825a9275693d87ac422c7e8849fb37239cd9e1528b87a9d4681)))
(br 135
(br 97
(k 8 5 14 0x812fa0c40a6e2a50652853a3e2a29c53a3c2a54e819e87d29a295068f13a23e6a1153ea6e221374553a831e526bd0834eacc4799e55447bbcc20f29342a044086524d924dc4067a1945290a938ad848a8ca4266f4d1031141aa562671c22329d5a8a517c8f3c886a948f4aa2c2228933834c44b1478778a57e95a612a5020a52051e14a3f6de81339841a4957e827692a577c556a1b444a1a4099c8a9353f6de1d4b50fdb79851533a3d92a3)
(br 73
(k 8 5 12 0xa54547ca12bd11d23ae154966e905edce6a478849599898454b853a2a502b113a0dea906f30af6620c267cc52abb17a384670fa4b5c2465555e9bc9684ec64915ecc415cfa8158b1c424834a838cc4812ed624745dac5c2dd15288a5a22ac58690d13d2aa1486a7ac518e7d5888514e992943389551a059e0cea0ba43b8ce8328231662691463e42a662695392d58b1c5485728af953a05c20debb0de3e8ceb116254a04c711e5988f5d87d63a0d7a79162348693c84aa9c4aac45ea6c4a8a758aa51e2a495166e90aa54856c266ab1408e925429cf281458ad0ee0c28122a775692b0d13152a3d46c9)
(br 103
(k 8 5 12 0x51916f9176bd12a28caf41830a2b6514ef945dcc4d99229b3152845a95d212aa709598a2c2591522d929b21819d4a5a9f497932324a598a2d4607d1bd362ed2a26c959aac412b27519351bd7699065b29551fb498a90a4f662a541c344a8955d82ba8d3217a7126c5d92ae11364ad645e895b9cd562233351f4bd02cba48ac75165ecc54a2944c94aa35aa740af3b458fd096794d84586f4d9e4a60de8b2d62c64eaf418a8cdc26d3a505fa3f61209d4195c274aa6715a36b84a08690e4cefdb79844d8b59d828711a2a82505d257418790aa650f26928a388fd276de9dd044f676b133c9d4681)
(k 7 5 11 0xa714e205365318a5da0c53881314bb298bb418a72ed32e10a963a0231c44ba463889748993c9a54e294a91a576bd11e80859861409e41029186ba4436761c30d22a4b7484891f0d2d9a54ec921a538952041eaf51e1de1dced66294b31022a57a8f21a152bd07d2f5df1547dac2a61a24502af102385223852ac717a2f442aa51e294e110b4d86aed06b1))))
(k 7 5 11 0xcf5ebf451b1431e6a3f47ea7d863f4578b1162afac84f9626f0c74fa4d531570b741d5fa2c4205fa2562acf1fa8a93558abe1ac9162618bb5e897b3c5ec05ca1e451a7c3cb0c43af5fa27428e2aa50aca962ab11090f2a54588121a9922a29759283197ea9546cf2f56a21ccf106b114d21d1e14a8b67bf592ef)))
(br 161
(br 135
(br 73
(k 8 5 14 0x28c51b3c22cf2c50cf370c92f67a408c94a8bd2554a374378838aaf48acdc8a9bb6158870cc45e9ba4150616738a0abd1f4f22f5159b87d20a95b0ac5761d4950fa4044ac55fa0c267414308fb619e9e5468f0812547b244ce26eb111e598b11d270d2d52611522950528a59902b12a696c31c2678e117b0547aed063845dc144a9150e18a984ceb16ea743e902214628fb3d3c94a1e4155526ec55c20f2a906f58c04aa9526ec557ac7)
(k 8 5 11 0x62a948e9522047d41ac44546ed151e82abc6484eb0e9630c795487ca958a1f225506a511e2953ac31869bb262a8b07cc051e11f0161847a0cc911e5f5483ca94a2b240f36147b0e2aa30a3375621fa6f628a90de9b2bc4d946570a91526f4db150212162be42a602bd16651ac58e2c4a52cc3be021022064e5751b9d3b5b08ab0d4a10a8aa0cfd578aa9067e95c3f4af1551875116c30ada8a142155e2144cad5164f49ec847e984738af2751d1502090c65156184fc9e714556a8b0ae4c8ea264a55a8834a895c9c3885793a2c2b87e9d4414974593a0d02a34eb3c2f60a1056798d5e2c42f60a2f56283378829190aa995e92a83162518464ae30b3c1c305154c27b419dd3a14558c442f442a62a9589bd1ebb))
(k 7 5 12 0x9acf416206d4a06d03216795eb532408126506264e64f452c5546cf5a84f59efd64c9c5884c9628f6789d020d3e6513e8109f408e6e5aeb3c3bc97a3c24e43458094511d38be40eb35aa91d4de42fd67d2c498498ef52a747794bb2864d867a8f22252eca5867a8167864c0613275184988748a8c5eaa4aa8deb10de67a64679099fcdc485de1d493a6aef84a7576e7))
(br 149
(br 135
(k 8 5 13 0x23c47bbc64c9c47b14434b558893ac593150869033d2d5623e458ad42a5631564a9c86aec3e6a24583a54a5a9f4939312a2329a54a8b86852a2d3a49c5aa2ca2a1213ab18c8953c99d02cf17a2a4fd1530d6483d864c34c7270b60c72d9bd4ea9588a913abd162c98a84c9bc73a7576b31254d88f12533a05463bc8927444479779fa4ed262a2049d102479e44789540992a31fa27693155380ce813ca8c868739c53a294a333a2d9ec3021491299e46291d161e4ce0ad1dd46c91163b8fd33cc5339e68a3143d90517ac3339e430a2ac91923147d41498a0abb1623f5156199cf34547842ba462a2cbb14119ee97c8fd708772947eb8411ee9a8941bbbe4d226c36b3c5da82c5829e4938772567a2562a3843f54f3d1fb1545b261a1623862add4e8c50a9588e1629e454a2a70b758e93)
(k 6 5 10 0xdd2de848e77e867b9d2659864c24b3578455861030967ad47e89386b25474b296109a5ad5463f48aa7a82d15cf271664f870b7526c7))
(br 135
(br 81
(k 8 5 13 0x2433d162529012b8812c54e8f04a9c4ba52a6a9d0a52644088b5299d3a2743eac51e4542b9320eb159892a9d08c99432cd532464a8ba4a4c548ccc54b0d0aa869fa14d3f63373a587ec64a8c364e52c8685463373b7c9cce8167a0c4088f102fd738fd45434949529fb6f6188912a8307d529328b1fa29a52c66962237393a059eb50cf2b8ce136cf0eeb10f970962384cf348b12560a930ae589055d89520a774983a4ae3865e4167a961a0a924df2a515a968891123ea4e7ab163834b0c4a8c51524ac55c221a6922a7d58a4d1e1fac315293ac41fa4f4fda5a4e832b886b84cecf409e4454c6338499e4498f2b10b124eb71512a1c53145b3e1a0c649d6a4f2c40fd939c4939b4cecf40893a92630ea546631507536c04195022a5154aa9c3a9154aa4d1ec9)
(br 97
(k 7 5 11 0x9a98d624ea3c29a7d8693a274a6cd6969b33c8c836902893288922a8f6488123cf2a71c226b05040aa67a4f6c2b113a8a8fd9eb74b0a0ac9054cf64279a5a4c478e11faa54e89d498a5152295354bede49a760225486bf44094b7ead59e8b)
(k 8 5 14 0x9d0e74e8e762a9425430a04de4dac4314528e262ac48652d36404b513a80af44e87962a95165733c4788123d622a5151589ebf48a8619e8a9256c28f17a408e98e8e91d270aa4c2385ba9d1fb0da5854b24c533c649330d2751618a7914e2544a952dd8ab843c854b762abd13da590a2a51510a7d232671059e8fa8f1692544ac16966f418628bd54cf4f2b1638cf1c2386de610f2852b48e98aa914b18a8510a8aa94384d2a93c87e9533d455930d2742158a15ce15482a58a795282b91521a0c214a99e9e562c705292b5156c589e4ee2c505379fa152771c2dd4e8bd13170aa42f5521dcf9416c2b147aef0693030ac5028c9de21a12abd3da9c4561a1fabd4ea4e9649c82d2d8e22abd324ef08ac3592a9458931266f26a7eaf45e8655887b53a7576b3)))
(k 8 5 14 0x10104eb0d9ee716a3f459b84a573c543253e192fd2d59e5981d2cf7ea741217ea959f5322ab373c9c24c64b3e961063a535aebf440906808a53862a9d1024051613b15978c9192b7c04b784aa9d93154784d4e28114a1a5027095c8f0969e5c226b7325432a7432874cf64a90a05fa6767d2c4f91e4d45251941a949aa7a8f2329e8b0ba6b68167864d162b2773a8c6e8fd415de28c678a30a541bbdfa9d73aec2d58a09370b762ac7)))))
(br 97
(br 153
(br 93
(k 8 5 11 0x4a8fd455064dc56a6aa3107430a59bc544ca32fd77a843f51e0e68f3f5dedd22221ccf838870fd32a5467ac477a86863f42e8e29a9954628c4a94d1ba1fd7b5984d0c33947111438494a659b8418839abbc67c1c2f4954385199dde22c831466767bf53ae711609d5eac41750a95418a50f252b54fe222d512a4d5ce9d4388705752889255aa7914ea1518b1106951071106d888d55846ec44636509d388b19ac340b29ab752a3c92d1f0f)
(br 135
(br 81
(k 8 5 11 0x2a487222709523862a8b1117087f27a64a05fa404a75495510f493862a9b0e13f62229ab1548fd143988c7a48a72a6b2691fa9d8acac10ed523a10ed59aa84c92d88f28480cbc405aafd0fd112698093a651de70c55162b3150ca5662b7359c455c25b1158088aa3a13a5f2dcdf0755a18f913a9322a1de815a8a91faef5099c255024556a29d927f08abe69a275fa8b958cf3844c8c72e85b19e4a9fd03590813fa944c83f86d43a74ba1169d22b0152ad48e9322666aa122a0aeb129d5a202549fd4a4ab25374b)
(br 71
(k 7 5 11 0x848fd88cac4e9de8b1923c92f1fd629b05ec04791ca4d57ab14d83ca6d8e1d49d4587f1e44e8f28b0f23bc7f205629b30d2c6392a07f25cad4e19d628505099c3e52a4b958ad0f95293a95458404b5889016499c294fa16488b74c93fac45a9e53715)
(br 151
(k 8 5 11 0x10d26a19e869d052ac61a3f467ac53a21ae5338bd53a0c39d3a4a94e2f542554d51930d5490d72a1c444be538428a764c346e8ba80a7526555490a742c64808a76aa1aa943cec5689d0c701508a14989d2848ca95496789d1c28511315106405aa4ea54294d5679e4be16b0122a404b5a1a750e8b04e96c5e28420c2f5429d2d8fd0e080cf58e7d0a76393a850bd16a9d80a1c428f22ab0144893153498685ea02590bd80c548090119562a94e8fcce9b)
(k 8 5 11 0x3544c98e9b03f53a8354854acc80a8516202c72753687093294c986883889151519ea9aa927536b114a21cb314212652cdd5283a68d51de88ac4428a1778356228954a1e7793044a74fe27ab110a3767a9d498951aaa10a159dfa4056773a750e19c31e2a871fe564546aaa48e8a50a52faa62a506cf4b13749a024544feb22a66aa14ea1c18f151aaa914b4b418429741d553354ea551645444a022d53a872b24f4b3095192acb762ab14082067a21ccf152a53a7f02762ab1102793fb3d3743))))
(br 115
(k 8 5 11 0x3f42056a3e47ed4ca2748f28f0934093a1130926a648bd7ea54a0a8a8fa4e865b0ce3f449b3d02424fd4e884a8267a188aa7676a31524999e14a65152445ca4453f3be2aa39b83755b071fc8391151a242b50e296a33f8ef11277a8e6f150835287f1f546cf4083713554854b862b3f1c2cf202779c22f45ecd6132f0adcbcce4bc9e99d4b39820d4b498a87d17aa11c29554bf53a10214b73b0bbc8090914b1577dbc3be2a14a29692cf7499c3c8fd52a02294b99defd8a9fd1e8b)
(k 8 5 12 0x27c638cf5a992a31aa3553a1157e9c29d5aa2c6a8fd38467a156a2744ec7c454f29f6e84444ea9682b522ac95196c4ec23a2536354cf2748a83f4a52ea74cfada5ab513a1c3155eb75168311e2a452952fd649090c99e90932c0515448a1039224854c90d52ad59e1433510614a9599e9628552fd0dd7094b154e89d22a8b13613ab54389b58dfcac909a290922e6e3542f52b096e8b13f593430fd405326e992102b53c9628f3f8e1132132732127ea74ba454fd40d648c8c227452dfb498aa944569a4c8d59aa8546ef))))
(br 149
(br 135
(k 8 5 13 0x7b12aa1095125a9af42f6ea26f5936c451e295aa79088a3d463249798c989ba23cf2674d833adca949840a547cd2c1924a9024fa5896b25529b3f83ca6c779fa8f0f37b0c71e6627ca8c778fe26d2521381bda1492a9a284c984d2c3f87f1f2a151936a95390d0dda1a4a9d0f2d52224dca7255428f5dcf40f2e10f3519789a9ec8b1fc848bd8caa2526862964a9d14ad524a4944a9fc8c9ec3849e8b5a8bd2b4f281a59430b53f96226d493cd450a12a51896c654a655db3c4f6220a770b1eb2544a8a2c7eb1c888c7ac90d64cc486be6ea2875909b6e89b21a63ded4ea1cc4a1be6be3e43756e2b4b551a9b371f21de2b5925ac466e8f1f29d0b5051a05fb6f88b1e9315)
(k 6 5 10 0x1fa287052c612b514533e124de2aa11454444266f15119a5bf54226c4154250d2a732127ea75ba3548f83841e8b1512a2553afd73aec9a88b8492d8a87305f8fc245a87364827ce6956ec56bec7))
(br 135
(br 93
(k 8 5 12 0xcf3d947350f646546a50953f88316d0eb7232ac8b15e845a94950baa32a24d4a5b2af4fe1ba952f50f4316ea28a916158c64f9a8a2a255fb0d1164d470c849541882a2d6e15c459364193d0e254a88bd40632877ea74255522554a2553512aa76e89eaa4a88b4cf6873505da182e9fcf2174f94aa944a832a5443cf552b741b541b54e2f49512afd1014ca33354e89d0993faf42dcca444c2955884153a8b25496a9250ca1ac4b244cf47ea23156e8b74445b8ef44c14a31014ca554246428dc22f4a74316210e6d4491570c44f28f)
(br 138
(k 8 5 13 0x539528909d7e844aa4ae4446490d54adc8ebf54e87286678fd0a92258f1129454add4e8308388a862554a5361a3248090154a0d1d7e8a928c64bf44a85f588c951d0dc21f5451429d095549930d5ba4c4a94a50c4acdd023f61a24ca53f53a7f2225b85ba22a728dc22249d0af2114e20dc2c7ac8a29455ad0c5a88f6ea1a20d12b73f6924dd1150c51b85f27b26e20e2228d45a18933251d7e84ea8dc228d432864354351886b24b27f10d6494293548b3166536967f12a275ba935ba2c113596e87f131acb1c3ca559240450df248602a128650d12dd2b92f4c4509437cd94988a17cd563a2dcbd4444593a63d6488931ac89397a86a9137a681e4fecfa1be5065bc5ad454d087498a51e59f433f6929b)
(k 8 5 13 0x4c498a6c26cf9a8c44254fe204a516e9325e3256f6f2da147cd2ca194621a9514a9d3f87916e8321a1e512bd4987f061146aabd0833f99536a90893f863d665e222fd5189d3256e26225e7d2059218e4f3c90d360f2430da33a5e5b96c528b62047f0f25b77e4d0a53521a595521b4d4bd2129af90a32bc449b54a9c979fa2c47ea22a325a7e9372fa88b11372f12f4dcf50a3f49aa048ea6b371aa356ee13651a966f192322334d0a58ccbe6f511369a9fb3da5b3ca489b5467a4f414a9ba8cbe6256419289a8c44649ab619a83ca32a508f294dd0d55ed56332f05e917378c8d51468f9ad34555aa12b3d14264a8e6afda584d94d51dbc5e9fc2c5123c936a70a57c8fd9aa755301)))
(k 7 5 11 0xe754a7420d4a4eb3c3a56a6e841d527e8225035970a75cf150c98a826b5d67bf4838e17ec543f440b862a9d73819d1efd153150e18a9ec4094e96a321a3742a54ae78a84ea32a11dedd26a539215bd06e77eaec6e92d12624e5ae912a518dd2a51249dcc3a5fabda0e2ac7))))
(br 93
(br 153
(br 106
(k 8 5 11 0x12d50431a0299096a54c60aa634c8b322c889fd0f0937428e6a14687888992f4aa22252d045394a6910e295114aaa450c7590ad65054a9923e3286ec452a33c6551a26ba444ad867c1ecf350ea9a8b30fab15e86f5495449c2f532549bed688cc612e70a9478b39c4112b3b3c066a2a4bd1462f5533d888bf17a5d036a74a0a8cba0f2a388a1c2cd0e0fd066f0bd17a2f5533d88887146a72fc4485ed0cba4467a839a8b309d222a99ea0c59922479e459ac4df892a8bd25428d0e8917a9e93d12addafc445197e2551927aa941a944191e1c36b13d41aa4b3589be630f)
(br 115
(k 8 5 12 0x3e43e52aa3292284754a8a37089ea55f293146215c287111419115394d0fb5d8087d8484199e4463ea321250622957ea644050a4d5414b52a254488654ac249a1d4fa25472d9dbab1131848670ce957e88cbf4989df09a1af42857a262bd29315a68934c451bbc4a8a1519ba1536b5ed0e12424a4a644b4514cd6443854a1d7a50c50d7a874c9bc47caa937e84567aa92a24ca54132fd4a974a18b16ecc6220b12f5df090bd7798a25a9513d4aac4418febd8485797aef7ed642c45f94ed61ca318ea9917aa1a19bc0574a946ef7ea94cb370a5152994192a06fadc3d0e2f41cc3b20e3e873388fa0c732540ce8352bbd4610ee126a90bbc418499dc870e1aad15470f1f2504f949a6a0bab156883083589bddf09a18418fc4c8831f99c454fd4a89ad560287212485facf13541909b28e6212b1a2afe0e9d)
(k 8 5 12 0x13a4d52acf1161cab14787ea6472ac68a26a3f533410994aac61abf112dd04b49d7cb3c4aaf5422f5baef0a1d652a0dea97096b14d7a2c44c94b312de16309b5af428c26d62a5daea628c77dad06f90954c97a14aa314a4895250532bf70bf61a22ca32548e8a14aaf451b8428d0e28cee142a349d0d3a2b43793a2a5de831222d6ef869622649e9548ca23314385b13138ac458858cc4f2890792c531419fb0d49af51f0f)))
(k 8 5 14 0x4a9caf94144e83190f096ab741cd2a4548abe42ddf24466ecf51811184a54e6bd2c5ba037d4d7a51a3c0b717aaf3dd2e8b4382bbc1255791f83d14e604ea4c7795f4d7cd162a28b43255fae71094f65a386a24154610a53be4a8a322d7512a3193d953598f90957c8c582a4c67a954679868dd254b328c5e96267c9428cbd778e16e8a11c2ddb28e1738e727add58949146ef7c87ccf4162ad8cd46a7434e92504f6a6bd379e4928955087d16243486cf6a61fe0abd24ae13ca4c5487d438a924d62a34787b0f99e954254c5b5c14829ba3746e93d82a54c7431fa9a898b768650ea2b312a4950e47a8dab0f))
(k 8 5 13 0x42c542f62ab516a2c59211f5ead5fa1c2b514623a259bd8ec98aa542d4c98ac948f919514a715274a766620ee10a5cf502af15e29af9a5963278ab9c3f68a4e8f90f7275e8a907ed2d0ea3648f90dda9a2c37891aaa4a7ea74a6897cc5930d5b91128a93902f9045a156e93953316a85bc9ca31f26e8f34b25e4a8dd4e86e9e4fe275469b0de5bd6e0f32f1462a3495ba04525034b308951927f0d564add0a29c9290d7ca5b5f25b495496d62464d510e13550a1daaa32863f5aa0932dd0dce9d064c3453b54c644543499434dac6664bc97a9af90b13a5f21fcafa8b3164c34445fa58b1c2b32f5e8e77ca762b0f)))))))
(br 129
(br 130
(br 103
(br 78
(br 140
(br 65
(k 7 5 10 0xbb23b531761f28b116bbaecd4b596a2a3539294f988cb294529775f2ca0df513ddae725cd252862c57b6b1262455db5d845e8b5408bb498714c54b53a088b0da425debb0929087b25d6acba3c9ca994a4d4a5a5852d4458dbed622d2224aa57586a931a8a2c489097baec4c502ebbe8eb498baaa2b1157aaa0416281a8c95f73f)
(k 8 5 13 0x1391965390d355433e46ac949a25c30c71929bc9347d3c5886f21d765189f49a1af728612eb52ec4fa3a1461a6aa2eaf472a69a93118735355de47440a8c4849770a2d4f1f14e21a7b5a83dce4758814e546b5af91d1773950d7e2ec8ea8e8b1767b24a51d1632d4f2110245ad52e50436a3c409ecaf9d6930499b4369ee4abb153272a1036dae86bf92a2cdf271aa30cb512e28dacf6759f62a67b25c51ad421cba5ab0c4b935619476aa2dde5042c6de24e9761091ae8513697a162bf40d464a23a9290dc184bbe6d624afba9a2cc323ea312e206a21b4b5a39ed4f3f))
(br 156
(k 8 5 12 0x16516eef4d4498e216ae1288e142c7423c5e95baf9bc34a5e4232cb71ef3586cac0daa73d8a32424857651c96be1eccb09f56d475f5a8476b6a98d5436d68b5f8ad8cba3a2c45a9c5accbb0ad52e25b0926a2b73584b2c1c6d628c51dacf61b4849ed762050965d8429481459130d4182b75f95c84496b612ab755452a57213685fa3c4794b214888ec35535aa2c4946d9085d0b25548522bb37c9c2850e29cb53d95b1aa958958de7134c952616e95d6c1bd6f255d84ab858614e52b144ac86c744d3898a9311da095353b85162ec6291d93c35970f)
(br 132
(k 7 5 12 0x77d1c22d6e9f93131453a2ea6041a8e5ac56ac7c27a40b2ec21ec9a8354f6972b66f628bf3696b41a2c4b89884fd7e7a81162a9cd506cbabc9c9e85fd967e4b441cf457e7b2b1421075340cfdde1475d0b53dd84b0cf465883106819fd4e4e52cb59579ec9c4589f75cfc93d4e6b25)
(k 8 5 12 0x1753bc53b142fc8f4588b12e45a4cde2956a2ecd517dab9ab2b77c849e9439390f49d75a095315193a1eeb50e62282b713e4b6825544f96a37d1c3851735a9d0e4216f0f2861263f5313d17753ab9354b61ee11479585dc7c87d0ea721aca2420d765064e909410959692261c7ed64849a8475165ad4f519ec9c0da1b66ac33d870a0cc35d870aec5197620d4f5345c7c90caeae23e23e90b85775b23afb23a1344b9774790a5a106751c2bb2420db2dbc936b68ba185f906a3040bad7e508bb284814194c589766f11f584499d7759f88f146935048fd668623e6a7115f9f849afc23cf66f12647a7e71b2858a3c40a7e4d516bf39ade4af9))))
(br 106
(k 8 5 12 0x46418cdebb2542126d48842a2c1b50a9325a928710c596c263e4845bc951691418f916b21e79959d66f11d23b2170a7224a18e5641be56e8b4aabc92919232790818ca0dd62328961883107090fb20d2a4654344af52620c46493c2512bd45a7c3151616e41a145ba567222e32464c30c59ca323147ccf55e8b2e9254f521030c956e2dc92a4c5d4de8b93ce4448fb2ac657aa1109212834086d11e3157e4842badd068b4887791d1067ccf5165d5090f21f2b46436919257392ebbc464ba4b48797c86bbcf22dc87cb5068b05bc7d0709448833e4485c23e4ba43cf62fce14986d0ae835ba2c908ba43d212424750f49cac9770b0d2aa3)
(br 134
(br 156
(k 8 5 12 0x18a54e7a14e2d4a5459a44a9162be85adade3a30ca505149d1c29d7a30cef1f64ba9d5a3ad4b518ccfc2ae4a88362a94a3ad8528c94a8a562d4c5186f52a3eba5ccb732c3159627dd68b0cb8e8854fcf43251d5191d4b85198a8b4fd6d6a2a3530de9a889b593e0eb37837916c9adc3c1475b3d9350cec545a0ea77910625ed68f53c9c6589f2dcc512765d7e7a2dc971464b85bd04c34ad7c22cd2c50a35a8b7368eb26a8b62a06b72b)
(k 8 5 13 0x9e8a3a5d4e2c53d5ac9c5ae4e0e32ba0829d2629cbb87c7c21e8b53c9c2dc42a4d5d95d045192628ea331448a324eb5648519e4890eb938a73ae7e27ea8a9cdaad14e51c4f9d6a79584593ec5053cfd8b5d14f5136a94759319385fa2ceb2d251d4f2b9fad6334d2ba62a82106a71469513ea57092b043a2d4e4f81de8545a9c49d069f75d1c42a96620b745a9c9aa7c9aa8c28ca73d92798853d066a29d6e6716e27c8f93a56eb0a79392754e62a0837b1453a0c62cadd7794489512ab70b593a0c938675e832d63275add592041cc67efb0a39f8a52fe3e1968fa3ad45e87d92e81629351bc9fbecda1b493bacfb41a9c08353a257a50440d1d6a18a36c74a89d69f52a2e3357))
(br 71
(k 8 5 12 0xbd10ab2adc57ea229e8e5ad252e69f3695f2622ee6ab15ec642556a2dd47b985d4de4aaec92bad5a60c92aecafb2c7c94320cf628ccb15a7b84dacda0a7369655aa2c9e9217b8369bd5a49562bb14e5889712e815ab2d7b271069a84e696c50a3a596ae18e8b53ec22cbb418939cd1c476622b44fa049ca964b518c92516acb0bd4251628ca8a32a5146610a3408b152ad5961b44a9848b5da0c295359286d5d93545afc459392c4294a1a563a232a7126a536d45d62aebd2ea36ab42f542555d9be4f53)
(k 8 5 12 0x233251190891d4df275393e12744a9caf9f69f3dbac1ed3e254294da9f41b2c0e67b1f66d23ebf5691920c3d9070924afb5790f23e939b493a1e49c87c7e9a790555ea0d4e9304195e5ac9c388b562c7c62cf4ba1ec3da4416a45388909392734d8cad58aa716a2d5c2484658cba6c658a9f07da9c9f8ca94da16a8314f0f5ea2c8f89ead4ba22c2732748512b536893a971947c1ee4e4fe3f0907b27d5f2510f93939369e4185d6bf282989394861e13e6192ad55aa3)))))
(br 91
(br 143
(br 78
(k 8 5 12 0x13f151adc949a941aed5c5a8aed06561ec4dc95863e4e90f737137ab8953551d92d070256c8cb0ca1a649e90295c26aa2fc379862d61a9b5281d4a7250f655cbec30f6d3137448da30c9ba250e6f5dd7c29cd30f6b5b085ac3412a53c8577619393f2b6bb1278cc341ccbb37b56af471221650e4fd6a21d864949549853974731bd66244c321e93186255aa5055b43ca0c356aa3958770c33aa4c30d26428f93bd845e8a7439bd7629d271df3f1d30f0bb879bcb51f212a87b0cbb37b542d63274c34f62a30d12a2567a25477a5a44504a0c35124752a586c70f13f2331d1c341112c3b790928ad4495324663a1334112b3d0e23389948cfc288e7617cafd176b)
(br 106
(k 7 5 11 0x914da244daec0af419ec2f67a4aaedf32513e2c50226c4b642934286d2f4752c41b65ac517abb488a38dca1c9521256a3122b12ed2a28c4f92227c914a8db2d0da2ec2ed7b41489bd13090750ea595190a27a8c975425d839d5c64a8d12c3)
(k 8 5 15 0xc3251f252c9c5358a49526534bd1415ea2484b16aa232b152a6c21e4a494f6bb0a5d55364589ed0577471761175b5185886d1474d5dd5ebe39b0c13587a9ed619c176d28510a99a0849d6b2894a44a9c5397e991865d8c3538bb29d4a5b0b1b59412575d3ba44256baa66d652a8c4583bac417ed6c51d97eb58c97928f21147ae93f4d6d7191762d54616ab10a33289edacdebb4c851a2c1bd3612ae112a6fb599d1341ab8b125a890339be825a902bd2ba1866d5d840922571866d53a942972d58869a9c96946c3a892d0ae224de0ce8924d061bcb5a2c976917622c61aec7a77102a3a0a55d30d)))
(br 98
(br 163
(k 8 5 12 0x139464425222751229ce60ef3ba4436a3c4c87b4ea257623290cdc90a1aa74d8435224ad5e4e9c48ca433710d4dcd526f0990bbd166f0934e9374b423df253a76421770906d49a9e3213afb13aa78ea844dc86ce5093d93929c0db1947cdd364ed1d50c8c8409b438c751f612324e5d63bd330d0fb31cdd16b51765763a0c2a6c666e4e48ec6484c85aa4842ee4f79122528d51165d44ce41b4914dd4e5a88b245f7190e645a661a83)
(k 8 5 11 0x419f21268120c6a8831066f86d6e72257391554eaa3219bbec9c92126e4b61b39adad49baaf0914e1f31d9e88ec3c145f28ec9c4f48ca4f357c92b55e3b6f4e93903ba4d7efb425aa3eca691d53533310a79fc6414a83266b61322fd1624e7f1d08344b546f3986dac4b437a5b0d2d31d9883ba745955d8691d4ed5e4223afb5644b61a4753729b0d5acc4a884fd666e067869775babc8512434419f6890bf3edaa13efb2d47d96a8915f4195f3793e9986d6e720b14fa9e333b))
(br 93
(br 163
(k 7 5 12 0x1b465b2ce57b1909dd957b2114214ef9428308db394ac744789ea56f94741b632e9539de122194f9368b177c6429d1f1d139ae853b4c539be4f21b0a741635d18633371324dc53656af0bd538912141b6329ca74a22c65a8f3784585d2b92d32a444488f48af47d92d45a54162654c8264ae639c83bac6328508f8e9b5070d23226c4e97c8ca4337379392769bc642bd1684c8506d5)
(k 8 5 14 0x41a1a10d9ca163b3f14e4750657961112586731d1f62254e2c46f23a6d4cc351f2713f1bd3a25437af43e4be37a74a3938749259ca74619259cb561e3542664e2651e2f5ab398ed7c5865a25a41a651d7092d25a4b54f0f74cec25a513691d5e91d709250ca6995b2861e496bf271f2226333f0c34751969cec75a76af836a9d25879bc24b0f11992d7e4e4667e3a434d4f199dd853a24a22492d7e4e6f24a9d9259fa0daa14e8f12724c4286d489121dea545a0ed73f087d6d2a4fd86119289b54e1226314a6d28247a2d0612d4185ea254f0f12d4e61eef37cee1a495211579090f748bd3bc77b0e333b0c30da5057a6f1463697a658cd7e6f51))
(k 8 5 12 0x43ca39331d10993a3a213277493b92823e4f1d1d30fb0a7487cdc95a5a4ac7d99d2d9891d23b479c8eb23a20cf76b23b5113f4eccee109f476a34d041cfe3a4768f394487b083448144dab0ced3f2774c344c8d58e84ec75f2494b525693c35d24dc1268f4ec9e1221a3e63b3f0a75a5f224e1214f512642954ee986c9ed625b0d25b310489961a4b6628912726e9d112b586ba6762644ec648e8fb86b249084d92ad58e88f1d257a5475a32858695723a1328512ae986bac9a42475accb0919476ae3ac52c84ae9b4e9bc8e893ba61a13ea73988ca748ccdc7792a1bc7344919232e938c3536b5121968853ec7db563a2d4730857d96a465922d5d25b86a0e8eb1))))
(br 97
(br 143
(br 181
(k 7 5 11 0xa72146e942930b1afa5c428c94992ea50f2289314294112ab143bbc428851ed2e2627483aa9cf23f11d1b4ea2c61e7b01b5266b1f91d4d48ed04f7514ab840a749a2429d0f49d45c222d358c8a714e25ca7428b11b52ae10a345857d2f35a89c5d30d1195089fc6546d515d25ca57c837cf42954629c639ec8b1beaf317783dacc0a79ebe489a8d5dc223b31356329d)
(br 169
(k 8 5 12 0x9308937a6c928a74959249427b24f226f4d13b255282629695d8ea721e09570a9c92a758e9bbf84d9e4b531c98a6e18f3764a6a4709b9096a6f1262d51224d8e4eb4eb626ae913570c3c6ac85767b18e6a8872b31d4e88510ec7298a71bc3bd122256a1ccc7539e4928c798b2431d0a31cf62744ead53645a969610f592de26d4a17c871166faca7437b55775712508929697317788910e9d112d50d663a4c2766a9baee322d450a744a98e31c53a1c5ac953b5914a1e58e3261a2953b2d1122254264b5536a3)
(k 8 5 13 0xbb0a5968224db510f952cb6b6a306d16a28d34f70d2b228ede14b3528e4a9d0eebf941ab93712f1904ea84ba9b5188964b543c97613626df2c714b3da593d16a2884ba94a0c3d261269774c342cd2a52d3610ac926a97295622144aac44661aa549b1c2d8939e92150b545d85dcf64a9d3d8792944b85f3daec4f6962569758b1c4d8794497664b5427a7b5a88ccdd3d5d82547abb9a91952a76ae21a4ba9486aaf2b09bd5cba2ee6a1e54a2ecc727612ef2962bb4d2af3595c642750da890d9589531c4950e9dac8c74349d9689d09d77a84c96aa6d475f)))
(br 123
(k 8 5 12 0xd38689b6ace422452a8e7227c4d8a9cd57a4fd5d3b19093b09ab2501b499053d3d8ec969cc427c934a81e662956493a12a936ab8412a92d7c4994e70d3d8e385aa18ed33853b398e89c83aa95594e42955b253cb1c1eda609b9ca95f627d469d09f49b56433b09b4993d3795927c37a72e1050a75350f2a5778fb4f83ca7e76a31573783ca7dc3539089f2ae5d996610b2974a57793ea31263bc6f5d8a365849ab4909d6ca2ec5ea2486a142257a65a8d4e3337)
(k 8 5 10 0x37abf19272127394e94d25b3986c3c86851ce49c93947cc49c92f0d8e828526a986954d3a6ace64b3f27629672085274a5a9ce64a1c23ec8757908bd484a3146658ccdc9c95f9f858b1c2766b3f18e1b45dd7cde2edde177599acde4a3e4d534c296af510f9af89d13a989b48689d4c4daa76984ea9ca68d59ca4dc33f8e84ed5c18f695393695a5af913f1272513244c75364ac52ae63bcd396a4a3bc77c966f535dce61f3d)))
(br 79
(br 157
(br 98
(k 7 5 11 0x4ccc5390b4a666224c49a0451b567228c539469d0f653b1df31d18e6a8c752852a74aecdc56d3a275aa5bcaed5c38a3e6e8b0c7a784ea6e8baba9df23ec47a8c51d5cb144825e1b471ab59116378ba631164ea3d332121a588b15a8b59b94f122c721b214e54e1ab37146fb11d0db4d7ca9ea319)
(k 8 5 12 0x10a937cc9c7084da15f2c70e16394f7cd44265c21d6abde56174c34545d2386620c764cc450ea250ec2f98e89f96c49b1cd516623cc7498c712231dab4d123437dd46320bd2149d4192e23c9d55cde990ef4dd1eb590853d5c96a642156153a56e914f5bdf61469351c2164a70b1cd5b4c767ab12822ae49b4e721646aa664e0b79bc36a4c49b1c25436a2526d570da4126d31a6c798b24afaee27451b56b69889324ed592ce63a3ec9d15a5e847b853a21c8f276b2692867d94e2722f09749af4d526853b74a19ab693a86f24cc735562791a650d2624d6226eb7d0df626d3953a247094311ebd6985d10c86a24434deb14d8b126a6326e8e93ae151a6642f7))
(br 169
(k 8 5 12 0x4fc70c74909437d84c8e953c9dd648453c9d9632c4c5d626ec765a9c8cbeea232c1be4eeb3a91d9eac49b8d59392724e830d5848d590cdc4244ead64ed33d89150c589514e5c3377dbdc8496a50d391ab55294f61468309ad5458d54d93514699424d3658e14e46ac244e5062735b5ac747dc667e0d5adc243ed1213627516d5848cb117554cc8422d360db4765c666ec50b5529aa354449092d56271648a74fc102c984a8c19309238708dd06c749941424e910949e046396b4d14a4ec95a62443f02d50996ac4e21d5dea33589d12584cfc5296b4d24a205924849d17a896983699244b4dc2629ec44a8d1612d328639ec4f6b357bca9c8498a35512a117a628c920cc5226ae8b15a18ea55e8989369a34c912fc2958e425ab4d498c9122bf16a9aabc2d521a1a6a7358c95371f)
(br 125
(k 7 5 10 0x50c5aaaa2d6c29d0b148b544192d354f64ad1ec70eb29c2d592a8d36623567295c345a9922d4c9434d59c875a744b6b6c77c8f921a8f1416ad0e571d0c732e4e4c42c4a75751f2ba68b5244d532e863250d3567319)
(k 8 5 15 0x1ba418c584b5416cc22d42b686618ca43371361127c93231612d526e4dcd562a2e8616a325170d1414d63e18b3925b1f0c59cc741d4b15564f216a8e9484539aa8b869cc13cb530cdc262c52625766a618f837a0cb515fbe8d5aac264ec73dd6c16b27588b4c348cb5449d1953b1caea3a14f695761a8fa686ea4c4248cda4da0af93a5b094888c8b1b4b7642d5a184b14e9e896c71aa9b18a119539461a6aa2eaf2b1061371d434f615174c9c649f31d090b550d958f9484a8a42545d30d939ec529090bd0ea99909e5ab4358bacaba4e49e3a2327509395cf2a710d75a656226eb0c848c9372d8f61132157d749924269a9d8acb))))
(br 73
(br 163
(br 71
(k 7 5 10 0x791ba5398c0e13ca9e3a9514a20d5e628bd265762f54e6d14a4648cba5623849dbe49dce49c88374c349c9514e5062c537a596995c654e2c44a9ab2b84b1ca185bc5ea2577438485daf45786d5dd4c83176954c86d52d4f21)
(br 161
(k 7 5 11 0x4ae321394ec65220f75892ba7a74162dd959691dd76d5909bc908d3a985da44ad8b35d8b30c52eaee1209a1c2bb2fd6c5da5533216a85b21c25d3abb9bc7c0613d9b448c7ca9c866e136990de38885419ec38838a5b098fa44212dd4d9090de9b3883ac25061bc711765d4ac85aaaf)
(br 61
(k 8 5 11 0x11923a8cd4c64c348c966d5176589219b8732ce1a2843b91958aec4864eb36a88c9d2b10ee4ac258e21aa724eb31ee29c9514f192423e64e4ee3271588a514d26ac58ac7a79bc8690d163096384a8c75ec241ccda0f30d63a9dd24843b92a26d665054d58c2426d2290a65ab1f1ba6290908b38c352e4ac0db4b4ad4e139a0af48b38c344889b6e845a44e2d53782b4db19232629ac9b0c78f8294dac78c9841f29b8fcf66e0489b612d51620da91849099b862c9cdec718a0e2d584a0506af)
(k 8 5 12 0x3ac41abca09627591f0de36a0ea69d0577d8998f870a656625c2d95d4f0d0b12ce822571d578959c4476966b18b098fb1c9d9f62f46d8f82963e59c3447e12c708697a6f588f946542212710da8357b56da1b4c71ab1f13a23e959b5ab196e88fa2c22d2275a0495893b24f93a63ec7538418c57586f4da449a81e4aebb0dad58caf4355538c8970db2737bec3ad0223a8fa6c7cbad8e1d7270eb63902c59ca9efe53))))
(k 8 5 13 0x27447a1b0f4dc232919f8e1112d54353787a2c8e9694c4519a73928635673215f88692b7c90d58939242147214895e9e990b128546a7879391764593943cdae11f20f248b8672c72730d3793f1c22fdab4f1462fdaa1bd62fb081435621f3270c640c75c225a8eb8672a7a8b1453a9e24ac70b0a546d47b84929ab4fb494d25a98a64162a793ba61a2d2f918b2d08f5e9aa1794d9bd63410857c85ea2463da52d74a9e1f3d26234e723eca793870a8c0aaa726437b1c16d46d54aa636915198b2470ac26a8709bc384dea76395132416e9ee151ce63a09d9285298f253d899a18e150e9e6f1359287da8e8609958cd45386f3bb846397ad3a7a3c4a939136996aafe42f7))
(k 7 5 12 0x11d4944d9debd14e9285a92d53c3d36778a194f7cc74354c7b4c644d94e1bcef5ac868eb114e4190f4d8a7b78a1c3c4ca821ee1f0d242464ce34c8ea324f9f8266b67b87a749b9379ea4a24ad34c94e8f5e9374944c66a3e44dc8519a3a656251c1657e4c88ba3a6daabb26214ed39c8afce4308a764b4e3a2d29b0ce14a9da1847a769ed328e6386716b4344886a6cef4cac413a814d8ef4cb5642f7))))))
(br 124
(br 103
(br 106
(k 8 5 14 0xc349c1f69a2853a53450db656a58950fa830379875f2dd2a2564f699ecd420c975e838aed3a0c670a5587210b792bec28e6a8389d9b423cbba09419d8bb87a76422849298aa31ac1d526bb8f8a6cd45b8bb0eaa8848c1d6e8b4e82de0e8b3ed064ebf1514b97e4f54228d2112a619a88f8af26aa387a0dc221efb1164a8773ec4aa2d3abf09d9290f7da856f2d0832bc3ea8d322027d1254050e4052590af427ca3a0cea0973aa0cbb2d5085d93c4954217a2aaed06870fb10690d05265451621c3a95136954484de0e526715dafc928fa5091f2762ea8f9653f3f41a8d3b19)
(br 78
(br 140
(k 8 5 11 0x5d93c5454947ac44794653eda28d3f53a845891e162715da5c9a94f1b49fbeca7a6a4d67f7f38927a4afc162eb99a7626b3f1f7472429a8b1a3ced1e28f330da7b1c33b5d85f88151a2cfb121a38489c6ca48490cd5c2bba9a0cba91f90890beea22767d25b752a2aec85062bb3527751b788f15d205460e28f2ec7dd4d62831764ccbb58a5c9687726a715da7e5064ebfa4d0c276835d89095999aec37a0d6208f4988f122bb38c85155f8a3484972765d4b1a1afc418bb58cce4e20ca9a6ab117e518a39dc567f25)
(k 8 5 12 0x16c3ea8c174eebb23a28e4e2ee3f5325c30c9ad4d2a4544f673539f8c3266a31264592161a557626b1f12138850e665d4aaed2e4e51508a996661c315a0aec26546458a31028b9f8b9b849e955775341c3c2833349a4a2863a23dc211da3a2c935b9251c25bc76a62671526623c9f70c745bc944ce2a2de4a6521e51c7b5bcb56225c4ba4c54c95498a9a4dc25baec5b897126e12dd2a8f90bec9394fa1a6a495353292724e8f23a928c59eced35508b70bb5766a5bc7c2051f21eb74597575887a2d7727a089093f486cab72425d96b20424b65b5add172729e9292729f434fd4224e5b1d037d052650490c3c4868327388a162cec2d70f9394f8e8bb909215064b35b793f23c909cc5050611f4991f37d04e2bb0e6475211cd26fb18a1356e49521242c5bc9254844d56f4140a2ea6bf))
(br 71
(k 8 5 12 0x2c525053b84f2106e1083709e5631d17a2f5625bc840db4b5b856cee4215d9acee3a28c56c264ebf0493a82da1c4ee42991331b93f20cb6b15e819cab2117e4d4a7909244b97ea31255fa042f94e7956853a1c56afc2d86375ac424dd67088193a8cfa2425fa64909255fab451a8ea136c641172153881518bd0fa9128d6248451c9c4aadc7594719508b716224dc25bc74568bb0e656bac9694f2ba456319272a194383c85f63ec45c7424caa20d623155a1f422e6b1d83cec2c4ad3989953ca5c963b3f15a22d6e1bc8b398ada08a12c4b72335196c9d7f53)
(k 7 5 13 0x8b49c186ad3cc8429c53a4d8a50d6e29c9a1061e666af29cda1e55a2de4afb16212a58cd63e1f6a714948ac452d26ad92b244991620d6220e7da4d5abf23e3aeba534da2fcb117e58858c9ea34d3e8bf12157b2c5fa4d5b190929ad4d3e895232ad2324a927464fa838784ed3587a1252e4aad6491f107193ac1acfa990fa8b045c7d193e87556c957ea3))))
(br 91
(br 78
(k 8 5 13 0x54c618c354d765d11524f19a393d1234770932b10ae51ce108b5ec5496950a3255615da2a22c47cdc2aa3230e5b0fa9919a39940de939ee1e8a915708879228b11d459ec3d848d1d1e6f5e9414541b68f19748bb14e233475d91d456be8f0a9aee3254c3bc65233f1374ad5326e95cf58625b3d456830f43887a9c50ca0a875387aec50d7649d4b4de8e3ed0109593aeea68f90b4c21ebb1873f0de8f4a847c8fa1f535d8959f9ec3494e29e8e0e73d7486f4aa3d7a1d7011371511d404a790923470ebba887c7e0e3ac878a775d4e3b3f43a841cd0228327122466a73f4d8399bc6995d1e34c1b4969b09bc9602102205268b8fd4d0e12619516c514627e32d4d170109a19c4d3286f1a481b5c7d32bf)
(br 155
(k 8 5 13 0x19295116bf0bf1224aa0441a16a73f09b28d924d41f5ab3d5088b5fd54142bd909d615e7d458bf1d68f9287d11e9561c041f69a2bc9ec868f150da1b52a23e7d5192147d020fb32b0ce927f251d62044785d31db61f212321d68f90c04508de3253645c7ea646450c848c9d36f1d28c845b4e423ec7da2d1e4fa3a9c2d8495371f5fa1e10a7dd0c2453e20c51df68f42d343290957cf64954a194c91477da0d0a4d968fb0fb4269a8118641a14146fb41a94ba1f74d121244eb5f8eb648fb2324f42dbed22465d6571371fa6d7c928a590839a6c87b26022bc40a6e3f5319213df7473eac42669608b32a4247e32995f8909d699508484c618c8f36a86120a39969b1513257d0220c8152c85f6c5)
(k 8 5 13 0x990fb1908b43b2426516bf21e48555504459471908b43b263ea724a2331fa687d23aeb43ac4458b18c8528b6c3e87217d89322c45a657ec509cc3e861a6808bf75c967e34cbf3ac808eb4067b43939191f484b144650a3684ca54b12a85b232929b67e3ee86bbaf91522a71176a705dba64e8323a74a961d32712b1d0e24ac8576d33ee8e1f7212128090104aaecdad3126bf8e8eb162a7386333f0bb588c512b015084852abb698c50fa935fc9c0cab1429439c98a2eca79e85530e030fa9a3c5186d0a3959850e43c43e7f3d21ebd5090919287a544da1d0621d7e48442c650f80887a545061e49492a8e32835d90914793bed8ad5)))
(br 97
(br 143
(k 8 5 12 0x9b272a512a26d4e2b4438874ca6e6e8103da1c3596693a588757d36c71325d8519f4b349b549e93da0a3214ee1043a74a62c5674b07b21d3a9b6384aaa471202439359087d51c6421d76548a310e9510e9d4dcb5aa10ea352e6e970d551863c7445d4e1e22e6e274bbaf84e9eca313b5f4d8d514643a741472b6a92121d3b0f0afa8cf628d37379a839d2c4db1c21d212427b0fa2ea8d26d52ae519769d8ca844d91643c58916875195d0a736a8c3d843ab546819b8971264d4afd65535b26e25ca538838ce4439266b54d2c24c53ba4a224d0e9b639190db35051aa4ea25ca34391929f2d1466da5a4daac9)
(br 135
(br 158
(k 8 5 12 0x5da5440a9c9597629cbb90a844aeda9a92d839072a229c4091d6d3c9431d14b2da98a512d404cb47ac45eaec9692d9f8a195852d4e729dafa6c52e026a84aa8450cd53a0c78ea429710e5088eda6ca3109552a3a4769a4b60f4f9d8a709ca9d8e7914ea11764994e1f495102a73c8539773550c852da9aa42a52612624e76a980907126a11161acf62ae4ae0e5d43a544e52653d393789350a3d7615c9b11f2d11e4da5b3f2560b68703cd86425863a6fabced4ed3)
(k 8 5 11 0x121255273b2935323a4652125e764d469c1e569d0714e92b4844ecd52ad52424852b23b394e8a7a92232a4a8e9b3b6394d2aaa6cee6f15053d5c24cfa47d366e55c57c49b4d7b390afd5c1a47547a853b3516d1ab395e8a329e4d53947a853b3b9089ccde5b0111e8090125b0709b50a3c50d2d0e4dc45b949b9ab390d596d4d2a1c2384fb1523257e2aad11e4ed07639ab2d4754625b0709b9b895a8d92476a654d774d588811c24adaa6f25ab120e8711d25ad54a92c83880a6d1e1d496aa52a4644ae733551a853b33))
(br 155
(k 8 5 11 0x4d5433f1364bac4192b1afccc2be7b6391e2b52d197532a625c92a6ebe47ac41468f50a766613655c9dd2e9e6f1469f050b1d0e5889f51a3e03191334f4fb27a4e95780a84274aba86022669758d7cde196a709d9d947014f85193928d36a12a612ee129ed39ea9c398f2b09472675f4bac428e324d8bd2b29d13b570f6564da29eaf351394ea6d4213e9329da70147c8449a8251d6d29a12ecba397f2936d9dc64498cb99b84275421ed334b9214dd7cde55ccb13b63ba465c848c92aa34f8b120469947410e98ca4252cfb63d1c7089314a4da84af94b69aaefb90869a9426ede35d7d49638e151ced1f15)
(k 8 5 14 0x976388cd8496a4b074e8a71a68c8d3232a112e34d4ea590a74485a61f73d58834e7a7d99c698d3709ee2ac7a79bcaba421368529e938a9196a8c710e4ab4c28e2afb24251c653a9f1218090141d363552e22b470a358a42e17d8a998f3d0a7808b494d77210fb63c5414ec70fb9ed863a2034f90d1da64545dc0480aa6490a14994ec72421f6c7169a7c86c3478ca3c8388f24a6511e41e426f7d82863a6d69921121a3c648cbedab2b1362bf256a84d93a8f14e47a3a0d97f4ed3e324044f821efb4fafaa48ecd41d37f4786a93a6727c4ba5663a3e9f195084ee3b3519631e77191aa12ec758d7c2148cb56b29f64ccc5a66a99854d36fb19333848d3027a6d47aeda7538e8d34cc998a151a762a21c5b0e92c6af4714b51c5413ad52d858a745e93ad54bcce333f))))
(br 79
(br 157
(br 155
(k 8 5 13 0x1845fb14aba5a2744b49d5f8bdac9ae4b011365094755da609536d8426d4a34eae651a62a506c7318295f7250bd3cd85475884e9aca129e1bd33470d6a714229da65f17e508de53a4c12616cdebf09d49a5e4aa50a59285292f25968a10bad5ae9e60215a29e7b571a650d74ae8a134d4e2bafba1a958b211d214e812328b0ba5ea6d2229c749f72d15d4984da833d52c958e22cb88a14d8a92ba93698a174850b16af3d0d3a08570c4d6ebaa51024ba4e86fb908c514d8cd04909525054d8cc94529265486562bed4715)
(k 8 5 14 0xfb2021d6852b42b4854984296e8f692d2a38eb51d62a77d892947554fb539b462afda71d0933144aa9ed2494a77dc8428d8a20c20d7ec58e85f29d5a48424cf2b10aa1332169c057b190a32028b2a65a045a4e9f1529e92c063214b2112a45a4ca31498c851ac432cce4f257d91518a17f013692319699412ea56453a66106b12fe3b510772b66a49a4e31b7f14ed3a3c851f19b0a74465621ac8ad0446666505198ac952617f4f315a609b8aa333304ec66664645e9194eb4e2b2530835a0d471473314f3590724e41c8138ab54617a8f25b0724a3a8a94290506b113626d020a26b3d8b128d06c57d93d48490a667dc644ddbc9285bed2fb9e93d24aa5136d39089b0f690bee33270eb418c93d88f69d3d4ec72024b64224251a0c518a3a6b145e933a8824e4abd90c0632d5))
(k 8 5 12 0xe911d2f666cb23a74996d30978c85396c8b2436169a7429d3564890963091d63251923361419a6a79388c9848e96165ac42f462a5d972199b1c47c38c853a24d9222c95c8632d5063b2dd214b394ae7a4247b3a40e95eb1cc2c91922133d4ddee3e32c4cd3620d96b106d53ba63218a315a6cb1095688b2c450895a855ac53184a917432568f498cb20211f5d62a8462b4c6b690e90a722e9f3969829cc5328c56a9eca7a3d433d90cdc8a8bda9c31d4e29e731d27263c567a31c18f4d968bd2b250d3741d34a6d8667152664cd2d4e8a729a830a965a873363c7416e664e82f6873363c6562fb))
(br 73
(br 163
(k 8 5 13 0x465660d3b7cb496bec74c65769d121243195db542983e8b2b1119389a6bd3db1c4a9196a94f3f09925daa2422650753296c7141a596358642d58c83a474cd452d7b39b0b1c9692b41d0e10f39a5b559226c0f2a190d0c204f61d6399bd363725c64a8250e12c79bc7c2cdaa20490b54708bfd2d8e4cd216aa0e3222aa90939f69ab11276397a18ebd8c8ad8aba592af042a9d8e2be9626576355371aa584a5b1c4dc866f39136266964ac9b9b880c65aa7350874c640955da64a78e8e18c9b45389ec557a21d4ac70c741a56585760bb3caf44d976e1bfc85a62c458c64152bb4a907071b794e7358ccc8e8a73c8386a71d4a9b5f68f)
(br 71
(k 7 5 11 0x17e6b07e29d0ea934e5b0f0b131ca7879f618e9d5f8c52babd69c745366e1a6a1a1cb10d6bd63c54809424b53a4cc184d715638ad31c90921454aad35e862a6649e030f6ace41e54e5d8a348463895a7853ba642d39e8589a61be1ec729a53943a0cde2ae1)
(k 8 5 13 0xb30d31a76f968971a6e9106878caec9a83154aa118ad3908c918ad38e955142671923266e7b8a86722a7b8cb1c254a34e817547196acfc519929e8a7628c91e5624652118a5369f159b89726f1514a588a5439462668374c6469853d768334ea69bcb49c92ea14e8476ee6b1921e5363f12d8385096715a09bc27a7b8a86b2c58a17a83a0896c1c4b88738a8e667d0d61c26b3d86b1f546a7639192b32d1064baec4d54690b1453ca7d46322f6430112e20d0e4b69e1e4a11464850e63242c52ecf5ab0f05b5888798492a021d26b8c9b4389011f65b8cac53a2c42962a7104bd0d4b410c612e9ba962b256389d0c6485373d0a145b143691629f210db2548c05aabf)))
(k 8 5 14 0x3cb4ca329428d4a8f0a7a8632d509b9289b4785fa6cb36a9ac1a66f4d830a84bf0a3308a94197e4b6a843e669b23243d1999b567e117191258a8bf0c3390c74b97e59968c718ebf1064055b99c3cca495332665d8ca6c0cb259b89ba727d2b69bc958ed352a74879255f883c3c5fc954a2767e232454c94650733090a6d7e64c94a3883a0e1e09183a2b255fdec622a69eb1106929322b4de15251da6879bd7a14abf14a0de8399c3c24a74d3c74d4d7ea92ba26ede43c494b3415eb4c51d3250c99a0d47b2883184a520353a7c653a48452a6a1c642bf041a955225c80a65339ac3c196661369713abf25841cb54b196aaec26e1e13d0f116c934c1e427b261ea34090f4641f5a6a54e86320420506a92844097b1904966a7d9bb4d1ea7))))))
(br 142
(br 103
(br 106
(br 140
(k 8 5 12 0x1544cabc809065469250d16404daa506f6185523d2612671528834956e1332f57627cd68313322d7a27586a12568090127e6a0c7431e57a97aca1c1334b3ec6b1fa3ed3f4149836c049a93326a5536a75762846b45afc26a9d1129743c92844a5ed2bd5d9250d6bd097878acaf666fb1f64cbad06b1101448795f8990f2baced062843f67620ea26b4583e87d4e8809ad32bf14a3d8a5458550ab57998a592a0cdaa3)
(k 8 5 12 0xb7106c50950f341758c351ce416279a884cd8b212684fa6453e428b4189098d2a9712a459326189512a51a4c99828d2b5ba0a2425c459bc45a0cada5682997094314bb68974ac7c4a8a5a256f5b2765d82da5d1622d3b51ccc508634b92735c94999c2c39cc3c4e64a4c94b12a990b74ece6820da9909936d2c31532504fb3b519353f4529394e880bf5326d1014ca55760a137a6a5bd5c5b8a3284f24cd049fa764ee9e29ec528e970114626a39508a1629415bce516bf0bb08fa4977475884aac56e24c338f229679458790f35741a94e11160f70f4aade72fb))
(br 78
(br 140
(k 8 5 14 0x41af420ccba3a3c19761aa8bd5089fb2d07531060fab74592528e2657a8349dbc1d57a16d99af68e5a8bd0a73697a27d6f44a62831592b4949a8da2e83ed2ec27b12e2ecb59fb2c8e24c1f516b55bd642656e1c44590e7d5294222c3d916991fa27d325d13f22d325956fa5cd43a8714f87116a3936a9506a30ce32c7d88365ccc4fa8f2bab87ddbe4a26441926a512b92a7c4994a5667e6dba865ccc20ca13694423d269f9cbdc4785aa3ce22b492a3c939511412cdd6864d4b513b47b86ae1d47192a0d3e12ea524a418839daec99b2ceeb10a192c52ced060e2b114937a6a755d839bed0d075525f686d052628c5a96c4ed0628d32eb08f3f526fb4f8ac9240aabb47925499066f049083759f639aea9428c4d64a8f5d92699368576b27125c315062dcea36a6516bf)
(br 156
(k 7 5 10 0x32c2fd6a991335f8a39686d22ca3509a45e88b17e6d9683697b27242b750836cb532bb266242b71c2837d84994a7108b28eb6b75f8a30bf7daa30f9688b11622d772116e6d0955daf5422dd4b3846597e9919632cb33f0a338a956b5309523ebf5b852adc7dafd6b0d)
(k 8 5 13 0x434968b743434af56b310b727844aee1e20d7e27c2cd04a229d61968fd0a52ea0c62b2d6b210c54b84aaecfd14299dbe1e2b6592657e27c4f95b5f8a9a24695e92afd314112bd254f6518bd24a5925516b75a89525c988fd26666bf05f2ce50cbecb2a65854ba3a2dfa0eecb628c595ad42d6865056f0f90d644953f4ee1e3f445addf62947eaa72d0fd5d8fd4987ebed3e3f4c52aea0add166925a995f88f106a513e4a947a9bf47b8ba434d2c50f64a8a527e690e24a8b2a997516b75a824d16bf14ab509709f45afe8224c4ba95f604354d06a55ad0c7d8a3a2d6a28eb59d8cb282bf93bf41452d28eb54cb1454ca9cb6623ec2af3134a2c14a657e25449dfa1654a23d328b5aade421164a8953796e255870f0ee4a92b498a712ab1a38174e24aa2d6efb09092198adc90d1d1620ca3a42c54cad5c349)))
(br 134
(k 8 5 14 0x20f211079dac4458fa4e5d6892624f67227321a0898ccc3e8992ad041f53327a9cd04b21f4c54c8ed2e49c99272a52729089dd24999e921a0add6a28357089a0a4c9998aa53cc3c9998a16f3f0b55056f3ba48c5282eb18a7916e2d58a295d6699c84ac84116b550676b7266c54cafc116839e54a0a73ca4c45a967226487a7a1e4ad83a4c9e963477092115183d244aaa3391332b1062656a58d1d6efb16e9a95a2d54a47c5bad4658a79da5c53a0d3232cb50b5b6a2429b51388b52a21bcda8f65831ccc3ed44c541a949f98a6584fa8cb541a65ee544c511e5b9f49d85bd5eca6d13bab95720d8a995f8ba852a7ebb4d1461e92b59cb714a9fae8b7bad5d631914a28c28ce25d5574cc645292b311578c986ca14e29c8b51a547d2661be4e5b9f6459cd121122556f312ce938955bd7562c9)
(br 176
(k 8 5 12 0x41b149dc1d271359d831c064e972762ec8b3c8379e5622b499d6456a4a4f68293142b7348951163eb14b74cafc4e54225d49589fa27a568a4d1d633b708992c56efb0fa0a33eac5c20e69514b4a96ee19c8e118a3f57b59070b0e963f4e17dd1cf251cc507dd0e8ee10c222cdab74cad45d8bb56849ae641d1cb9875aca1c7d996f75e849996f712641afc5fb153232c5ed647bcd4539961f4658cb53af4e347588568da5ea4c96cd45b9421065a9e57a2f45517ab554563479d836996f712627e7627c36add32bf0cb5eac64f19)
(k 8 5 11 0x1961f5ee670faa322c3e880af48ba589f7ba6418546b114fa684ad1e724e475a1c1bd76f726aa38ca846589528c5b86d52a2e9609522d32cb2dc1b54610a214b26b45a950618aabb2c4abac3f46d4c94a8b37ad45a85aa8e76202594d45b9352de4e737586d1423892b41139568ad3692a395d8950ce0e4b29910a6913e315326b45afc486924853d2ae2b4a533c1cf79d9572fc528cbabbdc28ebdb6a4ab1131a78bf8cbf666fb)))))
(br 97
(br 71
(br 60
(k 7 5 10 0x9513733087c64d68a836a644f90f9ca0434ed29fb867a18ee1256d31fa7b0994e4e19ebee8ea7146355362a6bd0df2127a908bdb0ce5a62f436a8dc2bb12e8c9a66a8934c852d321d4b31926e670127e406761bc40c966628f3b06b5accec20961bcd7332569da9b47638b510f498b5b0af4e20de72ad5362f46ecf46384f7284b93d7b4717a63c65c2b1)
(k 8 5 12 0x3f4b5051699ba931ba5ac04398514b86f6e8809c43ea035f20218e8eb71073e84d9f68ee15aac428dba508a1b0835a9465a6c5085197b0f4dccd3b3907358831ab429c9b9da1cb16e8e11aa7521ab14b875037c05368750883c048712eb1162b75aa240db21698484ea955083852a2dce6b51c29758814f216994416e6d4a8954842dc5b8ed2a6d53a84708735bad67a2842c61e9b0b54ebf666374a5ad47ea5c22e9ed31ba296fd5a92f3380a645a829d33b4d3e022567ed1d0109d4d8bd17a9d5acceb21dc1d5422ed2f3312f015189d94f4721e1ccde0df3343ec2dd1ba4aeb29692d8081be4a730a592b1e66b520243495b1e6631c4e880ceec357a3a5d6319))
(br 135
(br 78
(k 7 5 11 0x28c51c1c58850aa72b3f0a15482a6af3b9085da86733d14952870a2450aa6622a454a96729f8fd2624f60ea9152518a352ce47ea936f9dc542f49c9b46aa557627315a592d2842da9c1ae720bd9cdfeb2950f64bac4929321d542a3b582a65b19a9c7c2249c8bb25a552e494b11392f64aa13384c94a5f0eaa15195f0bd8c897afad59733)
(k 8 5 13 0x1a6b71525f0c951a2428e7228c7b2323266a9b8f81ad36a399a9ca88792dca99091f0a399d4632b12724b84ba8c95b58a928c519c432493a08a99ca551219c43a8c970529124bce6971f139a9cf54e0519eb4c4a851d4676975d9332428f8a0a5ea307232525ca0a74bc66a34d58c34a6a7614e29d533caa56227b3148414695a0a62c92434914a0a15398ca551ce4aa8c952454cc5fa254a92be54a96734b8a8891c36b27a112871c27b0a770870a9c70b25526b989992948907b538a754dae734b8f847d255490e1ba9329cce2044a91f25512c904ab844a8fd26969e5466b14e102206728951a6e66c70955187b1523da844a8f6b3152519ae962dc35a8c51a7a152959cd2d124cd393749e86d25d46385ba8929e2dca99e851ccc45aa4b79ca5576d5))
(br 143
(br 140
(k 8 5 12 0x13631c3d9fb6b6a9dc9896a17b5737d4cab853c3480b56d62a64ead67e354b71429d13a96c04a77e899a9c499364045ea86ae14a2737f5ed44f6c717a6e8dd44a02d53cd2c598a514a719c90d26b014d9761334b96b0db5853d5cb4ad67b26abba9bdc5a9536384f16a9d31eaeb113250853a242f94e8712e998689d13edd26b0113580a649f92e37696756a83d9365da1c2754e990792b87526453cfeab4ba98356728909d6aa1c6a9d48695a25cea71043a258e0ba1d4ba974aa896ab76bea3)
(k 8 5 13 0x1fa8703f50154d2ceac709551b54255fa4e5595ac3d82a6967512ab1afd858e0de9b385aa97136255c244a1a13a4c49d4dc06b243422d4a5b9c29d9cad46a85384aa0e934c4f22cc4aa9e72c70b32ee72d570b742ed2a12a1ecf34b638931ee4aaa4991599ac042d61a27c9d13ef724a2f8933cd2d8f39af8a5b1c296622af357bda44e8795e8994d60359a9b4ca59550e1a8d2e6228c8b16eb126651d46824cc4a9ef39266286724e44e697513f444a664948ab4e82226735f1fd3444849aa429cf695a8824c9fb59ac539edeee12de5beae16d3912a5a89554b86d627c24cb6a90b580a6cf216a9ac05fa876388b2dcf741cb11a62969514e7d44ce61a29e873dc5b8950c2b751a2421c5b985260daa5add13392aaaf8a3137574c8529466b1469b99c05aac9))
(br 159
(k 7 5 12 0x7bb241edeed31a6264fd384a590f595a8f71ee369fa4656ad3a9a745454628e9a4cc9c81628756a8e322da3310ea32769f54bdd92232f7232b15a853cf414e4e52b35b58daf729ab569c348c8a3509331471926a9e85b3692add5d844d6c57d47392a5eed5)
(br 79
(k 7 5 13 0x409ac9d06ea8d8e4b43cb5603210a96381e5a74f09d26da75753895136d580cf45a89b34eae0d57089b13954a258e1aa7951bec9c9392daaed31121c46b2a5aa1265b1ad02c9af84e9f65304d6b65b6486a9e4b0b85f6a3b7bdc34eae152fd2be146936489b17ca75492d26c64b8512c78acac1bb21658d511524b2baf82ca74b64ed2ea30714eb2e9e19232464a8e764dd7def33)
(k 8 5 14 0x1ee4b464b8483a4c70a8eb1142292c949bdd8e08964ce4b1869411eeb516a89080d55a696aa47b8f7529535dce458c653a292fd0a9ab95170b1c4f46ec85aabb16a869510f75763ac45264225c908d39ea4d8e2d490c347d9c2c758c1e56192cb13632ee6464869969721a9b5a973282504cf5b12ecb64bde6614ef7089708a9698d31c3390e14ab246490e41d2aa98a8670a564a4c3c8671ed92a77b8c916ae1153649f6a946562c7054b25262bac9465624f4649ed4e908b15ac347e88b295a6116fd5a843d547e8b12552efb4b5522d4e1152a5242bb9c82eeaeb18ca743ed0d242d55d95715264a9a5653babb1e2b2b0295930d0b18ca74868d55d859d2c9dac6ff5f2b28c88b64d4cce19c8b65cce9e6f))))))
(br 91
(k 8 5 14 0x29c58d1c8b08527454a3d62bb21a4c851d569647c8aa3e8218b3b15f0fb559ec9c4fd1c51a04505628f7d82c63f4b8ca0c27ea7133419e8bb10f5dd4e42133414ab4c18d8a13626e8eb10b18ca9d1e163474f49fce4588b18fc644588b47a653ab509528d122ee4a26cbb176a32eab149632224bd464aec954249c28d36146939cc7c9ca332527280a2d7e21e18d575fce487840c65624e57e1526f5dd4424f6937927286733d075136e108ca3cb68358d1df6d50e11469b10e28cbf499128b8f8ba9f43ead45894d29b414e6971f8694124a2c4589266728c58c950f1f0bf9d84dac49592c05aac9)
(br 79
(br 106
(br 157
(k 8 5 12 0xbac645d562202a3146837bb248c86d32453e33334f46ebdca7250eb204f250890c0446562eb1193588c9ae669fa8c51992f74186b16236a6c629192027935a8d7e184909fa6b18aa34ba64376429e83769f214f50618a6ec852e31462a857e8b0bf4788ca0d2751849f07394f58a2662754623c794ce8ee110611e71496665340f3692d83c96d3751a3c656228c23c953c8a936a6625c4a9e4376a28151b845454623e8e0e151d042958e7bafce5eefb)
(k 8 5 12 0x93c1c47c9aa3f414ca8c1921d632834c9191ba8cc9526023c9d32dd02264e9951b26b67b06f3249d99bac2fc79998c54c8c911980a4c8cac64a9b17e4644cd329c9338cafd8a5742644cb764e6b80a2c2c48ca3c39bde66fb1ee508894657a10a59cac9b7084ba32385672b3acea1928c8b355c4aa3ed32b0c958bac5892a2c566325d661999572327b13a375632b18a9b13a58bad324043858a6ec853d4589ccf412e4da2499aa5c211f339cbdc4c933708a68835ec64a6a66e1a8847ccceb3aac5f747))
(br 112
(k 8 5 13 0xfb05496af72c5f62c597272864f5a61a73d4593d3f5f656c8cb2c23dee58beec29d1924cdf70d0a1b742d52a0eb3d53b4e5629d361633327a69a9d96c71026488132440936b5af858cccf71461ec9b53890a9d16dd1eec9162628b14865ab54188fcf4adbdda6242b10937b88151d97337dd4c9e98a1924ccb5aaa0cd320efb7b9213148389351a326995e1a147484a358947149b4dbdeefb20e3edee0f251ac428cb4dbdf6f7b0b7405b4acf54e3ec3ec3c8795396edf617bb4c7b89b0589e6d33d1f6f7b0ad51e2c47bb24232b1a089ebdda66f0b49e67a214799ca326483da0d360c28513d26cf29569a9c2149e9e54e1ee254b28514e7932536b5639211169c890cb532b525a4a9397bb4c51a427e94344858a43434b53248416d06b13dd5254e72fb17558c653b3b)
(k 8 5 10 0x264225325fc7c20c7328c4d9e50eb1126505464ec538a756aa4d616a513d9337dbdc5f8bad1c5a9191375d99ced6229c991325a8a92d5f634c2a5475b3eea65f12738952185a73b7bc34404c23ec53b4d2a29b2b7b88314d9586f7588cd35f7515884d4bd80c9c9295f1eed33d8bf4dc7c2fc7bbeca651ccea61f65fc54216321e43794e8917541a14c621552b114e4cc21506fb5495f14f571267b69bde76c7)))
(br 73
(br 163
(br 100
(k 7 5 9 0x17a41e96af070a2e3e0925794e665ac9cc7c1327b57bdcdb0d1625063e0eb2fcfd275bd661632707b80a655ed50a1ac9624e54e2663ac54c7ed74b06358a0d5e4e54106bb0abc93854ac656162ebbf94c30d0c589fa1464e0c34f9d9ecdec7)
(k 8 5 13 0x5ea1a6386d15e58dfc8f11ef741c64538830a7a7d851e15f412864acdf331364f42bec339b586b47a9d8edd296a992114ec7378bd2b4464da569f42a576992724ac3a9ae7aa747b4c12b433f45389729a0f0d378951627b98cb08b0a56f75d9b4fd47bec2a43ab16420f62cd5f214b82663e83267011014795120241a3eb2871439993327761a58c710637ccd2eb18c86f3ac578de3858e5a458b844acde8b90d3c1bd362d87ba1471b6845d3d39163195e9191ef2bb582c4c26f17a2f562afa194f4641f91938db436a4250e722c632bd47ccc4d91f5988ca7a592655e12aaf25d63416e81b4fd958b1a18a1ccd190f2a14d9bc102466765b58836b85ee13936bdc99ac4955da3df6d5))
(br 100
(k 6 5 8 0xb112aa32fc5fbdc93887a9eea11251c3e7234c69dd444ce5ef0d10da0851afe02272a0afdeed5282538a78a90f19ca79624ac5434cf61526b8394114234d4b39afbdcde07e3dcaab11ee8a9bd7ec7)
(k 8 5 13 0xdd1eed31460f2a7629512337541e1a2ec5db4c974e8a312e1e5627d0314f2a32ba9d8f0f21e43d767e90f12afdb7862975545630f41e1a0dd8aacc267695261e8cac44f52a3753d3d87b87a9d8e6f12a29c6b5894129d153ca3227aa729e2a62a9529e1336936854d3d8e282b4d3e72f76990f264a99612b8a33e9334f24212b4f63947416e86ea8ca70dd3c86d28edef77da3c5085d95297518a37b840ac43dd46fb063ce4fb20dee1ee5b2ed6227325272fb27f4151b74998f77d8fb135a7a03192aa851e25c90b1455451c6447b1696504970dd506c31958ccca0cf61e1176910da8c64459194e98b3907b8c551bec31a2e7208b9ca747dac42c61b5108ba7c06336d04d1369d9c827673338cd057ed5)))
(k 7 5 13 0x9b28ca7146f70b611339518a726aa37b88ccc4a3d75630d1464d9ee0f2b328d62c70a91922ed2ea30a951bdc8c8b1a382957697374c980892a6dee4f9f899a8c99dd451c51c0632a11322647bc966a28cf740b751e102a313246666b112e12ea5a78a94582c54b75998a99eaee1e26c4cd36b1137011011a4999a81b5329552aed7ed5))))))
(br 157
(br 140
(br 103
(k 8 5 11 0x6d49b54b5102a713e5268655c2d498a0d3a9cd96a614e9914a8314a790833cd061a03b8e29d52a5c9685d2ed3a4b49d13abb4ca0dab2121a21a9720eea266970b547b0c2745d4b89d5da0cee16d474fac452ac2589aa4081c47da5a2c2753e16d2d52a3c5691e9987d22a8f3894b53a056a2b42255b0d6483e881539274569b0d3552e14a9f0ba529b49a9354fcc43a93e36a2a8f09d176621f4b1a68a52c6430d0a545921a788b25e66d504d436ca5845d5154ed0d3e2747d16a6d454f653c48473336aa0506a3)
(k 8 5 13 0x354abb0ca7986e914e3549f90b143ee4e4dc5aa0d315e84798ea718ec39a8c72dab4cd50d969352d44d96a61d5e42b117a43d8e18e7928cae0a3ac6fea79bc5883e97a4ed9498ac6ff0f7485eac4a30975197daa274908b36a9d2671aa4853a18ea72c426d629d33d5c31c9d06b44b561ea3619570b60ded6274d526eaeb10834e93549e7225c49d5744b74baaae836aa8d3f3321e23d4e1f5435369e1bb211ba9b8dd2ba8e820a7a7ba4c71d250547373d87d29ca68909dd3a2f4a1a958e6f18e376822f54e8f588e92c420d464c6830d10228e83375b89d08574a9c588a7a79393d853d3eae12e7d518a7aaf750a36ed7d1ec714e51941ab8972d69b376195716641ac420d02e90b540a8c58a9a30ca774c344d92213ab5749621d30d3088330d46c70ab9856226261748931274151cdd3f15))
(br 138
(k 8 5 14 0xfd6992b6ea246993314e45a7dbaa912d6992b21f214c496a7d6ae9095102a309751a4c90adc96824efb075966290aa496842cb4a7c8526e9878a918630d2a9694f90ba5a652ca59870708351867987072cf334ad05930d192418a31ba4e683713e8dd53883374505a6153314e5baa7478d3262dd085548dd599a46ea7a4f54e7b0e9a884bd3eb22b29796ac43254a3756629d599ed04de044b4cc9538776e9215052a324b116a0f6956eacc968f697af9bc41cb130899a5c4ad2ac92732d51c3c969a62c56a0b339146896ea3d8613dbecc43748351ccc51962146dd2729ead6424e6675f133242d344899b25474116a5885aba67a14e6496ae90b574cf43aa8e9f2d4fb1c87aae4c69e0fb650b710a9f53847b1d86d316e14a9f9e8b716ea398ad5d210661a8261095618c313e8398883a0a8d9337)
(br 144
(br 103
(k 7 5 10 0xba9d082d517d3c8bb22c9725ad50774cc36821e5870f1861a4fd4989932827ccb312048941898a9481162245ee8f27a2de867e94f4599413ea5409e6a6292a509714a5b99c5ba2d335786bec22d1e194a341851bf4d214a831a44586d5196e8f29242a1ea5a06a6b5)
(br 79
(k 8 5 11 0x2644cb14fd1ee2c4a1cf491638a756d332b252bdd3a1d2a1a9ec70fd4c9d29d969492ae55e7a31d3af713a9e8a551e86b13166eb51fa0de3cbf557a78528a932d3c8b31854d5d2b04c9eeaf371022d54a31c4dcdcf35f7bb4c51828e9f597e824e929abf41bc83abccd4e28eb513514f47418d599d5d6204eac51f411373c83bcf28f27686b5099cf53627672a77bb742653a54d376288314681152a507951a4c2953a1eca9cf5035f7b86e84f5bdbd27093a8d3b337e9333de72fb)
(k 8 5 12 0xfba18999b8e986852bdd336387eb746ecdc1e4ce2ecf674c346e8dd338a51a66ecf4f6c7a79bc7b83b95abb3e854aed3229e5b5392750c1e46fb7a72f77d8f71dc58cf43b9462f5627d1397bbec9ca9dba8f03c935d24dd43a08fb56c3cce58b0f053a1b4f6982ecf74f7e8bd0a3a0a76721aa3b84d4ce899e89d5abbd0f14e0899e9a6a70f697638a93ed3a6fab8dd1e5350ee6f1aa588b13bd1c5a8dd26aa71ba34cdd53d1dfa264274debb1f6102794ca9eaf3d47b0c4c4e9868efa0841a4e30eae30c83106a750d628f2b64349d2061ec57d806f4ea9c27d061e2a49d09bcd53a4c93d1ebb6983eba4275322749bd1e86b126e47b156ab7)))
(k 7 5 11 0x2ae51ac4548f25066e2629953cf426e6d618c327e7ad3146c909f6984f54ed329a146b11469f4b552fba896f3f55534c4f8afa8d9ec9a4c9c435624c50d505d226293628a8c355967819ec92c432666e9a4c364e29c4c516cf4cc4b94e1e4a96189d35413aa7a7b0e664d4d567d64b488f31c67a66d5acac4436824c56e27458a830d99ba65b0f))))
(br 97
(k 8 5 15 0xa7aecc90e25889998e8574856bdc1126d55eb629dfa16f0d5dba406d86da67e5a5fa9569863bf45ba149511226e815693353ba456bdd9213b573f431d6654d4e5d9374ea1c4c853a65fb3d2aea8ac5bb1f0aad3d1f11f6386d4793347eb3574e5ba05f5dd5c3d9574db1c27447aeebf3769c8425d2133c1d52eb1a38d30589f5760975eaeceb377b9474dc132bb9b9ab570bbabc84c78f95718e5da8cb11163ab247498e52d2128daa97999391637f13e48516cf1622c4bb998bb8fb746391f27e2049f3abdeaed34ec64146536bf2baca4231c9ba5c63da45396b64d4c20ec7b58a72a5fa9506a8dda9d5d772113a2ec83a6d2eb18f92d52c589771f678fd06eb56d71915229d92838dd4a8b0c643754d6a8991336b3f53b2d51d6431d074bac6670f)
(br 103
(k 7 5 11 0x1ec458b15da744cb546aa672d52c5053b21052a769613abb25ab10a9a7577218f81f546d504e9d54637b2c6a8b135642bb1aa102d5157a989d27ed6a551a2e67190b18fa42264b143448440c7d3249d12d5878b11ee58a750d24226681266718789d0714ec8516d58ca5c3f63e29c1ee96ad8ca1ac9)
(k 8 5 14 0x1d2c91413767a18f4129c638a7349d5d31f1413a68611683c7c2757653a3da629c6a93a8b2864794363a246aa0e4cc8ba1da5396ec847b96213ab1162d5b584c50ebb0572c4de374a0a0c7557bdc63a6ee9a1895b1c5dc847547c6490855cef7b9d319958c91d3190dd58854b754f21659071ba3a50d59cac484c95398acb2f853c7c3149395269a9d9721a8874c6431c8f1baa7499ac74b2cea34c6e9ab21459213dc65ccc659d451852ba63e8b03aac6667ba3e1d51f27321538539218fa0d16dd0a722c9508129c53a0d16e98f88c9edeec91ee26c14b5b74a2e3ed3a9a7c4b52124f6b539410d5b58d5a0d663e534a094174aec262bba086aa1c4b61ae9b5c7e322045ea54448fd1fa8153ba5924ac4fc84a993714ae913a95a0c7c98a7a116a709e8f04faecde4225aa921aa574aeda6b7)))))))
(br 125
(br 103
(br 124
(br 135
(br 78
(k 7 5 9 0x4ac4ba04a192f2c5028317e4752a9e87f516b69304bac58612d4bafc2dc6f33a55262548a92f4bac5076b09561896ac52f41833962c3115243192e91558a0d020a6bf12a22c6299ca5a5e972ea85273f16e1dd7e139909c4b74a8419434984da42935f94c49adea62dc5bce42dd4254cb79c95196d0c4acce3abb)
(br 64
(k 7 5 12 0x14d097a1a9ea14c6255066511649906991364a87d0e25d09a21a854d9e486a55261ac909c24fd0d25a5506af09b115a6d665607936aa75121b3397a421d68525c75c842552e24d0b2f090a0d2e1e4174f29342b142e893958c92165eb79ea9c1f62aa993330c1868590d4e7a0fb151338aa54619069786ac4318af1fd2a2141e4da42886cee2a7f4d8952fc5f9fd26ad)
(k 8 5 13 0x26c308c51f62a4ccc318a3894388a0d2eb112f38506445334b896a5d86a701750a9b3184890a634191612a4ca0cd6b718a20cbb5b8a724c1966eb74288b4cc09935a156e830c54b95a09962a5c9293978ad5f8569e49796b2de2a7d17620d0a9912f418c337a5d62162630bf56a4c4ca5a324759272b1d7393d9394b4648cb2b127338393397a6c9b9264bcb114e8595b844d81653665428b15d80ca6b42cbd061765922a4949add2b0d0b716f2f09799c648c854e733d5bcb54218d2d12618c832aa8ca4d2e10a8310a9335cbc4988570a554ed5)))
(br 138
(k 8 5 11 0x9309f9fd8649a5c29d164fd5e1429322d1e485474ed143f93f9e8b107f4aaed870d18aa181f622c5242c316290d0c136c350d6250c9356d2d2e1f4a0c8457e423e8bec86827307995a4d5f370ad8e85da4d3b4e89ba8465ab415b47a5c6457942116a72b502c5137a18ad47a6cf21951d2862ec4fa0ce3471830e2970c650d3ec5418af23c2f52f434dcdc2b44ee3297ab8c5a6c3403f92e32970778caec11e4ba1a6e8e9d5889f91628526444a6881ac959afcfe8a1366322c526ae5955a7f9bd0d2b33)
(br 117
(k 8 5 14 0x22c47aec9fa6c509764d856a5442ac44fd368112a8cb5686630fe0d709444868a14a9fd6e29a71222444c95ba569e4667e932ca5784ea3c102ad9cb1449d6c5e95b51a981cd365bd46860e67f15a4eb144e8ad47d0e3a4f4b727a2656e6b12616eadd4e4b21849391399ea4c126c53cc761b3708895a8f11950b54185429db7885579212429b0e65b89390c244d8614989b2b4e719a98ad10ab70b796c74ae841a8450ade8b1116232d5b19a1cbc628d50a19787925e956aa6e2226c4e496aec9ba8a540e628e955d9fea24ad8ab1868730e657cbc204c25397627c39a055a79039a3d2f4d8569cc4ed753e2750d07d1369d3089f29ce75d40ac63333)
(k 7 5 11 0x17624ab10bb23d2e8e21b6b9fcac2bc48a5c9fa767b3702857a20d328ba9873a5cbc9792f41813b2161cad764bc13a7147a5eb199d7c24a81418a113a935dadc9f8d5998d515e53893979630d9584bcf4979320f649cf44cd26ad9b9cc9fa7642c5))))
(br 134
(br 151
(br 153
(k 8 5 13 0x811fa39a7c4a87ec453e528c53f4e140abc205fa1c2b13b8384eea5878fd1623f57b191dc7e96a3f4d588a7e762d4b1232a511918b3952c3cc69712e27caf13e9741856df4e62bc4fa5c4c902736289720dc2cb0a50a7a48ad2bcb2730a56aa7697888ad3dc56abc3c8b60f35d2b5ee2829f579845689f1e55e7321229484a7daa978c8850f2af0bfa08d553a5d8a93081318a5065529e4b13b88510a770d5388b14196c418ad249cdee132930f2112957ec445e8bd1dcfac9578295fa5e93b88a0c4189520c967721214e81112951095894a6517a2047152a1367248a58798d2e9b149325c2204295aa978c8c50a56ac66720898ca9cbf84888992811114a96a464792543ca828ca94c35d2421555394b196a83c94a4b0f263063a4db49f052d263244b545296a6988a5dfa8b)
(k 8 5 14 0x7eb247ea0c29d162a6732daa9a2c578e227409d4c4cabd53859529749561a5dfb3f09923c1cd3e7e8af27e3283a993f48441a7c1cd024ed060fa41a9420d333b4bbf48c8589dc4f4188ca952e9b6183095e79039d4e431915a9f8a5ae856dcce62953b4b9aafd49bdc0d59cadc428b59ca951620426490a544a9556e1c34952a144c94a464b76ace50621440a0c9b17a464e1408fd4654a976189716e2658a4ece44654a19c9753b55270f))
(br 130
(k 5 5 7 0x628a9b164264cdc465272b08f8c92a29f1914f3912a51d4e79498a892114a8b62d4e6eeb)
(br 142
(k 8 5 12 0xb5106abce4a4aae62cdc0bb4aa335149cac528952955e0c6c53548f4f8950a5a3a76970778ca3d96283391473b84bd44569dc47a7e2225cad13a2951e9f9cc652628e2c48ca94e28f4dccc90a32232f74982d56e2d517399b85693f3919747151378771f93747a6c1ce7251d16c514a26ece4fc6666eb151324a8ce52a09b3092e933b89cadc19cb7b78cb2dcbf9ca4d16314c32d21c25bd5d760a53256f3d9cd4e6e2fc3dd4a2fd1615af7272954999c9c95f24ca089314b4125673673b8e145b2e670f)
(k 8 5 13 0xa514a9999a5c3b97e254bf14b21428419dc49afd214bc3c176a511e9fa485a94b4913fae839d753eb1758730993b94b4109b1cc9711e4d92e77aeac42d506083a8d1d1e9f7b826cf2950a75894726d2b339587ea7206327d4af728cdc27e6e7315a3dd0a4ad769304b937377bb0cb48a5458b15d8b1c187eaec294954d98a852ba226a222431a2c4dca6932edfa22c8562dde823147084fa4cfe25536850b52b4d22b53e27c26cd25893e537ba5e76264eb09f4d94f448814c9cc4498a26d3f39afcce4311))))
(br 94
(br 140
(k 8 5 12 0x61d5c5da7f2545413e939285dd349d8ebdc6a95e17445841a9e7ed54b8368a73189918c4fa0c9f5309ba5abc05dabb558627ed549a5e122867305f36893408569622c4e28f39d4c4f93614297499210ba6539a75ef2f093126971ee5dd4d3a52c979e454d06b16ac3c4ba8201c6af414ec556243cb1038893659cea6f78e8504e6f788850bdc7ba74a9b5426d219d813e9fb55fb3b418d5498f71123c8b1849552b2b11fa799fb54c6971ee24d3a2929d1e426d3a58c25aa2bc9b296790811369da496309192f7a99ce5f33)
(br 144
(k 8 5 12 0x22a0e6794988facc74838a5a26b305095999099b9379d8af0afa9a66204a9a26b3099781cd273725e4bd3b078e8972ecad031d252e1cc9e4c9bc53c241e5261094991c20e661be86634b88f5da2622fd0bb4c84bcec254ca50d0d120bbafcf430d769910223d763f47e86330e8b434ba266e113110894b873224e28f1129d8e92b151b2cdc24e5e25ec1cddef0907375839cddee44449cbea220d3712a30c5d9bbde868982a6c43d260652866e6327a2a2245091ea9c7484c1576b7)
(k 8 5 13 0x45414af747c743f63a5055902868ba5cde931d8a824d6f2b25e589439bc761f3111225d2a22c971164ad2e659b93d292278992b42eccce72f058cced20e72f0ca5dccd12d57583986150c9458aa24ee3a4748ea252f497b8f712ac98a943049a04bb95c3d155b84fccc2af439bc749ba66f71369b8c91929b14ed5ae88b2af372668f13ed54b8a289b44a64e72f059998a70650c9a1bac1b6868344a6c41931524b21314d9954ed597cfdfb110bb1499bac6561cc3564af708f5d86511e6315f2b998831cdaab1af8758c1d4cdb3d1ef5f05dcf66e2bc3548f30e966d1775f92cae0a15e4fdef251334de226126616333929cc081759944095d8288132b564a30c266b1a0d26236d97839986132c313e13e8227d414196b4988cbdfa1773724b05125142614995341cbd6f09)))
(br 144
(br 69
(k 8 5 12 0x3144dd76fd0978c9199784dcd6c520e9bbf682a514b978b28851064f408a54b89797a761ee125e4ee7a2dd5106923d365b944b2ccc1758a39a4c39926294b5408835d8226af4314a3493e29d27334bbf66f110a9cbd3a27f37ad8428e72f1535967254d3950eb3371599b937a8cb42dd0a9d75c14444954d91562933455fa4bc5dcdc4bdd7530a52d497aca23334784caec8a89b22afd988c526d2e82a945fadc43d7e2dcb2284508c53852f0f9c8974ca4d3b1d)
(br 79
(k 8 5 14 0x10522aa512e99899a5dfb1111904f419270510b117b8837594138432e6f119e8f724c45622c356814a84c452e1064dc462b377ea049d93f4eec64453999856c6492a6c24d368575a3c25ef76185893ceb20a58a5d060b1a08eb27629a5cb2831197bb0d4a0e1475ee38666971d6505054b87f12efd348e10f72d92e598ca95269d0348f288d7dee0f6426a615a8ec5686af07bb189315b11a18568799cc16a6f79b8a9a04932b31d05323ebf1199943105a9abc4644bbf4b10f2ada183ca6465a9bdc8e881589191e482a22b1a1bac8c911478934ecce5e73)
(k 8 5 12 0x750fd3a911b4a94828fd889050fd4bc44c689222991763f52e294b58a8f7a985ba9456b845960b539c87f1538e911568c329dfa7514ee13c8f70b73f622bb4ca3c455ce0499ed37371ce5396a0f69b9b976221bd150c618d6a8920a267374153679568af14b27cbd15057a0c9e0f6834cd2f117ea048a85bac63a127059c8b71865bb8441a05129d0a1a4e3a50c2eeb67096507949bdebf398282b4892c6b64e62b432865db9e221774120b451ef5383915159afc74057954f29311e63afc4666136930937bc1c568f79bc465e73)))
(k 7 5 11 0x18699c451d2c415ead314d5888c32be0b09232829aa9986d29456a049d3544e9aaa4dcd3349bdc4442da3c8890ad54d88125ad5092bdd1e3546a91753979863241450e0a8b111ae8851e49cc654ad531bac6a8930de2ecf29b88870a4c4946d70813a7f708d5a8a4e0f1d7b824d6f311862b4d527662e10976194912661ce5021273d6ac461e16b1d15a27a79195365bc462a95)))))
(br 151
(br 123
(br 97
(br 134
(k 7 5 11 0x12e4912a12e9344b4c2f55daa94b27b396482d4ef4b1555ecb5a4c85394d86496b4b15554c8451851cf5933969c74429329c86d276852f4908a32c93b9ca049f8b5318ad5e85e9953e8969851a5440ad449b24518c9a2851964e620c4feb6a74ba65fa0c64ca8c2f692fd1124cce4226ab2154c4409e276cb530fab5a584ed4c4fa8e7227299888a5921be9dc28d26a9a7e0b19)
(k 8 5 13 0x10629da71121e276122766514670cf4a4840a9ce19ebf622d506512657d029b6a84bd14a4c3dc216b498e94528a7307922552a7b5453a825cd41424e62242553e2054e41512656acfc2a2435482fb4d0215a53d42fd399493854e3545252aa29cd3f53888652640cea987a4c4167e3f4abd26a69d8caf42a3594089927e320a970887a9c5aa7e32818eb942f62217a973786f152544f293a9888a653e1a69313f11222e1a28bd5044fb4c4b93f370be1e43eb4d4e4fd4cbd8994f84f9cc9cb4c1e53217d264faa6a71d0f2428854f8b5a2955113119bb8502524272d32aa50aa5275315554a7c9f9121bd3f4a82252ed32861d6a7194fc143a9538796a8cb853b21))
(br 79
(br 106
(k 7 5 11 0x272655189d14e49b764b0906e195d6518a711251898a24c66536865266a77ec442a4a350e1224e3b2b0a4c452a4242a513110a944ccc246222a451e4b09999cd361532549af449860cb69320dfa1fa51e4e4b0c53f42dd7e2283084d7ce64e6769b998316732b1122a4ee3cc9c4e552628892a44e58a54cec54ac62216419289adcc43269b099399449dfa548a940a65470d)
(br 112
(k 7 5 9 0x2674523a204a5516428323aa2a8c8e95d4e4146c52ca96430526615b052144495b450a1a6dfa34d538ecde42112651224788f09b9ba24cad35ec4469851b94ea2f4419b49092127ed3ae9d6a620ca32caae9b436d4c208a354c99909d53b19)
(k 8 5 12 0x112d354a3c04f44aa5361367b11e750979ba25a6651528c853a3c4da54ca1433f34cbc98475ac5327309318aa38693f23a4ec8532126485075315390aa38b8c94d24e2435d38a761208faea6c275191d68cd1c4dc4686731368485b8ca4c9088f1329d8c88f84890b748ca74465270d44b4d7b0509c8735ed4e32264152d3479512133f4dc69d14e6bd8881526d69a3c2f6332b8e8ad17b27132fd132a916a0e6a7488bd44b4c3f4b60e753418448e29ca3305265462d68f1cc5e92a931062d6c2610a2c157a896997c16d063f43295aa9518952b41be66a90954e4b649cb541a9c2ea824ce72610bd24e0a8969cee1ac9)))
(br 73
(br 106
(k 7 5 11 0x21e84bf49b05f4883798d4e1416496464c24399114248310995b2502a77e8249bd370d136225250b64ad2e20a6f1fa970e64b9ad32a784af44c9421cc771394ccacde131a89324e61a49499272c984cad462a32b2573913106d98a65930d0419b64a1d487ce593091429fc454ea9)
(k 8 5 13 0x4ec64a99dc43426d3b0923a9990a544b8d3a789fa8650ede73112509a6974c93f34c6992f211224fe432784892aa29129ea99419fc86322a48f121408bf0d0a14d897869dc284e686ab33f0a56988cabc3c9a650a64e607507a8990d545454999b271913f478ded311e86857a1a8f2c90d449e4a154d4e22bd23a26453c4552153a8c6434c87aa217d5140aa464e6673a9c743c8549dc53cfce7115e8a72bc9ca22ad2665193928c9cc15a69523a5264ebd2724e48cc155a2641c54aa33b8d33f57a611023e8fd5e8d327a7d13f88af469a545893d3e8a75e869a3d2b93248a3147190eefd2f9cc4c97a52e622eb3d2da779c8295062f55e2f51f3317a770be34e762f5333f88aa61ac9))
(k 7 5 11 0x54c5191928c343989b14a9912551d37092a719a185ac649b25da60734dcfc2bca739d4c529254d8a10ea86cfd2ed388af42bc888a78cd4c4fd4ad35e88f132528995a9fa830c2d30a4a4e84cfccea386b2429c3ca8e224e5535282761e264e6a39588ed4c23aa714a8fa9c6446502a372844c45192c2515194bb4d7ae1))))
(br 98
(br 106
(k 8 5 11 0x21243c8ca8d4e27f194243891937bac9c93d53c3e56930a320c41a9e324cc2a52e459469984826546791534cc244e54f1909722d4e09a9751d061e29493083272a587a2c9c883488834488321f5b3ba8d6f0d1322654628e0a0a3a8c65d6116a10ee3e8ea0fa979b89c9f50d4ca8c1f5462a48c8ba751469923a9e1e12609ece54a6345832a2c8351c3c87a32eb5bbe422cb2089a0c36662a68b5441d527271491134186cce32065a9a2ca31f212e754984ba4d47271262644c9ad16106994b8755651151cce129f)
(br 124
(k 8 5 12 0x22d1915eeb127539461169ec344e93788c844e68eeb5284f533090af9bc8484a1aa3039c1502eb589ec0d6812fc9e899429942fc4da1503434590f28a19519a9a05d6139a9d6c6b06b87a2c508d6af4190f2db11052a0d330d0653e84c995169d51adc8c89d243270832de4e43527ada8c2661a28e994ecce1220c2668351c640832ba954628caea96670d16f9b88586c249ba3a4dc82a6ea54ec85a69f2122642b60b51909091424cc468a0af99c64b6a3269c84588b12a469cce32eb0539e50b0f105908972dc9987cdc43e2345408486828ca6422ce228e122dc6f758730da25d035190c153a4142966651a7c50533090b1548b74292b294589442966625c812398c964e54511685052a9e66974cc3e1a93)
(k 7 5 12 0x6b28c2d63b0f21a14e4f92624ede14a8b9bc850d5bc14414446a6539d5264444ca766613b1917f11099a2c57a4e4224c9d8cbad5213340c851972b9c5563a4e845a0c96a8e1a2667327c133a9c850f133aec6502233332de1a8b1328c8af4ce1a830835ba8dcae1)))
(br 88
(br 153
(k 8 5 13 0xf21e51eaf0f2735ea1b1129a2b48ca9cbd0879e57a1cea23ae3353478992f53a146631332d0973264f0986be42650953896c643988c98d025255309868eb02ac652e25e1ea75eb542f5522fc9e9f6222bc418bf24d3aa98c8e1495ca49c93be4318cb8caf47c89ea4c2f502afa98bd4b5aaa984b9c17aa90a95eb562210a568932ba32a0d3af93563238451c35ca2f45eaa4499675261af925a49425e4f4109fa0d2f195e8a31194b9465f86b56129f)
(k 8 5 12 0x6316a6ad0ce50c3868c31063551949a4473a6e86ad612970276a2f98e93f09b5ea7ed588bac708939389fa4ee18689b1521ad6e830b754a1aa30933e525a9a1a28d533f16a2d4e6020de5269113aa386c9e1208f4ec74195054789b1ceae2b69f1ba24c49af553539fc45d64349b8a8a156e25d7a126eb12675a3cbd8bda8cdd5311098a8e1a4352715f95a22a949b54a188f12d51c364e26c31a8ca9902835b88eaa45188f1e4c72724e49e9a16c65a3c9d2888f0a98696c973192c54a4e2752e275469949be61f3d))
(br 83
(br 153
(br 79
(k 7 5 9 0x1196a9cb0d13d8693a24dab091c21e43ca961a46425ae18685e975aa9b7e8752b69095b1964ef90ea8ca4ed506317b5b7c844af5aa5d84a2c4761a2332124e428c94ac342829586cf5c22234514a20c96cf43785b32a14ba2bf274ac342bb192ea75f2d3)
(k 8 5 12 0xfd1535323d0d15e548fd3990d4ba642a61f4a6cf4a22a5330f147198688f0e6bd17a45c3622c90bd848368eb0f127a6c25021cc51909464e73f212878738c82667aaace5a753478bd214bc9025e98426c81264c26d15b10a8b59e4f3d0a6b264f0906f0fd2a25c9f8fd4ad386be4649f20a34498c9913212e51a661af92f6322233f272f92322644cb26730d5491908322d3f8caf422e222641752e811162e9c43592e838cc35fa24a9924ef9141534c61cc9712ea325a64a55330d04498d2e1751612e6b4caf612d52422f422d7ad51524285d578bd1465ea845e8bd57d4d1ee58c9494847ca924fd49518bd90aa43555254c970af4592e5d5ec6612e7))
(br 135
(k 8 5 11 0x21b3104a89ba682a527534cce61ac9042a04fd6196e2dc9fb0d521039308122586972dca95ec44428639c86f265fa0c739262fd19212ac30ca1bd12639cade1a225275e88321aa310a868851bd2a3754693098cfc7a4c61ac354b545288328d362950911e6adcc35881117274a9273a84ca3d4ad324e2b9029b0ea132856a97aa94988b28c5188549b54aa8952751e23c651bc1bda6a51aaa9318d314d32a146f23d326b1a628cca0634a8bad3289271969a24ca29559cb4ca34ca056ef9)
(k 8 5 12 0x28c34eae1ba9518609f32b5536a99fc440c66f9c86f12b6b13e24e7f311171d6489f1226f70837a54a514a18ed6b7105a2a7df2085b59454f89152be45293ee196893927a4b85ca15e28d3254cc52727e4c64ed52ae192d30356f32b70a6e7f117ec34548a9418c313261aa495a1ab7518bd17a7b12a61a8d6d17a4f9ce88aa488bf67e13ec90b55153f0521a47888a048f5b84f23c5164a954fbe5a61466993a1266d28c9db9be64f09)))
(k 7 5 10 0xa3146991424daf4265f25eb54152992f4e1908a928c548a95fbae323547c952992f612e712712741126a983f52e832ec657a434d3232a570841a94d50ea569740834baf4a39384799553091415289da0d460baa586b4df29f)))))
(br 115
(br 138
(br 155
(k 8 5 13 0x37592950cba0ac55f0bb242fda0af47e8fd4089f9d93b968f9277574456214ef9057a054afd4e45b93f3b0a527dfa14eaf40c4642830cb4f92b0649528f57a2c65a7c663245eaec45893a2d3e8f31ccc4a86f4455216e953fb0c99813954a3e67119593902a51f5f99c444ad524cd3e14f333194b0ce4aaa4eb1d908a71f4c529e4fa3c45a666315e255524cd2108fa6abe4e757ca4c9982c49faf8a999c44508fe4fc741e5fa294b70790f25952bf68227c550fe2dcc6812cb338889f0ca5250311549d427c349fd4a204b10fea554cee42272b7040ce63aa97283252a4f9fc4fadc14a8b3f8a6ac53f3b25a29b3f07b534fe8b1622b68224e9a9f9381431d399fc56a7d52750b70fa930cab68329435f84a54fe1544a9953e2b44fabe1c553334798df2a3)
(k 8 5 14 0xf951a9420d7a28df2b124251c51d35f2930ad8c879232b15e828672a917a9c8a714a932f553218e94151c56c644f89f106a551d7c2bca3499634d1520b68358af5f333099a7c4f851c9c52d7cb212627d47831fb338c9d46587f4187f51835964a34f8b2a332558cec55ca93a8759984fa0cc3272a39dc764224c508ca58a76a313e498929d547337c841c9c23254a2d1e22c7eb2d3f335e9332a499be44ce4220c90a4c2e9264fa3aa311d5191d51ebf337c9d451ca0a0e4e0cb58d051d99af6c29d090aa4ea2a454a7ebe106a39993b4ad921d49392712b2ba689f2765ba9c5ba55025d1275b8c508fa6cac504ea52e9b27499f49985f8f6abd1cea23ca330e769d7c8c31073312a2a68e12b33a0aec7c8a596ef94a9271073b90a757b45))
(br 153
(k 8 5 13 0xb13e42f4c55784b1f222d3270a4c708996293f27cbf4ed4e832115232eba17acb5387ca143f9f361085a9d5d1e25ce12a6f90de2f4a5abd0419c27d4acb9d865a9c65a7e825d4e83f452a768321176e55f8a0c840ea9c8755dd068ae55186ad0c4286aa75533b09db08538cb47d5ea6f958c6427e8e50e32137a1d7c4a90250c47976fd9b90728c51a0e9f4ea6412e63154de29d02bd908b126e4dd634726e1bc552ae8154c8427e6e57c58d1d3b277cc245895f464d50bb4aa862b632f91aa35449a9ebe0fed511e47532a74a97e11e4fd7c9e9f562a9758bf11e548a911ed51aabb4acadfa0993eaa42db5f54a9c31465a4c9f18a99384e6384c54297d54a045d8588b128ceb3d54862a7c3153e28d02a90a2bb7ecde4311)
(k 8 5 12 0x7ca23251cb1d057d5d523f68210a9c8215167554d8e232109335447854a3ce6153394fdaaeb88cac494123257c9072784911758a98384e6930eba9a574190c1c5384fd0c3ccac7c9527590c4492849cfd25a984187d51c948891144c842a71190aa66e082c94fe930a1a7cfe830fe0faf951941b1cde4f099eac43e4d58e85fa76424949e8a94ec867e28e99414a3c6441d2653dfa9d037aa52653dfad5958bd51ca189351c148c921848b1090a2e8309378a31460eea390a4d7e9d1521cd7ad593921242bd24249e0aa3c2490839a55217ec466ebb0546869d7c84e926f909353cae324449ecadfa465ca11613e8988cdc7c9c29d20e8e8a94e84bc45fa811455d9269f996176265533788cf642c5)))
(br 97
(br 123
(br 142
(k 8 5 12 0x43486a6c8690d4bd3c3854622a9c96c2a58ea3afa7c72a7214b190a74caa6a61317e9ecafa6d8e2a3391476f2a2d50fe339398387b53d4c524f612b4912ad32c2a9518672045a8839c85d4495d36c79dc3c25c548c7b5926354e14b8fc2a739136bd69849d4dc257878971975331ca5849dad762a721b0c3c29e72484c78ad7c355769b0e5878396d70f31b84de394296722561ad31922735f54ce657c40d4ef6a90ce4555245536c73f88689b204631120c285698fd8f6b21a436d6a30f288c842544292ac92f6922564222536484649433954c553f37)
(k 8 5 12 0x97152d527e50d392736540c844ed8e53c698852a53f3f9085e836aa5aa26d3b63cfe4a4ecad09790af4589524fd4f530a95eb5492aa67e84da169a2429b5e89ba1949139448bd5489ea86574dc8676c7878282815e8d3250bd318a34f85eaa58e18e4fa6c8ab4ca9528c70ae9f97c6f27e499fc9fa9c866f1106faf93e272954e852a8c5eae6932729f0e6275c21627349d4e7e13e9d24c63dac27ce19fcee4a09f4db1c5e9c23844d98cc753cde093b8ce48698c21536c73f8bd0bd4994a9d10922682a34fc866f05))
(br 138
(br 124
(br 155
(k 8 5 12 0x26ca714f3f0934ee7a4ee42670a787a7e4ec2c5268321f1d54a5c23cad8bd3ca7e4a53429e9b3b87a9644450d3f3b0813ea9c166824fd429d90b4c6493b9696132869a3c34cea7d4e89b0d3a09ac23da6a790841a5d62c713e1a73f4985709763c7418da68f0754a8754ea7f0625c8f053d342951e4ec967b5f09f5365a5732a8c09513f4d5bb4e7a0b147b1e9610d518a3485a72b14923ede90841a5ca1a3d62c703cc85a69f9d8c712b4aa7e5342dcfb25348a314e4aa7c28ca5318b74fc94a692552cada614ac91524ed4a58c958f3d0a1d558e698d39d8c714659a0c86be7f)
(k 7 5 11 0x23b2111e9d9fcafb4c3fa8d4513a162a71265ba554512a29cfaa3a6c343193a29d8e15229d4658b1e7657c14f2bd167e8f13b9fa744786b4188cced4ec79089dc3426e8634ca6ced4ec7969495144a8971fc24d2a850953f94f5fa6c36570f))
(br 142
(k 8 5 11 0xa4af50f14b28ea95e93e52c51c8469aa6569d1579e896aa42dd4739728a934c2d4fe5d8b769d7e42176a50bbafaa45496e5d87f69c46561472b152afc853f370a590852c856a5888f11eb13f9211473b14a9b1fe722549d92ab12eb2b09f13e955e8a728d029b44852ca7afc3c69a861febf370a896da6dbe7a3f6973b0afcc66f5d16251a9ea686b34c7f98cad920de95192a5cdd112769893796858a149564d2450ca58784da966e286772113ba39313f451a96be0a66f28e9e484a34fcad52c7)
(k 7 5 12 0x13b1521a687cf64abd10f5ea77211524f4548a99eaf67e1464ed63752929b07f205465dadc3f87f4ec39a4d469f040a967a0fa819daa4478d35a887aa562bd95869af42c6b6a065627da6225533b90cdc9889ec86764f490cee6e2f47e9eca6a1464936485a6a59596219d210bd28c87c84af430ad51835af453cee42d315a1ad7aa94492b0b513ea50c952a5490974ad9bcecfec7)))
(br 93
(k 8 5 11 0x12d7c91d4447cd46428f28e8291184849c16433f0d3888f91323aa556e4748e9217cadebe21305213119f87521b4f10d4a9539095372be47ec46a21328f4751921ae51114abf42dc929f84787532c94fe3562309a3cac9ea421fcbd8284795c4f51f7725617aa912a8f9ec26233713986939a982c6a6bda183c8da37af42f52ad5888287535e9534ec8441c7f49885085319956e23ca99534ec844eac4df2b29a524908b137dc54da982b8df6b1c321a1cb5f213b2108f4e4bd1552853aa9112dd90d4c0dab71432b4c836a6d7a2244aaa4bd6ac444e84ea86a62544aa14a0aa68327e2c6a68f908aba87539683fa3c534bd47d244796e17a8f356bea7132264d625cc6354f223ca93a886a3cfe9595be67b0f)
(br 88
(k 8 5 12 0x12b83aa49fbe42a6891133b54c44e526e2f4a9d0e7e18f4318e31ebf372a628d3654cff3f7c8c71125bcde0b091ca868e5a1890d4c5192e634d89950c4ca14838c940c342d532e55b89d1e42798f6913a63cc5522643ea14971324bc844baf4c72562573b54d0229d8ea9888a9143546a629d8f3b27654c1fea67daa8a592e8f288c7164f32121aa59114355229c53aa52e2047d276a1a750d3fcaca190750e772d7cc3c07f95a869b8479cd8f250a963c461347)
(k 8 5 14 0x18e8f88bf431e23091098690982870c84ae94d4b8c9266d631cd3a3bf6233f063c75ca0813767e26cbba7e6712a5eaa58f119082a6956994d9fc940e6c7a9c841bc9f3296f05054b1eda27c8569c46133710d9c95248431e9b39698a9063ce69b53a58e54344da5c32ec2a9243530d3a6b1e76069a24a963c84379a634c639bcbb2b242a8847b4d8e5e8c74755353888a6cac9083f91d11e3fa55a69907f5b8b2adda6639c867132b7548a90ae2e8a531ce42bcb67e2a4408855b91129a31ce51ed395d4c4ae1a474972574d4d90d2ae86a15a60df57434cb54cedf30f)))))
(br 91
(br 124
(br 138
(k 8 5 13 0x9ecdd1d2ae13a55cd72726f1d4aaf44894628e6e0caa30a314727868d30caa39ba54698479c5261630f31a14d629c24e56b114b49abc2154ed32125391d292632bcfaa340d3418c3e97a474c721051b4e1b2b878a2842a9d45a6b4c27e1a12a5d0fe244fb0d31a8e4e2bc0ca509fcc6a32424853e2429f0f6bd4e82854a4288f4093f3d2c32124a8e823cfa635be9a953fb4e6f5f21a10dbdd352624ca2a1a9512624cc6bf4590d51423d2a8b18ca1cad760835293a19432c9414b259ed7c52d1f4d4acdc5e89f13e7f4a8499394f95d15a747)
(br 163
(k 7 5 10 0x4744986313aa152e132b12b0695eaee4a09510570a9e9d95aee5ad313a4fa3a8895724e1a2731d4366eeb10d1aac521a831062658a8b0834789d2c4de3550d3faee1250d0d7589d4e5090950870547aeda727)
(br 158
(k 8 5 12 0x69977212863186390c3c0cb21242a5519252132169cdc1fc635d90d0b1548c59c94b370d54a88698d4f0f5190d05d84cdcbb69cac194b11053290620d62a51aabb5192b08595906a528a2041b61a6f5286d59cfa6312b47aeda7270a31ca69c766e434e521b09958bf23c4ad3ad3126515762568f69c1c5f92623c4190227d0a534319f6c2a769c3420d4626f416290d28d770993dac34e5614da5c24c514f4986586bac475213590912584a14fed39b89b24c40a3a8323a0da40c8506a5136256c94994d25a4852d359fd06b111d4b672a689c8a542c84b6a732d4c89910b214088f0d62a53929a8511e934cb4c45952194d39c98e56a713a4e45390a35a76420de0ba99534d6d3142930fe538a76a98e5650c9ca869996aee1f53)
(k 7 5 11 0x25b0f06b4e85e842996ae634a8635894d232e529a5194958c3ed60a387b5447a3a9dafcac28c8f14669a54ee24c18d2ad34289c9dd064e44ad1ed320ebf2714b87857e0aeb43e6e2a64ec3c23a854090f1163d52cde421470d2862fd059cc7414d9c9dc9f51d7e4e0639596b93a0424e4e47642851434de0a146e187a76a2c5))))
(br 130
(k 7 5 11 0x1272735f23aa2b4c498b12be9d0f64fa8e6f090d54588f06f6ad0d7635424e9f6a9254e89d24e88a7ee693759314648cd15a7471390b144cf493a7262ad60a517e72c59d994bf51898a5410b394fa244764ebb69c345ea6e4349cced8b21)
(br 136
(k 8 5 13 0x22b37153878a9c3c3f50fa9cdd764ec8ecde2a950bd5d90f272bb4a86496b3d0a99ec3d6234cc521e9516a5787f24e1eb1408931155eb4c43d2695126b10c5458a918afd0c94a8b154c554613d54c55a66514e6288aa54b1498a769884ac4578894f858d24919dc5546819b85dbf453c3c8790f5da542ec6ea4e1eb10bb7e8b18785d9530f9ea8dab2b0d33143567abb9585d93d9ccadd70d0c5a98548a909ec540d4e1e5b4758b114e5da461f3d12a122eb588a762a044f52aa7c36563ac2a67a16b3d5287d2f48a9ee8a1a4892a42257b1547c3e76126549392a6a70f1ba54b4c8795554ac48e91d42b1450d1e27c6eace8969858a249f54963126a90a90dd3fa06aea30fed3afc5434c289ba2a4952c6a28fa9aee6f21)
(k 7 5 11 0x90a96d314627da72709328e1a87ac422e4e2930d484518e596845a65390819ca96435b87b1412b27699274350f58927232810506a34b86840a726390c3d8a4851912169a7434e4e50498d461f0d5d840ce4a993b04c9ae735386c3c87ac47ea5715649312bf1943428e56fd05193ba9d441468922c64a56e64e6a73d86c3dab1d))))
(br 79
(br 157
(br 138
(k 8 5 14 0x3dd2b204838bda08b5a492b4e68e286254fe1a48350d75392eb1c5192b478f70bf4dccc7b883cf6668310ad31065894344a8d8e4cc49bdc1d5ee3cb4c7ba664cd061ee8969b1d7b1111624c49856927511435da1cdc50ca1cf449afd17459393d16247a4c93a7b4511e62a730d999114345397a06f4793a9324a32692a74a97f4514f478aca3d2b3305e9e64e1265907fafa6e6f2169850c85271633316227424f5d42ac44f5525551958b2e668313a4dcba0e24ed1d7ed36389d18ead1063f89d21ab13294c4e925464a68118a31526254ca12b0d274ff2b167a2862c35621065718b4d13a2958a6563c9c5498a2b63f9646292a274959edbda65c461062994d6c715a2b5921e452a0cfe14a83314cab193cdd46f9)
(br 123
(k 8 5 10 0x2f451933122a340d1499893a2b542a4224f6a3506722a5271133964864a7283070ce4b693093c340c33954b1d92a383c7493a722a7514e63a2a33107f24d4628c5194a29b4d93398686ecac70926698b7d651e132b151c947086d528e113aa54188f0a636a8d26266bf4390c14708eb146c7a882a59258d7c2a4f2c723e6611f450da34d7a99b1c698e134d7a17ad554cfe4a23c315c234c498b151dbd2e126bd54cde4311)
(k 8 5 12 0xfd47b4c3f47cc8506136fd2431169cdc3ad517c8fd3e445a4c708f908f7cd469ad386c9c8692d07986c9dd6434153373ae23211c24b5f22a2f9829211f2930f975a8e1b279eac47e8083b7c4546d5232116a390be58e27b376984990621a833f91943516e120e17ee517ed328e32f914628cb095b9ca95a70593b148690d6489d19651b95071621e4b10b193d341664efd65848d260e274b151c35c215a2c45ec8552cb052c9d4658c9425462a8e4e4f48cac49394d58a3dd70d41df215270c345498b4f0a8aa642a38419971923a2a30d41d7a41e7a23daaa958bac4a92154819552a362bf62333)))
(br 169
(k 8 5 12 0x1393ac96a4251c839fc2f68efd29a53592eb14747b4d217bcac1ab397bcdc11f393adaa4e48f6487298e3251ebf10d648e12f52647bde333306eb8434e5608f63aa57b099b891109458e169b2e660f2830a99b8a951d8e1926a9cc2257aa999c2424e4217b3d486560f2bd0bd5491e6311e7399bad621332fdfad56283852a2f67f212921ab412336d418852f60e534a386d13f49b4d52bd47ccc7e95247862b54e19c87919424cc58eb8643377bc447b93909fa0c36906589cdef439083152d6984b686b175d1c143b7c64e623c5889c8f321708a1dbe32734993950da6f79582c67a4858b0918e0e34310ae1908386424ac58c84fe7349bde6f05)
(br 124
(k 8 5 13 0x4944264a0833fc5509a18bd1fc24ca70a596a7a7f8aa55a73711650dd611184a3cc528a1fd2b1569cac5ccd34790921a849090f6a19cc8cb4d8ebf1393da860f6c769c158a12a86a44698bdb0d14c72b65368614a9348afe2a21a730f629686869fc4b4f62f56142686c728610a7986bad632721a8a85ec55074e875c4423d7b15ac87f0214bda188510a632f6c35941b1c3f89d1fd265256109d92e0c1fe6e63d0c39a3d06244831fd96530fe49a0ee508f4993a25c3a846c708f93a0f0d41c24848545530d65bad6333)
(k 8 5 12 0x1271ef374ac3de563de661fc93ac450a5629a7f4ab4ca0a73338ab1c49d262f48323e670d093ac5d64341d6632b14d2f52795dcdee09397c5ed451f0d99b54869fa0cb86b96666989d41deee10f75e8419633f6aa1a2f49c8f769c750d9b8a745483bac2c51563d0c8ab4e564ad0d17e7598c2c57e7bd34435ee9907baa50623ce64ad26d51eee10e631e2a2a44dc54a894347552eb58823ce725125a29256ad74868a8c363250c3ca3cb192aa5eebd99c445cc16325b1a3e4e2124242c48f84d8ebb2763937041a3ec72709cdce4eeb868f720eeb20e41def73162425ee758314e6b10e2f709b58badab4323296884c95110ea4fe4af747b4e5705))))
(br 163
(br 124
(k 8 5 11 0x41d3ad3256eb04eaed63331054e83ba1ab15dc9c142bb41e561430521b3993aa617641d2eb199cfc1dc65aa5d62962a43486aec52c567a24ea521a6aaee0a38441daabb21a29b0d5694b154a86329a319094555a8119695896c1e120cb99d362b0d1079fa75627f22a589151b533538790fa1f49d38ac44fd62cb3f91d24b191525e9278285eccc5ea0d630913f5494513a714a90d1064fca6c357b3358c557610aa71c212758552bd8a9e429aa784831cdc4949d5ed162a9528a255770569a3c38509928e534e5a23cc518a2650d58c248690d48a8b1508f52b4e4ebf)
(k 8 5 12 0x47933515aaf71332c64e116a77ec3449dcb1922a465522666f12b698a97ba3d7a4cc8f20e2ba955895a7f24ebf868265ee8f4648caf4649310ef395292b2db395483c9fdd70d6a84e92747bdc47b94698e50e32b7bc1c32e670d70c74479c23acfd6a869a3ce11fa75b54386a627a255fb2b6acfd5214e20ea6811521ed4ed5045563332a6f79b8fd1faeb1253ad633326692bddaa6f12a45562455a61dc99d4c1631924aa999cfdee8f5e8bf1459e853cf5aa544548fe794fd62eb073648658c92f51ea999844af6a22a2bd8cbde1b1109fac4fe27e7b11d69a3d4e3557611254c897bc6452ceb34c5adab2753e566f1199585f849610f2d5939191ef27a2a3d7a27295a6c6aae635673272da31939b9a5719031ac64e888bb35511b486f9cbae1b05))
(br 124
(k 8 5 11 0xeb2a23ae1b270cb6989b0c7272b88f37c3c49d4f758a6c34cb1974316f869372a30d95c9e1eb12324e519475d64fc88cde4228c509a63fcfc22cdebf939390bf45c9ca08a34ec845f94e275462fc54a8daa14695c35635121a49c4aeaa81588a749dab3d87b14a4a1a47a0e16247b2e9e146d30b18c92169a3c39502496ba11ea734d0a579f8d5096c35964b6a73d1539e93a9513a2747093a5745a7ea309fb2cfe4749d51a7ab187ccc53e6e4ac8798d621a6a7cac0d667152cb5ed151e2fc8cc9487a4ab105d4d869c864abd4e829d2a56b244cd06b1095db67e4ae9e53cbf3193364ce61b15)
(br 106
(k 7 5 11 0xeb43c1468f8e93987bdc878fd888445d687cf487a3af795aa4888a94648f2a64467a475ef0f53af447933888c529dd6464518bf62ce40c71953879163195188f14ea354d44518a35388ccb55162b861e2eaa8cc41eca53264e29d3632553391519887f09793a9e730514f548899c877a8c45ef0d)
(k 8 5 13 0x1163f6a70f1153dcff2b29e7b9154a9152a63cbdd7a8f14617b3114628d1339878a5aa420ea998d7444ce5ef0d1391fa7bcfd524f40fea7ccd52f7868a91535309b5396229e2a4b95326cafac5530f1ee1eea958854baca7ccca883caa642f737c346993f7b8a734cf234ca986994f34e3b5337bdd528f5ec4424eb17598a262b1133211362553223b2764c34888979093a27469cfcbe44444c851ebd7bc14434a96985190d95a3e4e49d620f2a712e9d16225d4620d49a8c348c890c3d4e41c44845a9eb6851029786b958a48454e1ea711d4657a90a745f888d7d465288eaa48ca8c214aea54e93f0cf0f5390728c32cff0f58c36662730f28c42c84bd0773790f5892149e3aa923a0f6427285ea3c649fc495cabf569112228f03dd4ebf0f5383d21490d9443e6e47c75528117a2430f1554ad371d54a75eee1))))))))))
(br 117
(br 115
(br 143
(br 106
(k 8 5 13 0x133212124c8888fa4ca4e56133211330f4244ca129d5e888cfd0909d9867e4aa6552bb088cad262c7354257a58c13d0f6b54a9c4c832c461229d09444194ea4c9dd35021eb2819d8875861e8893b0a58ca3b0f4c8329d6133f54a8c51a5629e422c44d5621355eac553311524cc860e4ac92cf46f08cd8cf6a7889592869982fd0e832184a7c90a6a14f35242a194351d0490c26324444fd071903a8f2a14992f4e8bd2325544ccc242a38ca9c9089397c244be622b3191598ccee7e1272f90a65fa14249c44a69bc1264ac84eb090ee4649d8e8779589dbf449a564299222b590f0962b1cd46a7162446124ce5613551c3d090da214871153a1d52b3)
(br 78
(k 8 5 12 0x464ac8a99b8a917e56533438cc748c9a65ed0458cac9b887d954a2ec0e2bb5e92552c050fac8a90a959ac4b78eebd9789bd0c4ca870f14a5e8c549834d3293a2c1e832117a449262eca1a24a1aa61e0e6bd2de9f2cc2ec655ea2483943908b397aa6022c5594bc51a830f8ccd49a812a9f159cc404e64d4eeb30a50fe4b282873e8654ca8e86152b328c5653d54c265e12151d0c4d60224c23a8e5e8b9b93524f2528e14b3b92da49984cd7687190995189959c3c28c4ce829f3f92f25f3d54c26c2f9)
(k 8 5 12 0x12a2d53ecf12650d3e2cc9ea7c548a99a90ceb3325628c90c26822a53f0cf5186d1f43e9fa953dd0e229908725699498b31438ccd60250d3f8489f2cc1d4fa2547293e7f2ed0e22b125e2ce8ebd1064c88b549660e67b1092a60eb14f859cec9da2c419ed4e42469a0e2c441e5685569076ed042a67e395fa1caada08b18cc442b4a98391197cd526464c90fa72cbc8c9a637642465cb411a624d522827d9093914f19232730a78c8caa972c4467893152b13e86eaa488c654f3551a044fd5250dca176831527ca8c2f4f941dac5391932546192a329e6b3f2423d9335f864cd45ae5a4e4a9a6be5468b28e50d35b585e8a329caca4df29adae7e17f6b459ce0217a50e832102b5469354be61337)))
(br 147
(br 130
(br 124
(k 8 5 12 0x232a2a0c2f542cf1422dc419dd3ac516e295462dc9f13ea9a951e5d88f11ead15aa327d9e27c8315b4ed3ed312624c49b3e335317a5dacc5089f33d1e1473b09f9dd86d24ec49d744f88120c8ecf8c9853b250a514aa39b89f2a6a54788c8db530eb5b15b4f8754996e13ed32deaf5d2a74f4e8478934ea842b6714ea8d9e2fcb762a2c476722042fe4a0c58ed85069da38b717ea30fe5b84a9b68a731538c93b16641d0e421ec4189f20cb325b08b309faba0e8a9d23a294da2dc732769f4ea3e0299)
(k 8 5 13 0x4ea64a526f3b16e15347b2d4ac514252862d94894ea56cf1326a8d5888a52228923a58943476029990a544c84cd0c890a5a99ac9347892a2c5ba653a11f399a89aa0cb514790a6562464518ada8cfe28ce28b2d59e9f0e62653a3541bd322656267c853e2243ba0c14a919cc940de50a02733f8a1cfd06995daf4465062f232d3b214c8a124c255ab2517e37a65762d490a6422e3215da1c84909a74b4ca7602b3))
(br 136
(k 8 5 13 0x374869f32c1f5f20b55b97e1f27d5889328d3ebe0935288b3757e58b943ebe4ea10c9306f3756e6b2c43ebe533010b3998dd1f45998ebe81028e9e99bf65e27ca12557e1424c9339abf47d47865c8451adc90a657628427e6735142576028567947126599434fccc0ca8f126817c85b91e9913347946655489928c3aa05664cd432668fa69f4a48fa47ab563450b31ba3ca56421664fccc498dd166c94a9f562284484f20f2a52c6929513390a7d9ed5)
(br 135
(k 7 5 10 0xb54ac26526116a51329365b145aaa66489325b4f7c89328c24d46d39ac042d68a22c52b4c3a93293126b76284ac9415b417ca8d9e811255d8484febba18cf11d90a544caa52627a2559f21519410933b89337aed66d50b15995317a92cd60219e2cc811f6874117a504cf8cc9480a664228d2d26b4f1024bc69cf4d6116cf51d05f29d)
(k 8 5 14 0x4ec568a1a3d4ae5050d3ab309f59b5433c9f37a96823948e849d25aab397890a3a993244ea957f3325e23d2f648b717e518bf9689313750d32b7157a2a5ab13e9cc5f946294a32c65a28ca1ac4fa8f126af85bb4cb12fc614ca749293796cec1ae5a2be23d329ddb449cb53b2f7c92516acf093b594ba1cfc8b0499322654b339083ca544fa1449946528f4518b728caa7d7c8a3121a1a66631a699a2e6e8f13e5a9252662886f144d29f1f20fea33da967624ab708f28a7c34d17373a92514b3326755112b50de0f66f2886f5085bd256a955e8bd16e2d4deb327e2ddf25d0f929506a32aab084ed3ef9abafc998a3214ca763b01))))
(br 135
(br 78
(k 7 5 11 0x29cf92562de121f5097ca4c378a49bd4eb324a8e9019a841903255e9434bd1d7c82ddf2931f2b3a598429e764990113d49c252a4b44b6029ea9c8311684883254ba937c86f2c4d30d3829f2414b152e6b0159a1424c3aa0a41526b79089913283132264849dd07437c8b15e8b126449d4566bb06f6a8ea1329325e50d2f1269dd3e428358850d199ac2441a9d0ea9)
(br 106
(k 7 5 10 0xbd1219f820d0ea95189510e37a2566a717a4ac942b69ac7552c527249492c852a4942555e5cd07352424e4952655f435eb3c4e6422422dd265daccbda08950bd9cb3e4a2f47f1665ece4409114a97a3fa254e13b90911a7a9d533d)
(k 8 5 11 0x90a8c3ea4c29a721f2b79585eade4aa714120b394655a272a7093a094f219eb1413997cf4a725e3964aad4989ca4aad2733d51b3c1532f8496a4ec43c452520a7ccad4e26a3e672a312a1fd7a6127a85679352a49927a3e53554a4d8b4511d11d49d2dca47453ab5f20f995962a75482a73995b4c95854e732b69adc4092b49aa41f44e656a74987cd054ac512629709908b509b41729212134b7c88322295a9c4388790c2552b19e858b9411705908a9152959ab7490828d52b129ef92a9f44d49aa4e964453513305a18c92650520b3b45d14348951ada6538154faa93242a482c94ca5aa954629d25146316966b49d4e028f)))
(br 144
(br 153
(k 7 5 12 0x504314a5a08a988d4c548a95d8549bd665753ed52fa2c68254c9f478a92c45893e459533514a4fd053a44484995416a8d513a1f54a176fd6ad0427ebb6ac470687065a75522a562292fd6aa22196c51fad51663150a5da76829915213ea91322566abb6a8a92ed3abd)
(k 8 5 12 0x4f86d4cc14a98548faa35285bd4d322bd2642414a6d82a3a99a1a3c126692a54a0b744a2e0a2a57a34cb7474852a5329d09d5ba0a2745eaa68e24c8f26a1955275093a38819eadcfa32c65a144c943969cc448891fe962dcbd3ecf6822a6b7d0c96cbc54e2254d11506873d10220cb34e893a588313b555494b28b3d1029d39d1e12b10509e682202b74c8af28e99549052db4110e6a8d54c8cb2760b2f282414d30a565a4e5f6307f65cad16c512b4989514f4a9267d58895d1d32152990b33eafd3a1665eec625687090499fb2ba48b306ec252a750834aaf68e7d08315293b4a65aabb))
(k 7 5 11 0x5b45156e1f5528f1095983eacd6e0de7528aaa881514ca7d54ac42ec9fccdab2b14372a024b53526a1fe7f6f4e899315ab1d04faf66a2649983fccc9972a3c829054266a0b30ded34590e27d06615ea76022829917a5fa749f97a15f6959b557725)))))
(br 103
(br 135
(br 134
(k 8 5 11 0xb708b93c6422d4632c45a8e7622c294f29b116a30af2c2a335a4ea741121a983ba4e564ac136bd4494b39041a95365ba15164fc3c939a0cac4088b102a0cacf2a311213993a043da4cf3535392714a418a524e8151ce56b0515a42a124a8952dc9ba3a28a65938958fa6493893d166e4aa044588b4c91f1332715b41409e5462744aa9c13681538992168279498c55051d2832d2d72726a4d63f6314628d8a28e8222c3ca728153ced06f9)
(br 106
(k 7 5 11 0x50cb74f45391d50c9c4767b39272143399284cc9642951325089524aa131853c9c14e92ce56e12b392664ea1038d064e7949892a867f092932bba1c844244cd0d62255095794f3541af44a8934e8955382327d49d042727da0a8cf21549e88b17a9382a9c1c5264fc5391649af60b415084ea6b0915e27612538a31224e88151c24a79f91c4b5093f94d4f52162ce506f9)
(k 8 5 14 0xc992a542864a21292d4c1fc8ba9c9cc642492cfc84cd506bd1415084f56e853189b13709105b5a9d06232316134b07d0952ecb6d72751be41e50a56849ab48cc9dca16e4dcbc5aa83391361368b4187949c9d7a16a92abd211397b8a61099a96d064bd262bc539274fd354da0c4592b25f3730a4e8a1164246f116654d98c928a73ca4ea6bd82845841a8c8b3e853a0c8ca12368833ea8c9e49d0b4d20a216133d146535394188cd353227a7d1353eab6822bc8323e9e93d9ca8e133714113319146a08b59467953c9e9a4d4a74255a1e67b537ca0420d0a484e94a8bb24a84857c93d4dd27b37a4c4588b9a962835e822576485735bd06143532a72549af63a08b5f8855dd0449ea61847f9f9760ff650f6b70bb8497542a30316132f50a4c29c9a4246290a999f899212775da0df29d)))
(br 147
(br 130
(br 65
(k 7 5 10 0x7958af453c84b5cdc495f212551be6429d09f528812949cd3c52dad46102a35389f13f110a34fce56b0d14e29cb59f814a40ad69a4ec65df4b13a888bd778779bc5fa2e4213aa14945e89f51a2df343)
(br 73
(k 7 5 11 0xa510a4f91d1d52a1554b5e89f23a4ae6e95478bd1b4c540a9c29d2a14e6d0a78ea566e4844f9165d15f08b3fcde72bd6a836be4bd14c3fa2d3aa123a2f404aa3ecb1da9cde4ac912a11ea724a08a53b549d3daf45282a9f28f53a56562d6d5294c61d29d295166f)
(k 8 5 13 0x9d06d3783089547b255b2522c12a6f47ad4658953d8852f4ba08e6595d021ec5e974216723be32815a87508f4890af916223cf98ea429509517e1a13c4aa8e7b26833a54f28110258af4dea71252d57e9f21a47852a6c23d4aa103cd454a8b14ab59b86111e8b14a4de72b55f88b2ec17b1da088f1b64a9b3798c9b8a126c474c7375e8a17789b11ea12fc5697e731362dd425f94c4ad6e2543d9b4a517e8ca751e1b439a7452a54204c6bd4d9be4a0c6bd1de8f0e69f5a8a524231a6c0f25ea9536b5cdc4a91d4bd3a23c9d5094711f1d1475ba7642bf45d0c568951b5425f8bf192529fc54d7e812984ac4407ef9238574aa041d4a59ed2aa153852cac9a9d42764286d4464d956b21a4363a17d1d4e8912758abf459111629f14a11ea536a22ef10202febb519cd4c22e7269b09112a31958c356aa3)))
(k 8 5 12 0x2dd32106992caa547c749a88f0a15fa5f2d162a587f9da5e2c6ba7d8c92524ac916eb52af5f17e50c4d6a6bf4f89bd4c58d0c255426497f257ca3e3b01058a7e661374cd4c5289ba6c8b27eae4d44a9378ca951f335f8a508332d4b195a853945519452668158cec628274c5b5a654627495040a8d3a8b2925766e99a9afdf30d2663bc56a6c7ca8c26c637cac63213f5f0ad4fbdc7ca8c4d8ad4fac4498b55189f99a54519623e4de8f6488528c568ad3a8c942a7c99a54518a4a0c9d8ad92c6686162e599a3c56a622b42c4faf98ca057e23c47d16a311faf8b524c47d7e0b52ac7d06a39d841a7c26cc62d53eb11364582d50647d5d3ebf99c661a3e5ab11))
(br 143
(k 8 5 12 0x4193f4dc245197e2c4bf2864f8c8a32c44ce32b50950fab14d9338cafce745202484b117e53a0c968c90fa2764f2e9d6baa3099b58a35f9cc162654d89d15a45b157e26c1d4baa327e4bcba9d50c25f3371219c933445de7c942d50f9748ef14a9f588a507d88a8c7789e9baee764645191d266b18cc456a3f4851169d9e411739628c599c746293f316c6f910a31462aaf338e963315f36d0a3459631394c902a37ccdc51a667ea557f0d)
(k 8 5 12 0x28ea64cca39bc949b88f99b244f66e16a6d13940ab632a18814dc45939538a75b8a73cc84368ba0da9d5b8b716e815ac65470506f22c9ea8e0b11054e96a5478771329f08552841a94fa21442a6d32bf28e8cad61a14a5a9aa29643412829c89b1cc56ce456cd53e27c9b2d424eba3b88f4fa0e1b19888a9a9b1909125484aec8f9b94ba190916b37518bd4248c935254df2549c165642428e22b509f5e82d53e837785ebf63ac9088b256a26c90840c966e41a8c4f6c69092541a7c3989b49af61305041d754a4e93616b535185188352a3d117289d266834fc665ef7))))
(br 130
(br 91
(br 147
(k 8 5 12 0x3a44654eb10a142858c653b011d250d764de02bd13a44676112d35e90120244a7567351372724dd6a3a6835f9e864c468f2b0a74486f4bd8a26ebd132a1cbc2c686116dd4784cd744cc953b3b8085dd0d4514b50c69a94bb4ead2991766ace68f2115f9ba865890112a8f0c6a39bd7629457e6e991374ca2d8a2cc852d66f34c5067a3568f2b5392f12f80a65250774cacc26e8b62d0c9b8533d842acd4ea121e2fa562652528f4380b4c979620ef4729826947a1c05a64044f6be8cdad666f4ebe4112b5081226762056a0df390de5846f9da3ae925617c6fb5be5a6a79e858ad4936289d84a90a215326f58ace8f0d)
(k 8 5 13 0x1ce426a9455dd0c5389cc467aa3101a28931fc80accd5262a09416acae3a25a9d09d5eaee4a2034528a13a97c0516890bd25501a28bf4943790a5dc053a99908c52728b18ab50de2ce8e9986c1c6a83da854e24c77d0e4a474ef0499c61a1772d77a248ebe46a85dc844356a891aa86ce49b8a713a7f50be546275275b629410b57787cc267f2d1a6a6a724e4abcc61a3bca74b6822730d5a89384cac2ec96ba61a9a9110a358ad496d06573b1f23e4b34290962cbe7a25f250dd909f2a31f24e4a1cdc265f24d9688b6ea3c24299132f92c50a265255da76030f))
(br 79
(br 147
(br 128
(k 7 5 11 0x50c5a8b5376321324ab7563530f929cb51f2294aec7449b24da4d4c96ed86764b40aa7539b744cafc2d4da1b66ac9a9a3c34d969791d24a14ea134af4216ba23a735a8d31fe4ac9a9b1c075276ef909bc4bddf354c84d4eed309a6f2421853fb0a0c9a92f37a257a20c14a59afe4b2f0a5a3d0ca188f4594e5a45f88f37d745296623da76192cedf29d)
(k 8 5 12 0xd321acb2f255df32b1661fc20d1d47b4df33b0d52421e4be7bb492b7485a4b3af9e4154d52a6733d9bc1df799da0d4e4440f6bd37841bbd3b210cb106ef4e95d0bf314861b79077acc3fa0d3a55e1af94c8c707b5397e4ae8673276a1a0d6a504598a35ac367ab12561fdba4e81e4e64acf66f1073b5388cb7442c340deef90a829d4c90d28c4ee1a835a8539e444686990de5ac3437892b4d329d5e8990ef494f251c9c947a0d4d3231883d0447507a0a8f2b499bdaa2f447c44448896ec6420cb18c88cb4c8347ad592f7))
(k 8 5 12 0xb1a6c84b548c861126c7508b35a96c21343398a9c65266f0d59ea424264a1845a962c7077d74c29d8c858c844ecd6b69d8d5464212714e8996ac86868323223ca1c656a11e5f0c3198484253656e4ac72757ad30478734e54f119e835643434eca3dcc4788cd5c77a863bd4250d37473988f11f5751c93b99bc30273848999c93915a612242b4b52fcbd1d64b4def2b13616abfa98ad4768e4d45acf50a24c589a429536216da79126184b131a245e8dd1aa833f86ea8536484379067f1aa9baea6444536b513a545ab257b88326c4d847ceebb1d0bd4cc84639399d8bfa9c960307))
(br 73
(br 151
(k 8 5 12 0x1352cc2f66a9909d3e5332718e2156626e133d09b84857a6daa325251aa9b23ad39588ca4a6f19258c258e10a99132b159895a84792566aa25250de2ce4e2842c7216a9bd3669a6444844abc52e4a1ab63959bd361032b69c257af726e2322761ef913abd22228e4e3e6334f4c8378834e91c26d1e26a850de59c9d8ec90bab258e27af94eaf64b010f257884ac58e4244c93d6ace4101519dd3218ea545c9df2c5)
(k 8 5 12 0x84c946984e61b1d17721050af48ed74fe8334d323264a18a6f34d1122c3f9a6458b11675f1aaaf37d042bdaa9a9a72595c1c2757613a6abe542648a5a65251169295f88b247b9252ecf6a109952d96833f858b1c53d8ebf94c4192153a56314b1256a7a79ecdf2702659739325a60a5274df410bd4ac2ed1f014c92b2f48353cd4445ee21abd4067223c47b250ad31f20d54cbe57607a1bcee36a3c285462854ed59cb161e22c1be4a4b563352724e46f86b160e3546ab244953a59a0c5eb4c1e5aa1f3014c8792f459b546995d4f0f14232d06458b31c47ba8483a08f74dc5998e83929fc4e5f263851c04a61070d1f3014c93d27ac753a3c224b34c94e13d4aa9d1e4948390d58acd3a2f486ac416562c5639be4f3b))
(k 8 5 12 0x4d49cb14d308f28da73f2862f463a94a769bbc86a5a2c47c9ee29452ce516a32cc50e6e3e58abba08a32cd6a31496bbc6287ccd562a313d77946b334d4f0f17e0835ed0d7651901494a0a4a7f59c1c18eb59393d10263ac58a24a711250ef434d852a754727808b520c7ca8c9e851c9d62c505aa951e418a551c04d626c2fd162625a89d92d4c6293b434dc9e8e42488a6c4d86113a5f51bbc2d51e2a68f84b1c518a5778419a615335b4d6a8f63b244dc379ce8627b45212c76995ebd7b859c3c77ad426e1f0909b132b383d1c928f94e9250f9519c6de2ccbd83c044f61e3bcc75889b28daac50d352877a746e8e7535889ecdcb534d8e184d50c2bd1096393ad34d84ec644cb554621442b1c8085d44a644c8256894c9ce8abd132b159bdd0f2f))))
(br 124
(br 135
(k 8 5 12 0x17b3d2429a977650a2d366b0d0a5518a323e102d342cf54e27a28e9643672a5628b32b577410a18f91f10277a588f18d6232c5e8b33589d1671fa590d2cc7958a64256b1478cb599f69e4646aa0c324be15ce2a32ec21b39358a36ab168221c43a0c5994123cf26b2b4549628153a4c428c91929354820cee276b69ea949ec241169d1421f53d57b56824f612936284e9542a93a9380cbc26f4122c8ed6c8ea858a24e255664998a7d25e50977411425e895908bb96850a545dcb4629772baf88110a5d3165f090274d647cad3f10d95a1da64ac6b25b3f0d68e91da688f49a1c24daaa1a9a9e7a2f48cd34a692dad94f6b026442d34d74f96890b4cfa1f4efa1a3c93a5a53e861163ba654f099a7d0e6a97a7602b7)
(br 143
(k 8 5 12 0x404d517a6ab24274419858e86afca5a126a85ea12c79b84592d92a222a612c72722a612d564a4c4e8ba4cc999aa52d461a0d55998e5d16253863ac6aa29488ac452ba6a30d498c70a5a8c3486932a1946a94f89d18e6a8d54fc65422c4d54059218ea1a0c86acc808a1c653a9f5fcec5051949941465aa1272d14d518e7251365282954264ccd0e1ac999853e1f42165ac90fa9b89baf732a149b1c31d3e2648728d4a50896a7d7e9d80849cdc309375493d26e96b1d62c915262854b1c7325ab358afe132f)
(k 8 5 13 0x4bcd30d353977251a62ee726ac443264a1925a5a73f0bd64cbd261bc4aa429ecdc5eb244a92d4cafc9097e17e994e8932654347b4d6e15f42b4c26692da52d69a7499a5a06f64ccebec74f8146485a60c29d5fa66a6b7042c749082ea8da65fa753f3b0bfa7aa209fa8c76c24cd8e053d32b735afc2654a1ac8eccd3e1336149a0d3b2f8c8a307d58899ac58e831464bebe2dc23c614fccd62c90b731e025dafc4f8bf80b4e2231d3f2ae9f13e27c166791d32d4f8a6cac2c37da6dad6f3d5398ad328e1fd322658a4fafe1b27)))
(br 136
(br 91
(k 8 5 12 0xdd14a1a7212467e2451ea2895272bd23aa912b4494f9cb75ab0f0d564853b55ba42484afcdd09543ad60e2d451bbc424b54a92612ad559a1432612a9879452570d2125150da09452a70d93afc4744d9de4a9f5aac91273f8aecfd276ab768eb108ea551e12b0f0a7958a79e887a564729c95c252ad56eaec2cd62324bf7e8d31f60e3bcfd0b1939de7d1ba494928dd2467e735f9251f5a61ba6b0e56e922b134c465ca58842aa43a9bae5358fd1bae53fafe4e153251259e9f4979492664edd87d4d1f01)
(br 106
(k 8 5 13 0x11f14647d4edd1762ee665b09fa254e7ea0e2c451bdd922ecacccc54a9e32831661fd46458ef152152a34f566a108cce5de225528353c3c549ee0fb3f3dc12a7d58c7d0e1ec5dbf45d8bd4dc1dba14f1f03e964a958a0c1fcfa1f44cdfa54cf63e26ac77bb240b35dbf63edd13d1fd6620d1917a7fa791616650aa54f0f9da4c0a958942a78f84cd731ee83a39168710624e99bdc513791f84d7c4949a91f7ba0e6645ced922432705991e4e41c3c8c641c59d1d7b2737ac42c4de27242d8d4e50d66214fd4987b9dc7dba9f09ba08a91dea306164acebe28d0f7b8599f437b7426cfa26dba8ca0c59c3d621bc51b7499c64a08509cc83afbdc1073b648939d44492799af5bab14f8a920c7e8fd41d040eaa9419410a963966753784ac7c3a922fd8484daccfb5f1362cc4f9cd558fb74282dd4d63f1902f64aa97bc3d272f)
(br 100
(br 99
(k 8 5 12 0xf72c4244f757962830b5295eed305aac63e7b85f858afd6617aa1136b541c7c5046b20da612ab559bde5e8707b45869af4174ae8b979274bc5a87f93d4c5ea0ea3835d7e5f3380816b4d939cc4ccb59390e835892f08397c2423da60c33b18d06b5030afc0febd509bce614431d1c4bd0a4d4c25aced07337ba7c99a4e49d620d7337b91f49cb1a8a215627b94c4ac790fe95514b18fa4e7ba38576666110637bdc528254724d37ac6761bb414642843aa14a0af4c21fb41464de831ba5745763ebd418f7041af441a469f33378dd11e4da56135f1062f5258fb4e5e93)
(k 8 5 11 0x7ea4c7ea7c498ad4fac4266185321ee8e9f938d328c4c9a6b328250c5ea8499d44a1ad650976be69a7e5ef7021cae122a4ef87837aa41be4e9f0634fa466657498c9c24d3193a1e34ca7c3c93cc67ea91a687bbe024ec3f4c6bf14a56b4c1de1e214ad699334ec994f90f10a3eb4d0e53d09065ccda6424ad879de7ea907316a56b4e4e0cb4caaad397bbdee4bc568db270fa1fa932c64ea901b56af74f827da6f797bbe8a8f))
(k 8 5 11 0x6ea1ea721e2830f53d147ea7269c34c718e15247ce7451257ba3ec769829a9cdd27ad328249ca93c9a74513f99c342a5962947b8f8a76eb1e769313d3c84c985277b83987341a6426727419e56247c9984187b3ca9e43276e8505120c7449ee431f0a9bf925308610c2a98687b8f89916b0d93bdda69f27a1de61599496e8b512659bde1e15226def0f09b7b8a949b4c27aaa955a1bdda673a28612c420d364cc8343a240874da253380b74266834f8a911254cd5262b48913e50a4c77b0207322a26825a89316aa084fa26fa7b0aad759699a1cc29b7bb4d8f2f))))
(br 106
(k 8 5 13 0x5454695c7c1f8b34c8890894c94e4f439612eb515887727d470d14790a3e2c5ba26427c3fced261329f7b9272dc87093599f5634164c1c8f8498c59fce4f220c326733f1393cc3546272a9142a31ee45a4d4e29c2054641c34bd0f264acc0eea314e838687929d7a29c3267a6741d6693a0814336d664a62d446485ece64b3d5bc3c5098a0a94f89f77ccc28e961bc4fa0d3a4c65620e42998f89d31462a644e849af5622f45e9e42bdee1334fc9d6349266a937b749aa4a49c2a5ee9998b260e0ee93043a8c1dc7eacca34fa749092b14652d66757e8a349552938f8215063f526af0834fa8c276421273726f4392aa5eedd0a95b4fd95854a571f5889f24c51cadeec9849352f48490954b145e8832132b548375219289592143b7612a951bde1f2f)
(k 8 5 12 0x16ac72820de8f9388f99820d8e31d66b5a1d332929ba665ef72a24f96a28c5788934d32932be5a86f2d6829f7b8b50a90e62657e9fa9bdd1e16ab11ef530bd2727d376762973b92a4d8f070d37b8f754842d045aa82f7a981b526f747c3c4c8937b8b75e90750c9d8b193ccc2bb0712b2737d4c3e95d7b85b937546775d938cb1629f27612f1e9aea6f79984cc1c83cc5379faa51e4fc92c7c5ec9c3092550e4e0d75717e9ac9e660d68f0b59fc1c9997b27a9a7c26e9659cb3af8835e82a5269baf64a0c3352a74d0c20dea97ba1c93893a6c9aaa6a2bd99cbd8f01)))))))
(br 105
(br 115
(br 143
(br 78
(br 130
(k 7 5 12 0xb523251602992bb25286e915911335809d30f1d2a28b35d8efa58505532a6754aba6572d095618a71dc53a9f1912e1bc104ae77194f624b275da6676494a70acbbc978cb255994e99a58566862b33b4194e99a285a98689202990449254cacc619254ca8c9e938831dc449bd76492561bcb35d89397c66a721)
(k 8 5 13 0x9dc8495c1c5493951c6441d023a56e1fc749d6769b93923275177334ee6a95c749586b9091925641e82e93a85aba42ecefacc6453ec277845ba5530f9da9495a424747491d50d52952764ae724d6861774118641d0ea721878a91173509309ed051753a5c844984aaa5860fe54c86a72b83b84838ef41e5e504ef51892c1c87cec14f398790797b84494b35d92b0e75383d0642990b7c65fa4bc991412ee0e2ee1f4320e52cbba98892837f389069bd646196a4deba1ec3da7ebb187379ac0441e8254d2fa58b306f41aec8792524a77ac8714de027b4be764f9093524a90cf48c921266c383cbcd65651517652e0e9bc845aa2a9ac052abd))
(br 64
(k 8 5 12 0x1411464fab40a34ad2e4222282d6e6a0854aa64a915293ab656930fa4fb143851641497a0aefa59412433d20a64a8c7e8a3146fd6492e7620b2f95a9c5ea329984cbbc90cce2252c5e84f6825aa64bd44bbe133714e21e9525ea71d2a9498b31054a9529329c5389529d661f4a751cec963f44453297accbd1662b5264bd4f2b0b328c93908c9166bd848a324ca782d2cd605ba9e57211321c6961f5530713b3a55a1524cc467b0f133090269067519220e2299ae82f89f2142696fd20e13e5e54af42f453c265e8392f2434b51c151753)
(k 7 5 12 0x4c8991d543214d42f53305095839c229c598930ee9996a560a7784c89982aed7b4b2321d449b860e1269525ea782cac24b3b4454a4453229470a652a1ec4654abb14a44532a37782dd768326617d869da2d524d48b132a688b1851522b257eced3e2ec2a66a4ed6e24f3b4f92549c1ed3321243354ac05095e86184f30d7aa118649aa4e91328489954a5416ebd848a98ed2ce737)))
(br 135
(br 78
(br 149
(k 7 5 10 0x1331413a93d9dbe4a087790a6a41e2a2735912b4199b844e4fe49ca999861a2c45a1d76bd14f0526614f0548497be67a990874bdf2415599c93922d8a2724e6824e5f28f24a54c1e661f42550e3f12161926464d62a34103aa2d4a7d9eadd7753)
(br 153
(k 7 5 10 0xe9043cbe5ae1474358deb33bc379161498aa252a12a8b119a0a3abb43af459881294935188f1672f166a30b3978a55192e761d2255868f1de938598a91547672a327aa4a8a38447a6487359412931940cbd163a443d0c4cc1d76f91256191e38443aa4465c254d7b39979392725ce5e41d52e12f6d64b53d9d854a944aaf5963e42e6595ea864960e50c932f52b591437ccf57735)
(br 157
(k 8 5 13 0x45496b851d27a4f6829fa0a40532b31011165da1e9240497c66a6bd1398284ca730593bbc50ce95d88f539155185ec5427a5d61cb6b2232416c28308b8e89ca2e5ec5053c1482a2e3a283534bc5996cf4618a745c554af927229d5208337cf43a4de43d0c3badd764e45ec548a94329d52c3176bb9052c87d07d5b9fc97a9c3854ea913d61aecdf795068a53cb749c23a5b53aa45b852bbe9e414a9d443ecf586bbb0c8490a924858a29cbd1f25da728c8a92ee42c380845b0d27065d855253c50d42c35dc867b35)
(k 7 5 10 0x59d8492a1492d65350ef5292624c92d653580b2c5482ea825f4a8528eb2507d0bb0d0630d3504f642c34ad84f616e7507b82af4709f4ee3844cd9ca0a3a8097425b5ba08891130161890a248327c143a841cb60ae93784d512bd13d2a2f961a5450642254438e84f506c39a96127b353d93c3e925829dd0ebb))))
(k 8 5 13 0x11648676a31f295a4c4455a4288b4ac459473b8a92f13982cac3e62a90cee7aa71520eacb1fa0faf99ea654ec515a15b1951921035be56f2b9e8ad12b4cdf33d62d4c14b1d7c88ab0c526e76ba693253462a6aef0ea4c8a93b93d14b153ebe5960935195220aa50934caa58acba181468b8ebe496bbc7792d0fb7954cf44e5161f453d3d45a9596c51927e855116c33ec067624c24d465489962b2c454ea4c97a0c98a88b539d454a64bd65ccc285f24e5058098a26a8113d90add4e2a4c5242326d24867aa777cec4149cbe67a2f4409dc5094ef98a84f54ef9133548a953a658b2ba282a52a1879cbe67a0639ca4c3e49ea06726b62cac3a8f95292b1025b92d4e54af99e84f60b39628852642f672c327253e0b3b80a2ea68f))
(br 131
(k 8 5 13 0x4ca2ac513527b115dd0c2658a176f941450a0a7722a859fcac56856aa4569fd262a43ea5d8a811468aa9e31553978c52226293516b2525f155eccd1618b4595a3c404a4dac7f9f8bba182ed6743b082f6033f177434adfa264265662ed2b133337ccb64a1c25487ea2c2ccd640516b55ecfc2b2a97093f4bd7b331c32b8a8a396a26527050b32d48b8e97a2644b62cbc15161cfd774327e32cbd9a93f28e5f3308b2f62a26abba192f95d144d4b5a58a962897a963d25e32e7ea999d4e429d)
(k 7 5 12 0x444a593e44444532458e69f9b90520b3d2762d60a6d12ac9082a22cb5aa64828d6bd47c04889115288aa952e4eca9c153ec520a444bd2966ebb2765182f66611999af65ef98a84068e990bba3d0c5f68e5a84cc064b3b5148082a6bdb4c064b1982a74979218289f2ec4f976fd0fe4853e4f4c35dcde2213e27e9a1fc8f25e9d5ebe429447b0c5ae7a9f7c89ead52588cde2b2b))))
(br 123
(br 97
(br 130
(k 8 5 11 0x25576ad12525f195e82ee6b1f778971472f125259394aa6c3bebe22444a5496256a6bb90a7443498a75de1933d1921ed4b3163863a942967b57a988c91977a74184892756a36c3424d1d9894f9c8a51354d99c29d4a938cb1e5f4b03dc463e2b490af4889965e514a2cbc44cc592255210a344cbe7228ca9aec9cc7477901a28972a6bb9084f94e9992c7c9093229ebd09f52c86732f4e8671367b23e6115d28e3f5923e5465e47d2f429111471fae8a528cf6c913a1074f8e8214953093b1d12620e22445377312a41a434f97ce58f3b)
(br 136
(br 157
(k 8 5 12 0x2944faa44286754bbc9a92e54af4778fd07b8f84dab692bd12f42bbe8a545150fe9712e9aa7c2b50aef10e5aca32baa66e8114115d309a65e10a1854a5912f51d56721ec9ea0c2b4ee7d64921554bb5483d8935ec7c5396a29ca33197a1bc7796a8713e525debd4d8ad28cf72f44c341fd3e1de1e66e8724d4226aa48652ea154e142b5418ad4851f16a5689f24d7a28c5ed26862d5072f448575426114f150515688a9a50b492922b5de2943bab4d3390ee4384299d4e0ee8120c77a1cc2a923a568a71fe7a19c7f0f49a27b3327f1d23b49309e42e8ae1e5c221a875a8979b47f0ef4399d7a894d83f9e4890fead11f44a8c1e5394da94f6c7)
(k 7 5 13 0x870a14baf449a4a26e24ea6bd112c797dac9797a4fc1965e9f9b9775ac1b57a15d3856a830f349308e1292b6af5124954915d36a924db5cbd8e9b1429baeca697a47c5ae7f37548bd27e5ad3f37080a257a4050e0f2ad29497dae7221c4190e9f549490792269a5463ae113533a1d0ac70b527ea74396b2b72f5ec353733))
(br 112
(k 8 5 11 0x2760f6c70a9639de420de7b1524d94f4b146324a3a7cec5a9521d6c2a289529c9da7d8f3f09db1c8151c865f1510e25ea39a93f47c638c7506a32f4cd370722a31c63827a1e7f6b4d892ce42d69d9c89d5696b242c710f3f54a6c04e894e84de429d54aee6a5dc54cfc928a98e92f2d73925ea99ab1e6613b392724dd36112bb4eaf409e8324d3a4fd36a912f5394906754da536103151129c8f42fa549f89d9c87a1e4da7d51b1e770f)
(k 8 5 11 0x2622953986b1c31e0224c2d61a833dd4c4386b5e8e918f3f8a84926221efac713ab586cbc31c1bc43b252a4eaa44e6a30d0af95f4ead6c780863cbe1b4b3589d16b54833af66a19e02c721e1d33f5191943e5f0d4dccc909351532114f9cd4e1e4bc5ea2b390f6990534be421c4a19c9394862a55e02a94e874d747487b64864d067ea30e9326629fa432f1461ed0607940d2428d0290aa43da62a4ce5370f63827502b52aaa92aa4cd219e8a0c854ae914a296da28d3b39061aea7227f3126230d75393db261b3b))))
(br 112
(br 79
(k 8 5 12 0x4451f13a10b2788ad4a99378893712141b1e2a2a69b8993a913111199fc56d72f0a48838aa3eb51154651f63c965e24a4968a4866e49492d165f1199a6c6487b4fc92cd63e14b2f28647d3a0da990b5a1d148fa74f727908b526749106a716a7b0b5ae9499ad14a29398285ad252593a3c928f620c82c943f6e6a797842a0c97a6e66c724e49ed65664b37888b524b452823750250c5aba53a2a66f211734deba28c25d74862d53f8fb1e2b3b11d1272f33990d148e91da6a4a9cb1c5a830ad6aea1a4b472721931d63921a2cbc5a8852d5418e897c74a1957c792197ad429cdd408dd4ea6497538292f32498ad62b2b)
(br 151
(k 8 5 12 0xb3274c718e4dc13b1547b1cc241c63c66a74b0330b5888e92bf5d8adad8e31c59a651231c6384aa43155ac3d3a4553718e31e2b511152f51e20a8a9858f25a5859d149c888d26e6c799a6c8c95212c3a62a2a49b9864b3d4d9450615a9335359837552811055283a92cfac75188ecf423c8587d4c4863aa2acc87aa54e152a722aa08a787a6c25a8d3b2b2769b85fa983ecdcad24a2329d5a9459fa6d7a115aca864457a9b27252e320fa612744114b8c9b51ea528d8e514c722b1f0c926a998289d13a3f13a2d6c33f8ad2d667b)
(k 7 5 10 0x13f0a98ea4b0711e2f5774317e18f1113b074dccc2a4d241c4955a41d528f8ecac8290f3e8a4a0b391fb370a78acae3a14a222ad3ea3c9d5e92123e4fd1f1113a474574c86723d4f0f54939107110fd4e54a4755325131243693892a549bc23aa39c91d3686e92b3ba8e2a7d0671bc2da3cd24aca32568f8ea9d8f3b)))
(br 100
(br 142
(k 8 5 13 0x5aa3c31d1e265666116a5e88f63cec63899598bd132b365882c66560b386b2e6616ac721a97087b1cb54a932b33588f1970d10da9859c347365d2c3e942a889ec36632b53851a04529528f1422850651b1c869467f22a5493d2a49ea561aa79da1c5095241e822a608580a3d52cb9988acdc29482a551ec79582554f0d3f4359424554d12b0553b1c869531199fc3597332a221a5f53c98c154e28cfd4ccae5e4144fc9913187a548565aa43389954af48297a13765c3d528127a8884aa9e6206f98d96ba9cc34256a5378671bca55389e93952c34fac79da4c28c5693997cccb514620cb59785a89586a0e66c72ba14e952d61a0b541b1e2a810a52d4c221b2f2da3e764cca6d44aec1498a664cd419ec345ac56569f)
(br 130
(k 8 5 12 0xad139868bd10d56a224e4c734a9d273b0b327f19408b56384a94f0914e5998f1114e2255d5994b63c64da0d6b511135acd7a146891845994a4644ace4a2a7868a31464b94347ab459840accda0e6b35ea6422566478a3232b38688f63ad4f62326d13186a544094abd07911e6d2554ec749cbc47d0229d3916a24d4f5d16a2d53986c9c5754e49c63a634d5ac7e7649c63a1ab54e41856a23c2fcbd4f19262132bd9c93517b3930a7a1868e2b423cda5f97c26569f)
(k 8 5 12 0x778bd2d4734fcdc0849b57a2f4894ca7e4e4644f96677d1477cdc28d12599493bd1ec797dac10eb31df37137529522a6a510936aa57a8f97b2c17aa91535e8bd17a8786cbd973325e2d53e49c24cb565cbc4bd7aa90a516c529374c9ee5eef037af65e22b431325ac9cf69f47849c14506a553a7c3e95514f5d52a4c538a71f52613e54a9e5f3d11e5a939528970b28714a933e82a53e8fcce7a611464f8bd1ed1e89868a5107330a19ee5e20c4bd1e43485419853eb50146e72f2d87949a9d8f3b)))
(br 130
(k 8 5 12 0xa1aec53e731d0a9a657629452a66732b04cd0d4a2329d63884984515329ccec9fd0d365149d23284a4f4b599210c2ad4b80daa565a3c4cacc4d899063ce536615290d55418d2a895999c5153226c2da056a309194ed0d0f2f1254e94509990d0d1e4945dd0e0e4944951e45958254f2a50953cc9490836a3d4a999d8658f218e4d9b6326f06d47a642a72b84ab65e931471332f11292c7d3a515364bcac9a46391e7913a2232747a24809358f9112224dc9d1e991119784ea664eb50f225e8f4e8979e58f259d95350c8e92f9289184a4c8e96a4e493a5f19929329d13a848994aa2484986569f)
(k 8 5 12 0x127026410d32650de84daea67b93a7c1bd122d630cdd0e27c28612c7119368fb7b4989fd4c478893786f52b1c8c9325156609e9b0c74d9856a876596d09b5aa2428aa1b695da9c24426be31e324664e6d28a545454b85aa245ab1ebb4916632d1e2266e24e39a268a993dcbc9b9378e86f13f54a3d96102c70fa466a64e43588937aa58ecb21a4d84db1c86a5ca9ce596879786551537087638df2f4fccc295964e53731c9b88fb1d6a894d93711e754b85089b40d0431d362ecbf1d24aaf90f9c850a6d53331523a8a56587b4b8cb1525abbc9b93331c448deb565854a730d4ddde614dcbd0e21e8f4bc1d552b483b9bca53cb2c3e8f24dd43412829b850ad35d63c942a443e02a11527947a65261532f0f215232ccd130d079224c221c99a24562b4893db1c525157e88922b431125a933273da3d3f3b)))))
(br 119
(br 124
(k 8 5 13 0xc508f2ce02628a50fa8f53c3c628bd8a8c70c7a5af488a2a86b14f72f1052427b4ea662b6c5132ad90d4dcce5e2f48f05acbb1980a74465052568a0af054e8a2de452cb53386a9c8690d21aa582b16762f48a9154167aa71378a9094de7ac518a5ac9e9472f8aa76569f11623cafa5447c8576223211219c92154c0423ca1cf4aca022967a95968a89459ea7642bb9d851a872d0a54788f5d829c75a6a8ed71599851d3452d1c84ab2212730fb39042d5ca94e61e819e91513ba4cf68aa7212a390513295111368955ea851ebb1212725d943bccf49ccce1e14ab5a873d8aa7656c3)
(k 8 5 14 0x1fd1f9ea7c65a562767b8fcbc8785ac7d3e18f5d24e24e512e90ea797b244863e4544847b4cc7d1243d215d92f2d22ee6e9fc841ee7a2a4a727abb90c3e7643c3f97ac715a528a39b84866e8fa38dd1494daf41a482a4850b74b59f50e0bb3da688f4bd7b3744c54152a32728f9e93d8483ccf433ced8ea704cc851ebb95b0c9784653a32c06f929ed3b3b80c9d3e27c97886a7b2724e4952d25f459ecad3ea7014f3b47c9d3f016489c88f53c042966280a7abb131405772109aa767225a6f1062251e23c56ce490a24de9d5dd0c18f25849574e42251e8587896a3c9d5dcac5d84bcea955392b4f92d14a1e43c9d52a4b50aa76392108990cee1a0899aaec5be573104ad66632d28650c52d2d47214ec7d8705))
(br 131
(br 97
(br 149
(k 8 5 12 0xad14756b8487a8a3a552810475535f3bb1c37897af490b8496c16b60e956952e11d3054ac344d95263854d6e1a4c92112149ab43ca5e87aa5c225d2d09743d2696c360a8923a17b110a5afc74962a42561aa31ba1366b5257b1144c5490a822de6f4d9391ba2a50dafcf41f4d6a38a83f4be871bd591fb1f9a92d12d54c563a2552d2be4bc860a28f3f1525e92d21539a4c3df29d1fa24a6d12a4f66b0f7c8f904790f5f9ec3e0a09996d1c23c7790cfcaca7b0f0b726e3eb5c168a21f41444878a58fc1487847cf57a82dae1abb)
(br 153
(k 7 5 10 0x31eb218f5951c54152754342aaa9accfe2a2a75b90a7454d262553631c3b8de9b04db1e4289548fd56c4be7205fa9d5553214ecd417b0dad83867ebd17ac78a85a91ebd2b270835af536c7153436b71f448c78093d43577111215e89b12aa3478995ad2511e9fc853a09543c3ca0c34264da4857a2652528f214ea3d76f9)
(k 8 5 10 0x56a04c717a2d2a970a0a8912f2a7217084bc860a9d0285529d5e86388f31d12bd8892f25f3f25e4bd8f2170c544e9525e890a3d322f48fc3e22126a3c84a3cb5f21354ecb48f93987d4e0b011f210596c7463c851e24e1e21c6f13947a4c17443a257b1125e24e7e1a44fcae8924e42e18a837a245e844a544565e54e435b70837a260a9d8fa6c4860a889114144c90182a544562227b218eaf440542f94789acf49ec848f95f1161cc754a92e430520a1373daf8a8c3e3a0ea9526aa3da48793fafcf54590be53abb)))
(br 91
(k 8 5 12 0x386a63747f49a046e90f2a72170a7421ea62431d8292124e53e4353096a3a9d82dadf30112f485c3150a526a9394190a660a5ac4ac9c4252b21127b5d144161e4792121d329d7caec3f4a9a7470c363a12f5ac345a8734cc845064297a2e0a1f49d04b34945152a0c35128b1412d5214ec762a24f0d11f4589291d5e92b474cc844e89fa651e4b428a9947c9ed649ea224521a3be5774b05f88851b74e1458734bce1a28e1147058690510f28e227084bd3305a2a04425530d4986e88eba52a14c97974e934d041fd2b054e8a30bd1a56a9d4447496b1d8a824e99a2a1a2663b05082c952743ed64f42b36f92d1e8a4f50986be5772b)
(k 8 5 12 0x32c50566152bd1467d86b84a990f0614dcfc5e890a4a7d52a2df216b4b095a08952a4fa2f56b3f12b2b0d28b8aa7432d160e267359559995b4cc7132ec24ad3387b143f9530d65dce51e1768f0bb4ca760a23a1fd7a8f6484957a2a42bd16431f11d54c55c22041214ce7e9b8083ac25768f24a1fc5fa5c5f8e13e8a911ebb4ccfe429d7c88b21a175332d0da0e2659d4474df056388713217d17054e93329e8b86b1442505869050fa425523f6384a94a3ab1e2ac906b9294126e4219c8289d43656970e2338612a4d64ac5ec78f832e67118aaf65e93)))
(br 97
(br 149
(k 8 5 13 0x273150c7afa8c4542a68b279494551ebba18afc56732102729d1ea8e6618ea32729d47ca18a9a8aeeb33517a0cea36393186cbc4f4f213251b74a74084c9515eaec40865548790fe815ec566e143150ad28d2f1526f17a195ba878aa249e93b22b2f1125d37a9d8f110a74e850ea69d9086b1d43686d499433aa749ac352a29aa72869d13a17a308bd4ece51ea1a5421b39af850a1b394ea8e664449ba5a484fa5361a4e53aa38a939054c369a21a8f14d4aa93799d94d276bf150a14784e53a8fa49432dca6c3454d2686a3d2abb11e5167258e9a4e45d85dc86caa688f18c819cd4ca6c36be1522ed1f4d11e174de23d77579da9e7af910a9c84ed5c4794d86a141470d4dce52a4bd39272369e58e1394aa9ca19577c8951be729d29b0d5d8c7052a2e62a1a748698e851162568686aee3f05)
(br 157
(br 93
(k 7 5 12 0x4c89c9351be9ea906d28a664209ea8d4dc220c8fd4c9523a04fa1d4e42bd8287b0f605d8097d07432329ccfc3d837a0c87a193c3889b3791d05f43a54f68b7ca744c8a1d4dc250d01829494f53788845a65054a93d27b350f2e110e26f212b4f311036c46a6435e880a8b2110e45a14a19214649a9950e4053d82a7453e7e4852d4e66a957ca3c2a5f29088908996ce60b0d)
(br 84
(k 7 5 11 0xa721c064cf61aa74393c51a5e384f91f30d8a9618fcfc7c895648a3112274754186f4aa4c4a87d51a9e2a3863ec727e51a3e4449513a658a93f1c29d21b159790d086c569af9113119e9012231f11f9f8c73ca9e429b09586897c34205471144a023841bd2a1c2958eadd3a8b)
(k 8 5 11 0x2b2a4cdc97a744494a524c98e9119982262244464bf66aa38fb1c32470cce5f0d18e4da6627b0150e5af910511311638c726d2d7c93d444a4a1b2f998954d4279ec8cc363e850953e61a19d8e28c31ed652a5f1d4e88693588a8c88c863e2f51117a96be4909530de8b4b5f29d80ce4a489314ec95258e12739908a705f4a8c986984a7a5a4fca1a2ca78a74094349b1e424bc1365d63a744bd929586a8dc21065d4dc4d8ad26e6e24c2c9f48911224d427947af4529422048553921033a6d6a8705d56a8d12c7888b5a744788f48490cdd8e93088cde4250d2aa512a6390d2433f31d36a709363824cfa5f52850926c7202a4ce53a1160ca7f4dd35434aa8df315)))
(br 153
(k 8 5 13 0x23c4eddc21d8e8688711f392323f66a2a4fd43b853b2f0fa2947ca858e4be1a28c51a9311448a118ea3146f98093904bb993921b1551cbc38486ce65e2730d51c744544cce546f94edac1e67a202b543835cf440a643ea1d5216b6385aa7f598aa1d7a53414a9d9c90c9c9524aaf45e81849d9cb1c873514e29aafb262a2b33114e4f6636554cfc9c8a9ce67a97c363a29c53cd4a1a542058e31d0d8a846673354ea8c868c7538c70a7439533f4e854a7443a9ef72f70833ddc28d167f08725546a712da98bd47843cf4bd63c04af8a3050a3ea71d9ca75f29b27e276860796e8959aaf40fea643c444e53a2647511153a5a6d0f2bd9e9392842863b354abe51ebb)
(k 8 5 12 0xf918e932227c8a32f451b1d271512d153217ca0a1431d8a8889f2a30c78e8c788a921f42dc6f8ea55f2930a14983aa8df20f94ece60b01b5a2c9e81f67b2d15f9cc85f257c8f8291116b4452f49cfc97c844987fafbe62a09e1bd53538fa6c28437ab49ea0a950406420f31d9e95ea6bd0909e42f6729550be51e4fc8b13ca8898aa67a2f52a2a35390c744486f8f96780880a252a4e48fd1492a7247c6d2724e7270125480a2643535ec1441a2a13753808b3d4437933012789a88322e5b018284189b80c8426a9b969950e174714d44d6021b4759e88f2725fafc84b3936203052be872e8eb2d4abe53abb))))
(br 91
(br 149
(k 7 5 11 0xc674aec8fd042ee869c847e1a9d749a48fcd451a1b2f24229e7a0474593d504d71f4089eaec97c566f1121a12ae94e9254367a5149cc365f052725361a23d454345450b412928690547c265e2743ea828492629432a654d429ac31909214d658e9a81a994112a4ea42a710d222a6d044248535a9ea73d5d8bb57c4793a57c97b850a2bf4940a9e2af9)
(k 8 5 13 0x2f4b511248515a0a048e88faf6822d49cc860a205f29d27e56c937c8f980dac3e53a1471117ee14087ca744ea4c7c9213e53b5b97813b2d7cc144767e24df315b5a2c54e429a89eaa521888951539e955f22d73f1253b93512af9b5a760abb1154989ea3c9ec354e27a8109fa8d1211540b754e0fe1ee02875ead4176875e8a3242485471f10aa740d062250c988a7c85525ce1ae9152908e9153214e921121549de1a4fc7b1d2908f75312a12b2174a7454840ba54f0dbc8459d3211d25fc36831f045a7481222504c737908811267d25e20d4a51d043a4fa1d251a74d2a088122e5ea786c55c229d392f53508f8089d13b459c9415dc8464961748858f895294529bc4a912a75dc360b3b))
(br 151
(br 73
(k 8 5 11 0x4cce463d4463c546292d13d93b160b4110e12c87638832653a54ccb19654c9626d0f0d1369d0fa21d361bc7565b1c7e0c765cf4b3ab6871964ea64d73315a1d5f207d65be5025249388e9f67251222756389514a870a59cc761a3e53511f531f245a947c8c79dc9c434c7359021f43ec26573910e4786d4963aa99e847516c743429516f914d29a8b14eb9ced2b63a1a4b8ab244c8f94cc1e62222ca97cb2e2abd)
(k 8 5 13 0x30d649c8a941a94458a56390a4667225a9b54b8482a5641450be416e0a3ea133904351f797caa447a8254ced922050d15b45a744083ea750d45a1423e7a8693b391164356608f9ebe456cadcf63b0d9c88f11e9e8479ad2b0d54b248e8a54e89d548a0d6c4088145a1496aa61ae199a9c2775520e1a116a70baceccb5b4e8419bc8b26613d067d10243676a7a084aa829d12a8b12a1369d5485054a9d7c94509d51d048c906555414ea961b330955a8a6c354f2b7081076b107414cd3711116106f94da757a1bcb51fa4ae6e2545494af986a9d93152b6455164353921b154167621b399589cd2454a0c6b09d13a7d53a2c41a6e66c50a156d7a31dc227a35a944593150d4a26f5b10256d0f435ab853a7b))
(br 67
(k 8 5 13 0xe91025452b82830c152b21a31c8b3ed6e7224d52c511d465065ce1abb0bb3da861f8c711ea740c549092b6290d8a90d256c528695cf60b4117626d8e0a345a7422cbb275d30d11638b1ee6315551531914627511638aaba61b1540ccc26f414d91e143411363da258e27a8f8089eccd7624c88ccc809761426721a8f22a54c8526557c81068947495aa33da0aee0abd045d252608923e933d88851a0447886a94de31c8145a4df23e498a0a8f8088f4145491e5d53d86c7412a8f8287d40be54ec9)
(k 8 5 13 0x11f5314341102284f3212721131108f274debba088f08f4ea953305152638c75193f43443662434f24c44c91ea551cf4538a7a493d4e61ae98e8854044f58e4f61aa782b2411e799090d5f874c34bda0821aad5fd3c5e92a15ca7639510a75450a20d76e986d063e1495486711dc1b2e1ae92fc2558e4353aa39983d87d25464dc44e903595183ea957e204a7a2cfc9b828cfac722e8253d411bb7153c844c66629c4ea8cd23a430a94a33d8bfa0c362ae114a2b69d748e919670a8c2fe734f3e87925a9d4c8c7146a79f49e97e4653a992a8cb17c638953e93d4ca3c9ea9c1f54e2753f11e15ce23eb1e66a32022669ebfb9862a94528a34ea2c404834ea6436a0212774a967aa7828a713aa308b5494f1514653b2502f9)))))))))
(br 97
(br 135
(br 149
(br 93
(br 106
(k 6 5 8 0x224384da9d0f92951622482a9d7a14a713f52a9706d5d57a2d7094f4358fa414973d8289b47edd54f114ab744a8955288b4442673d88a255279)
(k 8 5 14 0x37a6c2c536bd2a40892b2955bce67b051424f4873c8952644e4b13781bd7aef17aa19ed4c864448b11153af5c20deef0994acb60a534e14f44f6722850a6d0a13793b9eaf4969c24e4498dea199849af44aa665ece67b537ca3c2e9210f66f5e8950debda08952aeb19a89aad63f12a2651649adea62a4b4a9c458bda088732d4c9a93545b75c23bd41107458f66527a1c672a712aa188b5bd4c538a4ce536162999d44cd2acf3888711e6f1073a99e71b7a5c7786f4d96e41cb727820e41e6a33e86714997c67aa67b4a8499d424cda7b51a85f21b4929bce10386b335a9899a28b73760e28a7b2d28b3745b8f9369533da56871f12a83893368a115f50e12512c453be56e117590f61ec6f44d0cac86f84c9423e86b177cf60a9d1f29c8a329c2772d529074b66a9520e47d079ac152f0d))
(br 103
(br 106
(k 7 5 11 0x44888ce52a2554a790a725f3909c98d0f355e861255463e424a28d2b3599ce4a59c516a11f2102f94a89ca5484a6681538a3266a74481ec8e7d12f1e5514cd7aa117a3ec941f2a321b334092f5ea9e3241495294e297)
(br 78
(k 7 5 10 0x1390654557b191175312a2556ae116f96a0e50e42708935ae72112971127f5e84f24a6f1fc505122f672712128fcd45ab8517052ae5388bb588b14f457381c4f743135a4a6c2676b292719ca9d2e5b48289573cd499c649ba6d42f9)
(k 8 5 14 0x14d38404b975376dac9c29504dc4452a2cc24d5511973326b054baf4308978c89b2546f1354a98d4e26caba0a975884c933a69741b52a3ec4546f913ba18a72c49cd0632163199a8a72d44a89da8d6aad7089512a524a0ce4fa9727a26697a6a9ca6ac5f252c14a8b5ece4568f2146ad095b2d6451ced6ae116252c3b5689cab456c64f2f9a988946415a7f51b842555a12739146591154ad24a4d45368c8ad15a45a6c4555b197c88aa8dc2792662955112a51ccd36214999a899af6322653326a215334dcf44e5467d7ca5e6e811364596a1c42052aa30955186758d341bca5af87ca735f9ac152f0d)))
(br 138
(k 8 5 12 0x4f45497b2f18eaf84ad6562254a7286acd7dca20e8103d9741e9d58ec90af9fd2ab5518b10811e4c925a8c7286ea248f24b0724a23c824b519ac27444885226b2c71e8c7436bea797b8450a8a29ca4d0d62728a9197439e94528b4321a4b4a7274cb6b5185ae673726623ebe649372be9503fd7cfa9751c369af91de7c8a524d2a276a50795252a22df34d3e84da954d56933043a256a3bcf3490f277be57a16e43a76a32767f051b252aa71921f27d1ba294a2953f8f91c29553904394e12a69b333286e8dda7a4c5a9523756e1bb6da7cec77dac518a3549c3334083f52ab3136a50dea112a4294aa927610a7edd65ea7152b11552e83f6e8dd439770c907e85b69769a16a7b5e8bd146870d777778a3708bd54a258f11)
(br 143
(br 81
(k 7 5 11 0x871ba7ea64a9112162ad112dd43b1c5b8951526d12a54a247e1f454a9c8943b542a4fe152ad438a7255922941fa545292a978685ba5410ea99f87b2a5424ba9daa4fd3af90c7888c70feb708b4e8876abbe624b49d435f214aef0792949b98943908957c93d1ab4330d7e9626c1ec7fafa552f05)
(k 8 5 14 0x1432429ab84999091ba5aa6533429531107b2385b8a5aba9cda1e54b2e95750d5a133549e69af926a4d5fa2b672126999c5c3450937c89ca55055bc343e6ae50dce52e724145bc9b828ef7cd0c73ce50a4d5529d29614b4e4f6a7126a585397d0b05af888d0c0d69588dad0ec70c956883ab5ba63870c1c4e52ac98686ec1c5ba425d31c2830782c35124e49cadc9cc1c83d4c16f399089cb9e82272e79ab8470a421cf5350be47ca6a374b5708449bc449856e55e97054ea2c9a96383853a6443837dad2b0709eac60f0d0714a94e254a79eb55f231c3e6ae25686612867f05ad2b07868a763a6e0a2676b1422cdba1bd4e44b562297))
(br 153
(k 8 5 11 0x12d274e5232a5a735323217a9d9c82c632bda28cb18e4650221d92a3152a592a2969ca8dba9d1526eac5c3351461469a9534367aa9a686585e9852e951de65cf4409093261a285aa1926d1929b43a8e722a30d10a51d4d43137435524d464a8ca58c93fa1432546a9a9d356220ea90cb3904d5de674394b26a45a1d46a10de1fd7a1fcea26d0e21ca714f5f9aa5d3af90fd32d2a0da30952a34393973854cfe850a331c4baf66b6f17aa6843d34bd408bd63aa56311)
(br 88
(k 8 5 13 0x4c44a902192959b98f1112a2551e63a1b0517a639ce31d0d82a5c4392a5e8a32dc793745ec1d020fe4288525d2a4d57b779b8876391116e2750d4c89d0b74acb6bf3116625c632863bc868f4a9570fe615ec260a164c921a435021f479479fc14ac93fa142875f3f8a4a753655c26d3b5f84a5df36f29a9a8a0957afcc4097afa752a2ae975ec260a4d482d5c86d34aa87f26a6747a87097cd2c9093a26e86d3440c1d090ef4e94d86de44ba9a5454d86905f2292812765eb1e22a9)
(k 8 5 12 0x192b73f6f210efd54cc4868a35bce4a68ef276c9a2b9c514d55352f9884a8f4214c72547a50c9425d3623d6f2f84852e630d31c18e36a547aef16628d2a24e1ab79cc145e9aa54ca52f4204c797a6c536a6ef9c8504ab3518e9b1aafd4b87f3bcd511e6aa250a13542a549c9359ba047e8c93f6ead513f97b1cbb111de3f946213651973b216223550d2de8694da0888dbc4a9f66a7f29a9b4b9533167398ba994dbd9fc7795352536a308f13aa3a9c267225ca14e4d50856a88136a721b69a3d163a6c3552f9)))))))
(br 153
(br 124
(br 93
(k 7 5 11 0x214a711f4b66a951de12ebd1956222ca0cb60e8310651843906e710ea3a19354342f4754a89b43a2c1c53f19e438e28ba0cb60e9d1162a4a0cb67a27602107532a228ca19c6832d4a94ed512d3487f0bd50bbcea2544a90e5392d16562830da4752aa19a8710e2b12861c546a111d9c9e5262f54f4545ec662223abd0f236d4c2f4ad3ca2c2f4f210b1558bbcde8f)
(br 101
(k 7 5 10 0x77d3458c652d15212ea78ea044994a5382ce72a74b4a094d3be7b154a834cfc22e76c951819481338ff3b22b4d09b338fe455de265771335f59a0d630d12a1fd4e1fd15202a5518850ca3fa2b3f10a1f46f8abbd628f)
(br 69
(k 7 5 10 0x203070d5b5832cd433ca94ecb60e0ef8ace51e9506a8d53cdae862f477c54809e51f4b09d2867f286ef5990127283a7477c554a2ef1550c4aa025ec1d533d0a14e8a19ea322b47533c50a763a5d50d20ea1cb486a334b0e74ece68231d390fe464ba9cd4c46696cf10e4e5ce9d32856a048f14d4651e3bd3ae7286c919e27e874ea862aa3)
(br 77
(k 8 5 13 0x27b0d0a542b1c1e50a12e8151b3c4c92d5289e9f552294a93f9374352d0ce4b4ef3e92d86aa410f3f8f92d52a5d621fc8fa5c2552ea3679948e90d58888aa431e3b3925a546724ab2433cfa9751a9c0e319548a9508cf4b88890786aa4975881f50786a5d2abd06f868b14b98e5ac43864cf69b0d09343b1cce31c5899c63d7e860fa9ba044a9930d08740942ef07d53b1d4615a3eac43c934b5cdc1f58f011622c6d6ef47c543396ba18c71532d838cf2035f25b072861be0e9510740a1d2e2f447672c720f3f0fa26ac743a8d429d)
(k 8 5 13 0x3bc54a0c54c1c2cd2d83a54778d53c859aa60f3d12e2a28ac351133ac4708e18a95954a8c548a9838ad4787f2a53a16696c1c7f4a88ea8a4b5115390d20f2d328e11941959277a3ede851193392d83aa488c55622228f25a1de8fb7a1515115a6a221960ea99e89ca7e6518e3544aa05c27914e29465454a4ce51e2a454cfd2ac9519ac13a83115afd0c57d0ea30d5284f217a9d1aa4ed7e86b32d8c713a8e8a0a7459a4e2a672321e58e13a2562ae777a8c8c84ec658e27428e9b1577a3cd74b)))))
(br 136
(br 99
(k 7 5 12 0x4f45665e9cc644a87951b84a89199a9151b6920791fa4c2d69564a1ef6a91124063228dc28b08fbb9015442b87e0fd2b5916af7b588c84ba9e932f0ce19c69448fc6e89e97b8ac1d2a285462a5ee579d88aa8c1128aa163aa91462165ea7708a71062728aa85126716a40bdc41a557a28654a546b27623e95ac9ca2f693150bdb58a18aa4c3c8a19a9520f2196d7515650af70895e9152debdb5c050e9b)
(k 8 5 14 0x1637bb58b110958deeef4d0cf288f72c5521626722ea6bd0b142a2a162bd54b9412f6b5e89e95d521364baf4ba3947292f6b1c24bcb54b952cbb383f6b2b19639fa6b3b07f4b952cb5989da6b0728c4b946cf2b22d69315458a30fa56a1ca8a2a196b1bdddc4393625c67658cb5ae92bd09b42a3210f19564bda0d52e59b86725e850ce9cacc384f21fef6a90a951a2c838a9375469ba9a048a976464b3dae920f221cdabba984bb2c8b0a14dd4c8622d1d21c4da151572a3c4d67627abb053d463b3b0a8cf6762eef735548a927b3511209cd166acf3f54254a2c224a99127954aed7ad5))
(br 142
(br 134
(k 8 5 11 0x14f6b262991662cdaa4d429eaa8597c642651e18d663dc63a3ca9cbd4e4f426cce5dd4c9ea5e8b52ce412b69a5845dae6229cbd0a9a754a2feafa76d6519c85ddac4d996f72c45ecbe32a92822aaa927e0bb45d2ed769708b58a70a740dad46d516653cbe3229cb5a2443abe9d146296bf4f2d7511366594d04a94696bdb5da428cb22ec874e95f095539476b44d06729702f54a9b9c8b11964e8bd58a0425d7a7d19e4e53aaa8faa58cad412f31538b5a9c52e9b41b4821cfaa70cb1f42e8fa9b53cf4568632d4e228c49a6d2a276b30c624d2a9b53a2672c9)
(br 99
(k 7 5 11 0x10223d0e232b125ea726a225922c4f2a3708b49e4c910f190933854f392333554897935a5a731912f5388929e9f9e546e11468c8a39c86f53aa6766b09d8c91913aa370a2c9c8839a8dd498950ce25eb310aa935a4d921063dcc73508736841a1cce935e8285ee2d4d68514e29c64943359c8bd286327d529391067b94f192627293b4312a185156e92ea31ba8f408358fc14a6772bdc33a9cf29b)
(k 8 5 12 0x1423ca2c2c53645aa424d1ebb23219d26e10fe4588f5d9ee12f4ea6ce14a88b09347aecf3391aa23d76ac8874dc49562bb8c91925e9d276d559824b5143c65370f7338879787ba4d42263259ba7438450a1d163844f662835db55533f14e5056622d0626c8b9794617653d2b3947859ea72504ca9d532d2324bd52e114a26632508bb22c47a544a89550d4d7a59ce53a284e10814e946708a59473b147699cdb44bd3a2a73b24b699c96970a9c11699a5a76b313d9d84ea85162247125d767b85089d2cce52abd6acd452e3227e4fd4f19ac819ca33591629d0a4bc41a1d5319a98fd2d4894651ee5)))
(br 112
(br 154
(k 7 5 11 0x438cb4dc6464d4d0d2964a9ba9d18e18f5f928c712a4657a18d8e9b978bd25596a7292a58954284aaf52e232bd4e8a6cbc83ced8eb112d4e88cd2d3910207a8153b1dba2544ab1d922544db1d2ea316b436c231d7d18ec99284bd3b5909d6586aa8ccbac90d97a9c25e65d65626596aa4549195e8b18689d1aaa9152b1a189d2a546bb)
(k 8 5 12 0x4551910258a5a455ca1654ac1c729ab19031d474f54cb4ac8a95654d63c567e0a39cc642a5472da98ef4e692283150be33c6318f4b3394d31cde31d262ed2eb11aa4a98e25592a386cec2a7194e9ca29c1857a45a5e1a14f0d4e4448874bcb58e12d63d24a49161aaa74bc34de3dc5ed247384dd4d7a5d453d261b1921a9cc55022752d075466a6e51ca22ea6bd25a29cb1276323744e94f19408e53791909d2c43f5314ee53283ca8c53a6c28e328b25b1eb21ee12a3953b1c19c8718e6f53c35932f))
(k 8 5 12 0x4346e82ccc74e9bb199aa1a6b0b3112a914f0d21a6b8ccec54896aa64a9c93b2ceb32a42e887a9af632464a31398caf59e13921e32bd29a3f56612a2ea857b3580a2c5ea7228c58b2c5e9df399d81fb159d8b165cfc8c946efa08589392a547199a84e63206743cd51fa59ac2a54614abd67a2ea62c52d272968cb292a58ad048086ece6c24e63232e5b3514b7ea3232d1522b19a094b9ab94458a72c59614f39a9af51e3bc2a632b122a4567223cb18caf41158c919b2ac5524e454c64309193888b2c553595ecbc8c915139a9c657b4125a8c889465399d9192c50e11965ced6612e529199dac48c94e8754858aed391422c44bb2e121fe73252862ed622a65f195ecd53ae7)))))
(br 157
(br 138
(br 124
(k 8 5 13 0x284a1cb450c75491ceb308fa7a86152a18ea928b0cb9e91911ea1a1d148e8a914b2d9e83fc44549624654a819083c848622831066f5288f3255a7f171b591f05d51d367a2a31190a6c4f4621f596a945cdc518852542c59e838f883254ba8afa5592a34b6730d09b4784dcde3e1c27d4983d995210faa35394d2a42689b52a4c4d89b52a9d9227444642a7090a9c20a4ccea906f13a39535c21266754ac50623e835ac0fb1926d06930a354a9d42c7)
(br 134
(k 5 5 7 0xe512aa30a3a6c644092129aa4728cf29d4d8c896ac4b2cc52154a0c41c40ade62c9)
(br 99
(k 8 5 11 0x932944094b390a3988a54f692c91267b8ad64bf4518c928e7210242b269228642a90839c8b5a486e99d261a52f1499cd454e2cc7b9cb7b08fb7aaa526d76d0b5269ba5e859c76f751448ad29421e9ec912a294dd1a663497e8830ca812b2a78ad12652d3cb6850b15e85f6b3314a84990ec9a4ded5311162262f72c42d49398a544a92f07d4e5d30897a9c53d4e5489329e5daca56224654f4b5462734f0a7a9dbb592b244559a783ab74a79f52ea3908b129c0fa654b5137112f29af74492d58a0dcae1)
(k 7 5 10 0xa52a423a8b2cd6e54b9c4e5ce5a94367b843f45ba861368b5e966b58ed2454a223dcaca2222c83a757a5d8fa924bc1431967af4a191967b845a89515a8b3ca825251f1190d1450e3a444950a3549c258c2de9e950f2a988a06421e51911970995ca39428d53211497289b0a367a945b89b2dcfe5da3ca990c451737))))
(br 93
(br 134
(k 7 5 11 0x53be477818d4f2da8ce43d8a53e93914f96be52a29c8f07f52896be66a959f837a244292d9ebe41fd4a4b66a95318e10de9b0fd4a936a545a5c908b6a26722dca8af4a8ac6325d454d44cf485c222c83cb52112d98a42991de4b6a3398289e90729e93a8c74a688ccfd261ec215526f1aaa507f07e7e93a88939cc7c9ecb5f283)
(br 106
(k 8 5 11 0x20231b749927227238d0d4a791391c29709970a0d3a20250d2a7913915c4e59e7fa191d5ba0d4a8b27e908232879fa26222543dabe9707a90a0e6a23c44a42e11c221e32834eaf43f8a531911478296867f0ba714a88fa5450d3d96a94f21c482b844c86370a9c4865a0ba9698e7aa541be453e6a16e954669650c70d4d11908f952d2104ec66b24aa433f8f9694e444c4453c22623078ecd48ec85ee3e49a9f210af79098e7a27a22d131111912b39272a58e91d88cfc8ca7253d3d96be4446ae23a9ea22634ac84f2a9)
(br 71
(k 8 5 11 0x4441bdc2524a1c14a1b86a62241bd5ae188a2c0c28b4e65a4b5c2292a1a251988bbc82a3a286e14649ac76a6484b1079286426d29e8ea324388af42234f16f2c34fb6d0e4244488d0c50ea6938e838d0d452335396be44a89b06f4ebbc26cde5ba2e4220c58af6221199a93654c935ec843894f4acb5f30126a889117c84d533110f28eaf43c936f9a989b0de2656e132b788c840df014dbe5160dd44c447ccb5df3d)
(br 78
(br 124
(k 8 5 12 0x77a2c43cd4116712ea5413da2bbcf6a7083a2d3622c9b03d9c4bb354aa5c8f91f779364e51d4b6d61a433d161752a54ca9c7dde7b9a854e3f3f050d2a5f38a2d26a127a9c89ecd41c3212a31d248779ed625f09e87a193d093809c32d28670c668a0ef9ec14a893db4cd458c6436a7a50d521ed27211432429e94aa927882c1d171db0a0c21d522871d21c9e4e51927b214b49e94e85778a4a6c70a0a830e2569ed166f)
(k 8 5 13 0x2731d0da23ea35bc1438a0a07141c7dc219ee13d89b414254d6e70ba415366f5ba2c41853e4283588831014f50741ac66a2c4b4942f74f4266735327a8b14f9ccfc50ca1a994f50e7b218e88b143279621bc27d0e428370aa44a9c29ea0a9f9011c2fda983dcdc9cd4e3a38470905384a75702a50621d3753278a1414546d2e145d0e421ece1106a19d43da1ca1ac632bd2724d65a8c88b2736126b3d909212435106d90bddc22d2e1083a1c8426a80a7a7b17cb60aef))
(k 5 5 6 0x131acbbcaccb4969535e8549bc37adc1b6d296a65dee1)))))
(br 84
(br 123
(k 7 5 11 0x79135988812d37b90b849f87a31ca1908ef1ded527ea496d1aa1358f3d90e54524f43c9ab21bdc445a5aa528d51aa41ceac71e84914ad51694ab1ca2204408f539272abd3e9628cad3545389351b1cf218e9508763a4c63a9c498992789ea4c4aa9d8f4b0c73ca8d922ab0d1fa2b8612952e50a7e9d107408a53c942c74d89fa74aac3490a1a5567e9713940b25971d)
(k 8 5 13 0x7799640c8463a1a4d90d658abda6431d2c253d4331c799082953b5796be463a5ea28cb90c44355613950d8e8c9063902a32d2c9a689dabc75f21f2275cecb0cb7383e59679408636ad5e4232c28d8e6a8d59088c285469095e22a71465a49fc44b629b514c4a693735662e1a58d529f119e8d59088b08352939484b39a90745a740c99cc369613986d2e9f1d09313f35adc8e91d3a9e69643426ac7b4c7562e1b092112a4367a90d8c31ed74b12620e0e6b0c7498c7195115890d2b33f1aa795aca631cb110e9da183a90e9d21a53c7963cf60e5b03a8a143a7424e1b3d83a2c1cf4d53852b1ce5188a73567224ca54e61aa37cc7c5197a97a7a4b49692d528c5f248490919528b332d633525a10745a4e9e143219cbe53b01))
(br 156
(br 128
(k 7 5 10 0xb76ea2c16f2d82a22ef14396be44665e1cf3590af43bd535e88ca42bd9a8ef027a2d46132a3a2c860a2de24d436d15349d3c5092e10ea19ac7ca1828ce343a8cb5f29d0b76e91f7c84d54e630fe2329aa9cc67b5e87f06d12a3d2d98c3f9e566254992749085f4ea84a69e5de25f1916e4d57a6ec8516d5)
(k 8 5 13 0x3d8a770b1c3f96e29cf629dc2d50a6a04f24e9ceef13a0a7b5cfc9530c34a886a9361aa7f52d44e13080fed6954ebe41fdaa0fee74e825cca10eef50a752a17ae109d70bbe620a74d9debd1c2539ab5106d2049fa548b10dde8988d64528528a59abe6c214a9d3858e136c788c8426aa17c8f96a89d12e5d0a7a8992f9868136a17ca74649f30d4588907f110aea713a439c58ea304bc856a17b19a9870c7c8fa54a191f4be321fd538eaf42854690a5a4d426d428b8fbe53a12a9d25a8fbe41f54e3faf5aa232974843e52f5186b3c2263a6a8a34e8a896164c741614dc76824d451d460a64a561a5248283da9dab3f29ea1d4d7a29c8ea8c710fa0fa794a93a2043e9e546e109e20d421f424ca5b4c74a493cf29b6383d863a247d5384d8f6c756c444ea2218f1156c85def7))
(br 75
(br 134
(k 7 5 11 0x7ca6c7f1124b5f29a831a248eb2496be5367ea9c18ea33945996231d47758c9218284e92a7b20eb170883c1483cf44a94aa323229cb1aa89b9e89551dd5f31f2a24c844a6e424749564bdc9a94a4d4a525af94a870c850247c294a36ad4424d323e52a11951b8451be5023b9f84da9516cf)
(br 99
(k 6 5 8 0x2962244642445fa4bd36a70f623a2c5c27b1f8b1112951367b14a408b1709125faf8589944e9ec44a6c6e8b17c9c44ebf50f1f)
(k 8 5 12 0xacc7c679198fb5429d1e19f378c9512948b13b378ed2438444a6d16031bded2890f7318f77ea663a52ca2ac6333523288858c641328ccd63f1d4153a031a252b356aacc539327b889459c223f110a38fc6433e333740b9452828e22a72929e8e15ebdcc61fc6eb8447cb6c457b41a295f39d111cea707545c051e50c73acc8fa2c4c966102894d89973cf44da7e2d4894a837a6c4ab8516cf4e8630c6b319e59c6433d11538f74a9ec498e167a2dab2113d968cf4589ec843394e45cdd022be5e9fc18cfea71624d64296917014782ce427f29a5e9671f2969aa3e0793fcf6430114e0fa5ec7e7e45b3daa1164dcb422ce22cd074d8b170c7c2054a254f6598b314b1f41d373d12d4d56b2e853c85020bd8cb567e45b3d3af9)))
(br 66
(br 123
(k 7 5 10 0x2929b3944d4ef989351cb317089b1aa4cbbc4cb94779361365694eef29dbe231f2a20b57093624d93516381e58e5047958d25cb1d0e1638d516a811aa2d503794c888a9c4c936b511d409e6921c2b6b1eb231c26c9e778409e6f29916a1e44dad6834914e41477a654a27ac73ccc4638b518d320fa993c8b513279a4a56df21)
(br 143
(k 8 5 12 0x1450e17cb548c8957cc347c91210e955888c9f30d0f94ab554eef07cdbd074e893232a7225aa4644dbe61ab31ca10e5b26d021367b4a8409caa1a6c4a9ec8284da54f73f2789d10e9b111539aa7b0b743778f90c98ea0441a742556e3582dcfd92d5599fc838a529d2621ab14389d1c29341cd614eb114e4ea1a44bbc57caf97d4ee119224df213af97782fa9dc34b3d8a520e9d224a5a9d36c704aab5c24344661a895b8891924351226b054eadede8b)
(k 7 5 14 0x136434204f2f9bd93c32d4a8b0a4a765e3e4d58ed2c64a42394498c9a4acc739925b5b890b9c3252a8125a3dd4c529113950d11f430815b91e434b6192f965dbd2a631024993ab33f94114a3cbe4638479e441a56df117789519672a1a9b6790d39c396d31d1965a6ae1de7f1336173c8448566484792258e55c3ca55df111ce1966a20d66196794d8528f21752b2177be54f3d)))
(br 165
(br 39
(k 8 5 12 0x102f909d2dd320f23f932ef7cd5c779aaa489ab541f29d52d869f0114a38502b084eb2c9b9eb3c20464a3e9a11e3cd35364c5699a89911ec95b8b721a9b1367921a31d0da0b254e0c77ed24991324db8421d8ec97b92f2f4709355ea64f91354cb559f1d0f98e8529ecf914e9b0a74db858e32451be61a1f2a506d4ab24438873d931648324f6877cbbce16a84c9cf310c927f31436d6e17ec7c638a3869c21ec47502a3588a9a75fa18ea310e5188728cb628ca535a75aa2d4f91fa97a8abd0ad7289d15a797ca047c8595067129d7ad5679210bd4194a295322f51e13552974a14ebe60319)
(k 8 5 13 0x13177b1d0d09eb252ad513ae72a63261a35662e10c77093f04aa9c9b03f49c7d8ee13c83861a9acc447c9ed4d8e86d05931d077d3e023542c56e23e3a899e9374065e1df0118e8e852c15de79b0c84a68a5b48a36a8a527426c6b63a8cb29124ea2ea60815aa8cd58688b1176913ad570921809370cebd12f4ea6e10ebd6aa2d9f1902da0eae1e43aa8ce11c251ac4418a32750ed58f89e89ebbeaf210a1a688b5e9354ec660228c518a36acfc4e8f23549d4d5428b67be4638b7779517c8bd4340b6efbacc6d64c4354c798b85fa1eed506aa8533351ee3c84a9e58ee112f7b8a998e97bddc3490b56388f90d6aacc3f4e153b1e82c919e33eaef98e8e512653b1c5187f598a50d6a3639c21070d10e9d7cb542b502284b17cb3c1469d7cc063261))
(k 7 5 12 0x524a4b1c98a92e518e31d362b51626c5689326d665b03cbe53615a5b50dde599fca609d325de5b20a88a2d6e1fb1108988cd50d27a4f473cd6ca86be5471f1464463e5ac44542999a95114f4109ed46d259cd50d64888cf424c3ca6c3ca8d8e4bc63a8ea2f7a493d20a9eda431cf223ca56488f13a47a560b517cc749ba5e21a73cc43794358be67a4d46492a3266b052ae1968f2745a4df4382be6032d))))))))
(k 8 5 12 0x29af94bc379464ba5e2f60af711551844a5d195e896a8df2cf25e273194bc4bd15ee17b2126258c442f4ad8ccd49092158be415d46243390de97888ad485f33767a047c8ef23af9b08ef1df05162f926a7781fe5aef8283ec85f3618091d0a34b562f924d2f8aa3c0951c49ecf908a317acf3865e5652d0fe4b84999c97afa5e214974bdee39c4e49ebd14a8b67c860a22a14a8b67c845288b14abd126a98acde3a48473dbc779662cd2ef70a2cc60b0114a4b88b1454193d39136975eb3e6a9d))))
(br 123
(br 153
(k 8 5 12 0x13e90a6c5e8ce27d5251e43112421fb5311f4d87d12e997ec340ba834db1c8687f6589923e5ad3e9b42cde2232cc713337242088af6ba9b63c04444ce19d330d8ead49d93927355504e1152356a31121286d2c80941868c770a221ded51de88c34b73b8f8c7197372b619c56ebf352be3187d43aa58f01222266ce224a5cee7232c0a39d9c452e766d53cc49ece5530d8eb244bd0617b0d5989793b5317a294bd63c04296be1931fb58b3166265079397c34d67080cea14d6020df5f16aa31060bd44d54932f86c745897a51825e7ebd146819b9370855aa0d8e214970b19265e8386c453616a7f1bc20ea69d0b5a9c04103515e8b50b34e885528776793924d32831c95117a204853b88559d544eaa210ab1276bb3f43c344b8735693716b0d4c8834e5370973b8974fd030d678975ec459719)
(br 157
(br 130
(k 8 5 12 0x10d1bc42841b1e729f095215929cb844e66a6a84ece58f250429514a80de9553b8672c78e84184bce57ad52ba21495708ef9cb1e224e511145ae8899cbbe1b2f0a5518a35153a4d412e7f6ac457a1934514e29e8ad526a516025a6629d7783268a2d41dd2ea3a8c461a1fd350a120ebb110da5e8bda297320eba1df5d0e13dd2ed2791062850e3f87b26a855a6624fca6a9dc2c963c7c1aabb3b899354c78881fd2e5daf42eea69da184ca5d462744b9aa3853a9909d529de70ce65f21)
(br 100
(k 8 5 14 0x106ef0877794954c34c18869c8a735b1c63843b5431cb7734e5df410a915ac7a8cdc8684dd52c714d10a5352b5d63b865f151de15339868a90daa2bbc9b9375489b9b41b68a7ea0dded512e504254fab7d1539779fa4e53754c343bcdaa08a12145aa1c5bddf4141854cbca322a7b9bb1e225151522a81115a6883a4d524454ec770c7c20d15548b6a8c25ebf0726e20e0ea96a8a3262a5a72a98688310e4194e1f4a549bf42554e51b847f1264d5c22734b548812a54628ca8a92fd09e37aa4519fa4dd4b548c65e1528122470a8c3e8549bd2a9309f54a0e0e6b26a222957089320dfa4444a946e1979ed8f1d)
(k 7 5 12 0x90c751518e77921549454844fb1c42976ef24a5daa63f110ef8f8efa283f4fb2f1fa9909b8f92f77a261a2933d2c44a8fd418bd8f98477a1477942691422f536896383289f63a6c6389096c2db1cfe0f29f0f24558e7fa8945215df1f9b81f5621bd124845299d321bcbd2253a41c88d258e9b29641cc24be9227532fd8e890a5ca4d4454437d758f0709e93ec774c55c2b5)))
(k 5 5 8 0x514325de54cde4bcdc5197a146ef07190d14e63bc5ec641de43d7506254b34bc853b05)))
(br 131
(br 153
(k 8 5 11 0x50c4352eb12428ab842cc9984942132679474bc25f32d088cad524da0209586a1d62354a3405fa28228e1ae18ab2426d2e2122262a426d29b888972d451a744853afd2564ad3a12e892d426d2ea363c55c2dd1f20a367a2cbb058a745dc859e719a8256a697a7497c445dc7d522f452850cbd7a9d0a949a5609567a2c44832d65533f4ad3ae18a859952e126a2a4be0a55ea2d9e8108aaf49a97acf45a568f2761c2a99a85ecd49ac064a11f54a56e18a9351c225d7a5491567b2d2b067af66abb90a75fae7)
(k 8 5 14 0xdd1c29d9f8e93758e47c4b60274c75760dd70822d3ae173cfca0c34648a512a49b2425592e94d93912a9cb2552146a0b244aba6ba16249b269225c93126a988851926c909f358b54a85b1269751925aeb75c2c78acec64a225162a032a74bd8ab9c8885489d4ddb5118f874c75fa1fabd475118aa5e7e514cf414829ba13add6ad7c26e4251a224462a3a5fa9722ae75d8b542444946498e14151628458ad427d26dd20a414e62f824dfb814f91ebe20a2a44fb7cbc88c24648e98ebf52f1f2be1bdba2549c8a344b765e1bc42b84215c2588850de9549d7c1add2254e928d532d1c2dd8e8b152428c51a25c2dd88c558f2b))
(br 119
(br 149
(k 8 5 12 0x25ea5037b754e2d56311051b3c549ba47aee6e4dd1f63b944394b5192f7384ecdec72ee22fd18e0c958b1cde324518a350b3c1468950aee6e28a485255d9d44cd2a51837a2d9e9d24a0c2a367cdca1916c97c84eb3c2425d4e84ece56a4944492ab59e94b1552de97458fa8ca0abe0de4aa9cb19eb1c57ce6254754e85d4444e89d5ba231f508a2a849ea3c9d13720d2cdebb82c24708459bc5d8a32f5ba2f4cf2ed4213e38546dd11648546b514d5d99ea112a4e5125556a50c248214a792ec6393e0f28751b749e94d21c3e91ecf518a5484b163ad693378894d15a2a69a1534d99a2c53667450cf4e94b5d94529b3751a85f315)
(k 7 5 10 0xb525f0527e1e60a1eca76e93f41453b75062c4a99bc444357609ba256a112a76ec458ee5222464464a141c458e4d51944576fd21a7e863cbcc97086b26a831415dd0ca2cbc45858d648a91681a08a6c066aa37382a6a313b37ac8bb15a4ea8c459476b738214feb164c249b8a373863a841fd46e7a0c55f333))
(k 7 5 11 0x4e81acff377cc543a4a7a3b199f854c8416aa517a4cd66422a66b010a92f51d9fc653afd1194168b2b0fda99094d47ecfd2e2430911184aed2ba193516f19f454088cc2433e2a2a54b2117b354ea2e5e5bc25c3ea1d7628b159dcfc4ec80cd42ee22e5a29dc728957c8751ca7cc544ca25021f3154e85767a2d4733)))))
(br 101
(br 115
(br 135
(br 78
(k 8 5 13 0x2ccd6b123224a614186999af45052fa49057794614646566b11464cd66242832430577a643b8f64252f418bb52c20cee5999841c843f9df33b7af6b25d0991214f5322334999cedde53c4cd0c74ccd5222c2665e830a9979053b89928251a2e772112d464233499989990cae839dbbedea51de11721678a9212504fab15990941490cec13d5aa2e76cf518588528a9a7d667e77c6449453c657a9fcbc52632163194fd7a2ce57414766681146598b33e87eacd4e958b31762c3699e93f3bca35299e7da183854654a941a467c2459a56a93eac42cd620ef1987f49c97094a84aa2c97a9e8abd99cd43e87d23a754144ba3299599352655225f19283494d49fa3a3866aa99993541454a5e5693)
(k 8 5 12 0xa320a9320a48676a727a5687e87d45a8e7624c23311928e55aa8e86cf2861f4282a73ccad26c512a3e5462d58a244a35883a49da6a555982a67a7927abd2fa5c1469dcfd2b259fc3a467a8ed63a6768b5392512a2b4b18cc445692b7ed0464a32256a77089512ea367cd5273313d45a0231552204993bd624d45a882a95170151890ad44b4b12d67ac50b558932264f91927f4ba0a14afd77c06860fa53a8c3bac44093d528c51267f4cb946285494b150ea4c8a545a9e3af9276648a331452b25faef998b1102a325a908a3132e51924caa602264204fab12d58a314b787ccf4fa4957ab177d0c495622c44f5626749cac4ad6229c810fab19d8c9126a71463bc3fa0cfab13a854a2c2a65a45be4a0cad32276205d2a70f91bd06b15ecce8a8f))
(k 8 5 12 0x82963112c280c243f6333b1217e847a952f8a8589468f07d5188f205635313a19ec914d58a8ea72f17a2749528c33d472fa9cd613330bba9890977117e829b59a3847a7b4d9bcce2b2b1f2395c22a42a4fae5888a98a89096341162264b149cbe561faa307fbe8734a85ab94fd519624bd098882a53ec509ab84fd67a8c2d5462c50a2c41e52651cfd527f90ccc7e8fd4865628cb52c454931315cb1199d15022f4599531d0a9a9844952e13e8e12f4cf0b370d4e8295c845e98a22ccf1133f70959484c50a570aa65e2b3499d859af4126a945b86571517aa082c59e2a57b530ca194ff259ac253b07))
(br 135
(br 103
(br 78
(k 7 5 11 0x1d297ccc49c844592f2c422d4b411622c5324d5410974554b2f45cce1a8307749a869284c8bb4bd4a1dd270d9984557b43494498a50bd7b897d54b4d05d29386ccd2e08b51c845e916a55ac744094a24a30d7cc5498628e2485068b14a2944b95ad68705)
(br 134
(br 153
(k 8 5 12 0x1e48a9f53620d2ab118a25e978c8bb146979aa64649d21069958845a0d2a6f07d5192a28c3ea5d5a0faa32544bab492930953a50a2a262ce69a25e6a25e32811279a8204797c88145cec5acc99ad9d462829310210a81539155054b3b7484ca0c95588578a54b9dc5392d52a2c4b8810aec945a8c4c8811152ba95168397b843788b5290a2548510a9f8459254b3b338bb1dc4ca733512a2829b74a9422e9a27b4d29b24fa0f93a67aa0d6d51127a685e9767d146994b8ed271d)
(k 8 5 11 0x4a825e5e791029553be44a94a314c953c145287f12a8b648a719c7f14152a2e0a1f464a54b105fb592e997c9392d49ad0497b84a8a822d6569e6722652ef940a8c5884ba96825a87092156d042052e2724e5938345a9d262544ba4c498b13ea9c52ad44b8973e90612a64d04fe9925e7ca728112a29d021fd920973e9021f6f2a713251503417ccac6484a9e48ec9d394c88ad045ac754a29452c9cf940a2d473b))
(k 8 5 14 0x13b41449e829992d90a5412eb5a189729c4ba8cea0db4d4c88329dc2e51212c64e0f6834b89ad0e0abd2129988b25d4e18c4d65a952c44b8972ea6546f916208b3ca9d262428b518a30a3588bdb5ad44da3325a1825d372f24eb116793b96660f3331ca3f54e569ec9295b2f708519e458883a55461b5272b8292b46453905429b4416568492b99cf44f41c5464f67297959f5f20f253b94519332f4f32b162518bad4677270a0af68606931a8cb585ea9d261a6667995ce44247928d261472b137211463f94c26e5e29dae7617b2f496862f666970f6908791067b465cae10ad4e64212a630f262a4e57050a08ad64ce4c60c242a9c3f8a736b241c4c553a5d2628c4ae9b4512e5689751d06764641bd5b41a1862c451999be66e81)))
(br 151
(k 8 5 12 0x4042d54b150e163d6c82bdc22a80af56a1ee7d0f763ac47ba64ad880c860ab5b193714170b1c4e936573de868321249e0a16cf72329ac357a2330d64acc4b8b12a4f22a48b9b8a945454cec3c879588a5425534306f538834d8b11e553336384366a8528c84b1c9389b24f3b538c721231e72dd1e4977ba02bd828c70852f50958a0c80a564c90d18a8acf68217b0d10d26562a30629acea4b53d535624e57ac7999e42a67a18b412ea1d5533d6381e58ea95ea5df20daf9092aa67b3717a0daf9052cfca79daa5468f22a26e0a456d64568210954cf44dc16561dd4d232bd23256c4dcf6731d99c359293)
(br 124
(k 8 5 13 0x2574d19299cf45889e9e49762cdc4c87fb09619f87d0a23eddd9227a9b8da990b1519f44c8fab095cf2256bb37a3c379050f2a34542a437c559241462cf52f795389e93d62cac8aa7b2da080f27f6492e3248a9a48324874c65022ec7747ddc384d24195c3144a9153b9d21a67aa92b5162b44a8c2a915a3e925666f99c3423aa562874aa442885244de0c6853eac5060a95eccc214a99ec849e8a958cb4f20fb2107d51c545e87762cf52ec7)
(k 8 5 12 0x13503bbdd3db0a3c4645e92f3199a730d0f74b8f714eb13c854ac4f79b8f71063c9f44853f3cd151e1e4a912a4b9413ca9c548a9308833cac58e133351532b2929fd1593112421123ca9c808fe4da643a53995a43653d8a8c363a2248ec353d25650c972ee42f7a08f74d4989ef0d648bd31c2ed7a63c84a8c34908a314a5e9e64e3a52b308809e50aa7242176bd958834e8c518b2d4861a9958c1422d3a15abd43682224a08a363c7458a0c2260a31d626f14190a1a7910d3c837a4ec75886f2830d828b12734f18e23ac79cd06435b628a512e9d0831bb71639214e9f41be4208b4bc853a14697638c986d04638ae4ac5192ec7a7a9e2a1622c67e25d7a9d0bd588092bb3cac4e93b812b15648570fa539a4f34b2823491564ba5170d0a76e88cd2c54cfca59d30d3c87929c3baa458cd4de1a51d36b1e66e1))))
(br 123
(br 103
(k 8 5 12 0x77ac42d5df2f27e4fdca3bc77d05922c457947275acdc09762cbe1a12725dde8328e6e04aac4b51629bcbdde8f14a2d52e4bcb193c35933b1418c856b2458c657a0d29724ec92ba5455da09622ca994d447ac441e2cef19868c9192243414bcfe6f33132c58990ee4ca95ca504528934c8755eccd2e2220ce931fb3347af49592ba093909356c6456af49c8b12729993a56670d6484ac348f1caa309551cac2757a8889392ea50bd93b247d86ccd6b1d145574bd09d418694ba33215a8449417797ab59388f0af5aa5437d0c8c8a5242c51190d3375a9b5de20eb54aa8c2046f9289d84a4e5705)
(br 130
(k 8 5 11 0x29c215114c8ef64a0c5885e9cea62c427490a64e7532a6b328cac39909479de1cd6609788bbc1cd32b36486f0e68f0734c9194eacc975ed0c0eaa739862a336f232c95185192ea58b128c65661bc90b7428dde9d145aea32c91361e562309660df2139af686475215ecbb09c976bd90d0c4356a2969b31c5dc1d628319263a8e768704baf64220c6f12eb32f65e06f90c9490892af52e2872137d3c4966a13d5e9bd3609d4c97b210774ca8c6e8b137b1e332f9584cc842152b0d31c29412ea34464ea786b244b8bb0c7a5a9d1e4bc1e6423d2ec4ca430d31cde0f34112e3cc945692f4f3faf67693)
(k 8 5 12 0x465410a97ed3c2f5520da990debd808b1162491526f07d58a7e8f86ccc2655205aa1d635d8caa254c54e96a908756c36672f06f4bea64cc4bcd7535e8bd8a83fa4d0214ab12c3270b14ce63754e61b3b25e1fc86c752f9984bccc4653726e1849b93cb69ba18974256626e59d0cf72f5a854817ab32c4927f868b112a5eaa51f330aaacdde16b5517aa9478548489cd2eef9b88f27aaec342f61a8799cbc3be5e0fd99946870775483ea5cbe4bcde0f3330fb3f3f83baa45487d4197c52a5e6f0b1938b125e7e7f24a4e1a1df2f06f5e8164fb2f77d043be5f3747ced9311)))
(k 8 5 12 0x15b1923252e4168f431016488cc55c24be0a9f1195292f326662c42d4fd41cee2282b3c096a326608f58ccd9ec911e97c55f233c588589f45061211f1558a4e6367ad42bd62c9888a32c4628c5978bb15a23c36a056aa367c260b2b1ba598518be962d458a2ac9998bd193153f67631c638fd0c79dc55c2dd11586b2505498dd1c2fd028c6f70b1dba64c5454e124158a051b858edd3262b2b07f26c7e8518de97b1e2ae16e8a088758c3593334f93309962c34435471d026a6d5f848a345422a8393cec7e83bd04958acce1ac94159f07))))
(br 93
(br 153
(br 115
(br 106
(k 8 5 11 0x222a92f48ccac449ba4ee3246622b31665e8dd88c249a8a919e29445b3d33419082f49633dfb21153111014957b3584c1c8f8a198e2228c445466d2da4e8fd4a8b11fa8757e232b04498c5f1bd624ad4141c44a8d0f355983865b590a7519c228d4398c7453c449ecac5284ee32dd5884587122e576d29d0e5b4a751cd552474b5c653154ca99534ac41dae825d2d6a99bc274a9a189d2a60e2244eacc1852e9ea0d6224f094acd57b0f)
(k 8 5 12 0x286bd1de5e8fd9a88acfc255623f6a6b328224d461f44c8baa3bab96231f2222c488a6492be59f070a38c85897b6b8493f12a7797b4122a22c4a9ae421c36b2d68b242375623f4a343d4dcb112425e9963f371570b2d0e8f097c8b127abd9a915958bd4742a54a087aad657b3517a8ec64a0a6e504a0cded624ca529d47150b1779191437c97b6ba0c263e2a45e8cf7ecec62867c85fb411215491f4857a33c22cbd67c9613358387c97a779bc58a64258f941d0c4b5522a56625af92f45ea56fd316822f4679455e92d9da0c54845a559e939ac1c4c8a5778529267721c2950699132a77ca8e1e9d))
(br 103
(k 7 5 13 0x7903f4a89506a891122253d9aa0d62112d52726acd63abd1d21d2533b84ca3216283526d6bf28e6a2663b0d09512e1bd06b1b584d532955189128c0ff2d26546956a85e94c232a98a671499460ee45a4d2aa1055215d24c8a60ba551ab3f519831464b66b6ba1a0d3af91358789d2826a87524e116959aa4d4235452e6a771d28b41c3df3071624b89d4553b09d51a2aa121a284b1a3c65f2ef)
(k 8 5 12 0x54c0ee61528774e85ea0d1ef906b27f114789fa0c20d599f8c6f90a73e6220ca979aacd46d50d58780f2a5868a8acdaa14b0d2b2d596c3df30712a2c4acab6a63a4bd0ee22c3b8aebf3a4a617e5751c35c212a255636b28c2ccde25506e90529d2534195c4a94614ca174a743b83c9b414ea66f2b57a8f7c8479e40b18ca3d7a5ac994646ed65533f095b6851db5ba59858a3d7b35232466ea224add067222cb12fca370c345992a4fd1e23c5992d9ea650620c459c52ef96a90d14f9ab5420d2710e9d0a145841b54545070d9695c9fa3e1ef909b6e8977cd1e0e93)))
(br 115
(k 7 5 11 0x152415424157a13d88bf53245505162828fd4cc1e8a7320e26aa9c7cef7e9411535920a58cd4a1d4c20ab720eb3a09419aaa69387a7454a32283212431f83854844cf54e2252ab713254897264a90fa4ca54c74302664a264f7413781ed12a71fa952a6222a751089a88a798cf66ab31ba1622c66add132add049a8b1a8c9566265521333116f054aa4e1ed5)
(br 103
(k 7 5 11 0x28df29d41428c9d7c84253af95084ea8e0aef11d8c82be72a1af4ef0779a672126bd8c8950f64aa8e6e2729b255ab2514628423c93b54466727b9b848b564a935ec260af715712b2d829461e42b4957c86f54d0782a4c2652aa3868a492641c83c2542f920e2bf398483daf4a32ca26c4da86a69392c153a24ca316e88af425e227d24a518a51f4713ca55ab0f)
(k 8 5 14 0x147051f228e0a355bb070b312a9914150cca59af60a15728d4b0d275f20f27b0e24a9bb430a77c8dd54a8c9a89529ca988acdab0f20a25e1a6a86ab744941bd37215e8994ac15ee504a09c49525c74b8441e83050b1378a17c87098a9b92b4182a74588384e2414a48e2509e57a6fa087ca0abd1c2f74ca3c374710dd3ea0a770954ca3cf2116dd1c40fa99a097c3d87d5ecdd2ed58788a9aae117a2f6327087090d8c94c7b1428f9f86ed0c4d91f252cc484f29557c144b8fd6a888b55ba4d60b07a3a4c82884a4af9a289d09b12149a5612d56e84a82f9d49910962d4d473712a4e8a38abe41ee22dd147a0a8a50d1e24aa3162a2d0d3b057792518c2652a2f4b5a6e7b8284552a9314649a75f2a120a16251d3c2c6a33524a57e1258c153a4953d0a945884a54c7430b188889828952da4c424359f52aa36ab761eb7))))
(br 115
(k 8 5 14 0x2333349a2c4a8b75895e2c43f52a932bc961bab707d5496ea745c3c838b12d4408813aa4c16e9926899499ac49dfa265521ac83c7d6e8b87a749aa0a153075891929c2c60f1526a16e9982a2a24c5b9ac9724a50e665b5888b4d42a4b745d4c9d9f298cf54f0f4088fc1c2f454b860f151622664abe4548a94bac4ea09accd2e811359994e5b0e97e96e8b11553a3e7b5e892d0499c64fd2dc5063e8b23e7b4c91f23eb782c3d3b4509d2224be32243191924c8acd6232892324494e4b39a5e3e25c2da4d5b24f252823256e22e724852d54a9c1bd6e1ba9d2543da6497a784ea655b29c4a849a9c952dade831f0b1a8aa622d0eaf89d56c7ea54a7a084bac49d505079acce1ed5)
(br 123
(k 7 5 9 0x544fd1fb4b0b5538b11622c6635d29b412fc349792fa6b1c3245ac568e2d54528a872a6454f74b97b8450c3848ca756a50e125b13a12e40abd3227cc792a4e8e3744b90f9caf48693a4e67a21a9958a6c5e8c713a996e95d31e4a16b4b162a353c645387343887a5b865f05)
(br 135
(k 8 5 12 0x53c1429e0b0d0f98a8f920b0d53b246394f7c89929e0ab10995889c88b54a8d4ed51393c89b2c58e13b4125c4c94eb1222c922212b2d2f6833d8284ba650714e4f50764a049e92e9d7c88295453aa45495f3f6833d6aa4c0f2f95490d5e85bef2fd192435f292aa49aa7254916876a8a3434d510d4ba6c3564a326123e464c246ac9526a95891111153b25258acbc4ca1222d0a14e7d08b27a7d14e45994d6950fa1f5094a8a31f54e81285f221a2b6855553a6f25e093afd349ccbd41868426732f4ea9ca1941a28892834d86c7e0a1f43ea5493a7f250bd10b419794b1ac3e83ea31922147d5096ebe4844150af9262889f23e5937520a9c504a750905425ba2235f12a6f424556bf412d8dd505092821b50ea751c7daab7)
(k 6 5 9 0x3544ead48ab248f89f13aa17c84eb856a434c710e1fc9731ac44258f1564a0a95064b862a2750525a8ab256325))))))))))))))


end OMA.CellWave8181c9f8

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9_H1_R9.H2 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=true→c 133=false→c 141=false→c 127=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 xlit11 noRed noBlue
    have hn : ¬ OMA.CellWave8181c9f8.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWave8181c9f8.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWave8181c9f8.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave8181c9f8.AtBit] using hbx) with hq0 | hq1 | hq2
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit7
      · dsimp only at hq2
        subst hq2
        exact xlit8
    · intro x hx hbx
      rcases OMA.CellWave8181c9f8.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave8181c9f8.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8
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
        exact xlit9
      · dsimp only at hq7
        subst hq7
        exact xlit10
      · dsimp only at hq8
        subst hq8
        exact xlit11
  exact comp0

import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H1_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWave07981a23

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



def rootR0 : Nat := 0x10000001800002000000000000000000000
def rootB0 : Nat := 0x43128140000000000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 108 ∨ x.val = 85 ∨ x.val = 136 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 120 ∨ x.val = 121 ∨ x.val = 126 ∨ x.val = 116 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 86
(br 123
(br 146
(br 145
(br 174
(k 7 5 12 0xbf10acf0a30d28512624d0b8367bbc2d52a2b2b1428e15fb94f913b07b9dbbc9ebe4c8a66be91da2cbc7091d8c97e5463e1f24765e7175cfcaa8c229c3994c75a546125a7d0a0de751b454477ac23932a32852e41bc530a6397787b2b26f699e44d86989fcbddeb105377a7ca29370b1c91d4b5c2614baf44f8bd4d89f39885a7ef903d98536bd0de538c2a54289b2945150a59c2d2a13e7313f38be532c7)
(k 8 5 13 0x1510a364ebe4dec627a51d46ceef3e4638e14a8d313e58ccca6aa2b3c744fbad7a1d663a549b91d2792f475d6bd77817a6f9bd441ecbd29aa216253a6cfdca4ec06553bbeab3f27ec77c89b927512662ab37a8b94216bd31666f9109a691db28aa8bda6c766e1f257058af4ce4bb085f8b1678c2e53e4d33fc9a14474465625ad378e99cb0cb51f5e8cf25a952a28593f0f29fcde3a4f889a3f4525b3b25b3f3d8b089a474f258d5f2cd144987929d453f97af5de10a1cd22b12a22772d26f514fcdabd132c572896bbd0b315f297))
(br 133
(br 89
(k 7 5 10 0xc7136b51de8b10e4594526a8723226d19a2b952210f99b1c77a2eba7312d48869ad53e19d7f271370aa9b6b62c2914cdd72f5e83be5af965a5c5e937678cf899195285fa334717f2713ea28ef33c39a7eaf378e9374642c8bf38a2cb528e9b91da29844dd9e27d6a69af89f0e66797f3716aa68aeaf69f0f4666685)
(k 8 5 14 0x32c67d5d2a6f07965a5c969f24b4e53e5225ea3cc709735a6a9f1f243d2d478974c5f68b11617e9127e4e13ecf19e53df33719f0f4650a21ebd0d2770b947a2c9f4b94c1d6972459e33cbd4b51e21aafa5c72abf4509996c9c2f51e5fd1cee0b73b778f96389885996cec758bd52d74314bf9d8a6851de51d1e9745c4c5c97e3adde2fc38996ef488ef25af92e43ae5ebd4b8b92fd169312e4784b9da8f11e775e8910b90de84cbd2f2112f47c35165749aa9a52a158e2b696c844649758cd53ed313387828a159e25f6344dde25e99cc49bbe58e4cc6290d5c9bcef458fb3e52d23269a6675cd53e73))
(br 137
(k 8 5 12 0x9723b4517a19697699dc2f63a7ca2c9a93570afc9aa8a3e45e9ecee5fc9c56e8a25cef05e9c63a8b0b5338cb4bacda71f08762859d757f3f2aa4d67e555c22f43bcbd38b4e3a2f44aa146d0d35ea5d627ccec5e93f7782c57a792d5f61d6bd26b652c4778eb0f64f9f9c417a4f9f921ac93f75b4c4d4699f91d75927122e159afeaa3b414d7a2cecf1d166698cd1c2544a9dcb3429274fd222c49f93f3d93b0733d9633538a544fd62ef7d824566e13be5a13f4b922b139426a7348ace32cf)
(k 8 5 14 0x1274b41372f9697eb309f1160f3214b93f8ecbd7ad323e33c2cd3625da6bd97d8c3bc9f9b897077af65eeb4989527c9a9732f51bec458184ea21cda97658fb7592718acb09527dc2fb518971553db1c9787b1213dcd53ee106f0489bd36ef3d91d4789b23d3e8f92d1214bbac4bcfcaea7e9b15d9089f10a8b9fd6e5ebd69cec4864e2fd0a12e57da70d8e8215a68cacd622cc4ba33474f8a54bc5c8b94ba7c5c88b4f966d370870cec42a949d93e2f73f18b5b97a5c8f95f4bc25a7c8b24566079aea2c9b9841e6ba9f92dadcbd4a47c6f15f868939fc742985320a7c1667986a7e2bb692772dadcbd2ed325e9682167e4fcbc25e5f2d4d89f27f2f12f4bcb5a6eb5e896a6c3ece221536214732c6429507765b9448acc8c85aa14737da7d9e1ccc54b5f333))))
(br 69
(br 137
(br 124
(k 6 5 8 0x235390c54d6be7321205b19cda9726a47438cd66685afb248487113b43b1c398ff27afd1a4ce16164b584f4b9c48f08f42a8c5f899d7d0b339cd8b37)
(br 159
(k 7 5 10 0xfb57c768bd70836c258b5326aafa3e2f4ff8c852d74ff2de574b33b968ed57cff60eca13cbd0ed09e715ec645f8aecd45766b2d5eb8455c9e54555112bd84b16a67b23e778c5708a992e530918c95d389ed7a26452ccdfe8d2323aebe2cc5993f262be7f99c7fa3d2e2771f1195fa15da2f48cae45555f699c2b30754286d4650d5c95f5f91f0bf29a14ab8f64f10b195e9c6bb1d)
(br 154
(k 7 5 11 0xe2bf0a9a3b5542c8d5fbac8f88d3957e29c8d4763634d0b2451f5b28e47c576bebfa989694747862cb5135b4c42fe665aace3ae116b7785f9cc8ce24f64cc5f9663a10ea714f1d9d9514ec5fccc39d6e164a47597b6f1f6bf2a31fa98fb2665723e47caf5312e4cce63bd4f1dafb244b95d988890895ab4eb6ff)
(k 8 5 12 0x3bc77d7c1d73daf8c517a5fca68e18afb47c18b2d72da6761a6628e59c90d98d1eca7b18aad8e5146ef5291f23ebd758eb28eef0c772842a5e1affb2a341bc979d9de26721768ed1d7337287fccc9989babf4598a14989fe51cf63fd1e972b699ce61a11e7f9475fccc2f4bf968c798ceebb0b10a085afcf66634dda3149c9663b6ab0b23e25dfed31378f8b30de7fb4c628eb46afd0a11f699bc46a3eff1925a9ed2f5f8691f1da9cd1c27385649db3b778bf3fca2d7c4ccff69c7c8c9199cd1c638b92f4bfad8c798ceebb1d072cc6ae1925ec2c7297ae110d4ded62f612c5478973149ea12c98f8c710b8698afb2169088d399314dd1942bb42f51a26239858e52628570d757f53))))
(br 105
(k 8 5 12 0x1530cf1f05d9e89f9271d3888ecd57b2f0978e92f0da9ac76f2474576b72f9e8b5768c79893926ab5036a9c3ace25caf63b5d146ed8f84de622d455adb245a8a3768b514ec9aec7c2357225e46a156aff86cec4faba4de6a23aaeb1d358c86f3fcb915baecbc23ddb3786c2cab8b34e45994a36d758e25c2d5db2113b4fcfc31e622be7176d741b54f358f89c8b3296bac70e231496aa7459faf44fcd632314c711e25cf2850a2bfd2e498a4979fe2344bcbc9e12e531121d4a2a265e4f4f8979e4de7116a4b8f225cdaa71391bc9791e855eae61b33)
(br 133
(k 7 5 12 0x75c649b89564972629bc758314e27b98a369ba7c86896be45765a7ccc51e17a37a3c648c92e4df317d8674c4e64347689f86cc4f93ac8c8ed98db45144bd961a17a8925e9a7ccdc908971fe8586ae4a73325a2143794a75d5c86cbd7215597be48ebbd925fa4c8c9474dc8c95ca392ec9779292550d2528699c86a457eb3)
(k 8 5 13 0x16755193314348f90d5c88ec7d335fa3413b9ec7592ef0b99989f3bd931923e47c6f448b913ec9989354b42f69e76c648e4bc8790f9c87fa244739d6c47ea6314326330d0c59cb9662193197594e6632490b142958e1c592294c962ce4649359b8c92fc62d34eb8ca15462f438c648cb8429e8764bbd671b0a2a9e32236b926ec77688d14d8c92f70d543ae5f450514484aa35d607175cbeba3852f355e8a712e4d628672347797b2f49863919648892958a61236112c597a154627ebd2529f01c66abd978eb0eb7697a714fc6417f3d9085ccfc528a556c2149727cfe6b2f10a9f5eb84214c77688527b3523284a6a975ea34448890a6979f86f52b1666fb))))
(br 90
(br 89
(k 7 5 11 0x3b88e9b50ec92326988765ccc98931ad9314a9df230f61a67b4cc4c1c5361ed120bb3143d2a6123e8689b3a87744896d448925a7b4ac9c26e754f9920f69f67a144bdde8c95347626226879c70621b353b43aa5b1911d8fc4c32c2d9697)
(br 79
(k 7 5 10 0x9fa144dd0acf1fe9705c9d5d64b88dcdd194290c628cf07b67a144ac9e361dc7b75a8c3688521851bee4233dcb2308fced2d9a90d4c41d51eeb096a469bad9ec14e6d479311c4f64fae8eb27e4d5d68f131436b67b93875c34308eb20cd50ad3)
(k 8 5 13 0xcf4b44bb2c42a5ab90ff5c996a311e215274d55104f4c92e75388ff46c4c5c88f448a9c7d1a23e8d11a8911ec99388992c4cceaff42b4c2266a4650a468325d64f4c88ea3d2e19426c9e4bd2f21919233854623c23512ed69837a64ae84fe335d8ea3c9fa7637849cde4147a5c4b84ba335d8ea5b231324751ed336bbc1ec8f3841bd321ed1f1393834a24448f64dc8d2e28c77c8c4c8694b8cf65c4cee11944b2c2252e38444b1447c64f646c4c4489762c8c9ee526a9d8cf05b70cecf60de9188f9d96e1619294c349b12e42b8423cebb392d98c2c9692d779cb232188d192708c933cd2468cf3dd4444d9e46833bfc9690acf21a47bad1f9f8cb12e8fa9ced4695)))
(br 66
(br 125
(k 8 5 12 0x5111ba688d555d7531d61cceba9a4c27c8d9e849a9e33330bf7595317e49a3e7f132269fa4627d122769f648a71dea32a651c4c4dd12326434d0bf4f993399ab1427d7e1df3d267195e9371d444ccc46512989211d646732464aa8d8eed17e31cc20f636d34a628c8910b89afdda46d132329791ba684f92251ad890d4c4b2ab5b26e316674dc9a2428f192b72f99a5c99a42eb5e91309377ae41c4a6254778989f39ac59f0d)
(br 118
(k 7 5 12 0xa890b72cdc5e8bd779a73d10b34d661a6a763cc49d859ac467cec988c785be66e1df3d87877c4c7ccc4699233d918b12a6246bd7798f450ef91be423e7b0fc89945f85e98f0b2165ec4ca633d1317b0b398ef878bf09585b1c47cce294bd77cf64614f311130d12e25e6e4ec4fc8e7abd699e41cb23398a527f31435a64349bb9443dca735fa344ce16436ca43dcb19)
(k 8 5 13 0x119119899a46799226a9f0cec7396325717a8d22631c9f698e512b1f91cec26ec798a3218e5989b17a8da2cdd19868598a33bc4c89c666a75119ae98e5e8c72f47fb167a12b1f9a91972c3c629f21c2bd31c27d1e39b166e33cc717ad3898c71ca8fc8c72a3f0f2be638c785a1e2f4c591be4ca33d231ca31c7386c2c8985ca5e1ad33c91326a34cf998c744b9137c9374fb15924750d3945e9cb238c9bc89a1e13e77c2c4fdde7cc4c0b254e6ef989cf58a2e44dcb991cfcaa8c538be42a70f9e81bd2624ce75785bbe3b0911326a0a8944e69b0e6ef91be58e46463c4c279de91b8427c4f9a4a88659ccf646f96288747c8790f466671b2be4d6121cc957c87b8cc4cac83bd3f89875d763f55049d451a44d8a544a2baca8c6d7977cf454ea3198ec8d7aa7)))
(br 114
(k 8 5 11 0x48c859cc25cf2216cb39bb4166779969929e5a19f3316667c6c488ed5989199c2e6f0d18e31cde24e4ee373713e67851a557f23768c51337cb2d4f312462cc46b2cc531e6e2ccc748eba13cc718f5d18e7ccdd4e0f65f93b588bf98c8c39873938cf166994bcddda28c5e99e59c9c469472d99c4c63889a44de2fc39b1c4c6469f26f0b236918639cd4627ebd27ec74895c448f21cd4654523337691b18a3bebf130895eccd4f19)
(br 98
(k 8 5 12 0xde4cd133923e2651244d33988449bc46c3c9bc2c42e6f137c9330e25fbe6467318e07738a253e27b131234f9357cc9e1222444a7c224ee1127b4fb85f6a309ec4c3da9cfbb784fceb091239f846cf626e1968cb24643df6ef21a436164f646f93b889839bbdf609b199d473469843789187397bedde4fc1d65b091de85bee26895e92312d91c248684666a4d4fe8a26a4d4fe5b330e61473b70bed3e47d192627321299b4c8c873a98fb858288e35542dde07e2aa4137d7c1d613377cc4c5388993b779ecc2565133d14e23c84cfc47c2e261f6714f91327689913384e6fb21e27f133ac25df2d0899bca798c34da97)
(br 134
(br 74
(k 7 5 10 0x4da626d44c768613aacc5f83497f4d1f685a6b313a9ccb48fb898ed598f91db132ce4e2c4a73b429e5a5fbe4e6911356792776889325f6a314e7686914e5ca36263b476af61613ca76485ea345ec2c6d7d8a3c4dd632cbd1965e9d41236727e16399bc42e2632c48af4678e2399be66fb09b1ce661df3b89a9e5a97)
(k 8 5 13 0xfb44d331f6a31f25f97a33c4fbed473917a33d472711a23512224cfa881cc7b4fa8c5e8fb51cee720ed699dcbd1469f17a51d442f5da538bd489473b93d143e58e11b63a8c4fe3a97388a323c8ea5cf210b3e672c7488b111ac71d69125df6324bd122c753849bec8d1221c6663d12d7c8da3ed463acb31965fbe523391f251c9c8e853a5af96597a979a8c74fc5fbaccf17e5999e07176932cb2ccbd4b8ed2f4b393d444b9920fb3d91d3ca5d7a63cee8a6526231c65cd42cd8f45998b311ac71de1dd261ed1aa313e76889bbc46b4d8e4f046a7d464bcfb25b3312f85bbc4c91b13639ceba1bc23d7aed0698b98fa7ddaa393889b2467b2c36cd442d9219d7a1dd964b45993f37b8d14648718985ec4da61dd966f13b8e838b2c42d7b37a2bb49686d19e9dcb5962cc85cc592992263986d0d2519dd965ebed2e75))
(br 118
(br 74
(k 7 5 9 0x939e421d2251839b1d1a28c4c58e73263273cd941ec93c4d223bd2727661518f9137a9b1ce75510b59a4627b094c4c21665e99c2c63f0f17232e1646ccd2e063d548271123778c45f8a53bd8e615190b06f8989b42e66fb21627b3339c3c5e84f638bd08d9e91f98b1cce2350b5fc8cf35d)
(k 8 5 11 0x49b2c44b1c0fb77dbcf3210938d32b9ed223ac91a4e9e88f2b9ecf2bd0973ca1e5984b9e57a2fc236271d13b778eb17a971d739afc7c5e89b1467107139a349ca458f237c83cd444b88ea5d9659122b3262245660ef3dcee46c708fa1642e66973caf68a65089a5ec20e232c7385b1e6213b65bbc1bd1e26e736392ebd137399311971d4bbe6aa7509134c519dc0f31d2cae5de1ec85847c2e66971de3c837c9c48df35f2523bda649e2657aaa32915e88723e7b5991f233330ce77c8c9f94634d2124291946efae9848c91a2f5a651ce58ea5))
(k 8 5 13 0x12f0b0b385d148d826cf697097529b646a714a53c64398aac8c99955919cd8e1d4a51368590b4648fa290b52ccd2efb1574fd8e4fd334252229c7521653a94378779ed4f5f1092c67f334bc4c8991242c84a24e61cc96c4c529626f424fb489131533982d9ee26a707b0f713538eb0239d6a6731de9fc4df66d0d38f90b8988d13e6d9e852a9e33334bcd423eb33bc2ca3d9242484a3d7a44c22671aab2c919095c89965bbc53873308a734cf2bd1325eacc235961a6c9265de34c699843ca9d7aa513e5e8cb2f4de47e1227ccb4c9d52e32477c25462628d2628c91977c8c6991b130d310f199988cbbe4621e266d04ca94db391a69190b988a32265544852b4ca3469844f64644d319a891a642f646265f28d329232664ce17313a9cd8f1d)))))))))
(br 124
(br 69
(br 137
(k 8 5 14 0x711550e2dd928c5132559ea6b6f23e3be5e11ae52aa97c949298b3d26f35b7b1c5f92f4d6a2eb17e54d3d928c5153a1c958f5712b06f63cdeaa254c59e8759aa243267aa08c79b8a0cad37188eb08eb25d63fca0bbd8e8513b7f8c975a5c7d8af96f3d22f3b1f7356e8a50ef6ed8e82bb448991bb35314a18b76e85bd7e8363079ac8c59ea83571414deae2fc5063f0b45e86c722e2fe3eeb39c849aa3a10a38b1c8bd8dba4742fe3f0d7585105520a65cb392ca4be4a2542eebeff3951a1cb5d2a30d1f725858dd0ff8eb24428919c8dd5da941cebe37687255b89db7411fa1bfdbac724a57c9cb763ec99a89c9c48909973b958b330c73152e0e2dd0db215d93b26add23aeb9c96515f909092956f5517e2156eed1764296e31c7fb24aa9ba75b285552c749b992504b0ccdbb35315122dc5fbae1b3f)
(br 133
(k 8 5 12 0xef430f24b47938acc389b427e4b330e221f4339a66bb3149c8bed0ce643c3ca94da3fc8f21e5f99a549c8629d49caf68623edd5d86d4548f11552a24268e2bd0ee1b4be4c83686d2f904e2bb4a87da67151412edca3bd0996d541775fa1a3e4cc2ad069e324639353f253cc847597629f2524a234bdaa9ccbb4892d11525b2575b24456823ed439692572aed2a21ee52569bc549989696f410c726acc5bd8e2ab6f75d0caca9f3339c9459c34f32f0eb3162a37576bf)
(br 125
(k 8 5 13 0x11521e4fdbb2131c4aaec9c8a218afc498634ac49642486c3174be8624a43d0ca36389dcfc2793e45ce6b2c940f30939909434db3d27f2f64bbc286572c3333c8999151ce867921e879e843cd65e15c915e82967a790aea3639352557e8d10f24b15a18a763887d0ca18ce955d8a704fd7eb2bd13910fafd0eb257c9984aee424b51522e928eb10cbb8a8bb495334322b355f90d4d45d95da1adf259784948a97b214f9fe3265f4319290cd6667122e4fc87897a4e7e71439090ea89518bf4cdcec5)
(k 8 5 12 0x5f97915494a71f11a5653d16f3173bfc4553d8fc3c4d424e6e39c48c54e2b7878134673186e98c8d1ce45543879e67a24cff43d7f4d22a9c92d7f8a1ccc9e2f4be22b0f9789343cff5f9c41b8f225a793982b98c939d871b088aa76455db4354e1e3bdff215dcac4bd25a09250aeef648071adadc95498214e5adadd660a79ac745fb9687318792112245450ebf3d87a344292a57e421e4a1d54e24f44fc95dec911daea2a59915468554e292d748e9214e55daf9cc272b0d54e21c63b15a1afe3eeb))))
(br 81
(br 125
(k 8 5 13 0x4e41ccc69318e23d76ef13e4b65e2149124b319f8ed26f1502ed0991cfd2faad451a4bc2fd262a32f5dcfe6a5717648d0d9c84fc94638775dbbc1ccbb6ecd6422db551760d2ef9ec96122ec63a5691c24638e75d831ce2290bb77cf6733f8ad7c9791539d2f4f885325fe4bcff0ff44b1cc9143739c66a25edd07327a544553ecb1154f9fec746ccc3b91243824c86659f9354f471908449544fa14929d438a3612c5)
(k 8 5 13 0x5051754ca0aa7273fc4d5ff33033e573f77b2c77bac23475aa8add5499a6a8d729273bccb9283d9a44d6829ba258b131ca3ac235cb132b8eb48c32ea67fcae3a3fc9ac4e6624713085218851d48d44bbd8a48499c253f2669fcd4154e72727e99b9418c93afe26e72462fcbb3b93f10d9fc7e6a5052d25ac94764eeb0eb9f8eb4ae122273f48d8aef92832dcb330b1c4c8ac25de3be46c58b94c4a9252ee4632c4acfc5dc8c4492590a12bf898bf2edce48c1d4738fafc99a3ee712a4cd964257f1346812b31283255d88927f1f5fbac23c710911c4aa955d89524aa0d7d7f13939090718e85f1debe0733caee832b0712435f121afd05771323a63c8ddeed))
(br 93
(br 137
(k 8 5 13 0x11f243253b48b873af86d9388ba4c9aa548fa3666dd21a24a50e6add27a9ad066626add04c9ce4a7693599d064e550d211aed376c23b4acb743bc74e23ed1728276c9c449f6112a54741ccdf356ecccab5123a13325b18c7506662a62549992d064e7912b47eaa2148d62848b744bdf6245bb43929553166a4bc90becaab753544955496470909abed238684cc8e3a3ec5bc8e4a0ef3549492c8492d05de282590ef7dc344692524f0d584e24749949c8dda11d38c8c909354682f643554953538bec0e2fb9c96521355123354494dbb3f11a113352124d64f0b2128d6e86d1bc49d7e57525979cc1333faa93f92df646e5)
(br 145
(k 7 5 13 0x21ea72166f12fb1a5a95314378bf0a7d449edd4b52a62bec6ec7c474ed39662474ed216e5aa93f594aaa342c69e8f97f0b6e8a543c871bab73167b5314e1414ac2c1cd7e9ea35da1bc90cac369519788d9fbedbb61216938a70bf8590baaa55d70d2b28498a23b3f54c9f932b775897a648486f3b95795d3e1725)
(br 153
(k 8 5 12 0x242ed0792c51a27a913790f18a868de7125a21b35454e2b14987fa5efb2447fa5a8797c4548aa35f6315327139d6c2c68aadcf24365e3152d9083ccf4c5262e531917262e539a9c235da14f0f8aa6a0e7158f8505ca96d66620b28d9e92f4b61a9525e42cf21c472cbc1de3e797392f42e5b25143678a889aa267a24562538f8b11632527e2469f3525e8d7d92b0e5a6d3c9a92d95c852f0c69788d24493a78932349139ac616dd)
(br 161
(br 57
(k 7 5 11 0x7690953a544be1249cf21e643414b445d4d9e92d9093d04ca54aa5850b512ab0976c3c49499a084cc8496a544767b5325a84cc61e494a724a998fbac1628d0ea489623784825642ef0b10be9595c3dda18c92cbc92ac472a1e96a55330b12a4689ed4dde33e163bc456b2909c4968eda9a549088d5f94e1e2644c9e4678b8dd26a1bb6f92c248594e368714ccb65efb)
(k 8 5 13 0x7123c1d4da890714b8da99085b75220daef4288525a993a91d1d43ab751a2648d38ac41dd1e48afc4b9ca29e6222aef9e8b7bbc8fbac90c2e4a1a48f88d5390b12f2177a9485a62e5188e51b48a94a84c751279165768898483cc8490c9e824865a1332773853c540e28d18891208914cbb61e09abbd122832f8fc244964eed262262b1939258fa65d604897d130911aed06d1e64243d7e97a66160e20f2715f838ce5628d042ce5f62ba54ee1323894c3a8da89091448969c54e1c4893ecda95216849f6494e54cac43893db288a9caa73ed12794b98c4c892b9d62494dd1325fd062e132b10da95878bf21e5050f25e9f092aa3a8879c4aeed0ea4bd2a2c4da99858671221bb21429a43390a710ea1c52a9910ec522a2947a0eb216e877589210e3591bb51439b5f693))
(br 73
(k 7 5 10 0x994b496ac498c3c478da485321c4a6282efb1c5c4c8952fe4e9792d8694f21aa7cbc9085fd064f5392c2c4f521a88ef26b5326a62c24485de31487a9d465e5546ecd4c50494e32f7793107129a450f9a88762d4e7efb25e478851c4ae4bc77c84713681d4be732124d65e714c83fce28d1cb2f2457e0c66f1322f9cc77073244ae590a6398776e9b44243d132671b52a213551cd0a0763747e772a9c5632b)
(k 8 5 12 0x7724f310ef8bc34778bf4b52193c9484a5a3bcbf17f2d739394d52d87a432b157908778b8ef2c4bf486560de9121258a1477a4a6292d214c59c87754484ac66a710dd9ac865efb21e2570f47e421dc9d9559cd7c4c9226f5891f0ed4aa4a795fc2c4864a9692f4a825642e526a86a7b2d7f909234989da950959384c94e4a3944cc9497ab2374ce9595d044965e2552195cb6160ef0dd48ac4de7fcadf625a9527a214388aa9576c3c868bf928958b93125b2597bac5f83bcc59cd64e2908678b93518a43e6b0918b5197bec31492a4487a3e95ac836c9495a3e9590c2ea673))))))
(br 99
(br 137
(k 7 5 12 0x37941399542af41929e40e725a0c9c9a897cf49a9257d9934339c244d46d939254d6660264e2734891b333381ce5f3324e4be6655a884cd2325266fb12e999f84c532730da970bd48c9612dd2aa53a162149a9b493a870b27f2321211242a9e6b37b188bce491c9cbf14f3f2d95114e85ce4ff09ccbc7fd0dba42454613359bdbc9197f27398544e69126a8926a8d4de66e5)
(br 153
(k 6 5 12 0x3ec5467a224989e4859624fc989e44c4f26f38a16ca8acdc4689f85b2ca196327e17251965888525e912a67992b949a84d5229693590bec97c2cd6dd)
(br 133
(k 8 5 12 0x3b458c9c375f67691f1da4cd0ce7212462646ea144cc7e426721a3ec8fc9dba48486c9ddb513945fa5e2c68617e899b92f2c4bf3185fc7c77cd45fcc4395155897f37aac240e690d54554e690b75f64c46ed56122fd332d0729b56248d2d2fd3225a0b33789f84a5c8493e73aa9c50e2c45291f294cf212464fb950a49d2d2fc38893a5a415897e1c5675913221e8655d1f91893a5b411634339cbd2325097869372949b8bf9187348e1f55769ca166295329725e26cb30757da668673065488914c532104246daef4bcb4195224bd321d450c993a9cc9bb952f092825986fa9c9e4a79)
(k 7 5 11 0x1331f77acc1cd0e1cd321da791db09a0847cdd84a5a737f83c8e64763e993961f4312226e6f4b8628af214293745ef60ee76a2e570ff4b8b18a8ffb1a9c4b5172b94e864b4315332116257e42a7042a9e4229e863150fa9cdc46c5ce6fb086c9c3c9cdde22aef7d9592b2b113b9e89dcf53265c3e3e21442a4e4551a25e264853dcfddeb113d878399ed2112f2d23a8508ea5d924f55590a9525779e54f23))))
(br 75
(br 98
(k 6 5 8 0x43cfb1df231259992324b0b13292c85ca6b13f3890b849091df234ccde1159fd649fc2484a25f68727a8e89ea261249dce23484a65cb13)
(br 101
(k 6 5 9 0x24c49c8c24cee126ef36bec4ca6a2651b131f627c92afa494f24fd3e1627f352349792b0b0ea2549fcd4e246c4dbb330f28e895246296429b1328d24646cc5cb0f)
(k 8 5 13 0x4f54e2a6a70f73f77c8c8792f3988f1cd231630f76c2c988798f93147e12079779cd4eeb0ef53a8224b41938a9a9e7f13092c4e1244d4e3ec374eab14d92d1d709089c24b6a7123928eb84c7dde1e4fb22a4dc96bae4b09859b421aa791892c244548ac8ebea77593f89c74165ba9e88d123679693147489a5b0b26d4a3ec858fb75d862a3ac75a6c3c8fb4b6ba37521a6c2e4b331324c52596a1e7d8ef0e2990534cc2c29839a447936bee861c42443b9b4754d8e2dd13537891c3c2c2c3157d90d96bae66286586a2dd0c67dbac265ba86925a1c9c868fb9ccfe26cf13f24b2706f99a12718992b163254246d25a10b258483ac252d14b3537cce16226879bc92a4e4b418cf2a591a9c85a270977838cb448e66792629289587925898792267129c25d6c9)))
(br 72
(k 8 5 11 0x3c9be46bd25e17dda2ae6f132b367c2c4c9624d66e494b7a08a0c9437b957a43437d7d7f130fb23f23278e54284abb4e21969192332e66e5989392828533e7a48c539db1f1664bc93b7cac72cc442a4610b2332ddf3d2d89691505937a567abd12bac88533e7aed17e449230b72365ecb98b94e70f21e19c89c263e14b6d11536bbc4fcb2388729ccf3251ca394631329872cc5130f239932b167872c4c7d8e589838af64a572657eeb)
(k 8 5 11 0x3252a29cc93cc8c9799e2f4c94a84fcdccf32562494ed3cc2c5e8b104192af492b252a192cf212ef498c546c4c9c85ed3ced859f63949ed4cc9918ed254678b799cdc998e5849db0b262629153b6c3232d8b2cf45e849b16424ad232474f2a31d0c57dc267aef1216292398b94e70f0e58992a1b4728a723b3faa905622aa551238e9f64764b3f389234353d13e21bec899de4c61e25eef7d8dc8991d778ef5294c2dc8d3d91d1238ebbc778e243438b713d84bbce6a73c93314e779e44fddb1314f0f06347a1e1e4a187199c55f6b16788f13392d8c266798a9214fc97a6b3392bec43847bbc3990b3bd3e791b91d5894345444d265338c2592eb)))))))
(br 125
(br 69
(br 138
(k 8 5 13 0x3ac6d0eb99857e66bfb3876d7475af6b23ac1ba55afbb6429f0bf43d7a122bd32463992a327e4f97a5cc85ba2fdce0c77fb744fcaa266dd90a7ce738cd4518ed8793e1d6bd27eff0e7b38ff39e7b35998bd31ce71d70f1da51a7c5c8934cdce75afebe8d1352357ec528658d76a388f1594a89f90d0c63a8ebe17646cdc5cab24f9b5fe315ceef0b92aec7378c777843e86ef17211ea1aedde50c196867363a56b211e87ccc23d3599b9d7e24c639762ecae64d0c6eccc76ce6430b)
(br 98
(k 8 5 13 0x2942962f1b13b9091b5044e54e7b8989397cfc4f8bd0bb77cd54a4cca1c3c4d4995aaa243489a649a9b443a365b2f12f90896c861e28c4b9ec4c93528cc36d77a942f57e8984be66c927a26b621425cba9921a27e4246cf67121e51c9e77a269a1de3bd2e449dc2f65e7782249e21d7f2fad815e2661539ec4f89f11a5d4382a8cc9f44896ce56f226a73d9c44f897bbc9f9c9b67ee112689852c4e3622666e7)
(br 110
(k 8 5 12 0x234224c777cdc4b5de1fe7363c2ca1943778736397a7128e46cde46dfe1437f9cd8e09f3314b1b64d9c2c83ba24aa126ef2366e2362374184bbd933d11b2372925a7792d8b92d85d644259246cf4e63fc64bbd268726a3fc95d7dde13f35648773bc27a9f99a14389334693e51ddf3963a8c9984baf4489130b4788d07596c2d1710b5e88d25b0b63cd5fe192571c45e89ac6dfe8d9f86d46ced029d5e16c72ec9292584a36c977c4c4793e13e6d9f88f4fc9f6485e81ce6abd99a7ce25b49ba76c72269d91b4ec3dd7e824fb25de07321e875f2ec4f9925dd3e1721)
(br 117
(k 7 5 11 0x44d192330d21a11b3309f92c85dabf1de9981edde9527721b7852cd43990a464a1bbcc25724333aeb2424e1e5f8b94f885126ad89fc9667219792d5152f055a2d844fa143690a1b4398912e49f3306113e8e7b2864ce5e9faecd4e20914393e570afc368a1c4bf1233d9accd1abd)
(br 119
(k 7 5 11 0xe731c9b91b6390f92a943b61e4363639c44e5b2f11b39e1a8923690a957645d935b0a0c6d2a4b92117627b2b878a0b1e42ed16f3d8266436d63890c2d7725a18c925a4aaed2657cc751d349783bcbe8628e532be5709e1324f7091a711ff218986d0f6469131c46d70c34afa36ed5c91314751bb58e24c10b133dc95933f)
(br 112
(br 159
(k 7 5 11 0x8739c2f50ea5085648979857a2f4994b8214af1319295449dc428415f95f5189c98c4c93e2617e9912f5fa8c863b44cc9457e26bd05cc84bd47897c854657b793915c8683095d1f13539ec3b6722fcb5b78c919339538bb2547393e851135d8c94a90a4f4492121a90ae52e711255e88510a5712189aed1e4fa726d)
(k 8 5 11 0x1250de8790f5f8a194b0f92844ccd3f2b2662fe1e4bc32c24a6aa2196130f929252941c65e5f90c92c265a24abf14a06f879ece61127b42a565646d0f0bf879ec9ea7c12b6d999334b91b9892d25abbadcbe6abd0bf1764297e4f4481731346bfc9f4bd2e22697a24659684497e2357285038cbd122250abb8dc344cd3b968c986899c35fe2772d06d21ea6afc961e554266ab2d2ab0d1335e90a5d9592641c576b54bc965e4b4aac348d821513334f90d85bfc1332daa8a88da2e45da66174392c3e9b21))
(k 7 5 10 0x8524a4861e639ec4fcbf8785c8bd5290e5712e9f99c645c93e5289f8d831eba31d2b3f87a348997e44e6e4acbfa6a422fc92b1c15cb5ac97f2b039d0e4b210bf90d6e1f0b27a0827197a66435fe44c42d1386a257ee7)))))))
(br 99
(br 110
(k 8 5 12 0x859bc1df419d8ef36c8c19c3269f299993748d3306d95bfe5a7310b44a463fca7d44454413ac2448dde4cdff2d39821977231764dc571b6167343d643be464252d2be57dde96a4751398c957c4f9cc27ebe9f93b7fcccd609d9b5de29c8c5d9cd0f3d04f87b779c52a08a9553f35649352135f0734d53e2549dcf51b337fa8c1232506f5dc6c4fcae55e172d24a8db25de26b4709da5e172d25a2367e46c234e33f9accdff13039d7d0b378b691b45513412a30b11242cafd0d2a46d0b42b25de18c154e2a314e439cc50e7e2ab51b6a153f21)
(k 8 5 13 0x212b1226ff159928bb8d83da9c89aee5aa51621e4872647f90e970f63fd2e63a192524b2d12d85d64a1943a992584cf4a1c84e615996cad474d24a5896f3fc54e4a908a9c956263a188d9fea39dc878983d88734b15473f19262837a7ea78d87b53c3dd765b230915889112ec54381232584a36b13187fcf44aeb3093988589fd6562bd9194715095a253e42c85a46ef9089d87b0993d9ce86226674d8789ec644ba7c112554f8a0d0c494f32b7790b3be47211334b9331539989e9e4c685112ac833d4e7a73a6c3ec64ed170909cd330f24243c8cda6669709fa797e4f4bb25e4323a89234845da6450d3e2961f338d892944a9d54454551965466f3d2fcc60d6cb51a3453a4a29d259ec641399195cf653521129a9d64ee43bbe7eed))
(br 81
(k 8 5 14 0x17644dd7350f644d124bc89afd0ae104bc94e24950ac51ce658e73b57e375fe1bac90bfb38899bb9c999131bb2f6488ab9d7e375fe719a8388ea4f3b4ff1fecb0ed38afd1a2661ed3b2129fcbe43250ae4490a08da8afc46a5e661de370d70a543ae8e1edc22474710d9ca6ea39151126135cfebe4d49ac949a82a9c67edd08f5c9124fdbaed0319852a3250ae12b88512538a5c658e24b4d2890e2215131b628e10c5708e11da7398cc93150a45612574e79aa24849da2d484a248c9e57226b6d3fd8a97242468225925505544ae66add99a7c214f621c9e3b4e66597610d2d45a963153aa3c9f0eecb034c8444c5ceebbaf89fa2424c859f93f672362ec979683d8c697126779f9d4529254b93513526b2f27e36512128d0bb7f82ca349e184d32d448433db858aef)
(br 93
(br 74
(k 8 5 12 0x1251624be1ebd058a5b2b92b9ca99622152b126e767bb45897a18445526cf3ab7426562224cf1133d27e1d47367b766e2a70f0895ecbc67b76422c499cbca9c3c58b3c448913692da1a6633c67d0d26e7226266bd226a88fe5e2c47567b74e3350e21dd2f9990d0bf869d433a4dce2bb130e64bac5da0ab5104b98e664251b4ce5e4f06149a3dba8d19e3fd2e2fd2633e1a22a8f0eea8c3dda55c25f51318ee18c730691c4ce7790b3c909513ba3dbb0b0f2498933186d090c3e8646c90cbcae6314a8783f36a4cee28297c6c22e578d90d3765ea719e8d869369dce6ef)
(br 94
(k 8 5 12 0x42842c849fc4ce29321e43a4448913495c26ea3c23cf212d9286f21e1f3d0ab1348891224898c587a1c77a3c674112d77877112dd478ff0e28ac3e430b0e61ba6b1ba1e54e3751f511338a90f0f9e873314628dd47d444393523dba1e5de7589a344b48d92e47b74ea25c9987125a1be9e91a888f4c4eadd21e1c50eeb9a90915d1c5bb31143778155275538c3e2a27f1508f3ab740f2918a89784bbe4ab10874644d6a7559693514e89a890923335928a8d4c89d6c6294b1b0633b87738cfdde27e27e309d65a246375526653ea213349cb499a95313acd4425de4b4e225c9f256e83a90a44c848d0eeef0ea50c43a266a48e4a1d6a243c99d1491133234c275969c5d72f)
(k 8 5 12 0x484b125e629d48b858d5e7e216ed3ac4c678cf19f3f368e1478b14bc94214ea174f205d929e4299d4629be2615c2c61e6f498e125e931258992597a44e60de59264928973a90d494f32f093378754bac44c89919e0f2b9cfe5e97a18972870b2c5272131889071589e42ba4c17522539cc24e421221d5132f968912a890c4cf226e9122a1d65e898d9bc2a9153c925709210af3f498929742b8cc3ac84a19bb0b89a3cda18a31a24968c584a4c25e4b1306d4b836cfc8f0da9792cbc908e62348bc86264f0977692187897929e40f33f126dd2b89336ac4eeef)))
(br 75
(br 153
(k 8 5 12 0xb124ac527e495c2cb1c21cc712e83864a63374d24ac1d4c73f0c2398ef2d588e708f76c2c39847bb61a8d043cfc8686b85720d2713b49fb848593f70c35969524a628b14f66a908cf10d7f90486c2ca08795c92d4fd8b2197846b742c490a1e13252993550492ae4c539a7c899217fa1e21cdd0753b68e9fa1e630771fe730ef434a88f3acea9b588ff10e89b14eb0ff4fe6a4fc758ab751a10b210f23b8e6374a7434f92511221e1e92cb42e4a614d0e90cfc4852396935b4d444d8739292526c39a366aeb0529d66a26d0b92b765ebd)
(k 8 5 12 0x10d11325f2524a71778a3c4e1a4ed4f4bca7a5eb190b3c44c877792197af458870c24e60e6b977873162930c624c186432570c2d7b0f0b148c708e258c4d9e43d230b12987591b3c4bd964bd7a93bd87b09f70870a7c73962ef6794c38642928b10ea3bd4f535e8e7095709a4b91ce495de4b66ab16798ec73f2161cd3e09e4fe26771cdde1d69f12529bbd623849f0f697bbd0f65a6449489a257a112634f89f73873a24484867b0f6454baa50e749a1dde4fc43d4c44c8490bbe1ec5))
(br 117
(br 66
(k 8 5 13 0x24abf0b1678bf21ab112f38b266a325369524a25f335f93b37499c95921c49995464c6c92899c966b092783ac6c9283265f259ac24e69f079908751e61a1cc899d56a11e750f647c35622124d93ca6897cfe769508651c51ce72f84884a556f9fc9592ef2460ae8ac94f28483acd63646cb12373511b2ba357e135a3c6c848758d9cd3e24c4987798cf689046d4f350a784c96a6738792148c77cec4d5130f123a093f25113988ef155a39d64648c9f92d7477890a4b4327dbe7e1134750c50418ce6b19a91529e1d4e73546afc4d44ad1e361d41d6374739a7e66237552661e5de21d2124299d0c36bbe132524a10e6d21f3f9e84fc966627c324db09aecd65ebd)
(k 7 5 11 0xb917f0d162ef03d99c21c2b843cbe66714a93eba43d172468dbbe2a22e77c5419c5730a54e6bd12a27c8d4e5ce44c29c7777a24978ef89a3c27f2538913226734ca559e4f51711510977a6a734ac9592b5))
(k 8 5 12 0x44c236268522a22b3510ee1198dd22637467394556a374648d21a4b9324c75142a544aaaa8a9532a26ecbc378c67b1336ea350abd232136956784661a90b3d3e0bf2161a9508d4bea225522bd256254f619f5142a7dc23fcc90759a8b590b3c7fa5e26b2f1624566aff48af5ba19e33242424dd4adbc4392b15046b858a5e85b4db172272f0b5708573757a1da8862a7ca2cbd133aa144d65e4ca45de732663092216a6498c67a4d0a29452cbc7b27e58ca5a9931858613dc945f93f978719687b25f3f92a457a2fc46ae4296ba42c4dd662a4643db850abd76899137b1b3c53cac2552f1ee6a4d5635649aa2522bd2162fd122fe2a112bf908cf2362e484aaa24aca1626d21b1c557aed24a212c99e88d29e8618b2d1da5e98b3d135908bd3167a3b56b4d448bd4b44f443a457b638abbce70f)))))))
(br 127
(br 114
(br 137
(k 8 5 13 0x314c709588d4bd659faecc796d749d8399432fa16c7216bbaea644ed3f11add63862cfc3150e9bced764fc484de3bd1c1be76bb69c5c1ed46112738d87327e976286ea6498a168d1359086d26a771bd3ba38dd85a25a6037a258a8711a8bcdc9526a21cf6858699ee2e6d5dad421d7604d51ebb27cfd1227ebb6793911e31ce69fcd5ba31c4891ad327e638b527d7407744b4d6a1bab551ce46388731458cdc34b4e7ebb162376163746e94d1a732f82d5764c58a8725b0b9dccc51d374c8c711aaeaee5a4b499cbd551a646b1d4a39c2d5320f25f1de664ce42d3ad839e675f38422ebb69873a366737988bf39c8d8774de668d17a5a83b8e72d05a9bc835d99c2dba8b)
(k 8 5 14 0x2dc3c90ae716f411128d0e72f88b7088946afcb112f538b19bc3458a5a044a2e66bfa689da8c5b85ba2dcf339b92d21224d175508b4beaae13145066649ade432b18e518a3588c5212a311aab8a7cb6b239c449394688bad8e14a8b76eafe9a08b0f2532fafc4592a1bc8ba9c8b9175bb69c35943cce623746eac4a318e5da6659d461ce3751a37ccd7f4d2822834d28eaa0b7a7a8ebb96c86571b08796f4d25add958950a7c8656bb49884b750f1291b494a646ecad8e950736798eb1a185b6422145baed9e31cb16ecac4dd9f0d99c2c24e2e0da5f0f2739791728ec7588c537484a76b1266629bb4d98846ad490ccc242b5adbbe1a43c62c54b116a39917471322d486484b1a392111556d4197a2d773b21227d630b0bb2156290cce6ed3))
(br 119
(br 105
(k 7 5 12 0x18a27b578e89acbd135b27b4d0b551b7437428d2e9397cb45a95d8e92923c8b11eb53691f4748ba7a4fc4fd9d3d30cd5464bc4b8866d13d30a2ebd3c8bd0f2b91c41b6aa7510a49c5d63150b53693d0895ac343687b4bb16433b0e21165f1c67e5742ec8fa5d8b410bba0cfe431312f26a5aa34112b59aa64ac8b1a190eb627b1510ab522a4d5155ab14398b56ea663e244488a69b5326f06d90a3d771b)
(br 141
(k 7 5 11 0x2ec9121c272c96e8b532c6ecae5a9519e16a956ea6443b144f65a282aca1e3a08e9b6724750b3d64884a1ca0ac4636383491222c9e2f4f33d19610b94b759216add4ca54e7431ba324dd4588925b350998e9b446a549f9ba8b2ed6a29cada2c6498a7315b6ea3b391574fe42bba0c4c55c2ca3d9e157a097c8f5d93516f9f9d417c8f5dcb58aa3)
(k 8 5 11 0xc50cf5a8b525a75958a713233d6aa0d8ca0c8423d9ea312e0e2975394190896d05928b89cfc51a760e69911584d068650495cb49792b96b7417c994be5a2aa45d054d25243a5edd84d0e1605293baba5d1622e821933f1634b8e74353cb626c716e5047929921455264bc6299f3d23b3f09ea266a42e3b412824fc9fad44fe82938ec84255264749f8975a94d16a3089f3fac9d5472d9596323b3f2562d4e20f24ad8d3b6793d0db652825f4843d845ad6ca719fcb626bb)))
(k 7 5 11 0xa6cac9594d90a7c428cb5192ec513f2568d5d85da9c34ca7c64da8b4cc69a7e6a21d1318b2b1a69f03153599c4e7f2f089cc66684c2e5abd1555d94f9f9a6216316269711a53d16bb96845c2c2ee7f3725e2266a26b1342b4c226c54b844a2d3511246b15772d99c3428e362c5a64cc2554645c6e7a25c9aaec318ea8db7446d3545a7e5642c4588b69c4e1ae7)))
(br 119
(br 133
(br 69
(k 8 5 16 0x1151dab90494af433da3612514b2da1d7d2e1d72542b244e479a188aa956624c43cf26ea2b435d90d4b5151b57228624c8ad0d2b0f3148eb1d0f592825988c84ba664ac975a2b2f1414492b25689a690f8a88dcd5ba12eeb115629155d8c952c3c4c98b4117625d92dd09290a4bb25d616f0f8a9e422b0f5c91562a1c878a50711e4bebb76896c3c27c9992bac928974ab7592630aad7c76ce61e2ecb74ac3b4ae9ac3c5bd069a0952664ac9759592dc18b1d2e6df418a85dbb415d094ab25ba73a18c90b79585cd5464972a5a1c3c8a9ba506724aaed2623e1864aa52529c9124a4b22bb292e91d0ba25dd72523b0d3cb2567212ae5848e9c5da58e129686f28225e5a25c7384b758e42416a97cb6121bb2112e5556139cd6821744d686732149792b25d713)
(br 93
(k 8 5 15 0x1091e4be17d2e3bd0c237438a9156e91b23e6ed0d9e732864546176a4c9684ac962a4948d25a956e89a98c5a92a12e4184b744a8754952f1506d1e4368f21b98d2eeba18eb0eb09255272f1412652d4a83092536a3c678e54248931a5c3191e990ba1756a0bab525a993994110939b75da951322828ad5c226de75a2b0f4792e3b4c63b43192a99399e6864b46ebb46ea5527212de6e9d63aeb20f2970bd478bd46c744b87b36a644888d3b8184f25d12172a649b821c94bb094b98e860d2e550c4ab748cbac92a3a36c5526b11430a72f96884cb6de474484f325464264e6ab97157c2cd5e5f2d7589292512b55a1955a0c242d6864957a2d482184b54acb5bb13)
(br 99
(k 8 5 13 0x96b7425d15acac44b5ba12f4d29b23475622948e9e48e9232470f72ac6ba990874d92112d36cbc38a1c8e9e52e1626d4890f286599e4898950da9758b94c216697141ab91511d4baceb2b13783952eb129b211214bcb5332508521e8611b8a92eb30f2245ca7321e8a8e546d6695ac95112e1e5334d0aec7687232868dc5562254a523a48c9972a5cc09cc87a467990bb492843d0d370f24952b57399590df574b9591599b8b1a1a5e9a1131324a9111324a4b627432e8e544a5c4be824be6e50497cde5a29b2910e3b52b55226e512243c9686736e8b14949791d0da7158d0e2b09)
(k 8 5 12 0x1412fa444d9322665e7913e87192565435a844d45329528624b43287234a8892543962a931db2390819725a1c5449687231ca4964628323163438ad65221bc8524aa7ad408d5aae52b591325552a24c64a550b213989bcb46596b430619285a9da955cd64769438491d11e8ebb5095c891c9592b10cb4992991a4a2aeb38f9090b1585323956a2d4c55545cd36135f16a87a1c852f0f1ca3952e44d220e69125c4792ec93c8e54b4678e54b9745ea5425e4227c975e9e4c211daac851314764a2725141abcbc899132c4da282cf30a448f857e26bd07590a6a92b26864554525a6d97a5e1212544c18ceb09161929e592974c87348c92b2467d642ceae4b492c2472d152f2f08d125aba54ee438264ba194da530f29796d1e23c4be8a4b6866550449612c94bc4d6aeb))))
(br 132
(br 137
(k 8 5 13 0x13f24e2e513411ce2cd16e51273a8972ed2a55c4a96f532c693d041a642b56e8398469ce872972d541ce524bc97b9dcb4512144a7e39d9e2d44ab9d321168911a1935f4ad549085d368734cad5ba1b5210e72b2a72f10a69a243d92f45cfd8b3d192324a0a26b61a625f5175a7f5f176505129fb167a39c384f61b4e2c5aacd449c719a92a093b7a5697af84cacc97bacbd6984fd7a9727a9f97abb27f6903a9b65eb525e4996f4bcb7d4e86736e94734dcf250bd4a849af64a5f4becbceb0ca62a4c2d64acf4b8bd33c4a96aeb17290cfd76384b3153aab74cf948afb9c4fd8b2f19e4d57b5d19e25ccf3ac9c979164856a1d52f6783165f635eaeeb6286dd0c59fb851727ecf16a12f3f5ea2e8d1275ab9ca189fd8d2e4fc374e6c9638dd24ae15dd4edf2d)
(br 141
(k 8 5 12 0x6d0d38a8cf65d541cc7972873454da0e772a5427f37a693f1d62a8e9b6aa1cca362d64518a0aec33d7619ebb9acde2f2122a17b1d28315628a8cd428c9f378b94575cbc9088aa3d7a1762ecd49a97b15242b5448e73ac87af51a34c4fcb79a9cf4325e458b187bad0a34c2256a9a8c94a9cc45a6a4aaed3211abd10f44cfc5ec558a3748b1170b543d4ede7318a0b287185921cd7a27d6285073489ce25e872f56e45c54db3d)
(br 117
(k 6 5 10 0x28c599b416ab796d4c968e59085ed4e4a56c96864c863b430795e8b517a4b9b65a29d511773f8ed4c2d6a7179ec3c50e4a2c451d7c43c87916c9afd0e7a17b253749e93d287454bd7c8ad065f1f)
(br 149
(k 8 5 12 0x4849fc3c8ab1c47ce64b4ed49a5c9f9c21131d67a8c4dea64fcdda092d505375e85a8c44557b3712e4c9414dd7a959e8638934b89733e824f448c94956ed8c9289538a833f97897b748ea5e07b4abb5bb4318a7292a939095f47427a7a90d044b512e109e3747b9293f12196966be8eb3d4623a7548417a8524b154986351cdc11f5f4bc3d62bb16a2af2f5e8b1243871ca4b4eb530939b9932f049cdc9a88592b265f694b8a31cb4309bcf4f226f3d2e562bd8a844c842262a92af5bad3)
(k 7 5 11 0xe72c74d454a68b392c3c8aa531724e5a83bad5cea324a0a392dee3e11512f4d2ec964e10f93b9423e489e57b25ac89f535151670f1668ac5e7ab1117a28b32256a49c92916b325d93210bd4691e6380c54497c734bc7ec64745acb41e4bf152d65a6a72593cbc8b8939789516e91878930893c8b148bb5a60a0a54eb1f638a09c289519274b490c3c1e61e34c3cc3e7a1272797b252ecb)))))
(br 141
(k 8 5 13 0x3b4a994f91a6a0bd91d665ea722e28ac95384c9ec8f89b1324a9bd4e79638479453cc4c0ca5f39a556a29c63a652219f452d4c551c9c5383252aa734d6a2d4c55191716ea75146396e65255224bce70e729f2d97d6c1936b89a9d17390c78e873b156a458448f2d30c790c8d4e16b1f0d33ca9c51b3f361a616f3f14f4dcf646a716eb57581e5a61e646a7172cf8ba140de2649f2f147179b8a2a27531227097b2f96853b4ca37391911ad3146908d314ee7ac89ba733d8ba269a4bc73a5e90b4c5aa8d130f24692297a6e0eed328dcf599f91328d9ebb)
(br 117
(k 7 5 8 0x9328e2e4fc7b89cb45a89323a58a9ca612e4fd0b1d2c547231a64d65a2983cc7448d2d899864a49c24b513dc4c9f893cfc978ec8d4ebd10e28a439649c976afcfe260b59e9cc21c795767e5aa1646b7)
(k 8 5 13 0x8f9272731c314b5ad8ed908978da9358876c863e49cb38bb4c4ee4a2644be7e9724e4e19e3c947277381932562c9c29e4e57e42484a2c9c39e4e90945135b25e4be3e49d22b315997823d4f21afcfda62ec25f575d9a6514992d4a793873d752f5b126b303dce41ee729993b3ca9aba31ca9c96ca31e7b3f96c4c7694e2d44752e49bb5a614e9716353b1e5a28c63984638cf2d5472d19e498c231dda16aa390a1434d2624c3da9e4233caea9e5a979f858d6c2c5da9311216a8964a9c264b1768a29e4b59bc219ed4ec71a66789949842ac4969ed4e970c925a226eda29d4f62d45a9d43ad165e7309f1a633e7e49c75da23acf5aa8e4f23)))))
(br 118
(br 133
(br 144
(k 8 5 12 0x2770f1234bc4d1f079394754b88f448b58f951384a8ac22569f3304fad6b74591c342ccea55cca29439aecf20f3791764588f3a8aa1e54a5904a9ce9e18e759542554a593095c47d4fa28615288513e79759068247c49859a795c565d653d4a41132384589cd0a1cd591c499459761542a8bb1d641ac9ccf34387c9414ac72eccb12b4f37820a2a955f9590aa892d4698899398d3e22c5050993a54ae88947ad62632c2258e22e9aa52bab58f8571166388f9c6b252d7e4add)
(br 114
(k 7 5 11 0x12587acc93c8c99a3625d3ecb2364f92513959cdc454e69f26659e86a9a4b0f6388f5d8639333cc950f5929e87a2a1cc479bc879235da640c70f59863c3cf641aa8598cf372469f137a7aee1a5043dd9c32a1426783489e45992349e1e1e53e13387acc87899a44cb15acb1c264de4551e456b2bb92ac4699370bb93d1646125a3af45dbad1f13)
(br 134
(k 8 5 13 0x3dd1ca7c8c8fcec51e3a34e3f3917653c9f9185e92a898b5a6a5c58a265fbac63895a793e176675fc8ea247c75a7c5dafca89cc25c4c92e7773a6f130c712b4f378eb4dd3e1ed7f233c88f08f25c47a26be770eb234afa4a978f93eb169c9c5464610a214ce6f1d68f11e1a7452f925919452e5d767588d31a6b308b9b9d68f899232145b8413aea279067224b39ba2d7f3305dd652a53c9ba1463a3a4ad55631b)
(br 149
(k 8 5 12 0xb122a87afc5fa7c31c34cf29f8a93313149dba4121231d1d28647ccd17155f85fcce2659092c3c3d97d224cd2e1153cccc3dd451e5350f15187a4f5f14351e2b33b388f31c2131599a2d7e49c5564f312fe26bd0ce1e541479091e5724552527d960f2455728f11e2bee733afd161731311e5c8dd32cb921ccc2fa2644c7b5c99673938dd079218e684b2c49d593c87922b0939a7c42484b76b31f091d74f2bf63884a9a4566e8f1233c92353d273d94349c24e87336e850dbb338aafd760f755123a8ae43dc2491a2a25cb1aa89199cb1d0d8e266975cd9c212851234c889319e47e1233caeca8a14aebf10a5f8b5ad89b9e4b5a69638ad661e95)
(k 7 5 11 0x9392387c948f91e24b0f998aaa4b0f23c92976be1e48502eccd2e8f24b0fb3ac44a9257580a68592ccd16bf091d16122fc5da3e4f1324a25d7a23a8b51493af57e17f231ccac966854a83ca7cbf17e87c6465aaa429094a91d1096e9057e1e4a5acc7ebac7)))))
(k 8 5 12 0x45afccf02ccf62ed30b94a9cb1b13f9e8e5918d310e6996f5f8b92313d69c5c5068b218fbac5b823646956397a13d69ad6421e44dd04e50b159899176955acf4a989bafdca17659d4c2cd7f234ad56570f0e79895339c65234b25a9535042667ab59088b2dca189790b4c9584bcfceb5527ab55980f50a54ce7410f244a2ed35e8dd1967548450dba713842d5c33d1c21cc5da641cd7e23d775f13f51b843768e2de7598c9e57554a89f917310e74789193747aec458bb9bafd1b4526238495d445d88d5fa2e8e33c9716246aee6e33d5326f319392311b319fd55cb13))
(br 137
(k 7 5 10 0x1251cc9fadc23f0b64a540b79ead5bb172aa47c97cd64a4489ab256ab305baee8a4fc9fc8e4a25a12e75a0cbc236822db334b4326df5f979cc06275a0a5a899aaf42c444afdce0e64baf5a633c496472f858bf2175f1cf335545f82bd757a2f4bf45cc42fd16aacd51ae5)
(k 8 5 14 0x43c8dc549196f87b948788da1eafaf66a4cc6eadd0f16f2372afc9a8b5b767e2f61e0bb09f17ce6bdafa344fb4c369155e93354c23dba8543ade2f3d15b8b8c9368696e91b11a5b86dadc5e2a2dcb7915a1ab75f26a6d72cbc9e891d0dba2e448e2abd1462e65e6eb4e2e556431f0ba5989eb9e8634c59ad4909a75b0bb2baa895d2ec84574aee5b7d0e5e2cc4c8a1cbdca59adc9f8599e84995c56c9320a64b31369590b244f4ae1e56e1e43ca9c4da542dd761e63a18cdb2f3986d122d32eaf6a621f3d143aac863e10e97b942ce9e50e5f3516e2fc23f22c9a194312f479693508b5f966264c90c2534f2bd39879324bb4387c86160c29f16e5fd794ccc32f122184914d97f3f2664bea62e8bf1e425cf25f9857a16f2f4cb964725))))))))
(br 110
(br 119
(br 81
(br 90
(k 8 5 13 0xcf09f67a0c678ff5ca947594f4c43b984a228709226a1ae48e986428510a849fe0e31d11b8fbfc27e46cf41a644ae127384fe26959d5fe0c2991fe9087fcbc89b9eba7521a4bd0d5b91544cfb739134ac398d330c7dfe513b8454eaff0e2194cf289153ac74e745875236ff0b7908a3cb61a1fee5b28a511b8f91b679d4672f04f209152121ff2d12f43b2904ea4cb9c9591b908e513f67c6dfe46d593ae1b1d31a24424e22ec45d0c46d2d7f984ba065969fecf4ca54589ce5665e46d157f863265f619435ae4478b916e8935830a2427ae4ee5116e3b9f648e2a20d2393d64eb1f8fb05584adccf10e3ed2746dceb93ace627d15236e7106b70e620d76fb0d38483291e8fb4e2a23b158dbfe8681)
(br 92
(k 7 5 11 0x93cfc3a87b2050a47d130f68ec6dfe8b2421d5221cc9787773c8446e425d4285513d8a9948d8e78e85dd0ceb1b9168540c242c66a18a5d4494a4bc4494743904af26a449cc47aec4fd1b165ff153a8730e68ad7d0246c439ec978815be428db9d0afb)
(k 8 5 12 0x6b11f8da5aff226919f648e5a4de4ef9091d06424b51b7fa544763641adc9083bcb492c86560c25f20473902771f28911b3ba0df6bb0f94792b11b41becea4344fdca266468367ac489a4a564952865da95f62da9fbee5e2953d91892bec9fc4c5d8979bcac21d314962622757042cf4ef6395d4c26f2b8e8770ee9ba14398a250cc28d1262166e999ecbe1225692c241dd0a8fa664e49446d1648d1b4cc344ad0a46c95cb4ea0637ca15320e28b0bb9e9651b095b87104f47a5a8fa24728abd06871b0849ad1a1ad2a13d2b1dc84a34e24ad1522ab7c6c5bd2e52cb512fb23a2521264acde7afb8491322695926979681cc95cf682256e58edbc50d2b1f8da65fec5)))
(br 66
(br 141
(br 74
(k 8 5 12 0xa993f4de9a324bda88c945c241cd7a910ff62939aa845b26ca07fcf58a7320e9a690bd27ac92494d4ec9ea77535d8bb3245da0c64acd17171094ecf621d6f27aaac4cae262b58590b41837a9e574244dd544dd3592eb13da894d1928b8b9ce132cf0bd5399e7b12b629215db9c6496f4869a29f6f226fa53c64c8513a891745953139a9cf4b2d44b6d36ce577d823d9241a2c4c9064e6274108153b9c639927b7f88f18aaac861743)
(br 144
(k 6 5 8 0x11742467a16225551ce9fd36122276f08747d0e3ab50ba4748e9a51613c5a94c8e9cf1347ae4a683b69a2ae53e9a89a0cee861928308322e835517645d161128373d35f6a5)
(k 8 5 14 0x9120cad99e324bd17a64c26a6730997fb4c59937698b3ad97d17539adc5d992fba9c5c29cc51ce86287171399fad5a62048e902d30bd469cc7f902479ce4f1165ad673f8489fa6c6294c2f54e737da1ca9881112bd4ee7a0eb15a085d9674f4e45995ba0c5434c9e54d6e17a649cdf73d8b89ea445991ec906d648fb2957a9fa1dd72f212264c92568b1fea9cfc325f7394ecda10f534757a4fc7d8fba9ce49796e2ed1610e572dcbba988b1931f116bbabcf42cd2f849397d93d27216e7b734648223cc543d442091e9587110e8f3bd5423cc5408bb3ed7b41288fb0af5305ed54ae1233d84b244bd3f2baddd6474aad8439e121168f2a7397dcf68713)))
(br 105
(k 7 5 12 0x21317276ff03f1f29bd5e126b0630b5329125d91f4313d4489735cae120a8a3e122667f437f8a9a4a5449bcf48762c25f32f132758ff3ae722352f3b4314e21c4821132f5d93922f4135be64e286979cc893b451e5655e5e11f2511a2252e25d0f3daf84befb3da0af61313)
(br 117
(k 7 5 11 0xa5212505162130b10b4588d84c4c9eb91237da727291325e48d2f2abee7e24b1f2be4f66292c4c5f62a10f15a089fa6e4a21c21d6f5f11357d6f6112e227632ceae9fdf67b2f84af44a94f224954588b11711f3b45c844394311f132b84d8ae4397cfdf6495211614f62647974474c21b48f48a1c45a5612c9)
(k 8 5 13 0x4998a0c74325e9384bec678890d22baf892a4e5e31423612bd72c4c2569508316a41c26be9dc85f63b4afbeca899218a89afbe447844add26254b923c4990eb7afc26268b1fe3fe723ec235f642dcabd8a8aa9548eb147d9ca2248f9ca41b18a72268945a9642c706f2d62a25c9e9434bcae1217afb9f88ea5c41a3a1066984ad41068b1ddce2874d2868385a947d93d26e95dbc4bc7e12b99091713d84d4c11f3784a4297becd6257090732c7154fe8623d272f21222c1a517095ac852a4e45c8b714c4367e572090d174761db1d14a4abe43b63a226833f259cb2112f4b895256c5b494750c4968769b79415542d64a712832111212a695ada45056a57d7a4b9fc2626bb109a1917286314aaf91f253b1e463b4a3c5c4bb94628a592be4a0a3ea185eb14a08f91f271b4a0d7616a54eab4139c262727))))
(br 76
(k 8 5 12 0xcb1304491e0eb133b84f47cdaff5ab4c2262624e3109338c252a4e441c4d22c70f963832c243290d93a7a3b90d44c4d92af106506361d68da0c75a36b32788db1c41b14c20e76286d6487fcfeba61276869414a91d5a8e716a73c34f962ce6268b0c57d9a63ec84c2ceb10962b4c5990bb19a66b97847b3d62162cf14a3aceec918e16b099eacc1164f2125f3888d1c6564b67ac50d24264e4fc8fc9c45c24859cf2d62893b15928989a5c328b5698c52621b612b58d8409231b16ad3192127391cf27629765e22493a730d1126d16f44909938a0bfda6b5143287534be125be5a11697be5a62048fa2e3631c72a064ec589845cc4919178dc9c968ff424be4b51693b1411343859131246d0db098db249eaa217e5a227311132870b98a2c14f4395893d4e2644e5f0964b1d2a73)
(br 91
(k 7 5 10 0x9b0a52161ce128943bac42d725a94a5985c91a59c6c8dcfd0e18b1b09e15e7f5d28e31526434c546ce6268b2125289fc8c9193ca5908bd2ba7cce4ab92b848bdae8eb0aa8b9ca4ca523645d0938a3626af08f5a845cf68952917112030af4e73d46c244249eb151b2b3588f2128d22427b0946896c2d1711a4fe5b0944b142797a4248495502b511744844a5357037a8245d5d132d85a9626bb)
(br 71
(br 105
(k 6 5 9 0x11b44c112b59792523ab589af48da262432744897c6c4896a2bb2f25f2d44c4d7b0914329642212bd0819e897c2512c589be44b98a1729184916224456872f12fa193989d1d6aff)
(br 93
(k 7 5 13 0x2e4b516a629123ecb527ebd979745787b9eac42053d10b8aa456223a48a16b18ca0c5e8b9908614a87112a6158a4c4887511b86a44815e82e9d57217241a056a16b091095ac867a1027512a40af4069c289590abeba1d5177290b1f3392aac4408b14bd0942c46b53ba321d4b50da4251727be48b96a2d63a4f43acb61248af51313)
(k 8 5 13 0x13921895849092135d85b24859d629c3ad0238ad47d9d63146297642891d64be1653a18b9212c51925cb3c849fe426be424ff2d86b0d6890da770b93694c5c9622056a5b67cfc12b0964bae2697039d132117217339bda4c17a83b1c5df62c509192868c99ea328311758a1217ab124309a195e361b47ccf43ecc50b1909d4a676ae4869092442b92a771da4b612892d8e2bd07a26a4364e8c9d4868da65488fb528f9272fb44b2486828ae44491d38af4d6b589abc5284bad43eca642d2ea5a18a5173432788db242368693d92834a85742d43089318ba4ba9451cae9514a12a579e897216a193d12c5057ae91b7fae6268b)))
(br 69
(k 7 5 9 0x2e4698892ce162ccfb2ea94698d35c8b9488b92cc7fb4d4a8712e62852c8462c6d76484ff0a77fc6c9695590c2c326562246490616c53984e5931b59a548d95f34d1214a890899c8a3bedd695648bb2af0946c23636ff5c9092e41cf1b9ea5439e3646c7dcb4bb52a258b13)
(br 93
(k 7 5 10 0x5c8b962a04204a79091385a9425f0d1b4ea4645291558c2d06910f98488d9a66b978f91f32714a8dbb4ada7a3165f09898f93b5628d1a6a693912d86cec3785ec24be91212699ae5e1f269a96421f2a5122295f31713d46c2626890d20ba85d4c46d13135e90b2124363646d2d85d4c39881849594861617d0c849438d90b96c4dda2568d98a73081398979cea27cd0d4e95)
(br 75
(k 6 5 9 0x49ceb1d63ad0e424fb21264bad2a7312a12d11b0962b1df62bea732453a16b975d0c39873c7c5cb3e4e424c910985ae5d7130439d88ac25724941f271a1c258ad3)
(k 8 5 14 0x1a63ed0e0c30962a343ec20a4f0964a5421d1208984b151a2f438a176f216918538ea411c6ab2d2de42c91a9c9ebeced948a725afb07564c26ab434a9cca7853438b31f684a54b92f8b90e544889649731323e4246f2b897c2592959384d84ace61a46d2d7d84a8e544c4e1244c39d7c17df67125a44e4b0bab8589864ebd24a2df1b7d89b11339a5612c9758952863b52b0b12d76a16b78aad0e368728624f25aaa7a3ecaac252ac9085bb49521a3693a958e2cc2f88f97eae9386f12586ac536294e544af40e7093aae5a6910a5314c91551229452b25223acc90e5448fb10946c8496d12424e24f62876a12225f64f5ca348c87296c7144861225920898482993e4e755ca46263147692318ed33087719216686337da964208664a6c5c8b620d92911157d8fb5ca3562af)))))))))
(br 125
(br 81
(br 98
(br 124
(k 7 5 9 0x29b5925e1d66e950ca1967a1121d52a61579552bc44a6b3997a944fe5610a4de46759089ba164a4945da6e7fcac958ee56cbb9fcbe7b0927e9d822506bb0aa8527b37af8c949492d6452ce65e564398a6954a68e35927cadff33)
(k 8 5 12 0xc315f59139aca64aca5e7fa140c28aabe761ec3dced0d64a2c19cba1d6b20eb59448410e264954ee0224b33f64d0414a774ee7ec320a5649e564acd54ee2ec649048d933949de9f2f9090917590cfd1b0755d838d668e5643267b099793c1acaa8a88d0ab2f38abc3986b4cd2e10a64a24499c4eeff95a5428295234469c55e2641dd2a51d334110d3295e8d9f8952564aa6a8909996a3646c1ac9e71959ec8a93352a128d7fb1c1ae6e234990999686b42656ff6389927245612144aa890a248612851354341ba3884a1464c54ae7120a750774a8c913c8492d7fa5d154491a6b9f848515435125512b0906b4a88d11b3d0ee959592d25b2f868b99abfe669f))
(k 8 5 15 0x15d1399fa544087fccd7225ebb0499cd152f93f4cd3ec94acac39d3e5884ae9a550bb0922c5ca7d6b21083429259992b24a6558be41dcce4dc8a92b9c91545d7d3e51c2668f1b09f5cccdfe48427d7290ccc4a890a55315dc6e5e31c952d4b9176a512a25662184c70ff9cbe54a771922258e5c8b94845cc162a4153113d767516a48899a5cbb5290d5ca067e4e46392f7ca443e6668a9d4998b6cceba27e46cf64ad4f2575d2ba44559c87b27e2a950c3408bb13e75cc4eab10af0559f95f154f8ff266266ff8aa7d16b90bb999150955dc6e6221a1ad3e815cad4e3351762edf22048da258e1942abe5628d))
(br 69
(br 98
(k 7 5 10 0x6f1129f0ae15e0a8b8e64b48bce4969179ccf626af04495d5f1b1251cd2d0f933cccde4f838c4c4b9749692d30a54998f989905ac8f98493c9f9fa64a19337385ec6c5cc86a61158bd0c34a8f33ac92511b2baab2117b478488922e468832b844be4d33d898f912a73177171ec3e6661930b08139906671ee434f3793d216998f642cafccc4ba1c853e85)
(br 70
(k 5 5 6 0x42b1c8990e2bcf6bd0bd3a8ca15c7f95e7b828ff1cc2b94d0eb9)
(k 8 5 12 0x4a836cfc9f9cb24449d612ab551c63972ff8d9ec4b8a59088aa7e0a12ebd22a26482a449ec9328999d64f04febabd3249f1313f2b83a93d9246d7b0544915095278958ab249f92e46cafd062abd9ea3c19e733d8bd2e48d99e7b9088d9ec9f0733daf419e733dae60a1725dd7c649f33f1262e52e0755c96a8fae8f95dd86264fc5c99211ebd3d9337cc4c8a8857c899a153e33c49d4d7217a2bd9e7b26653d2b67a7d6b2112b4f89f0cf19f153aabd722bc9f5ec143e4be10abd479052d59e13c7c8f65f448cf19e47b24679ec90be69e0c6cf3245ebe4679ee5695a19c44546498e5050b330c64548f5d98f594a88931c7c98f091727c935324857f844be43fc95a8901a3c351f338992b15799aec5e8bd2e9ce2f54a2e48aaf410d7a5c9c51e1726f1728f5dd3e430b)))
(br 99
(k 8 5 13 0x27c51e6a46c5c25b6346e8e1c51746caf4f09b0ff4dc152230d0b22a3fe36910ffa1a46859cd2ac912e42c7125c0e21c65b2b7f9cd2a2bc918389ce57094681d6ab2112b859cd12c51223fd2e16f30abe4211aaf8da94399fe46cff9e9230e6ff3b9330e636873247058a9a51a12f2113f90a273325a39bfd120df332664a91aaf1121dd1a235233908d9fa5d4acb18a8d82252f0b9688d5794326a41ce4225fe979f9351b436c260a27b330db391290e3094b5fe44ca1943a9c2592734aa64418ff62841a5686254b1a7c53cfe4208d3bbfc52925899449f89f9093f1fe734ad0e6603da558a6f10e4a9132169599bfcce4fc9c8a731453b0c544d643a367e4143daa2c395bfe3685)
(br 87
(k 8 5 12 0xb112e448734c9dc39839d6ea6162cb4be669f1224551ebd0d25e92923c8baa625277999cc5ea4e9e95a5432c47ad43992717a7a562427b1128312a734f897a248aad44789f4491346d15489ed7b4325a4892b50cf62649f64839dbcab92e50edf2f09e4344bc9e891153aac6662c5268f5ea6c0e6389dd2a295171214162a9f09525c4a9ce82f94482788bc4d4a184ee4fa24f6c50ee3e42562e8a848be666b1659721dca0be47c9ed8a2c4122718d95c1556225c774a9058484ad3c898d82aac4898aa3d7a8d)
(br 93
(k 7 5 11 0x424113334b98c1ac879e81c6129744cfc4867e8dcac4ce1630d6d10e92c258a772665c81de12f92662a88aa2612bd629bc45d2b4a85d0ce9585b3c2b8962c52630c61ad4bd09f43448122bd999d44be422672184a04892125e87ca5ab12a8bd44d4c254da1541765eb50eab12986d2c526778595145c9987c954c2b122a19c14ceb1b988414ce36a04aa53c8984af51a8f)
(br 75
(br 159
(k 8 5 10 0xcec30b1494808917ca157b3313210abd21ab999a3461972226755e84aad596122bd112b932cda1c5322c452af42357ab9264cb99cd4468b16789b18c1c4a6214c6cfb19212e4589f22f51342bfc5e8aca6e4213eb52e4e32f9983aac444a7d33431097c9094f90d0774a94a1b503212420ee5f528929d612f96593712b4d1023a897a04cf2129e2434f5eae430d4f455255e8ff10e4f5fe21c4cc965e4f7c8990c7434fc250ac5)
(k 8 5 13 0x9f12b2b095a7821a56564b53186c2d3511e0693ba3e5ab125e4be1625f0b86b2c5888d3393eb9136204a610da382d4eb2d97dccc62344268e2965e633b8405372f05649e892c53685cb42d6a285c26a614d1313e7f9514365e632423e5fe14c8690d9098e5e9b09f456128d42af421252c85f23e44f656857f90d1728517a38a435112a5ecb43e6a7099785ca24948e6264c7094fb144f821e132f25e4cc4ce5f4384a157aeb))
(k 8 5 12 0x256953144ace439d674ac548a8a1c5d2a2823fe6b155ea44978bd16d11a915ea6c7fb167a5b47fa344fd0e26e42c3a6862a0426e825565ebd3a8c53242658b2b18a235730d13f9188d7f8a7c8c2194ec397af6a2851364353218a5f09cd0e2e2667195bfc90a6acf4a85c8b946c5c4f5964d86792ba19c49b64a542575197af52231433e9a29e2e811216792b64890b253619d2143443666808fc50eaa59e9aff62a5429b2b235fe2b6a899d13153808909dd2b33d54898c564a0a48553aadbe5ebd429cc1cc8d8b882a253e26a39a7d924bc246632783193e1213e4f8ad1c18e128b90939dbd7a1334f8874c4aac8443d7e5e9b2a648443cfe5e25f3f113094fd0c0719793e86b913e2129f12f4389fa1cfc2793e4ac8536c94281124f47c4c0aab14f8a50e36f97821e7f2f21209993d372f27e7f4342af56aeb)))))))
(br 117
(br 132
(k 8 5 13 0x4f5ba141cc9f1135b94f85966853a8b741442ea682c9503211416984f60a2cd0542c4d6f1722e575174c88523e4dc85174ab2408f5baedca44c1ed033d08189ade2eb511210591c953e49489a3489c857e10e8d4863e48c89a0a8d9f839a344151b4108d9ec7c3b92144d124d9d4b493d2e5a64cd3f42d372597869c5c50d2a4dcbc91afc0c63090f5329d361372f2fe17251a6494d390c7c4968e72aa61d48ba25a621d53262e522e4bd0f0546c4cf64bc5dc8c5dc4c4989791d9fc8c27ebf30cc536851361857e0813bc16268d10a46a256ebd)
(br 130
(br 139
(k 7 5 10 0x5bcfc53e7f271762eeb73508d5c84fcd44d5225cd3e8f3917a5d9661672f5b89909f9ea15a62f4a512f59adcd39089f1928f13e2f522d393c949aa8216e9326a0f6895bd1c4bda73d9c85f34c699332f1615ca7a2e4bbad8c92ee4e8f05dd6e5e1727114a8746ade7f130bb52822ede916484fa44d313eaf163a7a2c855c89f3964e2e4c90715c88b64a3c4294ab7087326a62356e2dcb9122c942cf67f19)
(k 8 5 13 0x42cfce50852bc45a457a1ca9997c044fd0a172a71722cea79dbb441ab7470915e8b75cd3e730d0e54d485a3872a665e4bc42acc0bf9ac6e8e8b0bf5768e21abf8d8e597a6672273411a62ee8325059d066a4645c9c64b5317a10ab34ccbe7f131da92886bb525578a7435254f89ea151516f21a78999785d93ebd172235762f50aed0bd27d0aa71ca999fc8c5d8b3528bb8c8b38989fc4c4884bd1cbb2dc2ee72855e85187141cfd730d76848966555da2cda6b910aa5097408a99bc97b4d2226c831da670ee308614db4d0abd9285c8d3a9a3c5d96e20c5ca3d0b3f10ab310a9f538b34bc59afc36889a4444d233f59b253327))
(k 8 5 13 0xb1116bf17e2c5a612a1bc8f5aac6362e48f17a9508f5aac42aa4e42916bf99c34226852a85da556223ca7c951f52c844351d4093f2648b1738ea0440b956e24e7b2dd4a132950bf47d1613e992ba8b9facd9226c42c9789847c9e89438814c52ab517e50e36283398984aa350ba78a5454246730d8fa2c49ca9c8d2aa727e266a52c2b50b5979cc24d5e13e7e8b4480bf1d5a9173f13511da1a6d6b2f439335fadc89872c8d3e2273311399b948b5f91b42c8aafe9e4cd398f85047b37c4c13ee537afe4e27ab724f55266e5978b729d1b47ca193e952be5a84f45c4c91916bf27a564a1861b0d545bcf56b2f9fa157b01)))
(br 115
(br 141
(k 7 5 12 0xa19769527b1723e90c2c2ee8627b5319f4395847a7e4c99d170a358861a14a35c8694c9de1a21aa1c5c39a644ca8c489465b88920d76a5728af26428d76a522e5396357b152a15e479a44e61b1312a2fd0d1771734db45b90a47cc511757a36c639626a545c144885f89933b150a22461a3442b1450d1a4d97e27e8562cc42245ba2e720a74cce6c542cadcaff)
(k 8 5 13 0x287214044b884a5e8629546f904d6de8f45847a2df31713f4693545858cd4c57cbfc0a34696e0aaa3282b7a9a945352ac57c845c0462be62ebb22a17ebb2be4e287210bb5ba2b3f17630c39a66c7278f92d2862bd8b3318a5897f270bf6196216f330b7b1c9ea71f7c87cd8c7122c4a917337fcac729f20bf72c145fbe6a63952124d16112c518a3161b2d18b2110982849642c57cd5d5e2dca1c5c3142fe7a8b8b88d4bcbf25ac572c04314ce11a8b72bfc2449a9c44bb0d625bc468894798495a5c5b95f5791e8b62be66645c19e84ae522264c54b8b9518bf17e62a555f050b361872a5c4ac5d8a4343b912e550472cc4a55ac04a188f1c4a3618af5f94a1ca9911a44892d4d4130abc35a569762be64f1304abfe5690844dcac52fd1616a4bc34bf18a19c3956ac54a85d18b134bc064e394bf0b95fbb5770b))
(br 124
(br 133
(br 147
(k 7 5 12 0x283251a634d1ec52626464aa523e47d2523e895e825e6b1f12e69c954b21023d12a59a84ccd6a625c912dcb28cf1ce4a852ba62a64328a53ba3c528559aa268313033cda9729e32459cb536919288992ecf4c861cb44cb9430ceebb47ac42f612768c921b13428c53b489c246490d89a145e86344d864245b3ba3d2e17ced21a9799e851868f5da544c92531576bf)
(k 8 5 13 0x1433a8c3a6904bd11eb106d30cb1ac8d2952564965e2544d5124aa2c9ad4e3ea514a214bd19622ccb21512a58fb1c256a592b4c9b8abd55312424957f434bcf6224bf4c92f23c95a6e891259bb15a64944ad134f24b2f16fa1858e832b4c69e92b15770912f4493710e8b2629752897588bf212bd2649789b4ba958e425255dcb423d0a8690d10b592565665a974a85855992a5d620b795c4c0ee8f4bac5fe26a9088f5da545451e54c2a9dd76b1a78a885da96c3351514b8a55d89996c04a7c344f897af936a1847ac4bba7c965f33))
(br 127
(k 8 5 12 0x113286588c3898cb424316260d6c595b0d4644d173f13296a7630c991172651b3989b1c1dc8989a2e4dc44c4d3226c97a26724c44f58b2f8484594658a4c2f4b149cee5ad32566489513d8a3146498a18a3c13d8a999f85bb240aa959fb141ca890e51c6a32b62a6546324a18aea82a39aa241ca893989aa253db193538b158e28623cb7afaf45bb251625a9510a63a6c3894612b4326c8f1393b93944a8d4b352124793f8982ac7c8f0b79563e890713992e4751e47cee8551b158631411f394892e09924d349f96c8bcdd0b3d26e5b8915e8a084296f5d8ba951211e8509e9762c4c408b74dd121c49ec745d6f64dc2266f814287121489b793d8aa32c5a733)
(br 147
(k 8 5 12 0x10d21a8f02aa8c308c61775d869d51eb1098c5d355884ce73174d58a8d0c347847cd592958b323c638c73ab24bd5fa444795d203399a88f25c9f8612051e53b088d2ce5628cb312e324b60c2c951a3ceea511e1b59e5f93706f69acd4a10a8123e4097ec762a64578bf2d8e22cb3f17f398684cabd53132264ce6d0af3788f0a59ca8d86559aa5415e394b6a5ae88b8c3acb161a2833327ec31531b4d2c5132264c351863976e580a966a89)
(br 153
(br 175
(k 8 5 12 0x143146cb1462f5162948b504ee11acb9ed744788f648cb698af122117354ab24e22f51a4f51f62a5c5298a2545bd8c36a56629c6cabb1925f58a26eb716ec92fac518a5d99e47b2820d452b262a8af61a85099389762549aa35960cf38a449aa5592234b75e88b12b3d4ad8a7310625499398ae9ac5ea4435a15a61c51f4b92f12ec508b86190a96c2b711762a3c4ad35629c5760bf4313752adc26b4338a55162dc3baec5293527a47a1516c912b4a88547cc611e8545b154689)
(k 8 5 11 0xbd45c7c4ccbc324a597adc9f9ca506ca2948d9e95908b5bd944bd4a46d0513430852451e24497904e5449252cd6213d9b86596e5e8f1179f8378b73d97845ebb61a088bcf66e8952b4c22ccfb5831d23519d8bb57418e8933ee73b9f8d35449ea445cd22c90d34b95bb9859b2c51aec6588969b1e82a597cd48fa765b93997897ce447e3b518689dc7c45d6e6a45e562765bc7c47eb317117ac93f64cbc56e2e4d440c858f4122f379e8b715b9ec5c9c86f23eb634d1daccbc56e2e45c8bc858e9ad0447eb28bcdd12c5))
(br 132
(k 7 5 11 0x25442943728890972265e8525e8f6984be7ad34956ebd2822be7515f2b073b7afe6e2344c5235dafc48d1b2b9f85fa664a23c23cd2bb25c2bd9625a541ec2d87b30aec47a5d1216fa9c7c3d9b4e68d11622d2e9ba6458d760e644cbc44a3da61044cd9457d7a5f66e899fa167ac5)
(k 8 5 12 0x5bcb30d352d7434e565be3a112d361cdc25e8969c5c658c532ca62ed5f10ad318b258b8a3146a511ed312b4a847aec9728d12c56187711a62a8c479123bb4c5866a5898b630a3629a68bcdd333f0824d4214aa9a9d5165bcabc7c22c858ea6b3f61a2e1a68b1869ea3ac511ee523a6388b08f4595447c767e855e89712e6d22e755888b09fd4d16176bd618bd9eb149f828cab3f61cd52a32c112a38fb1c61a733f12a0de95a54c225cbb408a311e57c5c4788fd054645d5f3911757946bb44b1445e725193522e45ea7395784d4d33f22f630899fd8576b712e8b8adce4bb9fb4d4b21))))))
(br 118
(br 133
(k 8 5 15 0x96a629724e24b274f82465a9747ac49685da3e4f1326ebf0cb9991f11f69acc0da7b4b8cb69a7d622865baf4bb5f86714acb0675fa2c999862d59644cc332ce72717ebb4acac9897251c19d2e45d7d1e136a799d2a23cd308faf8619768fa799d621728f1722ee6e8b5f81372b589672564dd352a670bdaf82be6d9288ea3d6a675892b4a82aa34955fd4415147d7d7a27d62d3938bd0a7aed2a23d315aac6370d0086cceea5531a157e12d65a3e9552b1c53515428a093339a16da2048f23e95a16121542fc38a3d76955884bb2c5d8bb86d3caea4e53c69d7c8ecce1a8f0f64ce1a9f0d39d8d325e9a34eba576831f5a892b1ccb15d4592e34e4e92a3c4a8bb92d3c6991b45827a158e4bc7d4b21)
(k 7 5 9 0x47a448534c958954ee7e670e254e7f4304193f3bae61a10a4fcaf414a82fe535507194d642bcbfa99239fd4495953398b72142dd7513415ec9c2de0a2dd661a6b30d344c8434d664f62e8115593a556a54c39d742fcb67b20a5a9128f186224f62251ed30752be8516b5344add7b09))
(br 127
(br 105
(k 8 5 14 0x4cd5c9fa675107b4688d4084bcdd3361146772625a91b22733528b52273325ec54081485d4baf52244c62a5d322869982f9fb0d09264212979baf498ad49a84f26e99a04996296b61328692670d237311314e56b133ba3c5a91b8285ac6c39a65629b1054796a4b497946b5868b8d751708b23ca3aeccc39c6ca188b4c8a1a64e6116c30d208f9993d4ab52f4638c309f0b5aa66ba1330b4bcb414ab5998c325eb54cce6262724e485a665b1311599a8c2653e84cbe6e89)
(br 141
(k 8 5 12 0x2fcc7087528d2b70a6a14d2c542c12a6339a66a6841a66b79cd6c9ca5e4e5062fd392e32f6189931547550c5968c51333951a0b4306397a8d5f82358a8f4a85f9655352a8525ea512ab53489ab0c4bd1ebd48827afca311e48a6d633114641533266a39c8a1af4aab150a2d445a64a30bdaa8a7a1a34b713250d2d4a8429dd46c5b1853d3c4a8a399859d124db0d333920a5e8bf16ea362a169b2b1865e8730a344ce56a51c22e72c3267434689516a73186aaa158b13)
(k 8 5 11 0x10b2f08d5fa2c2c51a234851159ba258aa3137a8a662647b20b4d6388927e1133f358b199a3427a66c551cac619394c8c317e8f13961a8e6631c61a3c61a8e7e2fc2254ac7099638a311d4d5466b61cfc2152b61827af516264518993bd8d8f334684cb1c5188d26f1d42ccc45d0a30d4630d2f3f62c4c3984491f5d21447af6264244ad0c4bc52c4e668526a4b51225b2b214a54a8a88739aa24ae8a8a266b730e62252f2d89a658f0b)))
(k 8 5 10 0x31c9fa73170bb8b823e2e632627b5ab3c9f91624445afd1a4ce5e0895a98b2f15e8d478988409126352ad4a18a522673173daf44798a63947698b7cde5a4dd311439baec678bf9ba8f398d84a924b312ecb19e991a65da3e4e28cb32fc2ee2e9ba3e66c30d323e2630ca0aee5e23c96a832f8d89f0ee5da3c4b416b5d45d1d1f131433990a53c9531d772f99853d4b352832d28250533b09ac4491e4cc2254a14a89aab3c52a3e6b1316a0ee8f6185565e7323c1950226d4acfa0a564f0b))))))))
(br 98
(br 123
(br 145
(br 66
(br 158
(k 8 5 13 0x1942fe27210658e91d9082629928aa5dec91de4cd0fa98730a9a8c7c9c952efb5853a3487b0c4fd2e1841cca31d14eb94693f17e2e67e77a34a76b0c69f9532f17e4b8fb778414749fd654e7b328538b98cd4c54bbe36bd07b0f6595e89713930a9d1a24257e8b1d2664ce639328897d1430d4144d444dd86262a746ce453a5e0616154f398f85ae3ec323ea79f996b226eb59bc1be3ec30a3205866526552f9)
(k 8 5 15 0x2a4ef28a50484a8a9b7c8a9173019faf42fe2627c2fe26c32a20e69bacc957a234708929ecdebd2b25f88790f8dd5662c3a6b94516d6106773d822506e54653e8790f3e63e44c53c9e7e49c90a64a777872cc43e63e9b09f13e6f29d7a27ec313fb3d05cb191d84be6292b9498a122629b53931424c344be49fa3e14e6192af6b25044c953a08f9accfc46cc74093f59c4b9bc5564ea75e89b7cd460224a39533989dc6193f190b290a6c40531494ee4850f4dbe45a8770de38a7d86895483993e37af44c832b0d520ee530867b5ecfc3784c66e6561b944cc857f1d))
(br 81
(k 7 5 11 0x3bce518695090cf58e8fa64729213957e31e5a8907dc158ea518621d4a0ee654c869cf4a0a029946be47c8b577c9c225ca7c8990ef1d8f9053945048fcf51af94f8164ee7b11d4cbe5de97043cfe4a4952110ec99e8871259fd849fb265a264f90ea3e4e2870710ca1de7f1f61a263aa9)
(k 8 5 13 0xfb12aa713d12a73539b47c92d29477a35f6af202899138484a936e55ac9c3bd4e0fb96af492a7a09f3f3be5a202899df2d2433da99b4c24f4178f927a6c71468618c3969c52a26c44d532274561921242fb829454fe4abd0c3729450db3f92d3447d8654ce58c88ca4b454dc747c89bac830a42a7226f90b6ef32cf502971018e8e5969011cb2d398811de93877cc49fa36a541cb42d60240428c9438951485f23d41c7409ea59891b419033d5482a67e27e3e531ca891ca44d132d25e4c5251527cc7cee44d3144c74809ca8d0c97781e9ee4228a8f9948d7ccf52e99)))
(br 124
(br 137
(br 158
(k 8 5 12 0x8f1ed164dd8e8905123e6e54831d13374c95431cc3448478a941cdd323d12a325525144c952552566f0d12a12e8947af452897408aca5ca94486527f5f0e6aaa54d33d84fd2ea726684cdd1e6d2fa1873faa851916892626d42419d1623ebd84d7d9227220c61a26b20e6bd84c7c2a757449530c6266f222c8267af9bc62d912fa999fbfc8488b1ff3f53a3e6e1534b91e5104ba263f59a0a144ec4c93f77d7da611252ccc216a70928a57e6625c611065953c766e13b45951a9a5e828d)
(k 7 5 11 0x63a344289fa3f379c837d7cc398c34779390a564a8e3e23c54e6e970ce47a2cde13b61d5428b5f9b87fcfc28affafcdd1b7d42c742f6be435a654c4cb1c566a264c34254de212971f91ebd0c7a289731d328d11a2648fa8c8f868a2dad5311b59272a28ff30eb37d8edce6e49c6594697616828911e0f6a3449394c80fd33378688f5e87150439c24426624c473afa2d1abf))
(br 133
(k 6 5 8 0x14f34c39c9d1b3109b288d31524de668f28223d3630d41a7a157b2526632cc3495a64cc55e9e22d1a11a9b65e049288929ea9cc4468a78fcde2b99a3e6f0d)
(br 153
(k 8 5 13 0x12eff04b946d69f0678ec3d4114f209064d9574485ac7f1f131bdbfcca2248ecf59229e67878566d6bda0a1421c9f8f89713e897fa82a31162a31d1372f42893d14afd9c4688f23a775492fafd6ce24f54e4e411f3942cf447a6c4fc9e6e1475f0aa56c77594414290f06f339475f9cc766257c27ebf352a212e8da2823d373742c760209b42d7c4cda64ad30974049883d4ba94648ca892629b88f649013281bd1e5569aa63a14e9513647b4c4d9321c53154cde1a1a72532454a630d0a9294ca14a98aa5933d36865504a08b24354157869c3429d4b3163ce43b93d9789ed053f8fa5d1acb)
(k 7 5 9 0x5045788ecdd414955283097a093d92a8c5e93da8aa65466e4f68213e8519c3589f42a8d419389709722e3a9923a2df1d98a161ec31124693113197a149b8c398a6e3a30e1a28229e630f0a8a5c21d1a855384dd1b7ba0cbe7a5053d2424feb69b2822a5414dc9e4ad3))))
(br 159
(br 137
(k 8 5 12 0x8f0c3868c796a3451a3e28c9cb1e5aa523e23c9bccc5ed050a3bd2d2947f97a87468a393c42bfd869712e3d87ba98852f4a0aa5fe12ebd2a413372a34da8547c6411e81458c71f7479c8439ac8f464439655211a57c9533a143fcce4c947659253fd1e814b85ed4c22d864dcb908b61a1d1a6512e04f61a54c743b2c929fe2d48b25b09a9a3cda3ec28df6ef07d94a494baf47791e8b147b188b17b63a98a71df5f14f19b7cd4908ef1fe8511697af92196a64f73d282256762d84f58646a55462f48cad224abd7dd1c154672550b5f45afc1ec8f49d6a254c70e561ce44ac9d463ec518a31865b3dafc5aa122f6828f4283acb4478a343a342f6822f6671d0a67fb0d2e3ec5a92da0bfc4b90ec3548619338ed1c6387b2fcc79088f3688e94c7b23d7b910a615d464344f3d9651689)
(br 125
(k 8 5 12 0x13d51d7c459465ecbc27a18f5914a834cd4d1604fa261b3b25b3751ce42549e2129f0bae12953227cbd9980f6874fc154624a7716a81089369028712a5e92586c844f88958525869c444cdc5ec3d869714a9a887a784390eb225e658690f26f4f25f599e843c459954b3d6497aa92aa584a9d557a2d61a2f43d8618c95e99e1205ec261ec3abd4e7a2a4e114eaf8b9868a79ecce3213f332f44ed2e5483ba5d32c392828b3314e3d952c39aaf45c832d16660cb3928b6128b2561c34538655657a0cac3438ef1df4564cf65e85)
(k 8 5 13 0xa0aa40da44ad5060895aa5546c9086a2592538388ca4d92f3691249c4da5d4f0db583da6c51c7d31a0921152bd13210a615ea6e4ad31465f92d5641eca996d865e1531d43454c3e621ec9b1365fc9e4a29ca95648696c4397e8b12e43b2c8690e21c434ae953d827e0a870f65738a8e3ec321a38931107193b8ff14f92c3cda0e25169833946a0d6c2f4ce9b202908618f48e85161a161a22cac9722328f80a157ad327a0ee5453740b0e1acb019d37195e8674648cd848ca6e1a43597934b88690f9b91d80a3c1f94144ad438a02991354588b42af421cda4c436c04ee21c853586d194e2c90690d3351c51e1b506cb05d4a833b2d0225b3121ce219c832624f4c98ca5a775281f9dc3b8a5358778fa8c3bb2d122e44f8cf3709ecb36b0d5333)))
(br 152
(br 134
(k 7 5 11 0x69ad5131a634e1612f3b89cb427c23e8f2d8595b0c7afceda73305794e66a790b3a84396a8f11e713687309f4b96a53cec44cf629e768b4a8711d43ba2c3992789875969ed321bc2d467272269710b1be667344b248c94d0774fd6d464ecf610b1912a53d19428956484dcdc54cc319469193de049a2329bc6c22e377f28aa3a66ff1339b8f6bf26e46e332f318a2d9ca39474588ba9afe26c3)
(k 8 5 12 0x4cc9504bd1b4512f46c9e162d4a716aa0d4c11b5561afe360f685216516276f6395504f9b56a1dca526e6d6189b9b4e71b1374eda65341751236c6c46e9aab91b45ced870f54cd44b4da22c42ad636496261414be373d025541969ce161cc42ad4a78dd4c9aa82d306d9689511ba0aa4a38b50f6a7a99b67b1364bbc25e8f459275a89523a638d28d17e89898a9152b508346a9c26a895aa67137f832ca0a5a7b34a54a91368789b4ba3a658ff226bf3d821d368534a344663a23446a5a955189522c96cecf61ed964b55322cff89a2586e5))
(br 166
(br 153
(k 7 5 12 0x23e2998c8f1864d90b479521467723e5323e4d4fcd4969418f9f7211f6358a610a6491ad33ecee2353623e774747f9047d8a64da1430e3e34dfea33189e9373747c3427b396381b586c923461cb66a25c54c94a0c7e42a50535e84597b4190861c3cd3152a59a8bd25b3509f9ec85f625c47d2e39a8c3a9065aa14216fa378ff5a9a6a91f6418c310a991fea39bafc42d1b16a379362b9ba3e1a89)
(br 125
(k 7 5 10 0x45c6c4f4ba28d8ea5146146486a65d45a2454d8e6d0a7d14c38d8a2d4d124f02fe6b4713e57d4e364b4a38aaa2ea71b18628cbd96cdd127314190a8e5b461a1b390ad9357e77cd63643461cdca997f3526a5cc64aa88321a639dc85128509f618cba38c314f61c861e27ac31de5ecb66e97)
(br 133
(k 6 5 8 0x2a52da9a245a91b3191e53c61c9d2e4dcc369c345a8b9aba9e19735a3861a944590d5aa3e6f1910a32c8c9ece60e247d1c42885548e28b69890a1ecb10f90a958725)
(k 8 5 13 0xdab5578af9c8ff54a0c4751247d2ea304b9c4f61ee8221e8f9e8ff27c53b1d36077de6a6b527a0cb37d4c2a67b218fd0512d321a2254621a7b5f8971174f8788b20a9703f4b870a5d3e45cd4cb069c35124348d0d34fa5ce2a32428685ed06a6554972824497f39459ee3ec30735184fb2490d050a5044859254a8c17b3da78bda0a1a29eb98cd4d161fe8523aa95a8a0aab210854f9521a6ab350cb9ac648297b0d6188b48457946c71472708ebfd3226c9a9198f9dd86a95294f07396af4a089996b949c84fa9d7a3fe6b1912718739a78c329e330d04c9275aa7ec621b1921a8b6182694c4f6aa0d283a0a145ae1a5ec9ea71f08519299a9bbcf71b))))
(br 173
(br 68
(br 134
(k 7 5 11 0x4146991b82ad444e7213ea39b8a382b0c216361ec90af65efb105619f60974cb0c25ccafb18651c147e1871f4683c25cbd898c916b0b06f318a32153ec39b86f24e46ad427e6ec369827f028517a977d944458b58592f27c4fa8d862e49f146c32d5a627cb528df6a922644d16ab8699929f172778d34f98c57c4d4617a8b30c5e91b5906f89c9cf616a45cd45aa1699a263f28a4da351f2d)
(k 8 5 12 0x4dc9d93b939ed2106d2736bb68bd146a95285e97ec3052b0d7b1baacd4254e64dd0a146a99a87506f54a946d042a54f6bd14542909658bf15e833d8a34cebe15ecb0c652a0e773d90bec30d419d8bd11ea99692d7284794642cec51ce447aa66a4b43784147cd41534728285479fe4fb388f2a45aabc378953d86f4c9cc9695230dcaa3a9857d412e9331555fb863a1d55f1b65b2125ae50758d93909e733d8970974147af5171316a2f412fa8c2444e136d5e9466a2733726e7328c3d839af683138e83ecb53194669cdcafa122837d06f47af6f31396896c4d090e63dbec96a2625c399eca37db847d89f2d6360eefb39896d05a608f5f16a1edf6512832d89b267aef))
(br 82
(k 8 5 13 0x11312d53cca30cee06f89b267a7b22644e3e42e5e29d1644d5e29c8994e5153945a051e1a630c36b25060c921e6701494ee3f0279bd363b8775196553351a6899411a7051f60caa7b091f4d984f611e6f8e8c344c89abc47a8c4d8d330cda22c4cd16651615654f979ddf623e2697061d3c30e9f253b8594daa65a30d41272506a60da8f29d1605954d04cb1315e6184babcf6fb9ec8411644e427b146871a628df612db79ee26979e90b11e2429711ea99ec4c27aa964b4ca33289712d8da8ceeef)
(k 8 5 15 0x3bcc31ca2561a07192b0c9e3eca745897c2ca37793451a3c1deb525e6d47819d1e5d4c8ef27c65b0c89905409ed2a1a61ee26bd2823fc5193597dbd2ac342cf42a470c76424bd4f484b0cd41f8fb34d13428fb44d027b0a925b5389a3d7a44dca42c2365e4be167344c69869a14813d86f47af5de25b3b53c8fa350b1023ed133bd3285896a2d864107dc2c1ecb28d5e88b23e8761d148598630e9e11687276c369c761a2268715335226a293997847a77378ec343d843bee5e10f2f44dc2ef1327083eedea3c4cf7219e994a0921968c3a78d31a661cb61a53c2089aa34e625ae15190d25a869c4ac925c0aab2161cbdf62be7fa3e4b4fba791f2a4c634d2547cd425f2d9285ecbdf7210b918642905a67d96d5165b0d999dc30ece2f497b0c46a3ca091acb9990d10d9786f65b0e169b)))
(k 8 5 14 0x96c1429e3230c53c6493c7c96becf6bd2268e91d23289cb672116a724f251168f5e8c34949da2630e332d06d92af5533515e12d45a262612d9da2da64b546083a792f3b9131d17b2d5481dd92a928e4eef11e53c43dcacb8c897916c318647d3e1a11ed309b9b8cba7b0e4a4b46593e5190f2258692cdc516d62a6a622dde10f535e85ed65391874586cbdf64b54f23c3853e878d32a632d53aaac2c38f96192cd42f6aa65a5a26c61cb64ae51f64943686d44b25a6ef9d896c6432ebe226a6b08a78ca4b3504aa8c1dd8699a29370a346933458e8c913744bfc648fb39844cde3a42d1d20a64c61a659c7fa6d1a0a74f3fc96abcb3a6e17451367f996235a71d47c36663fc9c8ff96b949dbbc2e9391ff2d7291d4b484db5de0ff9694c3fceaa32a67fa3e1a8915554e3a112e172c662697)))))))
(br 119
(br 81
(br 70
(k 8 5 13 0x690be990932d5a67dc5424e822d59629a97106a57d89724c9faee26063b96b23d872d64499952e7595cb449893729314fe5655c50e5e1265f4acfdf70913227df6214ea1f6611f6144e645c9ebecc2892f90926a4a9123ad063e224449d444a3d771b0892d636212899581ecb522e3695d3c89c265a4fd2d1ec4bc04b5918b89645dc3418843cfc44d1d23434b32d7db842f93212b5dcb51b1129ec24b2434a545adc24da624df63ed1634c24da7179384bcf49ec4c24e5613f2b12b8aa26b612b4dd15449ae7ad30ff127379e821e7f3d97bee12f9)
(br 124
(k 5 5 7 0x891129924a34e12851a64fc990d6d384994919a6928f445e470d)
(k 8 5 14 0x2124f56b1b0898ecac84846e1a551353d9353252cb42665a8e89692d3da661b2312f9e89aa462ec8528c6e1a2564fd1c484f64494b2f96bec728994764646e121773f14f45d1256c99132bb96c6c5ac8e1ab716a0868fad53e2431b4ac90c56824244d612fb21484a649b821cb24c9533f7d9943b91f4f88726e5f34ad42876f98a122876f14d8dd5d638a8d3486cf419e8b50b59fbee1a1749592b50e828923e4d4505531b226974292b26a9887734d0512b5212089a0c86264849bcfe5634c5b87b26a894fcbebb8da663a25f3f03dc549397b4c13da3aa4554eabb9fa2e21c9f45ec627d2fa1becb18a52655258ede4f41ed8f4f12f2f93d47d8d771b0fb9f84cb1e7a1f6a54c431df65acfd1313132176996384c9d4349333f1e91d11e7512a2433f549dd4a1ac5baecf61335107d9649e754bcae5aff)))
(br 137
(br 68
(k 8 5 12 0x45c91af48488db9cd39883fda69924e5b8a2d7da709b6823d1b0910a9fab60e6bb56e17413ed7b35236273571ceff5a815716aee7e56cad921abaee36ffa0c744b91615e4694591c9e2e2bc214af2eeb71b7d87da472115208535d6ccb1b07323e9773c9c25e46215f73f0e724e8d47b4d6b0d057bed9222d2339d6a34e82286adad4548bbadd043d90a22c63a64859fbee362faadcbcbe87b16c8746be410abd5b885ad842d8c4bec6bb7cd04438bd1ec879787b90bee133d16e5490993884a3ca969846d4afb2dc4356a7dcd44796f095790b48d8e17a2d4da6f4247d895256737fa64255fe3fe2e15f9faf6127b109308a52c8da2342d67eff27add763fc6f0df4110b3683aaec978a70b5ec24638a19d48d27a652e55d412f298885a5c64cf45d876b61667f0d2165b9b5172d)
(br 158
(k 8 5 13 0x3ed411a61edf6a515e69c8c7d842ad63a49445becf73f03d8bb34dfea536be425e82324bb3d8fb0539a56a194ba8b17abb08f5e8737cb4d0a25d3228255d6f3112e16f6339be44288543cfd1b091525d8bd10e8d849092956e1a4d312f0911a485c2c74c88d0b6578972b72f45cfc4251a4cb4c48532bb3dcb45d87b7d8b723c3d97663a9c3d88564a6496c342f543a0c26620855abfc6490e23490aedfe1528b97bee7f1b)
(k 8 5 10 0x1097cc9c52884a15f2d32824687dc3454cb532c71f64b5524ec86b1df247484cb41268d7dc367e8b23a2d2852c8bd264909ec69a168f23a425264752d1a6873dae48e88d3fe5a71aa824e7efb24eb523e1a971099889734d391537cc9c7fc6e6a24e49ca0c252e5051b49e633524e9fc957a27e5a93fa0c84469322a54b1b8e837a5d0946c24c424da7346916b712a84a7e3fce1528e72352e8f2ae7f9092128b709ee5b2b)))
(br 158
(br 145
(k 7 5 10 0x28a9cb748420c9964aa44f8f611a991ee5a970f69784866f614fc7b5787b638649393dabc3d864d150a738dbec5292a126fb438fb638a52dc49cfc46a555e2248d1ec40a3a8511a8e86b56cf62348ba259687698a707b578a7699b64234d3f14fa8a7f430a98bb2c4694e2955eb724246a661ef9)
(br 105
(k 7 5 10 0x29c648b58abfc9b864a3c3da6e895ec243fd12294893d8a751cff47851d8f1d4c8a92648939ca087b097408f7419dbfcbb2126a5a8a78b873a72f92128f878974b50f08f87d4e7610f42c241b48a90d1e2626d42ad44090aa78da1c46836a34f6112c929c3085daf5130947854a3c3090f8ba350a1523bbfd3212e851121cc8d4dd4142af48e8732348984885282812248d4784de128d4cbe6566b)
(br 141
(k 8 5 10 0xbb4fc6393e8525a579ecc9042b9e9a11a7b1fe22cf68543873bec57917458995d85aa3c2f5767742a54c74311a2359626552424278b7b1a2454e131f578a9133371fe16a6da6c857614a2ed3f295325d0e73b91e954585d0ba0f65d8ed343085513e6944a54639ad0a83132458c648576176fb121215f6e711a16a8da0899215f6ff036d45fe15efba99ee9a5044cb9c4b429ede5bd05ff4314f96814ebd5bd061353989372c63db9c47d2a5485aa356e3d88716aa08b28142bfe2a73)
(k 8 5 13 0xa9a1ea722e1171787a3490d044996396bfc11f533590f2e86b262226425d4c90f2d426537a99ad0a1f216f63399ad1a2f47ca648f242969ed2b09049be6564ac92a576357858e12ff27f2d28296cec969091532d7fcad8e25cb7d8c25c84be52a24e2f430af548934bcee1ecb1f21bc739f28310620cdea9242a69097c9cd76234f96389090fad8c99f974504e790a9446be516073469ac468e745921849752e4bc4bc3c096a6b63449ad064a55339abc9092d7fb1d9650c9694d95b1c57825487434b843cbd173f3d92b16a8b2da22e4145c8446a2a9ba5f091f28a916c707ca2e76154f9a987c9a47ca2c5e954485f309a1c3c54e1254e1e2135f3fe42424ff09784a4e5654cc912e8797cfd0afb))))
(br 144
(k 8 5 13 0x12524afb3fcb7b242148f4f87da5dce2869792ad4548a92889cbed924ace70e73850afb06b0d6531ff2b4090f92c2d6a6d23632516216998494110b4293f84d543951b858f9849dee61332327f09246116bb8a88adbd2e4d54b0ba795b22c8d9ceb519210a84d6e836d4484bc2446e123fc8dc26e68923691d3e6e48c91d642dcff49d04a686996e56d6f2ea4e836d11b7393f9190969923212d335d56571d1f632526698fb10a69ad51246c9dbecd311b7db269a1ce29da71b0c949bee7e1327db244b92f9fad6470d0a9478b75d92f15e54c2d4a4aca194387c2c5941e9c53211e6544b852e29e7507b5c8266869738a4a4d15210ba1a5d6a2a64a6da687fcec538970892547abb84cac9792f3fca1b9d3222c97a5cf6fb9f89520c990f64c88921a9970a5e472d)
(br 151
(br 105
(k 7 5 11 0x22b09434848f94b414e8d7cc5555a191786a1c47c8fd0dfe4257a14f1b2d69fc8e1a0e28d27f0d22a86c8cd646c52b1c9728e3e54f3f438f92f44d56b0d2be455f31707cd0e2a96c24cb611357f8a1c55f222af910e4de6a7cc26da45c23e6e0f6bb23c47a1e87095e90921343968f913532427a351eb586a249b81729742af47caa233781af95b5466e2b6bda09ae132b)
(k 8 5 12 0x17a4acd48488f8a97b2b12a4257a96845c550911ebd95a5c8584aa4c5e89549cae2a283732a6fb96d5c9588b8a88ea661239439a623dc24455ca3daf6825051591854943213734bc2ca1c544c899bdc8e5ac709312a736483892a86cb486b945455538b1c429513887119295aa9ce4727286495416387f9931d9584950e5daf422495388934394345835a25772d7d8436f7614ac7c9f64ca4c4ac86a725a95897255324951d4349553b1e473f08d958f62544a984ee638a0a5abb1ca809095e94f86cc44492a21442a9d7a0a28093596ad42de830946c542edf639e635339842a545a98ca79f65d4fbb3d5453b1e471b))
(br 74
(k 8 5 13 0x12372d343d96b0d24e23f41858424e24251b297d8c709963b96467710ba690922c11f7cabd1acb8a92322c459ee1a8924e848fb8a885b943ec8b468cb5ac569a42491c557b2b12363ada1cc8b2d491b1e9a50c23d1f5a9163ed137d0a722d1a47d6b4d07324af62a224fb28a988b52263ee716a639532386c6c8d8cb49a4642c264e663c6d233b93714d9bc2c2ece663c6c63b2c5d9167b44884abc3daec8d9962f6a6730bb479969348e572d25a7da1632c459ee3642ccb4990b25aa70cb93a4c87a3646d4e7391845c2c2c6fb87c5d270b55343daf62a0733dc9e1b23064ad4da2d4af16a3fcfb9a9cd1a3ed7a22cadc5ca986c6c5a837b1dfe46ce731c8b4c88b3dcb51367)
(k 6 5 9 0x12311f84b2c8b07dc248b469232254a25b0965b1ca9952424a96385bd0d171b0a0cb67622a4f8b89721a6111a369253dbe6462a4226c215248e2b619fad636d3)))))))
(br 115
(br 124
(k 8 5 13 0x53e5e47ca31d10e4d51d22a8ec7e5e8d28210e8512b1f46cf44863a10e65131328514d51e6d9eb0c4a8995f8a1cf51daaa8243d3d0e624e734ca544cafd1a21eb1a832107b23e7a86a5445afd872b0a79588d2633d04f50a8d97c5c47642214429b453a6e8d9ecccd611d11b3d98c3c3b9174e51a4c49e90aff47ccd0ed3051234958bbb5cf67e4acf608b2bcf66d90822e5e0a68da68511a4419168d9ea1666fb1a6265174691d25629e7ad3908a2913350a2a6b2f17c8f458af2a28b44a571d139468af8b9514bc5f23c479b42d92a43a35173d998d32bd1f10a929878111224e56970854c8858ba364f13)
(br 125
(k 8 5 11 0x3997e1a4aaec2f921434868b08125aa95d92145a949786b24a53c867e13f35c3495ccc5a9259692524a9329e1a16a5da6c86c297186219162549f099409154a99c2fe268b8d88d24225e270d20a42e869f25642e268b579ec5f8bf8a84ac46a2e2b3d033a82959589f27b4190d366613f0d1fe092953991621abf2422ee6aff44d344ac8b4f84acacc35fc563650c4de7a4f5fe6d1fe7527a4486d18641a9c49a1dfe1dc24cab155faec3a92626d2a2d48697112418a0c844b91944cf48d998a721d3e1271521a895fa2e7e85)
(br 130
(k 8 5 13 0x13d04cc863e49e2e9f0b1cf56a22cbb908a78c8459215d89b2728d698af93822cee711762ecda137275aa5426caa99a69ec5c95b26eb208f9dd17a6ad64e1d445a54b70be458bf8fa65768986c6c8783da2a670954f8954489f8a9ce3622a8f69813e7b5c92ab534d5e2244c849cfe1a8114a8f892cfc8a9ccc33da55760bf4a94f1b2b2498c343eb61ec69a954f3911224d6e08d254eec33daec2542fd2ac33d90f34d1f154584a916c311669a3c8f94a994bcac93a5a49c4ae4e898689ca2c2572786a5eb713)
(br 127
(k 8 5 12 0xc326495036a15154aad42556a50c4ae62b54782ea9532a91324ad15132a0d352a59ca744c4a9133172921226e52563952b98a2a955a84aa269089595ad499549cc8a931262953988748414f2b2561a67ab536a550a26c4c6367330c4f66a257315aa3c4f5214ad4a9954c3c202899edca4dc225ca86cc4e64862a48480cd486a2a26b312ead4995481a5368729a2067a6193f3525e22626e54350ad326e255218d890a244de5a991ca4863f33bd854cb53d23a9ea1497c0454a331b9f8619324489953b945faa424d4a0d2339b50a19cc33da5656bb1ca4348fc861627b35486668984ad052d12161cfc8e89f23d219e8a92429996ccc72847cb64210a959ec3e5697)
(k 6 5 11 0x1cac397897cd63e4548a8bb22d0e117155fdb4045a150e774688f5fd362f331ca22c49d2d4bb9425e4f0d4a9351ed7f0b1ca9988bcce3e8c9174cd7f13)))))
(br 114
(br 127
(br 137
(k 7 5 10 0xc7266852a44cce6f913221c8f11e51cdd0a3e5533f1322d4c39fa5c998599f83dcfc1d532988759fa5e5b2b186146c33d8957cafc1868f131999314cebf0d18e2da699a8c798a35a61f295ccc2c9330c6c325d0b3f9b8479332b1763d98f312aa45cb212e9963cfe5a89)
(br 149
(k 7 5 11 0x17f3302051ebba0b0c1327361897a25760c387cbd2e27e970f93196a8ba25473716a4285d4c886a649ba34869325d97a9c9884bd04878f6224dab52361b4890c734cfca0c6d7643d2e8da684bcfca6ad61a0c75dde43a8d261cfc3093b348613a8a9b3cc65a95)
(k 8 5 14 0x11ba2d046d08589797a3d0227cbf26b2f42af4a08e15f8d31764dc34a1d0a5fcce2e069a0c563642c9fc6c5da2ab693587cce5e8d28e999434fc8dc56ce0a770c553f97cb42ed6a25f2d858bb096cbd524b44fe43375da26670d1120ee8511a9ba254614628d6a899d88913f3e51ed312d22576951174288923d76bf18e2ed2a106531944342842b0d524dc3a98f2d13761afd12a39995518e1371d1772d9989b11e5f6985f9785f17617e66875fa3496a540851dca687083439b45a9465f4686d10a5ad3463cb52a691861064aad48f2faa45d8bb478754745be668d5192f1767bad896a8c5d94687418a343c31d1a30cf72d4aa263731)))
(k 8 5 13 0x53436b0c25a8d7088dcfe332f18611abd2de46bf17613f2346893a3c93899918f6e14a94f1c30f2a443d394b5c35b1390855ed55c2436b32397c2c9186d25c4b9bc98a9e5e0f6bd9f92d0c393c8c5557b3f8c93f1865f0a3619ed7f1305f92a8d3494d2c32f246bf988950975352a5fa3447af65643c5124a44892c2442aa48997af448d2a21e8b24f4f28b3397858682d3282a6a56568d85898cfd2b0994967f230d32af6f6192b5386f28a958a944d7e6737025cde89479250899c853cae7f5542af44248b8a384cdc10b399ba9c9e25ca30d34291d5193e7e28c14e859cb4d1e4249bcd499c765649cc70c79bccd1726e34d379892b147379a92baac25124dc9a89faec8b43a6f095fa3626f9))
(br 125
(br 159
(k 8 5 13 0x2bc4692aa30a52365a44ca39e84c88d5e88913246cbcc67b84a2c48535a68af9e89aa8d3e4f42a74d4f52d3d96453a5b3545ce410d38a2d32bb07b3686d06d4fcb47fa4629d860f66d4fcf6421169908b2c9368d1464f4a728c99b09363fd3f330ca254892c9372186835a12872e72114f23213135ea5c9092f30c7b2424865e9707b2788113e392272f43a2c29d86bb5e9670db2109f1eeaa8c8c35d89f43e02bd9281b5166912f4b86d45a340c72f45838a25469f25e5195328c46aeea246436a35171b4861a85)
(k 8 5 12 0x4249e96f45c6c25e972ee664661e850bb12f87a5d8646cf64cc9e9378dd344cd2f394fcd496851cf47b11b3dce4bb1763da169a4b6472b0af368894f8aaa5ca7a367b5e89dd3c13263998bd44a7c578ff8d9ee7a15e9727abd9184a97485a944595e6d0af91836a7e669706f45aec8521628c974fbfc4b85a9753206761a5d0b0fa6c8446c4d52aa34481dc288c69f17e8b44ccc2fd1248c44a7ea217e8945c6d0a0bfa8a149908da88992f92f45a25763fc46abc4c8af2c35b46d5ca79375792d15e7babc84a38b0d1494d3d162be46a684b65e8b2bc57c8c9ed351a32ca314729116634fccd2f0d))
(k 7 5 12 0x2ec3d88acb51b44e5ec72862624b62ab58da7c8588da7d0b4193d89c843254e42c42d329796c348798e27b1b4b54643d3123684a8c254f6b539884c6d0d42887a5a8988d53b1c84af5772b13251884a8d962128510f4aad480a32a38d89ead6273f2164849f8bb95cf42f833a35761366742c9f4bc366e25f3587844cbc8694a46a8c1130b12e8d63889242974fa665b33))))))
(br 74
(br 118
(br 133
(br 152
(br 141
(k 5 5 6 0x12747c49ecebd0e7123a799d6b0d16f7b8bd456ce29f5911563d9e86ef)
(k 8 5 12 0x65c4d4714765c5453e561f2b128f2b1f2bf049cad7e51d3789c26debb0ef3d95e4dcbb2babf8485dd4d37058d4cf61e48d256b165d64a18b38a8cb4bd9e5ac7212a3891ce52d7ca1aeb05faee564b5376383cb1c22e56bf4292b136c7272bf03caf57e853392d2574712b3cd3c5744bd9d4ac727c7c846be54a89abd960ee632942b28b61a9ef929e17eaf9bc345bd09a38fba7861d1d7617e5905996e145fdece745cad1f3317a2f5f20eeaf2ed3231c992fc53d762d4e78698f7f3d8a50c61e4ee970b557c342fe1217a2ed7f53176c396be40e57a4b586213410b14ccb5772b4788489f13f5f96a5c2bd370d15e4ad62c765c9c5057e27ca0afcf62d4f9141498e6c753c26cf23b83bd4c39b1e5aaf0a38f7851dca3ace5aef6585a9267721ab90f67cafd1ef7))
(br 134
(k 7 5 12 0x31ca6c9c4b897a785e8cb4d88f61a5c09742af4f25ad364e176751669b22637370a9bae4e0b5a8c9c59c6e6e044a14973c94fadc85f73b24654470af4758bf919e64a0bf70a1465ae4b5a6ccc4897253c7cc9dee08972c9c555671bac95b14f5a9f32b7d91f23e176eb93d557f39)
(br 92
(k 7 5 11 0xeb2728b25c529134ba3c968971273b7b844abd152862bc37d56725665a738d889cb51e10f9cc7c87c8ca1a272d3dbbc899154b4e62cca191f4682a9bd62738788abbc91c3c91916bf5d90f15206f87ce5165d83cccc3c9dd2f4d10f6185ad36662ec379e509a7c551e0e6234da50437cb48d99a5d972b)
(k 8 5 13 0x5052d49c0a5371525c8fa2c38448cb52e14b3314a778aa3c14fa69e5c249d2b3dd22851c2396b25488793b7c97a651590fa189b8accae1f1507943c87cb66636a5d1ec30f22cc4ccee2a4ce2a686a54c94d29b531598ad0c4bc8c43d4ab33db1c3bdee48c8a927456575563896be4a787777a4315579213bcc70a0c855f1518630c33c54b1a272d2ca5c958c796c9d4acb141908f91cb5914b21a99de21f4124624c6752a64504aca272d778b6ab343879ec5069e2b28acb4ba8f9591515195d0c8a9523e6da52d04639e4eebb15e5d893be45790a2dac8546467922b552a5c2bf))))
(br 119
(br 141
(k 8 5 12 0x21cf6730a791b1c2267239b2c7394abb0575db3c5299e4ec8f2965a21451a345ab3d52f709914d5d9ec63ace1e738bd16b4d16ab38bc245348b4295363853b1c20dcebb588bb48ca7a27539685dac42f50f3d8b89eb9d178492709b93ad5ef310cf89873658774b4f64fccf5647bcb4822347311639e268f21e22df67b368f744c9ba463983a9cd12cb10947d3e4251f44a8d5eb91539c84fb3e6e4fc5dcf5ce53c1d69f3127ae729e9ea7723059a2d9e5dcde2e1ce39d9e7708f36972b524644a35530d)
(br 145
(k 6 5 9 0x31c8518e11ac74caa41cd8e43c2bb1d0b4310d9393b878917b90f25d724b58e7b13ea392d9fa4e2c7474358e3e52ecb1ee4ae621f33f47d96294909ed8e2d47bc7d72a3)
(k 8 5 14 0x11f173273e433c9b9388babdf227a834b4937bcec5492615353948bb19e2d672cb1f22edce659cc659769350e4224c8926e2a1775350c8f18ecb968a32f4908a39e8a33baee2e12163d0c5da149496d5da3ca99295e9ec244f75887b25ea60e74307b39d4d8e0e6775dc943dae61efb0770f27b5d85ca2c3e5323b9414b44cce4968bb093daee862ece72622edf3530c70797caee7a1ce7caed334310f8b879131969c6a63ed727b22e63b2ce62e48b0be0f296a647e16c5d1dc3c8be4c9051ebb32d2628f75176b527e2256b41282f908d0e34763bed472b17a24b3f4389f8a59eaee421292aa3acc5462873193ae5ce27ebb12b92c9c0f673988b185f49cc5762af3149c59a4d730914624abd42893ae552f7a08891bc5e99e46825e76bd3dbdc4b89722e7b5e8970ea4ba8cad9762ae2f224f27b5cc265b13)))
(br 147
(k 8 5 12 0xf6b147c5d91311ee72b8a3cfd0f84cac17657227099590965cdc45d7e1479fa57550a3cad761ed7a5f2aa1ed7a758992b30c2a72d5f92d5ebac58c4df22fccb10a491d4918ea5b17e48ca361be5ef31099969430e32d6188530dce4ac5fa2f3f12e5e9c6262e43890abd758c30a9af65aeb17e1527316e83137c8a0c842a59e5fb0c39597331335e972eb2825fc4def25252544e251c719f8bf9b8c317e9bc4c9fa2f1b7393b2267b0b949a3c104553d963211122d4aca157a717594d1cf257c88dd3c54a245ac67ced962a6369b0af4d98633e36126bd2e5d705082a14a39d95328c5b75823e7f3789afdef0d)
(br 84
(k 7 5 11 0x234a0851c8d1ac7146c32e413644c6e6f0d163918a3a08915893b1558fa8d8725037a3d7228d86146c32e4ee5045059ea344921234b911ae15fc4c494aa1871f1872322a87cac3a8a50bb52a8cc34121a918b1296564dd7e8db081557ea344861976554b4e2f90c719e854d93d44821afc2ca150e2252d11270ad42ac341668325908b521e4d89196c94e2fb)
(br 112
(k 7 5 10 0x3031b0975ac243da6619c5cc163613f3daf49d8e64b90b378989ea635d23e9f8a35fcec4fc42afd872591bdc496668d8a313ebd08533c6e1a534a329e9888b67c6e560b2279e45a8973da6c5350b0d09752c96423dc5fabc10e4f5ca2c44a5c2bb314957a859fbec296a648c2f5f7433d93f0f6f7618c31ec8a84f0ae41672733dcad730f)
(br 77
(k 8 5 12 0x67c6c2467b2de9195142afd8e3e494ccc39eae48d25a1c855e264398c74c90a4ae634315e678dbec5f8b5428bf1f28517e7b10d4c9212168624a9f2fcf7479189f21a91214cf8d8a199e5fbe63eeb0ce0cb31d873b8f8b5186850de2cd7e236766715e6392119d2e4c6822952596b2e6649492a1431e3e2157e6724a4957e7b918a519eeb067bae1b518dbdc918fb48c599d633cb39d89191d749e2465912b61a466d4b91f059156ea6f0b22d6425739c90837af52323398cf0279ee46c74c93324d5148c7595c99a463ac651f33b2b941af98c15e5684ad50a3aca1c8c214f62fd62fb24690bde4b0f)
(k 8 5 12 0x226b521296be43ac10e7ec722663cb56244c5667e46e2e11b2faee56b15abec6384897efb8a9231d6218cafb2a30542905242219319fb1c3ee2a44e5abb58c947d8fb918f9b68f925c959ee120557db1c5faec3b9130772abed768f01b4e67757b2c848e57c84b515399558e1cb0957d0e6243c87c5c8fc3447dee5d85dc6d2ba1cc443e561e423e631711e87cad77095a89fcac27e87c8d76f91397c9871f1ee50df64cc5f32ca19ee46c72825d8a312351bdd8e0a32bd8efba1cc54a1ec128dab147c759763ee2a1394566eaf6584345fc4d762131345a1cf7171769f90f07387d0cb642436aec8795f89a5d1e65cad728d)))))))
(br 134
(br 117
(br 95
(k 7 5 9 0x23c5188599d7b2510a49d0b5c88f5488f999bc89a661cc8746847be48da3ee75484cc8354a3c2f4f28585a2c147519188d99834a3ca310a9b9083d90ab110aa943bec478de42c4198c42d06615d8634290b2149181ecc6526514580d543a82aa471b85a355299)
(br 94
(k 7 5 10 0x1271f2fb26642cf29fc8c589239390b8f8b10cb273799c49d3e27e0a42d171b16a2165aa6ce62d50649c57c92d4d4eef04f5acfe261074f08d24a8b97e2641cfe0a20b271372547c0e33180ad43e68a2144da5c5aa791889bdc1129f4d84326c32a1dde8514e89a5df67b)
(k 8 5 17 0x1a4414e6102ef9e840cd47b3ba7ca2894a65522644d5131393b9c98a769ca9a3d88b4ec3bd35354c93548d030b12d0df2312385a0c389ceae1ccf60d285090abf27a282bce305a38af4b67f132173320b231de4cc993be160cc47a46430f67338dcc9f8ef91815d0aef4187139d3cca46c8d91ea924291bbe7a1ed36b11323e546265ce28c5190a777d8e71cf0b1ce859129907b9aa3e778ee8d5a8b510b3be9e4158aec5e60a2e9571edde0f72385905242ef20a5487b778be7a42c419ed3548c40b9c0c65b3788996e6b053b82ec6c938fb73a8c5a9f63beba1025f1026f3982fad51f469ed12b9)))
(br 123
(br 125
(k 8 5 12 0xcb14f14f85a2e7211f3b54b2497a4ac30a7917390eea96481dc9ea961cfc519862a6ef8d8bd858979cc43a345ebbe7a27c9fa0237b0d3626d3127246c4c89c2d7e7b1162e446d7ec308b9789fad82fea31ba6af50a2e44be72c905748b0d462d477c6c619932f17b2d1214290b64afcf68910b225720ee9e98c5ca2626c859366399a144b5227b5e89dcc443cfc42a6c29ce2892a242e5a4113b0ef3f65834ad4f66d61a5c5883da2d924bc9311624e534f388832272d10a2e65e93778b112f589dc3da2498883a78774e41dce74f6499c4783d8e50abf8583dcb5364845f9945f8dec9242326e616a710eec999cbc18d131cce210a6317f1310a7398ac4479514c4c65462625f4f1735739c2c3886f1726d4288d8e6774cb0d52cf)
(br 133
(k 8 5 12 0x116b31168db3c44d9e8f1167b19e25cee4ec51d3b98b1d3229f29166ae969a7a266745853cd29715d98aa56a4bc59be42a4aecf1459792f67d74c326a49cbda2ad6aac91f2479fe5156a31c97b0c47aa7315488f3fd2624d1232c98c944cd96930c64965e4cdfe674d93933c97be45c8975e9e467927988c93ca645c8cf1050649a3e9e136b346c929162f422d67558da1492858953331065ccc68b67a3d7f370cf588b137848ac5865a87519eb1b08973e47c92f67ac4c70c34b94567d84ee1517c99f3311ac34d8cf2f48b17ab517a67d8425c51ca8d9d2f33319267702a6668b67afd1e1665ea2c89936b53d867cec30e4f4719e33cab6d09b5ad145a87917e8fa395d16a7ba9cc5332d)
(br 141
(k 8 5 10 0x4b49389dd3ccac91273384db0d7e26c64c7d01048b0d06bf8292730ca7cee627b1863bd1630c759389398753988c30e68d0ea98c9c5a87364bbe022644ca349b193315f8654b48d54a2413e5fc9e0a2fe8e26ca925a9f152bf61854a64ea10e4c992a9132ef45acc54859dae5a2a5275a8adc9c39cdd860dea90c92a4e6993a8c33bc519869f9d8b316696bbc96a6210e9e2ccae324a789e99d475b27a2bace5e166651323961aa516cf)
(br 137
(k 8 5 13 0xcb30c30e6232d6218731469b45e8a961a5c4995154b3c548a933d468927e3e51a57c9db3cf954cf4678a328a7b16a3b99caa912714ba724e5de28c4c9d64e3e48b0cb23cda23e6759825a3d9e651339888b399dd52c90a99f82d64e9f9ed7a3fd8630c61cfc5e8ff61a5ee62a62a5357fcfc162b5939ec57e4a2e545998ff9fa5cee12e2cd16a8aa44c676ef9e8c930c7f93f61a8c27f3549d923bd3f5e9ed121bc991461959626ea9b595c49d6a7b24e1ecde2ce6ac31669a8989dd52b167cb43d95542842947559c851d4c51dac4ca4a28df2559387ca640f945acccf4c99c1d5124fd9ea309bdad9e8f548f91ec4c9457ccdd1abf)
(k 8 5 11 0x2fc2fe4e23f3d54a8c19f6d54864a428b97898cf454b1c54cd5472d048aa4de27a98aa5f20de67a4ca3871a8aa43e5533d27e67854b3e429b9b861a5c4d94726ea2cf1f3450389dd524dcc65acb036b267e2a451d5490cb59e7c81c5532d1f211ea967a64a2ad6e619eef14697106a99e882ad45acb47caa42632d24e96c9552931524859f334d844c9c3e4caa914622ca33da4ebf17e32c67c855232d4526c51afe4f3725e9392e5469a28c4f69a7b5fc1435871518cf658648e20e29b27cdb3f112cf9386d2244fa6c44c9c13f7393cfc458f6cf97cb5873b)))))
(br 119
(br 141
(k 8 5 14 0x5aa772d1762ee2613e96b24bb4c9473d09b73865648a7c2c2c50abb418abad44d9d496972af11e3baeea63ec64cb62640473a0c25efb54c4e7e6d0735e9ce226bd968732a72d649ec5d8fb14f2d898bb418b9172e70838b89f7daf50a11644ce6c94c8b90b516aaf5cb9d46891721741dd726d458b565849cca15255abad43cb25321515ac9c4f65f5b13f7daee260459a49f5aa6546cf24e2655245c85a2c8bb2c8593d45885aa51739a666e29c64a2c2b96acb2ae548a9458a9c4d929996acc8b9462bca31929914628f065ead4a79390a184518befb146b50cfac90b19ea32686395ccf9fa655323)
(k 8 5 15 0x4a4898cb0a354a64b591cfc578af18e972eeaa2247da2d7239c2052ebb1463ee9b5729e4b9135dcfd6a20c73c2c479cf1315e2ed1244d9e39e7efb01553265638b19fc8d5219ebb1f65dabc4bc8929e46c722629e462bc9788f7faec42a8df73f49c8447996226975e85aaf444a26a3ab82356a538649a59f131232f54e7b0b533e46cb17a65abc5c829d1e29cf6c989a2c246cf5a9355ca8e7e17afb16658e630b2161533f9789951c4c4c97b23638c70f91ce9731d468918e771639789944c2c0ee51a5e5e262bdab8368f622d1a4bd333d0895396abd25e3db3e7f135dcb496897b98c94d839a4c589314d56a26ab544851a2572e707b6787b5e8cfb983daf449b24ee3246b19ea3132539ed132d898bd2bca30af6598e2bd6225ec764a6425cf6325f2a71964bca32fad64727))
(br 115
(k 8 5 12 0x12b28c5aae4a78899b8679626726a7b95a16bb0cf1c45faec2266ea37d8b52fe2612eaf33cff85d5c858fb0fbabaee5609bd8d76fb67c841326725ea8b0dfe4aca30931125faed47350a342829d86974d842a24cf0bb339469354c85f73f22e2fc46a5ab17c91f1462cd735b06723c579c562102895ab3c28d8630cbf4c87710265099329127b5ac04588995f986f98982ed7e9911e1ece626d6654626b585c9c264b95a97e02fc9e5a8f95eb544849d13170bb8ba0c5a92744a8c2263e0bf5b8bb0e7e0d2b52bd9e33cb117e1b59e518bf33cce45a144488b28e6abb06d10a895d83bc4c36827ac5327367aa5f71b)
(k 8 5 13 0xbf13e22572112bd0bd979e516850c99eb2c1132b5c8979cd92a31262a45e953370978590b918bdad99f57578bd1465350a5357a79146c999822ccaa912e9b11219d7a2654611254e9eb925e44cf6bd45a167f211459188b67857a8e6e2f41ee9a8287b5ea2d0a2e4c30af9f8cc9097228d8656d476497c23546890c339a4225e8b64b3d531b22642d8e44c2f50a1ed2e51bee7e1170b08d51cdc3c93e5c86790a6745842ae44fb2546fb99bfc3791a22c4c8b545e5ecf07751b0d52113270e6c32ec3d9324d88da2ad6161519f8552a5772b26257e7e708cf1865acfc67a7f2d54c4c30d522a454a8e6226d9e234b133c51b0c0e6cf22552bb9bccc11ecf9981ed12bb96c2dfee5)))))
(br 94
(br 61
(br 123
(k 8 5 13 0x11b3ac91c1410ac92466aaf91b4848d236e12376339842c3c534e64b523756184f904e157e46fb14e215f6122aba5afb3996612f3b91bbc8da7e4853faaa8247ca0a5cad9d673af82be1e482a74bbbe5b1311353975409163ec11639d563f137091327efb227411d63ed0b052468991325df6458899c5872d48c047d90f136b517e8b598bf27eadcbc429229a8fb70a4f3b6188113f709df3d117411de9f93f59cb42b93f10a8b209271c522071a3a2ce6bf899090e671025244e624444e7f513852e28b513850a0653bc3cb8486851f213747779cf1641181a2891516a225e43709090cf4511329ddf5128a85b852e4f484a7c9e92da2a9c4f5de245366f39d7e4725)
(br 119
(k 8 5 12 0xa709ebae262cc989d68216fa18851cd2b3aea73d87c24213477584386f2b94eeb42844e12eb2870f46ce63ad2efb048c04758d84fe86a78787929e4631ceb0e6572369fc8c4388563a0df71524e1923290a70d4d238784eebe3850b2312e14e8575bee7e192731d723113759bc42a1e1592b343879ce56fb3c8c7045656736383995d1375bec85863384534eb9e9cea70f84c944b8c785864a17532cc5d90b4b84bcbebb44c4e1244d1b04391c3c91843a9bac48e8ec724635a5cde131a990f919cc31d1323855388389cc97d0d133caec918650c6413ca5d4f2d)
(k 8 5 13 0xae8b0c653a361928945a144c61e7321e970f24d448c25164acaf88b2a2acd4d0e5342bdbe13430bfa99873f87c942954e4f61229d0b08dd0e1e8a8bf2c487a6ca3c2e5b099885dc244be1610f2bd0d162056a6324e29e861bca715e0a7116a43d23538a77c853a049184a6e4a244711021cc389539aa2662b50e227ce6a708d1c68603290a5746e7b4331a2e020be324712089b1372f0634286350d16bf1bc87470de8791a22c2870f8a8bf42a2438ad4c626c3797f4704f4488945d0ce65708913e9b39a9df64245a85a90b3f45d542fce617e85236732b86f53bec38845afeaa15384c2e472514e214849ce6a29e4e212890de7325ebf1168b88b215133f2b8852ed07051092d65e4fd4e4052f5dcb626eb)))
(br 71
(k 7 5 10 0x9f2171514a1e461c3caf4bbeca19130778abec1ae260f3438aad55e16b2b0ef153e57608102795abd6b0b032492ad6bf43848a70df392d65b134bbbc3ed2206f89ce5164cc49e83137c8774f50b13d2e51a0ca16a7731c96173327a42d41928791bd3f96c4d2ef7)
(br 117
(br 146
(k 8 5 10 0x415231f693be443cc24256b0b14e2d4ae3e45fc2d161de792461213f2313e13f239f9e45be1e47d234f9237c8bf85c24574329e5f8bf319271270f4d91f49df20424af43a9c3c918ae43afe166706f4987305d39a7c5a8ba671de939bc8649ca1da484972630ce4da4c4fd6a126f709131c24a1a4f3f4d90cae0e2b526a6f1de3baec37a4c77884bbc4fddf232189b3bc6f4990438a1654d6a2d536164712d46a57ba82189f9a9c4319ee10ce65f93e9b48e672f)
(k 8 5 13 0x1ee80cbc2d5ee84a7c8590b5a97f552421165fcfcb3bbe362e41de7e5549e4922e5e5553d10625e5e378717799439a76bf588908e72f0c9b3c6d3efb24e8d81f69b5e6a73d2022ec4898c937dd545a8b539d0e5e2de5fcc417441ad5df3d5888dcc441a2c4bc849774398ad6170f0f98f8c9122f9808f908bc6d3f3510946d3e9b7d9633ec7d87ccf4f284d0d2f1060dcb17dc6ddf15021cbf9792f18d3e9b9e837ac4389092bcbc83898710912bcbc48a7e0305))
(k 8 5 13 0x85c5410e61cfc85ccd3646d2f21ec323697a2c4fa5e6afb09325df62444cd8697226b3318fb80826e5efb24f232cc4bdf6578284898c99891c067f2f2162c6466717e8790957e4647c1fafe2644c5f8bfa6c8616b323e227419382b8c618d16b793c9f85be64af71ee13da1c3cf77d8b545e364f9311eefb263098592f57ca1c4d2e3dc7bc2c27d071b59889be4217432183cc2d670f0735d90f5990b44d2f0909328b23283137c89144d0b59bde4a1266f21755236279e40ee63a1887cc4979de1621f6391d7c93a363ec85cbd2613d39a9c44ad686570931770bab8732473d112859de86174c78da0e2aef))))
(br 130
(br 117
(k 7 5 11 0x5548d19e648c99788d8bcf411ec98b847a1d1a4f4b35cc4c2cf537d864a8c1b593539392f49c97cd42e94a5fa656614ebb047c9d76b572c045a8c94f8b58789f419172fc5c89f2cd0627d5f3d2e8bb3693525ac9388932fca19dc4fbdc5d9b43245c994770ee195226f8bcb64e2fc4292196b253725)
(br 123
(k 7 5 13 0xa39acf4518f6bf27a1c223e6f4dc84da5f92796c941ec46cbc3dc9dcb0118e49c528a54ba6cc792b2c1929959972242892cd7e4f4a685acb64ee580c6c7088d3858e3948d13761cec32a1e30e76e125a2d5cb278084bb841edc2c792c8c2032f618bf25f01a9897c96422fc46c8c649b44da958efb)
(k 8 5 12 0xc7084d0c22d46324e6999588b5ca031b16b1313d8d8146c99ecfc9ca6e1cd925cc6e5649432d5e6d90bec31dc230c99918bb1dc5388961a34639329b96891a346786f89cb56ae515e3845fa6f25908a327a5f946bb202711720bb52c062a8d8b867abc5a8a519e718b84bcb56727898bf0b146c5c0855db0cba468cf57ae6360ce6d29412e7b4dcb45d8bb08f61c6cda57c545a8b529a9914d4cb0d1a30d370f1c212e9b9681c2cf4592d39b0cbb878af13f26576618bbae9b4679861ed772d93c94878b34b64e47d0f0630bac33daecae57ae656e7)))
(br 114
(br 128
(k 7 5 10 0x264f22e8bf30c1bd874154d3441a260e69161833e3689afd1e51532077548bb3bc8213242c82cf378a9989756a26c518894c8a989aec85936c7077b08639dc8f8580c4eea35490f12e7b4db0d4b2d0ca46d7e5287b047aeceec31d670afc5a1ec52b0c4591ebf2c825e1e7b2fd368d)
(br 146
(k 7 5 11 0x1d628b4119e65867a13433b92195ad616ef0eb186975a899c3c2644b952b15ac8cee282a95fbdc0cb2ee16ef13658a4ef75a9b44d8995484b8993988f6192b5dc2ca97c8990d33112e1ee4ec304bc8cf62642fd67139389dc4c4ee262cd8e7b23e16b1146588cb3a87a2fc59187312eaa5ef2d)
(k 8 5 12 0x2fd275485f7f8cb778e132d091ee1dddeb1032cde58bdceea95a85d986ff09b84ac47b9967919670ad4db4d133146ff63889946ff5d83685f43136f7618cb1eec30c323dff61548f91d6bf30c3fc4ed86f7a09ed623ac9197e4cc26e1ecb1065f9ed86f70bf898b5418a096c2fa3e66ffae875ac445d76f918e1071b16a3e51f335d8a91374491e418a736d0d86ff18e4596a32c48e1e5f9ed86f7a6a3425c4db0e1e099ade6f65c3d5243ca9bac539867b5885396b4306da1b0c5f8b55d9df131622a57e61854cac54afc17d5277c4d768f18e11a89aa5861768d5aa8dfe23c1ecdeb1136c716a44c3bccd1e2d4f6cf2269d8f61bd3b7cb2c5191b32c37946a9b68cf16a2d4f27b93b0def2d)))
(br 90
(br 150
(k 8 5 13 0x1dc4ad314ba3c85c243d91b3526ca189b7d93f9a93d536421ec25cbb3dae44cd862c5773195bfc4d83dae4a7867c4ec233ca31ed725d9ac0410b2eae60255d664d49ac262eeb07b24b0926e4e1463fd5f1933bbe90f33df7310872eae5521632504bb0e4a9b03b97572a990859c9e6af713e7f89395242ce71b3793649e1213e7fcc475a165047f9a439c2e366f4d59e4d48311b4bdfe9aa125f5d8c91c41852e679dc25d93530eb648bb6785d32a0c33cde4f67210b5db3d3212e5d2132f12f0b648bb1767746c4d1e1ccff12e2570b37895cc4dac90929de5e106f7858cf4c5fe42484c949599e4ba7f31649748d658af05d89a5c32e8e082970d220cba5f5dbfc13e832eb3d46ef)
(br 138
(k 8 5 11 0x11b045aa4a346e7a26b33618c342c618c3aea3495937251361a55228cc3187314266b3d7d91726a8f1319f846a253d8baec51a2e59e6afb80b9c2ba8d988c9236022e50926233e36fb9e88d49421c54b24d33d08d9ec262eeb1760ae4c617434bd163851e3fc9897457ac59623cb906d7fb2c519723fd975d468e11968d08f2bd093b93f1c258d0c9b36c969a05da0d626d1165ca134d19e206125d0eb1b59e3ad068f21233d0657a8c47c46a8c6d7fb2e7aef)
(k 8 5 13 0x33c989970f05cb9c1c4f6772e90b48c77c3dc3011525893650d3f19e116cf70ccc709732195beca790f15293cfd8627e9b27f0f153232664fec6a7b3dc22a43bb8470c8572f70eb0975d9d70b7794133cef7b87588495e973ae16ef15e3beae42ce13dbec33d023aca92b8cb21f2124665bbc42f73b9212b215f59998cf908215c3633bbee561c211658ccc26f0f42b86564dbec8593f3b92123c399dd7643c93b3d96ef2666185499eb1152c33b8871bd212467b0f62a586cb4dbdcdb4d10926c5789712f139f8cf9987b4d89784b85f61730f4246790964bedd61cf3f1161a576cf192eb43c64a4687c045d9d62ed320c73f3ad930977923172214d20ee6990921708204a97db866a514abb84659a5decf07dc85c221e811f7019a8659a432cbab91233b946e154b0def3d)))
(k 7 5 11 0x22c90b24518cb4061ec70a35d8fb1ff1b22e7c82e9ddfe8d9f6a30a346a3d86e71761373d24b216492d04346d52c9478c91f3010a96495efb51bac598fb48d2e49436acd8e0a2a2f219ea5b435d8934787fb1c3e64648df6af6588d31c63a2c5c8cb44873902bb2e66a63bed46ef)))))))
(br 94
(br 66
(br 92
(br 117
(k 8 5 14 0x8d89c255524255446cf5630f09e93f2086f69c4e022d73d1633130a1635bbbcadcbe7b1384d044251b77a7e1ee4214f32aab2108d279c65e4fcef27e8dd844992f4f58bec1f629dde535882dcafb4e7a7dc5c919234bc77aa8b761444d7e7aef3cc5437a2e11a12e794fd4eef9186f0de7126a3bcf6897dc346990b7b90b3de461532f7d8d33dc24e5e25e17233ecf21ec1ccaf2f1233de5f6b1ef4faa854bec54a7a1a6579fbde83251259382bd056e1ec29e1a7da27750e23395c15ce215d1733a0e7e2467b116d32349e871a992334cf7258783ed2671126b710149909404fb44849adc92b4c8375127a98538093f7d845a1293dae260c68ba18fb1f7611f74fba95e5f051f655481286638594359c85837c14e35307141cfd221c443e6b0910638a2d1abf)
(br 123
(br 146
(k 7 5 10 0xe142c85986a5216b31f621f4f2fe174d29e2174f59c3454897ace322fce19d88c9633312f464cac37d86d1225055f30d175717e2c632474a9a0a768f89861e2d1d2fc29d2e9785361b8430d4a2fc86a99188ca5e8f25c4b8a554b0c2268f8c9864653b9795d87a2da73f)
(k 8 5 13 0x42417f533194b1f026f2377996820b2a90a78dbbd4b011132a32322629e473f4b852d05520df23267010209e44592e6561cfda625d0923687824d1b3991a9ddf3d0d34b89791846cd32084f24a948e25c2fe7f7f25e9fc7d860e19b8e7131de3be4f1b2a220297bbc89ae8a8c064f23538a2a268592f8d921a690b59d4c8f95f3fc368bf9d94c2b94e8f89cfd175524648d4e5342bb1fbda66544358973b925861bc7353c8ea629cabb0c328ce5f94553c8ca2cce7f190c3516462c64e09fc8e7ac3699234fd01ba8fb1f6a52bc1422e164cdf629c85bec8e14e7dd5469c16b629c97bec3b8a738b0e7e11a30e9e1df4f9f897bec8f3b22d2e4648cb0c1c47527a2d670d))
(k 7 5 11 0xa71a686a3486c2c538ae50e5e43461d3d2e224468cb0111a234435126397a5e661e5192fc18697d567e2672f8ccd61e267358dbec8493b48e7a465410533ecda8d12344cf6a714e21aa79190d89c9c3cc3ce621f2312332a4e48cfb9fac47da4e3ee1e792567d9139393f23a89a893d87c252e1b4a091a5363a4f62b090f25289712e6508f9ec3e124ad171129321e4763701a09bda6ef)))
(br 68
(br 123
(br 134
(k 7 5 12 0x1452d43887153b0cad89b3d84ecf6d38fbacaaa0a1ecc3168399869b13eef20880d54779ec24f0182bacae2b616a7559cde3b1b16a30cf91f8c31867ccdc22e5e73389191668cad5df0b0c32bf276991d2fc8e927a2be445abe57ddb3f9bc4c0ae9109f61cde3614e9b14e85d16420ae9330c399875b97bec9787529a3fdf3451522a69a29e8ab59b92f245f614528b513887153cfe3333)
(br 128
(k 8 5 13 0x244b7bac7d8fb3aed62ba5a91345a4f3f47d4c1927314a7775cbc4edf659919505a62db41466669f069c9c2d6a72f7592f7d89fc6493d045ad4e267b11b23646e6ea7aa87b4fd238cb94a99f61eda647c97bee7e0de4f8f727122244e22d64e43d372f758d3464539f72f1197da7e47051539d9f256cf9998539c27b14e385168f9f8648533bc30ace83537592715341093d4e82ef8d89bc9c2b73777c6c7094a504a537ccc27eefa094a6049fd44a9d743992f3793eaaa723e25c37aa33d778971d462ea75197ad6471d)
(k 8 5 12 0x43c48c9e267238eaa44fd873513e9ab4c13d5f548c39abec398613da9c5f9379f87b758590e6571eca21453b48836ad44584f258f923b1b239633b845c74e6510c39aa45522473f27f3569c4c5062643d394ee362464627f13276eb1d72f153a6864beca9d05d628353b7c6e6a5142133f87d4ca08758e7416487b27d671b07e46e83131378d92f0e609661378754e136632a56b238ebbc4fa3a29c76afc8e3bc23a9cf61df3527223cdcfb2723ee6a2a4db1ba694526a09e65a29c4a70711eea61c586978a799bec6188ba993326614d171dab845d4c45aa67fc751e474a72fcf7139f81ed13aea7aa50c389aaae517f0551435a2627ce25a84717f1305bb596aef3795325e9353c764719)))
(br 119
(br 137
(k 7 5 11 0xa0c9c3c91b34edb453948491b7d90b17548b0a1d70b5bc268335246a0c747289abee37191a6192fb8d9411a60b6eba08fb244f73584cf41ed0629c9749c53cfdd61c53f0eb2ba5f1b7d95b4bc9fd7da70d)
(k 8 5 13 0x282d3163a088f282f96985dcadf7092021cdf61ccd30e683a08c90d32bd0463a0cf60c7a9d05238ec6c43cfb9889f1ce3e1dc3adf2a591854e8273084d4ce6fb1263992b52b4c7d9638fbacae5144f8fb75c34823e4b71f647c7ccada70914a848a58ac3c4562e2cd0d8f86f27e46ebaf93721f2314a4fc6c4f992eb4190921f230c9af884d0d53878c94fe46eb14e9b9fe4de131b8e9e493839ad498bec39aa439c5e36728adc6c5b52e9316649cf6121226f032cf6129314b176993746509232d31943ecc6599a68487dc6d099bcf456cfb23e418dc34ba4748e9948ec648d91b848a0bacd33fc2471b539ce2b3d11d9e95b8b94593c34f32f))
(br 117
(k 8 5 12 0x11d1237d843e170941afc729456984fe3a713c8e52834312ed3278e52dc2fd5ba0cd6122121ed17357d84bc7c45afe17132123eeb65490521ebf4d8fb414b753825c9e5fa2c7caa4a091d3c92f828b541612b70beab6afcbe6a15d3f8293f7cb4e273d08b9a9359e8afcbd390fb27cfc488f685b4c13e7e2833f8dc7437a46e58993f0e213cc993d4c9f8e527f1b123b1d4e1e7b1369f24e3ee7e7285ba95172f8283dbec7d8fb9fc6ce527a8b5fc046984dbee422dc8b24ed31f629e473f15f8593f91c7e264fc9f9ec459369f8284dc147dc0445c4d7f0d)
(k 8 5 12 0x2670d1a69f13386c2c879134ce322632f4ce0229c9712fa9906bb242ab88b14f4597ccc5d9171b86bec9b98e7d885b4c85ad423c573c8d342edb4589885c4ca0c1632116bf11642d8e2fe6614e8b8dbec22e7e9891b25c2173339a2c2a51e24f1f39b4e8b138693f3e43c8a54d9528ca0c1e459c163641536a708d91b9bb1c4fa2c90c3d0626d4efb15284852aa4505f2b72bf719992e4c42a73f5b9528b8d861a2f090209e4a999be5a7139ebb415554c4df244caad3450da68988b44e67377f9058c88dc14f92672f135829331528b5fc3c27ee15385dcfc4be32a91f2d38b91999c4c2671345c2e02e5))))
(br 56
(br 123
(br 146
(k 8 5 11 0x53419df63ee335d13e8f26e4eda608b8ca3e271d20a87821bed1e9127e515364cebe26c9db0d0b9bbe43bd2627d0b21e2460a24ca285756e7ed3aacbd36123135fbac4f89f5fa1e576324fc9123248a7da620a9f20aa2cbdd6122bf049cfeaf1989875cbc1e53e21e8749c7487a4616b31c226e5323a3ad5da2cbdde26c4bec24dd15f215d75d14258bf5768ac33e43ad4eae8a6dac53d7e6f1d10f438a299d6646477ac4f928b2f5397e931f261a445363a14519a288e9d6d330a7e7f23)
(k 8 5 12 0x75cbc3acb34f9041f26f10e9ba2d9207ed3136eb2a2aec8d6a2cc4ed23aea6c7c83391347d767e8da2c8d93f27e9b91a9eab1d08d1232f7588b15c919cc1442e9e44d0b0a746c9e8a3b47688d99a6da641429dde1f2871a67c93cc29b7584bc79858918dd3c9b0309dc911fb4ca99170559c3408b20a3e2621e917d8c32aaa73b482a3a1cd51539b64613e6192327d4e2fd171d08761a444f8bf6189f538bf45d156719))
(br 117
(k 8 5 12 0x14355537239fc74236b50b58ecfd372f2362d67e3ec419ac4c4564612f9fcd5f6105150e71d45afc5f857a99222466b0513e484f91a6ef1232f0b33ca7c2465e48df234d3f3fb0891921859e43ca5e4fc169e0c243d6a872421f72fa294531dd42d32782b4c406461335a87a437da4215c9f13e20cae4f82cfd3653c48cc7532447d9e4398731068ed0d3e8b04d90e4629e912ba3a22d3f3f5fc9424e8a9fa4213e735882aa0c5894c49cef1cd634f538a74853627c9b6988d48427c82b127e27e3690d3c9f93f1f34577a9c57e4627e429b7d84d96246cfc3b8634d84dd1ca7aba7e0b0d)
(k 8 5 13 0x2fd3e97c549290121f3111e87916136872ec8b9fc94dafb22610f45c2d7e34c2fe7e21916fb08f699132fd170b328c31270b1535f891afe164329e44e6227eb2f93c853ea33f15987ace0a42ca28fb1768f89823e8b1393be46992144e16b386842c9fc9626829b444e16b38cbb41e4d392853c8c48e1a7993814e5dd3e3b0110145c80c75670d8d88dcd453c74b324659c345984551ebb219a72558820e470d26a59c6e26ef)))
(br 50
(br 128
(br 123
(k 7 5 11 0x4991e09f3f16d368d1265f9a624634df35517e34c9f3f4d9840ed264088f699043da463ec17f539f9ee6a4fc4fd372392b844788f99a2621c4bccc9ba764ba3c2fcf627b551171925d1f139f8a90ff9993747b4df221c49bbc979de24cd343a6c26c86bf758e108da1eaaef13f77cf44691b9b90e8126e21e3e5567e46c30a36871264954130cddde9b26e37afe471d)
(k 8 5 13 0x4d4978864fd0d4d51625f3f0f73587a36fb11b9793108f8ea2f1b69bbc4091782813330a1d3621d7f533be4623c48cf687116bf2723dc163622e164c46985fa4c8f938d39fc5c7c870a76979fa9c7ccce26e510f498d327b0f1a71baa9330f6acad43d9025321e3bca67da4e7e0da4f2041270f309060a0de8b415061044d87b20c148d91b9c8b745a1c26c8dac8878ea054e21ca9a662067e1ca4967f33308a9c6c4ce4b3f7da6c4684397a2d7eeb))
(br 140
(k 7 5 10 0x4d666a72371321aff39492a0a23c22df73f89899a5cf227b3158bb42cc97c8e4e2a73f10b98ac61e2a4418fb36cfc26d53232ce36ef28a4bcb130e4a538a9a5eef186a2a9df61ec21e3a4ba3e2625f2510c9291d54bbc828aac95c24ce8a4fcafcdca88e7538ea9e461622c4a78f853d7c53a4ddf4512f2393611d4e21ca721648d4eef49c7566f7)
(k 8 5 12 0x2367b08d99a5c53bfc25e4e11ed3097a2c9df230c9f9ec5fa6df6226971624dd5f4ba3c49916bf85bb445c9b3d96634c47d9c2d6472f039a0e471393bbc5f9a630df629e2644c7788b6990413d86a70ff6186169a6c494b22c482938d32275fac913136d38ecfd2e24c76bbca717e2febe476161849b28b3799c945f9a68b5994523f3b0b3afa4f1308b11e59a2c2c4ce5e3b427c947fccd360867947b4df2f722626cb3418a29f73508391c9d4e1268316ea712e2a4b1aad3cde2c49b28a2c553238f87ba7f251f68d21621d1a8b5f892a6c499360f6b147c25cf220e369fcf54f2312e4d8731269b43beddeeb)))
(br 134
(k 7 5 13 0x24b2f4ba36fb07ca0cbf46df611e772fc24421c4bd7d313ca3df33346e26ed24689853cbc53a0229e2e7b8dbbc4951b7d8a7202d3186fb1f7139f83ee033f23a8f13626d198ea9d2e0a7468c35164b377cbdc11a757da2644c76afc89bed05418fb10e5f8bf21df68d16e13f3f92c15360834fc7c85f45779e43cc4c21d36fb09b4fc154eeb)
(k 8 5 13 0x13511ae511a23647170eb9abec9a91b8ec4c43df63ecbf758eb698eb232a78e8eb2331311a44e2ebf7291b244939279abae0b6d1de464a0d867e5453f1534dbacce1669126643d0f6d7295349cba8830ae4f86727a6d233f82c940e6fb8790f45da6504b3c563629498bec918fb9789b3ed23050fb9992f19246c8e7e2669b29c978f99fbec5b91b0fa999c8985764b3f43d3626ca6d327e20c4943df643c8296f3f3bd4f1b75cf4506761de25cd763384a8abb1d9188ecfd0575875a66915991e1a64dc742fd0f6496d17f53a0cd4505365052f9acf44753624eeb48e0b253093525e4f9632c73fa08a889f58e4b3f82963283339aa6cb6a0a58e4a0aea564a3df64944d9ec46b844ce32468e1234ce26ce71d2464751a136a527a4d91b1da09854ef7))))))
(br 91
(br 117
(br 68
(k 8 5 15 0x1230af27828ed12f1cd1693c14ca12f9ac16ab1323a1166550479528bb8485dcbc43a72425773f25e4bcda57c5e0a0bb96a9445ca1c8cf31525a21d6b0977cf49f92f878a7918794b68a4d476916bf0edb0a6b138584f53536ad41de5a9cc2bf3396aee267584cc4438634895e10ea55d92d17f1510e15f414b4eea525e5992d4d6a66f9984fe272d414735386f1319982fcfe3a8704cd3552cbe5a09b8ec8c8dcce7e6992748c9aa960a4cc4be5a6f25e58d619f8b39ec7757cd6266125e8287721e97d4cef439cd6a46cb7a7f2f23a42e66bf1399a89ccd42d53915f5f4b66b339792d1662fea62a6c3359fc4d17010e649cf227ed317f2d4593311aef2aaed3a8a70af8ba360a12d779cc8b0ef39a1c46c1443a3a469e56b0d)
(k 8 5 13 0xa9136ef0bf48be44884d8ae24639a6cda9197c1449ca52bc26d4b2f4089b1c51a22c92a6d220e28b09322e7ea7898a50739ea444fd16116655291d0ca7146a9c4691d38a6d0e12325e9fd4d3326872a2648e7f33308de9111a4148d041a79d4e24748ea34ca8b5fc045484dc8d054085d9135a9c479266bf1055aa6d1a07538acc92a0a9b48c344061e404751e480c554a44c2fccb0154839d0489889abe5f050a61dce67949877c5484d3c8acf49ec4c899131172f26c144fe463792538afd2225e84c2c53915849e442e6a84afc8690d17e1c65f132b838c4c388ca9357c151ab9))
(br 119
(k 8 5 12 0x136714688709a5bd1d469e42a6631344ad431847e27312b9099a93604d449e62a72a44506025c8b92d848c06362445a8aa731352d4e71b0b5399e67b0f089426a61029316a899181cd6b090897cc8cf227f0d13139a7f092131b89abc8484694144d8e3626e529095a841cde36893c88908b9c6375323611eb5389152130b11d39c6d12799788d4fc58c7fd5c86cfe5a712368e9099ea322950b16b5b0e33f96a2626bb)
(k 8 5 12 0x2665f1b42e4f2208da4f52143666511524893313136c5512631762e44b54b13ba8a553d092d4da12d45ae49692d9fc0445c36663301dce71b0f6654bc1367b246a54092323c9b48c142cd224589998439964a991afc46c308be5fccd1a06596cce5eff266245f2245670b80b9495895ae6822e61234c69a95f24fc24e899fd042d6622cc895cc242fce62461a2668b24e22ed32a67aa544be626434448a9b09473b85acc5762250945852994b92629ba4e89578a9152af49e3f13084a241d5133345afe16ed)))
(br 71
(br 123
(br 137
(k 8 5 12 0x1d48e8b2b0c04b916b3d1f61be5a23a81809943a875969419e88b4ec7d98c54c7421d534180a94538d33d93d27a8ead4a79a93b4cd357d8809df1d16a1ed17530b586c2e5a4249ebbc37d9c27ab526a8b8ed1e828908b8e8ef2a54a29d278693749e022fd4192be44591da388d26b1d7f8aa9d41b5168ea9572141a3ad4b78a0a2cae7f935a9cb425d4e29d162cc760249c4591d5a9f2a92e63ee8e978687b0a54f5da5909727a8d5a852a828ed75173516a4bac40e2574af3545d4c5a96225c539175d8ebfe321625fd54488cdd763a25d63192c62a4975cd045497225ca9328a95fcee4b3f)
(br 105
(k 7 5 10 0x3b4b5969733d054a256b0d20a2e541475160da4d87196a3b3f5ac04388488e29b9f84bbe66e1642a4e35dad8a92d4549411bcb29b93c944ddda5066a24e9bbb61a2e5470974894b614664b0b1163a96a1bc45ce5f222c4dcdc9b9d52e25c2d41c4db1d548b94bcfe3256c48a2c54912b58088eaa419552f9172a527e48422e5b5b97a5e4b33)
(k 8 5 12 0x4042a4b5358a2a4f1916b0d404f74d0489168986893ad6035b0a3a5c4ba6a8b8c92723249e6eed86c2c2029ea2c2797252aa45c877448a53a90542c52a44869d48297ba8464a5246024250b2169144972971595a919768892033f9e852c0480adb199aaa4dafb0869f9270e231d4c464fb49486a985a4c459ca26b19528728b586d6c1bca78c98ed6ce580a955216a9709b5352e7cc345c9377c896c34b94bc96161724668a8926a928b5448874ec2c9722b7019a92192cbc92c2d4aa9242589472e6162a70f1bc2369a46440a13259fd1c2953524b3f90cbcc640486a02b5242859471023ccfd632529a5df733)))
(br 119
(br 105
(k 7 5 11 0x13b4248492d9dc3c868912d6724262b1b22a1768acdd1215f157c8a93fe36276b516a226a60dea99dc3c76876aa5222a454cda895ac6d0e12e65176b5113153ccf49590d929314548a8e526aa39966225c1ac567a898489a9438aa6f3123719263090acabf5b44c356b2f13111a895d896c94968afa3512b5869f21d425cb53e67a0b55dd7d4798a261313)
(k 8 5 12 0x5885348d0c54849a262a117419ae364245a97315139879393d9257c8b52e62b0b22ea1c6d624348914798ad44268eafcfc14e5a10d9aad6722264f6313b21238a773f2bc6e26af21610c58c2e8623476a128905d44a9c2254f2714144909468896487908d9692486c952753a176389a5c7ca5e4b62625a7b9a91b4b4ea4b64a16a8acdc49cbe022322aa4c0baa937cbc7c92d9287692d5a97c4b56a4d45acb5f73f8cc4ce223b2f0da4f4f2930e2859318c842e5afb86891236fb0917dc35199a9197280eb2d86d6c56d3b2d851475412fcc42d884a6a5b42e62535ac4d12bb))
(br 118
(k 8 5 12 0xa911549e0ab913f95c951908ca2e1e112b59983d9f28b24a9b8a9153e45c8a506d9bbe512af21a2d50d44887a66715fa2d523e47c90d9085516a464be79589c57643c7c9b470890b84dac315226d1958ccd2efb12738493c352e46c5ac851721b27449174cd1b072b4d13099888b0aabb25ca9152435764b9645d92eb111228e89698e249c51da6892c8972d563050e144c267e1c49395f7286d2127932b4c1452e54cf43a912548a29653793c35f3131165484bbec7dd6e1a12f3107932c341550d579154bae42e61e24af94545acc57671589250ca435720eab944abc585378aa1e8b5f89758c226be5568f2701968b2786be4b7895cce8e12e8696ab114a43489a29655d93cc6270b)
(k 8 5 12 0x25eaf0af1170f38ad4408bf4bc44a7f21578894d44c6172587935226a515e898daa425f019a9019287926a2a64a6d98912bb18608918cdb430f2112bb36b0e5e2e485a26422d490890aecdb3f89a5c4349882ee7b2d9fc4eea1f64056b3f1a6424d64c496cfcd35dcd42d5a7153681e6374321a4490121289a3b4d3e2a4972ecd316b1316b2b4348dc551a1772b4544b5170d85bfc2fc872673711628b339b9372132f1458493745d7da71308b2ee5634c46a9e362ec37b4cbf998afb4c9fd1c7c95f4695d22da73389bfd194488b22a54e0ad312f44c6c34c2ee5b2f116bf998bf12241482a2d129f12d54cbc5d844a1d6a8d8dbfcaa8c34b89324ec3ad93322df30b18699a72224c31165acbe5a1526f7c82a7274b916892a659116bf98898a3446aec1944b95270c666ab511a2252ea79fc4e02e5))))
(br 68
(br 123
(br 158
(k 7 5 12 0x15f010f21e5da135a0a5a4d6331345a9413626b50ef8d9f68296a29c969f301618ef4bd1f69884a347da8a34cef4fe5aa51a62966ab5898699373b1372118677cbc75c7c3bd1a34d210eb45cd42bddf2d528d35ac4ca29c323ae98444c44d4ad345889c642be030548ce48e9c248c37a9c46c4c468afadbbe8a113aed6ceb9a897bad232be0a73)
(k 8 5 12 0x48c5b6172d15eef16a4b54b132262bd0b27f1345889abd23392261bd6a1de53acca9c4c38966296264f3c8ef1864b5db1348c9c5388b3a8fba69451dae5226bf919cc2831d1d4e591889897c8c9aa34e6fb57891a94438e6938a7cb47cc4c18e1f3b2bb0c9687539bed220d3968d344c57d766a611cc7d875cd4c247ce6414e55991f2be264eda653459271360eb9a98c4d9864ea50eb89a361c48d22ea71d5ac0414f578d87cd165e2bc8b29e578af48880a465f059c8af15e3aa4429e8a8ead476bbe4f0d))
(br 119
(k 8 5 14 0x7da1a1ca8acc5a6791ca46ca0a63153949a86a441cb314348aa1ad33c935075a0c544654a093d0612759a90972db475a368c9a6286eb7d9347dc35223952d26a96d0ca0a1a17ebed35dcbc0d6af30887398739a8969e46992d34d224b4c9578790c74312d8bb4ede6129abb528bb21246e821765a91246af08bc246995f1f46875bed4a798acf47294a46c84b4c7d849e833184cd469a948cb9522434849f735212e521a7924e465ca910c91d70b15a955e2630926a52a7b412169ea1b2d4657713)
(br 117
(br 137
(k 7 5 12 0xbeb52043185462e7ccf5a6a520a27b092792f0ee8723a08ebb9f8d34263e4f5a8e52125f2fc8e93cf22833547d0b26b053ec728ca5ca7b09047ed735278f31757a343887293d51e0ad327aa39478490538cd62e26a2be2e4d4ea712787313d848753968e4f31a44978e62fc2e97f353191f12f82a44e247c5d1bc7ca95a68b)
(k 8 5 12 0x8ac244691519521a18a990c8d28e21f5d39cd6aafb0ea34c9b729f608772a136d22ab9978fb26c728ea9121617263a1a2d7f310fb4888ad0d164c4729a71513f5ac743949e296c27dcbd0e26a57bec8b5f8a726afb1a68b25e9f9760c2a55a8a527efb5790f4bd174313fac88b0af3f488b50caaf4d82babd1b4f82c042d6725d88b24e755f8fb0e675908af14e2450f3f53c4694f1716a2b93f53c9c2367ebb82c340bf094890520ab905787c05165a82684f43ad482a453642448d5f0523a848835da1d1a47c47e12b927e9189d95e1e43c05a73d))
(k 8 5 13 0x22c1e55e7320227b3545a94555a650e1e29c32c250f46837a443796a73053cfeba26a871a66f8baec46abc9a8bb968bf1c26f8da2c0e68708b9da86c32b839c6d4e22c2460ad348eba2362f0f1170b80b9437a3e7093b48c29ce72b34e7a8c8458bf989c48793d15f1b27b0f39c643988b52b85f615e45afe16424af25a464f99fb4c8d916578969f2d39e92d057d0e36a539522610756995e731054888f8de7923e37a45a642d1922e9157c9e26ed))))
(br 92
(k 8 5 12 0x469cc52815e4332d3e4229e1e971168c8af25e4e84847c93cad22714261e22c87882c6d0f399132bd0f4bc644b90f52b85f612b2aa448a896d4caf32a5c25d0d57c4cbf85bb40e7094681f73f24e399d6262127d93c299a691c55628d579392164f226878ed93927399d427b0f27aaf91843c3c58a46af29c55223ec3ed1a938a787c8c84b4c4090f42cf269a9484887bec44cd358c250e43e16654bbbc4141de2aa54586529c505a62127dcd5055894e8103b5630b12569c84ef329e52e13439837c9d061a7059e90445871399415843c915829c4d312d1ce6a48e2aefa38ef25e1653109859254548acd444cb6d0df610e4b0538afd221d43995c4ba9c17e130b077c2d2e12ea715e0a65057829dc8581cce2577d885a3e7545afd1aeb)
(br 128
(br 72
(k 8 5 11 0x3dcc31ee1eee15facc3be7a41410d0f3d298ef21e93b96323ac4d61ee15fa0c59a7e19cfb758bf3dc5f8977bbecea3ac91bdc3de1ec372a6c186f746814d4a872322350f052163ad763955f131ca70afd060af251ee43cf79e8d38b984878e118deec3598b31f73f1a6eb09a43e0a04d91c9487b0deee54d9643de323dc75cfd7e27f238a83996fa989b9394f4fdf6571272a622e27355f869c9537471364349a2466122cfb9fbde0a44c9b0c797bbc44e6a26e5a93bdcea71)
(k 7 5 10 0x2bc44d4e970877788b598758cab510e858f73aa5d366101d6412f9c54e4147097422dc22943edee89906c6654b83893c17f2342dca73276918eb48dca3286d82a5c1bc3b8bf85984caaf4da042ed061ac8725d361d45fb94b207e870d6a723617e265fa2c4192342d7eaf3282fd5e6503099459728ef8ab844592e5a8ef8ac750221c7509b13f4dbde3ab505d9173f16a459350e1848b5fc5457c14e28d))
(br 134
(k 8 5 12 0x7306177a5c4b9e41f692985363bc432b275ac48ea9d2e810974089717e4b8fb57bac4ba2e53bbc5f845afc89a9ef2f730a344b885a0c9725a7da6cea2331d1de21665475ee34dd6106fb1d72557a6d021d4539e42a8ef8b84ba2eef919f66107dabc53a5dde30c96a9caf7bcd4538bf17dd7054689688bbbc3cbb47dcd4aa10eeb82a0c75875c164a3acf71db0b2aa6d225909f4584dbee42235ee3be2e22c29e469b7588b11629dee26b2d30845d5eeb8296a8d0f74d859bdc4dbae0a919c8af2d45a9029b1865384dbdd6a8d0eb828c359892c147698637bdd369193889a4446a9d7671)
(k 8 5 13 0x7db845d9052fa0424eaf0b31cdee69a1d629f15e1ee732bd029b1664d88b0835f8bf13d366117e1b53657758b30bf93cfdee16f5fc3c49c2bc9f474d95344c21c8d7eeb0d34da26ef0570d330eaa30e4e6d09e61cb5361f6899cd235fbdc6a26c969357dafc9fa1e93bdcea910979f89744e16162971364bbb5de26c5895e2c4a787a5df62042c646ef13645acc97845ace364fe261cc3685b8ea5e46a77b8b522d0f23626b31879cc5a9133987509196c9489ad61620440cfd6d22693a460aed25a44c96c95da2bd0f14e737dbbc1d50e4690b48d362bc4151a8b116919c826d6a8d1da4fe4a919389109b40954458bf48acc469054957f2339bdce319))))))))
(br 90
(br 134
(br 123
(br 68
(k 8 5 12 0x11b15285933a690b7588b1d6626f1fe3fe3ea325e42dfe42ceb34a143bc5a12f1d9a829a2c85a3d0a2273b464829f628e772f0eb478971f6854cc2c1bc8ca064e7b1f889c9d1d10b2f10655cd242c2ebacf131858ef11f0b4b8899dc2ce37010de0f71353cb64ec911643919232cf1beba22c871bf065449a9472d11a28e6b1308b97c2dfe33c3ba1440cec8b3db0c8590b29877aa423f337f8a2c7ea67751877c9c4c5fe4da349a8a6ccc4293dff0b47837c7c3248d1371f8095c1dc9b0ee857fd7cf621456cb99d8b393cb44298623617590ea468b99986f61aa65ed3)
(br 92
(k 7 5 10 0x11b05992f4785a371910b33c69cc438902a910b40a5d1e6f12e9f8978c89751c7c3ada628c85a0a25e3b7f389132324bc2c7db0cda0e24d28c7587767a3cea1ac75a8c538973694c369df3d0eb4b8db193487714eff106eb14e22c777fa5d1a85)
(br 56
(br 75
(k 7 5 9 0x11d0fc85bfc4a4ee2261b5fe8f1a616c90ee2093620a69476a226f0b14599cbc858d2475da651ecea1ec3d9b41024110269679949b9db2c8c89925a3f3283d8fb9f9198fd443689a93f21a04cb3b65834a1458a3536c3)
(k 8 5 13 0x8f1dc9f19e599e44b5de2632d85a6434cda26275a6d3e8d059c653e34c6493334d024310e75ac51e32cef4c87b34c69c7d1a11b2d2767b1323db2c5889dcc4eb1ed1ad34d93c324f6106699ed024dc2cc51b3d078325a3495e4b4ca2bcee7b4c882cd41bda62c4c9579ec3bc77904deeb07b8c851bbccacf4783d9861ecc358c643d8b1699dd1a29c7b0a24c47b46b4c9693e27d1ac34dc9c8e93e04f3bacceb4190e23a33cd2b3458432264ed92588c9a6cc40db1999a7633c59e67191f93b33e5f1d47aa44be3a2c427f3b4da36624151906d828434fd0e8f26dd626d0b0534dcea9f4156626c97c744f93626b3f7dcc41a5364facd86474770ee9f02c4eb317dd74a68b327e4e53e3a0ee9f1f904a79a59e85))
(k 8 5 12 0x1273cb24548a934d3626ca9ae9d4478ef208a923e9e30c54bfc7b3b8574f6c34da644d9d634c4db0e628d1d61d46d0eb69a051e1672d25aef4c842cf6759dcb34d8409d68f10b98aa299278cb0f659859a0e6e1dcb396a6426da60f3311ed9223aef0b177a0428d026367a3e4e1dc3bc21c2c82618516330b26a5994e4765a0411657a3cb38591d146cf77a652e2c4ef2270b216832cc77a1642d06fb1195984baccc63ecff4db0c588f626c1ff1d40a3c7b9f8232a745bb5d622d66d34289712eb30673ad328312d13d6651a2c4d89b232b36199e85067c86c244c6d192215637d98864963319a9371934f2cf1919234d375d8ea3d5265))))
(br 117
(br 92
(k 7 5 13 0x11ebb1ce8509747dce0e27727e39c73a263e8d11a449e4f64b4104eb551df73013dce6d9a91a39c459e47393cea39c73d748db9a2439e6a45cf51f131164b83ac64774f8a39c48bd3d1a2ec7522e8d0949c50719236d309f41c9d1e19e8b232970d3205ce8f1060ae7747a350b0507153c4491e4d55f5326a9f8291b0774485490cbb24e699d5033508147a146986344c7dcea3)
(br 105
(k 7 5 10 0x46a3c3a82bcfd1a7720a9b077a154e1da854d8791d48e9ce7781064f1385a051e651054f822d1a5309f82c654e139ada4ea304193c14999deb08e74cc42c2cef13479574fd232c49387b23d1b14f239fc15367111e2343ca1e7e49d1f739de49caf11a49c8dad8690d26d53cfe0a03bc7d1a2bf2747c4e1689)
(k 8 5 12 0x7b216830ef2c6161deb10ef42a2d4e39c93c2c4090b939e493a3aa310b77ac51e6510b3b962464938f7054f89f3bd051df195189f22d4e1043389646666b12363bccaa311793a7e0f73f3bc4d1e71085a0c971e42dc9e47e0c36902a70409c49e7b8986907b93b9e0a4048991f49e02e707522d1938c75468911a11b3d49c51d3d1e20c6791747a8c8b90e2648223a45d531947ac4a988d25a8f3bc4ce239cef1474f2473f1ce2dc8f39e0a42c85adddf5705b9b51a08736add02a729e44e4e1dc5b97e7e54c3ab3c8ba321dd0f3f829ed12bb)))
(br 119
(br 105
(k 8 5 13 0x11f38a343b93626cb98da1428953214e22a5922424f626bb7fa3cad88b12764a3cf21733d1dd1a07726ce28d12703ba1ce2a96493d1274d9c51a8f13d46a764964e8536cc413eed42acc4294627ea915240c84539214dc9ce264c8c404f2235fe2b2e70f2a7051ac89ccc67a26dda8d8d853b249caba4e54ee71452793b204aa21c5a1ff5b9aa36264bc3a8e776c6d0a25a2be36e713f978ff34d741ad35ada3e57a354689)
(k 8 5 12 0x14f2d14625a8f28d724bc89a8ca7448dc4be2653a5c12ecb32abc97a26192af0cf4192f51bec4b967139088312f5da644d5ce56e5ea305b932cf5dc2c2b72f5d8adcbcdf1396d5c4b8a9a0c1d48d5d8750eab973a8c57d2f51c85f62ec58b241925ba9d1211abb9acb62611b2d29c9692eaf08920d9e12ecf32a8e473f12e19ea30793965e57841b3d478325ea7918cf29c5192e1468fb988f649942664612ec9ab9dc5165e468a9b265a132652aeb973a26272727a2034524e4dd64e2464af5c88bac49191764c9c429528b08f11f2767a8c548a2c9c93bb7067332867a645cabc44a3e4759ea31722149a2dd2f89916112cf51aa42356e263194788f28d7217c1cefb0db2d4c8fd12bbab88caec11273898895dadc27cf25c8b921d16404895da154f1b))
(br 115
(k 8 5 12 0x19d1716254a6b2b2421732144c2c859355cabc33c2ee6a172a354cb5f6898b944ced12e48512bb85d5c2c5517f8a3044ae547350b933d53217dcfc4f65a4b66223e8b598b308f5c857ce6264fd1faca26564c44853eb325a90a2616d3097588892e62616e5cc7c67897598af5c94715eb92735944c4e0a0cf328991721a735479b4ee47c56da63dae41d50b3144c4e03271722c66221d121279f9ec49d1ecf2b656c5f9386796e4fcaf69ce45b85f69aec4d91e47cbb4c95f27aca241ccbe5d88f9dda64fc46a7d5eb98282beb34d10aa2cfc9b14728d7222caf33e2656e8a33ca35dcd4678cf4c8b136aa5f71b)
(k 8 5 12 0xcf2ec448b915e47ce3453bc9c4fcaa449362e49b2631928a30d125caa6361973d147429368d1729f2c666fb057b2d3634c4ca2e622656623c5788740b2d2e49c31c6c4592e8f23e2cce610e6f49d2ecb07b1173147aec2363e21d3e26f3147b4ce226299c4d7234c47c47d6da7211a61e408547d7e8ad32be4e514d30c347a16671344c2c30e4e12ecb53c4c9134babc8ca3c459a6898582ce4e1958646d143d8a2a05866f02d26e7212767936752368b0b8083a9dc9b21628c4dcfd8610c750f69b699945da661864306f89a3d524d88f0ea9baec9b8584bceb5d2664da3498a8c9da167b69a25fee5)))))
(br 68
(br 119
(br 158
(k 8 5 15 0xa311b7fa0c65845a8e42690b7438e72dd026d041a6c7f8bb9085b95d526f5289910e1a592155336536cb47b8b6438f76493f16fa8c6dce3ad438789733c8da649fb2d6644d1b50c89873c6c46d9e7bc4d2328a8677908bb46d37236478a35db9c39890cfc2433f9aa13655dadd020cb1b14650636ff3dc7b91b236b7378f78fa055227e87d0d2122644dce65889aed095ba0411f6f7ba42c9242404d633dee9936c741171b7399607a32ca32a869b9c95a871d4cc84739965192e818488f1522bd1e46d9648469a3c8510a23d52512bd0432c4ba04a233d531d7bbb4848f7319094d48dcee261cc8fa56ed0f247d46ff658991321b51eff26a2568d9cc837f83593739a0612b75d9230ef1f4244d612e708f368bb96bfda68d)
(br 128
(k 7 5 10 0x2a49a1439fc7ca3ae8a572a34678bb468970c68f5c85da354a0eb3ee5e3edcf3526a97a35464d4d31b49ab3def2d0f7408eb46c7583cc8c93c6e9f2f2364387524675a36811ea8c46d461be4654ca9bad231d73564bdccb1d)
(k 8 5 12 0x97897d0da66d0d2152351135dbfd1b2d1ee0f754cb626282f76592b1f6e751bb425d96235a61d472a351d97846aba34dcaed1418da171d176424d6216ffae8fb0eb859bc3ac251e216bb0df5d216a95bcb6262a75d00ed74db2d0a98988d92f4b91ea79963acf15369837d4ca99a72d65846b4c8591a32cd3aecb4da32dcaed7b83edceed26a3de3e8d053d9f1b3de3a116f7212e57699472a5a4bc4b576e77d846bb5ee4d51cc48e8d33ec59c2e5a3b44d65a12e6784f235772d7f82ee6b2d3ae168f08b26abb968af55c96bae16b789823b3546cb4469dafb51844d1eeb0eb44ca9b4d1f2d0a39692308f8988f379963acf216475232460df23a6d8e822350b0d332cdf5396bb5ef19)))
(br 114
(k 7 5 11 0xafaa945698d346bb4698c334e5e0db2d1a66f2bb358991d0ee34c9e8d3d91d27699935899068d51bfc9aa5e4d4939ed8624ea709e899ed96f70cb9693514eed8288ec4c9aa8c28eed899ec4ba2624f133db0c2267b9688d54b2def19042da63d8e7989d451861c9c30aecf6a51b65a0b88427b26a951b01)
(br 84
(k 8 5 11 0x9690e133a1cfd473125634e260eed3439314dd1351cf42967a22c9a972a396bec11a8f9683b902d343846ccc0c3335285cbee7f2d22a89a7f1d51c04468fb9ea2e22ca099f3f8ebac4ce324ac898e751d84428c351c64215873d7dbb45865a23e44d1e1448fa8c89a3d4aed4767a1dc4bdfe752340af418f847d06c247c8f90a22d1f758c851b0c5191ed39ebb4978a59888180875b3ca988b24ea38fb0eaa14675a27573fe7b1d9f91310e328a330c0461889cde02196811b6324048ca0421d468d22644dd6cfaa889b3c51b0c28d86811966d043a8d868d9ec766af7)
(k 8 5 12 0x11334c95a267d8d37b884b4ddb3d11e1728ac051a23c23e0a22a8f9ba367a20a8d15e36c6447cf5d608da2d0c7590f7dc6487865cdd1a43d3910f451d70969cf5da27b050f24660a6d2021466911e6d9e889c149ec05a6e713d5b842a2684cf5a6146414f667bee32ed45c5c1370f0f644d32d39e89a92d93c4d0b1322870f9e898c3e5ad38088b10f0f0cb9ea1ed30538859fa3ed39ea33052430b7691d0c99ec140a520cf60b351358486d4144b60ad380a65d649cd31a73d0ed8f8c63b5a6cb232476021db1f899ec3889776a043acd21a47e49cd31a689cf497a3b014c88e91d899c476b4d966d23a968d39ec844f5d614b01968eb1d71909775913808cf2023d3d9272a69765d5430d2f3d8ecd5eeb3))))
(br 92
(br 119
(br 81
(k 7 5 10 0x28611b20b9c8a9a66a0ea3ca3c3a93e0d239ce24354a1cbb2d2467b9097393d32d2b46c4c469a37154385f2423daa9d438a2644c54c6d1ebb7fc7421cf210e8f9749f9ee1dd167554893bdc95a5d1512e8fc8d02ed)
(k 8 5 14 0x2ba8d10b45c8436836b4dff3d1663859e3691350c89c6420647014b91b286ff24614a21e434bc2e8612f4395c844593550e371325e90897a5d9ef7aa91b40491a8645b3c21c4b917218984369bfe7b1d06d6987bc7c3bbfd1a08f9b51a3dd02ed4bb2c1d684a5e5e1b51d12e4651b36bb5ee49ceb04fc8257cac9f2124e4b57675839cda811d49e976424385da126d212ed2124f4859899f1d10b3695f153c94e8650c98a36bb25e1e637150bb9e93da1c748d90f11b43cb662e76991b42484cac0af40d5613270e74850b4ba4e1bd520de5d388af1a655d2e9d92714d4e4ed766d468424db272421bcdabb3c86d4d4679ef2711613585944dabb3acb419e3fe7e7527e55e172b26a215ef19aa89fa9c5490af79ec76268f))
(br 84
(k 8 5 11 0x776990a8728c3b91a51cb4486564ac959b4a396bec388ff03bc066a6d2627d9c51e04299495a3c873d24e17c6599851a3f339fc063ae70ba1751e5188d7dbac4644fe261d52b2575551d85f6ed16b8f851b0d0a214ae27d5f0776193f33a68cb1a627c868f3688723c4edfe6589f1c51e439689e857aac7c3ec868f7684ee9e44d4f466aa2cca332859cbc433fc34b3e7a8519632c40a8efa769c31f8e94f544af88f37c4ca0a7e9ec7423c9988525b333bd3457e26506773d2e8cb10b218ee8f36c9642f7)
(k 8 5 11 0x44d3d0dafb11d23b0b4286d1134951f0b4bbdc7d867abe0a11992bec20d3d4785da0d1b057583da3c4ae268d22649c23d5f3982c642128f46cf5da23214f1946c1425b1341632233051027315f1346bb517171f645636415da33dee4242c6838cc142360b3575870c84938e136c641aca627a7327a10e4aeb2e8e1107191c33d76a04f61272ec847f8973dc10e0aeb2e93d2672b76a05469f03cb4d0e1b445a05da25c6994742d2ef765842d029727b05041cf60aeb0478c8718e8c33692f087d3e4b0b90bdd0ab3)))
(br 128
(br 56
(k 8 5 11 0x77c948acc47f8c37b891c9489cd566246f777b8470a34575ee1b53613731548a92cc61966f7176eb0c33691359b866a4d47397454997671521766d70cbc53e6248dc2f777cb4086c9176324d9ce26c4d8c94390c429372f7b8f747c21e3e429d7191ee64a6d661665da1689b9c8c9274654623c8b2ce26eb19e1b63223c7e30d0e4d8cf1fec34f95526d66f79a81b536d324626c3c93f4bc8e4e177197588526d4f2aa4dcfe372f2366989ab2cca24f238c8cf32e9ea30a913f1973b32d744795191c654f6493b48c918fc4ee6a4167bdddf1d)
(br 50
(k 8 5 13 0x4b5f72f0cf96c4c69936e7045a967a0ba8b12747b4e3aeb040b0c99b867a08361a965a49c41816baca547b263af71922367ba3c9b091b85ee5739e7a34c8b3dce79683693641bac4f46d47906f71ce23def378ecfc479322a4d39ec5c4c8136a997cfc28d2367bdc408a9192cb52c3c46dc21073707943b2d4b159e8791a67b936184e19aa643853223d525d2866990b21d961a7371370b4c9b65a25c4dd2f23193270f20a94dcbd92eb22a6593221d0a4088f1ad531b042a3d920549b592cb0a964c6d0632464a6646f711b4788121d96a311e4fe364f5ce1531b14e47bdd92d38ebbc25d3124e9889b3a89b0bb27709e4208cf20c9ba6a6d70a665ae5)
(k 8 5 13 0xea8a8f79acc44c89b828a90b382a666ae10f223c7b196a90b7479e45991e32c4789941d04d37bbbcde10e3fc8cbbca9478b33da9420d52751523bd6741454bdd062a4eb1ee93bbc75d147f9de1b59259b84ee999a873aa4709d7350e6ef1d6265661c27972c142ccf61a68f54841cdc8dacd321decb3cbdd372d073bbcba132e109b70c144da2e10e2cd0a22ceba1cbce777a94da1bc3089906f21e5e73a3cda42a95520f6610a51eee147aa41767b984a952a149986786d6189bd45c3257ba666b3d0797788327c75a666a25e1d7359e8851972f3bc55521748c9066113e828cb7b87b3ca6dca8d)))
(br 56
(br 146
(k 8 5 13 0xef1ef230baeb0b777849cba17485c3e6ac37bcc44853e484215770b7789f2bc48d664fb0c9fb4deee1051b3dd628c0ee8f58aedde3ad333bcb309759b0dee4ac38656fb2167d847c2c95bed7669bbc7da1e21ec3a7887c2cfb3bbde4223c19e5547bdd5223c90a6c87cac484c34f84fccc9b73bec0e75dbec11e415dc2e421a70926562ef1de1029f0998bb4e0aeb10a4cd1e27d664844dd3f3f6989f04395ceeb32422656613c4294d3e9b61bdcdb4d1f6185ee3bcc34b825deec35989f1de61a5c7b92eb32e85dc2c5d05d61bdd523dcef1de45cf7271df551eea91275990f7d89749ca90973dc85eec3070932432c5f6bb36cb49a8eb27e67cac89902176b184836ac61f0b77823d531909b9ba26c318610291cdd6634c9dcbd533f047aa54f67bbdef1d)
(k 8 5 10 0x4d43ecda59b842cdee23446d15d75d1a625df67589f966e10bb25dfea306f5493546c4dde30c46bbcb30d31f73f98aa5ef2d11e3ae1e55ceb8992b26b137f91f085a99b458869a3ccb97aa4204da2156613e89ac48daacd44388518d1e196b30cb378593119223d9f3f89840d1428ccaa991bbdef1d136474ba3bc8ec7c9b4690516282c5cb311b428d332d625448ecfc479973108d65cb5eeef36853a7c6193ecf2ab3f20a59889aeddee11d625cef7bc750211e3ad548793f7bc7552ed))
(k 8 5 13 0x7582a51eeb58c7444d1e65cb4598e599962ed0c9192a908564a1eef9e867bbca9968cf27a67bbddafb0348d336851d74f2174b0a8d532d77bfc07927a8189a3c8da8d9e136d31a6cb12e67a8c761028f1925190b036a15935347c75d60d3479b46911347945659e65a0939765b611969b04bb0e3a49c9fb855d1971d76a05ca26d2723e0c26d278ed4bb2c3263a205da855988f1873d14647cb44b9462c50a44c36b24294570b47c7552f7))))))
(br 82
(br 92
(br 118
(k 7 5 9 0x5048c83b966268f0e751becaf88f85cac70a16283055b952b30e751841a351628c5d90f46a2c89946a97dc5c458971ee2643c7b25d138591322c89a5c1bc772cb2dee46c3dcac1d55240d848d91f8ebdd46ef)
(k 8 5 13 0x8d9fa2d211f6eb0d329e5e2368b236ffa0897097d3d164ba1c7dabea30ae3d9688707b4588b5b95d1a34c468d348d4e7d9ac858976588b14e970ae4b994f67912e1ada68736bbc759061765727a4f4d3464af172351639c7ba1c698c37b925758d321e1be5eeb1a6f723631a0e7a851130579ecbd6e7ba2d670510259a7e1dc338eea37f861a144f443a162667867266cb2322b1234654142acc369073761aa430d52282a9378478ded39ec85ee152852428db4c8da1e9091b898f6bb1237b8a99d9fe971760dabb7f9eea71fe0658daccd343842a321be5aff898486268dbfd467b88d9a61651b899ec46e26b7468a7adc69a1c2ec4648ea77fc4cf736a2ddf1d))
(br 128
(br 114
(k 8 5 12 0x672bc2674144d0525f1953aec878f685a662a4a30eb0c43cce22d7611e7726c83619343082c88cc4e2e7b5d84788f51ccd86890c346861cec9bc6c61c8e0a29c77936c7152c309b61c8dee30c488b78b88719e5dc5ca6831055d8a942cde3dc7baa51646ca3246f7619dc25c3dbdd869b2686193429d33709e44892370c145d87961a35134d1223c9763bc5da347ba6d4e1e447ccc639746a20c5d9a44897631cbb37ccc31e6620c5bccee62ee3217683a7a2c3dd0649c7ba0e3223c6d0d28d3b8610973dbdd36c32690b26ac31136587fa8d86a90c75384cb1d87270ba3fca1cbc7fb0cf625e2a5fec351aec2ecc231c51aee662ec796187b116992e84bd4ebb0c2c346d85132d)
(br 142
(k 8 5 13 0x12711261cccb323e44cfc4498689be449e82266895d887116a364844aec478774c88b2c85d22699106a332b267e22c928a945cfc5489b97a656610e891363c89e26d1e48e4ac97cbac6388ac8c2a4a7648a915f2317691cde9e1375d9fe81246598c743aa6831b9e92731c938939e4aa89996b258f2301e593275164aeb035aa5921936b53a9f1b97896a6422576eb1274b5332319e112b731d331b51bbc57ca728a53c9d924b49749c91a6d8612e1539ad05d610aa9a0e3629e46c97781b5323bd1626b4167a1566515190ff48e32264a711253d451b7787946d3685638830c323e3233cc910e9292d4cb1cc33b8fc8d11e7fa4a4cc64a0c8f37877236cf4588d6196430843b1d4647a24265861468986d999168f0da836499552f7)
(k 8 5 13 0x3e54d1868b9d63e51787933266c7186e71f2eb029cf6c79185bb3dd6167418dbbe5b2f1de9a875b255222f3308147bec1cf17268a91f6ef44d351a1f6e70c3998c37dcd4c726e739230bb26a0d5218efb9abbc20cca3bc8d44be65aa32664692d2367b638b707944a2c2256f0f14717045a366ac30a322c51aa576fb7390f2cc43d4564be5d645c106449e441a8d7628d8efb21eeb13627eaf448a73ad9e9b9554b58f231662bc5baed1a45c51d3c599b65e2bc6786f10a8d5baa6831b77cf42ed1a09991bdc4bd32eb59853c4c536727091926df614e4c9b44dc3c26e7a8591bdd8f05)))
(br 68
(br 158
(br 118
(k 8 5 12 0x82a144e43da443da15661ac429e41e657170af15e37d7e6645ca9908a92167f137cadc1eef94894623eef1f246c5c308f9379dd5ecb08b0858cbdd6622628c8f11e6fb787b9be721e50ad37c90f46433e2647cfb2fa8d52c30f69183d83dcee430f23e485264b49e0c6a19e50a28d53237786f2643d86f42a9c3d83ba8c7b91851aa636ef1538d84dd0437b4c6993c469273999b2dee484a326690b2c519963be4232e6f6f0a3468cb8cce49b87977a1451aa5f6c7)
(k 8 5 12 0xa908b53aeca792387bbc39e2653bac1dd46146a9458a90ba8b5d8bb28ca0c4c44ca30c9a1a2c43cd6831b77bfc51919126116a789bbd9214735619190cb6398630e32a311363a2e7244cc332459944598a763a6c618932273563c64679352832151592ef4283fe2646cdec70cf2833337b2c658909dd46c354bdc29d762ed37958a7325d610a8bb4c51576eb1764de2f2b0515a717658a763c8dde11aa9266c705191ec316ebb459414fe36e71a65045da0e36ef7f8a309b41b2428d76e726a5483fd3746d07410f92fa8d7609ba8cd2f963bbdf7151a61468d34c69a2d76106c915e2bc5ba1d76817585bc3cd32724d50af710f5bbad6705))
(br 140
(k 8 5 11 0x51c659161ed86152519273db0c9a29c31ea287b0d1af70f759875abc106579eca75d8f761b951b050aed1516146c32162ec5da9e26ef7f8b30a363b24649234cd8e6f10aa70a38999e215928b03ba158e28c26a15ca4e43d946e5968774c4cb0eea354b0def1d1863bd8e30c598cb728b7548cb0b745cae670b898b710ab327e938c33ae72e58287509e20546ef14621451b3c3dc3dcac308b3d8a742acc359232a4de458a98d84f3d9231531b5187965b1deeed)
(br 118
(k 7 5 9 0xb31f28584f3c8f6c71277783bd1af97da8c778ef85861b4c6190a1a74116e8daeccc23ca361c9df313216235ca164a377842c9c69a1696be5860f68b21566475450a34993f24d960cb3ccb49f5d196698cb28d1b390f63bcf9a0a158ef7)
(k 8 5 11 0x46cfc99b1c4ce7ee714661bec538d30af51bed0bae8c723639df6a396bbc1dd8628c539febb7c88dcbc63863a2cbb7f8c98dc4c8d8c7459f2a377826546cb136c30679933542acc29d9614e854d865d76162145190a939ab1c14f45c2c9199353ae8c726aaeb250aef1963b8f909993d96c73791632c3ba8d86a97bc7434c4d28e5a0832be2e51aec998f61ed4ec74691b0a39b95f29c8b28e5b130f625a8b51b1c489161ecb6152859b90f4de5e2a5370a97393f9bc4c1dd5223d1b3351b0dfe4bc3bd4629cf6c724e488a93788d53b2c4b64e2153628d1a246771966f54b0deee5))))
(k 8 5 10 0xeb18631ca753ddeff10b6186d6484186d47b267e14e2268f45b25de2728b32d662cc3692533c8ca3226cb63bdc758f7638eb246c71662dcb3759230f645acdee6dae8a70dac9053c8deec71ee08b639b672b39ec147792763885c4c5998ef79685bbbc7b865a0d22b307977813cf2f765b1eba041cddee5bbbc5b90532d22b320a2ba6127f397b90521691bdc539e4f6c7368fb1eeef30c99a7e93b1c2cc59a9d8e16713127a9c149c966545def7659b47d8cb59859a9c859eecb63d7502ed))))
(br 114
(br 88
(k 8 5 12 0x5991b9f97e23c9b67b9c4289b67bac988f607b46bb57e2673f25a599532f0f6bf6188f0eb4ba6c2633742aa59ef718e25acf54812e91b0cfc99a6c21472a9619a6ff0857688f1dab348d861069923c2cd324cd1f3709923e6e1de66ff67c2c46d4626451c6e6e1064ba64a39193b0a79dd4442d3241cdc4c5263d8934c89341c8d8eef13626d2226cea0eebb2fc5f8bb2fe46ed29c5d906106f748a46c3468cf51896a5cbf2ec1dcea988ed1daeb5f8a323a9761a351e59)
(br 68
(k 7 5 10 0x3fce73ad133b4bb1137c85d7b8f98bb2c5d9310bf4c66af7073989314d666ff61913226ed0f98baed1e45c4bd13999eec365a342e8de28c808ef1176986975760ff86a448689f7b84bceb0d39a2c4de32ed5f88ca62f707fc4ceea307f9ee6f9b90d1ef19899758685)
(k 8 5 13 0x3accb0deb7070d561a85083458834642dc97604ff349dc21dd628cbebf1963ad7e5d9aa343ad1e1969717eeb3b83b97e5f176eb418bf03ba2d7ea31467bb2cea3bc26e8f28b3c44d765fbad0a21ab716e41b2c5d88b5fa1a850c31967710620d46bf2f8c34ba3602591668988eb2c5989746b0dee146b708b51afc1465f25d9620c97619130e6245355197d7e8d8092323c61c4c61a8c11f13679d61bc23e26cf9bafc2dc4fce7b0a645ba156689946ef14626d8626f33061cde66cf5fbfc4dc46d672f1970b17e8567822c9b9b88b0ba5fa45668561bde1a65)))
(br 118
(br 92
(br 58
(k 8 5 11 0x3dddeaf0ef3da2c1127308939c3e1611e91089aeacc59c96261225751eef7b9b43ace78b88911baabddde42c59bdc77abd96119758a2badcf1712744835bee2aef51a04414469651f9f88d47dee99837d1432e173311f7b88d99d74e62348ccfc4de1617f0b37ccc468a31beaa82c6d7642c8d1de27d122dc4f9ec8227e8f40abc7788927f197b875a469f82a443ad0246d3e27c56ce6893ae3ea393c3489822eab0f4345164e599d713045bae1abf8592b0fb9fa476105067e577bc7d150e77dc5d46a9)
(k 8 5 11 0x205762fdf7171521ee622243dd13379f8399ee46ef1235f857adc49e265f9ee3f0d05fa2df617c2dce6af0f68b15e4f48fbdd96970cb4b88dc4c93ac458a124fdef5d3689712ecb40d55de6504e67e8b17645a0c48c5e1ec3dc8ceb40abe2e1d6b71225789717ceeb1057c9e7e91891abd2f1f86c1442c2de16a99588fc1454a0a5f8bb22c3dafcb258bee2e23e3ee1e730ee5d86d1f6af298cb498a19ec4b8859ed5f6191ac5df15))
(br 84
(k 8 5 13 0xbf3aadc46522122bb4783998e4f10e61a6c3ed36bf9188caec5b91622d1e41afdd60bf8e9459e85216247131f6a308b959157c8eb22afb9fafcf7aa885b4c859f25518e4da465a2dd592162ec48926b7898c7519ef558687dafc244eb85ade3211ea78c34da1c7da8c459f6bf1f64d8fb1869b1365d8d3478fb9fd650e0e67751c345d92230c9118e9b0f78eafe4634d0f1165fbdc915993f1ee8b8bb2fe7f391619fc95d719429c48f893bbd8e1651e34d6e30d1f11b77b1c206268f23eb79ea2a2dc486263bd176381ad5e5fc2d6f0d3a85731c4dd8ef70fb39a8c42e6ebf0ea0b727d1416f1b39a8c4cd16bf28da45b8c3518fb5f91d2449088dbec146771bd864757ef7ba946833d14630c61a45f63ad13859374fc28a3ac723a4767e4fd16c37b87da8c47666bf1de4f61e5db2c650a89)
(k 8 5 12 0x5f1226d23a4759624f2325d02246cb0f740c76bac7123050e21c6a212e3bd232fe4f3b05fcedee75cfeba232cb11993d752224642d7ec71d631d2e0eec33887b25c612cc746588332cbe26d2e91a287712e59041b1cca9182c344eda67da162164c5f6f721628e469377847cdc20dee8d23e26e9747c2c46e3ed3618eb0f22cdee75c2c758737ba357e3dd0d0972d8973c87bc967e4188dbbc82cfd66c78c8f9055638c317efb9f842e2af969df44b9231233b8bb8ed3c8ecadf279243050e61dd1e2167ca3c7b9a71f23a44c8d4164e69cfd862467d89c126ef27e626d06d9f91b48e9e95a9c3bd2682acd8f0d0ef22624deeb38e859c743ad518ea0b3b8691d36c64e285)))
(k 7 5 10 0x3ac3ed23a89233ecdac70bf1873f25dee29dd631c3dcf65948c342be7e244af2268c8932268ca0ce28b7585f1d6464897d89153a0c3da7e215d62ed867712d3d9ee09f3f20c4babdd68b8687db2d3eb9))))))))))

def rootR1 : Nat := 0x2001808000000000000000000000000
def rootB1 : Nat := 0x1028140400000000000000000000000

lemma r_bits1 : ∀ x : Fin 216, Bit rootR1 x.val → x.val = 107 ∨ x.val = 108 ∨ x.val = 121 ∨ x.val = 99 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits1 : ∀ x : Fin 216, Bit rootB1 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 120 ∨ x.val = 94 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell1 : ClosedState 216 (rootR1, rootB1) :=
(br 130
(br 82
(br 146
(br 147
(br 79
(k 7 5 10 0x2e425522c312a48572931621fa7b275729707b4acd61026b9e895b2c7b4a8cb2432b3e9e44852a4844ae161ed26b13eb4c4a9724b5262e4f61626d126856989321436b2c4f5727b3ca9c0a7074ae160f263538530c6a7658a71219fcad26a1)
(br 63
(k 7 5 10 0x1bc80c74f915d3090ab10a68092a245391220c6c916265aed7d1e0da6f25a7d8b11e4d75f53b0c274f21875f4883eb24a142acc2c41e53a58a9c37acdea184c325ab11924b93a275f2a71622c526b3328174f2a7628b10a74bd8476c85012b28d93580cf4a993288897589b52a7b)
(br 61
(k 8 5 12 0x51ca70a65454e4709d2c526485692a36753b2c32cd6172972f62026d7aaae164f28e5f13a2c431a45921acb96985cc2c7d93f1632d9c98c1f5115cb4d2e8f18a164912e9610912191c166969a8a6c1e42489765e4d462aad110f214ec54ea0462a469e13a8112a62a443e4ab019e81352aab1022aacc2648e44459c04aa62a9cda6f13f0f51f53af909db4d1e0b19db4cfa43a38ab4bc3092b2f8c93bd7c23cc61dd8a18a812c4fa4d6026d858d31a68f0fa6f4988098b4b27a95901316966f2421b521afbed4eaf)
(br 73
(k 6 5 9 0x11e55c043688f9fa844ea565c8909755197890a751e34c484fa6f0ba479b55f0b2f611cd320f21658772151e1a65b1e55eb114b8e84eac51e1e4699f55e34ca714f01244558ab96a84def9)
(k 8 5 13 0x1421e4ba1b45d3d65e4e413a5da5cbc9686f7aaac52ccb2ad32156952eabcee30c4e8c65454b3b8a6974df2f4b84bca74b5345852bafce418c7d9081bc57d76427d9cb4c1432baf8d30d357d34c6cb47c2c1335f3b9350a157c869a0fb191a7211573f978afacc2d9f6a31f665a3c69a5d620b68f0b13e8ca3eceea329652cdeb37cd1c378a5cbc4890a6f558f90b103ece5635f2fdbd461733f1562acba0c2ab65cbd2e272b112ecb0c6021ce4c69137b0c4a9115cb4d1e6b05315e1a66d3e98d1e069a151f5f0ba658ab898979d96153e972f35890cec80aac8d9562ce02536a31d0ba1426d3c9114853942b0c5993d358d37d94f55be4dea7)))))
(br 159
(k 8 5 11 0x7b1863e8b150a14971ea5791b9e8972cc27e36a1368c913ea12ccc33fcd42e4c225cfaa885316f5592f2909f42d44559139c897a899494842ace9225c9fb0cad42fd07b809013092b0ce80984935089910295ce457895a851133a026155b1446c909855e184309ad8a4e461c6c618c39ccb41ad2eb10ed49a5b214a8aea75110b14ec85720ca21c49abcb62575d06d439ecc23e44fc6d0ab1162968993d50e1631b4ae8ea8c84fad3)
(br 151
(k 8 5 13 0x1613ea042cd0223d622c5275d4d44997f859a629f7734e572920e4981ec598e6ba629a7613ebe4bd8a6c666b0108f3e8ee1b4579f50223253a850a284a79b66b511ee29c3ecad162ac9710a25cfaa727a06745a9d0aa1a8bf412aabbd86f6282992ad35896f18b01149b086b5258a0f27b29e4ab4d6242e024fa58cb2d2f90a59ed6205b61dee27493f44a962d34bcb432ca4a8f2b097a6cecf728e839070de559ed0a41d2f631615b69a4f850d34ba5341f69a9313e2be9aa723d2e32534768ba25e9b3b29a9dbdca394d41d0a51c618c6379dc3e93ab94bd8c7cab657496db60e0b983db4154a67b5753f4b8597f27651ec6612b6af93283a5c5760e5f56dad9071735b658534fd2da721)
(br 167
(k 7 5 11 0x48ce4bba732b13a4f8c35853950bf483814eb1699011469f62d2e472d0c5058cb52ad39c929564850956998b399583f6b35b0faa88b37e8d3545ea7f1868e93ea72322ad8a07d58cb5a7390a1618a14f8d35883fc8d47a8a16931b18a30da630cde3140f2cb4f91961e05424eca6cdd3d10e4a94e0a63d9f53ed358919888d31435907b379694fa6b2315f3f8ad9227f618314d6911961e4d6a74fcdea303)
(br 163
(k 7 5 12 0x12b0a4c85665d1f689ce442d7234dee3e427225e437785ae45465a09785cb692b1b7a3c9c94d908909bd6606f14b9c9de16b37c8854e5190f74284a9b4f67f58d7c42c7bd852225af9808d3156771f26f0de1627d69837a4481629ec48855dfd2b7b862cb6475d2790b4ac91c6c576327cc84c203d9ddf26f0f6ab34c69c6c0f6d3588c57cc8c588d33143e58a7791d9c7ec4e72af)
(br 155
(k 8 5 11 0x10af91119697430df7392728e8f9232cb47562217396186115d8e9f26f6288cb0cf7bfa3c12d5896d963ec62cae72b182da7442d8649a860624461c648cc852d1ea61a3a918f5142fd315f33910b61d44de40c54587210a89f5632314e8c88590b49c0ccaf721656e7a22df62c48b40e57393fd7c4a88553895489031ea8512252df70b23629cf23ec654212240d970b0a33e92e32d431958895c2c53bf49094d2036140c657224c45ae424c3682e9b4c28b53a858a9f)
(k 7 5 11 0x14227ca335126578589195985999477ad9eebf2314bb792129723af8f92369f2236f2c288d7e7b3b27208eb1696af2424ee168e9bc4e849a84b64f53b564de2c5a69fb7cac2ce9652e721f22458b399d8116a1629a7399582bacb9cd7c52458ce6bf2b2be9ccec80949858a14f90128480a7d2a7c857cfe284df0b5987b2930b15f3eb4d634b96939039afb4e4307)))))))
(br 140
(br 62
(br 144
(k 8 5 12 0x15e5f1862bd3efb1da28c6990157c9df63b616053b0e9a62eeeff1db478dce4698b91db497f8b3bfe463b4b907b45d26be57c9c9eeffa68b90af1ed4d2ea9ca4bb68f2b16652d722bc95a463b7684fa2c8d93ea6a9623cb9b1c2c5757222e9af76189322c45b4c5c9424590b1b0f2a887b4585d69d2d4f2f28e5996d16623a975d538b37683f94b46d4f7761cdc3d85db6869c542c62aff7d9372724e6c2456db5f1724554f2f618852de7f8ffa394f3915e3d88558c8ddb3b)
(k 7 5 11 0x429e44f8a7579034989f0c6a761a843f89c945461a64142ac40f242a2b49809625908580814e41a7a16b35087b12653d422563b17c49a9da685589b43ec9c9725b478875986b2e435a345cbb434c4fcae76fb518610b69d0d31f6af9c84ebb4be25d72274b313a59bf54f3b027abcbe493d84921612b475fa08e359cae5a604751abd1a6125d1681))
(br 83
(br 69
(k 8 5 14 0x29b353f44e9db21049d2dfea386d0ce1b59261142857b8648ab244d215f4d46ddc348d3a6a7d478a93b1735f2bc5353a3fdda7b1729f90cac7e8af4691d11b157fc4ca39fe2029f2774b2ae9f1b048a3460984fe25c7bc751e21436a84429e4a4c6d3f37095a84da4d40cf2bbbce4c21432b0b980d350a14da488f33ce45589f23a163628436b040ca614799dfa3f462d34339da6d1da5986b19e9a811425b6965ed4ba7cd45797b4a69e2ce26a5d762a2ba9d0af25bb6432f)
(br 61
(k 8 5 10 0x2364efb18a23c760b28d33cac2c88f1d9534f4a7c8e034b19623d01197539389d25cfb91df44e6021642ca14a5a5e5e46c3f93f4b2ae4e0f2c51fe4b893589964625c53e47032ac4064612e4eb064f4b19d44405fe52eae4068e23c5911a48490a75736f08d57dfe6795880d2ca6880d9e962574bafbfe4640d011925904fd2d3a2755f219397c9e89d60840d3ac50657a8c54e99d0228ec108e3d4de3c83ca748d7db144688d33859c45266536847966652c83c902a6a741e48232bb6433b)
(k 8 5 13 0x244a499c40cc250b2c175221ee5d50a4c2349d3584ece435d2ca9c9e024443693b012984b93e5109f28b4d821033698c979f6358b9444a2d3478f7163395ec91a6f030deb325e1daf548b4c8e830d3dfe11b15143393f65eab33a043ecb1a392b3583489d90bd44de02656186f12265285667f0c37d89f3584f9ad261bc4698c4f903469ac358c5469271ad3e93658931266b12e24eb149b2ca62448d2421651a610cb197237f93724c599966fa7c0cce12ea10938089325d426d0ca468ab4b846b2cab4996430e9b212e9e425e5e2acfb9e89386d2377797865957779bd442cc8e6997c619278e9212437d76cec3f8c134c48aaede30c545868d18697b4cab33935ea2cc931664ad376197c598c32ccce4d5273b5c8671bc1bc53e364b33b0c19e3a12caa2c4feb30ba268fd61879297238eaad4285)))
(br 118
(k 7 5 10 0x28e49c9c51da6187378d94d081a6abe4e8f065a04deb31ee0bf391868f9b88728ea597c93a5e24e735122c22c8137acc49c40ce52119d5e8f659941ec7b9168f11e8894411c45a34d628c8b7b99d02b9)
(br 97
(k 7 5 10 0x406968b2444051622e42b926e95842a744ec864e49da68f29e5251e485739709ca3c3c850a34b9a6a7e6e2364d2ac4eacc46d1a524ba8f13b0197c2c4e5164d50a4853520813b3945c065e1168d11d50a4279142859bbdc257399b9494069e195667f)
(br 125
(k 7 5 12 0x850d390a7422d028d5c84d6963067715629ac1b5427f2770716f18a051a6a05732b46cd628450ac5013fd3caf91b8088710b459bc1171b7f97d722563fa168b11aab5089d57c40a728dd248dac51f4711e406422ac57a846095e5ccad1a23c5ca42515882764232ca2809ad3f27)
(k 8 5 13 0x14728f358ac4c0c1286176f8aa4222b6f24d961420deaf6591d485736f7b94729a0e51ab97fcac5092b5c89d908a12e450b2e2a2844ec8442eda89c5476296cb44c898a17bc752642c4d0306ae937ec4c8aa727b8a6bde56b933cbca3832cbc9f49a42535ef371019a8559dc9f142609bcb208dbfd42ab0a19baccda32c9ad2d370b62e6ef2b202a4860a851b1b0f75dcce28e5ca5e172939bd7582fd3090126b4b4dc50cac20572fd2022ccda51e931b42867172691477e89365a032f20220572479a60fe7e8ba6f27a6d50a7c3393d0fe4d508c1658512573509228b04214d6815ca362b4f))))))
(br 128
(br 147
(k 8 5 13 0x4fcf906f59c2c5182ea849549b041ecde3f93562a5a2ac3e8f6cb0ff8d2f72d0fe1ecf996dccca46cc51f51d7a91d3e6d6a712e12f0b2e8f646c4ea6b0b132266c283de65e2c28dd14a998c9e9541f24dea72d31ce51e46c2b3614e60f0b4f8af9dc8e94b23ebe652a21676b7ccf4fec30995868a13e9fd552306f51df257cc33fce4478c53b87b53cd53a2c3354de5a16c51be447b0c57cd69f0a37c93e2be8f27d86630be29df20c18abe5867f9ebec445861373c9423e4df3d1431d608cb06f649ec658f7535380f6a79aa7429e463ed3e9f855c6ea72d02754e814cc758a14e54ebe2a33511e3154e9dc09ec2966b53b0cff4f)
(k 8 5 11 0x4bc53c8c9188b48e2b3d07dd8e461872f4fe2613430eb6658a853a6ec34bcb44594b293390cb3723645dad4e47423cf71b0f723a78a7cb53912e526731312f37619211664dd87131662cc7fa9ea73dc8e6a7f23a26e2044cd269e4dca8a6f4f7bc74b082fa55323044aa64ea156a70a79187b0f2ab4aa649f2da5853c8c368691f64bd4e6d558af0409ee7eab4ec6c4a94944d4e156286931ba794f27c53e362df4f88d4df72d9c822c979be9b611351233d9de9a2927b27e5afb2462865a0ff232374d5389325ef93e896c6c3e90e8dcbd174f8ab14479074b9379aaa64de3a2cc9787acbe72c38d847a9a0b69722d63838aba965d4e4ef2f3ee430b))
(br 122
(br 144
(k 7 5 9 0x1835d1827693f305f72726e9d8ed085a4a6f534f87dcde6a1eced0f2fb939fc768b0cfd496189f9fc1ed2f5b13e5767265abcfa0c3392bc95ab6ed1074b84bb0d4760cb52a18228f5f15baeaab2f20cac56e5e0ad99e5e819cd254ed3)
(br 141
(k 8 5 12 0x14f24e49029e4f4fb08ab53c81a4ea75097434d4e818850fec324e3786098da6a74fa6e4dc8ec0e9f510922f2eda88618faff1da1fd873f2f90b12b96abc978b393a166d4a8fb18aa318aab216c39b84ab044e90a255824114f62a4e49d2a057b4cceed25e7fcf5029ad844f96619c97a4e5d4692f0ba9f2ad8a3ed3724e9a974c6a153ce411a6f18a69d6c968baa725a2548f248ba7fa79750b161bfc5463b4f818314d33e8d3535f634c1172f33cf4a8c754e8127a4dd4f96a467211a69a9c4ed4e9114e235235111a4fac50b49)
(k 7 5 10 0x1633709f968a19cb0c969559495507b60a5455cde7223c55ce5db270c53b84bda66d5390b2165351b4b14e97588234db4f18a57617372169750858d240f7513e8214fb51a485a6a34b34d4f3b819290b149b2c58869b04da27a9cb04a7d44821633d0f942a7281bc86d10ab30deab50a9e4f1d)))
(br 98
(br 125
(k 8 5 13 0x8db0ca412b2925260a7e36910fe9f93d8d9848589dc465644c9f9aca70a7966236f26e10e55cfe275326e57c2c2467b6084acf6c1247619d8f65a44c28d3f3713e27d493fd3c27eb6a389f2e55913b139fd4e37390539b4379f4f61ec518a183a7c3d8608f67f4f96c3b87b60c2d2a25642d566d12b85abc53d5e2e9822bcf67f0d63ea8d1a28c57c2d2210251aad0e57c2166f2bc4fae657071071fd3e0fe7b0d65b4fe8d1723fa7e9a2349f11b1343cfc15e37a349f07f46a544fae6561fd478dd3d17150a13f53e4ed3520e9f85832cee3dabc699554acf69f9c87d132a70a73d84fa3546c1285f327)
(k 8 5 16 0x91b2cf6af26e2de6f8887ec451d308fd25e8d34cab25a97a3a6f0a1ac9390b94f91aa1a485ca7c61e8f77b097127229c44474658ba8d50d26f25b091206921bd7227cab8d81f5729f12240a34469965cc46c34d8a91d06627cba4888142ec294c56ba8b0f63b90b0f27712785a55261bc9b8de6145822cc2a144556990ab8a8796089f0594dcda8d888672ac1bda66b01be06814e9ec660ce6089188a4c3053a7b9d8670ce3ca4c37aad424dc9bc448891b3066e61156234694f881978205a655d3c57d55a7cbe9b1545a9c9681b65a659ea564fc95cdd824892b2163ecbcc24f494dc49ea52c18a83f84acc27f45a840de8b50aad3210249d2d3cb2cab25e8b0d64592755a74458fe13a45ce45467a9ca5b5d97cdd4f130af4091323ad32726127f150d36581bd97393092d8884fcfe2b4f4587712a1be4e9322d3307))
(br 92
(br 131
(k 7 5 10 0x12f45a5449a22f711176c9c4b87518d4625c2ea3e4223c8889d90a2dee08ea7b2f37a2d26d32c23068a3b476d4e720973da3c9f4e49c83e93b614e64e2da7d5365ec39095f07d959428b1a6a688b5bd2f61c86930b)
(br 125
(k 7 5 12 0x9b95d9488da173927e69a161fe8b29ca6c2590855389729e23350adcfda685c849a8559092776890b4ced12e4dd3f94bf49a8fd24f5d4d453dfa819ca438bb09049388d05f4aa8c9ba2cca0a7a6c54459576991542ec33929a6989d27e172195d7c28f1b7e9a64de1648c4a4fda3c6e9e4fc3d8a750a2d1b1625351b46b4c0b68b3e93f13e8b5094f8dbf4a393e2428bafc2e5749)
(k 8 5 14 0x3b5212c22ce2a2063a9c853a2a5508b37a7e22d3e29e430b337a9e36214499dc4b9f429d0a2b8ea8692103afcf445527af9bc3b8a71dd8213e934588b26e9318245d7cde2b88bf44788f22e6e1f422e5e394b88522c553793976c2c1425994a16444b8a224e543619a9154fcae8939fac442d86c114e26f3d29f1545c46be42e3a32c0cf15b0a2c5381bccf1521516a127e85ac6928d162242429ac12cde970d68590b9ca228f618446ce8512c1218ececde930de57cbe6b5386b0c39f97c8eabe474a6ae32197885ce5864569e6f45b4c0de234b6ff474a4cbdfa23b39524a493f27435a36733549c9aa9222d1f0b6191b2928d0ff888b3166a1a4bf497c9d4f13)))
(br 80
(br 158
(k 8 5 12 0x12f53be4c346c21636fb1161166d7c9494744e63b13a89fc30e06579617c881a471b23651d5f15a48a714e932731d1264588b5e6720f9609fcc3162932dc56be48c5398642c4ea28d04fcfd399592f13eff4a453d8629d3e94bee365249ad4442821176922acaf9cd749c8a7578933ba3416d3f4b91e2ba9c8aba8cbd4ec315657a922ae722aef2f989bf4196b13e68e1968f1824292b474a621442955661e4a8a15566f19627c4793ec37d98d4e06f23e26a70ab7ca652623a991f231accff27)
(br 170
(k 7 5 9 0x13e4fe3a9cc9c4288590a7249c579f457c753222a8b61c2c8d89fd350b8a90b9491b1271542c49e175d9ca349c84e65e8b8a9294e44ca4c8a891ca49fce6ba7d0a761a364f131218e8a8c744994945c551a22a42acc8ea645365e11b159d8610c26d0c28d9cb0e1632c4989365a644f89f3cb0e4f07)
(k 8 5 13 0x1167716645c1c1de36958971f67713e7f96cd43f87f24e2625a932071d0a71fd16498932dc541477fc6c23caf5869f15a68c329f1596cd65630c49c5424d975183a3423d864bc55a64c33b89f92f1313e4fcee30e9f1b7d95d234ada7e4fd66c32b653cb38190b1b14e4585399d1e10e7e2bd3b116619f51a29caf4fc544b9662655625cb32ac86116b33f82acba8d5384c91aab49c7656fd25e058dbd2f2d51df609cdcd1630cafbdcbcfb3b88515db7c552112e4568e22d6fafcb42273997abe5615757cac4ee9a276a594b47a2d5f1515913945d7e5697cb60f0b)))
(k 8 5 13 0xed40c2cbec8193f6982cc9df72313593c4c4ed3f93c1c092931f67b58982304589825b8a8b0a56af30424d5e1b63624d836715f3d8b12489327c8db0c7b40efa7f9387dabc4c96157c4dfa040b05332f11561d652709929e36fb0f6256fb8ac1da7392068d8fb8a91b2363ee2aaf053bee464544e65b371da2bd165b95d7d1a12e55cdc4584592efb9fa3713182578b655c22eaf5f9b94d7f9139fcadfb1110b2268596d5e44c46c6c28c53aad1a85c5425efd9c8519568d8adc4ce22b610972ecb477096ce636d327241cba4e44b60e5d61c2d224b495c549591b2368d6189ccb5f70b23614e4999e5648c19e571583b4d6228e19c5576cbc40ada969230fe9f76cfc618c38a8971875b96c1c6593b76837861699f42abb65e7d92d1a62bd17570af459872f83c2e4349))))))))
(br 70
(br 92
(br 79
(k 8 5 12 0x22a2525cc112e30d832727e22ca212639cd64627f1110997a7f49212a0c752e0e68eb0c1e4d61cc398af2d9c4389ae129305135862cd6168b6084ebb43c8de3b4b69312e24ca7cd4608e2338aa2c17d1647a460e2934b84094493609cc3b2b11e23c48bfeee2049d922ff2f9493dd151431d13a6597e462449d0fa6b1091da79388714ecd6934b841bec2f8d638a2c21c489ad173506b9592b88a460e2571ae6a3b26a4dc35cae121221594471071ae9e5169360c6424441b052642cfa42d2b20c5f7690b618959cd1615c4addb0b1162bcc14aa4e2a1db0b08f9594f3e8790929776a4e4f07)
(k 8 5 15 0x338f24bcec8aa2c9ca3220e97389229d13b222409ed158c93b42c204f64f67f2783abc4788f0cb4f0ce3cbb5264a43b527070ed749644a63229ced07d57a4e561da930fa20ccb1c6320718ac24ed3babe4615ecb22b413eced83d24a2465072126591e1967dc9ca38712bcac3ee570748ce620ef741abca72f89d017cfb0b40abc25616e7b27768651549121623d6593bb6769310a38a9cf608f85bb4a714ed30d67f907164f6511a6455da08a658490914f3b7fa4d2eb10f611f0b4b85f1833d12e06b45cad5d609bc4b91983bb41ad16ff23245a1646507354e8511f68720ef7093c1d1e9ac2d424ec8c92b258793da5c4288c94f88a147b22897a6b190919aa232ba6c554ec3))
(br 80
(br 131
(k 6 5 7 0x3fc8a9ee32cf7918239cc524de91c7532af06328cfa0f7519f6463edfe06a7f28c3f87f65d3d26b1)
(br 145
(k 7 5 10 0x911ee0fa7f65abc2127f5389ebec2133525caccb57a6481a4e3b93d15e969447f9ee28d4e18d5e5f3e8e90be57a645192646e9a46e6ea78e8fb0be1fd272b149519f695c6612b115e27df61f719106339f6912564cc742be26554ca184969ce5619e330936927274424e65399c4268e53cb4beab)
(br 96
(k 4 5 5 0xf70ea3edfe9905f8c8cb95913113b1cf532af)
(k 8 5 14 0x2b97483126b10ae4985724cee15df615c813fc429174712784a4e56ab038a055e20ca4bfd8625a7d1643e895cb6121067d1c90912b849fd26465ff495892d2042055e7d4244889597495cb612ab13d0faaf6590226aaf4f8fb27d572713e30c4faae6a196762daa755c55d1c46d633b8c85b156771873589bfc1872b49d624d42e92217613470e21c4ea5755cfcbe126ab25623e32a713f9592b8c827e16ab2c6c2fb14e2c616c30fb588a74d586257499e844e16c30a2fb3b8a7aae33812928985b4fc58a4c85ca6571d1865786555a446190b102715788321693126715892b1268126a8ca164669a6710b9589340919a69c5570936c548a855d3c2ac3eabec2215062bd4e23c25ac29909f57976133d93824e4eb114e426c22faac24d6220493559de2629ab112638aac039c24e2ab9bc2c55903419031572753c75eaf9))))
(br 88
(br 140
(k 8 5 11 0x5f3d455bec3b53b244fe0918da13151f684c8dfe12624c849c6475f1ea24d2384d1d5e8312642484a4e2a3b4f75260e3b476a136f4ba3c103477a8710d703127094b94d15e849c62a4244b8fe24d0a2448a44e6e652ba0f65f0da65849c646a72165192315f15289491150c739139a3a0e8f22a71a49449491e48c91c0c8d90b57c56920fc8a8b72f1069120e919238d8a71c62aaf409ee761ec3da9c3fcb24542be2a71a49153fc5395f23aea8cbe7d)
(br 122
(k 7 5 9 0x4241c6129314e525fe14ef93fe071d27e85c6c4a8959f92e53df23ed092c33f29ef91c883ba51d1461edd2a2d350241c1ee9e42cfdda29d092133f25c95a9e419db07055a6e71848af1574f53be52727)
(k 8 5 11 0x4252d25e95c54a2c8c97a564fca3abc1ecfafb8d92941e46d32560f73b0f61ed325f3e9092123b60f672533b49c9c15f1b48c97c4cee0be7d424424e3150af389093692ed312e3b49695e7d4262b0b9592d48c388939589991b4c2bcfa15e7d768ed49c2e0f492ba12f48d765a4b49f9835d15d3ed864e25d2325e91cfc32c97ae8c39fc9cee24683109419b491a3b5f123182cbafc9e6e40c248cb8acbc9f94e29f153e83ece4c1a8c6c84a7e42503499090ca0b5027b3ec9c4c8ed4186d4754e27e5397cfb239e8911467d4244883da5613110813e89796c746194911e579f4e31523a53426c252a24d151465f3eb4c6583d8e7094751e53423ccbb0c54fa226af0f68f49c9e5624ca5a3c275da61a441b5331d2c29c8712565652c91d46921fc89cac519ac919ee4e1463d9274f0e2ed8a9f60ee9)))
(br 96
(k 7 5 10 0x20ee909e244958ff7d9cc9aa0c48c8b839c53ec51864593f2f9134ec4fc44b593561d847fba4aa13e12d4f9cd8b2b11651c9fc4ec33d84a5491923849077488b42424e2a7dc1c83ba4498817dc64e244442e0efb09395c252a28e4b44c196732ad8d32af)
(k 8 5 13 0x15683a444b95e0da4994f2325d5671106389020e2813d8814b844d073f0ed41c1d5ee90e207141a7d5e0be71038c264e4754ef955bd465881103152e88b1ef232f92b1f63ec1d2a1975712715102f5419091166d11649df2f52727b88aa2d2707389270914987145cac8d85f45c647d8e22326365c8c22e6e1031d7abe4958a32f8f606189995f2995391d2648c9199a9194adfe7b0652f92d19451d3f458733dcae120a793be5ea123a7abc91bfc84c4c8dbd6a2711137c85f05f459c62a1ee3a1e48b4993f0da3e63af72164592b5392b8ec54ce8127e4fc773684fcad2322a4567b3f84c4556c5)))))
(br 98
(br 85
(br 76
(k 7 5 10 0x9512a38a7c4053a13b010b1c96bb272b97c849094b5fe13b0120220ecb479f9014451d2228e934408ff49c968f729e6a691672067f1d80a74f72313a25f1d0a7cde3a0aa811c53b257b84be7b137e827e6f1d24a9e893a0bf48e9093887b2a31d80a764ef9)
(br 78
(k 7 5 10 0x4bcff11d979bcee692021bcd2710ac9dd1b929f61de4e812ae1f6286125d938459a445a0222cd2711f6813dcfc5664a509254760229c14f013d9c4d229c1edef01097a3b0153c9d032324a47432c9d4248d2711671349251eaa714e53e4a7b14b92923053a5c95ee1dc928773d4e3019393d02f9)
(k 8 5 12 0xaa4592f498acabc8330974810409cd3e494a78e841a7c49d270936c8c053a2e57619492b9e845d244bd16216fb949b4aa21c2fa2e3a4aca0bf45392633cf44f8fb94db41953d45895bf4cf1d40c541ee339363a24c9e93d49e4a817e86f20c37a4c7527a7b92f8a89f93a04daf9082458694bd0109f209c4c2237010fb7e9c4811160f2fb22c833f3d849cf44f64e222fb2226996d649284f975421b4a12272796c26462047f8813d871888811fe3d92d889a602771168889f1f729253095088b13f113489f94e4bdfa6740cae2a95)))
(br 76
(k 8 5 12 0x1e44592b072364184e9a65a8ea0e3e5f677226143139a92f7c99434d2a50cac3fe3623b2746e0220ca3a5f3d898979f73d0de659b8930fd194e60aa6f3d8cc4991d3dcec378fea19593526a1bc93841929fd974f4ac13f37ac9350f33b2ba4d9692b2063a1fc32a0d3ac1079103319fd965f0658091d268fa0f29a8794acb4e207993c040fb3d81a0460a0253e07354e9ee461972f1394f65f1d19630450a3b370791f5972f9ec4c26ecb8487b9c83ed3e07230f62121ed094e8fb3d7dc9df2a7)
(br 83
(k 7 5 10 0x18236a5435a4436b2c154714a8710c1288f5388f48c83ea067a48e4f034e9ec4f6464586092b7d9cd2a4bd270e645cad1b0e72348b4c7d91648c8b3e85d091c6582510519291b7a9c4218e249d032aa053a83041934494826d28836b2c1c62a8b40881102931ee830f57d9cc566363893b7c91b27b2f8aa2cbaa1)
(k 8 5 13 0x8b1fe910ea9512a8324617d0224725489230b6fb1f3250da1b62214d2b91a44e2127231f69e93b95c552a20449652910fa1743dcf64f4e9c46587132c7da7a2233b95c5449b048212b94a4e0e953788107140895c2495c547a8ec8aa7e1c48a9b636304299b657592ea2d420ff271ef231252ea743dcba48d3b191f68dbd506af048ce7094987345927038a751f0711d424eac123a1acfb15102cb020c2d0220295101204aa7d39857a05221f44ac1c4a93d3a7b035bf5824bc71838818aa2cde5042727d93a374f24efb12691c944e91509daec04fa24c9186b7d9741ee4623e2a7d40c6506b9))))
(br 74
(br 126
(k 8 5 15 0x1d48499566c327eab27e9f0af14e415589f10a49aae4a8124a0f649cad3e0fb3d92b59b0c27f6f0de9395a7e22b925a8a842cbc3ece42a92ba7a6b415983292f89acd0e25e27f2b2cc722176f9488d95f3d10a37ace82554255622a7f9272b4f8599f414727598b34fe53093a88324c29c53c54ceab408931278d909328af24f41898215165f127858a9c2eb66f95acd32a1061cae1223626f2b89d053244d2b1269f5c837c9c97c4c8892f2135f37cac504b92530912f1195a7c53a042cd424a52d8d83d93e6f8891b13f377d93f4bc3ed5e97de42be82a189a667ac1)
(br 133
(br 131
(k 7 5 12 0x1d410a6f45893895a2cdf2147a74931213c837a4a93073284fa8122a1e682ed2aa7ca592e296c925c9e1dac93f8af8c38a864a5c4ad413cd7e4e4313b085b9901bdcbd864ca2c4b4ed6488b305334b37acc40927252304f2934f92d0733e852ca5d26b27396a8532af039a84fa08f96b0c479f5920e6309927d0675789994b4d2623caace445692c9282a4a5ddab1)
(k 8 5 13 0x2ac58cb4968489fe4e4dc9799c84da6aa1869d1272d3cacc5892f0fe3792e60c9d3a52c974be5b131562bd83010935c8af80dcc558ab3ed62524368b1578b997c4e2a28eb14043e87d8984eaae032f4b9dc64a6e1926d9385990989d1d620d28ab0c4b68e28f494bac51e1625cda45cc54c14f825dda9f049ce6c34b8a4c262a8f2a64b47d939694dc1432d92c9cdeb30b14b8a18a825cb393b0cde1bced4fae6be1426d12e9d1ee25e9212f2192ac4af92e3786f0c13799ed2b309ca4d3a4e515515471668aa8f6d3e884c55dab997935213471f69f2e4a49f6b12ccc157cac127809b496b2451e4a51d4195838b0e92b14b85892c64a1225d4b94cbc3ea121bc649e64b27599371624f8b124d5e9bc9d82f5))
(br 105
(br 88
(k 7 5 12 0x1ee9e46c2534f969de921418ac9c8a8be5265b1b9ebec4ee5e0be81a489687e7f075a386d919cd5e27e5f0a69d6926d5589e9cc24e5f39bb53e1d41ae7e714b89fbb42d87f9d9f44eb042763f8a93b277159f9091de526d49caca483b89f8dcfcf64252e0cb5f12d4255f4713e2ae36968b1d1e121299ea7cf74f2ab2f13e1f49913f2995cfe472515b6181f9fd5e12d94a429902ccfcfa0fa8336c952707)
(k 8 5 12 0x20292c8d3eaf0ed9195e11b929c45389fc9e370136aac24f018a80e65d36a449f88d9b65f4929a52636f5115968999193f93c049f85d2452197c9556c92563fe0e25eff3a895c8456e43072e86525c7b89c87b4bd6e43074eae40eb079084ea7afb13d8aa2c3b8be24efb0bf2b0adcfe5b073ab0c484f64d4be41a7c1ec179567a995189f01767afb3992b2424d6189db0c484df2f64d7c3ee521cc93649b49181be5f2b6491b80a654ec1))
(br 147
(br 63
(k 8 5 12 0x9f1f63d6763c8aa8799ebec2acec6d649327b2021b69a57c3dd343dc55920cafb095cf65b3b60b0c4083ca4d321b41b596a112629e3d67a5d41b053eaf038954de2448385b959c4faa984ed2dafa9c36c24f616c7b1229ea025d0f61eceac10909d47b9287b80b2586b306d50849592c3598cb10912ef525becc33a9294f8834c888cacc9264afc1ca9ca430d2e272ed64cfcf60da1b5961b64b09091c245736a644e521959093d506ed49925252a9a43071262cd0af50b32b8961665727e4608f2b1665b12b36a6483a26cb49a8459892cae72948934850a47b24fab1)
(br 56
(k 8 5 12 0x839ccb320214f2d5181f64a539ec25e5a087073e9bd66c906b1074e92e6f598b307b6087b599943787b109af9be4b2b53b0c41d5e0da7b10a8f6492507b0f68f39b2447891a9c91a64e6a10c33a847a9cf69796ac4182fb3987d974792c4d63d4730f27b53a7c3d54e22a5b4781b562a14f95e4b41f592b30f22dabcde930ee426564e47727f2b4e92d0933bd344bccab328e1aede0d76f51e5a2bd273f928773249f8ee50cb4918933b8b3618919954e9d8082c2c984d35eaab)
(k 8 5 13 0x10727572ed24223e0e809664e9a4839421ac359ed66202b3166a13054e6f20217c2b87ac94be7b092d3c3c95cf66f598b3182731ea4b53b167253789d1e4be7b53b2417c2fa9cf615e735087723c9f92524aa7649ee5ab105f0bec1418af15f0718680b04e60fa1f656b337840582b32c42f8c13792d404caa73da644c8304d6832e9110f5419743dbb6de172831020f681175726f05741a84fa1ec53a84b1968c30f2a706f2e9aca094f1b13d6094efb80a7c5c883c85621e4928f27b538832c51e3b48357841e56ed3044e9da3b49d8395e8312b398b136a853e257072bcb3166609ac3b5725058227c41e02b3929ecde9306d4185f27f2b3d8359253da44368eea1c28990f6b114750cac588a71bd66f50ee5ee565052b5982c4f6599fc965a1b44ea4a20c91a65426f0b136abd26ab)))
(k 8 5 11 0x57a3c7acfc27e2a2456644c9f4bcb43d55623d3e425326d166539ea889133d6024fc8989f2f12f95a02b307b4791b48c4599e5ea736861dc49786d8dd85dac91254fc57a7f5309722c36a9e272f55848e4a9faad3e13f559ec44cca95acc3fd4e9761a741ed4e0f6a73692b236f5256a74f9371eb2107f95ceb1361b040aa7b9d9420da7b6487b4c89724457cf64cb2489a361ea749ee76c1618488418893911196caea6c91222147164836cac958de7acb50160b0d6606d50a6432cda46c9d9432b60a7d5e7f)))))
(br 78
(br 140
(br 85
(k 7 5 10 0xe9236244418ee4e404ee7109393881428ed202a7698af2449389f4884099c2bd2727849b4246027b38c8c61829d02fd428693d51d0713da449e2846d142409547137894a444088da0ce26fa7acc3f5661fab33fd2648d27808fb212b30ff849b4e297)
(br 88
(k 8 5 14 0x3bb4e4e494d30a13e9932790c1c5c8908ce7f05138a7d961dc8721421e12a110e4adee7d51c8c19e5e05b2583cae5133ecbcee1f493c4c204ce1f43ec8ce2793facc242af648af27d556987f5983facd962463fd0b215c89f2cc6d05b3ea04e27b16683842cdc5092bb881732b81c8eba71a7838c9c90871429e5da1c4899964bc65c8ce2a184889c9c0f75f3c89bc8d3f0304fc0c388aa994da7b918959227f59d743e8855c87f59a0f2192a4c15471908fb1732183a3c768b33042b90991a42cb11e182f590ced261b4794f80fb27a3abc85186c115f0769891c9491bec618c394d145c9072bb5520e8f1f6aec4cfb392964793f3709f5bd0253e062cc7fa46fb30c7abb6433b38a0c2e4f64e51e30d093b4e208f38c847d87b7689f8488390946de4848e9fc5ca7c90972ed0e251e4a85c252697)
(k 8 5 13 0x9114b97837d2e9e7724241abc9a9274893538ae44390629e0552ec9d066f109329ed4e0809024e64347202f7279f41f44890210325a99ee4e4be430707734e5e20d2628a6524e699f4f72357b243e8e214428a9c21cd61c54e535c890cbc429f6406d2404d24843f914f6a74b89125f21838b9172144e32114e5ccd42e65e8726aa08a2106fd1222cd741c6ab2125335539bd82485351067b0799b8c2c864e22c8ea9c83909b4c2e5e284715a438d7535a79bd66c30ba40845842b0c2a8e27b3792912191a6a5120506c153829a167b424ae945698931ee499be0e3ed25919f429693938934ee0e204409f4949ee26b09ab9c646835781ed4e609230d321938514195413c28a0c979a92341c97909c5729f)))
(br 56
(br 146
(br 85
(k 7 5 10 0x1eb371f3271ea831f2409351dd231eef941abc2ce4212e7728f2784827e4e6d4d52226a4bc26563e5eb2f1f24266a29c7710937acc3cbe64f4f1a64284fc864e15e9326aa39ed2b25e1229e32ce4d30724c8b27cc9d233f)
(k 8 5 14 0xdeac9dc5866ab912e1ecbe07b29cd521424838909ee567d3787b07b7c89e7907648490c1c3f4faf942413e6b233d88387b59c9d266f07b13cda41e420a27d7cb4d5e99242213612444bcad6617c1fcba3e496a74c9210cb39236485a614e7f93974598d349e42ed08f4185d4bc90ae52f353d8754e48487f3d90795c9c4b87b1064b598f553df2a712b3a8b3ae89cd866a20e7590ae4dec32361b496204f61066b1027b0f6f912611e7b41893257215cce64e30c9305b49cac7b1260af49c857339858358be579072429cbe5267d14f9caba25c9390ae5a6b11f61ee145266f09594526d31d20fa9dc9d267ba0d5e25613c6b3c9f49187b0f74f29a0e848499edea83588b0a5c93c1c58d740a67b25c75b0cd4838839ecea58c85729f))
(br 122
(k 7 5 12 0x4dd0707d3d8cb588f9559da1519bbe42c5f73f0b127e7e14760da5f24fe5613f619bcb428c41abd3e3e5573584c9c9aa725889aa9c26b2753a7c96ac5831b083ac5963044292efb4f87dd545587caac7ca9d3f379a85395e9f14ec31f2ab698103555383fbed5e9f27624c839b8fb41d96b12ae4f21)
(br 128
(k 8 5 13 0x34ce4992a70b26ead89ca667f3514e574a79a89953cad8afa7851a7df627cd355a465b230912166d16615ed39fa06731b26e56c0d2ff5584f57c8d374c82ac9755156655389927e85aadf64dd2f41d872110b9ca5e4e67e0df397c8a73e432eba1b54e7b91825f23aaa9c48d5e41c9cc2cdf5d59841a9c20e7e1be0e20d2da7abd3e4fcf9246690ca9121609f53c9aa9be53f126245f323aea6427eaa25b23a787b2474f32a9d564e4a7853be4ca5d2721ed06272f93287b839bc3496613447a16657ccd58727)
(k 8 5 13 0x42c750eac32121273993ac42c4fa42c3bc9e5242c7530e6b130adc8587072460939d5393e9643a895d7cde1d43a9bcfb210ea1ec6932cd58610657083c9cfb291f721588c11169724e42e730726e0f66f25e56484aea4327839f53e09e3ed2e9f24e2be6f3fd86304c33a8c35888b25c379d49a8eac3246b17dc86aab926e12daeac6263044ca5b2341da61ec16654e5a6da8a64137a8cb41b4f739769294c81db399fcac50907073eac460860c265683a7e4ee9))))
(br 92
(k 8 5 11 0x1ec47a845088f4188f09e7b07b53a7a5d37b0c3b892cd5da9320e1ad2641cf6183350c14994c90c1ca0a424864a7d41a7c2c43ba4d4220f2711ec30a609393c860e9f37890ac447887328fac3093c1d1e30e6a1bc83a3e43251cc2c9a8850ba973783dc9c6927a9f60bf491a56127394860e4fc15f3991d744b87b49c864a242ff7d88520c20e7293c041bd0a085359bd172b1273288b9e89393f909a460a426f95a5c90860c9e0248490cd64a7b0752566f938494df27ae8adcfcff21695a5e6f90c1d86d3)
(br 128
(k 8 5 11 0x9f24c174deb321417c8f3d82fb05060fab330420c7b91a9cde3ec3da9c3ea4a29d32af6487b019506c1539bc8f61891a9c7d82cb054e4955e834fc9c3d93e4ca26183132731b227350ca4f489995820cafb7cc9d8622653e47350834fce43e87b9287b32c7ca9d3232c834fc9d5e09126cd40b25d1ee7a4f66e6f599fc939164c93e0daff5590b0cb3ec8d1b29e42d23a393c8593f90840cfe360f699090b2d327d91ce448d3219249a651e49449a7d062726f2732110264841a053f3f0fb42d3e2043c9bd32f913f32d33233ec9d5e304558856094f7cc74a7c6c93855a7d5f9e82e8ca6fa7c8d4ed3)
(br 80
(k 8 5 12 0x2ba8c8f15e1dd46c90754782833d2ea9cdec30572f8853b92d37aac4f59632c7caae4a478ab37a4c9a855d0636103098e9412149c9099a8ae261062b32c84986558c17dc6c848971f5922ad0225c979f5f3139e8959061075b378b33e54ec30564d4812572f59927215f2ab92bf4598af95893cac658a0c850b072a855cddea22c5587d21d0a2c52e22c93aacdf2f1263e4aa8f056af92c2c1bd5e484aeba4496a644eba24ab38190a7d26e9192f0910a2b88565bec5990924241e5625cef2549c2c429d22b9664ac8f498810a693127072ba7da132365c9d627f)
(br 116
(k 7 5 11 0x2640fa814c9bc4f9666088513989d744f6470322696a5d620de9910620d5e9f1663b4849b476d742ccca32cda81a4c838da7d41ac64e7f0998d89f9f51b40891a9d561162067aa760849c9ca7c8c8391d92a0c2044f9b67e32c9ccac9cc964624c83839f562d3)
(br 122
(k 8 5 14 0x3dc94519473dac457849c944088153b05069f25e4dc9ba141be9e20507257caac95893c955e49c20a0c41abd3e24269137909218db049b8db35256236c1a7acd861f70712e0fb0341cdc484fb1d26e3044fc85071b2369bc9446d0620c7c92c810971e4b21965932a4e4a05925a0ccb205f648490c95da0937ca3c7ca14fb27589fc0faed0fa934f8796587cac43e4fa9316240b2d5e5592f12e55b2c2ad222ad02156cb58c95670b1021a45d1024d11b608c197b0d4e12f1db3f9295346d069f5787ca9d56d3)
(k 8 5 12 0xd390a5c244caf9102245860dea7102fd0ed121189be5f0b4cacc2984f9f327106599f27f03cc9ea2369f2d34884fda64fe4e9907d8de999389cb247ca65a64f9087b0de13ca741c9d02af0f9a39210f693649034841aeba910a9d44931272183842a4d663ec917cc9cfe3e4818ed0b7033f9e424e0ec98589304fce5472324e81a7e6d27e40e460f62dc8e735d13fb089383c8449e0e27e724e441e04819e40664f3fb0be5a6b1))))))))
(br 66
(br 126
(k 7 5 12 0x12e7c836c6e9a3e5324ac97cd42d949979498594e9c9bc2328761a4a21cfac91516192b3a88dc750b21653be4de99598552331d0a08a7409f2554765e29b1d7f99d56a109f9ed461fe7b12e8a9a54e029ccf3537acd42b9)
(k 8 5 14 0x7d11b3fd06ab07f6183f9b43d9341272746cda49c22c7328a049ad307b0f681c6445b4e3a46c40c9e7a790fb9b8fb939214d636832421bc90a6a838d9214bb0d4ec107f5986d1c42ea0d3e0e26d14f192370b6192721654d2753cbc93be556a1060a9c4654e67232ff10248423e071953a4e3a0fe65a0e4523a0838ed464ef9166338ff49e3b213eac4495221c431c64995983da9c31a3c4799c9d88f53a4c20dfe6d16624659d7c25cc68334c848a9159087fcec4ba3c5267641d1e81b69c44ad464f92b3c91e5245989ca8e8f219d9f44844fd2441d036d3889f92b59c84fb2512b6989f8bed3122831a68113e4945393f3d699b63627c4f9b45524627cc613e7d9fb4e4ee920e41c9fa0e93408818d8b324f3f90bd562ed))
(br 118
(br 62
(br 88
(k 8 5 14 0x9924f0710632d2193849c55a6af07920d3e3033d525d26d0e274896c8c40c9e0e1fd6606341a7c9fba4db5126e264a591969a7e4603d9c9063ca7c939278aa3cf59088db4c388834ddd21c441a7deb279f88a9468f0e21c5a69f266565f0794992b0f69174859a7f1b08f4ad232573f3d89128e0f271d234e57154089311bb0b4c1ed061e5271936857895a4da715a48388f293057ce62a8f0e2f590cec919ee32616194419b4a895136cfe4e1e43c9cc958d342e972d16f4fd518388394b9fd44db27c295107f27cda8304fd8e469fb4c8590ba592b2174b7acb6920a67315f270c21649f93cfc3face4325)
(k 7 5 10 0x1ec09cf6834090b49e4aaf12585840d4e32b312340a4210290c2d669905120420d027b8c92f25e4be0eaf859071223ca9c3fc22e930938a5e564ad7111e2055f279f8711221ef19a4a8c9384bc64e245522a76190b16426f194186b1a53f4252e7104b9148bb8a4415f253d83ee7f07116fd0f69b907a9c65064948b10922d26714ba053eb9))
(k 5 5 8 0x2cc49ea29113592825ea32559bd42be4e8582968342e0e934f849a0449c2c24aaf37cd522b9))
(k 8 5 11 0x4952b28f1b12540c9c9392528ed33dcfca88f64e52d85c1c0a89ee9e7193be422cea0c65d1267b4192eb31271f6f94190b21c488c618e32576165d598810fe834f897acc5765f0b61a84495478188ea6f037c8738391b40c29f039da0c4991b418a340e4ab38c8a127c23c7b1c4e64de064dc7784a4e1629caec94a10af318f914eb7d34e28307d8f6837c871508fb1f63da0d234715e488a71f2830af4b4717c9cd1ec911e5789141841c967e29a83598cb29695a432524a90a0e0e4f49b87b41d345394620cf72514e20cf6717ca4e4eb1))))))))
(br 118
(br 140
(br 82
(br 144
(k 8 5 11 0x10e2bcbe6588b2bc0ed5e7b3e8548c32f0619299747478af0a28b0f730a3d5a2db5709c8ee7b44abc9895752c56d1ceeef5588f092cbc79619f408e513eab52f0b2c230e92152ef0fe9dd24fa2928b568a719453a36c35587d2b456994256c33e83f9e47d56d252eff0a4a62a79592b15b4b85853ce42c54e9ed0c9e84f94f2da58a5a9e87778b810b653ebbc32d5a3fcaf9ca5a25d4b3fec2652be49c53d5e2a7f9d8ef15a7f0ad3d95612e7b58a9e4628c0ff2b7fb0c57a049c90e4f8853cac41dcd234d62ad272938791ad5624ec3a48a78d853b0cfe1dea31fcaf40a269afb)
(br 123
(k 7 5 10 0xd74b0d71b116b94dc52cf61032f53937478af2f29b9bd16cb0cb5889e15ecb3094b0b120672cb5c858cbd3706145891923ba964f74356d749188906d9cae53a0db317e84c4db2f85cac0c69f8594e22c8f658cb23c9790b9b933a1ab6ba0db2f262fd95b4c21cc3998812b44295a2b4cb99d4ebe13b332668957846aa253cadfeab)
(br 88
(k 8 5 12 0x3bb2ca30f651a741fe724e4be146af4b44952d8b96e7a8f2662053351a1c8d95a2e47d2b64e21cc22050a791265191e26ea98d88f46d0a0cb99d748d95fb3c9c1267993ae6222baaf0afae93a8f15e32c7b36a9c36902b91f67224e455241eca3939e51b56a347d92627c8d9159da143bd0e13f253d9154e50afb02cc94f61277742c2cfa13f332669156b4c369a657e7624d3b1729d8396f0f69d15ad37d83ecd6439e42167969ab4859024ea3e662b62a1642ca3e5a97)
(br 81
(k 7 5 11 0x24e890f20d67f9e52e4aca5a475f27b1d4cdde4ccb310e4b8410651ad2f27223333cae6ba4508f1dc8948877a2622a915e22b4710f33156e130847becc61a67d35832d1c4b8fa4d928a6cac329e48aa724386b4f8870d69fa5bed7229a215279e8d3979ac34df64bdfa156fd3ee4f471128accdde81)
(br 67
(k 7 5 10 0x5245c92410666fb26e13e818bbf4598e13ea14948c22cd2222f0b709ec4cd22ad1028d917276fb9991b14f659573325aff0fe4c4c240bf49e224b30ff4bae6733d1154e4ad6581f492e1122ad458a48e13dae448ab52e1f44494940c2da72f)
(k 8 5 12 0xaea66c322acb040d45969f2362153ba59faa70c248a4c61996428612455a8b06d1c29d5c952970fa29244c2d1e5388b5255a25c44a3d52d325e45e2245d313088d112ab156d340897d4d3b2924bd8c7092548d2e5a544225572d186d3938973ec4c69f114de66122a710455ccc59a4a5c9b44596655bbe373d26e13742c5ea226e97968b91973109365c1c7790215a9134bee4e2ad5f1870713e49485a7c4425d973799846bf47791199a1636262fd0c2a4ab44c55a8516946e162bb317eb4c4985cda461c1e664c5fa96a5e5e47470a7470bd448853965c28910283a364c453a05fab9077964a6b851222586850d65383ba4e0e29cab968532e45cc1e66102650d6a886d98ae5facb0aecc44dee2912cab69679))))))
(br 86
(br 85
(k 8 5 13 0x1312c428c59bdd164a53126697149263335192e4f439c4194919ea9f278f50e73145925127a6bd52e7913524f179883d8e33591a343de3a1ff552aa861ee73286a69151649c93a6b3126a7116598c85ea89151ba931236ffc09fa1847a9c6ba1ac8da1c92bdc4b8f53fca2792c9312364d9a8919347f9ea4c405e8953944aa7990a1490921c08a0a35ea484ff24238bd4389d258b4c2356309b788923474a147fa2e87151274a5ea2eb298a8a6bd48a02fd7e4e25e66f511715ae898a2aa3262f72621ef024d1fe99ca66a91)
(k 8 5 12 0x4247aa2490c5531212b322a8b8710e3152e9317ba2c2f91738897455168d22a449312888b10983a5cf708b1a6dea3388a4c542892e44934448855192e6324a8aa3e427b0c61499dbfc4cddefb267312883ea5c548525fb2fa8916a338a1c22a634492e3d4f24dd258889bd0c2f88a8d14f11a484f34398bd4908fb251f68385f496223dc7905f93c5e6290a14236820ff6997c658973e97643153087b0f6791ea3d4794294b8a8a344a348a90a262f524254c55123db4c9b885a4a42266d354a5ce29f1312ceba11ec908f4691b484f7312cdea23c23cfa59c864a1eb7520e6326659d745191e1dea30ee7b7dc850a12ba4a34235231b34e2a3ed074cd214548395599a2a4ccd3a48f5909452eb1))
(br 78
(br 146
(k 6 5 10 0x4849111e14f274f9f42c64eb917242c2c5c9218583d97249df6b1b4a5c4b838aaeaa4bc2e9ee932adfab3058bbe67231462a5862bca94f88f2a562197510fe47e14a9938a5a462f07)
(k 8 5 13 0x4b523106b30e998c9c3c962970b33485990459ba5635d0fd28939388e90b920ce4209d22ace24f0834ecf60f63738a5d626d112384b13e838a5c7bcc4b32acb22cc449673b548ab157311deb3032cc4e22c47fcedc2790589ddf68f9083ba0490828a0d5223aa99ca247d0e144890ac4fa790b14b82a6668383a3eea8514e3bca593b77a0d6212e10a797f91b7dc84498e91d25946abc4e51b1df0ba580e4b2ff7487490a7990aac20d274792e20c972144b9177da3e42b19892f25e970b14bc2d66f5083598450514693b6593b1468d778d419c339ed4e2adde0ba8525d16f54492325ca35c82ce4227e3620def310b94ec6b233883d5030b5347f8f5408b970ce4988832354630c8d7b852e4628a0c8271aa8b925a2634b7da8c48d06f794842d3420ce24ba363ecaf90cc51f35))
(br 66
(k 8 5 15 0xef146632167f871c0aac234918f60da831edf6a70f62427b7da8c21df697778f714e839f48dbd5fe12e1f666d312369bdd3e4ec972163ed464bbbc3e9333dd069f3187d9067b08e41a5c48d4e1fe8322e5f05f53c8c126ff41a5e426520e4b89f1262fc8c41a5e42710be14ea37da0e7d3c8fb45485a5c1c60e4ba051eb11263bc26bfdd21fe4d538a593ee909f26a9c3ed3e7d3693b14628dfe7ea0c7d8fb162838d94169a3c749626d8a8a31ee469f68f2663a4ce7ba0e0e106445a69f11169a4c4449a7eaac22a20a16d349ced123dc1f4fe46d06630a38d9257bbf566a9)
(br 70
(k 8 5 14 0x654b444a0c226ea12f0997c544548b538fd263357b91508a9ed4e204409ed066526a1885541c919271540a2546af0da4b88dce4459c5ee5784bc8c46e626b262879a87113932d169f0e2878aae44e4611262973b17d4e713693908e9b5069c8af27bbc0a7849c4da2128330d764683824ce26d07153cb52e4b40f27b96a4e5926624e125265a977a84bae4578ce2e6933924683ba44ad43246e9848a34ae36711d2a49672175d579232bf41213477795d9798c578849c46629c42d26af25cb251d3b097dd5eb4112f1fcf74f085abcfb3940a3e2ab104d14efb1f73b9190b7a8b9162ef1d23befa3d6e228c1f513618da824909395a16558fb106ab578892ac9ca6a838dd9c8d9d228ce948a821f43ea9c8358cee2aa9)
(k 8 5 12 0xf54bacc458f67babc4b840a4e4603cd2d2652d3f071461ac83d2d3efb20e4f89f0f3079392f7ea5e4a13e8712e95840a0e92a38aae425d6641cb33790e25c4ba1dea1f70720e1024d8592dafa5c42d2e59bd4518d325e97958ff90c558642c4b906a08972ced32428324c5442d2e5788325ca3176521077da0c9740c953ea902173b30ce5261cc49acc23ce614e8f1069f93828ddf3391bec5791e0af3dd25260f6af27c9987f102659ea3df649c3d87949d2c15e6696ced07079282464efb0b2bee4e8321241acdea24450e428f13e266fb24e95a7c4ece22573b40a4eaad315fa093e15e3fa4c96a969f126efaa8af46c90a0f3b47a0e2ab1))))))
(br 125
(br 144
(br 82
(k 7 5 10 0x4d12745e4af504bc9e16ad10b5688db0c98c2d12ab0b18a8a5aaeef859dc34e2e3bd3d14e29e2e9922aaf3d898a4b155889394556917b0c9415f394a93944cc6166504b89721b4ea60ad4ac5c93927448993bd2b0b98893c5dea0ad34bbd2524e254f51cc5c958774a931449274c55b0bc89e41f56242d2e2248bbd47a93f95c95532d)
(br 86
(k 8 5 11 0x7fa1413f55c96822553f10b3acc5922628721658a3c42ca764a2ca3150ff9e87a974f24c92742cf527a9fd0427e8a939de859e5561a64d54f1742c28a8b8bcf454e2e2764ad962a256173164a2455847a64ca4c452da73d2c62be97433c8a688b1169998b4dfe4f4428b188895aae174d48c55c55de262750afa6c945794d52e630b08927d5f15938579157795c34eea6b01656325a084c52b15649fe7e7b21610ab12890b11e779feb11ea42cf29f9992513f451313cc2d3297)
(k 8 5 12 0x42c85cd49fa143d9f48a9173bc98c2d56951355582a9c45964eaf8b8329e449c9eaf85885079558710d255abd131714d55c2d2a09ca64ca7b12b3c87b57c2e4a4c4ab24e2627155c5dea9d07b45d3a42cb0a83153e93f10a4b4f71709f14192abd433ec55ea46c4f9cc96a5c39e044184ec9cf61ea989962a4b52e8f1ea20d31328fe4b43f87f3bb24273314188327556652f84f93177a147a9fcf6564a4d04acc452f3f4aac44ad921dd2e4fd124fd41144454fa9792844a7444a148bcb5eaa9)))
(br 88
(br 138
(br 164
(k 7 5 12 0x8f10a12e95dd52d0baaf1c51af50972bd1ab90fe2a68208fb7c9c4391ea911e7f6493314a7f047aa6ea5546883107858f52ea355e32449d85aa8a7cce7e771924690b2b6987aabc1b47112f07ac8711fdeb6f96a54389277a96721cf5a087b578f550d279692b12d4fe144ae5a95698d32bc204ba1dda641c49cbaf55797c579079cced1a7d)
(k 8 5 12 0x237552e44fd2a12baca565a554276af4ad64cb250419f5524fc96a766527ec911785c1d2a07b7791b2bd5546a55733927656523b0825d5a25caf32a54518552369e810fa25c91d3d1b615c91b15b271672c8ad9dcfe4a2bc16fb3c964f3f7ad049297245cb94690a23645d5e2bd1e8d286a513f488ef12f3f4689721c579ed4b4b2c84391b13b3dabd1ab93689709738bbc9d9fc85cb43f88377c6c2166947abc53c56caeaa21c7b5292b276852b67ed31de8b89f15aa569841a3d3957e0c10a5f4eda657a561ed2514b437789f56d4727632e8e7f9fd2d2b31))
(k 8 5 11 0x85a696b4f62f2714d29a9593c6c2a6362344695228e97070a5a34b27b8bcb411b46ce54a09faea951b56931153231531b15e0daaf2949fa767f9ecb52b1103baa52a34c4ad2aa9999492c26d272214f227da6a51de970a6dbd1e1ea9f4ae6f2d0d3af8972ce7b7aa57278589fa62d3192a91493c836cf67e988173493c94b564cb6952c9c529233e8f5296922bc9ca966527e20e9298c9c95b4d2a48ca554cb62e13e27d06a9041c5e9623c57a967925e162548ba828354cb4506de52ca0a7a7f2836f9f85a6967b2bea683fd8e836fa4c9e0f25))
(br 74
(br 136
(k 7 5 11 0x45425cca4fd3723bf44b88742e2aef1078587b619fc4b52e1df0b30d078ac944fdfa1ac1ec928946843aad1b13f3cbf4c22344dcdafd4bcf49e93d12f559f88942c50e7a8d99a3642c9faac3490e858ef46d3f5599495a523bcaf4fe4b678aab44b93e8a84b8cb15778ae9e48d8b7d9e562de8da8d87557e92946c21e731521613c9fdbe8f5546ae441e72a0861ae6aa30c9fd05330a514b07accb64aa9)
(k 8 5 13 0x2ad931522e3244ed1a19d92f58ace43262a1398ab25ea22a649f499d0e0f2923642e2ac08a589c9c592f515a2b4b33d24e4f62e49e3622f531573d64e0652910ef3d89ea25fa52496d342ae4e3bd2f258585255593ca42a44e952c30ad3f8ad85a7e4f25838ab0ab85ab446d86b93d45588d5ca04568559de1576710e9754cfe4a918ad0459493cb62e3bd2d15e77ce51725a41cda4b4af7ec9e162b4fd2ca53d41535fb271ff398d8ff46d3f11b61ae485a4a217399694711e184fec311e77c2c3d90b83a5c574ef85ccccaa51a614f8d822d967e71558694d434dfe9fad67156b262a27217c857ec6c938857ac5e7a1a630d720ca29e8696ddc968f6c35284fdfead64c5427d2220c570f645522a71a6326823bac8a52be5b1b1075c91522a7f27d5a49c41d169957c2e9731))
(br 81
(k 8 5 13 0x41ae49a952ad0a7295024c45591aad9a8a554bd4988e24c4c2107319384e89f56893a75727b14e9e89d98a266a14b2510652ae50229552fd15aa28ad2e64e294b90b9a8a762e682811860ada09ad334faa64b070f2529352a49ec9d5a14b290f252ae440cf5fa294a915a52c9c9a952a884faa4e32d7a89917224493a055e7b01f9eca515296d6cd69f92856b4cb2c9c538a57acf6631711e9f95e2166a224253397aabd1a4c549252a487d92a054a13e27e827d13b9c89da350209f38cb44a62e8db0bd5521534112e7d112194fac30ca52662a55c8a0d8432464d049faccc44f8c9a0aa55b1510a4f4a944846dde4f91492aa55a1e47530c3c88125dde54a957311)
(k 8 5 11 0x294569517a8a514af58bca4294b9a48b95c4a68832b6e2fd8dcc4408a52e498ab6160ad264f7518b8a509fa0941a49f43fab420cac9b64e52ae60f25037a448ba355e55891093c5d4e5c513310a742c454a052a4652236a798899a342ea7c27e6e25d1b538ef29d37a9a962259568ab22245c17e2e8955a943f6361844492552a462e14e852251b14a4fda73388ab4d73d12513944a942254b3d55827e2e2967e7d2169f9dc4552e12e4536897a88619c696f55493f1418a8a91e4ea9f236778ef8590b0ca8b0564b9ee22a522a9f9552344d6367512f25054d04fa46c553e22d172167b52d2d7242c448a588c5c7794f27b3f88ccc4583f9ecfd08d3dcd50a54c6c55955197419f864cd516282244573dcfc7fa668ba5c555a87)))))
(br 100
(br 146
(k 8 5 11 0x28c1f4a970cbc3e87d56851a644ca1451aa5671b0a356c545881dddeab4a94b297211514795727568b388f58a549788f93ab4f6242a92c45895695035c8445a8285479315052aad8a895bbc4bcfa244939dcef4aaa44e8979dcef4aac4293513c9454be425044ac8490a2e2a1ac264a72f98ab52e2b456bf413d3225d5b2107d549390fe7d498ad4bac44ddde2b6aa9559c2c4f55a1f4478933e8974ec2d622cc49c91cac939ecfab12162a32b93ab6921f4b3127a48931ace24e84993b273eac50225c4b51e7b27e1276f96907270970e2a393ab41fe7e85acd2a12a9311ea307d4b91e23d464ac9fa4ee14a96c2747d589412cd2b0b1395243b9474b96847d3ca5881a4cbe660aa428fab19f9ad5307)
(br 122
(br 138
(k 8 5 12 0x2bcad12b46a9c5487156917539ac5588d5494156a1c938e21851a236850894e55e8d22855c9c22e5d57a350223446a044293914882e154a8c4252e4c440d2438931418be6746d0a102715042ccc48592e49cf60837fcfe7619caf4b4bf4946ac450d2d1a73115998c5cb38d39dd25fe10bc2ab493a2e812621de7291272a693969b849a52c56a34968458a0ab676d329654957437fd252b9492b0fe1eda6ad09cd7dc2a925e53498d06122573b96a36b14783fb844a451ce5c2a9282ad0959fca93b87b0f697468a590a8325a24e9646e127b93ac67e95)
(k 8 5 11 0x4a95a538ab9c9eca88959c9532d16229cda25a959c8ad0ab41d2d0b310ab988b12a65b170b115e8d0ea12fadd44d6a996c1c9a883d7cc225e6d0712b6570739a361ec8d07b23695a6ac428e561f4f6ad0959894d9eaae4f0912b5982eabc47844d6d5e59cbc479221e55659a544b8499c4fa5ac25e0e8f4aac65a236ad15e5748d9ad5b2f0f2778849e4939055a3bd6b59a543f83dcbe4e2342b4a72739ac6630b))
(br 86
(k 8 5 11 0xa0c6c59c5c9e84aa82ef2a5fe22c98bfe2e3dc9392738a560f29146aaa6a09ef726e1de95aa851cae8b613895d0d29504692e4595d1424f5d4acf5620a795a1673039a556259a4f17069116979c66a12a46c8eba93d0e630912a10b3d77a2e4dc9a9434acf4478d30b3a0e167a4fd3da2cac1ecb1698d325e8a46d539acc6122cc52cf61d48559d24778d3478abd252e1175f59cacb28a197e8a49ca1cd4938a673a5cc617211a6555095894903f9ee7e4ed3349e92b1839432c41ce872f2122ae861121ec36a307b9da5da6ff14650e530725e1a65f5888f256370b0d34a92f388978531aefed302bd7c3da7f4b4ad0dfe4bc9585a2e6315)
(k 8 5 15 0xa08e18bbf455cb385869d642c6b35f8a853e46e125ab30b6a05661c4389043f9265558c560e12d21556ef45c24e979f89759848a5c8d85f939ec5364e5352eb1236b377c24af87b93885212e159c1e7a950a345d564d48507977855bbd5e9d85851a148d8a91741c3c8ef42a2e264ef0b1d7cf747ac44bace172129a0ef42cf2ab4c858c5c265a7233892b10b1fe7b4c8e2091d0cf6991c702ab1a638ac4e61ec8dac454e9a27f214caae4e163214bc248590b5983b97d621571711b58cbc2354b9fc1c69867558224daa7468ab51bfe7214345bfc85acc9394b7f83bbfda642e36b142c552b31))))
(br 85
(br 86
(br 160
(k 8 5 13 0xef12b591464fd23908f522c9a9624d5ea8d9992926a53c7453912116a728a1636ff09f9a72b0efa4c851bac825c2da35d22356290caede2cd211feaec8e861d4ef29aacd549f8911dcd44684bd24f290bd64f0928a09ecdcf29f10b3f69865ccd27ae8b32ab3f48c9fbf51b2629285be129fd7e6f2727e93ccd2a12744d3477945919e4b78ef9595392cfe4311109494ac967a6c9d2a535259094d2b2890a29e666aecc4496de52c0952f8e4f35998c9d3e09758c743cc849bc6ddf0b24622eaa27f1d42c84c9e92090b4dff33213277a88527e9113f589444cd168d84a8fd42b4c9f5929e21dff4398895236330c29f93f42ac446d2a9fa464b15)
(br 145
(k 7 5 10 0x8529e93c24a79de4c64e24a7b25477c850b1110a42523151212432b0d38ecc5fe4fd2127e90c7622510224f29f094c254e730de7b6991193898cd51516274c248a8a2d467b1146c5c5889194846ac53f13158c9c4a4e628ae93cc8622514a2d4424f313cc841e52a53c918aba61343)
(br 155
(k 7 5 11 0x2355111d98c6c9aaaa21c93d544492e25d4d939e53e12e798e877a1c4f92e79588b125c45e628946c24938ef4293d10a9f27b1da28a51279fd1425d3e85c288d2941becf271de85131aa931263554fbf52a3bc4baa73f90c44426222b327989257b88916288925213113cd34077273c88d1cc45d1a7969cc53e1631d11142c6ddf0b)
(k 8 5 13 0x1c4a8a624c50b1b023479ae97e628b89ea444d6b642cc636ff2362464e24e9144895c9d2e1eb430f64d64f1798c24958952964a1cc8ebdc4c91752cca959882c64b4d0a59e64e49527aca2f314fc2c2944754a791452c4f29f2627793d3de4b3f28a2353e2967e24f313a6863de4b692cc4451893d7c3991b0b3082575f2cba622262651297a9432874b98a34468650ba8b8968d4aa8ce20733da54851497790942e5622eff4fe628d58c544b91142d120f737a7e8b32898a94449cc515124ec9c4961644492a630b28a5cf24cd3d11256e67310e64f89f92c2e9721))))
(br 74
(br 133
(k 7 5 10 0x45452c84456aa9f0b1969274b54a4b4f2f50e17e8b34e83cb8495c44da4544cd7c3cbd53e44470b4ca4c555e18453537888b18eea590cb48a8f34177c9434c564e4ce1e5090f23919c2aa153a4ac44896a26aa104379eb373cc9c4caaab14f86f25a588969b4927725a67072928392c65a995791b15f41044d2c973c86b484a59ec51e969952cb5df31)
(br 138
(k 7 5 11 0x92d047a89188cb4709ea8d2624091196865036bbe232d3d84cd02f50677e861a5cc51aa512224eacc9438cc65a29245e628d4b5fe17c9891b48ddf1107146e62ff1279882d8e32746dde651094b6232baa92311a96c444b9314968212d84ba421cda4b51138cc51a772123a493a5b1129e11a7b9c86d3894142bfe62505272cf31929967eb1)
(k 8 5 13 0x9ea827b27a3d5a6a090a671eaa91ee51e7214b2b54cb47089bb844fd674192829d12ef3fc53c9c6798bf434c52a628d0d398c864634c7314d7aaa65a0cb2513911b494954a817ec5ca19c24ddde0ef2d48d2e263219392712b69c8c8d87fba6465f0ef27b27aa9232475525a91a5c51e6251e57272fcfd630925a184859f93f2460be4bd567f091174acbe2bc9bcfe87314691b4b5371349682fd966f3f049cfce224cc22aa8f551219f87ba0a5b259389712192a36246573f12e93a37371273ba7e4c527237791b1fa7793c236629749c495c249ca77788d97c2fa5646ddf3d46c8c2633933987375292311b371225052daccac9194114a2cd232d95c955311)))
(br 122
(k 7 5 10 0x98cb41029d2f93141ccc96949548a514b2144c542c2a52c51a1c4a589f236928354c5c9c9155881134b77a9d4a20cef4ad52484549b5a71b22e4ba4e3bd271de49ca0c55068d58c244c4da5254a13a52a82a591aef4388511546abd2d25a712cd630b)
(k 8 5 13 0x1150774390b2a91148acc28e9e85090a16ef328973cac49f92b4f8b0d2e2e4acfd85a749085927293c843dcdb55328288fd8ebfc909fb0b242971fa90c9e6a0ff45d468b42899a3aff23a85842c45ee5911da59157e8ef21e17490934b4e106b5192d61b4dfe2bc2668f2d85c854a45c77a871d22efd2569b8c33f440a367229c90bbd0b119ea2446e2248c91a06122466529ca1a5a25b319f903118a9150ee8a8ef92a050a1223bd12236ef15e82164a7a1c8312b779559ba263a122894f94323a4fe6ea0acc23b452893fa0a250a22a4b4758ea251b1128623425a758ebbc96d0d12ff5484b5df3110b170a74094312b90cb5de54c7459895bbc234e2754bc253ae9))))
(br 105
(br 86
(br 88
(k 7 5 9 0x131042a3442a94ff1111b151115288d8a91111b91a44ee484f6a3131428254b67f5283d8a8954542c92b312225544aa5f4185c94f69f24e42e3a4fc95cce221cc929ee2a1e40ef5b8598c45525ad9ec0f7159893b0e72b889254ad372924c6428acbe1625ac87b2420f6718acc4a4c2ca297)
(br 82
(k 7 5 11 0x11794a44a58a30852888ba1c74aec5dfe11b4a8afa565e5b1163f9eaff8a94906ba48a6790514289bdfebaf712e4f94b25d153f89f3da56173105b10a4b845ccd1b4fcdcb2112593589ea4a455193b164349432cd75257bc444b931859430fa4b8ff2b12e25cff3126445e7a98a4a57498ac34b50e2a61045a66624c6177d3281ed2f1d28692c450b125888af1969785d1cf321)
(k 8 5 13 0x4252a6922a425159a893cd6aa3d045d0b494f66f4a810cbeaaa54d2791fe24e3ea5c9aa57238491b858a3286954962a11416e3610a4a8e6167903dcd6120732fa362b4311527a5f469253cc5e62612564ce521eaa325e52657151464bca51a25caa9eb290f325a8828c734aa34ac8f225c7346dee62712461f49534895c9d127fa160f69507d4b9844ae4e893fd0b2e8749d4a6a623a4ea9507b4ba62f5262ff12e92a630b3cc844a5169e83fc6e6e49c51c544588a8598844aa43fa143a51b15958f712ea90fe3cc864b110735387518c84a224c616730e68b448484ca242cb3ec245487549643112420cb313cc2d2e24f3123a7515585c94929d3351359892585949222ef26a7fcc6472124a24f0b13e719890b27b2311e6590a54f699)))
(br 88
(k 8 5 11 0x1ec298773dd344bc57e143fcad2649d3f1585895c4495c2ce3251270da8324f3123a1967798a571511b3b91b9e94e858892714f151492565f8a9f612e908dcb66229428f2d52cc449aaa1fc7b5292f4b8af3b89f1fc4b522528da9795c961610e615b4579dc9787ba383fd7cafb9833abcef310fe2352f4b93f2b08714a1c485bf871107394699442a367798bfe2a46c27cf72748c4fcac0ccda4b849c933125cf76725629c923d97c21cca53495c8cbe27cf64b9361295)
(k 8 5 12 0x14f21411e0f6893c8934acc616af2628b9318d851cc62224c8912b250fa25a4b65f4924e934abd61629c4e4a4c550222b499083cd2616929f49892d25b317f88d87ba1cc44b692204f61ee62ff8a86f11a1bd2d9c9ae169524298898c8616242f50a7318a9374fc9bcc6228961a94486161de11e27e36899b84551e931264f91f3795c45d20429c6571122a27c4790e23e56a50c21848acbe56264ee973e86f14a8f14a9711e9392e774ac2e4a15da594b9788da49ac4b65e46cec544a5d24d71d13e0ef96ccd471b126294929848aa351e1c41c66e8f22a23e4b2f4388f2448d4ac2deaa9)))
(br 75
(br 145
(k 7 5 11 0xefad9ec779522c65b2b0f7150b12e4ca2cd5a3bc56cfc2a45899506432d85cbbcad3d829526b92b5961378eaa48e92d468b126f1d54d7c5c844972939fbbe5711152658a50b93cd252632e66095af895a4ac44be4a4ac9574aa65b070ee9a8b93860e4bc4f89d97ae4ad658b2a6a8d0a3469975f1462b40f6b15c95a8da8cfe5709)
(k 8 5 11 0x12b257090fd95a0e1c47a974928e2c32429985acc9090b3e81fb3f958839ecf311216914aa949092b04aa449bc74eb110e2889110fa48c54524ea9335c1dd24752b2760ea9f38c1c49ce30b7a827c61a9657110fa244909f4953b8c32de77c8656186717ac2ca09419f87113e7d519411bc88a952b0792aa41099391a657488f0e190854c1c59c2cb21745460e84c9ce29d26e9592b0f70ba49091ff2b53a35ea16c2953b88a0ea92761ac27cfe7b92a1203ddbe572509195ba623270e211b5b11a494723492d1e1c5663d483dbc838f54864b2f3dc2d2ab1))
(k 8 5 14 0x4f5de28ccb4ac44525124e43ca4ea332d2b072129d02063a84a0c1dd02838a788a144ad221031daa895d5495d2613157487b4f412eca49e5a4b6aa2ab272acc49d8af658873da941cd264fc39a4f553dc248492ba4c552ab122a24e5b83844d04aac1d15053cb52229c29d13558ec45d2a920e8a893895296ba0baaf8ec1c54874c9cb711456762a507163092722c67e254b184c56564550722a4fe221bc25abe0f3b09f9e84f9c6631b4191113d9489315e9513ee988c9c2bc49cae231565883a74528af948b12be2215e7384877ac4e98aa4c36a123a62aa73dae488a2a27c57c54b646d732124a50983d6c3fdef2b518f72c4147113dd4aaf088c9e622148a38a9cf6ad)))))))
(br 122
(br 100
(br 86
(br 69
(k 8 5 12 0x7b2a32b12e3e66f2f1fe215460873e836a1c439aeeefd262305fa1ed1f0997c642934f495fa155b8dde3228e6a23c35887a3bf48cbfd0b1b252a186b5188ca6f6f3f65e0fd7fa1c7c871aecbc38843bf5827cd2ce64d43589fa1e8efd4cd0b17282296a61ce52282609ce5a1cc39be437cde621cc610df3707396bbc52836a852e46452dfd820733bc95f25d0851c4de6b9792f1c41ce5a52b052b0b11a7c93360847d048d1c49283b22f412b8f622e611c51a593e54634d0b216c113f4b4f685db52a1a6c12624ac944a91aa70c1999c65f15)
(br 81
(k 8 5 13 0xa0b4e9254c55190f6292b126b414291f250ae5be4e4c4a0a568f304234767cabc21c4a95e9f3f8a8d32b34d1fe0d67f2915f358d91b2bc47c9632fb0970e27b4692d448ff304890ff7d9ee3612f38a34939274a9ee2aa71a62c51e4388f18295236fd09738a3735ac92b2668ad644ba2a4cd572f96c24285122f9f6438ab10f5b15e47cae660f28f5387ca14548c68f079528a707245057a59c4612fa3411413c8b5138a24d717)
(br 85
(k 7 5 10 0x141217310a13694111793cc4f32f22e7c8718a86d52a1c1c512253318587b8490b129539c62a1a610bb3b4cdf31368564ded30e63d8de713ca544386d22e3be36b14a8f91cc8da1d42850719792d7f87fa5e7125ed38a8ef49c174e20e295262174e32f939be162562532b0f34358bbc4a4a1bbd621d52738cbe1297)
(br 61
(k 8 5 11 0x8f0daa70ef949297dc2c8583fa16398392f2508f8d88f2367d3ee968712d22af95383e4bb0b2364b64e8d14e424b63e40cceb257d9fc24efb31949469cd1e1f3150794790b77a7f25092d0df3094bac49294121642e12ef21626b0b69c951e42ca19de1b4ef8586d456b7090793bd5b2395b1ac83db4e3254b860bf4545fb1b0c24692b4bc243688d7cc554f2f1250d3434b95912f2d2124252ec11c4de7d88dcd4819278aced4e95)
(k 7 5 12 0x47c2c42e521bc85a5e4a6b21635860cac92941b78ff999acde1099a9cd1e46c60d3c424c1959cd4e9521622451184de08f2544b9d48d8488d8acac468533789523498a566f4788d1e55f0b398389bc4b62a8d051184de8f0de47aa64551aa735cbc2f8633f92f4483be830b0839f64a8485d2a4df2f12b24e77c2c42d2b3c92e4ab14b8939fc49cfe0ea939fd826f4a87d058d2e2e979ac3e92f37c6d0eb3)))))
(br 74
(br 150
(br 133
(k 7 5 12 0x1f48bca42d8971f48d61a3c1bd56478589538b8a59b879af9fc5492559bbc4dc839f56254a3c963bc77ccc528b126d1cef5915245eb625d661259b860a962e4b0ba61a2e3cd7cfe24aab24ab3092ce5667d1669494a8b779012849c8faa906b2867361ac51f4b0b147a6e504a08549666fa4c1e4e272a9292b14688b1428f186a920229329ada2aab0930bac3a4ac4ef2f)
(k 8 5 11 0x182388b19dcc4558c161846a9517490f628499a86c145cfc9c861a9461aae92156a712953ce5de14e21ce26d146a554c6c11341a58ab14aa30da7154c5c22da650d49a5a7a15653d064e978a91a74724f2f11225f7b5492f93d4ca685354f4f4ce5eef8dc042c4b32b69fa5e5e182738b895a7eb113f97d0c30c8d2ae56d38a92929a3ccbe4f09256126b10feb30715483dc9d666f0959cd6250460942a56990123552c38a86f13d3d9fc5bcfab134c61851b0e7611f4997aa64a12639ac452d4228ce228c4896228e974f35aa62f07))
(br 138
(k 8 5 13 0x22c30586598fb589fc3b82bcbc2adff414592f267034ad4e4ad1b2568d9348f4fd86e112f18733a7a56272c15286f0d295ccd4e061c05417fccd2b55b4c3f8b3212ab25f1737884c5d4f2713f53656425419391b5c4a6ce423e5e30d8212ec39fd7c47983417087fccc9dcbc97dc47fa4e47d045668e51ebe0d68f97cac4bd160d62854b3961cfda629c60acc3d94ac30a38ba7e60861cfebee10c33d87b262c352899a052f5393313361c0556d326cf4428e2153012445594e71a49334ac3dd9c1c26b61869a865621327b38619dd391570997d7c4e54222cc370814a8ba1cce034b053b0d42fba688094ac31422025d538c328556d31562ad161ecab61b867a6d06d21317538a723c30ca79cb855252457d099e8674f6824f4a1adb291cc84a5cbb750a4a12426868f2127b618930ce7b53d35628d)
(k 8 5 13 0x24e6f1a6c31a62c64f3d0835883d8aa4ec2ed2cff27598c32672f256566974d549f434d4a2cc52cde0630c5897552ccc30d636d948bfcc4fb1528d1621cd39699827d93c2c9e842e6ea6a7a6d1528d98853696a526ab69b6520f3250f32908db1892d3d5fba859c95291c279a59ac1bd270b8188d2974d156790a37dcfc10b37acd0a80b064f171495d54a16271989652cb2501bda66b24a7b53bbc276a798bfc3bcd313fa59ee4b0124e252a37fbee9a11b2708ba949e52e7252c77a1662ff0b33f85d4949e24b4d778c353d2569845aac49556d34293f45d2f93c067b1b0da858a3bed379282acda57e0e42d83170f683c94e60b385a4b5d1625d62e3d89bbbe374d818808b1163691563bd634d2e8fb254b87b13d26a8c8d8c1498499f4f6b10f6b329a1ed2f36aae4f09)))
(br 70
(br 88
(k 8 5 12 0x40c35a063ee4ea512e4ce5e0e733286db0b0af3e85788b976934b3ed4b1b266939032a63640d1b2372f24e3edf33d8bcc42156dba9331071b3ec429c66214e7b07b2aabc20e4f1b12e5284b91b3da9ddf03a6c645192e1c45f0fa9783d389ec0f4e297408fb0a73dcf428cba514e285c5df309256848c30bea11273da0c8485f8ba9c923e4292c3528593d87f7cd2c9b94e29e5e41ec3271864654e972e87b25c4b8f6791cc7cd3c53df24bcbce32d12609ea576d2ba8cbe1874d0c340861974b2186925f10b7c87b7d8c2714785f1fc3d97125f412e994aa89719c49a69c54e3fc61a3caf11e57a7a4247dabe4ef90a77f91e1d4f9579ec7c9863e4af7d82ba8c439f6a18b97d0715)
(k 8 5 13 0xa122e52c52e2e958db150a59ae2e799e84266e0e3492262e8f0e246d172371540bfd461ec4bc65170f252632ff12f0906b8bc565ea71151b54e4284d3bca71f261478184da8f22a25d872f43825cc28f1fe7da0c3ee2e4ba9d46a90e63e541424a73d871296a74587b1f63da9c3dc6c29d17170613e89a06739a4ce21ec8b53cbc11731091a0cb6162941cce245cb62f4b3c895cb484c6c9591614e7b8493349df719028666677d83da043dbe54e14257458832843d9c4508ae59106819484fdf7331f614f4da5c9e8207b848f9999c4409f2a797c54224224e2932d94956c4b52707a58988732f8a71cd12577d853be45f41c5d46af))
(br 62
(br 88
(k 8 5 11 0x2a33312781acc4ce1624e822fb043e6162bc20d5f171073f93885acc59853cdc9596d4a7f81c943066e306820832fb06321063ecf6f92ce4b0926e40c3e697278b83ee932712b52d535183877c0c54a0693c1e5215e8f15e2058283127a7c6c50926152a53fc0e320d47b0f6472060f69193d3c7d8933d9cc92be6134d10793815efb7cc9c93c1e4a0a6a9c7a49dde8122e3ee4ef984cf4489261fc3dc9c47aa449b041ed224991e9e23c1ed1f0b0913d8f92770720f4b41c9cba24449d823da4c8387b0b70b7ca3ce72d)
(k 8 5 13 0x48c2c448932262ea712222526af21625cba2025d92a52a514e8d893488931863e5262151717089216931b528609177ca9c4b880bf4e18b88b8da94d73d12e25e022ba99c6412dde8b6083f6027711b85916a50c10ef2d858fd8ca5d6608e8b1024a4de7b102a122e1ee16a5578c309122e3622e2e3f57745eba4506995d163da0445a2ef9538e112645a9c48926af08b8d89313c97968e194893117171f227c2e4aa53c89116645df2a70898088970845c05860fda489336c6582a51664baa4d72f08b22ef95089d9ac35c6c96be54a1fb2514a47cb45994b170a5698ff9794f3fd2d8dce55287))
(br 66
(k 8 5 12 0xa48ab998c349c55b4d4634d019788358c54488ef589012c9410aeaca8281162f950c94588a32c49a25e6b11349528b147c645091511f19a68a92cc22e36117153bd34d62a42631781acd0e6d0b193858927135827f0a13054a1fea155b4e2a1472714258a4e7f8b8509fc284c1528a4c9d633f0ab699deff125598ef55c06373d11b859464384e6ba6d28c8755849602b31a6404aba4a24465393690ea152859a8c618c370a1c4788f2372f4399d52fd)
(br 126
(k 7 5 11 0x4065e6725e8b9e414b97c062a1bc5f05d35c051930a2c3592d25aab04fa8d2e5e870f622e5e4044990145cbcd20c197917173c87904b3086d8acbc458f29332a9c4bc8b9b5c225c9291545d874b14e30ca235c6c92c2e028f06d619194e426f5d2194e6d45830dd50ea11018c8a790b8bc048b95e59a4853c6c22c21e02a397c5e6a89)
(br 54
(k 7 5 11 0x4050b17496a2ea724e59845a9e3638423cf71b0fe30d661751f1735cf44889e22d175383da9c1bd42911de859014dc860efaec2d662bcd32668dbbd4e8b116538d361a3cba2448b12e45cf245a9c216d361a3cd72f22e454699bd1e87)
(k 8 5 11 0x22a0f6b114f2f4891349044c0e3238519ae840513193862a591c29c8772a246e728732823e367b08f8d9fcd23ec8aa1c699498dce51229693d741566f1fe4f171f68087b1b0ee29cf61aca72732f708e15754907b93be4fe1c27ca25a7152ecf434e9e5987b14e932728f348c1384f221d421bc70917439e4b226b4b2932f4e5122327b1f2a6a728f22e40469d3c6196325479d429eb38b94e9122e232c351a249a3844bddea1116273532368acf48aa723224f1b9e94918771a5849e374997c04305256987b114ff070a7608b12443da9e4e34e0e8bbe445d1225c0d27f61a3d621ec8b1a68f16107259d264b27186478ab30d2e1e5167797c2cbb2d))))))))
(br 88
(br 125
(br 70
(br 138
(k 8 5 13 0x53c3da944b87b1d5330f683a38f90ff4952a3c8bbfc1f4a34794f27a99a3e8e45dfe5512753d1e12a568a4be5292e9fcb7a569992b524ba5252b9ea3e8e23c11f274ce9b4340c24a3a2e4a45d7f933233291fc4c62e1d6928fa7c6c52e8650e5a50c9ebe64e524a6ca65628c45df2830e64197caa94b94a567b4087b0ee51917293073d9754aaf0ea57cfa0553e974be0ae5d38851a3c28d092e97c25e9a294972ea55861f4578552e91e5f15e7c87d409c41754d619434ba54f62149daa5330fe3dabd960bea32be0660cc967fa38a940a3c40abd073f)
(k 8 5 12 0xa5054d1e631914a548af948a6be49ea9a534b0cf5f2812c21ed5ea527a29c3dabc9d52cc62e20c54d44a52921f4af25d025c46590a4ba06a34d8cc9c939fe5445d0af93a9454bfe524c449e9f4d8cc6c8d83e4be4ad364e095939ec11f432ea5c29c3ecf453a0e4ef9a3823cc3b69c43d88f2ad34388a314639974aa7d40c24419490d65f479172174b137a6c9df242d2e45c3e51e14e8f6597c4fe967b21611e738c92c4fe961ec7d29df242d194b9768e2362be334b12e488c35394927e9709a2c8af2dc9cf7290af3d8ad8bbe54a41c83c5d3f505ff2d))
(br 150
(k 8 5 14 0x4b96f47865a3e6f0b12e24af93eaa49f8a71062b4e6973f94d0fa4a90ba5b0c3f9157c915618711fcf74f12e49d4e56841c5420e4e84a16f93e9ccb782a5067d8aa32cb4794f4fc1ed2a38871152274e2cb22a3e4713e9cefa2df0b09541d2e9a8f1cd1c20c4a9f2550af53d2e4e1f45527caf52e1626e9f0f21e4fa8f0f64b9494dc50c1c7125d1e2ad5e45d293fa56b24fc4a87918c3cb0c425073f4b9fc4a832a547f6191918695419415242ca76833d9271064f68715282a4c2caec652e454a487d41c9ca4a669387ba584eb0edf0b7ca3e8e5d0a4ca44192e41cfb513f8978c84eb2c9f8fa13b0713a97949c552ff0f641e5225d4b09723ca63225c488e449cf69f24e3e4f6af858870ca3e8579d47dacc955219414c792eab41e49f93a9c11cba32a544b8f92168ca5c822547da4b0cfea5)
(br 140
(k 7 5 10 0xa11822bc50e4e29e9683a69f49d0ae87da69e427507292bf4b3f93145420e4e8dd3499a628a83d9f69b4b47d1c14e79a09659da628a931263298dbfc4383c8cd5a32c658ff254e854a74ad948af0fa14e3ed25821fd5f271473ec6e9aa5)
(br 147
(k 8 5 12 0x183aed34578a79ea1224a53cf62e50d2514e6341be44aa1608a6312aa18486098d3f8ad041f4951f24a9c55e13af918d07290c1a093f3062e20f4116b7cc5d0a2bd3f106c109f8c68350be4508175468f31cf4fa11742e4a45e7aa107f9eaab2907b2a8ff414e88522e29d42254a1429743884f8c683509f69a8127e212830f620e2a84883b7a9cfe1f43e8860fb498d87f8492c4e89ea0e2acb08bd7d5a106f91f2534e8a713a653e9ed1f470ee29c5389135a7cf211f170ca7d2a54641c1f43fa75f26524a539e4f6a5)
(k 8 5 11 0xae89d4084ea060f212ba1429d4089fcac2b4e73792c241cd4215ea13e8ab25d5b1515a275022854a2544aa7452ab4838395d13a8127e2b25d2066f25848f908547d0441d34319294f863509252870a7d142ad8a827d3aff08f5684fbfd3b0711e4b8733e949a389740c24a79215350b1ba89fc15e658a81fe834fa2f2146d3aa90e63e4af3289d1e5475581f2812953f379484125cacccc4b89d29a7b47d1c1f55999ca61215eab15ea10fe60ab44795e509f62b0b)))))
(br 140
(br 82
(k 7 5 10 0x454278a9a6a2b0326e569150612ea4cfb330fa4b4ff2fc5c96a2a9ba6610b4911ba4c0d1ec31021f51b1864987fbacde06a70633f8ef23b254388da3d8645d2512d474ba7949a8477a166087914997a2a7b0f62b4f24ec0e4a242969747f83c9764aa16183da4c3dbfd4e97)
(br 127
(k 6 5 9 0x8d10a1869d41c8429e9652e4230e365f3045692d276833e949468a788da0d4e46d868d0aba4ab653151152772d5691a11aa711a50cad8697)
(k 8 5 12 0x81d0ca10c181c749498684884a0d829d2864252e25e1ed4eef8aa3417e2a16c5f2cd42454b330453cafa6c6d067d0fa2362a2a294983038e8cb0a74bcec4f87b5391a8304baad1b09a6e3c4e8858a83fa74204fe5b598871ec42cf6b30e64e8849ec7348ab413a7797a15560ba9d0a1137a5d34fa2cd3b0341820d4f0312f40c2423cb24b461964a925cc4a09496187b20e062cf49106a1a0613154688487996ab4485c29d0ad1ce564252fa4a34468e68121620c7b3c90bb789d11b2d09d2da0c9693a469ed1e454a4cb45252b47c265e5d4bd1c14e52d07038e8ab25c92897998a109694c960627c25e5e77142818494d3a4b4b30871fd668a982454599fe96833e87d50453c0d0914e3bc77a9e767b10977a5d1a93)))
(br 85
(k 8 5 13 0x29d2f1d4842871746c54a687b2555a25e1234793ab5de22b17045cbea1a68b6dad5b2746c2451e620adae9e5298488547449a3a51d5a770ef8494945d5e8d8a897d1c57a4e4f0b21249c569de274ad3892746c252e2a53324f0b04fc9d06568711de9346c25f33711a15e938a83ccbc2662565d2fabd5525f438aa3492a5f278483d9e4079a49dd2e11a599494b9e68e5d09d1e61257a4e161532b0a7998a98d8a98bcc45495a2531746c55ff2d)
(k 8 5 13 0x29c5688d53a5e1533b0f6c37fc543e4ba529151ed870713f09397d0eb624f4195c241e44793e7b5687b0e25d27d3a4bcad9cc1c51e13ead299749384894a541752b5f0ee4dd4a1d46511a4d11a9517595d7c968f052c94ee29525a4cbd870b1259389ed6cacd3e2e474528a5a7c5dfe0e2a712553c9cff24e49df3079d925146455868d0fb2708d059ba52a53c9e8309038a4c839ce964752eff95841c563627c11e5d4e94c3893a7d15f52d4a0ee9797accae841cba7312a2568e97a5c3997325d2d1ec38592d25a8325620cfe4f8a58ba37031de174b68dc2493a124b49d2083ebbc7c8ee663bc9d49d2d8e84b899cb5f246c98c0dc21f24b234e68f61c2e6ea1))))
(br 82
(br 125
(br 144
(k 7 5 11 0xd73f14e27d46c193842a852d2b6af91999ab66a6322a12f071788abe419d46af116134c60f26322cdead999294544551f5f14b569339abfcd64554ed3047995f23fc971968f1969f156874e843ca4f9277611f32524a5196aa49392a112651e55e12d53a249514e30a5c8c9e55a41d1902ec5eba285295698427d293e687154593b13f9dc541be0e8aabc4666a2553794ab5a64d428c551905d30c5d867f)
(br 140
(k 6 5 11 0x1270458f6a7369fc3dabc578cc5392765a040f6afc294d40a93291531fe916592554a1c25693a6a29693d3e522ac60a7edf4913f253584393f4f4d666a3)
(br 138
(k 8 5 14 0x131102c11031713946833a352260d3449d8222c918bbe41fc9242d22608af19c9130419d02a19c8369864f5122a47e994d21fa4e4fd618ce6530cc4578859fe5ac102db0da627c6d2dea6ce616a1ac88da452d13940a34478fe459862344699d56a194a5446891659564a49295af91257c93e81156315f2a1b692d1feab9ca1c578ad07d49d2ec1206aa34c5495691012b4d359ec1a5fe7d69b065a304699fb3145c4885f47be4ca15a91117a4a524aa051aa3)
(k 8 5 12 0xc30a37cccc9492d51aa451931a6c9c25a973f84b4f727578d3297372972943883d645593995ca49ba6613936aa4a19695f116afa5cc4b3b052b0b26a2a45386d46836a36e230d434b94885ca4a10f6c10954ad61496b23e451d2d22a996829cf27b11ea308d4094d5966259449286521e4538d6ab0d6a37ccf64f1704f53e91928a952c93b065a14929efd4296593d34a58a714eaf9ecd6622852d4d6721a6a7ac2911fb31186a115a469a61b4a7b0dfa6112a509a7390a7a6a962ac255027b156a77ec9c5588d2452a3f52d2668d51aa6531b))))
(br 140
(br 144
(k 5 5 5 0x691669d13b7f8af56cc43da5645c9f4e853a5c53aadfee1)
(br 151
(k 8 5 15 0x70a5c1c297a6c2c0db2da388134c54595479b8931756d1a5defd14b8aa0205d8095739157151a64b4f22fa394b40450a02428c130bf480c552622c45b4c69a5615ed321d1c60a6e77a02933ed3ca594b7088d304a1a6a4e3045098337085a8849d2e9b017ec5c405fa12e608973cd268e2351b26b010c1a68a93065b4985b0c1de16292972a4ae9224f4069a9396f093a5d4452ea3297e869d1ca3cad3b25651d2b575c34b0e1ae828d232d2bd566993e2b2523a186529c98222c9a92645895a2d2e6111b30e9236a35fe11f4b46c1428525a4eab24e4d49ac9696978084ea044e9018da146092930b4c3486d182fd308c12970193a5cbc986205fa8d358a125c3090b1b23693c04195024c4558d34d9388146bf4f2a716f12e92116af708a9156286db5d8a8779f535609494553513560c760333)
(br 81
(k 7 5 11 0xe113e9bced1a27d161c240bbc779ec9f92951494ff11f3b4dd8611e384ff2fd2c1232d52dfeab8b9ac959823bc55a76ff4587d9287ecac5793746d2e2e932563be6e17c9da58ad0fac14b82bd571d4d60333)
(k 8 5 13 0x1ec98bfc2bcef99c2ca39558594724a0f75dbbc2f132d09b9de525ff779683dbbc12f2540d25fb2913380840d262e10a8b0d360a4ca4a62a7125499514ed4e98c0cafc069e0de30527171519294950e2f5f151ae8c1a4a022775140428677694c6074f3f860c055e5a446a5ac4a9ca494994a5b177fc742863a14eff6291749449e2eaf1822bc8b70d74b226e2864ea715e819012449f251422cc9332e0614e35a449f1736893dec9291ae111709ea762b2d034d0e1858ad2531b046bfe5240e3a7da79370ab1fd473dc6c40c69a3e6e4d450ca4508b33cb85df0b928d315aef1822994f49c0e662149329eb31feab13a3fd562668545a362e87))))
(br 105
(br 144
(k 7 5 11 0x12507d9283ec969650c9ca5a2a9d898cb49ea53151429ec7666097ad9431d2925095b449494b52b1b61bfc3c9de09f3cc9c9d9f55a2843eaa64a13b13b3ecf66f5f3fd870325e1fd5a27e4bd6d860fb3f1464b8a149cbe4a3fc24d963c942196534e95b2f0f9269292f93f1161f4a72f65d54ad996112a3ac8a994cb66707)
(br 146
(k 8 5 12 0x4a8514286586f8dbf481a9c28e52a1883ccc42c6eb2ad029a4e972a68b56944f21b423e3aaf0a2095a5aba393c915a1ab4c3311522bd073c8a907d85a0e79be89c9f44787d43c2e5ae103dd2d5a13f3716937c9c1526d4b52a2a67956d2c7c86511f4b939493e65b2f858f9051569e456d7ca6cb60e9120e1f5f252c7c9d65222c4596c3f8b68f0755599d2a214a5a370312622e97070c21fe962be5f0b3c89794d0ea1)
(br 138
(br 83
(k 6 5 8 0x1f51a81182525031d28e4e69a1166d29f4b948234d74f2763fd1e3629e6b81a5498a724c5392849ca625092c50a629c9de8da58cb22c3059645cf453d961028dad9adf32f)
(k 8 5 13 0x25e96b2c28e764eca96582869b2b1432d4bd2b390d696d24938af1829ca1c6b97be498850ca55a3fc46d0e0e182f951c7c9274b978a31274b958f9262690c1978c1989949e83eb04d32d12f77898c2d2aa1aea2c85a964a8ad21481518892147ca34971129304aab6628f3591d3856123b390a18eb050e3047c939b3860a167a6b11e235128715956846a7b2b709024b582953792d12b85b044286b24ca360ac2f90a1a6865cf5f339096be583493e9491429513d3294227a195465250e7daa8a32936d0fa6996b044c5462352aad45ccc262892928f4bcd63e496903491028f262895193d29e1febe36cc423c697eda4368a360cb44787d45a841ad43409434d1697e90250ca52ac3))
(k 8 5 14 0x2b4c22553f37056a5b07a4cbc2852a099986928f97b0c57a52253674a8534ada4ca65f2708b11617d868f1de4387cb0cd67d12735a9c818fe22c3eb0cd653dc5024e48b2664dca361a3c51885d2d373ca5a3fe66ad035d3cf2a798898bfc1e4c28b2163fc9f4284b9e52d2173345ab44f49328c8e41d3d2aa54e5a8765865cb44ee9f037c8f9166724b425a6b4592d51b0c439273c851a4c8796d3e927d25653e4ea7608ff1fe0a781be481d4e7a14e7f0fe3fd334597e967907fcccbe24d568750c74a593928f2d7f9370ff2d7e92f15a4b4fa4e435cb65e4d67aff9981bd12224508ed3e791faa308f1ec7f9895b1fb69948859b47f2a41fe173996a558618c608ba262a8c769e6b11a3594f4a86b4bd0a0fe4b102ab08e9be9e524a8de65e6ba5bf54f1b))))
(br 150
(br 75
(k 8 5 11 0xc10fec311a2428b77ccc9092199a5ea70286b72f618c13bca999c0499a862864a07b60cf470c964e49492be49fb842dac19996192bbc5854792c9e0218743292182ef385161534955cccaecedff15032e42a99987f0519792fac8b6b2ca37caa64a23454ccd870718677942608a13b8ef143694390711e8d0c33f9494ad7c21e661de4aefa58709dc7c8559977794cccb68513b959096e1ae83b943597c83da469325125ac9824a6929ab0e5f0b)
(br 85
(k 8 5 12 0x15f4cc9ca847e8c35494b93c04539de142a793925549332671d1c24bd5214eefa5d36020f248942a706b539c339186a97fc6c2971b53aba0a746a46920da45a9c3dc948ed260212554c04a111229e7292b8492c9df31510e4f5fe5dd150bef911a7caa5220f28718b150df2750c5c4e5420a9a9a6f254382869a9512552448a54baaf07b29a5d0d650b864aefa5837ccc2791a15b51a4c5c57542c30de5094b22aa109565aa4ee3e549151a6dfe4f2597c2c29dfe70844bfc8bc955321)
(k 7 5 11 0x29c9ac6d0b23a872360deaf85a548094e3b8de29e720ff4b04a5b4e50e11e60c2c8d4ac5405b8ebfd3910e42d2b1510b12a7fa590b97c9d8293092c1ca5a4f177c921126538ff4b8e85b22c9ca8e430da4588aa2cce93037d3e3a46c9ec54cea79789512b3910e45c21c93928acbb4b22e22c6f0ba3592cbe16b311e4dc9ac6c0ef0b2190b45a56724e423c8b85a562ac3)))
(k 7 5 10 0x1e48183fa57172d90313f3385b04428fd05b60c6e024d4c518af9252fd11a7ea162e10f4b08942c6c2150f3323610b1b9884cd3e878e91d9cb06168b15d206859091a12e4f9e43e892ce4ba11b1b47a5616c324a54d21089378c553c9c8e8a79792577c6e0228c474caa9242f90a7236a894f0113546e7a404a1a69be5efd8b8ef14b37a3646cbe16ab)))))
(br 85
(br 70
(br 124
(k 6 5 8 0x15a793ec6994625ed31f6a340c544093314640cbe2a15b4114640ca4409e4314a1498813dcf64f090e21c5465044e90b3d054a7d06a310a0bec5539e50317)
(br 138
(k 7 5 13 0x45895915465f52d979c453a2e810a722ce20af476147fd2522ad0a34192aa910220c84bbd0e748671de5711995a9c7d94e05797d1c9629dfe0eca722f2d49a54da073a3cac74a97172fa8422d0e3a5263150229c53bbc29c98c5dff2d50c744a8a161895538a777b84289390c51234c22ddf2f4088b14f270ba28d132f0674387fa0d461d52b175092725e4ad1c538a345bfd5b41)
(k 8 5 12 0xe121652e2e711f6428fb93a048485f06b2e9c66a29c48c6dfead1869c9527090910974d44205fa102a139d062e5043ca9d0b14e2747999bfe3a28c832a42ec2c36a9c3fe368cbec8ca365083ca7aff27b35a88811fa3c8a139bfe8317040c5c3b88151c9d4309a6a247da2e1f72784841a444a9d2425de5fa087492f36c642fc5c962541de279ace27b2121870ba5850c5e4e5f1fa9e94b2f92e6a45c4a87193c24425de384f242d094a9b526126538c329e972b0a76184a6834b4b65629e671d1f64d4d64b494d26664e44d4ce8553c6c4cd0a3a553177fcc46186d12b4c65aad538a72a50230c2b54e61bf47fbee322b42e92ac33ee162532b1fa9ecd40d6912eab61297)))
(br 124
(k 8 5 11 0x4bcd312725f1569d3469c7428c51c55a636a841f72708993c24205124cc40cbd0f150a19394b4f5099bc5cda1431524e27e2f378eb149693d34c1ae6ea727a34d3f25938c512d92cbc4bce29726a40893495464a424cf32138c9e124cc98a8327494495de870ee929094964f2f8592f296811414092d10327a788144924485522448128e4f2510220489378792053e8503ccb65e2a32da589f13f29909c62e9d1094565e56c45c55de2672742c859374ccefaca1c2827993844c9e16424246124f2290b21733073494f30928315accbc2262e5051549ddf2137850cbc49dde38c849392943c2e6aad)
(br 112
(k 7 5 11 0x890c344cdc438fd368a311d4669a1a72711659a09013f66a5d44a84369275982b9b4b38d897bf415f477ecac93a5249dfb418a8a149485bf43f50ac354a541e8da0868b1168728e2a4752d45425b4985ccc1b4f28b44b144bd6629659c9e3a232c327cef8d8a71872f12d97c6dfa25b2b25a45c6dfe12abfa5731095c9d2b41050cc50e5052a8b12f1ab0e169d)
(br 142
(k 8 5 12 0x2624c4de5661618b311a7217fab47e86f3f4a2908a59bc96a970b14b959deffa083cd2c9acc58a891d23f66e8088590aa46192914124cdf4b8b88934c7ea4f4180824c85a09bc2e9de8785869a162a12195d049a8e9549a733115a09154b62e937fa844d662112870a77e88b29dfe29c539fa4b28cc469c84909372e8b34850a29c25f4b98cd5fb014e82c9bc698e9b8bfc379d3350873f425e16413793545c4eb2c62882a77fcc469c855a27436a144550659c5d5269127598ef1a677c5497a021fad38aa9d423f4a914e54a5c858e954acd3a0aa22cba2a4297177e9beb6890a721d4211687a0c558a81)
(k 8 5 13 0x970c34b8389bd2290cb4c521654851a6a412547d9c4849354fbf64e3bc979c42552f99c2d2e425211fa85d05669d07331439c2c4ac9cf22ce421cc8b24e971f64e8ff4b9a4a249c45cc409f99c851715096cbc90bfe669738ab4254ad398a32564e254da2a5663bc85bec7d8fb339b449e2f2d1867dbf490ab62aa10ef909fa42462cf445c84c6ed62131baaa749b852cef2f858892a6362142869654a262efdad842a848cb169a1f64329c52d06fd2cc27c3edfa870ee45c1de8b2ebf50ea18ab14554e21de1620c4bdfb1959a765281)))))
(br 97
(br 84
(k 8 5 14 0x859d48d870c6e0221e166f1d23e50a9f07d4387d28dc2254338909fb1b42cde87112225fea33a91541cff2564b0ef0b4bcb429cb325c4b9671d16685275031911243907518a306f43c944fa7f217c8969f28713e439b451a5e3a4fc8390741ca53a29a41e4a21c509129c9f62ae120e285338abe4b494221ca228df31d4289728c21c329bd0ae14ab4c4486d09f50c5e7e28413f21839c44b87d83a8c28d4209f83c853a819491710b150faa304fa8483cb4fa2844f8df074ec85f2fb0ff8a935438ff14240d1335748408d3288d39aba487428ff2664a94e970817fa25468d)
(k 8 5 12 0x45d399abec236121ee3a23a6d256d29708eb4c51c65c20ff359b51b311a6243177dbe442cfe42dc251d214be32b31c21c3214e92a21441a76321c2d305f7087f902d34e9f42931b0f28a9030770a554612a7b03d9f44ea0d031912b0d703709f24d4a8cac12b4f0fe5d9590913a6f979ad02d303cc862efb53b044b9fa40d3a41d357c92f2742748537a0410e4752e5d3a82ea6a75858e11c32b2f895080cbdc29737cb56622efb08ca2a6f95b846996634e2a4663646d1712b4d2322562b2922ef97da04205f623b350da95988a31317dc5c4a9472b8aa354ea1))
(br 112
(k 8 5 13 0x42c7f8f942d2228d0e42d3ac126629c28d3e439f62a21e16a9045cbd1a0f27fa354e2bc4186f3be42b34e84fa96a70fa2766aa323a216374e87f3fc51a1cfa9760c644191948495a094e12a8b0f64bcff439f44292a29e319f49512a9f49a9d8212c9f25a296f98e8aacbcaca732d8aa1c988a341841a367248442a1c4a6164386746a54de1fea308351a7c28c9242a1cfb331018e828a147d2068d8aa9c4a92d4f88d88f85cb50f2554b4c469f20f946a8e2a2164dcce9321646d0611a8f9684b9f5a68725a25631a354e29c7fa2422636873ea8d522544588b5392a12b53c541cdf31722e8151a355e40ca5cb49522e1be3652d2f8591714b96c2ca7c6e324aa1d66a1)
(br 70
(k 8 5 11 0x11715115409743686d08b425a6f92ecbc20cde1c4fb9c8cb505190717d871498891c66aa36285725412b3ec54e63a45f459065d50abc948afc9e2a5084ba8c41e5ae9a085792f2f1a650ba4285d36b37834e168da544b8a126684a5c85be4bb2f1313088db4e06e99a89726aa109796933699f7311d225cd38e874c0e32524958ad05fead26614e3fd971935897266409f51712e409f29abed4625aff1198bcd5d2a9)
(br 124
(k 7 5 12 0x3eaa44d64e0d65d51ab456a16314b4ab51626a8597426f2f859f65aa110629e4f6771522a62b2d4e18a32ca18acbc24b274e8bb0b5791532c454c30b54b4c4fe2a8b88ba2a5d56862c9d1516b93c5c1753aaf9e820cd7270c19ec546098b1718b5913a56cd44198254a0546083938af4b5527d26ead82e841d7c6090b518b8afa0df50249e6a9d0ae998793f8ada2f374ecde2bf37143279aab642fb)
(k 8 5 13 0x52451a5e71484a126a4a8a8a5c5112a79286b21278accc379430790bec254e29f8a0a5f0b25a284db094b890944928fea18ab4c2127b14315698698e2a10e7672b29aa8c20cba41d3a1ed5b217dabc146979686142c51c95a63fcd31074ba8c274e220f2d56c85f6a91522b27f8cb3787d32e66ad0cb56aa52e045a754ec107d518ff908e9243359d92114735a8ab42b52e4bd219daa5a60cba090b99ab4a9054c6d061d2a99ba842855e3fcb78a17fcbce91417fc855a202a33a52154b4ceb1d1520d642aa4c50a35498b15051a6a9d41b063207b37a12af13aa90a7628e95484ec84518f71bada7e25490a3242516a760cd4404a157933548fd25f1553c75a613f0bb394e8419165d50abc7e89d90946a904ad346289550cfd5e2747ea2f3f54cd5f681)))))))))
(br 98
(br 85
(br 124
(br 158
(k 8 5 11 0x1a69ba6422985432513a5686509d41d64698e693518449bca0a6e933cc9c4694129491a35c229c46d050220442946a19282367e2950ea110e817dc54505390cb9fa4afb99892cfc4fe6f331259f83690b3f99a1c4fd39acbde471124e214939e46d14a21e2a93933615091549e824fc28d432514e5189d5acd7277d835b2c1bcf2a714e99c8c2be6693d0663171265391757927978f722a939f840c9c49caeaf0ae2051135cfdf623527046a84e184cbe6e52d292bc84aaf2f11597b2e8313)
(br 137
(k 7 5 13 0x13f4184f42a741c53a46c2422c4248ba0cbc7d97da0cfd1b15139978813bc9ccbe82fd1ee7d9275be124262a4245464efb103414e8424df2f1de9f8af0af37d9e4e4fc9f9022bd262bcdf270de40cbc49ddee7417e9178ea241ce4a49e460e61cd4f279a91555c53c9e824c49ac2493a2b230289126f7ea4e8ad065e1125f22e1ee53428fb8aa1c8aa2e7ead)
(k 8 5 13 0xaf93a6e56c941272792c5c26e99d3e031d137858a795b253ec84cde2e4fc475a624e7f1591888cdc8490988856c962a15b157d888a2a4d4fd3c4ea627d8fb3591d1f7152fcfe6608ec0525a7a7f1524a77c2c8a8ad53e4b17a5a1c888652b62a4466e11a9289bbf498a3533111f62b64b151f64ce6e2b64b099387dc549d22a9288aad0ef4c95b1d9193111d80a626524a4453ead8ba8c0ad9bc7438a832784893504a0c262a07749dfb0b0939393f9ac26622751d80885942791dc91a748b810e798ea8493a76121de2b4f16f84915919154de82ad92cbc8e846cdd238881335f9182dcde9f1d80842d426d07997a129d123afa7e2129d979dc425a6099274f30997d3c39a164cc858891191ab64af7)))
(br 138
(br 70
(br 137
(k 6 5 9 0x1b4508ad9492d1de578879fd1682fb0ca06739cbc9488cd75c255e825dba8979cd5b090ca1c55e2b440bed4a1754125a1767a1cd5aef26a176823ee7a56cfcbe8b)
(k 8 5 12 0x15d4449e8a4bfe87410d72b25f192224444f4be6b2552d11125f3f30d0663170d60d71936846c69cae9b3d88a9c9691122f41309de52632444a19589aa82ef056d06621ce572926295cfe5e2851d1de4cd5543d0425f19506bae112a4d4be26aef16f77a82612d877d050f119ec248d8710d25757857cacce4ac1662253cff33c6c444389a4ae5051105e4d4767199abc30a1250529508a6cac426834f88dd54620440cd4184be84d043990932ca517cd617c2fdb4206daa5a6899c24848a3a9f1b8b899bfd3f339850f119ebec3d9194187d97ce20fb2e8a3c6d0b384d23ec77d2ce27714b3b87b2b87114a88bed5f2b4a9393ec388da9f0a0d2e16ef438712bc4392d389b4778a1bbd0e4c52b4ac2e5e8b))
(br 64
(k 7 5 12 0x3843ed3e5084fa7f25a58773ec8a17d168724a4952b46652465fe80cbc8c92b1c2a10a553a4b199784bdc221d4b19196ba6d13932897a8497c669a256223ec959f652a842952597c665249c284ee4be3329a0bf4a0919349c2506224ac4665e3da95fa10f2f067529c3191c2a136cf4a08a7bbd019788b0854469f014389ed06271d)
(k 8 5 12 0xa0d9c8b27a22e2615b3598a24a79330ad99a8ca22561610ea925689698a78ad5194428ca944c76460a96594d50c9acf5de891fa3f67a95a0844a1427d12505521b4859ea1c428833bc8b448850517788b9fa266a18552a309e8897ed04529534c441853d1e889cf68219442c740ca87969342163a216321dc9e9949aa16825d08522c89c2cba6d508af2624467a25436cb4df3313577a328e83d9684392f44ce32d36c243690b27b13227192ea2d12e12161a65a19c33c2d423d885c9526254406321748d877929ecc26d4391142c8e9526b23a8711d549bc5088ecb66317057c2e22fb4488725444d5e10ead7782e9139ca1e3a15b2d12d174df3997a84464ba28ea3254f644c9537a248c88ea8e224b519809a516a5)))
(br 136
(br 159
(k 8 5 13 0x46cd426e8d9ecac2a68b56c949592ba085f21c9a89f45a266f1d0fd3689325a8d45d2508ba828949abe2626a8925a8d028f4189a366a282fd4a9848e85f8992d0bf374aa6547271fa2367a3f53d4f87b0ba892341eedea57d8a0bf4339412fcb480a27354c93144c3dbed5e234529ee8ea272d2022262735113968ef3d92d44d59a0a5414a8d9ea3a282957e985164b44f51a27cf71725a14a658986151d379e89511643a94296268db2becdb390d63ec1651236c4ca0a54ae1ac7dbf50e40498a563bc9544d044f68e4f666fb7f89510e6d0a7332022b64af74fa147b917252aa93efb137a2a63417e827d46891ee27d0e5314a999686b20287257252663aa9)
(br 145
(k 6 5 10 0x1522553914f98a4aa9aca272d26628eaf2675f9ccf4146494acd1d2aa996cac29e362551311a3685f4ace421cde1c53228359a3aa65aef)
(k 8 5 12 0x13728afd0afa2a6a476b3330af137a9a57258584a8af85bedfa4dd25266598eaa48ca5623b33579374769f392364965a1dd252654629d2589c9c4590a10e69368f71ee8146842a2d2a0ee950ee4693c21e328125a51c9c14c42e4a7743892cb52aa95288ccf43de6e4f6564f62e4f6666f07ecad2a5043f507194291b0e72b0a59bc66728b2b2999374adfa45d2d5667226aa308b34a550afb44d34236123dd0a26456c4e4e2561850b939d42fa4e8d12713e77bf5133714e1e837a26261337d29e234e68b9ccb52a1ee43a7c1a672a525a9526624c4d66e3d2668bc652d3483d4b4ea89236938a711739968891398b98445cc2879ea34da1272d25a999a41ae5a254ee42d0ea525a0a2999ccde26f1d52a255331)))
(br 132
(k 8 5 14 0x4bc3fe5615b719bc74a0a263bd378e92f1c33509bcf5df1d39dbc1bcef7e93d44c7f9eeba4bd0b4b4ae93b3d939271321eebb3d4683deba8b0f644e4e9d05f89913227371b456aaa7b0bea11c6ba44cad93a366a0d33da64699c41b65e3f6822b66e55c38a3493ae9cc7e8ef079229ec8d9ec9e53312822628ed04f6384da0458e88b9b66b37089256f78ed06de384948e19e822cde3b59131226a0dbcae25456a241855a8d35cd42b68225f2d24d1c1248e88279778384ca3acb55e234cb4dcda9393cfc5692d46853dccadac856cfe261c40f24570a7470a5439a3a1e55a077349153a9926a465c2474c28d3d8a11c4899ff29092a565e4689d2346ee13688d12f44d3a9925e89ab44065e29d972d10197c764f23)
(br 126
(k 8 5 13 0x4b449e2645e7245cf73f1fe378ff1d46fa493d4fc20c7322bfcbe2925493aff8d8224ea6f24e1731095142a97d89ea062e08b4a932712829c92a5067e813d893a6f0b2824f89385a66632915a3a83cab53240434ab4186561855d98a648c92b9fa04f64e498cdc39a040a2189ccde217132263fe56f74c92754895bdc3be562a67f1340d048986f5095b4c8870adc4e82a15484fedb1314337465031744c74929164c4de4c4d25752d9793f2932f8d92524b0114956821d5b37aecc61625e4f64a81273018b825f2753c6c2867280c5e9a4dc512851b1254c65f0b94898a2cb49ee1be972b20221699a491754cb437a2e9583cd2421ebb3156cde3a2a444a021ee813d8a39491324af78eabc2874b3294eff0c244ca8c0450a034d8b8a90f6811532920295dde4a22c9c9168153cbe32a5)
(k 8 5 13 0x42d051244d270b0f7226398a5cc6672d14d52c9616274a12462744ea166a48e8a96a9dff1922e2963228523232e122e296334d369414644bca58cc8ca7a6e504a591a26f71062862e226999894127e97c4e47274e84d5234ca74709b4978d6a5282a68a5859dca09410a654d36374f06d708a910e54d354b19928652272306f458f26d23244e825391b27f1345a7451a2646d13a091b3d94938441c4e469910e07ba5c94f24c8a915234ce485a666a21c4654f392a69aa5969270ba42ccc42a2c9f89d5192326659e46ff0f652cfdee9926621c9da5851a845189d20c773ca664e1ee3dc7f92334cd53a993d933266a913b2708b5389932cdc525272a5332d52d3c9792f24a3dd2c4bd4f271254e90b33918a78a77bd3440897a4e7ba053b2552c663b01))))))
(br 82
(br 125
(br 138
(k 8 5 12 0xa688169a3411a9165a7c7c89f05b309024746888a3499be6722341bcca46b04d28b06b4692d1f27f05da3bbc2e850d1dde4b15a2b45da39bd1713216538449ad3e09586f9eb04fe9f1ada60f4a73d87f0ba609bc3b8a490760ce4dea11299c9390de24ca5821a41be577920f6d0b21842d9a45919cf6228d45a54368f6698a12226527e2353f390fe4f8a7c4522ad45a1c4e4f60f67d1a5161de89888449171108711622225019a9ec21ddef932843ab49993935867318489acf6c10f617c8935c451aa3)
(k 8 5 12 0x3ba4f2d4e427ca72323c9027b28e4f4d14629c9f0df1742d2a2169513279938a94089508ba5c2d432927e1e64a45d1910ea1a691914727119a591989cb66b0124a4960e1ac8b88942ca73c9ec46a02a393be414e4fc649ba328d9e92b7e89f34c3b93ea313e51bf55259c29e320d643994db3d15e32a32fd12a368cb21d130953da8e761acb78d61ed4643994369bd172d167a686b15e2267f13968f92551912a28e66af07b3e4c2a79ea367311))
(br 105
(br 136
(k 7 5 11 0x4743f5123f4f9328db3125b250b90754fcde2e41c8eae49589996cde664ec47cac569ec3a9ae4aa313b48d4e47437cb5399984f86d47c0c47aa64af70b610336a3d964b4f62673945896c95462aa4fe72b943877c6c57e6f2b10e0df39459533d9f2244458b99fa575f1173746c5c96c949ba329693f4b432cc21be575f46cccd73d)
(br 138
(k 8 5 13 0x49853bbc6f45b048e8f92358214e8f11a41d2b9ca2d0219cc111aa721642d028f08a8586f408b788d8e89edbcc26f60a2e5e6b182224ce096c13f840a343f9821fd4224c65a569f9ec5c4fc94b61bca720453b04d60fec13d90b4b48d0599690746b0497a163fa8516952322551d11a95d251927af93e92f4d4ad83bd1692de48a7b98a8c7c86b182f9998fd45a4a27d2514240d743f5032912f85cd6322351d0531ad16fd26a8b9171975d97c2e6287)
(k 8 5 12 0x286720b9539034b0fea194cac262929fcf625ea708153ca52524b313593107b4aa3c2da7e071b050a932f94856d2d2f92894a642bb5956c96630b1029784bca6a19295b087a5853d2e5e530a7a5853986ba65988a108b3dd432503147917315685be6e98984f7040a9b6da887f1ae92576634b95c7407d43b042976f8b835d3d4e81278a713e53cf60626e439e4359314790e6d040a3e564bc43b041ad4e81a593c498479ec9f9ec0e520de8b0fe1bcba4dc7a9311e23d26a30a10fec18ba1c1ad0e81045ae26f0a740dbe56f7139a78229854e494929ac47cac30498914c28bae88b21c609f69222c45bdc4588f3032b35a9d032f8ec6406b53d3c29cbfa06cb9ec5c939fb0b9891729624e46cb1161ac99ad88b24d971d839070c26d08bd3d4e790939e62e57a864af9)))
(br 80
(k 8 5 13 0x2065d204819e44094c449154aa7c7b8819be321fa6140e6e1bcb68f13e872064941e54f3d7c805b379ff4b819e63a0fec18a90349489cf50122e80c748190b4c8cb53bf66e2648bc9c1e5330111b150f2a796842e72670fe1b4bb130de2447f9ca1c8583782d9bcbb4b42e06798ca4c5ae2644dfa3f446cef01a58771ee4f4bae120283889a16e1ae9bc2c8f73698229a7e9bc539b4bb4b8c92d13e3f9295cbf4858b5cf626f99b88bccd010aa2ea72ae88ba9df2fd1fa1dd351cc64c247456a722b4df0b1073686d858772530746a5427d5a870af85843d342ea17359cc662a8b)
(k 8 5 12 0x1f58245d461e5036590720f173dbe424d963e4a73da5632e27151268d9961ec3d9264387b51cf45465b138b8931ee7b53c441e572126cb26f039987b15e1ad465f10e4795e2bc8f1267924b2e2e22e32cc307458ff1174ecf62747965c0d4e22e53bfc8994b998a597c8b8bc2e5a2067bb2c0cf3d659844b62619c0c26d9ca1ca9a4f1365c5c65a5a8d92724e261334d67215137cde06cb7ba9c4d69e29e2e2668ba7c5c923719b89eccc53a3b3930a2e22304b9172518304de6b65ccc3591b81a9c534d24bc1a6275d85a2e2b19))))
(br 76
(br 125
(k 7 5 10 0x45ca3c8c0fb4793c244cdf3112c69ea024ac4ace6232d28228f2709f4a84fc6e93292e889a567388bf43d8e641d351258992599be516ad1f23e499892a460f2d3f546a9222446562048da121ce5228e232b7e8b293e8dca413e5d9b84fcdd2b0912b119e9132272d2be46ddf1115f9ac264649c56c4c44e1228a7907b3cc2420ddf1393cf5f2a7)
(k 8 5 14 0xa4c5c95cb43dbe44f89596c4444d123fcfb1d2b4779f23bcf95190365888bbc7fbdc3cab4f6a723610e8b2f8ef919311ff1d0758ec0493c265a11b4a5fa4f47ecae3ac107bc7440c498f3092e90989cf596f90731e59623a7960cb44ae12206cb9e893c6c1fe4f09968cb1fe1ee7f1e48b792129ea57378ec8d4e0f79a9fa1ccfd448b7cbd0b2df137c9134750796a2d5aa11177c827cac1795ba494994c6dfa27d232629593c8da5727848ef1fe779dc4f9de27e6e838881edfe771fe7d20e3a32c51c0488cac46e3a25b310734f85d3fcde121268ecac205063fc6dfa196f788b047b87ea167a0df1d0fa4962f2f1110e6a12e8fa1e6633d65be54e4ac3bc7424e168e8a388c1c4948785865c8cfa06f26e8f7bb2e3af95484cd16524f32f2462863af712598912fd09ec0e62287319a88f54c455ad3))
(br 112
(br 80
(k 7 5 11 0x12697c8c8d8db2504e9be471d24628c418819e526538b92727c4390739a4cde13e6d032ce50299c1d171911a8d86d2351628e47151158b92b8492b3de5a22c41d1d2ebdc39a8e323dd3eaf06f8c88b4f851c7418e3a32cbe8d918898f2cb08d65c8df22325d27c389130ff2b918811465f8ca362aa7)
(k 8 5 11 0x35cd4488f289937a5a9caf07d478ff2743fe468a9f4c151a1c4089d1f48ba2572183332671b4389d21442c443ebfd4611733282928892755e60c6dee9f08abfc1151287106ad92b1f2efa393d460e24a911969bc2575f9e8837ca2b170712551595c255e28c2fb2c7c9963dcf6650f23f884bdcf72b5387bbfc91cdc6b25e4988e9f64628e7d7f87f9ac21e467f9f4634909337837925161266f0c18b9b4609cc24a2d3eb92161173342c48e6685b2cf24cd4951883247091066f1463da2deeaf12b259964b457a062a27425cec3c8d6cb22a8b2f88b0be459847914f0f33d8186b8aa048a91535895c8dee653da9e328d))
(br 70
(br 136
(k 7 5 10 0xe69523283119418fb4a834ce4b7a07359bb041669e98a322b52b1f23e66afbb6845a8b332324266ac19b89f850e9a89287078abed2b6725a9a91b9191b216d344a0e0daa742c36a0e8b8cbdc999724cd039d853ce50327287658a74b63627e398878b984539b52b6985c9ee6f14f8d8afccd971725665a9e4620c9513f418894cc4487f2dc252aaf035c54d2214739bab42b62a4aa9df73d)
(k 8 5 14 0x93a2f070ad93a242bb27b5b041a49ec9d4613d2fb055b2d25e0baa10fb4dcba6d06f4a8fb4dc4a9bc9336b067b2903fcbea32baa1568f707bd06335d2163dc51a246b95d25831d0939894605faec8cba1b489388a31c44f445d0e625f568ad0a197d5ad348c1cda634eb64a4b9146470a34bd267140e472b11b9185126f312fc65833510e504608af9aa247fab5a61462bc53a54a31476b948731464265f5b9ab4c6092f093144e6a384c8e568388b32c7f8939a860a1230516b90daa7979ac4587d22d72870913e90e26ac141a8e322b483a54569222567125582a314e2b50e1962127f41abc2e4b7074a89ec9c99ab72307360bfd474115a08141972894a81a4cb35a9cad9e873112712b547357dc547b88b984896988ba8cad32e4628ccb838919159aa8c28e2e20420e4ec1103451027d8a9351472784cf5f6f9))
(br 80
(k 7 5 9 0x24d2f10ead0fb9595b3520e43cb4498ff4392afd2463f5099b8a9304892b50e4ac837bc7429cda25e2554e1f6875cc55fa2e47b9b49e86d5cc566a20e730735ca1c839faf78ea046992547484db5961c484cdd1622e85984fb0fe3ed16ad438ad0a92ea7ad3213231a615b3745c75eef9)
(k 8 5 13 0x48ca90fd57a241b4af1fa5d4485d28d0b110a89b43d9f5721177e91e6d2a50e26e1ee4648e6b4b46dee811824e93509d1ebe55a2247ea5a919235c96c38a7a1fb115c9ed2a2149ea04530da0a3152326d26efd05552aaf2a6b32d0aa3489fccd5f3d8889d2a5f28941bec51896abd2a28d5a304ad7e8fd14e43c644aca2106878c92314448def1980cd50218228c28e471980a744052b8aaa40612fa1546425eead15225ec1182fd569d43de561ef2330632818e896a2449845ab444aa4e23ec8b0e24dd12932324b5121377da155b33348ad25b2b099dbd5a25b6fbacd43ed12a93aa8c1ed1253898a255206d9b8e70b09fcd64a7b06d3aa2d5af788854bdc3e93a3d115a088abed0f4f13a40cf48b9359389d988fb54a25f2d3)))))))
(br 126
(br 82
(br 140
(br 151
(br 83
(k 7 5 11 0x649ec236366f10ad31422862b2b1432514293c5c36a3a1f54f10a52d1717808850df390ba9c88527b398b9b5437114b25729106624ad1d1298adc41b51642bdc558649b65739509290fa4f60d74a5aea46d758087d15d45b25820c92cc044b8a598592c13588d957010fac1278a5c5e734913a4b94b14352eef519288b2ac50a7c4ac7daebde5215f5269e8bcf422da6359f69a81)
(k 8 5 16 0x9b90d4313130847cc4a15cbdc1a6b97b8f71029fa59ac2e4c24dd132dab96091d1665913f6d2573950a4ca8a5634c1bda72ba3895d4459a85ee404a10b9ae8324f76da4b052626217480db419360d96da93a4a723244a6af2b2ca304f71491aa4e534bae984809021eea1406ca8514740869ae8812846977a031545d3c172812a22255701358a5832a2557010de698f6c124e304b212b2ece4daa149c5c958a917445c069607d21d268e27d1b0c2215028b035a7c37a2e975d14d40c05eec31ee13e979487ba04c98084388a90cbb4729654656f71293c92936a4d4325))
(br 123
(k 7 5 11 0x6f5cc6c085a5a2e26c301428f9bc76275d0949845ca05fe1bc0c26f5695ecb11e26240c74339b4deb90c1a68931266f5c9f69e544a2a6f5d13a52dfeb8a622844eb4eef4f0afa2a6e1b48eb4c49bfc4ded2989be9f291721a67d40d354e5dc4089f50ca64b2b)
(br 137
(k 8 5 12 0x2036f358285164b53947ddee3170c35096f60cec61a02525123fe7230d018a983471f625d164ec32e63471435dcbe2aea3172762ac933695ea7156578ab1726d42877bed2e25c98ae6ba8b34853972ff22e23c55bec27a9c9c92e8b329b47d91624c8b53abd1a0975cbfd87110ff4b87fd0d26257111454eddea730eae4dc9ba8c9ba4d3b2a62864a53aaede0b628527171512862e8f126438c10c149a86de4c565a8bfe971d)
(br 81
(k 8 5 14 0x2588d4f8972a245d24b97f95f0f74f07dd7e9b4b778fb3fc7fd3e3629e54657491f73d11d29ab94088ec96034b8b84ba7c60a5252e2e5f4964e27c27e971709f928234bf49094d26973d8bdbe6e18640d3f4f3fc9ba4a27c5253f277ddbe766b057b067617230692304b9aecad162e47d0b94f95e8b8b81534b8ec064a931124dc8da6f3d888ef0fb22e22257374692561a3c44916308b958d865faf8929833b4dc23d861f6ef608c34a5033da4892cac6991545cf55f47)
(br 158
(k 8 5 12 0x28432c2ce071ba7cdc1f58250c9c598419889f29d531867d2b58230453b0d43290afa2a5a0d353c0e361134f3ee762074f09f81957179bc4407b7fcec2ccff1b2965688a9fe368ba7929928369fdf63fc599fc5c8fb3f9ec558ff458fe8d03dab4fe9f8ba1c94925a98a6beeae7f894a046993a4b6a66d11e22d1b4929a2349f3694da4a9e9e53492b2ca7881d3e9b1b9b8b28cb9bb044f9b41b4fa1027d60d364e18481102c12e2a4949539fec924ec349452582fb9d8a8a3493bec69a075314d808ff40d2e2e6b)
(k 8 5 14 0x1aca10509bd26539647d14e284b94f8fa6d0b2165961729f143251f4508c1aeab4da3bcb29de13e3dc2b04a88a7cdd8230426f4f45d82ad284fe13e6b2acb35387b1729f49dde932911210a8ba7845ae455c5dfe1ec60cb53e22c459f434e6ead10160b0cb33f86088d969ac2e90a8b1177faac349014953a7b538a8a62b91653ed24598a72e5fe938a107d60ca66f5d045a527d60885a88378b69f50c5c50a024ec95271d08dca44987b5988d35cec4a6368ba78d32533714794c6e4a53d4d15a7f7d88d0893d8ad4587b599fc23c459bd72930ab15464d3e0227cab409ae2e87))))))
(br 125
(br 137
(k 8 5 12 0x4fc792737107796b0411ec342e4f011124f44dd164948b47a989c9733f6192d574af85cc444961928a48c39ec9e021873f116af27e6d9cb242a66515e891539fc049faa60d73f36845d4e0256a5c9faa65a224af112a3bbc30cfe4e68e1867f2734732cfe63111422867a32d5a49451ab48b93193b0c4491a25ca16189923450b0d1e30cff3f12e98bbc4067e2ad5242e4eaf3288dd1c51d1e57c9c4c4c9272a16193146cfe2a08b46bbd4f35)
(br 136
(k 8 5 11 0x113010cab906b3690a266daad2021531b27ea9cde62406ce9507713b30c828f1124de025c97e8e1736f1040f32b5ca635f35a8c3244292e795391b11f3732857a34870fe6584f9646b5384f9b44fa166e8b1de51436cb66f3b5683f92bb786d4b9e43793726ead538ad276c322a8b3f8691dc4ee5622e2f5f0c29c9b4d68d06b459371175326e6d4bcb52a14e8f13542a2b5f26446845d4c8d4a88d40aac4a82565b179cabd133d)
(br 133
(k 6 5 9 0x15b251494b9fc4a66244a7ca1a6e34d1e34e96870ee4ad496092524a9ac9e0224e9f09f93ca444d348aaa609fa5ab66e574658d67726aad27232c6b3b95a6d93d666295)
(br 139
(k 7 5 9 0x1e43ca2c196b32505f2bd133d07921c3ca8e8b5cdc4519722567a29c45a8c94893cb42d9872920a5692c1043a2cfe21d1a6188730c3183c895b696c43a2cfe9f9ea84929159a88915e9a99423c329b572870f21e51232a56b2305494e440993251422853e53c9d61cd6964d427e4f930a357a6a4d5932510a4e4ca306a62153e8b0a74589f61a867b01)
(k 8 5 11 0x13553453cb6948c113e1b586a1a6a541942553f4f0a4a069aef3594d324989a68ea311a09f98a34a14a89ed1ca4955465342927fa6a54af8c9a4a8d822aca357c9c9a8f2173354684acd6e221c53a7cb88f2c3508a3c9c93a8f156092526e2f7279fcf4a49379ea4b5910a96d360208943cfc47946c327e9ea7c9388910e6d42d366211a21cdab90a75ca7c3684591b495c8b90af1166fa793f494ab049386b2b22a4cf5b2b2ad2e69f3110e53d8614ca74fa86531b)))))
(br 155
(br 146
(k 7 5 12 0x4ac7cab40fe478309e53f0b14f1b98847c2ce110b15b1d98da572d311b12654c2dc2164518a332aa602c925e1bd2f46c386570b4a897a373156aac29d0a2c35f2c3531564ca1c698d34c8d33cd2c2b6972f7c86d0f28b2b53e2b63611f4b11ef71ef5f13e97953439297bab40c25b27dee97cae161fc49ae4988caad0973e65227d4f989e4808f969cbc2626156901a7bde3aa1)
(br 139
(k 7 5 12 0x25e1f9b4ab07f146c9608596534bb0ab41765eb9126af8a8916a724e5e17c16cfead4f888912ad6492f55cf460a3694a7206194d3c5bc4995765a5c74f21fc94ce49a9852aa10de117115693f22295222ad5588f1667f27e9a9f26114e10e9fd466a852c697a7e4f6ba7cce5431308dcbe7a2a35b42e6a42c44acc9aa3a9c84fa9d0a8b5093d11d27b2f179948e9392373d97a9d5701)
(k 8 5 12 0x5241a6ad4fa3b310c24a898a57352ca95c75431313d3e95334d2a42c2f844df39137aad1225c69cc55a126afc2c44d3156a571d50893cc498c743ca624c55a4749a95b3111e4bdf33d50c4eba990c145949292ad2033d11d3eb4c23a875987ba1516a18d845c049eab6234f29e1970316d27213ed3b7dae7b2b888d326a69a7c9a8ab11a6b22e924c456931698a1b6d250b2f2222ce063248523ab334e934f8d8cb1fc9893132844b84a19ea36156b6d25399593d16645cac3c916abaecbe26a7)))
(br 150
(k 8 5 13 0x29688cac49e2252e2f130a138460947352b71b14259c769625e93853d2d431b778ff5648bab4e125e15b6f25f5b9aa862749142524a1709278d89fa543054e51c60a9d2a97888526534f49c4ac45de49d1725e88a242267e70aac0fe53c452a97272baaca45dc2a189cf48884391d89a8455a26891a69514b8e91b69d3d321134d277132931d2223fe27390ef95a3a3fe26971f3275391b42c85d349f8694f9571123629ca7bde3a89a85873108b539493e9124fe260fa75548a70f73f9389307f53acc47b0c4fe6b3912632e9e4751b538951e587275082f24e44d3d97b0c8d91b4f65e32e4ea75592f25f131354f51d9783f93585ac27513585a864ec34bc046990b24f53568977c90b8090b29221c32e2697549f5c21647b89f22652e2e3de570b36889c2c89cbe92e104f9ef315683c8b33fd2c2acf3278bbe54325)
(br 105
(br 146
(k 7 5 10 0x29e4fc4750f4f8da162b65f3125642e6a13f1b165a7c5e7a7b96f2150b2524f5f31597a841c32b0a1b78a164cbe2a0f25cb8464ada256a713e9397a862e4e49cab2952a22bb5998ab45265f2b85d7c3bd4f23653cf614f4f29ae497ac622c7f1e43c8d65185ab66223699236790873288f85ae5c215645d0b4597c9488b3c91742d0e531fd434b)
(br 152
(k 7 5 12 0x3dc8925e1472b4bc97b0cb64bd0f150fe4e90f1b087a79ee29c2d8f622d46439942ef7b979ef2b5c89796d5b1d0afa392b04a6ef2b4ad765f0b2a654cd62654628c28e56651eea125e2da16ad8e97b27b2b1263fd2f4a89fcacd60d72f6196c187594ac2e2b5f0c35652f25e3febe4525e870b9a55870b8a90b186510ef5c94f29e95226fa2269b598d94f0ca14d0e5ee56b92b63b4b)
(k 8 5 12 0x45c8ba17294449ca224bc9cd2d4210b70ce42a256a2cdb290f750aa31db488db0cbaa8cf72365362b4b1358aa235fb0ae48a9390b79ad5a5cc748bd7e5e1571709aa355a165a7ab5358da2ac9a5d2433a9630c64cfc57cc397ce62a32c49ae49929e224549f5bd2f0de1865f3fd2c8a87f13a819c89ca842853f4bb6d7e2f3d2564451d23b2f0aecbe528888ad2ec32b5c856cbca78a79a8a729f29a5c6c4587d43c569223497c54538fa5e48d0f699b4c6e7aef)))
(k 8 5 12 0x8aa2e978ef06baba9c53a249caf693c5c112a330ed7159ecac19442cf45393f35c565e27a7993c0430cf92a69f9ae2e404a79c26b2de42a2a4569e672164b8a4c2cd75197947251179585394645d1329f292271545b0443893c5477cd626a1a48c329315186a88c3b68ad30e921ad4f17182ef1274d42266b795387d3dc3ea9d86187358bc4e7a45d4f22e524a4b053f8ac9c3069e4fe4e14e30d1e650ca56e16898bcd60215342ebaa488754b848ba7e46c9fd855230d0b9ac041bd16093378fa8b2162cc8b7c976264542a91745516f943a864b4b))))))
(br 74
(br 85
(br 136
(k 7 5 11 0x653844dc95acd322344b9a4958879fd1c57c2df64b4a0cfd87311557d93fa092d504be2a73104fcfeaa50e62458e7354c89fa4f134ac89a7f2d13e5167f3722a54ca094727ea70928254e86699fd543993f8a90b27e861b44f9332796cc4ea24e49c9784cfc8d9f7151f629d3da192796cc51aad)
(br 112
(k 7 5 12 0x59c3b8caa122a1bc9393c2c5089fc54cf1b05d5085f15e85d9e4e1432f25f4d8dc0450867b98892965252e5cd5744cc48d917157f844932ff05d266023397e7f131139f9159ec94112ff0be265ff3f89884a261624aa98dcac97880b0e3642c858858d9b4174da1266d4594f1550b4c9aa562349f5089f928958b350cbe265252b12798a6450c2495c961642480a7cadcfe3737)
(k 8 5 13 0x49437cf6822273d8aa12a11023ed09508a915a9f186d313e85836a85a7710d3a195269988892124494712cff2fab43b829dfe6798a86828d084acd42112b31433f8092f26f271124be6f131531b0c1d76aa22cd2278d35792b1426f4fc2e6220c7f99c9ea7c4f91342d434586f3fce6ad1ec8b87fc4e622634b45a244acad2f89ec4c53c6dde1422ecf445ebb5b2163295d3acc44597c22e2e8489ca2684cbc5e4b0ba5537ace829925a4251a52485a2a1967559ab68212e25e4a7940849d663ec699de2a5509f9ba4e1d52759c254225e7f99cad2173715afb1ac42e569f12f56879938a98d897b4c3ca569f85a644dcff4f92e284ee42c8588b8a9ff4356a366329)))
(br 125
(k 8 5 11 0x84a8427e9750ae484836a84a9988ee1433d14254cc477a0a3428f2bb7892c567e0fe609045c9531b1525354715a7ca4a783497e7e4fd825388ad3d3f54c44284ba12e819a8b988883102a308d5ccd42344bc24be11b152a82e9ad0b5cc45124c425b310aa4f652c137a3442d6faa896cec8d915989d6b226f3b9ec455a9f0444f6ad2a67e2bc22516ad10ea9045938a91521ee4f2914233953358d8a94dcc311341899132a623819881be4f55051c4e8e450ba37cdd0b262508a7a4f638d92b13e46cf62e85ca40af3f5191314f3709f2367b6f39c458299)
(br 105
(k 8 5 13 0x44a4c37c6c8dcac50837d14398bf09608a746e620a7a491557cad03350a3142af95935494399499a94398a355b290b23b8c19593b42c7fd0d1b053a166d50884a8d832b07b8a94317260c5e56819a8774945c8a3608ee3a90b10ba0d25032b94b0c42515af849c5e922343db0d1b9891708139c5427e621175f5262ec15384ad023d12b40a5e24d1aa11299892f9589392c2c8a9014acac88ad1e5680da5862864b1b2563c89791b155085f24d47175c86d224126659bd731557b8442d5e22c1b6161130b458acc2c47c6cf7315684f13f0108093e8f1b06f8da9d8299)
(k 7 5 11 0x3a92f389250ea4ace30912b84c44dead089b051a17434aa622c30c14c4849418986598b0d1a24f3121628ca0a2e859ce960a38d8bd0b93b04378673e9273aa5220e6ab34c86f42c8ba17291de4ad1b22c22e570b37d048d88d42e1253e6245d0b94822cde6511642d272ba0b044992e17c4b9bd721bc8da1c10f3537cbc369320de9395c2d66e10cb1272b5ca7e6ea1))))
(br 86
(br 100
(br 146
(k 6 5 9 0x16639a2c1fce69707ca1cfa12e5916f42ccaf98484b9cc3aa8c0caf939a1ec2a107940c4390aa35992f1cd2e2149750d44a7853e2a7519a6a2cd523e40ae877cdb54341)
(br 138
(k 6 5 9 0x29e233d18105f2adb51613d2c9ed4ea308d1c51615246cbc1a51aa353c645382347b579c41c51a47a9d461169f9c50efb1f615544c9cff27e46d3f978ce8313)
(k 8 5 12 0x84859a2ce21f48d0c1308e245b0dc440c81d96a245d2960d243e62211360cac9fc9c7c95311a09272563ed74ae90eb38c91b49c4588b2a532b30a34bc6f458518e6594389bae2464e24546b068a650a989a520e2a99691108759aa68a2571b514a891760cb6921f34129e3e6132d2562a66e7b83ed0ea989c46aa7524e4dd13a092b9e88baac7b8ca1450503282898d94f2368bd144bc24a28991be6eb311153a761ef6145e8a3dc285833d84da49d949a293d84d6e5645c2266e5047b51854c6c44c5d0f3f7d8fb1f761524388572262e7d93d84a349fa1c265ee0df4110f1744acc43897398fb28696d051211317166398aa9551341978fb113439faac5052b3993f4b8a3bbd3fa5a2e2735)))
(br 85
(br 124
(k 7 5 10 0x14f274c48490b98c949f88b28893c544965f0b0a79392797845d667f139a84551393dacde24f310579fc4e23411172888ba14d24948710a8b38850c9451c9c97c2c2265f139a885a5ca08a32364e22c45a1ccb351319a91313e73aa9d453a2e858891323a8522644e3b551599888989cd4132289e6620f784cc4e221cf750c94df37)
(k 8 5 14 0x1463fd3f44a33412b65766e112472866153cc44fd2511621dfe44cde1bd253cd24a4a260ef49519868252434c87929447faba112a324a1ccde879ad054242c7f95b2af3737d044dcc24fe872598838a8c858da790973c8a089f7dcc4a225ce213b3550a1c1dcc24b4e28b949d40a60de5742e9675a48751431d36842e829f92e1ff3139a2c369417f84f4e6ef282ff1bc37941a187124f313993e6a8989839cd49fc9459912a12169b87b2267328a5b317ba642927b188452583892e524c4711159893121e3b497f9132271706189a929888ad0444cc36111b228a7a0cc5ff752b616e2a9885f50cf66a8d1312643ee6e2cc98bfc658ff44cfe264fd317b9044568242915469314fcf74ccf66a45453844cfea2851f69b9ee42c85c4d2e7501d5124f899317ba64db11))
(k 8 5 12 0xcb4dd092623c93751b4c9886f4d582509352de9fc95a610ea10a39a9151433592b4c389421ad4637bee52750d235896cc42fa5a45c9acf5966b1a69691260bdcde46c7123b2d0e32b097428a908b43d062b197fa34b592785842bdc43cd542f910a4f5194b88528c4de16f76989b9ac4c50a4ed37085cdcda873ad644de7629c60cdd1b3d7dc44445f23e5113a854e17251950e22c73898f912b9b8a0cc4f992d2c21d2e4c41ef319bc74da2264bd1385a5df2650899d52e46d0b9b88b3dc4ba1e6ab350844c4c88832d2e162be26b69cc9fa16970ea888ef12e889b43bc65a592f35439edf60973ad243a8a18ea226d1119f885c442894f3507b9a84debb594d6172598bdda699)))
(br 70
(br 140
(k 8 5 11 0x17219cc9256f744a05311123ee761cc3dd3eaf13e9d8faa340b048e91d14254d040a31d5c952c3988810a349e12c9608a8c74548a9a0cc451820506a364b068a650815381071153ae45c9b4a917254d1662102ab32453ae52e851123e95e4ec55cbc20cab44c6c89abd5221c43cc4538874f9f542152508c329657d765e102a1519345190e2a454cbca34f9f65229c438505f68151a842a4af32883146af60d1428c8b5786553889a09a59315)
(br 92
(k 6 5 9 0x852626511d455424bd4e45c7ba84af11644a9e560a7339b47710e0f71d4e86b539941448b1166b4e86b53cad86d31121139a99586fb)
(br 80
(k 8 5 14 0x1871d067518ee49d1d449f446d467ba261ee772fa3a84849c40aacaa8926cd47ca1413512898d38e8a307761becfb152368e91b4550e30455c6c2a453a063a0e68184884cd582325398aa8e5624e96c247c9828725a24f0951dcc84982305472b25a3065642d0e7715e558f94d4a3538408faaf26a54cdc4caae8226b2d15eab84a2627550cb548c33286d7f88999434dff759a93726f130af4589aa25071b128891fe0bf35116f932912ab4393526ac10e27dc543989915735455fe890c39a9151533528e5398c9649845682a90ce778be69cd5fe6551cc45193119e3621c28d02898b8fb1fe408daab296939f677898812631b262ae9317cc4c338ff276fb89836adf13057aac55dbe26730b639893205472784cd4ca0da0daab89cc50a1f664c4c3ea7232626386624c43ea05f6a30831f68955a1e2b3d)
(k 6 5 13 0x939357f89312735222af608a714744e22fb548c926b3b0ef69845d069f7da0422ac1222997d88b8fb89a4e9c9941ed4e5062609de053940a8aa37dc5592af1fe26b1314589d0c5466b1740aae7a89))))
(br 66
(br 80
(k 8 5 13 0x3dcc3016e62f7378510f7299674195aac9e92530d6628d0b24afb5c92f1667bc643dd529f029e5e6f3bd664ae2aab8ea041b6624c498837cde3a3687ba164fe6f1d0ffa1947319aa25562162e8f26f26a4d66225e6f3de3a097caeba6f85cdd669907b9bd651eea91fe2e85d3dcdf354492b22a2054f43ae44082ea373544842e3af736aada627cb91257b85d079939bd12ab9bb842031b8a88aa249a9254046d8a89ad0512e1558812364bdee24a5d859f566c909f3255222c1128b37c2c494fac95986f1378ebbc1c29cd06275524f251de4bcde27c20927a09be17314f556f9)
(k 8 5 12 0x7b8aa891124f4550f79e9f42aa2602b3071929317da325988b8773266a2cd021a4cb0107dc4d259a9f2710a71454398897d048991322ec9a88a347513459a6021bd3d7ca25569d25644825e446af557ba2e89a08e126a4be2a42d67016481dd0e29c8f21cce6d225f61122cc897baac30ca38d861aadef1111e24d66c98caa412e95b4c28df7354089fcac236a33d96629d2f1914e0be5751bee2229e4c65f3512b6183ec048e91161cc453d0f253ca8c37897cc52b61a9dc2b9))
(br 146
(k 7 5 11 0x2a4558ab54a8453ce22a48eaad43290538af3bb4ca0aa4288f727b4329ccb35808a91f73538a642855611d95a855207ba863b191421431d54aad661c43cbeca11452e81fcbab38ec652e810818492f0ba7b2ac8594230cfaa94bb2429f614094f0ca2aca5c5da76138841946af22e20c875050b2988f21c859166f32b0c44d1d7b8af0e2a323a659caad42f9)
(br 154
(k 8 5 15 0x23624e25dff4189aac23624e25dff4189aadc26524e27ee10ab709962656d278bb2440d327d9431fe5512753953550549ff13475c26521244e865155cc444c8b9179ed0d061a44ccb4c93b8c92ccaa053c4eaafb25e25ca789cb4e210e69b8459a648e8de17682ab0fb5789786f89d4cfb22727559448b86d30626c9141698a70f6af64955122632f1f664a8d0b14e2135b12784cfd5629c978892be6225d419faac579419fbed32089559f72764c4c648a955855952c99f851b258317186538af699092622175349f2e8955c74cb010979951b27f1770ae424c8127e7c97626204499f67751861a8e0622c89a82212f78ea4c4489fc4d16ab12e55a1c49d1d98be4187139fa12c93283ed563dd87311822ac47b0e62651821824c6571325e1253d2b26225e264161d54eaa1)
(k 7 5 12 0x324fa2cdc4808c34ec3790620d12a7282ab8ca0498be4618518de997d84650289558a35349fc0593270b9699930309714417d4e3855e998097223251a4ec12c9013242255664cbd524c5f2404a9050a5b1354b84227395087b8c939466fac914e4053270840da655c04da4c4559326f1329354c76aa65109968f754821d86a99889702ea3b131c2654baa447502226e12264ccc51d54d560275))))))))
(br 86
(br 138
(br 100
(br 69
(k 8 5 14 0x952434929621425b5d88a56162234148451a85a72509dbfc2850b414bda629488a56162851b311fe9294f19141859fe42d57130ff8c81f2851792919494773583fc4442e232507f859ff314a824a5d85abcff89e1c958ff908a34868a06b69a8e621ec8d5394506f60c241bd121ec2ca367afb0b2978f623d2f858189651b314a898d953f14255c642e9353186f5794197c2c398774ad428d898d4254de7f84a9bc4a9fca7c46564c490bec90e2453cde15489484fe1bca33027fc2cacf6614af2524a6ba50d6598929465319dbfc5294627b1128ede0e26f0f652e5aa3a7929253099fcac989112f639cc4bf174683f8fb90d0df224a5d0496091e1c62e958586329624b4b2eabc46bfc3e66a50d0946cfe262172546469aca7c846c2626a10d353a26c12ae3fe97312620ab19999c65f6d)
(br 83
(k 7 5 10 0x96825849ace28d025ac52a1f66f4781ccdefb4485886f1fdf6630be6b46b4c17cd34b8f934ce6ab0889f269968e249c2c65a8d9fd1e0c67f0fb31a8d124ec2c8239669f250fb949c42f8e33524a494fe4bc7f26c9d2a4f451a242aa36b11c48885f848b1a19851a7b)
(br 55
(k 7 5 10 0x46d3c469123f9648bbe4698a9388a0a3e4a25d31263250894b9c4d72f02fabca14493326692b4d2e4f4650a9979ad1f2123244834c65568710e44836cbd57130a94f63642c0bf3139a3c26a736982eced254b9ec42e624b9522933b3facc8246c5587f4b4d344cc4e20eb330eb2f1cc9d9ec388714b92720f3b3facd8295)
(k 8 5 13 0x959c40bf2b13d44e572d518979cc3dd0d2e8d06b1eda62c51346a3c1c5564b92744d1e25e8923c5586b448ab4391f318b8ab12f465562467f52a1c9587b9388597a5c07f3ac84484ea3dcbda68f9294c3691e4694615e7199846c2446d6e7a15f0b45e92234468e333242162a514a8d2fcf44b8a31ada6142b310a2951aa323e2f498388d2168f15e7109aa34e3098c88d8988d9595051169a8c1ee8e2427b97a122536d9fa5c42c909d5a63da3e4a611312a421c8d54c4c5482ba34e60eed33da55fe12a44e32ff5587c9c42bc4c3e4e689a355e22e8490e8d135848a94ce360ea99c6d093098c4a895039c8617253a8952951a2628d2633d2172112785c94c6d313f9083e521319cc30830995627f9281fe7b1121669082234e6b14a9ed1efb))))
(br 85
(br 70
(k 8 5 11 0x2c4589ec7791117562971d23bd1217d6215d1313e5f509cc85a44448734a4f6244899337f9ce8645e3604b43ccc579f8359dea305777ac5131bbec858e2254d38489aa46752d87f91c7fa247495f3fd2a5f0ff2f88912a5fa189f17e2ed33982fc24424e25705f58c2cf613e69dbc3fc4a4d48591938dbe663fc735062e5f359843e469884a36ff2f9f271358853da9c4a87b2b93e1ecbe0fb94a54398a37dc5c9e9d242df711b685117c7f82b90b8e945de2f92d899cd420aeef17c3a4be7348873094a56868c9f629e26ff1fe9f8738997ce28b)
(br 69
(k 7 5 13 0x6504fcace9b4b4c95a7e92855245d29ecb47da7a42e4b410a321713a08a0bbe2215d0b2567f94709f51c9622d310b92851d541ce8628ca5de2cd0b8989544c6b413090b27c96890d552d99ca4e2751118590b7d8ef51be421cda10eef11990a9cf644453946d38e9137c89505d30cbc909119684465a5dae895095abd0c25623477dbbe1646d132270b0a38e89585b4c1de770ef1385c6436a5)
(br 72
(k 7 5 9 0x11b2629e8b5a553d92cb44c6ce4fe4b410de429339791711192cb421df7193d810efb778df2d85a943d88748cff8c8849ec594a687778ef85ac49a8de4d6463be822d610f0b52c949792f37946ef96821dde9494e7ef9)
(br 82
(k 6 5 10 0x42c4be16d346416d461f6a34490e5115577a364cda62aa1b6362548996bbcd3ac8f946c36cb48eb4e7b110fb15b7dbbeaa25c8ba25a721085c6d0ea1)
(br 124
(k 6 5 9 0xb1252711235894f13e9ac8ce248c7528d42870efa0941146a13aa241a4e22227113ea12229725e509bd0e27afb44cb444d461ad0a10a424694b94ce214628e830912e1ed4643beddf3f)
(k 8 5 11 0xc309242a0a543bdf63eca33881de592a9cd42871412a890931a09250a34c9094689d053110a3bd0ea13ac74a08a725b2b25c7da1c4fd2d4a89f27efb4b50f25388d31a7410e236a7a34d2d9597d121f65115510eef7dcfc28733242a7448e942b4c4b9121952a5f34874a141c50a870ef368ef749333ec99a4ad390a5c242fb389a621442b4e4a1f642d1ddea30730e74177871378ef48c46e166930a54eb1109f92836c2477becea1a43a9941d4caa0d0c3bc25cfd2efb0e61c496a4e495df29539ed2a4644bbbc25ddf3f1093884350890c452e53438ff24f411fe3d92afb09f3690b24a85c5d2b1b034cfcda1ad1142cc253b4d0ab1))))))
(br 88
(br 105
(k 7 5 13 0x294ff0fb1c4b28d01acba7f4a8429c47f46a9c9f9657f8a146492863388929f66348cff508fb53cffaa87b4bd233fe337b3689d8f63d4aa7c41df61de29bec979ac5e27ca710a6b1f61cc95082359b64a7b388fb1f6a19fc3a85320e61929ee423ec7d85294e5b47131494f69f4be1697)
(k 8 5 12 0x7cbbcaa9c4f6a70f64ccc33f01d6567ba1c242767b5394d84c644fd223e493a5f0b3d838be424b0b3d9d47c94e121ec1fcff3d9c54f2d0493a87b5391b0fb0b03d8ce93092361471b2ca9453a5243bfe3222e56c7786cfaa31461fc5f3d87b38a9e468d0fa16d662ba7fd061204ba1d66530a316d0e7d9686149d1910e4252e3e493c24feb32364691b234873ea8e46a10e225484c2c2cc8493895859598383fa54f9849cd1e29c90c9c3fa4243bbc4f9de27c95282ef2ec2d2e14e3a8979fa36590e64b87153a542b8e253be51a23246bfc4850a9f6584b4a698d1e4fc9c539250fac1aec6425d8224491d7c4790f33b8bbc14f3d2129fc964e24e91cf4194873f0e243ccddef909193348c438cccaef9fc8546fb))
(br 82
(br 105
(k 8 5 10 0x22c1f6330b0f626b1945b0422e3a30422622594685b11e45c2c233334b8658b26f45b065e6b041e3a7d609112b67d8fb4947d8d73d8896cb20d64ad3d88a2c9e83596e62fb9aa8c85a0e0a43acb43ed0b30a365240c27cfe235594b4de1ec83a35165b11a57d161ec1bcb9ac9952d36c2e629508b96d1247442cfa6347919224f62243a9173d9847d5186b3ec28f43929ec9e92b29e3a7d4b8fb1f67d2232509e3ecd21f5434b87b4a99441e8719284fe50c5081f69a518c97457d4795907a18a14667645d0742d1da5850d7c9f1431d9986d1721)
(br 125
(k 8 5 13 0x30460a34609311de4fb06164b43f87f20c444fd2ec12da5411b1b226221239fa5d228718224f3f48cca30633210870867b778369ec8d53831a8442a344bcb43d90ac14f82248d8ca166f1ed5ecb0af858a19087f0fef92341651a7c9bc60a429f3589112d8897b32c2c4a6620966188a352a48477a44a109f42e22489b4245314a47fc451a444a14fccd0e3e47ca5a8d142468a1850be535a397617130b64b45d167889961627a1bcb3111962be173146a547f95988837d3d221fc37ccd428713f144cb464ca0de5d2163fbe5432119a2c4782aa3e42254873d848c9c4790eef7c89f25b350914d65b192667c8f6ef4b87d0fa631ec9483f4b52a899ad1aa3)
(k 8 5 12 0x8595f25041e925d858a4c2e4b130859fd660967f1966f117859318e96d16871de4bc43bbc4be166b65877a1c438778ff0b3d8cb37a464a2234d53821ca28d13343bbc2349257ca4bbd2f99c2c4a86c10f337788725f131de16a145a5c898a3abcb629cf645c7d5189090ef9081994f6a713f8892d77c952e227353bc778feb350c8c125161ae9a29c28a2d2215d4588b4381be9e6b10335a9e9a912c8a30d63da9c6093385a2e6a14e92a443d89acec3ea8e66c110e21e421fe6b4a5821840a26b9ab04999b4668b4b8449bcb3095bbd252261612589c2c360dc9a8b10b5987f13f0b45a1d4319)))
(br 70
(k 8 5 12 0x464958858c9848c919389f49a888dbd2a15c57dbc7d1fe9ad2ce2fb14125a953786922e6f21df6464873187d12726335a59359ebec27b359dc64d6cb135848309fc3fd2b0765d0be45e627dcd4859f741309cd2a222710ae4ce232b26a4a86338bed4646c8884d4ea7f29f1b8496dd2d30d3748711d2a11d2d32e8a110e698d32772f94db5fe3a4145424d119608c26b0a2309f25f1c66a34c25cd330cf422e5f69ba6228b)
(k 8 5 13 0x116f91193f8f92667cb2d5e1d48c975172112d42e22952564fe4a32c32e671109fc94ba304aacfdf23d0f624f55608f91fe8745945f64947fcc4196949d63a7cb04859464aa7a4ac8b74c447d898bee7e4cc7d5192a3e6964965e7196a32971124388748c3e838cfd160ff4f42c7d26a8b43bedf2a10a0a3c858e996a2ca20fb1d33539a3d4228c99c8450ba42152195851a1662698e81fe4b410a6cac989c66611f2b45e4aa308b53ba622d3))))))
(br 142
(br 85
(br 136
(k 8 5 14 0x939a61df2339c8498c2c99a7e29c3fe2699132753984fe42554664e892de27ce68712d26f4d8592753842d2b32cd30929c85a643a612892386d4850b10b1df372c90b369374ac99d0e427969a5c998d39f92b4cc85cc44ada73fae92b2249287596cc4f9398a714da1c2c1d5d24726ea18e927f2195b4d2e8b13e16f529fef78c83a8a53096445a9c3788b39921539449089f93d0caa2370b12b48e4222e36a7778939334fdef251de2c69aa7020a2c939cd3f3769a141ad090a5214d63da9c3d84b4b93f1379fd0cc28b2c8429849e8c66a4f429e473144df28d)
(k 8 5 13 0xb1538b19688dd04430979692390a9dde2c442d749690b4913f11687a0cd51aff032ba53225c27e8b286979aba4ea1feef2a2974d41e4aa55415ddee932a644bd2e0b337c2c91b4e563fc3cd253512b50d4d39d55de75908ef2ab2721c3bd6612339cd5129950927242ff0751dc92a327f9191d52591d0da60ba75247253da5c25dde8758895d245087fac6872309758d1456e7a112aa86b9fcddd228c48ce68950cd51b0924e15b90cd66e48c93a864a2362e3de26f9))
(br 105
(br 82
(k 7 5 11 0x28c35a348591a9b996972429ba3c8ca6257d6f9e9bc8d91912135caea21031dcf676a710b13b3ccf4c64c4f69906d4f94657d37999450359b4f3339e89aa7c992769ba7e8f7bc9492aba26f3d1ef5d99a4206b369e496c852e1fea32669fbdd0a8b)
(k 8 5 12 0x284970dec19aa3460860bde6a28c484dec10f72f92f23aa84ba864a750c146826ec14584685d9bb06576f1351eede4bd6ceae912b3a822e66a3266f7429963a4f75381d27346cd499a142df09749d66e117334f43c9234fceaf792c443e8ba16cf642891a354e11136a153e01f8414294e4a13736a432b53c442163d9b4a194321328979ed0b0f695a86613ac252eb10f74de4a22c07bad9e6922848f22eab21838b120e9ec842c496c84eb490c63bc8598cca9a842d622e9b64aa14b95b116909945392e3dc8c22cea4843dc8c7bab658d149b07748a19ec8b246484979f9fc58895c1d3f9ea62cb13d4ae4698a9c369074fe7a4cd3b4fdef250e92424add32d4b9252569e93f9aba447a5b3136cde2299))
(br 80
(k 8 5 13 0x2fcd445e6ef912e495f2908919039abe50ecb1662166520e20f4b7cb2ce62b685913659d444d162567fccdde859952e1353de26f90ef59921328e916643994de42c7b9b47bcae4a10eb311b9f90b4ba2cad9f2739ac266e40c9290f0912eb391a647486d0ef32be64a3bc32df3250b325c36a4b2706177996122ce164b1f215593a164b3acb6b2464cb7f8350977785724a393faccac87785f9998c8c8ef81a1cfaa391ac4428429fcb61334fa14976581fcf789cdd16a5)
(k 8 5 13 0x44440e63351033dcc24460e32d82850877fac49b996534cb5391306f3bccc9b93d1ef5d4d6666145a942c6061f4b626458874954749848aa73d8549842fa267791b998c10beb17b9f4a751c8c264f60f6998387b49533226a77c865a652524e2949d9e5dea719733888ada4a485964c8af925ad9ed627f0a71f4f68d84891a4a450a322e2285060a8e664953344e86a522299a1229c3054f2712332c2484ace86b18c9191f21968b8892b28c4add31105fa485faa92f26ae946b061275044a9309063458ef18cf61ec77a2ccae9908a93e456d33749d66242c959961df0b45c84b79feae93f42e63130f611b3345ba622990f6858859ed322427cd54858f6990f23da9ccab11322267924232e262171398a648983cc4d16a72333388a965a97))))
(br 124
(br 85
(k 8 5 12 0x1210fb99c440fe7f1324248cc997a2e4fe2609f3309f90a276f88d0c39889c8497c254eef0de4f9410a2654581e6869bc45322a66f12d77c45220fb3d879a0c852d09f99cdc848a596a672f4b8a1b243be8665504131aa9bccb33428ef1de3dc4b9ce5e77a5c2c58890c44a53c90913e27cd70b1de4f9e52e1de731175094a550d73f1171630b2aa750a0a26b10928311b7a167b089bbe227312d528f208a73899bd2327)
(br 100
(k 7 5 11 0xd6872623e8a0a167d96a12970ea428873893b10947bee4e27e8754a8c2cf5f9382c51e25cde7f8392311f2703fa3ce75b8492713b4f8189687f2743fac4799387d1fce68f0fa3c9271632da48589de862972f35a5e167b0ef426260413a8209d65b41088bbe867b85815626ef0ef3d91e50c2c4794e08fa1c2cf7091de1bc2db11a19ee172d11e53ccce644c89bbc35c2c88ccd0a8b)
(br 125
(k 8 5 13 0xb74722e44d09a398d1e44449e8f0912f3377a8c8b88394325b4b39a3e1625d3b425de2972d2124f14e52d1e13a8f859431ce1347939ec778fe141379f4e61bc7f5386f121889550eb3350e12ef0ff3f4b823d632d117a1c8442c77cf65a41e422867f9fa5c9a839c2c3c9be5b4b0de42d62217653cc9cf61ec6326aaf113297212be166f2da485132bbbc44d1e2870977a5d16990509f55207bacc5d3785827cdd3f8484b6b34104f889074b9ee4299884a5c8489e1466a7b9386f043c2e6a13228c84df6d11622ca3411272788bd2c26c9cde7b2a86f2173520e53ccc1e4f72742a7c518f24fc7793da19e52e1e43ca9d0a3bd0b13777a0e1ec39029ac68e7f26e9f296ef85a5e5a41c4393e27cd63bc9145c2e662449f84fc2cacc1e5ab11079fa5a48a8e4ea5)
(k 8 5 13 0x32c28cb39dc442ccfe27c3ca94d64849f54c1ca090e1dc51e13119094197890c453e424114fe91212079a1c24ba22343264ea7b588a9c841e643112621e6424bd22cb12227d623c8779e43c8793fa44a3ac6ba0d74b1df532c8b12db11a19ed4b0b1662d89f9de532949f6593f41d03424f72311e40c770ef3c90910e3ccb6169704b616ef4bb2c859070ba21c2d2e42c3de16439ba2cca49c5ae5b0b08bcb6dacb0859565a8ba09133bccb2aa0feb311f5596c2c8b8479761623c8188723e164b0e66f6d5883f9039e9176d4f89f153969de97091858ef25b0b43893cb45b3facc0ef4385899d4d179ba2d4aa1))))
(br 136
(br 85
(k 8 5 12 0x25499c8469c9c4cd0a12a5d213374b90b59d3d489ac918993d89985bdc919662b3274f4f73dd3c5390ba69375985068695d3642082438874894d48cf61232339d744c93d5665691a6e979692d0a553da49696625a9536d364eef2562b32b998d30d64ad664e2547ba144aa432725a939b4939350f3274bc269a26e28da72729e42e5a4b496a564f5926ef79892d4ccafbde469f113a3825e13214f81b4af132129ea7ea73f)
(br 100
(k 8 5 11 0x12e4c847a950b3d10b52852c2d1e06b3adb53b42d2f2112d9e8972965614b2ba3895121afa5e16b30a92952a4fd0a24eb14790ea3057ddf0b9092127a90a96ba398a52173342895a5b412265dc95bbe430b4ba2c8589521697a1895a161cdf695b794f097af88b5d2162134377a560625c4ba8c424dea1a564e27e4febf2b13f48c4ba7e91bbd2a3bc086ef27a94f32d9e88b2cca6cacb7cec4b96695d1c95c9c4f657070fba9cfe427b)
(br 105
(k 8 5 12 0x1fc1eeba42a8ca1953968851fc859ec3d8ea794b4da48c91cb44aebeef2a73fae93341d3f90a5c28d0a484fe1fca32562ba909fdf61fcd6975895f0fe8b2bc3093b7ba3e1623c85947271462ba9fa5d632d037a15162869f9851ef70c2968a1a5cf3213da948586f4b8a725cfe1b40fe48bed2eb10a0a3e4e998a59fc84c6216f715f23095c2d1f0712b9095f58a5ce61b495a664ce7f2120e85bdd1607f42cdab10fe42d1ef724e54e7f213da64a28a34f65a9087f21499a8c4ccf291cf5219b885099859ec99a8c9987947c864e4c52113757e630b0999854a8b24648c8194db7d0e767b7b8b1484267459ed4e7e9f)
(k 8 5 13 0x424f69520f210309ecfe20f0b242552e9e4368ef10aa3095c1ce68f3d82c842cfc1fd1f07909ec4f9b4f2b10ef4a8953c8909ec4b53385c1ede22699a426f54a648395313f89d56de4648ca7e1e4c75d998790a73cccd0aa51211df533c87f3bc77c8eb248c91a4e48dde9f9b485abeb3a194741c4ad4f5f0ea256a7243073da3c3da4f3f96885ccc3c88b1fe8719267230ef659621decb859071b43bcda20e7f9ea4477a7a486be3bc9e793dcb54a22cb7d0c9fccc4ce0e1fd459fc84424f650eba54c8c1fcb11df0b8985f0439ecff3d0fe3be1713cc88712789c2c9fac44fd0e1968789916ba08722a1713548a1bbc779ecb3267071533f90cb53212b848b69191fd4b2b96dbc65a0632c9e1528cd7e573312b969964b52b35895cb61699c1c294f22775d137b7cae5b272664ae424b45cd053da9cfd3e97))))
(br 100
(k 8 5 14 0x12f2568f0b147a8c9ba4e0e72107f53a55625f14615637d751621c90a2d3208b4c92f989c449caeb14aacc9587f4a4ba485310de77cace627e9893f30854ce69bcb53108b5138aac9fcae5e08a29d2aab0ab4a87194822d752d266a1ca4eb2b5882ecbc25a544bd672b15651d2f39a62d385a5c388698614b92d519d4a88a398916ba2172f15b39d1ca3d6449df60c4f34d909430699e69b2125e2ba5250d2f28729989c441d1e4a438d354eb14a84be87310c3219a8b11336f12a1f64a9768e3ecff2725691a5e7e7b)
(k 8 5 15 0x69aa2710c27909769a84388613c942ab07bb4d4244c389e43ed2395842d072ecbc91bdda6a13690b34c40e87314a82ae873108587b559c643551590977dc84e20f769d0e626524625627df656da69748cba2873748dee12e2b9950ea19aa64698952acda156d34b52e14355cbc7d9560f6d32ae9f270d32acf6730fe96a5e8e232ab34c55a5e156f71572fae9cc4f9430309faae5e979189712f37137a1b4c3983dbecfa4ad1c13ea13e851a7da64fe87239483cbec4ab4c49df669c1c9b93755acc29c3cccc97cb49391e18c26ed3b7a4e6d3f9cc961273caac208a136bec0659ba8f5d7d83bcad4656cf60a6c84f2ab24e7ba1b4c3c8b1a3c3bcbcf614daedada641e4f2d2ea5c3deba14e4bd7cfe03da5ebe7f0731ed3e0f64b9e65e4f69c8eb2b1))))))
(br 82
(br 138
(br 140
(br 62
(k 8 5 12 0x13910f251a6a1061a853b7f99c9292b9d860ced1b032ba25c51a36c22bc979289342d622168708b43c941248a5d5094f10e8584113391a9e4922d7451845a369e8160ca499962a1810f33aadb5024ed33162b3b884f6761730b99b043fc99cbe963fd559eb4e422e32f07b0a340a358224a7b69846bfc252c17fa05174b08d60cac97889ca69622c23516c134e8f0baeb84608d63044f9ad861dea3384146921466b40b051a061cbe0240a2cae8c31465911b0310e51a0692c14b8af242aeb840a361d24a2c113b2194e51d461f70b438ef21c8b35a05a620e578fb27c34d2e45b0ca3210fb9089f2730ba4a1d421725b1021e97c9792341e9e7dcec4098649a845182ea4a7f4986b42cfb438fb4bd274fb4d634d)
(br 70
(k 8 5 11 0x25c558ab43a848d95e890b96086b499bc183472d88f19c4fb04d621c2051e5cac4f65348dc4d562049a8ef1df4d40a2546fb1928989aa8c9ac4c519338da051211f130ceb15084bac44f9ad72c30ba5c9351b4369ae5e0ceab0c9a59ac578c95086d324d6fb8993b4b43d87b28672c90c61fcb97dd3562a7135608489754e4d499c2d39037936163bd261b4c953c4c3b9499c832c2d828750840a1489902670ce284e126a1d728b)
(br 54
(k 7 5 11 0x32497d34558c99994d7dcf42ae5e81c9481854d5e6a29aa947934928fb576164ed0b1162ce4a2049e29d339ccbcd6192b343864a9cfb2ba70c95626508745a9a11e27e026b202534e19ca1d2e2172f2863dac423e4a2c4e1b6a1da6b910b2162c90d161170b3389ea9e724947d8af09370976bb0b8991b0634fb4c29d0a59a04a391b599fc3be4a3fa4d62a1)
(br 150
(k 7 5 9 0x5253527a24c771fe260ee3d1350ea1135459a44beba7090b0c1a78b3a5a8d130619dd4229c489a429e72671421dd224d45cbe6a65226534a6914a97794da48459425d186a322628efb519943855644df6202c3147405f63f519366a89)
(k 8 5 13 0x1492372f2372525e3483fb0d1e4d0de3ec4bd16670ceb18592f1629799d4e09337a4f2f48a849a9015194e284a712f8dc058607755a8ca720222d27908d351b0c23701518d32acaf90bec9a89057bee9a46caf30423d5f250cea70c95788f1134d7d91b53ddcf626b012bb250858da9e5e25ca107ba1b4d3e50c42aac97892a8e9f3b26a4953351c6c2869ea1b4c1ac912069ac161897c04d317287097809ac32eba4053e21cf650e72e10ce186674050a1724934cd5163048f11b22cd2708a4ae285649649a84587f5388b2cdc4458b89fd8735489944065e61901a6861cd4909011de8b9aaacd2202c315e99845d7d8721648a7080aac8b9acbdc28914e5888b11607592c327cde4bc97ccc933b94d5245788530d2f3388b34d27719ca84bb3d)))))
(br 125
(br 158
(br 52
(k 7 5 11 0x4fb04215f2559384b93335d34a68cb21778479944851e24ec14b5f2c307d60a2cff011079382e82d97687750c99fd7cfe1ac9aa26a34689fbbc8d558ef1f288865909755e8929a15e90c454d7793111225c8b538d66486b2dc451a95)
(k 8 5 14 0x12d097325868f18653964408c17c88f6199441cfe0f74d58896ac4922052d0b2c96086993f64b066205d3fb26420f645d0c96bbc20f579895728e22d936f9587f21e5a53d2d8d93508b64d7e668d88a546088161962438b106b40b069a30458a5b257c9f45586d1dc2e9bc9f61885021a5a8da3cba4f89f65c9cc612bafd345393333cd42166b3126a45982f9468c315ef90ce204ca9529a2052eb107d42a1da63e426a7c5898c7c93e8b3fa84479122c52a1137cd1c2dd7c649b5865649f226f9459170b657a8f1111647912f91422633f2bd122c445b04838af5893353d834d27e58c452b5f4682eac440d340af2d8f6b12ed64a6a9206b2fa8d2a53865c455e89058a350218cf92c4fea11022548158a8e18258d2440a2442895a5d86a1a685acfe28c87a48a128b21af9254855f177c9f5a739))
(br 70
(k 8 5 11 0xab93d3446cba1553918635974ee11e6b12e7b83ac419cfe52d0225cee1937183b04226261dc2e9f5620b74b0b62e9dc4e47f2d917074aa844e441e52c1112358f642c6b45c452a2262629c43aaa850f618c6b1eda69758ae41dc65589130ca8bac5722a4558d7131119ca8d12061459b47b1860ca7b589fc21d1e3d869ac593390893d83bb2c96a367b58c442854f1175f4cc45abcca1167f838a13bb052b31)
(br 150
(k 8 5 14 0x4fca68658ba1ca78fa26a6529a7d21e96174c389c049f9a650d3f306ca4fe724d60250c88cfc4fe725346b34c046093f9cd24ee13f9d947acc441a7596090b1a65b58d244fe2252c5b8dcc6560c32c5529c8af0e45b60d6450d5221ddf110b6a5c04549a645d269e1644fd53110609fcb613e9dd64a593b1637dac9b617311620fec12d929182304ba2c4c1b6d66174983a544793e1079dcc41760eb6d261605d20ec145c2c698da42cb6c3a592716152e4f0b8989712e3ba3c7f588cb2ad0ea1055aa6620cb9ccc4534bb01a59311deab4382dc042547cc055210f3169ce5462633f524174c380cd62689)
(br 62
(k 7 5 11 0x16643250fe485870102a52ac38d87b5787f608b92a50107b77a0477a2c4a893c041bd732b77b052e03dce52ac1172b11278583aa048924b61a6c84349f20fe9521d622969d5420e8596321b693930c93be6022bf1708bafd1c1528110eb17ccfc2970b9087b58c1e4a21721087a3c049fd76aa650af859de254970c69f0c65ca1da609569a5c31a7d8642c29e42438874f9394a42ed843bd2b2b85db516a1)
(k 8 5 10 0x2c4618c35888391b619fe4ec9069d7d9234e0f250c3288c364c0418e4e7788b254449215587745abe163be0212275186770c3588c322c3392e432b0af34f0f0792a842c59210e6515258b266215985923079286515eb128e42e0f2588832a2c25d62d321d722c56106724cc444e63350af858c94952a32c4b8fed358db5420d34b8fe3b96d9289f095bbda69721d72b11625c88b1634950885963490d3010fe80a84ee2c4c90fe9ca4aa183a569a6d)))))
(br 105
(br 146
(k 8 5 11 0x58cb4968b136cac1b531a78b19ec0c5882a6970b534da4bd59162c99e959186b196c1c5a4859ed2e4f41ea551e42c859ad1653cb4cf50eb91393e67a0a72112f2d3a885934fe22c9e9fc2584f8fe5358b845893d5360652c5894c5c92f94cae176d36a8485827e56aea730b0ca21e9ef9548f9083a1739ac86770a5485a1d4213f2b41c16d262844b43a7a48d0b14233a1ec2f912628503a6895a7e1613d53d0f2d27d248392d10af99e92d27b2340cb613e598592d1332daa17ccf427c657cd3d0f39588b1152579078199483a769c8afb6a8485903958b183d545895b7c833a847cc0e7a30c390cea140e561bc7f1626b25f5b554a183d7e427d)
(br 152
(k 8 5 12 0x41cf60f50b1d2169e87b58899a2d170491ad166543a342c6165a44f29eb0a2265439b44994e12f3693f0b429332673d216459fd0ea1192324da30c9e9b65a1ed0727c368f6cb4690b116859b483a6a8db089f5c4c9206b890b95851e2f0b40cca22ec90a4c5ebf0b83a34325fe29e9fc5e0f2d9c87f1ecc910b9590b0df5f11737cccca42c8588b8b9fe0e8d0871ed9210f5932cb5829510a4aebe30c57e2e619ee8615e7b30cce42d6113343b853926a7795f9ec451a42c42d1b612924aab3390ef5188dcf51a54c465a89)
(br 131
(k 8 5 11 0x1211971109597d464b54945b0c2c4526494d1719c87da6ac4b8b051a30cac859b8b065a3254d25e4ae9245e435f1832d29a30d179092dac93c2c65a089a6a5f559983595e5f11a61a2e2f399ea544ae2e4586f23cb185885ce41ed461bd2612b39485166514d9c87b58a3696b907fccc7da492908d94d5429b333e88d96d252a32c9988d94a5430cb1b08bb21c388b1161168d85a042665f4a92f23ac34b9267d08b25a4ae7b174a9fe72a1)
(k 7 5 10 0xc157c339834f1820c193d656218327486bf0b1961ad1a29d8630e073d1214be9a9c89f30d6249c93d7e921fc6183e9fd634f81a84908c3a7850ccc27249e9a9547d7c3e8dabda2f2f858458df5f11e51c6b61cfe22b908ec84ca9587b0877fa2c90851a2e232b5c8998fb4f11a8912153c0c4ad62a1a48b14844854f034449524288a24909f244495156895394d23b2116290bfcf93e93e7aef))))
(br 100
(br 128
(k 7 5 9 0x951872125ee111b14e5e25586a92668390e116e1979b429e3648e6a4956d116929edc207b9f9ac929177c8c161d2c619824f08b8b8d6693fcf44594983855a1c3fa3e9e23c1fdf25d3492f0b3111422867a5d3689289aa8d86a91867f4a87f0a37cc447c927a4975132d)
(k 8 5 13 0x57c60d3c2b2c19693911ac1afc2c7fa571312260860d7c304eb2d61c1c14e6722e2245c3d91c1ec61c6d633914e4586f29c8baec446188b41c7b24b051a1fec34ac2a47752dff4f1333788f42d870796cc407b4bb0e0e1bd8212629cf63fd17430a758d7e224e47b1073d8459eebe1eca727965c20db1b2aa9f88bafcac1b4f6ff127073fcf45890395a0e246839ecaf8b1839fe7a29c30e0f3118685a7b1196c941c3079290717458a1424f5583d34da25485c4c386634f1824e56289cac2925267277858b322eb13fc1e5a08e6f1493fac498a5619c8998d1ec31824392f95860d54774ae268b468134ff2514e21662ff0a7618954588b3e44ad622cc8b7c9fe8620f2f70ce67aa111a41c50cb489a369242d11061a8e228d988a710a9ab0c53cf67c86f2bf31619fc4ad4e1765ee11424b6221ed1157a367a89))
(br 150
(br 80
(k 8 5 12 0x30c8d42c1b47d1fc328ce2e9de175920e20e8da18ff7082347f1f6930785ac4234235167f15d839870ba590b4ad571308b3f8ee29335b8a5220e174ef0bac86f1fc2ae4b5943832e93071173fcc4498fa4bc95623047fa9c3fe6a85b0c83c96278727a4d4e13e6023bc9a927ac93f0bb093d22e3f87f4393524f592569f85d84920b70111a85c4c3b86585a543fa16234499f5960df4f0ee8e96d16876084f8b195c2c49e5e2cc59a4eb121eb20fa9daccacac4879ebe64b6d07780929524f922644e03353f88bcf43bcd497821e7b1792be5c225461c4cf918625461ac6bf07468f94c489d2498c5c41d69259073bc961739)
(k 8 5 13 0x28c5893b88a540b23eb04a32623be2251963250f6a7054c962241d253d841e77112763dac483877589133fb04b65251103958a3c1be92c1149589825b85b0c236621ed0b2229ebbc85965828b4a85b4f977ccc41d9629b0792aa43b9273f87f3d916c380a5c85a6224492b0c5498651e162464b5905b4588b29c8d77cf62229c2688732a44268cae10c34a90e4bcf927e7cc943aa92c33baa6021f23e5c223453bbe233d27245c7792616196954f4778a961a8e233114d458a71332ea2dc24bcf90dec354c0512ab))
(k 7 5 10 0x15580b2c328e19cc9410eef658cb2ba1df3d329ed4ec10af709de1df3d0a73dc452a53c2a6672f1253b9b4928a73d9257c92577cf45551253c7602ab12544df23bc386c2f93e8495deb1a682c5de7d0ef4d69f018e9131823e51d23b35599fc958ff2672f25e32cab9f95ef99eb8672a10c1a78a7162b9888f909f4919733206558953da9dde2be268d))))))
(br 128
(k 8 5 12 0xcb11e23d9645c64459fcab94e4bca727d863fc30499abc2d260f99ba15167913e42d1e21418d0a9f23d964b51b1197ba167759885c9c3fe3227e162170336d2d262173314e27ca73726614e6e85459742328b428b6a069310b42a2d8255c9683de4b19a5db5668724e24a7b27a3293354b2e460cb90aa493b0c486170796822d0b9690bbcb0ca5a8632c659029d93c9454a1613e5326ac1458872a22a53a43cbd97338ca5c578a111351a249394b29f537ba142f92e185162848b246286a6f7429744b9332a6f7459b6324b42266f1b1379288d9aca789d8c94f969bd4f27779191333de32813fc4c86d2426108299499949f892a148ba1e32b305d7f875379198b8a31471105337a14186225d99a2552ab)
(br 136
(k 8 5 10 0x49c9715e11b4f37ccc8b24e438afce516b30de24f3761861cb48b4b90720f3d3dda68f0ab3c8f747858cdd03468451622c65a3ccdd2e44c54def331a69dce49745a9c85893658cb5794e14e23e266f13ba78a33dd3f37618cb0f6a7918ef48c28d1b390de6586f61aa4af91b778a73be473d09cbfd16619273de9e1ee4dd4f549bc1bd96af99c6556890f74981acf29f6190326e792663cced4e0f244d02f710b7bce516256c34944ad63270cb4ae6f334b89584eddf1b3da9c27ecb99827679779ed4e979192b4644f51e1ef5557cdf251557f8ff4b9554651ec30ef8d92324a5d95a9c95a324ed3f7ba2da6b9)
(k 7 5 9 0x52c9c94927cf30313b072264cc99ce66214f4e65aa927a2a5ef1355a245be422362e2aca1cf4a1a4f0724e4f87f5993565c0e4614349eaf079692711e58829a7d0f4f087a7cc49392d9894b12727273319ec5c30d1625c9365c1da6a1))))
(k 0 0 0 0x0))))))))


end OMA.CellWave07981a23

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H1_R9.H2 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=true→c 126=false→c 116=false→c 136=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 xlit11 noRed noBlue
    have hn : ¬ OMA.CellWave07981a23.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWave07981a23.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWave07981a23.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave07981a23.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit6
      · dsimp only at hq2
        subst hq2
        exact xlit8
      · dsimp only at hq3
        subst hq3
        exact xlit11
    · intro x hx hbx
      rcases OMA.CellWave07981a23.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave07981a23.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7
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
        exact xlit9
      · dsimp only at hq7
        subst hq7
        exact xlit10
  have comp1 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=true→c 94=false→c 99=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 noRed noBlue
    have hn : ¬ OMA.CellWave07981a23.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWave07981a23.closedCell1 c hn
    · intro x hx hbx
      rcases OMA.CellWave07981a23.r_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWave07981a23.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit6
      · dsimp only at hq2
        subst hq2
        exact xlit7
      · dsimp only at hq3
        subst hq3
        exact xlit9
    · intro x hx hbx
      rcases OMA.CellWave07981a23.b_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWave07981a23.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5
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
  exact ⟨comp0, comp1⟩

import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H2_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWave14d2cf71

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



def rootR0 : Nat := 0x1000800040000000000000000000000
def rootB0 : Nat := 0x42a5c4000000000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 120 ∨ x.val = 90 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 118 ∨ x.val = 106 ∨ x.val = 98 ∨ x.val = 103 ∨ x.val = 109 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 121
(br 134
(br 88
(br 91
(br 143
(k 7 5 10 0xc15444f89f3595f3b044aa62216c6edb52a1a4444b627d5ea5608951129122b5964c6c0cb574fa7640c294b680a7e361158d9032beda832368964a8c2d883a549d819070b6375069557b2c608449cd7e46caf2453e56460c0c90abd2a9b)
(br 153
(k 8 5 12 0x1373f3ac4fa8c5f89927d067f2360bf4a93e7f4194612a8906935c1c75a7abf2a646e434da489f23a4fa0c41afeae8513f41847d6c2fe7e4048cafd82832d88eafdd61870729a91a3b3f4dc0c478eb5f8bf3384aafc45c95319fc3f90a28c2fcb6811fd4a9f6091d22ea528e8ba3c52a7c8eafc0fe8f3193f4f8d88eafc478d6c322e2fc4aa42495d27f9d8be8919ed3c54aa31d8da0c2653e1d64191a5b236674aa6e7f1120e42606075465d7034782c26b47937230874d82da3aeb47c0c4864620432a567a839fe7ecb)
(br 159
(k 7 5 10 0xa4a6e8eafc899124793d81b0ca99572344acf50a55551226bf0914acf62227c0ca953f96cc95795914546e4747044a36462fc891944757f1b80db6068320e1b60613d2a502654789191490c1c83c5446cf52acb0ea1cd22445034a88189e89368eb0958dd84d69b)
(k 8 5 14 0x4844fc4ca793f230e71ce892124262aa93f93f4b0cb9089b12a6327c65a8f41919231170651da2efb51d0641d96810a3db50695a5abc45e3a26ca290a9f26e57b2e46eb242919251d7230e64dd7e6e48422475a3e333708f3f95e57583239e8a51128f11e57c846591e11ecb57c8e8f032725793918251cec112ac9fe769cabe9e2fcac94b039b94f494524479ac5198c9fa7cee2a1094f88f11f4b8ccdca499223c83579112352a4ec9b94f194fd3e7a564b6a24c32768c8854aa06831868f12a106892567629c52912a92562218639c451f4f1124192aaf0eba987d9fc4a86edd66f118bafe8f1b))))
(br 77
(br 79
(k 5 5 6 0x4796c92bdc292eb8c85b7bc448c87f4a86952834a6434a96c2c1)
(k 8 5 14 0x4cc91d846094b1f13246c4190ec152afc405ce444918cb276bf619f8c3529fc0fec3818dd658658cb9dcac739972f8a897c6c16e367da3c738e7a999c0ce7d1fc41cbe9a1fdce24a7f81b0d4a918592943f89dc6ccb1525e13c7f33a0654d97330979fa364fd1b2374192852a2b1b51c7d920cb7596c47a5c3a8fb329fc658bf1fe7e1ac5fa1caba899c6491e0e9a7d25375fc6c32e9232dd64b93f28c489929733949292eb326371f29225e4a1134990a6e23b331223489299cfabf0a5194d27f6190765bde22a90f68a89922b3b3f9156593d15e7d89ec16bec191836b2c7b8e91cd5e0ae6d0ca7b2433b3f857c7c4bccc83bdd7e264890e623a892dded835f8884ba2b6d1ce8dcbc13b251829196e060e79f91b6d0d6c12da469ed2f1f0ca27ec11259f99efa22219cb73f829fd9295))
(br 140
(br 136
(k 8 5 12 0x2252253c6c5149fa491d538a763c8ca2c1c81830cc6811829f8dcdc1134d08f224f6a56390324652b1d825643ecf52b578106af3e86e90a8f618dd5fa044492b5faa637472564accb14a1953ec17584ed066596c9d9976327d5e4ecdd14a4fb06371f01ed7ea7d363630596f7037596a71baa34085f9f5523053e1eec714e20d7ea92687f23a9f106c730c20d820fa9f6eafcc617ec3186033d749aa95f8c14fa0d4a1fc7d1d695a94539bb1d2568b8cb548eb2933b32d8e670dd5fc6c83bdd1f33)
(br 142
(k 7 5 10 0xdd197370eb2f25f3d15e819ee429033758625ef714eeb375960b297554428a7659f76b60a048f94e4f8a765933097a24a74bb1c53b2cc62069725ecb47c8c3aeaa27c693752f9d8c181881a6e97a0c979ec2fd02819472b7b9613063ea5)
(k 8 5 13 0x8d9eea54f9ec819d69e91540c295d71f9d91b18e5e830106a942c567637606c322a26423c834cc0c85228af3dcc352b1c4bd562755e3dc409d54e246c718f3b1d51ecb18e4f8a55f8ea27c40afc449f6c72f827cd24497e9251c831479c94797d244aca3539062cb0440a7c5454a29e4648d2f2ac214a746cae8ec757895d1c578bad24a7a9e473d031cde7a296376574714b9bcf5867581883d244bede8318e31e460c660dbc8388f122bf9b9fd033d18e182a3a788531d1e46c52b1d7e11a7d25641afc91923a4906c757d1e764bc91aaaaf2561ba813a84dd233f9225946a9c4689ea8f234892b1d73b548eb0819655f470ca4bdbaf740a3d974d)))
(br 84
(br 168
(k 7 5 10 0x21c971f44550a1b50e4444284bcfe231344832c45067f09f4189f13eab52427d073b42883137418a5479947594a8ea2622c7111478226229761852a148fa93531d64ed7d11d99bae365662f1141afc07d95a9d1a4447bc7475873a5cad1ecb)
(k 8 5 12 0x51c47c243de4227efb9182652e7f0ca8fa382652e7f2123290e31a3ef6832b2224ea48c9fd1e9227e22ab23e4783ac7c8f558a541c6502cc0c8dc7e56a70ce32a3688a3d46c90ab9992e3e8a321c8910a8307dc950e4193e5e12b428f78aa8c196228322214b4d14ae921441c4676893fb0c2163623c964cca3c6e2240c7d22416e064962244a5d86534506373b161486670304794af78192c4850a7ba363dd1ba4d4c51d1f978a4c6c8dcbc12def3b90834a6446d21a9df42649675a084867699c0c34aa685a688f96ceb14790bdc5294f1131fbe9d651ca7cce9b1b88ded06bf027cbd8e266f723e2347b98cff2b53891a8e4bdef3b223611eeb9c742362a4451575cad1ecb))
(k 8 5 12 0x17f5915e6589720c24dd03dafd2e0cb8ece51e590319a42bf139599c8ec5d461957e19c738bf4b94b1161a2416636133110d2a541a7c608834f841c8d322254a3ec449ec74912295864744b93f2341cec0cf3d91d250a2241f53e8357823e7623e56e914a14f1d294691689729cda898889b9f447a6596c703d996af0f6272af65a9c33907a4a12095abcf6a7649f49d8e76187f0b6af0ce9760a250219caf1232be12e929c658c957839abc8f208ab839f42949d8a595d1d5e51d3728e55a9e22896385588f2be46246891ef1d88b1c0931d9e860ce48283b2c479115388f65b252a03ecad96a49643387f0b6af8985b4b8ab1ec7f39d86892120a7a3cac4ae8eaf2c939256e929a4264652abcfa1569d957a087b0f6ab95d1c5788252889ce63b1144b1ea28d)))))
(br 123
(br 100
(br 84
(k 7 5 9 0x958438ff2b59847d1b2b4bd044d5414c921097a09171f81889a5c6565c04468713f8a0cd4ad8f93529c259fc56a35971508b528ab4ad2e4ac4ba2d4e0c35299507061a94ca2771f23f1583cd5065244ed463f5690711b1508d8fa2a2928d5688d95a5d9675)
(br 154
(k 8 5 13 0x57c6c519972b0c328e064ad962568f15d5e29f1502d9ed5f2b639d457a9e4aca3112afa99873b22a3590112fa691e8915e46c971553a2c504acabe362074f12e25e2aaf9587b28c22516a54fc20efab30de348894fc6fb5a5c0be8951844a0c3392aa31f8409ec8dacc51c554e21d154fc0b76fb0d1444ad76d4bd063e63057d66360b3a0c0c3e953a5abe565b49b9372b96baf97c28ce27514621d1553a2c2968a28c8b2b8a722cde1173f9b837914692b31b0decb0ea7b4bd4e3e7f0a32ce3625ca323cd64bc1f52f1f658cb23eb329a122451f23f151868a94e7645420906182815794e2648aa2d671fa791513a15e7ba78a34fe771f8389dba4712964552a538a71028f658ec306127d95859c7c59abc30cde9d83dc7e0229c4bb0cb33edecb496952a02166973ed1d128d)
(k 6 5 9 0x1464595f2f020512639d8a725d964f48898d033d85f1973d59852ccc4f62644d6652d144ee7a56c55171f)))
(br 82
(br 77
(k 6 5 10 0x469bc549fc30d843fa144c93b53c549bef7031774fcfe3087f44c442690a20642b0c693f88527c428858091cea184650831fd863d935322764debf4d0c354ddd12bf1d28c92b11b352a242c653ec1)
(br 140
(k 8 5 12 0x444b320c7b0fa9f0834fb0488b0c6e9831f091358dd408bf0f779818c114e488eb57578b92af1f2f244a146e8c71cabe3a28d0317e17cf61f51a6eabc1ee060dd3dacc388459fcd2c757d668e27c63abc5f97cdd11260a9e6b2b0619d48b818833063e20cab0448bf2da0e962a49945c0c4f95625c9945c7e3a25c8fa9f5d1873517263aac53cb92d8b943a2e233328a9a85f8893d9477911a1d53f1ba6953296c30c33a844da517350c73d8bf61861a453a11ebf0d291448c33ad36061ecc14763e4ccaca6a30c61d3e9b1b88cdc31d4e2f8ac93ca33a91d3063e53445b1d5f2f)
(k 8 5 13 0x88982e90f6418c75fa648996622c4de3711618b48fb1d2671163a241f69a5ca0e1731120688d3512304279568e855c765647d4eb9222223375992b13388c758e89a8a345f8c32fd22186651babf3053241c7d2370314f3fc441a4839fca74fb044ad823a8c33fafdd222c5a63b030b34dccf11276bf0af44488a1c81a2246906d2c744cd42fe561c63a13ea38a92b23abf8f89ac06061a437b0c47d1da8a345588d63cac61951a6c1c8e93b61afd0a0e9249f5070bf6191a4d889072b30331c83042aacde4ed1fa895115645911545074d83ae44f92b19c819ad4646d2112142c5506bf3a8bbd44598993486342c742163a95b1c8a8a33286b5f835afd0a404599948d88535afe0622c8dafe22c33f9031036191b3518625645ccd21a684587f618e50b1d14619cbf31c7e1fefe4688d43c4512a9)))
(br 76
(br 154
(k 8 5 14 0x46c56e3aaca141c48946c444f85f1c51a0ff374d9130307b318a923cea20e832cc9512ba89c4339568946b1c2cc31a0c4291141b0c3198e7b2689b4a91b2373b081881276953f92e562043faa46e98cd6a31198189fc7e76376368326e9b27e578634de760696e98cb1cfe3e7b2cafc59834a8c81acc96102a33584aa15362764cd0a26e071d47e7e0bf8ea2444cec226b63496784a2218e899da1423b619dc0c376564be02af31b048e9098388d9e8711953d8082a52f371022044baa4965913f80a34ea102459c438a028d4e841e767b21c389bc4a89b4649a26e3f6b106630dda3a3c4dd362748d928978fcfcfecb)
(br 136
(k 8 5 12 0x90c1c3897e971254860e5051d2fd2e2b4b9107a0de4282559ad725142ad2a678fcf45986919e3a894683791fa0891cb93459982631375f8a2c949baf71d3fcfd375f0bf1c42366e7b8f865c7dd213f5dd971fac83689e4fd166b18e5599d7217c9b30432d173f15b17f139fc9422626224fe08b8fcfd0e38cec448b932c879ecce3b511072cc915c99622cbf11691117450b96098c83a3e6651465a344591ab323aa2b066f19)
(k 8 5 11 0x11234cec5fa4aaf17f1f10e4ac47cdceacb2064f5964948b809032dacb2065799701258890699d99cde8d0852c8cb4689b9644bc0442431a46fa4d3f8b1d1c097035f895c2596973aaa41adba485664848db74cb2128d88d27ed6c137a6c4ba8e8f86949420c713795934c7ea2484b309532e0e1976b609bd370518e0bf8ccad3f8184ba2c7f25697a3d5e11f3711f2f1521fd373f65860abc95a02cb03f92d96aeaa44ad7e17cbf4295e65c65022bcab1522a63e47b2c638cb4bd6c32d3632d3731b04438874d82be36bf12e2a632cb2c865a6c65a6e6360b74df1d)))
(br 79
(k 8 5 11 0x26c6921447d2f13202a8df46e82bd731313657b051a374c11735934c745c89bacc14a491d6085fc75521acc12ac4ed867f0bf8eaa6a24dc60cac60cbc8f8ca044b8c710ac1348388de609a60a1068515652497489c43e92b15648c1ce2c71360d69b38b0423cb64b95212a838d69b60897489bd1a22b070d659c0c3fa144653a3f82c9fc86c106b54afd03351d22acb35c8c14d88b5487d2673b0ea47c4b97f1b48ba45faa66a5648d98ee9107348ab17e9741efea9107349370a6abcf4752bc4fe3e99aad1ab9a88c112246d7e608b91730711ac1ab8c19ac7cb58b35343a91f638dcdc5f8b923e0e26c6360cce3311)
(br 97
(br 136
(k 7 5 9 0x22c4dafe333d0de598bf5184cd56694d82ac9e2a63b3f46d44749363a66a30425cad40afe326129e566a21f44ba45d2122811822cd174f8c89b26e11b378dacc40840b2c8ecce7e97549fc2ac1ad1aa911a9b10624445c649a7fa784d9a48caee815f86087b0be8746c767e89)
(k 8 5 12 0x4b9bc13735448bf2a52e09744cd67f0309789b9fa5d52cb0225169b3784ed121fc9798c4dd7f0317f3b34c6e6b0515222c9d1fd96818a940c3fb2c964544d9d21127f54cec4b844a74be2a47d224ff0309d2f8e9464fecb25e338b354822d3a5f1127f8184e97c7f6592e6a2b4a912e54826cce8b20ea934cec13d4ce9a83d7c4d9532f45b2c2a43d92e91136274a945c6426cc69dc76be22c9ba7c0cde8d25e84aa22cd5240d122768c8971128d54c0c4cd2f8c83fa348ca5d52cb8e87117e92a2a2925942cec1c4fe12e6f4fcfa25c25cb2855f93f13a5f1171917f1b44c0c2364a4cc25d532f8cb2e6a81))
(k 7 5 11 0x750eb1f107224eb1125e1ba75378a7cce23191664beae2555e51445cfc2bf3fa8c944a91629a15b1da8cfc9e47cce228d1528292f4684665e8da49191124acf68d5789fc4ca7a7f3388b1c2bc54d4447553253484887d4baa4ea256c711ea90b35c9524b414b688cb1d2206b4bc7c8f54cd41533f47854cfc2a4a6244b6b38fc451a4ac83a7e44cd28d0973aaa43a81d69b2b47c6502cb))))))
(br 143
(br 100
(br 69
(br 68
(k 7 5 10 0xa315e9920a4f488c1452ba6d212ee98aa9c4fdd215f3fa98e2c11320d24f318a314c2be8a992b88dba49913d9aa0ac137a6c518a3be9114e6262aa5b0af4cc9e51d4f11908899d44d873a666751cd67afd1022463628aaf0ce69608e720c74a0a9eabe7eb7)
(k 8 5 12 0x8d45d1b27a90df43f67b5915a2b67a4feb34112a2b49b9fb9c4d897a089526dce2cc5199451d3c389461c51a9b2d8a926459a35961942aca32d8532955f4f14a39c8a9d28d4ba6cea564e7071485361cf3f65d4c599ce2cd5ea314aa7a34ff010da3a51a3069e294ca11a9725ec14d89b1fa57ab49a888995faa53a83f636b33042c9d67a32c5492f0914ad1dce075accf433cbdfa137639ac6c4bd2e136833f997338aa9c245598a9550b946cf429d2e58e2b597e8a709b4b84da5eb36913bacc566a1558abf44d91a0fa5c99ca334a94b49691835514f4f97cd41d2696092f419989b20ac1818acbf43495aab065d655ab712e909619a869828b69441a52f3daca6e7e9d))
(br 81
(k 7 5 11 0x1593043055f59abc4ab9c1532f4192a2a44394b330c19aa54ca15c529ec9d982264e9a09ce7f14a754dc043d8d24385c9ec5cc6d5a1ec2f90ec1246af9587f0d27b0978daa536a709ba984dd4e6613b2dd145ba0627681999a5824ec5f0fe5999c2fa767eae4a58d889d14349564ad172de048da76b357a245666a26c0d6339a512b74a841bf523067156b7448894a9a5029d)
(br 87
(k 6 5 7 0x9d196a72244e92f3a889be841a742dd568920c4c389129796f051121bd364ec0f73b44a362627e8913b0af3f44a6e0ab3)
(k 8 5 12 0x106a727eab22a22b3b449529b2765654eb314e5588d295521135359bf4152609ad6e4dc91982a765860db49295ca94d87b06d224c6b71539d890a95529b20a14afd2a446a827d9d89dcd4a9bf6b2b38d9fc54cfd65844a0c46a74fe12316c2da1d3acb5b9412426124301225662029f9054ec9482889186822251a5b27e1ed3a4fcea7f4dc0c8183d90765d4c1c59632d254be0a810a724a9d6588955a5444a362368d4ee7a2643fceeb2b39a87f112accfcacc4c9587122556870898989ea25ce1f48da231346acdfa46c3fc04568379ae36a75488295638a247391b011215387573aa44e9254be6a10588a2492a74d22fb6d2b21fcd45648acee6b1b73881a9c4fe4aab09e378d29d3d8154c681a36a70ce8946a553697))))
(br 82
(k 8 5 13 0x27448632a711223a39e228951aa4226228292b2431926a37a26a609d46c1487819d610523a548fcce890be9d51acc1d7195391320c7ea0e242438c9eca34ea7c0d2fd0f68d4e905043c6e5e4bc8590c654e46c82aac82a9d128b20a0fa9d20a8c913414f6a74081c5193da74748fea70ca3ad4e3a5153f84096d3a830b63ad4e3a4fe9b4f826cda3e89a5109a991328a9fc4da9e44e3a82a7410f33978b9749352e60aa745b0446dce1ec3ad1d5489728d322a5728326a1464d4ca6c3d91d4189923aa94d9fc998fd544b3338a9152912044a21c7599c82c6c7e27d826b808409fc3e8feb325e8e91d3f89f7ea0c9b4e82de271123a46e223f0638c8675ba0c7591b236a32be32445773f9ec46d114d835a233f8eaa44848dcdcbb8eb43c4e221ed350a380a6e0a3ac9d13b3fabc9c875c4ea24e489d46ef3f8eacd12bf)
(br 91
(k 8 5 11 0x2544ea8c44889132dda993e455471b13a0991a67e41d469544a6c4a8408ad4c9ac4ca55ce2b66e3a4475ba1a521afa2e661d33f20e12a870da254b67f91a76060dd7492a7f2265692a9d57b2c2be7626a9f14e8744cbf1159a88982db6360888d265aba7c2767b3b10313a9f34c6d464145fc7453a7c04d5187157a251a1035195e894ca55362aa1322652a7f102899fd143a51a29f3d3a66a5248985751a26226920a25489a0a89a086953c7516c1)
(br 76
(k 8 5 16 0x8313f1848d38b2c659948ea0a4bd05475829b1d6152971d66f0b33087b2ccd49a4ed2f137054744ee6a40964c14287b1fadd1520aa579666aeb15e4d4a375a6cea0de831466b11b4a9ec60a6cfebf12a46c33a5d66236878c8279a488a5433a8c808b4cd52aaf39839abc4388d9ad2e57acd1a1169541444cf612a9abf517630eb226af0d697469357eacc19e823f88bbf489d144591b4112f1d88889abd02a327a4ec9ba2e5e1173f4060a9b6082a9ec598b344457a063b1912afd0fe318a3b18eb1ec4a9a66e2cc4fcff3b60cd426b01598af20a6f4452a9b5fa243a889acc4f5674717259c8d1a5045fd460a2fc40b2c40d6627c8294689d7e468d06097f33aac663a1666908d13d2a91a8c9ac714f87120a8d5989720ab327f230c6060b4c151ab3268a313f82acd5eb917297a0a20d0ecb106122b37e8833fafe6a9d)
(k 8 5 11 0x7fb6a5e6ae908110e8b53952eb03dc4d4e2249d09ca2622eb46d2eb9051aa4ea1ad023f53a03dcd4eabf0691c6322348b56a9c89959829134748ea0b2320b3546a757227f452e4137055389e9fc9ac153a691355388ea6a7f9c8554443ae7a0ad2196d3b1d8ca042566a4142e4d735808691d28326a3ae0e4d4eb9ea26b94ea35829f0eb46905045a1e225563b191d63ad16ad538459c43888b549d42f9211c4a7459190e246d46a93ac45051134b87b2a9410e3350e64bc463657a35121bb5344474d443f5029d1361fa475359ca053b3f0389354f5079ca329d40abd96ab)))))
(br 128
(br 100
(k 8 5 14 0x99a772109d9da364ee46106a5276891329b9b9fc929411d32514614b251753acd4f61ee83233fd3c8d82fa0c45a256e2da9ac8c0fe7b91d65373f0424e25493e5e1520cb0922ce3350ca44bf422d127e851eb735469528f2467fa593b29e14a9d9dc952381825c8b44acc48cadc54fe9b9fb9c40c60a4733a38992748f0acc8e6b3d1169b9f84daa42a49b09b8aa3e664f49b9fa2e5ecb24682844c84a326e764fc51c8e6a26eee0fe51cec599372144c22c45838a0696a39ac5c4d83f93b2d8f73540c8dce4fc4dc9455c4c8aa96204b3928631fc44adc55e6ab391a8e8222d4b137252124f567231364fd164fd4f92ba5134688f20ca7c1414a8955bf4194895188946897274657ea0426d2e5282cbf4469c62a28f4514653e8efd3029b449150b951bf48aa6c8d94a44e2a8d53a2e5eaf)
(br 82
(k 8 5 14 0x13e8318e1ed3e530fe26aa911d8d9fd060fd3d8a98ec6c5198f2f35afc475661f67b63a248da5e9b1362457e48c815487b4bd0544d240deb34489f26d8227e8eccc26cf66b1128e8e9224f67f5fcec224449fc22d128f13e54ae4598675491d3fafc1ed2f5fd5d4613f237584bae67ee70e913b33a782fd736d9f8e9b8860d2429d8227ca7a4ba6461373b27f23276a48994d96f1bac852eaa45cecb487f5187f2d28d90d7eacd3cac9451255990d7f3f8ec0c488b30757e8febf4c83d9fc4ca048eb1d12af)
(br 130
(k 7 5 9 0x14b08b5bcfc9f93f5bcdc4f97e4d84a93eeb0998eb056e0fe9916623a9960d4422d12b757c6c4c93f9acbc4f82653f5111ab99d8a326cb7135609369fab827d1ab92a22dd2fa389531cfe99578a5cbd9723)
(br 142
(k 8 5 13 0x27c519034d8e21c5565ba242fdd62aa8528b211c873a9c4d8855f8712151244d2e25a0aa4a78973189b966c33f85fbad6e0a37395eb72a239ce6714482ce96e712ecb25e9287f42a26bf54a040d7032bd8213e559042891335897246ab42cf5720a74bcbc9fd3d521fcb729652ce2e7182af44a34a5a064ed377592f9f891cbc3a86b46cf443a6d961c45fb745b89fc8c38d9cae255210e309ada248b89b2964dafe7e7f5788328c4d89b6eafc1d6bf4b93617f1b5ba244b97e1063dafd2a254c7449367f1962cd825f8a32fcfe5485fb74eb3046339c5fcfd6e28c2267eb727e25ebf3d898cb559ad0a99)
(k 8 5 12 0x3f47ec6c54c8c246af8b857bf65e17e9b1368912a48d0e7f2685baa2e732c978b757a2426e462a923849fc2b7d15e2057e0af25afdfa2149eb2d6e450fd17e852be3617eeb16e5cba64a17ea92fa17eafacbf65e1965cd44b7919d4ab89f8189e91255d1d235793726e1fe9f1b6185bc942cd5e166a926e7f231524549945cbd968d27e0b9b1cbd9613b3329737172baac33f8188b1662cdd25f9ec9f982558b83f8c11067f4b8c135a144aabca08c797b2e4604fba5d74f13253c9127f2f74a6c658e70739bd16cb17229d164fabe5f1513f738398de890992cd12c157c5c4b8a70d69773847dc4991064fe7a9f8195e27eb70fe358e9b0a7d823ac9719c4b8cea716d9f9fc59a1c9789face7a6b65c8d1a1fd1540c97a7acb25e146eb07f84a564a39caf8bafd0335)))))
(br 138
(br 100
(br 87
(k 8 5 13 0x529d497855cbe268928a48cd41227b74a3448891cf451cad1a2768d0a545c6946a8cfe1bd1b227211ce2827f33ced12b315a3196e1123189d20bf444ade264945ba473d034a241fd1265538b7418890e744adc4485b739d4e3350ab2362f2f1062ccce20d3a11ab33fcec23cfd979091093dc4d1b2b51a04749471361ece32f26a748a3958ec97a5626a81ac8a4cd5d3175393546cb485946c5c39e8ea78e7a5a8cfe8b)
(k 8 5 13 0xa0a5c469465058ec11d253d2f60dc425d8e2dc3597c6f459444189e97863cbc4bcfeb631c4d92f4593c639166f9999c564894588b4688b2556e1bc954da7428e9e2a4a3328c78388d1c4a0c1c505466559874cfc282a360dc41c51651116528b31068b5199d1227e4d636b32669fa2d367f038953090d7170fd35a2c84875459fa27509469528f11645e127f0849c4a997d5d4626cb7a24255367f12a4f512224be26c569372b3fa2e7e0711529753d6422546255371706b4d8a72fa2c25536224b72fcfc1fa54a5d1627b35b782266a678b89d09b254cf170a77e9524da2e5e8f13b0718489545eb335b7843ab4b70959ea6e7e7f8db9c1c4a997a7e4cc32a824d96e46cfc9f89b2888d54cbd1612b13595c1edf33036a352a1353d944a94b846cad161532baccfcfecb))
(br 82
(k 8 5 12 0x8b464a889f4be32b912f5184f4588b63a248c93f9081c67f2b27e89898a32564fb05d27f13e18646d46a93e92118f2f2322cc9793cd2b95254e17e61acc30cfb33b1c30e662dc4f9da2d128516611b2b26d522cc8b4488daa43f94659a257ee71465385f9fc2fcfe53cac53cbe3224a2fe567f29dd239c8111ac744abc4f8459fc9fa589f93e46d867f7492b1d23fa347494e9f2b65c69f2f2961834b8c89f14663183197488c9d2c344cec1f53e30c7f5189b11b619fdd230c46d86895fd250a2a454cbc598be2248b3fba446e92bf7383f512bf11722cbf3f94ee957cd47e87b22d723f4e97395e2bca7a5ea4ae54e1871b17e4fabc4898e69051bf58627c28e76c342846d467d146bf73aa44fdce4fe3639e5639c915fba4ff59)
(k 8 5 14 0xfd09584844abd46b70448893fa1ca32167607f4397dcec31820594b97c9542afc8d91232d722e50a22444dc5821964f94eb90c7609ce890a9618714f8a74289fb0d96112c373d2d0e224548bf4b14b3f88957b05460e21c56eaf39c65a9c425827f4a8c71724fabc2fb9c276c6cb97851b0c2a6122fb9c4fd8eaf15e22caf6392f65a9c4a9961094192ac14f94f2373b32d862248b17c45b2dce7f749132052329e2a48940b0c518fe54adc5484254689a76c32c8b91735753a1412ac13f8b95584252a895babc21c5bc4d2222d7205bcfe267f54b2e828d)))
(br 83
(br 158
(k 8 5 13 0x53c91a56af59ae4a79166592f12f46c6453e228963aac48dd6246eb08b3d9a4919239b848c6b8c9fa7b34c0c1ecfd81835a35d6e75c903214758eb8188b1fd0a8107f3293a26d0a6960a7c194914795f919451468188b42a049189ca262226d03222a7a263a6960adc116fd2374747895a46c7246a2ccebe08b59c6e9e1d27ea5f336592f07f91d2c4589716e8b11625e127fb7828e9b0909745bf65f1b7382132b48d468d0a7c8e9651cb95645998309116e98dcd41172f8992f159459731b51bf55ec9)
(k 7 5 10 0x63a34172ab2deab1d13e63a9431c97a5d1a53ca7cbce918e90d354b490e95294d6488b4241ad1a8fa3845c7426a8b74a942251a9290991b269f030b9648afb24236b72acde894a89f57cafc764216e224b7648ab156eb46a3c638ebb19175f116a98ab1d66399ca8c6c8b46d3dd31122223e3a1823a6be7f23d9223c4687f45adc25d1e1d29d304fec9a3884b1c25536137352788f45b265ecb))
(k 8 5 13 0x1ac5f87f3885fadd2a1fcfd0e2468fea54fa8c2dd121c63a0fea546490a258641ca50d6c30a7a0e4f9a8a352a7d721732f1126f1fd928b1d29293d4fd2f7e8976488db252a9b246485fa204212a361d1d234692b0bf14f45cae72a5a6827e32a32dc5286b4fae4958206727da7b0c4ca46306333d102849325c89b0eb4f958b909f52b04b0a9e998cafe6a16ee913622dd226d2a254c3a79bc61852c952351841a3541748569f45292b6f909fd922468f07f5187f26d7ea50b95f85fcd49b17e45936b784cfe3b0308d1333d9aa3a16e7f648990674687121d333513d9a91a8eadc4391e1d32b12f219f8348ea972365ec94580ff2b0fe95d4c4952f2f9ab252a4745ba1d211fa26e8b5b93c8e82333d84dbd5a0ce35add2a7f11a2347d45cbd02cb)))))))
(br 123
(br 154
(br 110
(br 101
(k 7 5 10 0x166455531d2565488f8c91912223e3aa980929112a983a04548874894f153070e99ea0e91153291412ce8a41d222a457d3e4f018f850cf49ecac6c93dac944929b2a9089289b2ff0fe164e214ba7cfd0e53c9b5493d59c063a1349b23c4751e810de57843d0ca1a66914767a8b116494fea92064ac8b4eace3299)
(k 8 5 12 0x2cc8cc0c57820dc210f1d31a8c8e88736a6e060978ea8480abd6699256384fe40d0215f2b0fe955190127a142634cc7452e5615f2b51895a5e639ec55193d89ec55071619ea3252e0e3b0aa8e93301418a10a13fa65369f0e24651d5184eea651c7c12271419253f88ecee0244c0d5207180c7c20e4a8ec0d662a41ad0646c809ed661ac952ccd31f166af0ea2a43f8b3419a5419289107f4d94b53d066911b41d4e321ac31a0c2bc34a0cb2712ce3b034c89f9299ec1c4ae320c638a0cea4f49f9212df259d8639ea0c8ea4a9b9211331d9da56a3358750eb3d4dc0c20e69418489d4f61023e9b4294e25b51c7d3ebf))
(br 146
(br 97
(br 89
(k 7 5 10 0x10922ccb17e1025b4f89b2967113e4dcf45fca67f0305b40d4b4fc9c82a062f94b26d3f036a867b1b10a40c9d3ed92b66593d57453d1b4b1524a4fa294bf3f818adc0d478d84bdad1b1b34b0d9386d6a5cdc236234f939fc28441d027126f1913707bb1d2d232917e22c45a5c9a99818ff49c8d1027f65894cf53f13f1b0814f9013fc9db29d)
(br 82
(k 7 5 11 0x27c3889fca53f072142ca6f2fd526393b29b3394822c71a8aa4c70c7a7a77293fc4427c3fd76b62047f3288114f9985497676a33586b0eca694d10e528120294aa4fa2648d1324697537031018c8ca3a49ba06654db648ea4e49db2a1)
(k 8 5 12 0x5f8cb54c2454ac22749f0fe2eaa5034d97e7113e749114a5527d13e40c38a75162a481afc3aa7d36a11193e837a6c17d464a53a7d8198e156c707d10ea12dc0e7e7b1116c8991ff194e88ea8484b2c27e9b8893f659fc0e14dcfe22d9548bf2033b041975272da8482906d907d8d9fc475b29d4f91d13b9bafc49efe9bd34235362d3219d85fd8c5756910d7f559bd6c1fd360ea9b5f8e94a4fb3f81a5c1ed4249d9653c50a9f3f09b4f8df278182d850da486910be639ee76122ab2cecb13e13c65db4db6b1513893fa7903b6d6c3e8a35f98e2fd5221c369c53f3b3584cb2c4b8a1378993686f2349fa765f40c0c3e8812527d81a7d3b07)))
(br 95
(k 8 5 13 0xc75941fd071ed2a1ed8e2968da0c8fa3647cda7b59a833d0da1067159a7440d4640c418579c53ab3b484dccc09d349c4d64dc0e7f1d0b34e9111436514b8c932c73d83689d5991150d74a5c64888832d26b1faa63aa50e123a712d838a0c914d84c994474862da8447677113d90711d3896c4c85b389ed461b42467626612809941f85b9496509da950981a8cda2769fc0c3d8972ec441ec5fb4a8e3a710ea5486d408a3123111f83d888c7ca921a5cd27d358e94fc41a3f6d071528e951cec50895708a114269136912ecf4749039f883ca483cf6764649fca6da7d308264c2264a516c69519c53a9f)
(br 99
(k 8 5 12 0x54c4459a844a8810fae14887d11183a555229b1114d3dabce2ab045a867a0eaa120457aae461f4a1277112120c2af3eaac55ab6386da2a67683838578d623321309f4446122033d4a8612bcfa811033e9291b622713da7c658a170899c1ca0acc5084f9fe12709b4419213f857d6c70d75473d8af32e5e4d9e88311e9528432d2a32d433f12a50ace3a99099579194f8a19c48cd3413b83986527d3d859a8450a641f566a98ea943d9065991155855a448229294c24a92652a15e4fd24848a581c645793e9116665aa4fa14b94a132b07b0f6ab918a7222ab52835933030c2af59c644654a4c8999d88b15eab8492909f819ac99b6c1ce28d)
(k 7 5 11 0x65256a913a2bf438191954da426f1d11626e8b2a9ecca1fc9b9b536274196073d4bcfc2668b255419e8a7c0c95439014ec1c2f846c063e1d22acf450c75b24a48e9072325946c053ab320e5546ccfd3613b0941e561368f222234cf070ea0ea9b41e7e95a5d523fc20e9754893a7a9746c7d66ab))))
(br 142
(br 140
(k 7 5 10 0x4ed5cc491e52d2c32d2f998b3206c1a5d544d8996589f30c17d9631a65662671140c9bb1d4a6505b4f96611665d4d2b81852a2c4cb2c27d833d9989f26418656b32061ecb330a9696a120647c88996c7338c72d64de973d166c30c7b6a957e2233352d528915e52e7a296af27aa1598a12973d4f96707b44cac57aad8f23)
(br 128
(k 8 5 13 0xa594435d65824d97e4bc4d8714492f65827d37590b331a05435b61859b2d570907125d865285296630ce230c926b1f8bf22ac35094f0a352afd0a2cc9723446c544d88f0e32f47d1223e2a26c25d0246a267eab65aa455512103559f96613d9797423536545127161b64578b326e7b5092a31c9b8b3a889ddc4b36ccf495448598632c9ac8f9ed7e10a6b0634792f4bb2cae89712f3d17ea3319ecca2a49f0a5998a538c0c3663eb34d8b325cc704dc0e7abf3644b97e459372fd36a111a8f93631e9e49c43a6ca5d3cca12e5f1367f59c8495643d2e7acb9f94b0a14da7c579433d0af4493b4da543290a55b1e4699)
(k 7 5 11 0x6ca7c36606a5159819093653f5b044afd4a2fd3f1f047916c72f87facc3fd675b6587fb2d560b7a1d330322a22c5f9123052eaf132cbb4c252a137b58813fcce12b091099bda57e9904bd65821ed7e9f5085aeae4393332ca17fa64608cb246ff4cd642af032853240ca19fb663f3d)))
(br 138
(br 79
(k 8 5 12 0x2128d284ad838afc1fd36a93692725f5b16da4ced4b3e830cfaa6ced5b4688312a9b038a96babf8f83ea94255828d95ba4508c33e93a29435c24c306b60a6d1b011422bc106afb3d2c2be961f45787d50d2d4b6d308831b49d1867d51857852d2d064ad8e711830112b579f51b19232254889ac318fa80b0c0ba3aa1536bf489492fc84c041950b194088547c46c04e91494ae129560880a2c80b0c84afc4587b2557e215867d0838890530c2da0cea20d05186754d975433d)
(k 8 5 13 0x2548cb1c444da3867a41549038a0cc2af3e83e8ba7111148b1c4ac95a6ece950e988aa596ab18e0fab2acc22d5e80b1cf608b8cb1e5ea507f215126391f11fa0a12854a87492b075941975d74a7b2f368c14eb2459863c2549508b31162154aa906f4595297d0c488971467f64cf5d22244e952c90c760a860231c8b27a852920f67fa86ae2934d54c6c4054265cbe32c311f12ecb60855c7e2230c61c240b58242442a960e4267ac980841c445f1574acbe50e224052b659fc3491b41ca7cad2224e8da564d52abdd232c8db0e32222ab1064592f53853d3c7d25e2be567119688a2556e915609aab3887b22c45aad5e65c658e14f1668583b0c4ad22cb0b34289165c0461845a5d9719083c45863a5967d549451131128acb27a749a47493d8884106b4b9a5974708b5788920e3a6576765aad2a8d))
(k 8 5 14 0x31ce28d246a10f618d7e4258208d40b2d563648196441d965f9a5094c845c7d1b27e47e5663648439a509324ab21261c0c106a89165734a122a29fc7ca79fd922343fd967d55986b3448a8a7f1f1074a98e23f37369fc84cbcc30850fec12089b5f848d092fe56631860ed7e9b2e8ac929889a5093ea7d433d2b63260e364994e8d941eba20f5d2a68b0a52ad3a193072feba22caba08993051ab309b948992757e9f8f8af1369e8af4ca7c83a5ec901f53f073089f9eb1e4701)))))
(br 142
(br 84
(br 159
(k 8 5 13 0x5fa15231175917e27e8303052d5652a162a25c45956ff6c8a544cac49d3e24e9f56903206a55c82ccab22d0ab90b94f92b22d4b032766595615a9f2accb45c463e30c45a7cbf14b2b0d952a2422d3e2fd86a104bc46baad89d542568752852a2d3e1136ccac89c7d5620d150b195c0d7e1ac89a0411f13358633fa641fd374d91347ac596dd088ab5162946ccad6647d2b558a12227fa0d8e2668340c5ad16ff2228187fa86ca9b1033f89e2067f59ab586096a54246194a1fcb9afc0c0875d358e14dc457e26c8f11f3709b4789b588ff55b742b4d62b4feb315a53612408ad88a5d972513e2243688544b65562858e2cc27cd6811362e50aa55f855d3c9b0714488f2ae9e8112597bfd9701)
(k 8 5 14 0x49677112844ee264dd66cb065a77611969dd569622289aac59b2e320d685166cb80d4c2fc56abe6eb2c364cb6ed042b6c223c58afc9f6ecee262aad91164d88117586a114a45523aecee032114e4795512cfe27d1643823d32dd14b8caaaa5a78c313eb1186ad136bf14b4fa68136bf25c449c6b7330996ec9d2313627c8b5c859a65971f0b3a7a4e48e9725a0856b1c58afc2b53e25d295f986710dda7a1ca792e22452a6eb627d722c4dd25c10a57cff552ea957f019dc0c40cff5982943fd06064b14ab32068c8856e93e11d4aa35f8b322a81a1c4389723e6c9bd169f0de8188f2cdb22ce96a5155979150d6858f8225baff6caad7225e97094a6cfedd0c64dd364551eb11fe4547f99d1e10c4b9d44b9028937aad972b))
(br 140
(k 8 5 13 0xa10ff2fd4265a647f97ea5109579968f865bfebb4511f15f13ac857d34a591b23142708d26d3e93715e51a04578a12bebb59608b11628547d7e9f056a9acb938bf9595703eb657227c25caf38a64b12e57f2bae89b14a41d2c8094a565ba8b2aa29c97ac8b16589d5f901256bf1065569ec12972313ab69913e87d6085ca0c37a6d7ea5ae9b44f8b65186b3058618223dbb59658834ad7e81998ac9595369e48c4fb766648e977111637523a58c149c80a6596819ec0c888ab6586b0a5a6cbc5659737b89332265095f4b11357a22ab11a509014c94d55b2d0257c65cce060a5b3abc2ad4a1834f43ccd2f0654bcb665cdeba0df4508715eab89d5c3f925438a7c94f70315607b60cbc509327facb2e56c7)
(br 149
(br 112
(k 7 5 10 0x672fc4dac416d2a5c8b12cd7e2148b55ddc4d96640ca1639035ca1c849154a857c5435b1d1623f1531d56132bf1322c84aabd36c104aa14d64eca189ae6fa6f09ea652a0fa8b5088aa8457aac40d0eb3b58378b64dca3b5c242ccf44f932dd60821626995fa042553210a50a658e2544690347d0eb322a59aad7323)
(k 8 5 11 0x2946eacc84aba2b421e6e164fea1aca7c4a5624f4af4ca549f9164249095d9fbfc24b3f7f912ab242994ab2c4291255d0927a1bd5f7d4a8dd1fe955888a93ab35287b4f53ebf050bfd3628c9b15a509373dac86cbfca514a7d11f7faad725f84cab444e768b087508874cb2c4c857aad124247fb2e4a2951332d728d6386924a5fa944c87fa64a55fa6c578816584fa055a0facb9295d2e25127e5063e7d5ca35675127e3755e2bd6213246a54588dd4cd64478dd4ca04ae1034252e4f09b4b8f6af14a4a9bc4a9ba40e120fe99a8440dba81aca7d8211e5711aab2aa8484ba067daca7c4551f4f9566f09f818b311e9f90a957327))
(br 129
(k 8 5 11 0x9507156a642752e504ad4fae42fd3e5294d29e9fc2562295b227e9917e4cdb35d0b34ca56be9b1721bc4ee7e52ae6de53c9f932ad15a3eb2d022644fa22b94ac9c27e7a4942ced33da088b102538970dd40d6532cb93929246b970859c944cab4274a79ea4a496ba590a51333d50899568bf4a64a24aa551456cfeba6d1234fd3294a55371f15e0d6b925427cb6630b922d3f3f9e93b5053d448dd1ba91d0465cfc5889d99533611025286f186a5aaa243f8b92828d2053e2835f0f7594ccf42258699a7e15e994ad3e4e2775b30460a7c6ea6424f5f618a2a7e6d589334fc305069fc9d335927b231325094590a953701)
(k 8 5 13 0x26d8229512295720abb5cf60a2e5270ab658ab5c8d9116b970cf6231f2462233d468a1116951b2ad2fdc31314223572558cb0f7274c88d294919fe438715594a454497e284992fd37010ad4093250870c4db22228d222e1043aadc34f5c9271321fe9d5ca354f0ab3eab5961c24cc7d7f2509909fd555a116d90991f6f3119eae42050a1d622bf898a514a4ccec4f542c30892673d40b2c388cb215121863a9c5b213f3b4fc5fcdc27e673d4ca6e032122232c919fea19f843b2c2bcf7238093b574284a544845a46874ccfe2614a2e44cb2e7a1327b132b30b9b6cfd5b25468458ab58647111374f8674c840a7c255731108b9fa867a0814f96cb35fc4dc2c7)))))
(br 110
(br 82
(k 7 5 12 0x3fc43a7c225b2a90e3031c240cd954c94a693f40ce127f4da9a5e07d51cac8b0e189ced3f210b3112a923681a6854aa228e074d9593b41c2a6772b04f97c8c93e3f87f20d62a9a6c0e4a28a28e0f1f2bc4063f3f9488cd34214d63f84ee9b032150619d6221494a6cd2a91369492947c94c04f6b3054cce069485b2267b9da7e42bf)
(k 8 5 11 0x1fe2ce4e25ca6a25528115915f19232819588c9a57e9f0939531317e21d53070bf408cb548a983cfca19432fd023645fa4e9154c0e4a41c50c548a95fc94d215f430af4da7d1315e65c668b2b94a6426e5229c93a6d3e27e062067f2061a45364b038daa48395e4848cbfe069b1368a9194f89f909ed7e44c17687151292ec844788f5364212753849e32a7a6a064b030ff3e9214183187d1fe574dc94fe0fb1540c4192b2147aa596b10831fe8b11745818839292b48451aa47f8ff53a2c4860649495bfd238facd0e22aa91193e9194cacd5624b15207190992bd161a445abe426f4f842d3457acc3d93e20413f2b51dae9b03095276465029f95c54136692bd3e28aff2bd67296089591f59c948a8f6908a3a0d52b11022c6261ac7b121418753d96e3e256a342a7d7ee1))
(br 146
(br 82
(br 99
(k 7 5 10 0x6193b50cf671116b90f62327ba1c0c598a745a8457861ac52b8182a6530313e464f7111218c8c31870354974e2187115cd3408b61ae67602dac6334d296a6a8654ca6067d0c20a9a6c66062bc368d70706b40c64e222c4462a07285549ad728d)
(br 95
(k 7 5 10 0x4454d07d70cec2e5c32b11fae86126e8629b1109f94c7e7e95acc30e9a0755cd3458a42949f4d213f3f4a63e45622a90c3828a1058cae8a1fc83a5c6652137110bbaa6aa162a128a5de9719aeca4fa4143694b8c955a1ca53a50c4ed3ee909f0d67d8ca0450e524dc1ad3e812364dac6326d10a3788f0ea9f4a4d62157d3f87f1ac2e92e4b094b0cfe27cd6a3369212426d3eaa69b03)
(k 8 5 12 0x4ae9b191161f52ea911641d3b1520ce8b59cfe9b650e1ae9074ee9a0ea6cd35532f1669589d29e068d0a92e88b839078194d2662665b51a2d1b1533b9088285991707a6b6438470d75473b95a7c44d2706d749fe2244c4dc1db244d1521425e0ed913e26cfe2ac216c69b36943aec45525345594d8c88b44553070aeb660a50e2210a3d962d9276a9152e90e9369c69a9b908a91f46f0e24a51a1bd530713752e522a42066e7da6c640debed366627c548f66f9d82d9acae9fc3686354a5c5091a6f2ea6e06c3)))
(br 70
(br 99
(k 8 5 13 0x11520483aa458a561c2a6dbcada7a56cfe26091a69c461ae60e52cb982d2414e7112a9926e27e92851374f96c5690616cff7b4594f1321728baf953071324dd86264f6ad9d93306b99a7c2567a5682da54ad4fcfd57110d646416d3f07418a59fc995983fcdc29b1953ac48ca8648a64f70322695828cadc21f475838b107d838b65f418835587f20e959c4995985b1c2b32865265e0b1a4d1e57190c22c4fb070b32cab4f6af05b8a87b95891123158c883838ad44c3fc56c44f6b311659c1d322049586d4384acacceff05941abd56cb)
(k 8 5 13 0x8b2222226ba7aac9d86f578af55cac2221b46b2ea7d07030ab0a62be3323a48af3fe5620c34d04504b61b5069f4e8818b65d22255a144453e5313e81c6413f4181cacd6b313e2b493c44fe17c7f1274ded6ad87d2b4ff1120e5694f44d079d85cc1cad88aa67e26c3da669dd7c3e966258a92683aa6cc6971674b0a93782b53d2dcfd3e16680aa480a04fe464a0ae53a1f5625d20e41d3e1fc97232ff0f64b9bcb21668b1666b5487d2b5029181b0c8391e23cfe4b829916871322655a5f1522a5d2569fc2b48aa23273f81f4b635a5d57495992720e991478aa0eb10f6414be7f956b30b38995183907a095614e7f58aa65610ea5ca412a6b83d045068a4a60e6f0b394a82ff1521a4917488f1d5731113f2f89729f333792713759c64fec304dc4440d34f6102af83ac606cb))
(br 112
(br 99
(k 6 5 9 0x3d95e9510e61a842658622cab57883508ab2a69a5d09555899618a94f84f93271254f6156712e50a1299d917154ac4189f3fcf5426d0b1838b99d853ae49190794cf45cced427d)
(br 97
(k 7 5 11 0x12713ed9127889fc13293a6f6b56c899fe2227c22ed70720e1424cd1e7b136c9414251515620ed94b97e454ad3fd1c5686b1430920ed9bfa044d9162fc8b3593722cfe4dcadb2c45533f162568b12b60e27cb90814fafcad1475cc5676057efa973ecf4998add3502a3c1db21561b27d4d87d9e95b3f13245552bf1b21c4adb2a7e2321)
(k 8 5 12 0x8b11b4ad52a3041e7ed9a694b0a3b29a4da46c46db3412eacc41cea12395a8d2a1a48310e6d59a644fcda4554e1166922b4125ead03ed6e830715e6ccad2a115a7cfd2b11336b6552256873fc52491cfe7b1f59aac3e8579d5154591529b07908830ea7d15b1f27ea17f9270ea524da1d499a774d3ec842655625d5d45cfe229f13626e7e20f3b958ad5491f0ad3dc444463e6b5984cc84a9588a11ec42c84153155367695bfc1d434a8e76a6a043584d8b90f75d9dc84ea4ec9d8fe9a2cc4ca767b56c453ebf)))
(br 88
(k 8 5 12 0x4fcc71424a9234dc14819238c84852a9b18f1988d144a9b25484ab6493946a92e94f13e32d2a9b2a4a791b4d8ab28d525d9494741d2382903119639531548c919234dc1454a462be5fd0ca99fc46ba7d20e1fe9b49c2eafe564f8a5ca440c9c61832efb3f939467f27e918e948d2a9b81a7451d2b1433dc0d9627c48a3c6d6388ca445fa7c4d8cb1969b3faa49d0cb5384fc0cbf418a948c4f84148e065d4d9b5d21967f2fc1ed5e479862fe328109b88a7c81a8e3fb1c5fa469da2265817f1161a6ca3a22ab32c32e225190e0e48c639970936aa4fb4d)
(br 76
(br 78
(k 6 5 8 0xcb10291c0c95a07430915695d388d94ad031672193c148188b2ce4228f3f1214f8cb40c1c408af38acc0e28120b4759d0e4f41)
(k 8 5 12 0x20e9f0bf81d148f9962fc27cfea134c14a18755cc442c903207298c8a0c8490a7c5fa5536156c7919410eac30afc9e821fd1961c0c3a8fe446329f4b9430c70520613f0394c642fcd643a6d66136c314388c84a187f888a18384860e9b5fa54242913d90730c4868e4452a7b3fb1c4853fa39112228517e7fb0d36b326895b645a656691961fd5150c2490921232c7338c74845cd94c3a1c4445a5626e8640e332936cf454a8a0f659abc57afc839431d4f6cb958a9544174fe54c267e4f461d144ba9743818c32a3431229b19650e06484af489fe0a48463ae449e42910be5f8fec30977f9451433f848af5ca7c918cbb19160eb432549f5141c5669190893944246cb43232c381848c649fa4743639ee22ad))
(br 79
(k 8 5 12 0xa11467d246ad1fe25683c0d7f19146a694d212ad3f857d2d2b266a5c0c5698e7f8ca0421281638485734d2064e206ff142185febf4dc14ae899afe321732717f1909b0d6bf3888b1869b1164dc24ca25cab5caa69a26c26cc7389734d0ba558ab26c650ca55ae69aa9368a30cb3b093c850534841c1cea8b166ab1364dcfe2ac9b1510fe9aa926693d249bc0efec32763d85d152694dafcfa08b81c647f0f6a13645385d8cae43e9862e5164daa55b11)
(k 8 5 12 0x2124b1ff03142c70fa5690736483a7b495998e4ccff81a0449c9b2927f286875998e29b3b1734307d4bc0cc73785ccfccb26e9fc0dff051724883fa6cd91498c8db0323250b1c5089b5252250d0eb324e4b9b225c3f93d0ea92e89ed0c99a4e36c0c3f9422b6bf36493a6e7f4dacc2327d2e86517eb345421d72d91b44fc9e27ed95c9f69aa93489486f45aa4a312e51b644b85d3883da455a7f40c44534659f5521967d2562b4af63c650217456c8465cac3fd669b828b91866cab46ca6c56a3249d36b315a30d02c727e1ff334fd862662e67e5d04fd0e5d5c9a43fe663667ec312e91a0f41a6aa622ab)))))))
(br 130
(br 149
(k 8 5 11 0x115162050974c29f5fd24366b6ae86f214af32c7fa82bf4a941558a12464255a50b053f3d0479eccb909216489b12acb23eae9534fc3e9c55ac9a485152ecb0ffa291f1ee469510a5690954d2ac99e9213244c94ab312a9194a8d5cd0c4c92164aa64f8529572107d55d040d7715986f4aa34534fa0aaab3794d52a7c5355e2ae8248447d3a155566f30ea54fd85721025c8a5d1d2a28e9508d4aae55741095408a1ac8a59566f5ca7e7b27)
(k 8 5 14 0x1113241b53e22d969b0a52749593ae4458b94c89b4f850e2a8b1729fc3ab449c4fd05722241f4f6ad10ab113e9b2468da48cb12a226832711222d728d0cb3694122d2a9b0c193850b05369f9ec0c516422641ecfec99f84689d2ae82895c8810ff13d2a9b1125ca344da7c4a883648ae82eca52a9b12ac9b58b955cfe7a2e4a8aac4295a2242047b3fab686c9a4acc236d63248da982793eb92bf3d938648c948dae5227c9b1728d02bd7d3eab6a23268665ca40ff5164c8e9213ead2932325e1733d0b3afd26468d638b69868b0b0d4ca092acb0673794a1bc99296868b5cc9c50c30e871148e929b90c1c264b99187b6c846ca54125254682add763e10b3d25261d0c618a12ea6c47d968da483dcf58e4fc296a745196294c345d0c50c4fced869b13b2fc9baca7445a0e27c4f974658aa994dd764301))
(br 149
(br 70
(k 7 5 10 0x25d72e90959d94397cf49e8a3a76c7a8884ab4951d8ad54dc451e3228f194f44ed0b515cb847495d2b41ec9f40b041675da8ba42558228b6f1d2609f6ba1829f56d255e5754b163192a21f6bae9192ad65ca427dd227d72524ad29229552b9428e92042b4ae48cf629e5759d0c1729f8c89f2c6921625b22c58b05027d578b32a43e83ea3d52b10ae54b25974d)
(k 8 5 13 0x232af0b9a68b950a3e2bc91ae556e108b638b954a9429f4d4584a89510b2145ae5c254b246594d045a04faaf166e9528af70832eba2553ae9212ad64919040916af63a9415a53cf58e23f694a8ad38b242bd8e2773d4ab86ee7b0a9658a714e2a546b915e2548b5caadc20a115f4d8cb1c215c26391f1461a6774d54ae54a06f5ca2c9513d5cb84a964cbc52c5b3f95629a15e7d2fc64f60a3a6a144d8bacb01fd361f51f4d65ba5521c23f974137292e9f474a752ab10b97485ccec578b974d74fa4653a2bc1f55f192e69a3a45f9f49d07d0faaf8cd35623a42b63215aa360abc1f4ad30a865211eb914d5ccf43052f8f9ac4be3228572a50c19e94515f4d8ca05c29f))
(br 144
(k 8 5 14 0x1135b417f1f5cb8464852afd662cc528952c4a591b1cb631ce2709ec27cfa549271c33f0b983a7b410dab127e22488ae64e33b391922220e8ca169aa93aaac27d4a222a5a19112c4a58f8e915a2b53e750d24fd4a4455225f5b4fa85869b08cabe8e504a68a6ae6833fbd92f22210b2f528a127f11618ad4449789da0c7d937ba1a2c93854c1d8614e4a83d92a56a8e8b3fc9c8088b56aa5924642ba9b368faa92ba49d429558b2c162bf186ad29a5f8c927d5aa9a4813f1109f88a6eba3255b498f911054d76229f06395f45d0cfec915d8f94d13626d868ba1a95d210ab12ba44b260227ca08a0d0cfec91115cb867b3b)
(br 99
(k 8 5 11 0x13e55d1a65a8211655abc55b2e8e186ad9d82e8a5c66ba0fe9f569846582d956af4484fabd5a8da4c4c11655d267e1be862baa90faaa9c2a107d3f9515751ae90712a53e64ab677070a5428af162a12329f11251e7a4fdd33b4193f2bd014642bd1146cf55627a2355b4927a42c04a1929a4c64f72305cd3464ab60e808e19e85788d58d0c1c4a94f8c92e4234fa6157841b848b509970708f419160b1478285628329d034b57846942b165c66bb2f)
(k 8 5 14 0x53ed74115628707286ad889410ae44d433489ec6cc618d020a789a2cf6af1014695a5f28e254254aead2f8e9106cb459fd932702e63f114f86315a9ed441ec8d44d5a5f64c8c1fd5a41d22a087f142bf6195646d2717e8c8ad46d2d3f290694a8ab449722e53e1562acd2226aba393c2b5925297c3a58625c3d8a59ed16956490130d4a7f0a4a06822b45c9f45cc7e229f93911384a4844a348fb8556b90ada58ad38556c9919432843fb2c6194b91822e876b14aa183ba65208761861cec8630c5998685a59ac111a4c1d869b24653464a9b23a4a2214144ae63eab08f9a6224a586404ad6489b1fc3ea3d6225c30d293fd2d1acb1961968389f295d34d3e96d0c374d3488d3d1a27cc95686593baac1c65d0e5e32e522b54109f4188727d2f3b8fa2d533f)))))))))
(br 143
(br 129
(br 142
(br 95
(k 7 5 9 0x294518af4d9d4429721d5826b10228cea28dd6284ff4d850914af16643528694fd6e8910e9e854bad064fc9e96e2dd825b16e2dd82874dac4204759593d7589b1369712aeb30562154929a45ccaceb4c892a6c4c8fea30712d88336ae54a22444a556e9d)
(k 8 5 14 0xfe4ba2c9d254af87f6e89aa1e7e12e5990e514489aa1c35c8d3b3d12e49e7a256b256e870510513a6d9190544adc9190e2256e254b74e83189b91a549d57ac45088b5384ac8d1a2b61ee56d92bc9f89748c4696e563847e9599fcacf69d2569e94613a977fa2d3e21c91c645985f12eff4584ac8d5e8920a416b632c17ccb2ea5e7e1c33f91a753213b2b22c0be714ea8c4ec154ab92d22949d8c852c669e136992de820894594b4f9c8a116e4c8be29667011164c8458be714f88b5ba744c9190f61b602a53883eccc529330109745ae5fa2653626d6e8713295ac92b2242de8361829291f49984ad0e53011593ab756226c4aa52a728650d0e50c4fcbeb94ea648c895cfd723852a0879a9c28348d4e9f112948813aac44394e1bd2a0de9545ade7ac1))
(br 130
(br 158
(k 7 5 9 0x1668b17e5693f2cd729d17e136bfa28a0da47fa55728911a538fd1b3359f93f918b35f8b912a22d72fd1728d2524d85cd65faa760a7c0c6afaf89b5f89b1028d1d582b11124d89d2b2af9182752a1d36336a6c1169fac90582b7)
(k 8 5 12 0x54d92589f45ba345bbf448c6d588fd2c57ea11826c89fa6cbf948af09b58afc22d36116899ab24648c99f8b12fd4b5d3e84da55410da890895b8c1aeb2d1a04da56cb4316e27ca1a2cb7aed053ae911222d4a3245a5128ba98753642fe7e9d4f87ea249928a5fa7ca197e1fa8b4482868b44bf692a59088d11ad92744ea6682b92923e949648a0a649ab244d6462e45ca2d4a41a79230691ec9fabad90f6b13e8a52553ac94d91b27e4fe369b09b529f4b19fa53e362dca53a5369d5fc9432e8a3048b3784593a7d09d92ae4f64fcbf242b91729d4c8a0b045c93f7ea753e1972328a45a256ead))
(br 146
(k 8 5 12 0x1ad3d1d62767b4112240851ca4b93f53abf09d838e94693d1d28da08a0a04953a65241d7eb71b22548d2fcaa2fc5fa752227cbf11a7527a909218389f5fa7572274a29234dba47e840a453abf9482b68ad91214891b3ad7e2349e97f35485729da0a644e822cd69f29dd22429d8394f17254e52146b92a7294fa757ea508ba99416c8838a51ed3753ae9652029707b80a6dfa50c366827b5689b2821f495aac1ca54e95f254348a7468eb294914e9011221a4919fa752a9b74b2413e4609f239488720e36ade7e12aafc8c838dab74e828c8c20d233da055e1ba2956f1b2524a5075b89d2ba4eca54a9b5f87b136af9ac4b9453da5435ba42785949ca9246e99f8a58d91b538469ed5e7d0fa0ff072467b136b70f6974aa7592b1)
(br 110
(k 7 5 14 0x2aa333d2329d04ec64eabf17e274ac9a42bdd215e4e9233d112608874e95f538cb2c13e21cff45995fa1d67ea8d12b9048bae022e434a0ceabf9aa64485164388ca4699022cca9f9aa32871fa3891b2b50f214e8b94644cdfa4a8fd43a9d82e100bf594ecd5462742651654ab2a38c88b11759117531356c937107adcd53a9f9080e29d4f851a7ceb355fa942be422489112341b843858257d64a3c867ab1)
(k 8 5 13 0xa994b4914952ae4538b5d4e4f2916e4e84fa9d4a26420cc27b26e1152e25d03531294d4ca9f80845a754f29f39465722644dca4a3936574add4e6ac909d52c6413eeb45880a2cada76728cae5462644eadc4fce452537294ad644c9924048913ae132c5485ca027bb4b252e21c22d72990893fd3220329132524be2373745d95927b12b70a7d661ec8c91b12b42a2d4e4e4b32b28b2575b4e88b4d512b952c840eb48c053e142b92a62b35327d361d49f75c045992215b438cca5321299fc6c6907535890c6441ae53a9f52afca497229cb4a256e163116b9b4a2532464284eaa72fc254811a5122457e9917e28444a048b05b4da5582b7948458f73511aa7172948b912b2953b05c33d)))))
(br 69
(br 100
(br 130
(k 7 5 11 0xc113b271373f0fa26c37bf5354493b26c29c48a2442d4e92fd089b18fdb4cd6360adb4d4e4e2027f03fcf68626e4a08792a6c4dcf6a6d909e1fab951cf62b44d9562f0f6569f4ae899facc27e895c89fbf6ca2027d17280c6eba2ee7d0fa4e8d95986952a6e4a12eaf15e1964128d944ec955b21)
(br 126
(k 8 5 10 0x11773906b2ad26a0fb250f68ab2d5a1ec1eca534a8d720a373ab4b98ba745991544ce2099d662b1712f8ac855a1ec2ab2f8a84ea944ec5642695ca9c26dce1ce9b598e70e78aacd4689852ccc4da2a45667179796915e49e2a2be7eb09941f56612f1514b3f738972671597a6e430111ba99ce0f6b95193d27a7b8993929220335267491ccbe2e156af1a4a4a529fb9c4ee921546590459a7ee78082bc04a7651471f4722dc4caae7f1723613bb2d24b2d562a5b563156196672b6c24f9fcce4289)
(k 7 5 11 0x9985867f219e9f4758e112b3d9f83dd8642ad24249d66294b34695aa7236658a545d3aff1179789b0e71cea54da76430112b4fc57dce26ccb489fe7f4a91112b4aba438499c84448693852ae788cf4da45c224b727e9b739411464db9e2f014e826e2f0144c26c4da9c29d2226e026b8bba45c8b9af888a9cb959cf51a3a4594a254c849092153ae4a089baa9558bbfd5b15)))
(br 92
(br 82
(k 8 5 12 0x20ea309d9ac84226427086314ee911283c866b112420a96cc46ba4e8889ac216032f0d6a30a927dd24065e65a795d11a9d83c943a6228c9590e9539469f2b25665f5d3e93a0fb3514e364a79aba51346c5428e6a4293925e51cd5211214d546694e88ca372f44c13cd23d85f46d2b42c854e1539094997cd512fd0ea464fd8b95212b2da7c95b654627c5593b1797895a7e4e2ad2b113139fc74274a4a25fa0d2a71ed1a1fa7d1fb4904ec1e4a285073ecd53e0d253a244fa744e87d44bf64305)
(br 76
(k 7 5 12 0x2349fc748e8857e91d8c9ac2566b4152e4156610c44dba4f41c4d67b0511b82accde12e5f12f1b7f81be424866afd13f0f7359ec144146ecd66ea326882a0f351210f7052facd969d0ff8e851c74da06382cac1673f2d3059ebf52a3f52f0b4cf5fa951660d2fd60a8c506d25a53f4e9fb059a8ad2864d53d598a1c449a867888d6399fbf64289)
(k 8 5 14 0x4548abfc929077493d60cd425e568088ad65fa28e4e4f67f1d0c1182833489f9f43ac21e2a74a42ad54a6a7527a8d6cc449389d7e856a75113f6422742353ac12562567d3189ea75fb1541c7e89d38a233f9ac149e9ba0e28553838a26dd2424fea6fd448ad15aa7121569531513d2a8a1c84e2dd3a83753f54b6438a246e8ffaaa4e08754c467e758e935236ff0fd9a91526b1b7f8e91d31588a9c7f88bbfe822573d8893f8eb651a48446895a362a51c897ec6c26a34acd155384aa423e9a51327095a35b20397e8e26944cfe0aab022b2b90c464e2348704fc45ba25e2b219982353d23a9ec462a83ccc4452b8ac6c44c8d0ab1ecd23e91b3d13e468a989c76233f6c8899fe8d22e1c6424ac8ac85fe0fd9fa1c8391b978b6c111941e42719aa7d3ae1)))
(br 96
(k 8 5 12 0x41b74508b34927b190a282ba442a6e234b61d26b4d90550c046e8eb406329d07ec164e284374a143c4450c167aa711a4151d4c8a120a519c450b7423a5f2d8e16ea7415ae788a5e1c3352e7119e8a149e0aa74fcac4e89d14e877087ea3a3911d42cd4385ba4660234a749b8de4dc6f8e88c965fa894cacc4c880cfd0e7485ba2444d16264bd1315a444a58c873a9d0e89bac8c881222adacccc6ea022752a89cfdfa0dd34d645754ae98a93f0a53fe324ce035d051ccdfa6ea04ac899c65027fab63b17)
(k 7 5 11 0x2b8de48acc3faa4375d244c88ba67e11980b74225524cd3b07127505bb290dd6c8a7448a72555d14944bf453b74d311080a264f0590adc202eb8e880ba5ba414eb27a5047b82c9d662742b63a44c4489c045b8a0ba602a99f907038912694ac444a9ff1d15e39d2a4ec165628228aad88b6441e829d0ad93c164299))))
(br 89
(br 141
(br 100
(k 7 5 10 0x10144c568ad89c548087f3d9294d54622426e9dc4513498984ed3701276892024495e42fd1369a807b26d96928929f257e87d56c14222e126aaea452a13649eb20f69b3ec15b22e49ad049384b9f6a30515382a6a11b355c94920a48d3e76fd4495949c2452a19cfa7f2228d156246ca1fca346bf54f3d)
(k 8 5 13 0x3644893da8aac26a714eb8403fdfb35519ed3a4849ecd5129911236444c4c6e8557e8d3213388913a4ae2b591193d8fd4487e99c5fa9838a753f3551a944f8893e89d224e250489274448674fd5614e634fcf64e13d4c83da573d4fa745584ccecf6897ec1425dfa12e9904ccd5fa9d10aa79e8a713d4ecac4ca24379124fabe0a8d1134683fd6622149acca446ab3357e8a714280ca45389acf53ab98289711a808ff26ab97ea24469297e84d5730534a753246411ab92667a89a75c2c1232544fd1228503fcaa954d9fa89102418de9d4c8811194091934a753e0fd94c049a85b94a246e9a46e9294646e89b929a53a2742493f4d48afd44d4c0d3251fb194ea7d4abf))
(br 117
(k 8 5 12 0xe26914a1f53eb929c518a54fc2948151cd57f010c99e89b26b274e93528226e7b3f152a78884093abf80c942bcab8884ea0d131124653abf52857ab45451221488a25373d64c5422592202bf17e89112874c826c9aa1d12c913a255129907d21d4624b355fa945252a325464467a817393b09560a9c2328127ebf948b9264819aa753efd2028986909ec654e8113a2051344a65822153f2224467e4066a203352033f52a249f841a65fa9d5fc741ae3210e8909cbf51317898af1fac115e73cac6095f3f22244656a70d6609355ca767a8d)
(br 87
(k 8 5 13 0xdd0dd34d25194044a92b223193e83db843d8e21ee57054eae46586556c829bd2332cf61edb21054d9bca089fa42b94e95a4d438a8e3a1219d99c6f2221566abf7e9ed129915a1f4a7928379eca77e840932d92e853c943d94efd898890f692ab4408893dbf5460de8911232d0209b44d8cdf5311225c9b3e9a48095a24a7d6c94e0de26597510fa147494f5fa28d033b449ee0ac92920e2538fa7b9284e89d2263a5b0dd48895a7f1d146466a6fd449ed7ea526a113158388929e2226444b254629d3f2b4658296924f3da26260de890de1ed3acb24a4acbe44838cd52b4fae60a8d)
(br 81
(k 7 5 9 0x1014443da569913a1ec4066a9d5fa944085ccd53a504b5cd488cad825449d2b6bf13b2b52846c049e9834164c542029fad8c113aa54d93d306571d1354484edce8952838c141a66a95a649a8e2a54e91508920b519eced921429b17223435a7dce50cec2029f1013db2677490be4fcad8327)
(k 8 5 13 0xd9069219059596365844d8d3627a226897eb2d02c92562b5011fa89318202dd9aa1ec621d969917e414fd2e8bf40841502fd95a6e404174693fb049ea56b935a7c4748ea26221bb219a8d92255205b44a05fa0e19e95ad92821fb3d0d305a8a259210ad913244ea2895caac4560e0ab8e91dbca26222b40d7117ea3a898984a86b44cf494889264d701092a74b6224fd35ae60a8d04151144b9c829113e91327b054097d561ac4498ce1088cac44889a9882cd51b6335a640d65d6c89088d2e96c4151b2b4ea7c2f8892a92514e7d33aad721366f08290b6335a649aa0241a7d8220c26e42829419e99c9e93d658c195a9c90921a0a76559137e87e8d35382a259212b0d244d437b4fb043067a4ac80d1e420b616e436582b24ff27)))))
(br 79
(br 96
(k 8 5 12 0x384569423a4b157a6c8e84a67e9d7ebac70a3224eb11c33d8885392ab13fe3a1425cc462a14f110a78c89506baad44a75cc749e8eb53ca5fa4f48889512a71acc9c7e8952e64ea312a16d6253a6e0b2b0a16e850b7459a493d8c84aa342551b057491d2bc2fd2ea324e376b67b0f616d062a88daebac29f3f49c953d93320b274d9fc21d724a8b94685c8a32e5faa516d749195ca34b66b80850bf4254f72710e9e8414e32b9393d12afd8d9fc749022023767a873a4eaeb538a31fa9e83792efd329ec1fab93db74808a32368082acf60a7b5cb9c329021c5460b2dd1d64a603194192a202651c2203339da0c4a8be4ed0541c6c998fd414e2a311aeb5c96d3b35)
(br 92
(k 8 5 13 0x11a2360b5d13557c741ec8d9a8973ae7e294234fd9dcfc29636a32d9ac15711143358d895c4446e22e91fb1375a9c508ad2bce22b6959ec3867e6b3e9113849e9119393f46dc27b4a83a8faa30ad55cfc8a8e71b438445ba28e3b5941424e5d4acf4528a99fc1c6ea7a38643194189aba49e8afa0ab457c7495c151ad90f6505d623aff12a2953f22a958ebf47e93f0aa9593c1656083378aa565fb050e21949d9c6b21c5064ec1b9c546a522a0a58d97c56cedfa45454e76fd41b86421fb2f2640aa5b2be7614b0514a2fe7efd8d897a342dbf5d61fb1b20eeb2328394b2114abf24b0538932830a7c560a257058d880994384ca414e25b20e41ca0a7b0595c9c495fa4ae0b1b4b91941c5d03ecadfa494e3055783f4d72f255d67b1ba7582da0c494b71b1c9230a52d86b20e7b278ae8338a8e6a9d)
(k 7 5 11 0x4dccc51bac3f4f675cfc0a19fca5fb1b14a3f4c21fb1b51851badce6b05b6e9c223aa975888854cfe3aeb2a85bc142964325105444e67d22a70a433d8dac47e8fd1c66a3f4309c5060d241cdd2d86975a325b91722a40521abadcd68111d26a46c6ea538a0d469d)))
(br 84
(br 159
(k 7 5 12 0x242c90da1b4fe04ab75071bb432da667f65adc888b725c528d62025896d2f3b091295ba888891321a54b657ec6c444875291d58bad06bf1628e89912980a95fa23b011321cf0152bf6a624ab10a143912fd24b1d88845444c74feb16588084bc05fa56c842366752ac5929b0dd1bab13387ea6c4492b33ae6363f5d6234749d446b647e8752291a8ea243f6022c64ac91b244ae52eab)
(k 8 5 12 0x12b48407e8952875558ab163071622c656dd65c9c589364d6028389b20e7ed4e4e4ec2ac80a6d4a8384da25fb53172089a4d6dfb1751846c04b10ad4ba0f270a7a2bac2c59655b74ab630895c9962948ea64877586eba46ebacaa11ae91d2132e90875190e02eb043afdd66589b17e88bacab7b3189292f2feb71d04cafe02264a51fc5594a8983b76a61fea514a4692564bae2e2c499d64ff0b15f9fedd25e588738cb58ba6231595d44588ad3182fcfab1528b719244880b24c6970759786344a95fa252fd6e85cbf44c94a7eb744494e49592639a8b9058afcb9ae88d56c544a4b9448c953bf6571b))
(br 74
(br 149
(k 8 5 13 0xe10f655a6a70ca42adc2ff0579a4e14c8554e28955848df49fd545395660c9d63112766089dbe8c91937d70846934559d6e79a8b9060d0ce13db24236a713d8da6d9255b9c578af3064e1925d4dac4a48af29c57bad3b9ea3623150874c8aaa6add13f9e89fd0d7f794488d5c84eb05ff1d136558c96086f48465ac444972ab578b13047f943358d82dac4ab1569d13255ae49e86f1d24d4eb242c4c91926f269cec19382e64eab13248c99608b113b348c1275629764a6e7f0505b4493d4d94e29c60a6dc2124af2769b1722e67aa34c882a244446f57ae556fd)
(br 139
(k 6 5 8 0xc94ea6c23592225fa2dc813253a23582a31254c8b11bd8223556af13a2bd25469254d8dd0c974cd6222644eae5faeb)
(k 8 5 13 0xdd1363da5c65864c955612534b24b14d8b1324fe414b107b4d882aac55c54834bb264e136c951a7426d125889ec9556af058a9d964d8c9374aa0e14bb26360c94da5c20a70a5d931b065ac5baafbd98c7e8fd1922c4c992856b24c71b0c9808bf0b9b0a4a9d192ad828448895caadfb694b893a7455abc4c84d6669d6489b12e9d2bd962642bd32d913ac9aa9cf25838970b783a742255620e9ec4562af10a51858c6cf6bf6ed4c20ad90ad6cc9556088a6d129909b88ac57e089a09fa8109b88c9457a64939290ab93b7622b16589387b889fc2764a41d2570aac82911237059d893a2a46cf67f03e8b155c467a3655a4ea5e4a9b648b11fa9b27ac91326485b0d69bccd967f1125886755abd6f3f)))
(k 6 5 8 0x2657e568c114abf958892b556a30b15f8895585895a8eafcab9fabc14e2bd46fd8c9ba25e1fb2f558ad51c9592eb)))))))
(br 128
(br 142
(br 159
(br 95
(k 8 5 11 0x3aa6c5488fafdac818631ed73350831ad528115fac88554ac44d89baf8a1215fa26c2ccf61ecfeaf10a4d976b245c42aa5023ad3b16625c7f43c0c40d363da841fe061ec86af9aa647593e5792903598d733502dca552fd81835a644391b40cfea90c62862e89598a92a6631524b0ff4f0b34c873cbd525d4d850bf46392e166a1a9a64408af948c7a7a24225fab93da9428485206814f8b1102455486e94a2c53e1325499d2b1b0a52da7a928529525b9dc0d0618238c0c388ce9545536b7)
(br 77
(k 5 5 7 0x265050b74a606b10b184c5427c38abe2f2f06d2c60625e9911e999213fac552cb)
(br 158
(k 7 5 11 0x2cc9f1164a55ec70e7608cb588cb4c9ac1671b5acd62e435d648192f40cf62437b459211ad96999a98c50929608358af3db1c0da8163b2d621421ed5ec709d112878188710e8963b2d327f0739b3715c97148c4c8608d6b94f976064a481c2426512cb02f9ed3a246af40cae05d4f89f2097c81a469722cd6b959a344c88b256060224fe8740c0d96b7)
(k 8 5 12 0x8b0b6578739ac3586b52bf4f614299295169f1322c60622c7f25d52cb11620a3fa2d6e15e7fa656612e874543d87b22d32af1162cd1a54aad724bc54c4c81a5f5b1624b9fe7f658598eb57a54638c77588f1fd9687040bac579ed8e1fe40a3d96b107b22d8ea51052551621c54ac596b718e21db218f3365aaf2e89159142a52d95b0d6fd3d8a11ece62650545823512955785d1b26d1cf171cea95584aabc458accd4b1819031728b20a7d82224b108922a8f2daa59614a44a2c55abc3dd5c3f95654c47aa52758b2d8f4f))))
(br 129
(br 167
(k 8 5 13 0x4f676811862bc579c49d4ccd4589270b243a2d8646d7edd2762567a50c5853f33ac95d12a8d10e993789f2128d13a9913e21d32dd9ab04578af608832a42ea7a8d0813db1c4d67a1733d46b053e13a9f18e1ac4788f8c9ed3e87112950af60a8c3050e9b4c8514ec20cb63718e0592567ac14f95e63152102aeb2c9e9ed8e8f58c8c1ecda45810c60cccb63d916b94f98e52c91cd6b24cd4558860ccc7f06ca7d2322c20d72c19a88b54975465142e4a926aa32e88d974ff3b2b626d3560ccd7ea5)
(k 8 5 13 0x44ccc9188d4e899cf5829f0a3ad9353589f758b726c7f16ec19dafc4583ad3a60cf4d62bcc14a844a6c609ac264af529fd7e2fc1093fafeb6c322e675f0dda08af24b410c1132af5d51211eb95f8af6ecd69614abf1835b0995f8991412fa253a6b05bda51230460a8e328b0b614a9d5f9829b9989b3744593622c9b07f4c9ed2a23d635f17226d2a58abe87171821829b619232469d2cd3211b2eae4c115991a645c88d60933351ba63a053e4f461b749d0ddb794eaf908dd097375868f2664ee322ff331d690d5e7a9f2bd463ac0bab99ea344d87f0e2918feaf44a652a3749193b5f13a12f43ac941276be8f09560a7ca28dda0a76a1abd6327))
(br 99
(k 8 5 12 0x294224993f97c449d43ed33510529acc6287272329ecdcfe294999ab0459887618c3296a22247f608609129909f939fe971094796243b0df613ea724eb3575d6224529fd161667f0a53fb047f96261bec4256221d3e49d662febaebaba842a65e25ea944890a8484a3d622a4a59532f29611ea997d6c58a424bd0f33242478875092121d127f4cb2c9a892d0c5989aa9494a42b1242993fd2e2e2325b17e254b7351fb219788141448d3255a5414b4b27b2390ac64eaf)
(br 139
(k 8 5 13 0xb108754b0c294b1538dd9a8b1256872713e53d5b4c96215290bf66f1b10e408bf1fe5f95c7f4c96227c2fa8c2c546a712a7f938a714afd1fb378ddcc0d6b95288b27d822a4548a95ca94ca4d5152528a9827f1521535b468a9529032f44899204112713dd6c2cdfa6b102359fd7e172a510e4bc9551916890409ad46bf9984cd12a5296a7c54266a544ae428d12c193b9c9287113e9dada2a52c97a764e1bb1999897a6e4dd4b4f8d8999664ea8c46933505531b06d52a4a0a543d3e2a8b5cb645142ce9735519622c4419668d2370916646e129b4a82cd1231a644aa357213552acc89a04a0c6d7eaf)
(k 8 5 13 0x4bc73d2c9b9bb271b22654f658973ad0e1b32f45416d2552ae54629675cbcab9ce75ccd7f510715192f0bfb3ccd2e2accb9185b9c42564e2acb71575b51a162a0d6cb75c2449c659fb4b095a589541cbc6ca97438a89975a2c3ac468eb8c8fc972333b6085cb0451854a8d73237387d8873f82ea1d17330c1ac8c14ac9d4225c51916dd4540ea4ec8e4a2eae5b2132b91364ea555e9f09f51a967f8c113ad91367f1d61d69d6ca7c1ad321ce449ad729513e15e9960a8e4eb325e4beb67d850bec9eb2e4e224b9172265b29f052932bf518409fc1fd377993acd3a2a41664fbf66e9eafd3b0994f89f14b377e89713644b0d5217e318a54fcdd6ea11375493d3756ed98d89b26645587a5a246eb642753644a842854a10aa58aae40fe810a76eadc999393d3749999b2d162dd2328aa188b27df72f132598995cc9d5f21)))))
(br 154
(br 70
(br 87
(k 7 5 10 0xb91251127f839271fca791acc7e85f45a060f689125a59fd660ae39cc28914a7d60a8c29e6cc562e1fd3e4942126f2b9155382d9ec9d98ccb3fc9c2e6da2249a92c5d66e907319d120c26f40c7ec5c8a909749fd8295)
(k 8 5 14 0x156a908b35acc4585954845cfc9e9fd66c91722e67ac1022e0e1788b35a5c52c64dce7a9197e7e0674483fa2cfa23c9564c5552212425d26b1d2950b34ea4e3ae46b94f86b18630dd27f27e30e0e13e9fba5368b0a9ad90e478fe514adcbca4a472721245d2d9241c3fa2582a38bb9c25ca629429546630a551c5c5289f5ccfc4294a13e5327b195ca2e2ad911625c8922dd2495231164ecfcff0e99392710f07649fd66cb12e13e6b599090fa165666b408b34c93f123196589b84ec1e9e32e7e87075d3e326b5c86d2941eedb090eb359873d26e32e461474f75c644e9666499707a588b27e45a6c1d66b246a7a793761c25d222c45b043aa25fb03))
(br 79
(br 78
(k 6 5 10 0x7d40c6453d59485fab91223741ecaab952892bad023f102205ba17e818485fa04b23f5725b0bf9c81ad4681849050a38bbf572e7082a64aaaf1322c840b74b33885129e9ec1572d9)
(k 8 5 15 0x5648ab048ac244be2a4bd039f9090ca5b48475adeb6430c1484b231d423ac8b0bf3f8195c2393f90ccc9fb6421d5b3ae122fe7e304817393f6c9ac8a84ca558e424e7609fc364c1246a18285f9ec2a9fcd94c8455868b0549757f3f409090c19184fcd992a84ab050e7849094286ccfc5fc25428107f364aa40e1222cd982a667a6d13d8198610e831ac359ec81b0d023ac63cfcaf528b914e8b2bc2bce2818a8359c44594257ba4c30ba2be7a22ce72bc455165331ae60a7d05c8e2a529693acc7d8b5b9e6e5849b938b93045cd2c3f982950d6bfa7cfe2e22cb909fd3d52818abf411e8116c3fd0290a2a8bb649ea85165f8e907f57a6582dd))
(br 64
(br 95
(k 6 5 8 0x2645514640cff09132206c38487f1ec8ab0eba6d115618b32955e2cc1ad4628cff177389914b61c26069d186276320714eb0e2edd)
(k 8 5 14 0xfd27a1eeda45d3ad914e28c51c1d3a22444c85fb0308b4e84f6668b48d4e12f3f598710fe9d11727a32c5482fd51b9c5b9fa41c1eeb6fd3ea0a1127f27a3accafd51abc5085795c4a94a579ecfa2844bd426d15ec915eab9e8142a5328ab142a544c5c578af55854cbd4b157eb1c6e8fa23d3f3585467a424c92dc324fe7b83c9440dba206dd43c6437437653073f9fe1fcdd9fc86a624e4f6072513d43c8e824fca91334fd4583c85ce56465224ab2748c93f55b765ecb1279e81675184cf6b62446390981cf47385297d09819ac658cb939294845f81a760e2c6206a3a7967177e8329662a4fa52542fd8a865c1c93acc43839c9db3170716c88921e2e0710e24c9fd166b0713fd3c1333d28d168f8cc0dbac3))
(br 82
(k 7 5 10 0x57acc4495ec709fc0e4b53206c309b598609fd161fd52e717e2e483a658645c648c18bb9c9085d51c0d16185050fe1fe06c313245512bf59a745666e0f737ad85096628ae41fdcea912f2858e27e3f549962a18e710c75fc945788728d1665053a2d422ac8b57cbc1fcb623c7f5f942c317e28c7d49d1214e89458c322c4d9166554b9e2efd2062662864f171037492236543210459fcbf81acd86dd)
(br 100
(k 8 5 10 0x633da655ec7109a3a464253607b42c24feb32461c62a10b152127f9e9b4458afad89b18e652a21ec63cbd0ab98a897a245784d9950b5910a22ce744ae62efd03d9cf1513f112c173c5c758b99fc0d162e481b052a9d1232b859921639acf6242a920a25e4630e0eb365821d373f1367581eef69b4a93f59c95ce28241d86cb0c6185367b10ab0835a6ca71369d7394427642fd8188b1172f026e0e51929ec8bba414eb391861908c797c155e7d)
(k 8 5 14 0x60c0ca924254b9c41caf63aac2bb33839177e9bac31564fc285865cc1d161b23fc9c4fce2ab5983a9f4c363c1430d421213fb2ea6091c64d6cb5c81ad9657c1c9514283874cfcc62bc748ba43b2cfec721221287838af9184dafcb0d4c0fe87659ee7f0318640d0a25d3f659b2b39e823d967b07183b0c6c820e0f3d0b983c85968b196a08f62fd861b2c338acd3a15e9d196c713a5465f2314624e5cb2c57857d749138acd3b218287b0d7271661133b5cab35b04eafd660f6b99f87b1668b428b95095112a1ed7f3f0f62e4459d6c6c1112b357c5dfa1661164d2fe0657847a2c978b39eb2caf48c641229d61942117456c8bf57c5dba99))))))
(br 130
(k 8 5 13 0x41ca38afa5c8c5f861cf66f1b04d9ed921cf2908935ae51a48c649fc365321ed929b0fe495ce8dae84f959a8c6c4d8a8b24ff232b6738a12bcab39e4e39c35ae51a2149b3fdac6ca462bc64b66c7259ecfc46d360fe1fd17071564893e1ad16364a98ff458388544c9c8d84ecff272bd920fec321d1646d3e9b20e20eaf46d375d3e846c8ba39259dadcab8659b30751d3b1962960ea3ce64b27172132af0e757c9d660f68a9432745d0c41c648a34f97d6e20eafa1d753b212ca1f41f53f3d918af0af9fd3c6595f0707f4a8813e822cfe9f1d6b150cf64ec7)
(br 126
(br 100
(k 8 5 13 0x9ea1e7e57acc2969e4fe5229451d4b2951c0c5283fc9d6615f2f63c542a51625ec744927141a4a5ec79ec4c26e664dc4dcfca7c942cc32a4aa53fa8e0608147a8cb306522546599ac294d6538a3146a732852a8d128b0459fd4627e8b97a6dce25e56682a357c5c174ce4e81ad733d0d68945844a745981954aa92ce771b1160fa8b59873a675909d81cecd75f3f81171593b2c295162a444a2c9b8bb9d1e50c739130a545a8cf7470fe1fc4dda60611347089a3a8cf73b5785594a8912ecb15e5723614a8b7d9eca38b326e2ee79f853a2c50d16af053a2d5efb0af63955595168906b5293f06b27a14af45a6e5f21)
(k 8 5 13 0x45d1509bb1d020b35fa444dd2f63a06931915e2bd3b599ba2776d4085facc3ed7eaf1953231c8b2fce709dc653e1ad7f035cc84549136591522f3909fc54a6a948824abf48c0c48893b1d5f131ba2fd222b2bf738bf57c5d33411655b8af0ba810f661d6d2e17f5911281598c32fd4a15e49c57cbd022fc97a04af52b1c1c6b21834b638992444fa957e5ac4f9535254aa393845a3cafa3c0e32484619f46193e911162fd66a50b35fabc5b9472555e4f49ecfd3e13612e8fa3a8d8627ca983ad253f595fc0e3612ac10c11829fa594b51c642d89f60a6c2958e891321d52209d16cd61acca9f0fe46ce2c352afc23cbf2dd861bb491ba60d3d3e22444db532224619f50231c31d3e8718e3fafd4aa1182304ad9beb240b9ca388d4a95b2558e1fc91059cfc3ad24f6a55fabe2f29))
(br 110
(k 7 5 10 0x40caf8bd153d0819092140c909038c9173fafe8aa50fe2fd1990820d6e4fabe2e2bc57c6493a77211963053690848a83278d8412469f09d21d83598ccf606b113214a112a574c842de3623c9b93c5c749673d6189faa48cacd9622c9f0fa2c68a5fc5c52acd5f29)
(br 138
(k 8 5 12 0x57b2c549733f05d3e89521c44abd731722e3a459a6c59c66922bcd92e642232af4ea9432eba2335990835897aa54624a813064ee713eaea845fabe2e4fd2f48425c439fc65d767e6d21248e7a3a4af08f74c252193849d232fabca18c887a09f58eb11d2388e74fc49e760ff2724b4773a2ca08af90a7e175362049b504feb315ec79e84bd0e3d959112b725e9b73a2c224951128b05d4aa6dcf174e865c1c51c9ec4d5e2953d93889d1c5293723137251375d4f67eb3136295b212f47a8cb31466b14e8b27e9b738e908951818e82a3599174757c5d1ac9)
(br 100
(k 8 5 11 0x2c458a048389b206a558aa429873cfe0e28650d3f73c5c4595f3b4dc84365521ee9e2a60e22ee9276838186065d59c85375d1ce5ca36458e70e79484ac26cb3f5989963cf45c91641d411073f8954db9e2e48458a049514a12b07939fc4aadc3acb21752a9b81a746588d97c849fd6627f071669b8b83fcec57a6c3a6e2a0d3c13a7f0a95894baecfe0e13a4d9bc529fe9e5d1522a6824ec2a6976db2d86068d)
(k 8 5 10 0xa913e2dc9fc8e0620e2069191c641568f2763cf48b88f0fe57b2e068d286162cb5489fb9c8cabe2e2333d2321d4a53eabc2063241cfacb639554f49e8eb52ebb190c3a593613952a757f171169ca4627446d166604aa453abf9dc1c5484da756e4f458c1d973f81ca412781b1c812764fe06a95880b9b1a664e2dd278dc0e7a12748dcf170914c9624a865c9c26522b740c0d3a3a465aa459c5c43857a05621273fa2eb30d7076186b297235cc0d1b41))))))))
(br 108
(br 142
(br 92
(k 8 5 12 0x8729c7091a9194a9d11a50d0f3f10525cde4144190f030e14388955a5e7e57acc466664652b25dfe49c93a3c99bfcce4bc1566f95bfc11344a56a551892adb2b55a3e36256ff40c928439ac6194a43898619f656979faa42a44ea8d1141440e6b3d0a981ab64a09d51bfc52a47038c8a90d64bc4e9ace27b20a1ec2dcfe061f488c55468f0e64b91b20aaf55a36569f11a29c959358caa5fe14a223154f9aca7a0a57a9e36256a512b52cdc0dd54a8e56ff9984fcec6ec5cff13e235ff2b0ff1b4dd618464eadd4f8a1bfc43aa54a438190502adc27fcad052b888cae664f088c94ae40e668727a44c30e275d236222a48d529ae7e8b)
(k 8 5 13 0x5f14d51bfd1309aadb032f82656f3f12eb3898e124e4d5ff3744d433d04fe575d5993316254cfc899c6224d48dc9c2764f2b2562764e9b04da854a2d2a11367114a9f0e27f59d3c8289b09b58aa4fa45c43a7c2de7a5f50cfe072512713f335494b7f9333fc59c5e0608b9fd46ff0b12c9028b93b45d1703a6c64257439f84b8994d88b17ce226ca53fcfd6648445cad3e46c8b045cad469f7f851cd42866b3d26c3789b2c67e26d172b22f1981b744455a16e57e573f3fe7a1365bcfdba03fcfe269949423d63193fd5249c439520816e9c55617d5b4ccfc2be4e49e4b055980db4b7fcf44686b9e9631908fa7c943f9ba4c86eccc95a669e8b11e2644d4b72ea1c3e89d4089b23d52b192cfe06cb))
(br 130
(br 146
(br 62
(k 7 5 10 0x10327e57cac45b0ca7859cac256a545b0e7e29ec981864cf4648c99ed26a27f09761847b2d0212e53b252a12e20c9737852a74fec30fe4f52ac95992b4f4358b24ae42c34fc9c48e060feb3223031661a54b1b0b3ad95188cfd864844f67e9507f348af3d94927f5b38acd921bc4f92f5b11ba7a4e1a5119f9fc5784ec0d86cb12746c3fcfc978c69fd6d2a4fd5b043cfce27f59b26f69b)
(k 8 5 11 0x1a434acc819321bc41abcd24fd929529e2845094a2dca703458a108150d3c215ceadcac6194b07598142a5a7dbca791bad92193ae53e52ca1142b70ab4ac9c28455a54ab6d13e2143587b2cd569593ae67a5d2ba46d3626d3e294939369959855388b1106265173d0de418830ba8b9fdb48186721a95422cc24f3db1c0c576064d493cf52a691662655175a06254d36d659b495a42819070993dace4e40c2ad36953490307f5994b1ec28d34db2708b0ff27599a422e56a16194a2943ace6174a5418a73da7c419354580f73f2983dcaeb7354f9c5729d))
(br 158
(k 8 5 12 0x55a7448e72889074c91555abc0f63591249e723fe228d55ae49389d1ff1b0f73f4d82e904215627d3fb24286361049b3485791629c97144a68d5c93f05f8ac6c9fa36a103e98e4e22c459bc3589dad9cd1ab995a7c919374fe3607b22572ab30c3d9869f07d19281578c3282af1869f9a9131876b9f98e4e4ad2746c8d91213f34a54fac94d83d84146d0249c9dcad12c909d44b0cfeb313745a7e3fc36a7446ae64610e45927a7cfc4d8feb310a27d1a11a9f93ae63613eeb2873f1729fc8c265665356b509270ffa690b6d4488f13f93a7c5393e8d5cc6e5703)
(k 8 5 10 0x2c4ac92b11681d74da22c1bcae9b3eb0c27246cad5e2bd5620f2122a50d159f93f83d7592951279b89aa363646d0707114a8dc2cac93846d3527959f53e22c50c9c4fe2a20c8914a7f9390744c3f94b2873f45caeba6d5988892e2c62aaf2741332b4584ae729d91c0c5784c9b66a3f89993acd96e91562ad1610b2b2766a25c4b9bc276564fe42a52ac9509d3ae0e2422962a2be9a7d276569f938a1835c6edaab0a3a368b95c0c9aa0e0eb9adb457a7f112465b6375b0738d8ab578a794d171595a7d1ab9)))
(br 138
(br 69
(br 159
(k 8 5 13 0xa508952adc89942e1839924b05bb2e42186dd1569595887256658e2584619f5ba3255b21928a9133aed0c1f553250fa4d512dd32dd31106d0f6ad64bec27ce24ad522a41455a9aa7cea1860c63494d3ea95284f92a88c954d282445864ad074f9f5c2b901fd87431865ccd43fc9f34ade2225c95174b6ab5922841b5562acf60bb1164a544453e0f77d1425d17311619f5c33d1921c52f257131f55a12f83a1c95c4c2b556955c8152b9a6cac418fa267115cc1dd232426c44418ad5ca7e7a8d)
(k 8 5 14 0x252a51478388c864a9c3868e4f1fe26ff043d1dc307a586193f0727a28470ae60eff99c840ba52d531b7f93309546aa4a5933a7a7df73515e1d25ccce0e27ca5234c97d94752c5b94b83d04748b756d0e4b1722211b709ed4a1d2535073ea944ce2e4d49aa66a3a7c453e4d457b842674d7495f9ec451a6583a69e376371161856c94579c2386bf3d15e46d4f3d83fa551afb64cac45d862c31746821e9a95ae5c22421c32199ae54a38519143a5cd5ff2f))
(br 87
(k 5 5 10 0x88aad1a0ba95c440c73f3f9074d846a4f1195ac5969508907b44ab592b326a7083995d1a9f)
(br 159
(br 63
(k 6 5 9 0x4a44f53e48553112244b8895288da0d3e4ac8312b4bc9552e909b5985bc44814fb74448838f6b35693d0830715a9b4ab241bab1a39075b8e93252e10ec959883d25251ba4dac52acb)
(k 8 5 14 0x49421d864ad563fcc94daa44f5724da544f52ab324a1871174844aad660be89112c91963da352a1ec598f763156598c323cab5496c4944fd8cf64d49b1023255a30cfaa907583b844d8ea8d2dd6c5e1929b27ae113657d1b2b1c2235869f058b750623ca62229b3ecc61366307daac34a6d0e2f27907156951bab10619f622e912a445d22f2daa6662cca90fa5591a1edc2b92562cca983b24d62ac4daa4b313623d52444a94696c5992b478c92c4e12a4b3b19ac65870cf556444b12228d9581d29b619964ac4391afb5593c1568d5c90764a3c83bfd53333387dcf45997215ab3649c421d662cc59b0cfae10717492b0e3079289f32c7fb0cfa2c5ba0eac956aa48697))
(k 7 5 10 0x136a30ff51aa4588479ff3d648ff4bce71f64be33355498c5594f7d8ab3ec92a0464a554641dd7170a7bacdeb309f18630d3f191192551a12a9ec9d3efb9a8ad4d5258b8dd4f42e69b4f14d4f5729f11a29529b68ce56454b0cfe1bac30b15488d4aa3e9e0889f546b94fbee571b))))
(br 110
(br 97
(k 8 5 12 0x4956e21e6b1b10e236a5479fc448fe1fe6e4ac25d121a5362d9f8478b716cfe0e4fc2fee994bfc224aa4649fd0c4191290cd54a286a7cd533118ba2c294fe1fe4e51c430e28b08b25ce25f0929a481659361d22ea2d4a7f9facc95845cff197f8a34642dd2799c85411210faa399890adc979f8a593ca60e1f495838903355193590ccd271174ac959ac4d6433345834a6c4ca0c2a9167124e7d3fcfe229f0a59289ba945354b5f908b10b1b2a9445d624f6828124a28d031111e4f88f089a6a953b2193845cac458a59bba42e6373d056eea40d7c3893a4f4b36f9bc8488972264a51722cdbc761c4529962f259a88b14aff09d2c4998b33fa96971710258828e9a81889f63303)
(k 8 5 11 0x214d2712422eacc439273a84ae43273ea7c8184fc0e421fea72cc3d92b3aa7e2244420caa9f93837d4c83cbc34a7c40d133490335c95521a4a7acc37851cd451a24f644cd28b222484b7a67353a85d41d2f34a7e32a51118389fa2d1354895c4c5067e9387b1c45d2b6562573f59c455608b54c4c2a60e0e6a920f29a2c944fe562be4e08b38abc4d89ac95170315e21c4ae6a8b38accd3114c91307f9ec4426e0e1fc41efb2788c8448d361fc4967e8f8988f8caa40a992cfcfe53840c9c92a9a4ec841d4ab1947c0d62cb))
(br 129
(k 8 5 13 0x811d23a6be571d2691d23a494ab4f62832113d37a54d21741d4f6ada2a644a48f4e85d1f49b0fe5b9b45b8b73fc1e7eb10b315247c44e25b42aac5422849aa644c8990aaa1b79767a1d22867a55296445d22867a26cd33f242508a158db4da534a30de2c656a10875088158db53a11e8108f40d3440a332904ba2e324fe4f113eb0c1f52e5484acf49ecfc3e890d75333aa2d3eb909b4e821d66950874ab9c49e427b56843aa41ed369d348a307f3ae2e1eec69fab68a2741ce5d4ad3c938ad49cbf3f14d5989dad8a9a5907589fcfac911e5089b22f3f11e4dd3449e4213f5b8ba8490a2e9fae4da2a44dc844d9431871945c44588a926eaec65872916222e422a43fc64222e954cfc4a4ff1b61d34fa11906da6a6cfac32e53aa5)
(br 131
(br 159
(k 7 5 13 0x6943acc2cc9564a6c54adc88a7c043db49ec92cd361869f136b3708c92c41b48982199d927d27b0c3ec9b27a1c61a7d529713e51d663844d9c33d4aabc61921528a509721cfac30fa2952199a7d5228425913509b48992144ce7a9a227d0f6af92b50cf44b8ea06d43d1c438958895c439d6bab970883484ad5ba2c26d5207143a5d2a21c10295708fb3d5989512ac91526913654ac5967f)
(k 8 5 11 0x13e61b8493857d2c4ac9dc2c9192948daa6a94648a516f3975887146a516e12a9d5187d2cd5ec9a5c5c6489f2955229457b242555e54854ab4eb41054a944eb254615ae157d36962a6662b54d0feb31629f0a54fa824aa74af93cac528b74e89711e9527c2dd3e9d15250972888c31ce9f70a2e6612a9b23c1ad1e9f0cba693d4a9666713e172a52ce9a2dc7f13e4a9725da0a764e4bc589c347162325c232d6f4b0b7a9c9d5f21))
(br 136
(k 8 5 12 0x2cc53a2c812545b859ab62f2106493ea93e8b956bac4f6421d656d3c758a52b4e9a7a2e57331d22a49f1d3173e89f026e428ba3d5253d6667b189f2044f9027d578eb038d35662cd2aaf56c9c95827d2e2575545a95d22559612aab12b74a7c9714a3aa2d72153133842c6474f0c95492a3a4c34fcac58a6cfa1ec4ccfa9b0bba2dc230d5299cac4f89f57ac4599274d53e48d522a45993e5f9587f0fe7d4dba69a2043852ec909b4c97232464b8464a6cfab305d204fa5ca7c589214da6a0d2e15c87d0fe1ec8b34b8592959e8a92541f6420feb30fea0d152a116ab5c95c9584aace7ae7071192e190857c847095e995983fb2ce11c52a7b2429ea7d5b3f)
(k 6 5 9 0x29aa524e4be4625f5d52aa4709865484084e8ff2152d364e9f165b695a2b6431315a4bd192e4f6162c99188b0a32a49f3e942c304ea7d460f61c36f4fcbf8f45ae54b17))))))))
(br 88
(br 110
(br 129
(k 7 5 11 0x14347454888a6c47b2e872527227d4d92a742053e8eb0432cfe1fe421968da3e325493b2bc57c868b470574ff599f8c19197d1826da186d1d3431032792857b2cbf11e5f964579865fce415f4388a26422fc99564a1903258e89d3044b89dac8837fafc658975f8bf3f8bf318a6a9c5fc6d1e8106375841bad4e18c9b9d89d4dc23d373b5fa7e333d)
(k 8 5 12 0x53493d542dcfeaa90ea51194197e910b68f11293a848da26196ff8e89b182e13ee2a15ecb03fcfd0e4cebe9b0fe51d5e4553760c9e222dc43a6c5b96c1f47d96c4496f154d8e918d06af2362371157afe2e4bc8f107033cfe3a895b9fc2e9121cc8316e93a8e89889270feb783abc26c7b2dc4ce3a5b9a622bf90a548c91993a2a0fe9b998830fe9507f4ac555e12aaf14e232994dc4656464eb05b465d7115fa7c51d299f9fe16f073ac26ea20bb153fc83a6c20e0eb79f9fd96a9))
(br 146
(br 129
(br 148
(k 7 5 11 0x20d1b36afc2752b070835f852afe3641d96184509b49f9538490748d9625d7e9503fb2465c8d2a914d828e0e7d20e4d86d3e965536d1021fc2a4ba7f89564a6d2e13a5b1529b5294d0819fcf43f89fc25929b3dd0ca593e48d3a26c918c3274af52d2e2e277457f8534feaf4ce0f19)
(k 8 5 11 0x12123224ea1a192718e49e93090a730d1f193ea0414e849ee8614d8ccdd7e970fa0cb409f69a4455b0feaf2767629b2707d46a051195c1c26d19278ae9fd3a1fc7d5788c919579f58f2304a9b56e25c36add3605d13d3621d6e3b0b6939273ea058648c50cf7110d71d0af3e8a6c243f8faaf3da04a489d748ffb090e1094a865585427f5b9b5973f0cb31d5232e322a48ea546d4d832d6f113249399623d3650d360e20ea91439e95b8ecaca4a6d2e20ecb3fc294fe1753626d6ebf0bf50a042730748eca48e3a9527d3a2bb3b16e54b0c4f56e47b2c4d99257d112134d20f61549430da4450ea920ec94a840c25437d1d22551a5754da1d267f33))
(br 99
(br 101
(k 7 5 13 0x51dfe95032a6411a48caeba4ae7ae98882567a7f848526127d09174c4424622244fb8cd1e9a7b109a78a3c444651b39ae87d57c438afa39fe96175094f45487f2a623479f8a787f2a67f110fe8cc2667231424aa422bc425528f2869a424a1369092527f8a4d36127f1f6a93e87d222549573f1d2af46c5454833964a9468a94a92f56c1f9fd5f07)
(k 8 5 11 0x3ecf4748bfa38549f5862a5073b1922ad864a95182847b0c8386d9fa0e7667102204f65386741849cba29d1b4911e4ad1aa9276539b5d24a483d14549474cd4546d7464a120833f42410592849fe873d15f8482ae8654cfe671d4ac444fe76233090fa3687d9f86d849fdf60ff7dd0c97a2a87222076425c32b109a69098cbecba8f61a8427c5f92e7622e7f11a817d88ba0e7088b97e8e7311a12a469ce9e7d10270a8e835588314aa39479ec8484859214ba1651ae920e51e4e424c632484c6507469f4f6af))
(br 84
(k 7 5 12 0x1331572783d342fe7e8d87f619461068ea5427c41cce9b3f91b519f4d33b07d5f94f74992526121f64226c97055c1cfac993814a475f86d4dd862fc36a6d2a21c6186d4dd35d230caf86dbea6e4e7f17e0da9b2fdd2979fc444bcda2122922551a5112a4d9b67f151078483e89b36c44748fa534db0916f079fcccfecb)
(k 8 5 14 0x518a349dce41c3dafd5e7d0b78d88f5187f0feaf5fa844de224462a838a1c550710746d2d5e51c99c1d159389ec44e1133839fe23a9708ec252f3388a6d7e0a7478a72fc9c444f64fc73a764e2134346a5c10773975364250720e4544ea133d3dc9d967f6492f13da3a3c99a925845d4c9fc9e89d0e64ccf60eaf16db08708db3da4a0a2bc8d9b532bf20e2676d24e39e67614e94746c222ff4da5c222a4cfd1b4893a26cfa7f9eb264249c73a344d9158dafe2e950da9094f1c25bcfe9273850c652e9f))))
(br 142
(br 140
(k 7 5 9 0xcb22265ccc28488ccd7e9f10227d5f1725e25e81899fe45d27196ff9488888150a0c47a5ecb0cb84cde66c70fe4e8da2bc35a3d021fc9d06d44b0652224a7932870da3eb045fa766653475a84368ff1d4fac15384e9fe6d0af93ca43ac9d47ccd9703)
(k 8 5 15 0x4fd2924e3848a91593b2d2a3853e1152d887a888193b2c70b0d8f2b0da53895cfcaf2228984bcfdfe5f4ec0cb4ca1cdb512124542bd4e7d7da47271fe4fcfb196ab40903b8a358e089cfe86c740cb708f2bca70e1619050da7f65b1c26d7e9f95dc45794e26d3e32c81c9d8f21508a1a349b95f130fe70cfc2bd6e7f865ce51b2bdf72111a10556d5739abc9fc45564ec9f91b113d8a1444e10eb12f3f50e2213224cfd5e9b5f83aebf090634ee4e850feaf6084286d4ccfc7f8af9da344fdd63ae0a9b057b053f84c9d972b1d660847d7d237f8bcd7c5ae864cdf4e19fc0d2b3d))
(br 130
(k 8 5 13 0x659fd372b18e4ae2b4d13e48d8e27d367d065a6e562fc8ab2c4462a9b3e8a3925032228ab1d1a9512327e1573f3ec9c658fa4fc429f64ea163865a346092729e1229c7fa59b46589f4d884b1c536728193a845388aabd9607d1cd3b57b2c9f94b15f3f918fa1ee135f468cb3248da64578af9f992c10bf758af3fd4e2073b3fd0c40eba4eeae4dcc99f8af2bb032d73f918c98ad7d3627411ac144de460c249c884a75828107f65a76c993a56573d0af8a83ec553608ac9d967f22a9b4e87d4693d49d3e46c32d5f2b2364268649c97959b45fa56a1ca46189b5b93709d91b2dfe24e4eb2cfe5f8b71365bb053f3d8191310619e932322627e65cf6467d0ff9793d05399c7d9ed26464f495c548394729d9723afa3450883d351a2829b93b2be0f6d12ba3d34fa3053f20627cda7d9ec9d8ee9)
(br 74
(k 7 5 10 0x4a49585f9365b7da5215eb71827d4251a244246221f582fbaed242364e1f4a4a358e44464857db653078b8691f49d29284a3656e9091cfc84a26424c99fc9c84b848891164c84659924251132cfe32464c4536425c32b2e8af10957b0484c442e2c96090988cad1b3d)
(k 8 5 14 0x3fcac41d6e1fd7f490973d9361071b2ddd22125350b2b8c89b136418834eba5829f276658a8a76a6a14cb95895c4c9793b03696e9b272167e8314d958889f506bf24e8486b03ea9327a68b748c47cae227f9fb2dd2a914e3e831a9ca69f4fe30448e92cb0a74ae13114689da5c42a7c1234d57a3c659b4428c12bd1a890a7609514a42964694894c1c90853beca1dbe9327a697d5e534c1107a492127d06af9d9f6320a49fd06444af11147b2cca91109319494ac88a5c9f3fcf429c834f844c443ae9b094b9b4938870da54d35962be0e7d1921fd5e106af8892b292af84a35d221484a0c44612633840be12295098c842a3c8370d343f99620c67ae884a5c21a0cb632c4199c32cfe70cfc7599709a69b4418859087f3850e27c40a0c9f825b2cfefb1964cc65c9e9309a69f542c7))))))
(br 83
(br 158
(br 129
(k 7 5 12 0x1ed5eb307fa2d721ec4463ab946b84204f63ae1211149cd64653a23a5145b748ca4e4ae22eb11d4164f235c88ecac91840bae334f09526cdd9a9c24ad1b7ea33371d210550a0c853791d29f05918eb0734aded032760a7ca1927748a08e737758ff91845ba582b7)
(br 99
(k 7 5 12 0x8b045c4d731108d48916104ad1fe25f25b1a12952323a86746a2a9107fc4ea284a25964ad4f121a3a562431599bfe22ab1056082ad3449dd6831c2748ff12775a060a8b5092b0fb84a571507ebec3dcae6ec10f6232aba7c8c46bae229f033a447ea24ae20d1a48c38582426af2b3d8ab2467b1f8892543f9b489bf445a34d23ec8a840ab47d829d28b127749ed5ec9)
(k 8 5 13 0x93aacc1212306668d8ff3493322a454ff27659cec916e3fcb73491122239d3b1564846e22ab24e7f91d3fc49e3afb24edd40b2c3a9fe1c31346c3e9fe9713346c2bcffa0c4d12fda68af0af89d0488a26e78ab25172113513550c56ae46c9ac164e455332360c6698aa85160f691c151108d73cd5d60a182ba44094288c642563a2560aa48b922afd73887091c14f67550899d7c3493645a673788cad829f08dc445527cd21fe872743fd46939f5c239c918ff54637110e9579ec03786fa5c1656af73a151a0fe7d1d2508a19391910b2775a7d82112eb2ad961faa7c6c105424f67f93b2c51b9c4882046f95a25fa173133a51a24e7ec4c9392746cce22cf7053eabd92b3)))
(br 138
(br 149
(k 8 5 11 0x8b232267115c88b4451915e88ae51ae1121888a7c456612534c24b36589553c0e30965cbd8eab12f8988944482a85164144692c8b1ed5e10534a2c97c65823051141433888c769eb311a0da8f5088ea0a8f88a2d72a514220aa120b1145845a0aa184882a272714b4939c295fa82a844a95a6ec458248449d17051114383d9f60aa15ca7c9091a08d37ae451c94d249c8b10ea5a4e7f046a56ef4f4bd962b4a7a4311738fd11746a8c2ccde4893a46ae44698e3f47539c7b2268d45ab55ec9)
(k 8 5 12 0x2dc93c1413645cce2e294a689b8ba364f111175b90e1432be5317aa8950c94a843a84dd8bd2c192958ba6e92192638a557c5c658a550856b24fe2b4a5579494fc9e42fb252282fd93857ca4b095e65cbc234af94884a347d94aaf15a9f93d258e14d3a5122bd5b290ada08459ec9f7dc9e431312774843a2c9f12745a9421dc24454a65222ad28aa59d23a44d95b278891b73b262e1a4e1222a50ab93b2c4a8a2b2c5c902af56b264244488a94529fa530ab2048d3252a11b11325d34f1218888b4255648489abd92ad63c94948578458af46d1e531315e65cbc4f822d5e8d27c45d1d4b496381a5428b0d63ed5ec73864227c55a3454c6c63bec5184fd2ca38dbfca59960ab6393f4d84cbe6b19))
(br 148
(k 8 5 11 0xaf46caec4464a8c5494a28e5608940b052afb07f2845294b4fc0c75966cb439471915e2dca9899c20c14f94b2b508a314aaf0896396ecb060d2dfe51c0e331d196576222bcc77e89f509235682bd66890579f58ead8984e91a44accb6927568ff2be87030af2472756b1dd305097549172cdce29491a36414a395acd5e39c7f9ec21c953f4f6ad1fe3a44aa5d36918194b3ac25e9764aa475846abe96b307b649370b39ba46c97fc0d9615e48d43053a40f6ff4a884a5596324399c459a555f2b09f13e8d2954b89865aadd3190444d64452a7b648911fe3f11a23522cb55ab58f250a15b895256a14f92122259aad96dd)
(k 8 5 13 0xe746c75c4422d92534458b94eb252e09f45ae54b2113e649599a8a927c4ad1e3053f4988bec22cc1818eb0654fb04a388c644a8a58d90313e27e06a532e4209f52c0e32206e91021facb45c84708fd449569508b90a7e22dd20639c74c0c81b1ccb2128184bdf7190fa39d2f4ec2596810e74f89093a8b8190363a966a27d0970884a1c54b1ca3065a2e064658ee90d231d3e1565293427c154d2a55c9d51721888c71364ec0c39e12212953a473c86222748b81a5c445ce2760640d8ea564c947f850912b909f508a1a2e2265c844ab1df61829f2948489f819ce29eab65ab465b7414b03458a51ff031ceab90946b995873a7c73cac22d4a51c0c81952cb12ac7928c732c22e066584d54288a7c27e9f0360a1c609035ba8e331d))))
(br 78
(br 138
(k 8 5 14 0x30c50a4aaf1921c2a1838c992b9c44ce94488c9c27d22586494ff12f465fac35c894a0441472690d29b5090744d25325ce20f051d23a4b9438b91fcf63fce90ce7fae4d2c96582e6564d897bf50770b0c5b60e3264ae78ba2c0af95c155611682b2c57c5d6e27ab724a9fa6c4dcaca08ff34883cbcff4d887107939ecfe1a4399ec9285d489fe56cb0e1146b713d37892cfcfe9b83b9d92950a11427b7093b4849f8ff1307f9ec14d2050cfcbee11fd020e19597ccb5592539c3a5cebf242b952865c645799642626758a32272b8ca242f94365ba43fcbe1ad2e25d9657ae51ab31074acfe6e87d9f5861f43d9d6386ba1ed2b2b1fa43882bfc8cd65160d6fd06b3e9c52f2120e566566e8fd9ea33355c935212ad09595a2ee9081928b7849d2bf7384ae0ab320a7090c46ab7231c24844895ce20f653caf2b7ecd55e9f)
(br 153
(br 129
(br 146
(k 8 5 13 0x19647c744a4b98eb0c10ec35ca3408783d2c51987210a32fe731d5ca940d6bf5189fa522fe6b2b24e2fe6a6b61887109a5a428f13f43c75969920e5293f27f1d1ba43cd43add256add961bc349333529e4267e871ba2e54aa30992e54b2161a2c951293741ad7ea56191d2b44b8de05f189c4dd9a9d6bf4c91920f21121459a48ca42a508b1d68c9ae7a8d139a589fcd4a5bf57f1d5ca7c4666a5184397d4247451ca55a14b2f8a14385f3eb0cb78959fadd960fea311912f1d9e8b7212835196c1424f6133f5b89941bac278ba28cfe6b5fa045189b09b7fa5e422b5021467f10e34a6c28e0e3acde27f3534add2ac9)
(k 8 5 12 0x14d1023269a9729422eca2041653f6594c644a85cb844482251ec34592720e95ae53ea590841986e10fe28d162fd1e2648b5291727a51d7c3fd3c4ca058653c9d9473905b389328f4fcd632dd08b24e51a058612a508c140c248917e21d969918249ed76156856cfcbf304acd6c2667ecb0c14fa567a23c3891a970977f97e26afd4fb049e9feaccfc1ad462428f234da45a95721d68f172172a513e26d4b23a7a1c15a9f6084787d4fae646a31366088326c7e83893e4096d4ac1a7afe331d))
(k 7 5 10 0x11d0a361a847f8ff9e8fd8c88cced424f464c945bc1dce25e2527f5b9330765843b0c838fd9bb9e2e8b0ff45d6e41c8386b65a2eb7408b97082c73f4ae0ecb0a32de0ee764a543fe360c328d7228d7f25838252a33e8a35fc1e321ff251fb1990894ab4b90a35cc945197f090a99c6524d5464d4a35cc1dce9f))
(br 129
(k 8 5 11 0xa1bfc22582a18c3133431825092ae18e861d6c30d036d2b62ceffa6c85fa83cf409f9ec9e46e91d65f93228c418834dd3ebf2c8609f430cfb4d4f50245c32cba51c9e3b1903ecfd0e52c3fa04d62042dd5a2dd430520e102ad102a19fa1c8609f59cdc40a1c0ff352cc15224dc2052b2310e21d2207d2867e8740b0ca588ca055a0ff8cacdd299658ad136312045183dc24a9a45362446f5ba5592133191864ccd45b87d0d2489c66a9f14a23a9b1fc34b0d4221c4d4e2519fd326d0712dcd29506928684a64ba122c328d6e39cb741c359665d12a913fa057f25)
(k 8 5 12 0xc324a22441a957eaf13f15afd92b9c1a41a4bf731079fa1d863a464c95ce374e70e2375fa3f50534a84c910525f079383896f079fb2e428b024f2f4b91341d5f671051372557cad560d2a320e2bc698ea0acb0fe57c5d6e4d4b74243f9d23ac83a967f92b2d92951133a5ce27ee74c89a8ae8fb3592c1417c82c967ee72264f64aa16189a902af39c73bf441e8e4943fc814ba8636c313628cfe4748da56fd1fd5ea55f892a0f3f3fc0ae4960b233dabc348d67f65acc1fdd241483892a0b07389f5860eb9fa37250fb46e6b19075c1cd6b75f8958e2ad0d2e911b2126935835a8d6e11b75c95fabf7395e9f))))
(br 63
(br 79
(k 8 5 12 0x3f4928ba7d3a4568652b4b6119899d2a941870cfdba85097998a93a506116e90ba5b85d459a5bb111c210ae18c846aa5d2116711f68520a07182a2dd2af3e889aa4578579ece22be268156888ba4af223094a84abed0506d3895a8b50b1c2c840ca50538891abc57cad292534989843ab5424d4e126aa5142166923f4acd2470c9e569a8ee320c73529482ab4569068d74834c443a62e3851195a148e8591d289914d2a16e93d2845096446ba52ac1)
(br 100
(k 8 5 13 0x1f6fd0ae25d9624450d828d83acc21c6b4bb1c39caf8388ba56a37ec9424f3d45e1231d17197212433d7d890aa23fc4ecf6fb2233d9f89b05f8ba8d5f450819ec264a15e59c244142fa2309428a965b0c20a12424a6abccba5a345650ee795ab45195a41c44ab6ca1231b136568838d92f3f13b53e364f4cb93c158612e9113d22abc164d29d90707468379ec20ab49992b41d822573f88a5d8e46c59a6ca5069529b441a34ad0cb50e4e2b4a1cfccb95c1516e90e13d85bc1dce12545b2c92d044164e1965d849ec26e2e44656e756865a2c8d909212c783d0441e7e26e56e79e845d47070e73068acb1ce4fd973d3a51a95)
(br 82
(k 7 5 10 0x2fe530716647460a2d8f13073bf51230488c14d3490d211a2533b24311619f5532512b0837e9f40bf61cae3685548891faaf03ec6d0ac35992b276a4d2c187139d90c61b041f51a2cc225fabf3dabc899421742ec4cd28b63c6446d360d72b0fb4927e8327f256186d1112367e1228d8db0d6629e41925a88a790787998328db434ae7e12c5d1432093f32a46bb1130516e9)
(br 91
(k 7 5 10 0x1973f15a224912b5968b0fb88850c95462b4af4588d3ece911b51afd2b17065ba612374bf464e931865c64e941d161a4474d2cb908ad24a74c4441e124a4a0c9636bf8b8359111b64a2131174b0c8e883c84e988891c4ce946b2e7ea9)
(k 8 5 13 0x74946951d244ce954b2c54a3225634b74998849ed8f25889257387b22644e3ab303497c71102204899c4d35545b1d4246444c1032b57cf52ac746b844d9271d22b3116ecfc37622ad4883a4cb8894669449251462349fa6d22e924ae78b9091d2830e16086096e767d0877da2412192c4522ad639274143fc2db2cb28d1d22250a25711a393517f494441a64a8ccecb60d216d1b3f65a5c42922245c24449fb7449e232534a6d662268905d5f8899dacc8ba8c8491922f0942894c95cead4083a91a7dcec46b2c1757f111fa658cb0ea859ac6432d167d8bf928851968b2c2949b4ea0db111cf13408cb2cc439490ff9fb2d671346ab4738971364593c8d91626c7d92a1c46ca656856d248349612224fa8d88ba552c3)))))
(br 70
(k 7 5 11 0x32d828d89b7393d0f65f32d56524e9192e78ba5474837ba5137384fd2e6765aa495a1244546444ff107739567fcfd2eb314a11361b052e2ac4fd2a3052e25d8612b3dc25573d09faae12e98887fa1d96c705295747027cd51155ba58e1cf131ec748e94b87122e83518811967b17d1c74946575984ace6cb23a424be7111751b9c74add2aaf)
(br 82
(k 7 5 9 0x39c6191917321838b91728b82a144fcbe54ba418663598619cea354831a3c8c97c348699da22b945822cd2850d72711622cc6fb63d34898b331c7dcec458bf95c45731d18e31c8b1213d8c734cac5493f546776d13f5586f638599167d3dd25722ccbf116c716663ca632fd)
(br 100
(k 8 5 11 0x12f3f0854b8b94463660cac46cde9387586f2be56574dacc75b1c4bd0e44c3ec8999d16a33191318665d0c23d16a374873874ccd86971ce39e4ea30ab45ade7a6d25e5952a28c51ae4618cb2083884ad0cb665a2d726393861941a1a2c22d87175bab45252f638b9117472cb5509157859a44cf419084f69299847cce7e8ba2cc77d84454331cd251cb348cf44b9662bc51890dde8e7b13f2ba772f45ae656fd)
(k 8 5 14 0x599a41a6424aabc2cc3f4e28b34c1451d0508b90aa4ea20a51a2c5191d4abf4d31104be57091663acfd2e1a55ecb0e927b1d3a90220422d5b214f454ba622c70c79488898e2431340a3c458dd5088b359bc63c64889663ed8e3a5161ff11063ba6666d1f71d3752e2323a62e8b51cd4c625c3fc3fd0b213a81d267909bcd28b4d845ab4aac742427d47428d0ead89a0552c3232749193750246c74a2c45a26819f839d7ea30fd474d2af1fe223076e8ff898579a5968b90861c440d64aa2dba30c61a2cea37445b0d03070a3618af8ebee2eb7)))))))))))))
(br 97
(br 123
(br 136
(br 134
(br 151
(br 68
(k 7 5 12 0x8112e245411063f3795b1522a4de2a69e83be8a94dcbe630a0899418b9414de9724874a5cbe7704d52927828a25488cbd4be8b132264be2e44dd24ada6b4115a91be83a632990a9559bd173313f122a9122efbe84d4ee7b2fbec5260e5267e146770b69706098eb656c4db06aa6f93941514429413782a5575d458ae99d3693d6c514319f536c10aba08832835d2a6c2a4cfddf3b)
(k 8 5 12 0x9f17683149464c226562970998c97c49ca94184d4d877414bb3e861b483ea5c3eac5837d0b9264a5269b28b172172d933854a6c41a3373116135962a53697438a931c529b28b0a965a5c26e7e5284dac552834c84fcd426c976c89158c948b55ccc4fd3d4c94917c9fbbc9fcd6fa5164afb052d85492c2d99f93d5253f8384d9567715aa4837b26aa610ca13f6113e9b9f84fd160ed90a9328a31bcfa4d8cb11b49292c10194d2a9b08a9aac1c32d6ceeb1938990fa6113221c4199d36b12425567e1dc995d8993089b58a942653624e9b3eb05df3b))
(br 157
(k 8 5 13 0x9b2fcd9132b114f51a94999622c57f0723a648b0b2d550cac96ccfca78b7a7c2fc9fbcd366e294711525697538a64a78a926e7e1973f1025b3e846a6d4f38b641b4710fa38a94fe2b53d2374f46ae63b511d29987b6c899b2464994649b2711973f8e8528a53e8d9b7a7c9b852aa4fabf8dcd40a92b9168311665aac1c4da16291b9a8e9704d982cb419474b9fe7e07d83883d2522614f858a44a8962a51ec4fcfc184de5253f075fc9c15727b587f658990994dc9d8213e7d06f458549d2264c3274d99d4aef04db04adc753517283a6a21506a90a58e9339a860c6d353e890891506369ad3452a435b549fe9e15283484459f63d85c92f27b59fe7e46c8ecd41fc9c7d9160d645d348ea90c6349069ba6c8e91d9a937939367b5f86513f89c844691727026ccf5ba2a7e0b77322cab93dadde89)
(br 153
(k 8 5 12 0xb645a1c184e2ab2a21fe37132942329b8894bdac7ac1d161373fdad074d8bbb644b937510fc12e25cff4754a642e632466c25883fa5e6a1326117336ac4289fd3687658712b422e321664655a7110e9bb599c38936cb0ad388fa4646183a7d573f15622e0e2a75b28ea32a6534a3d454b1b3f8ab2a654448aad4d52c6c4b936122ab52c1cdf4f0a34d828cff5149c5198c5ad531b2929b84488952a16ee9ba69075dc27cd63f97744dac4193e2a31345c6c4749f928a50cb25bba6d32bf)
(k 8 5 14 0x16317e8b2d65fc745fc944c91a14aef9087b32d21a9cdc4bab2134b12fe9a2fc589f43e859a5cbf6cc948b9a897163251228da28bf14625d960de973d92444a2ea61128ba3c9ca7a42514a2d1e4a4f42c5df258194f03f44bbca295b254866efb13f7785fd441965dd442a4fa5fac69a5043f9ec25cfecb3be8f3f929215466e2fc6f0de3d95b32cff510f65e50a1ec8b37a241fcda65ac49f83f97e7b22d0a17e7b58a643793e4948b9faae4f131772469a9388729e63112a504fd36d3191634f86fa7841aea8d438b3305323d45f9ee9b5113e4149b09b59afc464c29f248bf17f192f87f112f511212e878c96d176b9b8185225284c984ca2cc30a94e20a538d445994a613ea7c5889f1f9378eafe6b1b))))
(br 86
(br 68
(k 8 5 12 0x1ca99234235668e86f72c9c2e57e4bd33ae86126ec77a9cb1910e1ad161fc4399d1aa90fe27a74cec6f55833b2c48aac246765096d0e28a8aa0497a6516ef1322358e234cb5986f29b573fc4edd28d5482acdf2f55dde464252a9464ef7aa040ff4d5153228a7a9ed1ac711a6f728a30f540a2c3fa645d819d02cb29a1cb0a7a27b13a893d26e7177819d0ebb2ae33571ea17e998cbfc63897d7455a063240e4e7b8ed4c48d6605b46acdea22c6749d5729291c5443a45df05)
(br 63
(k 8 5 14 0x2e44f9c413f159d87103f3ecf43ec550ea910e1532377810e368b32d6621ee518f090a1a1c9ae93da441c50e22c81a1d460d6389b4949059f91b599f53ec909492359a6ce221427e854d9b55222d22304de3ec5312538accc14f84d9c4929258c96645a44f6e104a5829f3088b31ca4927464e972acd22212639ac6597d528d05f8a89eddc598855188b4f8e49ea4b0927a2473f1b525a4aa5c228c5190f4dd663be4632e7e244ce2ce86391668a877c55f64fd9709125a4835896a20d6859e86b1762aa94382f93f9da2c9da7c9d8c17d9dc4f96c608f559b2e52811163fd36494a1bfd961fe8b07f934ae9b87929287257d9434a432d5394b950326ec711650ca1b961e40df61c57f3f3d8929ac0b5ca4958e7b1ea929d29f1ea31e4a74827b94c73da6e4699)
(br 48
(k 7 5 10 0x196991154892921ee55849bb1d327b166638e51c4de31c1c4ef639dd320e2c746aac2fa0a1027777a8c638e5708e54683bb841bd0f708ab46b96324a4ab1bc9dbbdd204f639ec728ff3d9dd329b0ee464708ef29283b84dec9428991ca2ccbf191564cbbd02071639ac82905429bd1a9f)
(br 93
(k 8 5 11 0xa948c1f55225e5f3889fb842e9f4246e1279c536870454baa91c2a13e87b1525d38a2c384f6384ef82822c87549de5d8aa441dd2221e8b548a4ae43baa4a21494658e913da342ac43cf538c1d1640c87a2c278c72f93f22e0e710ce5482693d360fc97c8d8e6d438e140c368e2e51238c891c9686c73da648490326f238c8469ee7a2a417e471972887890c4d567b15287c1c4884cb95572392848e9250aa43bbbe2a81)
(k 8 5 14 0x1753e8d05ca2dc24d8b9469442151d1453631c41e66b3468c9466ae28cf67118e1165d3864224ae110f278bf1c2439c5671906f46ba5ca911c22cc40d36513d92543d131368709b2cd0e10cf63bb94ce12538acc8c91994b952243ca9a2643d1324e5165acc829218797f0745a64938f570870c94f53884596c51b2c5186f4fb8445922871eaab8c9292532724a81b861240c38ca47ac2532810fb21863bed3e1c5361519fa92a3a269dd344fa343a65e21c37d2652f583937116bf43c5fc0d1359892a1c92a7e43e9a4d24a8e993512327a81fa7c9b92ca44d89b5993f8ecf6464fc9fd1c4f5299088726e7f23102638c764cee2aa9)))))
(br 158
(br 119
(k 8 5 11 0xc1123599742a4ab8c29959c749784d9332f9d8ab1568310a13c654c8851329f995529b91bd4598a4a454591848c8e2ae924640c89acc9088510a9932c8e3a157238aae421c8d7488742821c8c48b2c48a15562ac12d157d9fc8aba53e031e3583491831916b43996a920621c8d91ba5363ec25f4934972c104dd65193a4c323519f42269f99d7632cfb439194749dcbd161968d54821e92548871d29936c8c464fa468633ed234c86f15c21e46b328985364bc74a82a6cec4cc4c489d24cc8d5640d1309a9dd5623b35409854689)
(br 84
(k 8 5 14 0xba6903f25cd22ccba9114d409331d13627e9b4c8c9428236b328d9285a48a69c2266c33f32bd4107378490325c2ee7f23488857a8a694da1bd4da1334bc2426d2e20691a326b59a4421c7f10f7f48c54ba32cc712f40e120e58e8c9ac3788b23663266919ad6612c35a0e55419351ae910a384439441c9a4da0e440e7ea3acd2313b3593b3b93b429967f2ed1a21ccb2144ec7265a363a1a41fcd26d11b48e9248e7e8d8aae451a841ac46e1f354395621e43c15e7f234d9358da1c21aacba22d9227c4d9569727e2933b9a92121e87150fe2ac728d748adcdc8acec40aed030bf2187d9374f1dcfe17f033d60e21e358fe698a91d462cc8dc5417325364d2488454d735468fc8a915266879fe6b3b08391e6b2906f48aad967d1565186710f84a8c4a4ab65dfd1a89)
(br 154
(k 7 5 11 0x24499099708972cd225d4742cdc213e812774994828e669f10a4fa667fc0c81c76327d1324ec4dc0c4fa5c4dc9ab348827e3618e4fdc676918aba40634fcedd2031a7e76e9414d2475324a48ea64419079db1c7fa0e264709ee7f035da848389bcec1f68333c758e416064142451d8da0c2adfe3fb2d6689)
(k 8 5 12 0x65a3492c744f92546c4c2864b23226658b91f53e48d362e47d46d2426e99cbc9bc8cda26e6d4c84489a9b08ea2d724949a993f8c909926ba4459761ad3eb911d5589b33a251ac71464943f9325d21f3b4d85b116225328d0d992a6c429254dc85661727f2844869a7a8a1234919429992a6d8f4305d4d85ca34998182aae4508ab48974919a69231c63d0ca103d9be067d4082850b3f1128d1424cd571428512e439be0627ca1112559426763a063b1911d409290c764a3492a4690a65ea40c46cff571763fa2a8d5c91526c5f9ec5253617e9b3dacc5ca0b033e80ae7b9fc0d42e1))))
(br 142
(br 140
(k 8 5 12 0x10309b99d744489b9ecfae52062262655c5f98226413e5eab529ac5aefe2965e9f99da49bd349b89b956612a4439567d4f82ecabacd1c77877d76c35197c8c2a50e5455997855ee3330baa94d8175b2b90b1549f458a255640c7089f97ccd822245465e81854cce469b08938aac26cca2a5622ec5da0cbf448b48197655813e6665339853225c5552e712668926c0caa944ac5965ad7f1125983faccdc72c4c2d67d4bc0cf73f)
(k 8 5 12 0x2fe768954c4c295123be5e38448c54c5454a24caef9b87f2cc548850a3329fddf2315210f3b77a2626116658e19b8ef1de6d13faeaa6771322a7091577885224779b48aaa6763be5efbaaae4978c70c714ae533a246385da0d32e1121284894293f10a893891511290ced334fd96a92822648943864a269a112ab97bbe9e196890c7418fb6113f4190fa9d543089faa62ae11625051214152c84accfe46ef9bbd44fdc20859fb8572284cb20d5240cada474713689891a6dde1367140e6b3f4c871166bf17241051a053e2e51a1c5322e438aa41ece2993f896a206d50a6440cfaa9589272469b11626ce2a90bfb483fa5c9f9dcd42a49dcd57e2a4714dc0db325))
(br 166
(br 68
(k 7 5 11 0xc901ad0c4baa615c6fa1ac68a51c4d8d33b1522a4efa1c8e2ae90c79b915779290dee531cefa18a332d52f526a818f54d51959881022d0b37102cb10a65d4e7ef55482a646e941411554a14a391bd5de7d24e64a0a0c67b2ac3d95649ede49e7781246548fb1574a3232c6583f9ee92b31d2a8923236ff0ee519027ba1b9410e7b948ab99b1c2051591bbdea8d)
(br 62
(k 8 5 12 0x92b64386871502fe76e90bf7fca40dae9588811b5b32716220e1edb29728d031992c0c3388d528bf0f687c8d36464f51297a8b992b2ca5092b04d29b3f8709965281eec26d48490921289c537256caccb48e99f8bb0ff81a8ccb94852a6c99a77211573489793874dfd4b036c8672143a67690887a8e0e47588928a1b2e521968d24665a6d633f7a84d9b45f8bf3a6423d67f3b46c7a8912c248ba67f238aaa44a64a4584dca51574838ca5924949aba448d3651ca42e5462a4fbbfc54fe09b74921519333ec466ae26dd303bfc95b29f1d26097226ce9368e93d451c6427d3534925549fc21546494f54651649491c65364da8854a4e2a4e99da347a925548858c9d2a31f6524a93a6763a52191a6d624d474ac4a9172fb1d22adea2a4e94dc8e2aef)
(br 70
(k 7 5 10 0xc78384393f07598c74a5363bca520e9913272a529b5dc94589431661bd1727a792329e7f8a869252910e26d0639dca2a92324eccb3b9fc489194181bdca295de414dac64ae92462a49186b93d262a4ed0792ae48c8a93f8a95886b246ef042a0ddeb1208c90ef4c9143a562e516222ccb10a3a6666b59831acc4914b193a506a9268e54a43d9de3a5ca0f626e66c7949ace2f5)
(br 54
(k 8 5 11 0x4286341aa4156ef116bb051639fd369909f4084fe86a538723291235989b4fb6434991549793bd32396362cca91322f29b9f8caef91891b2448d66812768d94928e46a98a870de54909f638a5265367194bd4288d91fcb120e714181de8320ac4494fe419c53626a779ac7a9b23d41fd2e77a1b2c50ca193f253be469b4c8588e29b13626e1226e2a455ea7f09a3884da95628354ba49da862a44b916859f88b1dea31c2294693fa149d89fced1baaaa62ab9)
(k 8 5 13 0x2429917e26cbf4889751aa44cde42ac9e167810f61feaebf10d022ad0710e3fd5c4595552d915227618c87459fd2226c1ed064dc9d6227ca1c8ca3826d524fc9e76136a991a462a2a4319321fd5248ddeb10a550c6cccd660f6264feb14dd3c0f6b17284da767f122456128b54afe4ae909126825ce242aa4548e22a50b2192ae44c8c7388991031570826cceac885648712c5332377bd44897e48d520e14c8c44d8c748aa4fe204a91f73514b036c88309154a6c24552e9588c713663ac5eb19)))))
(br 174
(br 62
(br 154
(k 6 5 10 0x1f6295622c458e7e81a6614f23c1c819ee767194c9420f3ba1a4ae90a51ee524a5067784fcfd031d3332c64b19)
(k 8 5 15 0x4ec50e42fb14390ba497a46ef059d0d7277c14918ca28c14b2327a6d8246d0f4fc4dc8ca4a46a1cbcf6544a2a2412e8d232a5a894544cbc1c426d4a26c8d81cfe332974b94709de45477a96863a48aaa442384326933b2922244d1693b528a50b13b94a8922e862a5c32114a294c244b944fc282694db0676ef979191425253665acc2329b6094152912e519631855a8d4a2c44321998e127ca1b949093f5b1ca5d943112e59fd247093f50e7619455d0546ef91bd46c963558ef818cb1c313a190f1b2e1162ab998296073f0774d8e92c55665cce520b1558c1708ef38686396531314627d5733a38b113e3a5566c93f58ccc50cb1908b177bee5e40c4fd154da52c102ed1c861dd033bc5aa309b338b619e1e1ae0613626d466b729ee46295153944b9695291672d0c0d238ca5ca45642e10a914ae958bbe7725))
(br 70
(k 7 5 10 0x4543894309dd0e5f732874f26854ced1b8aba4448a50995db1ce214a26dc27112f156a5749433da249b19162548d2276b152899d1c6f20e4ddbc528e94d99c1058e1ed32528994daece20ee54b1c31d32bb0990d3518c832ecb3340d3ba79fd7325)
(k 8 5 12 0x54cecef20e94d24839de1df2f65ae48d92f0c741953079dba50515b4c949142a98a94910626d8f4309b3bcce45552136a97d9ae5e3242ca4d54d24132b3294c25949b21998ef25e77c8428d5349918c717397a46ef24228ccba4aa422c8737859a6e0b4344bd4a3877c4d039f8e10a558bbe7648cef102e1c293b26689b844d489a2d422853643c5c87b70c8d32c7136708a53f8abb5a26142e191acc0b152cedd2277234cbbcce1ec8aa2cb11b28120a4bcc73be76a51665c61e3bcc791a66861c4a11722e5961c4f5385367f026e76a5748b965a0c1c5ea1b25d5ca1d5325)))
(k 7 5 11 0x2864d4949de1f66b438aba40e1ab96745d26522cd5219635944548fe589f4729493688aced2335a6c4b8b149e06456774f748359774f08554c5573251ca50525208a8aa43eb95d215274936c71d20c27d72a5c4d9ca7b0cb99a36b31620f681598b11d365548a377c8e9248ca494997b1c97a6620e86e5246ef1025492377c5512f5)))))))
(br 142
(br 101
(br 84
(k 8 5 13 0x8d0fa3a84d61ab11d4ee2c4ff3fa6c3896d0ef3ac3d0a1d4854684c89f6d27b4117256942ff4583aa341fe1e063afc3c808eaff89a8c1fe7f1d67e9b36cc49b937a3885136b19093b1f442a844be036b9a897cc45e517139fc5413c834c85f13f218e299458772342f8774685f1152fa36520ae5f4ca2cd643c94d4c928ff115a58fe9a1f459949191fe9ba1f1b31a34feb30fb2f887d04338e66a4d5037f9351fea5ab51a3d48ca156217c338f53f863369c425309a9ab5021629b0a220719a694d26341ba82bab67a1297fa5f3106756d35028b37a2440853cde9fc0e9a09932c341961b3b97880a4a65212949c41b4ee40d1b38a648a9479284fcfb3b9aa340e294cce9e4c525819bcfe2824923512113551173709297e060fb1386d343e827a84ba7110d4c4e20e30d22719a693792cfcea97)
(br 119
(k 7 5 11 0x324990be4dc3c3a8754d8b14393dacc24a6aa287cec2c4fa1dc9b132494b687afc0c42aba6492f1370f40e7e1924fd729d102a10e24d60221e519fa64bf31043d7e7e204a110e2750145a6666b326a2866e1619bd1c55a3573151565360622c64cc498c06764dc97a77010759d99ed616c1f50227a9890fa6a046aa30ca1f69b03064cf53187837a6c98a85173b3184f503094ec9893d3ec0e7e89)
(br 159
(k 7 5 13 0x10d113408992061a84a5c49492d2e2624b1372842cf425cb2568fb25818595642c92f9892fac9ec7ad061a24b1329649626e50f692c36a28d03a9327f56a5e0adafc0e4b2720697a1a2847d92cd44e9ca2ac9d09d84a1c729744350f3599855a975d394849cb331321fd0e2744e8714b9d45fa6c0eb3191254366a1123fb9443a5f0d999590da1621d4da5b3bbfe069b)
(br 89
(k 6 5 10 0x1250873307210d0313046626b92251a15a929254f6972940a74408829f64a2348120b254ed3c2361a49492cc446d36670f1198184cc6e6aff)
(k 8 5 12 0x11b26697c043da2a25e5f270898d828a25329b040a5e264c5161943ed729931860a6c46c4cde46492cc4a5897236a28cd341d4de4ecf64dc89d7e628b8784e93c21d325198c26eaa26497058c9d933b3d89b25cca7712e98a2e5f0d2264ce4a18ca2c945b64b33ad9130ca117273dd64325127da6849536c1090bd5254bd6c928c923289a6c4cde1723ea5c0e287988c92069b550ea1d532630895357d0eaa126e666fa794b26335098c6517137fc0c0ff254b8711eb519887d6082fa5f3112e46b063225c3aa757243c5c9ea7f12e183190fe9b7a89b25cca4dc87226975cd65322b61ec96469fc52e7a23662811bc4687511697378fb43c46a5c87a269d4099cad84b9ea81609f512e5)))))
(br 141
(br 129
(k 8 5 15 0x2aa9884c4ea850b687b79413b893ae4c90c2850ee4294299328a1385ea2a5231252cae450a4a246a154a1423572c11275c95750a667a4ec7dcf5311f4aaa532724644d293faa55a4a4b7a9454c8d369f15a94a4a4942cf2344e9b3103e95a2b5128da6856d1e536d5497f09738a64266af259abfc599254b84969b270fba9aa6aa4c4b91323ed72973189b297414c54a131494994baa5fe15aa9137011c22b552304e1a08a5386627137d3c2250a5882254a854d892d349dcf5419386cc9492aa75b24a1c662854ec496b656d0d2832552a666abf)
(br 134
(k 7 5 11 0x4c8a0a5d528105f549724ca9453ca5aa5029a89b2654b310a55cb04528a54c8a55057229552282b96089b0fe870a940c4c226da2e4daa598a143890f4495b1622b6b151932224995299425cca215136d5495b4ec1054a58a0c529c487933102a938852a150689a8bd4519624d532136991c8750be9919244d333110f1164da62bf4caccca1565fa8c898c649cca26a8738a6459a6cf6d9)
(k 8 5 14 0x4c8dea5051a254a2b698b6532ff1120ef574c89991acc295b24a5329f1535994145855bd5fe5353b1fe891933d8982f93e53cff570f552bfc2153e7fc4d4614af54c8ac9123f9ff13569133d47a9b29b04ecbe8998a147a90ab11297a8d91232bbd4e22267756a66daa913d5c8d91168508b3790aad98853e630f7ab8427cc1264b913e5b57e4caa6260c626dc2990894c4c65287f4caa49e8949c446c942c51a9954bfdeae508527d42554a50634cacc87ceca08b34c8997fb64555525550e45676365c22cc4fbfd32a19884fa8407538bfd0a28d42a926259b664b35)))
(br 151
(br 157
(k 8 5 11 0x38451bd426d330122a192e198898a66029f0aecc5723d456a1eb9a8892a95363d49b19287a65c2c721ee50adb7a7a516023644ca953629626d4a9914ab9182554e244962c90de295325ca144493ed993c348099224f0124f0da9838a94648b14b83b9954a834c8b90814f66244c349b9731556aa41ea8b648a1116f55289fcc49f8eec9083ae88b3ba941d66252aa61a077a8a244d88b286a3318090d08b1ca255aef)
(k 8 5 13 0x1252b735136ef0719abfc3bc4855a9d458389df1918e3e9532512e1c5214c89960c0536a1055cd60225e1a13e90c0426d0144c3532d913d4853286858a65fe2a28908972c3c58c369a43d0d1168914d5651643c52a0d36999f86b2ba86a6d82f514a2c3359289aaa4b9bfe3227c7b0a354aec8a84f10e3a95710f014cd958e2644c9d53e1dea326e5db85529b50935142990ca9089b7f8714caa5b223292a6c4c44dcdd5321262929fee5202136993293d2b62aef7ac8c51a4229b1977852a647d15289182448c19284f932c141c65210b1a6844aa6424c43ba6e970d7a87127c26603210879195798843a255a4c44c4c65d86d27c0441946224b2674cbbd42fb))
(br 146
(br 81
(k 8 5 11 0x262778ef509eb371df2726a3bd422f6ff09b52bbdea0ca98c35b3331426c8a136667131350a5b6d7c4d54a8b15b528bf29e977fa6e662c29f2fc9718225cc13189f2fd4b5f93c0c49ca94b82a55a9f262bf409312c42b8a95fa6d4a57d3117e811522a50303728ad1b2bf0bf4d8b1548855ca961a1dca15a4388b1b4a62a91365fa62d99acec388873b93b4f887bd5ca0a0d9eaeff136206325d821d635754d7e0604da94cb5f10ea0bd4214ca4da85df23)
(br 76
(k 8 5 14 0xfe6b1361dea527e4fd3680dac1529b9fbfdea1c4b34045accb0d6c99c5c8bf508ef1de9aa6e024fca10ea850b142aadff5726e27cef508a6c3deafb1722ec639de5fd75422a50d6cc4c4386bc78d94e882b1c1c4ef0d14f5096932bbd4a4cc8690d5f90d5ca14458a54db644fd8e4fddea1b589893e77c04568ab4fd8e205ca2b4a177c4eae3943285fc9cee6cc34f73b1b2729de29443d36232f5a5cfc2e50a2ec3aa6d42c70a5c3c62536ff7ab94a8a66ef3386c9429f09f4db1ca8bbe020d6ad1df012142670f778ff9fbd49f89b38b65532310a1c4fe2fcc60fe4f1665fd04d627f23246fb1233fa6c7d901204d61fe6d3f86b438fb2ed2f6b2995f04f2468d35a7c808e21b47517e6b42a6c598fb408a7cc53f9aa46872961ae462b50e2a417f3f299b4a54d9feae3fc388ff4d87f939443fc04f703)
(k 8 5 12 0x2e6062333f3d5669d0949ee0640c4eae676970fb4a446ae4a609eae51b033d6029f0c7087298873dc0ceaa109f9c606508b107d7ab86320921b4ff38c0ca194a6c425de2cc7091946a6c4fe0694a7d824a4164ea164e194d754221b3b116439271fe3ea353f035c923212898a19193f3f0851fcbe2148b1167f59a3426d0e21cea3fc3fe7f5798835a35662847d936ef176284ea52cbb46cfe464f548a1123a3a9653123819df571427b10e45855a34609c25486d3d4d63d4fe9f298bb284f64f1ea48c3fcfc7b818424f703938b31430977a7502ad)))
(k 8 5 12 0x7b089ae67ae50a55c96f64c342e6de9f9c24d852ae61a8521a2b5c28c8434fa891291029d56b8427e969fc662609b3ec642dab4518ff24e9f569d41370d8493107ba59373f8ca74939368938c0c51a3226d3231c52a7f5146420d36993f8591069b1464d9f56228c3eccf190834ca6d12f5135508f57285096c2d9323f29e7b818ff0fb3f8ff8181f632897ab954621f191019ad6c3391340cc219d127b13f2d87b232e17aa74a1599351018c83f469230a11ff31819cb130ad988a18c88713d9aa86023f2dd2c56a6a4d53751864cd6033b4f9191ff330fa50cd43f863448fae5050c6646426663b0f57293e10f7ab947aa7e46831c24cc70cd5660e18cbd5ca21cff11a9f2667aa62ad9be067113209f4ca866a234298b26f81c053757)))))
(br 130
(br 141
(br 134
(k 7 5 10 0x8398220238a6443d168952cec5ac6cd26b20e299103a0a254b3704fa966f5114d9d8d92b33b206919ec9c5d85f92e8b27d3627cbf085a4a45593b90710a91196c93e8a4b64b4a929109b459676b12f3b859c3c9f4d98c4f89b81a94e2364b3058a16da43e7628c99085349edb267146122ad98d0a7d14a15d362776d0eea54cafd1335)
(k 8 5 14 0x1014d956991ea890de3da846c8a52769b8089ad4e0e1eaa51eb071fecbae9f450d321ea891fe9b3854614f52ced350997ab86ba9d0d91b24e8c6711b24eae64b4d252389362edc2ad2ae29452a157e53c91cdc3fcf5c217f5714ad9094d5dfe1324a4daa55fcd45f8df2792c0c53e8691923a483ea255965b942941ed43350874da6ad91369a9234a52e43a261e52470cdd270f6a512792cd452a6b535f894cd44f5ea897f84eb2ca48912d6719aa4640cb97f8d952c946ca52214634a67af53facc26dea50892a02ff4687f9fcfa243013d41f4a126aa36cc954a3253526aa32a2ad1ea5098256cf40ff57818bf52ca11467d9ac96529f))
(br 145
(br 86
(k 7 5 13 0x8910f21e7ba48a372d0d2f0e597e04292e5a1ca44d9c250a86bb094a6d3e15b90889a4d0d66f504fd25660bb3bd241dca113f29a4a6d8f070a1b887d4249d9fcda0a194bd5664a41fd23712524c929b88a5ca49936a6e062445da34489fc5089146c0c509430cf0f143469fd22b3a4c9444a2a1429197836a1d3ba187f2664aef)
(k 8 5 14 0x713bc3ea7c6c863cf54224250bbdea99077d0c9493aa1808a1bbc50913351122269ae598877a24879df4340c43d2f4da867a4c4226062749792f1373f36a644fd5d4c8a344db5df3d7ab0421d634d85c8b94289b50c3c488b593d361329b50cbd8e3d49acec9b0fa55949142c1202994dca53f0700b4b251a6ca21fcfa13226549389443f9f4da136a127a94d4421536c127e42a060873867a9b50a658e11a4b9422343f9ed3ac126a3d5fe03bd8d36670368e27b6cd0e7e99599070da7728c4c8fa3647da89fc5c95624438cd53a16cfe172c128c8184f9fa64d68d2da4286d4058211a7108d2af299ac05329b4f80674d9b44188d19d36597a94209d9fcb2085134ce5193f52cfe9b36bd4a1b685948a65df25))
(br 129
(k 7 5 12 0x1315688912e4f097379ee1b2726226263b0a520a294538c36b23e90d2be8ba69fe4ecb14a22c7ba585f85fb65473517e1c45fa6d46a59087b2842cf02d94a4253313043e894cc57e5f51cec264f626226cbb2151a942526dab8b990bfe6e2ed4b0fe43dac4386b288fc4d89b2866a7b1321ed4b0d9f826db25ac9b16b28d3abf388d94f5423ecd4284f60daada69b26f0993d93b1de9b172bf51a964f25)
(k 8 5 13 0x99809ea5d0f5449bc4c9b23246f192571927d4498c56ca49385098e1eb309d4c642e5112938a33b831a1c5c86f44a2c59c9450946132573fc9ed6ef182658ad09b50c1d8e0fa525430725e0c9a494950852a3572671292d9f60ec78a89b22abb29a939292e6b26f1dec929a8095d7a9314059249c9b325463255b2f21e5a6c2978a1988225366f7a897d6d317281beb629a7d31a25decb90877d342654a2b4658cb4cb24418774da02a577cbc1bd125e6c2304ef6589fd14609933d9793f112bf1b27d32c9a9c45f85fa95326cd460f27868c13bc1c4ee5ca94364ad4d89b0558d67777880bbd369952c841b34d9a89f1de9952852d34528976cd861b272ca4a494a354a31cbf0e255c38a953f299a8389b30d93c1e4b3b))))
(br 112
(br 146
(br 145
(k 7 5 11 0x7721e85146a102faec7f10e253094d93c439363d6db4b56cfc28c2c67f133b9290a35488d20d630f7ab9426e0e4548acfe761ecab22a46a6d0a13d4da6542c71ea4f5b226c7aab4feb30b1282505629914654c55ea3043e91a5195b0f15a51c4e92ef)
(k 8 5 13 0xad30456c245558f070a9569552a60f472962c5ca77860bbc3d5cb1941e8e1f45193e98872f50ef50aec3e90a3bd427520e90b6502fb0c73895a20ead7a8a36c8c1142ad18e6c9d4724ccc11eae53786b2fcc70b65f98f5d18e7b0fac128c1eafb3949ead40ca410b2127e6d4b9296089717e568d90ff3f3689fb95214bd1cba1634d09f39662ad378c128436a7a3fafc94877242a90ee1ee7b494a49ead4089b1373f0813e973218a8810be5588b234a2d24de077949f416e7a7540b1e0f3b1b22cc949b26d388a341c27cbb28e1231c4fa1e0f3d5083da8c28e9250c3c46e5231d621274fbec58a7b33a4828e52719dc1cfb35))
(k 8 5 12 0x2464cae425e3a91a7d608c117ead1835f12227e9760c8c5c85c9bd5a149554e2ad94cee26770d61ec9f0fa9b07b5193e758c816d3ead0651667d4fc6637030bb81a5e2cc4ccf45489977a0f4d21ebb918bb13e9b29e9748c136999188b0bba4c8e3622c41a644c952ad97c3ca389d21e9793647079085893a12425e7f4d3eb0412e72b067efb0569849fa75ca638608ad30841a044197d3ae57dcbe322b4262ad4fc0c20c3e9851a40d23a686d234918b69863749568a3c6cc7484e30794bd48c825d92f52844c493a62a99da424666a858384f662a127c1ea7d10ab997c847abbd464649f09b63cec4f89f48e7e1471977bd58315))
(br 127
(br 146
(br 129
(k 8 5 11 0x5493228cb12c73d44ebf4130628ccb9e84bc6460996a7e0d1a2fd094e834a342852e56cbb46cf425e7a12e466be69469d4c61c42cc9a38a34a787f2e8cb2a8cb17e4669e4d4883285fda61269afcf40e28b5fa75333512e232bf1f4ea5a4bb1523e9d49d04f9f553414687d0fa22c51a6d527f26a1c55259632751025fa754a0475489b5dcf41c5522368b26d7e75045afe6a22e329d4cd3458a7a9f93f4589d0754b9467d116ad5d8ad1671927a5fcd6361173f4dd960dea92ae2cea3c5c8c5fc6d3729)
(k 7 5 11 0x44ca694d4daa414a8dc669b2127a38cd42a4994d9192e499237419084ca6c418c62947d4f854d35671b9a9fc46ac44f858ca45dcf49d9a8849d49d2c48d93a4f4bb4ce7f29b2a84a68949329b15a5daa407f4dd0532e59182e89ea9b6794b9636f525213b418982f8ff292c42830f45c4d5226228e126d08d119469fe1eb308b07d94929549fd671b9a84e932b32be4ea8258c4e42cb))
(k 8 5 11 0x9b156ad484304534bf1b8ccd49495a908c127a6094b98c6e6aa11292631346931535290c998c4d5255d31252a6d0c22cfe4a53a46636b39a84656158aa642cb0a5ba626e5236294a69cb1b9882b6473f8a84cac4348e24688da1451a35521072f4dc51a350240c81a25334d8c826c8555ac448e829990827d5b231971503e93f46966321528d53445cdd2165c0c4d8998084cc06ce2a453696103550e367a3c660629f3d90c6e52f5))
(k 6 5 10 0x3a4748a8a7c30ab692b31d256b1c2e53e16743808a4d44c7046cf4ada490126f4d9da7dd27f1092927756aa441e5241d6643c529fe8615b0f01fe52ad4fc0c2871556cfd524c5def5))))))
(br 93
(br 136
(br 119
(br 138
(k 7 5 12 0x2d656cfc9088954509519090d244cf69b372b209b3766f2133c5c2e490972a122ea94581f6c6a94d8a91427d12f8295233a2c8489b1f4ba9174891116548509bd225d05d45a128105c99d168d5687d99c7f07d34a128d5183eac4a111afd11a2361317479091366720aad21225e67424d2a32123388d5686742484c154647146234b14792f29a4de93053388f87c5d132b)
(br 158
(k 7 5 10 0x8d12b748e154a6c2ad728f07f748e94791d0ce40d169b569355ca64226ff153578e93b2c68b90846ab443e8655cce990cea39590344c7f99c9c913a09137fc74546af2f08b4c95751d4623c9d99d5130caeb61d22c63b030b1415fe415231320a31d3231d5643d372b9fa24338ab3187499cd22c41bd364bd1e5d13747cd42b42ea3d172148870884ddcee8f21219d0944a8d02dd)
(br 168
(k 7 5 11 0x56c4c1166915a9989c940e2ab898ad7dcbc2c5364742863b254c88e9851f2b2324152f5062e22c990e21c5072f0749dc3e9ae9a264e325898589d29b2044ca2c9b8a3879167d95a9458874a0ce211eb917274a94479d2b13e847c6502dd2822648f5d5058788e9174df06b11576ecbdf6504a1d1cff2833b2ba2b60a2b63a08f9faadbb2f8995d53443e6a43e9add162a9c7419d171a48f58bd65689)
(k 8 5 11 0x4bce923a2b5ca991324d2064744cc9627651424cac49585c9330d9088b1328331e7e2e47a9b49b93f92d36ca284c2106e9146245d2631471758a9474a12077559f437a84b11038ca051e4bc47ac4418fe1fd5a2c4ab47cfc97903094885ba32b2c4d16dd1163f91713f52a2d6e394a0c34379568d4790311f2b1f72f08b2a56e4353313359090f5434fe991228f5892f1fd3b11e84b749aa421333f1332f89c35d20ff9c9378197c4755a6ec254689))))
(br 84
(br 68
(k 8 5 12 0x4522c41c7740adc8695a2956f21102568775bcbc1448a9341bc9ab70a22e509268515bcf51a8722a9486d83a320679fa7a4d7a82f8a526d049186ac44ddca26e8bbd5ce4755b7d858c6d03a79530c68397e5e474a68f54f56f377f852956f523a48cff0987a8c378be206630be81a1e6e0bf3f3fd0619c9597c31cdc918ad97e0e3942fcfc277773fd1e070d52ba44aea223452ba4368a5b0962b71771564b242b75297e7e51455a948d9be5e43455cfc95962102ad849fc4ac9a42483979bc535d2ff728a6d1caba572f08758cfc55bfe3b13)
(br 56
(k 7 5 10 0x4969aa50e97a87a95a3fcfe4b231ea3d4da1ea4fe4a43e874d52ccc7a8749b50d4c8144fe48e5e9b52d441fd36264435254ca6e4617445d344cc360ed91424c94a21dea1367aa6b0720e811ea21a94fa1b4e5087928a1cfd217aa655a3d5fb29)
(k 8 5 15 0x13d14621e4cd950e6d043962b716319348da8324a2943fd366d41ba41f715468917490712f8d9dd46b906941874a0e5d4588b40a841ce5f21ec74387d9378da1d3621a0f587a1ec24d881379ac16f2f46922771324948d9bc134527f4d9b4121149b52f206879ac4f60689a1e7f4c97e4608d1026d92ca49f91a2044c93f1f709439165d2344091ab792cf60e23a8708b1d8fb43d0e911165086d12153e0e87976928121e95a5e08b87d241170f1dd0eb928a362aad2324bc7fbd4fb8a88d1026d20e26c4390c8792f21f2183a2c41cbf438a9755a24a4a632ff0ba349fc2e9233fc3fcce3f9b4d20fe87d248c8ff3711733c954a9b0fe878fb43cbe4bc4d8be6783883cbd5125f1b8aa1d4641c4fd0f1529e1066d107074d90748ac4319152066345a95d27d)))
(br 114
(k 8 5 12 0x46932ff07fa0cda4347fa6d32e91194c94a25ce915174bd5fe4948d25246a5c74891c0e327aa651e4a44a5332114a14a6d7fba53671102113a1ca5321568f11355943545ce99136385512ac438874db9d326d9f92f26c4a64a44e32811439788cba60650c38cbd2989a6646ad04b9744b8c6a5ae92909fa5e2703044d0327a5c4fd2e7bae9a5c226a81c950d11327f2981c65027d1622530940881a1a320c2811d223d633581b7448686869512865f53c86cbe560fb2b09ba94fae90a574c660645c9491d4268e4362f6f07b4387b8b81ee9323bb87b4743dc5c7f3f20a416924ac3da3c958f61627b47cfe1a8d08d1d34d5689728c459fdba2b48d82d0c8b9171bb339fc66264ac7d06944cfa07b4de56e97ad45fe89)
(br 69
(br 137
(k 8 5 14 0x37456a644aea2a50dd8194d8690d9b856956dd8b8992ba90d0c40c916ea2ee1b7a3c5594a494e91faa12948cc1d8e09926bf61b2f24a234469c58e3a4ad5b8556a2b92b411ab94bcf5fa2568ec0c8b93da6d4e32ff0b9468a15692515a8ea86a213b63d7450ed34d29b4716e2de0e24632dd434425072b64a4946d6ed9492843a64369c438a35050e2dd638b911b2b86d449a25d2b1721566d9289986d8420e874b87f2dd4add6c83da342adba810d655a4470a844649a0d64d5c8e150a64359421fcf65b9a67b3f07b528a3c3482c5d322b448a3a71242e9a19432075d0339a4819fb76321bc8122e8e8675de1a991ba1ac6f86a956e89)
(br 129
(k 7 5 11 0x12e8ec646cc34dd0ad92889868d908f6cc942269f079a929435fa375c32109acfe1a2de4a3f4ad15a23cfb2594c14528898695a256d91432907b296527d9a8dd1bb59097349f632e90ba10e6d4c91a5b81e92e7b23cfa2644c9a48e9bb5926a1ed1a349f63228453eb69729e4ae1edd7e848b749fcadc33d)
(k 8 5 13 0xe13f49acdc1d35121e6e137514d49a97e7e1c4529fa5f97c344ae5e26d3709ad6e0b0d243334acff1713f376a28a8ad3d8b926c6b9e892cfc1ad7292c565e0a1949598acae0a2a2f51ea5cc544db749f8a8ae5258acbc9d925a19256c9498ac162e4f45b9129ebd46c9eb1b2521728f8acac4ad3b6e9254fc1fcf65bb746ecee7a5853f8ad0e430f07ebd64211bad88f2de4b2126a53d8ee99984bc463f49aba572c714a3d52e4f5732195bfc4943895a6b6384d9b287868991ac9a96b8cc367a0be6926443935112a597c35d251cf51bb350992790d3fd2e9b10673ade4211e671d34322a55855a3e0b172a2748be544e91d34f47846c665f0d9d8e914790b748687fccdd335027bfcd2439ce15d2187a6c15b5192a1a173358287d132ad10eb99ea365707)))
(br 99
(br 68
(k 7 5 12 0x19c23e2e20ea533c842ae76479090a28f87cbc2656553cce1ba9a97e424260647440b743766b210dd1722f8dd31cfc40c26873d87a1c1fe4d46855529374353211a4d0be2a88d26cdd1e20cff33ac48685f999062774317dba1fc518192b7fba42668108f40b74ce1fd3328309476860973fc24a50adaec744784ca3cbb88d9b99c5291f173fc36a313)
(br 56
(k 8 5 11 0x464ff4bc8990dac9c24d6cb3f29a376cb0909974943979fe1491890fbfc950d0e99a8e97a90744cb91fee992d967e11392a9a6ed9613330839ad1a41d43568a1c26264d5d23a4ad235ea25e677e847c848cc1c95887a1c24478ad439d33f6eca47a9ba25c91a5699868f53761e15b253744adba23e0e6b9784ca954d2b4528da8d1fe9794afd10912b84ca502dd12e5288f51c56a1d330d8981730786a65d351)
(k 8 5 14 0x10726c07b24a3d6202e9365f0724a3790722b053da3c3d87b35a940ee6728ab5728d1fe125b7cf5294791927ab9129838ff92ba68a1ac47a0cff9988f15a3d98c3188f3d8fc3fc9b749a41ec539790623cad898ad7d9dc41e76294698c9c2439f91525edd38456914175733584a444b840ca1c4dc22947821d1e27f1330c641bb13236870956a04233133f8465fe839350620d3606d87a1c485f64cc368f72b7f9fc3d855544e60fc9a934da8f1079ea0d724241cc6d8785f9186da885f174a89b64a0a67f898fc3f5253d8a2c94da4d56a642b4ee20e36a64898ddba9bd1e43c2c4ce6d0be44c89bfdd26912e1373d83a650618c44dba25d074ca0c7e84b93d6e8db1370a3d02a1)))
(br 64
(k 8 5 13 0x384fb0a1709f73d1c29fc4c15a6115a28e3329070a852f3d8dbf44f5424855a28c47a866a2c447cfc588a111eb19fcd4fb251b2146893e847c4ca3566322331b7e88f0a38c985c2dd1138c91952841a844d55d5b9fa56d262a3643668b4d0aa7094b350b13392247889962675290f23c479fe38551b799d467d0909626741a1e4d51e264a8c4e9aa12b64a21e7f0fe4255a910394250f41a847e889956326c909112849dd5a38470c25428f6ec5c3f43bd44fa2b52f27e2f963575bab11072badd58ccc3ecf44b8b183d463208773ab53223c9a8de146dd41d2b03bd46262acd67b479c41bb2f10e978c9f5b22266f0b17d852ddc43a6e678982dac62e7f07b2f9076e9331dcfb338589ba8f8bc644c8999e9331333d4390345c7b5888d23a12cce7f51cd44c852c4ce710717a0833962a50a2a33dadd130d)
(br 59
(k 8 5 13 0xfd1fa749c50924b1709eaddf62261244cdd0b7a3bed1f6f1354951e48dd23867a2e495a7add4649da7afd8dd3c8e8a13a4e7928b10b1468c458c748e81c52f3b4768e1a67add8c8919b32b2271d0ad43b75c211e25c8f50c944bb7423d2f051ba1f52e4a484c15433d0fe2d8e714a971d892b9c94a5cfae99acfc28d1212e25e4689a8951083ba49dc4ea2b92329126651dd206f41dd33b9a8910fea311320691ba4fe48e673f5b90711b9fc1495a2e246b79fc4ea28952837a6c135d2376329108f41d3626c4793648cd5d229483b76327d122748733e83d9ba638c8633f91b45c9792f5299c6d5ba25622c4a89519a8971134b90f1b37ae420a975c88738b6423e26207079a81bd06a55b8673d8b11c423c879a8deb922e2c67f1395a251b0d)
(k 7 5 10 0x4f41f52eff11249489438992ddd22848ba260a8f22622444d261a8e856a1c6cc5e4a1ec890a192c145c88f3ecf4438fa21c21c8f219f652e99a8a126b1d09b47b75c33f08986847a841f51311eb99ec749eb75c21d2991728d1724fd368709b6ec5c295d223cff5193f27a4db850e1bc7f589f66b1b))))))))
(br 130
(br 119
(k 8 5 12 0x106b7978b792c4c3a5622b47491d56c0c92a564952b47bd5333d08b5c85ba0c3aa3d422273d1355ccac4f51e41bd5321017a87f1d23d65643e068b4da642de2e8989980a84db3109b52d0f4c9d20a14cc5c142e93bc4ea2a51722b456d853150829516b91624d8fd48855a3d16e9122ad0671fc3ea45d20df4956b9c3381a5d32f458849bd1e17c294fae90ea8f5c8275099a9d4749f546a195c5454d3d8e8a52c6359633b886d06a2b78b89ccfe0621a9eadc86a7b391d222ca1157a69dd6f3116e3a4b79d88345542264ad8991a4b23ea84728a3528835b9deaf2f8988ebfc39c77569bc2855a2c33515b5704f536679aa62e774c565689)
(br 129
(br 158
(k 8 5 13 0x12b1727a8f595bfc4ad37af9372821b4fb1b7f84e6beff08d9f5d335056c6ca2b744d6c7a9d2132f5256e94792b46c95a37594ed421232b46c87cecfa264e910d48870bd532592363fd1b28932ad1134744d5ff1baca844e935458b7bfe367d3d84e56d7fa6b2b1fe9ac6d134d21e2ceff1fa3f53b0f95cc4748359ec9aba4da25cc727474b96be46c1fd6e1f49d9b944c7136264ad5bb95fe11a5bce61f2311692923495d21455a475251d292a3c23d232122643f5c9ee4a8daf923132172992576b2ea471b7085ca6411a975c9422e5332504bc6d725641a4fa973f936e99a81b64b5f06d4cab44dcda244f6a12247a86d4c91b132869d26d4d843646772655a1fc77449456f3f)
(k 8 5 12 0x9d26426d32295fae907722c7613f47ade3a117254e85254b2b2af317ea847a9d246c4eadce928a242464a3fd3926a4ec95462836d1fe438bfa6d3791cd5d227652a6c3fd4222d4b2b7e9f43684c89928c8c92a36be4949fd6c4891b28d249883d9642667e6d928e99bdbd6e525faad0f622f4d478ffab848d364a66ef51370d24694ba41428f5b87d4dc967e224a11327fa6c9a844a366e8f8d88f11f1b05be4b35748e924686a4a9b112a15bcfcee26a99112749ec709254da3c1b53626d1744add16d9))
(br 114
(k 6 5 8 0x46d733d27e528de46a24568ba3a54a2b5c246874c8c8dcf4568ad46cbe927715a4bc44a64ad4ae2e286b91322e67e44a52ad43636e7)
(br 99
(k 7 5 11 0x172a512f46c8c23ce19f8e114afd97c4ca88a59785d1faa58384854a4c8a52644ca360eb91fa26e0ee934cec8382530746ac656f5022cda990daad099418e920cce49656ff14a11e87d366a1ff3d495359587d099a89547f874cbec66791c1d361d49c9b4929231166d89a65c2292a523c83c3c4860e23ec61f421f15a68ff909a5172b0a5a4c4dfaa1)
(k 8 5 14 0x2b4b716fa8a0e8f296b18b98d94b14a48c6d6f2f0749229b5b935246b76c8918599c84b9edb214b1b16f2374ac4838b72963614ab7898e991a26a33f1b214a77136998090707b529dc52b65721cea5a9483cfc4d9faff1fa771c24ca3d4211ea11422369b0ff4da3602997a9312dc7f9425cc555a1fc3d536ff11e2e4d94ccd49d8996c8a53badd1226cfd15a2b5730f29a36456b857226e0e365ff2b15a83949292b721dea0998ebd426536a10e147ae5b21fe54d329b12227512b780c6e4214a4fd12b727f0727e4ee3614a25e6b44ade274905bcfc2de7b0f44bd41d4269fd3643d221d2a507f4ca6c26f1b74cd48784c8ce4d8dadd12e7043e029b4489a89e9b56e419364d27e74a6a894cb661a8b)))))
(br 142
(br 129
(br 159
(k 6 5 9 0x6eac49ec8c7a8b99e8b14c45ccf66a9917250a262741f4f77d58850b9ca907b50ac5134cc94232812a64a0f709136dd4388ca0626ad0895653a5489b38a4a2248f0ca45d432558847c3e26b7)
(br 141
(k 7 5 11 0x46c4c534dda3bec56e622b7315c826d35aba8e4ae7089898e16e86ed1df68f1576c93d25eb60c32b388a912f2b5c891cc41033d4d6af250fd50cad4648c97588fd25e26ff0b128d126c826cff2308d9eab5522a425e56b912e25e822648f1be63017e89b3744b8fb91ae46c9ba25d235ca3c6e9bdc34f)
(k 8 5 13 0x1ec0e4da40a740da9d989ba44cf7171ba409325c919137318b92912e2fa245c912773e8a51ec9a97c8988921b35479352f9b4814e92345e12a307b4e81ee12812a67a464dd252b12a49eae47fabf090da2fa754615ab928450a744ea34518a33fc8cc5cea212a343a041ee124eac51e226ff1354ecc489a944ce9e9729e21cad54c8d33250990e2b990875406264c4970f6464ff4b94d87c4d1e4d4264b94b95b1734f1ea1eb4f27a5cf7212324654256a053afd117ada261c48b2854a10e650daad113369c440952e510210e6d0daad4ca766253498a9aafd6c38ab643e4aa9406464844f6665f13aef13384aa451822e3299d7e271726289ce512b7)))
(br 80
(br 119
(k 7 5 11 0x4cd5c9d1bb0912b7fcfc4597222c45a9495a1f3f4c8754fcb91ea22d4a43e7e9927c84528dd103691756e112c74c887a0445d02fd0ca44a6516172449d443d8e99159879bc44844b1d33211f63ee1e8147c4c4e4da2046d2323fccf3f05b9ac250619c834c89299c3bc5c6147ac46e9353b837572849d51e45d2b19d09072750809b4ce994484d5126e93943c875108933a746e8dd87c2502a3)
(k 8 5 14 0xad10f2b4e24d446e029b2ea64175fe26626fd26a878b90d9404ba99908a50fd4ca3c295fb2189892a02848eee71bafb4fc3dc3c8c9197e9196c8551cc4f232d95bbfc494dd5692943c3b931a8bee9e1ed318c8ff43db24050f9da3d0317162386260ba831c313106466765444dc8dfe574e189cbd3221e90a6d5a4048b9ff2103ad35022569990c4dfac70879fa8b4087f8deb7037c3c8abf5028b8987e82fab62a8b2e83b87fcacbe44d0f40a2546a9))
(br 108
(k 8 5 10 0x4049a9c24d843d4c894cc6c2254a3fc894cadc44d4a1ea8f2264065e894c92511f193fc4648f97a4a8dc0503170e24b8ab1727545858c6e2611b0f5b8449d446cfe45d2f89a05461138da2491844c5e96b711291cd44d89b2261e234872b2b789a2d330d246899fe48cff90838c5c959362fbfd25a892f25697c4c0fe2f9c51240536ff8d82c4be83051bfd36714c817d32651c43fcbe27e37c4eea1fea338a256ea9)
(br 115
(k 8 5 12 0xfd32a8c3586d43a645b88b087868ff94923809b5323f446cfea3549c47a94714680a065221c22d4b011ca4dc9ec3636a3549f421aa324b29043c8e1a77c2502262812469790f0d3bd32095bbd378aa2c3f91aa32524c52b2fa6e8754ab4848977f84f4ff093fd322127f0fe8d7792315a8d5488dcc52309ac34fd52a5c3da1245d1b7ea34eeb908b778be45d5a3bc3bc8d6e286812124255211b37d461aad43886c3c989fe25f0d3fd731b25e4be467703ba96022061e1ec84d6c52ae5013fc5c7fa1e56e6a29b4126b5b84bbd4689)
(k 8 5 11 0x11b1727f11f170ad8dcfc5889ca952f44adc46e8e46c19562b79f8a52dd5597aa416f0d97c04408c78c8c74857257c4ae2a46c8b52cbd52fd15a11222d3f54c4d6e2de0208b5488b5ca95faef0ef396322de5221b195881f5ca374ef3ba8c7788343d0e0c6ff272ef51a3411e778d8479dc3bade9ab1448a5234711213692546ab42951652c1550e449b51ab70715284ddfe633e8ad1f4b143838c6cb14488d8a599d4a7d46a8d5213626d127f242449171fa3c1c4fea913f2c5522a67b0f1fa4053d118275fa712788926e28e3692a6c20d4a48e7ab7728a32c552ff117908aea74a599844ccc3f667210b744cf53658bbd32f5)))))
(br 112
(br 129
(k 8 5 11 0x232f522e4f65212e89d1d3d8c92313b1912e0fa6926498a2d3b217a93d28f17212a36ece41469aa5e3227f1913123d46ad948871f49d9314fe524fd3b91ab49aae67a1634729a235469ecc48b83ea5ca387b9ec8e9f210b15bd1e0a69b4e29b0fab19fca5ea123211353fa8c44e321eb3729b4f90a3c17287918569027f5188726b6f1225ca12510a28147cf5bb1b2264a5ea29f1b04ed3e4248652f5243134b91713d47840a769e2762f2122e8da57356e84ea428f13b4785ca3c814e8b98dd3c4e8a394c3e62fd)
(br 137
(k 7 5 11 0x2dcdd1ba0ff473e846cff475cbf422caecbc25d02ab63a2e12b97c555258448eea45d1e7d16e15b3f91c24478ad15b2384b9431d2e8b9172a2c797bf692770995484caa5f616e8b8ab64958fa45d5a2b4b616f0f05d8490f4cb1c3ecdaefa68c70e36518e1c67231e535d13d8491794a05ba3bc51aa43bd463bd6f0f8a88b2de879151174797b1c9cc5dfaa1)
(k 8 5 13 0x1472b051b7656a109715b3f04ccbd5b233be4ae701162e50e5f54cc65e3d5258bbf45088d374595dea18484a5eae511a28f237aa5e321298dbd41f4479294da564fecaa111ed99289fc84aecc494a3c4389947d0c9191e4867f257a9b428502dd8bbec4ce6216f19146b98a84ea0422d36b76e845cc51507b5688da1d21459154cddf25738a9153150b74191e23d8eb12324551e13b150fa4ad1547cd5de54a8d422644c87d2e6428b16ea9054a856e2dd17156c8991f490a2c63a2a5188b456433b1fa10e54cc63604ea8e63511fb155bc5c908b1929318dc8deb0f)))
(br 139
(br 88
(br 71
(k 7 5 12 0x11b253744962a6ebbc3bd560ff4d2dc92923357d9352370709b2496f4d11aa6c96470d1563bd1b8084dc8c77aae1b3b2924262a4e840955baa11418d8a7c8c2de7f2911a4e87d276527b9284ccee9b10292c65bb0307d929072ae1a2adba0fb25156dd1570d3bb643981bb297db9686099d9d0146c8c50adcc78392911aa19432e8a15b9de363743ed34a39b24c974638c70b2e53da364af5)
(k 8 5 14 0xab11c2acd9978f57fa342728d448ef07d4d84eb9ec3018a8ff046976027f41dea4bc20e67226875487f6cd346cce43e9ce075a68fea95290f91a6c3fa1e779351030f22a39cceef2494d4ec80b9e72898683fc8c1fe4683cd47aa368d1de9d1157f8ff1fe463bc7f9de6723477ade21a36996367f52a6cad902a192a8c6387ab94f601fdcf0136c8c3d491c3553074d87b508e71def503fd1deb0d44a64368dd5286d12580a32a51ba699d8a5265b214a8d265ea3746e8912cc348392f083a6a02ef3bcec80c0c919de1dd0f438ff3bd06f54d8369ba84a0c1ba7f99d0681508535de6d13222aa93be9af51363bc92dd07f8d90e3bd1522733a689121c3f9df4d9d95146c878ef237ac3512b7))
(br 76
(k 8 5 15 0x809724051951a270321248d2f80b9c43c91c1d2907b89881518bb4d1214a662ad14628e033b50923247291030710f91c05ce3949d083a3d3b21227298189090254c1c4d6620aa8f11e5d509b5b32509acad72172a140e32041a2cd222d72a11167dc0ce783883106711218ca4a1fe0673ae41ec8322e42116832ea854afd12314aa0a24fe2b3234381127f51a952380897c1c5196e890f60da8f3293121ca344cd5b30d094a6d5248cf611b206b74dca4da287290895bd34464d94a55323a586721c1a5521f71b369fca1236729de895189d0fe51c6c3fbf48388b7e883a2d3a41cfd20e9d2c90744d04458a5a3d6e0f64dc1c9f90f435688b142a57eca642f5)
(br 82
(k 8 5 15 0x40a0c979ac2a3199d8ba2e6268d18e6e8374ee830a97abfe4220c2e9dc7393e5e7107f8d87f3d8690779dc94bd4e73e94346d36a90559a516b9266405dea133846a6c2e4ba22cb926dce39c830d2458ef4197542671361d47b4590152445ae47b35949038d0602a9106b92e9de5e038d465e7708cccc41bbe7654542672a22e4419a47b459fe26fd041bbe766c8a90ef49364a12e86921e40b749126c4d915364baa10e23d53a89908a91ba695246eb64779216c83fd353929b4986a242793f0ef6e99d06a189adc7386cbfc7abbc18e6e19c6b7a9b27f46827bbc18dfe39cf57799c80929544adaa36f929ca43c808fc73d6c1c61a406061c4928e5157a92e367f4d89d1ec6310d5480e34d54bd5fe3d5de67086c6ce5a688db9ce27f1de2a4319fc5265eef869dd12a3)
(br 70
(k 8 5 11 0x101434f5202869eb072862dd43a58d951856cc5012e498b665f15092c4e062ac80c4c5692589c0d02435035c8a33d5b27b10e4be2644c89c8c4395ab79d8a32b4808675b9b32f8a8a1a8dea8927298a32206ad405ce2b62a1230720640e0f1916f017e85bcbca5c4c89c0ca594628e46e7928a911e919155bd2c808e211eff55a8deb291fa2e53a21ab93688f2741dd726d21a2830d5ba26962e5011ec54a24998b9275fae7152d9978389b418c6739448e73013bc923bc8f1df0d38a254735)
(k 8 5 14 0x2a420f334eb9c47b646e89173899c1d2b508374aa8f6c9744493a13d42245fa39ca91f63ee7ea13fe0e36446662a147c840b6bece2d94787d225522dd3a871ce22b0f439195087d9c47ea84d91b51e21a1f436ce6021393ee1a7739dde4913a43d4515b73c261a7144a8c465ca28c21c9e3fd463651f07142519ec72a74479466d9286d2a421f49509cf15568a31ec83ab48193340e0f1914639ca18a83ba44f7257e847a84d96e8509c48f0ee22b0f4391ea3152225035182aa3c47a8d426d0a320ee738851a856e9d1b24e844e8707034c860eb750b7440c838c8e714951a862a3ed4939c99bfc55a0650a3e0e0d2a16ebf422c9e0e26ec1c8994b51a869213aa323246626e518efd819431093f4e32f1fb0f122495467f73ab50329)))))
(br 115
(br 134
(br 154
(k 7 5 10 0xe93ac248088a9dd6e91162518b11c4da8d01c636a3548a927e7174a9431a76929621471b4067241c7107f9182354a7f8da8d522369b0ef494da670fe43a8c8091b4596226ce2a5749f4051d44e2774b87b0f64f60e8746ae43883bc8c1b536b15b85461e1fce3231523f83898e1f1b518558ef1b0ef232c2134ee911378d9463bc77a6cce7d0be3f91b37835c8d2b0e31b3b9370cf1545a95d289)
(br 160
(k 8 5 11 0x3f41dd12b724a7e91b558898ac841d443e367f548975c87799c3fa04389dd12a32020759f9fd52136714b87d45877946672366f2767f23680a2c9586b9196d3be8e809dd12e910f3bd129c852ce64a494ef1de808a3439f44dc9bcac56c9fdb4cf23549de897488da7e772421dc2f8ef4d0be759185f8da256eb10438fea9918269c432a2d4a48c48e6f3d23691ba43a6469ea1d5a3bd721fc9e93d909ac8d9230fea35ba0481bbd1299)
(k 8 5 11 0x9923643e463be5e8d24613687749f443cfd90a565849ba2a9b8d89909126e7ee991874c5495a36ab1369997a944d92221e9192b48dd27f1163a88b5662a7d5488d1d477a749593f91d4572544b93bc1dd6e3bc8a9fc8a9dd4627f2b13677cbc4d8fe1c4ef2374945124952f2561fc4daa6466721e3be5e43c7f91a8c8a92217c2fc849fa372f0de2fc8d12b7588892375113d206899089b21ea38dadc8d90f4f42fc6d6f2f0fe0feb707f5bd45ca21c269fc3f90ead54c8d334d)))
(br 119
(k 6 5 8 0x9d9124ad251134d4ec847e88b50642136b707d52a8c2654b4192c3c5095a908ad3f833a7444c254622c51cd61e1167d07d74cd65715)
(br 114
(k 6 5 10 0x27a7b4cc264f658cfe064940ef3544cbcb71ea26e4a9924a1ed1a07b97c9532ad91c2427a7b9289acf4b19f8b111226d0f3f26b2f849251679889b5064a225636d12551cd5ff1b)
(br 129
(k 7 5 10 0x534589467fca43fc36ba5620de276033b52894946970fa50602a5afa6c3a48d3d83ba3474a2c7621e9b80adc38871438b946887081509ec2e53a46c74cfcda22d4a3bb78a523446c2494a125ca7602266711fe4ea8c13f43ca636e93ecd42521f67b070811ed0e8b8789ecacb741c3da0e41d029d908a524228e5222c409ec28502979ebfe36fd)
(k 8 5 13 0x495011754ae913d8da0e40446e7aff92a648d94a2762a22b0146d36b721e43e361c51b83cd43fc9793d7f89950cce0e13d4c9744cc9498cbe36fd26210f4d9583eac64215b4310e28dff1b08b1632b7f82fac5219fc1e524bc4ce024ce0e1de373502f9eb4d44adc3f887404da13621e6b073e80bf4902fa2e668dcd4ef0752ba448c91cae52ad8a809b7fcae430724225e5f4ac9e8ff9492f4f4a7a5e6799c860e4ac2f84097e0e8787a2c22e0e1d54a11552cbc21d5a52d0456ca656142810a14597c22a7d74972a59ac6dfaa9)))))
(br 129
(k 8 5 10 0x13b3504ca254d9acf456a632303a4e3358da27292361c44c963478c88b2c41de8ba0a66422dca30b774a2c1f5d31914628ce31b94bd44790f3d845964a14b890a5c46c56c4d3331a0890a727d1d341045cc62622e4333529211d23a4749733d4bc6e6a4ac45ba4a308b7489d519c652fd03ea74e90a34bc866a08f2b5331313b21a687b0a9284a340cd45088f4b8f6b10a14b845cd4da43ede0da7f26d52999e93303aa3cda22c9bb796f294fae911a3691e275421ec8f3eac4368e5af8e54ba8e5325)
(k 8 5 12 0x27f291194189b5292326658c1e6a48d1394b1c23c8329626ef025e133d3a8e9083779d54a31d624fc56b1e5365040a8e6a63894aa494a2e422b52505d2429b52d35df1505cc564244c89bbc45c853222d0f173154ac54c6e6a3a446e0f2112e54cae52fd1365b91b2025094d44add52d91122dc95bf6523bd290a698d527d13931a25464a48caa4e57489299c2762aef252e54691b0fe44b94ef119a69cae909b1fb3343e82152a31170794c853224255b94465d2c711213283469293eaa562f5))))))))
(br 108
(br 69
(br 135
(br 136
(k 7 5 11 0x829f4cb20b070ab9e86d1553ed7454cf435a362a25611b3d99c560eb916610f039e8a9cf5511375d9993d2cc65c0e9b191299e84b94a6d5c8bf1059592b2e6ba6d0a940e7f1d388cb20b4d05d54cf41fd974327b031963845fd363b333ec944766a5b89da65362069b1034da650e1127fccc9aa6c49422f33aed0caa871cacd4d24d5038ea657e03e8b6de9b2764de6a174b0cee8694a9642dd)
(br 130
(k 7 5 10 0x449254567a4550770883112225333d5b81551f3d047cfe4ae110622444a667ab7c195c11b4d6589ecfd6e0e26f226b7839250e28d4d84ae7a8908d3893d44cfc44d6f074c89b234b7529ac23c71224f60b9929ec44ce244ade7e1756622acb4d87fa6a1f64ab92dd4a3d43889aa1b3d44d3443441d4ce22373d44cfd327f)
(br 142
(br 101
(k 7 5 10 0xa90fa5c9fc5493b408ea2dc3ac644ccf49e4ec752a440871549324f3fc4c8187f4685492f4cccc1f5524c9fe7a5d11916f3d4091a3a8b32269a0e228a3475989312622b2858acbc90a061145db88851767b4d5488d11e449036ecf5326b)
(k 8 5 13 0x9b38c3486844c36273f13744cd7310bf44e1a44c52ae53d819130febf1034d8d481d4c4d5ba4d5433d4cc944387126cac9129909b2cc3894299438b34bc4c97d7f5199889bfc5ccec7f8bf3d912993f8992cca7a6f1727a2057f2511a3dc369a10e2fe2e86ccc5090e5704e9d57e142bf27b212ea3c1c59210c25cd4ff5f8710aea12ea66624d41ee42a51fe52a6c8b85f9ee76996ec6c44d4a132204999f9947b8688f22e23c9b81c9452a0dea12c81bfc5f8bf4e886ccd373f16f2e9ece21c45069b5313241cf43a8e2bf0815494a2a543af93d27b314cc4d124844a642a507f4a5335f91b29a536764f86a65bab7))
(k 8 5 13 0xbf14b211129a91365a4315374909134489b4a48d838898454d6899087f8d89891544d6e6b97b248dcd61a46c97c4c59899838388d69b348b32854a214fb53099b6935508b33ecf64ae70e224a7d4355221d1a10335ae44ae6a2857f1b4794308da1cc42cd0e2a4accd65f0d11b5f903a9c94267435fb75321bb291928f19289112a9065869ea17e6598898c35124ec99a535321dba991ea4091206b6ea0c8990a956f171421fcb945cda2df07107a9b9cfa08b9b64b3f24307242276624ce5e4b1068ca35ea28450d34839f483ae45ca362ae1))))
(br 129
(br 112
(k 7 5 9 0x9889fc4c4293f9acc636a1146103113ec6427a98d2e364ad4f08f4bcfe22b909ecfe364fd7246d11286270511d9f88ccfca39c898c5c378a5cc51f4f0adce45bcf4388be87a5cfe3645c23d472905b8bc860ef5)
(br 154
(br 110
(k 6 5 9 0x17e632367511e959cc5f85fc6e3aff2761dc26481adafc26e6552ba51e21c52cfe4cba44cafe37170e23988f13216d4ae98b847a048ea657f11)
(k 8 5 12 0x52ae45ca7b3713d5cc44b7a9e4f65226e1ee7f3d8d8890da46d6e2ee91465f93d27a4fd7f198895b51c4c8bf9f95b8bcc6371d01beb6e9a788f27aadcfe3611f5b08fa388917e9d2b69b9fc6dce2fc438bf9fc6e3a29e9906b9fa342367a235d2a926ebf88c341d4a5478bf17f2bba89b07f329ec409114c54daea3c548a35f8bfb7cac4c91d659664754a4753b33a78478b3142a5b7b9cad95bb18a5b78b95fc166e14a16932a52a5479ac8dacc2951e3a4ca1ec14a7f47d3cee0fe8da646d2cd7f5b8b8b72525baa43da520e277b786d29e284da1eeb6778bc1473a221331117c26e8fa7c5cda23c7f29f4d2eba4265361ed6e175533d1322055f04e9fc63ad8718ea526d4791d204e95bafe7f25))
(br 140
(k 7 5 10 0x4dc3eb741474ba3c5ca684ea9aa59293707fa6d2cbf11ae97fca44fd961f451a942fa0672374a51968ba064b1d26610e7da681ccbaa90fa819e87497e630f6870bf3187d43a0474a8e0f6879ea361a13d29a7da389f2349b9f98c9989fa38b71ee7e878e8bf1033b45c5193751e9b7114d5768e87089112815fcf5bb11)
(br 175
(k 7 5 10 0x2570d2826488394a8f20ebf5b90713f839f42526dad89d17e89d2d1eb78bc949b9139485199664c34518cb378a332e268d95851b24a51d2b68f60da7752ade4b0512926c899e9ba4ac43cfe1a1ed6e234972b73b13d438bf5bcfe7229ab716625ce628cfa8685fad9bb7519617d521ec408f6715bcfe4b1d)
(k 8 5 12 0x474474cb0d25292ba423d3a7b1013b94720b377a91d0e9929a536a50275cf29444e24a4949948f7a89fa771186c1c9084de2ef582890b249dc449fc161a2270d4063a891fe14a534c93ec962e23451c96524c45729e872fc3d50e5fcfc296a52f8a592a8c2e912a786b9fb2e3a08f9d993250a59493790bfc4ed255188d8d887235971d0a592892a95463fc7fcdd9616759112ff07f51a9637054d8136a59d88194c9490bfc94852a04bf92c5c4087b2c88d10e5fcfc519ece31d04dcfce30522e868ff2fe3a14464a8ca582a256f6d)))))
(br 141
(br 127
(k 8 5 11 0xfa509318e974e91ea2fe3a4f4448899e9433111d559d2f554cac80a6252e2a297437a82da5946ca5d20dd7e3a446c052b82c5c449465284494b6d5482fd333109929537015b820ea7a8ca7cf6db2917e528992955219641cfc20cbb5b5bc75ea40414a9fc769e80ade0b2105fd6d055095b2da9ec15724f5d2234509749f8c88d27b411465fa649e8a14f50a23422f438e91a852dc566252d31041912a588d0ca1a624eafdbb35)
(k 8 5 13 0x16e7b4dc4c88317e995b8ab1464f5524fea33b2c83e9ed2b468a92a254ddc264fe8d88c345283fa1e7e4fc2249d9fade1b0508d748a12743ea964a05fdbe7e52c96421468f1321d49954afc5f82dae9ad97e7e4304ddbd1e570815189bd6c7d1d2a389d208e92ca2451a6ede1f49883dc169a595f8bf11174aa444a64135329b9f9fe1ae70b722ae94190d375310f6f55040ca4caddbb295f8b702fcfd5315435ce102549742a4435fa434d0bea849a585411034d3e93b2ecf45196d0a338ca6420a994d3494cf428f3f9490d7ef527e4fe264fe7b15708e71bd0d0a137b84708b75f845e7eb721d6e0b07))
(br 153
(br 127
(k 7 5 12 0x16e16f3d8ec4ce922250cdd8ecac5ba3a297153d54609d4491c7a9ba1eb07548388771c5324eb756e4f5f8448454cadca688d94bd5d31716d839461f5ea4be3a4a44a60e88c5438a5e88c753622220c4cce66280c756f2106ecf6224e4174bf4c93d2343aade2b2f8092b50dd335)
(k 8 5 13 0x2353923b2f11d90857cbf5bb762e146b7040afd6e3246eade4a11a5bda46f97c7427b2fadaba1d2893756e15251e3b3f0dd5bafea31186c4c749ea3a5ba3748aa36823d48c89d1d2995bb76522028d12fb088d16e74a0d0b1501136d90d356edd529414a490add257385ba8611a3eaa543a6ba41a4b95488d43846ae6873d27a1c69b250549bc16a6c9a9f92b40874d15514c8a2cbc4dcfd1b0d30e264e6242695f915264a58b874c36a226ca54a4a6d1c52c5e8645e32dd888909f44090aa11113e846aa4a6c850ab926225e858a9291bc1c6bb4790bd4a689ddf44f56690d34ba0e2bf484da2cc21881a6d5490890db488a167f7d3ec95c307))
(br 159
(k 8 5 13 0x13525e74c34748dd4a51103eaa48652d2f446431d24288c1656ff1510dd74a9441a3492846d765ee110d46c1488a2a4461a9492f21b051d42fd6e549764a24a1c5535d43494a22e91175bc14875b2522e5c25752988d1e762a49490d2368ee70749bb3ba8a871104c85b5b4d8ff1ad1b0524a3d48d29a85408a6c849e8858aafe8e39cb988b8657071216e95d099388a55bb76222a4adabe57cfb5d2233d27a23677157091927b212962256e9791988aa48388932d0754c542963add7f92f23c47adc448a99288126497a3425e5ea96585f99432b74892a445cbf496969d5bc74ad89eddd96374bf2a56e475772568da8c461a17e55d251d14a3e87b1f6c220e0e13ab75fc940f6a53f9071331170acc88911468bf11d47a245f9129d5bc360b13)
(k 6 5 10 0x1fc8a92f809151c9ac2f917243050ae2fa622d3194c44397c741f632dd95bfc4748abfe421253f9255c91ea58b88b91a1956e21e4b1d4161b13))))))
(br 141
(br 63
(br 89
(k 6 5 11 0x5b92a1423ac910e5944387e7f0542838c15d29b12982a74428929ea85829d2a51058e9054ec4c409052e86487b1a60a854d83d60a2ea154b0f)
(br 79
(k 7 5 9 0x4e8da711d23a48cca64641492a8c416dae9529f43694a2466d43894c8dd29b0e22ea4628d4a28e561113ea8e2afb052addea14b4f829352a531152a574931262a50519f54b178083a6535b1d21d33f829b4e228d72ff)
(br 84
(k 8 5 10 0x2074d09987b845284cc3e9b1709ec444688723547177d88926c5354735046bed47177fc543a5291d23a67f1523294db51a09981b842c53294bfe7a385174ac9192b4c62f0f246ffa6bd43d4890fa44a1d1a17e4317f354c83fcbeb90415282c97d1a7d20644c5bcdcc68ba2448dfecb519310e287838a8dfef514a2fc9fc8ea687c943253b29607014dc7447517418534647d11174a250e45c21e2f151157dc8c8893540a25460e2e70879b5621626d3ac7443a77114d87123a88a6c388bf95cc47ac8d330d)
(k 8 5 12 0x8726abf17e5ba245b9ce7d87ab2cba5fa3c658f6374ff22e6587a9c4f65d4783da3c89096bf5ba744a54f3d51ea5162494b182882963232ca5210e494d3050ff65ac4a5b683a4ea2632594afe6a3d5c29b129918857d9711415f92365adce1071748bf448bf6ecd5321eb4f121739177da3c738b6b75291d384349626d0ff3a9354cb744c91d414ea2c491c1449cfae792a95362dc1a60a48c478e7749d562374a69a6229b26a5b85fd449a9625f92e5656482a2e6ea464b74a661a771135f85fc9e0247491c04bf9282fe7f1d3fd19146e17a888a8d0113226622bf6e8a307da64f6bf0a34784eafc58a3cbe10e4307b8ea8c5fa74e2f51324754a22aa32fc7aa351f011320f6995f8a547b762e112b711223a895fa649a97e2fd378991317edd17e7b88a461edce08244a3ce78ba8e1a81))))
(br 81
(br 79
(k 6 5 9 0x718ed5483a04709d21f7150ea8d384b24cc4e9f70738a3c8e8839c53a23a7508f70a750eb922a48e0e2fd0d41c3ba3a45e4aa520e41d0d8a8be8e38495bfe6641c7fc64e11522a4e183d5c867d)
(k 8 5 14 0x23c93838c94f50ff26cb742847b84bb3d125a68b738495cd6631d12788844cd5feddb795c479fe385358ed1c1ed362c45fa666a11d49cdd9798c8c91e711966e91e9b8892f28e4ce26bf5bc34225ce23adda3844d3488b7470c1cae4448ab9c73cd48acbc8e8ca7111395a0e8aa361a22b011c252a0f2511d2ba66f51358a8e20cf1546c362e091d349ab74e2771439993922a8ed0e03177f87309a9c5ba8395c8094d1edea49e4b1707b0ef8b0f7135bc357e8104d9f44694a436228922a435f6774cc4acab8693d13295c35f65f979130869d50a40c54708fa40c1c389035b8734d502895f844a3422442a654d2688d224c617e533d0432267a4684699e2f152027a93d14af5a69358a93d91838a242f8a544dbc55aae485373398c75fea9))
(br 51
(k 8 5 13 0x7aa84ab1c28f1563d50124edd47cbc928837a9562346eaad1eb11ea448809eb332f87da84ab47a1c58a662353347858b9c7d858d6dce8f4d8ab2229aa3c2f8dd47ac4bf4c8375624451799a3c8397e4fc43b9c43c5eda9587d3da742266a2dd7e9940c341330d5897e2fcae0beb91d20eae92c4ee0f52fac50733162995585295c1b61e7f9f41eae11fe75428f520d32bf24a1f4999e838b9e1ae94d84d8a24486d227061b436cfd7e5726289843c9b234a60e22470c1c918e183a6ea620c41d132f9075096cab28283a6e7e43d0707d2251af58bccd0ea9083828e199820a87508814cb857e1c3050864e84324286ccd32bf8983253621a9b24b354c88ba643d53248d371daca2654d115fcce1eb3)
(br 57
(k 8 5 12 0x93cbc49e5e990bf43c0c2640bf17509ed6e22444a746ea2aa14388911a43c3556811fe5f9333fc588ff7497c418e938a65561c22eafc41d7e17f0799d5c2854199c3d0ea920a4e8829c3072757e4a488afe1eb31ce2c5117d85d1629926e275fe24e753842fe2e9d179b44ca0e38443a745b9c29936d1e068f070dad4238470a3a75478c611e41c76bf5b9150a1219c2468ff5bd6c9a88f908714648d74d1c6e28488a3b5520422b015b8bf70a3c18d0a41c31a15c27d1fe1c2bf8388f5fcff129549c30721d1c5ba6a19270c84bf83cceae4a4e9083afe5622e97a3e2a48cb341dd35b0bf7dd1e4e9f)
(k 7 5 11 0x814150aa106f5093a49c7fa156e7b13bb783ad2c16232cdd74df4ef3f7f8895fa6c214ae16e748814e91d10ae108532a05434701b536852bafe7e8717e2fc8d5b859284ff0bf7f97c1eb1d5f9c50a0c70507118e0b0d16f4da1c4da35d29f)))))
(br 129
(br 78
(br 146
(k 7 5 12 0x65c151d22e8e86f82a3c43887658531ec6e9cc2fe2e375327f10517efb4c9c51f350f64149fc8d964d4a547a6c6588eb2d1e26c9189b9fcf50e0eaa121c8294447c5cf6b719649cfe264829fcf6b3117529662e50e06952a8cfa0da7114a4b14b050a37d85d294d71747a7c8c8e223a4d57e714c8939352fc75963743757e7117e7f5192727a5183d6b71d3da856e81)
(k 8 5 12 0x1c28f253230faa537411d3fd6d124047d5287fbd646810b610e3b1c5362847a9c21451a2e9c4f627ea10a37a9127b4088f4f8892425f9c4204b22fce3190718e89b1367127905204f70da6adc4ed6e52438ca4408992688f2f86f26ce321709ba0fa4d9cf2386c1c485fe21cac847cd602991ea2c49b4392726ca22c4873ece4133219e96d98858cac9b86d363a1f449d1eb7c349584d2de46f504dc9e3a4ae9a1f46b91cf60a49c3d8fe0f67f93c15661014490f50838c045bbd6fa44c99a470f15f8996d4d50f3f2fc7444844bd4f651bfd02cb))
(br 159
(br 63
(k 8 5 13 0x359c63b3506d6e87b389f69b10f136bf2b90d1367d04ddb6fabfaf8a526a529b60a17e4c5bb351f6232dd408f51ea7b36a962e8f2762c4bf9a843a6c43bec2271dad9359e8feae0aa8ecd50d22e93a245fa4edd4c8e124b4d0e17d936710d6389123edba81117294d615d366d47852ae5192b22fc342662f253dc4448ce79d871246dd4d8415665b1326bb58dd16d94cec1b64a445ba9b07d9289935844a949f2d8992adaca645c35cac7fa6c44517529114d9b51e294a689b7389b3a8972229b1eb17929b4f6e90b6224f6b71274d62221e3a26ae92185f24edd20444874c9491c356e44458c764e514c84cc442642d9d5bab122223aff5890e6d4d874bfc1c474d361b1114b899631d1fe264a7965bbc962244c1b536b18e90d52cb)
(br 75
(k 7 5 11 0xe30724a8f32c3a4e1476be39c9e7b20e658838f72b32dd24a43d8bf1110ecb0878891154ba45f471d2464e126e0e4644b1fe9b47854854ba66b1109b43c75973303b9116eba5367d8a91c2439c4e9299250a99dc44e18388698c88bec3a91d529117fa6c8c9c281478711367088ea1a9b385635b1c258a04f62a51126a54ba59643)
(k 8 5 12 0x26449c7ab85320ee56deaa15b9ec709961d2219eccb1f68550a1c21df63a446a64d69f17e45d117d8711ac83bed3e374e121c8e8cb8c89970bd5022947109f31c6465adc8393ee14289f23add0a17d83dd2cfb8b8fb5fcd417f1d4c87dafcc61ed6e2dc9f1ea997090cda8f246236322b6e92343dcf60a3ed0548e1a10d3e87d43c45ba08f0fa876ec4426646cb8e8e141438492c14fa8e9642fe3b3516e16e698895b82c350a4748ea1c4ac5bc960a162b732e3b6d246ac88ea157f350b748e9216ef51eb0538b843d91e4955b7495b5b90f7f8dd24f233ee2216339163112221f47b0fa872467792df63a5536a6c41d4a2dc5ba84f626ae920e5b90770a0a53499c949eb2e3aa143829ba4216229e92937493c45d3071022157eb74f86482a55b5fcee230721a4757e4683a4db3343adc2347fba4ee43b2d365b)))
(k 6 5 9 0xcb4385d1c24a4dd3a9b51ea106b438e12af4726a6b47a642fe4e2648b9ba8f35a7c26d1226c9f468b7222cb12174a233b1fe4fc5ede16e9b05bc1536bf17e46a7e4e5b)))
(br 135
(br 89
(k 7 5 12 0x448a295a6c8649c2eb2c6ea3311102529074c8f61c5114dc8c1bb273d89b8389b88caec619d2b2569d399ac20e7a21d36958e7a18bf2945f92543a6c4adba2fe4a991365fd0e2221d2b01f67b2588a6e0e2644950d4bc4d973323a256434d86724a82a94f644444d0227705a890c4490d90925898113359e8fc9195f44cba7b82a75967f)
(br 84
(k 8 5 12 0x32c43c1c2fa67230cb44676444ab958cb4af062469b32c445064353753107171365fcae660beab27621a8783a4610d43c1c775307d445372b125a68a54c88d21d6f173599c257074d89b5f92543883a475326291c5c3ea232b3592b1f61332355b066b39891c9498c3427aab9292586d4c4391155c5c2fd2e989112229b83cae661f495afc4460e91cf48ba564ae0e4f6466b1132fd0645cab438a524a86c8c88c1d37331962664621e0e732ad449593b2431726c98a3286a5783358b9264ab17e83919889115583eac5968306d2964a838369f5960c9a68e32523b1988a6e6626c41a64cb136156714c84b44d96314b87108935adc4db2cff3f)
(k 7 5 12 0x12506ecdd2b97852b76224ae4a6b112264e147887115375f6456568fc190c29632959193d557330891f6874c89d1ed6e731019d8994387a9ba44cfc5ba757e3d46ebec495ea6eac480892cfdea6ea651e7f1965b4cb117449ed6e4ac9f87123646cb5585b91d89a249a9134190e710cb38887449cc3d491b2ce2449fd3211d47923659fc2accb8eccd2f0d)))
(br 81
(br 78
(k 7 5 10 0x97c0497894c1e66f514a3f97e2964f251193e845e72893f8dd41d7f0d07f8b8a53764e2acfb11a1f632375339ccadfe23c959cc4362e708a52470d9d8e19593c3865757246495f64161a14b0595c9e0e9f)
(k 8 5 12 0x13d4c5ff1d2268883ac1c8cbd4fa25297a66ff8ecac23d5644488c76561eb2915f92b860e9f1f6828a57a905247253f88393e662e47d4bc92d6c7fd349c83d4faa527cce3b171f617e4aebf1d416262fc5b90243a24a793f238b8bf29f1127288c4e670d08f35874c8c7da24fe4bc3ed366bb189b45d139983ec9464a3a2366b0115612f9ac04f54792b7fccc73a2e5f8fb223133f87d2fec611a8f2231399c350222afb1233fbfc3fcfa41c52a0f11928ff44e3a2fd07222839aec721097c45f683cac22ea53e9178e88bba43a51a8912e4767abf86835afec72706b2fe0e2432b7f886c4c97895c457f0722e47656ffa8ccd5267))
(br 75
(k 8 5 12 0x20b0d3ec869135996c979cf6323a73865c4d075984ace3074fa744955332d2b12b1dc4da3e230d0436597eb38392b7f8ff20e475ff2b2262fe0eb30bf888bf23e0f0d24a8988ebfe6a3fc7fc1e562fc8f223138690ea221b133fc9592559a1b074eccc2332f9586ec45f63844cd1b2b83821a871317e95a0a0e2c9266694d90524a43a6dc30759827b2588bec74bfc9e895c45d23a470c85ea1621f45d2187164c464b075492f1ec10ca63d9fc9787f16254cbc54c963a234430e9919fe0a06d40cec658f6474fe8d20a3fc9c5dcce27777658b0ccc8e90e5ea988c4c33858d1c9aa6497a3221d5b388513fa049d8654caa486fb0b19d832aa425e9b99a1ca3a5699d344cd7e2a5633b8882bec927eb72b82c1e1b3f)
(k 7 5 11 0x2470d2463d9962cc9f446570717e4ad3efb11e5990d9184c97e27e0b0d13f2b838bf23c41e569f7dd449988f17eb3838bf7d8ab4ac23e1a2fd67071179797efba899c598bf12b375329f7d8e112b4fc160e9d0f64d8812949d8b90514b4cc342b22aa66222ce0b3f1669d898bf1921baa5545028f22e27e7ee132df67f)))))))
(br 88
(br 129
(br 71
(br 110
(k 8 5 11 0x22491a3248e7e0eebf8da443184db9532464a6b0677330ee0557dbbd0e04f4cdbc408e548d6428e767d31d1c3bc77945339284d4eb478cbfc31a024d59626c636083bdea7f0659a892b95de4f4c872a644cafc72ccc328449dcfb479c8814fe331d0ea3d8489ae322047b1354cbecc63943bccd3628b271ad333990f07b26dcae91f649e031b494ff1707560850ce46091b48c644d430c8c76993b835b044660e47582485198d9de8ee1)
(br 134
(k 8 5 13 0x2353529a32dd257e73272769ac6c3e8658772b91b3beb67da4c8c2831b8487dad874a375b4b91b3a64626a6121240d6e0ee716e4e5de123289947d65c7446a9e073449f5823bc43a6e48ddf672de7f1109d9fcd6929093a6462124cc8cbc89d84d6e3b0118212f099295b9c90944c848b744bbc84b1e9a25c43c8c43a04226de224fac1246e588ccc3bc3fbed6e3bc871de859c8469dd138d84e9ec8cb05961094492374a0e6b20f2b112838994d6ff1b738b70973d8519f582464979fcec09e7d60a1c12e65aca662347)
(br 146
(k 8 5 13 0x2c9ac4ea8447473ba582222e93ddbc848e50ff3f93a594c85b9de4d16e46b9c468ff3d63659395d25123a3a6b683afc4e8ef1ee0a247059c8889fe9b1fe3257cef3047b749f49193548e9641c4ed0453cef234d8c19d881183350e53587b14b1b3fa349ca762e0d6c10c1274b2991239ac263b012462124393ac19a891c26ca075b2a6dfe214bf212204e54d69a5d14a8d1f62225c25ce52eda4608e54ece41644da567d60c644b943098eccc5090116f451019ac24ea3a48096484b1ce548899933399341eb014b9644b94b134687b4d47a89b4b9653a20448ca263ba421917276be3fcf626b1783964fb29)
(k 8 5 12 0x113b694a57ccb44cc73eba44b8f649d963fcb7898a327e7d7789d5089398cb731c28bbc1ac512a87784a349f92321e367d74cf460891a2739089276731780831a5c77bfc196229e974779014d459b692912e5b6362924f95d1d331ac9a8d74b94a683e9de4648ccb8da122644cbfe420fac13fc1ae6f1711b9bc24839193863721a393b1371b8088ca0e41d4d4dc5e6646ccb08db2d1a72a6412e45e8e4d0fecb4690545d193eba446d1a3e8b727e1ee37498bd3652f50811d4fb3e8b7898cb1f5de1c3135081df2b4ccb24f4879f5122054d94b2dea31c1f5828111152bbc60b2e323d43e93a590d64ecd42764623582cb11216ef52c8b79092740c6e031d))))
(br 77
(br 148
(k 7 5 11 0x444182e52699606f3d8ec7750cf51908945e728d8c104cafeb71b8ec04659494688dc747fa3532525072849f899235cab7a6bd4658cb7a865bd51a405ca1bcbf404dae923a4e8e91d297488871467d5484ca3a133193a51a32c3f0b27b3ecfc28ca53e9fc8e8e94687b2ae9ac6cc13ebfcee1f4918c13e8bf74a1c7494a7f14a12e3b9a8fb8394b5b8de3f8add143dcfc5b9465b7f9dcdb25)
(br 153
(k 7 5 10 0x48d2117f0726a212777fc9436a1245c8772c44928cb21cda45d0d1ff258487d1126d1de21a5b469dd83811123bd823944263aef51844b056e63026f39444fea305b74addca4942d8dee91fe379f582a522223311928c18e8bf25e0e0da1b6468703abbd1a304749b50e5b5b886944a689a9b50f1114d494fe43c75973f)
(br 128
(k 6 5 10 0x4348dc945b91b3fd6c4254674a42396460fe74a5ca5109246e99a9b4728849d335368ae4ae706d5764a224875f8e921214b254ea8c2764b1b3fc5c48e4a6095b45c93b051b3182a637253054b1d)
(k 8 5 13 0x57d129396c1ee9e83a569393c5f8c12dcb73f23a474609bb251259f9cee91cf079a8a321e4643c41d3f929bb3514643bbe220fac11825b1ce24e9fb763b5920e132bf8286e8dd9fc963b3516392a561deacb06764952b9fc47066b0dd90843ba45ba250773925304425827788da1c896e98c2dcfe3a0752dcfdfe4fc44b9c524ef448896e88960cec77a361f67727a64879522fc54c3c27cfe6a37495b0465cfdde8788dbc659075b8996e874b74973a8992dc25ceef50b72366f1dba51a41c918634fc9ecb28c778e118c18e4a5b37b04fa2dc31a5c8d9824b9bd122b24b9bc2653f27bfcf75b13274a1207d3bc942754626487a8d12ef7389286d44836d5c144db1b6ea64919ba1b4dd3a8dd1ec6d1ba3687c88d264ae910daf891d7dba11daf944da21e690ea6554b2e7e7f))))
(br 75
(k 7 5 9 0xfb14c7fc6c46dd24cc6e9fd271d2a988893a163a6517e41c306670fa48ff4043fafc9f97f498d8a33045f952214fe10a7f0eaffa3c6cb62fc8089ac6c855fa1f1d7da24518f68da4e2031d23b338c88dd65c2a1)
(k 8 5 12 0x21a4ea944693f4c82473f74a64da4054a771194759647491bee12444288e68d0ee2030d31a9446a1a434da998da2445d014493f3fc45e9a471138e87fc267a85225427b0fa46c1361a9ec44899f6b74487793c6eafc1ad333986e98c359574248e6d3fa25322dc3bcc9608194b6ef658ef0b6cb409f53a17f1d0ef6596c658e63bc1c5b9ec658cb9fa36709dedd50a1c8d8ff3d87b448a9404a1143330c6304a12784d6dec12842da2666ef43886a3b39444445534d2463ab94197474392b20a5b1ea8092512c1060d84ea4852b999335b8a3c6d2354bfcee3ed23253090873684b26e8d529ba374a68591a6721a452d2529928538d9b53a7d2922b6639e848e4edd1988e933013fd6e9d83be72fb4ac52a3a1d43c1d288aa6263a474cd6033b728ef21a8e90d91874899feb784a24fea3))))
(br 99
(br 71
(k 8 5 11 0x9d9ac284c984850c560b2b050d7dde1ee7613d1177aa36232b99844c44448894691d203178cbd4d70f050a23470e982882d250a3a6221c33d475424b958894148508ba261b1135c4c1ae0a1ae321cc2651795ccc145126b469351435b1adc30711a435253f90a3048ca0e11564a527f92bd4528aaa18b88514af526aa12966488cc350a1f5197ab063a284f51197a9098a8f5232a19e974464a57aa3421d029a92139c741333fac88eb042271744889c5c8c89977d64cb3fa3c3622fb)
(k 8 5 12 0xfb88a6429a4661b333390113b8cba4f622a2666783bd43fcce3d9093fe0ee946877ba477c444450f2b9ec2f888c3667074caac9990d0f5608c13d622265fefb3fa5c153070ff1fef574a35567d1821d283c343ed831d0749fe1a454265570d8b9a6764747d90d4758297428ff232e91fe1ed1b077a92b1231323248d0d7da644344695d8ed0c2d87f31a1490a1a997da5c5483697d1a474269fe8dc8835a3485a491d10a5b24218d0b338988506d3ba65deab88a24958a6a131d7d8e1429197487d8ef242fb8ea64778ef95ba50ea1))
(br 119
(br 81
(br 153
(k 8 5 13 0x2032308984a142762a1d3151179a87546a2612e7042aa48ba265ef508bc250a49427a6527a8d44c24304e9b89324e4295cb618bc05ce1c32306752c5dea1ea8ca1c3fdeb5124a205257aa748b90e3fea221c8584a84234751949a44c899ddfe1f42491c870fa939ddce892dd2c45e9221d1723b093fd42534ff23b257acac4249189a9f4b70d8b91523b394948ec044ebfc36913095085462f4d0ff2d85099c871827791cbc8e94d52c95ea9b2c64e90e2472513a1427ad24a918289a6c561e0ee1134d8ac9e122bf4d11f0d07547a2a9d14244c263acb)
(br 145
(k 8 5 13 0x10d0f547a9f051177388b8cb33ba60a45deb1521a3a54f82847ba423d3a8bc342053a3729a3a60a1967d12f739970d4799e2a1dc4d91714b2f35a3c739ea264814e8dc08d3ac365e1427acbe0a1ae2e6780d6c32c4793dce1410eb3d3bb9e034710d215018b88bc942762f01092c5e0224b1786a6dce28f0d3fc7fc15964953d0be4164a9d22a35b05ea7f05f205121a473bd4b232c3e9a6b2548cb3d4a7c44a5b9e7a0963e93944b9c9ecac52dea1653973a6ca6a86cb3fc3c204d632c44902e73f88bbec9b0fe7d94c8690574ab2384753e905809acee1ac4e4d6435967f4e8cb14b86a0a0cbb18cbb5a3e2a6b08d74875183178a93d828cb074cd4eae723aa180d6ccf27)
(k 8 5 11 0x10f20b5b0ee2031d3fc2443e4a4164ec125ea38a3c9d0f3fc548ca6a4848ccbdfe24a49e2ac122a8512511e9d8aa862e4bc465130910f23250e7b0944b2c49eb657527a3a863a2429911227b09a6cdc4dcc18ac3e22fb072b763a2331d0ab88b765e14afb9290d22f25a587db04dd1ce88c364e156ff20b2709d5588693aab93cbe2a1ce6511186b04dd2924953a39d11609f44bd0942882b052106784956204c15464f2f739054752159622899ec4c8c8a6c948ec664e32dfe474c18490941452443a05eb11084c3cff829278e8771fc670ce26c3e228910f7a90f0ce8988b767a42484cd4748fb43d4224a1827fa6c3deb171ea4e8a184c744288550884cf4479f5d252c141364399d5249e120da8921c7a87f3395960d34212ab1d23d31cf4d24f49e9d27d82c462b2b)))
(br 63
(br 153
(k 7 5 12 0x919ba9b21a21480bd63a26dfe294295930112dce8f0fa3fc275ce6b4787f91747bd4869b4709fe07da6a3e2e774db04478879d92b11e9b12326c4d90a8f86cee2e7f8892128aa3dcee929a16da6a7547136878687a9330f42484a1dce4344852564925549323244951e9d1be1e264a3a3e03232131521e0ee9947a263acb)
(k 8 5 14 0xa586b9c358c6cb1964949604b73964577b14929b258b852c360a0d7174150a4044483352ba4a69022cc9486a0a4b7390521229b2386923829ad974b064a3e2e1830d10d395d21a5830514a60c06762641644ae9a6d8295b4fc26a16a26c29fc8e1a84ba5ce30448e025362b1d089a58ea3a62a3b852d832336c143060a3f21a82923808274eb238ab9d964ae229b13a0c699449233d46ec440ce6d8880fe7e597ab053625627b4d91bd4274d6e704e9952b14b91a6dce45c2ca6c919198acadeb251028ac451e1eb2320a8cc5448dea18d12990da60a0220a449b488a0b15958a92fe8290d808652a67b4b91a6d970f))
(k 8 5 11 0x8baa4f523a48c894c90152cec5093b47488a8512cb14237430666f51527d0e74ca24d6871237a93d22491bd5ce0594f4cae71328a95f99bd64a224814467646482a9af510220a57e46f535a2f2527b119588322a4e9338ea85968f0fa7388930454c467639d119582cb9c60cae2a0486224451d21a269a243116ecf46e888c5e2b2bb78b745d191498aa7248d1d92a848b9152c91d92bd43a81f4db5511a2a512518eb2e669b)))
(br 114
(br 68
(k 8 5 11 0x28c9e8e9898dd127a3c362e3a44ba3428d4a409fc608a91fd46fb3bcec26ac108bcd6db39468ab2271b2862133980a8c40546c121e519824d9e94709b91a6432a8e1ae721a534993061e21e46c24a3c363648446a57297f90948446df6265bb298b82fd2c4a6871b11a3b982ff0c1a8c3e3af511a14a8d7f92b3fdea0d24fca1c6cfeff028d4b3595c3dba0998dc349380f65ba8c9e1b13055c75ea1a5176ebfe8e2a426932135468d0aba6ba426dfe50d49137370da51cae1edd054a1c8f3f8a951c366711)
(br 122
(k 8 5 12 0x3044cd4aa32564fd37231294d89928f0d0a2065a3d0d2f0947c6c15211f59a3c6e3a11f5949423c929fcb207b9196547298bbec94824a7f4c9372b8e8919fc40adf4b5189b08bd448ea53254d9fe66485251364951aab23a0dd8e964fe27a7f5b88d1ec809ba7f4d81ecce5712e404596e9fd0699022e593fa3c4ccce37656ab23a1fc83469de87298dbfc92a1211f492c9092a50211b8eb74374feb724a0cb1d6ea6c0e64fc6e8fcff432e86b3292324a7f7fa0d3226492c5c8bcec4ec92a83173fc8e021ba60a0c3f8a521d460ca4390d3fa65829b11a848959fc3fdbb434ca3e670f)
(k 8 5 10 0x9ca8e5941487b74e9025e4f1d868a38087f2fe261010fee982c4e927713212f89884d6e368f4b854d642ca6646236528a49493ad342ca66468fa380ff136088d1273fd6e4655a3c528abc9412e77479273fd6e469b80b9c4b899479272a6661179293326a34938a5998268ee8d03b9fd4a236774bc9d1f137493312e1a51711e993fc9c4fc2054b1b9496399bfc29b594d88f137aca6d324ed2512e265372b94c3dbb11)))
(br 84
(br 141
(br 134
(br 136
(k 6 5 10 0x246c917e25d239785bd35515667ee725e25cb79f937a8c4c5584c97e463a4b74494628c448872265621dd26d16e08921add2251994fe2aca303b9957e994bd1c9eaa24bc5dd0f3fae9614de9b33)
(k 8 5 11 0x4fc5bbd44d8671fe7ecb26e21e8912e979dc5b96d2250b3f899471335b1564ca6f0f7a87f1370f0ff2365c74b090a19e0e28c9a85fcd56e19e0e7726a14b0720e31a44fa5b487d344894a43cae43cc73544a16922571505fdb6934d15bb08a514a5fa8c75eb1719621c775f84dafcae25c4d94628d2e25c51d0442cd4b721cbeb628c5b8a3122b7a68d48b8879d84d947172933b9aba47a94628cfa28d1217d135fa14fe43c9ba1f4109ba6cce41d461354dafc876f06707da6b242652e4242faae6a4397d6cac90fa687791895d3495cde8213b7490a5f07d5186d4db2e6a7f9e93f264a3146972561dd41898b716e5b2fcbe07c8adbca3659fe8ee7))
(k 8 5 12 0x12ebf0e9404fe9b0ff2934d4461221c43c1dd2809b45588bba50628c74c2439d1184cf5128d232748c644485464e99f8e73ee564062e7d03fa1f3f91852a7ee90ee7d7f94f14f919078ba14e9a48648678bc1e764fc26cfa253234fecaff65c9417d0f3190f3fd2b8994188895a8d3b0dacb92891b2e031d05f9f90e20ca3428889cc16e94cfe23650b78490f88d351216e8912b448974c9943fd4610f3298d12850834285b99ca31ff1114685448f63a0a2ff20e3fcceab2663f83985929a4d33ccc7f9fe2e8311111143cf5d22227f5b8444ff2fa8c14cbe444ff51b2e564a51d0e60fe5f51d362e894690704489b52d749dcf622670ce08987892ca5fe671fe4ad127f4db2c850fe4451d0ef4bab9297f843e228721f2f12594bfe5622413536a524b1d20e4761f4d8ba8cfaf5))
(br 159
(k 8 5 14 0x3ec27aac0b64dc359645d11898cb7d8f5222292e924a65c744384b5b9971186c4c3a536ff999fc4490648c959972908ca933b4ad0a65c5444a7a11a4ca0dea65d2cd61f48923a889197a9075588eadd96830a257d969b998891123d4fb41911c19ac448892655647486aad973339843933110f52273b35adc4489bccd36cb3fc3c445f632886bed0621c2faac5594da4cac2ae1b130a6c5444c365626e46e708d7abfdd297)
(br 132
(k 7 5 12 0x12591c344547fc75968b83fc18d0a5f51a56cb8c94d4749789b91b9e1a650a3d6473a1f4d9189b95899d3487a362ef522e39e4645cff5191322e39e1b2341e4e1fe3d6469b17e899ff2b4bba45b90f9190f2de2e20e2adcf0d0ff368979d44be26e78692b256cb8ea8d0a50493c8c4ce47353fc91891ccdeb1774899a573d23443c51cad1af521e95c762289)
(br 168
(k 8 5 11 0x475111fe1972387899a8c93b2493d360f2520ee912313d49547157d8f523a4755b88ccdfe24a5fccc88c9e0e2648c8889967d92839e7a8d1ce226234d1c29293d29a8988c1dea6787cac529d25344bc7f9f4672fc54475fe4a60f3329a474295472b8ac3dea3ed27026cf5519f62b0f92c5c29b1322717246e73f851a94970bf4bc1e6629b1312373c9c4eccba692b83c3c3b90732e5649c92c3e2f1529a89825d7f078890f8bccccf0d)
(k 7 5 13 0x12b20e7fc84979018b9237fd2c1fe464ad0d83c9c658e94b84cc3c74a5e4a32d1113699cbc10199a8e5f1709b24648d362fa8e6628c436229b32e4f070fa2decb44888cad2eff22a2234d2228bc5676444cb29488c1e5632c929972bc182f89941aac8388914a7d7a852a4a7d2249988a6c4d52991855c4656cb9992522f154f4386462352511a99d362ef532c29491917959f64a465eb1135c3ccf63)))))
(br 134
(br 59
(br 141
(k 8 5 15 0x9237515294c2338e73992e8f1bc12e1965e5fa3c648891123b479792f17c25f5b51a24ada5dcf350e6214990b26755888a3d2e23c1651e97a387344e668d196998de3a48294a752460598ad6dce670dd244c29747a6c978f5196e739889264bf4bc4beb6e733adc257477a93510a5b02cd662b4d256f58b84cd654f2b228cfa122898b8914cd1e22132cb13f5bc1425755a381968ebf5b85fa664f11898971234d536cb12365c9c91a7625c25a6e7e26e2f15089a688f4b8b72d92322aa365d1dce7f)
(k 8 5 11 0x1fc2d8591d25b46c4c3d88d2f88d2323f91a8fa3bec39d119592ba391113b649d537071518a89b1fe462032f1258a8a4d7ca4d44a49b583177d94711740d34749f6b789a8c10927cbd3626d6e26c4ac7aaad1a0df4d2ad37114b865d1c2dc5c23cbfa385b8bc4423ccb45c4793274c44fe8d1962fe228b946b789ccc3ed1e16d6e32d363ec659cf4b4c83d8b64d8bc3ed1e7f4b8446669b266444cb39a3482a2a41511a8c4c919962d88f246733590122b1311a9fc8cfee73394d0998eb2c4b89764837d6d5f45e9a117748cba6d242365f5b91b9e124f44cc44339970522e147056588f0ff3388c4c4d9150ff3b24a20cfe456934d8b9390a34e4fec9146cb8ebed8327))
(k 8 5 12 0x25c7a99623df67f146b7119267370a8d361e1126354636fb7a851cbc25e4f51a3c5b93d9cc4c7a8ab9f8fa194559f67b0f65c74608892756e18c305133fa25464288ca8c51adc26e6b5b8ab99cbd071124785f1fc449068f46844a944191e28d13155bc6deb1713b8784962aa325e4e2243ea128f13b49546212a3479ad1a01662e6b47c94cb3f88923c31a8d6e23c64a2a454fa25ca344cd4448318ceab45d1e8d11eb708a98ccb479127f8db9c3ec11e8989cecfe3ee6a2248341e3222489a5c8bb064e12e5f1419c92e8f0fa1565f44a3451adc3d91e1ed490f65f10ebf1eb17449fe3622444a34a693b4b8a3439191128d55c6e7a1a4975245b94628cb68914a46489468a35bc1e6711))
(k 8 5 12 0x84adc11efb8d8a30e7075bd244690773c0449df680913404999471950c748e91b13ae7808c120e9d9cf1b08da3dcf0f21e43c73a3cc639d1aa33e8fb08f318ff19d6f1b11e8e92bb7c3c839153188790d6ea350c946084e9ac2c912224e68d1124e9fc5bc044683fd351e60cce1e27433a8e428ab0c67f47a348487dca63a0932906744a354a1ed3ab78d93318214b3346a3c5b94d46e667f8fe2351f3708d4788d648478ff1b94c942467b41cba237292471992c0546f51271fe4eadc3187aa84895b99e361ec4793af516e3da842856e7387817e367b0fb889253ec94c6dea8f274fedd)))))))
(br 128
(br 130
(br 141
(k 7 5 11 0x4696e8923a2de4253e92a10b77fb2c4591a1ed172cd3216eff45c37acd12f522e86941b68508a14e8ec27516cb1965089f13265a2d3a1ea2764286a2d135b5b90c246923959649d4216e9907fb2483a651659b2c59a853a16f212cc3d50745c3c659172cdeaff4495ca4887c3422e1ee50a0d0e1e2e4ff4eacd961123dacc1f4998bbfdea7f)
(br 137
(k 7 5 10 0x31c0892761a729ee4ee710c18d1227e964bcb320e8b1461bd16cb8788f1461bd170d14a14a8b60b9445a1acb93822516658cb87c356e6b29213a52c9c5b87b9383bd15d30d2a24a494c3c2cc9d82e57388d123878a2ba4b908b3ba664f0d112948894a459c8e1e2649ca241749ea5d836193b95967f)
(br 145
(k 7 5 12 0x7792e2352701f49f2f6595d265422356d7a8771ac60cbc1d512a193bbd46033a6483ba536a163d6c224c705b545ca26d833b7789294f35d2c0999e9b582112c1b688959c3dea1670f29e297151123aa6c5c88946a8c2baa223c4f5365727a661e26c9d09d51a347289ab06c2395d29913a26c20d824ed2d325793bbd967f)
(k 8 5 12 0x2e2a5cf6b6242e71929d242993fc9c22c454e78377844cc5ca494728c92e43d5de992ecc4b5c54ff0f04488f4da2c4c9b54a22435d3e6a8382266a8b25e24b354782fd2fada2d466b1ca454c19a8e51128b09b4c9b54a7f08ba242eb2eb61130d608435d24d5975b0eec1358a51cecb5a43247786b04feef17e28c6b4fc1e4e1965307145adc45bbc659313bca6752722728b13a71658cb77851a2d6e89044b2e624c494a62cb7281ed133945490a728ae0d165716e3069605d59a75960a544cc5465445bce490c551616f0d13d98cbc4f5ca1473d9ab0448662f51312cd3a5193945516cbb79ac22d6e1733d0de77916896085bc85ea1466314390a2a8b21a98bbc1bd2eb3659fe1f3b))))
(br 142
(br 129
(br 141
(k 8 5 11 0x24625e2625e8221d362a5279ea7ca39317e8a3528873784bd049b10e6fa9d3c25c266a7317ea4ebf2762ab3190837d3d0251c4fd5d6e45d3648c9e884a3e469f2fe4e9d18227b272dd1e136a52dd275fa249d9239e852add7e2de137315fcecad95b5fd062e4ec4ba7a94c4c48e761525d9ea8c6e8fd4fa1e8e14a7127a8b8a57eae425c9d7eb244b91228d1a0e3415289712e4f536a3136a0b2ea6a9a794748d311ec7ea8e3dbd5327f)
(br 96
(k 8 5 11 0x9b12e8704ed76ae2323ed748c8da9d27855d128d23222d3a755187b136c71376f4395f11b3b4d413b3546cf45649922e7b2711a4f49aa353a5283922c469dd334735a3c556769982d9ac3d6764f4d68e4d64e1474b09d9ec9e4a17214ca14396c2e51a23477479acac8919ad4727aba7c4f84fae51a465322b335ab9192349a9194e9d42d846c651e9f518cb4ec9889a9357eceede23cc735d2c1334b9a84fcecd75711232d9226b3d0c74d8b74b32eae26c99172509d431eae891cccd0f4f)
(k 8 5 11 0xb30b39ec9d231ce59850532bf52e6225c5fd6c2974f519172dd7f313a836974a78c973a944c8b952a3cd68b0f526d462e4995f84bd3ca7ccc2e57f17988b91729916e1ad322e48ca66973d0c92642e333529fe9e0c99aa334faba8e469d14f39ca7d2d4a0f540a951e1f473a5c7b3a93527609b51aa683692cc3d68e2647ba7cc4fe08d5c8f54c8a12427b4ba2c4c8993dacc28c997aa04277210f5908fd32133215ccc53afd16623c77a8e4e1bb5f26261e8eafbbc2651e929fb4f12e6e8dd262fd47c4c57e7a4b91212f4f3d8afacc97b48996ec9d16224196bf4f26a51d359088f1d52914744a667b271de3f69e89cc41f4a33f85c83dae4ea3d4651ed326d47c8d3acb)))
(br 141
(k 7 5 10 0x5f9eccb13e3f57ea117f3713dab9124f85b9fd96fb112146a14c85d14a3a8a12ea8c2ca655226d330894ccf56eff1ba5565e49c4f4cb2f65c3437451a6c9888723ce6bf17e23d46ff1214ca253b509312fc998aba1a8deb17)
(br 101
(k 7 5 11 0x2b70997bec91bfd2113d84a62ef0fe4c5f648dfe2268b90813b357dcbe1b4b25e59899132870655c8e213d323264a9d1713a9321037109e994ea8dde0728b1ba152971327faf854a5cdd97c36273325e908998696625d231467f4841dd1e274359ee5f0d7d93b0eaa92ac5989d91a642751e2762a225172f0a1113354087f22d3321092558fb1dd324cc4eaae2a224559329d91a8ddf27)
(br 80
(k 7 5 10 0x1173bcb7294638c71317f9dea3a18ada4e3746599c5cc71272a33351bbe5e9902fe5e92c5c7d90eef519197ea744c877a744ec84ba11efb5f87da7c275fb214b87da251511248d3648d17a589722f25a88adbed17246ff84aa444843ab9232127e86d226af334dbbd46304929fafb2123f50e9b0871134790e437d923424874dd5d8e75)
(k 8 5 12 0x28c64a6652c8677cbc4b8456971751bf452a1a485faa592f49dde8b01fe4ec98693343626c112149451b066631c5459248452a2a8b7e8fd16606d3fa6e623ba2d324bc295524c9128b1124ca6d473377bd41fe46909de48c44d172113597c34928a89ae5e0a9a7bf62a60a2717a58a510256d168f13a52a4abf2425f9fc97aa2ef0ef519823be7627b0d0b34ec853323938b748c3fd82b312f45c8450c305476f08bafa3c23eb6bf7e8ab11e5f8a52fc8954a8c64899528a91525293cea3247aa3cbf4e854a6b55545128b97c5c264448714c8b9112994e93d84cbd463f676262a3115ad8a393bf4548a92654a264296d2ada8d132f45bbe66e7)))))
(br 139
(br 63
(br 122
(k 6 5 8 0x13651b2428d219dadc13b4b948a364c94a582053b4b94860d2c4cc867626446b24adca45994a4c88aa8d034199bf47ea62136a1a96a32fe5226d1511a22d1e4da8d931b)
(br 115
(k 8 5 12 0xe91829d21a5fa647e9834b1823a54a14ae9448893da2c6491a24b2322c86a2443662bf4c8868a89dc8192951205fa6b1ca225027b1fa3046099265b09128b52a3c4566649492c8c4e91a3f5031511244d823f62a8b08b4497e7ba590d14b2507199bf4918c98a899a4f35455fa13aa548e4a6b1125f9eeb63948b09d5299265192306de22ca926ac932d84325d2485ca8aa244953abf9da8c3a6464346d22486890a2dfaa9528a32422762afd03e90d38a94ee11223cfb3b45ba5920e991c3454bf5329b)
(k 8 5 12 0x2952348460b24182a3b784959243646e977c9c2e48da084c94a4d89b47ba5df3346c9a9fa1faa590915305924e45296644d1660bf4435368984db0676e9938fd14a26d215188d09b919fa22b6150e96a574bbe660917eca637491377d9239d8ee2fd6e26c26d3a26d29aea8c4c53a1b54abf8d81c54a7d11223c77276899aa35d2132bf0e22268226c2f9168f9a872d044d88f45cd532e96e8648a3051a52a94dc6d4a7d11e28d1ba58529f48f1667774a3452ca35c852c650252ca52fd322e499a08bf17e91948a31f49b64a764a1ed0f2cc2949ca651edd094d2e8229f4b29252eb2264a5a7d6e6b7510216c81ad88117e996e9669d1255284694aa92fe8226cbf94c6dfb03)))
(br 53
(br 129
(k 8 5 11 0x45bf4245173504ea04a55f9232469b14a4d502bf31d3e7104f4f9351024d9354593d7e990fd879ec8ca6a27d1a0711d66a7d13e8d74846aa5ea05b529f44fa349aa46e50bf4c88cafd0264a764a27cbf05b4fa1ea517e2fe0e9d7ea8c2790246899234204bf9ab760e09a8d24e22c4893e6a1cb3522d4add7493126c4c8991364cba5ca8d08d2624688b26a666a07127a7c4ca526d52a764a204275233507aa2d32dd0b94e8f51ce7745a95fa8f)
(k 8 5 14 0xb71d28d12f8392f2fdfaa588f89a2c13986a254a2730d11efd4090d11e40bf4748817ed2d92a31de0ef7eaa5921de8d5294b2fd329392541c47bf4204892d872c847ea525e3f642991364f855bf65e26e96c951cec23499479563a452cbc4c94a8f10d47c4c204c97e88f13574a354a14a83bf5333345892a6411e4db262afd8792f49440bf423cfd2359249447bf503150e9ad915a8c9c102c97e93998c3c93c4c74846cd64f231614ea0e325d22fca5bbc5153552cbdca5b464c542651640a95fb3351b9c92846a044091ac98a93122a9d3746ebf61e28e464548aa746ea6417e99325364bd2954c1c47932a0852a8e5225e4bd171564bf666f5))
(br 78
(k 8 5 11 0x1fa2dafda49490a39dd54fd9aa0489913b788b2fcae4e5594852f1214d676578787e88b4788f5195e4e17ea5141528899acbc2354683c54599024544bd475b2524cc1c4cafd16fd99b9c11e4191628cf721237314c9091028917e5be1e28c8d3f66699a084688ccbd32294817eccc23c9f5197e08b4da8dff1b94bd4252910b740afc469258d8577da8ce64845f083a8cfa9f044adc4d60f334086d4cafd1641c44a344d4ca6e88144e0efd1125fadc1d516304da9b4391b116fd272137077a852d2e4a0ea52a2dfb2923626dca2943145d04284509cc52a8df64942349e6d4d844946a50da9945cd51e0b9102fdb7c3c2e9161366d07aa64db2120f1327a3cf703)
(br 68
(k 7 5 13 0x43493b24598b74bca1a5f334d9f64cce6136dd3d58e3748d2dd07819031427288f23446a65eb2908d7ab263687099133358689914a4d533036eafc2943be66c94584d93211ea545b75422fc8f19286a2dce03ea2d1f35045a966add81ba4649ea11e9aa728122aa53e87390f39e6a424c98a96d0e5a2a65eb33469391399aa94c9266648c97dcec979924bd399a92f87852a3d392bb9e1aa3)
(br 80
(k 6 5 8 0x811ecda21ea31b653251074c9520b6a57485ba6c48c6c3eb040b7037497ea594bf40993a51f358193b237298389918e7ea1c8192963ba536dd)
(br 115
(k 7 5 11 0x83a2c19d4120e4beb7357ea9474a0eab2521df3343852aa43a66aef3ba8c2366a2ad0e21d46b91460a399cd516bf1159990721e4a451b249f25ae913276116c9adc94294e24688b045d6d4b3593ba61a1824a502205567d1329109981902266c945a95fa8f13221e779f55217ea90a52fd46e99a897c3d9220f5d11e22d4afd8188f52c47ba6469b)
(k 8 5 12 0x1821c5ba26c6e886995b9332428f242ef5288f1217ea6229582ef64a2c4d8fa3252f1d3138687d2829a89accc60beee2a57ea8c748c10a586c4c26afd529152a4748baa5778ab4797f3346d160529c65e1c4c974c3422a813e8adcd42a5292185b9a9f54afd51d244d4fa0b69b928a317215d3228cbf9490f64c96ba26a8b11e22d3e7d11e267414d57e9110f9a94b13e51cd51ec117e1f53631c3d93d1e16d0f45a95fa41c8389aa45d2a51fa1fb4b26dd226a41e668b5fa65bb03)))))))
(br 115
(br 154
(br 129
(k 8 5 13 0x14abf2462251a3954aa314227b094e89d468974094a324bf5b9292533d253310d62e4fe7b0879fdca971721929d9da9547250ada045f8f6b34e828e4f5b1215494b94cc516fd01d51f5b07547c8e1a2773111246889234ea14b3ad6e4b0d458226e27548cb8c9612e908d9e89d22c388f610e3a9128b99a8c4594a25271519ae1ec127a90851b049ec246494a425291833b519ac2475b948409733d9da764b07)
(k 8 5 13 0xff0f0326fa89295d2838b30c172ca44eac29cc8445a2a571fa2cc20566fd989ac9092198864bf62a7f87cec4bc234e52a49e234e5478c13a46093a3a61b2777a7694a8eb652c32c40cf5ca32d530f0e93964e771d230474cee4e21c60cee1eef3fc8c10f2f918ef27a5face4a0872524a53b2572c8c21ca532844a34a572b042ad96b3878e90a12751e4f460ba509518c6af844a8c7ea050eef21e14a67748aba358213a8d65acc4384f48954d8493b065e1022a4faa7851aa4cb0f7e87574a2e2a15694a04a521248484c55161d28b44aa43a5562ac60a1e1e5face0f33))
(br 148
(k 7 5 10 0x4ccd6fd0a9999334c855917337ec84648911d2c91d35f4d851a34276815fa756e23d3310283899204839f67b2105bcf67621c91a5c3dfb0324a3e8891c53a1822de4b5d2461f4a360cf4ea09b51d0c5992f35c9c5188f3f93d938cb5ba75320518c13e9fc609ae8a1c50f92df426e4a89d751ae5)
(k 8 5 12 0xc19d9fc90c348687d90bf4246ef8a92322e1a22a1172786cecfee9091c85ea4c5217e89b4c487a272f028e966b26e5f2386a6424b3124b2387840a742628192bf6062cc358b93fc8c598518fe43d6ef591a75ca16f0325f132ba8786b2127f109749d697238692520672a748788ac3dde49606fd0ef25e9b3b92f54a2648d258192548d131521ad172f87c354b4104da1c4d9ae1e49c14f4cc964608191c950f0f778518814e84d9d37191a7725818a5c942969d928ef1d28a9fe4f3b10fa0a7a5041673d1fe4e677490f52e4b231131233a93a27a7584a8c4f6e248d3347938b716e8b047adc9e2835f226acc55166b87cbe1a32d2f136fd12365899cec2ba6c48d2f86a26c667041dfa7d40897c8dde9d24a0ef53e06fd13181c96761ad3397a2e42c9)))
(k 8 5 14 0xc1183130f621d8227c3fa6cab0d71374c3489854a7c89c3546183270296676174bbcff3b13d146879fc4951a6b9a8358973fc3d6612f51c9c93c4c9e86b1fd5212e7f59c3e1a30421d3a6509d47d1c265d3270993fa430f77b2c2750e2646e1d49f21e3614f11a3f9dc9b9daeb4923741097296b613335ced8335748990fa9d09d425324d4a4878c1a789b4689b4ea8c46c60cd61ae992c0c21e1e2345b83fa36da878192506d60a1ddef525204c9d2754db1c63a1e11577d1d46fb1021332f3a5361ba3754a375329babcce6a1df154a494c8477929908ef4a4ab072a42994d9fd47230a788b0ff67a1a8e520a55b84ca6cb751ca6431b7a9231235184c6364c49b4ec9593211f64864637523a58459120e2a33faa4b387cd596ff)))))
(br 138
(br 63
(br 141
(br 139
(k 8 5 14 0x24b234140e64daa5ea0fb4912b27e22b9ac935125408ff54bd42a2f52b49b54850deaa92f9115cd65460ea16c42bd54aa913a4a64a815fbec0893e84de6a7d549113255a8b15b050ad29a536a2f51d325082b043d6220fae952a25162947d0eaad21a8b54936dea309d488a55484593af540afeb6434409523f4b35b9584457e82cdc3d4a6a8d7ea9082a4488a251656486ab2434faa3052a15eabf5493536e7)
(k 8 5 13 0xb9293130b97dcd44a4fd5681f55a8b7a89bab3117d82b502528ad97e62e75f821d5b1d23a32e9aff89862d3743c45d2091b2e32ff13e4a57e27d0efb11a1f4a57eba66a1f4b93d47a9519b9515cc441d4cb8ec4c428ad26dfa7496d1165f5fb9e56a91c214a9fcee0a25d057facc4f88f12e5f3f44b8acba4894388b51a34478496de53626aca2d4621448a7e95d34895f89dcd5d2a526a1529b2b67e2633515b5911e24a49d5b6f65a2d46136cb2d226eb33574b25cf0d))
(br 101
(k 8 5 12 0x64882b255a17305a686f3d6221f488a25cf0f3fc25c7e95a9593f91b25cf0d13a90921828b08ba9d4ce46304de43c93891c3e93058988d08d26b0587a75feb3089608894e81f66ac17f8ad2661453529b595187ea1d1ab98e8871213490e2248795a6c2248da688b182891128d87a8e2222cad49d0f0fd518888de8b112c14d843ae45d4ecac7f8749355c9d64e08fa5a2451966b987c8e0aef0d644ce99387521a5122495a354626aff1926923a4d8c934d2c8624f1d445131464488d2f92117e3a05134a8c9dc86230f2264861eff458e71ce88bbc8e89bd5e6aff84887d342e83f4fa22d731134c8411b1173ba43f45125c276ad988b952e7a8d8ec4e7ea9)
(br 136
(br 125
(k 7 5 11 0x13d34cac7fc249b860cae9aef112568aca8c1a546817795205cc5d46ef60c3c6e8ad84831cdc4dea33b2ae1ee12879ea42c70fa252813bd5a1b49f2a52b5c84d93f4d152376b22a477c968e879e8a9033bf552f50879ea249a93b7eae427e2edd1524944fae5922c2a92eab64210a56aa57f3f)
(k 8 5 13 0x28c45cdc9288f16f25458909ce8b51bfc4f64a568ce2b317598a3146a924a205eabf05bded533d45c3c7790f3d89989fc95530f21e608a91a4879fab6ef4dc8c448ac913214588924299d25664fc6f27e9b15a1bd6e14a9b51a2d533b24e9f8479cc3851e48d36c713f9e8b911aad828c71be861727493f2e60aa547a2ca89169b87d41537aba8dde11aad3745294918248b753627ac13e9a4568ad45b24608f627aa315b05458528a8a8dea8b2f8abacc28e7a5455a8b9b90508b4d95a4f50551d25de1164b9a5ba8916b28cce0913d686ad09b7a8acaa2529f4d2a345aa45288751882a95660973f54854b844f5528d2aaa50ce909520acd44be6d2a5466945ae61f2b))
(br 116
(k 7 5 11 0x2565767f3b18e958c71167ecae7f4914652c535373313695bf54a13645d172b27f2326e19c9b28e928582bbc49c44cfd4a2dd92212892125f12322727869239fa955249452a4b2719226c86cd6fe294f73f20a294f72b25684ccc94a0b134588b24e9fa2645c2466b2b7ea94938a6a3c52b045aeb33f95c15dee7)
(br 115
(k 7 5 11 0x7aaa427e77918a589c34829ea294ad10f46a248289d359054c53351d5ddec110e0c917e2f490a38bd6dea1527d051a2d52ad7787aa2c458bf0d0c951a42136adcd61b179d8a911f17056c1443d1f294588b549343e856c14b247552ef95bf43e9922948114d91b261a09b51a9491ca448d4690b262e0faa5425df25)
(br 122
(k 8 5 12 0x7eaa46493b548a990c7427424a9b64b0566136ad54c8c409212254a18269ac825adc2350e26d595199c5688124aa55196e8b5482fd649b08b2f860d0e5624a4330426f4d2fa4a8ba5a8d93170a18e1a5a8c5651a14aa36084844dd654a6908733946a97ecce2e1532513670b0646ef0a5cac6e982c78e8c927444a9410f4b33aa45689b2b43264a67a5847bf41f5faa590b1c3264a54860a9449502205834da5a8e2efb023d16817e88b0a522e9aef24a5488b99891bbc8ea523069b37a5c5d46ff)
(k 8 5 13 0x12522424a52dfaa551852bf4bf19252d82a37dc5c918b97e88b1722e656fd2de27052424961e256ad2e44ae123058efb27e48d670f05cc4dfaef8e8b942489bbc4d89b77c3dc2495233ec7d854d35de3ee43131de1f6ef84a8dfe44c89b1c1be56ef828c116725172fb1091fb35a58bf2a260d2c649832b87881324528b9325fb3f305f71711a4adde5b8ef257137ec16928502048d9fab452aaab92821a46f5cb85fa4acc726215a5cbf6933f8284dacc8c9172b44dacdfa431524688bab489a2e82acc89a964daa5fb3f15a0a1d25929b59b0429b17448aac3498d0c8ba044153a435054dacd8221a831c2385527d12b8b952b97e9a61e24ea313f3d13f56c84959823f4ad256c13bc7444889568b952d822fc51c3e8626c1dd921dcbea32b452952274a314652994d2b97e85fae456a96c992c5df73b)))))))
(br 78
(br 119
(k 8 5 13 0xfd212425031d29a26d6ee113626e4e25e8b89843a8c51a6c0a334bf6928b95c141f5828e91970bd4519822460a284fd142b71eac108b14a9aa6c4393551943337e8a15b8a34d58349348ad1ac929ea2055a8b12f82c4e12424b727a22e0aad07d4267a4260ac144b9c868a37f821d5ab913d21d728d8e833897cd4872b11e4f4d72303ea84d22b51208f2bcad235cc3c224ae2b4ba2255b91848e6ab91128d47c9e0acb)
(br 79
(k 6 5 9 0x10e4582fb84195057ea1d46b910720e9ec15fa3f5c27d07fa2d1d7e91911d2c9253ebf546236ad5b88ccbd1d609c2f5)
(br 89
(k 6 5 9 0x1c3070894689b4d63b0f0ad4d8b922e7fa05fa1730770c84475fa182e712ecb468fd07b50cfdc31315abf04d5733d608ad7385d1fa2e9ec4dd82695081fe5f5ca359705)
(k 8 5 14 0xfa56935164ad7eb9c5b97e12f99a1cbf8d8872243850ee710ea110e5696e738792b484bf07d252a18797f3715a4a4fa50c954717052c1473b86561eb292dc73b86661054d8f570cac8c8659ad5a20aada189b4669b3b87850bf4e71fa73b862639c083a7ca5faf5032e9a895b8cb7ec4dfe13644a940bf8dd2446e92817ecd44bd962dd2f358479ae5616456a1e3622484ab48d89b261a2ac98c145c8895b88d1f48925e9b609493745c8a34dc35fb0f1493492940828e92694d9072524160efd70a8460840d25fa26b498384bd932b26d5a3f444a94479fa11a5f97b2452d5b9aa5e9588f2fe37598684da9529136c992b9c06b19ca32ca0652294a134844a95362fc28dff1b5b9297088346bd62e8b))))
(br 119
(br 136
(k 7 5 12 0x5686984c9d0f14d1374f4144d9573d8793d0ee414cf4f51a8e11a6d306b7230dd9b9431bb37518879f88743c87a8e7afb11a5584894a36c142a4d69b0d626ede8710e23cd673878e91421ad362b4ae8710a1a5d2ab6393d27f2f3a41f69a2b53d0a519dbc529ae1e2b67f054587719c9ec3c4588b3b9ac10f4f0ee4f65f57218458c67d21e97a133d35c15472b)
(k 8 5 12 0x7d50a8c73b04212a37a87aa8dfe3a463a6c304305099eccdcea39aa34459132268b045d35ce44c8b42a8d6e4d48b74a947d93d1d5163d450c3d0e3ec19d0f89a2d6e22c5490f3d21e8d658899ac89a5648e1e4313da68817aa4e44c5f87a2c469ba39c65c9c9988f579ec25471d069508cb558358c14d834a849b6599e1e28432d36142e9304d219c2859635c3cde52cac25ead25e7d218d713458ab94b2b113b792339d130da8d116a5338a139c529de4e44c658b21a4da671099794a2de275721d6ca4897ade260469451ecb919ad4705))
(br 69
(k 8 5 14 0x2269a94d4be42152ad295424bca37a93f12f90b25970f0ad1eab7408419ac4dc8426b3b2fba54a192349eb2f142bf0f55b89acac2f8d2193517a9acb997933a1a8e1f1716e5293632d33242868c99a88da95368f519070be815f8144de26b0d2fa94c974886b2417d1d4086f43d4aa912743e9a2b5925350743e42b789b9c152cb9f8cb464a6996b79088bab45ba6ae75f840db44d8b789c84408b726deb1751bfc7a85495b079d85f2e65614f2baa97a8a995c3c5689b6e8a995c1e422a4548a928c3e7a17c9b26e2424f6926ecee1eb75190f107073757e4ac9b9531b0b734c1dd3110a128c8d8a58889fcddd27d8b9312622e6571793890a946f3fc26e8f8b88f4860e46dff5b21e6b4d856cc40d7079dc5d6f05)
(br 99
(k 7 5 13 0x98cbc4de5ef53ec2a5f61928f97c5c55a5623e762ac672a61e19ca97d8dd49e42374ae843a88aecf6665446ebd6570f97c444bd1a50864a6c8ebd4a160854cac2e67b3312b3595d1532b09b2183391f3b95dbe7b51256aa8435565ec1889471ba1366b3395290c45f6870ff07543aa4474b68d5691d1f69723aa160c4c4684da35922ac9fcecdd88a26e9)
(k 8 5 14 0x294cf0f0a15ba1c2dce6bf2da2fd6ea30ad5592e2fce90675b91b73a8d4a45c4ba344bd46b764851adc2ac2956ef59797e1eab751c5c23446a8d92e740c344160e5f8bf17eff04dccd7e678d8cb11b46c1c89d7c41582ff2fd2e464305362fccb0cb89b0666970cb4ccc63045fccc45d9288cdd366787acc28d5a2b4cb1968310e44d46b78e83fe26a30fb1f71d4389592b8ec4d46ad40851b9c51b2c3586b3386b6590d10919c6b7ac5c879972b51d342465b1cc738e70f4392b28e338bf1751ab4137848e5cee946845cfb5b859a8685107131172ce0ee98d99c7f8ffab895bd4979cf6317ee933886afc9abfc42ade36a35285fa1eb722e84a8c8ea94569457a8fb43c9fadc339aca39e86f27f0913f2f9070774a3622a9))))))
(br 148
(br 129
(br 146
(k 8 5 14 0x1827d09ebf43ecd4fe4f43ecd4d7051961f4fe204d62b60a45df61f4102c13e9ae7a870d24d532464569fd0211d28ab47d102a116e4cb94408dafb102264815688150850ade3b3d4395b2b646dfaad07d36a6c0daad4c87e9a5433d0a5368a57e8a11829b9ad4e0a4303f502ad2850e26c59a842648d599660a910974788b9ae0e133afab4a5c5d6e294ff45e331316e9a966153279c4b3528a31d54222c23d2c25cb32128b38cd429a0a4fc3f91671af9059a9b5320a9b9e0e71142568d22947fcd48ba671338c6416ce73f8a322e2617c839225b5691350add02bf)
(br 122
(k 7 5 11 0x27e99232b327e28dfe811461fc435f85fa328114940946e156931465331b0a32fdfe32c8daf817e5f9f8a191cf4528a391cdd6e284519c4509466970ce42953651c4dd6d6e2728728c27ca3389a5c30707d3486f2847f93e690715f96699908458a3a2e2fdfe8bada64b227c9ebfc59a0e9e9ac568ada49968728d02fd)
(k 8 5 12 0x8bade9a9dc4c53502708e195a84285c23855b7d90f1372b658206b6acadc50b86273d11a658cb17ead276102bf11a598dd756e70cc4598358470a4b67d4083facd9651c9f0d6a3c4ccb0e252e2614b8bd1d6e2845965a069b191354c936234a332e6246e324c44c57e2627189c9d1910e2ce2624f3d84a641c67227c4fa0440a1e36e156b9444e3644d5a09191ce422583350da16e8993c4e7a4d4cb98c14839661472b4084fb242ca8cbf1472b56859166990b7738439f4be65a0428dc2598751a45190f6f40a867a204409a43a8a3408814cab66232c608b74f91a1c54b490751fe995f9075196432c83c5d0e51a0632fd)))
(br 122
(k 8 5 11 0x4bbf42fe86e527e59c8c4fca595a81708708e12dc6d3efb23650c8da8e5612b98a8c22d6e26d4351c6dca0a58da2c59d7c48d4617e65a2cada7e36b70a34587128e562cc4ba2d3d28e36fd90bfc1fea390e979588f29eff0de871febf8d94f1bc28dfaff03793ce226cd2e1999053842f9065dc6f51dc246d6f214f8659061326945c849f9ac4c936bf59c1c4bc568e115a9b90c1c7f8ffac95390bf42424fa6421cce817e9fe662dc17e92a05f6a524b2325e7e8a51c29f0b2a2d0938a060f335185ba2c9f1424c8a1ac87fc18e795a043866227d5623c90bfe66384479fe8b0fa9f13e812194939c5f1ce433fa8c4190220c8bad8810ad265ce8b132659f87da041f67140e0c653fafe3717)
(br 80
(k 7 5 12 0x10f20c7d8bf1f76d15b2b8da1c44a32989077e8ff43cbf92a8c474e23fc3ec1dfa13d3fe0efd2867ec14d224a6e86d4957e7113138a4aa32326ec1c2c8dd90bf426b071564a46443947077e9a484856a1dba0a3a4c1dfae18ba2c7084d67f0721e83a6c838c19ec9e0a15c9a80d9c52556a057eb3)
(k 8 5 11 0x1190b389883a2cd6dd18239443d833d988b31f459c4e4b0522613582b056626449e371372883843c1d02fd1278993f838fd44ca4c161eb320a3861e2054927a4f5327f07184b8626e5568c9051c1c21e56fd3e851bf55a8126628e362a28b2672b898bf102ad8492b26c2066a7d132ad87b949583f57f079987fc152e4144c9022f913379ae1eb392b9c8790f21f1320b07569ba24a46ea6fb24a4bd259f88998c3c9e8819289924695ab44d88156c961ee71312628b44c15ca0f690a6490ab257e2617c5687133c3dce6b0e22b5320fe305319ac3cff44c1566cb))))
(br 142
(br 101
(k 8 5 12 0x72c2497897cfd1655464a628b518265ea3d64b2307547cc45b88c9c4b797cfdca11ae759c3c232812321fd735972898a7f217e8811928d192b786c4c608da192fd21d0248cea4654d48c48e33272268c9ea7f29a1d5fa06d60d7c4c8f536c8d1f4f11a46472cc47a94f1fb6798975462dca6d7e270f050c2450a6d0e89cfeb3030b93a9712476717303436c249443d72999a8992e4898490d978812644cc364243c992045c93240cc4408b93a93323518afab30908b2b25b9fa63031363f88109e573e85c9b49b86c8d0eef)
(br 80
(k 6 5 9 0x26c4190926c8336bbc5c8971fa6f45966e10de465098b913709091de8943917263197e9035b822e6789a254681)
(br 122
(k 7 5 11 0x1826b48e76146e7206fd2da0438582304ad166bf18277cbc878fa52a8d031925e6084be3221f373bd5a8143877a062cce4a51ce45e964e5de8151a243f4e13292328c81afce23bc60a472f28c418fd2fafcb22472f1ca17e835983bed652cc477c8c630f2aa48c77a2d1f03b095b2b220d66435312b32318c3c17ea3ad8512b6bf92c0ca195645e1e242fd45bfe9699)
(k 8 5 12 0x44e2e44d5b311930d1c2388ad8980ea8f359192fa8eaec12624fd318c9194c5355cbf4a58b74d6c22dd2352d5a4d427d1f234c5722b451a6d922044dafe33250bf1f47791789a2421ee189ab48ca62fd0b33eb04648875fc94d6464e51922dd12ef193254d8fc27b3f6089f11287569192e4325193e912c111227e622fe121f443b04890fac91fab6ae24626e4a710be91ab41fa9f6096456b24386623a94a0cb3148d0eb910e17d4a17d8289518609646091a711318bab4368e2bf5b96c7f8c12067fa648d206b78988b116b709945a8dde2dc70ce5171927f84ca3e072b0fe9592f2cc51a2516ef56889a3d3914a95b942b4da1fa6b47946ef226b35c844c47a8d82590e3350ad2fe126d0715f8bf246ad51a045cb94324fa48d5aef15a48c814c88b0ef56a06265face4ae7))))
(br 112
(k 8 5 13 0x11744e12e7089c66730326a8788128d4208b20626c111989822e9e7190c1c839324d53e2331340a8e06dd097c4c4bd2b4f9ba59c5e9211773c1c45e0ea140834856ae693139884fc6c97c5c40d720dd2061ea350cae6a1074c4c9569576e8dd41cb30dd51a0e9f5cc0ce790bf448d4641c4dbf64246c8dd1c73c8e72046eb3171df23aecc41751681881599062af03a5c853221d390c1102878b8e597c3e32f5)
(br 139
(k 8 5 13 0x554b984b9c4c491c66730321e5089d94b392324ec5288b47c866b0781b746496613b22e0e695c94222703292a56e859cacb0c1c41e92a117edd9a8a550c648a55fc4c136a55f9ce50c1e4216e9fdb46ec0e32fd10f448ef071459ae5e1945bd045b8b7a09fe2607f52ce4995f92f14d5f8ca1c537732465f8b91366797c1c324ca11287a0c4d470d10358532116c128699988fd4be323f443546c122423c86cbe0e7ea34394812bb31486861650d7ea6682f5)
(k 8 5 13 0x9b13e4f5dec11de9092183c0c908831f456cfd0216f4d04c9fd1e6b09b2784dcecfe8777b2c9d87d4f8cb43dde077a1d5a4d8b93ed2e0725045cbd13849097a89ecd4172879acad1b166958f58d89aacc4c9428b83c85fa41c3961347090a2e0e4250756adc43d097296677c8c3e85f9fc81c85325ca945988f2cd720ef519f490966b95287d0ef3ea1cab1079d9565917e839421fa7d4390f55ce4558bf50c25033507d48d5a40cad45843c3d131021166789a46ad77b264ae713246d7284859ae5fa0ad55890c1cbf2265f8bf84ab5169901f6268b77b242fe125ccd64a5093148437531504afcd481518c909998a06262b41c516b929b3190bf49a8899215697e9915a3eb2411e23eb62fa657f3545909146c94dc960607ecc61e2ac55881d6d169990d05eaff)))))))))))
(br 115
(br 93
(br 145
(br 91
(br 134
(k 8 5 14 0x88a8c9112fa791144844c755a9526a4d877109879fd2ab112a47d46254a39a825491504eee90e9448748da9526eb37d09d48cd562146548519c435ba4ee895289b21e4da8d1b3b13622453aa546244a91465446b05151d6cee895281bcb248a6c0c677ad9362fa25634d0a3849362a4b1468b119629d52e9488a726c84a3e0d6546135387a8d127520254ea21567a254638f81b4c6950591d8229acbead0ce19e22899f8444292794a81255463940c66744a553699)
(k 8 5 12 0x13fa191133cf49d27e1d3294ec5444480ced12404ff28c9b4cc7412b119f856c25d21d33b80846a22444a5749622543199e7a7f236113112667b217a81c512a310f9da54276634acfc27b678d84ccf49d933019fc863aa909d406b62c43ba3456cee954d854d35254063b0309ac1c709ed424255a06d41c4847620eb12fcf542569fd322b51a202b14d883a048891f349dc3ba6c848b11628eaa6761b45455a175525f949672533d0a23fc9eab42c8a2f53197d327f15a4f4d24767623e7720684ab53d949ed2ae5))
(br 76
(br 134
(k 8 5 12 0x43d3f12a74892d2e3a3a6b31f0de3a51147458d044fe6f3d4389fb9451a0f093f87f2831f0fe4dac44d9d301b6aa4a59119f8a3a3811f3dcfe2227f45b0a1d2a13f8fc4488d8431843d653d35a5c2a95732d0e6f598b31114a8a6cdd5a875490728a52e3b610ce358431614a9ac7e8712a0daa90a98d98ce241c952366d35c3c358e687aae27a74acec26f4d892ac2870cb8e8a4588aa1d5092ae63bd8ad1c51db0c3c2c96226cb3d5c3a4b2848e922e95399eef632c891522e5d2ada38cb12b11b0cfcff51)
(br 114
(k 7 5 11 0x11d41c1fc95a1c2484a0e21c4a4b28d475520e31170890a9b3f109a5c7e86f520e5691145c8fd1d1a3fc4395b097082349d7a894a555b09a188f9749491710ea287041ea367369fd3725152137257089b14b21d463a3860606d3fa6c1fd372183cf428e824e5254684a4aa8daea7b01)
(k 8 5 12 0x2b4a1a0e14fa1c3e2203fa6d5a7120e43e5688a1e2e9540c95884a555a4ac8bab49584ac255b434688d151145a599d2a1072ad44da874d90970acc405474486d1bc3689ec967e4499c849019fd0d3613f33c45c249507242ff24a839fe36a1c56883cae7a7f2364a494ab61249490a033d203292b29485f4867b119fd0d2a234808691b41b6f64d4a88093431a54b2a52ad2f88885b67e4394ab4e28708d1b52a1446d4d83698d5a7f54bd42067fcac7aa02a586b38480a6e7b3f0e126e7e3853b21598909ea7107127a95cdd0ead5492512533cac4f48dbd50e1b48897cfea91591668112f809767e46d1151d0190d0c40e1e1ad0f06131bfc3e125287119fc7c92892caea2ff338510da80c8488cad033fa6d2b1d)))
(br 70
(br 81
(k 8 5 11 0x2cd2f22f110b365c0442566406071d0fe163098f9291033fe52ad12f84863252957f91d1fe8e899882256339152204fa3884396e733580b944e8989319dc7c8dc3e2e23a80a52ff129a5c7dcaf51039e903569359d87d41cad1cb479483fc1c94ab62e0597fb947d588b30ad9784dc25fee570c945663e25f0923a43e9b6d5484963a366231f0a7548a98ec3ea20fa4492441e3e2ce2a71026e2b0997dec8d85b449660ce5954d866b0d)
(k 8 5 13 0xf507786ae486cbc1726b53cf47291fac847ca22e45cc7512879e91d3d472cbc43e573da1a546c8b35c85ca767a97844acd2a094a1b0959a544dcbce3071fe3d61e254b12e61a7288dbfd0f0f58784b0a23b9fac4a7548449729d097449735121e1ae524ba5421b3f25e3e55d3f7fa1d66cb051549ca2367fa131d2373b23a86a130f15243636436121fef549653674a8ff25646e2aa913f46c3ac46a30d9e91d13f5392b8aaa422612e510f43c365e46d2907b9f91d386373d8188904b35a5447cd62864938886c25220c6772866f54a1d66ad))
(br 88
(k 8 5 12 0x11b9ac0c4a91b4daa426c9f911319fc3f89f9fcc67786841e367d05f86a54959122829ac352a7f2127a89512ad986a6d526710f4e925404da24a1966b0f86901206809b44390987c34fe242809fd42036a064b549fc4261e770ee70a743a6024249bc6dea2a48a9b29b8690f0db0350e4a873e91115188c341f61a0c70f5489ec7c18e7af521f0d4d934728ad9dd5227ae5a18e921aa50e986c266b0144a8c1eb0f21f2131884a549a9467f0fe5452f27b3f3ba6e1a1dc434ea224c66f0ee54c7744a8c28a36448910354261e95319fd52cb)
(k 8 5 13 0x970599f43bae64a166692a446dfe87c85eaa3152959318191125e9ec7d31728a91531f1527fca5ea1679497240b94a5848c24d6b392ab421c90d347fa18e5494f517290d35c21fc4f23f2b21eb321b2f10146d524d9019ac8480a5e90a8626b213f9ee0e1fc879cb1d1121662ce1e81ae63b31117389528aa3b0111f2ce86708772367284b8b9fc46cfa3948ac6ce28705b8888dc863a8954bd4839c22749b8189b1369d59c9497a1e43d363951b444fe2a30f1598f8779a9fd7223eb30b619d1159a24978778788b9c51f3fa6d530d5189993f80cd49a8891461d492cace33526e1a7708787915044d467f0d9a9154348689fc3602894dacc879474c426e1f15a68670eea3282a69fc3fa443f88d9fc764d6029b0891de7e27f358d92f4fc60e7f41809594fe3e43c2f90f3b8b93a82ac0537448b6a28786aa5d2a5)))))
(br 129
(br 91
(br 68
(k 8 5 11 0x23603494ec3c87a630526a445323fe521ec4a6627f5188d222990da4c4c61dddea327ab18693b292b6cfe0b1b04d6633d0de9b7e93127aef8683fd2a13dde0a67f548814a602fd1419ba8e264a521e9b9dc351640549414a3c35070ee1de82a2ca2a1d353b21077147430de3aaa67a1de54cf4909460a9a6bbe7b3b2e677d1c9d8eb82cfe1a1323fe529522d3f9892112a90ccc204994a83d932952fd0e031d)
(k 8 5 13 0x90a4482a3445946650749b5164051b3d0ee488279dc7f97c829fa913d82fcf4424e529c1c913fa849889986a3622c424be9d284a1a667a56d431b41175b929094fe87319483aa9d1174ab42533f3b8589b4588b1489dd1a052c06425d0e2202a590a4a1323bcdb259fba5169b105ac8a99a88b1de5226413c1c4aa7fb7ca43f894ba4ee31d0e4a27b3526e3a2528493b0b73f8284d4c9fc8ea0a26c4dc75324944fe871d1524748d9f8717fc6e526d9882761e7775892cec3f9169909bc1a6617ceb9d8909fdfb298390150d212031d1499e91a8ecec4089d3b827f4384a867b0528e3ae6e2233d3a67e3a4ad41c3f5258d9258396424a9ecfe228dcd6b646d0941c4891d5dc9f3fa1ca4f695))
(br 61
(k 8 5 13 0x1733d13d5ccc428e3a4848dba66a10d44a0428dcb433f94928c98c14a79dc86a2dfa11b36d0ce16c8a31259aba48e9fc2b277282e924247682894e874a2516fd80a949092b4e95a7285192b591014ec863a4fc2055b0927a4f55b2527a4155ae51ca849461b57228ce544840c155a0bf094452b1d3f85f0a386a633721a8b1129520a5184ea8dd23a4a392ca4458a34088937c0440825636692c8691665537cf5fa4c49b921445722e6873d70a64988891b295b0887a266a494ff8482230f3ba1c9491b3ba56b221e88a04a486f94ab43fc7fa3ae42253f8dc34254b98e887bf653310ad2652b258281acfa154519f60205e773643fe3659293094aa048095a24a7ebfd2a9911d4ea363a88ea761e8921a9284abfe3624b3f10f495fa9d24a3a895a1dff1b9a91146c4a92e165332584ae67a8d)
(br 76
(br 146
(k 8 5 10 0x43acc21d6627e7f36c4441d16a514d3f8b912a425727f888712e459dbdfe8d21246933b0931296de26252a7b4127a51c7602ef059966d627b41838b314a8b0e22f88756a053a17e25dff414f636fd0810a12b622634b8728e53694c17cb284a04588a12b52f1111b4da94fe2550915a1b4ad4da13110bf2369b36a94424ca0c7090e24356a050e1fc4690eb30c61b4febf0e5368e5bea6c1229d16940c260a2cc6d5fab4df43)
(br 142
(k 7 5 13 0x10d23698afc1fa8921aad82856a627f5f97c50d5a27486a631b90863142449fd462041fe86ad2222228dc249b1bca21bc8898ca3a1a267aef048623430d68d4b872d853111170cf50e1ca6d21b093fae495845acd3f9e9fa2422fbbe3618c424c6872229ba1a545553b01)
(k 8 5 13 0x1fc88ab68f2b08dd1e5628a4ed0e52e91125c826eb33fab821ed65aeb33fa193f27f43878e90954dc444ad0e524ace18dcf49092145dc245d21a1cc455656155849fc83c062e0e188cad2927e7088977cf636e51173793d45d0e4f44f5032908780c5c2246b4b90e1129737c853a4a426e7b112772127a2fe2e90c1d1641c7492aff1074a8a9152409c43fd369598ca4458893f8b93bd2e20477a5c174c67f2f8bf20486222894d88714297116206628937cf636fd13d8891183881445477e953222bf2624c49bd04812b3119ebbe36172809072254fa3bf42253a2633d8dbbe430d)))
(br 70
(k 8 5 10 0x46c112ff8d94783a5446d1220e7f23747236ff949252131d1361de1329112425721bc45c25026b0eb41e125c894c2512879e92522c2064b091fe50d131b1168688b4263a2e50d286898dd1c4888da129544ca60aad2024363a2b4ff949291feb19288106d44a1d3a10d9cc74224c64c5fe49222839314f6667512e3f87d58c96124744acec369d494c941d4fe0ea8929a0d244d36ae979ebbc2269a4f41c4eb570e33b9892992bfe36a3)
(k 8 5 12 0x5493d1531d59ab43b8b90ff8d9c4368a73f5527514617d528156cc42668920412eef27d0c86c6e422668bc057e22472a028726292a6c26d3b218390121a98c74103019a881224ee4050e2e64a9d112204ff438ef3b9353fe8f1b51941414a3c449fc3437838d04ee1df478693326a3a94d172103a9fc224fea926a4d67e77a3c6c20a9b1368d9fc38a1cda0d91b35d88d0c3888751a751b3b8244ea5345c95d2a50fa224de256a91b452a448da02893f8405130d14a8d9126d4b84a9fc26d1b3fa944a4ee254fe4a602972e80da7f8dba47793d45d4280b944d4adcdc9a8ea25c77a6bbe370d043a366d3f9430c63fa852e3bc3e9df1b52c9546b1)))))
(br 89
(br 70
(br 149
(k 8 5 11 0x20e3dc7c4093227488932b93dc3c5c90d2e4f629311454869c55a3fd960c2729292a335279ee96129838cb37853a2e231f0f69294e5cc3c2e4a93e85cc45352a6c2ff9ea1c8881ae233f25c15d94c1cba3943da2e224f8f84b9743d9173507b45c461e27e8710f070b93e8a8c46b27b7fa5414b0713ba1b2c3493b1504f45aa74b8f88b20f1f7f82873d4a60e87125a19fead24a50c9e7b9f850d0e9913da19ec6584d20437a64f68b07aa241dc9e564d6b93da761f05)
(br 153
(k 7 5 10 0x26447e92396ae1c509a1ab456b2c23a4f8f89ac1e1f4b1fe55c4bd0d5a2656322dfa14f0f658b906b43ab465932f58890f21f2952e0e951ea1318ebfd1f7285b21e08271aca5c398d24447fb953538a1e12a31c26148ab85fe2e45c9fb1f1131512584a8e6a4ec37a2c5695b51c2450d5a2b45d8fcfc17292c3d97358e86321e6b0c61ec7c87a6a224b5c1d5a2a4974cc2443d962a49983a2e233d)
(k 8 5 11 0x25301252928ad28b49a8c1425d2a0ee3da760b0f13513a9fc55fe20a8b0ee37898d2d3d9ac7426b053b8ad37ca61e09acfcd68710e1ac534543491256a660a6f8fcec56856c950e8b86f222388de4942b67f114d49e87146222a3b18874d6866304f4388721b3d2a8a34ecee3e21c8e93a125a5c14a5c7432e3a5291d4eceea30d1053b90d12588a6424622ad43cfc21e960e34b275461dc5392b51276398ee9d65cd61eeb)))
(br 76
(br 149
(k 8 5 13 0x23f2128288c3c41cd62b845afcce2528692992c1c88886c1edb1f045c452a252296a31192c3cff43843c14adc448e90f869c419d0f2537a6c19c2f9025722243486ba5966f4590d0a0c1d1186a3b5111d568957aca47f869888e926f112f9114349b3d43aa40f74327f25828f52fc7a973211b3050f61b63f3d88b8445cde45d11458339bd3a52ca1a0a446ab2112188ce48e8a9d2e0b318f94f23ea7a04ff24212b31408bf7f985119491d17c6f1298f93ca1c3c5c9113fe3a952a624a86a94c24750d88afc868a587ba6a247c4c61e5f1058fdac82a425366687bfc226b6285c21fe895cc467afd)
(k 8 5 12 0x21e6f13d9092116190c163e970a69d26f45aa43786f40a7e2064a1119fcf6424444a9ec44503251ca21e7f1d15a1bd13058fd0c475122624151192d0c82a4b072224455a222ad92909444cb223438ec7d0e4ec3789da8e3b0f2b221d258ea2210f3b548adc45fb1f86911204496a21fa9dd64549fa51d2e3e8707e99d0e6f8bbac21f1123e9097d0e2b516445c21473945c8bc85de20f21080b2c4f55a87a0a231f7290f21eef13d888bf7fb864a47c8390745822e231f41ec72111219d3b23f514391145c5dfa06752a8c18d17338a34852e891fe45c90b2cde8b2864f6124f5418889ea2309729092a2fd8b8446133f28e1e4f4fd7fa1e3b33))
(k 8 5 14 0xa5c2433a2afd1ea1ea915694717116495575690951bfc22c7b26c40aa5fa1ff290acc4652911fe47ca8cde22a956cac44886c7c9ac950e0409c50e4ec3c549021983899d0f1f5191708101fa24cf3b518a326a550332973b4499d0f1f7e94d26a39492cd69a87043a257e20e774e85fa248b115a4a862a23d6b2a1c7e2e153012e60e8733bf41fa770fd9d828bf4ef8b89667448a8d4c1c63ee543a8c838fd0ee2761f15449074591510f8a883cd4e34d20e87bf50ee9998e51fea6b84434448f6bf22a24b514569a86a1ce3070bfa88bf20aa74489d545722fc5fd442e48190a74e217f51102a90de4450e8914b828a7d44a9c7d0eb933bf452d525f92128e2a6bb117f8449bca19ec21a7e9c6a22a62a8787ba656a5)))
(br 153
(br 81
(br 119
(k 8 5 11 0x1eaff08d7fb849ec742053a06731d3c3e9354acf4ad4688d12aa6c6c5343bd24d274a74db1509980846c548ed45fe1fee129ab114247572998d840a64409fe254d22042b65e87d6c968d84a5c4c5fe3fe428b88dbf682534f51fe8d854d3613155887ec549e9473e8809c6128d29a3a4d2424fab19a89a86c2a6c272935202718492c9e8ffb0a8e631020c6537fa644c9219893542487d6e7ab78ea242e8fe3d4e52591b1c24c9fd7246c4d602283317e8511fa818a9010e2a9b099c4851720636729fc9a91d23753299dd12a5)
(k 8 5 12 0x5894b1b22a87c04225fa526a60a49d5d2a5293158dc7c3b8ab849677ec1c4ee3e1fa98c7ea60ff2fce75713b8f8fd4c6a6678d91141c4463f530778391f0cf077e9075ba749887783c6d2b210839f483ab51a234b110797c444bccea54485d157070ce8e8f588a248fa5e8da96864c444bd44490f8ac44838fd88a642b62a21301445120972f1fe0e8d4a85fc1c276028d8bf839c51111146ab48093156c74446922b7492929d8a94a11d8f9639783343c8ea353a898096347c8f9fe0efd40c5c7f8bf2631723b1f1179ac048ea62ff1217ac451245c5fa3f51090bd531a9bfc4e89dce55b9a8a0c7cbf11b2f8bc054a24a5f96d4d4bf3fd9c92a3e1d53b3f9dc29535286a92028d9797e47c5166b6f3fc5e0ee5))
(br 49
(br 91
(k 7 5 10 0x3955a7f15a7e9de910da3bc749ca6d56a2c484fe1cb291164f5fe3fd012fc76620ce4fcfe4588b77d6c849166b8a9d695109889628e8b1163010fd8fba66a4744c84cc063a8b778255ff1d0ff0a9254cf63458476626b8dbf64289)
(br 76
(k 8 5 13 0xeb2032110114d7f9fcda2b52eef2224863655c46d0943884cc4fe22e3fab623434a9110dabf0eb888ff9884ac6d1794ab5524849e8bea6c6c2e8ff1bcda51d127f21ea091b7fa5ddef508d2062e44443898cf488cacbead548b9112205012baff4bcbc46cdf21778871128b08125711a18ef97c7c3fdde45dd7094ac74a19de459213bc2847f2e8eb3d0ff3fae6360ad8e8b99880fe5d8dae69aef4b84bd0f177590f13d88c7c46ca6cc5172110288c5c4094112b1d7fa8eef44bf44463e11a6f51d0111b25f1d4a88d43bfc243437ac4512e5)
(k 8 5 12 0x4aaac2f88748c54262814a84a9851a891de234ef30a5c7a88d4aa4217d0f08da7a5c80a265e8b12e3fc0d52aef0ee4588744aa51a1527712f210ee257357f93112f49116a91d6b98fa55566711b9892e1fa72cbc424fd40a55561d6a93943f4ce3fcef8d9d62e4ef4b88bc2492c3c2061e45c77c6e131db3a541131f8e86c972145531111d4abfe562e50977cf47283fc44c252b1d7790992cbd1aad056a544a912a98890f2221f4174fa958aaa41752a213354bbbd62e9)))
(br 57
(br 76
(k 8 5 11 0x1294743bc83b94ba88bd4838ef2024050758b94da1de749b50745a84368174ff0772ae4405fa4045ba0e4c4ce41e024462efd458f50673d242749fdde13d84a0497bfcaec4422cde888877fd343fe9a88c1dca89286779ea4a41fcff9494588bd43fe524be2325468ff15298d04a19ea3d60f119e84091b4a4ba5f12b4f6830722eeb7e9012b24ae231f21e8092f7f8b29574388a248091b7f9013f48dbfd121fa8b156812fcc495a2e55bae3a95)
(k 8 5 14 0x4582fa5419c959de6a9d4083ae22692aea925e41c5387a2c808ee21f499589d758951ff219889a9de0e8113a3ac8e9a47f8d2814a99dfa022d2a5d54c45d2ab044c441dcfa21d2b155485d0952eaa596b112922440c5d562245caac2e60e43aa4759129510222d3a2530722e894a9c5fa21c3bd169d09545aa5968d1fa7488b388714e9212429ec040da8b88ba54e1fa77a45423f48f9fe672528ec043691a41ce97ea3aa90fd2366a27a758ebbd12b7))
(br 69
(k 7 5 11 0x34adc88a0234a64132890898abf45b933017790726b010a91f60ee514a0fa9fbfd5a0fd4b9449980bbcbb2f2fc5593526a7d528fd4c94d3f47e9d444a4a9977ba43bd525090112d12534449eafd20e2c7357e9d5d23fc7ea0ea91071019dd8d1d44a956e2025b93c7e87e8a93ecd54a2dc4f64b3588ba5563851d1c3111255bc1c94a3b0111f496362dc4497e7a88bf53321)
(k 8 5 13 0x3a4588b11fae9449dc5891a0bb1f958b11968d23a999f8bf2c45fbf4958b15bc7c2c4999f846cfcaf073383eac48d11a17d32f54747493f83cd6127f1d21014256e8d3583b91508dcedfa7774a943a54a911628d172474b91d2808b17fcfcda5294729afd06f90c7512993f90f14afd25e2e419dfa43cdae952962511fee120244889408ad112fd1c4569b48137a652eef0b1163114048f972a50b9908b99ec1cfe202a72c51a29c0b936a6642589fd12e5)))))
(br 81
(br 141
(br 119
(br 82
(k 7 5 11 0x98a243ea5c2871713125915299d51208fc34a72f3e8349f4da1fe0e3151211f90e1a894099c3288d3e90d066436a7310ba259b5361c4a0a2f3113186a05127f28209798c3e863d4811fa74a2443512b7a981c4a6972255677)
(br 138
(k 8 5 12 0x13651b1cf6224f51d3aa2435844cbcee0e27d0fa4bc3ec7e22894baac868da2852e1b492850d8e2e63135259fc77274fa164444c67f1b44bd6f0d44ac4ac822613352de5e494929fcabade6e21b2f4c455a6335a58d90fab10ad338953faa42a55b55e3a9a90912eab88a267a0b79bc443a86d1373a98ec735a4a3410da0cbc4baacee1fb35212426830d11a8e91d505fb3144892a355a4dca0d8c1dcfa5b9d44a95b3b83e9dd2eab3867a81)
(br 75
(k 7 5 9 0x86a8650e22891352734d86ac421b1144a6429289265fa2ac505564186a0446850512671121fb113498d3210d44888a245e6b086d05023a6227755c7c8883bb84fa1fe750fda6c45121f44266a4247faae22894684b2344266a42488bd6ca895887ec441fb1144ae5321326507755a545588d287213183baacd2234ab25a243b9f5033d)
(k 8 5 13 0x11d1ea9ed0c4c9022348109b5ba667b0d14e0ea8d3387a8c6993fbfc264b73f68250497ce459e133d12f8685c4ce3bc367aa1ade3a1d34121a84a3b2f11a97a833907ed8e5e0ea691fcb79bcf6222351713d3baac538d611726d8c71338451c4ee759a82c622f52234310958a6e4266b0d04c99c3fa9e1ad91fa4265e2a52f50e3a3f5099a8869533723aa726a3d6cb57888a714e7311a7f2223a935469214c99dff3da68b711d23a7755a045367a40a8627aff29e6a8d0a218c533391d40831bfd1d09b410921ac7e755ba666289))))
(br 139
(k 7 5 9 0x26a4aa34234a72562b0d15b86840a964a21cada947a91d408a952d0e624c6530f0fdbb9b29894183892899296635ba98adc342054b25081136a5a1cc498ca61e7f102434548f6893f83fa262a1ec4355220e332e9fd32bf)
(br 59
(k 7 5 10 0x2064b1f2870f06944adc40a0e1c41d4e28952929444a57a887cc63a455090caa1c3c52ba44541d5d2a57ec7c8790f55c1e6aa91478397e2de5e18c9d92998adc828b73da963ee50758884a8e254c7cad853389530f40856d127509587a056e2770f1fc4b88798d135b16e97844ade1f4d25f15588929fc439c443aa44e87bad8c21fce28917e3f83fafcaca4a54e830fa887b125a0ab7538fae54b0d)
(k 8 5 12 0x2a66b4314e14f3d4d441e7ae543bfcbf1c24a56198a6e14afd2530720ee54368e254e51ca41e6a41e8e4ba19fc70a6a385ca8687f9092644da363ee52da4d6622061e564818fc352e2631f21a811d25361a4347e972ff98aa54a4c44be62225ea0994d5ff3139aa42633d7f97ee514e29c5056f5b8784da24a3a957f0d13d4c476622761465e8fc547e9722c5d22dc368657ea047f8475d55b7ea36628911d1c28fbfc475028998c85524152f02053d4bd0e124a488cd4a1895349729782c7c4d63e92925a69353852908da9c7e62ff729531727b26aa3a5c504b2172759acc4b39537ecbcac841409593d48126a416a25b9413f935a9a26b626aa0ac6818ac7c4d53b09acbecf3d9888d2c43d9052a512b70a74484bd04e281adc3e1a63))))
(k 8 5 12 0x23a673967241612632a69703bce63a242a8bbe9a426630f0fa4491a47c9d9090f21e8fcd48fa6247e0e818687f0c646c7dcb3b25e21e0e43e12153081a8d0440cd64a0892a6a2778e91d9dc3c3d973438a98483dd8c9d89ccd511b1a04c60879a9524e511b1a043889d5585ca7676a53bc7e1a156771fa1fb533884d6c28d4a9ac236122b64a3f0ab408990c68d2048891277ad8fd2224688d4ed6c3b87731937631fc7c449021030d4c5298484da6b254ec3e2eeb))
(br 161
(br 49
(br 141
(k 8 5 12 0x13120a4155b3f02fa1dea4244c840a650e20487234db0f9882e622ad3a44a6120ce7d23622b144aa422444c25622052914e4bc7e0ae507f4c93d4b8225fa9974842455c45ea89111449d29758bbc3f51d9b91f948fd1df119a91f26aef1ea1c43f50595a1e3e2349ac24a8a6b1177da52e4d509135559324f612ef0b722e9b8e8a93666b0f9881ed321ed133d4749ed751711788a6a2a48ba6e3b0f0fa1597aca55a16ea94d5119e89ea2456c963b0913d469d226cae8b99ec44814c9215b91d494e524b1756c167e95)
(k 7 5 11 0x544536a29704bac67b3f16304aae6233f9ec144860a132ef2bb059f8b1213051ca26e0b6323a4f6522c48d4a51d80cfd965553d4fca895d9f92f8082b67b1d84aa5d71f14d889114a84ad134d0997492b317793d2bf11162113114cb2c29e7ac46569511fae8871325ba5426e628fb2e3aa99f84767e58a2426512ef23aeb84c3c446a243c87ab66317))
(br 57
(br 131
(k 7 5 11 0x101202fd058ade524aca2ca6224d455a044a49ac3d571b7eaa413341243292e9291329ecae220ab9e97451d1fa491b46cd445d1a2648faad03297e847c8d7e99c8fa1e8b90f469ec5063ea387f408f58891b8b88dbf6429982a542227f4c91f444f65589acfc9fc7e36e5)
(k 8 5 13 0x544446a22648295188aadde1975187cac2c61e77c6c1eb298b9ec10e952842864a811294aba60a414a92ac3fa524395643c8eaad12991051ea8e9563e265ca7b8882563a4f6524d52980c7c2c48d0958ea24960ab113dc3d964d44a8b7156999ec7426deb1116e102a10f588a55330520a1114cb96122c48712c58addea16e4b16eab8ea24274bf7291111d88a648e8b94ca352a7b8dcfc475522a51a1ed321571d45c10c81a8c3e564742a440a563b51043aa44ca563b3d1294d67a12a7b46c247790f3841569977877a661f419ea52fd8dcc44ca7e11a7b8784ccfc7eaac4f65609998a3e2de7b3f8ec3d52eb))
(k 8 5 11 0x4243bcfc4d8b13f931a987f9f9351d291234b111aab3bc6c4d874c3c88a3b3f3f8175fb1127aa8c3cde3a48d55cac2649fab60a51d1120aa4c7e0e0de8d1418389923ea69099fab60a5d1424dd12b12fe36e514124aa57490f1513fa944f5514ca5c4fcfe5708936889408fd2d8b121e9fa5c589d2893baae221d2a511a15b3f4baac27ead468a0aad2e12ead1ca55a25333d51e0a2ac9902aceefd52822682fd4cba41328984ac636ef)))
(br 57
(br 177
(br 141
(k 8 5 14 0x74d243a66b4728e2628b0bf2bb5858cd4e1c38dc2ad2aa49370a9bf52a05f7ea56932b828205fb3194865d444a82c4be953ed243ecdc4a8b955895b5cc66a6713d7e87ecf61a162e90879e9d227a5897d2b2b45c47c6589546a6e6b0d8a9171c22564d99d2a1419ecd4bccac1c31f1733d9a8b99599d52fd04aa667a0959ea366b0d98cbc0a943a267a7aa2a22c2dd16e51414a91a43cae0eff043aa562bf04ccf48d1030d26a11299a0bf66228488855cd51a953a62aef)
(k 8 5 12 0x2a5971107ecf622ef0b133a531713d396223f45fd462e7b1d286870dac3d5c3291c2152b114ee17f822532f577cf6233f11727a3bcaca8a8d659d252dfb1f82a1b311059a82e9f5de02ecd52b053bd961164a8a4c7cef9a8829052a65f1f3bd02ab25e19697cd425693058f82ad133577a35fa2ac32e7a7aaa42a4ba469052927aa344085d204beab33a54978a12924bc8b27a54f71712a255164bc48ba556ef88c544d89ea049ea52a0a542233d21a36a1d2aa926d320ba5499c2a3114a8a8c450e4f1294452a7abfd1b07))
(k 8 5 13 0x10d4f5353fc9ed5c3a4a9a8c3c11acb3a4e58fa1aabcc42a56e484e14c8a9749de0a7575eb111d3058f843a2e5bb843ea2e7f89982db64a09ab2c77a667a133053bd358fd643a60a9adb61a1d3050b794bd43a66a3945896e74aa6da445df3d1511d335848b74143a63f35b6c342661e1333d7f90977929088ac55277cf5ea163095b42c49984cf61b4d44843bf4448894a56e811367eb842a5fe4344a90efd0a97eca5128d2a284870cf48bc25ea2e44a4ba95242505de897e92f5061a9998c6c5489b8690d5b89b102672624c64b2f13a24b2fa8bf62eeb))
(br 141
(br 75
(k 7 5 10 0x5ca4ae521292bbc2550e3be7ae920a7784abbc82916558714684c9731f43b85caad24a0e31f0714a6628d06b8fc852a2551125e2e54d9ea3450889359d29977bf4829022442e622ad468875885c922ef13d7790f31131112ef3588143bf5330d)
(k 8 5 12 0x15d43d0508b21c8d0958f8ff4da65ea82cf426a7d8f8b74d6da56dfe56e0b2526a5c88d265ea20a77a6b1f1629ea6b5bac874c15352c6db0d1562a454ab44bd52fd9482a5fa8b7084abd43f953090a94851655d21438953bc54a531f3fbf4a68eb0d4c88d09b5b8a943b84a6887535ea9916e2de6b0d36cc4445324d4b115a4ccf6124f4a6aac7f96e255de9911106b77a667a8d05bca61229a671f419d1795a3622b17a89ea644abfd511fe8f9d3358293d20aa0a6aff28220b2b9edb49e956549ea77d347784aaac4384910e671c52a8d9a93510ea9948265fe0ea9977cf683317e8751faad22271222b712a3893d4155a8d0ce26e0a1543f88b2a97c82c5cd61215bd049e973114a882a045cc450e991de4a895ad87f28f094c84d6b6952721b52a9b5bac61a89))
(k 7 5 11 0x48482d8e624950d9fc7c90a5243497a2317a88ef4343be0a8690da6cbd2e22e5e5218fc150d98874819d12fd9ed36ae2c4a908d389121fe8915351a6cbe1f2b095929259791112b2524b2f5690d5b84da4a24b517ecbe2eeb)))))))))
(br 101
(br 88
(br 134
(br 145
(k 8 5 14 0xc626b152194d4693a1b46908680965333f13527a6d31a543183d4d64f43ad6e6eef0ee18c4c8a6bd486510ea31c55de7f8d83abbc29a46946b66313210cadc6cc67f879670634a9add68f0431598793d1ea48d367f1b3f87523423e9aa975a9c2346d47c4327a7f879274fceb10e10dde7f25e0ee21e7d2199eb643d4e1deac896433fcf6369b08d338ad935b3c3cfe07d31d9d1e096549d4870fa47dd663409272a44264f2f2a2aeac6ad89b115a6cd6cf0f3b8a6ac71b2143a4fa58e8a7510218cfea38873b9b40967f10e77348234967f0fe87ac846ba449697150b29d3e945dea3)
(k 8 5 13 0xcf1b23e0fe1feb33d135ac9214dc7e367326a1354dc7c4d63eab8d884a3caca349791f5584f6768d47aa4478ee4aadc5b91f13b3ba8c3c3b9572789897d34770ef97a8e1fc8f64842992650aba59f42b36142d066b1b07d4d8851f51e0ea43a74ef3b51c541576d152a4a131f58e361dd1f09adb6a63b9fc13d022a443b24ef3b51c1c4ac8d88dd4d22735388d9bc444de7d4d9272ff1b47843c7c2367a2363e23656a712b9e93b18c31c9d468f4089b0de7329247c8f88c4d2aeb))
(br 119
(k 8 5 13 0x7f9121ff2318e2a8f089848ff91a6c5347591889091adc8cc64047485711a510fa4790e9b1547d370f13b6084b8a8571d646324849f446a24808998d88d4543d5333d87c8cc60da152f58ac6c928517a93d454acd9e1e3d50f2590d367f11f24e8f9f4ce49d1f84911535ea24e7713d84a2420a814464e20497c4636f513a468439b47f9029d3b8a6c3d0151d1f10fa6ccca0c6cfb256092f27b110a113a369f6921f41046736a267b35054d067a92bfc4de22564a997bd4a0a8e12e6a4bc1d67b3526b0fa693543cce2a43c4f61e8d13a43cc6274749f6e2750c10db3380a1c3049d3e8c129ee9267599ed34a18994ce02274a6d161f251822247d2361e1130f2b22cc569a2247f4c93343bd646a3)
(k 8 5 11 0xae22a63558f54d89f88aa6e3e638d99c19d5b3194e41482a1e6721f234dbac8384dcf62249c3ec1c8da6653b064a09d8fa6c93b0453a8eeb8290f11f55c9c3e9129b23e51d1e43d568d8a9cc29c8906d53b04e619220a64a35830f23e0d4324dac187a9cc67f136369274cc8792993c4e2a1119ec3c2661e26d12f5918125b6ac71b4d9ce0f2110926d222144266a4dba442556959e884ba480a6c558633f9119ea541571113f8dd3612893684ac6c8dcac31819d2aab39cfd1a28c2bc9c3f107a68eb1fc2441e7a2add295c6c47e462034153847ce73355cfcfa21f1b44451c1c20e7344844c469b2b112225373f13388a4245499c453dbe87f21eafa9c25a4e9491b13d39c3c55c1e232ba69f48391b8a8630c6a70ce4548939aae22204730c6a79fa35eaa9)))
(br 83
(br 100
(k 8 5 12 0xc71b0a1ca494a4a51cf558ea2638dbfc26c7394845a6c89a4644e53252ba236531531c3c8d91328c4a4aa638780c6958dadc51a270f26a4ce27010638da66fd45c844a6020e72907f919091238ac6cda634a891a5301485462232108d95c5626a923e48e7e06b40838bf50943c7d461fb3310eff12b46c4d160f6951eaa9044cf6864f6560bc8d5198c3e84a9bd524adfa0de5528c8b46ca61eb327e12b3d1354aace1e0e64fc35d366a1fe3f531534b88f8aa8e3652c4ad170f098c3cc62348b11b15a689ed3446916a33aaa41033d87829b5f9ec3d16b78990f1418789faa69a43db44e854a6e2a4fc9b8091b0878dd84e91534d9ecd6470d)
(br 70
(k 8 5 12 0x94c3d127f1ea1649525c20a699e8f54ea8d030d04ae26eb0e929a5caa07f7494c3f98c3a67aa986d0da3e8fe893182b4319f67b4d86a8e36a90fe20a879fcc611243c4a61f2b989fc95a5e2623623f1ba9a5c2043ac6c89c3cc68951b9489880835a763a88aae3e12b1f9f81b512e53fd4627e21ed71f75839489aacbe37a5c31a8e1eb30ff1b6360ff1521aeb5190f12a1c50f2b5988ac3c8713f80d4e664045b8e30d10d54cf4828871d4255533d4561aad0f63fc989030f31cae268b)
(k 8 5 11 0x2249988b3688b2555246c45cf61a22d0d12a3ad16a98e9a47589189888a2c91a1ae954839c15ca7507e98c8daa4444c67e9cc9991d416628b9084f46c4a6424a9fc1b61e2b50f8dcc5ca12a458e71b0ad9e8a5931afcf5d71321e13d7593ceb2386a04253437f8897290d50c7f9ca2133586cfd02222950b388a449e91d9f84453d9a9a56620b3572a2420a897e838a74be50c9e9ac9e87ecf6864d47ec449e959f8891fa3f513012024847ea567b4398a061e0e60fd95c3d138883ec4566691d4989118e901237052730d9a89995495c142544ac3e86256671f12b1b7ea052eab)))
(br 128
(br 76
(k 8 5 12 0x1dc94cf49390ef508f9128d43c7425ce23faa4a08a39193113b2f13a815064a2632508959a871f82828ee228e4727087a1a473f1611fe4627e8b27e14e4697978890ff234393110f2351cce3aef097829054588b4a67a1732520f054e821d4628d67232867f93d25e473f8ec84358f549444d751a1c48987159974b72ba9ec8d3a23c938feb91239e83fa4f0f16e28cff237aa7682159878971764eb3172a315b8792926e3f4324e949279ec4e0ae50fe27a8b08d359dd6625d315189b0b323e0b2713651c7dd61ac8ea4e7707f458939ac2dcd7099788f146505166b11e7f2a293ae67b3109d3b88b9891fa0a3aeb8988f21c49cf623b273a859c9cef35a5c7793643a8c5488f9e8b71d2489ac74a8cee0daa34d9fe470d)
(br 100
(k 8 5 13 0x226eb133459fc22675869de4cd133bd1244c8990f91c344d50f6083ac3c5b91bbd1e9d0ba434f644ca908d89acc1acfa3bc90a2d120ef0d3d8fd22644a74299fd02519d8fd0e94683e8e26f1d28d44acca99491323e27a8b21e732632392bbc3bc10ceee9918a949e270d3a90d0de41e3e4fc90c7d12b31639188ea2453d2f8ec8e66ef43a5c3aea6486861fc871257490d21cfe1d2750e93a9dd2eef2a6469b1fa468713f4ea252fd234438874a5fb1f08d9988d35a3f355988b25e2764a2cd077ea064211a4f41fd03353a88fcd50f2323e10e7f23e989d516235234ecee1aa3)
(br 70
(k 8 5 13 0x3a886ae53a55897055c9d662161ab99e9ac166975c87747c25e6659c5512870fe055aa6671f16686c8d2e2cc2a63f3345ba47e8a28fb0720eab3067210e8b0b391a3ec17487f5487798247dca7d1ca3f5033144a8c275721dd022e292a3f437784bd2789ce49c8a33066289728898e2e924eb90717487f9dc7b5ca745262643e3e1de9793a256705097cfdde12f21d2e4ebbc4e91f1259ecfc9fa24aba752eb35c9130b345a8d531d23e878716088fa1e51b05121dc894e874874ccdfb0f20f1fa49230734b11f4ba1c4f5fae99f89f975524943066649546297258f84989df4898fa44d8247d139c8a392d75cb29)
(k 8 5 11 0x25cfab926a2249d127a1c75de2244d89b44ca5ca112a30a38fa269727a8e9fb29549d4598f519e1e4790941d460b3310a354c1c868a923eef3e8ef152fd434e2973a91d11d77a1a7120e86813e8697779653a3bc9f92777c749e8a3135479b4c73920a44cff3bc48666938979fd0e3a7120e2529712ea38f877a8e1efd44a044f5ca1d60e2a945cbd138e872a842634377a260a23c4593f117071077ea26421d71d89aa43f5124fcfd3fa847aa2675899b960e0733b9de1d73348cd72f44e1223b3344c4cd16ef44a7502b7))))
(br 78
(br 153
(k 8 5 12 0x5bcf52327a48d72247277ad05ca41e4248c9196f07116396470992a647e8f520efd9087ec3c92a643f5234961e8d598246997a8b792c24598959588d2de4b0f72ca48a84fe36fd9096d1274bc244f48b8dbf5dec907ec7d2a11f4abf6561235b8b78fc2440891a8cfe558a8899acbd51a4956f0f728fd90864d353b1131516e3a9398f8b916ee5b08b74a889246224fe9951c3c21d462cd5912a2648745b27070977c744a8c99e864c7c2571f40a5451ab227a6b9dbbe3622459ae40ea8f255dec924a255deb70a39293d494494cf2b4aaae1e2dd232cc4581d4874bc9592ef848ab12528d5664c845b91ae513d878a346ace0f35)
(br 143
(k 8 5 13 0x9a9ca4c9ec414e20fb05779354152aab149829de12b358ac6c828fd4d51d9f88ea133f72844a5c828fd1099ec767eab77d0c39477983059382acc182c9e5620ee516f0d0957e8b772ca441e524350755cd4458959a88b254ba1330d2250225cff83983058dd4c8a92754c468c91d56e8b869cb130f6254eb4d827a9987b94ef0e943dde4689fc74ef4cc352f230818685061b2308d3387d040d061a5b494c2636573fc1c7e90d9393ea61d48d2643a8cc8a90d8384cc1e3675a1d162ac33882a1d834310e225332377a8c256812f895a044955b3f44ae1a714099e1e1a4a187e1c4ce2f84ace64acb6959f9410bf2b93a052e24a732466b23a4ae0a1730521a6521a1ed4382ab4e208b56c15de5f4c90510f829c4495565b1ac869059e97d1ab3)
(k 8 5 10 0x10f20e879fc2ba26ab0e99f90f839135b99211b83d4c83a8d1345c841474349428d322664b238489ec8c16f0991c961e21292909569fc8d89b947493f0e990c3e4e49c1032b7e9134ace30f55851bfc5192524a0b277a4ba4d70f46acc3bc77cae0a488a33bc7d16705448778ef3ac8cb0a1b135b82ac3690f2351bbc48949434e21d2711ea5f1d84366b0f75acd1a28ca3c4c91a264a489c3e56950ae25cb71353a90c9aa564610f3b86715a5145ade262127f0fe4be128b234918fe8751c359315)))
(br 138
(br 63
(k 7 5 10 0x3990d89c6c99886c8c86c4e360c228ba491bbd8297047d12638d91622e1a07d3a9131b14b4166a34834c3d12c177a8c8684f48d88ba441e7f210ffb382e91a530ba7492a639fc8c86c4d52b709726e7e4a84342b6366d5ba555221e9512aa99992116f878a59d6121a44792a630691fb1f3190e8b8dc3546c9)
(k 8 5 11 0x3f51d28871598077adc45471b779a447d461f5d21d23a6371113d888878fa8dde7511628ee95484aa37230eb3377adc47dfa16f13136ff23efd3388ea6cb70e6475372b4a88ecd45184a99e4e6311f51890ca490cec4863e874bbf566c9222918734b897558999cc8f91e5198c46d463b99c222978f911096950c68f33cac2ace60f588a5dd33f54823a88c7e7a9713551894d242da77354b88744ca33eb056621e4456697025ca3a4c44fac124626b1f4cce623f1122299a3c36a1d471b26a29ae921e463993512a74c8c74a3cc62a42a4ea21e699184acd667615199dde8d))
(br 130
(k 7 5 9 0x19d2743cab18243cce730b77e8b745c84568a32870f49c9b9e96d1293eab44b8a33189b95cc51ae50aba48504e727a98ab0ab93a5e8616c6721c2ac879ea3a2f51bbc19d020e31113da1a0450e220e74337a6439a361e0d616d2b0b70955a5e4eb3)
(k 8 5 14 0xad0a1cf6132914988a3414654cff31bbc51aa487ace7a1465598c34a54a97493111b98c844b9462a56e2c7690872a91b3ed25573d40874cec51a7627f3bb2c8421d669591b909d23bd362cd4735648c91562ac559cd1a9512a2ad46a9064cf5d62349eb261eb39491b1561173f778b9548c923451897468ab87ae5673d24e116c9598b716687286b1aae7f2188bf47295f3944b91155acc4fe67099e93339475a96b343887cfceb12e44556730a955ccc5b8eb4d8eb31c8c27eab15733a89fe12f4314339d8488aae1e3941c50272c2696b34a84bd0c8d898ab046c3e7ab327a5748d87b94133238790999bbd471d)))))))
(br 89
(br 100
(br 83
(k 7 5 9 0x22c1730f25cac11b23a5894d2c8a904399168938ba440839a544496e962051621c2250f571294f481c752b4395b04235020f54951a6ba582b8cc36a3414ce232a1c8786543c4d16a3125888898087490fa5a26523a52543caf23e879353d6124a480949a1a355ea3919214344351b3d051c3d1a89898708a21f50e8b2bc22d0e4452a3867ac108b43bf6567b)
(br 108
(k 8 5 11 0x1112629f8a908b77cf61ead12a4fc9492995a6c9fb860f151464750a2685182bc0d2b40c74e222c85070a1cbb5d07b4594d43d255a204872924094b131de1a4874d857a7c81a6cf7213e870c1c3d8839f499a7ee1338e11f45745cf43ac2b9c50e15489932673d86f3845745ab52b25262a69138e891a6c89a2c4390345c7426433a564e19caf4d9ee2224a9511f4ba068715721c8b7789912a7b93c4d5a40c9ea3f3b48c48d0e0ae874aaa60e22c3d93591abd470d)
(br 68
(k 8 5 11 0x91cf49f8af57c879a91707b4a916871d10f9191746c1c27735939418993f0a5a0c3e46e90e64d487ca5d249c45d4b0f518a51ec4d88b2bd8e4228dd6fd052d1b0122f4d04f6b70f4dc444b83dc9cada6e1ee9918ad15a7112a4ac43a567b11035c5d3d57bf5d607b6098c378e6404f6525828d89c5443e3a21a9b838469018e8ad8a8332933b202817ebad0e26ca58f6296674dc3c10a975c9070c14bd0d2b2b0ad4386086333c4460937074abae7a2224cc344c916fd90845bbc45a4f0d50c8ab0422e1b118990f1394d88d60d2c4a5fa4a62e41c5cc44fd2222e5fb499ebac8a91186c4d471f)
(k 8 5 13 0x2273d3bc91a7b352467aa7a40d232077d4d8a88389ce1245d2d3d4687787746d2c11a5b91cf58221a21b233d94b48d51879513ae3e9b11a8b93b22f232dcd547250872667a4f49f9219d8a591a6c4aa47358689b4344f6464c64ac10ee86a268b46ba42152324a9aa4248e7a7d4d93d2137d25291bd49fa2f152764267a2bf31a5a2b3546c1c22d464d6421ed5b0f69b9494b27e99c5c26eb729b6860ccd3f8e91d08b90da442859469dc8795e15ea31ee929b0a5928e994c1e7626ca327e9d857cee2b071294fe962053551c7dd6fd))))
(br 96
(br 70
(k 8 5 13 0x41474cd43d9dc28e1e4a43784bae66b0f2be0415ca7c5cabe3d97eaf1d819498984ee6ae923ab9266473d12374898a660a0e33523f5f132eb94c1c7e887a8ca5a2efd9a87fc4e0a52c44e76970de1bc6b1f9033da54919fe8bdf63a2564ae0e9728c999465b21e44d467b0a39aa2244c9526aa38ebae3e222ef16151c5c8486b2765baba3b0122f2b1dea4c4e2a891de1ee263bc3dc4e8621f131bdd644c7ea26087cd6573d82c7d7227a4f63a1ac55e7a419aae41473b1333d8e89ec76523ae0a898086d4ac2260a2246d378890d31509b0521f3da5ca5d209ac1cd250d07849c41c4dae9256899d255c7b4ac7735ae64a9d)
(k 8 5 12 0x9512b40bf45187b459f43d9053bc409ac8e9c2405fa27ae1214b67b23a7ebad4e11748c4961303289ec7e894cf5078484ae3ae1252fd0f67597d5a4247ea0a597a894bf49abbc82903414d2207334a63a52c49cf705849c64a814ea7c25e3a41445cf5de088ae67a98c145cc7494a22eb7e93d1167eca43d8c67ec74829038e9de12b5906f81c75fa6b808ef1bc7ebac7e9de3ad12811de4cc19dc32b7a85d3be028b2561124f81a9a40482cadfa414b9709ed3a99))
(br 95
(br 108
(k 7 5 11 0x13a4444ea8c51c9c8890b077582051d92a7424aa34e8ab2702dcfcd29b81a7c2668b0f64cd172b70a0244488a6c4ec9e061ec57a0640cda9b09ec1c7b0959eabe56e12424ad039e8894ec9e0a2561d66d50c95011362149d9388726e87038e88ebad0325681c4451e568ba3a40ceb13f7591f45cae22a949e1a99)
(k 8 5 11 0x29431845ce64e83a0493a0e3f52786a6421c8b93b86a454a1173b21a8ec9c52851a2efa24f4110b1db5bf533031074d867155fa436261c54609588bf4a089b8ec35d63fc869d3273f6021ec8e8674dc88c4e1aeb0e2898fd1fb0d75c548186b74a3a21c93d049ac748e943037ec054a8912211d40482a124cceb9ac954640455cd284c943ae4b6d839c50202aa04e30710526e0240440d36718388bc05fa890436030344ba54a103251d2808ad8e884a0433a87219288f92537a2cab2710d7590d1bc86bad12081cf60e6f45bf5329d))
(br 70
(k 7 5 12 0x7b132918f618cfc8193d74c248e857a3afd3d882c1c444e6359d699055879ee3e892264ae3e17c6d087bae0a6f21c849ae7a2bcf62bc444d657a1457835cf6067b7e852e4b4f09791cf5d2a710583882bac27b1dab9ad324342872599d3480c15d23a4748e98190547627012260bb0587c7cf69d)
(k 8 5 12 0x4f4a31033db6440db224e1752ad9888953a43da9c4a83da564ed911f388fd51874c9c8fbf4f69d828fd1079fa56d912b7e8711ee0e9d70a7c8386cc9444c9e220f638c4483c143867e7ea9c9a887a1487cfc2e854cf47b4a99e22d9958951745393f6cc15d6ab14e2a43dc0c9da8db20613bbf4257033ae7ea71ded94288e88786c7c4150d8f851c3553071468688fc167e4748e8eb86c7ccf1114621d4e594eb47602222eb8fbf512a507b8ea0e15695a7f1d0eb93c36220f73d47425e6243e7b053adfa48c27e5d48e7a5314645d1d7e9dc86a0e7ea26024ac7ebac7e9dc918771bdfa75a24565fa4ac7e8e70f13e919faa38f9ed3a99)))))
(br 117
(br 134
(br 95
(k 8 5 12 0x8944c2e48ea664a89c04b127e0a326db3258393f8d9031ec739584dd4a1dc996cc6c4c9356ca3a4946ca3a9d51c0ede571162144049d4091b58adce649c13a8f9a8994db649d94a4c8994d5fb018188924e26d324943b8814ec9c40a4a9bc6d6ed914a9aa3a4dc5c9327ea764f01519ac11b5891b6ca7c27432a7ceab7398444ca910a6aa539425628508aa24d95b9ec4e846db2a94c88aa244cb649d5ba2e264942254a1324dcea29aa5b31b0814e84f2044e9ddb21b282ce482cc5124c5531314d226b76c9014588b1027329a773f53b2751d1c22c22e36a9898811392728988a644d93b54a95471f)
(k 7 5 10 0x8290120aa7479014ca7c539232229506cc46062764f0514d4153b134f9ec808d91329f39888a36d91b2734a888b64a72822547729c1dcf61de368988c7e26ab057b666a1d43a95e544758fb66220ee80cd49a8863ac453e14188c7d3224efd2b24f90f26aa0a749f3888954c7d4aa3))
(br 129
(br 146
(k 8 5 11 0xc913e648c13b8af14a8f2e4aea30fd948b99a8b72663abf09f469234c94a14b355c851a0440a6449e3aa55f89a9354fa6c9521e2366a4edfaa3649ac4fe3a147352357226c9da544388db3a8d9228c8eafd322e33d4fcb70b78eafc2fe6a2947ea651e132bf44d6e8b998712544d438a04eea31462052ab714644cfa28c2da66b74ab2428cd228e1212aa99a5fa3f5321cc3ba4451a5456e7e4de668b07351916815bafe529d1052966a257297e9051838490944cea28d0234cf56e2347e8f69f5ca9c5396e27c2da5416e6d21a92bf4d84cd1e9f0b928c5fc9d3e710bf408bf518f6b70a32529564a6d3a146c90a35fcd48986913b294dc1c532475134e9112655b335fadd16d9)
(k 8 5 12 0x2bc4087b0f7434452a14f0944adc5bd244a91651c358ad3070b3d4ec9c15f3d13f2714f0f608d925349172588af2153614eb946cf6232b03aade2650e53310af6493d29e222b44a4e2bf252a760933364a18b799b044e92b6cab457d6e1294eadd833d898448952528936adc9c943136b79fb666228c0f65b4ea545b9352353e27d7e14e890a14f91b3d3d89ea3c52afd4629c2752a57895539ec2951ea3a1b06031d252132bf4a63a4a4a4a7b1109594cc48bae54e13277095468954ca244d8af51b242664e14a35a642653a22d3113244d54eab79fafe02fd))
(br 139
(k 8 5 13 0x98a347a95a07b8f9cd2a52413e777ea6b250724693f1f51a747aac44aa0a5184592b3328dfaa72261b28d3f47a893ac49d4accce644d5e1627324a112f54962a4463f234d840a3492a744689512b254e8219c438a2c4be1e9514b7a92b0723a56a8226c8d83cc5131515292b64234ce4ea4a2b51d8488d52cb17a89b8c6897ec7d46c914e156538a70959aa7546fd8f89f2942bd1a27451a57270e68d4fc15b2b9)
(br 84
(k 7 5 10 0x2dc2228539afc5f82fe231f4494efd1014d91f112731b3435fc74588a75c91b3f57e1116cafd163f458b25372b09b3652a4f44ce130713b51c743ebf6022127336422ca38389ba2ca57ea248e8a38388f91f4d821e671d459d5fb015f8559471f29d7335)
(k 8 5 14 0x12353851a763e2fc415027115723d158da3ea32c60e95028cfabf83a464f4bf12912ac939c1c5b89560838a057f099987ea3f3348d4e6cc94327161ad46204c906b848ea1c5924a57e7399845a1264cce2a1929d192325471d938bf41c9c87ed6676a38f894ccd1f11a8f81ec8f9ae76c98eb0647011822fcc117f4d2ae66426464046c9c54628c8d87328e3e9d29dfa49c6cc6e0ab917226c82b653223c9b14ec15889ec7cb141c4463e1eca9c6cc6264e70f6484dac41ea5c9b273468d94dc1c2c63628f070b12e68e26d7f1b399151632789c1441e7e17f5746c4f494afe4a17f294a8bf5cccce6222949733353bf53f2b)))))
(br 85
(k 7 5 11 0x44488c1488c241760a4755247474c351b010e638454c742365654847e4f1186a5ca5338891129557b6429456b961ea71de52893a8d3f8891182871444318a527f113b9f442946a095b88aa61a10a18d0f468638f9ca9710a3a89f8286d27e9f889cd4e4ac7527a9a9dea31433987354c3d2507327f3d4ac1436828d531da38a74c42250b5323e2a6ae3da8e6a23caf14e5784fa8cf74d24f3f88c35b31b)
(br 81
(br 141
(br 92
(k 7 5 13 0x838e14c83ac1d1d52b947f8591d532474a4cd54aef11d7090977870c84476a2ef276849098e93592904838b2753fa7ca70ff9a83ba1c9f838828719a9253943fd6d07869dc41cfe9f0879abbd4a5385061b110719a952153413961aa51114cbbc7f8a0c36226498d131f24a2a60e3d881a1a874444461a43488a564e1dc88a566a1ff31709ec4852570c1d3e12170a7c4e905242e14fc947793e54c754ad9)
(br 100
(br 134
(k 8 5 14 0x7f1528f153070fe52a249c93e23552425364492f25e4bd2ea921e98857a1f63b88654243d87b329128ba6cd444897ac92f7abf54f3d13e1c453abc53917ad88ba9d171d1353f917314493b4c60e0ea5363a1d6627f116af26a1c55a9f3db645395229e9a294588439b54e29ce2a90e26c896205622c453bf50e21c63262536f717468d40b27545a751e18c26a7144c5c539128b57843dbc9ac8ca68aea9b3725676494479524ad07065798c388ad1d53a4a88f2b49b54c5cae835adca6c9ca692a1366938dcede8b3f8f513b27046cc5b21653a8f0fe9da26954fc544394e4d4974a8bdd1c56683532a6588753d5135b1252a535a08104d67f9dc54c61470a73b8a9fd1612f2713a277599aa553f1f)
(k 8 5 13 0x11d27db30309b7e9b24754f1708a91e9d22a456b245e62a74587ea753ee90e209a52aa5362349b5887f07f234daa90715487f0c6c17ea054ef523a9291d99860d44fd2631d1ea7eca54e6c86d3f498aa41faaf538d483a4a9d8a83f9fe3dc74fd1fa8ea744fa3ad981ab429e6229dfa22b3107e843d4549a59c62a43d4ef52622bc711faa77aa2e2e0d998c76068911756a1211770c1db24e9297a82753f070897a9072751e3f87f20e9d1753f178a9172623fa424262ea724240d1792a763a95))
(br 95
(k 8 5 12 0x4abf50d21a991fa44e1aa5098c85fa86898bf50d4ca2c8688b9174d825c5deaa952840a2d0d11386838a043faa62ea544c546090382892c74ea3043d652252504d67f9dc1d15408750beca64a2549a9c62a811fa49e124ce2e474206670912584a566ac14f87116e1c4fe7520eaf4c83a889729dc2da7c8e9d292ccc27dd31552a7424b072631d90844e3a898183da226907b8ea627522a81868e91024a8f72522e2071344c744a89b3d9311fc353224ae12dc70d5c938959aa1b15095495c22b52523a4966b57389ed3ed9)
(br 119
(k 8 5 11 0x5266a4d64a9d03ebd64ab1109a087ed262226afd1d325b89594bc2b64b412927e9eb110e9225faa9cd50e2632f5047ac45331f1424c5ea1629ad2d410b29ad36122952311a2634b7ecd5d21d2b126aa6a351229a7d26a9d1128d222ad1d218cee4455a23512fd133589092c622f5a4c544961e3f45883eac5eb099789911221e40c94fab1a090f0d2438893a51afd16270889254709f62b099a834c243eac44a87d58a9c47dea23ef5a188d3ea26233d)
(k 8 5 10 0x4a4e921288892c253a95226928749128d478e91fa43ab4848e6954f8895383691ae911a2bc8d3e8469f6532558c0c46894a554e24af558b947a8f514ae93f94e3d5621d3074c4988b13bc965252456abc58a0a8f212950f59984a8ad38904fe9f14a5788f9b88888b469fd2a538a714a469fc426621c28f7aa044dcfe9511dcc12c5898c98c9d1e2c4a75783eba48d26e9515a8884b4151e813f92720b6f4fd6e2b17)))))
(br 129
(br 96
(k 8 5 12 0x11716e2b4b92830f70961aac744c83ba55920ee38a045f927ab9ac7e992ad8e8a4c3cad96e5287142502bf29257e133d9ac942b6862867a2dcadc260a43e0e21f4b13d34c15d216f091421026938cd446845ccd6f1392ca444d314585b949239e87ea2c989359288135c3c848fd3288b44935262e1102fda5ca5921ec2224c61f3d3a90f474b0c94d28b5ba9c3e8234d727113297484e91a8f1337788d9d88d359f64ab10894f56227b439488d1b446b245bca64a32422c6492b0fa5ca5fa112b713a448ef21cfab11177e8494c2773bd72a50897eb244264a41ce227684c1d2a22c4aba4fa52d128d9a88d08d9e87b3ba7c4cafca71578488d368b7264b27508d8499225271938c92546489d4c965fa6b109998c99da2e5b8a59395b49d3325347099a7cec4c93e29c0f66ba7cec9f4b7e88494a8fa18ae3b01)
(br 100
(k 8 5 11 0xb10595687e9ac809ed12811fe49652589070819a8978e84da5c409ed1b2580c2417321838e99488387752c5d2907f3b93526e0f21808a3cec74a723f66a3669b2704aa7db214b491374180c8e1a2b49cc3426a771035b7ec063a2dc9b2125c87f25456a04a3070fe1fc1fe029b3ba941dd0e20456a7db20952069709949ee4a9d252808364b229ca2ad1b224b352b54f313d874c054a43486a271d2627ec5c52c05128b)
(k 8 5 12 0x11d24f234cc043bc8ba1aa580b9421a8ea660309090cd60e27a38c94e111d3bce135a6646224771fa6c9ec1adfa4364641483a02fd908fd8e8389dc99bf64b4b13e7790713b3590435df4fe495b207d195fb0124690c1c1ae9eaf86b90c96673552a74394ea4c9110e53a80d32535a053b3520288840a749a89d99a2e52b70fd1fa5b9fd163f4d6998389b42418d021138eb64d24744c63a319a6668b1274e8d92227e9ac8a994482064b3506190a3a9285cc966a6b1721b4fe44889408939ad5e03fce66b1772c054abf)))
(br 134
(k 8 5 12 0xeb0124e3be3e88a6474905939415484ed447b1de2d8773da263ea51110653da94fe295115487f29a29a898e882a251593a2c8a8816c8a6daca6d2c31d5d127b5bafc8f84aa2d119e9091027b5686310f3199d174491722e8d15e4f8af27e8e8f9ec4e91f44a2e4e09ed361e8b045cf54e23b3b4ea544042665e2030f3ba749cabcd656c9d2bcf62bd271d22b73931915a6c3d16895b93b0ea4be9a52a2d52c9)
(k 8 5 13 0x505834b1414e8d6295b3270a521e8222dc22945295ac182a4f25056c95826c823445aa54a60cbe031d08b1c27b838256830716ee96489543c8389f3dabc1ed3b3b13a2ddb20a29d64a2e4a38427e7ab716eaf2033b12a8089cd2d7e8b8ec8413d14a8935c7e0a2c4ff4944788fab440a250e22458c94970527a536820813acf4a6aaf41848b91727711a22a4b33a260a5341f67b4127a44884cf489258e191c54468b13b8af13a672644fae67a19d1305a59ac2b4a5cf5c24cd3a15b4b1131f8286511aad2241f5c24f4ad3f9124b127a69099798e2a8b60bbc8e83fccf4b1ac8b9ed1a0e2ad1f54e4a56227a4e48946c142949490544a34961129ec149eca4f7438089d202a55f83da9c99a029f24623b1f779c221f1d404f6992768e854d2d0f287058f90580a9572e5))))
(br 77
(br 95
(k 7 5 11 0x175d3350da86853552889351e5ba244d4958691195a420e66d1329592c1c44891838b70b71764ae92224c9d2890b7368874ac1d6329038ba66a11d92a2d6e24a7491d5b9d493a666222c2dd1699449110429b48b5ba232583b647493f839214756e16e890b792c1d621b48b912fd2830d1fa5bc753227f4b1135b0da1b4d73b09d748e5549fd4b01)
(k 8 5 12 0x3094ee90952de631d03dba4fa25c954887707b3bba44b83b9ed221ec5bd4ca2954e96d0a1a54ba9720eb758c940a956a1e624ec3fa64b116e838953ddbe1a1f45b1dc8b0f622c7b3eacb212c421437a86ad4b8711ccb2c84f69592b642dc7b4fe6a909413bc254f69d0bad27073f9184fc349d06b9a93a2749f21c1c45a94b687d578954e9ec3e93e07f93ba52e22d4a0faaf274f77d9288b08b4fe6b2712e26445cd54b2503dd267e8b89f83ca48382af0d52cec4f9174b9287b25c4fc1e528727645c3f88bb4ced4a2534383c85fa0a59d9694fd0efd0894aade3b01))
(br 95
(k 8 5 11 0x84cd48da0efd1d20899ea4b1b41dfa9924a4966e496361131d20e9123a898898d9a6b6194e914d89a249d891a99fb073fadc494fd4c8fd838fd1214a627251396095f89c756f3320e1228f27b079a8c18e9071fb311131d5b8388d7070fe4e89ca7512b74088b88fa5bf43f512262fd83d045b8c11ddfb1d4cc044487f86835ba43acc66a0868ec34274adb68ad8ec9456933310e2408ad88856ddc694c91186c1c4d5113fa0a296afc4d018ea256ed9)
(k 8 5 12 0x1333a48e91345e52ad20a74912144e14a89512a5199adc70875439d21d2a5478515b888cac3a62efd1494755a10ead98838ab49595b8444ade521ec7484091d2cb84e928a7c4a92974ade7aa71fa1f44c56f2505bc3c2d378a7a5bf6522dc8ba944aa366a2349aa1c4ca544c844a652afd8ec0456844c7626495d2304929d4891d2494a29d5b874927898fd49e36ad226226ad92adc2dd1b989359292511ae97ea9e521531316e236a956cc456843ab54e224112ef98c4d6f0d15a908ad539135bc95b2276fd09aa948ea255e135749828753dac1125ae7f35938e9254a79289fcd43bc944494f0f14f9dc8426e5353a1dfa7b226182274ef254a8909414d61ae944ade02c9)))))))))
(br 91
(br 129
(br 93
(br 130
(br 68
(br 54
(k 6 5 9 0x47c8fcfc8d96b9fdb447e7a29b3db691b5adea2771398a3412d3a8d92129e9a9896b9fc740ce269184cc753a0cc9494c4a50eb126223e731d9fbac15aa78f88d7a8990ff4ca366317)
(k 8 5 12 0x3dc2429cf68b14610502244a128cf6435622751a770999f85340843906813b8a321ea509d9e89d29662813d9844fe761de1a2364b536428f881198831dc3bbac4f507438e93f0a59fc6c0ab1b868924f48fbf53a9521a08b099e8a52b4c209acf5fe4f4ea04f65f0fe46c774fd2a425461467724856cfc2f91741d1c98a1a56a04661848b1d417e3e22e62fd21e51d5b9f8a29463f0d11684884a8cbe4927a9895a2b42a944eb86a04f623e759249ea3e0fe518dc35624350929b3f14d98c5c4c67eeb2621848fc3d5b438e98c2461a50d6b8f88fa621ee7a7f8482691a7710e21e7a814e84d2b6488914e9144893a529eca1c75166f))
(br 74
(k 8 5 10 0x9915a81086bd4fe204ee5705b409331d0630b131cf4fe2344251a86ac4ee274849331d2fc8c5684ea0424b0940c748d3bbac8d88d9168f9368d09b9f898a7b3f48dff1d4c93f2724ca1c7fa0c7491f8686341a6c4391f91827652570a323749dd626d27a16e524a53d2e8774e8f54f5314fc9ba1e23b299fd0c4756b9fa2f5b5093105b2f9352c6afc24ef3d0b626e10e7e5ba1ab48f84f2fa750224487bac92bd487a3e47e2e143749b4a1a2e8f9f9dd627b)
(br 86
(k 7 5 9 0x2ea043b92540bac424ba424ea424fe4f48fa632913d75c250250ceb11e4c67e50e364fd177f9b5331d0913b83ac25d68d0e517d1e164a18b70904f84a7502226e911727c2411e4d2e9314a40d4863ba3cb28b2122749895f1764a4c46f092da05227b)
(k 8 5 11 0x12372d144e9594c5399ea04235363ad624e8774f6729127a4192347d369906129506091419bc7b4583d94a8d2123ac46a74b2913b89b2344391a06686a344d47a64daf508fa6c294ee4785b28647d0e6d4d9d43682d9b4613b87b47a75624a44d683310daf514a7aa0c22cde36a6d32136750f68b162528a51ed3a7748ba42053a26e7f27a3fe361d47714a7f9fa0cda0ee6111b4feae6d47c3b8f5264da40c944ccc420c4fe36d936931729033d8e91f1b49489d3f63e227291231f7493930b2913b099887ea0c849b361929dc488a536bd40ee7547872a3c2053a5f8ecf4f6a1))))
(br 112
(k 8 5 12 0x27a6513aa309d3d89493a6db389915598a753f89853d0c22c9940c4c4c86d4eac4cb1d2361ff1b3f91d919194c498c74da253193d87b15227e4ecc4da5749fc5cf71d8982273f36c75621ff1b1fe5748c11e9d98c74227318e9b4466b244d1fa19ee7aa1246266823d8459edfa2a440a9c9188daa41ed16d943e632111f23f3f3691f1bc37c5cf7138eab47e931a08949c49d3d854cc441a531b1399f93254c7498c8e7a0e32912943a7445e6e4f498898d5e7a837f91d0db3d77c6d46083a693b294756229452a64265527f14a911525288723a8f4c9b40ff4c9b5b20a3c7ccafd52a2c34869132a54588f1a421d1e9936a7642f5)
(br 127
(br 158
(k 8 5 14 0x15295152750a13a8fd4096c948fd146508fd54cd6a62647eaa6820953fd663a830a1254fe2550e22cb9a1c8e23229c958ea1cb6119749d48713531ca5064642566b1daa858ca4a2252e50a1a6899d36b220d354fd531d989b412ab110e99219190fe41b94729373bac93f27f1b548e90ca69504a09259aa0448552465219a921a0a649ca36485531d2f8ad2544d89d2352a4a4da2c5413fbd4a3230634193f2349f85f419a52a17c9d47443408469fc9483aa2c7f1228dd348a2543fa2cd221c7f46bf4a210246a0c40a2c58bd41d50632887146752f856a04c71d54a242749fc248d4a96b4ed4d4fc519095698d0222246a54254be1fa9531a0412a5f409624c44e9caa13a83eb21eaa71297eab42749e40a2458894ac5ea4a42d91b317ea54a27b)
(br 142
(k 7 5 11 0x1131629d2533f1524d92928d138c9c43654648d1fa091f9c854ac67ef50acc7e464a434b949d9888109d8c9b56214699276422748ca049f93f2faa626a10da21c5f54848e9b3190ab420ca9b38ad898acc7e462a49fa644c93a3dc5c59cab95aa92f96726e7f2998a544fe622764208b41c844cd3fa693f41c4e2e4fc4acc52110611c4b32894d053f2fc4d5289)
(k 8 5 12 0x4452902b68a9aba6531f07b4686d2749b11aad94cc48c88fc8422e831326a47e52e92320a945ba6674d4492144c5a6a71f23f1952821cd32104bad95990a2c54e6b1f23222e668d8a99d8e946e832998bf4528b18c88dd4d4106da6a9451a36622c42953a98d063e1076b29a45dfb41106136710e29d72889548711d34d36a940e541975461b4369752a8d14a254f60e94a9ed3ab194bd49c8992c4748a13a54a9b9a854a9491ab48ba768216256aa6662b432a9434962899b409bafa963e11aa51d256d19589b67e20c569ec4b6f11a515468982cd6d41232aecfd631711a5196248d4d2c6322351356aa65325)))
(br 158
(k 7 5 11 0x20e91854a7707af93b77c94488d2948a98e840ab4b19d22a50d898a98ea269a1d26d1a60e8b0fb044a367737a685e6af3b77c6c41ebe51ceb8ec249a86d26e912b28b2b31ba9a463a4871622c50917d453dd7c254d23dc1e4a10d44a1c494f62bf2506951d4e894395f4adbe3b3f)
(k 8 5 13 0x899130f68baac748493f27e294f66d08184a362690c9444d594c83bc4c54a1ca327e90cccea26c41d172127e3bc4c8ea8db30d1139f8b12273f0419a52558b969a14b1b7e9251214c88da8c2a677133ad1e3aa127e2c48b8c851c6c1a5169993b51c65fa1f7473bc23aef89a2c8ea66b08eb1534910e549b5633f86a24999d68688d0de7b9281eebe8b2ab3f8e8895151d21a51e3b1b90ab491877a25fa44c7589fc4d13558e82a50736ac47791d11d31ac67e89869255e4929ca6110d838e51254367f5736ac48ea922273f86a266610789883c4c34d751a56c9475bf6529527e58c366bf3f484ee3663248c294e3297282654a8b162136692c702132d90e3292c54b3fae86d569232762c51f331339ba2c26f539985be7735a389b9284dda4a6d84a48a2d86334791cfe1ae9)))))
(br 88
(br 101
(br 130
(k 7 5 10 0x4948ed0c4753b2710626e93ba493a3aa1afcf450877749eb470594a89b3649d424da18c3aa6c3a5366d11a4f5094c9dc4e89d2be3e43494bd68e1b4f51ea999ea54a32309b23d3a28449d2af5a388e89d3d902f5948810276469b36ba448c4ec3cdaa12523d55e47612959ebac898af918f58d91b36a3a0eee9236f54765223436ba63e46c43e4f4d0e61cd1a5111d8486f57bae7a89)
(br 127
(k 7 5 12 0x1297ac6c4663a1354a90c9aa235b04aa1d0b1d074cd4204953fd7e4a142758e9ec424a98ea267a2b626c3fcf4b7d752a29d3d40c941fe86928818cbd49ea3a8994cfc8c91926e9d11aae953259484dc948c93a7f8f83d9544e91b36d642daa44e8a9948a9254ef0b71b929467b23)
(k 8 5 12 0x4d9769b2913613f3d6027b468426027707b9487f2527b28a553b2510e11f4aa1c26a634a9fc28e9529aa3a447f9f9dca213f27901579dc1fe3e953d89d26a950fe8f88fa54a728a1cdb0d09d26e9a274ca2344e994eb808a726dea0f59fa4247cc75f24a75ca52a4a442c05131d12a54884a54f612a7b469070ee54c8ca6b6426ebe2a52a2461fd07afcf68b3f1074fc9fa0f5f9ec24da1534d29a54c842a67e57cf7252be0f74757c663a26e3ae461d6911d6e91d695a3abc3f8b623c9b16c861dcd226477a6cda26415eeb488771b53245328810d30707f439eca389e13cfe6d4acfe1b11)))
(br 77
(br 100
(k 7 5 11 0x2ca5652e902bcf64aca51af509194834a12489dc84a462525d3d86921c821dc1a50f232da553a1d23a4821ecb2772551b2511f4a8948592da564a0b28d1252782793b37b04b695226031d123809070b6c18f91f44446c694a901149535df3320a92c7cef232688926640512c1236578ef4cdf7233191f44434832a74f644c74808e620b1f23e7ba4c8e7f0d)
(k 8 5 11 0x3d48f9ea1ec1954a8728212b29bea7436899904ee16d2a8d92bfc21295929230873386c449b96dad8eb1465a5d75b93892d6e763d4e90897794eeb91892a86e9948a30c26f112730b24a9127b26a4967a8bc8e3f0508f274b229d12101446de4f112acbd42ca744a4922c96d2b1d036a1c449cd8227c419b54a304929254ac744fd1b4a9b212574b941a4b69599c362227f3d1374fe7b1b088d2439c967e9bca425492c765220c8ebac899e88936d6c44843a947331c7e0abf))
(k 8 5 11 0x2543298486894cf52a13ef51ea4251d9ea55c25b0956091723a86d1c8bd2d3e10a8921a9f0db093f83d5232957b24448a78c84fccc29d12c1869924a4a111e8911e1653ea78284fcf41b5d27aa9c2ca127aa544aa2453912434848898ecf52b111ea3d63a47512c93dbac8f9d227c4fbd50923eaf3d894854ca51af52130d839233d5095393904d279297d9dc9c8db1b44886a52808e91ec618795c89888becca3ee1e77ccc3d6ba86a3a14a3dba4f582c7c32902a7043bae221b51f1033d82826cf5ea1d66d057ad889a061efb8ea2582a3)))
(br 108
(br 95
(k 7 5 11 0x46c459b434846c86714c93312925c6d362871b2fc7428e3646446c6d4ccc483102274d22d33d4c5331345a241c53621b1d8d8a2a76ad092cce770d08e89ed0d5b25ad91309956c944755a7124b0799bac44e8a0b4d213d89bfe3a8945c4447d3e47c8fc749d93b4295d3613b4111f9f9131b4819ec75121469d26e8b11d9f90ca1a6e9f95dd705)
(br 101
(k 8 5 13 0x86d34a3cc4278ad949331173fafc4c4e9de8f87713a1c4ad99bac1c5167b0a77a9312155a6d09e899fa1c8f94e4fc9e1b4fe0ef8dbd44e8f61eca30dac9310c70d90c8c2cb4d8da3248e423a541948548a94ccc45493257ca79fc4c5393d5085b29d4d4c686878ebfc53507a98a707f4c8ff4593e26494459073fc34225599fa6c36a1a3891a46512a7099a28999284dcfc4fd37438eab50e2a6992349ba7e8b0369a448caf454cc95d31126a9291d9e88ec94f5a183b89b1dd1e9d9392508d0fce6495271dd1e9d0f58ea8e9ba2dd6136992851b07b38a7a4e53d134da4f47b24b293ba764608db6ba48d8eb918633ad2146c276d727a187591a8f9bbd44d89bb2847e8228bfc3194248d0e7f8d91b48d1d4e844e96ff47ca69d71d45cf51305)
(k 7 5 13 0x20a89082a253a7b21a47cff48c2ba7dea23ef53d87ad350d838811028d5391207b898eb3ba253aa31ea1a48d0877a9b54e29c3fca27b0a29290d0db1d98c84369d650c992a66226f11868539ee4b13569010ef88c348b94e4449e1de37c461b1321a45c9cc7cf58ea8c29cda86c15128b111868894e8449a44750d23f4b9f93a7722d0e236f511d45c7d4623b250f644c360a9b)))
(br 128
(k 8 5 11 0x83a644d84544d0453a7c4f8894593627e4a9d0a77a91b2549b83935075aec95823d5128d1462544dba44d89b7489b26b5d4252a9d928870990993ba75d22640f73f3ba750ecb1f646c95584ca274753b88dcc512a30959aa7643c8dd649a3bc43d1b4ad24c611a5d692e99fa6e1b230996591b51843b2c8da8e6214628dea953d92313f8990e650f632a54608c29b4e840a54518f665236658954fcf660ca48d84fce29560c5d4e08577a2c579531de87658954d877bf4951333145c844594757857a2e3e3f53b107311d65f9fc4c8d93b4c5f64a53b45ca2d1d5e5148b8fa8d131d)
(br 83
(br 100
(k 8 5 12 0x3f43a64a3a66b234748489d8ec147486d91891a1cca41482c8d5a5b11d13e5110e21a8728cfe469b0ad8986d829821d2691fe349ec476a6299b53a2b42d8c129a1c49e0a4d9054c55ae93a856a4f0507b829441a4633fc5d128b21a4ea3627292bfca0c5c1b50e254b71d6091b49492c5c224f70506d438b71d9883742486a4a9d91a8c2553a12a43b2c3989d43a6e1a1964fd532321a10ecb56c74da23a8b12a20df643525459941d269458874aa6d8227e9b27f111fe0631a5d28b8bbf47d8ada189b8bc7513330f62442353ee90f64687b8ea55362869d1ecfd475120e27f14421e3a6d131899fa2628b2af0982890a1c9f83195512952a63acb0f69b568a313e28d1b2308ea2c8d8ba241467e2352a146811028ea56b27b051d35f622f4d27211b1f74cfd1628d05116e9939b5eb29)
(br 101
(k 8 5 12 0x4fc5667f530494b69508c9367586ba67f2324a465fa21c74a269546ca41639acde7e08d4748e9ee9a8f1634766b3fa3a473d03f50e8d9a8878e8a1224952a63a440d34f62253f7ec440fe45cd5d20a6894386d44c9aba69a8d10a4a93f29a9fd0d0f1d9e82f943a094b8ea0444ba47e8a98e87b4083dc4d1a9594bfc3948b469238f89d48c91c24274be84a47291d693bd429aad84cf50221c84cf54215b3123646db44589d87bac2db37a394b7fd0c46ede44ed623a9d0b7a761f4b4ddfe276473d0c65151da1898ab49e8c69510f52e628b28c7d1305)
(k 8 5 11 0xe952a6c1b54a113318ea2c3fd464a88e93e8b3fe271123a84851a271d8cb8428c4c63b4bb7847447672f545a1c1c51695708f50717aa2c9b23b091434594323b417fa260b1f10502d93a7152ba536294ff274524ea28d02fd14b369431d8c83a4d3174741d6630544851a2470a6d2b2908b2c96b27ea39ecbe3a4104b2951d223f094a9ec748593a68f4110a3d8f545842a6e469f289092469f08b2c942e908b4ddd63da24ea2544ac748ec344aaa68c87dd65094fe365363b4718175ab2476332388840bd409b82964f640a55c33d)))
(br 78
(br 143
(k 8 5 11 0x8710510f31b589591d5ca08a5087b594a5b82c6c50cb613e4a97eae2542fa260a1947f9a47fa6250e3a89649ec74841829058b8870f68eb852a43436c747f8e91c27b349dc82a3a144f64748294662ad2264760a414a241444eab1d8ba25920958e91d4d54192b0492929adcc44fd1d0a344d06b60e61bd1341b5c157e8b1125291708e29a1c28d5d82255c221c8b8e94c44950ea3609dc579bd921466d2544ab24f622e4ab2482832a1cda1ec3db252a5191a6c369d221d2a254e99284a4b74b8e91d3a47e9293d91da5cc428c8dfe08b08d7ed2c6649ce93241c4fd28a24f73111a224f61fc449368d192255127b28c8e0acb)
(br 153
(k 8 5 12 0x815f9254f6765b0ad409320810d29998c75120bf89cc48992b1d01b4d24ccc4815fc95828b044cc63a1b54a45c46c941b6aa4aa4b1d60a6c4488b26e2e13622517175689532c4aa6e1a26c568694a9d723928518ff90a1a8919650ccb9084feaa4fc278de898ba2c22d3eeb89ab41b50e15a6f15a891259d8eb439a51645c8bd8546112691d64c5126f4da563ac909ad0df63f94211d60a551609534bf42629560c7536e1)
(br 101
(k 7 5 10 0x44c6c74cfc918913dd6444a6b4326a3d4e223a9944a2c9187b4c62648d0e810496b6569ed02951133d8e90eb3b8e93da5646495fa0eb448894ad563ac914b2df3d7a84aad72707b9babc74a3b0f75811b4b44c3c1ee6e2242b5029a9ee96ff15e8ed1e621d27f11e3b96c389129b02f9c4b61025f224fe8d071224ee2929ea4ef5495021025097498a4e13d36714a9ee4705)
(k 8 5 12 0x50e76256976f14b98a32475128b24a1c66a49438cd51624b1d3692a9b1464ab844c8a12566228627e26929b4957483d85f28d029512aa19e8e90ff5186d20517314492526e4fd65929b428a5422492ba4da1452b5b4dc148285b24445ede77929374144760b31448592249296c45a6d5a246e9143988897482aba456cc6ca7b1469f01de1257458775195f09187c8c8494628c6524536ff3dc9450c9b08ba1ab4518b25b988759664b1d4ab240b73b3b89d9b4954d8950751a4ef4310206d3b92c1c5827526e24a778d8389d6626921d6d1611f5b0eb224112a59d9dcae0daa54c51b3fa8c0b299268eb2e937071244b75b4f9431127f2de0b25da08e75b8ea2c9d8449b4952ba6e0abf))))
(k 8 5 10 0xbf8d84aa6d822fc7f45826eae22d1b306976594bf45f939a5a1250d1312a9b2264aa2d831d28223652051a5ca5fa436461d2ad3f446a6e2e13f2ab290df1745a543d89b5791745a8c26516255318bc4e3ac9040abc1ccae204c21d4952fb04f6060d0cf61bd5e9517e469b5360e99ed0c5190d3f543649ec8690d2421dce2ad13f868952455a455fd049e894cfd5a4c5fb1d45818cfd40cc49a929a2a3b431368489512745ab44dbf42555e8d989459705)))))))
(br 93
(br 130
(br 145
(br 114
(k 6 5 10 0xad45c1b5064c55a4fe7aa1050d3562262950cb98ab44f52ab127a15a4bc93314094aa19c9670fe57f0e770fe3a9013ba85d225ecb27a56a853307)
(k 8 5 12 0x8ec04a313b0f0ff11d879de361753b5d13a1ed4246c9d12558a860e2741074d276628d44889244848911ce921dc39a26ca8d569092847f93a8915a8487a99c9d44d9416e0e20cee20c0cd5b1f3d458ebb114488dd6caec44929ff1f4ca3423e49a483d4934923f2524a5263e106893bd751a4253ab14ac5c6c91723e0e32c65a655a45d3f22e97899222a79f94d21e5367f518eb651247c9d25f6721e2763f171624c8b1748b126458a6e75922898882225f35d1d1f7acfd2a23456a744e90111a9d27a447a880c6c9d48ac443d130cf453a90f12a5861f3f274da4f489ac52516283a7522e911d20e8d4d902d90aba54a51d29d131adc5e1e16379275178f8675765e40488bac88951526026b0b188c4c40562248c491aeb88d7416d89d351a44d63179fa24ef0d))
(br 137
(br 134
(k 8 5 11 0x1b28b040b64b2196811b42f4acf44691f1319dd442748b98a6596ad15a23c75a74b228db21d29513a2769a7b2956217c3d96429602e912a2c9d251489dc22ca2cbd324bc51d05d24bc8f922950ce5367e8b1620559d2879fcee3e3f8891b4ec7b08b8cf3f9cc752f0ce9ba2db24c48f86f9894498c5c48833ce63a46c2ae2210f4174cfd5b8f88092433a2f4d98cec80867091228ce5f4191b37891364526c30187cbcee89)
(k 8 5 14 0x13a7723e1642c9dd22ad1414463e4746b3b91d8083d9de628909d3b93129a4ec95424e45351b3120241d4d98db5124943da842ace67756a044c89907b98cbcfd448588be89156cfe3f49496221fc7b5088f097514043fa5e405312964467f498fa242b65e11f20d128d98c24ee951324555a1ccab27e1bd3b3b44875a5423d2575ab4a493f2444ac267a4f5574fe3e898885f22a9da449d8962451f84a544548a2769d58ba4276760a59da0ca285067eabd25024f4a54251aab9788ba9a732949d989410862049e916833b8ea24ee4bc4b0ea2a34d41cec37a3aad033a0c419bd73066ad979318ea2542ef))
(k 8 5 12 0x12141c8084dc05170f11683846cc5df63050a0e2a47418c9ed35318ea25150f58887b4bd3b2187d0c3b892d2c2353a2b64a1ea6f07aa267b5f07723ea33b8ed0dde1319da2a26258e22893d4a59ddde56c448ee4da84449369597a8e2eeb202a18a1cfd2a2a2f52022224abd66e264534eed992d6c2648ea26b6a38b8d914a8b2a33d136529dc474f54482c95b20d1277a6a8e1a2028945ce520227b0172845e028922ef5b1a0c72a2ea37f865ce51f0f58bd0c4091232c86b65320ee891caa1528a11179d9dd2224b17435ea831127a84aa4aff8ba8e0f1b)))
(br 112
(br 137
(k 8 5 11 0x535259dc6443d22475b2ad13a34b741ed5a7e87b8e89d1a5ba2843dab4fd0f71d1195293a1ed42dd40c5c1b2a111647cfcda284445334d528364e2465429f9b63a1b28c9c46caba4c41bd3b2f8ca862a2849da2a8314a8b1192b6224251d0ba849dd428f6ebbc4fe3a0bb4d08f4fcdb153f48b86d1751f1db0a7a091a1ca690e6d97c944a4479dc3bb64db1d56822e430f21e690209a5171f22e1742a91743e3a8147a85baa9)
(br 125
(k 8 5 12 0x25e22f2f92872d5e3b6f51a843fe369091d8bbd40a9aa5fef51061deff51a86364bcef8c97c888368feb15091707f7289d58ca5eaa513d4748eab45893d90bd55213b2f0832f91d08336c9562a116223c535ff1b9483f907539ebd5cb230ca4bca18782b65247c6c8d91187a2e424bc2cb2f9283aa0d2f2c63aa107125e46e7a818493d34c45de1fc11ea992ac44bd1e5089d4744ecbd022a426c3fa0e426945ca62edd)
(br 119
(k 7 5 9 0x9112258d0c7f91508f6ec265e4bd53359cc295b23d5fe4265e0a96ec2452d4cd6534488daa1c544768654a3edd58a0c1426d7f86d1c54a1b4474ba1ba862a454849d5ba07713b198a91525e776ea8502a309d5086ea0d62081aac5498a2b257f851a840eaa35091628c28d3b2f40b761333)
(k 8 5 11 0x4fdea9289d4a5bb5313f13adda985355a2ed4db343276928496a287a18dd4c6663753123a22a4150911253216ed3c1cd42475253bab46ec6503172365188d84fe5e872431b929b55a45c23d0f3f0daa51322b31f9fc8dea14a29636870ee4a5092b67791a3c90a2dbaa90f6439194961e47c5097c87d6d251178ad8ce615245e4aa15191f4648b898cf5caa12622951645454cc62e5341b45d98cf5caf5418b12b46c91750cc4043c467e6d7292f0daad54c96664944be4a4fe7a4bd5a2b456c8494a7b3f7aaa410ead8f89e96325509294fc5364a2c44d94f41d4c92cfe7b1b7ab9646ff))))
(br 136
(br 74
(br 145
(k 8 5 12 0x929597a92556c3c1c64a524b17ad749288d2248f944a78b135badeb3d0b192a7b1d2c68992f43e360697a94f9ec3e7f21051ccceee521e4c925588266272523e152729ac94c6eb2f5038a64b09a64b5d468e51414cbd44dc848fc4d5a0d2b10f55891f394d35d1ea9089f9a509acc55bb1713f20f1f9e83ba1d627484ce3f5112297c6c476a25a4dd3f9610831ac7f1f4685f5884ce9f4552435cf45897dd73f4488b95a9e9d73f11f89ab227f1327ecb8ed45330d)
(br 137
(k 8 5 13 0x34c1c778ef0d26db2cf43bd4542532ad071a291f548d23be128d242b09395263e75bf48f899c7e8a4888d08274ac4749ec2b51a2c43f01f9ae2e451339786b8f93726e2d33a368a48a267e11b2575c344ca7a1fe55c6e4248477a64a98684e532ef758891212a512b10a92667a0da77588a90b154a1cab090d05063f44c367f1d0e9868558b8553d89082aa6f3b3ae1b1d22f2911ba09298bc25022849ecfc4bc224f71faac5c5891d44845a42ab9ebbcd2dd)
(br 153
(k 7 5 11 0x244dd4540aa8d44c3c549d222e2a4fc34a2ce944bfc55a862445b3fc3695d4f4d2a913909141468d33b0d23a5ca86a42ab3b92145c1c839fa41c16e0e816e85b2461b1723a16c4862a4f60e693b8dda99074362ea30a9156999291d87890c7c485f73527b1d29e97c3486cfd120ce770dab111622df72145e2a25e6911d44c34acc3dba2125f45dd663)
(br 81
(k 7 5 9 0x1fa9e9a51d30643e872f0893191d3765e11b158b99c46a3a25edd77c2413d8ec261e1dc8ec2433a863752538bbe5e4950f1fb2f1f64952f25f157799d098bbac3bc14f5377c363a43c7b45dea18dba1dc97c5c44937408426c72f558f58bbbe2b1b)
(br 65
(k 8 5 12 0x8b909259f822e7a7ad762aff0f59f8e96ec3c4a5eb0702362a6ea2c44a432f87d0c9089a9fa638a8dd2c419e2a8d8b9073bd2f1622ad1a21e696ec5e86117a8bfc97b76a6fb1228e90f272ff1fa9bc5dea8695d02a642ff9ec743484cbbc9087b1d0cea3a351217c8d36bd45049144c367e3bc425123fc7fbd62e3d455cf5df638a8f51b4892861df2f84a049791f23a9dd0d178794125f152133d779a5bb1b)
(k 8 5 12 0x27eff0899ea3e778775591d1212a67af511f112ef7acfc3bcd21b47f3db761f1b1214587fc766a2456212128cdc84cbd171121fd02a76ebec3b84d9c5de3ec48bbe2e1ea495df3d1de1129b3a4c215292c744fe4af52ad44278ef48c261eeb08913b559a5167591b034a2ddf1d24a476424965e1223dbd5178dcfc4953d439deeb117a881f45c5438871438f603e8945846cd2871ec7f5887f40b761e2c49eaaf1d26a4264a15a8ec265eeb09e9b4d221d1b5889bd7e3b150b1c852f4481549e875891b113174088e8be893fb75f743))))))
(br 137
(br 134
(k 8 5 13 0x26423c8d9fb6420c9138aa4264e23a47b375b28b4f4205b228a1d63aa925e1568f4091ad93889fac47108b5493f23d62750a93a96291749dca88ea11f3f2a2eb469d223c22ce28d6c91d2ac23dde9fbac9e8b0ab28ecfea3234cab48f8fd408a33b84ccbd3b779d6083339528b9173a5573bc7c55833ce4a0cee3aefa88549231f1223f5523387f0f6672463e7715b4f6ae4ed2f339412a2abced4a2c522ef8d8a523e6706fa09ac8b89dd451d8f87197ccd1623f53117371b2244a53bc8ca0bacae8a526452c8ec31715b8ba8a5053248c2fd4c4d528cca69de758338fc75538a70453ba9445a648f1d0a90a7a28b6c245cab22e46d56772a55729e3e8d29a488a514b1f4086714a486c24f459ec4084690e47aa49a2469099c19c3a90e5f4182497e46a93bac67e89)
(k 8 5 12 0xa520e872353d0e250d3491ab49e9631d27a285fa14afdb18296a689476362c53d2b51d9f833952099339a5fa893a43d9fa266ff4fe3aad03fa3e9fa254add45c842a9321ed4aa688391f9fa2d1a2a483a95423ac409ec2a4aa9156852d44eb4cc75ab4554a540a85fa1414ccce20e7e8903da24aa8f0aa3d8aa8f68927a84408815588102b11543a08f68952a2dbb17077b18a550813d234906f97c643ad2228c4c8a7339bc8dd34eb34cf5121d4b124254bfc4eeaa3ad3f44c6427e9dc66aaa112f75a7e4f4d920ab63a4f49791a156ad15a54a3612eb06d234e227e2c5031950a964a2b2693a4349414ed4a58d1b4fe424f4da8916236a3c8e84fe428952a2c4ed128c93d0559ea25f615b251473d84a05baef))
(br 145
(k 8 5 13 0x162892b458c94478fb20f4d9088ca24af96394877aca8562dd2c64f487bd6360fbb0a42ad0a6934d246d192b453912a34684d58bd458c962e23a569d325087224b1a48b19494f089589ae7af515a9e9d21b4a11d2710a1a1e5ead929613a4b10a7acc7c2248f889589acab3d7ac3e7ea91d63a48bd3ea22448f4be36584a08ad3749b089a8a94eee9136b089b35cf42f91e22502b19fc3429e8f8b86e9d20eae92c5527745e66e5)
(br 153
(k 8 5 14 0x15f15f8eb748f1364555a6ed3c92cbc929d23a5b2ff1566e8e92b4dda1c1c8c9d229475c74a13a64a41c7fa0e910fd4888d57e128ea24ad8a39d90983a867a25ead084cbe0f3d0ad458b183ba4529421d6750b13b9fe6d748872132f56c949289b962b2a24a19ec767e15b3f2a6fb07da0e91568ad41e7e8b09ec74a57dc6e42a91212c4fd2427eab6928c86723d2110641d42b16ec5ca684191e4a5288bb7421e7e14a8d11edd4184cab5572f0a4b754b2115a0ee8323c8b6eba60ee51d215283123454f44ec16a6aa997ba426e5e152b1097a0d52e91d34f528c67e25e575d2830549d4979c5d345728ab1573d48420e5ee945823691a7d4c52853c76372f7d94f28e8bcfdd70d)
(br 141
(br 81
(k 7 5 11 0xef26d4b0d08d11f3691aa921a99268a521a94a64e2f50be13b7fa5f1725e3a902ef8aa844249ec748e8a57ac842c5eb1754897c647f9159bbd41b67254cf529efd7f83d5fb6350e2a11af51fa8ecbeb73d7791d53d2f0a77a93514f3d14f2f8ebbe1a8923a7291d4e423a754490940cf44087da24ea28219e128928cbddedd)
(k 8 5 12 0x9914a8b11dab8f6890466c68955a1e7302654b0d3763245c54b2d12831ea3744da9df6156dd1eb0f398779163bc33a961a891121168952845a2532f541c848e8f5055a9a255229c376a6837d909212dd1bb3b1326e8bcc7433952376134144d4ddf3d01f7151ff3f9eaa51223b3f0a28122a728e58c9cd5a3948fa861c54a8aaa47fcf49e8fd4754b217a92f29e8386829686d91b31710f2944be2e8340bedba87041cdc7b268455df1d05562a83779ca6d5088e8469cc9e935eaa922e27b1509a48bd506ef2aea889ca3e8ba0c9ca2efba9c35121ed3b112f50ea449ca117419d4ee22450d159dc74da9b0f62049da82891ca7f41a95bab1))
(k 8 5 14 0x21c7b23bfc5090f3beb212577942ff3388921e4be0e6b06d7489144ac5528316215f9fa244f65ee9106495d2ef22a6e89974892ac492cbe7f2187d0c11a44cf63a204e992884a8c2354725a189ec76764bc92d0c54687090b19ea4a14f3d0e9a6c961210f2531874c9421e4b2fa1cfd5243ca19dca1cfd0d8386eac42a3197ea4b2f092956489de5e3d50d589ccada4a2ae5e56d535350987a8e2eeb242146ef22c5456290d4e1e2a28913d1b5061133d11721146375621ba58a246e87e9a5133d90bbcc763044ac5de22e434310d2ae6e9ae7a24a8311d44aa50d5896314a4a5bab1a2e43539b8a18eb376a72926e376a7212862435d0f59bbf4ce224ab46a8c92ab2868dd2aac62e3ac6e9d6ef113290eba98eb28b258b8a9b7423a8951a86eb77d44225d607151d0ddf09153358ad0d68987a2e5efb))))))
(br 114
(k 8 5 11 0x12926ce924a48c94cc63683a542a63a52c34a2e0e2744eba54a2944aac4253314a9a6361326529717296aba6c8e93d1d3412131da994b8ba54ad91c7c0d2a3484da27a7f20220e349b546819a9394d484c9446eb22b31bb0cf562529235851f04e92b7b349533111ba994b1332191931b0cf63aa12424c4a6ca62e1b4a51524cc74496761ee7ab12762971d98ca63626498a7e9ca349891d9c91da5c7c548951254aa1d6207f56e3a6d29a4fe3b5f4ccf426e9a28b252974d8b89f94b28e9b17afca646f5)
(br 119
(br 142
(k 7 5 11 0x12f9fc042554d44cf4284b10997a91798a5507531eaa6838cc49c84cd367af526229b3d44b66a6224f555a8c12b3141817c6344a8c9793126301a9a0d42fb1124544da7b314a909153312d88f2b48f91baa9b492a024c899aacbca6841d3c53dbeca536ae534448834ca9b699fc85422b497c0428e433106d56828d332144cf5b33304aa76ae047449cc58a3c4c51fa9a0d422c4ab1532f11f55ce5b313)
(k 8 5 10 0x90a3e28632991215093d2373132e820a398c6e6a892268c913748e98f89a9028350a940ab8d95398cd440913142690a199cc5334d36889a0c0c7334dc7c0e936d3506a152c9458844cf44491aa527ab18dbd4254448d2a38d86ccf66627a2b5b3331b31311b366662b51f89a24236d9518cb4acd51a1063ee43330892766617c7a9362a4814499e36a308d44a9b1352836a24226669b0ea8f0a1368a192935237258ba0d6315))
(br 139
(k 8 5 14 0x7dd4c4dccc2669b20e762648dd4dea54c52a3b336cc8492925112698f9196cc4c8f8ce08951a366223e8d5689f913131464c5b31b8e9197e844e3aa12271f929231f62946908ca534b41a36468723a0cea74681159da974d9199c929324688e91b6198c6d06a3094a4b1b418893991b8eac5eaa91fa4652541844e4a71262891252c51aa5a665b8f898ccc4ebed3b107418419a4f65d09ac969a05d419a5fa3ed198ea8c146fb8eac42b652a69fa464b147e3b135091d465b28104dc6d1a928589ec2631b8e8a348cf74f1fb075088abf484c1c4e64b231fa92c4e3e4748da6445490a3b3f2a7318dd6428e0e28e3650458d153f28b0727f1b91ca5ea95)
(br 144
(br 69
(k 7 5 10 0x4c5291fa8cc544194a8ac94266264a9334d8265126741cf48a92544c4dd4d3a4a492a276914b537e95320f3322b414a67b1f1524f6260b30108994bf49aa024f6271d4086d089a9c7532cb2825281014aa25331d236a5a9bd41c50e2e95a14b1b7a94b0cb388a5419749eccc56a7a2b54b8dc4e3ad9)
(br 74
(k 7 5 10 0x519fb391077eca411269898f5106a9cf67e50441c87224d2fd106f58da648a92354e3626448e37299f95d27e8dc94da10e3d9a53ab10673493f9491b11e6508f8d9b5320fb8d836c6d07530ad869afce4a99ec8c4ca2a94c4d9613b370a9349329cc8c4f4c61121b53254cf646202999882c50e4ca534f9fc6deb1d)
(k 8 5 11 0x8e87a906d9a98a7d2e7b2309ea3a8f6593d475b31311d898a6935a9c76463f54a3eede0a57ea0c7e95a871b25296289b188ac94a68b19994d898bb3d25e4be625367a7ac748e90e3d532ad9f99ca694b5363a3666a14e50a8ca59eb239e836512a315a36512871fa808fd4491d1333d4edea8328252cf59e8655054a4f428cae990aea506c9c532a6c76623ba982c532cb28456bd432cab988ad224948ad4cb2c898bea19e8a7a1deb1d9f8a51968915a0d2993694b2514af514627af543942364a344c74c71b)))
(k 8 5 14 0x50c6c509f6a31f699c5420ca5c8e3a20315b1832cdb0f13136c541c64626280a665e1467192c76a212b154591f27636a8423cba4752b3109dc8d3247d3b51963258d9942965e52ca5d4d0991ade53452c9677192764ee4a91891b2d3bb391f45c1c468d9a68e2162cb196718e865a2c21e631b7ea2458844ccb33a2465a54339136cab51a41c6cac67a44cb1094c1d1a9512f94a8429a839d8e90eab10da95919411334d89b2e4a0b146a0c11a952c65214a872c6a71b2a6528831074b2551a106224e68d58c8dea21c5891a9ec0418edef5098b644950ef5084cf6e663b7d4c132952c53d0ec8c4be0225543330d95689ea644787155b64a10ec4e3b3f))))))))
(br 101
(br 130
(k 8 5 12 0x44c543f55e19d078da0c8a87aa765225307b3c8c4050722a475127fced064051522b111ea80828a25018aa3e868b0f68385790128eaf75d9e460c953ab41d77b9ea54358811d6594e923085a3bad3228eeb6c923589dc25e4be4f019889ecdc3655f4775a2e270d03a60343989019184e64e8d89389957d9e470183b9410198c3d1202fa25076b1011171f44a2b0fa188096239d0dd6112a10898a8b1236024d63e9b08d11b638083bbd41dd329523e47e965f58a2a0958fa0c4086b19a3d12af0ee22a456968f2180da9b44c548693d28a754dac4c60879eac42aa642c67a2262a9d358afa3bae46ef)
(br 127
(br 119
(k 6 5 9 0x22a3662231d0c2b7234d84495c43858a1e2b1f418891b21fb1f4aa0d161c48522a911b34b1b28a95c8ac7c44a1ce71b)
(k 8 5 13 0x1628350d2308d13d94a9c33a252a4a408d374b7293ba0c839294651222447a65ba7358c6c2550604c92d06b13991d102891d2d94585888f23a58cf6264f494ac636731d20eb1d456268b5391d4a48d13d23647151011cd2346ba440439c56828888b1d48ad3456a02998ec4c3981a5bb290ea0968d1a5ea830594c889949ce36b13fcfc9f891945624d48911344a4ac98a889c76522622667b2313294a2b133f83b99c2c26348d4f3f5488f1571d13f8e85691e7f6c9741b4899e880a663ab11f62a61a63b3f89854c76461b49f99d130999fc8d622c53d22615a58c8dea18cfe891070794844a0c4498e3e958d82652a175b2832023251f106d90834cc1c8fa26375311d8791120299b0a964c49fc0480888a3b3faf85691da5d7e9b3d19315115a5ca54e8fc4d1721))
(br 136
(br 88
(k 8 5 13 0x4951b0d33d22a48caf7da271d07b20c9fc8e1e2532318c7d82d1965283578552bc43e7e20d5f43123af88fcfc1498e768999d12dd2367486d41ceb4a90923487c751210669224226371d9088949444d3444a0e1d30f92883ca4269134d7aa34838235d22652a6d0637aa261e4a49486391a3dd73d1ea1328f10f53a26331d9faa414599cfcfe48d5e46caf7d8dd08d4fd4d33c9c6ec6c2475907ba3a44ee4aabe261bc9fa448f11308627c8e7e12254c8c2dc9d1e8122615f5f91a0e2be8e26437a1e669575c34358f54486522676244952b62a62af59188aabe6347c026d367a899da0e1e0ea4cc344cbd4a10a12369b150f53391f27f2350e3a89578359f71b09ec751f4321a4353613f9ea541d4868aa3cd6a3c8dd6ef)
(br 108
(k 7 5 11 0x3ae3a891d72f11f91845c965e155d33f04fe3b234484dcfc36c95d2ef08b18ce9376760dd9da2c6e932e9a1818d36ef91c842a7339ea2644c45aa64307032a0e362644690f1b91923117338388123c8d0738d853936b0cfc40cf6468711e264778a91dc9b9fa3646e9758770e6870776e927919fc6e8dd3ac75cf63a3da3c749022bce93ba34568a747847a9cf657c37d1dd62a6af9a51d6ea2e270d)
(k 8 5 13 0x33a26af34a544abf444e3aa921e2a69115348c6dfaef2c64fe4658c7dc8d5e063324ada1ced0714357bed1627ee923a19e7e8d548fb1d72f23e97d0c46846cf474d353612b3d8d8749d433a1dd64849fa555f23778ad25445846a55f63ec9091d2352a74cee664fe46a93fc5448444a2dba1d33f23b219e8dd12a1fca974cfe6624444884a248f9faa423aa99f9438aa2e5e4a53d11b3faa64654d2f0fe375173311590c3df622c953a44796146846ca52a06b91a35d33f0549033f9188f08715221d2b3d11a4aba6473f99c35d6534ad08cc7512fd054cfc1a67f5f7ec8447d16116753288d116c912a4dd1b515691b23612fb0d7d173f14d0a991d867eeb9ec3626a7)))
(br 145
(k 8 5 11 0x10f06b3a61f1514f42458c3d074a8671d72f05546ac60221f1b4564223a4767a1ac9e98d62eb11e19c665587f03fa54cf3d31c3e7ea90b148423cda3ac4d99d133d8e82553a274d218c2ebd54d589464a43c43dd33109b2b66b9e8ad8812a4cb3d8dbd44d8634391f11f1b57892d1c4e91e25e774dccdd71d80bbc36431ac44a8329b6668710e9b7787b0ea2bf4d40cf43da34ef055087339f9de1e162274b199d7c8fc1c1a49923a534753dcf48a89ad854d46e7a639fc3cfe226d909d13e9ab123e15b4d9e99c9ec0448846ccb0147bbc5348788d21f4d9eb641ad139fc54ce0812c64a9d2b69b1629da3499809dd5f0d)
(k 8 5 13 0xb139cfc3b8a79e93b8ac849f93f0b19faa61b332022ac9dcce2a1630f1274582a5174f99c548a9150c64ca2517019095311b80a673186bec9790f6c9015893d27a87b6499ac67eeb1538d899c3c4aa742a66b2669d2c63623e9d8491f27b3387cfcda10e3644dc04c71b1622c602a3d0ca9a762644f6769d11eb17dccdd61628f8a6cfd3b99c3c8f855d6e363f44590e9b045a0e7e9999c0512ef13d2b4da7e84697cafcf60223c43d3a27f0f5390f2bea70a731d0d124ccafcfe028b115262a787a564215aa70a78d89999d3a2742cac453a36672be47a2e7e6d11e0a599ebea747e1e13aab579ee1b13)))))
(br 117
(br 100
(br 139
(k 7 5 11 0x99aac1dcaf11d21bd4e2a32663f51d51a2c519338e88da8d1a951d248851ba5fa4d6662b45692951a7e2a1d241d0f4a85f43c7ea24eea320f339d88924b231d32957a742244ac55d2102206528f074ca44dd34d68d0e6225471d7aac48e9ea454475314c88d51bd5124751511d274e74b2672f44d5ad9)
(k 8 5 12 0x4141dd473b11d31a0e74ac4d912f0a39d9b3278e8950d935a342092a9d91c0424f3310935c8e0225e91c74b14a87a93d246f58e9ac4cc2ae03138e810b1335c3d1156b647aac67ea91b244e0a36443e6301011b3d4d9adb221e221cc6b0398d7839ec6e02f509b4492a9788f12f4dcfcba4ed3a4443a93a6b58c16460f54d897a6c978879ecee6626e464bd2320aaf4e94310b332a64392b1b28e99c8d13011120b6f591a66b10992668f13b99aa42ae5e27a97ccd3723808b11365693b21d133d8795f2635b89b663aef))
(br 130
(k 8 5 12 0x1d224648e228940c34446261028927e46ef08989a57c35462230d102f5538a1bd52a3a4918f53191d9c9d30d053a1c57a241adeaa391bbe7ab124648e6229ce329035a3451a76460894d92a254ba142e94e8a3abd1b23778990f6890d644c8c16222c7b44d1e262141deae8991abc52912224449dd473b86c042544ec048db654614b3b1574de368509f9396b8db649888daae894284a8e6855887b0f6776cc4e1abf)
(k 8 5 12 0x1ba9f0899961a1d5ba730f677a6c8b8631238688706db298e7aa377a2421b233d5122661de6b9196d0e07ad1dbb1709fc8c91a269ea15130d3da549389294d89840d35358d89f94681073359b444a56473d778f51eb4d23246666fd12a2668928e7b1cd62dd8b84384da49a421e67190e61cdea46d130e73348d0e8986a9c47a3a28aad475b24546c85b1d3f4205ba6ca7e6a46c39d1c4a8e71311e102dd4f846d0e954dccc27f5393845a8e3646caba7c429169b9993b075a8917330a8d36a699c9e4a236a324a8b06957d173389b661abf)))
(br 125
(br 100
(br 87
(k 7 5 11 0x2b49f1de1063b86822546f51028ea7e52b10fd11345ab64214d939dc8da7e1a2b44693a47512a308309290d068150dea5348144ac62f1528624e4c65f210add56770d5181deaf0d89835a2c2368a8ea24458ab23a8b44c4c0ea656090d102654484f91aa311d32ac62a838b88f08f3a89b4cd5c3ba2627451a362e8108320636ef08ac5d298da7e4701)
(br 81
(k 8 5 11 0x4694e95093c8cbf0105f8091140494883c96769d4aa7c879fe29c89cee3a22b1d9889ea4a9d11249434a3b11459254ec552a03fc75164c47ea4e97c753b3b1fa22454c6e3a8580c841fc89137258a8b790a7f11a4bdfb0f80858ca430602fd21e3f89b4296241c3f8929dd3a954fc5692496225444eea34b2344ee3a35ac4a589bd2e1ea723615954c6d0a102c11120bb559bc6d622c4a891d60cee967f14352c7f8e92f53844881a6c6d63297ac5c21f2f808b152e2a0d20dab1a6b0460a269d9184ea7c60ac424f5f5889d4fc8c275621ec89a7438b06031d2269184091744b05625752752c9293360c8e2a699d897c8c60843c6e46b114d4c58227e362050926e60d5d1b91c55ea1172f0898ea5f332661949f8dac6230d)
(k 8 5 12 0x8bcbc8884a94ef58bbfc44a0244488a2536ef1179884ea55178a9330574cca731a546091d99bbd370f1321b4c64344348d8bbd5621630d1ea6d4f8406431d21a45e2b112964756222eb186bd52a29f170c14f860885226029507ac5e36b1a7c8e4e2226d27c445124fc842c6760d2b18e8a7982b188c36667f22e1de8990d112fd44cd3339d8c14cc4a8954487ea261e1567e87f86a2666691fe8792941bd54e07b23a98c365e1edfa8910f8b9134761ac125e87d244758224f1d44a160227cff11a0fef52347aa1e2e4ec2247f4463b0f90d0c90a9a13f4d7fa921133d0d64752a56c86233314d87a1aa4c4e2a8b)))
(k 8 5 11 0x43c89a2c8a942205eaa314645bbc58892ac60294b947e9de43cf55391d2528ea548c836a5448d5e830993aa8e4aef23a939460fedd1ba4aabe531758b84205fa26d2a2563649446c41c3e52dd5888912a16ca19fd062551ab10959492546a8e2a4bd0f12f849fb1b12346e7a2870f92ac44264a11e892921a67b1b91c55de26c8e88528e9b1b13d34a321a5133312f4754651c9929f178da66b186c442235318c52a02e5338893d4e111d44a362549f99c45161ec50c74424f6236a98e8fd2431d44c449489f1ca43e76770a6cee43152b92522694c8492cd4949caa199a744ce6a28450cd53a2631b1424566b338ec0546bf))
(br 137
(br 85
(k 8 5 12 0x7ea1a8f1ec215524351e2373d11b8ea8d2a6b090c760222c998691d22d1e2643da2d5ad907786877b64e623a5907b8ea2e868599fb651641c92a1a9983da8d02770ee082694588b91d869a490cf5471f4aa746c9222b5114a840b64e6243311114acf41b67a4748b9110f71d869c55ad945a9c4063a222fd1b25385790a5980c75162228b02631b6ca9c6ca3647e7e8b2be3b4377845cfd270a745a024fe3efd1b23649e202d947e7e25e4f52d4657c762e0ee5188fa9d171127e1172f82853ccc57c6e3b010d94e91f5193b29d0129629c8f9fb651f4591125f5b11d2ca4f0127217e7f1f57c5e1a89)
(br 95
(k 6 5 9 0x82a624760247d054e905475b28b1b23664e7b08aced164a47e93aa58f8d97091b3746eb662321045cc50a112a58f9b211ba0a2cab9ec45845c753222c7b40b66230d)
(br 100
(k 8 5 11 0x1124be3b331fa22413d131d99882ba42bd0591c96966b23a14efd13a7760834bf47fa971d44a2c3fcaf8e91d7e94e275d23f411f8891b7f9a5fa4446ca9c80abc456870f8ea2d1227445d3b2504ec3e7688c752b21111365160ea6ca2d062bc2053eb115ed911f4ea542c44aa74d2579236cd84ca2bc8aa2c58a7c46d1a04f97b650244457e5ed945a9c2763e88a567a0ea7b0694ea54ee444772469d901164f69388b9993c99a46203050d222ca2416033b3bc3c3a8d23d8b11630145c229ed021ed1745abc1a491c5d3a2028b9dd5e22218e3a673da36104889a445d5e348af43eb71d45c7d130d)
(k 7 5 10 0x8ba0c7ce116256c4f6bb238f8af45c14919160a77ecf637110839988fc444492780c1453c948c91f99c75160a2c7d130508957925948fd12574913058fd2c44512929fb273dc5c409174492f46c52c3e02102890e301578529dc2692a990ef22d0145e8a898f827d326512aa7127a688fcce76117338ba26230d))))
(br 141
(br 81
(br 100
(k 7 5 12 0x91a544a894a553f072628e8fd0996cc74ca4a498a02ff448e11c3052031d4ac848a9293fc1b52a6c8a94a49f83c566229cd91079da564a27c92b643666220ea926a4a8d3f498c760223a4dac497a624555b8e92988a245793e879ac10d522a454c545f1b5fe15b8ea228b4488d11a8ec552a7f29e2361ea77ac5c31a662bd3347e6a29c897e9051094cd623d44fabe2a6cc5e0f0d)
(k 8 5 12 0x22a94a544ac144ebfc3fe3a2231f7a9294148f91f94bfd4e4a48d27b0580b944e49ede42654b0782c345087fc7453ca47fc566245450a932992911868a54748291d50bfe024748ec147fc55eb170b129dea5042d94128331abd2e3e3d47a8f541ac5c20eb3d0f5ac9ac1aea71f23e47d0e46a6c9192f25f538f81a4ca812567aa722e4f497a7af57ea2622ef27622e0a0a5a0c7d3a22e86b04434eea58091727ad9252a3852d062e49d3f05838dd47425252b949f45d02132f50609a4ee33c7d169d115549296ea2e1030713398c7642d9081459013f4771fa47cce8b9085f8ba25febf))
(k 8 5 11 0x41c5060f0113157a24ad0a7a9bd44562e27f231014494f532422bcfd9ed6e1f0d08f2e9110a75691321a1853a1c9988941c85fe8b0d66c845b651ea92024051e08b418ff7a95ad913a2b4f543a9cda3d441853bd441c34d61cd0ed9085205ea21e1a23cbf0191883141809cc9f8fd40a1d12ef08fa748b87b31a9c8b9174ebfcce1a445622349ea6313f34a744063a21a4298dea3fc2671d879fe4111d4367f1134a251695))
(k 7 5 12 0x17c568912b4409de1a5493d23ea71224fcd29d2528f98d2a1dc929a492b643594ef522a1129d6c86ca642db339fa74ef0d2a47a88724255275b22249d80bbce70f1177f89d21f0d4488910f34a520d63fe2a699d90f45e3e9d4aa8c4053a2028941c4067e47a0e8186882a244191243642d911d23b0592c05deaf))))))))
(br 100
(br 85
(br 123
(br 134
(br 136
(k 8 5 11 0x1135b47c3e8b325427d667d9e93b44c6c3a91d9d8891172f7d859916898d9c414a8fa3a3e11d4bc6cb306f27e4cc7e7a46e7713288973ec4488b4189759c6c186824ecb19093b14e4fab63f133ebbc588b14fc0da8358c1c8b4a837a44378ea9723cfa25c8fc1c4b8aa53e3ad938aa44b83d507633d84f16253c7c8f9989d9ec28eb659d241667d44cd43e83d9f51227cef9dd363627c4b912b108b448569128ba29ee2727)
(k 8 5 11 0x8f2947aa0c9a8b154a8c2c5ea25e8f2cdb236444a762cf2b6c9c66a27a2c6c2f52ced94ee4e2af132829927a9dab5df1b15a404d90b2614c88f29b3f28e2bc8f1df1b0ea5ece27a58c4c54ccc549472f8792111e11f792c36d3593b312c22be4e7b1025184caa4ef358ef4e8a33bcc2979db2c388ac9c4a98758fc9c389458f897d34b5c1e4e25ddf3b6584a99c3e907586764aeb2710578614fa667a12a670ce19ec24aeb2719a822e9e832cc29c59b669e6727759a6c9e3705))
(br 142
(k 8 5 13 0x4845290a7aa0c548af9aa56a309faa4ef9e8e13be561528fa5447dde54cf44567a2a656a325677ab6a20955498f3187c8c569ea13f8fa549088f53bbca0aa67a3bc77ab4f509aa8eb75522a485c25488314f2377cf5f60f60d33d53a5422cc79ec844fe7a2c2ad0a7568514486f3ecf6422cc3e8fc539628f4abbca989c444f52a80827626ad11337cf5c20b6b312a36626511ea7d14e4f52b271ea898b11467fbd52aa995822b114abec599152253b4acc66a2e46c95e8925495bd414a83898f51279dd06468f06b529660fa6f23d120d6b348c3ea021f5015994c3ea0289a08af95a141bc3794f1111e438ded99ea76ad77c6c28e5621f3122b2b9a84052b8fa1f35598f511e5995c2562ab1020c04da3e92f0a234cf47d2768ac06424054f15f898fb3d9f9ad52224276624fd12832cddecb)
(k 8 5 13 0x43d1f24e22444a0dde0e2a321eb314659c9c44bbe56cb13b9088f9588b2444a8d959cae7a9388790f085319f52b3d9ac6c5342976d809f4e21c431c05319387f89fab6a2b323e4f62209dcf6231f27a4ec1cce4456d2744ec8f83a233d3ea55c2151a49f45688514ead10b3d3ec45df23222598e991895224da4c54d3884fc8c48c65c85734d1c64e27491cf42472127648e5f2b36ae5c24f48dc8c589112225d12b5191191cbe7a955489792b4f92d5b150f614f1b9391b10b11879296393d27a7d07d91894c8c4face0e4a44acf45992f4a52a6b8db8454c65cbe9a4bd3d12f25e5787d35292522565e27ca6cbe466b36819707a6ca4faa99582c64f114ac29b3b25f3d88c6c9e84906987cc636514152b19d8a91627dae8a756d248d85d50442a3cfb3d88c8ddef5)))
(br 134
(br 143
(k 8 5 11 0x1071661669fcee3a27e97778af09ac9d3b0583b2c9f899a9a0e27cb31626793853935b495f5349ca09633b88c6c51851cace21325194938c164a2b431c77b6ba4cb4d8a327a51b2d5207787a1257a6ca983827a7494d3a21e7e970879fa5ec7092a749765abddf23139515122250525e22622a510f4ec8ca623a4ab6488a3a8ba253213f44b1c4fa5e4253f2d8a78da5c8d88946e5e8b5694524a9f24aa293e224a3067a9cfd63119389932d170ea28e2f411631119658c755229c4be728909d9cd649791b1f89ea2c9f53c45fb13)
(br 153
(k 8 5 13 0x1ea8f13f92a7c264e640484aa5472f0a54d93e29a3ba3d63071d22a67e15a9b4e874ac45184e99dd2699d8a7047aa4849de9ab17a92f25e4aa65b214125cfa4d1524da368f1373f12eb30e959871519dd970f1357488f06f7ecbe2613a9b21e7110f44a8c4d5d21164ebf626779d91b236a710fa6a36b17a897a64ad44db31713a274d223cb17a82c5528f6584cb2c97b644bac62626c51ac458bd49e86d26d6226d3acb09b4e8cb5392510e9b98b661f1d1164f93927e4e11665cd44fbf5f608b9a9b44593689034a5cde93c4db249c9a9961d51f3f0899ac6d6311)
(br 145
(br 108
(k 7 5 10 0x4d49799c13f1b3889793f1b54a8c9f936af0831d4518eb472b87353c9c51840abc4bcbea793c4c25d0224ab10e2974a88924f5b25e9e936549ac8d9250989ae6b2f33a553212a44d3b2756c3cad9474bd3244cad2bf0643c87a1d4eef)
(k 8 5 14 0x57b2d1119625c7dc751ea90448fb1132d5eef20e18ca93be362bc778ef8d94793bd4778a7bbe3693cec4d8cb7791b28ccb54c3c41cb09df1b7a91b2f30f658869a4fc23e7e23e36a911b0c6af47bbe2223687a6c639114bbbdd209510f33ac5972715a0facb87a6c4b81b6367588bbd4f3d0b16589f56a6a32c65c3c26a9553c9ce225458c941acf51ddd23d55a255970f4d86d49553150e213aef0d74b748a3146e99d84f95c4fdf73526c0e26b1129977c6c07d58a3ddf2557828d330f13327051a1f353b9c43b8a0cbd324baa423c266834757847d6d2eef12e03eac4c75b87a6d9701))
(br 137
(k 7 5 11 0x444445624451d6caa4474abcbcabab5b2ef1d28292f3f55e415968a94b15488b2c1d6228eaa457847abeceef6c865a22b12228eb6488bf42bdb2ef17d1c6c865cfe3a0a5b64b19fc744fdb311af9117e82d9114ba3c25e5e8e92f2371d47b65de6b25e8e88f45c8e81c67e43c755aef6c91b3bc9f89522e8993b648d9161bc7d5688b18e31e5e757ecf622a7)
(k 8 5 15 0x11515ad941c26c51c7412ed98e9ae1e146b183857946b109b9ec3e56cb025f018795f533987aa3c57d4d0643ca48fd579276c92724ab18ad6c4ed1d4624f4d29a53cf414aa393c063a31c1de7d57ac42255e1068b9fb6622fb093d3e2a51c5191e891154f8ce589472709f23e2aa96c82c62b5b578a929a53cf465c063a23b352b68e952b113ea7b66221462c5ea28d5f154160e1531d23a56d164766ad90a37ec061e2a456a5e2b69ea711e23d4f1d0ad53854c76221127322eb3adb643a55e32ca78ec05df1b)))))
(br 126
(br 68
(k 8 5 13 0xaa8b0ff89897c4c89cee2f33090c4cb39988711690bfc3e8c716663d0643139e8b33a5ea1d30f21eff65a9c7f93f7d8476870f1164761f5f10e89a42ff5990f13fa1bec4395e3a65eeb08b9088b8ec4d8e22c8d8772065ef50913d4c797ba443cc735969485d28511b7a93aad0e9458829d28b31a3c7aa8220a90a8e5f3488dbd502a38bc5463893abcc77d8c727f218991b14f2f7794905b53bd451902af22a4ed0a4bd5efb08b2be3b138bc0451851bd5d64bd211d22150645e26eb1d616c25e0b3d898eb41a041217fc6d2e45d1d3a5d66377840d44833a47f911a9852abe5e2b63b13638639ecb1a2650d2f5310289a0a205050b7139fc75662a67fc14778429472112134a5dff1b2aa2672f74bac4f60a1227114e691ee221f51d05b8ec043be0b3d4087d2a7172a71190c4d171f)
(k 8 5 12 0x4551323646e2a9b10289c1c28e2a15e9f899594ec4dabcf58d9ac8d8af137157d88d93b90d86271d11f83844e3f21459131138fa7cf6659210813ec5e0212e75c7c11f34c84fa8b030c84fa9f7491312f330fa3844562eeb40d24cb11d758551f53e1dc909f5161de44dc228e2f4940c7d5a9d1511231595834a5e7d9e84f984750ef44e92715687b21e49443cac52d164b967217fc6c88a422e67a11690c5463a429756c4e3e20491658e91f41171b41852c5e661f68313f33a49c44f91722a449e838a2cb343a05eaa7))
(br 142
(br 68
(k 8 5 13 0x116a7bec658eb7d8a714628e86cb98c3c8889528c4a8f551bed160de958d865bec7da544ac4cc5d2af52ac9c93927b791f1fefba184067eeb1118d8859fbfc12b5f9884acc66b0f5992b11f3d418d1e1ea31c7cbe8b36a8c3ee5e43c7da268b23ea3a1ab4518a35683fd0f20a8fa1bd49ab64db1b8b9c43fd3f88848e7b0f6590f3ed0145c25dff2b8d88fa553f088bfd2a3fe031b59857c04255eb1163a6c7f8ff44db28f91348c4be3ef509b4a89722db218f3f3ac97588731b49fc7d3227e8b2bc75cd51f3d88814148e1f219eb6445951829059f91727b3f89c7d5a27482897cfe029716223d1f8293f80abc2471f3e85895f41a1c3d963ac9715ecb10216cc68f05b3d51ea7056d0447a9c4790eff9e87fa1dead90b1ad8d95389510ab1a0c0636ef)
(br 128
(k 7 5 10 0x44c9b2748989b579ac4562e3ac84ac48ba12a5a2a6b54a8c9f8af15e8f77899cedf611e28d0a590994d9c49d75c948aa4e909139f89fa5d6613d21c8c4844eac646af13a51d62a0c9ddecb0f58b917939211ea951feb34d9175040fa4dcfd961ea9542ac41665d1ac6d2c9311373f38b65522748b12311f21ad96fa18d91b29b9f90c26d3d358cb12e8558d047aa9ddf1b)
(br 78
(k 6 5 8 0x23f230fb43cee25687a6c25e3eef65a543ee421bcd92272b7087b1653604336a361b61ed921e4fceb898eb0771f52f0f91c7ddead)
(br 88
(k 7 5 11 0x1132227331c4f8af4d8cb14757a3dde23d5323054cfe2608f77c3e4628e8fcd4a3cfc8491eef7583ad523adde2f08577cec7d839cad365482f0eb0ea3ddf118d88a8cf1b11f9fa424fce70f6590f44c18d0a11eef89a5c3bd1b4290f25625ceea921e8dbbd1e43d972392a5424eeb4a9230b31512a48d52ff9584ac6c8dbae2e3ac47893c8cfaaf053c8c974787592e9542c6ddef5)
(k 8 5 12 0x95a0447a0a20ab32a5370f2668d82a64aeb132286ff418a19c436aa51f1b8b8cb46c8f11e873fddef522e7091b21e5711b4390dde45c9fbbc9f84f9b50e1deeb459c6ba116ef0597789b1365998c3c2e84dc3e629990ab47a91313f9aa433d3e9131c33d1ea6d4a89512b9287091348dde5b9e9f4d92464ce2e48ddef54784967f130c71fc448d91b99a46f508777887aeb655a4fc49cc64dd9c94891a7e6726e7b0f2272b0e21c4fa13dafcd5274aacd96a7)))))
(br 122
(br 119
(k 7 5 11 0x21e2be22cb041a7b118f9b223f3d23d62eb044ab63e21f4d6c8d944492c041f6030506387882d2e8e494428813ec159627a7d88ac55f23111448ff12356c95b25949927725809255356214d0c64bd0647bad6253c442149911e874494e58bfc7f8af35841c04ff6c85d3fc12ea7c3cd72515223c4a97523115889753c8e7b1b)
(k 8 5 13 0xd949c2153644c1c8d92729e2241d1b236891965691b1acf6d929e470f24e25e8fab4939b51241c58c949994e58c45f6c709b97a46236b30c64da4624ead4f636958f81534d0a1a566244cf636ff1239792f45499bfd234a84dcf44dace0b0f6c8c72369b09f56927458ff63bec828e1a093d29a91ab6a654d2331c8ab865f0f5381434b9ed371b31c88847a5e36a908da55365d21e448af136548952a67a73838af919f5632b08f40897d24819388f26d62414d91b2a908f41447cbdb253d34da099ac4894dba44cceb58853a832380a3c4088f2048d9d641c94bad1ea958d34fa47c97c9c87a5e2868d95d4b28c999472f93b643e83691e8d98d0593a9d5b17))
(br 146
(br 78
(k 7 5 9 0xcb13165a5456c5c46dfe25d07276ff15b87c8e563ad3b47e2e9b14791a023fc7592f91a6e3e18475964ff0ee25cb3232984d0eb3bba5322027723e970b1415015792f236581f6271f23eff22eeb1658fc8d5aef)
(br 86
(k 7 5 9 0x10544c5c8a9cf4fb2118e44cb6951de49d151fe7b25e3fe423fd2f77a5e2612a4fb1c9791c7c2064e20b2795b2c77897bae2e22215e2eeb0b27b4a9170a3889ee4226475a5425f278bcc4978b24c9237791312f532572f287234ab861ed9)
(k 8 5 15 0x2daa9070a060b4f1c259cacb12be7d96106a69425527788dc4c2c9cc95a669b3bdfe1531132c8798e6719625ddf1b9182cbbdd2444692da7db85b2424b9808cb28c28cb26720e247638899608531c3cc706b87b2c25d5313339231969b10f1ff3f91aa425e46ef8d94e11b53bbdd29111b5989f9edf623d4ee126cf431cf62a4ef1ec91952cb9e8a59d252ebb2308dc1d2e13f2357cec54b2cd64f43bdfe43cc718e87cf6469b2464ad1647e1e23e66a683be468f2260b6e1458a6cac91a6e1e7b9ec449f9fe48c26e1e979589759b2d4e46cfb20a7dc9c8d911398889cd3e9b2223ed5e63d34638c71969522e8f87839c3c57a7d3621ecb5484ab1c2029b659012034747abddf2326646c4cd967311b0872357a7d3624e7fb2c48e1e4fd178d99cc754c1d627d)))
(br 138
(k 8 5 14 0x10707b65889838659ff31979c425e710e2a75cc442cc97c5d1274d34449d246c9b1d2c73d888a3680aa429b0f41c5cc44ce445358dace820cb91c3ce109fa262270b1c88a02a99782870f9aa5495a4648e6b1b13580aa4658ff385734d152709720e51311368ff091d7e931122270b6501122e92ecf43fd961648ba4677749c29d0a38b8cb8292f5c92b45e1213187d043ee42849ec53a7c196a74252a146b9a49c64e2cc0f6b387cfc98c6c4a90ea70f62ca7536ad)
(br 143
(k 8 5 11 0x3bd968dc044a64613b63cd513748af166778a3c9ea6976589aae44d47180c1c58953598972bddecb1354f84bbbd96e9ae9f441c89b2e62197014c91721e45d233bbbdd29d13242841368b3448b3112853e859b2e4e2469727cc70d20978d93512b34d89f87d53c4445972997084fc579f5132325e9918e4bba42255e49c91a752ecb77cf491a424d92312f89a4690a5dde46c77a7f4312f779179888dd1d179fc4c4d92e1ec77d961f235393f2e490898acc8998ea72712f4b91345bbd12ad)
(k 8 5 13 0x4ad969b2262b5d243c0daef07b70cae7f1311e898c70d2ef87c8c1ec9f4dc6e7a2264f61f2b12707d8da267ab365a9c4d8398738890765cac11b4bc3e566312e75a5627f43918759f51e65bbc8d8af27e3ec8c25e46eb0633ea3c0813ec8d5ecb77a267a2473d13a3acaf4fa6c5784ecbca693b237592b1122146590b873e83ea3e7e3ad3b239ebbdd2b12ba8981edc33f2469391b0cb274d30f4d9230771370cac21f4395a267ad91323be7a44c27cef9e826cef3ecf4ee4d49a90f77cf677237482049f579f443c4f47787a7667274af91a6e0e43c2764225c1f562af91bbd9615d4ac840d67d4dcf63701)))))))))
(br 79
(br 117
(br 108
(k 8 5 12 0x8da0e0a393c6c42a6c42c1e7a1314466b3d8aa548e8fb20a9551a0e10a4f5371d416370120a136732ba9520a0d653652fb8ba8e5e0fa28c41cc51546c5e0e4c423e6249e2b4d0ef9ec8ca892fab842932a99fc741eca6a7b2b93c1636f51de11147bbc4088f7795257388a9222ef9e877a143bd1e3bc54a14b2f526a23c47a04d63bc28d1f2b2e9c63a1de954e90553441abc82ca454895416364152f45a14829052c903939ec10e2e15d7acec95c46668f3ec94599467d89511f95aa4d614681d2cfb928af13b4953151bee2a40c3be0725237159182543bd2a552e93d3ec962213a15325a5c0e3aad)
(br 78
(k 7 5 12 0x1621dc81ab52b1d12581c14818774c91e40c20e2f1574823e6b2522b175ca341358fc0503206739188f10345ab63a3a44ee470182bbc21ca30fa28c879a9de0256858d1ba491e7d051ae4ad95c560a083578611f692e9023c9290e76772bd4616447ae5071522a4555b3305b41822e6ab951c7e2efd)
(k 8 5 13 0x41bf44191ac146c81a8c44dfa44d828d9035198c52e069f91f9a9ec4fcf65187b28c37c6deb530ef8d961a591b9ecec23d353b95e2be7a4fcaf92eef7acbc2bc7b3e8af8aa268dc144946d7a91d3d532474e91d228d532581874a947aa3dde4748d0c123ca3468fb250fa8a93f8fba42be7b2f9ac8c9e952255174d81ed2a9b08531848d066388bbc4193610b1177d35ea46d050ca77ba41a4f6778829092127b8890960cd4ef9ea54da1de8f11b428812ea0c428ef23c9b97893a14266a942bbe370107dcd4abbbd0a1ec851b454e6a3bd1e4d4f6105ea638892b0f53d88531c9c978832da6d82958e83be12850ef42c042be564da4e4791b12b8dcf44ee7b273bd0b0524e1111cd073347827a439d9a52714d2e33d223498dbbc549cd0a12b510ab273dbd4fab1)))
(br 125
(br 81
(br 128
(k 7 5 11 0x47427a4cc3646206658bc9d512424842962f355787115e651ec48db21dd5f3586cbc52e6a2953a45d031b20658bc9d359da9445ea323b09219ec949a9824d65e23c7f26a60d84304b277099d3e6a4d54a659d8af3049a95ea50af3298229f3b8a9de2efd)
(k 8 5 14 0x214c111a3d4853dc94548f68688b296c18b9c47e87714aaf2762955f23869177aa0c4d51b52ae492a9626b11849298da549182b5fa95a1a70cec3494a15b0394896de21b33254384494d72b56abc568951023fcee3a918fd2565303289032b49a92a494fd25417cb220e92d2cfe779d883234529fd5f158ba745291793917548a94451e2a44ea3cb221aa91175288dc3552837aac49e838abc8ba4f1b5687fc6d15237032de4acd63f85d2b44085f2cd36521495364f1b8ac5dea2a49d2364e8e208595b84f6ad928579358dc548dc1c3dc4441a6a3d95e1ec8d4ec8e1ad912f9891b2c32125f2b5c9294c498cec4a4daa90a981cac3d8fe1fd53215691b237231499ac462a2a48ecec83a460d2a997cadea2c4a6a6b1b11a2c5532f15b185079a8953dc461af7))
(br 69
(k 8 5 13 0x7e94b3315a5284ee66ad8ac8415b2981860d8603133dc388da4edee4293f266f77a85482a4fb1199c84f76ca3c27501818ad1eef52d8a5455b22071d1b33d056c0d4f1326a42a2af7318404a789b046ca034f1b22b4d988cfc9594e2b65252bdea645453bd48ab65fe1cc5253194a03031b24c481c7442bf603218bc6c899c26c8e17b8ad15b033f87d1217089a9f6222273f7ea1d4e7b0af8d83da52f5275019f89d29c4cbdd0626b0d13a6c90aa513a80b0666212a7276272f)
(br 77
(k 8 5 11 0x4864a12ac19dccc4844acf62207b2bcbb3d929491073d106958dc8c9787d56888a558212ac71cc1ce371124a9f92591c0cf6a715e254fe1ce221eb334787f246145ea1de1a0e73d0e6819663a9560ac44960e3f94d0f62434d3ec943d90791c34aa07b3ec440fa6bb1c8d5e1c48f14d91c94528958aa3497887256520f7239292b8aab41fc3dd86470d8db6431d1e528950b19dc348d60923247033d8a7246af978af3040ff3b52983177e8d91b242885609cc578a7818f652c5562e7f52a0c1edb224a851fed93fd4e3701)
(br 131
(k 6 5 12 0x276a90953f9298195e9d1274e893927279ccaf1fcfa2562a7a92786b6452917608399f445cfa8554ac44291548d1a709111c4949fcb6a350d548868e148e225553d94bd4faf7)
(k 8 5 15 0x222f71ef2f09d132f75c9212bc81c6e024ed111833311b8b8af9d82be5e8db2c044e83dc45233eb664a304af132274b160cec6084ca7460ac666304979dcaf809b3230c19d877809b31707d3d9b21626577c461a276c1182304778bc05fb61103999622bc1ee071b808990f649d8224ec199ac457a37010f6d986822f276c95f1b173118a88aa1a9d1528a982276653062f017ed3c609321833b8e8979fb3b1331132857ca4991537b8fd57cec7b88557996021dce10fe4365f3b0ff8db640d6f7115609fedf114a87ba146c911429b42158e579ecfb3d0c19e891cfd092668ea52c74bc81a1d4e10a4367b1b6c81ccfa14a7d42aa48b84762e858d9030a51034d86a3b1760c9d6211eacc752321b2f23a94a1b1b11a7086d10a7d2a27154c45eef5)))))
(br 129
(br 69
(k 8 5 13 0x7fc955a44d218e9442a55a475eaf723a3a4fa2a4416be3d5c26b56856d2c608a596d5a3fdd36b1d2938f53a5fa3a48bbf47ea1cb71b0817a87aa4ead288fa7b53ca420b1f1fb17749051fe8bba54e0591d2699894c4d67e2663a650ca4c847dfa6524a349c331519441fa9899547175c8f704f7e9ecfa46cfd1de4c60b252631d0fd47d47170988dae18291b8e87b23b331c27eca6762627ea8e2e5b56a748690d908f522ead518389dead1ee3e93f2566b3881fd4731418f777bd44d9de4fe0b0d8d836853d1ca9388ef3ec362228c14b3790c444d8fb0513617451ab552485053ecec3d54b1792b643d94b0f73b5195b106a33be360caa91478da5c4d89d2cb04898873dcfdfa10a10ea760bf4928fd17cca305757a8655ca8e2f01)
(br 77
(k 8 5 13 0xe94341d283c8d3386ac44295ad91312371d91c043a63e45e521829521ae95893f46c98bfdb23044c6371780df415a654388ba9452b0415ac1828b6cfdd323309234866615a74c8c9183ec8cf69aa549194846cbb290ff8da52a511d4ab042e8ca12a512220fce67d949ed6213160a7f4b05b43a4258852a63532637d8dc5c3a51a23a1c61ac1528953a58f238092920f3f1621f4a582c6c2a55a2a4fa4a52a5890d0f67d82c8db32511d4a852907b6ba51d948ad12388852c164a3d91183cfc2dead3583ec750d14a24ead948b4ff1b6c88d9d3250b696cd68d14b608294d6c174a370d26a5791a16ce97e88d0caf50b63fbf637170af09524aae58b042dbf454c6e962622969f1b90c76033b)
(br 81
(br 78
(k 7 5 11 0x2e4ad12b70a542566a70c145c82cb0602fd22644c36a2f318e891c351a21a56b050720e56ca460a2f017e97c4a4ee4a55a2c246c4c52e269acc489c5c8dc063a17241c8c919d2a5133296468d868ad4348bc1c5250756ca44cd8283c05fb3b1294a8ff4a4f64cc6552845e0e59468770ca7f15ac141dfb25)
(k 8 5 13 0x13b89c742b63a254830b68d2f883b847aaa5359d85492a56cecff2910521b1d938f511d3dab5c24366a11d5ca1b1b21ae9ac90d13b8eae45250aad289843d89dca50d8383d85907f98bfd1af50f70d1ea1c2f58e8959595564e7186acc86a542f85f8e8859292910a38c75c21ee4ead8db641941b6372752843832d1c88bde770d54ac44ec529d21836d35c951a1329dc9c3b95e077584d73b60cd61a11b1ae4a8d8b812af7b0ced27252919275784ad852760c944b8a58b94f44e7629e91d04aa8f7b0cee4f1b8e94729e57cec9a8b2c115e7f0af35c5dfb01))
(k 8 5 11 0x3fc7eb848e9448b98230666610fd12a5b9587e8f6e97aca48e9fe15b1d0878e944be24f0d0838d9fe27ead3d4a090d88de4bf1d3091b2631d15a938a494793c6cbef594bdc49cf62b4b61c34b4167e43486c45ee0fb2512970925252f793bd44ae4a3bc997ac7420b273d8a39cd330d1318e93b7787b93ab636d907b2fa36484772367f3d67612b273a441ce93f9073d4d73b0ee839d32591816e4a0a5cfcb6fd9dc1c1d25b7ec6e2f01))))
(br 89
(br 141
(br 108
(k 7 5 9 0x12322e7aa0a7f12b829538fc9c9e895087389174ac955a0b32512a829c44a9ccfae109910e4cc7602254ad86bbc4c91d5692938882c1c8e929a8bd5064ac86a822970595c9c8e92b7ab842551d86cd68e2532710a569eaef4d646f7)
(k 8 5 11 0x3844c6927a8329a47ab844aa0a5b9dc5c5c8e14aa0a12a5b44420d465452af58bbfc8ea0e20b07578a31de95415ea45d0512760bd48211a2953d42ba4214b28fa54a8c14b60554c93d40882c1c7e9ecfaaf20a7e9def535c04254b612aef7a8889c44352ac11fa3f44a9d351888c113d2052a7e9edeaff3fa9ca6a5222aaf12af58e923252f541692435110fa4aea27f2524363a4ae0b53095429ea0bef594c8e4e132349eb3d1114bc748883e8fe85405eb237793d4548283dcf6231d1827783dca44a55b47a4bd5c2444e92230d21a223559ea0e4141f67b114b8e94355e4150b530c257c8e6af7))
(k 8 5 12 0xa5842ab44d859214fe10b05149f44287f8ba541765245d2a21a2bcfb3f829c5b3071374363a2530782860c5443494d2eaf1d22a22ae183c168e3a5fef7121ab84a9d25b0abc05831529ea2444a509dc35829392e57dadde0af829f45793394d749495f3d242998af529ac5447f938519fc3dc1480c9d5ed9838ef1ec4a5358aba455d824d5465290107ee941e9641ce995d9c8a83bc0480c56ae08730a15d20ef492949e87da49ee2283d45ef2310280a2240456ba5078a9118688fa04950f7111493a64670c543be230d1073b883c5dfb013589e87b88bdd4f13))
(k 8 5 14 0x57a762b53b4e89ea43296c82b55e9d1c2d90835792b6cd4cb18b14b8a54a6a623d0d9d94501828f526a152b186a949aca6462c4d90b14547ab854a14ad9548f52a69e7f04d496a54acfeaf8b80fed998dcc7e9ea24b3ba3a661b4aa8a51258abf4873b3fa0c929257091f7ec847e9621fd316ccadfe3fc70ca45c9531d0a91377ab865f151fe9b94793c140e459428d9568ad2631d70c849184eb844ec88cf5c3152231d4acd49d9075291d3651e454d91fd2a3653b054a0d634d28e294f7051623d4ad3dc464f0d7b8424eea91078bbf457a424ece1425218a8a911b1186891cac3855a90c7449e230d30bdc2c90d0ee83c5d722bc8ec842b63f171c89da2e57c348f4690512a485173bcedc29d08dc748b91e46cb30d54ac626a3)))))
(br 127
(br 89
(br 123
(k 8 5 13 0x14c94cac98891cc55a890fae109115a9512a32d5a81236888812a29565d4cae48531146575973d34901111a191126e40e574351ab48da2265cf4f67f1822b6462a494d0d968dc5491a3608ecb9591122265cfc65cac80a2240d975f46840e6280c6c4c69a206524acc6cb22221e6365a9d531d0a1c7d1d8191d45854c0d960f74314d709291ee87318d842b2ce113d08554d3636574a9d453d4a8468f70f6592329b1b5394d21f4344cc48f88fa363729097a683f92f1b54c7656f5)
(br 83
(k 8 5 12 0x51c440d283b590f0320a22440a1c4a91f82d0d821eaa91033d516811294a91f7a838a072584a35472b10e47e4a222445438ea543bdea40cf53e911223438e8f57ea1d823f51111a4a5faf5748a93f47a98c207431eafd409010daf554a1c2d883458e91b48b43887bd45b31a35471b12a27b4312b9ebf6363a49fc4c828aea564a0d29511ab913f43e363f516899ecae22234fd27b231114a8de2229513d3f9fb1b8fcadea24b053849c939acbf48ea2670851bd444ba5fb29819ec2a2959e8b610e389fcde4749ebf64214d8da13411fa46ca437c861e0fd32c9428e4a494b9c76863d49bba5fb298193d22c10e7a24b61af91d2867b27a8d94a543f5125342cca51ae92429e9594f4aca7b4384a1e7ecb)
(k 8 5 13 0x4fc84c9428e7628c957ab0412e6d5c88d11a88b84834aa0a12a568ad92a351112a28c518ad4aa36b2f58bc6c2e53d3d884a550e2633f48e42cb1821f48e87151a1d36255574844d9eb3f3d892c841df3b9ea142558221d0520a2350e5c48777cf50a2351d2ea20ea2a951bd636204a365c046593345865d4440cde77a2e2628c3fa2c265df1b7a89ca0426f534589d8fab93dc8421c90cee364a42531b28d95173d7e8fd253432522e553574fd9ec6e0a48427af511a43a5e3621d973f09b196af88d948cb57e7a95197134167f431821514abd4a1a773141637178a9053a47aa2a59e3ac10f647d1b1308d87946cb22a4a438c5498bd6ba1464a60af5146cb8e8994cc414b751132265eaef9ec6e0289)))
(br 101
(br 129
(k 8 5 11 0xf504ac7d83250f7958f59491d252f7056c7e4a8d608449448d23ad91eaf798d0c8d836bd446c8dd0dead998aa452d82102878fbf448cae3a8894686124a953d943236f51232c8870a2c14a953255883d913314145890e0fa8b4487f3dbd5b23a44ecc44e84ea54a998c744a512fd0a99489cc8c279ed3b258fa6c4392127248e4a4960b1f26e21ca52a11a94cc428e5698a52f524648e53255491f23e13a8994ba494cc412b29aa88710f2998c740f73794c96863a492b04518a3928f50f68974ca5faa7)
(br 119
(k 6 5 9 0x23ad921c2567a1fc2c4b20cf3d4752a89a995b13d7a8ad9f9fe462b60ea4b3fc8c13a672b898a3a7ac8cff01083a184c5067f7ab651f1b)
(k 8 5 15 0x1433648a88d10723589fcf72469b0864a52a8989539a9c455b25391d11622d1a4aa9e26094d0e631513d53c75ee6314314318ceed92be504f7a1cf61e159a1cf63646e5208d4493fafcf443ac6224e5294c487c8c29d5a4e431a52ad449b2710aeadb2909d4485d91cf61e8da6e0a28c3da6c9191a48d1b4dac49493d46e0a43d1aa79294313a6d23f2313d44d4f3f053cfe7a2aa89948894c444e7eb105144ca6a31b1133ebde3a1175f0da951298d94d4a5ea23b0991a8c8791ba691b9484c6271b2461fe36a38eb6443c51c1e4a28c8ec8deab10a30991b5470f9884fd5b3d0a7479466d8ebdd532b23a5184f51591c3eda4c4808df1d45516226a703ecf46f8d9299fa245188914ead89c55fa1330109fd7e7a1469980c8c5694e44c996ca03312021ee539171337c5446c69519155393b58c9453bf55321)))
(br 81
(br 129
(k 8 5 13 0x47c9cae48f8a59484eca536e9050cea8b2868f9437b9ed5a4a49b3853b311ee2a47b98445a263e25d1f266948a5a069b43aa9721124a52ac12a43051b9488d26c4dca53a2968b236a96cd0e631d11f23e0f69529e36f722445d1615a9529a52aa636d99884592a9b14aa909b609621313885d41a2db3438e8a2ba44de9a708568a5a2e7f2eb6438a26868b12e4a94d70c6e52f5022d031d608b909ba9642e94e81dccaa529a9bbd6524a4a39298d845ce53aa52661de52c18fbf4848952058211ac1588468774db0490a953a50c1651ab10593b8815689b4aa76523044dd828b1062528d4bc6c4ddfa12ec1a19ec2a51ab111a305fa14a5748c1a52a7b4da763f25)
(k 8 5 13 0x97a22a71321c26d9889938494c1e7b1b1b24a43867a94c1e370511b26dea4ec943052946cf77aa3f1d23e47c46cbed9569fa29c8898c4b9076c838a1c949b423b2931a5d4f1b7a84bbd425d078dac64aa923a4462a8d89d444928f736662ad7091f15a5283199d13330895c84197292c7d4b1b7e91d0514e9ed1b22a29e4ae14a91d0f72371d3692529d024c4b0bf447d4f253aab497a4a1b31b8ec05532114e234b920b0143831a2c9cb6445888b054e1033b4ebf6664ed1d22a94bd42c4fe14e58c96224c4a88b1a1c95eb0f7d81fd1b152c458858c944a88d41cc62a6920a8ac442b662828a908129ea932c063ad91fa5890f143808950838ea9aa96ccc4ae36447552b19988d11aa908d2c62b250a186d54a0e3a22445a0d1b011b28e915544929b36146a54fe29b2b29a0daa90fbbba04a6a36a33153bd63717))
(br 77
(br 129
(k 8 5 11 0x12b50c8f9110eec1a1a5652e91574e9432869594cc41131f09d9ed5a47c4ac6d0ed99887b22e50d16e91628b88770c6e52f509d36656555058f8d9414b11298d962a92868f91b94a55ea152d92862a5216c84a686954eab423e94a9c2ca752ac198c7474890ba53a22e95ba6522a49092960ab494a72e98fbf450dd215b2114a7eba63e0fae9222951d2919491f4a45689774964568a52b4a09ee3f210949bd820b26f568912424c52982c7cf6954e813a3dca4b20f7294aba44689f9f4b20a3294ab056325)
(k 7 5 10 0x2228ebbc4e92558964364a727a691178a86353c750e20e7d58aa44f6222b5078a90710b012022c6762b4c714e8b88cce4b210589fc63cce76304998f6b18888d4f446cc192ac456656d908d44846d460e2c62e22e838dca5ea484692c429d5a1ea5dae923909ec5391129e2e8d8a9233048914e21e8da9cc645652f51218ac463a95))
(k 8 5 12 0x5728294bf438a272510ed91ea25211a698fdadd23048e9c25129a304ad829ee4952947dd3433186910f60a047ea4a2b503434394c0fe7bba50623446ab492bf4f74b9294a8951de7ea52e92b94b43c6c4a894ba4a2a62ad1b24097271828e944c89c7e4a44453662ad23ef570892c1474ca494a42877e9ec46d177a83d62aa98891511a4ae67251213dcf41c2953d9a48887b2355ad90e13d88b92b99ab50ef54581fd5a50c3da542b456cf687158882b6867f0f6a77aa2d8efb)))))
(br 139
(br 81
(br 67
(br 143
(k 7 5 10 0x24b4191d2c549fa234a9a585395a1fac127d2d17131ea7e95224a9d2a42764a9196654d2d361537e8a52ce3a6514ef510a3649d8eab459d2d17030ad08d33cee0e206ad8e8ad2764a103512a2d9102b17a8b3204748ce63275faeb)
(k 8 5 13 0x1f63ac7a94efd1d6429ea1f653bd475b663a711b2e140826bd4369eaa70ce5bc7d99e36d954a3c338d98d9113d4928837ac5446b65d62227a845bd62a6cbac7ea227a8448b17abae2a44e0243b791b538205fa549171399cbc888e918244bd62a1fafb0898dbd6021317ac048889d8abac4e91226e0303111137157583d5fb018d90ede40c1d5034dac43f4ad23a9aa6e069d1369589b1369d81911162f58da266649446d664d0814e89d1fb014a517031524548f19502117031fb1bb7bd54f0f2024a48ec56561630d2028517274c447e90d5887ea9e02f50d91fa811d49daa69f078d9332050926e52c9bbf6021674b1013693659cdedf1b080c74ca2530f2f84753a6526d4a3d41025d7a95ad91eb0159a2e062b4890fd878ad225018184eea210ca92768ba5a37157ac743293644ac5f67f))
(br 143
(k 6 5 9 0xb11524e63a08945c75fb331fa4d939849352949aa4a26d4a1fc56ba482929a9a3afd44d6d170315a7a89cbf44a8eea0ba51222562eb)
(k 8 5 13 0x4952b1559385f255ea3d47aa54ad46bec53c3bc9cfe9087d8fd40a3dd63f4a69fa3ae821faa1bd63a431d623a43a89827787a241fa89ab65221e8915f29818af0fd8d8697d90c455298dc25ea21e89116a9226066ad40abc608fd94c0cea1fc2cc897aa070f1663d4da44c878e24dc0c84bd4d72909b445f71546a9c10f46d4a22582fd81925136af04da960640c66fda09613d4237037d9fc81d3c89abe3a29c53abc818b357859a1452c0dd29b11d8da248d85f26c891fa24b318da9e06f546c049a8892b63656ca5455f61f703af88d20aeb14afb11a7d87dce5d75f4788d49c46bad5ed90be1f6a51ea4748ebd50aa90eb7a91b3ac82814788d4d846bd47aa3a3d6370322646dea0fefb3bc3512b1)))
(br 89
(br 67
(k 8 5 12 0x26c2ecac4ec8d8dc1c1fcf58d9d63ac4dd0e1e1ea672070727663a069b0339031d7e915838fd89bae3e890c74d8e941e8220e7f4688b898fd4ec4d9d22769b44d0c52cfd2128d3fc1e061fc46a6c2b274cfdfb033d6370110f40d122831111640637037e8694ac9a9fa4162215999bbcfd7ac6d82a712a2963a0eb33bbd4127e7a8f543444d06371d4c8eb0eb339bc296367f8388dbbd1f132455120ff072bd044287f3887599c81d0c4c6831b4cc755ad9)
(k 8 5 13 0x13315f131056cbac2247f2d93647c1eb054c92ad97599c404fe899360fe4ac544ab66574311d26caf3d60211495082bad06996c895112e91822254a46c3d4f1b23e6c8af0d6305123052b0308ac1512eb8e8a720275ba41fa5b44c4d1a3a52b29c8191d4588e9fb03b08a50b6af89a244d9124254e16ca7898fe86364ad0b63651f45a247e9d244e3e11d92a65b2eb3382ea5490a0a30446bae2a891fa21457bf44d5fa92a3607010569eb414c8e11fd2ad98383d4a7cedd28d1ea53e9644452aa298cedd282a2413b8aba51a7a90554d3640caf3d4a985b46a6cd640ca0abc2946a8296d130120616d1a3d43f87f2db052aa715a4063a24f1d29c8ea660a2649593145682ad4ab66366f))
(br 77
(k 8 5 11 0x11f1523b0108d4494e950e61cd1eb1058c96220ff1b2c5ea10afd21f3b8088f11a2c4958dc8c838aa1c9195e414fd4588d4a89512b0710e3bc77a5e8374bf63e266691bcaf04392ac1077cbdfae941a471f4e94d23ce91333eaa42571d7a8ef47c46bd5d29558bac4050e428874c87f27eb10b69d13a266028b7488e9bc87a1c49cde9d2522d90e0b66f4aac5820fd74982a709d748993052a6f1822030f4aa1d121524489911295162a9439fcaf182236622a54a235ea0c6a51528714a8d7e8952a4af0a94c895609be3b018d8e90fa46c0460ac458aa49da4a9508f95b252c49e1fcb1548b14ec588b19489d23603254aa1e0f03)
(k 8 5 10 0xe911d4483e91ae90a0bf5d31b52c048288974880abc74a030f60899c3d5a1948790f32b0487ab50e234af15ec10b66cab4405fa3d4e23f55a1b436ab4fe878da9c809621b28f2263bc8eac5828912760bd54e40c8f1eac7438ef23c479033655b212543f91e23e26c71ea364a1c555a2b50163a1d16fb1131d31545839bd4445097aaa4106f546a1c26f337a98d6208f89b64488e92275146840a75fa11f77bd4d931a0d5eeb))))
(br 145
(br 61
(br 89
(br 123
(k 8 5 12 0x1331d20a3d5224ccf450c70d25eb111ea3d67ae9121429494691128705094ba6d73f4a9431c267226614cab42960214b3f74888b867a5684a9a45293f47c1263f074a9b45291115d4f6a7074a9f4256922d6e12667ead8292b26280d5d1b09fa567b118ed44a695a2260a47495a8ca511146e0a8ea541c52a45417546f5a68204baa30f52250e952467a2555b433f93d0fb2b15e448a49b4ff072631b9a9353d51b0f)
(br 135
(k 8 5 12 0x51a34435377909b57d7c5789b3395d80833973013584d99c888675187182abca18b99e90d27f1d0671644f4dcf52ac78fa241258fcd4c62bc57c7ce2495275288f99c23f3586954359c52a086c6d2a6720a88867252afafd6c3383ec155f1f4db6451907a594327eb98290d3a457a444d8c1bd8af48de4276e9a4a3f1129624b4b338710ba6560a1ca595128cce26c5c8f539c440f5472557832d2c524baa31ea8ea55835f8a91109a850e2ad24aa51ea434aa956c8f526c5ca54448e93052a52d7e027f15e518a39a84a94735949133a4869270aa7a9fe0a3066a4e5112c2608a2cfcc13fcf6ca444f50fecb8ea545794694a36be40d4b1b2426231b1118d91b4a9cc8d91b46a8d0ea7)
(k 7 5 10 0x1ea3a51b291c22a90d8db644c8ee32deb010f51acbe564fe1acaf1d27f80cec9493f11d2acd5b2584e908d584ef3515f8f8579ad1f9fa6e03250c7a58afa88a31438d91b9293d06756c96a27f21aa88435323ea6e4aaf6c893d44a09417a8c782c7c47d364685b9eabe0307086a354629a56d2453949a8c9c8a886c7e762252b53a355f13)))
(br 99
(k 6 5 9 0x43c49652305d2254a2ba5131f12a748c126ae9869258ec040e3434782d9d55e0ad909114a92540e027f15f88a9d36fb202279012c55e0b146abe8e04dc7602890e946ac63eeb)
(br 129
(br 77
(k 8 5 12 0x15ef50e94685743c21a0e0ca43adabcfb252621d36d1d29192a741314ed6e1ed90a794725578a7abeaf35865c3498c94504a392abeb70110d749070304770da4ac44349a9d0e986c061e2c44e89d26b0186ba4ea57c3e89a9ae1ae913f82b6451880a0c9e4047d57ac475a02252b183a764b1f065c96da2db254e82ea740a3b69453b253f96d13b3115b4e94f25879252362764a7f0e124aad4367e494894ec3db221a8ede4ad8e92127dc94ff5f80886ba46cc143f13527886b2c44ba67e224539629721a82a7294a8d822b2659d3054753b0f20a2b652588748bb294ea6a2746c9624a53a9715a7fafc963e95)
(k 8 5 13 0x7f26b2506d5c91b1f10d4a8952353ad9051e1a7774a430104a892a553ad926b010ad4249d13b254a89d12a7bba6b35f3f82961b012622964a4948d80a761e21c7b97c7486929444a35824e44ac9444a353b358fa8c86828d6325809ee3dc2e512a33887d3d47aca456546f716283c064e13acb3dd1a2b49d708ad0fb25092cd5471f0cb31a3e49dea2364ab10ad56546f7146838fb28e4b0140abc1d45667efb12a564e9256c28d658694943061e6d13a44a5295518ad43c588be28e1e81051c3e0a959387a90f4aa8dc2a7))
(k 8 5 13 0x13a2740bb3d5889d8a9fe1e5390f086d914e8d071879fd2ecb0888659e9fe1e7d8acabf3d0ba2ba7413a5d8a9098ec7c2186ca2b511b33fc19351b3518f93dd69b22253e2a10953b86263644697c84c7dd63049d13a53c4e1e11d70bedeea308dc3c888f74adf67f12f2f9294561ee1518970c622b2b11d8898cff0f6589f9fc4a44be5715475970f4dc841dd5e0c7571b222431a9d5f130d9a992baca5431a0e2028ad5d1b7dcd443ea6112692bd1b318a7a1e631b3534a90f3ec6c909182fb809c4ef275184ac7789abd0f27a2c4ee52e0e404318cb3d04898cd67722a27a7f539634ba561f350809fc9e0af5398d622bcb13ed5b3b83fcec53c3d2b27658d9475052beb10d9adc1c22a809aec649c809ad46fb06c93d9a98c8fcfc9727a7f6583f83fc3e7a0ff0f8fb2e0e4fc5193c9fa4a7f7da55370d))))
(br 101
(k 8 5 11 0x28e2763eeb12e3ee772112e25c770ee9baf87f0999c65ea309799a3f079ac342354611aa31b24051a4cc99a3729929fe0eb314e2c63e25210558d863e95928970da5990d4e9fca289d8e89592c7c3a44b8ff254aa6ebe4042564a9d2022053a3ad3c1b5333a8a709126d4e4f29e4d9fe4b3f10d2888d56486ba67e584369d58228c5cc14369d53b1f9ac0c998c11034ac7d3623a2152ad9047cc65192a6c4cd622033f23e6321536eb278d90b1288952ccd62046d2ce670d1370120a1b53a24b1f20a954dbacce1b29526cfe06cc96069d2422752a4893423b1f2b24753ad981834a6c13359b0c7c4c8e2d9868813d45666a4dc34174fe8fa5f1d80cfd2eef)
(br 89
(k 8 5 14 0x56a0e406130f23a1ea9921f077b99c818a9468f529d821c4691ea56a3446a960e7f115809b2404510ad2eaa48395487a0ec1182818c1778609fe0e971b2a5915243338e99cd73b23e7b8c13dc2971f1831587a063a5ee8d2067bc76ae3049715787bde0e051bd61ea703a50a41dea8d87bdc972b0f58e8712a4d20a34161f11129879293be76c127a43e0a60aa3070cf15448474e2ad0ad3f9544ce1a4ce0e20e8ecce1e676c85194b8fa34638f5609d2ef24a25d1a42547031254d68243e7a28d0f46c1e029b141a4a1a819293867e3d44a9412527399b6454905a49319abdc608e651a9e1e1833d27a609fc92a1a2667a40e8253b64475b24750a0ff0d748c11827f53c045066e262a57abdddf1b)
(br 81
(k 8 5 11 0x7abec56a3a9d17309204276020b184ccd0136d3c5389b99a024945387792ca5014ec3c474849014ec953620ec12025c8eb92a766b1f04ec941a53b6d4d90f1d3011831f11b304ca3ec60a24fe404449a47db64e2812663063e07197ccdf6779ac3426d0a4f5039289dcd61a3ac22a5f539a4539b4538a73688f42935ea36429dea6d07f1f640e36a71b25d9291b4adeb1d1337d88f9450720e6d8492f22b358dc34e20e246bec25efb3385f8db64445038490323b218da9c44e3a476064bc36a2a94bd51d95bdd5aa9)
(k 8 5 13 0x4744aac43288d435eaa71de11d80a14525631147889182749133b41bac8393f41cef4a83bdb2474fea91de444fe958d84755a7f4058e24b0124a364214cf1f888a4c6ce9808c413a8e90e0236474c045b08521aa24f979dc9e91d44512c730613c8e90c42d0d2f8f91f6388ec9421c3d050e98f91f1967b1113f8e88eac4d988a0b2f0b674c6dde9502b64a9ec4429c3db21ac35a6427e6cc963a27f1b9ea1602a97589d24a3a676950e94fc58c952a1a41a4b192c25527f43c4148288d4ac3d8243c2c61f050c695949182b128c35d216c60a9675a54a5aa4749058e8c158944296966ca164b1f24a4946953d522b43895a4a9fc256ba7a93f254c12661a2663b0177c6c04ed261a2c64a4f8f884ccc4cc042cb25a5c7c8f95f2dab192ca52a43c2c6127f54c1e069b)))))
(br 151
(br 61
(k 8 5 13 0x1350718ad0e0b0f05f53beca3bac29d97131724254e234d94c88f8d2a73dc7da6c7ba663a50c87a369b8289d41c4254e87c4c7b9091b31b476262f70a8c4a5c23dca714387a6d9656ca3404406631d7d87ea62e11eecb202262a7053ab61f2570846d5f017ebed172123a22ce225c8b938fd878af27b0f15eb1a0d9615f5f1328326a2bcf5458611829ac044ee029b3ba8c6c91b4a8fd4191b1b27b9dc46e6a8b51c45f621e2c67ecb21ea308b578b13667f1104bd4c8b27aa76589f946d988c9c10ea745bf6270d1622e4b18889b11747399111fa9ac7c21cb18ed0d06c7)
(k 8 5 12 0x29c1c5eb2b5489bc542e5c29b97d160b129e56a92024e8f553a2e1e2b41d55a3646cab46cc455229dfb0d89a8c1b486bd51e1dead458d925454c3c4348ebbe668b4d8b91c3311ea8e9574ad4a364f783aa40a97bcc5ea1ef0788c3546fb2269087d26629cb19f9f628def1d26c9988b1de221dc17d468b388f74ce0e0ee8f20f117dcd61a4cc8b0c11b49ef723e0f59d86da18f58291b8ea0dee26a9d0da2248b9fc0484829bdc9d26b3f8093e669777b2c15ce64d84fe4ad923e9f93f6c9631d2021a656a35493313c732128284ea6b1d80a5c548a913c8647d3341a6dde20cc10834dbf489c545490547d06b10fd428778fc058eeb))
(br 142
(br 81
(k 7 5 12 0x226588a913afb86a3c26e4286886ac426e1a9d99c3c588b92b43887156aa4406630d7d94f21b5f29f0110152e9f1b04d662655c95a40865224ad36a76067f2264f47ecadd71f10d468b7a03031968dc366a0fe710e2237373fab552f7)
(k 8 5 13 0x435ea0ad8a9fd16fb22a08f41bd4c158bac8787f1114ac3c7e912ef9983052a9d03dc941fcf76d4a95287ca438846e7f25549ded929e2362a5fa7f4fe962d34f0fd3f9df1b90c06069b1ee898fb262f72024da2e4223e9fa5cfb04fe66979abde1a50c8d88fa5dd6112b09418da5dee83075a74225ea814b83699cb3bac4fe1a5848fa06029741ccddecb13f43c19d8e32d2f1313587a96eb1217e921878fd43d1b75c5512152eb1df1b0ee27e9744c4c9f91b7791227efd3fc0e0226c6524a22c1ed170386c443d516415134bb2c9a90f2826b0ca8b77877bd480c85355287d4f44cbd55243c48682ef4dc6c46c4b91b54c4e1a2730d44421a513e8a92e95146cda264cb3d8782a6273f09fa5e271181ab5b2b3))
(br 130
(k 8 5 11 0x77a0d1365a5c3e9962e62a4343fcf5b2236cb454878e2d94aacc6ca0610ab3454fe27f0746c8db2e3e9b07f5987a91b44a0e7f6c90f10f869c4204e232d127f7b90d0716c813cdacb44ace3ea319623c7f26d2a1537bb2c65a6e1a63804d8fbf4ce890a38384da231f87b644aa0240572456564ac389731b839fd661127f0894aa6c869121fdea09d4a9fd36d90449fd46f7819ec95886bdcef658529dc36a2440cda7f5183be3ecb07f94c0d36b1)
(k 8 5 13 0xcb26c2367b1de83d4e6a3f4a0c6d1a282ef908ef0f6fd89acc1828da830f19644cf667282eb59a8c23536266a8a6c41bad8e27f071d699c3c7e921a19d741598549970729228d1afb3fc541f7219e8ef1a45986b0ad459fe067b92841d3625c6b4ab2c83a8c7da0640e6a7b1078fa361ad90f5469130ff434588313586a2c07a91d2a6941bbc8f658569fca93d49aa0f0d51bdc235ea09546bd5d62667599d961fc3fbec0ff293d87d60860cce1b034d886c0c34aa546b1)))))))))
(br 112
(br 93
(br 61
(br 129
(k 8 5 14 0x20a584396831f438a13e93d252e54254627b2b256e58891f44c15b418fae4206124c8a32c542106b35ccf415b415ca62132ad04a58a842b50eb99eb94264de2644c9bcbe21c2b68b7b9bc276f74e843d654d56e5297388a78979c94d28e7a7d41bd6361615ccd4485722e6b222c40a76a73108109a8bacce42b54615743c85eb291135982fa644ca053a1428311ab90b9aca6456942818d95308729d2f4f0b98f85cc86275f45cf5faff27a3fdca8493d485051ca8d20a389094153d469f55a4c47a8a6bd5197fbdc4fe3229aff1633f7aca4588474faf53769e0be11e6b58bd67f3d8d894cac51945475ef190a7a7e7d8e88dd3dbb3d88c8c9084c9bc27a06860ea4f1728b1163753b397e8a3236a123e2b686486371d028e62832635b8dbd5b228519041d0d1e50c8da95faf514e476262269143ab65317)
(br 137
(br 114
(k 7 5 11 0x9d7fcf5728ca6413d5455b3f91891c265e2e45cab42355af79d9dc1257fcf57212e71102206128d2655b1f01bc58c6c58dbe7b598483ece4772b4929258fc2423e4af7919312633911f9cc262e56495de53113f27f579ece456963257fa84524d22fc4bd3f84a3495a64e248e322ab09109929238ca044bcbea8a655a4648e85f1c55156a654311)
(k 8 5 13 0x15a8e91d08f9e93d92bdca5bf6764f42664af788aac2fd3217e991317eae407d27ae64a698f81f5733d07d5cc96226cbfc988ad90a7e8e850a6417f3f5c9431123e508875f91f3fe62ad828a17e89d295ba2a647ec7394fc3654a0fabf509254c44cd455b054741de4afd37503170f727a50c40c955b1f23e2f8f727b5f338b91ee3deba25751a6c951d13250cf62209921ea22667b05087a8884c46a72556cfe4617e17e999291f06cafebb3f88826a649d142445335156c149b96f3f97e2e4a891d50cdc908ada5cec2d85bac84e8ff6f9dce63efd8b82e64b3d2722644ccf44cab6431f08dcad722369fcf60a173214ec5683e9b6c33f92c444c8fd27a9940a85feb3))
(br 145
(k 8 5 11 0x4f49eb941433d72cbc50a331b11f598a172ab4328e51633b5093d1ca41566ad8fc9447d3a27b3f9288727a4967f798d851ca49284e9753f9ec6dcaf51ba416629288fa645c9ba3744bae4ef1163c3c988c6132a1132ad8284b932ad0c206fa69c652f511fa2a7e51506147450349dcdf5da1c66221198fa644963311638f514992a12ad0870e299b0a1214a911615455a31e7a992fc448489ec14a494984c955a3d4509331d05f4c89940ab45394211b3f4ccf6231f13d7a895bd4ad92bfd66f7)
(br 141
(k 8 5 12 0xd911f5ca322b4d9928ab7a9bb53286f72222b49723e4c9cea6ff0870bad9a19314adfe15b43318478a3a48a56cc942b4ee28d43313744ed42146a198bfd03170ee525422ac576332f888a127ef509720d724e5eb1f0b9a987aca5473129a50531a992951c94989318f87d106997a8a32c45188358d85433d7fb944ac469745c9ea870fa1948fbd50e8308db085cc148d2e9bc2a735123292224f5ea997b891123191114654a87276a0a7a4966a99abafdfeb3)
(k 8 5 11 0x544534dd90a2c63850cbdba731ba173118a8569752f6c8a8cbc88951979cd8e1722e488b65164ec562f432124ea8c5588f8ad1bb3b87d0ca397bdc163257a850cf62246490c469a1f4a15344f46ccc532bf1b2364bf8ba043de6e2857ee51119c911a89b214f1f4666273a98714c4495427a8a69c4a6d4622e55189ea84adbd4729eaa323e4162efd27a1ef1945deb252a2284f54143d653212be206133db19215445c9333d9fc4566ff)))))
(br 85
(br 86
(k 7 5 10 0x3743f662505bb1f1ba245292c86d0e228f1d4ba7532f509d389dc7a888c3e3a1144b92f2271d9897532d911382846c4d023fdea2343de4a236269988b944153a175163b8d944419a3b13478d913a18c88a8cef1b2b20fa6d8891d08b82a348fa4a713b9256cc4d2e13a711112ba444253a25e9d3b90988a05baef)
(br 71
(k 8 5 12 0x46c87a0a6d08197a561f4811bb478da8c494e5468fa234db13152162a951c8c4561e1f41b5730f5186e8f792bbc11a6d5c9470b1a3c94fd6eaa6273b08acadde11b4d27f1d8c83bc248a923bfaa49f89f9863a72c64fa1f44f63a2362aef0ba8e82e85d9ecbc28c74da4ad1aa95c81dc8ca063a1dc9107784a065eef6ec4444e5e8e889a57153bd1a4745365e46d1a8ebbce2d908ea2c7fb945888d888b111aa37fbbe363bd311523be2aa39591108795e4b2b2227fb9646f5)
(k 7 5 11 0x928ff34bd41dcdab905f879151093bc96221ff2505f879ff2b7a9f43fdea8d12b3ec89a76b9978b92468884b9a5ea7d7fb941fe16cda7a9f52e23646e2a7d0dd40a74eeef01f5fef5374d210e7d5c92b23f1309892e697abfce225f0f0e2374d3136388887d1ba8acac4ecfa11134cee431f8987aa0c22c90bd62a7d7f99d52fd0ff2a47fbbc8e9cb231de38a95ea3947b85f26a2d7299)))
(br 67
(br 145
(br 86
(k 7 5 13 0x244711ba771114c91f848f51297a8fc23b2535c7dee0de94bd5feb312f7b86d8789b0665f1eeb345e222363e25e2fc3db20918dc3d1f6e85cb646ccc63a4948d24246c3c7f94346e1ed922247c1264ab346ca5eaa92264a4f788828ca47d0ba991fe28c72717a8958a928a34a5d044167a44ea21ee6b92cbe3ee52327a84eb764247e0a4745c8b9a7c6e6303)
(k 8 5 14 0x1f6e50b154b749891a3b84f5ba612526d4d8b9136dd54c0c4a4da7287d0fb1d098934a28d54bd4588b907d58b755214b3e88d11a6d35aa5eb251196e8e50da8d4d8b0bd49e9258aae5531111e6c83965e4f2230f3b8b30d2e58c859c7445e2a40e3a8124a45e0645ceee5388b30e209d98bfcd2e50e52929bc6cfaa97a90311b7a8819dd02a96e82a6128888dd3c849dcf71533d81b74a21ca394e3191624447f97d0f06d43e729d34952394a538bd429f038c87aa071b54b76422a4416c317152d923a4f66a3dc4ecf5bb0308dd3e0625edd7b8dd40e1e775ca8c8188e97c3dd368f8b36cc94e213ae52a44653d11e2fcde3627a6d2beb3262a9929ac4c63a2965f9e89eaa49eacc9a38c85ea1bc8bb1c8e8659292524b7127b356393d0be92cbdcb1f40d7299))
(br 151
(k 8 5 15 0x72936991467293f26232b963a28ca51ca0fb8bca44da64da8ec44293137ec7c8782fe7e6d8bb664a710ee8a889c551e12b549178ac4445df6d95191511125dcaa38c9f4518998c789a95fa2a43e98c6395313089a5d1671092998e58982fcad13226c798889cc49a998f8fb12536c4c3e9f6a36c9131b3253f409b350e2c74ccfc92a3628e571588ae48987d98c2a4ea9ed8410f2bc95529b888888b954df7256c90f1728d91789c7c28efb92b648f8a38d819aa6265f988fb222e54bab48794613187aa63628df645c42626ad8f8a7252ad0a589b1e22dd)
(br 127
(br 86
(k 7 5 9 0x92c6d37332964f53344cce40c90a4af536637532268d8f51b6061c4f50b98d91394c0dca9711a3944ea642891aa97a9212a5b2394a91ca8d81cc4a29331ce82152e54689097f252522fc4c2892baa8711528d92936221bc729c428ce2244a9898cc549293f4e28d818485526d242959530de8d8dc95eab3)
(k 8 5 13 0x10638bd44ae7ab90b327a81b957217eb327a4e9310a917e62b326a0c534da717ac6c46841cf5724c63e4f4bf1cc989ca83083549cb332561b42b91f419348d8dacdeb251b222f1b419118987acc6068f0b2d3459a364a157598e52a51b253e915044e4a6db2acc1f636d91ca2cd319ac0d7212f1b0719493240c1f67b1b4b8389066998b948a892cc48f2062631b90a0cda44525243153eaa499843959251394f6a6838dacdeaa31532364a54c59cf426f5359cac2762a46935044d32c72a4d331a9c7c4684bcf53522ed254c9a99663035c82cc9a9914e2958e265664528215cb34c825e368b34c840fb3345841821a0e626927a15cb0c951a7d8daa5eafd))
(k 8 5 14 0x7aaa5130a9818a9898cc44d52364f540e373113b1523e1f6bf6c9118c91140d72485111f6a1c95ea3d432c4c819337ac6e620c68195c7aa754a24b112370359a64888d98e8a543e4a444d92cd15167193e8b324a59a2a411254c515879dd723947da9459915479214c61f1b11595a6646c45eaa323e54454a531b038ca607697a88fc0c519dd7254454bd62a2871f151888a98fae48f9297ac0d66fd0a1a6cc647c57a98f544c89c0e3a02ed0dea9b1528f9136c88f2749fd0c5cc6e071d9886f01fd0ea71f1fa4152546c44d923e9b94326ea7c6cdf0359ab41eb298d845ca53644cce0918dd9446e069d2a62434381c7c8883ba750220553295687a8a994bed1304b3a88dc7454d04b119c0d1edd))))
(br 127
(br 70
(k 8 5 13 0x39566a3039acc1a5666351c448bc7c365de4ed1551c640a377c6e32136e5146b31324ac2cd333f899ee1ee4a5ca9b1670951c44899ef1f929c41118d9bd6631c20e7ab39291522292aa5034788dcf44f446d672b88846d2f3d81d7444ccea97eae423dca46c6cbbc4a606e54b88da0a6f2261526f21254c949b1107ec6c26c14df0359ab44b98e264f70fe41a8d66184f70c2b30a3bde068f0b320cb22530338a8cda46c692229924ab10d22c517928698883490612e593897652a37288f4944186f5688347bdc2080ae18cb3618d9fd6623c8336a8d52f5)
(br 88
(k 6 5 7 0x26c18f25509fc1be4683103508a52a5062a49291b77c54faa304cc6cba3e89d1324a64af5728929f5528f)
(br 76
(br 151
(k 6 5 8 0x22c898834bcf44193d2fd16b904bcf5dead106568ad2473d50b941175d6394a22c89a8446cc71f98bf425c90afd1625d063bce527a8cced421c49fcf487ab62244c56c8e3f25)
(k 8 5 14 0x519fc51acc729060fef58da4b2323625cb3ab9030a6970bf41aced64f42746ccf4bb1b919bc9196643cb922cda22c81a5dfa630ce2329ea852e2fc3999c10d5a2852f1b458f51473d09717cbaad3f8f5172445ea20c6d0f52ec6c8f4d0be459ca5f92b28b1f82ab425d16175062cc59a0cc33d061418b356841acdeafd318bf0e66713651d7f1b1238d8e63d49b519fc5f96628cb90ce8b3688322c977e98cd24945f9b44c4ba5f8b097e45ce52ea0c6d33dfc026ab45667aa12fa2c4f5ea09a5f569fc3dc59cf5421b27b99c5f2cdea832e84c5524449e94d4f4caf559a0d7f1b2622a4b952892c6c7ab94da2cc9dc94509b271408a9172204e2a523227a697aacd06a32bd4c82a060b38fcf41673d81859cf63f058d8388973fc0cd95693d47e4a07156c8422e428bbf451a469ec95eb41))
(k 6 5 8 0x1428112f50ca47aaa454916b9024566bf4be5215341acd72710814b87aa32710e2830e240a74aea3))))
(k 8 5 12 0xc723703088b1d726d10f548a93b851152dd11d7aa32464a99ed3e0644c43d42c710f7aaa64ab1089ca5ca414a1c4d66ad13d50897a858e8484d94227b9441b1e2248490bd488b1e1e464338a925ea147cac56c845689ec643fae4d214a6d2b542e58991b13a2b51b052c4505cb3d0b10b17ad3e37590b11233da791d4848ecf55aa981a644ac2fe522cd7271528b92524962a44c2a6071b6eac51e4155a48505143130cb031514d8b946892a6d632307eced064147ac6e061fa8397a9432845a7441afe86164832223d5065d338ef8dacd322cc9792f33a94a8966ad0ef8a8ef528b3167191ca3bcce71166ad052a2a677783e8d3612c4593fbd51aa306b2fd164142e6366b3f8a320a2e4d67f91828502a321e1be424ae0a3657e8b20a28d1b359fe622428288b7a845bd6ca5720b2f24a194617abf54a2131b59a64c717)))))
(br 85
(br 92
(br 108
(k 7 5 12 0x24a4a81de4aa97b91d778f62bc4567aff23aef5190f3bd5b2307b09f8c88ccbe868f368954855afb08b1466b2ce0a12b97a3c1752b3d07b0f72b4aab64a11629deeef2cc4ae4a88aa63b131139e84acf66a50c47a54a377827cd68d0ff95a2244cba1ed1b3d829213ec4fbdc23d525d091a55ef3d246ad9288510a10aef4684799d0f549ac3bdee8790e3b1b)
(k 8 5 12 0x455510a8a8caf95c3c8ea32fb23243c89cedca48d3d8e8a52cc52cae0a47c8fcae2b1b11f4764647c54967651c8b32424ee57139e828e4295cec2be57238ac941528599a3a11e9f476261672508d47cf411a8f9ec6e2b1104ccedca4f52b8a8a514b2b828a8cacef28e28abc8993e7289ec4ddf3b8e88ea7c2b662e53bc2b4af7295177c8c8cbec428374ce9991859374545ba8551cae5e2472b45482a7c378839d95ee52ce0e46c36c4c28e0e8a94555c2e8d34991cac97819cee999d89957b943fd464c87f9dd5a1dc34bfcfa9f1214cace4a6120a44eca7792b24220a9718e46ad8f8ad3dc2693d8fc4c4688d07d91bdd1e14a8ec4d16ef1ee0fa8b89a7c1c62624f133dace22a7))
(k 7 5 12 0x14a22a8890f42cee0f130dd3383bc4c898dd429134863e67928992471909b1673d4ca562211a214994a841255ba4f47125e253418fb74ce20aa0a771f0e22527192c3cfb230ee378831f53f13839844a9ba4951d89834a548e8957bc8cf64a43889ea54d3137ea9c0f6286339dc5f25918549054f92a8510a4682be7b214ac8e0eb1))
(br 89
(br 61
(br 123
(k 8 5 11 0x1dc8ec449bcac275071b2220c3639583e9246ccac6151afc2755a4a8f53f8425ba99578446933f15aaf12a468dd4cc7ea21fc3e92a510959fa922bc928d1057a94b8f86523f13a1a664a4fd3125282d44578ff0704ccf52b111190952d84d944ff3f88883ca441d1b0920e998f81c62253d0d5f2563c8c88816e3e0b7434fe275f2562565f81cdc6e935929318191909da1a65eb2360856a7c9924a9ec444da6a27a9f2dc6c132dda1cad7eff)
(k 8 5 14 0x14b1731b1722e6573b1463d52a8293504d8fc14a308d2ca55720f5acb0646ff18248d218f93b07fc1d733f50c4c1466b4f8ad255238f881a7c9fc549d8771762e91c7e26206baa8d130d28c9eb151059a8ab96c4f11a8b81c7dfe0ff9ec14255238e9fe1ff1b82b044ee2612a1748b9093f3bc0e2e26b3112b3912b2f85b45c849a87f2e85b4ac6dfefd037bf52a52d271fe5b1697fc6d2382c1c8da4625717838a31464ac6dff155ca745189ec442e67a4452ac795843ae4f50875cbfc4a88b43b044a8464fa8760ca4242fd117115c8c113f8ec46473d8181173d81bfc7fa8c1944593e7d1168d9ec4422cfa2527fc0d3ec189a9c1dd0e2769f22e8b25644e3b1b07d9ea3b118187f28c92c8c254fe2367f91a1c8b93d4e87d2763e9f8393b0ff1711f4fcac11f1fe7f058bc4d7ed9))
(br 79
(br 95
(k 6 5 8 0x88ca488dac2b456c465353146a99078fcac7a8832067a1118da56a33e888a043fe3e7756984519077b856ca4a3a8c40851a051194bde36d9)
(br 96
(k 8 5 12 0x65226dd1096ea540d5728d12b3f9032072b40a9c948814a451c5c8bdf6961faa311798c75191198eca67640c51a0416c45e524b0d20ccb64a62f7d81d2c45e0626703ab9178388b8ee83252a4a2e5b51cee26205571034093b3fa2f072268e8711a65207340c0ca24ec16e66f58ba8e561464a84a96c5692a5f19c0c416262268296dfe0ff82a5ea61feb91fefd15b05a8c7c207410d315358691fa4d5058f8954d62ab926b192dcec8e9153f5464aa0af58da74476967f851c443f8b683d2e2608157cdc3f861469050eea3253074087f1eaa37f96e560e288ca429329358a4a04b644488d2492a932928dac255358898c12b3588911b591d8984ac451d94d4c948614693a0e2254fe8d1023d6fa9d2dbfe36f7)
(k 8 5 11 0x4fc4ee0689a7495895d5d3b1f10e27695c6e27150b65783ec1450a1e360fd456273b4e81f60a43cfdb223ea5445ef070ee41c6b8186b41c4d5fa1560b1b8f87fc6c41637597ba64294fd1fe3fcef139d88bbf48ea268c87fcc5fa3f60f3b8192b2bc14e224448ca23359dc6c45e364d4a6c1cfd9da762a0ef251039e94a4562229511a984e96dff1b24a2dcadee0fe4153538a744463a0f782a229595863242a58d9f5b2a3)))
(br 127
(k 7 5 13 0x3048fa2ca0860911519a5731b051ae682a50695c8b94a86951a34206dd12b2ba95723d47acac7a87d34c6c95a358215c4392c1f4992068d60c8c4686ec66872b09926d4a455250ee9908aa4a8d24a6ed05368760849532875cc6cc2f7146608c110ea3898b94a41f68234b041a4fa445415c91aa395a9c0a345bd428d16dd4c90708b81a8c3ba362321be3f4328d169922a36a35729d)
(k 8 5 13 0xad04ee0ab94eb04a520a415726ca64608a34ad4e265b21c44e8a97ed045c845ae63e0af83a2db2991721fa47e0ab94e94e8d37c5c6088eae511182f58d88b23295a8c3d47eca60695b054e14b3e9070ef1d8da8c4160e24aad8dafdb244429c8fbde56142f705067a1f63a7f51b6636b9172889ea22af503e9a5de971361ba9925c4a9494a64a9b8f91111146c95de6127a1f5ea0a35c9a6a226a9b4443ea32f5929fdee1472b53b064687))))
(br 81
(br 92
(br 79
(k 8 5 14 0x3f47ec6c83aae242fd7fc4c7f9fa50490bfe267723a1ff1307d6ea96721219aa960e0dd908dd4ac90c1e6a7124e6113d60965121a3cd60e697ec0ca68fe276424647ec1c3ba6f171faaf1df112621fd19061238d22dc1e6a26afd57a763715047c9498a4aa50e220cea3089d2d9212432552c4c24b2b456264ad212572512595c5492c1c724c48a92122a7d92c4dfe699d812f95c56d71b578831848c93b8e96c4f4a58293d226978ec6d07819032768e8ef8d90e22f7222275118e835a953322229656f722e88ab5f61f5151fe0e3033fe623be2b6b13a3fcea534ad414ff8388ec5cef8aa3c90841e832192a2a0d6a94869a4ea9636d9)
(k 8 5 13 0x2268b0ff0304c516fd8195c7291150e064950395921394828839ec0e362272140cdd45bdc6c872a223760622bdc22d153eb646c921222f736606577f849516d93da94282ff778f62844467aa71072a35754c54454989a61e7fbde563947bc441f642d90fd476671714e87cbd1648c44dca9d0e54463a2a49092354c7454b765ef70ad9782964252d5b2f45b65f643cfd1fa3f60ea1222505de41d2b246b2a3aa10d3115481fb3534a2d3b1513745577779fe48c48ddea16e8ff21e31a562271d3aaa48e8a98a888c7488c5646ef42bdc295319788a94b52c1cfb8b87505f3f9a43ec551d5492313d3ec55ded98d89187f9a5fa48e3b4b20e3ee47351fa1357fa2d8291921069a59ca7b232dd183239ea9c2b4153318dc8e3ad91315691b8e91b0a0c6e7a46e3b236ebde0687))
(br 95
(k 8 5 12 0x5492b14b214c84864a99186264443054d34cac49e564ce6a88cec1a65622b3b8392b524728b62a49990cee4a15b250fae5889072762b50a5242650b3b95c94c31325222b3b223193e88ea0a8515321569111ea44653530b220e7d9acecd620a8a90524b1956a1423d2a52494c948884b47c64fb3530c6d3ef724225690cf5fe8b888c943fe0e8b93b1ec28f0795bde4a7d0ff9889294d3ec1d1e24a9094d4960e3d52b8a9f43fe624960ead94c6d3ed9)
(br 129
(k 8 5 12 0x50487c8c2666284bfc89a328b9095692a9f07221c2b495a59314662e9f8eca4374469c47a986b21ba28bbd0e2234915b29098ced197a913465bb590812c9295691d6e9453e4a446687312628ccd494a128c96c0958dcc4a1a6f197a8b2a6b196e9848c95a11f196e9d5fef7226205ee2b4fd9484dc3c16d5b298b881102205ba5191a9c4793d4740fb4999c65ea0db3b07543c8ca3bfc3e90e233474fc75bab1)
(k 8 5 14 0x4ac929eb171098b899bd5feef1fa254a491598c5e7611d95c5c98bfc528697ea7c8cc55ea9d0be7f83e9dc26cff570f5b19379d87d3acbc1493b9f4ea871ea4a6624a64a494eaff728f514415a7588cbdde2bc94a932505947bd44ca540b68f8c82db9652ad4fbdc918ff6e81a53e9d10e7284fdad0699292348ff2c9f5eab114e4e87f91892a92774ac1a6572925653c6523728a73bc58b95fe4bd3b3d4ef23a4adeab122228f25465ca2122bca32f4ee56f74f853963298bbec1cb237b8a0a1d623951722e5882c5fee57b9ec455ee2b4b172a2e9f1174f8ff2c4fa699d88e8f62055a1ec8c9d6eee50ea0d28b3ea9e2313))))
(br 125
(br 95
(k 7 5 11 0x634ec4c9077ad4c8391d4283dc4c31c76227504345cf62672107b41cfa1ed5b1743911133350f63686305199c455a754f89f10e4ed2f1f50210c54c9f83ccdff2110e2b6622b4a1cfcc7177ab647289793f353fc15343479832909f60cce4a0fe9911d7ab052a0e3117b897c8427d1b99bfc2668ccbc4ce7e9f3689ea1c4ae669f88c95b29b)
(k 8 5 12 0x8ec0c40c9b58a9c132952324ce4a7aac536ff12a48d4e1caaf1ca466069b588a7162e50374a7e0e069b5894f239e83d6a627aaf8cb94579ca15e2364ae52223d472abc9fa3c93034dc8dee7b14a03692c8ba055b038982560717418f50f67f2224465e13356c46268b23a1ed5a4a888a6e7b0811d517479ec0d4e4641ba7f99bfca51199d92914b3b1d86ec947ac747aa962e835891112facccc475ca3be76837ba7c44443c0c4fc654e23a4be32276a583a229f7b88727641e2e0f747c6447c1cda9f6c9210a713089bf4fa4860f03043c45fe284548ad90c465ea71194941d51392cec50a071d23b114fbdc8b87b242ad439112433b11e3d9b48b9ee1b622ad4fb6516b9))
(br 129
(br 77
(k 7 5 12 0x9e9ecfd23227e0ef714a47c3692b291ba4a6361a4dd8ba2d0e1169f246a187d2d9110d2ff45a1d4e0949327b236b22944654a7b14e9484f0d26d30a1cfa4911a08d98ca492ff0d25293215f5f11f3f3d86ea6498ca494a75fe223372b2256525b0f526f598d8713d63a614fcedee11d20f239dcf422e5d8ebd49da2e9cb74999fe0fa8f27d2909fab92f339dc6562c1)
(k 8 5 12 0x14a37432bf4ad438569116ca1cf63743dbf495a224c43dcf5fa8d11f144f6416864acdd888b2d0c52e7a7b7ea1dfea71216c9fe27e52c148e9134e8ff9894af72622754782b66360fa6ecf44ba0af713d9fa0ad9888a54f4474a4c4e6644c7fd2d2b1317f843cc435cfe6b1b8fa75fa242439f490c5c3f62e2651743c7cd9222f783a7c3d6364788284197c9f96e371f5c8ad23a4f51d4163eb9289050655ca523f60e47c4e2e4147ea0b1713f15b4b9488fd2c98c3e8644d111734330f1f1cb297fa1c1fb1f4a69644c3fd3b1f4a410e7b9f89a8813dcfe9616cb5d2c3aa3e8f3d28840cfc56ca48f8ba7d4ec1))
(k 0 0 0 0x0)))))))
(br 127
(br 88
(br 101
(br 129
(br 110
(k 7 5 9 0x812371111e29e7f1d24a14e7e237111032547cd49292b1d246def259a8990f72da1d2a46c8d9ef25125ad89d3f92520d0f3f36a6c9f89fa6c8f9293f11b32cf5254caa48e89d9e89d878b7cd49acf50e2449fc7426ef727ea723cfe4dd64eb19)
(br 146
(k 8 5 11 0x7f2bb3d05d9e843c453646ca4468830f74193d367713a1765946a0410d4e2a5ee2647d13a7f13a7b2eca7ad9b42a8639551a27e4347cda1549b0ef13a3bba67a439b4fa0fee909b136a73e9b4af95f3be729514e425371f11a56e6a6393d0ee8d8b28d2b6aba6d2b2928848cf446bd4166524f54e1fd3695212132959e9b5532314e479190faa34695f4dd4123d3f4d8a726e3e0a27713574821cc2e94aa6c8ec6652c1)
(k 8 5 11 0x1092531b09c9b6375d236275358f826eda8d94b049493a2536d3ec8c426562ec3ecae360b677a3c9a8a79fcef1b276473d08543824a1c99bc89d508bcdf5132264da84f60ef34ce4a923699136a19194b0b6ef48c216570904d9452a2550f3f448539ed230a79f88554a244ea7ea18cc748c91b1328dc8450d331d1438ecfd122331d609215049fa327b2c2112995863a254b09de7d82cf6461248d13d4d9dc46aa42871d249ec8d88da344fe871d24a2652f5)))
(br 119
(k 7 5 12 0x27b11469010ff3d50e3a176a1c74da23f431254788c8a99ea4b835d86d439571b8aa0c26d5b479250eb3d21c419321d42a67a83b38750ea8325a3cfe47d8f230ab13d2b3558fd2e8616c36a1c8faae3646c8aa321fe36876088ad2c558ab8ac7e46a3)
(br 99
(k 8 5 12 0x4fc9fc252323225505095a096ea3130e622a1f683132262262a4942664b6191a352a870f5a89233787a9648926444cd51a4549491d4c91b2322a496466f54846ca494a8446a3a998ca0c1ec8c86f466c72b24a22a37a243d9fcea2253d27f1d94d0ce62569f96c4152a732426f898431213f88d22646c14b66f09490d4b3f905469ee46a714e23a834c8a7224aa4f5131dc4751250c8625643a388ea2444e2b3d8f9cc41cf53e8455ea48c91cfe42432431f9e9154863a83548225ee2247bcfc2343c4c839078f84ac7cce7320aae8897ba0d1aab)
(br 84
(k 8 5 13 0x88aec558774492f4ecbb808858cc5451c1c479368782dc04e95187f26d075d94b125518ff0f2c24063a43e4abb278bba986d08f3f9465b3bc8cb181dd57637b89107316c9b3bca40332dc8cee8f8d844925c09044c8ab47c749485d28e8f96d567d51b7411e778d894c75062ac5d87d51cec404fa1f5461259d9de26f78a925226147534a489aae373d838838abb082eaeeea670679e84a91e998ec6e47210ab4a5ea3d4ab11e464f5a58f537aec7ac3e4658d231571b0735d88d2ad46f58384a63673252a704dca494a3b138daac4c84cc4c4cca45a1348d90244ca4ae0f73ba2556a36ecac23d7623e261367f0519e88147aec5dc4c8642410a7544a9c5d437652fbb689989a3ce63dc928697a9250d62a7f0819488e995328f4191d37411343ad97c50eb66711d44c3c8aa4a89bdd573f)
(k 7 5 9 0x92ca5052342b8a72529b9e9fc3d90e4d886bb05da65298e892cfc9e8bb92c3c4f6824963b5146c4c829053d87b478571ed7627eab1bb0f037a6637534d88930444e7e1ea8930637891561f413512675dc1d1a731762ed06366461331b22a24b3f133078d91b4966a832362babbaf91d4d4839356caec7aa6b1b9ec8d3721)))))
(br 93
(br 116
(k 8 5 14 0x20c95a5447e069b0de47cfe41bbc2061746988cad2a0a35491b4fe06874d8a913f439de21cbf81a95072526e4d895638339bdde4fd354a45598e77c7c2858e295df3b1462a54a4a4f70392833bbc88bd414d36778928a39aa1d52a518e8192b4d92f445de3bc0ae6d77847a1d5248c44528f703929252224464b5f465eb3fae9f47a90e2e84fc28cbf9dce64a6d8188fc1480a468fce48faa32913f23e81d052f2572a3241420d2e20d4b2577a742753626443a6c20d365d92881c7d4710941974308d220ab6a0cb24d4ba16b9dc15012372536a6dca415251f4438ba3ecd491c658e4447ac6c7a8db3f1eb0711b929eb235484d9fc830fe06f819651e41a5c81a3e2571f82a25df3d)
(br 146
(k 8 5 14 0x2843ea348e88d9d889cfe23191324791723a2c89bc75326d508f5054652597aa3d1a11a5508d51a5ca0851ca52e592464b89ba36a14c9b536e524611a8306d3fa8532c70fa948509b51d4c82ec46120da7b09ba84da99a89090b210691bd65284c1c84883106597aa3c8386d41e227aa651a1cc8fc8c888e647cf591c1d36950834b9332831311a446131547905213151418aaad46ef22246c6d1371f3d64626a832468710e6d0fe5d1068d838558a51fc0446bd42acce23f35067278672dc5d0e7d0f53e8a51b4fe05b5283d646678d9f447e366d43a6d4641c99899a2695cf60e9523a2362a2360ef547aa44fcfe23691a550e28441afd2e2840fa6d0b6a943a9446945394da975186f0de8d2fd1e0da950994a8519f4b28d13f8b8f720c47cfca53ec64f703)
(br 122
(k 7 5 11 0x99133211564f5594793d4cbbc4f6462347db089e91991d851e2351d4caa42a6a2455de0ff3d026cf5129b3bd329504cc842ea553611510644ca62e2527395a54e5468730e69954c1c15689469de63819d124d9cc11b39a247f3dd444cbbd2a4f40fb33838439cd128f073449071372947641cbe693ea8d5311)
(k 8 5 14 0x8aa74778a331c90a7e999586c8834fd32ef9789544c26626ef8dc7477905839238188d1fcb1c1c26707549df15888b0c4446d0f030ab8fa37231063f8349ce5621ca972c1d322372312b8dc0c888d936d448d86ca071b0d9b0c46564ae0e8d3d846e0a990e53bd4628e7217e6d1de4d4cc7c152ef246a311e77ce45f86f77a66370313641cab113469ee56132676387b27f5f8196528d5220c2ae72548a981a3ca377c451220ee511322b1c15c9536a0e0fb0988cd48d91b4c90708336d85ca9b50cf421d4628a99828ef13677ce4b64e49ea6c4c91b51bbd43010fa3651a275231de48c63a85332f206449133d9552852e11e6388f54c4c3d91f039fc463b19))))
(br 99
(k 7 5 10 0x44444a9c8d22e85087849ca469118ea649d87b1323d8f58aa544288d3da26221ea1eb29add0c9290b338384049b1f13b21217c7d2b2515204d2fc7c8346c1c77a0a20b1f10782a0d1a1df4b4944cc873b9eba6462a44667e8911990c1c25f2311b074a91122290c751299119929111de29d2f2509741edb0546ba626ab)
(k 8 5 12 0x39839b949f2666622e13b252665b9da0c4d436c963e53072a0c97adca410e6d6ea644b87b9f4756e87d1ba9f9da3e069b0fb8c9197a93e05d7ac748d8453b88ea25eadd72844c6440512e50fa2331344c0d1a4144163e4d633031250a543c7c829ba12e6b4781cac1fd2325d0e4443e932f52591f45c4492e46a1cb71b3edde1b452e6a444da8721e506da0b66d439111ea5905d6e86d529defae512e1f64a45c454a25b3b89f1ba779b416c99c94e6958884f91d72ccdeafb11a12b432531f828256b31d7a93715995c75ba4ee324653b2334317e48cb71b0fa48cf71f11a3a54a43d1f330829dd5ba1ca4375eabc87d1b43ea3dd21f61221c1651e87ce436c26661f406a8736855e366d3e8a52367d3bba6537d92c0d36c1))))
(br 85
(br 93
(br 122
(k 8 5 12 0x1211d252b1c28ea52832b23a4f48fc44d3339098e115349131111f4591d262638d8898b839d05110cea395a652afd07d0fa9723d4625499088a252ea312b1129723d471d8dbbc28d0620d321de295fa83b29330fa1f512a32661f4418832fa5546690f74787ea365f24b234aa663aa92664cd8e083a5a3c1350621c1f4ce8f8da8d5213b8dd8c36907a5ccc282516536392a37230f629e36894a88f0f69511e1f54aa9117948731ed8e237292371da5a25ca20c369394ba8dde2246711225c4bc6c4493d839cd2b331393955a41c4a99ce72311b23dde1348db64894a84a99c16cda8f54a8e568d)
(br 108
(k 7 5 11 0x77ab44589ea35f71127a478810ce8d9f880a628d2b62e2b44691e9513d418591c51ea377c6c808b99591b9e897c8c46e0295c5d1b05088c4d1e23427e90cf626ef4c92b08f7787518d531b51877833a35528f0691d552a35c9192266d045d46891732b8ddb41472b08f51c6ddf553891908fd5446cdf2189bbd5b1d)
(br 136
(br 149
(br 52
(k 7 5 9 0x1c50911617d46a91523bca951c64e90f611d40c4d2538a9c0a67d1be261bca37787128d52b927a8b93d3a66609e476328b2766f28283b1e2627aa884d1b4beef3954689172264899ed1220a63d7477cf41ed8f1d9f84d64a5067aa9129928a39ea360e95)
(k 8 5 12 0xe926ab909f9d5de4f5fa890e920f3d9aaa4929fa494fda887eae483aa67a3f51926ab90c6528fd28a2474890a5dfa711ca7e85d9eaa4672f13d4494d1c5462444aae490a9b3d7e8c78c9ec4a95224aa94d6322649aae49a8734a98e89112a99ea34466725467e0c79fc94da2129fbbca99e852d8c4784ac4d2e52d45fa4f4fd05d74933a6840912ef2a67a2a5fa33a08225ca4a8e36346463828a24b94abf4f611f1911e4aaa44b88f5492ab911e4fce58994d51a263a31c488a338c244aaa440a7231e7f1912a41c7d5488f253634fcad851bbe0b0944cf49f88f11e9599ae51a5b))
(k 8 5 12 0x8a89fc850653caba9f1551bbc44845bf6424ed3d15a9a8a39ec55df1f4644f51a27a8d4182f98c3191b54c8414f9ed35158dbbca694f46c5d46fb095485158f88b838a341cb62431f569d229463a5c5cd8431e5f071ca18f079aa340692fa2cc797aa64a22443c1c8f8a93f4d32123a2248ed449091e74cd5533f1d225444ab51a20e9522552c79eccc2255241d1d06f3d889112a0cf4d2fd908892df0715afd2ae4e65f19117216389cab71f15aa8838ab6b72f1162b6b6a6d74928fd2b68b9ec84749724ee32a50a5749514763223cad07556ba4749ceb64ee9a1bc90d367a897794708cc951b3b161a3d8c22d1272cce2e234a91df051722b4954cc949e883c955220c971121f92f2f7784195a8d15b1d8cb1e7f13))
(br 143
(br 52
(k 8 5 11 0x1de5322f070ef7e91d91c6443a9c83a7a41e2e77833a8c91c1d5222cef25625dde3be3aa320f238c9f43888d851a88712fbbd460ef28cbc77c15324848ba3b19132414a37792963cf5fa892668989909999a26fd90820d1a1066745bf48b92f95a8d522648d8faa377ae452dfa226fd63882a2482cc42e6261f4c6a577ba42e4e99193326682c541ee46999e84ea471d23a4bbf4820e25f0be993a49d851ccd2926689c74a28bbf51220b2b2564f551549219c9d2a0ccc82c8e0e95)
(k 8 5 10 0x54c949790792cd4256462b48bc8e824ac2a517331467b7ea642248dcf53231dd22251331c51e5695095a652a2558f2f7e9571732f0a397caddf0504bbbc0a34bc6ddf15a08839fb174ac3a8e64be56ef828779314aa8c22dfa2664b330834c8b905533a652a49553231fa25dde14a6754c6e6a8d0b99a817cad5222697778ef9c92145cef92882c8c12a9d9acce0e52c2e54b6327a45c8bc7513130449728d2571d4a8a554ccdfa224a0a947e98e226971468977c15d25b))
(k 8 5 12 0x1050834689599dfa4552954c1c18d468a89aa55217e90711aa38ba242360a4aca95188baa298c560e243611133104d6c2678bc1c4d6a32b7eae45060a2567d9a88b0ef8d88b0deef31e268941c41d472b7eba431d1a22b075484488997b1c2a454a8e1f2b226256893a683217e8225325f25e226831377cf4394ce3f4e55c8fd11ae51d2ef3e8a322e184dea51d3052084cb9433c5c9f83893da68879aa0cce2668b2faa60f252562962e28d6b8a9150a69ecd451ca423552b90de8a93d4c8a920e91cf66a28d3f94a0e4b19)))))
(br 101
(br 123
(k 7 5 11 0x224a32631b20a9b033c74274db3523add51cac226424a444a353fa888d2266a22416d128711d4c91a5388d405131989b1c9fa26232691023ba76a32273f07751cadba47446ae44687751892cfe27153a8a30fb411471d07751a04369133ba3512a90a0a2487a39199088895218d1b2508946844a34ee5b9f919044a34ee43cd6361842da9c09e7103ed34b68d4491d23a3ecd53a7711a4496327a1e56b3)
(br 99
(k 7 5 11 0x1f43891d1c612991053390e1bae921e869b1fa0b6879f83aa472f84881212991331d8094505f46bf46e8811a67a574fd7484d6cafd1671d2ad441532947657098fa24918fd4a83752a3ac45224fc1c46e954e69544c2469b4ac747e93f445d275448474e6894143e93d0ce30ce48926a5991da1ca5fa9540923055599238292948c67749ed1aa7)
(br 81
(k 7 5 10 0xce8fa741dc716eb646c93a364c6225fb21129a58958a0c5637472369592b46c7d124748f99c448953391e5051d1a4ef1b23e476372111f23a890ee33b76372b6caa44ac9597c95a768e2624ea34a1a249a901a1a46832821129d27a1e3eef)
(k 8 5 15 0x1df01094aa52ad90714084548966224995497ca1a024c9356c8469b29493f9ed0c80c151212ad90ea34a24de286d909d38c04e9102b31b2365d2a92f8bc224874e9156c823b3f80a249591911277486aed95488ccd44767f011354689aa34be9d59d1c44cbe11a5f6c92112a4388d4eacc4c8225d28d167412fbbeaf1f0446533fa18a1b75021fa8102f915031d2324667e6959a9c1413d652816e8dd44d3a23426e82dd6c8919451f0daa7136d9908e91ba8e8759a84aca4e64749b25486505214ae3ed95499c89a468a84ad36436c8319a46ccd44449aa04f646cad4e54889484235b23f495a348ed0d12a908d8088d4eacc9082053afd5990c8988913d9fc46562633527a894084767a3f5294aa048a844c667a6959a9ce70f))))
(br 99
(k 8 5 13 0x4a94b518fa648fa322273b23a4a66a89c7d332522644e760719ab763e26a8fc951ae90a54fe33110a53b884a6dba2355a425d24446eba626474748dd42984829d23751d4c9dc74c4e027520a4088ea534389847673137e84509b4151a7115b13748fb7a8710e6424f695038a04e6fb0fd8c8338679ccfd2a4655a1ca8d74c4e22a720e2624f3da427b83da343dc454e2b48388d41c3491a53c467a9520e14e7b47623217d88cbdc7bcec099979d35104cd465ef70f71574cba682132a5979dc54cf5ba2b63b1f918f708d7bcec8b8459528b9dedda09011eead117178ec7c3a6662873f0d2fd9e8fd2ba576a2dd2828e8697ea2e3e2331d7bc462689)
(br 108
(k 7 5 10 0x11311e44d16116ad4ac6c53636a52662b55590851d345044aa8ddf3d8dc44518695488da8e6a1166922e22d1b779b4999335187710e28c3aba6868b8dcd622dd25611a9f9e88d91a959192b11b2251a95a1c1429621e7eada1a4203aa3d173f7792b4455229699d4495bdc77ab64621c38a8d2113546a7c9a87121d2189946ef05b4488910e8b2192b1746e91a894793d10b2b2247551aa6371d)
(k 8 5 13 0x5491a4f1527790c19d13518ef8dc7c46ca9077c6d46a5a0887a5cd22a498bf48da342a68228c98c14d2439d834cf44d54627e99a2e42fb889410f64380888a3a90c4c88a422652a3f43ecd60b1b25e41e5626642264445fa8d2261f48d3f567058da5ca5917848ef484446425b8987e97c3688b7ea54a922a456ca55d439a93d2949e91522b7682ef8da8e3e8903f52189a2e660877ecd48aa421ece99aa944f88710a9759c16361054688d48436a1e273d1f624a6d236269707b59c3ca88da44d211217e9bb1f06d4862687459134f81b48d4288d74a5c1b51a08d74cf4d24f51f43a2d671b2263ec4f4d2fd90856a1d3e0699e86943a146e91ae959cce22a7222496560a590892a95d21b48ea475f395467724a8fcac47cc64ac8ad048d4763613f9ec4e22895491d1532324b2111d95c7c53c4632f7)))))
(br 93
(br 61
(br 126
(k 7 5 10 0x5450f2428128c276421213ea2c7aa76522fce9a8acc45d164644a64298bd44a6422fe6224a5d9aa85671b1421114193e32224a11428fa227d0ba50c5d1620430c449da7290c7d67131461c70a4ac94cec27503311a9392732508da24a3ca642f524289c662e1848ca0413d124a51940a747aa3209f3725e3e484e994a2cfb03)
(br 140
(k 7 5 10 0x6d455070bf63c9428e06e92363a474ca4a12530392cd446e2a27e3ec96524fc4088b59c4c9f9ef030e995bd6235d27e17f65908b32768b5085990313888e93de0616713234a38a8639ee40dd26d7ad349a9ea81a5e13ab309ccd53b0351837c4c9a88b26af73ec0e231d)
(k 8 5 13 0x10520b1704d508ca143058bd342260a3951189844acc5c9eae551c741c5ea929250b982acc59a962cc8982c8d1383871112f510389ae62209a8b8e5809ea893643e905405125c9ea205b3071ea4757311a8a34889075994b23e39566b9277255192512e8b1ee4ac18e0b1f5c8f72525cc7ca198b942e4318b9269f43787ebf8f882cae2212995c14bf24af750ace36172c724b171257bc042731f2632b729314943de4b1f59a8c94a0a20b578f8e550c1e463dc2263641656b9037bdd128bcc4519ee1472995c96061ca6711159afc48dca5f8bfae9b494907439033688d91111295c6ebae52521951303319f5d335)))
(br 81
(br 49
(k 8 5 12 0x4d0f526aa4ae865131a6aa5eab31358184d2fae4536523f53526e0625f252ca97a2b350664be6b4d269c41b31d1a64211d818d32b72887328e5599fc2d9fa21cbf32a044da347a8b66c8599944a64a16d732b0e2f5a08d9202e5978e51ca0e3011ee8dc9552870918ef8a8ecd2674d87b9ea4548b9364a46cf580aa48b88177854c0636d9469f43a6568a8ef7a8c2394ef978b913717349012e487a73178e833c6c7289db965e3de32395eb372361b28cd84ceef0ef389618d93539673014685b3bc811de2a48fbbec64445c96c77d8666671197ac6dfa89)
(k 8 5 14 0x2644d4bef711d9ac6c6c91d2293581a04224be222ae93c9a3d43e8f58ec7c40d722631d44cd4fe05d388da98c753619d1ae503ecac264b936b949e474fd264712facc46a5281a222027d2a32f0fa4062e8d8a92b44481c6dfa1c41745f6c82488245ea319404b67d8e9534ad030fa8d9284469a6d0da8d106485373e93310c8d914e31d7aaa41fd721ee994d8b926c74a023d511a887f44474c0e6a710e9388819fd726d728269721d292cd44748bc96461b66b0338a1c4c8d22371117f0338a0c7e9727f598445726d0da9b236496ba1b60654cfd475ea710da40cf53893248d1523ae5206545154a5ea366020cd0f92c6d367f2341c4691369ac94388353499e361d44c9941eb258dbf63a46a0d5208d92c4503206369037e9950257))
(br 116
(br 49
(k 7 5 11 0x2e47121f2f071889ea450ce5c88b09a8397905262222a9419164d20ad9a9903137330713388c99d16207190ce6941d4c9da0a5c9cb2fa69b45c91154829a2c4599c8e364388715c8892a45b5d97872882a10f52099c43936712b8531367791cd27d11ba090314741c6cae47d0f4cc45c0c4c5731064b897459a4b0a56a19a903a0c6ea624b1b12bb9d4572fd)
(br 67
(k 7 5 11 0x3f4b911626d52751ca5499c237037e9c4918d94cd3641454b6441c44ce3f511119889b3358d82a26cc669af5095c469b352069abf48b53172129ae9f4e213699458710897abf5661372521e7d3f5534114f47cfd5491108988aa5cb2f)
(k 8 5 12 0x4d6320d98cd36768322c2747f0ea7d388419c44ea25661fa894588b0d94d9f4fd5489d0f57ea248b412225349d13b057785d04d222ef4199d160fe949b4829169d5989aca43fa526d1169d2da44c8299c4dc8c9e7d729a44cdfa414830fd576668b77845c44fd548831118988941bbc41aa5cb2f0432061c5ca6d202364eaa93e846d36175cb231ca2469b8dc0c2e9291b4fd3891b48accfe4bc4469b211ea284839c5314dc8c48ec2485238394154c1953238a7636b325e1d5faa9418e54d47e8ea82d4cb3907b1cec83880901264df3b8dacc9489b2a5ea3bc88a6e4a485fa46d079accc1525d0ea4c87ebd4ba838dc0d1657)))
(br 76
(br 49
(k 7 5 13 0x2e4908f52e4f788a0b530e2445732f1725f8909fc388f5496363d48a872a2bfa98b920b31978f52ed345c85487133c8d037b8fb23f33257035f867112f53dc3a912bf888365de19c8b509721373f808a120dee829744489b7a9316ca1e3648c6108930c4444b64388fb3be4230a865f1d23e9c91f90899afc2e97ea1237039888716681afe322e4389730317e2fcbaa1928671318e90f1b2fdeafd)
(br 67
(k 7 5 10 0x4441ef4d88bd44ee32535eafd136545111ea6541854a0cce26d0109b7aa6a65206889c636570e57a9522293a49445bd5fb4113a828b93f6226ccbc2cd729288ca0c8c8fd5c89d92d5c989292e64b1b8189b2aa831527286559d5c2a506671161c4da549334ac59c95fb1b7a903225b31d)
(k 8 5 14 0x40481bbc752ea2c7aa025c89e1424dc0e0a7f0b33966a4bc97d1cd97791b3bd191def54e91120640d7f6b033a84b32e911152f55fc6c88cbe3a28490bd47ac440ce22c9f2150a22223217accc3f89e828a95fc0dfa8324211190a0cce07ebd501419665d054bd506bf8d80e3212a4ba4da087ac14bf0f7136f50fd45a84ba09a835fc6e062a4a13d4d90fe6d0ef45a74284ba243136386554bf4d20835fccc63c8c20e6626cf791882a0c5f94e076b0b3418e5908fd1ef25818599de83080a84893f8b320432aa507538988344d0513a5d91d5c548f51527f0d950a2cba1eab3222a91129b5fc6e3a225231365323a7e9534443489b21548a972899c4c286025d77a0e5e6f)))
(k 8 5 13 0x3e8599f5529b11912599c44f5908812a488acc729eb1b5fa0c978a92ce821ca495418ba0c72acc4d89ba0d36222a5ea8709b3f88dc8488952bf418a9051448834084daa63721236236b34481facd06bf0fe23244cee361558e0a2892221fcd225cb60ea9727c650224553133784192e97c6cc64644a64a4a49aae51914194cc6370311d54e36f543877d4443d8c82828572978fc6c41d251ea5d45887408f52a6bf54a0c252692243286334ae6424081426390ae5de08da1e425fd845ce365fa5e6354ccc298a946506204a98f8a922c4dd03198888b27608289456328150917063a06331143c4ccefd)))))
(br 81
(br 92
(br 108
(k 7 5 9 0xdd08b81c752120a8ea427f11b889118a881a2c99c6e3aef1415362a29681a2c97cac9082ec0432cc69e2da5b95c6e3aa904ce22756e91f4ad3a266dd7d89d07f9883196e571d1233188b1f68923e3fa1dde54b763735)
(k 8 5 12 0x46d214fc94929fc90a6afd23a4966a475de243357e9351259abf4b703077c6e3a27c3da244fa7677010478f60d2631ecff358d8fd2a26d24aa0aa47e90b21060a74fdb2931144464fa1fc7d4e9a53f359d841cd2609fc0ff357dc6e23150dd81881c641dd0e4750aa9119319843890625c9f3b903329318c9fc729038c96e364c52124313227110ae6e8dd47552474dd8cc0d1624aa91318ea3209731d06870395bdc9d8f7958a90fd9dc8490844c747f729ec3d91d3bc4862a7f23a7e9213da26c28b89817ce29d28650c7ba2443a74b72b0269394ac8bcc49e711d248e2e26eb31b6867f4e9ec92905a194b0ca34bf42b8b72b0fd4e63b194e87b0be6312b0f74bc3bf5128b8190124325454394fe9d374485fa8ac443f8c69289da5e4ec85fb05051b08852a4bf262fd0631ee5edd4487122c27ce25b4ecd6371f))
(br 96
(k 7 5 13 0x45c4d5df1911f5f895afc8fc666a22733266f51d25fc7e2e1371f7789b3a4476329b9199a81c9d26d4d9c48ca6a3a4fb4709b44e4a265ea1164d95dd3330713e9371f81a748f9ea47e321252dc6446ba66a09b6d08f9ddd3137288e9054a68646c7c748464c2633e9253a44e8493a9298dc64e335074a32573689189d1f66b2513b949119b89924677929b4c29b81bdc2648d828f52663a7788d72a6b01)
(k 8 5 13 0x3ed1b1cadd1d21ee863a42ec653e4d82fc74428da20d36575491905f8e8c6a989838aa4375d2630e25b1ba31a6e063743d4f64d44d8c7036ea64c2f72062cd03265060831cc6d030eefb40847e064796c24a34ca41039d8e507192da053e9d06ea048eaccfd0dd29b211bb713b8cea911147d529b8d9017d89b0713bca44dc7c1dcb64dbde062561fa578dacc2871b6e84f4db94f63f5370dd9d8b31bae53dc4c72bec4ec9b7bc0cc689)))
(br 89
(k 8 5 14 0x4ecb60834c9127b044bf60a5b8fc0c394e983a061d231cce5621c43c5421e2a9f23e1619ac162b07043c063a4548acec46a1e2616141e2b3582a148893a3950580ba63620a2fc6c4151d8dc048889ac1637153d9fc43a0211a6d05b8da250a1bc37a75320b627686fd10f1b21e43e37010b0c7e6a2147ec8627153da2c266063a6561113fa1c4748b87a464743fcacc6850c249632998dbdc4ad13137053f88929dfa26c44a2c4dbdd0a475111ee7ea2532112fd48c7e94f2b2022e48b53c1450e4688bdcf6c710a26c4ad1b6e9ed321ee46e327b089bde3210a5b8dc74226c7a8a36fd448113357e8572246ea0dd25b26d3abf)
(k 8 5 12 0x7523c1b47ea3b354798c0ea3e98d1e1d28fc14f6330ea2366d1d50a4c488c651f3da1c9a84ebf48cb64f60c6d91de9a9b47547a7c7e87b4ccbe172514783eae48cbbc7ea33132530523e1f5ea4a632e953b044058e22a8d90aa7202c74388ec64d923b1111e9f23288b049da22c7898e51153660e22a6ccd6229f41bec44480976426082a62b4313a0c750c7603335f8ef07794c1415f3bca64a47c2364b2936ba48c919949298294347c1f5cb2974a9c475421f4274f6779291d4c8394fb290279b64a9d7484ec944dc9e919b632f7047d29a19c43e9a415d53609b53a0b623c3696cae0ea5b4fcec0c3254751e637bafc13f1111a31d0c495827b7bb1e069b))))))
(br 85
(br 101
(br 119
(k 8 5 12 0x8a9ceb65044493b152c68f2713a2655a1112fa8c5b20c939463798c57a4e49ea6fd44c7c4d64e25c2c6430f80844abc1fa93a249d59a5e3e22449d0144a0def3b06d0fa4ca5c4bc97cf52e51e2a615182be8f150e63ba64439fa814e8578af51ba5620878f8439a4afa3a8c2a6fd3991d10f1f11e18e3e205ee47d3d3acbc588878f88710a1d69a8f7bd1d467d28e0a32555f478a840bf42be8f158fd0d132b23a2870f349471f55e18d4b21e578c67d8f88ea248ea04409322e499132e93a89715c4c5d28d44b9444a3a2e48aa251aaf8091547c21c8f9a49a22aa397c6e23e990d68fa255f4b08d2f92e1ac358beaf25ed70f15b274e8318879f51e10e6d1ea3e8693d49a5f4ea8c3a4fa10c99a8b1c22b011f43ec7cbe1ad1f0d60d695a068e8f44abd6323)
(br 123
(k 7 5 11 0x26aa30e54498c435461ca8931d1c728b6c366a41e5231d4c12b3526a94a5e3eb31350af46d34f644826e626711f25f533d8b983c3429a813d84d8384cc0512e50715793647c8fd8e6ac74189710ee523e86c9c23444abdca25c4cc1e1b3551cec579310de6d2251b9a8891121b295a3a3c23cda1f5121f4e5112954688f13b0f12e4e9b30d38cd5460c73543d672b)
(br 131
(k 7 5 10 0x72a348d9ca991722e53226299639d447e023d428dfb2b12e9384d6bb3b87ace524348090d38cd41cb41808b38fc9d329d00df1fa9a5d6608d4bc7c4bc3ce53e87726c4e894a5c4bc3d1ab380a2448d3624e48e3e6707d39abe5619c9909991a3e9b868992263995e1ccf50933533a358eb1)
(br 137
(k 7 5 12 0xd92c4eeaf43c91c7c7490f5388121f234be02e50888ad86a5e364ee1eb30ee3a62a4f54ec713b11a4eab6364ee1e23701112a772d0c53812e2da05131f5998efd16280857d1e560b6a34d70125288846ab54d40a9dca48c4be7ad90733d87b1626b578d92c51f470ad3665ea72a659c7e1b27)
(k 8 5 13 0x47c36a1a6731c15f15959214c5cb4315a4482c6222c66a573b8e51024a4ee9d2c656a312e4682198c7121a8ea5db21c4939fa8111f4c91b3f502974e86f1358da23292560d71faebf512b318e22b3524f5b404e640493a366322b2b518d90712762b2b1027493180b96872f0254cf0d6c8c7538891466b29c9e8ee978a320253cbd02405322032f44cd4c64c44ec04a715b4bdb30d2564ad6743166638c743451c7eee45463c065f3538810d2ad925cc71299090d638eaa72562658f1f4d8e50953698c318958fabc4491f95a8cc70812bdb23b83bc05ca5998e834682186347c4299e6b2b27a6c93229c999391f28c7a8f56c9d2674682c91d6c9b5370d101938770ce8346b1d6323)))))
(br 93
(br 119
(br 149
(k 8 5 12 0x915c8970b6913ecbc488912941232f2e8d2973e8294fb5350c28ea53b81ca74df3b06918c8b394fb114494c4b844c743992e8dab85f11b110db1312e468972e9dcb1a2b179784693f319dc88c54445474fd125651106f48c7d2e445478a94e86ad116224a6a2c58cfe7a294ad1122953fa198e3e11a14d889214468e4fc4eba63f434494cd21b4732541414f4de4268f434494dea99087a2e768a957a394112540a3474ac42c67f3b13f4ec848b19fd1cb71189a3c448a1c25022041aa24d21253a9f43ea056212f569fa890e94ea94749312c6960e65e1325d8497c524752c7093ea5e3e09750e5e22a898ba1f0988888a24445127745deaa3)
(k 8 5 13 0x997a8ad3bc94a1cec5691e03ea26924e9dd471714646852a34a3ac64a204a513afd10214a7534bac5889d295d22055b3f97840a2458c945c912ad14a98a8ee90a54483ba9452a6289749a6762244b89d449bc488d2a50973b97444889528892f82e97c9784a8c3687d2e4ba2456937829a243689d25f094496d02ad12e114be22cda35844a0cde224d2998f8ad2830d0fa5855a42424612891333f146bcbae7a2f1091733f4b8b93a42448184ab5d62724f51784d6c58d5c3a5621028f0eaad84bac409d214f3d84cfd125b2c69d9574eeb608d5696e7f1f1d24f53251d161464bd5a812542565e9784c962313))
(br 126
(k 7 5 11 0x29290a2c8b907a5a5483b1c1f58e1044ecad2b0f24228e2e48490a9463a4a22656b1e6281979172262553b2b87889d1c51c5c52e8645dd62a2c789cbc54e6a6392b8bc3e92770b9a691704ba558f2f89c44a998e28f2b22e45e77438389515a9923a2e48952c5e271f)
(br 70
(k 8 5 12 0x3d507083c7c87a0f5b918eb89ab48391156a64809118391128e48e228f14984cbe26e508956a2224aad09992c4e4646c8391189844c4e473f478406928111e56a2444bd480b661e264112d926627110a54f5473584c95b3f9dc6c2c48926647078fc344455a11156c4cf64c422444ab6231397840828e1b114489910988a255b138f84cc943d64a111569deb6265071b1325191156c8e1e1028da8c41e232312f6c83b912b12930988c4d1f170992261a4f480a264623c0d2954cc7e561330d09944c8e1e4bc4793144c5c4961b0f7589d9dc8f1ca46d2a8ba8c47863c3e7618e3f22ea313a998fc8e0f35146878ad0b94493256cfc5c85cc45124fd5a22e0f1f2623b8a3265eb0f1324acf56c8960b692c4480b65028f8b91113288822e230956cbca38ad88a3ca08b128b1147c1dcb43)
(k 6 5 8 0x2232f0890d29551880a24958d2954cc7c365d297886a262eeb089a690d25695095404da3661a894c886a244491b90a55470f))))
(br 99
(k 8 5 11 0x1071faa7153839112cc88d4d17538f512a41c1c4467f2758bac838e911a6708b4ba032f0fd33d5c52a7a2448156c7c74897568ad948fd2b4919ec454e1114aa649790988ba4488fa1d6e9428954cbbc4048fa55332758c4c4d8ee5791f9784f5229b8393d1dc97c7dd211a9ec1c94ab4838ef56a042541dd36ad3387b4748ec7e02990ce11f4da66021ec2daa3293e8ef1de43569d5ee0ef40d24a8a1216e4b1f10d938ef25484ab503112222350a0d2851f48d11f3484fc7e1a23f0946a6ce2e9538939ec1f48546c1c3be020f620f1f578ee8d1d6ef4aa640fa75cf43ec1c84947259dc47e0f354691f12ea71f44289ea0dd6214fb2f77ba56323)
(br 123
(k 6 5 10 0x1070accee9a29e7a12b4128ea395907729671b25e28b21838e598c8c0358eaa33ec7c15a9dd6448a7e979f6921224686faed6444887a9c6228d2a7d9ec4646ef)
(br 108
(k 7 5 10 0x4344ac9fc7e368d04acf4ba2bc9e885adcfc449d61a13e4fe3613f44c6e8f0d389010a79f8516235b8b8a78dc351aeb090c74e211b808a5226271746d0c51889113449d68f3a86b167a29d7114682bcc70d11e8d4a88f11f3f4f89524a0ce8586c456727)
(br 128
(k 6 5 9 0x3dc351f13e21b3f9395eeb092c34897583bc3cd60cf0f117a1c4c92a1b1b8f89f2361064b0d12a8957a348f95e48c91abdd6ef)
(k 8 5 12 0x1113f48d8f68d0519a62e1fa714c5d689a2c83a7e41c4591a83c461eb32125048d04c6268b34bf6921134ae8e695789390997bac2550a2349557c8e22ef13fa18710de8bbf42da833f8390711a12f0f59d0c51a5e4fe86ef918aba7f1121b27088946ef9e91d2341bc9fc45df3d4a846c44ada4d0cb488b519115991145d2a08b3dcfc4288b51a2e69a4bf62621e9710a4f64e2bcad1faa3458879227b599f4a3a1e18c9fa27114a85b4445289734c3c2d8c66f59d0e371f246849175991b2372b0eb7ea37474587eacc1d69a598758492f45bbe7a2cc938972ce46ef11677cac43e6a25f137e845cac59c8ddf3d8882ce1f2316625c9fa2c0d34945bf51211616d2eef1164464f0d56c4c4956627eb387c6e3ea7)))))))
(br 101
(br 145
(br 119
(k 5 5 8 0x1f4eee928463a64449061b4c13fa062246775860c0cee9b28e47ceb4d81f69642c7ca59fd4687)
(k 8 5 14 0x1fcf657c1c5d889a3caf468af1bd36eb08fa19639a9361354dd8c2935f9ebd41dd369d3dc3c576be7a89d83c843f8f52c8a30b2a76c82c76187cf5270b629c758b68f8d8e910f53b6513339072655e8d1073d5b23d5d20bb83b64e93e9fc23e67418992349a9ee1e1770f7593d21a6d2a56c7f2ec0f6af46a4f1311a9a88d06d5da6cdf0f3bc3458474846ba4ef4f9e8c124a958f9250b68f11ec10ee9d12a10da39dcf6af0c1b083fa1c6f4a9294f49e87b879f4ee9baf82748d929499bca4586ba2c2509293ed8e1e2d74ba7cf4274fa1f487304284f69d0c10a2af37a56c31f9a89bbd4a3c3416d1e23c4d93d821dc9b4e8409f55f3d93c0c9e8eb4053243d4215e991324f52a559391f0faaf23e93c4c37977073f8104b27d107a89320ee8f077b0a650e21e7741cf6950773e9324f46753ba51ac7))
(k 7 5 10 0x22af744c88c8428cf7608364faa383847a35d70d0837b87789b1c484eb31a3eef28675a26176eb39907908f71763dd370786875a263ad328d638c70a310992a1a6360a2af777883a7493915a1bdc7b963878bb44c879cd1a0a7879cd372b083102af9385793d879ce562bc51e9b2789c3441ceb938eb0fa75a0c3ad2a7346b1cf72f))
(br 93
(br 139
(k 8 5 11 0x9544c4ac8c8f92327a0c2843961a959194d899fc2251a12ad9929ea364f50fea1a6826f394488fa347f4ad461b11044c4dde394774d8399b2951093ba6d0e1cc9d242445ea399427f3da3c4d89b91891c7d1a8e8256c73f9b542444d98688ea86024950d44475bbdea9911243489a063e0b2810daa13f83486d80a6c424ee409f4728ee7a8369fc9b86a250e1dc46bd47aa848f877879153adde9b09a56d4d3adde102ef1fcda0ee4d3be1a256ef7a91b80a24c6a3)
(br 145
(k 8 5 13 0x2a30d4a9fc1f4f5869ca9b0fe21e9b3b84dba42365e3dd078fa25ca424495370f2131f81a8c7a8e54d811333cf4d2e54487bc7c0a49a8906b89a0e09b2b8790f09a893d439ac23d64b0727a34495ee41cd99785140c41a4b078f8e91d2958f71ef07279b61e9b022a25ea1b5b27f4aa646387320640d477aa652a144893b8234924047d749dd368f18e25c3ba6d1e26c26c4dba4d22267f50b94508a195b1d326f12a50903254a112e1d9587d2070d4484d17ce93b8e52a30d0f54061a8f11340cdaa128a0da998e8c74fc488db3586a54fe1b30f11b4ac0c40d0d3e86ca649e909a1c452b2b2020e72b4a91f6390d6cc1c729322660e3949fc362220c75a56068911241ca18fb1111e3ea134902f33a13254a833a241f52ad98690d809dc86887a075f4abd51a7b)
(k 8 5 12 0x1f447c7f4d61a8917e3d48f9ea894686d3fa543b9ca112e589c1c6388390386a02e54485fc4c90d0c7592581cd49293d349eb114aa64638c70ef0d1074ac46263d4eb226064da3c3f89b3b83fa1e7d08f8da2606031a96368390740cfe8972a8c4fc94afe060da891467d0fa434f541c96953f88309586c3c11f299fc0d36e90891d6954c87d518e524a8dc340e6eb889b236483a4a84c4532954687d1d63ad1f21e758eb41c4532954d8868a14cbdc87c6ceb18e364a492ba1d1c496573524a17984cae7b114a9393651b86a34f72f)))
(br 117
(k 8 5 13 0x6344a041134743bbc40831a2e6f4aabc12af53d87b8b87ac8c91923112a336a1ddea7041ba451a267a8b84685b448369ad0f230af91c05de2bc1ee7b1145c2da724f652435033d4af0de6bc18870f5879ed4f234aa6c4f52a2148308295868f51ea95085868264c2f54187a8f574a152a63938f52020df271d3239e941425ea837784ae46952030d2226d4da7c4d90d40c9b4392b23c1ec8f398889543d63a54cabd1e1ac131c9c83a561eb01939118d86ccd65e9b4fafc3e9031d24c9172524fc8d1e559388f4684fcbc8f1ea4cb0448e022932f25e23d2f5f9add33508f868a774a0e21dea8d074d44c15389725e533d50eef418832fd0113e7d13e4789f23d8240488bd4990a7a6a7ae92ac9c88947868a3cddd215e8383911424538958890d2568ee97aa34f6c7)
(k 8 5 11 0x1b427e6d4c9fc419324951f0fa8f52a7d171d24452a09536cd4a50611b506bf928a510d1b5eebf0951eb437ba1e7623c1b5d24aa1c1b4b22c2749b44b9652a7b918e98bb044051214b35878234c680a250e434a1c3c40512877287ac1e2e4a4634f9390c649cb30107f23d3e45e0e9589d07b34a94eee911d4688128b270fe2051a80c8e1a2342291b0d222ef4390d18c80923869ee2e89899390d22cbd43688726d3a21c4798cea18c368d51ae911a23e86424f58ba2606a3))))))))))))


end OMA.CellWave14d2cf71

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H2_R9.H4 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=true→c 103=false→c 109=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 xlit11 noRed noBlue
    have hn : ¬ OMA.CellWave14d2cf71.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWave14d2cf71.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWave14d2cf71.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave14d2cf71.AtBit] using hbx) with hq0 | hq1 | hq2
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit5
      · dsimp only at hq2
        subst hq2
        exact xlit9
    · intro x hx hbx
      rcases OMA.CellWave14d2cf71.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave14d2cf71.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8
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
      · dsimp only at hq8
        subst hq8
        exact xlit11
  exact comp0

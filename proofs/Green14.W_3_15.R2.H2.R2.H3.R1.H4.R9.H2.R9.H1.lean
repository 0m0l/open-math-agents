import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H2_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWave9eb8371a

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



def rootR0 : Nat := 0x1000800000040000000000000000000
def rootB0 : Nat := 0x42c544044400000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 120 ∨ x.val = 78 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 118 ∨ x.val = 106 ∨ x.val = 98 ∨ x.val = 90 ∨ x.val = 86 ∨ x.val = 82 ∨ x.val = 110 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 100
(br 134
(br 81
(br 74
(br 91
(k 8 5 14 0x10f46c56e6a53de71521e3a443d5677ada261d2691d3153e43a4d32335ccc4ee2aa58f320e6b44e671f1133592520e89cb5568d84b48d9fde697a4725102c18a9230753dc4c89aad1b8f824b1573c6c305c21e57f131bc244da2614bb09124dc5e3e26c7f1edce0fe2dc6c33cd27b13948c693da24998c10b7238fa6e06a70da23e9319e2e4698fd55e633d7320abf08247d8220abf67d560640d1b1e6f91e61c35d4963715738c11f24251d60c7c808651228095c753b8f9405154f52647460b86670f0ee496dabf89a2c928f34962a41d0f24a4f9ae662aaab0c197b84879354962b1722a26cf326a7247497cce4a1ec5d17c816089ccce1f3b3b883cd42c8592fb044ee2a4766613f3383c9526183074744fc8c91c0606fb)
(k 8 5 12 0x24ca724648d970905f49bec4087dcad271708b9f31d7d88ec0d9e19f1b73afc98aaa39e4a475234ec929d5177d83aa4c499ed16b909f0f695a0e739d64a14481073ae4ea1f66740c957e2044fb2c8e88ea2e6d45887b6d173ce129360cd445cee6786b53843e06a73d8fb08ac6dce8b5fa6c4bd2623d1f11f2f79883a4df639c20f1f2f85f3fa4e2e0a78287b25e9379844cee9f0da938bcc48f865bed3e22efb49c758213c9313f330f34951527c7c24d1f2fa2d56d300be677d821a373b236d945975560411ed166d0fb3393e891264f8cb978fb9d853c4c9b87a0582e1))
(br 154
(br 50
(br 79
(k 7 5 10 0x26624a69106af8dc1c3e63e5788da0cfe30da6f717e34cb72fe7657bec1fd064948eadeaa404837ec0c5791722e3f699011fa92b3e0623c8b8579fe128323e2fd9f258db9c84873c1ccf928fb699050cf2ca0d5e3f446c0d82cb)
(k 8 5 14 0xb71f67f5fa4c2454e246a761b9c9887da0cbf9d87f134fd39e1e4149bafc244b6a75bc0c8a87581846a3c8d9158b9fdce33c42523659239299e7f11e679094e4849f7253fa0c7c88367841c5cb21fc7b61a6d62043c9f01619fc26cd31f1fa419370303fb0c8f3490f21e7f84b2d821fc1d4fe53b3c7e93289125539ed5edb20215539d371f5887cb6cd3304bf99873d2c5bcccd3182304fe41b6c608489d460a1d3639caf305a6618b858c94c11b636ce73a8dc608d64947b1ba6e1209b80b6c69a1c879b31705f2b8f6af1253f526bf2022caddf60beb74c9dc21c7b15b6191b7988bcdc5862e6dc061e69043cccd31f0af8ee69133096db2c4d9fb036090f21f0111f49499c061e3cd9e9b1e66c8cf0cf8e96e063cc87c0c8ec6dcea75b91f126fb29ae71265f0e7494ea1fc3aa0c5f81b3d7e8b))
(br 92
(k 8 5 12 0x699842c8699b59614f799968b1868b9f69f7ec541846dc5cee0cb34cd32512c1443eb230df29c9323e44f93914f1b5ba44e610f4e516fd1077ea7c998919ae3e99448990e68a93370a7d061f2fd09f21e8bacc5417d164c8a7c0c7cf6494798d35262f1520640d6e45c83ce52569c7c9c90748d32247030b6f3358f911f07a3cccee4508b698739dc3d933958f945907164ee7f1f223c93b9ceed3928db5553275)
(br 68
(k 8 5 13 0x39d164fa45311822bcc18b8e7618879ce8153b843dda640e62206cf70853da533050db3f8b73687f36cf617d034e58620c9f070b65f65f0a7398fb1f65f4f8a745adca220a0b63b8dde647ca71e7337e9a45b93b3e4f37ea447e93322a8b7992311682b3e06e1969311e6c10999b840e3a992fadc7ca6e2ac7dbcd22fd5f867d1c1f68dadcab2ea91a484585f9d9a47760c544ada71f1b21fa83d247ea9741b3d6c3b85b8eeab29899ad83fafd061b62553cce2e45)
(k 8 5 13 0x2fc409dc61a4a496630508184c54658bf29c47b4c0fec16da6cd221c9916235a344ad4e41c430e728a2ea719e2de66734da046993226d0277060905a614e39ce620cee814d91715f093f51b151a823e79b0502b71027f0fe398a60c1619fc6094cd2a71f23044ad82db234fe8f0671ce9f579562bc73298ab1faaf125739fa9f8387f5fa0c588b12683f97d7e24ae73f5061fc6c956931fa7398281659dc8a1078b9dc1b7158b9874d0ee1dc8b30e9a8f17e4548ab4c79a37418b91561bf41dd5e30c61a9df21de0e1dc73a668fbe507929a422d868b8a7b0849bcc6dbeed62bc65a6c36d5f2547cc4578e75b91532c73a9d3632c57a3c67b9e4a4cc24ea59))))
(br 130
(k 8 5 13 0x27c27e4b0717e33c98ae51653931106cf92c0c41e4a22d9e0f3074fb2c26512418890ca44a9d5e3dc7cc7d72db2024f42c9b54e2721ecc19e865b0646691b389329032066cd3512c303cc3d4e117036c95741c6d9170f678914746d94d170e930502a7155475828b8f881a9c92a2e98916cf22e4963e4f44764b1f57b6c45b0e4e9b21e09f61c9c9dc3e46173078d8af1dc8da2de607b272898eb644754e51d16cf246489599bc7e061ec36a2c4894d8b9dc4f91f2e42a89157938890f6775c87626b71132473b8f88fc8c8fc4ca620d3e044abde65ba054e23c44d129f6191f16447d732b14f7b89d91ef797a3ef32be1732d9789dc963f13459254e444c1c93c04928226c2a4c4e5b1f8bb4c1dc8b1162692122a65b24b46d9169b67972e1)
(br 146
(br 77
(k 8 5 12 0x57d348792d97ccc4085bc1d0f1f848799173ce83150a787cce624c44790387ccca0c7e3a0ae3da441e63f1d748d44ecafc5481cccfe40caf9882ab1f58a0c8b8c10a31f49d627f11e872787b0f64387b8e984ee23e6596516e43d35ce51046cc51f8bb04738f399be516651ce5b91f087c069ae732ca22fdf2104610f630abcb73b84edce911edd2246db20e4315ef912747d01579075bc24405b65b8f946cc4b2751fa1461e47de608ddbd5f53739318b86974823cc33310e299fb0f21e4ec40d6e4f176d816de65f9d4989b23cce78d99516cf)
(br 59
(k 7 5 11 0xcc7dbe47cb9c8a9494ec23d63837dc5c22f1522e3cd5e5917e17ef3b29942c9d4d243c8b9e67cafd2241cf95cbf43cdd229b131f2fb13b1e7157d97cca47c1a5163dc4c08b34c56962fe66f31e61edce1ee26755cadc899338388723d1391855c4e3a47c8fac48b73899c1c3dd3c49906505171f7984515c4f8ea7f47ca4a3e22c6b3aae62ed3)
(k 8 5 12 0x11a5fa044763e43c6d9e6cf478b116291476561cefd40cf35fba433d1a7e86cbe5a640ce73f460b4c3f60653a78fd1fa9f83881a26b70fe61b6c818fd458cf6dd3c3f8cf908d3234a62361233cd91b2538ecad4e097ccc8a3a9a43a8696d9fc3ce566793e8d0c345b4d1e590f64c87b22849c5c7997eb723e1e71595b4cea0f28383cafcd6b720e44df2fd4f834cadb6b9049c24c233cb21ecc3538cf29e45d827f25e8b90361a9e4e304a77e84191f7c91f8bb049888785b67c0c7c99f1f34867d95b2364e7a7adc498c1348f933c917e847cf9289fc81b3d6ebf458cb34c65913578c1086af3f9fa15f1d4c5a6830f94884c9f6795bafd3e65)))
(br 138
(br 139
(br 166
(k 7 5 12 0xd30b16dccc99a4c40512282890871fc8f80a6d161368b3a8b91fa590b75f995263e469c04b916e69ac42dd169b3bcec8d9274ac224fedb089aa9faa5a049591b9b8ddf652c58cec44aac234b220cca9f0b13f8894685d234754db6ca61d4268752c9121d6568153abc9d843a9c2bcdb53a34618c353bf445b4e5e08926cd2d317e84c6e6e2375b1865fcee4ee7)
(k 8 5 11 0x8d58d64accc426c8946a0f4912d5567636cd30b7328e144cce8239cb111239d169b8d8d316e9f1368983e241fda64c51f329414c43ba76e14489b13147cca1a46dc7d138911616f419db84ba25a8fa244d8698f9951ac108f1dc2ca6cd22dc9b488bf2dcd311e4da341dc8f55562750a73489da0da61a56e2bc41a44488d51a1361b6419fceeb13acb6b2e91122342c9d5368fa6e09b61db66621c6ddbd3310e36ede2bc73a1e6e2033b998773aa6e82fd))
(br 121
(k 8 5 12 0xb939cbf0d323e99bf67a47d7e245124f14d6993b5a54d7ecac29e5e1234bd36a77385fbee7615e8314e3ed12b726c20c897389129e3f7b2789b113130c18fa9e568111e47c9192d4e4ecaf14f2f7e89da25c229c48d4eaf2da53c7d36db23e3a49e0d2c14d8c17085ccec4eeab1f7e81ed5e60a6cb784895d3c4cc999fd7e9316e988b78388313358c069f3b7d9dc1fe024d8895b86b17c359a68f5c8870e11669eb92dcee1565914e89a245b8c12c83db05125b29e3f8e15596e77969262ddce0d3998d3a09a4405361fd12b70be48906ab16e0ce457eae63e8b)
(k 8 5 12 0x57c23d1a22c99996c34dc3c578db4d89f5c86dc3c30d3e43d17130a7d65fab91b69b9db842adf619449afe2624e6626c692821365955cd2656088329c58b4c5cc3c2e8afa68af6982be9a592251b139789122c4d972164b949b0c618b94982e68e9321f3ba58a4cce3f137ebe425e9b61a3e2831f69870889938772128b97d34e9898b7213670c37eb6c2256e3f55d5fa2c27d6e38453a6efd45d063643c9b2ba89afc4089b236bf4583fa6db6c39db9c1ce8fcf460cac7399e70a0c22a56894084494e7dcf45391230cfbafa344ed12e16d85b88993b0ce716e8487f2de36fb4f85b8b773c245bbecee2bce71d23a6567503fb2d867d897b0c74a05cedb14d848c17d9dd3723)))
(k 8 5 15 0xaf4ec9b2268f937132b78d8db13229e9a67a2e5e20e67c6c535872719e4cc7e76e71164eca72da89921809dc4044dc0c9bc7d8247c29cfe8911b9bb3d6e8b3492b84bcc89a3e0adc4d6e183131fadb9dccc739339d8af5bc6e83171a64d9035b8e91169b13e4588fa7c8ba2eb6b744884abcb11169b23eb767c7433c4ccc51a19f3d7e87f19efd2787391f4dadc7cafd160c36126441a638920e7cbf4ee2bc45a9c67adcd314e2bcbf262cb29e4e19e8b5bd34739095ba64136b798867a2caf968cb1ce41c25328d0bf6784dd4ef318630d4ef934bf4b241c45b3c83b9c558a75bc8dd239cdb13c771ce991324587b212e73badc838f9458e922ceed310799b857222c69936771163bb9c7e89b97b6cae89939c2fd3b99c5dd307053bcd6e26c4dac5b645c29e3645db66974b3eaa75))))))
(br 121
(br 69
(br 143
(k 8 5 12 0x1965d1bccc25e36fd44c4ac9ecd41ecca4ab85963a43d9943fc14d2a70e1899fa1a7253a4a3bf62a3f5f220c709fa771c23847099cb63e47b225fa2f0fa2543694144975a61f4957097e7eab04dd036796429f3d99887679954e14e82b04cf40c658cf908cf74ccc15e6f3f4d89140c4d93b9eccc7086f6793d8ad548db9d1305535873cf59615d9f3f4a8bb8a78ac84e90779e86f73a5433a7f1341512b70db3b88724dfa5389bcfc69869cf4fa1a6929fb533ba5c81a9cf61dc934c8fd34c7488d0da5f4c9fa9708d3f52f2b658749accf12a3a4f91bcd73d27e77099414ce53a256eb9)
(br 103
(k 6 5 7 0x22acb25421d963f606a719699899a4c821b449b6e6a2253d21dfab927a9093b20b3f818a39bc909fb372e62dcb4a3c0e36b7)
(k 8 5 13 0xc14bda6cb236e709345da63f52114f7e9313fcde06182a9182b718216ec12dcb4305fb038d8fd1fc4bd132273d65ae454a26ab1fa3f8e744ade7f01029e5a73d3ca78a73f9cf172425389355893093bdb2d732f698fd11aa907ec0435ae495a7adca79524b9562acb72dcb44184acf56ee78d895089b8682acbf5210ba49aac12ae78d8ab28e57e7a8f89adc4ae42565fa2dcee498e11c27ec4c7ea5f3d1a67ecad96b99fc5413b97c544b825e832f6586f47b4d7229c9327f2b5584aa5c7f54bdc2dd3d4a897a54c31129faac2993626d2ab725e25c7e94795cfc8a9326f558e95b9dc2dd2a939692f07f43a5434b0c23d86b929e2d8989a5477dade762dc6096e6f16e2dd127f81825d0eb92dc5c8b90b9618dd2f2f0955b85bcfe2a29d827f0d35c9155ba3d9733)))
(br 87
(br 59
(br 146
(k 7 5 11 0x7b07d90aa483adc4142b9e4fe4843c97e7f988909fb2f1fb474b8d3137211b6fd3dc0444eb64bc97ae35b1075bd1e420d2b726d224fc89923412c7477e92b41d172133f0ca5b8b1699099f90cff1525e9c8a9909fa083aa9fcfd81882c8e7ecf1137e9213f5562444e642971213f4f67d4d87e9ec4860e3f52e9b81858d6c90a6b53273630e9414f74f2468aceda62ae7f1f)
(k 8 5 14 0x2ec54899d444c19cb7a5c8e9a194bb09113ad854cfd9efb0f9a3ab622b2f4c6024e53f8fc5c2ea3e2a62647c6d8be9ccd426cce3dd3cfa19e2a6264aeaa750e129f23a6c54ada469ccd61226b012629ac5491865aa4e6cf7dd5c3a96e708e90e14c899aa9d45b8bb15a084be024fe2b5b16e54b3df7211362dd720b75cd3e0a2fc5cb6cf79a837a243d9c221136e98aa443e8d2408650db33a7efb1f59e1d46512b22b236597c48d3f242a9679314849fc8c6d93f9097f4d8abec4c62a11355adc5cba12b8ac5dd220a3ab2d327f0aa4c92f47d9e20d1f19633db61ee8e282a39328f9eccf3ed54ea23eab202db9a854d6c2247badd8c3d843aba431328295bec1bd1f15b6dcd6c69fc5e2afd))
(br 109
(k 7 5 11 0x9899449964478e95393b3ed692767f44c54478a73fc94449174951e29d2224a6519e7d2247c8551d53223e4a593fcd497a761ed0213489112590898fc0cfe14e7549481c7e429b0b93a8898f89dd362ae111b9a8970fa7b3a85f9414965e9726a898083aa4b2f24b1b678bca029b136899f29da243d8919e87ca6e82a749412e7b53d1c4d54144c5e2afd)
(k 8 5 12 0x1ed2b25620e7320a7b699f42e88badc69a5c45d6e6f5587f22644e03151a7053da240f74f225fa7091f11b80a2a20a7d8f9ec45e2a8f975a68314e4fd9e1849e9cc6a4947515c46d9e8f9bd6e20a7d3ec44be4414aa558417487dc044860b1f3ec94f64ed1f08344984ba9b09b4b84c4834688d2a87ebee77150d3132731a87f1a6735387f212794d88d41c940fe0e0fe84b2d3626c3cb3d4e752c849a3c958bf0bab17d9fc8497e830fb478754188d107211ac1c4947d93f92c84fe53b3cca256cf04fa9858b2e0e05b95b2d9e751fa2c521a084bc869b251567bcd4faa9)))
(br 63
(k 8 5 13 0x84a3c6184b9093dc943ec7e0645425dd27529e16502194973bc94959987b1826792333e4a0facf3bccc95b6a6c20a594d8fb14cee122fb4a8950da928c14db2c4d94cfad31070bf4ba645f9dc2fd092ea6c618c34c8f7659f4ea1f632d9e9b0cf3e57efd0de47ca0ac536c109330c478cb24e125113b46d36cf5882eb3c4d8df1f13667c0d7f25328989bc658fa0de6721233a6d7f251153de8224df2c14aaa412b172d9f60ee4ccec958184eceefb0e71f67735a248d93347cd641c7391f8b9acde22e937da55a61ce819947da3c73a0645c73c5502896187d9012b6a3b3d3f8193f1a707131af8999f9b416e425b4ca74b3e6677091c1e664962a0d70719e7720ed37da5596b715234c43c6dce08799cad9624b4f0f64d6627ba360611f8b9ac449ce81b0c918959eb2d6e2a43d8e1b2a0a089409ec9b34c7c95b2d82a7)
(br 105
(br 143
(k 7 5 11 0x20c484f725125908ca609f5629b1ee1d4b685325643255883ea542eccc3dc9572971021762e0a637a6c37a543b84a9edd24fdfa7d3a87d07b3784d9f6da13e9e951fa2427b256da0b63f52e7b3e9de4aab0a637926b70ea0fd9597d960d6816088b9ad6ea7)
(br 71
(k 6 5 9 0x12d05d999ee738e727acb4a856e467b2464564a1ac932764bbde66cb3bae44ce2a0b64f4fd2a4ec6f3ec4b69e9fccceeb7246534da41e428090725b4f4fc3ee9e9f9de66a9)
(k 8 5 12 0x3d952830833dae4ad8cb998609f460a1d529b08361892c85335881b4c34197436925ad9ed7297077928f61d421edb2565aac61adc24acb4b87b499210b961a5c49596204f69358835b0d6e4548aa5626a7d65d6c2564a935597c30e5630e2a15625582494ab65cfe661f4c329f2b7b8c30c3b7c541733b61bdc4d8ab14e5a12aab65ccc9e30c5c9f44962a7bcac20c3d9fb258a861c85ee1365d1373b12a35972cb9993d2e254499254bac424ccb3e8958aaacbe304e70e61cd360ea4f17d0226c8760b2d4f2f0276972eccdee1d3338b88b84c54f03095a0cb637012561d2a73692b4edfb150ab95bdc4d96e4947b96f3b4d65b33a78c112d1ee8aced82a924a4495249aac8a8e74aae65e6f)))
(br 75
(br 126
(k 6 5 9 0x1a41d4d25912b2264cafcea7d1339789b24a2f9f4899f87cccc0ee7b3ec963eab25e8f93d26cdbac8a69b76d9991f81a9c998bf8183dc7e2a0e43da425517f030bf499216586f4bcbf2accceeb9)
(br 153
(k 8 5 14 0x1dca71961de2ab903bcbd733526a485159289a9873b5f8cb132bf0cb4ee9b1517ba992f2c4ee4ed0330b2fa6c943a9078493b1d5ee0ea835fcd4b22642436d40e9b250ee8489d894757b8268b6835fcd4fa32c9285d37aad2aa903ad065e3e461cfe5a8f8c30de619a44969a7d9d93f9883b9b6cb3a474d549d8749d60247d4f1516212b259e4959f55240c81c7d024b51f212b13bc9433d1f5387cc7cb2b04de95af8619633b0c3988fa30c619565b2ac941f67611fa09bcb695b686f186b3afc928cb4070259e132f13d8f8496132f0fb1f65aac65860d4c60cf63ea79aa6c5381d55236d4f353e83794ec14a8990ee61ced72e1)
(k 7 5 11 0xcb38427f258f9c2ab092c7e36a912a36d565c8ab26c4d582a93e84a9569b0b251d2a19e2e9d6bea9182e111a3aa723e5833584d5c53861ae4a78a84f532b99a8a730c559965392f13f65da5874d0ea4a9865d0cb2343eb0e6a995482267ec31731f709b430d6247e0647c47d573fb683ab0c619743ea64618fa0fa5b4394747e3633d1f81c95521865d265c321)))
(br 123
(k 7 5 11 0x67ae447e2aa70cb40cd41f34d9a8cb1974d0cba6cd49e106cb11fa08cf29e6b2b1b853cb3594ac9d820ef675accb4bda2a304a74acc43b881c6c95b2e9a21ca721293608750eb594c91f353689917429e2b4d132132abaf9d44557e61cee42a9)
(k 8 5 12 0xe91fb2511eb71364557e588cf1d5575496e5b16e4d429d36959e84d91ea9136b711ea78a85392a92a6d9ee71529991e3d8a94d837956b712aa991a67aa45597edb2664685faadb65b9682a53612a9b1375b9fc54cf738b733c5496e2647092a369f55624aab2a5373f1c2db8f99c4ce7e13335aa44c8c12a61dcb73347d52835f87eae4bf4987b304448fd60c7c548b97eb3d4e4cc99afca70484a396e46cf0b71f43b2c998bf26676935b85bc6c5fa4afd17f21051588c12a460d7cde20e929e4929857f3312316c919e4195223ecfd622c45896cea1826f1dc095a0b04de5b5bc7d3703)))))))
(br 101
(br 130
(br 97
(k 6 5 10 0x43c4ba1ea706d93860cedde194559b44991e304b93fceca6b6ca68655ba2e1f0102dcff275391641d3ed901d53d53b6c8b13d6d963353f860a0cab2e5def7)
(k 8 5 14 0xe934a5c70b3c5c89cc0d9eb703ca5dee4ed238788fa5d2357881a5d235c9c211f235b8db22c8fa0f0f21e3bd0f27687c7d2eab11622d1eb7b5a6481a0e06c9f60f5523f135788fd2d0723f135591f20e57cc45c8af678794f86ca7c5793995b3e07273f85311f839032470f3d83fc9c91c3d9e7d2071d19e33c9323f2387aac8090336e3e5559eaf4d83d8f3232471f11f9d9232d898c8e1eab19e4e4194fe538e89199e9b3eac5de0efa5a36262ef87c8c6c87767c0c6cc4d6e4ec3fc8c5b9238987d25e9583b643e9822467d2985792355bbd362c4ab83c7da72513626d9e4f559958ab11f55b4dee1e415393dae6a652461ec87b859e57cac2a7233063e9b8184593e654ac4b92b8788b43d82e104f6626d4f89ecbd1f55b4c369233289f2628b9eade26a7))
(br 145
(br 146
(br 105
(k 6 5 8 0x6caac9983ca1ca7610ab14f333c8973eaa441e661fc2aedb078f8c11ce9b22b2b53a5444cfa2c458a1c1fca31f163333283fc56569f2ae57c753fa2a2c51d1de536c8b141e6677)
(br 63
(k 8 5 14 0xa719e33e0eb710f67a56b9133499362be267617d995521077d91499aea4fdf6654f8fb20ea3d7d2a234772563bae42a58641d6e4cd3fc1c24ea2541e6ae30e7e5109b9f89b77c6c3ee7e4f9de3bc4f94f060faef60ccd0e4cc26c9f914d2a0db477a364fe831d1025e4e708b3fc1c259eb10752837719e595b8cf58a560a6cf29d36e919e33d6233d5e57c99a3a6788da66c347ac447abec226b0f95858c3c2c4f30307958ccd36db03dabe0e4fc2e5798fa1e0636c6d9945c9442aa661e4746ccfc5883b877498f333b283b83ba3ec3334c63b0f12d0a6b12e4f23669b07af90f14987ccc1dd37019a83b8550ee4399495b68790ea770a3b0eda65a6d84536a63ba6ddf4b)
(br 77
(k 7 5 12 0x30bbc0faab39e7e39eae6c897c1e66970b1439de21c4aadc3d8515bbbcf23643d853b650f1f1628ecce7f0325e3a56e0f267133b0cfc3ca3f490dbb4d34a236cb111ab73a89f9d44b89536cce7d12a7b2664a87b23e7d24e7e1f4951ecf395558e924d9e4cccf266679566113333d62559f4ef0f03eb3d6256d154782056e6d8779b65355c7c3da9cf2af)
(k 8 5 12 0x2929f14f0f07723ca78799c0ee5b47d729723e8187723f1329abc9fa3e36d1f206b0c06ae40d222c411f8380a3edb878cf40429db633d626714e9799cd44fc4fe3f1357a361e447d2e83aac40d62cfab825d9e102b14fc0c25e979ac1e66226af12a476269715e2c607356c853a5c8992a44c793baac558954bb3c33c3c94cee1e5134ba4e1ea90d98987b81853878871b2679dc4787b4f903122993b994a999e3ba56c21334391f3dc0c3665aaf83adc99933bc93526b4bb4933988971e48792e21c6da6275279dc5b89311d99a3e1e2dc3cccc1e6662467eb1818b10f29f9ed5e65256c2ef))))
(br 74
(k 6 5 11 0x24d9f0f069ced0f58ccd83350878838dd6f610b7b0c7d152e9151630f60c245596e0f6b78183badc5baa4fe24c41e673b60bec0ce3da3b3f206b77486508aa7a513dc3d82a7)
(br 154
(k 8 5 14 0x8a9031833bc3e022ac5bc0c8089fc065e6d8d99eabdf611f3d56d862026513e39ceadb10369a1d4e2e469ac44bb0c34cee4f50eb725e1f67b0f1de979b6077a6d627d9ea7e2e42c67625d86db16e77479d6662bc2bd3edb0cab111e33d5e698cc6d98636d07034d3e5107f3eb3d636199cec99854b0e7a2bdb630d0958c3c434d0699f66633e0e0699f433c1d63339d8c321267ac49ea9e1ec1080a670f3b9338390123d5e4cd0716e7f2369fabc5c8a912661bbd1e30e7f0f9e89720e7f438a72ac5c90157a3db699)
(k 7 5 12 0x43d33226a9af9df3111e39e5a0c34d9fd525d127848db4ce62991f6132b799858c3c47b3db654a826513249c47ccdb683847ccc57a64eeb91625c877ae4122773fadd320fe9b36d4ee9070d2cfb9e90f4d824e128f121564cb3d07f2e87f29e1e9b9f8c30751e69aa795861c3c57972e11ce20d6230ce74dc9db629c57994b707f266b19ec9c39d4ed34f8c13a43869a535cf0924e33c93b0aafabbecef15))))
(br 142
(br 74
(k 8 5 11 0x8b4e453ba42dd1653cc47491f9285bc0e12256b945903226ab5391314ef7989ec9587d4f822da72b438a74ec0eed399c9419cfa1d33f398e189c3d5697035a4cfa1443bb4c9b3ee7626c1b676d343833cec1ddf66d549131368727d4ec11ee496360cb1b7d8f713645cecfb418ab23e939ee87a2c9c93d4ee1efb49817516fb19c558ee1a5367d0b12acce83069709de136b13e8fb26c92aad527317216f3724b0f458c11833d7da4e6622d250b0d566609f3ece67e7709745cae06cf)
(k 8 5 13 0x2a484ac447d6e99162e909f2655e116875b91312f7dc8480d5c7d9872758844d3eaf1a64f9419dac4a094e58ade7e7b1f64187f818fb2767da0c3a433953619dccd6246c47d173301b42e90d163fd8666fb0fe47d0f035bb3c12f333b84ce367d899cfe1e999e8134a6c307d67abc4ed064ecee69aadee4e4c16d833c43a9d824ad32590cf29d8226e7239d0f0c1055ccc6ecf29855ccceef7b09f4aa23e8715e29cac9592cadcda990499b4f74cb3ccb35103808162b79fc0ca3c4db22a45c869c4d569799913226970ab9982ad2f132a9dc7d25ea3996c2364586265850360cce562acdb3042ddde4ce1e93093ced3377855a9a1dd833387cbd3643c7d92746db646db3530b1b08b11f5f62c44d65e9b0b14dbbe7e1fcb706d9fd622dc39ac4eefb47ccc2832b9f9556dc0d9f25))
(br 115
(k 7 5 10 0x1a63508f39b3c41d221269b34ccf3ec94979138783f99e8f0953f915102cf39a6e37090a79e92627b1b27a8b6990114745827d4e21f4b45d367b1589adc4aa6a0ee7527a4acbc4f6369ccd61221e9341c499b67f4c91319f2b07324297a99a70792ae495a0e43d3509387c1c26e3610f1b9a90f32a9e7a4944ee1e978089b1351373b879fc1fe36a7159289368b0b113b2e9fd361633b41aa62ac3)
(br 112
(k 8 5 13 0x186a70eeb7090bed3ed306cc9df6af26613f3333d521747db3d6e8b0910ee33d174123e4b666b94c9133ec7d8872719f332674112e44d4e7d19eb9aa9d419e8b0cf7ddd4ba11f8987b87a9d82950c3958b729a61aa6660da61a134d04f94e8b99b062630caf25414f2b618a799d2c538a76194d99a6e1f1523e52c7d9872713e6196f33b088fcfc2de3f33a087da66cf20e67d049e8feb90ee49d336788fcfd33a09073e87f5cd54ea113aa867dd5f65d3052a2e434d6e3f5722dc7eae61e8b13626d521d46d36c4fd2d72c38acec4f854c4ba7e67078f8b9282ab0fa2bcca4fd3b99a7e362131b3ec304822c30fb1cce5e40c8b08b8f867a2e36b712b26e0647d567d0eab943808167c3d4ec14a83eaad1b47c4cccc98bec5c89915efd3ac0c47e062822659e8f9f5564cc99266775cc3db735)
(k 8 5 13 0x23c58a3e99c4c8790f21ecf5cc942ad2661a669b15e92857ac67a24c8a91525d573330d372712a46c55ceaf7678849d5250ee934b84cd9e755888f2543a9dd72ef18220c55899b0d4d9e52cb999953183338f8559073d23f2513258cce362bc2a8eaab1336314155a0c8483ba6556930cf27693588cf55ccc0ea7f53b0dee4dc5883f9f6c3330fd99c5429d868aa6214ec34c6c3277d9332623eb3caa9371f1728b1721fd5e14767abdfa758188a8fa7f0fe3f2663a901304534e6cf3e87d1fc7561a6c30e560ff0930d82091a6b0e2a8f0fa25cd619efd81abc8184cb3d2629a454e67fb59014c43fc551eb90553e867c94fd3b93612e7d19c3ba647ee0d260cf3ebf43e8399f52e9b99aae1f35))))))
(br 91
(br 129
(k 8 5 12 0x3d9dc2e63a19e1b5331d9d8c14043cb3df6bf0753d8cf13349e47077da543d8c121e3a29e46082cfcb6a76c8e11074ac94a78fb4c27f051f648d3336a1cca5c80ff3f4c4da80a66655f87f1b47d898c757f350964fd3f0544b0c4492a2e4959a8951fa43e7ea6a245f93544b65ce11253ccc6c890a9d9f1b14e2e57f351b24fe3e3662627e655fc943da261b50f60836c3e7e7091b12587cfd9e958e8e930487cfc448893bb64a39274e6aa5342254e92b667ecf82a2ca692748512277218e9211256188753c3e460ea45b0c9aa0aa70653d8811de47256c8afc942c64a7914b1d2a73cc3c3a54f3f2461de65909214ab84256722fc5f90f250ee554de9560c766609fd2d8270c7492c144088d53c8e3e9b)
(br 105
(k 8 5 13 0x1dcf90ee47e0a23e7723f2329c946c847b6636c30a09634f0fd9a8b996d2e2a1532c4fe9506d3b92aab8fc5c2acee23d860ef2521c37aadf224c3b9bdc21418fa541bd2aab4c62f3307b41d2a1d53b3b841c898ac6c585c23ac7e822468f06b40a258609535c8c9e89e994a23ac6d4e282751fae10e98a85144ced16e72664a846964364e60da8d359942a4ca20a9f8087c9ae668f1ce3da56c20b9618d953a672f03d995873f14e57a7e7a0f6c32662ad4e4f0f69f11f2668fa555647c4aaacd7174491f0918f83db651f928ab999bc4ccd647d3355c5cee225172673b1333a64e479172768f9f9dc36a024953b29a979b62ae72669f882be43dcfc415f2594789cc1512d924e22e899fc7d171311e22a9343899cc447a4e3a12a449073b91d27d2733709270fda794b578899dc562efb)
(br 97
(k 8 5 12 0x14d448bf498a38829b4b28f20a896cc4c13cf60b62e440afc9f49becfe1fa17e652262b1345c9c2a48b8a905454a9840a6e4682c06921129ed2c3a8e140a6c3d92f24e97a251713738810ca9ed2c3da249b09345c4db21a4b91cf53242ef20e4788b4d844e628b32821a268b44b640b9a6a2e0b011361fc97c5d125494b13627a6b5cbf45c85c9ac938b9132268973d3517159dc3c80a8e3f844d6d139688120e829364149b539643f889afc43e267b459944d93e40456e0b1345a25b20caa714e26d12810f644d1244c9b0a2bf226898aa2dcf1b1de8d8fe45c979173e626d94585b226655392313248cea276fd8acf5075c90720f35173152271d5f88ab04175c210f70a2cd73b06b22e6ad94493545c930a2504b28120245d2d77a2d3733)
(k 8 5 13 0x6795f1d2c91227b5b14e4d912730e70799893b3c45d12af0594d9121058ba255eef1251de8b8e6812988e9254396474c7d4e132d91058babd1212553c7c41e12934ac3e4620a5907c9b28b2c81b60a599ea9c498bf1de668d87b4e4495f2bf11f90a664ee1e7722a36a4d169508bb65321de2a12317578230833922ee925a7cc547e915878fd8b9551f315999dcd945a2626ab08aa2e263bcab0a0a2556494436789b2a4448fd5c94c5c92b1370a2e662028b48c55860a54f945ccc2ad138792524a608878090c4ab848e91d87c4d173b3b890c548a9258099e9b44d5e2e480bbc163178ad2c2542569317a391d18323808ab17f1748e2b271228e89b2e45f9949567a0245e2b0f0951dc7cbbcce19e652e49293b9ca551623c349258e867c957e770da1de0e19f1d9c8cf2627cc1e4a953fccd26fb))))
(br 105
(br 96
(k 8 5 11 0x77b0cfe0eeef24e1de7717999a455cee1dd39828770db033ed2b1d0499be769187722e953f8839dc0eeef9aa549aa3a3be47259989fcd4779fc25af91de8dcee6a92ccd867d23e8d89ec048fcbc3ec8c8f8de9fab88b91e650939a8fac33688ea2c49d3424c7d7c88f12d92bbe468713e23e7dcbd16e11f66191d1ee419953e2271d254348ee7d4388e89570bec2563af737cec8aa6a1dc779bd2b1799aa43691721cfa247051d33334895a7c3867b05898c310f232568ebde0624a0d32f45a7e3ea7)
(k 8 5 13 0x6f0de971158ba7c438e720a6b37ae44564a41c4ded3158babc8aa2e3b899a3f1783837c7d074d90526647e0a8ac5d12ab041c1d0248d2e22a834f923246975c84ba2a9f579072931520e47d230524b1d0b60eb1f40839a9d1f4f85f267573bc8d565312a25457b9d052e82bcab3e9dc55a543b92a5d3a8489b2fb1861f4af6cc8df24546ca46b11238faac919ce7792892c4c2373d3eb9c4bdf6e10ee89892c4df2ab26a4963e22c97be62ab97e92f24b2324a1dc9e9fd377b0ee45ae492a2a4963a27e80c960aaf03bd3b9fc7d2247d218e83bbbd3b50448c9646ab749ec7787cbedb2246ef73883892cd6467b22649676e71de3be461d50173a9c455fa7784ee571345b0d7222b25091c94ea54b9c3664a54a4d5e8f))
(br 97
(br 126
(k 7 5 11 0x3e43e516650ca1171370a0c3a8e1329150fe81995829b10339c819cf35328351073e666390e71652e993a9f40879999c25c3a8db07266672d3eaac4d426cce3d9d44d96cfa4d51725689be5b208f4f61f2b13f27ed911f154387507f47c55b71b73895901738976dcd606a71f220f175f87b132bf2a889cce4a22c67070c4d168f06745a4e2ab9)
(br 96
(k 7 5 11 0x1072aa4c87a0e4551743819d270f0872c8cb3397a6c8190347481a3b339290f25641d0335ccc81bde6a7d1262366520a426028ac3c8a88d9fc43c0ccb334d899923359fc7783293335cecfe0ff0f49b6d1e36c24e4e878a6cec96cae672510f5488f6d88a9690f4989b1de24b339fa1e07353eac4999338990517d0f0892d8f733cce06a7)
(k 8 5 13 0x559f441ae43dc8ac3d568110f4cdb639cb125c9f4688ac3d334d89b266474692669b2c9fc73a9dde1f69f8389f03fae67629d0f28e51d15959fc8b7389f6ccd4e18da3c1edde1955243d017389f8971133370a4e7dd5429dc30511e17ea9328e1102262fb43a9d13356c81edb70308b5cafc39e4e81c841364673c3c5491d48e073309f938bf12f958754b9f44590644e466554b664a2fc3fc9c8285f9366af71121cc899383fa4aa7384494fa22ccaa92185faa45f93153a266ad921232822ccaa96cb9e364d49f2ac438754d5253e873c84d941aa60e99)))
(br 85
(br 116
(k 7 5 10 0x2773315e44c5c0fa53c7c25cb66d94c33a4e1f2319e1752a8b84fcae3d8939283d9f52b0f91db43b91233d252b3158781a636cf09b8dc94448accee5e106af8dc562efd12e25e1e25467c5d1d20e3611d8f9dc4fc9fc163e9722e82a262633d5907b8f9179d87b07729cf7059ec3c1ee7e27e7590843c7d3d87a5e46ef)
(k 8 5 14 0x1f49b27c9289b27d5e2bdc27da0c0ee4ac3c4149587b863f230833b8976d8cf26667c5c838db7c867c5c17f1f89be4eb2528241d0e4ce2e0ef0733df64ccf933db7353e843bed1508b1dcfaf93dbf43dd0629c48d06a90be6794eef2c833db66724682a5c80a0a1b692a0a538f9ee0f32320a474358f31f92c4d2e0bf3525705399dc8387797907969077b8ef11d9292582c4c496821df351d45597b6d2e9324a4161e40467b6dfa20e812563f59edb4990f236ef1de829e6461df2524a82a5c7e91f779ee26af3e8db25e8da462c31b7b87d6dbbc3e9416db846c8f70e635b66ea551078f9176c91f4b5c247d1377c151299))
(br 109
(br 87
(k 8 5 13 0x1178ac8c45e6a48c973abbce10fe44c899edde24c56c9b1fcea4b60b230ef26e4697809171268bcac87a2e21f2324ebe9b8ac9477a4648ce14b8449fc82a6b0f39884c8d350d6246ef3e93c828b94266b0f3d8531cc48c9ce11c355070a3e1f359790f1237784fc8cfe7b2271f1260733e9feaacf92a642070192880c151226c46a647793787c152e2a7270fa3c89b8ba4d9e24f2f29c25f278789b136cf49c5e2ae90973e4ea1369a9d44ed3581a269726a8980889136ad9bc23e2efb048a247ca9c7537c4c086671ed361ed1e938a88bbec4bdf7530f6494fb45cfa93092c6c931127b9ac0d9efd)
(k 8 5 14 0x19e246cf779134b83e9ce455269b8784b99e7f19eef8d8998694fbbc093479a48a10441afcca12643e2f0919e117499b66b1d4a8998938789393afcfa7f1174092e25c4a1263d8efabc9c47848cd28f995de19e1951f3b8bcccfe55c40d2e22e7733c943d89533dac3e9268f87a6d820651f495a54818bf8ba0cff2724a48c9767bbc45c8bc8e4e8191740d220cf8ec9449a066f11f33e4a7d8791721e8e9152562ec10ea970ef478ef55477a3ceecf99a6dd2b10f64e51a254a7225de709231261d59f3311b5391b67a364a2467093544867cd57f0317ee717e12637678cfaa845c7c43d9e939acbc1fc95a9cf640c81a1f350fe95a072767c953229ccf14e29e464bc9f22e930bf8bd662a0fe4aa4c2fd161fd334ad271767c9c27aa73d92320b3d2471b0774992b3367bbdd2b9))
(br 125
(k 8 5 13 0x2c48e962c11ee0fec1589dc1f51ed91126ca9c4693b33dc24789f0decf227177eabc81889bf433cf7035c8255830353903182305f2305154ec7cb662e11ed94cc8dc0d9ea95fa2c8b83eb643fc8c3e9fa0facf40abcf622ecf11509dbbcfecf58ccc1fcee4055f234786f0ba8790f8bac420cde10248cd27f58ced0360a6c44ce1419721c23ea7c4dac43c91533d2ab9172fd3d857a0d150ca4aa2f390ea8e8d98b9151623bafc5f8bf67cccfe45e1e22ed922aa957c943a84fae444d52af8bbf51e0678cf97afd16b90154f6839f50254abd3244c7bc54288f94bc9e92b47c759e9522a26c1ee8e7f4a90f8bac58293)
(k 7 5 11 0x7d57867c95720eeb924a3e9727b7e9051055cc8dd2035c1d025fabc21c3a9fabf3bae53212aa960895474709fa4159ea70ca33d823f5cebf21e8285fb3e36749fab945899c0505082ac4f610f339c33360a4c3e8750f3258f95e1edd21271f13f49ccc33882c94f629c33a4e7f0f60c8c3d85799c7b7487b6cb9d3703))))))))))
(br 138
(br 116
(br 139
(br 105
(k 7 5 11 0x8fadc25f318faac358a3808fd9babc1e65d57a0ca7a762c4ea2acaf15e898083aac4af41a6c8f8c173a9c588a32c5ce4ac5b9fc4296e6f828a30eeab090c7d578b0ba47c855591f2c56e6f83a542dc5b9fc4bd7305758892763fa8dce8b1064ec8b5189da0ca72bdfa2569520c41bf5d69f)
(br 77
(k 8 5 14 0xa4bac60bcc224653f9314961e4cc8b4acb6c7ca69233acd72505393380dcd05a591f263259f8afa1e14b221eab0de5390f494e6af9088b4cc2bdfa2acaf1570f1a92539c87ac4b2731564056323a4b6c558b746851b6c29a4d621e68b16279a8c58bae3e10158b6c438772c5b6a39d8f3287491222de9b2f1d62eac453dc55e1e6af214579078da8dce8121e4cdd620cf3126675596e26679add161e71f39d4e95)
(k 8 5 13 0x4188529a7c58d0c4a53b4fbf41a441abd3e8d26e4ec9dbf60ee7051abd1a28cfe28d6e1627f2dd2a4fc51b9d161468d0d6b716e9583bcc17e9310249abe1e146891469fb9c539822bd13430e6518a314e51d0e3b052762fe922765eee693058c8cee44a8ea30f3f8af1dc286a357a242988951851a255f0f4681651e7326e9da24a708f398a89cc40a8d12af7eb6c49c8d878537e8fd5180ce9249d2b9dbf4a6895c9e7646a3d3e08d47902a320e9f58841a7c4492620e0e8d0819b92627d06fd57899cc54920a3cd1622d1e28d2b4f21e4be6e890be296a3172934f8934ac1d6eeb0cf5f9433acee154a740891123490ee2a94e811a8aa837abe86db0afaaa051226281126954756eab)))
(br 109
(k 8 5 12 0x11d1ce50cab8ec7c4fe3f05156235730f15e7583cd5e6915175ae67a17e8dbcc5cc8cfe1ce97c7c3aca7234d89b49c5fb3c235729309346c4c98845d8d37291722c4b94681a5576d4dc8e1e2536d7ec94798b128d1a47447d572303acd32f55962f34d844a8c738bf4984bd9e935c8224b9459fd472711d9492957c19d266f5886725247e3b79101254cf5f55a6e1e27a1de9239e528ec3c1970f3b9494d92144aadfb3303f5213dc4c4686f3fbcd5e15e414fef39e88fa5eaf39d36a7)
(k 7 5 11 0x1ced310769a6c1fd263cda6b907b7993369aac8e88e9fc3ae0a0db2f79b4d724cc8ea8d568b1ee34c2e5d6fda7a4a9f1e63cda6266eb3cc73a3a4a60ed35b847d6d79a3b33558cb21e9b23e67aad4e34d1319640465aada6a74f8af89b87bac69a662aca1a66eb157139d887b3c8991387add971d2264bd133a97ee716ea689b9793b2772f2ac7f7bbcd1721)))
(br 92
(br 126
(br 79
(k 7 5 10 0xaaced491166b0ca4edff2523e97a6a2be2f1b146898f9b5851cac4b92151c4d26c31356193b829212424ad871d0f305899fecb10623e6614b51cee4a82925106498d68f13b928339588322e3ea38bbac9d93b30e429a893a8c24546af0f20f3275f8a319e5390a4e2efb)
(k 8 5 11 0x24d3b8ec4c10f3b35bec12e6647da649596ff19e9f9258f8aabed25b288fc052597bcc2fe3a226cb1972b798cb7fb0c4692b618eb3b8d303fd3d0ea30a4a8e5642b0e7628ceb16e21d46f38f8358e11fd47731472b1f6bf49c5c0f72b618895185fbac4392b53a2ea38f88fd6428d0e67d2428dd60a375d26571711a2762ad9693253b84162eeb24b13051c5e561863ba1e26851d62432524b336982671323a1d461ec47a9f3d11343cf6651139e96592a15873b17e1ece628cf39282666561c3c51afe26930a2415264150e1ed122fc45d26a3758a72dc21c6b5bd3c9e84bcf6a28979c7d16f9))
(br 146
(br 109
(k 7 5 12 0x10aaf27ccb2fc89a6621ccf878a5a668f7588db3c51caba4f1b678413d96c2090e67c3c2bde646d5d47bae7a19619727197575796c4992365c3c5793eeb95a345797e2fc34a14187173993b1864acac77919d51e1d7171fe21f2347cf4194eb8b93e21f4d91cad4643c19f439ebfd967f)
(k 8 5 11 0x32c4f89f89a8c45b0c9da9ad30a35b8479415b9bda628269b2c658ff69cf516f30d34a8a391cac8790f978eb518799d6b711ea33b87dafcf328d2629f4d075d3d1f3b1ff1f908d30fe3ad6e4bca369879adcd343df52a1e452d2661849c1dd6b712a1cc8fa9b5507fd3e46795ba8d3f1714d15ebf7d8bf17f27758eb4686910a7513b37a549993b759fe776988b0ee21c7f42b4c9082fe928b61c4cfb051898775f8a3a559e2562eeb5b9132fc69a4eaf075abd1a16c4adada73b1232834f468a7a2d6f1f7989f116a6bacf329269cac5f91730ce61de460ff3bc8da68f1165353e5f8358f75f3b9230eeff2bc3da573b69c4d46f9))
(br 66
(k 8 5 13 0x84a8c51bae26b715e6991f5bbcc4f6426987cb4c7096e958d37cbce661661250c5ba1c4996ecf06b5bbccf923634de72b7d8b71e634ceb83a4c8792b42526a38ba540f7137ca2e44ca6cadc22271d18705082c7e7af91a62fc897dc5c90a7a1867cc4c4ee2efb44d34698f945dd689cbd6e4ec70b3c70cbc618898c37f9a443843d3e0b431fe87cbd6e18653e630f226ff70c85963841cdd638547178d897b4ce10b751c5c46844ade3ef912a678cb1866770851a247c86ba08cb61cf56f2179a2c2bcf632caf958eb1d57e30c9e92357bcc878fb67b2d1a30cff15e95bcc4cd965188fa2e435570867964c314367912fb25611a5984844afcde61c6cfedb)
(k 8 5 11 0x4f9166904997edb18649a2c1ddb619e77459ede61ac3da4489a56db1b6486aa9f659542bc9e8ee936d893459352121873b45bccf64d50705ade73b45b4d46256cf1ec3ed2b3fa5e4d52b6783ec7dc3e6a4f6428b3db6c3ece190890a02fb1873b1f68b9aa7d96652567c8e128db64d44acf6f328c469646d8eb8b8a306b51addf69f57836b4c3292b678d3799ec7f8ff1ff07619270eb48cd5f69f1498988d7d857a1f01524e1b988d95b6d9635))))
(br 74
(br 146
(br 105
(k 6 5 7 0x1f2959443e521b29647ca421f241e4e51aacb2690a314669107559762e1f6978ab7fc84758b79d8b716f2d2ec5d0f31)
(br 81
(k 6 5 9 0x8bcc43e5233aa5309117988f984afc212dbb28db3d8fb1e673917989d57e9b2764ee262be9dc4dce1ce5d7981acba409237904d9ecbb497c896adb7125ab6c8c48c9f8dbfe2eb7)
(k 8 5 12 0x849e69721e9329c8399625b2b2830779aac19ccb2c8f332d221e648d972b2024a52720b6e12246cb539fc4590f262fb4994e1d48f2147cbac1071f60897c250adb0851d66f41bcd7e45d315048ba1245dd71b23e4b434a471f2d82cb312ec7dd6f35586dc24979073f883cc61e930144fef38490949ac49f894c3cee44d2948c9193d97cce12ab65aa448d175588baac499567b839312464cdf207f7da12b16dd958239c6dcbc558ef2322c3d923246ff55a9d961318f9bc32d2249e363e453c852e174a18badb4a51775aac1ee76b179a6c7f90991844d173343d5622c259167f7988b14145c4c3ae26e727649ca76593b7596539d4750516f390909212f31477994989a2c73923bc923a4badf23ac7caaca0a628fbcc3cd168790f22c9b41d6775a4e2eb7)))
(br 96
(br 81
(k 7 5 12 0x1072631b116899f617f13a4be41ce43d2733209c24d87b1dc3ce4e32e363e63f3d38440a6e1223b3d0ea3da3b43196799cc9b7db6c1dde6165263d87c9d448e3e7b5391d7d897902db0f93fa4c97a3e7b2be70a7e1214e8124c3ed271d1f69f25a3ed09409ee6248c8b3ec91a7c89be6932b1028792d8481fcb29323b1f14ee7809072375d4c69317)
(br 135
(k 5 5 6 0x41cdb162cb07b53c8c3d8db7d843aa4b745c4c4da6632cb7459318b8f922f310f99ec75f693)
(br 153
(k 8 5 13 0x3e5f62fc9f26d2f6d8fb2566d9d59638636730738b2731ac7f9bdb639ca727d96971f632cea1f6cf498cb0bf6d927131b701978cb538fb5ba2c3288122c49becd63fc8bc1cee40445bfc8dbec5bc1cded31e6476aa17ef336c2776736eab1798883db6922daff41c9a93584a3b0122634e2e6dcc4961e6d31a619679975161e68720aa4208f341da6b73b87cc7d1b1166594170839ceaa769c4c2ddc237c1c5bbce7a1bc379268b1169b1e64993ed3292b77d96c4f63616f1783907658ff11f8bd0c67a7b1b22e1f2938f87527a6f45e02b16d845a4ee72122fdb622c1997edb0ee8fc5e833116e10973be54f3d7983fe12b12129ea4c94a3b2b11e26de626c37a4e8627b0909398d04b2898ceeaf1d54b6c506aea4be5f67f)
(k 8 5 12 0xf9152db0870b27511e26cde9ec6d525bc2447c7b8a989cf596a712b8dbec5388b7f9093fd96424ff24f172768ba02b16d8cb23c7bb3d177d88bbec2de2ed38387fb2c3783ab6c6f3ed62831f72322e29e7a45df6d38d87dadc849ce39df2a729e1cf35ac92724ee784c045fa5a2de1222cb72b8cb3dcc5e63e43fe763e63edb0934acea26d271ef3d07580ac5b62dc5bc047c96e6f79c24918e73e40cb053e4e79ecade6a71e65b6462c5232465453149c76564c4136939dc749582ca054993ac5b63cc9351d497cbeeae7f))))
(br 66
(br 91
(k 7 5 12 0xf30f93fb4c3ade65244fc04f969ccc3f80ef23759e7011e7319a83ae27797cc244cdfe3e6261f31310e80cce1e3e449c3c7ca1eeb11d99880c7642225497cc4e863ad138d87720335202a0c84f979a2c9887791901799234f8559466590114643d17319dd0c83bfc24e77a1c8c9aa0259662f390877225497cbec41c80a8e3656c519371f7989328c51844d3cfed347c69d268624d015261f17)
(k 8 5 14 0xcf42449bec34c4266b074fc04699f68b8d307320cfe22f2b69a7e3619e41e776d65d246d926424fb106405b71b3ccfe3eceb4ec758eb9d899cf50108b43c25b71b0de3ee76f35483cd177da4c7da6d46bf044c4c54bcdb67c8f390a1e26b3b1f2f32ae70a7687c1e661a41dca31a6eb9692b44c7727a4f476690ee6715270dae3ef31133ad5270c6d160e71312f0704544e7b1b28c1dc54cade63fe368b1e6f9849234c479a363ce0ea91e63ae369b7d8404f98fbcc406764c6931b0d328ea23aca39dc1e2eab))
(k 8 5 11 0x2dc83b4c55bcc34d6ef90ab79b6c5181ddb6e10d32a4eef35586990fa194179c84a4be56e8b2364ac8783875a8cd31a6879d90717ef38087fc6c28c5bca5d707a4c5c7993133d2327af313667a0f175b9070b734bcc519e63cc69c5d6f310a35f87fa0c45d6ea383d24ee1fc19e83d25624f5e7211433f952db65bec548e70e739aa57e152eb34c1f68334d567b838e71ce3ed029b2360779d9078fc5da6ab5190709f242a97daad9619f173ec8b91734bac3ee42cb0ab26e03231f63edf2136fb2670720e23afb4dcec83cb51f8ba8c8ba363ed17989210554ee37aae3f1783b4d6f89))))
(br 128
(br 109
(br 126
(k 8 5 11 0xaf08d5790420a0c4bd0f55887b2d5e7710225f1d22e475f6af42a6c8e879077429bd5e18487a1442c7556bf14e45d0f12e554d88f26c39c830d2773aa8d823eca710f659dc8791d23a437d89bbec438ba6d5e10b1d0fb11e931bce6af5f964276ac9a4879734ee2f355192514e46f032f09b97a66136a99dc5c276a350e2e87cd58639d7e3cd2526a8ebec46d96a728e06f42d8c8717579948e8ca5f89fb2c3033d9aa1445a6a4bd4665c75562271d22646d2f79a9c27e768ebec7d9e65250f29c5d5e89)
(br 77
(k 8 5 12 0x12123e276a37f845b0c55db61ecb116658972ac3f916cba6bcc47cea2262e21eab65875aac14675979f628c758babde6850eb57846abd96204a914d5795309428a323d1719651ceca687f9fc2447cc4758739d47983f87a5d96551ce25cd213fa6cbe121a556852c93b276518f75d03fe673b34cf5410ff43d961d6a984d34cb250de4944d4d2653f92f18692a5e69878154379e6690ef599d861d661e6558823f334eeda4ec55e1e8f9a99546c1)
(k 8 5 13 0x2468f1dc4790aa310648d5e12357c954e086af3b8f35f9643cca342a242c596212b115f5b3ccca23c27df6af14157bcd0a30c9e9d41ee1e3dd173b9941073d3a861c8c9dc5c99a630f1171f32a8d833515e2c50628c972bc194829a546c13b9350ea4ec75478f324c8d9fea31fec332ac43ec91c951eaf0ff246af92a9e7a0cac10deaf44d0c0c1209fd625382791d2cac4928932c84512e5979abc4f8cb06d3fd0c39d465958a0c65881578cb246e72124bde6af92a9e7a47497a1e930e6164eb79897a1f2565abcee23aaf0a67d9354fb05128d10a27d8253884a7c30e3627f233fb044288ecec7532b2c3aa9c2163a546121be7643a3e7a2a3091d63510e4f90945ef61cc4b4e643cce4a8f0fe116872c8ea07545ccc45c3c3ee667f32b0410b6941884a149fcb4e61f6850cb1f2ebcd7ea9)))
(br 139
(br 81
(k 8 5 11 0x4945fa144291a3508d578289ac369fd7e1ce21e3a2bc86854d9340b73bcc42bd1a47d6f1d1aa2426c7eafcba34c7391f60c94468d33b8d45fa169e24c288935fa14305361869ab069e6916e16e5d79c7c1fda613799afd86e73287709db0cd26506955a15128b18624b1f24a776991a46cfb2acbf4291d057bed1b8e8699dcc1988d43f5a606a598d82cc6c55bf5f6854483bbec7ddcd1f116e708934834b04d3ae8d33f4da494fd24a7eb4e422dc7d98693bf5079acecca9f)
(k 8 5 12 0x2247eabca1834a3b3b999597ea144f96f23143879828d85fc9c93db5fa2fc83182305629b0b79084fc85fa8b1270f9d88f13626c9390adc559268e93e5fbf55efb08b0a2fd3061e152c13f897add1226a8b47858b042fe4e2fc9f99bf490916304fd87ced264ec9b10645b048f73b0c1d53616e5d25e892433f4589b14e2fc9b549fc4d94e8b738b71315f9fc3f891a6d0a5bc845b9361ccf2fd1560ab90c8c86a957bcc225562a5ce20f052c42c55e7f08955bf50a21c43a2ca91f627c9b99ac5822761f69f90a256ed3))
(br 144
(k 8 5 12 0x7d9a68f2dc9d88555b2c5b8b76989b32d4e20d86e714e30c428c31873b186ab34db597232262ad3b7d8eb5b8a716e61cec214b2ab65c7492824a9321e9a42964479364d432e4a42d34b229cca69b684794baacbd3598bcc8387d9dd0713b549a63565861c4ca6bec53b9dfa11f330a323e76d315ee792857b2c839fc53b4c30e0e3ae5e1f6a3428a7196c30d310aa399bee9ab70b71474d899557d86597f3373bf51217f3b0fd9d87337adc48cfea723e1379db4dff251fa246551fb1da69252fd0efb32a7c2adfa0ab44beca193fa6c4d6e11343add960a6d3dd6b710f5bb2e0a214479a73b4bc4fd3e26da68fc9434d132769fa5e895bb2dfe32c23dd6276eb44d46bf09b75a264cc9db4d13113266899acd33d2892f2274d25e34c61c3c87c4e9b3b44addce26c44cd33d23e89112ab136286b744b0de68b)
(br 84
(k 8 5 13 0x6527a32ccca713b2ad96f704dc6d5623c9db05f62764f51733698a7136424ca7513e43d173b21eab65bfc97897c24ea9d883ccda6e7049994ea559364cc848424ea65a6b2c60a6d4e27a4f64acb0933ab05417dc8c5469e4bd7e21682266ab2a297885a097f25e25c93ab92f999de9acb17e2874d97a6c6e2fc3051b511fb417d92f2ac4bd826545bcc659fa156cb10efd7d8c17b88b17e45cec61b2c10f0799b4c84963277335f89b23d0eeb738fb29c8496d3acd61566b42b2c0eac39e90f34c7b9cec332b064623d313dc3aafc559865391e10a735fa1c618c31872f438429fdee10e4090b095f9347e8609fdee3f4755f995e735)
(k 7 5 10 0x578d4538772a8d330b040e63ba8d5e5597e850d32bcbf73bf44590e1a6a7658c383860b0cd37b899a0ebf146578aa8ebf5d62665bc8df6890469055bbae5e424829bccb838c341c5391622d4669b9d8239c4ece7608a7266fb162eb658eb3ed6f23a6843bec759a62fc45a8c8799b9dfa65)))))
(br 152
(k 8 5 12 0xf30f3898ee1f6f365adc5b8c382a7c3cccb5582acbbcee8679bed5edb1467985f4f8f3558a315ea1cdc30e87495b879aac9dadd0f170cb5b8c332c838fb75c853e1868da8c55b2db61a64b44f902af218814d846c1e3ea323e458af47d02b78be243cd562ac30e76e14152f18665bcd6e2ac8292f90ade2e5244ccc370883cccfb25e83b0d6f210f7459867dcd40bf7fc6c70c1d07174fa14838a35f8c32fd3308b61c3c34e0aa70f38f847cf3aa8ca69458694f9073ec96bcceea38b9494d465040ca5f61f73b06922b2dff4303f934979de768fc5db6c1)
(k 8 5 12 0x1028e8429ac73a1ec323a73afe26b70b7659c3432825345fd05fe2fdcefd1413ec8fa9c4ecffa09277dc4d6e55bcc699237d8d30e151c1d8618242b0e264cc25e0ec365851538fb1f6cb1c3070af505ce2acbf7fbf642266b73dd070cb5ba3afb0fb5bafc475f65f851b2c917ebae6a9f12221cfb2665786f1ec8b7388eabdf74d0d619e262ac55c6789d463a855b8c32145788b2ea45e613b89dd42aca8bcd4f6d11f55855ccc5b9568b75845d05e6917ebe43cd163cdf63ee8647ccb14665b8442875a14de26b0f14142c4e6619735196917dbf556090e048da45fb1304fa14fe1fc81798814d5fafb578ab39c3d89137abc1f3132824bea34357bf54edb))))))
(br 130
(br 146
(br 74
(br 105
(k 8 5 11 0x21c65a7c81c744fa3aa31468b81e6819ee429722ea38fae4608ef2563fc1c8f92f958551b2691b2873da6c6c8e93d9969f3e889c1c3652e851032ab04deb12022463e27f1f1276ccade60698390c4bb648da5a6cbad0a07990a5d961163a88390c41cb71f939a426de647e0e91136839e4f641c3fcbe8b51aac93a022463d8f865c4d03538eb1d71d1fe819ecf945889be442931819947c929758eb22c7b489dc2c4ee122b1969178fc1cdeb7)
(br 91
(k 7 5 11 0x67c3c45d5645e372321e245171327e58816ca28b7cbcc2e4f3908f314b49e3f137c91b13f177fa8c77896c84ef1e677a2ecf428cf0f9799bc8991348a2cee42449eca49e7679a268b4991d1263cd16cfb38ef0f6879de8b65bac3d8de4595d4743d91677b087ca2d7e4fc93a9c3d8f26f4d9650f66f0a3608a37586f3d9621d7434ee3a9b116bf949354fc3781be7291459dc5183e6868745afd9f03)
(br 77
(k 7 5 12 0x48ca4aa7b21ec10f610f39cae0e1cd9e2072384b2c1067b8191f3650711f33be43fb3e4ef321e43e06a7107658d914e7b7992323ef320e0bb1f79c9d2e25c9ab3c7f89779cac2159f178d885286cb1bc65a9c45e3632db6cf08567a4c47c4b8cecb10a7310a933e8779ed4f23878d921e8bba433e5a5d034ba4fa850428d27d679edd6ab1031ad4e1ac40e12513d867a2d7ea3)
(k 8 5 12 0x49bcc19c6e41e3ecb22648846ec2cf75cb46c9e641c9f65ac4a719e3665647e0e4ac75b651f798f312e7719f2b23f0765aac17e7d7983592749c1c4fb3c7f9034ae47096588b33c5f8e92368f67b6c1ed3e1bc7b23681cd45952681c9d9eeb1238f85b1dc398f3073e843d26cf45b2d7221f2b5389327c8ba048bc7436e1e36dff091e6bf0cb0ebaaa4c4996516b9519fc20643ccf3eb2d6225c3dc3c3c8813dbac55e532b12e12f2387b2d56ef))))
(br 92
(br 109
(k 7 5 12 0x21ecb0f39089f75d1c29d1632d065fd9443cf67984f96d063a4f95fc7c7c9d624d9e32c74afc47996298eb3e67a47d1b3a57e750d2659034999516146eb11e49b3cee22e1ec91b2e1f0111b55d1e43d96cf1f2196653dc7e6a09fad9967cc7c748196ab0365b3e4e7f)
(br 79
(k 7 5 10 0x48d0707b2971f23f175bc4c7c90780b0c7e8fd839073f65633e6acb0b77c8b7988b7918b70f6a33b93f08b4bc9c7cbf69e2dc8da5d7e46c49cfe49d1f7eb2d9f0324e11f0727f239a832cff271968ba3681bf59eeb)
(k 8 5 12 0x3dadc0a39dc7dfa1274b5bbcc3da3a2be26d30930bafd8bbac498934b93f1474f3d87ea8cb7a583d9d6b711f2fd6f550937599612e49c3c4bc7c4195b4bd3cf6fd67c0c3fc9fcec3fe9e3cd0f47b2d178085bc0c65865cd4518ca32d0f213dcc45fa1e40cf31e6fd1431f4f6d390a5c938a5ade0616f4f79be63e43c077a1adce64c48327e155fa1dd6e739695b46eca24ca1a1e7b1065b87b46dfa3365bac52e4225e93d95964863ef31962167e498914fd2d3d8fe0ca7b2965fd543ad3943cee5fcfd6e1619f832e6a53e7e658fa1c19d220ce429ccca93135ad93f27e6547ec216c9f8772aa5e9e7b7ec0d9e8b)))
(br 62
(br 87
(br 79
(k 7 5 10 0x47c912066dcfc8fc4c3a5b6133357581d73594c8c7599f03659fc4b8899edd648c90b6c3dbad3249c75c0c4a5d72365bbc33cf649d135587b0f6cf758eb4d481b3db64ec83d4c49c348cb1f67c0d1365bf43f49abad0a3ac4b9cd320d31f53489c8ceb658fd10691bac91c0c8fc4cf6d3)
(k 8 5 12 0x8fa5c2b90a1d25729bac49da689969132571d6348d348916467b1e61ee4626c8fbce52162cb196fd67c0c55830aac6f4289b479131a4819039c91f23e475d3dbe42c59e778f332c81956196559dd072abf4ef339071d2fd0e623b2b49bbd3229e53d9e91c0c759e6106f348c91c7e069b206399271cc39c4d561dc43d1fb5b2e46ef3da04818f37588510b4f28ecb6788111e771e647cf6464a43fc8c3392322bac3f4e61a445428690659fca24529b3ea623c790ce818e8f323c79b3c91c7df22034d21e205fa3cd36cf2267e8205facf4acaa3f42030f4990f67a0536732be96a3a2050f4dc8cf6db))
(br 85
(k 8 5 13 0x9f428eb41e5a36d96cf1b644d3e3cdf31f12723ef37c8970b223b2365c3c24d1705367c8dd2eb6da6c6d9f26591d3ac65a7e5229248c4ccb1f29f8f88127c4b62e2153eeb32c46ea6a18733386942849c3d96db67bf41a59e30c24e8b27e3f133d88f9234bc3c4d8ee44c3dab9234065a48e76eb0349652e525d68508fa052e0ef2311d2dc7e1e1dd2d4edd67b7487b0ee8090147e4e9709dca4eeeb4c87eb3c1ee470f24613f1f1437eb3e4e9765bbc4b897429214c9236588ea5c4b646eb24212d91bac93c860216d238f9ecf93b91f2768f9ec43a15164843b9973d0ff6592d75c042427b20c7d3ed3)
(k 7 5 12 0x3f45b9ea0648c8dcf52765b6c6c8d9479969f05b798f36984dc7c1e66ccfd294d9eccf818cb1960de399ee069b408206069b1868f2068788151e4e1030f9190367b2dde029c0c93c1c91a06cf3fb2c74996365213db4d3eb1)))
(br 116
(k 8 5 13 0x518af75bf4949d647b4c3f426e1e7eb3d5647c989fa8fb3d467582ddd62a2eb96b3c69c7d1628c9da3f130837ebad3f1708f9eca78792b898c148c43e462bc4a4ef0fc2cc44ba4e23f2387c75964fc9fabc6092324691b8914579624c52e26c27e3eaf122b13d93126d248f8c123a7f58956596981e70a8ec8ca58ca4767a8f12619e8e96424e9265a06469b27a20426296c8d9e10b0f4996536ab1368794b89a02af75bbc6789777867c3ceb4d8fd1955e33c655f98207594ddeab14eaf03704994dd6ab4d964658a7a792305367bad363bc8f9433f9dc94a3e9b5788f85340a6d7f49989312ac53a562ad2b4a4759053612e75d0d7e4c4fd0674b97e41c2a049c8eb21e478eb22abddf5d8eb6c5f89f93e59c285f9345794e3f57e4548845b0451d253713652646911a627d6e1dc8ba6c4dadcbfa4cc63f03)
(k 8 5 12 0x3bd82a714f3f0cb58877b4d4e8f1163adb63bc51dc5821de1df716dd5e6e15f219d8b8b6c75865abe46ef9e99426db61edde558eb45d6e2a6538ab196c34db6cb230cd31563ae4e12f75adc659d6ab3bbbc5197757a7e0993d9dcab2ae47d36a387b6c779d634cee55e0e41c75c9c83d34ca9f9a84b8f6ef1d68326c5ddde23e7b6dabc3bd5630c8f5b8ab11eb7b496452ed22dcbf9d8db0b72fd1f3ba69964331040a8c5914e1955f431463ac55cfcb29b6d84788f2cb4cdb3ac75c9ddf1d)))))
(br 74
(br 83
(k 7 5 10 0x364899213fc49cd395c4c662272b87b2c43cf60ce5b1970f4dba44859633e0645ccb40c8b87b81a6dd2b712b44d4608f1cd3f136982dcfed31a61c29b35a04518f9799ec26d461bc3fa7da65b8f827cfe3cc4fb4cda13ed33dcb68782da1c2d9ec2c9d4939a66d98cad960ca22d121ed57939b422d9f0f0814487b5b835a0536a30594dba606c1)
(br 139
(k 8 5 11 0x69c0469c1c25f2d75877bad3ee91d211e23ae942a7dd64746c92b8da15a63ac4750137b0536b121e43dde13148c7da63acce34c67c3c67bac4ad9e4acd348d131b1d63ada70742aac558eb8991f23f1d26e0621440e1e23acf75916e94985b1726b0d66f13e484459fe770125a24e5e8e8ab13f231e836c75171f69adc5b88dafce111d3f8ceb710a5fb645f88ec4d035b93125e25b2383a144b60ee9262c169c7c8a10ae93644d9b223ed3386264063633ca799e2dcdb31475d3812868f8756089b54d3767bfd16a3)
(br 132
(k 7 5 12 0x2dccb0ef558f95b8cb2ddc25d0ef558cb3cc87bbd621440f6a37cc7d6e8522632c75a7dde3bcde2af133cd6e13489847e4e7b0fe75959449a9644acdb8f8b28b51b04658659fcef0976592d51c7cba1e50ab926a4d90f26d023cc9b5f89f3cccb0ef2a61e67b2b65c7d72136f30ef8783dbdc6ecb559030ef898cb81c7d6f31)
(k 8 5 11 0x32c69c1c77cf4698d334a141deeb0f6d34f87999c43c43cee912a9ed36e90cf41d96798cf1063ada69711d6d9e6bf428d307b77a7c8f8cf7591f69a5dd2b91a679869cac87cf59616cf31363ad06799a67909f33ce6799a6594284bc7c1a50adb1231970f39bbc25b2377b4dd2ab1c2474b2136cf24d7e1e6692247991e25644c85decf25a3bd9e4763ee95c89cb4c8fbcc1a4979dc699eddee95588919f1f1d6ef26e67844ba4489127b4763f035b9032067b09b67afc32d2e3cc15642cb678db3cc34d2e871467b428a30d34bc7c779e6cf74ae44192b34d4623ed37484b512d379aac2d8857589cbfda61573f79ade9e8b))))
(br 92
(br 69
(br 143
(k 8 5 11 0x3cc65c2465a068bc848d90344d970f0657c91269a8c4b91b3ce7e25c6d8d3245e687cc440e3679cfe6a4fc0a332d3cf619c654485f3bd2f5590a6448869cfe3a1a6ef1decf1a679cfe7a98ba445ec245d5590881c5c7da48932435510f77a6a90da52e19ca79ec4f96ea4a243d96ed329ef39f85b8329ee9e53c9f2ab2126a3ed251303242f36793d0ce27ca73d92116e27e9f3532c0c1966a53d3f9ebcdf2fd)
(k 8 5 14 0x11b07b89a365b11b8e861c5e6a4748f9084be42ff16e6dc6d139688da1edb24e87bbc2de3687877985860ae990a34fbac69a5c3f8a1cbdde7fa1e7ba7c8597011e608790bcc43b2d2e1a6f31de4990ecb28e721fc40e3611d77b2e1e4bd741a74f9793f6188932c853212ecb1dec31a6a325624cc377c3d0af711b3bd277482de1e097a4e42fd126b78b8b78dd2493849ba4b716f478b87e9a42a9ce372d7587f1ee3debb1d25e4e6560779ee4e7320e9f210e71b1fb0f65921242cb79845e435516b3d96eef1553dcac8da1e2fdd68514f8ebf606cf))
(br 109
(k 7 5 10 0x79a3f352563ac845787b5384fa6597313a4578998799e48c8bb3dd62870924ec30f76187bd3cc39dc849192330d1e49c3d96ef07b4c98616c994f815f214cc7d96112f751b8490850d12f79584fbdccf1d7011323dc7e3633c850934c59e10b3d9ac249186b3da648d93b48c9da4735879eec36591b48c0a69f918165271d8bb3c539edd27f)
(br 79
(k 7 5 10 0x3f4e9206556ba46c899358dade122dc9a9ac2be37011fa3f6071f8ba8c8d94b0a32dcec93c6e0211b70a8deec312183897236749fe4681851cd49da6a41c419569f2120640e421df230efadd56bb1f4c927276ef20f356189c96f032063fbbcaaa7b3584b2c51883659d248c8dc243f90647c5d9e3bce9032d366a1547b9091b25a9ac8eba99808779d3231358dc267aeb)
(k 8 5 11 0x33d2b1f224c23efd9e9ad2ed313b405035b9fac30ca0ce97cb5d224c49b3d2e4f445cca9ea4d6eeb0c30e7359889307f49843d3d2e533e867a1c7ea4ccacb1fa758f30f70769848c67bac74b4cf6977784bb4c6792ecb19e3ce3e47d2e7b8189da5c4992f90923878937bb2c2de1e25cb70f65bd7646eb23a448971235792e7ba78974fdef034c8f3131799d6b719619ecb3f8cf47d6f031d61652743d96ef8486b23e22606a3146358a32de3e80b4c7e9311272f5bbae2e77))))
(br 116
(br 139
(k 8 5 12 0x18541c699565ba444f8c1106eb9dc741fc759a67d4fcb4778db1b46da26305a76909a44a8e7624f132769fb6c36a4ed398c0422e3609aa312651c75b6134ab2c426addd643c13e55bf65b1b28651b6c979622c56e2a29b2de62eba48811fa40bac8eb6d5ecf1131fc8b2c8d3077498ab45bf469923339fc8994e44a8cd22a7590cf3b8b74885bb4ca336d249a163030ab4f9b6af24683b4cfa34c6791334e7f598e88989ad316e13e7f16e4da8ea3032064d9035b8b769cfe631f)
(br 83
(k 6 5 9 0x12f0f0458532dc7d131324648d5657845a7c25ca6ab8fb4c19d1644d1b4b8938989be3ef308144c4d5edb16e3ea623043e9ed361f4448fa3da6c51a8e3bc9a5784d5bcb4a7cc63f03)
(k 8 5 13 0xd30cb13e7b8fa730301ba04f667894c8d3eef07b4f91f818ef1d63ada69f0f349cf63cd0f758f367b6c8a1cc6b1de670f36da0643dde7b40abc43c75d4d1d6d8d31a64881d4ee214af3d4ec0a6cfa4cb5d723129399291ce470f77aac4c498c7e06112db27c40d3ed323a4fe3eef11d3b8eb3bca78bf8fcc5123bd5d1df1d1a683cf4fa81578d336c12f1f48c69cac8791f43e56892474f4091f0972463e1d6939491f8ec3ebaef55848e3b0f039a261ecb246196892ba7794bac1dd964fa3f035ba644a51fa78cb23e9cdc4329375d6d84da631f8191f13e4c49f8fc0d7e34c44cf643c69c7e7a215063ac48c7c8ec3c699ec4ee1f4f3ebbd5650c8ebad13131328893da264fd2d4c4aea62658fc0d6e8b)))
(br 128
(br 119
(k 7 5 12 0x7d1ef1f486464edd6ab08f61827e3ed353b043da1e61824e76654a4475272375adc1632f908ab1dc57cb6462ae1e0af232469f13eb107bcee4287aad0a2630f45844c7c8e87b9f69f212470f21e8f81acca9f24e204a39ddd629f4b0ef5d8790f576427b91abc9191d75a1eb74c921163270fa48c9ecc56e55c3d86cb)
(k 8 5 11 0x2ac448ff8eadc558d31471b1970f0ca4c65eeb5bd3c2253232eaa3eb0c83899132cb6990713b6593175adc46c919fe9e132b77fb4cca30c2664648dd661adc578992c5962241dd12ff5bb4caa2768f93b61b041fc91a659616f2361c1c53e0e4a4b102a994559f69e9991bae6a9f16e29c51add1d8d851ade2616f1b49c3292626a656ca2d8616f211322de9b3b287310a4d0e631323e2155e4c6a658c1da71713234931448cb1a4419d4ff2c83b912ff26265a191743c30cd28922e659a89f26a8ba141cc37bcd6b449ed5e46caf02cd0e3648d5e995389195661c3c2bca7918af1173f8fbcc919434391747c34a3f0f9ab0536db))
(br 68
(br 152
(k 8 5 12 0x8fb2c87cd427e06bf1e6ab1de47c9ec3c908cd96b721e3bd5e47487cd59640cbf1e621e7b6dabc9097eab7b8b72ac55a0c1acb728855e6a6b94b2e3e36c2ac6b9a90f6db2c8ec0c578cb5b822d96b72adde0d6af15e7b6dc7ed6991a62adde06f0df513dabdb63cc28cf6db2de064b489b2c0df1f69bbc22c65c9cda116cf8781027b5bdbc3686d33d55470360a9c5193e305b616e8575881146c1116b781869c1e3f171f23053e36d964d479c0c1573699e06c19482db046db2c779079f97eab0ab1a69bced3e4ed29459b61172713ee18188b1b70f65a8deec3)
(k 8 5 10 0x34c70847c8e9e16f1b61c1c60899708eb69889b4c699faab538d320ee161cac69a6e5587eaac89add160fb2743c15f2b1a68bb5c4d4e474b713e5ba1586f90cb57937709863f4c31e67cabd4e29243cab65a14658af70a648eb063e07d7cabc3f54ee189b6c186e1608f70fb1f23e0fa7b53bf48791f5ac8ec3d323dd86cb558559b69924ea714387a460e1a59a72323b0f4cb2d5e2bc899861974f196c38ec3c8ebad6eef))
(k 0 0 0 0x0)))))))
(br 146
(br 92
(br 79
(k 7 5 10 0x3fd133ec476030304ce36e76588ec4cbf81a5c28e7632c54e56a37f91b47e2f07090a0c4ce430320e8fa8e7651c51de62eeb07332c5fc76362bc931061ccbaeb8b8cb13b41a2f21116bf81b3ca594b359494ec9d9ae662772111657d1da5c7c4ed47338188190343851c4d079dccd862673b44c8fc5dd6f9)
(k 8 5 11 0x27679bac4c8ff79a5c9da2e1473b3cdd61473b474f33d89db9c93bcd2f0114b3d91775c7c13c47cf62ea5e423ad7ecf10e24c8bd2e0640c57cfd3b7981ecba81bcc51c5dd628c44d468723ef3998bf11f90bcc4b8838b97eeb67be41375859f658d89732d3d8f830e7e69a5c32d5522879a5c79b3ecb1b7f851bac49e42cf2664859f3b0bf4b94f236bf67c7421ce94844cc7d2e12f4f14f594d28eafd9eff8185f94f758a18d226636bf81b3e2e028dd71fb0c5c3fca5887a7c7c5f87350c43d3d2ecf90c0c2924fcffb2a1cb295fb0cee6621d3b12e0c4f327e7f8a735996cb3d8fc4df28b))
(br 62
(br 85
(k 8 5 13 0x14cc33cd071e6eb1b63bc67b6d968112b5489e99f1b13f3b7f89f11b5fb3e2e22e3adb7010e98b865aa5b6cfa0a524507b1ddfe15f1b948691fe83a647bbd8a91029315220e6740abce63fc7faa49499edb659d44f88db3c69bae2e1971f798f34ad0f2ae65a2e4cd43152cb8db3c1149faba828bbadb73512b3ac516d89f47d7e47c3a6af2b1963a4f69b4086711395b2c67a15531d0db6788ec4c9d86b9ac1c22c7f94c7f9de2625a738399e66244a4a048b845d863b3912e52e3a9f0f65f87b4fbac8bbce3ef9)
(br 87
(k 8 5 12 0xe926d02932269f84a4f6774add69f1364983da7674c0d021ec8d93d3db4c1ee7aeb4fb9c6984daa4a67392624d3e4bd292529f75c5c839d654cbf8183db643dbac1ee3e9389be44fb3c47d2e5f92b0f69b44d0246d3f32c47d7e44d96eb33d5217f1f1398fc5c408e7137cbcc4bcf98987da4d031f6f31261de0646de69711d1de063ce36eb8089b46c2b996fb1e656c9387881c3cee971e645ceeeb9482c6fb39c5c8193f658850ca2c94428a04e70f0a63d83d90465102cb26e5339c6d9edb)
(k 8 5 15 0x739f2d326a9b08e2c90e3d86b33d9634c7fb2cd28b0cb958cb22f034da044091320646c4cc0e9e4a596db4b9134d433a92816091d45c81c4df2c30819cdb621cfb5391d4d8ff23a3ab6d964b43fd1d99c0c34a3a3aa6c2150e8b117969d61827fc7ca9a3a7fccc29b3e074f0cf8e8ca33c8a364ea7322e9494947c42c0e6a11433dd6818eb8fd863a9f2364ce068f8cf1d43ac0ce6f35f889b2cff30529083ccc799bec2f90976c9292523fd2999afc9b113999b2f909b09e97a7c1cce1332c96c2289db6c6d9169e696087fc4c4bb6d967520e45d8241d0a305074a43061e83cce061368790f60b6d97352523e5b242c7586a9)))
(br 116
(k 7 5 11 0x304cf14160ceca8a82758a0ab6db0e7a09659f171566081dcbf8bb6d9e428db206ff45c678b645d5e559dc408af19e2be825b1ce16f0387d94b29b0ff45e42bf2adb4578b77f857d3c8f47dd60bf7f89b77c6c5182bcee0e65d156754dd25d71767a4436c7593f27f0f6dca436d3739196758eb208416d8af15636d2e419ce15031d)
(k 8 5 12 0x3ac81a8c8187594f33b08af9dc844d9a653c7741d471709b8d95e29caf4bbcc53853c0cf35791b758cb5c51728d82db1e63cc60b6c4b9dd7e36cf345d1e0cb9da2e799ac8ba82db2c8db1750a41cca09b738e757a2f21242bf21e8b89753b6cab6d1461a57e779172ac8b957416d828cdb579567715e2ac3ad565b42a6d0236cc11173f91e2ad06bf055d4ed2855488b88781937511466dd8414e57c0db69711e23e761466d9331533b43d84ee16e874dbacb21b6af0a3132af132bf9a881ca49954baccb1d))))
(br 154
(br 128
(br 109
(k 7 5 10 0x146eb1f73b1579bafc19ca7b2d3b4bb0c53c50ed73f45855465b0aa4af9d8ab7dc7423d7e39c236666508708d47b0c9d8adced1e6932a8d8229c51a76ab055538efada7eaf44c5c558af73986157591562bdcf3f3e8ab1568906551b062f0f)
(br 139
(k 8 5 12 0x1031f69f1a6ab1e647afc22e762bc73902f316f035385bc8442972a369855becd3081bed3e555562ac8f5f9b426d6e2fc69a7cca879f822d0aab1568328cf30b745851afcdb03ada2429e9640c4da9c73a066561829e9e8b1129b7989b22c45b9cb76984d9944dbcd7e14e117036189da7c13e5f81ab28b3499546c10d62fd3ea08bf17e1fe9f4b29652ccb3b51881112874d89f13e5fc0d862dc5ba1ca589b15e7daca05a707)
(k 8 5 11 0x8b4ec518af3d8b799bac3a8752de6640d870714e5189dccd07908a90bf21e669f1467b7585bc85a71f093b05de28d964cd2781c3c2b6893f97e56d862e4ab156eb153658c154d46908bed3c9b5fc0c758faa98fbcc69861c84438872dd1669cfdde2fc5197eb71865fa5c458bf2ab04a7a820eeb92deb20875ba2d7f3f818af14628e76b71deab7d84ed6efb0af7dcbc564aaa5efb5b89b55a1c478b732a8c136b7818994f828cd29f1524da088705bc0c51c7d3e9932afdd71d)))
(br 92
(br 158
(k 5 5 7 0xc32664cdd661a7c58de613b99b4dde28c99b9c61851ccdce654fc6c4ad864ec2668739cadf30f)
(k 8 5 13 0x4ba2c8d88b65d841a6eb8b8f943d247985bc0c81a3a79a2c9fa7d1275bec7c95b21ef95189f20679d6c79a5ceb5fcac708bf8b843b0df228ccb45cee2ce1864facc5d3e17f17276f910e22e65519dc4388ba4e65519175fa7ec30704f8cb45c6df641c459373cc83d6cf645d3efbb09591df2146c07dceddf03908e720e4ddf6cb8dd842672181a0e08dd84ca8b7da150e046e3b0345926fb5fb3c45ccf46c8da15162dcf97991b26f3f08b81a0e7d658538873cc43c1e663ae2e65518e72becf0d68dbcc438cb799f47c95f81d3c49946738eb4fc5e42042b3e068b19e28dce2dde7330a32dd1679c5d7e22ccb1f241e2ea30ef69842c5c8ba8dd72f2069988b8bafe9234c99a7c29d12f329e46e7e5195b1d6f39092b1f4a18d68b132418eb54ceef35fc0c22e063ccb79f99e13f2f116116654ad3ea375c5eab1f))
(k 6 5 10 0x2accb29cfb0cb998d39592b7585b85b57b85f69f0e616f3373bbc6592f538a7a893377b6c3ed460facb999f30706b50d5e26d563e432d5657b6d230f)))
(br 66
(br 170
(k 8 5 13 0xa0996b72ac4cdff131467fa7c55b6ca69f4839133fc44903171364491744dd6db5591b22c26e368e8773bc519d6838baac6d8eb36e2eaf67ba42be8e156eb998af292bfac8a907d75dc45055f5989890c7dce40c968811532d8db6c3a88955873d3445a256e22c559edf7217989b194998b732d342acb79985ba2c81a7cca898b8932bc2268955a2c4c881a2d0e22cf627d12b71f625d368109b3485bafc6d82f9cd7f412685bccc2fc7e9932aa63b0107b698b77581cd6f3316e679d7178181128fc4d179cd2444dc240e2e7f93f798f3186979e7434b8f3758c8c0c819f632d2e8745c81bce024bc7fd3c75c5e3e19679c6c77c0c7f9d62fe074f45c8d89e46d7efb67c8516b9)
(k 8 5 12 0x44cab055cce26ff11b999569f11655bbc1461468b55cce26f923661626db20646e3a1b65f8ef8ea655e43c87a273323641e4244c89b6e66ff022626db99c7556e923a67849c84ca1a73330e7a40c33d0e4c91d1973b77851a1c475a66f7ccccee1337f8a31fe79cce3e4bca4b3df71b04bc744bbfe671309733e421a6877fbbc7f8f33fe423fc89a5e3a3fc90bce3e3ec474b247ca7bee428723e21dfebf67c0c10e6581832a7b3389be516b9))
(br 58
(k 8 5 12 0x1b6a922e22c53abe5e36d171e68bd64d3210410fb579cdb60a7abe5edb8d94914f34aa65a41c3ccdb4ba9c79917738a91f61ce9edb97abc799a63daae427d05fc5c46db611b99d65fe2ac48849a2c5fd4eb2731b62368b136db39b3e2f4996873c6c80c0c4d8ef9991769941116693fe2613675cce06b70999ddfe25a7719e26dd6938baae420ca34c87adcab77853cfceb1570f6dca48993329e06267030ff3ad16a35f9132273355c86cae9)
(k 8 5 12 0x45b6c2bcf36dc6c4cd1f5c87f8b72e62f33a6ce42de361a665addfe39c33cf3348a09fecb89add166d89320e40dfe44e2eb723632d6e46c6dc5d5ecf748799038b873a2c835909f5b8e79f8739f73f0e75bccde61465bb9c46cfb5babe5f4d80875adc4cdff030eb5b91723ecf819dc28d034cdfe23eeb8ba7c79865a0633d0399bfc538cf7dbceca8b5cc845b8b749849944861b6cf3acde2262dda667ae63e10380afc34cbe10eef658cf0cfa5a2d2b81ae4819130cb67d866632dd2b7c286589389844d26eb77adc8d8cb5b91b57b3c0cb5ba7c81a2d12117331170313e40d16266cb2669377bed9eb915e28ceb3f857cbc51c5cbe40c28e06bf45837933331ec4ca2e9f13226d031ed0e8b5bc06421b62de664cbad531d))))))))
(br 92
(br 130
(br 109
(br 91
(br 143
(br 81
(k 7 5 14 0x46cf622c289ecb69524aa110e4d4f68a93151c93a1f6b0a0c94f67915d92b9eb6246a708539a6566476864d480d04609d32d11b237356089959cec918a759c74538968a7abc0e828bcc6e621e28c8c73a4e4d49ad748ac114e0fd32b3a7848e4aa710e2cc439664539a64304f9b9a868b9e99448e86125a5931a09762e19c73c94c221a754588728642accf94c9dc1351639d3289)
(br 69
(k 7 5 10 0xa2332fe4e132bf8d874c9c4cc6ca0a36774891b2b63051b9d9dcaea62cb87c4c4c8bf52e627c892cc6422aacf1133126260ba465a7a4f4a25fc961e33d4307146ba523030146d75f93a7e24e7748867913554fe42f3)
(k 8 5 12 0x10f0eeb3089849099184a8ef2512357e4ab3a589121eb38d890c5c329843c92287b3e067b1218b891308650de891dc1bc9f448a11bcee918983bc943ba46462241bc867711d92c8cd6af06f44846e266f328a148c2362f899bd2a0a2194de430de7395719c6c4249987c8cd6234469048da9c8782ee4da0c3e366f599fc4c49fc961e2bde60ee7b19e1dc65c94f66113ea78191b0ee52d4f9292546c92c8e130f5996c679211222448b038b85fc0c3b9130f11b72a44918519e89f5f8dc5f83b99cbf878e948916121258995e2ce3665166e5378872cc70c3c7c9ce911ce2ce1e48891469dc21cca2630165a253273)))
(br 103
(k 8 5 11 0x929231708d65884cc5253bc3c65c6c1fc8b8bd0c2354249d37213310ee9ec961e29e6f29c508ee878b7258dacc578af92832a42730ea9aa428b93bcc75925848733a846ca49970f3facc3290f14cee43d3957965848ab92d75a3c43cca59cfe4a734690921f258ec8c43e3a4847b0f73953891c9e124fc91d1c5fd0e2e49c91a9e1a15f9396b9fd849f87f93a86bf09f996c21848b5fd6c57cb648dd617f574fe4e87cf64b03)
(br 138
(k 7 5 11 0x52d47849973128642a82eb0a7518a77989ea150975c8c4293f79c6c3d931708ef1167f3ad1a194eb0fe51c050a0b1cdec3230a6a30fe1ec3a9fd474357c5c8d8bf9f828c249e86f57be64e17f1b14746e12af4893111b2d147123a39ee12af12a4f5277ca15d71314142a26235d22b2adc8d1304c4ee8d8bba69224f1314989b0eae56caec4c48d1342b0d970f)
(br 128
(k 8 5 13 0x4b4990f623e6eeb29a4ca3a4b4afa0cfc51a422be7f1707f4c89fa4a9f289173d84fd5d46161c4d3c28a9c398a7a8e774fa640ca994fc84428a14b55d3d896a35322147f1cc57a7c144ca299ee4b3f75c8c2d9d6167473b8b332ce616c16d0a4f9543ad3e8d358bf1259fc8cfe0afa0bad1753cde55d3724a4dd238babc35d3c5091357cfcf6272c148c25b0da0bac51a8216691246a39dc5c3acd64352d2854f370a12196612a6b79cff1215f471461ed4296a9c2d8ee16c6f0f6752ba8d3c9fe871b2b623d96143174971214fab9ec45c4c1fe76b313256d4248c214e699ab9131323face774d07f236734c916cb4693b495ce27a48caea10898d8329fe46cb1ce3c88f22cae116cb35832b2cff3b6194d1ceb1c946187f5193d32d671b1123d8fe0894cd5d3f98c4e830f)
(k 7 5 9 0x11d3ae7f2513f8192d495d7130eb379139686f2267f5081ed3f3781c9c10aef519250f6a107b52d2722a15d623c92cfe07231661666f448a110a1154992bae9e2867f3ac819448187b61966650eb9bc4e7f1b)))))
(br 146
(br 147
(br 103
(k 8 5 13 0xa70b63e57e830b623ee95fa2c174de3e4eb9f82ccb63a99cad87d1b9be5621ee95fa4c4198220d2165a7caba42215477587596d5b9588355c7993eeb43e7a7b0b65f9032fd162cc758b68b3d879c0c759218fa2d3e54c75cac87afcb2a3e58d2b909d73f499c432deeab8f3758b326b6155d0f103b0bac21f2b3789359879bad4e37b58b2a3ef313d5954e4fbae7e8d07b598a11bc9f282ab90fa98f7a1a4d8215b96accabd0dd2126a1a0687dac3dd2628e5129d55967f)
(k 8 5 13 0x2267f07f89acc8194640cfe7b0de40d3eeb0a71c92a0b63fa4d665c4276e751be63a11ab31965986f4fa565a4d48d0b63cd3e276a9b9d46f923a12b2d51b0449a5a25a8d178fab33b86f1e6a7286b3166968c12bcb33ba6414703968b4a3ab320679be4fa9fa796b0f3b5d7d3510f28ee21175f4d6d2c112a3cd665849ada4ff3f0a1b9c993f94f08b89857c4d327f28c5ef99e8a188324c55a09fc4184a9452687b057f1f0e25794d30c4fcfe425193f2bc359061272b2a9fc4f8658fa8ca25048fb2c8da7c20d3e132833fa8d82126530af46b2c498b19c53e27c8fcfd33210834fa8caf8cb0675f1e51a106a34f94123f434ac506becb499fd66f7))
(br 154
(k 8 5 12 0x10329245e06eb282a48ffabd1c87aae4feba48459c3c4fa8e9e264cf12640d3e5b1830f5fc7c73867c6dfe50caecfe3e19e5dbfc8fc0eae182932065db3c24e9613260aeca5a4eae54dcf010b332e9f1f8784788f8784fa3c91d3d4f3d13b13eaf9f8e787c047982dbce8e1cd0f48eae81b3dd68d2064fc9f8da46293170bfa4c6c46ed63067e46d232830347cf47587c9f4cb81d6d9e29e9fc5c53d86146e7a9c3c1ed1e15e7f238082feaeaac0c59a4648e630f1fe3fd671b04fa4d821f2bf4ccfe3e7f)
(br 161
(k 8 5 12 0x12109fa2d26bf0459573dd1dd6cf0c16194d12647d32b333e422cc49abc8f51bdc578e75d91b8083bb04418eeb3276f97b8cb2ba7cd3e3e32c659ec4988ac11eef9ab8a713f9e850cfd768f073c06baaf26e25a8391b3c9e848e7b3f5d85d9dd5e4c59f6775a3425ab33acb21433f27f231cf037c93f27f1b236ff11b4fdfe14e3dc8dd74f8089fa3765236ff17e91bac6593d1f4cb126bf47c0d9e48cf9246af13291a8c7facc116754aa4646d661cea37c8939fcf4bf8f8a330c9514e4788f51be449887265464fc4f61b044195e49b3c919314988fb04cb46acdee7f)
(k 7 5 10 0x3e48f1ceb1abc8092317623d5f139ecfc8fa7633cb379996f72264ac776086591f3b8a31357861cf5ee23f61060c4ca6305873d81d5c8ba26167170778fa7f1357859c7c9ec8dee23c32c8c7b246cf819fc5791e1870d6094108bae87786c044c8935d88b65c7cf647d2b15f3f2ed9e080abdce2663e7b1013b8793fb2d670f))))
(br 70
(br 135
(k 8 5 12 0x1352ea4f6070d0ee4f61224c4353527a657627b3561d5c8b917509ce21af713d37a8480b9d861fc5d9153fcec80901739ed663e5351f24d2124266b3d095b0d179dc35274d212434a099e3e52486c7c27b39958678fc2414ed68baf88f22693909195261963e7b0cacf080a3f133d9dd5e0fe266be73915a49ed66e923e1870d10942b3c0de9959c7e6b1b2c23c8b2224731fe39c551e4549d9012ea363c95f89accfe4048d9ee8f06e709fc2cdee1ccb38fabd3227a27b1d3b93458d5fa0c4c4043dc4cca2027b3fb0d16cb)
(br 117
(k 8 5 13 0x96c26268bbbc919bc2665a27e470124e4c64628493a4e2ecf0738a88b2cc8996d0322e9325a8a92319e7b270b6819674324e9edc4b248d2b2473d15996bbc19ea79ec9e1ae91154fc7cd0e26214cf19f1595840cd64266a9f13d454f628457d368627b4f9aa9e4614f1522a9f13d24e2acf93bcc284de4fa2a116f31169f678450959bcfeb30e79e9014f54245a9c57847d762a22c2bdd247a9e7b67a191714f3d212751414288b67c366b1b)
(br 63
(k 8 5 12 0x6199448d860a1c26af2b47df24ae1af722a8e8aba7c84ace7a47d312ae73cf66a4ec9dce55786c9c4591748d9e4ec45e4ecf2c8cf2cd0307b458f229d332786ba49aa0649dee44d2324e435ef3b0f6754c91f40c4559e40e6a1ee1b2715f93c4d16cb13d285664ad9e4ace92670a30c4487b3aa9c65a2c3d89f60a469986895cf44588f26d244589922e3f0d7088b1746f1864e47a45cf49688b659948a99e598cf10a50acee259256898b322459cac9b49a18b30cb59b3d151ce22d9f0d0b353916182754cc7e6b1b)
(k 8 5 13 0x8ec4c7489f79c7c44d863e612bb14e1f2f384abc476768f92347c57d0de64ad96f723e9d87cabe120a29f4590d7489f0f761a268b65c9c4588ba188b1161d1ef43a491f10a73cf4899cf85167432c90913e539d4538f345c7e6a29c9a87b619d46099e8b86c6c44d122261a15ef37c8cf1273b1e6f99b86f3a41bce99e8ca4509379874cb4932983a94460be67a9f04566b3126a4ad137ca733d799d2af8489f19ea119e853a54e2067bb2c2373d4f88ea73012292346e6ac161d5c57829ad30d0ee8b3d8af15e3bced661c48b9dc7315e7b2ba12638a2cb2cf7489329c27acc24c8b3b91f3a424d23a6cc4ca0de930ee5399c458ee7b9eb3c7b9321f3094989907ccf6134d3dabde691))))
(br 112
(k 8 5 12 0x1dc59bdc938c3186a191cf48f8c35d91f30dee23ef70ef89a0648deec3ab91744d1f2768992d9c8c318713abc9c4c93161bdcfe13e8922c8ba068351837a4c0659ab0eaf1512b498959dbdc10637a65771f87b048792743d161fca6a46214b5cd64eef11e57626989311fc6595c3d8648d032570f27277a1e8b6790f13f4f0819fc89c3ec2a7a2c8787f41a663ecb22a4554625aa09f437a65ee5061e16ca0bde920de99132ff9e822d3e225860e54fa2c215cac33fc562613257d1c8ba1e1bd16cf868850b3609bc13f1c4b6c14fa2c459061bd674f13d2cab4c358259a663f1b)
(br 119
(br 101
(k 7 5 13 0x8b09fa589f11d9bb0cea578cf23b09265ef2b05b4f9ee2cc24dee7f14b16d3e1144553122d2d0ea38489a8b390995331f09f6789f4584c40ff2d8fd4d3f4b25a9eb9e1223e909953222c518fe652424d6d71561c9c4c8991d24c87f61a8e960fec393c8c8487723e24cee7b23ee74c94f29f3529f311133b07f3dc8c22e76f726a4c4ea1948f5dcf627b4b91893149a68fe7995c55870f)
(k 8 5 13 0x95a7c990e7438adb9d330f22c06573a24ce4facc8b92743e7a1870f29aa1c5e027b1861a60229d1f2322e4c91647d660e7849097b9fc0ca7b96913abbad3e48d57091bdd0e4ed16113014551f0f1ce48dee1f2abcb62a7f619011864d0eebb09f95a465b091a1e65256f743a8450e2e93b9c555314c92da1c7d46c102cd9f272625262b0f137b285866f6567bac8790f8a9657591543a8e2e2467b0673d066535389f24d0f127499274fbac43c4fc7ebe47d4247c93d0cb6a34589f1222561e4add6bb24e47d2749b3c59825b6575a4d9f172e87909bd962eeb07993a465c489bae129f095a1e3949aec8984f8b28696c3f92375a14a6a713e0fe47cb70921d821a493a7dd61e50d13c8489f53e56a196cf645ca791a8cea23f5d10f86829e5b237581ee7b0f599bd32e9))
(br 147
(br 63
(k 8 5 14 0xe922e6f2bc086cb5d317599ec1642fc7bcaca29523e1a6268b2864ae2b1727a3b887afd2a4aca33a9571f3130bfabc7ca3096091d0738e8e534c54678c133cbb0919e728c12ed05d219f2b22a679a433cd28b21e738e743cba43c879ece728c2596932124ae2a257099c8f913baaa4ce72268b25a226833a913499cf0960851a074f2e30921a8188b14771396826909527ac133e125d7489dd04a0a268b13144d162e840ca33122b3515f89cf4eb0965a7c5192330490b2c5998228cc1a789f40d130d7b80f70f95b2c8d8cb89a14ab99621f2b7c90f1bc65cc66ac18ab0c3e6062249f9f33d12644c5e46d126f0f9608cb44a0c8d8832869360afe3e48cc11968f89f9fa0dee99)
(br 42
(k 7 5 12 0xa71e63a57e830f315e9e3a57e8b13d43e823a62e3e465c3d661d48194d90bcc75ba54e7b12b678e774898b3ce94893d3a4cb27b1f879153ac4b59e73ba62e4ac1bd9e33dd62ccbb3d12b75b049e8958fba682930bf3798248596c32721bc8b3ac6514190d54e24f44ad9e24607092e9824f4c30f68b1872165a7c57827caf9ebe50d197217b8f31f246c5e5fa444199674c3e3e99)
(k 8 5 14 0x14644d970f1e6af1d2bf0f9196aa89351946121f313a0a7c578af15e6f4c8a33e5215553e27c519d4e527ef90cba7c8662264304b29f1826f86bdc1170924355121a699420ca24d6474f06f7ca068909f3a9039ab04e909f8488ba792144b2e62122f328321009f092dabde643d275710f9a887cd4facb958c122f2b0c1818e957d3e1acf0bf418f32fd162241bde6b322cf62bcbf1f2609d26f1963b97e8b1967cc252616134d043ce9ea0d5c659f3094f94f32c79c8490cfcbea1e39d468928287a12b30fa98be5331f)))
(br 154
(k 8 5 16 0x45e4286c0c8b92b79bac90a2e13e7543637471963cc21e653dc5ec232c4d98c543793f45849c3c40d3e9909f5193b87a2d964c498c547c91229e2aa32ba4c931aa85b1165fa649326c0c4993e2fc81a7d3227d173f7985994e7b21e43e7e992aa9f8dc7c45d2361830e1f232b6a78c323dfe24c8f30d23061ce56bb99cf4b878bf9fc5c435d655e1ecf126519317f84ad4161d5e1f1527e1469987c7d8222a4551fabbfc224992628b8fc0c4acf64aca0a768b425264c94f4ec32c8c2c32b32895daceb1561c3d9610f59b3c4f9173ac5430c757390f45d9f0d1164554e22d034f82fceac14cc7e367f)
(k 8 5 14 0x242af15e32dfea31f232d2b9088b23611e2a7b75b3c53e42424c39183b8de9905999f4190a4e56f728222ccb908bf1f484996f72bc454eea319e378a33b93f5fa2d26394f91f32d2365667e27f4faac85331f08bafd0632ce945846d666f22cf60f6e922644e361a5d2bf0674588918214676459f26523879918c13e432a25cea34387bcece911f749bc44d8240c749831f27f1334874c0c8fbde828b09fcc6267b84fd828b0659ee2a28d82753e63f092024565633e062fe7f174983ac6c3fd464b52b8dc547fa2e48c34a432d0757fb2e37010b32263648d4648d821832398bdd8648c3dc6c27b23728891be43011264849fc0506f711696923505ca7c8cb90c7d327f))))))))
(br 91
(br 69
(br 143
(br 121
(k 6 5 11 0xcb46c8d22a32d3793a7c67a3a27c33a268257525bb96b98c0c9e8911225b8dc3444d2a12251cdc3896c53d3d7e9222466e6fb585b81be49ba764f9f211355a0c8421b4159a6e1c42dcdd3f3f)
(br 129
(k 8 5 14 0x32cbba264d52db5d0cae96b93d1c96aba2636b46d5daa91b304f957627410911febe929210511fe2f2d7e8a0c95f2505471fa70dae634b22e2565a21cd9c0cfcae94b8da2649c96d2dfa45d5d1fb2d5067e3f49f24f4110f2d6fd9ab06aa2b2c118341748729836b2d6fd98dcc4fdfaa193f8d93f27efd27e7ea5489a829fc951b1325192a44e4a7c8fd9f87ea1c87a64d32be8d39d2ec27728e51e622274313efd7c8fd4c59633c46a8f3f8d87ea54608fd4767e4114e8d0a36088ed2d359891d1b3819f92507fa592afd0f6a37c996d73d1f23f48a1f271288389453e0cea34c88b8fd289eda68907f8b9325553f8e9254f8aea274325a9fc968206cd06b6ff8d86c9cc86a1ec10fe890e244c74388fe1127f4cbe6d6bf)
(k 8 5 13 0x30450e2a13f155fbfc0e27b26c1c8786641cde16cff0ce3789fa770f6c8839c4b6513d8650659dc3cff46acc4f61e077a0b062e2629ebf47e867af86727e7b25067b5c9d0f7c833c341947749be57e214879dc8b84c94636892be1ac3b8a735c367a8d15d3bc262f93be964ec28a261e2fb090f4fc92be67a6559c4c899134ec86cde360cf4ee6a44eee2775d3963a132a7d0c41d2615b28d5566e529e8dc8682650d6287354f5de41e1a8d87b2c8ba7e0ca5722e7f28f3f13d3da8e245ca4b5414be1a504b1d262e4d2927287186a7a2343fd050d60ba6960aea327a7f4b4518713f4ff3b2868383da45ca90d2dfe4b438a2a1c53ba59fd3f2961834b3f85fc967f1725e92c3626d3)))
(br 129
(k 8 5 12 0xf97e88ed2e727b0fd32a343286743ceb46a14869398ea3624a9b874d2ede7b7f851c7486c6ed65b23a8693e45c8da4a5106592c3d6614387c942fe4b217589ea822fc8917f6b86c6c9e93986c745fa8223d613d86513ebf28c967ed90b595b5adfe56dfb0f11d4f61e8d13932e4e2d6a094119d6e1e5b0ea3f67e43c12eb717a1afe6249c49e1e8d3cc9f97f1b8693f27e5b1d6879494e4a5a93657ea344fc9fd2eca4fc8ba7e8d131a595f9f996b7612b63669623b392b7272734b2d93f87cf48e8b5d064e1fd270ca75ad9174744e522ffa1afe4acf)
(br 137
(k 7 5 10 0x12f1668d11b2d1fa468fd28238c1d3da4961113491464bdd72d7789f2fc61cdd497cc543f869d06761233f8b897c6c555233f2ba30e9b0f12fad92fafcb449dd60f68587b2e1b0109b9be5a8786525a1ae4a519f8ff282494fe0a32d59b4c1274197bac2bb651464a5255b215ff3f8b85106fa5a1eb308d9bbac978bf92889b3cfe1ad9)
(br 141
(k 8 5 12 0x2140b677598b3968b365b3c3cd9e086a18a33d8a38b8e5d645c27e7b351662fc59cf5d74928b644288edc5b225eeb21e42454c30eeb332dca2cc1665b79b667f011962766f1fa5265a1bc9fd1e768d24248438c949e13b879946f149209c22896e7a7b598bf0ead921e43cb67b27d4645c65c0421496a42d95fd6d87070518384a9441dd2d67d04de13b878df010969ecb64fe1ecf46841cead92024ee0e5b51822eb33f95b83b6586475e70d)
(br 121
(k 6 5 7 0x4ec8acd49bc8430ccb9a86ccfe4a0e232b654390c1c838956788acd480c867623452e2a9f4859727)
(br 117
(k 7 5 11 0x11aef4bc28d4150c498e72f3a9332121a9e92f2c6a1b3d9625e3943486945b32511512b255989dc961a1b3431252867b6c8e49990c1c9287cc5492c365a10f46accd3658f932e8624b3548492c35159dc9c1dc9b9952611a51a1442a5a4c50746a4c20e773aa1e26e33cb51b6312f98a0f3b8a82833592994699bc13f0d389494fd0f27f07929449693f8393586a35b317)
(k 8 5 13 0x496b65262a09f49cf50d93c1c5f93d2fc8942a0e07f4c9360214d80c5c9fc85b30f0b312f7289912f80b94ef20292cd6aa0a3153bed665032c55de8d1074be0277883b0e6a908a4bf4ef2d70d46cee1ecb07f26a98d252d8a8adc85b25247e8fe8b8a3969dc4b4ca98a4c97b2c3a90d071279451a979170ff4f92832875389ee42d9a58851498ab944d5b236527172424852d8aa7a396634b1ca979fa1ca85b5a4a146850593fc5d2180cedfed3)))))))
(br 117
(br 59
(k 8 5 15 0x21b132367cb4c4685d234b6b314f9185b3d83fa8e4d4f723808a3a359e27e87a356607b9fc8ca1a46cf8192f7c891a429f13f819037cb3cc20afa0a4693c3473b6434e4248d13869f27b10d2d90ab337c949a9de0bf97c4df22cb2512f92be4ef67c243282976592c0d1a4fd4b28252c9fcc4e630d6c9790f1e6825349892c0cf64842c35d3dc94435265988d69d352f25e4be261e43cd364b410ca2361b3528250879478d33a89ac351a5322626b4f699666f6c9352c697cc424cd314c7946c1e2b1708f91a4208d2cc3c2361e535989f89150ebb237794123689d3444e1e1ce468d1be1a99)
(br 79
(k 8 5 12 0x398fe990de9790d93ba44860e1ce59c9486cee4e32c79abe3614144c3627012aa21b2721b1b5389a94e37c362e3cc37c1cbf92b645794e46c7c97f1384883d2c83a4e2f1511b799272be261b27f22566157968cb2be5f1346e120fd96c4c6ca07271b244dcf1b5389dc6d0724f3f079c6e8246c6735226f913f3cd4f0392cf429db24959619653a4b01227153289922e174f2a3182404ba7b4490314f37cd44960640db224ad93da9e7b23)
(k 8 5 12 0x3e64651d3c10b0151897c044c59f17499942152d1f251c8d4f3d27e1ed9e1263dcf4e9058a15df158483dcb4850988ff5b49b3c3a61f158ba54265de2661e39c3290f73a354e08243cce838ca851414562e848b127b09779e52614249ba458b641272d26b3b46c543291a174f92768d2dc94199170cb6b968e92976b81a9c0f33d49840df29acf442c551b093f86512d2da34228f289093ac5420bb410cab16c896b6429cdc6c943149a0c4e5b5f0d9938951c6365b0e28d9271177ca934f50832ac5b233b5925283272824d62a8d10a5562eb19d9fcdeb3)))
(br 101
(k 8 5 12 0x44d0726467a129520e2430727883a64eee5123839258984cc8c8a912c38d8f344d5e9f24647c990f649b0c405873b1332387bbc899133f810191bfcfec326636276ff265a62260797399d26143a0a467b8fc24728f2448074f33d1b28a9952619453e4a4341d9eb649da7a44c043294946c54fec32661eb32b649cc33f8c30a22ccf325918b3a3923048ca34b27aa093dadc9c494ca585252ecdcfe0e244a467f4fb0db226491cf42cd32898f87f48c3f48796cee611233b9233fc259f03)
(br 141
(br 89
(br 55
(k 7 5 12 0x6727a6541c5250f46851282729648999443e7619563073f84488986c7c91c3cd33586ccf44493d6cc348f91f6988927ad923e396928b934a13fc1c9191727b236c9418f83b23e3920317076194898f99e770f3dde44294f04f9dc3cf6c313b23e1452a7b29e1e1431c91a2022c63f3ba0c3cee1c4d330c4291a1c4ba1b287cf4f20b2554ad060e5b)
(k 8 5 10 0x2d8e6910ca890731adb22443c871619fcb65106b146893b8d94f84d4ca194b616e027f6197467a3e47c1e64626a656196cfe33c9a87743c8b09206c33990f0ee1163f09079cf63e14479c7ccaa735a340ca8535832a144890f469dc1ce06a79e8772432d808771cc398ec51a1e849ae3e9910f80835a7c3c9230f6c86543487a06195b2736791304158a847fa8f1f10f6782d9440b76160d063e458481067a7910f9a99423a2447c823fcbe14480904b68d538ff10f46a9c1e49b9237f97e7a19d121b325329fd867b))
(k 8 5 11 0x6c8c18989aa4ac18f8d908960a661a4550922aa722e0fee783a65ca41c41cee75207090ea41e2b174a877246911b2404c208e359e647172264563f09246112bf2be0241c86a42898fa653ea30d9928998f8ada3e47c44b64d64051f18283d04b66f8688948448a427723e90848c7d2137c948392d8a87b2be03174a8a704cac47b9dc04265cf0720e539331f72b4c40cf6809071232dc0c838790713f8de890bf244e707adb653ec3))
(br 61
(br 129
(k 8 5 13 0x6574c5c28c51ba62e610b2a6230d6cee2960f2a787865424b731434ad8a094f5bb0c9566cf141474939de2613ea7869131233a94c1fd6214b32ac4a608665246533b89194d3f6192b643a4aabf48a04e555fab35382cc2fa82a33648b170512148d59a9ec224a496820d93f4ba91d8448ccea3adc5c48ec213f9284d3f4cb17a5984ee4fc9f90efd13e611470906759a9d131f11f4891f5191fa089523e49ca6b3b5891896d0e8251ca1c7c8fa4727272749fb3fb5891ce43f4fee11232f8fd0bcb68da5acd4e24e3667e36432ac6b63653723b5f246afc3e960a1338a5c3c7f32c4dfab3618a30576994c16e7e48df28f9842e891bfd2747cbe3b82296c17d225519e7c97429c8a7929844e4e8f91358be42d82f96d264532acc8f8536ca761dc3ba8ca7ada7c7ca564b3d)
(br 105
(k 7 5 10 0x20e9506ca434b838f9898898e744cdf0d0af89be64a7703b95d8fd2e0e0aa85366264ec2dd6c8687f0cad91debf131b21c465b5c1c6c86c9fe464edfe5392acc2bd2d838428b338c1e2a24d130de2b3733facdb25041be4b0d0be4b44492d839fcdeb307f60a7e244c186a563e0d9a1acc49a56d629a6cc047ec7d6b27e1fd6647c6f4ac4e7717)
(k 8 5 13 0x47d4eef49c19ec6524d9a59391bc6cd2d4e29c42a2b492c63a62b3b2861bce2d9109a58839bce71f3c874c5432b6484a4b1f0ff3b9fc3c495f21862e10f17328778ef45e3f094a84484b4fd4963f4b2032732c5c1ce893cc253e47c50e3f0923ea7246364958b83fd7ce72825064a50d5914f711433f4df4b9ec7df23647729b3d86c9c6c9277393d526768f83b8778fd264a2471f848919b24fe3e7307373d2d4f0f59c4c9e89e9f27f1ce918fd8a87344db2475371ca3c912284899de654999c2c4898aa0229f15113011893d1c49e7f9dc3d66c3)))
(br 157
(k 8 5 11 0x60c0c7e932242bf2362ed32061e481a862e45d037283c9fc3fc0d3ea31261dc3b90f4999c6994e2e1630f1c4485a647c8d879dd3234cdeb30b321af36981c4a69f1b30324236606a32468fa0640c919ce6f4ab4c4f91a4f5263fc3667b033f8d337ace4a21e9312380a2ae527a0ba651c49c8ba2c45d239e61e2473d1c465091c967b033facc5193d27b2381a7d865b132113238b90d2464850d4ca7de6091c7d328b8f393a8c28c6f5893227a48d1faea66270f598899caa30c18093d455ca4f5370f2471fa174ca3c99c164fd9e9492c432975b27f59c3d866b)
(br 53
(k 8 5 12 0x6f3facc6c8e79389fc963f0f09ebbc30d124f5f327738ef2ce1ea30ee494777c93f22449d3fafcf46c8fe3359b4c29cc33f91f0b16cce4538b16ccf61e2652f14d8ba7c4fd5ca491f59c3d461f2770fe8facc4c966ff69c8c5f90d23f354f87713f4ac7da6f31123662e7788912545e3e657c89f6186c9867f11f25a8c8f94d2367a23f3149436586a6853d264b3dafc3d663846c849c54d94fb0c6c89f47c4490aef518a745492828b0c37ac67ad90cb1f87ace461fa8a9b29f1fe454d94fa8de63cc2ccf93fc4c1dc28be43fa7eb3898b30f94367e7f9fe473d0ff98949186f989c5411248cfe48e7f1359b643792122a91c5d2a45d217288bcb53d27e57ca4cf6472559c7da74b)
(k 7 5 11 0xef1de9f20e1626194f3d1d31524a14e510deb19eb64848514fe4b1f87acc4f87f9dc8a9b29f13eb35181d438c253e9357bcc495236c8cf14c23566a730c2356661dccca1748fa8ca3a3e47d47093b90f0a69f126b31413e4a71d086245661dd9e8e8a32ce3f091ca2467f28e476468d59a9c13f59c264a126496beb327270cfe3a13153bbc4d5661e61f2591b0e7b03))))))))
(br 97
(br 69
(br 131
(br 154
(k 7 5 12 0x49ca497f1b1fa32e1e11b6f21ecb8d93b10f49a1d773d14621e7b45d425ad965a451a1ecb9e87b34e920653aa8d822841cd2621d968d065279461cd761966713ea30a139aec23c9e51d6cb2697e86992b7095c8d94690d6c6591b43d1acf0932dad62c317469647542c54798932ed0f469a701)
(k 8 5 14 0x3648a89fc3d433119e215c27e9e669c847ea372d11a708d36c8e1ad8428eae167cac43dfa33e4e17f173846cb4c3088ba8cfa4ecbe24a3933cf738d247e8cf93a1ef90be17c50a8c93c94aca5e7d95c86c2090b64cf38d0c3394619e715fc9c484cf9389dbe61e19c1cccf159fbf44c890b64e21c4bed32c8e121c90c54699f24397c1945f21e1ecf073908d386afd0a9319e2444f4686c82d9a49093d0b3f24a9088d12e6911a16d9e85a4c6dfa2ed2169bfc90a023861e698e12427fbf4864b46cc3c86943908d987c6d9e3641c38126893c9493c36d6710939c61a0e24d90a15ee242f72424850a242f738c9c6c91e42b4c67893699218dbf57e236fd1fac121e908cf11a4d2f90f32a150e6f))
(br 126
(k 8 5 12 0x1431264fd1b286332fdff250bf8d8691c45867e5866a65126bf81823d7f0398893c0ddf5b2062cc9c87f99cb33f2fe264744bbfc9fa7217f1749c942787fcfd2e0f73f59c4eb6d913b27e6a5f85089ab2ccb43778f92fe2650c1fe1ecb06b7988d77cc425cd24690f52c8d77d24a7aaa13e33a9eef14242c3e926f24e9f8338678ba7f4932dde26a674c498cec2bb2c4c4e665d261e9395c54b5a7e49d9619697cd49f8d72b799fe4b4a5a5a97a4e6f0f993a5e365254be7e932062927ba58d99fbfe262ec518ce931267fd24d90ff4952fa487b6cc4cac96352dfe5184bcd498bfd1f030f926b69a192f16998e1c8ea7cec958ef498ff2767fcae9219e41206699ab2e1e5643fe563fe07710b33792f4944fcadff492063fd0f3f97656d4913233d3f6992cd6373d)
(br 141
(k 7 5 10 0x95d2467b6467a7a8991743e56e10f7869ca394365130d21f2b70895d245fcec7293b86c9c43e2643e56e1ac9bc489ee24433cfcf746846b2c80c5ce53fbfc878910eacb12225c42afe4a86c0c43d0a0e6918187f9fc46c3d973d6792b224b325a928449ee1acf04350a8d6787b494ff3d22e9f86f2fdff5b6ca2b35)
(br 121
(k 6 5 7 0x2451540490891486766f286485356c87ca43437b9c4869159a819dff034890344db28d24e484857b89181895c85b2d3)
(k 8 5 12 0x3fd0f2142fe4249e1e9321e4ec87a4e022fc81bfdee3646cc3c1fc3ab643fa1f3d81cd443c9ec0e6a40da6ff47c948986f22aff21b1310d8996c37cec1c626933f89e9ed391f31310d46856663358a88d0bb468933fcd6033b12647c0e1ec125a81869c04f79c90325eef1df0f09f8acac779ca1ec215de5f268929fcef89994a19f28aafd2625a11f2d60c5408f9db062b0f40e6a3dc8185fa19fc80bbc3de860d92fd0e2e1b27f4bc9ed2e26d37fa8c5187f1154edde657b8195153fc9e26405154ec8aa0245626e51438e8e59790d15d9dbbeaa11b0d396273d10a199130b2388cdb229251a162b2b8792f2772724224b376cc0c43656928acd55264948d02fa151acf9e88d24a32a4e02404852623f8428ea5777dac508a13d8ea8f8ac3e6a22aa4c3cef1214966f032071308d878509c48d6ccadfecb)))))
(br 79
(br 101
(k 7 5 9 0x35995271fa1c2959e60ed91264853583893c8c1ae46c177846dff4b7ec5448cb62cc93b3c93c8db3031fa4d5e619e712d9138d85f2561f64acf81a5c869278a8435352eb3c1959e91c96064ad3b13b93a4c195153cc8dde4d48a88db066a75495fe7f)
(k 8 5 13 0x32bbc51a3c06549c9d471326af31e647849646a33cdee247256cc0c4954613532a2aa39181fb1589a8d262352548db23fc798fef724ad9818d9089a475781b047b8fd4953781bcc818e11e6261fa514890e3fcf921d12a32dd2c7b9031157e983573f8c13f47b9c2195fa93207350f29ac8d464d4fd2068d20e41c86a45b271206434e11de86d55eec1246435356c83ca4dc2127157ea8cb73b0ff48e0625c60c0d9e1fc9726a1fe46a314b5187f1470760a4e2a12efd12f0708d8192ef320e918839c57ea36ccac908a33861a4566a147270c13acd467bf4898fe7bcecd23fc5b24212d359582fcb649e7b3592b3c919c2f781841cdf0d07f51c8c38847c1cdee11fefd17e2d9464aca33f87128c44a3eb61cc234e68f112a39ecd5b31b))
(br 89
(br 63
(br 101
(k 8 5 13 0x49d632513b93bbc554d21fb1546c3c958ef9d8474cb611317bd3c3491d46cafc9c633d1432367b2b87877c9cf712b2824bc9e4b03b58809a4195b2809666a5d0435b3259393b779257b8431fb4b24211b3595b3ca0a760ca588fd18cf6565243f66a524633d0899967b2ba5d7e1e9324e4edde0be92b660652c358b7131e449696ae87501135526971587c8c4d6469594f1948a8baa496e867b859e73233dca4a6a3be727ecf6062ba9a8f28d1159a9a636ff)
(k 8 5 11 0x1374ed2324a6f1152773d89a46257497fd0c16c832e959378a4c94494b6d9ada2a0d2d94ec48d9f0305db7a06ff9ecd43d83e5df271357fc6e5a46c9a85ba1c3c26a698a8930de6923637a24f7019db046c8f922a930de6b1497c9ee7a1644f64a4f61e931ac4969e4d4ca26b256c8f943e7a7b8189a9ed13227159d86f09ab6439c561e7b9589ac949aa265b1356cc3c2e8b24966a8d09ac3db214f3fe93252d9be36fd))
(br 141
(k 7 5 9 0x38a147ea642fa467f832a354e830fd4567e48cfd14f358784ca2afd0e241e6a7e96dfe970ff2f8fd43c4d4fd9ea02ff538e126f251b30f20616ca4c3cce5d21eff679ec19f07a78cf29e1e21e27b3c9d9c229ccf7e99cf63fc809358a889ad90c9b8d987b3c234fd3ca9cb66f)
(k 8 5 12 0x1070df2b19ecb1c28aa561072d9be4e971fe1ede64d44964e49de7216789a9c424b2767b2db30324640cce798f33647996e960ef90cdc77890b3d272765bdc8990173880b9d0322b2b106534154cf353d9552362b3b6081c4de5b19c4683299cf72b8389ab3c67c8d3b093778f7494cb430e72b02eb3c2ebbcf60ca6b1061951542d2c7b9c458c5d4289ed7cf2ef4999c498f7388713dd1a9765c3c1be5611b150792f8e72b05b37c9d2e24c9893f0cf4f929ec496929a83dc952b49b64779ff3d818388cea5a4c4e6566f135328a7df4a796995cd64a5d11354d350ffa4a6acb92849a6acb4ee4e0cecb1431ccd4988ff3da9e573d06b49839cac4bb2ca792f3b46c561efd)))
(br 114
(k 7 5 11 0x43c5f1a6970d33be4634c4f5a72b1a6bf2f8bf4ec95a7625669cf4bf239ca8c39c9597c970858a86f4ed2f2722b353f90110a80a5c4ee271569c6c48dde0fe977b842c3c438329a50aef8ab2c43e7a27695c852e2567b10a1c2858a8ef4acf72f518e71cf0f206349fc174693fa028f032ac4fe7ba140be7f95976809ec2771342c56362570f3844c64e07f93a5dee5d07b2767f878970caef8acd5964f)
(k 8 5 12 0x17c52c752d8a11bd1e1ac4bc721a6f79d96d0e39c43994405ce6f1ce06591ced0e5b3fb04938932c31311a10e7350887378378ca1f51e1e50a7349cae2a0e60e73149cac4292660c4c21ce67f897aec5e5314bce72b49c567afd10a48e7a7f87f0fe651239e8bb4b358791832f40d760f23e6ae9324660c0c10e69508a19182936357e1efd49c5656a312324687a78cf4544759e24c87cd62b4303fb062a21e7f2720ea7f10e6aa391c04ca21e2c2a4bf4720fea3918690a2fd49c5656cb)))))
(br 79
(br 117
(br 145
(k 7 5 10 0x539f32d21a80cc53d1f240e623e5039e84acc52109958c3486be69e46d134c62f270aea64a74681fd974f5887f1e67108d28c7d38a3d018a860a9c5393f3fc967b350525271712ba4a7ab17492d28c999787b1627926596ef)
(br 154
(k 8 5 12 0x1011fa80c55030cf79849b2cfd2120fdabd869ef38acac80957868b08f345b2e2a45683270834792b7e8ef12641b3e5f1727a58946598a0cf4af365e62c4468e2cf0cf478ba60c5e1b1b1327991b45dce4543fac438b9c908f38ad3c8ac5f0b070f38da062a72720e9e90746bce0228c5867a38bcdb212e8b13da98329452e7312f79a0c11f5b11f172af2b2892c28996ab83048fadc0c46c5cee40e7a51d170e2aaa5c8195345e4ee795a4c3d865a561ce3637848419c495bcd47309759f25)
(k 8 5 13 0x15741cf30ca24cf947c548491627b2d739157cc4c8ac5c3662e1c41ed9f1711a99a390728ee90c13d91538a2c9090d738512828f0a238bcdb229a38caca68870d67c944adb2518e76087f234652c5d3174987b2569ea268f46cc10553d9211fd32b112589be44ee2a4f5b20e3157c89dc0434b647190bccdf272361f27ba39311061dc3bc5d2725678f922c4ade66f29c52657178abf445d9e454b137913196748e989c242571533dd2524cf7ec5d26ef)))
(br 101
(br 145
(k 5 5 7 0x679c43f90738c9c28e4e484f2ef0ef1fd629922a4c489c564f090fe46cf323e6b25)
(k 8 5 13 0x898fd8f8455c3130ca458a70749841e42e1047d3e2b3523eef7f90739c71126ef12b8382fa6a718a932e1aba8c7e8f32e92b41c958712663e47ec624b3d47cbaf39aabc839469d81d4aa53c978ab3c1c460a2e9e0fa3d9564b1f79867913083518c1224ff1f4ca12e70fd9a85bd012664a84cd52ef32e92120ea320e899fc79a268b0cf8383fac6263f46c8d99a8fd90a5de7250e7898e751c25272720e4ed468984bc4d3219f257e84364ae719efd2e851cad1f226993f45dac939264418fe41d17491064ad1692bf5fe1419e962ff20e8488942546e79ac6c909359287149c95a2c4e4fab36c89597ca7c947fa12928f3aad6c929464d5257eb049089ebf5163f438d65e7318f8711fc92bf4929747e8afc9c7f848d93f5161d44b02d9533f944a625dbc195fa7d92cd59f03))
(br 121
(br 126
(k 6 5 10 0x46cff13b8a93515e5866b159584a92b2b2af7c9bc4abfc8a87d7ca761062d8df270e33f45cd63f4f20654c9ea4d9e24c2892b586df1b6c84f64e9fcec4397e26b697fc6e3f25)
(br 70
(k 7 5 12 0x1bc910918684355e95a7653040d3b9fbdca691929254ae120d99f92b81a1a710514894d169320629f3d7c88b07148c9442448c965614d177124a282289767a194849769a27b09ab94d14d92a7a5d48be5272715e0d6389cd2647d1640446e3e4788dc7e4a6f01764e95cf5263062b0911f38a2cb64042ecf5b335)
(k 8 5 12 0x6f1039890395c244188b2d9319185b0a6af22cdf4f0b64b90147cba16c831b295d55261ce9dc84245f2aabdd1f20ed937c94175261f5553062a09392be42ea442569da4e4b217b9214ac19e2bca69390a6b256cd341a64a4d4162f94991f9ac94f60d2530de732e93526a3e4bb09ab8494f62c96c4c94e6f4884acdea71744fd260de1469b1b9ac95b33d0d9379030534b6757ba2b2b49849d0417526459941092da4e82a31ee32cc44eccf0c25948f245ef4b49c95f21bc23e9395d048f8d933cbe8cf3646e5349c964210973a5c908752dc0caa8a714d2571b29dbe4ad915e478af83a631521a4345fa1a7d9f8a7c357daa93f91c7e6a71)))
(br 129
(k 8 5 12 0x3dd21304909822c458bbdd27b246365559a84cbfdc31b03dcad9e234a6256cf19e7190814e56cf1c5b22628fcd49592b48e6b09609170f677ac5d2931827487124470b651e07147cd49090d6cb86368b23e39cfe11f92be47c873be526919fe4e0b39e85b9cac5de24e89a62166f744e57391329a93b599831b70a8c9d87d0e7172765d23e9ecd48fbfcf63fc92b3e3649492c5c0ca4b8bc7d4647c55e3ecf19e28c299eec29dc5d26364958c18dc7c07da7cac1962ea38fbe4479258db3d16fd)
(k 8 5 12 0x29723182e727a24e5ef922c4962e8abf47f895c1e8e41d418ab84609c2458b192909494adcbc92b9d177c8f92e89ebe647271559a844c343064afd21247ce29d8c192cd5ce22e89cec1c4b68b1fa3c9379d83896d175915e2d91773cd4163478388b4d4349fe7aff70c6c1fa4ba593d3f45d9d8711fb3b838fd1747eabc3f907305f23e439df33d928e93e428e8e3b873be67b25adc9cf630422e32ba64e7b12724e79a5c1c4ee4e779257ca8e4623ee71fc89abc6c8977e873bf437b848fc9cf63a47b99f252dc1c4d4fe7e841db24b1ff1716dc2a3958a30f60ca7b378992ac9c48d3592b3c09989cecde3f47ba3e7d14628d333d7fb8636b3)))))
(br 73
(br 69
(br 112
(k 7 5 9 0x4c4898d344cfe44d460a6bb0b61de3f0387b0487844e7af98f89ac0c2cdb24b63f130de0cebb7fa1f2b8bbf4939270993fc7e262728fcad211a75d7f91d12e11b2b679134ae2b5d0e54d686b0842a9acf236574187b2c1fce2608f7ae8c13783f63f2725c4a91f3f6770f659412724fe7ad9898389fc4bc849ec7c8fa42ff2568ac5da707)
(k 8 5 14 0x3ac6f0de244a38f9c451bf42024d90883c85fe12f218fb4c14d827787f0fe5dc3c878fe9522a504fe43e4e43d0d46ba56626b0d21a8d8190d21a236073506717c4d61a53468df270a0c5d0d9389792b2564565f3d46935dee97587bcdc928f777c847bb648691fa087f067199c4759a9350a69a9dcbb11f3d8670d46c3c7b9b2256f79087f0fe2f925509252885f46acc3f8aad04e32187d0c5649a9092f8489b84ad56573587890a5d4193bad9616c970be7b2548683392f434344bcd4827121a0e2912128fcd4771d70327e75c34828d7983bc3c1bd2a5867e2ca9ec9e96f309bb2c65d6e4eeb13d9391d9f82d9437f9a40cf53ad8bf8e946721ec4a94b4fd3d3dd6c5967e49e7a5fd0ce70327e2ca65476961ff435f85f0a2670be8d2fe3e0f61fca73775c5dfacf))
(br 89
(br 146
(k 8 5 12 0x7b43c7f85f488f740cfe4ad3f256819fc9fc3d9e53176a58fe23e7b33e1e6f0899fd9632d763e42bcf674a4481c3c6599e7f9e8475e6d919ef71ce7b8af3cd2213f58d8e1e8d27e43c87b2d627f95d0c79898aeccb878cf39ce232c65b3cfe1e653037975e73d29648d9f072d8ff0b632ce787ac417cf62bc6f2d90939e1ecf10f39d9e711034259e7f95cd4488839e91f3886ca5c1be72435073f9eca38851ec3da351f7996c87889d1cfecb588d91e665c7c65865c3ebe3cc7b3accbb09dc0f7038791f194e92d87b26b0f3ad1b3d21ea3857dac2cda42be7af310f379c5b32b738174838f97b96e96f31ce1f43dcb2710f7b4a35e61be0e40c2db9c16cbe1c4fb3921e83c34f72b0533396b10f95d54fecb67c9c132ff0de2aa1f6d32b474a2d90cb79c7dce1ec771f45d94ca5bcca187f28b2d9efd)
(br 76
(k 7 5 10 0x16483c7c798f6af0ca839ee713bc7b88fa56e74b850e564ee3e71798bb3dc7ba3ef983c8438498be490c5e3efd0cb44e4e779073be02eb23e48e7a32c91996657792723a20e71a0c7ca084bb2dde7ecf5cf0f)
(k 8 5 12 0x5921ecf2264ae1f4327272c9c0e30f739d6c11f21cf4b8790f3e4b61b2af0953f8e787d2c4e59e0717cabdc25b9589390f42ac5d70708d3644ace321579d6f30b113b589fd0a384e216433e56839c5e60a6b112ee10970a6709e6563860e71659f4759c221e3664f2b20695b9c1ee1e7788999487cacfe435d6b17481c4fb1f0bb378d92ecef133ac8f8af29219e968aaedc32b7e80f6e1a5c8c7c8f9a5cac868e77eaec1bd3558bae0f1723e256cf21e226653f89543e4e24f3d77ac5d20e31f1351fe72cf1ce19dde75895c3d233fac5964acf90af3d8e29122b3526a9592b7c8710f64ac7b33b3c1ed35469f2af48c9de709)))
(br 59
(br 117
(k 7 5 10 0x21e45dfa05911ed33ea8db21e626b2792c3602e721212b849c5e608d95c2497c5d821e70d1ce4adf247974479fc48d0f869811e65381a364a12f0f7471159890d96a5f498bba5de40c37965048d6ecb6392c5dfacf)
(br 101
(k 6 5 10 0x2c4679a6e91ce8687b1ce97778f338473b9682991fa3c8c1698185630733e420f326b0f9192f1a6bb0fe7983ac45da4e49e02e710f9ab3e1b250fe728cf11558d0ddf09)
(k 8 5 12 0x10f2844e5deb11ac3847e425de21f2b1dee7329ec28dfa1fb2b3dc7bb3c7391f9a9faa37c8a32361af31c2424657c982304d6194588b132984f623c8fbf458cec3e63e7e879be562365cf2b5f9093044b9634768623ce79ac944d54b47dfa84877d6d2b3090911a0d2617ec946c9832b4b9ed9f03097748bf378b19281347958a8e2e25c4b9471d0a3328a330cf439d2e60c7d321f48f87e8f77cbcd7e9910317ef34ca2f3b2592b23c9183d95a8c1bc2fdf29979a5c51b04d623e39e1b251fb3b1de1f477984caa33db4c2462e23ca3a46d39288aa5eef7488b85f839748b91711a2467f1fa59ec8ea7ea3c0c4952e096be62efd338e922efd3d92d4950f60cadce086a125560c3cef07d8f94347e2efd67886b04454a36087d1f3132932b7ec5dc2bb)))
(br 74
(k 8 5 15 0x7b20ee107cb4de61e6f933e565f87f3841ecbe7c88f97e56d383a14434698f32b83ba46c8bf41c60a0f5317f2b699bc1ee06658cb3f87f0d941e7e850de7b6986cafc75b2c81996758de7f176308eb28c379ec5d9d63d9cc75b2cd21d66f176f92e8a2fd0be379039e8ff8391d15f2795b4dce4ad0325633b2c9e87d1ec3073551e1a6f95bac1648e9d665944fa7f1d63ae7e17e7d81bf59f251963a4cb3f885272e9778cb1d6658cb8f9fc7cbbdcf091de7091f28ccf2fe061062fe3e0cf2b73bf5763e42bd77074ac7e90751b846c8f6b16989281ee5b3777962e907b0e72567bf40f647c9411f27929fc96bbd9e435632b0d358c1dd717)
(k 7 5 10 0x133031d21239ebfc3f93d7cc1d32d304cc3d076588389995b2cfe12195b2cf923e47e563791f4c8bb8bc1da6e725e758eb658bb32dce06574ac44c4b088faccb4958f3492c2a4bf5d6cf8b92b32c9e85f2a9f48b9d6659fc27b2b5d865c3c17d773d1f29f8f92ee7b2b4bb9d32ef)))))
(br 103
(br 89
(br 61
(br 141
(k 8 5 12 0x29686c9c93825afda4d2ed60ee4f4f42da2e255b290a847ebcc8f93d7ec3eb26f12a819fa50e8e285031fa4deca41cadcacdf5929a93d1e2e5d2e624b498780de8ba4cf4a186f45cb4878b7257e8fd0b647cdf4970bfc50a9647e6e11a84cf51f8783664e2b36f24ed937d2d3714905da4a367a5763f0f9594b0e145d7447dfe21a712934b4dd1687d0449e730910f8687d0e251379fe4dc51624672ec94b735)
(k 8 5 14 0x494d90e24966b0f08fd7d2587892cd5fe8b09e4d4e243dfe49c38c3cfa84850e1e8d2be5acbb279287f0659544b9a99c32a42259fe5b06725416e6af98f9f48f96b2d93f43c87a2dfea703ecb53f41c5c298388ba8d2c2389946585127851258ba5b9a95b2cb3d0ff4f7fc95fb0323e47d5e3f4af87e96dff2524216ca19a91a4fdfb1f8194b05f4951acb14e0b692b2cbe2249f4717453e3e0aad922e966f93bcc3285f2d8650b68514f259a9172e8a720f21364de29c6f4fc48abca19356c92213c9396d97033890917492aec2e97617caa510e22ed037f85f2ea451a3647fa2c9091757c1dc224a4e44f45c0cc08b5c964f073f9311cf2706f19665458919388b9bcfe1ce839bd1b5908b65845c0e86ff10d8faba928389433fd1a3ed04938e79ec950965cd61f2b))
(k 8 5 13 0x1b2830919f4de1a4959438d9bdd220725206ff21249607230b6284ff929a5967f0ee3791f4585ae6a8b2921966a4d54992c6dfa41c929079390f1c5172b116246ff43e86524494ee597e845bfce21cc7f05b7fc94bb1b7485313792bf441cfe24a2e8de7f8d92d9196c4fe1e3fc6f1fe37d4c1ff6b27c0dfa8b42837c6c418de5b1224d437a15fa8b7993521e7e9dc4d527b591b7e9fc2f8fe1c4938ff4f21e270fd43cee339a85f15c3f429c3cee337fa2d968d))
(br 69
(br 121
(k 7 5 10 0xa70b623ef95352e7b14e32ceb351bc9298d7c8de3acf915d8f91f12f03a3c868636475be45a5d70d28886a9cea7105b3e69e29633236a1a5ca39fecb9288da5c4fccb4b8e50efd2368fa1a47d034368e4e433a44a5bf5fe27f0336465a871f11f23f31818eb86d1ca19b26f2727ebfd2e8d)
(br 129
(k 8 5 13 0x244869f33510d9a87fd0d35388bf42c6c7793587b045db2c4d5823647f65a1c47c90d3c8f89787d0d960e25b25e3621e5b1f2971fc329c64a2421d69711e3393838a5e86cb0b64bc6e8e27e8da5c96256e10b687b2c4b84bb863f1b1224e66a3fc95fe7b11d23f436589750e3621ec110e21c7126976cb09ea5ceb60898934bb6589e6a304cb7fa345389ebfcbb8784967e19d81a59fe21e33d6c87d2c66a72d96b38420cf447c93cf4a24f54327b397fc949c8178e2519a91ba492590833e043882acb571adc7c92c6c663e4ef4ad3d2e29646d0fb599446d7e658f99e8bf1fd1f4f44e57e517fc940f76b297430cacb8f93d27e96944a4c96374f4391724e4b52f4f16352d9610e4b4669745e9e45c194cb4bd3c65a1f312a654ebf2513cd48b8cb9893d5d66a0ee671ec85a4bfd1afd)
(k 7 5 10 0xa4c3c878fd90870c84e71b1fa24f0d7b9de50d072863a91b46c3c2368d8789e6a20dfecb0ca1c4ef4b87cafcea1b33526a6ca5d1a10a65c9c6c8cb4b8ea4351b350f65f9bc364663652e3786f0deef3a8f946d0ce6304cb1974310a65c9c7ea3506eb)))
(k 8 5 15 0x8f09ec8d0ae903fa1e12cb12b8b92ebb15950c81a860df250ba8ac266a8d3f40d981c96863e51a0ff22cfc2ec6dfa973d93520677c243f886c966a5788bbf51a83040d065d45495a1a27b0928f25c0a35e6a1917107257e84ae4b4721a496068d12b7992581d0c40e4afd206ef4b9edd63843a85b25dc3030ea16dc277d3c8d92b77c24106752366a16246a3c2361e7fbf607256590f3acef1094383f55f53469cc4347ec5dd68307ec7e2e32c75b04fda39091fa98c5c2e85d438eb196830ba5346c966b031d68b895c5e1a305c3235d9dc9292e206fd0ea7d65881bf47d0de3a562eb4188d91f81bf57620c0eb3bbf5e61fb030d228bacf33ea5c1fe837e841c5cef3eaecf695)))
(br 88
(br 89
(br 55
(k 7 5 11 0x1fed324e0ab238fc3c95a1e1ac7f918969fd350792934f2db4dfe384a1a028fc3ceb4cc6c3950a234b202dc8cf6ef236164d68d8787b1ce0d6851ee2ed36c8531498dbfc338ca194a72321e49d0f8b84b67b437fcacfe4dc14cff2d13b1559d94cff4775ba4214fe10a7f9186cb4c4cc3c9649c96a3ed324e48da6d912a1419dc54ca7f1133fc3cf650469a6450c5dd707)
(k 8 5 12 0x28cd342442a121cc771216597d321322ed433bc7c5f928e4468831f4349dd461dc47d065742597350ee0b6771d64b0972fc8d1af30fa42a56132384d39e9950624243e128510f3587099506994b86595c32d1b92890b2e76991214cb84298570d6994891b32c3590325a661e8d3b83de127487b96b819f49a9236994e4acb3fbfc495a620e653f8be235e64ac1fe77070d98190f95c9441e3e7788d46cbb8789e6a41c27e6569c94670b70f11a1328d8797c5193219481a3e9933bbc1b2658390d7491b0cb031b33f9294f14e127f9184cc7c47d22384d31de6551a1f3d1c32b09987899708429f427a6416cca484912ac95a67710f9190f0caa18d93d1431b0657490b172be41d436990780832b4e8f25299fdfe7b))
(br 81
(k 8 5 11 0x2642d85f455960b72b132cb9aa1c69865439ce4f4d34adfe1cf43206ef8486917c8a96183cd483bfe2e1f3030fe8187f83bfc34e0ee71fe10ee91c8871a7019ac5cb2e527679917839171a7250fa3291742a4a877c8f911397bbcf61f3534ec9d869c95f2e7236206a134e2e2372f23683a4b171c9ee6a041a6487c5dc23ddde871135790d8f88ac5c41a65c212ba4ba421e6523a6486a7317779ee4615cef1a63be3e7b1cb150d33dc1dfe77)
(k 8 5 13 0x48ca190150c961f22661a7b91a3408337afce94abac122e53786f11737bad0a0f37c9dd3208383c844c9b29c91b21b079a892be5e62144360f1709a309070870190a644690d40e7e4362725919dcf60dee529e45cfe1063fa560e75a148b9e6995f8eb0bee91e61bc37b650a20f530309fef3909dcf72525e1a4590e79593b80a3f21728690b2e7081c6d0624b074051f3dc84ee994bb4c43430c5c9524a918957fc85a61df170e570a0f390f640e1f25478255227b1fe44cdeef7490325c6983db4c57c1e2ee54caec3ce8e177478387f21e4066a69c964621ebb0c246a3e0610b070799d643d479196e5657d3c1ed763fc57b4e47250ff23f233fc252a53c43869cbcf7353fc0ee8f4cc8ddecb)))
(br 76
(br 121
(k 8 5 13 0xa308fa189769c84305060fd69a467b57925242fd4b87b26290bf5471f1463ad1b0d13b6985fb4cd648d2b2fc38a8e3ef912e41d0620cf63acde20c7b9e8cb1974306f959962ba9da4b21a18cb1ec48cae6a0f73f91c7ce247cf70f6af15e434deeb46837c6c2376995943496424c56929ef99ec7dfab30de3ad1a698699ff2165832e867104b14c77134cb4bb4c7fa4469a8dee2624049ad33f40ca7b3887b0ff469dd225a5210a79bdf33d7eacc20e6a4dc46dfe837e87b69a8e3e8b)
(br 115
(k 8 5 12 0x19a9c7c8334b9ac1cd2ecb12b3992ebb10e2edf2a30ef3da0647ce18d88dc7ca723f2120241e3ea36984bc7d96112ef2564ae3e4aca3779414051f69c857627ad311f8d895b4d763bc5dcad96971762ec9edada7072cb9421a8d3fd9625d1712f210a390b95a67587b276e50ff3d896a427b395a61ec9db4d0d8da8e3e77242485257f9431ec70bfe564941ee42d38385d24aff3f4928469ee5621a8d494143aed651b2b5dc3e7a3ad0f06b44bbc928ef51a1e34e42ff10790869c85d66f808ff24e9ec943f6761fe914864ad3033909214f4becb0879ed962ec879ee0e3fd3d7ecae3eb3)
(k 7 5 11 0x51c0dfeb315e518113310df2b7fc856613137a247fcac8b895bfe06fd45859bfc8dbf67abb0a34b523438a325f317fbdc958839fda621d964ec48cf6af3b8870ff90b4c7fa2e878f9243177eaed1620eff24246c1bc27aecf7217fbf5671f)))
(br 112
(k 8 5 12 0x2ec365233d8a3bf577172921a63dc7c8fbfd4e4548fb0496a2afd8bacc47d6623e655d896bf7022ec1c5fa0c134bf57717378cb1971b0bb25ab3047c82553dcf5fa2cc52d1f9e9ed961fab383d25fe8b14e5d84e54f3d06942c554623e856587b10d1df15a39ee3dc42d1e8210b0d237158ba8c22b0f3d8c13790f256fd22aa38baecee46c4bb2d2a23e27a5ae627b305fefd0be40d823f44860ed94bb4c8f8819ec47e8647cf64ad1533c5dfabb1134b9079a9217fb2c17d0a41cd346e6a51c8dc562e243073dc286cb44e6315107a58fd8a8a1d2e373d7fa8d1687)
(k 7 5 11 0x25c5b32c65aec435094b90d34c3d90d418d34066b171d64966b095d9dc174f6878565a6fd8f92547e124acf311f7e84b2565b20e861d64b79a1447dfa1ff2b1fee9879ed4e17492c04698f393a1422e92b4d271a74b8fbf4838a747e570f03ca145d9e8a780bacdeb3))))))))))
(br 114
(br 112
(br 131
(br 73
(k 8 5 12 0x131899c445676f708bb5a649193512ab38f87b28f2b10fa5a7b1f8689528c8f946d38a87ba8f2b09930a2a1dc8b26b4c4ae3ecb90d04ae88b4ada622e420af95c55471712b869217bbec2c473a8e6a2661a4542dc8b90db491c369a1e5391ee990e73b90d465665d0fe455fe2073b22c464f2fb5b93526b3f0f30f6584eba43c2f8de3b23f2323e918b322dff53116256ff51c5c9fa9a536461748f9fe791f73fa989dbfe2e5727a3ec875ac28dff13a6be6621a72b12173b2cfb12139d96254a259843b2cbf3f0be3b913458f922d66ffa38a3233390e75185b0de513c9c53f33)
(k 8 5 12 0x246f710e4c9f65051547cf61bc3b9ec0f67790a655e1fc9947c24e77379f65b2427d87f47e2e7b5bb4c3f8898513c9bc4d6367d2423f9ed3e1ec9d89dc7e362548fc6e667f5b8832263fe564b090ac63e7b4cacc4849d9fd3e40c4866a9f0e72e8b743a663e121264fe03ccbe835943adc083576d73b10f353fa7e66cb166658fe0d38aa72955b823e06f726665c4d3e4cd030fe99b4c43d0a9c9349789932d3f1343a2c3d87b8b8e70f6471963fe264cdce834c8cb3dc246ff3ddf6266ff0a17fc4d173113543e661cf338b887ccc58bde4610b157fc6c8989593da613df648445c55fe4d55d26b038b858bdc9e8b1869b647474388b90d7dd1c28f4b8b88522e371507f7d8714591b0fefb3c9cf335b83ecf3472264ee371515e2d84596e8ef709616dfe2328bc0cf232d21236ff73ccd3ea3))
(br 101
(br 135
(k 7 5 12 0x50c4b90da0a4c23c4991e7912e1ed1665112958d69a1b68b17c3f867a690c3fa5c25c9e1b6650db32dbd167b0be3c88b419d425d169342b0c4641b5125b12b8a9e4464758a842c550d4c5b68b6188c92f464eb150fb11db08ef316d9fd6e48c9fa3aa193b36c89a56c3a6c5527331431b6734c51639d13106db4c84c8db1451345c74919356da432b465271f)
(k 8 5 12 0x2473d8fa6451b0c9e843dacb79787f2dc42a1e4648c4f96f2f3cccc4652b4c82369797a663ee71b647d321b4856194736c49acc4993e9ecec36cbe67132664cd6e10f3f619332262c225c4e674727e0bb6b0efb5cc53f2db0c4c850cc4338b345a5666b727e4589f52c98cfc22d3f2da2666db8e84b9331f132a30c323e872f899232c33f88fcf46190f199ccce47032462465fa39234989a9b621b233ea1c439213f887486321e4435b63c9fe46b71218c91991a4ca6a6a5849dc66625dcdb27f3544a7e66fb))
(br 141
(br 91
(k 6 5 9 0x27659c3481847b0c59a661b3d2322cc9ecc5fe14757119519e5f621e7f1668b2143c8796d9a6599de1b332764f4b311642cc5ff15166878b343cde34cb34c9031fe4aacd171f)
(k 8 5 12 0x3ec8f0778690d8a9f6a322a1f7035d90d4c51522a8194c7fa8e48cdafb1fe9a8f74283493550a162a7d0f798a060f734cc47fc55428b51a1cb0a7a8f825e7aff1ff1f1199a8ff56e7b032564adfe999032070d0be8736b9d761fe9e9ee890e73bc8c7fb4d4640c86b6cff59a641ee7f7d8ff40c7fa073b599130b9cee270d6d82db6c7f88b2dc0d1e0b61f5133bcec16698c75ef03266e751a7c4661e8683fc4c8abdc44e670f5184fd850d08cbdd2e7f26a25cfe8f14b988b191a3227cb6a38184797420cba9911e9fc0c8c8b128c8f86d1c8c91951ccdce21a9713b988a4a2d1211637a2436c89a8d133b86ccc4490310f4bc4d318ebdc8988b7bc550ac3))
(br 91
(k 8 5 13 0x45c1ce7a264ee28d337793b246e714699b6c8fb4e5f0d010a77a188510b2f9dc544be2b1f69bfc215199d91939c5669e196e64665f3b9983b82e9de63332c299cbdb70f1b645e621ec6d9dc3cd84b58999fcf41ec1c6c28b59bbc36c77a2e67318e83da9c49ccc23b3199a8e324cc539173d091bbe673108bb6c8b368db3b845d2d179894b0ce5ae9731b08db13153dac91cce7b1f091d2e3e23f311672313e57d473b2628b99c6673031038e90d91836c7f98c7491842c36af4f14648e5f192335524227d4610ed3232a33688ca8c93919e666fb)
(k 8 5 13 0x1313ec7f899d365624e7b1305096653bde2613f1348cc3a961749313f7313e57933a7d2c852987b1268b3bcc6071d08ba1c81a7e8e2151d1445d49826a7d81a7d664ccfb3de471921a2ee7a3b8399134baecd38f91930c7f89786aedce1f719176778db8fc364230c44d164358644cff5dcec8994e6983fe7af921d771f1863fd76e799861c64232e761cce1e4f443e3a36c85869472421ee8b61a1535ada2421d7646436d870f7bcc4a39b69aa9221ef79895d0fb99cd632233139ebe455d4b86a7a21ae71dd7646498c3dee4f51910b0d99c8c435b64cc14e7b89a850e3fc99c4d3e3dd3b61c55472f)))))
(br 124
(br 91
(k 8 5 11 0x1ec991173d8e79283f9948cc3c84a32e799b0c45c24c9eb9e6648e2b257f95f45c10f4945cce0ed324a4789fa4c4cca725439252131f051d2e3f1724a8fa1cf628f1f133a5c5c9922e4a88745c9a45c8799c1c5f93347c95170303fcf43ba663e5251f8784cc7c2468f13ea761943476662644397f3f8fc9606db29253493c5c47c0e3a49d579284f85fc9d274d26e24c49afe8611e6b5055f1726e34d1e878a94d23a1172f8ca1c498db24d0e13e9328a3e66fb)
(br 131
(k 8 5 12 0x109494496ba2133d1a725a38bba69d45d92e87051aeebb171a63d899c8421c91c848f191064f5334384f90b4d769915f9289924aa32ce56246a314792accf624b477d893cf43d8106bb739273d4c91726c840fe49a64bb2462eebe7b4b85db9c3ba4c7da8c1cc767da143b923aba927ba3c95a6b10e799845a77338c849cf67f0a38cb9c534e23d88ccce7713598519fc899ee71017676933891910e7bc8c7b9473b2996c328954fe3e7b12751dee1271323e668b8190312149851a4ca947ccdf69f)
(br 146
(br 81
(k 7 5 11 0x958ff99c24b0a3f0317e2647bcadb62fd874313d1fe73cce1257d332762bf3d99b9e061fe3dcf52b12bab8935fb0c7fa665348fd7dee3fcf740d1edb27a81a66e7a19fc2bb039e87f99851dee8b618fb3dc40d1e2934708693899cf334fc647fa2e3fe263fc7fa3c7fc4d863fd177391307f898958da7f61c547fcce46d3)
(k 8 5 13 0xbb12303089c8577471479d9f62269f818bb73cccf711322f3b39e4250d190ff5dcec4f88ca0d76e72c3039989088b6dd3c89a0644db6778f91d5051320743093b096181c65ee7111613f337d89312b4ee261ee064acfb4ee8e7ba5c8c8f6e7619332664995efb0eee726651d3d1ce51d5e1bebf4d93c4c5053529d07036d9fc7389339e4217657c5c95abab0c4d6255c1de761ed5e4aca773c4c578ff36849d84a73fc0e7a44c498ee89bfc7f87730e273b17625e6b89b9e66d3048def034f88c8e790ccd860ef330ee4557f436d85113381a1c10f3381a7d522c47b9f63ed7e930ea1749e4987d93c9724e924cdce49c3da5cbf4ce06c32264564644e7e0eb157b9570ba7b29cf7818c399b6cfe4cc4291517eff44e9225733738bb81b0da68f))
(k 6 5 8 0x2269f0ba1f4652887d738fb227194f9c444c49c5d62d32667d87dc84899133ec75351f673c64e244c4ce273d22644e7a5753d8cb9da699))))
(br 76
(br 109
(k 8 5 11 0x93242cb21ee73dc9d83bccdce3ee4343084bfd6623f0991887acc7bc8e4f41095a4dfe8183bcac49c94929266f9991b5548dc3c20e9e48cef258fcd495895d341ae7a6f3d88518717071176fae710141cd51229a1751f3d21b2b093c4c44b9d3e6f13e6589f44a0e467f0873287d90e65040e028fa1cca21c8f0cb0310e4787f23cd640e370107f47c367a5191893c340e63ba8e831f0ee2821cdce7742c3d66b7)
(br 115
(br 142
(k 8 5 13 0xb752c97cac359131b1de7b20628c51c24898dd940a33892328cfe23d1369c941c61e465464f5a72f09310a657f852e4ab387adcd6224b70ef91a8c1473d91b4e3646c91a8c448899e9fc5992624d6e2dd133f9193bc499fd470f65ccc5ba262dc932967b698972667f1274b9133fc3449a7e1fe461fe270f6587b21ecb2763fcf665acc7f9a643434e7a75a58b71df4387c8d471f2062671b10d36cbc46dff21089194cea37783ec9492995036992340c91a066d11f91a8e32bb)
(br 166
(k 8 5 13 0x12516f0d1233f92f4492521e4be12ef32b0c91a4a1fcb393884cbddf1324a08951c5e02d312f77827b0c0c328a8e46ef0ee15f4b21e0e0af179092192b4e027b27687a422de5e10f4bbbc9f83ba8e1e7f1de1fd0ad39187f22691c249184bcd69fcf6120ff2392c3c2dcd3928b724ad33ac1e66cb123267218386d24610e6d9288715c3a93e43076981bd2144c5ddebb0d383883b4d765b52f44c2de0f211233b8d383c966632c3fe12a349c41ce6618ff4350751adc289096587b5dbbc50e4a0a239c960ed39ec6c99891cf489bfccb3f8650e63bac459c4da61967f14169c1cff20f471ff3390846d621ed2e659fe1b2b)
(k 8 5 12 0x11307791d74979773d2068d91b83a5641c8d9767b0d0ca51d2e5985d9874786c84b6a36838bb16f1b9e84f12facd5e1a46c5dc1e4365236698878d397a363b10165a7e4634d6642440cbb250cb87a4257442cf646b732851c0c3dacc2dc28cff2380b2c4f64a8191f80b4cee3fc1752f0f0cb1971f87c850d95846d4624a43e46a3659fc3f88d8fe5d65adc518a39e846cb2752be61909232ec4f636ff12e0b32bbe92128c8b6d92b4e0f41)))
(br 127
(k 8 5 12 0x10a3b91383a8c9da7a9092323f2f20628e431b9a8b31f63ecbe93123518935dc7c8dc0e3aef2424388312e6f10a81a1c42a0653a78972cc244358da7f92c0c3592e939e892a4c194f620d771f838929ac329014f60e40d3d242974ee4a7b0f61ed6640d3b4bc6ceed30b39e84b93cef34d0a1a71b0369ecf73f836a6a918cb3d69c9606c31862032310780cec8dc7d4616651a3f1b8188ec0d1f11f8dc1d161ac28c6d071267da3649677330b39dc04458653584b22c6baac7da6b7)
(k 7 5 11 0x77c250f11b87cfc25c9e779a7131338789716e8cc3e7e25d431661fd2e5d24b2389cec4ec654aca244d0f3dd2e21e97458ef16f0f59a4c8988916e65878972324ee1f3f07f4bc4deecb2462de1e3dd0f1624fc65c65ee7f4b89fa473d12b9e891cf64a6d69c0c8c85bbec9aa47332330f03fa243fc8e02d308999a1421f2b91a4e76233232031b247251233fb4e0717))))
(br 88
(br 91
(br 109
(k 8 5 13 0x3f96623c751de470924e11b3fcf4ab9d6470d0ca0af28d3e4623a93abcbf8abec618c3928c3212619ec9aa3b1527a4f61a4cd018d8479add20cb4f2af1d92c8cea404af0d659a1429e732be468f1864ce2a194a15986d27a57946467f23a37986144ca7b16648cb3379de9a0b3379dc91879599f61f66505a6b619fe770f0c33f92521256d0f0a761929d49ec74f60e99e91d1dc299873d3d9d44e48dc967a5191c0c81a1e29e21f25ada1a7f29a09fc069a43e4aaf13f92c7e9e51918c3073b0abc4cce651c7e2a47c9512a2bd0329d8423d42379dcf717)
(k 8 5 11 0x10f09dcf4f703125299098d842d3df629e3ba4b1b8a84cdf71b83a8c48451a0630c9676b312683825477a09ec8f9ae2e1358dc55f622b7507b8b91f8ed7420efb4382fcb6613b8506873d3dc6c4993d4569245e3e6b92b4c07783c6d4620683c941de1a839bda609191d3440e4a34cdf3b59b9c9d8d65993d0658790f24f5b3588f43e374d13d3fcee4627323494279154288dd3c1b4f703929d5fe14f77c5487a2b3b03c8cb0f9dacc10d87ced669309fa1cda24b3d59c0e3a090c5497a8c5bc6d8a951939fdf62fc8e9018a9961f3b20292c0e2ec3))
(br 105
(k 7 5 10 0x40c81c5c8a89386822afb3f9152fcee2ea3061c352e46e0e41c3fb0d46e722e9e88bc867255c91d4541928bf06f1facc7d9861bd6646cb3839fd0a27b2327b071f6194b31de2a53d3d8ea143b9663ec43c6e0f3909dace4630d1712329a1e9e1e51b8386b276533bc9546ff)
(br 119
(k 6 5 8 0x1032cc8ba7a2ecb3848bb8eba48a94f1398eccc4e66a5947b1791a8c4350951b9c8e8938a873d346d9191d20240cff1ee7a95c8e72c3)
(k 8 5 13 0xe913e8389f9191b237150f79589f3592550e3723299354cc92c5423ea3077da8c20f253d9151073dcd42363f349be76b3083c6d46e722e0ba6b918f647d233ed170799194c91a6622a91cadf622f1516655c8bd468f2329c95461ec5d14453d4717135519d427cea22a8313f232fe4a14f91a8e2e5306925735599be36146751232069f3a87fa0693cec27cbf164da3d9d64a5322a43d6627cea6f13b518a350d5e22a5328cda28cf71774b6c7d9156d9038b8db1ec81c5c9e4751323a2f90339cdb23157879178a843e569340ca6b9c3490f739b64725518919949d93b59a142270f9286d84b9c4196645d2347c9c8186d27643dcf439e86d5f9172068bafdf655c4bc0d1795cd636c3))))
(br 58
(br 97
(k 7 5 12 0x246e72761ed1621d2373869a46e78da8c45836ccdce81adc69a7a2329ec8dce23c23e7ae78d93f27a49b9c49d656f6523640c13d1b5f8bf40d1bac91b564a9466473313b9ec548dbdcbe13b9ec54f6850b64185f46483989035048c9964610b3d07db0bec36ec20bf3d27a8342c3e2a0fe939df1509996dde0ca5f49cfdeecb)
(k 8 5 12 0x246a10a32fe8628c2fa4e66fb27a3c8539187b4988f45c0c11f3f1dd1f92b4c0fed35b877aec34d6e1f48fc2449c3d973f3d869a141fe9f9a8a3206935b87769c9481c64868d31270f6583b93e7d51c7c51aee46e721e1959623ca2176519dcf6585232067b2c2484f7274f8cb1d26596c20c45ccd3e515489a8e70fb1f65a7c4c413ca1c4ccb616588521ee92264fb2c87151969a9353a441b2d3e6d2c229e5650c951d2424fb659962a14d28c248693ea79e9ecfe14d99c3c8f91f5f9e41dc7248e1a1424fe76e91464f4b0cc5d31f13127ab0c7e67158788f455f64fc98a8c51c7c92a9e066d2062470f065a1bee2a22c9fc0c84881cf67f7108f178f9ed6edb))
(k 8 5 11 0x34cc234d03458a308ba588b5fcc4a6c55f68705ad7eb9b4d039894f8a8d38fc5c22e7b518a31468724a536670f6588ca4aa3146ff2761fe4a465971f4f8b328d0321e3f5bb9c7d9d24d5463a4659443a61eb3498e91461bd163f9ee2e256a308b81b2c6588b28e4b5108f8daa50e23674874cce7a2ccaeba6630f2630321e8a8fc658bf7d8e90bf92c0e3e22cf62b3333ee2a8710f23c748e6bf989038f898c0cf68ac5d6edb))))))
(br 138
(br 112
(br 109
(br 135
(k 7 5 12 0x2aa61ced135846191a89886a36e624e564341dd273101a4fe49d86269883fa149395b0eaec118620ca6a1ac32dc1de6230e56a39d9231471757cbc51889d8526234349353a9c48684ad866222497d862741458899358fd8410a793ba8c254ca9a8b0c4c1e4ee7da6a4e6644c9a84508a7b898a998a249a87598824d534d57627610fe498a695c7f21a8d47cad86cb)
(br 81
(k 7 5 10 0x4cd1b2372f0c19ec8ca095e22d3397bcc2148f9193395897dcd2b79be49ea3625b234be861169f98a56f714e21c9399a6e9e8771128b116499c662ff14e1b4896192f4cd374c5fe2c52f14e5793329e5ef30af4bc21c6d0b17869e47f88512f3bc5e1a83)
(k 8 5 14 0x226226ff65c6c2628b9a9ee13d8fbcdf213f1b28e57bce1b4129c5b86765b0c19eb32ecf62ed0e3dcf3498b0cd465dff3123e47d5f0d2365dc4cde53832c4c4ecf960bdd87572c211b17389b44f421e3ea77b85048938a7d16434a745d5e47c1c63e8b23e8babd6e2bc7fa2d97210859390d24f130937b88fa26933e92b44cf761d5d8248d13226ff65827dff1326222dee2361b410af2ce1b170858b9eec38d9fc5b87f2dc1451a8b6589f2aab75cc79cace22248f8b706e9f79cf48b89f79cc5820fe1bd86890eb2b4291f25e08d5988b5dcf63f591261264fcf63e13e8b2d830ebf573fc4c26b3dac8449cc476c29ec7e26b709ec7d3e13d2c29ed7cd71f45bcdf227af30bb9889f3f843aec2ccfa7fb9b05ff33)))
(br 97
(br 101
(k 7 5 11 0x12f0be51c8c4598295c4c9089acbe664cd2ef328e51e5611e4852b2431d4fd1c1ad3b4583fd1cb60534389f25d1c8ea4d2f3f89bf413f33419474b89fc4c7e9b4a39d822e1b4711622e42830969797820d62b30d2418ca21d9e8b0ca9f11628cb622d06759ac1c0cb3f1239f87946a5c1fe560f2859092b89a4d524ac51c35214742c3133bccab72322329da16421d4a151cd5170f)
(br 66
(k 7 5 14 0x1e63e6264f10e5bbbc779fa44c97cce5a6b22641d273b0f721b4f41d0f1b25a1830f0469fe264bab88dcb419e5317cde43c7757439130befd2770749cac0a19bc9b194ae423e5463f4a35092128c97c35de13f3f5428721a435a6a38389dd1c3f4cab721b2f10743844c365e6f1468693f90a3c1434d7cbbe264ec77a8dee28c41d0f352427b85f3e4a151895bf451a4c868cab789cee1e8b)
(k 8 5 12 0xd64fa3c1fd666521e1f27f21b0f898f921ab74d49f5193d10f35c368210f3587f32adc43e566f4d662c113d26a6510898aa6aafd2c2146f9608585de43486c6d3e352dc51a26c12dcb44ade62ddde236b75486f2dc8d9ed660b1b0be4a920eb324e28e568784d4f6b3838869a2cc8987921e6244d673f06f9ebe5170f9478b32a4458f33b378879acadfaa10ca1170f28e760c235c4c5484fc65f2f702dc4df241c6b4589fc4c3f9ef3d21f2b41d527560845cad0723a476560ce8b21df313019d171335955fa93)))
(br 121
(br 69
(k 8 5 12 0x29c7e9fe7ca8d1f05f9090d2b2fd9ab2c29ce225d0a4341c626b33787eacd177fa3453df2485fe304fd48423edea39a86b1fe4868297236104ca53cda183413d96e3e266872670d10e21e66fd0d61acb6ff65a7c2cdfe4ce0e89836cc4a34741ad469f9a8fd28c1bcd7338685b1bd1d9088ccd499c849386b9996c9991e283217fb4d963e43e666871f2868f97ecf49dc844a80bdfb3d255f2506422b216cfd4867a6b99d7c1a4939bd2ad38fadc4f63e21e6a47e1a12b7b9c6ba47cf91822dd0e3fd2a5b9987d107999943fcb620e8fa5d96852ba15427e9da5d3e5b8987f92e53359c64212b1f15f90cac7c92a27cf935cf42563e4369690c5dfa13b8996d1713b1d85135a7d4693)
(k 8 5 13 0x1eeaeb30a6cee1aa31468704ba4d662cc25d96870f93b838a5d66939088724c5987749ced462dc3d9dc3592a093579e449a56aeb315e2dc9e2dc5bcecee41c839c4b759c84df410a98f865b4c3f5074aa4d6e1529346c4fe3e6b0a94984f43b2d2e25458cec930878da5624e767d51ccc4865612e8d59a9c988a33d846bf428cf70716e9990751cc5428f8b31628d89395a8c9089ac6e1a24e56fd57c5c83a3e4bc9ec7df25361a1c4970f71b23e1c626f94d6ae20f2f4ec499ce423fc710939da8c3bd3cfa3dd4e28d1f0e29091b4adfaaf8b89ac6cb09c42427195a4c3b86b4983ca429365a5c8d8d21dcfa12a2f8d65b49a8e669f))
(br 101
(k 8 5 13 0xa34bc24e1b0f24687bbc4b8ef1de9743877a1d6e451268393b7e849c7d2e9f10f4781dd1f0f918ef7f8879fe7b0ff47883d3566b16788541c83a543b87f7fbbd0e12b0f21eef12a58895a561e43ddf3504d61b074a8ff12f0759d05263f420e0e7503ca4c8e1d50d4188e886a4e973389cec41bfc4bca983838cec97853a3aa6269720e4989bc85fe1fe7ec1d06a34f9f40974396f339789f1a6b726290cec3f4974996e27cb797c362627651a7c2161a8712b4cccf438a3097b5ccd3f351fa909339a9332d87f4cc1c666484f72f69adc698305a67f27e8e6783fb4cea4ac3fa54a39da4e0e1d495a1a518a14a941908a167a4c256662c28f9ad3525f213bccab787931107a0c4cb3043a8e96ef10750e9e3f67a3f471216624ec16d4121d471b1df433acd41c6ba3f498c3d5d9d94d21f4189c85fe8b)
(br 81
(k 8 5 13 0x7721e77c8c5550b171173dbfc3e877c6c2ee6a3044363685919fe7d23621b1b96c5cee1178d9f28511321b1b42cb5168710a26aff5992d7c89a9f32d7792d53883b4c4286b24677579079d898bfc69c1cc31b8b8ff07ca15fed31fe4bc4d45198bfda73b45adc45e0e4bd0d1073dcb63dc3b9f6822624f5f2691f31d99cee261c5353dc3ac343e8692de260ff419de2e20e3f6665b9acec839faaf8da7c3b8d383883b4c7f851898ff3bcc2950c2304fd2da7e6620e41d2ad38b89f2424fcec3f49d9ee424f5f2ff284257178393d465077fb4d1693)
(br 105
(k 7 5 11 0x3dd1706f45a2e7b085549f28bbfc97a2e25d0ab108b4b82edff3322e5661b1b96a1c999177e8a922c45bfc54c5e0e9313b90899a3f2f25e23f3d45cee1a7c88724ca194398c5c8c91322e85233359d913263339687e9ac7ec5ca5c863e8b7f89524224e662cc254fe9090d3a9ee2e21d176521a908b324e668b86d4844868251e2f4b2633345c7e0eb7)
(k 8 5 12 0x45c3e89dc4d174d22e909ee0db3b899c48ba4213e46bfe2644d173384a8957fc6d133dbf43ddfe8b846d337fd65172272d12a8989514cff3b4f83ec4cf725526c108fccc8f8f6a73f92d0d271049bf6971f12d11d7ec7e666f458898ffa69fe461a40fe952d89ac1e826f0e6284ff170952d8fd16cf61353be3e9523f1337a2e36b708d388598a77cbdc54a1a48d4f13126116ff358ff43ccc4c47b9dd1a1532319e4cd2343d0e3e21c43a2ea922d270f6087f8ff45e763fe268d266117337ca1a95a2e2268b45cce50d133da1c25e423fd1743a4dfabb)))))))
(br 124
(br 121
(br 143
(k 8 5 13 0x928e67b27e11a654ac4667643657334ba1c4986093497548419dc9e91d349cc59d3dfa9512675afc24a7b02dd1e4a939395146ac449e8222c2d906459bc9e22c90a4d1907e8935837a0c7ba4d7e12e44c32cfd16fd0309567a25d0e25d2b336091316229e49c9e7e899545863a0978e9bc4aa4ca2fd3d8899ac9daa2fd51a7c499829994192837a7e7b2da958651b841a2e7e24a3f051449ae4e9f116287134acde4197e93388a710e06b4fccd8210645a7c329169338d84338af5fc95524f435927b0922585d7412ba3053f330ee1c53e8b10a227021ae66a746b6c4ce465f89106f90abc19ed691a8db62c66b09ed64d73329e1460be6b6b51e7a14648cd446c4e8236c02f9a9467a6b99d7d16b7)
(br 73
(k 8 5 14 0x33c7d82c4ab273f4fb1327e52ceb28e49cb1a6ccc21e8efdb2c9433e7e4cc2976d90cfc51a2efd9289787ecfca0d5d3f61899945361236ca3a093528f330fd978fd99d5c1c64628cfd97dce1a50c93d0429b27999133f55b9fd853b929dc6d9a67e8c19187ed5e6627cd30ee4f89f3ad1a69a3c4fbf64a27c3053e27e13570af1232784a4a27d168d2dcfd89cf43dd9e2346d8a3a89c45367efb08d58c5c1634d928f7489252c51a7e9a78157816b93a7c25d5ef7b4d345ad3e24ea3a8bee7605942a344b9461732db6ca338d446089507357b6c4fa8ed73519e0aa2c52f274fccc6795efbabcac97858d944f91a1dc51a7d13a6cee4a21c8b27df609dc9d2f3ba3c479facf296565579e93b97a7e67191fa8c93b928fd1dc8c9f69f36e263044f9c50928ea6a7725959253f4a32be2ebf)
(br 87
(k 7 5 10 0x28c30892c8caa7b2124b1a6951fa2ce322767ea0c235627b978589ee56cf0de3dd063ec7e9bcb13d8fd51a7c224b1255a65741a4ef4751adc256a90ea718492b49df61dc5ba3e4a5f895c9c1ecaa9f2dcde4ec1ee8f0909d94cab250f74494738d5c4ace29124a06e53a4b473dbad1adb)
(k 8 5 12 0x44a5cfd1663dd4e8d18629e5e2dc9536d2f37c4c1d6a74696212f330f72b678a3147335bc345b87bb0e9e97c64458fd1bc95aa50e34d4621c8b8a3959d57e4fc970b354a54bf0c32d9164acdef76789296c7b19eb311a4ad2f6992c9f91f23588a30a393c6443946fb09534bac2cdd651d5d6ea111a2cc51b4cfb11e4cc9623e46235b634c47c8d432516651a156212ab30b67e93f0daf7469060e2311f71d3da5d9e48525125ae82151e8b9e9d4359461a72b43886cfc25e4221ca369a3cd246453e56872fc44a8c73350449ae4e49d2e12ba7a1cbf6985490a8b7b9bd8624a5b30c478953dbac599353da5c23e7a3f49e1279e9ac3f69e879a93d495b68b1fa3f4caa30f649d1e495ee3ad2e3f47d519dd3f3b))))
(br 91
(br 125
(k 7 5 10 0x99b3c08b8ca150e36c42a2c45a1e936781c57e930bf93d262f432821427f2fc35bfc8f43847ccd9e1625314623d26bf8bc94499438b8a127c8ba8c93b6ed610e24d16bf17edb268db0d28b30c93116d3479254dc9b86593916930bfa1a6e8789844c9f498dba4d8490d3e674d)
(k 8 5 12 0x43c114caa324a911ac778ef439258b892a9aff0ca9308b87a1d1799b0c2ba874585b56c0ff433d8a34cd168592b4c0a992b4d5e2349314f1d071459221ed5e51a693317ea4a4d1f13f698a134cc33d8bf2bf4947d174b43c4c4be1210ea3a195f27a67cbc43a8e662bc87918c31861de9b4947e1e27b2543c448acb067a4f49b3321292abc1be4e137879bd0a1cd2526e22491289bd5f4d0bf8f8afc7c399fe662934d87a1e26db25e4255e4953713e1bcef2743c24c35927134f838a4d165114649a1e424a711f25899191169343c57c4ca291a686dccc2aa8f4325e466d70f6794d14db2d8458d244cdfb0d15e2bd464ac962eeb))
(br 126
(k 8 5 13 0x19411665292ff3483fced265114b9d91f12d3ba3c9547132661eca315f2fa6899a4b2f1ec8f11e95106a39d92f254a6906a38bbac22d2a116ff438af11e930e65cc8349914bf75b3c4192e3fc9dc4c43cc26b3791321e97095a770f549bd0e24493a56590a919ca387ceccf12b55c8c8a995cee1e2a460865339468b89a1c99a1a4964317498359841eca3459f4359541cc8733845c9c89ccc1fd3f3b51994a249442828a3cd62b30f438b2995473305095749c9c32cce9a0cb3306599a4c49aae5dd1d0f130379266b1264fa8c24c7f51c3c27c4fd24de28d2713a694d12e8513e24c39a9f3587d5d0e5262f2b119b281ca8c8f4f81948f43a4e7e4ac9993345d643386b4283d9470d45a4c37a9e5d61b3587cecd2c3)
(br 96
(br 109
(k 8 5 12 0xa1abe7fc943fe2677b0c95829a7cb30533796743468b330ddef7093c4d2627cca47c8fc9c47d4d93bbc919259d9438fbde7a1d493c4d7e2fc30d3eef0299d6be214834acbfa6c4c2ce3e13f1f9194342656f7ab9fc1dd3e534cf4981bcee8f23e37a4d760d2ef0d6530de1bd9e771f633c9f8f995160ff67a3c7fa4c7fa1c3fca615f9e94c96a5e654f8899de6561a2cb6256fb09ecfc2aa4c3a9dca69f2cc7789d84fd5ddf3d328ef95b0cff330939d8bf4392b0febf7d824e7f899f4227273ecf4429943fcad861d4a911ab308710f0d999dc549f6077a4c4e4e2b33d24f499983fbecf795a4e9a24c49cec2ee7b3397c3c1a48f24e8e08fd7c47ebe4f6776b34994fe1fc871767708b11f999453e4b69a08b334396ddea3)
(k 8 5 13 0x7784398425a2ebf1f0fe931338ccec8ba5624d3b89acc8c8a3a682467f32a8cd212b331271fceaa349bec12a938790f21e77a566624c429943990f12a7f49afdf6cf0de0ff2bab84787f2ec8f379273b11953e77578789f07f959ff4d4ec1d4196aeff42811e3254c3d266b8989f3bc25e46476770f0b3498d60d6aba7e767f7b8f70a9ab9271313b7b893899fc5087b27611e33434588b44c4652b44ca623313a1cec918758c8a6c4cbb95d5d530f43895a1c95851184479d6324cc21d424732a2c7783eed60e6766932a7d46c3))
(k 8 5 13 0x3fafc48cea4cd1abb121499fe176bf1cc4a963330bf4aa4df612b93a4cbf75b3c45d262266945917254bf75a7c3683a8bf37a2e2644c45a7e3222cfe10a6f0853abfc3fd426d69b0c999fe2ec51ca29fabe261dc49afc498b63ad7e7f28e2ec67bde5619ef73ba36860d21a45b43853085a6cad262154b6c6992b10a86a2e7b0f63e90a937791f13d1bbbd1914d779412124255f4d4ece3134f91f24f0d11fb5976584ca2242d9c52d28899a4d2da6bbdb64bc2892b3ed272c9fc7f8ee21c3bbfe26d323e3ac7d9a4fe0cb471fd2609dc8ca2af2be9d82777f49c4e9a65049a474bae8eb028a4c57a0e8f133f9d6329f021cd3134f88510a28e8b49c4cbf3f891cac7f92395a3c3dd3b17e4b898857fa2da6c312b49e8e0ee75051a691f162773a9948f3fb6e4aa3)))))
(br 88
(br 109
(br 91
(k 8 5 12 0x8b8eb07f35ccebe6f0fe96b0c4955e1ec144929fe9ac36591d8fc3c1ed5e5188bd34a1c846d133a1cd4fefb24692925ab83fc8d9644e5a1ec8f1aca315e495967f7d94c1ed0a0db4d4d461a14fe1ed254a844e12af07f9286b1e65b20c6c14e664be12eb1d62932528c3d1e042c4ebe6f26ac311f28e665364a135a6b2c42ced870f32cf4749337d8f38f839bac358ca4a9fd0abf079518a399886c945195e50e4f09799333bd1f13591a3e9dc044894637874a44a30fe519d4a70d8b87313374a443c927369fe2633c519d49e88f8eba52519e44d5e6f0ef08f56666e92c725a4c5e1e77)
(br 63
(k 8 5 13 0x7b059579d426a6557a8c44d2305991a8d5e350e6919ee2cd3d7f92b23eff9a92a1d44d6566986a14919f60fb278791a1f7351ee33df73b0a233df64d5870f3282b8fb2c92786c8c9385961927848a30b2c3879617dcd4ea4843ee87351498784ce930f61cac6a234418ee7509e10d2daccd24cc9acac91c361223df6cf42b2c28c3ba7c4fa44cf91875424778df0f21e518cf47c8e6615e28e3e48caf0eb09a1994534434eaa39388d1d6661d43a94eaa479dc29291d361e11e8d0af37d361b2b0eaa18750db432991ebf8bba48787b30d1e534cf086abe261deca75a8867bdd3d0a37bcae860cf27e7b417f89543443cbfa6ba4619653fea252c5fc6e868f079b2857a1f27b0887c8d0d95a8e2f25)
(k 8 5 13 0x571bc33ce645e1e7b0ee1ece948892b2e1eaf24a65a7c87a5e19e76749213ec9596de6930cb067c6d0a6f0de45cf71970f4282ee2e257257bb3cff299dd6624b3b22ee91257fbcd26214879cc7b0677992287829bcc2aa450f3d9dd5e32c5db3c196fb02cd255f252887faed9e5b1862bf49928773dc3c4981d4a7175789310d49c5cb2eb47a345788babc3b926a30fa194329e6ce4cca33a823ceac30ca3b9f43dc7423d87238790f08f61cac6acba688f166cf123579671b11e0ea8b9eceea3428cf14d899272f047c8d460a68f67ccc06533a4d6607b46a4d5e5554d51c5dd2ef)))
(br 121
(k 8 5 11 0xcb40517067d5d5e4bc8c9308fa5c51abe4628d26d30d68d9961ae2e2441d6661b51ad329adca0892c85414985a656933ac3b87d92d5ecb12e7b698fb10ed31a70d1a66b15e2145fc34b675a4d6e952ba499254ec49d36423ec3516525452e832192a4e4e1d323266fb282998770ee9351c940d6a37d849abc8f926a392c844cd4641dd61cc934fd5e8fc5d6e9f0972564bc964212e931267d12e33e4629b3f49d0e4e24c8b9268511b21546775b94112ba1c2465a1a8324c2fbac42a5d1ab3)
(br 127
(k 7 5 10 0x13345e46a3212cb107498cf3bd9645c8bccda69514969a6a2bf49486829990721ecb0919239abbcff1b6789dc1c14cc33f87b51c6e2eb30ee2ec4857ed38b93b146b7147174f94329319242a4d7c52465bde86cf1216997657d471759913276d31771716e9f20e57e9234e4252450d96526367f236b7678bb8bace8325)
(k 8 5 12 0x53493214b71261a8b736b2c809265bc5c8d90f5b90f9d84ee1eb741e2eb325616e74ace1e4ac9f7d85dccc46e12b31ee5866ac3778eb1d6851f63bd768f0eb74841bae1a27df61228d839ec508eb2cd0a176b312b599fe0f351d6266ef5d84287f83c6c87cad666f0e641c83d6566b78b8c3092d25eeb31862557613efb92a3c4f89f419764ac4b4b71b095c951a24af73f94c15c6f3f9de6759ba423e92a770f59adc1f53e4d42da7b4d30dde8486508f3fbbc4195e09acfe6626a658d94cfe9f7d8599867f1662ccfa7787b2e46cf))))
(br 70
(br 109
(br 160
(br 121
(k 7 5 12 0xcf045995968fd84399963063f3d1161bd5e4ed52ae8ff47e6a24a5322c42cf61a2dc93086b3cf65babc24d5efb126898cf3dcee4d480c3512304859e9beae3ec5bc6c47ec243486c7ccb9ea2e665b1338681ed5f611a898994e29127a1c66229a1bd0b574ecaec7e021dcaf12560448ea37357c5c4595f9ec7e1aeb)
(k 8 5 13 0x22f312275f1d6a395fa4cf4758f73ad9e7729210d495667f21aeb8b87f0fec34387307bacdff2508b9ac359e2150d4f437ae619e859ecec2270d50cee9ec951f1b0897f8878d93d4eca4d0dee1dc47def3d2771d27a3b9358ed5cfe1664f9dc86cf66615422465358532248b9dcaabb03d9fe2eb310e9a95fa4886cf676c387b0421cde10ec134829c5c879cd5e0e7171f625a515794c7d84557c9496a3e29b0f9f88789996c21830d2668724a2470d67bac6091f6791f0d21950a87898c310a8747c3e7a1332988b89c3c8688b1e61ecf09180892d261e1fc7592557e161b173badc584585171b22859494ca0fe892ba34cf4a488b9e89e99d2224a653f9467616efb1871b23e9f889a7df67fa2cf7439231ff1b07f7b8b0a7b3187a2c4944768e65b0bed9ecb))
(br 142
(br 135
(k 6 5 10 0x9ecec9ea774d1614c4c39e93b47e6ac115d5ba7619e9d93b89add162bc9dcc62ee919e534536b298b04cf4993b2771319e93ae931227617d93f0ca44c36a3e7a7527a98ced86cb)
(k 8 5 13 0x44c748e957a9d0916e3dd1365b0c3cc4ad9f1b0cf74abd521833d9a8aed34a1c24f7538214599e8ca751ee8727b3b618f70cf6596eaf7dd5c2dc79c7ec24ad01658b73cc7db2c3b96e3ed9665388a70d28b25a3bc25d26d1d244e7a3bc3bec2fb9389eb2dee1de5cdff4322620d86cb0c38b9317bcee3644c47a264c461a3d139dc6c89889c6d2761b2c4f612e9b482c8ca75256cf24e5316eb58f26f0af21457d769aa701650b3d05965994ea3dd0e27ef79db0c44ac249d6e49d82fbab9fc678fb95879a263e22d2b428fb6594d4048f8b380d643048b312688b166e913f4f88b53bcc77889a9651459617db2c7dadcca56448d96ef2369fbcc289e68fc2442bfe7b33))
(br 121
(k 7 5 9 0x4ac4fbec8f90d47c4363ea733c6c49e3e1c67e4c47dd852246c86daed2085b4cf44fe3e32df76199a2c51e1a1272fa690d26228f2b869c6ae0e2937d8fb434378f63513184898bec98c24727148abc1d55e29b0d3884ad9f094296121ab099c6785349917578429963e37b58c090b092682155f090af86c5d1eeb)
(k 8 5 11 0x2bc38bfc84a2e1d717578af1d67538c34458e61d6562cd1f7f9330af8bbac2a32bc4c261a8519e1050a43467966858b91221e8d9862ccd2859e8af3ac27f338fc5c30e4647e670f0b1abe86fbb0adc619012370d236ff24e3fd87573f89ea92ef116a4a3eff2ae1a53da4c349e9fe750932891f45ec222f3b0511dedb1facc06660ee144eb494bc19677170ea48c87ab895d644aeb3579db0e1ec11fe33d3b8793d5a5010859e9494fec2194bb8ff3f49c3e6625f334048dbfc5b8b713b98cfc2c86d86a3ceb0f618678824fd0f2bd270cf9fdd4cb61225f6cb))))
(br 121
(br 154
(k 7 5 12 0x116cb1313f4ca25c32d169186a7ca088fadd1630ceb23eab9d660d0566116cb1098d8b0cfe66c10760fcca53ca2fd4fcf422ed35b84ad9ec334c1faa161cbd5219e8fc341a83ed9ecb47e1b331966d0a132e9a910ff47e7e4bd4f4cc2f9ad8647c9ea9f0d67bf5161fa8b0fd45c7c0da5f3fe7e1b4fd203334bb2d3e87)
(k 8 5 12 0x2249993167a144c5fa4c5d2650e9ab8f744d863a4fd45acc6581e6465b49867a1489ced86126f7116c3599852a465c8c1c4fd32a4d3f2b0af3c8939791f23e6d74c5c619ee2bf5d488c32364c5872f20f33549071d7255cc5792549cbe2e0ef3d10a3b93e7924638869b2d1f428b714f29c8d3d4f8379dc7bacc41d261eec137a7c4f47757adeae2ca8fa1c699e45b93e2dc8f9ad173d9996c23f134593306f24dee1ed4f57c96be9110a48c5b966850a7aa2453b9175995f4fd2cf22bd1f89bae1b41))
(br 103
(k 7 5 10 0x1253ec92bdc7bacc3ad0a9785dc3d0f0d1ee3dd2611650d96f759bfc7da364ce0e2de5f171962ee1e7d814d96ef7fcd47e8ff8d891c6d0f7492b46dee0a66d0f754b04fd5d8f71ee95b041953b98bf5864ccff2665761ee912b5990f49bdc3bdeec36589f4ac959e49889395bddf71d)
(k 8 5 13 0x113226930ef7d87ea4c35c4d16cb2364d67622e26b3043ccd160fd6622c41d43459fb350d61ad174b8bb4c7ba2644c7b9134969aa99f8b33bc4b5df4b1961a49193d99bbc9f979d66a27b0f3f43c93d60a14b327622432d0b3d54c4c3ed3e9d84fbed0f35027cca932889f7dcac4b6665361e0ce652274d21dfa48c42cf4f70fd999ee8765bbe3a2da9699483845b061ea10d61fb0f45a141958246d2521a8ebf47210d494fd358b0bf5f6a913b7e90f32a2d6e2cc931528da4b413cd2c96842cec1950b1d5b88b08586cb66a3bc7793e7949cbe2ec3))))
(br 58
(br 109
(br 91
(k 7 5 12 0x3cc80ccd4323c87a671308f578691b447abc38b2eaa11347d166f3b823e8b1fe66e90958d9ec3493326a7f6595efb0cf65867cce3f0f32d8427660cccd2848e94ec21596c387cf41fe362148fd66664cc23a15f644cc347c8f9ce1ebf)
(k 8 5 12 0x41b2c1c8a633d2627d96e91865d93d2fc458cf27ca60e51f5f96e661964f526532fe1ec10d21c8a7958f71870f9e8c320d7e8515e2ec8b99899cc61e1e68b17e2ee6a832d8cb48414521152651d2bf4596c95a4220c8f9aa8d3e1d347133425172885b958caa90ca3ce6a4acfb4fe4ea1c85267101ed2665a68771b499a14a694d2d88f38a8e361bc9514e472a40da6f0ca5b1cc2448d470f748a31339ec3c27ccf458955193387826a8b38ccc7bb5d843dc7da469f1612cb0c4f95d43cce9a6796d96ef1861dcaf51884d0c3fe7b3518667aa50a133b0bec1c8b33128c3fe6649e127da7c14552106852cb0c99a1e2144aa4df6bf6084abbca906d13ea91cc244c451c7e670f748b0d0c951f68487dc4ec274aa43ece33504394d3e0b2656196c6791f23eff848b0cc58624f550e2657da0d967f))
(k 8 5 13 0x1f69395c843288fb0cd41265b3893360aa499890a868b4988b3bc4ce5a3beae27d7efb266216469a8bf8bc6d4627a22ddf4d6588b48496a3f17698e91593a4b68b12a25432a8c38afd3f351357d8fb988699d28b8fc5c2b75735a7634c9512657a7df64c53b45c85e6b726643c2a6663dd272b6089dccc3c9165fa4d6e2422fe6a9f116b709f2d92b1e4298e93296d26a9799211f62fc4396e663dc3f879092630f74aa499849c25d2ef5d89513199a12e9087b052b3515224def2b12b3ed263ec7dd0eae24cfb99bbd96cf12b6593f21e0733d9fa2e530ff2b60832e1f5921e418e4908cf16b65d667e95cf50a304548f79da141ad6e4ad82930659fa56cb458cb12b4f5261fd96c14f935212a114249d342fa1422e66117339688529b0fabadc093548869a14ca142b2ddec3))
(br 109
(k 8 5 11 0x3a465acc388fe4acdec118251152305ee7da7c8787f43d820ca7f2770f74c5c3fd0f608538ca853f93326aa332c2da1ee977a1c6589ea148b93345cc636505ee15293126cb3a61e28650d33b0994389334793395b05f6cf13b9589596d820fb9d83ba4c9da3e7da269f45994e2f32463a666898379fe7628c91ccc91cfde64dd3b8b898ccc3f09dccdd28724623f5d99b3d178789dd548f22e3cd0a65053aa9173cc1fe8691896a2c7f1e666cf32d85f6b7)
(k 8 5 12 0xfb147351331045145843ccd82a913b498ff12610e394594cb60a64f1acde4ec484a7334b89322c14516519c44b8f623f3526321518e4ca1ec909152afd0ef518ef0fd53d16d33ec32ca942d350e14ba1bec988a5cb4a1c7e9ed38b84cd165b21c7ea541fa654fa8c55e669e93d2ae69c8cabccdff2113e3f47e91f9e96c36b4d173f0a7b4e62121b0cd5317d8bd8a369a2ce98fc5de6b710f7491b23f0f5b92112b60aa474bbc12a8b93b90a4e66fd5d8ff09559a46ef504878ff09dd761eb75992112b1fdee50c9587d75268b093c18fd27ab787ccd9604ad3dfb312aeb30ff4ce632114f54cade64dd4316e50c65add1648d3e6509f919fa1319da2d6f4f2424a89f25527171337e8932dc91b2cbb908cb7bbbc9998279cadf6cf)))))))
(br 126
(br 124
(br 146
(br 103
(k 8 5 13 0x4ca6a14c5265a83a393b083a3c844aacc8b49c1c9ebfc22e0e26a116bb90c1e66c317e4be6629652ca3a967b2ec9e32f315f52c24d873b2d89d8bba9cc5061875f3fca18a91c5fe930e2bb4b82ccf6831439aaec7fcec16d6f4b279610a93fc934bd94ba9263ccba9fe49c852f3d1860ae83a98973fe9e4d68604732a5e7abb1268f9874b4389e9ec24cbb308ff11d499cd166505d976a61749347a0c548f62885267a7b7f8ba974a898c751f26a2e3758f827c7ca4cd67a1ccc30ffa7a64155879aa4eb64fc11e329a4e6b70770e66541eb6a1a4e968b15326a9ea64a9877aba4e3e243350978fa4e86bb5fc0c9d8a9a9f3129e2a6a6978180ca9320ec3478b8f3093a4c5e5e1ec32c9d1f434196c21067ba3c5d2a4bc58e3f0d093a2d6e1331f9ac0d7eeb)
(br 143
(k 7 5 12 0x1330717e2349fa4e2eeb14b9d94b9e81969652e8f3d131a5afc24cbfa5c754622c4593f0ba54a4e97178192f10640ccabf4ec2aa8e1474b12144ecb4732c5dd69f2669e93313d32d2c93a62bf51812b172a9ec4c84c91739afcaa8b81adc0999bcd2a3a2d6e4f85ba072113f133ba9e24f5f08bafc0e7a40c194ee4fbad7ef3)
(k 8 5 15 0x1e63cec33708b79a5f1908b27eca1a6b727e5f1312611a97bfe321329783841e7a99a3848657071ff172ca4aeae1268fa5c4c47a561062aa3e0e08b47d1e264adff3d61aec27c25516b78189f30d197383f883cd51641cde2266f227472968393f52e269328b0c9796147475a3d2a3fc619a423caaa5a4e26107a5c0ca39fe49c4d460c32e96c0ff29c0d13b29193fd825516a7e762061fe57e9e2dc41ab6ff2e89da16330327713b8cf409f13ec38ca8ca798623d265bc860627c5b9036194651d772183a27654c8978fe8b39cbb11611ebb41a56c3032a2d3e41ca7a0f21618619fd3f4988b5bc0c9d84acba1146d1bc5db282ecad19a4d1c9f91693618a5a2d6f1314658d3e28e5641d132069f45897475075dbfd0e27c95aa72118649a774b15316f5fb8cf4b2c342f857d872124c9394b8eadd1e2cb4b4fc0de733)))
(br 74
(k 8 5 13 0x34a7c19cf61ede60f71f75b3c1ff031e61ff1d0a22aa5e067b678d33cd6e8b1134848a10e19cb745c0c33cf32ecd2771ce27c4593e89a5693226b781d863a3ccd323e868c145aec798458fe670c25d1fe3fd4795a8dc2106184ba434a28f67a4c879de43cd6759071d6b337858643070eba4c347087096caa79c7d16b70a37088f96c474b72b2572711e7d8191f19e4aea30d7582ea57611f50d79a7e6b3305bd24959465a4cd134b63b17)
(br 66
(br 154
(k 8 5 11 0xa3a8bcc28ea3039ec7c4367a3cc8fadd46a716e909033ac4c94e5ba5e40d0ef38f8b312e40de68767d3c22d6e7982656181cf475cbcba3cc29de6991669321e5261ab735886bcc9ea1a434f32dadc1c25b45a4d46242a309783a568b12b86bcc86b4d0f330f393897152874365609993c3c11e8729240ccaa387cac28e564f53f3fe430725610f07a4c36664f440d170720e12f039e97454a963d843e0f4345a1d9ec3)
(k 8 5 14 0xf32266f089d1e1a4b91932845d1d3241c33a0e41dc31337b0c83835b0cf306535bae323fc7f9de6b06577a2d460df491de1949939869d24d6eb1fe1be928b89adc464ca3ac9989832c643fd67133582f9fe8b51a4c3bd46195863cc54b0cd628c1fd52c39d84b587071873b20e5f18630e9e6f0650cab789bbcff45a1c73913a884c99513099329ac2da8d261ec1fcde22de66b29619422e2f03116f39b8993ce66a35b816e65a5c0c4ee32f343c7c2ddd647cc3278f30978fc0d0ecf1e6233030b4dae7647e8ef34c8799468b53c3ac8fa4f6b8984cd1e0622de6a71a654c6f226d345835a2d0e2326b79ccd6e20f330b729e064f0978f84bc7de687678b8cec4ecffb8cb425e061ff338982d9664bc4d072cc842dc45d1c81a8f3bb89130b6b706baba4c4194f0d2cc9d873d))
(br 97
(k 7 5 11 0xb0b3c2fc56d7e28e766581c742ec51cecca93c3c1328ecce1eef13393c3410f45cce4e1433317e5956128e675b16199aee43072062fec24cc73bce1a1469310e0ca87538bf08f439bc55cacf41954639c972a2546066543cce1f2b)
(k 8 5 15 0xb32075125e3cd7e3cc79cad264ac8fa56bfa88eb1e72b22c3440d7e21f2b5d887a5ea313e4188b8eafc25703a8cf63f311a6132f34367a23ef31038fadd46a70e65981ed3f1f04ca0e3ebf7587fa0ebb6983fd5f4fc7c47c2ee7acf4c875c7c3d89e55c2e9eec6654fc84545164766220d2111d47d9e8b4fafc90820e7abb8f8a77384c63a16c9790a2d9e26253aec47ccfa192143e0e8b32a1e0609f2a24fd7e7a161419f57f1f13f17e5788310e8b2cd463f0d79d3c3cc1166732aee3e4ac95c749d8b7afc7d4627c5da1c1752ecf0bb67c1e4212f0716e265461743cef6874b87993f5f358993cc21c991752ecf2dc8a3ac7f9262c2bfbcd3e6b2a8a383c7c47c95d449da5761818a333d770f9e870cac979548f9762cce1958b74bcab0fa484996e2ed0e2dd471f23e4ad0e47d465923e0d35b93e6b2a90f47d261b33)))))
(br 112
(br 74
(br 139
(k 7 5 10 0x4851d7db3c5990d5b91d4367e2bc45845adcf703099cfd6ed303f8ea564f93948489c756eb38f81ed1228f1d32bed9f550b3498694f8d310e39d264fc1c4743facd2628d3f2b9989f95ef313e90c0c9d8e748526d38f8af0ca3d8838fc0c4188324cca1455b3dbed9f35)
(k 8 5 14 0x83b2c8d90313583b2e3e9f20e1ed66cf2361bde64fc9f90d28d65a634cb743823a6f8dacc7f88e92147dfe973dc0d9e8b2422de622a72b2889fc842dd0e3053eff1a64fe272f228146ffa9a4c39e1eb70b7979bcba40c17606cb14637a7c486e644cee28d1395a4c22d1f818a322cc12ce26b78e886b4c45b2c598b33782ac0d0f3fcd3458d31e66f868871666f161348b63fd528b83adc908c11a73f35927868e71feb3958659a443e56e72434783a4c86828b0446e0ea31666f2d8a33044999651c1e569f9accc4c68e0df474f88ecad260cac126290832c0e3a895b94f41c1534983adcbba4c83a7e6a4bc95a0e930de9a9314d6369f6c854d2f45cd49784b9ec934ce6b210af10689989359085ba6a988a8cd69e6504f8f62ecd445adeaa8981c759efb))
(br 154
(br 79
(k 8 5 12 0x1034cc65c7c40e3f3120641d862de673d1318f88da7f3311b9891b8fbcc22db2c39793f07b9fa56f30f64c4aa4c656908a713265a2c4595122d973f8fc0c958697992f1ff3f99c6e7a6b1174ccc33eea21525b0b66193141d07518186188fa0e5f99b2c90bec9987b7d8cb61c6d2e40c32cfa5323f070da5b4582dc0c9989985b25cf7518fbcc476061fcf39992146c90ccdf6cb22e265338db0c16df616e3e187072571b658cb3ed2b20f610a33112e4ca4230e373d81a2cca870fb45cd61f71b1867dcc4d23ec7da571b25777106565272dc1e66a3)
(br 97
(k 7 5 12 0x2632128c4b867bed2b2087d8393d4c4ca8720e40d1b147a7bec7dc1c9ecad0e10f0720e379b50614f438decf10e37895a1c8399c1d0a10a41cbccaa922e4ce1e1ac9712e798ab1b9e821d2f03087819966246d3311b32c0c4bd76196670f95834cfa12f2f96d0aa312b40e1e8710643d0ecf83a2c95845a0e42b3)
(br 67
(k 8 5 13 0x5649eaec4c5fea30fb6588367a0e27abb1fea3a897c5d9470f1f669adc7d8cb2fa1e4f5315d8cb3ed6e650bb958a32ee2e28cbb21f49998d332c99a8d0a28c87aec990cf5da573320f17819dc33c52582895d90aa911b41e2e2373129efb0d35b9b5b23fc53cfc4cc99c3d6e7f8a76796c4869e46e7a83a5e0633c83c846791ba3bec474b79f87d67ccd960775bc0cf31766f1e61ac8283a5e3e07d838414b9a44b8cf25e1a16c69a5cfa610cf2d890bed2e0f66796ca7a5e1a16c973e91405b98c7cf62074f1bd9e45d0d0cf3dc6c40e3f31839350a1f71b2630718241ec31708db044b946c20ae32cf60f69728d8453d2f3d9f921585f69591b4f60e4aca3bec4f6c24768f6b98c0cca8b)
(k 8 5 12 0x22df63ecbb2109ec852e51845d5ed3256a33b93d23c4c4134979563e6f5d9ac41a8d1628d1711d9d9311038f9ff3d359475f1472b59a6433d312673d1f64c4a90cb8faceaa0b33fcce7a5d908cb34ca9098c7c29e1b3d7990d21b176992f56df68b1318f83ce7f1f2671b9eaccd612f8b8a2891fe0d6692da2c237079983d96d168551adc4ae6640c32cce3e45c8b9337daa483a2eb30fb4f6666b9088796d4693))))
(br 66
(k 8 5 12 0x438b7146ff3dc5c9919e3d898a8c4396e1ee2f13228871ec65ade43551e634c69cb62e3cca313237ade664ec34d6e67c5c518d333d6f33aac34242fb242cb25a90a1ac36788712b99b0c499869dc0c891217d9216589d93387cc49da1efb61b3eaaa9054cc6262a63a868a91ff21242194909bd6e8918644d0e44cff9092186a5e6609735a4c448d6b7054bcc4b9fe8ec0e62878f82ddf628f1d81a246592f7d91f0b690c7606876791d23e47d338399e19ea98ea5b1711393a3e9691319ea98ec0c53df64bcff838b753c6192f43c1d9e3cc4c96e898fc84678b733df651837a26261131f798892b32d8b91f33c44cf34b84b7d88753d1c41cb6b70c38391235869c1d0e6f97c36ca8b)
(k 8 5 12 0x27c47e26b30cf7d96123e7b89adc27c67a4c99a3e24df6b78e895cbc5b92697c761e19f2f16e97cb62e116971fc6f0c313359c742ce3b173f86f45adc3f986378fb0fec323b034ba4c658cb5ba3e9884993f658cb27ccca69f89aa43eccb4f96640cfb67826333a38b2ccdff031f7172f88eacc8b9ec3cd3e2671d45d674b166cb0cb4499efb5b865d1c8fbcc2dc5ba97478ec0c999f63cc5ba263f17035a244ce7b13b2bfd1721))))
(br 142
(br 76
(br 66
(k 7 5 11 0x3db9c1ff315182febf35146b780895afe3ef30873db3c3ed9e0cf32cc66a1cea33bbbc23f55819211bc47c7217d06a325de64848997e1febf90a5d8640cfb0fb32adcc30fb186ef12f03a7a1ce90ca127217d890bed250d232cc606bf67a2c778934adce4e5fe1cd338099e4ac61c4e9a2dc74a572516e2f9397fa0267e14b2106f39a88b4dc95b9cc312e5b9cf012622621be377930ce9c28e9a7b3e42b3)
(br 50
(k 8 5 13 0xb74ac19f0327cb3618ff95d2c45e7e17f03998fb67bcc2cd2653dfe11c4fbfca31f19e7991f33c45d2b8fbccee28c6983db4cdeef1de74acdce4cc30e974713345bfc7d8fb99adc67a662574f0be4fcb5fe27e875bdc6066d1ce40d9e33e8e24c2cd764c6067db3c3ed9e1fe9f99bccbe207330ff1671b3ee5a4c4f352e06cf4589f2cc52e06871669319e33cee1f6cf4994b81a2d6f211fe11f9f99f0345899bcd1f33d3e3a479a3eb759903206cf29eb32c881adcdb25081a2e3e24f0354410d3e2e8935fd7c4ad2e1acbf17f259fccc2629f97859d6c69cc546225252632b5fc7de629e978fb1f6aca4b034384952f035fd7d9e21cb320210f4f98a2c67931808fc3bd2b2fd1659a4d8735)
(k 8 5 12 0x8f9866099e95a7c3fcee4662619ec29dc89c662e1cf5195acc99883519013cc99bfccf298a5b9ccf22669adc8d946ff3b94316f3f1fe4f93347cee28c9f3ed444cea223d6e21cba6d5fc0c2068b8f83ed3e69a5c49afc2e97e29f034793427e7624abf2349097e9781ccc25ca3af845cbd121a6abcc65624c971466d2632b5fc7de64044fe66bf17e93618fb2aaef08baa90721090a63034488b20cee870bb8f87d47c36c953181afd9f35)))
(br 70
(k 8 5 11 0x11f0596985981a5c2dc8cb0e2e44e3eb3032c0d0e5647fb2dd2cf08fa7de629ec3678c31824b9164fd3ea8bce0240480d6430e02cb202e7202678b735a1430eb239cc3809348f8d330c618c3186cfa5c0e6219652d5179c04698cf818d33cd4e7d98731229950f35081a2e6623e6d226b30cb12703a593f999138fa7de629c196c1a5a7c3b9d2b3739331422de068b0ba9f26642aa42ce664c552791765a531549334fcbc21c9f953198195195881a2ca95dc4d860ee3ce7ea90ba1dd1b5bc0c3ce7e4fa2f2f04cceeb365ba59f25)
(br 103
(k 8 5 12 0x17681ccd1722e4cd2f7da7c748e93fca61f69345c99c0d6e8b0fb5b8b722e45df6939780e7035ba2d7ea907daeccb1f63ee2e932f8931dd6e3ccfb07b5dcb4a1b2c2ddf60735bcce630345c843ed2645c32bec79926cb5483ccb6bee42651d28f829d3c6f206bf54849cb4f31fecb0874b8934c57e29f31a5c0e435545a141ff317985fbee2e262650ee54a4c4fcb691e732144c4e6655b9764fd4349afe072508e0678fa4e6612725116a396e24e1f33658484ca5fadc45e8e7322e45d7e937d88fa2c7f9f7217988b1273306732c8f1ff4f45cc43fd162ec498655ba2c3e8ff45d3c5dc5eab1f045adcca2dece126bb1265ba2d7f250f64e4ba1122db395fa2d6e49bee0695)
(k 8 5 12 0xaf40e0255e3f3122e55c5fc7e673f2027d23607b2ed2cbf8187b2565b2569712ebf9fc94051a2e07311258997f3f8f90326a892422e83938a5e666516f24cf624ca39993317f3f25e3e9515217654cbd219a92b2a58225c872564a2ec953062e4941832545d27030a79ee7e1267b9289dccc47cf73f3288f9ec974abcc47e4a4fc4a98666cb4fb9c69903539134dd358b898c0c4d583178f91b2063057e8b0d64c4a38d88fa06c145a1e6621481c94818d3538fdce45d252621973f23e4a6d182a90de2257e1273192851a24ca9f1824d4de4284fe032132a2c819f68f82eb4d3b40e661163ed7f311964fd171f36832a8c8b44a55e6b7))))
(br 76
(br 154
(k 8 5 12 0x831f6bf20648892a457e8f20e2144ee5621b5983a1d1a08b42c1d064ec67bec305469dcac4599f251164f9074987b22c8710f0781c04ca435010fe21a9324b0345b3d7ec311b41c8d85fa2e07259983591681d7e3e126bb0bb13ea623c24297afd4d0e14ca7a2d7f03678b3166850bf46e572d24a48492c6e7a25e564c492836c3e62a33284c516cf5fc0d86ff0ee5fabe33c67c9c4fc06662fd864bc20e969790a772fcb5a672b8690d09f4397e599592fe7e30c519eeb61467b57c062e25cff15eb312541a7c43677331860854bb0c61accba1168540d0e24a4fc0d7ecf8d84f84f995161676916f530ca81a7cd73d13ebf0b9d66b64bcbf86c5c2252f759311d77309f75cbc98cf4d61d69294f3ae06655189292e6d13eeb5fd7c69875a1b17978458972bd3f694ce7a4c4434ee1dd3f515fcae3ef3)
(k 7 5 9 0x126c3256ffa5c64698eb678ef4ac1bddf1b1194ad670f1d317739b44cd1773853ccc4cd6e93266e77fc844ac959756630c77a425d09330d16bf67867bac619a6ef23283893a570daa93328e2eb37384588b59c85fe85))
(k 8 5 12 0x8959cec34e36a70f6958608cb59a573b87b0c16661cae1e0b392cee36ff2069996914f038f8a712559adc998e752e4a9f8dbcc10f494455dc5dce2371722eeb29eadbed9e33c49526a91063ac80c5c98becbe2bd1f92a7de633c328be17d0b17236679e6971014ce2eef11b679e63cd2e9f61861c3c29cc377b9c34d761ed8717045c5d8649517236d92364f54f75c7d3ef335cbc868ef69877a36d35389ec9446eb30727b2b2564f64a5d067a67078da56a913d87bbd8640d0f1035d963458bb34c9a34c46d9ebb9eccc12ecf8193e2ee5f257f899b4c40ca95db9c17c8099516435339f8929ce4520250a0665608436a299d660ec38b93f33ca7a5e772672b2d281a5f1f0cf09ea71de06256c3548a71cc98a5ec34f8771ec61cfc3ed9e47c3bb3e62732d30d05132a7d171b236a790d1864fe9f01a5c5de687)))))
(br 112
(br 154
(br 153
(br 131
(k 7 5 12 0x2640c343cbcb63cd1b25ec337a144b8a3608934a8cf53c5bc6c49a5c54b0d0a3712f2dc58ced6db5849a545893f1b1a60dd0628ce2c3c088b3ec65b0c4bd1bb5d94b3db6822cea388351d0a1dc8f9bd6e9519633d17a386f12f429dd6e8712f43c9aa3095b5a7c25e8b4287d10e8365b0ed22111b106c342838d244cda469871618ded634e7e75)
(k 8 5 14 0x9f12b3d0936793edb13e5d9276dbbc1a58225d3236c97778997db2c6199653e1e53df63bcb4c3c77a1e1bc935b853bbd877191865c3e574d2324664627cc32ed9e12eb11761a6a30eebb91a1c34cdeb71b265b0cb5a7e9fb385d96632ca34f86f5bd5e7a0ff5712bb5c3c618b4d5e7a43e566f6dc6c2dd2a6d8b729c8ba789730255c4fb4cf67e0eeb712622d6e951064b8ee25cda9916e56ca737b6e3e2d7693e446db6370b4b02979ecfd3ef308b4c8ea304b61bc22d4e1163896d3ef313e2245b45b6e3e224d329a91a8db20ce8b25c992dc5b88b25c6f61e5ca4887608874b8c110e9720c641bd16aa851b6c61bcc51a32fbc0d3d0a2d2f32ee1e68bb7c659643c8313ef30cf3cd1643d0633c1f5e69f4bb2c5b93e27cdedb10e3aaecef2f))
(br 141
(k 8 5 13 0x48c4fbccb304f9fe068303fc0d1e970db58897678db11f87a1d8234caca0eb316edb12b2cda66d9fc8f9770f378750679152ac110f5b90f67a151620c4bc0cdb176a326e36e3f0f4cd042ce0e28c20d46856c92312b6dacd9e39c21d827715e73cad771705bc1d2a28d3e25632ca3a3a1d761467b1468704228ce29f6c8bb19691cbd9efb132518db3a8db2ce8e39d76224b311210d344188745a1427d46716c859ac460a6ea3845984fa27d12464894b895a148b37a1d9ec3)
(k 8 5 13 0xa33bca588724d2a2ed470321e43d062cc831765de06779f69e23e9196cb743e82db12343cee0db27cfe1de1e834c8997db2c518775b8db186cb19627ab3a593b10c8dde24eb77d86d8ee1de463ec6f95d461f4d23e5194b12e29d47237785b8b7449413b8c316e53cfe7a34e3f234adce25ca4a8c65aec48e9e16e7ecf25a13f27116d351b65f687cbc5783aa0e0621c4c9b44b8871828b2dcfe3ef31320ea6d6189932ca5a7e4fd3efb45c37cae8e0c12dcac48d061ce752dd5c58845c0e9e1626d61c9c588c373c3d9e4ac4b923a0b2c0c143a2cb6f312e608b325e9e25d3243ca392e8745c0c45c2aa2d2a4fd174988558b4e3f07)))
(br 74
(k 8 5 13 0x12b23e518b728e672f10669897b64f633d1225f4925e4ee46d924698d1e0f750cf4591d11b67a2467c1df64ac0d351ccd124b88367cbc2833f4863e1e46f25e66f3aa861061a093369a1c7b037c5c379a56e8914622cdb0a3a0d1c419a66f12e8708b208b736cee7b8d91f2633379d3c3ed621850e20cf312e43b4cde22ca3266d305b99a1c4ccde4587f415b9170d399a4240c3f1bc90a2e3f4149c1eca85077818fe87821e0e511feca21e41da63cc79b4d16b71e69fa783f926d38b9030cb93a367f0894b92b41d270f67813f13a393b1bdb61bd6f1d05f2dc971a64bc7e3a27d3f1264fcac8fcf682f31961b7414753e28c8f8ded35bcbc45cee43819cb7073783082dd16f337cf40872d9be830728d9666c1)
(br 66
(br 109
(k 7 5 9 0x12b1dc4595e959171e74f06f7cabcee2bc8b90f3cadd131f0de4987765865c9ca08b71fc3e9a22f271413b9070f9783dd3c8b85b81d9636cf0f21e4ee4b4679e69e30d2b1dc619bc1bd6e16e44e5e6f61a2416e5ba3a7616eef1273ba68a797b3eab33)
(k 8 5 12 0xa712b53853addb23cd2314eb799b4c23d9e5bb2c44d8283a4c448874be0e24c8d9bd2f20e4ac7d8da1d9e20c3ccdf2b0ba890f33e547a7d9666c30998f96e1fc8bb641bd6f336990720640e5a40cfacf11a2659e5bccd9610695997073e446e2ed91234392f46c995bccd4677095b3d8679841db2c3379073cc25e364ade65960ec3a38c33cc3d96d6e2dd1b27e4fe3ef30893658608937b0cd35bcbcd6365471a6b71860d6c3a386c8d66f5ba242d8df2b899131e651e66971072fc3c838fb49a0640c5ae0eaaa9ef38f879cfc41ed74b27e41ed72f44c65889d1c67ade5e4bc9779d56665b03d9dcc38d8c3267078b83e86192f4744c8a69035b0cb64b9065ed9438f90895ba9c5bd543d82dcb72f53b65468b))
(k 7 5 11 0x11ec319e83a0c579ad1320e24de6a31f2678cf0a33dc6c51bce9e11ea383a2c34c6f5b88ba3e7b8982dadcf3519dc7c91b678f92368b8bb99b3ceedb08b0daf3a386d0778fb3db61dc459133bd1c931f2678eedb418af15e4cd9f1b1f222cdaf31630737a643b96e3649eade5e1865b1163ba4de626443ceeb12669db6c20cee4c8831b7338fcbd9f55))))
(br 124
(br 146
(k 8 5 14 0x5b93393bac67a6651d5ef327679933276f3a393318699c9db6f725a4b5b64d57645d9e1b727079acd27a3c4dee3cc36d0f1319ebb1b636c93899e6b1998bb34cf70b79f93f52cb647cf7488b799bcc678cf5bbac999ce2cd277b8a48535bccd1f2672775b6e9e770eb4a9b6599e6619710a996d068e33ca5d352d998599e6cf051abe9b2734def2b045ade661262c51f33678b4897438b13debe8d23e5a6664cd9ea929645adde64cc4acfe4bac47984bcaed6f75982a676f7618cf19e39d0e23d628d0b661aa5761d51f18733187271ce7f0f373add461e61f73143adc58b0c22d8630d26f769c1c3ee7e758db3ae4e1d4619b68f0937d87389adc36eae4ad2775b3cbba389f30c22c51ced87270a361858cecf349b4dee264eb1d621c33a65b67f08b3cd3ea91e60d28b1b67789ade3ebf)
(br 154
(br 121
(k 7 5 11 0x12b09303035775a35b6af9595b9fb3c578bfa08bf4c907122a7cf5171f1b627ed35b94633d2e41c4fceea8c743acee4fc6467cac9fa3a51e336549869c8c4391f199d89f12a8b13e2dc4fa0c4f8b5cf56f5f458b7519ac045b3d0a8d9ea5e3f33)
(br 131
(k 7 5 10 0x16299cec991339d932910c14f946235622666f0feb167cac49899a0887b3e1211a999184c9268d21e24c30a1cb621c9d9dc4392a9341b3e66bb14624d7624c4988725516b70e228cd24fd269f998952ec4ac3c4289549ccd9efb0e75d83aa1443ade66d312b8792b368a31a62a495d34ea875d836c9c27b279d8a89ce6f95c3d9e4ec5dc8d2b0bb2da8c42ac666c3)
(k 8 5 12 0xfb0cf4cdb616d5352d33758bf7d8eb2927dd1c155273348c9c5d851cac0b72b49b3c4caedb634c939338fb6dde08d4fc7c24c8ca7e673b047cccbb6d8b75fa6424c8399899c7ca7c9c57c5dda6672b6d8b1a0d7ecf7593d4cc67a674909f5248e590db428eeef14999a564cc4ed868f4acb30fa6b04aba469984cb3dde7388fa8c969825d92727b0951867d244992a33d0a33cef6999bbca9923a08cf99c3db61ce21e66ef6982ed225b9492ed47470b708747a8d0a49ccdf72f)))
(br 74
(k 7 5 9 0x610f67b9d65110e6788a771d67dafc4cca0c7d9e52c759173f08b1166f9eccd6e3dc27f239eccda6f31f62c44990a93becfe24e7b09fc7d16f324e50666fb5b82ee67232671769c1c1fd9e34cf35b8f341cbb1073f8b787b3df775)
(k 8 5 13 0x4cc5f849a2dee99049a7c8f9993323dee711ee4ed0e3ad1f4587dc6526a91ee30c9399b4c57926918a5bcc4ee5afb17723116c087713e93478715dcce3224c3489122d26c39391749c2c5772309361ccda7070cf878539134ccf475b3e4e4f48716edb1f624cfb6db3c4661e226b71b6f71b6cf9387db3c3dcee574d6087db3c7d9a6b71f70f0995b8996d899b59f6a397843d9efb12b10e8b87946c383830e7a7bd2c7d91622dd73f798466973704cacc8b9dd623ad9f2714636c5d34d1245c779a7133bccc4fd199b8f73ec3ed06db1b6eb93887186f724edb998eb21c75b3c265661d6b73bb6eaec10b78f8d325eae44d2327b4b16e69cfdd62dc7bb4d4627a8b0c320deea9162d327ea7847d1719116772d845cf4deb70eb37b6e66f31465b87b698f3147519ec3f9473b5994727e8711ea345c1eca85))))
(br 88
(br 121
(k 8 5 12 0x4cabe467715157b6c599f625cdb9986b1471e4beb375a141dd664e48fd452e0777baccaf488cf24c95a5c25d473b9b649d46672511f20648d968f4f89e99e8f6d865a347496cee0e66dbac87aa83991775a3c8f85f49acc518cb28e6628e2e2353277428cf0a3919ac5319ebf13e59c1c32c48acc6d2287315e8da443392733468cf5f84cccf2323699d344ce06532d9de4a2cd2526692c8d173ed2ab71215464a11f8ba8c4b96f3322e5b88bd96467523e4b87b0f2a35786b1079994d6e07e5f25d27253b899a5c8bd644282e96d5f23107999d621ca2930d67dadd2ad3)
(br 109
(br 91
(k 8 5 12 0x8f123479cc30c679cd1e1fc599ceeb35a34a687b4a84a8d7239291f46ceb1f839a3d9e5b05b968cf3ac4788f9aa4b235794c2344c94d7590367a3ce6234618cf3ac4ccd51a37a3cea1d467a3c59b0d0a3ac9c9bd2b3d11b9a88dcccd645d0367afc39e6a4a9470f34f9284f16c37c5cf622e8d22f250a34c846c3c6f0f2209762e855981ce4659c6c2361beaa45cf285598424b6851e6470f2468f88f4ca4b03047904b6132853986f1e41750b1759ccd9e77)
(br 119
(k 7 5 10 0x5186b429fc4a9ec51891abcea0fa7f2bca34294c264fa133350eb4f9ac32ce9468af29a3cea4e52a1ac6199e5b0a3758990ff3b5987f23d9e5342cf4208a34289aa8c8b851a15327b9189f0eabb07f99c8d9e77)
(br 70
(k 8 5 11 0x186cb0a7d5cb249e7a993a459857c9e362bc3facca633c4f236b319e59d7e7a11ecf0fe45e369daccee0773ad6699baa145d95e2ecaf3a8af8788f0b33bc3cfb20624473c9d2f8783f8cf0f95b0d9623e7b22eb323ecf0a8b3d1e565321ec2ca64ea3acb32125991ecf42cf4579d6678eb10a45cef0f59cae37350f643d660af899ecb322ecfa38bb2bc8781de1e7b5d90f57c8c9995ecf22e45ca6b3a785dc8ca8abeb3166cf0b3679ef0f4ce5725)
(k 8 5 11 0x47566692ea45e36166ca9529e46e2e46d6623d176791f0cb9993340d1ecf8e857a2f2b2169b2510f10b1b08f99c9499c5d9e1ece975957057d5e8f2511e7b029a7e36a4ba6467519e46c29a5717598ee22eeb33c20ecb2319e0f73d91b2c1deaae93a884a56cb23a3bba52a2565943ba56a38bacc9597e4ae2ecf92c9c266cf10367dac3d99e8f059d3d06a3928e71d443d9e5b12743d9e30c7526723a6cf42cce72dcad9619e5b0f63ac93c24ba20d324a8534cf5996c6f42cf4598579bce715cac428834c94767afe3735))))
(br 103
(br 91
(k 6 5 8 0x1ec14e061b4494a6774683fa4a3c9dc3688710e87c24ee5b91b2c878951de362560643c958b8950790de5b429de46b3)
(br 145
(k 8 5 11 0x1dc27d967f03b9fd33411060ef3f9dd965dba440ea22355e43cef1867f0961de361fe776559a148e9f61666fb29de951865d8c321e9eacc4f9865da3c5d98659a66362ccbb1671b166c383896a1c4687d2da3c2cd1a830b34289f1b5322642da567543c8395795d9cba7f05943d320ea4cc3e1243cbb234878fa5b999dd9735087abc40e6665aecee0ba775988f30ca09ce8789f838af95b2c3b90f9585183accff25)
(k 8 5 12 0x75987191df2f1663bd874d18659a826f2821dc16d668d42d64748eb658c30eecb3f875a0c4cc0ca0b0eca1fd2a20c77206b3428c32364b4716665842acd1a8c8c307f659773377885266cb7d8753ec7d87da151b1b8186586f21e8d255661bc8d61c6c506ae254469d63703acc7475a36166939fe4a30cbb3a48d92f7d8e9759ec598e78da3210a7977d544ad67252e8eb1de92aec41e361fe56b337c5c618af7d895acc599dc618c3479fe4a17e4f9cc3b837ccddebb30c174779bcaca350a4ae2eb38d87f1861dd773316647b9e0e077929d47792b17566851033ecfe830bb369255983aa64ee8d2a69291b848b361b9d9735)))
(br 115
(br 154
(k 7 5 12 0x973ac3ada63bc1c8384fc6dd68f02474d4f94d49c25d61dda6b70879c89323f230eed392841c1c8ca36eb2032384b2c45c8490148d35254f87d22e5d1a60fed33bc94da07f8d88dc2517a6a7dd60753fa7c3b93ba391c9d8369f4fe69a0e0ea31238491923f074ae724a87d4ae4a47d07505090fa07dafce67643d0711b2ba5c947e20e34e96a38bacc5b85b87f9e9b5de2575b45d66c3)
(k 8 5 13 0xc318669adc20cfe5056eeb18630d962fd320fe2a3415ba7dd61961bcfe28d6e9f0bb28e8e7783828cd610f4f2cbbc424995b88f16e6b519192329965a7c16d464657614717699de47650b7658a3698d32f92e2dc4ad1f2de8241d873b0777483bc4ca0c8d6e28d969582faddd69909d9dd2b74a0f1759a142150775891c259610b3d7783fd04cb07fa08eb5962e856987741cb30eb095ba5428ccb2fc48d9707b28cb4ac3a9de9a30c979385d9dc95848951a69de0eb346828c6594699918919969953d66772fc28e361cd97075b8950cba8cac9fa9a47c48e3eb3a0a9f0722e5b85ba573f1462dcdf4f919dda725))
(k 6 5 7 0x48c5b67f3910e7507b6590aef1b25065640c5ba771b0b79088d29b1987a650ab32461fc878853fa356717)))))
(br 76
(br 154
(br 109
(br 95
(k 6 5 8 0x1031d644a2c67a4c759868325a8f91f9e88fa4b33818eb0676092775cccd60ce8961adc2bc932a8759ac98c0c47a4cd223681a25867f)
(k 8 5 14 0xb30f62aa444ce2e4ac7dd359630e367f06e1acaa19ea791bac4cd229184ce7a4ce574d6587708b9dd672b30e3630d3397c3c61a06538eb40d9e46ccb1671f29699a061d53b40e36539e8fb19f1b4cd0f959030b38f9ed136b206164658ff030a725a40d2da79ae46eb2069e8ff0f808cb3ad03678eb0fe61cec759d4278ea770f391a4b0318640c9eb3ce6cb99a3c48e5646c92cce060a6eb0ce7b1172a8ba7357aec75a564f411f519ecce7610c8b3b8759dca713b758468fb578782359e9dc3c99baec6b34293d22ef303f9349e95602154388aa7b67d543ad3b12d8da5e5595839a34eabb57897cf43f8bb304cf13375892d5e1eb32acad262466b2cc7521e75849974ea770ba26a2443e363f867c6d2f3a875c6d2f13e498bcab2b8f9bc1886798755428c148c33e0619e75b5c9e7a2ed1219e2e9d4ee83))
(k 8 5 13 0x2ccef1f677a4c4648cbbe66cb10f2250e5652e4c57f0310a97893419314cd7f17097659761764952ecb36849cce1e07db2c12f038d90365cf4da451863fa1427cfe1965d914db23438bb126fb06d24d6e1b48521e8d9d4ff0308b61977175fb3c4fa12489699988b0ab914ee5c475659b43aa451a0db1b5b89f055e66cb36a5c12e4f99849cfd228b1963684ce7e972bd3e5d9786591420f334f6068f0a761adc83832d868d22a450e1d54627c1d5462253e2aaa33badd7ef3))
(br 146
(k 8 5 12 0x246cf123679d41d723678af25632c453bbade61d66915e8f1743ac8a7721e75cadb68d1d63accf9d8cf578759d4759741d6f33a9bcee25e1dd0e51c7e0e28c8b0fe228badb045c0dd62069367d9d7eb70bb9d85bcbc2bc3ba4dd6e916e0b716e453bbadd323679270b33acba404bb37abc8b8de8993320c848de8fa79dc938cb2268546cac3f98633c42ade5ebf6d86d9d659a3443c59cfe46b72fc4aea22cd212fe4ecf2edcf4d0777388b6790312381b0c81a46f320699aa32b1039187513e4bccde616747739dd1a197470a3256933b97ee72565fb0e4e2bc3a59e998b3a78b3379dc1b58644cc151881b3ce945afd6f1d)
(br 66
(k 8 5 12 0x21e8d07bc3d1ab32661ecceef1671710f28f3f4683fa4dde21e771666f10345afd6e3ec2350f59ba42dd16bf8b93f4bce90839f87797dd41fca63ba1e46cf1471dc89bad1a3ac21c8f9ad163ad666f2fc1ad12598ee5fd542428b3797f1d5bbcc5188305d67b2cbf0e6b70ba7796e48cb78fa8cee4652b09777cecb710132c5b976460ee8d23eb716e8fd3e3a3bc4ad26cb2deab0f28c3ba3eeb59b9cab9860b27f3ac1d6b3899dd1a0ee3ad7e5d0ba8d9131bcee11399cbc3ce66759ad7f655b8538ff3d0cf3f9d67707bcbe1e03dc9ccf230cf0f9edd448cfe33c73d3c39e4628e5f3d93a0c998b344e4621f233d92729cb79787f13d9188997c05ce6f1ce4bc97b3e4e44cc35bafe9adb)
(k 8 5 14 0x1169317e1ed2652c7ba0d971d0419ddd22ec49bed7e0937bb2c65926fb23703081b2d0640d7f3f12632cdabb8e86f4bc5d8499067775ba646cf03fb2c5fbad9e5d8cb28c51a7c6189f91a071907f67afc65946778e891a3e770a38f8eeb7a0b9c45cee1dc2469f74baea21ac48dd6e904f459bc8f875a8ceebf5b88b28c19e468d19623f13368de24d7eb78ebcc1bdd632c5799c499bc32c83678833d8af9194e7a0b21eca7231266f1d71339cee22673adc4999f275fb6c46dce1dde646ce7116f312624ceee936d9e1d2cf0e9679dc22d9e32db6534db3bc9c1ddce4bd9e79c65060b7a09e6eb25e24c8e12647938db0df1b3f875a0677116935bb3d7f55))))
(br 70
(br 154
(br 109
(br 121
(k 7 5 10 0x4ac4066245d674b19e4ad17578d6eb15e2cca72bd9e4ac1dea2eb8fc6c27c4fc7dd647d1b67ccc9d8ba2a90912b8dccc46e12eb4288487b48849c25d6af08dade1224695c25d6cf2562a9098da662e309759bf2e4d033b3d1f8d93114f5b2e641b3e0619f1b45c4f9131f75dac29f0336813e9f039993306e57c8c9dcac6794f3745dd68f)
(br 103
(k 8 5 11 0xbb12645cee98bac29e6661dd63ad3b98c0c75a1e1d70924b419190f598771173facc535de226d63ad17479ce6623e47ce606b724e2dcbb0ee8b999231272728295cce2e2ae95da44988b419440ef479287714c6fabdc5d624c4989398aee1e2252508fab9319294c98a2e06c120621e77459f6cb22e2677f928bb504a088b0ea71339d7090a63993359c5ee62ec4eca681a3d12424cb2125d212c1212479032ca167a0fe45cbb87ace571b)
(k 8 5 15 0xa747c0ce74ac3d92632d0632c83458891128f539546092308991a3c478eb3da9dce08f39ccd961b433860badde3ad1e7b0ce4f90348c4960665ccd1e73af847a0c671066d9d914538a7738479cd6e3ed962dccb0b70d68f2ecee1a47798c94da2063bc944243bc96028f8775dc8c2441acee29f091cec391c3e020ef0f5dd34f613780c0c2ee9e879dcab94e53e664ce4e15e530f67792adc20d0a8f853a148f91e671b759d442a3e04f9ac4953e489233f94c91a9eaf0114f1f819252aec15d82256e3bd1e5dc8c5d8abd3d1e23ddec1998890fb99a3c23ce79288920635a3e66c306191582bb87a1c458c3609ce43cb7578eb1d6931dc87c6c47a5621f2b49b05763ae3e30c7710f59a148f8eb23648acc2784539a3ceeb702ed1e77a091f95b066717)))
(br 67
(k 8 5 12 0xef266566728dc0c1133397a06214898db644fcef998b2cb24a0bec141d0a22d1b6cc5c9d9de11f3365822ee64bc6c8d8779cd660632df61dcfb236acc0d7626640d8223683aa50ac30836183fa7c7729b2cac88f5486f3baee46cf1863b99e29cc324661a3e361173baec2b26d67b0e0e65b9c458c38d8b1a7e8b8f8424eeb70cf81a7eae12f8d89722e7ecf25f1f08fc94eb6908db3dce7d8de53d5cda1a6b6a830125f1f4894f11e9f51c60b0c8f9192336365cbc11596608b718633c428b42cf666f3)
(k 8 5 11 0x27634ca791a4e6585dc2636e714e4ce5627e361bc95b0c99a82452e85bc2495b0d8223f4118669082eb1d68b11f458b2739dd0af3049b645dcce2e1772512e5db0c5109761d7c405865dc5dce41c19733878a992aec2f92b4ce4a25e1ec313f6ca1e24c3691928e5339aa6ae604a7d5e66fb678cb26632c8da7e910cb1273f4bccd3e5f2969f89799c95e6364cb0fb113335bc5c5d98630c75698cb3bb9c46e3e27eae27cd327e8b488fb23acb23cc399bccd72f)))
(br 142
(br 146
(k 7 5 10 0x1b4f719625d265bccc37976e717679879c8c79ccd1b74865ccc937bb3c81903678b30f2679991793b6c818d31768194b699ddce4cc4293391c0ce7618f70f667b9c45c7c4fe3e30cb7bd9b425e5b4f94b0d71f5bccde62674713f272763ce3e9991b67adc59a7640459c5d5e305278194c9385da1c3dbcc3dade022ce2e776dd3c52ea236dee25ee70f7b4aa3576787db3c2975149c0e672b)
(k 8 5 13 0xc339c5bd1c659e71914e176db3d8db32c498772dbcd9e211167b861ade8e22c67bde3222e6d9ec177336db3cee7127a2127779884b9cdb3d865cfc36e9e9eccc77ab31b67ba436cee1dcf7988db1b644e56a723636656c3ac8593ec1ddb614ef76187767c3c30cb2d92284f583330b38b87b2cd1953b9c236f73f88ca2db21524b9663999b0c3d959298c318665aa4ac8d24ccf22071b5ba76b32365648dd1e7e8b9e859c248bcc45bdc5593bb3c30c8bb48fe2cd5199899b0c67a668b9e8ac8fecf2a33319e2cccf77cf4a619e59c248b9fc45d6e1968f6783fc5d67333bb6eca85))
(br 146
(k 7 5 12 0x226bb0b711e937582ccee2a52b23e379ddd6e991b3c9592b598b73b8f71ee8da563dcdeaf19ecb20e41cdf1f4f889c7c1dd662d69f839a6f748881891cfd9e23e9f0ee9fb3e9e95ba51375bcc2bd0f5d87b438f73ade646d0f4c48ba8eeb678808b33de3ef32a35705459f1b8b9fc2ed1f43a2f0f1761bd1e23e77166af8b83bc0caf798f312396b3d6eeba781be5aeb43c96aec87d7e56db)
(k 8 5 11 0x41c10623d26777497b20e3fa1c71024e12379dc1fc833bdedd6e991b3c57d9e1eeaf1a90704f48a2c33dee773890728e8db3c458770cf45c7d6e46c7ba37694f96c236cf4591f4f86f4cc4fc7c8fdeceeeb74bcc1671b8f9070de45cf6664cd176183dd53472dc21d6e1dc3ccf4df1f049badd31722e61861d3ca620ccb3b83fba5672367833e37593ac33e5f5f16640c59c6d9e23eebafd3c8192d8d917af94c5b8f645dd607f99c5d660f3a8899c5d6e411663dd1c1fe9e11f9982375914599bd6f1b679ddb685))))
(br 58
(br 103
(k 8 5 12 0x3dcdb1ee6d881cac81b6c818854d666fb5f9fc2fe06206a72fc796d816d0ea72568b618458ee6f2121bca63bbbc36cc35f9fd1f1b2764ece24f49da7b1b07f49ccdde24c43d26531261dc9399bbd76e917e282bf17f1b458bf5048f17f0311622d7e937d92323e478e73311653847afe4b036dadc21f2349887618e91d27d2462ee072b0f738c643a4ef2987d0d99fa1c8b8186dadc3a48791cfcbb999dcb6186459044988b116719a9dca68fe3dce26cc6506cb0819378d96db626647bde3227c1f50ec311b40d352da2c9892a8c8ee935484fd0ecb206930ee1c421cef3f2da2d6ef3)
(br 109
(k 7 5 10 0x1972524b35196ef055d7e6999adc14e7951996748a73a5de4cc9eab31f5b83f8714fcd49587f389a4a32313e14ee914f53c6dde202795b92b14f3d3f8b71c440c5bc96022f24acb98846c85778795bc0484aee9a7b)
(k 8 5 11 0xa7a8c9fc7c2e8a347c644fe6620cdaa9040d265b14ea3808494b6930b6772566627e9325432d1f2d9de460ee6594f1f6bf3a4d3332064a88b9fc7cdab719634d6e226659e69f0674996e771e634d6e3cc9ec0c95a5440d067749cfcf6028b4e56952a443d9620cf6770ee8f8de3bd1953adc243032bde64647d6583ba3f09119289f5469f91b9c9d85fc0d6e1073f658931965bcfc40e328f4f9de32d4d06c8e57f250e75f873cd65e11e5117e69d969a4ac3f90647afc988cba39464b3f36873cbccb02dd0e3b29aa4518879f895c94a29f25e958d3a6881b4d2b929b64627e98a572529aef08e464712da2cf6c3)))
(br 74
(k 7 5 10 0x1d23cc512cc3b9ec5188787c7d26e70ee22cf67487721e7b3a48edb045bcd25499391b68527acb26665ba5decf1a659892ccc2dc8d0e26731146b38b921166909bc44a2c3793f45c7c5f8de4fd162fc6f2f8bf44ccde62cc5fbec599bc7d96626f1b798f38f8930db035fa2d9eb7)
(k 8 5 12 0x11b45e82b75d428d335b8a30d379c7dce3cc5ba6649acdb7390a322e46d3f99afd6e0f345a2f1f2821b91747ccdb6c114636479ccccf1e633c796d90f4cc57bcc99b4d1e33c2da3ef345d3c799416089dccc23c4397e66f3988819b6770f3116fb99a3d9ebf5bc9459a4a21eb38b8d30a344d4eb317e40c8fa8d6627a47d665b2668f9bd16f35b8b33cc2fd8287079bec79a79331168f4488f2af670d61ce2e79ccd7eb76d8931e625f477d996a910377865ccc99a2e3de4b2b498a71121e54f215bacc40c6f0de9354874a4dde21c439bc23df6bf5ba2c24e4e1f621e66537796e3cc53378b75f8b73c86588b9ce6622606b72ca37912ef47b6d9e85))))))))))))
(br 96
(br 130
(br 122
(br 97
(br 54
(k 8 5 13 0x4949aacc265ee83b4c8b96641c4061e495df175d89f7bcec7b9a6404385430d21fd37259fbdd664fc3f8753592529c29d332d6989911f3d87c04cf24a29c53a1c9e8a79ca26d60fe3dcf67ef777c8c27b23478478a79f8f79dc749b8cb29e7b239c81bd77354c4cf11e29d320999c99d131dab847b4c5b89aa3c8b10e50a6cd22dd354cce413f234fdee4d59f0992c0c26c41d16895d89b246ef19546284839591c33949606225debb21e4d9036988956ddea79ecac598a997e064dcff2f2acd5c39c839f9fe1ed3d87a2d764960210e44b843fc7f598894fcd5ef1b)
(k 8 5 11 0x8920c69a1c4383de6a835886f0ea8f20d770f0734c86734867c8c849d51e32d2b1eed343a8c4184965691925174753dc5665519fc24b1b8b881adc95bbc2de6e77c348d8838b8a1224f624ab724aef9ea03355d843cba45d0f32cac225c277c0c24b1b8bc05468b23a32e4634e3632d2b1ef1b3f91b07f8dc056e1df0108da2f3586a2480923779a68f51a7c9f81a64b237b84fbde3612577bdc8093f5b92377cf444e147794e7bc342ca12112995388b2648ba260224b2346def3587826d4391bdc069a1d9d2529f1b7b91b1173f1130d10922636564acc6e7f3587cf4feb3))
(br 91
(br 129
(k 8 5 13 0x1bc4761e8b11649682bb06f4088b04aa9e46755d9170b327c95a8c95622ec9b1bc539ec1d64a2c458aecc2930b1b7a1c518a73d9368128251a2e3ee90da1b45a1d3171353d90f3786f28e3f412e87309b87d54d340a244094b2af3f9289fd7c4f8a151c9c58c6e7a0f6679b491bae8e48c2fe4e1beae6d13716343ae871554a1a589f2864e1425faba8e3f091664757627cbf518b18780a6a78eaec5889f564caeba38bb0895dd5c449170f13e2c50e4588b5fa8e3e99)
(k 8 5 10 0x2c5de162ef8fa4ea3262808a79e92540458cf67f0f112588a72661abb23a8790f8684ca4b1f11d80c5c44853995330d518b122e47e127b05d8091f4cbfc2251d87a9d671b1fe47cda23a8fa2ca7266d21131b132236998fbfc9186f404a744845a8d32b39a88b86b4c40899588998092710958c6c2b29980c8c87880a664e2c636b39a8934b453c9d2311640a2493a46b4a661a05729d474cc8dde0c29306f74acc92aec28d1207b51926950b637849d6cba8b0de8174b3e2eeb))
(br 103
(k 8 5 12 0xef0ee70a4c849123d8754aa8c45d2b23025e1e931024f8817782cbbcb121a8720e9f32a8e5650d353bd0908187a9e46cb12514195c361e2044593e40a8c20546102a786ba64e12d1473584cbc4996252cb13f88313641ac440a8e4ee98b88ba1a29d03311df251760cb98c9d4f4709524e9f53cf646eb065a2d4629d237784094c6f1468b1762ec8b29cda2ec408e145a9e1e1c4aabfd46699c82054e7b3ac8787b45d47430815392743d1739448eb28e8f196ab93551c9c9e8409355ad06a3938b12a6588e4759bc539468192bbe1303)
(k 8 5 13 0x49c959d65a4eb23e75cada6b30d351892b4d66164539013291623f3d22f2d449b576ef11b20dd647c4f63e2266b1b69895b4c13325699b493bad6622f3b2371f51a7c698b32edd62ee569317643d162049f53820e2ebb0e740a9c2cccb53a5a40e2e9f4486d10d9ede413d77aecde2cd1b27a8bc8e1a1847fa2e87d566b690b340e1b411161de4751223d0f45aeca1a3677accde21ecb419342ee1a4d52d0f6ef0f6f71239e86f599ce4d52d8baecda654cb84505d63ac494eb37ace7a2cc599d7170834f91b3ad55599bcfe40c950ff5991f27f5181c95174d8a32cc75a7c3ad3f011df0d0a32ce1a4d1661069f3f8a310e91cf48f9239e851a1c7f0eb43a0e6b69779653240cb31d61fe4643d2627b790299e9bca20deef1d64d6464b477cf6f274a6cc2950fe09b779367a1fc9b74a0612b1))))
(br 134
(br 112
(k 8 5 12 0x268eebb176d330c0b73d8192f8fa9c5181eeaf035d861a7a1473d93a5703678aba9c8785bc0cdbabd063e672368fc5c1a697a9c44d162dd4e6712fa0a7f178fda4818db0deb38f86d11a51a5b035d83dacc40d6e22d2358433a6b6959c7c2cd1611f578188765aec8b845adc5bb6c41cd63f0f32a648786dc3c89cf63e43c2ee7b1f18620c9ea9e3e96e445236c9e9773b1b65985b5dc7ec233c599b71f22e45a4c14f579e98453a052a36c93acc2570f6db3ce2f9)
(br 152
(k 8 5 11 0x659e627e06cf176db22653a7627e06b710f6d98630dee33d17126c311e6784adb67161b2d46206c31de4d879b2d0338b3d4e690a7898758a779a472d0953bd161bc9ca054f036791728205346aee2e770bb45c0db625a79a06cf20646d043781bd4f7981a056e33c59bdc8196622cf72ed04598b3379036dad26961a243dcbb8789f518bb207350cb80c8dde196a73f8f73aca304fa2751539fde60f70f3bc891dea316647bdc9a9debb6d89f8770a33b9961e968f311d3b8732153eeb21e89b6eaf010438fcca12d32a3c8ea24de49aed6e99)
(br 142
(br 91
(k 7 5 11 0x89102a7112991669c837aec89ac29ea02e904d80a64ef3b2ae6992327ad3227577c92344c758eb406771721e406768b7488b3cd329308d7485da249db4c20cfe260e92d9a68b798a32769f89949c8c4497f1387c7c255626786f2fd122fc379d65fa253303)
(k 8 5 11 0x8f053388812269f44a8c58843cdee9268f930ce22029930d12b30597b92521e59255d221f1f7c887c8d9e206893e5869b11b7984aac6762c445bcc51b6e3e36c418ee3cc9a996585933c1ee2e4f586f90a32ca65260b333df2711038f8c323e455190347c61a26809157689468f90de225768d23e3e64622e8fa8db62b22e1661e1d7177ca4d37511d64e50f40c9904192b6175c5d62196eb40d2311e5fa2e93678f745c26d173891241a8db628ca70a720cb2991ee8792b09b7b9c526f905199e068961c9c48d4e14ef77c92523f170a3499031fcdf3908ba4cb2f95887ba4c49be586d3))
(br 52
(br 192
(k 7 5 10 0x22c69a9c2a2a3918499471f8b8ef0b3269b4599fca0bacdeb10f3b58cb26e463acf31964dc8d4e0eb93a4c53a4b2351b3c9ba2e505011371f23e47c8fa3467d04a71714b77a4e4688f2da2d46db27e47e6a33ea230d231eedb27636e3f35b089b24ecf186f71ee6189b67a9cb2f9)
(k 8 5 12 0x3b89b34cde23d861de8f2283bc3c8b8ee27cde7f32ce4698cb0a681a6c49b4e4a136eb23ed38bba40ca997989306f3f9956245d2529f1f22f2713b3892522f397791f938f72771b0718fc9ed63724e22533136d824e7f43cf7012068d8659fe4ef761acc968f79a93530da633cc34d88196c29a6c61b4d122d33519f4138877a3c3d995621869b34c48d9e2348da2c7bcec1fed7276d849c8f6dce5866523e6792744d867165a8c34ceb13569bcd3e22446d139cc0424e897bc0c40c9ec8e4ecb6188193f75bbc28dd60de898192d91c9d9ea7))
(k 5 5 7 0xbb0cb53b3c4693d24c9d94b3fd0502b709391f5b9bd2a40889c7c2571f0df5740aecb2f9)))))
(br 146
(br 109
(br 52
(br 81
(k 8 5 11 0xb73911a4d0cf256ef2ccb6e90b6408c31237bc266a1dcea25b2b1dc9b7f9c43f50e3e4fd4783e49e8710ec34d88f47c26e768708a1ed26ff3ba841dd164d53b4388d59843c7c7cb3d3646c33e068bd7c51e5a33e2e19f2d91bbc8b8eb404ae40576405ef3547875c8c8ba4e8b07bced36c31faae9274d542453f83fce43f9147e943849779aa3c3facc40dce3f61e772772b1377ba6dfe0fe4550c3fa86a121e91a8648d399ac059665)
(k 8 5 10 0x7f7ca1c3f411e4e7f158731352dc3d1e3e489c3c8b29a4c43d860ca9ace51a04d37a4c733bdd20de479b57e11e6d3e4948bf7ca4c1dd16ef0424d4931292b9da1222c3b8de4594c27a3df28d50aec46c53e3ef738893829a3576285ef7b3688117e7724c49d7e9f758e70ca40b2c8fa6c5d8ce7b09b23e714091a77176a585b1dcf6136e91c4ce2359693878918e6f70b67b8e98b914508932867a43c5f96e0249c87a4e3e6f1ee2769b80b0cfeb3))
(br 132
(k 8 5 13 0x1945196e611465b8194fe5dbe4b27507f939de23e9b4989b1ce2075f26c81a8e91d863e7b5b8b726d46510bf2296e23e571853640e7a1273d1468fa6cb21845998a042dcb2ae8cfb88ef10f49d2620d96cf03bd0eba1dcbb49c7d02e90329bc3d98423c679fd467513dbc8ebb0a341eeb33f9d6857ca8452d472fc752262b738b7136a381895a1f3516651d0d263e487a4c7c891add0a28d27570814a56e26a93d3d47036794326c8d0ea4ad265352781a8dee14449c7ca35662343ba7d462b0f73fd6651a4e3e71)
(k 8 5 13 0x930bf5d8fe990ee5f9fa40c4509320d027b0da40a34a61764a606e72342dd2a8137ba47e94d0fd49ca542f928628dee14645102204ea71948b89b40b650c5b5b966e2236a5a7f43949d443d261dc9bb291b3acb71fea3a18ff2dd7650493a4e3e8174889ce429f439cadc3de73270ab9bc5c6af392a9713ad0a14c40d71a18bcc28d07f9f8a3949297e85333c14d26bf939d495875acc3dadcde227477ea540b74dcfe065849c8bf9fc0d9e28dee16f69051b9e4f618f9c5f31d136ab8f74a85f917136cb67893a4e3e8174955186711651c52ae921e26e3e29623f4b2cf0fa79dc87afc9b74a065245c4196f4f2fd3331)))
(br 124
(br 80
(k 7 5 9 0x41c84a0e8b08ba5946b316681946bb25249e2649c7e9ddd64a45dc76569323a1de7b5185d9b450e3aa381837bbc28cd212639ec2478ec9dd6cf12b26c41a9cda5844fe0f297e87126c8b13995936cf246ef51b0c32909474ee23b2740d9e40cb0a127b126585093daee3e113a6aec3b8eb4285d885759deaf1d04d38c251ab7)
(k 8 5 14 0x49c4d1f14b8989391891c4e3e34dee9f22628e0e297237bb0c51b3c33ec2256d31d6cf08581b0ca630d3624cbf1fa3da7c8189b7bb0d6629cc3093958ee33c9f5f9d4939274989dbded34d5188989b81ca42066996ceb3b9368d5bc744d881a6c94cad8644c2fd262fc9b36c0d6e186f724e4acc37b9fd6624ce72871317e7b99e4d49ba58e7a1c0c67a274d51873da481b3dd7091270932cb4d03379611a647d666f7e8bf0713b9ec2ec91a6c1ee93599fc52b1089a467f5991325b2b1de615184b68eef75a7c28cbf898bf253237585191f22c810e32d3dd2c9e8eb17e5b49838ca43dc7d475781ade1226d2b49c186763dce728b4c16727958819bc9f2dc1fa4da624d032dd377b049ac5a62dc44d62d32eec35717651c815bbac4d89f28bf426ec20da49d3b17e73d0d470313e27cead3b29c63a95))
(br 132
(br 129
(k 8 5 12 0x618ef67a9c48e3e2469b4aac49e85092b3d27a7b498204e24aca4498b191c7d36b7026adc49b9dd207b5bb9d4e09f27d4d3d2545564eb78f8498e2c37b89b09bbfc73cf5d2b119e1a47161a9c388672c2713d93d6180e25149ca4afa471f4dadeae6d0bb468719a9352856b0e24f8efa58713beae48d3717ca56e284814acc0cd59eeb12950895ca51f7f8e72550247ca1468c34d8499dc26deec30f79a89cc9d23b0b3ce213f3d0753b9421d4389452b29286a58772feae1d4e62fd274f89b91c7d6ea3)
(k 7 5 10 0xbb2461fdfe26cb6cb12339dd64f59630c48d9eeb1d6e7388c30b1899d69324f2d24ecb95a7c4b5fe4f52d619ce44ce730e4e23f1b236286528fd0c94b0d6e3fc93b2c94b0e5630c50dd6e79aacc0874aa04ff5898609e9ed46e713d4a8a31ddce810c31ce8b8788d2854628576b789851b2c26aa165b3c22d42c3958969431326a40b3dd6ef))
(br 52
(br 97
(k 7 5 10 0x27eae45eab3b9a828e767bcd4e23dd3b0a381a2c29cf787acc8792365bbd4240c5dc5c26c8d509b663392762d243d97237785990ca793e1fc81c3d67353893b1fb2b0f69b0cb51a2c1bd1345bbc1ec8b27acd4329)
(k 8 5 13 0xcb17ed30d33d87f2cacc7f89b1699dc7da607f699469fca646ef0d326e2e1464ed3f4dbfc65c3d660bf36a4c24cdad3040a8c3d9b4a64ec8f194de9b8191722e8127627e066f246277033787f3b8599fe4e1fe9394d478177ba469a024e5763a50234c898959bc8fcd5a6a7272389018ba8d3e2ec5d94344d4ed3252899fe26aa1b4c3dc4ceea3778e90bb14e8124dd33d0775197e53935388bb0e69350ca6062535d5841bda7070a33ae4ebf20622dd223493b483bd16d31de670ca5fc9d4627ae927b131421c465a34ef1d87d7c7488b32875a0475cd4e25b08d9e8a1a6aa12869a9c6532b59b9c17e38a8e4e284bb14273923091a7e5a50a8dd6e98b8cb08151bac9689b3ad97237786d21e519c44adde3bc8138ca606cf))
(k 8 5 13 0x7ec0cb313e32c73996ef2ccda99089adce71fe73cad6608d80acc8f89373b4e2e284598b34b9135d89fc8c4d89b3f89b939bda6b1246cf2ddde4f491902498bb24cde24c255266f36d5c4a4bb3794ee727a9193d2ba9ed5cda2fc8d136817eade06e91269d9ce1cecf8b8d327c479bc34c6f58adca10b169861c9d46f70e25bb3e06146229dc1dc8ab30a35b8da40861a0765599c6524c844d6f3b39c27da67f817e9f93bad9e1a6bb1fa9391ab373cac9d8d3808e73ad9e16226c4da8c9516f3fa0b4e3f1774c7440c81a5444c5fc0e3e8174826e3eef17e468552fd0303103474e21de71408e6524d53232d03151918bf81ca49687584da8d968177ba59e0ea40c59a073538ca47791783a658731)))))
(br 128
(br 139
(k 8 5 14 0xaea35132731b21e89b0c2de364c61e4c5352633951b6c5558658834996b216f558e8e936cb14a846aec1a4895db0c8eac447562224b1162bf11a589dd777b3685bb6c2256e2dc46acdb6618b34ac6d271352729a9a51d588992244590b135bb4cfe30c1375561cc498a54329865885d996620d2db0a1348b0aeccac3accd61e22ae9046ba6b22dcd324d33311a611ae96dc742689f36cca3fe465662a36e3a27c7fb6cd321e3f8c34f9396d9966a6951cec4484eda67f9f91d589154745b91d51ba5b71f00a323d166534d666a0ef1d49e262cc4c9431949923a8946aec27335349438ea8db608fd65473b0a313f3b3bc753916650c3f94659accd5a6e7)
(br 109
(k 8 5 11 0x11f5b91a252b744c744397622b3712d32c7c3fe871b519a4234e716f3f8f83a91a23686a30f6b78d8236623bc8fcd4d2a387d3c1966a2cc5466a224a3aec7c0cb5d51c8dde224fe43c87acc2fc91ded763fe04aa06591a3f3521e147578fadc5d92d51a261261a5473587dae62990898e85189cbbd42f7918ff8993513d9ac8c2aeef4d4d213d9a9a64759089a3491bbcda0a19183f9a451d553d94d5e6b3187844a842770f599fc53c99ac889252969fee34308950ade36c3)
(k 8 5 11 0x19629c5fca428cca9979c7c3ce7a3accb53c8c23d4634c4594e16c2ca6546f38f81ad6eeb28c28de73d0cb34de632dd6a791d3c4790720e3de761fea36599646c309f1325ba9e46112958f91f29c1eef328e3e99b59272467f0d24c929988948939c6ab3bcac3d86234738f346e3a46c8dc75d6b722622c7f97cebb5a644c844a656ea79facc5992d43d3213e4b53253c7da648c4a63e28d29919a56243c4b496a6646eb5b94322498a6a262accd49ac9e770f12759849cb33f8269b546699692922423cb9ce4b265509710a5accff0f14f0d727ad9151279aa724f994fea365c8d86ef)))
(br 116
(br 109
(br 139
(k 7 5 10 0x13b46c9b93b98c3c4aa5ab708d95834a3c959b92b11a8f43e7623a8973846a3d26a308f24c2d964268aebbcca48d366912a9bade5a14628e6f6526e2caa3a1c7413934bbd463bc959bcb542cf11340d6e12b8930a4d9a5410ee4dc741372db5bfc988b71fe8d26c0d471f)
(k 8 5 13 0x8107f40bac7ec3c939d62561e93102bb103878f321f038fadc0ff1f2ec0e3378d94b2864f53781d7c19dde194e25b8fa8cd23cd1323628e2a2563f438e9131e687a271d1432d90f0ca194e25b34841c9c65c6c475970f67a8c25441a05fabb10321e254b71d5b850cb71d26e1c49b659a5471fa09271971b2e2a989b75c3c969fe11a3f4b6a38db3c5b88d11c348cb93b9d460fecb0875ba548b1fa7a2c899137791b19677c9c938cb48d033125a32e1e13d87a8e4e4f52d77cad9e12d4f92344d6e7f040cf54377a4650e3649c2542db2ceaef95a8e2a50c87aec4c6460da95818a189adc9592ba0849d5e621de69077a84ca1dea134d745da565a102ef0b232d1b54dce9f9ea8e3f09))
(br 139
(k 8 5 12 0x4dc87acc51a56d30933b94b4eca769c7c5961e4c52d69850c744a8a384a8228e5bea2a398c0c2249f9de260da254ff131618ea2e9623a959db4e3eb72465b9264691d878849954623ad312d6989320e066d12d8d9131eda67f032a0cf623c4ae5aaac2424c9b1d2da8c8189bcee3a4de5a4752a1df3741d06eba389b04a9fe829689f8eb4c96a3a3bd36a38fac48e87fa2cd23fc8d23a9550893a72817384aadd3726ea114e3be562dc5bbbd2bae8a112b24c773ad64b14acb5d6cf)
(k 8 5 12 0x40bcc759fe878fd43e2ab706d3ad6273889d1c45a27155bc245ba9c3f93e4b51b1cf0f21e73cdd663fc5d8fd1268d59b9c32c5f8974f938a34ab3d161bc43d36612ba574d249d96b333c7985894632e7af393a7e132b0a794849e8329468836980fd51d04d28b256bb2264f5faa77389b92b1f26e690939e875acd1a4dc256209b2566287c7c12b292971309551c7e628b1168f8e71ce47e82599e88b05f9e9bd02a714e29d462632349e8e26c44c9b9688b27e7a6d14b4c439d07124fa8e3f095bc0c4691f5b89f14628e3ecf348d34ac5196f0fa791f14648e9e23e28e46599e91f27b0340adc96b3d4e205032cc4e6269f2260f7279c84d9666f10373a067ab11022057675b3c11651cf706758e722a28e3e8d89ade12ef)))
(br 152
(br 74
(k 8 5 12 0x8b09f9590f2dd362dc81b3e2e8111f5b84fb6c428776d887b6cde0eebb8b85fa8c9ec3e06b7a081b681adc9a6f16622681add165d103538cb43885227035bd0c67a5e47ed317708db1b681adc27c97658d30de6713eeb81a9c5d9078f82dce6071740a2432cfe1267f4b64e2ec3d8a30ca4c9f071519d443d474124647dde49c1fd46752730f9ea05b63cc8fb6c47c712dc0c2c9d444dde285b613f5713e379e755818eb2922e135abca6061df578f8f324c89c7c518b7039ea056f09)
(br 80
(k 8 5 12 0x5bd27818acc3d170e2b3618a1c5c84c7c45d1f1b88bb3e73372124263ecb6d9a44267a4251224e7f2264f5971f27a89ca48fc5d2656411a8984ca56e2b21df1345c6d92cd2bb12b3f61e26f0f44db6555df291b61234ddf5def711209b81c5c29e1f3d09b87ca4d385619b465a2e454f71964dcf58621edb16ea716629edb1de50db6a39189daceb31d4890db41eaa1366d219a61ec39486922e7b90336cc313751bce5224cf32ae3bd468b86dcae1ec334d561335)
(br 64
(k 8 5 12 0x50d66db0a36da2c0ef9cb6d771705bacc8991543cdedba0829b0f555b65baee2e7720e5d889aecd3539355b8a32ddb619e2de26bb1e65bacc5d96e79b6cce2dc838518b6f39a90995a7c5b9e6db5f91334d078bc7c70842652eb4f87fb8489853cf4cf75a7e562ec28e12cf7790f1ee25e4e3be1f0903de865b22a8db6cb06f33c3dadeeaa68e1176db14623576b70a3a0b3e86176db2dcb2b3dd62b7755362e1a643d4e17eb789867baca3a982fe3f570b75f8a775c4d3f791239c8eb1ae13659e89924e5bc24708a36d8a329d9e5b99c33d765189b5bafc9cc5eab03)
(br 154
(k 8 5 12 0x2fceb21e5bbbc779298786d86dd56a329a78713bd150a1bbd764dd670f16685618778eebb8bcec43e4643ccf48d7645c53adda65047e93f5b89fa657eb3798518a38796e990b7a097ef36dc7c758698b8fd4ae3e7b8ef1b69719e5ba9c2aa6d87b0e5245ca69371299b9bd6f5584c0c4f9298491f4c85b252b3618a79036194f4b2a31f252678a36dc3c1164a5865b348c328d0f19eeb188f67a1468308733c7c418a0b6d3236c83acc3687f175666761c3eaacb)
(k 8 5 12 0x196db20647de632db69f14e6986d96d96c31fa23efd1fe9f958d32a6fd818f76191f23f1717675c0d6e45c7ec4ccb0b73fc7db6990a3598db5d8ef2cc9e913aab6caa9ee4561869d54235b62356e778b9550b76dc248ec5c5b917136dbaabfe3e234c31d69f186ef0c3aa8678f84cc24c359b6d9623446bfc6f1965186f53c0c1971f425fe9f11f11f7fdad322ee2ee122e2348ba6606949037b8bb23a23c6787c0cdec302edde8bc4cf38f82fc6fb59371f28644ed6758c346ca437aee06b7147519ee11aa3c5c23c8b89b0d761465fa6444d32f38f822c7c61932b365b6f0a6d)))))
(br 158
(br 80
(k 8 5 11 0x23433c89b6cfe3e465a26db11f7cb3cca6910633cdb658b333e0f4f16ea70753f8bb23eb3468879d624f3729de72b1261468b47d1b036785189b28cbfab94f03075236062148d7cc4d6e21f270fe950cf7ba1ecb07b28d6e146b73a893418930fe9565c7c498ea1d44adf2559387b1ce755b8f946c4db7091296793f1599acdd763f54e1ec2fa4c2256e8f898fd19ea321e7ec4d163dcfd0da7b8892e8a71164d92b939b446e133534c3d661970f16e2dc49c3c4251a7ea3d77136d8fd17c19ea34dcdca7107071067e88710a7b5bc4df2c3)
(br 68
(br 132
(k 8 5 12 0xe78facc2349fa1ec35984b5c31319696bcc46bad3f2b11a2ed9e618e12ec3490626a9f46a8cbe226e13ad1703087898876590344d3e147031965d90345c7d9e102991160459ecb68159c4c458a393c0dce1b427cda6f2ae9389f50e533561bbc14727778ef28d9613ecb0daefb3850e3ea3458ef26a4a5decb47c8faec186cb95a8e1edb0a36d8a726ea381822e3f030e627c7345b6c40a36261d68121e7595c8f91f879bddeb7)
(k 8 5 12 0x46cfe8b41c819d636c5c66acb51c9cfd25e4bd863aee2ef07f1b640cdb61c9e260dac3146671b624e7f618b32aedb4bc4ddf390b716e46b0db630c46ade06132f32d66796f030a31e76945b6e3e53473cfc658eb28e8223e6f33d4e29d87270c3ab9570c339cfea7a1ca6571d113598a74a85da091f1962663f136d8a723e939b4176a78fa4628e4f51778c314e81102938539ecfd8f8c39199c73a261b45068ea9e4e3f438194b16f1f12b69a041a71f65cd4599bc47e5617e26a7077b9ccb36b0c739461ce6f0de27e99738e75bc7d6649c9dc8c4594f1f778ef44ccb176458bb2dc7db74314639d0727f132569193f5bc7d6629c29d025bc4c598c39d9972377861bbd1316644e831f6d99ed2e1))
(k 8 5 13 0x19e34c5b9470340a9c4f9030feb3185c204d6796e5947411f89adc16f1f89d84a2e14582de064adce47ccf4d96440d371d1661a72b2af1373840bf467a8e06e153be43f86d43c77bac429bc75881778de7b19640d762046f59b9c4dbcd623dcbf051be62612d95be5e632e6a7f23644d03658e70526151b848985f0f7132072b5190365894a052f75bbd3e2c432d670f21e79a6c899e64d5ce197133ac759bd627f19655ca30b336c7e063e445acc95a8e26e14988f939878da46d3e3dc9cc3cf6512868da0447d0f2891f409bc8faec938cb1de5b958510ef4f8763ea36d846cde16d46db1264d85fd5cda55cb5afd47030a3a18b3879d628d5781bbc36e1e1ed46758a37783da9e0622c1d5d703208b33ac3fb6c438ba8b5fc4d6f09)))
(k 8 5 13 0x11d2244d91f5b86d0ef95cd4871361dc9b95a4c9a8bb3ac51d3d2ab79484dadc5ba6adb44c24618db8e83de6b59849d46189bb3cb323e4e5964a626db3f93923e1164250f292529ccad46cf10e21c848872b43d16c37787f13647c8192b8bce5de7b27232c65c7c32db610f21b6e567f07759956121d73723f5919f398ba4c7b9374d845d9e8b77883a6e9b0e64d851c3d16ef94b0cda4248fc5c7795b45c8bc7d26db07fa0f1b0a728ce2196abdddde32e0f0f949077bb0e6a69))))))))
(br 122
(br 112
(br 81
(br 65
(k 7 5 10 0x4d47d19e50e5e8ba6a8109a45dce5d10f7789f246f714e27eae1024da59eecf81881cce2e39073819ce3d82ee665d2666d1de539338ba050e10c8bcd53e8907ba046a21d0d4d4ba3e867c0c476470d0d621a049a99)
(k 8 5 13 0x13516e499c44382ce1b353eac44d92b4c62a2064d5de8bb0c8acbe6648d0f7ba0409f99a2ce229c8b06192733459333dd3e719a87b893999847389b67a2cda26c3bc1de67174d9c5023908b5387f9b51e19ecb11e9f21e8686739c868ff77cbe668b38818640e36671746c4cd1697843cce372d23629c93246a7a1e670d3e84f9168f2cc7791d23b334587bc6d3e71033e77038e9f6726911777843e8335458cf3d8ff2668b9868ccd491c1cef05d9a9dd0e2661bbbc3f61e6593377a1c8693b21f2f8c898a6b0f9187b1fb038bb3d0245cff2062332f999ef354fa2446dfe46d1907fa7e663fdef355984fcbc8cbec61a5f07959332469787d44c1e1ad3))
(br 123
(k 8 5 12 0x4d89b2dc0c950a4c65f69f2468a89b8192a454d312f8cbed3ea709b3689327c1b6071d7d91f4748eccda646c3f9df152a626d1bb490f9f86d81c7586a90ea44847a64c347d19186266b71d1192331dabdecda43c30cda87cd5de2767fc6d1d0c33fd2398a3a53c9189b20e36c39ac3d52bb23622481ab9194ad1b3f9191199a9b47f853bfcfe33b391912b8ca4c0b7338ea36c3187150a78ca2a12e998dbfcbeb3)
(br 88
(k 8 5 14 0x11b11b8cbec5986f2067fa1d766191d256476066f7d861c6c7da067d0b77d8bb21cfa4112f51d2386d24d230c1074786bec107477d8e633570c3919197d891c1c24c9983b2c41d2632c83cf646fb9389909516ea99189f13e83a3bec7f93f8bacc73966c38d9fc3fe2e12e77123a08beb38691d103b0cd4b2833accef1fec30d4c94913e618c324e8b98707a8881d5e93352067f90345ec240eb20ff2322f2b22effa4cb41d58691a2e25f3dacc541bc3ea06fbb0c7552292286572dc0c0fe8dced364d443a36611f57649c347d87d9fd969f24e338be3f8fa26b3b81ace3333266197331438cc0e6a25c8b8cb236bb9996e49c644989365a661a4a861865ccc2ecde348c32ecfa3db0933a4cd48b987150951762ecde2ed867d26661a2f69b0c75530f)
(br 74
(k 6 5 9 0x27c8199669a048bacc11745c6d6621e175fa6f81853c7d4369adc1170323b1b5991d23f5769845b4cea29c145171d2068a8ff22ae799b4d0e1b4475662151640e2e7d94526a9)
(br 67
(k 8 5 14 0xcb34c4c8accd67b031962069b8b8cb206d33ea0419f0f3f60669a2c8d81961e8b1364087ea9d16266b31f0c322cda46dfb3d81845c0da6b722e8e8a727eb22a69b1364fd666627d1b5251d267239e8fd1318d92312b73c6e7b1510f41841c6c9b1064dc8c1071b2bcd47ea064d49ad0e1f4b14986cbc6a09741a7e73c6c8dcbd1d20641ceb239eccd8623b0345425e5f8383ea2a5f7fccda6a90ae3787d13532b2d321f448e92892464d596999e88d95c4ce72525133d434ee0df03196ff07d8b932fd069a494f0f4588f88399c5d1b061cb4fa4c51d48e7b030e73e845666fd46e96ff1531271714399cd58629e4648ca1ccd0622a7dacc3d52bb)
(k 7 5 11 0x49e3a919fa1872377c349c89f23b399993b47dfb0322a9189591f419969f246c39a845a3f3512b8aa3f3b11f1fe77235987dc9c8fa46d35bc1c3d9ce1deb31fa5990769a6491bed6e3ec8ea6acb2dc3f67620f3305f9dbf532b34fc6c1873310f4cbecef408fb0fb45ccd3e21ec3040a25fad35b820d3f3307d917334fb2c3fe66d311583899c1da60a7339173387b0d5230c45b4c204ef61a6cbb2f))))))
(br 88
(br 139
(br 97
(k 7 5 10 0x177351234550ea910e266ef51a041d5768f07f8c88ca4a9a9fd5221c7f10e1949fbecfea902ccfcd2812da6c19e661252da4c7b8782e8d477887cfe4a653facc77a362a42f9371b9987da049b24aef09accc8dda4fb2d92f52c32a6ccea9879431529b3ec4dccc59c6cfe83)
(k 8 5 12 0x5b96cfb21e2873381a6c28f3f2762473f8dccc20335aa91b8ec3cb648ca8a8733074c94ca3a4de0ae5b3bc6cfeb31f65981ed671b878a90531cd1e2550f1b99aec4965a3a4b2c644ec59d0e4a80919495de59ae9010ef5da02990b3a1c666a47c9296623f37495029b24a4d636ef2da8c8a8653f9251dea34ad6641cb320f1f7592525735115b28839dc87cae6aa914622b594d506ef5db9c1070f7d8b7024eb786d2536810e641a7c204fb398ef21e9b41cbdd62668f20c20e1e50e667716e955d90d12f7591e9f043e12465d2eb41a0546cf))
(br 127
(br 154
(k 8 5 14 0x4667f252760c3bda7ebb27ca0a4ab3918494c354c747796633d8624abb5fc66075718646432e874b7b9fc40cef8f8ef4c8c313e49606578c83be3e69067bbd8692c64b6a310348c80d0e9e136a9202b3619192068f1cf2b0f7a48a933d864cb2ca88a91ef4991a56bb92c3c978b39192587859c04ef1662ce4a87d24d21665dbbd3224a9b1079d93f4cacc19532c30b38f847e0d499289b83aed53331461665daa42ce8f1928e32c4d9de7d3482d96747081a1d36f72c85d93e598a38189daae874dbdefb499285d8bb3eaa49913e77859c95ee56c953beb259166778bb4d92b3bca32465be769bbea5b49998a90b34ba65871b)
(k 8 5 12 0xbb3ec32d32133a4c55f6731f693136c312591892aa66612d54a327d0a9b2c9676474928a98ec3d321259fa5b2322a4fcb2aa6660a38aa676592cee92b3099a563e266a926e361fc59c3e4a146599529928e59b0e3232cb324a4ba36a91d22369713f511763e9f65b54ccc658cb12a8f92861895a0cce8612a8f1335b8d9fca38ecac878ea09b998cfbec3e9243d4923eb7a0892a6c21cb61331f5ba8e5a32c4aadc1be660fa4a99659acaa63a4dc9bb0c9da3b2505b5487767c3c9b937b2843a6cb6a38cc0c30d52147230bb67861977593acce9228cb326497b0c97d96320feb32ecc31039ba771912f5191b3f91b2365799d264aef))
(br 115
(k 8 5 13 0x12d0bb3ec5420dd66586730e762648ac3e477d0c38d891896c38ad9493854c3e4616e30d531516f25153199d848d2583883c54acc661f3ba4acc99849b2cfe29ea910297933a4c643fd061f2b1865186f186815242664b23879430a38dc2448e022566f52499a061f1911b5198643ccf91c56b2ef27e152bb166eb14628c9e7d8f8eb1264f9fc378eb599a459819677333e93b61aa60e1032715b4f85d9d6a9438eb67c8c4f875aa4619fc1fca94accd0f1b848bb10607d9da0d761a40b34965a467d21d461fc8c8de8f119aca0c4cd0e41a0586ef0936589306f1fa0d764047f23648d1b4393d9da0d86a92323e8464a9aca0d279dace1f35)
(k 8 5 13 0x13f92c0c8690f9d89996f0f4cacc1d4965861a13c8dc348acfcfe4ec9bcadf653ca894fabcce064949b0cb2324d4293f3aa0c0cb9183a96e7f3d0bb9aa7e9d8def727a2a7d87aa487820ccb7dd1e6626a418839dc66064352a132eb1251968f8cc0c23e32fb4f84d96efb43c658675d8abaec4191ecb2d96f0303fb2c9f8de41baeca32ceb464165367d9a8519f48381a0441ceb86837c34fe5b957197070975dc3d039a90f292eb1254dcadd2951d6206cb21aeb9387d87f47dd6831968f8ca7c495360ea8f19651c9606307334f499899b3cd42dd472f86bbe46cf))))
(br 142
(br 97
(k 8 5 12 0x40c23d47351035196451a6a28cb29f05b878fd052e7f3d2dc3d4243c2d8b3233e88b3ec7d853d4e1e71087d64627d3587f4cc5dbfc4992e236bba9838d5450871aad2c91a3643aec9f0f0a136c0c286e2106bb2d33bab971296d34ee5e2069765cfdeea91665487f02c9b6068f087549f5a6112870818cb9f9f5522370f59bdd2e27c4fd0f7bacc32d338790e4353f21b3307d5d9252e2accbe7f0f7baa50699081aa66216f9ca1d1210e13662a98a87390f5489cc3c87aa5964348a8997faa65e6b081cf5121968953a1c24e068b9177f8894f8ff69a8e662722250e0cb99c65330d0ce34cdb032064f90d69a8c54e3232d0f4cacc1d4e24fc20cd699268972be71ac881b2c43e5e65d4c26662fb8caa5ee81)
(br 103
(k 8 5 12 0x1257dafca31062fdd61ee5faee6a147354588b146a72fcdb03038c0d469f1464f845a4ab70459975947a8e06591fe15451eb26d2b29512b0f8bba450c51baeb249cfd748a31467dc5d3e48c22dd22fdf6b717ea3868a317e51c9c22d7e5190ab71d651845a7c29ca32fe666d7e847a2c459b4388c56f59819a47585dafc7ea8c1bd6f0d4583f506a34f82768f5f94e4f8cb29c4fa8c8f1914e0553e9b57e11213f592ca0d46fd14e49492a4c8f5fade0699)
(k 8 5 13 0x69a2c8d85fc94a70952da063f03236116bb11669cfd5256d6715229eb31f819d4b38a33495952c9a85b5199e3e2edf617ea5aa42842da8d4e2ec59808bb54d663717092c0d015fa6445834d0e8b4982a9f44091f43d173b598ac9a45663e8dbf446d3343bfd3e48cd31232b2fd7589569a9c1faeb1a6e91a6b75388da1c6990e810e22556e25526754587d2025dafd32a912a154fa4f90117e8b1d29f9d88f84fc7e02bf4cace7e166e91518fa4c97a641d3335984a984995dbfe56286994544564eb314e5989f205462cc564c24aa9e66eb232255521122fc938c9b4a94caee2ee7)))
(br 76
(k 8 5 13 0x49c5394686adc3f60e2cd0f95b9c28c5bc3d6612532a8c495fb0f81bfc8fa66146cf9383fd46cf20420cba67c35fa1261fa8b818bf51b3c40cbf51c7d6f17045c0422d77334389f22c226b63f0a77e83f77ccd462365da1d0632c2abac5050e49adc659eebb0e63bcfa3bd962ed06a30731de7d14e4f9ec3bc7d3a8232eb4f9de751fa0d4628c4fa2c45aed7f176789189f8cb4c21cca34e5e4ed0346d7f1f0a34587d3bc8b5d8ef65881c7cf7116a33db3c5b8fa21e2eccc4f8d34587d1a68b99a8c5487b5991b4fbdcca176f74bb0dff35)
(k 8 5 13 0x46c7e917031258dafcd315213f190faa97b88709f389dea30a743a0e2ec30c34388984835a1c3aade1e43c4acac7eb4c1ed1baca0e20eb349bac2da7246cb1c3e32a38f883a2e32cb384859c26b29514e2a60e46d5f84cf42770775afc7fa0e16c7521d1657e128ba8c146cb197191d709af8eb1672b8ba4c848a38c8a39d891a8c525193eaa50e21ca38bb0e66e71d6818cb1970319673bad0e10e8b25e494899e8958bbad6e4ec4590975b9c39ce222eef84877b9e32753dc459d6bf0e24cc778ff33964fa4ec77c8c26e5f174487d4652b21e27dcf236587d1121f4898bd548b912fd8196d46cf)))))
(br 134
(br 112
(br 74
(br 124
(k 7 5 12 0xdb14ed31a629d37491a64d9844d9c41bda6a90db26c83b4e9251889adce216c7db4c09f69d2666a3409dc5941029aa0e9f2de665b5985ba2c9a8b1165bc944819eccde613d409354f4cab309af31133cca28b1664f627272130f6dc7c28c8f89f51bce6a1f48b2043e91640bce7a1fc6f27e4fc9fbcdf6d33b90f1024fda6f34d85193f699418f8d393d9449c8fa2e564fde627f3369cd60e93)
(br 84
(k 8 5 11 0x48e77410fb4db3c1a681cec81c3c40d06514d88d93583ced17599bc22e0623e2150328a2de61bc8b29c6d0a742ccda68706f0be5b3f9132cc899664cde73b0de2d9e71f23a1bdfa44e1f031e63ce3e1be06514591f07737d5c8f9b422cde0de8b8f88b3bccda6b72ca3683fbec3fa2c8fb4c3f6ae40c698feb18389b23f1d7988b3ee1e6f2e86d1970f08f419473fbec679a61ad3634cbe33c4dbee1e6f23a42a2ca293)
(k 8 5 12 0x39a7c7f29c4fa8c3d883c7ca349a2c2c59628d2629e3f0f1e6819021f628c8ec0cf636cf4821c51540c505671f83871204ee40c9188b81c1c409dcdeb716e26cb70b76d9de3e2cc9b28e0629c4fa8c8b0b16dc3d96190de1f6d328cee424a32d834cf65f0b77d9ac358d3539666f228a30779363e3f606263037d847e069b37adc1ecde538b73b8a32da04ce13ea334ccf0d35ba143ecde4cda6266d31a68aa8cef3b16e899b60852e8deb74581fa7b22e26b769c7e2e89)))
(br 154
(br 109
(k 8 5 11 0x32c8788b998b71770fb0c7c5d9162ee1f09133b485997683b0be42c596498bb45849b2e1e14428acc3ba1eb17c8450fe26e1f0913b1def93f8c34bacc10f470ef43ccc8aa3349671770f11fb4be465d85327d03baccaa2de3e28c4dadc4556e8f08b8190f2dcee49aee121465d8f4999faf311e5185b9dc1dcaa935dc3df27123e3f439a3cde20ca4bf5661de4520d4621c4388790655114f67718648c8a2374784c0d7689)
(br 81
(k 7 5 10 0x40cf697cb4619de5461ebb14e43cef4393e4b50f97ccc1de32d310e42461a257630c41cbe18703879de8799841d972f08289678cb30c21e32f3699f44f8b713e7ccecee4259658479c2519077cb5092da248b15)
(br 88
(k 8 5 11 0x20c2ccbb3bbe441c4fd95967c899c3ee30921e43e764ec61c3d962062ee1e831e8599865da0df36126610f65b3d092da5dcceae59cab8bb33e376da38276b6cccbb41acc7a55d0f3333301bccd3e3db0c6424cb3196229b4e620c43926cb3f8b30dea94643b926f9699331534916b20cda19e8399cee0623c0995dc0d9f5713611b8fa066f598995dccdde1529b19e47926cb27e40c32e668aa6d52c31322c26554aee1e7d)
(k 8 5 11 0x47c5b93230cd25507ca32992a9f45d8da3f4a7799610a78cc0c9191584a32cb618539df1f5b8b0a33331de5048329de71f0f629d1625b2c95a33034f9945393361877698b75da2a3e4cb18634d035394f5d954fa40c81bbc34de681879c7c84c0d16a711684aecca40c8a8fd20d15619f49991e40d12b70d32332d13e3eb2de63f4a7aaf338185bc0e1ea72ee968726647da61a73329633c4f9ae668b6584fccc25cfaf913365a2de626620c7d65b0e1e3cc7eb4d0f04c9023725afd7989b266cb879ad4e1126f4b421512d35b83b8b730ce2448c335ccc99826666cf65c3d772f))))
(br 138
(br 81
(k 6 5 7 0xe2f911ab31129f10221c58a2f3b2e9dc21e12cb0db289021dd19698d3424d225ef308b2dc248c82f9a67d79ced1245)
(br 109
(k 7 5 10 0x9f3cc2373b3f88b1bd6e55d0f5dc7c37a141bc3ea2e779d80fb1399a1f41267178fd5426c7d2ecb716e8b16e5b9989322c1673338adcff0927a619333b8b33494110651bc82ed1399899c4e831fb08c3282a6accfa093b0d04e2f9)
(k 8 5 13 0x266b114103bd56663ec65633b022cbaa92dd19999a62a454d1d972f1233f88f997231968729a8b8cb53646534fab10ee26c6b61845d1d236582de3ebb05d45b2cb72f99bbc47df229e6624cb71967ea9c53cf50e46c51e562a62e848f9ab9fc234fe51cb73b93f33133136499fe9a7d588659629715253865a5c53a2e8f331314194efd97bcc1172f16645d063e16f339d887204fa0fb612833b0b0b2d8610f414497491849d869a24c6523422d6e11669add125da0de5521269727aa396f3325a2de467f84851d6651d235daa226655d773da0c7c27d1648cfd28f3361cec30c8720459a4e9a7d2c224e82717cc4c26e98aa4418fab19d883106b124648d631f24d764bc3e92397aa59630c1dd6e499962343eb2d86a91265394d61be6270f)))
(br 66
(k 8 5 14 0x5bbec7d1862a47da7d0627cc3658ef46c4c952cb3e9fc52c3cd165bc6e5e1169f112a7899b644c371bc7d0fab110ea714eb713e5bb6eae06f4f9963eac48b91d5381c53ecb16ed3aac4c4f86f5bb6cfe48c65ac424d97131412c56edb87c7c61a3621e1e10947b2c1fd3e8303496d52619f5621fc84d047d10f918a4a24459c606b76db3c6189392643b0c44a7ca68898ed1e2625a175968b0d330d3613e898edae5e12f34902c328e458ca875389327c4b9dd621948706f618d622c458d6d389a243bc6b21e40b0e5e9b5b87d09f0c3269bd12b76d837936c310f61a9c34a5a1a53641c4d94f0f619a6b7196458775ba1c13b7d87fb5d1d3e1074fbec9fb2cb73bac40d66f0d29b5bb6ecb33)
(k 8 5 14 0x999e613395a6d867f08989b97ccd8621c43d972f5da2c2c5e649c44ebf3361acc2c52f5d9e645c79c7c599533b34897112fd21e066f0772c48384b666b12da7df616d0325a1f606a9618b10fe7713e4be661867f588baa96589993245ccb4fc4c4cd2e45c32d868b94b0e6333b3fac5663f4979bc0de59a0c1bd067799ac484a1d7627c53bcc8f8c31debb2ecbc32c696194d4fc4c3cc79c654e8745d1c9684668f2d13644d171f799270f630d193fac45063f139d89db0c5da3e87c4c2968b8fb4e5e13e6b1194f8ee44d667f21c3be7630c4b512713bc5391f779ae5e29d0e5054d25a34e3f2f89a2e66b720643c1164b2e90e4fccc16e8b2e92fb4cf63e2769722c20733a0bf4819968f93347d630f4c93345e12db)))))
(br 124
(br 74
(br 73
(k 8 5 11 0x2cc2cc4537c94798bb4fd2b67bec9399e06dccd665137933266d32a467aedf7811524d9b644ceb5b9158b9331419fc8c918b70ff3f96a7b151155bcd5e7091fa698cf10f5facc495a620e9b0d37bc9676b19a9f4678fb7988f37879c24fb0fbb59e66f4d8811e67d9657e1643acde770b2bfab8389dcf627afb19e9dc949d99e4ec99b3dee79cd6561dcfb2044cdee7da7c929337ba1c27f3599bcc99c5da71d)
(br 91
(k 7 5 12 0xf637a048b99e22eb39987da6b3369a145d90f21edb3ccdf1f20e4d93d13733368f348d3313735266452c93326c4d974e222eeb36c4dc8ca5acc41cfe26e7ef31e61e6b3839bd0a2ec6f11517675a1e92813b84dbbd1324689c5c43d335da26878fc24679e61c4ee36c45bcc8b9e65b22679afe3f1d)
(k 8 5 12 0x699f60eb30fa1f4b69b1a62566741d662930947537171498b87d1fcbb0fad31d69b289ec7588ea6d764b43bafc3090b1d69a1c2047da5da64747d4dbcc7e90a45c5190e9792d8bbbc48c91a1dd679cd6121fcbf06f1edd61fd6621cf34ec53cf5a6850c240830b4d62778ea7c3e83eacd0a26c2d83fc94fab31dea38f89b17e4d9f43bcb642a043f90a2aa7c5d93e09b589be3a28c3f90f4dac4fa3f9d82cab126a6c96bf5e643b6c20c204c31f5d87989b758b13bcd4fa1c45487320eae8509b1ddd63ad7628e8e2672b6dc7e3acf)))
(br 62
(br 154
(k 8 5 12 0x126879de3bd332310e09b99a4ca7893d25033b7b843c8c59cedded324634d2626687a4e9aeb0a25f88326c8558946cf22a9191911f3d0959fd26b109b2da8e762c43f5472d1633b778cf2933d0d349ac60e33c779612a67f3b7bb0c3ac8554835afc853f9619e82fe3e8129c43933408bf49a8d9e264959a52d61bcc4c83fda421e8221ed2592468fd84d24190f0d2710f63f50eef2d8690a247d0f9d8bf47de6931de7eac2995987f3dcef1de590b088f96692f7186456930f3f8a32928577dac297337b832a0e1e24d361467777a3d62db)
(k 8 5 11 0x28c839468710e28e76f706599a9a0b68121d46db1865387797e4517ea6a0546cf12b8991326c51cedee1a4a6a045f9de7ea64535321029b3f676a36d8eb29c7b89dbddb647dd6a367e44498777787ba4da626cd31371f2163a1474714b9db6c7b8db9986f36d668513669a4e9ab12961665a34d3ba4917292ef292d35882ccdf3b14e1fc9b518549bc819eb3c598d3518b328e8e2cd0ab109b1bd6249c59947331373b408b142b6c8c97e698811a5663ec17f271dcb27f1463bb4c8558a4e9b15))
(br 56
(k 8 5 13 0x13b928fbb2b6c6d9394994427667b0e6a5d19e266c347889adc12b6e7230c67b6c679ef4d2a87991ea308f9d9e6db14614db71f08f6d8a779bde6a5841dd6e599562a1b661cec29cb78a8655186f29cc37b88f11f32a347b9673b6d9447ba7e27f350ab518abcc619276d84799546cfb69a433ca77991722acf5d8a4d34289e65bc56260a226d26c3176cf12b4f89b2cd26f37b847d3e6522e7991708199b3e3e5b1e65b9dc935191521f1f28c8f13614eae26d2617487a264556e8521e5da4c7f4d028e6ab395899adc9a89bcc999338f91e23d464542aa4d1f5db3db7090b3ab89b1d65d9759e3cc59bdc79cae663dd8636cb31b6811661766f408cf2dd371f0a65ba2e36d9e3dd171b68bce50218659a6ca25592814cd71314e44d66595e6678d34ed86f72ae7b90f26e7679837d5c9b5bb6d0b1d)
(br 50
(br 52
(k 8 5 13 0xd30f79aacc8f9663b0d383897bcd4e3bc7f598cf0ff6b24633e0e8f51cb4848b719e7f1135ba8e4abf26a29c9aacc929819ac7ed24cea2eb08bbacf31d63ad0e5c5b64dcce5a3cc459e69b8f85bb4c3ecf3978f33ad0f2d08b7993544dd71f538b70a75b9fc53a1c34d3e8f0db27cfe26d0e2dc43a6e671f13e4384db6cff3b519643ed6e21c43b4d4e133135984ce4ab70a39182651b4714723099c96beb789acc598f6518bf28d9eeb113598974cd4e3dc1acfe7ea9e6af31d649437a65de5f849532b389b6e3e099a2d3e618f49998636e4aa30a34f9b624adb99828e672589ace7761)
(k 7 5 12 0x18451929331f0fb28e043b8eb1d63ad52834f843bac54bcd4e36c9926af3599272a43ce2e1e6a9107b2c968e13f151d65190e2a49ba5d96463acb5bcdb77910a1b69b3bd0e29c51bbd3e599685d93715077ccd7645dd66f028d3f15898b3495d74722a41e4a2a53f230b31dea314667cbe2a3bc54dde26e676510a8d92b6e3f09))
(k 8 5 14 0x5b89b6dc7c4c9dc4cd36698d326d4636cb714675a6e3f1d23a10f331de69a8cd222644d16959a54e451de4d8fd1dedb3b86dbf4d34993310e69a4c30d0e1771f37a6d6e551d634c51bad093b8f328cf729f1d1ef090b7849dc8e8d31a6a33dcd28f0f71872b34a9c8a21c4d9a65fa4c1fdb71f05fb3d0217e4ce765ba04ee16c9b1864ca0c8fbac1067784c3c6992595bdcbf36d26bb2acd4779a6146cf5385fa8c36c4d94677408d61236c930de9b17e4ce763bdb6772ac541ef356999e26d863dc30cefa3d344d9d63dde73584875a7c27de64dc7e3a3cc6194e1dd1e8736c15429eaf1d99b4d6e85)))))
(br 109
(br 76
(k 8 5 15 0x42444d6d3485d7e88d2662fc898f91334a12b74287d92d0477a2e1972b2632f1de84ac64a2cc599f480c4c49513918b744e5f0942d3459a022cc21eb33d87b2fed63718610345c3ceb5ba3c5988f5b839bbd2e405ee458b78783dacd476d348bb2068f14687a2eef8488b9dc809862dd1b4788b84c0e621de3bcb722a3c8f90b690fe42903478935d95441903478935dc24b247c8f87f9cc04b8a3eef16e4048da3cd36d1ee405173b875a0c47c06073125620e0709449273f48f957b0cec53e02406c30f29e8f88fb0ace5d61f6d059955260b2651deb36586f10637bbc494caa32ee3f690a33f92d778a32c50392880acc28cfe930b2cb87c24fb35)
(br 88
(br 132
(k 8 5 12 0xa6c5c49d2fa6c548b8a4a823bc41c9d47172669388f4dc8e2a45c3ce2e9b3bd2a3305fc5c939df65429174ac3c40d9e32c87b3d3653c4054f7781c995374d978cf0a39f59f278ec94479333b84cd0342d364a09b87b3c348811ac55d20f61dd37170775f8fef34aadc9292daa92524a43c5fc94827f14828b2c91a1e8b9fc478fe2467fb3a1e8b9a602246aad240c2774be93174a91b2aef705fc6e93172929b09b1a596ef0f712733c087b40ee212a9b1464d97f49289473025fd259f2520214f26ca301ab899dc44ce2e69a4c3cfb35)
(k 8 5 14 0x5f9df15a68c308aef0734d8ee45c7749893379fe6a7d16e07f47c56ca1173b93b0bf3bc5d1e4508f7790f53d253f8c329651c95159d8a31363b9bcbf8b9f66a6906591e9b0f73cd3626a9ba0a563a01fe765062e8f9a9644956e2c853ccb4eec25f91f16661cec8fa0317aa9fc8787f9d93b8ba3c2d6478ef5bcccde56e776d9a994d33909726c26d9e6f06743d9f250b377843e4a7f2668f5b8654dc5c08f99c5c2fc879fc87a3c8b255b9254dd04d21278b851d3dde40d273bcca0f6cb093938979ddde458ad34fa23e952824aadcaa92a29b179cc9e3ae9))
(k 8 5 13 0x849518b84cd37095b8798bb4c4988d33b47e2e8908f8ba5e459130b6715bc262a44ca31461466943887c8ca367ba64a08bccec2b31de45e0256d468f116266858b879a2eb322e8f9c9c447834a3e0643d66117035d899a4ab34044996e29eb759dac67a9a80899c5ccf5ba3c498959dc938b89367aece3091d6237173ac39cccee4060619480a3703519fa30c276533bc5c43d03a0cc438a07095da266a8d07f9d89dbcc17e779a95b93c5d26519172252f2024517e4cd3940d1e40c13b6794d1e5b14174afc8b2520659839a3cde44d0907dd5c81a3e021cc8b89a257e855b82fe4b3905fcee2e51c9c3dd469b1865f892afc3cdd23a50e952dadd020e30912b26d4626c3bc7d6ee9080c0ca327245c8bcecee40441b3e06bb44cd429a2643e1245dd226c3cc4db3ce3095ba151b1d)))
(br 121
(br 154
(br 76
(k 7 5 10 0x3fa8c4ba9c548a92aa0c7b97e2a96f3f0932abf4404ee29d2e1dc81cdc0eeb780acd7e2fcb70eb59cec8097e106bf7592b7ec0caa2cc5fadc4f9fd0a8908b84841afdd645c95bf422d53093b89722c4f97eeb14efd1660e76b13ec35b9faa334835a46759a422d530965994598bf155fa33d511ee20d7f3b5485faa4fe7d)
(k 8 5 14 0x32ca70cb3bcfc53a7645a244ecaa7129e10337c267a16d4655c8bc7c55e033326e55e02895fadc418373f54e1469ec7434a2c9c9170308399ced1223e8b29ca314e9dbdce214e71272d332d3b4a83889b8c9f445c247b9122fd2f3eaa475a3e2333d81996a767895ce459a144667a7b947030fe7e8a9464b64bd06cb6184ecd7334dc9b2064663ea70695387ea1cde1cc3ac8b375fa247105b47c4fe3f1d9c899cfe12955ba0430ccb40480db4d254859a7e978834fe068b848f71ef3f46424d467b8b79fc24e24bcf730d011d6809eeb323e5985b4f9faa318642481b0d019e90913ec351add128d))
(br 142
(k 8 5 13 0x97236a955c5890225755899fc4f874c8cee5447ddac26d9e4cdf6930f79887fa8dd4988c31129f3793f26e462644fbed2765549410fa619fc5fa82eb59cec7d8a78f88c932a706f53a7c7586f282eb468feb3b589f1ee3887b93d75ba51a1f4feb34997c5988faa47494f330a74fbaed68b0d38f84de37091a6fbab884cf4c30bf8cb4cfe42484cfc5fb3ca0a133d75845a24872c45489b44afc29d1616d0e5884fcdd7f6599adc74903103449d3330de3a4b64dc7d6e0cf4d8fae916f0916eb087da0aa56295)
(k 8 5 12 0x389522cdd22dd312a411649a8ebe0a3abc4d6f098a85d226a911313d40e362daa38fa24d2b702fd1f44adcba2dc5496e6b16ebf0b75fbac3dd062a57e2fd127fb2a1533412120a93ecd33b3f884a9b190cb21283b28cba6aa68e1f647cc3598a3439a56e101329a42ccb29fcbe5bc241dcd3246a9a69f50a04ad33619fcca13717749a496869a688d32c2cd1a5f32c240b342aa4425365487f59c8c811661dd196990a93a69f62a16e9ec24308e93ed052ab1)))
(br 103
(br 142
(k 7 5 13 0xc30ee831ee5f8a91f5261527d65a643b9ee1dd375f847a8d1a45023cde937b9463dca34c89b588519fc34a6ca93e881a4cbb28ce226ca32dc5b93eb10931370f658389dc3ba6dd68d74c94235962647b26d6e1d2a74f85f8937d8bf81add1617e9f17f251625fadc17f35998bf7d892afe068b26c0693ea3d6222d1acb11a2c4dec30f70828d479369354a148199640c4d9bcfb5485b9967714191a6dd295)
(br 145
(k 8 5 12 0x2245dcc441e8241d867d0cb2ecfa2ed0344a544d92610987cfd9619ca4893b29574f6630f5dcbc4a8465de3bd12452da8c4491527d460a334c95d22a465cc430d5210e771262a6630f5dcbc9890324e12a39aa3421f319a865c3c658835dcd45d8bb87a1e5e504658838487f196ef3e86d5dcd546990eb12a9b1963b9fe6a3ac19667250de20ebb0b665a3e062eca0902cb75cd55224b4d749250fb151963ea4aa909bb29d624aef65ba4d20ef3a64a46428d96ef8ad341dcefa795b618a6ccc819de9fd3f069283b94965ccceb196efb3cd43f91e1df4d1de8f5183faa4518b2d852b4796d9629a16c7fb29953669b68832dc3ec548389f9953610f3ba6e9b252a68c8a920441e67252930f3ecd612b1)
(k 7 5 11 0x5fa4b3b12501269b28cd32575ba51b411164d8a4c3d764a9630a9a492b330aa3ea657e4cc84a341f612469329351cd44cc8513337cee9a0ef9989dccceebb10ac32325490aeb9a821e779a91f32aecc323e23c8342bae1213e1cd0aeb28ec311e4d89f32a8cd2b1)))
(k 8 5 13 0x24b3b0b7554ba10f330ca8485ba265f1546d045b9494cca6a03098790f4049696711b4984ccc429364cc3be669b5b82c906935d9765e2348aa0499c1c41d15349332d0813ea4d47350a9328267393f995664784d9666584826cd3409190feb349d341de99a033b348479a69249d5223c34c8a592a703353eac41c6669d93b7b85da8c51bdca714e7b9543dd471b8188707d4cc3c438a71f532f714e264fa45659230b37b9529b26626e733b1522c42c66623d4651136878490f28d33032268784fe073395840c24a94db2e4a10387a6421d0f54ac459916b68b11c5415b6762c48ca65962642d8fa872c6060722267aa928f2589ccc7d89b658afaccbe27e4faa6762a4d34d44125e29d97192244dc9426a671126f34d533b9988c932a71f64d8710fa996588d9daa426596b387bdd0b1d))))))
(br 126
(br 124
(br 146
(br 109
(k 6 5 9 0x4dcfc26ca1b2ccc06b14eaf33b09574fe53030fa29727738a4cccbf14999a6dff150d2234ffa387507d43a4c4fcee2a4ec4bd674bd241f53b4752e28423d867dafd866713)
(br 137
(k 6 5 11 0x3da3a9523e3ad0ea11420873ea0422c873e9274b2d9412dda624d064744cdff7b23b0c14e692060d2939da933313b14b9dc7526a4c7ce24752a9f)
(k 8 5 12 0x254bf24e999338ea7c83953132b31075fa4e9621c950a1839a47fc7666bb23205f459f60e4545dc5c2ee561f667074393b2665b0da3bd1724f0734a8493841cfb3d99b9c45c409f5df4b51b0c4bcde0b5d3dce6f8a9292671d26627e77157f89486fb1cac4392a1cf613494f30cfb338384aa3b4b049b9e972911a2dc7fa8cd21f52b158bb4c14997ccc4997ecf9395347c5d8a4952a15bd2c2dd421434b8e8faa308114ecf3e828d1e3a958bbac4d4a713559a32c33e82c30734a849a935539f430cfa186a15bd2d0e19e1dd6e450a7679f412b99d2ec31d4a893266ff23e34a7c2329f8e92a16d39b3cfa812661f4a19392713549e7b3373867c5e96c35191f09ac7d76cf0fa7f8714988ea3e714f9ac1a4bb67a5d7f03)))
(k 8 5 12 0x1030de818b85ae8269c1dc3754b45d8539f45b94ee1818cf36c4ae662b3335b92b539b6e187cd434cdb37ada1a66dcd4fb1516e24d4f14629d9e8102cc0d9e33cdb878cf146db8a9d4fa266a7102838b7102a7799490f34d8a4945173309b40a9e071f16e458eb1370cf41752a968b79a88b97f2b2344391a44cd2b703ecad460ea2ecae26c38a88391f14f619a849c7c53bcc79a26b71e621c8b89b0e2a690c38a844d8715349f67aa127a328f317ee7059a85865524e21d8628d2624c30eb33d3a9f62b19))
(br 112
(k 8 5 12 0x5d8193e4cc2de2621c9f959b6a98a894c0c2a63f2f0a196c8aa3094c3e9e21e8db3d15a0b6e6a2265d1a64cd965260632c65b6e37350b797c567a89166134fb1ce23e9b819bc3dc5d6e0b3256679ad24338675b9bc40e3e32e1e8ea9c8ebec34c69a1e6b174085996f5728621e2cc878bdd6520cb87a9c29d9e43d0f4309f2d85bb4d0f179ad248a0a28b08e9fd6616cf339c4f4ff819e6771037d9039a90398840cee5d1d67a4b45adc14e1361bcee5d45bce3e7388bccc45c7c958b7839b643d37290ba36c9b8e94e0b61365b18975173111ba09cf3d81a1c4d90f8e8358513a96d1620e26cdb9a83fc3c8792b81c766239e7a5d1ce39e7a5137a4d5295)
(br 109
(br 142
(k 8 5 13 0xea694cc6784d2a454b2e2a4cc43e77355084cc81ca57ea905b2066f3ed12814acc45483e8711f68aa557ea93a81c57ea90fa1175d9f6b33513616f13196f345eb31534c044048da7e152931074367c5c404a623ca1b084b90440d2d160bf80a84409c4df33aa93703aaa5960eacb9bc3c0faa96585b9dc4c12b40acc9ba8dce26c87acc1651ea349c5e2a0b6a30e211c43d6e87308de7717621f29a08bb077518a32dcc25b0e75b9be664cc87946e78ba052ae910250829901519f471284d21a4409f4952521c45d9f41f59e4ed03a792995dd4a64a47f9c4949f41ca857e7554889a3c9d8bb4c6aa6d02fe667798931c291425ee212a1647d2da8cee146cb1bc54a84a695824cdf710a6a95f9d42a6828d1fe146cb27ea5cac4aeae236bb37887d9d65a59dc9fa6e5230e37a967726c4393626eab3199a05d325)
(br 148
(k 8 5 12 0x33c3c1f42ac5eeae912a1bc5b8a3a1c5c8bcadd20b2cccee95ba6e3150e214c2a96dd209b1aba6fa12b2b0fa2d87da58b3379dc8a06f2dcee1a95471b2c9443e6230c3e9590c398c0c7732c3e0221e650a7cd6027d92a6427cc3958c39e8c39885d94920666e9b28a9254196cae91592fc9fd3e6b018b830e7a32ca6d3c5bd660253c28596c398cd427a40d65d365879310e65b89dd966622ebf37ba62a1ceeb45c5fa7b4b12a52dde32e1e28c7787fc6ed227d47819581fd46cb1d2a116973c5c508e732cfa98c3e9e126a111b818fe651c439e9e7d10f979034fcc57e432925f44fafe62133693e8b19cf4f8b84ce9e7d4c61e1f43894245ceb17f3174d26963bd2b13ebf143b2c5c98c3e6a43c9f1d2204e2550a67d379de4a75)
(k 7 5 10 0xa943c519371774c94988b8a264c61f2f45e020a93ec04ea0bf549164a991864ec45b0e2e17717494e2508808cb8d88794f2a2030f98a855229299c6d17405122776916b0d281c3e6289029e65c4c0c08f32b0e07598bc053335)))
(br 154
(br 97
(k 7 5 11 0x94a1ccb548a709ea305b43996a94088bd2483a2f2934816693b49653241ca90d21944f9d652a338c9445cff3bc8b9291d12599892cae3a875484ac8dcf4eaa92069e86945a8e52a108747432a355243c53ca7d2d471722a928a9329e615227eb2658ba34d224c8ba3b5908b89781d3ca634e0e7d0a311a1f547038b9953301)
(br 121
(k 7 5 10 0x16f1f13294a2a5644fa9f291032aa663f3d13e27f1f8e8b727e2a2b71b19715a0812f1b40c0c0d28981942b71061d52a9f5391b23a29e57034ccc41f6b21f4b0aa44f8e727c3eaa62f293a834c5c1965ea94685492653cee7d07727d4629c77116a9978652241dd3e194eaeb5fc7c448ca0caa33dc5d3301)
(k 8 5 13 0x53a052b4912a34e8331081c75522a48d0655191b5f9a5432513d11732c0427d4e4cc4f9c51640c28d3e71cac94d23e92b1d6658eb5fc045487d0fb5980a4a698e8293339ea8427cca21d5209f4599443aa48e865474de8999889034a1d761a546658bc0421c388caa311638d24d32546859c5c4394e8b964839f43e821d4e551f5133d22e29d0e41ca33e87d3481a5467194c9502e7020d77074088125240c993ea267a3ac759dc53b2c32e9616c65518835fc0c32c22d7f03a0881a9d0295988a310729c8ee7147311025fca45f88194840d7e958e8eb2eccb0a62ee06813eaa4818bb24ca32ca664acf)))
(br 142
(k 8 5 13 0x74820c5ca13691907173ba502106748e949b9c2889374b3c998a2c30c3898c3809f421cbb24d6e2663961a85535519e1f5e6618e73cca11867d3a8e91d281598738619d473d347397f6154c0409dc04eed373ba62e2a41962ce9b6174b9c50b0e5715266464b32a5420ee99a04bf05fbfd672b0e9599612532b498d32ee362ece911b3ba8d03172764097e0eea3202594dabf94c0dce1ce10e5671099c4c4da8c9989fc0ea27d40c648c8e7233032ccfa9911a1bd613e91314281a7f190de65903389432b3aaa5861fe7d17e61947659d47d91b2374f1269f518e723e1534b49badd3171195183fd326d2a422d52715fc0d9f250659dc3781d974595fadc2e85d94145c0c1ce07255fb3d521a6679475bc5c5dcadd226689069c5c1271759cadd2e70b61d31f8b88981add0295)
(br 148
(k 8 5 16 0xc3194a493d54a842060673ba42a692748e9b8830cfb490c33ce3230c95bce62a93a83ec645d883ccc41e9255266ef0acd2da7171672b73ba5031509b81851cd2a9509031022848620537811267d51851814cef1f3aa842fca4a344da0606e92560daa12564ad964310340a6d46c37f8bf1d23e828dd2eb4984d8faa38fc5c32cfa14e029d96669b20d7646d9681748a5c6c7f8831f502cb51bbc3e8815187d5fc0d9e1f44fba4206bf349719e8b720669508e90a3509a51a11a651f5326d0a34f8c350851bfc933e881adc51a7dd21de1426f3b9a51b4914611420c38c0d766585b90c2dcde7759955d20eee91d2753ea05cf2516e40c5d996e77488dbcccf0a30ba55738acc6c20dd71767ba50295)
(k 6 5 8 0x81b3c8909284dc95d71767ba48c9197f88bc0454c65ce2626511773a327d3a9311262a5fe17f0317f17678b327a8173c968299)))))))
(br 124
(br 140
(k 8 5 12 0x33d0f09f35a9c2dc9f35a2733094a4dee33c7b8b1919bd7633c67aedf6285864ec599867dd347dbcc89858a4df661d5cfe08750b0e1e144226752c8baa1c09543dd66538a73f845aec5bb0e1e59423451bccf6665751328c5d933899468b09a39e2647dee51a9ce2e1186102c30ee2c4f64f526b37b85989b24da6b122649889b0c45a9d0e2cc379de573cd625b9988b0cf798fb39d86a91663cc2b9dc61b9c3787e2cc8a9358964fe26653c9373acc24cb167bec204b32d8589bc93939351359dcf6862cc549d4498e75389339d66591668ba6b0e1e3ec95a5ef31c2ff19f1f186a111379881709dc918814cce14594d24aabc8e76e70a622ca222c3b874b21442fcb639da6810fb5f83bc8da60c3899cf4d33c8e5922a4d467d)
(br 146
(br 81
(k 7 5 10 0x969d49492b4f4ea9509333cc33aa8404f4fa2c7a4244fa2ca73a89db2b7108b536e33d22e5ba523d2465b8a634c3fadcee246c395914958ee75509a4699ce102e79399e22c73a058617e7f1ce22cfb30cff271622467773b4d2611f2b0d241841bdce7939fc3ba6c9e88f11f2b2d84396421cb25b3b899a473d73bbdb67d)
(br 153
(k 7 5 9 0x26ce7b0a54a69b636e92226c31163bb4d42690cf6d889b0d420bb21cee4dd953d4ac2427a7367824e273d091cf4d27f11354a1d862cc535362c2a961891bbcff599fc4ed663fc774d87749b4d620964983be9a594d9fc5c65a26e768faa4102714b92727a6924c94893cecb2b13facdb67d)
(k 8 5 12 0x33c1a4389270919e7d54b6c898fac3094acd1a166db102c377bdc7797e4a88d2fc951c6da3bc898a99d93c678933a84f36cca586567134aec44c89ced662149f2dc5b83ec5d621c4750fb175fa4df616ea10fb4992b7386f9ddb45396e7b8b7509a42fc7392659589f5a625713276f70e716654a14d2276a93acf426d3b7b8739bc9393ac586277273ec3ac2425d361a4ea710ea44e76136c344d0e1a4935995f12673d353b2c2f7589f5b633c588cf2dd7e9316e3de5613ef7948ff9dacc10e851a5522c4930f744e7a6959b0c5f93db69492ddf6164758493b0d275388870ea34b0c1869393ac4588f74989eb0cd2b33eb6eae7f)))
(br 80
(k 7 5 10 0xbf24e69cac439468d12a778519a65609b49afdf6cf12a21e467d8878983f17f17136872a91307f8987ddb5467734adc1f65d4d815f87d364f1309b4385d45a8e56c321e5d88b518bb227091a68714622cbf3f9a6f34990f10f99cac5192a5393328e3ef309b4985d4abed9e48cf31771321e9987779bed6e44c2dc8f89ccc8989720cea0935496f132e8ab9372b113a1a2d0f0f21e89a8d873d)
(k 8 5 14 0x133246ef0e19185dbbc5da1ce15b90f678751df331eea36dc7c7b8fb1f6cf878813ed473b0b7459b606d9cd771f1b61cd76e71a62ee3e5b778db13f3b1a6e71069313e5d89f6d9265b89933226e7878425ceef51cbc39dc25d87d0a0c7dee3847577c241c3610ea408593ed65df336d9612dc70acca30b7b095fbc9463ac24598b3499411c2b36d9f44f8655ba9e2657c6dcec8ea82cf7dd5c5996e26c7db4c0a31f45ade662666b29c4988fd052373d844594e4ccfb58964bc86f29cb2813f87f16e24dc31308b9384fcccb78fb9d46f32763ed262dc7721293518771f6cf878db19efb968bb2661f53309b093b8ff4257edb14e48d4714e67cd5ee2cd2373cac2569f5190e5383e8b30fadbaf9fc43ade7b13093b6c3bc24ea67beeaf49))))
(br 109
(br 81
(k 8 5 14 0x1de61a3a4f4779f423e7fad87f0593fced868b88b469966b010778a1a0cef3ad341f683099a373d3ebbceb0158823c3f9f5627534d24988958b177902389a64b29040ca64a1365911a25e830f397cf4ea1173f9a48d32cd6024f498ca473a3a81196e14ac243ce4620c7791a41d262e2052b50ca59474f5cf1f8e89b1f44d9de3be4a3be2e591364ac76020fb4929b230e73ec5c5b87d4ad4d409360fa8158ca42051a8bc761ee9073bbc739ee3bd2a83408e71097491446e2e8e8819ed0427d868b90184cd51a0833bcc411b0f98b2dc289)
(br 135
(k 8 5 14 0x4f4fe4a875187350ee4cc5d9ddde4da4b4d3eac45893d1f66a13330cbb3282de5e07f479d5873d58c06b269044dde4d825d368138c94d329020d1b358091d0de3ee3ab14a88e9d42d93d3784a4aecb4781fd86cb4d92524f1722e329641cf4d329bc5f9d506b1204faa904bcef3122e4a6ae9ec7502187010fe41a3f132662a586872631746a2449a2691847996751972f091a3c65a6c93a4cfb4d9986510649a467d8b85fadc4c64aa6898a2414e66bb1ce958b73baccde24a3dacd36810ac9f481a6ac65223e4dd67270fa468951f4ea0eacb13624d971f44eb2254cf196751be62a927a4aa6e25444936814589b2b31f23ee79fadc16b2cd6f559d8b79bc5e3ae919655d261866f2ec65aa512e1)
(br 153
(br 63
(k 8 5 12 0x20465b84b3226b7253310cb4587d3a96623e815b8a4c5c32d1e752dd62e91491c33d5893d292512043a24d1612c2ce4ebf0d65f9dc70a6a8ecf56e2c42dcef1d1de2de3b3d3aa5414b77b2c2dceee794c948988911ab3988afca42932958a6e4aff08913e75948952773d8e9090efa4ca4506124a64a49d5728294d0e92955885893d8e8bf17e7784a545f90a34879ced16895bbec54855186599a5120fb3d2fc44a344d9a445d523a4d2b30715488f09a894688f1dc37a24d2b78e8755345fe6479a2611b1f8ed8479a2e39c3e9d55d0ca195525b4ef2cdc69ae917e4a8fb16e950cb4d0ee45e9b35b8c247fa768b83b9d42886fad9f4ad9351f4ea59a6d241467a3a8752fc3e8c43e87dae915d21673d02bcd4ca773489b1264edcf3d1362d8754762e772cd656301)
(br 45
(k 8 5 15 0x3ec3b8929dd668109f80cd44f6023ec22cfb3d0fa53202a1afc4ac9627df7293a8850e9117809174a8cc2157f2539a3c4f47fb3c7fa273b5d9f5620fb5f9c4459ce4a64a7d27a22e3e8940aa43ecbb07773a065211ebb0cf978749de529758bbc2cc21d1ea98093b0cf47ac48bacdd23cc5d8cc6196611e30d0f015dced128d040a2dd222c438f3a19dc599e73d4a8b32a445d76b10ac8e28b748bf4f55223d3d34c760213b255531d12b297dadc458b716e8b4a82349f9da2662e1)
(k 8 5 11 0x2121de3be92b194c940eaa95f8ee26c2924a64a7358aa5f6524b74945d83a1de4a2ed6e8113577b841dd628e8e147477cd67a7584a543b8bb329521668d27ab708d5d8452556f090955f8bf4b93d3491aa98e823526277173baec0eb35848e75492a39d5927623cbf3ad24b29758c0491a5a19e5b92f2d1973dac9712e29196e25cea4112681a68a1c5c5d91e39d434b9d48ba7a17f738f9768b0f34092ab78e8bb22f5d0ef188752ccf43e92f4d0ea4f49b58847aa51a17e2fdce8b5bc7602e9)))
(br 63
(br 171
(k 8 5 14 0x2dc9d844cedff312267d0ff3a5622462463bac656f794c949e846c8e0223420d1a205ce2552633b3a4a32c1ce6541a7c3892a933a89186ae927a48dd244d2380d9c20d2e1dc93906e90ee1767a954f9d426e4650e5325588711a489a4c44d62949c36707794c956623b01226798ee951014691f2537937a2444d1d7484097e7117f13448891e6512fd2b275bc247f89592e522dcf713b65cc512246f71131b80b0c4ec4acc44993d3ac263a4756e08ecf52a1372380c2424e5912b4191d2562fb)
(k 7 5 12 0x1973b1418991d8fc24fb11d7d849a2c599e6b723a9a9d6120fa1d61248df6b1a4a5413d9d9168bb85528493511a65c74459968bb85133115230c619a5121ce4b636b70a62251a26cd2a98e847e469dbdc918a3cb53b619598bc6d63010b746e2e45c4aadc9196e750ca5b8eb4d13d3ac6c0ea838f8811ce46adcb08cb9e9d64e27a9f22e371d84ba42763de9a7d3a491c256325))
(k 8 5 13 0x38492acc27cea928bf32cd68f89f23d9ea92dc898e10ea37986a998859afe4aff27a5b98624abf3ccb758c04186897f96711a77cac73c8c1e6652fd6270987138484aac5f644cef11ae90b34089558877ac48d35d9c3e89acf5ce25562750bf94c941bcc31023b88d35ace62152bf92bfca1844aa5861524bddf09106c358c063697054c4d864c444b0c21e27257faec1652a4bc8d8087d0d23be532507d49b0d762470112b84d9c94c9566f7)))))
(br 112
(br 140
(k 7 5 10 0x3dc39e3683ccc44a8c1c8a732c99a12a3389d44d5e628c79a9def2b23644ca3c6d232da662771305babbdd024b523126f7958ff3dc24c9f2c60f3308b1f4538fb4f7f93ea39aacc29e26658fa4a410ea3449f48a4acb71598dccc999870f12d21ee72e8e223687b9cfaa30a3388212cb4fa8c72759a88da663dd671f0f65b897ccd76599134bd1b51b9d02ef)
(k 8 5 14 0xe70df5702dafae71f483333dc10e5bc6d5223b3f4ac605cf3513f24d6e13e27d26cb738de6608149acc4989345b2c9a875116cb95bccfe32c4d5dee751c242767f8f92b8391309f79cac21d865397c4742de7f2f548b74a89541c4fb2e6a1524bc59e05033f4ac4393e3bdcf352dccc27dce17c2ea2c77a05865b85ba55e67f1de39d2aa384a24099a2de71f439134cc3faccd35b8f34ac939a687c5c41d0f16cba8b4989e91d8fa2c1e68b2ea1c2ea4c820c39dcacef16e0c395ced02671664ac30e56a3a189513551d0d9729113619fe06f5bacc5b8ff65c4c53895c4d16f330c53987573f89f226c32532b3fe660b73baeccb0f737996c387aa49793b51c5d1331))
(br 121
(br 81
(k 7 5 10 0x12a80881538812028d84adc256122266212a112e746c260212661cc44993307541c6dcf098ca7c849294a82366a8908946d6c9188946c4c425d23ec8b94884c666a711a64a44a5f6d330a553f2b11f8e89b2544acccb116ba781feb6e7a591b358090712320563470893f8b74a91f40ccdd22fca114f0955ba863699c74599299aa347f95b99a066317)
(br 153
(k 8 5 12 0x848b10fa772363b0120229aa1c2562e90959484abfe3b311092aa1f5625fc760216e81988cf2dc3b95b4bac5d2370959896226d7e16f0116e3eac5d27f0d21872f468564fa812128d8c909196548b734822e5ea946c0422c9ec25022fc6e2fe53194fcd425dd25f9195882a652e71261363fc263a94ac52a4a45497e8903aa9cfe954fcac9591f8e84aac52b1362c445ade5307748aa8b74dc746188d30d16e78090108b5b9029523ae90fe40afe6317)
(br 63
(k 8 5 12 0xb78490980ac4849097488b29b4f5460209f2dbfcc398c740e92d845ba612b7262c38e8a930c20e4e46d6f0958acc539f622cb313ecb28612277130cb84ba47d87584a55632b1311ce958b7549029528616f5550c9fcc602e98e9272024063620d0193ba5631709f7b8409175092b3f0c37b91b0154865cac7b91b0114240cc61230c812fc69b9e3335186212b14d850a4d962c5f61f6b127c30e262c602ff2d89f102405629b30e3648c17d625b96c589135bc6c499f44f662c35991f53c5fa32e70fa771ee6187bc26033f1098d8f761acc7b8a70eb094a8a7a5420f097ba360229c29ceaf78c85bc6439c959387556e37099ea7e6a30c8d2c41971d84ba4949d22527da4d434b23a6591361cc444884c4c1fba562b3074962758493d53a7c499d284a52084cd67aa7408208cb3ac24fb58a565757)
(k 7 5 11 0x11b132c43fd364a4a1c251af71371b058a6ccb849862c5f61f644d87317f90127c58a6c98b0c508fa7d93161a5e36a91095984f9f71b54813f6d98c265226c32c89d65d20ba9b4ac244abed632b05fa5f0913f015492f255017f8c34644f89519ea19889f10620d3ee78cc26361199193d958cb0bea161acdef35))))
(br 97
(br 139
(k 6 5 9 0x73a3b0126280c3c50850d260e2ed1d80846c04fe2251d5642056e6114254a361e8721e1775907f4da1eb310e3f926535cea980ac43e83ec7424a849ed428d45834a253e26d2922502a3)
(br 119
(k 7 5 11 0x39d090731910967966a11ee4fa2425667c65ce811ee1f4464fe524facb7f92b2beff2270901fe462671965a3c93a46832cc041527f28e461fca4a32a37f94953d190a334c8e1e7d73ac42c451bfd9644c4ae6b0f73851bfc20b9c43dcf193e93344c40a8c1f502e7449130bb89ccc89c3c9a8d2a3106439d54329)
(k 8 5 14 0x33dcf1b20e7faec80927465ce7f23a13641a857652c32d072335941cedcf0f1fe3fc979fe21d9f0799839c695091d39cfa87119406672f87a2c839fe7d91d898fb07d4dbfd7625c8723aa716243b3e3644d0724a98bfc89a0e1128b7f8de661fe26e12b14a43dcff588ff929f4898897fa2cfe5b529089db465d6632929354a662ff2664d441ac52f1353ecce32e7142214299124f4eaa198c761f3f2260898ebecfe4a44496d4a54222cfae787cac6581d552cb94828d1eff809350a9659031d44a7c08387b9d6246c22693130f74492544dfe7f11d899ff330653f935a5a56404d24750144c3d1a26b0f107998811128d257132021f506b187b9e76232ff1ff1309ac649f7fbdc225fe7f1099591958ccc11b2b89849e327d58c3e52b3)))
(br 103
(br 81
(k 7 5 11 0x1ce39d7e2527142597192528e91b3dd3f2b0b10fb299292a0815fa4aff0e74687f4d53e0fae7408a14ac1e37170e7409299592925735659170abc65cf3524a50ca6361972b46d237b88d2c453e3229298a6c45c649a9358ca625ba5925286471b29e058c2696338d92591b2dfeef)
(k 8 5 13 0x7d4dbfcef1fe39c5fa2e0e2b294c1e5617ea1075548e7499fe958b8e90eeb1162ff7784989b45dfe2572917e2fd433583aa494839d0283b59feef2dccc99822d358e86f1d2a125527332563ec8d525252509599cc62f0f12358841c1d3e232465ff230ea41c1431d84bdd26464ff919fc749629a8b109f5889594cd60f3312e53923299292327492a8b49c3d521ff2914348cfe4a53599ac5decb049afc499ee4a91b0f9484c542a917649a544ac5e3a28694aa42474999bbc266ef65a12123779dcfb1901753723196176667354a5562fb))
(br 115
(br 81
(k 8 5 10 0x5647d9dac443c7d58ca4469199490711a8b1f6762b3071a70123220f3329ad380a2c185199185fc6637094fcd4809660cb014651627a8cc6e1211b84cf5194092346c9991b8ccd4a4d2c0fb4f26b4d99c3c12a409de4b09948e949446480cd4cb0924e8d91b53dfe226474083bb2d1b4941dd968da1e467d58bbc2051a0eeb1778b12028d08146aee462c49d8e93bc7423697076993513577cdc4ed02255a69ac1e3717)
(br 135
(k 7 5 10 0x9ac7449a3477841aa414646ef3e8a949ac40f71710ea991877881549f48b92f999168d41840a2c4a90712b35accac9592b3dc5d26bb1d24f5355b94b12b74c5c4f4b6b74089da2ee90b7838653792b8bd648c9de5345b17640a0d527d5892b29a126e90efa6a2d6e525351d32983ccc065a59a653252568ec5d1ab3)
(br 63
(k 6 5 9 0x74c741c4ea1d447e3b3345a4c3a6668d0eaa71de20d3e749250a2754a92b106ef24cfab116e4ace920c7d45d6247c32d62ef45c8091b77bfc8bc1e66d3)
(k 8 5 13 0x48c91a56b31624fc6c958a711ab30fa2c566ff91aec4ed5712b94c1d2e20e810e994a345f9deb74586b0d647516b716e8d85baccd644c92cbd16ff0b34ae5222e2f07698e9080c5e5e26b2f839dc4a91f4ae3b3d12a77adc1956617ca691f9aacc20484cd506ef9e90707d8389580cd48f93b80c5cef3bac4127178088f9df3d35846612a92cd628d5d92909e97d52751018ea7c54854cbe6a4d60e8d1de498ef2125f5993eb165897a0e19cee234419f4a79fa56a90b11068d80c5c23506ef1521de3be12bb58854a2d3ecb0a9439234d5178e89f2dc77b2d6249492a5f4f176897f83eaec25652b783b4c2ddd22de7a45c92bfc8b8bf3a49594c1d024a51703b9f6768bc048092992bfd6225c389bc8c9190de891f8b17fa0f3b24a74ca474a0f1746accb733))))
(k 8 5 11 0x9398aa477a13250778c9941fc9354a84988fb28e12950ef988bf9293b2fd124248ba4d2a1dc84a8c17da68921216cd398a566a811169a933779a622c54b4d0e3bc44d06264a44244fa269222503173bc194d24650144cd5468d22e12d45aa469cd42a49569834cbf4b6b2a18dc5e6234c97a87330ee4be12426af3f45e031d0fb3f8b35b89b20e4ddfcfb2c9070d383a26770d33b93649a2efb548a91f6598b377a9294c241fc8d96552146ef526527d9282cd764ce5f351174a8a1aaf23146a1b2e6b0912a2ecb33e8a79332ce767db6d24254a232c9f13651917599f4d228c26d66525df330d3519368da3b172cd6602137b29297d8871535f849944d8d39a93526b29598bb1667f23ea3779f632b1))))))))))))
(br 108
(br 130
(br 97
(br 89
(br 141
(br 103
(k 7 5 9 0x6f4d49a9c26597445cf62927b2e9273ccde0e27b070d24e26f83a8441cfd0713fc9cde1fc8ed0e460de851c4194a12ea466b250f61bc9b24b274288510b233e88ea144960e919f56223a854484fd16e127f2324e4e60e6f11670cd4e30d)
(k 8 5 12 0x38486994a10fe2fdfb6b136435253fc8c2fdee3f41fe4b7787cd483a6a7e9bc7985fcd5ee122a17e8fd1350ba8b2fcfc448de9f70837a2c839ec9ba7f5b122448879cd32a75b85890af513e2c46927d0b231359b9fa194891627ed3c1a4fa4496d0a6f079268f52c9350f648c34ca44adc8084ac8b4308ae1448f51ea2ddc289a4828a24226895bb861a2449fbd4879379da266a5d3fcf428428943255b81ecfb25156284f72b378b70e23e9bc8083f9c4de692c869256451965b9745f8aa9be56a1406e22841c89f2fd3214f6f3dc9f97e393486f20c5fa4543259a8a70f6b722e27f3744c9b96d6e7f0449fd6ebf0e24195539a7c1f50a26c7d588e25ace6494b7539be1b27))
(br 147
(br 146
(k 8 5 13 0xe30d10642afc1c61acf1961c4f67f2822727d8983492b38e1416cfe4e63af97989783939052d0a3d9f67a1e6a99ee72f92aa9dc86fa6f12e0e32b8796104acdb6938933852062fe26f97e81aec64bcac2dcee0e25667142cf27c14cfa43c0d31358c34ca7f65a4c4c86f20d4213e5fa64e20fecb2b70103da6de671348ada1e5d0ca27c652fce2993cd233506f3d82fca2713f89f13e1c61a850de50e1e7b0f22fce27f8e8434ff3b26c43d4243d07389ed22b7)
(k 8 5 13 0x9ab2c385f265c1c1fdf24fe460faf941cde1fd0332d6f1314e658acb2e1e4ecacb2e0e2b32b2562fe7f7112e50d4b8787d5fbe6264d4418b742ac6aaa10713da7627e7b8986f4dca713615bb0c0dc271a6887cec1bc979da0e0e2644cadc42b3c9c90f12739349fc3f8899fcd227d327d05b3d81756e9d99e4ec9dcd61f613284fcee0e21f3b959c5970d1220fef30fecb348a1a3a0f6f3aac8465c34659e61130f41e4669389214d465c343ce6b3d2e93541c41ce24b90739a7c83afd3301))
(br 135
(k 8 5 11 0x12b4d49592b908495272b0b135893a892e244949a4b7234dc1ca4a5625694d666a4d59e0d3250b186a4c22d599e83cd659f43162555290ba3f34cd4fecb13d49865867488cb07fafa462626e3a93177b79333592bf49f85d2669621449516997a873808475165d116994481c6969ba4c3cd0c2fe3b13259133d52924a9fa264953f44c9fd0ebe436771d0f6196652025b498990f528d2d4e2034d06b448a77ad2c3d4ca3c912cb3fc8e7ab7)
(k 8 5 12 0x27aaca2e0ba4956e4f83870a84284bf92a0e9327a4349e0e3255fade26092a4dfb130feaca26f304fc94e11c527074bcfc3d45bc962e0fa48d3725246cba790d5247ec4c2fd133e8f34d87b1431d10a3dbd56f259f891c3465bd47a8653589348d3653c3d56e26c9f3f3dc96fe4ec928494fecb91d3c4e62605d3fb2e4626c42a864b3709b799fa1e47a9fc49a6c278893fa2c2c4ca44889a849e16c851e4be7b5bcfe7a4ac4d6962567f91b2c26a718bbf59f031359284f66b259b9438384dc1e46f7))))
(br 79
(k 8 5 12 0x20f2b07d44b4c6789ad550780829c84f92428505d67cd64a7119620cb228cd325c8dbdc7a92f014343de4e3d6ae46d7f2538886923266032f26a3cc6c4d602f313f9a91b2468dc05a6ff44aac1e6f712586c0e6a20624af395be4de05b81a25fe34c711019a9ff2f12524e7981b2e4616c41bfc53e4a0d3357a93524a3d4f30365817deb351ea7d4cc8c9a92386b3c10a799189f8f27f7f90d11e34d1742932f59aa2636a7083828a3e1a912c90325a8d0532fe4f2514f0d0bf81a1af911a3590365c8c246b62fe7e2fc86a464f073881e5466b206cb1463fe3a1ae2e8b0ff3f8176826f4588b65c6d12b7)
(br 69
(k 8 5 12 0x7aa6a40c937e9743e6261ac436569383886cedee43444e3a8bd4486a2f3526a4d52b67c948991733e72fd8189ad6c50e3a9922f070e286925434d2cf8da8c3ddf2252a1a572567880a4a4967e17ca19ea8d67c5c70be5423e4cf418bf13fad97c17cf638a8c2f843e6a5f1bdc31b1a6f344aac9a86d4786b11b86c1cf92c23d50d839f2bf3293b1f33744c24b3f8983e66e3e626659ea3c8d90320f1bada6c46c8f83c052220f2513983c3492be4474f55f9b4ada5e22692d2df247441cadc5e36f51370d9fe54494a1c84f95fa8c8387b40d968d3891743421b5b8dc044be1b1310156e362369fcbe2626b5b23b131353f9321f8bda43283290d2ec757e3d5fea321e26c475cf5b8d91b89843e271d7c89bd6c7aa273f2b69f97f1d81cf512b7)
(br 129
(k 8 5 11 0x137250e25d11311f253abf40d31fd27253e9e607f91a6d96b10fa06f27a354211b351519aa649b93d938699ab2e1a34c9aa648d8448e28d21e999ab2dea1a438a64478714cbd447932388997a8e41e5369a80cb619fb4c38cd533231361a5fa142793d81db4c3d9a51e6f92a9c5553d9f8698e14ccf5120ea8f136328f61d51f1d0ba9d8f993a441373f8e89914d9fa449fafc9b939c64a26c538990f72726c8c259368910e4785b5384b4487129cf604f53ce42349e710751ee4f254dcfe1a19d172520894cbfd0f9ec8c9e9320ba8d0a75c67a1751aff9c83f8f65d1333d92cfdeab7)
(k 7 5 11 0x38c1cfd0e27e9f4798fd1fa978988f0f6b121eb7838b70ab9f8a795a65133d0f693a9a4e499136b783c3425dfa136754780fe69a4cfa99123137270ded33e9427b5889b44c899a72b0f393cd49ac8d4e1eea117e715587f44c1ed222fc52d232738b4d6f25)))))
(br 91
(br 69
(br 68
(k 7 5 11 0x435f246d1f07b598d38bc06825d0f31960223e4d7e94434ca726a33e06cb8f8a327f0311783a0645c8fd6e76d386b84a1851cbe2e1ed398189ac6c2ec85962b72f40d0703da0343aa9079fc7da6f521a679964ed1727b1b10d8da8caaa7e283213a61f43759213e5e6296cb0ba37bd453c36071d05067a5062eff2e93d1f2fd2893f141a1a5e4365a40d973d708eb10f4c86727917a09037fafe3b13)
(br 56
(k 8 5 13 0x8ba8cb324a1f3254890143c0e72f87d743e51d5994643e872523bac8b93f45cf992c4c475ce7c91d26eeb3e5470323a475d643c7b4bc406434f11d2e94340cf65b3b889c3475c0d1acb08ecfd03898a589189cb489c762e27f1d13e8ec86022064bc40d3e0f217a9172272d11396a433f2268bcec32e0e11f3f89cbe1a44d0307f47566485d71703fc5cf62fe5f0722e1d52245c49c1d130bf8ed3452e0e29e27952591d24cef3f2724be9a17522f992886b2c9694b4ee1a2433b92acc29c9641cf323a3d97e1b53f25c0cfe3ed3117759390bf8e846cd62f438191d45dd24d470a3a51c6c4e48ea3f3f3dc0e1a2451d1f228d0f3d8a358e2eeb0f98ebcc11f3f24447bd4f6272379ec938ec0e4acf)
(k 8 5 14 0xea9b16647c6d23e6b69cf44db3c818839d6d33599ef51035399e45c5d2065190367c969234c6d1ea9f93b0834b8688d8b9add23ac3d49fc767ab321a9b80934678b333c33cfdd217e4dbac9e8a38b9210bf9ecfe02b38e869946eb1d6818cb282eb40d0a9b11f9e8ae34ca38eacdea591463b881afc89c1c8bbac2aacdd21dc87cd446e3a75c34698f54756717809250dee92427ca3c3ad017a8869d2b33e4869d2eb8eafc8683ba3dd61271d47d66cb32a6475846e923dc1c3dc3d6627c58e4aeb8b85fa8f171671f2651b2373913e6988f95c479ed9f258190f09f1ee3f0312d7591f167250daa769c5dd20ee878733ce3e4ee36b316613b3f934236873f69c5e0228c3ad471b23e28e4b0325e75a064ee2e29d3b40e3ed38687c994770ee32c7c3fa9c7c892cfd2f86a3c9ea4a21ef9178a08ee5580afe2691)))
(br 139
(k 8 5 13 0x3d44e502ab21a22546474ada6e4feb30d0f68689192c1d671b1ea2449303da4e7e2cd2748d84a094e29c2054f5b29242dacf6f592c0c14d260531ee7f258181edeb2514628ca4a82e97aa9c97a25024bc97d2491c348192658ca61bd1f253bbac21acf40849e034116b3985d3fa45661230707f7aa654612622546ab8987f5ac48bd48e9eaa30b60715064a9309f96e4a7f598599fd473b81afc1b4a241e4229c4fa669a1326d06f2dbe5222643a9263ac499b5335d27e1de72f98e93b0f24891d245398983dd2c474feeb2ba4769a6f38acca68469c6c22cccaa786813f474886f06f9390c9ca926b4081027735d2c1765aeb17e329473b3facc46925a7a9dd229c9da3a122929ee0eb38081ee824fc04272f92e8a30d14989b8512d3)
(br 83
(br 105
(k 7 5 11 0x48c9491892cfe270d046c8d9627f232dc0c4487a9ad324f41c4ca7aa147aa24deb311f48c10646f3658b320241246f5226361359e9040e63ccf33d2c8a3bd4e244c9c1c69e1e4713f9250e2f539c8dd69f13f49dd63ace92090327e4364eeb1d249dd68e8eb2a96448c91c0dd2419e91332d1248c1c53e93b2c9f93e282e99394713f4f0d73f8dbadea81)
(k 8 5 12 0x1d6f3125438869c4a1c94f7031257993f0879fbae1a1e449dd6a30f51eb25759ee06811e6112113274fc8ece61a28f277a881929ee06224449ec2b2a19e912818dacc3fa263ac90a361ec1c5ea92ca47975c8d3e27c40c851346c474fe0f3274fbac3a5027a9212275f0b7233d4f61cc8121a91c863b0f598389fc2099c3ae7a3acf2730e69b0ff1c4fe4f42f9e4e6082a122689339ec474fe0cf1f14b91a8e24b1d8fcf4a3a47273dacc4491e3c93d10e998e87924a1c5ea513d8389ec7aaba5b1323c94d1a6d0a611a712d923247273da7e06cb))
(br 76
(k 8 5 10 0x51aac48483c35461dc48a8d671b1265996b112a38dc0c1de2627c428853d65e43535489dd460d6339bc85085358de8903d68e5fbc9dd66eb0ee498d60e63b8d6f927d1e0aa7aa147a9227723a749948e91d809253e522715987ca071304fc84e22369f80bd512d3091bd51247d0f1d61ce1f5f598d33d48910a38887bd512b39089f2263ac87226af919dc3b93e47ce6b38688f11a749dc3b9666511a328ee7496b0ff237a9c43986d3291f8e9d21674311f212422363b417aa2606cb)
(br 55
(k 8 5 12 0xe11213e48f9d68969a7c26e3e7a88fbd5d30323a40dd221480874bac9cc0c9a817a889c0c898bae121e8fa9280bd512b31410e22850a46ca0a76437072740bad662ac4364e46e3ab389832d6d3711f9390d3d50a3d4b59cc398cb3d3facc9bab68fa6e0623b231273ad36f31e6484a096d1d8dacc4793d3d51f23f1b5987127a1c6971d1418f93d506d6a5bd4eb3dc0d9e4749113e710f98182464ef31ecee0e6eb0f6714fa3ca5a3e1e67a1e47142acda725)
(k 8 5 11 0x33d372344c698eb918b117e81899dc3cd13508d31d67987b89a3d2223c69bcc2067e44d2352d273bbae3af907f196d379a7c799a63acf98e834e0e87d25ea48c47cf6d3196a5bcc28e51d02bf29626b3b5f9fe4eeb09fc76470f2dacc49c8ecfcfe2443fc9c1764e1027f51bac3f838d94584da3d46d3fa4e4f3f9d89f9673b27e8f85867f3b479eda626e7f1eb6f1028e91d91c7d9643c3e4a316b369ed420f6f540bac23aa1abb2d9f03))))))
(br 95
(br 85
(k 8 5 14 0x49c87d0c1c61ee924e2651787bf48b9322143a5fa37c5c27a697ea2c4850d10aa38ea651224a8b08911626e1a1a64a954292526dd209f40c947488ed0e4a8b389cc4962e24a8112b8b94392a2ce2a36784abf48e93681282505597e8714ccd4458a3c9d32f759c6ca3a420a348883abc966a1bd360e9458434d532718782ce6a2061a51c94448495664338a664eeb22e1f2a3459324949922e4ad3f929c64e0de8ba24508389bd2a44be449c8b2e8894c9278bacdfb13)
(br 103
(k 8 5 12 0x10f0499f64b2710fa4927929c4938aca2e1ee926a908459393ea31fa1c4389fc1f47f4087137a6c338de8ba994114193c1c0e939c9d0ab1b59432872543412371459415647ebfcfa950e2494349fe2e1a49b0a1ac9fd1647c9592586a6cfa811171d24d6af2538a7d471b116504a083ec964eb114342a2e362a29ac942564a1a5031b08e92a4ba7845a4cfb2b12b3e91d2369547cf54593550c27e6b1f1029ac6c27d1da791d2c3273ecae4a7151848d2428d169523a4e54628ed612a4fa8e37257ec0c399030e71b4790d748a18e9a0c6c4f90d409f4a1a061f4694a9354f9215453540c4344d40ca72740c9546eb)
(k 8 5 12 0x93c1c24527929037e9251352534792cac1f64aeb69a8c20f1b125819d646c92c9cfa7151822cf98187d13f078d849df290c941c9fdd6a3095ba41bccea1c94a19564e2146f0de8b0df2b7eacd32037d8e0eaf15e93c4c4944da3df210a7d5989ba2d470349b9c12a854f8e928e20e9520e8dbd50a9f598f711727c95479d3034984aa3ce908dc9d0a2568549acc265ceeb3f825c378ff299b6061cf2559ba53640c9f0ee9dc5c257074a89f095839be4a06b939bc20495a9c1e2e22e6f1670713eeb3ea1427c960d6f922eb33786d498b33ac24e4a6d74a65a6b1)))
(br 101
(br 89
(br 103
(k 8 5 12 0x11f207231940fd9ec0e3e7b10a204389ed432b126709fb410e64f86716cf62067b7988eaac7e8f59a838caebe7b87a9c388719a92b0e24769e0b6678fc0c448e30f2e8e110f95a3e7b0f7651d246dfb410ce3a4e12b91f0e30f3da843392147cae834093723a4746538a830f49a2c3d8d21ed023cc6e1a47b20428502285265316254d027daa90324c8320e20e067bb58329a443e3a931424d5ea811622850221e43e46f59a94754c9bdae4e53246499f4fe3a4a49f5fb25)
(k 8 5 11 0x23f0305f699f469a641279ed1c899ee87c94fe9307592b919f4fe494919f44acfaeb69a7c47cd32bd3249c45c4d264ac38c7c86d340f52f8e299259e41279da8d064b8970e2794cc1d3ee1126484f641891d0d352862266b1f09757ba4e20b71f24e07e90890c9d27253e9fd624942564a38cd440e3efd0909fe82155321fc81538793a4950aa25e56409f64b274fbcc4953e3dc28438a262649469a05eea7095c34e24747ba573d44a663e09938c8e1eab))
(k 8 5 13 0x3493226d9f251321c5562a691a6c28dd6a767a047989590cce26c399070d3e88124b2b3a95695107242205d2f310220f47908f39aa253220c93c8c9192520d2390bccfa9f13633cd33b8518a38fc8ccf8187f05991b4c1d5ea834f8d31a69f1eb2109f7584aa159f0327223e5a0f2d34f84fa164212a4fa141ed1ee981d3c4792690a064f84a93e4b12b434a9a7e4e9326e0f29f81a87233f9550f341c1c2565b86b3c1fd0f83a4c28d1b43e1a14607234d89f40c0fe934ac1c4f851c4e1a47c9f81c8da7253e8918e141c1270f161a8c4ebb23869dc2367f8387f758eb699fe1b50d243270f2d391a7d32b1))
(br 89
(br 141
(k 8 5 13 0x21a712c4b68112323103411492eee11c4b610d19ce21eeca5b4095626aab0ab74a06828b0969ed424d4e195935123a8c1e1a2c43cd0cfd2b28eaa27ec3dd3170b69187b7990d12a86c8c4f9441ee5655a04e23a4ab7ea9c58922144299569b9192724e5b0e33513724e5b28723123353f87d4dac448842c8cd2ab1c8a5c9cfd1233527c939faab2e893ba4748f649cd2711419387b7e9f4939273a56249cfaa109b489277baad03251594087d475621c444d0458ba4b614f83c353648c5064a1ed3795bcca090d28221b553ed4e4b079382ebcc50d666a0e2449ec92944a09d2ac9411ecfa817e84352a11273272a1a4c1dc26f)
(br 121
(k 7 5 12 0x93a9c42c7cb114e29e462149b08b4a87b53bf63f3d11629e4e91ba49189ac8e962d7359f8379fc9b34907204a74886f27efd129a1df4fa2448f8f7430ba3dbf48f9359192337a6ec627a50e56932a24ac9b9fc8e3a0fe0e2a7be4fa23a6541cf74b12619c5d27cb625440ac27d162653d83ea4c4f88e8945d4996ca6a6a5368e7b3889f885a596cff2b07f9b83fa4cfa4ac5307b6337a6e4f25)
(k 8 5 12 0x4dc7d1029ac9421e7b388a5a1f590858788545a6c509ee2731751b844aa2e71a48429270f15fa086f0a0dbd2a93aaad72792c1c5260e41c2ad17431362a65a5cf251eb4193a4ca189513637a068250e2f5987ba45387d7a95f43656174810ca1ed29959c64a1bd2911612a7d0faa73d93f3d0e2205462451d03ea8e9e8145824cfa910ee299223e9c4f7257ec0c8b92b1fc58a5a9b9292725b4b00b658a854749a5c5c0d295214a3085252a3b1d45372583828693ce62e1571d58d2992c3dd323)))
(k 6 5 9 0x1031464a88128e063cc3ac95c8d3e851364f8518954dbae1ae9a79f43989f49dd225420d02e95587a9423ea054717102255561427b0693e902a33f83e92b1b1271edf229bcd3725))))))
(br 122
(br 97
(br 139
(br 81
(k 7 5 12 0x4d499899a529ad6e96fd67afc8d82fe3731a1bfc484236433aca57f070852791e919010b71fa995f93e0e1259dc0d9e0f31b2dd129f0fe14eb724a7f07fcd6368991894a8446ac45bafe0e4a4fd26a3f6772517e2fe5e29dfb33135928a77ed2d9e81)
(br 141
(k 8 5 12 0x1e4a18f2978815f95b1024856e7baccfc434a942854afdfe54447d6454a342250a995bcc40fe79a98792fd32b30aba182d92d6e4c88d081a5bf44faac3faccf2102fb41c7dc9499438459030723c1fc38d24a5c94ea52d02b726259696995fca4215061069914244db50e21c8f10ea15b827c7f1a9e566e10674187fa0e461070716e7b4085bc3c7082fadcf647417cf6b73f8d566b111629e4227e8d438418fe50d6d7e1fe9916ea10852650ea79188f08f7dc84418a73288f11e9f7da1c4093213333b485f20c419fc9611f6d7d8651fc3fa3c564fe1feb69998afcda48450a2c588b720ca79fa04f622c97adc1034b2dd32874481ee1e43cfeb11321fc9932afd6735)
(k 8 5 12 0x1c32f2fc4c52110f292cc5949994afe0f3311e2c4599ee4623d2614f3f0f29fa04405568b2921168d98ade5e22c459fc918fb9faa4b723e4a161998a992897bed4f352771d079539ec2050653b3c4c97eb37ec3c2c467548b12fc588b32fe972914b0e29f5f8599ed633f5b83ed7e6d0bf9a93b5bcc42c43fafe6acf4787b2043facc5b89ad3eb28711e5b99e59afdfa48c8d15223d6f2116e4fc4c96f5b94afc99a5223ca992ac60f03)))
(br 127
(br 129
(k 7 5 9 0x9b242b70674d91aa9081949ee256cf48d4607127f1d45a641333d91ca56f3908b6786d2a6629f8a39582a662bf26b2b8793f33c9fca632fd27e9896227f7108f2fe566a2c421845afca37ecc4469469cc8e5227e4f6461a72117ea998c743885faa6632908929e624c6466995b5fcd5331b)
(k 8 5 12 0x41c6784cb4e0ea325628e5e46636ab13156e5e1469b071adafe36b7156256ab1d63a48c12e7e45adc3a8757dc1e5227e44cd44ad964fc9eb2c4ad3f3a97e4644c750a43c4bd3187ccc20c8b25ceabf7e91b09b212424ad3f4c6372908329e9e93e4609e1c5164d98853cc4979584bcd6215073125e20c9e719fc74918839892317f313285b9b49789f233888312e8b28629e5f3f256fd87923083278835fcc637354caa47b8fd2163a34c7514632d235b92316f0720e6f38ca49fa525b821c6da699908389968c8cb8dca44b8a37e8ab8dc765611f2f256fd16e56c65c8d2b38a6448e5e4beaa4adfaab171246ab97a73191fa3f5564c84ca9c7ba0e462dc8d17e75196ab1ee22d565fa64da1035525a9944c6e6a9f))
(br 142
(br 129
(br 146
(k 7 5 11 0xe29f09b479b498836afe7eb71262fea2a90715b838b3cb717e9f2ce6a2dc498afafd6e4317e6047bd9663353688b1c494cf5529916e546ba33c999a8499293facc9754ac457cb2265ee1e49dbdd2e43c2885996f5f2f93428d3679918549f43c9625b9643d9395ba8429cf226aa71969b13235aa4b79e8cb142b75890c5089daccfe38838afc498f6a15b9767e81)
(k 8 5 11 0x10ab126421f352dd326d132a9246224fe1acb72f835a9d5229c539acda1aca34fa34918ba43a5c91853a3e1e4f436a9c4c8e2bf9f8479745f08f9892967ccd235190f0d68d13f2da469f24651e7e81232949321f48170acc1033f43add97392964c89b272e1132a3cf566384266df350d32e88d34c38b84df4f988cb14ed327e4616c3fb2c368d34c86d46a9c4c8265a681539e43d891acd96b107f4c88556cbe2644d5326d38afe7f1b132408990be8159829e9e8d036a9c369536746cc436b3d0e51854eb7331530f15253eb73f26233d1646e021173319e1c6633fada657efd))
(k 8 5 15 0x13228d371b1532f1339295909f4cc8e5f351464fc679d48b13154cec9c8cf99a8c4c5524866699978a92642666b31045afd32b38dc345587b0712dcfd6e32c21e36a711a658a78dadc32e7a08d9fa7b2f53c8c8d8499127b08d11acb9dcfd6e8b8687ecec65829e37354688d11a10e5f25cb74c88710e5f25dfb7b279253f42fcca1952e9945cc455865aac5b83b24a6b4cdec9e2acf74cc5393197c36d72319632e7a38453c8c9e8a7af89322e5ecb2f91216e8712eb112e25c3ea1c9e25d627592892d2c4392f5926210a8dacccdfa0ca510ca194a24bac48d885418f7236a72fccb310be59696909c5333f5484fe661533f91b2c4193d65cec266cbaf8cb91aac378fe2333f135204fe918b78d93b2accfa1a159615267cfe4ab1121918a1d7e7e1ac6d0a78d9966226abf7e8932c4bf5ba65670f))
(br 112
(br 135
(k 7 5 11 0x12105d97a4610e918979fcbd4e54d6e21d3f48c90ade06812461ef2314e9fa572f989231d42de5e91a62999081948120d9644a144b91b41a6417d0efd9aaa433e423f42263665aa432e42b79a8a1a243595390adc9990a65aa65e8b)
(k 8 5 12 0x1f4ff3f5487ba7f2f29f1b8c851bf428d3e224b19f87f1533f91c6c15331699311462253f5b8d853b4c6593253962979fcbe1afb081162b391833e6b3326b234b89099c9f26ab38c84cd354f67e8cc8ec22dc47a8c458679c65233d1f219c8a37e828cf7a4a6f311633f065a7d6627a2dd529ca1cb19fca4265379887ba7d6626f3d26ea907f59ac67f350fe112999e88693934e7a7f9fc8e37032629f8d3978988b1a4a1a6f21a831621b51e4f86f20d66104432dd53298d82649aa90f767acd2916656e364bd314f6670d91827c8b259467106f265525bcbc4a50210699548b759c8e4307))
(k 6 5 9 0x1eefb2960816590e4a14e51a05fa4e643031664d845a6e43070874c87d0a3197599aa9c9a84ccd61e83c35021ef1905b65a9d3e07913f92ac4fe1252dac61ecb41d6723)))))
(br 103
(br 89
(br 145
(k 7 5 11 0x4fe7292c0ca094e9287f65853cfd6f0f0508b72551939495964949c86f93cf60e0ff25206b714ecb0a765a7e6a81053c0d6e103036589c9f49cd060ee120e7785090a4ec65cfcff039281fd0794c9432d0f92c74fa0ff4b43c5bba4958b74dc1cdeb110641dc29585bc3d5615f0707970925419470310657c3d9699)
(br 129
(k 8 5 12 0x11911648672b7132958b18c88350c465033990b2c4f89f8fbf47e932958a38c87990cec1a516162533d82924acedc331838409330f6328b74b5197f357e8bf2b6a32429aa649d94659429cd4f6b192c5c459412831f9c83d9bc3da9c8ba545391629cf22da8dfa0a12dadc1a6324ab2c32eaea58591cc9fa4a8c5088316d46293197b9ee4a284256921ec958fbf4284913d975c220f1717e3f8fa0b64ecfeb737c9562485314cca42ba42a2c9f86f29e83390da1b67f255b8b727e9296d9622c3db2c538fa378a350ce43cbf5c213542d0c5b8b7ae93f9ac9562494acabb3908b1ecbe3e87e9b4ca2730d484a19ee5f9b453790be55cba378f2484cb311163f487b2e6a28c6f5ba25331d)
(k 6 5 10 0x4d49cc76670d12645bdc4cd2194c1c998b729e421169eadc22d6e116b724a93a58ee7e4d49d8e6b74c8b71f5630f08b74858ba61e1372925224f3b1ee37a968b709760f2b)))
(br 88
(k 8 5 12 0xa122e21b1937ba474a641de21f231ef33869dd322470743cef0ee4b6464ce3b0d3eb2c4f8999183e87d4f87d4ac8c20cfe20d0248d2b1774820d1974c5c9587bac4f90f08f3fc5e4a4948f1364f92386840a362e838392f0838c89fc3d2b2128e4b66a3ac9689ad967eaf91c3596fb08f3f8e1839d60f61f5030714223d3e95932252ef252813ec954627c4083a9453e830ee119919fce14181fca2832991efb04f194ee9924a496521dc9f8e9f59703)
(k 8 5 13 0x4094ee141c4bdf648c4c9c32183a7c25f357d83ba663a20427b3f9abec26a779fa66470d2521354591738a65562870f27699c35d641c3f8713f5254f8fd05d7ea2cea494eb22c9a9d61c4fa27d1729408759c44f9d68123a41d413f88e9c66a1334f9c50d7ea2d32a381afc22e817f92126a3bc361e09fc76870f15d458a79188b83c34a1bbd9656c995fd2f19743073978a9c75d31709189345d16e98ec35d621c43d0e4a57f2524a29d0e7b11e2057e17f1d0f6819286d2fd32931250a192bac990f6a740a8c49d4e13d320698e902a711d4487332a650ecb0ca2d8469348692265538408d34b47c895189ca9ca1a2453ca437907a5a3e420cb2524a1c438a3c81949a41cc593486d11e1b4ca999284d49f5b2436d08fb28e75d4e436c94e31d5fa2e06b7)))
(br 112
(k 8 5 14 0x13b10238a369f11e5d26e9188b116a79fa1c40d124648fa067145bfc598714c835c7c22497a86ae9ece32145c1c0cb214c83ca65022644ca065e15b97879a1a470f10d4090f54c254a998cbe6a0bf0d91bed5641c2b72f4643f5131b9abed3e09587a4c465ff0321e9990f14987ccc57bee1a3ed0f40cf6083558994997d52206fb4ac8c4f8fb97a4625e91bee92949232a49f2470f0bb4990c1d620e30320690c1c8d9fe2261eab12341d5248c7377887819948792327e8781a9c48434e5f3f46dfe0fe29cf73f8188d943979de1e46c4bcf640c97b4ea72183a2d6e22c486768d8b791a644c9390f2994f9292c56f0313e242b7458994ac20d3f1b9d89991c1d66cb)
(k 8 5 10 0x43c8e90f4cc0ca0854c750a09f3fc6df646d0311b77a7c24cfea94cc8c26454bee37071f626e0e1d31726a4d4216b7438bc74153438ba6a991354cbed56bf10751838a2c24d460938e9c516998189493f231022348143c0c112ab3989a9ce1e1fc21e627381a64a9926236efa183a4ea4642ca1d1b3125229d0f3f81a2d9627f2911281c7c8190336c7447596474e24fc44a067283c848d8979ae3a46d232369f9a822e3a711968781845c04474eecb12f2b71da79c481a9e10728b2e828990a65a6b7))))
(br 134
(br 97
(br 154
(br 141
(k 8 5 12 0xe1039a1d4e5fa641fe7e5fac4538929eecb21536264659b506a908d17e991ed6e17e990995fb3d528b032dc27f9f87b679170f68eb3e1e264a8a97175f8997bacc8e851a9e4607e8cb3d43a344e53610e9b5bac4da2143794e8109b23e3ab1679642a51647846aac46b3dee1c24fb3c6793f23519c42dc4f9a51a21c8e86953a8d022a45261e8b16e8708b55a8dc222c3f96e8709f7da8c9b90fa9bdc5b8b787afd3289)
(br 151
(k 7 5 10 0x2252b0a76987552d472327227c1d5c2d3a582c4eae11c2d39f8a723c7b09a8914e28d121c4eae193bec0994ba9c4b8a967a6c459694ca2666f713623a9733cb24ac37a6c3dadc1ac9e8ca56a7388a73843dadd1212e4d93c32d2e32d36650409b4d626446a150ea71ce4c497b7cad520a9678cbb1b844789b9289ea32a965c7432d3d54cad170f)
(k 8 5 14 0x29e7b3f1621c4ea26ca31c5c3031ce5897e8c8b1266e191c3c54438d66764de971724e4fd5b8e8f914f1d8793f4ce2e39c1ee5f8ed6c459ec39e3acf26649df6f951ce43ec753884767ef72c4ca09da0c8b549957e2fc133b0bdc4190f45afd52651333294e71b5887a6c8b9221bc3aa3b0f4dac443c5888b4c86d73c0ccabf5b8b71f2bf2c51e3e447a7c4d97e8151c9454a5627e9b27b274ad0228c539472b70853947277d859ced2b15659a56e721cbf878651ec67a8cbf8bbf41953d2b33f8189b8784090f58a6c9394729c2cccab19f826e073f7b93b08cacccab187ce63a2a491923438b31b56213d93aa5f633c6d87d847d9c5c2cb)))
(br 146
(br 142
(k 7 5 12 0x23c5bcbc9896b21532f709f4c873c8d02a326616e4796672b113f27ed38995f54c55a8c519230b323e4e9381ac6a32b0835986f4087cadc2ba8b51d520b3458a30968b98d2c24d66855ba641669308736ade7e2dcb39cac4ca2cc24cfe1669314a648f102a33eafc7b865aa4ea2dc1ee1e28dee146f780cbd0253cb2aa73f43c5b881cfcb349ce5629b)
(k 8 5 13 0x83cbc4bce31705face4e2fd6ee7041c5d5222717046cfeb78ba456616620c5ea2051a6d02e711f172c8e711f170b373895aa4d38b9f69ab112b4985bcfe4649ca3cac6983db4cfab113b938b199a8e0e0ea1d60ea90fe11e7f3e88f5fc9c10a7d5891ed313e47a8df649c2dca3a5875939fc45a3c9187b48d4e34d621171729d6f3f14b29747b78b72465b99e7e530a3a5a662c67e1665d9ccac5be962de7e22c47a5ca3a389f949a9a8e753eafe260cf28d37331521eca389d1c498a983849c9c17e8b54c1d9e26d1351cedeef9))
(br 66
(br 124
(k 6 5 8 0x53c3c28c9ec4e4efd0b19984ed6683146719390f39e470708ba27310d389c7445c4c8df1d89ade7228c136b33dc8c9fcae0f75)
(br 142
(br 141
(k 7 5 11 0xb716e1cd32b316648d32106b12091323425a469998aa4096a94c859ac4827d151a389b9185194c9b409646786f13ecf2cca60fe4fa8e46710bf5b8559748b27dc28909b678bf44e622dc26d9ea9458a945ca7d4445a269388b5ba656614f4714f230e4144ab19d4e812c88f14648d9e59a6ce2116a316e2dd664fa65136506f5984b4c85b8deb31525ba64ca256753885fadd1355)
(k 8 5 12 0x2cc408bf44844a8ce303071598f61366b21d4f0f12b3f8b34b88d162759384096e872c67e07b4da333f0754db3dee3dc3f9533d10224dee9b87b2c3dd961473b8b8a316e7114e65c3c588a7438b11669ed1d973f81838a042c8e28d34c3d87159912b789ce4226969f8a99182ad175b1c256da62dc8d45cfe2611a4c55269cedee12ea709b539c45ba2e1e4ec26d5323123538b7388a71964f53353cfd521ed170f1369989e8a907b40aad36cb9fbdca9853b4c5fa044797e44a2e7e2de6713b289fb2c24cb7b48b79fccc9988b2a596f7069a5e6622c812dd599fc4eab2f))
(k 8 5 11 0x16eb316f174c4918fd59825a0d527d0d220d23ac808db3eb3239ed956622e20e97d55534d3eac4459070a367aace222627d46b744893a0e58c66aa0e30f22622e1ecb41c26d9e22465b3ee213689aa451a7ca71bba8838b744d2499843ade3731043cc637758b865a9c83b4c69c6c53a06463ec9b2268b0974d94f25d4e2dc394590720ea34f9c428d134593e890ca2249fcc5a626cd329d021bd074f8a5c5c55c3cad8ab87c6c8788998c4d177511243e4226c4d946cf099c3d4e97408a39f48912e51c1d3e4fd331564cd6f0f0f71345d565ee1)))
(k 8 5 11 0x97933651271c416f6189bf45996307b288990f113135ba2e5ee109722c2cd5222c89116b35b843add631b4cc748d96e136e17e889a5ee11331d65899132b720ef905fc6d4b4cc751609b519faf926220c47b2e9b1d2c8fd08b2324f8eb2c7e91d65936ab0979ec29a4251c1dc225f191ee3ab73883eac44b90f678a928dfa0b6a38394932c99132b113620eb7459944ce0e7197b84588b112e459953209b7b94cb70de116f74dcbc1bd9f1b38c76aa75))))
(br 103
(br 154
(k 8 5 15 0x82ab2641cdd623b334da3c13926f2547c74b2a3012aab39ab241408ab589fa10649536b147881aa4894c88126546bf1462fc8e91248d4ea38d95729c7114e112a38b8b123b3d99c6c4d8f9146995fc95d61d645ccd4910f45a9d5908b99840c8d4ea32c44ee4abf81adc7e91d4c8586bf7592892b9c92c75160a747dfae123a47dfb4f0b18ec94f62c458c96461ee1eea38ec96562fd591472307351b8408b8ec3d7e7ba64265c22092ab18dacc8c8b12c90f28cf73884dd625992858c0d0f146710b781a9c57d0e21e73588a74a92f38ccc4a8419dc54a3c9558bedc2204b107712f6b7096b28ce29913d4a8af58bec408814a86d43a9e46cb)
(br 142
(br 146
(k 6 5 10 0x1332a2a3098ccd5251bac8da56cb23695acc26d2b256e959893c0d7e93146132a35989590a4ccfd632327258858c6e9e3aca31d246ceb519a437ac5361463b93649e66eb26610b3f98c0d7eb7)
(br 66
(k 8 5 12 0x2ac23e2e0bf4748cfa9f0ab1f523659dc818a38b8a324eeba3926bf08b45c4ce1f237490324624cef9f8710ee55d5ce909974a4eab336589b8bea90f26f08b7bd1c7793ba78791de54a6487a9ecb238dacc91923117559cc29cce48d4f11644a664258acc4e5374be2ea38d853ccc53c8c4f6662c62e4ce46b32462c666cb8788724ea31532308951c5c5389bc84779329ea9e3610e1dcdf3dab83b91638845d1ce71baaccdd619644a642cc47a2eda4f54e3accbab88917f57aacce06b7)
(k 7 5 10 0x8dacc25e8b51adc97b8451962498b1206875b858ccc58c3e5e2cc5f962a921ea7d643c88b2ccde23caf58ade369916613349accada66b7458eb5884ce1ecb2b31b049ade1e2dcb199bad32e92ae40ca338a5e28c81adc2de669b24ebf8d82c4ee6510f97a2d9643c9f95b99baccb08f9b9239fd65d221f2f0ef51a074f1560a975a64e9589262c4519c422e1ee95bcceaa75)))
(br 112
(k 7 5 10 0x59459ac408b5bccd972f1f626c2467796b2c97877659f56212d08b97d5666cb25e519c56e750511f7553e83bc3c388737788951c6c538459c41ce5f5599b2c2428b448a791c0d6e8524648df612341bec55c6c51c55c8df6cb58845a46cb0e2276fd3e9338b93345c1c9183dcc62e22c1bcf717b2c6d6695)
(k 8 5 13 0x8328d2f24a49656b31311de7d4292f3a64b172622dc6f9283eacd0b231d6818a32cc598b3379f5322061f5662ce8f4d928a39782565a28cb316623d47613ee4a69077a1eb34291b1defb92d344a8951525baca5952ab30b75950aa38d8a320c9575d662e09bb0c94428857d859a1442bee7a0aba7ccd3f077998fb9fd864b65059aa4a7bbc518a357a6e4a7d0cb3b84fa7f2d749171f50a1562ac32ace3683c5d2b5991ac44a8958381a4ba4ce9b0703ec9e9af792927027c8151c9d7f2575857c9449afdf6f9))))
(br 91
(k 8 5 13 0x47481a6c8e8e940acc92892c4d1b1d6758ea2c236a314628cff03a6a5e44c22517030a3ab9122a32532bae3a9911e3a96247c4bceb1d4586b15681232465571d53b4c92a1e4fd4713252d3928a2e2608ecfe26a71139c845226a79fc5c83a2644d1648d135391d13383cc62f651d73522607789a1d1e20e899fc599ec97a268b03b9ac8b839234be26870eba78bf2c67e25a7f2c2bfa594bb7c5cca0a28f0ba28a8c4c60f2f1179f8ba2acef1338c95a6f90b3398b34583ca26b308554c8d4e2148e845cbe0f5510f4c8a791839ac5673599839acc752673524648c7981a26a71668390a44d2f2665b3ba2ce245c979961673389a2c1ad0a1fa7f598692268545a9c4588b9d8a740e6a27c8b9bca71465391727f2f89a2d0a8925e4be3a1bc11f2f83a2cea1cc8104b3c8d66f27697844c4e7e44e668b429c5a6e1)
(k 8 5 12 0x93083a0d0a24cca9912a2566a12a69a4d2f0772567f353d89f1473b8387d4d449a5646fb14e12b2f12f4b835a5d3e2c44fcbcf73512a27b3f3dc8df6af08b99a3a22d234a89912a9f045a4cca08b9ea4e66ef9aacc75a262cc934c8fd09ac9546d3028e8f273ebac69932494495271724a9acbd46fb4f841a6449a8d561d6a3113558eb478b3748b30ab92bad471d047a6e4a2ce2eb10eb4792744d46f920e4751620ea38d92524af989854a4f4d07f42d64939531d818419467f236a975a65cebf))))
(br 97
(br 154
(k 7 5 12 0x14f17156a304bca4ea43c98846d9e8b5988f0cf45c3e071d081c749ca459e46d67174c9397cafca49173e546292755f8a943d177d8f914621d7f0315270c6c1c25f1d48b438755257f0f9884a4f95f843a1e98c7552751f222f2f28e3a8192a8429731978a31662ce4ebf818b38784d2ce2f01)
(br 146
(k 8 5 12 0x1f48b9013eaa429693388715490f45c5bd9433d4e41e2e5515240ea228cb24540897aa4e717e2de9e2dc3eaa60f173aca414208b5f92e07311e6283139591381a5c439035fb3d5227c932dc5bbcc978719588516e4c6264c4b781d2d7ea94c91340c43d2b89acc3c91713679aa65e197514e4a08ab25ed32b89cfd031d17e0cfa5afe6228c5089b93afe7249c7d07fa9a1c2994795a8c2835b1474b2de06bf8b9612c2b313b48a8426e4e0b794a6e7e1c4a99743887550a4d4795afc49c4fa8f2b5fa8e0e1665d1d45494e5305d34a92176732b1670715224d474592ebf20620e8eccc53a5c5492b41d025b93e7e1d48b47845a1c4792e549d57ea113f4083aafd261fc49afc8e204451171d9c9f626f9)
(k 7 5 11 0x3841533180850aa5c31d20e067c7552658c814d2d89a3aa12271908138828626e117e89c75532b0e198836a84808dabf116404a14387d28433cde715faa63b03aa9d47ca3a25cb38c840a62e10a1465520a30a953c4e56a140c76aa85)))
(br 95
(k 8 5 15 0x22c4d52aab08b81849c0e0ee7074a2d124d55627d2516e2dd13037382868b28e4b17042a2e6216ea992c0d9e2ac22e06e70a97492524a9f5181c6671926a1f47154c9606cf3ac7410398cd51226a895585f152495353894c9aa8c92a52153258b8899aacc9a8ab24e2efb08b116ff9892924cb28a98e8b328c1562e9f0a3a59518dc766a7192c0d9e2148ec942245f4590651c6c748369171d8091d92c0dce991174f90f55892c5c41e4a994982663e09f67a2c19f758ea666250cd427e3e5d62e9507d378a327e1165da5a4f170289f6731d4993f0fb1d14628d261f517174f82cd267d09f8f91fad8348fb6b9f8519a4519c4519f6968b67836a4c6f5bc960605bc96071d12a2de4b176981bd174a89324e51a5451845a4ce22f92aae26f9)
(br 91
(k 8 5 11 0xa99288b2354f4b81c745991726aef5182a459cd63731465e610ab321c22c3d91d0a47c47697319aa8e06893a4152a1989035987790f94ba59e226385673f10f3522610f1d1e5024d51a1027b0f2476268970c0d4e2248fbcce10cf8ea0287092bce7e7090346c4c2cd295261e19eaa9d5fee945b2c46d1226b3326494c1c9ab85661358da244c91b26a70cfed6a71ce7489ac6d134106d9f899474e973c96060b38ca1480cd5258b840c87123173dc9489a9c89a25f2d3)
(k 8 5 12 0x1271d262851314283e63f319a8f913229cd43ea064aa3079378794d67a1e5261ec49a2c2a9bcba4a41233522e5d3dc7dc245c1be0f2523e929de1e43f9126f9e9ed029524a1466512a8b8fa32f324a0e64591294854c962ee937a6a0793da6a22e7b2ea55c2136839072ac557486f0ceab1767a95045378590efb2954b61bd2a518953a6832524a45c671419e9bd2b3540c6c44df62553e12a46e6afb708f310f4acd59e0ab0f6a4c3dd32521e8390f53a549293d9aa3a4f63289bcc4984ed02451265d4a80838fa559f039ab8566cb)))))))
(br 88
(br 116
(br 130
(br 91
(k 8 5 12 0x1373f48c69c4c898eb24691699bc5f8cb3ba64849a6e502650987d0c4cc8d9624a650de1be12778989314c97c25d6ef0d391a4e49cf33ad1309123443c9b9fa059f238489108792e76659dd3244c84c3c83a268eb4c509277abacdeb316627cb37a87709f47bac244e632ceeb34c8731a61bd3626e7b231765f9234da447a899488cb1970f9eacc599367a8d34889b10f9f9024fbd4c24f49b244f5379ee4a0abcfe7b2503facd972728f230f64b46d91c7e130306e0dd023d4de1dc3ba0443cb66f4d85253681255d65f88f8773f8b38e9ac8191d3783b9541dcaa914a9ec44d074abada717)
(br 105
(k 7 5 10 0x3bc2274721a81c8c9d9df3d929ec5987b123379de7d36a64839d640c9f13e833e903929478b8b30872067e7f06fa0bad0a40d1722f011d646d1759d744f8b3379266d4cafc598ef2cc21d466927244c77c04a71d91849877c9477c76467707b4753e0f66d91acd3220649dde6d09f7392b77c544aa1a29f2777bac4f5de47cb49462f964959df1d928eb1564393e3fbbd03a7c8cfacb)
(br 101
(k 8 5 11 0xcf24c678eb48cb633c7599cc29b0fe5789b408eb49c9c3ad024950949a7c759ea3ad2691848d3277468eb2046790f91c953612b67c964f0d0cf8493228c7f887bfcbe99468ff2863cd4395c24feb31250ff274a51f7991f0eb25a7e8e43c849fdfe07f598b34cbd47987f3da6c4d8fe095a79fcfa0da7f4c87f84d449e9290aa1b4fb3d4ca132791c0c49c87a04ff51a0619e4fbac9e8679573da5a8c51a1f1d9192740c818b6879f42ec49e3aa3a1b3c93a06b310d3e83ea8e0611f3d87c8e4a474519f48ec34ff0fe1d67d036aee771d87a4c40c28ccb3dc2813ea39ec9e3b234c8b312714d664bdd649d9e8fa041279eacd15a192f75a4e12ef)
(br 93
(k 7 5 10 0x10d40c81883679d6205666f1ca20566146e5418eb4ac248690f08129bfd660ceff10f0a66d7fa5c1fe5340acc1bcda478ff2cd472381c944756647506093519b4fa47447e530309ea526d3ecaed644c4f63e2543791549d0e564723a33e57398484ba76e727eff14725d5625ea3d35271310f1573d51d4d3d93d4b8a367cae4aef)
(k 8 5 14 0xeb1ce21e850a70349acc24c2052f037988175829a044ad0a932068b9bd667f0de4a4a604194cdb037290320697206eb40881a368b917808930932a9b424cfe659294d669b0ff5187fc5c8490d7a9be1e29f172135126c51bbc4d816cfe67878959371726e93c2546b3918e512a29a6c7291e23c72a84fe42450a4f254da8c1a6a20d2ff2354349c96a6ea494e2e04f542ff36d25278489b1ca7f02152aff3fcb414d361fe134937ace360969fe4f0913e51896c2566255372b09b518518a391a6cfb0d7984da5427c4192a9b3ec3426d2a2044da564f171024183fa8d17918951033d03ec8d3f4942bbdd6cf)))))
(br 122
(br 103
(br 139
(k 7 5 11 0x11943c43c92a8c298531dcba7f4d84d91aa3266ff24f0f2d82e9ec3d96c408813da8c4ce527f95acc48a662455e21b2711e4a6a2a1894acd2b333f83dadc949fc2682c9fd062846512d4196e75c48fc929061ed6e1a4fe0ff3359d744269650e665064e8151b6c26847d450620e8e246831067f4f851c9ca10b7b6a6c93a328340837d449b2dc20e2a8ec3d2aeb)
(k 8 5 12 0xcb2ac4b53723065c8cfe9f10650c41e66534d8a308f4bc8c83ccc83add76e524e51a564ac3e92b332670f1274fbae3a09b49d02a3136bb0b75dc1c27acb4da4e2056f0f13f27ecb4d906137334a80ea839f9fd3eeb91c343fd228c9293fc99a827f93343420cb286a663b0f65826e1f4121e1ee32ff27e8aa0f2922a3dc3fcfca1ccdff1d958a1d94852768306f468854a9542657683853425077bd1ca185d14d3614c2de1f592d88793673518519257bc64b733a04958817f90710287cfe1212b83ca4de7f91acc49e6649ca4a3b3316f419184fd3641c8e124cc2354652d333fd0dfedb))
(k 8 5 12 0x1291172655220536b325222f2516e9693446c8c9335748a672959c0c8e9239284cc8c839656e0ba971f4b74a8418419664b195989f88f87c942663a9fccd072cd52bb28624b0f8190307f4caa481ca64624c8dcec4adeeab1462369128c9394984518a0cac475533d87a6566cb1520bb178a89194141a6cb71099196e952664ce0e16cb713f41a6646a91364a4ee16448d32a941acd7610f4ca12a927b0d25e0fa7f4f87d5492327c3eaa4bf1514684929252997f86124a1cc779590d9194148e669987acd96e71069493716e912bc99a867f8b85b8833fc9c204831033354933434ff1b5991b253034b88346c93c743f93329758b311e8ebac10947bae462468f095949ee06b75d891c24b307f152998dbfc424991327f91c0d96db))
(br 114
(br 103
(br 145
(k 8 5 13 0x22e77a8441847a8e1a10697142a387b6c338990bf0927b2507f9d84b4adac398ce379344f832c24ff3f42883a0c1a64a36d2b849fd4220c4ad077bd1c398fe14c37a1492cfd531b3bacc21e5f20cee053929dc2697d4209a24a4d4292a775486f244a377aac23c6f3b881213075baec2365d37887298409075d9a63e3bcaca122ce771b29220e13071025dadc839b68f3b851c3c87c7441d070921e3bd438ec95429b)
(k 8 5 12 0x11506f4ee1f2912527729879338ebfc8387b5987f91d84bbd4647d0d41c283098f88347e3aff99aec54814d553baa66623473245070738ec3e860a69b0eea1829bfd3623ddf335d842c248abdc3786fa1c3c9585f3be7a2b2ef9c87f928771fc4d94346837d0cfea18ebfc3f8a4bfcef295991d4947facc43e2e599fc24a8ea848f7fbbc8b8a69b51c6c4191b5189547e6628c8384825cfe54c6c1dd173fca4548bb41a4b090b347d5225c41a8c3793f509fe871d7f89b0b73b893abc774a92708d92adc579ed367324a4f49bcfe3a24a7794acc429424da8c9491f4be1226c4da049793a0e1edb))
(k 7 5 11 0x143332a494c0c11d37a15520ef295bacc1df1b9e91b47e824cc2ccd22ce66ef2de5229e40d6e06791a5cb6c6d3669928ef48c9596691a8c2573d8396733848ab2569986e932564d8a126c35aa6471f8eaec4196627a23c83235b83fadc99c0c1cd02418a116e45081c9542533fc5c252b7998a1abc20c933fa3e6d8bc548d91d0b7949861eb325284a5d7edb))
(br 138
(br 139
(k 8 5 14 0x1010fe41dd6950a92e9661b49b15248abc20c0ea5d41cb4959274d23f69368930812fa0d0199b4c4088173847e6653b48b32dc6b4ac21b651a65d166812bc6cee7f7982de1b27122af16649d0646c59c9d3386859cec2dc6a0bab33bcce027f24e4291e167495bc3db6bf04aa6d222a44da566643e464ac95a1b271335081fe7650a560f1b21a256b243493a449289296d36b791c3d6654426e66ef20c3f93b9393705bacc47a6cff491df4d99c3495a6e578af26677544a6c9e930f6d85591f0811fddf494d8ab29a9b86ccc1953e3bca1558a112b2d4a477a3d372315e0ff0d12aaf329294da0dd649c3d91b070fe2ce4e53d33778ef4d89f84a1f230a10fe6959adc4ce3e95811eef99d849bcac57a6e1a49c3f8fb2b15e9b87b6c8387b3e92b43d07509060fa739b439e1a754da0546cf)
(br 109
(br 153
(k 8 5 12 0x73cbc2a55647c6c15980a3a754a5dea313ba482ae5f3dac855d663a1cc49a4e779489b1368e89326e52ef12624e766d3ec3cb682d8a3919d49193f2dbce1207f0f21ea31ce0fe1e930e7499b45b3e9fc4991e43c29a3a7511e51ca5de27a8f5baec12b3fb2de623f5923e6d13625c872f7790909bbad1f491de42448cea7d3cd974d8688ecfc408b73bca4a492b1dd2a2dd366f24e0ea7328d367d87b3c25af392896bce1a4a4939f61e39d1d21e9b23e87ade02bf)
(k 7 5 12 0xa34d9a43cd493ed345f8ef2ee470125244c5fabe3be27293ec3c4192b5f8136af9293d65c9e9a1564f5d71f0a33a99e32d4379c9c659de152bb152cb3acae3a19f2520c779f42dd2b40a54798f35f841bcd9f5727a8989f8d81bafd2e6d0bf798ef67879b3cbb3a94344d6e91077cf50623f2b5d8f320d7eeb9784da367f28c1bd6ebb09b928cb9592b1368375b3e4709))
(br 121
(k 8 5 12 0x2044d8b7738f765c249d9972507d92867a6c5364ecb849fc679236592f33c97a46cb84d5c3ea0e5352520f5984ccc8992e5b8a6b2e4e33e46197711477b97f7b92acc5f8b7147ac8cb9fc8c2f99e0eaa965cbe121472317e1233f91a5f0927e4fe9e89869afc9197d364a4244da129503723d36658bf499091fccf32e8e28f095b9dc658cb9f8b717e9316e69b2cef4d99c343e87d43451ca64a34c7ba53255f93306d548a9296a7acc7d4a64af712a2ad529187f27c5ae4e9509f1d6b2a98ec25972b)
(k 8 5 11 0xfe9f05fd0e568788d1bd2b2bf0f99acc5184196665d0ca392bbc32cb7878b319628e5628e36ef065d65de236ef59aa6131d032cce69998cb196a33e8535df33758a91de1a522ab232778a9b1acc27e56292a177a8dee2cd0d167258788526e55e4ab310a26d6749149215532b1964f88d95bae13231460a377c3c435528caee460ef91b2da60bf9da446792227f233ed344fdde26e1b011664be262ccef91c3e4a19655a0d1326e4bd4d146bb12f8d8a35da1c5d8b3ab93751b3e1a04fa0cfecb0ee59aee7f2384848d766585d97f4d3ea56a920e49c3bade1e212a96797e0b78790f919867e41e56b314d5d8bb80828e9acb43e460932ecfb4d94bbe66e7))))
(br 103
(br 145
(k 8 5 12 0x4fcbb8eccc14d022dcff091b67792e738ee1dea3235968f077848a4c24fe0bb97c26321333f77a0c25c308d612205060b6612a44645384a05960cb4ee3b3377a6c20861468ef8e8659dcb310920d44425023ccb336c52612cba89fc558cb4791b2124fe3b0f59aa4266a307f99a7eb33488f8ebbeca8523a1d6698b8b726d1db2a5477a1e12e77a3db60b354c3d562dd7625c8f234b7266ab0349fcef2a636b32ec39dde2147f5988da351ea3a782ed2f51959574fc5196f0f1e7331ce7991e29a5c58d1f52666ef21e28e2e55e7e2832d292efa7c6d3725)
(br 121
(k 7 5 11 0x2de3a99043cac834d9513fc242de3a46c1fc4d96d972b848cb23a991866611adb12e1dd6e2de3a9912f65839cef1941c26ca750be1d6564251d469370feb30961f68e468811f4b6cb54a148e8fa9501b765a3d463632ca6b6c3b92e8d28ea92dca68976d96e9b998db11e23e5640a34b72361b74196a6d4725)
(k 8 5 13 0x49c4d89721ccc07da4c9ce6555070f093a8e3e1f61e141acc3e5614984d94212755488f4dd044089ba0a8e36e7146554e78789b2ca469373312db28526a277d966687acc3e8754da8e360a4c6d667f07d4180fe2dd54d33b59c3c87841a6e4e3be3625b2549e56a308fa48ef4287f1de7716e3bd468f0ef3aa6eaa1cc7d4accdb614627e5a8f13e57a0c7789b418fa26c8f11eb7349d428d1e1de9f41a149995996a55d71721e49db624ecb7582ed0f6dd4d060bf1b4ac1fc51cfe8595854a143ba34879fe36cb1173fa1e1a52a46d0f2fced6624eeb08f6dced2b0fe5b97d4646c5592aeb0ab75976156eb2ecbf3b11e598fa4948f0b28caad525849c8e5de75b2c879d63ad0f65adc4a84da562e1366f25dde2544bc9c5d92eef97b6e671d)))
(br 109
(k 7 5 10 0x1334ac77a6e9b252268192f93889cbe1e24e7f08f8487f4cc3e467b04cade1e133879571d24b2377879c24feb3039cea979793315f251d73b12eab1d63a1d47b2556ebb1e64c88324e79a148793651c69236f33fc956623e9b2dc93c75d6bf)
(k 8 5 12 0xeb0c280859c5cd225aa92029b848299fcd38e847c7475cdc45eb226677553a8b32321f6a6eb1079987d75b4c75881438b3499fd0a2a3034743f9336982ea053614e9a9725626d2240c8da764fe9e959dcfeb392afc4248ecceaa2dc9cc764a212751025468f252122447fa39091372540cfcf6102254db3f24a1fcf7032661dc8d35b4e461fc9549454889a57253fbdd664b41fd26a3cac4d91f4f89b2569faa9d44fa7a23cb3359022a68e852124ce3a9575b2c9d8ea29af31028d8831b6070713b1372581acd7e25451e4b4d212504205267f1270f4290f4ae4a27e4da8f2536c8c4890a505238492744d2b92acd961de9142484896a5e26ca912e658a928d067791c26ca750b791843c8e1e3ea543e9094b881ced661dc4050ed30973786728d0e9b91c9576e7)))))))
(br 114
(br 146
(br 91
(br 129
(k 8 5 12 0x1371d2768ba84be93934e3a951a64f48dc752a254a4a524a67b3b4d83fbd4ada54a32310f4f5421433f2991b147896d891424338def5194469ea8f619ec14335848bb9dc1c2467a0f28dca53b5f85b0919da6625309aeafdce2527b1e42527f7a96411d3fca5ea6561acc4a4ca4cd1e2922565269143093d84896c48c6cae86f8d9fc84939425fe21e95949ed6614c77ca43da85464e5092728125416e668f5db3c3097b34e3a0fe8f99f09408912521fc5b9ca052af9)
(k 8 5 13 0x1cc22e7f49bec43c84c56664243d4cb153e4e609594c3d66db09ec25422847f90d4ee7f1d21f291fe2361e22aff21f3d06954c1e3623687d0d3723598a325248e1228c4dc8d1f8ec3db6cf07b4362e08f509eb2107f99f0950a8e3624d070abc752af97d901127071079adb43fcea6792a8f89573c2450a1a12aff8fa771d9987b39cfb2369f8a326e2eff0fb5088ba84db070ff50887266036d1331cf4d20ecf508754aa1b0911f126a17fc749f8ff11e5f358fb27effab88728546f591aec1fd524767211e997388ea6cb221eb30bf8bcec26e460794dc3d66e78089b253151260ca69236593f856c65519ed372307f9489987acdeac30165664a9421075f91b50cd6daff0de869fe0ee95a78951bc9983b9cd21fe7c9948d87b9d9ce86acc7f845c439f71b2d8f6ff948e745df295488f9077499f62ee3e50bfe3ad3))
(br 97
(k 8 5 13 0x8ed84fea912225d669919e23e66549321de4ce7e9926c279328f91c0c42484bbd3226e82e71ce39c33e83494d82369f49081d44fe52537410cf9cc751e590ca73841cf56636c1e4fe4e62e36c77c8cf70321205a9d9e4870f2329fc84c54dae75183f8f6db2664b8ef0fedb26e46e711a1b67f4b8ef53c27a6e470347c042c2b35483f95283156b39a85f0a24f33c7789754c3c7790fa08ef94855bfc7f1cf0f2f81f70f9f9b67f4b91743d9e59039bfc8d9cf0f41884a0c999263c93d9aa830f32acd3252529067468ca7b03fc8cd24090f1fcb2cf518a0ca49189a670ba252a311751cae46ef12e25ccf2e8cf12e4a4f24391a6c24c9499f234d9f61298a86957e46516d846d05692068dca62e7f07f3989b28636e9e7f4b88bd0d298a8998fe9945c808794d865252797790c8e9df479193d1ef5)
(br 103
(k 8 5 11 0x27c54942ab27e1de953491d28612b309ac8e361cd0f2a556122f912a4d5671b1028bc0cf7071de2c877aec3bd563bd76597a8692465dc74a19610ee59a39091230377bd566991091238486947441d3723aba8445c9b9189b137071feef99bd40baef0b2548697796e67035d90d14320d42ff1437fa13492664b8999cd361ef231ff333fbd4999522641a682bf3fc0db68f23a106ef4c9491b6468694dd049cc74b21cd090ef2cca42edde17681bbcb299212329234a4fe27c5dccd2377acc12377964a68f1071a499a2b29424a69b7a8f923a34840d1e597c88ece481be4ae530ef1b823e568d9fc8da56ef33c2542a3)
(k 8 5 12 0x14335349f2d30b241dea9084d4e71069399bd408d41dce4d4ef7fa0dea5959a644fc8bcac45e2b237a91340c81aaa87ab91b26e420ef524f55497e6626c26e9226e065b1fe45c952dc75f24cca96da3c3d5095087acd47abfd0e1651e252e71170da2599ca6ff4d84cacc86a6659b9ddea30b3425b623a254d2b304a9bd66ff548b369869bfe0e10740dfebb1ea20c81c3d2e7cb6c0a245e3af94983cbd50912989a06970a227f1340e3af96d9fc40dfe40cf96d88abd5171f2db27a6d1ebf))))
(br 91
(br 128
(k 8 5 12 0x2a49599b6d07206414fe36e6639c998dba6ca612b30f22869a36c9dbfc26e767ac5cba1b7092c21a49bc6deb173d92141499932e78387b0f528a3c9b1f647cf58bdd44251e26cbb4d09b4f4de142289a6da26f4d136a384ce4818af236f590a6646bb2361dd322cc9973a0a41c9507b9ca85058bb4c3d479328236f527c5436dce5b606a78691642ed1b2ca65eb23478650791df4d2683c881c5e9a4d279ed3649c1e5370309b918db0f21233d91cecb21fc3ca669ba1c3c415292c9363fc5f3dc6d66c3)
(br 122
(k 7 5 11 0x10d186e70c33aaa49199e908c30b3170618fccf8ad24d2207170ff8da2afb94894a56125d137208bf246b30c347bec7da56923ec3291b59b0d52166db11e59b0c819b6cf84a14619767787f33c5d91741df65f19eef2c91b11b42bbd6699)
(br 134
(k 7 5 12 0x10e97e44456827913f2cca63ec59b0cd3390fe266bb4787f21e40cfe8db0d66a909e5da0e6788e8eecf59a6421e6b6187da4e0e678db1cf2f2b71b14fa6d245f2ec5dc1c40db6cf47852481ce50ec322e3ed33a4c8c1bc9b071de1dea4c8ca49df3337b3d36591336d97609b67b6c3d8feb3077738348b26b1ee0ed3378a936df695)
(k 8 5 11 0x1fe40e3b390e183be42ce1e4a6062a60e206db0feb308db860ed3999bc598bb9cc244547f5489120e81b85f21f2d342884904126878e96672fb0d33e62a1670f20b030f98acccde2cc918bb7fce61234d1507f5988507535ccda66f2365dc260e05990bfd23252f91a66d8932ecbb157dd241f307aca3a2cd0a23b1b23b0306990c1e7243c8ec0c81bbc255670737907384698b92346cbb1178d897c6e92ef22e4143d89197e36cf59867cf5b6852465345f8d91b4a9170a4b3e671b77826ccf0327a40d365da36ff2364f6065d9ee3f398486d09cc8d77094847fc541e449ce4ee6d8791a747425f21f31d0933ca46bb70cf5f6a1))))
(br 131
(k 8 5 11 0x1fc69bfc3fa2f050fb4988da2f034da3c7c89ca42126f551bfdf63fc2ce3e7c9017f8ff21d36a3848f53e480c84869ea5088724d1e202ff21d36a3142519350a134c85a67b8b8418479a4b3011521528373bd532bb05d4d8bb2f89920691c250628c5586f4d9a4b22049b21e1fd4791acca38834ae462cd1784c0c479464daedea08dcd48dcf48da465f84a8c908ab2ecbe46c850bb9184d9be374d246559765f84d24408c28b88bce48b903031eb2384a0d421f2ab26c1cc54c8d561a47b599bd2acf)
(br 141
(br 76
(k 7 5 10 0x8739c43c695988f81887a3dcec30f69b93b1bd0f8e90f9192147b3c77a46549232a51e40cdb2762a4beff5984d48d2a61e831fe3de1eb361bd4235ea11a54bd51e4a47aa3d870108f34847c0d8630c4ad86488c373a3e1a2349711a4b8a93bdfe8f0ef235feb32863f88d1fcbe1fe6d9fd2e43c94a6a4a535919fd1e11a8359b0dea59)
(k 8 5 12 0xe70ca45e12db1561cc399fdb643c254deff59aa43f8791339dacdfed30a921f09598e11561fcef59c2542257493bc5591d59aa52acf0d32a57e11d54ced660be7f07f8493d1177f91d3fc55528326601be7a8354c7676b37ab0c4d884bd44a8a1bd62e7f6d881a6c3fb6d2e4e446b6c7f93977834bd5c3215d8bb09b99a06266bb77a84165035d8956d8bf0d6783f8e13493c279133492303082a46739fe4e5903dc5cff01045d3648cff43384f21fc70974d208b9fe2b612cbd5868f0e18690128494bd4a62844051791bfdf63bc599b7011b6f50a4b865e778ef1feb310197937239ca8612434468b2f521a1648d385eb150ba8190f277150d287c8e1a1942cc55ea9b618246ef3aa3c3491784873c5cb29b2727783be2e852568b88d14d1f3bccf3984a859ea3))
(k 8 5 12 0x61c3c6199e1529339cbb1b6cf41d8445d06091b8491aa61e8361bd43d51a10f91bd5062a4835dc04779766789733c9141869122738e747b0e0243c97133879de8f21ecf7a96436d661b717206ef2568ba3c958db102c38ba6d9e48c8f2cc59a6c3fd66ef13b9185f47b0e024751f1011bc8c4adfe3fe46fb12380c5c918ef1de678f909212db8bb3d42454e12121fe5f77c0448dde2648bb6deacf1c2809090e746c0434895bbcb2f50a4bbcb23be0216495bbce17ac8d86384ef1176dbd59e8f2121ee7221315779134f423556fb45dc236c7a93d709df0967a865ea3)))))
(br 122
(br 76
(k 8 5 12 0x20cf7918834b8a1c3d531b12e43c87cbd072862870f9790f4b90f09b2183a0d52c3051c350628c3e906fb0fb41c1d3e21e971338688387887a670d83aac45e5edb3bb3c578e79e8a34fc49c3e6656d3f51c49ccdde4847f3fd0f549032b30d090abcef233d841c341fdf60659a9d6069f15e4744ce5a1966b191334d5438cc86062dc5b87d91d745bc0e1e776793527f212429fd042acfa49ccc4f61a20e6b030518753f9f61a1f6429f0caac87f9e85f90aa60ecb0ee28c48d46ef12777c148cbfc489199080ca4f919dece5bc0d9630c33cb78690390b2e0e27f2309777d9c8f92d47c9ac65fe1bc48a0c9777cec0de41cd428e4379465fe5f0fa32ac21ce8e48c4fc1e66cb0979fb0e36b3)
(k 8 5 14 0x27b231b72f2ec7798629f232ccc319f2f5183bd66655bc640fe655baa43c949293219483dca412e8f348a33cc6c9785b1fdf63ed0383b3c2527b1758ca5241c41d0e42cf090c0d9edb07b103a3b3e330d7db2cee1ff1721a1a692509870720e1fd86b711b0ff0361b2d660fb3dc0ca4c1c40c67d25f6cb4a97427cfa2ad2a13f073c83c9dc9321a81a7c51955558f207f21c5441d034fccd527d0fe2a4be09327d53350bf218383492d549fc48cff07a387967bed962467d1e48aa0e0de87c1d5643c87c6c246ef87a371512f909214d61f0741aa58685))
(br 134
(br 74
(k 7 5 10 0xf908994f91a0e7754835ccdf26f0935486b7cbec7d88507355966a98d85d0879cd5659aa4525f6f983b3c34d0a10619f3555a141a59e1a60e28e9ec8c0eeab39b3ca0a93072ebed5222a9589aa471b83a1612cb)
(br 62
(br 101
(k 8 5 11 0x21f3545612548a8aa487d246b4d19e6da0e3c88acac4d439e6b078da7c3d90f558f277848878f343e12571de2667367aac20d1da388320e2fcce6a9f54a148290f19e7521e43d8735ac8838be4750f2ecca1dcdb3ad548d91b8384ae0e772cd264864705bc91d0cf3f97633c839d5461d497cb41b6859dd366755236599072cd2625ea391c14368fe23f2707f41c0eb3350479966a195b626b333b8115573536c3ec299)
(k 8 5 11 0x46c59b9c8a95251cf92a46b4d1f21bc7d96c8d92129239c3e0eab54a140db2797836d6e0e207358d87391e7328c8d9fe8e1270725e28d0383cd66699152739130f2a33b8194ee7ba683689b0310359c153210f379ec29b153ca8c48dce9997aec738e75d8adaacbb878ef27c3490f3bd0adb518a91465f06951d342ccee1343baccde30d56990536190f3bd5617c3f86947b6d46858d8b31573313204d55a166673106599fc20c548993b9cd562a5870f06d2cc4ed66839ac0c428ea2ac8d9ce8e53481a666a20ab391a8e0ecf))
(br 101
(k 8 5 13 0x27c5059e41c47b3c33eaa5dbc9351272313e47b3c1cd9e4d43fb3d1e5db084b4ba20eb79996f26a5d6787f0feb72ee8e499dc4fe669f8cbec20c3bd07331277789dbbe7e3ceaa3ccaccfc79d54391a9fe3226c3be6648c77c561e8311599889acc9b8d95910b79a69153bc27adc44e669acec8a91b22b0f67a6c85b09fd52c3282aa84ccdb87c749ea1f19a68430eecf27c2b8931dcbe7f13e36cef3308f30d5223cef0f42c240774cd6f35488873689316eb3233210b31c8b3829b42dd9e59841acd5249ccce633c6d024d1b77a0c7b2facd7646483a455e0cf6d91b2dcef5911e41d06a90db3b86d5da4e1e99)
(k 8 5 11 0x10f10f41b6c7793659c6c819361ed67071236d8db39d0621f0929a77909899dc87aa46d8af33c4f2a51e40d66998daec4b9b643d1e12e6d87b1230359a641fd2e27a3e3623c5f08da4454c3dce12f0f49a0e0e1fc3fa6c39d066d122046cb62a5d3facde6c32063e467a648a91339aa4898de3e5f6775d8f91f24f6189a97436cdc127337ca32ef4d8a9226690be4885f4b483922d32ec5c3d8f317c7c8d240cf311b54cfec3133fb0c49a6566b7))))
(k 8 5 14 0x5bccd522ddf3611135b94d0bb5d599094a841d2baca12b32262ec618775dc4d6e166c379be67aa10b32e8cb428bb0759a8dacb27c65ace120fecb041c1e6a227270fef37c975862ecc316e44c8584986ef0796183ccb6c3b08838f33dcb6c32eacd422cc236e7518b383cd441c79be41ca36ef5088f0ee4f8ef27c8ea373d34853ec642cc84b2cd24267a21ecb4284f586f9065cf6061bd6624ecb1bddf092362cd961966d0599f31322aaa79848aab3e2e22683a073d0973cacd860b383840e475707b67c3d96690c3206cb0f2b736cf41b391de4aa154305)))))
(br 112
(br 126
(br 97
(br 122
(k 8 5 13 0xcb20c5252e2849b3c94943cfc29e32e7f298dbec9593e29c3eb2d2e0486b71d99a5c0ce811be66b3a787d9964f85097c6db2ceb1b14b94c767f03041c6cb79491b237350ae658b743ca67a17c408eb4904199cd6430708129eb73fa6613f1b4ce0e0b794c6c9d95942cce2a10a5b9fc1b48d27d2429329a58b39097c81a9e7f170be4184f26435a926708773cfe0e22a5249999c1d2e1327927e4cc854dd248aa66838dcbc23b31a58a797895cc49a931a5a1c29c85a4cbe670f)
(k 8 5 12 0x4189dc9d962edf632ca7818a710a839786f12e819967f1f28aa143788bccc4688d49c54feb30f94550a22e6749a0e26454264ca33c6f42d5456e66264cb8399e39c35b2e2a750a74ae06455964b65e2667526433e928543cd4fb0d099c4e3a24c33a2e629a883cd432cc422644d0f2fcc498c1e67550979da7e2ee5e4fc83a5f358dcf4ea3e49ac1d0a5a429e5632d2b21e1f310a795845cd453cae632f12f4fc65cae0f3d24e2ec5dcbc4be9b0f9587984fa3d8497a3b319fc4e2aa1))
(br 93
(k 8 5 13 0x7392167c3423d9e2bc13c6d9ce6636e0640d31262a1899bd12b70775991386a4c127137c89b678fa4ccf9509d41f31f46c2ecc5124ccab16edb50815e99266b7979961b350506275511a234cb31449174cc2066628e9395c4d4214e8bcac659071b2664cd0f0f23e4c487d06764cc99c7e5f1386c547fa625b88355841bfcb71f6ab1562cc4c5065bd4c1348b1be368aa35ff3d358a7c6c4791f5bc0c8ec3c1344cc7e0622ea6ff2864ac41c5c8bbfe67154384751a23cdb31069988b3099a7a0e3627b3323e2aff0995988324c8d2dc16e46d8e6e20e868f8ac5db6f5)
(br 101
(k 8 5 12 0x1ea9aaac32a7c4fa1edb0db21440d1b9acf5120ee5d23a754ab3c3d521455b6102fb095204e70367a9c8d835cd417ce6cf9986b1fc86a2c7f9b6f54687f86dd3e5239cdb99bd50219f3f2541fccf8386b256273349acc73a26484a124313938205373f94c434893c9cc869b64a96e062261e13d999ac43d1b9484f9568999cc49092629e87cd6670724207f9a94d1224d2acf7d88920e1d67a951662cc771e6839a52a5b1213ba4e4d521679358f87dc4c83c86664753b29f297a8cf1f63fe264a494d4c9f8382091e3e6b2263ed1393844ca6074721a584d243473ccce71b9e99516b7)
(k 7 5 11 0x22c29d16fb1358187d9bd161b6731b68555a241dc1a4ef3b7d91f10f34a6b0d0772587734cf44a4f99e87ccf4d21dc3ba0f41439be0622d564f487cc48390f0fe4ce626545bed26951313ca6a21b158d9b639c1bd16931260df1b13da58de8b81add2ab3))))
(br 122
(k 8 5 13 0x8d0fe21ec31b50eb714e9788b0d31b61d4d7235ba9d3365836e3a1fc3ca6e470312397c3c2932f87c6c10749979352da27c839aa063590c1c32d1a2249186950e4223445c765ecb8792111b2f83c543f9490f33187a2a0fb9ac3d1526a20e632183bdd86851078f8458972cc4c49741c3e360fa1319a935072183bdc1357ba0e1e0a79f8ef91a430d978909f49e91798897936428383ccd8636c6d99443d0e4c423a7fcf662ef4783ca3c7f91d478839094387c8c5ba467f8ff41cc4be45cdb11a0f2572fbfd671b5d91d48c81c841268f43cf22368191b7facc4990f41c8c7fcc642bb262106c383923081c8ec32d20e2072341e972123683a1e41d0f91cc4f21de4d52381cf44752381a1e7d1571b09ac85870711d87cbcd66dccd9699)
(br 134
(br 101
(k 8 5 12 0x9922a9f1233f87dc8c1e6470f9789990b3c48d3206d3ca6439a359e3ec7dc847d8cf45c3c0ae7947a6526bb0f389844c8222747a59fd261b47387345c8532b321e19f0fa0843ce6779985d0af87a6446d0367a3df62640e7471ad0b61538691450733c9093339a1e992664cc7fbb94b4cce633e1e5d45adc77a063bc5b45877974fe10f539ae5e2c2585ca48c8d8a88d1a9fc1ad0a14c3ac8c349acfea789b0c0698ad3556484e54d53220ccf5d91513527a65091cf66b0799825a6a851d62a6b07f3294739666215231d62b13619f47d88543c7d246fb5588995d2625f150e73fc1c1fe0e0ff07428ab20e8567bec9ea9c3b87996c2dc74e73f8932271533e1e4bd3521ecf10fa090f06999c266b0742a2d6e95)
(br 91
(k 8 5 11 0x3ec8b81b3c246fb1138ac8489c3cba226930db034caec35835c4cfe16c358b685699035d8899a46b45a9c3c90744c5b0ef1cf152ec851606f9089d93b8ac4d865d3facc35873c4e2a9a86b24e39d4e2ece761d569a206bb1fc29b0f89a2c0ef332f887cbccb35226283216990f1167f61c54ba40c77aac9093b87845974359be66c315635b4d0a8910a46d661671b21e1be36fb5581dd0a83ccc87c0c47d668190342c6d1612346dce3688b90c5442a428b86b5392145c7c0771e68bb0cec3b9171f2e81dd566f20e5b42ccda695)
(k 7 5 13 0x46d2112f8a9360fe89c5429b3cfa1565d4488aa1e24e1bc6906f2ea266b4999cbd218388328f1b10f53cbc39d2e879132272d39c41a1e3648481cd60e7d4c82e9b446c4490b3f899fc44c963aa77211f28190344816cca7551d3b97842a26433379b0c8790f243034388b21e8312167a3c40e6a7d1234190f57891a0dce1cae73ecbd32bb)))
(br 114
(k 8 5 12 0x36c5b869add0a44c41e672fa6c5416ecf4291f4a8b721e53df6cb94d240758aadc44d346a41cfb1f6cb08b65a24ba19679069a1c955b81869f65a269a351f63ed961f6cb44976ae224499020aba8c24849565d44d349792f3a881a69091de37884a0e8b1b9752ab72666630c0958dacd42b7061a7ca11a8930e78391d849f6b715e892e932cb3fcf48790f979338987f7b91e838651d54d053cbda6851665388d9fc81c3c81a151622a851f63eeae5d1f63e60f3369a556e30c5d09eb0cbb1d0db8e894b0e26fb41c5384baac8511d4d62a5d61c3c44d0aa110341cd323a855b94e20eb77da559731)
(br 152
(k 7 5 11 0x50b0c25ebb10ec387adc5d9210895dc3c9992f69869cbd422cc9db4d2b170ff9e8b334e3e41c699dd128b5b883a1e69adc89126a16582f86dd552f25e9a9161ecb079cfc4ee261b65ecb838476aacb87a85865d0e60f32254ecb09532e0ed35b933089b2e3b0f17daa8959bd3532c3f86f45ade1e4ed0f2367f7ba258685)
(k 8 5 13 0x8b9da568bb0c4ee0e22f2f44cb6f326625c839de5b0bb0f08b2e9a58633d3f017613273996c0e65d61c3d56107678cf9f88eb0e1e5d49b2c8992f2ecc387887b0e0e2273343dde1e6878c38396c97aee2eb7089be444e0f5515e1cc7f73d847f9337787c9de2639cf90e7486268b698909de3fa2d865d1092e9fe30e0e23ebb18655d4d998ff3f89a847c8ff4590708b83b4ec2955b877c744a913112c3ab895112db2273f99cbc89d3412144adc9a92621a689aadc1fd2639cd326697cfd210fe895ba2c39849cfd2e4584597d12c32ec1c508ef0bb2127e21a6bfd973d))))))
(br 97
(br 101
(br 142
(k 8 5 13 0x2273f1f64fc38af69f89c6c678fb44d2e17c778899c53f2933e075712f779231172f8684fa465b252db81842a7eb333d037b8934bc4fe069f89ccc4c892bec3a84967f239984bcfe53036d87d96b99a36107339fc346791926b2533ebe7d87104b2bf2593a7e514bc0c7a8f53ac55ee4a51b4cc43637370abd1e061ee892ce675f1ee48c38a1a1c4ea5b42cfe267f1169f88510af70a299598b0bdd9e33c27ea797c644ba6c33d139994b215ee137253a86b1232893c358b727a474b4c9961a4fc21453cfcbf2f1154289da5ed64bc4ccee7ef77a89733c4ba045585f4b8ca27ef77aa64fa2265f2cc5982893f27f354c94d2ef72332906545919232937bb3ce21741ce969ed3498a35130f)
(k 8 5 13 0x2130f4044264725202435ce0d70d0a673c06460b380c8d1b4111240489738671d481a364061e2030f59a65b73527e25f138d84fc4c36c9f89c6c4b91267c0eae46c97bbc48dcf01232225b703232f709e2253f139988191b73d5c92a37471ac8ca2af71f69293226323131919cf57494864962a40c81a64496073512e4493d73c2636db14d8184cd34b227a8993893c05cf133f8265b7011321d54f3ec942b8929f59eab112204e222d3d465320e29726438913096dc4e1f29))
(br 91
(k 7 5 11 0x3fc8da2e7fbd43fe664a67a21b3f43c0c11a657388d97d297ac544290338be428f2920733388734290e0539dc0c4a5332526581c5cfe10f8ebd473894bd4fe658a81fe4a739c5f2bf1de0bf45ccdfe119a596c3e4febf818bf03cc767b3b11a1e5264947cafd174b24adb8792927a7ac3c5fbfc80b6e36b3)
(br 76
(k 8 5 13 0x44cd33b13e4387d043358e6651fc0c4653559bd419f194981ee8332a14699d8f7045995eeff13d7f8ff59c8dea370710b309818db7a8710db49c24288f736d2ef54185f13345db73b12ef51617c8590592594d2f033e9fc3dc55b3cfa48ca5c741ac94b6cceb34983c9133ecdb4b9f4399f645c76061f73f0ab2ce663ec27957237bc75eb0f0653d48c9ea514190d678fb36c8e8fb7abdc4edea7d1cea711d9e8ab7a86b2ac973ec8c39d2e438e753b3e1f2f1ce4249aacdea1b697116b327ab0a323dd19aba1421e7a8cb9c7b88727af71237ba5c3cace3af5878db39c6dbd473827dee6da5dea8304b1fe5f14c298fc1fe40eae1fca4b2f50ff0e65994b9c9a9a52e0f303679f4ff1b)
(k 7 5 12 0x4259ebf14ef522e1ee36d66f59aa344c43abd62a56cff6781d54f15043c0e4acfab84c444ed298c96aeff434247590e736ceb697fbd66617c9b0be712264edee1ee831ee5f2cdea8d14e4da4e36c9b7a85f17ecf389d4fe1d44f6622262673898d3c59d842f967597accc28323ab889b595989bdc538e246b3e1f1d))))
(br 91
(br 124
(k 8 5 12 0x41c4c90f40c4cace967921e738bb3ed4f2f15d3ee6243c698a77dc765e34cfb5f899a646997eff1766dc7c14d316d8810b322e627f5fc0e4a7107119f1d12799d36621573392849666bb12599b4e5e20ed3176cf1a65ce46ab9e8fb34d7e2ac455f64c4929a413df65b99b4d0e3ec39c0c3ee6e1cc679c6630f6da84848d205dd7e13612e891c3c8788b679230bb83c7c36ec30f2897413fb29c4bb1d9896912620e8b8f88ea671f0877dd5c0d663032d9093f9764a95)
(br 142
(k 8 5 12 0x7dc8c7f8f591d5c6d8fb919fc2fdfe3fe7a509d33312a4ccbb233091769991892ccc27b33287157db4c495f61c6ae52c4a9573d99aedfe5f23e848a78185fc650399a1e4f42ae4a2ad16bf7f898a4a24a693fc3db6b30285762859733779231671b09dc6e7a1168f6588f24d77338689297347dd26512a50cf419577231662cd431b7f93d24ae921a4a525a584a9bc4aa2c999ec6c254de9e8a1116958daac0fe459c662284509d5d248c459332cce71f92b6c3a4ee0e7438c88da2c39c94d2232424999e9fc6d865235d27308d7483fba532779f899c649594b2e1e1bc951cc32c92b6e4622c4aaccde36c8d85d8ba2d7e7f1964593236ccb1f8b336ccb12594a2e630f07186a4a4951a2344397f0d0db17e69478bf29e7f254293d45c5fc3477c6c6da1b259d96e06cf)
(k 8 5 12 0x6594e472f1b7010ff59893c1c496630f2ac87b6c91b2d9ee921a10d8d966121c4870e2ff0713a4db918ab40dff09928db19e33ce30d0db38c0448d9648d5627b2f36c7fa2e91ba410e8f919cf0d2c8db067a6f0f97c342ee467f9b6246cf37ba4e309a0a642ee668790e206bf8b88f2627ab4c7d86514307998a169cbc839a629dea06999b4d4287081a2cd326afdfe2ac4259701206bf7393143d0912587acd01166f5212809ea996dcd453a364951b29dfe24b151171b36df611b84b9cff24a21c8f6d8b336ccf3787553c0eae12acb22a23f418bb6c8dbec598bf67a9a254db0cf40afea21257a85367b2cb3abc0cfe3ec22d7eff08b5fc0c1ff5d9890325eff92a549797e2fd6701263199986db2c495b723081b6d7e4c6324ab3c46432cf4db4cace1f29)))
(br 101
(k 8 5 12 0x2664961f3509e9de1e505193c90f74a644c4f27b93d119939667f12546977338192340c8c844bdd1ab387ca422c9974849ccd7626408e50ba6669384846acd33049cad67157b8929664b9fc3fa560614e9acfd0348c4a925255262528b28648e7ee9469252332946c5788d39ba532b387c743e88b4988794f13468ab0eed306639c3c1268b05f49a469787c4d321f48d1024644ac7d264653222c46932798088d0f29983ccd76e711d3a9159481572f1129f84d5d1d8991312581b3c24a9f9496c2253efb13e2188d2644953e4c90e264952781c8cfe25c8509ec4e3a20725679d44b91f44833e4a7d94a04284897da347b9019a832c0652065929cd9e06b14cfb2591a661e2143fa4c3f84c59e7f8787f1ad4e8d1012121ccd32512b4a4e6af87a6566db)
(br 93
(k 8 5 12 0x7f8ff48c48e6303abb3c2fc40d021e526f96791710f25206f947c1c2e859bfdb63fd9ee912a4584dafc4aa322564af96788d22681c9440e4a10f030f243c1df2284508bb07107979b72546b3d1e1176525675174890a17f966db11649893868a12ae937fb3dd225273acc73c1c19632f90718cb3c3d6c221e3e2ccf91d2cf84cfc33e3e2cdea33c84a032f41dce7310e8f859b6dea0e6db1063ea1dce4f2264241a5f3136d832c64465cf230facf978db23acf7483e87d2fbfc74b3ce7838dd3333)
(k 8 5 12 0x3bc4ac3c459b686a3486a4a0fe4ac944a88b7b9c5f30706f494838a4c3e1a9294e4617c7fa1e5b08b99a1f4314e1e4be1bd1639c6c9291b4597446e1a10b1b7b8a71b64ee367924a3b8e73f8794e3ae90937b87fc249da7f1d7488b4960e3dc46c81c94fa73128f7049c7db72524a426465ce3ae90690a677339293992945c6e1e991338389544c458ceabccc44c3e3a11259ccdd207344e2aab207077389287387c74e912ab323639e0e59c0d9e12543d663fca1bd62a10f40e7f2567c743fc2669f92c0d9e8f0e24192e4cc67c3ceae96d867c0c38a7c21e8b818fb4f89f47c1df2bf)))))))))))

def rootR1 : Nat := 0x1000802004000000000000000000000
def rootB1 : Nat := 0x428544040000000000000000000000

lemma r_bits1 : ∀ x : Fin 216, Bit rootR1 x.val → x.val = 107 ∨ x.val = 120 ∨ x.val = 86 ∨ x.val = 97 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits1 : ∀ x : Fin 216, Bit rootB1 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 118 ∨ x.val = 106 ∨ x.val = 98 ∨ x.val = 90 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell1 : ClosedState 216 (rootR1, rootB1) :=
(br 123
(br 130
(br 119
(br 145
(br 164
(k 8 5 13 0x2ac97a7ca88a18ee76931562152624ceeb90b12e51a10a7b4db1c162931ca872d8a70b1369251e4e61ca87279ee1e36d2f079729ee4224243dca7b5988a8c93da4ed250d154ec70a6c708e1729ecfe9d07f4d94328751162e53e4f614e4bc909c4f6e10a70bbcbeb67b70a241dd56b9269439487529c8aaac50e2a28687d14f6e53ca8c24e767c8f93b8f9558a36d8b593492a773d7089085593657becfcadced2f1263f93b3dd0dca91)
(k 8 5 14 0x70a244fcec5653a30546488596991a58cdb0f61ee076b9f8c72e4e517272c0cf33918e708c72440be326a36b2bcfee3111262d2a3ad92d1d55624c6d4dcbca293913e2e52944c45b6265291ca10ae53e5822b27cb06c2652531513b3967a914d9454fc445321b53ac92067cb044e606888c9394f9429119dcf44e49cb04b24e52136bd4f7370939d852a8db6147110a1444f73f0a3888b9969219d9e44ed26608db51a96c2082728792143e9cb79968a343e227b11194b6c6352db3cee7a28c368a11fd824e4c1519ec9d946d37ad0c4a47ace40774d99d439dbe58325))
(br 151
(k 8 5 12 0x12522a608b952992850c1889462ed2644485126c93691509949c84aac4429452a24339f62290b2516394394f6892422e5cb150ee46888964889b50ec165d0c9b9257092d2c3254f4b489c9e6aae5063b4c43aae7f498884fe9a930c952a7b1107d9fd241d48929ae5458891a652ae57626d83451920fac93d9820c2991631152b1c2ae7e2933f5ca461a03bd3e9a7b0d38881dd56790f34da7a24a295f2f3775a486d369e92a96433b)
(k 8 5 13 0x55ed77d9ed7c54e232d0d3b59119eca44a54b2524a2735b908cb212bb19729a9cdc3686d252d34d888a24324dea545869c349cc945262329b58e529e4954b21ab84ddca6d27aa4ca44fe1b1d21b2529a2748764c84f73b0f29293f28451a142228760ca43059613643b064b4b6d943149a69119f8f9116a4d34f250c63d354b4f079a78499fc8b65c744467a12264df559a4ca6770f0518529726f45c44518930e52ea2c6086d1ec3ac553a7f2bb2e860fe3d8fc49833d6d166f8189b9bc51b4cab08d9b8c104eaccfe51cde86cba989f12227d4737016d264595e6e4b4c137d0c658cb8a86d60d2db650c4fc35212422868b44ae408b1e4dec93d92127f0d4492524b437ca741f4ab8888b50d4a2ae7e28a7b113110891131145dae9ae50d32b90d1fcde4fb067727)))
(br 63
(k 8 5 15 0xf30791ddcb430d3a1a2c93826a6c1ee8650d4a850a3a88a33954a136b3a18a31f2a54fcb6464fc3d94b2725a4b54b233ce075b12381896b1c699c3033690f192a1c8e9238459d0cf3246c77cd2c29686117437c93f0a545d0dca1dc07952a6ceee503cb0536c71369b9469f918b90a569c85233ce073b036a75923056649e0621ec97c83790f469e41e5173b13b87a4dcacb1378d84fd25a653d232464ec6dc21c29d599374ed11639234ec91c442653b1b90bd428c46a2c42a9269b1cbe214b108ba1be54a3e4d3708426f69b2229db1c27cde1c2852774313e37a4e46f960c9498955448f3494649b54a49452d466e495512b68e88b5cb4e7e32c275968b4861e08b88a243da648888b52ae44588b3d88b32d3ac914616c5fcdcb932dca1ec65a75920de9360cee4e44460a946089b5297e6f2769f546370d)
(br 105
(k 8 5 12 0x22c4993f230ab9b63a26c2ee92ff91cc4488a545833a4c12659aba7c4f49d838da67f29499b5832522226303919253d67e41c97a4b2308b6488b5ccfc29cafcf64a3d65e4bc2e50b253d67e59b882f93e4c5324bd16c936891a3491c9441ceaa325e4be0e8b2764c6464f92f45b2692c71324d94912d52686b9458459644f89fa5f0745a644fd2f4592f4fa25ea22c63916990894f93f25ebb45b8427d124ed267f88922e9ec99883da86991327527c4ed8e1d516b992c844d84f4588b112c92731d17248c96062244991d29f2145b24294f345ae67622c22cde7b1922e5176b24b4b11213e8964a4a14a8b5ccee4e2445ca3414b4b28d728514b2344b4c2a52f852cec9320e4454a853782f836a2452cb6b73b146a4bd42cad6a5a4d928b1114484b6b73b64a7e5f0d)
(br 112
(k 8 5 11 0x12327e26e6d4fe462748b27e370309f8d8a12753f91b6c2acbb2c89d4c94f554ab09f42897d54de9d10fa4aed13212460779ec8df22cd1b90c1c4f9579fa5e0f99db6e1e4bd431b636cbe36d9240eaaa319224c4fb250a4d845a5f3b554de9d21e22e8697aee420de931660f749368854bc9e1b6c9166892da7497a8c468a11b5b61847b3b8a336e1e97aee473104c8933a93f3b908a324e459bc27d462fe0e93048aecee304919fc8df228436cfc509270f21e55d3e0db0f49b043e5554f8216474987a8db725)
(br 70
(k 7 5 12 0x92b6c37d0c25a2469f81c96e20ef231e65f2b6214bf2513f07a48910a542a9e1ac71092e45c84fc8cef392b64f98f3f9284ee8a27ae407349914f68986b0497957116a327645a46864dc9bce43b87749d0c44967ab87725aa52ee7228e86ff060984f244a7c428bb49cbe4632c65a5e4fe533b1665250b2307945996123492943ca16474387856e772d46c4491648c9e1ae5)
(k 8 5 13 0x1970d276f908b7ca444fa462651321052be67641c654fa8c448894353ec925e4f89f37b046592f27e460b9278894f96c304726f86b94438498de8b7c9231fe0def94ec95b63fc87be59236c48e4af96087c946a543c4894a224855185b077afced272372d0c36cde0ba379b4ee26e2da9e4fc0c4e8e22c4a73ccfc24cf531cdb9f83cd3c53a7c48eae29d3f3f819b4a8c3448e0e06f53e3a6d2126592be50e08ecfc48eae7adc4b21eb3f86ce427cc743e3af908aa7d0f7ca950a24e0f7495896422e4e8d8cb55a640b67194813c4b30a14f21973b13e24d83231219c997270f21e4c3432ecc5ca9b))))))
(br 114
(br 136
(br 157
(br 119
(k 8 5 12 0xb6931565d0990ab1868a9112651b5a872305891b490f21e5632506f3fc9c24641928b123693294d807e5b3c9853ec108b40922116774c827cb4b10e2575d27aca4f2a515548955408aec8ce212323a48612c445a4c134de2058e9b24a494b19f92594a44b231caa89b4a68a24eb1a6a044feaa2acad96c91ca68a234469fe5a917488b0c791a1e8d03bc958eab4c89129a811768d1362bb234c88b4689b52855a349ba6577290f52bb49469555292314391d7493d5445cb6f26115613d3626d252c94d27e49e9b59b08ada7e91059169229ba4ac4f27b09f2d95616c54e8a5d235d22b68b0deab488932ec1bc9974893d0eda8b176458871bd22ab2395307748a1c2644cd366e4a61e8b1764e5168114d45b1c4b6b6242a3db496d862618e8d11a7da4aacf689)
(br 63
(k 7 5 13 0xab9962955b11a37b2e9e38454a1422cf6711627927e4fcf68d0a3588a31edc25731e92f50b64fc2d9c69265c3430857693239f87b0f6932c294a368b5fc4ca783dcfe4615c9f9ed7f251363e496a96065351587806f26be416d227b16a2d7e1c25b09b8d8c714a5b1f9853f37)
(k 8 5 13 0x8925e87a4c3c8812651243df28b0de5f84c93c44c355627d8224b1527c7cafd161bd251f236a2ce3272da13f5b8693f8988792f2fa8c749328b08b30a7e6e0c728cf6590a33dba43393e28d5689a495b49455cfc42a7e4e525370a545d3c31d4645c3e868d0c14f922526fa2a294a8ca4a4c9fc4c4fe53252c8614c95714617eda471164dcab97a7e7b2aa0ab488a4d3546bf3dc4d12e115648dea2472949e4a4947caacb6cdcde1bc1758258dac46cfca18de792661e091c6e921e4999b9853e9b08da49f25264621f239485f4fc4bed325143ad89127e6ee90a33e8279bd2210f45a4c748b51b498a887a2c5fa8c21a0512a9)))
(br 145
(br 146
(k 7 5 13 0x15655e1f292ec5d8fe2ed564f8b1cfc3f90e558871fc5a385432a61e4fd5c1e4da3f98e7b4d84dca4a2b1c55a5ebb4c83869aab8b143ab67b094b84d6ab14db182b9acb1a2a6d224f1365584cd4426537438793f6d)
(k 8 5 13 0x56cab77d153f05daa4be112a52eea3371de25f5125f454c8a31764dcfe9b431de28f39b6a9a1dea30a32367fa6aa4be13736e7f671764bd465f28a26e9a4cc3e86f52869c957b68a92a3134bc44851aac3aef2a231d3222757948a355a7eba3bc4de7e26c51aaddf5114631d765fa2c644e4f61c27b4290e28c879467b10f7085377a1d22162874d8ef0ae4d92f5dce5261c449a253e43cdb21e97976932529f0ef43877c3dc29b378890fe912c446cae4dca444d0f07b3e51319136ef2e84dbbd62873c8ae8f53d9e49128a2e912e110a488bb3c8c744d3448aa3272b226d3e1ed2f70d6d1a28c9b18e87a344293643cb346ac427e2628dde13ea33ea2489815e7f0f77a455749))
(br 85
(k 7 5 11 0x1191bd4a38443976459553dbbe9b2928e17e33d6c56dde8945c9c3bc912d92d495773f0cb96824626e112927d131919a1e4bd1927227d477088993c4d171b1137084ca6c86a344ca2c9393f253257090f11332cc33f8ca45662a30d0ff46c4c9f86f4fd4f1952892c9c22e1e9f8a7cb6a7197c8a317e29e1b270fa1475fdb626e109152852d4df24b4514b2919fc651333)
(br 155
(br 69
(k 6 5 9 0xa91d351152bb2371513e3d4915497640dde8912244a2a2ed150ff31cfeb34696b10f44ed65b52ca4778779343fa356632c2d9fc37854d4cfe4d7c83fdb62a870f9234fe99)
(k 8 5 13 0x454388a354a14748f5a48a93a6a22a64a8d06b5489fa36a78aa444f86f07326a8c8e544c728c913da24779524f8ff1ff031fe899ec1fd5237b2d1a4543a4f99693392d0c37c9d2219631cf72d13f27448fc96927a688129a7b51851aed4a36ccb4884bd4e3f8decb226bb4693e244a55347ace4a69624686d372913e2344683942a7c4f89f9989f1bdb69b6084da35661468d0571bd829b29a92a44f604bc8a2b96cf76115b4b4104b628d34f68508db68a70db539ee9a6f44b846396631cf60dabb177033c8a8aa47095154c0c3e52231d3edb18e7b1f8978e691152469fd96991570c187dac7ca9c35a5243c8e890215830fb5a6c379519fb2e6613f8f0c13e5974727e215f3538193f27e264bc59c3e3687))
(br 135
(k 7 5 11 0x2932f044a1deb1b1962d687089b5b8422dc32fa48659bc4fd023916652d7451582e114a166393894e1175d1233f65a6459879b68b325eb59aeba1836b059a4692dba2a1e321510f34db6b04a78b12eecb94ace4b3326630a91122790de4587ea99288b46dc22333319645cbc58c953343)
(k 8 5 15 0x8b1327f1162ccff03182384c11eb436dcbc45a8e304305b65f14a8b978152db2fbd5ff330779cd220a548d14528d438d26520bb77ca490cfe2632c8b1974709b5285f438a521d4327cfc10a3fbfa7e6622c45b864e1825f22c60a1d271ea45b8449982126db2f88d2951670d0e5e5b236224389528ba785491293d0dde49c4488999d3c7e29f272361de7b232244f6a589d1c304f54969f3308d11b36cb691539334d8894951626c4593dfe1771377d0e5250ca1a2493a66c170822c913dca453dc24365a386731b0a2a9e1a8a9f244c89c6d17272262331b0f93c94d7ab2e9f330969c274a9c65a2c6d8cb45865a2e3777a78e949ddf43c39bc44889126919393309193a255249c939ec7e146459ec549134891345889a464e296331b9489328651837a4b434fd22286918d9ec8d8a997c8b15351a7e28d027b89a25c2bf))))))
(br 124
(br 140
(k 8 5 11 0x5d8bb81a1ca5a149986f94a4c17f13499572449d4dc5ae971381852d7e428b59ee9313a385dcfc4a44daec99a767e52c48d8e7b03156175364f8499753b4991c945f89b3786ddf42044e9befae142a5a0b63fc8d531464594b94afd0f49d0ca188a50e6210e7f36c8187fa19bc2ef3d9f9b621f4f3793d2217c409fc5751226281ab9e448933a79bc24448a2cde2bb372ae7f13a989312921e9e6f091228489271340d0e0ba914c9fe8ecb)
(br 137
(br 63
(k 7 5 10 0x850b32da06287253849324b03b59ec13343286496d749498bf24f2581a2c439374f8f243cde077afc9452927434590321e3797e933d9294e44f65292a6e2bf25b5b8422e1f432dcec4c899a18991224ca061e4a424e530f328a3902912d854a2c4cca945d7cdecb)
(k 8 5 13 0x27c16d265264a91037a4d7e4fa2c459265769a5349d908854ee4a126a52661946f265234d9489f2d6bf2d653103a6c964e710932053e4f437cec1464f54b1bd16935fca442837d752731a189ba752114b498a589fa04b69d298429c4ab51a7c206764a41ecbe8145afe7228c8b2445195f4089191cec1b49e96d761174b4f96d276a314b9da2d7e932164ae113ba1a4e27c3b89165a0493196245133d94845a149da4c45b2e6222c4890c4fd2ca590a27e772313a519e4bf9284999c4ec0c52cd65dd5c43d16129b2a2d274311624c98a528b87b2cdea9))
(k 6 5 10 0x9e870a4e465354306f26db72965c3c12da6824ee29112690d34afd26772702050e9b122a92ec8e2b25)))
(br 112
(br 135
(k 7 5 9 0x2267a84598749d368721121a984ea66879f93b56492d351606f5cc84596ab192922054e58c950b2f12f7a851bd6868994504fa6bd5139884dd443f8be5ca14f51525344daa50b4992c8c98a264c4a9c4e9a36e4b29)
(k 8 5 12 0xa725a92c6c7aa7e6087ab064b2f0ee2ecde4284f1fc9fdb440a53257ac8c3786f4c44feee6728e522ba9d1364f49d37aee7226e136bb98cec0b7494fca6370311a2e4b622c3d9fed6172a1cc44c6734d498891135515250d27313785ccc44fe929884493b317dd34262593b88b264b9a1cf6425242729360939264f6b19284489f22e926f2cc46877a1c368e29f2d87f2724c69a27eba5b4085389ed2d167b4c4df0310250eb24c6761575723491059a457e2a53f1b0b24c47248a8e8e771579287f2fc5f9ec2457f4b5988d0b67f60854946a717e92a44ab8bf17f4b59994a1892a46962fd127ba6a4e52176932867703b2766549925549214e87713a8527cfc494775582d9465f127253d87727a9489192a4e7616692a44224f6a396bbc4a6ae0814ecb69d28e720ee96bec2d9473b0919f848cfcae7b929fe4713))
(k 8 5 12 0x49c3c4c83ccc5194688ac9c9c87922a8928a369aa507ac549c925a48a4a9e4f0d46ac48788ca771543c1124dc55ea43e634d5288790f51a34879329b58c8c9fa4624c910b2a39782d891a7c4dcfc9fa664b198184953e9314627c459bd3628d52f506f4dac4449223c84dbd66ea58a852cc54913b251469f891549362a532cb87ca40ab91a5a0ab7ac56b28d24a485329b5892d4549b236112f58a84591b98ae65b432268193a9094396a669a09d92c8c92c3d03125819325243fba51b13077468b5c9449b6e7e13622d1b49058afca6c8d719287f1528da4bd63611b492929389d0e52ff))))
(br 122
(br 112
(br 144
(k 8 5 13 0x272102a77dc8c3bcb31360ea8b2054707949075892425e91d5c559230d4b67b0779567b91c649a53d4907577c8e522629f13e2ea2c4f91681698919f448d3643c87cfd23499c5765908b5d93f40c819ec4fd2f45c1da6990b2cfe2226d2f1165f83842a0440ca4839d57e43c8889d9790fa1c8c1f69d29329be89f286fb246279dceb0737aa4177238784f93a11da7a749f37c0c45c3e3643cbea9329838451162d21e2e956a31de3bd5648c3537aec293779fb4e221b6a313ed313e1163dc449f69d4c378670be8b1166f2ea765e89)
(k 8 5 14 0x9ccbc4ee9e1bc53c7da74dea907b4085399d12c998881544a8b244f8b64eca7cccde89a68a38a59b6d33f0fe3bd4b4386f5dd3e720b626d3b3f05f3f89b2cd3a2744ecfd772304fa8f572d89f13e7129e6f99826eae5b29aef29240933779be46c18c8989392ec7f388a91fe774f2762627194a7e370305b99a462fd5208722e66a913310b3751a7c5393751846a8e472f6d84db0426c44a52a3a2c8dde1234d84dc8d66c10a76daec2250a204b32246e09e81126c906b4d94d49b4cda2fcfb11b233faa67f1125234cabbed6d9284ec6d2313e2fd53255992305b8dca6070712f88898a9d378e846d944d92f7da05232476d9293f26c132449b444aa69b3b0a99da7e1467ba18a30eaa992c8ddf0f))
(br 100
(br 148
(k 8 5 12 0x54491b6c4ee22033d26767dc444dc818ed7d1a5244386d52c468614b1177b1c4be224dc9ba7c88a9e7e0f6469164fe7711a489f1fd1d819091439f87f91c45ded30ee26e9f246a7a62a74c88d8d65f1496590725aa335dd51a25efb10398c6c17d467514f546221c549839ad0e4dc9fa2b4327f0723a1dc3790c8d1b66d88ccc1c4888f4da97a8d263ec4567e48d159dc444ecbe23566cb17f36966a1c6cfe46c5f91b3facc3a93f3fc5516a9)
(br 145
(k 7 5 10 0x27e76ef12d2f90213e8d6da8c3f94e4f85583fa4cab9dc45ded311b40cdba687913c84a0e8d968858e86dd34b0c7421c8646c469264dd0e5926cc6ca0a33cb6c0ff3ba69499b893a1cfe2a36c6d9e42873fa4c5477a7e2367f1b6a33ccb4eaa9)
(k 8 5 14 0xea27c756384695dafcc4459274354c540fe751352d14b6d83aaa65b438d863cbc22d52db46c576b236ebe4fc96d269b438abfc36c3fdb743087a1e922cea24566ea98d89db1c8689b949a1ced8e8d15613f2675b44ced1611aa1a6f3b63b4c4fc369f67613f3b60852ced8eef26e46c35cee92a997c4487865a1d1b2b73b81888ccd8e103034344c49ba1c81436bec74693b26e8b13e4de2353137a695b9dcfc9c931ab89f53c45d6e77030939d8932729bcecc30d69865acc9d93243e9a43e5e1fe373113b276873684bd2617ca7439b66210f4c69a1a7319da4c49959a5a649b96646e628726d9440e7608799acc22e773fa789d90e252764393b21cf35312f9fc3e635125e10e6d3793710e816392f13187cee7f155488510f99acc998ab12f52a2e76c70c714b338689381b4ddf1d)))
(br 96
(br 136
(k 7 5 10 0x1a73713e4994b231122a5973308dc550215243e93154d90d136592a5265109f2365b3f8a35248969844a8c7f07f409491ac7f3ca6d8e136498b5522ba5893f2f1620cf493087f3d93f2377cec63897c348e27cc718e6f18e793f94927e3c93799b1c4283dcdcb30d4d81fd3679548519420f3371620ff4929cb73f4dc8c0f689978791427b91cedde87)
(k 8 5 13 0x28d031922a20632c71262cd3631ceab11594f877233034990d1a643536852321d26d86a4ca231d0d20643897d34538ee6f86c648ca1a0f32511992ccd669b5893b27665a1424ef63f8a187d2c10eb127e321bc8524a8710a9d827eaf3b19733378949fa66ad9e5530308943c37c0c37cec9ba4afb5484ddf69f69b1cea21c4987943ce44cdd221f3f40c9d9c89f9253cce6a29b2a686ab24341366353a88ff2769f93c8aba4f2a913624ca9cfd0a40c9f96d3a19542d469a037b2e6613e5b9fc0cea4fc9fc3432e9e27e4616e7f0343c644de7253ea224c8cd469a13ec740cea26ce916b9989d81ce5379db4d031d))
(k 8 5 13 0x4ec3ba47211a691cfc519591bd5227c51ccda646c31d122154b3353863ccd1914d2048d44aa44ec369d502d39bc34918c726c29cea4d855e6275266424de7ea904fd76a99bc8e3a29c28e5222c45aee9b3703aa05215191d54c8e3226c94c0c8caeca7aa636ff0c79489997826e4329133378d89b17f0d25e4767e2ac55a261ad32521fd0e1668d29d5629d36c708b4488907f45a350e0bebf4caa6660a997c845d9491374d54cfe4626c525379792f4dd3ed3097a25a70d13f2362a4fc22d025f44aa42349fccc558d39fcbe929bb1e7711))))
(br 138
(br 100
(br 84
(k 8 5 12 0x43d4efb1e43fa928d0a4a047f4f835966c70be7f469dc518fbbc8486271d1f67cc267a21cfb4ec9dc86620873595417ea39d8f346dff31a4a141b6a3428a71313aa8c9f929435667f46b2c908b246cf3a4879d242cc8662276f317c79c347c86f79c4cee2630f27e7f1463a85f3fa344ee26216624c6a243c7fb69bd968b2867d893c4df226efb11a65a9b138e8fb888fb918db286cb1969d9789ba7e671972f0810f989a15160854593acb97846db67e5f0ee35886cdd072f8a341e269f2624753a21c8d21e8510f6d996da6f0be7d93f659fe7693)
(k 8 5 11 0xde932769f13e4351627c65a2c3a8594590d526d2933680b26f49b6c9f26e0de5936a2e429d1267c85253e27df7236389f3e449a1a7cb047c91b4f893242cb45a764e3cc42accf913122d4ac7a19fc4087f1e65f0ff0fa489f0ea43cc5b63ce1a13e166620eb3b86b6d46040cc67e2b723a4a143cd23a4897bce1b2d045c449fa14b22ba98ced024b489a9628b119dca40ce5974c8e935110225f11206ba44d0f222a7a4d0d8e8d25e4be862265a12f5cc44779d8aa9b49bca53125244d1644e776d9f8ff1ff2d14388a969dca4a189fa343fa7dd323a48ff1fe1fe768b27c28e763ed3e4bd17111f60de98ced16939093b1de1ad3))
(br 92
(br 124
(k 8 5 14 0x1bd16cba6c3c25b4d92c9c88a32f3126113193be8e51e4e51ca929a49c9ca2087564a52d95685152cb2ae939f94d0a945b2e6f1310e49d2d2888905b88996276928b25a3bcca8707d3784ea2c459f454a1f3f32a4c2a8db93851c9dde32cfeb1a6831c5fa2e4a4b66e3ccdb93d1c6d88b378ee49e5a43c9ba8d9643c458ef12137b6cb29d49d34ea51c45bcd4b431524664a464ef289431226f0fe518db3784896cdb43a142a64b2daf84fc95572317e214de4f89fc95266090f544a184332cf493c3432c93b4c942229f448db27c65a1e6f4590e24b4b11d879bd2651548c732c49893a1854a4c459bd9624d25127432d9d488a4a18e8ba1a94ff3b)
(k 8 5 11 0x79434778f38694496a762364621a8579d6469843ced8e7f81de5eef12211a6f42a9c2742893b4d9788d9da4db6b12622352f9686595998843a773146aa5b634c4ecb28d36c24ccb988a8c4c8790f312795921f312ae44e1e4f46aa67e4c493126a51a6b19093f48c9ecbc2434d9381d5460b66d43dae6ecb77c741bd12244fe6d851a249ba4e9309137aac918a8cddf6877787d956ef1232addf5d2465589da258e1fcc74f892cecf345c854a31c4390f77817caac72cd74157237792363d24938bb919492891b438c718f492933f9d93f79aa51b11))
(br 116
(k 8 5 13 0x899dcb30be1fe2697b1c86a42a51020fe9f9d453e9244e8e8d0d39d88c9f542816393b142a590ca415b50cee6e030a35429f898a12464c5a61319da36dac713b6389da14fe21c50a047f2475727aa67e0a1152bb9bc8c4f88b17645a0553131360a594a849b89f89a05a64f4f353caea05533b90828d4337090a868e9fc4ddf1d25e4ed231372fd52b3a485364625f4329b2326f1d4eda6c71277994d91a76a9123246911fc91d5d524f9f89fd349f94d93bcc5d89faac439568126ea550c8c53ca7a5e5d0bea5a193d53c1fd4f2eb1c699529f9bcee4222c5096b5dca463946526a221d42ad82867f494d894a7f4955c8ddf11)
(br 124
(k 8 5 12 0x2af4d14d2d8875084b286935f09f31c21d42a9142ef126659fc57d4ba4d0e27291969e91128c24d46dba1824e9b3d09365aa455cb65ad262cd967f89cdc445e63bc499433751c9c1f53627c2da6c4dd3f574282d85b4fa14a12a292a4cea26ca10fa1dc9f3aa4e520fe752db651522a33709ed65373f77c44177254667e9bd5c50949428770a34994d0d0f230a118e9f11187a4c3c8c787a8d52147254d92913e791264f8ee5b4343ba4e1e6da0df4d146499d4fa4fca7d0d2752c94ff3b)
(k 8 5 12 0x31c524fe204c797bcc1de7791897d363225eef24697c66b2db10d8ca9497a6e4c6764f56d5647993b0cb9dcbc286b24ed02f354cc67e0cb9b88d11acb98aa5b71d026d1aa163893126756d836c4fcdc6a8906f3ba1c879b69327e18f3f2265d957a5d25fe9393f1661adfe4ecdf4979a35521e68d0db4f9d48d8b37f9b73114611a49185367d24a20f4f36e933b13f599b69340ca43e9f64f446892a6d0e4f8782c6472528693858c8e4b49598a72864be462a677251e62a6ab3f27621f234ee4b496393727f2326f2913643cf22065211a7d54c95b61530f49c528a92251a2f21f6928128c8c2066e52489a188109f6d8352dab5cdd374991ca4449b60ba590a90a12bd24468a3259f82d95e6e9b21edb91a1ddf11)))))
(br 146
(br 112
(br 124
(k 7 5 11 0x15651e921474796ccc176651367f3b89313632952851565d9de7f232922ae662ae77918772464f08110a5b4f8774db0424d7ea39dc1c48d462ed222fc2eedb5f1463f92227c91afa0448c8e7609138aec99a465fa8d4207b9fc8cbf13e2ec5dcf67259454cf6db4b4986f2974748c90a9765091a8c519567758ce50b13)
(br 109
(k 7 5 9 0x48cc12661024db05f62e2c116610a9f29f3360db66e25e36aa4a1a5ebb07177a8e471113326c8b549575d891a8c3a8daa95088d133b692322ceaa9246a3428c12664fe973910a46aa42e539a5d5c608b6b0667112723a8a932ca5270f)
(k 8 5 13 0xabbecda1f7578988b17e4f9ae0f471f6116bf1170f3ed0a0dabb50a047d84dcccbf9e84dc3caebee5221efb0658796321df66db2c4488851438875d83bd34874d94311a50c250fa5c8c1e64ecbbabc4c42c1e8e1168d4ec4cd299b9952626d294b484a1f4b91db4888919421fd266524648d1a2468d3f93d522229f24c124fe8d14b46aa692b310222d13a38fb51e5e127651325483ed524f3acc49c8934c9ee7634c59a6459aa49fa922e49927c83aa4ab3d88c8494a96222999d82161343129a1c4d461392928d9da23131f68794927739899b41dd3650893286daa99f94b2971359884a142053f3b07f25e3da15364dd3e2a51a27c8d8984d9fe77116088785b0fa7f88a6c1b4a728ea89fdf643d362220ff1143becb1a1e9b27aa4558f64447b288ea2a44b6a33942a8e46ef)))
(br 96
(br 124
(br 157
(k 7 5 10 0x48ed29b2965f107549071ed360bb4eaa4b687b2730736a669ba79bc4e837c9c93c4536ef1524e8db3bcea16c2da750a49ca9152a3295025b4b6a6c37c9d269f07b918873c89f50cb64dc3b96c24e4e6f869270a99fc8c4fcde227f)
(k 8 5 13 0x50c36d1d508dbaba073313e5486da1c9bb484d9be4e2843fcfc1571ed029d9f96e260bb778a53f96e863fc86b6c1bca381a6c28c9b9487f26e72cb99d7c49cff498dbaba2228eef10977ce59614d65c24a6c468626c28dff4d13d9f927a6c644987d10e79a6c4607371134e88e96c8e8b6750a98ea053e1bc4fc9fc66074d13f0df5f81ca53632c2a502a3c242a4cb4089f2a44da75b7030b6658a927503134383bc9fab84394a4fd5ca69962685077c2502cb3f8b6af63fcfc2da9a0398ea76529f49d2c4e87d4d8474fa9b3b89b04f92cb69d4284f82da9d0a3fa744f926778933fdc4ea1dc8c9429d0a514b529f60650a6c4d875294ff0fa1d53b3f8c8379468693948a12ec4d9425d9947f1114d957428932229b3fcfca5936285529f09b88bbd0f23))
(br 136
(k 8 5 12 0x2a49a8d26c40a9c5c8a9152dbb6a4c3fcdb1fe6ddb5262e4659762ec9e177233baa432cbb13d5279468fc3c9260dba2c649f4089f26e779151a05763281279e54b291364fd2631ca526f293f85f04288d3cbbcce0d67937a6c9f9029307d77881639fc5a1629b18e791374d8ef8189ba6d8f293dcec1b64f4f89b0b14d9b44d9527f9f88129c9dac5de212b117658db66e176a91662ed53490514dbbca4ccc9f96d99b6e1e87)
(br 148
(k 7 5 11 0xfb4ec658cb87cfc152719d884d7e7e2ff4b4cd3f2da9fcec44ce220451a4d4b5f4fc0ca19362669b32c58826cef2346d2566638a514a1362f8de6d5da4c28e6e274a90793ba6ebe811021dd339f89f93e9a34e928d81bfc4d9260a19ba6c9fc651b7f8a32929309e81102a91fe9f8a32a6329b818a50814db2c409522867ea4a4e1edb)
(k 8 5 14 0x2045ca32751022e481c64eaff06f81a1e1494dc3c2969b19979192928c9d5feb10b94690913a4994b195888d13ab91536918e4990a5a503191724e59652c4cd375711a27666cb9f88cac458cfc42cf48ca74869025286f5893313e3ba94abcfd264ece6075f288a132c50a74234a350b1c49d724dc49c3d5213e32db13e3fc9f9989f9722ae5b2af3f28a7c9e1a6b90a1998999be4f0913e5186f27e67194ec0cea2842e6670d10f4cd139f9b75708d898811029b2728d869b6cb075152afc4d3e10357267231b74b103139f96b0a9b58a92be79999be9f034383f8a324da64c51ab92fa24e7e49d3a21c379b65958ce49f86d819134c51a13b3140aa6771d))))
(br 124
(k 8 5 12 0x27cc732ccc5dd2c4cdfe0ea8b3f8539fcb622d7f4310e0fe8722c439b4e21bc378fe554882ed321766f48c6449837a44a243aa44c8da21c999f9fe7a24c4fcee9149c4ed8e7f58db40fe9fa589dd3d4ba181c51650d23195d84510a21cee390ff459d442850cee65a2ceb310cb3a887085a7a2c9f37d2c45afd524f1164ee4e8c88b24e3fd4f9985b9fd7c6dd2c1945b3f854a7db73b15323818751fc3f9943f8de5353e1947514b899bd17190999d8bf0aa28cca9f28c9c22e1217e8b89d0d263fc1b9bc228a94597d0a9d)
(k 8 5 14 0x34c43c0c21e76c70ee63bfc234935284cc6646db13b638852c54a34cc710a25a8b34e42a57f829e4f0d0ca28eaf0f0a387c8c8c91a4654aff6dd344e87f5887f0ff81b4d3240c8517e7f10369a64818cb4990a1264e8e4fe4ec4ed26d310343a762149ea90853a9e51a31cbb4c97e621443f90a9d13f9db1c43d0adb07da1cf22ec5dcf5fe1d53e1b436aec43aa446469ce6ae9d9fc0e4636c6dd5c49c45b4e1b3b13e4fc9322da628c51a14429d4e224c2dac49d88b279d4993fc0d4b1d1524f8d34c8871a6992348c9a64ed21b6a4c6986d8188563ac60e2ec8d40cdb0a36d82a51a794fdb646146770a746b1d4b11))))
(br 134
(br 136
(br 82
(k 7 5 10 0x499f2c109f29d1a5552634c49904feb909f9b8c122c4691660bbc9d955498f307daaced16d36498419293369221a6bb1369089397bbc1732f5192f0f664bbc778ef489dd263f9d88d1ec3a51a489fc3fa6de6b11462fcc73f8a72e6321fc9f2364e4fd2f204979564bc3f8deb927f13bba2c1854679a7da62acf913249d2d89a2c9688b25a9bcbc1175b9b9ee8b3b1222ad4625eab25b3ba2d4dde89)
(br 66
(k 7 5 10 0x53a7c93ae42fe661f29f9bbcc83972ab0b99985fccc46ea3377982fe4f330b193cde9b8126e4cc55c9d731316b9b87cc747dae69a54427e6696b4de612d3d86d5cb4d573f11d6091917e17e0e2fc55b4e7ee9408fb2a287146f314628e4f3b1463ed0e14713558939dbbc7993f4bd5628c40a4e76d358d54266873ce320ab5967ed3748ef1127997c4997e224749eda624ddf3b588ef12660ae51b45)
(k 8 5 12 0x2644cae4c91162fd321a68b649ec4c89fa5ebb5cc1ca8936126b91926146b043d9a627e9b932fb36c28f2d63aaece2eea2305271d2938c1979373dbbc1dd564e5261fd3ed39d87995624d32e902d27da6c945a241e73f3f90751879a2c309c59212f8c9367d6091b1519bbcc4b4fe4b526a8ced5222c83ced2226c4c9465f1024884da458e51cec3cc61409328b24e1e68b09fced264f5167b69b242c6762359227f3309fa1e665f8cb068a65)))
(br 124
(k 7 5 10 0xe49da4d52c909d4988b7984c9dccb2794e19632e32f3aa845b2d2d12727649d44fd3b839e65589dc1c4669ef33782e6cb3319624c40a6e764ec65cccdf1d13313f3b37c9d82852a609b79c749cc9e761399dc9e5aa5)
(br 121
(k 7 5 12 0x32e3217d13a2851a347f09b3bd648c9365d146813a8a3182a6c64518771fc7240a3431e5ed342ac4ad874c4d0234ce91528d1d281429330a99991a6f2e6062a42325b1bd0ac165c745189fa0e755489d88b9788b9f9d5a6c90fe64899c8410ac19bc669a29c13e8d9988b9fae63a1d29b2362e63b5108b5c89b9fe42d39d845b4e5aa5)
(br 142
(k 8 5 13 0x1a74b26e4de1efb17253ccc5482fd175399ba4324a7a6854c3cb9064d361ec17d8a521ec1060c669adb116161a6b24dad3a5869a94a590fa689b43b06672f24e648b12349997d0a0d389b24235728511234c24a9d62232b122458d7ca20fec74ca96724c4295729cd445c84ca9673278dc0c2269a56d4a14ab98d89f26d824c477ba4748c94fccb551de226c93d87bada7e2358345127648a8a362614649e367f0fe8d5c8ab12174aeddea53b8894fc4e592c12729fa622aa6d7499498899d4dd27517274826ed33be9ae9262242d39b9df2fa9a72a54989b11a69c4c9891aa92629789d2c460a3445a949e163390a598cbda6b926e25e9f0a937a2422cefa2877d16caa5ad9399fba50b3b1522a42f91a859881162c5df3f28c4252f49899a4d66a9aa995920728d087408514d8de4fd5110f4510e7b46a1582cb)
(k 6 5 9 0x5dac44588c9772d53a941193288d4988c995374d58b0411a652763abec44a74a2b043289360a964e1d489305dec9)))))
(br 82
(k 8 5 12 0x27cd390c446984fb4c4dc3d8e6d87f094c6e4e26c9f1a7119dd5606fb18e3e6aa1269f1e5823a51a1427915588ae41feab3f13e0b926c44a145c8427c8baac0da7131e63cdf21e72d133136398221ec7172518a317313608f318d4422757639e674a051a143033cce94d893142c71422ad3b9f8a190c4ca784fc4e5213f29a68ab85c9869f3b11622d92999c94f1733f79c0da73104998572207293cc36e529360852d0a0ee42ce442cfe06b9b883ec9b2889b3ce2228c519f44299e06c140879a1427e669b84fa4e524dde6c17cc64428993693f4dc1b48f3bab893126bb26e1be768b338368ce5d8fcab5188914e5591713117370ab1ec9da7e8b8993b27c8b9bb4d921164c9559d8909333731d93119793726ea31625dcec5888b508c942929093ab855c84f73b5d93351c4dd2ef)
(br 66
(br 124
(k 8 5 13 0x48e7f0f12317291dae7a55ccb9fc643249a1c3393ce7f310e14e9519da324e4750fe9ca244e5c29d06f6599213b3970e1e623bc164814e8c1499fc5392360aa67b13051e7f3d919530cb9fcf61e32ca90b67fae437a1ee198854666c106f156a3938ef2a30f9992743d4b1c3333ce6f6b24e9883ce6ec1c0837aa443c49d5e6e99b06d64d1274cd4e14f3352ca5d5e6e798c8cb09d3f9de5b1deab1524e9bc98a1e13b4ece44ec8749cf5dec912627d3a276392769d9893179b8627650811521bde67fcc421c37b059616c539bde7199980caa33059733878325521bc40b85e73114bab87f142c12be43cdea965cce2644c43e27532275f16b89982e10c943e66ef9b90f146608c10de60c3d522044fb05c3130c9888b163bbe7755)
(br 119
(k 8 5 10 0x2a49ca7703273130ab8990344e4257d1363d145892f7084bcb64ea24205261128b0a2814eb24f74d0c99e909222db9b89dc3c55c4d8e1169d8c955c45a614e7524c89aac4591355d15124e489242c931c81a2644dd2d33dcfc9988b878fe2358e1571374acc89a322a4195466d0a388b6c4e8a949cec69aad7213ba293b07b90ce627611f69d8d3242a988cf5924b49bcfc519365595b9dd149f85ad8e1574751d967213ed32422ae8ea3a2c4dd323)
(br 144
(k 7 5 10 0x9c87f51bec31d029b1230bf31ac89f84dc8eca5108da476528c4c9e891d7d3d7f88da9e26817484385f1470f4bd273123615f7fcc4be9d226586be46d759dcf592a9097a9a89aa89b952798f755898c91726491b44c4c5c88105f4f9165164a7417d3a1d57e21f551e71337aa662e1)
(br 109
(k 6 5 10 0x2729f13b152225c3374f853b865f110a9379360b92262297a72e11c281a6c3caa98e28dc213f2331ee24bc8909b2970fa68c72670f43b055319)
(br 129
(k 8 5 10 0x12324634e7ee11234fd4e31c1c4f3aaccd82812460cb37ccd82a912d708aab8552276c91c2384da89a689318e9f608389bc53a7e46fb15b16164d36969f8ff1468b29a9fb2c7f89f2db06660a3b0b24b08c9698bf1a73faac4434d33aa85b4fb06764fc40c6460b4c9fb8673131a60ea27da75713ea3708d317228e72e13688734c3cecebac64aa9654fe72e11a64fdc2c9408a8b1d3309b4f8757f89f14f9dd54df570de1166fa6b2c89aaa53cfe44d651c2275934dab864afc7fc8d471b18234cb97f93b2ea8129ee137bcd5331)
(k 8 5 11 0x55c8c55c64116b9698b32b62b6d345cc66629e46ff43c5352388846d361efb0fe48c3fa063214b7fa1e6b222fb54c4c4f91a464b11578984d99e1f5f28850c8c2859713142205370f4393716de6232814e899d7c55a6f1109b558ab6993b87cc4b685ca344096cfe27c9d86d55d5da713113ab8b144c44d0355b8c658e44484d7c10e5f469173724612621ec140cceab191d23a84fcdc4eb4de64be1f312ae27757888ff445e63cc338ff371925469b0f6582fe7667159a6a8ecb99c4d533f))))))
(br 58
(br 162
(k 6 5 9 0x8b1973d15b779763bd8e8927b2321279b848984fe26d363923484519dc9f8c728e46a12469325b0977ba434d423841ff5d65c65b6c1)
(br 170
(k 8 5 11 0x2a4f321245bbc9089327703549032a2659fcdb3123236d21206bf2f640d4f5354a2422cfe26f3377887bbcda1b61fd0f37a2ca390f37a4d521964386f45aa5e6f909d2a61e2424e8a154c4c0a754a06630379b84266a18491334c6990934ea73f638af87b69c4e4216222e7f1377ba4509b628e061e4a1142c71ff030ff1fe6f81a9d121b6cb0db7c89bb6d52a10cba79093ce7f034387d9b61bcee1c53111943944b70305b43a853e43d092965089f037b2ce3338cbe4a5a7e2e67628c34dfe1b06740a74e24fd313ec9fa627da9c4fc4e9b0321e10ecb8c89f464b609d87d5cff37b6d26c1)
(k 8 5 12 0x44d032065655132cfe19663a3499a4c3ccb624d7f032fcc4176937f898c0e372307fd2c7f9bc9eac21fcde8b5482a4de8b79be4898a922df240c0b637c0d021530f6dc6c27654b6e1f2f98b84498a912646d3f039e93f0de811e663d7c498c79fc3c0f3530f213e6f40ded5210e49a525b2526f70c0e6243c21d9621e7b29aa5bfd26db13e27d469394f1b69f99c0e32c10815489ba867e12624cbea9908c70de49aa4639de176c71fc5da8d520a34391a772429328c8c4fd21779ee26e9)))
(br 162
(k 8 5 12 0x11ac9113368c94f89309dcdd26c9779fc74a523cc749e67b9fa2c448ef4de46978894beaa1df29227210ef26ece1a699225171126e89cec156ef4491926d321b562a174b1c45889778896d8ef74844bbc44cf444ddee936aec508c91631965844a7a21e331110e4651aa16384fa244e66f3d049a2597196db0489a324dc44e76ef748445033d0c7648f39ec4c4dd136989b77ba48984dba5de3a5763cd3b639ee7e20427c9b9d89b3cbbc8c850936e97788c9e5b6a31fe6daec8993b9e89f232992357227c991de3be233b10236a85d2c79184593626c8750ba56665)
(k 7 5 12 0x1032753b649b42069d9c4da810b6508e90439273b77c4d622c445b1c21289a75263f25e63a1d9228464a7431c874ed926d192778e95d89b63a04f73f09d103699b445926a9648f343c70b6c50b1c549c30340cc422c9b6395d26c03f2fb24da4a49b32cfe87a4d52b31139b8931de32553139d844e76930fe44c89ced26c913b4988b3bd0e64a8d962045187d45ae5e6f9)))))))))))
(br 93
(br 130
(br 119
(br 138
(k 8 5 13 0x9bb9c8bcb48bb4c22e2224e6e87d0ca488d274b0d3428e96276af4313a698db24cb62e6ca16d090b6e92e94d22c6d44cfe5a1d26d212a127a4ea822e67e9397c4c50cfdafa2e1fb5f909570491d81e54a8b749f69a26c8924428d7226c7f3c9134d96839cfcc10b94687b2125d0fe8d3c8e94893d22f49535125344f6c72f12155cfcee8b8889d2344688d3fac47495711a4e9ec8e4bca4a3474a6c9d2e9e49ba449696d1f69a5b51d9ea9289738a3075ac96428cf218818a94a3163111473736ba54234c234e64492f19a2c4e88d3f8d303a3f9d4e6590b93e9221d4a2a24912c8d3123630f73736ba444b95272b)
(br 148
(k 6 5 9 0x28b2b0daa514a4b67e1b63b3729290a264868a8485b4867e2432b24248516484ee8952b944bc2248b57888f98790f4253a1131139416e1e529b66ec1)
(br 158
(k 8 5 14 0x39449ba431c24226a5b853ab909d869ca4744e4b255b84da991399590f2969ccadce5448ece60679049cdc9b9d4c243d3a4dc9307a8d2756212d86a34c743d324dc96adcafc3c89c95225649d137a2964e53c9132c24ad5626f2b2c888caca2e123a9591d4aed6e936cfc174425ce6f4586d3a86d12b1b42ec3e6f6d3c91ac104586f36a4c3c92249c96262743fae51d1b63c8b1aae6f489dc4fd7213a591b5629395be4469829f9fe2ace52744fd3b888e13696e2604996d099f8d32748896d41abc4e5e26e9fc3445a74749b63a2af2f2754d1f21626f584db1d07a22a7626496a7e91458a4b84db1127e24d114586d60c3e5689)
(k 7 5 11 0x1f34313a264da7ace4146e91ecc19b80fe89b089b9bcec3e8729ed399ba934b8b8e92943a8f2c12c24e8ab24cb65347f37a26272d088c4d3254c16cdb139f86dce5832514b339375549b899aab95499d91127e930895283b9b56e55d274d16e49a76272f))))
(br 135
(k 7 5 10 0x11124d251fb0336c88a4a0a532a6e066d9b4235130d03c9fe5608773cad4e4f47f89be42474950d1a23c49be4c77e88d3f41bc2772b7cbf437a3516938aae49194944c91a8e624e4a39b93149444d3b98c0c9889392c351611a284db3911a9926e5062644d4d98a25b6093a9a771321b234c5f2e1)
(br 127
(k 7 5 12 0x1232460a1919b4c74ddb4fd29269846b1dfab924616e4fd03a6c8c95a4673c6edae51132c9367e829e46f52261843294646b73f4da46db61ea9b63855e6e26e9b9f94b6d9b582226d31491d2a4a4e4689d7dcb2926e6d8899b6935c92f44dcb15)
(br 151
(k 7 5 11 0x265c251c341caa598834e62e58ac5c43494c94e922214369c44b2b94587ed24479fab963c1c9c911708d3149504eee186829cb7112a296896a249988b84849395289942622212938aa1a0de3b9829398929426928d728a52645cbf58f13)
(br 159
(br 63
(k 7 5 14 0xc71121ae4634c2a2891e4972311a912a2a5a687916289244b67716e4598e02da94ef0d31c8688da4b96a31112272848df272d0d722941990d25a2c2cb951a2da4ca1a768a95b0b970aa30d07913294d9e56e58db9c7c9234468a194da26f1b0ef237489bc8dca46c70c247388b448db111f27292551439613553391196adc45875264be194da932564942c47d74d14d61dd73239e85ba9d370b6a0ba65303)
(br 71
(k 8 5 12 0x26361a298f5114286898b94ad891a4cabb49b43b96f50a45c2126db0eee509372c5488b1d1a1221b491a69dc1f64688b95a7130ba9d96e46956435a7072464c5233e47a48dca22c91ba68a0fb4916e69a2498b9545948b6c8ce507e3d54550b8492a4624692d7e7ad30657495b515c2252f527a3d6d24124a7d6996428a5121a9ba4b510991eca6461275f69a6cda2db2326c1eedad3111958d38d83bc3646e10ca9b93669ca52303)
(k 8 5 12 0x2273128621e27230dba4c5491ca41eb294d8db3e4e5137150e692ca50f570e552a0e0b172b843c8e5aba0e9b4385bd5d0d10e1e54edb1698b9238687989b951a5b20f21086a4a94a960614e7d4c829e4699132e10928cb650795b96e069b439b46d90322686891ca606b77487c8d723087368ab40d328492548df31370a445dc52b9dca539210da90a951621b070491b6c30349810e6d89b6c1b5122650f03043a6606e55b844be491b9491d1439498da6261f35740e465b088a1c6da228b0f9ab9424ecca938988b2469313149a8a59819b42aed25a60639cd62d28969855d094495549c4c91931b5a13032dcf5c25f)))
(br 71
(k 8 5 12 0x3841b5b663d44368c10c35746a4c4686d245c263a84608a6c4498b956e2374106d1ee374d11b60d126f7087f14d88adc4c4c12c8224df7936b8676246b7088a4e1ae10abc8d6f291c298925a694d21b319dd46fe25692d346db04a28c1182a1948162653fba6a323afc0c3e69613144931a2b6e6e4964644c44cdd2310309a7746cc5ca24a2b32d89d2c98a4b2313670870dbe8a24cff37608b725a98a362b1711a2e5a6484abbe44688d9d88d91b1ebf07)
(k 8 5 12 0x2ae18e59394439c2123294d9b4cb2348472896c0d6e1b75170c4c368e93963639424d162958f1312d949297293b2274d708991e41b4934ccc48d92d1ca46e1b5b88a244c9162c418d126f72a96a3039b845c6ca486b1326d9bcec92a624c6763966f0303969aa569a96272a51829318f119bc4e2e4952b058cb47ed262f1309b958a548e2e3a445d255bd349293994a94748328a51f4f2e9368529323eba5cb239bc0ebe7f)))))))
(br 138
(br 124
(k 8 5 14 0xfd43b9c52a84499523f9258b854a7523465fe4ec5294f3314653cae1e0fe8f1fe937d887a2c425428f77836d265b03b2f8ee48d1ea1899d42e85b5de5da68508f74d458779cd1e24b1726629b6d39e570f15313439e44d8de52847c4e7614d7d9dc9d8ef3b9bc4d96e224647f43d264cc52c8c1469d99bbc52c945293a43cadce811119589d26e4a23226e4a87a79258b849c8dfe11e0bb25439e452a2455e4a937d8a91167f23c3f94b3f1fe2a47f0a9a69967e9389b947d8a514f9592b7782d95495bbd629124243ca9959171462ae432b77a262204591144aac489126f95bbc0b67faf9259f84ce9a2944896e7e4fa4c4cee028d34de550de890a3878877e96227f4321f4d1de3bac5226521e928ef2d87f8ff43e9adb15222cfe87c3843c77a1e536daa42f9b6594e9d526b9)
(br 136
(br 119
(k 8 5 13 0x3ccdc19e5e7eb4d0f09092594dde7e4b494ac4142d3a1c862e4a44a4da930a3424c73d0918ba3a5cc866efb27a55cab8e90fa6840a4c3e912f51eb1d15607e5f26cf22390fa78f52845cc3d134d5887d3a4458f54861e52445d6472c86da791d21cb21b6a254a304a50c616497d5cce58a843fa2c224fe305293788b39c3d1a1e49fc243c848aae12dd08e4dc9b31889113213a5564bcc134e2ea11179b8ab7aa2c204a90ff3f60c3cbb2b)
(k 8 5 14 0xab0a52e65ed3156ff2765cc3c3f83769f2b879251a62361eb9978d343c3cac2b99085910f95d643c8879756284d5497c94958913b8911224790f595889ba865e90b75031713620ea1a5e8909796612914692920e97c250224448512a53f40a5588c6923fd2f11eb125e352ca357274b1c92a3648c91d3c9fcaeb2978d31622dd022dd2d3cc9434e671b7fb941e49121e815b93f27e0c7448f33747c5cff123928fd95c3d1adb06da249a1446a109a692f2fc1dd23fdca4dcdb25e87cac4da5e4acbe3ed099bd549e90f4394f1170f95d2426c874bc458939797e0ee91fee52e92b4fc84cdc878873fe134921221cab2509fbd5ce36d257fb948b90f7da0e18f3b08b8790f35845c3e76559e895c3c43e5692cec92c5e5e2570f6dae51aa9))
(br 142
(k 8 5 14 0x4244994ab914a2c5263f5d2ef0fd7490f5cb6c36c7a91697bbcf24f43d5b60dbb2ca5deb7448fd748775c8a12e54a36c3a437448893a526ef589b43eca13c92944929224db58879978a544dd214a274ea935cc844493b988fd6d821f29908b708f8b9e4eaa10b7448d360a4dba0c797c4c9994f95bbc73c25d281126278ff2f898a1c3ee568953850cf42867a9d9b90f4ac24db7618987ec6c4ae5f1311684bbdd23ec771d245cef7d8db0bf2f7f89d1173b87a4d723ec3ee566f1ce4fc8ba6cb61f72b37cc416c4bd1765898e78d8919dee784ba5021dc3ba4c36d2643eda891f645e620a32b4f443cc4498957236cb0cf494a6221cab6d9b90f4ac49a576189b051aa9)
(br 148
(k 8 5 12 0x24c89851a3552ef11228d1a4956249492bbc99a8d26e529624d2343875236565244696218d4687ccc43d1b2b3a5de48c9889bcc6ca49428c7aa4e66ef5892314f331fc8b08b2c48999bbd1aff72b9c7f8ff5888b0ee49a8c53a1c3fd2577a355211f0708728875b2a4c4492591b9d020a57dcb498b9c4487f3c87952943286ef49562f572843d4250ce549d940935b9fcacc1c97c3ecab11269889325f31b2909968a122c3f666ef7a9d449823eb30743e9250c72ac45b68e41eb2797aa35bb1703d4ea7346c5952607777d2440b7583177e840a2c51a24931cee57f88b12540a8c1629d152c151a4e1edb)
(k 8 5 12 0x98aa43fb042ddde3eca48f28f4388696f2d979dc225ba51a4c3cbd45b9eaff1174bc4cd2d8bbbcfd3b90d43c0cf179be1d261e5eadb21e22c3ba4455a04ef7488972913103192e422696225ce2e4899688b49b94484b772973417f8236e75b889ba5fb2f10d97bbc1124086ebe4945cbbc5197319a6bfc2e5270f6d90f36c468ee8116e204b6da512e524629aef3f69608699d1adb49ae62ea521e3bc1ce330f979490932fd645cc51d3e467709387b6c4492f8489fc2636e5256ef738db3bd070fe565ea6d972750ef39dcaab7f8a1bd441e7696839643437ab747a8f5778d327641deb416ea2411e3b6d887964a54094308daccacaca87337788f048a06861028dacc3dbb49075408e71cee59b9494cd4108144d352f77c2477a1234e0e19ce508d33bbc84a0e7749ae62eb1)))))
(br 114
(br 136
(br 137
(br 168
(k 7 5 11 0x49446a1d171ba45d0926cdc998d324a699b487a38699b4469c2849366f7f1121a69920474a5a95a269a10d40a24e2ef1256ea472f14e439559c8ef11e8d11a21ea6550ee479858e156ef156e11125351ed336cfc2254a13c388fd3209a8921a0f70d2cc8cab8f687212868f66e94a2930926cdd1a1c28d09391ce451d26ef2d8e124c529c2abbbcde7f)
(k 8 5 12 0x1273b212869c28b1322326e9852f22f374589fc8df365137b791a45c1dd1aab265de1fc9969ac42ac9977a863bc8b8a937a6e7f0fe77c3676247430aea967f197c88ca3c3bb4c8da42ab18e48556709bd168925a6094a132d3132e131c3f9261dc4d45a94dd2868cbe6ca45c9923452932d3589190f2295164d08f2951623ceed31fe70823ceed33869a0dae143aac528ab0d39c97e5e5b12f9d8ab6e9f24dd7f1a6ffa69bd133306f525c234c698dee14793914b3b14a264a4a2e9b477793914d3851e89247251124951add849572ac9cb4dff29))
(br 119
(k 7 5 12 0x4bc51642a8cec11e89949452761f5332d2769bca5d30309fa6509589030a54dcfee94867607b376df21459574dc4ed124eeb24e4892958e4950336ac4ab94d9fba44e5562ae4aa314aaba9b2194840957591094087b4c83f9bd2f44ac4448896994f3789984ba6a32b)
(k 8 5 13 0x91a3c21e464ac376532347bd429489494fe07f9fade362b69488b9ba1b1b2674f0932f84c97cfe4dd651ea8cca491d450f3fac850cda1ed1a2671b2fcfdb628c4cc8c3dc265ee721a0fe0f67f37d46563744a66e8f21b3f099a8d3e4a4953324a1c28cc8e9e16f6d0a346d44a49518c9366e8f0a7d464a11a4996e333f6d86ecac4b4b29e53243840a1c9b37132133235b828d4491adca290e4d9ba3c2a4fe4642a4de47a2e660fe890a54496c2254a6fa8d3c13752c64f20be810faa2a3c86a9253537a29fda6224376469b2dcfdd3031d2535824dd290e945e5625aa697c45db76d9ba255214a1629b9b64b335b8b68999bccc3dc95a6ff)))
(br 124
(k 8 5 11 0x739390ffafccc9ea733f819311cf431494fe064cca1a973f73c96470927e0a3a3cb6561463ccf499a7a4f5732581c649692d9592d243315b8e12db510a3b765b4f1ce2965b2b2064cdce275ba0ca7f484e3319c93f1322653f3fb9e862a43cac53b09fa627f73ca64b1714a48cfe9f95f07f3c8ab52cfe9221c8f4944381b68ee14789921ca3994fefb0890a94cd3a879f96c7f9be064641b6460fb36b851e205fe1c26d277233f994448872caa6b8502388f608770a04fe5b036b851e7f9bd2713)
(br 148
(br 129
(k 8 5 14 0x7796c3e8a384ce422e7f34eba4fe7a54474b4c74d16ca236db1a717a6a2474a7a3fc98b6ce24e4849099f96e6e1fc4db043fd83672333d13a47b6e4b2322e1d289b4c89bbc9ecfcf61f4899d2d34488f26ee909bb4cff3d91a644962e1179fc8c4962e7fa888b917a8cdc409370f35b3dc956e077498ff2313a499ec49a25a644ddeb1292609de2df173fc95bbc60a472d2628cd1d461ec9ca3c4c512ff89a345188d0da8f89827a8177c4e9a45c1bdde1667b139c85f44c44e8e1eb47bfa3cad8b136eaf3f8db8406f44bbcd3898b16d9312265bbfc9ba26589fe2ea5)
(k 7 5 13 0x14e897a93f9689ba5f2d8994b2aa98d04226aad30ef5b91228e72234879789b2335114a295bab73b85bd55390d3aaa332f49cb446d4e4945ba9c46b751e49453cfc294e26e9c31b3fbd62efb0dd226864c449a242267e70c6c1ee4b2373c241ec58cfe4a8d846cf64489fc9647097392d1de6dd35250ef51c244c91a4e452452d5cde8977c4d26ff))
(br 112
(k 8 5 14 0x1eb1b4bc07f58cfc5181b5633fa8c942665a9fa8f2f9192f276a327e7f1163f87f51d1e36e725e99bbc8d9474965a23489087549de5e146c11ea9ec8e3228d2110e3f88da251af508f60a7e2e4895886d0b136947391832fa8cb62efb0891461472f44c6c92a66264895895128c519ee5f2373c244fe364dc51ca3b6e73191464c41364d37d3e7b1b9d84ce32c111e51db7310f596c6e2e0fe1aea28d1124e6a375051d361a5249cae65a149a6c36eab11199f951378a31942830d3bac486d451edb2922f837df6721bc9b1123d9367f28e373d91c0c9b84cc95de147999dc92a4e7e16cef28e9c9fc96a626f8186d147479f73125ac1277431b69dc962e23489146102a34fd335587b849f67797897a3447890aad2d276526a28d9faae7711747aae0ca8f21a55e4b5121b3d9fa4e4713)
(br 88
(k 7 5 11 0x434994788f5bc0c27f6d92892cad1b10e24b459f8b7979251124c8d35cd34ff238684bea24cc8e12e711a9092d1ec9ba7b23081cf647414c8f555bfc77846912f5848ff9084dc3bc6cfed3052becf226452b79681b5325ccb4f5928f51fe34e272d4246982e4893bcecf577c36662dc34e26779cf391ea40cf544c245b9133f88931c32849dbe267f9c8b797cb423606609452067b25ab9a6c96a317)
(k 8 5 12 0x1514fc8dbfc968c13d6f24b50db284c5ff65374988a986b06662127b21ac1a8c5c9290324b17a88c713d7fc848d8e797c3492a861d27fa89ec3f87f8493d7f8849fe065f91896c5d0d1ec4f5ff23077a262ed31fe36e2ef523624ad3898f524a84c4e2e2a30d2a32526ee94f6470303ccf64a28b258185b9de6d1fe1a0fe7b13d99a2612e7a6a644fe064641471b8c9de14739a8c35ce26607f45a26272d127217f8f528a8d1a6ff25a90a86ef2764fd3b40e261a6ff909fc81a3250c86a06b94e559309030a29320686a644e6063d5fe79466ca103899fc69bfc86a42ef44ccc2267f5361a2634d81d462ea5))))))
(br 122
(br 148
(k 8 5 12 0x4fd4b210369e52188850cf34b14b218b93f29447a431183b1c23521242b18894b1fb338bbbc23ca58b8ef2420f68f8ba2622db0758b8ef12354a1c9fc849f93f11f230a14784deca6d9fb762edb8891b247210da7f14e888a790cfdf61471b1fa0ef2307f44dbc6dcfe37492461bdb6a92472112648e421c437cddb66d81b84a785bc45fe27f112628cbfdb6525331fa88c1d8e24c466462de6e8f11f3f1195891923337508a529d193cbfe06e9)
(br 153
(k 8 5 12 0x792330310fac8de21e28dff17a5aa5111161de7924d46a523a47632464898683fc3cff21aa1c5ddeb12320a1c851220f593ca942874190a32b18b96948444c3e3a112ab08d878ab90b1c4593747b6e22dd1099f854b6e462a6060a6d25219f8a4b4d1f118388b142a52828ea643a8c753a6c24ea653851a4e6e11d3a9e532a97fba44fd2308dcdea30f88846cfe5908d5488d98888b06870f8b8a1c3ca1c5e961233061ea927246c0c3763a8bbbd4640c8ea4a81a1aef5894f37539206ef9091d29f39247173bdb6e1)
(br 163
(k 8 5 12 0x116a929488a1c868fe25688a2e8f77ac48c81fd123bcac9fcf2a511936d1e779033fac62e40c9cc863a31cb12560f244caddf2188b741ec7f21a3fa667e1527f0fe998d91917c5ba3e062a454c460e47496c6c2433f309213c98f1912611b3f9e532a97fba44b4a5cc48dcfd528192b46c466ae498ff03095c651d81bbd621fa77c349189c96d452f93748c4c537509b51f036d895bbc9d9ba24c991329d9c93706ea3da74f8dc0e42e1)
(k 8 5 12 0x20f250b18790786cac236e95292d10e44c35621630f16223db71b70cec7d89fc36361632b1ba435623751b6dd3c435633f818c70ef44d748d9830d24a24b4b70aa61f1d02248f8787d276893fcadde6391d26e86c6c5490d9b8ef2946eac6ba534a51528736caeb20db3f0c79fc1dd20a936912e146db71110f16c87498369e54a2950d17b4ae22ef5892516295a22c12364953646d4b36e7e24c95a228760aa477a6236e3688a25c317))))
(br 146
(br 112
(br 135
(k 8 5 13 0x11336c36aa4368a9265b72f0a3989493dc5d231162c437b6d1a3bd173688497245d5287212236a6a30b98eb6cea05f54d5c22e99b2a1c36ac4ca9327e8b858a4e5628c4e5471791b9c2e5b71106d5493f97923a488b1533f16154b0523499ce5944c91628e56db88ccc28dce4442da8d8224d2f45884b7488b04738915b87b0f6430869f9b526b1099b752713778c123c1d46d8b916a1222444da54cea4fd5732a4db646c97851a4e265f11349b055329)
(br 119
(k 8 5 11 0x4f5ba4cd2951963091522774b0e7a5ca5f3171218889ecb4b1a5b177c93d25b1714694c45ba11b1160bec544ce1f433d2c24dba6f9983da34815181968efb1266f3f88b252fb2964a5f665116ab296a8a5a6f36824eae7f28ca58f99fd94498c146884b74df330931567745a1260ca4e2116771f2752ae4228e102dd0ce6da1bec4267f5f12984a7e444a39fd82059a3ce5096ea344985525a164aadd3fa44b713)
(k 8 5 12 0x1952f09e12628416cea81a4ca5bafd1620911b5633f0b19fd461a1ed3f8d8518a32c4db0d14b40891d2d3f7cca62ee71111ba609421834548623174092f0653fa5f31087278ff3f13644446cbd46c15495725b2b0a14788f96c5c90aae0ee244b6b12333d969433f7cbec425f22856e2af2b16e3e6ae770fb8d8c151dbcfe1630d296f90f9b786dd5d2688a1c558d3afc851e5252d14b9494634cf76f0da968a346a428f8b911116a929221b2d88dbc4f5b7571b733978f94847c88155ccc4693d11ab1499490939ebe42dd75027f1a634cab998ab90a2c408f61dc32ac450aae0f76fa4cf5f2911423f816c659e9fd821614999499a844996cbea92c22ae92596a23a891589390fea97d88f0ca911f691890cf4b69326628e4fa48589de76a17c9b67f13)))
(br 110
(br 124
(k 8 5 12 0x48c9318efb20717107263175b907297177e87ec4c22d494b697173fdbc7d87ed5e0e4b62e44c3f626137231373b83848d2d494b62e8f509234ce075f0ab4cc99c8e0e19ca6a333327a4f6332381d3c818872751e21294beca9923888ab38c4e8644cab11d4793651d3d48c8c4f6061273d89d4c489029d8c90706da593d91c4d6f3f09129620496d1d470914d2ae7b119586707947922a3c44157a1a3cea11e754ee6622c45ce652a10b29d5297da4e2625afb1f7630f21f68f48d2ca5ca62eef)
(k 8 5 14 0x22687a844089c92987d5d429dbbc50823da6b912643ac4da2669fc24a2c65030325207bafa7f1927f1d8191d11d47a844669a4663a4c5132ab5715344cf63f6af691026594a4e1edb2923ec24d7341528499b63a1228f0b93fa5afb58887cc43ca94988591626db4a0e7ea1e9311a2854a4bc95d160e2349387d26531703fa1d0221281608b93689106321ea67927e23e0e22e1e04f2c9bc2451687819de24541282ef97884a843113f919662627e1e50f5109345c3db68d11e45cfe1fc8f3c8699652221cb936887a3c47a1e8d6d8a0a347914f2ca32a3a45deb12a840ac4b909b2a92f24648c7a81949e54b11))
(br 96
(br 124
(k 8 5 14 0x8b0f63f50e9d14244d0e21c50ca4860ef478c640d0e3fe52db379b41ff333788cbfc6f498b91bc40cdf29439c443887424ca22e3290e8f286998fb1ff338ea6cf2b10938c881a1cde0fe870e7439bc28d527399612810dbb186d498458de9b4b493081c66be63998772927f14bb1a2c6d8fd22f4336a4e52a509da853a73884cb5f621c8f588ff6d90911e96a7717a5a2640d4b286470db1b73f499cc9f917a5d3e521048994f2a53f81c743bd4644cff099e88f2845b116519c44990732a1c29e6f818db7fd4c7f90936c89d2d1e22c732e4ca21c933bcb63fc9e88cc769f0337a7666294518ff3d4cc9fa53171fe4fd0e9307740d0e3fd26a90b9a593d9fd0e4675)
(br 136
(k 6 5 9 0x2b659043c3e921b4ef4d9e43be125ca1a2128754a3406f49d24b216277172db10ea91527d4686da4c84a328d07f439bd024522e5c91307f4dac4f2a5)
(br 148
(k 8 5 12 0x24c21ea5a5d24e7162988fd0b693a4883ce483c8dce812662c5fe4f43cac48e2c42bf1732a0444c7244d028d34e7226c4da8cab94677136369173b8a51dd476721f3d91c0c368424eaa344d422963bd262e22cb11468d1fe212719ca05ceef091c0d0e51d1643c5b072a349923136772068ba4d021047fcbc89887d262f4b4251aa921e7790fa585b1dcde28c81a3cca46c8d926ff40c3e9270f27624e1f4b1161cd2646d033b9bcea24c9d89387d2d4a24c47bbd62db)
(k 8 5 12 0x204a92921532da5d1cff0b99e879126a92ab6c458f21e5022e41d50279a0a940e6a244c794348690da5b6c6d884c0d0ea92a9035054d103137170f2465b7371cd954a4ece721f4b11e849464f5162e4db03172368b9b8b6c27418cf6c25093b0df03a0aa4ea5950d21e8693b8b90f6d89dc650946a4c9ca324e62ee704c5534f37846a3c9b426669ec0d031d09329a46a1c9c85b84826a06331d3fe0610f0ff33a8d1ae777818e927921e47bbc7f843ceb034793b49c65b64e4534b25351d40c64a2881a3db61fc9690f81a6d4a791079da5a25b5d8c8ff126a529a16d4aa3a4d1e2eb1))))
(br 124
(k 7 5 10 0x54a1c8397c7d8a5899fc1ce3241cbe1ec937f88bd2c9fc4c549d448926b13f99424df67f8a5c249d899bc378ba1bc37d8d4b10343aa4da1137e9526d15648c91c4cde912a87f8329106f438ff4cbf4244baa91627f32836c4c4ec64a93acf455a123fd4b1feab1223f50743b9c9e058c65ce0d67f91c0c4993d7ebfea60b70310ee70e783854cfe063f5217f97d3b33)
(k 8 5 12 0x2488b36ca4926a69310f6d88cbfc2750f0f73a6439e866986da4c6d8ff9ec0c7fa7b490dba8c351a434a19d4234ab5152d0434e1a15187b6c436273b2266d95365499510938c8a546b6dce141b3c8ca514b132ae5069e9fb6c1e5b6264da52ccc5444cd7c5494fa8b1e473d81c741b4fe244936987b08d47c8c49a9426646699b6061dc5288f14a45c8bd3ea27f0f22d8ff32c664703638931e4a50de5352623cf3196dac4548e24c89916c699525f83869cf4f606743aa4478de58b4cda31c54cfc264db3344c36b6c55d449d8a69ad8e6d86d21e6dd0ca92e8c718edb4ccf423cf63687fa640fd49a0a3d8e0f27b11a936dac4aa0ef1324d4b11)))))
(br 82
(br 134
(k 8 5 11 0x2c483cbc588b19797c7d9bc48cee24c8d9f9fc978e730bf428e5a2c6220ef1397bbc458db234b60df2b3bc1b66190a2c3bd128d3b8d322687d2c3bac434e5e6f49ccc639261fc8d24d621499fc5cad9f2fd08d3bc6c638db1189846c3c87c6db7512968c87725e936d8b91728ea233b22228d3717308f91de21f373be2f1958897d941dd26b125e444c2fd08b3bbbe8e4e4f908296c5c49b6c43e2e1df17a5849ae626235b66108ba3a398c816e2e810fe937cac6a2c1091328b61bc7f27e1fe3681a9e32048cbe36e77e855cfc88a430377849cbc778ef49c74498d3488a744c466626e9fc6c1de7f2b1de3f89336c44448fe112779fc8ea2e9)
(br 110
(br 148
(k 7 5 10 0x444284936dc5c11649d0e2e1274389be43bc31cc23cd954211377a248b98e29cf3213e65a34c3be42b707744921285027988bec3e48b18e485f25f9f850844aae22c797c1c3c9122427963891a7ec72d87906f40a6c8ba2d4206f44a2d270f)
(br 124
(k 7 5 11 0x13f4c48191641e7f2108ba19432873b08b9fd13392ac7445bf47e85f839113ec245fb030bf07318911faef2429c9fa7f8bcb4518b18881fd632b29e88c66064fe0e50c45a4e1e0fe890fe37a861fb3b499c62625ac713b449c488a1e838754496cf3512c629e81a888bb295120e41eae81c86aa43d558e853dfb031fb170ab9fc1e5b33)
(k 8 5 12 0x4e527130a89c5270f09fd363287c8c4ce1e44c69c84206a31b81c748da0e4b49692d90bf5de16f2d12696bf43d9fa4de37033f8d31a72f20f030911d6b2fd1598ca3b0f99c5c9d9fa1e41e6429127e3a52181a243ee7e2e451a265a28cf277779190f28d1634b5de7da258e3a4309e41bc7f1ea25021e477a0e891171a73944840aba898cc4d1608b1165f9f88ca24484be8b96c1c2e65a0b13a4ce6fa7a7f0312f3c9162c497a2445d627940c3e662aaaecbc2252d97c1c2ae5e7ec4c102670aa79a683fcfe261fc99d747974c0c0f5021fc4669b13256e90c70f44831cdf2b4b5372b30f3cbbea311)))
(k 8 5 14 0xab9ce7da066126ea58db3bec2310fe31e5e40d166d11634d2634e072112da1be46da1e4b5f217c2d9fc770c68d24d6225b0320677638e724c77c3c2274345be4df3329e8886d588a7a462068b18931aad761e22c9d845c3eea22cdb437cd442526789a1e39d022050f6d86f07751a6e06544368a74d96c45e861de3245c75b08de0b6a34d9c5f2c109b888a34a5b62253f4a44d9ce2e5273377ba452e2e5969226d021b68389b36d03191490eeef519b74f9482da049312b8788121eef45b6d137c92d23a63cbc46513a5ccc8b87f22cb2d7449933218e824cdf1d999841954628d6589863c5c56c8a40d65aec74c3515c839e36db23690d04409de2cb213ac748e8ff46db646d398188db6ec646c95c0d0790ca5d2fd)))
(br 58
(br 162
(k 8 5 14 0x91b9c48d26fb116126ef73c3c4992d8488b39e1f2f13f778a348df648e1e43c87c8e5ee1097a6efb1461cf298cbfe5639c7d9632f087a4d5234d3f40894a1e84aa49da069b1908749897a5afb0b949c3c44d46ff54d862e1ec46953131138cbfdb6c1096cfdde36c89936a90a984884d6c7ba689b9b67eef2464de566d87b77b9c5192d22e4244d196d909146a9d35de937fba4899138392b0e28b7087fa1f29276948ffadc74e10ff43e52ef1fe8e894d261e89b6c1f6e12b629d13b0c755229e3225a46477a4d2e531760bf44263a4cc73cfdde1631d12733698b124ca088d21d62e783811eb791ac41fc6da6826e57071324dc8d62e727ea393f778ef49834e5e26e7f2373c75d2112fb48c779f67704dcfcb191923a3b9c97bf5c30d)
(br 170
(br 134
(k 6 5 8 0x6d9a71d21e9fb9c154f62c67e1cf3f7786f2c5a72f08f5894113f8da0eb173899c4c77cfc22e2693236e78eba44ae2611733878e712d3b9cf6f0b63dcfe5ee1)
(br 126
(k 7 5 11 0xe614e81226e922605f8dcbe963ed033790f22629e1f4b103ad9be66a960c7451c49cccaa4cc3994f2b44e3a22687cc489a1e2aa85baf913a90897c4d0f0de25b2b8b851cc61e0ee8b10f4bd0e43d265b89b055229d2b29e95c851708b98c3c60890a3d1623d218b9331173187c4df2e1)
(br 110
(k 7 5 10 0x2b249ca44a484d0d2f8992f25f2987b842e52663896bbe1211e449b421343778ef6da4e1e2043688f89b4c53df611e6f69c6e071d25a84a0641d627092d0934ee1e81c744269297b86660db0f0fe99a1e9309387d244bcc77d8d383cb6531711727b0f06d154e147c4d420fe4761e8b07da05de22e1e8b9b5264b5590fb8b89387a6e0ef9)
(k 8 5 11 0x117256ef22e7798e304ee0de8925e8bb0526fb0aa3bcf62dc9fbbcda609331168cb6dce0de8b1de465b6e91026db0526ff102548a9608b926317232db27eef739531161168954ae4848874262e0da5f0be4326e6f6db05270f276425ce4249dc4c378bf5d1f72d5491722cda3ec9fc5c50933ae92145c4c99c3c84a7e4ecde1cf294eeea4913f8991322e1be2677998fb87955c243cff21ea71ff2b126fb1439986da4dc31360be436cd38d91914f9da6624c8f70be487aa443e621067a4f47f8e13feaf478990c2d82dcfe7b092be3fdb653d0f539bd8303))))
(br 142
(br 129
(k 7 5 10 0x9e853aa6621ba9ea9e320b99d8b3d3e6634cf92a67b190b9c289d21ee114e6f54cc6aec111960bf42e6622e5ba2c234e7b474790d1f629cb969cf43787da8ea331a79317f93116369113589236e9fe7f1b)
(k 8 5 13 0x499df430a5a4e66374a5a4e7f131721d34723674cfc9f9572f89899a7f2f3a5de0d337cbc4ce26e9498a58d307f54cfdd32304397c439bd722e4e93f87f51c6dcf0d11760bf4296c18b9177c94f6388d14e89779313e47cb04449f2dd3b8375024f4843e5366f1f26ebbc6e92d305f2375de4b58e8f5088f12118353549bc8690d979dc2e55234d6f3f86e9951f1714dab9f22266d6ebbd26fb0c71532d448db3d8db1533760826cfee912db0bbc448da748b8a9667519191fae945b6c60be5ce2a433a2c133b0c5d461bd196db04a688b99896aa48b9092d3f47eccc7ea334b07eb06666f6dba526ff27e266db15223db713988a9608793e5ba4c4ef22e45e62c17384cd31a8d0c409196d83fbfc8b54b040ec8b36b75270f))
(k 7 5 11 0xf908b8db49c3e5244c28d270f7ccc48191b708db9489f9334fd2713045a4e630f0b98cc1df33d1b63be5212f36c4c51c0dc21195cc1df32d09e9de1c5b67cca5820db87a2f29182f9ac9293747cc4dc2fd2b252c7f24c4987f73a64779199186d8b8871dea30da7f73ac447be57243d2d27e22f312427dcfcee1473110f3f73c6c11243aa67e28c44becee2dc989bd4773cbdc30d))))
(br 50
(br 162
(k 8 5 10 0x98a341de8d60ca49888136cfb8bb8489a064a61e594810da6da5b2910f8190f948839b65ab18b92d1398bc0c256fd1fa84cce2f7170b7440903252e9368e11c28116270873749b67e204409a73d1fe1b572c727e87b6c8793d7084de7aff74aa6462062069b589b43ed193a4709d26d49a06816ec74919377384b56f2320e10e1fd6f3791b9d621a6b124c4fd1e49bbc27f3791b9e3a2a4b12a21196dced6277608878be77ac498bf45487dbbcee133232474773cbdc30d)
(k 8 5 12 0x58bfc9f8e187893206e140874a64db311c2384c240ce921eb13689339d09385027b27e44c4fe27332aa5a2524fcab13226116a13ba5b332670f07701b228a384a4c45d1343d268b388934cae686f91c214fa58de2e583190ff5c899d654b41e2f2d7c8811529d021cee932268b38849d2d3243c87b6c2dd0f99855a8c4dc2f98ebf441c7e92299738779cf3f8e884c5c96be5820f71d4cc266779db046da2622e89be666fd119968993dcbdc30d))
(k 8 5 11 0x1b68d0c77494146c1c8490f4be5208ca4e530f036c0e5a41d2d94c5d62099d2607191234be660da9312b50b6e530f1fa40ca19fadb4be661b6fd25f2d94c5dc2dd044bbe5e225b62271960877a247fa65d225274a84285d2991ba37606213233a58e1bb3d3a5de89b88818b1778449df039eb8487a062850358903b8b741fac7162ef7fba4da4f49ba2644d0e8d0fb4492b25677cbec21df0940e7ae127a3fd1213d7fc8d32e954c74458ef0d348ae424526a99e83f8e955bbc4eeee58666d344893112a8b6ca392341e7a20f3d45889a8c4436d1d9d837aa489a1edb49889a1c8992f77cee22c1468a8c449308c9edb6e706d9f93d978e755ba5320a937c0cfb3f45ba8e3ec8c8b71dcd7239ea1c3786fa79118b9de544a6a4e1edb2664f48d21e29c871aa24b62473d739173bcfb3bcbdc30d)))))))))
(br 138
(br 63
(br 130
(br 141
(k 6 5 9 0x4ac10a6f10aa522e569f13b45c65cad82b31ce0e793d64a1ca47391a39d4a252d37f97c9e8ffa1a2c69cee26e5)
(br 149
(k 8 5 13 0x790f2f993d5c27d4627c46ad68b939a6e92aefd24ecb1660df27898d31a74fa48cb4443ad644e94a294f237be5821a68503aa3d8e7c934a7116cb64bcc4d828cf7491bd0a27c274d3ac9652612691a8d9616491b2c6f091cf65a1e596c17c872c2484a2431dca911221bd12a52de39549bd8b9a7a34525118b9dc6993e45d3f48a4c3964ecb45bbc3bd8224c47926f90912c8ef32d163e66ee50ac965f272a764e2c44d916479e41caa545a2472a75a6e70937789332c1d596c9458931968b0cb45b253a2b2b30de498b99ea5227a1966f5c9d45ca16f2f96089fab2e713649959319475717e398a5519362c42c692f9116b949d0c4fcbca269a07e4fcba790a7a1a26aa03da2d1a5908d2cac446a762948b77a24468c61356f5191679a4c4426c9d3c912524b30834d46b2dcb0f)
(br 137
(k 8 5 11 0x3049d8dac702dc8c911fab963d24738c7a481d64ee724c519b4919d3493d874b9c74ca47497736cb516ef12665a764f493939491dccb9189d2945b6ae27d972309f42a52077a8d8465cf6465b08b73923659e582f929a27c857483be86d3286a8c9c49a5a7fcfc69a4e167277c8ef87dacf653473cdc5952634e5b434582d8f94fea35718e21e7ee908b48e1f439d898c3cb584f9e6b32726e4f97b13e8b939591134987a3596e5)
(k 7 5 12 0x484ff24229246a2c6d728c9182b327e5ed96116a514a5ca4422451936796597686e59dc3c0b952b946488b5ca4e77170a59d9e6e901269d1463f93849c9e1ecba18e918f2d2968b95ba186d166244a1a950b5b9695118ea70a334ea35b8898543c489733f147371f2488e55c9a75b499ec488f21f33d6087505b6992234cf34974a6c0eab9a7860d855117275938a494da5cf49387b2e46ef))))
(br 124
(br 101
(k 8 5 13 0x7fb2479854cf5ce7f89b9e45b8987f8b6757eb04908b1116c908b9ea1d8228e1ce87acb05de4645855960bbe461294586f16c0b6c13aa2e8f433f40ba5b608e5232c19ba7c2de6f3f89ccc1261d5173d6482e93d2d8f275064db445d367a3d9629b0de936091356495a269112624c49a4418cde8ba188c9bc2cc9e49cf5533b72c3c266ef6085ae5a4defe490a1d1e267f8ff7389bbfe1e28f131df2343b04ea18c9310977a1c22291bbd0ec15882865d8989f91a1c1690ee50fa3fc31a1d636d3c82a29f9bbecaba46ff1165656d95c3d92a3)
(br 157
(br 92
(k 6 5 9 0x63c8c4e96c4e9bc16e462254a7717e22e6624a8b9fa4c429252fd261ac21cd74b13f1113e5b6385493e9312332a1546fb1524891e32546224a922c54bee222a4529433aa2d270f)
(k 8 5 15 0x1ce8b89ecae1e5f0fb429ce222c728c88c3ce79e8811f757a5cdc519579185c58eb10a53ba8df72513e295161467b2321f43ed6481296f68b739232050b1311d409235651104597e1f3d438319670f1f72513d4361e5f588aca749f15948c59ccd3a22d264fcf449bec5293e778996c31df68792922cfba5831d62fb92881269bc43e7a3ce322db4d1de2617c73a8d0e16c4f63a4d4d887a6c51a1e464f9e4ab923928a52a24f46f42cdc3c88788885566874926e4de871987851a144984996e864d29a274204b6c728cbb257d89f13e791264f96c4fd341f481126912e84897553252429b88b638a324e1f4389b944f50d879510a352eaa8514b8ba4df643cac8acc3d3b491275b463d6e7afb268a3045a4d465667b0f1fb0d2f9271e439c9b29285588a4d2ca33ca964ac9))
(br 137
(k 8 5 12 0x29516b307545afc7984fb06965b1feb291d919090fb43b950253463c8c4fa86e53785394a890c743c8c9f2d8c7256e502c53b5f48eb648c21d025293ec1a596e928524a1dc75a688b439274a5ca10ee51161edca6f1295987d21d29458ef1170fb596e920eb4d21c4ae5243b949493ec1aba4c9982ed364e282812949996c438a586b93a674d45937116873c845cccb6102870463d9e68b26e28d0e792665bbd97421d2babc8d82e7)
(br 125
(k 8 5 12 0x3cc47b24728812d8b7648e50814e96c47b249f2106498cca2756e1945b53ac4319022743da470964a8c4766e2046f146c99593f91a1c92860a7e6e146c118222e9da0c9413abf8b8b177d0e4e3be1e24b172fd212430f9f836ac4a317e3bc929de9d519d4a3a1eae930f31d67a534b945d7e49492a6ec1275623cc1945b4291eb113e87638b922e94aa4bf24e7709e31a328551cb46488bcad82172bf147a6bbd230c65348710e93b6cdc2265629a24cbb2b60c3d464844b6da588a5486873708f588b91933f43c8d8f11)
(br 149
(k 8 5 11 0x91a8c88a2c5890e6f087968a3146b148e2249c4d1dcf210e8537b04968be5492d5244e9bd0a2a62217c5988b64d2421cde8527b1160bccac8c91be9a21c35d36921294eac48bafc5662e5dc51dae9ac92535749959149acc5c63eb2a783f2aa2e463acac6d630451aa45b5ca45a6eef4d88c3c5a45fc9caa8e95714ef35493f2c4bf24f25728a4cfc4994ee51260fb4d24f59878499751d99843d6447c3cf345cf424e4e24c4393b5999ac4459338e8930a579a2cee1ac4991c799265d93d2d82e7)
(k 8 5 12 0x29a15311908e71ce7522321459290934ecdd5f4dbfc1825b22e9386c3c1d4871bd265acb62868727c3c94d297179685649bc9d475b73a2c16cee494acc5e5a9b60bbc13eef928efa19251ce4962f5b358ef31c4994729045ca360bbe4e11758a158f5b096bbe8623c77a8e4b4b3d93f1de3be5a73cf43ba5a73d2cac8efbd9258bc4451a1f434dc8c51a9652666146a5928a72862cc51a2ed623cb325b43a5c964ef3))))))
(br 139
(br 100
(br 141
(k 7 5 9 0x2942a57e74c44549d224aff96a762b2fd146ffa4a1451943a5829ea2b109e4fa8c26d4652c8536aa5f6f513605f468c14792c9e0be854e89d14b251fa4e97d163d42754f5913a6d2b60ca8b5f97d52e7)
(k 8 5 12 0x222b914a5f9d27ad0c6993f43e862c4e943666246f5163372472508b69a4286a96f69b24e48445b9e6605b96b1c528e753ccc99a6de75b0772b32d15b9692d53a6ee7868b6cdc60bf42136d26d0c748b6c3e87237a89318230546f514a96bcc51827adad3458c140b9e4b4b0a7d2c99afcee4942a48ba5c265a34cbf889313f4bf13a8f738a9222b32b249a2c2c5828f0a6a2dea22e223042fa2c45c44baa387cac518a59292513f2fc35fa146f550c90c442e9432b222d472b4c6da5f0934594b126a3a68a348623370a32fae61f3b14349851d6cadcc49a21d2124d724c40f321b6a964a11eb1182a90a514a6730696a311223c3051f2550d62c77a8bf2aa448c752c8622fb))
(br 88
(k 8 5 14 0x12718f371291ca60d66570f34c518915f8d30817497d1a13b72ae42fba4ca8524a48cd37785ccec949732b87a4c7798e3049d859958a327692791468987bd47992d14ee714709748b9929112dc73c8c96a4af3ad9111a6e712734e232525228e230f9581caa388c3e766b09d9486d1643aa1b091dee932909084b945261edda190f92bd4e70f607e9dccd8251c44f23bd2124a50dfe9307774a12e72569b92192a771169a6c79863bccd649d0f21f3324af3125888ac9ca566227987d0d3649c50ebe50dde1028d87b04c7a58e91ca445432fc3e765b0f5729de4b4f56e89db951249472cb42b2d36ec444958ef59485534c69943a8b9469a4b2d1a605946d44d363c449f9256ea4d72fb0b33753634c59ba4ff0bf44bed0a564852534b2b21bae594bedea2662965b0d2b21eadd25ae594becb6136812564261a92b95cf1b)
(br 82
(k 7 5 10 0x5197ef517e9105b908444c6855fa241f6b23d45a287214d9e43b9ea05b494092513d46c1048e5686d653751887b957e146772fc4587d49b4e42b91ea39d12488f54089f8ef93a5681246b20f34b21469922932928eb9dfa4dc22d2b69bce22e9)
(br 70
(k 7 5 12 0x2633b15263bec31df61724450b0f31e777f2767dadc60842b055343131305cf1b1ba1cf3721eb324a4949f2d93d8231cdd21a2a50a3bdcec143d2c77892b9c73a1c9e164790f27b10a2672343dea43cf66093dcaa325646dce50dfa2447aa065212b69a2c4feb62a5511518da2e6e95b9c3751614f269ba8b95bce22e9)
(k 8 5 12 0x72a441de9b609e4779caa9182a30d39b9ea2a64a224916eafc50dde3bd1212234eda89091ac959699e5bb2112629b370a91ad24f529ef324e4fde74345a76e90b77486e93e84893565d2596087dd643ed6f3b1f69d93b90a4d721f6bf16e5fba48d82da4dd25f02593dd21728b3cb05523d45bba4a91d221c738f2a354b0652750ea1e4dd7f887d34a29fe879d469874bf6b626f0fa592517e777dd95262635922452e1f237384b3ec90b1c9fa364cd1bb282dd64bfa6b94e97a82cbd4872620a7accc4f2a307db1d1b7ab74286ef7eba63a4ac9594e4addec10fb91a56dd1ea3d4f619582a31a6087946f5ac9e4555ea8972c844de1e147371265f7a92921e5f928a1cacd36eafc4996e0f23ce425d05f79d35169dba62281)))))
(br 136
(br 149
(k 8 5 12 0x21c28d0f3d0c7439eab12b274a949095110eb184c949093f7aa9a14a748e9b7b4c74cfe5224465cfd0e8b2b23a5522c5de2fdfae710e6082269ad35893f10e3751b594f8c92c58e21cbf5496f09f4a68ed321221d5221d8f574fe4a304b92fc5c96f9b8b99fb4e76fb0de0de69d24296924f54f510a542c958e34c52d64e94ed254f89099632c6f93dbc3244f9bae92c2acc85a73f1d34f45832d165d2a253d16546b6e932552f314a0f281438b9172a55445c902324c24f45855e9b3d07931a522de8b43d64b6955588dd24eb2b36081be425fa44a6995acac448a34908a52353fac8b1566a3291774ee424865222ce712246b2c2c4b2478a5518fc4fdde87ac9e49da522049da9a5d0aa22cdea5908459473b5fa25ca1121bc6560d34c903beb287087acb04fa2fd225d1821728b438b90be9d86a8b9ea35530f)
(k 8 5 12 0xbf3a4495fe5b44387991d661ec11fe878439e6b243e7a3ec5361e212877dcf443d92bf1164689b5450e26e4679ba5533f045d25d234cb17f8a7c8c92ab33f7db1c4a45fcdc9fc8dea4cc0df437aa6eb17f93b276bf08d54a8629e8791d661ee514a26e4598e4a48cb6cee1e4fc93c95e613b4fb4c4ed8e0dac954cfdf72102c653270a358c3d96484ab9636d54451ab30f7d90f11226e27a6cf2a513d87a346996234c2a67f0f909d329151638205522069e9b87a1e46ef))
(br 121
(k 8 5 15 0x8b2272d0b19385b89849e963fd2989a34b159d247fa7a2ccbe1fe8d658cb7d842a7c468a4d2c4e96d02b31964b5fe204791fe8d8eaa6273f2264c50232c818484c5532d32c73a06b209637aa416673996a9a3a345993e73a06522cd6252cac65865d1e2632c81212464fa4265b475894d52c3432e522048b908811029f1629d59b742d9660eec7a682fcfd2b8e851d1c73caca71ce16f5996c4c7393339e8e4ac51c4e76a586ba426ca71164854b259988d3ed2508d2132554acca08a9a38a918c8b125adcfdcf0d8d896b1c59aa451d241533b7dc864e276810a9468962cd364d13f4597c296924b6123eeb2a68fb9da140a7acd7c92cfe1ae79590d2429d046c9e7e23437a2e5613a8590aa596c9)
(br 127
(k 8 5 13 0x3bcc7152c11de6388793d8272d04638c75c84f48487c4dcaa511a9092159890c958ec927e6e86396635059c4e7f1d045c4d72237494f418f4927ea95cc4e834d46898b9427cde2e51a3ecef130855cc854a032d166510a7d9ae7ea9292c728c548a96588522e67216498c2decb6489b04f65a2e961e4116c1a6a362632c52d2c91879235824ec4c2a572528f5274f23051aa30cb4263aac81dd367dc94cbb8ac5de22c7aac58e11627df658c944951642b264275232235ea879371437ab75de194a588b73a3448d3773a0422cf2469231437ad2d02dd0f591a3653d3150eb21e54a152f546b9546274f53ec49d0c39d02c1049a0582b31eac726e3ec5ba364a166930a34d9f6f5a184fdeb438db95622c48d246c729229a8973bbc50cb377b742369248d665351b738a349b96263264329)
(br 115
(k 8 5 11 0x46992cb045cde3a2fe530929674c8c46931a5a7a4c53d64c3c7e90f948fd7491d2ae4a49dcf5970f64cac9184f1dd464fc10246c4d473b5282a5973b17e2a4c614663a39593f67e18c4d86d65a2c928877ecfe771b25634e7e28cee10f4d54c8d930d054d361e10ecb2968248c9188728e91a8c91c4d1aa9212226ae7ea065227e9b0813aa94549fb1d2572974bbc44e4646eca42446e12a32465269a49613134693b12b87b044d87ad267627723a0860a272394c9449c93a261a2dc87089a3a7f2984c6d6204f879e429b0f3c8899134d1fced4ae5)
(k 8 5 12 0x4fcf524a7712193a369f125baa424364e8d89ec6e7ea924a1b4ac8819fac52142b1c305ea9288149443a4d6627b3f0cb9fc344997710d60a8d972b27e30443cfeb2f554c3c2048732e562764ed3ee99089dba45c8b75490a49a7c2a51acb9f8b90f553ac496c4c9d8b91eaa7588c9439234f89db047aa9c5f8a34988746ae5532b1961fa36b25523249f1929d51852ae421676c96393769c85f61924a46321d02c119632c21e969e97c32e621973142b051a22c4995f226268d5caa4325163d4cb5188b262c954c861e0f643a4c44e5b4d3f42c93f4391a10e6d10e43cb22da7562cb1ea0b2b9498934387a9274794b741267521e5628e937eba5df1d))))))))
(br 73
(br 105
(br 139
(k 7 5 11 0x4352f2dc9fd0c2a4ce58d337792350ef69b1621099bcbdcf4b0bf41c94a6293a8e8e2fc4c60f219f8a312daaadc94bf4b68a996c96964fc4dccea322249d4613b6558bbc5cafe86fb1fa2756214dc3d260a112a2c14a4a9a7726e1128b8299d46494ef4f8b91ba37503075f8fd1fa9d20a64a6f1124a3f477d8d0533b9e5f2b064c95462e57f3b)
(k 8 5 13 0x4352f14586cfca6a0a4fd52136a9097c86228b998c94952925e535531141657070dd5195227d379089ba8d2127ea988bec25eb9358a5ab2b29d4a990892d349f146484b952898d6d4394a2ca1a4b230a51092feb7291730545cbc44858a6e66494b990cfdcaff0a524ab17f854ae4e98e88d28446ae4368749b622b114606f45bfd11448b15c9d251a6897c741f7658eae44acfd8eba4ea4ac95dbc4eb94a18814eac4e99486d13f5ca2c3a8a5242b92426f4586d1ca395728bb5c9c17275938a31b6d64dc8c1657253452642a6b9451851a26d64865eb945cae0aef))
(br 81
(br 119
(k 8 5 13 0x473ba2c7f90c6599c99a2650d377dd5c22e521d5724cdcb0f0e77f86dbfe5a3fdca3d50908b84c74258a2204e68d1fe32e12b1242458b136a94ce24aff26e3fe663e4e595d3426f096eca6ae14a8b22f090ca5286528a2eb9938891171d11145ca4244ca52ae422f4388b961f6d12321c9f11c0b343b2a9ae5409218e816a2e43a044a509729b56214419cca593f5f29d01b4b72f8996b1721b5435f0b2184a174cde5639c95cdc918e748e7b851620732da14b111691b89644dc4ec8df2116670ea9f2dae64e19432a747c9132da2c32e464f4536928d95b961f05)
(br 84
(k 7 5 10 0x4c4838fb5c8f989a7c0ea6729ae53286750bfc436965c8b921db61d4166268745c3c8e961425f24ec84c9df683872bee2e204a11ca262e57394472a35fe0f5a59b6c90e78b9735106795b044952b88b9444c5f3288535a2e1f6d)
(k 8 5 12 0x2c41cd0e8194c3c4a5b691b9c6097e18243a043069adb29a286e52ca2e1ef912111ef989890c4dfe0bec13fe2e45c8b21a3a502c105f5862e458db60db4165821ba9f4092141ca4973176489f45c92972ff7ca766644c7da3c2564745afc89a2e2e60a4743e4cab94e88160a7e4e09d9d902f921a14ec140c5c40aca44c4cd2b64b2c52852b2656477c8b92761a8b0470b311408529f432df27524a21c8e8160865cf4514b32524a276574964b6e1efd1ce4449f728c12321cd1f0f6d893bed0711d8794d7f89f2230f9db6c849b64f86110a5920593171fe226879497fccc1131187cae9a2230f9d90f10250d12f58bb96da27c4f9649592b8b889bfd1644d3e4ac0fa8989a7eae2451329b2b1228b87b960a8d)))
(br 69
(br 135
(br 130
(k 6 5 9 0x7c994909de7507ba49498992144d6ec91137cb040cb37a7b2b05249137a24bb437781be5694a451ae5)
(k 8 5 14 0x43494be43abf486a343e502197337792946b94838cb243193bc2cc4db6304ba10a6b08172974be1fa889ac89cbd070bf432843ab250ea90f644c99a76cb11154c1c8bd0cbe45ccb41c728dd9086ec86265d23245e76898754ed96db33854cec1d5fa226c954d0d0f870ca09db2cbedb469251119d97c46c4c1650b432524ed0acb64888a140b28742aa4165922264d1451a52b6cf960844d3408795aa69aa1be417f2b10f4999a864844397f2b9dc45cb6d24a41c54b04ea0593aa2ea90a277ae63a13447172fd0e6394bb430c12e9edf21410de5989b6cbf22644e4a44e8649486c4e5e4f44287c3ab043597d96a92864ecb9868b99585cbe51d89bf5929d0f95c89dafc7cc4c429ad922348e9d41f31335b25524446b2233b0f95fd0dcab7))
(br 147
(k 7 5 10 0xb91f25bb949f05ca7dd26082e53f2b4860b070fd328bf7385fd0ca92dc1bc9f4e9d5f24244fbe652122f91f264bf4c1072e582c4c4860a1d43e5052da75b6286fd445d2257174142762e484a085ba193d50cde9182975caef)
(k 8 5 12 0xbf3bc77b2c245f23fdcab716e2fe2683913243077f8dc3e59621ac997a2e1cf2f7f8486db11839072269f19683db51a32dde48484ba43b9ba5f8729525cc94d6ff17f075bdbc8e89d13b071ca3f61b13978e54bc1753a39c8d72c4c72c84978f57e87ab94dd2e82ea745ba423e48d72d3490bf6274b08172881305ce19439d125189917468b693ac17eb6dfe2caa2bf41fa51468757cae436d0206f28be5729d212748e9468e952b95de670b740835c4c86882d651d89bf5924841cc2dccc9292b8ebf4a2f9051475fa8bb24909217787c85932945fb055c8db1b6a541405b2ca7cea296da1d4f982bf5822843e626475079e96c164eafd0ff42db436cca2868ea0e5b3a8123377f9acdb46ae46d832bf50d32c5b8d69f89b25533f)))
(br 135
(br 57
(k 7 5 11 0x21e221760aef06d1ee8665adc8d0cb49cb76483ab6c1bc42bf5b6551721d5f21b66588f3aae60aef2c8949923bdca470d6b740a743286521cde32c7d9b636d971d3a88506fab85104e5f9fb6d1a4452325e88cac88c5cf927eb991735911223177d8fb1ea9ec8d112aef995a1c368be445319992532df644488cfcf995b6d9248d3d11197974889117ca1c32c5d7c90246b6dcaa9)
(br 45
(k 8 5 13 0xef1f2496236d0f63e4da4648cbbd02b70b9a1943778ef89c148c925162db9491322677c141de87489eab111944d255365244df281728753f4475f6ef5c91d2764d898d2473c962e8124a435252b3497eb6d929d1361f4379d4215f3196d84dbe426df36d2521f2757e8176da6746b6c21c9b4ec5d021f31911a8511942888bf5026708d11b376d9293e53a3e60a6f59b041951a26c89288b73a9070ca8d4a5664947dc849db962e48cfb1f30d10a214da3ec5cc34b73a8ec216227d98224a8172c5c395f6ef439110fb8eadb371f288b94ba474325079dacc07543ae5f252e3a4eedb3f898ef44c3586b3383e4d66708d5cd4488b964f6d087428e5408b93aa75b6a9)
(k 8 5 12 0x43bbc464baf913677ac4888a59ee9a8d0de4692b50ddf0510e0d67b434ae26c88a5250e0aef378f90b2b1329b40ba8732acc7d91a779f24a632810fd6d8b97785548865b250a4a489be4a111d4d8f93dac47d8fb8b89ebf5b6c936848e523690ab159835c648c811e62e594b745bb25029d1624288ca2428a15b63e44a5badb1f28686eb6c8efd2528b8e545dba8d40864a328911726d92850dd7ea0566c112b3589bbe44da57114392b1424ad1b4b898439bc752269da568ba35722048ba5689a3444d122274b40974256f937a1dca22644e474b32cfb10226d0eb31f635c5d92394394de8729a3951d448394de872ebe444ca6995ca8124e379727513f659176082ec9e2244c89e1e828d10225f31129b6c96ca1499da1498a4e7565b25b6a9)))
(k 6 5 9 0x13abf065a56a988c1c46827db7453f58236c1fa656da0e9f54837b6c5ca0e9f1b641c815f91c6d93ea94ebec82a4a3a494996db1d21f2b96ddb552414753953aef)))))
(br 83
(br 99
(br 122
(k 7 5 10 0x25e23c46aa4478ce817e9294bdfedb040b25367789794646b255242464a6c9791aa98b8ab0c14da8c36cbe1f33098ded1e234909d492db67e252fd0c947c96964c4495633f878812a4b6ca4c14466efb27e4fe4a113478e94724b3f88897a4b1177846a3c4694b97b6e2e182c90a997d64a688952c461f2b)
(k 8 5 13 0xa906d252e91bcea64913b6a24249124359222f0d3ed528d1fe728f344cdb5c85b394358c179c4c5c9172db6d4a45c69bcc48d1b0f1deff58855bbc60a6df23e419d3774ac4698fd256d33789bcad2346ae60a20b2b0ab8e8609df4d2adf23bc5ca3419dd33782c4c37a7e544c18e92149c37aa5f2fb3ceae224609fea915215286d05728d1224488d11786d0572a51e644d374690d22f3f7d9feb112248cd3588755cc140deb93a882b0536415def996a1421f3721e156ff43edb25998a7c3c0a289234b6294305467b4d8e955bbe464a48b9fe9b1220912cc95623cdd2ab048d0a8d2462edba18b69b737087c853d9fdcc1deb19fc8c94a7a48c9fa535958894cb42dcfdb629b3f90d0df60a59ba046da243cd468d12f468db4bca3448fc9fa6e850a57d94f79c944bede14a46a46e6046ae60a15e9b7342c3e5711))
(br 105
(k 8 5 12 0x74c14274dee70895883ca364b111821e51a3d495b9c95c45126313639c851d2893a87952873a24738ce85589b42428f242893791139c2130537946855885cccc5c9b44d9e54a21333112a31123bdea519e51ae509d44933074bcd4a46ce982d250a1f71d7a874a9442b044965648495c5de64ad217d9e6229f073c2460bed0a39e52648f50f33cc44848ef7a8ef8899c1245b449bc2dcb63ce5e4fcbe6b46aa4339e628ce94dd211469ba162252d21243110a388bbdea11b2f26c4fd0a9194f2464fe37411e64fc4e93ceb2f64c349f96e13b2f89b944ac1d4772f3783caad1eef04353a4f35c5dce81)
(br 81
(br 64
(k 7 5 10 0x39472bbc3fdcb251de0b29172c3c919f61defb9288d2a61e4f11e8783c9f27377884b7692246ef4940e72b72c3c779f607395b961e4f88a142a28d4788d7d82baa4631524d91b225b6c924a8d7f95f29e4692523ccc0eb337f8672362f4b18233c8dde1ec8ba232b87bd41ae5e7c91326c4be1b1b3187e91a8f25f233fdb61ac468a9182fd9793c3d9230f8b891a6c94aae52d13879eddee7)
(k 8 5 13 0x4db6c3951236d0e0f626c8595c461eef21e2564dc3c95bbe223bdb60e77f89b88c3c8889b10e5960bbcf6f905910f7c9e443cf29b05f1cf0f1a88da572f43cdaa943b2416cdb12f6dc64c643c911b67d4d86d0b64dc3c7da5711182448f221c749ca84a14da7b1b636dea1f72b49c43df65b8898ddeb113611ec9196ff318790ca16d1b20a794498c8b86d4cdfe9b6d889137230f2db02cc2496c8c4eb6cb63fc7fd3cf2851b6306461b4f2f51336da462467b60b9dde36d4b1df232122f8a23bc73944db4393c4250a60be47f8e743ca484827c5d0f7390f17c60925eac9549d48893374a1a2127509188b74b24148291b7f98c779fe194cb338e71ce8f1ceff8d96425a8f8b8e74bd930d6d8444ceef12b899237f91387b255210b172c494a2f470792262e8291997b6c46e2e779334ae1f112224446382bfdca8d))
(br 135
(k 8 5 11 0x2dc4ae87050a246bfc3e48982d5c9788d22477902731f2399128595c44358a589b9c4856e4451acb0b7728e77c8b93a992474f539d029d0852c6222c43789b5293dca196b11f68f11177a24c652c31912312150221c1edce3781bd3723888891131131bbc225624ce2218d4ae52db0411372a249592ba6a14de4ace71f65365711438ef4fcf906f359234392944b04ea52c850d67a897c44e6e5408e70738f9a09173aa6cb68764840840b94a26b22248c9fc4d9239d117296d1aa9)
(k 7 5 11 0xf913d3a848b95632d32c9591e204c10819589f7daa50a65bcc828e93a9052421d2a98e83ca747daa6467509d8ea050a2ac82cac95a0622ef07abf53a868c92321f6f57eb053e3fdca1fb2b2249fa1ce910f291113eeae8109f43b255232c7fc948b9feb7021572751fac96d86da3af540a741b685898db8b87a9177e9e492996db7faa4cf1b)))))
(br 78
(br 64
(k 8 5 13 0xeb1798b2484be45496e29217d3ec927eb70be475fa17e66678d88716e67131649f21f73716f138e9ae1e43cef51d5c2086b4ad210eb17988fb136f921e308b790887beef234cb22a445e86fb98b263b3b0ea3bc4be63171464249b1fa87a1e2e7594a84998ab1de49693178789b22e43bbd4622d3f1161173351bbc7e8ff09fc1bbd4650c8b8db6c7e9071b6fd998339492dbf637172a246c9994634cb70efa5a36486668b11bfecae594843aa63af506736c699ac6d8d32f92f7796c838a997c3c7c87d495b6fd4588b0d6fd107549de8d9fa153415651d87cf50e0db45e66fd12997889d2c4be2691d6c860ea5b99bbc7e82dccdde8751808f0f7ea1c44f022130d1e6d3369258791d435257e91b16e97c4c84c96668b1a6a312b41d25878698d4de9b6485911914699bd6cb290b244e531b08ca12f92ec95cae7)
(br 100
(br 69
(k 8 5 14 0x24af315293c4c0909bd732b2427cc95e64849f15999a572f24a4fcfd0515292be6261522a6421526b95cf445d533187892be4a39685c96e49c5cbf4aa4de0b1306f548a2267259089b5182accd257ebfc184de21d250a989d36de0deb93fc289131799c3e92851fa1563622f2f2f927424a39b81ada66d0befd133a4c3e5616509928bf0b26f0f34488943e1ab725eacb4c2f92b5243a8de65998b74be1ea989b9c9990d978be2968716e7e90536a7c5b84fccd532f89889add2f0d63d97de60da495fadb0f31fb13a5c85fe242ff4ed052427e886adede7b27a525254c5b68690d5b9d61ecb)
(k 7 5 12 0x12b4388f5b946e70475ce8f10d9da7a39d464ad2502a9654999a161e877e892a1443923429643a90a39c42a670f4388527a8d36db131878a491d7ea14435fa24afd2b8db45c8ebf6666708e964d64fc5662f4999844e665b73c3d0ea91a64388e9b5960bf7b1338badc15692fd117a4c9c8ea8c23afd958fd8bb4d0a9f))
(br 88
(k 7 5 11 0x13f1ea7387b0f66b87884bd62e368879e45904390e4a1bcdae74d8ab28da6e510541c2456e738d8429bc2dcf27b87acc7c86b2447aa3d6e4943c92b9487d99b2c4acf23e8e747a8d36db2565b89b6d8b71ce4a6569b2b87a9969b99859a149b21c1bcfa48cb71ea9b43cccb639c39e668f0853db942e8fa1ce50a3cea0e50e590cb488be39d0e6d51851a15a6ef)
(k 8 5 14 0x1b61b70f438cb36c379ac9e96c89bf4acc3d16a90ef7d92121e1830f22cb2a942816c28c3d16a90b216499a1cb6ef65ae43bd4627c51b6c46146f532d0e164875081c85143aa58329077a8e1212377887b6c87bbd974910f34c48d0a4ad2343d96efa488b3be42755c83cb2c1e54628c51a25ced32921165bcbdce48d96ef1138494d4f48dd248d95cf24f4d34488965975cb0511e7e87f8d6e70fa36d1d3a9432711d6d8854f819db73d43835b6c6d93d475fae709f8996cea0ea79b9c3be265b2eccd1623a5111e164a943b9c474baa113623b5915299b6c3be669191d159779fb336dcf50e5b03aaa63a0f611ceadb3ea2e1e1f42473d3ea4a1d45d1de9991d163bc6d88e872cb9c43916a15187d09b1139989b51a464ae772851c8c3bd46fb043bbcb237a1572f9))))
(br 88
(br 81
(br 119
(br 153
(k 7 5 11 0xba3d5b63d484a14a131a3c1b481238adb05b63fce9508c10db4488d11b6d2c9e42c9f445e566da05ea39d966708f136a13a8e78b9173e440c24849f2af89b8bd8cb60c6b91f27924ad31fee5908509d436c5ba1c5c72ca5ea25e60a2f0d182f911245c60a6d0309a69dc7c890a6c60b2e465041cee58791d2b246508c17aa6d0287)
(k 8 5 13 0x4dc928a4b6e521b7299bd2c49529a5c4c1eaa536e528e834d3794dde232b2224a6261ea2fcdc535f21eaa5948d388ddc285d35f9581de9a6db9e4e14fa599c50b1d279193d5647aca48e93d8887552ca1acc265e121a5a5f132529792f638e71ceaf8e797d2ccf230cb444db1432f2461d4b66d8cb60b9cce39c5364663cbcef2717d6c1b42d9243685b24db4144da8492f14b2372a1492a12913b9093ec84d2d0e06d3e9134ac319f47c946da184511d249d2bb698d0a4a47c98d22770f995888a14a17da3c95888bec50caef6a5a1c8747))
(br 135
(k 7 5 10 0x11332cce890ce8f196dd2221f51e65b0473a2e44cc163859225ca45c9392b3cb6c63a1a292e740b04a1b96668d0446933b086c9d96db14215d972bb78f926f1707965b6c45d0232db6c1286e599a6c408c13fd8e39c48cec9295d978e760ccdb719)
(k 8 5 14 0x9989b0d35cb1de61a72b11a69c343ba0ae58985cb1c639b6425caa19ba8d21a6da6c738a54a48520eb963b4c5c89dae58e6dc649e14ae536cbf2f1f61f6f9ab8f39983ed8ef3a78e736e5e324485f6c708db25cf0d10a4a65a2acce609092e419493251cec1afbe64e10d8db9c73c8c8b917246db0f2e573943370b23d5023c86d9177c9dc3e4ee3c9f582123739826572c946db753621431b9c608a1a6f331dc5c41e563d537358c17db1c434fb4288dc35cedb045e6ea54250a3edea227511832573b951a8f18e3942e4da8bb242e60e4ce23213b87549440a6f1724a9bb950a39439ccba5a66db12519e2e0797accdb68f22e50836e67250f99986dcce4a81648cb24b4924ae5909dd3628525092c5ca5d2592c71ce22e7399c9b97e66db0ce214a1bd4be2123d6524f92b951aff)))
(br 99
(k 8 5 11 0xf344c509231910d79a34648ef448851dd227b037c4cef428899dee9113749ac0f57fb94be734681661f253bc778f91ac77a25ca8548aac2a8f3428f91dc0870f959f711778ef508911cc79bec87923445573310f166221bd19489ad1a871119b9112147c8b91fdb4de509131ec3792d48cec898c928e7342942fb3193b43c21487a3bec0d6fb43ca2db14252bcc878852e5f63ede63ec99c3db6638c92320e7990d3945e22e87b6cfb31833a0417c82e50c9608c48792d798e98bc34d685107296f32670f182444f384876922e4288515c9dc5462ef5868f510992bec44c3dca734687a92b21e7dc4522434cdde8f)
(k 8 5 12 0x5d7c956fb09ba183bcb42ae26e71cf3b2128bc964e2e47fc956e494a483bbfe4a8d0777fadce71b20a3d8da7c8634489590c3c9255590f3324aa1927959cc44a14a481655733929de5b88893aac59a6c2ae4f133bc2ae6677877a1e265b73c3c7d88ccce3610d9991919273ccdb61131912b728e76da34d68f266292e524692879779f5ea052676596d90d7c9f5969b07d10e1bc729df4199859b74d6794d96e1ec10e54294210b3310aef07fb9666394749727f8289edde7742a35562523e9dc7f9073fdba39c7dced257287714333779e536d3)))
(br 81
(br 130
(k 7 5 10 0x11736c1cd926d22245d93211135cbe4a49b613f130b26b72a344acd61fec92571190895dbc64c4d3e286ff05f27c6b978ff4269b1372b4c1d3292969648d2f2474b89888982590db854847c9827724648e5a88a7e4e1421b4ea4ddb652d2c97a226da27571d2888e727db65442ccf49bd352f0ee9f91c9c4a61e3a626196a4b6d1195dbc86ef)
(br 182
(k 8 5 13 0x30416d3b0db77b9d82250db6ebd443d17919171bb09a39377fa345fa1e30495c4d52544e9778cb1de1de4947a04608d46ebd51b1d08bc860e3fd215c83d6862166eff43dcaa517e878e940917242b95292b21e3957e394729fe5f9366e8154895bcce522e9f22e45c90cae0ebf045c1d3d998f5a19439bbfda618e41d378ba3c4ee0e9f12b54cf445cff2570f99b6d1a14b29246536564ae135b08b9ed1ddf11095cee0e204999cc44e42a58783cb6c52cf29f0876d86107adb339647aa051a44d0729645bfc3d5ff5d2763fe232120e2228f79cac4f91152dff1769b2489972256e5548879e6b98c8430c65b295def9)
(k 8 5 13 0xe71ead33bc484f5ad85090e6e39626284f577d942ad163d5d34d09b88773cc41ff3731a84465de4664643db65b548bf3bdd27505cbee8e43db642473cdd0221428502e977c744f9de0633390edb65a3a27c8cc8c33bfc77a065208184bbdd28d0ab42891bbd0f08777aac22e9651658b91225d03ec4d96a972be455845d733b3e53e3e47396490a2e855f82d39ccb8785b1b64d09f50db6cb4690706b79cad210ee73c341b485639134851745bfc9da7da6c9)))
(br 99
(br 182
(k 7 5 11 0x28477bd451c74aad422a65a3a5ea8d0e9508db3a5ea04f96cd6c120ee946ca47f8db5ca9447a1e06b47c1c4f86b2871345bfda61cd1ac90c98991379be4a18d399877b94d3958e53ce76276d3054cae1e14d87cadde871e612b79a3da64ad526b9e8a188d9d93350cbf073bdd211a2348f95c3ca1bfdb711)
(k 8 5 16 0xc62e4e68711a48877a04c974aac2e90e1d2d3558873d89f6d90c898f3478e913e90c1c83b75ea1a6a511ec9429ac0c17dbd445a863a7c8f31e72909f7d88722cb93a5df1d3e68e284b323a438ef74aac5091a3da3e463e4b911672c4d4a173211e7137f8269cc749ead3649432a43edea8d6d845bbc4ae8e9db4c3bd16548a91bafb156ef438a934cd73d0d3839dee912b21f3346b6e221b2663250e22c8f6d8c91928721e4590f47b6c1116dcce1e36c37a1df7371923265e20e6f7488f6dd6c9a41c34d1e36d92851a64ae5e50c87cadb7115c8a10ff509d27547423dcaf908b27cc610a9f69b24358a1438870b69f54a3626174285d31d10ef90ab978fb0ae50cad0e10f2b74c45de35))
(br 105
(k 8 5 14 0x27c1df339e949899dcf51563d53e1fee52669f42872ccc5c8e986c5c5cbcc4bd2172bfd1621a7fa2e82a50f54f8c1242350e98b8ff72cc422d07979d2f5b28a13d69a42497a2745079509ea1eb215bb7445e0ee93a83d4d7450ab1ea9f3c91354ccd1a39472a7c939ca8b52ca486836a2e2e5e70d242ff459211ff134fb2413f339592b778ff358779746f0a177a3c95a7c8bade5e2dd3f23c95a7c55a56ef748f33ed170d6117a6c1d17331172e5523ed3e5b5f849d56ef1563ce567da7c79aa4838ef3969a3fd924dcef1fe9b92b778d4779ff6d2e85c8b47f9de6f0be5cbcd4a8b90c444291a4851e2148d11190a3dde3bd4520e9d8c90fa5d88c844acefa29ca4ac49cdeef90a95164c52b05b9f9ff5b1274bd0a16e464852f95bbc524c93c8e53250a14ae52dc4d3f05)
(br 69
(k 8 5 12 0x27c4913e24ccc1924147c3c40c648790221e5d889132576f82bbc2fcdd879132265d7c89f28687db54a05d17f2b87c442fe2273a26f90de09b114793e13b95c44659acbb0512d8991187a94c643c2bf3343e86f98c8e70ffb6a52a514d2e94d50e1f1112b8894327b6b2e9215293729224687111114897452622a587c15dee510f5f884ba56e3d5020f232e8a879d46d86773b965227c658d4196db2fc6a7521e20686e57c87fa1f3d394395b646c2f8df3320e7990dd20d41ab94a28113e1de3574891103331230f7297622a9)
(k 7 5 11 0x7dbe40d6770b2753251ec12a4828879d8488912b91d444db1b617c6dafeda5b99a1d521fe2333347b0446879ccd2f102bf43aa4e71b03990f05318cb41423e56575df112e88f2cd4a44443acc28626204d61de8106491ae744666636da3d8213388b6c7a9ac4686dc45ca731412e51a7c85988913037cee226b1829491736e2333b696d530f))))))))))
(br 148
(br 73
(br 114
(br 135
(br 146
(k 7 5 14 0x4ad66910a5a2d6622dba991164887b98895d5dba810b72d837a440bcda598b71ecb65158889d442a53a5b96cd62a4779ec88911b393b2b153b39526b51c8c54df628dfe2a5b6152db122426a72b888b1a49cc4593a5b87f2754626c9d6db2c48eae39d3348ce24c5164ad336092b0a3a2967a6c8d22256458aba26588e66d2a48b3297f4d07b4883f9ed621c6268da99491f6bf0f61f74d36ac56ee1)
(k 8 5 13 0x1310fe21cac296b32a69223513130e195931297135246ecac37552561b663050dd408a92c5133d2624c6926e8fb3e4386aa9ee8436524a2a24a4b849e8fefb1499194946c4ea61035f891acc40c0e973127a40e6210ea748bed6f4d2460b6879d851aaa28ddedd242385b6242b19df4da98874ee0b499592b4ec526569da8c37516095d66ef4948afca48a36eb6e33112563ed313d88b5294928dba27afb1f6c10c1a2b7436df636e77312766d8c1b9a6222ea9a04997d91eca263192348c846d158223552226a91826ec6546152264e313465175322646c15121badb0a9a9bec95c454939cbc5985bcfce64bc9ec64978e14ec4d161c54105f38898d3502671ba70a75b611a709de3746e9945a672227f1ba70a75463e53d1de23546892624491346b060acb))
(br 137
(k 8 5 11 0x1436ec4497b2cf90de594ef1b74333bfc3e47c9bce917f43459433e4b61bd967f2be17f392725b7d99627c3e4dedb112e90de97848be46db8448939709bc2a6e1b59fcf6bf45c9c708ff46939384779c26d4e8ff1c24954844bfc379f6ef48844bfc37bbc4e4afa1ddf6b06f6d9ed164144e8a9274a69f13993afc708679d88b24512274f6ef2d9493a474a7ce117e0e777c24e14ece4ff0317e2a45fb9c4f92b5fb868e23474a7c7c87c9c5c2bf8b8e90e98bd0dfe374b10fe70afc6e8a93bcce5b1126ea341fdce2d8e78bbe4276864e656ff998e91ce5f9d22fc9ebbc77d4e9a891f27f94b74a7c1fd4a51c9ea25df390ee479392634d4689f2db8606384ff11e3e53e27dff2311e0ff033beb665b9c3e6321ecfe1ed2129a73a127170afc8185f7786b194528e136a2452c4e4246e0dc82a3476714f96eaea3)
(br 129
(k 8 5 13 0x52afe231920a2fcdba6cc40db98c5e9a4ee22116b716ebf1468f22e16659489fdd24247f8d35fcac9cbd41b65fc5e9b3138882946748a3146bf1a6e988cac748b73a62f312fd6c7d8ff8888f1b674cc62e28c36d529f2233f8ca9c2dd2221ca38c89fb6cbf0d3748d35fa0b2b88d24426721234908948ac495a8e22162a328a93a445187348d224ee57110489bd4a91c65d2ef03e839afd22458c89fc641229d22cca8711932b6d3239c47873c667a871de1ecef27d3932891bbcb6a313f8b84fcfe32db0da4fd1127f095ba32bf4083da451a2dc1deb34894d408a41ee7e9197f110da6983da46650b71fe9a81148a334c51a3cad8da7f2cc5d6325)
(k 8 5 12 0x84ac4ff3f12b69869844b4d471127b2784884844c854ad30e69ecfc1d349273672d6a1a7b3f69c8c598b31232374a7b2782bbc979a60febf36e4e146cb84bec959434c495a8e464cc34ca392c8c26e6628d2591d5e124fcdb045ba6860d35897eb792ccc9fcae22ff1b62a5211632d7d9430ef74d6c3bdd25f8e92fd1f2b1d298838afdf7273f8db4646ddfd2f262b714b7f84c4e2ff6d8b73857f43131ad9b727458a1cc488cac7fb6c3849797e717d92f7a9d211efb11aff08f7ddbd4e3d64b4b5192b262e724aa5bfc52d468c87f6e8dd3b8dd4e4518995bd351996beda717))))
(br 105
(k 8 5 13 0x8c81fdbb6f88a8c9f9f67f8ff1ff1d20ec99789f41d46a90a99f9fe1eae10755fb744fdea3d4379d5c32b27ea983c845f8e98c874a964214ec1257212fc52ac63a4e4a3c1cbf3a5ea0dea92fc608dab192c0c3869220e41e5749a2852e928b14951a7d4a27e989943a5823a484a3274b066e7511628d3ea58e8a18bf8cd2c28abf95c1c58bedba1f63ee96a3036a65babf18236ac64b171233a80f72152c45121b4476ca7524644656f5409094e49d0ee4ec943b8593f82c9fd218b845102ad9437dcdca324a8ca75fedd5882571752bf5d2ef13e2444fe56c12564c64e16e599fa2c22c9f96e5bad84dd5e569f2764c64e4c438a62c19f858ad64c5833f959b6064844f89f22516a5256449361fd633f13e0db6b9f93b2325a1228936a3a2441646d3fd9cad92d4ee872791ba5df05)
(br 81
(br 119
(k 7 5 9 0x21e0b709a1be44266691c940ce5981bd47e91d0dab112b33a4f2382ba4898aac26561b430cb4afc651324a368ff0813e5432baac2666594731627f13a425454099417d374e9334ad16750e245a961edd)
(br 84
(k 7 5 13 0x3f44fa1e7da7a8c89f0a155e32ffc39031130fa98a125650cf6124f53132d4370853c643fc8cc5d823fe0e45c8bb9d0fa9d15fa7523a2047184881212712068b9fc89c3d921b6430bf09329032070722640e2f4b09f81cdc4243f8eac14fc8c959b64591184c3ea72525a45d072d8fe40c8ba126d12b4fc8c4fc1d92f5)
(br 124
(k 6 5 9 0x24a495faff23a82c3c43ce20e4879c4eaa11fa2749da96fd8796c2d90f6584ea8422e96bfa19fa284bf17f5392b8420e3f9fb6510743dc29d3a832a2c44d07458e1849b438a129d9294add)
(br 109
(k 7 5 9 0x12f2e327073a39377095b2333713a594fc0c305fa2f839b049c925af942e147c5c2863a8c92d445196e850b04c3a22dd7ebfc829fa4141968192c64524a4b2c86fd60898bf460c95c2204ae9c4368874082f9d4b2fd1fa21e4ae10da1d5022c88e9d4a514a3d8c88770e55bb0f)
(k 8 5 14 0x414305faff052bf63249627492229291d7fa0f3328a3245f9c64a4260a42492b860f5707accd7e8994b7f8e1879051f683bf455e0ee14fc84295fa3fc777a8608e145c44fd878424da27cbf83bd42fc7f45bf47ec9eb6244b29fa96c9df6109409c4e109f4bc8160c64e9194899274665aa52321de9213f4952bf4978711ecee1faff45bd4a490f9190f7088ebec7eb9c7ed258325a5c5c4f8fd368911ec469fa810fe6d339194142fbf44894b11aff7a83f9ff31829651622c57e6e95947409eca5098a1337829177a9b4408a54b42fa5b7f4f92522e1e1fc52a2c3d6123a65a9fafa3444d3182c9c4593e21f49496962744e9660efd6487f90319424fd2325887729638a7dfaa510f2967da7e2627cb18c8777ec947e8fd36c158213e5b1b41b69641d921b4b2fd26e1428f83bd5c303)))))
(br 84
(k 8 5 13 0x1110ee4264b130f51eb111f3438b81bcab551f277c96268386dc5c84c1e7e8b1f622edb20e6d9d5fb270ca262db0a7439316daca757e88b8a70bedb9fbf44fc1deb0314936cea53444ccb318e8204dadb1164251a41c919fd0f1392c3c8b889bbc889fe660b37eb6e4e4dca4bf43993f91c943ac8420e9f92c4c4fe62db8191d2462cdb7251232965f196b324648d3a5b29659a2e4b1387b244f5138790f21e29c87d5e065b27b0912f459bc84a2627f6b2275781844c4c8ccf61e871f655e06465fe1973d87903232ff27b0f37b6c878de41d0f4388b43db61f216cde29d0e6dc66cafd3a9091b68390952c2d9fe273311a475093a8c94fd0e41e263fc4fca69f27e227573ada5b7030fb48e7a438e126db62848d89c3e4ac1)
(br 96
(br 135
(k 8 5 12 0x7565bf44388d0e1a99d64a3fa2c6e81fe475392acc41470ac49b2964956226c44cae0a431c31324b4981893ac525089a467ba58fd95c156614b3916592b84c91c282a2464871294c99c86f448b2c947570e15b66d1f62566765852db6fb7e8b10cf13468cb45c2da1cfe384386aa44c47a98fd9ea1d170b621c184a9b9cbe6721b6cea811c22048b1166f8c88b49e7a4e54a08122db7194f438a95fa10736a6c52e4e7e8fd3acf60af9)
(k 8 5 12 0x95c5c1bd3611b1774bfc6584ee72b327cb713046c4e5657cdb1faf9208db22e27df31313f070e936e863a438a2edb7ebfcea1b6475d2ff1259cc4d07528db08cbf43ab75b64260aff1c221dbb079fa2c8c8db1416dd147f7d8f922ee922edb7e90736c899093abe60b270da4c6661b440b84439b67313e5b0878cd96ae11336aae9f4e54a5253d1190dae94fa95fa292b113f130e2598439bcda27cb69b09f9f90216240d7c58cfe6613f3d081af9fe102b19199c4fd0e589ceaf190757c89f9cc7ccf50e3fc4dcfc1ce7f1945db6fd9289f256fd0aba7ce2f9029969919bc5b4d93b4c5117e9b60b03))
(k 8 5 12 0x41c2dc5bcc4db5522e41e6626c2de0f330815f8f67f20efd8186d8efae96419dde2fcfe36cea810fe98d261f2527244c91bbe4e2b29d85956646ef13698b6e1e2932524b231373181c1406f45d0c90a7afd3a841d033ed021b47ec5db6397ab84465fe50e2e1f2bf8387f9f27786baa8ff92c4c265fe18626db16e3d4ff8390722e5f4cafc3d62e5f840ac44b899fe664f48b9b7313847785b265b62650745d542644da2e811b6fb98c961edd))))))
(br 78
(br 122
(k 8 5 12 0x1a614b40bbd471917f1b0da5187922c22d7e9908ba4943a5a05fadb16e4ca861328f17e6dd0c13d023f57f0713240a867f99840d6c1fa81ad9cc409fc22db6588fd26c3f9fa4d92c3f5473fbed025b8dc5c20456d16599badb13659aa62e36cd30fe484cb4f8cb54c6df611745a0423e2ea311748d462cc9f22c4ccde4fd6f6590a243ec759093f2db1b43aa60e36cef1de6daa423db66d0fed316290843a24da36c3fa1d524fc9193f2113edb13ea34096c9c8872c636272fb2c60e6f81b8446e2e59917132b3133239288dc5c84a2f256e87fc5d091fe818ff8dacc3fe3650d1b8bb74a0c96fa05b8dc5c9994f1373f50e3646d62ff2720fee10e1466ae438dc0ecae5)
(br 114
(br 101
(k 7 5 12 0x8da7e5b4fc0c5489f8358e64dacb742b8f27b5bc3c1de899e9239287f12b9ea4a7b24b2387b9c3f85b9ac7f87848c0d0f6da644f8fe54caecfe320ab40c4c4fe4e598ae86b9f96d133d848ef1373f0d6205529f1b67b0be2365f42512871239e838c4c48cf69a658188c85f224399896c19c3997d02ab0ab40853517132790940cd6195b67b87b84778ef448db113091163fcf53305)
(br 115
(k 8 5 12 0x710d66da647091b45cdbbe837b869a24487b8656890de2668b89a1eb30a7878b116387b863643dde2ac7c9ecdb5641fc7d7ca25230aba3a460898da470f3e4dee189d2434d1b1330525f0fac91328c459430cf6f77a2612424f9113a1889266367f11b89c3d5242429a6fa3939575f2166412fa8984c4dc33d25e2bb3f1130f8dc6495a3645c2dd670fa78596548c962166ba4522644d334d9183f9146da640fe457c96cfa266b34e41ee9652d0fa8899a1c8e1325)
(k 8 5 11 0x4c41c4de43b84a4ac46d90f9e8ff152624f30f98a0493913244488ff27465025889114d328de8f14634c6f899fdc31b0b7398adadd095889107cafd6e266f9549de730fe5490937c8d0325162385b64ac4253270c4c70cf6722443795245212424fe44d22990d33985fbfe12b1928fc21e73488877093d588db1df3d22e267175f8bf0ff3787cc5025ad170db4081cacdc3131f244dc33d9c8aba05191663fb84ad9318bafc8c919abcfe36152db22e4fe322133f0f64f83f9cd234dafbe48b8b784ac64a5b)))
(br 130
(k 7 5 9 0x36bbc89a0e36cef3ed244853e21e9b6d887c8ddecb1de8e83bcb7499f8ef4964621e79d4469d26630320677aae28465929092841bd16425de1131d6db9c9ea4a49cef848c998c0cda2847148c1fb0392c75f2c1)
(br 146
(br 129
(k 8 5 12 0xa90da1b50e1c63a3e9441b47228c2da2c7f9b6fd7c8ff13d2db6c5091d0e67a87549d411999a6df220ac44769658851d6c95931a5dd5fa21c262db7edd5522a5097792332c21ca2146714f4725b3aa048482891d879fa871027b045358f67f2691d304a5bf42c4f67f6589b040b053e5b95f1625b4dccca588d8f6db2fc86fd17e2c4f67f2589f41c6d9ec26d82204f70f1fdf61027b08ec3ea29b23afd44d46c9)
(k 8 5 11 0x1c9eddea30fd1530f6d81cb6d1e751a62c4aa43c84be484bbc21f1798b6ceadd052cf6ef518651b652cf6a32880e546f91fe3e69e8b2260e31d1cb6cea21c415888b1162c4fe4b1f209efd3bcb6a30728ca121c4b675408a326c7f22c26e1e16e4d8f70f4092b1831345bbc51840b05fa26c40889a2ddec11de359ee1edb64b9c3f5197f86e8ea40da61239e0e3246ea0f530f33be12899fe6630484a9689aa40feff9eacc7fb6e3646483bf41ff1b7eb6c20612ef518811033d13697a921172b89aa4919230f6204feb164bbc3f5461ec6e9d5161d5365bb6e1ecb))
(k 8 5 13 0x7f206b3256818abc6e62c9232182efac91b09b99903219f24867b0770881be445933a1c647c87b6d95236d9632c7c9c48790fabaa607311422a421d53031032d9422c5fef98c8e10db8190c819fe40c86a998b063a1de6d8e48bbe47e943226e17c8e1779131ff1b0b71c5174f66270c3db6a108b8987122c3d916b787b2dba0f381a0481aa40e273943172ae102e15183cd031943c0c508e21c4dedb1c8fb1574fc0c37a270f54b0470883c5e1226c87a1c5361e28dfeef14610e5b0ae49e627987b6d421fc22e261c48b137a4ade1edb65b76aa75)))))
(br 83
(br 122
(br 84
(k 7 5 11 0x730fb979b69f23a4dd3e3f4db9f9fe25f0924b478b852d0e51a135110946b96362364be129925e424819f6438da1cdb3111ba586f24821a8c33b6d021469092ba6c0c8b8a37dc45c28923632c9b0fe8d20687a59036d87fa34d3518778aa36ca344c44a6c0dc323)
(k 8 5 12 0x9fbed03206e9044bbcc23bce936c149086d26e1fa8109f8d9b67ec98192320448e226d06d4852388b75de4944fd098db9dca792221ff336e84498408a892d83ab74f3216d83e8ff31a243d92d469c47f8db589e5ca3bc3fc8db6dba790fd81b24da0db231f640e66464db40e361f71b0db44cce2e231ca3fdbacb22e7791734c7ba68d3918ff1fedb3bdba292327d9fe1334dbfdb608e1dcac88c8dde4340a8c3954a207392d8369d2750f6c93f8611b51711145cdafb1de3eac43da2e1d6064846d7d9e51e45cb10c24b481a7cf34924a7f858bee2ee54689fa23333eca5936545b7030fb51e0625e6d91e660e54d91d4fa5c5c4cdfe4ddf61ff4f0f21f711479b4732883f9eca307f72aca9b23e2e4d40933097d4622ef0ab99848557110fe368fe56ff036c5c36d031974c0c90921464408db5188bed12c7))
(br 114
(br 129
(k 8 5 14 0xb6892de82cc40b69f3685b44d14137170e98bcfcda22efb449fc26df21cc895886f11221e6673709270738b8cf310e6e140b048c8b68785b9577096d0e26c9921287be44c8212f93fb2d026b089212f93f87dbe4b6879e87f21efb1ac1bc37cc45368ef93fa1ecb0c17796e2626c8913f4496db6a90db448e13bc60c44db438e143ca3bbc70a6c879fe893d8399e444a1ecb035b85824e5257c92546e62e7408e9272792925269a8908bd368e7fcc51aa30d321f27408510d358893ac56e5b9f8db10f70bec9f86f87887b869acb27e4fe33257c8db0e2871c2388fb36e4e6f44a4416e264fe0a1d33f8b84da7c224a28b96cf208f93ce42da7d823fc8d9fc3a46f0de8f31a2522a5)
(br 101
(k 7 5 11 0x1052369391b9f893b8612fb0a398c988a9195437cccc3c982a3c9c16d3e27e623050593d7cfe1c28707dcc5128d25699d7c468989650943cbd471326626d053793326c6ea649e152890afd356b7ca448d152484e311122245212782a69a353c92f1c23551a06562a4e11ce4f07197c4454ade7f0f)
(k 8 5 13 0x3bc519275889152cbeaa46cef4f6261c2c13e4a1cfe32fb0c113ea589c142262644cdd4692b08d9fcd326ea344c4e0a2dca3286c706f2a4fe36d8e5188dfe5ac21e33592ac38491a688952890d34a5abcac5667e52aab1b878272d395bbc9b92b69937518d31ec69aaddf1309ba1946156b18799cd0d8eff1f843912748a5a48c177c4c4692589c248b919558a510f3f8dc3cb711222464b744d1b4891b44d5211b37a2444844a62713cc15a6084cbc7b89d6c0f6ef8983dc4e1e7fd2c8bb6c4783dbfe864c6331b5188b9173fc7b89d6c4788f2c4961c5a72b03d913095fc59e56ff4fe864c53f8cc6cfee7)))
(br 129
(k 8 5 12 0xa9324136f9548226d38dcc592650a3548a3262a97988f06f93a2428d127105b7086f87a1c87afa0e2f9409ff65609d42627f6993908f89a7d82a50a4a96c18c8e19e874b4c28e1f31a2869a7cc113e69ba448a723a48d4f96d4afd0b609ba4bbcfe4e5230ea7f262996384c61e8724e895189199248c77b1cf248d242d8fe27c7fc8d8e26313519451b689489643aa621fe4614977c8d8e27a98c9c4dbbc98cfda66d748891fa48d0ef913117a6e0ce5b44895a62fd212ef439b583051455284fa94fe1cc0b2792c4867f638358f68144d46204206268d0b66d994899d443843a8cbe3bc5b67edb21c8d520f932cca1521bcb7231522ab2cfa9b13e1ccc6414a5b9c73919b6d35de3fc9f27b637e8899d448cea7969a3c5184dc8df21947321e77a8d025b437bf426ece9fbbcda08a5b54a1d8325)
(br 101
(k 6 5 9 0xff0ff0fd3ac3dba8125e1196ea36677fb6c89a3644c8792540a6c9f7cb044fe1e329132273d112c13a92b1f2609d5fa43c6d9d428dfe8793128c8c25f135185517e1ee110f4db064aa9)
(br 115
(k 7 5 9 0x46e2646dfaa90964cdde257337c9121e6e111a650c93a93143bf5527f0c17e905246928893fb243691ec177952d3212899fa1834b2da7ec6e4a43cfd5483dd6c2d8c11032548cf74b778a3a475b7c8fd2370524a7eb25b6a3)
(br 136
(k 8 5 15 0x14ad33f52513648c7da261e3043761e43eae6518249e4705518a53f4a481b512919e55695c149f873abc95a6ef0dd3292382b6c1326d2446e84748df66daae559292b09936855bbdd3233060a0fec90479b593053754ac718234c7d9b73f30446954919de87d5e4aa913644c89ccd3e495521b73324e49db70524e246c96d952655187da7e791fc97aa4246798286507ecaeae9f9fea24ad3f92bbda63044c922324f32a51a3ccf21ece21ec30562899fc8b252566089392d1b67eef91c1444899bfd2344ed63f489a472595858bec4c9ba7ecac8a1373cb746ecae4210547b24daa5638fc9189291a6512791c15462441be0a8920a3764a8d6988d0719091b8b9fc4390544b053e22477a1db612343d13b582ac94a57da347da258e30436c510aee19188760c95525b)
(k 6 5 10 0xdd26614b1bb4599c5dfa50e12ef44c2a5c223555328f93f463b0443912dd3a844b1c7cb054afb0c918237d0c1d546638c74fe92e99181970a6d36c519b663d262705)))))))
(br 63
(br 114
(k 8 5 14 0x92b4c1666e6ed0c9d8448b2a395c3c1130f08952879486aea3136d3958639d2892729b9dbbc166dd9c8ff1226f44c4c888ef1131345dd21ce4a112ef3fc3ca95461647dadda7030ffa48d314669c4c69cadba44c5fcac69c6c96194d3166dd0a33c857375a6ef4d93b146ef236dd2061a6895191492889b765b4d0dd96c85f67713645d0f46cd32f8919469b77870a24add246997c9592c28c9643c6e2626c5f13623687519b4878e18d93b38546c192b9c9d896d35f610222f032c9ecafa1eb3928e10574490f91ace260b3112228902bd0e22b377887cdc15d4341523132062788148add4a1dd430eeef14ad309e888de9124a6e8ef9ca05365b12d468630c635234f23fc7da3d8ef5)
(k 8 5 14 0x18ef9232166ff8985168e5b8ef52c4e76771df0306551b2c43cca5143eceeef4783ee1ea51f6770ff9683c9d596f951826d4b110a588bbda6dd18e698449b487be5820b648e06c70ff6397dd2294c72cc1b523638a57cb062623c3bb4c4892b2cc1b677233389199d460db23246a369ba47f996295f221c9b36b05df05077a367722e7cb9d1e0ae7711114a8bc64ca814d8c92128d0cb6ea0419492125f211a32c8a32bbc889cf1740b0410c52465f218c6594a81249031dedd2c9e5460b239c9b51bbda612488a3c44c8cbec408f31147b058e164e726440d053fc922c9ce9b36c94928cb14a778187fb75de24a452067da3d8ef5))
(br 81
(br 114
(k 8 5 14 0xdd0db49102328db250ca3d5ff4311112591bfd221f6ff44b4c1d2913688b88b924c60b64533de451622e940848cce0ee631ea73dbc3fe663d65620b5b9199ef221c8891c8793333c8e92433c9032b69102f9ee221e4eea522e51622f544bbc1ba1650992c3cd307392482374b2ef40881ba452d248bbd48883d99c5b39c849ddded344d443bc7788773a06599190940c8ba3621e571df3d3686717c81bbcef2321edb44b8423cc640c44b9cce2272f0f57797cf640ce622252606731112f9ee8e23c4499c929e4a49ba7308f31855bd4ce43ce61b9991322ef51d2c107f9e64a414ff2fb4c898a7a1e5991b84d68d)
(br 119
(k 7 5 11 0x54c36e1f4b07aa960a36c92b2e1e414f521e9ba96232b0e734e96486571322232d038e92309b529039199c1b512c1829097a9110a2a06271d17734d1388850ba6470521288a46f521d6c5083d8793ba96221f7271c35740ccb1a621994a58e9110eed322653657572267da134b92d1cb2a1e3fcee1841dd126d40c7cb2c6e994a58e8ff21e84e14dd06d84be489a06a5928ff425eb33)
(k 8 5 12 0x6db854d1c24385b34d02c1087b6dc2f910f369f2651f20614798c9b3ba06a51fe3c8e1aa8775284ce6eff018eaae1295122851f0f6db7426c4d9b4d62768f34c9185935a358e295f30503e87fc0d1ac16383eb85b607946b1c7087b4db6cb230448c3c1358263182165fe47860a3e2e11326b058e8d014995820cac108f999e5b6222c18ba6d02084cdd174d87d1d5c35d266ff7c9491f2dd34c6db84db251c25283dc8dfe1847f965196393325ee11c28f0a11e6429b6d8839ecdd0afcce462ad1a294a2a4b07374c68f0c7558772471b4dbfd02f5)))
(br 99
(k 8 5 11 0x41d1322692c64398b607f2d44cd68d1224c8395226b469ec0ff7aa0a8d20a3d5197f97c59a45d243d251052bbbc939cc89a4e778fc398ff424ee991253d4d624b11212f5399093ec49cd6793ba35caab20a608912c87d9cc37d7dca494f58c84c942791b40890aa792bc45ca9177a1c7da6e44d11728f5035ada7992b06323ec395f6730ce3ece650c64c6184e509620f5f359dc2047a883bd6bec9394d67918224692c0c83bd440d835d228fb729cd1a20b2b11172a44272919ec3964655219e5de8f)
(br 105
(k 6 5 9 0x284494ff8189bbec56e061fe593bc95ca9101447b92a35ca3fc3fc91bbe226f48aac408e520e771050db258187fb748bc95ca6b0a1425de12588bfdcb333c925102494de246ef223253db95229b)
(k 8 5 12 0xfb1121ddfe3fd3346913939c23ec5b8b3468fb709dce71b24e276556564316dde1c249d13131c246e2677d24af89b9189b59c941de87898872de4a5b73c3c49c48c761675b338ad8ecb6ef88870c4e364dc5fcb72b73f70c6e7a22e898919bcb75f03da3e6e23e27270519182cc8f11267233387b0f6a3c44b6ef74826e661ff5b9187b3984dcccadc8c3d9cebeb7246ef92c0c11d35c3c10dca4e44e64adb0e1729b66b7384b1ac3844d35c3c27240ba5ca36c77ce64b338199c515ca708e51f72724a4966703249cd1e09bc9dca2ccef394b619d970f04664a6b878379ac35c3c7293992cccb624b3308ccce4a7d0e1248f2e5338929dc8710e67092c8e923bdd25b36c0d36c1))))))))
(br 88
(br 153
(br 114
(br 136
(k 8 5 15 0x1be9e47c0c878b7d244d9b70f9b94989913a293b868e7166bf44c26ea7371670f92c9c399131376ea647cc5cfe166a6cac369672587d0c7fa6e36ca78687926e2664687a6e4ab728a3992b27f1314f566570f3f823deb17a18a72068f29e878fd1724b3b93892be4ac90f0ee7f9588bd0dea5264a794db049b94e2162653452912f54961e4fcfe36c7f8ee44aae8607f372ac89c5c2ce4b0f93b1c5591744e5e22444aae1e4ec8ba770f3f9092b63fdbaab18256e13172367fa188b8a53fcdc5292347d3cff0dd495024ad2536a870f4da8c17f4d06d28d4a45c8ba5ea3122ab44c36261571309b6e92155c95fed3)
(k 8 5 14 0xb68d2822de9292c3c3a4b712299478b92068f4961f230929fc9fc6ca389913818a4c6e1e06d99c9da489ea2613130608db44d261a929257ac3e5e1fc265373f27e84c0c5243134997cfe1a24cf592c3e46e120640c5258206b48b86470f92828c24e9b3d44cbc2b74b29643d26e192c8e12e724a4951a495b61eb211a629f238dcb459a5a90d05324b5252b20eeb3a0d0c4ea6c90a4ad355bfc7a85ca074536829dea46caac4e734d448b716f5b4bc4bd7274d0452ec297877ba452ae6823045cd36733b25e26491ba682f58687abfe420b7b08dba6ba45ba36ff2363065f0d25e5b4d31b751565d31396c5c8190943c96c5e560fe2567fb7ce44dcfe70a872189855a921fea373939534b7136091afa6e9b2781c244ac9cd1e4e2727f70c4e4af9))
(br 122
(k 8 5 13 0xa191a6c65a2e7f1baff0e183c34839090dda890f1d3fe0623c90d0ca08a72431b1ea244351d8da962e81097a262e15f46c8e1a25ae981896c5c969ba9b7fb6c4344369a674490f23b5121e7f9e5baef12da49174748e9ff253e8379971d8c9c21d32332c70c1e1a4750701b9beba474ff16d37030a3878b63f88e8f28f16c44543238b67f4dc5d0211133c3ce113b659fe7f15d8d90f0cf253e86f1194961e672827f9fcf29b5990321f250a34bc4dd362f0925e03bced93419187f25e5b8bc35dec110e3f8ffa4ab216dba23649606dd6d8476323bc99709f4851c21742dc6e2e7f59884bbc81c7421343a0c5c1ce59439bc83855bfe4a4be32dd40a74a6a4a96a1a22f110c6a74496619d1750e0e22e7f924869cc4b5feb307faae2e10d42d2623077491724aa1bfcfe0929be3b030a72771135c3e324ac92bfddec7)
(br 146
(br 124
(k 8 5 12 0xff1361d4ee1e4be24c16dc25f4287f02da15dee136c2441d362bef312bafc0cfe109afa6dff2d10e1fcef4792d06f4790e770fe2f8871ff2d37a1572c70ffa189d9fdde2124b6328f2467fa6c52a32a3328899fcef2d84adde8724e70a4c7f8cb3fd4648c95b2cff3fa6ea608f294cf0308789d0c9da6e23ebf2722621612ef093a5a0e42b8672c120e23c49cde47c646dadc4386f21cca4fcb62448f13f3e91e5bd6c47c9cce9b818285fe9b0db60bbd461e45f11c2fa04798811be4e2e4817390a6b037955ba374ef3fc9d995269b1268691340c89d5c4da93092450244d3b5996cfe9d)
(br 99
(k 7 5 11 0x8d14a8f21c8394a3fc8f51923439dc7f869a8e0e21c6f368358c618cde8f28d4a851de10aa324e8f8396623a6b4b43cc443facca329201cd25a66b51a142470743d0a8f52b241de7f90f0bf3b88a8d1a43c6dc8c8794f81c74879b648e77114791121a8c919889ad0ec1)
(k 8 5 14 0x5ba1c4db749392626cdd81a04879baef0ef2069b91849ae5badb1feb30c9193131c255c1cee137230f2444ff9688ed7c9d40b7420424d750f3c890a23191fe9b96a9421e462964e0677fa6c3191d274f27f6e9b6061bb0311dc1a570f14a13add4dbfdb61428189d7fb75dea30598ea2248c9cc4cee46c476967f1969192b26e230f3fd6649c87137231464394f1d11943e4614a14a5b4dd3e2224c9b12626ccb53c3c4d833a6d4b4f8e9bc8ca12476721e43199d028f2564dbfe061364e44746333a6c9bc651f032224649b2aaa332a570f165af936ff6d9030e784cbc136a78783f94ec986c8c36ceaff77b049f8b97984d885246233f8383b84ecee3b0d19284bfdded3)))
(br 134
(br 82
(k 7 5 12 0x8d0b7271731907f89a1e1173f9b487ae4cf5112f64cb448e9e879238cc6c24d5174bbc18c31cb50a0c685468ef4448927e96a3592c71112151e24c858c83ba2e3a5513199c3ba4c23d02a34685b2066f206338df370da40a9d361f28514e4dbcc888632d824e2ee9a6c4cfe26c325373b40c6da15dec10b7798e9075749ad0a234234d651a158e23a64a4dded3)
(br 66
(k 8 5 11 0xef2ac88a134d10f819de3bc8d47c8c5591a24dc3070ea4ee3a27641e5a6f5cb1c3f85f234e1878e13bd4e23484d3428c751ec1093839de28cef223071565bc5cc62aca71de939f851c749ba9b1189b4c608b734de62dd0716f173a8f31e7090b734c2ddb73b44ae69a14643966e90c744ae446582cb8e8519dc60b6dc23bcab21e55b84c70ef378379fd26c17cd544991234ca714e659443f94ef98e89341c16dde28db628cee8913a2ad46f9708db24ca320e1a7131b6ef9da443ce32778c10932fcdda71d74853b4c5186f639043786f31e0e6105b6985b8de88b4d22384ef2ac4be22d3519b57365)
(k 8 5 14 0x21f033bc126ef748be8f41c81a4e23cfe7788d64b1c6493b91a0ed30db898324fe9b779c244c5b9689db247994f19889193bc649190ff3f40a6c0936164a328d65b042dce134e2634c978db47b05de1b713109709f25b968779b4b320ea320ed349844cfeb320ec920ea307d2053644d093cce143b0597550ee8385b17313368f90f9ae87f368f92ac7cd74649b69241cc936e5a7721e8391341d0ecbaa884c0c479df5b25a0ef4d9dd1f2324707a283bc77a254677698698c2b91b63bcce69d54838a336d143083fa3eaa36c83c8e8b490fe34cdb2d23a968ef1b72341e8b03638b91e62e60f0313f4388ec8cfecb11d4ad0765d553a75)))
(br 142
(br 82
(k 7 5 10 0xef139899d206d53cac7cc4d9222e26c8ca04633fbe433b6e6ec111244c7f5987c9bc89a1ec90f99b8f9649178cb051ec711709b6dcdc69c85fe222c7232db878205bb134660625a3feab2b0cb130c14b66f197c8d31b69340ddea3)
(k 8 5 11 0x3746514677b2c34ce950bfc2e53a32e2648c9d11e53b0633031de898f263850d0d3a29d82f9159968cb409de3746db2e1e077a8dbaa17f86d4b48bbcc778db87b2cc711ec17c8638db6584cb1d666d12644d9244ca163be4cb5510f6d9517790f3bca892d2dc0dba3a43be075b10f6d887d45df233a8ff43c87b6c3fc8f6d9d58221c6dc8c21d42b31fe50a06750a714388ba423e22c12c8ab28493a64da556393b1fe918c146b1c325feef69d147091381870a4d821fd8e3fda642440e56c71fed37781deff91966e908f1a64d64846bfdd223d558cb05023847fbbc77d56422dc1fea26393b6118e0e132b6d3a0a36da767aef25a6393a7088f32c79d5ca760c647f859c661e1fd1e1bc40967193bd8e10f659fc36e1ee1043c2596ef51d55f285))
(k 6 5 8 0x7cb2d030b981a741bdc26d9231b69d7ccb47c87cc1e43552061677da48db0db0396d147990320f55908879e62226c88c644d95f8c90341cc6f91fedb9684d8ff113bda6a5))))))
(br 163
(br 99
(br 122
(k 7 5 10 0x21b1140c96a22ff10a2794e4943c90d4fce75147a87170a7235fe3fe061ff3f428632948b92b495f68f60c64888379572b7f81ed0e55c441ecab95bfcf2ef10d7da0621c53a6efb889fe14d4fd1a7b0893d966a51110f7257da3e2e7f)
(br 146
(k 8 5 13 0x293092265b5e644e325f182848f948e72899bc868858e885325f248d2b5b42ad464ad0e484f76f24226455976134388bbc4c9222ac4e5f6559dc32455c46567b778c129c37acc44d66ab468ab69bfc3ccef8684ee1aef9183b9ec508a1143092aa324448577be41de7d464753b9173bc3eb248ec650ac17d8a5192294a18ba222bac18cbec2867e45e5a44ca12266f2968b9e652e265593888b05def91e64dc79bed238894309b6846676fb0c19dc4c2968d8b8ef7c818e7618e2ec111731a9477be5f685286728f06b29664bed1e0877ca2f4b34cff3cc3bcff3cd1a4b246869e634dfe7b03da343d9954e1cc4b0c6a547bed0a0597d9ec445177d91179a94b67f)
(br 134
(k 7 5 10 0xf314efb08e9be7703042bed1e223035387da3e27270b93992f0fb7292f279ccb63943d966913b91746489889b95228eba41eca596ae50a8d22222f111cb39a8842a3cac8b67ccb45381951e85a8c45f6445090b3296232d8193b4b452a8a424ca183452965b5129a2958319799fc2ae462ac3fa3e760a560be50a10b1d818919f73f25e2449991b944de767ddbc4edca276e59cd6622ef)
(k 8 5 13 0x276ef27e778a5aa26b14a5b3fc4c44657090ea44d56256b35084fd0aab8887cc64888b3a1cae5aff161608225832d2764ec3fcb5f265aa829d134d182285a78507f44d5423d828114e3bd463054b14d93a2229c9dd0e2e4f22e9ece51ef942896a243b9dea314b4e6768888ca2ef996a3d4afb10e25afb277235c90934c485728511e8ca967229c89847d354e8529583031a6a184de7274cb62e3fe120beab286f915669bfc97a564c8a6c9d2b84bbe22e5))))
(br 63
(br 129
(k 8 5 11 0x3842354a7d0f70922e1ed17a288922f650ca89a96361ec75232a53cc744ae3a49b749b9117d939af831a943a8793ed4add3b8650f275123869bb45294db2d23a4fe1a2271d8ba5a2cd0a25a4852d8db75ea9d0814991329c933686d4654a11a6b16c936eb4c938f99591b1418db9e1a44c3dc9c43a1b2b8889dc44749730d1c23842667af98489988c9c21e232b498adc6d131d2a2a27118b84de2f392562661b11099698b970c6c48cff1235cb86373d0a710e2cd6f37889378bba65ae5)
(br 141
(k 7 5 11 0x29622dd1ff25079478a7a88fb4ebd4474f3a891139e4e48c91a949dac97e0b71109d7abee2e19465a8cef0d07995784a147fb2cf54eacc43a1a16dc22e423eb23b8489e4892d9257ac5df634c69c5dfe5342761a18612e11c225832a3c662b14a5396dcee5)
(br 105
(k 6 5 8 0x4ec4992188b74908a58888508d42a8c2c9ba4ca4e3a16c2991151bec27e59499ee4aef13f155a69259fcb62e12596c5dfe2243dc8e12e5)
(k 8 5 14 0xfb48c3ca57130ee426567f86589c742132b7d9fe424a513a8499627250164f7257d83864afb95bbc7f8fb043c95f7238493b0637c9c2fb10a3bc8e26e52561e689a47513b9231254292596832c94ff65cac86a263ce32777c9131398e8369ee4afb2265461a92cec329263ecef2d8b8e712386b2ddf4b028e76fb929116e83ce4b0959824e2f250f2205234ec743ed4624c7da974d92c25de0caa305b42a9c2050a3ec7951bbc3b94add0b28ae857d9ce3c8e149824e123ccb7bee5a651e54612d27e89d2e2e930a4c246b40a144ae26e74ec95f23bc115f72d0caaa92d92c242ce269c8194daef2cd960f6c992a749692b1dd4653877658fb2767d93ba2a14324facb778cb28a8d89b061a0888a5919ee764fe12ef07b17f2b218224f75b2dc4c436461dc3b94d4f50b097c9252b32d8bbedcb27))))
(br 81
(br 119
(k 8 5 12 0x29503095d5d263fe071907952c449ea2e226ab48c1969a84cae2290b9429a7791923659211f6a2c8e0640c84a147da129320648d568f1969ca12609de4f0d0a893a859c91313a84bee5e4847ca765609248d0a77699110ca931237096fa68fb32c5e4450d1e509448a5499dc4ad562149d7da3e4e21d091d41b43b96d121e64685296071d1a63753a9387fc4c39e268bb05239c855d5c0fb5d60bee321c2fb4ac868c189a2f4b126304ee13a60bed1f277c895be4ab88f93b047ca4e1325)
(k 8 5 12 0x8c8215cee13b860cb47094f0d6d877212fb72842b84db0b655dc2e52fcbc26f2db28f38d8db1f7031b72f2791d4beae23afb0c97d9570d14a325826ea046e8ee50909428850eec114210ccb2db792d24b3b73be64e4451d1e63248531c34428c12963a3064b1724a8c88cc76061d32315191c6c49b061adb11781a4a14b1748c318e75f8691b2ac81c5e222224462e8984b951a214a11f22370d738f910afb50885559dc4987c92f3a8c192d2df646c8ca1a8581b6c46cee4243bc8d5621446df6136067346b95c28f0c14962e09e475ba7518292c5db645c96a4b5f7288db95a6ff))
(br 105
(k 7 5 9 0x2fc49bfc538935f9fedd0909b4de1bd4e1bc1b4e137a4c1b65637a9e3b030937fa4213b48a96220da851bc2d90aa70e93693a938e83bb75091ba48a9c3d93a3b89936a4e4aef0bf8b87b2226f0968dd92a34eeff55892a34851cc425ce2ae226f538a6a4a91c241ecff4cc441327fc94f63bcffa1c5d26e5)
(k 8 5 11 0x117838b986adc59b844e91a23dc2c10ff4896e1227abedc2e50db172f97d8db4248c88f798bf23e2ef99281b5c2fb868f324aa292424cde6d6084987cc950d48bedcb271494f6364f69a093a4c8ce9123938872468f70c6e1a3a4938b75c94d2dce1a4c6e5a44d3b091d7491d1676ef26e4fd2726425a5b9dba61ab788839c74468a505949d7cde7796c7794a1cae1499b5821bc6da3c729b4a4a7a86a441c26f7291b4888f1c2853d6427310e4749313f91827c863a87778b70e77786d70a4cab88dd967a46dca873796d3b03)))))
(br 114
(br 135
(k 7 5 11 0xdb1b6633bc11f4d6d9058dadc37a367f0b77f927287217c9513fcb782d5c2d323246b9828ab0a3a19fdf33b14d828ff92c0c21d7246e120f282a3d8249491bbd462470d0ef48e76306568d99c495362749b2dd0cfee70c116f2f73925282997f85cd3521073a66832591927089cee87217c8a58ef9dc9ca1943bcc8c28c779fe8697cae0a93)
(br 141
(k 7 5 10 0x1031122132f272fb3b95b81b8429cde13f5ca456e0cc9ddacb389c144d91205f4ea1c69a9c9b368e14bd46e714628e86245055b84da641dd25adaada6ff0b94b60624696c0e7614e6f2b6b7277138289da24c113f86c8dce1ce909e4448de6994391c15fe7f)
(br 129
(k 7 5 11 0x9d83bc7f49d5e9a34ce73861b2b04885c86fa69ee1ab7829130c1709225249184d35f256c77d3677270799f8bf4fcaf87b1ced7270b7afa7f49a683f8baf989c947793f226922ddd22766b1de9391e9306fa79fc478d649d2624cff6b2924fcef498b724cff4d1de2de8a13ae15cce60b23)
(k 8 5 12 0x29b4f4ec33a76850eea19fc9d94650d2f49c4da933f69a4c0f3394be924e4b7428d349bfc3f8a397831e9a3a54d306d73b11e28dce27ee93f8a325ed349c8dde4bc5667697b85f70d04ddf2fb3fe4a4ad250a731df2fb93c24919230de2d6acd7eae851662654991a4c2fe56e77c8f911e829059798c918a71ddfeef0fb4edf21277ca44de48cb312347994ee2d9fd8e48c91c1444909429265f4947f92b7c8ff8289db9cf27f07f2e85b49843bbe96e1518851252750a6f0f2772462244297e5e215257f8ff276e7105919391ea14fea32560de8997a9da713))))
(br 99
(br 130
(k 8 5 12 0x10714995bfc81a262272f88d44899259d93922210a6d9ccfc4788553b0656ef055c967e13d13978a39d93f0e72f324539be56d30f9286261a713818a123c47b267640d49296f91b64a2ac83a1f3b9790720eff087a149f9828d9cbbc468a383b4e566707934d0a40c9dc1dd24952b166ef34dfe1f285649f4898b39d89da3d9214e8992b83c35113fd1a4acc90beadcfc245134ae0ea3182a7698d349c7cc0c60c4c59bfcff2d1564ed32215464795125f2d3051a2353b19289cb49788577a8da64fc378f61ec5b33a142f89683b4b4f27b5ca34444de1be260b66f81b4d4e1330323c57d1e4fcf64fd132d99ca7a261667b7fcb4ff23)
(br 146
(k 7 5 10 0x4ae230f1fe4461e43cff21cdb3f2223fd4707226113489bc4c922658c85b36c899be4ef911e3fc429a6755380f68756e9f033fcff230889fd1e3a87787f2fa3c9691d468b9115a6a342b244bc4ee226b1de8751907246551f32d10253489c75f285085938db1f28506f35a1e3a1d647030630873c9569b110f944ca7c46de20ec923b27ad9132befb3fced1ec1)
(k 8 5 12 0x4443be12285fee90a714687368db28410f035c90f9dc8c3fd32b3a2994978ff50846b06067502ce7eff748319f6466068f609031fc51bbc48d46d33689da86ef0f661146c99093729c89833a3cd653c64479fc3ed1e51bbdf285246818db88881cdc47bbc46b244691ec19d8992447ca5f2d1de3bd2311aa837a3c83c0c266768e86dceeaa6d3a87528c23c89a9dde44cfe49d07969bc8d2224660e2324de232d798ab08f29e466777ba4534fa0c26f8e8f353b047790725f1148d461571108d9ba5ef353b4d0b0d)))
(br 105
(br 119
(k 8 5 11 0x24d0a8925e2772f42c440ff6b24e76146a2b9cea4ec1f5571142c8c97a22dd13b3f886cec86cfc4d8932f87f24e7745329033a824e767b1263f9463a6470d2461d33b499b50b1d03e9b44fe22914d87f9ec304da1227b3ba6c88a8ede1b437b9c216cb1114d33c8d4e39c95a9c608c13b89936a6c609f436884d3547433f9090913d8fe13f88a44ee23a9936b7527250ee1dd361fc77499251470da68538b313156146853a8919dc9c518a355cad1224f0d6093f27f490fe0792d9bd4f030de2743fcf67f9fa4c489495189b3f9260ea3fa8d0a779189b324959933f09b84b04559094ee4e28cab95a241dc3c99d3610b495189122440cea675387b0ce9b3fc8c4ad1224646277232772b64a4cdb05)
(k 8 5 12 0x9b3a44d90751b9c930fe4e9d449873cec4997dd28514f1373f8d8e791849b9c918939fc1cbe4fc51c8c4fe56f3122244a342c1d7207b9fa44a3899dc20aff488fb3f81bcb6909e4929fe911fe7f4d87f8ff268ff9fa445367e7f4987514e853043ac744768add4086f3fc4ea7e275ff5b17224ab94e9fc0753cc95fe3fce73784cc94fe9b14d9b82a71b1362dc8e0a8e9be9e26426e5a7f9fa9c3a4a7242dd4768a42488a3a999285fba45fcac7f9499f8eca782a4cdb03))
(br 81
(br 119
(k 8 5 11 0x1830348442c9c226b72f1033ab74879f243d03a2855df2cb3a8ab0725b109938db87d34368392d90f21ecb32be4e942c7440c3acac8ece48893b191398ea22796e94136c84c44979d582384ab4dc889263faeb2b25629a7f89d2c8490973a3b277cc943065e15687a24c1959fe2746d214338ee36a24898cb95be5270523a2071d09374c34a20a75cc3440d3b1d1964bc73ba4ce40e3b453a87f1b4e90e77493b0d4290f28aa6c0c95a1e932164a24ecb0ef0307a244a7a1cdaa719643d2f32ea24ea4ca5a14444f216d3a0fe793bae60b23)
(br 124
(k 7 5 13 0x13b40c7381d4cf3711d6e9ae069b12382877284eae110925add3b9c230442b2492a1ae720ab28e721239a15935f31c9c44442bcc8c8cb3cc4eae0635c99479818ab8f32524b0348dce212425e6435cec9246226fbb7881192631ba79a267710291c0ebe26dce650813247592923829e64e7f0798c925206754dbfc8e8276331d08ea6cdb553a9132049398d0d429093249b10a8e98e0b0f)
(k 8 5 12 0x41e4f3b18283c3c74aa232e335503fc8c23d3707739d483a14a787f0ff1920ae18d8c118248cbc9188f83ae491aa313939dc4da2239c3a90570c8cd649814e849964ac106548832d163add409250ca9320a89105448e70ea7936c8c47491cb4ea3cc21cdb1d92b74fe0f31d0594764ac10fe28a8e9e4475ba7fa8891a771d4164e6d8791d23b5f4144748daf875246778cb75ff03026ca28f9188e8c188cdc29c53c664f2f7d8e724d1b1219d89294e6388cdc288754d9c219c753854f238188c91a757f83d8ea9b12b26e4e244478c95c32919494c146a4e1edb)))
(br 96
(br 135
(k 8 5 12 0x48cf3251f226c8f3588f21d4f1d21a0da590da79929f43e6323bd0e36c4355f0f93ac65b66b478db3e41b75f92c0c88865c34ca1df1192dbd360c72b1022065665a242aa6d4e23adb10936c947c91a8511b054999c3bd0e40cdd1de4bcca4464b6f4d8ef1f281891bbcf93ea6d4e232db14d599196dc944351a8511b054996c8c893918930cb92d7c49c3444e1a24e4b231ba2164b11084cacda32c9386c156609ba9c9465b9c86a772324639e1242687057786594e2cc932da144247d0b69342c343786d4986d658cb0cb959bc9384c15f27f)
(k 7 5 11 0x3cc5386d9bd266d1665388729cdb1b06f3e93748d4e49882c6c3e6769fc745388d26d5f3789b29ddf25ab82054e48d0e9b10e3a53624725137275389b12593a4ebe6f10e26f254d8226130524a82c8d4eef36c0c829258991942444d3b48cda13a6da1c15de29cf306f4292612696bee121e627251361bd0a7386d49c15f24b41be763eccb214faef11b138690510a82bcc466221bd19428e196c36367f))
(k 8 5 13 0x24a82cac479672308523c70a4df26dbec47bcc1ed075988f3fdb636c59d6ce71b10510e817c87caddb632dde1b67b0ea92a6c9285b9ed0a41596ef0655b95637536570b33788121d6e2dc1ee2687779251d477a1d3620aef36c4d93b8ea0af9374ae5bb78b31666da325524a9b0857c9661ecdd6dadcd60818ea14476465991d6dc94196ef36967050db2a8f95b9cc1671d42891bbc77b6e4a2cc50e76ef8296d270f09b0b2204d6873689f8de4088135a1cb62dd0a3fc3da9a2cc49d34ca910329ed6e3e4b76dae64a1de55c84bbc44df26f36b860b03026d5132c14415252db9df240dba20b2b10587b9c649ce4153f173236584fe0a4edc224b3b164de9393bbc3c8f94d8b207910e655bae64a3e46f82c0cda434919f32524add40832c40c0e4af30379b440ccaf982b85667f))))))))
(br 83
(br 158
(br 130
(br 99
(k 7 5 11 0x46c8d1306f5c9230f6b90ef3793ec13a88692d3fe463ce4a48e1eb90ff43d725f46a14959131de86cae7e25e95965820fe69cfc172992367eef1730f91c4436e4e10a5c5273a9e469a664636cf901ed1a5b969a7235c88f07b47c8d8303)
(br 129
(k 8 5 12 0xdb3a51b0ef7f86d1faff36e6246ce525a43e56ef1b72712b88b851239d0f36df2a313e13e5b6d92b46c3789f1126f6dc9dca27c4f9bc16e7e4fe3a27c449be4edb70a7424e7e24eb70b79fba4da29a6d1ca4fe225b44b4c1f31d212959de939d4da54e1e474fd1df2b2b64493a7ec9ed62e496b86222149f0d38e884b4cea6d49b048789f939de708479de42a249390a26275369e423db6e10b63d9b6b95185b0b6e90792da7c224ea2634d4c9b5a624ea31c30d27c4e4a7be4d38e8d33a9b58323)
(k 8 5 12 0x127230b77cbcc3962627ce51f2f30a1be646ef428c9434e5659fc24a7ca4c8e7987f126e50b6ef899131fedb25613cb90ea5ca1646efa58933ccdb0b61b48d24e460b93ac8e5eef93a8c44656192ab0c1ab90b2b898990a217e626f7288952c3243251e1e4de8955c4c88982192c192864a2473b04eb2b0f23f85b2e448895cfe92930799fc44b208eba50a325267536c8dded3084b2d46246cb2132b60873b04c649c1bdf32b27288c8cc92460db1139e56c177893a131324e10aef288e77f8a326d272b72c3c3059632c609e67f868fd1fea36d8d3122b71a665a65cb1b)))
(br 124
(br 114
(k 8 5 12 0x24ccb0a373bfc49c9c7090a49c6427f6da681e5f74d93873cfc93d1e3303092a467e4e4438cb4f96e8e2442053a48b843786dcfcb6a9a68e1266ff5198e39c9c8819edce59454d359681019df70332c73bfe9a6510e7393938492d3606119a3c0d966f093d7cde10f3f098b2e06e1a396cff1312b6595332d2b1314adce631ce39cf2991ce39d36aba1839c99b2e260a34d8931bd52cb95cc44d9461129165c869b0f)
(br 146
(k 8 5 12 0x13eff2be73c4c5486f39e267989f44444d3ae725cac445fe79a6c798c189b2c305f64b4f315279848898b6752262dd240f2fb8ccb4ff271113f8889fc84bbe561c2e70cb4ae135f2721265b70bbe261b632cfee71131ebbc9b848d02854d9116dbfe6621236d72851f677a4e4ea32461e68109a990654c92245888fb0ab7d9e71112248d72ff0ea1d5831342b1c0f32721249cf2a38e8fd1971906742502854892d4644ed046dd4c5b9b63f546e71b636d6e0eb3f54c8d7223c8ca1c2a48ca1e3a851524fd36319191466543a044663a4647eb9c39cfb6b4095349919919d58303)
(k 8 5 13 0x8ccb4968a343e570d11340d023c83fe12a331c4cae4db1d113305963ed0d24e4e44c4dcef8991d7fccc49c9d466389d152275e629b27465831d3f6064c44987965b7411e49bee3ac18789b1125b0fd818dd659e43f606c723a44d9224ce1a1849c4ca3a26e17eaa48c824ec239cfe6d8eb06aa7522640d0e43cc73795649cdb1de6d96cab3ccea2046dae5090fe3f491ccdfe5352724e5b24f237789b0f226d035f1f653656870b60b2298ae813c9d61ea30de2047f9ad5643c87bf4eac76e8939bc5101c9d47f0fe65a1cde18e21e1e9b3c87dc3c2868787a6c464a20d7611c843964fe752dc758285)))
(br 136
(k 8 5 12 0x87b1c6387eb4c26656c76490f3dcfc549022a440c661ac11a631c55c347fba469b867e152e10e926e7e385a60b9a8a658f0d919820c78eb24879ec34dc243cae152d31a634d6ec986c8c3bd0e4bd0f0bf0db2b04cb451e634e1a46426e794fbcc9589b81a1c1e67dc663b0d608910ef51a1cab0c79f9d227e13556e8f314d3ccbeb90c7079a6c0cf32f88787b743dd151a8509b21dde4244da1606232465828117236b6c43dba60a82ef519230fe3cb743c932608c164bbc324c18987f264c1182c93ca7da6534ab1e4a69e6b9156425828108f3cb24919b607edd3ca658e27e8183c944b987c8c898e17d885526061972387b055325)
(br 142
(br 129
(k 8 5 14 0x1e5521513dd3d3fb8c8c9386d1cc9f96d6e49d460fee709f6d86d5b96c9f885b8c8d5248da71b1fef30798793da158e0b68710910e852dc6d528d18e1b41ae463f10e4d4ea643c8791b6850ef224b6424ff3c9b4ea1e509212246ef43dec48e37474081b4ea792049914fb893339638810486b727478819f9ac2e28d1b4b61d6427969b742a9095190d102799d53a24ea79230db44a465b9fb2d52e10879e4f315287429c20de214a24996c849a6c713a13a8f24da66d1c234c43a26120e48791c87bec33b2e3281087a4ca20d66f21e93a986f4e89d2d887a8c164ab8e53a1be365b43aa4eac1)
(k 8 5 11 0x7563b045482a68275205df0911b9f8dd77c3c8790f3ec3ab6ca5aa5462962161b0f6083061afb69895a8c484de6d8d3102375c2a377bec9f8a377c3eae931b69291313e909b679c9dc23240ea6746dfedb51842c35824dc97c6c46e5ea325e21b233064e28e36fb236ff24a21464cfd830f54b2c648799fc4fdd26d69842cc43a48527c8d461570f10f3da8c32646d37791b236ff6d813f4dc8d2b698751366d1121d4e99f9fca8a5ea38dc344ae363bd46ff2625ee46778499928713643636514f27f9fc3d52e7))
(k 8 5 13 0x32c3752581c8c6d921242849e4245bb1981bfc54a4a4252f72b9c21ae9236dd3a8c71ce1b6b734e07231b6dd928c711b7fb75ca31c7ebfc3d923749096ea1446d0f29e87c0e4636dbb2546d043a8755491b738759791b608db1e618254d8646cb1521ada643d46e7063c4e4613f5355323498f321e0d6a99fc8d961fc44e5e2368791836c6cfea91122a47f91b4c44913988a2b4e46a3739d61a36ca331c84a1ec10a331e26304a283ad845165aa4c787c8e4ac90cb97a46146cb72828d9628ce777cbcf3849230449d65efb24c28e4e4fe4679b2c91897c8d46e786860a46cb4cc60a4625f0d73b4c1e697cc5238692312684bbe4a1ec495ce8172a8e2644c5b8c1182306de7553502f317d9cc8e06e1)))))
(br 124
(br 114
(k 7 5 10 0x16f0f2de0e7409fe2e196934461e12b8bbfc2234d958cb287558cc3eb2a324a31dfe10f31494938b2cb523118cb6c2ddff210a3242989fd9627e4f48686157179c855d0ca1c5c6593b1923311ae95739e4a1c2910ab1bc8a21f314093c4e663510cb3f86f1033170833b2d11549279ca24928ab0e327272e1a49257392581a769b13)
(br 146
(k 7 5 10 0x10320677b04438ff0ef43cb54640d8edb157132067087fb1db644d1d3847f92123d92c7306ca4d2123be46172856391348d5239cef0ff5198edb0ff81c86a6750c13cc6dbfc60c4d0a4ac6da8dce44c3ac8449e9b2b07590a6c7e89f939ba49d215cb6e069d)
(br 82
(k 5 5 8 0x81c84989e611279888ab2427942c7488c3479a866dcb44e63a8691d43656c1)
(k 8 5 13 0x3bc811c2db22e13e45e92e1898b98cbf432d82263511029d1e45cd65460ab5ccc64221c81b85b62ac2e6625188136cab4eb86271d1c24fcab146cb0de55ae62644db70d2326d8c1385fa2242e50ac70b636d8e3855267146791b644c9b36dc29d3063a3cccb19713226db869d42e4d6609170b6871e54627293204658cba1a1a1e5fb1322644c89c7606db1724358238487b754639a886f0de2e4b644c6f7eb84c1156c72685c98e86c4c36a8c1441be06e18ea1adb4488cb6c6589b6d8db638b97e821b37428f31330489a324b4cb8ea8c736521a3263a146cb0cb51bf428d970d89d44ca1b679ae425bf4425970d0c98b85b908c96d86ea4c3761ecb1125b338651de5b8489b8b690a1edd3ca8c21e77b750ac72321472b10a4f997138eb04eb55))))
(br 136
(br 82
(k 6 5 8 0x712271910311dd24d224869ba11313728648c92dc4d3ed309b8b8c921a0f2854fd4626c1042a6e1e50c3fe4a9b1e692cae422a26b1fe3fe4264aae26c7)
(br 114
(k 7 5 12 0x594a1b1cd314d5956e4947ad458e435a68121e4fe9e2ad965351721e8bc9cf23a4496063a491a698c3a6823a69b171d2ab4087fb1c8792d30a4532dd0f53c8a8ce4b207f1ca1e3243c3ea8c87cbc4bea31370b046987fc5d4626489869ba4a3258b65f8d8a344c16e2703658a91222dc0c2351e45e5e273437fa8c2362e27f3744cff31b1db612127f4d89b4c0df4d89b1d5646d171c28ccbe1e89)
(k 8 5 13 0x2e491c643ccbee93f44090331c8bb6e3231c63ba48b9c2db9bb745497217cc1408db305c30d1b6638c71c32318ec18c86da25d21a76122e89b05fa19611ed355c4c11e9fba6072315189b0434e2644db68986d14a4a4243c559ff2f4858e3fc7fb1db63049192f60aa443e5e908dd55b1c6e8dd7fb6ca78816098e18eff0ab63c3e5e898518c74cc8c939fedd6d8e6ca32ce718270c3c156c787cbc60c4c0c99fc8ca7946dd81b6ea3250891460fe9b3cb062e4f865897d24ff4dcfc1e5371722e45e461a686cbce99f8e47491710e28caf0f60d4451951748a343dc2895489b22e2ae5f0f63821e464be2e375fea305451f378bb1db6f5)))
(br 142
(br 84
(k 8 5 13 0x6531c26ceae913eb90db4fd0e4287fbd5d20de1330343d96f564873a068721a85242931b652e4a8d0e6126ffb2ba427465c36262ca4edbd3f818932761ee12fcc47a86f1465cc96060ce4b4f5749d44ec95fe1464ed2c2761b2f21b1b146cb8790d10fa5bd41250e42ae47a90d0a37fbd4eae9368818fe8720640c819ae964b4e78d9b6752062066b10351b2e1ee1063cc5fee92fc8c4fc51d3e061bc874fe1e27f0310e7ac3ea64352f1262970f1550ec9196818e910e3384997ebb531173f8797fa8dea3a46f232939e50a81b290f1e70d10a215031324a87972874e8a344c8190321c399ad3e2066f49d4c8785b898731ce8196d0e9d3ab047091b1ce81b6c819b6cb16cea02599db66f1b67916c8785b519b6e1428a320445cadb6dfee909f1bc51b046dd360628ccb87b85ea89)
(br 99
(k 6 5 10 0x1723bcb990cb44650f0a59c88d64a334b358918fc6088164a8d214d91910d53d0b5129f256dc0c9086d7490f1e4699d58211b0d21e6d648a324a2319226d83031564dc3d024648cb6d12f5)
(k 8 5 12 0x2127912393ae449b24485ba0593cc8d36ef112438919f42e50b2d70838c6c384e26710a7946836a24b90ff5ccb4a19fb1b13617cb2224c640ea6793ab6c7a87974886ba4326a3451ea1093c9d5d26d91821bd5123d4425263fdeaef212a3c0dba811314fdce3d61a10b134f92144c3c8816e90d74a6dded30db738be40c91b9cda39d3221c2da06891964289910f97a244beba9cc8dea81037c0d12db708cb197031fe81a1b2564a7421d924d8fd325468984bcd651bd44fd1364b2c28c5192dce3745192c1fd469b7ac5c26cf21e48b9fef508f739ff25518a332e2703408215fe07e5b819e429e5b81a1c6990d197032dc4d3ec1)))
(br 82
(k 7 5 11 0x87b9c8d87f90bfc8792d8689698d13170f30794f93939d03177e81727488135a1627173ce1ad30f38688510f40e468b8f53be5e9b3c846606f52328bbf4408f3a8c35d2495390d6ff09f2dc5e26c10f396a264961e2e48b9ac4be2edb1b72d8683392d90a6c25b2179a2e6b2a28692392b6e0612f87bfc2330f97c5deac7)
(br 112
(k 8 5 15 0x1e68bb4c3061a27f491972514986bd42db055272c3c42465c35e63be46136f38b892aa424b23a5adc09b11af52dc347ac9552305cb2f8790f1e7311172db0432deb2381a1c9892322498a467586830607230fa21ac197c5dea2470f928dd21a376061eac18b9fc8689b214cb97891a6d2b8bc3d0243d091232468597c3412f6ea06322472f86bd426e472577860cbca190f4bd121265b60c5dcaa3123112f386879a9aa90b96ea2e226ca48dea9d81c844362e4bc34c51b2e5ee54492f4c421451b2e5f0d27243e5ee549583132463f62e1199fc8e06db)
(br 100
(k 8 5 12 0x484898959cc47d162ec11823cc879d323b28db0c796a06e944887c8c91c0c7993f43e46cb329212e474d148f25a32d17988cb2126b23e466d0d351a24eb0d13f1b6ef8697f4bc97832d373151d961e0e789bfc8196d87903b8840e1a5fe1f4da58a6c3c638751529da6c265f2360c9446c54c3dce28d2518228c989b5531b7f90336c819034f843a6ddec121ad311a213252630fa690f16913643b061f25436ca103a6c2449b048785b4d944eaa99186dd344be126d097d36121fc96d2d12a311e2ad2f44b1ca891b958a308e7f19d36136810ef479d4891ab062ef5)
(k 7 5 12 0x1523d5d30d2364f90d7981d2ff968e981b94f58b92f3a4f59197c748dba28817aa2445dfa51474c5e12dd0c7748c73d51218ee93d64618ee90f540b6dba2a4d332c6e8dd21244b95fe42484c4cdd8bc0c495092128972b9c4c4434ff237492369bd69a99))))))))
(br 124
(br 114
(k 7 5 10 0x425132069d89b93738b86275d0a98990fa08a3c4c89c5ce7aed0c3c8a48db81a573187898d662e9085ae6e2133738c9c9b949292714fb847f8ab1fe93a48b373d0e274d055a154916ee77f89c855cc69a8515693a8f491fe12b22cbb4d3fb9c13e7f5c86754cee261368729f1929652e3323048e920b67f5cc64bb3b071488b0aa44f89f38abf131575babf4b84d360725)
(br 146
(br 81
(k 7 5 10 0x89d1c44e8e43d7c839474e63ae72464259240d0743a6c959e60c93ccde06287130c945d7dce7f0f257cab898fe1132d82dc4ccab91831d8c9074740ea652da0f477ea7c458ab36ce24746db9cab7e884909649d536ff017c5b4f9d612204899442d9fe40c2582ef)
(br 63
(k 7 5 10 0x40c8ebf477902e71cec10fd2de06b90818186249fa6c2592790d6174b62e5fe5c409f2e9ad73038c826cac9fa6c40972265fe799ac39d927984cf4798f31034d0793eb246491eb981c845c93b40c2e9ac79a594d126b93789f1273be9a2e6774b15760d7cb6194458ff32b05cf13)
(k 8 5 13 0x3cc486566dbbc9e8db9393b7984f9226b2ac2469e55c860e24d210dedb7f8a11574920e57d733b89843c4c3be26db1de1b6754789dbf60f3d1b621e1223c2891f272de26c973a2c8987e9ac474cedb7f8604e77e95f4856eff05b8ea261cefd7f97c1548cb9c3ccd66dbf69e0ca6b36d13246be6f4581e4fd3abfc90adc3290252dfa3c9bd361acaf95fa6c4c7e96edb1fa5b85bd345bd7e263f4b76de5422c8136d833d0c90b71d4587d13f8c9d526b92769b8c0c4c409b6c1afc9d3e2446dbf43c8a13aa6c3f4ea2888ebf5b6c11fa1b49f899b62eae51e226a923b193f47e93f2fd4c7eaae27e9b27b2413ec97e85f549135bae50f03)))
(k 8 5 12 0x23255226e11723bc45ae52650c8bb865a4f51710f5190f286266dd0e62dd1e62e60e09f52c6f8994987b8438445ae67b0749c347989ea1c17ce2a336e860fe4f9c49bd5d8206f899fe6dd0c359436db9c3ce061fc938996d731d06f039388de755c88bcb5c21549088b1469f2854948626e10b6164654387137ae5fa36c1fa712054643db61141c682fd89b8441cea1650e1c54137ae61a1571ad833710e0b70345ae48190f9b92170903286ff5ccc43061e79c341169d9733d4385b0b6b95193d0eaff435b6ef08b28687778875b837a248793e54819d0e8b77946c210eb79883a90e5b0891c5166f5c86dd0c9cac2a18a12ad43c193c289948ca635770c4e3a85)))
(br 142
(br 122
(k 6 5 8 0x43d0ea91fe869172e881d4d0e08781a2e4f96d46811612662e12397bbe1a53ca5a24a9272a10db7ea726f819434dc6088b20512a327e91cbe1ee1)
(br 146
(k 7 5 10 0xff54422d9643c5496f0352cbf3113e4f4abd2e0655db72321a4241b57f3116e4fc8e069921e848ff1fe9f959094643788b43aa60627681881d5cb6247033fee2a96d9191fe8190336dce6f13d54a1a21ea96d89f087549373d2324fa8e065b40b04779fe818cb3fc4fc0d5234e1a27cdb0ceb0a7643d0e1bcd6a91b6549f44e6762a49b42a0582c9)
(k 8 5 13 0x40dce8736c9091354873a1cdb6088b10f89b6cab0db1be2636e1a9f44b8416f217f8bf4860609f5bc862621c37a25dec927a4c889a7c17e7e55e26a926662116cb02dd7ef3818857fcc481881cc5ff235c8ff21e50dfea91fa2e4cb0a95c9975781c65827522621c21e066f98a122a619ca2878c8508a2a922e2e6062e61e1a70d978b913e24d72a9152518990f0deb96db041151621f136d9562aca30dedb4fa25c216f0313181881cc502c164877c248d996196ef45b2421ee154881b24db312262124cb2e1a44c379f4899fd52b332865a56f30f34093209f65c0d0f54890c0c87aa48188b659b57331027cb671408cb20650cae1240c9f36c699b57209f1be06879ac8782fa1e515ca1c1c46f81a1e95b6c3f89f81881d061f1354b04eb55)))
(br 100
(k 8 5 12 0x659c31312179d544ae2e32e26c10e7818ff10b172061c3498bce41ad6e0db171c3133ac86ab0710e485e63ce623cc6999681838ef2e48f9185c99647bcc1bdc24bd970720e3ce0608741dc32f3cd9665aac3436cb6bbc98aa61e3bcd38692302fe62b779a4703262a915640c9eaa6469f2463cd23818ff1fe4be474d548ab153234f90e0e20e1be0643c43c265ee71362073f5496d7787f21e3faa481a7cd640d4643454887b6c3db7230ef8488127e2620440cb24f9034d262756dbfd8325)
(br 112
(br 122
(k 7 5 10 0x4363621b0f40e326d8265fb0390cec4e6da90a1e4860e21d3f86c8ca4a5a8c943a58c1232206468951907264549ba4f909233bdb71712d2662e08b26865a2c65a1eaa1a699b2c860e1cb198794920e9193c90b4c379174f90f4cd061b2f)
(k 8 5 13 0x4b44860efd01ae5ec15482296c358db1c9bd7228ca386b5bc4c4fb6d130d2063ce5a4bc839ba997e84f0f343ae449b4c10e4fd06362433f79cc424d024c89f1a63793e715cc1e1a7522e2061227c37c0cb99091748440c24ea41d311025c8b927b3154845b6e5f13292305521ba75959079cc5c379131bd720df07264eb217e89d96c28e76930a997b2c3f90e59889aa51910ef3819134bc83a1c8990f4715259adcdb6590344d1741d26651025345ca1f2f438409734d8992f1bdb61bca916e51a7c4bcdedb4492106f27d12535532f83a161b55117988b348c9eb2e06485230db878ab898874fe46cb0d344889cee9a1571365c6c34d1210f2365cbe1a1131727a535132f12f86c8e12e5))
(k 6 5 8 0x25b1711784d54ea0fe7ec5deadd0e79e9ea3d64225f2386b946d8e71ce43e46db928b908bc248b5517e8190f2e5b7256e83fb9d0f4848b9730d19649489c5e0622c49c4d2573c25cb4d)))))))))))


end OMA.CellWave9eb8371a

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H2_R9.H1 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=false→c 82=false→c 110=false→c 78=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 xlit11 xlit12 xlit13 noRed noBlue
    have hn : ¬ OMA.CellWave9eb8371a.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWave9eb8371a.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWave9eb8371a.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave9eb8371a.AtBit] using hbx) with hq0 | hq1 | hq2
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit5
      · dsimp only at hq2
        subst hq2
        exact xlit13
    · intro x hx hbx
      rcases OMA.CellWave9eb8371a.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave9eb8371a.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8 | hq9 | hq10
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
      · dsimp only at hq10
        subst hq10
        exact xlit12
  have comp1 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=true→c 97=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 xlit11 noRed noBlue
    have hn : ¬ OMA.CellWave9eb8371a.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWave9eb8371a.closedCell1 c hn
    · intro x hx hbx
      rcases OMA.CellWave9eb8371a.r_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWave9eb8371a.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit5
      · dsimp only at hq2
        subst hq2
        exact xlit10
      · dsimp only at hq3
        subst hq3
        exact xlit11
    · intro x hx hbx
      rcases OMA.CellWave9eb8371a.b_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWave9eb8371a.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7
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
  exact ⟨comp0, comp1⟩

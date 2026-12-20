import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWavef68a8e5a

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



def rootR0 : Nat := 0x1400800000000000000000000000000
def rootB0 : Nat := 0x28144104000000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 120 ∨ x.val = 118 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 86 ∨ x.val = 92 ∨ x.val = 98 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 90
(br 74
(br 121
(br 164
(br 132
(k 7 5 11 0xb29c455c8c55c9c9f83f91e7b09b5f08d589274f51227ae134cfcbe385172b0e693844a0e8d1167f2d966af1117593608151d2c36d03338b93f16313978518b1386225f146384fe38562a195afc284fe4ac9ea57274087155886a6c578fe9e98e0fea195c9d6249d6ecb)
(br 52
(br 69
(k 7 5 9 0x8927a4553d90adc27f112230770b1c9e8b744913979053ac146f742c549388544c4e3e10b3d042c56565716e899fb24435924fc13d6f1106b8fc351225cfb27e46c1449ce225d531195927234b70f743aa60ecf)
(br 87
(k 6 5 11 0x5d4dac43990d11b1541b1c9d823e9399e733d05b89a76894088920c485069b58b2c47dfa43441e464e49fcee3eb346b3c83a3e1418fc850608990a0d9eb7)
(br 123
(k 7 5 13 0x3193ecf10e4d48d4088d222e126a44dc24110a44c832b12b40afcbe19c338b68150acc5092f0cea153850c9c24a352ecb24ea197e414a5997072fc49db6a597c6797f3ba082f91a89153078aa0c9793b8388ac9e56112454be67ced921c29f5fa8c0c7159a89ac553d0cf51a244fc1e4e17e94c4c5fc45c27b20a4dd624857e9b)
(k 8 5 12 0x23e27e0e5f9244d841592978f875c7d7f3b252b70c91fa86d2d4641c70acc97a9d8e52c89913a5bf5d62849732495a0ecf9383f439c4e7aa726c5096f4f1365b88d20a26cecb764c7c90826e1a82ac4b78fafc2a6461eceb8fa0e12ecb41e4ecfb199c0e6a93f48306489ea943acc93a7c9493eb77587b0b154a0c4683dc45c2b31fa1ae4e3f43db84432fa7d8e3eca913b67bf417e56548389adc2b324e4492b222896787ecac88a5f135fb6c33844b3dfa47c39b3d1acb06b838a17e86b709ed2f3f))))
(br 112
(k 5 5 8 0xbf17f210af31d66fd13f9ea5210a2152e591ef295fc4c6383dc5e7e38c1c2ae0e2dd7f11)
(br 42
(k 7 5 12 0x1071b68927a3dd522c55ebf14e10313242b16c8b72ab1344b2c2361a24293dd4ba24f130cb86a0b3f38b241fcb183907448b15f85d45c4867f132524dc1db24850d0eb57c58cfe564ec4fce6af07b3887b7e9fd131321a24f2394c1d96157290aba98ab3d94482a34d9121579056da0482ac44367e4151308d32e1a596433fb09219cb248293e415625bafe3f6d)
(k 8 5 12 0x679622a4ab0b22152f28b251627c64911179fc33e22a99f85bcfc1fd6eb10b2a5885b18428bacf2222e88342ac441ade7ea95f88897422c856494432caf2e96536184649ba445d75d36449cbf2291719f271b243c7cae47c6ec9d636315233db236495a2a5d2567164a2c588b1175b2af1b2365522dd2f50493952b14189f162b708fc3562a93689f3f46795633cb18a88586aa4e615c67b642bb24e250c7ed04434c9a0adc86a2244465974873262ab11b29f3fcfc8359)))))
(br 158
(br 132
(k 7 5 10 0x93cac26e3abf24e5643f96f1d5fcd41fe6a102e10999f9fe560993fcae26a110d97a2623b2f20f2763abc709b62b699a6c4cd46e19584593f11e23eeabcd7d1a41cab87f9facdc32b63c4475841868650f6812c49919241d328b3f90d1ee75cac649328b4d90d5b81fe573f0fe2827f95c1e4ecb)
(br 159
(br 91
(k 7 5 9 0x2ac48a0c4f9131570d43bac5590d21acf41abc579058d9136d921434448828d1131d10d64915967f0cf1fea61c31d41d32214cb64857c842bd32648ab22d4c579964448b1d4484f10d446c24843544b3c27abcd28b)
(k 8 5 13 0x6ca246cd84415b25d23a8515e2bece47542bf09986b2c22ea6c920e20e654c84cc059e265076594725680a5c67abc958a180a7cc727226659291564ca2e3eac88dabc4fc442bd171f15608b28a24f6cb488cb0e6af17e87023c458e990888c68b90b3c2fc632f87b50a7cd2fd1114053233db24350115e4ad8f11449070af366c305b68824e4afd845984f438db20ecb4b8c9166659076124d9c2bd8e5f20e31c6741c4c89e6bb08828b348afc442650157b3c4c8ff2092b44c7b8ceff44b2e3a8d139256998888713e31d0eb322243888a04ce73142475627b5f889c8483c7d92e1046a0d5e3646c9928159891478c944444b64f647ce1364af4c899113111f66dabc95844e3a898890757afc434d921566c92f870b643d830b2cbf8ea65421928711222233488d9509ec1ed960f6cb4458e222c7708af112cb8ea65167f))
(br 141
(k 7 5 10 0x5790a89112acb6423e3a9926a5653995a03272961a49bbec34a3a475130d45844c149b8694cc35b6b72b24447591108b1ee437928a25222d27dc84d2fd26a21b39227211059ad64d24848f88942cd5224ac4c8d91331f7fc85c2c9)
(br 87
(k 7 5 10 0x44d1f047c765e574566bb4311646c363e5b47f38482b6e4739226203814a51313e4a58e6d9fce191d2c41d8e44db7271c27b899938631c24facca19969db3c33cc70d8f8892ac990ab44adc4cafe2721)
(k 8 5 14 0x34c7c59846b2e722ccfdabb1c89a224465218f0723b0d26cb79cbac28463bfe3a48c4d2d33586865cae274b0cfabace4e4cf959b72710d8fa4e10d64a6c6da1aeb22644db72731d2248482c9c519d64859efd19621acf6d94e2bec951a3464a3e1ed469b1d6b73485bc8447e26bf222c7708db32c65911136cb9c9051056db2e4e9723e445b62461aeb20e41e5241d0d659232432988b1cab6311195a5e444db11b0d8f84cc749b94383c44708ffb1c858e47c9dc343186b4cc744c9b250c4432464e04918f8dd23e86b3e43639990721a8996d9b8cb839fc6ebfc3fe3acfa58506be95c4c95c1c6d8a0c4e436393a2c27d2b2360a89a1a44d298e82663e265930d9991312b48d330593826491b264e1046b17e9970c4c475330d908cf2445fa6c2657ee14ce22f7)))))
(br 134
(br 154
(k 8 5 11 0x13f3588731b3c308519fd321124c9fc4498d9e5f0898dadc5f86b23753648bf46c9fc767246eb25d51b11b9cc750b3b1534c939237596787b93facd4d9211b394553f13f4696c4fd52224c610aacaa4aca649acf4589d13b3322a22ca0d659f1b1121926d3f833b3c8d45cfd6f1f0b70e68d4489cb3d021cccf2468909b39d6446a3633e468f8bc4689b9d88d45acd32af15647d6e4ad3b425024cc97c7c9592b2c88f9ad333dec249097a3e6641d41585ee1fc8f8b73fc1e7e7164857cbc75c8c22e5e1accf8f93f91d8482a5e91c1c998e282a6c6388d7b875a35162668b67cac84a768f89bac9fd32cb)
(br 91
(k 7 5 10 0xa744d3e231b155578cf8dc7c22d9e1371d32dd7372268f91f23eaf9084486b4dc92cf8dcec2763e26d9619f1b9089f1a454d16914246599e3accf3188b32d1f9511f9dd567233c123614596d8dc7c8fc1e833306d23636c7c8dc44fe579563ac2be3f6123f0765889ced110db1f19e3248b7322a84a248fc1d173f)
(k 8 5 11 0x13f8e93b15f17b6a248f91f31a9c60e7eba83f8d33bb6a132b1928389f93f65cac226671fb6d0447c57c5e7232c8dc7e820dd9ba648fb251608d8fce47b9233f92157a6420f391ed6247c6ec75214cafc2a72199b26762c4578fe414851fe769907f588aaa2c8fa76af1079d9fd32cb11532c4b915378ff3b99b26be9b19e26445b3e3e0b144cfe2223645cdc116cf958975fcfeb22fca3c7c4c9933b0bf9f89fc7d1633c638b14bafc8da6e77599088719e26ca32c44390745b3ec217eb142cec20d9223451c6cb62c50a2369f91b4fec2c9146cf9d93f09b4b8972dd8425c89b689799890a5e7ecf45c7c8fa36ae92b2c4ab11f1baac4682a9)))
(br 128
(k 8 5 12 0x18f1d213352422ce867e94358c918998ecfc64c266a5f2421bb214dadc9c927246428e9234766b3b20a4e82763aa35b927266c94584eafe2e1935d2ca4dc9c33d3211b59a6d935904b9165144a46422348b2dc53c8359132ac845174b71ed2213f4f0f68ea250acf16e599d63f4f6bf9fc7c90a0e1333526a4e8b30997e9ee7f1d05bcfe3a1ee6b095fa841fcfd2cc167219da6d322642a8992263afd1f6459fd8e23e83acc19d673f13f1332f1331d44c859eaf)
(br 110
(k 8 5 13 0x871fc132f77fcd40853fa25f624f2989822cfe0fe8908b44c7d6f3f11f4585bcfcff3311657841a24a0c4cff2788b6c428897d89fcdd1f8887f23cb7071446828989c8427f114c95623b539a907116455ee6f3fd3623e2acae4f938d92648ea2cff2b0a125d5226b4f10a46cf64fc8d9ed172b7d937133acc7c459f73f26a46d3f47c9fb2e3b2b7f88b1434fd13212721c4992bb293288ea7f1f4dc9bc9c4595f4344b6c4744f87b2252e46d462249945d564f2b8887bca47b9472b83b3c83848506f78993f1ef1d4848ea433b42895a8c9f8e11073f94c1c9592126676f78f91d48483a655e16eeb1179ca422cd32af11d4384e63a4cb6cfe3ad6e25c43acc731669970cfe22bf)
(k 7 5 11 0x4b9326522e2a4999fafc9f93245c4c93a264ff3f5fc4c4fd3222b09408a94b9271024564f0927e22d664264e9965845c9c939fe99222a967cac2fdfa237090cb84d6ccf958a31ed2783cd424e69386228991747d7e2741feae88947090c2f70eb4ca6acb11b7fa22cf95927152e12564f87f3d93565c260f29))))))
(br 101
(br 131
(br 91
(k 4 5 5 0x116993ac43a0c3f906e5)
(br 103
(k 8 5 12 0x51a4654d4b8dcc464a44988a3117338a96d29651cc6376f0a08a2b343839954a591b94cc5020a5cc636b31cea36499c95a5243529b68e5132b592b94d4c32546e714b959ee62256b315e0774959a04999ce4ee368908dcc6a21ee7610b3151b24999a9fc948b30cea395859cac324999ac348292326628e572945692256e757e1a69b683f916b30d6184fea3236729cc455061fd462531b0fea31ddbc2bc35a2c449fd661ac7f5194457e1a076a39599e628d13346d122368998855e631fa4bf420e4620d238687ea0c869cd561cc4c9fc8d0fe46cad4727)
(br 85
(k 7 5 11 0x133312469b122fd1fe244b3379c451c51bfcee15451bfce20e2c90e299378fd146ff226af071599bc776f07b2a81ecaa971668798a7631dfe2465b1fa6b578fd48c7eaccde510555885b0d659d3948bf458a344e6767f9c4924e4b11ec9b1292a85541a343fce6489c4b21bc13f9c8e33b8fc359267)
(k 8 5 11 0x5908fa5d3f59ca428c5199e9228c75ace62890fe11b055793b246398366767b86a75361fc4bd069b43ac439d122467b218eb3992320a734d88d5184da1c7388d439464914649c8d2be9b0fea333cee1a21d1f0eb739bc1ee7648c7ba89fc1ef314350e4c6528d59b244ac51446c221c599be1a22c41a1d360e7759cc4385110cde1749e8b3891b49d132cc41883438572252959dbc9c9234da4e21c579ae6a24735b6c34aa48c4f4aa3fd238da6c91c9c9ea464365f358491f4d493a470d1fe3fc37d7e46c71162465993cf626ce714646d36ff3b80e6bb7fa349b4381ceeb59a34324e69b3791b2467b39c39946c921c48cf6c73fcae6299))))
(br 137
(br 91
(k 8 5 11 0xaf0af44cf52713b23e7b3488fcec45d7c4c5412c94512fd0319fc4399e36264ee54ca5a2c4753264cfe7aff058cf443a263e49c93d7c6f45850d128b24e086894168e775788fc6c4148b274fc4ce927d90cfedb0996e823e66997592f2bf3f116c91ba75a66c217657a369795749c5dcbdbb590aecc532eb13357c55dba75abe8e13264d1c264bb1fc84af9d7339f89f915579775997d84ee3242ec9e990fe57d9213cac99532192652acf73f10e8490948bae7b0d)
(br 126
(k 6 5 9 0x40c848f92b2492b9e921b485528cafa494407740abc284fe59a488123447459408f65251a7f08d579bd12db)
(br 147
(k 7 5 12 0x1fe8e8f058cf44ca2e1b2f0428fe97cc447bae1a948892c60a4f5211099893d4acaa8f4cb9c284fe2c52b21242cf4224fe6313d8fc144b8fe9eca54e12e81222b1264a48fe4147346a248491a21a634150a3946ed5d333d57b6c6e90a3dc6ea121b4821ecaa8f15f7b888b6499a3abcee22a2c94753a3e5647c3b91aaf23e57d0d12ab)
(k 8 5 12 0x2644cb74729b6394dbb08e536e927706fa4890cc53229c8722db6484a355a241ec86965022230924644656d958923246e536c39e6239ce27707b39c46e3aff3890e2475f15cad324f48927a2cca4c453b44a0448ebe456760c6af6dac44751239d1d9e923729b699a19fc378db4c905b0837acc6da6452e0b61a1844b94ee1bd1b25e19e3aff20b5f9593b15643cfc9f897cfe6251d230ff3fa8916324835f23a1345b18cde77869612cd3f0db579117d9ef4321a22caf18cde7720b2ba48a0c352b15e3aeea2ccebb0d2c4451d58cfc7f87f415b74323a326c227f614c90d12b4c95f23256eb5886cc443da461ad669937d467a8d))))
(br 127
(br 149
(k 8 5 12 0x13946c8c7e8979faa31923f5472148e963f5239ccc41922ad4633d45ee1bb43193232522ed320ce8d6786755a8e963f41668708663af88d13222d0e7f63d0e7f1d1765586394628c37a2d1299146ab0bb98cd4e21534ccc44cb745dc8d362cc3da2c91ac41cd32c73fc2426e823f93f73824531a0a3acf10a8eb755619c5dcc4dd33ea650c1327f8ecfc3f9299f8b133a244c89fa3f4355b74e6264478ceab04099d56cf132474474ce7155b75460e6871fc3f96c4c8e6198459470e6f09ec748d39aad671b)
(k 8 5 12 0x2ec8fbdc4489911b299e9294241ef579492928a26631b23a4c9151133b0854387f1128db38ab22c6797645a1ca899e7f9ec6e633f1b21a5fa3248da0d6e29c8dacd230fd264fea32461071b5b9466744855b644588b7da64518898dbf41331b41adcee1327ba0ca30a3a5889176833245da66a6176519465f1b16d8dc8d3627f23073a666222458a0d6e15333a3e26662d99a8598ce897ec6e7b2122a2529cc8c4487f4cb763e4249c89199e7a11b3930a0491909a1a241673b90a3e4750991a6662c7))
(br 125
(k 8 5 11 0x16e55d4c3263a2dca30b142d0cfd9d95d19e7f524ae989a4d0e4621c1faaf44aad8e4a43f47bb3cd2770b7235fa2154908e945fb313fa25b71527e5b889a4844aac4391d679fc20d420a78ec6d3344addba48c44cec9913f9794999b3c1cd5e4ec993fac4519335b89fcccfedd6d8db29246839b6cff33122a48992bd49468830f73b23a993fc8d8f1112f47ab24bcacb3caca3ce22468f938cf24f593f91b12f45ccd6e12e5dc8c97a8c5d92f999476f11b398ab51d644791a5b9234fd9eeb3b822e5e48db7271d641adc9f8b78d851d5c7b938992bf1191858c9ca4898a66b335106b7979332144091b4ccd59e7719225f2319211aab9fd5cda23c57addd6324218fe810c6204e757679067b0d)
(br 123
(k 8 5 13 0x1334322a9388d23c2649e9ba1a0c455099f89708ad458f434182c4df150dd589113dc843bac28aa22585112c2c93384ca6c8ab1e86839da1c26d278692788a2a435152c88d2868710b3b042cf53131c149f927a4c451224e4ac95c7d2fa198c0a18fd0cc6b106f9584f62222e83438fa1e1247c93c7493cf50507159c448f8631066fc4a22879488fa2284cf459c34ab857c9c939ee1286cc532db24e36e3611e9924e46db26714649d924fccf3b86899c9c6e893c451219c6cccd373b8f93b27f1f14628cb333c1451c5454ea30995aac1067b97927958939a6362cc64864d0cef310ab59a920ab388d2a314ba1acc4ed4ba1d25932b8aa2228cc92565192b10264c6cc64ac419dd1a12ea327a8393dbc26b1b12734cf49da6b2b6c8604e222e37616499e1acf)
(br 117
(k 8 5 12 0x10973c7c05dcd6632308d1769b91c1532c711248c1cdce4e6468f0bb9893a8dcbc28d1a10b3d93851a349d91b3e0a1cc7b1466481769997d45499a8438b137d45372384cac1dd3247d1a4f5272348fa6c5192b26c849c4b3a3f619a83ba3caf98a66460e623e9b2128f31ac423e4e4d86f0e68f98a65ce1bd2727f335b825753939ec38a344e6364e6564acc60d99a9dd1a13951cac73cf64e8116e48d1b11f48ce3619a92328e5611b233ba659f0d)
(k 8 5 12 0x6915689679fb3d1561332f073439327f6d8cf0ee23657290a30e73f3f8a75e59e897ecc49783fcf67e3259e4fc64a5c93932cf09eb259e673989908d64a3c8a8c94b9fc4c82366ac92667acf51c346d9324a66a33c9f8a8c6d1f3508f33d472707749d9e4d4979fcec2ec7f9f89eb259e6786c8c1a686265364f64e112cf8d8b1236c92dc5891b234a59ed9249cb7195333d08d22ce659859d653249c4fd675964cac518a38aa469b869492dc32a7a5b9a43196e48a245388b398972868955cac2093f9490527e874f512b37e897147432361ecfe25e4ea113232498a65368b27ea1ade131f)))))))
(br 91
(br 137
(br 93
(k 7 5 11 0x3f52110f439434191b4fc7ea868b9093f8b9948bc1c4861e9491545c8eac33f069219c48aa7f21549074bc9792f849a443d2127e87cbec2b1a49dc83897a8cee2443bb6d214191723a9b8ff4fe4241e523fe2e833483fc1d324147f87794c84478ca4a60f173da84979216e897c267e4bc9491784b742c48d5493d4be133f3b85f0912fa0c3d90994c5e0f11)
(k 8 5 14 0x50c8b83490b21a1a5f494441fa43418f65ed0f4cc4cd0a50850c750f3f24e8317b939ecfe1bc4f53132a647ea744163e7ea227f1157ec3c338692626f1fa9d9bccc47cd211d0a2128ea26233f45b6c8e8868829bd291a692196228945897ac4f6eb1298391d287279893343c9d11275c461a1ec3db743dd8c8f90fa1a221eca9264fe8b0fd34a7642a313350c2153197d251648442c6c23e554491d42a2d5617c98a64274d6456673b4144edce4563f1b25e3fc93cbd125260f1721e0e77fa3f318dc85464051d12f94c5dd6c9))
(br 81
(br 141
(k 7 5 11 0x1172ec240be7798a0e690e78685d21e776e83fb9c43cd33b83aa43f9b67387f0ff1783a6487835a1446c1c444af45995321fc42885085879fc833d0a170c1d522422be1b1d0fe33a822770d3fef331448ff11608a4a6433d87c7c989cb070e23d8a91535187c34d2cf262405319088ec0490cc490a0e21e1ad9f07869a6764c50f06987c844260f0d8f9074c5211124c43fc1e76262714cc35cec9)
(k 8 5 13 0x1332145e62ff13b0f035b9cfe0ba17ce2a93b8831dc7f8bc1c04eccd130d084a8577318b95d4cc475133908ea259e5765f0d87b6c0bb35cee1a292ada76a1c550d83883aa4db09da145fc459f0d9383247b97a53492221125d9c6730d2124ecbb838770f6ab15f5f9ccc62eeb1524489913a89112276873511254499bf62a52e2f492f88ba2a631ec3da2d0a152485325f50899c348699c31a8e8b8884453b27a2418486bacee435170cf11448850ce89318f64310d3acee1fe674495cd210f0bf2f318692648aa0f17418993fa848b90645ccf115d9172527128e8bce445eaa386532f0e22f8879153fd0e3a1ec83ccc6b9784e6aa065319c5124325eab9acd33b22a4bd498b94321e3fe866345a1592fb))
(br 65
(k 8 5 12 0x671171f11220f333f82162a7fa49111ff3d434869fc90912287219e8a1c844cd44fe2241a4d69945c3c9ca6e5264246939296448bf374341134352487cf6532134abd9efb0ee2c458914fe25e8ac341168938537a988b9cc7e1e1fc86c9c4a6c622499458ff0f67b6c4cd21349178490f22afb54810edd8788da460eb10da0be87a1e0ea904cbfe6222a43c94cfe36a919e9fc5e0e699d8a4bec8488bac284bfcd33111b3f5ff3d21e22e8ad25f6771494262e0f6262ff34c5cb7075090d43c4a450d4934c862afb25e524439534121a9199c1e22bb)
(br 49
(br 153
(k 8 5 11 0x1527723e8b2428090d504ff8fb244561e11d679dd562fd2f21a9790d456928525e4761b1145bec808ab845d262a8dbee6a4c62e4443baac4d88ea228b7dafe1aeb2ba42915439d639cfb0e7989f67121e4c4df37458a93747da1cfe0ee3ed0e670a9888adc3e3e8b1f67f67b6c21e9b8886d738a0bfca48cf1f6eb86c450e4446795c6e8cf0aa5f2bcf450994fe15b869d7171214d59e0b154c34e5a38cf97bec6786138c3ceebb)
(k 8 5 10 0x42602851352b3414f63ecf39c6e848c3d42374e78684a4993f899434dae798aec1a4854588b679ba2227f0690ce71a89dd764c46ea623ba85118dbec1cf0145893a15091cf0f1f71b9a86e9112a329a4bec8d91b979374be13318b89b8bf9dc3ca4c5c33d7f2724f1127b1b86bac8f845aa4acc061e4049ea431f64850c04e75d83f8775dc5c116559fc7c2ed4239e3f056d91510a8b2c63f9112225545c3c908549dc4f6428b67c6c98a2a1dd4226cb14bc6eac72188aedf61092ac3c7dc6c1767780cfc93b6dd743))
(k 7 5 10 0x47e868b20e2267e22c35cfe3ec9077878a9a1556475211530d21a19f0d97b2490841d9e698ad249784ca3e1b1145bec809118391d0df1b23683907a4a2c42a7e6a44488a6c88a364f556cf8684461a8b08ad260ec98bbac08788c3cce1dc8690daec449f89987c7d1617e262993bbec45aad9edb)))))
(br 81
(br 100
(br 141
(k 8 5 11 0x56657051f689c742a5563fcff0923b0113e4bc83b3e564bc4799f352483fcc63fa6448646cf2fcc422f1d8089a8ca4dc8441d1f179890f25e21b2f2f9ec48662ff0ce7ba0e49e1acf34cec137053481a5172b4a491a27217085a64e9f24ecf12f89d661a25efb12967c1c67a464bcb4bde6b0d04dd9642ff22a8690d91c5e62d921a8495d20b2b15709a18a0cf49cc364e1294361f5915683cc66b1f20e4764219f0748447ac24d88f22a7f83c5e622c33d26411a7bb084787b3fcec8e95998b3ce33519e2764ed37593889b4cc9e1ae7)
(k 8 5 13 0x225328d2a449d1317084b84f61c27b87cac3dd234f8d91b3290d2546633b1217fb84f6fb101678714f84dc14416761ee930f13d8fc26564145a53573c25498bbac25e1222c8fc261e384abacc33cf4276924f63f0f9193125717149458698fc3c48d178fc25d61d70f1b2a4c5c8e94b0f69b98c35f73907d9fc9b0fe33ec6671369d0415587b27df627c4292c679564123e8d19e7f95bde6244c45ce3292829a87bcbcff3dcec1ee464a49985f3dc4d15959290e3318bb648991398844c8a97e57317ba15c207f406467b0f64fcac4f8ab87c7e120cf331059595c1adee3fd363dc33a6e0a05f979ff2b709ec45dc213b4989a7c9d8f71ee56cf3488d26c57081a59524d99c23f3b4a66a277152c658e13318bbac548a98bc4dcf07))
(br 103
(br 149
(k 8 5 13 0x2364747b449211fd321ac47c749954a143d9074748eb8415ce28e9fd32a113a7f89f26a4f8a5c6e5e712967f988409573d9eeb322a2067b1b70b644c91b484ab5487fa524a5421fc7ba34c2d91b242a2411f46aae364bc858685d84b509c60e99988bf2a488a643fd32a18e8ab1214290f0e33988a64599151561fe973d8db65c25f08544823d0aab5487111e184fe9f12f338c6816c904879c238463408acc742788641dc3293d8d9237594e446eb29cc7c9c9396c94120e7294145a4f398fa344291aa98690512e91bdc75a0a415ff390d9868977fc6c22d1b9485f9ed7693835a0494aae7b2531b709292ed1b07988e10e182d8446db34b21e49ca98dc7c9c8bf27281709524511b8f88554823a05c2b30ff70953219e8eb3dc18e4e70821aec88c9ce13d93946c3c7087b95cd645888b84f611a812227b5dc1e9269)
(br 141
(k 8 5 11 0x1323641ce7a0e34123e8d86aa4835922e4449ab9c88976215ce9908f4288d2433d73aa61b1d094a84e59eb848686357838c1e523fd0708bc1d3e4351a611fe4f8f73290d839c5b2434f70ba46bfc3dc3da1ad939ce26513b86c1d3221507364428cef72025b4739328586c9c3f87ba14c6949cf430e7909b6505799ebf513310469fa412a67a4f60e11f38a3507242fd0ff918894bbde6213927ce24e63f2723e4f54183aa61a69)
(k 8 5 11 0x6c9faff43421b151cf17989150b4d30708580a1e09938aa63e038ced172723b1f08b4ee4f118684d513392727ec7c225059ccc62eeb1ee8b88b24f0f08ecd513170712be6a4c48bd3c9acf64f2f13323a8993c461a23b3920b170d25264e2531d24f3d9cc3e3edb21e4d49aa05ce43db641454c05d6474ff0af758a1aadff311d70111f11aa78791f7fcf6722a45d9d71d1531f88901135409c2282e115e6935cec45d12709524e8f738aac07f4ca8446b66622a48d34aee0f23)))
(br 93
(k 8 5 11 0x27b091178eaa443e3621f3597c349e88dc35b331087d24d21fe6922ed998859ca43fc5e13070fe1fb0f15f434445432b8b9394461e7f40b6c73a3a1c5119c839c3c6321e21e7183b9c958959c61f118484ae3a1747184c44878be3688f11d919ee1044f84c3cba775487108245c98bfe72672b2234a191a7198c6db2ab13618c4dcc6422427b28634b9c9e26c8ecf41b4e24d49b25ef790cc414428a04e3077f86ca0c8ba6a445fa1c4fd349ed7e1fe3fe42fd092124d21a5fa25e6c9cce27b2f9130da714244d9570f68bb66571b236444e78e911958e74dc8c3d9ce84c1cfe99)
(k 7 5 10 0x23eeb2267dd5c848fb2bc3c7dc3445c84849663ee620d21fd16fb20e3fa4f133dc5c4291615cf61ed2f3f42251717263218991725f2141df6ff112888893d93175b9c2660e0f7070f711709fa1fa26470d243bc4656618991f20b273f5d6444445ee571176ca75f69f))))
(br 131
(br 89
(br 61
(k 8 5 13 0x23e992ac54e3eff1113fd32262bf2ae6cc554b67aec6c8d9458cf50bdc9484d8674893521b514a4ab819da130f15763855c7dee08d94b9c8aa96d95d8e733c366a27f2a6265ca9b192848c973a361a3fcf74ec385326783fbfd8e8b10a2ae764a59e55cd91a5cf0f9edb44f87b9532ac3d9215717639763dc4e9a4e167d24339093f83f8714a6930f7b89ea6467033d261ef70386973b8f95c0b73b649fd8e222439fe995dc8c3f5123f86cbdd92234fd5dc4c3f81c4fee143e3e48db21227f9d9233fd7627a91252e125247d56a5cc41561e264693390a1fc45b85b36d10f508a0a530f6cbdd9f1b)
(br 76
(k 8 5 15 0x2132908fd765255c57a535518f3584c048b8aba993e4ad05469092461bd1ac79ac34378ae1bc9f578cf27db24ac5dca5ce252b0c7c80a7c4a5524a656e7c09292464fc9dc6c8f99e73a2e536d05db9c73cecff073c3e536d958ff8d8439febb91a6c4190f19f1f39d1646d2325711b0aa4d231c5fa7c14245cae3eff226e78482ae3e47dee0ff8fb1ccf45cac6c99f1b18e31e232370cf48f8ab89870c5c9f22e30b9cca46c509cebb7f91f1febb08d5dc4c8fa260df1709499d7ee708521a7ccaebaf913067ca6a71b23e7098f237b9233fce113b13536610856392c70b3c2ac9b4588b6c9421fe679c44edfe9b34d4c5da7e33c1bd164d8fa3410a9b11a216a64f758e69f19211a731fe9b5d8fd11abb06ecf45b9e5731)
(k 8 5 15 0x408af8db3c67aac1a6560d669247492ed1a2349accc25c8d439ac4391725cde468f72dc7c43b644a50e26c4553543e96672864d5d73f4488f9bc424deeb06f4d82aa1b2b43c3cd6e76491b12b435b250a0452dce284448d6e79582aaa44ee92219a494a1ad95d93b364a18da1c4c549086bb349ce1ef2946a2d9e12e8d2128699f1139d5616c8fbac3995c4b8ae870b621db25f443b6422b174a445ecf3575b9cd63fb241ac7f7b8d91b27f8db3d3e710eb3dcc21acfd2a58e0de10f3f10ee735cd410e6935aa421e6b7393e9b12b4f9fd922ac35bdc7f06935aa4558877b887458f70d28b548ff2b080d05522573113164cd480901438d2a9b58a97ec6d9e85)))
(br 93
(k 8 5 11 0xa906954b3c73952ab1b244427b1184a350e1b23baa4810e68d6789e8b11069126691c25531155a3c2568713511134d050e4308797469549cd9e42467d0446c4c236271110f95a2e22f4922f09a1b9d56710d946850bf6360d939e2f1b05fc5d6243d572ba18b11498bbf50611184a3443d0250e22ab899111fc2c96239cd99891139c88ac6128d919ec1cd161cdce39cfd3d8919cc1cd9e234f68b178d939c6926a889cf0911345821b3c7b2129dc5d4245c4dc35b226c86895c5d0d979cdcf313896122626d3f8bcc42c2694265686c441fe2e4ed174c61ad909ed46560fe9b2573db095511b9f895d84d246e133d20a868a5856573139b9d0e99)
(br 85
(k 8 5 11 0x152850a9428b3ced06eb2723b8a942c8c214439196c10b1710b05398a91490f65b21ca646711ee08554a1b3d0a943636fb39854a16461ed3a046e5741152fd4290c73a2e9190d25323829cce2cf07ba0cf613f504ae339cce238470c3c678677ba0e7626426c8c7b83dcf6674ca0e3e3848b89154a3c48931709413dce33f0e12a5ee25e1e50484aa4e147c8c525c24ed36830115526b8486722649988cf2570fa49cd0ac9)
(k 8 5 12 0x22a1fe97b250e0e32907b94b248d89f2647b638ce4646cb19925fa7c5f90a889ece613138b3c5fa1c3fd8e1ec46abd9e734588ba7c5b063bfc4c9fd3652498a93174fb247b88557b3d06fb1362148326d0e21cf60e7959473dc4c2a67e834c89b1fa26d1144e0a1b234a127126e527309997a0d3e1cc83106b10e2589ec45c850829ace242d4ce6414991fa1ecb71741a7d8e0d6479ec2b9130d91c4e753938712645f2528bb644ca0c3995d1a9f0858d887b651f9784f8af29738e710b498ba6d92eb))))
(br 126
(br 103
(k 8 5 11 0x36cff1662ce7615edb7584c840d0c9955c85cf1b0af9485667e852771b75c041230f9e870922a99a850e7ae79084c912468a9123290f759a9cf45582195699132890f68545bfd6611d12f2f46d1627b1b9faa41568199c5dd71f15e0eedb348ababe3621c8b9578ea140ca994588541abe024bcaf0db0f7213989bb6d2142c441ed564855e486231b9e88d0ef310bf8b8ab23552e10c610e433988717f2f458999cc3bc5455d156dc3c2ed03173390f45d154287310b113d9a692fb)
(br 93
(k 7 5 12 0x54487a373d1dc3fa1f492a444e624bd3921e12e7716627494091a39c89c548d2260b3132f8fe813390f4e41de1e43cd34925f3110f2fe922cc4cf6db07fb9e560ab0f3b8879de7239d223ad52ab1019492b227018e91722701759132268dbfc8988b0ce899133d9671b7f8bf0fe8b25f1b6da84a5a421fc9b8db9e6299)
(k 8 5 13 0xb30ae54bec1667b0ee88d061e50c4c63b337d877222a903ae2267958a1989a498c74449ee26db0973486915d429f0af2221ed128b7d815394a7f0f2231344cf43f87f57cc5b61fe1edce8b226af59823e578ec042bc2ceae618993544e3f3175a644f90f1168527b1113222e5508a8544abd5615158eb74945c9487b8ba225251d446a6fb6d91723a0f7477dc44888a3c7d57437584467e8b85487b44aac0ef0143a663eeb1124c5114c89922eab11d88a1cce27d1e15c42a22991564fd0f43a24f6fb4184c954131459ee3eff033c75568bbad66c7)))
(br 136
(br 61
(k 8 5 14 0x12b4cc74204999ec249ea3a102833b8b0cf532c71662fc9ea268bcadb6176556c91348c6392328e47647135dcac177091771d89afd327f246978a7c8cfe43c2a72b87b6ceb3ed7e9b1f6415d610f95acc4867afb1096ebad321327f08b26e3eeb6d9491ee29e56b316522e3e107097bb6c17c5fa2e3eeb057388993fa922644c8553f8a47b91d4689fc8cfe899ebed8e21248cfe2ac84a34ee264849fd7f1327e488bf3ae120ddaab646913234d64911564be7b0987cad76564995242ecb387b7421eb3959f67f67d0c27c4fc35d61cca4c4c4dc2aa2d3258c7ca98551baa4c26267f6d84ca922470d8bb6c234a4c8e1aeb638892560e269a4a1aeb2562fe86db67c9c878f74c96643c539a4996d83f9ef1321e44c89a64fedb0fe1ee432167efb5f93d2cc43e3e2ce564f532db14e6c93d2fce629250db6f741bed9ee1)
(br 76
(k 8 5 12 0x136fb27edb07f20c8b10622e6694c5c1fc8b999070f6db7451cc608b38c7c4588b21d372b6e9131334da1e1aeb1434363e45ca195e39ccf1f6d8db14394bac39cce8b89887212544ce136dda1bac8b9ce8b95acc6e92b3dc86c8cb2a524ae5e5753d1334dcae1edd6d8db2b30d23a4761b230aad0ce210f1d3fb75f6424aea6c2666734891a1e3b0d758f702ae3b0d8fbac8b846d0e1f2b59b1c385b62cc385b6dd23a59cf63e17e2471d558bf75aa4759b7278689e9cc830fe23a7f86a14474fe15f2f45dc2dd7d91d23aab1572306987854c3d16b395b3c7b92f2ae26484388ff511ce67d0d7e22e97c353619e36cb389cf4476761362fe2673c76a30dab86dc24679fc898db22cd28e86dc4c45a3684c3d6643c4d9a51d919611fd9f3d23a1371da8c3656bb)
(k 8 5 12 0x3ec10ea975ac44d9f649dd69f075dcd061fd2e0976eb848a87ea94389b12ee14f89e82bb8692690871ccae2cc31d0cff0940b6c448a4a470d15222692205bb0f6d88127c45a1c54912ab7d88b75886a2edb1c29f112ab41844aa566c70e62fcc63850609f9c8434e671a4c9c12ba1a2d7ea9758489c44b87350ce22ca4157f49709a4892a5b6475491127f21a0919ec3e561b30f5faa5664754908938c9ce103dd671d868448bab3242919eaa556cf1524f8e1679161528724e9f0875493ebf06cc364e43552cf7588d1f63dec21fd02cf5d913212066b19e9b28d091c24ee45421c8e56a9077548711ddf64742450ae795b3d568f)))
(br 141
(br 93
(k 7 5 12 0x2267106eaae26a910258a848990d6e905678b1ac8a1aac44d568d98b6443e864bd364c47f8fb98cac2e8cf55e561fe7da3c7f8cf21aaf2b9a9c4585fe36ccf19f57959fd420b38289199e33dfe1ff2b82d84d33d1361c66a33c9b196b30d018e6a6526df654495cd5ff316c91d20b4333c0cacf3986526e470d2561677fcacfea1909242ff4dcc5ce99)
(br 100
(k 8 5 14 0x7155c344ad1355b84385563ac27e56ab38cc44f53ee71d633cce3ad3609b3d99d561944ac9b0da95ace0ae1156257177d921555fe2ac9b2d22cdef3586cc5b226dce9913e55882b3c87acc2b35782a12eb04f89f48ace0b1f3ee6a47447e12eb19e849138eacd5209f82a1243cff95accfe3ec7f9f72113e978d97f9cf2b4d82133575a7c286712a67fb86563ed2722e7144aac7b81be86893889d93ba8bfcfeb311645c8b7d8a8a3b2b45dfe9b98819f1d54acc7599459a4e892628ba6e0285)
(k 8 5 14 0x54aac1167155ccc578810d2a927dd60e744d0498a04808de4047fa1eaccf4baa9152e1559051130d6d9cc2470d117352bc9aa7dd621f2b1130d2bdb643c8b02b9cc9154cf40e331385b21c273549dc4888790f73c744061e91a084061e9128a2556631316c87b4491d1b3311121127310e8b9fd0ce220420b6448a76893f901474878ff9f9a4808738e91d37aad52b31b22a44598c435ce235b273758e71054867a45c504ceff98b6473890954409048b6c84890d20aa44f902d921ccc15d523bc8d568f14309f6c8ff8fcad564349f2ae4640438c34db0ca435b6af1528791d7f875a03270e23762f43449210c30d21f5711aff3baace62bc475522bc54b666af7054d172b548893d8869a4af4685490a57c363b0f055c7ce608dc39571f45bfd6699)))
(k 8 5 14 0x21ec94d821c9ea8e7b0899ec86d1e7f31219331b27144afc8695ecf45bec8982bd5dacb7493cf61e22c22765459c48fb1e122bd2b10999a464cd7e9b10fab9590be7a39e6327087a6f5757a3f3586b6c8e8aed651d15240c248fb1dba15e8fb1c87835cce3e48d5f358084d99f1715e8f91f63c042bd8e89841b1e2f05192448db47c41c5d362bd179ac2662eb1173fd13988fb25645df73120c21e733d87b9177da273145845df695cc40f72b27a3e6a715088993f82cf44dc349aa2686cc5b23ac988eb87d0c4c4eb958ca732564ae8632c8c54a2c7f91775843cc68791a6dcebb)))))))))
(br 80
(br 109
(br 140
(br 101
(br 123
(k 7 5 11 0x4b8b327ec3a193195cd44b84b9ed9e27e7b106cf1295f4fe872f28e50e664d42649b311061d522cf0f628c98a9e866397bec4a66e1fd299981071f9ea6f1b253335992f25e4dd2facc6ca1c9c292691172faca533367897a7a91047e869990eba27b335852e25c8321cb161d6499c767f11)
(k 8 5 12 0x811028b1173312e12229d2eaf93bf448e662bc97979434ac28663a692f4993c2409746d4e99c265e14e8b25c10ea72bf43458874b97c4c84ba9e9a91c267e4bc1ecc73f08940879cf4f7470de3188545962534633da9d5e25c45ccc2a723578d53949192f49afc9c1a64221c4b9d48540a9284cfcff130a72be96098adce27f0399c69e97a5c44cfee519e97a2e660ff3112e11327a054e1ecafcc4fe8b2625354e24681297313fabe4e29a911024392929cf76d1162267b2ba4ce6b5926a4d662d54b9c433d166329a9193519e43a18af20c409141ce267ba98439ec4310648c86976a84ed02af589fe7efb))
(br 141
(k 8 5 12 0x13729c4ed4d90c4c44cf64fceb11269b68831ca63106979dd4b0f0e1979ee29b2f87859a273312991842cf66ef78882a4bf3f155226b399c3e76c30b2a665e1ec4c52e54cbdfa2472f7b92912b9a8bc9535330e764ac7b16f3db849107b1d5233d9b8ac9532f2433b89d34589111134bcbd321b4529fc7b5bcfe1ebb2864f66e29c4592b54cdc29d165f0a7a794d54a45e649d4726ab993f47dd625e4be6af3bf9c406397dcde6a78493b26654c54c266a484e19da8c5993b2764c9fc0bb539a9ed464fc4c95d5bd1f958b754cd4549662a5473b38db41333dac8246b27b59cde1ecf)
(br 121
(k 7 5 10 0x21dd64ad2e25eeb12b99a5e124d4a3c4d1f28e52c3ac9b2f47e924bd47899ed5ebf0a32bc9ba56972768193863146f72868b9984b89745ccdf629214f47a5cac4acc626a0da7b1f936972f27a534549c54e0ba4aeb2970e254e9a81a4c9ca388b0ff4f1177f3888126b2ba4cce12cf)
(br 126
(k 7 5 11 0xd21c54b491d6988bf4b8524e6693d96428620a0e5e0e64bcbe2614b4d87899c3c2667187b55868107b2fdd643d132fcfe30c97204a3a52102eb1475f9fc89a5e9752d244189761cec873f1214c5322248784d1a45a7b3f83d9215fa644bd4b170a5979133dc3d762ed1361a2c07b89d1d0a07f4cdb47d9371332f899313f93727e14da4c9cff13a39ed7eaf)
(br 106
(k 6 5 10 0x4f1fc7b262149899fd172714a50e621ca7f5bccca18a5298974f5113d8534ea3da5d873f29a25e444f73f2cc52d35022cc7f25f334b8831cc3f906a53ad6e12f40897a5e7e2951345ccd870f)
(br 136
(k 8 5 12 0xcf19e8b1862467a27a814c8a99fc70a0414ee140abc33e5e8b3dcfc2eeba5459e4cc99aece625e7b2048b6184759ea6cec5d89945cf42c57661cfd0658c28d6567b8412ee551cac394ea22cb358ce52c61fd1633dcb593492b23f3f709ee925ad2b266c30d29919e61adc8f841cfc8b5da567b9bc3c0c6b30639ecfd0a04370cfc1497dcfc8b5925e38491a1e7f433d8b313258cfc3dd0c1ee7e8ec8d764f58328c146834dd27a19ed9ef7)
(k 8 5 12 0xbb08b5d841b3c4b8e653441dce1ebb3d9c4398bb41cdc958378e5849c577132124259e534a9c3c2faecf645c5f04bc24eb40c3c7d8752fb0c7584597dee4b8194d28187b3ce21d67107567b84fb1171034b38c248490a25d032b0cf38897535c20d2f77d8a5b3d35536127ba492b22ebb3ed4ea324e97a661ec98aee864bdd62ca93d2407b3fd264f4d26215e538831ed764da68a913353093d1e9b499ecbe26394a32bdf62924f2f27b03a8e62a507532b841aed623f03da0d76c314a424835dcbe1eb7)))))))
(br 152
(k 8 5 12 0x1fd276a8710999e89924ed5449fd9624e9d2bd6e33ca316d93b543564eb78bbec8b94989844c5d13a184c8a35863ef70f693c4d97052ca49d9e3dd8644c8baec9b19e5d891aeeca2476519e5dc5e6a714c8a714f3511f2f935679c44ad23679fc9a92b3f83fd0d355da663649c30dee9b10e379ce7f1298d9618f9617b88dcd4439354b9c48fa6c9993d4ac9ec9e267fb78ec28d233f89ecbdee0993fa2627436592f07f1ecee5353544c6cb9bac5fa9313176394bb8d83b0ef1b2e64d97f893d844a9c5d9127b09b5349a9197c5d6f090af105b6cac3da7ee10b24fc3d87bb6a7656415555f9a416ebf90921416921d54340a2422c1fd17215f895a045fa2d76998989a831d5e760ff3b40b2c224488e2296a6addaa5927a5b6ae27e87ae8c30e32f0e277c2a042567f6594f3573ca412f2f25ee75da6636fd)
(br 158
(br 132
(k 8 5 14 0x1332be116a98d8a375b3c54d27408b72cdcecb054b3dee30e1e26d322a4a4a044bd465d92f2642290a368cf40a8ca99367ba8c3e222644097651b3d1f152dd16d51bae364bc97a6c50d0249d9e4767e7f6591d49c7b946446927f24e4d84bb3c4bcfcfecb09b4b9493fafde72b0a765853b2e9212f20576990975f8408970ca814ccbd767b7088b18711548a6933331323852b3dcfc95bcc1ed32bb2562cd3f396865264ecb3f875820d772fa6849e9a449d46198c61a1e7ea90fe548bf49d2f07f93d34f675d256f13)
(br 137
(k 8 5 12 0xd51aa79c8465c148888b6aaa45f9168d846d77054c91d79b84a4891525522243d98749828a394e132bf4482b132bf2a52e691529190bf461a3a4148ebac415063daee7e1124852987b5487bac6e882a0c7b9faee3623e7b0534f72948b555eb72662048506922d0e7b9f9271213d9a5fa534266428e84cc851d57cfde620a99cfd6e3f4b706990a657611636c4459d24888392c4ca408e7b4a2493a372911634a65962a448966fd054a45fb1127eac96e54c74878aec3d5e29b0f8dca5aa7f)
(k 8 5 13 0x5e43792fb1ca47091b07f1d68123a7ea5e7e8dcac9995e48cbf15eb7102e19fa371f798979fb33159122fd2a479894a04cae14bcfc9792f7e8a951454ca42ef433dcbe7e8b12291848cf6e13f52e1e6e11fd02af7d8a72a44c93f48cfe355536129254a144fa6c40a7e4dc7def110fe3dc79cfe4627c61cfc9391294b3e3628679cfc28a89296693fa46cb16e2de7e93b3e3f05149348bf4d8912b647d16a354845aa47b1ee4a656a312794a665e24439eda8fd64266da252abdb59e7f1865b4b6cad46a98d93325e95cd47f11b2ae431069194a4e4a49bcad52c36a812ec39f9a42536d8da443d9334393f61bedfa4840ece6c30e6af23b1b23a7295efb15e4a48915edd6a894a24dd146cf8dc7d6f0f)))
(br 164
(br 132
(k 7 5 12 0x12f246cb1122de660709ed7e4d97825cfebf93c4432d0227f2329e49d473329ecb1553dafd0588c7c4b986214e1408429c66a4152744d962fccf79867a2465a1c32d533fa1e5d867c5c67c3d468108787b0c05d54bcc3fc3ebe19e89aa67f93a5c4fdc2a1c16232b)
(br 136
(k 8 5 13 0x544f68f85d9975f9588b24e81b28f45f93b2269da063e1533f396575516e22e4edd13f49cf629aaa8a47ba15520f45d89b7b93458d4357b7433ebe2bd6f0f0cf7b94345847d9f7b1ee1874345e0ecb3312b7995d17eeb3dc830aa9ed7e8ba18eb23f0f23e43ca6835bcfc5f9ca53a5647d13b2c9cd35907f40818d4e811361ce4e7b21e57adc3f89b3a99e43caf5b8e512548b7898c30449fc8a6110a3fa0450cf62a4b58e62dc864da24ea1fd021d0d53f96e113573dcea08b3de86893d935f74509b7b87b26d1612ebf3a81ee7f2b08b3dafd0222c5552e44c49cf6774591423ef72bcee1476f9585da2cf35fa049233c9712b51a0417e4d67a155212ef316339656a31063f8fb1ca8367adc97a5625e7e579437b9134bc5fc9d1647c45afd2b0e63f8d4dd4080e68795c3d13729ecd2e1)
(k 8 5 13 0x3841edc30f02bc8b3dd6ccf7d81c47b3fcfc57adc44b2c5281133b9f93f45d4a3511230e7e4d34bf6261532b2da5b62630c57bee5eb787c84438e14e93f33c5fb845791667cbc535460e7275fb55f61867089d25cac1467b7d88915efba6adc7089790d4a2a64fd86430c370a74f61a4c3518b74bca99ecc37dbf61e0e1a6ccc15e4da6afc448e12be9b0f89ca44fe1e0cfa1bdd96287210cf90cfde63cc225d6b7898af1ee33cb79fbcc2ceb2226af2eef7b6b2e3f05)))
(br 110
(k 8 5 12 0x5bb3c22e66112cb9089995e8994c4c6a9122271b35444e36b754860e6a20c899fd6ed522423ea38d9aa2256ea9908274972b2642a69a8f89adb51f4cc6c516e64c83bc4e364dc8984edce6e7b0ea44b0e9ab716b348ab90ce22264e21c7f1f74d1f61fe2677089c6f22895bb56530f057d0ca19171d90836dc41ed23215351226e7b4c86ad7c4da5c4c92eaf09922eba6d11f5b92725649e6f0faa9a44585d50e9a4fcaf44c9faab2baeb86531128a176813b8c34493f25f172861113fa0512cb8f95726461c44a1b2caa843a8d531d0854093265d165709)
(k 8 5 12 0x2751b0eb54c74a88cf264739579ac6c2469a54b56530f1324d451c5d3f29d9e1663ad4653b3eae4fc710873882eaa65225c871745b4f6999ab3de64749a93593bcd97091373861e04487154c752ef39f8cf728cf32c488fd8ecde3645ceb1533f84c444d6b216e75d7459d5c67c6e5228693927b4a24879ee2dd599faa421d023deb3450cf87887a055e7b9438dca62227ea1c444ae7e8db3c9492908751b9e868db2e131f19612293a56a9516220a1b2dfa43d6e8913b8d84bafe7e16ebf224acd4e1e01fce2979fafde6a98e8bf1d61fe6645d2b1e6bf4082fdd6b754c249788daa42edd75d5b87f256a96ac3e5313))))))
(br 89
(br 141
(br 103
(br 67
(k 8 5 13 0x50ce121f1911226e65bdc87d2e3222252dc32921e43ccb51def19ae914799aa6187f98d9681038c74fe52cce21e21edd2eca487a6e2d23f4b45aa41a67a8e91d1328e99531709330714061f3b27731276354c73d8cb94404e24dd013d8cb4142167b237f93d20252e327b87937296a93fc3d9520ed0538c3d1640440696a9252828d5213019e9018cc3ccf3f20a4ee1e3551d0914761e475ff3d0ba1763b015494743c87bfd3f13e19daaa58cc843b8850ece210f6a98c4ae3a71107a587123263879ed46174428ba6f0de3fdbae114e0e4ca14c5d218219748794e7e0a72b14b98c1c9a714588127c8c929426566520b07152838d998a141c632838cb44b54fe41482a46f72aa48d970710994883cec48c64e22451d6ec3ccf35)
(k 8 5 14 0x1eca6a2c3763e4c5ff3512b4fc8145aa44881ca44c719017d333d8c90798931065cf5ff19908cb2328ad1c4ca1e265ba0cc7f65ca454947384a98ac76561374a4e29121420e71a58cc7089bc65074890a5d063196949c48598a048ca0e9f21e198e157a666af72522049b9eccb2142f93732e9a88884a050a7f20ee19ec14328ce20f4b1079acf4ae7088399c639887f0ba6718d5e10f9494b84caca599652d4e90c64878a795cf4908cb838717bcc4d23844490f4599d3241c9a89ac26324060f4b1ba458e58c9071165f9a880c6507a596c958484d359476862132b0c6af9a93b29d098cc3cf6a3))
(k 8 5 13 0x710ff7b9ec878de43e2e12320cbea31064c67622cd2405578e975fe991310ff3b05d98912637f89a9121cc7fa698c25c638f88b7f9070ff29a24ff3b4393520f1948c21ca398837cac459ee48d473538841a8c459bc2387331a1e32ff4cb2c1bccb458433389d1dc2052e4f90c13e437988b70cac7f90f26654bfc63a690f9d89eaaeff0fd2fcfde7212e86593532e0e5727e7fa275b13701829210e69f0c226b374ac849b33d12f47798734fcfc3f67a4d676252d912b9ec4523232466b22333d9acee670f4384b9a441b2d3120f0f10641ce23650a9f01973d7f98c9ebce3298c85eec3))
(br 121
(br 159
(k 7 5 10 0x3ac3f65627cc32d8fd65a5c658fd57838b2dee75a0c1c219434cacba5f6189908133aa59e8b0bf8082bafdfa70817d86679751641447e6aa49167117ee17b9ec658cfa58860d261099205fa677587eb2d2e0e12fb644dcd226a07c726538b3d168722221e02474524e29b9ec3d9116e9490a68738a2e561032b0a191e5645a1c22c8943b5596067cedaa10a635296c2d90724313a59372934b7b9ed7e7f)
(br 123
(k 7 5 11 0x1231864fa3e91cdc48c1ee26c30fe17f193d87f4da7cd2226c370ca444e865255b226133138cb2e6e0a3bfd971915b7fa6e7b21094b2e329194948e0e27c3fa92556b67b20acb8fcd47f91f297432f9372144da949a9029f044e32a5a38a19c63ea49ed7e0678e869409fc4f8409c51d10a9f3f96c20696103191ba0cce27f26ea9348d98ea2c8e915a186cc766a51d150fe2fafc5fa53378c9ed9f2b)
(k 8 5 12 0x9d8c8fe8112b84a644648cc8676545070fe2fcf70995b3c4d62e4146aafc82c8c4f8bf52ca51720b358a830c644dc5c809438c8bf7e880a65371f908838cb899fb292124043dc7d7f350d5466261fb350bacb1329b8fc86aeaf10220415cce7b4c90114917e10e6954d1e132b2564ae13076785fc1ce120a0f7018b905196354b7358384a4d53dafe267f57d2c4ae3227afd4388710f194c86927c21cce22484c75324fcad7eeb)))
(br 101
(br 67
(k 7 5 11 0x404ff1fe3fe7e1470920b1f146ff109519092134b2bc1e6a7108e9aa84cfe264fc34b3c898919f9c60e4f49bb3ca37fc644fd1244c570c625e7f1f9d88b7f93344d86fd27e2474b1ca0578c9a4cf338389ba24a5897116699dc1c9fbfdaa7f2862971d23b352125dec3190b2c66d73322a888ae9fe2d1657fcd633436784fc41c1ce3330196326138c4d86f7)
(k 8 5 12 0xfd4bb9cff0a3739fe630fe9481fe3313579ec4dc4ae32bb7f8ff0ff2b8289ac6448943094fe42632524259bcadee1467107151c8c415761fd5751bfc3382099caba13498c85708e693f8919fe0b07222111229092f94334ccc1ee132b8cbdd02cf22644e7e41c3f67f134b8a19c420f3f3fce20ba286339a507336791320cc7197bb0c28ca1bddfe1bc7f88b899942ec84a8ca1bddfe83cd4e21461ed77130d22bc9597deecf045c85764254602bcd6865f7bbfe3299))
(br 131
(br 137
(k 7 5 9 0x2bc99bfc54b9c2da7c75916292eb1fa30cac868714a3550e7f0af4fe327b929394a5c5cfe7b0d9263194a48b8fd33a64f6bb0bf9592b10e27a2d0f21870cac949fa708ff276879f86d1fb0f4fc70a536fa4a2e662620b27b94a2deec3)
(br 128
(k 6 5 8 0x45c4f51626c9d8a55fc6666c303f67f1f73843cfd3eeb02ee6a21c7f98b3d46177311230f82894a467b23)
(k 8 5 17 0x4ed873322eeb034c5cc3999177582ed9ea34145dbde473121e22c4d59ebb998f71fc3db845487b70cf646758424e534b3c9ea2ac33af22830a39d83fb3d7622c82ced861c31143c69085085679fd7ea50a53387319daa2567e8394db0d0a4ec30e664552b459d6d534a1c8790f3dc8b8671a535679fcfd14a2127bb3cd2e1958f72ee467b2682132b256466474b67a8c43e5633d3f61c146784dccd86f70424d212d530ae7b21e56cf5190f11961ccc129739850eeb02b90f67a04679fc61a2c8795821a1dd628c679fc8b04375a1e664721e0d2cf999d6535f91912921d9f2b7bd544ad16414de1d6831fc1a4febf52837a0c379aa21ebf3dd868b3d93325c72c14eb1eea59092586926b093da46cf13b10988caeaac343934e349)))
(k 8 5 13 0x9fa4c7c9988b7388b3ad0e4f9490fe385173f3dcf7130e71c27b9f917848a51093dc5e1f2b07f376864ad13948f78c843e2e43d139ecac8bc6532bb0a38788caee461378c9492a5ce5641fcd248d0cacc64f70f95b3c22e26256bf0a945b3e1e10f197b8908aca2e330f27aa48e1252bf89bdcf6c30438a4a06664eeae57d87198991311221c7f7292b1471345ccc4595744d873f7f88c840975161114fd5343081388a96e99d0e1ec54d748c87b31a05472b07f8c9fe19f372527113a116cf2f8679ba263fd2f1995afc9d93b4ac45d0e664ec3dcac90a524849d8c890d0d528b67b0e1ed50f61edce28d0f7f89fc7498ca5d608b90bfc21d161f921518386933f0e1a59fcf717898ff17e7fc6423abf7f88ec4c22d7f0108b5fc662e995d95b2533304099e7e2333345c4c10f2b949492934399c3d86fd)))))
(br 79
(br 97
(k 8 5 12 0x1071352a69a107157993127e809b6422030743883cad0182c6c14c38b3e32455e61318cd1e0e41c79a0e851e612e0e3cd0721cfc3ac265627a54c89a0b3d2183a8f399c64c22331110a4f490c64b6f3679744ac42c4e7a223290851c68f19309190e3110692985338a02f367a1e36970a98392b2a49fa420e25d808e42a438afe668d87149e57076793346c406370526e44448c064e9f8dd06595cfd0e4060af320b072ba2c88915253073a8f30e3074580c31525e336b2360e28b6792f8abcc5ac8d937318ab544384db550626c94a3265136939578dd54e3079a84d913549138cc6c52a2a4f48b89bcc989139eb5642f7)
(br 117
(k 7 5 10 0x3ac4c43afc0e2633cd9e8b20c2187139919588216927b8988cbec8ca0d0567c5c232fd444f622e6611efd41c45d4ce61fa9fa3d0922c22e920614c92f0b347a4bf4867b898309ec05930d2486524a939cfc4dc25e60fb8d91e3898c82bcc6a85261319799ed9f2b)
(k 8 5 14 0x296363dc8b5f89fcbc17cbb1b06926a9f9c4721b4439c4fe28f112232f0e31b31ccc8c9c23ddaa385198883fbdd1783a0d9efb11920e2bcf78ccd42095efb107194094ca3b4387f292f79384ba1ca49371dbde321057bcac2be5f199091b15f014145791b439ef1d1079e8af076f78ca4443843c6e3249e0e10c38905439fc124e29795c266a7b11f8a8714f44cc52e031b2032797c66424bd1b41c429043886320c14408630729fa12533889bdb44cd949fc7cca871522b8809ec8e9c4725d9a90707f40c25050838e4ba05f733dc444725d9b838a1ca4c9e7e7b1325485d0ba5b38d2e568b678e11c21665643257090c227b054289eb844bc644f633210b64b99e26c4c9a4c3353dbdd7ef3)))
(br 84
(br 97
(br 149
(k 8 5 13 0x1071133320f1b2ec3f4ce0677ecfe26226813f4715f879c7479c2412e269e8f36c8716790c4f479cdd133aa44ba9709fc1c863cd073885f1766f2686ac3c4b86a8d58dc3d9e25c37b3de65d908fd067a6749428d20de852f8cf38c1d7e3cc94c1c0ce8183aec1050a355028989a2c566128c9099e9134248ea1353448fb2127ec3c48e3a20ecf022e96f367db45d8cf878a5b3de749849c42791221977134088787167a2cd2a314646e0e1f60ee1ea32f90743c1dc4c8cbec44dfb3d4b93327e17d118da1ed505f87a8d123cc9fc1c445162bf3d838349075197c17d468999c3cae2128506987b544fe1246484a531b879c479a1e1aa977d84fc9b0927b070d20de4d428e30f45d24566367d88495588c6de61aa5f10a73c6c9f8a593612f345cdd9e87)
(br 159
(k 7 5 10 0x44d071132273d3a9123f43f67b3516d5fbcd02fb2123fe7a44cf31c5224659f1b09dccc3aaee2622507252bb7ba0c979ee15e7642636043428ba5f212718388397cbb0ce898982e9fed544c5dc1cd28b19e25e2644d0720e3548589c6cb60e2cf19e573dc79c4c4ed15a491589c1d16232d50d58ccd41c4ea310e31b2528aa32455e60ced5879111c636cf08aa7b296a88383bddf687)
(br 144
(k 7 5 11 0xfb44d2333c41aec2b99f272665d879a6e023f4879235dd4df763115799764649ec45f6f70872f8fd4b89b0bea333c4882ea467a2059e97a989b25ea3043c4d234d1221ee914d88128d129720210fb6c641c63b014389e92301159246cb194bb3cc633c94bfc44c4c678abcd5fe22627190ba2067a48c04ef1b1ee4dca5a7b1b7f8d517628d9f1b8788db3cfd11967bce022ec9710a40a26268b)
(k 8 5 12 0x9725f151378db3ca585da8e4602f9a6daa38dbfc5d8225468b8a9492db1b071999598db559f0f29210f6d0918aa16361fe8db3c8dc55e6f7087b3e465b9fa25e9712fa58a393b3de7010a35d879a36876792324e631ee67c3d0117621c33d0f6d8d834a8def1926833e971d06743c3c7ea1e28dfe0ee42a1d9f1b9ebec4d84190f3dd0e3de323f67afb0de43a6c40906bb2790949d1b0835d875174b642494bdd1b43cf4ee25f731275f87143c048c9199d8873de2b491ee3de763dd235524e43c21e1e919d8e78dcf51707))))
(br 91
(k 7 5 11 0x46c296878982ea1e0e21e878d84f63b3320e13dc1863aacbe27475fcfc19d0e83112a891741c47cd933cede618c89021d462a6eb55f6425d63eceb1d6751d66ea1445e3a8901bb618798d1216c9ec3d0ecf8da8c0e71b08bc4e5e1ce3a712e88d9cc8dc84908389743f9a67f134886d0ff9f9c251e2e692328e9098390f44c43cef1922f0734a8d06bb)
(k 8 5 14 0x83bec4bbccd50d21a421622bf2992f1eed531834c1c3889a971075fd0d0e0d2a1afca494e8d8974fcb5c3daa87758426565d0959a49a23a7127e8c8dd1365669298299a4299c54e877988b0f78d92b212f720e708dd9994e5e8f5d87986d0a67197c241d65397c643861e1d687d253d376126acac6a88d98c8d99d4e2932b4848da5f096e9041d653958eb0c71f4ace229c538f33f9c516691112591b3f875934389a52e752761c5160f734c6642758ff4243fd4f19212212dd9e89ec76038f1014091d213193890f29c85232839c66a2033d0c71990a2e364247fb544bc7441d09268f7239a4839294bd1d84d2c12f94a061e2231d081a2cbe12eb10a43ca3c64d22971d3885b52c34c3d4e2132f10a38c75bb1b95a1d46cf)))
(br 114
(br 101
(k 8 5 13 0x44c104a33fb9c39caf899ee7b2261074dc469223a4f18c31a6d120fe9fbec9f9170709713f5398df683cbe32870718981a632fb09720ebb8ca4f1327841a87197b93f2030712e20f1f5199441cae0e613d2f3f11615e13078ccbd0e22693a0f112430111f23f074d90547493a3b093fcf5ce21d0727eaec4c9ac0490831a0f19349358ecf64699131828349fc319ec8da1df621e0eb70a39a93521e468f843cd4439471f809272c31b8289b92748d0c4749147ccc3887146e57057b81fe474912746506f721c46e1213284c8c8490191cd4fe081338835849f532028b8ca8e0ecf)
(br 93
(k 8 5 12 0x111524444fe3287f40c24206128f109109a6c1c34c44fe1b4196131b709eca49238c87b25e25e83a5c660ea52467b8f7095cd6128ca8e3624719889110ea2375540c241664620499afe127f022c9e71348770818494b33978a33dc660ecf07dd0c58ccd1e23a4c637091fe163098dc1c8c919a4bed06b71ce958a38d92b88909212e12123fc739fc7fb84bf1b1238ebec20e13079e897a0f3546c83a7b231f61965e13632d663721808979a491851d2327c260ea320e4ad9e5b54391bde3227ee12364ad195289ea332f919bc4460e21291c1c83d0cfe10512e9bc265f3d7093f20f17083d54e32f8c9ee2699)
(k 7 5 13 0x1313da3205f7fcc45b812ea731a0f354485f4053241c31adc266560c75745ca59027198cd61210420cec20bdc4be1e6321e4254f2b101839592121c4d3551435390938d861e8b8cb3e36a3136a4887a0c8ba8e32045ccd0f0713526ca54c5121ec89a1c9ea26898e8519fc4ad1687051cd49aa63658b9ee32d506951add7efb)))
(br 139
(br 69
(k 8 5 12 0x6524e52cfe7b089988369fe9a10749cf67f3894d4c642990fe0fe6305f31869059a6c4c34aa6633f9ec44cfe876a849d133109398d13472624854b8990e40489d84c67f4cbec22635348ca44cf62fd192568dcc444cca206221a4899965ea5038c46560b2bf17efd17e8cc46267b105399060710fe695f9ee27074caec48506374c6415d62041c62321044c464227ed523288a7e7b5f98df616d9aca4a1c444d4e30710773cc42dc04988425030f8cbad46cf)
(k 8 5 14 0x2bc82bac9a89a94f09446564847fa9e624bc94c26024c419441a588384c65d6a31c244d4b3f89d1121fd32f307f5785b1edab1351afc0cecf518fd1467e9dc1059e2c62206f8999dfb1900aea334b3ce307418232d9267094bd461fd2f20b3d1e25239e133312f38a0c4bce64be6f2b0de19c5f994f7131465f8949c60f012463993f46c6f39d290f709a18fb25f35318fb46dc220253627073fcc44bcde14b2f908889fd7e07b8999d0951c6532bb))
(br 97
(k 8 5 13 0x3547f8898dcc46ac04488a4c3d3d2fcd22fca4cac7243c34cacae43c5fa1444dbb1144c9c8286c911a4b3e1e21e699388090cee2030f10f67b55115f9c440488a24722e8d94388f2146d5290f111799fe87cac4bc65c15ee4151b7fcc4d29b04189893a7e5fc4cd211b34cf479c0652fd13f7e8d587880d1c5dc3c5363646cae5dbfc22b4365a36f731880d1d0f13fa1a3643e5ef743849e2a5d1278abdc25c7393a3c596027bcbc25e3646cae4d4456b3474f5eeff798a1a370125651e36ff1aa366370f065cac4fcbb1b1377994b4fe37777f8d5879c59f19)
(br 103
(k 8 5 11 0x8931c3cac8e252e63352968088f98e1f1921e3de224c5192222661f438daec8da0225743044d0e63054444de87197b8710a398c6c8d89e5394b51c65fecb0876588710f1b4c8f746c8eb76221ec992fc32d321a51b2ba48cbe67190d22325f92d3214d0e444f7433894310114d98d0e332f020d4cce0bb538c85d21c296a6d9a1c6c2252f3dc44c6fb11246d1f355019e965415014f4829373dcae4e50c831ff4d05f1c88210c578e5225d2367fb56322324164eaf04da586941a8cfe23a531f6a5888d264f2b08dbeca1bdc7be049a46c539aaa19ecc622b5949c8748c64e2f3)
(k 7 5 12 0x89bfc6a690279a5fa7b0f6174dd05d34bcc44c474ae5d79853a77197f9ec899e612fa1c55137b879a9c9e9edfe8765b543f5fe04c4875b3dcbc99bfdf65347d87f89cc53f23225c4c60215e327b7dcbc4751110f019fbcc93a02e72364767a4c54628c8da25361139893c2b9ce32ff6591926f4314d8cc3c9e8734d9fa464263193db2c52bf49e4c5333f57eff14a4f417e631b7eb9d7699)))))))))
(br 68
(br 109
(br 101
(br 140
(br 106
(k 7 5 10 0x24e1fca687fafa2e7ea715f9792f4cc2412f5f33897458c718e4bcbc53549978ff2784bcc4cc99a2c99d3c57d4e0b753d7d1629c91b1dcb273f8a325c5192e14da4c9d4e8b9789e89e8aa5c5d67a25f13aaa9c4b89da5c43a9eaa22c54cbe265173d2ae044d47b226a79ecc67efb)
(br 51
(k 7 5 12 0x28cb70b6235238988d28df75f12224253c4d621dd1a28c24946a740abc22d4e23a752352ecf0f399840a9d5f371375392299c7c799111dd464b84695f51c7c9e90951b3c9230c28d9e31a051611a1bd364c5471f15344546cf3abdc44cf608d88d7c424f74d0eaafbdc22d0233cf633d1afb53827a1ccf0cf42503531ee44d0f1d1eec310e578fb67a352f3f)
(k 8 5 10 0x2355e49e228ea9cab057d367e29caf97c2429d634588ea05395784da2c2ae4eaf7e92308145cbc116a740c9e12f3097a8c9d9fdca05f97c9c3fa8c98a651614d3dcbc5189128cfe1247f1ed4f275781645eaf266538873f87f5797c989d425e635388995489cc5328b9fbec5794e45509253315189ea454727b292482dabc468f61ede6a715e9b0858a81fa0caf849354549eca662a33a867d55151869112fa68a361829c3d98e5f4d40c242b946678a74087b4ccc516f7)))
(br 152
(k 8 5 12 0x9728c5387329cff3f1cb052664d8674cebe4e64e0a38fc9c9fd0c2873f5394d21c20b54ff358d94d49cb2cd647090a31d48d1444fd0f4338897ca4268a79f905aa4d52f2671f1356a953a189acf69b27848991334382bdc4ec9dc867e25250e6efd57bec0d572c9cfe287619f8b71327f1324d07b5b90d5e2dd434544ca3f27828539567107b3fc153d07b538751dd56d527e4b8c64acfe9912f3188b388af0715397c8b264ff4311649cfe579292645043a41a98ab9f89936857aac93a9e92b78482bea725e4e7f16e236c21ac3aa9cde938812a62047b90957a19668eaf1562dd1621cfe9e8909454128f3bb0cfdfb13)
(br 110
(k 7 5 11 0x13549c97a8c0e2ab51c7d3723e1369db556218c9b23ea343d0c9395e0876aa9c559c42c64e7f9fbec4c94653cfe4cd6e11f45ccc246873f132538af5589fe54919b89b12f3f95c9de71114614e21d4681a192712f26cc651d0e57091564a457e821ee9b093f93d368a0aac974089ea9afb908459fcab04a4b2993fabe864841fdab292524fd570910912f949655da1a656f13)
(k 8 5 13 0x4a44fde7110f3af894bdd9f0527e25d3f9393527ea0c9def09055d0e7e253434fdee24f290599ece7b48850b3b4a64d36d1ef4582893cfc50d4e59b9e131f13f4bd4e25e7b2bca2a667fa19335b8c71232109779ccdfafb0993f96e25dfa07f84a647ea5e661fc5261225c73a2c429ca526135f3fd3429cff239384ba2c4bd242469a2648b3f94388bec25c4bcbe4e22cab5bc24a98a9c854988bf67e2c4429327f222446928d07da4642b724e0f73f90bf4a68fe1ec34a5dfa5b8889fa814699c3b83dc856e29a7b084cfe227f0defd0feb120a40ad28d538468fe7b2123ee7e8b4c86f55d0d5f13))))
(br 91
(br 87
(k 6 5 9 0xfb0ee13add289318b9cc23e45879438b90f1d68bc36b6297171318b914be19dbaa30fe51c44686dd4585908a82944e6f3)
(br 143
(k 8 5 11 0xee9d13f99c441b61249d3a7310f20b3f528f3272734e9fc739158791908e738df09548424a2712124e64e6f4e84bcaae7212329a5328b266286638d84166f1b119376a62744e952530549c4a6ab99c3ce652ca5cfc8d91b1533f8884ed060af304e952dda982657e551baaec44aac6e670f4584e8cf5f20ca5c5c5b63618c4451b34d84ce1bb1b54c3d46cf13f8993f4195326c07e9d98c4c468dd5486f4ec6ce61271dd3add0412367789894c6d4f313f931045a4b9d464a49aa529d2664ea3651529a99114a6ba46c9d9aa8c9f833aa54a1356ec6d471923621c439cc339fc1150eab9fcf61ed5)
(br 115
(k 6 5 12 0x25e29cfe3593f146a784c6c4e93b4bc21251a69c51b61c34878fe22c97a3693a74ce1163fc9d7e0fe1fc49d4725f33a6c2516a9097c9d169929e7a46cb1c144bd4e4cc266313)
(br 136
(k 8 5 12 0x1e61ce272724e9d8a98e327868a789bac3751951ab629319a9c3c7d9325392f048ca5f70f9e94930c918c8eb21e53b74ab632264c8d58b889cbc7db3ec613b8cb3c89cbdd61523b987192664ccbf75c344365e2a57f13938914a49792f7ea0c99a7626e3a9bb74aea3a48c661e8b1bb0904ccddba57425ecf54a46321463182ad47558eb3e1b1b1e62bf2f84834a2d2fa490929dba29c89c7454a44328ab8e821d0658e6ea948c3e333f)
(br 66
(k 8 5 12 0x12111b43e43132264542958645c85f6dd1d60a952c3e9a1222949bb1c3d862948997f5351c998de4ccaec34584842a6436d5287f48c3e361326b1862a4a54cea68b15248a2a7f3f67f190d2122c34d831a6c1ad4acf0ae5186752a26c34588799ca314a51b3e370d186212eb105b4853cbe133f18721898b8a2a4fd1390c3d096e8a724f0914e28cf71b0dd4d89b84afe1b5714e26e1a26d0575831b0c8ca961e14e33e2eeb1fa52c3ec6434f30eb34a0a4be1b1722a2fe4e2fc5fc9cd6fb1334365e30d7f1315252913829131ac4cd4a9c95c6f61c3d162da7584be66a587c64b6a1e29e7b139f90f3ad1729c61a6c2c4719998c43ceb58875871519a4a1ac4c629e7f1928253c4e1349)
(k 8 5 13 0x3ae2f1913fa493b130a522f218cb3c4e8cf2fc89cbc3f97f274591522e1fcb1d2632d551bec44d1645c67a2cf33885f9318b9e68b8c8c31469d038cce5e3ae4e1c467cbe2e8b9c845946cf8dc3467a264bc4eb55ba22c678cf4185b586670c65b6aa8b6eab70d9c8a09c42676d86ce4fda488b0bf3f80b49e991aaa5459ac14add4fe720fea55f9aac31464854a485231b8cc3c3acd221f19528c343c7f518bf0dd998a32fe4efb1061fd471722a146dd2467a28c93d343488352ce61a8cc3c5582aebad587c4d1628d0d14611651a961add094b761f134e93106ac3e3230e1b6d121528cf86b742535d87c4e360eb2270f8c86ec9d2f22ecf1070f45a9430e5e8788b9fd0f458a1a631743e12a322e84a1a1aafb6e8870fd34a2c349d6d589a769277))))))
(br 126
(k 8 5 14 0x4fc54a230f22225d3f879110ef0f2aafc26e5e18e810c7aeca58134897a15220c794d6c18f29ad867419541ee529187bec2bd3215e9934c4c52845a94d214a8b3b853a049ee045751643e7f1d888a528f3722e4fe5e26cce8307f4bd16f39d8fb0ce7324e2521ee4ea5a487da427b53bcd5e2944a54a771499387b45854c767f110f69089b95d1fc90d1e267b4cabd7e25c52a2c409320b6833388122e3cc16cae8340a2c90c6d4625c99166673bcec9791d246760919dc9c28e1e292f39394999e1d1653c53a46360f737166a707b48d867f112da54d471473b0695196d52d24be1f67b236b3236a31163d87b37d0d4e5b459891a19ee6eaf67c647388327b212bc9f9375789d2bd7f157d8a315653d473b8d843a74584f64847f4cabe2731)
(br 136
(br 140
(k 8 5 13 0xb1bac89a5e7b93b4a53633d473319e58e1b270ea99a722ba759e93d94d3c638af758a314f53b3e3629c8dbac53b3e4f55099cad2e1ed13538aaa5ca77bcfc2667e14e9dc9c7292b4b8409ed4f3faa9132ba2a6673d8671edbb0f0da60d2e33d4f3f9e83dcfc8983db761e44c878a7a9b542c6c7539ee7f3d127679130e28991733d4e7b9fd54ab812ba728f7a7a2614f27aa854e7aaaa5c54a147b14e54bde7f1d054ac4ce2a59e2a454aac8693d54b0d0a33c72a6cf691)
(k 8 5 11 0x13725f5719e22e2651c244c8876a9091e7375f85fc24246fba2b544ae12a3548671330946d7c9487b2f8aebac4d9ec3ad8f7f13f97bed0613f7b8f3958afa573f7db1d4e4fca910ac389d0c4c9375f833d14a094e634691d29c3ad7eb115e67aac245ee3f9494db0c39e723ad69a2a644e44ded3454c875b1d4e1233ad8e754d9ec3dd4931a3e1fd86a393c347988725284a658e1e64de523ce8225cc3a6a04a694d79c84186919c861a469b0d25e25de60afa8e1f2b84d264e31c67d8c4c8ab48cfc94845b3cfeaf13229c3fabd9ef31558f97e1567109ba4aab2b8b88189c2686dd))
(br 106
(br 140
(k 8 5 13 0x9730c4b946771169f94a52c25ca3c08e522d4b273bbec1fe4e2968a90a1867113c52c56923cd067f6384f214c08694b88722a7f52d25135f88b17e991354550655692970ca859f8bf2cc2cd061fc63a2eaa3035572a945b6525b5619f83fc6e9e58441e0446e7f6daaa5c43a8c5286329537598a54f4b15494d13438adb3f9aa144587f33883639de1f3b22e4d97e3a8438b099e76948814fd2927f354cafe1f1f)
(k 7 5 12 0x10f283151529ca27091451873f0eef78a8c31ee7784d249785f22ac77d939025d87919a828d0f353bca61f3b0778490953821d3b3524e49d33095fc7c94873c9cb69cea90eb43abe3fa4e1468749cee27ebf8f9cf2987cf427e7f8a88ab1e8627f159a88ad5d4b2262762b493b80fe9b9dd0c234be3f87f524eec37b87ba5ca32a649d7f1f07f4cb9c4e87f518a70ea21c5126a6c44caba0c9e3e739061331))
(br 121
(k 8 5 11 0x29c72af07b518fe25e1652f3393633092ae4fc858fc145d6722955e08133a8c75abe3e04133a8c1c51619e724d13b3f83aa8cc68513919c991fc9aaf9a91b2bc9daa699c7c45a3651845a36a39d9392925b57bae330d033c65f61328b86822e32fb132604a50a545cee330d42851ca546c34a3a4e11b738b89da5e1167f7da96923ec3ecf63ed028b53c655ec709d86a268c9053891309b999030d27f053390544c31e1a26ec72f20b3f12e2fc250a1364ebae3e3753523e869ba9b03fa668e3ec9b51e5e8f90989c655ebf)
(br 81
(k 8 5 12 0xaf27611d38a2c8cabe3f0d0338d26323b198fc242ca26883458b357c661221420d4b1d86c5c2af094293b45c8d5784d4f6aba16564d56126a2963a49e7aeb8f93b08b9d9a4599022067622c8154cf6af8cc3c52535428ce8b8632a4af0a5c663e57c5c4d66253d4b2be32eb84919212851522be6a2be336187cbc1fe7a18c7f8696d0a514a7f42c3676133351ba2af092951b0d276848dd87c655e4650d0b2a52a58c9356e8a9ac275c641cd0aa9b6c3e3f1b027667938678cbec435cf1b3f833c34989ef0921a7d8249dc857bd24dd15b3391507134d25ee5f97915123389239c99c45a4e2331b54a144e5492727f38b9e1ec3)
(k 7 5 11 0x4ce1ea1c642fa2c48810e268b9eaa4464f724e8c8b4c644c4adcf0d28a5c848ab318a712e53d5e56153096e8a714e4e54b2786b3c3491f2429c9a45596657cc49a528af15e99966758b352c661e2bc949c48cb76122333b2464dcdd39abc38863375364193328b1f2be2e4ac7babe1e263652be12c711647d36136dd11f84d0cc6434276131f4185793d4c61218c45b9e1b272571989afe5e99))))))))
(br 101
(br 99
(k 8 5 13 0x8fd0dfe79826315a1bfd36f71f6465e62028cbce5e5241b4ea20d119dbdc1318abde86ff4da1c406c64bc93abde6465fe06f84d0c83a32f3109a184ed069b7f87f465e64f7b89fc8c728eb9fcec1ee7e0ff3f465e63ed197bc444be3e3ec3fbce7e72c0490a7e3543dc65eeff13fa192b7992b232f37b899d9e5f0943a64318fb395aa4fc4067eff12b9f8466673f7d88d4fd09405ff3d4391927f01035c9d5e10e7b9fbec9fbfe424cc8e91d90cc4454de26b53213338fb55eeab20e29d1d03fcfc57ce5f7438887f9fd27848fb1fe0635388f4cc8c7f83da9c47a6647432f9fc485324844c8573fabc84a9de655c9e0221c1fd1e99149579492134d3dd4747bcc95bfc50d5e425fe41c83c9e7eab01d6993dc8c90906f3578af3fcd555cee32b1)
(br 114
(br 140
(k 7 5 10 0x4b857c8ca5a1d325512e55a4426421d333d97c2415f234c8af358970633ba8d863544b95f131332113131a8d564fc3387f12f3f9dcd50efb13f4389ecbe12166991234be12a36788d5589d04d34a22a33385992f3d13f55c4c3b91b898ab07f9ea5e7e876ac1c519534fe3a1fc4bcfdf64fe2228c99c459e1361fd46c313337b3e86f7)
(br 128
(k 7 5 12 0x25e6a87286194948fe871d66aa327e50e4e99823567432633351c7c93bec08751a6e969f92f99839d4619e46a8e961cea399cd451a6e4622e361fc67cbc9cc164f071aa52c4ba1e5222c4bd86a309a8d084a8d864ec9d93c46e76a36a851c8d327fa1853b544bb0c31aac94825e5f3d84a664f13)
(k 8 5 12 0x4d0619ff0b431aaa5c9c25c6f2761474313a91af9fd86063a6c9d56f726a24f5594851cbc8da4e26cd34d10e34cd48222cc324628d867f15622c7b29cab6ac9e270929a28c4d9a49a25ed5c8c1c9c884db4739266a535399389728c5990751a46cf04bc9e267bb0cce0aba68c3b0c4c51bde87052924a48999ea711394a669620ecf8f8a720eab1868994e44d4355d3425f818989fb9e86998490923e2645588b4cc4e1327318a3212cf0c351a0ed50e67d9073ec7a0e64f939136a8e71cea3a1a64fe47c871566191f73c146ac1d373d)))
(br 89
(br 140
(k 7 5 11 0x1862ad1b5d13f5544fd0e9194dd4678873ddfe15655426933d1137986f0f6af1ee51bfd321531a6275f3fc97618991ff212027f932a32664ce0e5189ba36ffa1bdd9e8b1322344b91483a67011fe338ff8da1c4bd267a47cfd3fe4201f9fcab25d033f22b212662ac61a5e7e57d262644c90c6c408d280b3c3b9218dbfd473b)
(br 128
(k 7 5 12 0x4390539ab883a8e96999394cd639dc8c4ca0b1f2aa50e5241d0957c4e51aaf918a708d739314a5fa33c87baa8c2ad29a19fb13073d0e97058fd248f91f799fe1fd1f3cc8fb9e862767b2624393b99b9dfb212468d81ed16e712950dcf49908559324f1e67f12e3d827a5d56fd0ee3f8d68d898971d64b89746c93671321cf214bced0f3f)
(k 8 5 13 0x20b3b0d55387fcad4641cff08783b566a7f15e7b90595889c741fd2b79c467e3dc88c4c8ea2246cf782cae863fc94c1c57894c1cff8dcee6a8d08d882a0626a711a46c8fb9d0e47d56972a89dc6c11636ab15e7b48bf44fe0e3547bcde2652ceb8286f1867f0a389c141fc26517139fbfc6788acfd5d7fbde8639c75c144c833b3d462474b82857c551b11b4b95e3ad473b4688d8cf3b08751b3c67a1443b54ff0724248e129f87f2528aa8e36ff0ff33e5630c50e52ff8d8204a19ece2cf19e3fb0d16f79a84bcfc46d4641dce46c40a744690ea37fb544fdfe52d33838a323b21297078db3c4089fbfe7a2771b25239e433f4baadfb31)))
(k 8 5 13 0x1ff391ce0c6699ebf447cf34b9013fd054d9bc49cc67e87ea749e7b12e101bda5c98831bec7ebcc9ea7222114697f86940480a373173a8d022bca5a630513cf6cf13713a4551d79857c466e50d3397bec79bfc9e56c7fcc60a4049fc44465e619dfa14cf69d27a7984067e39ca28f3189ea789adc2326711333901359fc7b1a84047fc4cce2fa047f9ba69144e22326924e4c5ee714b93128698bdd3644cf726aff06796dee232899199599dfe6951b0c899ce44c51b9cd28e8b71277d9357f93ce61131994c829137f9ce625147dc742de7e8ec4c13f9a955f71912f1edf689cc6864c4cf19e4fe8af326213d9e28a4f79898a8dfe5711b6793f8989e93d27cfde619ea37fc742b61e7270ca3c9e7b27e51a6689b9e0299))))
(br 81
(br 139
(br 152
(k 7 5 11 0x82ce49b2421ff211095fcad662fc7fb54474d545ade27330959ce6aa2c07ba4b54b75fc26261926aa14d92bdf727093cbc2162b074159225e8c96f09041c265e426728167bac1fcff214af166d921ae7648e74046cbec73935678a75b9065e1b2fb3fc7fb3e431b)
(br 134
(k 7 5 9 0x1069b28a83adc2cd364cca2cbd6f4d1e69791b8ea643f8ee0c71f4591d8d92f1f63ce466922e9271296b68d9a28e75b60e52c8ec6c53cad67391f647533798fb3cd134c889a134d2261a5133ba756ebf21e4cd119194509928f09388b99cf630e7849c503397589dadd095348490129d6f390e7849558ecd636cf)
(k 8 5 12 0x1d70907f898fba3a2c9d94a16f09102af79840a4f3b1aa2bd4b497d93b2bd630af424f72713b5b8f62dc459ee4e7f2125bcce26bf09d424a7878ab16626816d4ab3b6d2cff9189c91187a2c20673090839793b7e8d945a75d6cf09dc3c2355e8494f4b1522725b469aaab6789d040d547ed2e3a354b3a2b2445a964bdce1ca49d025b16e4a64e59a2daa1aa94d2c7e8ff273dafe262cc8b116514bf40c7c32566514bf40abde643d2317ea505fa94f74910f26b49ada142054a4747ea0592af7d867ce51d08b286b367abe3701)))
(br 114
(k 8 5 14 0x25689c644d88fa6e62ff0f63f952e710123e9b7f9ced521a4e431c65f64654d2868cb5626287491296ac661e11997d2c1fcd24653397c4c4147b97bdc80919a587f23258cbe265b4b14d5ef3b3b92f48d052664d452cef438dbfc9192f152718dc3487a46253239cc044267a21f4d14b7fcc68617e7faa499d0e5f137384ee1e89c6622c301a6620f64d11a69a4c1c34c3e3e43e22202e721e84c458644473cd498cac9990f3586b264879acec11b398094354c9da8669286e714aa91060d33b35a360e87d2c8791195b0c41ce688aae4641c253319a884cf55206717e32690678c8a3c64b6a51661a4f62a5164d8393b4d56187c7c4254e14f3d8688b41d4398b9c8cc4636cf)
(br 89
(br 103
(k 8 5 13 0x2af293fc16dfa56eaf1f1ce426624c4a9248a9878e714a549250f101425524c473c049a8af46c1ece5ba581cf494350f33a74a91aa739324654a43d5e6b15e1cf3510152aa4ce5b9dc8c4686d54882bdd092134708d83cc69223442c3c2fd0583cc48f9b21b2bf9cc647ba1e98d6c2124d26b1f839092230f8cd24e248c84d2cff0ce466ab0f53caca3846aa61a988692a44526a7b891bfe433124245869486760d31f0a590cee1f0d389094c50d0b68b2a69a9533f463b0c3d4e47c2dbfd0f27a9dc36031b)
(k 8 5 14 0x2768798c6cf711641c8b46e76f30fe94a2622745226869a5e620e8093b46c8d1373abc7e9ce26cfd1ec7eb9d161d6871ec3db9c69101738fc3da2ca3abc41a631b9dc7c7e816d16a74ee56ff11334a360d29b3dd1b1132270526b0d3490d44e3a7b9187ec4d017f819d39869a489a1b1d73c3c4ec3ba951395929054c354b1f153137391d1244763f291678ccac8695220444cd29d0fe22669a3abe333b084c46562bcfd1263e41490c6480a6a8cca6769909d9d8498fb55e6bf))
(br 84
(br 149
(k 7 5 11 0x42bdc8e91f8cbfc46cfe20e41e1f0927b574ecbe4f445cec8392f41e13493b90710d839ff6305f4f5fe4360e8b1f64f5fe3fc52dff6d2fc6db22fd0f2270d2b71d42622c310929415d2ce214b1b3fc75c25aa236f311b7fd2cb60a58dc3d1d13ba094f0d27a3748f55c250a464a5c6d0712140c35b24349e8f327b1b53c74bdc2622cf)
(br 134
(k 8 5 11 0x4bce71e67d8899d5163ae12b70d9999073cd1b9a85f43d5b14b079d884bcc84a272f25e6ca771b12f9d90712fa5b9e121fcd94ee367725e40a2e2a48d1122297a0e0bf3b0fee787a2c8390a25f4b73c248992f43d0a4bc87a16764ce22f714b44e1e4265e29e7f21e43cbf6d9d85f0be89a96231ba0b0c7983593e763cc91aaceb848a0cec9dbcdee43c0be8587ceceb3cd161ce731b26b2228083ab9c28c754e23a53c443a90f3890953b9cb693d84c7e826311f4f68207173a3f418791139c5f53a2e36cf)
(k 7 5 12 0x8f8d59488505b1c48b79c7e03451e67d8f31023ad5440c64798d922b747d8fb2dcf5163ec618856acf4619e7197b8a78dc7441d866a887a46eb16e8cbcc27a7583b0c2373d30cea1630131d5d0a0cf3a891bad0b0173c247d9e6232f37b8f3222fb06e8b4c67da2d6e08b80816d02a58cbcc07140c650152a3b1b6788ed6c8791d8d840afe231313b14d40c4d4952c6422d1b0ff97916e738c058721)))
(br 134
(br 69
(k 8 5 12 0x46c4160e41ebec30eb6791146c33a370761c647590717f2f7d9072bd2f33cb6c7e36133a393388a5ebf89adc25ed95b8af7988f44dce106f31199ca36939278296eeb67a9c4ec80bec4ca0b135b838aac8d91d46d1506734d3626b7648adaa71f11952cec8f8b79d84d18c269c672eb678710e36122b1311e2f8719c85f5f86924e348e251a4a158626b4d1c50109b19f3515b5b91d9a8ee67388cf53c6c0ce719cbac9d93da695d9792f93c4dcf0f)
(k 8 5 12 0x91cd5ce5047399cab679c439d860d6e7053c6dcf0967a343f8fb3891339cab93879a127f5f81c63e11b3b8cbcca9822ce51a39c73c24e2eb6793c79888c4cf623ecf758c37d9573ac3ce268dba89ab0c7d861c9e27110f607f89a3676f37b93922647e72e78492753c8f1cf0f23e39d0f47d4e1b28f47e4ec91ee4e5ce425313a8e787b3e366307b324e22fe224e467c3c53c4419e3d9c9d689cecd229cbf20e41dba44626c30eb8f9ba23d4ecf6ccac80a262231373833a02fb11387901559cf27648631ee8d8fe3f20e2231b7b8f75fc641cf092fc8dc54c6454fe26295c6c73c24e72761897828d3428a65925595729b0f3dc4cab92f22a4761f3b4e90157bec4ebac7dc6d6e77))
(k 8 5 11 0x3ee1e1fefd28e50ccab7899a42de1e3f4a191b87ade275b22a1cea78d80cf1b7fade273111d7e94747c8dc3d6e1ee5e226af39c8d92f16f13a1a1663010d97f8e7898dd1fe6328e6c92ca59b28c8a4bf6626904298e621ff318988580bed6ebf07edb63e43dba2dc14f1f73bf66252c9dc3c87d0e322a71f16552c3e023641a5071f0d916ebf2b1b29591146e3f6125651042d4c2b95f4b41c05e6cf1fe223498781365742c3dba22af7256ff9881c44d95bfc17ec24ec7bd0d0b0f8c89990f9cb9e022770f11e4f5fef3266a5a1e43e331b1ee879b243d6f4324e5fc4626c3))))))
(br 89
(br 141
(k 8 5 11 0x2451d1e64761e0e3619dc34115670d59da1e0e48def3110a44e3a21e023546ca1c7fbde634310e21c15f1390944453d8af80bf41fce28889aa02718290121a6ccd43b8fe0ff0f263416c91943e22f70853f88516cde13b3fb54378fe0dea99ea16861230f27aff8cc4c823cc899b21374dbce767f1366c91988c3d0ec321e4348cc3ce210af380842aa67a1ff3d24652c9eb555221a71405330f1b23654a7f21a2961e2771fa587b8099d0e2ac3f4ce43a9c53c345790b01828a908b54c3486cc4878a91530d4c49b371350d3192ab316c919889c5eecf)
(br 121
(k 8 5 13 0x7e93c435867f04c95d2b21a0af1f8093e421faa582b3c1052ac0445cf66a245fa19c876187ecac10f1f9aced7e9708b8c833afe0e48467132bf8686b0d66722d0a1326727e86c849f88cd1d32bf88b1c43845c4c8fc05922324d9a447d3a21e7f1d23e8e8436771934a657eeb0a73f8a1c451a2fd362bf1f23e4911d88a3e8b869292973707b42cac6792b4457f671fe3fd864459e8b8cbdc25c47e0a9b12e8164844e7719242277135fc754a1fa1a632a54287bc344d90517f1d234df01117134c93523e898cf8cd0c7e99f0520e868fd1fa82ced0631c67c7c4dc16028993c3f47e9248fa333b8093b3f6263f421a908d6771952afcf6af)
(br 126
(k 6 5 12 0x3da4490819e773d3fd0ec707f3d822d8e717f898a65cebf17e4ee3227e39e525245292254cfe760cf3b9ea1c4c532bf8fa2eeb2420f6919e91f088a65160f69957c5d7f13)
(br 106
(k 7 5 11 0x14b4a41871918d0a25cd30f099c8e0e0e72ac8e1f011d6808eb838cf0ef3b4061e088cad2e75c1cff13f889d64446787b73a22a795c3e7a8702bc6421d364653d45cce0e20222c1fcf6a525e333b87899bfc132c7c8c1c87a233d022cf73b27667d5c534859da233787c6656bf0c31ae7617f191533d0995fcfd16235d64a44fd1a54cf49e9331163d8e55290ac39dc661f13)
(br 136
(k 7 5 10 0x13b529074591d44dee851ee3dd9e4ec995fd7c1bc51558a911a99af8758c383a0c10987cacf6a7045cfd8713a1cf433867879d60ce7b4394e4fc55c529ee760679ba96570f0a533bad7e52455a1455c8dee0c345a761873d99afe2719)
(k 8 5 13 0xa917e2fd36c310e7b905528739564147f3de470f0fe6395f3b4d9ec6390a31c829ee8ba3452952850639ef4346a66462ac4151a9975a0c0918787f43cf430e1f059188d2ace70ef234c89ab9c3d9ce1ee0b2342c044ac98baec63ae7e14a73a330f67861cfc137292529107ba4a96462832b48c91a5630d366786c3c45ea6eb829352a66c8c75299e73a0b6d28252535455ceeb08b33c94cfc33c851ccce32c35f86c929a4c641b30d67cac4159e292cf8cc8dee710fe73883428f702d9fe77193d827e8b3dcf7194c8991ee4ca35920f75f9332771987d24416864ed318ccfc525ee43d3f8c9ec8c81ae1e6f54a158713))))))
(br 97
(br 69
(br 136
(k 7 5 11 0x374b70d51ab078ccbc978908e25187a6c2f9064fe7a798912333d87aa446c4bc9e1b052324d84ae4e6f549190e534a6c40aa61ebf152215278689152442a0c50eaa391e71d8cbdc242dd93849cad8cccf0d5ba326a88f1babf4652e46420c9ca1cfd561fc93a7e6b084d350a424424a3415bafd5313)
(br 137
(k 7 5 11 0x851eed928e9dc6450ca19c5b21ad0af30e7214723641c9c53ab7192428d9109289b23ccd2710e79089213b39c8267a68878d66742a956f0d2522947b90f8ccedaae5232504e7849e61d46f25e4264e1d67f490fe1c61e5f89ed3642e7242a0b656e2766b6a88aa8222abf03f41a69092ac534df3b8d9e70d20e10c49d0737aac8250d0f49c41cdeaba0cf50aa9)
(k 8 5 14 0x9eb649792f6caa44fd155d527869194dd2790854d367b3b16e27aa942b542a454c250a6cbcc23d361d48186886a148cb655223d011aa42aa67b070e7809ca49c3f99c938cf33d6c388cc5b66a27b3b5bc3c26c822f8e25248da6d2733c1c2373d9dbce1b05121152e79994d2a4a693a4f47554b644f6da348631199faa4d913a69b0cecd587851e771916e9d0d61bc7599a6c37919424e205b4ee4e6f42aa60ebf18e35507988a524e215530709baa50af3868a09534653f428a907b93c3677070711fd361bc9b06f549ad0af3a4919504a5a42f30cf2631b86c1db2f7)))
(br 99
(k 8 5 11 0x2328722af711e14d2aa3d627bc1c3dce225de621c26def151ef0712f0f6a8873dc478468678ccfd627bc1cef3b12e21e7b1158791e752c4ce0f386aa4999e71922a83a6dee850909351e29e54a1cce0873fd0c2a563199f92b4ec4cd3b8ccf45584b91f4da4ac60e11e23ccf194844fe873d7988524299d0c2429b93b742ae661ba48d8e7609b339533b978a91573343899cfca911e3d8879599d63198789dcbc42cf41fd374309143d56043cceef0f4dc65ef11)
(br 84
(k 8 5 11 0x10d2568cb64439ee7714d1c502f310e364878d843c6ce64fc73ccc9f94b1b13b46e1b4d27e713fadc1fe26439131f71924e46e0e21def3b9eb543a820f3f5f93f7ba969a0b73b2ad621ac35c3c318e72f09b1ce1e2ac9b1ddef0704dcedeef3276276379fcab898ab1573b58c6e1a2266f07f898637dadc2fcea9b9ea14256814391b122bbbdd0a039a450f1b5b94516e9129b2b938aa8ab52a3a1fd1d16cfc4ddee21e363dd134a67e16f3f58a4446de68995d2c61f2b8c86f26c232434386795b543ee1e27e878dade7b11)
(k 8 5 11 0x21c234cf3ed2ef30b63dafc21c95a5e0ed92b66c84d61e7183b9c4fc58cad2e3dc7da5d7e2c44b9ce4f1107346a021f68f0d6b71ce7d8fb4056e39cfb1ce0fadccf1b20e1ec8dc6622f7528512ac55c148f0fe44484c6d1eb111395afd2e7723a49e261621c673278694d49c4da1e6250d0f0a3afd2e12f8187c644b9ee2ae2625c4bc0455c4e76776a89b2931320a55855bdd624d9ec25c2192e4dafe1e2ac9b7bc6622e5))))
(br 121
(br 99
(k 7 5 11 0x3dceb41a649713235a2c4b95611e6b338a54590713254c34558aba4c65ee851334783ad4e814ccce103395f9ee19cf71061bd56a90d64594999c661a4640f7639187b95a9c7e9163ec8b41a648c90e4fc91a9e86ab9ec44a19350554ca060e264399ee8d86851cb13da6411d7d9170b74b939ed627f1434beb64bc90a657efd808588bf2d8a3890d1cbf499d9ec8322c1cd627baae32af)
(k 8 5 12 0x5507b9cafcab06753875a0c7b5f9a43dc7bafe331103db3d1a1d64f12f3d906bf8cabc8d8d95589911b0d57852cf644d4b3fabd7f1712f6789dcfcb754ccf0eb3dd064da141d6839f89b7b9338cc457ea907ea4407b57a444b867539a5fa14e690d33f5bc4c21439899978553dabe7e214af8bc041c53606f4d8d44bd1b4dcecd216f3f45d5f0d64827bfc29d6e26efb1adfb110fb5b88ea9493a9e8625cd6dd12e25d493fe3e1eeff6c857bf687190b620a4b93c6b4291d23b4347c428f62647b29cbc3d90b0557c046c840a5c95a96a70b67d92e532026c92e6b909117baa409aa92de66134b79f91b4f439a5cd61419fc7caf15eb782854cec54c44af7bc359e8b))
(br 85
(br 99
(k 8 5 10 0x1531ec4c67efd0b19fb5450c7bc1d073b1624590f41dee8503da45627b820cd650e2f217eabc21c7e8fd3dc84489199dac67e2449fbdca6a921ed4f3d87890c5c465634357c448b8a19192abf4869117e8754fdab3d8f9092764286f57c1c3d88cc7d2753927426931158bac47e023ed098c81ba758fc250f7b8713547b90a2355e215014649ab1839430a7a18a787c848387b86a124648509a2a9ed4eb11528cbde2323)
(k 8 5 12 0x1650a4ce233f1d623620eeb9fa1e7a49d3326645a3d1f2128881cc9e859991d21e3f3f89aa498880bec42c4d6e0a1abd231311d89c05fa2642d9c48291d23afd356268b23a3fd0524ed545cc62e1c44c4e28b0af47c5c8e91347c9c3b8af8bc1c1ee26202fb15e1ecafa6c4d16b786b24236fb5484295e2867b476224642055f177ebec23a9707b40abdf62147da3225d532323a4c5f62de5254dfa1c5ce738d9ae420e70d21a22f4357c041c60e394ae1dc8f46c8c27219c6c5164f1186bae0a18cdd21a7149c91c1d1114d1c5b2428718392347622a9212475119e883c8d1172b55eecf))
(br 117
(br 99
(k 7 5 10 0x26ca5222b10af4188f15e83588a742457a0e466f083978a4bf44263e4dd06995f89ba649acbc444a9a23192fc5c47841a355f3b589ec95a0227f3b0a48754dcbe3f096a89dc7d3f09b07545d36838fd8dfa45d3b4344fdfa7d92f45d3f8c89dc661a8321252a3225e6d4db74549099788491ea95896321a7b52d262287)
(k 8 5 12 0x3da0ca7073a6ce220ec627438b3e322945293c2794f110af5bb262633e0a8b01dd32838c85264f117387326e4dd324ea2d6e14abf11733097438a528252a3cb782c6c3d88f5f9452fe4e21d6f1167c348c93d4bd178d884c6423d0a38c4c4f622879f90f223170dd89a7a3b9ad1621e9da3c4251e52b9c9988513331c467e4ece749c9dc348e91d049219562611d42914e67504765f0f6c913738718898d16b75f8d52dc4ba7a4fc3ba1a2de7f3d43c6c4b89fccd0e5fc243641de02b7a9a7a23c38d0cfd1b21c622b710a479112223bc3d6e735fa2d9ea9))
(k 8 5 13 0x10e4459e33cd921e2c47b63c454e18ec90f64843f49e7b40b3d5e19c89abc88a3646cfea95b87b98cb10e26ab94478e52657e262990e531afc375ef233d9217f91745441a671921efd13b4850fb18354fea1cedef1143b1d3623ca744cc706ca3c4c6b72f4cafc6397e26cbf6cbfc3f49e1a49797c8bcc5010af40a1a3f643135f9ec2be3214f4388911262af03494d2f99a5dfa20c3498c8ca42990337e90aaf35883222293354665e4f106af7b842aa4811ec23e32445fa23b115498d7ecf0af8090f1bb3318d9e18c80cce6227a3884d9950b0f12f216026accc1fc850d2996795e83358692641a53b4908bcc49e0ccd6af08527b56262a44e9a438c444c9011314dd250a1c438cce22631118e8853193b4e8436666944533135fadd16fb)))))))))
(br 110
(br 84
(br 66
(k 8 5 16 0x8c9192bc3c93bad130637d845b6c84bad7f431377589592b6dc55ee31ca37f814645a059e1473b55cd72b27eeb0459ad1f41b6e1e1b73f256b4cec10f2bacd4495a7e26cd34909b6da5623ccf9dc75f620c87917479ae26d50837d88090c9588f5bc25d616e2657e831eea71329b6d8fb36c44e562570f6dc24f751cbc27d492568b843b5677157d843afc830519ad7f0906949c9f276875fa2dd61ac20deec722ecf55c1c22a86acc6d94d0722a11e1a115a5a2d4f2b67835cac434418ca3b33256671b605b9a4d618c35d73f09911d86a94d611d4c9ad36f75fbcc35921518a353921242435eeab08b86a8c52de66d92b1cc84a0546a707bc346ccae3a4369a404ff22a2ae1af7a08d527e7fc748ec049f9464761f099eacd9f1b)
(br 108
(k 7 5 10 0x47438add471310623e94a0c3892945d4d3e4ac95a2b4543e5e1c4870ba0d70f38a2d6eeb20e20ef7296a779890941475ef1b5591d2524f63b0f3cd6641c86a0e2ce321ee839ac8281043acc823dc8ca56ff8e9c546cf0e219e718e8fb25e7d9c54625e6d08e95444caa714789089dd0e267145c3d6e1a438a3c22e8147b3c408da4a4ba28b2f38a1e0ebb)
(br 143
(k 7 5 12 0x3fe32831669112e1ad9e13e2bafd468109f798ee0813fd9ef3599744f91b678117096dafd6e28c9fa2c5188121e76bf79875afc5589f5fc1c36d7eb7ba9c49789f8ff13f8c8db43e52698db3d660871063f8837b9a5e66b08379a12eb12f84b6c83a2d7e99043c25b610f208b687205462ac99087cf6568708dbfc4ee370f43b3d6620eeb21287b6c43db61b68751add06d5)
(br 59
(k 8 5 13 0x11983b54246f7438eb3ed6e246f70a225efb4ac1451f2343d860e4acf708775a470709f96c7ba7e878abedaa6d0f74257613348cba48e2e8f839074ac419230a32b92347cbe12eb3edaa8108b0d30d75834c862627ebb3fc176872aecf879ff2b21e28eaefb1464588f11e871464fd1e4fd6f0f5dc4daa3ac9b044d0e838781c6268f5baec7f887a89eea397845a0c4188355b1ccf11e2268f5b99e2c4f706d589ef2344c978d58794f4bdee102348e3139fa0d0ebb838a3086d04e223a710e26d5186f0d5388da874d8b721e714589ab5522204409132dce31d102e104d58a451ebb1ee3de4648d761fe8b27a9959b3e373b)
(k 7 5 11 0x1328710f358bb83a2c4f51611b3599e8708d9ad1967a2c46d0eff6a833a1c46cff45b3de6b31321f67fb5491c1cf31ab1b43a6c26daa2660e1d70712f253079f8898d6977bbcd7e10e22e330f0916ac1d762640d715879fe5fa2d6e83)))))
(br 76
(br 109
(br 136
(k 7 5 10 0x266e108359929389a41ec6941834acc2573f8c9c2715fc3cae8e127c424e18da1e7b59893c648c9a509659b422c8344c89a5e4e24e45ce4d246438c9c999338ca4ec748c341c596212975f89bd353d16691424f63ccc706b84afd3e81)
(k 8 5 13 0x1fd2f25e8165c4c38838d765e2dc8d8590d6716acd4d21355fb563e4d43f9665957c3c4bc14ad53bdc420c8b6aa362cc35a2c679231b3bcd44fe6a8d89fafdab1f091598979eeba2fc194f6b39aabe1f1925e2cc50e5ecba6897b2e522dc3b9fe8a47d2f9e92332c65cac2fe7ea2c7ee248cb306ac4d0e19e9ec64e159c7c26cf691b2cda46c70cbc59a32850a39787b4be26cb40c244bcce136f30fe9f16f2fa28b309b97afc5f90f48d37575789d33cb6a8e4e59f1912741841bcd7f530d2b10af35919232854d927245072f9d93524e8331c276663ac3fabde6232af97afe3e44c07b38bdd9e3dcff2b1f64ae272714795c7c3d90a275072f18e46d1f578733f842abc579367fa989b22644e4eaf24ecf15f1f3d81b4fe77588ec79849cd7599a91398945970d))
(br 89
(k 8 5 13 0x8fbfc4ec55e527108f9a66b198784093d30c6626d50eb869134f83da2e2f112563d87b9ec75a1e3e1c46720c9f93f41a5cf7348692ae339ee6b0f735a6d0a1172b9ed5ef311f7f8878778f9372b4384663eeb21e8bafe22c71464fe222bde6296f321a8c87b7fa8c519112528f92947d0ed595c3cf73891170b3c1b5ee4fd1f808a3256f7868a3256f70ff3bc047991f4adef0d1fe7b8a344491c251332d0ce210ef311651bfc7f8ff0d6879fc4c45867cacf633c99cd6c228f2b2274b7995d2124c6bb511288722c26f517f95c95a6a7ba1bde32cb10e146ff958f723a7b8f728cc6ff9a90d48c7baac4e8876a93d08334bdcaeff8c8f321e870a587a8c65bdc8784ac6ccd50f0fa592923a86b65ee711467bb859f1b)
(br 99
(k 7 5 10 0x23e67212d51354193623f2f1365743854e229f109318af445362131126b1f26a8741cbd7eeb040a0e7626c7f8888309a9c41fe46af94c1deefb1fe50ca1919479c4434e24d9338caac26e861438f9c506ff7b81c686ff25e48c817fc243fe3221a6141bdd0ecb)
(k 8 5 13 0xd910767883bad7f1f04dc1c51ca388c4c26d194293f88bcd7f2b19e15ef35fc5c438ab3cdee0fe21d6efb13a21e7e7bbcd0627c44516b711f24f1120e9b4f884a147722647676127a693efa8b5bbac41a2225d0a4754540bcd7e3dc1cd0e24f2b89a5c33d2f39a8c28dd6830f6318f78ca3c1fd6e0feb77d91b4391d21d4610ea311e28c7e517b83dc9c1fe620ff275887f2bc2ae033f8eade2628c1ee4f1315e4d8feb1918a30b7a9946fb16f1314631a4e5b84cce6b789c044d898c4d6e4254628c9b7b9465e7707147de609b8ebcca2475464ac1de6226e6526e4f8eade2623e8cbcc98c4c7b11f4fde61fe271d43a2d970d))))
(br 64
(br 101
(br 140
(k 7 5 12 0x47a270108514671b689fcaccf7b88f3dde611ef30f37b946cfb7853522b128c67bdc58a962a31d7bbccce4fc6375c3452de62035f1862742ea5d573f898d514345cfc1571b4ec4c18daaa37f871043a2c8aa30f6a8aadeeb310e3fd4e1ee9155b1c4b845a9c4355d99a5de653447546534ce630a397c25eedb)
(k 8 5 13 0x8490995a743edb2425b63fc6dc2656a311b678b1a69aa23d5629a7f90461ca54646d070a3256f786b64e33524648c4e92386a56cf0979f9fec325625e26db8491126e30ccf95c35b2187110c736ce391948a320e3d9861f70d6c9c4d59a87bc24b125222e12db109598e2426569d23a30cb36c8db84a8e867f22629d13348a70979795f29afb3f86ca267747b0c4282aa3c7bcadb228d1d84aac425461ed2b7bb3e1a20eab6391112e88ca4319415592e1fc8325e3f9c4338c6415181dd3aab0fe9789c25b727))
(br 108
(k 8 5 11 0x474a712e61bcc29c67a1c82a31e63dc3acf32c9ed3e2ac799565b18749478536368f082a317f1731c9c4786194aa320851aec8ba3e0e23c47b0de627c4fb0c8d93e53bcc46e8646e4ea3889fc25e762ee2e25c9f12e6588887a3643d0727d7ec342861a94758ab5d90d27d86554789f2428f2cc444f74f8f759b3de648488acc7990d97c7444d660f388d4486cbe3a4151c64598fb3cd2e4bc436424151859bcc89a4e2430f8e88cc85e683a5c86a8d8610c4351f1d166f32423d889c3479d563b115590708f8ca224ae423dc752ebcc83c5c445e651b0c83883b0e5675afd3e71)
(br 136
(br 140
(k 7 5 13 0x4fafc27c35a3e5e0f6a52264a6669f5f84bcec67ccc4ecd6c76181ee2e38a0c4be1a975d8711338ba3d570710e21ca561822d0653aee2e30ca707f6194abf59c3c5991e6784fcad7ef30bb12f1de3a5c429166659e93322c5f8feb34287114997a0cf70f17ef34b87b17ef34f8bb21493bcd4edb25e1770f9e845845d743397ea4bce6614f99d7433e774d8dc3467a6633e1eb3528b30bb87b6dc2a3)
(k 8 5 11 0x3ad062fd3e3acf35388b1554b271662cc5236c42a2d4e0f3939ed3ee10a30ca479ec9f23623e7e5b708db27ca511721859a5c3ba3cce1178399eaae11b64f94e4854a13e3d0973cdb755708d69211341d8570d74798bf89af20f41e96c18f274b899a4e8b4f9a7234d08b4f92727c31e0e95d8dc252d54e32919e8392b7084fb0c53aee5e30ceb20e93cac75a7d7e176ab0fe5fa7e26226e10cf50ce195acd4610ea727ca32821c2a39e88bd54e224e970eea3a4cac1fcbf4f8bf0fe4bcf6714bc4db709))
(br 66
(k 7 5 9 0x79d44827f384598f3539a4478f71471b559b61aaa35990712ea1acd863dc571073fa5c1fe1a0fecf0aee112f3998e56a35fc249d9fe759b68386b13f1312e25e1edb13f071334b89f06b529edeef31fe3ac574f92b79a8d7e2368f21223ca3359c443a36799fc47a0e41de74917e31e0e2cc389d44b87146cc6a511ea387ced8719)
(br 59
(k 8 5 11 0xdb1761134fa757e36c6dd44f724c64708c3869b70910f8c9864651f1b0ba15c2755615d87192384f175c2518c70a318f511468b98f4d8ccece20e22958e4fe2f19176998b1176998c79dc658622efb22f23708ff4947c1c13edb2567589d8dacca3047598c747841aec8987fd5d7eb34e8eb21ebb1feb3097c6d76db4b90f1b66351cee3241ceb12f75843b0c43bae0e1cc25ceac39395414727849094ae5e631763ddb67d9fe92d5)
(k 8 5 11 0x6db5441e32bb0a6c659e31e0e08763832aedb7196aa5c33d3a022c6d0ebb4b897c09137f91907145b3de6b3067a5c33d669d12f813fe320e28b29486a5e0e2744e9c220f338ca5de6bf22e1c57e13d8dc647109d0f6979dafde61d62fd669d1d697263090db19eb34e8eb4bd25aa27e36d664657ef310631a8c5f946464a3419745f8aebcd9e3cc79acc2baf38ca12bf519c44196649e1212ec72ae6dafc4f4db2f8cf28c7fa5e76b38cb54b71f))))))
(br 72
(br 140
(k 7 5 11 0x43c2ce1f3b0c3588af45a3c2ad8e2c4af4783dd56c718e4fa3cb22ac58aec58b0e1b0711607f8dacd0a0db5390159c7c4190159abd9ef30f3589536d8db30cb1ba82eceeb122e4ed378d8c393b6e9b1109e3dd4e3d8f7090bdcaf3dacc25e7b0ea977bb6d9e1fe7b8d6c75584b8979daccdb071349214da2d860ce3f21cf722653883558779db6d62cb)
(k 8 5 13 0x61b2c8f9766382961b5415e4ecee95cd5aa590ca30c7b4d867acc4db6ca1b0c27d36fb38849e86db44c459866dc3daa2c4a1a1c2ce56cf44c19e4397c1dce33b6d8cf45bed963ec22ce3110a7a187f58b2c45ac22cc4eb2ce2531ee578ca27ce226a6de7210c39393f7992b47c8893526ceeb127e22cfb93b0d970d09f15f0f07998d5f171aa979631f162599a93b2364f5e7010e1428db30dab0f088a761769bb7c5df633cdb44453b561e69908619dc2ace22bd1f07236f316222c77439b64bc58a5e7795a3ecb13e1966310f6d86b319c5869b1b6978db162ab65858c1c58c444be0ecb61c9e1b39156256cb618638958973db2c1ecab65c4db7411866dcf64e4f46dd0461c1dc230c83b86e22bc6db2c659310a6a5cef2f61c9e1b09))
(br 88
(k 6 5 8 0x2769b2327981e70d33ced36db0f73da7c1967f1b287208cb34823dd6bf4f832e726a9fc1361dcb27f6a9a5b69d)
(br 108
(k 8 5 13 0x31b0ca31318caac61a6c28c30e3a5194b1908db0e1e9b42acc4cd135b8bf10d6592179a9c8790f8690f21f2161a6c1fc3db0c10ec38690f90ade729d09b1371123261bcc2993726e41b0ca1c4e1eb790a951643cf311b87a6ccf1ee3cd869d11379911186f390a956622c7d9ec7587f21a9b42c1c9088393845a1586f31167f92179822e670775add3e690acc74ea25e9b5b897678b70861d5364161887c84a307ba1b1d51b3c8eaac25c9b438f343e42c34587992187890a370f4db0c4daad6612179e0c8397ef74f83dd1365d645b9a45f90d1e63ce27215b88685527b2cf6485868b23687889b2d5643d86b30fb8b8b78683ae7f190d32983a7d3a71)
(k 7 5 11 0x2427b08b798061c3e433b45a6d6f391b631c1966e899e6db5f9212263cd7e4e489afdb6834f88b1497d96edb3cd4e1199090f31e92464ca634da140c39a830e330f3ce428b348db8f82ed1b3b93f31cb324c45215286da5c20ec384a329f059672db1c8c3c29b422efb09734c3e720db97d64186b7cee1f4d8cc850a71)))))))
(br 128
(br 56
(br 101
(br 99
(k 7 5 11 0x1e6870f39092111979a1d2e8120a3a90d465092868c8d533c8522ab0be729232e84c60f230aaf3136ff1ca3cc49d51988989d66b232a9ee0a47c7994b13f2fc84e5424f7234396711622e6226a75544759e6332ac145d8849d48b7989b2b9745466a8f93f48dfe4345779a1e5e99)
(br 89
(k 7 5 10 0x1ff1b023546e786c8c829464d44ca8eab1f09921e7e8d87f10e09da0ccd573f8991310ea308b43a431b7f9dc52e7e47de625c4e9867f0994393b11a8ea5d573f8988dcfc91c4c9fa762457621c9d0f69945c844ca8dff191192333f4d5323acff08cced0e7fcfc3d9fe263ad1b8284d532871fcff232135a5cc494c26468db3d4707)
(k 8 5 13 0x46421d9e9119e3d9025908f39c7da1c4650e970ee3ee322ed0e7b9f87b1fc8de149b9888d8b78f88dbee876127eae887b69231967a6426467906874b9395754611a0f72f21df69908d8fbac27efb47d32cf1924c84f21c8db3d5db99949892747dd69b4593f49c21e7f6112e4c841a469943946eb1022dd322650e08b9acbd46fb25e12e7512e55a0612235921166f10c46a5f331ce7f4cc4cef0d1ce61873cfccf538cf1cf054a467c64b293f43a3689c252e4a41fd2e2733125f0991b0c1952984a3e26b094660ecf518cf19f3513319f2312f0712e87a0c2450e3e4bcaac6df61eca704f61a5e272948851b3c4bcfc0519de1339b2c8c0e69713397a1e7e25e9721c9191bec465235d84d64709518558285d9171926b091559aa444e63f4597c1c123194b9214652f4381235597c660e1475d0ab5191c4d32e5)))
(br 115
(k 8 5 12 0x484879467722f0714a48497947174cafc9099e2ce0e48459c3c59c1e66c326a909862532113654a5f071214bd36995d8cf4c42b75784821d76b3b384f88567ace973519e1529b5dcbc3b87f94b19d9eb383872aed333951c8c0a9b091753872cc57ea39785facdaa276264a95fa8c54b944a4864c529358bf0aba1d5666b383c4c938a38fa4641c6789b43cbc93883a2e3ebf24641d2f849074bd16a307311d7ea0e8b5fcfd5226b1f27e4fe96525355fbf482854ca6262833f1029a8c2bf8fc1d6647e1aeb)
(br 66
(k 8 5 12 0x43a3c4396ea708719ebf84a7c52854ade762fc9f31de6192a931c3a909a4a7dd6830b71aca929305678a910e9f6486b21c1d5226763aac638c76483aa7c5f8c752d0475a5ec954a6c8685fa0eb725c64a6cd60d6c75385f84fafe2e20e76fb21a1fabf54bac83bcd9e8b2762fe2617f1310e4d935aa14b0f1230517e27d3b8cbac988614c57f13838d51d68991f82c1c9b14a33c358d502bf7990726c8ba1c8287748454c350ecf8dacc3a875a083ccae9f40875a1b312464d56612379d3e1a41d1b8bc243a90d236a5a082dbcd232423ce1a570bf90a1b2f40aa59e23a24e7dc7516246eb166f384cd4a2a121951f8ec5d92a3)
(br 59
(br 157
(k 7 5 12 0x1133fadc6a96e12e8367a2c25e8b54bac104ce33c64905164152344d1eab091bed929b2261fccf8384c83fa061f136a899152878dacc48e4e4cc3fc6c296672f89867ace0ec30bf4b90d4a44ec843952e4ea8a5d2fcb22fc9d22f1d10ea58c894c4c874889b20e874a4476825d04347a0552bb1d63ae5e2ac504638d91b2e8ab40aa5763943f97ea96191d1d63fa2d92a3)
(k 8 5 14 0x106870b797c5c1771997b0c5b8a32362e2a54197c3c45d0e1569725ecf278c325ecfab890a04f631c4d852aed03176a8a510ec95b84a552a51933151bec15667a045f99f298c8b70aea3a8e4e4648c90e679439faa421d4ac797bac15721a3845cccbb8b823cf71709f2aa62c930e0e0a1cc62ebb325aa186505274a60ea95b8aba12a31521ed468b152868b730c51d5c649ec86fb13e45bac528f686952bb97c4c828c71ed6641482a66c34d893a1f130f70555859c4c8714a9789b61aa5763ed2109fc5d77136a872aa43daac21886aae124a552c3262c951c8c52e0a518a5c14a35580f68b8bbf4548997e88b64a8c7e90f6aaae2613245a0a1528b43b3e3621cb331c28cae226fd5fa7d231fa27443a2e6b2f1fa5fb3dd71f))
(k 8 5 10 0x4fceb3945592e0af0951aa4489d6c70f628de61e652d04c775afc828c98d92f434c77588746c8b79a6c6a88d21ea311a2368751d2c8dc159252423662c9123a593164a8c679354c4c74cc160e1e6a51d6438876a9133da657eb311311a9b558bf44cfd094c6e0b07598cf2ccc72265fa7c6383aa7d7f077588b152b708b67a7c4688b67acc22d0564a6c0a99fa5d02bf7987e94b8cacc275e6bf1e627c4f9e68b67aa44090d46d1a33c654588b2ccbe2cca94db25465b)))))
(br 50
(br 76
(k 8 5 13 0xb73ac5b8c77583d9176579abce716e1f6b7678a311641d46b73b91309f8dadc8d89fb3d164fc9af312f64a1a2c43ba1d8eeb8fa0c116857d822e3f2f75884a1428cf6af79844e5e51bec978e72abae4e13aa323eeb043c7dd6242af79b1c839f623ec77588bc86268b7e8fb3ac839d69f1f6435d68b5bafc1334586399c8b4295f317d84fb24bb8d822caf8bc1de612747e5ec90578758fcd65ec723e3ccb78ec35d61d68ba7cbb084cbcba43d0ec791a6c1ec3dc645d98cb79f847c6420caa3ccfb8e91b97add9e15e912dc75a6c8da3e33e5e26eba8b10e2be4e087759dd6e4da161a0918cc1c43bec43a0f1307b9e883278a327aaf31887176e74dc8dca0bc47ac4162f33fe7e23c5d97423caf31d9e47211e68f8ff8c88ca3f2f758418f68f12f5d98c52dfe9b91a1d8ecb)
(br 100
(k 6 5 9 0x4d465946c23ac30a7dfa9d22e32cfe1ce65a2c89857cc62ea30fe9f6a83da7c75c75fa8119e4093b1fc5b99e8b8b87dc5c51b3c8b9d71f084cd5d63adce8f4f86345c1d6876393f3513b3dc853685)
(k 8 5 13 0x97176a784b544f8a5538eb2bca78cbf4459864f8c712e4f91e7719e31dd6af8c861ce461b56136517e2fd3e29c630d623afd5397e3945a143fe264250e91867212429fa8b678a2b3d130fe5d1fa874bb2c5288bc742ee2ea58c842889b55ca272e78b98c538d50cf93c3467c5cc72f84a8c8498e44c5b8d579abce74589d5d87293320f1345b9d8631c738cf57a2cbb5384bb54b72146388b79c7c3ec79c859e5babd0648473b0c75a7d3620410e9761c34093892e9aae521243b1d96911276390f4ec5dc5d0215ec70cb1d6b786a149245c5d8e765c8c6199630c57bcc9189163b2cc72709eb2d0a30cbb2463fd8ecbb38c32ee1e7f2729b8487da7c75a3e3ac1ed1e48506f357842c8c9165b1e32b1)))
(br 44
(br 89
(br 76
(k 7 5 12 0x21e48d1b67a148dabc91b9c3ce3e6588532e3a25d3e32dce48c8c93b65bfd0f10a4fe460deaf8fbcc9e26c8cb544db9c33d0a46596f335c843ad9611f1acaacb468bb39c4598f1f4dc147e8af39c4f5fa771e707359290d67713a2bc25d573f35c65960f67fc65771311f20e9f758af2a44295ed50af8bbf6261ec89a764da14408613dabde6bf)
(k 8 5 12 0xff8da1e4153b43cf69b105839fa2ea7c9192387a3632cf315f170cb3cd2e53d26268d11a22c46d9e3ce268d42aa43fcfe1edfa8c891a36cb10a25c8da7cff07828215968da34fd13e1ad0a7e89f3fc1c4f92e5d8545573f2134965c662613e851178c93ed50fe47d3e27d2ef35f88db3c5790a44c79abc7eb9d16a70bf4285fa15e69712e21285758899fa6b578cf0d6af8da7e7a811e6465961ed137e88b996e71864d53b8c936f341454a5227c7eb0cee10a2ed65298cc4eda32c7b1fa79a6c3f51a2a5562ac73ce60b0726867bf40d67b67abc15f231395661e27e431b67a167a91))
(br 101
(k 8 5 15 0x136850a767a043d87b102a767a4439cb726e6207b7dc645b8f6779f8a191b5b9dc2a9231967a644884cc15064e4ab26442adc30e4e204911163196e99979ac57a924c87b9fac44c84852f3fb0b9c4b932eb1221228db08ab2450a1cc3dabc275228d09e275d6b71ce7f4cc4cee3ac1d69982a2d370d2324e5ce2744e8d60e0ee8ca3c67a0a484fe97b28538452347b55c4c46adad512941d564d975220ab1326c89de49a9229d25e0af2f0ff231192a9acf6465238993f2db2373c8532e50f3909563fc83bcc7b2324daad22137052a61ec5d919197989b7fc853246448d0793a329115e48d1e0831dd232390a6562c7)
(br 77
(k 7 5 11 0x21a8b10d45cd68d21a0b741e72e546ac436aa41d6775b90d116e76198e1863ad6ee72e8b70e790b0dfa253071621e6af9e9edaa912363ae4e45897bad8e4251b3ac246fb64cecee3ec58d0c45bcc4f98f235782347f5dc8dce991333cc3ce1aeb5f83ad7f1d63855b1d220e77593ebf5483ec7dc6e431d097cc5f6415d67993c75897458eb639ad9285)
(br 95
(k 7 5 9 0x858cbacc30fe30e0e116fb4fb544b93e27d0a57bcc3ccfe2bc7db5425d5ef340ac419e1ddd68b5b88f36875839bad16b71f622c18d074775a7d0aa912f8990a4bd5e2428b5d87b39c770e7458e72accc3ba1b1325e2a676837588510942856cab21579ede699)
(br 83
(k 6 5 8 0xb73ac163193d8cf758810ea8b2471312e3ac9163ac5e6af1763f5d6e70f3359fa1fafb3ac8ebcd8e16e9f13e55b1d2207e9e65335b3d5285)
(br 71
(k 8 5 13 0x11730c16254aec58952ab83c8c4e897a355227cd54085b95562fb07ea5d8613ab12a5760f707162d555c4c1550254bac67891b3dd61528b075c8d9e6a905560cf90aa48d8b789c34589025490d762369cc35873b0474d6eb0ba0777d97516cf5b845b3d2e20498bec41a1216d16eb19f574f8c91d66aa371d1524114154a4445a122a4834955a1441cfd618b120e91a7d0d75b9c6488b5b88d88b5bb2556246c77589aa9f0d0106433d64a2c3d815b2fc8cf69158b1de6af)
(k 7 5 10 0xfd19eab1526aa0ec30977289d2a5fa275aabb058aa51a488c94cadc1552e3ad3e25c8d13e7b7e8205769d27daa113649628d5bd24425523f49111654adc6788248aae76850a9638d589854916c98d822d56c912e2653e264419fb3de62649aa7ccf07ea7e5ec775c7c1acf61ecf31ad9e12ef311a45c9f7e886a745ba7c831313a3ae0e6b648909aac71e63acfb35b3d222dcd511a4f8466429163bcd62af)))))))
(br 76
(br 89
(k 7 5 11 0x10f1fa5dc4c57c8c8788715e8d2a64653035bcdaa21d5221535155fabf18e54854c7cce2344591f46aa4d70710f2bc73afc19cba87359230c31f1aa850577fa2cda0af30a348f8e72ea2cde9b20e41c9d91a2fdcf1f758abbf48d898d510557a3457a123558e9b212a9919dc83a3e4841857f1717e458308cebf51c7de6276fd89863a6e467b21e3b8777e898c84bb4d83fe431f122116859ea35531b)
(k 8 5 12 0x12308d91abc46a4eeb07f236463ad6f1319e21dd61d72765ce45b93f136af7d82de270924623626af65cbc5b8874899f1b19220eab9fa3626c5f8574dced0a2124fc43bad7e831d60aea325eeb5fa6e3e23c27abb91a6dcea92528c85fbae3e21c5fc7ce79f85d9f6bf0a38386d98a6c4c5362f1764785dcc53644d7f3711b3ce0e3ec89c1d7e878b8e73eccb13b7dc5c51dd71f1221dc9b468f71b136f30873b97e2953610e7726d1a1773f106cf87cbe1a1aa44cf625efb9fafc3fc7f9dc9b9885d25f439fb2c5192f1197fb2d0620c122cb41c65e6cf90a2c48d363ac48456e42fb3dbcc909d62b64f4dc8d5e2c4918459de5eeb8f91f2632325f0d0de48cc6419074dd8c2126d8c8838f86d2328326c36c2646870ee15e770be7b9181dcbf237f93f1168f79c8596c7))
(k 8 5 16 0x933972a34658cb2481cc658e8507739c7b08784a5c3d8c29b1d698b1d0a043c6d362aacd1ac90fb5b8579d4c61568f26c4b91e4d89b31b2cba21aa53f45d1564915e3960e2be328f1ca75a6d163ac75abc850589f67b1628357bcc484f61747f98c9b55b2d8e10e8539442c2421a7b898b11cacf2d85891b0d4b924ee43431cf332cba43d077e889b94932923646a263cccb43c256691021d6e772822de3e833a8971d63ad4683a2c7984bb0cf384a6c425ce8d13623dce912e811e4db9cba917e845beceb20c33d1644c44e8244c89c24e66b7592310eeb11ecf51cbc3ad22fd0c7a8843a8d3d5993f8989aa1c73843558b30e6bf43cfc1ccd68b75c1c638575f852a124588b9dd1d1e31c2c61aa08ab29a323260e20ecf9da3c2366ab31d65183952afcd632536f327a28c48cec2457146acc4ee1a4fd674167c6d0aa9)))))
(br 134
(br 56
(br 101
(br 76
(br 117
(k 6 5 11 0x11f73873a3d6e4f12e4589b39c6b47c149188b89846b1c39b9d1e3cc8ed2c1ce977509ac6ec246e322ee57599f879a2d9e26c46eb33b16627f1d79a268b8fa1c4584f738e70e743a2d9ea3)
(br 172
(k 8 5 12 0x49d1e97bec4bd2b93c4c11efb24f133d92b2132773836d47191ef6344e5e1cc63bceb69712f399462372f1dc9388b97c65f60a9a2e5ebb7b8b70e7afa5e24e976dcac7b927276f747827b9c278a2b73f927979de27312264ac368a332879a2e57352ef198facc7b8f76da3e1eebb8d91b23735135979358da4f733287f25c9393c2f839298f749c9e8b236b31f63b8c859c6cee22c1171908b9bcd5eeb308759843a5d16f395b3c5988baf8559de9610c2acef4b288912cc7dc64d62dc6511393cac33df719232b30b37b8ab2de26772793b1f68b1ceb323f130613291d95bcd0f3f)
(k 8 5 11 0x48c678cf46a8c98c1447c8f92347939272dcd21dc88a446d8a622cdf3146c4c6d8cf4fd1623d3f63bcc9fa1248c95a4761243794268a22c0a68b89d1d2398b9c6388f0de69458e72a6f308f79c1449dcf13278b30ff1307b33d1663bcc89b9d0e1e69b31c59a5db633ce71ce39d9f311b61fdce679a5476f0fe4e490d4cf64e5ce54436ca37d88fd7c33d47277384eebee7b6ce4d2257358489b26a3dd4b95937511369ad85218e93931c13ceeb724636dee9b1534bcc939e0e25727326267bc166251)))
(br 100
(k 7 5 9 0x95bdc12deea720a41c8f7ba5c7d8ee2ac43b3e560ea47d0ee783a8c538ab26a5366230edf2b479133dc9a94d988c3b7cac61c1d2f2701d64e3dbdc9b3b8b324f2b26d16910978988da5c39ca6539368b4389ab3cb319c21cbe67a2d463cc83a3ea310e1a59e798ee4c4799673f83a5dee8d)
(br 72
(k 8 5 11 0x25c44ca644d2e5993f0d73b14e8773a340def74d92746c3a9dd2e0ee7f59b0c3ad160f71349c3db6d3a13d36b708b3d87b1663fb0cd2235073591b31c3cdd659a9c4698e1e6eb2cd4e69438ab10e338878da5c2348dcae3eb309d7d9e67b6dce40756da5c2b2db3a9dc7ba6c13c98b6cea5648b3dc9d8603d3a9dc8725e2f8f6db5b8b31ef2755c24319e65984d4b8a7438f321c4da62db5b93f0fe21c99bde7e6761855927a6bdcaa8939fe9adb8887512e872ac25e5e8db0ca98c75584f31c97b6d2efb3ac2acc3958eb8f8c397bceb319)
(br 108
(k 8 5 13 0x418feb311a8b20a2772721df6116874cc42c9e2657c468773acfc5986f3b89d199054ec39279a41bc83ced161fe264747dcd67e877ba5c2888dcacea41d162269741d02a30fe4c47797899cbe0e9b12f8390520b134e827c1c23626a71058383dcfceb89a7516b71238288c9ac4c66a877d88323a4188129cec3288529903330651dc33a067e697b895c14242818cbed4e24e49dd7050338c92e479332047da3699a2c40ace6af74e81fcd2256f741e628b1ee41d1f418bb918256f7a898c8e8151b3c49c4bcfe562368f4fc4fe8e23b57446bf333b861cec678979f9ddf647451e7e2347b67cac4784ba3e7e040a749f3309799cad9e772cdeeab)
(k 8 5 11 0xdb166a31461b69728df6770cf51bac21d9e2ce3e12f33087b6cfde612e11c6951b3dd72b1664152e5591f2365db3c21c8fb3dce6951c1c242fb11b1318727b79d648c7bb3c7bb0c24ef761a5c73aac8f8bb6791f52cd2a383d2421cf74b8f751839a8d9e28c89a5d2b6d80e69797a1c08f558874bb3e56f70e65592f0e7071869794f2b67a8e6a2268f12e4fe0f4d12e95b6c7ba3e29c7b9dd1eab20e4ac3dcbdeecf93c242ed465353513367987097b89d79879c844d5095d8f34bbdc29b319aa8c2cccf5192edbb787ba5c47a8c4594611aa731b6c3dd1e1872105553843a5ceaf79f8974753b8faac36df6525ee4444b9d4909473b238db2def798b3cce54dd719)))))
(br 121
(br 143
(k 7 5 10 0x4e53514975c6451916a909d1531b519050f7591533f45acc45899a2dd6414b79fa0c28e763dc5592f5320ea354895aa54e0d227e8744e76a91ee8d598cf25c3289729acc9a9ee147353dccaa714612e6b468654196d1628c28d2e4d50559c6c8aa2d36c9)
(k 8 5 12 0x14108b61899639bc5192e6189fa5d8e7f02ba35464b8f76d89925cc945b3c468469ad1611ac713246c6c9da7844e568d12e25d924f9f883aa41c99353282a33f85b48c90cfcac84594d525654f1b6accde331b67acc3ecfe3d88d9166b1158da0a7f64a6c919230498daa56623455bdc3491ab363851b3d190fe464f763a4422c8ccbc26e5e3f1bc638c75991b4ae7e7f6192b4848f67aa6761d7231670711959b0c2adee27df624345619232470767aa692851b64e6320f747c6448a340ff19419a5324ac95c8490bdd52292690a6cddef190f78ca447b94f4fa7e27c7bcfcae24463a947bacc8dcfcfea96194904fd3db64cdef1911619c8b598b31ec9a9908ccde3627e8b9088f7b8992568da1c46e56a723aa59f11))
(br 81
(br 103
(k 8 5 11 0x22c3650f5dccc42517a7897c7c9dc463247d1125e4be3e88a0d32db22e2164e47c4590b2788822e6b1f24e4263f4f1b249ea7199cbac2edce49ceb13f178884c9b2bb1ce1570942a3c7389aa1c8d5dace0f2309dd061e0d282c7c8495285152afb660e446b63ac75c24a9153110bb839d6d9478204979cbac4d63f0f53cac0bba8d4db241e7647c45902d94ed5b2d89aa0b0791846aab6108b33935a0c7c506122a54a85879071d70911d9daa454c44648a92da4e6135b83b9c9a92b5489f3992b3248b9894f11b2b8eb651e2a432ab28ec442569ad061f1f152d904766a534587554b9d4f1b)
(k 8 5 13 0x43c97d25b69ac645061e4bdb709055c8e0e247419782060e5b637414744cd0e5bcbe76a9041d524ccbc8f21897c5c3fa6537112460a79ac2420f1b43aa49c8874da661e10f9d9329b3fb9c4782dce7b79fc4762e8f20eab881b1cbcce1327f11a8f8db6443e9613b071ee7f6c90746c9a9dc8511b9a90b190ee1dd0773c247d92f44d2e20433a368783b651ec30ae1fcf725e8b348ab26af740841aa425e1e2f9ac26e362de0e409fc61a5e5b94b22d362dc7f0fe8b10ef7879de762472f08147d8c8b87b97a268b24e49cc397bdc2353e27c8d9c84f937152348a906b227d238e88d2cc23e6a9f98c6db214184c1c4260f2314f1309f5993927625c9dacd1b593492f506131b8f90726aa59414d61297c8c22c0ea8b84a3e5f131235495541d1e10ea711a8b4dc6dcec9))
(br 131
(k 8 5 13 0xcf2466384c9cdb22dd361eca92dd06bb1921b28b0c747a94879169b3389f1d49b54b0c9f86726c8b9984daa44f9369722d86272a2c442a4548914c90e237f08b4d8a540852a0c52a6c9ad0553495d83ba6c3baac8d89115fa0cfc35a56e787acc8c8b6d055250481a489582649184c8e1eb373897a6c98a2e97a65b2bba5a1c64899236c9918222998ba0dd62ac8fa644fe3e54e7643c8799d1b4db242965636636cf59822ccf2719249db323116648a2c9d6d6ccac22dce6cc6d87051564d82aca4a7d922a66767bec88aed0613e262d967c6c548ab8f854b3db32b599312232f0eb2725e9b0cf26ab5a1c8154897936a99384c59e8b26db21161231955a0c97a6e23332631b26a324aad264e0d987c6c5265f27549271116c9526f4dced86f7)
(br 91
(k 7 5 11 0xf6d9097b3e1edb2b67388b0cf8ca0df613f459cebb1168d9115dbee420693ed1f67a0db75323a7d83990f6caec8ca92475b2116cf7dcbd0e20c8ca2c26e22bb909b7331360d26ca743d9533f0636d952a58790f25ea6c9c0fea587cec8dc45f6c31b2648539a43db650626461b643ed16c91d6324994582ee372f45d07733288b1fc45b245488752aec1d51629586274a95da3cef13)
(br 136
(k 8 5 12 0x10614a9f90826d4b337bbec2bf418f92724f392fe9982bac2f9ee247273d9230f647dd691a0d32db1130fe3a485ce48caca0e5e4748eaad1e46c4dcdc29d672b15223b2b4cc4c5484d9533b8dbdc4cb6ea23ed1b13f43cbc4be36f714d4b89da6e97966914cb6e32bb14a2cc5da5db23dcdb4c80b6832ee5e0f7599a4f6811ee919332c32f1ed06266f759a66320834fa141ce81829eeab1322466953b6e4e1ee7745c75a9c4ad0e077a0c6deeb354b3c8d89f6c8f72267b9dd522ae320cec746c25db21dd531311b8299e33d165149130bdd061b6fb1b2614d89107737a946d98e972322454ab31ee6ca6cf6294fb20a7d89fa5e2612f1393b6497c651ec3)
(k 8 5 13 0x8b4d88367bec93a3e20c91c7d8edb073267352469b6caec365561d68739852ced0907f4fb648e88b9088b7baa56646436ca53b87f59a447b89126d0ea910ee708754859bdd3e07759bdc32877b6a1d36d96185666ab303dc8759d663a26cb398b64e725e2a50e0a6b31ce9b1232cd36876caec8c92b46426b736ca77594386926b1f6d8b5cd5eecf4c854aac5588744d863dcbb30c54c4cef3b20a55992325051368761b9c26b314f889cad564cd361ec4da1c105064ee26ab5d8bb17608221aadef336789d0289b483050ee4d93e8761b651f1b)))))))
(br 44
(br 101
(br 76
(k 7 5 13 0x2ae2677256bb07f89829bec3f8579167793c4e620aba9bec97916234ef130fef39f9ec274ee1dcfe798db232f341a5c1ee7f36de6cf0e7279621e6b18c83da46e726258c1d363b0e625c8b46827a5cfe1218d9cc9fccc13c279fe63135b8732dc458e639cb13f93146cac31c7f2dd2216f13399dd1e1ef31193071762c4ff234d94439c6b4792b11a15398a756e778983791979a3d62eb)
(br 77
(k 6 5 9 0x1e639ceec90ee34ac53a48d34468691d68d58861c1c1ede6db48ce47b8f70fe976d96e30ceb07f61bddb285)
(br 71
(k 7 5 10 0x5851ac911a1d4739fc9e1fc41b3dee33c1fe9ac925f195383d8f79a98c33a34899132352e42493d35ef2b12e535ef1955a043d93a1ce3dc9c7bc65560a3135ba448c83de323b3d863759190fef3232916382469b15113489eceeb1)
(k 8 5 13 0x19c33abc1acce812260b784c4ceb31a4422c679fc3f87f408d69a0beab33c5b9a467d65339ca7430dee6d8535ee5da04488c3226f740c9caa0c3258a28107b884d3484b6e26425ce4b40a14fe204429ac9f84d248cd1a9716b1633f338cf232535ee5da052e11a3520e5588446aec2359219c3dd6d8cd3502475633f4e8c316e16eaf3d9d6b112e8fb6c3cceb588814b9245791936cb755a1522831222c4fe22c915b82c67297bcc6d89fd7e5f1348d1a244589fc44cc945922b732867a5e7586789122e5efb31d4c4dc75ce63e1166397bcc216420c6916d963238c8911537b99e102916d963191135599f27272a689d649627f1027b8f307f31c643790a916d85b2727f1618e97c9158a3656a7))))
(br 121
(k 8 5 14 0x83adc6199e2a46a9719e33e429919e19e3fa04f61fd3a1eca58a933e42834cafc4cd062fcc61ec992449a9b1522a59e4d85ba7c319133d9029726d7e13e55a3ca713e07f4f9b5864654e11a7bb3d1e4d89b10661a7d7ea9a48679eebf08f61a4427890a2d9e20c678cf9b9a57e990b72fd062351ea915248a6e768511b25d064d89b1a434cfd1626d321b6eb20a5bcfc378a94b9b6465d6a76788313e07b98e32834ba042dd061ee9f42aa47589fcd4f61ec9f9ee758971ee4269418eb4da657f1f23e4288d4e56216eb19fa262347322c12e8d11a816d88c91681102475628d3d98d135388dcd49d96e8b162266320998c9ed1ac747836d3ab11133da657e32536af)
(br 91
(k 8 5 12 0xa9588a96caec25ecf87b6c588ab2c54e2fdb6214b126c5484dd16a942afdd6162a71493b8bf42bec1328b11d8793193a157eeb3186caec2a446ac692fb23e5db6d07531b62c4bb479273ec992822ee5e3ed7e245628f08b0915d9ce0e2fdd69b2684cb6c5da3cbe20ea48b16caec478a92c692fb41ccc4bd361ce91116479523dcfe1e4c487cedf64cc21e8b54cec2934d998535528b9dc9c4883ba447358c6e0ec31279883a9b257d8485478939d68f17847cec8511e9932885264244f64527661a3cee1ec4e8f68b13a6caec2aeaf1b28db0d92488914288336cbb4ccc65e15e9f2fc2fd32489dc5f88314e8b64820ece11ea9a49dc61a167e6d08f04cc9dce8b5fbac5888f17677489ee9b13)
(k 8 5 13 0x2fc41b3e7611b1326d5efb24647d0649d9e23e83263135fb6cbb1b65483fa5c15c82a908b548f74fb642a498b65ee9b618bb47c35897c8d769b4c846a7c45abc1d49993952ab09a9b11a262ab6caec2a53b39e461060a2adeecf2263b9274148eac5b22ac48c1448ac5cec347c6c61842b0d1a157231cd5219221556731925dc8c4891e42b0d361cc54b0c6c8e74892330e0a7b87309731d868d085918d939aa6b68f2f86192e850c9468c30bf619350a9b0f64bc98b3cbb13eeb10aab9985790aab162bb91846b243397e812c5868fa489b0bf75c7c4fb646188bbec3abad3e2acc34886195eab46cfc5892246aec649d655882a3475a0a810a98b861d364f454c5b28f17e6784fa2c912a454cfd8608b9a67e9f23261a448a850f72c556428b12fcd2324eb8fa650707))))
(br 76
(br 101
(k 8 5 12 0xb326eeb1d62bceb31c9c8391375adc639462467b578cf36caa12722cef1308b79b3c41c1c44ceeeb5b84dd5e22e3eeb4dde447e7e15e95bcd663cdd636e4615e31e3e46ca307043cadceeb23e46ca275c8d3608745c7c4595f1b0fb5da365b666cf0579dcbe41d1397cfc899133bbad6f61045bee7e4b841a2c77678cf47c9f88f9acc6f75988711628ea73d0c73bac4518639f8732dd9efb1b621d8e2bd36f31d88dcdc5bcfc9f91f4fe3b4b27667a8c47ac5d719)
(k 8 5 12 0x17ef317e97bdc5dc6c22dd679a363acd91767b9b6b3ad85dc6c5db643cd7e3cd931f41d846d89bb65f62ccaf2ee37310c74784fbac27cd2db418af1ceeb1cedb988a31d66db1c579f675897abdb6bf14663889cbd7f3131c9c276cf8d87babc4ecd2cf7991e2bc3dd9e33d1f215e60a52fb3e22b39b86db3c75a0e9792f63c7c3ad3e1358f111ee4bc9dbccae5d98d07190f34892331e8a24628dcf1b0bb51a472f9891b25e8dc8cf30f65dc647390e0eb2397cc45da623b9b88b10ec71315fa1497992770694f9275fc4491b646d8f375907648eb63c7d069b1922c4f3478a31768f2f873aec889e68f11626727759e6bf9b8bb1464fd4d222eb45afe261467736451976a5088a8d3e45c1c6d9e61a4db445f625edb3bb3d06b7))
(br 91
(k 7 5 10 0xcb08393c874d8a3146eb44d4e32d074ea2c43a3213e83348d90834d17e2f8349dd97394e8a327d0ab1089a1c1fd96691868ba7c9c873d3447ce75387b65ce4a28b4eb2418d9653852c6d761d71b0ee75d844d89b2194ac30833b8b149dd622ca561ce4d20673ba9452c4412506bb26622de613f34ac60e1dcb175b2e3224ecb15efb29b131869f22d9291)
(br 101
(br 77
(k 5 5 8 0x25e1163fa15ee06f215ee6948b0c34897c1c97a1cee48c839dd22b113b2447583916c9)
(br 140
(k 7 5 10 0x34b0caa8759a6224bc33bdd8610c97bcdb63cc8b0db4582cd166988b3d4e25c59a9af725e47b0c11d2f8493b47e22cf51a0415f535992e1fd0e04fcff599d8ea9761a44798a71028f21cfe28c919233ac20de66957a44c61d61ef0979a044792343a8c9da888a9d6630c63b9a46d90711eeb40a8c43a7676b1)
(k 8 5 11 0x13924648d63611222ee722364e5622cd9291b0a9c077b0ac50a0eb9c90502a30a784821c979e9a44e902c36c8811b241d02a3275621a43dc67c6eb22368b11b7ba46c2c918620ee7588916dce439d6210e31ac4812f859a1c61a5ca314631cb3accecd219f1b069b0bddb2859a9fc4e8349fc84a3dce22c22e9a9d0fe204205467f47b9d9214d9e883090af48923123b3c24feb16d89718c25cef2f0ea0d4853b88551845a8c827f2468990a1ed6228ca6c4f222c4918c6a320a3d8632423d463f87f20a059f27)))
(br 121
(k 7 5 10 0x648828110a911375f82fb3c67abe1258427e8563d6431d5f0958820d92a30f76489120abc4097e6dce40c3acced2224482859a9fc51831a0ca757845a9d330f74fa96221ee478970cef741c458623c4751e850c79d91d1031147b0d62162af14e8508b4f8445d66358a3c19d0a11e23d2e27d673788b0d23190d26191148859a2d929b)
(k 8 5 14 0x2955b10227ca52764e3241a54ab14da0c15118f3b4b87f4d9a56208b5989761c65031114d588f73acdb5f9223ad3e27c7b987270cf7d893b0cfb7bb64fe1d69f22ea70a75893e9115107b31a0deec38c822cd2d94d89ca333b08cb6e761a5067f0fe9f07f6c94f43a6c53b3e361667f0438d2d961a6e0e85043bad022bc9b64858b65764647716221c81136b18489b64b9c4db658624458992215869b10e3dcfe5f1b23fa0e0e2c458b0c5898633cc393936d90eb4f8913ad6214e75a059e5652f41d871988a3c0f7349fd0a1fd1617e8b6180ff133ba3c4eaed6244423311678a6b0e26630afa68b38894e7f4088f102a74e42051e9cc9c39e7229d3a7f08b4ea6d92a3)))))))
(br 56
(br 101
(br 109
(k 8 5 14 0x17c7db3c3685f33cce2ab3114d1f643a18870aab550e6d1ee273f1f6cf45a9c6792f8487f7da8c2a8872f8d51aa3b9d87b22d2925207433d56a2459544fcab219165f538a69948e86f9891d84d54ea1460e4b61e73b25e55218a31ddbc95a6642439bce4e10d099f99d9e970533f8fb4387dcd51a45486235661e68b6787b9ed361ccb306f7bb3c46cbe3dd9e8d55867d74438798751a5f23654e7e798c34d497b95f73b123a98f64bd091339f8cefb9a821d75ca754ba4420419f4f99d742a8a1b3caccfca1956baa6bde2213f89c8c0eb2b7bcd491959678a1a2c67bce6a25c4bcfc4bc4e9b2f8485b845c856f3552f2f26a91899a5daa0ea973d9fc121a1a2e661439accdeecf0f617d561cb551339ad6472a6ad54bcfdf699)
(br 99
(k 7 5 10 0x1ff210f321e5e9708d5389f85f0d67b7dc84f748aac7291625c7293c15d665349eff90822e5e4bde70926a90a7e91bec40aba29a20e5e559d8909846aaecbe2cc7f45bfd0e41d3f2bb312121feba368652cd163ccbf5910922cf6799315345f0f68b7fd0dee99)
(br 89
(k 8 5 12 0x872ac55867b0e0e9d04fd3aff90843a2c7f9e69d1e64fd2ec311a29d2eab89843a2cab9234ee97490d284bfd461fc2fa2c2fbcc3fa5c275feab02da868497d3a4c499c2546cf7ba0416c7297c39494cd4be8d7b848e3687538f306990b3c89cec3fa5d8611a5f10e6705989a42973dd56910f344e1226a13e7e872769fd8c9fc4e0e21c6786f21e368b09d20c8b90846e573544c45c850743aec9088dd0e46a37f84c4c2ff0e515b3c7fa7e21d160ca3fccf4e93c432fd64394d2595357987b06534a635d03da7517357fd0dee99)
(k 8 5 12 0xf313aff14e4e87b4887b7dadc4e8f64fcfd4bb0c4fcd257433db42d94e20d46ff0ce29e86fb4087b186329a450d0ea748b3c19e49cf63b2624c47b678cf16e585594ed9f2f175979ee9b437d86f262cf1ec13ca3678f63b11e5be9a43b55fe990973d93f1f69743897c4ca3043b55f60ea677ba5d8628c2ed47076788b26c33a5c9094e21e0eb720ecf489230aed0d9ef70e64b9354394391bec5b95d614899465bd565e246bb0459a59ea3247131d845cec2ed0f2f25f136ac1d32e5))))
(br 109
(br 143
(k 7 5 10 0x49c93a9c1233953c6c2b227d4f3f88bdc5b8679439fadd162629fb558e20422d033910333519ee5255525f591471d75c242656623b3b08151d259e16e8b166ab0c7aaa667e0ab67a2c55cfc33e66b7095d551140a8e7207725269ac8ce99276a38d8e52048d1351033f5fa65ab0f)
(br 136
(br 159
(k 7 5 11 0x83166911665fa6459895bec995fa5c1062051b45d0d9ea707b3489709767dbd224acaea657e2a2355556619467923551772b29b23538a7053caeaa970b616f2fb78a9a6a443d825697aaaa4d29921d840d67b4f8993f8992872b12e205327b5f8a192efd0ca25c7e469ed4ec723a14ee12469a85)
(k 8 5 12 0x9914e264f62f9a4910bb9cc7426dc24e54e252f7619435dd745466617f338ba367994f2edee2b3490a9accdca49493fdde1eb329e1be5e25e8349d8e152995f89f272aaa9cbf798bb23b3b1665dd261eeb0c309f1ca5c799372ee363ce4e13b5da5e1e810fe3dc8b43cf699708a714e4d50c93a7649cb61869726aa5234d1d6276538a7329a5461fb774b897378a78f714f27aa9a5e625c879f645d27a1a2d2b2cc25f598d86922e4ea75488313e4e4a6cdc7bd0cf6e108ba19554ad520f683729a53214f8da9c50eaae51374bd2753aa522cf))
(k 8 5 13 0xeb2947bacc3f8f3295c29b0e14d87595d3e2052e30d4abf1d68a966246c34d8d417e457588799d4a43d3f709345d887a956e14a971d65512e671f63ad3e3ed2ed514b8790f4be1261a8d027708da5d765bc89aed3f27855576eb3784ca5c61a94fe5242ab2f4092ef3033a05462ecef17678518cf1723685598f34d89f93c31ede30e7e7f12f9fb3c9988a9314cb5493b0cfe9b1862648aa6e6614af363861b5497bcd2e2a4d51aa354ee9945afdf61cacf2a4678a93f8cf10d76a50c6970992956e4bc4bd774ba95aabf08d25c33ce532a6636b30fd549668aa6c1d68146d7625c7e8454cf5520a0419d028dacd9ea30976385487f8da958614ac34d88330cd55f89728c194913fc6d66851ca4d897b9532518d51aa395332f28d2e0bb6aa949907f6a99c086832ed2f2f1d6a34082052ebb0ce54cd524576b38d9de1f3b)))
(br 89
(br 157
(br 170
(k 8 5 13 0x2667e67c1c41d1b54a2e41cc39a91b14ad572c3c061cfe370f54d64839fe2a51722e77878810f641aee8b9fe45d2b879a4d967a8c4d4a5d5daa354f321f357f87b3546794b7993f619a461b660ebf07728dfa33c4cd9ea30d2798cf51d4a354a5438f62953f61afe0e2ef0756430c67d2e0ebf1760f6813b8baa059ea387d24395073661e10efd153611fb4b9f93f0c30de8b83ccc14a878394b799fd7e4fc83a221a5324fd0f0eea5265aa873fd7713)
(br 50
(k 7 5 11 0x5da6433cbb9ac6cfd26a132696a93567c1c30e363cc67c6dff5919e1324e9ecf31771b0878da2e10e9709e996a8fdfe0d2cf0874b822d76694cb561f2104f4c9073cc46ce508745a04d26cdb59ea314a72851a1cd910c7e9bd7713)
(k 8 5 11 0x3cc75c5c3fe9b211ca4aeb23cd115f8fd90cdc6a965445e61fac387d244767e1fe1e21e7f5f86a8ef0f236ff5dc4c45c9d5d84eaed9e594c310e13b2134946cf8d93f4d446cef4b0ef130f64ac5d93b35ab932bf6a84e8bf63bcc5483ba1c4d4b6a367c6c8990f21f355fb55fe07b8db3c40a8c8d82ecccbb898cf2ec7b11690c6d0e23687519dc6a83fc4c89c3d86857e87f2923566b0f26a29692cf0ff8b91a2344090ed90f3a4953549338b9a59ea3045cce1e1524f9f83ba2e7b132468991ddaa875dc4c6a8f630c799873527272a9a35348cf27ec36c84d8c2c310ea542afe0f6d)))
(br 136
(k 7 5 11 0x99c5c0f6bb8b88dccd8614f2b5259f0f26e153378dbcca7a1e4cc8dbcc95a370f67a8c6789b61a0e21d1729359959d64dde6bf0a1ca636524a8a3b3723a5d96350cf73f91872a95492935d08b32c7666f72362866faf829452a9b377bd4452895b0c45c5c6b335f8919ec8bafc555c21ae9ac326621c3f048a1dfb776190c0d6c3a694d32a167f13)
(k 8 5 11 0x43c1772b89b546792b08728d76818bbf45d917758bb33c89b0e662acbb19e330c33487b1476d40d4647070f79a887879072270f35889c3c870bef33f88719c469fe4fe0ef7638a50a335a044ae8e26d861466b408d57e1463f9a45594a518a316cfe810d22470709f9b88b95bcd8635a4a1454ceb7e90f21f4b1ff216a91708b4cbf487b548bd24eb1d67bbcd7e3fc33a1c7988dbfcbe17cb6a314b30eff8d834d65e68b0876a887147298dc3d9f1f1e65fa1e27c949299985fa2c874a67ec30bb22e66266e1a4b3e0ed9)))
(br 81
(br 79
(k 7 5 10 0x41c83aac42c8d590d91fb21799094d5d622283b651ecf20e52de6045ce6dad914b938e13ce6636477aad25f61f684d251f7583bd24aa8c3118988b9fed947c4bd0210a454b6fb458f3848857bd24309333de9288c4e56bf)
(br 114
(k 6 5 8 0x9b52c8c278813bcec4d85b9dc89c5e0f1112f3d81fe0e8b262775bafc51d315f89b87854c8c3f8a5a5cecee43d2388b0c8d88383a3e087a95534929e22cf)
(k 8 5 11 0x75bec55a3c75c3c6c9fe53d2c838da1dd3b3507b55c2447cf352afc47843444297397fb6576194d975b3c31a220f7074c56e14b83b6488a6626106693659e51c3d9fe8fcc4319150d2a3d3626b70f6c310620c87c6e3e14f1b236f76cb3e428b084bade641dfe3dc47def2b11f9791f95bfc445e7175290920c998759a6128509d9a49dc4e0e1add68b5b89ac5453a6a88c8c419d6889111fea54dd4c84a471d046cae774386ccd453c5d6e46c95c45332f5d9112042065675a5c95a2c475b28f11652e5611f87a2d097590912e52d0f459b32110f43887a5cae36a767883bec1feae84cac7b93b83a149da124ee0e8b14a83897878977f8a49fd072ba6d86a9)))
(br 97
(k 8 5 13 0x2141de7e33de612e67d948587cec8d89d25ccf8788dd1d4d12e3cd9e672fdfed90ff90842c1c67bcc79c85ee227331fcf719f4911b79c46b23ed2b215116a90722c6cb3c4fdf6970d91ac8433d163ccd94bcad7e9f14a2949712e836a8a514a1fd2ed57d84bcecee29452afc5f95d52887d0d36f788b94439ee136f7838673dc45826def0770d250a43c7dcfc9994a0d6e183cbc4f89148cf639536f78894b2cb2112152bcc4d89f9aabb4b88126d2152c3c3586a9acbba4c1e76c713f15d3e10b3f03fc4e7e10f46e7f5990cec7ba7d4a1f641dfe752427b9fd2e484f748c638ff10f42d8d1b90872c45eea504ccef499a835b1e5f074d845cac7da233f3cc3fcf34ee42394998ff579592f4eca3cae9a086979fa9412f4bbee7e458872769779b3c94825eae75278971f6859ac1d7ea9)
(br 121
(k 7 5 13 0x9949d2e49c3f636a78f88da9c47a75b21b22041b3358da968704bbf63646db32153a2d521eed914b45a9c3edb3352363edb3214fb3c1ef4b1ee0fe3515495bdd4a9b21242656eb5484ea124266aeb26647e6a1ee56f74fafc978974589910735a5d7e1ec54a0c13eeb41840a65593dafc4cd56f7888832ac4f88d29556f709735a2d0ac7)
(br 85
(k 7 5 10 0x8b24289a3c116b7365f6053516fb6ca3e362a523152d9445eecf087839b2888d911e23cda13cf7131b3214588b3649f923111ee445aa3dc37c4e3a8f54aec3f43ee66d5548d51d63dc44469dd0604fa15f6fd909534cc4d94f2326647c4f9374991c1deec7)
(br 93
(k 8 5 13 0xa9153170bf8bb3c438a967c1c8988389fd65f74313f97897134385fa5c44d1ea90ea3d9521bd4b1740b547da265288723d52b71522a425ea95b99f07358c71ca991caa9438a925c5bc54918a92350eff0e510697aa50f074d92b22d21152aabfc4ae4263825cf72b4088107b45c4dfed51321ec678f68b298a90f6e533d07075f84388b10f1b54adc4e98e22c8f54b540a58b9ee2626c8daa50efd08f409ca0d2a95b89b22614a48a0e5ea943c1cef3b07ecbdd69199e354a9a9a16e8329eaa3548e439f9332464326c8d8970c6991499791e6f11e9b91bddca09975a467b2667b9d65367626ef791a1d8e3ad6515229e7e106ebb18b2d26663ec7dc1c41ac6eb43cbc278cf958cf41e66bf07e294528d52dd521ed333f218a525e54666eb37c4e2f110970f68d4588f0d267a0e47add52d9)
(br 117
(k 7 5 11 0x10e424d68f09fa3b1153a2c27ea97da46a18d626a88923a4a7d0618c6ca133514b0ee2366a9354f3f39aa50ecf1139593f5288b9d9090d71d111a99076ca2a8b5b85ba3ca19f67ea2d9e039c1ea66793c54c89cbcc61fb5339cac525f64fd1f83cd53ebf09f9f89b2b89b2947b0638fa7cd623e2ba6418e6618c3f0c685a9a7d7e1ab3329717097b563f0923e47e5e9d88b1073ba1bf50ec7)
(k 8 5 11 0x8783a2a4444bc90cfd2e445ee9f6789f04cc453ef70ee12e4d4cc91bde22876382667f8c6a5548f74fafc43d0a1075fc5d238884c8f6bf0fe1cad599a1e76c74d89712ed50f71ae224cd116ca7c41d529083dc4cee41c8188a6453848c453e1ec8744532c72223594744e4e13bb6c1d15999076aadc1a5523f47b4b89792f90ccc266428304d90897419a676524a194ea91525b13246d3f2565949b335490e221c22629f8da3d076cb3d16fb))))))))))
(br 101
(br 76
(k 8 5 12 0x4b8873d943286b767bec1ee7e2dd9eff10e4ba4610f3f13343a3acf7b8f721c4e82edab2f43cfc5790f237d84d93c28cb7979dc5b8bb4d8ec13c4726d0ed583b94318588c6f34784fcf6f71ee919e7099b891bcc2c4f6ff9089ea3c22e7ef709f9b5ee4be4623de70909e3ad1e27e27f434795646fb10620e7e2ee46ff43b1c4088725f138483552f3f0d72f27ecf123728b7579ddf64f44d9d4518c641937592129f88367d0deedb1b63cc33cdb79a272b8493f0d54fd0f3d247130af7993b6791e0e4a44259f511b60f65f6782bbccc7591e6678ae44c79c24f7437b88b17645c8415e425d0574583195d8e2271d2b2409139588dcf66a1166990b55768728c4aea22ec438f615d1647ac831a0c23a2c22e6a6926e7ba1bddfeb3)
(k 8 5 15 0x29c67a7444d8642acc48c90bcd8e678759ac7f9d642a1c243277da1221c50cc67b9fb6c4be6e2da7ec85f6cf4581fde65d20e909068727e01d97d0f3f8987f7b843cbc88c4cae90ef772b0cb68fb7e9cacf075939164cc8ec9c6795efd7993315f272663ad3c395ab2f11619e5541cfdf65353f1d48b25e99bedee1fc1ef5333cf612db4b889cacfb21231cbc22c43d8d66ff30c3943fa2cd222e1241d0997b3c4594d84834a5df6db51a04318f325e635389dabd6619c6f4b8630feb307faca5d0e29c53a04243592bc31a9db615f117285f17487599a49e81dd5e756d8871f61d55e6345cbd9e043d647fc6cd2cf08783b94578fb21a5e1e6a767b6d6e2769707527626ceb274bb6c9d8799fd2eb361a44919114ac93a8e5f7990a21c5798c79863539a479ced2226c9d923123318dea72fa45b6b1))
(br 76
(k 8 5 15 0xc73da27110f34dd8eaf0fd3ad8e5da6c3acfb6d98e18ca319e31a5c1ee7ec70de2ecbe2ed2e3f41ad6efb12e5bbcc5bcfd9e8b908cf12efb41dca08b90b1d0a1f643b1c759b636d6ecf3b8136421fa9f759096db3c878fd1fa8775b1e3e27c4bcdc7731c5559ee588a0c7e8eb21e918f726b0f8db3d5e1dcdb22f2114621daaff0fd061578d31b679770f9d93d24275bf48d91b84a1e1e7217eb3e3e3fc6320e18cff908ff21e7298c4e692147090f3487ebad8f1f0e16786372c450607b6d8831edeecf08da2d0f3859e22c67c6c27ad590bfe76566226910e7ba147b86b0f6f748c4090f3db6d9eaf9b83dc8626b3)
(br 64
(br 83
(k 7 5 10 0x7bcac2bd06fb24620e2eeb15e7d9fa3dceb0f65f10626e7b246868b88b6c1168f0db45a144bdb67b55d5e0f6b13dc579174587b2be4edb88bcc51aec4bcf65189725e28ceb87abdaa3cd170b31074333845b6cf60e546af7e92f25e0d28b3db6c8b9278792f45a8e22cf)
(k 8 5 13 0x61976b104ecfeaf799772122e7597627d86214d91ee7b0b163bacbb09f42b0cbf37116728d95dc4c27d9e09f42bf45d9fed513e3fd1f27e7a29696f34382961ed521e5293b57bf48f89f57bcdb63f40f6f7458d943a9430c5db545d8ec176696ac850e236c37b8852edb6970d5888afa88d515ecf2fa7e6e1b2672446aa7c318853cc9fb64ce9714636dfa21ca36a9b2bb89acc7583f642f36786caec3d8876a87b10ed590acc6a91e1ec45b54d95dc5c22daa8fb6d4a33cc71b231e228f0fb6796663bf42e9622c45543b546a9664458ef31e609fc3d76696a87b3ccf70f679b3e22db4b87598efd0ead50f67d8f7798eb0fd75b5490bcd9eaf0556a8798fb3ad8e5b478610ab513dc453e36c8884111f909a51619ceb57b3d4683))
(k 8 5 12 0xc314eb70c3599747989f0839aa6d8685146146cf5387fce42eb3e421133db0c7b913518a390a944da1426d0a6159b6426c6da0daa6c86da0c1fd362ed07213493a29c9087322e83484729f30c83831cfd3e22e1ce233f538eb4851ec742ac429db621d6622711618db15ec726c4193e2266943acc0eaa76d8875998614e3f106af6399de60eb30d3e29c8b3ad8e30dcb110eb58abd1e1f6af15f3b16444c6dcecd2c3429311f6cf0873485d1f6539a59f2127c61b943f6428f93627e3ce371153b6d6e91)))))))))))
(br 84
(br 106
(br 110
(br 93
(br 73
(br 131
(k 7 5 10 0x9fa3c43e8622e669f9434febeb7129a1895998494ba8726a9595b3c1dcfb2275d9692ba4cbc9690f21e8aa3ca5a04ba2ac5ce530f11a23c95c3eba40c4def3b1562bc95319412ac87cec87a74ee43c256528f12a7f638abb3c6793d87a56561dc91232999572af2987db458d166b23)
(k 8 5 13 0x13f25f374ac246460f218d9e9b9b83b88e55cdecf958978cf4dcae12f70914d89b9b814deecf9583ba3e7efb11e4ac959c43e4e72f43847bde760ee1b5568fb990906d2be7e97a0c3b9ee43a3caa4f48c9193dd1f3b01dcbb3f47cbd031311e44d0624a3fb292144e764a4475153e65e9494d58677130914088dabc94ee4752925236c6dcfcba1025d599134852a0f21651b5d1022cd1a553bd5c919e84fcf29d11a3c95467d5c19f4b0cfa5db66a08357d665e287350c677150f22a85f0aa7733eae26b6d8aa06321dc11cef350ee058d44ab531facc438ee21e864843f07728c978fe535d4acee570f))
(br 87
(k 8 5 13 0x11923255c8dd7091222366e84bdc11b20a54c622c37a356654c46eca08d8ba528320d3c479575151b3d2a62ce3655d1b2749123e46779289d16e479e423db68d8cc3c558319fcaba189111a4aadc20d3ba1cd42545d48c5e36234b111acf14546922ab91c1c8c92a12a7f529454f517468066512e9e40f3372e90f39a344592941cfe10cee950d25052a46a0d6e2344888d9488d4662e83378830512d9068d0ce3dc8bc1ce625a5d3ba555713)
(br 59
(k 8 5 10 0x41c8a9298bbec849f6838b38bcac33c47a749fc5df6092b3d3b4b29697d160e4bc4a89d97cac3fa8b0784c8c95a121453196219e9523d572383853d57231462ae47152c24e8b191c5df64bc8f25f1707dcfe5e8725e426a6b727e4fd1eab89cb416cba4bc8f26891cfd5648c91cac4788f43c4dee13cf71025b8be2065e2ad1f1311e67c8e0e2dd2323a7c81ea3cb0d7e42475215bc4c518cf4acac2431b678a32af1b43821caa4edb49f96f154191347c661f3b)
(k 8 5 10 0x4188d4794b2333f43c4c48d9e48d1e26d0623e26f725e23c23a0d6e1029b1238ba3d9e46c16d1f131ee5a42da367e8343c1c16e2611b1b59889a435d11943acd1616e532524566a46c8aa533f43c1c1551a27e8d8ac65064849e9024fd6e5308794c1c40c651f0f06f45883a6cfe41d0617cdb1f7175883fc4c22b3329bec998c63ec838ac1d6e109a1bdc8dc1cab87f3de7b1322618ef644d614889b3f98efb43851c4c26d9e898a5a469b4ae2efb08f12a7f5b8a1cbd0e23c2ae26959e91710e9b67c1cb72d))))
(br 99
(br 125
(k 7 5 11 0x247250b643c542ae7e4ad4616c1ac44936636dcdc87a48b5cacff8ea145583dd468727eab3b88321d17044a0db643c3c4ce2a92bfcd73b13243851ca4518a31ad0aab07fa1a1e2a07f91a7c2153e8314f918d6ab8384f90e830fe53d730fe9b47b6e2f2d)
(k 8 5 12 0x9dc7d2514144a570915e155064f47727c6f448a54243788fd748fcac7f294ac1c4f52614349cee56276a308d26c87a1821e3f0910a5290f2d51cadfeb311e23506378830f28aa1421506af4f95627e0f34b92d4c9aa328fcbc4a89527e23e32794491927a3ba6b1f2548f2eced2612b47e3a9510e1ad5e8f88725425532838cd272f84bac1273b1124dc8e6e23a52676a38f8851128d07343a8e567c850d5f1722e1c446a3aa4d45272b05b44883a1897a0ca188da0a25f31f84852a8c40a0c9d8874a823e333b419ac519294d63e8908ea163210b19a691f4889dc6427f4b8ca0c8fa7e898a93529a4be533b14697a129595a4e1edb))
(br 91
(br 125
(k 7 5 11 0x133157146a192c4c51c3c19e7199858cce0e24c448933fac48e867469331132736a8e2a28c438c61ad461ad073b03bdecaa4e92523a44ced169387cd4a38fe1433d9389ba4e4ee3a898a89aa3c8310654d3d44a144a5124ea861edb1162868b0f29da0e1e5151375c5ca192d419072aa890954185d51a866b1b)
(br 137
(k 8 5 13 0x4cc83a84428f24f44dcd64f4aa2c3e48b234d222c469fd0a234670d6870ce8d9fc8246c0d70f45cec3f87fa38ff08b9dc3cd6858c84e9ac21e7f1b21eeb27e9da2ceeb30379fe661131f2864e18c1fe7e8f2555e2bc4ce5b1928a18d4555d0a898491d11aaf13a3fa844cc90aa6a69ae771912a4651a474b6c650b3d106398fe4f484d344f676634289d2371d50a261edb166429162148b0773c93b8da2b0f90a8c23e4e13a9fccd422243ba8e3e1cc4f4e68ca155e4b49f88f93a5a28e3e8925a28e3e771d6af84875a3c3991f3f0d6af83aac55884d5c84d05d615eab109abbacaa020c3e52a310e9b8aa8b15e2be3e4967eab7c93f0e6ab10e28e764a53b8ac3e4293)
(k 8 5 13 0x4cc4b6671915e10ea11673b9b935155574dc2bd1fc18832bcab25a789524a8d0e635a167a20c22d1e4f083a985d2ccb0a0e766b8c86b4dc1ae333d2840fe5c4e73f9a8a1948a3abc7d130f14b979192be6e48427a44a2e766310a45a2e214d63facc978a7908852ae5d9e91293063579652ae770ab3d49c943f879498a7090cfcf2931484791690a4caf07729a8b5991d44cecd719878871294a943267494ee7a8b13a45d1e3b92557573509cca09195041de77159aa4e0eeb112284e60d67f27a2531f449cc8c8891ca0db647529050a1cba20cf45b5298f86b20c9ea2e771923e9aa7654d3b9084ecaa8d23a859e9dd6624a2263290a951d5186dcbc36e5f4d1673747e120878c89d3bac446895318a19fcf48ea8dfe2773d1cc2873f439334aaae0f1b)))
(k 7 5 10 0x11d79845c766616c2da7e730859f9fe3611a4096c5292b84a372351bfc3b83bd2d3b9e91f0b6cee6b192332124211622cd68d2a88faaea1c850b3d8d84b27e9312b2309691a371f4ec4291b4684ea0455d02939096c8d85d9da2c5390e18d422125f236a542a8e570f))))
(br 74
(br 146
(br 131
(k 8 5 13 0x2a32d598af43ca8895d46971b678899744ec6797516b305b2ebfd6e22c75d2c43e661ce2643d168709dd2d0e43d16b3093a493a791362be960e68f114d62dc89a1e8e5b25a0cf619da0d76690fe0832329e6b63923444249ad762ac932dc49aecf254636089cfe225ed619daec95b1dee4cc1fe468ba574b2261bc97bfe66b70e220ca3a3641368b3126713f8898637b2a2b0a83232daec5d8bb498ab7986b0d68d59b1e5aa512d2ad922ac9192d799dc919e6af63823ccc833ac4ccea20e968987511b2dccd132eaad6e25a691172c8d23ba1c3895eab0734cc3a8b27f9696d7691)
(k 8 5 15 0xc75d89b7dc447c8c7256bb7f8f933ca599e9b7dc5c899134890f44dca0a348cb45888d6d8a7a1f1155aec7591d49a5ac715622d66cf0f9968ff117969a434a1f115d8931fe87acceb638a31fe0d31187acd9e2f958c718f1f0bb7b87f33c67cb5f71115e638f3908c7938af146fba5c5d3605d4ebac90b3c2edf22ed9e2bc87a75d76126a6490f21d9e0ab89da9cd61f6175c746498e1932324a4431c63a34a231c692683cd8e28d6e5136a94ee6b0bb7f889b967a2763cc47aec91b1c4887c9cc82a396c5c4857650c4c5d93f4b5f711958b717667bec558b775838aa73f4b5f71118eff12f1f28f0daab5d845c9fa2e4b7cd956f133bd1c8f82965a9fb1e2248c8ea3ec733e1e970cf19ea17d8af324166cf8fcf52b1761466d0a5a1c5ccf5b9de1e53d3d4d4528912dcb6146b73bd0448cf7528b750d45ff1b))
(br 158
(br 137
(k 8 5 13 0x1ad2613f75c750a2370796aac28e5a22e3a52c83cfe8e1ff3f5ee36b305996d073f44b968b10828d6d8eb2d275d75261a47f89dc449a49c1c77083843e0e8b278ce692ca34ba9471ca777c8338a46b2f64fe8e1b8396d0e4b44ae5a4127e72c741d55e9155aec3aeba21c87ace3621f213b8bb22c8da460e242b30a2f91337ca5a4ec7588559d7c11634d7dd6919091eca4fd2914748c850710e28652f90d651c349ad0a21c99a2cde0d61050a6f3faccba0fb36d06558873ba4454c8b8795357cab9fc7512b7)
(br 131
(k 8 5 12 0x47ce5094d0cc67548adc96b24252c725a4b50ac948c8c123296493b24c499fc2c9220d73b524ba44a2d6e192ab63bec489110d66327e4ed1145a456e2771f2526b2ad8eeb09f839a1e5659ae8c74a45768639c8b9993ca38e731e5a33e672b34899cfc16d572b12d9595f51e7e59488949291ee50d172b43d761e09aabd572921e968cf4fdce4b66687067b9e57638d834b1c3487557a448796c1f33331cd22c5236391aec21f297588fcb451e5a6f10f4591f2ec96d1ce65927e85958af2844aef72d8d83acae0af2b2e8eba3c7c20c67aace6156671cc16cfe5d2148a3f45737c6c8221463895d66363fc2b92ec791cb48f91f11b232790f31c99a1ecf95c4433e361cc8785775a1c879d68b2793f27e31cae43d175d95ca4d2b3)
(k 8 5 13 0x999335db9c037b3e5ab319e73aedff1b2371106b08b2e9118d8826fac84299c2ea2cd248c912ae46d6729055a464285648a1c8c7eacc2ae461a567116395746c8dc8475887678459a567111668dbf5770f08e8ab91bdc9d90e67bae2212948d74574ce72872c768227f5995acc3c99eeb282949f239444d767e1472363b6e1e1d6ab156b33fc41956225410413f93b2dbfd66b70ce09131c3d461bcac88555d04ff59b3e371f05db3eae25eb71d622d9e72c743956f2912e67bf61e3accf21efd19ea12572d8d829258a1cee3acf933d36bb1064cc99d3c44cfdb6558893ad0ec714f978a3be51d44ade22fb)))
(br 164
(br 131
(k 8 5 12 0xaca2c0d74b91abc12e8d59847de72755827f3bacace52c913f4593f2bd5624c93a2df644c348fb319ac9fa26b375adc46857bac4ae2e4ae46b33785b2cc4ec7e1d4df2924e3ac25e627f3b1119dc8c2129396e46f312f42411e799dc4656eb498f315e295098fc8cac92da5a7e5b5092b29dace3f2b55b1c999433dc9e4fd4a2134310e3194b3314b55267419785b18eaad64678cfb9ccc33c6798ef6a50eb4988f55c26564a44d6db4312f19f4b39ccc0b73396bfc33d660cf599a44ccc7092e8978ffb69a47fa5f0939cae2e1dc5ec8f958afaf75d97c4529077499572d899332949a873d3c4db3d3599ca431c67ccdfe08f2cd1a4f19f2bca87f4a431cf252cff5f1626397d4b2d08d9a83a9cc499575d638b33fc2646bb)
(k 8 5 12 0x63bac0bf2d528a55dcac79826d8e5d8c72ee46a54d656ff28e0eb13d6e4bca5cad7677948bb12b2c58f2333c93a965afb13b21c9da958e7b8125265da965618e9b12b63cfc3797667891aeccf4d8c72dc75858aecc79fa1cee69256574a799f2b998458b13baec48d56c79fa95f7111b614edb12faebacea20c45d46b35b848db623d6317166872ac918eb3b84391747bae23511233ddb656541799431275d759d426a47bae2e1dc49bfc7b8937fa8c31a6aeb91aee57090415582ccd72d958969cea51462ae7f9f92f75c244a5271fe55c854a2428b9f84393d2748529759dd6e106b72524fe5e51d2125f2d26a1c91a4248d4196ac41d6ab91c249688f6d9262767714a59a350e11f3f55cad7713))
(k 5 5 7 0x888446368b87cac878e221e8b34c1c7ca3613f8e9f3133b875a1c0b67110e7555a460eb7))))
(br 80
(br 97
(br 135
(br 158
(k 8 5 12 0x39cac8b0959a50ef909dc1d165f25626b2b3392b22d2e20e8b19d6641cf72565999c4de6a811e6769322227f1da2a241e6564866e242a59e44451648b0e6fa2b3c44cb3948b353945448692534567a3467829e5f3f7d8f76d89b9e656252ac92925cac1fb6c51837cadf2256a344a9c90bdc27f2b2268acfab844c6c90bdc2d8674991b5852f3711d27a0e76752460cf2713f8ea2d12474897b8911198987f9f2790b6db41a24535fe22cb6a8e565f2b91d22495966875392b117370de33a9d9e85)
(k 8 5 14 0x27e8906d9e4eb292522763de377f9ac1c22e6e4e879544226269d94a232b0730a72fa144e9e4824ac5f09fa575543b3c4fd0e554f2932568393f67a368d12e33c973c86722a53a5e9e29ce67511329c89caeaa07949c4c9a867d567e33cfb95a1eda9d0e2439354689d3989315c17cae17d0749a1c13a71aab3cba8b3484ee669d166db097a766a29c894282ea74a1acccfa5cfe3b19045a1cbe117191f70711641d2b88c552625c58c8ccfdf68d935446568720e8b679132cc91966a71023dcde83919b2b3d1a09743961679a444c83e54d227f198ed5d3a4749fc1ceb25))
(br 123
(k 7 5 11 0x44a473d08548cfc919471509d0914bc86361f287136b6b3d1d27e26df291236221161e7214d93fb69a4175f25867e918ac9424a778a81be42429dc4faadf23cc92a6648d8410aab7ccf45591d9993d48a267f1315624a933488d11621d36699991b44c9fa527510a22c55cfe273d11a08e8b136757c8ab0eafb9fc952307)
(br 137
(k 7 5 10 0x2254eff11d27aff44cfc0f337975660be5d27e7facc93be63217cff3cc8524cee3fc9f46c1c53e0e29f7cc9c164832788524d3f3f8393f4cc378f91be6e8e9112868ecf50b450f99ea45128b23648c428793abe49992395a25fea3)
(k 8 5 14 0x1150269bcd229c6f29253cad2e59c645391224e2a09129a1ca289bdde7acf27afd4540b6cf13d7eab27534c640e2790a797b6e33274b893a4621e232f518a72332f09ea6e5b2450ecf14e928870ba92a459f2b05bacada9295724448bf67b3f8dbec8c88ecbcf3959214749ecae6604acd349123257988997974678134d349495e64650a794591d29633c53d2e47190cf918908ea9b99c946794e48e3b2b519354ac518519a6da25c6348434cb54f191355184b9d44ba4643258dbfc49891458cf116479984d6ff558d84448cd26675924a0ba974445b450929768e959254589589192a2e66245258da1e7a274799154950e8b09d24a7524a917d892a747912b4ecbe5d45cfc3cd16245f64949b1e68b9ac9e5f07))))
(br 91
(br 141
(k 8 5 13 0x1673594c3c4bd1f13a88cfd131310e89c1c5981ccdba6bac2eacd0a226ab13329dd6730bab3438b3418db085a6aab3f1d659cdc0e68742a9c82226b32424845d51966175b68711359935252b353a347da0e17c53acd1a8334c64166cf878757f9212cc59bfe9e2763fd664859e226b31caa336eda698c8b344c89a460f2510f3ee529f888c4c4650a11d899ce7f0f6d818d22ab8396d44d0f22644ce62267f226ab10e7342cfc488429fc42a9e1f217589098c449dc1fc8f90a63a992554dfea3678539a417c43a26539cc9244c7fa9c824ecff8ea141051a41d0a1ff1d44975673d)
(br 117
(k 8 5 13 0x2530724e4fc2ce974f8b8711dc4883cd95432cb4b3fd3e1e83c941ce6628d4e26e99a96697c96d29caca7af99383999e499c61e05f9e87f8b9e5f622294a1e0e49c9ec843ee7b1d14dcc4e89491145692878384466694c1c94db44bd338e89d94d541fd5f3d89d7451a222cca38b80ff173ca8df60fe9d2340fe792233faaa24469554953a4963a7715f4bd0e5988728c7f3c95f3d899130ef3f266085438f311297259f9cc8a93d44e5213a6992ace0f47)
(k 8 5 12 0x9d1661fea5c5d12a30919f93d5191d5796d2529687cd844b546898f92928e675524247e522cd1a242913acf6ba2444467e51a249fc1e8eab13e93879418cf0b60bb3567912930871e5f221c3f9e512838791722e0be7fa3c5442889cf4318ee932ebe546fb14624e7f8c8998ff3d4661e4943f8630c67f57cf421ce7198991322ea3119235ca1cc349fd3b0f5991f44c51e263ed47939fc8f9197da8c898fe4e93f25313107193cc3d12db)))
(k 7 5 9 0x175253fc2e84089a5d45c3cf313720f3d99892a0e8d3f88c91945cee1f1b045bfc95a3b3d42895bcc79abc24a6722e570f11d4652b8789ea7e8b7fc6cbb2110f9590f8d90a0ce3cc8622c9a692150246c958f34592310f0f8d9a51aa3)))
(br 68
(br 158
(br 97
(k 8 5 13 0x31c8724f1d5392b24629d3796b1cf746c29e8a4bca71f29116cfe22fb1378e83e50b4b18efb25b1b8cbfc7fada2572919eabc468a18ef71ef6d2524fe2345ad91916c8c92ec727e63835c66676d26688d14be25b3325af726631dff1918e16c229ad0b112771b41c1c36d4e3fd224fc9f1f233a45ee3e427d373ccfc3fc6f499112231d1674342ccc9f89f7c93f474a2cb5fe5b25a444ba91458215567da56174857ca7c959f2a6bfd461bc7725a9d9117c96c4fd11a2a344f8b6222f937a14ff1328220e4eeae54d07113338a681c0956321b74126a36e83578e8639d49598f2f24f57948a286dc4ed21ca9fc4eaf1d09fd5e3a4ec5390755e7651c0c650a4ad194dc4a4aa8d11d8ca16230f)
(br 99
(k 8 5 13 0x8ebec5153328b633c855d1e7e46646247490a304798db73f91a9c9188f123af99d3f6d8fd41cddf626e2451d9fb6caf841a467efb7bc4410a834f842a0c1e6761bd06937588348d660b31fa5c6f0de8322247dd61e6465f55c1c4d91d9592d4651d7dbfc575064767656cb6156731ac0ab232d99c9188355cfd6604cdf2834392923b5b55cedf611a8c88342cec48a47111064789b906939792f48e225513788848935b0dfe3f3f047c4441a4caa42bddb70f)
(k 8 5 12 0x46c19e56a30ff28b0f9582da8d0f8da9c22e1e27f471119f97e0e47c5b50a52d378fc3db60a74650a14e8b49c3c979224a497be5b711116445b71d7d8969fc88c7c99bfc444aa0f2932e851a450af911d2a88b11f93d1c9a19c2aa3a106559ba2d0adb08e8a4c44aa22e8e79758552231f21e856d94723b0f23a93bac88a3aa3a2d573f898ad9dc51956e7053c3eda8d0ab8ea328510e4dd164748756c8ea231355829e531f445673f1222442533f8fdb488891419173708e955ce4750b1387b6e36b7)))
(br 97
(k 8 5 12 0x13f3f87f63bec46c969dcfe144f963bfc3f91b7da1c2925d7f94e0d6ff12e53bec7d91b7f96eae41e6641c4d8d61ad02ff63cbc939273f8a4a158edb020a9cb65566649d3f0ab4467e25b5f37837a0f2725a88cfd3f334586dadcf326e6dc6d3310a9688599d7cff16e2ccee446aa45533968771b685a6cfcff1319e979f655d637f895a3697bfcbe127091264b63a750ea85538852222166695a4e9f10e4251b95cbc53656ff89a8c518a33f8519fe762acf99a90904d33a940e2db9f82da1c40a8c9fa9a7cb6c9b3514a89ca41bd4b5549897d56230f)
(br 99
(k 8 5 13 0x53cac499fe3fe76f31352960e24e12eb08541bec091c1eda5d2f88ea1506ab10f5990710f3f0aabe53b7e93b839e5d610e9b10e8ea0df624c3fcce3cd9c1ad273b79d2c1ff3b4195509a5567e1276784d248f8fd42527370aa526128aa0dd72f24614a84cacab29c8e9563fe768379840a9c338bea57da8c878ab14b4d1f7492688790f9fc76224ad3f2764ed0284bcc556da29aa50a647db66e1551541c3d264fc268ebaac249f93fb0c3e3edb)
(k 8 5 14 0x9311aa30a35589f83c975468b12745933479111117e8fd47a2e7eaba38a3146ab0de7fa147ca4cd6444a725a4b496d55f2a57d89fc9c49ccc11f33398ee8896d9dd24518a355cd4498772927324cf20e6795894922f09518fc4cc38ceeaa4dc67a6e4f137599be922148d9a9add61b4526667912f4ce12a326610b33279cc3a842c3c1ce663f93cf243c0e28527cce123f05d429ac7e8fd8987ed242ae4e3f67f17292fb26a3e147272ab333f5cf476d8558b129a0c74d53a8dcf0925e2c66a1113cd55164448b2356643c446ab1355cfc10b0f52855947aa897a8e9ae784b6e36b7))))
(br 146
(br 123
(k 8 5 13 0x692829321e88d3c9f8de22c9f28e3ec8b9f9fe2622dfe770de1cc8b3ee7e4ee6b071b64469ea72424ce3a25c48be4a4aeea1b3c485226d28690a96224ec3494d48ccca4a773583a6c4890f2429da95061f255a445592f4ec8f22c48a1f3f41c1c7d91e3792145a6e222ad070da43c8f83a0c2b8de3186f95a6d26236529bc8e93b4984337867a4d568f2424886d4841d5872f27890a94de4d52f87a0ceebb0479dc9b08f3b92627c8fabc1d6d2a8ab0fe930de7748891855498938392355a6d4ac7)
(br 109
(k 6 5 9 0xc79da3e1a62214b2f2c33f24e107619fb0c8fade26f91364652e07f99c656e232a509b9987553c458efb11648cb710ec74792b31c2948ac66ca8325623b1129acd2627449b1e3f0f)
(br 137
(k 8 5 11 0xee8f2cc24d0625aa505d458a5419a42ccb227e96938c88f22c27437a2d66691f220cb32aa4e0e0419fc3ceb1d645c1c2ac48cfd1675d1c2ce823fe431b3badc4feca5943a96e1e13a3e43fe5aa54192d24d67190918d9dcfe41c49a7e1be563b93343e0e21f074eacd16c311e52d6111f0727eff418ff0fe2654a83091619565b9688b11659a5a11643d867f19036a454e0de872ad1f2b10e3f966106872ad1f07888814ac0ff21a06324fe0e8307f83acd261d46924420c9e978814790c528a2c45f2879bceebb)
(br 144
(k 6 5 11 0x5862e09bbdd86222c2c78fbe441814b199db1d2b5992b6184dccd2b5d80ee97a6b0c41aec8c867c654d3483b9367f52ace36ff1768885bac7415851f75859ade370f)
(k 8 5 12 0x47d3f09b9d89faeccf3b89fc5526fb14a1673f6481273f75acd6e20d7707067c666aab8599d73f8fc3c31c39cfc30cee49a7df648c63c7e1e0c74f9544989f5ba960e504618a523a5d3f8c34fbec27c75a4d8e24d77074d9e433d2644499b3c20e67074582da4c3ee664d5266b75824cd68308cced06ff27e20d1f2c64fcba4acf293838912669b2c33f1064cd3e49c1e22eb6384fc21c452efb0a563a3aff24e1ac936383c9173f0d6c741c1c5165626b19b28839ac95a9e230f6185714e911028f09307340b3cae3b84313383adc948ffb2a4d1e5d24645df626ca58889b2950e256930939590c4ea6cba6f075a1e87264e6918eb49843c44a9a4c529ac7f92b83b0d367910e4e893246752184998c2450e499144762281368ff45c4b5332352a0d772f)))))
(br 93
(k 8 5 12 0x29c2a721738812424ee1eab2426f3ba0c1faff1ff3b41841a94849e429e1227e8387b6dce9911b888990de41c6f3bd2cf214f173e4968e78d8831e44adf32d19e52c6c9aff90a6c3ba42358430de3e50723decea8b23a4c84123b23558692653a8f04d8a7aa8b6b239d130ee1cdd6679363a06f20e9e9b3a8b321ea4a7e831072f045df26f4d934484998cea19bd663fc27c44e541b9c41ca5c3c75a1e37a2b434190f41c87c6d6643c37a1e47899dd4a8718630e5223d562ac43d664d4e73fc8e834391d2268384ecee1e43c7395d5452b0cf222b2f11e39cfc1672b88c3db693)
(br 99
(k 8 5 11 0x8583a7c27c7fb0cfe9b096e04a6a946a29b17106f32564ad36c3106ab26c8416d3e266761069b11e52899c453e6b75883a6ca761cbc444d661841dfc7779841cbc2ecec479064465717212f375899a6c831074b186999fdf68712e4f8f98f87cc7c852b81fd0d153f89713e5b0fe4fa150613e8313b75bcc4bcaa428eb88ccc529327f4784fc4427d071f08126a154edb18650c9d8b395b0e1e48435b0dfe49c939acab2121e4777fcac979159092f9592f838a5a0dff3b7989d9ac9dc1c4ee3e870797ec84295fa84895ced098acbdd615653c9c4bbcc47c3db693)
(br 97
(k 8 5 11 0x8553853cb5069d10e3fe429b14e10741cb53a939cc4fc9face263ec7d8fb7ca9e4e3fc728ff4dacc44536cf13f27e9f898ff909b6a58d9fc08727cfd661497eb3de64fc4fe67131065562644eda7e93e0e28e20e933f7fa2c4192b20f332ccba29c9fbf44dcce5e46c33c9b3b1372725629e36ff9092314f3f6da5c24db644e0e14b11279fe33c4ed3a44507459ac2e91612f6d2790a36e227f1134e85d52c94a0f1336eda2744e97437a5713aaa4d66059c4cb64baca934454f0f)
(k 8 5 11 0x2364cc9ac6cba126a521e2928b2ed56966f06d5390f16c6b2113f45849a770f3593b21e732428b5587f21e54cde42a741bd3a3fd3b2ea2c4389d4588b41aae360f23596cab07f9987f1e45299d1b87a0c0ba6946e1e27c4fa3e668b7d9134843e444ce67f47ccc3f9154585d1fc22e766b47c3db627642a7487a222770f35a2c1acba930866d843ab84590c2d9cc9e1cc99c443ca4c24cbb3b35a3c878db2d91712737358484e6e727f118da9dd6b7)))))))))
(br 146
(br 97
(br 56
(br 100
(k 7 5 11 0x3e44a61e36443a5ca0afe263510e9391b17f1359bcc25d279689590c63a7c5fa6c8dbecabaa3276cc1c10f2f9d8698d8a38795749ca71dc0ee56bf89833877365162fd47137c9130ff4ba464628c4ad0ebf05b219139392b07ec72fd367d13625c7fa6c8691839d44d94628e360797c9667724659cacbf8989b2261ac45d4d7eb387891c3c4393e48cbc4fafc2b92d5f84348a8e0e85)
(br 114
(k 7 5 10 0x4fbe45f87719e9b9188b1a65fa1e262cccf1367987dfc6d9ee9da324ec87598f767c6c7f8428bfa4a74ff59adc07726a5d360a6695f91343e961f212f13af886bec7ca56a5c4e766912e268919f217e697b90c8f113e85114d899ee55dfef90ff2970f5fb3d0aa3)
(br 131
(k 8 5 14 0xa39d90e8524627cf7638c72fc5fbecbb7cd5c204fa3dd2f0bb51c8cf3a792322d660a7d1def3328a3ee4e13b334dcbe1a4b491a274529e55489d84faa2ccdf218e9f48c97bec4cd7e215469b46c8ba989b09726e4e63cbc7b8a14394645b3c3dd277cafe764f136518750bb1186827ceb297ca4425349878a2b1c67a930f9784f9f467a854610c4fa6c4da0428ce68505d3ea2d7f2b1264388b2461e22cfb2767bc4d062daf70353eada8b4b8fb21e855f93b292525294fcbc42afdfb3f)
(k 8 5 13 0xcf1619f9471b19e1f643112969182ea5e7e3e497c8e1a28c0cef9639a61fe7e85889232329fa42cf8dbec5187726ecf0ea2ad0aa38689fbcc598de5f9334bc67a3a26d2337318bf0ef239f8772c2f9137a88fbbacfefe8588bdc339e63e56e1164ebe4598ee3cca349e575f3f92b15f51c8e5e045bf4ea431eeb3121699ee938b728e96f95f8699073b08336bcc8c9197d8f9142853ba1c2cde614222d0f4b48d0aab12b584861ef2d79a5c465f6284ee233113ee760eeb7af9565f04f428ea7987c9d436bcd060b6f34b9fc4bc42d95fa5bafe7f130d28981fd36cf0ab33d37237b84db3d0e4852b2a23ecbfb2cfe220ba24d164b1299ab3cb2a9e10f4f0695fb3c82525612ecfdfa2434f2fc45851227294eacd6f0f))))
(br 80
(br 108
(k 8 5 13 0x27f077b90e1bca6a04baf31f6838f75f833c1d9e20ef943a8c2de3a3cc453ea74458b34394628cd34644382fa1e7e67c6df62cc8e9062f88121c8eacd173f0d39fbec2868b1165f9fbe62623622e7ee113f45946f9838bf29233d165d2264757e53921678e446d2316645cfe3a811355f907a88fb9f8cf44e36236cf45b861e13d9188ed459e90c3c525669fc4c22e7f0712383be5ee8513f8a89597496a8d2e2fc43bcc0e7273ea8ca8a5248c64519c31b7d8917b8f716e774bc4296e12efd2dc9f3f10e5183dc5d21a8d2ebf8987bc8c8e90e4db3c4a57e4b8831266726a979fbf45fade1e09b13d467d25a7b8a3a9a4446c26d7e10abf51d8c9d7ecac27c833cdf62457610a25d7efb0fa585837091315d225b7ecfe0e75)
(k 8 5 13 0x9dcfc27f61a5c6c214b35fc449f9235182ad9e33e9f3f4281dd22f38abdc9f9234ad3f88bec5f8856d859bf6564ec2fd2e7507ea5d7ef32dc19d0e10e753b8fd95845d846d5fa167f13046a9c49a92759f895a9c918bf9486da481ecd51b29618a2e56cf091d26568d1239aa9612b3dcdb352564dc8e92755193f5b8a4bdc5f8f7519234d95c454ae539155f8459235195c1ce7ea79597c458bf9f94995b3d0b0f16e7b95b0634d8d44895c339ee27c7ebed0e28c3b9f68da1e5275236236a33de4621e6722c4191622d0ef7a4a166a0574dd8c67c6c5f842afe1e8d9cc3f50a8b11a42867a144691ea227a33c571ad7c67c8c4de0ec633e36a3958f70f77d9cc55a1e5724c4d4ea4ed6e44c9dafb4942bf67f07))
(br 62
(br 81
(br 108
(k 7 5 11 0x20e3ee4222e1b2f1f279b3c4ac58627151ee7d9166388b2fa965e0bf0d1ee434fb4c3e483b1e5a294751e65b27691a32694d893a432f0ba13cbe3fa7df64bc7525b0744c408e607c3fdec9f3496112cbaf395a5cb48a0a77278a84dc9df2214734cdee3dc73276f924e4a431abcae0e2042d92b219d4515f22062a8b21626bf)
(br 114
(k 8 5 13 0x4d51925a1fe56446322272f3dcee871c243a149d8439fdf64ec43d040d7234fd24ab2fdee2ac91d2494dfdfe16c7d9ee3fcf74590c228afc64d2851f621e1f4b1f67bcecbf150b62fd2f0698abdc1e62aff25e5fc4e5a043cad370f44e2244c959fe769725a1fe2a21d3b267118983c9569f4cc9da67137b8774b5fef910e3185b2ae922c6a0cac2fe56478888708a3f21425c8a25d0e697b8630c7492468dcb5fecf)
(k 8 5 12 0x8dbf444cb62fa9c3b91b26cd21a54f4d1ee8692b4be2617d491361e6564acbf1187c8c7ba5a08b3ce57618884124e7bde6771505ba488b2ae227bb3c959330b67519e2da16921e6451512ae56cf8885f1ee4ce52bf05f7e9d44593533845ccc45c6cbecf9dc1c41c83bec438d33ec8d528fc1c895c1d0e5f9786921c8d3f83f244878790f3848710eab05f21cf20be873bd247daa62ac877ccb417cfb1f6d3978ff3bbf84391a7f2928085f7dcbc3cc3e96b1)))
(br 66
(br 131
(k 7 5 11 0x873ec458a54fe82245f2fd22613ef37ba0c3f50e3cd3e6f1164ad3f1c893cae824fc5050e95bf4d2bf1ee2fc2acaef731d3e266bf3dc6397e5b4d949292fd27e41b64888ab16d9f0f45b843fcce379664ecf305787aad3a0d70f156f743ac43ed3e122b113abf55843cfc12d48aad62738d84f666b32669b1569f63923113a4aac910794be921b26b59a6e1ec9)
(k 8 5 13 0x1270ab93be470bec10ed313eab3b88b5f88b13eab7c8e113e877d8db1161066d4fb8426e66cf116869f23ca1c2e90eab7b82cd56911b6156cf72a6c8b87dfc0b73f7092f1c32713e6c93b70cfd1627f1529464b1df615652667137f88b1169fb8433d3f70d5c9592b978919f8cf4e83867e5b45b661efd2229d93b156915889f1165b6c8ab1b29f0c616cd29b0d94fcfcda1572b1fec71192fe26f7598a8a767f2224f83bd45eed95293f1ee6f67bcc599f60f7a0b94a548d3e3f69e0a69fd66c9156e57f87fb959e1fec91925898c37936e11237d8797b859a6e1e87166648b31bc59a7562ab09b3ecb67bb3eae4cc9b18cf71ee458f74db848994d908fb9fbcc378f74de1a1f6d313a5b9fa1c7da1a3dcdecf6c8b0cfc45682f3121a08a0cfe270d10db0bde771b))
(br 121
(br 46
(k 8 5 12 0x14b20f2716670a2c9992189855a6d62f710e6794b5993e385161fc3fb252f3f136458a3c6c297479fa2d666788b16c2d9367f0fec94b87f0b63fa6c64a5c67bf458c54d33b1fe8992144d6649cc78382fdee0ff3f27ebf4bc4c3fc55c207f468f74dacd632d01fa447b9139f9fec255692137072cd63110b634d3e20e4729221cee8396d164444469b1912b97c1c95bf44be2a4be5622c533de0f3f08b7b88b2b72b1533ad847da567f9fc4d2ed9)
(k 7 5 12 0x1331ee9fc4c99c1c899664ce0ec90d30daf74dac4838e60775992b9fc4d157084696c3ba922fd665516648536a558cb425d4f9f89b25c4d95c26e2a599fc4bd365f96683b2446d334da4eb13488d20e3dd2e750da599fc5f9664ce0ec90f734d36b13bcec3dcfe1fd7e53c4bafc8e2fd631120e1eeb3a489b24e3debe7f22b2f9088dc4c4588b52b4c97a5e561dc9753c25e0ea7b267ed9))
(k 7 5 9 0xff2670713383a272d03b976264be0f3b04bcfe2625c89a2e0e12f12e4ccb7619fc4e5a25c83a6c8989b83a2a753bb8412e879486a22d2b2569706b95c3c25e7efb9792912e4cd172b03aa6e570f22a4ba7efb5f93b3e416d2e3e5161f28b31899a5d0e5d08b9585913b4bd248aa77619fb8626d9))))
(k 7 5 11 0x3f9d410e4f1fc6a5393a67226589135388b2c60eb70f79f81d49e6d13b7bd3ca615627c4f9fc8313091a6bdcee3de0e44421d138d8d99594d4e21c49879cbd074396c19ccf7baac8790720ee197872aadef6b10e384cfb298d3685087add6611ab72361072196bcd4a20e21e8dadd668d6484b88d9a44ecd2cf4d91aa372859adc5b89d8384ea5e9b2cd0713a274feb179cecb301))))
(br 95
(br 121
(br 110
(k 8 5 13 0x14b97c34f713625699a6deecf0d3072412b93e5165e4543e95157cd70795a8c8b92b7b8f74cdfe7726625ca0a8e0e13f95c4c95c1c2c6568aa0f4720e28cab89d05ef2d10d8392b26a8341c83bac1dd627fccd2e3fda64ac3e94a771021fe7935a154625c33e669090a9b21a368b1266968314135aca294eea37bcec2947f0da831329d92d2f73f4848e9ff33559ddee3fd3b69827ec66b29e2773f4ceca777584fc550713f0d29db2cec4e9473bbad2e14135c3469a671d21a90a949693310a450d69f239f5471f0d21b68f20ea9a6cfa0b69d23ed352841077a395c28b538388f89a2a7d558eb34d32af)
(br 88
(k 8 5 13 0x13b28a9923e968db9f98e0b68357a94438dba3836bec479dc45d668a84c9b4a57da0f2d0995989941ced8e4344f88536c544f85b1f6889ad0e26c439accea569859cb441cec444c7838639dd662142668e7736aac4862234a6dee2742658e3fc1c699b6a5579f420e7d638f709bb0a5e423847d8a8ab1cc7720f470ee3ecd2979f84b9dc7091d1dd2e7f0e18a8ab83a14529152958e174a57d839b1c42cce0e7db88598773eb1c0fb31a162ad325d0e34c8fd1c15434ea61dd331fb08410d34713634e5e67a49f4da95)
(br 100
(k 7 5 10 0x26c4b8ee10f2b349491d6519a50a7110e1069d1d71f10e69b68b347c26d2e8f91f439d49f8774b9fdc2950fe1ac4caad8e10796a5443536af5999e31d5315e1073f13a2763ea4cccd30d09d92e7f134b91f0e74713ba9c1dd67d)
(k 8 5 13 0x1dc2ce567fa2b2d10647cec8691127e2a51c31c638fe5e6b52b4c2ce3a0daab47888ccca0c853648490c44559dd3ef71561a53222b2d267114f84fc1ca53aa8c6d87d9b699a9a8220e990b38ea1cd67f13e4cd0e20c87348ee26cdb2d8a527c36d0e5b0b683358db2948e8db4ccd2873fa5c4d887698870f7409b40e74751c1d0a0e64386d40a14fe27c4fc5421d370704fcce0e9f9b6973aa847b8f74190e20c87a584dd8c872774b83844d33b2d1c9d896b721e2a2cc4caac41c7b9b55659d1e7e29707282b1c544c8d343899418f752d15295474705d43a5cea2cc9990f1520e578db9fd4c43d0443a5cfe95))))
(br 109
(k 8 5 12 0x2956259859cb457a5459a85fb17058c5d1e296a2cbea633c3f98f470cf70a84711151fe4e23d8e63a18285023f92ee112e07f9dc55114a8a511f153eac666fb11e23c369ba853585bd6cae0d212ae1a0d259e16ebbd046b41833d56fd0fe0e26e9ad1650adc1f62227ea5132dd8fa0ea64bc2ddc2a114a18cb79ac7c22d0e4c8b7508a4a1c974a84a92f25e530fa4a9cd0acf7284ba556311998579ac9d1324e91d42adc5463a1a6561ad560693fa74955bb944443ed5d322547f5bac5670f057a7ef925d1e149a3a14216f225ec29921e5292e8f23e214a4bf68e4ba541fdf6409664ba85c215e4f87f2be8e990e643caf52a3c398f9384734788a9fc4fc9957be68e1fc419a52e955881037bb29333f16e20c9993c7c3e8bb1cd7b28e9ecfd1eaf1298f92f2949957c3dbb13)
(br 117
(br 110
(k 7 5 10 0x7e0f29951835a26a3a9a7c28e8e2a6432764e28e3eab137116692988b59d471473b35947022e6677a3b6626b713254c2af533bd244c93a1a51d45b656f0f25e52897aa66b1419fb64a088b51ced6e15caf2a628e1a47ce741558a34fc419569d0e239d5c5193597c7c9993f9789ea0c3ea8e8e1ac710e3450428fcc628d324fe527da9b653f07)
(k 8 5 12 0x9fcbc4293f89b4c50d161c4b283ed861b334c92b2571921b3f23aa1c9d1e54c8b51b3c4591e43ca793af90e71d388478714c9552aab0d388867a74a31453ac44a3c55f628d4b4fe0e41d4234c8f037d1da71109d4c91e34d4647451d1e3f0d0d34c839b3d1e4654751bec9f8214e73307331a8e8e49c938a394cad3fa9c1cfa9f04fcfe0e23c9d10a8aa2e1e20f4521f1d50adc2dca093fb4c750a2dc87a0e43c43c1e926913e27e0e4d49ad5d3b27e3ee2687d24d24fcd927e3a85388abd1ccf10f3b20e4ed6f6d19e4068e49e762033f26aa38fc752a20cab839bf68eab23e2148f4ea7c8995667c3c9582cef6699d9490e7415589fd1c154e75727a99c7c4bc8618d2939a7ed94fc1cfac9))
(br 105
(k 8 5 13 0x6ea96596429fa650d1110e24ab65321b28f86cbc13f7cb644cac68e294226d94cbe42951e4a5333f97bec99a5627e8a899a1e2250899088be5b27538d1c264b11f8f90f988b64e250cbdf623c7ca56519429712e28cfb06d429ccfa23d4247dbb4789a7c4586c976574c8a527d462c45153f4389fa3a94a193e18f471769513a43843aed2a10e6b3eb65f252a643e94a4fa8df7170853e84ed0a576e81c692fb4f9151573753a9f25a70a951e2264ee2e7c9f41a50e26cde7ca543ecee8b820e3eb34ab8444d179684ea2e3e28a57294b104b4ea5e76dd4cbfc4186e9dd1e5144eccc5989d6e9ad169d88351c266556e80e2f94eb75b28b8989d2c458c5458a95f6b7)
(br 137
(br 85
(k 8 5 13 0x1f2485c215ef958a3c3fe3e57a642825b9f8f711e2bd32b1908b123f1d99a549095e23cda3dd0add0ae2ce662661e2ed2147dba7115e7088b9f2b14791f5185d3885da3ca30e2851471f6e88f21436b85428109d2de2a41c266427ea75160da6ea3c58a65760de3baec2c50a7313250873429b4599ba2088f5291604aac50b0739ccc2c5321ba7714a9947c85ee1f54b394dd12b7b8dd4fa654641c0d5628f514fd16255dba9957d1c47a2a1024ea1566146757c859a2a5510f59d4c545ee1ef5116e42a75671d1ee0aa8b4ebe4e22828b1f2a0a3d4511e28c1670d4aea2a08992bbdd0b1d6e822c834c858be51e550995982cd325736b852ad9)
(k 7 5 10 0xb727c2650e4fa5c4e93e255325bbe44593222e0e41c58a1495916997f9072be2e09a274ee23a4d274e20ff474aa2d6eb310a14ae112ac911f6492c528a5408f726412dee819d95dfe0fefb0ba454ea8b08537516d95b92b256dd0777d88125ce2754fa8c478b31c5320d250b8441c8ba551eb17f8711153e8694a86cc54dd70a3c4468e0d3474a9117084be7e8bd84956ca650ebb))
(br 125
(br 81
(k 7 5 10 0x63be4255f2c92944cdc241c839f27564bfc1f62a528394fa6b3648a8e8a132422cead97caac528a522c4ee9649c767fa38215927135adc529490a6d93a93525ae518ed92222965a2972d729332d74b22ec76c9d4fa9f)
(br 153
(k 8 5 12 0x25e9f132e103fcd2e14392d4ece15b85b4fc1c0fa7531c543e8734a91520438ced920c685115439429509f4785b429f450a568a9c5b2cf0a5ab907132637f87d0de7507139a1c34a3c4cb859ebb25e1c2a545455d3b0db533489958c1dfe4bc88d4c2d9b51518ea54f88b08397517530d2631071fa856ca744a8953186927ce27312b3487d4f838a2d928f67a6c43d0a43d6e55c45cec45a860e0fa1f59e3f4f84786320e369cd0a9520e4551e13aa3c1ca3c550a7d5884ad0ac92963aab)
(k 8 5 12 0x13ecf11767aec33c93a7dfa1c2870da9f33d1e3308fa39363f57610b3f6798c1f62a51ccf4faac41c4320e9f638cf1b2c74d9071b24765f8f13b13ed983cfd1622ed9294254a54d8ababa65761ac25cfa3652acf10f6799233c3693a9f2ae0e7103fa6c51d11b6a8aab8386c93a4593f55c3d9e8539d4c8a8a51fd3622d0e3dc6caec4790a8b679490fc22e228119e18eb18ad1d5622a7caacb713f8b8b787836c5db2cf5083f90e0fe7bb659e9b18e3e5b2ab1b252cb7505f23e62a8b3882c4fac719e1a5ee9b0b73253f7c83ea1440822a15b25d2da5b5c33f3dd9e8b09ab3db21631109512b177cb6532bb318ab045d1e7d58c541f562f90d929311428bb4788f10f55a14fa43c87a2ad938b3ce743)))
(k 8 5 16 0x42a762c51796b1c0c7559cc13aab39d4c459a44eac50a25d3245c31b3d4610b511163f8d9368c74288734863c5c2c65aff14645b3c63aacfb610d92c4639546942947494a822d46cf1f2ab508214fa21cd2c908b4c87f1464cd165d67b64e3070d956d331f86328e2e28dfe11655975410aa2653a3661a4fd192db2916d94d4cba6967c3c5b60e1b3411b2711c2348a0cb54aa312920ef9475b296a659e22c968a54aa8dfef714a5162a29556444a13744cb659e27e47ac43e8a58acbc4aaac5b5ca4ec86c565ecf83859ac42acb1729498acb44769e558a370a85fe2ac2766936566cf1c2fd06cac4e68f0ff5895320eb39d858c3e2208b59b3c33d670f6ca644ca1e27650b85fe0d27f12a364fa991b23189221ad943cfe750e11f5ca7ba059e36433d1d3ea3c8391d2e9b29555a8e56bb)))))))
(br 93
(br 131
(br 88
(k 8 5 14 0x6c9f43993b5b8b32dc4cca54a8591dcfa8788839add5e23c0ef17479541bb1747a05268d22621f3f49837647452762e1643186343b753615e5198c2194628d772771b3488697c8f3ba1cfa790a55b93551c8dd34c61feb32753228eb70da40a4c4a87323c8a7c877518b736cb4394a0cfca509fd1d6e914a8fb1106da390f91b650e52ca30ffa38999fd8c578ff96c8c2556e3fd0e48d271316e6c86cd465b1b8b8910b3469454fd4a1a4349231b2cc04468775186d5bb742dd22369170da23dee4d4d933a1cb334a542ccc61b48ba8c36917519a49f88bd3d1ed9439f6768312a275061dc3b9f5461ba1dd0f451baaf033a8cee10c8bc4d5e7d03f1dc99db4aa48a551eab)
(br 108
(k 7 5 11 0xdd157b0c8c2db3c5a4add86771710624c4fe26b7146a56e8679d54228c9fa4ca108f1333f43922834abe49f92b67891a4c49a0d2a14f51a95bb4111e2468b9a4fa1f50e15e9112b51a6cea0873e92aa35296e26c9fa2a23e5675a55261f2a314b48d468127e93039a7e913aadd432f)
(k 8 5 11 0xcf126a125e1fe833895410d0646ccf24d42690a110e11f335b9265b34a742dc99a64aa24cb714679132265668306e20c2cccd6e5b34a5446483348a32744788f51a0417795d1d46872662054628e5ea16791120c2d88aa3559f4a28b6d2d2a0d7492664392a591474a9619ddb44395e0a72d47947151a5cb49aced467d0a32869745678509f4439a49da2257a65668d09d8f27c93f3e48d9197ccece27743899cec21e468ba3c5292b3e4a391b1fe568d50a8d9e44ccf1ee99891be51789a3c1f51e256a167a8d561e5132c628dd6252a3a344ecbe67492268a8a344e832d14a52c83349495162aa0ced6e2948983c90e8fa4857a3c95b3eae2452d0eb48d1f49c495433e7645d1e23c479a4509d74522a0526dd)))
(br 91
(k 8 5 13 0x13b46883529fa294dd75c5c9788d1b5623ac45cd2dd4794b11751d1d42163110af54d9f1b9e8f92c63223c55d7c4ab3c6e90d67c6ca8a5a2c63317087588cf2a7176e8a10da8bb75c32f3bbec8d833cb31b5089528467851b3d431b9ea32ff19e33c775088aa541dd2aa558890a84a56c851bec55e3b531426cccc28d1a23490c6d4e242a129443a35062a6db10655364a74f28614ad9a7852b663b19083508933c8932a91b1265546cf42a95b759462346ca0ea64bd5329e6ce0c28b3f97c5666776ec3c499d61a4234d224c6936a0dba24c3ab64e24fc45df6dd1153ab654236421df29510636c70cfc9d9b62f47857b6d3f10e83236a146b767a14252b6487846c751edd8c8a31228ea84a5142e108d1a5174aac4498835091d2427ccf42ad3bb08e49d9a51e0aa694e8550aa9d21d1a1fc348e34152b74ef13)
(br 81
(br 127
(k 7 5 10 0x2c317041c6d3610441a6e766922e9a8754da841a4952184759e599f48d875176c2959e89d9f49693512d3eaad9f1712d55826646792467caac869595841a643a8b6cf4db943689b5993b45d4a4554105b8aa8252cb4fab1)
(k 8 5 15 0x2c4d929cdb13b364758a53ae5693a583ae56937d8fb1423e65a2c4f34bafc5cbf96f1dc8acad56364770e58daae2636d1308a95d261434344cee6dc8c89889a56ab9ddbdee0fb3b0b1559dc3e92d46c643ea6c559477d9d76f12d137638a8ab7cd7e2e8f0db0b195aadee22eab758b12034b3acff4f0eb7d8e514a71117888a5163132d8fb14a899670355897cf277a390d14afb6c9f448dee365f64352b89b750e27648c07e6d40a0e22f716240503176d8eb1ba2c4eb47a0423d2a0ee2f9d542d949cbc8d85b709d603edb656ab12f9582ba853626e23237bb3c5088b9f56225693142db6e84da842287755ac45894223ca549b76a21b711286a12c408f6da054250d26dd7b88d33c33caba6b86370f))
(br 71
(br 103
(k 7 5 11 0x4fd172426cc6c4ac8b93b217d850a7f176d9191bafb7b91725a8d39d0c22b3f7d9fe13b212548cb6e2e454a29b7170fe2adb29595a4c4bc50a5497b75f6475ff3307f23b3d7f83ba3495a55ee0db0eef746a8436c8d348873b9172d9f5c227afb13b8abddbb23)
(br 73
(k 7 5 12 0x6d4ac46b944463a951f212af97290d44c86d25ba3843ed0e7710f4e98e9b21e2c52b2b91872a55b67f81d6ab4a92d6e9dc729454b48787f23163176ea6c18eb14acaf125506dc3c979b7131ee559e8a11134648add46a0420434a7a5d2a84ec5465717b695443a765462e419a52ad9)
(br 85
(k 7 5 10 0x15e8a87707791c75c22bc44d192464357c55627d10d2c9f275a344185f3e8ee1e52b222234fb150f2f97282cac42c4918a9d65d6ca542be6dcf5023e63227f131c47088e9f31369a1cee0baaf0eb899a6773e91b10236a846988bd14584f99f96c87899dd1add)
(k 8 5 14 0x226dd1d6991f2286fb27648c4dbab111b15d426e80fe22e54c8690eee11f25150f6ec5d6323048d3223676691ee2ba85c24fd2b0f24187d0fa831c25f2dcb562ff0f98889526db205b34a544ec6444c41b644447791c5cfa03ec4cee5b4a9192fc54398771ccb6f921e4d90f07d3c91b133b88db2923136fb233138bb75620ee8d0b66987fb4c6cc4e2a1138b96c2dc4445c8677919f48ba1e44c3ba2efb96b75c2871ee0e2284df137c92b0b695226f9588445ee8d0831fb3b3490f2d8690b657369f5c215e87c4c7b87b887cf46aa14090f45d1a5325a15ef73e8af46c65badb))))
(k 8 5 12 0x13d4bc1f68a254a597c4c979f21a52a43d561bc9ac6c4aa6afb679c4899661dc21e26d907f89acc6c87fd0677151162c31746b3cfae1046a1d2a46c33cb337abcfa0e2930fb167133eabe8a44c5a5ff3b4442f8952ce2612b137fa4e661065f11a24dfecf3f8a70da9b28e27e1fe5a51eae136ff9dd84d27d7084d8935996445d360872fc8e3251c3f84195dff3b34855579f4878930ce979ae262ce36126d3126ab95843bfc834da55624bc75cec88a429b19e4d9fa4ac91c6c9eabe1f7913d87913349235889b21ea513657bae5f611139da0c10f2f52b4c8990f41822d4b2b55a5433cea4bd0fa787502562ef97db4cab9584ac346786f4365efb0cf3a9070f4d9c5b299)))))
(br 99
(br 121
(br 108
(k 7 5 10 0x28c51a0e5395c64cbc4ae222ad029f13e7512f0a525e5e4fa8dfa29491897958994ae2e0d6818ca7c9182da962e1465b1478ca0e2ab17d864becf7162b30fb4fa8e0e7d12b978b14adf60a5969497dcae2e14b2d0913fa833f15e9f9f614b2d4fe56778887f0fe244995195c64941599bc4194191a4e0e95)
(br 88
(k 8 5 13 0xab0ee35a0c24cda41d6610a7f96d4b010da1b4e622a73a39170da22a86cfcd73b052bee2f4908f1b6c219e9311958ab0ab599b42acaa4b9cc48a6620d2624455429ae0e0a54bef629f2b7bcb4295ef211a62149943897296433322248457bee2a83c9c3f852c8d5f4b15e32452e776d498fb419470da96907a4bfd562bc971a63528e85035bfd561b2dcfcee9510e146ff2d852bec7bc565629490c5c58dfe6b8c83f83883aac2d9fe18c31a1e9ea30fe4fdfeb33b9150a57dc6435c1c7f8ab8a83ca94b38c8ab838fc1e54659956771fe21cda3fd661b453465065b96883a0c28f0d3fd4a46434cf7a4d3e2a83a8c95a0e20c8c96dfeb39d8ab102fb0952d9073b22a69a9407e670ee10cce8155c1d5e7d)
(k 8 5 11 0x23493256a70ab2992f3b84fa965b83a0c35a5627d4a8387bcac7baac55c34ee05b95a94b33fca08ee7fc565a28c598969ad472b12e51921599dc5990b079d9f4558832ad5e02dcfd273b0931b67f9fc46561ff2312f2149c4464e99c543582edb5262bd573f3b8156222cd4a4ec7fd2541499ac44566ab24e2bca59793b256a0d26965b83a5425eaf3e94115e2bdd72f03ecbd5e41a78571d4a4a522ae7e7da5428e7514fb295ca5a364612b4b12f3b97c34ee3acb324d1525e2352f24e1b3b03ed2d668acb656133379ac931fe504999adc34925a9d8932351ea3095708a0a465a1f4519266b9dd2c519062b933106afcec48cb4d649cbe0ec9)))
(br 109
(k 7 5 13 0x20c8b8af40a9455853a1453abc7dd1e4651df224643cc6af095d1d0156e463ec40a354b17479171ee456561e51722af7a3a143ca1e455ef1f519f45290f9e9112233f3dc49a230f95a54454a542841a8dee0ce35a9458c7e1e4ed490935189b88bdc454974d885097cfcd71195c3d2ae114608197a6e767c84fa6ca311b177d8af1068f95c26e8a95a4e1edd)
(br 117
(k 7 5 9 0x852542964ae5e7d7e89325f4947c5c4a8ab4fd272464cd5d0a27d2f2424865e998fc04a091a45d3b3e84f9f67a22e9f27647ce29197842aac8fa4d2b072a24789f4f443a65f620c934ec9d91f3d13641899a142149941c7d3e2769113ea549cbe0edd)
(br 125
(k 8 5 13 0x466422471911f075888f2332131c5c2c53b4cbfc0fa3596c8c83eac676d947a1c21499b66321fcaf2981fdba0ff17a59e445c993eac457bde0e9f0e20de57c5cff0fa9586c95e7d29a7d323e488a7d1ed304c8f942b25fe0f747a94265bb1d0f24cd1e7fbe50e214838f791b6448cba298264fe6c9c60e47b753e9b12a2bc85a09f22a64ec7ccce7b073593d6e8911ee990999089f7ba6c43c85a0a55b20c94ac1c4852a22f2d51cfa9958aac3e94a468b1908f908ac5cfab1438b122317878b12663e48ea55921f5627711d358ab29dba147439f562857f894b746ea3c0f287a388ca2f479690d18d171ef236c9f53ea3)
(br 105
(k 7 5 9 0x27c4da572f1f33b1b21269b4ae9a9da3c8fa9e9d94f4ed1f1527627e850b327f2355a769138c441627d8c8dd07d58c648c91f8e9dd5625f1f166554d8358ef33077a3d0c25e46950ee3587714a6b2ba6c0b6b13e85716319418f92c4ee0da9b127194bced46ff)
(k 8 5 12 0x1269513638bdc6e80bf534ab24e30705713f070fb3d64857a3ea39f5623fc83147589f43b90f6c9c5ee2349b20e3fe3ac90fa6c9c52a990f78f8eea39b20b63ba8eb13e84b4ae9121f1d21e49b84d94aa8c4a88eaadee588155fe4a88f9ff577baac0ae957f87fc747fbe5ee9b4c85521443d56f7070d06962641c682934d87125d569583843d36871ee9dbfd4624d1714e24646db55349d0ca3038a952a878b1558264fab124623446a95262aede2ae1e9537c1c156499b30f91bdca183eac60e46470bdd4641d210b183cfe762c458a8c48d471707d46848a14559f5630796bfe56b3))))))
(br 100
(br 74
(br 131
(k 8 5 14 0x7f19d27276245e61f67f3ad261c2794b41e4d26b122504d296a3f1b51adc44e1e44d4648cf32d843a144392e5512e28cc72d3cd3633c3790f3ed2445c3fb3ea29fb641c52e245472d9592326acf28e679518bcb45462e45c4cb859ed921a2834b70c7e362a74927e1fe2ed922f1f758e11b22d95338a5c488ff33cd2a308d8f8879fbaca58874fd0a388b728315488b7235c27f9d82d89196cd30f3ad26b325a24e23ee15a6a649d3fa0a14244de2a6915888ba465a7324e23e91b496e362831f0732ce834f02fd4cb1398e1a4c4c898de53d13a09231cd621674f8fc6e1e3e49ec7c7c8f32a9c2774b8917584ed1f8d8f996a444991b33d0a2365da0b8546ab)
(br 117
(k 6 5 9 0x24c51c5cf309128e7a047a45b30f2b91748c48a8df227e24e1f5727b3b22e8989751c7e3aab09311d8091b87a167a10e5d05d459a4b092240676a4d1c8b965898638790fa7954eeb7)
(br 89
(k 7 5 11 0x47c5185b8a31518eccd0a6b6987f1c3218dbfc22d6e28dfe6c84899e2451d55d4ca8bfe370f11733db21bcab7f91b3fd0f4c93f3649711b434fa7f79839a654643c3fa8c1471396bcc3b2b0d28a9214c94611d42c6c51ca61e47d012429dbfde69b)
(k 8 5 13 0x8f0fe4cd1b4d92b0aa1fcba9b8a92b11f2461a1fc3fc7e732ea6d2ef30fe21b1b236cf518f96990f3ec1ae26f99e8f91494587fc554633e1e10b1321ecf9ebeca588b9f8a3a7886a7e8b67bcc34890d05c21fe89d5d2d7cb4ceeb723e53c9fa4c245631f8684da44f91230d6f922e5645445be4ee8f070b6636cf0854847ca2e569ecfdf64fd3d1461452e22a8f1e64551f3f95c349e842cfc51c7d6e12f3f50d1ef98993d1214da7a475460f948a3aa32dc7c6789147444da6f99e8cf3e536851e6282f34b858a3b3f1e6588b77cc85a6474f911d8fd5d464ac25de6b10d38ebe666777f92b122fb364399b228c9fc7426ec71f085b1b6636cf1b247d469722e0d7492ca93478e14ac4feae8fc753223a4b9e51b51c8e1eab))))
(br 62
(br 89
(k 8 5 12 0x8b9feb110e8b031c750e9b1218f89ec7c338ab9ec761e21e7723e85485fe10aff0ff8dcacb08ff429de269914133e1e10b1b7f90f10b1b0ab8d9d74b4388dceca7923171418dbfe420ce3e4b616caeab11b42bfc3fe372b0d942887aacce7789bf4559321a448d04f9428671f2851fa1a61e3f93f75d2d0e0874bbfc389d6709bca4c3c37abc3789743b646c9d65789887aad630721a366364fdd63fc12f2d46cfc6c9d654d5f0709e4595e2c2fd12e45b64ba0aeafa5845d25d6778992b46d0d1b24d89b3b92b1b226e3f1b23eeb132af1a95c299613fd0e429a64210a469fd62f3)
(br 85
(k 8 5 14 0x8b2b9628f12e27e5775bcc23b338988f459417588f69cec44e1e21e571074fd1dd6678871ac31ac49f93d24eb13990cf909f89bac0cf538db3eae2c4f93accf9da1419f2b7f8cf1a6f98b84bc8ca5bce0e2370713e2da5e272d19e7f89acf43f67a5892e4f4b142d4e0e1dd3d1626316c9791907136a09e44fe373d28e506364cc85d63e41d5165b06b7c8974c88dbad0b3d0ce7f8974c9de263ac3bc4cb1798899e697242eb69c7c48490bec3786f4bc4ce643c75c4c175d71b0f25890f91a270742907147919478995d1e48483cb489a431f7990f27e87bec9da7f1b161758fb35c847c91b0c647c8e0e79ac44b9d627ceb2473f082f99e89f0992f9ae0f134889ea42eb1e70d3e5a6af)
(k 7 5 12 0xd92149b34cf3042a0cf91329f10a55d1d48c399765e45b3df63e4fb6986991e41e26043699743ba14df1720e1a7498b88d95cc60d3978d390a6d329f12397b3dd62747721a49d1f90a6ccf282978778992180bac49d4b0d23fbeca5bad0649cb14dc1de6af)))
(k 8 5 13 0xd45b954799073cd062dc15f4579a5da61e65315e41cbe832aa3470890b853210ea0c1d6e750935789367897b3c49a5de61e6976986b0699ad1f3f758799dd0706b3d2361de7e79ac5662dc8394e484b12adb44b8874fdd71d4e89320c26de626dd7453a82dbac531d7070ab679331563bcfdd71d1210ab3c9ddd615e6983a0c1ac4bd5f217586b2ad9e9b15e87849c1e7e3fe3a43d1d20e237698ecfc1a51d9fd2d0e51d3f90acd0a0b3a5954162b383936850aa0eb9fd0455dd65989e91eeb3ba2f6942c749b011d6116d9898a34189324451a0e0e1d70743c75c743ae0e8ea1c678ee1dd0633c8dc1c83a0d22a30573b927488930ae7712d48c1d07135588ebf483cfc378f94394124e0f130f98390e1fe8123680a1e7ca1e3a0be239072198c87c4cd2a3598cf0a33ba0e8322648aacea71)))
(br 103
(br 89
(br 141
(k 8 5 13 0x12b11f3ea422acaf7bc34529433492b16e3493548cf51a0b0d967aa726a52cee3dd3654e7b578ec3c91847d1ab723a8516e2cb3f42a1c252a18ea8e7a136a34adeeff080aad0a15691508951564aa442286f559f682164951072687b9dd42910e652ca116d467d4683b9363de7b0f3fc7b8f77fa853b8e8a5c1caa8772ef3d9f89107739c3c2da8c9fcee836d23e48cf7948db1ff3fb4d0c96a771934b944fe9648d3509995a54246a62163a1bcfa28491cfd0e50434a14994acf44fd4134c861e4ac51c5c4ad3d4a943535060e2948ec8c8ea650723a4766a10b1d55c35eed910e6d855c1d2a29447c7f83a556e4cc34a3a6f20e8eaac9f87fcfec28d4c8d9083d2cfa5b1237f93b253532968d83a8546e1)
(k 8 5 12 0x869b2f324248c45d2c4d8ab45a560f331fa2a67d1413ed2c26e969583883a42d979abc3953650448d2b2b8392309b91c1e66256f3132468d291855502a1708f910a5296db307a5a8c2acd94d855c1c395364fc8d55a667a2873d0d257a6c4a8e26cc1e9629621d36e5518aac1c2926b3ecf441c88db4d69511a234d6a308d51b744587125445d8c4addcd2a0b6656038a6e3a851327d11a5b9542dd2a2649b428b7469ac2a8a3959364ac294a68ba368a55ca38eb75b70f1564094952c519368eb761e46507799110a37fb744d90755d04a595628cdb9e8ff8c8e52ae0e8d1366c8a5cd452d573f4c9e628edb1b29b51c764643c9e88ccd6ee8d135839baf91571d1563e62a83cb428d1a1468d296dd349c34921e474815090f55b6656f7))
(k 7 5 12 0x24543212a687a663f47fc8490ccdc29511f8794b2ac35b852a4d51d03fcf61e55d4c83c5d42a3077909192854641c3bc8450a8db2f30a5a1c9d8795e485561753d29d164cc4850add2669526646d339e93d90aac52e1e99a4dc2fb0d222ef94bc4ea9ce212651c5c49c3d42eb13f46d1a1465d10ea187899a7afb27b0f6e90f27a9515e87a85c2db))
(br 74
(k 6 5 9 0x38447d0620dfeb122611d429ac89be5fe46c89be4eb20cf48e858a650d7085b13fb0ac49da822434122dfee18a8ff29717226a5889cf5f6b17c9d677)
(br 59
(k 8 5 11 0x28458c345194286c5421caa8d91edd0a114210aa1a5c5df245e1a485172828f6ebac4995e24caf508f93746ec851efb1414ec3cd0d0a2867a1d5c26148da773f589332666b08f9995b2bc6c4688d9f906b10871a8f942a8dbaff2be9d9d622e8ed7c27f614ebe4e21d42eb6542434b3146f908f4fdf2d913b868a31574b7c95c4fc73478a12649621b1d08f2bbe5564344cac6766d05534a745093a28486c7c2ba1b3b3691775a35bb13)
(k 7 5 11 0x22ca537458a962c63ef311a369153a81adbb2f4787550bec20db27593b2bc1cc6ad92765786d6ca0dba106d93884eb7436b654313035ac61a1468d21a47b65d623e214e6b123d01042c5d0d6cbac2c6360f9429c4d6ff20d3c27ed9898b37f8589b22ccaf28497843da4dad98ebe48988f7d93f0b3b2c74d620ca14fe36ff6e8853ae033d1422853a51e2a589b211e6b2bc519562d2698dbfdbb19)))))))))
(br 110
(br 91
(br 66
(br 105
(k 8 5 13 0xee4a8d6ff054e3b3d8d89dafde647450512a6d1c24cee2613d1de5b130ee9bc5424c6b2ae7a0e3133bc749d88e9126bab897a25b20a544b6697197fcfc20810f2f35d2e321adf629b3d4bc5586cd0c5e3bc74266ababc6626f92264cd3b53428c9da2627418d846d471f0bf8f94b8dcdc4aa965fccde6614a3535452fc385490c64fd1512fb97c34464bf4fe6e99817e6b8ccdc8c97f33a49372fe8a0bf9bd2519292fb968fb8d93317ed9133348bf8ad243e5124757f45a1827e1a212eb8cd2ca392d43666bf0d649dd64ed2d99c4e9a3ac0d7450d6524db2d44bee5f17)
(k 8 5 11 0x13d484484ee594ff9eacc8393d90a8c2266e28c44c860208945cfd331412828990c6e1a83bcc538738b8951658dace7a1173f137a0c6c3993384c5c3f93d514e6405470f44b6c46c47cf51613386a428b7988b1170f1b611d44cf51733319072821e642890ff33116538634493b0f49beca3947276d9a19461b32748449e035347490a66575586b23a35815cd6799992196a8de644c45cf33fccc9391d4be6627b332661a4ff2789c2420cae0e641c565f0f6d93b0a0c34778accc87c84559b24ec1fea73f87c74a0907a192105934c369b270c6518d91448739cbdd6bf))
(br 74
(br 141
(k 8 5 11 0x772bc23e7790bcc3fa1edb038ccd2131aac3f87f11650c3e7ab30f241cfea3090bed4245490a0d5e07f2ec4c97a7e1b4439a4369761f619e8af4b494cec1a6771515f418386d1a446a9e491333190f18c4360e3ee5e515193b10c90921a0c36267121a9090f9d838cccc617d465d3baec29cde15f612ed062347da850e0f3210ba42437abec2419e849448890d65d1771d0bab104f4482896cd6224e26f10e0da8758a64eed3)
(br 131
(k 6 5 9 0xa33ac759a421e1c6667f4990f0e33345927283151170d79b3c9487d98e2e4a52d898eb4a44593b332269993334845e5f3384cb44bdd6574e33b8a81dd2d1c6671544e82bb)
(k 8 5 12 0x8ba1eaf1a64185d5088357bec20da71f11da7875a266f1fcba43ca3a4313b08ff2430f21f1f1215dc4c5f3d1176988b1f6d3388086ab379755e890b136e3e22c99a3e22e26d3226db3acd2bf14e2255e15e6328db63ac485d6a35f90d1071721e27e5d89cf44d6c2a490f45ca5475f64b4454a243c3e2622e8ebec99907130d9dd7606b8ea3eff10e41a7a05d90a2eaf44bec759422255f1369cbc626528a93b8e8af868ab8f87111a51bfc24abd1229e90c5457a92a7c5c90a6649d3f4863b0114b293338bc34ab82ec84ad8ce550b71d809214cc459598ecfe1b1f3b8b328c49a244fd33459dd9e28c3f9471f08727676759a44b45b5185896da6759dd7ef3)))
(br 82
(k 8 5 13 0xef190779795410f17a7a3208741904de4916623d1608d2facc86a3cfe2348b2ecee36c265b67f0d92c4a62649dc35135f91304fcb435cfdb2ff8cb4c6d8db46aed06690ee10c7f116bb1b627694db5761f0fe99419e47c8db3cc1071b378d6d3578a33cc44df2d36ca2423d0621e90bad191471321ecf2ecee2cc93b6c89a8c1ad063ec7f9f6832db4cbb9686d9fc1e67790a8c5188da8d0ecf1fe44b4e3e71)
(br 138
(k 8 5 13 0xd9a1a3c24f4947c1c6d9463fda6890fb8b8a8cbca205b699d66d8d9a1afc7593f0726a3adb219f0749917127126a4fc8f9981c53e8323636df68f0fb1b683479a43cd1e27c9f9568f1a9de5a2368f1f721106a31475da43135092f21b350d34f90e47d65b245c7fccc45d3599c1c2431d31966424d38bd0c41c58c5d760eeff69cfc285763fda72f15620c8a34cd91b245ac8ab8d335cbca27149d843ecb6284fe162774388f24c22707479a4e29d25e24c8983869897b4eb2a09a41a69235082104898e95414243c1c50d65199aa823ec49cd2f32ec55a4976ea3ec1bcdb476871721f071071a6da8ec6c6da3236ca3c5e3a45d098dcdc899264d49a9139fa4eae13b0734cf316649a8cdba488922644954696ccccab93f3650e46c86907a29a6d98b87746cdb67cbec28d)
(k 8 5 14 0x8dc3c69bfc46e1e34d1b7fc7c3ce5a46dff070fb146ff1761a633072185fa1c7fa0cce1431d1f683aee376108720a9a9d23a0de411a68941e8a5149e91f1d06d8eaeec28d11222c5fb649307322d7e69388932928f1d669a2425aff8e853aec4bd3f869477db4e2e3ac53aee1e12f8ba3c2e9626ca2637611264f87fa4cb0be63a713688bc74282592263a8736c87a0224c799dc822bc3b8d91571f35b4d125d067cbe1e1773347469a3b2f8b844c7637614683ba3c21a8969a4c44da644d7634e3e0eed3499c4478830de8f3b844b4c0ee4b699c5276128620894a1ad34483b90f0d0d38b89eb4dfe1dc20aee271d28645c69c7d132089321a84b4d125dba86ca1c9d8af3cd131d0d32771d588d923b3b899091764f29c4ed0644b4e5f17b0a368a55)))))
(br 121
(br 95
(br 66
(k 8 5 13 0x44c36e33372ca1c63b331b72f23a8a85710d15d0215d56a30ae9f23cac999437b90d2eb1d9f875cfc518accfc894fb4e8a102d31eea310e95a08a309f3b89f37a2428e566d9fc439191571d4c84354a3f0a51fcbc14b0d1fcad466bab86915519146294d62669f75c34616664cd2b4fc56922ac4ccbd5e28c4c89921e966b1a6264a4a7d472b1079590744c3992b2b7b95757aac33e82db1b60de410d68ad2e575196924438775988ea65060ef1f51ca3a655e4041075352c35a620c9b7b87b86b6786b0d66322a9495a65473b)
(br 157
(k 8 5 12 0x4bb3c4d90723cfa1d67d8a8671dc758ee5d0abcb6264b5338e87723e43614aac4678db348cf2d8db759a68720e8983b9ac43642679a41acfa44926c23dc95c344aeaf191ee3dd624065f21a6913267192423de66692271d3fc86b4d1e36c226db80cfc27a0eeb34c94a3a90bdce2a51061dcd62bc6625c3b9ae3a25c9d06dccd2e2330d759acd215e8ecb44d8797595e574aa64090dd63e1acef2f21a44ce31d52886d142b9dd32a3)
(k 8 5 11 0x2569990d9fa9408397d142669f8a9f4aa11595aac874a9244a9338a92f4cece5d2fe3fd176984f8d4438872d9f62a21c8eb6c6985195d56771561dd626996d2a1129f22eff06b3e8ff419073f9a54a34c41e66cf26a3895623b2b52a8c9a91528a4651d52bfe5677a8cb475877295a69f87fa942acee951124a88aa04faa3ba8439031d1dd3205b4fc54319b61f4712da9469c5c3b8772e89720c7f528eb4392d4ca57271f05d8a86d8db339244749236e5a5d4a819c9241c3b924ba9522645cba254927d5592d4750747c6dcbc8b8d396a5297a3d4a4a47f0a595dd63fa5532af)))
(k 7 5 10 0x2344a54211d26129a5d5c42d251b2b12b8ea364648ca571b5189b0296c32d8ecac5292b524ee48c52cad27197bbfc5193f232a3919198f896843cee32db29a4a92352c86370107d2d92b42851cec9fa2c9fcaeb211f9dabc4a9374ed1d52c6c14b1b0b68b3b88b95cfe424dc49cadef0d))
(br 131
(br 93
(br 56
(k 8 5 13 0x48a0df32d1f244c20c9f4129ef99da1c5f83ea866a16ca11b29dd562a1dc7cb650e1dd4acf11e4552a11e77969452949512aa113a0ee8f45d2a16d4b2d7caac4ecfb07f94b3e564547f33e2e08e9522efb9a809dc3e4667bde6a5522e2330f9da9445e5a10fb69566a957c88f48c1567747cec94a4648cee48c5165691c3676cfa09151b2eb22a9d26a21ecf14bb9cd451c262a1547d96e829521a2474196a965e93)
(k 8 5 12 0x1171dc3988aa0c39b64774a9244be2e12f7dc5e8612a8d9988bcd4398289dd0e9591b3c948b1a782355e7d0b13b9231ee8d579566a1dc99a34490da99a265d8a8eb21c89a465b4aaac0d22acd48b8cf97897c5d1b150453484b67f1318e9ac8e821422d9a5098aa54ba9317e1dd1e1f4a5115408671152466a632363fcad1aa104ae37154692952b659e09aa862a1dc968eb5b62ad94a975261f4930ab1f4ee1f4d924849cbc8d2ec543c8811e4ee24a950ea3))
(k 8 5 11 0x96cacae0c6854f85524e9fd049d893d065a4ce2e4b51595a14a39297ca2eaf5591f364435073b27e264a34583186345c55b228c9fcbc9f93fa398c8c8a0cad2786d4d0a9f132458b62646f5793b127a9927a0cfd0aab75afc9692d5290a4b42687122cd423e71536522be5aa57b88510a5b11f94851a4c4ee3e57a09c52a146a51bc294853c9ee10a7913591bdd061ef2351a7c254f9388a308af74282831522a144ccde7135aadf625e4aa64939325785f8f23f9cc8342a7c389151073b4288d0ee4295d2aab1154667622a8f21442cf4d612f3b932a5112853c91f13b3b8379dd3242cac9d91b154aa4dd6c7))
(br 141
(k 8 5 14 0x96a1af736c878698090126b0d4d88b21f2907145b66569523e06d50cf5fe28450a76a0a048fa362a0493fa352a12987c7cd952a8c7b818def0d0369b2ab7bcae3a26d2b21ef7a6895bdc2adeeff96855a2a4dcaf86bde8223a07b7b23b3fb2c3c96a124067eff9ea142bd177d83ea32b114d8cb6e1e08d29a330f2280cf48a6e6e58e32f71562ad137dcfc8995e4d5b30d45c44d5e15ef78cb6e2a43c1cd0edb33cab034b6e27750a211b236786d34d56774a93b25e44c87c650d9da941f51eab22a4f53510f95b3d1a12b96880976e24ad350ee7194a5433e571555a84558a514b2f29eab7db6546bb)
(k 8 5 12 0x10d4293e23f2b498294d74b04da254b3b052c66771f7f89d92b4ed0a253434ed271504095dee224849094ec9595d4d270f6db1c2348ea4e1e119918db41bdc959434edef0f12695c4e2a21ecf28218e5623b21144ee1443b85f75cace2934a83b88999d2d2d9f449a1a43626464f787d34899243ed13968670a277499c54abb04293b8f92b89bfd4a44c4288584bad3ebf00aea54dbfc4062e14a2551995c3d1749b6c498938ca3e47612eb6386ccac364a395852c64968d94abe5357fb4c8991395b6c4d9462947208535b6e1e25636e1e8584bad7e99)))))
(br 74
(br 131
(br 93
(br 108
(k 7 5 12 0x12d21e96a2a930e24ecb6c5cce53c719f867acc8f19e71458b1a7693116cf067a4ce2e72c6561d65d0ba3b95443b3c1d546a50633e82aa4d8e8d948a0b3cb119e4cdfeaf9334ae2e1469389d64a78750c63abf546a596d248d83b92b3fce69333c5894f9fa1d1e2968db3c33c7734a4d462564fc73cae5b614ccf42c52f48e921ce9dcad23046b3e5691dee7b0d)
(br 114
(k 8 5 15 0x738b7a08a3a38cf28e5bb9d3b2e858cfcabb3c43afe221d5412db4714f2fc59a36db11126aa976e251c4251ab30e784962b716d739c4c74927639e831b45c2c4e78696d0e27f276a3a0851859a359e73a77151562ad4639c28f33a0a8cc711a489d87f73c367b2b22a5b89dc4c43873a094186c451599899a03412273d084c450d38d25472f11e1ad1633c993984c9cc5e44d662033b45ce21177fa6c9fa4c55a3c2967eb70ff4d92624d1f572d863222791267316e4eca0c6e0244e9271115738284ce7d67acc2cc50cbb4151e9224cab89a228b96d461742359eb30a224d6e870a546d17b3a26713fcb45194110e7114f2f72f03534a8c389fea29996899a13110cf34818cd29321ce32da488899e4ce7633c51ceea24f0cf388a59c6db418691b434166a28687d80a667b23)
(k 7 5 12 0x21c84cac468ab43656918e78d9b44989343cd446c4eec32baa8ff4d6032d08aa5a831dc2c8735f85270619e773f115a4c5d07114385f12283019954910fc7788a1d562ac7b8ab2e89dc56220772ec261b7307346955268f0ee0ee934693f45c7f0779f8598891b36a1d06b7)))
(br 99
(k 8 5 13 0x16c23547491365ecb723035c5d1e1928375857cd610ab175c5c294b723599bc29435a34fe16c4c8d9234feb30349226b969b23fd1a4ca8cae0d921592832124a68225a4d2651ab337bcc4290f10995c7cae47c770ee28c37a148a6b14979842c3c1fa6b1f9195e822229912b15e88d2466f30a3468a4c3d1f2442ea3e42d04af23708889cc8a9dc95a5a444a4cb49267222990ae2ce7a20215ea273b98f31e6c90deb335a1562ab0b18888d868e12643f8692d90d0d70f37a167a0713fa6c25b414296c4291a5990f648772229e95562ab9182d8e67f4bc938b388ac43fc83358af55888cecc914a364ba88a34b61b2224cd278a88d3a91111146c56766f2824b5630122a2768d9a8b32468f0d61a4ea4546b9d99e830d7988511e456927311e8f87f23c214d66f95842a4f498aac5d693)
(br 103
(k 8 5 13 0x43c94d8c21e6345a1c3893213d531cc389334398d16d93cc4448898d165052621c559470d8d843cd638a8dcab7073878348694da8de622b330349ae36a35b929048a8e3e57085879011472b0ee2572d4295e46256858dd04f955b2445676a59ee47db243c5788d51d0464852a8c9ad065b4b0af4c9920a396b268228c4cabdce9b093339117baae4628c5d1c4ab2763866b0d08d7b8d91cb0f458d910da89cb0f3dd0a21434a35473d0e19a864c3c3dd0f33a092921f119edb43646c9c5161a41a4d68d519634b4b6c55ee1cf15133acc461f49958555519dc34aa95995a2f2d10f9e9018bca41bd2b86837c366a4048795e5089995cf65353135868519a486b867a8d2527e92d48e021bd3b2bc649c48586d0636b3)
(br 100
(br 85
(k 8 5 12 0xeaa347e13412c20417c9c5264ac4993fac93f7c9c4998f92325691a4cb08878777b8355195ce31fa0c349493208f359622566b2c61e115f3094288521b4121ab12ea123234292ef99d8999615189758cacf9968a3147351469910f8493f9aa163f3d2d222b699389483b9d4aef708fb087738a5e66214209c47bc3496cad4604ec8e6b6122a8587886d2c4363f33042c8e6b0f0e32ba982899c454f33b974455ee1d7159d91587a156349)
(k 8 5 13 0x364f30e21251ee706f2644390a73758910f2a4bed6e83087998873f92b22ae7758959d44b9fc8fbade607f9d975629b06d798793192d3adce1d6365365739d321d6e71097595c939497da0c84a2a1e5f67f1f67590f23e3ae1237349ac87a3e8b8e70739fcc71f86c6d6ea312e39ce68b9171cc23e4f9dc8e6a05535d847b88aade371f256e70b79a86f16ce2456764adcf418690f23e21e6791c345196f2d0d916c8abae763dd4621c969fd6e5d0e7439533f9c4758a3968875a451d062a85a488fa126339c7590d4b47fc7e36b7106469b20ae9b73a647387fa772d898f73ad358f91f25a9fbfd3b8d87f1ee3f8a28791a167ab310d10a28c38bee1b155b855256a0c348d0f74c8f7424d942cf56693))
(k 8 5 12 0x7b8fe3fd46a51fa3dcaa4286f45a648792e45a1c1c4b60d2b72651628e708c65b116990d2b751c4c45cc60b131ccd0e214438d931a64a987f2223fb84c6b7458f70e29903493e8e4b4feb751bec418839d842567479e873479325b810b3d8688f216232b10b154384798c992528aa1db2eb16e21c95d4c8f91f43d061a146b704d9752e87a4847d3a3ee2b0d22a97a567d93f10975cac8aa133388d247dcb562f310e28f1549c449332acb6261ce8528e561472924e214e628e7a19d045989dcac87c7e82577082ce928510d378858abac4f4c637abc1b5e644c10af78991179d24aa670ba2a224f5996a02222559e9250f429cd62ab)))))
(br 121
(br 134
(br 100
(k 8 5 13 0x33d0e2489bb3c4d966b32125e26e4749136506567111e2fd0626c5057f3f4b92b46c9f9ad661628f918518a3aad044592b47c859f611139794b1d6460aa971a66d9f99e22c9727f2313645cbc48edb332e88bccc3ac8d2f3892116e831572af7590820c7f211172b9fa5c4d88f1fd8f232b248e925e4921fce315116cf9d9dc454a24bc55cfc4d3699e34d3626446cd48a858d6561266433b95a4c9f91b146cfa093f2663dc9d9fd842fd339fd245999e33e7e4cc867633c9b4582eac4ae9579facc55d46cf526aa29e4ccae0ee91a09c62a2fca32dc28d371b2762d86d5bcfc4596e4911646d6e22b1b3dcc6156779f9c48d9c2117692aa666b1f)
(k 8 5 11 0x8712123f418a9dc57a24559554fe561265d0ee889ac88cacea23477296294a5a3512294ee5b115469332f22a9acae76c71322dc4ca973b5984c9f72f0eb4b1a621d2f33b4821e6a8507543cbc4d93b5b91f55d062a1745b9d49585b9fe76b30ee2145d8e8c72baae7ebf121578771418d8d6898f87dc8c998779fc441fd471f74191abca39235789fc465622b4114b494486715ed324c91a64ee4928e506561b4978439fe7e6b4484ba0c2946dae8d6933bced8e52c3dc932b18f3b256576765266620e22a50b33f88510b2fa48b3ae88f93c59d0455a825d65721a38d30da47d665b147889a72b3ed2f3f27e1cc9726f598e93f0927334c4dd3f51eeb2b90bac428857d92f1571f2674908528893213bc557eb1))
(br 128
(k 8 5 13 0xd73f242eb21216e3a124499748ea151204ca1e7e1565d4494a4bc74eec70a510e3fa5c69a7e36c779994b1f9692f45d3f12ed30872aa663a26c99b1c9d937571062771f338eb4cb4e42bf13b9fa66638c794949077a3a875d0c75f815cba41b0d964217f1f277239a97559428d1bba93f29721b289b538774fc4da5da72d05fcfd2313b5fbae3f3514e4dd3bae85fc4e5a9ae54d244c31c89cfe5b552464be3f353e93512f759369312326c8b4b92359cb612c9)
(k 8 5 14 0x27e146ab958871fd664bafcd927e848296ee9fca49f90b2112e9f8b742a5313227092a67b84b94b65998b3157659fc457e4242367f11638174492251a95834e5224c52aaceb2b8bb1db24b423646fb17e26d161368b1a50a10abf33c1d46ba792b0d677639a5f622c9091b3b276f70d25dd172b1461dd8e46beedb1503e9b4ae147153ad6e0b67d22a8b0a37face5609796a2a3aca3389d57f136487dadc7d8af5bc4c34c63a249b0febf7d87b92e77147c296542afe272114a8996716b42cec9d9f5ee53c772fc485a6b711e3f8771cd5622463caed6325365d17e18c6b51d6e48c892772bb5a15f71510b09099cfcee0ab8adbd094fe562bb130eb9d8b325c5ba967f1f22a848692bb7d4ee7f2b16e2ba8a9650e7ba13335fc456349)))
(br 91
(br 141
(k 8 5 13 0x15e4a5d62bc55a8d9e33cb13b92d15f2144c0434d6233d3b8e91f19e87b86422cc33d5efba088d12136a0c146e7a0b9423eb139e2a7593526a6d4cceb37b4c2ed2199b3cee12361277210911267741156599462bc21486910cda6e144c345d873c35a621ad33b843cfc5787fcfcbae144886a1c73848c850ac9758eb082fb21a20aac22df6142ab156ff7291f2144749142aad926310a1a5ca2430f21ee58f872c3e1aa367810f57358feff192214a1a1c7f2ec3c1ad0a215ff131d619f0f458b142a230d14621a229630f43889c347fb8516244ff3fc7c418871fe8b679421a43fe76b142886b4c9a90d67c3c16cd23fbfe3e4113b4291170a25673d)
(br 137
(k 8 5 11 0x7d893a15b67f0fe1fd66eb08ebad0e15efb41b4c406c21d75d243479eaec4187590a870897da0c449ada610d36a0c17d06775dcbc2c83facdd622e4391a775dc447c91d7588b3ad7e3acf945449df365a391508b439173ec73a2e1af92922bf755267a0d687476caeb97b248a8b39e8830832ae675d11524e836d8fd599fc4454a484a8ccc7d9feba14a4362a794268ea3242888779e9410eeab9f8fd267111a5668aa2d7e10b4927f3d03591545c7c28e2a858681ad0b0d9fcbda6e1)
(k 8 5 14 0x3fc436c243ceeb11122ae121159dc365e157090bf3c8b152c552f4f444c05fed3029e7e8eac62e1130f26650c93a0cfe203331fe2e56cb9a0c338feb387afe3edb093978d3939278689ed0c2126b97c3d92eb127224394fe528d358afc6787f28c8ab4d7f170e52c57e1631590c3e923accf11d7590f679dc8980867b24ff15e276a319e93b9849be5330f9e82957628ccf64c0414b27808891d6a329c75b4e93170a533e0219e85a48a35f880a15122bccf089808eb33c898ea167b0f085708772654a214c92bdf213d45a4c5d94145ccd9f0d9784d65349049b3e93177e921146a508b242938787f147a4a7a8b99b3c456922667f5fac622fb)))
(br 141
(k 8 5 13 0x11f86a3421e6f34a6427aab868d285090c7dfe86b842ac9a9bc4ccae7a5561a2ad0d7bb645591f51899215174d833d56a315673822db2b34c8cf454455571f51cac364b34ca6e1a2464b41bcbb756caac8f92b47d9e3643aa466cd8556a319e385b23dcff09e8d06d86b65669911d23e8ec3c90c0448a3a22e1280bad56227214049d86b4390126a146a70f37aac3f855cfd0e484deff23a47dfe4850f80b3d661a412331c3caeab4da167ac913d34d0e2033b444e799886b9cfe11aa121a1de464359f330cf469fd1e27673d0459a133d0db39cfe246ab4790167d0d4639c73cac4188d88acc868fe43507230ab9e849348ee2be2a8f5882530f95aac4694f4c855a8e4659822aac8d07f4c894bfc4ccd4bb2b67cf4468cf55846a2aab11acf4782aaac9b4cc35b2bb)
(br 126
(k 7 5 13 0x4c84999d8e1664a54b170a59791f0f5dcac2ac5fccca50ab63a346392618ea5558bf12f2ad7f2967c3c97846aecfa1474f31d4b17a4893122ab25ecf0c79f99f119ebec2cd562562965b4910e7ccf577130db0b389aac27f0f6d9631fc67cd44cd9e2aea621c9fcae5f110a547947177d83fcce51dd44bd0e55c46274919e2aea621d2b978b30db4b84b99d16870a3a9aae273d5f81273f87b6d8ee1)
(br 136
(br 93
(k 7 5 11 0x1171ef0d0ab518f9478ab2127ca3cee1f2a35fc4c878f97d855c3c41adb13b08ab0cf2cbec2cc4d1e12d2ebe54644c8989395a3c89ccca99ce91d4428e263ec861ad90ce476ae246597d81fcbf338bf97c4c48cb2fb1570f9592b1d7211f436c761a1f3131f220c7375afc434917c9dc4380875175d262e44d1a3e49dbacdb5f8770867d55cad1eb1)
(br 99
(k 7 5 12 0x7d88424675c5db60e65fc5c41a1df68f048db70f95b8436455cfe4650c2ab4395acc132739591f91b6c04febeaba1cad66d9879d61d690aac83246990eb439236da3c136872ae46d97dcf412222646ab055cfe460d32390b65f62acaf26449a468ba3dd70d)
(k 8 5 14 0x1426cc3d0d09fb65ce2ac45a6428ca0b6e92e587cac9f8ab156b12661e3dc9587145a642beae5a4589b2b342859ac41c566d9214ce3e51eab89843a1a4fe86cf0576872167821a150ee1071678c621d0a9b08e8de89588590b30d4c8d91f2b1478e21173343aadf612f1326643d9e5ce82212249091567eb18a89da5ccf47d2425eae2cc7da5e6647c3fa57518788f266fb70cf5b60a1d1d3b0de2cd21a1aac21e7395a1e7a4ec998af42686ab21e92851321f24cc4db624e6f5592b43a3c4392f10e55cfc55855ac64243a3e7ad975879394991d652b9c22dd6cf127529277c8a4b864238aad46bf)))
(k 8 5 11 0x45475b9c87a02cf0434525b2932b899f670a943593d7f8856db1c919f24ad262272d21a495290d2034b27a22ecf809744362a4b62e89d86c64342032d2d9ce18ceea50d20a6569338852c5c4552d49c4d0d6caec39d761933391a7e3e612252d91cadb0bf7c9293259efb878698d320cd97cafc6ca3a21d0915e6c9cdf291aee2617e31e462fdd6b10cf7d884cd48f93dd6c98092b19228c51cad7efb1365746d3948987d5fb667a48c67b66422bcd99aaee1a99)))))))
(br 128
(br 114
(br 141
(k 8 5 11 0x96ac44392d35cf424473428736d885042a465a25e859ea85464a43490a4a5415194113b51cb60f4b0694c88b21c379a50b3d0d213b34a167a47e5206342cf682db59b3c7f955136a511e8dab87fa0c8d2827d5188d16e575333316e1ff294c9fc265061b6833e91aa39d8cf25e2acfaa309ed044eac48d83cecee0cf2ad467d23542bb136448973b871348894681432dbfd134d1fe4d9c54a50452a82710a533e8214b413bd84fa08cb3e969b2c21fd2e1dd4d44c4e76162772333b27a7facd6ec3)
(k 8 5 15 0x48cfa2968a2323ea9666bb0791fe253091a8f34b0ffa6902a51092ea344b8db4491aa714b7da1a21cb0ced450715288973cce2612e91845ced9ee7879f58633c8992e67d1467a1487842d5e2610f31a148c9c5f6a55f91926421cfa8bb3c408993e8872fc1dd0e8338a9576a31b643c6dc5e9a1344a61edb106c32328baece207f9fd0c10b5345897a8d430f67858bfc4a6766dc3d66b726a43c2a66b87a167a55c1ae1f3b0b61ad1b4b51852cb4408c62668b4fa8c8ca4e96aae260e2e729e2651b3b0714383eb9d332f2321cc279f4a573c5c8b9199d85889946cee5a4ec39a1c9397c4c46821ece96887ba974fa0ab3ea2e5d5351e1745090e7d09b21e5aa538821d668d25e4b54a7111a1fd5e7d4cc8d7707))
(br 100
(br 66
(br 62
(k 7 5 11 0xfb3ac2ad5e2bd9e22d661672129857a2d371b09695cee242eb45bcc4fe5a0d71318f2346e7b071f620c6b7583bacc4759efb25e4fe3aeb7e92f1568b53c97a6de7450af7589f15643b3c4be3eeb7e8990b1504d6ab0ab93bae0e26c979ac97a1de735)
(k 8 5 13 0x23afd0b33b92117e63accd2f311f9ac1c0fb4fafc4fc86da20f1321c2ceaebf10735879cd57f6d3480ef3f75abc20f3f89aac20f3f75879adc91aad1789a3c20f1335acc41d568b91f7592f45de6bf848d44591375887a8eb313f8e91da39de861d7137e833e3afb2a64185a63ab735bae5e3ac2be463ae266b2270983947136cf1675714767aaea1c745790919e55c756683cfe373d20e15c870aea31e44265a1d68725a2ac559d77584a8e6b071e647e8a8b8559e73f9694124f091f7759aafc6a711368d93b53eca136c718f659687dadc47e42f315779c1e6a5945f921798b13cc93bae0f35b691b2965fbcc2b72f3ba7aeb45c24e966988b9ac3aa6de61dc9b3cdd73584875a2e770af33df619f3f02796f65c0cd5d72f1663ee6afd19e2ae7e1cc872425f598678b3abcf5172993b4dc6e3a4d))
(br 58
(k 8 5 12 0x2374d9e9a4518e74c8c33cc73a6537090c79688d9e667c34d23ad0719e8fa8c3acee83c4e12710eb979132273d7e817561899dc94baccf798fd3cc31dd66193c9fd5c9fd060e7d05fc1cf338869a0c839645d4fe879575f90f127abc1c4d89b4bbcc26eaeebc09c4d20eb45adc97a8c204d64bcb29925a3ac758eb97bcc1dd37074384be0f2d20e75b9d467184857bac7d8aacbdd6fd1613b8c71d7213589719e6743bcc7598648e7a48c87b0d0f073ecd45f92f17e47cbaf34b849cbc73add3d758fb15e4dbac75855abe262269733bf4358c39085d5862612990975362bc2e9ddd667bccfa28cfd1365fbcc9fa4e1272f7db3c4be1e898e726b2f8fbace345)
(k 7 5 10 0x15efb0af3ebac3b9d6b721a4c91319f1f12e4d83ad372f4cabc359620b37f9accf1d7332e9dcfaf308ebf4d64253a3eceb0fb339ac758559d65335bcc3cc4b9c4d7073e826d9eaf12357926eb075cbd1ab713f33e9e31c639ae5e23e7d908835fbcc7396243c71618c721cbf79849c9c4bd331f75c1cab35)))
(k 8 5 12 0x18eeb1762268baed3307276f322e11347d0f3f45d6e30de60e6b30eb9791345e0ebb4ca3431dd615e8d5d844819d2259b0a356e087c8cfa46aecbf17e0871aa357617eeb11abb4cc1c45d3f21eb324eeb10f5dc1d1ab72acd40b6673b91b6191b1e6c708d51b0cfa09379a0c1dc51b1d1e8118e7d0bb738e745eea48e0e12f5fabc25f218c91925f2161cede60792bcd60af0f2bdb6895b94f2ec5964220d77192be3635a6a941fe9fc4c9fc6c1fe8b96e761ff3d5d636775983ba44899d74511b3998c8f88dc367ef32367dc5d1214a44c3ceb16621b492928ed9d12f3057a450f5585f75c1d8e1670f3ac295b60e68f1069975cbc478990e68f75c1c758b31062ccef454c8c741c46676eb47bcc1cdb61cdd622e2127f1ce1edba687326ab1966eb8387716d2a95e96a3c3edb6699d6b71d644c8ebed1f3b79a257e85)))
(br 134
(br 56
(br 100
(k 7 5 10 0x3cc236ab3cdee33dcf3504d85f91b0d460e748d86a38d94f33d6e1272f2b224e5e25f7321c543491f5392f47d3622c97a6cee9733de621c26aac5192f39e2a18e3f92e51cd6828318e31cd62c749438c351a6e0e75)
(br 108
(k 8 5 13 0x28cf70f795c1c8a8a31bc43dee43c750b1b07f4f93b13efb7b844cec28df21a7454fbecea1d49397897d147ba7c9383b1c41d2f4c8978de818a8fb08329c4c67c6c4dcbc33a5e10ecf8da8c418a3738931465f073aaec4388710ed37d86988b33cfc08969cfe8b2f8993f227374bc7d8fb9b83b9366799a5f657b8a78c673869acd945984767eab20c4c2ad661363793d9ef729e3de3239d3648df6226b33b86f67a1e3648cf719e44e8b5d09b67c6c3ed3e3de9e3dd9e16c39e46d3978a71f7230ab56dcecf8da1546204488a3a49274ae8a7523616d2b9f88725645a8e8a8583b0c514979dc7598613f559de264f22644d07a288b61a1c5391647da641eb220c7320a8c619156982469ad38c887839a50a39c8b1d627c43ddda71109f13e698aa0ceab7)
(k 8 5 12 0x1cf3b3dc29d4622b2f25e4ed471b09f9791e8abeda6b714b91919504b71364eaa3079da3a03ba1d4b130a39dbde2208f9f9ef1113b9594b91c1d261270721c09b67c6e76a373821e0e8305b679f44381fa1d06a504547bd04aea5419dc43883a2c99a28830a58cc6d46e720e379414751e9397aec0a64f27e878993b2766f7b841922f714ea589b105ef418d899c4cf712e7b9ce44c87c8ca7afecf9dc6c126d340891878e610f2321ecf1ce5052b67a5cfa09ee711b679f4848ea43d9e8553cbd462cd6ec3)))
(br 68
(br 91
(br 108
(k 7 5 10 0xd33ad491d65f2e8f913b3ad0f114695461a0e5d62610655883b9dd6bf1a618e36a31224ded222e5ea486708b97d1497a22919ec4ca222c3f86f45c3ceb166518459bd871b15b8d9d6d30d335887cdd1624637132ea144588b878a310e22ca3adb0e36245117584f14691222eb69843a8c699ac9ba2d1b11a9b94590c462675)
(k 8 5 11 0x7d8319cdd627e3ce126b3ec0493f98d062453b37c6d860d745079d35358d835c6dd7091377d93b3cc1ce82eb29b750779d9618bcd6369169a143cceb9f8214d67f1064bd461378a944ff1b6182bc446bb558d99c25f5d2690a6f10a6b69a94518854582ba15560ab99a76a37988b44df621e9312645ccd9e12145890a2e76499d47d90f0ce90c4d1642444d0f90a2d061f639c9d0f20e8993b87a2cde856188b06b3a93e5f86b58c7c1d6221d4ee1ac51dd42751628cd74114628eea48d350b1322210b33bb91149c1ad5e1b49d5053542cbeb6fb699374542bcba4de6a75111122af69a945585f5189d10613e9189d345589d399bda620c41a2d1161a1636e1))
(br 121
(k 8 5 10 0x3ac843f88dc4cba51ced1106f4587f1bcba22c753587f29d46852224ac9dcbcb48a342d2c9a4bd210f257d2d061743310a83559111261d50a8335b1c9d93b8a89b30c6199c88a8cea2bc699469f528ab1a642546c30b62bd362bc92296768342afc6194e29cc346849d249d85799cc324861d2434cc630cce4d88d154a2bc75c4488d3461a2b411f61ac7b4928e5f81dcb67f6188f24c5f9345257e831fced0ab1)
(br 81
(k 8 5 11 0x1f639c3ba7e26bf0856cb1c5290a698f7242fb1eecfad8d32f873b9448dce350b6368e73aa154e3648494ee513ba68a593d4c116e7a68e7438d429e1e8589b0c4d8fb5f8ab162fb638a51c2756182c5f6c70cec3ad84f89f6cafc3653e55b1c849b25287316d0ac32f84fb1d070711634d13708e11c317638fb34cf71a6c30fb44dee69b6444d564f98e34d86e14282fb0ca492f6193434d7e1e58ee15293b149157135f91361ccdcb1111a538d95347728297085889b2cf0856c83ecec88a9443cb685b697c4f85f97941468e787c4c0fa24b94c625ee5888856ca9d871b)
(k 8 5 13 0x3dc9d93b2ac2462e5594c17ca73c95e3f7582ea7c8b9174f89155ac5f6c704d9d6e7528fb2cd9e20cfb25ed3117134f8418fd56bf1626793b17e4de5e8b13e22cce13745cee5ed38986b2c44bd3b9fb4df63ecab0919fb647da5e938e599dfdeec30eb09f7597c58a0d7e126eb1c25b035a0d62b3638bf1c21c28b5f9d43dd56458b75b0b631d3e4cc28cac4ed2b5fb85165f17e3a8bf70833ced628361c1c558d906f558ab25f69a6837aadb206f55cedc313136157871ce6f4586f0cf3dd3e299b8d30e70e795c3cde8b2f837aac3794d0af6587a2c9f8997422b139d95625e9f87387b9d4eb161c6c3ac4fb4c7289f1573b4293b2ad4b132664cdd7075f869bec5794aeb09375c1d8e8f))))
(br 62
(br 121
(k 8 5 13 0x30c8310c51d7e2fcd3a4bac6183fb1d0613aeb5facc91a5620e0e5e48f5f8a361d144bd5e5f8a6a3d2ba89234ccaf1988d30c4785b17f132e88f0bf898a341d546b4d11f1f91e166bf8986341a16771522263820d7e694788319c998a388b0c664446b04f0974d445068f0c634d0e8506991b2da6c3691997a0cce2923f5184e91b1310a833fb0c23e9a16c2d92fa4a6f4542b1e76a5242146974544ba6a34c234979fc4e2a7720e44c6f20e2a859da2229c294d62acef492424845191f5908f69d249a4ae6e11e851518ac1d073b63841c1c8f841c1ceb3508383a148883fc4d1f3690aa51864ed4628d1f41c557ee119e12f133b84595ccf579492bc41c7c999a93520c4dd242fc899dd45248899548fd241de27452e88d4ca5c5f857cbcba45b3ceac9)
(br 131
(br 65
(k 7 5 10 0x24e8acec9915651c9eb9e7685133a389939e76d90ab3ab248b885758750b159a1646c71ce17c33b9d4a25e14943cbe671107f26646e772846a1d236caec1570f4e91b1a4274de34cec636c8bf275c2c3)
(k 8 5 12 0x4ec9f045a7cb14298eeb192588eb4cd7e3251eab123738b147aec2ac9f3ad7e27c8faad8e156b15da8c5f85b4588b1bc4fcd25b43899a1446e8e0b68599b644391a87ced46c319219e85398b10e547aee460cf6c93b1cf4191a5ebb0b155b1d461279dc54cf0a3558a0cbcb68561855b24758b155b1c48d564caecc32c89ab2427d462c48fa8d56c70812d9b27392328cb155aec7b91621452a34236569dde546c32fd6c27d165584d13ed9758ab1569f63933364b367843bec22c4590f357096c5f962ab13e529bd8619e5599231dd62ac87163175dccc649623255615643b95772347846cec559414f9d6bf0b17d9234f92355b1c1b28d1564450eb19986c9ca8d1cb41918729093951a4f97aec428a53388521f3b45885a09270b193ced338ab0d4749))
(br 136
(k 8 5 12 0x12b3dc698b1043b4d0a485465f7d89f0a527d1ed31164cacc528af4c8a547aac7393e55a8e261341cd3e34c49d06ab9da1420d3228cea2273f1064589f69d150ad975afcb0867d84e13a94a4bc89abdca33c67b951e1d667b640bf2f2686d70a949d83ba1e262832373b9546bb1a66786d162a510ecf10f7f8d81bd0ecf2942966e4ee7ed37d859a4448a4e2cca58d9fc48852c6ca74fb4c55a7a19d2f3b97e8b8988999f7508db3c4dcecfe48b95ee4bc7bb3c25f1358d14a79279794fa6a945394121e462373b10f337b91b2468789b9546c3)
(k 8 5 13 0x64839a9d9e9b1ca395ce136756caec9d9b213efb13e27dca6cc4d7e524d91ca3c9b2870830ef4b27b9d76394728e58993c39472a94b6851ee25e2653485226e51ca97ad85f44e2b3b226043b4e27454b8818ab6429cad827a9da74d9190f14a8b89b9d861162928572c3c45676f72466caed9ea30ab0b37babe6a29c8faac156e59e8d97bacd9e36452821cfee58cb9d763245794d6caed1e47c5b0b14388f55846c55b211b150daa533dcebb1138a8a507ea0d344db3c8794d97c4c454d24d4921d69aa77388cc3c52a2b139db0d465053b14f3d3dc37b645986f67a2a0b26921eb11378a853a6e69146b1a6a1cab10e29d464f46f6cb3dce21ca31ee7728e87c642330f589157ba0c9799e29445b3e1e09b52a0def372ea3967b139db0d0b1b))))
(br 66
(k 8 5 12 0x1133844388ec6c88c4d1eeb039759f6798eb53b3c839a611a839ac41d264d29c41cf241cd68379827e46fb41db2c71f617c4f8ab4188b89bae2234c22e66cf13a69a1e22e26eb5b85b843a2cd23853f4924e524834fbae0e12fa49ac26e3e26c9a41c1c27cef1579afc5fa262ac9110e738d389c8c7d84ce6ebf7bb3e225b48ac4cf71ee1a59e0cf878e65343a9c7b88a8ec36a9d0e9b8d8872fc459077f83889826e66f767c442465e0ef2fa084126e7621e4616c39a9d9f1b72834e467dc444f84bcef13278cf19f0f4dc6c26c5fa9e1ae5e838abcc438cf49d7ebfc1dc2c3)
(k 8 5 11 0x16ec911e692642dcf32986d15e265ef074184bec2b76ca345b8eb7985da1e0e1e6971763ad6e256973ade6535389dbcc48e5ebb0d62ee0ed947d145882aa0c31cbe1b2bb41d851a2c43657656676a886caeec28d8d8578692ad34b11c254464d246a4bcc315e61ac6c28d79c5424d768d81cc932fc1d6e2ed32106bb10e67adc34d6e03bc4e471124c49b3d768f46b94a286b7089730c3f876c94d8831f620de6bf23611aaf97aec5665e4bd097b879cbd7e27efb1262bc8d4bbce8ac919e20e0ee54c8e510ea68c334c763ae6e8b10e3ad163ae26770f3679d6a70bf9a9b22342fe3e1e6374183a0d6e75)))))
(br 140
(br 114
(br 91
(k 7 5 11 0x6da36e70a52ce964fcb6a96b39d8b309d59b3e362cc59afc679d4419298da95b70f07f5291e2ec41a8e37071865248720cea276831477727e2a0354ca9426a144790e5192242aaf2f7c86909f42a8c97aee0efb0e233d11468711f68d10727ce236e22751a6215077d8756ddcc7e36d1712fa4c1c468ea41c31be50afba392f3ed071464d5f6d308d87b3e36a1)
(br 97
(k 8 5 11 0x1f67f1306f0de7d4388955bdcac8b314e89b2c3c5668e1575710e4de8e7f2c23aa45ee22417d0efb0a70fedb59c3c9183ad5e2af79a829e1eb313b878a70ee87a769128a267b1b212a49023dc921f6a710f13b0963428e714a0cf97cb4a36114a3ed3d28a1636122852260798797ec6a588848d0efb0871eea542c3c9d8e72154e4b442cbc52c3e271b089cb50e25ef70a794c3c7b88b87a1c8f113e9130bf9989b91bdc4ed0e6789b5290b0f044d2475ab8511229f1353ea1e463dc48a569dc3d9f2f0ea17c7f55c0b713abd765225f3591850e1f11212e767c6ce2a3)
(br 93
(k 8 5 12 0xf767a34888b34451aa315e236c233d0788843cbc979f74b25e7d92f236e783cd47394e05b43cbc41b9c678ee2368373926b36125a7bc45465547da0f2d4ec83a5e3fabc9189bb3e364f60ee74c9f43e62e7d93b24e2621c832271d0e79199f09099918e73dd9e7d1ee3ee96a551889c7451a464ce26a511348d46f78887f1ce265f73310e48d32284e767841a1323212cf3a8cf3ed4aa38d89d09dd56662964f96a9499852a1ca4a76cf132276cf3e94aa327cbc2949ea484edb4a55f891a6c8b9d4399355249e7d51b9e0e71)
(k 7 5 11 0x7b9c487956519f436c7d2361e1ee7d14a7129d471b0d626ce726a26b4b9dc6ce3071ce0b61f271524eafb4f99e166db156f721e2661f33f44aae2621da68f1a639c9f2ae26a388828e899d8318ea8b4fa8caba4e2768b1578aa7e66ab22e518f955822d2f25e5b998854bd47494fbee0ebf))))
(br 108
(br 62
(k 8 5 13 0xc308119d86fd1e63f54689cac3ae0e1d669cfe2241d8e2cc3ed07071ee3ae0ebf58820d3f3f16608383cec82b127e7f93f838538a7419667a6961a145192321f2b1662ed1f3f67883bec5187db4c92f313f8389fc1ceb94afd3e5249f85f95afc89a7f2f1498994d90844cce4cd17492ebcc9f8de41a144ed0225d132529dbee561fe89bce42a361861a930727e8da3c41cc6439492154d9da8c1fe7623c7f88541ced8ef358c542ecc3a4820b0e2607fac4445131395824d844bd2b7fd3642c311a43a6ec77991113e4fd062c458bdf0a2c6e34d524348b3379ee27da6c74283eda6c74788d9167bcac7ba428bccc44cec5893e1fd862ee5e30c1ac7e31b1c4a69b2f7f84925a18efb18ebb2499c61a2e0e12e5d9668117dfb49019e2eff43a0c52dfe0b6ff90819e46875dc4d46a5)
(br 56
(k 8 5 11 0x5b40b3d86f309f5b897a7ebb4883cd2ec3106b70fb5d88ddfcfb618cf798f346caec3d6e4d9a87ec4c8e97e2ecc383889a456f3f14689913618695f8cf0d39d8b75fcfe9e33d3f20ebf7b896aa75034cfdfe45434a8cd32922a68b87bac448a35b43de9ad329aeb1aa7c525fa53622ab5f9350d32f87f0f741bcc2bb4c6a9f1223f5112b8894faad8e4fcff25f071119fc74a493b11bb6c85491ad94598a5a36b334cd58685)
(k 8 5 14 0x8d23caa20e9aa5174619ee4f4f38e841d1d9e914228523a23d1d4692b31c28cc77993b48d2f83d254a0c32aa349aa92752e8459d40eaa3838b70fe7ba8c3cd8683909071ef370f33dd86831aa969a122750b3a485f63a95fa4749ba92498f71ee8355b1c2369145c89cfda6b7052bdd0625628deea51464fdee9126879db425eff34d46a5a49070558dc847da0f3f9eb0d0a510a35291525e48d2fa4a960e0d34787fb0c8351a969a14ac77ea04226b79f8bf0ab7ba447d89b4993e5585ba4455e067f3d428f71868313f7bcdc16f3f61c4d4b1108d8e8a31fb298a8187139fbf43de525552989a44ea1a679cd47fcf441cb361a448383cd671d61a050aa1)))
(br 62
(k 8 5 12 0xbb39d1b0a727dce0bb83b9c59a0e8f97c4b4bf9871b83ceeeaa30bb18e2ad7749838bf21e53a362ad2383abd325518e44cee2265daad5e15eab8d841dce4526a39e5e1ce8327749a68d447e761dcbe5d0ab29c83b1e9b275191f1068f15e3305fc4cee2fc5710431d1e5557897abd3b1ad34618bf89975e71508f8988793ea30677998e8f21e1d6af236e7838d69a4b5330fec312d43e2e1028795843e9b2b61a8c41a3e22a51fe3e5b67589dbfc878837bb6d4613eeb0ab75967490c6244d6838383fcb751135370b3358a3a3e2a8379841bac758d63ec439ad4b1127e7d8e71add707222268ff4188320f4d25715a3bcd7e29aa529c631f68aa1c9f85197dee1473b52c445196628d4a146631ee872fa7614e59cd61f1b10f245065190f28d0e43c43a8c59a269155c1c3490714a7d9feea14713242838abcd8685)
(k 8 5 14 0x2ce0e2dd865d05f2ec545550623caa14663c1c6d92f51843cbd6f0fa685510626cec9d9d61ee798f7999357e8f04da482f9143b93586a3039da63da486f2366726ade22a50917d8737584d522fba387fb9c106e78498d3f8d8453cc759ccd62945290f7bb6c43db63dceb3ecc614a489362e2448ebec26a96761228355c44122fb26aeb26c1c1e5061fe931ff4726bcd8e0c69f41c83c3c07ea5799f62127f29af36d957470831a899b6cf3479ad7e2ac1bcfb48a27071217993f445336d831a8cd37d9214bcff1fe0ff41b9cff3f8dadc3ed6e83883a94bf10752a123d1b641e373d1ee4fe363fa687f0d397a8cc65f17e7c83fa3b3d05b3b8de1bd264d7d8a30ab26b1e0f3b03fd5e9a848f70914991b53d94b2d2424c73418de318911bd573526859c2488a124863653854db71b89a444be3a1cd3f18d23359ec3d8685))))
(br 80
(br 114
(k 8 5 11 0x8521e8e91a0877fc750b1b11a2128d4281f4d34938c1c2ac33cea256db3dc4f9671342d2622214ab00e27d99c5692fb13e18c969d48f0c64ae8e4267a8555c4e0ebf11a33cab226888cf2134d9e9d488a35464bc97869a4cccaacd418c99dfce29e9567d12691a961fc93388cf11b84d367a7514b67913b0a228d83aec9d84250b3d8d90f3e427aa343b3db60d3157d884a0c8d12f88a7a5253a7908d1a62a9ebec4692d25aa3adc6e0eb7)
(br 108
(k 8 5 15 0x10f22e7f9135b851afc91b0c9192f8baec25616946c3226bb38ca60e4bc558935dc5c0c395c1d47297e867a8c7e867cbdf64d1fb0f9a9d459827eff61bcc1876d89ade428513f7e9073f4ea2fc19c3ccde8b26d64822ec1473b147297d93b89b0c459d65d88b27c871cea367913087339134ad168528d87070fb20e8719ea3045cfdff1361bccfb1502ee92cf0c340bf41873f43bcc6185f99f2b226f940a8e2a28c69afc30e1e7987ec55472b18630d7e176bf9f8f32568db0c61a36bb96851cac5d8bb236c3959c653071865b85bcfe5a0974b587073e43e62a4ae3b7b2365fbdce210eab12624df2bb0e27c84bcfdc2c37ec4ceb5523a34d6e4750720e1563bbe5a6b72421d71321f2f8eafc29dfa8d83ec6e4209fb3e971b12b978f70a74bc44956ff9fd9637138eb0d0b3d)
(br 158
(k 6 5 11 0x236ff3ec5f91b61c1c5d9136190744c8390744c89dfe5f6122617e0efd226888ff4459ebb2264459ebf519111471b44c89cfc445f6cf1f656e369fc1d6e75)
(br 164
(k 8 5 10 0x3ec2ad7e1174d61c1c28c972e986f303fb6c2ea1d6e9d17620f3544d863f4439743f626c3798db44488b3c88afc41e1222695c24ba44c9ac1dfac35189abecdb1a66d8db89cfc445f6cf1861ff357dc1d6e751536d9a63ec0e651c4d12d3a394713f0723e3cd074f91f97c2433e2e47c79c5e8f2d0ab26895aac2fa7e8e5160e2570f266fb67c457e4cc44cb44394e79a2620c91887959344be474583c2444d1214f691f6871654494583c9ca2c8e7e95c458685)
(k 7 5 11 0x10f1070716e21c7ecad8616ebb10e2ae0e3ce56c32e895bcc5d855c3d0e3f9078badc8b151e656e0e4ac7ea6644e7e2ac25e7f135fbcc558a7678a741c53c3c44c4d8621e2ea38a9f410e4bcdde63cc67b6d6e1866782ee1f113f6b6a31119b87ec5586f39589fbcc4ae2afd1fabb0976186da5de651afc9797e4fcdb44ade26226bf1139f8834db0e0e75)))))
(br 66
(br 88
(k 8 5 12 0x43c8485f89895a9e1ec31b62422be3b0f7d859bac1ad666dcec3f9f651dd61fc43cf2a3619096998c212db618db4ee5f4589adc1b7131d67d8eb292fb638d33acfb5fd7cc643c34df7759d85161f4921e5f8c37da0c9d8a361c4d571106344d564f8630e675a4c5f0c62f9ad8e2dc4ace62ae6b0f059cb50649b1c879357da8d870727e12f51d344fd07a6add3b27e4fe3a29c489fe427d93b29b097291d29b099ac3d871b)
(k 8 5 12 0x41c4f87d13f0983afc2d31d22709288cf2f67dda4979ff2d03fa5f13097d36276128c2636c31a65f8c74990713b08b37c86831b4458617e3fc9131d044751669be56e1866f090dd68288c4d561f669c44445f6c70f734d8e9320e7c86f4ac5c4c6d31469188b0c0d64fd166389907758489be36445a6b7121899fa2271d1135bd0636ab228f729c4ac8308b39c4e22bf14669a0e0eb2ad7f3f1ff2189adc43d1605f2e956360a70deab89c6e3a2e28b1165c45a34c8b37a4c898eeab1074ad16bf1f633df246e56a388b0ca2d9))
(k 7 5 10 0x2370936439d46709f48898e27c88a05b215f079a83ee22c746873212d30e62231369d14839137c907888d39ab656e550db6798e1dc5260e899747f85f83b1c44cee33e22bf5188d8db33e22fb1f646d870707ea2cd39fc4d6e7522623e4b62627e5ebf22643c3e5ce16e5b132eb0c3b9163ec1dec22134da5c4e3625b075f9d546e5))))))))))
(br 88
(br 74
(br 105
(br 121
(br 134
(k 8 5 14 0x11f14ac72461a52ec90b21a4c99d8414e9ec4eadc4e93b13b9fd664210970a467a2249fa8246b26c25d077165ba47dd62768bbad8e1d625d8e692e8590fe8fbad9611247c4fcfe8d8778fceeeb6d488aab743f83bced96276c93d8775bcfd3b39065a1e7e25c32d0f3f348cb1b44d9669203bcce7e690f67d0ee4ce463ec4b9de7e9164c9417f3b293559ca4a27675a7a5b6924d1120af9dc85ba2fd17758c99198c09743ce448d5e4bd24d24885f9ed4912635a1eb33f19642432ec33923e91d24ee12f1f425495f83f92f392134946896ea2925251b610d325369414249da8359091cfce60f6774b89332c849dcff498a9241acbf27a7b9f848a3b53415d6194b71759cafc80ada2cb01ac85bdd4495f6bfa4cfcd23ad3d5256522a3ad7e2fd155b98e1225c4b89339cfc4e67e39afc4fe368f89fc6e6e53add1285)
(br 149
(k 7 5 12 0x14f42d1c42adb3b0c62fb246e86ed640bf31ad759a4a162afb23652d3f27f399189da5c485333f29ea5a7e9cc8e4a14b213ac24a7a3b9fc24cfe4be421d6591a50ec72aa1d69b24a4e46a5b4928a9477598cfecb246758ca9249c85f98f7d9fcec8abacaa55d2313f3bc56da85a4c1432dd651d2e1428da5c2fc6598d0a8dbae7a4bc7f2fc3fb2c48c925f997391421d7155fa169309)
(br 139
(k 7 5 10 0x2dd1d1571f121126af0999696548444cb6727f6e9394b44b4fe4b672c72424b496ce4feb7063cfc63cb62a85a4bec9198e23eddaa8b71595b9fcc716e91b28bf165230a12de7f659089ba66990639ec31cdb594ccfe3b012c6a19922acc791846cfec1d3c649de7e31c5f9ec63c8e024fc9b1154fcaa264fea3afdf725)
(k 8 5 13 0x9dd245fc942e94909ba0c964efb1f617e974fe7a2949dcfc529931592bfc2a93b5b92f4ec9dcfca52487709b1ecd2bf0695fa941925b5b8b73b93b5fcfe4b050922a844933815f81dd2f1f23a7591b3ad5e0feeb48adc07b4b9bb3b276eb8fafcc64b43b954ab1567b23e1f67f4cafc8d91d418874e93b5651d3f87f1068948ade7f01090c9c266879fa162a4840f64995f3d53c9a9f9390f74984c8c8493212432926127793da64ab1d8093f197390b89ee7e3654a09612c6ca1497a9e7b269f4a54fe47051b264c564ac7))))
(br 91
(br 139
(k 8 5 11 0x1153d8939c9fc0ff4b3d87f9cc7c2443bdd67e2367f6ec04296760c9a7ced158dc949d8f9484f610a489ecbb979474ec3da76435773f1323d87b2edf2770febf92c4c1ec5d9dd3a4ec7c9dd5e524a4be50a22a8517f2510a126bf92decda44c448ee49abc5790e3baee420ee96be5224ec113498acd4225baa4c8444a6a3765b1b22a4b4995fc944492d29f497c84906f1955f4f22417cc68e9ddbb393fbec455f606f9d9ec10b398d9fe1a13229e7f9cb74438850fb43cee730d3287f21442cbc1ad5edd057a44859cc3512eb)
(br 137
(k 8 5 12 0x12d224132858ecf48fc143d89ea26370109164a0a5fc9422a4b60acb3f91555d334b484a5b3d04b8f97f434287f2fe4b491054293322a9fc7ec2137a0b9c8fa7e27e8942cee362fc4eb264a2149f93f0f69d2eeae6d13a5250b33019e8289ad9599fa465f0d28e9391509926f61afad733133a3d0e3a50c5fcfc4cec29e87f5fd1e4a10a631225090d18d0a871619293f8ea665ef928270ae622a1aa1c32d0e4f5ff1d27a46e034711232ecb3bb0857954155f25d8f957cf53219632d0ef92769928e9e86b7f8599f33d2fcfe26464c5448be5433bd7e4b21)
(br 125
(k 7 5 10 0xdd1dc43887428fe6ea642ee4301089529ba1ff2180c6c42877af9219d8e58d9272fe4b150bf8e9334e49cd06364751b27290a373d9b844b844f9393b8d60f931a146e9de3b5f4ee4e177594f49c9396e8279adf2651f2bf1222453742a265f0d)
(k 8 5 13 0x2429982a5f4b21a2cc84d0e0acb26a86a0a57505405223b90524b0d3fcec92a1232515294358424fe8528a261b1b042a24a785095e48d3cc62267f218089ecd48741490935ac82c9127f2e74f9ccee1a03dd0e430107b48844c6c9d8d682ce50b0d93bac4e5432663a4744489c8d6b37293f56e431b808852767f1158d82725b48a0c2446e7b089aa9fd6735091418488dcf64ecfe4e54a0ef498ab941fd6641499ae9157394b218f933041672914191b2424f0dcf65254b5b27664c544e5ca236cb1ec909ca6908736a644292224642c93289dd24c9242bca64ef3f024cd7338ebe64aff))))
(br 101
(br 134
(k 8 5 13 0x495c33f13593a0aeb03bc95f29fa3e374215f31d89aac9e8649f224a6d95cfdee57cde4e56127240bae3e24af94fc4e4de4dc7c7ba3f1355889abe7b9fc7ba36486564e489a376109612d1b2b3fcfd0f3b13d4f92b1d67ca7cfe26c9f043a7e12eb14e0da494ed933f8d875a0a9f9381b53d4f9244dcec414a0e4c92106b39dd844dc963ee724a0ee3662a7d13d6cc7ec223f3526c5467b1b0929d8636c8469fc24a1c579ac364fe57cee7f61758852131f05b4287d3fa7e870fe8fcedcf2314e364a72264ae4a3f4393d0c7134f90924b139190926ce11b2216b33b8a844eb24e6568710f3b6e86f08589a7c204df3b1ee565f63ec7dd647e4f522525391ee4f5f73542a1df226c4f89f9ebec49d3d4fc4cf72f)
(br 146
(k 8 5 11 0x871f43fdb43fcec9d93b161a7a772f7cbdcfb06573c143867a0ab3bbde420ff4713e264fe97c8c55bde561549f10a27c9f96ceeaf14b9ea447389921e469d9fc978fe1fd3e1566f27c5dade4f9fe564bc90d1e7a230af0ff3f918ab2bc9f90e7f9d92b0f63597b65f31322646c1deb779524da4146d03ece60ac7919414ecc73262a2446385d154e631d219ca6446d2148b2463a4210ec718e73bc95156c9ec859247446e7e519c995661ac5850a3ed233fce4a1a46558bb9dc5446a2a4ed3d11c4df2ff)
(k 8 5 13 0x4bc3f9b2132f94563aff2761327f1329d93ba4acc9ca2ac722b217f8a1292c78487b0feb3224851616396673cf60b1f0899084fa5f3d1397cb763a1763b90aff1273b8abec7588f88543ced2f7b88fd252f24621c40d265eeb848b34548acece71474e4feeb16649d5f2372f75cf60b2b22a1b5f227c264c27f959211132d1fe1fd217c8ff097a1c9f8ebe493612564ae5a996e856446a56873fc5428e7f95c143f8634f9059d9f23b85593f91c543fa770595a1692484449b227cdaf91f24b4364ff2b829247c9211216ccfdfe1f3215787742484954a182abe470c8db3210aa8289f70cacfe9912d8292daba7e4bc2ccfe9dc165627e2de3d097ca167b13)))
(k 8 5 13 0x23f051f7350ab8489f82cac959fe2c2ff22a8ba7ccb251128bc0445db23e490dd489a2e45d1d7c99dfe578872261f31744db26d1ecfe2771f10e47cce1dcf7233ec1cd563ec909ecca1ec3dc8ceeff638498f6fb1174ac43aee2610e23b7931cf66d272857facc10e6d2bc3d9fe2e1f445cf63f95e5589be57e11c44e7f3d126af0709ec9fcac27f793dbfe4ac712d898ff48c43a57139e895a1c2fd0f3f10e21e2621e3af922645c873288bc4d7e7b92aee5e4044969ed924a7f1256c8fe7b07f0ca877f8a180c8c405feb320a59cae3699))))
(br 91
(br 93
(br 137
(k 7 5 10 0x9921a4bdf33f1f24cb6c4890d21aeb4c91d24a550fea12669790d9fb2df361149908670f6557c8870db0d11d86848c84557c9967e2446d132419fc7b6dcf49e897a4e4a0fe4187fa5c947f87f9b491418fe2128d3dcb62f0710f9d90f4064223a96d8496c462e0f71710e2bd0f90a0e9248497892a1a439f9254ea1c123254867e24667177c91110e87cbc8bcb61277)
(br 65
(k 8 5 12 0x2130d04cd4e3614f3bcce8e2bc694566e2665efb25e486363e6a646c266365248ebe667259fbfc3e432a95153f9090d2a53e47cc55223e4c236c92cfc12259888d31b36c3c978916d901286246233922b098d86e8d33b1baaf0ff92cb41f3253ed53968dd272fb57d3cca1ba494d250e9f1b0fedb2221b69251df24049ca4353a7becee4542d93333bfc06e9947e5b7dabd371704b667173088da2f393e41f3258bd8d224450f1152f9fe879b48da2e11184ccc9c9971b9f91187a450f07)
(k 8 5 12 0x109212909861e37487a0f43578fb20f3f1f65f0ca2364c9a49f0f08da6df69f8772f8888c2772224f87ccd0e41c5f142489211231ba1c3cf60652866f170ee164caa782a994a175c3c508a175bec484c232c83b9ca21f30f24a4fcef172d8fb1f6591ce9690772be4cb431423ac5f9e8509cef932886c5c8bcfc3edf3213ba0f333f98c21aeb3f85f222145f27797899cfdfe4fc869b4504c636875924f9329fc7b12f7c93a3e47ca7666778787f0fe630fe4361e771d627487a1e673f8384dc3423c1c878da3f88f1f24d62b0f0557c9fceefb20241eb623b5d86cce2e93)))
(k 8 5 13 0x212db12741e7e8489dce44e67643cd63680841e36630f713226599219d859c4e5ac92664ee424d60e0b342637358683cc867f07dc84f925a6f3f98c3f9ee26cb9ebac8f87b648f3a78b33cd360f6b30ee3db6c6d88ab25261ed665b8790724a22e5583b245250f8bbe4849152130d1f71764bcc3db6c3fcca53dba1270d83879c34a7c541264186c1d921dc39e1b0784b2c7fa3616c49c3e7e44d0745d0fa4949435070856dafe127caccfe1f673926277496597448b5445daa870656493549cf926b09868b32fc4990959c1e928520a8b92d20b6141e267b75a742731746d091ba374c7136d863242931267f7593716337c1c4ed2221b074edf68324aa38fb90a0e3744fe42838fbcc27aeb32a0e0f9488dd46e43473b883c24f94843acf99ecdcfe3e47cc849091c428854c8db449947588941cfe6f35c4d96af))
(br 93
(br 63
(br 76
(k 7 5 12 0x226ff1137f9ec8792589be41ec3dc4cb6b9c3662663bfd1a236ff1f543230eb0a32141a6c909b67d87b0c6f98b8928db45e867b89afc8e93b4941f54311476a236e86444ff161658db8894792c4d433d91111a65c35d621e6588bafe4a5512644c49afe2244d9687197217c83e92536421ae731b2ec28d2223664aa191cac23691cae7a8692521a7d3ed1a10513b9c9550949cad7f07)
(br 101
(k 8 5 15 0x12559b649fbe4445b28a888d467e938995f08d9292d1272b1b2494f649cfc8e8783cec9f8fb0318fb25abc1d09af8f916c2ccca23459cfe27252121b4358afc44fb41cc655425f235076af91a424ca435264749ed3c2731b31995f6424425673f898f94d408a3b24e975f839250e4fc84884c367e630879fc4c84a2231c1cf7230518393548e122232b2770d26691c1df2e706d3e88adb43d96caa48459891ace3648c0febeb383c948d91b59895acd1b8391d24646499c81f646247379587d909b448656899edb248c59949a89432b848550512ce560a24924ab39188ed46268716655e468a95189cedf2ff)
(br 106
(k 6 5 8 0x11788bec87a772505fa962f492362bd23012668d8ff92836c9457c05499a964065afc8c91b9c924cc9a8ffafc8e9309)
(k 8 5 12 0x29f2320a9dcb44f50d12709918d996d448294242484aae550fc7ca12a1246d90dcac2ce7aa19236ea1c8393f75887c8e0a15416656eb0bf43c87c8d670710d6c849d55f3139d90f0ceb344c22b2ba4c246b2b25906311cd9529426d0b790f91aa749958b797f49899562e16431cb683b6489a1e43c95a5a8783cec41c91166724849dadb2b6c92310f9595613051ba15195c3e92154d992841e922fe4b3f095d44aa84c3c8e27f0711b2a922292cc5e871103bc6c0aaf9899fe44507498fe7610989a1f11212a110d89a0e2236d4e457e570991a4c8da4212f252373595bfe0a41c51106a492b888488fc732c91184b6c2865588a0e9312b2a872a232b91909137a49562605d889230910f1186e55a19ee2e8f))))
(br 77
(k 8 5 11 0x19c3b9449784ce4b077fa1c809fe4ac9ac6c3fe674983cec759fe4ee021f72b266ff1b69317122928fb41c8094983cec59a93259a96448d17998eb95a03091ce246f91f22ca0c3f4395e11b95b643e64b2101b5f32b499251f23591a1dfecb1d657833a3441cff36875917839b4c63fccebf3e9211d63acf99099d062fc7cbfd213ac41e4a86b6412b839172ce4a691257f8653e523879d71db098446846cac88846c6db24f87849be483acc468cb3649f237f8ff10592caceb23af912533882a4cd920a59a892b45e5b075f9b50e99)
(br 70
(br 76
(k 8 5 12 0x88a1c91c6c0d936a1c9791e2ce3673278249ccf70f1f20cb91a368759bfc0e6db25e87ab82abe5fe4fc731b2673dc4c416262363e626578f973d864a21c7b8082bca30184845c927b1134390d1ed1e2c26d24ac77fb2caf8e99433a4a3e86587fb2e3a6d31c9292573c3c3d8ff1fe7b8e925739950e4748ec947da1e4764b431b21ed1e0da7cc764aa11f2758eb0aa7b4782a9ec44d9673a1e5e4755f0c7659cf257f9430aa7d87d84e72b11e4188f3d8444e67b5987d1b20d64a364fb614050f07)
(k 8 5 13 0x95bac75889a5c7f2f24a3ec3c75a2e3ac3f9792510e7387d0c4192e31c95cec4e64b177f92fa189ec445922e73598759171072f24c448892f24b650f0702d95f6d2db1313933a4cb20208eeab45e4a5b21e8893392915f237482a1a445ba93143091112d91143be4c23ac89b943d887a3c1c4ee0f1b09320eab92b3962339113ab887839390d622f9b69544b89babe3621a413962221c4987b99d561850f117cc7425d5e049c5ec643d260e4143da0ee512bafa0b3d88c24921ec7722f13222899f2610b24acdd309f5b28f20e88ab2246ff15e97c363a4ac1b6360cec71b4af83c9436c347da2a25b13226f7226ff958368c733bfcaf83d24b241c273057f91f2b22a8687b3fe567d6c8af11522725b893545488a267fcac39e4621eaf25b69549788f3d8f71ee479247b913b09850e2c2877fc75f2cb))
(k 7 5 11 0x8ba1d7efb12b82bdc4fc43c8e3b0f0809950e4150d7b8eb1ee5fa1e572f13f2bc86bdcca95c6c5265a0913bc5e022433b202af46c9594f9293b122af80ce43087d3dd2657a661e1dc0b7233b8919dd230184b5427b0d43850dee49246288bc419de5e57b2ca4891848936590f1ce1ab338bafd664246d125a4949849246e91b9e8ee7b0be9685517c144dabf49a642050639b2d0f07))))
(br 101
(br 87
(br 131
(k 6 5 9 0x4191b39aac46d3e4264663035b1d561553f27091b646ccee1a27279ced2363b84a88e113d6c98e1a6382358e737986b20c37906429f2634fd8c41870a0c70bcc84aae1a9d)
(k 8 5 11 0x11f21a26e3e831ba2661b1b22a454869131b07f7c9bb5339b6c7ca227091527e44c6d560fa70aad06157491068d3849f8de27d067f91bec8287f4358e47c8f9369ec34c621a9b414a989b26b3d9184e6928693d9ac8e3e634fbac04dc84d32724ed98a93f27e1a492b644ee928993c55f616c1cd1213f3f286892dc4426cdd24f3f88a0b218f9090fe2473f1073b708419332f4db744d89b8fbae1af308a9133f1153b95c9198de61bc48e123cd125b6d93d24a3ae4627b237ca7c7ca7adba8890cf44290d1b255d24ef150fe264a0904ee9eb74888ab4f64227c288e6444b6db3fa264e27aeb1b3150dd4c85545455c7512db0a5cf4aa8abe51b13))
(br 99
(br 63
(k 8 5 12 0x3ac1b323839feb320e20d3e0737fce492925a491152686f31e63cd06d959cb4455263fc50c76f359bdc2131d7f839becff8a873127277589dbfe0e20e9120e991e625b3b8393b8ab6443551f649c93b65097980b75f95bcdd628ef3132849ec256eb79949212a4bad275f91a3c4487b21c0aa5b3ee86f38891183893d461224f091fe79c54425e7110f37da2259e1323083ace2a485073ba48265353ee46799245988325883accf62cc1f8967bdac9c86d25d7483b65261f63edb26543cee1a1268741c1560ee1036bce1a8390d12620dff072cce43990699107498fb4387dc5507799230fb8abccb6286f341b664b3f)
(k 8 5 11 0x1ed0722a7da0ed91d684891a4cab83cf41ac39a3de61ac7dc8557491f6454997f896a1a59ac8671ee3de1a265fe37079c96220ee43a661a495ff3f8e8434ff369d71d29283b641f64a4953f11d7f8b38389fbfc3fd670792956c29920e23b3f23b3988855a4a24e68d06910a36a667e1b50d20e121399ec152112122a679dc7c10e721b5234cc95fe225091069f27a0db392664a4149c933258f84f60aafc8c4cabf2537820e4f5127237907254fd8c154f64ac2bc8c8295f92a131f4fcda24aff39886a4a4d1fe7337ace0ee1))
(br 78
(k 8 5 13 0x6520f1f1099586ecad078faac82a7c37549909152774995a3c41e3e499131baf3478216124d5b30d8db8483907928f37b90e4551b073c6e0e435b7251d6878f8dd090b264b1b7fa6caca0a44cff4165648ceb1d6e74d925142874149992b4989359cec9dc9e0e166919bb1b247051e621d2b499bb0d0938689f24c79a0e4b079c88712b0ce859dc5424e764add705105918fb8a87b0afc9eae91cae0f2513549840a4e0e48c739e69b2e81f527073cc739e6499278a89352646511ee4b0d6485d10b051d61de266ec8449d0620e8e3ac3e93936a4c879dc348693e12795c4cf63dcf3599471274fd273b256f38389f91c95b208da161b51286127f)
(br 108
(k 8 5 14 0x4552d11f928e1247073fccf1b09f25739868f329c919e69f938919ecf34dbac2ae721dec224af310d95aae4e1f26313b889fe6f06fb19ed36f7033c35497581dd230d7b8ab1223cdd68f2369f22a83882bad079e92545507a49564e4ad071f6839153ed0786c6dc28527648c91cfe1a10d49c8e2610dafced238384dc1cdd2220ca930ef1524b1190cfde62771f0afcf53b8fc444ee3f0d12b9cc1c88a2627c889564e20a869f647512221672b83821c92471746527622b2b79906b24ec95be5232d2ca968f32260917cc8d0e1ede73d8888d1949909391a1c4990e48ec248e573b8690d4b48d83cfdd602aa5621e0f3f49cec48626ff1ba8391144d662ca2ce4a88cfcdd90bcdee10d9e837c35d64360eb308383854656839bc26b0537acc5060e83a9a7c41a0e8a9baff1fe494994f8eb3189f13efb27aff9fc8e367f)
(k 7 5 9 0x26c83cd49a8226494fbee42890899fa567d8556229f83ce47ca4e2772b83844d3f44bcc3392179a6e221372f0afcae22f384cf49c9394f8872468f2721ae124f5f29f9a80c69f249f254e13353f9093e5370d)))))
(br 99
(br 121
(br 112
(k 7 5 10 0x3dca4c242ce724be7a8ac1c9186dc8d5e48c1ae7e8511791abcbe5d4909a44289f9dc6da4a2427f21aca66770d0339b4af83819cda2ac1cafa4857c1c2be1b474c82280aa599f9fd664b8b341c1db325)
(br 147
(k 8 5 13 0x12b88b6ca39ec3591110506133110dad992a7c258b636d069d96f14a36d7c88d0c36a0e4a93256648b21dd220ee90924245926cc962a26e933690c83a02455070d93da441edb2a59291741e932d22a4f5074984b1f7211f65246cc551e5b41abc3d9b7090b2325262965a41c995783ec1c5060f099e92d0449755e64c541f5930708952c448aa0f09a4a348390712699848a51ec1b5159584f9b4f65b03d9b67eab024e6e653da0e9920a2ac9383b264a4b41d753969ec494c91ac125125ba593f75a4e02193153ac2ad930712e1ad563ac8d398fb3ac4491a930732f8933baad024466f3f20288896b260e4dc88cac41edb159fa144b9371ac426565b49a3c3ba9e27e2e809258883f97e12202894f480d8e4213b8aa4b07649099b9ee9255)
(k 8 5 13 0x832cc75a1cdb099429113edb27b13f88911838acc46924cd0780df488a4248483907579077bc56933b1263262a598bf2232b456aa45d2d19315479171263ecf61ec872db654a3244c9176495488877a4a0425711a7b667f2516d82823d0595c2622424fb8e8670b320888bace63bd74829b4424db3d1661932f8ad061a2133f0b6acd119fc5464a5e455122133795a0e670b24466e22ad91052d945268fa481ff0549a951d0da968b3a496449b242a95659a664a09fc8d072aa13112127dc7441d6584842647658893f2224467f2b4cc99d9c95cee2b490af8b8c98a81ecaa9988c96868d)))
(br 131
(k 7 5 10 0x10932442885648579f4479fd06fb093093a4a15922ac4ed2624ec70d4691720c8b9154f676933fbac3784f1be564251f21e426232b398734c84acde44a4c6c9cc7f8ff366a2264d9928928bf9fd8e763fc0dad92349f1f919edc23ac0aa47758de850737f80b26cdbea34b8b852e76c90e132b64445b2a5919ecfeb3)
(k 8 5 12 0x4b839d1e2e47452c5cfe45c45e3a7f3842a895c3dc3492cb6c1dce64190f14e3843f8dabf3dc5db61dc124551fee117aac3f9c240495c3caadb918ff02a9eee13d9947f9b246cad66126419343d8e61127317cfc87c8c49a42eb97a644ecf6041d0e03176d9d640491896d250b177db540f74924b176d9d6414369064c92b4362edb047c26928f933133230f62467b9fc9e1aeb13f27e593d92322e5b6d9062644c90e6d9ec47a0e86fb3f853c3cdb0832c9b22ae86fb20a1cd0e24c6786bac1ce1e2947395acc84843a0df63ec414930d75a3c448f71553f7d839955b67587359a651b11)))
(br 100
(br 75
(k 8 5 12 0x43d3d1cf3395883cf63625b2b12341e7a4f6a31b3f842656496370f12d42657071358d9fc9b6aacc8790f999076a8770892127787b54154ee43d0b079186aa24ac9094950b078d8d508989c6c3b94942444c8e92a450b0711310a4b64749839564e48c8fb5536ab073cacfe4064e4784b56647cd44ed47968858488f13a1cd132a9ee932b8388f8ff0f14996c1daaeb12b59a1247c84a4286ccc40484cac276770d99d7d362ac156029b20a4b61241c9dc56922be4cd570792cae4ef3)
(k 8 5 11 0x47d564fa142771b4250b073549092d2471b4fc9c4248579883a36854f9fc4150796a6c292eb1ed3e22643e46850879ce0e4ad1541de7255587b1aa5460eeb11722f2583892c5d1e759e6bf3f81fdf70d27691cac3f873c5e361fcab9190775b54338939fd153aeaaf34da74245f645cfe2ac3facc48e1e5593e12387accff3d1d61d62ea45568f8d8759ec75c9c3ad0a495173acfebf13d9192b92824cf686104f6b31f246e1a4ee4a3ad3a0877c9544ea4649e772b3fa6e0e494a72343992133a6c24b15958eb20b3d598b30aa7b4d9fde6d9))
(br 121
(k 7 5 12 0x115495470892dc7c454b6a59d67dc8492a2a455f649697172129d0eb426aa0f72124a3fe43332124cdef1113a2a690cce7692c7c3683dd0d2132b2d975023fd7d2e47c7f0eb4563e97c348ac5c19d2e4bdd62644c984c72157a6c49492d26421fc84b6c2272f2433ba48b2849ee7e21290a6c86a12db999094347dc5c27f0d8f9251f73f8b9fc4d93f2163e8a9498bc855ee1)
(k 8 5 13 0x43c8b88b9ee0e7f1aa9d10f26daa9711795a0e6a8f7444f625dc21326a90f3648a3e511354b62147c90a7d90abc888f9264506431141d5e4e9548ab85571327621ce64ed077b90707b8896c9093f2224c9ee1f173f93b0b64562e8f06cc5d1e21447ccd17839fd3a2832f1331720e41e7e1118aa3d078b9fc83b855e1ed152744ca0e41dc2af55843a2297096c75114bb5457a6536fb04ecb27f6a91114a631c2375aa5b0d5939361332570c3ca19f24c844dba8f2662228edd6a9fd5e266d511e1fdab3b384384e60c6d502acd4c68f99bec708a4a6f2788c4d2edb09b5783d9a44b4d284a14af157271329b1660854ecadce7f8386da5a36c7b2aa5c57a6c5991327e2167ad973913276976d9fe22eb))))))))
(br 140
(br 66
(br 99
(br 68
(br 157
(k 7 5 11 0xd30de36a4c126a3bce427b0a3698f31a7393b8da5b20eba8a3a9672631b651c7b7984bc1d861fef3698d31c269cac86c75460c68f25c579a6a318667a497c3389aa44499a6971e65789169d1c87b0c9a24c43d07a6b84f20ee83a4448986671671d9fa0c355d610614b2f23d26db30e1e1233d2931179cdc51c7cc75f64cc93838f91e5fecb)
(k 8 5 15 0x4440f327404c6222911e50622f1169bec49d073184cc464614f530f236d262eeb06f18d1d7d8798386341d3e29c709e44fcfdfecb1468694d889117588f24eaf08e319e42394932cc6122cb93cfdf62926322acb27f117bb6c14b3f3de2283b0c3faa634c1e5ff3d9181a6a726ce429d07a48d541e9a8ecf64e1b4535f7210db4789941d9e8643491d241e64e5fd3656404aba2f2199836cc669c042fcc695c44528a5436921ee23939b8f723c578a4cadeee10f232dee630313fe423fdc24b4f73193422255b19ef37a3bcc5388eb6d4627eab3ec7dcb422f2d7589fcf482c4a447592d8ba96221f659a9431a7e838383d8df4727eab18c9993f7fc7596f9088a9d4a292ab2232b61888b0c519fe470a3a498df62951d0af20c7b95393d25472f11d8fb5429b3748c45b70f))
(br 62
(br 121
(k 8 5 11 0xb30f2ab312296a2455071b6a5b89326d07dd8e9b2114a4f83cbee42d915f8a9173fd4a5989f0a4791888727c3eda6a507f498834fb64db49123699226c90720d3227c990eb4c946db318a71b6af23a3dcba9f1f70702a9cc834fbacf24343dcb634ca2d913e6906b23896869e54a4ac58e4649dd7012be1fe9a1fe2efb07f418d2450fe18c91a667fa4c351e5f0be20df624c5fd7e0e15e91becff107072688720c1ae0ea31fe83a4a933c831d1c3c9ac3f8d3475f619e1a87079839517fa4d4a485070af3f8678ac351f3b)
(k 8 5 13 0x3fc43cf99fb6c7cbac3ddf60ff69cfcda3edf25993b1f659c843dda67d8afbee4ef92a8f71a6ff27e48d3fab89dcfe6a7cbee8e16d7ba1edb0c6365061fd86fb47c9411f9f91e2944c9ed26db8792b7f88f0d23c97c558ab31d5c23e9241cedf6d524a86810ea5a5b4dfe22ad30a518df25264adb24aab7b83cb0c45cc30f795cbe928fb6e1e48c7ba94495b67914a28ea530e4ad314d5287b97e466a89f45d0f13e27def5f9298df611e57bec6d8a53cc3c0bea52464d69bfe76a314b2a89f2adf624c5f758a314649cec48aad8628c5193b41bec24e76eb0d6708910f71a8e4c63dc61a0c9324a9f9f892a7c4fbfcf2ab228a8cec9d94b233ad6707))
(br 50
(br 71
(k 7 5 11 0x13b41c50caca66f997b2c868974cc4edf2938794348ca19119197ca7a9af97bb6c155b6618c39d82ab6c495f2c32882a922db27e2e28d0e3e52713e552464fbdcc6fb12b65a0e1552e2bd518a851d967d97ca192b7bc547da5e4212f21087a8ccca693ba8c561af31e61553e2bcfe0de735388bcb424646cb7c83fc34830d649a044999621b155798e76eb)
(k 8 5 13 0xa31263866a48e42831c2082f9a78eb578f91ef237f8618f93dbee1ea70a38aa46244af1b2f71213496d061a6eb1a634dd6830d39da4648c1febf3b83b2d666320e5189dbac17c9f2a25b8ebe479a9a758b612eeb1266da1e43daa699089f2e2ac8b71d7c98c9188394b79d361ae14190d13e5f43c7da5c3d8bf230a696bac8ebe4909c23852e476467cc954e790eb1a616df64bdb69718634dfe578570b6ff1b3173fa4c318eb51e2e9f418db1a67daaf250fb48c4420df675b54584d97f825bfce6698f71f23e642ff49b2d4e3fc30c997b843b2dfe5f07fa9e570f20e7ba9643c32dee83d7d176cc943fe0e41cff658ff92ced673f))
(k 7 5 10 0x12d157071337988ea8c7fa45967706d8e82b92690bfcaf48a0c4cd176d8970972a98df68f08e40847b6d4a1e6831e6eb12d79b6d2e294af34d460aa973c819d22834c97c57820cbc4991ea508397a45b70f))))
(br 101
(br 68
(k 7 5 9 0x4f421280cd5a6a115e69a42b727618c31ced460c70926a849feb70ab209ff3b69acc9192211f231569dc4c0ee9126bec8abde424243cbec31942f751b6c319ee27d375784f2cc771663bd7c578fe1dc37d1da73b1a6ab1a66198d22f9)
(br 80
(k 7 5 11 0xaf0209fc38666fb9f9ced311b69cac7587913f7dcd5a6a724215e3cbed46db03fbfc89a36d30fef3ac87fcd63a4d5091fe46ce63de6ad34c91d6cacc698af169864bc59bfc4b68ef72663ee6a0b73f9cc96943c1a1d3ba3b4c9babe3af9)
(br 50
(br 124
(k 7 5 10 0x15425751218837b89591ef743831bdd222cc9788f7fcb4619132647f91e87a3bde3aa3053a1df67f81668789bfd4620463498291544fdd68718d3e10f2f0b343bfc31a4c06a87a3a7eb227c378f522d3)
(k 8 5 12 0xfe4fda67997c5345366b3b75a3c39c83cfc8f4e85707370c8490a2a3788398d6e915786197c4887983ced467707748c8f9084798c47cc69acec9b8f790c55224352515efb24213b97869a3a3cc71551b6c3194757953698632be2a54c4f5352a8f369a9dd612620d5e38470a9da7359f8a710799851d1e2b0da88f311e4753231a8c9a9159092141abc4d54ed39284ce0e75c3431cd444d5e3eda74726634e6f1b5ba7c14f3f2731f698e72dc9f846a4c8dd663f3b7589d79851b9cf30e78f84ca767e5f8489ca66b711b8fa2b3b0fe39d3a51a4a46c9d5bcd446d6e07b354e9b33f8383f87aa310e2649f13d9a8f67ed37f851bfc6184e9b33f0931272189d7cfe257131a73f7fc9451e263ce3e287137f89934c44d86d99f97deeb3))
(k 4 5 5 0x4891f2102f95cee17d1ea3))))
(br 97
(br 89
(k 7 5 10 0x16c8dc3c9d91b799fc2dc72a10f78d9f221b1b26e89c3e762dc73c34a279994838f3a490f3ce4246c638690f0873fa4c8d92646e7a8ac344ec48c6e1e7bcd4ca13b8d91d5b94f0f1568dbdd42d91e63ce563dc676d90f21e5662b0d1fe21e7f358d843df279c7509508f70cf0f25a7f157073cc18d09878ff96c6d1297)
(k 8 5 11 0x24c699e6a704fe562da252e518a51ee6992f455b2a312e4cc9a89a487f0679d96c3ec2dced2e89419dc34d4e5081ef250fb4d329fc41d1216c893fa5c5244b92325888ff226fb5bb4cee1565bcfc968f707f3f14a3ecca4ed130f888a52248783a5c3e92d4783c9ee7d2a27bc4e1ea331be4385421ee55112910a1878fb92cee224d4a689dc56b30d10f90a124d5c296a8454c8f3ba263629ca784f978a713c969fe4efb2a24969a0f68ab8490a92632f83287d92d7cfef70f6295113e9150fa6344870a848a94a7d92c3d46db))
(br 95
(k 8 5 12 0x277215792ef312ed30f3499a60af3da0eab099a95e6d350a0420ed97d83eb65ee0f72b070ccd26fb4b9472845b897405e61f64afb142d909fd1d357d840bce563cd125b698418e7331a6892dc4065e2665f12f1395a85d69f22626b4b7b8f3758933f89309f75c1db21fe6d075a7e1b116986f1ef472047fa22d30c2970da1b68e242eb4ba643691383b654244c79bac419fe3cc5b49cec294d62770d88b4d12b307b8ba2644c934561e43d137584988f8ac3e6e1423b11547c948987b87b543d8814985087f80d2e2e4ee3e0f701a3bce4214b3b1ec31926fb44c9993375bcc6a8eb4cde61d618d2f99bce9249d2b88852656f309a47602fb22b139d84fe76d54461e8911e979110ff25899334dc1fdd72b7990959852c847f3da852edb)
(k 8 5 12 0x45c9ac6c22444c5d46fb1122bccaeb106508899e92111b53921898f4ca4eacc41942474899e8eb0a79783da0e1f4d2694d1e434c6cca101296420f7213ca855edb11551839e369fa451244c0ec3f86c549a85b99cfc3ee2a1277dc348bcd5d6a71f63d92d0b733365d627ed99aa849a94e25b4d3ac8a44e6e25a9abee8e4d636894f8a325b4b122244b6fb27e1fcd64bdf644c5364ea3bed3ea713313f2724e96c5df61cc7f0e69f0fe5298dd652c3c896c5e3a27d4afba3a84318a6bed22897c9374fc9bcec4e4c69fc5ce726e3ae26f922e4d6364d676ff14789a9647cff9d93f21288c5dd61ff714d636a11574b6264fe9613f88c5dd64d5133fe3647cff2262790175c6d479da2566d3)))))
(br 106
(br 99
(br 68
(k 8 5 12 0x20e29e5a631961b69729df73f0db2ac7da9e7e7d1fe3edd6196ff43e7f1d1661e687e0d5612753758b29433aeab1f6d84f97d97090a5238b3c24a514b49968eb2035507e1dd2e5187f43c2418cf3519267d369e41dcbe2943ca3e761e65f29216c4fcf4be1e6767b75852c0475891cf4b6a7598539114b91fb8cf425e77350794f91150d4e18d2f496d8318fc4047e5b20e972566d94927dd63309953453613016dc3c26adb878a6c3c1ee0e7fd249b3b4993d20f350b626d2487893134daa75589f14d4993427a2da9c83aaf265f0525fe794986d55ced9655)
(br 62
(k 7 5 10 0xa30aa8f1d62472583826a554cc8dfe424eb1e63ccf70701564b2b79bfe929307b0932aaade628c5364709246496964be12f303dcdd270f6d935246106432f8f497c1dd6af15628db627c4fc1dd627e8eb6e1f1f1f63f8fb518af20c59cdc9f95f7dd1d322ec4194628cf2fb1e63dc1d1e0f6470475d88f6dcdc5d8fe2041b47b2c8f3492abfc2a8f21ed3591c1d273b)
(k 8 5 14 0x47c9303b955261551e23c79899b6d1e5540a9436d2624cf31264cb2cee12624d97091e679419b43389f24cf220c2aa4c4767e99369642763cd26af348319966d09f36cfc4d47aaf8e8db3ac6dd544f89793991a3db6af0fe1b70f31a4c368becb8487b15f4fd1f8388710ebb7f8f34bacc47d2e3cc25db66349a9c6d9e60f3579ed4e276f34993e4043fbec849357dbad968f2a88f101a6954578af1e8af0a727d5f4d0f33d89dbccdb479a4aa8112e6d52832d6614e65acc7a4b9ec425210b384dcce610f093698c36ceb9fa4224c7fb2c398cb15e7e1fecb10f95cd5767b5994d41c8790f398fb43cd487c851e554c89905536a4c4852d1dd2e2bd263ac8e9653e27c839e6973fa0ca6a0e1969f10e29a4d02406420f6f320e485e6933fa3cf265)))
(br 93
(br 109
(k 7 5 10 0x349943ea645183fb9ca34cc5cb1897a4e660839da641546d9d8f6939fc4c57c6c4c8931ce974089909331a04be0ab49264933ec241033b6e8419e5262cd324cc9327e830839d87949b754a2373b24c990791f93218c997387f49a0c20612578af2648e9e6768f328811ec3d92f73873e0c51cae769911139a3cfb0f)
(k 8 5 11 0x1fc67109878fe47a8c1ed5e0ce3d96cee9d1074448390773996a24446ecaca5c8e4a246ff11199c1e769b00fcaa812a733107594e8a31029d27e930da408553d8a54389d8bc3dba21e631fe0be5573a5c7f8ff73a6c39e7e4fd238387b8781562695a1dfe9325a24e7e1ce81136498fdfe0f69387a9465a120aa6d237217f9132263d8790641c2abfc155270f3da64ca23636a647f17e2751b7fa6c839258b89b10f51a1e76771464dc444c8992a87fc845fc5d36e707b8787b7f87b3fe720da9991a4cfab3))
(k 8 5 13 0x49acc2ad3f270ff2ac559272b59c3c1ed4b7990f2842792104ca4cab0f3d8899fc44d270f8a9f444d028791549a95b6af133225f61fe10f5787cad6608984ccc4c8a199a2207927c7424e4224c7ea50ee1dc3b935ba449b6770f27699a7e1e49f975421b51d44bedb6970da21c5d509121f71722e791d62cc93c24da894f843cda5088fa1f3b14484c5cf283109228a6a9caaa9b2736a25b622626dd67903fd0c9f93fa3c4d1edb578eb11f1707717e3b96445ce6a134875ced26b34eadc41899d64eb6e89dc4c4189f15350cecff1b14950bad660da9923b254841e551329ff2b03fd1e268f8e72471f8492355dfeb31518492d1e5f6db5189188375c1c4ec840284b67f1ecfd1e4c881123409fc2ac845d79b6d5ecb)))
(br 82
(br 81
(br 99
(k 7 5 10 0x13311a47ce47d047caeba4ed131112d25a933c85b1b479a688120e0523d1e6df4d1a86717c7944d244487d224be45e1e11e224f23531c043ec3ed23150da4b51a204d948accca3ecd90ff91d247c84699e933b22e7f9079c9e40f277439491a66b499b4fb25)
(k 8 5 13 0x2231710d27290bcc7d8f71732a7c8ba9e8f88dc948dce490cedfe6eacc45c8b9a491117329ce794f89d9a489a45668908ba472f43db608892d3ba1cc2f910e21d02122776da0c204fe2431b36e1eb36e90f07f3cb9c12d97a1e4af91ce43c7f3b903170f21e62e3dd17969170f34f2372f0da645393cc3e76db12307ee73c8e78684bd069d0ff1de5a73c95f29b13b8d86d39c69a68ff0fe83376720da7f43c7383f9165aff92accca18ca4a033910eff0834393b0f2221ba2fce5113c9030d0873f886c6c4ec5ce78785b39dfeb306773926db3eaec4e9ba484913b83cd7c2464a16e1e637c8879ee7926c4bc939e5f62247d0fa4f87cec6e879448793e87d2790d0be9392f49e5afb3dcee5109cc3e760fb259698db6c3))
(br 91
(k 8 5 13 0xb308dce5221ec3487cc94ca7f4eb0c889421f641c450e12f24448a2622eb24a9394f998a12229197becc60fb1f65b3fa441f6909a4fe45cdd24223e88d762e653c87d9fc7d8e7444b66536a0c7987b3283dc452210673ce479a2f113ca253e1b436a8453cc2444da872228913b3e47fd4cca9d048636ff9289fbae223649dc45063650e0d31144a4566d30796e86d2726e9e50620ce711a1ed0692a849090fa193f8989d446661223ca0d0e7713307941a86224b5334bc99c1e4a637c92525e4fe2621a7f8b8910e7488a136c6c4ee7218c36c95427987a0db6bb)
(br 71
(k 8 5 13 0x274194ce236dd3b92d1378898df22273343c39e9a44c839dc6db69713e04cc9b3913b2ac95b6692ba374aa814b839d02eb11740bcc24e4275881226b1913879864adb57afc4ec53c8c29e22937584ed02651264ecfa616d8a4cec1952325242a69264ee230f0979dc1d8609196a5c444aa17c672225546a246c926454eb3ed5e1857e7d0910f43d956223dcfb6c93924c92893d0df675c855e0f4b1c865a65143578651f65a25e813dd47101a3a5c1e892a72af3dd024442f8f5127f3d886a935111195c95265b20e526220fb3dd242f9fc7a488a3d3ca38d9499867f3e91111540a432521b3732cede6c7)
(br 61
(br 136
(k 7 5 10 0x2044edf2eb142185661429b409fc3ccee22e2aa2502af1137c93b43d0209af950a5c899132843f99437c3d2e2461a1fd66c31069192b50c8387895c3c369258986d48cf2204419e62ea17c86d868f70fe24cc2bf126469433f2370f59aec27de67d917758968db3b5992722e9fbec9792d7d8fb43be50f10e4b66e0f287a4ced12c7)
(k 8 5 12 0x1471fc7721a7facc509574e4a5cdd3e284fe0daa109da4b216e86d36d42814b84993944876db25e8f92f8682aa262e8157afc57a1a17c44cee4220449966651267d093cec4397df62be0235a68488f28904d53a1b51059bfcaf4692236446abc6a5f06d226933b9c86d0969e64253c9dbfd66652421f6d9369f64ac702aa25023ed0d4b827e4ee1e6759a741270f86a5d864e47fa7725204928ff91d249188714296cee4af910e1de5e24d2f91c349683b850a34db25239d6494ff50c52dff3991c5d7643c0da933ec94798933e8fb30d134d10f8086d1266592acd8f07))
(k 6 5 9 0x1dc07e7d7bacc2673b1352edb0fe888913b89b21b1b59b0c2bcd90d935a3493049a76d93faccca2bc6ca1cfa21c6d9dca71865f10e26ced12c7)))))
(br 146
(br 78
(k 8 5 14 0x5507fc1d36a32fc11f1d0f7498ab3b91e7d5f87fa8d86016e591295cca911332dcda24c4ecae7732c7576f90698fb479f57e0d32be462be0f3507e47b745187b1fe5522a14a46424748f1fe8395e6a6565a7c34d3227e7b61851c5c49a65760fe77051a049a8ee519fc8aa117616c2dc84f630c1ff3f1f8f727e9dbfe6a44e42cb3f9944c84fcfeff41d961e67b0f6bb1261fe933f87f0feff9a83f926ff90b2cca550bb39c3b9ced34c8f7799467db683bd3535175659e65500f74789939287357fb2caadd077132575d9f42269320eb73f8cb4f8e78787fa8c7f91b20f3b3fadcae45d356c8484fe61c4de6654888b869c5d6e3dcff6594b79a843ce766c9f469a7e3ccfa5513f276f989939133572722667ecb7f8bb879963ab3)
(br 62
(br 99
(k 8 5 12 0x28c286a391bfca9a47071e63fcf21e497a463c891bfc18e9f1579a1d4630c0ff95bccf6a995527491b63cd6654c79265564bc4adfea7bcc8387b2648fa6c9d461e41e5b68f0f2a32d853602f345c11b17a5a67071e61e6b395bfd272d0797b9a60aa1565a7b107a9a7c28e2ea1899a9aac2ac8df64543ed23b1a3c45df6a9cb5b622b471f72112329b277d87b83d25e6af09327e4620ebb13e18d438bbed1e12f91c1c8a9078ba46fb518418f220cf707040abd2224e57a0c519e53e51ca185b9ed351efb79b640f68f0d343a649686b57a8df6454aa9ec9922a4091579a8dfe4cc55aeca4b643fabc0f6556193f1e6af40a4e0f3b)
(k 7 5 13 0x10f1497b9fcd311e3ec8ac3c49849d34ff276da8c374ab8f74f642f9222f31261f6538b9e67f6982a9ec264aa8a824caa47a05f624c2aa65a6f9049932553d83fa1e51ce68f8ab6d5ebf0af1b34b093244ab138390720e2464655478d95183649e352341560e931263fdce11b50cec69b9c6a1a73b39d7e48848a1ee72aa6431881309b2a35986d24c43dc2384dd55a3c43d352a97e991153ca8db6bb))
(br 70
(k 8 5 12 0xf70e10fe39e1e55478e151b6c8e94b11eab40848c54c638470cbc70d8db61c27f11d284c2ff598350919dd22552861ed4e06353954226635396cfe46c8151b6d5ecb09183891123075186ec746e8dd3fa1e554783f95c55dfe4fcf713f659950f1d083dd5961325732a45f24049f8f92a887c5e6f1d08f4554987b85b62657514232ccaf70a113f65965497fb841325732a441133fcfe59658591fe6f0ff32b9d325559aec4c84cbfc2cd32919687ca3c7b8f79fc74106fb4ca462241cbb3cc2aa3c2ccff9da2ef94988f106fb1262dbcc154f636e6a995781f2f71ff3f36c744c86b83b849a8fb7c89fbfd6602dc8df66322af31feb353879a043fe76f9499547c9769f8ff1fe579ef470de554ca4596c7)
(k 8 5 10 0x1365357623cbb4b946db057b85969f1663c8a365a646592e22e8f32d7632c2d926970fe36d1747aee3a8114646d6625af902959a8d7618c7b9e67facc83a4e485e69f65a4417e9721e8ea8db652cbf0a370b2d3e1363cd2e26d763501aa8d763dc7b936bb0930d5eea365c75023dc7fb8459a5c9d887658cb2cdc21a4b08cb4fd0ef91ab4d3244c89a8c51dee7facc7f8ff499469f16617cd9658f90ca5751aed226d))))
(br 138
(br 46
(k 8 5 12 0x1563bb9c9db6c4e93324d2e364ee1429d59c1ca48ee1ee234fe9d1fe9759bcc24dba08f6e8be7d3b9f24bdb6a309b3e91e25d3e5981273b8692f12f75b6d5e7d21a9d79afc4f87fc6cf34dc3b92648c4d662cd422ccdb4689326c79a7c51b6c4f8f236a248d6eadc47830c61cee9a5f11e2ac9798d0283838a4a0c28eaf1466741cec40aaa36448522834797de612613f9da0d670709d9f4b3a4bcd1ac713e564f24849f146b34ed2226c51a244f8a359a7691368af2460675195f639dbe43f8f7488e12bc70cbd46db070bfc709fd46b303de6e59a44ca38512c7468f328c33a4c3fadc17cfe51cec55926093838d379d6676590485fee11d6f30ee1dcfe4843f9ddc279adc9f93f83cecca156699ec70a0d42b31e646d07266f35ba7d3acb)
(k 8 5 12 0x15e5d89f31e5e2846dabc97b1de61b2bb1b65d86dcd556af4785f3e473b6c6c87bcd47fc6d666daec43870a3cbe2bcd941b1d467d0554b946246dd20c8716ef91ce57b6c51acd762acaf4bc47bcc57a8d8e8d26639e363865e23d7e133709956e2ddf20fe3ea3ee1226f35985bafd3e9d04fa0d960e141aec4193eaf059c25465bb9c21d233ce122aef37093f1e6a78f73d9fd665642091eb74fb2cca0798f6cb3f8da42502b3508af12659aec4ee92c70c348849abc4f89faab1cf6f306dbcd5e0eedb5d93b106a8893abcbe14441a4e76f363a3c59a3620e5e12236cf36d6181955e8363a8c57859a7576638d91b6bb09d6193e63c1d1e4bc698db57cec4e89d59b0c4bd3ec779873a5ed929e87accdb10f9d8be7c9496db0c5d8fb698d30db9d98d5e12f69cecda23c9da0db2c7518d4fb4d))
(br 154
(br 42
(k 8 5 11 0xeb25c59b1c4061e1ba977c8932358ec30936397e59aec48d3327e99ced7643c2752ec309da6aedf24f89315e2eceb49d348d6390f13b87aee368f0d336d5e2cc34e6e7d4e81d6879272f3eb6c3d87d49acd7621e7ca4c3e50f6d90175abc5794e8d2463acb380c1d8e990db469c22347b93e9d1a9072e8c72cc3dd669d4c8469cf1f1760ce654ec1c194dd6982451a655dbfcdb0ff23d323ecff44b1e7629a91122ff057a24ba1443ace65863a1cd5e894ca35f2cb)
(br 50
(br 101
(k 7 5 11 0x51a0e9f1b4a6a041ef471feb351a649ca0227dfe20f4d1fe18dee69a65f21470d13f438bb7cc1c59bfe769110d0ff15d7fcfcf79c8c70a3142bba3bdd326d8e8b30b35bce4b893b1f72363b648d95e86a65228d1339f8fb09fdb667075b824ccf0739e762dce7132f71430912647c3d9fcce1fd423ac149fd6f070b70a33bced1d9c87b9dc9d9ed32ff5993908e991a641ce13f8fb20f331671b3badd3e9d)
(k 8 5 12 0x4ac4b47adb1f2eb1f23e50f6d87fb4c9d93b91bee7211f53cbe1aa310612701759670726e3e5d62cc29cc66cc8d2f51849ace0e8d1b23b90d6d92d27425e76c78390f1bb3903d8f4fa374ee43c8f63d343746e9dcc71aa1c17d0f3e480c1c7a41d1a41dba6351b0c11d26508c328612274d22bc9d9dc2841ecee1edb0913e5ba4088d63c1d1e21a7d1a439d091c9091ee691ad344e84e9de3a348c7375b3395189d07f97d3b3b246838b34ea4c9b87bc6db61b51aa112210f8d8f4faaf4caec6c9392646d932915d844a8c708ff4cb4cbb6e91d0708d5767727c46c9ba461a46dfe1cc6e9fce161acd3ab7))
(k 8 5 11 0x2ec73a4421d7624d8e8d13e9d13a0ab46b6d771b08f36d1a21c7712d31be43de466e8e743e36db3e8691034d0873bb741c8738e69a2cc16d0e771b46a7d5d9091fe839078f9073e421cd33b0d3aac7d0647d4e7d63a8c23c809dc3bacc1fd66a10bb478611ab753a0feb31668710748aed1ab7112434c70db80a451a0d49f27e34cb74f8e70fe48c1cef0d1fe27d075b8e11ab74418364a333a0c7f1aa853acb)))
(k 8 5 11 0x41c3dacc3d9f2d320e0c67b6d83d7ca8c47889acc365070d0873c9b54636d0d4caec36e1a29df221f3b0ff69acc7b93b878a77ccbd462eca31140f6da831d7018392b1d72f20e97abcd922e59897bac8bacd07511326c883a055e5f2664c841e1a93265073b79b1c146835d8699ee79d5c84932384f73dcfca39339789125f5f9dc1d96097bee7e49d335460e2c333758eb12675d4656cb4f85d051cadff5d11f5b93b8d9e70d1e639c4fe1b3b5da0c8b8f3959719d8f3a692d3842dcf39d8e479d74ba2ed331305bc7c83d1e661471f9d83dd26770ff5d9ec9d9ee4e5fe1fe9d976267f9589dce48ea0c4ec709079d9de1a5d0bb3ae1a999fb2d669d)))))))
(br 146
(br 62
(br 105
(br 124
(k 8 5 13 0x3ecb0887be8abc48394f4559deff3f09e488775f9ec5986cbee2e3ec484f23f8a17bc449d89cb64a59fc5848e9c87b4fd1df71725e5ecff9d84727c7f7d8f7135fa644ee5e4be2a115a3a7df624d3b7f84ebec739ee39e1a0514298c7789d7cff61a8c4bd3f4c93b15e2a4fe1a2ad3f1569fc44369478acac9589d89f616c89b888934ec26cae878acbdee24c9f12627b114fcdc28d3d8888727d4b8ecbdf62acc902bd1d0e29dce14ee7b79fc15ceeaf09e9fd0e1ad573f0de57887518d928c2bcaf3d2925a67a519b46b2f0fe1b45526690933a48a59fedb472ba7e264bc558ab1dc9a9fa149dc544c8d651e724bd234ee2a28e9f8995dfecb)
(br 89
(k 8 5 13 0x4c996591237110a65947490855f89fc8c51c5db247c9f64c341bd324d50d13e91276829943261b232963261b13659130ca4cc7d46e70f632c8fa655647ca34544caee46f713a4289d908911229f10e909053dd3cb21052c890c167627c9d13a693bb2e920829fc914fb2d9215c9d0de1eeb65520a5453b850f60cbb0c4c8e947899ee7e1477947e2e47450913c491b0cb9e8ef133dcfc3b93b4b57f17b89b4585ba4eccb9f95732cf75dcd426e0a2ee36123611222aa733d1969dd145da7e9ed4cae55c9d5f9574ec658cb9daec8fa7713adc8532ff)
(br 99
(k 8 5 12 0x41424cb33b1238290d0f6939db24258fb8b852d3e1a64812e0a8a94a8d3389f0779fa4c4bd0d49b24f74913e4ae9a2569f8a87b07b4987b4fd2424c9f3dc860ad92468288728e551e705a484e60a415ff233c853d3f2312f0ef4d41526f722afb6cb2c20b2ba484e60a7b89cc15ff499193912b4ee46f714d7dc5d1522e8ac84455f70d6ca8c32dfe8f8fb8b843a42ff09e955ff79039c860af722f4d3d824ec3632d25913f47cad9eec3350db012c21ee7a6266a1573f2773582bfe4699)
(k 8 5 13 0x911929b186649741fd23af95e2bc5793aab06cbdc8a8dafb1fa4e7ecb055cccd94ea144e9052c82469e8fbcc2764248cfe720af4ec4c2467e2763ef36495348db27b1ce5784d9fc22a853fb6586a3136184f2828dd9c92f6c9050917d9ec73d7c7fb766a4145b46d6ca9286a0af3293139583ca643cd2677202349b220c259fcb2531b27da260fb44caaaf2c86cbcd13a69ec1dcf229327888d926f117da26dd1631e74d51e9214d88bcdb3159086ca1490933a485d3cbcc6e8dd2266e8fcda995f86c8ab48b2c122fb1222464313659ed929f))))
(br 99
(br 131
(br 73
(k 8 5 14 0xff534106cb93cbca68599553264cd44c87facd960f655324479e4479493c9935f469572ae7babcff9a8a595447e967bacdc323246a692d0ab4908a3fea2529e4154f6c94693952458e7ea4b65c22ad630368f6596c8d940d2c52d074993bcc5ac47d7ce6658afa7de64549aa92552ae2ae790aba9956a210af39f83cdb3510d979cfe9a246d9b18bc2ac6cafc6f36acdc2166610b2868a349e92790f6c9468991b249e0acb123a58d922bcc919235d927365e74d24e21b240df490ded965accff2b0cb599493c9921fd4b272830aac30f25594b1b4fecb938b31eecb30c9915ec99a8bc8d7391b2106d9a4dadc33b)
(k 8 5 12 0x27c3d93eaf09f1b31731a8c0fe9aa66465187f0b26f0b2165c229353939e420c99b85b2454fb2c1b3234ca6a0997fb2d1abb1c237a6614a6f9583fb662e1b2a31ee1071f3ddc21551a9991acc32d3e4c8a31494f836a7cff4b09f29a7b2c8b3d34c9a4bec9985269a9f3fa0e4e5241153ecb2c220cb221692d9708b332c1f8f6af46bcc468d91c2469e546c30c39fa463251f99891cce9e186c92667628d332f24c8992ccec52d92379533cd3e4cd3255938cb27c6593e792769c8999b44e4db1fc4a65c21e439946f90992a87922de43e47ca92f739acd1aab))
(br 121
(k 7 5 10 0x1210a8a161b4710d91c148b8e12ce4225e7786e248290d2cd23c788d0fe4fdf71796893c1459c36773911a49e0a1670d9db24a391709f152a893368a720a936492b0933fbfc46c3465832dfe4aebf2346c14f3490fe4ecaf89f4b657278a8a6c9e0ad9)
(k 8 5 13 0x1e423e57a8e46990a34cc0451cc3998930dea3b6cb330cfe4ac9993ba7a574730d1a53465865964a7d251af98a8c311a3854659cac0fe990a370d249c88faaca62acef35b09494bd3595c8e0af70db4c82a9468d0af4c882a651a70aac48d32db8f82147949cac708f2bb0f2db1052951aa3a4890aec163245c32b61a3db30f17647c369579ac143b8e620b3f17e22e6d9dcadc2b3157919892a8febb4c8f90b627b05919f2790f2e1518b34ec439329aa0b2313227a5549d0c7c89fbe4aa25b23828a4be62a8d27612749132266b621d26abce6468ab8596ff21a2470d65a7621592215f2186a3132ab21f3d09955afc23d2b8b857b6c16532aba195199851619564e24648e2e5d9069915f1334722e41d0c52ccdb6295868f10d7c9338a91511da8d1cd991b2cfe0f3172bca515e9908157a8c868f98ab2d1afb)))
(br 93
(k 8 5 15 0x9b0599ac1c51b9c49a1e0866d23c4393aa34d82da6c1551add09a8cd1a7b2cd24d91338388d26e920db516c89327ee707f6ea3c469ec1ec9b3693b4914a51ea251c89c5ca7a7f23a49e40da794988ba3c8aa8dc24bc97a8c97a3d36d93bc3420f3b369054e8931fc51a6e421fc739172da6e0213a236ff4db543f87f8393acb2c883a1e6d1fe51b847f84ebfdaa9b1aa15cce7f0aa105839fc61658e13d93a16d3659a48f745c328ff0bf339ef2b8287f8ff2ba86369b093328de4157e48dee24ca111bad9bc3d957bbafdfee1049b84ca912748b8cb7090f08b9366f7f8e787d6cb23fd072d33b20e235fecb9a9553224c49c1c4350ea30b228e9207fb08b73f2fe1ae110d8390d879469b6cacc3dc9d055478478f6554993a59046a8cc679a4849b84d521e551019688d73e2439d1a9a9117bda532db)
(br 81
(k 8 5 13 0x20e91d7c7bcbc9da2a9189d26af797a1c2655eab13a48d1e41d5f3fb9c41e9226db28120e2ad07958fb1cf15908af9a8ff29248df683c345269a3edba83c9c39c878390720d33353f8794543ca6b0770a7c39e1a8a91124e8fc544ae2b473c8274cb0d0e786a37234cb6c20cfe708419fc44cdae1a4841dc34b4c883a1b2322686b849f6cacc3dcaf86841bdc7d8837bd0cfe0ff074543ee7a9583c95e6383d6d1a23c36676870516cc1c96b9cff4dbe426cb621f079c847a6c23d2715f899fcafa2667a888f123429fe361edee776c848c4dc56769d24e4d9ee54e221fc9b879e5b649cff1ce6d87fd25119693322b3b0ee471b7237b9fdf2c3)
(br 87
(k 8 5 13 0x2642a88f2d88f40be40aa4862e9b05b499368f40bec40bcc3f90f3cdba23c9b3d845d364f1aa2748f3f84362e87b7537153c8274cb0d06390a1a7b4c893bec4cc4df2db086c3c40847c361e9b09b479274fc6c8389f41c47be4c7135582ad232abe44da3c3d839a6d567715642a7df61370708f9ed370d79b24559f611aab8984cc4c8a9228d20f057989f9fc838c948a341fe0e9b9188d36448de69b1922469b6cc1d0244c3ed136e8792760e54e4e7f0a589e79919e69b13d7993d8991f1ba1eec7274dc843f8631ba7f91848dba7f7dcd53e14224e773f879c85362343dd1e1fca3c9e26771e74f22a79a6cb21ad4f0fe455ee9b3cd2426e1a3f85918c9b90a65b622655a445142ad2e464edee9b10a0d6ab2972383cd5f2cb)
(br 108
(k 8 5 10 0xc69f13e7990f3cd667f0b33989d4ed1e79a6c214499fc3fc4d6626485384133177c9fc3fa6df6bf06323d361fc7b8fe9b3b90f3cc913847b90d8d88d936f7799fd6657c5fabf0727617f3b3d8914dbdc7b84ec3513479fdf2c31862765e3849b2cc9f8d8c320e9311e4e857e672f3b818e76c30f72f7ca6dee0fb9f9ee91a4c61913a1be42a69dd861a839111dd2b088bcca5d7d27517bacc1e4074f2475244d9119fc85e623f5348cfb8da7cfecb)
(k 8 5 13 0x2fc24d962fd32db08f5f839a4c8f61be4648ab7ba7c45cf312679acc4788f3c886b753244df2db5f8b31f21f62b2c869279132930f1fa3cf361848e0a9312b3744ee931549b6c95a1a41c9ca930d9996120b230998393f41e1b339a879c542662679b744cabe3292626549419e70793a7c83ad63de9234acd967f0b322adb6a859bdde62ccf916696bcc39e1e8f6187b07b7d927799dd921ce7b87bc148db9cf33f899bde5e77030def0da4b6d969b)))))))
(br 80
(br 124
(k 8 5 15 0x22641d175d917698b71570717717229171a6bf102265a624d6e1064dc5c5b8833dc443f89b519075bb9c5abb72e24da2274722229e8e1ef1351c3df1e34e5e7f9b5460c74757b2c114c63956645c59863194de2cce75fa382c8ef47204a38ee2c8b71966f20d6cdabb468c3113578a361adc7b8a72e3438987b8bb4c3d827da62bd026cc4c5bc1d964142d1411b37215a623469a15ee0cabb2fc578932ac4cd1d768d0a34393ab71862572f33971a189d5fb4e2628c5baec4c8b35d956d31ee69b2c618872bccc618995d8bb65cfdfe3644eafcaf86d6992f1f761a5869afe7ebb8bc746d9365788391e276f723d3697618f745c97a0e0db138badd762fc439174f9e4106c26d21442a5e5f8bf8985fbed0e0bf3d9f7478badda6a5)
(br 108
(k 6 5 9 0x529fc47afc4547db4d7e1a68565a7c2ed4a294919479597f137b85da94e1838bb09d16e5fa166a13a2dd4f2fd0b35a8c761eb3)
(br 164
(k 8 5 12 0x25c2fd2e839075b8ff69a148b8b7729b45d87d8b6485113db4c69add3e2bd1722f0f6da9445cda46832d76579245b889b2d763cd2e6d7096445db65b8a389365865bfd66d30cb59aec20c735d8e112657518d351d6ee536851acc659fc45db61fd66d507f598b75da1e2fc1fe0e979d9072fd0ee52262dc7f5991326aff09708e7f59c1e761462dda645438659fe0a3545da8e2f814e843db6bf03fb6d7eaf0da5baec1b56e59b4d4a69)
(k 8 5 14 0x8e8859091b0cabb729270fe5baec7fb4c5fa4e69a5c11718b4c4b8f769acd0a0ff59a7e8d84dbfeb6bb72c741bb176985da356625cf746db63fc2b6ff9daedca46cbf1b672aec28d666db2ea2e136844cb342c8419576e5039e0e1ff02bb728bb1767b0bf87b6c44c73c1d76e50ff69817f1369a156607f8383fc4c5bc1c7e41dcebb728b68a22ed30bb46acc87b6c89b945d88bb4c1aacc2fe1edbb882cdfebb72d85c26dc48d336c6997717083aecdae505db94da691aa909ca368af117368f79aacc22e9f9ee6d5db963b1b0d31a6b30d21b4fedb5fa5ed299))))
(br 110
(br 124
(br 105
(k 7 5 11 0x916cb2c4dd6e2449badd3e4de3a28e3bb2e7628c48b2c9c90e93ade1afb0a5b28650779ca7e8d65bfc3fcfe9d87fa442468e2aa367a1221fd1acb958672946c9946c891364db3d4184fadc0b321e3ad932a657e244245969912e489544b92221d326d13d65865d156e8d1229d3bc4c5f8499b4584db1d4c89f95e2bc57d2cf65dc4c3694e3bbed6f17)
(k 8 5 11 0xf6f712e275571312e2655edb0a6c1d3a44c366269d3f90709d9a9333ec4ec4e4e8f4b92744c13b93c1e5a4ea3c4d956ff51b0c41d363f8106f73f9073fd36350793f87f11ef73fd366506a3c92f226a4a0483d1dee8d51812277838b723e27471074d89ac1c4896f133b9555ecb27e4da1a2be3a584917b823e4632e568709b6591e55a344096515f6948cd41266399ade0e10ecb0b0cfcaaa2a3cb18aba3e7e11e5fcfcff4313a4fc4ea7e7743ade2628a9188da1a3cb187f27e7789ade2ebb))
(br 108
(k 7 5 10 0x21ea3450b643a445b8a343a644749b5b932264d3489b45f87b12f34ec3136588748a742750e17e65a6c9d1a94511e5186d43d44ca23c47afe2e8117e2424b448c9df6d30ee1227920e0e9d65a7c4e8a31229d698196c29d5b9e61973317e8e8ff4709f93af33f97f137b848d0c9913507f9f994a54eade1eb3)
(br 76
(k 7 5 11 0x4d48d93ab30d3c48a30694ec1e6a1a73f4444f869a453a4d546ff59851d5f136d939077798b789889d843dd1bbcc744d92745518871a53a6586b2c0f6e186820e76e15990d1512774586c4c3866a88c3db6070c34cadb5787f4e896bfc4ecd5a6bf)
(br 164
(k 8 5 11 0x43d176d87732c4d59a342bc55aec43db625cbb599551a12e6d12e43d76db2cdc2590ce9f86d5f9171064b9173dd366d5d8bf1b69716ebb17683cb47f8db4b887b6d5e36cb35d9554a1b61f7175db54619176d8db4d83fbfc1ddb70f59adc3ee768387dced076a8ff1b69b1ee7f86d439df02cb19632d3e43d3b17e5da7e48e1f176da3d3a6912e30c41e1acb25c4fb4c435a659368579114bb6c61829a6d7625c8ba7da66d1aa087659dc2d8fe8f22a74d223c87a6c4b91125d3625cbb46b6c1e69b578cb1dc9b69a7caa36cd330c878b78383f8ef174daec16f0d6d93e2dcee17669c5c28e1edb4d8a54a79)
(k 7 5 12 0xd39d869d158620e618c333d15970d4690f13f3516132c352227d2143490a942dc3bb4e76908c320ecb9aa74698d41ec8f9fd3a413492716f0d19615f1d5b8bf69a7cf224c30d1e32c6db0d26bb11e24d869708bd3db6af0cba289712f2b6d8d31c269b2d3e7911e65af241d3e32d0f59a445c59641d3e156cb59a74b339)))))
(br 128
(br 44
(k 8 5 12 0x2ecb728a9193f41b4c5d96e48c639ca3ccab3f6994c5b81b4e6e5475a60f365c9cb724e8e88da2b4f0a770f6598db2ccaa122bb36a6c16f3f598a2aedca63c1d6904daed321a465887a3d76551b42ecaa13f3548c8c4c91b4d98eb36a8e51b641d662771b1ce1ee770745c8ba0f45729541b61a19683ac669cd566914688f11ec313e72c1c4fcfe55e0eb320e12e839fd1e1cb0718679a5d3625c7f0ff07598db2cd1709f99c1c45d67212adb427d9627e4627e0e1dc738ef2117661c1d66914ece41e655408550aa79638f325c839a71712eb34683fb2c79a5c4d87f659078ba045584ccff07658cb69a7d3ac9)
(br 50
(br 100
(k 6 5 9 0x8e8693da7441e2e1ed468107b65855d964dc8d5e41c3dbec42a4f1b5188510a7f9eda69f126154f2146fb34d0ac7)
(br 76
(k 8 5 12 0x12136d9634c4bb6d7e850bf69a741b48f5d872ccc2bcd33d92f214f8bb46c8fccc2de9b0f0bf3d92f216d843d7c4b8f6a7126658fb93a3d8e5508f9a8c77285da5e429108eb4d8e515b60db1b4fc9396e4da446d89779d161a34c7996e69cfe420fb69b1c1b48f2aaedcb790d3418fb34d8e34c8fcd57e12f210fb578635f976485a627cdb1cabb4b9a425afb6385d98ecb36a467e18ecb11b0c64dced76e583832cbb43d944f98f6d18e8f11e63b964739)
(k 8 5 11 0xa51969b4e85fa14798555dc5d020fb4b90d275a6bf0d33da0e4eb2d3e17e4ba94518975fa143d84532c4bafcfe2467f1dd369d6d84ba0e9d09741e776912e45d7641c7f11ebf13b5da6d3a0976d9a6bf42db5ca05da3dca551a621a9f15edb6598e8518641d3e21a8563a44923ecc31225fb4c799869b0dbbf9020c7659b52250c65b4edb3f13672c8c16ebb72c1c1e6c730e4e2fc5fc356e0975f9762feb72112e5dab70d4da94f339)))
(k 7 5 12 0x1a64b8e512eb3468cb19669a1459a0e435968da2869acc3ccab579a6c710d3b89ac1d668d4886d0db4b88dc85765ba94d232c435968d0a372adc3950ad31ca9190d3951a394da9b3cce41665546863afc26b0759a5c3ed172cd031d42b242bd0d4689385ba4f79659dc5bafc32d2207722efb9fb1e4f214287b49c5da6c5f9792f2b369a14da99)))
(br 44
(k 8 5 15 0x29c9b2444d9a648adc5da6438432e56a70e165a6c7ca447c8fb32cee196f9539fda61ca4b0c33cd3f2589cb2d221e6cb95a9c88907418671e4eeab0fe4e4da29cf608b07415961ee4b1e67947a4d8e0c31a6f94d89b3dc55b4c834509b1967ba4b841b6721dc657ca457626449a56f3292648c979a6c3ca2230dce1e461c463a70a3d2e0f6bb1361160ecb1137c8f38387b36cab20e3da22bb8bd1c26d76971764b89741e72a4b9432d617ca931557a348382451aaf0535b9fcce17c5dadc4153ed30866ca0a7f4985d8578d9499dd96911e64fd971d4186dc7424cdb6594923a25cd2db619fc618c3488fb30c48aee0eb7478c336c64bcc7cadc64a0c47d1b739498a8351ce2465e2ad5e7783b2d369d)
(br 176
(br 108
(k 7 5 10 0x1960b6c34b848d22d30cb20d4546771071fd861fdee14f3f08b90f3f48beda6c716e69828e373b4e4d22768739c44da619d178dadcc18c37bcd522b3065857b2cf64ba46690be4788765865c1d6e913b8e71ec9b13234e2eb720a2fe2e7f18632c82a2e7322e45ea67f5ba45669d)
(br 100
(k 5 5 8 0x2cc599842dc5bccc21d965f488d38e873a6c34d465f1ecd232c7b14641596b707e41b4d3e9d)
(k 8 5 13 0x1669113f4748ed450a529fc9d9177d8a56d9e627f5f10f46d2e41d46e761859a8d761671b1233f0f6af65a34429664ed4a07bacd22859fb4c32c9fb4cdb17e1fd4622ee769acd0a1ed5b0d35fa7c1a73f5f87b659dc5b8932594630cd307f79adcbe1ec799fc3fa4d96b34e9a432d0a4d8b70ee59a74d232c8f9966d23e3ed5e638c765a15c20af65a3b5f17648a6c2bd0a8e91b48adc0e4da196af0db638e50ae1bc8b323abf126cb1f6658cb8ea345d8bb59a6c24428cda32c9e872760e4749128d66b79ca6441d3630c618a57db1c14b135baee7e1975f1865998c9b7b823c729b176b70b7a58b745d1f9cc753a20c4196c51a4c4bd3f899138b8888a73ed966d358a34ba344756e9d065a7c7222e499ac822749c8c37b98c4b93e29d4b25d1b138ea15a6f9)))
(br 32
(k 7 5 12 0x9141c5d8bb1265dafcdaa509f1ec5b9dd4a17e3ba96a26914614afb2ee7e32cc32ec1fc9b4189bafa8dee1469b0bf368fc14713a286585b9966d73d14d68d14f41a15a6f9044cf33dabc3b8d6d3a285f0a33dc753916e9ca7d3ac90c32fd021fc7bb2c9fb4d8e31c8b8d3439dd4641428cbe3d9178ed453ad9)
(k 8 5 16 0xa51b2a694b1113a41c43e46c7049d2d7e0a38b9fe56b30b79991d59a75b351121a2a821b24ccfd6628a24d228d132e113e27cded314a4e49cd7d1a365c228ca2b2c9ca15a6a7272365c210e4e50b3f22e9f69ace562dc30c935b8671869346a44e1192659861b461d151a2142367997c433b87936a44a55b9c283196528a35b9c2b38389fc74a51b62761eb713e4e53a52b4c4cb857e13e7f34c48a74528c3244a5544fe70a3c4b93a70865a74a89f28569acc4794a1964fc9cfe504a55b9c3070b72a24ccfe3a5453a52afc5379))))))))
(br 110
(br 106
(k 8 5 14 0x10729a90c9c4560f35099544fe9d0fb9388abec91bfd213fa8c07f2c8f2f39388a89991c1e6aaf23e4ddee1333d49e2646ca092bb3895a5e9b9d87f7dc5493c4d3a1131f24e4451509999c8d273fbed46db0fe3fc3b9a53ab31b63dd361e6b323e23f3587b6cfe21e79acc1124ca773511144c9e1edb4b88ba6b0107d2666a25c9993c3d5ebf22e1ee83a1e34a4cfa272db48923091abc49c4e02db28689887c454b173f83ccecb34daec898eb28cc61d6af8b81de1e17e46cee693fa756644cbb10f47a844ec39a73173484ccfb07b809f7398b9a4fe9d1f64cd398b9333ec7313b134790f2ed067911d7d89ccd44448a7923e6d87a25b6b7)
(br 82
(br 91
(k 7 5 12 0x142fb43888946fb4d9e43f9468907d90d3f8fb12d7d9fcca44452e3ebf3ca0c5781f67b57c5e721e61fe2efb1e61fc7b8bbae228969a7c23e8d5186910f90b643fcd93491a490d98984699637113facc349461fd7e07950a0d76db07f6d91b0db44a8d862424bd332668d8888d20e72fb24221e2313041c861e4854d89b6c292888ca833cc357677)
(k 8 5 12 0x1491dc4dacc34e1a16669a443b831c3df2979d893a5c49d2f4bc360e12f491dc3facde67b11b3b843d274ba0e637c9396da3c1dd121dc49cee3f907af92b15e1e637c90d2730f6da8c44c4fbad2e2244ee42f9276eb6984ee26c32bd1e0814bb0ceb093b0c4fbad2e7b83820642f71fc3b9b621adb4d9c2970f61132f21a7f6dabc4466e21a654b90d1373dc4502d379afc4ad171a6b31de261672b0812ce5743878f928b0d24648d027f83821e70a1cee7921e6cacc52539404384ef0f3cb6c4bd064ec3cc4431cbd36136873fbe546bb))
(br 138
(br 136
(k 7 5 12 0xd308d0bf499541551a8fa4aec4cc44cddf6224ca23ef315627e9114224f4914224cfb3f3cb4de72b659334ac4fde6975fa7c4b88d28e9226db22fe3e28c51ade1eb3286146638f92117e979b847d96651767d07b32c65c7c5d987432c9e6b2242f326ebf10f61a8cbb07f28d961472b5da3692db)
(k 8 5 11 0xbb2bc5d92125cbb36a8426c79acc9f3e87d46b6432eb2505b21b63cd6655a483dcfecb1a66da24658d959879acd2e05565a7c3ba5c3b92d36d96a3449b432db66ca36c2490cb1f68398c65c842dda7174f8a31247d98691121578f34b955b6048d046b65a7c6589779acc2c9894f9e6b207d46d844be8a5b161a3a5f211072fe2e81122246c2242f32fcfa9f1228da1eb36c851acc30d562ee2e27ec224ec32671727ec7071f644828e8e9f8387d234918b20aadb46abd56146db2ce76cb1b21364f97eaf2a8db1b66196cb34684ba2448ca34d9f486a662ce568db0bce925d))
(br 154
(br 42
(k 7 5 11 0x36cc32664f84bb0c0ab09248a1cee8f91aedf307117498593648f8d98ba4cca70887a3ef923ed91a822f3980b4c2cb6c8f8d343be51a0778ba7c4fabd12b711f4f9f6024e7e8769c7495c6dfe3ac18e46af055d0ebb91be60ecb)
(br 34
(k 7 5 11 0x27c9da5a4eb0c7c8492062e3faec6d84b52e7761c6c7ba1e142f9839c23e83ec9d1b2972f3fc7c87f49c3c448a17cc1d86a30ff418bbb08af28c34ce1519b512224f9139699051a3654d0db1dcd245d0f59ce53ab714f9c8579b33f2722729d3bc9c4fa46b08b0b644fce656eb24e1b3391472f1fe56f78682c9f4d93fe361466d27234a743fa041a5394e91f0c72357a7c3191f7b9235d92357be60ecb)
(k 8 5 14 0x9357c3c8fa1eeb1fed313f0709d6c9b6564933e49d83889082d9089939fe8786383be486a1edb51b0c6d8816c87b89387be4d95182bc49cecfa591024cc819dc5cf983aec4050e578b329c4995e593e45d9a66d9663644cb4c7caecdb1d468a32bd1234cdb2cc9cb643b93b27c774790e10ed34c9a44cb853ab72722bd4d05b368b6ce53a1762d9394e9decf732c8d306caecaf4be7f23036a64fb1bb091f2042576109d93a3f594c84ca8caf0da919ca7dd62648d9b29b13b8f95997cac4c92f9593b0c6db8dd85ee1324e6468fa7c15e49d3a992db3986bee0213f69859a644fa3d471d2564cc6dfe4e4489468709fa1e722dc934ca74810c65dbe4919462bc56e5b234890e23f3f4ea7e0ecb)))
(br 162
(br 42
(k 7 5 10 0x9b0f69f0d347e0289a5caf30c4f8c322ebb7cc1c15edb9c8d90af8bbe63a0d39c9649b06569a7c5db6cf240477226f91174fabd12b70f96986d82db6e9f1f808a1c84699b22ec3eabc6995f217cd84448afb0a5b4d8986c9fc4dbe60ecb)
(br 101
(k 8 5 12 0x12751c1d1d14626434c594ccb626b30998f94d26626db1594e48f89189946db80c847084d9a62de272f0b32b1136d93f27a683ca4c4892b4bc9fc8c873bd85b234cd9127176777b81fdee77698db57a349392f2cd076ca4449d5e3d92626c77269e67225e59bdc48d5126cf20c71f7ba8c3ae4624693b6c93a467717889b6e6eaf4cc344dd265865e1273f2c32f958a37f8bb1eea325eb70f70a38e926c227f21a69fc2254d4392f4c8b6d1c3ecbc4490d3e9e490a44a69fd3ed38987f2e652d3657d2f91c360ef9)
(k 7 5 11 0xe11c2af1137cb4c27dd70713641c49a3f0d7090111f80c5c4f92612b339e4ef0d6989904ca767922e9b86b6d5ef303bced2b1334dbe52e2cde62241de0ed921e1dc3ba6e0ef936d46c31ee50ca1bde1e1f3133dc7ca6e5e0ee36523a8c349192b25691a1d365365af983aec699f21660ef0d57ce63a09f49a8caf448af4c89ca4c9912644be4126eb0eb80d1da69f17657b6cf2b7)))
(k 0 0 0 0x0))))))
(br 128
(br 105
(br 66
(k 8 5 14 0x11722e22646ff1175adfe5f21228d120d30d0fb9ba243ee2f4d4f8fb728448519369286c4c3fe724d43fc9b399dc7c9a90d16e771759adc4fe3a195051ce4f54e31a0a5f28646272e73ae3e09a4f67e285cf2321248e5a5243fa244f913419fc4c19e7628e6d28e284cf4906bc2cd5131f598774747fc7c8f844a7c82a9e461470520b1f7f97d8e1cf231054f89d9054fbae732710534c7e1acb07d29cbe0f25f8e8264db1d16e17d8e2fd03398b82de7f1713f25e9265c8c4b8779f8bfa4835add122f2795d6731f86bcc3267a2450505f9ec74da1933d409398b818dd69f48cb2cec9fa7a829093b9665048fa0b3944ade1a23e9f212a113926acdcb1b)
(br 114
(k 5 5 7 0x4149d1399692d13dac91aa14cc6c46d1a05b3bcec4e63e8d8990ef3b09b1b46bfd66b7)
(br 62
(k 8 5 13 0x9c9123fd231177d97d8e53c91b1e0aa30ff2f83d93940cee1a28f1f2c2a6c4c7fb1c206770d2923fd8e47cb0a9b131feb31fe5f4ee4255a291d3fc9f8c72724ca7dd72727a14e5f63840d9d3e27b0d4ec3f8be5b73827e9f097fc8c13ee72a8e75083face771f9a92344c26e467913e46d3a09b93a7c63c8cf3392360a5cf53eeb9181e53f2713e7fc6c1e53e7fc8e723507f47e6a23e2731b49c93b9d3e331fe8fcee429982b2c46d1f22f6727223e7b3bcee1a0895192724eaf4b53e5f63893b2c648eb9ca9a5f1033b23e49d8e2965f8b9568a47d270c99d84db24648d6468fc3424c90a645195b1fe7a5f91b1e0af3)
(k 7 5 8 0x3cce48e87b8ba7c4c9221233913296a729f32c1427c1dc759fcb2b35b87d9dc938e79191f475069f091bfceeb365cd479832e6a49c9182ce4449351cf236593f23e91c15e6778683da44266265863ecb1179c91f6591f45c8fb2cab3519619655448ff48c5bc5e721ce47d96554cc15668d))))
(br 91
(k 8 5 14 0x244518d29d0cb84a1442a242769a1e657d143ca767242a943f849bec11ba3c859713093a0a8342bcd5e21507294535f68d88da9b176aa25462650520a49d339a97e65294499923cd2f1e651c764250814f4da385fa645fa3693bce3b2123646d4e5fc34ca8575a7c2154210aa12748d8b815642790653ca743c884a855e1099ac5d1b51a169a11444df685042a374d6aa8d1205932c4ca10fe9a90abf7591b1aa50c842bcaa2161b390aa50d24419aa17e7f1768317f0d9c83baed427915e47d0d0e73cc85468952b6c57a362bc4f8c33fc6df636c1e5b661c845667a61c6e1e13a318566c3438bb6e7e23c91176a10a6795289c9390fe7728452cb636bb83b948788d8d88d7581351b44a145291213b8fb949c9121a5219ec6d0ad55183b8773f9a416ce62441ac3cee0771fb541ad248ba37393f9653ab3)
(br 77
(k 8 5 14 0x1ab1d0db6a9419cc7c1773952859728a31cabb6ac8c52a1a72c6c9c875abd9619699132728bb6acf42ed666d8bb72ce6462948fb546ab2e675f1921471f6d8a372d0c48d5e4e4a5868c372c9c394f2396122bc0cb0951aee2e22ee58d85dc5c4ed34ba19651b6c236bb36c1422f1b36b95322cc79abc798f36da5c47c57947236db2daaa1146225aa5f806d32c1ca59ca8c16c319e54a83b55763cc4b8af0af79d6cca236c32ed4b390c94e95e918c34b891a36f3828bb529de1a3546aa948f897bed86a30484cacb44abc7d89abed7e976d883a5c8b90745c7fc8daabb12d7f8d564a8c142ff5d8ffa1c6d660af8b9f6d52468db0c0fed5919231239cb5450c6dfe17f391fe293336a9394cc8c3ba871b83aedcb3b1ca17672c6d1e14ab316645e133508132b247394a729396db0d46236552fd330f)
(br 147
(br 99
(k 8 5 12 0x1f4d50891f50a2144f9f5930710f2960ec3246969496abec49a4283bac86842cfd562650d9187f27c244794f97c4fa5a27cf2112484ca9327caa12331a7cbe85759332c6415261493ca7c932a9493fc8e0ecb0da0da99828811b441d9651dd74524248533052f8fb12148955474da2d835a7cf2cb6a8eb0f22f9ec7db554a27c4f9e465abc4f8893c95f6712e968f228ecb5797d0a0d53ca9444848abcca474da12e8908920e7eaf42924a28ae23c90a660a14e5253f47b2daa4b42467eaf4282da254b5297cfe27ad51928513db49b49e8454289eb2ca51989fa144f88f0d69f9fb2c3254e4793e29cb27b2fdc42be7b2114a12e7724c2d88923c66cb6a82d92e4793432e0e5f42d24aaf3)
(k 8 5 11 0x26a44abc28ad544a8c4f6370d0a3216363ae0e26a236898ba8c8d92e57aadaa9f20e14a4ed2ed57d890a0e4ea7dd6bf1392948d94a775193972b0c5195e10575ce4525d653a167a132652ac7b226af0afa49ce828994f54942c8cee1333523685242242913e889c8d0742abc7584250a5f9a8fb3ac7ea31926a93213b35828eb0afa760f35a98af1e653a149248c2164721509fc4e53a44c44cb323578991329d2bc15ec983864a75d7679a9553ecb))
(br 70
(k 8 5 12 0x394729ec45d0f08f3292672395612368794f8bce686a309d0b27d1563da3e7208226a49479743f887918873d8790f64947ce5ca42491a2e43e6a7b59c1c478b2508868af285ca1cc7d2866b2f46db622e91c1ca159a64838897289d48c2a9e61ce630c6db51a26c208936d47231b6394ef1b9cb0c28d0a4d61a3ad1b3cc9aa8d66c91924e67a4d47b0994155e1333f39e6b233b84ebac8e89cc8e0abb10591a3e177459fd0c20e41dfebb20a4ea8e4641ca309c9fcb29d8fcd5661e41131f09944c4d5f450a38f91d7dcd5b6cb)
(br 63
(br 161
(k 8 5 13 0x897da8c47aec1e62db2d3a214918abc8dfecb5191b1aa8795f83c8c518a157e0f175dacc59a3646c899f623af344cfc27ed58985b79837a049a9f49e8ee8531c8d5e47cfb5191b1f68da8d8614b1b13d8983babc3ba774f8bb5576db15e7f91d7d84fceb84c8c426d275c7d9613f6595f1d07b52c5c91df5e63cc13d27a6549d7e46bb3ae0ec713914a47abdb67d891839d4b2144a8d861326d11e65107123839ed3252a8576e5)
(k 7 5 12 0x1f487a46c323a878b38b8578575f9532ce3f0f18e2fe66177339f8bb59c5db645df628c51bec6d9497db1c4882d9dcfa26f0932aee46d523a7f8b30b39dbae3e4cc90d5cab93dafcfc9f89ec149ecfdd608951c2486cfdce21c4e58f4b7fd9c39cee59851b9db73b09d20a7da48e784a8646cb013e9d35ccc63946eb8f83ed248f8b89731c41696998a35998e52ebecb109328995087d47aee4707))
(k 8 5 13 0xbb15648d77071b636d1f8785165ea15d90f61a8c879d643c9eb6d762ec1ad3e17d8e0bec71dd7657c8c75c7d960eb1966d1ccbe10991aae1ec7099639d648d96af055d7cb391a2ebb8388fce48790765abc43c16e46cb36c241b4895146a2468bcec7395f0f9c9454cc15467d15e9d9423b8bb51848aec4bc7c5199622e9d96d7723738638bb9fc5df645c5984baacbb99c8e0e28c47d2e1f592ab2769fbec3ee7e47e4624c972bd7edb0419952657891c250215e654889305549a6451c2448db6af3eaee1ed520e3ec45df6d541cbe1123eaac9f94953e46db3ee1e28c51c3c84aac4f946fb2762bd095584ef0651c7dd70764843dca2be76d511d6abec8791f83bad7e14309093639054f93b28e3eeb14615d8efb27691c1d9685)))))))
(br 134
(br 68
(br 66
(k 8 5 14 0xfb20eeb04f97dd647cfb5185f839e4839116d9f6e520e75857dd7116d9113acfb63afc55a7a2ad8e4145fbdc87c1c4de771b4b884a3d4921f1351b0c2ce0e2fc84c3d1b0bea36195b47c3ddb72f0ce7bc1d8f351d625db614eeb10707638a694d7393b36def110839dc6d862cc59afc20c51b9e36c39a9fc6d8fb08a5f15677798db41c6d906f34b8a4cec9989941c3d0709dabc4187b4fcbe77bc9471dc2f99e92f363819e0e19de6067414ef418dcec7293331de625cc783d2586e103bc6c6561adc4992e1dcfb6189f0eec38294d4162e1ec52a0c3d9399f97c4b9dc4fe56c303bdd49a27b2f418a4d14499864b93497a0e7620c4f96c7b2fb1de603da7e272f12655cf71f5b819d2e770672a66f5293eb78d85b8f322eb7368eb3cc9bbe58e93398fb25ef32127c8fb25ef363b0c939f62a6b38dadd4ed3)
(br 82
(k 7 5 10 0x3946522e7f102f31d634e2244d1e19c978eee179abc79869c45391114084d31925461f3114e488b4d22c30e5a48d324e69d6c34dca5f9c87dd2448d146197e0e08d69ce5157983ca8c7599c75c9c358871ac7dd25461f67b97c6191b373db4e22c70775195e0fe47d22b315e3ac0e62e6948827c5ce73ca7da6b7)
(k 8 5 12 0x2ac49a9c1ae0e698d3292e11c29361a8c20e79a6c4dafd5e4146502fcee6a4d9113fbdc8995b4162214e9b14e7f73c6d462654520f1512629c9936cd4799fc43c4c89936c1e6a17e2ae163913244638811eeb6368af4ec30e225fa287713e489ee0a1762af318e4be22a3699f43b836a8c823ad1b293158481a717519b4369173ce8b391458a9759244439db63b88299ca2c45e6971024e5b643c8990711f5b8d98c8d91b53b6dce49d074146994991b9622a36185f1f68f88fbdeb629c8ba0e5e24caf83a8c1ef1124cda650924186d12461a0e0e174b0d0453a674979c544c8b383a2248c7d967074469206751bdcfb1f7079cb958e8d)))
(br 62
(br 101
(br 66
(br 105
(k 7 5 14 0x9d57c8c426269f1e64253e13e4f0b33190eb627d274cc73cd52fb98f32129f9e92f3649e8f305bc93546c82ce49e93d9fa5ed9b08a31ceb31ce829b29f2989127c798e74ce4679364ee5f14639c9d598eb46cf23ec47d1589acdb21671b0ee49d2449b66ef3b25e498434d53e27c97a56f712f51c4c44e7e97c55b229cd6f9)
(k 8 5 14 0x1610ce3edeec724647d0e1f29f55897c24f723a8c3e48a27c69a4abc17caf6d87b3ad3e4545b0af4c8f76cd34ee364791233b9b73b1ce27cf67589f828abc14e71ee7b3ba0e29bc87b246db1154793e7741e93270c6438a6d6495a362ce736141cd236d32256db10759ce483d245aec2999d9612be43bdca9abc43857d85326b30df239c91b6d490ee48c996dcee4e1326cc8c4fe46f91f3150b3498b31671bb08c33b88795bdc5193a18c91acc9d4386cacd263e53e27c59b64de0ee9d2dc4c848993b83bc8e9222a6526676f30d94f8f9365262cc9f4e97743c1ea27f24623c9f28e2a1e4d97d8ab1469f8394d264237354c8a36cd84638c783833985b3492f8a31e48a946db12683b1e76e1))
(br 138
(k 8 5 12 0x651265942495851cacfe25e95a4da6f91072af233f8c3938499dda74909d23cee3484fb4c9792f69cac9b7c8eb6c893c1c9187cb0ede9ba48d436e4e107579e48f24556425353846c8f28d11a364c61e4f93b87924655986568f5186c8f20c28f17cc7270916c937848773cb84848d91e69a3dd66534849f32b9b9fc9f851bde5e0d99dcad8e3bb4d2604acf3470d995d34c61474955c9c4bec21e475b6526d34f857cbca694d4fc6c908c3a4cec61be5365d)
(br 130
(k 8 5 11 0x4bc3f84e9dd275789b27da6c927a27a9f919ee1b497a6e92350bb2462bc97b4d3e79a289f1dc578eb3ca6e420939db4c5d8fe1eed3242939fd2624e49ea27f4f9b426cb224f233b8935981fe4eeb4fd15b311256798f746d662766393b9acac9dc6c639462ad5e3f95f46d3f2783831ca3ba8c73c9a72b28e738e707f9ad1d3f1b0c747857cf2d327b474fc9dd7391c22ccbb1397bb1e563ad360c63ccb3398fe3d0ca79a284d9c213665b0a8cbb24e3c87f7bb1cda41c3b9fd3a99)
(br 50
(br 154
(k 6 5 9 0x8dbdd927c85d2cd3469891a373b648bb610933689b274a213a59189511b464a746b3918e5d8db2ed3a274d299)
(br 162
(k 8 5 12 0x1b3111373e69b2b29a13f49b66232301fcb3116c9321b27f146671463e56683bdc6c8f375abebe8d07f1472b4bdf21472b07f51976878384fc1d1f758c320e3adf35f1d657e0f5191a6c3ad3641c05f91b66229cd7c44c75ce4f264d34c641cd91934d0a37b95f399d8a318f3f08fa6ef279146f715191a0eaf4cc9c4dd27739139789c9f2e729a1225193f137ccbc3acf98892ba683fbe4489d6d9b0c8cc60f2a308173a6c07e6d9f86f4bc95a5e3f7c86c9fc47cfe7975a4e763253901e65ef94fe7627697a8c3f92f3ca7e261ac5189375b6647114389b23eaf0f29f27e978c940cec979921069f3c97de6d3)
(k 7 5 11 0x4753d07a364da36499708888919cbac88a3b3f698c71cea32bc46e0e9b132e12363658ed39d89591397b4df20f44ca74537906ccae2247c75ccc83d453613a99365c247c7cb9c0db3f95a3ef313f959b239e373b27e2226d7ccbda761)))
(k 7 5 12 0x1749f9d654d2b83957392c2274912041b4829f2be274b227eae4e45948c9c64cae0e49c31abdd61744e964a6c24c991d9c3684f34c4e96692648499870705983ac31b09d13c9183c7c47e0e1468175cae733b2c20a7978fed320e4bdeea39589c8a33f9b63ef9)))))
(br 66
(k 8 5 11 0x4d4579492666a1e5c32f0998287bcd47f7d93313b3cc9ca49327f75849d243dd267f59c1c20a7220e2dc8e924c9491323ccedc2f322636ceb8886389f75d260e3ec3ecbe2ccafa4c1e6a36c59b6475967072564c84ec2499524bef33f841d15419492fbccd970afc31d1e41c3e51f13518524d2a39a8f90f7518f91eea393c4418f3b95bcc599461661de0b516cc6cfe1e683b1c0bf1b3bb65c2c311f9d87c94f177d93b97895ced395243ad3e48d5e48e9224ca7a57059d9e5e64bc99a56f325e17ceed90631233f88be58624c7d92775a7c8a89f848759e6f24552fa483ca4c779dbcd7ed3)
(br 76
(k 6 5 9 0x26aeb6dabc369c21b66a2368ac715e738e1137456caec4e95e2347097c83afc49a6b0f5d870a4c83acc2bc3c85936d460f2308d9583fa4e4eeb1062ccaf46bcd8f05)
(br 81
(k 8 5 10 0x1fd0f9ab9c49843d253670911385b67909310eb33f89b126774791597b649da2221c4d5a66d3b8a79c82467f3bb4c279116d96e925245262a8f03f97e8a16ca8d160a0fe5f8a9ddb249c4dbdd0f0bf070d33fc45f2c3020d4969cedee20caf24652d261e07769d24296927929a25eaf267498ac25e61349da934d2b6a4cd4498d26c8a53cb846c832d146cc54ba8d83852bec34865998839a5f73514a149829e482b660e7ca343c966364b35269a26afb14b177cb4e72c7)
(br 121
(k 7 5 11 0x1399d986708c90c98fa0d369d02ea0d36047e0b3b3da6d92af0835253712679478918f28f0a49059ec8d5e5f0c9b08a54ae733b273514694922a52cedc2c71920ee4db260a276c77589b8a843b1d4a0be75d143c82fcbe13152e85f06a32b249091749afc4e9227727c918af2f89120a939db1cf6d3)
(k 8 5 13 0x30c3b839a4cd961a744f8a490f31c8e0a1d69b5fabc56c82c9d22126c3122b3708c9122b346b1c3b849d6ca515e8346aec6c875a6d5e2949c9b252b4d771109aaac9b578d94f81fe2ad96183dabc4d9153bb65762acc718ec32ec46e6aa38bb31e4646dce29b2711b336c8af093578bb46a041847949b1e76830af9a9564545783ca0d26eb6389d0cec7618772123ca4c9b5dd6c4e83fa741fd3aa506198f3b93c55f631c31e77277589d0c34ea94639175d88baed3bc1c566630c82abc61b1c3b87982aee47498387da4c6d8529fe26af1363fb0c6c8c24d9513baee228f))))))
(br 44
(br 78
(k 7 5 12 0x15ebb27225646b9db6c31d63487f2f87f41c1c5fa646194d649392460af31ca1a6923966e89872cfc7cb4ceb438d31a6e522683cec3f9cafb4988ebec394bf0726682bad1e3ac72d2536b711b2b219e3691474ee5853b366461cce70e6870fe930873fa7e0e20dd63ac6da446da3c73891236739fe0e77228998283f9a434d240fe5f0ab69a7cba0f33b8ff4d1ad662acb)
(k 8 5 14 0xe10d388a4434d264fcd348adc5da64578bb2460a525ca2ecc98384fd8eab25e64abde6194e5024914ee0ca5b72a4d6e1cebb4c8970cac71054be46990eb9c99225649b1e0a5262af30e5698f93ad22b75387b09a048935ef3b889e69704bd15e6c91cabb06d2be0e75add3608ac5df625f4579abc79a5c8a872c74998ce494bb0ca288bb6cfb15e82bae2230c49bae0e414a4c55e6c722636586126831f31115eb711346ea359208579b31b70aed1e4fc69a9c698afbdcd3378da910919851e44cf797aec3e5ee2226d6992227f231232b539fc798e1918918be0e205d6af0499fc6dabc9248843b4c912ecda27220c772fa4420e83488f48b350bb0eed32be69bcc4bd762ac9363c1c34c69c9e7224f3963bae8a09363c1dc305049aca923846a24470922671f36308a1c27f2454e49b0c55968d))
(br 176
(br 101
(k 8 5 14 0x47448dd73f20a61d1f6c91f23d46f712f8ec6c2669aaf2568d91b9f8f74747589fbded6699c93b236fb27ef76c89f10eafbddf241457dee8e87bc758ef9091acd462cc9fc8d26d9a89fc8d8eb122266a63bc6db2106634e49957adc0fb48e7eaf4c8c76cb848d94d9794d9fa762cc4fd0e6b515059c88725ea324db239c43cbc8ea4c89a7df2d320e0f94ed8f1fb1826e7a48b64db0a38face3657c4ece76498f1f2261ecc663cbda6455232644c9ec9789991b1c4cb6d5e14564b4c246af2cd9221c776c8af4ca4424cee247454cb867e8d0b33f87f3b8b305f3f9dde627c9aacd0a1dc3bc1c20a85699053face72104b72421a67e7b1334dc1c82c8c44ce723a83699055ba7d92214e120b07227230f64d4fe829c2b36c8db1671d166578b37591f23735488eb8eadc48df68eb85329d)
(br 83
(k 7 5 11 0x990d35b897a3ef311f69ade722ddf2a51d68e9171a71f5b9130eb63c8c265233f8889938463cfc4cb9463abc3e50e3956ed397864a4c193234bd8eaf798d91ca6cb0cc98da341b31b9a88fb9e723647dbe65e46c365398dbac97c4e7e2727cb6c12b43c45f26c9b47b8d9236360876cc6d6eb36190f45cd32561d7234fd1a4ac95a473f69c44879c269cbd8e85)
(br 137
(k 7 5 10 0x51a1495a36d90af798f3618c3a8a346c849aed32e11f24682cdb24fafd1b4284fcbcb351b4c34cf98f8a521e2a30f8d95f2371f69ace762ec34e22f913ac91a621eb33ae36d9998bb1768f0775d97e9d0c64f89d5fb4c648db47abe5e2eca523ebf10a6315e6189d698d95d9dc7583690a8369a7c215a60ef214e932648afa4c9d6cace7eb7)
(br 65
(k 8 5 13 0x474a5146429a44753a3ecc342be421646d907dc44f38e8d96186cc5c9f89991c1c4c9b31b5da34839398d875c1d1b18613ea364a74fe2bc6d9cf1f45c39df2649332f18e7c99219c5da64c948c1c4798664c6d1b3512e3253a30e2239cd932546325e64ca6c1b679b1cbb4c830e8b2318e42ccc599771b6cb847388ba3ed922e97be44288d6c87dcbdf27b888f91668d1398ba5ec751834ce41ee7ec979b4c2ee3a2ec99728c93cd5e4e49ccd41264fd2df72f0a579c7da634c8f92157bce7e2ec5dc5c3e4d95dcfc83932e51920c64fcbdf6d3998648998e9151926d1924cacd228d272739868505d9246d9ca9636b7)
(k 8 5 11 0x1173ac9fa66364db9c8a5b4e3eb709da66d3af84edb2d38fc449c91a4fd8664bcc619171d73f47e724c8c327e9d6cc6c10eb720e3ee2e14a77799fd3a1b2d31338badc4f9d661c1d0abf11a235d6445b64e49ca35e62359210cf341c6dc6d330d9958d982cfd865da3c3853245d1f5b8972ec709a634d6e913b89d0c948adc88a8c99468bb26479a1e8d3d91b1868d34c8ba36b74286c99263a34799865dadc275326cb851f5b)))))
(br 32
(br 101
(k 8 5 11 0x3cc1fd662043dcfeb36c8f93dc6ccfc6cb858e31da6931662cca25bd3d4383fb9c3ba1da6a31663cd05249f2272af5b909708f90f33ba0439d0e4262b1b415a69f1051eebb14559a8cda1159dabe2066af7095a8cfe4ae7e21cfb1ee9b97b4df251473859d65ee0e769ace8b3964a3427c9d9e6b309f2ccfe1dce12fc248393bac87b21c43d64eed942909256828e73de6a26ad326682add3ec9a693f0e795acc27e3707416729d)
(br 66
(k 8 5 11 0x7e53e2e37be43e546771469c8fb45df29f11120ed949b0c698fb9f834e7e9f7987f10579a7c7c93b3cda6a32db1c7389d6d87f408a6c9cee3e43b9fc6cb858e8f20e6d8ee1076c8f369a043cd159bb1d261d6b71d618e75ce67e42626d34fafc9593a1e69d61879cdd8e46c63c1d379a879c249a9f2c746959236d923a4dd133fa4c729131dc3fa4db2bf5b83ac7b4fc443666613f378b9594e63eb726e89c6da6b3)
(k 8 5 14 0x41c4191b59a8c4fe5e20f5570a741dc7f3cd3a7c841cbc3f9a63bcd5922949dbcd3448839adc192b78fa8d1a2ec16d76b74d84904946a951e34c8d23ea8bcc34e3eb70a36198e122a5318319ec4e9cd6e8f2f8bb30c2fda6a8a3a2745fb4e3ef317630c931d8af24415edb3ccebb997d1e14a9d5f8d9126364be9d11b28b1f46a4566b79b85da945d95e8d0c34da74295865d830cc79dc9c3187f5d88d75e460e8f18e578c97387db253627c8d2ecfe1ceb3274c769a8c476765149d13ea569bcc414a30fe59b4ce52bd1a1a48db9c245a71f13eaf52add0739031cda34ce45187d9fd8e26c83122b70da7b69be54a18e72de47d9458b94563be51b11)))
(br 188
(br 20
(k 7 5 12 0x3854d12165848acd1d5ba64729f6758eb478f729a8dcdc84a8d86474a6cbc75c1d7e264519334d31236e7765415965141472b27f2365be44ad7e246a3659cb0920e4247cc45863ad076387742597273f8bf3949b8f39f8af9e9cb1d1b272a456e27e72c746c8eb197577c9ca488e584cf41cc9da46872574d0f621df32f6589185fa7ed70979d15a68512783946889f2a5)
(k 8 5 12 0xe123434cb73c9071e6d32dd4a4ed345b91a28c34d7e14ed3639e54b110bb5b851b946c89169a0c84a0acb4e857bace50772cc929146ce424d761dce50ee659c26d0598ee49a2a451a2ab1d4ea64729f675897bdd862bc57a7c5793e776586d9263ae3b1141d7e394af10f6cb0c3ae8acb139538cb59d7c1f832e6ec76c883ce49291468c30c7798af65a644accba2b65c20a74991b4253e732562ce72910bf32d0e4e523671d6488f332c8db961223697a7251245b231c63a9cf25f0bf122b36c95b39459a46733b698791b26988da7cf73f17e2bd970710f46d322270f122d30a282c6db2b309f5f8d912148c6c2fd331d59bad6e85))
(br 66
(k 8 5 12 0xeb107a890f2373728eb2c320e535b641dd6bf2768489f11e41d3f5908631d3e93a8b2c6589db0dee2cc51b2e36236f718e31d97514c9f246cbf12f2462dd7d46cb84cd4a68b3839e64545393c88a36b3619073cc3dc9e8f6385997c39e7a2ce764f658319dc48d962cc9eb2e0f516c8b32563bbcc79b0c2cd0e2bde61dc632e6872fb2e1220ec723a84b2df27f1e611b72cdc2fdd62e6cb73cd4be12cbf2228dace764ad1513e7592f659176397c4b89763cecf20b39dd648dd45b21665793ecb2362cc97a3687658cb0f62fd0e777997e124448491d499234d53ecb7cb4c167516c9357c9271d6bf4bc1dc9f93cf43496683b945faa297c5441c46cc68bbac4eb6c4e917698a38daccd243c8dc1ceb4ccd6b2b7)
(k 6 5 10 0x578b35d8bf09f75b2c599f31d5ba6425e6db2dc2196772ccd24ac91649f20cb3f91b4cd644ca44e19ad3413779afcb73c89396e793e622a5))))))))
(br 80
(br 158
(br 66
(k 8 5 12 0x41ceb04bc3daadb0db6a90983cd43cd66424888f384d2475893d34f64bc4db67f2124260e474d91b651c263626a7d42451b6e4e3651ac30fe41d0939cc66d88491b434d5f220e20f5348e367f089c6d073facc7f83fc4e869abe5b207f83cd4408a6c4e12db091c1e6af957b2c8391b4849fa371d5991303c98dd6cb7c831c3c87b6c44b55462129088dc25b644c18e27477cb2d5eb7222798eb659099a873c7ca3a57132924b54989bfd6613f166998ebfc5bc25ca3ac9992b266b788bec29c811565798c7facc9f27e2cdfe4f97b1d73f29d95096589f8632cc9f998ef1d0ff438799ba4e51e5f455bc4df2d3)
(k 8 5 15 0x5d8f9425461f2a3b09b4368eb848364fe699b436596265773f598659766d6d86c86ccb53661a8c18629c3ca7d966d89b4df206598d462ed326d9a8cb41ca39f207969bfe429920e3f986102cb57830c795b5f31369c468a651325787f19651865b64709b2995d9b56705111036c4e3aa365884a65763fc12627110ff3e596a30998990983aed66424af10989aedb64243e63a1a687acd094c9b41f4ba28c5dc1e12459a94946c8486d4caee0a8d132849f644cb75f907106f907f8990583d344166e1ec3dcbc3db4c6d8e195a0e7f89a6576e5096c6d6622444b6c3cb942261e6d9756e0996d8db3ad6f0f1cb0757911092690fb87c746da6a4d9752ed5))
(br 164
(br 131
(k 8 5 12 0x12d12d75abc9a8a57c9ca25c7f15eab13ef33acbe27ceb1c2ab89835536970fa7085bc5511998729fe5b1359afc4e94a28d2d10943cd47dadd0a0698a87b7ba7442a5d66c30853f8919fd5e1b46312d3ec7c3eabc9688f98c91abe6a857c8851d609341c7c2de9a82c55233fa7418e6a227233f889a1dfea359b2c514a1a96228a899d349d9a88d097ade22a57c8b70c64556ea522625b230a5aac569a48c9716e45889b40e648cf71126a35ca077879f43ea6c91a341ee2652909468498c6cb3e9fd66bb)
(br 149
(k 8 5 13 0x49c9a7b1b636cfe85166d31664452ed510a1aa4d4d81cc758e67d4fa15a6f32122130f2949b0a6c3df2a314d42b4e2279b0c3e51a909051f30f45e6a13626e0a7d2128d23c3e4e517d4a414e5469ee22bb03507f69a6a0fed328c3dd4645319f421da628c79c44fe1fd3a44428df27d46acc1e6a3c4451e227f69a7e2a2ecd92743dd465da349f828b31fe7d275aa4543cd6644c2434cf38a8f728e0a4d415c873f843bdceb31a8c2ad3540b4e123516624f156c87f0f9438eb3f98d4607f1d69f4d5f31516709699f50acb)
(br 137
(k 8 5 12 0x14a8d0a56d9a427c4fc55a636d860e136b94db5d8d46d842c55f27d087978a599a2a1a6423545bc847ba3e15ea5216433b14a3ee2a214a588cceda28c51aecfa34cdb03da34d388aec4454a6a9211f727b6adee67703f84462e9f3ca944f92d3183acc7654568e85698db3842156ed310aa36186325a11b233f92d7facc27e9a13f150fab342b4c4f9a636d1a1fc6da7d0aaf65a2448475a3e90b4d270933fa3d4a5b455b94f71666d8fa7f07b4088ba771f599cad3428e10b2a15b6af79890bac4f90e3e4fe0889ec9ab342b4c59a0a4250a9d5b8b30db3fabdaabf)
(k 8 5 12 0x215b28493b88b4c5983da15a62141fd0aeb0857bb4e226a8db0e159a5c8aa2ed379afc7989db4cf759885135429f5f2216122cc799f49fb56220f37bace0acb0635b8e514a72ade4216e3ccfe34c698bbaeadd4b2116e2fd0a2dd4a6acb62e1aa3cd0b27085439e7330da45d3a690ee2ed1730e9a0d399a7de66aa9427de6126d313f9198c0f3998f342b4c79abc829f659f62a1762bc69ccdf226e51e66d34f9f4618bf26ada1f2d33ea144cdb64bb54485a65d8bb1239fcbc5dccdf208597a66d325e3ce664bd5eb74fa9622fb))))
(br 149
(k 8 5 12 0x79841e268f3fa74445b6354db9a849c1c4c8bef33f8db1b2444c24d4da5c0be9f79b4c7992e2230f6d90f137077cb0c8e9179aa2643d1d4c87f21e9b23c4147fcd5664b5ca998d9591f41cb35a6a6c59c4e0e5644c9027d1f2a588aec4c879c44889118abe44461227d661ce4553f137c9fda647c70bfcdb10e1fc874d8932232f698ff12d83c7e6a1571f08769cbe2af9519350c23fa4d762cdaa34c1a9fc84b6d3acb)
(br 131
(k 7 5 10 0xcb070b2e2b3309d5bcb4226af5f896c4c26e12815dc5c4b44eaad7e1134ccb4106b723e2a44e5b335db941972f888a530ccb96be445c72c6e9a212bb30cbe059bfc8f8b8f78daec276367cb0d0624e276671f1864fc6d9735)
(k 8 5 13 0x44441912db06d4d44cb95fe84b4c354f3578e54b8e51aaaf111699e6971328887b6a89d798ee6ebf1fe36484a748da0b3559844a044d966a3223096d911454d906ccb5468aa6d357cb2c6992f729111cae16d84fccc4393e5dcbcb77c92f36c6db0c3f95e6aadd121b6d516e6db0c4bcf94b69a1cb2d4be22bb3b86cc547b8bb25dff2d0da415d65dc5c2bd1288b6c3fb942ecb7a280fed365ccc1f4871966369cbe2a2dc1fc9932836add4ad38ebe6c220a9d16e4bbccd5109968bb34d03110fe2ad5e14a7b69840c4577171aa50e121aa8188b6c1667f34cf64b5aae504fe763c8a50793193e18dd64cd165ed38892f5bbe57f13)))))
(br 66
(br 105
(k 7 5 11 0x1cb091ca46c27eb7a1b9d670516e3ce93111ce7293e02fa7de7493e62227c5fbce132b0a4b1c48be622fb25e828cb4253b20a414455bcfc4247f8cea6c15962de23495982fa8c4265e4be771b72897ac34513e44656978cb49c394c72fa4c25f313)
(k 8 5 12 0x1d70527e91c1c16e3a3e4ce849091ca2ce1307a4864b566f0f109475463ec4de1f096190f20a9f64c6c5593e355b636d9625c3e52e7761865a923e48b2d0a7558db499870f6384f996eb20a7c93b1d69f1aadb5f8db11321be5869726a4d596187096d90744cc37ca8c355f62472d83b1cc72718641cc37c8f3638c720ef94f8f31ab0f1465f94d65c25b620cdb1dc1dd5e9915e6189fc458ea71f26d8849ca65618ff3e592a3a18c93fc828eb84b2c7589f6587ca7d6632cb333c1c7fa0a4dc5f849096190f27d931b9a9fc8da4209f3690f90c4d666d8a398df23fc8dcd4849358dacc474f22267710f8998d86f91f6db51839b2c28bec8288365a7c2366f89b6d5eb7))
(br 106
(k 6 5 8 0x27e196c72a8c772bfc939922dd4625c790a36dc7d8f0f166394599caa3898e50c993a5c5264ec783cb46394632d3628d6f11)
(br 114
(k 5 5 7 0x41c34dfe879093860e14f0f09387bec3fcee0bee1978e143c46e132fa6c4d86a3)
(k 8 5 12 0x444aa8109f212db222c3518425964cc9d8e42459c45a66d14632c83a8d364e488c4da6f92224454e3fd9628d8641c9993836d96a31b6af4d879c4465836b2d3212f51be6231369889913137116d8db1f31341d96af0cb7fa0e1330793b1c559321210e6f965a662617c18d324fbe622d32ad1446cf9838af0c753a8e1e18e43e36a7b08638c37cc1c26da63e5094895ecb2e863883c24a3b1d966d1f21b683a4c425fe83b2d8e31d0757955333509cbac7f265a63849c98c699c25f51857a640f5465f9a84c89f65b4c19ce11e8671fc438fe4d4ca6d9da8d67051b60ef1307cc4626db5790905596f1189be5a63cc32d32ff43c658f94c89984c1c6d9d632d4983c458e32c63abc5198e7ccb428c9963c246da121a7617cc44ca324ff13f8385515f1d878c7a4be449893b1e0f099a8b725c1b63e0da444ff3b65a8e0a8d)))))))))))
(br 100
(br 74
(br 91
(br 105
(br 143
(k 8 5 14 0x9ca03212821b448d04e21b497a763bc4c4d522e7b0a730d046d1273c0492822636a3348ab9e6b625e6d4f516ff12524a8b7fc4e423cc8923aab0db3b8bcc442921415e64864a2626d214286ff8b8a09c61b974492f25f0d22ea4a1525a7c543da262ca7926a92a749d9e67f9089f8288927517276e70449748a4986d45844d0556f386cfc4588b0ce850d21bd16828857f994d60bca19b434a8c349468508ba7cc6414ce914488d27244d2451c84a4cf4feb3)
(br 139
(k 7 5 11 0xf324c46a1c565e67711b250a3448773f843672202ff24cd35508db0c96a62c34b2033f53e3a20c51a25331124ea4e5f3b13944c4e6a64365f3b0f21f69f38a4c799157d92f2c8ab0bea31fe8685448eb23498898bacb9becb6d2e724545b28c449fe86f90697d9297585cdf2fb2baeb9ca7cef49)
(br 137
(k 8 5 11 0x9f266b08a342bfc42cf45853a39d3e4f561266b3496be2673b4f433848945ce8997c349389bced47161458eb116e79e9153bd7d1e29cb0a4b5f51d3e505251162675f24a8b98a2a6b0ef5b7fc8429e620ee713c82ad3d44cc50a29c7f9562ad3d44a16c20774ea3c2ac9d99bfe860d67704ebfc4ed7e671d13e2cc4888b4ea3c9fafd1e4a0de8b1164ea1e5ef91614e87fd7d3b448911e46d2c222c9d92886d867a6511a09e79245f2896587f9f26b09e27cab455f289429431d4851434e932430da469acef3f)
(k 8 5 13 0x27b0112f2734724d01496430520af307f05942cf63a10a89a489988b4ea1cc2a5aab13925f338ec95f24cc4167297a2c4bd534f5964ecef5b0d2f34049d8f38ac9642ff17590843be5fe1e74928f2512198a2490a934f8a88ece44767b3724a9ca3a13d4fa4ed69dc9c272939e89aa7a9309d43be4ca10c38a4d132f86bec829f641442a0b3f24a495220bf3d2250aff5994f0f308934889add966227ead9ecb392bfc2742764b3b34c06421073327acb07f3889f9eec24fe7a1fc97a765144b9e1b1b))))
(br 81
(br 141
(k 8 5 11 0xcf24b0f05b8392587c7c829f6252e725293c7e0e9f22643d3a28679678f320ca5bfc4959f0f8f892c3dce20c80c3c3fd072d0ff418cf87c7c4961ee73a8f31562767bbd8b9d948570bfc808a721494a0dfe29e1eb32dc8483a029288aa0d071316ac043fdab25349071fe83c965b171159782693e1e1ed0f6792f2724122a4e60f0924a91141245e68a859a833b8396c2f84191344bceb643d9e52e2a10f6785f9dd660e698f89ea829a99c9a87b3f93f311164c4a247d3715135ac83ad4c9f9890f9dc1dcf0d)
(br 137
(k 8 5 15 0xa5a4f5f73be52125b1720e8baae3e51741490ca48b8fe4e9308645d2142879242eb49d3b1161ec8ba590d84b9c8214393d247595cd34710190a1a8b90d04fa3a2cd33324e486524b62e3e49490527838349232d0f634a743d88d93870a0a7b2966bab9e64a9f16145d4e22c9d88b59a4b2113b292856a93b59846cb60f170771566b5250a22dcef999bfc455124ed498b89329c4ed844f53345c261b2f2423e61a1f9090f24be1293242852124250ab324a99889485c2435219d9a4d609197c360b0f0f61a51617f311a65a20a2feaf2d428b6a7484acc4957f1586855bfc94c3c1dcd63fe626790835d2c5586aa2696678b842a127b2868b10fa583599c259a4a198d175f29252525a5c5c428792244c5128525aadf31f)
(br 125
(k 8 5 12 0xab4550f02fa246b3cc848aa1a4344ecd60e12586b849292586ad6418793126299979153cd0f0f98787c9e49d86cbc2f8429e57e50e1e63aba4c354d21177f9a5160bb290e1868d58b9a53a0f32b9a4318fe9889395de61e66b34914f23553115f97a2e690f2131869d4e145cd29d22e8a8e122f319c9aa6d49826c698a8319a61ef914387a5e454799e537210499a62a6ac5d0b4926a4be4e4966221e770ee9d839751315fc962a0d67b0f32f10f9ea4c3fd1624c86ce6ba6909298c7b8aa6c8693580a631d908a1c747588ed2cdb2f23a495d698b562f3b)
(k 7 5 11 0x20f152031f24a13b259984ecce3f0d1258a92599905938750854dae68b136adcb4a0ca48a9329c9852ac86a6c82d6f12798fc84429094965a8f91f26284cb4d22032712596d2d1b17090c0424e4305938416872111d35c961e25af90ef0909b96a0a87c962e17f2712984a5a4b692b30d60d74b2f87713d3e0414fa4b4b3fc5e0eeb))))
(br 78
(k 8 5 13 0x41c678ff4062e85080d55162ac8710f45692f9428694ec8087987a6ceefb08aa2c80cecd24045262af927c83c5d0a2143e62b2526ceeeb067c35f64a50d83b2c86a0e1dcbf09f839fc8b8f922f315f8772529f838d51f2428289fc8598afd17270d66a8a4c94a4be6670f7d91720a7d8b0cd602651498bc1c41e62d509dc55f60d75387a0e4b496a7e2f2575a4c1dd562ac44c363651d314047f88980c6c87d8432d225f947584f7250776a8ab44c5c87a360779fb2ec232c73afe4b0d10f4ce92494429273155be516126ab2932951c55a3a499432bf15a48a3a1c8f92be4a4c5dd7131167fa8e4ec1375945bfcd215645c4ea644c4d8eb3ba443fcd287928eb2b2224eeabd4e0222c851fe774944fc7f99c7e2e1571f15392a42495267f19e33e3e23c92c5447ec2cf998cf19f730da1b522770ee899fa2e1af3)
(k 7 5 11 0x84907a1a1432c909ce750aef33791555d9e9b2128b894a2e9b99a269f084a7c8b14b849fea6b324241c899137ca155626b1b25b330f7134f90727c42c3c5711b839fd673d10f1e4e7908cf8b9271f243c31a6d9e85558739f6999fd3e21e21f3d2d9fd6725))))
(br 89
(br 141
(br 66
(k 8 5 12 0x41c83b646cc5ca989f21e7b519b32b21e7fa2e9b10ea986f22e80c1d9e1bd1245d1f19e874d8319093da8c262553db64ff43075a7e0a8795313f058f909838cf19f0f2770706927e0b1f4d90721ecf3cc4153e415e65b3dcfe5a49f93f1fd3eeb12ea08732466bb08a38e9179fc3c1fe77079283ccff092a64f837a46ab4ed2e1ec8ba7d464559f0798cd42ac9f27b3b929174f612226024f444cec4fcae261572dcf444a4a9dc5dfed3)
(br 108
(k 8 5 11 0x25698b3c24b0519e719abcc7b8709a50e41d9e41d3ecb017cae451b5c23dd07679ec43c6fa987b679531eecfa189ec34f73cc50d5679cfccf708f34da2c2a7058f886a04839ec45e0f4b10d1c32540c8d9e225171ee449c42d85b38871949317bb8492b4d3ea31967989ab2e1a5062a1236591579907a095d0e54c2a32b67b2cf3378e12522632ba8b3c4968e15395d460ecb2624d62aa34f85660af327e25731a8895b3d232b29f8b73b70c1cf67f)
(k 8 5 13 0x3fde6971466a9b43867a910914b86f2d9ac468ce435c2cf1a62347fb54f34b853853a4a69c5d1aff036cad1acf22e9a9a69f5183d9fcd31a72126a69a3424b172427b7f8d34d53ea32dcb47989da1c5b20a7b8b61168926ccef32b227aab87b547b8b64f48d09e99d126979b852e0f7a9c144d95b369598ac3449522cf27c3d82688d9dc3d9f4351880a4aa99fea369c7c54d3e2468706f83aac4ae0a0ff3d4960e9f20e0df0746891a1c82a469f3fd444481133d55a465b83b852e234919fc257051228ac1e6a1fc44a45c29f131a9a76545ee24a4c67735a5820cd4ff91b3d461254fc1451a771310e27b253f95b49427d2227cff3d90bfda6cb)))
(br 131
(br 63
(br 157
(k 6 5 9 0x14b15f9295f91b1c51c3c8abac8a93d3fe462343ecf46abacb633ca090f7c90e5751266638939299e51895b2c6a8553db1c6aa251b2d0876a9170eb49d7ea61e65b15f1f5aa3db1d1b3f)
(k 8 5 12 0x13d1519ebdcaba1e43c930a396b64824f4b69b2ca8f8384b74f3d8855193116c51cb40f63798bddb34b13611796df4488469f4b651c9696f30f60aa7b468f907b518a39ace43d87b4696e3e296208419e9ed26494379ee3e4f7679c47b93ea32629f8aa19ef943dee7b6c9510b30927e47e136d115366a21ed3522b51b6cc428e2a1ed15878f70e35910e6c9f4557cd24a3a7e21eb5a2f516c863d449f98f497fc950b2b07124a853668e50d15096a363e490246cb3f9ac95e63646cd4c428854fa8c2e9468d8bbac10f3f4b93509f92cfdd64a4495c2496534711520b3e661cca31534f8a9a7d2e18c96b3d473538467825cb36d92d46562126313f4b1c22dcce46cb))
(br 75
(k 8 5 11 0xd28728c878de8510e0d27d246874f85b21c9690987a14de710a243c73bad0e16d223fc87a1d0a9b0de4f93b3486f27c4f90f3f65b841a59621c5936a343787c8d23799c9a2186f27c3cd9647e764370b641ab3b9882f25acb2a875a1ce70de6707cc7d7e48c6f3393b48d1f96d7d3648c26723a793b80cb416e764ed973f19623f2b15357e3e26c8df210aab87bde6a1973f44c4cc8acfd97670715f86f33cedc289)
(k 8 5 12 0x6721c414ce4ee564add69b136385ee21e4d49ac953f530ae438854f89f4dcf5d69122e9287b1fe8d249236c812ea693126a19ec1f5264ec5d348a9cac91d4419d2635cecf6e10d63d8491aa6f49a34da2ac47e464edc27b4888905625a4c0ff959ed122ac7b3592543cbf49a6d0ac70694287b98ce61eecf10f42a24f62127b0d62566b3db1c9e13646cac0f65b7fa471f106125021e74b1b32b3dafc4187b48c73a3446cce5a246d9256cb7bb3cae26cd9136e712233c33e7675d0ce209165b3dc28111f3cd3619f3b709ecce1226b02dca4d709252f711f9584499642cadd61125b28e8599842afdee630d21ee638f9964c46926acb0e69936a347b86d1070965b853ea3)))
(br 121
(br 63
(k 7 5 10 0x51c34a79466cc5c8b9b2405d64346cc5e9636480baca1a2f4b94a2c50d8e48495a3f5318e7b828a5c8c75c7e032d051caeae45dd632d17091434aefa52c468b61b2a73dcacbe1ec930ff95a3f2945bdc6c8329d6d92b88b6a8571974111f80a12d5408d51ab3d20ad9499231272b1252b25b67b4382b64f61744908aa1a413da4c1f4d52d91565a5d1b3f)
(k 8 5 12 0x4ac5260af713d8991f26c4266a5f75a443547b21496a988522f53a18d927a4566227e93869b5c222b4922e8acc449c351ac709fc7e764fd7e41509356564ecbf21a4fe3f533891f4d90923ef70d65f9152770d44cfdc21133f22a224449c6272d32c22626125ef1f46a5c0e25b1ee6996896d3c43446c55ee2fe132b17f1724b1f9a91f21a48dfe8fd5d36365c2a321a8b846bae263dd9e50c46a766921495895a351548626f77f889262a1899455c20b6a346bde3e33c364962790c891264486767d0c0d66912b348d6ff63a347f8894b8996cb867e8b))
(br 101
(k 8 5 13 0x4950914614f3f69c344d41bc52d3f329aec2d3868d384c7c4ae8634e12eb0d322caba38a3276d31c24ed2169c94215616988d7ca2496897709212470d69cf63e1129711251b840fa639e92d24243be512d34f93b11646a5c4f53e9284bc8d3bb0b4c91c267f130672a60e291455f31f5591d07f869472b67bdc708fe2347f7b82167e91a1c10b3d898de650711ee264385d0da8537a244551a8f81c6ae44cc49fc949fcf6461ec4951b159d9fda6ff)
(k 8 5 14 0x21a4359f2b20b230364853fb4c828f9a4a7e2eeb2664867641442a6c82cee4626d3b1169db4e3e415174ec4dc7c968692160b4995bfc09abdcc669a4a1a524cf8fc3c091a6a553dc3c7fb1cb0a7e1ecfa13701266ff35b4d0a21e9334c8b9c28687b87b651629680c7c434ca52ccf4dc8c9d9218081fd3ed313f058bbac215a64b4e79e92d25a574f8573857f132561054dcc44da465a2142b8ff33458851944ba6c429fda6ff2264589b33e3e2448b73c3d47250ce3ae127f892a462352595d5e1e09b11622e5b36a3686424f613da18fc42a767b91bfc9292546c3d8e42480c5c495d6426570f084c7ce73d812b98c5dfe6939c3da131f2b8692272d06998c24da8d11f73a2e31d2325dfe9b0ff9690913eeb429fd46d5)))))
(br 85
(br 105
(br 146
(k 7 5 12 0x11f1019ecfc86cc419649cfd1f86d048fa7e27f236392147c90a3f318094f1214d93fa7c7e1a7b27a2366fa7846cdf473d89b1469d4f86f1ec9f4ec96927312771d09f90c7e0245df2eb1f22149d0d673b08b690af99e8a723aa0c3429d96f995c4c6587b4e9213e463885475f26b9e84fc8cf924245cf942dfc909f33d4d8a09f22167f13042d5df3231f3331d420a74eeff)
(br 141
(k 6 5 9 0x8b9ac4f82665a89518851b29f8bbfc8487d2ce27d968fb864242484c4e573d089518991465b8fa2f0113f8f93d1592fd04228f6269d5e70d)
(k 8 5 12 0x4844fcac8f91f49c2423df223e770d24e0869f8ba3eeb091a3a4cd177c9ac8ea0b4398bfc9389f8389b5f31d49e1a54c86a2af927f1d959774543dac27513f416c33b8f891c151d1054fa3b6123e51d3b9893b2bf1db0c843aa7623b2b3887523e3acec3b9c6c30d0ee216c24c51e29c4496498a15432623890b619fbe6264748e8892965867e6b98c4c56c3ca641b5476120b39988991f244d851d9ec85fecb0909d7170eb4f379174345f9f92d22f3108945a163e4c429f3195c2491c0415656146778a92b1171f9cc341de2a869010ee44a2b0d8f8ce8218e5f28e53d8e5867e17e93010cb3ac3490a127b8851124380c9c36a928a82e9049f9f6024544f4be16c389b4ef3f26b3986c7cf6f3)))
(br 112
(br 131
(k 7 5 10 0x429cc55c5f398f7089c14f70fa4cac2470f3d8cb1cd0f2ec3454e3648c92bcc928da9990f1ee467723627e7e4eb2e1a971f68d89d04ecd61f3b1272044c9e59ecb125a0a4e1a21e9aa74276822766b3b13a276829319e15c3c8da634fb2c9d89ac3e921e41eeaf1b92a1656a324a141b2c95260b3494287b0429ec7bd061e415258f95e46c7)
(k 8 5 12 0x1fe54e1f2b21efb026a467b878554587b1271f3fd8e0f71343c1de2697478935241ee56ff10d91bec6c90a215331351c940d67724b214b9092a292a7d460369de1aa37d88a9134553f217fb2c448999888907b3686d51a667a1467b25e4a0f6a313f45bde5644e1227ec70892567145bdc50643258a8cb53c1ecd66383c93a776589d49cfc4f4274ee44cfd2f1f86bcc989f619ccb47c448a34cc4cb2a7a48c1373b42d949f7fcc43fe7a25d37259087fc7ccb24a23c67bfd96a30a3929351ff3d21f25a1b665613d1ed2ef313a25e7a7db2c28ce22ea3ee9e410f69b33b661b1b))
(br 77
(k 8 5 11 0x9311742afc65b3c455e6d92460b68290190c7de606f8f9ff070e23a9fe2031f6abce66970f649410e3eff0969ccae9f83855dff2322ed50d60d72513e8342c1df6c7091c151747d8e244fb23f096a850cf71f45de6214a98854fb1c4885b4fc5e0eeb1d623e7b6387710ac73ac7c8733d8494aa85244219ed8e23ef94bc8e0f0f13e20acf43d0a4863e50495b549d9178093b2af2b22e7992a14679217fb2d3a3ec92a63210fba789ecc5fe33e1f2b07b33c35b243c3ccf665c340f71f879fe06a96ceb1f79cad2f1b)
(br 56
(br 161
(k 8 5 11 0x13b214799258d87319e53a2c8d891c961f5395913226eb32df2d92623b88ec55f62147b2a33b4b40f75791d260e41448c961e46c92c3c8aa3f1d8b88fc556d23a245b32520e488777f91741d9e213073fd3536899bfd0796cc5f2a313191848cae7912387954ab8ff1fe879e646a3928fb43daa24a853649283dcfdf71517f09798791bc7328c8aa1e51912852622a8ea104798cc879ccae7724e2030f91a4e0ec7)
(br 147
(k 8 5 12 0x8fbaca4a1e15cd911e9386bec6385f90c931b25fc4d1e0f951afc28df2263155fbec454f995c4eaf25113448fb43d8e43ceb4bb5451886a8db228c51b6428db2419590113e8fa8c80a1459662d944c6c4e549236a394782a931395867a8c24e727786b2c6c89f95c933b91222477292d58b847c2428d1f4f2ae55cf71f14784a0b3f2ae9a87529eb31595bcc2d91232c379969123e3988fa1f2b27caa4b51332d0d48a252e2365f1094a6a6406465724a4961e24c96a7cafafce72b24633cf607365b3ea64253f0d13e47833cd4770f2857d88589be54625c7723e21a2437a3e54c918aa48e5b513b891947514295c9190f3b97e37a4d8f07)
(k 8 5 11 0x777cc346c8553b85595891a8c8b8cf87afdf6146d910a2a9dc8fa1ebf75c944961e1ddf64250f75b54a98675190d9987321ad908ed1d1e3e51d15d9ea39588aa8df6cb23e4243bc5daa1233322a435157bcad174791548c1b4ee63c35179fbcc6590f67898c7c98a144785767b2d4622e28eb2cf4c5b23ec8bc35131b092bed0a1129f1ee1ccaa3a9dc2a8ea3cc8798d0a23ef31cd97534b87989695ce6772560ee6d6aa4c1b526428be244798edd606b92a15f73f6387349412673989143d9b4262f743ce68523642896a369f65a4417cee15c17cae6d24ccba985716c48b2d3f29087c25262030942887c8cbe1dc8792da0a4c6d20815c8a8548a3d4707)))
(br 147
(br 42
(k 7 5 12 0x7589363afc42c6c75827e93232d89731cee24d3231c4b91f246936392448cb644d2e48e6af91d69982c9cc97958977c89363c942767b6391311392d4eae27e474942c1c42a8217e0e3644ca4c958f76c93e7e1be9e25c770b24154f2b8f86ccfc75d3c2832d63c1e4a4ac45c544fd1763bec2f92517d8f07a4bcc0ee49cedee20ecf39886bdc4ecf71f21acf27db2212f320e44c7c39b3c48c8689a7d2ecb)
(k 8 5 12 0x46c32d1b39cc48e8898d87721e896a8d51aa6f10a8983a5c0ed0a17e3e20e86cac2bbe4a2364cb0f24997c3544fb2cdb35226948794a4bf1f07950e0e33c49afce6859888522e17ca2790eb929413bc042fa3e404da2370142a263a0f27717c23d963b9d44790d45d7e144be938486c9d6bf0f6262937cc1c5d4921268b262d536cd43c8492567996889a2449a2cdb1f13e3563e65827b2cea54c98ce4d549c2482a309f9291f212cb3566226aeb02f935471f24a3dc89a8e56d921224b3586b2c8247c8ba148fa7242c6c899138f8f942b5427df6cb4492322491cc4226760bea33ac9b1f0f920d129282b92447edb2b1123ee6af998a144fb2e0e91))
(k 8 5 12 0x3567a5b21e6a95356e3647e0e41d1b10f8dcf5128522e5b61e4c487a2e8f7590d6582aa64a993d92a4498848c167a1ef3144a1636d90ee7583b90144c3ceb6a91f12b4153142a263635442d1c6a8ee11f35c6d0b53202135aa47cf7af842a253f2383a5c3394f998cf0fb6a87792c5c80c7dd643495b547ca2a22af947457679158fb2dee1f23e59e8113920849c25326d1ee25b1f2d89f65a442465a12339cc5ee1ccf984a160e2028108b8e8991f339355266d1ee75a447ba122051e424e63ecd54252548a161e262f741c1128520ecb36a7c43442cc5ee22b3112598a160ecf2124764b0f08235487a1483c9492c352213f0798c7e36a3))))))
(br 121
(k 7 5 11 0x13b1f26621b539783c98e3f2113a1fd332b45c1a53b6d0d20f73b9c884cc5aa3f92f1ee7b38893131425264b4c8810a29308134a6d3a4c52145c8a88abdc6aa6c7f3b4950b3501a4f6f79d88bce52624d3207f9287b4ccecf222a0bf157bcc49dc950ae1)
(k 8 5 12 0x355129f116e72663e64b171054f9f24962e22c8aa3f3b24a7fc5e867120a8a88acc50a4c62e27c426ae43ede869ee5e45c49cec49a2ed9107499311e5328592b8426df210a7f6a9498786d1156ca6c6cb844866222ad94d92155d1522f074298dfe2144d90f485c25718f472a22ae4ecf987d46563844745cbcf63844ecd47b8638b9c28507bc1dc21e5124eb653e21b314543f89d9abe43f8c608e3c9c3779589d7cc1c21f079593b7ccbc7c898ce4da4048a9f349879071c4475f27fa5c5d26fb21e9a93b7c8570ae8fcad3647d0908583a3e631391059c91554db24331c9d3e243012430524a11692cd6031f0f24ecd218c24a82d0cd32b42c3d9e47c4266247d36f924244df32541dceeb)))))
(br 134
(br 78
(br 91
(br 68
(k 7 5 11 0x809014fa8c29a778088a9dc4549ad6e2e80abd46fb08b41db246dcec3117579013b93973b4c8f91f1e455cfc8fa0b013bbcc28dce579165241dc8b3388b08b2a9dd7f4d8a8979dc6994657cc457a660b13)
(k 8 5 13 0x7d92335023d7e7f4993920279518af05f349013ca8de6202fb6989334c4987f99c1c48666f3658f3202d3146bf22a24b4b24b619f9e6cb899dc698a311e7b898e730c8f8d8af7d89344d15226829ec49c1d969f0516984db0c1454ea38d8e72764564a80b0e1e0cf202bfaa90134d1f3b069a3e4249c23e66cf97b2df64fc8fa6c5391f659b465853c7e3623e7ecf79843e5e9883db2e7ea713239e9a0a34d3cee61b31b2770f1f33306d659176ccfec28f2669f9314c90f4ce4a1a436a4c93b9e9abf89a2ca687dbe469a3c4c97f3509389c153e2ac1e4fe9307f49893087989e5f6cb1f6485964855ef3049b2db27c8536630536c4c799131b596d33b879cd432e4f050a714e872fe6a3cd4d82cfc7da9a3ec4cdb31392be42fdf623f1b0ef3f79b3d1659))
(br 85
(k 7 5 11 0x29c1dd26cb0ee1e47765a6c3b892cac9b08a406267b9dd96d311738469a8e362fce10a357a0e0e34c4067e70a2c809c21464505d6997d02af79a2427cf726d5e3b8a09dcaf05b495393b826e4277579ede615e9f4c82107b9ee0f490f249c93c4c3d8d63cc8c9391392c855e3dd9e7720a99927898915792569a7d967d)
(k 8 5 13 0x27ca308151b9c3f9211fc279f6564fb2c22d2617c8b3488ec5c92b0e4e33c9944880a4a7520536bf0fe26cba4c8d91e69b6589922e1069cc5c8aa308d518d34185d4d88316c89a027b07b2e914be20c1375727d54404f641cfd139dbcd1226448cf6cb121798f365a6c82996d33e8384a37d84ca362628c4c9944c9136590f92c0432d36699f6467b1320fb2f0ff3b07d3ca7f2365b3c0fb4b928bf2c852e4a9ab2d1a32d3f7094f1f451c5c51c7da607d97a03574d8e111e4d9c321136a311a236028920223f05699f4f6f33b8e1264698cf3091509c91483353e44d5f65f44c416370144a8c918f670841cbd9e26b5903fc164e7d838414f6d320a7789b2d3eaf)))
(br 70
(br 87
(br 137
(k 7 5 12 0x24df647d46112a34c8246773add4598ee990593a89f1dd332f0ee1671f208752c897a467b246b332d85961f645994328ef2311e3b87722cfa970ee89091b2c8b204cab3112b779d1446d3bac8a344c54a0a624b87d16d0f0fa912b84895c4113e3b91ed316e29d9623c6a20e9629c934b88b3d85515cee5914e498b3308cb1ec539664f2a996c325)
(k 8 5 11 0x1231324fe4acf27e264418b2cf7db2c8ba3ed319e9f8834489923cca15d4b0ef3f9284b88f4dc962af319e1014db3ce64e4478f61f60f254992f39c3badda613248d9e7724648d360c69f3ec1d9647c514b222b573b8a726c929f51614e7b0f68963cbc2b89e9654e1dd073e89cb1d134b799e433d3224c49a3c997d93b0b34cb3d96022cba81a2a2b1f08b2663e264898dcd5e6f71661e623df649cf63cd9e3cd0f1e7175988f32c59c946393f2f91d1451c59a464b153284ccd418f3b45df622e4fbee5e17430a3c7979d143cd8e515318bc5512a3))
(br 91
(k 7 5 10 0x11b13e7f21e21e36c311622d331322a8b91359859d2c4392f52d3f89994439e6244cb3d45892c4d3ed322621da63e4cf0793cd9e9b10e3d91f1e69120cda236f367995161fc990d346e2e894f83fa2cd32126988aa4421f599a904879e61ae765b8dc7c89b9d66a3)
(k 8 5 13 0x11323646dcea3146cb19628e4ae13cc65a7c4ad467b8f76cb1c8d91b9d8877b8899ce554c89dc1d3d0779287770c4c30e6af76582262a2566baf8898dc4c8a88b9abdde61ef0713b2133548e7a4adeef363829e7e8724639c874b86529c38a5d3f133dda61ce3dc8d92b7bb3d96710cf28b1f09b69b9ce32519e51e0e26de65049192869a7c3de6acf65935738cf0d68b0bed39d8cf24b1f1a683b9e2e46d1315226839e634c79a463623622e6af3b78f910f8db3eb22268b34e2e17c16eb31b34c595418a9a6763dcd3276256717bcd59644c89a2c9c94b928872253ed37399546b3)))
(br 76
(br 58
(k 8 5 13 0x55a127732c22c915588b2456ed91120a767c6c67bcd363659628c913b8cb22516af2263cd3610ca5c1c3bb3c6589333d3727065a2d9e56ccb13645c7ca70774d8cb459bde6e10a332dc229c4594ecf4d95d5e28c3ed13579136c86565a2d6f2f0fe4d9c2364154e28b12e45909519dc898716c99604595e1e77a9c9d5641c41e46fb07f9185fcbc49c8dc2f30f370879996e132913385128b0a3898a391865947231462cbce6a3cc6b202a34d851bec4b9465fbcdc277579ec2249b578891131332d6ee7)
(k 7 5 11 0x709b438489164da9f82889a7caa24c82a0f1f63aac9e887c153641c83c8c49bcd1d6387bd4c8d85589a3ae14bacc399ee32c9e5f9223dd230b3532a84f954fe0f6bf1130f3238285f9ec9f20ec72aaac4f8f71fcee48c89a47059e82c9560ecb9385fc949192379c141dcf224afb6cd1441c4f9ccb38d8937d8e791921242b37995536af))
(k 8 5 12 0xe7065a6e4a137250eecb8387da3c318eecb2fabc5789b22eaf928af13330c519464a9b45adc22d17558e122d5e89196638425469b14629c7da3e5148dd061ea3448f68b5b8a341c28dee69b2c6c883c7d26c714e1e6894991b2368f6ca2d567111b829ce227250da976589b23e829c424dee12b13e7792c4dc24e47b2269f69b2c24d2ef35982ce720da97389341672526bcc938b34b8fb79a4c4f89f49ce208f9a9c49b26820cfc538813aa4b130f9378813aa6af769b2d5646cab2a69189dbddf72725e4944d63f1b82a6c495355590520b254d8c71dc9ac6da68f0aa34cea3ed13226634f89cc7c1f27520a049f5587ca044bd1f6992f938fb9a9ec18cfe2bf256ca7e46cb0fe538a78288fc8463cbc409d45867a3bc15a6104f7049a0cf7b09266a277214e52511b9c87792b4c1550644844c6def3526bcd5e7d))))
(br 128
(br 78
(br 79
(k 8 5 11 0x7b29aa344adc1556e236af12357995d70515e6181de26fd3eb541ec3d87755b4dfe7d846e8ed30d33eaacb72fdd7250935b8832255e2dc46abc7d832c9d5e22d273ed1b5ba254623e42a255628c9f8858da2442a4aab08546c42a2d12b769c5c246a32dda62dc92b0c49ca3949572383890adcab14691956af042a8e4ea585bc84a325e195468957c5df61948f90511aa39784a597050caa391abcaa8fa495a6ab07328e0e0e619546bf24b0593addd735)
(k 7 5 11 0x12dce498fd44afc42844c893dc7cfa07d7ec7c1f63f050fb2569aac8e9ce23a8f69865cbc4799653329351542e94c32d4e873d9351876d0f647d96534cb32a0a5344adc7d8a346890a5e44bcd36146891469b53899215a61e69b09b6aa8d7e34c42c75561a6ab15625efb5f8932dccb311ce23f1d29cd3559353549ac7c799a68290f27f136a9dc82a6a4d63e28cfb34e92855ba251717))
(br 70
(k 8 5 13 0x41c69a2546b7097c8d9e44abc44846e0e24d129f5192524ad328af314e49844d15e72f07e8fd2da268b1307f19e612253e33c8940a8d5f171964b6464fd0979a361972310b1b699171ce5503bcfdfe1dc9a1c47f4f8ff4da1447e6a355362131f83a361fa839e68d9355249a8521e8db567a9743893196798fd2655e8923648caf79a9225c93268973b92d263492be0e852be47ee24c5454f5028b824cb64ed03453f44fa4b56260d335109525022b29b1fe6786b3493584c1ce28521e8d8ff26b1f45d3644b5546b3)
(br 89
(k 8 5 13 0x105107829b48392141dfa15444d969f12192b9da697073c85a606b44c84cf2a879a8b350ef210892aa7e0aaf11b1552e093212428d8aa6b5791f41d0f1218dbf45fb1c225faa336b541079dbf43ba7ad39f8d34962e47444c77ac96e1ac8d86b3bc75a73f11b7e8876388769c5f0a1f48dcf411346e7f6525b8526c7412e6b23e44d96771ce899f9458bb4cda4743fe2e9b13f9e8d6d317e31e2e475fa4f46b699650224abf24a9f22e2bca38f85f9471f3dbcc75946638eb31ebf070f70f9a8ab8af28cf6f31ab0f0fa0f72d22d1bc989f0d6f323a0d67757c4ebefd0e6b710f758a3146d5798af8da6e4285)
(br 99
(k 7 5 11 0xfb11d42849c143cda609e5f95cf6751e68e848d3e7d83a165a4849a83ea15fa0f27da3bac929aa34d4626a7d26b0782c8e3eab1430a329a4f44c5df61a650dfa1f53f4707949cbdd648482cfc26b253dc1c39c5c839167ecbde61d426c7b9890a21455328f33ac75a6cfb051361ecd31d69b32887a6c758ee650eb31a1e7d909e41ec894289b137093aa8e46af)
(k 8 5 15 0x4710a7ea2421eeb738bf21ecf21e1863a7391343c968942adc6987b19e3d8fd46e3a8544aac4d8d644d7e0d6554bc7d8b6ade271d1fa7b226e74484d9cc2aa24ea44d471ec1fb377d844ade268dc7426ca324df616ea324dd72f226e70b23d9315665ef31d43db54caaf0938fb4d91384afd463ecab20e224fea320a33df6225e628ce791a6c44b4d5e2ac2fd0a214ba6789339c73b548e9ce2fcda8544a8c6787e954e707e8fd90c4e3a73a1512af45c5c23e7d7e882bae6a32d1b1fa7d9943ad6e11b41adc4591b5b97d1285518909e44962e8505544adda626c908f222e48646654d816f2189d141ceb730a8d128510212f75c8e6a22f251d75f14749e8a6ac4c3ec7965a5f23909f55e9f)))))
(br 146
(br 62
(br 89
(k 8 5 12 0x90b6469887b6642851264acbf1b29f242e77e8cb3651d7089dc4d053fda6971364ed1722ed32c90f2fc87d7e6a1d69fd848b95f2cbf439d370f90abc348d5308d30ba53a2c970cb39d164bbe50e32c709263084c8cb3fde72b28279c1caa970b6266c241cc241c7c9849eaf89a34b08a7c5cff23f0f1fa39e1e4f1e61ee7639c9f13e5d8b8f327669c6dfe4d51f23ee787d864227b1f27aaf053bce829d9c24f1fa811c269827e7f170f73b2761ec9f7fb4ec321282a28af3f44f956d3a590738be62626b1b0a9a0677392da8fc849f9c21d6fd06677ad93f0f6e18f8f346c49cee6a24d3b1271f10f3d9e627c4f2f9de43611c60a91)
(br 87
(k 8 5 13 0x26c559ce8f32c3f5576108dbf67a11bbbbf6c27b048bac4195649c1dfa2ac27bac4d5ce6aa44c609383c4d1a0bf7d9e707132488e7416e26abac47c8d3607747bf440a6ccf1aa8d45c5c979218d89906b55d7c3bc5e2610420cd420c8c4cc5d13828cf2931708da4c4df608d41926eb15646c4c4112248c9189d759970520cd60e9f24e8790f0699ede7059184988d69cbc90bec3d9352432f798206a717103234cc15d62349d88d4fa4c5597e52c236973949d4c27e2e23446a0ea6fb0498933ca6d57232a624d029a82cc9d354c8499e51af383b1c23c4bd22fd758937d84dcbda61e41fa31a0d23208319e51acb2964ecbf9a8934be4efb839270eed320e0df3d2ac1ae7acb7e89f1dda64117e27c3b93eab7e82c91e7769a746a8ae4b9260c2a583aa5e93452764993efd9e82a98c32c824b9d4ee83a3626f9)
(k 8 5 13 0xd304fb4c69a7626f91e68783cc3d1ac70f26599e47ca76989095c790eb42afd8e041908585d73d8f8d549a2c90835a2707053c8626d365a7c908d643d2643c3ae7b0726a1ec93409a7058fb1c11f4f9084db1ca59e60e06b4fa5c14e9f65b4e26f94891d21e34cee2159e2fcd303da5c3d9de3e10b2b7f9415fbf6428b06b19e2e244214eea49ce260f27744daa1e493a5e0ef920e3ae0a20e4110abf898759ec3c8973ac3cbe4c28506b4ce26cb7e8f914c3c83da1c797e9dc4b947909fecb69a7d3aab)))
(k 8 5 13 0x3acd52ac26c8292e8555b1c28d0a9f09fcc60a11483a7d46b31fa41e2621d6e12783c4d562cc3b8635993643256276ff27e2ed35184dadcab6a883a2628c69c4e82ab3abe42ad4639d164b4fb11f9a882cd4f6ab638ab17eb36aa640f72363846d46cf14628c699465f8ba7c8b88ba26a7698e745c43c4c7da6c9f51be56e08b8ba9216f177cb4c8790f4db1c29c772927ccada63cc771d696927074bc4c8d867a162e0d69f738d32463e39c8f8d326dcf171a695c4df22571b0572765369a564b42ba2ed34dbe49da2a4cc8bb4d37497f9471fb4104f3594b98d248b9319ac6e0e5248123f1b87a8d668d))
(br 152
(br 106
(k 7 5 10 0x22ef989a7c4f88fbe626ab03de6a32cf77cc1d562fd66971967c9134d5173e49b559071f65f87fa2e27170eb8b88b10aeb89be56e9d0fb8a87fa1c9689b83afd6618679bdd170855f899215ef0755b1c8d98e46d2b11ac77b8c708d63c551b7f92711b46acc22c99a9a9d5b8b346be62615593a748acec116b78998e10ab78dbfc2de3e4593a96be62ea3)
(br 66
(k 8 5 12 0x15e32cf7051275595e3fd6f130ff44d5609e9386528dff135ba74579fe226af82889aacb74ec5c46d562fccb1c238643134c83f38483cd4328fb7090569abcbe13a3f91b2371351bfc4bdd649bec828eb46e0f351071f889a92fba286536c5d6e9f071798f78387bbcc51c5c798f741c1d5e17e15ea32fdf71741d32c707fbcd374d8c313f82c1e6a28c45d1f82cd446d1351c856e3fc829055bc8483cd532b3057c8c57a8eca8b855b4c55adc5b9942f69fcf5a615727838579a63913457b2c4f946eb0eb27aad6f65898a341c09e338ab39ccc289956f134d53af9)
(k 8 5 12 0xaf5bc8489be49a95622e4d60eab6382aa6383aadf27120a2dc7b8991b1ceaf15e2dcaf979ce8b8b9214bc5786d5182a9ee6b0763a646991563883a8c44da64548dcd5471714625e53b4ca38ba6af95b8cb22a3de0ec7113134aa971962e8f79a8e732a8d66051a666a8ac1c8a9f24549abecf9032bed3e5397c5c5182abe6c24cc4d5e8d0ab8a8cb23e658288eaac90a0aaf19e34d561a482c4d6e8b8b8b720eaf0d35594934ca4a0e2f1516e8392116f07a688f17f074ccd42dcca44c89abc4d4b775b2d33054f9f29d)))
(br 70
(k 6 5 7 0x34c5b87eabe0f351a6518a3678fd1d55ef90d587828e6b0757b1c7ba1e32caf8986d21e990c2fd9a90f44c51cb47ec6daab3)
(k 8 5 13 0x27e42af0f359c144166a26a9f08d94c5d4facccafd15e2bd8e22df20a33186598cd644c83a267757be5fa750d35190f44d5e1470744c28e0e8998d5626b0712d83835be506ab639130459a9a632d137cabc1fa9ac6c8d9d67cc4cc63ae0ab74f8798f35bc7c9a90528d6f1b11b7e84fc6cf99a8b716e6d14b9d91b7ecd49a8fd4d63ef941c1c7e8b73f66f0f242878af7c8f96989f25a4f3e44f91b51c856f1359a147e8eb0be5bc1e6a25a87aad8e44c8991375adc6585f6387e9f48fa9e1e89aadf2d51e644dc244c9b11b558af4d8ff226fb5bc750a25caf23a3f4fb146af2f91d5ba1419546d54f8591a62370f9aabc2bcd339c3f55e73c3cfa16eff0a389c3e3a850857e88551b556626c1f5564d83e93b6aace56102fd4dc6ca9df70f0da2acbe70c1d8e99)))))))
(br 106
(br 80
(br 89
(br 81
(k 8 5 12 0xfe1fdfa8dc7c32a3f1336c8c8811029d7eb9c1fe5a1fc3fa349921c9198e36ff11610a9b7990f116ff296f395831bfc0c6858cc4c23e89d5c8bd2e02f34083e87f42c648bbf48bcac7e89ac7c4dbfeae25a8bbf696f33dafc2ae8152e4646c4da371f7984dbcc9890132e333b0813fc8c40892a6d7e1fc3fa6e47332ae2251a4d89e9027f91c6dfe2243fcec0826918c469767a4a5014486324a90976331b10e175f2448a78c846636631160fb358dca51b2b87b3c0ff338b8851a425487328d2e50d24a63e92a761e2620d349496967f14392c3dd61ff2d19c4a57e3741950f1f05fd8e3f313394b2770f4e9ec13d94d761eeb898399065b26a47e7b0f4048f913808909a4a78a72b2619ed8e1f290ff32a2626aff98820dfe2dc849294e4edff3534c644c519229311ff199aa2636b7)
(br 87
(k 8 5 13 0x11b2322324abf63ef30fe1fc3fcd64679c1c4c9291314a54b7c8ca8d3f67a83885204205b65710a2164648e7ea713f1f2408f74b9191b4c53e246856d9fc1e66f4285d1b68527502292f30f653d5d1a5954d0f342cf49fb6cff478cc4c11631c6e1e43c9890f41c92653f89b3cc27b35117198dc3e42cf14d90896a7efd07ba59fe2e10a1fcf67ec5c4fe322627f1ec997ec4c8f87b3fc3db647caba971923e9b0811ecb707132264f6fd10a47c4dc1c4d85ba5c6502232853d9fde6bf)
(br 75
(k 8 5 12 0x4044ac1c8084a8d287838871f25150f079a9fc51c42cfc8e41c88c7c8f9079f975261f3073cc853f8f324c7290a7f9e84ec06423cdb71927e5247ccc44a67e216333d8f89493b43a333d8384aca488cecdb8dbf495a3627e80986663f67a3f5e61f26118c2392b49c6442cf61e29b1b27e26d192ebcc8d84fe76938cc3e422564adfa930e27e8fd27495a327199c6db6c309338a560ff0714995bf5e618d2b094c64ff1fa8aa1d162753626b3d4449ac9657079984a602319070e2938ccec038a766a9330eae4ee0f2b126256710939593afd1fb6e1ebf)
(br 78
(br 135
(k 7 5 10 0x12924a94c1c3d9fc8ea86494fe46e3321129469fa57c33a4d6503da4ccf3b8c88e8d22e9c6421c449ca5b6c31190f6931cc235ba4dc90c4e3241ac87f20e950fe4648cc86764653794c4c3fa2e94b6cd22ad13495198eadc23a8b388449dd6e25224a90d0d9ec3348cf0c316545b3e32714088e9c47d20e8b49867a04febf)
(k 8 5 12 0x49afc34a345f8279ecbf899fc204474b2c3898935fbf465a521fe4650331474b217f130cb8c8feff34c8419f2b24a8a88b9c52595afe0e484838a49c586bf7f81bd563f4ff27b0ca4a521478ac1e3230dfabf898bf3fc49841659074dd6f132524752944a2edb3fccc898b74a8958389512b07aa92109526cb626e433b3ce022048e85d98da41fe624c5357eb6d122243f8db44adc9b262fd16e0fecf2deb289c1e523f4928b751c5bcec45a4acf27bfc09eab0be5b9573b9f83796495a043f93140c85ff138cc6c3f889c6502235ce17c4a9fc3fc1d260db486631b22f1312a46626f90fe4ac1d6eeb))
(k 6 5 10 0xe71fd961fc3fc452acf071a4afc0653fa1ebe131438fb195fc4c24c9b5fbfc1133b2557f0f11932c296321fd968720e65a559f1b)))))
(br 97
(br 81
(k 8 5 11 0x1f47919e87c647e87b939337f84962a47878850d29b7bafc44496c665e4bdee0bf2f09194935448439e49a88a896ec3d6edb06313abf1471cd7f250939288526d1f199389b04eafe4f157b84cd3725247197f87d88555c9c5b8811fa8ba59ee27423cc74505bd4d274b93afc45a665b8f74ccc6ff898224a793cf49485bca6a6485023f517131ba4ec6ea2e6a18c9344c40a9dfb2b2ae274679f67622c4e91733898fb031d5e6b2b53c661ef9)
(k 8 5 12 0x3f44c4b3192867f9ee4a47ea3a598a847bfc92c3d9ebf11321e1e7b8730e67121c9b5f843c3c7e90722667133dc8387d898ff08f50ce3139090710e3ea4f137e8408ba49cee1ebf45be48d8fd8989b8ae5322444afe1edb1fa4949b7b8cf0f9496568cc3c80a3267893495fe11719879e492936f7909191fa1e6330f0f97e93f1f211d270f8c985b64f5193dc3f6324be4e7bb6d4e1cc3dbdc24e32466570f0858388aa333f113277d92f3fcf30927ec1e569f24a9a935879479391124a8cbec494b7070c69388b08b38b3e330f9d90712583c9c499351022759f193884ea2c4fd9e639bc3e56f90fd8c8fd93897bec1c4f72b1fa27e4d64afb05d3d9032b38a4c23e573387b6d7e97))
(br 95
(br 109
(k 8 5 12 0x50c2162e4bdf68922e465122566207f40957137cc9c4766a2248cbe5030f08b8813fcce0222cb48b749e520d2b7989fe263f493ca42de53018787f262fd1262ad161d4ff2743df29d1133f84cc4dfa23e731324c48648490d1e32265fa3fc4df21132b9dc4c4c22151e45d4326220430cc6cb13062653f98d4a287172a70f06104b7e8ff3f2d34b809218fbcc9f93147e4e28e851114295dfa16c8bdeca3840d350a733fc4cf6af0fd3c879a884f1125b4e953127270e697cce323f439d4c1fe4a119accfce24fd0f338887e890bf535abcbc25efb2927dcae6719798938fe7307ea6b2f3188739ccc7e852c841f8f6e58c87e8fc929fa3f4ca466572f07f7d9ec862241c6767d1ca264f66107e9d9aa4e1e97)
(br 121
(k 6 5 9 0x495353f9214dabc3f8a5abcf6a30fe5789711751851a650a63146274b27f9a83da8c52abc4fcf6977ea547ea324b5351358acfdf64844c92b7ecfcf69f)
(br 125
(k 8 5 13 0x87be4256626310e1ee491bc43df32f119999198789f29898a54930731a4c20442cc4c68921e41d157b9fc7b90f3f4e62ac809647ba66814d90743c1fe628a87b9a439c64bee50fe0e33587be5261121fd0f470e5998cf21cfe7ecc445d9e1767e21e268145a744f89f21ce62669f7e8f72a64ce6acf3187fb95364744ce931916d87a4ef91538c8a613b87c64e23fb944493b1fcfa22b311121c5f25d09f389f4c227f1907d878fef94ecd52697087a267b07f3d9254923a80824cfb15a49e48790a3f9154da249d84bcec5bd1e2a44e6319729194bc87d8449e2a2561f351fe9b1fc1752a2ac24d3a27513293b90f065448fe4c6d7271123ccbcc6b77c812a612164e6307cc9c224d30f3badc13cf61122e8d34b12a25a77939ed6f471368795c40a4e4c49398c449a56e1e48b12a52d12453d9fe2ea3)
(k 8 5 12 0x8503ecce8f191294a895ca5161f44388b7ecc5f21f29343c7ca4e1c5290e66614cfda3a2cbe3dce52663e5fa8b44a74486a6132f98f822dcb478c88b12b170958fbe5faaf0997e8771567ea6449cfd4c9ec3dd26558932062a1f4a3bf47ea4c7392a7f3da2e4249cff2664c87fa7502891fa0fe1fd034da589529a7f939ee2e1268b21e7b263197285b89d2dc7f98a5454e62959538f98c1fe96939277ba2c938b79489498eba29622dfa255273f9ecb7a394513b2707b1fd2a51c7f45d2e636b23e3f4f652c186622564f1f558952ad6e671260cb173f88b9ed278fa05f2a3))))
(br 91
(br 81
(br 109
(k 7 5 11 0x4c41d5433fc4412a79276662672f8894f0853fc9ca68e598cbe32fb04194f2f53e6280c6c7d9191213a8cb292361fdf7313d88529dd61018d8732031b27cbc5169a46e627f44c5c989ce7cc7c3c91922846cff2575847642750ba9512a12a63ac899914a618c4a8bb293b9e5ba0dd9a8e59ec7d197c8dd1149791f6ebe41bb3580a74475ba2324541c6d130f)
(k 8 5 13 0x404791bb2923647cf61e5bb130798993d4961eeb1f61d69d3b8773c83c9ec8d921759dc7d9d74f94c5c2550612956cc753878950ee9d24e8fabc4292a795584c4851762eaf22f2f0cb0f129a3913928ab0ab3bc5e6295042d1467cc498cbe2e4c442aae4e28624c65aec4e1e637589d25a929e4899ba42a2443e528b97443c96c5cba9522e12a79af826cf3337f94345e1e1e48bcb65e637dbe43985b43e0233c328ef213c90f8c8464f234d94274d23cd3df6e5))
(br 87
(k 8 5 12 0x1070f277242831068db2c4a95b12a7f43e4205d92c849543df2a1bac659290f27755894a3eab8b8590ea910792c9fc3c8953f86580b2d3e4dc274ee4f6534708d256521219ec7c253314a9fcc6cb1313b8274e63f662772433d8faadf31308c88f8fe8508d3f94c6317a190f28f1b1250758fb761f533983c85337846a746113aabc74eeab11e122612431d3b98c4688d2433d0ee4a67b0f6e88d09a857c9cc1d67a429274fc1954573d1cae1f3370ea94c3e3e7b03c9f21943390d94cb31827652dd10a4ebe490994e646ce70c64f6370f3d9fe26db)
(k 8 5 12 0x4ccff0711b4191565bec8d8a587b6c6d9961fcfb938db878734f4328473aa43018d9e41968accd0f7d820c739ec3db6f91138793e44c89a432924a7903fc4ca7aae52958b92913d94c3db60ef2925e87877126790909dccf5d03d9fcf34789cf42c717a79132267b2261848d3b9ce8f2525e0e64f4c75f2ae7e0c72110b3f15303f98ccb4d90cb62f317cbac122938787f26287aae260d31925e8bcc48aa2f250939793133c4dd6484809358c9cc3ca5efb1f621e0e11599bec21ce70727b2dca08783aac83898be50755c4c1f30f7d90f262f9758f93fe0e934a8eb1124d8eb43ca7330433d927069449ecff131fa2251b8093f3e448a3a9892f0598ecfc9e89098a2636758eb8e9de264848ecfc999353b8594d513012671f1ba1de3725879cdb69d)))
(k 8 5 14 0x4a8ff2307f4abcc33e224f4ab7e8455eecf20212e0ae5b3dbf48cc564e0ff472643ca043f9fa4c94c1a5152625da3c6626f345841c6c8c9530ff277ebcc55e7a1e5fa0bb318cc4d3f2103fcf519919193d825e933b07f9d8a4b3cd31544dee1eeab0697ba0c3f94993c8c7b8fe0f74713a7f8cc4e0ee52227ea325188fa6d1509f8ac66464d423e794dc45ee2ac8c87f22a0c3ca6b23838ab4dc3187d5583796c2b8fe634f8378fe9f4dca73d029cc4ea0ea1d43acc67b1f55bf418c4fe8e7b919310813a91a236db4708d48c827f4f9571989be48f92e2433114e971368c851e971991891cfe3f017987b09bbe51a51c98be5fb6109f9ee02247010de9b842a9c7f9fbe51a9381fd22174479d46f98be5fb3d24e908819893711e398fe42cfdf24c426643371377ec9cb788d3f68e4dd0b3f3dc6626db)))))
(br 76
(br 93
(br 140
(br 62
(k 8 5 12 0x19c4d9b49d0ce51b1c9f93f80b6c928654ad4628eff3f58e2748d8da6326d67211238986b13a79083ac91a8783b9448e0e28dfe20ecf25c3fe72bf599232461665efb41dca394ab27423a8c3fd07638c67918e728f22cdb6551b61546d6390759a5c1c4ff4b86324aff9ca46819da4c91a26154bf9d92126a276426b2fd661664849f1372831a9d211d70911afd26a0f4ca1029a9548ba7a5ce6a733dc3db6af2ea5fa42aa8cf2fc9e97f3f21e3fd7f2b21e21f430f84e89db0c9453c33cecd74da989d518fd9ec856627b2324646eab0915597a7b077293f13d90c8c998738dbf4a6c243683691b51d353d9093d40c3db6e7)
(br 56
(k 8 5 13 0x4391311ebf958c72cd4e242eb1cb133dc5c4ad8e2cc9d25747908c72432b7cbfc3f62e39626db067afd3a0aa33a1c4699e8b24219f217f89722e1f2b59cec998999069d5983d6d93327e1ff2b5facc919fadb36839bad3322e95afc0aa6f1d659c26a6db40852a4614f1b7e8a587b6c988694ea2c418a548e0248dfe274a6cfe1eb39093348c598ff0941dcae72260cfa5be4e5287212393525cda394f9166475284594b210a5aab9452be4f22cc599f644d3b23bfc4bd352a99e4d5f639d0f21e7dd5c486769a9f667dec8f2b5f8989852f07f238e73f1661ce563d8b304790a94c30f6da4c8984f7f84765e89ccd2172889a1c91836bfe5e0e543cfe26f931d4e135839b413536b3e0f4b08313c6d09e657fc8413e7e10f571614b4cb217fc4d66cb)
(br 50
(k 8 5 14 0x3e4378db22c497ec84639024bdf21ce8b19e499b47c896d35fe7990a6c4098e13d1a204528cf18eff1e5072118e7c8a53e5fe3959e874da8c3e4e62a8f91f67cc8c2058eff65843a8c9f851cb51b7e8a384b6c84b95cea712191a261fb2145834c85ca123319ec3f4aa811d67e91387a3db6af1071ff3d439b619e8736c43a2c7fa8c7a1547b07a238f65f12e4847fce726839d82c90f959ca9ea1c849caa32124fe1edb25a48dfe5854d4f61f2173823c1c9f8e74ee8618c4783c3c84b6d2648c8ba1f2104091b177e82aa6e2f9ee1edb57923266055a5cec46926cf43c1c4ad8e474da518c74b67a1351e9a642ff658e50bf3b13f9192309ba1e7e4de5b6113d8da5a6f7fb2c878cb196204f9ab955fe0f6476da4c459233d89e1cc919ec816dabe26b3)
(k 7 5 10 0xff4da949a8e72bcd6137232bd031710791996c7034a95062bd1edb11b3486b22643b9439cf639caf91b6c878da21c4fcaadb73836a1d960553db6d5eb3469351cf175642ce1f0908f4588d599a53a59))))
(br 128
(k 8 5 13 0x17ce78ecccfb13614b4fd0e8d598e726b2999c1c7d84e8b357cd5b631c5293a57a9a2bc1cd264f55f3f9ab6e524fc3f87fa59379da4c2ce76af90c3c1069b9c8593f4107397fa6c4e484db57883acca1b95971b17e19e59a349b136bf1388d2fd1e27f431bc46a764fe87611fa4fc90d868665166bf0a35fa0e23497c1ce626e294febf9cccdce07ba7d0c5facc484db2568659c6d5f171075995e395965751d0db57a76531b646cf44bdca2be2f07a18db25e4ee429312f45d1aaf7ec4c39cfa1cedb4681670f579ce7d286afa565221eaf2ca418cb539c429dce578af72837b9c3d891b183ea466eaf6da34ca0fe950af898e72bd2b1712fa8a7ae525e166932bd2b35839070af27694a72e7a5c5c9e8797f8848f2ff65b1c1e9650ca7fa8c9da4a79a59079eb9446ce79dc853723)
(br 74
(br 152
(k 8 5 11 0x65051a4ccaff1670722639e128d17e839fc4ae3a2bc579ce2626aaf15f4f8dbf44683fabccb0fee78488d10949cd5fe31c7f126579573525e39e2e32d8e3fc260e256b1c24758eb8b90745cff510f98391b4265743968831072d256838aabfc8b1567389a4c838b2e77e9844792344c91a27177f92b20f170c66dbf57e018c8e877facc7b8ff10f074dafe760c64adfa4d9947b97e3f8559cdfb1311e0e3237f9d63dd7e55c1d2644d076587312351839cae36ff12948e56286590fe9b8bc1dce6d)
(k 7 5 11 0xcb9abfc2355f0f26b6123a558e743c9dcd4e215172db44b62687d84739967d46cac368e708149c4d0f10f49cd4e2227473fafc7d8e732d1725a48dee90c6dfe9b0e2036a1e87afacc32ea27d4685854b2322e95cbc9692359ccc585ca4ac81afced36167690ab3e9b66b0708e9861e41eba49496c4c96c1c591f51a1cee50f31b0f3074d8831f430d84fe1ce41d5e46ccfbc9f5fb3d))
(k 8 5 13 0x9d99614a1cd66ff4d87f11b739961b49eb960e9bbc81eb6c44d26659b48ba26e5196598e70630744dcb3d10f9ac86c244c8395e3de7644c7b33d3b39e862ccaf20e3fb2ce72b93c8388d89881498ff2767620440d0dce0dab324c89a0ecb1438db9cae8713539e1edb2c8ff242e520e90be483933294b328717287137ccec598b2a5ef93de264d49a8f6bf26a4d567578784edf22fd669b2564ec6331e464393f4cc95acd7f3583a4c0da8d2fd6633d2f728bf485fe4ac8128b2187b9ce325))))
(br 95
(br 81
(k 8 5 12 0x15c8fbf426d2596ccc8b92519edd8c9fb0f083255fa263212cd3626c7ea6b2f28e1ba99cee6b1f8092f8492f1255994b425032b13a2132b47d67351773f4fb218c847e327e81fe72af80a94404fd3d9363f696b307b26d09b192d0ca4aa1667318bbcc8c919a693e24b0f13b92c66560be17e767d2324ac3df21ac2ba6c89085348fe4943ec64f34d0fe9d1124ecb62efb22e3e67a45c1f55ef9a69011434acc6424843b81e4eea57cb7499909276819586d7ca2439d3e24caf7c9f4998849f289988dd0da89093369f502638c8892664f643010b399a8f1909d7c88b1f2893287f91d90cb4af4acc5fa20222c7b8f7289ee62951fa2054db6898a54f7170893d87d49be4ff13)
(br 87
(k 8 5 12 0x4e9fa4d521297093f567170dd18c3e925939fa6506ecd4fa3754b9c9ed263f424c2ad4cf71959c3c465b64d84ec3f4f64dce5664d53f6dc063e26a3ed149a87d8cb1e0e0bd1f1fcb31faab1ba3f41fe97019c9ec256a69b8bbcc1dc3e8c48bbf5660f6933f5161ec7ea544ac5c2c921988aa24e32255faf9558fd2047e8ee5910a3fb7495119878fe4a8771023d9263f9f43fa56f6311312c92951e4212a771feca2cc2564e31a4c7fbd84ac9cf921e1969add4591db713)
(br 99
(k 8 5 12 0x2553b2144de023e8952265a41c41cff199d90141c4ec7fcae431949bcc8085b666634b5f60957dcb62e4661e43e3e4bd011fa23f2b8cc3d26db2768f88fa162e0e343272808a6857d91920e1c4da9322e203218ca15e6ab0851268ba184da33091ba17caa8523224e5a8b3d813f3da4e333b8782153622c858b89b9ea5445c960e4648ccec4965677089839250fd9bc6656932329da5c405177e883a56938ca15e6b3)
(k 7 5 11 0x931060854193cfedb1133b8879dc24b2127e27277b87edb492c3c428879c526fb1264ad0f24a559384852731243478c893225fb1345aac6d8cf1fadb3b83491973a7e879c487b7443dfe3b92624c90907b4ccc7fc3e324c5fb1345acc10e320fafd1269392b20666fb10110b190851fe32839d890c0493c94238aa3dc65270f6d823287abc3c92c1c8c9199992b24a959c495bf6aedb1b67ebcd6697))))
(br 99
(br 89
(k 8 5 11 0x3cc65880a14c2ff11995c3ca1a123f48c9fb218b9091fb177993b049916979dbcc798dd5559609fc9526f34bcadfe08d48632235bb3b87a1c4b5fa4188cceccb1ca04d8fcae128d032a43332ba6e4614b3290191abc4ac89968819dbfde61ba92a344648cb76772b87a8c47d318487b12b84d761e1253995c8f87b0cb7fa2c732bcc60e22e4fde7092b232d23398659bd16ff07b25292cad270f07b48d960ce0963f329b5270738845c92a7b232ae3f070dab9917486761b43993e46ff4d917156eb21e2964ed570798cadfa95)
(br 87
(k 8 5 13 0x84bdc87880c84f27d21e839074da542ac4be3e1f253a592b2383b2c28c51852cfc98a8e734314e29e32394fe0eaa34dc8c1f4621fc9ca6d310fb1991c240de52a9d3b8cbf62e2343d8ca731fa46a8c328dd239193ca4c8c88d91a3c7ea561edb1193c8287218fc65fa03ea9c7991c64136934acde122560eeb2324062e1dcf78381ec52cf77332c0426b2380c641e4fa4ac1ec61d719055a5a624665e08bb9995198b8b2a7b2713d3c9fc9eacf1991c0642f3)
(k 8 5 15 0x484a399606d449263b9c64e27dee4fc9380836a247724c38bde57090fa4fd2d0e21b662534449c4aacb6d83ea7d4624c1267193b6c9dc85d626b4f06d25aa3cd5b67103c93f2380c85e71912a36dba9dc5c1c64a1f42ba7e3229a7d9e89f13f257b92d27c9dcfc48d967b4ac1c146254e3010719ac964611a4a5fa8909338c66770f0771cc7ba147b955123e88c9ccf72c89b3f52a2129543c2553687bdc7b8f74d89aa8cfa1cc398eb33a6d2a2fb190f12991c0457df3191479290f949079887b1cc84baeb2951473b89993e2e4d5251276b87b6c488cb39891c253624a4ac8d0f9abdce20858b82a9f61edb2320fb197ebae431f)))
(br 101
(k 8 5 13 0x47e26ab36c90bac067c64e24f7f827bfe260aac6e0ecf72a2c10f1f80a0e46c9990108924cf50f074688391d389273f0d73520ee523610f0799cf446e1299b6c2ac863297098c6dfe2252311272a370109f7c9237fc4d1a19e8ec04a79238fc24448da3293146bfe32a31f28f8753e459a56622ccf38c88c89b1fd199193551459cfe3edb09b9789eb3e4e48c67cbe324649f8f80f747b1c8c9fc7db627a4f59f193cc8602374951dc3960229c4792a1f4a73d122599ddf21cb01a1a3490931202e52624c52380c84ee4c4e524690c067b271b648c3fcfdca12332cf44eeb34d908db39612234770ff3f7cc66264bc52e5f2312244e9a48d3626b3d3ebe4466262269132893cf49d3eb948c83599626b30c6758458e68d59a560eaf)
(k 7 5 10 0x41c4ac3c928958389ea24ff1130f9dc6c7f86a2570f92a74214e78090f09b80c8490c6cd62370f2029b0731941ad37988de858dbf52aaf2127fa1e425e627aff43e363fc27b1f94c3e564241cd5e84b9c8dbfd3647c3e921bcc6dfa1cb0120c3951a7d12d2388791c7a650fa84a424d61eaf39e32a3)))))
(br 82
(br 68
(br 99
(br 140
(k 7 5 11 0x23e76db0553747dccdb620f3b4b5e6bf1ca3cc525f6e55f8f90b62cafb9cb95b6852921f29788547cec87aadb68b1ba375f20459dc3d152acb3459154b4dd0f99d8f3222fba49bb75248fb08e125f28b12d405f687b950aa30f9319015187da66630f6936d93779875be422cb65f03ba0f4972c055612d2392d3fd2c59555406ce51cbe17e760e249d561ee51ba0ffa5cb6ca1fe879b671aabe58679)
(k 8 5 12 0x1e5290a3938b312f288d28b7ecb47991723f2322d5608b3f9256622c0d5567994c1c8f849916ab07f24ace0e28c51afdf71121e256ff093ca67623495cbe230f0a4c44d707618fb0a37dc4422cbf8885fd0c5fc9e5b0755b742a8b34a8a32fcc62cd0e4fd2d7994914979bfc5f8db26bec7da5e204afa5228cc39db95363cc3967e4eebac3a1bde2a24626d56f70fe2acbebf0e52ae46958384d8f33f8e542afcdb8bcc41ff1d43d261e43d93145c5e9228c4daac87b6e3f01))
(br 91
(k 8 5 14 0xeb35c4d1643c1dc739463241eba1dc22e667f3ae93135983bc3c989148991f166406671711f98c4cfe75d25b644c4b4c3190c336cfe4a61edd7ca7423f33276fd08b99bfe2620c9394b96a67132367dd749484c63f6d13e45bfe662ae4e52cff10a9f7d8ab75d243fe2625a453fdf64a4b38091b4b662958b8950f31901350b498bc04274fe4641fe97170feaba4f3b3b9154650afb25280a330f2668d95d15d439e44a5ba9d2324644aca5bb1b87c7db644488b7442cc421666948650d549968125072daac6424e7f3c90a5148ca5f331572788c4c41a1e0d329a5834ca442cc4f61e5565049d6dc7df2a3)
(br 95
(k 8 5 12 0x619f6e51079dacc45e923f6266e885226fd80b6c618dd6dc9c47ca1cedca44df2157136ebdc72840c9c559860d67719e7f59c6676166ab36e3f0f0498f8671338ccee26131899ecfb1fe4edf69b0c62973b12fab8b3127539dc3e2610f3c851429dc31a7df7197286ec3c8c90f4abec989317e8a3ced4913ba5cc52f8c911524526337193c4df23f44b4f67f10ab09fa3f55733156248ab445f32712d8c9192548199bcc7e8409ac6e1ecfe4661e1ec55a744ecec44d494f92b2d93bee2e47c89b7445df7490671e52a445ba9b11509596c4e62fd1ca7f9e63cc4b1ca4da48ff3e5ba2043f6234707c9e53e72a4c87915a3a66b389c6656a3)
(k 8 5 13 0x7f2741263e3f66225a498c8a5a1ee53cc394b6396eb1b80a8c3ddf23dc234fe96acc4588b47846c4d013fb6cd23746d8db45d2445845b7676f94287f1ee9b0fb43e32850f736cfe1657cc4e4e2772980a44136f6236f77f8f7055d95f3278989994993c4d0f808939fc2bf373cccc444979b624cf33baac3e328b7287dc9c4448e40823a2e931904d7b91b525fe09fa5a36261263bd0e022743b93e27701a79572765efb2220933cd4d2b9d94b94c3e32e51278a90149e320bf3b7b9294ad01081202e59dc661edb24e0c694c3c49e53136e85264f133fc99889cee530f8cbe546c3))))
(br 60
(br 74
(br 91
(k 8 5 13 0x10129e9120e242eb488839baeb36d5e16c7707b9084461e7ba1a66dd2429b0ee3eee64dcfb0ca3d8ef4f6e8128fd37395d98c0b6ff4e516579250ae4522e4a521879dc485fe9b1332dc1c8087dc44af1f66508b9fdf687a4277a78cf266ff4dce576832226d83fc7f9dcd64b5113fc5e9236c6da430f0773587d9ad37172ee3755f1b8094926c178d636cae292222362f2d928dd404e5125808406737387b6e3ea324206f889fcdb1fe5fc86921219dd26f62bc476032124af915e41cd65dd249281dcc6af6d85dd262e4047f97f4990d948e1b6af06390890ca54b0ff498ba8d3f13)
(k 8 5 13 0x932022361edb0459fe0224e9383bcc918f31e7072d8573b8eb4050f21f2b1ee4048fd26470749835c5c2b88fa4e470728e3583f4991141e5b254682da4d36ab0fe0ff0f6d880bf5e62ac4a4e2931263f9497ebcd8e3dc7ebcc49880a4dfa2867998cfedb57880bf497a2e4d9497e8fefb101498631f34949cfe3e5017ec4d46bf0713fe4a39c8b8e2778093318e499c60e1fc49c1c83a4b2b09383887aad1792b1caeb748b8938392d9291121e89a2e45e235d6ed7d1a11743d8f2b0f649c1c770c6444453d90f1ec9098e3e61e77073cce221dd3389877678f987db5267111644e5a10f499c5ba44c44d175fbee92236879dc57d3e02404949c60e7fa187f12f838fc1c60e077444e30795a42cf049cae9280b9c0fc909f263928cf0c725a4bfc4adce2427590c80a8d9e4cc6719e7731c5d36bb))
(br 110
(br 95
(k 7 5 12 0x3ccbb12f21f17319070a2cece30f1dd2612e6306387ced862ca1fd02bb0934ecee464c6a389be441cf34b880bcc4845b18e3293c4d469f08cc3c88c1d2611987a4e66c70934657624d5e4651f1e626e671715e5bc4e02494276714bc9cb70fe30c8cccd2e2750e0f695c6526471274664210e417cce61edb)
(k 8 5 12 0x45c468cb0f126eb18e36c83a2e31a48db13b0f1b6a3d0e42bb0c62158e18cdb049b1e0e31a493b08b3bbcc4ba3224d8e45c3e420fe77083cfd0f498499c6763f11621546637cb0c27e3224cfe0936d90f90c652e404f91b620e8b202db3fd0c8789ca2e2e4fc97c5c90921204ee485270f6d9332cb130ff1743c9fa5245c8b237cc65760a37d9dc08ccee1e4551b6c485179ca2c899139492157a7d6e831b624e77908ff41df22227f0d70712b8ca3aff6387719e7fa8d6e0c3918f70699192327c1e5ec725e7b92310e4f1fe0ef9081678c728699d247cce65e90c5d769b))
(br 128
(br 50
(k 7 5 9 0xa3146b72264d824e334b1fe9b5da2c27d464d87f16e40a7caf5f87f10c3b9ce9b0470f67fa587739d368b5dc5c7da1e3cd5e1367f2e287a8c8986d87a4d8608b27c9b51c856e15f212dc8b849a0e334b0938c96e435db6c246634e4da21ebf90a3e3f45fc5c4992f5fbcd5ec7)
(k 8 5 12 0x26db6e504db94db4b889a1ee522687b6d26c325213e66126576d8c3252db87827f197db94267197d8552161edb4bafc94929499191558c93b949dc6a1cf3f1262dcef0f12f43cef23232bf6daec42a66215e61293db6cf34995123e90c9536c706d9ca3646473a6e421fe9b22644e76772269322e89d15ca15e3bd3c8dc648c90db63fc4b9269f2361471989a1e1de8ae508b3b87f1dc4588b27913a4c64860fea34db6d860db8b8af929232be1f4f0aba495e498fb15e4fb6cff9f87dd5c7d8f390d269a2ac559769724e471908b619235d849aec92bce970712141e4a45d231868ba49218fa6d8e7d))
(br 140
(br 50
(k 7 5 9 0x2bb6c7d94b1b71f1fa7c41a6c89abc0ee7f24db6102db13ea58c64dbe546c30af239b60b745c5c21caa49b6cb2c8d0639c839ce81117210ff90a46f94daec4ee4a3f45d9870f9b8ff26e1c676f91177d92f83890a4c717faed36c7)
(br 62
(k 8 5 12 0x1464ed26fb0974989351849a8e26f91e649889be55edb4e47d8f36d89344c214c688bed469f12e5183f87f51bedb607fa4bcc428c6ff14d87b6c4990f0fe899ff4951a2e421b6558850fe7716a5c3b8c63fe4618d3ea37c824eaf4913f5512e276973f84fa5f1311ba397d46fb041a4e2a4ceab0f72b0c3fe422772b3fe7217c9fa4c919174ed234dc1dca28d1b2bdb6bb1d61363fa189b2ee662ec5db6d46146972bde6242a18ec4b9074d9253bced8626f4d2da9bbac3cce5a489fb0c9fafe76fb17661c3c928bb256c31365d9b692ff9c8eb47c6195c6d9e6af4f8ff1764dc943694b838bb7fd364617ef309bcec8f0f0d611c31c8d7661bfd26c7)
(k 7 5 11 0x13ebf0ff4fb0c496426d9334d893186e527e24e6610b3b8789379b6c6d86349df67986d9e693b18db126fb99a7d7e9710621c20e5561f3b43a0cee0f987a0e7749831a1c7ca4cde24c90921495f29b91aec9987b798ff36cf3498db0d649bcd3e24c7fa0ec30bb728f91273392c8d36c7)))
(k 8 5 11 0x1478bd247bb6c44d3e36d5e126fb0fba4b6cfe18c9f12edb4dafc6d8a31b65b1f84db6cb696d7ba2683be6764ccf9888ff12e49d463ce429f2c63fd462fc83a6c9f4ebe44f97e4d84389b6e92c32e23dcf911a4983826ccf0709b3e60e939d883891c1e82ab8f90721e3e60f45578af13e57ca8a6ca0c9e5e3cc3cd3e6ba5c1e92c70f73ad8e2dc7bb1e220bf63c1c63c446dadf3230ceb1f65fa5c4bb6c7fa2224caf95f91aec8b9574b1334d8f349afe0ec7a48933dc4d9b69709996d3ab712624c0f6f73fc452ec31b62469b7b83fbdc99c1d861374336d7ec7077a796e21c9792f899ee935f8ff2669720ec320e97c8cb68bf838afc8e22f74daedf271)))))
(br 72
(k 8 5 12 0x63c7c4ad110f7a787ba571153d0d7610e4bc3bc4e22bb29eeb5b8a1bdd0716e3b9ee24d3b1361be41cb132462ddcadb3b811644ecafd5d8a32722ab6d6f212ca3cd8e534aab96527134c045d8c7389139385d99487987279c8ab22210236cd34f07188c1c88a9e86bb24236c63a3ce22267121ea793b0df2dd1073f846e7696ca4222877ba5af92229492d7c9fc1b7298d8ff89a02fd5d883abc7da9f3909090cee3791b418771bc8394896bec89a032115fa7ca48e22e4edfe21edb2ba0c3ad9e5d88dc051f6d9313ae42779c9a47da2622c83cb68e3ec52df70715f1398be56e95)
(br 140
(br 93
(k 8 5 13 0x4cd7e0f5bb112bc36dba19cdd419214d84d9c44eb757e578dd242496971710f0743cef3b10775873bfe562433b8d88d863979bd5e0fe4d8f62a276771067120e46d07aa9f5ca0eb10f3b3bb743b8de1373b45c9e714e89b1664d906a30fe41b6c2761e7fafc45cfb5fc448b8fb95843e56bf8894b3ad071ba28d1b6d8713e50f0f9d9dc2fcdb3eabc374f10e0aa6f418e714c4ce2e554d8c70c751a34444da630b6348a609f1709f4309e5336a6cfa4dc28d366d0772bdb65532ce47280fb174ee9749898dd3e5b60fac7375461f32b0fac74b844cee71090b9ce26f1013bb753a11b7f9f321236405ca4444b8fee7368774ea8d3723)
(br 95
(k 7 5 11 0xc322e33d67331664db746191f0cf3b8cf3fced670f0cf8790f95a661fc72a6df61fc3f897cccc6fb6d8fb1f6a4b6de69713b728fb1f643e3f331497d9392770f276fb9998db60d73b0c2ff5987b1c46779b1c3ee5e999391772dd567620d13226e509f7d877898f339c834da74fa0fb7506b428f33ba75baa310a6d84747c479fde63cc4bb6cfaaf)
(k 8 5 12 0x871fe47c16d5e33c8e9216e5643c95c540ce3936a0cca23e5b6ea8c3cd161dc6e8ef4b4386e93b45bfc11dbb0f5182ccd6eb14751bcc154722ca3d0ff230aa25ef37ea9cca25ef322a3098c6b13f1e9fb433eb6d5ec7045c3dca4446ea158e37445a564ad8e215ff4919e08e8b4e61f3b1164e92b7f82754fa6cee1e6b9087d0b28d6dd42a76260634289f9c4634bbec4b8573750a1f43fa5c1ad1e23df6c731cedb621e6507a6ec4445a141f2ff6e8db444ca9b0c223de66786333e227d25631de60dd3f8c28f338db8d913729dd46c3)))
(br 124
(k 7 5 11 0x1465791628cb34683de76c308b9a57e9d4d87bafc13a7ba6d7e9716617e6d318db2cd0ec70339bf1a1219da7491bdd362744fe2e1b50f111214e945555657bcee86bb38c9428cfb226db3f8c209795a62fd11a57d2c3f9fa615da5428c2766351c4c87b6d7e2268792121ea32bced8607fafc5cb485fc4e621375d9092522e9b3bcec8782fe0f3b3185fa67494862e1f74f43c4576dd)
(k 8 5 13 0x254255fe48602a31d6798f33b8f383880a8c46a5566c707fa6cdb4b8fb41c90bcd8e1b6809f546c31117da0e1bc8d256261b71313b171fe203212544aa8e2e9b2264ac1eca1f48abec63c1c36d662754637875d44fd41c5e9e107639252233f456be8d063cfdf695a0f430558386ec84951f87f96c9d51a6e46bb1e645d3645e4e09d3facc6d8db93c4c578dd3f92751c5e4a49cff908af31c63ccc2558e4daecfb88afc2fca343d6626c28d36bb0fb4dafe2e176ff0ff3f662614a8bb30c25d8e4851b5d986771e64849dc6c4a8fe46c5d7621f3b61d3c3f9860fe13ca613c7f16d47175d88fc5d8e9b079a3c479ee2e13af31764ccfe63c5d3645cc393afe0228c2ecc60c6bb4184451abb958879f67f5fa549339))))))
(br 68
(br 91
(br 109
(k 8 5 14 0x3f44be671326639d4621e270901e59733899331a62a7c885253131399aa531f8785586f3fd0455b2c4e4e612b2721c8dca49cc5cfe4a61e4a5471f84b749d91d8982bb2948c4c42c5c1bc2fcd257dcf298991d39e3e214918b9fe661671f25e8fc5d462ac42a5f090ff290ab9cc5e3611384d343b894cd4d21dd233b13b4bc5769b1329a37d6c1e6661ec7751d3e52e7133051d06bb3b9c8dd28e524ce6b1f87c041fd7e0bf84ccc3d8913981ae4f5f3fc4e3e3ad170759bd1f93c4c899462ad17758ab28e3f091561fd3b8fc6cee0b246d0f131338faad9731)
(k 8 5 13 0x1966191b3ac8db9d4729073429015184a84c52b3b2b6a1a97493b9494c50aa37d897a2c4fa5e851cc3ee62524a78ca8dd63743f491379dc850fd2668545aac1ecee6e8bccc52a2541ed2a85055459293d9de92eb12a25a98a550a25b1925e55bac3c957273ba8e27170a3428dd0dd0d3491e54677095459566193151a15f60a34be2f3112f98c65d61fa4c516ab06918a8c2ae7e1be5eeb0ab989196ea14988dd25a1e13f4b43cf621e770eea355c7e26f922e1be3647c0ff1b83cc69623680a3546267070690d26b9dc3d7e29acb4b4157558ecec7f9334fe77173e432d1f47465a9b199fc044a841d16bf9d91f3ac3b89e8b5589d9ff333ae2e1471f7ccc44c4ee1fcd2262fd5585fb0c5f89bb2d1a7f9986b266ff09da526b1edce8d06945afd462ac1a6be6f75d2626b3))
(br 89
(k 8 5 13 0x13f6709fa4c1cff2ce7fd0c7989f1ee0e7f9fc46c8dd2e62fd2561a60e2667f12346e0f4b98b3c11b1f738fd2368d7f92b08d0b73579cc446cb646933418ff65c659ea313f80a3e4ade661b6c4ec41e7647dfaf3038b0e0e8b9f81fd02f35191939c3fc5c41d8630cff9690773a2c8b9fe12f1983cee66bf2321dc6d8ee7f143799ec988fd19a7cb6559314a4332621987b28e776d4684fd338ca2c8084ccb6cb252176db31a187cccc535ff3f8c9fd8641c3fb0c0691079d97632c30ba1746f83aad17330ee39c7f40a8d7f132364192b1559988d214ff3b6183f8cf4590735cec38a2633cee8fa0444e863baad7e36cab06d867458bf3f88eda3db0e030f)
(k 8 5 12 0x439ee4652b89b2c7b90af90cb3e6262364396dee9f11380833a8c4f96c6642b6c10afb519ee28c51a16560f713f1398936cb7290722628dba857caac3f5b64acdb214de04abf50afb24e51dfa0e25d99c4c99933899ce226fd08e1bd9f3342c1d1622c79a4e6d20e4d5e641e265b7b872a151f27701879133e480a268b02ec4e8e10afb2769493b98c4dca7c898d248992b4ac5c4c63ef97eaac2623ea2cf9899497d91f07da4bec26349a0898c7df3137ea7c7d87739e263cd131dce73f88bc7ce74da0546bf)))
(br 60
(br 91
(k 8 5 11 0x8ca4ae504be13497287332c65b0d3e11784b96aa136db27c2edcb078083edca45c3b9869b7ca44a88f636dd71d929c48489b3485dcfd261465dc4cee0f7133ec464bf07f659062721227174f821f3334a3c51e120da3fc4d96771133f8731fc3ba1e1ebf1f61cc80cce2e9b6db7441d9641d563ad3624b0712583b2c7cbec7da0e3e4d6eb4986eb6c4d9fe6ebed010773e50f75c9546184cb0a348c5c65aac4b448597296e894be44a6aeeba4dcc5584fbe546bf252558bb8bc1e2695)
(br 93
(k 8 5 13 0x1ce485ca1968f3692a7b125404db7384140433ce6953baac80a1e42484c3e5640461c95ca2fc6ea12f76d9251bb097ca4c36c45d1e544973ba0f25808348873b889c25257ca3dba8d0812669383890a062e07783a4d2117e389497d923525fe1f60ee51261267183be4738914690f17928cf4841872383be44088115f436790f176e84852e4960ee51baa8925468dd43c5e029b13609b34cedba0cf438a349901126fb127074d9f41267d20f09a487b24eaa717283b8772669b34b75f319)
(k 7 5 11 0xfd101465fa9f22692897a6c89c25ba47d1380b6c1ee7d728659c44cdf23f5967d4fb0c89849be4e20ee7d92a023e41fa6c3f496714a87313e24df32507d4549392a6dee126495b64a9c61e1f2951fa136818bbcc898f91f27d92a021fdbadb57893126770be9f1264f8ab0fe9327df32507f1fb13a499e9513e09f8cc4df205f4b53f131029b95b7546bf)))
(br 64
(br 95
(br 140
(k 7 5 10 0x9589389cfc0ce8b0ce61898cf27e22e2f1383ccc24e2633c9ac7e5630ccf0abcace355256aac4e770f07e3e8b31367d79abc145f61274d126f9898e74ccf920d361fef312b4ecee4ad650ef3ba6c4dbaa3099db56644c9319cfa2267707e936e89d9467d3753644c8788b59b3c3ed9e770cf4044187367c1e66e70531dd9e44d0f1f83bcec879f6cf226ffb2825a66cf39a4ce2bb)
(k 8 5 12 0xff22f010f7909f4a18dd458db579351174aa6d7731099a6c4cc998fecf92ace0e49c87898485334daec33e664d8feb319e3ea8e2e690cf8b8b34043ed9f174a87fcc447c8ba6d67012cce428c87051cad67170bb9991f17659c5d363ccdb3fcc52a1cebb22e45d36db22f13146898db26d5ef38088ba6c47e2f43136bb256a36ec2436e4e47e6a3ec908ff131767dcd6622d69b0fb8b8db1132ea4cfe95089c849a9dc4d92b9aa4d76719290f08b908ee243130cfa1cad2648536bb25689a8dbaf9))
(br 93
(br 140
(k 7 5 10 0x9b10f35136536276d22639d1622e0f61bcef17a4c4caa24c7d8e77f8cf1ceffbaa8d367d028e770f27e535271359851cec43c1c4ee9b137c883bac1ed664d8eb1d73f4849ac3cef3b8bb744ec75c5dce41d961231d753a4b9c7e88b7fb2c7f8e73ea624f9088b0f643e7643d667729a2cdfecb1baa6a4e2671)
(k 8 5 12 0x25436c83c5cb3010ce41c3bace762cc3fe93078b8f741c3bc5c49c241667719e932cbe5ba8d0fd484cf09583a4c9a9663f50745e02779884992b2b12b073e9130f61ef354bcec928b38ab3c2cd1a1dcdf17349251ba1f64ba5692691fa50cfd1267e9d4ee2af35072ced264ba560e2473b8bcc5f233c3a99f0708ba560ee71077399ecb2626ebac73c3e127112e25d660b6b39187face2a10e1bcee4f0baaf8b8f71f49285b59c1c14cfd24aeba592390a67172c845d9e5305d4ba5492a0215e95167018b9667219ea324680b941269591849a927fa5443b75972b1074bdd6405ce40480a555f17848cf1ef492661a6433b1260b6930872d89199c960e2bc13d0e5b8ba541c5238393b8bb75f29b))
(k 8 5 11 0x44d070ff0920e44dfa41e4a7d1b679a1220e9f136db2cc041e6834fc647f8ff519b627f1925628e325b8990112b0715e3f9641fdff391fa7f87f2be2651c66761fb131cf070957fce46da4689c24226717391b2632128dff192890112a89913254ff0926226f4d2be2719798a4c947c90f848f30b69b3ea8c3f6623f44ce4b07a48484de9b349f29567acc42487c646d8a37fd25ba203391bb0913f44dcb1965843e7f2521e6b36c0ba9597d163fc534833f3f829a7f8c9050a2771979c4d66c3)))
(k 8 5 11 0x8486b1dcb2202fd90a7c11a3d9de2625e89c260ee507d1ee02235390ea4dc25badb07d27d961f234b746e889c9501425ca23701375b6cb53b0c94889c05fa1eec34d89ab746ecec26dba9d9dc80b9e2e0de691369324689867cec9e7714e3b93b2987b0be9327649a2c41d3621f35279dce2dd7c87c884d4e8624ca746b743da465788d0d33b2987e91a593bc05b616c41dceab05b3d884b9d574309aca6363e62644d0780bf445df29b4aaec72a261d72120f137c92120e8b0b6db1b75922643c694d5b7090b611e8744e0e598081d7174d96c94a121fe0ecb03a96d362531b3e4eea311683c4d2ab7)))))))
(br 108
(br 82
(br 99
(br 74
(k 8 5 10 0x559472309b55b4c55c442251a47da6224449ec28d13317e91726c51902fd22f315dbfc26c4da664a3f4499fa995d87b0893d9170de55d4e4afd59c3c09b49622999184cc5da62ac5593f2513346a4b110f62042ecb6fda489f92c5d46fb1460fe7b11a2f83ca347b7fa8c879fe1ff639ca660ae3da347f91a4d7626487a2e23e40c96467b10f45c3fc8cf65b1328787b1335f8b83db86466f59c1c1e4ce45d231c3213d87f2256624efd081448fd23557177d89358c70ace0e2564f844cee5efd0891ed327fc5c458a1c8d261ec3d9fd67079887f53ca30e145a472f27c9182d8e1919be9e3f4810de48a4707599ee4af3)
(br 110
(k 7 5 11 0x10f22efb21e97a644acab12b29240a532f61c65fea324246576555290892291f5d11226f3b4a5372161845112438a1b0c9d90fa19ec8f4d861a3da72111e2668da7a8df71112951933494ff13b4a6228d0893cc9c26e662be8f9dc645188c9e44954631a484dccc234ce6b40cbd8608d1029b97a8d7707)
(br 68
(k 7 5 10 0xf31e6c301c24d90a15e63ed497ec547d851956fb79a5f171861869b234e12965fa4c1c12b4edfef39088715e1ec97b0dfe266c383a8c438c3909071e47dda5465fa484dbdcfd166f39b87e8fb5245c5f721799e44e5f62351179bdd4f19)
(k 8 5 14 0x29c7d92159bcc4387b902b392845bdc7b89722e73210ce111a1bcdee811f67e921799e54e7b0f37b879bee4261a3c0f67223d151177dc864aa3063798871eca35d89b8b69b146fd618b323c19d862ce0a0bb3d9865b51c1c4389f2bd46fb107618e11468aa0afd3dbce920379ee0a7c87b79acc4be4690aec7c88b9ecda48cfb5da1c25e8bb4e422bdf2a34c83fbcc79b4c2469bb0883bdc3da8cb669acc51897c1cf6bb308a3242f334c7da4251aec79867878a893b2dbf424cb69b83b0cf23ecc30f234cf629229ca6d261ec334e5efd099a77492461ee92bb97861c95ef07099b0d1713e57becf71f7219282bc9a8110e3d88f619472bd3efb04d3190e204f62732122a8161bfe92a3292115a689f0e64aa326ef740813e79a6bec22e56ff9089f28e7ba041fd157dc855e29ea341cf759bce327d))))
(br 93
(br 74
(br 61
(k 7 5 11 0x40a631720e888a196cac92892c5cca252266631312352e27170a5c5d02b38388d20e0ca46cf34b7fa8c205bb11959fc52ce783873c5c82c8e5e3761e4451744c1cf3f95c140c62ab76230f12d889114391159c1cff4334c1ff137c9131a63fa1f258b8a305b4c5fe16e1e430554090f0ee550a38b9fe4a44d1598d2e56fd)
(k 8 5 12 0x22234c438b9844ae768892b20421c962f390ff7c8ff958d31f68d90e2f4f20e1fe5620f1396845e0a4be276122efd27212653cbda6584498d324dce2f3fcac257517ec1c83815e6e7f95897c14978cf95c1c45a430fb0a6e4a242ff106438ffb0a571710e7e92395c4c7e92f2be59c8d2b4dc1e629920e1fd02246e708aa6e472f12da4a2a1fa7f89bfdf23ed131cf1b11b7388dcc5fe9b9084e5fb2f2ac9287f1232469895ec68d83b3c25b2383896c15219c9fa0fe91c4d1b98bfe561f47720467c94057b1b3e0e98a34a88ae242793287998861b08791ce1865a484f325a59fe2ea3))
(br 110
(k 6 5 8 0x7f2560f32ba1a330f12f40841d0df30712383a5e59a8c8c90e1e60e2264642d239e489d76420a341917070f24cc4590f653bc4df2b7)
(k 8 5 14 0xaed0c3495d9cbfc3846b1e56e1e47b0f66f4083da043f626b753c5c0818bc4c45e27073d8418cf40bf546b321e1845788e7b29e0de51a1e920f75110e51d25c2818b9131849091d33c709214d9bc4acded336a642060a8985b7094f699ec21cfe1ce30d259ea3599132cc3f62604769c4d21459211c313599ec20490a6d66a38c9f48c86f459661c2810e14762eb311792845bfc8ef920892b8473ace0a45c4090f59c9446563408811022bc9e5b7c857c5d6713226143899fe2e0ca12cdab3123232184ff3b45d663f5257cc4ec250c3fc4c4962623506811faf90fe48c1fa613fcec3fc5e26b3a5c1cf620e08e7f3864a7922628689d4487b84f28120e01ec9f5336c960ab320e2ce26f90fb8b8ff8d90f21f2b1174ae267db4c4be1e9b92c853245d2522e83907929e44c52110725b08798392524b213bc4d6ea1)))
(br 97
(br 124
(k 7 5 12 0x1473944c7b8b789c1c4a6260b789a160e24e5988b0ce472ce63137ea844dd0f2522428945c4d6e26f3b2864fda64ed46fb1270d399a4e894796528650d6e8911f3b11eab9fc4e224a47f9295b89d0ea94a7e4ea383b7409f93a8c69947117d8fd13a8f8383eb4c93885045d7ec2a308b1dd46793e9fc2764e50a3c9d96e2dc4ea3c2088b32a0ea1b28d391cfe261dc53edb1109f4dc1c93a85ef25)
(br 89
(k 7 5 10 0x11b28645a4a49492a331b4286ec65255bc3c8d90f7e82530f45d260e0fe4f484458cf20e8b1492469f0f27a864b051120b713b7ed949f3f4592920e8ea14204f63e92509345d2542fd0918c91b44859632dd06b9da2516b78787b59488a247e87b59482a267f1b1121027b1f5fa252dd1499da256f0f3fc4c988329fd0729681102858c842cc42864a9b21e79c6642f7)
(k 8 5 13 0xb7136851a41e4ee222f369888a5ef30fef723647c3d367d2623dc47c3e4a1fef369a845b99e34e6e34d439f88f27213d1e9b26e4ed1344ade1edd27e25af31074d083a68839cdb451867429347b94d4b636a12564bca6c6c41a2a8d8a3c6d4b3f94d7bbceee7d7f8a6bdc30a3c22629a671e6777144ade1f192323ec8ba582fa85020693ec960a0fd509a70547817df67fd244a4c640c9469822d26328902d3188d4083abfd071171144b75464656d24e34d274d8a6c9e2226dee5243fcfd4109fbcda7117d84785f5188acbc4194e28d034d79bfc4bc4ba069a34d3f8abee327d1ee4c47f8fb198d813dfe8b4796ea1256146d37db76429f)))
(br 91
(k 8 5 13 0x8928c8cbac7091b2363ae1f19448534750f6ec84449468382770f43d2c509b49ba0a14325272dd87c8636b313f2289fa96fd5389ca0e422268b226915988fac3210f29f2264fbfc41a2e116830f65988f06990a2292d85166589be5ba1ff190f32111746626b305969f317f93109f3c83fa1ec2eb8b87b12536818d0e7b32d8626f9509051395349dc6506ff131898ff908dd3d94d0457fa8c7fc86a64c65f1720a7f9ba758791116ec7c9f8dd484f675c6446e43318ba7c45c9da834989a0ab314398893a929faac673ac4c4feb315626625f17bdd854b29890c45ba8b89be512d3)
(k 7 5 11 0x20ef7414106f745d0c4adef19112578a0c1636fd21e0e724a6f4ac1c73c3e5601b52a8b92c1dc2116954c5fa9921e7e89fa481b4e750c960a20a4948eb761e9b90850a1f2b1bb431433688ea8491b76429b7ba1455e3e4946920e29707a0b842da0a90a6c24b4b1253ed260e7bc664612b2520b218d92346d0507f4a9492469592c1c91a4a82bde56a3)))))
(br 80
(br 89
(br 131
(br 74
(k 7 5 10 0x1ec3da2c54d169307b9887d49aec46eaa8a96545662cf0f65d92b4c59e3e4388f9989ec3d87d38a4e86409fc458bf2ee6215ecb4f89f2ed021467b1ce8baec948e75dcc532fd13e27c9e3d87f1ec9f958319253f816cfe7194a7c7b9f83fcec49d4c4fe2e7b1161bc3d9fd264fcad7e1463f93246eca5707f958638da7c09d2ed2cf795852e7b05263178d9ed9ee1)
(br 66
(k 6 5 9 0x2dc67a043f47eccd867d10652d96073a899e460fd61d244fb2e573d1177c84da6430dfaf93e8f948c9432d231907ea64daa4889a7467a968b0cfa1bddf331)
(k 8 5 13 0x49933550c37e8fd4a6aacb1961c2990c312e9f7eb2c7e87eb0e273f9e83f50e48d3e4f057459ce52cf739d260937ec3d8632c974fcac70865cac96c4dfa11671aa9ee93051962be9220cbf292cb948499764659f4944dce4ccf30e189cac409360e49b45d25871513e414720d5c25144fa332907ae12287bb3c631fc1bd8625c3dbdd3e25d0512e45d245ae11c245c9b5da64da19c5f87390c8767a8c39cc6af0e18989b9987b266672be7627c67bdcbd9c2bf19ea39589f3f4e10f765c7c65916f39fd550233cf7186126cb32bf5f325094d76261ed9650c0e4fd3ed252d8282b8f795a6c3dd367b08a899ee414bf3789b2fd02c32325fa4c06d5b914f60b76797526911657c8b72e84cdf2b722cc64a9d)))
(br 135
(k 8 5 14 0x1ec919ce9b05dc8e6b1d24a26c12335c0d4c4dc7cacc844d43948c94f610f258e8812321959e8709a8e50e9b1ee6788ecd4de1138ccce766361857a6c48442a1d371d1354aa3abb4cc6c45cfa254414ba0fa7b4aa2d264740fa7b95c5d7e19c92c4c49c1444e3a2fc52677138a85fca64a0e60a7d07ca933b2fc4ee924d4f99ea1e664148753a1586fd0c33ac0c6bf99a27511339d81fe7f1d75890c74c38999c4d5058f81c9ed1d92843cccaca0b3514f2161c6d0a214828ca7b24a5f91d49626452da4745fcd63222691929753ab7)
(br 123
(k 7 5 10 0x24b1d3fa4c8faac55afc0632fa16321611de4ae17997ec304dc84a18c09c66a1c29506daca167b1b678cf08167c6d9615318d56cb8f84fc6c1564fc6e6a09bb18ab27e571b948556c24fc6d8691091a56cf51b864b05)
(br 130
(k 7 5 12 0x4fb3c75c5c2fdfa7587b3ac116fd61cfde72b031a7c49536cf10e57cfde71f10a2dde647dfa2ecee0ab96d4c7b30d124949bbf57e1767b07f498ee5fc962e25b5f2972502fcf6bb8bbf65612e5db8424b173d852525a1a2d86fd12ef32de7f130b717667974394a52254c7727f2b708256c3251869294394cac1b48335aa8eb2eccf19e618eb1fd3e384fd9f9f44f84da6a4fd659e137592b31361a167b1b)
(k 8 5 14 0xb7196eb05fa65a60a342c956f1708b0faa35f80fb175fa65a61fc55b4d961d61966369a148e8772fe4a9d5bc4c3d93220c7b6989504caee56bf8b91f27ec3798ab1569bcc49284bb0c79a74ca262f911940cfd0b1d025576932dcfe578449f2cb8f8558b724a4b8fe933288142840a245b9fc933db2c4282da2c8c90e97328652927d2328527b0e7f3b099afe321f2654641fd26bb286385431f345b18a30faf91565b92637095709fe962dc1f4da4a9ee7ebf92c5e26fd)))))
(br 91
(k 8 5 12 0xaa84388742b2e6e8a89fcc62ed321e21442c3d362ad1526317699071468d5d997330774bd0a34c23d612e8a5b4cee28c3fb16d342c5e4aeb0d341ce234c3fa4c8a3ac4508bbad1e2448a774ea2a34d150bf478773da74ca48487115448452083f87f4fe7aeb08abae5e893187f0ab0eb21a1e7b1d3bb4c9f8d34c86703f8e67a1fd12eb31b2d0b1312d1052091f4855ecb7991f45cf908ba143f9218f9d4f62147948596ff698d31323ab2c3ce4b0524b1707732d0a82c863612f92c5d0709192c15d69f)
(br 93
(br 74
(br 126
(k 6 5 9 0x87a5e5588d73c544c897a4c8648c1c469f61feab8d8555ff3525e3dc4d3331041a4e0e2461e24422d2655cc626f9083c549687b1a6e78aa4cfa07b499f447a464b17)
(k 8 5 12 0x22b3133c7d9179a99e7112b3ea341eda64f4fa4d51398a6433d220e6933f91369833d229a9170f95faadf67107b8b87cc5d9e7f518d31219abec45cf95fc4c1fe1e0ff0f1a72145d7e7d4cc940cacf7d9357f8a1cac91bfe0a3e47b03ecad1a3e436aa32b3fa4e26cb21e21ecf3f81d533319a84c4f61333155bfda61461dd564cc940e2469dd564c8b29a74f7fcc62e07b3e89abfe629921e43c7fa1f353891a69aac318a5cb465cd546cf95c6c4b497c55173e9173e6624ad2d25a25af9b2cc53208e48a5e5262f152ba45e2b31679251ce1f40b533318b88b9cf31095c6e2acf0fa25af998a4e86713f891cb515045d259e97b7457e5a57e2a1c55f6ec5c4b5f222b431f2598bcc51b07))
(k 8 5 14 0xfb3fc87b744543f4bb07499076e883cc5130899f60f0546895c140fa3bb9c95a66a38abf46791a3f499d2cfb0726b191073f831c1dfa3ae3a27ea49b45188f97b3dc22fc57926fd1263ed9e43d3fa4b842fc930aecf3885f9ec2bb3c7ed25c34b0e14c9bcfb250ea12f8ad0e0edd40c5c0712ad1f1341e4a2fd5322a454c73533c8988b98e629917e3ec7dd0d4617f3f2444c8bf9f9fc8eb4e2e1267f2c255932d389c944d6623fc7fbec7db3e2a1c49389b2c3b94b18cf230c61c8e5a4a45565244e6345a1c1c4b883c952632c7f8ff40d8c8b84d98e0f2d5188b91749c1c839566734d7e1dd2b4bc911a6578e31d0eeb184896c559dda62ad5f252a657cc626fd3a8cb11d87cd5151222649e8ac4c9aa3a26d35454c619e9b96a8d1af9))
(br 95
(br 131
(k 8 5 11 0x9792f389ec4ecf697a4c928495c27b98d9e3f53d1fb152764edc32549bec22dceeb0fd12e459c4fa4a830a2c7b953999cc4ba4e4a2664ce4a9b7582152e4fd172561a7c13e4c527279284fdfa10c9b09fc19c44eaa72b0f71ee7d4dcee4f25618810c64587b929a2c944acc4e2991459893f27f317e84c4eb450f72593b0e26f907b928a89c27b4c4e22548c9532be7f92d2d264944cd0c25525a9a4caf03892d494fe93a5a8df717)
(br 126
(k 8 5 11 0x13139c7d9ec7d9a65d1ce3d8ff4be62990a99edc22a71398aac1ee7e24c8a859429edf624c991262650a7b69849b8412545b85f61f40ee4ae1699ec125499eda7154ac5c456664dd1d47c47cf71769825e53252523d893cc66b150934581f4a625a7d3dd1c3688b3da4da7177da7c22a7d879a612a7b08b7f9c445898bfe96d31318e88e895388753fc962e0ef4b93a4c22c9d438a30934b93b2b093b5aa621cd3a39eceac312a4942971f5189d57cc492857d56631d3aaae26f9)
(k 8 5 13 0x12a89935214af1f31398bec829137c893be662eb2622562e45cb0be626d322a1a6ff3ec98a564224e49bee2e23f1524e24da7171274cc4df2a312f07f49b3d2a22c10b4343d1663031258124f6953fa4e2e2430f7587c9174a9fc2c695709f28b0f99787fb294345bac23eaf939c2ab898459c4255f2872623e825662e127cf627cb49f41f43f91cf7130fe1fd85f317698812749887d9edc2951ee13f3ab84a3c55f69f1a60e3457d89318637c9c4382e90d86d389be457893cc41050f4598c3e4e67f0cf4a87b49b85f717478eb4543e9134c8fb19ef745c844bd150fa4c4e13a9edf71728a24eeb13649becfa39ca5b0c21a4c4a93a8faac3dd267f1454c91f55c9c11e57cee7561b4e261267d126fb0953d8937d9fc498a4a4e2624c49becff2728a1f43e91cf64ad3b52d26d38bbe54725)))
(k 8 5 12 0x1158fc144abec67833ea6ab0ae994a8929f43ccfafb4fc846984a9fcd37da0e0ead3044c7c957e88946aae26f91254153a495191ba0e4ee7142895cfc22e57051a64c63608995c6e8e46c4293d79c8666ff085a3a4efb131ac959908428eb31225e6f74f851bec47c4c44deecb1468a89e9ce1e09d95c744e8cb3a95e26fd7c840a8c34d1f1311338b2c8788715643a0626fd0fa10538a343e4e27d488164f2f30729a8e31b25610f150fb197db4c1c56b48636f742a7d4ec3)))))
(br 89
(br 146
(br 95
(k 8 5 12 0x950954db3c4aa8c1de268789ac3c679138b8d328c67a2c679fe770d32adc0facf51a0475887c4d169987c88b1dcd3130f989b4dba12e7ccac95a2ed33ea6451d1f82a2e33c9f92f3b0de618a37ea7627c6793e33d876312e3fa4edb2b1495b8b74fbae0e2dc0954dca60ecf4744096e1b45d24d0767849d4c26e530795b0e1e39c414fe4745d485493e516b72769487b8f794a0a8b25b0c7c8991ee83cacda12eae932a6485327c88b9f2fd958f93de6224d17204f98eaae2671)
(br 103
(k 8 5 11 0x434959cf0f0e78793c52cfa1fa710fe3f47b4ace2338d82461e2c2650ca6f459c43e96e0678da2c459f5e633b1c142468d848996c7057984dbf61e20422ce21ecca9b236fd83a541952126b2b829ce20c5b25452d0648d1b27295873c8e927cd2cb67110d5b85b3cd2b3d9960ea30aad86364de5629ef30ca9182895a3a9987832a4495c3e8648c19ec31b21a87cac95a1f433f96307f49923afc1c408811a6d6850712da8c4342bec7358d90743cab959ed3641e32f7)
(k 8 5 13 0x121123052762be4fe766586c7c485f282c5c4c9ba22e6939ca3be6be26438b744588b259575f1326e93f20b2dafd84ee8cc4c12efd047246771ee913292a7f498122d389b7495558afa424141224ecd35fb0c4d07869942647789b756e2643eaa70507e9f60af304bbf4fa0fa48bf52b074fb2c2dce78787f244879227d07b1bcfa71829332367f0d295a3221a830fa0d4e28b0d297278546a7054ad193fcfc38a0a839412ac50523057e9054a56f0f89826cd2650353f8a4ca5367d1368389b0bef3259c5eec3)))
(br 74
(k 7 5 11 0x5590f07155c4d312ebf41be5643c2bc4ce245d3f071ee4087b09789a771f559053cc9191b48ea3074fb2c4d61a7e90d659e60da1393ec3cdf2b071379c32309b9984153337cae730d25647eae1c49f91cc60e1022b33b4d8e190838902f79ac3437a1a8390791cc636cf)
(br 130
(k 6 5 8 0x19f2b09f8b9179cadc48e93070389a72b7b93983a26cb1223b8ab0839c6aa9f65885225864fc9f87b1bcfa5bce443ce244cd59f1b)
(k 8 5 13 0xc326443d866787eb0c1b4e2225fab70cf65bde7f190f738828e36998e8e723ebf9cc347e8bf0691193483f9a5d6bf5bb761e45c75c3c19e4c9946191d26f1b4ad9e8b65bdc8d8cf539ba19e99236b732a8e1b3522644e0e2426911783a0434a24525212885113f211ce17d3e5258681388d4909963244c89c65ba071908d30f0cf19e5f7b8ab1336189b2c9f8bf45e6691c1c7b8f79994f33e760cf9bbded61dd579f8d30890aa779fade271b8684845c63ab787891d24b6a060f191ce20c3dd9e7183838c6434def3f13b69c4d96276ab09b4ed123dc7ba6c6ac30691c536cf8d88c889c86ae6923a738a353a26892422af59209132369b9210fccf9dd5cd2715bc36ea3f42fd6f1916e4e5ce0cab75f8cf0d2958c3256cf45b2c13767a2ed71b7bc366a85))))
(br 91
(br 134
(k 8 5 12 0x5552526e41c51234e221d216ec3c1132f16d6eafd161164961f2f06ec9516bf83ccc09397a2e66cb19632e66518414dd87a6c83865416d28f1ba8920a9f61c6c448894fcee4949ca263ed311b4de421173741c0ff4d3b93f275f87724e9b0ee4fe0ecb4991b08928e0a725a99de4ebf518bf0e24d4ea224a6cfe0a9f0ab92871a694d739dc3c9053894b92c5c829194c4e24151254c73d6c8bcc49095b8288922cfcef1b698771969f0ee27e4a51c54e3b6d0779fb4e37210d692925157473b808a6592a2e0ebf99bac4fd1e1957e4bc5653197a3c4bc385973f5393f3ad17478f908f9fcbc8290546b2ca76121e27ed397a244ec9dcfc9d8bd3321e99a64ca43c449a73f97afd162bf251321173375845ccdba97afc4293321525afa0a033329053124e4fe635907ba584cb747b57bae8e1ec22e7f5f97b2cef13)
(k 8 5 11 0x3cc46e6a214429c446d9e34e7e658cbfc2fdd689ada30c61b86322535344c8989ba9b0dbb0f14625f05759a620f135f867a9c759a620ebf899c6321a6ff089bfda68511b29e6b314488710a4e543a9afc496cb136ec5c34cf642a0e236f31ec938ee5fbad07928e10cb69cfc5f8e11aa148ba0e17eff9acc5121d4f3099a72bf69c5d076ea7c8ba4255e269a90f34d136e87928c8f41cafa7e05199a2c1eceed3478a186534e968b5fc4c2c2d30e256c4c4e34b4fd16bf89b764af9))
(br 95
(br 81
(k 8 5 14 0x39c1397dc962e1f72589a4c1d4e2ab04bdf62f8faf93752655c349a8c302e9c5864987155c4e4a2ac1272f8cbfc75c1513909253e43e489559254cd27130ff24af949b4e2e186679059c9a44c91334d761a8b22644df220efb8b8cf19f178c9054490741444e0e19f1714d39913a1be4e209ec34dc94fa1333ac3887c9c58713929f5ba810f94961a7fa2e45c9794950d2752e2ef913babc1df62048ba5e49d178382e90df250dba7120e45df2fd89847d2b40c359e2561f313abc94224f989bf556951d63ae0e1d67d7d9070758c90583cac83bac9784d6623e64b278b8eb15685135989d632fb389190791c65707117448951271783bedfa1172b296ff0938b88942bec47e9645df6fd296434298bf277d90575cbc95886be5f64350575c95a69f)
(k 6 5 8 0x1d5177cbec49a6450d0f3ac7c8f945c4ce24fc45a7c89be4369294fc648b8f989a248b8226832b0e2f989a55faab))
(k 8 5 11 0x12524a34e26ab091a64ee26c44cb2770f22ba55564fc4d9f41a4ea1073b3ac3cc1d02950798d9062627912175cfe467767c34255fa0eb34c960a0eb1d67d92c16421dc9792a3b24e979f41a6959a84d59e235333f918519d632eb0952d92f3c93f0727941a470786a7c3899e1450e26a7110ef744d9622467a14919bb255192b3f47b8a4a532b89c95f246492a4282bcc2263241444bede6d33dc0e25f0fa858c9054847e8cf829c64a0fa44a1c44bde1b1b4f8f31537988297d46892563cd298284bcb6326e8ff415129f12b7ebe419cb24d8cf26c9f22ce2449463dc7b89795cfc9f65c3556c3))))))
(br 110
(br 82
(br 91
(br 124
(k 8 5 12 0x55c4c55855c9e22a320e10f938ff99a6c22cef291391b7333b9434287194a2546c3045cde5a4bd422fc5f88ba1d2e2e22c22d0b4b8c822cfe99d2c96cbc43c344f844c866e27221487ac98e5f110793f8795387f1e49f508579fc654a853e5b4b11610a634b65f4525a5089557c8513177d8b308f8c91744abc518fe5988f0ff3f4593f464bf3c88bc845f90e55d0513110613f8889fd12a189b4c8881dd0f119793322225efb43d648cd0e1e30ca1a2c4b68643e5e6324a8892d94cce0e446262229512a7709b90ac68314f43272d312188c4c968a1a6cd388cce2e36c4692d4cc99d3c8ba26839fd2a61031c5c8389098e2f25418770f7072264ce0e44e1e83239e542bb)
(br 109
(k 8 5 13 0x22d5e51c7c0773caed2a214759e4af142bb90c4c4847f5783dd34a7ce4a15dc5c28c4e4f2bb4a821c834669a9c9e430e9a8990c6c4c91f4491747cfe4bc5317f139382dbccc38d814e929dc9dd62248dc7ceb51845e7244d06795d88fa2e25f57a79e48da648f11b79a255f0d24a3f8f35790d21aa361bec619661151e4e51611e264d6bf0f29b18608b61d364221ac39ca250a22d298f87f2cc22e760d36da494994a4a59b3cee2371922418cf225f0d40512850571fd12c351819516574654aa8d5e25271101202633b9535d69f391393c8466722934d2aa546033923b4f464ee799da0c44e521fd1a08b3f2925365289a4a7941a85770f)
(br 144
(k 8 5 16 0x43c87ca410aa34f924388712486987f4fabc1ec61a7aecd2a113a1ac9d5184ed0e835d81ee267588ebcd9ea321a526ea14333c772391d55e9efb436225250114efb9caec474fe2bcca86b4d2a0ff1121b1f2722268357aec3ce92869118e986444fb13b41c3cc3b99dc21ebb329a634d4f190c387861a8653c3d769b4589b1475b4348f86badc4428e4e435a6eb0ee09588bad7e8cc4c519111434f69bed3e791563cd5e274c351846e835d1f72d0f24465a771417d88da8de6af0869255ed34a8799271ee26a31f644c93bed46c3049e230d7592f44488cb407b9b954ff177db4d3e3ecc334c3cd5e2be2223af30a38987b4461ec342dc420d5e14387a6eaf7d820cab116994d1689)
(br 134
(k 8 5 13 0x7513a46d462268514659a757e9910a28d3a2bc9d2153e236a30a35fa7428ceb4e95e45cfb24eeb69a7c8da3e87822f4d88b4e268b208af0f30699cb4d5e554aa248d8b6236a357939698979362672f83c4576226215d6a3051d2c4962e88e55f62664cee71707588c9dd620c75afc8989b4d3e3ec9d2264ed130cb2775a8c9c80cb4b87d4d060ff1b11d9dc3d464e44ee0ea321e8ca934b999318989c8fb88b129510e2bcca8397aecee3cc8da8c8994d41841a267f3baec99a7e8f91147c89bd88989b4d1679)
(k 8 5 11 0x1290fe20e0e2bc4669a7787aec7fb4c32a1c4489913f96c44eb54ebb13088a248ca2227d744493abf11f9293a2bd1132850bed19446ba139a5bfc44512fba49e5a69f12f4e5f60b6831122da2c509fc578af3f84cabd2d3295d07f57cb512fb6981ecd24a60e4911d20f2d4a4e24b483ccc41cbc83c4e2221e651a68e9d64761f4f0ca3da5e1ed07079c9e576950998988cc4da62fc8c8855f87f4ab4e2e28692b3)))))
(br 99
(br 131
(k 8 5 13 0xa30c60fa79086a24f31949bac4291f11fa482bcbea6633dafc7b8af3fd4609fa044098d0abf7588fa042da5a8912940a5a578a32652695122252e14655e252e1273198fbde46ab17e2325f9e5260f2bf17eab11748c948919da344aeba2575da89334ee3275cbc43e46f93ca4ce24bc9492f09338afe23430fe4be86eb03f9e417d47434ac8cf6bb08b8c83898df22671911f110ee67408ff10a4da2c4da322469da4f659ccb495887a4d2b33847be65b75448892144297c293394ce4a4ce46ff2324b64e18cfa9f3c9490771771940852677194499ca48ceb991129255958a6c6419c47cfe1aa4a24afa06766b12d358f61ad3b4083dcec24e4626d774da49e65ec3)
(br 136
(k 8 5 14 0xa4c8c958265671f43d6447da61ee4f21276698d393afc574914989121cbf8b89da4c51a349b918810d28b04528695499e408d53cacf32312f1f323408e104dd56573905f9c4774990e8ccec468774da4b233ca8d764ac4ae77271253cd0c546561ec8f0ce3ca26772f1f21764ccc63f3c93b123254787ccec2f89b4586b0fc466eb3933cad12a361c3c479a6157234a88b06713b9c9c5867911f5f1768b98623c91cb5360fe9b92d0c0d737578c347b4e4227c4f95f4f09d9e42ecf34361c3d46fb)
(br 81
(k 8 5 14 0x156d30ab9d9196dccc08769a26772b132136db34cf213b3e5a7332764ccad0b251772f08f08961a1436d3ba2abc49d5e1e49942c961afb0f91e489098be65a9b0933c88facd321368517e937cb4e3a4b43d8e13586b49d2c558aba5c7c969499c8935352d61cac55a961e4c3575499cc8ca48897c902103493e5565247ccb5673b8cbfc48919077308ca242e1bbcacf2136792cd0e292b37f87091a4ee32af6d8b34a4256cb010b346c7e460b663292790914683391f3b38a4d860faaf07949b0c1f67709b619e692ff1322ecf2524bb4089361c8e4a0f29d89291a8c88ec66727949aec11279468798c85342b0c46925708f78cabe5f0f)
(k 7 5 10 0x21e7590f61a043d90f61a447f88cbfc5f9673b4286dc3e3e2f2792463dd66488933c9ec9387dcc53648cae1b7232ccf6858688c93655bdc46425e76bf7fb4cfb24e8cb6df224d012329dc3c8fbac4b55325a26d03197fb4c435c24352721a48c91be63337319d669abe5e99))))
(br 93
(br 81
(k 8 5 11 0x7bacc24e1edb12a1ee4461f437c87c9dc3e6222770f3bace329124a7c87cdd41f90e5f94d87a763241c7d87f838b34649d87c969211a91cac46acc9788dc3d6719041cbccef988a045f92a6d812f0f9d9c44961edb0ce4a60e434a1843aec3c3f92d436bb079ca552643c83a1e9b043be53641a0444d2620e7b3190f4bc97d0c43d7e43cfe9321ecf95a562243c2728ec3e762765e11d9dc3c70cbd0f0d18621e874d9111ee8798c2233b87a1e32f925e869ee0a62b9f32b10d9db843eabb1987b6cee79)
(k 8 5 13 0x8b08bafda6f9232204f2eb2464ed2f3c923599f21e4486568b7085fa049dbe45face322fc43d4429ce190a2c9097e8108b4397eb31394bc979565695a1c3c24d91127559c86996888e1450cc61d67949d565225f2912339129277393ca4c9f8554ee32818b805346d44ee79048a1c9d91a4453b979e4ef198688797e2ac9b21e41a1cab11284899562572d2469da2e7949a542469dd4421f3b45cf31949986106792450e7706788896a54c2106195265b0be4449397cccb292357e2221c50c652ba4e770f3c843d0c8b9867909cc8cc2f74898df22731124621f11469e4156bf4bc3ca4e234309348cf21dd391233bcbe330d0f229f233f92d0939dc3cbf8c8a11428d24648e5e48e724be5b11a1be40eeaf48897a05d6253450818cd2d1ba1c5cf707))
(br 97
(br 81
(k 8 5 12 0x23a10af38cbfc1de4f071021954920ebf3c88b44c44939258891149e2626c26cf339028cec9b4294388a261e49d112231322293bed3f2110a27414a145650a46d2f88a463219c24c93c45a69f20e08f4da161e8b15d49e367744c342564e64e898681f6771905f3e9e40fe4aeda93ce4a4c64a2890299f4f245a4e1edb0919389dc9e724ee2217f3b1572714399869afe762fe4f1189834e27574b4abccc99ce5fe4647fa323fd373325250d0a5f8750389e4ef294fc9e0e22c1164acf33b3181e6766383a149592b15e6661c339752fcf25708531a045bcc68b9dc461ef9)
(k 8 5 14 0x89acc2251edb113226909672d798db1b72d8d9fc3d86b26d0a1ec869b68f489070db4da15128b11622e0e41d264649c9338ccec45c1c2ce323cc950b0f142869070ab18ce23fc45f228e9fc45191493e50208f4da85170f053cae928081c602694d8a499d018c84fc6522f39088508b4993b88be41170f0cf19f3b87c9e221ec8ca7de7213c8f349c83be487a262930d798466670d11986a160e0f38c9077c9844cd361ee567f88a057e44c3f9430f21a4661f1b6da5c7d8a189a3627e4f83d90516892669ba7e2fd3f12e47a049fa2e760811ad1f3f55be41228f9f897cfc9fc85021e53efb8891109387f23a7e232127e4448b35842835a165e815fc35e6d3))
(br 95
(br 105
(k 8 5 12 0x7c93e791f2ff08fa7c893e626232937f8a98638c8af89be5332f0ff498ff1459dc4d3215e995985c61a3fd264363e794fc94498814e80fd24a4a050a0eb26ea63d87513932a4c2d9d71f519e4891124ec899ca549983d91f7b42a061af307b3c8a32569f4487f28c1e50f3b0975eca3a267645e4e7b7c844a7dd62baaaced2b085348f71724226f194083d994f20b62a8a31ecca794989b9ec9ca8c23e99da6ee8544a7de711)
(br 81
(br 149
(k 8 5 12 0x8ca5e9d1e63cd3a8912f2331d799e498a3e2a24e911aebce32811397b81e667abcbd3207e55ea3112490d4451d2222427b79d744bd26758444889eebae179d5cf20eb88ce438a648893b839212229bb89e65a952224a91f4440fd1f7b8799dd3b1940888a0442c743388fc35ee0c28fbddfe7b4cacc20e893191189894bdc811ee8921a063a7cce2224d2d2a71122329899e5c22143fc924e5ee1c53a890f7319490e244d3cb6435d612e26790eb3587996c7f9ad3a47dee818ca7c1259dc65262832788840bfd66f9)
(k 7 5 11 0x27e3288c8411140c6490c749f999330c73b8f93b1ec632763db849b97c3480a1e23e4ed3993c050f9090f079d96771f0c618d3f2786bac889195991f495114f8f3089558894fc9c9790a44849cec978939d9ecf2e186929129a3893465fe0ee7115e466af29979ec499438c89d3de4eab0c65989898d260b68151c1e4ee938ccedf313))
(k 8 5 13 0xdb878f93f90d75841bae5e990837593f0701dcd2b3256157a69c438d2cb69f8c8814d896a6c256554f93b86c65d62244091f5990d495b6693fbcc4cc88a54889114d83cc45194fc841adc21dd26464f622279119526663da05370d7988c8a693341c649b40bcc948f33ca54428753d8710d67b8ca7dd60c67589399c4c869c221b3b8cc3c9d81fc93aba769924ef989849d5c4ce928f87c948c92d466262772b1c24649d4da573386bcdb697016e228ca25562add61d64be9647e771911f9db847592f70a543ace14cacde63843c94311e613d98c51c87b847f2323fbe53325089113218c89ca3e1132197c648f88947e5ee186bcdb6af)))
(k 6 5 8 0x10f0998d89987b6c4650d7991915d32f711948869428e14cabc4848792b2b488a1a2281948ff042c35371d4c91b43c4887121f114096c48abe32a3))))))
(br 93
(br 131
(k 8 5 11 0x9ac3c5266b3b1292f87746a6b2f2acb1838bdd2f1a65227494a6a71acb3c3da2611a23cea3c93567cbca1c4d02127152663f9495a438d5653430fe19e631fcf64a4e33511e3f88f24c23cb6832128d2872f8a91346cf6b74ac5c40851a8b2561849656cf468cf23c4b59e7f1ee24546409c4848fe1572d38a5686226c35144f65e19f3396871949133da556e3dc9fa444ecd2514a2cec3f8a33d8f748a8acf2b2c395c3c102f7879864892f11af7a2c8e6af9)
(br 91
(k 8 5 12 0x2749784d9e44792fb09762e4c51711b3d15652c69cfe2e2753f22a7a7789c943b86911f3787834a2e30c8b0f9291b07b3fc4c4cd1e1b45367aeb89870899c6cc3a79359eca461d264b0f3ab6c174f98b899c3e6e15e263178aa0c4dc3cccc7cc76227f7d847642fb08a1edb63e643130af909438d83ddd4bb0f050e367b06d8d9761e2f9e841cc50f13d87a2efb22e45ecb13090cbd1724333a785791e271110f2027d8d288d3c308925d949314cc4e9eca7a631784c6cee95)
(br 101
(k 6 5 8 0x12b9f83e51b137b90916644df21f31395cfe461f689be65e9327a2052a244714bdf212995a544a656b3425eecf)
(k 8 5 13 0x1438b9d42365e22edb3fa5434c4ac2626f90f26792b599092133d0ea8d6d87ccbc92c841fe5608f2b67a56864ac22857d26ae07949cdceadb70c3c6783c9214da0409b3ca4d030f8b81e41e63a753f917468899ddc30f6d8aba346d8ab27e7569d846d8ab23a754f5a67728650e4289c5df21f31d1b6e127e36dc24513f7c9b68d156878934bc8d8bc543ec5585d3bc4df244c8d384708af929ddb675036c928d3ba56224d43f95695246558e19792b17043c738e9fc87a6ae1949430733ba5612db8da3c9a99e27acf3c84461ecf03e9fe221113fc3d9e7908d979570995892a121fd0987b3d660c62365f091294abdc9a81ee22e10ac9d62246a543ecd65633c810e11e9d49d0cf3e87f0d5024907d228ea51449a05c27992c3db628b4325efb03fcf687130cf468959c4cfa19452766a2869588c3df2a3))))
(br 97
(k 8 5 10 0x10736c899b71b16e21487266736d8898856dadd670f2421c31359a2c88842c45b610ef32128559a5c224850899091195bcc88888c85e6ab0494ea797dadd3e0919ec4c27e87428a68819fa16271110a10b1d7f89d0da8589addf2d324e24e898983865e92c4443890a14ae1130199c3db61131313348ce30726a16c4a48e7193b3c9987141e462de262dc91b4d2d23a2de273392bfc27443899c24c6855bc3df2a3)
(br 91
(br 105
(k 8 5 12 0xfb42451df7693ac4a492429fc4cd564ce0224c9694fa59fdf64a4aac04998694e88d3fcc54b8d9dc474759a45a4d31b3b857a7a5d0af2e894d3e36777dc847f94d495f60893cbee5e10a7729a24a6db09fc759454b50a89898fb1d624df6771f72f4a82aeff06d24bccfe959a9251d44ac0409e6909e6d254fe49438a5e9524a22712753cbee429f27e2562e2433d8993b22a4f4998dcd4424824247b3ba14519133ba748ba264f5136583b9259eca6367f7facc4f53313d929143c897a8cc227b373fa54988ab208ee858e899aad4b8b93310e450f21dcc24ccfe952664c90e8523a09999c750b1106d3f93a28f4b3b8790ee87428774ac5df62749f9fc4699d3d1752e8fe3ba540e67f43857559170fe673b90944a1626f9)
(k 7 5 11 0x2acb307cbed262431b5987dc5db67f095499215988fa4ab36dc3c8781e62afb1f6ab4a8299f74323626e22f36dabc47d664a443d3290ace361131b0798ec448d933ac91b2372f80a4b0f6da8c0f690d3d6610b0922649df67f6d88ecf47983c9fc8984dcc5e68590a7c20e8512a6789be44fc8924f1179875045468f92547ca14429273d9fc833d1214283a9ee868989b6d5ecb))
(br 89
(br 103
(k 7 5 10 0x2364d43487f4ad1b15425eecb2521fc4d636f77fbcc87810a9b87b6e226590144446c7de632c9aa2a7b424849c22149526e1e998dabc4d83da6e223cd3b10946a6b234cc84894cd67b1b7f9232472b1239a9331b24b15425ee10a26cba3dcac95932256994a8176567d23a999ac6c09b3d8af9251b2b3ea3a0614d9ec46e528d4cc961ea3)
(k 8 5 12 0x46c48d0b0913f152367b8f77fcdc5191b4249f9094fc56ea1f28d212d3428f31c31588c7c48c48df2ff429098a8919fe8521315bf91509951bfe4a3846d9ee450f7848f77fa166e15ef31378e91b8abdc46dee1333551bfe9e530a37f890a46f3146475298dbfc1228d7986d24c94c6dfe539287cbfd09048c4df2476137515e48c4447428d331b7f91b133091d7118f8bd2a0e6d31a64c4d31a67f89be436c634089f236ff69c250b3d2524a63a1333f0214fe9f69be6264cc245d6f3888d32269f0d355a142527f7b91d42b6c9fc8e1244c89c6c9abdc8da8dff2b))
(k 7 5 10 0x8a4b4b70703f96e0e951114755612525622f312a15c9569bec3f9122249569c4d3f2109134df61473b47d238386313e7f26e911562143c891564eb3d10a894fb4e26f90fe2141cc7f9f93f44c7de64bc3fc7e12234244ea468ff3f0919fa3e25e4ef38889e890cf64e1ed27225327f2ba7c89910a3fbe67a44a3626db))))))
(br 93
(br 80
(k 7 5 12 0x4647944cfd06d5164a0febf4166249487cbe324952f41469afc444fe7ec4cf69907ec4c899e4f622681105368379b6c6794ca2c465ee7e87b916810f7408f7498cf459b41fb1322d023f437c44da7b4cacc25e91c65ee25b131137bc6532097c65f6795bb94829198791722f0f36836c1445e4b0f8d84085fa328192c3e5e04fce33344c9925e8da0e3292c3d6e4ac259b5312921172587ca5fadb)
(k 8 5 14 0x44c9197e5993b04157e6d89a1e7b49a641f72f1ee2e6d96626c4bc852607990abc1e506775bc643d94d0bf1ec9443bf4721ec464f610e46a8c4b9ecb6498889dc5d0f276db11388c3444d1a36c9b31c4d9de5f193c83d9570d0de86acc496860de14d2e6d0da14d2f192761b6230d3da4d327d05193311093446521ec3fec25857e04336afe431344532b30bf48515499117b8a4a4c4cd7e3c9331187b1c3b94949a267b89489990a929387b6e4a44cfb11a18e7b59bfc6d98f2f1f6b723697a2626df623697a2b3b8790f5b9dc4b8979092336c26291ce5fe4ecf787b1d469321e4d91b137237292d0f73f26d664fc24d339fc3d8f118c8c71224dadc4d89b519e44ec9f9ed3293097de53225e4d9e4ee4bc4fd534be569989c461a71))
(br 99
(br 121
(br 134
(k 7 5 10 0xaf1e499911a2a24428853c84ac5d5e9f057d2e9e0db57d3e2e29f4d446564942269b2b15b98c5c5b65624e97239f83fa4ca585667f1195afe6e1335927f2114624e46af1264643cc9449dde0ebf9d9ec4dd0a125256429928a27ab6890891e4f645a9d5f2f)
(k 8 5 13 0x8b3f48891183954839073c8fd2bc979659dc847e8aa9508521d7f1729a2562b0744cc44862225aa3256f711195c85661394283094c3ca7d26272852864fa4dff172721b452cda7b49c1c5581fe567b43c457e253491210813dafe92ff454978933d96610a49a4c1cfa015765499b60f391075793b444f6994ac946d91153a421dc8d1117b8874c9ed660ab2429996a921ac9724cb39dbfc2ce76a4c1cfa214888928113b7fc84215fe88a9c4b57e40cdcbaa664852d215fe0fe5f83d251212c6da5c4b94683cbc8885b449113593749a7c518ee137a6ce5264b6221fc36a4e767b0ee1276311596893a5bdcf61fef746acc12da592b7bbfd1a1dc4ad7f113daace319))
(br 109
(k 6 5 10 0x4c88997c343cbf41327b4be1a16549cf651e87257eafc2561c6332551828c7b919332582bdc8c88cabe5e7e8a302495ce28547c9326611ea9cfc7923e9949afc4783ba8c994aabe4b0f)
(k 8 5 13 0x4c51913f23f0f0eef73d849bfc33c3c1fe933687b4ca5547250a3132959285394d44c65ef1110d24cf27b849a8c4cd4b8c847e0a5721a93929e447e32f73e843c5f7295ea3232f7448ff3dc99224525058795c7f9120f254e3f4124a4967244a34e2934ac1c5183ba767b0774c84c97f258bbf41132d8c83de327b11a44cb4b6a37f8e512428d330d1562a88b87b8fcc532950555f9572ae554ad2419ce2256524447b86f2fd267b4cc960e0f66d0f695266a32322ae2246432a642665b2b92bdc92854d27254c9257b8af51899d2438c3447e4a47c8fce4f6994ac1e46b31194bd4625e992464bd3325829211234d84fcf72355c6622051cedfa2641169dc7dfa934acc4bea4224e522fcf2246909c52913b8b9e54607190a6c484243399dafea67b4bd332512d4864a4ec4be96136579d9568504bced7e9351c65fed3)))
(br 95
(br 81
(br 134
(k 7 5 10 0xc21e690a4cda992224bd32254d35040d73b7999f2f0fb88a7cf27d055c4fc8493497d827e671104fcceaf2f8985bd2409f99b962249c4fcce5f132561e66651c99cbeaef31f8b72541ca8597c4e1e89)
(br 74
(k 6 5 9 0x15f113f53102776182a4cda48490819c8517499b6629927228f3b4465614b2b93f478b88a84590bcc456ae4e5ca33e4220e3ee726d8ba4c8babe6279)
(k 8 5 13 0x22e3c849b4c889272b94a7c446521dc3dcda7b4cacc428fb2663cc93214f221498a4da7171023dcee24a6d4987928e2b2daa396d0b2b4f8830f677598d313e276973d89dc1d2713098a8eb74294769883cec49c5cf628f074f89705bd949a8597bedcb190931ef2920e949e53e07740ca436a6566214598728ee6b409ec33c409edcb2f06d0e594925261dd0224c493ca7e327d0fb3cd5e0f71304298e930719e5848555cf72f728771fe9592b0b73b8995c898f32dd179692d446561fca59ae767b5992f117968859789383d2c4991189869ade92fb25a34e925265e24ed34b6232b4f8af0f3968f341d13ab92d8b889d5c7e91779db6429f15e114c245c770ef131eacc18d260d50a1f6af2968597b966289)))
(br 105
(k 8 5 12 0xfd2bc4995e992721266d989e4a08933ccac888937d8b74949b1253ede693444f244c3ee3257622f30fa494f253e3244a16569f050ade2657acc3c898a141e65ea17da22e516e7e95d28f25888fb0f37da1c9b0fd1fb3f8f9ed421314fde69f025486fb9f9ed260889adf67b5787dadc7d95c3f512445ca27efb1f6f340894a629c85592bec2a94232bf52a7b3f849519a49c43c92f2ba84a4a241317da856ee50f32931150a050b1708507d4fc44888fa4abcc79c64f21f6852762427b3f89f4283f9ec42a7df7111374985b4292a0f67f40bcd130d)
(k 8 5 12 0x998e520e9388599a7d26fb13992889cfdf64c52a1e4990770da7d12a793dcfe1af32327e83da4c97cce4a4644518c49cf6937d92d434389843f90a4fc21a661c4c32f4cc9410a90c9532fd8981ec49542499e5f7132324650d97ccde6db08ba652618c42863262a29427b4cc9424c778b849c5df6fd6d9070fe7911285125112224ff3b5993b0a4c86770d36c4488990a1a6f8f84ccc4102fb12540d2cfea11314a48a135663b888ca49085f3fd4d02898b9ec4a885089456b67b6d8869ecdb8fcbde6af)))
(k 8 5 13 0x41c8c87bc1d3a710a1458f74e95e9901ae972346d128889f08d249f441cce3f65a26e22892da8c22d2a21a9508b4ab94c61e48910d3ca2295519050b72123e2852a92c1d6626c8b04650d3ca2ca592252cf29541abdf611b51a670d15efb10d1431914938a766626c1c50a894644ac95460918ccbc97a4aa341c3db61e44cacc7f9562ad5e0cf310c3172644f925263177dabcca95226454fb72812a9197ca4988a9c947dcc69e798ba841fcb307ec5d5e95a48a11f64fc84584853d8a12153f1798a2410a89484898a1a591f90a7c4ee421fd42b37f89796c42a252124e518509b66222eaf90a7c51897d4d774288525e8750b95f7190a3097cc49f42bece21fd4525416d3e215f74f13e07e6d3284fbec889954f193c82a92782a2c4a8954890545c7c4aabc28d168544c35a6b7)))))))))))


end OMA.CellWavef68a8e5a

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9.H3 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=true→c 86=false→c 92=false→c 98=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 noRed noBlue
    have hn : ¬ OMA.CellWavef68a8e5a.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWavef68a8e5a.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWavef68a8e5a.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWavef68a8e5a.AtBit] using hbx) with hq0 | hq1 | hq2
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit5
      · dsimp only at hq2
        subst hq2
        exact xlit6
    · intro x hx hbx
      rcases OMA.CellWavef68a8e5a.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWavef68a8e5a.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6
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
        exact xlit7
      · dsimp only at hq5
        subst hq5
        exact xlit8
      · dsimp only at hq6
        subst hq6
        exact xlit9
  exact comp0

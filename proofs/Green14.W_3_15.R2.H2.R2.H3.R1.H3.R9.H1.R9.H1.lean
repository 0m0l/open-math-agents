import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H1_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWaveb5700a41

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



def rootR0 : Nat := 0x1800000000000000000000000000
def rootB0 : Nat := 0x20830a81c2082080000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 108 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 120 ∨ x.val = 121 ∨ x.val = 85 ∨ x.val = 97 ∨ x.val = 91 ∨ x.val = 103 ∨ x.val = 115 ∨ x.val = 127 ∨ x.val = 133 ∨ x.val = 79 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 73
(br 118
(br 139
(br 105
(br 101
(k 7 5 11 0x242951ba13d7dc852b291fa7ca62424a7be642a11094fcbe4a92f2544acc50d7c92721c42892a2a4650b3f8697c8a9bdf60792164a25612670f27da4610a957ca0493a741948107748a345da56664544a8ee464bf33b79155cd192325747d9ec8e4f0d77ac4978909ca22a9506f4b94915869bdf64352912b272242429594a9416288d9e4f231f62843da92714865211a952c66e4cc9191ab186c55dead)
(br 86
(k 7 5 11 0x58b248aaec252bf22ed64a4445295fb76561214ab75763244a6d20a12ccbc50e5227b4390a55babb778c975c242f4f62f54a4445fd8453e57298a8bd17b1577bf4588af758a312a73448448773d25321090b765e49490b767a6b1213093d97a557a21ab10589fd2aa504acbe522c62a1c419e861bc679799452e5e0bc952c6867390b75763f529262890f694c5458929252a13dc941cd0d3da557efb)
(br 95
(k 7 5 10 0x4944ccec74a748c892b1cf626edd12b63c953212f40842a06766310d91c25d2b124a749151378a96b5d8fc7b7ea849290d5884a62a1154aca4f6a1275fa05d4aa844a88b50a041b43ecbe4a9d4c97125ab8be45243bc9d3a15ce10e14c52a4564a4194a8546fb)
(k 8 5 13 0x5f092bed3aa113d4484bd02894c833a2546af010725579eed6233113f448c3dcf5627eba6760f252ac656c7232548a54483760b2b0a595c9532385fa2446ec644087958994395024fe1a7d21a295de31d06890e649c73928b5cb44f5f6204cb2f4a890bec7dcc4779056e8ef4dedb1144a64415123852afd57af4548a523286ac4f60da86ac44194a1de81435627b3e8650e152923399f4848717d93129494be64aa12563ed094144dd4a650ceaf21e7a0f709242fb9881a54a6512f87ca64a954c8950fa4aa94928ef1de7713d205f2494f67f4aa85fabb))))
(br 93
(br 80
(br 71
(k 8 5 12 0x1c21e4fe750615fa34184790f27f3a8589fd5a46bbc56867384339c47c9fcea17e7f0925f8dd21ef92e9cd1a770dd1f6711ba3f66e3f9073cc740fe417da1ef93a882c547f0a38a87ecde0a41d151d705849ca4b46a0426aa346aa48aa0a3ad357d8bf4c4ef4c8f91059ba341966e7d9c59612d7c9843edca731f2454eb7a8eb3e42e8b2f5399c47caa64a3ec425622fcf645494cfe867f20a259ca3ac8ab76128d25a0ba8d8aaa60e07f4560e1fcf6b910f7c9130cb3383c25fa950fd17e37d4e4e3f43d52a718782ca56a205b46cc4a1b84468e12c9fc25b2b7d8f923afd5f8e182d4dca3d47eb84339fc3f8f52c23ee0ea92ea54826d)
(br 126
(k 8 5 13 0x84c3c83cccfb25284a4a7de040b959b2d2f3787b14a4c8f72d3edde2b4a4a3aa525a25b6f8ec1cf9102969ecfe3ec7dbbc7c9bcbb131f60f72d3ec7d9ddde41c9583aaa6972d08d83becfea30fb5c846becee29acb22a8d11b2f3786d167531468d14b899ecfe08da4ae61f05172969f64bc4a54b2577852bec419f6ef08b3dc3cee2945999420b63839468d10987be421313a588b1f309879ecfe950494ff077288ec4df24548388a8fb0f959157d9c408e97c3cfb45c944547b0992195cfa84a56520a6654566e0a27f03546c540fe9587895899ed72bf)
(br 131
(k 7 5 12 0x2a444ec65ca34466525b27efb27ea29dc2bf130c6549632572848e4a7507389a350250c4b48dafc4c9692d456c284a8c48e12969438aa5652058c9626a7d4496c645892a96c8c91915928751f69aa308b394fa474ea715c9fc256122e447468a5cac568b322c3948bb0ae4fb38d0e2a2e430a367e15fa2c8d1512bafcb45de2a456be42446a2c454f6955cd2c5ccfcfebf)
(k 8 5 13 0x3a881255d6529fc49df2bf10f9484a9fd027b14fa290f9488297f271232bc3d032b26e7d86718c70a2c6d394de0ae711161f4da2ce1e635f9941bdf65f8fb9a8bf21f4317e54e563ae630917e398fafb389373eddf2f0951f6a93b8fb778f923493bed7e1622a5d6fb103051523bec218c77a04860418aca52af992a8c48c90b76121baef22a8b1d6e57d8456132f0b18a99c455162cc4887f89d0e12659b92f25eef0fb979bc1fe43131f21ec8abe4e6bf1237c832cfc97c9c4fd47157d99c4d57e1cd37778dd26f1597c2652ad0ea25695968a199453563159b9f22436149df64b472921494ce651df150c2375161f5ca2cddf093e41c246cb572394468b32e99d2532858c648d97c14decb))))
(br 110
(br 86
(k 8 5 13 0x5fa3454884caca1d4c3497e7730a549192f2a843c7fa9bbd43849c4988b1255318a850cff3f2be420efa2cbc8a889a368b43849253ec8ac2450e127dcc44bdde15389d14f90fe57bee8721949942f6423bd0f4582f5792143dea23438a428acbccb1de2bd1687d0e124443d2ba2fcb246877d74f5273354a9843ee2aa90fe339131dc83afd0f4595d1def5456127194848aa4ef0589c4ce57c947d95e28713779075fa2e8a730bf88952122a910e8b7d822a2c43c5612b90770aa953488d3bca9288a92fc3d57e484ca95308f91ea770f54d47dac3152aa55628f)
(k 8 5 12 0x25a0d2790ca7a9c450e2a7f2722062a557dac43ec811f7212c62aa90813f9de23c2ccef3dae55e48446ae50d17a0fa7f21e8d8287dd0cef8a8ef1f261077469135f9552a8f58843d724658e7b52c44a19195e8898959c9ec915293911e9d8f999d0c8692547c65622544a8b12e458a54fe711f641933455020694aa0c92bed628f54c1c119929de7e1cd0d3787d9f2711024cd153c83b9567e8d478fb116243058c9bd4acb))
(br 95
(br 86
(k 8 5 12 0x1645893145994b19168d4644567e262a1a560e2b98abec1c4e642838ae4c707728949c443c4c4a477468fb4457315459445c9098782361295232a59094ac1e4611d49573070770ce13232523b884a7eb945c66267b0e189897c4e124641eec225f138487f83996520c3353849bc661ab311546a4e11a22255a9a561e1332724f232272112591915878e51ca92996fa22c586964261e73469c6521948d24a4a88d58c9e1af9)
(k 8 5 12 0x2543e81f60b0d4a98c989c489886bee2a4b5f221a436267b1f2828c72565b2b070924fb36895c3d6621b277c9953325119234e208d424f6810f70d3e863c9c3d90d93c14388731c4f68d4ac441eac73c9054fc515caa5c24a5cb49f923638f5a2d0cfe25a1ec849c58e9512a4b58ef51f6216461ea7ba5c351a18e869ee330712f02cc452a738a883a041f5162228d40c4cf61542aa551512a29b0507f4a8e3133dc44254fe1cd1a29b430e62545e8d103193d925454811023ca34e3075891508cb963b072123287f0fe658394308e773d911204fb8a9f43f60e50cfd1023f48b133da5546b9))
(br 130
(br 92
(k 7 5 12 0x87081519fcaf125588a51a4b11ee2253443e8614b0f95c464e2443eac458c94a694d93c46322b3250fa1ed4b11709e43f859d4c19d667b5787f528e132c3f92a8f58a0c7e91918e8f25acb588348f24b56297b2c22c793f61e464fd979ed4a6f25a4b5191433f91f398383fa547594383ced0f8884a9ec1ecfe1f7119784452a7bb18bc22d973752915232459ecfd1224bd0225e81a588f1149558c1d5e8d)
(k 8 5 13 0xfe950838ff0d40820e2247c643ad327f3e8196a67f12f40bf52aaf04abf53265899232cb978b32544644aa36572f63a948799632cee478a318e19c8531d0937b2c11acb75a0e8f10f92925838a8a163232d0720e59a46730d32841c4483a14a31d683a3c65888a0e324448332e4e87c34899630f74970a422647b2964e87c94fa41c83b1c6593f43e1ab37a86311e7f1325788f0ef11287073fa0c9687abad1e2571525b5108f436c73983875a3c2d9ed0d88a352ab1))
(br 125
(br 88
(k 8 5 12 0xcb0fa4a8950a615e9597995323ac3fcfd5a1bd9737043922832223be92444cb41ea27d3c9150da8aa44454ee454fa791c2e52bd1a2bc7ad450f8cc342be2a0caad7291510e6520e8d40887234cb4aae41024abac4abe441d2a2ab951a1eaf949cf21f353968792a4969c44a95496c1d7a21e8107a9c4869510e4b48254d2d0734aa64aaf90fe464e24664a86c1cca20496cfc98a6a15e8d9c8f92b727a4e0c328f946865152f515a519bd0e2a8f)
(br 92
(k 7 5 11 0x398ad54a1ca30a5779e421c779c55a116795281fe0ea308737ab4898a398a94d36507ea9445ab42a5d69189d4c388a33188f2bd02548af15e65838790cb3152cbc11ea9758eb898a53ca3404551cad073c92d44c8146851a0443cc4ca95)
(k 8 5 14 0x8390732a3c8c9de7d1f21e46541caa9510e2a7194088d0e55e8a3868bd8c9c48ca0e145f246bd51e2228d4aaa4245062f4cb3e91112f9388ab2dde792228d4a83ea64232ef3c92f43b2c3e4eea313226662950709f498a55323bd973732a94245f24bcfd1fa9121c8990f3e50f6928a323e44be5238d84289235121a21d4ae11c20b63f932697c88f12a7f7587f07f30a2caf52c847087f3e67e7587128c5290a9593cc42bc545f26310e7714a8aa2d22434a5708632275312a6906f31cbe636910d4894331886944e2436ca27ea898d6551c64ca3e51115e0de7172cc47c8f9445d7131de3f889a3d52a307f4d4719883f95c8f88a551aad)))
(k 8 5 12 0x2b42e65711162cb0f984996254ad2bc5c94556c2623130a2ac513af90909584d7e9612a6557c1c3c88124a795e88517a8ea1d523f489a3b291fab952847a7ea8a12cb4444250a57854a151f075882e60ea50fa1fcef2a55a20ea947a8c9992f849437a87f18e47cec1f58ea583ac51b1908f759254662225a957e85caa48aa22ad0713bdf2256f9978b0be6863bcb946622b11161556222c54d4384a1ab1a893d2a25494b2b7e8588a9479375c8b114b3356cae22954692b0e108fa4a46b17ac945c8a57cc44f30f))))))
(br 101
(br 99
(k 5 5 7 0x588b10f2a58cd2c4bd1612f828613ca957257c0e75196c14a7a1299c65626f)
(br 81
(k 7 5 10 0x52c72c649390d9f93f72bec10b0d458f99188b48d42127849c4a5a2c4e893c4e1b3f6497c91850c8cfb93bbc478526868f9f9233edde2748ac344561a829e449c618693ac93b8eb0855267e49c9ecfe1a235f28f142ef40ac47789fb949f87d30a2cbe2bf2723c7791efb3c84767e1f5165f1f68f22a7e88abed2393bbd42b9)
(k 8 5 12 0x1f6ef1193ee629d1422559213a2752aef7dab46484097c0ca7b4aa3df6b11722e45c90ab37e883ae459b242b4a183c665e2325c96f3f41966ef9308b90ca5691d42573378aa847a8959c84a9950a2247abe55ac977886ab4999ba5c8a5192858991c1a50efb9fa2c82840a149164894a9442522a10751dcbe42a76320e693a7464a9644d3a10b23212388856e9929d9f97d5a414508a18488ca85f623452986be6f05f4688d2cce550a4482842632828e5236967dcbcbe1dc9547a75721cc5c8838cacc1cd093d4be8110d9d9f224e3291a8108d9fc34be13f9da4e9508218c867da051e85119214489f63d4859fa04be0437d9427147a7562eb)))
(br 117
(k 8 5 12 0x12f2a47cab44a837932a912a7f94c1c4551a455522a64a0fa7f1baa94c86511e632a452ccb1356abc10265b08516268150846a255e3ec54a264aa3c4592a2551395a755aa32222743ec92c14ce9a916a73883ea6464ab49aaccfe2b47d9baa754af48ca0a2a54e22aaf11522a952a55e8f88812b1588a34478254fe6512a8d57bed5a254dd1535111620d4d4089154c641bc8aac5424e60ab3838b11fc8aa2c8893144646950e281095af9091032725e3bd2e3212a8f15e47c64389fdf6791ca15d52cb18cd7e0a23c5898c8caa5f607b8c92f95bee4a1622c5f6731252faa41d4f614b39b94a92f91f1983a8546b9)
(br 125
(br 95
(br 81
(k 8 5 12 0x1192e44abf45c8f63e44e89d4c9dc813292121a5c9ec4688d649726530ce4568fd102869a44a9025710d72a34ca3da14284b97290d4a8a1408b0ae4204fea13d8a1143617c8712e2c91169aa851b150f99c8e18693a2b41fd421cd5b294345086938a74ee28426489328f72112550c5502242a8be4929eb151c28ac352a454509c2952da53672253618aa05734b0990694ca745684bed7354ec34ee24a8ad2c27e61989c30d25e52df21943c9ccf63f62b294a8929427b0b93d8b99cd94508a144cbc2847192be50327)
(k 8 5 13 0x7b5c82e4f6fd8aa84929c25ca424350a434b950e2aad0e1729250dae55887cab41b5f28f4e8a12beb11f258a642529522a8d50bf428532264f6ad3fc9c868a9c44e62231512a36895889ecfe1cd3f163150953da648a91a2e4953dbf4256da4ca2d4212b0d1ca7304ca54f67f0f62561a1ed328b5682527156be53b0f15a47899254d223d623f45e92a8f0f67cce5151722e502204c930a2b3f2864855a1ec4fcf6ad0f70770d2c4a93a5887b2f48983da049592c35321edfa17a7b0f67ca6b31048686bd3d9f35156c9caa2e427572368b940a3c3ea643d87b8988c9ec7cc5516ad12d22b3f8387c90d58c551e953f87ad2d1122243ca5c5516b90c9254e68f14b22ab9458f54aab51aaf))
(br 92
(k 8 5 11 0x917e8b1195515686eab43765ea9879cc1ec46aa5fa21c1cd432f87a2c41516274e11027f0f240a369611a77c56222f4a907f58af683088af495399e4254e68d4791510327088cfd131322229cbc44a0e41d1e957e8bd22c6eaa49391a22511549747e9310f69d93c4c2251a9556abc77895b28815888107ec550e389867e21c4a971a69c2af0e28a9024a9fe961525f12529f2d838b18a9fc1f50222b4bb29319788158c9c07d8ad24a62c4309ee322444a9631583cfd4212a5f2bc83a2a4a858c55027f057cc498a752a1de471c503271628a94b10e2bc8a614583fa84614a8892bcb29627f40cfccaa3)
(k 8 5 12 0x2dcfe1e09f9217ca54cf0f45ab44a9f219446c549d13b27478fe2041967f610912b67e2b53b0d58a8c83881448b13f4469b42c51a8111a2362aa94788b112fd1073e92110512458dd54cbd3211a650571fb1346a2444a2d4608d978dd30a2a8b0a7454d6a956abc5a64a56a1a729254bcc95485b4aa8f24b0d07bb690d07938be6a22c4929e5ca7325e3e56d389c25461a29452c648c9543c9c49fb86a6670dd394f911938ac51e3741565a54dca8f39896c84cea98788cc14464cafd1f2295299087b50dc20a99ba14dd889110a997ca5fb0f458a9a5458c54989f2265632707e9e68612b113f4a5a987358b84434fa43486cc4ca1cd15888e183873255fa3742654e6e9aca59430e6a1d464f130dd39a555a5508f44858a3dba3848f112454f9649ba7356aa55ebd)))
(br 89
(k 8 5 13 0x4cc52d5f20a6f12d3dafd8e2673b13225ac7b58c752d2d5f071923d8c954a860b93599c9a8b67b18f439d8e94944a64b3517263d0e970f25a1651735f70bf41c47ea14de254fec90c94b6620e14c9627d0b1369c64a324949fc4249964b84fd4aafd8e2c49496254d2940b743f45452910a53a05fa8b97b2418e1a4e88cca4454159ee524ebf5160ad28509949ecfebf0b174929389521c497b244e92abf7eb1c0a5a19fca97491107f3da85fab987cac25e465de3bdbab90ef7e90d97b2441d8742afc435920c21860e6eae4fe4ec83d2c41d05224e2275fa855fcfd162b4569fc3bcb96e9076483f972dd10918d5abfae8b90bf568dd749fe96611ba41d0d64aa55f13)
(k 8 5 12 0x1272767f24e4255f231070e27b709621fd5f4b232398652543dc953b8388390784cac7b3be46a104261b3f2f8a920e954784e9054961a5f1f28f5888388d44a0444a2d5ec92422850d4590720ef92044090a41e973b11a2e48d8288d1faf9a594b2342e88d8697d0a8b328fd41c0509fd3af97e82e52a424516128d40e1c4b4a12e52a515027f83d2c88a62495f3279587727ee514b4fdcb234644a909409079f89523292a064ea10fdae93b9f92d2a22049583c249fbf6960a12ea542bcfa8193ae4f6bf)))))))
(br 145
(br 99
(br 131
(br 101
(k 7 5 10 0x14b02550593a75724b4506c623693275895c9692a254968e18292a9d5c925214272593294996c1411ec620ab908e654e8829465a8d58d7c25c308709e52ea55c8794b41c632855884a92d52ae42c68d9ca12b1af9bc266796e8792352a5995f21319071a4a334b1113c8889e52e5ac4692f634ec9d724cc82ac44cd4a2935158c64df2f)
(br 93
(k 8 5 11 0x85132374f2a52cc1532d14b273b8a5328a938ae44d9096e8a94151a9512a2e54a4685c9e431a34e2294b308d3d8e2b908d5487b528711e5093ba547f0f0bda5a1214d589d251264ae2944cc14828a96e859c7692e907da487d9297225ce2b11ba1f56246a56be7f0429fc3950a454187d4664a23424e858292d425327f4a888ba40fe994acc519233253883e91d190ea1ca473e9c40fe953d895c948d38ac572bf)
(k 8 5 11 0x2a61e99cec10d38a75ca1bd0a434a191d87ba6ab4b0b12a49b7486f12f413e887a673b0f7708e123285a08a974d2d064144b85d37875232e55fa745165ea90829cb4b3da56b138d24137331cb19328b109d5fa6c5fa722950b1917e2fc974cb84fa464f705d4ec141ecdeb107b1c32b5889b136650574dcad3abf38c942d82c4c254cec378713ead74b4184ae5e5b20ae94bae40e51fd7e71708175c2bf3085fa6c326a299dad0a25e3fb255295)))
(k 8 5 14 0xa9146214bd0a99091aa59ea2410b3b9089b5eb746589b53da7151362c4f65ac28a6c49cf6b1748b15191113799ba44e92164cbc3267e7b59874a5c4fd0a45545464772629524e9e9f5a61dc989c3330ee70cfc238ee911498a9f51ab122a1dc8d1d29d4bae5970d135545ba3849b928dd849d24949b888b128ce90ea29c95ac64a04e5bb3f95afd470524a4f41ed62bf0f6899d81fddea523292925273371e93d5565ea94dc45a6f72424d479376124ac7cd54424e24252abb8683da6d1d12b5883dac50a1ee9f050854753626c3e92215f054dd2d393daccbb9289b286dd286b30b314ad36e972166b984cac2cd3610abd2cd4f82c96222861dc8ad56560e2bf0de2097f5b3dac40a29bb58909232b075978a29b7baa44edde256a997909a1acc4364e26c599634384aedd30f))
(br 92
(br 119
(k 7 5 11 0x3e9bb0d08a92f0f3ddd2b312e22a86c9c88a32f70a0c55118991912e9c859a2c45eeaf5692724f152664c527205623744e9cab186cbc7289898cca8ace44a952254af5d62a1cc9c92aaf7bc4546fb25e25e6693a222c49392aa38a874a34a31220f73f728e18aa5e1acb)
(br 131
(k 8 5 12 0x494cb2a2af9c2a316257d4d5f94d879514245f9298483ad461f6146aec3f88d24a1c65b0f5daa44b8afa98a8aa5222555117e6393897095a987548c9c414814bcbd9612b090958495e6312a771111de0b1915a1dcf62fd1a15b0f9288ec3c7497f453a8af0b11dcf68d4ad45770d0ad4b95ebd2561ec70cad7e578389cc204e2939fc93a5c1babc0fe6358a8df60ee15a524ef2f09d3bc64e21bdc2972125e489c264e7f659390feb115a54851cb4ff4143458a12a29190b193d14ca63082a84979795f1627155cfe77157a1a5e86cad76e515e072ac6be3a50da59ee7f296af0fe1fca9a58589c5770f418879fc43cff4b21ea9058d7c52d2c94c24febb5085487f6592f0b63785b0b66f8ea5e5d2c4e29d0d24cdc24bd2b389f52eb3)
(br 135
(k 6 5 8 0x2a22c51abb24ebd1433facc2a2dd54a224461211146a5576ad212549512a61a177531763d8456c349a19fc95aa566e9)
(br 123
(k 6 5 9 0x2bc516a61533f9285f8a2d56a6bd888af17e9995ebd8cbec4465ee91057085283ac4d4214b136ecfd521532504bafe4b1309792850e732b82ac5caa3)
(br 125
(k 8 5 12 0x97a32eb0bd4bcfc162bb8a82ee228d8683ea5c12f93954e19fabd7a4446f0fe4fd5f13119938a8c9cde4fd5f2f548571626f10d13337c650f2f0fe5d8ae232bb99afc9c846682465c2bf0bd8ccbd139fabdcaad08d4a854e0b4f12e1bc569c43c98d772f151526260bebb25e5f3f72b2c6e8ea25a8a90586cd52a4548aa333f125a091917675979251772f40cd450cfe97902b17286913fa09fc86a22465112fcbd52a3)
(k 8 5 10 0xe159aeca2c9c1667f5dba4274e59383790d46aee5ecb0bf3a85f9d43862b2b4a8509632f72a8c7489facc1667197ba41d65e2352a50dcaad5d87f12797c34524989c43ea2a206a31997b9546284b11bc49d762beab905939c52f2f0b1584fe444874bcfd970912a0fee5a78b111972a867e2f622234b3941a48a487132d035f8cb94bd97858c349f8ef1906ec461a14b286332f72a8c4e4fe13937ac66a4ae1a040cbe32a172b2e0aeb))))))
(br 101
(br 119
(k 8 5 11 0x4ec349287d121979d29d86ccc5192128d3a27e973ec4b895484e55183fa4b3f7cca62a28cf98883da544544cc44afc867e4549e8698accd0e9724e49c0d35f48cfd2e4549ac9c9546a8c25e2218d199092719c7f2c249e6a77519211ed2ad386ab47d8fb1d29d22a235d3638688124e05f24c9c8146c35462c292c544a8511e42889543cfd0a4847d25e9f90f458a85713a88cec214c61f4f218ebb4d93c35a6b1)
(br 89
(k 5 5 7 0x4648752c4355797870a844ba667ebb266434a121ae13797621c94929a795f8caecff07)
(br 93
(k 7 5 11 0x1d709107568286c3214267e0fefb729072852a3ac6ec84e51f641d420eefb37d3caf292123753b7c8232fb9f97c3292b75a0e44c41e274572883c249a94384cfdf27f50a042352e49e26465f634c7d9bd6244446c4c488993fbec7d8493b838994d3408fb97889bec761f6195d6873fac67f0d)
(k 8 5 14 0x2747aa133775884832a04c6eb0eb7dc4e427f067428eb3f86988989588cfcfe8740be469883c24eb03ed45094a84f4cb07184ef273f84e9dcd3978770eefb042b4d0e0ca46a1502eb11a21c811ba46a55d649c4aa144089575a1df67f9fc341d7093f88392744e427f9488487dc4e427f4e8971d67f2123fa7f297c812f273fbec4967e57e3228454e7e9794313848a112f89a5e0e9d7294b226648908e351329092e88d1457099563270972364ee5065938d3235d6951a641d2e6f1132564e6984cc9d2f2f192384389c2774b94d25421492124fe8d75897070a547cb248225d327f7dcfe1aad))))
(br 93
(br 131
(k 8 5 12 0x12f3188d3bbe41c4ca23446ac40375f38a8492d04ee0cf2f95b944253d72838ac4f92129ea4ae53b8f9143095996309984afe5681057d425fa66575984aafc3c871468a922646d06a30f958a94b4a294add29e2be662444a91a718785999448a96baad17f4305f21e77c780e24ccb52b6727a26d4b0f2bc9df32912f4252217e46ab66228a4c6c72f2bc4c65e2f54d848a6c24af67318ad2c45484b97d62e53b854a3456b942bd062c692631dc2fd1a24448aa4bd9787958ccc5e8a4a1563098c84abe4879c45992a35043cc6124c4b312a254ca46c25275f95e106572761e67a7f12a56a6c4ccee7115a20d0a4ece28d87ac43b95e3a495494af87aa6a30d)
(br 135
(k 7 5 9 0x2a44a884c4d2550a645083992ea184ba4254d3508b392841562dd4962212e7134dd27b1d27c925212ad166e91f870c4459c9459ba4f72910e7088ea12b107126d63272a65e2265495e1633584cbd5a25f090874a8f6162955685154b4c2b4ee426a6ab834d63053dd45d30d)
(br 125
(k 8 5 12 0x8c87d3cac44daa486872c4c549630d9f84d9627104dabcf25fa56221374a89395d42631274aa6c2fce254c4c1d52b4d89b3e89b9e52b111622c64e54c365e9925e415ca4555220a57d1592a850249c455114a8f9509533f9492f1748111aa986a8c5ea2a1de262bc8a913a8888b757a5799c4862a5e9966e11588c84a315e9cc9c4963249492b94a0a4a951f62a5852524b1932cfe5253caf095244af3f1132a2eb9fc9446545999199089593cbe1aad)
(k 8 5 11 0x12f08d72872a852aa321a2565a2a642af43bc364f1124e14b2797ba44fd467485fc9c7090e4552a5e9033fa193f21b271022cdd221d6221a755690d17e8117e954c9c49b898d15ca86a365f0903bc36224ec991ba4ac4488c367e212a11526e89950d14469458a9522b4bd0e29993c365ef9095a560a26af90a126a999fc164a12b4acfca90dd3e69e7308d8290592a322c5ba8124e20c712629546820c952328758cfe0b0d8886ec251326caf2129285e8f9ab9de262842355a6ec25059590513313494dd40d14485454d88d136bd1362852a9984cde5eeb))))
(br 95
(br 81
(k 8 5 12 0x25705222f913a4d5159284ec950215a86d4535222585358acfc4e90d9ac9df243449515949c4414e22327140a74ab93d82a85ca22b3f22a7cc9c888a1cfe2b770d28acd449d159a89d42c352afb1253293a1d484ab4485f69d3b89d92794ab449e52a125224f29569324d493bed3a770909cc9fc5497cd41f67b275092727741135a5cad3a817c886d5c44cfc4351226b29389dc4966a41e9624a9729673a2a8449439a847d958afa5f2b3ba75ca484174e641492b85927b0f79a89acaec29d22292aba2132b83a4f2922213288c9c9aa4e8197c352b13)
(k 8 5 16 0x2524e4ae27257958851399484653a94ce4e22be9d428a4ce5d3634d8329427b17ae90f624ab12868a1f29b4ec1e961294d94c1c6528787895a4a1c52b56cd446657130e295bdc06b4ea1b4b8c886d2dc3074b844d251fe96810c311276103392626d09587a0e614d9c299061374d61fc8a841ea2551fe970d3dab55eb327e1ee7b13342c35620a1959cc2f499d4d3a24a4c533a9b94f9509c43944baf53a49e1a85838869427f1ea3d61a49d42972661fc99a04bd24e959fabd322549722a1fdf32712f33121058b8667254b89292b3f57c3489899a5cee10a9583a7417a979990d1de4e44c7707b94a543d871071a9c468abd7b9cd5afb142889d23e51d1f2f51f23e5eb614e92515a9287495b2bb58fc929ee521ec9da56ad8692b2744d92b27457430e9409ec74a84959298487f213370ee42656735eab5eed3))
(br 94
(br 131
(k 5 5 9 0x4953a57bec325438784a962a1c3cfe52ca9a1a5689d9cc643dd92e15793315e3fd2c58b852eb3)
(br 116
(k 5 5 8 0x205098681ba05ee294f74e884c343690f4248540bdcfe222f73bd312563de6a0c6f78cc252eb3)
(br 86
(k 8 5 12 0x26c9c8fba09130611fcf6f73eea6af0899acc297012eb14bda6f70e14bbee224bc7f13297a5c7dabe264bc9709797b4c4bc4c309799abae133711125f0922684cddd62a677c446e8639b817e572f7ba1f0969897bdca292993bbc28aef7ba324862a9b02a74588bdc4a64f1377abdf6731a609758bbe661ee1e2c458bec2c5370fa98f975844952af1de4cdf62bdd69734e2208cc252eb327e57bec58858a6dded310987897898af7d8b1058c9d36ef69d4e5f0d)
(br 136
(k 8 5 11 0x1133dc709533e5eea70ef3dd6669ac412577d154e73097598b31eefb538929c49558a04899f614ef914eb175c34328d34d9ba15291929312a725a28d324af79b8a93bd27868d32a29724aaa87da9c7dd3c494faafa29cc5495175a4f0d7c8d3272af25c8989b7d87bc968a7304dabe669392b4fc53c9dd70d58a6429d2e579391a690a5c9ce2eee12157bec9cbdc92d14598d325dde2ccfe1cb194955f5324a3747934c53a5c92966afa9cbd0228a9b10f9591377a9c3dddeaf39827ee157bec4b9a6eb09b58a2675c9e1a7b)
(k 7 5 13 0xa79bc2a3377bac415eb17d89f9edd70d04bac475be43aea3539f8710fe38a049d1de579cdef1304d89b37d4c48c36a2091a8c35630f0816e857b752526ec61632b6986ed15277d88116257b7452869abc39a6ea32575890d8d2587877a5c4dd2e57bec54bae261e43ccdc255d73121e7593769b76120ef4bacc49d2e1533f57bee1b2f)))))
(k 8 5 12 0xfb226ef226a9136375532f2262bc86c761e0a986c3c43cef86a5c3a936af97acc5493a2361a3f83ec46c4d128157a8c829f21fea649e1a54d0d5784a87b7b838d7e967f1134cabc99a1e2b8afc3e57290fe1fc67879254155f0d59c1c44df6495de3dc84bac57bec57c4c77966212952ccfe1eeb3579966e3ec54cfea315e3f893bee82284a7a1f2b4690f44caea920e0c27b7b90729641e7353578839fc1ee26af2bacc4ae1e2a457c9d2589bbe52113509d4839254a61e51a5438525878af83a26a91272bdf689bbd3a2a454acc2c5a6ef0a2cfd4657bec84877a1d6225c3bc9e63130b1699f68a89b87c94578af93895a5c879fcaf59c1e1aad)))))))
(br 151
(br 125
(br 92
(br 84
(k 7 5 13 0x8714b2b1ba11699a5c1c6a2dd92ab472942fd1022832951912034d552e0a2716e875c9d3fa0c9492953398bd6eca55b1312e51c341a5ca0af56946979f8a3528a507557ab49aa8dd7191ca0ad4886f18e82e58c8e58688f0ea5309597542bb14aa392c1c1412cab4a54b8af41cdf11)
(br 119
(k 7 5 10 0x2755add1ba2f55a9715b2712ea4a62fd1624a931449352c55b0d0e6458812662b4a530a2d964b53f4cc52902b151832c3a8f35da6a95760bd9fb9451996a51025894a2f66a204bd15b35296d3334bc6437546374e61e4dd5d8bb3dcaf11)
(k 8 5 13 0x5447e8fd5dc3c5190f2c4fd5dc4446a222356229c6ea8dee464750f61630583a355e0c7271768d4a9072633520a1be2298c65170d1358792e1cc1130f21e6156a2c2255a975f8aed34938912255afd13139889a23317e9074fe4e5557af4578795d889ab4795367e32cad1770727e24458a061b4d27e938974cd0f35318b10975fc944b8eb39d4475ca449eaa49e53311121bd5b0d0734a55b0f0bb2873f0ba508bb5898e4f0738850cc4438877bd445084b60e730ad0e2bfa9a5ea30f0fa0715fa5ea21432728c43aec45a764eabe63137e89122c32a04528890df07569141ed3a25d2215f3f1468740848a74871537b8af40a5c5690e614591c568bb23cb625d071ef311464b8815da6b3f4398c39907458730ad37a2d961162bcc54e26735518751319aa8c75ab576274319165260a28c51c14b7074b9c632e5)))
(br 94
(br 134
(k 8 5 13 0x26b1311942c1c4d47da4a32b11de26caac660e5353f1df1914e34c6ed3e96a2a0441e9622442d354e71b08429f45260f195890714f3f88bdc496da1362163307c08c93768a2b4839baf70ba4fcbebb388971df190e24660f81488214fb49465620d36e8d39fc953d32213707b6d16233324a448bb3895a0853ed25620e2bb15ad30aaaf1a65395f6d1de9d98c9c2fd321dd19073478af98a6ca49311cd5ed30af4d94cf610aa70d3a2abc8caa51222434e6ead0ad699f52e2a4214fa9b15e2ed5969c45bb21)
(br 140
(k 7 5 12 0x1f4e33f136fd07d928a938c1c14b3314a53bdd0a5b4a554890cc5075d96d15f31055538e67b8a569a14698af8392152aa498aeea68f0975394a292af25d110bb40a3cfa24a2eea6394e6915682ee0ead07ba7f2583aa4e32927e29458bbd364c4a9c1c83afce29d)
(br 136
(k 8 5 13 0x42a9c2be6ed30857b842bdd4aef0a21450aa9176428f777a5415ef939852a65763dd0a2ec4dbddde21425c859b9cc398f28f698bb2145dbbd2a2141ccf2bb0f942a9c83922a938c947b8bb0f7aaa447a2bc30a5c5790a34c69abd2f3732907112a90d34493f41dee85478f93ac75a147e89bcac9e87ccded35387d54a98194e35375d14e6ad2aa032a2da753a288f9f8568af4dd15d73124a4fd5a1cc47873a8a141cc9111eb1a888f96aecaf4d8bb7784ace626c899ea42194a596cdc3995556ca457933428ad5da3da6dd)
(k 8 5 12 0x7d374a50c992a641d69b586569393f5842453ab199898bac2e8af58aa4a5bf6a7071224a84f4dda8cb42c44a8952c8730f2eb38db6a3251764d4896e83c9c4a50ad6ed664b21a98a89fb2d1d6958a1858a46a759095a992f6da8c9452834dd7254c85dbaca50ac974e657b755b219b86d07b136eba89c45da7a49c4ace751aa93f1d65dd464a9505d14a95484c2494aad4c729cd221167b554e2ad0ad388a9d664a90b76530f15e25b615d9292bc388dd54aecba18ca90dd588f95f9c4e6176ef0655d97e712243e457afea295374113454a64f314c8bf494554bb2fd2a29caf44cc5fa4dc75842ac51f251d64fe4e23c5d95e737ecc42be826e838ccc989f32739ca55b13))))
(br 93
(br 134
(k 7 5 10 0x2bc72a349292232e33071274c4e24c4ef49d22f911a2352a0ee39a4495116445a6717c89183869a1c4fd47216eaa47789b489053bcfa21d050e24a96da68a32360a819f840c144da655e098c650a4a85f374facb2b5a64c5cab1)
(br 74
(k 7 5 11 0x5f875cac3ae565787a22990a1b6d34194a1879523750569c8441622243053286e9f542811d623cfd95a261e46ecae222646ec444dc1643370f20eea31decba088d53e5632d31484ca44d2105595c4489a621bb2b9ba426110f21f07328d36e9c55a2568f11edd11e2ca228d54854c1c939df1327a34ca99297334d3d1d72539c3d4329)
(k 8 5 13 0x146770e53bd967d0cb7c8cb908ef9b994205ba72899778a6bbc7c9dc65919a6a0a81a98dd9bac411ef9698eb41e32204486b249442d062683a3dbaa9032b96620e2cb17efd0e5988dd2a64b5f3a85f8a2d8531329c5324cc8b06538a4eef948fd0a57ca661e4a4256717283a9755325838cb0750713ab96628f13f196a577ca63232ca2865c651ae582a846ea224ae0e295111baa93be6e41c43c4c8894d7cbbc41e62484f97791941dca771119ba424382a9bd32a94791944c49656495baa90ef22caf49e260e36d2961ef921f210cb5286112e7189b9652ad)))
(br 95
(k 8 5 13 0x4443f445c1ea620e732b6530f13a2654227425cca13a9987a3271568142733d913534a434d25a684794661146859fc15114ac844fd4593850ca412ef558840a5c8b50a64589352ab2938ab61e0e725132952b62213a4ccd456828cee9d4ca532789be42c90713f98c4c41e623ec6546464428ee4fd2728a89899445144aca4b6466426122611357e323e433459453a4c493c4c4b8fb0f949c55a2bd0f24b0705134d3aad588a323283a746111969c9c41c5138838c1d02971a624f07414fa119a5dbc5bce32149e622049398d050f993c4e8a7350b941eb294089b4c8994e89520e98a347ca421cc4adae629d5188887322e268d1214ab4c1de4a4fc774a91324f2572a236b568839cc3c9ca97107414e68d13f2f897394c61f51a8107b398994aa6c4289556b4d630d)
(br 100
(k 8 5 14 0x28e4ef912b39aa41516e92b2b5489d7c87caa54f0f1d69f927778cb2673b7cc4c7b8899f889a3d0754c64265524a52a132a953877cfc54a3e33210994588b448a310e8b7c8519dc45973779cc275df3f09551a26420aa38a8c1bd3a4ac9d3b8d3459ce630d0a93992113af9568938a951c960e4d4398a951c96261c42151e2d843a75a6ef8c847c860a2a4ad10532d3a730ef0be7365bdc2547ca0490a326d65b4c2b4a93b88d11a8f40a8e1ab10fa2660e03cc84e69924b07a987b2736120eb10654691223cfa619f84d91e7d086c9e4b3b1d46d7c894ab48d0869f2555691a734586ea64235ea8f13fa088b24a7590ab552af)
(k 8 5 11 0x12e9fbe48992710e25ce31994b941ee77399a6518174e2774bc348ca1a4684690d8ca2e6646422c15e63538cb949a82c87530a2e330d7b919435a66f13f3d92e132973e5224fc979084bcfc25ed210e4b9967ef788852da47b9272bd342753b99cfe32ef0ca24e733ad3a889354449989f99622a326ed37c84c672f7043a75a629547197789c9ba8113b41c7940a14234be54c2f85f489ddee731ee49cee2150726add40a8c464da6e86d4c64e4f66e10a5f2436114d93cf44d67f1940b4e1ab1))))))
(br 137
(br 95
(k 8 5 12 0x10d2129d13784a6a8c89a9c4fdae83788e9d13afd1021bc82a32474e9c50a464fd13738a1aad8aa2c4ac4eab4e20e2850e29d8c92b1424ace2284459c4ba9d7ea5c2b5163f4f6af129848fd9f84291599cec2e656fd13fb091545c240758c87555ce2815c839d4425e7e8150c15ca4a53515749e5341099a2b75f222c4cc9c255ba88909275028d86a8c1f66e2843da557214459cdc86859bf66e610b39ba4e991f23e6a68cac42b4fd0fa3a8b182d8dca4161ab92a86d1ec3d9dc2b61e57142568414a9bf4e6a10e694ab6c6e507350850ca55af90b1409059ac351a43c4cc249b9374cbf498a1294949464b2c2502b31621ccad16695ac68a22c45c65720a2cc4e6a120e9889743ae5fa21e12e51ba3741ce3aa124ead87be4e2bb)
(br 93
(br 134
(k 6 5 8 0x2a4b09c42c49146ab44d4e21d51b0909fac42233f58dcdde43c47874cccde87d8552dd088ac51b05)
(k 8 5 14 0x3bd7ae90fd729293f5deb908ba896623d1a1cc39a3d524d44b89fa56c23a4eeef84826a18d44a23527b537e84c95ab32341bcad5991595bf66ea11665491a39459a84b63948d4b88acdca99522e566455d26f234977e846ae428ca89c572e50e60e28f72951598b35688d32d72750b938a1cbd84c64235522cc545532b94895c94549cd72165599c43988f3aa36122e411e549d52a8d1093a9374c8954b55217c6f077a9a04378bab959a85fa0e7292521d4e63ca54425fa21271478a994a85f30f15243caf95187aa65641c94ab41731938acc39a520eaa30eea1409534a52aef0972b5debd848bd2e67123a5ed14a1aa23bebb290bd478bda2c245465221d2956c3df2dd0bd478729f4914457217b191193e8a52e5ca2e45cac5666f1961ec579cd7add2a829572fd1dc0cb095085b58a3c4a8771bc8f20efd50b951b05))
(br 101
(k 7 5 10 0x56b2428572e506e2b41bd0ab3192274ad729cebe2cc4256259c1450be66eeb1027c9275ca8c1f28cab4839098cae40e28aa8632212a10c2124719bc1572eb37a2c325f24c49b9379abe483b94e20bea11092fa74aa92d84a0a4a484ab481135414be9d8c9c5660ee10f094b40eeeb4ec14e2e50e2b315a469bd7297)
(k 8 5 14 0xe51cab107b7791541c3e8f67ea0f1911972c14b6a106a116ba22aef8690754b7412b84c64fd729330dd22a5184cac8726696a1b2977a5c6e93a3f55229c9d0fd50aa4b608ac6666232673a44a8a58a895549be1ea145874b755e22c379f42d8839c45d4ebf4959054eba52eb3047aa55e1192ea856604ba8e32e52ce1212e4f53525d46e527eb382bac4350a4595e2148cabdba4352b10256856c265613a41e1e8523c6484a5a1f3339dbbc1861e4e919212e940972fd4b8ad4144a95a2b4dd54abdd6bd1f22b55213584a2caf151459d68523222caf56c542f4e221ebd2a53329071848851c43890aa9838a90e28516c4662a215528b0873888744a5c153538c912af7ea041b4ef4b95222a97162ef21ea956c356621b5f11245abc4351e2255e4345690d8aabd16252714a90d10d8aa568f5496c428eb21aa956a5d46c9))))
(br 117
(br 92
(k 7 5 12 0x232ad10f9fc448797a46871169929748aa341748f92a2aa10a5a8e4a8ab75522441bc9f8971bcba8a9c542b30bb598b33186328e7618c33acc3386f2c65f65d7ca35083794c3b87137b2cf2e58cc1c43d1a0eacb21e27e4bb2d0fafb963309196272e59390f9a8a3116a51422850361063ba88b3086f1dc63509244b8635793a5d0815089723d46711294b88a99cde22c9765ace3305)
(k 8 5 12 0x84b4c3884dc26429522a21e9d4dbe4369074aac443df2af023dea991213e53a3e4af47ab61e23caf2a626d1558cae0ea92aa41c548af83cfd020ee912a4549bc1855e12b0754a6652b3084a75ca394425ca9d2f86f26288be56225c90c14143291dc4a522714b8a112e9d2f89488738a5c6f83c6566cb050c660a26d2b0929029b4caccb2823d1a50cad2b0915a23ca14abe61e1366ea1f2908ca8652b311e4fd424a4948ef2b6eaa424aa14168ae583aec3264a414399625d9296ecac598d3828811cc95a421dd4994bdd37258783c9bb0f8482ce7add059a65bb290a94b93d27f2987895a6da7254c62242425cd3125a8a4224a75579961f37568dd2a74b15e2a6af1ee919493b0f0816e89d37d7c568ad64892a2a816eaa49485493a6f4dc9e0ebd))
(br 105
(br 119
(k 8 5 13 0x13331e4a4c622f92329488aac58e5252d17a4555b29a1c2419297b49f2909392f5623a49fc445689b0f6ada69112b67eb12922c6aa2c69b199dc34484a21d29b9d844cee222424ecb0ad3292ca5ca6c244952e57411d2e9fced17110a6ca4659379dc861a25e12c9568216233b276c9127a19252b4928814d95b3b8884e50ef906db09397c8874d95a584ad42cee1acb5881ee233b127848ad868ad152ae8a2c950d7cc46769b5ebdc295315d8ad17998d4d7a3e4dd132971214ca52449296eab4988509f3374cac456af6122c41528115329189091fb554caec54b1c464ad7e856b9612bd889092c484a22536f64a450a052e9faec58b1c588b1568f99caf62b2b)
(br 123
(k 8 5 12 0x42425c328b6524c4a6cf4a30d1198483d653315361a6f0949be129512b9d86107142cfcbe1bd2a4c41ce4b1109fa1eaa21ec24d9371b54d95c35f2b11318492b4ec53446cc5966f8684ae630d12b39c852a4855210d659bc2c2cb2b61a32ca98ccfc23a5f1b61a1bc5f1b69a4fe0b2b58b244ec4c842ba52528a3d3614d6eba40e3256ea6656256a31ba51a444a9256ec861a2862951e9b8892b111a19051f30d65838b2e3215c84cc41b60aa5958fc42438c65960ca8cb2ee61e4a5959bd62c7256448955892b24a1333d95c3d111161f4db195287d25627f119e852cbe8b2532b84ab52e26485038b7532a910a44439a1a4352588945528f1627c891434de15187a64425baad9ecad36bd)
(k 8 5 12 0x1252fc2a4b174b1c15aa15fa2c7c97e22b191630d5e82f4ce8f24a992947490d7caa58e9b115465fa7c8f986aec82888be66e0f24daf48a8715eb1e32112c70999095abf7a9211529d2c4ad86cec459f24fcf9548579027b142285033f1377e93227f2156a2d7e0dd39d4c82a2ca93e57626d1914a938bb7e8711bb098cd4c213191baad1d9352131945cdd7a22239a6a9b08f6e8dd3d94e3a563091122562a5389552bf4398f62a5d2f563d0c549154a9623a452888a926d9da12b16382648f7c9e41c5f2731297ec54374c7748dd13af94cac48a8dd84ab57e1f23e4dd4cac41f495828dd25536a516d5f8dd84ab57a132f90e94c909568b12b61a6f1d22f55a12ab12b61a5f05492a8d8a895212a17ca3d772b)))
(br 101
(br 131
(k 8 5 12 0x2ec3758f2b037522771ba7cac52b39976153bccec2757258846ae4b13cc14dd63d2c569661eec612243ace6620ab92b4172793d8ad31c43ace67193883293a86ae4435ee72ab51a97232518a128d72142715d8959ccb93e4508635cb94868a5235728b23845ae45cb94828ad25ab9728b922aad08b569945697245b96327121a22e7a415728d4b97c2b4b921b3315a8d4b8f921ac9045a461b1909b86ac4868e58cae5ee414b108292e535513cae54a5450d0429c6a34958c658e6f)
(k 8 5 13 0x50d664d498d0e6ea112738b244e85f56936dd18e52c7a88738a5ca69725f59c645c8e525c72d0e33112225896d1727598881075394be710849c51d27e59a4666ad2e52e12e1bd17192332111d8ca77310e246ac422e5612e489d632b364898cac4b884a62754ec643ca72205461dc26f354ccace6b16ec3418e6f18ea5a6839a4a236770d6e8970a5379194bd35722329d0e29714a4592e5f59c142e67624f430bb95cdc9b9f31550848a5c43c24428514a48e922ad2e456c252f3f45414d56c352f3b2222c4bb4553f1724fc9fab4ea9784cae3226e851ea9729ab10e610a4fcc2f7459194cc874bab4484b17b8970c20fa914baccb199c3592ef))
(br 93
(br 149
(br 135
(k 8 5 14 0x991c4509750d2921425d9ba325482a5425f4a8569f48ca225f1d27c9bc569437538a2c2b91e23ca10bedd54a333f0c7528dd0c76ea347ed4e723f6cb511432551a2bb155488f828379559ca2dfab911a3c915a1aa226c7913548c35f35913556850bf57e26efd0b39ec45214a8952b5725554926af9293073894d20a1c6bafd15a4abe6a62e42b4ba971211dcb956afc7c94a8d0997c87d17431a55faa114a508295f29b4c9e6ea48437553292321bb151429554905596876108d54c367e1c5110aaf91112a92983b7439a848393206539ca4e229a95508a6bf572bf1727c9e6a36d09bac499399198684f4b33e5faa1136790ea1c706435f28d14256b752a43486ac45e89b4ca56ca234a485f4cacd3f0854db760a4344cbe66b09)
(k 7 5 13 0x8ac2428c5e93d59521456bf630a3b2cfe12dd15a295155084bb1d462f45c8c725e62102a32b5bb6322b3f84c6486847ae62a4d8a1293257e9630ef4b25c5e86725250cfd525f04bd8ebe25e96254bf096e91117212aad6ec24a28b163c542286523c319f44158e73589420c695056d7e7e2b697155c93f13f4ad7c9f93f8ad542b8eb4b38a3463a6c94872dbd4229b4b5cbf57f07))
(k 8 5 12 0x1092123f683152920b39aab632212a10a574ae42b6a6bd4d5fa7c8911621c522ad2c24648ccd5630986c3ca58fd4b8f92aa9f87d1ce93290f21e64a2352a0f2e90f32538b1c1c5661c446a3d8eb987894d24928954969218caea5a710e21c692b15cb1ca49499287d1c55a454735092524f155cb957e2a2f94fc455525342a4e68f2fe8621ea50e987aa6a2c76e8bf50494af53f17e52c792821c55a3aafd72e50b15f8bf5989fa933b07987af4e2c78c894962dd03ca461e2cd7e9b042c256206363ac57f2711a25d7a12f4f88857d3d55307394885b6ab150e22f6928558c661b07))
(k 8 5 14 0x88bf51527e0c7094085b48b743a632245fa9721a2153a1c47e8ad2e0be21292a66524ebf417dfa5b6522f5024e9c516bf15a2a4ad9489c86f0be999ba2c508a716cd6817eb24849054a5d20ce9b26a4dc25320974ed445494aa72225fa55fac70a9748274e213a71359d2444ba972a219c9d2ea85fab9212545fa0bf38972fd081192712e5fb4b4b8fd12a1c4ee3f4dec922a92861255fa2c5111fb2538afd8e31c5090a9d192a90a15f8c9152c737a5410297648425428b25d7e25c23afc32552849bd8e7110509794a85fa28552b987c1c549294c8812457a5c9422e4c918e9b3b8912324355250ca94c88123246502855e8a95cb742155231c1c58f0f3bb243e877648e90fa072ca4813e9c4b6fd5ca5c7e4251918c4091923281428634bb7456885435520ea9722ceec921e435520c25b08b3b8a8c663a977eae4bef7)))))))
(br 131
(br 99
(k 8 5 12 0x10ac916210afd828a88fd429ad926f25a4952db1afc648589322bb857f3f1775f9fa54886b2486ac42c6926d388975cc3c5897211a95166b98285196d1e09512eb93f8afac4afae51b053767e2be2b9c416695125969c47b23838aa33f2bac57e11f7717e2a573410a947a343caee7b0e24c811b73a8ac57e57878478dd1e42c51542bd44a89b20caa3c9c4af0f038c6438946b92bafe66bb20a2544b82360a4152f5faba75721764b4f2222b6c344364f254b5075f11a0e24ea5b5f125a5cfd07195894112a28288c1432c641e52f4f52ae492a5a5255f8cac4decb)
(br 89
(k 8 5 15 0xfab91facb10d6584bac57232552eb0fd5c8b12749ca1464aa5d74f09d4b59612ba0aaf290e26592e8287d504b116319a48cb1624bd5dcab95d8282cb94c14c92a464820ab186ce59621ab15cc65d613a5d17252632bb10d7288cb9494d46724665aeba78548874bbf45c89710e21d42cb8984e906cb14a1f62ab913a5958c64255195e8348eb589c45d9ed73051d64348730b267e7f1137e89fc4ce9226978c93f3ae0a41494c4d92af142226f93288ca0e1a2824bcac41441ba5fa44e33292330d5e871254a5c4c388a12f6264a91532ca42a52b0d648952268b256475fa22aa154ba42eac21bc37955fa29ea13f9ec0fe7d588524bb1311da8ac5ca3f5292c60a715cc3c4a50da890d8c8e12525461abb1763f9291175338c3e5622c99d145090f5e915293192e9c32902b4b6970b6853f8ad0e2972ae858ca7626bf)
(br 93
(br 134
(k 7 5 11 0x17e95ac42567e4690f19c4ad628e9c5baa921e4442b8bf123631ca579cac60b27025656b1aa88f12b4aaa4aaccdba474630f994ccc2e42555a58a34ae23f072b878af0af3f82d443a5578e8bf43d622b4bfb38569525715a54c7432ce25e8cb17e122854195cc6b19f85495d1719)
(k 8 5 13 0x3952b1f23945d50afc5fb742357e8783fc3e8213f30d057a2270f12750afc6e9135fe2df21ba50be45f87187cac6e8bf9585fd845fb767f8b4083ca2c2a31345be45f8569c4bf2a31387cacac85fbd5251f256552dd9ccfcaf291629389cc657a12a8354892d84236c25897b050a13884da86c30f142369514b5294aafe568f1411753f2d83f93916111a93d0543652dd7e0a2c445686a8cb49ec9d7e1627f15a58a34588bf309761e4e46e92d5061f2b548a91fa4759649e7ea79fc7e92b22cfa971fa2be7f95a4f0515ea5843a2c4394741b0c6425757a195f938a08eb618cafdcab9))
(br 101
(k 8 5 11 0x1f64bbe428489c65ca9d0c97b8a99948d11719324fe2968d3248e92246464bdeae4650e7f9fc34758a14e83fd45f20c938832c9c9c9932b4a9fc3ac67408c912532992951f6873fcfe1ab10de08730a321f49525c9d12ab1829fc1d4fe3dd4b2c51a8ccfe1a244971194ba1c50a8c2b452ce5161148e8d2709652e2a697a79bc568eb9c8ad1429d9392527293c151934893c663a23af7a78591471d23a879f9fdcab9)
(br 117
(k 6 5 9 0x4fd1ea91ba04abee7e571427d8a125cfb95d7cfe2c450a54a947ae41d51520a8b8c851c65ca0eb2512a8f549922c57aaf)
(br 137
(k 6 5 7 0x1050973faa44fe2a4152e57b9423caf7c88f54b2442894d5e2a25df225d151054650a9d22a22c4a916e1a5ae5cabf)
(k 8 5 12 0xa18790f8aca4929190e14bc96c24956210a93c942b4ba14341b0c653ae52222b52d137298792993be4408950fa4aa0546116e10429ecca22af546a555a24b5324aaf90f3f11e4bccd630d0a39492509d3f88d51ac48a8e19288d0ca23cfa3b30abc58a561a1eb2724f257c89d19c589fc12a7f8692b11a8688d58cfd1ea322a495ba3dd5aaf54b24af91e54c2dcae1e4344661a8b25cb15f9251169fca454a4ef9117770ad708a9a988c9c30d459bd5ebd2964a55a030a555a6f20a7b88f9989ea62b67e414948229952aad458bd26652c61a9a7eaf061a084398458a061a1ec9fc549f86156d05ca7f031ab5ca1ca38c650e971ca274e250c4e9c65a8b5f91522b771ba454810f295ae9630d13f8c941929412c4c64652e063aba7e2bc81a5c662ae5034a3c2850e7fa0aa546b9)))))))
(br 135
(br 116
(k 8 5 12 0xdd1bac72fc1427b7eae4908ef308abcad73131de598ef0818cace261b4b32545ccb477a2a2cc5d8e8b30b937cacf68b508bd12a162c78a9435985c87b50bf5162949b3ccae0a0b358b1c454a9478b163cadea2c4299053bd193dacc2a517150a65bd1e2c458d862682b761abb0be4795213794a95de23e4223add22aad10e23a714547e474f6b1868f515a4547b58c357e0ce2b88d242f52d9212328ea15ba1c5218aaa42fe4e8aac58ed3)
(br 126
(k 8 5 11 0x12722719087779a62a626ad14e2a67b8291d15e7b15e464ce22a6732cde26b30f24a50e22693cdc34d1f49568872a627567138caf49ea0a232bd1534195226e8b50a04285f28f8987b0a19e8ad4566e651428109cbe5de34ca9286568f4aaec2952a12b3d59919232af69b1c1ee8b12f770671bd5244d2f53578ef0a577c4c89882a5c4a90529a96a72b5d882a5c25e566709d15550e326789c740fa6f8286f1fc5787d37aed15899ed66b9)
(br 136
(k 8 5 13 0x3ca55214643bd2edd20a37495ab454a2df62aa6569cdc6e8610fa699ba5756857a0a7b8ae6f13d90877cf5ef773dca416c43a6d0a1c421df25896d52252f7152871153ca0aaf69a3c4288b4c9191ba9bac4ad6984aca48cac42f49594ab5f6bf12a0bf10d5b2b4788123c1ed0247b760abb04d9bb055d88504399c8b2427b77a951920a48490a1d0552b75a6c702544aac48f5d9672b828294e14baf42c52eef10e2b52d7baa5f6b9)
(k 8 5 13 0x7c92abf0326c3350d35fd55322fc5faecaf2b1f2484f75492a3e57e2a5d609590bec7b97aef698588872b1521852af55da3c6e92a5784abbda612af934cb35fa741f43e995d61ee58bbda61947ca4227562fb1ee4564222a9558b4d921165795143a557e21c38ac4439941952abf058d56b68ab4c7797e0e2f54aa35770d1d621a8b22aa92528a87b5fa55f6b9226295157d88b17afb7c815f217792a4857a15f90bbcb6fb12a5f815e43535eb4c5488d4a8437caed1e2bc90b4d1308b7c91359afd3a2562bca917e8b8cbed7343))))
(br 137
(br 159
(k 8 5 14 0x82aec57840a5dde649055d9945dcac9090d70afc7c9192f4c91c2bf7d8dd1f297232bf1922a477c355e3857efbabab42a442afdee1de5b4542b6bea95785697ef9415768f13186825d62fb728fb1fd522a5055d842a04a9232af2964b88f548549c28f7dab5921152bb842e5c2584e57d832a05f3775fa8c479192a55e5988f11f051de82c35762bc464f6b12568e91a2b5c30d0ad2d94628d0a21a955da3d7e10f331eca30b382aec8c8690d2877daa5731111e23c9d57966152af11245497ab8f6b328c51a742255e20442aa5468f6488b23c9893aaf0974144bd5cce3dacc102977288a9fd52a35cbf4589761caad1414bacd3a28c5848d58b7428d6211a70a5d5ac98681f2812e546fb478b916f166975cbf45c82ea5d67191ca102a3588e50439291a9522a8b56becfecb)
(k 8 5 13 0x1f2b33f4569fa648fd324a1ab5163e45e8f964bf566af02c5727f65846562e98a825d7a8b2ae0fab96582f63213550d0e3b6f3f91d55d5eb322a0a165acedf2b7eaec3f5924b92122df623c58952c9262fd058ab592325f223a2331d5c99c1bd73577eace662e6e9484a095955c56d5666f9095cc44c65651166975c88f2624692f578cbf576ef1de4799226256bbc8f5c92112e54c94549fac91ba24add07f72cc55ab957852bec97152dd116153217d8f97eb25461ba952422361a8b2c408998bec9772ae4568ad4b9fc4b886a228d2e51628d1f6f658a988515b25445173108545842a2cb9888f926add09d459ba852be9792a8d7ef7))
(br 125
(br 92
(k 8 5 11 0x54bac7e8972a5473f0bfa98a0aa5679f8cb77ccc2f60a2f4bf37892cfe9632c56af563272523de5607f93b9495588815181bb3958a8c4c546bf133709399384bb844bac6aaad9286f1de970ad3092e9c90593c65970d0e59c8a0ab4cb938968cb72c9cc615abf3ac9c9d693a8e562bca0ab4cb458b13f42852b272a42c546659fb7323216335659fb339fc542c51a778a31fabd8a8e12342b55e8b2667087b7eaf4ef4b845496a252aaf28d5311)
(br 95
(k 7 5 10 0x49e1a8d21a951f29d13a50e2a1843da862c61b154aab4435c2698810da34d0a34d554bc3458c56660b169d8434e4298aee34c4291f3358c35ee12f1917b4513f28e427c8479bc34e563f58c364f25094a8c86c967e1129512a25d630d22a4b91547af66711)
(br 94
(k 7 5 10 0x49c34d1f1519227f2b2bc779274a55e9b8693f4544cc4bd4dde3e49094c7b57c355a21434d0a162f954c34548a54fda71912169c551f2508b37844aa73f8284d95b4114e2555e8120a415a68f8abf4758a97b858bbc2c5def74d8871bc224ad1eda6ef4b84d95b0d070c867e670d32a67e8f12e23c7ebbda6152fd45cdd5f11)
(k 8 5 13 0x9521a8b10d7bcdc22e2a3ac8aa2e1a3adf2235151d6e5939fc6982e90f334b8977c8d325e2213b218cbbc415d64e8eb445153f818dd68f27475a2a1964e7f14608d4abacfe464465a6850dd51a3c3d8da7f9fa061a14669cfc4451569cddf24c4328f2854444364e7f15a186424f64e888a513b278cb4ddeb1085588ad15a0438fecb9fa7457a3d62ef056a3c57c95d6a98c8414928f2616992149cfecb127123394693aa31f2458a93e40f61f4a958bbd1e9b92abc458af2564e44858bbd277cab61a1a6cb08d5188cb2da70d1164fc7cd544ad7cfe22c2c6be22c938ecf67f8684ab4c1fc235524a99d46255a73f47ab44948922d467e886a6e8b56abe2ac9))))
(br 123
(k 8 5 14 0x2f42c6562f4b11bac792b4c3f88f1a66f9598ecb0a96e95a37498c957231c4a902bf058d452a1de6525249d63555e8b116295cfd3164ab43e4a3548eb27eb123d7a2b4b15fc94548b15f9214ac40962bf6eba5a624aef0851b4bf3f0f977a6c9fb749ca42c920a139aab4e7f2b1de2573934dd617c4ae72c99fc9c4fcaa91a7795f37ccd161ed2a0ff3f57c9506f4b83dd364eef64ab4b965c3482828e1b055c886973056584355acb21a2c42a6d2ad92cfc4c50db6a4abf09b778975681f2ef4dc3423cef4dc957a1ec92be49ba4abd5fc9da711)
(k 8 5 13 0x1a6cb0bb47a1a34e22f908f13a27288cacfe9565841cfc8c8fa50b9450892a1af524a9c90d88cacfe23444656b147a557629ca327219651d7d0d88a5450b957214f210b992855656b186c457b051a60caa5285762ecd308f5d88f2f4b169be62228486850a95fb19172568a574a220855892f4d162c986b2c6384dcdd6215232d5b21121568ad65a542ee9ae91f24440823e8fcf74d4feaa21632b186b4e4eef)))))))))
(br 112
(br 139
(br 125
(br 126
(br 95
(k 8 5 11 0xb90a32e6972d15a2bd7a12a7315e8da28af17a715cc9c28b5392854d2a619484a973870714a9fc3693938895508b9057a2a1a9551c969707086bd4fa22d1a05993b955e44c495ea8b0da1b48b878399ec38a354193b955a1cd0f24a2827f51d2ca0c9d2ac11461fcb93d91312b29a08951474b0839fd5a2b55e651a63f929518af28e4f0d0ad3f85e9c55e51ae47a21a912521c522d308d43c36cd5ca41d2a7f26aa58f5869728b1165052a22d1a3ea8cc21cab910d368b93d8369fe4e0ca6d1727b92ab50b3f)
(k 8 5 14 0xf511e9510f398a518c810de95698439bc4ac3d16b91164a84dcda6f26e4ed061ead17a5c85e97d1606939c9c96c3c6489bc048b21d7a34c8b21d733f4484ab4c8b32445af45e8d33c88743d16b95288f05915dca2e54a5e9e50520a1125724b3724b05a0a5582a7054cfc7f648d30fe3c95a4ec1c3f8f2a50829fc274fe79839a428942144a112583b94fe7b5c84a9844eb248d1020ee7d254f249c4ad051a8f11a434a0a544aa04504f2593085692a8d399fd82a30cb378a92f444e5b414788b129a09bd0f29687ddc5caee51a354a1fd0507f40a8d82bb0569a67e11a730e6c13c87aa348b172e5518458a772a24b28ca45ae60a41c44a0ebd14193b042832760b952aaf))
(br 86
(br 146
(br 105
(k 6 5 9 0x5f9a490d4c4b4cb86ac4a51539693b54e1a909ec938a3484fe434958787b0ea772557ec10b952e430727a5ace5948b2c85720f6bf25ab118217e393d92d369a61b3f)
(k 8 5 12 0xc91927f1f228b214aafc10d3b9ec855f8a0b24649fc2e672173213084a9ed0abf51cfc6088b12d484daf95f8f90e251860a3d632d060a3e9612d54be454ccea532c86de3e421df214d626d0993390a10ef936a3c518751b51ea10ee22cea14647d0582434484ca8f36afe7ebb0c55f865232b9589f227e2fdf21827ba2a3c8cae6722fc7b17ef930428c96d1e6206d5f96ea30d182b934c9c508b1a18b12425088f5fd4e7e2fd43042895214febfa9cfcf652c4ad0c458875dd4c5c8b9659ec96ac54a17b4115364a5452c952d87b459612e486d946252c4ad0464a5b533fafd830f20e2e682918710e3532a64365af905dc84715c8e68b0c24352206f3dae439ca4e2bd182955f8710eb4115269648c9172950c91a61abf14a838a514a5da1907107a59533f17aa514abba9c84caaf))
(k 8 5 14 0xd320658cfc90abc4661e81c445d865a289a9ccf62fd1b2d10a819f21170308b5387f89c643386741cfe45be47c8f9a5890be64e17f2d17a8d19719242f95d95e5213f45c4c57be53ac517e29e8617687a9a5a4e90f1278985fc4c539667b391764fd7f43948a344c9e8f617e716082b8f68b5c8a344c36cfd3a2e41ee7ebf3051f3909d0e25cabd4611f1315eb95fd0c28cbfa299621c9fafca5d1573078c814e89966973d504a0a9e22c7b34ea648ca5b044ecfc67191a65d444eea59949299a85911e4e93f328cb8c9ee8b430ca32d3a4fc28d1f4ba2c1e42e510f37867274368c94aa3c45a424aabc3d94b15f2794849cf7451f22be4f294aafe865049d11f0319247ca46597e2bcbfa0c860ef512777839bd436a161e1468d182d317ea2a6a22c5798a8d5d88d54cfe2234c699860f0d))
(br 94
(k 7 5 11 0x1497ca9c529525fc3c1f2953986d54abc242a910a968874b4cab17caec98823d06a72be320533782c859389f51eb10648951aa3e4e4661ea712a2c49538abe4ac110a24b0f6084492ac15789521481a3d4a09fcf60687a9c38a4226b0f39abcf643c3c97e62cb51b112422e469c945c892ae5ca54c855f07)
(br 134
(k 7 5 12 0x34c8f08d5192743d0a21e79116519f43788b20b193ca1582a71f23051abb1eaa9054a3dea2a4399dd3a2a42a4bb7acfe5a2147c976f587ac45786d306a60f25fae4f6172369756243c4ae0a5fabc19277938f95d85f9e50aa3628f943c578c951afd2b2518226451a358b1118258829a76a3428b9549532c64b07)
(br 98
(k 7 5 14 0x2bc5db2c7c97e22c3e8ee1f477a1e7965aed4a32c8792a45b054e0913892ac15789517ea14b41fd164452a464f572a354640c57c1c458f91164693d7ca9576cb32ca432d762068d0c181a2d4e089828899e8831c51abb57a0452a5628e0e82845b2c3dc94a71073bcd2a3ae84ab0460c0d1a0a352aec146bb31b9419d4a2bd828b96ae412b4190935235160f2953054641d5e9d)
(br 122
(k 7 5 10 0x36a847d142a31521dc509b5f28f3242543ebe5620e65d9b54216257a5457a053225a1f5caa151afc0a392a433f5fc1c4688d12a9d3e61e1528d5196f43c235528f5db2c93925207538c8bb14f379081ee42af3685f902951054dd2a49d03529b42ee4e1768f4de427d9e87d0bba98a5b08a536a3e5a28d3ac1)
(k 8 5 11 0xbb32c60a068f10a3dae4578bf182af478d32fc147215f89cb4d3f83ae4fa26f039ea54578b92327160838a3d9623d1113f22d4eb90718c8959eb060628c5ca2e5a8d069cfd0720e955c8b92558223d9620eb957a740fb19af857c65a61423e8e28d5d8a5d143eae57e1625d13d479626d05dd4d1e58afc518a33eae64a0f73927e870f32108b8293122e429d0a13e871318b1908a11431916321a588d28451ae67ebf8389fa1c51c8422d4a2a5072d0be17d1610b31254ae2542fb4d0683a74388a590852ca42b8a53eae4de1e4a91434147aed9612a14e23547193ed740519f51b19146b99c86d1467d92cb4419290f3214a828ca78cca4518939cd4f213ecf582e5)))))))
(br 101
(br 135
(k 8 5 13 0x4eae452886ca450c9572fd14af90a1a4ac752886b0486a2c92a054ef50ad1ca6295b317c85284e8c77ca94f3437ac8448d3b8685289d50856c351b4b13a182c74de4b417e88b23c56bf46095256c35f22248d083a094ec12824351aad7aa547c9154583d61a850f986a5492927275eaa560895b1c4688d9ba857613b4113a8ebf573050a8c8d3b8690d5d9052b44fc82a34e30d7c8968ef610a99b88586896863254bb37434ce50d333049511d60a5a7d638c74ea0c3e51e1658e31c4cd8e7d9683065a7d868774e9e48292d3288525aa5638795d83caec9d91819cbf0d18e54cb6660f98ecdc4de3a7da1a35eab1)
(k 8 5 11 0x1332328f08d8ccfc17684c151ef915211b0d08b4ea8d922e420b515982348b52a8572bb378f91374954e46b0451b247c9725da851efd0a96485895a116875cc95212a21fab9b085ca8d0a58ccda60ad9594ba7b4c9187127b2148da61057ecac908b334dfb4bafb1cdf0721221b3b8c8c93e43ba8c2e5663baec648b3167093e42ce1b5f45a736f1620e2b113158a0319469092328b5089529486cc592679988aa8c8ca0c868be50c8e4eef))
(br 105
(k 8 5 13 0x63c445f9434fcf60f6c7046a2d42bf0d24e53d17b253dabe97071052b5770310d60a4a0af41ac41f56257af484afc8297e8b13957838ce57f2b23a4151d808bf18281242c70fa508c14aa767a254589424f642c7928954f438cce1b4b83be4173252ee8617292d0c29d1a3ddac5ca1b3b4a8a4aa6b91732582850be47b17218e7b30450a831592d0d7e43c9ea84a5cfe06266bf081ae67a5fa4a7b10e17a43a4a662e45c8869ad5a50afc3586b3887d2549e9bd4a50b1e4b4b0b91615ca354a2f4474fa0f3651dae420515609054743898572a317a2544ec153d5c840a2ac10f2255424e60a9eae5475f3f9513e464d04469125cc155e31caf25210a8d2534148ab445839a2e52234469c58ea11425dc2851b8f176c607f42a8cad08d45a84e2b95fcae0efd)
(br 93
(k 8 5 13 0x17e7b21a828a58c97f1111180888a948711e46a8e321428f272b914223cb951c660b0311e528e54748e86d72a1e8f569130995f8a10e55f9c51aa3052e7a4f5cabf8992b1cb1347ab67213d62c1450836a46a17293b48472a85232434156afe4af92124965a49489c463211da1a4ab187bbc26e41c0d1e3bc3991eb10f9478ef0ef47c3d628d26ebf568968c1828c10c7529b4f30f48e4af522a1467f23c1fd4b378987ca961e11f130f7252061467f1ca8f1463951ef989a8410337958599467f1428f89ae60a2e4a4a8422d827cab45c91550d1733011a3d9f5cac1518f911d638754f5f2e55088712d4694b7cd849ea6a1fea2234b396c34459250f61ee5ae560ae53756c4d7efd)
(br 129
(k 8 5 11 0x1074548a90715b3762a848ec3c6284e51ec560c144797213f60d2e32464ad1196098b118784e94f1908ca3d1ac1047d2d2313a13f1697cfb3950ae546e514a324be474274f719294a347847a84c92cd5a304948950854a9fd8ec983bd446a765c88d2e44dcf2f50f2ad8b9a584aa9c4eaa5eac7878a093580a2c8e96118ef5a1a0e29c3facc8ec04f34b13a37c4c3fa8d9231c28ca747846a3d12c114e3d91d1942ce7a2ce967b3fae60afd)
(k 8 5 14 0x10d3141edfab90b9428c507ebe52ac12da3c2560a225fa41d196389c84ae732782be486bbd8a8d20a255521ecef0f6fd5c8f907f7c9df3913d2b5f32762a8422452a3446902494a55496d1ec911a8888d9c893a8493a1a9505da588e9f64a49473101468c73ece542e507b90846a3c504fac79c886a3cc793b14255259082446f297289bce67e494c593ab5f2434a0b1c7ca8295172638b92c25ca542daeec7838e524b1d1ca434754aa358211a26e7f47a1a9521b277ccac7c846984856391d5ca2c9f83e9c5727b7eafc2958e21b4b4155e2fd337a8282954560afd05c9414a8fa2547d45539afc15fa7f0713c85c9bd1582abc18e710af328610f74b63a55fabf9583dc442b592af77824abf17ec17c8b9284bf7e9ec435de5f8a920a7f2fe7e8b1078297e08b4e9414a88b116839c5427f09ea4a93b0682bf7eb1e26b3))))))
(br 145
(br 125
(br 134
(br 87
(k 6 5 9 0x1071333cd5c928b9549215dcac2b4a392bbc255465d87b4b838d84afcdeae324a9176c52f45f9462ed8a28e5a8d15295888a3146bf0bf4bb1460af436946ad17e54a564b3f)
(k 8 5 13 0x8387b41d5a192ad1de3c90713a276a36132ac596085838f91ec4f52b0756afce7271de1075cab57e0b92b596ef24a4950758afe6611b113bc1658217ab92267c88734c94929ed5abf1721755a1525d12156ae4d22b5f22b4a748666cb9fa5c6293d9f9522f4629fe0e254abac433d3d822347b15d9d862cf52e26425e7ac59fbbd4f0312a3b85c97e951de0e1727f3be061642c9929517c938e680afeae0eec52eb25172539271857e49d935f24a1845fa16bf8b2062562220a859295e7e1827292abf0a762bbc7a853b15de32d52314cb428bf12ac184e251a3bc53856a5e4a495dec511a2b47b4bb0441e4e7aafdf22347a9f4778a93bd1acb0ad079818bf0772ae562a30f9ab8f92c4de1468d888518a356a344ace2548751c49956be4569259583699432bd596b10c5658cb5897e7e092be6aead102494f57ca8d7ebb))
(br 94
(k 7 5 12 0x97295ee29e0625c515537b9cd5e7b0bf4b9764655e1532d888f910e972ee4a4442c613259b83de3228a46bde22ef092a5dee938f71ef53a2afc928f70e3258c8a2aa6f707196a3622af39888bbc3dce6233334bafc9faa609eaa929338cabd72ad13a494212f7959cd5ec109d33892ae4495721cab956a5d7e12a5c8b954cad5f07)
(br 86
(k 7 5 10 0x53cf410e97328a381bbc83a0620f41252a59094313d9fc4d039abe429e3217e950bf7b89557ca437921629969d83bd42fcc9848172af9fc455215f3315f377c87bc4425d971977c94319412832124b1960925425764cc93c8418e4b194257e3bc3be7e899b49f94621ddecb4e849d964fe4b0917e2fe86077a1afdef1314644d7e2ba576a73f2bb3392c66521273d95d0720e2bc6572e5)
(br 78
(k 6 5 9 0xc52e4242409c438a558a1e457c14a95cc1c518a37c882a541b54b0337b04548a90a9589dc12ae55c9633f1caa33f9decb)
(k 8 5 12 0x1465d99660a345c8a32e4c146c0c5f93d578cb08195e739eb066e0f96097f3d17e4ad828da2857d4c3de0e3dd7e7d2068d5ca54608c1182f7908bb0ee4f66ec10c140a8f3f7ca3217f29182f91824a64333145162bf90952f7838bb30606f50e62a70515382d34a9cf6422ec5183ba8e4ebf053a06ba26f139ecfc23502236121cd461279ea548183abdf24fc5790a2352f117785c9ec3dcf507252c1222234fe222ef39972a381b14998cb5d95208d4f632c141d5e25482a324658aaf2a4848bb3141c536c18ca344cd4628d76139a3a8c9395f07628254b2bf256af609ce8a2fcc51f489ce424ebf898a31467d13f469c632c1182232bb52952cb94893a54790a34a8afa9c1465a320c6710e2cb5087b0818cddd467d0a32a51227ea35f8cb1970182cb572e5)))))
(br 119
(k 8 5 14 0x89a1a44c4ac358eb3086a645c88d1061e48ca7af78e9ed7a31c9094c428aa7b62a9e0623ac92062f4898c74ac35927b59c4424b0d22612e992672586b25664841ece6256f7649731907b5c8b931c749081ee1ac94c81ee855c92127af7a2c74c553c4606ad1ca0e5819f4f61ca7d5089291581cad8e1ec4754ea114e8d1ca29d1b1118e2755a12ea74961b1362a8c1669712e25e7f2924a62b1df214a5cc540fa9d0fac7598a52bee522a8d5ccf414a729427d5ca8e023e4569732118e7aac61e2b44bcf43688d63ac4638a906746ac62b4d1623c83b92ab16387b2a59212134acc43ab47c9e52e99064a55525887f1469756c961acb)
(br 123
(br 146
(k 7 5 10 0xb918ea11293892b2555abf065415622fdf221e95ab55220e4fcdab10519f5627ca958e1f2a52a48789b05c9c57f2b83ac41be3251484cde3aad5eb4c5c883a5c41e92285367d07aa5d8256cfcfe2944ac142b57a5ca5d5e4ac94bd4608b10c27b12a254fac163b943daf41fd2b256426966594ab57eb3)
(k 8 5 13 0xc70c74cafc4157e7acec4c9ea2bcbf15ea782cac2c413b012555eb38294505f9f49959b1c59a7628e82b9728af04ba6566bf7a8b31673310163858afd0a406131d5ec1c13d4ab1d530b963a360a07b4cb1dca0a726e8ca6e3a8510118e516325167b1d539ed7b110578e31907d1bc53abe331d5e83d8737c93f53a54aa94f192e60a40c59932892223783dcf532952ba089b1d66bf9e8bf107418c9f48eaae40e82b97290323a698a33e83da553243d4e810a5819669d7ab0459a0640e7634c2be32bd4d86d1454de3ac94c90f0e606746a1572a909cc7606bd53844ce7192272d17a4e832aaeb39bc7612ad))
(br 129
(k 8 5 13 0x4eb144ae1ead09d87b043148098ac703eb1d7a2b58a7f0c54cc3e3b070b9438475724ccfd462632913219d5b0d21e091a7ac50f09559a64388bb1dd5e1a6f608a346498d14536628cca4518c11674bcfd32264c5095609766fa7c36225042c53626d8a7f0714e851ab58b4514608d58897599bd830d014679a79fd0f3eae60ee50b315a58924ae856c74b124d3e1a0f653ac453963312a68187887b249d053b14bb9fa8c9b867282a9a761ec19c81f49986ab423546c50ad4d88e9661e5630d37b060ef5)
(br 131
(br 122
(k 7 5 9 0x868ee6f12e15c588b13cd7c3955a255627d939fc0ef3386c3c2653a868578fb0d64852be4999553792a51c35822b412e9950be4a2b944dc357ed317e2becb3e832b2c65886b04a0a76967f2661070da5afd2e2fd01193250bf4c93392d4d5eb3)
(k 8 5 13 0xbd146bf17a59a1e9d0b39d8d362c93d4c87d059634c772cc7d0a9d061f253dae459892afd3626232e735d17f3d0b33f97f5334859a6c87b2e824f49914a20b39599bc51abc06faaabd7a59afc5f89d5c94165c3cf6c7082a7472a4abd32d661369d1370d082c344ba7562776985889590b4c908c193accfe21a47454c357ad30950eead1334288d569c61acb8792524b2921a0ad86d2d2eb3125043c25630d4a837d15ca21aa98e3255eb4d7e095929cc297333893abd0bf56830a4f0d4093ab35792114a1c4fa4859657090ac4f624e7b59827ab33cb94c5415966f0b120a9b6988ea1ab12a5970f079388a34351259abc598e50e20e32558af4b33d8710faa124ab34dafd8ef9))
(k 8 5 14 0x2873f03b9fd9631c2ccee88c367e9904961ac55197615a31d429921a4958a07d86a5c3ea3582a318a5491a18ee550843c355acb3f90d21a1f49559b044b92526576ad2121f49ea5484ab423a7d31d8a5684aa653786d5d8218a999c88e95a71050a04c738d2d6307d3158e4561b3f92a8d7ef90c78884e8f6a0ae59625686aec4e8ad898a72ee1ac126a3142558a72a3472ab62698871112c50a762a5b011ca1e58b316391512ec508d4aac45392ead13625d8a20a95588990ce1f12e4a9a55a7186b2df21339c9969d17e2554e1f57622aa7029e7ead4a86f0793baed6333152314a92554e0f26f1fc9995d634d65c35eb0f))))))
(br 157
(br 125
(br 134
(br 88
(k 8 5 11 0x274f50a75e8da8510f15e6d38893a066d2cb944c606908699ec81a3e4e951a62fcc63682bce26d8287922690ab42bd1a1d89b909c5ca40c2bc8f30cc5214ad5c1fc855692a10a0fe6f56b9482a55823bcd3182af5e92711e1b4f73f1779fc843053f69a140ca6d7297a49ed6975fc9487a7e1521952b3fa58a95192d43c8798c2f8ff3f69b2c28e4a4fcbf25c1be56af152a39393f19642830a54309955e4b90e1e28c37a7eaf9985ca8e0707)
(br 81
(k 8 5 14 0x81d5d070ad17e062fd0a8b1ea4650a4ea046097e326061e4c51579fafd0a9524a448b9094a564ebf8384ea2c4ea0582214c9081c1d724ad823255a7f1823f5928f12a116c9ab92795afe8e25481d3cfd0c1698ad2543052a9d12a816492708193c1c21643255fd7cf624a4e90ab907a57b144952ac10e24e93f2b50ad327e20e9530899c1d0abf2bd9420ec957849d2b075f89712b2718b03b88cb0ea23d2ac912e44519838bf2bc92c5ab8bf304314b2415029718a23d8303196a9b088cd345f93f93c1c3e8af3893f4a52a4150345b069625cbf25617d16c542a3441c57ccd8a164af24b2d11a2355a2747d4089fd2d2b2760860d1c92cb57ef9)
(br 95
(k 7 5 10 0x13217a4acfc9788825d7b0f12b37c9c4aa3c99838891728d0b62352ec50b63e4c29560abc1855e4b92d1198387f2b98dca0eb2d4592126648517118982d8daaf14b839fc3d60e1fed6610d248626854a8f9192c293383d4c24285728b0a432d368af4a9a64aad)
(br 87
(k 7 5 12 0x2572744464bf4a5a4f070ad3042a67ebd9298a3142a55a5e8a932c94204f6c12ec843253a182839843da0c4b9fa52e0e650b9a59d45c8cb255e94b1c440b058a792221925cc9e0e24e8d60838c1cc925a4fe4e0e28d30b04da2349745c145c87cab49f8a990c445ebf4ce2f51e52c9599c4d89b7ca224c4f9ab9858209d3cc9c4acdea5a345e895a358217447a3432af4e2612a60e95)
(k 8 5 12 0x12b9f84f5df034584667e8d4bc4443d163e4899f30f4bb2c1ec9099c8b06f3da5e220f633cfc2550f3da2c3da5dfabd0974090f458459edca0f240c0c4b8f25d628555e85710f4b9a6810ab9e61e1f29725af444d212324b87a2d0a3d46f153416068f0f6485ea1ed370f4ab047e87911a41d2e8b658850c620cf2fd20a4b88b42c44305113c842c4462b060b2b18a45a9a4fe231953ae4479fa41df225d0712a8d5caa45392e458c14789fc94195163db143f86d30925304cb3486f12e45a9c4b8fe25dde36916cb3d9764243c81a3c9698a18aef22e4a6097487832aa4fe9982b8fe9d45b2e261f26522c45b2437992c107f2529d6488d275829b042d34f977836bbd162426f698a8d2c32a14274ca5706194a4e8d11af93fb2d2aad)))))
(br 94
(k 8 5 14 0x975fc4c8988f87be45f85724e90abd722151f1907d1d6322bc43c90abe328172b0438a6e6088f8192124245a9cbf42903057cdc57ae52e6086b47cb51a1df0310221eb94292e29e063dc5f8bf4292f0f10ad304899c977791f03a9cd41c4ae48490913b792137ae52f2d3dc44988295732926e235722343da5e032d7b953141478f72915e32a825d4a95326a4fd722ab3f0e22bd4e5af78881bcf6b92068f1ee4588f9fcb626fd27e1de67b78d34293f3d840bbc3d98223e7ef722c458b94b890a5d62bf898d315a3048f57c9c5f856afcb169a149f8b9938b958a5e332505c92b297e9038882be7a1c4b95fb963223c0deb945899ac52ebf1f208b999847b962a9bb83d962b937abe4b07)
(br 92
(k 8 5 12 0x25d190ca9520ea9089c45de8192d12d06565a75171990b144293a24f4d444578af378bf3e8c14ec852a4849d12a46b0490895a9d1b1181c1425a7b5f9059093f2629d0e32d8c896c664a0fe9fc4c22e26296430f24243c974ec65964fc794143187f1d54b2d17e1ed4614e4ba2e5a0834bcb6427d609414b45664b1321e519315f85731c655a125518630bf31a8d5a4ec660ee521e15f11828851134ea5c92c1c4ea568d548950f6a30f6388f25d1ee4a4953d84b5eeafa9c3c3dcfe25a8b8792d1467f9fc4dca2541e5465be571111e51c4e06fd)
(br 98
(k 7 5 11 0xa781c44879decb22244d21879131970fa589fc6507938a30a58893d60a9e06046bbd170327b070977290f45b2c4f60632c72c4e32207134f5f240c7190ab4cb2900db257ca5e0e48490ca422c90a5e22ef11a3e41f5f32165c3d4e1f2465074451a9757a04379165188c89790b2c0ff19485966d5688cab48cc1d5e9d)
(k 8 5 11 0xfd3e4779f2254e29092128c8390f7c9fcaf2927e22dca0f62ba2e4223246626e50ca4c4af213f91977a749490727f0f152a37a869be60ab10f77e91341c89c0c4abd43da6e21457bbca947c955ac916288898bd61e15a9d1054ea144e5ea0b14ebd60a959092944c47856d0c58cb61ef50368a34ec85ea13b214ac15f2146ad15aa509b948ad276260f6791368d88a549384aa8d1207146a3c9d8cc1498836a743e946818c85f0a37ca3c20d1f3990bd60610f539f41854987a55210ad44c29e27193089b466067108cc3d4e12b250a32251b1957a05cac10854a9137c890921a2a560a14583830a3e1ef97a892838a3632af119097a9c960ea108b12ab143c4944ba8ce3196090f2a6484cb1356ca5cabf)))))
(br 129
(br 130
(k 8 5 12 0x9fabf2b13f8e9771911e5dbd472c4421ea75c8132a0a54dec70639fc8f1ca5f50aec1fe3a057599a73f43c2ccff4f4594734c9b87969a3c46a930f53ae656fd095518c54c8d34657210b1d26488d761a3f49d256275ea12ab186a648687aa163a23af529f0d2ba9e1e434f51e442840a14958684acf2957ea9d1e2544aa346d2568cd8488abe62a32242f910b1d0a54ad05eac7095be58a2c52a9d0c525442c76a21274aacc49d2aa772c34dec1)
(br 140
(k 7 5 9 0xa28b9ba89754e271d0ad8e8a52b67b1111e5d862a3c47d0d5a102a70faa9941a1c8447a8c14a6f1f54363ac582f50bd378a70a7869bd822b41070d37b067a2e4c1182bb252628bd2e55a0f22bc3d82a7898a11734127260972a703eae5164b9fd46e5)
(br 135
(k 8 5 15 0x2e44dd0d5383d91ea75cbf44197214d8ecc4948a598bf422c818ebd54ec11ea275fa31c4a50d3c91588a9d7a1fa7d5c853972e522a50662fd115639394554ef56089b2e4c718f071365054ec10ad2ae9b7e856936fd86ca6969507911b0d11d3c88e9e495a348b4ccaeb9085a891d3c88f35932132a9a0b1ca0916bb7e8a0898bf60ea51923f51d3c83f4f2892ba9d823244b8a96488f9c9bc8e8fd8688f4754223d434344788f8ebe4babb56c4c6282ca72f56090d23ab93144ab2493be4a1bd55b21131172ef8e88eae47289d8ec4e8623aad01e69e6f0f2a786b943c879478a52544aa9c7d63a86f5608792f4254165064552b41042a0e3a999848a813b49a5a0e3a7d7ab1e0eb1)
(k 8 5 12 0xad50662fd0b9538a312a53b1e831514f14e831ca8acf5722e45cc552a29d2117af788857e2a951fab90bd29446906957ecc4538a74ac3407da0a3d3909563c554a434670953c88518c7ca54b68f53bd58229cb14444c453cadef1d23a50c25682c17ac855ad31ee0c195a0f2940851c753a116a320e51bd61a0216929d56c7451a2a2b42b61a9983bd44756643546fd3f90109d56c7414f1d4358212752d2b0d11d5991da7b1e0ef509bc36524063a43626fd378bd4744a89553853a55330d29e3de3a4e89586ab5dec9))))
(br 137
(br 126
(k 8 5 14 0x8fa5a564b0509550845a0b253fae4868a947b244de2a2052e10f82a554e2554a5049b88b08b2b92a8d87892cfd930d07f43d169d5690f49420450a2c475169d87ccd72cb04e9075cc752e504fe4348ea5c5052e22e0a7f9facc415419b941137a0cac50a668b87aec828c192915264306570520a64c94989f23064b7f478648c110a89538fa5b054a868222e0a7f9f8378e2a72561f53b4111626ea1a0aee1ec7)
(k 8 5 14 0x13341c4161a3fcfc22d730f222838b328e66bf063cfc6098f15828a114650b1c07d51b1d422f6ab2507297ac792a6e496832110d26e59d05822f44782ea2d474b21a435473f92c557e43447a86117298ea1aad0638c745b154e45422d8aa73e8c520a8d18ee5ae863b9453b163a2c4458589c6c28d86822e3a575cb290254d27146c355acb87be41a55a2b59218ee549496b262211e99c75437cbbc2fca90955fc955a25cc70ad458f918e889c4fa1ec9796afdcaf7))
(br 131
(k 8 5 11 0x4a9417e9251f4ff2722a2e5433f1f237abc24b270c792cfcfe57d057eb2493afc4e825cbab99e8494fe8112a99c345983faccf22a546fd64831e4a79166e517218eb90fab392bf42cc27ab363c95fa6f0f9132c7a58b327a554fd8eb1cdf4f82919116455fab9116152c7a090d15286c55ea7c82a61a3d58f15a5a54236564e847516fd5cc144ce1a0c63892a25695b89bc1e4de25715476e27d6393323b2923ac77cac61ecb)
(br 123
(k 6 5 10 0x2f4fd24a496423d423d73250da4eb047c853bd490ae5831d95c1426244b1d723f4b90957ecc42558e1f423e3a852554ef56088d2f454c74909524ebd55b0f14a2e55208f54af60209b5ec764b11)
(br 119
(k 6 5 11 0x8783d5630f95aec2330103ea55924bc364e15af524f0d18a4e5ea3d46b3247c9e6ba15af5a0c849b81e576476666f0c61e4fe9902c9f2c78e9f5ea31c7a9e44894d1bf073386ac61ecb)
(br 101
(k 8 5 13 0x11682ae486845b9498b1d723950d5046389d458a0b1e2a18e45a361b4b4a8a107f469150be8aa3516b982bf422d4e22dca2825354b19638a091ac74340a746aa58f150c1868c71caa72a62b4b4a84a8f72b04ab061a2942b88ea14de4b50d47472c163a9ca0aee0a22d370791ed4a0aea53eb1c14a9da0ce64214f7121ab09fc0bea746aa41768d10a9525b6111a12b692369b3337846a543c8951ed1b615389690b4d25690a5aa50610d6e2c1122a1c54fac758bd44b895a35163d43cb96423d44750d42c143787d7aa1a9520a9089bcb5eaa560822d1b05044bd58ea55d87ac855212d9bc15310632c27f9b88ea148d1844b4f21c51aa724296a3a7d63bd4948995e43e8f3337a863b4cae95c0debb7accd1b0d5888d116486572909546c355af9)
(k 7 5 10 0x43482d04569327116220b0d60bd45cbf49f98e3e4bf29ccc5f8137335889b53c35f248486afc8a9769c841a943c90aa78283eb1c30ab44788f7ca9d2a4357ec17a886a34869825058e5cc541828b274a75cc15fad3))))))))
(br 125
(br 134
(br 81
(k 8 5 14 0xbf17e890bf56a5c494c8899c4eae7517e8556864afc64c0d2a4b48526b0362c4425d72275824b460c9d7f0513f5c93a2fd2a24a1129588ae492916c91724a93f99afe562544a95a8f5395c39551818970e25f998c19f854a5c40d8b072c84ab0423e064bc1e1229c42656c10bf0bf4ab165707c485f91ea29d45fa544b916c505f0bf3f41cea62d845f98a8588893916c52a24aec2c182a34495ca9a92b13a7782ac424b2d56899a4aad5d88d25649e267f11a8f608751dc8d077939fc4ce4aef62839a4e950b62544ac964ec51274a8254b66992ab57ef9)
(k 8 5 14 0x13f0ef93c4c828ef5392b4a5630322644c9ecae062b44aafe663060a27f334143892ac1588c50accb5765fab42b576254ad5fb05f3570fe22446a4aad1f241263571e5050f54185f9f871ab838c4c32a265f15aef92ac5760591f582b108b0d2970d357998970694bd5d275c82d9fc0c66943a5c7ea2e26ad5f94c7788d3e446860be4da7312a214959cd82b15f8236228911220e22b90b11e4829295896d4ec18187caa48992b13f92996a646896aa7257cab44252d2b5f211a3e9dc42af582b15da3c3f5760970ad4bcfe6afd898a91522a5165d9633f162ef998ad15156a5453c1444f1229e0a8d0e223dea0eec1398650ca5f26241583510710e69d3bc4cfeb193b2c1632910992d4c54a128b9f87aafc2c57e97998870fe9507f568bd58ca60707))
(br 124
(k 7 5 12 0xbf3148284ecf58ac117e16251afdca28c0faa37797e73628698794aa3d7a52c51ccc77cdc1952a8f568bd062974ada5a8d331413085fab438af4ca28ca94085eb4d1f3f83c940cb37ce6522524ece66a17e6d3049d15a234ad2f4569b6c24ecc465860a545d8daad4792704acf4cb395fca5ca27462b060a0a15d97ee527214709a58ad99ca4778735f8bf17e7d0735fab5461b4bd1094fd0ead5da3e4b13)
(br 136
(k 7 5 11 0x17f3313f62bbc2e5fa1732b62c0c0f2bb77852bf441e7ac5818f72ec69a065da3c07142b4c7356afd7b5317211e22d46b9172a90895ca55fa2544a9d44cd2b1723251f3f549df25568bf2144b512ef20a4169a2b4a39ec0d8a690f2266ad5f8998f744d1e12b75117139faf44a85fa567b2b05ea9e262ecc1518bd136c14ac0dfa4fc304b995c0e0a4fc9fcac4a87351c0c27f0395c145ecb58a8d)
(k 8 5 15 0x4dd2f2505cb959627f25848a514a9bd045e8546a6bb368505765c97b31448519ee2f6065752a3c6497a1945195d733f15a5e856994bd5cafdfb1314a2fc4eae45c93ac55184cc5ccfe26e5659032e49f98a32cbf3693f11ebf196ef2bd4c69a6244d039fd04a59259fcf411f3f928a5778a181ac55b19092ab45fa3c1cb251cb43568e551a5c818954957ac18486d25a4c5cabf05ebdd4a3942c547339fc9427462a5c175721bd5aa572b2c378a72c49987158c957a2f48d079928bf28d1a7172b06321d4a0bf4f51627e8b17b8ad3f666731ee324b99f8b17aaa42fcf74da1225d62bd0ad40d7b1983ca41fb07928bb09d3b93914e8f9fc4c65a0e1b444a3583197289d13f5098212ac14e8c1225731318a2e54a234205469d102b913a235732b60c660705))))
(br 129
(br 130
(k 7 5 9 0x1768f0975cb9422cbb72c64459cb1108b1164de83135088b11a8e88d88cad72fd12a5988d4ad7212ea711ae58688e9632b2575704ea1b2bb5d3cde424294b24aa9c2c66e9b2124caec2c532264a76987ca9c52a6cbb3785885db15f30946cad1ec1)
(k 8 5 14 0x12b17250576fd0bb1e5fb1509508d60c54304f31d44ed65190d83889bf45295aa7053ab5faa31137e98247456bd5662b4899eac1538a95196e5641c909a441e971d18252860bd5667922a77a55363bc272658e98215b0d88acc15a9d435fa14aad3fa8d16c922a296224842ecdb1d5685ea6c1f2955ecae0e2be11d7ed7eae12abd2535f83cacde11552a22454a0cf5fa13d7eae44ab054f2b06f1018ebdd7a4547160a6c456623d4889e67a15af590aed1ed313a0bb72a5e3a1668b26c5e83fa2d72e58384ad4ebd08d1668b5ebdc1168d136f75e84ba8d8ae58882c4de12eb38eaf42ec90a2cae5888f2ccf7286b18ebd49f86f8e88f28d1ae5608838d3536560c1379c5361bd91252bd0feb945c742ce3a3dc5da3622ef23a2a69d1764da3e721a68fa1bd42e69617697518bb34cd244c5ebdc7b9472946b955b19))
(br 137
(br 93
(k 7 5 11 0x1422354660838b1c408da8f04cc958ea362909121ab91e4754325242849094864b5512192d055a116a1b14cb27aa094162ce428c5196c50c258b2582be44758e2e48d046ae4fea50c72da2a26472a3df2a18287724a20b253eae437a12458717c87d1f284a3c494737c892be4a5a1299996ea7172a844686506d92a3c45c45ca1328711622eab0d7cab57efd)
(br 101
(k 6 5 7 0x9711b110b393c1411f153c831d1f1582be45497229d8e22c891f32523a41e4ab98293f11a5393f56c3592fd)
(k 8 5 14 0x139086aa5922557efd18208192c357ef91257c92519241475fa3f41f63a1d47d7cc957ec71ee494b90e223d0d4a87f62be4609fa8d828fd1fa83ae47ca0ec55088684958e205525b47bf5921258eb941cce20e68d4a98e31c5c92a639a4b60ea4154192a5492b1cc21dc4ac3532fd1fa8691a3151541c308e6fd1377ed044855a314734a8a140c944dd0d7e82551efda0893a3c1a51e95142819296cfa49c829fa9bc3532f95fcac8a8c131d1a3048691a22afd5c9fe0a24b0d6490d21a8d02fa15caf710a8e9394558e3248d86bf43f50d308c712a62c362af95fa2c728e57c925474f9568c11ca82ae60e0fe49418582e503fc9652ad5fbde561cabf1de14b7b9caf91cac70ad7cc357e2b20a2e4de15a2b5f3295fc1d16b3)))
(k 8 5 13 0x212a3115999192ed06cb015ab192c254226ef965cac50c2ab295fc955a31c27686c1828aba9e1429b14648448622b956a2d7f3303e9ccbd24a4947d589251629556b061224a4a89552b041b43ea964ab106395d4a13b1d60ae60b2b69bdc9490d2f54121a3888192d2df2254f7648a0a4aaf4560a03f696af963053fa8c8cccd9617a1b4e52a5322f45cafd171d1eb2117a304e52f45eaa4ae17a5fa2d73251822157a5f9292655e15a11d2b291fab945d0c908bd275f20f92c4ad5ea6d5e3943f57b295fccc212ad17a718e865cf42fd431d7c872a84554717bab499c55fa09f9fe42cb11e56b04af7a8b12bc4a8ad45afc7e85eafc5ebe6aa1427abde8329030a555a3f5922947ca55821eead454a95ea3e4a2a45050abd1464952b0522a9994b4164afd5ccada707)))))))
(br 94
(br 125
(br 136
(br 123
(br 151
(k 8 5 13 0xc121432aa46088f39820eb13899552770a9928564e2a947cfc919233aca5428eb294388a51a73f94a6e6d54bbc3d88154d82304e61b492c8d523bcc11df2308b4684957286a0a5b1de54d0d5890c21a0a8b32cfd0aa7046a54e6464a5b48a98393515a83a34730b9928714960e52aa516af0fa21b2103e8e66db4cdd5a22454a6ead1125a439cd55b535789ba1b692433f06d2dbbc43642152739bd4d4e4fc83ac224753aa94a4fe4aad0656988d1d64fcbed39988783a157297)
(br 145
(k 6 5 9 0x3bd2e54ab41ed435f851eaaad515de730aaac55ab917e578852fcafa98a19c51958c14215de28628671a2bbce60a94ccfc578af9bbbe8212e9dafc50ea2ef17e1c4da25ccb3f0af29cdc8cae56325)
(k 8 5 17 0x10d04699c7b41e1a0de58ab572970b13885cd04b143aa4608c18193f20e608c153c0c538ef3ea5c46aa61a41c29cc25786f2bce24fd0706f3095e1bce27ba9838c1d1a21d626514a41ce2571528f568a511aa911a554a556a5d73290579d69f9949fa3e6a19c699ec8f3ac568eb324f7359e8c121458b4ca98684bb4c86aa573211a6485361e50d14f033885b25c83a06710489be069bbb93f16f4794f03172d30af4088547bbc9b9075caa6822145fb4ca90975f98c8391e25d7f030f24bbbc779a60d5290fa81489733f58c9421c40d221d6b1548e66f1253988d429528f4d89295314d46a5e66464195164bcb469c960ead20e11a6524aad032c950ab94bac57f47)))
(br 119
(br 87
(k 7 5 11 0x20cf6790f6b101eebb298781ed3732cf46987bae95e5a611d68992558aa49a8713d9137e9252763e4bba889aae6ba952ba574aed3e6a4c64ab1878a9a64950f2399ec388959ea268f9688f10f479e42b4ce47a86952861f69e5c894c3d1eb18ac5c9e8b1172818a892aa44bcb489a7a25cf74528a40c55d723)
(br 93
(k 7 5 10 0x8f56a544fc810792ea3e564566eb11430dd3e6de9fa3cb6095a8ab481ac4e31313d25aa54a847dbe2614f9aca46ea3c4dd1e205a71558c5c29512568f24b52e2b4977584b91a25ea269bf43e55a0dd2e92aad3993747cb6ae23d0d135495024a48f969c67f2f)
(k 8 5 13 0x8f11eb126295841c34469628f9d9452e6473f26295a46732460f2b39bc9fc8e7a67040a54929cea70f10648cb60ba9ed34229548988d1561a5b11343cf2733d90d24b4513f515025153f86cf4ceeb08f2a86d438b1a8923398ce0aa732c61e55c91a4b3f75aa43ac81c348158881a644c9d72f15a4788f2d852a3d03339294f61e8711eb15488d11e5b046d4c39baccf2321275cbc435d63e467328eb97a1c184ca4392f43cae123246eba283dc0e1a6553a550a9b0c520416e270d3d862c34673787919ceb4fe469784dcce7ca1c0de7b81ac417572435621f4da256fd2a58a2a47d225324241b65b37212b156cbda697)))
(br 117
(k 8 5 12 0x2a458832a6a854685899552a708d2a25cac6ae1cc58a6cf611a670cebb8ba0e2a43eac44a899a5b0d5886720654d46469ba79bc234469ed4e4a44094c4688d33a9e2f0f0b18a92b103351629704a69e579ac551a54d3f699212c458c1d524ac5c92b511025d957495533f919130f6b120a4168a515139a8a2a0f0d21a38a05761e4ad8aa3482a4a4a6ba5345ccee2ad31622a7212c60ea98babc69a262ece24c434d5b25548af12a236026ecd438953250a992d15025541ce4a29eaf2ec829cdba9b071578732ec4ae9eaf4da565242496c1d3320e56c849a92b257216982d8d6aaa6a7154abd732f)
(br 87
(k 8 5 13 0x69cb521286449944d9a70d0f6234ce41c8e1ecaf5d26e1ed6227ed39081e5a7215c90f22690b14d337a5c9fa564fe0a34d1e4fc3dcac16c9aa8671a7ac43169e56c857315090aec4dd7315958b99fc8c628731329aac5a6106d31769494311a8fa9a54389434a8c1ca66ab18792928625343699cc43ce64d51ebb90894a7b0f48c469622550510738ac67f4312939943106895cb4e2b171a64ccd32e8d3224ca26caaa66d386aba22446ab4a7ca46998b0d112242d33dae52e1f54f1830d16241ce28287111a7d8b83e9b4790da3c94ea68f5d92110f9494f5c8d34c9943887146ab4698d3908ad2bb3d87c5c24b376983ccdeae50cd39092987cac23c7658462cf6ae53cad45ce22b5595bc5da6b579090520a8d27ac527a3153db7cae124d4790fa9518b09094cad3d26c569c64a146ab598789aa34c599d4ce72f)
(k 8 5 11 0x2644ccbc8b1231e60610b334b90f45a3420a2053797a652e4bc4a839d565f0f2464ae1b3f42b142c4e619c589cd822c48690e854789115390a1c16d8205b9ba550a13d9ba14e72f87a6c4685527e36d4ce211b232af2f43c2ca1e43d2597ca4e62251e5286f1030f21e4bc7337a6c4690f0774d93346cbce6ad25a36897aa30f3988bcb41e6b292cfd0d839c44551a0ab5339a3d62bb0ce4353613b60ac67e1632910f3b87842a1c7910f3b4788120ac111e4a5627311e52a141f4715889a9cc8f2c55abb07d0f6b95293712599ae44d65a224da7356a5e5ed3)))))
(br 124
(br 131
(k 7 5 10 0x4497c710a969c954702aaee871728e2bd3125f272ea464258a9d087a8a715d869ac490a669fd8482a8a71328d312f1c4a9698ae9112d0fa7169ac61a0b138aec1c65a28a71948a5065a297642a910f548426432f1292ac5d7743152494e22ec154e2a990b4d1edd)
(br 96
(k 6 5 9 0x4dabe9f2f1a7250829bcad979cc97a0292a1e9d14e2ecde45c7b2764ea161e12a2baec9b57c34124715682bce2ad0af89d14e61f4388af35c043193646ab51ee5)
(br 86
(k 8 5 11 0x21321046aed62e508bcb576426622aaa990d4c131544e6dd8798b37117968989cc99c4dba24444d313998b5372ca44b884ac4915dc3425c96a2e73879de1771744c55576dd12e1ccb11c576ef1220ae9138afe524548d26c396624daa4468ba2c5de144b16eaed1f43048bae1244c1cd770994a1a435133156d3789b04862f3181aa45892154aed1e24422e86715f847a268686f11f13b6aa49090d2fd2138b1527578af2274115e438969ce8291212245095dac5df25)
(k 8 5 13 0xb14040e66f5889d628af276030510996bbc28a7114f216285d8bb32a3e02e5069d2d5e10ad312987a5cca02ec3ccea9478a0b4d3309b57c248492d4c4853166e34c84b94c594c3ce6dd0615788554901628848fa970c53888525562bb77c34152653387d4b96b287235d862a121cdca9712abb22e84b4c424ca6e8939cc84b4c84aecde9b978a922e4ab4c2132f3984a9be1a9b5784ecb44c6c224497cb5370d12e1e5764f55f1314e12ed32ed621ccbba3c25de5f80af5fc4c2bd7f17989c4579f42be26a38a514b3d8b89b13154aee86504711532169b742154e42484a2a876993345d1310a848713cac57626d1324f1757bbd1f25))))
(br 130
(br 151
(br 117
(k 7 5 10 0x2e4c2d314b698494dc84484ba0fa5cabda610230abd372513649c43b4e8226e42850d301cae5a661579c46e862ca4b15d844840ca52ad3579291bab124a0c36148652404919126f5dabd3699112469072128957857a54398af90b744ea5a27643010955288157c9536c1)
(k 8 5 15 0x4264ea734c388a708984abe7e1491c51eaf0e29d83847abc8960c64154bb25e7e2eea62bca560c048c88ccfd5e0978ccfd222748b24e485a6972964fe4e34c8f2e9fa1634b24327389210b138db527b7abe0eb911206f21e0e855c8971214c95342892a04b910b190ce4ba64be2351f3f09712e5f408939bce7230850fd959cc824350944884a04732da849b632c15390707149e0e9d12b4e8d30b74b1861a48c2564b2b39b041c4e649460c048552a3d362971921a16da59c6332b1fa23d4a46450e321227192cad836909724ac195c8c91a424969652ea611a81185170757bdc9da2634d0e4a4e21826984bdb67f2948c9fc95ee11a4ba9c34d32494448be8d60abe1226c4dc242c5762ed3626c971368f1c55f071a6296732144090a36a02bb4db0642dd))
(br 131
(k 7 5 10 0x11b2711a715fa741d69ba98d309d4d9bc6ea3e82a517e758bf45da60654285c995eebf4b89f88d8ba3d76b105b93a523048a49d1546872c9c93cac9391545dcc94a4a8cd4cde54e460e236a82434b93084b4e2b98ab4c2ee321c4699841c5a7155cb942e5a6496824548f90b762eaf)
(k 8 5 13 0x29c45da64dabc9f8eb868a5a38399c448ac646f7058c8dee819472167e1c439a6d5edd052b4c52d1e7e1c4d30859da6dba8f13a5461a959194b67e4b496d451e34c245622429b4e9bc44d1a4a8469c6324b493d45214661aaf15e69869c85ee8f9d8eb2a6589cc398ce9d1d639d3c212514e31940895d14e6af9188b28a2c4e248dee2564862e736eabc3c88d1c62e1018cd1dee54d3f1c429e068bc85ba8fa18a72bc09d4dc34de27f474786f0b29b0b2d34a8412ce91abcb138bdc6986727a730e6af2128f4db764ac11029484788bc9d5e71608a751ca0a7625e8f2715338ca67e2bc5293f57d4c95a2e2feb614e579c67e7b5c824a7b52c65eefd)))
(br 139
(br 126
(k 7 5 13 0x389748947cfcacc3c548f26707944879609cc4a61e8b20e5283291e9799d0ebb20e3044ed06321c4a8ab7252a218a9da0c650135897cfc5d89abc07b69cfc9a85ca467f5105148d055a2028917280a8237c9d5ebf14d72a1e10341101a0cd44d6c31357832a9457ade52c4c2bd121dd0152a5576ef)
(br 131
(k 7 5 10 0xb11c8b140abc3142533db093d9887158b4d5f0d12554a86242710e2b127e94a3d5e4bc47ac42a67e1c5a6af86b74262a95d931a1843b4d25057b4d7f315c860abcbb0bf98c0c5f8bf4be7f418c827eb98aabc628b147aec15eb93083ccfe2a5db4e42e5)
(br 96
(k 7 5 9 0x9392798a1434c8d33a5469c9456a024bcb1125539e45796224aa73cd0ce22c5014688325eaf03ec84949c423e1e83539e632e51622c44ac043d9371072958c555e22ab114586a2a0e65851f15a1abd1a1cc38a864c52f86ac5a6dd)
(k 8 5 12 0xa7087d349f995ca0735495f0f6ec045d8a9152af6ec341f6c22bcbb0ef43d5edd2266289fa56a72bea6296af314f6eb8692713f2eea6e5808a7098994ba0fa6d5fabc98931454e6b10b18aaa4578e5172332c48acf552dd2862c458aa61e25416d52b128727578a09521e5631515245562dd5dbbd1f252521d6af5c8d36e869b766234c69ae48f9281aa4eaf15e374cebb176b10d30a2949c6fa2e682bfa192124494894d464e90cc4a9a265457294cfc478913694191c941c45c8a53eb4d5e2421cd23131271b652712422bce2b95fd0e321de628b9699ec7787b69ac4699de2bd72eb12a2c5a62fc90a3c2ed6222d231b57f29728af2ec2c67eb915f2924258a3dbb438a844c9c2bcf7250af3d9220f6af98bae1aad))))
(k 6 5 9 0xe6eb0ad86bbc4365e21aef56982a72fc306020e646642ad12b39b749f8f25fc961220ea93be1a3062aaf)))))
(br 117
(br 151
(br 130
(br 92
(k 6 5 9 0x12b24a455164552595c1c8488525dd205f429f425c20a15d22ba8513a71839be4eb312e455122244b9948a9c66a698484ca970a6959034b15387939a59c492b4e0e44d2b0a611a9789cd5d2af)
(k 8 5 14 0xc52c49b09b6e88d26d2b112129287909b84d85bac102bcde9b4a86d0faaf0dad36e8312458a992261e56618495468c10fa6121edd49536e915e2cc26cc2af4c8d3929c444dba26e4a314d326c4d98aaf242b1116718392b0af9fa56d3314a597626da7254c87d1c4959769b2275116644ea7277485882aabce353087c05762026d1768957a6c458bbbfb1442517a89451762ce83099aba66e6511a2352a1bc87b741bd82e94d9cc182a49d3094a83daecfa3a499132459c42147787a6c25c33a530f4cc9d661128d314304d344844d128d7498a5f06184a4a10946985d234d329509b4cc043d8ce41e2a7157a0425c712555e0c14281dcaa6f38c9d6640474c24579a6244e90a52cb048ea4e7137c95369d))
(k 8 5 12 0x15e2758301136608852267356c24085315bb210852b4d3928c8a6dbac18488486f92a74b31de9ecde031d0a9af879579922c492c845cc55a62cc42b242b55ec51825689ba249bcd4c22b62a304acab41dd2a56c3d768d2a6255325684d52a9995b4e13170892a44265aef3152e2569b112276571712a57c25a6113939a725092a6d3b01608c53244b842c3d366556be43bc84b25362b41bd5377a6da6202e510172a4a971254a8b3236030f34c4b880c3c77a5d66dd2267791a69d150241c39a6292b24574e5748aac1d154a839a6e4b0f1eed30c11775f4d8af6989526c9299443d36b384b76522035525cdd29e80c541032587aa48790f80cd4879bab324a2472b25699ab6124848aa832b83892a2aad24a506570757b4d7311))
(br 131
(k 8 5 13 0x1e4af2029d0be92ca46ea1a2bd0654821a409d536dd326be07b494cadd10157a04256853788aac456d055eb969c449590d1bc9221b4b9292b1bc26cfa45a36be0409755e7d12e8b2561e67e1e52db6c945da6445a4a71628202494c89d0f6b992abc204b9a093f13a38abe4b2b69c142525c992a91924a4b987c9e2209fc35325282b9fc406ba36a825061e6f59c9c09138d4d5ec582cec9495a394869215cabcc954872aa505242484e245489867909bd721c5922043793a40d044e9732111a44d21379c60aaf6280965fb7d2c308b11b67e314dda9862a049da59ac448814aa644a890a5572ad11a19c5f588829ec3cac4d620ab920a33c343ca343586b21ab92496b4fcbeb12622c61b1d1c89d18b29369c5a717)
(br 139
(br 116
(k 7 5 9 0x670733c88d58c3c4cd0a1e5124e4855982c6727b57b7439454c961e08b3fb7567031660e62cd0a792622555e398b342b75de0aa449e49ba1aaf46c244f441b049e97254541879e64e053879e51a29e85272544f22ac9c4dd7fa0a3a14d13589fd66435351355c95189a3419e6e4b61a2c5471724e5636b9a9855f05)
(br 136
(k 8 5 10 0x10529c468d3958d33bdba0f70f3764a41525a2a0410f58cc48788d539ed2a226990fa3bd4e7b6e8c907b87cf607290838790f5996b10f3cad68516221eef539ee1223444e7a8aabc44d6249c89a354e8582ae439885538a9579a6214af135b195f578579ee5add1393db4dde1c469abc44d0a0f27b57a342e4fe2a35f538afa349cb4d5f5316610ab99a93f1733538841aec3dabd1a1073d69895264698a714e950b2699f4b67b07f938e671a8ac60b0d)
(k 7 5 13 0x1ec9692d89b750312af90955783795387c9ca726aaf388a7629a7051a61731581853ac48795f3715ec97c89a9930315ef992ab449cad7c8d30ad9a9a731848568ad4aa34d30f20f3274a9a6f9868254d386869d3ce6f914e1ed0234d1229dba254254fe3887f33902b316220e4ea70bba88299c446a24f6af86c16721ba2bca54ac141dc4894f272a31d828a7325f27134e4ac1)))
(br 145
(br 136
(k 8 5 13 0x226af15e4b9532522731262b13a4424fe3bd395789b136b129c3bd396e89792abea67b2124acfa0c137a549eb7536548ef0dd4d9de7b538634c4819033fd3c5391329cf6efa29cc698e60fadd1ba29e0ae958853b7453ba51a23aef10e3bd4edd23a4750553c0408787c75de4a843a9e0b3d054c3c4ba0aafa88dd10e9777c96a605f0f6af3e8e910eef53cf4549df25a2a0440e664ad4e24e54a9c6e8a9929fe7e15a37536992a611b03a8a4e2a32b24e4f49514f45a8c0d62155526fa793f53c569a697202a95783fac4af15e4ba644d8975689757c945482acfc4099d0a215ba29e0f36ba8d14b3c943ca152ea777c34959de2575f2072710341aa44f5ba1ed154bbbd4e1df151053bd2f5314e235ee4951584ab55eb9)
(k 8 5 12 0x40a6c9513709113778ef6289b425a6f927e1be020e26f1024ecfc9693b0162891275a643c4dabc3990f4fea67b15e86c76a30508e995f20e6c5122ef0618484252a9b39b264aad13a2be120ce57a55250d3379cc9d7c913136959cc4ec04578af4d94f49d291367353c34256a739ce41c4de21e48a6c3f87f21e9fa6ea67b09d13b0d4dc76a269c960ac109b5894e2e446cde1226f093f884ac42251aa72729e9254e9494f61a496529b87887c0c29267af881ac4fe13d81ac42c4e6c11629d37a6e9ee9))
(br 157
(br 136
(k 8 5 14 0x10343c29e1e495de3de9e53d3db599c7b869bbe4a1df0fa794f4f6d67b162234f6748e99ea4e4144c61ea7818e9495ee651d21355392b3d406a62245389595ba5010832bc960a405a6235ba3bc958ff05053c767a958e994c3ca6256af2562b8e99492111671828ef6ea9cf68108a24a7d3d88d4ac59c9cca0efafc0dba07f59858a1437a354f03125598959bd4f27828f715256c95a70d12b5790f15e6b538a90ef4ad4e853783facc2570f938af2561172d2bc3d1a1e5294ac428f2215ba5777a9c0cad39382bd4e1e1df277b8b11de588ef53a15d26f338f70ef81b743fc14374a97488290b3d7bc3ca610553c9c11a22c7938a9e5612d53d4e030f1de87c0cf6b9)
(k 7 5 10 0x1830124e6982c4ca49c4c4579c69e8d87c355a2743e91a29e4e69c3582f91a60e27b14ec5818a727f2b9390114f8191226457a9d030d1296e93a14edd4063a53c2bce2a786d5c6993f93c95822a65891a6f0b1599fc4dea6958a78690d2942c8cab33fc9c5d94f9489598444a9d1a20c41a567b27a4cacc15e0620512a793c3dd305))
(k 8 5 14 0x9b837656f784b0480c943dd096992720689a4ac95689d212d360be446859ba4f7939030f698a4b29648c924a15f0d8092520492ae61313095a9c3f91d59d7c4fd4f558687f15c77a9d73036e82c5df270f958cada71113f868448b14188353c364e0e2dd21b1d0afb5cd41fd072789853c352b14f3f21242626afab829c7b5c87b037a6ca8d3d62990b12fa9e1b271662ccfe23422cf73d57853c34538a73d97e4f13071469622e415e8d45d5cf72b888aba6b2b28242453d451a0e6b129c3894e959ee6b13162388406a34124951136959ecfe29c959ec7f2fc9dd24d4d3153298f65acee272a0abc1bce27b9a93f62c4ca98b954cd39faae2a63fd3c538ff3f3dc9e4b05))))))
(br 129
(br 139
(br 116
(br 95
(k 7 5 8 0xb11627311a5891f2710758b1c478b163892d04ad24a6eac4b74b13758941166b14e8414da1b53ab16385f1caad282569625b3fcec3f55a2b42fbf44e9327f1fa3f4e53fc1e8241c289071bb3730ab51a8b)
(k 8 5 11 0x1169485882c4f66793c153a6f06f27ab927b293d8fd2c4529197ea743d916b99d9371be970f0b93d93a1631941883071379ec58cf420cb1adcdc9ea8241ae60a2828b2be1e516b96e9fc4e46724e33a0c1b4a22a4b61759bceccedd14a235ba19c7b60c151e11a7ea0a2c48da5a3c4f51f2911927a7994841ae50a7b0b9a1898ae50a0aa812a5ba4a51a8b87a9c2a5ba11f410aa8d0824d4aaa91431bc82a328f60ac4839074144954edd479ae9641c91a0e7f0a97e8a91e4fd12ccf0f06e9554e548a923244a9d1a4141f5071941d628f9d90f4141045060a55232fd2fe3f53d1fa89adc3cde3749511a38c151ea708f8c89dc666a2326f2128f82ac4f6c7))
(k 8 5 11 0xc52cc41676698bf45a6429686ad17e7321e43da63f83ca1ec55383fc1d52c715a2ed620bea720a3e8e6b1468bb3883ca9d8a53c21d778710e162555dcfd528f0194ad92b4c2b64a1fe2719948a910e21d5a1132a9bd62dd273054782a67a8f4143751e459299fd2c8c83cca43f572853d8629e43cae43cca5170f538fd1170708f92847c9492c1cd6b10e623d0a2c4b90f994a865ca46961fe761f20c27fa1ca494a82b945ab57ee5))
(br 145
(br 116
(k 8 5 13 0xbf0bf399522beef2fcdd63a6c31dba87aec3fa3231dde544b9878958993fab49b5f883c6463aa48c8ad375327f15293c3c25e324acfebf28a5c8973758eef19d044d84ed4577a9d8e5845ad4ec7516824f48695f8c9366f24e26d8e4bbbea67b17210b3d1720ff2959a5c1c50d93936bf32842d4410a971de10aefa8a0e8b258c80e3513d8dc1fd02bb6eac4638a8a9e7a0b9a8a9eaa53c17eb9bacce1a5352972a345f97606787a9d362a30f09b379514cd3c5169e2a33d87d4cf613d87a9d1a4f525232928959bc24494a8cf4f6b5d3c9288d848434de9ba79fc0f6a79e899043379ecfa0a79ec9d730f24a8494f29afd6305)
(br 119
(k 8 5 12 0x26c2b4f70d4ac9427f3d9588d0fe2452eb107f40a6c4ca3a2526f588b911a21c43ae50a5b5389498eb195daca62244193da9953514f78e93d0ca834ad6325083a091a4acdea714e2597223a5cac65610aa727b2512a734dab44a832a1c954d8c7a08374f74db1c2167b0d8e84dc9425c414c64b29125329bb0d31d62993384b906790a740bdc495ee1226f3f8e515b4d4bac4628ad0fb3dad862a5c21a6f4bd6d4e19cba8a742a545052569ac537530878e2795387ba5536731ee4a8955889512aa59294729e494f7bbced4e14ca794f4a93d495eea704114c832d83c9bce2b1b5b1cf711)
(k 8 5 11 0x52c44265a7250bf95a8a7317e43c1fea226e1ea5888bf0f254b4e0ec707b8395a20f3b1ee4a1ed6620309094ac60b2514add4d919048a6d63250d663882c94a91cd3711378599371111159840b7537250fa205ba0d392cee224dc9b8d4b95697e7e09b589f32508ea6e228512b1fc9b375629920e24f079d909958f94e64aad5fbdc7b84d8e325588528793898b074e9070414e34f8c8bf98c445885fd3ce60e29d7cc968a4f4c514d266bf88cc42fe231917e3d898951569956234df32594972e5)))
(br 163
(br 130
(k 8 5 12 0x8921aaba6cde464869ba9b2951ef708f6e853ca42525b53a3e32e516626d21a78710de9b22e3211e5986f2a66d53c65cb1111612f3f2968f5388ea9d72fd09d2345da56b111a44d2b58d5c5889d848c71629da09ec29814ec78ccecf74f378b112b6e879529190fa2ccf3511664937d04294fa4a483298a54da645c8b193ad249c36d3d664adbb093f84354ec1111528869bd83271371621c4a51b4f6a726f09608a72765dcddbb1914a12b0960cad1ee9)
(br 124
(k 6 5 9 0x63c044d931405cad32221ec7f63858cf42a4dead153808e252d45588a73cc74449522c4bb839412ab3788c851edd)
(k 8 5 13 0x4348692b37b0459c1c14f198994156bbc2b4f60ad1ed4f5518f41898a907f45acdee09b8ec0458b944a5559e87b9ed1e5548e9633bae85cac43aab61214393a575109b7b9d682ef6983acc4b3162528851e5661e69e1e61a7d25626d510852d9e4de11e63ced06a711629d2ee50973e8d34d83facd16f713658a6a72877b968225c4bb94fa20c9726a728c721a8f41ced4ee98c886aecc7135a0a125d18e21536872aa23e2a1bd3795a54454de4552212b9ad44feb10b9529552ab518687518e18e8353cee624666e14e29d0b6d959e458a661d4d3226545636147b9414e4b96d3cc34c7378a721abb14ec77784da341193dced4ec7162bb4783ec642b9093dc846397221a7d21a993949ec246b2b3fba5bb11)))
(br 124
(k 7 5 12 0x3145fc943e93f9c99443e025064a9d20e4a8aaa6e47afd5a17e4ec76021c54311e9b07f6392a4fc53cf66f4d8429f44da641bd36a947b4c07fa195c3fa6d3250c4da74794792756afe4af71218883c9a6bf92862c4454c1c90a0f0f2fd8e444990a78886d14e7915a21622152993884d9a74f43996a6a2c749b90f56c847b8e20f2a7629074fca1bdd52242a969c951edd)
(br 130
(k 8 5 14 0x374b0ae4949fa4767f1325222c37a9dfa4a58319053c85ba26c3d94f8ea9e1a0b194d9d4f07b53b062229c3889b53e2226e7e7f09baf8699ed8e29c9b6e8a709d338f64449da7a6d826f09737532bf0856e8dd5f8329c458a6c4db4d0e12a474b126ce2c114a69b74de8f92bdc506324351e49444951af8895fc46b614a46566670a50daa78ca3c45afdba2820b132a0d7621ac124a9d4d99c92a1a137253691931d767b28212a9b90741599fc113115289b2c444d044487b86a9d828f166bf938b10a544841b04609626f9ea9c29572a9a6f412229c8952e43051f37a0cac113379ec4d88b1bcf74159895a7ab687952d0583298783793729d0414b5d9ac449cc3426e722c458aab5d88c94538539544da94de14a18e6f60c96d2272a8c34c7116bf16252a728f6ec669ee9)
(br 136
(br 123
(k 6 5 9 0x8f1014c9412b64b43202a093f3bc8f252182589eece6f92a6c9b98e8e8a90978ea6ea786b2441ce520e99a3441ebe0e264c4eab1d56925107afa5d62bf)
(br 116
(k 7 5 12 0x52bbc729bc529f442a1a26cc72a25b77a9c83a6a29dca8d2324ae530f09b2b8ef2e4f629d1a08f3bd4e5705c95dde7b14e8d2d93329f510c243d628106f58a3d7621a6f08ca9d02235730f4584861ebb8851e43c954dea763b74568949fdca3c8234993289ab75075cab516bf)
(k 8 5 14 0x13694a5453e6ab108d9a83d9128d4a91d438b9113513ccf41b51a4951d4b941042a8a7b25e7f25b38a714a5dd2e5dcde0b63da5d4f518982c5579aa9ca2c94a6d467b1929e0f6a56388d0deaf9ee1a13faac34a8b1e26c9058d5c86d3cfa25c43a154e15a15d624394c2550a8f9f8b113611ec737d040baa8cf50aa72a859d7c92a3a872821bca563a54122999a93710248dbe4ab133863a645bc8595854ea33d8ea9c528bb58852dd67a14abb09ba96eb3da9c94f2dd106224de08f4dc95411432588f4dcf50e1f5450dd9aa642b4ba04b32ab52e435ba20c41d7c4d9bcf72558b4c29cdd8981ee1edd58838c957e2fc53c668a44cbf15ab14e652e5)))
(k 4 5 6 0x29e3229c89a0bf4a8ab46089d41e02f7)))))))
(br 105
(br 123
(br 136
(k 8 5 10 0x2b428a711f64a3bc3ec954a1c4ef25e4be532556d0c5f8852d6ad9782dafc5c86b8383b2fcbe668b1018381c64ac7049e7f254ca3e5e21492a648092d92cfc6f2fc4368a152c792cbe664653723206f52cf532ef23b011522a6522fcef398a963c96469b26a07b4ba6aad9e83eae682304a91524bae61a047cfd36a98088f1de3e65e13777ac4b9568b15fd0c4fcc7ae837a7ec1938ad4285721c8f14a6f54a6e4b3b)
(br 130
(k 8 5 13 0x48c4748ecbc48d06570710a8b12a6e972182952824ae42dd14b28f2ba0ae60e2e52b042946827d1720b997d2e0e8b8c890ae43043ebe48ca9e2e53a6b978979ee469d9471831d0c230632a0a432f95b1c484a260895a467f0c743891d84ff2930a6e4aa50bf2464e89d23a7194cac1de527b23a48a6e4a213250e248c38a5686984fe4653b125919233b90f11b2f95ca4de9b608dd1f49792b4b24e4964648c38a1a6fa5a6c25c576e885a08a59372f2534792cae0eb1)
(k 7 5 13 0x4248394a4355b1d20e0b13f93b073f52a2569b42428a99589392a4e21529b2b86f06f97c8c4daa58e296a947c1dba23c26e3a858081be5e952564dc1c4d916a986863a6e4ac244d83ba6d1e23e662a4c150438a7454a3e5707083d2c1869620f4b589f58e264474e2a90c284a56ef1321cc3887186aa6566f4dcbc4ac792a61b3b04db1c3898ebf838bf84c8e4af9)))
(br 119
(k 8 5 13 0xa0be492894aeeb31108aac62222a88cf488ac5f32b2024343790efd7c8a0847a6c11ea54dd067a871ba5a64a86ac6233b07b054a6e7b1d8095a18e2e52d26f153e89b0f6f9928f91294d8f30f4ccf463a1ab188c8c448254f33d7c95a7e8991f2fd1fb439d84245cc5622791430613ccee22b13d892a2a52c447c871264a57e90d2826156a542050d21a7d8888ac355ab15dc5c2c52a8a92b047cae2ac522e8904ca258e47a94b104dd4b2d4c8a549c3ec564a9b8891922b2518a56a6422aad4ac5dfa45c4564b231fa45d5b338684ac7b5c863be47ca5532b10dda081d52593aec3a9122ed2f2b8892a1ecb94551758ab6132f)
(br 114
(k 8 5 14 0x14b6f98c443d848d7ec788c047ca028290524a2b5163e656bf8b88b1173b22e213433d8a545c65250ca56856ca4be264ad388a5415732b97bf487852e5e8b8c84894a2ed5f6109d9295b418b81ee46bf2422bca9a6647051524c53f3d8419eca927e4fd7e1259f81fcfce2c735abe965dc5e0207d979ac1c47e49c71133054dc8c3786e9f43ec965e2441867a898b86f4c89fc5c379742462e6b38d2c445212427d26dbaa5091d2e62b10ca10aa962921117312630109fac4ca3c92b17f2fb492f1e6472538a745f9318e857ce4bb9085fabc38aa64a132af2ec2124cc855e21d53112963e9214c93a1bc6b549440baaf12b92aed32174fa7197a3df307)
(k 8 5 13 0x5fb1c398ae629234fc4e50ec798a6c94cac3144da958e212c52c49c90a2651ea59bc44184a9908828de5524a152714cc75622c44392b0651b5529b58a644da72495335d86123a9b549c4ae26652d33979c438aa4969591f50f0793eccce2b18693d137330c224a2ec8eb73922e186421ec929253dcbc968969b43f35c5ce21ed334b1220d68926e221f4790c245e7a8990a941bc57c5cd6a9639210a94cd0c4a8f33313242457a6cbb9994121321a5cbd1f07))))
(br 93
(br 119
(k 7 5 9 0x9b87397c2463a3227a9293f214b397c25bb1322297911057ca55a4444955b2f84c4dba162282fd899bc8890d58857bf6269987be447911569095888acf5253c8fd998fd22279212b18c92d14a5892d08f57c2627111291be662c61e097cccc29511ea18888cebf1384ab5bb17)
(br 116
(k 8 5 15 0x8957857cbe66dd0dd4b496c8ea70f0b34a8c7465062672f10d31e467f117194b8c74ac87db49598f4310d45c65bb070141434de7b5995fadc9c52bf423d5eadc268e28709918dd12759c2452bf65e31ca1a4f2b15e1fa9797a2c938c77e92725e97958b124e2fcbe46998390711283bf4528b30b36ea6e132b06f45883d05fa0be3c9629924e11e52bf4be26f273cd06573b12d5890d10d8ea6e4a524c784c8e1f05)
(k 8 5 12 0x714be572907b63c44588af548c7106495628f888a8ac49992f50d178ea4a7108bac51a485528f56c4cb9a1e26cca4261a14b178983ca9487916850f2548794850f99a3c9991e21a8b116439dd527162830c84b1162ad1658e88bac68a712e64fd06570892e89b52b1c58a3e8707097a658e4c456c251a82838ab44fcb62be122b492aa4de1624cd526f978a18a992d2e2e8f6e8dd4249fa96375531708cc5d1f530894cb1e0212f1908f44c15fa4142a62e1531726684be5ba13f52cb18bc4e0a4144bca5c5ca1ccdbaf9a2a3c1f4fe58b1e0ee5)))
(br 89
(br 145
(k 8 5 13 0xb921e09138c053a0889fe1e656ebe44260e24e97c14a5c1d2e54c5c84ea962f010a9c96724ec9b93837a6c5461a4353b272d886a1458c5d093f86f4ad2f0587ba4878c921ee94be4e8a84be4f1112788ced2e4749d21e7b24e21f3d9da5c4b892a5e1ac9808929fc971924b9244e51121a56c9cfe21b0f2224961a674b9949d7cbbc4166a3a632414bf4d86ec245884dc44c3250dd84892c1e0a2a67b88abc7c8f995a5e520f70106ec6612c1203071371113637501a590119cf621ec12560898cabd834b53843d82dd1bb1984842a6d2992c15024045f9df2511984865254429327192c153a4ad72f7)
(br 137
(k 8 5 13 0xc1a0917193bc1fc8cabdd221238afc474775f9354e4fe8b7b84359327212f777c445c87f109504ff2721212b1134ba09ee4eaf74c14a0982436222aa4e49d92afe86264c950505938dd77be41d27c9059f9deaf0fd3a60a4347790d7e9bdf30f3d88cc1487ae44760ae983cec0369ee0a7f0814ea0e2a34b1412da96a1c9e0a404616eabdd22863dabddf1710925683ba60a4349d7c8448b96e89d5fb94829396eba55e13abf13a1c50982c3c08142c3e0ae945882a56e93e424f0574c648097222c95d6dd2fd084ae453c362216c275f3339dbbd2f2f)
(k 8 5 14 0x1e4bf41452972253415f94154c5c94a54c17573413c9ec213412e5533dbf45283da14f3431362e4f6173432c43f86d3f4de7b2fd0b3b08124b092e4a57e886a15372f82ba47e93a252ad136996ebe44597221f05049d0a6f82a548783fa2c12e6540a2efd49e0ab974c1c86a0e30456848a6c32ab57e6ec94a1c1c41d7ea88bf93c35f22530928707182183275783fa15ba27493a157e1ba991bac14bc960a15360c64329538cbf4212fd3c81134586bf59210d57a6dbaf904e97cb62948c9e55e1831921f35182dd9c86ec3ca71196e97d0a14f1910244832a2c92a4572fd4bc165ef7)))
(k 0 0 0 0x0)))))))
(br 100
(br 139
(br 117
(br 86
(k 7 5 12 0x849f63ee272f1f63d52aef1092f9031114ac2460becfea31de5aca9bbcce2265f212426d67f5185284954b417dc5443caf15f1397c24214ce215460454f672c58e84bd16c58a83fcfc29642ef92be4cb3720e3bc779358cc748190350b16121f72712392b142a64aaf7ca744e5de5491518ca935854be44ac248485494df3371522a5f2182957a8af8abed468f)
(k 8 5 14 0x2747c91a8f11d7c88520edd081699b49d359073e52aa90958a869a04369274286f6989d21e4eb4e92958284ac9d82cd43984ec16328111583aa5ba09bc3d09428b2ef01f51f2b39847cad0a9510a2151e0fa5f3986526add045389228d33a04234aa4a4294c28f9faa5eab120a3bc8cc142163284b75964541f596f5212dd22a0facb7a909152996e9965219636832d2327122631164cbbcfaf525e12a4be334f60882a125f23294c3d96dd40acc2c55211547552c52350213b050fa4149cbbca93293add10744952f54c859b7420dea8160882ce4c513544a4a31672ef0b1235ea62a043149d090c7672dd359153d51158aa51eaf0fe23cd34a88f1121fc7aaa51ea511209ccdcbe26f393f9948f54b163a255191f2c5083a8438a0e3ed968f5888aa050757bd51a116232912c54241c93cac2fb4d2b053153aa3))
(br 119
(k 8 5 12 0x1fa4355a47c3c1949d2951e1ccf20f96ea3e420a96e94b25588f914a113417e9e4b193abc8788103f95e6556c367621aad10a86bf4435ba435fa22d5aaf89acc426527e90d2c55a1ac225fa992b55ed31fa7c837bd414b379ebf42a52b0d59828cf42ce1a9556a4e4843f6763e66690a2c1d54a152fd0fd52ccd16b30ce792823e51608b7cc356643494d047aa1a8b21a949cd5a950f94a63a23a488474cb3352cddea0d29d13a9186ac61e2472106f868a57ccf44c61a9521aad0f98e8450fb232b42a4da9586ac5a6cb)
(br 122
(br 101
(k 7 5 11 0x21c4790d11a8f9f88f11e46881a0cfdfaa315a45486b05620b1545525f0f2255828f51c9c2c4235f70d9fc1c2554e25485588a192d0cb3d99ac5523e4a939871152811bc2448ab054e5687ca04955484311e22add21d0c4f55212a852a4cb335899c2a4369c52a046a3e86f907d40a4496aa562739b8951629112a58838a5446ac67ea90b1549cc255823f5664c4955684697d3f11b3d1669554a2e1b0f)
(br 125
(k 8 5 12 0x1cea245ab456c9c23c8b56c949792f2067933897a2d5afd2061030f40dfa2b486a549791e7393b0422dfa608c191846c1c8f03e4fb4593b04e62521cd1b0710fa983fa561ac15890d21a8190d3f8a0c9ce6c125e86a2d5abf11a21a7f4598241c8691e252a53fab40a158ca60e8d9f8c11fc5453f83a36062a4893e4409133f02551f2f3388f6098aad12a4692f12aad60c364e11997aa429d1e29632ad046ca516bf21a4594ac17ea8c0ad60c9e1a07197c9d1e15b0d1fa73141a1c55162c493a6449d620aab1539c4c51f24ae0e112a37ea35023f4f90dd478ad8688c902917ecbc2948d47ac552af)
(k 8 5 12 0x10d15f0718e2bc3f582c70a77ec365e22ac7060a158e9583cac46943568bf518bf28ca18bf295fac11fa3c8a514e79609463f4a3162790fda08fd37b04e725638a1ab45fa8e522fc28dfa1073fafc2357ea325a04438792fe0e518671bc38afc29e1e89608bf20e7f0bf838795191c96c79d86714ead14a17d5aa318e2ccbf3c8b3338bf51bf4518bf9484aac4589e4589c421271468399c562bf63c1cd64a44de1ea7060a069e2846095a73a1afcad9122b54b3f846a054f5fa8d1703)))
(k 8 5 12 0x18e22d5b4327a2150217ec707d1c672af89bf463863acd0a2cc828a0accfe0b3a596ede5fc95fa4945f9cc7ea755b0315a2a48e8797e8fd8289e840cf516a962cdc5996222d530d87b2c4f46b5483e516a91214588b9493a222671cc9d0e68aca52aad13ab18781ad026710216d522533d1f2670fd398f936a52ad459830f1324488b1cd5b035384c95a45652234e68b1fa20c9d1cc0cb4113a699a94a8f3582362a2964a8f58aa55efb))))
(br 145
(br 119
(k 8 5 11 0x1034941f463c0d670d04e55eeb9488192ab363b74938fb3690353b14206c76e98a85136758a99288ea9d8a2cd0315f3715f0f7a82bd12c714ec5063ace06dd888c51520f6c759a5496c4c25d8a2cca94ac443ed520eaa93749759cbe1a990992752e44469c352a43c1fd2b0d21a1e50d4bccd663d45349543cfe24e7d69c3562cb1ee7a8f710392bee224647d8b1819ef112861363ddf711aa9ce6e10e6e858c0e4b113d652226f94e90f4bc32d329512e43e4b1324e4b903438a727f034ac441cc87a9d0e2a426d033dbeca74ac841edf640e4a1f6cb253034e8d324a7b4bac61aad)
(br 122
(br 134
(k 8 5 12 0x51cec9b14e4a96626c4c64e794c8a724e849f41ec538f703426a69508aa55362b5a72f608911029712ac112e4aab44b83fa54b0a5e7993acc1dd5a4887d3fac40ce58a054e25532a965c3c58927578775687f4c458ace4fcb19dc9d2a2a4b115258946a68a6ac458a2aa39f9fd961226097e1533f57ccc1dd8212ac10ad609dc848812a6ab3f51854d555f2797bec4bd32848aeced298185692d54a64a6c261e2bc1fd52579c44b92d54b2d8a2b46595a1fc79599f45987b5f87f2fe522cc59a6c3cb2e62990f61667b4ccb41ed5a32c95598ad53563090b39e95a1fc1fcc6b148b0459abe4e0c6af0999c55e7d1315688157c25a707)
(k 8 5 12 0x15259a64538eb33b044a9524944fd2a9b24e84b2d623743ddbb09599fc246063047b07983c0c41e06fb3f89fa32dd23546bf0c687a0e0e27d7c892c1d52af058c15ee3ae9e4655220b2711a60a9eeb7c8fb146bf17f25818538bf5190557be48aaa458905235f245552eb272306121ba991436ec2566f705fa7edd92c0d03451464e60a26af71d656c96124fcaf24e49ee30909eb064f0510997a7632c36b0451abe0aeb7c92524b013dc4e5719f95efb5484dafc6095a670c1276bf6e854d555aa381cdc65884a0e7f56813951a873f6ec55075484adee9993b93c1d6628c5987d58836937275fc1c0953dc1df616307929415fab60729))
(br 117
(k 8 5 11 0x1471103eebe7b3f8573ed63052be415620be730659fe6e632655b092120ae95a8e0a20ac10fb424fecb5884dc251556c843e84aa74a58291503ee7acb4ac15623149d57862c4d2511392d848aa773756be424a8a892d14993da555a23a2b64a9d18298a4b29878dd24a57ca7c24e64fd3aad09d9f97d470315e27489ab49f95f3d45465a2add7d889931979130ee54e632f6e9378ec05321f6dd10165a74af12a4fd46444889fc4eabdf62269d7cab64aa9)
(br 123
(k 8 5 14 0x54a6440cfa9d0998988cc454e3044c9ee02c72265252b2ce8a26488cee6ead0993e8a728c59a64ca404698889ee32a76390914260bed3a2fc63acc36c242ce4e43c4f5a72f95a9c1ccfe588a11626d08551a757efb4ac1454a1252c8287957caca90fe10a818c9092127f20a4a505216ce3ac66964bd0910b190bf43cf62d8fe8195b04848992870932ab5664dc4ca0e7f04ca8e7630483c249aa6656bf8187f2b42b4ff032a4548bea72bdf6dd)
(k 7 5 13 0x10a9b2b43fb2c86c1c9285995a2fd462cd5f4b84c4c5395a3145f98b3f13aad92851afd2526ec7888b117f0913ac583c0c5445f26e0ea9586905a79fc2a515109979ce8a2c4a9869dc54a133309ca362a2228a9fd2f90862c148110a9d7c858c561a2be4965240c54242772fc35533f518888a9b0a8c12a7b588b10ea399094ea555a13ab12be424e64fd3aad519fe06274829cc0fe39c555a4caa55efb)))))
(br 151
(br 125
(br 130
(k 7 5 11 0x75c2426dd7110d32bdd6404d30d34e84dd2562eb18262b752b210b11628f15edd15e62a761218aeb898af18a6d0e66998a9d15edd908699b4529dd4509b3ba764ef918a304af0af3e8314e24a696af368a34acfc779384796441da6950d34aa9c3e839a54a33884e92b39a55a6b120e2653a45abdef0d)
(k 8 5 13 0x6954a3c34e7e1528f75bbc15b2169b149f89f862a333f94a9ddefd14642858bad0f39885316422c5dedd15227ec515afd698b10c139a54af6e8c12620a983e06aa4c66a1dc39a2e8aad1464d4ef3982c4db311470754a55ef0d0734d8a9888cb898cb13a8b1cdde4f484a8c57a128990f44d3aad2222b54eef629270af6988f5697b1467593c243a9351d44d55b3795c3dea2a442a74274ee5399c7a8b123e9a73047cee26888a990838ab612a30c53a88f54abdba0a748bd4672726282b9dd3b1d64ea312b7aa7623c813aabc14d4ab054e1f46d1d55e196b177b4c3a8b1049579d51a28caf6e9840d347916af2b4ea15e698773be67250a33b8ad77c9e9a7321e4c42b666ef3a8f515e255a66f2622b5de759daa61af9))
(br 117
(k 8 5 12 0x84ab4c50996e8995290909957ca4ca2152912e2158226d32dd40acc4c9ee0e64a5330713215a8792a6f0f7a87bcec9f90f25036a3c722973f484af32a6602a90b3808b10859ba7a95ab612ef080aa480c551e3dc494f7549de8f568ef0a36096677ca5bb112029b869ccc34d827d0c13ea744967b3b43857a3e2a22b271624243ea128f60c3dea45445c3c9ec4c51abd8a42484c3c77a2644c89b161e9d0f51eb414583bd1f4d849418a884c56273756be43155e34c275a72111ea5136958d33d612b14a869a744ea94136950faf584ac44589d31502af7c845c641e536991198a899938af2331549ccb2909b4c86d4292a25cc1136996ea056705)
(br 119
(k 7 5 10 0x4f5fa3f50a15b0daf8c709942a32dd2b52f132124b897939111192532b84ab4f51664b9f206f185164bab6770d7bb2c58865aa4b18684bcac25d8a25d5b09092ac5964ec4bac55b0d8e83eac40977eca6564750d54b145ed1610d45d74868a514a6d53d56762526d58ab622d3)
(br 123
(br 105
(k 7 5 10 0x20ef512a2554f0d11a538fd13a53c35f22128d0d6a507aa327d52a9d8e28c5393a53c6d86c152ac11428c9074660a1969d07c995960decb83a561ab10978693141c1c54e90c35521d49fcec909452626f86a2e22ad)
(k 8 5 12 0x10940bf40fa3fa78a92e2fd3ac34458fd538ad0e2304be4bbf41c55aa9948dd1eafd0dd4861aa94cc749a8a78c8a12da4f6122a6918cb746e8be857ec144de1e7a8b32a44ea942ce02f510e94c647c9373d49b93aad54cec466132b8e92b3e44d6564251d7cac46e902376524d425dbb1995ace0a3e48eab44cdac3ac248d13a11aa72ba8b8ec6415a94a9c2aa42998eaa417d464c5162b4a7938f51378e8db2b0752228b2f875129989f28b37ab5533b09d8e8971ac2b52e2b49954887c76f67721e3d43b9d52eb31f87c95277119589530f4784b8973b8f945ab47c8eeb10ee4849ac455aa937cce1acb))
(k 8 5 14 0x43505166548599e5024241f4ee511d458c14e6cb0998979daa61b07085638c73e89dd064a1059ec3c32c4b90afd59dbe1221acb15e28c7663886bf5673b99c4c868c74360a21c60c343d9fa4943c95b4ecfaa760b1c9c87911e2561a12b0d9da1d4ef924a21a4367224ac752b054e2655f05698f91521cca093d84cac4694a5495a8b7ccdc999094cca22673d23676262ad2ccea13f45cec0c33356b04b18e869b04b32c60b0d658ad2a4fd0815798e7ed9463a542cc92a4ea9948a94cc3b96654a5c84a8e1acb0994ad521f4849c49f94f08d57952712543ec96a68f7c81d55f091521d55f338683a94f82a943790520a7b3e83ea464a0f72706d829843aa34e2af0a5d3e4aa963b4e0ef5)))))
(br 157
(br 124
(br 134
(k 8 5 13 0x1827ed3d071154e52a4450f77888ac429e56c17bb4c1b44ba5b3f1df337b93315a7d8389eacc9eab49faba19c25cdb2b0628db7995b4c4a8fab337a9c8a840a5c58a3eee06556a2c22e7aa5accdf3387b2c65a2243cefb589fc3c57a22585967eb7456bbe662a44ebf44cd5aef92c4c2bc54b14579962c55aef928cb1522b6732b8786094739273338a89fa8d071620da33a9c9ca8d2a1473956b044a8b156bbe4efb)
(br 99
(k 7 5 10 0xf71fa98882a9deb0f1318e8a341c88c85ba07da6a2a29c852862fe727d8eb048ec1dea3047d1fa54b747f091608a36eafe4b0321e539fa24afd778af41c51e6b1120644643410859e88f13a6f5487927507579355fc95bb13)
(br 78
(k 7 5 10 0x1033042bdf62633562ab42bda6fd1f68182bdbafb40d5a3ed8321182818ef40666304eb0a9ab66280c0d171d13d6e9fa28e66254ad3bdf71315e8393f146bf818bf17e8b2a6262bd0320a81c75d644ddf25)
(k 8 5 12 0xb323a4957ea31ee242b13dcfe3ddde41433b7445a261bd4ec514e4849ec45171d87b2c3bd8a1134467ac5a89134545945f9b5bb030639aa2a2fc89b2d8a3ac89b2e3b0f4591313d87b2c898cb88c75eead13d87849e1f3d7784463acb7bbf4226a941d8a3bc5fc0d370fb5f983150da3e91d65c3c5f892a1cff077a82c62611621642671669787b2c4957f076e8a10a787b746991d5066e1168589bbdfa8114e4cdfa504319412fcc3256e9132626e91d8291309582cad82f70b13e843538589f43eddc3f582484ef339bec30f659273bcf511a588f7549bc21ef5588c54155e7d24f2575849e22ef256f719690887196795387d153378873ebd49c8369534a9bdeaa7608fd57c3da60ad95c54578af3ec142a626ef24e2b67226f2b87849657378abd490890cfd46494909b41c64aa957b75f68f))))
(br 130
(k 8 5 12 0x58a8c86abc304a737c0c93a7e16259c9d960955189558c35f621a63b046389553b4c598c1182b32c61acb8792917e2c63a1babf9ca8c5397e4666e1398e9bc8c83dce61ea763837d4e1ac181bd444488962274dd60a56424ac4e82a982a320eb14ac9e1a2743790d10f37cacf69513a3ee6a1f61fe4f0d14f2b4aac5961eac7037a9e1a484a33da541f460a561ab16988eafc5f8bf9fc44958a7868fb053c35a74f3791d0b14abed7ec181bdc18aa35780bf2b519ec95ac52a306060fa45b2c8ea649386ec3d973708eb2d161c494c753249c57d4c50a4f1d92a0566eb)
(br 136
(br 119
(k 8 5 13 0x227390a71fd5a3ed5f6f13d6289507f52bdd5a44dba1ee7f2267babcf75312a7ba344e5bab11a6659032cd1d568a511d52c858a0af54a94b315af77e857bec2425899d67036ecdc1fd5a37456bdd623dc698f7569ba939643ddd6272dd7d9b55e40452bf48e9d6ad0879bd96c554a3c40d124ac89c65fa283130f626452c86a3036eb1c6e9522b49726e4bc942c42a55b4d37b4e4e2a43da2c45a724c552af04ba2eae4967eb38984caa44c87b4aacc1fd2ab114e2cca63dcaf87d36a5c4748ed35ee8b3d88b162699b43f889c7516b332ab6070d)
(k 7 5 11 0x2b451a542158a10b0f4a851d3e0737206588b15193557c34235468f0af41dba2c446a8c4063a24afb56aa51eeb1524798e2a442a3d5a1139fab4c77e87dabc32aa429e6a3289891b351a64687f3d9d4899358187f69a6265458939a51d4d552ad107658aac4c899f63d9a87f938fb15a2b5966d1322c5f70754846a8c2beb12a58e6f1f6639fc1fd5a30444a3546bf81a561af7))
(k 8 5 14 0x7d50d0d21a08d33c3562cb27e125518b393ca460c3597071622c4fe11a374caa33157e0fe58aa4494fe264c55fa06522fca341cb1107a48a79c845cc45888b388ed5ac18683d8dd29c699bd827924a428a721a6f60ac4a30a12727d60afd8f03196599252ce02162378999cd4c5487f40ace0e2946ea044e8c52b4fea381bac819523054a32d0141cc7083994a15f82fe830794829da6c11065087f3ec1d8f037a9391ba57d5a17e1be9e53ebf390ad52e72f560854a660f03098aa55a3d4ad60b4c4c8f5539211bb390faf55889fa6b31036cfdea90aa55acb868cb1a6c77ebdc8990d44d1e1a6f51664e64a112c590c355a0a16388c9322250ac759c4dfa10a3d5666b1274ce1b211219ba1af70fa2752586ac596ef))))
(br 125
(k 8 5 12 0x27f29162eb0ad758a30b1519fdbb0315a7baa4819133dc94b749f9ba75c955a095818e6a762bbc46903539035885893f22d4f03778a926a262730be7f58952951de94846a54819fc63662a93a93317e7d0f62a4fe5fcc516ad7bc345f94560a22446a61b52941d25445620a737b04376223746e93ac137ac60613ac11279f893a5582a72562763226ca3136c1818cb27295182f593ac61b050ef99a2a89877c9447c554a4347ab044ea1a1173349dde28d1ead21abf3a847a8d0d1ba4ce1b2b1ea3061b2715a7ac56e2267374345f9a620f091df33398b126683877a54a384ab50b250bf7a87328e1b2715a11ab10d347a9ca191e49e1aad7ac569a4343745897e9d84c945189d14f0d60c9e0af9)
(br 117
(k 8 5 13 0x4e4454996e8995281fd96132a583ca4ca404850fedd40acc7a84c92594bd60e27e995352541e02a92524a4de3d67212b84a74528b17a98b2983c0c405139292765bbc8a9132b489a764a1399fc0c65c4d0e32cc51159cab49db8865ac4c50ef8ea2b3715e40e6e62a044264a9da6be4494fe44dde2260feb18388d2cd0732b765311093a853a1ba5524e425f25f4a8929bc9d52837cad0712b4ac447aa23095891d12ac122b071162a6953fb2c4753224e7f6583fb2e6e6510920f253fa0566092d4ea30711262c4d5f05)
(br 119
(k 7 5 11 0x848f77eb4c7b90d5884eac6867ec0c92925868c77ec4c49e0215a59bde1acb10915efd6990d65a26f918a56921659270ad58b4e563dc93c3463a1a8b898950fd5298aa92be2421a47daa9ee1a2270d4ddbab321a6eac47ea6e1fc1f49ac75668b868254f74d39ab60711)
(br 123
(k 8 5 15 0x1070de1fd5a83c0c415f220af983859c74388569c63a8091d7a8b386c9c8c859a661a4fdeb2907f59d2e064c459c748690d7c8869ba7ea663b6b899ec43411dafc461a1bc8721b118c899c7696ad818fd0b3869f21f2a30ca1dd46bf2d2438a94c82a532af52c445fbf63b6b89a2c528a7c0e9a0f594d443d4e2d3838d37e9073f459c3483856c4dfa17e9ebf4b386dc48ea0e1f61b4d7c86f09558b4c4ca0eb382cac23cfd898a9888898fd9986ed169af9099b74f53783f52b13389d7cdf371077aca55aa92523face3a1334304bacc3e4e669ac69f2b82837a54afc752b0b19fd741955a305622628b2c46e93156aa63a11a3ea7eb147cce1acb)
(k 7 5 10 0x9fa670d15e25d9628450aa4fd17e579670910d958c7434fd3accee22bc9f96192c260b131119b8ad44456c26564dc9bcac4dd5a83a3a276566fa791d2767f030ad9492a41533658a9054abe4af969856c54598fe41c9f90d83d2d0e21ac1039ca6830758c7412b3db1d0d21a4da6f3937c1606f5)))))))))
(br 124
(br 88
(br 110
(br 101
(br 135
(k 7 5 11 0x10d21a2cc40a9d526710219d0d4892927e1961a830a79aa0552d306f59aec86825b0d9aaa505399370e629505ae9e49c935262fb3993540aa5a62cd292524d61a6f10da68a594bed772f14a3e87d40838d4498b4cae2a41f4e251152a712b2ba661b230f539a1a26eb0cccbb9f8810aaa915239cde864c453ccaa514d9d8ac9047d4ac340f26552cdda717)
(k 8 5 12 0x12f2733f8884fee6652633386a8c9993347a0a26b2f2a3338681c4de47cb421e7f438baec4bc3fcde222b237ac32f8681eedf3d0df4f09e97ccb3f27e27ea594c862ed324212996bed764fc919fc94a42bb10d9f85f5dccea21dd2b087978ac959a5cfe2f0d14a91ca4978fb0bf174091794c8428aa90fa0fb4540cbcbe4bc79434df3369c1c4791d23e7e277255189da3c26a717dcbc5465e9d9438baee67132664cd253287f408a7cae0a0fea915325041aa67f338694b01bcaaa93ba3c9f9fe2620f4f1522a5021466518438aa61a44d1f3f9d92524ad303ec95a65f0d31955224b2b399bc928733791d1a72551c1407395a466a061409353b84ae6a9939d2c26d1f370ee4cce66f5489ccac9fa1c07db09967e0fb259597c41ea6496566f69c365ef7))
(br 93
(k 8 5 13 0x2fca4d30e6a320e06587c0cef9da3c194958ef1cb474be2729569bc9991d97a5248482cfc8e90e978879f9c44868e2b4e34325e1b50ea98988297f230c254a0a8f8189f8af94c4ddf251a6a6891bd6525192f1de4ce5f5143c1fe8643c91956a3075692524a41e5a39099956261c50d41c83a1d05929949ca2221c87895438e489a1e6598cbd1efb24287a1a2fc9197e7f34c7d8654192523b0d0ab456992126729a19c60e2466717e4fcfee53bd5a206831eafb0e7250674a95221f331cafb39832cfd0552c5867e41606bf43c416c22530732becab4312a1eb0f2abbd1f17)
(k 7 5 9 0x1322b495a661e44d2312e92ab5eeb31292520fb2b319c4948929ae9612130d2cf71783887cc487895c1d2e0f30f9b9943ba7532d3111274d34c847a744393731a5ca2a6e1c52f430dad3928ad05341d3a99919110714e9119bab4929074cb4e2f03)))
(br 86
(br 95
(k 7 5 11 0x4ea5c4a60ebb08bc54e64e87112e9911e454e663928929152527ba18bb49c939ee0e7f10f3d9438a9cd2afb14341d4213a8a9751e454e7030fb4689520e8ba35761f620e55a9c5cfe20efb06d7dc5c84a7612b7d9ce2e714e88b9221b6131316f95843cfcfe1ce1e5550918c7f36bec92892cae4650c93a866d8bc0e52e50929f499a583fa5c43533279583fca64647494c9436cdc2533595c8e06f7)
(k 8 5 13 0x43c0e70931baca310f818851c438a7566971031fc81897a472d939cd3621a633952e25428838d8652e546bec0de50e2ef5046d0deb53878ef22e8d117469dc0fe654a9ea214a110e8b9964b537d893a7f2323b0f1174694faaa4a4965649492c2497909aacc4ca0352b9fc4aa3dea4fd1704784c95defb94843cca84bac37bbc838914246f918c11ea3bd231720e97c261e8d07f3888d4a845ea3077a87f24e9fa4426c8597c25defb86aec3bd3f8a899bbe523ac3fd4499a7eef86842cec176ef9d88553c349d85dccddf2910a948f53be1a176f550ce7178789f8919fe1eef0677792509fc8ddf153fcdd4211a2773f27751234ff0d09dc3e6a21e8a9cd1af52124262a1463fa131594929091aa91b3f1770986bbdf6cb))
(br 122
(br 101
(k 8 5 12 0x4cc4a67e4ce2aeb41c06528aa7c54ceeb77c5c2eea24bc9b937979771775c1490896994ee0ca77998650ca46c5d334783890d5499422a8f2aa367e28c8b9cc21a859fcd486aa5d621b3f0a98a8a90774fcaa8d8ba3d7641c9f9d73b03ea2b439fc8cfefb1523f85461b053787f1de2a62f371de549093f87f2592d3bcbb0d4191d0911e5de5d52837cdc16648cc6839a84f62f3731c79779745496b246833ee6a2651722f4d1e5df0d4284851d429fc4dd233f83ca0d8f4318e48cfe31c8bd34f2ef3e818cce3ecff3712b3bcf21df3333c349687d22a350fa51998548935115d4ec714f230fb39823b519dccd8f2f29a22b33b0a5a23c436ea67779150f2194cf3d0678a87d9e8678eb1c8ecde86133408584cb335499c244ca58552c711e96961194debb037994921f4e273a8c5d1b0f)
(br 96
(k 8 5 13 0xff2712f2b11e2fc48e4e8586aec93a1a0de23d061c63b27428598b34e9be5eeb038a868514f11f2737a760a09182a742469b9293b8a9f57f03053c34e21750d4a90d0ebb5c9cfa1f447a1a11e63a0c794290310247bacfb278b8a9a4499cec4acfb51838255370d274869372b0b34e9173cbae5e31c9d08f4c8389ee2f032ee870f13a0e61cd3b210bb95c344b4fa4852d839fea226e5d0fe519022fce67d12e518734d91711e25d2b9fc14e29da18790ba91cdc48cadcbe5a1cc773c93b0632dabf39cbd054a895102a742c345f9062fd2b38851c5c25e4a4192b154e3053b86f20ebf4aa764efb)
(k 8 5 13 0x48c518952531513f4a6871747bec29a93a84e28e90f032a5652fb043e4630cb5427116621e8f9dc9cba0ba731fc1fe2e3d93b2ea0c829177d9330af2393a161a11f331f64152b2b4753b08328a1e57c8c4a9061c55e4142560696bed1f1746c1c8782751f3b11e11f274ec148ec1e06c70977d89713a9112a5da4e09d9b976768f07f4e865177531f4818e6524654aa751efb9289909d59d2c5d8b384c9c399761cc31a5c27e9594aee8612a7f0fa879cc9711a08b9ccff4d4aa3c4e8af13a972ec8e43c8798c96c5ce671a88711022752f3f93bec53498cfce22da715a686496961f49d12e9918e31d3a2351d3289d4c91c879251be4e5d9d89991c0e0ebf)))
(br 134
(k 8 5 14 0x304878a8c3e2e1e47f3eb2c11d95b2d4ef703bb4e0a13638c1459d5dd6182415471322e4bc91bbcfad3638939f5130fad35fa748989b41418e6a55d6648d36830f68d7587792d4244b50932cf5f622e8f82bac1fcfaf7031bec823e89942454d46462a62e234468fb3b7b8fb2a44cc8c4291b1777c3d964b50915293917a78849fc8732936832128d1338b8650659c4ca4108597c25f6ef5d882a0e7f0ff135f86726c4e525234fa21237a6e5ef741c9f93f7b9330cb257784e65b311027d8783fcfc378a99964aef918870c13988d4d9bc214deef978424cb0f0452091aef8bb2da695)
(br 130
(k 8 5 10 0x34c36b043689da294b071a648df62272f8487b2342768b2734e2e2147da2e8f20c429094acfe6d65bac5f8f71f6bb839151cc850fe832524a48195b4c21676f765d244a89cc4c4eb1d463ecf728abb1f7278383e91a51a0ef765a84658cb4a52a41c8f28625a619d90acb1a641c20f4b97b2d8ea53e8bf4bc26d7f2312a6389519437c9d7e09b29afe470312a25e9d907419f58e0da991238383bca63a715fb4d3b25)
(k 8 5 13 0x32c31e073b22eef20e4e4929f45998ebb65a8423cbb1a647a859618ed30698d346c5cbb65a540c73ec9596a177c542fc60ca45f84c6974d69b1cda34c819f640c599f7270da8bb4e0ebf4e8378a594bec818534ab297da3483a2e8484bce65245d4cc1da612532a3c848a56092b24a6547ca5f6bb0ba40c96c9ca6b4cde1ed031a623d1a618b827439a347ba2c1c2362681a3e124b48b9fd2727490b044945793b31a9c1df6bf4a9072342360e811178388abec41df71746a3c818657d88d24a810d3929f61f7259da2e9d11a45d027b021f2b39d35f6235038b8bb93a3e0ebf0a3898bb11e9d9288ba5a25abf9192d25a4cc8e4ebb83b1d42e5))))))
(br 99
(br 139
(k 7 5 11 0xd31fa49d2389a84698bb46943310ff010c141450c3e060bb3c8a92451b0f65bd450c52e7afd89889a243fc1c97bf576224c53f47e899508fa7f18a7ec3c548874ea3e0643c52e1e43d76fd0750a5db6427906f89a2576c509099d2d8784799d0a04190974244bb2d37aa59640c8887b1ae7203f35d2e0eaf01be42cb44aa5a6dd)
(br 145
(k 8 5 12 0x2220f29b65c041f4d36589b0fb411d44b9429913d93a9f0580c1c4492750c4c3962625f314154e136a109b4cc16022841b54269c164af71324d9134564a2cc1ed8b3b11a9b8888aa846992d4c877226422427751aa596ef16620a6f81a2634c82865152d387a6e5e44c2a27d89abcef5193f25a99a42314f253e0a2c2850b34cd0e621e454a46270f6592118a544ff031324398a50c8798c3c3d8a39084dc3d0aef8884c83ba665e3f890912cb37aa4265a60f6d33eabe0edd)
(br 157
(br 135
(k 8 5 14 0x3749914e2a311485bb0314f7a8f705067a5d97bd54e2144858b117784b2535d2d73115efd15f116eb4c54842cf4c5132dd1324788d44823e6289a098416c8b59976a17e8e5176dd839831323a1e5fa1e49b9851a0857e9e43c93730a367a06144898c74fd3a93d369049e97436a0a4b494acdfa795087944453d41378f22863b2162848a3483860b4c8d9788b25e425d0970da3148f9e9bd8234cc3050bb969e5ea34c4f5a66f0f2449290df4f59a2c10a6f7e87962a9c59952996e8790de77acc25c6f838d325a797ab04facb)
(k 7 5 12 0x8eb148890565bdc2a64a0fad37a8fd167116e8f53f8b486d50c944e5820a7c1582d30daa192bd421c92c8552dd47c0c828fd1226b1328f1417e8791417e996b3358a0bf5424126627465d445dbf4de5cc997791e652662bc998efa0c449fb2e425045086f88dcd3797a25bb130971523f4a9a79bd96494971663164a6f27b138293310a53c47512cb37aa497abdbb07))
(k 8 5 12 0x222d3222f70f61bb113f90520af511190b751f031fa12724f6f9ca860a3f49e8cb2508559a2c44946bb0990866f47b2dbb1309783a1e375111116ec1c6e98a3752d1ba75808a97ac3c5747ad04729ba79116174fa7518a988a90f35d1ec576ea661f43658a344482bdc4588b4391147437553314c88799c3c53dea0de4d8753ebd44a5eaa96581acc22663b4b12937932a96e8a10c21eec136c146ea533392c1da60a14588d65927176658cbb5a860ae5166087951219dd32a9658ef1d47ec9450494ccd96505fa6f5db76272f))))
(br 78
(k 6 5 9 0xa341d5f01136105369bc82916d37a87da6c36887a1c6d7ab4cfa11737107430b20ff3720e0afb20a3e8dad311a06d92c15034dbad8ac1)
(br 71
(br 96
(k 8 5 13 0x8bbac3f62644d17758319b47b8da9b81cdc7a8f581831bd59621c751fa9514e12b9bb2d2a6d50895095a0cdd1a3ac9bb2c3183598e6e8d978969eaeb18a3d4cecb1d6878bc3c908a1929219593707aa562e6787887b2e2618c319bc8d0a129e1e939b44d91a04136a6cdf2f1ea28e4e29c53cf429e7a8326e8d0ee46829a0c9594e6f368f58b17758fd28c18cda49536a113d3694627a6d28e2ec5272f581c14234d60fe950faa30a33fbd686242a7c148b8a11399ec5e42e51474f54f829469bbd64efb25621e0a4ac5387f20e6d9ec7542206872ab3b1964ee566320e7e90736a8483a564a43c879273ecc73d2220da6f24ec582cac62a221b495a7a9582cbdd61bc750ea610cb878cb1bca78e98c8a90f41e5a20ea3107518f4c67d20e40d0fa789690b0f659b5ead3)
(k 6 5 10 0x6712b17196dd548dd518dd12f2260aeb57841e2244abc4390725f0f092cee7a8ec851137aa5a6c5))
(br 148
(br 43
(k 8 5 13 0x34c5921e69b741b49b83877a0c83cb4484f2614a881a0e6d0d397bbd429912d939ba44c5f10522efb7a9396e9fcc2a310f3094209533845a5543170c30f6ebf4379ba3bc77bed2222aef0fba1c8422ddf1350ab44c91d1a6a341cad0fb51b743f5ba21f2f28d0717631bf5a7312084ad3d40dfaa71ba0c71d4c825efb90bbd135685b7eaed42c50bb4595283a0a0ad518fb5d8bb69854bac7d890b160abb22ed337dbc56bde5e2ec5dbecd30bb998bb75890b15a6671f66982855b211532333c55de22a8b0ee1de42a902550ab422c795087727653d176ea2c968d36e9e642bb87b2c43c5060b3d20b072727b9fb250e5a4bed2a1b487a5e630b690c1497c4c40cfa1e42dc14d336c958a21e7bc4c93bed5a40c7e90f31b2d42c1)
(k 8 5 12 0x7bbf40c241bddbaa911577a0a1faa1878485528bc3dba8b1464552e1faf725d4213397c5489a1ef748ab43761e25c4f4f2cb11d3b8daa91134bab454b746ea061faa769cc48225c3c9967ea9d42c511d89895518a123a50b159626d359291d45c8b87da2e959fa8c27e91415f68bb2c1f72126cff077a9172424862ed322a50d2f90bec1bd619e9414f62e196617ec3dde2b50f3f44588b8cea91e5964bd4656883d74659a41a68b65ce4632120e486729290f22f077e985babb))
(k 7 5 9 0xa93dc8b9de37552671ba152dd0a945dba6f8787e9178aa85de8b1461ee6f08b8bc3e721170f286979461bc4fdf68748bbe2a08b87bf48a84fd0f159187bc3e76ef4bab40f2974c845ec3210f23f60a9722a97821c562e8b6589b3f488b2c44a8d5222c22d96a12869789922a874b8fb51bbd5ac5))))))
(br 125
(br 134
(br 105
(k 7 5 9 0x1ec2148195a8c3889b6e8713742ca45024ab04cb19641d7232d3a32c5255196c1d2a4d5ba14f96c1dcb1712b9d8c12573b2f81be0ecb3052a1973b05cca6762e425e765f90a05ba09542afc4a8e24e50ab913942a8dcb2f)
(k 8 5 15 0x185027f122bb1761dc919fd9608f9faec3ba6dba7d17e26cbf0fecb40841847c0dba9b11e3d582bf1ba1c4dd32b2cee9d15e32cc122eaf7585460e60cec30606a3c9c60cbdee4ac47972608bb08f959199fae55eeb19632d72f7ae8f54e9ca182bf12f7bb2c3d596394f5a8aecee8d1ca4c97614e9b2744685b4844e90536dd1c5820e6f71fc20f277b9dd966d24e49ce620e7a9fd3224ef53d82764f071ed7207332a5a12583cedee1eb2d3dc919de4e7f65841cb2968732a30790bd5820dd2351e4c9f47591a65ae449c8bd460ef55da543049d12209193cec1cc8a5f5cbdc20e5f5f87f0fe3051f270fe3ad1ef765bd5022ec3fa74c12421972724f07a8bd4242f509398cff076593520f275fbdd2a12abf2449cae5ca85))
(br 114
(k 7 5 9 0x4ec1c36b042760f4908f5da843f89cc4d21478711a6524852928c4d672254d28f5db741953a256329c5ba0be530be65089a42716ecd432a42d397893a543f917478ca1652a9d051c869e277393885f25e7b2727169b760eb9)
(br 74
(k 8 5 13 0x247290b6ca64b0720e429d6b9212424535d711496a60f72be5e9b49e6e2127313a5b5ba7194b047a87e37502284f54c8f542883bd51ebb06f83869c1d722758227460bdc60abdea1b52b1ea1bd37530cb5cb4dd63dc5bce61cdeac10d365982bb6e8cb1723758229abf0f542b04b6f7196eb0eb5c8dd60abc1fd9637582d39d85cd2426e92eb25a1d6cb3053af50bb65982dd91c845d8d311ebb90837582af1ba15e47c866ebb7a80ca714ea3c5781cd1b5347aec49d4a6e84ed45eac120e4b622121a9c1e92b975c5c5d9237b8b91babb8889d3d44a4e64e9bc6e86f938dd46a3d8303)
(k 7 5 11 0xcb0fa29ccb1c6a71911e2ee7e20e5f1fda623c2fc1d5eb90a19e9829d09d7581f546eb2764e49d7e20d82f51960eec111a8f5d83dc5483c85a6dd023d727bc44c146838afd3a1731117660a3dba13ac109d5f84846f2ac9582f511e2428f4e89ca3d76dd3b89912938afc9289d6eb04db03))))
(br 117
(br 139
(br 92
(k 7 5 12 0xe907969a9469a74748a352869cad0a630bb34c839d2656e90f34c47aece904569b2c3a5228311e115d2af1a60f2d395c1d1a810fe232791fd4a05f93b2c9ea1a19506e94e86f0be1073d7493b83a750ab32261be1a275d21428f6589d9a83f91ebb22a47abd1a18c37b2da695)
(k 8 5 12 0x7146a04215d26e8b20e28d40a3c34d021ba810e30d36a9c9a9034090a1c44286f8c8e28327a40e32dd4eacc23dea1c61a434da41d3a257453d5ba20ee911e41dd2af41874c1d1a69a5411e8d08f46d441028f46c34729192365e1027f23e0ea18984651a8109b8309f6731940a3c839ca0caaf23ce546c35060fe8110241c441028d41b044688d26e9ac35028f6e8106f53d88d95b0446a1a11e8d95c4441847cb6424ad0d2bc8f46c1d2abb232428850fa42c3e1a49c8997d3a04287d4ec4d4b34cbf2f1359b8612eca49e61b0f0fa2edba10f9b9547d44d1a8f40811b359b89d54446bd61a670e621b0f0e6d3429bc4289d6e873214c620e4e3d4c146a3d2acb))
(br 151
(k 7 5 9 0x379a707057d4cde10a6f65bd4478d35c86f1bb35252d34c84ec3c60a6c43d8223d768d15ea28e95c93d94b4e132b1ba4a88d2264251aa1212955d86e98d095cb946e88ca14c14e8b90da4e9bc60a6c1e44bc4d3b19848bb3744a9bb290e29d4c8990939bd0ab932cfab3)
(br 145
(k 7 5 10 0x3055e182af10a215830f95842b067ea70e93054e2e4fe086b754e20c87a9cdec136c0c749426085cba612e51d21f488c3432a8532424e95c84dd14f50de34d02206399bcf6a7256275eb096088507f1eb0f86a12631428487d0fa88ca69e43488a735d284214ca1f488ca4855cd3cde4f4869bc53a341fe722e4ded310a4ca133587cad9695)
(k 8 5 13 0x1070264bebb0a72f8dec13d929142991bd9683cac205424252a29c40b7489817d4e7b95a0e9560893ba5075cb941ea53dd3272983fc4c3fc9d962154f1366f83acc3e8dd88899425d2212e9213115c836ba489a6e651663d492c137c0c9384eb747aa544d8834fe4e41c0fe9541cfed6bb12a428f54acfecb4c89505f4292a7132c17d1ab953c34748dd2ccfa0fb0d08386b941ea83c34c620f2750a55320594eacc34dba21a61166479bcd34aa64478f211f038c92b102368f586a1486a54e217da6a76090710742acc5792a41d6628c83ace827d1d24447488d47c0d0210ae959a9d7207969c3c1f4fe43e5a938f5908d31a64787f21a8534cde990de34d0aa795a54535ea4348c9be0e242a09f43f90d4c90d53c9c214de2154f3587acd973b))))
(br 123
(br 101
(k 8 5 12 0x34cee7a87f59d0c1bc4aa658228496c9410d828f24a6eb4c235821a6615292a6fa7cac4644c94992c1c9286d8c88cd44a4c960e6f63830b7442ace860b35cc3c5993b2516b0909b64a6f17da70721a52d63ae81a6b9a0d8e1e34c4e8b9698de7392d34204da255a6495462650f26b251429539b76572f10a30426c60b4cc2dd538304c7251baf510a9286f106f50c2dd06f92c1cc70d0c13766e274b90854ccd61e19c7f6990708247b0469a14df2b4a83fa149c9ea2566f4d64a272369bc9abd69aa5046c36560df357ab0442a9e12aa525a1fe727d46c1d8f3b)
(br 105
(k 7 5 10 0x1733b247071412472583972274919cc4ec95832b0275bac18c83f87160a745ca5413a9b378855fc8e4b03123a587d3164869e652fe768c80e26f979074b838a0c1d1907d83ae4979094fc84ca4da12a6d1467d5293b183030fe854ec9656c70fa4d8a72544860ec712a2554ec195863a8c4e92a17c3792a9b53b06770d)
(k 8 5 12 0x2127f0febf07f6383d925849fd834b0996e9255fa6c2144ec9c4bc8d7e21410a955fa6493c960e09d9389d12b25848dd0f65f4cd1c1026309d4bc647e0e29d132dd2fcbd832b09dc362213aa51323d88c9ecdf239282472595a8c889279293b6ea3d722547ac244e8952361a14e274e2837a8956ecec20dea0553ba748d3892b2352a12b0d3754f5384ac3450677371ba4e84ac349d9dc944844ec94164da4ac36774f4d9bd8249432a652b1ba374954c8978884a9274eb044ea5c47b74254fe4d8712444a9bd826d92ced7f03)))
(br 122
(k 8 5 14 0x8525c429212429586884d553ac121a4fd3a63caca490d6090d21ae99d8e991aeca090d3766a13563d251a0e62348147c9c6e92b37a18dd14952a6ac797821c5c8b830b04859ea545390ab3037b052a21a7d599fc60846c5d1e45d66bb117478831667d13d2ba9cf210a6f9a8852eca492a124b2a546b1e761664c9fc45e7a2bb4b908851fd35a4c3646cb24e485822543786f4ab1e562529524ac74348694390d1d171218b92b496522561b235d86ea6c4ed255d82a34b9da358f2d21a05bec72b63d051a436a30f0fe86890a664643e572765c1c286519f652479291669d0e68f5f87d294a363823273379f48787347a340d26f4eacc4693a9711e5290991a1abb13a4ba46bf748c70409c54f0d2942d877479320ee59294de9d1411418bd0dba5452186a558303)
(br 116
(br 129
(br 139
(k 7 5 10 0x43c51a3c2266d4688f4e8b353672c7048cddba4eafc378a34791328c235828f63d2c2756611a5299c2951a6ea3d72276dd14c465ba8f5f9ac1bd3a478a713a212b39e88d2bf13b09fc8f5c88c9bc27719468954ea3d8e7b)
(br 145
(k 7 5 10 0x13d0dd5da7651c944dd1b0911a4a87d52d3c9ea4a2349d8490d0953db1ca5a79bc2657629c4d9327f27a4ac63a9e7631ca5a79bcf627a2969ea70d326e7a172a5a7c94cf0f1ba6393a31c869b50a275321b494a6ca6bf)
(k 8 5 11 0x4e434e56dd18f4f0f61b50d5da642ee6e0f6c713dadae64e275411733d29e1b463a362aa195c244e85310950d5e564355b4acf62944ec2438d3d82294dd0fa6ed7d766f176306c2139a5b04bb8c919232bb9b85356cbb2941c44da74de27506c19382328d84c54a512a1c49537b06568f1a63d94a29d2b176599829586847a9c29c65639eca512ac14686f17e810bb5f84cc34df2b1823050244452c666f256e8bf17eb314a2fdba7d0bf59a645983facd7e1a44a89192b04329ed8e6f4e82cd8e9927a30652a726e4c8991f58e7f1373290f8689d1370d10d4dd3c43d224a4aea76083e92a878fc5392a670b23e882329ed8e6f086a6edd928dd4cafcdb3b)))
(br 135
(k 8 5 13 0x5fb4c50465a74e54364e31d1b1318e31d66254296827d12a255ba9969a261675d1ca59cf6132b196698d34e852b2c69aec34d974f3e8d306536aed3219669a9c6987f2ecfa5ca561a0a75cb4dca2562653a454c146b2c29d82292a78ab4d8e10793a1432d3a32d0a1b5769924ea759cec2644eca5965d852d3c9daee862645dd4c4cca5a626543212375720de7f2123fa5d3b495985cc25ca23acb2ec32d36a708ea6e92a8c949ea4e29d0a12e5fd44a5c9d674f8690709d379ecbb32c429154b4839f45c8379b4fb0d4a8992153ad30f68494e29d968d63c8c4f676374a53d8a5a18c12965617e45493ce6c3430836389513d60a0e1a31ca53dcec6086eafe1a52cada613a13a8f6386d11e9d50c9c296f619493cac31c8d8e13b4339a34a193d9d93b2560c26d246859dc34c652b4d9717)
(k 8 5 11 0x6ec3484a2ee50de27457cf6869fe4eb304ea5e4e08146a3d46c122a3050d2cc86c8cfe1bb0d51b2c4ace59686e9be324248acec6ea1a425ca3950959d1cfebb2123b83488ab2e126d9a8959f46586f9795e6d9388b88593c342652b979766d728cb4646092f5992f274e9093048aabc47a468ab2d1ac71236391318e47656d30852857634c89ced8e7da0869b1c474b34ba7424669dad769507159a1a34c699ec36aedca34c699ec95a1abb4ac9d320c746cb48aacc96846a049529496b1c4b6a26ba592d0faa4c54a525b1d95b4e2f07)))
(k 5 5 8 0x11722ebb2562fe1b1108ba3dba2544891d4a42c9bc954da9e1ac1)))))))))))
(br 139
(br 61
(br 94
(br 105
(br 93
(k 8 5 14 0x869f4f92524643167b5386bbc416c23b63262bf4434414fa7ec4dda77a043f459ca44287989935495670d778fd26a7eca4495df0d76889a143fbbcfd39ab43160e315063e462a047cca62631483bf46295a4fe37039289fc6e023f4598fa48cfd56c4dda2cca78af329252874d5698b29089283019e901578c53c9631b77a6483848bbd8a3f55a1baf91faed08eef328dd24afd0872cbb4ef8d91522622e0f1907f88b748cbb4728e589bf489bbd02a5162404fd14a65094b0481848817e881132f94064e3f50d9d8b120426503093f420683018dacc329dc205794c9fdde3f477a269289156859c95fb290cb0d27a41858a14fd928849096eacd2d1fc7777c6dda95)
(br 87
(br 76
(k 7 5 12 0x2750772c4c4d622ef2264266a46d137787dcd5db311ca1faeda48988fba8bb44c52376ca62619459c4ddead0737d872d05fa1f6ed0fb76b1c7c9ccfa3ec379f456bac4a62658bbce3252129387d1db2f7c8ed7d90722425a7f83a62713b41e4aefb638f91de445f6ad16a779257cacc7d8e57c9c65220a7112582ce498bb4ef2625be22828889147135bee36dd041839de0e583c14bf639053be3701)
(k 8 5 14 0x13d3ec7dc1cfd13d419df5314b839073f6920a5c85f3071f2485f7116eb1c9888abae9224288bedba079a6cf5df1b040bedca4844751997a4a1bc978512d67a890899ea3e8390b9475a464365a504e5928f69620c90a27791c26b08651c8da2be6721f3131de0f946c4c9f3b03fc6d66173051f313449cdfa9d2124b5f64948125b0d75894a32fb2370914d759137691b77c355a3942fbac0feb9728ea3746ec35f25d20a8d882ae65a710e55c94a0ba7dae65a3ae372518e94877b14469d6a5b96121db2f25f1324a70d2e1aad25240941415ca8489d8efa9c365a14b5920a718d9252041c4dd2870187a12c7aec44c21dea3d0c40973131df3b46c728792530d7788683d979747913d929adf6ad9382c676808a57c886a7aeb82c4449511147445720be5b40c15d70720a8983be32869725d9dbf67291))
(br 89
(k 8 5 13 0x554448981fd0e4a4f307116194ff135c8969130fe873cae64aa525286a5e1354b5726d89a74949161fd410ca8b439351ce129506f3c886c1cfe17cb79bc40e0e7e9fd3a24afd52814b2f94a65baf9097a2273969114bd4b848ad0ee9d7e90d13b1b87bb4a9a8e1537ea949d0ca4e9b4feb78919ac264a3da686579390d12a17313254fefd0fd4e93d5292b0f04ec356213b0d3c93d4068f279d8404fd3090d3c99c264a533d4c4a9fab79ac4345958842a033d4e8b95292a7f8d856a641ce3e952027ea742e53a4a81ce3e915697c4c8379cc43522ad1257ca02992bc9c435623c858b043cbf53a2243ca0456840d2512613e54a4a9fe96ef)
(k 7 5 9 0x23e8508742b943f6860a67f1722249570bf60e3f44490b430f36f107449bdf6a514a1e5f63eddaad03fbe60e44d1f3ec38894c24f2ed073709f6915687f1257d8dd154a59f7295a9390fec756bb532bf))))
(br 93
(br 135
(k 8 5 14 0x1fa808eb3bcfa810ed3c87141a3c7c87e838ad48c8e27988cadda0ef6e87141d0d0310d8dad51e21a88bac444e68abbc82bf5123f420aaf889e448df275a1d1aa70e249492cae5220d25868fd0e293871496a30d7692510a32966b177a647087f82859906dd3c9031f4dd948890faed3f58e1baed3be36a52464ad1918e8d95346ce74328693c8dda1c48dd0c1be1ab3778fd14eeb088c6e86ef4684692991be463c0dbaad12394a2204961a949fe472b20dd62b44451f2b14914995ad4e6525667f21a4ad436e9c4fd769110790dd76ab6374311b58a0c328f2444dd53acdde95)
(br 145
(k 7 5 10 0x6ea0446cfe63c049ea4a0fe38ad51b31e029923292a1a0ca995786eabc48c660eed21220ac122231509958c592d4d0215a4ca3426495a9cff0539854462c967f0586bac41d2a2b51a315071c228a8d88d4e1a11f4ab744355a57a342b51aeb39853a0c295433fc1d8ef9)
(br 110
(k 8 5 11 0x226a523e204af9fd4a20c1b4de1bebead47c0c4345895a9515aa509558884a34154df2756a3e2621c46a9c314dea51115386f1fc4c5ca8d56a3e06f90af20e86296ad20e954bc48abc969271fd5e4255a8f89bb429e0a29c52c1c4454e24aa737d4d0225452c1e523143fa5493a22a786bac8894b8d95e4ac3ae9a52e86599254e25452e268f1828d91e75568569cc9288f57852d2aad84c4df22bc5792a1c56283040d2c4e6974f4aacc30696418b14ac4e1aef)
(k 8 5 11 0xa99117e8fd40d4ee5056bf53189bbc234a51da3154a91409313b4769823f51aa74781e5021e53f4788152b960683041c4488a963221d1b1138cc4422d02a5226a0a66024448cc1dda25a71040a250388a0e8d75ad4608c143837a248331c9d841a3e06a78c80fea5b188d21ca5846be64e2228d9fa9d1f138084aacc8311e11f193e8fd1fc3f5068f4aa1b137681fe2695111254fe468539bd8a810a8b054e20e7e31488a342051a8357c35d705))))
(br 89
(br 129
(k 7 5 11 0x16ae113a22c48ec2102559ea760a2328b27a465169d5a9051c4fd1fa0ce2a8e30593a7422d6a1c55b19d3b5f379254a4939199e8835c94b94a9e1e2241e5026d26a2e6be2e905224ae83a540be2a8a70f3c89ec4432912b504aa04aedd8d8b594a945c94a49c3ccf56a504b12e4449633d82a74fee9)
(br 141
(k 8 5 13 0x4f49ecae0a7f09fa54feed01fe82857497efd27a0ca37a557ee1052b743c94a11301504a494a852cb392ec1414a8582a5b513f82e50a4710a2e52a2154a7f282294f24b46144a9dfa0b9445faa72a227486a255e254888854b6a2e94356a0aa91295356e9fddb0f13a2c4ca2948744899212428de9513a32861528734a8fd13b4c6eb0d27b2542a9c92844a94c27f3c84bd0a494e6222e957a6497a2210a15cfe371e4ca950ed444408badcd4b248ed3ad852a1da7548c25baef)
(k 8 5 12 0x39829cf2737cb74709191dae1a58dd0f93cd2ddeaf0f225b050a59e4e61e5292d85b0b620ba4aaef21a4953a578e90b9779e4e6715391121aa58ad50d4b6ebbc4355aed1295288949d4b5252a0f253129399b53ae93fc3c7e8fd7092917e233113f54e2c436c445fbf4feed14a28309239290f2b90fd5ca94a4a1a1c56a3ca74fee987cac5a83f532ed5f85b1d27e92f3a4fd2a9bcadbbc7e8fd4aafc254869114ab75f2255de2be4a56a16295c35ba9520a959629d749fe4e264838911cc4889183d2cfe2fdfaed23229c4e9fe9613b272d84ea25062944164e38a64a5880ad4e69d3684153a7f84ba48490d10943696996ebbd5f13)))
(br 117
(br 83
(br 70
(k 7 5 10 0x43429eb14c61282858a15071b07f42a0643ce54d6120af9cc35030fe44d5e44c91cf4bf35829511071b274283054ea05122e410ab191c355ae90fe5c93222afb57858d1485544a621c8127e850a643551829d2af418329355ccc42e66b3d818ef1f2204b9829fc41523123a2bbcc2af1de3e41135fb7c14fe1026157dae2711)
(br 98
(k 5 5 7 0x415ba7f020a760b4f10591cac3f9093ed0a2bc57995071b236ad)
(k 8 5 15 0x10546c4852b111d246c46e0ac14a91b3a53a410992fab43ca4606f919e52a1bc3a45b37c147492b92c3d3a1948787332a5491a256a2223a512b51d215e8392891abcb1269610af41c967e4fc209164c962af89c14116872c61e2751b9f888c4c8357bee6a7124e17288c949ec9e063045cc444e4254e7516089988c3420472a267ae9132123958bd3b251d24d64a13b2581a94578951ca89af852ede897496f92c4c2567a254ca48d1d4487488899452a26272709d929d303a89e60a27b231330314a2e45ca9607356e9fca08ba275024f622115214a70d91846d133d09d2149299474a261b2341856c341ce1b1b0ad4a8af9184c89956c34a5abe2725112254e614589a255e236a2cf441c3d0b117d89ea62790f243d643c93d4493d27a794ac448da0c8d8af8a931132951d28986c8dbaef)))
(k 8 5 12 0x1df1b18a1e48ac4572910f2374829c66a2c5de992742b4b115add22ab93f8538fa3490a8a0b73f08d9ad160a1332518b2f48462cfdf61730520a711096ebbc3760ec51028d0b9829de37483a458a20488a0ab94693eba21aad27456a6482c1c2046f4c8b54e86f1029d46ba696434a38b9aecd42e522c51722458a245dedd2d41be1a3144d61a1c5730548a36731318a1dc8f94c88c4c2361a62a040a70523622b948877ba53a83))
(br 125
(k 8 5 14 0x90b944e91ab10ba4fe7a386324d57f13a29460a069d8ca3e1e0554ec3c216a61127927636ef33892b0490c45293f44e88d58c3c40e0a174ed9e93d0aa790e22d9b4ca8f63a9c7e88f2e838b051124efd2c5221c3073f53a20436a3c4451b3167a29672c64890fd82c1ce2910ca174e24f458996360e34b296e1839fa9d35893c4c9287a6d0c12a9c28acf438a367ea7412d86bbc77c651e0e5464e21e5c3251c2528964847ec11de86a0afd938b1309943bce2708ef0f2e10e246c56223bdfa8953abc23e8e3981db0f3991ba3ab57e11b150795bd32731ca4fe6a4451a1cdfa0e66d31439bf4860e76f2bc4d5e079569fa2547938a3c23e961e4e1a9872cc438be42251eb53749e9e6870f16a1c4ca1c4fd82870cf4f2af102478fd286494c1a5b955f13046cf48727a5f8789f8e66d47c0d4e8b)
(k 6 5 10 0x27a4d5d30520b1b0829bac53f81c51974ad474b751e5b1ca0ae232b547cfc172dd369fdd34b101375f24147ea52988a0a8753929e5ca23421488ad42ab763246d4c1b4f246ae446559a5ca5d30f))))))
(br 112
(br 93
(br 82
(k 8 5 13 0x4f45091af93b42cdfa831ca509a729222979239f843b2e020fe41acc22ebe52e3e1f50623f49163a4d7cb7d2d2f37c1416777151bb9be3e4b51f4ecfe21e5ed37eae4509018a91f829012e44097289037d74fa147454a51b192b4304b98f88fa0450906b99c8a0c06373d7288331c182b19e9019fa0b1b7a8b917254e7b1f13d4a4a18feb927b538fb4dfb031f227b018cbbc80a2a485de1a7614adda40463a0a5b1a646c8380a1dfa5253b0921e48d1426357d0c96841ac521a1bbc485121968da18fd81b1deb0f)
(br 80
(k 8 5 15 0xf9057c8df2c517e20680c6c207398ca0546e528a515ca226a3978ef8dbb417f394094524e87de59640637051da38915a191580905818810d340be626fd0e6779037e8ef2fc41c1636f510521e76cbc17f134ae0a3be3b392463e505938ed87c945991f81cf434dca42bf43f63f45408830e2414f91f2e532a2c4149a5aa04414e66d478ed26a495db431fa811ea0f59ec8d4682c0c87bbe36991064797240d2311ee511ead7c919494e5778e516705768ef21f2515e2be6a72c6deab1)
(k 8 5 12 0x214c51da43d06b9081c6622b50fe41872ae4809dc7ac0d6aa32261f3231fb13488899c4f5172479eb035aab43e6261257c8b369ab5223b4831cab551ac4628c5388c54084b636f5286ef0c586c4c22dea73206226267c881a265b3b8ef0337296b1311372c0cb28f568f92470320677c449e88f0e23ea0632b51168790f7790510387c55fab910f21e869192381881c64ef172a5a2e26ad538572041035b919fc568f95f8732b448d3f22afe1a4643fc144057eb540c4c8890289bbd468d10d7e886c15ca18e7d246729231670512591c3ddb0d58863903051f28297ea3628435cb23065458b37e848e270d7cafc49636d35693d11356c0c89bb56a13d46a0a0db0547c0c7688313536c0ec23b45688f5ad0c5888d1da79a1bbe363b52386c3dea99)))
(br 105
(br 86
(k 6 5 10 0x10d4685c93cbf27e2947e5f95c4291a2e54a7f5184694ae557bec5190d598af04c9adcacb15e4c89512b0d9fafdf6ed083d2cb9278b9184fe3955e4445712ac15193232c4a9951b2e54afd)
(br 82
(k 7 5 11 0x7f83ae425519609075a89688572885254d65f25a7f0fe21d12969060fb4397c309fcf2fd5ca8c41e7a92a2a7691314b979bc89879226b9494df6f03ccf4de0deb98986f0df13929ac2252a92830a529cc1c1e492a726530c4d727f05f4a87f9286f54d7213d2fd0d5365844ae6771f7eacc6590716640b2d423e4fd1fb491ca3f47ec1d8e06b76c647e92707a309adf73d40b2d12af)
(br 78
(k 7 5 11 0x47d0afd07741cc105743ae4238d72f278838fd448fb5cdbc42cbc2e4c7589acbe1237292b0726a205f64ab047d87545962b93fa8c4b61a768808ef1f20a988fd809bd32b31960ed9ccc4b921a408e5b78e598b2df62250d3e44644ccf6962de98d844c91a2332f1ed2e7e52d432464d0ca2e901285033f9cb960e2e49e9425c93c5c9cdfaaf)
(k 8 5 14 0x3943f83fbed12394ed5887907d8fb4295c7f43b95720fb3f09ca060e8d3b45c846a971b20eb972902fb5aa8c7e8e518e7d5893126272c056a990b9408bf4287d8fa3ecfd4295eb910746d1a205f24d4817d9fa1fa85098c6d1a4b204fe3f63ebf72840abc8f821663257d846ca5fabf7689a8fa8740c4967a25b355189926b2527b3180bec59a3628d1b1ca8dcc5f6ed5aa843b4990ed4347eae6263b4259daa10ed589941760e42ae5f68720e4c8b141c7d7e1dabf07f7eb04c705a8bf41c8a813fa35461033d10558c34284b91725d3f89dc7d32fd0a5b2e127ebb56695))))
(br 89
(k 8 5 15 0x81b041eaa358bb476837c0dea9d107a5a065ca943f901206cb4c8b097d2a2bc1125b4ec0c404fe464f581b1c8aae54a172275966704eb043047ca767afd8197caf418c7304454f56390342596236f560a54236f5608ed2029d1cd0329d8e992062547ecf4405024c92b3908b4ac547ac0d8e3f51b2249d22d72a537c1422a77d2d5e0a580bbe4e4144ebf6061054560eed09ec7e0614e194fea59c8a596bf572a102550f1b8391b60ad43b58e4269631c569da7ed2e562bca33f4254ba255627e9fe3607ed2e1b3f0ad3fc9e26bf)
(br 81
(br 95
(k 8 5 11 0x2847d1eae512a2b5ca4a6b65d13d7ac8c9f923252a17aa049f93f729021cc4abb4508474aa04254e612a737684d0e69540914399da12a50c6d02f53f88112a255da4a5034b17348c728f54aca49ca04ff3f10a404ba2965d4a871285031b2bbec4e4fd24e446521f73f25afd86914ff13038ad5da0813fc9c769034b868415da7f1fa4ac36262844098447502853f41fd160719c8fd4295d2a4347d40bee3699)
(br 99
(k 3 5 7 0x18485234be57c1503)
(br 92
(k 7 5 11 0x8130891bb5421024abb56a7f3bc508832786110776ad441dda215faa13f9df1314e589199191b16a40cfc20eb59cd7c43c8cfe1fdfb0310a2b56a20e7d0fead10a798894b0be1d4ff3f7682258b1b7788dbbc8dcbc2b507279075085d14e853ccfdca4342470d272ed8395ae55888713a40cae5f18aef05d4393a7f07f4090310ee51fe0eb520d4afb)
(br 98
(k 8 5 11 0x9cc0d2b05a9c672484e53e6960ba79528593e491b9507093a965e83bd51afb09e91ab581923247037287921c48dcb2d07f72ab4294b22252a175ca8d7d877a0c3ec72bd4beb51dea50a17a8f57787dcfc7f72a34931b236418ad7d8a720c7614f230a777a0d3241c46e0a18257c9c24885acc6df65d1de215f71110a838e50af4495a35bbe372346c340b545d2dea21b237789ac644e67e2560af910d91bbe261235a9054694a52c5ac8c9f3f1ca22d1a529fe060e59fa1c46c864293f16a993b92b232461ca852d67e2d5333505f3ba95f69d)
(k 7 5 12 0xad0e24e90d415f221a8d77c4c5a84492a948f58d95cbf030175caad296954685293444a343c94a46bf5023952514e7d1252433d72821cf5fa9511a0e28d2bab65209e2b55e0772fa547288d9ea2457ab6de570797a8829ca8d4488d569fe361122263305106fd081978a52f8953f906f54e94b1de1ca5d58a0ca58712555a52cad102953fa361afb)))))
(br 101
(br 87
(k 8 5 11 0x3b42053aa51da1029d5290c1da4154a8fd2d062741fa9411a817c94e737dd4c31c3d662731622c458a84875b1faa7878a11626524e908b1162a1218ad539cdf74308910286a664e294de2950649c7693ab15092718e4ec844ea4f0514e29d2782a3447d3a488ed18f0513af527e93c351ab12d87aa743b4f54e89e9da810f587a754a831da20472a3e834e90d0e2794cc14264b17791f72884bb427c1502a11724563e5386d298f911586bb42bbd56229d0782a369723)
(k 8 5 12 0xa1a946388d28683878f508b1fa434abec4598a7ac1454c6e4f6df19818c722c81a8441843398729b4951f48b81a75723ec13a456b761a1c3c869eac720a4f452a75f62744693a6b7ac0d628f14210d6291f137d8811f658a3e4e638c12747e91ac718263846b1c46c34b612a5b12a9d7ac8e1e07d27a8d7ab1c7a87ab1e7a0f59fcf4fd7d8951eafd3cb048289511e8b20a7d9e9323d463a140f3292fa2d1ac510f3ed1639ab44f5f660916415238f845c64c1478ad87a7606a7))
(k 8 5 13 0x14b8fa1efd16a88b1447e7e3f61e2630f3d56ac104e8b12db061e2b47ea93030fa5291a308a51848f89949416073f1259c8a9ac3399f8811723098e264a47ec3c254ca8f81b043093d17c5c911468ad2e4c32d8984d67b1108d27f3d889fe06c5458792343d489235827314a29481538a708d9cc458a41c815ca0d5e042a86ba284858798c3b61e10276c3d423955e7311b1db0f428854c90ca0a72184408ad76ce67e23c7ea843f61a23572ad899fd7efb))))))
(br 118
(br 88
(br 105
(k 8 5 12 0x9d09984a8419484a85022748fc3453c69868af50beceea3074a4490909a2a85024848ca05054e80fb6f93a761a2142467a734349d13a2849133bbd66cb28a4cafc244b21276ea444252227a216a70950b2d02059ab67aef8d8598ee8586aec5989d133914196fa496f9282629d5797e65146711254e857995462370d09d1336f5797f25209f4ad7db1c8fa1a5690d31e7a3ecad5f82cd3184c6c8796a4f60a3bd9652c8d56c357695)
(br 93
(br 135
(k 7 5 12 0x11a952fe7795b1b1f22b4a116a95a69eb2b1323beb6af0ad055293274aa3e567315b7a871276f577a0c9290d2e6562e50d469119387ac94568849ea8d3752a424f541c6e6b2309fc966a13284cd450c6656284496cf3512550891284feef8dacc929253e4479e4478b3638b35cc26561e4b34ac9dc142866a07f3bd0aa1166991ba8f90842a0ca12d45a8ef419dc84a6a8d4abd63743)
(k 8 5 14 0x955096a2d4bf95d2c2868a579092d69f2320a25a51d2c8289596c6ec60fe1c58ebf2364b483b1abe468d09cafe0a1c412a50acd7f2ba58a5c248495f1b91d0c82837c34839eb2d25f051961727f56c8d1a2732327295c14f59384bd6b0919651c166aeb0569421551f25939070f957b745c9f22664a4260ebfa585696b114948890d84943223099f84cc464ebf0bf284fe41c3e8ef1146abe462e45b02da3d2a86a920ee2c97345888bf1731184a34a89090a55cd16222951117e88a564a7f829110b246c1c9aacc4457e17f113f8831539382d95411904febf47a565b130af929ea3e696ef08d88a4a28c65a85d608550b2e1210640a9411b6310650cfc41ac72740c142866b095c9113d477ab41fdd677a8e1a48d8e20c39a26ad2125a91377a851f19))
(k 8 5 13 0x36c45021bc8d3955eeb1022043b89d38a0e0a0ba8110572a75420329fe7e4888327b9448a05f6a30618c92d4549d50824a9524743509fc6ebbe36122ef084d0e962553f29636959fc4a9231187acc1cc4a9fd66bf14921a53bed1e2548c91a810de1eb2310c47d2a7340ad40b71320c20e3291409132a6731ba9107393a752a8f758538a78989d9089d172fb93a0420a813e491898eb4184cc9c9abae46630a19192350c5c955f62129d09d41bec7ca8696ef052bec48d0305938f93ac48df3451230d2d877142814e893bbc8690d8a9dc418e993a05ea8d57b2c21b3948d1a25abf1234ad0d1921a95a3206d4f66a9953c3d661234e86f59c659648c49c4339a3c4e9439387346abc3c84f1ac35a353a2148f5385b57a0c1274153ab91ea8da0e6b065429193d51aa79f84c9940fa653d54e8d57a8df6c7)))
(br 82
(br 105
(k 8 5 12 0x14b2448113a5bccefd20a47c9d7ec4c50848542f94c88d484b33287ea45214e8b31ac8293c3389e414d75311252cfd07a3cbee7aa127282ba44e9397e844dbdf71940abc274a9887ace7a814484588b204fe891422844f4d68940abdf6b50aa4bc65509131433d067779959612b4b7e8910c2870653fa541952aef8d87e9ba29d241fa7f4acf46ea524442be42cb414fd9ec4c4bd297ec6502bb16f928811111fcf23f4466422067acb24edd35a24254fe5182c9e4909fc495226b57ab5f6c7)
(br 93
(k 8 5 15 0x10512a1faa125503131d689cfc94abc5a87f6e913948278fe81638b92261ba951ba46b1d2206d83c4c3f62607ecb573074aacd427f24a89850bf6323e5baef23d2c4444464e445730516632e0a4143fa3572fd899bc969113d60a142b923a4860a818c8de19420ecb50883ca632815791b222dd22694c65de831277c85cd2c94925a8c6e0e3d482c64284b33f9720fea17cc4e7e24ef920e65065a2353899f283a045091a416871b57c8c4ae4e255fa4664212b2d6a31b7a8ef1def54192527afd0479e8509fd2aef12a2e41fd2aa17ea332b598ad4952791822d423c89559cac4389ec72565448d7eae47a8a13c89d9667ad4e0a1061e50250c953920b114a84ad84ef90c6e870f)
(k 8 5 14 0x4b42d48f898b323c648c95afb1194462620c939277dc4d1e56bac046d76c31320e32918b798489bf48d7d8408f50c72d0b7d851f2130841a3e731975892a0482a0c8c9ea44c92a0444e5f297d964dd939290834493a1671f8392520df681041a05f727035a0df6ef15a415d28da5abc20c8989d8cbedd643c4fe2220b3f8aa2c8983f9171182bad4e2745ac6c778de1ba8aa9e1e8b021d6a2871550c1e3606150bf61e7f5987593c44bf4758be44440c8cfeb50f213d063ac75c1d2304f10e7e8fa0e23050794583bd2b15888ef2965a9fd02fb51ae42bd1a48d960d6fd0d64a9fd11598474e5110d7253761e1127909932889214f211ab910a7931d0c29c57c9e4611e63a1b2c444ca4642464ead222fd1128d57a8df6c7)))
(br 93
(br 80
(k 8 5 13 0x408ca951022fc9797e50c4acbe530959c4c9f84a64af9579493f432be5de0ff13213075a90724b295fd2c95931778255df6117e699df2f8492544dfa52ca59fc44d7e41bf60f2d038acc34ec2cb89869b2c69c95f2394899fc424af8dd0e0f232560533fa04a2ace263f415e7d8d8e5a2d460f0504a9c61212aa4c24820c69527ab33e890d25de46c4a9fc96bf64b0f0af7c8eb4b483c8e5212587cad1e1064167e950b09c6422566b0f12187bbe36f5)
(k 8 5 12 0x86c4c27f51728899eb3f4a98e2cc3ca544a8c26524f0d12ac75fc8c95a523d48d849093298e1e4eb2bce653446c6e86598a19499ac249aa42f591c3c29279a685789539994a4c8e261948b0e295988957eb4c2044088184c4c4262307b0894c1c958879c51f09a491b0bf919c446e4707989614453103f9c4e647c4c11b4a9fe47075687f1d67103f9c63b07414838a7ac3099f87f49d7f2304be1295409354bce30f868711234ac6c11f218dc3c90c9deab5))
(k 8 5 13 0x9d2227f1d28f9dc2163e10b1f89c244a86913a89278459028891cfefb25284a7a226a140abc2bc74d2e26113445133d222e982acc9391316f89bec7aa0dd65688f94b379ded35982256a2d502fb13975a4e6324607939d2df6ef0f29190da58914e9273a474a45ea8d11318dca4f4ad5986b242770b35094b2c2e556c242bbe6521ac90c4c4487932a85022b498c944a4d721243054eb4d5ecb07d11a897d88d658494aefb196896987ec3d6632c1cd4e2bc4e4c67f45bec1fc3fa2df6d356b1c9394b49e461c52149d02254849113fa050d5a91322cc7086a8caf89cd463a26fd598194639c672ad1420ff3f0c73fab6726314215b253f697130574a89524ef54082aa052f868429fc5a92f93ca542a37d8494eaf912789925a58f9255f6652263ed2a6e91f3a542810256727f7db1da6bf))))
(br 88
(br 124
(br 105
(k 7 5 10 0xa528c243296593d24b298abbc4f60e2057e4bc990debf4a84a86d94aec5092abf92b9451832966c14e87f2fca5aed2b0d0535086f4c873435222650d1114c9cd5e4443fa541fc82a5a657e0fe3987f40a8439a1a9124a52a1a6112550843ca54a11a48abca60e69137b2c52c4576dd)
(br 110
(k 6 5 10 0x12a7f0fea1c3c57a86cb11e23441ce273113a3a3d4223459a054a204579271068152a343988340a442bc23696e52d87f9088381a3ca612991c3c88a7303092a96220ee8f56c9c89bbcdebb)
(k 8 5 17 0x1eafb3981f72337a543cab4f506f4a9c64e254f577bac3d54e1def575abc5690d106f582848ab45685f1fdea9d04e994fa194711fdeb0d7da8c43448e1a2462dc354e1e4fef587acc214ad20a1961a56d4453840d2d1557bd51a4543d5221224a96d670f12550848e1b0f7aabddecb20e5689ec950f103206a1c3d1acb11e50c4893ac114e5292557a8e4e3f84c607070a8a3e061cc37c0e6296b2d1afb7ab1c4f52954dd63d52b938569fc9cc9c8695a254ad7281ccff0750dea8d91877a8411f1d77ab4918b377859bbc3be128d4ac3447848ec28d658ad15ac7a1bd61e1830f2bc4a954478811b5424a9fc44e7a2652a10e658681bd1e48ca58787757b2dea8d82aec49cfe287075d9f6246234388ad46a849589aedcabf)))
(br 122
(k 8 5 12 0xe30f1fc9a9514864e95041a95d6af09d38838a7502a307f93886a9e6a46e06b312721e730ff1b59afc8184cc361e2550325f2711a4d69259c3d4e15da1c3c418831cd2aeb0a55aa8e24f3d12193d1c4ecd6c24d40fadd4ec9e8b034784cc8c7590606b419c53a46a055ecb13549c87cad66232b30b387ced9629c4b68e51c612bec6830af93a4a2354a4fd2511aa79aa8df614e8f13d9393d9da344e8e224ea7469bc2758215f4a9bc7f5993d5346f65d1c46d0a23c37acd3a28c53b2d1b3508da788f21e8d65a9606c711e234a38681ccc6374ff1b1330d598234fa43d96a56388da645f81ce6a8f2ac9c52891ad499939fc0a1d2646b52491b11e73055194e6394ca352abb)
(br 117
(k 8 5 14 0x2789d5784d626959359e93527a3ca32225289936a9d8223c47b742bd1a47c357615e9114a8f0c686a149d5cb945a89d1c4308469f5d25087d4eb2c388833a4cac1083c551ab95784f142b90fa60995461ba4fcaf3e972a517241a8c4195e15e5b469073fa85761f43fa3c4669a86a1438a342bd1e2bd1acb038c3c38abc7f47b054e810735a9130fb819c53a4248507336836cf66a0ca9e9236ed149ea42a593b054e11a3f88d2d61b3d14244c2dc451f2b11346c1d7695)
(k 8 5 15 0x3484f0fa954ec0c3fa9c49d82af047c45762e5463763e12386a7ac720e46abc2949957b4c4b5398683fa8ed313a655ca8df6e51273990f8688d6390f08d6382d9dd6a2953b034785cd0c608c140c4d5e264910b93f90d12d84b0438b1c0c736c24b9379fcca31e0e9511d1ba7f5ca9446cbe0e65c90317323639bc9585b379c64e40cc78c86e94c5c927639bcfe9d59857a742149a0ff234ea842763e23440a74274ef0d89b0441ce20b240c0d1ac75193521ae521a9a8a5d34de40a345f8389b4e563a640875a9de1a2e444e5b230ea91c6e0ea32363954606f4750ab959a948389cc4d3d72837b968e5290721e3bb2d022e4869ca40c6c40c4d4617c2f9ba374ca1950d5c9fc91a64494d28e881cf5251a4a3c758e1cc1350b0d5c9bd669d132378af8de8e3f86f83a55a6e9))))
(br 105
(k 8 5 14 0x99304a111a6288308b3f67a5bd2f83a85761964ccf566dd13d4a87ea56c2374309ba8b5994b1438a9fb61065d2e424acf441e42dd5d9947e8895d92a3f48ed2c828e597a42891fab30fec1095285967ea5252e0e1fd1522a8977aee7a27b2923b21090cf5122428977abd8a07f4abf5110fe3f6525b057e7a7f8383fc1ec288c846588b1772f1fcca2551177acdba8120e60a7411acb24248cf5122427d1399093b8894b1fe0e891224454b3f82b887264cb3b0ae358a7c0ca6cb98acdbac7)
(br 99
(k 7 5 10 0x224a18488bb44cc51acb0a398a4e0fead0a356a3686fb03cd0d1a1768d0df05818c518b0308d57a8c4787f2355b437dbd457e0e15b0fa1911599230f546c3d9615ec518a10aada1a2df62424858a7924637923107919fc829bec631446c1c9ec440899ea361f433caec27b113f8359bd1f7eace06dd)
(br 93
(k 7 5 11 0x1ad0710791a8477c3c879072b64221c46a9c77308a5a1f2b24e83c8c57a4f1350b74314629077aa364627b2b4c61e1162b4f232c63211fa43d1646985ba6527a454e54689ec049e91a23446a244ca42c537bac236021fc8d4add7458291523a11a957ebbe1e13d22e43030893f925938c5226919fe424861f11141899062268b59bf481881872c86467f8387f4bc65c95fb4521e838951cacb7eca5ba81)
(k 8 5 12 0x358ef87acc8792510213e42830a5ab5323f502797784187e96e268f1027946abc3d61e40d0f7e87596d1a1df0f49ccb1fb031eaa88fb27aa1898f577bad4e092c4df6ad242a10797aa0416e263f482c4d061d70527a3d5e2b47e92b050fa27aa4a547788db0ab6521f53afb51b0420c89dbdd649c1f68b0fd40a75bb0307da2c143217d895a3e0ac19c81e5021e53afb24220d1e40c5864e534ec164aeb5388288f6ea2b4b1154e51a234899bc41a3c9d82bac44d82458234c244c4c834093afb5781e67a1e54912575d8582fb03bdf67760a7546c5))))))))
(br 67
(br 93
(br 118
(br 86
(br 135
(k 6 5 9 0xdd11b1b1ba4854a2c2a5ac8911228b14b6d6382c6423748d4aa9636631513d5f231d1b1e54b331ea0dd9abd636242f5a1c8c163491630d998918dd31b1e863d484b7636b3)
(k 8 5 12 0x2224a4f523707529fc4461a2870989cfc83894c1d4a4250d23dd719038c25d63ac75b9521a58eb1a4394e265918a326f2f70ad49187f5888f16669073599f36d045cfca2265666589afc8487f2a48cc2626226919731128a8dac60edd094cf67e246362fd1a0c7432423d48d5492163c8d3227f2344c7084e6a30d46b949c919436a2c7589211629ec3451c4c469527f039a64a3a2cbc51a3dd62429f9fc59d1a41d6244448a3446d2ab1a19633798c3fa8d4a165a198c97a421ce8625f2154af40fe47c541ce871b4aac5ba13113191ce58e4565207acfe1aeba8a34495ba1ea511ca8d4caa414add14a1c4ca14a6545df58e1e6524848f14b298ad0df2fb))
(br 76
(br 122
(k 6 5 8 0xa9152eb0a975a1f231f22366a0e19fc8df6cb12a1f699cfc235232d54c1c3ee4253491bee6a2941f55252c3dc31b123849234163612ab108d4a9fc8f1627cc85f6048aa4da4754a2a4b559c6e1f43)
(k 8 5 13 0x20e14e6d21eb332af434cfd1fb079d852bec7db4d967d0b35a8835243fd44468aca3ec6fb48e0e0bd82ac48d0de5f9ca2fe2246aa42790559b84fa1f2c708f83b945f9b4163615a8b0cbcb13886d46cd482966e132c342cda65a858be443d66b512f43c7c91ce6d317a3e458c15a643d6a419e90d49465bac2c4daa7bec6989fa626d295f62d489bec8da627c94ad327cbc2c5f220dd68f29e23459d3e1a1a72114a7ca04564da7cac67b0f328a50a947a0c848fb989292536d5490d3fad484931b69115491b20a2a69691c35628d839090da97c348d12f8986308f309c47f839f36d1668388321a635899425a5240b4d7e95))
(br 82
(k 7 5 11 0x12f414d30614691197a5444d1a0de8d4bdf6b90c21bd0216641a04ca1bc8323573191f208169c6d4e16253c6dea1bc58b4c37bd4a1a22dd1ea37566c73ea142c60e7c86320ad31664cd0509525beda63f9787e87e833c1562658cacc416323e5f68311b465024a4fb32b4cdecb0ee0ea835c858c648d3e858c64ca1f44944e60a7ec66963f5f6659783f47dac502b911a329f4fea3)
(br 88
(k 8 5 13 0x46a143e9071f63ea361a08690d6a92c1e3241c46df67ca0f437a85ac1c7d9cc9b887cee374316a92c4dba8f2666e9f69187d8735a9fe361a6fb1f7071075f86d69c14988eb868738390f0fb989b636b542886838c8df7350da38a1a1b636d31f61cd1a16da618c46e7ad327cbd961d6a1ad44b5ba50c83c4d6a4322a7c91b4b438c544f622eb5a9154b41ea4941c6dbaa9055198999cdd6287150e6550f54c5071b6ea351e950fb478a916d838968fb8da3dea25e13c83946a2fb25e3fd2c658ff23869c56a0c7479c51a2a4eb1fc1eaa9838a9758c74693c82847c95f7153e9190e3390b548c83bee1a31e32852cccaa3)
(k 7 5 10 0x1eaa3166479233ed46b91155c87d23c5c91b2e51b237d88aa3c46a1447c95eaa916a1a6361fe0e20d257e8952365993d1667e9952a851190d27c8f939d0df620b3f3e6268f538b53e483b748ca0e911064362a1f6b5839f23ec839078dd0c41e5b136ea3d52bd)))))
(br 112
(br 125
(br 82
(k 7 5 10 0x34c7288cae5a64b08cae5a753172518fd6999c2e51a14532be6461f41f5963f572d30e53f51a7ca0e9e34e5e6f162102b9698225a7111162e4c6ad3f4ce2245690b3f10a1168d5698c328fa44b4e362e489519fc24afd3d4fa3f5721fa812866987ea05071b4c88191ba198d5b0f)
(k 8 5 13 0x21aa91624694144458cf49cc64fea30ca545419a891588de2457ead0fd1728d4283d606332024f57a23485495eb314783ebd472ac448c711a6658d9030ca818cc81cc51eb54c90d027cbe1a16d1e330b132c0c2d490995324898c4fd0321e734787acb49aad4654ccc4589213285fcfd2323569b4728fd5e817ae55046611198c0c729ea7346a3d5208f2ca3441ae4c551854bd43d51e5907348afc8d8fd52e2650472a3e062831b2e4c646c8daf45e99cb1a46e5399bd5a8912d549963d44bc8586ac40cb3d40b153221444a3486b154640c1964a879cc9c9ea92d84a58a30e246ce44f6727ac0d2da384f58b3950d2591ca44fca5d664a87c355af9))
(br 135
(k 7 5 10 0x294c125a86ab45c9f260886af5121f28b46d520c14d6670d5685ca0c2f4cad31330152bf45498e4784ca94a931c5495a8fa182346f488e2244c145ab4488914288d099c1cc42665b2336837ab512a916a2d4ae2b5624c51a31c8641a9636f5)
(k 8 5 14 0x232a505ed467f11266133052fe7f2f0da172b520c8d52ce4728992123f90d9fab57e435a6273010c762c260af908d102a54486088d44a9c9788b46a9572304990fe0967f137b49132f5ca95a610a3e51ea911e3fab57efd2022f5a68286534c28e36ae88f14aa35a8a90ca44a65a70114a4763632da61136182ae45c9a629458ad5059c8d3224505464c86f4fda7018dcf46582227d47a0d820833e8b9b5b041be7a46b2d4a224468893fa9411a7d47b0547197288d1f2a514a22ca746ae45c89980b4dfa14a28c999e8a51633d9fc6c52836a3d83190c147851a3e864f53726f3f8dc14214b33f90547ad5ea3d43051e7ac6423cda26f1b7aad55b03)))
(br 94
(br 117
(k 7 5 10 0x22429e6a414599fec2c10fb86ab41330d6087dc355b8918a4fe8a2ce1a8504511b3d0feb3608c15290d49411b0d88a25320e66b374fb5699c2a67a23582213313144698a894c859c24888a9bed327356cbc4c92f7d9ba3ed8a2647d9baa91f6c59481f69941aa61b07)
(br 114
(k 8 5 12 0xa53044fdba3760af927e3798e26260d4463d8e6f010c1528699f4652253256835a2469a0c4cd14375523754a671a68cca6d6194ad29469a0a11a6b9ba247e898a94226029969d3c468a72650614a836982366b5b1619aa46265a66b3fcfe37031218d8d30ca80a24699f3254c873091be532295fa6714a1014cb4c80bf6374f37840532892a7130fd528c527a894cb4e5efb0c15283ec94c54c8c50929c4834cb4c224a5699fe37071199988d08d44982a71074dc88a35126eaa429e0af918282bf62611140513374142b66a06f20e7b1b41c5888338c9552dd0d60c11b6de8327840a22839f8449828d5690724add26a88cfc92a0f3d54c66062272f0838ca373f0fd928730ca44ad602991623f47ea26262c47ca34e6ad0b14187d2c62a44c8d4488316298c0d016e9130e24286f2ec95077caa5f68f)
(k 7 5 11 0x10d25ea904ab4e3629c399a71b37943202d311a52c461e850e220d4e0da448673992441c3c399599ec94495064961b0754a3c8d935484348b146d06061bd2346c87d0ce64bc4561e7325f3526a123032be738aa3622ad21a2a454c360e25e92aa445a0622ce7431524868729568ad0aaa912d549bc548a981a9d1ef9)))
(br 88
(k 8 5 11 0x69cbc2aa3c699395c88f6e84e60e9523c5ca8c41d2a997db9418247cd460a0e8d9e83067b3911f070c1658c123e7b356e89506f9ca0e8d06548cd61a2cc28d660cacb20c7d40a9632eb21a1fc46cd54609a9fd671b08198d96c752860997371970d08587c6c608dda18dd50e6a21646529fc26b1b6e94a8d4abd412346a561a1522951a959e8fb21a8d568d30d39688f46925445329517e25efb13389cc51aad7286f1f652c1c23c2472d4aafe0ea906514b51378246be6fa68848e28310d2fc4f232960e8d1257d856ca6463ec2b5f72952d0dea222408a934cee95088ac3212c296ca5a60819fd0c529023688197b4d2acb1caa1ab49f889a066f02a98622954688d54a3dbaf9)
(k 8 5 12 0xa918219d96328f2c510634cfd448a980b948794e97897b4c52e3efd65b74328994060a224d38e844c15fa4bc3386f41c4bc6f90d85a622dfacb15241e061bd2f7ea15bb45030b2cd64ce0e8789eb9429cfef50a32667a40b14a1922ad7d9a6484ad2a434c7e93969995966113f494fd65a05bb291f63ed1249411246ab5f7437a8164655986f44bf4898329bd661e47ec0c819ac3f63e7d98d12cb0ca2862066bafc451240d4348ab5bac7)))))
(br 81
(br 100
(br 117
(k 8 5 14 0x1a68511f3ec69c14ee2968eaa60eb520a3e43e5a68511a032cf502d342ac5daa109cbe51b52982274b30d340cf56a89042cf52d25e8fc256a1169d08ea256a4f23c448894e9fe0a212b52a41956a9d058e7e32ad60f2976c6442492be43b93c297377c94b3ef072f23cae23b0922af910345a763e5449ba127c91b76acc3ee36a922a4e88dc561222b3927606295f68b3fab44fd52214b507154cbd02152236897dcbc106a983cfc41e52416364dd1b9793701056a812a5073f278a947dbcae22c9a90754ca4548b34292f0e2a95aa063e10a813048914246d4a4254546d0ab30ed3188b1f6a98dab4fef50e209b93d0a1e51b8ac24454fefb568979159ca2c8e93f92a748f7c8f53e47a84949ece63b3f7ca3d52c5)
(br 122
(k 8 5 11 0x2053f99b2c8a8b1070ad6968f0b3428895a9fd0217ca7857a5a3d531b1962256a22422ce15ab04ae06560a2c2e9c2815383b1428b23a4755a2768b23aa946a9cbe152c7153290816088eca4be8b8f82d45aced23598ad25c6c568ad15b4b598ad52a2cff031f246d621131b97846e5e2d5124f31cae0898dcbc6293b16a314d2a92f91249456c0df33f5388b143459522848940cfc20682103419fbf45294544c0c528a5548a711aa958c6cfefb)
(k 8 5 11 0x40d1b13a9293522a8d86b0446e5e31d12b325e8194e2964ec4d16ad2363888b628a74bc81a2445a955afb16608165c8c47d9697ace120ad8eacdfa2b49d842b2d63450a5ab6c22b4d390c95f20b14095259a1b3b0ee4cce13e458a049ecb086ad4a1ac50224aad54c6e0e11997897c34e209ed165e8144ad413aa1b084e4ca1c51b0d8a85f20e41e4a7128636b114e31cf925e22ca99fa9ca227e770e2c744ab5f6ed)))
(br 112
(br 125
(k 8 5 13 0x116570ed9ca748ca943f8409f467071de15d4221a5393c3d54f3f58b2c20dda22c97b96320e5589fc7693f8c97e461fa811433f10a72962396822c41d5025728a3c2b6e50a1ada167e2b97c728813a85098d0a20442c445a8faed3489d3b5622461e642e50bb05a09fe0e4b48120a3f4a59a5ca4313a41cd51222418d63471239f867c195c3188ba09627f52ae47c93529642b594b0a1234c7390a593cae3954f0d2d6919162d45f3ba74528a12249cc8dcab99f8295de296d74b2823960e52ce636c5)
(br 101
(k 7 5 10 0xa13bc7e9622c54222cc7083bb632a10a57cb4e5e2c49d294608ad1f258924b28d1668a919808ad7ca85df3310d10d698d327ccc69a5a13e671397820c8d81c14ed4795c698f91f33323ede4349d15a4e91e8d1623e58aa19f860a3c588b150cfe06a7)
(k 8 5 13 0x20af916a234b527bbc10d7793dcac50579fb1c948a74788f4088f63c0c1faa11de5a1de0a3f446984275dec531cb6304608fd5c9fc3e672839196098e8d1075c8f962a8460972b5a58ad2d40fa34ad53a5f1393f87f7eae6061f2c11827e886a9e973f14a13aa76097209d53b0452ae48cd2e7e4f13a43486bf58213a52bf5727f21a7e96a4cd721f4b50857eae6970769a2c454a91ea54a3c529da7f48c9e98b415a848bd420d1e51c5ce973f2189cbb53f27276dccfeb92b29eb160a0feb521a9287f24ae55cbf5a62e44142766e23d6af56095c1d47d23a5f3f54241d6a7f818a5b95150fe4eb142e58aa113742915086b9338c51418ec0459ab4f53fad5df1b)))
(br 118
(br 88
(k 8 5 13 0x13f2474546c408815093f2056a102b50a142c142f90d40bece33522a3ed1e8d14a03c9c48d86ccc3cc6e467dbbc3d4a140841942811335286520dd68fb087dcfc3c9673308f2cdd624659bbe67511673b86c645290750871829074163613a17cca4e4a531b943be2a1949ca4b1b52a05f6b901eae44190c86d6e7e054c54fa3c90d1ec7050bed3a4c48abece98d897817e7f5f7d9942b89fbee2a29c32cedd6838683bd0af90ae82a747d88177c6c13c7ccfd4e4fc91966204f2ef99c359617d8ed3)
(k 7 5 15 0x7ca1408d26c35de08da976d13edf2f2b8ef415072968ec363e214fb20ae913d4bdf64153a0feef8da25a6b531c235121de4e9318da25f6464112f9998aed30ae2060e41c3be374b47c83cc440847e5e81b0c65127488d4cdeab52368c8ef7dab5963e446aa58e32ca58cb8ebf499881a5a2646d52474feb52270511e1175952cfe97bed72a5))
(k 8 5 11 0xb90c78689d1063294783b4d72fb0609967e1965a23cc78196d2474f11a3fcf431d1a5b247078d891a34d308d6094a29d1f0365ba447d3a0ff434d6362cc46a94fb6384796681206a5166a765bd4868a78c88f2ce5e11b074f4469949abd42d66a46c3453a1a4e96719608b3204599fc0fab54bc7f40c64278e50b59da054e274ff0d69bac1dead469a6394469eb0513ad3758d33d448d427a85490d1efb63824a8ecdc7dc35dead20a50cef91bd596252ad22a4a55ac120ec531c5888d638f56084e91eeb62c14778ef568a911a8f6382527f3cab58afb0fe3f53a6391531d1213365cf49d13a0fe9792f77cf4caeb62b4d4af9))))
(br 101
(br 99
(k 7 5 12 0x3744f542284285378f90337acdbafd085899828d051cdf0359b4c4451a56bb434cfa1a6957e8d329452a84469a6304d34e942fd5c82863e5052afd59882ae43d52a1fb412723f4f2f952ace06e11f23a48cbd44167b1f81882be482846b05d20c618cc23e4d7057ac0c7c81cc5f4376bed1eb1)
(br 89
(br 105
(k 8 5 11 0x123246accf52d1359e92d435d297c1454c4ccbdd640c97a45f2dd28e4944250597a556a404258499ec34fd05889cbe67b0d4a99ddec912f9e8609be1a4cd417eb8425eb5649629f84fe5e3bca5a7b0d7cb240613299dde1059ec34194ceef42ac52a1f2928b13e5df6f4fd321224292945cbc588b133bbc2148b979331299999ddef91defd50bb48aa368183b467589bc46dda0d6b174cbe0a1db1d1da8e9bc8e8308593395d92ef7e8a58fd0f3619e88ac94309176133bbc3a8dd3c891296fd0797ecf4dd328508572a76f929ba6533ca48e9fa4a8214de1f0de215de679e92126f036ea05f2a5)
(k 8 5 11 0x4296a70885272404fd42d043b50d58a4592ef1054a876c654210a569dea111f378195f28577a55924143b63f19092a85f2ef52bac29411f32c152a71589291424a91f7c9c4489eafd6484f63f050c97e9ea3f5029170c0c20a56b8446562eb8f847d32eb0b150c64fd1038295ae12367e9c23f5330ed8c9c31f5099cde3842b816a954199ea6c91f22841be127ca54ceeb779cc308de1f2a17789fcec8295425b1d50bf47ebbc6e86577be54a3e47ca76470996e9da6f1424154a10d9fc25da11c6f7ac6437a7e47c37bd606fd066808a57c8610c337272758ccceef64881a946f27ea590d7e96b46dde2b4348def581b24a99054a9078a89ed04f981a85c28b))
(br 83
(br 159
(k 8 5 12 0xe115a648f96eac46e8611f2650617a8616ea0592c12d47094c6088f5889d0fd4d52932bd592464c114a2155a60cdc2154a60a3c3052a9d7096c21562628950918c93c428b527c4ddaeb0fd898dd3ec314dd27cdc62a05f23d4c528450c8121b1362bedc23749cd0c305fa76c4c296fd568ad6e8fd3ec204674b0fbac97deb0364a2c21a9d254b17088d11951d153491ac903193e7a1c46b40ac5da3f43b64a1b5bab10dd52b143ecf26083ca956329064b042152ab132864a54c50279952ab19ec3412ae18681e4859ebb44ac3481b7562374c962a05f2d3)
(k 7 5 12 0x32464be42d5da12b130a18c9cd62eb1fa1b4369bb3511e5b3e5620e6f564847a545691e7323e8b70c0c768c543462a05f25154b14b768c17cbacded314a325f24be362c47cc7dd60dec10dd1d2929b66a1eb1d374749b6327cac48c8ad7e836c6440bf5eac911f9e8fd378f56483ca943ea556211d45b255ae1818811f272a145b09a7c992730a5768c57c9313143b5f25849ccf5bab17dcbda64f))
(k 8 5 13 0x1535a95c295922952d0c2c95a845592b57da0c7d9421dec95a835b75627320a18b1320df218c9d1065293c2b9068125e46a5441a6611999a0cae4551aed5a83abbc2b8ef27cec469cc8689bb25ea0e642bd51a3bca18c89fdbc428959acf450c66266358bac7e88d8284ebd47ac64468951f53a50ae5c213a608818c8b5067529828d3766ae928e2549aa75ba5bc33a354af5060dbe3250831cd52aeb082b04415822350aa57ab840fa46bd5f6234358a531a160a6ebe56303))))
(br 89
(br 117
(br 94
(k 8 5 12 0x1030e61e495295d3051f23e488a955ac9111649ba22c88ac44e5332f828b1060ac60add23ac90c14446ecf60b1b3fcd4608dd4883995a42c6c7486e9ce52674a8912141bca4c3ea6734c92914a25e9539b25f229c9d8858d9e44291b4a842a64338674c996c2dd21e1344449a674a8670ce894cad61aef27e0cab112f23697cf6530921a9292f9ec144f65ef96086720a10d3a90d627f83840b754a41c42484b04ca44cf939842c24f9236979f2734acc41950a54d0f4bce64be0add05be5ef9b091183c9532d3)
(k 8 5 14 0x52d312265e82a647aa1a6988c87f46e6a43cda1b4d34cb744443786f86cf66a4350710737cf5a69582b049287d508a90ed589fd2a0f53fc1c20b3d4a887a45ea09539b740619ec3d22f57789ea550520a9fc1da71b4291b3747aa0e3d42e9168284de5eef5acf4399097a92f9ab74ca1cd2220e92c15a6956084b64a84ad44960eed24a41c39c95a7051de416724244a95ce6dd10f398979cc8dc3dde06d489cd52f54c8f91155a91545cbc3bdf33921e284757796b3f8f925f09a08a98a8ef1fe8a73109a08f59a93d27b4177c6d5ac9))
(br 141
(br 119
(br 100
(k 8 5 13 0x52aa41fe7212a5739b041961e0dea9338d3474424ce5739a64549254e4a93f909144e6ad039bd51d8492f7ea142168a4760222c878b5032d856b593391699868a51ba1cccb412b6296b219d074f0ca1954a897e9611164bd32a712f4c86542a45ea610856e9fa808a9d6cb186c4454d521cc8b2f41cc8b3288b3ebd4b585744ad41967208e573993945a55822d5390a51bafda0aa4979392b895112fd32861244a935b4c8e889084d04ce952b9cc9ca2d32295390ae54d414a9cca95693920252a731d1237aac417b334a895489a50b3d)
(k 7 5 12 0x4f4a504a94a7f58ae442582e10399133348891c94a50e6428ecf243c43e22c10612249a950d61ad0a13672057acc351148ce69910226512a55a8952725bce6990216d6674c9115ad23096e8dd2942e5fa4f4534c8b952ccc32a02102657e88552842922495fa2d602674c9ada6bd))
(k 8 5 12 0x1fc52c39c149294ad33f899a2c4955a7f5fc1c4c841265223750d06fa887f5cc1d2a0659cc745246f69820672d38ea154a14f052fc5fcd43750244888ad44c66add4a8dd272a8881c16774126b1d529fc215325290606fa09730314a1047137a160a405035fbf57ae910a02fa550abf12ac13f82d52a7f28e828a5ab4febf12312b0560c0dc21953117f3515132cec56a6a54ac4133495663a21562610ce0d31510a214c2913fc1c3f5424c8b1149429fc4caa456d3ba9bf52226a612654f0f64bd44f57a56c66214a890aa72b418d2a56b242a533638b7ba52569a64d229ca10854cd8e3a442bf5a6990b97ea963a2775113b3fd0c319cc63a645e8c9a190d9a835d3da6850639e8c986c249995a1d2a963bd56219c529422956a12ab55e8389432527a95649fe0eed))
(br 69
(k 8 5 12 0x7ca8a83dbc709823856a032bf5022b49586a766f6499c324bf54907a58854ddd21c459612dd23a97b241a4e2b9097a650740a1abf76cfc2965fd0df20de5f86f52bf5c2c70953f8991844aae4d20ff430fe2fe865ccee822861fa992b63b2964864aa43f43fab48f8febd15a1fd7a4cafc7ed1686dd7c856bf47eaf45a852deafd64ca48eae5c3032122561a26640a15fa5e88693383cbd1d7089cbf474a1a285fb3320a3a45fa66121cc266bfaecddfb13768ef50d2f2022561a0fe97a55f2c11de8e853c74bf1da7f0a564bbe8697bf452a1a434fe24a7f7ec1e960857e89586b247e94a26421f4363a95baf913221515233657e8fd37488885455657ecdd02638e986bb676d3)
(k 7 5 11 0xf926e5cc0c40dfa768ed08199dfa206fd52be592c70fd4cca513d99a54ce0fd4366667648b78a0bf464c36666725e2157add7c8a510d74ad431df2a917a19406d02c931df28576b4c2c477b24162b933cee1e14a033bf5baa57c9d2c78983d592a91ea46441af5d33b15a82826552c90c764bf5ea31c2e4febd74dac5ea5307818ef4bc4a91d4293f4c891474a697bf49787f4093f4cc1da66b))))
(br 105
(br 95
(k 8 5 14 0x28e53c608819f9fd478d826a6d35c6d32e9036a5497c1d0afb1f6265baf906398aa94c8b92d68182367e0ae4688b3f80b76362360e850809ac7f83a75cabd07320e4c50786a15f65048da344466251e0efb548475313fb9420ee57da1412afb07328a2e8e0c622e3a254bb0742bf54241c2560e3ed630510afd4cb84455fa7489528474c146b1f250dba4cc7f89a2c94863aa64a9892f4486513a4e4cb25152957cbed32ed)
(k 8 5 13 0x305fae12841f4c17c8997d870a54a9a2a44d2ac10f225f1370ae5faa50a576852bedc210295036a54ca2844167e959e88152bb6364f48cc340a99ec6d62ed7490d10f08552b9636e914a224495162354f52a15fae15c8eb2867f2758a0fd52a6592081a78819ec6c4fc86a7b3b4192aeb21223697a95fa46c8b2a69d12f89a561ac908ea5e52ae44bd721cd2b252964ac3516e112a2754a4950d7084ebf4255930d9d82764aa575be582a7))
(br 117
(k 7 5 11 0x26a8f0fe2551f510e283087a3ddef91059286d47b1410d60a0ca99ce1e56488c25ba54cc5828415d23bd824f1ba3061e2744a6630f0a940b760627411258d44fe7327e87a2e0a53b58548b53145ace4a987896c343749e4f61f3b77a0c829352a6a987933042beee753779ce36bd)
(br 125
(k 8 5 13 0x8d2541ac8aa3636235faf564aa44686ea225554af488952234e59c807d5490ddb438a8a9445f2b104c915de17a9913d1fb193757a8f81892a3662a645283e5530111a6511a52c657a8f87a9c5e8f58a846a94c508d7eaa654c733f61e43e5e3746ec3e36bd428528c939c3c314a58786e9c22e431b24ff3f06eb24c63747eb24e62a6735cc3c57430879cd7a4e452a35030ef2b9cd931b569071075eaa48390f226ed54845552f564831c1c18e0ea170a14215c2207533241cd22e1368731ac488e6e127492a270d7cab48da0640d5a21ae1272ed98840a86e13b4409da7f838810ca50bb52d09da1c3d037ca657e2848986344c855ca94192dd2a6f9454fe1bc76a2a7f0ff9333a360ed39d6c8a8c6adafc389f211aa57686308d31a962a7fa1ab58e8b)
(k 7 5 13 0x2950f7e87ec3c7ed0d82e123e748e5494858791a1fc2e61ee96e82b5baf913a4fe6e16a46a1414a54d4d0223572dd87ba686294dd15a15a6d749fe36bd202235135690f7c8c109fbf5822355b1b7ab2454840c1c87a1483a743e4e28887348ab5ca0daad1434c9729d1722349cbf60e1cd3f0813fa7f412028d6eaa5d224a4eab41fa73a1885236363f4235ba2362b1b549511ba8d21e7356bd592bf))))))))
(br 55
(br 93
(br 88
(br 71
(k 8 5 11 0x3d4a117a7a89192bed3b0e53d5529dc0c7d8b53d6661ea8321f3340ed61c23b552f59d9440cb0d77872c0c7792754d037daf55ac110222b1154846a060aeb0ca1c57a3952d07132c347d84d46a4af5548713841dae54164a8512d65a35421cc81c95132262f4e68d1f643e06e121eef56be43d4a6122ef7c848be4a991b033b92711a730ef99846b9626f923246c0d7a4147307332d1a4b5f25550915115a7c948dbbc878e51cb3d92bec54e5a898fb1537dce636ed12d3288d7a891122bd92be552dd)
(br 76
(k 7 5 13 0x3e47a9f417aed30413d28c6dda60875415d70d3e840ca63e6566d1da394ed3bcdb1b508e510d7d9de0e6537c9b55a1832515260c6dea7f0ed021a5abd7c9c64a3b4e50fa396833d1f253508ef3b446cb3769d7051ca1ca5a9069e711d61c2e50fb77af58246c21d84e21de82bb56665869050c63ece694c9470848994c61ce121c2b31f2a996b2c54896b958220a415c26559c6dea83)
(k 8 5 13 0x650a9bd5f21f2f557b2c3d43694d962e414dca44472c6dda18c89b1df2ad3f8f506d5c9053e5ba19c36996321f28296454994329058d924857ab2c8cb0506a506d7d90629527235ea11536c0c7d9053b9ea830f581c75c24548abbc20448df66db09fc426a277acdda1661b5c27c9033e6721b443d66ed8d82cbe4818a66ec6d1a7f5688abe47c9da3e4b522aed778ed1db35082a9606e12981b481a35d70512d7da12ed8ca0d96a10fa29636464b91da21a7690dea4154b1b41817636f5105418408e18da0df67c8f97aabd8222a11b2d7cbd49b8a8cf52d3b496ca4a8c6dea37502a50dd7c8235f68ca0422972777688d152657aabd963e51518f0322631e07770d3779251f6ef375f36b0d3778c7528bd6ec6d5a91)))
(br 94
(br 71
(k 8 5 13 0x86c4dde8918a396023ec43ddf3310f70c0e2a222790fd446b71320a44df64163a12d1ae522644c8d88b85122a638606fb1012ac15823bc9083cbbce6fb0c177ccc2a6791539bc14aa2228d7dc0dba3ec1ba3898a7987ccc70a1e828fb374d3032223c92572a0b137ca9c958f910f8db76a63748094e663e4376a64451b81bee42242fb24f3311b6e8fb1f222636e51f20c5ca4dc90bee36dd9ec0cd63ec77911495f731081a16223964af90313492249c6d1233d2eb7626a91821f2564a99cdde7987870c843ca4353051549117091b90c0c7091112f19925729b66249470c85f3137d848bbc245def90ef488f9182ef46cfb3c9cc3e522234f246e43031ca7783cbe4e640c4e4ab3548c4dbaad)
(br 86
(k 7 5 8 0x97be446ce659bbc44dfa30513779330d633c8df28d22645886c4dfa22c89bf5da0b3434f27f77b4c22d224cc8da45de23434a831b819330ff0349497c4c45ca5f2dd11a44c69a270d4887c8f91da64e6224486bf2340c484a9cbd1b449cd4e152a9915486071b2261cc77a9cbd16fb)
(br 76
(k 8 5 12 0x1132d4206c23ac419466241582a71fa2d5deb305296b1b4190518277c6c20df67c9dea732c0444ccaa796a10295a1f250d297a5687be48d8f992c8d4e0cb250f21e6570f10d32916b5599c4728af0c148d5ee57d8a5242d33ae0a2cc8983f91b1182bac929f6ef86820d4a34d673d20a2358224a2a6373d91b96027d08b0ca837c88375849df64bdcaf921e4ae0aeb53894b4ca72268312b4bd3782bad4ac52063e5a66293514e5320b6b11b1b1f224f137dcbe024144161b114bdd60655990a34cff1b4bc7d8fb86c4dde89)
(k 7 5 13 0x44a2c6288b218c7449ac22d8ea5077b75050f30f298eba087d9e482b965e1bac7435f20f25546a9c4588b1de7da2477a4297b74d6116dd1de1de7f6e8fb63a254a1f6e51f64ecf2ef077cec796ea354f1b14e34cfb42852b4cba294529663ed4e3e4b338cbe262244650644a9444a160afd0f93c889828b31097591925ee17dc847d8fb728fb399e410f6ea1aeb3f9fb0553880a2d4ac1))))
(br 82
(br 124
(br 99
(k 6 5 11 0x911518792d928dd889e4879f63851242c8448e02428f546a4a7ec1499cbd1306b7d8e58989118a5694299928fb11348872c9d0add888509bb137e9fc2ce66485f64be268b)
(k 8 5 12 0x768c59e88eb14629dea1928c5284891de628c569a9e5e99242c10d35467a34e6623b33598a72a42267ad390b2c82889a8566fd0795385994dfa34d33116548a0a2ca934c9f2165b74659da44d1a1ac65860b14f28d0ef65bb5f61fa8d23ac5698b3226fd1fa236a23edc2cb27a4e48d659137ea847088d65c060a0f44f22685045c4d66153259082a64b21a793397b2dbb451161ea90b14779fa4e477a2e5ea14c9210633bcbc998631172132a858220c6991d90a2c69a4629cb68d0e123496a42657dbd4998ed3c859a048b898833be42a1048da70f10f69a672f44d1a34d0f26654d33b0c851345b75964bc97a443f9bb1303cb7516b307f46897d8d22081b2e4263142b3459955b29))
(br 118
(k 8 5 13 0x22c40a64204fe34ccf1125a709a6cb08b152999688193cbc20441a5e90c6dba43c910c68b568699caad4c8910d3a9a2c7088169abcc7659ac919160817087d69a32a722669a2d9631c48caea14c92326288a3469a2c34d1650b943188b69c855a790216a27908b56877d8533218d8851c32118ecb11a919e5f6f51ea6986e9431b1a634d5ecb4687d12534e1f1b0939a7253382052392abe363d4d2991214589ca05a62232d18f39222af46b2ea61f46ec6c44c90c64d34593726f1115f1334d1acb1a670859b85429997c14698d3958d37d8d324afb7084891acb133299070f0fe19506fb15a166ad8d8cb4a502d39e8a4a8446d42850409f5a61f4b9196a112f9c8af659aea6fb8288313250acc082b365882a64fa3845dca67f065c641fe7b779b93d4281020cce4f4684652b50906672a6cb45ae626fd)
(k 8 5 12 0xa61faa165c4c2067da66423ec4cbd4f2125af99c4054ecb0a11aebefd8992c4948d9973d808cb31c5aa1f1b7a9137ecec8990f44cee2e6763ec45ab47788b7dc9489bf4ce20c4198e9915a414f57e9010b37eb1e768b65880a649104ccf60279484599032cd422ce03058d8fb1eb25242c125a3ee7a89835bee7221ef525a48d06fb92b2c7d8e5496031b0d344a26fd22d0422dfa31c205228320669a2d9634c69c6c7d9153d5973d3c82e55b11103405cacb106299964dd5b25869c7e76fd898b9029c4d4234d72fd0fb5cb04898c72d90314c7da0e6e7ab2c40c7da0e6e4f5eb1b1ca34c30ce596226c77e831bec41cde374182a342cc43e2a89a34829374ccf60222c5c8e540890ca4485ca82ae516d37d85ca4ad327a40916fb1662dea19b8c7ad8b34dc4152d9bb1c8b9dc4dfb2f)))
(br 76
(br 118
(k 8 5 13 0x7a9944ac32bbdf6a10a98d996444a89ea102a17dc6c69b2eca31c7aaa4d219446dea7d1c246d2572a84db231054792f10593c954220a8f285ca494f554bac7a87a8f599c3c3d61e2a6421ea98c850f31863b18e54c52789bec469972356890bbc479274b5df2528a5f86d226a793893a5b2577cbc87a265fbf542f90a134df2142fd1428516a2d4e23f5428b978f515ad3096a1f1b7a90d0f59da5f0f45ad4d62b4b524296c949b9a6fd15ecb1637e83e9965a4b56a15b29698424fad357cbe265f87e895a4a9ebf4e197a860ab3)
(k 8 5 14 0x8f093c4e1aad08b32e6613d7dc6e06f51421955f231051018d88da2e5e857e8579b47da2d5a2844092f45bed8a0809b5431b7a8c5242f598863889b951b11072c151a3955b1b91a2412f7db150248503415ca246e557b0482939415ca1eb3181892cb458d42729ea47a349e91e7ec0e8a08589bf491b943890547491a433d53b158e1f6a90f554a3444df624f2382b14998fb8992591ab61af913d90a1a2265f9a68b568ad4042573d0ca838dbd56ab3))
(k 8 5 11 0x16a17f15868ca2d5155c9eaa916d8297e2fd0540d1e48c4558a48e0a5d659037ea84414c77e9031033960acb0e6659038abf54240d111f651531809eacb11e43e2afd5483ba3c47b144787386a0640e46e53d55a891335793315f391a88f28a4c513013d5522724ad234bcbb0550887c3495a265149a2265b9ea85fa2270320617f63318f518b39918673d46b291fa43c7da1ec597c355af91fa237237d8fb11647afd5ac1)))))
(br 89
(br 88
(br 78
(k 8 5 13 0x8194dd21eabf83844e0ae92561d2712160b0710a83638e93bc7794f748fd2f1d30720e41cff2b699ac7692b7c92b3b64a1cd8220b132149ea265ec0c939a4299cca5748ee5b24e0d284daca50833f8692964b2710a374fe1dcd241e3a1ad725254ad382870c1469a0ea576824ee93fc144ad82e17a8d30dd8690f849fddf1b17a10d5c8a569d260a21a4850b0525a42af60e25b490ce25a9edaea2bd74896be4428e60e24aa1437519a99ced70560882852c14cee92120c1a8c346090a215a73d829eb1b20a40ca9173199dc1d06eb)
(br 76
(k 7 5 9 0x1cc76a143b5a634ddea70f21e4749da858d9ac81a1e3a4ed63842ba4ad01f54e737cb7431d0aed69b2c3b50520add1530d182f53e83bcf30f0e70529276b4d0a0c70d1a6651cc608ce17b0f7782f662416931b69a1469aa506eb)
(br 74
(br 63
(k 8 5 12 0x52dded315a4a5d3030ed226c71ea182d320c343050263cacb61730532412d7cb4cdd308c90db0542b04425724a57ae97599c10a768552160ac71d2d33583d652c91830521a2f505436561734b96aa2d375c1c182d35e88acb60e45439b04286d62e4a112b69c3cc685828e14546e8ad64c35de0aadd21252909294da375351b6561732d14b5183c15d232498a76e919270c1c41a1283907569726315aa5768648879ccc68517e2a293cad92ad1d24b50f3850531b05eb1b)
(k 8 5 12 0x6741ca90d3838633a469c1dd60ed64aa42f435c15d610987995dad30c999bbe36850e17a86323ed31de69c6d0775b04215d6454325d6857781b67b031dac77088688da148199deac91ea7cb755218f311db1f20a77885769337ccf46e830d861a3e4ed0ed368ba4ec8761929053bc1050aed28e43666f99e9948683ac15d70769b2c19c339cdf219dea3d58e1a6eb3bc39bd5820eb3d4fa3ace6c1408ed089b2ddad31098981cdd6671ea36c6e4e1d20fb0d13965a372b75934759d31369c150aa7))
(k 6 5 9 0x83ba4c708cb2c5c91b93bae0a31df23e55a204bf0ce95b1c39a4e1cc8364c6dea43c41ca9c2596eb1de256734d4ef64c6dda85))))
(br 94
(br 141
(k 8 5 13 0x8508a428dd1bb314cb4c4ea421a52b071518684aa0436cd4869270cd3a41c574ab04fe49497a54444349fd4a8510f6e8dd3042bea74792a65a62549912a4e933274544e9273ca14e30510a262992152a4bc1c64ad326a34d4a8582864a560eed20a2e4b495eca4052d26e2167b05a083f8e65052f9cc149e95a5fc0e6a0a59ed04a0d3d2f29e20cff0393ba4979034e819d04bf4a841e0ab9151a9c95da505331133b1821cc92a14a52a709a09e421503a8839a7484a558214e5305352d4e8305151389032bd32bf74bf407386ad5d228211d9ea161eeb3c87f4054a0fd429ac4c50a790e24494b3c8650e2830c1868692da256ae94e8d308574ccc0ec1db750a24a7948ce6a74c8d310d75ccc9d8824c8dd13a5b3385b132214b66987a9c3f4eb2286eab4425baeb2b9fd2aef)
(br 117
(k 8 5 12 0x57a64275a613ac13fc147785293b053fba4529052758234d320feef13a4cb4c2bda613ac13fc14474fe3bdbae9b594c192ef4a895435f24c482c34778d39088e8793e9c60b254c8f921a4c9e434d324ec14828fe21e69c244461b05a990d07177c9464899b4cc2434733ccf5f295609031ba272a0a9c8e9fe0b270956ea3a112b5a9896d4e12ef23a11d0f30d44a9dde475032b61a6a3053fdfdd26717274892c1482ba53a13369a2d2a089cc516d309289584a2da6f912738892a2da7054ccbc445055c8c123a854e888c95324353122a4cccf2f10a849a52b07)
(k 8 5 13 0x9ea74ff0307130cbc0f95e2950312aad20281ba4fe1fc3fc0ca69783a63270abc1a70d4a92d3a4851d3034e9fe0e1c2fd11d86ba52f2942bdd21927f7ca5e4360e9515e1fe0640ca6978749c2af40e0e9d2dd2c1d2709faaf838435d23a4b70f0cf03538a50ae1a6f98690d83a541fad342a063a474c0cce17f0383a74818e158c1d33d4ec0e0e6b3fcec5393a0e7410febf4a87e9129d030c1cfe9520ebf15a0e635b4d32dd7c8d31f22949d97c3dda20e44825bf4e6af083d052a43d274e927359fdd32b03f4c94ab843fa8214a7f23282a7676e98184eccc8890d6984294184bf5d30f9790546442a0a14b038cba41947e8a5a66f986972172fd52b4cc2202fd81b860e8b)))
(br 100
(br 74
(k 8 5 12 0x20669be46390d7c8c7538869f2c12583061b3b1f231e4a4ce23132524ddf30345877a531127a7c9053e5a6c17599c3998e152ed69849c5b86bbc7ccad821eaa90ed28b0d99c4c89860c35de7cb4c4f454ca4ca4cc60a238f39bad172f10a14170b1e767588ad7ced34c4edeb031da3b502eb3fc1c7c88513d32be47cc35de1eaef1baa90852a5f2837584a682f51ba5466ef98187c8a95299477ca47a8f977c342a5eaa78792f20a779477c8779da45949cc3e67a215da8101bd2c45ccdde0a288b9e99666ef7cc35a6cb1c242885978ad214928ad87aa527a98a934c879059390769d4c54cbdd64ec54a772f10a41d5226492a142661e42c25a7537686e8c121442a2e7b0915b45c3435885348833fb4c4ca9c9ea4e80d05df1b)
(br 76
(k 8 5 11 0x31d133d432da61ea529e636ef0698e305929056e8ef415eaeb056e36ef5a9093bdba46c8d9acdd7e85a8f25fa05ea375011096ebac95a362a71b77bf470a0e4ae7a5fbd4af4126e226fd15263c1dda1cc6593b87a2c49652d3778cb20e2fe0729054c3d970d7a90525669b043760b391ea4de0b2515e242a994c1dd620a35880c85de5fa0c415c228f25a8a563ac9dbbe828b2623f4a98786b768a977a9e371d15e45845b1d1b528a924ad34a4508a8cae4afd15f070d34589db4c40916a957c4dda116d31171b14b2777843d162a6a957ccc84884bf498c361f2b0a4cadfa0e6a777c6dea3b46ec24389a7051de2630f54bd5d72f)
(k 8 5 13 0x206385967910382873778ed65ad4568eb202ef07f77bf6a60c2cb3293b0a73c8d6f563a948d82371d435de7aad4a09ea267137c89e8f9899ad0add658ef1ea778ef38ca40e333779257cc4d5a09997ef938b7446d7e3e45f994e2ad17e203338e8bf7a90f17e738da15fa1f23e626ad0c789bf415313215fa3d442bbd5b2f15240c484baa9758a9779131ea819e652cb0a9385ea404e17e87eaa44053d27b337ed05df1b52a2c6086eb05d614a53aa7058d91907357c1596226c712c82c6ccb30422abf3998ead448cb3f489913818a9c6c7c9fb1308e386065d65a942a5f28197e3bc81c7c638fd3e6672f0fd769f2cb89ab5160658f577a5e4aca2431de22dfb377c9cc22deac707acbdfa2433377c6c8388e9fe3676afd0aa1)))
(br 82
(br 124
(k 7 5 11 0x44d32495137ecec10aa1a58dd34cad359fc70913276dd69a2c43c5095418542ef1baa9458ef40c45b7419d064b4dd1535345996523ac54a2c758e12a606670fd82abc7e9ba08b7ebbc22dfadd9bc3d0241444bf46eab6415c28b63889a2c6e8610c35345a54494fa4c5121db3d226dd45b1c3f60a3c822cd6fd0b645c143ae727e8c240cf2959e84f61f2b6ea05a6cb)
(k 8 5 12 0x2a48dc1422e664be369508b05a9baa945ccc4162a45c6ccee915a12b2f2643587f34a160ac70459ae0e2144288b97c860a778e941457842ba63aa17eb2c9c86ea050a46ce9112cb23640a16a60e94ca0487a4289454375028508942a2e5e2366b0c29513b45a26cb7eb4c34cf21fad34c95a28422c449e5fad365840d8ecb08b65bbc44e7612c8b4c90315e45c144f512d365bf47a8f5569250959481646a952258f3d7e9168220a8b20a4155ecb12a22e0ac704ee7ac72668b7eb4e5ee1))
(k 8 5 12 0x2bc86a624360aeb0371f2a145bbc2a50757afc20b2f958538a77ec6c76236fd459334160ec71d64ac748e9428e982ad4ce09595a9c98929878a98814287382ad4ce8b978851d24a9cc255030512f89ab5961cc254e618d0ab53f418d1195a4b058db4c2d4bf4583e4fd20b0d4ab0482b2d5e266bf2df050829172f275fb136387eb1c2b4c7275fb0769847d9705063cf60a2725167b4b4eda6fd20a65bd60652c5fcec1b473828672fdea6917e6987382c74549254152b4110532deb0308b60bbe36e1)))))
(br 101
(br 87
(br 88
(k 8 5 12 0x22add205090834688d1ac35a0d2b052324c83bc4c6e88332887b74eed34a93b29c41bac29a5b1346ba41068d08d9e89db4d069582841a471b0832b24dea24d43d2b0d7088a91aa904de373514a86b4d2b056ebec29a19e7a46c15020a6a72561a0e6a1106a50d3399074161a95708831cc39ccc9194a12a730ee41895a54e75f99aa43b8a9244958684aa9ce6d36ebe4408c74c831ce432b747c9c23ee32a54889145439a3283b1c41a0e308e6811ba31d4a8abe51a3ac14f1b319374190739a34919237db847d8408a77dce67a3a47dce48ac947d903213288d8dda99ad133bb4d2aed08114aed8c863a95c21927d375521c2770733eaa53248ced0a9bec99b74e6a91237d8a5c8e0ae14a80fb548e7518d8a53ae5b530532b85318c8abb54f2314e1d6a92988a8c770c3d0639ccd1af5)
(br 100
(k 8 5 12 0x629aea61f4653b51397a44294ca374a51cc194d6eba9839bd4142c584bae661baed0c6628dd41672eb89a2c44d421a69186be4224910e6a1122265a67d768768ed69a656a044c850575a8475a443ad226162a045283f6a71b11622ce6f96e87d1417d88b7cb148d9f6dd758459944894c116eb20ea63f4528fa9999cf5eaa91f23e5523e5a62a44d398f90737cccd2d0e6fd898869dc21ef9318f51c516610ee435a7151ccf28d)
(br 112
(k 7 5 11 0x3e443dea7d890ca49ed2df32323207ea55f3371023cbd61f330f213d7ca052a1fac7448414899ebe506d30737a93750886c3c999418d9de4627a76a543b636ad1c5a69910f7c9071cdea14efb112f969877264448e31f1127a8a5c8d8aa73c8728d386856c361ef90d353bec21b0f9987110d53a3f591f2539133d69bf420e6620e46f54a852b4c29672a3a3e21b0f53c8e0a8d)
(k 8 5 12 0x11a5308da8c8c459522851b1334c489212269196c89bf51248c7a98c7a9e51a4cc4cca0ce58a7ec4d16c70a19c87927aa1928a11ae3a0c76f484449849c8c641a3490b4e0a20b392a490a0e44b4c46c05ca224a9a464f2a44aa35ea811062b4c220ce99c8811d339a8820697131028306b349397da448998c309d28d8c91b1378cccdfa1e42b62a8d18e890c79ca44329121134d1ea041f721328e91d2451f24f40a0da64747594e0faa182839a85f2245ea8d10212a123299cab5f63e5392d4225f6ad90b4d32ed))))
(br 83
(br 88
(k 8 5 13 0xdd1057c91b1cd230c12972d39bd5f6c71021baa93988d708a8861709cdf22949a9c2f5098ce48631c46c34b6f991c3c10f4796d2a1cc8f12244626244e6ed8c882a14f912a5b46952eb08d08d50850a34db198286d0da47c64a8853368fa1028552a35d24742550a2567b053edc2464e109164aa43e8f22b70620420692911829931860c1470a458f0f26a7c87d70a3c638a51028533a3624440a144888142887ccca53cbe454baea28d7a848cdc515ea7da048d08f7ca36a911e23d83196ec0c4a85f0674094d1a14c2d91326b3d2d70f39a55d60c186b84236819eb75f6424fb15a244ca22b2539c340a54294cce2152a192918484f7da04c776831ddb2528a9c90a215150fb0546c340fb3d3b4e60e73d0859ebb50227a54d3d214e66586a54468734a903264f25150d48b75f2d3)
(k 8 5 13 0x10331b1c18f036e90360bf446881a34f223c478a6eb60b1411ac70dd90a04f220582d318e0f2484a9c958e97beda60e6c7063a446e9cdf6d34c88f1d669a04f55abb42b40faf960a044f60a569ce062b5a614c851137cb94ed638c1102532632315a0c69cd044f672f910f4a93d3cca58303027af97ea565256b4c7a9fa3d4fd8189107d3cbe58ac75292340c54a1ad3086c8cb63945299e06c51037a8819037a9e5f225afd12af554b1d1ae10e60e6548e11c2a09cd2af518a3144dea2a97abe61e21a95152ad3f45abb5a6152f90ad7eb8498a8246844c142d8e695a7bd606c9))
(br 71
(br 88
(k 8 5 12 0x1c502431f210deac703989542cd46094ae17a9df1b0309de950911848681236a99dbac3987c9cdd629452e5af911b52bb58f53105a88ed1e43b4754aa3309b78a520af963c4c0b70d77843c8577a54a91d6831cdea4249d89d90d0277bd5da214730e72b07387d4409141bd592294f516e1eef04dd3d33a0dea4c50d21ef56494d6eaa5f33322a7096a3049ebe421f359e8a18cbac3e8c11f45a88142a951ae98289523ac126a049a8c6d1aa51f64147926e32d451af927a27ac182894be4c1b0b85ea1ea9506554be5bb03)
(k 8 5 11 0xc74548d9051ea8d758ed1ea779cc62884a3ac58290511a737abad92b521e10344dfa40dea8d63880ccc87bd4eb1ba44df2878f9099a265d7ca2dd6c564aa433854be467758f9638ef172671fa4686e9acc17cc3c3148d8286b305f2eb41845c74fd1524aa5ef51faed0d63d4459baa99dbe4475167e9d63f5da2544f62a7ab05f28399864bf4f91f20f954a2ede4ccceeb06b7e899b75f2c78984e67a1accadd2a2c724a7e88d3f52ac103f5f24c51a9560b8606a5))
(k 5 5 8 0x951f669ab48c9f6185723edf23e6663e62613922ae452cd6ed3e5a6a5))))
(br 105
(br 83
(k 8 5 14 0x10a92c6d2b1ba2255a18e36fb16a5c89dae5fa2e55a4952b12a28a957eb0532e1119205fa13b5696c52d5f1b7d8e95a8b540c9292525f2b6092f276274d7135cbf44bdfa215022529560bedc22249907db1c75c844bd029d4cb143c892a7b2110627a758a2052ac17ca94305f61314ac6ca593d8dba48d90f7db1dda254528a59cb1c86972e501ce924d4a8a4a0572eb172244b946c444298e18e5b1223894d1a4aba48d9d29911b7486d6e932085268732dbac6e9211216e98ccafb4ab060a4349912d10292c144ace6244759cccb0d4ab05f2b110113a2363992f44bed2b0d60888c340f30d448fb4252ac12955a52c9d3e4ad14a294f2c17e852ab41459e94943e1b2f4ab042265e9d886a758230502fd7088d262990958a89088ac7131275f69544ab5dac9)
(br 87
(k 8 5 14 0x47c0d26b7d8950d6415224a9a441a35d6297330fb48b1c9593199841d2e421d480b949570a75f2bd0eb48b244b491ce425b6b7d9d6834e9514944ebe4634aac431c8310246d073d449223ec4508d63a9495af52a2e49d92224a91086be47235a55c2bd324e2fd08da5414d41ae4395726394d221395cb9435b1c46cee1026b839d6714e8dd3ad071074e907639c52b0558ba4359314a8950fd5ca241127346d7e0897ea55f707295c246c8da4441d220329ae0ee14abf4488448dd83a54d6fb5e925112fd089a253aed64ab4838c975a361f47ca5476984fe101449ba9d1921ca8eaf45ab2502384c92f464aa53b070e1262ed5a93149492bb444a757b1b14a2247ca55027f358890fd18cfa17afd3e52a3b03e9074a8ecff1b0fa3f513448b120ac93fbece699)
(k 7 5 12 0x41c41d0abd0fb6ea5e095921a99ae0efb12a4565eed5e89522b2f64ab47ea261fc89a24ba22afb3f52a226fd11344be65e0fd5693d44b9411a95224fee109090b3d44be60ea509d3e44cb860e2f43b4f954a667613b51d3ae910a24a98a6642c1d3abd1fae18d80e29517dfa2b55231d320b9b096190a624050a9d132214418e49ea901d922e17e8a99adf6ad5ec1d16bf)))
(br 117
(br 83
(k 8 5 11 0x414a89de48c5d628c582b044ebb43a52221452ba5ca1c438a046d0817abe582b109d8282aaa485889053bd8249444c342aa744e9216090374890a6481ba647291ba315f63ee46445251f3238287f0814ec15d2a53383f8a54ec1444d522e50b11065868fe13a7f24a7182b04448691544ec0c5c95e0e29da8c14a6e9b58e911a87ac42161f090ef91beca895146857a356208d2767ae9b9824b21349fd4b058daf42144350a435d2e50be7cb05621ba3ca6477b04304e982a6a375536b1d23ee52304608a98857cb067a952b62d6a62549d088ad6a67984ba5de67132374274ba27583053f89954844a7442899aca5443d3ae977c6d7a73)
(k 7 5 11 0x41c649327f14a649ac609153e6be326361babd83ccc2253220a50552bd83c4c234195baa9648b12265894d7a19c5287c9fe0ac914a252838618d91b212899ba352abd05e9fc1961a435ba8d20b1948882a0e8d20a4e637354aac58212a7f08d2566ab914a2749a8ce4ea361214a4e9fc19c899b93a8d0b12e458a76d71382af5d283))
(br 125
(br 69
(k 7 5 10 0x1390ae7311b6e8dd9089523ce63f626c908f1f31356af4316424950f15b21ae8911da7cc847cc167208d9e9ad0a2327ea3e26a50868987e9c2c11ce361f21caf47088aa94fec118e7383abc2b5922146395ec9153568bc648fd2b4bd63d1ce623e264c4546628d2f606bf)
(br 87
(k 7 5 9 0x2a62729d728811ca9d5cac47aa0a8ab24708709629d35af47088144d9229c955e846b746497b0538bf4325420a5369fc3f57a2054aa782841c2684d9ba251ae11c27caf52a31c394cae10651c2295eb1b21a436a3073fa543289229a3562c1)
(k 8 5 14 0x6e8f51ac434a87d89821a544e9ae76c911a27a49490c1dba6b54af43192d8384323283d8e7620e9e9adca152430ed5489d13a5d929038d9adeab10c97e8b160a062f4c717aa514a2f452b1533110c624edd6489d4a57a3e4446770f1eb0352b047ea0663c4c7e9823f45e9139ddbd8e2660705338465c22322ec157b03043305621caf9898b11f25888a9ba88aa4e19e8c18caf6067319230490b7493a06f95e92d39562182c910388af472ac4729067a3063241481a2a1cc8560ac5eac747847ae40d30560b2481854c0c778d240d1e419e854c3d12bd18211edd8185ec0c2f606878c9779067a3245264a216a2c17aac636a7)))
(k 6 5 8 0x11ea911e20e8f1fd5226a3fc6c7ca3d5ae523211f354c88f56847c1c7f54ba47e8993f9511cd5a11a6ebf552c9)))))))
(br 88
(br 71
(br 101
(br 110
(k 7 5 10 0x5848abac32895609cc9e84cc6ce612b1b276eb48bb48984c9133bba4a9a7aeb4a92714ee913d4abad83052760a975beea60a957c3d47a1bd40a7b09234387be4538eb14f35398538430faa71068e96129e865b9faa5f303)
(br 122
(k 8 5 15 0x107191438a9931b2a6eb1538d8a950c214651159ea3446902b5358c920446be54ea1cfc4353d60864d2552a1c9d4610b3f49d7511b1d54a414a93e904832a250e2a52454d4e5a3b6368d6391b2433b0a927d4dd6fb057bd8a518e2966ee18d8529f411b3154a2aafa1c3c4fd02305320e11d705b0cf4fa2642950a549f4254c26b4188124eeb1028da956a07d1ad02eb0859f87d40be4538f99f828e9b058da951b03)
(k 8 5 12 0xf907332832bace19ebec46d22c9077a85f20a1bbe7a6488550be42073d75bee2aa521a28d4a15e21542214faa57c90309546b049e85b28d1a226af53a95d21f4f908c985028d15e149b7c4e560c2814d449cc2c126a859ea55d7050958490f3aca57790d1433d0e250c6489864c9c81cd67a9526a28ec193881c548da94eee982ad47c842be5462964e294a1c6dde4548ac6c968235f3614367e102578da8c214a58c88ac351932b1df620b352de54e6f2b22614639855429951a1724ac4e6b3d2762a36f898fba9c65d6ed)))
(k 8 5 13 0x1ba77c6cb91221f2a511952c0cb63743d5f27d3fb043f88516e3620442bb42096dca3e43e4a93ecb4e50ed8ac6c469033fc1c64b05eac727e4adf23a41028d82b043060a64be4b62d41d3492e45ab066f3b8181eb1d60c14ef0b57a87ad260a2d5df378d9435449fcb483a6a52c1441d1a4360ae512188943928a89f438b96721c60e15b395249dc1c5291b7acf51aed1dab91ca3944dd4af57c840bd41f54ae15a82b4fea521a8146b044356a15c92c1e3641d43304928862b50d60c9c3b5522ba0e16a8127f3d0eb0da4c6deac97da8c5a8c2465721cb050f530b04454f554b249c9051dae55cc4cfe0749fcadad60ac120a46dea54830ce5f2c91da16a1c51a811ea2061a4351af960876c6446cba5abd45249fa77077aaa49c8f560a6ef964bed46eb))
(br 81
(br 70
(k 8 5 11 0x3acef5a83ebae0a324759c4659f6c776c6413b57b2d0241c60a058e32cc776ba441d8e07f5dbad0241c39aedca4f50727aeb039be5961fc40b2e0f4528a425d6728fb77c6ddaa10cb325233edda304fb7787d8fb63bb5ca07f7294afb0ef8ac8c919f6227233edcac70c7728fb3acef8acddf2ad096c7c4560e6b2f8a39030557874b1c3ad5e5da0457ad42445b91857bac2ee0ec7828b0a9323107a4bee2aed3e8ef1de910a9768c7384e57d97c9189cbee2a82be54e232919f6ed1823ecbb76b94839f6196eb8abe41db238a9222ed1d3fbbd5b0d07da860e3aca72a63620b030a78dbed8e31c91be43f9de3ed5b1b071918ff075d8a70fb7c92303ccf5f6c79f97c8d91b33bbc53abd96f5)
(br 66
(k 8 5 14 0x21afb1f269c7c32e1a2365d9a7252862a528fb434b97083cbecb7b4df2ef07dab54a32ce534c69cbc9ec71da1958e5c8b93ac76b2d4211b27e7786c8d055a91b3d454bac63c7d9239475ab4414f9529f446d5aed1deb50ef5c857658ef8d9dda613f32c34698939e44bf06d30d73f27e77c6cc7769c4868a90f535c359634d8e7d0ef8d98ea10564f30d72ae5f65f26e3b4fa2896a0e582cdc3d51d82c6c8120e1cb2591bb542285723d411b92c8ddaa107aa3a3d612f99b9238dab592434455f6a11423b55ac90813946582ae5a67f)
(k 7 5 13 0x2942ecc7769f49f8ad15aa59394e18e18263d7dea7d1cab92f8b9525de1f47a9825f0a5768c17a94e3049e236ed14ef51ca52b04b92fcbc529daef32bec569ca1f44e4ee6514a8131ddad3017cba3c8eef552b2434c698909771b31df7250d35990763c145d8731233b64e657d8ef50bd4fa3b56a99)))
(br 93
(br 63
(br 86
(k 7 5 12 0x16691132508e4395f609248d314b51b1b7aa942cd223ed070bf7dd0ce643c83bec838da41df7230fb7792d235ba6552891899286a57dc958e2570f20e272ef12a3912277a9bec83c8e1af91078d8c74dcef4c89ba365520edd4a84ae370f0b91de7efb09112a7cce5077d84ac6e1f4312ad324e8d9ea7ca0f235288dc8c41c927311b778f96ea448d9075f91b6ea5566ed)
(k 8 5 11 0x4347dcac5094af514a13d50bedca256b308ec8542a57ac143e8415ea830ca6d4a869a5670c3c91bed42ed172256b52fd2b111424a886a0dd646d0d48ca57a88305d435f643646f57c87d11b4185460ab332a549192350e36a176c1c3e8f51f54a3ec91c3472891c261a8d0e583a523d61b2d20e236a53690705990bd49b89140bedba20eeb0dd7da44f586c152ac1083c141e4db257690504141cef8dbb54243483bac4a5ca1cd2d4461af912b2467dc1e3648cbf41c1b4fb052d61aed4a8709f42087d399744360e12b078dbb5ea99))
(br 65
(k 8 5 12 0x8f9f6e512a4c88ccdc488654d52ac157bac2bd2208d84a54993288da5450e364ca4465abe6a28457c9ca18a18cc8c42832dbb1b182658b3a4c352b351c88795f1b52bd43950d7790d0e552bbdf629452bbc9914a43dde1944690f24a955ecb17e2bd22c17ab8431c6d5087acb4dd174811de608995f91f3bccf0d4a8f5246828d31a64565a544352a1073951a4260a9530a055e41c1959683a0a9515e10b05a38af91bd440b75221ba53081508fb7a8b0c8491c3dba60ca54af917e6385994a771ea294eeef8d8f5135868a14248a8f59aa566eaf1279da8627a7acdcfb8dbbd961a67cbbc49413ccb3d87b1c3e686bf4c92d4648dd0caf12a49484a0b0d4cafe0eed)
(k 7 5 10 0x46c8d91b41ce2ed1a61baf90dd56bb61e91086a55a63b4958f56e869bb4ca9510f14b057a90776822b4c869db237ca35964647787d7a9ba910e54351a21af582a5582284953d47a87aa55f29912d09554c8c5092a4c89991b4df212b2376c1ce6af)))
(br 89
(br 117
(k 7 5 11 0x60b24528c94a95c2e499488b942c7c4a952324652e50a2843067a956997c7a94a5681f50b051a61116e9160ac11052b672257050e6f5149828a4c3dea850f545612ad8d93b83b252a49d391070724e839159cab42950a76ae5427f)
(k 8 5 12 0x31c5f9de21e95608f521f0574863bb43bcf54ab042554e31ddae918e34c968ed64a561aad3f90744c74b1cd73b21e1fc42932f925eed698bf0ce939fc4a9f2325ea25f0d76c3cb72b083638f912f8490aed21aef698a525452a14ef04c8954dd22d324620d4aa96ebe4218a74acb6264c93998ef587b2c82a46254a5748246a1b250a837684a94b391a652a144950a10a29d328363bb42929142841a55821494a95ac9a88c90ad649cc4a863c1522122736492b50a166a2144a91d42b2552f58789110d0c2ed4884a89953b4cca0856499dea831424298224edd06d93a549cab448dea85649fddf1b))
(br 83
(k 8 5 12 0x72be439606394dda190520a529cb3d2a2f58d87a9f532c11de2b48ac34ce11ac70ef32b050626497bbc0ef19cfe9560be656127778950cb39454fec1060a52952646d3fab45c821b271024f4ab049939cbdf612b0d12aad081609ca099bccf5d30512311ab59e86d4c83fbec4ab255aed8db4c7c95e48c32bd5522bc814a8ad1ba455da3b592651da3e5ba64bd4709da195f210352b1dea790f934dba24e63bedda48c3a69287c0dea8148832cfc5f122528da0f99fc4cbec7468ed0f91da445f33732b7454bd43e47cbedda40c76887b4df2656e90f7aa447a8c97c91b3e50246c40b4d1f122369056e8d3245f30f278f93b4f51f28157a54e6cb)
(k 8 5 14 0x40898c240ce8320eb94891b26ab94ac15d21f24156b2b0ef5ac6d321024aae41eac9508729424aae5d2184414ca41ce9309fd828375848ea6c92949390d24af96994aed0f986b74375da0dd76995229925a3a60a3e5da56c3e61b1308ac9dd24e51b76995ba454f51baed5aa54768dd12b0d7c8490b60a5a8d1ddb0521ef59386ebe487bd55251c3bcf9a3cac7a869d1ddf2320b438aa347c9537a8813b46ea26f95086ebe450bb48790f38bd41a7117c8f97a8f941dda7d4c8dd43c41e0af514769be46e9217ca0eed4a9cc3743ebd440a940e449073213689fbe4ed8390520448a95ea953593f246ed3bc42440be646eb8fa0d96af))))))
(br 100
(br 81
(br 117
(k 8 5 11 0x15c8e91a1378ea64ca10aad3e44de3a99122305168d2b97c3e6723d51d18a8d1523c91d3b996523e4f520684ad5031f0f59487da46f58d89ccdc295a6851379d85d2beed7ca556601e54b3d4ac14939f249d4af5608f920630460a95f33912a1f695469251159ca366e7320e2542a62b417d909282fb20f3b9fc6d5a7f1ea2448b8d81dd4a9110923b0513982c566e8b32909142f923a849eab50ed50a3502af052982690b540c760a46c314ad3489546d6e124e43d4c28d2a49c9424e47530b15f21122bab42a55b410a556be4348957a91b8a84095d6a60a35f68f)
(br 122
(k 8 5 13 0x12557caccb04aa3cb61031d4b60a91c6c2b88d0ca890c15aa054e474468caa702a66e8d47416a8d9ba2e36572f8b5414948fd2066e8b8f8a52047e9028b0fd2066f3b15a2b4568c534a366f1b3f88117c30861195fa8d08183a642358e2468d408ff3b0305fb372e8c140a2d7f03091214a77e88cb1481278855f8ad1021aca756c6cb78bf0f4d653bf51e49cc5063b064f3d0164d28f608852657efd11e22c8f2c27f6088f448459151ea3d4aada08a0c94c7182408c756c0c0955f95b3f9290d29447ab583277c8279425f3f5070a1546075f24e22b492925266f6f8da3c8a8fd2629dd460693afc58cb19acf9ac90313116a5f819318a9c4152e1b09feea2367f0f9b083897eb2a79182a4be7f18a7ea9d421e4a5161216626911548cd62254f7722af99ecfd1afb)
(k 8 5 10 0x24aad0ad62d044a92718b6186a345f8c14588b478ad18e89102508bf80a1b154688f23446ab449c8f56a254a1522a67e1f68b47ab445883a3df6bf42bf47c8859f893b2d0515af9a192724ef9928bf046a855e8117e2b43aafdf28f7e9514ac2be124ae5210a8d27e99afd1f13276cb057a34b6236471b8381562abf0ce39a3c18f078a8b58d91941d15c497c154bf4088f0812a8f2bf63a2486ac24355a4944551abf2422148aa24e24551aad63be5f6ed)))
(br 71
(k 8 5 13 0x20add2d47095a3746ed04f99ca2aa50a5828209ccf956b1c7c8f9548893d4f956afc1a493be54a13932c15ba2368d5a882b741ae2637642a963a0c4a96a0409967aa90a57db84ed898849ea53ad64e254f51c2a509546ad44a8730cea55abbe362d47ca9c7a89ca9df3051ea16aef16af5a08f515253d85f29587953143779f3211eb0508d3b83f5032776c4d5ecb2361153166ef990882ce4416723d5530fa98f91529c96e2614b3914b1d1eaf920a7f418ed15ec516b094142948d5abec2d5f6234fb0f912ac15295257b7c4d96eb)
(br 83
(br 101
(k 7 5 10 0x375029115a11a454f248cfddad3246768f944d22af0fb9c87cb160614187c0dea0be2bbec81bd6520fba9bd63621e6e9438a9e47aa54529db13469372870f121a1953153219fbec62b844fd6aed206f540a2c4a87ccadea256b35a8f54753243c8e8b376a655e73)
(k 8 5 12 0x2b456be44691b1356ea050f82bd41c4a55691537463ab64221ec521e77915415ba3bd4ac118e1e5ba1037c9fcef52ab686414778329e4d23bd4ac12a67793d2069c9dea546ab63640d6b1357a87eb75831b20a31d3214a37643413e5827f03caa73d8dbbd06fb11b339ba0ef44c6d4a20af52243fa55822266b0e72b24a1fa54c75ea272af1ba9092a7377c6d32b309c9fc8a8ad90a2e7644c7e8893b58e12aef20afd40cec8284ab05121da9921a9556becce112ad0d2c123a0c752a2b3d46bf48e8895693d414992b43e5359ea35faed2727e8ad8688b254628c518b3d9cbf502efb58c129527132732726b2772118a848ad86a544695a49492c144956698c744a9128d4cbb636d3))
(br 87
(k 8 5 12 0x8120b1b082c6c717e83bb758291087bd6561fb410dd1ba8ec15eb2b39a647e852bf5222b495c4d1a14a46cf41aed64e42b642738dbbc5086d0fa738dbb532d303ba65024144cce489ca4828f51ea9160a06d6315153d43766a22d33058d831502204fed311a34ca98d891235028383bac3b50205d9e9ea810eb3e47e86d7ccf58aa12a6778a9a2ac17a90f3d65250d538da951606b7e9a40fdea19d8a811d6408dd24eed3bc4d22414569eb4121276c4c3ae6f532127791d769237a9013b4938fa1860af5409234761a7702b637215a93137489c75da0fa573746eaa7057a9cd3214c399f4374ae7724e7ea3e49c733cc4d1acb)
(k 8 5 11 0x34ca10a1b746ec8450dba0f952b76427f7dab424aad0e61fc812982668539bf55256bd43e5523f95b10c40d327f132235faa90953fab686fb45afc9d881758d31323d6821f2cb8fbacbe1ea9924e1950ad31962947a8c281758951329c90b338d99dde5f832ddad3256132f565c3c6982a45ab4d33298f8671332987bacee214bf1d649c737ca44398759cdba236759cc75a4edd3e824c9ca91c2ed56a548d885508758ef5ab052a810894163631d0a24e63a249556a94feb3)))))
(br 82
(br 124
(br 99
(k 8 5 13 0xf2f52b440dba7a8d3298b31a7253c89bb2d5a910828891943bafc1e460d68914299153358c513214e893cd0e42ad7d9051bb135993f04cc94fa2cd1267182fb699fc29c15d0a79a189796c2bcb6dd15f378983c8cb7ac3d7622ac5029cca3a86e95abb3cc86870f06ec846ec1d8a4545d832975394567f21a19fdf609ecee1ecb0f2c169a2c2e8224fa40d4327835a5aa932b741f5c222457bd4c20dd2aaa4d68d103097c14da42c4cb6207050861b54f139ba42a165a3c1f55a26f1f448f515e7d116c51037aa360a2a46092d5488915a6b46a3df651c709166b314658cb2fa25a6a3)
(br 71
(k 7 5 11 0x409250cb379eb744de4a41bac9ca8c369060e19fa061b5423852a1b43e96506fb5383fcdc49dea3bc56c9eca4167211556d851afb51b048790644ca98fd0fd89a0483b0cf5421213f4ef136e8a9953b0abc4688681c14579530f0813285b0b0c86870f12a3584e4ca8b90c0d521dd5edd629033bc40cb093d9c90b0f2ba0c2b8810c3614aa345be5681895ac3373a90642a8582cb)
(br 64
(k 8 5 13 0x22e6ed30fd0f27f69a644866e13cd31a68fc0c2425767add9bc3d16cb03686d7a9e5163ed061e47ea55a6c10836083cbac89a460c575cde72a124a20e7246c14396470f106d365abc41854a0dd64ac53cde1eb31f66985b2ccf249487c74ed909150ca2192565bb4a4859cae1efd4a92712165b1460a3432d1295c7459bf4469fa4a91d80d160a1322652aa11320ca7f35bec3b50610a613f96c838ef879433bc48cf2429fdf6266ef41da7210eb828a114e992563f5972987877a0c4a90a7f69ace7a2543ca1420e421de5e2547dc867e3f61ecb6eaec3b4895d877c55820c281996fd18216d768d8289c9128d11ac17d87eabc7eb040d7395784322a7f60cf5a6a3)
(k 8 5 15 0x1a69104f9f90387a2c3f8374f22c2792849ecb458ad27e22afb569fd46c508ab4cfe1f68b32dea10d6107ea562a22afb569fd46c115a132d315a8b53883142485da21a6449c8393da1c8491a45f64bce14692f4854222c1e516a16eab5761a612b39207432b4837da9c2867a0da569433d90877beca191c879f73924a83c8d2abb60846b8410f4ab743d4f28d579dc87913578dd3a8d33ad0311a509ba81c3cf28b21e59a0d9630460ab4838bb569fc609da49c7f5685f1fd1afb34d461228b0fe1031f73f1bb0f3cb2d16c52061fad39e88aa2ccb27a4f5fad3b0b046992b07754cf61eb30ef3050613256a44b09ea21e7dc855a4f561608c136a2c48982835389112791cf42c2fb45c844867a4f49ec86c2c13faec3f8778ef488febb15a4cb149e925456c2c17d83fb04c569a8ccb29))))
(br 112
(br 70
(k 8 5 12 0x3f42e55a172ad7da2c10b135c92f11777092ad538fd57b4c0858fae5fa7a88b10320687bed16c5538a929c185825b0891b5fa7a90343cd6c74787ac14828a77e841965ea9512a0a6573b9e55ecb1de1fb03568a71f68b1f6c13c90f202fd21e3bd16fb97881103bba8497a3eb9029e7afd8f896bd61e57b2c508b93f8f543c8fae506850459fd8a08b3fbed72c182aec3ed2a1847da54fe07f72ab4304f29518a890f53f8629fd12498d8c11debb16152582950ef298fe89408a0c4c4295c4147ed85823bd8b37056d8582fb478bb314819fa8920a9bbd58ea3)
(br 34
(k 7 5 12 0x328fd4c9e4949762ecb5599dc638fd5789918e790fa5698e1f6a0c6d13215d8952b5667f202405032d88cc0c0b5a9c85771b0f21ea795db1e1e27ab93b44a98e5cbf5a61532073f8d9fc3f83fcfe721e4ad19d72a77da2c7d98a2369909ec6d33215d8af11341177778ef5995c5d87ec3d5e65658ed3f572830b91a84291241c8963972fd0956087e97d72fb69842ae56aa3)
(k 8 5 13 0x87c0c5b21e272c10c33f09fcf5822e5fb037da2c44c89ae5fa22c7da0a40cfd8f99c17244d828b7e830a2df72f538fd57b4c5c85b508449e5a6418c74c95ab323e87869a0d6625463a3e50d2987a2d4e1831b1051057ecd4854188550c0c0957ea0d830f4783f52a6992d12afd3cc3d5ecb27656841a37354c8ef1f67a8fb3d516c11de2198e993c82d483a9c6c87c0c32c7f3cbec54e3643e060fe9e9e5f6999086390442c6c4ddea13242becff3f2bc4ae6e22c830af8da64c17ac3c264fe3ee5a0fe8521e394fe993e8578993f92b27a85fb41828790f2911f6771a617256c85f68b97aec4953732c8926eb97e8af4bdda254b91762fcbc3d6c23f6827f7d84890a2b512196890fe9ba1572fd1821165f0852f912396827f5cbeda61da1dab947bed6aa3)))
(br 93
(k 8 5 15 0x1332644ccc442885699069113242a0441c8b6e8995a8cb21506690ef1a6265df1b32df60fed310a837ed4c83c746587f0c22ca2d5a8d13250c48d8e7f087c45a61eb1b43e868d18e2152d778f51eb4387d4df62bc9191b6e9fe0e792861e445ab4194a1a4657b0a663634c2ba643f9e43b869c6c1dd5a793fd4df7210a14c8f21327f75850a044331c3f906858788532c41a4446dea99348cb0fe8510f46dba1fd73110a1429975346c1465856a46363ed025c921236991bb0724615b372cf1ba1becae102832844591b0af05b0a643b898a42fb329210fe3bbecf2ad15e1dddecba9877964839076e87a965decb01aec31b3fab51a95099878408fc40a1f537d8d310a2328d285fb0f0ef53bed1643c2161eb33bcbc2e6322d82360a839fe463bc329df2510a215de8d0653b89496a484ca77a192716a6777cbdf6a3)
(k 8 5 14 0x8da8c518a32163674c149f8d38f8ef34cfb8d88d254911f68b5388aa2c0ae2167b1b44a8c0cb195191a8f0810d340a9e5e49c16e4f2f14674a351f0508d4791923648442a367e46e4e817dbd56a0eeeb08541506d31ea1538f99c97c15a6a359896a32455a634d2789bf47e850a06330708f34dd625423e332147cd24dd271024ab4e5e254a147d1b0557b2c2348abedd620c4650650d85161fc82a2a8b538ef3ac475d27f5991123e9191f97ad4409113f94d196c24ac6597bed46b911659846c14b310a2bd1a15f1b45b2e0e22a7f32c8f0fe2b87f46857214f2464659088f5ca2c5491e1ca3d4d68f46a8df6c7))))
(br 112
(br 76
(br 95
(k 7 5 11 0x1f24ce1b2b10263a2c358ed959278695e63acc25e82bb5023b450a2d8ed30b0953878a140ce421a6517cd3838817caa5163b44490424b2b93c3546fb1f263844a0333868fe2d50622c7c9fc3f840a247d51c35f6bb)
(br 93
(k 8 5 11 0x86cb47a8b384856acd6b3714e08144a84b5518729e45ac863e15b232462b5a66d18e3f5423948169a24ff030ed1f2ad578569cd4e16aad2861e4b52be36f590c3c2847d11a895193518244a8e5e4d490a0dde0e70d27a811061cb0d3eb049fa1e1f43ca058a434d54e2847d3e460a8c3594218b4144cd45a88951a14fefb08140c7da2c3d52b3fc8d42106c72428106b46a8c43c7ed8d0247d3d63a85f20fe790f587a0d8259840a5ea320c3988d48c7320439902fd509fc3290246a9d1305)
(k 7 5 11 0x3d582fb2123c9415a9612c2950fa21bec82a1a2252384a343d44d2352ab560845b14919128d15ea163a8c478218958291ac15186511aa308d63a3c0bb27608fb3c94273538919238fa344c61e91a855ecb04a89ea55fac12d54631c515fac1538989cc39596f902190291b95970757b4c2bce64183bc8dcdce6cb508f55a8c71971f11b7ec1da6b3)))
(br 81
(br 95
(k 6 5 9 0x7ecac272d33f83e66e58c76939fe5631c609c4409fd17131fa7a87d3d47ad067e1daf51ea811015d9ce8a3143991415da634e7e939c42fa4e41e82f59490734c8984493c8a7ad842f8fd83a161afb)
(k 8 5 13 0x3ec7dab48386986994f0d9f97cef20eaf56b2c1acae2850214e2d7d949292ac902f99782051337292224a71129cd267efb3f8b50849cc8150a247dbe5debb1763f491c1c9bbd552c72364467e778af3bc7c8ae8f089778a710a5397477c451f732d9132327ac0c515eb151de46e061fcef5da24428c72590382be66e0fe4912b44c45f610a215392c31b2b97cef2228388541e1a2b4ef203412c2125df158d9fe46c515e31462c542a454779f7310fb4acf6220fd44cf50208f1c60a5b1f2d3086cfdf23e43fc35df230fe4550544a0447847c14d3ac83fbe4254feef918bb112ef0ae8f12a7f4085ec234c6992f95976f925a456368cbbe121f482a46714647ea258ec1))
(k 8 5 13 0x10f2e43f9166287ccbd4325e20e3fa845caa6a73f5fbec101838710e2fd508c10751fe8e1ac7f7dc1d5a8b5f8bf1faad23e3f8731fd722547f31e37075781fd12b90fd5cab54ed30ed1f644cf563aa51e18a7923622b1f2ec144583f6723d62af92c8d38fa555e44cf50f945ab41e58e07a924f25f45b143f51eaf53b2c538893e55a06aa73c8c718a314f2af062c3c388f3597c87e95af935a9e5e040be596a70da3e47ca15fa47caf14e5797596a1828891eaf91f2769f6fd1fa224f956aa57ebb)))
(br 93
(k 8 5 12 0x639fc2567a25b1b7ac3c7598e4452a28dea8d04abe5f6d30fe9e87abe43fbac485f246dea3e58e7987863be431df28b26e9091a7f7d8b369ab44590622c759042b5f671978490f541acdde131309b4feb50573e82bc251a9a87dbe44d5f6a39784dd2d84acc25b0994be5de242f94d4235f29acbc9591b96836d85f6ef12f39c3d4e1f32124aa1a5e2ce370f41c9b8f987a2d5e214f511d0fafb9e9239592924642c6dea6d3ac9287548d022132939be484842bece64251b91c1cfea112b7c8b31eaf92d50612b433f8f91f23e68627a2c50863d0df24aca3919fdf631c20c7fb1c249198f2d08338952194c796cce0ebf)
(k 8 5 14 0x42542eb25e26284bbe368910a4bd1f82895c3c74c14eeb313749e362369582abc3bd2fb086ecde7a3ae0a1a73d7ca0e14e0fa4a9f2d3579cd6624e489271f6d339a9c131a9b4c30830a5636dd3b89bb7425566d339abc7c842627376ea2d5a46c91c346508545a843ee368911b77bd43ec42cfcbe10289779dc48d4621475cbceeb32462cc749de0a059cbe26d314248d03278489bbbdeaaf0dd7d832bee360867323b3f4591327e6ecdd5e42446c4dd68f5ab2c699078d8d328df6116cb0dd45b4c9390f4587f23c4e5f28b90bed5ac70939c65621b3f45851ced2b598893749bcec97cac3f893a8c7f9588525e8145c4da61422149fcbc3588d3fab67258496c1d528b1127c8f993892ce49ac9e520ee1a63a8df6bf)))))))))
(br 145
(br 61
(br 94
(br 93
(br 118
(k 8 5 11 0x599fc74c249e9d23ec3469848d0d5a0fe810d33e9ce22af24e2cce1848d34241c413d66d34c9ce8a25c93a64888e22b5a6709f61b2f20a0dd8889f9fe4b531bb09409094bce64d4a795a2b48393c461aeb24a4ae22748dd0aae9848e12b49a9a72524ee99484cc26363844264ee94958e15a910ad93a64eb1a6708e934e0a7d86c3c25e5e3b84cabe3607f0f4bd8e2bc122dd5694f4a9fc2655e0916eab487a54fe550b54c8c746d2a71a183e92f63a5c4292f63a463307)
(br 124
(k 7 5 11 0x40d0f21e2129543d824ae0e7f0ce43d822664a6f08fc4d0f568d33864b5311a4a9254ca0e54483a4a1bd5a970fe4be1ea7264ca183091830f14e4fca2c9e2292bac4c8a2c2496a7b0f978e192996a70d0de2b52a1fc4be87454c94e2552f09956a35d61330d879cc538528c51fd4f4f88a4a08d53846a9d5add87856c24448e2234c51c63e97a6452b760ec7)
(k 8 5 14 0x25c88a642658f0720252925264ca2c492a02991ba46ce19ea9503030b59f94f938b553d2524b090449fd4a0d73d44d4f01408ad15a8d14f013984ad0d4483fcaccac10b5888c55464a0892561e7f25ec52261fcc517d8c8484acde893f98b21408c54944a87f53b04cb5305a8993fa556211187cad4e7382bac43dba133013986ed3d8e1130141c31d2a2d532839c686106b52943c8a72a696c25ba46c735aa5496886c056a9910240481d458e979381fd02a510263a5d078c95124a53cfc5165eeb14e42439acc97d461e1e4879ccbe1dd0721e12f37accca17e0e992ac9c318a718287528b529c3e94e474bc6421eb54c8b5598b12644cad52a4d4730b3379514d4e68923b19539fe0ae9)))
(br 83
(br 117
(br 119
(k 8 5 12 0x1032068710d8e92a4f50da288dc062a8d125a897224b314b61add129928949474fe1b032be4486f3dd362a9cdf603e8ab5539a544350f256eb046e8e2516721623c87946a062aaf0871069b7d91f2ba9ccf5ba272dd27e26c41a293d4e5ba490a7d346ea1e365cc3caa19cf7101b0c6d0f1360fe8706e792a680bdca64946a1424a737b8b61e48acb48e833af840a569b5346889a0420626511ee2d994295732d14a57c8e57c7f229e6a2970afbee2221ec1948399514bd141e52e9513da287946a1496a8e9f9454b52f258684fe264bc953af9)
(br 136
(k 8 5 12 0x12d15d9e90f2ad4d3f10994cac86842cf67e15a97958af20440ce4414c256a5c5792f13a9a343f9721f22e443c160221e4a7fa9879424af43c3c8892be0a1e4e2212b10f30546ae42e4c1272408975cabe0a4961329958c0cf48dc055d11b4151a859fd0c4ad4f47c4acdeb54d8a1851b3a56dd3f82e65b0d12587d4c298b5a985691d86ac53624b093fcad2e24a36a5c94c3c86a1e8d27e28b0d11a6da79fe0751032a369e4850520a6d57cfe29eaac061e1728689598d7ece4767e23b01079379069fc360727)
(k 8 5 13 0x1272024f66b0f0ff3f1ba87843c3ea643493c067e14f81b752b21e1fd0e9b12b4e8959be9ec50f20f26557873206fb4e9c64a990de1bc824ad4f19c8690e205ba21b0337c3c9092140abd3653ca7ac4328f367043e42dda182d9866b2b3f893d44476063987394d5c25493a767f0127e4a8733ed3b2538b042f84aa74a53f892d3c8d0df0fa993d24a4967b5127a4f49ed16a21c4589fe6b4f8187f2e4a988d42a4e81a767ee90dd959053ed314d9534e43c9cce23750f20a9389b87d4c9387f42cfe36227210e64b89758937093ed5aed10138895a751f080a760b4f629315681652a406a3051067d90d40e4e1cd39a8a6c5690d28a654e903207274a9c582f9)))
(br 89
(k 8 5 14 0x2327382ba41fe22af0fe10f111721fce34307121a5542533357688713b3d2240a6dd2e4ff430379cc97c360b2774c3c7093d07f58a7f3527b2727f19089938898cc45d303202133254069612add32421a9564c043992a445baf99391124e19d2add0fe93a4ac9060a548cc9593018d9393a45cc44449bc948e986d6c74886b05934b07343839b2696326031b8782da0c53e36254fedd38421c88a5582c981bbc648ef6e874ad53a077a65ba207115ac94ca1831f20a4089d28693c6d6b0116ae9448929c41864a0739ac15bac19591b32442a06dd1114d4c21f417994889118d95ec13998c6e880c750e27686939533e474c9ebe0e71124e8189539d14809ba87c6ea220ac13a66a7f11b9aa262646e89d80b060a5516a8184a9cc81ad622e19e90320a415115a888a0b51a2905092af8da243a5255aa7632f7)
(k 8 5 12 0x4149fabc4b8c78a943938e1115589470f29dd9e7b110c79da7f258193f8dbbc8093111b49533014a82c506c1708492364521c195ba1bd2e092dd23532950fe22a4ad352eb18888eb0463b75f223a4a463a3622ef1f20b1cf6526f6084f4df0592c7dee2a277833d3e7b1b2364ab1c469070d18e13f41bbd5b21c94439352c4da2744ea94de9f81bcc7a8c963e154712748787c15d249c32a051b0f7398959ce5e6f18e4be4e31c4292f117b8e112e63c449f98e27593258194725f27111afbdce63054513a39b249fc9636ef0c9408f76392d15b3f102f74b8c79382c622818a89fac463a22f7b194549c222814b8def712f95ac4e624e30ac4738dabdf69b)))
(br 89
(br 123
(br 78
(k 6 5 11 0x1320e31992c14474ca3883b9c5f209f25038c16a7014c945585dad30a22284d6964d64e8dc049a40487c1d2a212952b28e9c64a28a710718c9d34b768404e2750718cb05c2b5)
(br 141
(k 7 5 11 0x10aa525480b744aa32bf0c9809015783f5f880b25de2fc1de5fa1e8580b2682990fe0b30144882a4eaf222654d88090193abd322fd0f4aad41df3d4c9074a95b2556a415baed2a2264b19a88ea641c533355781c4ef474d57e26487a44ef7684892abf405c325)
(br 148
(k 8 5 14 0x16b032226152c569de424e930474a12616e87115e7d0ad84884b74bf2bec63e5471de87699842d4ff0392a6c41e4a41e4e385da4450723f035aa542567a1b484985ba1e41dcc38b928ef1430f960cf48226c929ded340ec36b4acce26c9ace483c9c828ed568ed92d2d5e9916a588699d299125374ca9b308953a44ac143f87f5ac960681125698f237469c947d1923869244522ed4a83fb7474afc12abf57cfe579953604176abc6e9ca1c64a790d33c8d387ac53273)
(k 8 5 13 0x42c252523e2235b778afc44fe0e20c238d764b115f909415ba9b0e91c25f92ca89c31184a54425ba416564ac613c869c4c699e63e0e284b748957a640a5c056a8952888b4c733a43bb74308e62247d33c05320d3424e64164e6720e41dda7f10933832c24b53fc3d2a254e9222425ba74a648384452ab516a39bb67a74909415ba0dd4dc26337d20a16b056087340c5ac66235113213f329fd364452a6e8819c2955ac968a81))))
(br 119
(k 8 5 14 0x35cb5470d63990a950d657a449e875978fe4bcdd1ba5d5a66b1fd0a4fcaf15e7fa585c9fc3fba61e0b14dab62aed06ed942469f0f3f857a1f1f1da326ca262c987895969fe96136ad3862b2509292d35b255e15142d54a3b264e9922a0ff0d12a4f49b86c55a613673064d1ce632439c461a7d0e6445a6999382b653394461ef909d8c849caf4cc34578850d699a089592c6d924444ec944e8c9506369924a8686b4ca1c4d9322373d2369964a55a701236709293051127aadc6c27b0d10d649ae362369b1ba850d69188d3cfa0a099e362629ea7e4fe831b699ac808732461ac94c8d32944369e399fc2784dd64ce26d4b8f91d3fb264b03)
(br 129
(k 7 5 11 0x1254a49d11938a4a49492c7ce646447da6ad01cd5ad3589f3259497251c2d602929fe36e51362321cc9e9b5a880a244f636dd15f5aa0e950b58da94fe13a43ce66f27e27a9d1362fa7d1c09937d3c9e6b15f5a884a04a51629d369fe0ae9)
(br 135
(k 8 5 13 0x1332f1438489d729da2d45a9249d129829cdd29b25e43494b94949539291b86bb486893ad53a2d4bf0b26f39ba5364448891180b949291b86bb5a75117217e9b7c81c4e7534d44a62284b4ddb1f13a8890115a445bb097c8b91730113a4d8a4d44de0de4a9cc449ca93a756a50c4eae61305748e90f986d2414b7474a4a1b5ba6942474a0e2c483a04a8c4612950c222636544526a74340a94839a6434af6ea44839d29d0916eae5da7f)
(k 8 5 11 0x2fc7cb844e86f4c90574d1c4e905749097c9fc24b2d25b1111f2fa1a12d2a4451f4bd330976892a644cafc8684cc9d3b2f7cb4c1ba225a673038945a69d7c85ca4448ab42132fae83e64b4b07d7c889279cda69976abc748b912a94ba44aa0af93783861a24ea4c15d23a57e7f8d9051c2f91132e4fe0fe1fe374b1728dce63246c869398fcbc92afdc2ed578852e45a8b570a74494e209593c349d212276727f70be5a707)))))
(br 77
(br 129
(br 146
(k 8 5 13 0x3bc405df1b09d4b8651baa5325df9709d74894b961f5b0876384ca1c9512aad0de21ccab10610e230a650ec9779111930121aad7585aa1c5468a2d6524fdf2b1728dd294868e6b527ea88674256305749fc3089d435de274c57c959294b114b5182c7c27ad32d44b96a4f8f85a94c2d63e871295894a828730b13296b291bd7cfe4fc5892f5f7784f60b1f04ebe68a12a670e299038ced63111451f4e2f994d7cdef7)
(br 90
(k 7 5 9 0x23e8790d378879bc51d832788bac8c89d4f6024660a4c41f4e3052c622e512a25501101b0b053a8dbdc8da9a56e8a4f5ba2374f2033f8689d0fa5e63e46c9aa8b0d0de7dad9c446e6a4ee8a0de999590f8fa560ae9)
(k 8 5 13 0x829d61d7113a68a970e960c6c46ddec71064284a50719095a9c4472c1ce94b91954c7cca4254779d2dd3fc6c3a5063a6029d37d049881d305379fd022629f90164bbc1fd0574d3e3647c3dcdd88bbc1ef11779958e9922a274f78d8833762219c77a5c60a74defb2121bc7787dbbe1a670610c977cfcce8512a445de1bc7dbbe1a9712a37495849fcca3e486c3c1d68a3be52f70dd848f93793295132e9398e91d2951d27c8f933a1edd12a3dc3f9ee9988bbd8ead22a394ef2223ac7c9ccfa4c8e12be6f222ef7da567a3943f9c495988f70ea88bbe321bc7d93f53e22eb1227d94588bbe1a2129727a2567e25613057490d2a34f43c8d90586c44398288bcde9111b4c9fdbab1)))
(br 125
(k 8 5 12 0xafb1c9c828ef93a2aeb15520b4924e1b89f67979de1244f2fc88bbcce3b4ef1df1557c6c2fe4a59dba195de494c52fcef0de12a485bb2f82c9c46d0a2150315758953bc889256291175d4d2f9717e17f1b63893ad49394a851254457e25d630d0de2fd6a2d50a1852e6512e4a89758a041bd829d7584aa5c495626f07146cafa36b588afce7471298485fc26c62132909d58d8f160ca3bd5b452522555b09398af4045f9de858d91b29249d7f2911b2fce22b5de15f6392c65da27446cef2f0a2cae5e6f0970e72546d62bf23646cde58d1b3b9254bc60929929ce5607360d7d8eaf8281bcbfaa95f9ea541dd033f17e2035d57b1c2be4a2358e2350a4b94757caf39bbe22f7)
(br 117
(br 134
(k 7 5 11 0x10f0b14fe4e9926a4860aed1219395e23b015a9f2c11324fcbf27ea4d1d6ae91f24b5225695e131bc9223f95b274c893d3caf24ef9768aa9479894f9e8a3c9e7f015ac44a9a22097a8d1e0a1de9534d5a4fc9f93fa3c156b25)
(k 8 5 13 0x1290b57485aba52a1d2e54f5df112229493af91ee2bd0210f94b758227a50e52dd8889706f204fe990714e8388712c69249a3ad5d30515a3145a95a60d252a51422b4788ca5ba15ac513b498f8256bf6e8974aca46095a8d911253472531f4a9ba731829d988812545ab7427e953f9435468f0574c249ca5225c730e729889157c9531022d4e75118af925e8d843cfcfe2fc57ca413b4ba8cfe8e3e63ec9848c11519fabc14af70812fd5f4716b3f9c87bcd50b1b21e0c595a04fe1fc37ba5821cd6a0da1c4c26518a105496486b13ce28157ca41c5821fc398e35174a760b250939276ec44fe4b885032925920df47a9ad41546b5aba53a27e92c15150fe1fc4eb26820eb47a793f22ac992a9449eae7292549e7e2fc9386354e5e5f95e9f8be8e17f277bad63701))
(k 8 5 14 0x4448dad460a22444fef921a4349e58c56c36b624b114263eed1255f91f8293941470a756a1fc4b8fe49c235635b57c3494945494a22bcfec71ca1c64a9d7cc1c8ca4a808f920ab50e22c4717cc960e1c490a944960e9d13a92892a0b558f9dc8ca4b3fa29072b482a122650916b0583a545aa3243ceedd071446764ecde879115f90f278975645660a8f84f3b61e9d3ba7f2594895374ed132194c32524a1c2b5c1e5e494618f93c4861e1475ae5e4f88ab58ef70d62b64a8080cab156c35da43c8a9258691552b05f222b1b29444a1c9291d47e3256c30882388e72927a265da26427cbe4ac756bdc5163225e4a7c92786ac622ef))))
(br 87
(k 8 5 13 0x236ef0e18383b98ec19384ec6cd75b20a444a0a22829054e9054cc1d8e444868632249d4cc4c264890770de7f488711dd335b63871132894ec1df22a6dd2b50d273250fa97894a1b270894c9ce221327356c4dda1021f5da92a444897244cfa9715b888ed48ab492a029977b4c3e8ef928ef4452e07d92890a5f0580a66361a6928698e3250ef92c3696203472021c4ef92bdc26b2b828698e30592ca672992223bcad4461a973283ea448090d11a9c894bbe2a7d488ef4bc4413ce2496021c4c125e1a994087f057613431f6ef8ac4488a5d724053aeb)
(k 8 5 13 0xef1de4e9133acef22677c6440dde83b1cfa3dcf91f3074a8ef3dd0921213b257bc1d622c5250fa424a575c45720e725384899154957224a7f64bac8489fb864a23e92c0c4464a4963f2939bdc534c74c839bdc4b4ff0d9290331c2552d92c3592ef22a43497c4e12111779cdeeed56b4c202650d681082ce63686a1c748e6194e99a8e911d8092b1146a5c3f88fa347f11a83888ed3ed3124e16b13a8c347da12b90838288143451e0ab984ba52e1c4971f6988fb82c6c49dd22446521c97468dd254ff0d4cac4848a8c4451ce7098d82c5da4c9fc88a461a3b5112227bbec4aa4a3b657090754b495889353164b0d22a4d54976ae52ead75907084cc5d676835c0480994ed5aa641db0d2e6224949512af7838b921a89bb484a261db63928ed494e6f756a5da6bf))))))
(br 112
(br 93
(k 8 5 11 0x4e450c2cce51b5d4f497ae44cc342949fa85ca32c9facd7244488c9e1a14286cfc2cd420b34c856b951b4986cbe12ed21206d4ca85ca29d255288ea6490a9d8a394528a74251ac5125848e593ab65229c4fd2b53b141942fcae7784ab61af913225d5a3b5ea13252c9423492afd330d638c712f404874cc3460bd49484cc058ea512f12f46a9c9797e9986ab5f30f14223ea120218f3d53c554a08d53932cb14e94b058a5693d4045a87114a5f3e911959734653d1329ec6e021ac9713d4b90146a661b3f15a264c1829459e93d10d4cb06a71f72853a8ca0b2c4fd324f4b129c42857194fa9960c344f6024042950e4f5325f5a8b316699142194b35a9fc132b358859a667a6fa7c6deb03)
(br 99
(br 123
(k 7 5 13 0x3bc77a9c5f876a4a1328d779255fd9d2f9c8c581a8c2557e28d6217c2564a9b52b4c29c928aec94da7d14e09793c9fcf69634e729980a748d85154f3d8889fc05093a95152cbba724e4bf29d833d03ecbe0e2c57f5d92a560a2fc58c943e84bc9e7980a65ca44488cc4588834e94b190a317f073e89952c942660a252c98391198909444be4443987d4e4db0592a55dab3)
(k 8 5 13 0x2635b14a22532af222ad94a9b23e5c853ac44e602a57cb2c379398f89c946d35787912f415284c91f59a7428a7107f425669d86a4ab127a5048923e7d7298a92a95f22bc529624e49c832a75625157b2c17f398f84ab244252abf3facddb0713a203155289b08d27a7f6584f597058fa9d8b031114a846a962a23410f1540e3e0eeed2063b63ea55ca5c43cf21db0d0ed86ac51aaf658a71da9d23e4954e1d49b3e94a485dac9598274c581a9d46ef))
(br 89
(br 123
(k 8 5 11 0x819252b9119fa1c19d2f4ca048391f4ca744e9ca04f33a5429e9657a0e0a24a95084ca64aad06d2753281bd5a60e29b25484abb2546c4ea0646d2a995ab043d5de0ed839fd2a2bc955a89512a4255a73a282d60ef50a3212955692b83bb65225e8e84b65f059aa649a935938992544ac9e5eb504f2332f82bb636c90ad84883a842ba9ca8e5295768768fa9b0e67294b46c734255a911077a9da955883c8ed33a54938c2b5030bb56b450ca28c329351f9054d64af50aead20293ad49a3cc6d32bf)
(br 129
(k 8 5 13 0x3246993f2c453d5e763bc649474f8db0451a124256221ac14cb945c8b96981e51f4cb4c23ea71f69ac97a93f2e42e5971f19627b4f8dbd60a32c37b9484b4c8f93b538fa264a777b261a950a37a87d8d848ca59629d72a510d0e6f56984cc344c87f39bd592ad14e1de7d5888fc15321ea7d1a6829bc9088f86737bd60a9960882a94a75ca743e93f4393f47d3223f296088307f9f83fc1e3e875c929202872b45148dd3cde5163e990ad9488ea9e7f8db248db05eab5)
(k 8 5 14 0xfeb529486a645f90d0febf938c1060ac49d86cbda6f921a539150b98aa9e7e43486a5f0969bb45f86f9390d080ad5257a9bc3e612bf698bf0294f24ebd4de2b493ca57ed3242938cb24f2917e64c3716af02d7277ab4e5e04cad692d328d7f97358990bf32697090a2ce5cad38f89cc6c5aa9421a9569886a5437ab57ef916213db0c6e4a49494a9e870e61434b8dafc52a724ee4ec95abd457864a8e124f486ae636ed3fc1c09d53c35824041f50eb95083d637010995682bdda56c995687f4ad2e362b44c94e9593c3592ef)))
(br 129
(br 83
(k 8 5 11 0x5c89ab061aad08d9e946c5046b2cc194846b1462972ad17211aa362c446297220c4bab4c586b05de6317228c3dd36c58883cc7c105322a83f4e88fd141beb33d3c9fd960fa9d0faa52e44153a1ee77d4d32c501067da6bbea6f50ca3d4fa1de9d64c341f58a0df054e9291ea3d5df5352cf582810b5086c58884b9f43bea69d22b290fb445de87c35821ea5721aad13a275de1cd0d88b14c15188a81fe7ac540be44fdf211b0d87bd59695)
(br 81
(k 7 5 13 0x2767e7713f7a8f5ac8a7c6d594551a4ea549f93f4e87dc352aad08d778ef28a12234fa24288ab29513b4f111468475ea8c88d9e84aa6cfe578d8952924a89980ce53b3f5ab147a88d86846c4499caf491054f5f6455ea86a54d64348d1cafb1062652e274ea6b08d95d3ec65ca265eaf777b041ac9ca85de10e1549ec6cff3f5a877b949d2b41e4ef58c35f6b9)
(br 77
(k 8 5 13 0x3ec47ce54b9f47a9f69d22a395f72927e3d5de454778f54ecf4fb1b0fb728f51ea7d8d88cc141bcee4fdf6f54e8fb11a1bc654aa126722a3edea7d8689fbd43ca130d0ef3ea7596b121262909649093144ab24fe1f6c1314305de314ff1b1f6304fb77c34ca3e4135eec507dbd52ac9398a13041966a3edea1f596b10957db253aad083a749e305ee1ca64ca494945305cb1f1574e836a767e3fbdce21831f1b51b13a2763e4861e21e9ed4c1be0f2946cdaf518a2727d8f92987b96b61fcc121e305627310e3d43eb94c98387108ecfc9e7d9617a9b5829d0439b67f1ba491d23ee53dc50cf44f67f1b8093d0fe5714f404ff1b07a9bd8264a74182f54ec3d2ab5)
(k 7 5 11 0x9d0e6f515a2b4e21f456c252ac12e41f49d8f8e51cafb94883c7ca0bbc72a1a254a13fbed7243c649fc908877293503fbed0e21d333f8699447dde7dae41fe7e4346d77850b96121cb1f3e99219447d0e7d4ca755acb))))
(br 119
(k 8 5 12 0x11162bdc14af76291b3948dc3582af073444a2b95ee39442c363615e0b27f56c6d929b0b1928b1a58fb13b0f09d87d2c939f249c92d2c1d8878fcfe1a24e1331f9fc344cc3d3aad10fc5911404862b48a820a968301a5ae52e13b211063b542b107da764210d76a34435da9d5896c7c9022c61a404a68ad92c353276d2d5ecb129729157c9118d89e9454fd1b8cb95f615e2754e831ea242b15692a9709527ee57d87f395328d869271f29d15a15aa746c3446a4e4e846a1453d7410a8d97c9e1afb29e4353250815e5946c3415a8d88ce5f71b628ed4049c8ad2c9012854e0f2851d91918a7921a2cac64e1cc21e1a8503abb632a18dbed72a3)
(br 134
(br 125
(k 8 5 13 0x18d2a39a9c182952c5371b075658b12fc4a9720a62d8ad5cb2d0e7f12a314953fa9e7e970a79585cd6e5e1cac158935046b04c0b26b72f8480ee97adcbe5a4bc0f3675ca16362e4629927709517227a9564d7cfe2b47925446b14b912a5687aa554ec997881202991fd7f679393d12e2358a6493c42972bf1724e8bf2e44bb05ca3044ba3493b252a2fc1c49540b05f212eb9589fc26582274b940880b143fb052aa79fa8c4ba5a2b4ad9cc9783953056e5f21409ceae2763615c1ae5f5b19223582315079491bad9de4e49c25d3a202a346a9e7eaf)
(k 7 5 13 0x1eaaf182254f556a6c4c97229c5794e45442a9d2ab108512e9946ab5f24b4469024552aa77ab2c648af10eb976864ab487972972763b6a6212f9acabd9610912abf58be5a70711510a65304ad87862a9c1dd322649f91f4cc25f2ad4b85892f56a5da62fc25656a9e5e11a4d4ad94f3d93a2b2f09753cfd825fbe44fd725fbb54713))
(br 124
(k 7 5 10 0x954a452a522353ac11321cb0994afc4fc9d519452532709d51cfd4e4045695b83a355e252a318b090a34a88d24f3d4089b27ea34ec15824fc1428d4087ac9d3f94a8d7efb12783884d15ca09ec95cb075891514b253d582d30ad8794e07752b0489a1e83ab52e1fca721ed3058c3d1aaf2b84b91343d4ec103ed2183cf54a20afb46abd02cb)
(br 114
(k 8 5 13 0xa9a0686287192e60ac115e09f1b5f8404ff1b9f892c1d1b16a0e2735794a2351b82b04578e6948718d8abc6d62bf7ba6c3d55a242770d7538384ed742be7290a3615f5b12b1fa293946e03074d97210950c05112b494c4c2d5721431b4687d2d42729b5aa35eb075fb4c878fb1197d8a122687889bb612994eab444cfba983fbee7e27b0711f83bb49fbed4ab94b9291da26450bb6a63b452ddb534e97307077b18849de4e9fbed5ecb09fd2572848bf25eb9808b38b942856483679cc6c4291b25c46b149e5557e21c97213291599cc6c588874b89742ae4ff3f7d897c8457a5f390fa40a373d4043ed3a8db1444d6a3ee8a1e636bf17e2bc5f95e2fad88da56fb236ed3fae60e2bc8ca269d46c948af4084a9fd2e4d47f2bce6c116a23281a282735d2cc4e524e4858dafdeea3)
(k 7 5 12 0x2fc6297e730b584ca5f69b17e2e62a252bf7b89cafc60939284ab9cd7f0507394c25f6a32260b58da6ccb0734bd0f4d89d2c5960aba1e431fd6ad35fc1dea094afdda4c4a0afe36a31134e913212c14b8f521eb54d8b50ed39ac57ed37b88298a1fc758da6c2c67e3aa5c4e91b7695a4158213d9fca42fc6c29e869d629055ca8c7b839c6d6213d9cc6c569dac951afdf721)))))))))
(br 100
(br 119
(br 83
(k 8 5 12 0x314225116e98451d11225ba62c0c43486ab42661a4368e739384ac9c86b75258d8dd12b0d10e19454cce3ea652a0b186cd443963250fa4347d88a55ba46c5892b0d7ab048d84a99dba7a893895a7c6c255331186a1e0b27907f32ac49592ab6069b24a3dc21e8125f0d2ab05ea08781c6c46d037a881bd4fa236f54448da4f0d0f27b8f723c0cca996e880c6c44b1c97a0711528ed0cb0d23646dba22432b7607110993291f2630f4490d6e8670ce3d40c80a1a737ab052ab3)
(br 89
(k 8 5 12 0x10b1b2b426d8288b74a68e6a2a52f50f952860a23036e88cc6c4b6370f7a844652ad0ea7aa44949f249c9188a561b4f1016389b2b495869011962b495a5c361e2550d406362848da52205427d0f250b744386119c63c7d36ad0ad9491f63a944a5ea9581c94929312b5ee20646cbe92b1e020cf0f15b2911d818bac044c61f4fad81267b017bc6dea25e910ce87b042229b3e9130678d98f2f3a92717598d2c4c50f92d74cadd15d8885790889c44a5abb2157ab43982bc9d03338329b446cea4866224a9b3e95c406b31f63a561a991297b895142f70917aa4a9913d7ba523dd8ead87895097a55a687d742c5212555a236c7242af4cd2e1aed)
(br 87
(k 7 5 12 0x11b2b446e2280b1475b7480bd446dea46c6b809212c6234f2028884d9398dc45bafb11b809396e898a9f1b27b017aa647a8a526636264c5408f94053a1970f23e971022949d80d2cf243d623ee27250f2898d35692965bb426c5887d90b2dda2449713a56962cb13a568ad3a91b58a6e4a46cada361627d2369ba6c9df625a4b4f290b2d330d)
(k 8 5 12 0x21a76ac42530320663c447685323f2d92c35a640c1db2186a7596ad07d1fe4a3d41f64b0312a0ff4d9383e92b0392c3437423703929f5ea274953ec909ea9289569903494ce7d86b0407f7da542727f75ca5ba24b030913ea561b11588cb2b6f544493853cff1b49622fb0992431d16325888957ac0c4b8f24947dc9d1bac92596840cfaa2c943f92afb6091b40c8d93da2a4a4c9e48d9329588869bb4fb12949da70f0ce1f6753fc6c1fdf60cb1f92c0d623ec585da1feaa650fe105da4ca549f9321e5da119329fdf67590c355a9b))))
(br 99
(br 118
(k 7 5 12 0xaf10557bdc4892a4c5322644bce69556897a3e2441b522996ecd428d23198287ba64a711f424910dd84d0d327109556a6e1e4644293610b434cd24244ff2514f3f8f71fc7ba7329a1a560eb3092abd3223e955693104acbd66a308fc252a51ab5eed322a243156e853a8e7e2322328549e0e4548aab442d2482a62959ca4aa35f8f715a56c2b686a79388cbdc938818aa9d1aa30316e90d53a6d5efb)
(k 8 5 13 0x9129c8891148892c2451a9d5b0304a9cca885668f553a88dd0e2212a758a8877c90311481a2a39a56bead3f87f0ff0720222a4566a7c9455b2122362a1948dafa9d46115568a760a247f2c65348a9154e9b90851a9e9b1fc60a9e0b2757bec16699809192654e21c56da69911aa756859cd469a74538af4247d146a74ec64538a710151909369c66a0679e9073aacd0969a560a234232c18f8be414166ba20b5d20b3538bed5e1c57ea314a24428e86958494e0eb0125e8fa020c35d40686714cacdbaf7))
(br 134
(br 118
(k 7 5 12 0x27f0911b8abec09558ab5670f058ad6622bcb38d84fd2f5a97ea313f53abc9f95e777dc645791b18c774d93116a4c858a9e7e4853f2fd2a4fcadabcef2f05aa55331325e15d2f3397f0751815b2f89a5c1669a3b87dd6c4169a227214ca04faaf65c9c9788aacc4891f3eabd9625d2f56858acc3b8b14aa6e1ed3)
(br 122
(br 83
(k 7 5 10 0xa316262ceca399638843d2562196812fcfd1f14614d60c9c2d502525621f2a360cfcfe4fd1b18208d40a8e7f279788da5649c60c567e8157bec2b87d2064164e9512f93a65662044ba548d25e1e52f1d83ca04952ba1226459946632708d5892a12e959ecd5970f)
(k 8 5 13 0x3ba121fc97c1c1fe4f0f5a89541c3f9cda6970fe6090f1fd962364a9cc7f7d8fb12e770764a4fe43d821fdf61e5329556865a5f6713d6995ba486565c3c3f9a632c939f72f47c920ec329fd1f9d8adb2c40cff27067a6a0a57ce2d387a556a9b098ad43f83b87d253634c8194b0f23063e4b6985f98c5895a7593c24828fa17c7f698339273fc3d82b54a81ce1e0958f99c4f81a6c8192f87c9d32b30adad53656d326989b25c4bad43ca65964b4978ff272cc409494883acbe121c56ad38383e8469f506810609f281a4a6c56cfa56cee997dabc93a3656c98c6c989632d5a859ab72d0955f82feca953fcc6120e28d0711dab4b3ab2951064eeb6acad48d9666088fb04ce998184f64f070608ee922bc93cbeb6771295782e9357e0af41a356a812621d4ac9fd5a26c4fd57939fd8220e7f5fa55f6a3))
(k 6 5 9 0x4bd470941c08d2c536614d5970f0953f8576cf27167939fc49c7f4dac54608931c9c93cbd4e49c2b98a8a851a6d5b939dd5efb)))
(br 89
(br 118
(k 7 5 9 0x2bc5f85557c4c3f87134c5794f2f4cc3c2be0a9c9092134d2a28cc160e1c4d34cbdc4fd7e4be6a4fd5e2148acbc979cda607382a72a314b89ab5ef4522a47ccb848aecacaf838a594b89ab4ae83fd4657077b840a44928f739ab492873a4c1e1f2907f9f829c4acd503397a9192332f12b0f7ba0f1b)
(br 123
(k 8 5 12 0x13d1f440546405321471982ad42730f608954260e14307289351464ad3460a9c8cad60a17e850ce5a9b42be4e7d4cbd439887c24fe97b744644f54e3ea560a0a153c14609f5ea4bdba4bc2e8c13ebd47a8952331d84ab412f82a5450b054e3052f8486520a714bd32dd39d14888a72d43ea929685ab4d274d67a958290329295c1c4c92b2c52aad7a84ad330512184ab42bc998294b49e12c16eca4405ba14931cd49aa1e6ed053220aa50a1a4f3d80a32dd232264a510250cbc4c8c14ac3e6af5538a5202991323d5029ac9c1330112a5f939051324d4bf2738cbc9ac3d6b1b)
(k 8 5 13 0x17ea343c8495e93865a4a7f81d144ca9a2d64e4e44ecff2794927136af26249493d3d6a7f8d8cb1967d0f220a7f65b742b4fe73056ced462b5a6939670feb129e20a4c95e4e9ac74ad9fc6c49d4e2056a1fcda163271198fa6cfa56ca60616b5f24a4ac7c2441ba6d5e139928955ad7cfec107d578a7399a6990e60495250e613f93142456cada6495bc8a9a564b3969830a127f0734bdba52e7aa79ac6e1ef5)))
(br 129
(k 8 5 13 0x4a43fa54eb0958f91f56a745889d5684aab5ead3162408409fc496a6ad7c8ad1828108fab6122556a5858247d05204828f956a564a9d060a75155891913b0511f9291f87a556b297582b63e7712512783ac4ad948b52c4ad8da542352e374fe817aa6c315250555aa048da5246c468b19aa04d6f513a46c7aa368d2752a3dc84a755a5f9f89d08d37502a1202415014a9010994ee02817aad425271092d7ce68d8f594bec7aad52aad3f8eb0955a95af511a6e88d08d7a9ba61589014956a8123a928eb569321d507080b164aeb5aa763ea314512556a75f210ea9a8c3e6731f7b8949b42b6528d92929f1b2373b93a5446c49d2a46b2cfe276a310525d97275a90f608414fecb62a05eaa7)
(br 124
(k 8 5 12 0xa721e21ea73fac47dafc87abc5794ec5136658bf51b742fc84abcfa2bca7628bf6e94451869996af3e8a30fea72152a142af0a14855ecb6287d9fcbf29c84a8dbb050fb5194e26c46a843dd8a3b512424fb46a8d7e0e269a3438bdd5e1363eac47d91a374fb5fa8c1fdf6a74a8c537430509212eb7a8cb6e98c4fc90bb546495d63b437546bf19662abe273b12a2bcfa2fccb6ec15034515a41d8a315021364d546dd494ea1d61bab14aa6ca30daa74389b1a67dabc6e8b19294ea31f628e4a3eca780b060a4d42bd277db7441c4c56287b2856c4e6aed1622bd02848815381fca39395efb838951f73d60c14409134155d425d725b086ebec2bdf63ae4b0916227a891dd5f130a782b068a9d)
(br 144
(k 8 5 12 0x7f0c6a705693c7f4dc6c8aa524be36a30cb4da020a35f896afd5d80c1532236a317c628b14d9ac416722574f09d82cfc8889d94d7d461830545482cfc5895a4f4d9fdf612952cfedd0812627f6e896b1542bf2c451d4651d36ad84bac2b61212e37653093ed7e5391115a83c244a4c6fb02153b057d92b2b6124e49cca4bf3f056bee8a8d9091f695d151b2fcbc828ad4a6122b5f6bf51bdc848a39fa2632c7dc1428d7e9926a3ee0a9da987db2c899f644e12ad9489b3ee36ed)
(k 8 5 12 0x43c84a6a27f1365bb42b62a768ad20add1bb15a2bec2929cd0e0a13582afe521dabf89bdc25f39828929fe124542b4ea4bcdd4cc24978dd9ac148a83f8c6dd8489f9fd3582a068a0ff054e9154946ea649ca228acec84bb417f438485fb74afcd60ac108fc44beb5949090c182ac41fc6ea06121fc7582d142b6120cb589fe0a9d10f8291f43d6a27482a12dd222b13f9151bb0921282a6484bb482ac57f294d8b507f84ab45f90988ca45a996810ad4a61282a752eeb))))))))
(br 118
(br 76
(br 99
(k 8 5 14 0x12504eb755a1ce1343037ac66aa70b1496b613657287098fb4c4155e10936afc4beba87b74185091ba2fe4b0538cd41861e43d5e5fa6d661050c26d3291143c36c7c9e4950f4eacc43c84d25d211f3bacc42afe4a17eb34aac48e89523f5d84a222231f12a92a6b0f1fd36ad69bdc578972c4af12e5895e2bcff276580da715fd0d670713693912588b35685884dc855ad37b8af0d38889ec6deeb3878b111f4b96257b2c539bab386bbc938871de3be23214b893b74889278dbbd361fc445ee21aa3538ff3f13f2372728853c9cfa1474388bbd6220488c8441ec64443fa8707aba7f390fe484b1868a8b760b27578a35fbec20b27748939f44a9d2bf86a4a5285fc343c97e95293350e2f9568bf25e5fa3446d0c9797e25c8325ebfa6c9c8791142446d457e234bf9785892b0f14327cbc25f27a894525612bf569c60ebb)
(br 93
(k 8 5 13 0x12797c1c4ad1397a0e4ac8292797c1cc6e524a2127cb4e5e83acc0ce5fa54fe12b5ac24e2097c249ac152b2b22282c95d6484b3038a86561c5d3090fe26b2b50be61e3942fc5f9c47f50c241fc3fa9542f914a1c64aeb038a84e5a1a4f07a2a04938f9909662870949d7e24ea1424e522220b2524284bd67e2d57e9575921424928bf425a6b33e61e43cb3051eab0956a8693be60f290a9d0d3d7a840a43434944a93d256421d66af559a0f1b14e1094aad4ce2544bab5d62b484a557e196eb43c329b4223139fb949887146e129546858cbc978425632f5fc3c254b565bae6a2b456abc2b4fb0f1024452abf14f8885fcbd1189cfc5f92f8482bce72f2fd622b4bf758951512bac44aba48485ac26432f8798e4f0d)
(br 95
(k 7 5 10 0x971b47ba0f252b443d6a2d44868ea393a548781da6c84a1e2b53189b4cc2b320e568b528c3ad361f73f2274b5193d2a29647d5f1309b579354c54b5abdd66571463d64e4b90a20ef520f292cd2a154155472115e155463891f3dc30c4da6b35aa04519d63ec7dabca5bad0f4d87520484a54fe22675d2e6a4bc4bd46fb2f29fbae4f0d)
(k 8 5 13 0x7ac3c89a8c9489b878a12b49ea12a389b94485ea13a37502f5359058f91f297292224a89d74c162643c9d25219d0a4be963f23e1d2714e93deeb31de21afb538e52050d0854a95aa7758813bc8f89d279deb36987f0e20ee439c4a275c34939de2267d1133be1b214e8d31214e93ceead4b921424234fb56b948fac6b33bc3ec823bd3d1def59099448525729de9d105698d31f7435a8ef928eb0f21b4d33bc9f4b1de972124867a77c9d423e4ef7aa044b88d778dd25c58a364e2973f12f3575c355ecb))))
(br 82
(br 99
(k 8 5 10 0x26c8925c569bb212632712e25d5b150b3778b347dba2ed5a1275d89b69c460b0f0af828ef286ad0af8cc156613f9c8ef2628988acc9d8758ea4a5343be2290a6e1ead69bdc254fe2e5193dca71fe7e08951a3451c64243194154e56d4727578974941e50e28e4f1b23625ca6a54b115f2134c54518a3146858d8ad4849b0ad51a15ef1177bec47d9617c97abd4612a7f59859a542e51b0f232234b31fcbd7707)
(k 8 5 13 0x121444408e93d61e223217bacc699075788cbec93c1e9a29cd325c143194f5caaf828ef0d39fc4c3bd1357bec2be4f0713d5796705a28972d448acc569a62b5ca44d662233d2232177abe521a63eabc69acc57bbd3acb27e1a6e93960a3e5d61cb2783858dca0fa32e7ae5759212ce1f05a98b33e424a951214aa8e7e7a92744df2eb24e599d27cc3c438b31f30f2bc1e523d42544ab4deb2141e36bb21e28e8606383aeca1810697b1a0632a3728195773f14943c3c3967f190bb878a5a3621e1e8923621e1ea1a186146e33075988a92e2b64e454618da8ddeb9))
(br 99
(br 74
(k 6 5 9 0x25c59a4ebf1eed3046c3576698831f5de20dee2fdf6871f612f4f838fb0e67d4251a3a4cb9a90d41ccb196fb9391f3dda705)
(br 130
(k 7 5 9 0x2443494634c59c1dd28521228c91869077490732c48996fb5ca3448596a2a32242a2c35253883facc59c3dd241c972726585f51c9d729d0e232dd22bc4fcbf59bdc57853cfcaf51bee3217651c1c5794628d4efb9389d1259fbdda67d)
(k 8 5 13 0x8ab2c8f8a75787dd1dde20f1f1eeef42a8c3e87795ad359a44568ef74915a3a5c7d8fa146791eed3489071de1ca3d24a795fab434a152e3dcfb21a7d0d37b8b315ad38785ccfc3eabdf69110a4bd276993f232ef24e3eabdf615ab387a742160e6988c91992d1df69728d34598658b90e569a45670d779ee21442c846593515e4f51c54779970d7d91f11f38a343951a23ea31be9a59a446594f47d4647d669d25e0e34c2cc7d69a44518ad69a747da8e9716877bec8f8a746a8c5c907176ada68d359a44488a37b88ca8c7f3bcbf7dd1cc73b11a4d52e599a623ea37b82e6320fb197b8ff3f2fdf603cd6c868f850d0a2169b117ba8c7da5dde87)))
(br 119
(k 5 5 8 0x4ba8c8d8979394940bec12a8a895455274dc35a63d486a6ca122a9da3486a755ecb)
(br 89
(k 7 5 11 0x4e9fca88dd2fd0e4bc5ccfc1d2a19f9fe0abb097a12a115a912768a424a2915b1aaf2f25f3f86b4c3f87f8d8f94bc4aafd77071423f84aa6e1a34c1f61a20e36951a6505254847acd636a15d89d09d6e84ad0c394a25da8707509fd730f2224154241d0526e8af7)
(br 74
(k 7 5 11 0x424b911f10ef9758939fc0ff3f75c354ecb1f683ae220c7dc1e0a21288bad723ec9f841d1e4eeb34e1abf2121d3098790950d2121e838290521e9a90f83905a99fc1fe0ee55c87f1a67d10e4852788afc07f82cfc5697f2788bac9d8d374c3c0655fcc61207f2b98e4f078693d4d469c343ea4e72c1e36bb)
(k 8 5 12 0x25c34d7e9b1222fd2e2fd374708d0faa71d69b65851c55723ac194fb075d8a8ae2651f69b5f98c1f475a9c75a6d9615e4ba357249483125888e969a6d7e113889f43fa8c41a5d77051058997e41c93c159624f2f44c2bc20e4f0f31a4483907a686382a5c2b61e20f054ba35763a488c145693a4dc3da6770bb5f887a4ebb1a6cb8683eabc9faec2ee0ebf274759114d90715a5195d7624469c55970d9d850afc9d1064d9095d99632d0a11aad2fc0fe8d47dd6cb9a8bf32da70d43be4889422845084bc24d356d147584be3f1369892c45370d5f90d0711cc9ead1251d75386a5c8992b2b49295b1320a4251a50d0539c1e8a8da857612ebb0849c4c624f075dab41fcfb56a8d72e5)))))))
(br 124
(br 88
(br 99
(k 6 5 7 0x1074c46d10772a7428c83a95a621dde7d0fa92c34132bf599092fc84aecfb728cb0b0d662a93beddead)
(br 134
(k 8 5 11 0x7f2132f09e9f4578aea6e5f2d93bec4e9ea13b272ccd333893bec4eb4c51a228d3ebbc8f8955388d578851274da5622eb0fe1f4998793f20f2710793a55f621eb324ad36e8f511a9923e43a5421d2b1175afc4c87f4d8854d4dd5384552a7f22a2050a8d22a1853288a6dd642477a129b698ef077ae89b52e5add09b34e0a1c477a5a2a8d57b2c0af493ae1225496b2c2ccaf0708d65a220caad3688d0fecb29e1c64f114abad32bb)
(br 78
(k 5 5 8 0x2b41bd36598774b905585a677c942c31f8187f40c50e0b617d83fbed4643d66f5)
(br 148
(k 8 5 13 0x272a149450a4a0fe23502cb087538bb11a7f65a55d7050b3a49492fdf64f64ae509690959c9e0e04b974999682aa542bce63b877419634ac251b075d90726b030bb759f72d14f2edd6838fb3be2a2ec7f81a3596f52aa659094c5ca0debb12ebf2125fbdc8abbe4a23496946fb0febf32c8783fc9ce54caecae1f6e512a48afc12a8d83a1e43cdebb39ab45984960e98a65a643c83931879fc2955d1de1eaf65976dd)
(k 8 5 12 0x20aeb27b1349453bd45992f4a9ba0c69908d4ca55d60954684aa35eb0912a07f4a8f42787f4aa35ca9983aec142630eb7a9f42ee0e82a56121bad33dc2ecc607f72c1c6ebdd675f92afc65850dd646bd61229c52c743d5427d206dd92875b2c7ba06a19df259d9070cb50846badeb091d626a7f818f560a9e0a4942fdf62bcbb2fe4ae50fb10a3f994329e5823ad0365bd4819765fb740671fd96eb9e8bb27a1fe86cb5088eb049a87f0fe9b7588d4d55ecb7a90717681b2dba26b0392c16a681)))))
(br 99
(k 8 5 12 0x809f44b94180a64404fa25c8909b3cab533070fa4d88d57857b2c65c1d5afb11a23536415664c40c27f4d9672569bdc4752e166ad8784bcb4235122cd5b1d14e93b162234cb313d26da634d2f212523165e34e4a484977da8c568d3608c125c8d47e5e07d60b4e4a7da1e2aef091928938eeaf7d84da642be72fb80882d3c46c7c7d8a72663f390ad20a6fa78ad0ee5698cc58fc96062bc4d8814c51aa709b90ab4123435989b50c4db4e5e1a6b365a661e4944c96b3fd3c8f88d2622ecad469367953c3c4849d8fe908a787d7428d3298c9d66ef0969fcef5693957bee22484a30c5659a6af2ee0edd)
(br 78
(k 6 5 9 0x519a49910375a0e81026cee650fb1d809030fefb21c41502a70faa304d9dccb617a8fb036a9e4eeb0fb34c0412ea740c4c5e60a94c0d8ac1)
(br 148
(k 8 5 12 0x25c43dba48acc778a16987d2851a284235d683bd502af08d8f8a73f84caccde28481bd487b744d5d725a9850a3487a0e92b750210f56ce43ad5ea78eb87b2d071a6a18a1cfdd7252baec41dba41d435687d20f5d4c90740e621b4d320e569e43f883aecd3a195d421e4bb0bb272af7588fa5c95abe2627e8fa5e06cb15f0740b143e9155687dab4ae11b053dc8abbc7795d422735508775b147d98a698fb0bb3f98b05a195c47e263ec53a1e0a2ba867a04695d9ea8414f3f49df6c575c146294315d5b15b09151de14ead89d0c3ad8a81a4843936c51f48fa060ded32d29a90eeb82cf489915779152bab64ac1)
(k 8 5 13 0x2eccb23a7ab046e8fb2509b60bec60883bd525314fa2bc698d387b0460976e50cac59e8af30450a02bb12e508fac515e3d58229c3aeba9762862a02eb5dd7e3a40cb36ea641a7471a7215781f533211fca392b3ee423eca79f60eaf628c523b2109b316f206b43d034d9944d9ea3af560859c74316275d12b909baa709f98b6375c9577051ca34e0a44c4cc749ac1542929660fb82a5c525f68d22a929f5824f430482a228d9ea4aeb5d8ef0fefb494699157591177cec3e8486271d75a658a206b324a4962683aedbb45)))))
(br 99
(k 7 5 11 0xaf172a31a68d8fb8391105fa55660a381903849c53b3510e20e519f53a212b34ab4e4a1470910384a7407f59a764a0e28d5399428d1a2925f67efb17f1b41cbe1a68709e578af51a764a7d8cbdc4f509939273f833a749711aa711a4e9fe9e25c4bd15091724a94e7f8f82ed4f4c94e53e7b27166d387859872c9d7628cb3a7a660ee9)
(br 89
(k 8 5 12 0x254bb23e5d9bd0909d3f87fa783394b0312d255a6475370f3791d10f96a543786f8185c9be1e9d8489d13ad32fc2f86f328da43484cb52abb4c86086eae4ff03182528a520c3d4ee913609b53e5290a664e425250ff1b04dc34cec1127274fecb818214fec11762ee6b1b09b4c87f12ac153c344c9278487f65a761ef523227443e568fb75322543fb754e102dd46c42686264ce9d92842c941ce4a12a73429f41946d6e92226b258da657ef7)
(br 114
(k 8 5 12 0x1b4654db744368a951d246d4244d1b3ac6992b41d1b454aaec46d7620f454a9071544da074510346c7f5da867a2275146c38c44a494d51623038689b2544d90d4a9cc254eb4da745527a0bb36cf6364ea942849517e979695b1361763ad37514a8b61a0e29b4ed15d2b5236236bb5083ba8d7211a9b07f0be7751ae4bb0a28b9a6d0dd6bf74c248d89b13f55ea291868911fc3fa8c75922af6e92913f4dc6c8dd24a112a46c4aa6d230d5f9072aa9592ba1a8d72fb)
(br 74
(br 93
(k 7 5 10 0x4ae0e4b4ca990739584ae0e591a67d86ad443e5b092562575d9488d11a484586d7115fd161a093c3622bf5a8e92fc2e65a46cae12eb1ba27a999a91b19c7f1478690d9493f90ad5099389fc6c7321a4c87350e92b54251af5)
(k 8 5 13 0x1033dc60c2475887c7c939dc4a53a1cc13d3b3f3ec0dd23dc4ea1210e4ec95ee265097ac0c869ea21b453d56a28b2b3d612eb2867b9d625e5e4ac7acb4de2bf2b3fbed822972909d3ec344e89d3e88693b25424cf0307f8789a93590c3e06f50dea390d253093fbad969b1293792d7d92b53c9d93b959fc376528692127a4861b03bec3dd612d4adeb0f07fa987f26a4a4ff4f18286c3e56eb0ce3f874d447aa4e49e52578787f8fc0d96a71ea23749484526428dbddf61cc970c1a7c9c7a9093695d555497bbec24329888dd6092f2b0d3428853d494ad494a42fb608244974d82f93d1c9faa21d5327f88c35d6bf))
(br 129
(k 8 5 11 0x3749d13b090cba6a9c374caf714e65bd40e347609961765ca3465a761225d6a19cc128e235967f06753e6a6088d2bc3d4eeb11f5d94e32cbb379f47b8f5608699372508d1767d40c2469869a6e4ab57487d17665ad45d996f58788f88d19d36c132c69a12235eabb2784eba4cb16abb1d27d379dc6584ec94929293391f53b05ee20c1c40af4737b753616b0d10d879bd4ec128e26c42a84fe1fd3a1fc4d89a9bd4f0f86b2dd6164849c45121e38859929f43884e99e4a13b258481bd2552a6d4ec101f67b818693a0fb0d53b2c34cfa4c91b0fa4c942575aaedd26d)
(k 7 5 10 0xa321f2509b87a9c08d53c3d96f5093abd965f8659f5bafb1461ba9b5f8c117e9ac6c4b97f272365c91320d833f7d81f55ea325d6a10a8d12b8790f3f95e43caf4db2c19536c153bac136b5699761a6972ec28c51a756b27898cb23e9b2ee1e2ec4d9770f7a92728c5fa5c60b75f677)))))))))))
(br 67
(br 93
(br 118
(br 131
(k 7 5 11 0x9910974a0487ca45a89758ae48c90958af46e8f50bf469bab139859873ab9fcabafca8854a54e20954694b5156c3e52f907f2fef611aa0ab4e62a47f25ab15c9678db942789dba57e8790910a2e4b38d838ad48584ac6321464f2ccb3906063b3ccc8384afc9292a2a45ccece223446c150b0f04ac6c9e59c5dd115891a8311aa588d41c257e2a456c32ad63a48cf4245528d87a66a30d)
(br 135
(k 7 5 12 0x2c4fb0586890aa44755290a9425642b17ac6c2d52a638d32a61a21a9b18e86a5486bd4e24f49b10d4dc257a3d52152ba474a4a4f52149449552071a5aa66a5854f26a6989b34d664b469ad5533d90bd63612a82ba58e2af511632514e4f48d384fa485531b1095866a2fca970cbe1a992364a62611a999c29ac6c7089f2f8682355290890aa5c20a28d9ac6dea4a4212b19ac35f2ad)
(br 125
(br 159
(k 8 5 11 0xdd254c7091588e15491953c3458a8a0a9528795897c871b139226979417097d4a31c18ce23d49ad8cfe9558b2c1f55218f1920c548a931cbe7d5282fa0ce520a8cb1c389c223454bd5063d54f454653ec35622c47292f31d4a29563191056399572a31ca708bf548bf3888dad48999488a52bf4a8b128a48a3432838d468b352365a97ea911a2a562e1868385970d7aa64529f22f452a8b2163972244909297cd0cbd26a17b61a18bd3eac62a1cab98988d1f22197a58d447c846d16a20ca99488f558cd4728b12a4a21948da348ee111a2f6a22f4f99abae1a574852a4389525f8a99e91c2a572638b931cae2e667412272f17a32d6363ac632ad)
(k 8 5 12 0x121233331f25c9311330563898b1c63b2e6f5713215ae515ac74699c14715252a2b94444a52c642455cb373191914588c8515639fc4ce1a31c25dcae15693321a4165ac74c8c7a1afc2b4838d89ab2c278b9218994185c8dd54a8c56890b75464f3fc6ece454a18a8944a58cb2c658cb58828d5d7e8a9513e65a2645055b45296431114a2553210a46c342155252c64df1b63d3c446421ca7cbad0509b7cc468a152464c6e55c899384709e456a32e51ca1c3671c2791c2e527cce1a29e12473369dc4d9325492a32c728eae186856933319a93c4349e1cb19a7d9e372f))
(k 8 5 14 0x77222bf0992789712eb3b1cbc11b0d56825d66444e932d2b371cab925f0d5882c66f435e9433a474a042c5d23865f0d4ccfc9697a445ca16296accfe25a995f8e94345ea3221a991329ea329759d8c2e65b57978e50ce3b9194b81de86b1529434b57ae90348a51f5627f5c8b9728e186a8c3a66e1961a999fc14659251963955ab33f865b768a12e995f9354544693255c9f45978b114add1495892f84c367ef91462925eab65e28d25408bf20a4164a2a6333f9484bdca27f253d533050b5988bd149265ca264dd5ecbd5a2c4e565c266e04968b5731a648c95a44d460711fd02a308d3f8369fe6a95658ad5e8bf3d45f9522b4cb46d445f84aa3597354ccfe1aeb))))
(br 112
(br 125
(br 86
(k 8 5 13 0xe692c4437846e4a49612633281be3636cbce6bd0b95194139957424f528a1bd724bef62fd67a39415d653192488c98cb92326d92b94a193f92a26f925e4ccbf319253e4abafc2457e73a99090ca38846670a33ac6d4f0f91d83894e49051518ed1a25225e125398ccb3f27c34819091cb033f82e46d8dc0c5c8a0a7b038d9be9e3e43aa342883abe438a361a490634b8da650fa448652249e194da549fe7e4641ce4b0d2322e67f431ca435531b5f91c908de46c2361a5ac0c3d458c3465819be9e3e50d50ca08ef4f5f91921b211ca86c6e5f31)
(k 8 5 14 0x2a6812e48d946449733f09fca59629446d24529b45289ea94db4f8dbd45c85ccb6024f5eaa913d529057a894a3482cf58af905ca969a4143f8589c49e8d2528dcb43f8e65c91c26c5897eae20c9b278b90e64f98ad49e8b54092f505727d5183eae4504a2cbcbe204b91195cd04dea5659254f49c84d91309a68cb4bc479ecdc425052e90546d141c48d2434fa69012cf4f96862d04479ec6d32e50b12355214ec5888812c5963144287572ac45487126c894449e8d089549634f05893dca3943b9858b2f518851b441b94235eaa925e2fe1209b4693dca48502c54cc349788d4be1a1bc3ea9636bd))
(k 8 5 13 0x28c97ad44487d4be7a9908942525728a7628bd14e51b165224aa51099fa8c52865225ca1133f2958a9963846a9c5ec261a14f2105564b1fa5c249f8cba5c355af9202294c5638c5869290bd136a797c358229c26484a9d4b0a94b51b3397c355a242b50d35a9f446a5a4b4824b4fa9912253eb6ad2ae26c468de1f50a11a6d4caa6370d7ac3c869091195291b4f8d8a50ca44a1a6f11b9e9f582282b926c504de27b013ea959629e2e662b50b9a788d2a425d0ab9239f5460fa32a7a4466e14121cf6370127a11b574d8e24488dac4cb0d4c8992329e9f48c858d5e1a8d11a4456b3156831d9701262ad7c85867acb14613d52cfd9729262518308854c99c519f6ae2c4469f4a711a9965c34808b30266931d2f9856a2c41471546cfc2a5a73d166294ca1b51a991622635706d4c994deb5a7c6deb03))
(br 124
(br 94
(k 7 5 10 0x53c152eb14e4c93e26152997dcbc47e86699132132510989d0d5a2b469a8725608b150c71838eb08fa55d6c10ce42686ad39ca4928c59793f7d82075721f2f378a79bdf6ad6eb1c47c8fb044191a1d6a2a909756b16ae0fb54c1dbb0d)
(k 8 5 13 0x32c69b9462c7448626496060fefb518819cafb83b74304658a742c167a3152524a4bc063a1a689283017292f09b3cd0c4fdf64d4d310b0181b2ca36ed4c47d969291f304969a6997288d0816584167ea760cf58a0fb9691a92a8c96a0a4fe06cb24299846984ce53da61f65d0ca9996c1dea41ce5568538a756c84a922634e0e27efb5198489a0e92a05bb290569133508d9fce5f626ca911181854c0e4a6f1394460626acb14688a244455a7f9f8568df11a7bedbac704f596fb828cb1578888d47d96958684ac442fdf7570fbabcd55a28b1d28b2d1256092d2360e24aabca5329512f8492f9a91328df64f47d8a39ac949892589d5e52ad7285fc1c838a79bcaba8707468a1c5507143839cd5b29099969331f6cb9ac35ea10d96c1c2a54703135819bc4a8e2196839fd3f949310caa386bedbab1))
(br 94
(br 130
(k 8 5 11 0x26c8d89b41df6608c108144a5e4bdf683c0532e50e62c4539ce86058d16d70d061444a1c3d372500ce6ec55281360262a95120c2330ca814dcbd3223a9b4241372f92a948e820d373f1fa9d82eb04cac67e26435a265e29c4aac6062d49911b44a9c4f67f1d20e20e954b9074cac4fe424b52065aa9442a9e324a492842dae1a0cc8340cfc84a4b2f1094967e184ac9a4588ac5899e3f0310d5ac1c495099792d24ac19498e52460d6425d0b091758e885848695ac6e8629c36a645a8d285a8c3d36e9)
(k 8 5 12 0x12f13646c80cfe5e46a14af88aa34e6ad153151a9ad62629e29f258ea0437502b181b947d8a91dc132fb97a829b9285393697d4dba2d42d67aa1a16020ad15a90a668b2f15a224b0ab51b090a943d6b0139846cfc4f4fbb58b52b28d8fd461aeb020cdda1a6d0213d75a1f5331c2161e25ab5548c718e54d4e8231c39aa65f5125a2a2969161e31d4f18f259fd0e020a2c669e6f43c1ba87b1ea22054f8cd046388ca5c4ab74ce16b198dac60611972a5d2925e0fab18cc360ee9))
(k 8 5 13 0xb514628e1a32d2a46612eb04ac345fa161e374bf12a1a66d5290a7d17e4a67f3b8181366796a561246c2949a41d2a51b943b90a1852a34c9b28cfb0d5aba43048da942963ea38190f1f428cfb095987d242a1ad4748679691b094abd4aba5e1ea849fd2a172e510d7a8b97289ccd47f0ca4d4ef0d172e56ecfc72cbd460fb0d0cb3fa545c92ae517e868bf2127f4abd50afb0fa1cc304446aebfa2c352a21a41e92196be69a55ca13642883424cae51a646c3ec353625ae50fb0d83a55d20ca7d2520fb21a1846e92749366a46a55ea99)))))
(br 101
(br 124
(br 99
(k 7 5 12 0x44488bec3ea06435de27aa159b848a9158f8a3d3c69a0ae181896c549e889142858ab4dde4bc14b8acf4fb1f40c888c5136a123e28e864cd1f929f62aef6089106f0a71f60a5ca58633ea844bc443bd2e3be2afb13915e5e3963f130de47ccf0356a941f60629456a85de40ced08ea8a8d24a7d23aad868d328eed23f3f07d9f94a19c46c755b338abbd46b1)
(br 134
(k 8 5 12 0xc5234999d63862a34ceb60a9c21299a5c8490983b4d2a226a33743bd2e2670707d99bbda69564acc234fe4b842a8c3792d4fcfe41c6f20e7f32909146fb25252e3f13aba5dc2113a5a2aa326a8aa5d92ad070c545443f9e6970712d4ce5e1c309109a89c35d4567efb0f21951a19ced3ee2aef5187f27e3fa342167e3c93f22a7f4691f0f27f4083cbeddea313377a2a82a229b7580daa79fc5429c21442a8ec2ed9fbac424dda5c1c46961389253e9254d897d143ca6e2a19c9ec5419e66494fe9b4abbda6b1)
(br 64
(k 8 5 11 0xeb1d6d307d7a8d313f7ac0c9ab254e40c539039ab4c53cf4c50c2778f5328ef09e81bd5a67d1a682c754ac11ba25c7f76822542ed13269b76121463d52ee120a085529bc649fdead3838f5445de294528fea7bd4184fe4dd4add81acc29d422541fd4e97cf60a24a27e4f5d71341d0aa107f26dd64f4953bda7377684fc7f7d9dea30795389bbb612eb0fe4766b037a9071f6444fea307faf9a63e92533c0dbab1)
(br 148
(k 7 5 10 0x97166ad18a494a15987da7b0310992a5a24b1340dca9756b841de374f2d31dea3598ef122a340d5a49483d8482bac2b6c22b64aef60a949287dcf60a28c51bed1556846c0c599d67f11a1df3352a8dea41c929f6a36eac46994e3ad03518588a54f58303182ef3382856656b8481ac4fe57)
(k 8 5 11 0x2b4849caa318a55e5e27a6eac4fed312e18a284ad2c4ff3f39546fb09e92f82a95824844ba651514625d33095689b2549c9098ea2a456c2ad2ba8a89cbee0b3d0fe4552af558bac698a54b8285a63ac3cb4d361253ecccfb3d546b108f86149666c14b89e9066728ac12c24f63f3f518a2d849714fb08ae4f28a889113edc5a6a58abbc2967a0f27f295ba0d31b64a1366f7ad742554e4d492897af9bc92c7d4b3d608a14452528a9ca4b050e13e91af51a6379398f8630f25713f4d9b4fedd588e5019d4b3d6e87f92d7c5867a0fedd90cd49eb855b03)))))
(br 118
(br 99
(k 6 5 10 0x978aae425d5a991a609d1f666d306523298916668a9490b74b454a28d51ac477888bbd4a23451bbd722333f28e494494ca98c351522a7d99bbd62fb)
(br 119
(k 7 5 10 0x5c8b99c85c851589fc495624d4cf338c88ca6a5cac62a11a205467f16a4bd722362b334bbec4fd2a0fa953f87f07d9eac5a61fc33b4c454ceb50fe1fe2a5683bb4c7f5a945362e49922a454fa4cc7d3bac41f5a65aacc2b4911dd6247c329fc27cc69607da4c7e2a515184a9a52107644433d867eb522aad2e52f0d)
(k 8 5 12 0x9d12f84ab46982167eb175a9c070a767f1356a5c5a8d31365abaeba23eeb29d2a4253334c41e960c6b1759fc34c45572973ecbece236384fb2f3b83f9c4b923e3f9bab122a146667706ea8e9634d0a04f38bac38b256a0d327bad2aa70e25c95a172e17da5e7f0d09da48fb237079e88d136eb12e52c979fd461a34d1b20e9b136a1528eb1f621a8510752e36a170a8c7da6e3853a4be1a4bc4e932fb9fa5d5a25c358539f825df73551b8572e515d29ca3ab8b53863e1734b1624ca8e7e47c8fa5c97b4e0a1092669c99e3ea321a971464a52ee121a96884b8464a1ab117286d2d468d9fe0eb3)))
(br 112
(br 119
(k 8 5 11 0x6491b031198a88d7a833a361ab107f868672847aa1a4cb2606ad13213265488611ac48c0cce25472a02a13f81323ea32e580a858eb309d40666162797d9152642e5ca4cc0415ae58cbed422b5332742661ac70ad7298f4110d6390d21ac73ec551aa30f58187d22a8d8684e91588c0d4a4944961a0fb0150b94948950fa9986bd5660fb97b9481a671d23a4b50318b3380881b95f6650e5818c523ee580d043e92d0fa50b144291a19e3ea5808b3cbe1b155c9112227a89d8ec0c998fe1bc7f1dc355a97)
(k 8 5 11 0x4b5129ea1a9907f0fe1fcfaa3282975cc1c245a60fa8e9479fc6d4225c469f44a90d4bacca36089ea1a254a30394ba14fe1427f27a4753da0a5e3e7d5c8435322969d849a44644ca76134123652ca5d0612a12321fe1a8d56c0c6992e28d1b1464bcce1a21a4bab5ca0d69710d4bccc1414ab05a621b4b10d97ccd2e6f12946e9e7f5986715a475829708eacd2e2c4fe991322c4b3328a723ab34086d2c456acc3e9d4ff4f27a4354110d4cc7566434991325389929c92c92664cca71fc928d569633f81bd4589022c481819194c43fa34233579781fe7e8520e8196682b9728a31622c5eb035393f11a28f3f9785089e5340cca0a13fcfd3ae507f8689ecfe069510d99851c343fa82e59f9050469fe1b3f81ae52efb))
(br 100
(k 8 5 11 0x434589599ac0c4d5620feb181a8c4c6124b8a313732ab43f87f4dcfc2068a9489b1159aad6b23748aa6d631f81bac9483e9d5022cca5c24166d325e12166d31a69799cbc4fd46fb8686d40451a04ad0d35aacc59ac4368b30db198d9250c2b32c5034f10a475625666a4342064b191233553869acc8cd1c518a39a9a6a72f8474ca1a71d40ad48690d5190d8eacc4d566b13fcfe06f504ac6d6a46d8923a515895a2b51d88827ac28dad602274ad09e1a64f3bad41f44d4eeb56984a8711dd6ad3ae8b54cc19e3e4ce632581b061a09fbd4a1296370129a568296231b8e9290998e985eb0311d4c8d30ff4b0ce1f623034ac356647460ad427f1d5ac040da1b63b535aa743d52a5694b1eb33242999a49098b1d5ac352eef)
(k 6 5 11 0x81a8c4bda647d8e51cb0a8e7f036a549a528ff4f21226d2a26ca2c64a7d468e0c66db0c7e06e91f6297072cd4619c599fc4d54e2ccff4f81bd453863147033fa5eeb)))))
(br 81
(br 100
(br 124
(k 7 5 11 0x10911f54bb44fd5303206272f720eb38f90d106c7226ed09d2b626a79f87ac9489bb486a9c31def1f2dcec8694a8f886c7cfe20413a494caa79fb76069b1378f8c1308f51eac126ead84840c4c7ad15daeb26e45453bb44e66eeb318dd2748493aad818528f514edd9b98e4251186ac44e51a44552c513a4461a6049d2230d3f89d2230d53ab67e2bb0d09b86ac48689d4da04516a24093f86aa65efb)
(br 134
(k 7 5 10 0x4bc4da122ce370713b5984c96a7f26aa79f9822cca90a95ac0c46846d5c46b4d6b2d12fa6859cb697091368fcce0ef50376b2b111a2c4dd8daa4fe22aad1ea690a7375528d12217dea2a511565bab19f870d5d5d0849c56a8109b998750e127d9e364cc2f8e2a79faa65efb)
(k 8 5 13 0x11b3f9db071daf702667f1b13d2067eb58084f51f5acfc46cff077a84050244652eb0b380c6dee4554f23214eed8dcbc5891ba78ed202dd97c8458a2a7a8b11427aa0c58c9411a5f7aa9dda2c5ba2d48a897bd4e258bb4dd40cfdf6a911f166285531b7b8768dd1daf754cfdf6c7084a6dea265d61bab10b16eaa5f6152dd1f62cc52aa4528b398b8636f5a78306022d6321fe4aeb0929a53a468eb20a9a8a93fb75624cca956bec948b526aa709aa3a69538a7384215bb613faa6362d53329d3516ae116a1c31b8e8b36e9fd02f59f894856ca4814dbd4a89291ba7aa05822b44dd833527ea992bae3f03)))
(br 112
(br 125
(k 7 5 10 0x4693f9c89fc344950d9f91d5af911b4fc9e0e6973f88d1fc2825746cfc8e17c99a7e4f5ab944b94e29c29e22f746ce62d4774ebbc3b552164fe25c88935576332f232b17788db941d4b22fac40f33f4c5ca16af754cbeae0c596a86ef2c416b39225de2b5532f5389fbb414b1976bbc81831c860e4d45095a858cb9682b9)
(k 8 5 12 0x2d44f4a12b5f32529c495f2ef053b067e1ea7d29c2e6663054f3977c0c0fac15982d5ead303eb05667f8387a87146a8e53b060610150acc7a95a5a8184fa972d42661a4362a8d81b05de9b1ca59952284b50e2284b55ccfe060b5a4c04468b5549d45ca7218ae531e02a10a9152b35c97dee2747b87bac4fac110d3e95240d15099245ca8ac358222b0d2b58a8d03ec05ca23ae53b57262a844760227f1d3060613f8eae429652aa65a4fe3a25ae562c06824fc349820fb3d8e98a7f8aad5df1b))
(br 118
(k 8 5 12 0xe520a86cfc54bdc3ac4ec150d9f89eb965f1304ec35360a94dc3636ef1ee3dc83d24fa1f65f1fe1a102fb25e4b5f7357282761b1b22a2725122b135682b47944e7f153e82862a7d40bedde07d2fbec83a36b309cc1cfb549073ec8fab43dcfb20683398cb944449d7dbbd4ab911997a3e14a9b12d52b1624a9b8abe42155208c9f5a64c42fccd1b1b58c35de0fa0318c9f64a464891193ea0c4cb749292541ccc8cbdd525043e8e2b15ccfc428ad12e654649d528289944cca6c2ab4c2ae4548659ca1a7d13d0a554a2b338da234f12550cca29488995733158bbdf6c7)
(k 8 5 12 0x3ac38b9424b034d8f539453a3f030d32d54e97bac9e3ac5ab94474a76eaccfec12062cd032071b74903728a1b74374fee57dae422b1f40dd223e5f7b823446c65ee5f7db1c4e8235de9d868977a93b42484a355a3bc89856bde3f3b24a24a8a90d456caad77bed8e1531f153032264545491af78fcec7b869c5434e2b251ba3758b92c45de9b1524cc88b749d77bec09d32a6441da67d7a889b1d5a0ff3b08e9863e9b137051152748ab1cfad392b04274c73767616c9b0b68a91d3aaa5a61943bc144ea5e9aa028ad044ec95d63bc3acf2ad7db154af9))))
(br 89
(br 141
(br 118
(k 7 5 11 0x4158a144298ea19a75b0992156217a69cfc4c90ab1a7a9ca08ada149ad2e1b092424853250ca18a79fce592f50f51ea284a58ca160a2f543162a19515e8a172c94f587bdc5e8732a27f269518783fc641fd42b972c1c348bd928a52d4c98e83aaa4b588890a649fa3ac97a854a54bd192ad1220c3330d73f5ea1432457638c7a5a661aef)
(br 112
(k 7 5 10 0x17abf24a2247d728d35e820f39454fa7f5a93f26631a06f50fe1fd6aef0b53ebdd2ac1060cfe0614964c05ee39452b24808e6b577877a06c915240ca910799a6d926708ea5ec9779cc134615f93f81b4dea9916a0fe39afc9116a2469f037a90d0ff03778b50b588bbdeead)
(br 100
(br 119
(k 8 5 12 0x3045891d1cc42a3b39308a909e9cb049a8612c522859e89910a692c42c50b1d81bd45394234ca74a92d5a9255e8928f796d2c92836bd65a26e3aa91522aaa9152a59691d4957a6107b95e96136b525af554cf5321371d0bd3485d8ecf50b011122f5251533fad5034d815e034b0b51f6973d4a83eb055a2d5210dd53a5f4b2024887353aa5330d1376ea1a40d7a4743752ac12b68237495538295a66b18ef70dd0faa9528a74352a574c84d95aa91014d9014295b1d0a754c356b11)
(k 7 5 12 0x4d460d3c4d89ac750a37469c753210ab15f91d10b19a79846989ea155750d7f0712a56a02061b09a625583251a6b59e84ca448eb4c5a8794c9cc265530dad82650a9113d14a99488b398ce7350994a896a6cd24963ad3998d315269a654f0f0b52f42b54253d543595aa58c8a0cf45aa648ec45522034116aa08b538d0c376022044750a637aaa4265337acd61ef7))
(k 8 5 12 0x2649e86b2fda617ed3398a79ca0e2943f8cf3f0996eafe06e90998184a9fd0a2327320e7f60bd47a94e1723766b2587bdc4fd198183f8838c8dd46563037489b23b411419ca640fb3933ad41069927286ad4ce6b0b16e8205ba40d4b1da09414756a7f10a2c496c74fe4741d914e6a777877cf4b57b8a510a53884ac4ff5116b0717253c4cafd6303085848675a8b55295b10f80b4d32e5232466a21622c66b2587bde0abd))))
(br 77
(br 99
(k 7 5 11 0x37443d4243da68290f20af76ea648a8f2ad0f2375ef4321e1824c52b0d0a98084a9f44f4faad12a9986cbddec921a0a593e5ef7528a13bdca3dc435de7ba5582e11d28a84b91190d8cd397864ab469a65f23bc41532a51094cb75ee49448532d32133313592bdc848ad4263e7bd0e1eed)
(br 134
(k 8 5 12 0x3062a2c4e91622c64a64b06661339f8ad96af456d1fa58c907d2b4f2f999b065e971115e858c95920f53e96ac904bcb412e657cccd82bd97b4c3a5da0f53b52f5f1f274b4cad8d3a4897325f232434d52b176cce5f0f12e64839562a8b05c303133768e10eabd0b53ab255a3848190f40c9ec908525ddabd3e83b5528199c852685eba482be487833c3d92ed3883a476d447cb8666971f217b5f768c91db5199c3c70884ca5930321219f061d2b1212f93f87cb847cb245fd5e66d34a8698bd17b4f1615ea5e66f91922fcca1533387bb64b07)
(k 8 5 14 0x45470925058da52ead4144cd2e0b31d1a6f942c457a4945ebe42c57a0851f52ebd77899a5cad7c8b107d9296abd72c4484909b1c1582f72222c458b85cb031f23b4f91f3331ba7794d57878e124a84884ac52e44532445d2bd10956892b760a46419d33050fa42686f95e8ad0f992c25c2c17b8c91d272af6061daf73843d6421da7f1c24b57a76a5df281a543dc4bccdf23d41fd3bafbe607258382fe0ed31da9f8dd12552d6ae160bdc384c97ac0caf291ba3b43ebd4dd0f7769c55211d87b24474dd87be487bb50a2f4ed0f75e842592f53b60e851036e93920f035eba4368ef3dc74d0d7a1de7baf4c96eb04fe1f474982f50b183992ed11d889de7687d2123ea543ea5eef608ed0ca53212425db3320b0374af52e81)))
(br 53
(br 105
(k 8 5 12 0x7794f819fc7491d0a2cde7b1177bdc2fc515539e937272814cbbe223dc2c67a2c592ef608ef1de3261f0d17ab91ee768e928a998e91112b0d7c8fefe670c17c8dd132bd5f8f9253391da648f91f2ed4c9ce1f571de42464c3dea454929399e8dd49612f79b892bdce109ec3dd3055c93d0bd9692d4bbbc3b67a64c3e1b2f0ed4145fd5e523d47ac165e4052f3d44bdee2a6f525aa7c35dec909514c84cbdeee12ae979ea404f54c8f521b2f4abe582149828fef71921f2854c92f4a8bf80bd43d50a3d452be4fe09ae139d143d52e192f509af94ac360f4b)
(br 75
(k 8 5 12 0x9ccbd7af740c3fcec2b5627084a8fa3dd0341d5ae1608222ef4c94c223037799d075eca417ec9548c91eebd77887bd487bb6ae1db1197883ab483c4c5e887a127bc9484d5d5a3dcef55d8329a59cc48507549031ca4cddb0725e838ad7cd2d6270877ccc77d2c9292b050ef4bd07a5b85822b484c1c4aa4476a4221ef560c55921fc84c1c81ba4839077c90760b845a9d225e81a64e9338692976b1d281a7e672972f60bbd7b0d0ed7487bbbc7b8ce4150ae95e892a54282ef8188e9cb417b9f5c2b9)
(k 8 5 10 0x7cb04868b99cbbc7a9f21630d64972a9091305f20f948afc30506ef5e93710743552f51828e8c158bbd930312a4c8b57b9032e4769ea3d48fab50386b25521727cbdc9cc0c2bb115ead42650d888f52d497a6582c977d6c3863e2feae2f476932c90bd6ec7c3e57a2232f64bbdee2c42b61a94b2464bbe1e0a97cd5c2e562132a94a50964c3c7091925eef5e838a530f25eef64bde967317e2e460be6ae20ae9529113b40569560bbc889da435eb57648e51c2ad13f27f055eba472840622bd7c9113d593578183e474a94cabd1252057ab50ca27a95608b556b2448992254b5384a2a52c960d2dee2a47689564c343957a64c0c17aa0ad5ee3e452bde8a3d4ed1da325f29586d2e0e7f)))
(k 7 5 11 0x1f2c941c215da13977b0454ba507998549dec91f2578199c2e4f513383bb6320faed1eac91f2ad548608ed9f8c1a5c7c8690d5689cbe5821630d14586ab4869f2c129ccdde9702c6670d64874ccdda0a97cc0eaec70f989a063b53318e5ca9472881afd0f7c9214a4c777a6622162c921af517a435eaf96094310f42a9c778a787bb5d2d3))))
(br 77
(br 99
(k 8 5 12 0x182a50c15290c324e1809f3331253e84cbb476932c95481b6029911597a957aef092a0a49622991f23162212a254c32582b054a03863aed92c3ce90c54ca4a295c243c4c94aef768c52321c64aed28c4552f715a222ad779c2106f90714cc44e90c1468f76eab57a3dc8f8dd4edf3391014141e5f2dd4cc44475921a6657b8f747df32552892af470c7c5f8dd2367682ba6ae2fc7b86ed04308869baa92ba64b3c959214b4130486a65c2ef8dc0c1baa9648dd2957a3245e9baa58883de36a517e375924844ac45da0e31150df2a94c888a2aa1899769150714a834c5552dd649fc7b852c55f229490c54b195f7bc448a829945ef6b1324a863296ca4cd4fa0c6dda46448707115ac9fb06436671b64bbd5afb)
(br 129
(br 94
(br 141
(k 7 5 11 0x394a3aa270a3aa51058c8852d5c214b05749fc8c8857d86d20423622e953880a64b510982b742c4da2c449563056eba4ff3f0857295327edd084cd67f0574afc4c8c1aa8f720d4a376c24dc3a6b3551598ad867e20cb52a61b51a857d8750fadd11a6708d6081963add2350a4f18283a78c120c19d328d475924f48ca1a7d21aad0f77d8f723a655aa15c2ef)
(k 8 5 12 0x294908997cab456aaa1fdba82c44a99f23bc8098269be54a4fd63250fb464e9828415eeb11f669be64b2920a849012a6b1928425632574a7414eeb102f782892919a2a045f8dd4693f75c343dda6429022145467eeb86a662225c7f12f291254b98c75c355a26e308871f0de9493a6716223f374a4cae506d24b359f84293e1e275098fbad82494496328113f4287f12a972d56253d1b0d1355a8adcd69e29ea78c82966b5b8f93911f60881309a494a12b192c15d3570c134df2214708e1a2c74a51ba1fce239582b1408f910680c745291f60c953a254dd266b1ba61b07))
(br 100
(k 8 5 11 0xf50ad4ca54415823bd5b2923a2c64a255829d15a12aad1627f6e833a54305ba8123e24a879dc6760a75d62b42c50207d5a9dc9586b05eb570b16e85497e9d7c8a9182b11c24695b290fb424c1589492655a4ed1f2630f5ac35eb0720a4367e1633f6e8851624ab044a91d4c8539a495569fc609424749fb74fb54afdea3d51d038c74fe9926e1e5ba2743cac61a0b66b13a375112da9e7ec12824c96a2a4a53f9494748891d4e93c5494a7f53ab5df1b)
(k 8 5 12 0x3b8533eba4848974083fc6c673686e9fc758b5749b532bf092d45ee46474c96521bc84a553a17eeb1ba86b947a8f5868f58485293af721a4ea564a67ab89f9b636c10f5375292660e0d3929e492ca492a745686f36869c96523d5254ea947289d7a87d1a69d4a54b0760be412b3f8d87112a7f20238d3c94c3e0e23f7b4449eac4ad119505cb291054aa748e8ad20458c35ca27e3963e490a78fab70f7ad5c8c9ea13152bd53a9491d2341e66643deab186c1c1f4f59f8868578a9152da344fcb6b577c6d82e1)))
(br 105
(br 119
(k 7 5 10 0x4444cbd446c3422a7d86825f373ec554ac1101202958d84b6021ac8095d531b4c88da3412b1b0811a6370f3ebd43e92a065a5a7427a554e2432f06527d2c879dd6b0d60b2413f92c76022d43ad6b0d0da7b8f797994818885263697c349294a0f797962655ac444464a1f61a22b2552be5823e44a64a495f3111118e91d23a498d86d23a8154c0532bd)
(k 8 5 14 0x12f3e4c9072ad45aa146485ac3666a933c1c1ad7e7bcfc3b57a1dabd17a81888c51dabd064aa5ea5ea047cca5321930d14e29deaf9608e525286bb5d2182b12a45aa0abd1628a8c140be446e870f0b542ab204caa63701648436bab10474cb25a3af60a0658e97a9928651ca650d4ec17ccfdd62747c8b55e98217a62be6233743c495f22658a304b12757a1c2a9202406222764abd0f95e8653e5252d6233729cfdee3a4e509d4a9ca3d50d60b848790f54b244c92d102956089512b2532562f91c28789290a9d7b83fc3c389530d24a42a75f2bd8393c7c96a648b128abd222997b82d4849f2b11392a652bd83bdd4f378bd0f5998bd7b8f774ad45650d5a8f70ca3b61ab55ea145e8e531476af45498a3b57b338d83ae4a838ed9cad47c8ed928f998aa6529913a435923e5155890d4ccf75eb061e77))
(br 117
(br 94
(k 8 5 13 0x8523a2a72f23b3f77c04425d24fe03431821f74307b96d6a46bbd0b3d22a214b58487f03ecfc86ef24a9911d9f88eaa5deb580b2480a4a1ad6a8a91d23a9a8b6b542c1418d0a4d4f960831a146e90a2c48f98d2ead24a9a9f2c184827897c954a1fc14c8327cfd4ec1828988dd58c445892582ba47ca2226b312872584819a9ce912a52c960ac1948ad15a3314e998a74960a3fb04a993d9fad45388ecf5de2360a13cc6858d99447602375da097c6c97c9593012186ec448fa024254520b1ba4c74fe4945fd049724a4bc15d23247491d92c144960a6d60843c9ea70b6a5324828755294c10ce25298d0a810a58081defb80b248609fc96c30114e43c6f92c14234a6856083b14e8574a742154e275da47c3bc6342cfe2212ee914ea5b0421532ed11f4b85acfcb154c46ae3b4235f6ef454809de4fc8ebbd6a76aa6370d)
(k 7 5 11 0x28e84b943fa6455c51eaf5d868a3c34bc8abd2e1a9972b043f8a98e95a2751113a94c3c50d4e06d27cfc16e86a792c1582086bbcc210d82d743d6870927b0562f91092230d21a43486634cbb4588ed0fefb5683495a6e8994093afb07d2d46348636474f509f2f1ba4be3a90c6d330154812a92c253aad20a1f50214d3ac17c894c3c254a99e91b4c91b13a8dad583011f63770694c45dec9))
(k 8 5 12 0x1c2528e110da3af55a0a142b842d4ad70b143190d206223845892f3190d779955abd99a5c4a8f55484eab4b512a1ba1652199a155aef13a1dead0ef869da9d34aa5922742750aef01bdc2325dea9248a54eccd7a0714a86e90a691027154b242550a2955aef3fc6c4289bab5ca12ead12e428b140c443750a25c31a146ec6cca26454a15024ecbc13c4ca05524e8a9af9bc08532ab63225c25c30a14ca215024f88bbd7af7)))))
(br 105
(br 83
(k 7 5 13 0x21a435deed21a10303528e15c98b1111b1530d07d81c1481ae562e912513b390a9359ea444549012a4d65177b258a99206465ee12b0d7590310f81bd48d836c6e025143986d4bc9616b019e90f96c6dea2743589d29dac5a90f4fd3a3489558c6c2d86b9fcbe1aef64903087c0c43e5e9535bd5c21df2f077d0cb73b1de0aecfe7b432d90d2873d58badf2c1)
(k 8 5 13 0x14cef1429913f7b85377b04226a9628ef9792f2267baf44365e2c592ef60852b0492a1abd0bd3fd3e0e0c905ca9622bd1da5cac5de671625c8b92a4bd7b8a52e4f50c15e8652e5630d77cbc2a61a32492af4529934f81c1eb66b080b258a20a3e912995ebac3b6ae1db131424c94cfe56c7497b038d8a90e94b942b10b520333202815e8a9142971427f7ca644b98227e4b9943f857445da814cc4c608ee73758235ea2342d51af583aa43ea4a4e8a9758386027caa60ebd0e54e84292f053e5d612f1106da788da76b6e93e6063a43889dada12f983ac440505262ed5e898bac2751b36c0c40e4a13b0f1074ec0c83d2dbaf9588811358d8b583b84ed04064b032060e41d0f1ba81ad911405d6f954a64d6bf))
(k 8 5 13 0x99cfcef054bdd8a07377c0d7aa72a25444baae63a390d12a50d0d56c25f225425dca213157c897a2a1aad7687daa454c442561240c41431c2686f950b04a387ca7424afba0aa4a6424f951432a8a7776ab59213b0505954c441ae1204d35a356a1fd434e90154ba4488a1a45f24cc488c54bd1df623446c0c88a4612125999334368efb12a468958dc2447525848c586be48a163094341da5c3f8a94b9147776ab57a12e47c4163a7113a8d4caf425d7a8190386a36264124819cd1a95608970bda3c15d2b109d6489d7c90d1935750c0775786c440e2c980c6e7e1ad2e4cc8ea370174aa5060aa4091b4e88113b0574af43882067277a95f2474589f2ef5eb043e5623bc77ca481894c4454ea22a686e92b61e03ca66a64a686453e5de531da226ae28705b389927a850b51e68711a991d03cbed0f22d4ddf1b5e9cd4eeb)))))))
(br 94
(br 93
(br 116
(k 7 5 10 0x40a6c8da5e12f2f7289725f1325b0f10f41aa44091b87a6ea70110f5390d4d893a6463c3e8231c970ce8da6d6303093a6420d329b87bb40fe8519c8791d3fa054e3ac53a331d2c4538c18e9034deae7f4b8b118e2cd6297cd48e88321f3d5882aa9c86a26b397c9d322046e892b05032f102112458fc0c425124a484c9d020ab0d112b34cc3d3705)
(br 141
(k 6 5 9 0x20d0a091a8ac5330d15a385630310a215521c2a590876a65620e13949f210dd1ba73568e54cac5361b47114ac11354c8e2ed11156b7493a22265daa7978246a3051221cd32ed073569253bb855efb)
(br 151
(k 8 5 12 0x6ec2486be472c043852e4252712ec77cab463a022b43e90d56c9d2d76a642b54e4244b692aaccca4b04998689915a53b1c48a1210993c85330d76c3c18b09205321328157937202b524a496560b5bca9290c05259bc14a29f242440c960ac14dbac48490b05094d945424c61c22bd323b480c1482932894dc8490a4e414e1448e123490a655e4446ec153745398a7212136dd88853a2437536eb82b042029b3960a26d3376a65024644db742bd5a60b8451ca3ab5c32d2224d448532af768428a3d864ac116731ab4ad92106671b393dc3330af538413e5824c89982c9e1afb)
(k 8 5 12 0x4cb9488a0693bec7583955a2b52e3ad4f0306ec469efb9e9e45391a3ad254c8f92bd1f1d70f60c143ae8a4e63e3750d9082aa9c8d828b098f0131493a0a76c344ae264e47cd8e0b254c88188c9bb45435f72128a3edca404af26b2b75c15824844961a436b3132630315e43486c4642fb568eb31ca2876c155e2258e20c4b8fb578eb8798b2b0653ae0a9b92a641fc496270d31df213786abdf6ad15d5c545256388ece5254142252e2c5068172844c9c8085ad3c2c607278689b92a642c53626d1a26df22124ad4e18c32a0d5f3782b05d649d4f11539abc4650d535c2153410a9a08c77cd3e2321065419111279bb054e4944ae6ec157c15f667))))
(br 77
(br 116
(k 8 5 12 0x4cc96c9c49cfe49c7f5ac6c39a370104a9ac4a8eb334b91b28282c9cff0705b25ef6132426032f2731b44907424399294bc466616242693510a4bb6ab0d4a4ff0f12b588a3bbe4e424a2bbc39429e632d80858a8eef86c9d6a162731454c5de534b91b1ca16c718dc049ebdd5229c538399f5630d12e25582811123388d12a53a25824acfe451353b9359596c4acfe1843187d359256a711022054e0b3271c4ee95a760aeb11b1cd124955212a44a7a20d5572c6e8219c812670d13d505bb1b2829291b5a92e630e55aa4b2958894b941131baaa1ab54689d112b524a2744d6a6c15392594841b042053b53529a40614ab04609c56a8d0835467a92819503090a67d0835a914c61f52594ac60b03)
(br 86
(k 8 5 12 0x484b186bb44ce1a2542c64a4ac35db07266456522552f86bbc7c90f77b74869ba445ded3088ca42493b94c34ce504a71fe362343f88d39c452a0971fc339ce22b1728e107f6e8dd9299c1c5ca92ca4737cc0c40c8d15246c6dc212a5399c3e87d53abc484ef998999ac999de8d2988d25488bbe06973292525a950dd4bd6222b550b230a452b330c15565e58a9ce6fb14577a12818af222445de5307cc7ca703049622b13f91146b4e52234848979b44d88bec81830a349b451099591157df64651112584a22d3b5887cac92c0eaf29398a912424446c45de7322292c0e36f7)
(br 96
(br 124
(k 8 5 11 0x41c75895bae8b370eb889151d711b587b9230516715979cc488eb4b4b29d22a4ed24759ee123054565e3ac41a94ca14f050b2a54ec043acfe3ad034183e99c3ed8471948910fb589f4455c23acf7b5848d165e95398968e4424b26540425ef727a06714ec941f4952b6878928674aa5e9799b4e0e14f0c72f4bccdf62c416769cce4b6b04693b332cd2e1227d56c2c4fb3369cbdde20aa749c8292758dadd70d)
(br 130
(k 8 5 12 0x51489579aca291b40ea22c52f93a9c4c8dd19e062c48ca0237501579adf6e514e8e90f1f77726f1d92839abdba23423607371227325e24b1f81a74ce46c9dc84d380bdc29eae10131cdd5e4ac6ee5c13b3580a56f79790d07f4c83d57b7452d321348691d31a256b012492b0dd95bdca982c6ab358690d9591b2c67aa78789d2443287753cd62754a43c359dc53c0ea20ee81d46ca1fea66927a57c74488424d73540cbe4aeb)
(k 8 5 12 0x58d4e4a666af092ccce653e075113719e06e511a24ad39792f43c53c0c2d8fe39c6d2a4a4670fb1b12594a36fb05a8d3a2c9ccf0d58bbcafa4e57d2f778b10a739bec35aaa86c06a224ea71ba4767a16add4065e6b2065161ab12491b263298792f0e61f74597a564aeb232808ef237017283bce75d1622a2b181cdc2be332992bdc58897ccc2352a233292322361a670d71b58c0dde0c72f25e2c632ef088d5d4e2535999abd1b08d4a9cb037d87292b3d1ca16a2bd1ae526f1d24c641f65e1f4814b895109589f4e62832969c95eee1)))
(br 76
(br 141
(k 8 5 11 0x10d29f5380bac54bec699523f8731fd2aef0b539602f70f75786b202f75aa34988e512afb6e833966ef1deeb86ac41cc5e375ee2546526212b53949ccd22a43e8835a994989ee13c637d9cd62ed0737b8b30f79b922fb9e8a726f350fb7b9247b9cc163039b9fc9b95e916e8af0b193bb458a6e5fbae1a0fe5ad44911ef1d1350827dd45da093037bac64a49c14f534967229c9bc364eeb14a46b947da4293bde0305)
(k 8 5 11 0xe54447da061eefb889f43ad06b507ba4b05758929352b7dabc34d2b309311f6dd5888896a830af589f64a3ec57bb411a716e87192bde0f291f63dcef698dd1ef25758eb1d7451d7498e87bbacd30c588a44928eb80922af97a041ba63848eb31431d15f22bc7b8b53ddd7370eb4a895bddbb4582862a9c2d49bb95bab11f6758eb1f6af4689158c14819f60b15a9949e2bca68feeb2aa549b8fb3bc7ca567a40e02f7888ed0c2f90f9819037dac47d894c3dda29dd7051576e8779f457df72f318fbb592b40e8a122691bab109133be652f7929cc4bdde20eed578a91ba9384465add94abdf62542c54eef818910b5998a796c9c53a6629e5a54dac4145ac0d1a1232d2bd63570af40e0a15f058e8a97cc95d70d))
(k 7 5 9 0x9169c349d2664cd521fe5281b74549275790370bec548fe2a4dda28a9224812022ce0a7f8d8b12030520292be4589018290149492d15f24d4eb9425487a744a962416367f59bb47c8af1f28c869be64a9da282a466bf40e361f2d31db1909d5884ea8ad37cc947c8af7db7652f7)))))
(br 89
(br 141
(k 7 5 10 0x3f90a9d1a6990854e838a768f0307f0feb18187f13aa8d943f9452657eb10fe8cc1c425630f82ba4538928899ea14fe4d6121053395e9d16ae183bb43a4953f8e9474429193eac54e2d5c20f2b526620cd6950831075576a7429e22998683a4fea52641156a9538602ef)
(br 131
(k 7 5 13 0x2e4359413fba45c927266ed4e8b9266ed4bc642d52a44d2740c34a3ab54e892893c352af91f227a93be61aad4bb843892e30456a5dc23a470bb4b615eed080a2485698af388977487115e4bd4dda206e53b4c170a744e84ab052e25dd225c4bb8470c25db0d35d2c90925389721f2951a681a75c32b)
(k 8 5 13 0x47c3b5a61a635be657570ed579a612ed395cbc3b4e91f2530e9768c17cd5c9608953ba488be4748a71db4b86cbcb70f1a6222082e93a93380a5e5e21e7f0f960892be4f2175a7ccd629710d99a1e182f953887a748688987a9c3e61a8888158a5cb6679d822a9758c950113a4a415a794b61a2b62b254bbe45895a0c18a8299ada7257cdac404105824b53228ac18fc347c96d2f2fa5bbc2c458c5441c35825045163a082975894112a53896b133cee222560ce95cdc56ca4ca972666e8dd82a649d728670977287f6ed5c1c297568709f5832904b959cc60a75f20fe810fe399144b87f4acceb128e14cd6466ca0fe6758c15d303)))
(br 105
(k 8 5 12 0x18e1ad3af922648ab446d137690720e6b7c87d0538f9dc14d1b3b9add6991de449322258249c77c0d5a12f3b562951de3bddaad1deb9206769de47dee4b95819562b9112997588995e7d1de25f0925ef776ab4414ad979dec1112eb3991f12b88bb45289d4cbac40c81c7eae53e42414c14e880a74769eead1eec1c594c2b5da305de18b051eec14e8eb29488ab5732f1f22be1a3046292b2f414808c540532e512a25582e14ec1cd697)
(k 8 5 13 0x9120a2c5c29d20a1f50223433b852a1954ac106777877b1c40dde85888af0e1466be8299d8204f53293b1d62ef8da9c20a314f20f2c5415f22a4ef88a64589de5460ae929e9a9dec10e9879321330513b0f8181e4429052a451825e622f97799c132405530fa989577c6d4e18c9ba34a506b82a044e88daa6225452116a5499454a041f29d54c9421b05588a93bc6d323950311a40d6246d521fcb582a6481a75d2bf1d22631b585323e512544a8c448288938b044f60ae98191d0cab10aa0aa8532a3439a2689042c36222c582f977a9d06eb)))))
(br 112
(br 101
(br 88
(k 8 5 13 0x54abc7daec928ef0fb5dbe55a3ec99c1deb291ea19d5e0fb90bd552485664ccb377c6c2ce0e7d9deb92667783d61e7d3b8a72bc06531bd61e2bdf6bb4c8a90ed69a6c7a9f6a70bb7d88517657bedea176579ddda654883ec3cd30f587a0c26499bd61e22a6777a6c3f8b66982665b0f54a9c4cdea2a60e2a5f6af4691b266d33bc8291522aef46c3c698ad1528d11af587a9c41c8abb5a6b30ee414657a9293b4b983836aa5f6af4ac342543f9068d7a82628d5489959bd44768212a7f59bbe3611d4d9f7191418da3a1fc53bee0b3d04d99d4a8e8306bf61090aee9f1b9ebd4ca18333132b30f21823cccd36122632354f0f08d1836199966ef14efb86c0c9690f539075088514e7d528a57784a93957c1ddac7)
(br 70
(k 8 5 14 0x3ed1514f0f0bb4d90f57b945d95e29e1e2bc2ed4e5047194c3df23d489c553709cca52e43d36e50950a6a94b8974d93304aab692314a4ccdeb0f53c3477671154f51394933232fb21e43e272915a5dc6dca26c898793ecbb9788accc5387a5c12b3387841995f6af869dc4b453be5768385d869aa3134154f0d13118b1553bd61f2b02b52b0f608c5022553331534b5cc54528a90a996ae4d62e4f2534bbbc4e55e2a48299462cc43f92f0722a0c644a9e1f137c9dec7046e9ef5548813f90d2a52e1034f5384651562cf440a6c7a94529f3d62a9cf21f2e545486ab472a2a5487dc355a9709eb15f27aa9d2a26e39441bed42bb10fa49515088ccdc7caa33d62a9e0b03)
(br 82
(k 8 5 12 0x2cc5cb94c704bc8652f50bb3b82564265579defb0b372841acc1ddca5853d77a5d720bb4bb951363c0425d8e2ce361073d176152835995dca4a5eb0320a768ef1057dd5e6e0fb358ed3b82c3419691599c05de975c859df7212cc77a6e3613383bb4578bb4b89777c058f2f0af828af062b0642568971f70527b1f9cc0e6e2429b1ca972422be0e2831f81cf487cb425cfa48ab65228444d334b925539f440d4e2ec14c81a84f25d2069994e7d4bcf49c89782a6277cb58ef9)
(k 7 5 10 0x25caf2a4fb23b031de5789ec14848a97dc4d7648425df33d818af1f6bb12e54c0d033707f12a6d5681e606d359854cd43d553211e55e1ea1fdcafb1017291d7ac0d771b0fa2163a2b420af987a9cfe0f2c52a487a8e3bab49991f898f2b34b81f72d35ab4951e55e20b1f1530f2262a4628a72b4775787be4968569c61e2429992f677dcbd770d13d0a68987d87a9d8a1de1769750acc80a1eaf729dac7))))
(br 93
(br 76
(k 8 5 11 0x414978a182b94a90a176a050325e25f09769412824155e671da40cbc7692188aa5f613d609026781cdc12753be65e8183b6c253cbe1ec720a4451a0a946d3df64161e4150f203131f631582f92062b62660a3489854bec41c4d1a43c7dac496be64a2bab8ed49460905495f2fb11a1b419562e51ca2c6a31f60c0cce315051da4f5ca5261296a5c314e2424a976c3c319755e454d6e42152a715a234ad5398e4e48429eb6630a7d564226c629026338d9e66fb97c342b4a98688325b217a8a903f93620cbf0d54858a0c26c58a0e9e4f72d9df61598690d4067ae527a5487936898aa491166b116b2141bd6071b)
(k 8 5 11 0x3ba5c5c8ed97a9446863a06b150858c0d0f528bf0f5488729eb0343d42b12424548abd5218183bbd61ea541c6c3e846c35f2087bd446b9536b10f5338e5948f58da960620a2fc9b937a8c161a25f0d26f0572abc4b61a1371b7a82631b46a6dcab10f541a52236f5a7846e327d2e5ca415f2a57db047a9f63d55213625e6e25e26fb72a0621e396273906298c969c44894ea5c3c87a131397c35f2226fb23690c0c8786789be54a2930d04ba530992be48d91b7a81ce672f7cc3c9793609126e5f0d7c90d21b2f11a4dc6dcafb09bb944688d4dc34ce3d446936678dc0d62ad))
(br 89
(k 8 5 13 0x9d13a81b94638c73f8c74bbb424b1b3e9254b88346cef1f21751b7aa0a46c339fc25e67554161b074a84161b0712eef0838184aa5e0e4ce36f54eb040f5839fd2e5fab4a509d8690d638d30ef4bc96c7898525eac11da41439a5625d3af56089295c1cd2a8e93af969d14939254b87a9f2955fc3499b1e0e1eb4510725b1c8293d729ea4ac9b1f61ac181869bd435abc2be8e58afc69869b05eb0311160bbe3699)
(br 77
(k 8 5 14 0x953943d6068d12aad10f1527740e369916a1cb1b5891b2362366d54bed32bf1ee26ef7819035287f14a296222d60f034cb14538ee21aa7ab93904aac61a1630d3b858c35de97998bf129589cc82c8488bbc4681268a8d8c93782b95ee0fab1394ef20a729de3be4b398d85fc149589da0a1af509d046c243bcce0f0d5887ac3c7ac1d4af96991b0f239492c508cb965222aef8d9f41de3e66e8db95ee11f869852aad0fa4761a2351b5aa64b3aae3d60e4544ebd6b210d23e86c152a2673d4ea0c7910d82841c9199c35ca4151522b292661c5df0d4aa34ce2d47cc5446dde7c89d87bd4fab11f67c8f98f846c149d11a3d4da4ebe4ce3ec7913ab122a4660a8dab883be41f2672bb943be33159483eb944551aef8da9606c1)
(k 7 5 11 0x12a468512672d3bb041029962881096c15f2a51ea20af95299d82a709512a9d1630d1eeb935844b1c7aab42644c835c852b4aad5ea0e635afdf307578b914a95b1c43d2b25a645cab486832c3486bd5f24349e9eaf98187c9625b0f99787d4c9ac8e92a2e42760a7ace61e5149e93af909982b1e5f2b7bb054ed3)))))
(br 88
(br 130
(br 101
(br 77
(k 7 5 11 0x3fc3ca79471fceaeb0a8d4d2b75894d2d357ac84768c116abb077a5a6af58787f11aaf43c3c95eed111a3a1e21f2ba5a55d70d2721f47a89ea7868992bcd38387f2049ea54469762366af52564ae1f0d75be44093d27b351760fa6d3f8a8a9d02dd2c319079a389e9f61f0d75887ad43e91b52d3d0907f34cfa53dbb45748a6c249ec943c8495ad1c9ac3deb03)
(k 8 5 12 0xc70ca1b502638654d5f2a10fb818c720719508651f687b1d32832363b43b4ff35465062147690ad34c82e443e5b097488dc1dda43dea7f4aacc5d9ba6389abe54218cc70fa774c8a52563ad074b12b759f7391479c8c73fd44758eb1f33912b75c54fe3b63f3521a43d47959f244ddad34aabc768ed9a9033b436bae3210331da67d18e31da6854c87cca440d0263cf4768c610c632a9942368198cce25a3adbb451d231cda76c24a585581bd4fe46c3896c4f69e2373d87bad0b35206769d24add6d34a90f3ac75b4c3d61e21f2b7591d15ef53088cbad0b0d0858684294c10aa59acadd64e50d132dd69be44751974b1c7a95143dd634cc73ac4299d4a1f2d33ec0d1aa7))
(br 77
(br 96
(k 8 5 11 0x2521ddf29d17e75c64879ca12220d4b3d0e284a349ea4a9d81ba4409f25a8eb27a2054b0308192acd3af5048bee6e1e56a26efb12e81c953a13732a443ace31d46c349b89d749661ef03728f71ee20c3dcda8181c957e47453c3c46cca0e249123517da04488489946d4cb95d6dd20e21a83ba49288d39bdda613a6504ec95ee8fa0c84a360649d2509d92bdc9392249dea495eefb0f5424274f541c94ce3dc275ef258dc0d7e49d092cc69c1c5290d7abee5a28e57c6c24f3d97be40b2949eb358695713b2f958a79ec3dd695)
(k 7 5 12 0x2528d9fcaf7d8475f325698e53e4b393afc758911ee3dda675a06244cb291ee1bb034a9671b075b74579964e496070d5f87c9b48691b7aacc50b9576990a294a75d25ca14b5714a7d8189d0773ec34969d76b0aaa2ca52a0fb038c91b1495ab4c20d0972bac2d6c237436c952231a53035f892c0c5988372a6576e9))
(br 93
(k 7 5 9 0x394b52071f0ca970b94690924b3d0ceed1662fdf687c6d4242472ae43299d2e851ba46525529254bb042cc8da0e4e20d1a23646d0659bb4fa0c74bcbc72c6d4231c3f86541b9432906b37492511b93acdea99)
(k 8 5 12 0xfa2057260abc2144a9f2c15388687181b0446a322550931abc4c83fc352a212c10ca7ca64c6212e981afd06eb0d63743998e954c8839eec104acb495badd2274f792ae52e434759d29514f74ae440881c34b61ba953e656968f927a1ce569575b0424b2f95a322572f14f8d9254cc3dda21f1b11a5b74b1d4ed30d32a33b1834ba78c18f8c1bf8d317289a9c729d229d0f6096c14ec112e072b33825da72b1a625cd62e54b1822d8f969cad4f0f9789724b2b1824952e3a5a66b838bf0a71fcd24d57243c2550aa72d83fa7483a565a2a34f28b0928441a657ee909914a85539724660eed0a125449d3ae93f87f0ff2d60bd636b3))))
(br 124
(br 101
(k 8 5 14 0x5093242536eb0f5375320a23fa6ebf031429290f5690320e8d7a80d39893ca8a9f2b5492b262d33bc3dba49487ab45d90746bd44d966235a644c3ec3cfe43c9b5db74cb290a72bd422842ed430910a21542eb7690f21e81a35ea34d0f24a4dc0dba15ea11368ebd43f9365db74ea24aef15f1341c75cde7623483a661c61edd94a043e936212bb1667d4c859c2459a652a3bc7793d4dab4f23acbb0a94c8a94aabdf6152fb2ec2bd5283ccc598bb9a89524454a64ef0f6e83e8164fa633f8524fa2498cb70f1524ad32eb182454ce3051575a6c092750a699a58950494cbd5528aabc318fb948713047acb5321d71f1330fa8aed1a3bc328a7998af29d220ea958753bc3d36dd1155990f5393315291426520fab30fe3bc549c6669b3aa55a70d14a1df1515f7da0e20e8abeca2910bb25b117d88d83a65dac7)
(k 8 5 15 0x1dab324a8309e578fe20cb324e7524a4968b3b4e832c0cdd94a6c1bb030af24a84c0e0e6eca42564e75c35360ce9d13add59854a4b071669d69a648380fb294e9fe06ad07341cf557881bd431c3440abc869eaa77590d27a244ca4a54aa76989924e9513b4be1e12e6304ac1cfe1fd2e6b93bd47a92586856882972989797bbd66444a2c1c3ed2946c54206635286d72c94399152887dc953a4541ef5f819f72541e52ad0e65683eacd3a1f43ea0441cfa1d72f41ebe73318399f532f509999896a560e4cc5765f277d8d31a67d1a667033cccc669cbdde265d70d4db04838674bcb61666716da60fe60abdf6c7050913769eb254c892c3489b1c226c7729fd5a4942355b293d4dd0f560bac495322aeb309959c9d5b133387dab46095b5f226638b31f69b86a665ebb))
(br 76
(k 7 5 9 0x8da6c4d96620cb34e8fb0caaf3ae1abf0858495e3d4fb2ccef8d8af23e2355e2be76eb86b2c8d9ea4bc215eb0f5991b2b4fb72848636f511b84b940fb1b87ace1abb11110f95c25a64ac8dbbd075990715efb6591b1065f87188bed76c7)
(k 8 5 14 0x1ac196323967254a0d3a31d2eb31669b10f5d8bb488d307f87aed2e2fc1de1abb4dba4598d32ed2e26c63aed22ad1d625da612e2a47f83b1d661f69712f87ba47a886a32837dc6d768507f839de3bc8388c94c837db1d220fe0ca9169bbd36cb12e4256621a97bed760a97ac3c7a9deb38d886a3446b1c9704bccdde8790f1df3b8dacc9b05aa6e1a46deabb748ef244972fc63acc9b26a25c26cf2778698e494486628db1c8d89b86b95f6bb5689b0975c98eb3838eb0af758858d89b1eaaf40c8483acc29c579dd2234c34e2aa7109759358aabd2a2bea8bad370d0a13f93669bbc53853bed0748b1d9663))))
(br 118
(br 76
(br 93
(k 7 5 11 0x25e72c249bc14659530d04bea33d7281fd7e71121638c71d552ad88927121a8b949097ec717e2fd1a14e714865ea986bec74a4e17f0d0b549ce6ad494e9ab83f8a17ca0469acc27966af6584352ee51a624e5aa5ce28112753aa42636369a5ab397c4c7c8f9949258692b212e94945694ec72121f4a990c365e4949e8a19a869a9f2154bd44d505a8c36370f)
(k 8 5 12 0x2a454882ba52a25465abca4988f5879df1b22625f1372abc4a51b2431d1372f879294752f89acc1ea811526b758a941907111435d6b5075408713d60e49488bae1aa94d81b5035144cd359afc1253bd4f1b14e73698ef41c838ef1f441d52838d8ed66c714e34ca70c67d3f8d3434234ef869dd2e21aef34c415ca47e1aeb07f4083f94446bae1a435de975a886bbc12f2989b4d6609b278d33b9662ce36570632cc4dcddca4f47dbd642651f234cfa44c28626f926b251f2f575a044b8a5a6c7775c355e3bc25e1a11190a5df612f5183ab58ecb))
(k 7 5 13 0x2cc41566c70b321ec76e8f5041a85ca90bee36bb0a94d83be368921566106670a92da367f5c88dc3d76e9095599721f30f11b4858e2e51372bed76ad031a26af226bb7c8817290541d8e44c3595f0718f05a8888be4b516b074d85794225d72eb15e5ca370715e4bbec112af83acc998af4cd2106746c15f6c78c94f18cb5095469023745995f297cc4da616a9b2424a4fb8a8d388a5ddecb))
(br 101
(k 8 5 13 0xa9136c1125415823054eeb0c5a88ef60a5c4d92206741acd5214e8d082cb5ea6ea0d763145dbd4484585826b8abbd2e12a1e54ec10ee41aec4a91a234eeaf1ba20e0e4f499b7446986c243c8323662a92bca429e6a124e53d652235253942bd034de424ec3149b909e4daf5ae850ca50f0c194c0c87bbc698d32bc81ca60e87bd4132a934d5e4d489a24a0c0576e59e9130f56999457a842bcd75f20e9d88d3584f6beeb89d140a14cbae27378e89714e92aec878a79c9820a79ebed768d14e3ac80aed37511ea43e7a2bc18d5ea746cd4206a74b8fb43d5e0daa70c2af24294aec4689596d5e9775b142ec974c89ca0694bd54ed3828a915240da6b320a8990520b4581a1ebb6ea041751a15289234916e8bb226a95985dab4d321e48652ef4b890d7c4960b0318a18a4f51a7998c3d4ec7)
(k 8 5 13 0x7d1ee1ea6ea05a69b1363de6e4e8d325e2213ad397a9c94ab4485322d8651f4375a68520e20e7f2255a5b59b1c405ba16653b758e23b01314c712db19eb2509b8e9ca63cbd3219cabc851321f2f226e511333913509222266792ca55abb142828eb0679ebbdf63d4fb578ef07798d2f2705b40887a05324f65218d2b10614d02a710224f477dcbc9c92f9ac960aeb23e4de224d64a3dc46c142691a95105509279e95f92ca4414b292a74ce2649d4a60f034d883a4b2b13a6b04bc458a1033d1de97a3a4e5034eb165618e4153ac59290327b0510f97a5663026c15029d7aa9c40d077aa3a25eeb82882cbc4ac1cefa28f7026bd50292c153a49481316529b6992143d0520b2f12512582aaec575ca576c1))))))))
(br 67
(br 151
(br 125
(br 93
(br 124
(k 8 5 13 0xe10e51d4656eac469866bd24a878dd4d41e6672588839ac44cd7aa924a26498a35cae189ab44690f09955dcb13568ad374829ca6e9cd62385131c21c279399a65d226395523b9bc29ce669c457a13d3cb1472ac4314628cb394450f9ea9465869c8465a154add40d4c485c2287132268892dab9cc888898989911b1139aa57a394ed10190b754b450da769075e899294bd1094c89ec4d4ae502fda6998790f89bb52a41c43e62b127e26d46a56e8194de99146e113228dba28dc237502a56292150d33143a3c243389e14a7092d17130e1528a8c4ddb0f56ca44292d548549a623ca34dcb56213f2a533131626985122c4aa3447b4d533376832a5abd0794c88d0f246c2546c514b849339685392d9292d9accc4cccf132789ac3ca5c24496972da9ab5c30d)
(br 112
(br 134
(k 8 5 13 0x4cac4214b946aa48989e9735922691065a2cc665a9ab4548a94c8a9698e55184cac446aa42649e26445996a6ad36cc418d4609b318658993c9f97324a5cd955b534c75356813c388d75331ab4a3468b92522266592ab489a66bd58a5c5193262865314e5318ee3948f27e27ead8c851b14ad94e5cab66a1467588ccc2b53f1983951aa90c546ab497130e55c8e554b4c9e2a4992ae2eab42e4972f66a2b58b0f15212e234671317a73569d6a628c51b160a89)
(br 114
(k 8 5 11 0x1013295a990b942913548464c6b5518db312522fcc6698a34086987d17d47190ad2ca7e69aa7135ca5c28e0a55d090ad25cfd3720a10199cd49eb92621e4812b229e6a26502339fd4e2659c4688d17546cc5faa911aa38d84b572a313fb3ab6328907d05aa8e027709eb4e0a892b6361f4ad1dc416373f05cab516224ad9f8cc40867538987d0b9428b9988b91d67ecb0891f67e948635ca8c0c66f5cab632a5)
(k 8 5 11 0x2e43294e3b4b94b8bf31532b50991329b14365c64c641519265a6a512e2631b4c85289729623255cab4808ad5c94a11f012e5310b94c56aad172a5928b9172a57684493156c6c52ccc2368598afdfaa918a4666a29473a9862cd43ea96362a423627ab59fc05526d0ca894784cc1954b534dc0489a36296a61cc31aa66598a25fa0ca2961e6309708d8da24a531ccc8d8a522d3f19c4c3992e18c27a5ca532d4d5abd)))
(br 118
(k 8 5 14 0x44cdd1621bb65a882d6c28f1a71b2e6222d51b172a58c8b2c9421c643ae23452e6be17269a949e95a52ad6533f1021a64cca61e4c43389838ca63234c7e90f19c4d191bb1b9a89526469a327106d4788f2ddac88a521b41952ad38d98e7ebd1522c5461629fa95318d8d30eb949c45495a12b3d12ead4cd44a49722e64ab12362b4b1928a57ecc62641d3125c56856cfe3628c3798d72a58cb94988a36e95a0ad7584aab5ba5861f43389312d53328d3617f250dd39c3d522950512e52c953115265b75a64c475ac42f66234ca352c6e33211ba26c9a9523e97cc6394a94c8e546c83a670616218c318b128db5520f2b18cc1c2e488d14c69799931145989c4199baa9898a91314a89712b313193d65ac5a70d)
(k 7 5 11 0xad136d30735698c15a7346cc625b3512111356cb66b3725b0dbddb43994e4c536294d31cc8489b5298d0a0cc6311a4b66a7356d4c99850e7f254c80eeb53890c92925a282564ab599837a16a6634081ae6a890794cab4e6eb113698a7112a58c88f11b13808a526c5a8e6112b51ce862262699758a523dba10a90a541a64f4a8734787d44d46dd0a35c89911edd4351a11b4aafc9969b956305))))
(br 94
(br 105
(k 8 5 15 0x8283864a7120ac9838969ba3849d93bb09f5311319d99ce28f88ad44a84ac1d6a6109e4788f3bc415924c9353ac36b864a4f5a894c947145d2c24a3de32a89c60a46447c95c2434779f4929259887d4360e759c454e36aeb76223bc8d90f46e22dd52a1445a663747093b2543df221632464428e2810e1929191075ac94e226e4653177ad5128f888f91ba7c87d20e769c56a8f1c26e9f28586aa42d4f6274d623699308e1222712641c482a5636b113ab9428751c4ad911b59ac709725b548990b988844bb436912e1089c95caf9478ed4caa4c6132852e43860e0fb11758997caa516bf14a27475c145cb841f4be4ccf75c853d72f782c650a314b117f0d28e35962b9172731624cc7bac5728588889b842e5c289a223141ae22b98ca95fa0e6184cac51027d2253297)
(br 77
(k 8 5 13 0xa39029712e2d47225d0210aa95f8a987a2c46880b85531b10a4b884c968e7c8b08eeb51531b1164c8a942a0622eb088a5c4a48127c268e23c1ed1f3f11141e768b7b89bc3c25c5692988c268eeb071214ca26485409113ae1e4446e94a852a51ef731d0c528f92788f4e870c6ceb548eb14ae14284591175aa57e41c4a90a1dc4360e8f38bb48c842d4e361ef0786883bdd1f115a8529da9d10286a1470ab52e25c528cc45832ab4814b912236ef52d4cb38a50ad4b94b3b4589709786d35deed21a449d621a8b2d275d4e024ec45d4c40a5ceb1d6a9a964b1110f568659291e4953a40454a2c3bd5a9786be4a62b43898476ad4369d63ad6a5290d7c871206ba8520e564895a880a4a81758bd88586c1ceb76901434817088f7caa44350a286e10ed2c52a2c5df0d56a5cc733)
(k 8 5 11 0x2b50521e0635cbf45cc3e2627418d0a18c568e24354c1c568992b4c69799bb4408731f29109799ae43e522429114bd4d5a0fa851f22b44ce0e8531db48382e4fa1cceaad4bd4d52e108d5a8c58d8630e28da14ad0e2568c57c81f56a8188aa51608da15622a6879c553111471534bcce22267358dab4e6eb1c239854931399c5fa14b111c31918a54c76c6e3231480c6447131f21f2473d9cd0a192f90657087388a14a909a7c898cd4e238471429536d18a38952194629e4e63850d9f8799993d5aa7)))
(br 100
(br 81
(k 7 5 12 0x1da2758ab50ed75ab4424f727313aca021ea19dda424d383ad5020caa704f5a84696471569ed170d06ec84279214950d9fcec4e899a6e1a7758892a269d2b30d1139b9393161a8b56be43f63623719375da18aa53ae220e32944d1915a7ec448c82d65325839ba81101708d351c6ea9ed71b9f875c448dbb4dd9091144df22d4446761db3b9f8c5488b5315a70715a7abe462b761aa9)
(k 8 5 14 0x22c87a6c1c44461aa95684ebad7e13a92b84ed1c28391b11e4f14b1175aa476bbc2a51e3b484c953af909e10f33ad51222df30d4d862c847587c95375aa49e294eb778ef2a6eb088c355af945a6ccb29ccc2b4096ed7590d7caa5163f4ad15aa953875ce597130e23b90d3bd6a2a6f92a70f054c4df23b456be61e771fa3e5521111e64b2111398c3487be55a8b5f90d21af716a778cb09ead9887aab444cf556c3df28b539cc465da4090d09f054a890a648689990a544a87938ac43e98a1f27d7a919484f976838c1e1aa94d840c3488bbc465da2963e9b61acb03b67e6d869f2b1196274ef529f2c51112d8711b6624caa54ed3))
(br 112
(br 105
(k 8 5 11 0x10d14a9521e3b484d14479258788f8cd4d1b7291b09542c34729242561a63589211318d91f0f23622687be51ee5252225298788988bb446826a3483ccd0b0d54afc538994e883bd68a94840afc5fa3d074a93f142ed11b14e8f9f92912952c860ef5548811da54a3c10307388ed2367b10307508a52269d4dd1b3ea8c46546a772ad428c959a8529f4659469d1127ba560a1b45fcb55216aa2c1c12f6dad84f089a3d263615b9ca5b6189c1446e62a783dcd57e83bf440a0e4b8a318d4a4fc28d4b3309783d4eba0de28d47459f53a51c4b92951cfc3e939318daa596c65ca2669715b25b354ba7442ab24451619cae13b3599a8c20512a714e5188d42aa61ab9)
(br 81
(k 8 5 12 0x8dcfc0e689729134a5f2a11ca970a577844e6e8690d9f98df2b12723e519a58b51125ab9636133839124f1134a55af91ee3e68a25d4b94a262263625e22ef3980d2b59a844d1c448695acd49ee5226f90e516b35296364a4f989bbd3a15c7352c9fc441ece527a5c9f8ad4fc9accdf2a786b145285713a2154a8397d6a14a6303dd2f2d88b141ec812c4a5a364fe67358ca22ed7783aa9452a0e25d5b2526aed14a428852b66afd548a5a244e456bdd4a3d9131b12e25d5a44c4c40a8a1ec99a978392c1c348ea41d3f4b5da5284bc950227e7b2941c662a125a979a8a5097a3879529f50b197284fe0b072c4838ef444f68527e4fcf655d3f18e8e99a5e1ab9)
(k 8 5 13 0x10d29410d32be4e2ad14a2150f3d9fa06539c3ca556ae4999da444e583876a05321030f2374744c216a73310f83be54254d072a66b21a2056a10d2a99172173410a35383a15522233312e3e61e3b67f290e589c6c0d66399ae42432911ab931851e32e53e627392268d87ca1a432e8b92324c6aee5296f915754c368e1fa4c4e71b24a89c3454899a1a8ca5cd6b99a93341c25b0f3988512e7332892cb50799c848d96927b0799c36235356afc878b50a97ed1d0f4593f43e86236b5045c1ced40aa442885409630d9989710da394e87a2c5a8ad42c6c538814ddee52d0f7cd0c29d022b53a13aad7c853ab61b3362a6c449620a19a93ca5102436273f0baad4593310d22e665306ba990915977d4e6673035d4ce60d7139f888b14ef15b0d99ae52ecb)))
(br 118
(k 8 5 12 0xa90ca81232a12722055277840bbd3289152484a545852c6446e62215bb1177a6c0b66d3be3643440b75462154aa7050a5e26255de3d54d446421ba374e289d661a08cb4d42e5232ef528a19cc43446c4d1697129445f2236e58c88da8ddea556888a324650af744ca1933869137c9cc7b827be43e9319ea330d69a9c8991914b1b7791b4843e5de3dcef3bd64205a6779f61aa358b2c7c899bad362b52116a811075486544d5a9d0ad888a990888aa6270d4589521ea109d9289594894bacf989a22a96984ceae9fbac4d9a69d08569c3562bf09712eef6587e93f8cb941031923711b6bbd461cc119ae9948ca9452a05de12f1315aef72a8d62b9)
(k 8 5 10 0x2d45fa5c5a8bf758f74bd0c2fdd63745fbae867305aa04e265932d309a87539bdd96898dd1ba815189d28c1c60e26cfa9504ed46cb3eb75a70d1499691b44d7e25483852a8e5ab912a25e0ebf69b948991394879116a11119e89ca2d4e6514e65854a65a68114e839469d6293d3d49cb4c888a8c860a1ea4fdba81948f515b094441ba8153d5e6e4b46ec446ea061aa312e1029709731d0c72c4c44d11569cdd60e2e569afd62f9))))))
(br 117
(br 118
(br 89
(br 141
(k 6 5 9 0x8cc242645ae6ac916b4daf612232e582cdc242f754a76485135ec3c286628c96bb3a42137659133d29b199a93509542cf428edf198284f50b050cb56d9335485ead3)
(k 8 5 12 0x2161282c4d07192659074250550cf42f60e64c94849098f94932e0ef508fc25ee1474142626dd056a66267c91f25a82c4c2f4bba58f95fd0ce2214f517e2fdcb0754925133430a165835be47ca253313699cc2ee122048fa6b09308a53e5131cb0511f5e80fe8ed3899135dc26c244d0523e4a9bb091477c892be6d2655f90914a48612f71f26e8f91cb0544c4c44da73d0f758872bdd4b19659633950f0c98ac4cf71765ec241cb1322643c8ac4dca637c9493951910f5e84c56b354c98e127356cdc2d4ee0c2910eea99f85aa6d7a0cad32328384fe0ea915538ad69290b254641c415424f52b49484888a32bb3d89883cfc2ed03498ca95964dc82d2d0716a52576bf2426e9ee2fd055aa6c8389fb264a4fdea44dbaa921288a6e2b72587892abaf91f2bf89b4d3329))
(br 105
(k 6 5 8 0x152a31137cb2c446327a88cc148ca12a372ad44e490be4485eaa904aa84b4aa5f3134cafc44a2222444a66261529716a4266e4a6229909bb75254cc3d7e49494c3c98c6c0cb254ca2d36bd)
(k 8 5 12 0xa922c2b6427cccc274389eab17c856c4c94c1d52a314222250c654a46428e12c91929508d4652ee528623626f9568375ea731139b8a326d151471364be562cb03b9cc9d09956a2c1cd5a2653a2b439a761ef91157ca0e282731413995e1ea9a1890c2472c1e6628b7b21f35142479ec235321cd6222a4ea2c15d1a589cd5af9116494ad13a4ca2df2a989afc6e8a3478b52fe522fc988bf54d15ca2a477153378791926e4de628ca34568b15fbe45fa52264662b44cafdf2a989aec5688b4c9311139bab41de27059a8b515af954843e0e711296eaa576204ad08540d24279ec5f96a21ebb214ca43c4c90f42b750263236568ad838f792ccd36bd)))
(br 124
(br 94
(k 7 5 11 0x2fc4a9a6c118a69a9489877accde34c69a6d4a24b3d264879a631a6d82394394795985d31c2459c4d5a4c4989626f0c2a50b392b06526515217eb14a8698d39eacd8211211144ccb25598b3089254df1382d853243c9287131afc92884a4b5345b255a731122266f5f9829d)
(k 8 5 11 0x2ec8a913569136288f44d82a10a3929663045da343067ac589c142b6865d8c12ee830f20a494891399491d40cf62622699226a362888cf49ec4c09d9ec4cfaa312a88a1e9b60b4c395424445d97f353955a43dea4c43952a98afc32d42304609cc37b2d2b3d21e2fd3a454658735fcd66ead0b35f8732cc4d966c187bd61247c3946593b3d89b4e66b1182a0a4a26d254551e167090bf9fc960a116a32830f7a844e4aa32fd8a17ec1116a34e8899432cd138aa2c1215063e8b8acec8ea4a43c9ea2aa0c4d16730519de1226cfa8f03cc9443d16c584862a2ca389a755ac9))
(br 100
(br 130
(k 7 5 12 0x92b4c5184e9cd7e8b04a64ad34d82744ec95a69b5aaf422c995f85aa167e4a4910734caf6922d41378ddad22dd22604ac4d7b615ac048784a9cd7f259a89704f25e8f290854588b265030f20221537b5c6d3625c528459355aa8caf6f14a4de1213d6af78c887a043ec4c948a329295426273d252879091222156b498dbd48489b25244a8d6b190e24a84da48c10e6715ec95a6b3)
(k 8 5 15 0x17f0122a7b943132d308f4a411e949c56a4ca8e0f3f7a89924a7311b99a6c9b93f928714fd6aa380aa40811cd2e236a94dad6021364bad4398974dab612ef20e0e701212ad5f86e9825ac24a991b99c0536bd22a34c4c9a70f13f87c6c27e994960f297a8bf1ba0e24b9b4174e2a95a8995e9cc5a84950a9b2664969644e6e995ea060225ca589777a0452e7f35094a6d821029b80af4509321028da6d19142ef42b745e9193bd4539877cf636ad84acc569254a8ad34c34e4a6ea43291ee4d5015f9a71b59931454568554e2b51461f5a7259fa3c8dbdc3dd1e17f1d9fc055226c94acc26c35bdd6ad315a5aa5dde34c4955243d255a8b584a6c54afc5aa7e2d6ba6e994698d34d889967095fc6c34d291a657599015f9cd7b11))
(br 94
(br 130
(k 8 5 11 0x9d095b0c4c3e92b072c4408e94693a102850ae7b1022764ad34c8d3444990f7070d324532dd10a4b94339ba562bf18a1da8612e99838e612ab531626bb04340899215761123ba960e40636294f72827bca44c90a1c5628112e7b94e861117bdac215169d16a5acc545ca4112a54c89d5ad4c16a3d984c1528c14ec95a69b11628b115a94b1cd32584a2afc52b94429327717e52d32719a894c1c2fe370109794c94206a64a57625c5aaee0e0bfa9a16363f13d4296a10b252d6961770f379dd362540a2dfdca9913f4cafdba1be7b132221bd822649517e7338c95a6b3)
(k 8 5 12 0x4c4176e994cb4aea1226d0994b744f60e41c5ac045ac96b62168609b928b580d4d762151b20e71085849761ef1b5aa6d670f1434cca63dc4265aef5984a9524d89b94c3c77936dd4090f514568ad22bbce69716609299d36b35a9524cc9c92eb309fd0d36b53288b087c95169b16a44e82a94085a9138d913226a2cd4e68d11525c8da1566263355aa6e1209b928732bc3c10a5ad4d362a755505531b80afc4d9822646096f4cc6e62236851327317e4c5294dad48e8b59e8b514a4256a9b94c1dba09fa6cb34c94a2ab0716a54afc989692a5ee9b38ca64ad3))
(k 7 5 12 0x3046589930aa70917654c84c4d7e2ec6eafe6a05aa75d241d2abf69b947a825da6e9196f52684bc4dba222a3214fa3a41b49a9a6bf8991b17e33c4ed6950e21399a929aec4da64d84d627395fb748d936f54c8e94f432cfaf5132749ea1a73d65a5612b3)))))
(br 105
(br 118
(br 137
(br 93
(k 7 5 12 0xb58c87b2667b1b12a1bb4558cd44c84a9ce5b4910a47847cb52a545493e826563513291b8caf45e94a54458d252ae51622c57a09742af446d2ab1058a567a5fa65670923225519728a55ebf4588b15f9096e892aa4152849cd3245597294abe4085599533d5e8955b4a4c142fd2a2feda2929582acd630d)
(k 8 5 13 0x2927110a46c32da5ca25c7e9904287d2168b6f4cc9ef90898a842c6d4982a949aa4a46c99399254293143420acb4b947614489ac6c858c9051522047c9cd96950e61431b8c88d9ec30be4ca859eb24828a9236b35193d28c4fe2a20546f923651a1a455f214942949abc2421b1b42c167a525058cacd96b12364de7a13273a489928c4f77858a9c4f532b37289510288a2439a921c5498c88109939a267ab3829310539476f2a6c2710654f54eb186ad41f50d4ce7a7e88ac6c40a154a4955d3946e9337c9844c4e63e66e416362527b27e96c6dba194fb3d2221ee12894c84a8fa4ca2c3e9ed2ebd088a3cb623c86ac47e88f7ca845aa1b3f1424caccf62a44a9424ebf4509024e8fd9ba6516bf))
(br 135
(k 8 5 13 0xa921ab31d2c712a14a132a5436e64b59850c54b35fa2c5a87113b255e8f90a542a7516598f52931914a709ef25638e986a6c4e8494cab327458dad8e3a452ab6b32fc3e57e9d1fa2547bacd4ac7458598fd2fd02b5cdc2f49e9d2d63dd193d8fd0f6a55987bdad52c74dd0c10a8b5a84aa1ab50f93de6e86af44ca1a4357a8b4d85b07b4cee77b266adcfc7c93a99a2d7e4642d838c4474a6536a92b67cac58e46429dfb370e9458863d666c7435673b0a510b3f5a84ce322161abd4d9192c4529d22a26d12b3347aa58e3f4415d33d2aa9f8bd3f61319014f812650b05133359ebd409bada66bd42c35671b136252812373f485d24ce4a2c4bd17afd8c874ccc1ec58ace9a2c53d10a9b82c6e1abb)
(br 123
(k 8 5 13 0x10b4b10a3d93f48b24bd03d5196496226d7a814b8cb28a17b453c91f5d08b2ce6e2f4b163c66860b3589fb19a5c242ce8631e4a2f42c58ecb16627a9b5ed0e330518e32c65cfe323e49711e63aa64a232c72144650239838b2d8eb11de90ad42254a0e67b598a2a152146536bd1f20e2b545aa68614a9b10263ac44f5de0989b51eef2a5d2b5097a287d1de478a938a6e4abd9dc4452d4e185335988b1524598f3b51816a9b5487d0fa9b16a42aa667115e8495de9b18e8d09ca8c13932acd4761658b307965be5373314629c7d1115386331d4665b08a3a78cb081659e47489d1e596ef4dced630d)
(k 7 5 11 0x19207d428f2cb5889b5e8bd0bd8aad4a30bd8a8731426342accce232b163c2444a7a4653d6484ea6c448895299c1954b195ebf4254a95a8b3658b308147d84276b54dc44136b342ccd7a2149d83d99cca950da4ed0aa7079152951d2679da6c2d4e23e9558e89b0be7d0fab399a8d630d))))
(br 124
(br 137
(k 8 5 14 0xc128472a8c096a550acc5983eb1ca9319ac6284aacc70a8e1a28d3a0fa3bd43610a56294212d3b3d63ccc2958a29486b8582a71523142158a08f9fcf4ef609954e394215bb5106342894a5582374734ccf44ca256614e3399423afc59853b06c25f8cc294c5518a15f8bd868a11420bcfaa56398d162c43285958a8c4f61ab314a28e1a4ea2cf75b17a13986b05920a18ea2d4a1ed4114e097afd154b3d7e911142a529c295421ed129917a2c2b317a8b63cccaa8c757d6325728529ed411fb256ececaa87d27b099b81f61a26a82cf54e95609920224de3ecf58e0a19eb1e66e50429f66631c22d8f3d07d9eb05c3155285653d86a548aa94dd58b2c5e8bd4488d166bd86846aa42355220a895284a9cd63450a56585ed844252b3d4cca5ca2a4b10b10caa5599bdbabb)
(br 131
(k 8 5 12 0x3dd2d4743754a44462c75029917a1ef0f40c242f6921c490a768e17ac57ba2c2c57e0a547902990bd2c49f094d87e9ee4f1ea62a8c2a5c2bf45d6cbb27e0cb7a9ba4f11f09a988b1bb55196732aa4a9616e93e8a0c53049e7d26456cbe4aa2d3a3d4bd2a62f4c14ea945e9965268a990b12cc8b86d3c7298a6e8a32c61b098e83f52ab32a41ec9a6eac43d87d1ee7e0bd295c29ba9a3c588a98a9de566bd09525ac6b264c345649e7e8a5358a5136b12fc962fc1f67e304bd27a6c7e9d92d2c4a5365d81768faab944e84ab0494b2d4af590832e7ac5888a9af5690a90a927af5365da3c285165182c496f74da764a196b115356d7b112227ab261b33)
(br 123
(k 8 5 11 0x13b4cd750918a8e852af44f6824d45294e54cf686c588bbc22277a95fa2c5ba444878a988a9c22c54a6d32a0a862874188a958b311825883d9294dac57a29431d626114a0e6b326d624b2534307d5884e9f453cfac790cee0a1368f23a9eb146395259863ceec228a458a963cec638309633b10a713293d36bd88c9425432cbcab28b9db154e59845a8d5222c4dc4464d2c26c459373388aa57a27219695aaccc28e7613b25a9d0229d4b13b3329d844e8b3338793ed3c1f58232eb225e2223437a12274a2204fac1a589fb04cb09e4d5de5799a6d630d)
(k 7 5 11 0x11ec918e09d53bd5322651139453bd50dad864a9c0bd2bdbca752a666f5d17a13aa70a74e4fa9b25ac912d60a65eb411fa2435d0c52f5129b0b1538848a5aec4533316e89d1922754a7d4242a57e1674152a65eb43053a6d825d8869152727d6496611e2153aa712a9b52b05eb33))))
(br 112
(br 123
(k 8 5 12 0x2cdeb5331c4f52d43d722f58e31dea12ebd28e322cc8c9fab910a59af60e8b23224abda28712ce524442f64a495eb0f63a6c4a85e9cd663d58e2f4b3212c7ad9372a48ca4a3daf454838c6494c957b3f2cc88a32305ea0a0c954b0f445fac74d8bd232c71215294e598fd21572223250b988c657a4f0a92156a254b35e883c14445195ea15725f45d0c5986f525722ce6231c59c1dea162a4b1c4d5670911e2f57307928b907d5ab0414b2560b1c9aaa62e45c9f52583af6334b)
(k 8 5 14 0xa089687b39accbba4c6c2672da4ae45e8a72c895172e5a4c343da364589ba66a55d8a72ec2354625d3a8b8681bcfab907b5d8de9b933282acc543daee36a51169b87d8d8a120b2522d7295598928fac146c8b63cf4868f6416362557a0858d88b72d1c22d2a9ccd542bf149929255e9338685bc45b966aa15fc3c4587b296a9a2d7220452d46b98686f1ec3297249536a55e9052668b086a6d4199dac173259985261b331fd2d670704a552b58a85aa535b908a2acc22c45aa57e2df3f4956ae524a0929f44ead537472785ad1e8b210952a45fd65170da58cb2a4e54945b56a0a94da76aa94c849492964c36662362651b90a6c5a84e93542a2c42d254ec11ca46d42236812368f1364fe369954afc99810eb7251364556d4accd4a2948f54b1e1ef5))
(br 100
(br 122
(k 7 5 12 0x2cc4694b5a8a360c34116c153898a9418b318d932a75492512547aa58e1344cc60d6e4ac74345383067aa799c6d670f0d6948cb4a5662a61b07042c6d6646e1aef2a654e3a3058e2d45ab0460cee1a27e22c9560a9cc721204d42a0532495094e582b38789490da5ace0f05)
(k 8 5 11 0x2a43daf432e52b30c588cc4459962cc52b2c8b828639c425ab559b2e662f45e8429c566fd18e2cd6342429d665118e599f6a705a5c645a9164f59629cb332c2a5664ba2e222cc27562cb13a5ab042cd6a464cb5391705a5851d84c716a7b2c27e8a714f3d88a2c6088b152b551dcc3d862cc516531821945ac46c2182a716a6f9eb2e770d12e3163614a6292c2364da328559a85fa14e26d6b3109b5a89d58b2e1a23cbd14ec527a4658efd16a2773f53c3414a5acf51225ca76290d0a714eb586d845a83da3d8a23c5ac34fb3d16a2d54e899dbdc62859a15fa2cca918a2a67ea786c6e22ef))
(br 94
(k 8 5 12 0x4648ca9425cd62653f25cf605447d42c2532b32824e61a2248584a6e36ef1661f442ae45cb1cb58215723893ea6b3458ada327110d5fed6adc95360e6b325d5b15221572638aedad668b2322b26d0c13e96c719282dc96da9ba1842ae47b11622ee6c714a1c427e99d6d1260ad61a31cb4bbc484ada3d0d026a3eb73f3e9291ece24f92a6e76f72125260e42454d17078c88ca94c72ccab9ec599728b21a116b992cb4868b98c8639b458ae461929f43e84292aa5459290a55ca328b5985aa3c88d1446697294dd0c5a89512152a2c58830c854ac71164854a10a86d6e229b92cedef05)
(k 7 5 11 0xa77298e31c6e8e596acccb6127e63c645389b21253a042728537a969217e2154f3d7287125a95132bf6393d1669b2061b0f04cace27071728389b0dd8cb2c29c7d8c84b2e64b4b5993b2774f4658e29c539cc8c9ec9292537a6c3786e98c5b5393626ee6204c7a7cee1af7))))))
(br 137
(br 93
(br 118
(k 8 5 13 0xbf0cb58c642e60ae10fd5293210570ae52e46484b856a12ab1102995fd2417efd5688c9c50558884ad4264759b9faad70cd42161e2c57e1ba5fcec5b40cd334547972b59f8172e15fcd5faa90e12a482d7d6a2a68a385058d89710238612b50a95a8b58c9fa3851984db4185fb05a4856b84fd1fb059aaf42367e1725faa65a2e6322cc4b9664b0e159afc3888dcfd5a25d7b198480de52b85728ca5c25d72bf7e8444fa4baf48da94589fa95037a941667ecb53f3ed25c2b982b9416273468399532956894ab4514e6b15f929425baf910f5a9ba3e53127e1de122fc5f9deda82ac51a08b87afcdd5489a8ad4bc3c87a2211b3f58c15c30d)
(k 8 5 12 0x989094b89aad602212fd82844ad457e7e3baa45a92f0705b9f8b55292d08159a5dfb0574af42656a5f85ecd4868999e8bd9acde122942948d5c837a12e544c145ca0a24ab94442e58ea511249573059e8b917284875446662a73587c355a97075282505099bcd4379474bb9459a8e4dd555a63e4c525a9c355a4cc45a4a31e833111b9a833c34ea1d5cab3045c351b1554afdfae104ac260a14ac510d808a544a656110d2951aad18e868a508d84cf58a29513051522a5ca6288b27f251354593584c3c94d055abf70856c24b115a495520ad63d054a589bdbaf9))
(br 101
(k 7 5 10 0xb342462a9c63c146388aa86672d166304b363ba429d4214e6f829054dd164154615b0926696c649fa0a4de12e14b84bcfc5ccb4708972b6330912e3857214ab90e14666eb38dc15ca097afb2409d4aa5d5ae11c26ec161aed27e0e2ad15b334b840b8425c40a9dc30516623676c9212dd5185062a396131f11a0c1a0c5462c25c3053758ef9)
(br 81
(k 8 5 12 0x32427b099b92e2d45ac6c46d6a6396c97435de46c9fa6e4bc3456acc415ca0ad2ab261ac113750845b960ab912ec77eb849d884b1c8698a21ac121b5f45b860a315ba4fd0964be4729de2a54a1df3f709351524f052a2ca19fbbc8e394a9232b110552a2ebe394b111f729ed2e55c409533f0b5328f9464e2524f922b0d9da2c1ddf228553731c221a8b2c5f20ad9fbe421b3f56d7d525b27e1c4897c856aa61a3da5d92ed)
(br 118
(k 8 5 11 0x434e6a91fab91fa7b2664fc9986eaa4d681435921fb335ccec5e8b52b484af61a27afd5c82a502431f215aef869733327e569334357a5c9ae769716a3e43855b0d64856b247c8ad8697a5cced2e2650721b570d33b5f8c91930d2e464856b261a2f57297222549052a61abf9f8bf14e4b14e7c8cb3b0c954ca4526c2325530d1fa3f4f61c57ab987a2c3f47e90ac93382167ac905aaf6df09116554b0c5573052325a88ca8572e51c254870b255b0d9b8c92d48b232868a72aaa8dbe6a732329a90d4d486a7e3da2d7a8513564aa61f1b)
(k 8 5 13 0x13514ec1232c71fa5f8732fc8cba516405331fa8b4b837a9c556365cbf4278de879194fd0f4587ea2d2ee982af463925a993312ec746d422b61a24a2131f63a5e22c91923f4f6294429bd8e1830d17a72c3c132394fb3d0de9b915a0937aba1ead2184bb2666c79d9052845faf44ee7a12ead868ad63bbd16f91925c8c1638f655c3f572435924b1df3f095869f2395322f60e24b2d27e9541dfa3e47e97a3f5930d56a5c839f216ba09570c125d6eaa9512a5ae670d7eafd16434ad404a08bd50592fd149292c923e524fa4ca842a592ad7ecdc037ab54229305293414a9cc5052b1513396a82a97eafe36e1)))))
(br 101
(br 123
(br 100
(k 7 5 10 0x3e490a1a40494c3494a056a972a64f490b1511779113d8309dd6218b0d15a62be48b539cc2b54a0713ac64609dc8b868ad10288d0c8d03c95b0d45b15f2a320225c84ab61a41456936364044292f0520b11a184b94bc5ca5010a59b94994d0c3094ba9c6e3212a7a9193d502970509847376d0c1029746e3b01237110964d48baf91d12af94b8918dc35deb3)
(k 8 5 12 0x26f4314e4796c7a8dda19cc9a8e6264dd4ed470d0e62343ea9546c726e464368a36e91e86b313d41d422cd076e845b14a30636088559d0e0a1bd070a551846946a10a34dc9687050a52054624a48525ae99686dd58be42160a8d90541ce24ddde212dd5684bcb47787289b86ceebe3bd2ea321a18e3646ddeb3137429494860a2bf5d88d0d6a242b5414396322d51e464ef238dd2e442ad6be1deb94ba8c2232d243433742160aa18cacd4a3e49b9f263888ad4222b54798482a32852d98c21add109a1be51e7327609b86b75f2465de3bee6294f91f33321a50df22f9df732da8c5191b10546686a350acd62ed))
(k 8 5 13 0x212ed172849922cd0d769f24650d3e54733212395da28c76acc8aa1aad7c89d1030943429452c65722b6121727986b84568731727984bb412a56b261af999a5ca1a0210d99ae4a57090976884bb63223b19163091163161222aa596be542c7080a951622456acc4ec644ce3208b52c65670150851c3415e329fa84acad5da1339d90152e7eb3133599cd931b16612eed1663b4f910d76c649ea3a58b30bb51be45881cab996aee32ed9f85984bca494c35eae1192f9058a8c5db9437acca49cb2d8c8c91ca86c64869c212d5293aaeb9464c36324fa584667ee1059b85921722b566e18cc34f94bbb66707))
(br 141
(br 89
(br 119
(k 8 5 12 0x15b53c1bccf090ce7b8228a5369394cc7cf79bad4435094c8a3295720a5378fa855e872bf4b15087b831a1a7bcdccebd5abb4728e54c9015c8bd0a3a5cfca5bdd6ae10ce3590915301b9863d2dc23d4a5b747a92d1ea858ec042f4b54cc34aaa6e465dafd30865116731013dcfc4594180bdc29cad404fd549013b50a2a44049e406828bb99bc849fa425c2246b60676b7bcde7a47c8fa2c2027b39852a7f0153899215ee4717a2f42649586bde72122e1548fd132a99dcde22c9)
(k 8 5 12 0x14f3526617e85415fa16abb0634292d5d9fb0574af43f54e21aa79990982b24415356e87ecfc10ac97acd67a14f3f27e2ed620f6a74cd7b090eef58c8b09ecac97a375626314f190c7aa8c73194d415769b09964aa61aed1424c93726c43e6aa7609375c8505cb192d4609014c89914e31a14ca22ca4a9c29e32fd3c84a88090c92855ac157a232bd21e0da635ec845c84ca157b0d28443d4b021c3cc6855ead5da2a74b0794c9492666e3b43b66efd5ca849b95240696b570851ab487c445ac14133115693429cb58295352eaa375499493514616a8523c154b1908295b9adae6e2a699131a9c0696e10ad9a8a5a9812da5bd692e18094f16a56c762212176aa74d86aa40ccc215a7ad26a643486aa73d20b498790d07570a0a86876ab66b6b9bbf592f7))
(k 7 5 10 0x17f0d1091325adb4fd82ba4182a6c35c2295db331921417090d648b53243cb954a8b2f8c71826390d31dda31d9319098ae442b94bee12d8c139460b1c504a545b24a095223482943412658ee19b829666c115207d72c05724544ccdd8aa1080d047aa134b9f9eeb5086aa5ba3dc455bab114a472122d61b4b5cbb5dea3))
(k 8 5 12 0x8cc352ee93e45c886d2c5e891444b186a5e3223c8d1ca9faa48c9091631986d2c46566975a89294994acc1f55288c342ce7e24aa9728a9293550be214b39dc661ab15fbb42d6a6838bd0bd6091539856afe6b0d0ad86be5c204ca6c77a4af45255af9212c70a952632236da475f225c2549eb12d6130d0a9838b12b454c35f2730718c87ea3286af5160eb0d848c743449652692324261ab15f8a4a1a5ccec43533095aacddb0f)))))))
(br 118
(br 105
(br 141
(k 8 5 11 0x8a91f35151b09512891a2148c94562232b15064b3f0b35e8bd2cdca14e47592cb0febd9fbf43d44356a5386ea8c58a4a8ca15673f82bac589ca27ebb6e9d213da8a1453b246e966166650b3a7ce50ab18689a8450bd329ed0ab32edfa10a54cfc2d50d132a99faec1d33f20c52a6e66c70f62ee4264827a615dc8532b37ac3c0e28d5a89b2cd9626c3f9ec42967655e84f5969529a6e8a9268cb3ca6c6e90aa7588c90f6910cb5287fa08649fcf74b142228c93da1425450662894d87121422419512a5254fe7b59af5fa1368f10a3749ed3536b51323dacc11b394796654c35eaef)
(br 135
(k 7 5 9 0xb577a3c52b1c2a58e5056b210a56392931df62c442be66edd0b177c6463a324649ea3b372928e93d94a044a67a8cb1d664f45ec6576fd1de948a95f9215d87b475371ea81598a9638b33bc3294e4a6822ccf72114390a52bb5285fa7482b1c2d6320bf46966858ec3562e9)
(k 8 5 15 0x32cbd0ef6585758e6551ac44598e56c5acc419563259fc44486729292529a92cfe8a53ccb1f258c958e3f45e8ef2b8a52a58f650cb9fd044fd8e1c596b18c8b10f95e87d58c9431d62cb86845892a3d8f5f2fc23d4a112c721abf548cb5a8cb07d5197f0d58cfe223f431e4a8f0b165c348a84348954b1d1e1ee58a5c63890ac5eea977c466efb11624abb598f94843e8f994a059625c8b7b890be48a88532ad4bd17a32d768b065ca5f232c7cbf66eb31f2176bd2cdfb6f3f8e917654d84152a790a245e9fa74827becb165a7474888a8c64b2c0bb58b2e435917a588bd146b1929f4538816597a53b08e944c367e0fa266227e87d0fb113f4f6bd086ba56aa72227e93f3a61ab37787b14f110f65861acb2f43e6669b8b54667ebb4793f0b390a7e9908113342c35624850524af94c88691f3f242f954c457f13)))
(br 89
(br 135
(k 8 5 13 0x693e4465630d162b90b917244c15d2224a1c643e4ce65112284f6b97e8bb2a2a957c54be43f87f3d8710f67f5e8a4ba44b9c562b983c4c141a4c1e5223a5e8e50e554c7448c65630786bac5a8dd459119c93921b073f4c23a50d10d309719ead426e0add428a93f458cd44d8ca6e822c493da661a1619cd2d597a9843d9fa3f4508faad1ea7e8ef3f4c28ba590d3d44855ab55491d2d5191faef4850b3d6482553264ac4648a95356232442ac5eb3363841a541533f7487f07f7e984f6a521a7784a9fcf638ac5722831d1721731d3d5535113958c644095a7a97a2b53958cd42c4a1a64419bb3d7ac8441c610c27b4c8832e42e60a6ecd4375231958c35771b)
(br 131
(k 8 5 12 0xb91facb08cc352ea3bac3f52f4f0b5728a12e696434b16592917b0d7592916ab98bb5ce1b1ba79fc8690d9988ca8cc97e9292330d759051415c8712e57b1919232c214c6b18cc36371f21a0ea30d057249541435920c9a0ccdfa4a4c90a54187e9494b2f57341142294bd0e2654189786972b18c8cb4a4b914b75c74192eb489464bac464bf447452e36b164aa63e46c3d83dd2d62b90ca1427b5c97ab521a475d64143f64a0fd2e36c910d65a5cff3f24a12eb12833f99858c5454cfdd64ccf9099505d73f948496aa8cac447442ac5528cbae1abf)
(k 8 5 11 0xc78c992fd11d23a975a8122f94bccd930d143286cb4450d7cbac1194f50b371924650b3f8285487f4756a3a4c71d2b96e8992424f15aa906e9ed326164c345498e21452cc28b296b95094118e31d067b048d2cf73d64bf5df1b1166e84bab44f6971b64892d2c58a1a2c4de59436ac66e4d63f1b096912e99a9111462ec27a8d071b8ccfe0a07f65d2c1528b6eaec28d922ed7f150a345997337c8a32ec4fe830510a26f1f4fd164747b0f67f5ca849906f8292ebd04499ccb27a9ba2ca34083094628d073f0de1ed16ef8db25fb13)))
(br 81
(br 99
(k 6 5 10 0x1630520a8690520b418fc6c295150f92261b751f28a92544515bad7c222a94689aac49f4f4782355b15222a910a328658898c495154448abd486c6562232b1233115497e7efb)
(k 8 5 13 0xa50184e2eb8ec349084f60f1d5091d868632324f52b9418e3e4889fb9636ad2320e2b56e81961add08acfe1afb21a27f133ddba817cac43945488cb960b3f8988cac46ebe49f882ac61a1367f40b94a7a7e1f48f4688ea970d2522c61a2c43aba4be5691f3f5a8a7c34408813e892d150d14f41c6d633f6eaa60ebb01ee7efb568236839c4975a93ab1089cc63a44c44cfb38a327b07f7dc555a8b868652141ee65115659c51b0d13a2841f725219c50a8104bc4c22b359fbee1a1f62c33589c3516ad7c892cfc15b2586be492941948f927e46ac61b07038ca60eeb0fd8f8389ee8520eb54787ca42ad86c4c7e9ee216423f444cb6504a1a587aad507079f8f705aac6330786c6d52c920e7eaa241e2244d1b3dcfba083ddbb132b907232fb0fb8c8797ecc42271d7ea05ca1bb151f6226fb9ab9562b9))
(br 93
(br 137
(k 7 5 10 0x25c3954b053e48283e552831ba7cdbd7a8f1d23e52d7e8f983c3c56972394f9072a960a45472c1d6b5f3f8a927aa7122ad0fa1f2fd568f9484f6a5107469211f286a355a998787cab4811f30d5fa2c468b98c8b55e86ed14b910f2f8dd4088d2c456a371d47972b5548dd1ba2a50f242bfb0a3c6e9115fc35f217f352368d23672c660b3f)
(k 8 5 12 0x17e12f1909b8685cb9454a4a216330d58afe660ca5c89912524b67466666786ac4163192331b4793c728e522a1b636955891b528b10b972a96321295fa6458a3ca085aa3c2d6330d58ccca58e9544589c5ba3a48d0e247ac6331b54cfd070720e1625e82661b1d54c1e7e08da894d90a6ab11ea6eb1c464fa23c9911d465630754cfe361ba0ad58b76431b26e3747ac863683a18f915a0b1a8a35530d046aa48cac61b3f0a95282367f0738883a1a8d4ac6c7c97241c8c9d279868a9318565531b0b25442a4e31958c1c50446636b154ba67e3e51b63a0e670f))
(br 101
(k 8 5 12 0x3ac506422c60af703ad630590856bf5df1b0c78abec3bdee2d4ef458fb11986c7c7da1aef1f623b1f8690d7787121aef40ad4b94bccc77850cef2b8ef5293dee434eb13527bdd1e47c7d8fb8ccfc206224761aef4b8fd5c90d27e27e958dbac3e5de9c8711f63ee22ef27bdc7785abbc3be1a434ef4e93dee9b1ee13a13ca3337db1d62830a55a8b13f92122ac91f60fb9fc5592ad4590d0850f63761ab53190d9fbdd1e1fd113ec0caa14cb942048d194e30d086a3f4b278124e2c94a90d08d86cfc1951a13b377ec7d16ad11f2331d7eae52f13)
(k 8 5 14 0x1ee454909530f638bf1f246486c957aef086a3df223c5faa62211522b257cb244b9e43c91e6356b1e66454639def722a4d87d139adab58e2f4bf29c3c879f204cd260e86c3d7a2e44654a8aab45ccfc5c885272a55699d8e09756a23570549a6da235330712e888712e60e0ad54d0483a228d1d94d7f3310a4fd0f5688a95b0fa18fd1fb0f214f61f29f90d3e5332503e6bf0d9fc457f134590f324478fd5e847ae5eea708ca2a8f1191e51f1158867092be536991f28a87ec563222ab17aa3d52c741bec1bb1f11b56c3d16152994185aca4428a141d0241c2761e839fc838ad21e99275f31f29a2c282537d8a92f60f332224661e4644c8c33f2324367e4e92eb10994ba7ea983a0d7eeb))))))
(br 124
(br 100
(br 125
(k 7 5 11 0x4599651b7447a7e868ad63c542f4c514628d1e63b762220a6eac5962869b22aa31d64fd468f22626ca36ea744e49fa8c4e5166b6eb1d5b2103be668b15b0311ed353877ccc47b4c2b4fe2767f034d9033ad7e374ada2a0cb0d162f599a3c818ef999151df131df3345ab58e2b43d58e8f0c7435521baa9589132228f31d0d56cfd4725)
(br 129
(k 7 5 11 0x2b456946dd2233102163af560a0e7ea0415ab316f4cd6635d5cde29234d82f515b213eb1c09b9aab4a3908afab480b0507202eb8ea7422e9e1fcb334c8b28ebe29d060fa1fe0e4fd46f508583946dd4085fb74549a66ed3d8e2b4a3081838bf4590717e8b258a751b753b25)
(k 8 5 12 0x204598b315a9799c3431856a2d462c451a9d014084e546a7868c5263110c55396252cef28d5b0d99bdc9ea3a3f64a0ad3163f3386c1c888c1056d764292903151469d8f84293aad1162a447ab4c6205674187bac608a918b31888bd0bd328cb28d8b1d868599fc3d63a4e65a7d01f542c796d048a9159cccc23d4a11ef513a96c367223e2aa726223c98b1d7a1368f62c441d53d475defd87b4c458ad08b56d550f1ee1a494297257ea9419d16ad63841b1c2b4fd63d05ba1032515a9fa2c8691ea08ad2728b53bdd96116c7162cb1fb4109cb1596435827ea9c888fd998fda087111619d6653994b28a723ebf3d92bbda63f50d18f1f15a8b09d2b67213a31ce4a962a9c5682754a7bcf63e51d1f31c2b5173f18a205532192b754713)))
(br 82
(br 125
(k 7 5 12 0x1f51121ea720e25c54a3e2223cef92a6c83840c4454a6c4ea9d322866328650ca55a4a4a92533f51b1444c40b4e7e11120f299fa8d623bc77ca55acb0dd47847d949cc1423d7a9ec4c58c564a22af565890b1443e423bcd64b68edd8894f09c890ce4cf359f9df1311a2651e4b5df112661ee722722fa19370f0cb9c859928459fc9bc3e862db3972c555ac7)
(br 105
(br 135
(k 6 5 11 0x1413141bd8e62cc463a62dd0574866722c7bad899a264acc57a2249b13a4d91ea7629295dbf410b3d538a11372d215de1f44b517570ef3eb1cbb0c7177579e89d07da1b1e5b414cdeac1)
(k 8 5 13 0x3142a53696abf251422f5ba3f482b2c9d05ea2dee7f24a7e87b18c2845b92b1dee8f2422823ebde2228b5f11f332be2d345b7bde4a31ca083dbdd83257ebbe7a0fd509434c573629110c798bf5de167311de3ea2dbb5d0b37793f3bc77a84fb3303198f690fa47af5ee0f76903ea5d835f778c72c422d8eef27e3194b6388f5e830d74b32c5ba7db0c94ca37431d8a6ec4423e7a6eb2c2658e9a9ca4dc9ba644786763a6f417ecc42f4e58889fb953d6589d455fb3344c4c899ba4749b8a72a6ab9be9e50c2ae7d53d3e3af56089bcc49f89147b76224dca1a9c4aa6c3e88f25536bd0fa3d8174fa5ba7816d1e7d4db1c4e859d3d8e26c48af51edd18e14e9d2b6c72a73f07d9ea2b3760bd64b03))
(k 8 5 13 0xcb197071823159647c3f58e23c56a2deecb8987bc95152cc45856c9447c5536c18190796a842156225d06184b1518f753d251ef1f031a5451ac5ef2983863a840fe815da9e263f48909b47582f527a2eca33f9fa2524a57a2858ef74dc960705162808bb0bb418b1204408b17bc7d4729838184fa8f1123e95ac714b4e4a5bbd8eb31466284fcc60dea146ab5161faada093931422d4231d66fd92b2c948a93163e9f8a94fc6fa08792a43791f45bf64abb8987ea2442d4c2a51ebd07aaa5661ea7d1323de4a9b478a9040c94fa5b0a9599be9ec781b744594328622682fd63880a742a51edd1fa2045be8641e66f54db047e943132dd4db1e0650c41bbc3d5dec115a41b1456acdd626429dbb430ad6eca42b499a1b1d770f)))
(br 94
(k 8 5 13 0x252ad18a2b4e554c95ba1babb4cd6713086ab63eeb11d485076ec0c11f333f44a8b13e8a6484c11528f9e88f5fc96263f606d322a4cc7797e4dc3426e1a37626ad0ca4cd36455a68f9284cd3645c960efb1d6282dd2ce260c73edbb13456863bc9091e4ec0431c6f87ab58210d59b4d1515a505a61a68f99c4c5dc7dfa41443566d30eb829030b377c4da6c105dc4d8e2fc89bee1aad054b4e2634c16d5253b76062669b40cd37da3e4a060c0e4a9b2ec496069d25b0d83d6429df63ecb3699554845f95517f434d87f17eb169c960641cbf374999d6fb0f7998972a5f6d38690d2fc0d362a64fba1903062a6536d33eccea914343d7626e0620686a6df6ad63854b1c215ba2a454a15f69b09b8194ebb10f4d8557bb4d1f11)
(k 8 5 16 0x45666f54d8ad4a52d2043ad2d9ac35670f04ac942763af58183d4e2a775c14878990c64b832a748a9f58241dca4d5bb2506092e65445324a46e92935cdc9715a7f92ace0615b351bc86c45d6bf1357290551856946f581b1c86a068991187a9e20f0f9984a93f50ca96ec4c518a91bd1e82c0e4abb20e44e6e3ac8f8a78692524a834abde0a147070ce194328e48151bddbacb22220e972524c91f034d81527d7aa3d110f59fa8d8e06347bac7ab1c318c7478c710d6ec44819fa8d96fb10523a1574acce6b0d6084e61a8abec2cd3f6ec4d961f632e6e86b7622444729963be6efb09d7283799c51a761a146cb6e8cb2984c9966f3be7a1ba37accc71829a8dd88cfd7f130e53746e9bcc19a8dd88c0e4ad3))))
(br 100
(br 130
(k 8 5 13 0x6394ebd14351ac46585f8b5081a4ce4a4a14ff1b599354e4a7a6a4f16a850b7a15662cd4e2d48ea72b308ec3672a760b4e1e7d8b317e59d3c4dad42cec29914f29e3a0d3a795121ad39fc6c2250263c76725bc5894a5a86d1ba8153984b786f53d4e32c109b22e3a20420632b55388127246e9f1d10258c34fea381bd42c44fe22a718b217d823e7f5398c204c214d6a8b06eb154e18a972c5070d658f504ace61aa714e29e1a29e23036991b2367dac4d31130313a2461a1c56a8b14248562c751bdc6992e20d7e0fb31afd162fd7a274b12323fa8e0640d5d494b121f3707160946878b54941fd2f2983a0427ed30bf34e3a859286988cb4d0b3f5ac6d66eb)
(br 136
(br 119
(k 8 5 13 0xb58fa643d9036ea949ea54215fa4f57a4e5ba0d7015aa6c5985aaa61e294b569a9c6584aac440c4b6df1b60ad53640c4188b3dbec60b4d4e226b525446d034a9ec4aac56608b81a9c1631b81a6ca984bab5622068dc756ab31dc341fe3643df61ec5a87f56c843ecf6095339ad82b1818b514a0f6a58e9fda611687bec2d49e46d361ed0f45c0c4c90d21ab160b4d4e34d1b04ca14f614ed350626fd236136569f61a237893d86ed46820fe4588b34eb70d8e892ab419e6edd0fe1e4fa56ccf0d58c0d6665011b0d9c8a5474c211b2dc74da54ad416ca936b15a60c12d4a921b4d36162435395ac6d968f03fa66062a424303569529b1139ca2df60e2a909b1f67b44a95a640c8182967afda09bc25d5a2154a2b49586a2c40e3a2831b8fa6566c7)
(k 8 5 13 0x4dc0c5683dc3d4e8b25286a8c40d361a5891166b56b1c6594606162a2cbd0fb3da3b0311d56a06a3328c52f4698a54847dcfd46a94789b889056cfcf68b7d8c123da6a716a13d4e0f641ad52e4e414d2eb50519c89fc4d2ead45b2c2b56a588ad4ba0e57c3096a3ec1d66b03569ed16a3868a32545497a2a52b0d2264285f1fafb51ab58ef7059b767e7b8f714628d1a166bd1f6dda98dd58ca4ca3ec1078ead4ad51aa51eeb))
(br 119
(k 7 5 12 0x11340c3d5a605b5494a4cb4d4e2c4a5243034d8202b59098486a0216b01202f554cf42967a81826cf6028559c6c7590d2753946d214d881bd48192e46e430d59ab46994112e54d0a812aa9281555b5ba0b1d662f5eefd11f1a71b1a64bace023dc7ba333915a8fa5e1acb)
(br 117
(k 7 5 11 0x46cd3236b33dc13220c4a49e715abd5465e95127f290a97aa0567072362cabf041d1b9f9c56aa3548bf5e93f32c5e97e34c69aa67f1b0fe8dc1d67011422656611959a94b55187aca44caa628422d52dd2eafc418fea34085aa8d3b03)
(k 8 5 14 0x1ecdd13d9a9fa54a9c2cd0a29d521425f2828aa9d82d305467f4b549470814056a929fd6625c28cfefd435970705696b1b2053626b1b1830d21a43c8622da66d09b60a054e26cad6382ec6c3587f3eb1c26e1a1bd8e4b11b13650b1d820f6c7a0a0261598b529ea708d4c845a9d5b0d15ac7056d3e3683d4426cb38dc05521828110d4d952214548a93eb1ed23048da14c2b3588509f42c4fac1264638a46382a6ea671b4d61fc544fac7b4acc0818da15524355a28436a64fe1fcba8b5f8b31023f46ea9e325d1165397cbda024fc52d3d520b59fc352e16729436be7f51c0c469072730d15a2b58efd0dd14ab5548c70a5549fe9f1b0b554881252116ad86d7cff035190d0a35a8bd80829d0303146c77ab047a97afd69842a36b52929c89d0f59fad5a625ca7629012744bad49f89cd7e62ad45c3596f7)))))
(br 130
(br 88
(br 129
(br 116
(k 8 5 12 0x50c504ff37166bf0f5264b0a72b5868b5a4cfc52951868b39bd3c59823622910915fd7e1a1763683faedd659c36d61eb3f43c468d39e8c14dd754e1a681296822f4d328c1bf0e2227d9f8bb34e1e9b3d45e86f36afd6b2926e14a812f46fa08c117e07fb69c5366d5a8429ba26c611bcdac107f9f966bd53c648d826d1f7509bbad7c5acded39c8c10429f4fea5236b3063488a53fa8e6e29b1926c4a63216abd4dd7c2d5298c9194da0c539361b54a09dad9b4fad30a15991148afe7f25)
(k 8 5 12 0x23c4b93f92af48c8bf14e5d97e90c34b3c66220e20e31d46c3429451a9cb59bc6582eb0b52061a11a29e6d236730d6093d2e4af8a709b378715ad7d8216b5b2fc5fa46230d948d34dc26e1b3f1a74f16abf8db9417a60c345e9a7259f8c71436e8fea31f6928c153b4cca0a5638fea32729087b29e4ad3a7886c4425d1b8687d10d3fa644ea3e4abd2422af290dd3c89493a67af9bc5e82acd5ba8f9291d07992859a79bc1bcce40a3e1ac14dbdc1f48f9f8dd2cd7e294a36383facc59a7ebb09ed3c9959afe364345385aa3d467123a476824945ad0c4797e4dd4387d4ca390a6c102dd276de1766527541378a35a8eb29e5aa8cb353c6582f5))
(br 125
(k 6 5 9 0x17eeb1d632def530f728cd3a793c758e5146eb34c5189b37bdebe444d35f98c7289b20ca383cfc32d064453551a26c7)
(k 8 5 14 0xb972a8c3967ed318e11f3f4c9430b3638c75197669a66c2651ba2ed7a4fc9fc958f19099598e52831b51826d073f236991468989eb55dc1c44ca98b55268686a6d7626c88a6428636a7598538bf31cf42167a2ed3253acc206b6c717631d82598a740c35a70f05da563624a4dc6d662d453ace1ef5182215ca4e58e1371f08f93d36830a35a8f53754e1eaa716a26c9e834ac3411b0d3d43ea9546c7658a769bdc28cb327ad353872a8c296f232cbda0ace6e29c20d9695478a7146b514e59c6459af459d4e29cb38cb4e7e095505a73f1a64fe82b35f9430f626481a1aec2f4b5a18c112ebf388bf21abb46a0c8690d53b4ca18a5264f5a083d47ac34bd42c6d4eb387888aed432cc3a42ed06bd1114a57695468bb8cad4236dd2851a1768317f435e8526527d59d060eeb)))
(br 89
(k 8 5 12 0xa77ec4c0cafd948915cc0d0717e09b5a8419f54f199f83698319a7832a2c4488932a9c48ae5fa10b0f13f5382454b4183c6443d32d380c6c378839f8a0932855f8a7525510b53f87f4f54e8513d4fc1750349a0aee1e1ed1b0b5839073f0fe2ee0f0f898992e4609ca5c84967ec10fe5fa04af6523210d5ac44fe19c5c93d0626e1e7b13f53892887d0c6725a05fa21f2927f1b4d937116813fd0606e923a2224fe4ae93f9112221d3413f99c475d2504505d31d40d0e1e2fca097e436233f43d150fe9a92527a4369a1636095459fe0eeb)
(br 105
(k 6 5 10 0x90a942d632808fb116899f7197e8b51412746ea6e071913a2ed33018db9427242cfe364bbac4353617226e1b1107b23a3dd3d4a2e52e1c53f07ba7a52a54dc9606f7)
(k 8 5 14 0x2051b3f62630452ad45a8dda4d0c4c9537ea0c1e44fe82992d50707047bf42067f19538651ca2831b9fa2446c813ec64fd52c4dd2bb13788852c6c8ea7e46c25cf7115ac344b8453786f2d51e294339bebe2da7d9fc95365045f8dd5dc4c3754e2ec9b29c91a089b0faa7041a9e7e7b8884da2ca7a7ea77e82ed4f37a6c9fa9d83197293f29f3743c4eafc4487f1069fa24608839fc654e26e7f037d04ff3d06faf8409f67f1952aec1c56a53d4e23c6f2fe360f71910f53886a556ac116a43cf6a59482d44537b0437a9423e233f92a6dd30313f8ca0e2221bd36a5206a76e8a710d4844445aa3e7f2581a6deefb088c0d0f4c8e923640c8386c448e91d41c051a23a813884cd0ca1a0c41c1c929253fc0c41d1ab55d9370dd18b3d45c3c46d3f878e9a1a0c7488d9b874a233d8787da3b0d1f7259fc0d4eeb))))
(br 125
(k 8 5 11 0xb15ac0c8688954b1c96a1e1127b11213d6a8f81a6c46844acf0315240d6b474d87b4bb4c09e8f8182e4f61e55b0f4584cb14ad6388f242c71170f18e57c5acf64a26f0f16a3da3e43034d88f22496858a667e970ef40e8e9b69b7410f3bcf7030f68353843c97a998c389020954ca3446ab4a986a2c9490d21b5799b4d7eeb087a954321e7b06342b1d160f6225528f07b9fa5da612eef11e1ec97779f4818ef308c748481c9682a510a2c50d4b84ab1d030ef638a947d054a11f0d83db4408b510297125819ee9a5550112e81c3455e0669c967e40d438393d36f7)
(br 105
(k 8 5 11 0x16a2cd33590998d8f7131314489929626fd1664fc58a5cca16b3f8c859a65120cb252022245a9966292d6536153371bb1b5fc0c4fc1c67ea90855face36eb13224a7b3f4ad892ca51b27a65661063e9ec3f87f3dc4d2e18f251ec2182bc96b28f262404a0cc6b214a8915b47ad67b0f089809392b3012ce809fd6a4fc2d603591120ce835acf6831b4dbbc9293221516204a92243388545ae52e2944766f0124257e670d0715a88f55c63da463d7e3a0de7da083dc344b87d60995622c55f99c9536f7)
(br 117
(k 7 5 11 0x9fa3e8794c1d37343ca6f712987c0c7b8a52d43ca161e43e067b23610f5abbc5a95554cfc47d6b0d80844b750f81a0c1bb3f8390325227ab554c1d0214e83b761abb1072068dd056a2067123681bbdba47458ca44f6831b87acc94906a193f0e9a0a1a8b5488fc3487cd44366ab323a4c9533890d41aa6024948ead43a64b452629e891aaca446822d5307aac3606bf)
(br 129
(k 8 5 14 0x9eca42b73d8ea6c98962e53a49a897928a550441a9d259e8a714e830f21f4ce975988d4944bacc4591b3bd06a7728529024798e19c8f0de87a6d528326a2148b4da35d31926e1bc53c90a3e6e4f4d86503047b4dd7cfb2526e4de6b011820fe4b994f719728a7cdd0f2328d8a514a41253072b91928287aa51ebb14e8788d9fe82b30839bc8fafa1e9b74813cb64761e8f2868d90d46e3ab377ad415b31102a59a837902a510643e86a78c84a9c566102a50e2b311b9f91987a9d16047aec86a2cdf5f05a8c73dcf6430f4d8599372523214a53c65762c458c1d368126a464df1b7291b21e7b10d20cd6ad99c8e8994749b94cd69724a4758e494f624ac1214b78b6b54785a8c19ed06369b77b7422841c6d6a2d5ba21a8d0ad4cb7516145216da9b59883a5c25d5256a2c458b52cc8da25d2236b342a6dcabf)
(k 6 5 9 0x107458e99990f09fc4e32e53f42d63e2d6028789ec7c4063a7f42bbe36b32322d48180a0e46c54a3cdd04a8b547cb6a70f08ca3e7e43c11e86ad5631999c1dd2bb))))))))))
(br 94
(br 105
(br 125
(br 75
(k 8 5 14 0x70892917538885d3b483c44ea13488a333f2327ed4d4a8f1c288862c4470a0e88c94b23be324951918a4cc45452bce64502eb74b112a4b64ae1848478fb2509f8f7a9a3cfaed8cd346e8384ed56d4cdd20e9560d1e4d48115a162dd40d84445615698a52dbb29ad9113751924a6d1074aac48c8a2c962276ab5ef211824fd5e3b4ef4d8813e58a415074aa7441dba41cb14e9071ae424849fc4c27f258c9adc2213252aafd13f358828c454d62733845f79162384d72188ae444440a3c3860eb11daad16224b07568beb61724dac45564a76ab4768494dd3457896c24753b55a451c2172e12e8e19a9da9d129445c21baaf768ed1da67adc84d64fc92a45073b48393f4d8ed56ac5ef0d)
(br 87
(k 8 5 12 0x21a3590d21aed5690d2e4434fac91c4c29115a388dd242ed53e4e39a647c9355ca749392746cd62366bb7870d6c3850296dbc2b70d70bf53a1356e8730e6897c93d76c9c495362748122256ca4d76f4c93c20a8f35876a0b1b36883a3cad84899274e60839f592134e291090bb55a99308848c93e4fa24b09446ba274ad20a56864b863246509aea3c8890992a6ede571da648709c488b7444512f90fb254d92d16ab88f9326134b4c876cb498ca496d753a6b27d4c2364c95970b244e89992bb489a049e0e2436961257cc1c274cb0d93a3c9692d2f896a744f5da99279aeb60e305112326a2265f22b44c4b28976c4c27a89768294db2524a4dab5c3190e12b67b0d13644c94c94c31108182891204a5708889054c9c2c9222275ca2d5c281279aedf3f)
(k 7 5 11 0x3b64e3b46339ab42229aaa6e1132ed09976d1d5a8b086b0473076b76523b61ab520a568d64e9bc4aa222550a4441ce4305275621c2c912aed0717090f76a3d6b53278b7ad493838c449ef7042c456abf9f93114a204b136c6458c3486be44a48924473ae8f742c45de9b)))
(br 118
(br 137
(k 8 5 15 0x9e932ad08aa2d5a8f12a4a50d5686521272a920f24ca2ec6ad47aec1232915548c355a12aada48ad0858da24215499ea540cab594856aee363e44a8e5524f93ecf42c61ead10f8da24e6990652628972a74de4f494a657eb32224461252832909569090f92b9ccfab32123eb253237486a32b31118690d2eca64fe327d1ca7ea1aad4888f4e8e518511133090993989daedec3962a434c2ab8aed84f99ecfc7c896a661218439a649d3793123652cf49eb344abc6e8a51c29d328812c57e17f494a840d143268a4461aaf3e89a9fa86b255a97)
(k 8 5 12 0x5249ec6c294bba4bf4528bf9393a14b6f0e26d2edfb2509b05aa269a162959ec246eabe370d13a4450f7c890abc25cc62b5171f84bac4f4dd4c822d2a6ea6450e8a4a696ad848ad8893518e47c84242ad27f3d639d70f1d623c31d554d9c5f216259d84ad9fc464a2cc9b1274e937491537ed2e3223ca4a5c8798e9b09b1365730859ac6934b86bdc444f2488f75294d5d9292324ec4ec6662fd2970d092a662218696f7262428714353a1ceae15a910b1869414367a950ca113317ea64cf1b5982b48b112930d0fa21286d255b4b4b9531fb150ad4bc24489630d02b67a3e64af7888a689744562f786cec53e324a83292a75848276766f1625186c6d36ef))
(br 123
(k 8 5 12 0x1252b44ed5a3b09952e0e26483d2e4a24aa1d2e323044c84f4fd3b92c455a8f0fa3f52a23c652524ecf64a494a19411232562cf622117050e1a5c94494f99ea5490890a3df2dd838628fa6b0dd3ed0e3256c7cc1d624248c9cc90c341934b8c845c252a12d9ed144667b2992b8423c479613ac25de4fd2927e14e1a3bc4f47ceceb92c455a9710a2773d4e93b8682772552a3e7e1844fd2192ced8e20456a3b070ea4d687190de1854b25708236970d04e9961aef1de0c32141e4aa57c831e3e12d52cf541778f923c576d31f05913d1f5b92cec13d8e14a38b1e3f4388a6c374953bd020fe5212588dac0e6ad4892b2927a8ca74be27493c6426b0970ab696b3)
(br 119
(k 7 5 13 0x24b534253123650432a9444b14398bb89ab53224ebb0dd0e58d9f46ea4a7325239498cd636674cacc22650dd67356a5c4c51258a6e124b61b1118a98a4a2c6124f46391e4dc962a0c960d2e1a24e2549d1294c9be7a50512b308f9e88f5da5e26f9)
(br 117
(k 7 5 12 0x4d8208b549537536e84292edd408af28258a5d73110c192856a6444889ae8c922522af1215c82e6871f39a5c9492992a6e230913a2748609162a049d35848b74292819c8a7924d6af4d8dd282b907e2f0954e9ad2e25d1628e5a88d93c44a7291888714cabc4451618a5cabcd69789887d4c2655e15e574dcfc25d5e1279092238c1d369d12d4846b2752e1ac83a455eb992c1488a4a11635a5c4eabe26f9)
(k 8 5 14 0xa512f0909152a822950989c64a085995e45d6e6214745cc484c6e27111125685dca51615b4ad261a14ac72e64a23e8b0c92ce120ad8494b1f4585d1ca599722ed6456b2429a964b4b8388f25d09292282ad84c6c27e4bae55a84c3626e118a2744ca95124f4a57084284d95d32a56e854e4a9132451e42a5096abe4a50452c96b6c72420e347928c536a74064a46125dabe4a24a6f326b70da58729bac70ba2544c99d4b294344a88f6e89b0dd52b1e63438789718a112b337a64dd099388736e81f5ca99b08990892d9f4709929752a3c488b34a8af02bc739eb7532b309959afcde2d69949493d0d4b2922a15d7e4f4dd84c34295162cc62a64578b09c4bb2572a7626f9))))))
(br 125
(br 137
(k 7 5 10 0x810e2992360e2ed12e3244db6b86b64fc4a61e10ae18dd6c86ad12d4fdda3b4aeaf23614b0f7c8fd26a2be631b1f30f0478c8817ea5c7e8fd2fa15da21431a3c9fa6a43442b051210ac18c89fc946495c30db55b0f70a9c4695a4b844a34c518a531ac415724e8894698b5d25d5eeb)
(br 161
(k 8 5 13 0x42ab4478975a90c2156b0f0ad428812e52eeb2923861e1a5ee30a9c4b9271214b9944b89758a05d69b17204d3ea5c47972ad4583842d622712e4c25711a25d3a154388978c854e334d56ca516f75794b088984aeaf22212588a5c88abedeeb12e57a7ef74d94c5383ca9e1276a0a585051fa08157c25c2a74b95b1720bcdaad2bc2b456bb4709353b6d31110af9a9972a78784e85120a792f88c44427d4eb63f49a87164ab48cbb69aaf7b851d16ad7590f21ebf1da88abc0bf92c25d74701ba5758cad5ea708124b0557bdd3673)
(k 8 5 13 0xad42a2c204f2a716a08d608769c51b5a984908dd76a0a40a15d69b101219212d57e4848125a222b935afdd6972223850f2ae27b0fad90d5a1c46f15c20a972684f38bdd5e56c64d344d6232d222709e44490d415113894d30460c2476cc63214984892d34f9abc3c0899ada622f770a3c1e55a1e4aeaf538afc4497758c93b44ab748886f2155af908118ac9708dd1d5db1b1f25457eeb1f26e8f924a1727abc8d9051db1b07158896c9492cd56b1175d1c425de10288ac458c255e1116e9f284ac61e212dd1ba498da9d3673)))
(br 117
(br 137
(k 7 5 12 0x234c5080c44fa62a044685c9dd5a1013e51a62c7d2ebf0975c857139489dcb608b44c1482c3c1729182afc43c40afc49572912760b35388e920a2e66abf11213c44c24455135f37929163394561e4e4ad15b0920230882b7652995f95c2e66a8489d7cc7c40502bb4689c8815f84ea5cdf052b58aaf)
(k 8 5 12 0x4d95e26c5aa72205ee234535dabe1e09588914628994260f2112a21276c85ba2544dc044c92a4dc860a812e52e2c4950b582a0eed256928af83c444b95e80897116b50e22426192abe0a8120a49e0eb95f88dc2488c043792525e8f051f30f2ec889110ed588749c56b2b0715ac960a0e2b580afce75308fd7c1cd3b0f4d84dad5051223dd1a3dc674b1765cc3d5e12157c144dc446e92a264951ee9b82a04b918a77892c45363147ba6d0220274a6d3a5c94c8f89d16b1f1f9cd2e12f1f0375db078f91d1bb1115e1cb27a3c16a68112a4252e494244bb07579494fc4b6230924f055aca423f154588aa3612768af82ae57f43))
(br 93
(k 8 5 13 0xaf374b512a5a8f96ea5c5aacc84852d4f096ebbc4550d11184b75f214b0574840932a70fc3c932731ba3e51e41cdd63d0c7e8dd849199493586acddb0f14e14e24566ed14e24567096e87eba4708a75a8916e89aa9ce6ed1fa1c4fd1231976ace1f1b2328093542483ad42d60e71748a714f191252ce12dd7790906f4791921a47ad47e823cb73f93d048c8b11dd2a0deb34cc24aae98290143c5689718a389be4a2228d09146ab44aace12dd7c901084c34a57cc3c435fa568ef58c77ac665969018ca5cb5709191050969564e9547ad43e47115aef47b748aa323a5fa20aa75a88f6e89911eddcd9bc15a790a9a4632b11fa2d56649e53410b61bb1959d44aa1e5c25450712add2d4e30f0b184a1a7e9493f50d70a5ddb13)
(br 89
(br 141
(k 7 5 10 0x76abc504e57eafc275da16aed398e504cc45cb4128232656ed7e8444f246682fd232e90e2216324acc97ebb54f0f132215da092a71f837536ed1c301076b753629cb0a658305579014649aa030521a8c90d26c53c656a4d519129958af90db5baed87bdca7a3e1f44899e1214e7b8ce857684c9352554e7311f08e91b999d92ef)
(k 8 5 12 0xfd3783f5247ec957e384e9a5abc4e84a612ed0def939963091275da5b0952122b45d4c9893644479338955f9cdfa4143991988867325faed1314a50d7ebe54f0f1923985aa744aa9c4e94e3b48e7313a308b523a2cbe4147c848b060a710c984b855e3f44da94376a686cd452992f9038a64ee5388b5a90d2d486a45baed87bdc13aa72d84ebe43f54e55378425f2955f888ba41fa9976afd162648a9c47e89ec9d155760a415d23f41bd32dd7cd7c768e548afd5e20422cde295ca274b976bf42c5098290d7493d3e44aa145cd04b176a9e1f13))
(k 0 0 0 0x0))))))
(br 100
(br 89
(br 123
(k 8 5 12 0x485111094168a8111139905a5ca4278a7082a1a711fadd4c93d8e1c3050ad45bf484c7482a127ec345289138837652a11baa57e9dcb626a16b3582824542245434c9ddda7115e132ed638a786853a92305bb0594bf61f2b089122ed4c8c70fc80b855e3b48686140a64be3bc610b57090d82c9c7e8b53f66a3b61b632d8b53b43b6531920aa08a7465dafd87c6cb592912a4850fad8fc515214a5da132ad88bbcce21490a227323277a9214a611da9165ca4be15a9921aef07d4a90515b1d4c93c7a91d848ad14a91212959485a95a958697e96d3)
(br 119
(k 8 5 12 0x12724f131137c82269552e629924e24e814a696f5093a658e49d4b94ab6121ac529229c8284ceed40879222a52658f1f7e83b4fa1cd5a9b1823586d76a561ad301d444a650afd1db0d69880a8495101398994264e6f0ca1e5322450912b298899c569ea7688b49cdf4b0851faeda68959484abb4fd212f51da215fa425ea6f4cb4c1419ed344aca44e4ce99699aeb6265391eae112210aa13688688b7ad2c7aa1532ed8f84e5163d4dd288529dac70ed4a91d337313245d2d4f1b)
(k 8 5 14 0xd30d74115ba0893d04a59e9092661aad10957848c1457a835f93be42650a2655e434386124250d9fa8c7eabd7e10a8112a4f5030515a285314c93d7e86d22422547198284cab68b350999e8737ed249dbe412aad848ad8ac35a6ed04cc961a24ad315f92ca54a24aaf1094a9098fb1c57b2ca392a099579bc3e8246bb258fb1c4d8af4887c9bd2b0da5b4dea44c708913f626af02095d7e4c42655afd2aa12c776c1c4a8cb8294e22c7e89169c348e8d384c6c2b70d31e56698205a705426366b2327ea9dea46c339160813ea465221636fd1ea496521629586b4c429022d469a16b60c2af1138db4d322052a15e812b6c7489ac4ac4ae0aa17ea9ddb0f)))
(br 105
(br 119
(k 7 5 10 0xa12bb193d490a328e852d0e22222858f892c2443509ad90c90a3a17baed0e22f74789aa4b090a247e4b0d2b64363e1cc3390c63c7cb27904133a55361433ac243b4eb0d13a4261a21c4c7e8fd424486770d63c7c2972923e1250c1d4999da3e221453aa9e485db3b86bdd2ead2223b61219448a561a1db091823052b0d3384255b1d3b44a9093ac352eb1)
(br 99
(k 6 5 8 0x49486a4a49438c255a58bb493a4a14b5b579250a6a6eb6ed56bd42bb1f24a3e8469f63f4b262ad7ac1c11eb6435092554620a952127689d93176bd69221b314aab51ef7)
(k 8 5 13 0x11ead84bac28c88b2d5af708cbb56a027c153a5f51bec3ed62163497b88f09b5ac14f77084dbec7dcc4b113184ab5da951f613afb1f6628a7c14faf508970a3e4e87ad3465c14faed578970fa1367d82bb56228d6a25c54d6aa30c1027a04cea35abd416f2799df613647bed5ae10f710c9d518fb4d833bde92081a4a8c87a6d6a43c9758bb52a05198890d3c4b1113a9f6763b626971eeb522611576c4c9e22aed0575abec30bdcbea345c34584329157a9d41b67a43deb05478a12124953a3de1a9551883a5489a8c869053b52a9b58876bed0714983bd4829da7ad8483a741f5220eb1376c3489875bb4fb4ee7e0899aa74c510983a8af5288c518af582a055ef9)))
(br 81
(br 125
(br 134
(k 8 5 13 0x80ad5130bf3d15d70a74769625f8765340cd5f830ddb7884cfd7e576283309e11582674ea44769456e8a2abc7a97e752743d67ec51ea26ddab593824abc26e627aad49d17ec59c8f5136eda5a6458870a24b10ed3e49b053c9e6a0cea740676e144abd3a3d4b093f578f5948dd4d453bd5097c8fc538a72fdeae1469453d40ca46abd2b53bb56a8113a5a8b56287156856b84adb1456dc3091c2a5bf6ba0bac51ee27a340ee468e23b27ab4c22d46297e4316a5f89fbb53229ca3359ca2c4d51122280c156a0a5cfe0b2709ec4cb249c53c24cee160853b051b24e77145b58a7898e18489b1eb391ecfc26c2b5c3219f89115ae1848c515ae189d645a84fcab05608e1a58e7011f84dc8493bd43aa420e2759a8570d644cae6770ab4b7a7e3d4f99391b15c848579399dc2c127843039c6ede0e1a5a7a3d9f95d7e95)
(k 7 5 11 0x3ad4b94c2417f050bedd75c441eae10bab52f91116f708e11cd39a6c157f1b062c6e0a2d427b142258ae14e92556813d6a8dc65da11170c948d88938444a0ec52924f4ec1455495a6d8209e62c6e22dd1c25fbb52b210f53a853c26563746ec242fd2a6ec15021cc284dd409446295e2432b6ec153af9))
(k 7 5 10 0x4697e4248b568e125c275c24bad484afc938bf84c35da204fd17e25cea2be0b090857ebb5f31316a22b5f849072522660f4b768971da5f2bec10861db3f2bafe0a15a5f1dabf06ec253626c4b9babf82884afdda95908c523412b094edda2560a810ad1ee7384909a5a75f2eb))
(br 137
(k 7 5 12 0x1de3861e731c33907090f39c355abf1f2af2121cc48abc1cc2b61e8b53b848a8b529c488a746abc5a95a9793bb61a23c84abc57a76ed7cb2c3160a4b8ad15a2c60b0915a43d1aed5f8ad15ac5162494ed0bf629db450a76f4793a75162314b15f84eb155f057c9deeb)
(br 57
(k 8 5 13 0x2b41eb055a85ac3dc28f15b70a1e43d42bf044bb492ab5c25358a2643e8ad70a9e1a1d5057cabc2c4a71630f0c153887d35057cabd0220a2fcea5729c7c94f0f4aa6c8784ec3d2a0c570ab42b5da444ad70c3c7095abf04cbb4ad70856bdd8aaf45d0c4256a3e55e27b0d0b1162a786be61e18b0d21b190a718a4c9be1b4b18a4643a932c58688e970954bd8c8285352f0562887cad2a1054bb143b65653ac4ad7cd0dee1f2a7105629da2b50f709f28b0ae315f2314e118a145c2579090515ec514e4a8ea132af0e298ab5170d7bd4df607ac9e1286919223437ba5ddecb2125a88d4789d3bc779321d4378909be8f05589112229906fa3c156a954d8c52b4878ad888c12860a3b4769d4a39430590a5488882b054256be57e234b51117b96a9712a9b10225c608c57d9da7511e60c152a20ac1086254eaad45afe86eb)
(k 4 5 6 0x43d7e8b08f568fb2fd8a11ebf7c9deeb))))))
(br 112
(br 125
(br 81
(k 8 5 14 0x4a4951324a9421ac89a336f278466de9d4a44d4572fc6e72e5098dbe3622684ca42b8a140c6dca4a42ba05f244e1a3b4214ae90c6d0d4cafc3e444a56123d4e5588ef1318da662244c89a543e84ab94af1b08b3bcfa9d52827895be60a72905395133d0a572c647e8fd1f54b2523241457a9636f54084ac243b88d72ac44a92e3c86b1ca5746a042551b1186b049489529ae58d9290e5adc2453a161a2744a9cb1b085274d6538e70db589ec6c254e6ef1162155b8dc36225144f4be5fc6c0ee6b5fc3417cbf8d93a39038a5496c86362144f6368d0ee9786c45323e4791de07b213cc6c3ca754ac50ae25dca10a3c95c0fb0590a5483a3242b94be1da6b1da9777842c34539074bb9562b9)
(br 105
(k 8 5 12 0x7b8571ef2da9ab43dd2ea50b55f884ca52e0ce5aa6c828b958a5cd615382a94b57ba544e8a122d7e0867327458afc4854a494d6b94b8b14ecb7ad29db2cb921283ab613325466de4f17e43c8cdbcae4945cac4a516a5893cd7531194a6965450549519a988f2aa92ac307ad919b7cfd5ee5044c850f5296243ce52c57e27a43deaa560be440857b2c950ae8b5682ba2c9d2bd722963965a5f84a97e4b5738fb79ac48abc608c14aa6d630d)
(k 8 5 12 0x95043d82308b94ba3d4e10b2111f0f21e435fa2c7ca3605ac3d7e9b23286a123e536af2b9ee29c44840abd36c10204f25757b2d32304cb589cc4b8b62e442886bf0ad909de1e48d30a9c5f897196a547c3cf74588b136f729887afc4d9193b55e5715e60bdc4d82d50309445821cb273142430572abc4aab596991827c8f965ac4e743086c458a3bd4a2750d12d2b5cac18787cab4435f8730e54367e204e543ce6a704352aa79f8a739a5c5297229d5a18a3161aa79fa2d9713)))
(br 105
(br 123
(k 7 5 10 0x1092a70516252be494a0a4cacc4a9362048897d66b51ea43d2a1b4612327d92887a54414a5c64c325479461f495296a511241d2a4b5254444965aed11d988530fb0792d2d324f5982960e8c87d20e9527acd62c7)
(k 8 5 12 0x4945689b58c345f8b9172a563852b1e4a15b0986bf42edfa22dca29452a668686be42d55e2fe6a4941cb5d658af63d0d4a13695214d616a5f86163a6c8dabeb6f51f20b540dbe7e16b3116a81a98af0af37dbd6624ab163892ac4425630d11f569155cbf44363e56cadc951f4cbd6b254c4963ec7166a986f09f1f639f456dea3e82c58e7d92be48f8a4c7e4a27f1509559c9572fd5285d2e4528a58facc5788b5c8b947d4ac70814c8adad681292ad9218fa956a1418fa958ef514a5888b26431e12b15fbe687071765c89d0a52932d1cc50a0a1bd35a0aed331b598bb15ca305f9bd3d56c261a2d42ba52bf0fd38a7e4a516bb05dd255a28d630d0829bd324fd35245769488dc64fd4e90586acdda11abb08b9e93d3ea944552552ca48484550959a55630d12a32a75f313))
(br 137
(k 8 5 13 0x3e47cb044654eef1114690d1128ca3582285725ad7c8d89515d1a5a8b52c5725b1f246502394ef27b0586877a0b0d628ef1deb15ca5c768812131b728817c8ae46c42c3532bf11607358be61e0f946a2c30442ab5f30f5384150d5cbb429452a3a2361aad87be52ecb16a4545a8ef5ca8c5a99637c9ebe14693c3451c6c8dac57eb317e2e45c8df055284cafdda0815288f46d4225c6f52573054041734950a4a236a106fa4ae60a4c51b5fbf5ca11e5854950a347689f93fa4bb51b19778a512752a9c3295d5e54a970fd50c3c4ca4abf18a13258afce220ae524aadb0a3c8794b297c90106522d32fd3b44449977845c25fa24afd5fcb484845a349aab5fa2c5db0f1f227eb176c161abb)
(k 8 5 13 0x13c4c87d4a92510db9bb4929aede6f24a52c22d2a4e9bddab9146b518e2be962d4c247c9958afc2d582f7099a6846c35fa2fc84bf49ac35f231c52bf41ccad47be68608151a35debb1662ce02162579cc1bd8e294529bd5e1ca455176f47caf95ace0a15b43059a960284a843996719778e515b0d11a0fa9913aa786bd414eaf46815d4af51ea8d638b916263be45895a2bd8ef539d0e1ecb0ad17e99868b94645c91b0d769de182528b92ed42ef51852a12bb13216b0560bdd671b))))
(br 118
(br 88
(br 105
(k 8 5 13 0x44c8f8bf89b940f91f27d37a6626b321e27aa112a9b1df198490f24228c72a5ce259c467639487ace0a1d2f72129dbbc8a848ace0b13a2a047d889ace0a146e55aa74728ef07292b3d12b3159a6427e9ac4d67055dc6c274bb3e8bb568fb5f8cb1ee8aa0432bbd3617e5a90f47c7e9b4a90f032a5576ef5989713a4db2c4d89b5abdc5689526e370f17e28c9b2556afba689b1365d9f443d36bf39432d3695048ba61e2751121f4989ace0b0d04aa770d8f9490fa995189dc7c954b89293a495327d10586ace1e21496a1e242ad88a644890d29e32c951982d2c0ed5a434fa77a8deec7)
(k 8 5 17 0x17208d47b957eeb11e57972fb05fa1b2b879960e55ca5c87895c164215e25e4f077287ac3df2bf758245960b935a5d7eeb7d8cb0e512b110e55aa3c23dcab95fbac0b6b547972fba198c95a0e41d96256bf17e9b2128790972895c3df353758e51732b2b65c91915f0d65d4df61eedd15efb07da3d6a9512b11ba990995a561ebb11a65b1d3214e4db2cbb1967588dbec7583d5f6f711eeb6597721a985fbac469d6cb212bb95a542848fa9895c1d76e5176c7829cc4352e3ec4d60a4d5f6e521a14b197dbbd723bc82c6d8ea31352930d1cb3b51838a844ba544aa657e27a8f1f2eb04cbed15468fb7cabd9643d1921e8ccac8dbbc43e1a4aa642e5ca05b50b94a4c351b055dc4c31e324d89d20acb1de3bcde46c256127187aed4220a87a4424632cb1de8790f4aaedba31c31d324dc3c132715dc4d7eb3))
(br 76
(br 105
(k 8 5 12 0x11311244d42e52521172139622226e524244d3d72ca612ad1397d9461cc4d99c7da3d2a52423d2a23c479c613130894f6265191357bedcab50ad8893987a8e8f887875bd653274a8585eb0f07d38c4df2bf24a2122544117a2c849c422c43ec27150be62644c2b636fd1313288f12a8dd355b0977aec3a49699caaa6a4acc4284cf098d832a05ee2ec9d2933d1ee4ea36f54961e212af2d43961243df2bb2229892d42452612b5b0a24398a4cb65225419c82a15d93552444513055acf44d636065b0b945dc6c1a8e53e8de254ca7326a94c3e12ad1763e652bf89acc255114263e44446d4db4c255a1fb434961e25b1143c4a6c34b2222df2587ab5eec7)
(br 95
(k 7 5 9 0x10528c2aac77eacc3f69a434a17ca8622c86aed670f15a428fd43c862bc4490a8ba1888c847c93f4464329098cfe4f0d51bec42976177295188f4d456842c9d0951a56421122ee870f07a22e86ad7cbac213353f5762245ece2a17c9312c64c577278684092d2baec87a1b353f56713)
(k 8 5 14 0x7350c25e5a4ec4c72886a751afb0a1bddf20ef86a22730f9484e74310d21a94b952e24f0d4ec4df6ad1ee478972872d15ba1a22fb909130eb49e26fb20e37921235f6af07356a5dca3ec1dc88abe4f131f63ece61314bc9e265186ad413dee435139a9deb31fa839050e30f6e84f5fa21af726214f0f9ccd49ca96ef6eace3621a25caf83b742ce962ce0f0565b1c081a4c750d8390918f072121673d426262cd6a6f107758ef0b572a3e26979687ea5c95bac869134bc1e0a434eb1424d47953cac9592b759cc3e6562d4142f91f23e612212f910950d847e95959cd1e2358f43015e128d0a139be50d38c4c5a850cac42542719a83895e9489acf636a17eace1ebb)))
(br 105
(k 7 5 11 0x89a244fe261ac35d4e32fb10227f3d0ea8989be43ee423948b2bab41cb05899057bacc7d9462044e8206731b35c3c2b9434088190bdd66222eb4f42be329888f90942fb72ad40deb3878fd06559c16262330f081599f25ac4e521cb3d09533d3c2d567058daec9e89d89dc4512fd8f82331f88bf55a4a427c144a623430aacee22ad7b8dd10a1223956bd448c961ec7)
(k 8 5 13 0x116fb02c31972ad5f7430fb22c8c90547a856a2742351208d4796d430524e46becf957c4c8382765b07578458e550c15ee77acc4ba263ac465d6fb1ca97658fb0fd40b944448cd2420632888bdf6ef5187ea85133bc89a8c82c6c414a7275fb0f59ae490a865992b395d62d5270286336372a362644c94c3df2172e516a2869225d4b72c646e8635c89743c8790f6ebe6528d839391437c85c9053ea36a159c3c25a2d508ea2cc37a22b982c4dfa226dd12e44c62fd77aec8788d3bd4612a88a0efd0f726e1edd5986eacc7bd0d9628cdd166f703de32dd59c3e36c7))))
(br 88
(br 124
(br 105
(k 7 5 12 0x63c1c9920e4da74147054e9f4102cb5288104251a7383aedcaa12428984ec95ee1bcbb265ca42477c962a9520e44c2ccdf2922644cdebf4c84cc4d292764a7db741663bd074b4f748889afd2f253edba244379f47b9f6194fac14e849d36f70f7608829be4a3dd071ef25599f426cb3136efa5c24358c14dbed2b0d)
(k 8 5 14 0x84c3cbf1ba4251a879debb0af1362ce4a2152a0993990aa10e70d46bde0a2bca987309b92c3522f76e8af212b31ba7a94e3d58f4387b2c87a0a39482a5487ab6124241bdeb05608a1c3c849eb05659111328f929264c74312925263849cd7eeb046c25762bc84aec1833d84a55d60c19e9ca2849515b354cbae1e57d0513557b2dba4243bb7448a1e25499132715dacc8284ac1532eb5fc4c3ac29709435ea734d889ab43d4ee9d0fa4e89e98c817ac35462bc730fa426523d49512e399eb0f446a60e64ba5456b9626eb5f81cdeaeb22639a9c1b5320ef1346abd96fb))
(br 89
(k 7 5 10 0x6f0de8cb4c6394b698c72ec889113ab4d33071ca10a86b4c9690a6b1a6bb378a553c3c65860a6c1bd8e6b11b9aa9e1ef50952649a887cd54f2b60850a146e887a64a33513a2750a1329d278a1222990996ea9ce7436581f6325f14a14a7d13592a649e1f41f53b192fd2da6f7)
(k 8 5 14 0x12eeb2ec43c4f758eb4ba6c7d9ee21e5fa6487ad5d73510f65888ad42d62a9b25dd65dd0c5f8f514e3e90f21ea7a1bdd96075a3a6c4b8993aa1f3521e4a4c188d0dd65d9cc5d82dcf48785fad52f3575c4c1275a90af76595525df61eb09196fb758f73ec7a8978488525df6eba992b21e93bd47a8f5538f74dbec4d97e2e4f5849325bdf63d46f2fcbb25c3786f2fe8e9ba9bace62753f3ac9297efb06f83a5da72110f5d88795edd2ee2601acdf0f4da55a615e87b2dea11a1cea6cb16a27e9b4ab4dee11e578a74d9cc57c4c40972a30a33e89b4a8a31467d136956eb4df70d1ba4d5721221cd6a9508d50abc34895a84e63ecd6975f8dd0817d895bee6ab95191318c2d85caa727319133751aeb5d821afb4bafcb385192b3d848af20ea37dae5a6e50635d8e923c1bdef536586b32d0d2a3070de973dda6c7)))
(br 105
(k 8 5 13 0x10f22a3e84f4490f7aa3c415ca44d1d5083ea3b0743dea810811d60e4a44788f274a623d9683c96262748989d83a22817db143e87d4960a87b1c7b8f7a28309751d1ea5095e48cb42795edd9484ca771114b0fa3fc187d494d70743c989079292537686f763acc9e8c58a84dc15f626a9d23c950414b6cb479044eac245450933359e996263ac63bdc63882946f72d825cfa9d06d65a3c5f3d0f74a60a4862a65105759f631c9f98f057ba6e4a26cfb07563c5422acb478a0d6d370f7ab044c889a0889296998388b77aa6226ef22692b7652bb)
(k 8 5 11 0x1ba77a1e3bd0f94aec5d83de0a8b23863982f722a3dc7a9e45d8bbaeb758f0fa190f3bd66cb12e18a97828bb878478a0a3e1ec11321428129aee86125255821169d62c1546eb11a12f63608cb17647a86ba2341dd1abb11ac113927b29b19274eb15d61152b42b95b5d46b2c2251a56846abd8250576eb87887b2c7ea5249e4abb6ec4c3bd2e16c4e61e575784e536eb24e8888f87d0c2be0a4a45696dcb13093a73139487d4ea8d8224f132ba6e86ea8e0f210fa4591127b136095e8109922d4683860cf48989a758afb)))))))))))

def rootR1 : Nat := 0x2001800001000000000000000000000
def rootB1 : Nat := 0x1028148400000000000000000000000

lemma r_bits1 : ∀ x : Fin 216, Bit rootR1 x.val → x.val = 107 ∨ x.val = 108 ∨ x.val = 121 ∨ x.val = 84 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits1 : ∀ x : Fin 216, Bit rootB1 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 120 ∨ x.val = 94 ∨ x.val = 99 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell1 : ClosedState 216 (rootR1, rootB1) :=
(br 110
(br 88
(br 138
(br 105
(k 7 5 10 0x4fe367fa6c174fa810671de7f95d3611938a048cca4136494ece2ff4fa0c8b9070a383c865e06738ce555778954a5fe13e4746120e3edfe4f4d9c438883bfcfaa39fa1c49ad615e95093328af4aa0c3ed5e8d9489f5589b1069f13e24c27d0671b3ca44189b4c449becef3f7fb2c8f88ba34e611aaf9487d0833ea0441ca6164c498ca4308873e8936585849f36a0c8798cfdfeb7)
(br 101
(k 7 5 11 0x40c16e8d20e0eaf07f09b939ce4245e5a2de7e26c318ae258fb2ea547d864a0cfb9ca355f2923e1174688d3993f1439fccd06fb57aac3f8e64f898a6e7eff2662acce3ed5e53d4b3ac2eabe2e24a4199e06276fb05268efb939fc45e6245d1da1c0c276fb5793181dc67e8f)
(k 8 5 14 0xab0929dce614f298bcbc51bfc11953c0dfe4650745c55c7c2ce0649e527f156ffb199c9283fc5e527fcb48b9038f93916f177f873c0c4969294cac4a5665bc5cff1b07f469393ec988659ca354623703599313ed56139339254e4e20e27f7d995373f2727d8fb8b87f07f48df73f4d83fc6d221f645ce2833688346abc29d2a2dc3ed565d0f57694e9507aade363ed5e8d8b8f52447aa343d51aed23610691235464ec391268d57bee7e8f0731da4a46c83c749f8658da056a2466b13b40835a34878dc0d4e4fc48c9444e7e8196c5254f2273f5b8a0c96071b13f08f8cc6c9f9ae073b2524a5032b3e91b276276919f89d848d064b3f8dc0d6623ca32572d08f4b87da5c3ea8dff3f0195f72938abc3269223c98cfdfe24a7d272717dc6d36cf)))
(br 146
(br 105
(k 6 5 7 0x1267713e8589b15e737c9f42965213f0314b194ea0c41e3213f194187326d0b0a39194b1943ad424c9f3986b4e83b86d1067d39a7e1621c4993aaf4660eb7)
(br 101
(k 8 5 11 0x1dd56538cf19f074d9190f53e8f54c8994ec5d1e12b74c2c8cc4ca29217ac1cff272a623e42156919f823cfa294ee39bd5f63e62620c0ba7d4c9cc20e329d83abc4de561ce2611e55c4c4ce6e1034f5587d418559b6630b7c8a694b2129e558b7ac34b89cae32f713a4189f9749d3f839b3c329fc3fa654e09d408973f4d81dd37528a0cfc8a5b2461544650252a0cb69d4f89d4dca8a6e1ce965454b2a217533370f81f4ce810cea541e2c3dcc28b94d1613ecfdf242c20cfb512b2419329d183a4a3b3f7a8e51f03)
(k 8 5 13 0x41c9fc0c99822cfe068108dbbd3f4189fe0cfe1fc978fea340a6c44eca1f2a72ea441571b45d221233f7c9657aa3c46cfe418fb2264390746df6a34788f14d47c64d2a506a2acca1fc769a536083a6e4e0fea58c9951e9d2363ed1e07385c6d6e3ec8d98d5e09199d3f8187f2168987f9399e36915984bc5703f4e9fe4e23c6357c1c2da3618ce70b0ca46e7e246f5778e3034d9f4438ef0962dc0cca4a51d5056a2369121c49cd67ca054e4ac3de56f92362df1b9d82da44d6151a6a06564adf30313b25af935c1cfa09d3fc9c3ba36f70ca4e8a7a6e7f8d89d122244fe657bc2c2047f4e8a291b2da449d10e4ea9633035982053a2743265a4ebe64e4de36040995f33714a4aca6977bc2ca08a29932715efb7cc1d36cf)))
(br 122
(k 8 5 11 0x12418e3703046d4636fb12a254e220e8a49c47d4f03a6c5c49d0699a2e1f5da22e5399e9a45c7f94d4cd367d38c6420d173ee3613f8b8a5a791bb28f42de2eaa956c215e49d6e7da6ca41262e14e49e2e4914e8f1da714a87ca6cfb2d1365385bc2d1e41c3ee0f213f8b729209f41cfe531d040cfd3e99c85d626253e96908831572b99853ca41954b2114a295f32d7dc5c909214e8418ce510c6968e212b919dd32651f67394c1d5e13e3fd3f47c5c53aa31907f9f8266633f14f517fc741548ba753e0cf170a7a8be51d47c8606cb)
(br 140
(k 8 5 15 0x8f04086b7fa9d1a26cff2bc9493a3990b23703beb3cfa331361464567823d9f0399819c6b51b3c359921927d33bfd4f3b1330ce47d04116833915657a52228b329efa5d22e7107fa9efacb11a28c9b1d37d3e896bfd4ecf1989b2bc85a3c28dd2cf12e11ecf81ccc46d9e23d29236817fa9e763bd0714628dde4e8ef479f48da9c49c9d2bd1a3ac3f9ccaf498af32d1f175b9944d9660b71b4ac43acc1854642cb69b6786799c67a171b207394752d9d91b16d072ccd35b8b72044e53611f034ac7ba6d9e1a70b5b9f66620dda0835788709f40a0da6b78ba944a4e634d4e0e22dce70b3fd06071859de096717fa0c408717f9f4204facf4392e3fc33a943fe76832065bd037fa1c3fb2d361ff511ff1b14981ceca6a8a40e3a40c81c747ba061f40b2d1eb5)
(k 8 5 15 0x3fca4a3c42e769b10b9990b11b479071cd32cfa0994479020b69b216cb4cc9ca673b13949e2e99adcfaa51497f841bfd4a26d0b5a847d6f0b0e611f0b11e89e152ac990bb432c4da570342c08165c1c94c2cfb3315e4f87d64840a7c8f0775791e8d65c5c3ea3a26c658b724ce291a6533839290ba7d12f98893cc6529985929898859572726f0313a81c84cb25e5bb4e2e65a292b3ec8ba9c858479f69a29c7714f4d8b9f72121649e2f2d10e3f8649330b4db3c89847a6717a6869a571722f03a290b29c83bec918899dc49c1e2f4514e1de2f4d9090714ef7217332168bd3445d0b99d165234cfb1313ba573312f53d3f94c1c4de5e2569496c47d1c94c8d5f1796b2d2a27c5d09d8bce483a0c45cfe1f53a42d131f71747b2447d061367d3b961408fb44c44cfaf723b0347b2d4af9)))))
(br 100
(br 144
(br 82
(k 7 5 9 0x20d039accc858ab156871568f2490b45c5c838ab206cb4d617250d24b4ba1174d42845cb447cd4458fb4d57883156174ca8b8b8a322caf7dc0445c8208b16cc28f5788f86f7da8a03d4b9dc418ee67349043b98556f9)
(br 138
(k 6 5 8 0x97a8c67a2c7da028f11647a5428319928a4acd0a8106d5b5422832f1170b56ca445e5e1422bee7417d8731d66f09b9399c2e86147a2e16ab)
(br 146
(k 7 5 10 0x29ca98ada0c4c4791b5995608f93adc77aace70b20eb081ad050a2363ac8fa0c2e8a09d89adc23d6e611de11f0b5ba04fb19081a6c49e26814e84390b4dcc498a850a1315b9749893539a7427e8b778a308fa299c99a068b4fec281328b1a0458626998b31ce4eb711345907a0a5644c9d37abcfaf9)
(k 8 5 14 0x23e3b99c3badd02196b70ef4087747c7cbbd6e2025757a2c439969b3e8858f9779742ea3c479bc208adbea743e64615c42e328b87f4fcfbb0a2cba8132d1428482083393480fe4127a0c81a02a72ae53c64da0fb7c9b47c9a48b568590ee658379dd6e8114e2167caac3ba85062dd0e3dc6b2dc89a3339499b4399464587d9b50ead2a87d95b3114e184d64dc56cc4829307f34845ab440e2f19288a72268b0fe1fc49d16c30120a7448d6e8132cd41fc3fd142df139aa5a739b8fb1f71306533c5d562ad422b4b08a0ab66b1302eaae2647c2dda0ba1165d3793f4d85d32aae029510711701102399076786f0de811427d13326e020de7ba3e3269a982335334c055622f018ddd69a04d93e1642df73126e558a34cd02a11362a7072ae9b01aa813e16a6c64fb25e11e5d85bb423d162b8eda4a0485a2e7dc068a85))))
(br 123
(br 140
(k 8 5 14 0x22ca08a76281071b9887fa0c919ca2d4b03076a447da88ab1566f458812442adff4dba8a729aab097d354e9128c558559dcde8b62849956309dc0ca7f59861146933ba2c7d52cac2b6661228d2054e2941560215e8323e826f11e408814688d8da9c9211acf1bc7694e8f12e1bd062721a6166d478a320d1a49b38692173111a55ccb4106911334c053a408af1ad841a60246d344ea27390494e4ca52a3cad098c2eba569c51735)
(k 8 5 10 0x16d20e979c41beb24acb6d8437ab4ae46cd45066a2c3359487f14b29958a0cd42b6931f26a2965210aa115e8ba0cae361ff2b25a116659a93718aff28eaf95d0626fd13a29e811169d9aa0e2cc4b52b2c33137aae1623c2be56fd2564fec249d2b234df3589be429b1f5f5567f8ca40c535575514f1ba782ac53556778f8a383cfc14aab8fbe65a2940cb6db0d04b688b2aea60af41a74a682948389536deaba7c7e6b01))
(br 81
(br 141
(k 8 5 14 0x12392848bf516810e6ad0fd4590a1854201c50af5116652bbfd06b710233c4c91a2cd032f9a8cf316061ce116652027e9fe992b9013d51a8302bd3c92c8c7ea5eb332a067e6707f9948d4183fe5624e9aa5efd5999502a714214a46a0cce2b4a733d033989910aed39c3f5f618afb9fcbce28704599439ab5fa2347ecbdf64dc32c9440901204ae8b25e56beced3d67e8f12a32a622544ca1420516650ca26d3331083a9bd4ae22b3f1eafd1ea30ab51a0a59bbf481c65ce0cb291fa8cd844c86540d0481c0494a0610a872362a196033113249c8cbb44cd94ae2c27346bd4469013ecca30a96967f)
(k 8 5 13 0x4a42a33f7a8f50c2f94787dbd65325129768fd26ef9819330fd4ce6a15733a88ab96c065f1f2561c55a12b93a16824ae521752d26e96a2cfb14a23e8b1f72732cd60228efb7c8cf4ac9792f9abec11e5708f45be6c3251fe4b64e11a811022d081a290410a32d96ee46a467f417ec4c1ad024b41572fb092f38ccd139a848894d3d1f45bf45389196bfe5621c8d2041ff3b11aa7ba99c0af4b3f8fd214e740838a1dfe8b81c6453e5e7f8978934a8931f697a82813291a4bccf2acd6c64d52b968a79478994f2ae3f3503fa35ff032521432946cad1625e40682b326221d8a8f24a206563d4ce52d1624ea15060e23ca0c1cc57dca44ee9e3d448a7689d05da2344c51aad4588128298a35f6ff10a15caa2268b1174b3292f95aae7f15))
(br 137
(br 69
(k 8 5 12 0xad3e42adda7ebbcff029a3e328a83591e8fd051580bac95842bb455e82fd7788fd04a3a3f351ff2b558a0bbd671b2de282ad498a5095d5dfa655588f984568e63bcfa578d9159488aa3618aab2571bb288d9cd1c1be36315571f15a2c8e652cee27347234fa572791f07d47a3e431f2572eabc3fc95a8449925a3d847f8ad26f2bc18af49832cd456c943bcac47a068f417e9174d45168224cbbd1ec3257c8b72bc32ec3352a623432bf66a969de023b47d92b8d9fe6915e76a348f9578d8ab24b853fcee098bfcee3356d062b3f)
(k 8 5 11 0x23241adc3b88520c95378777784192a959be16ab0fa3bd1a3be324bc9789ca0e833f558a0a6b195981da8d8cbbc8c8fd1daa0c65de12a6f95aace71b1292acee21c24632ab2a31f021a66033f278a2c652b0735596e0654c96f4180cd4de3b44e82dd3b4180cd44c47d80cfd1eeb039bf4469bc8386f80a5515a0893a5497a563fe7f157693f32c22ab4184ee4eaae4a970973e8949f431a3d9614a132573286938a3d5623c8d3984e9bca08ab3bc7d061dc4b9014a596264e67d0a55593a1a4399bc86504559de3e45475aac73a7526832091522e22b4731a3c3bacc4a48c8b67147aac7e88d959f2559ccbaaf))
(br 151
(k 8 5 14 0x77a5aab14e4b47c9bd364552955a541eb25838ef5947c9752924a4ebf448891a88ab2ea53331013b65a3e53a3e4bb27858ed2c283c94929254ebf441e4b271674066b338c836aad2b28255a4a41ddb3f8aa5c17535378b3a89194e86f25c8aa7e9b83823e994e843c7ea3354fe02eb2323e51e2856623d19454e623248bf556af1224a8ef203171fa45deafb4394f06f8a93114a57d153f80994a79173786b4c8b7c5df6f51df1947848a0426602408692950a6f2026791975a1d664d49fc04af0993e8993ed0a3d50122a9da152a3ed234399d360ae4086f202494aa6c4c9360f542c5c429154897542455294aaace71b)
(br 74
(k 8 5 12 0xff41c839c45091b41d0b21761a590712755c2c3fc1cce30b55a86520ab998ef8dbfc3fe7e59567030ce1df330e70345959968a2a9e6f24e8f0b34cd2e370b98bd44e8a2c9e160559de662ae4f4d14181d162e27427439d9cfb93c2e6a2ac958d73315727095c5e4f0b41c85895a2cbcd062f4b96be4bf93240c55c9e2e53d4d4fcb3166a78d89d51493c5e6a2acb348c22d1e2ccff17155a78ab7aa5b1ba5c049992381a2e2674f33d160ad99a2c45cfd1e4fc9fa2c83a847a83f96337c2e6271948378572351731206c57f8e712737acc24e6f98a6c629674b8d91f42d272621f68b216939dd1f3510b3fe5253c50c9ceb0574888095cd28b47c5c1c52985a3f2b1f64b8a2c0495926fb45cfd5715)
(k 7 5 12 0x1151f21236b3edfa0697fcc45686b3b9762a8b0e79fbac4dd1542c0c33e4a0aeb313c7abfc358f57c9ff2d08b59c0c7abae2e2950710747bac388fd59c0e323fd2d083bb52f3f0ab0f5949fe2e40c4c55b3f7fa2e2a46456a2c4fd8b3587d119a09adfa23506b71de45aac51c52bbc29632cf4587a9a4573face374b)))))))
(br 124
(br 98
(br 85
(k 8 5 14 0x11f21c95c4c9588989abc50495a967ea304c4de97c2c5366244894abca2cc657174a91f51ccc4ca2e1027392894899202989bda70b11e2526f12937d15a7174a842cdf2b13544abe2647c47c4d47270a526452a6b533b8a52fb390ee999034d071a988722edf35a7820d323d246858e9414dc4c8a6d04a09414be6a3d37cc493a961c42aa044bd034b3b84289993d034d4d88305529a3c479c447847df6f73122c2a8999bca59886f0aa8108127a96c277a7961050a069f27958478bddf50a6f142aca0440d2e832585822d4b312731d26a8908b57cae26f7)
(k 8 5 12 0x116a708ba5666af1a6256d397820e031d7b88f12647cbc23e630326e4de3a44c9bc751ef7658699bc4952769cbc92893cc49fc766ef74d844e5626ca247c3e99ccb370999c60f2951a6442ca304bd971744c7b8f749d370b47986623dc4be8a3fa8c44e72136699aa748989525ecb8b85d8ea3e0244c92a3af711d9783786f83c951d7ba6d02a5039abc9392529f2785b4e5e133012531f0fa22d1e2467194c1d460df3112f9994193853a586f83c940df31040a0c6f38c96160de95c951fb7a7449e3a2852b0df2785cddee9f))
(br 101
(k 8 5 16 0x10b2ccd324a599a6295075797441d5f330d38584cab5292ae3e22cb3262263452632d4c837dbd1f3f40de459592b0eed398ccd56af8ba54839022bd3e15328b4140c1c1a4d601a994d64f409450d6f547c5c23e024952983ccc458ac903339f8949dd3e47b4c22c7ac5e5224a5d47abd6e4fd1f3ec69c2c47d2a4949569c5d560b64dc4326e8f32c5c23e0283ccc1bd1627e164cc4b6673f27e2ed313737acc23e6f0ce958b8b695680c5d1eaf52c84514a1a048f5b8a522d3f4b92923ca523eab57826eb745cfc4791f55abdfb132162050a4053713781c7c98c2c47898d74af2987f2bcdb139a81f6c298ca42ce1737928244ca1cd27130e20e265398379fd3612e3f9c43b9cd27291351ce26af126216999487f0998991d02b36788310277226af5290b12f1f11a47d4a2562554b2bcd41bd2b410ef2589abd56f7)
(k 8 5 13 0x8b0f74cc4c378999a8f70fe933284d532f785ca489824e26f74ca7444e42257130858990b929fe4e47c959252ec860644c438ff4b0998991dee8113a226af498899133f0553e91225a5b83d2c9392d83cad4613383a8c8586f23e0f21458a51170726f0b10b47d2c4a60ea326626623a8f9f84ccc28fa59ac4fccb2b282998de2665d27f4b47a2e0e27c9993f3f266ab137a2a4b4b8b89aa4a4493c92c9c4d52b11e52c964e9f85c85a6b7)))
(br 82
(br 144
(k 8 5 13 0x11d07d9790337a6c41d46812ac1029f8189b1ad294760e4649f85a3c13a6ba68830ba8f348479ae3a2924f49c20c525da29a24df1f0fa419571072737a7e16b70ca11d80a3252e0f6d1ce8e99480a3a8b4785d216e91334760e4cc999be16890809963aa35b84ae1632ad442a3aed2064d49aba6172559b3c22c89184de23a949f52e4948fa0d021257b9bc9755840c04535d24d6330b13640deb1d478cf22f1d081b3d2f92881b3d16772024de066f598999338ea3c2d86f80a7c20c37a7c93a3e16d311d0814f89fafc5c23f4da9a3b338093f4cc948cf8e9960e8b5b816d2e1a4ee27d069d1018b9f63ec4ce2f1d22e953b88bc7506ab08bc065e14580c5e3a8f57b2c5a87bc2c85cd48bc75022748b0ee40bac92a2e28695c951740c2c92a665191773899d5d3e1074385cd632b9)
(br 128
(k 8 5 13 0x2ac55cb434c6c3163647e5a7d1461f48f9bdef0325a349025592f918a348c2ae3f3f62ccc33848d2d16272e965c5c47c85a656e1168f2cd6a4645ad44408a996a20516898f88f11a8b8bba411eb5759172646f578811bc54dfa6915e8d45c4c5a899a2e3223457cec1bea68b8fbdd962ce20437d9e323ee26331fe464ff348ca42cfb4384dd15033b1468589f28e66466264ce2e3dca32547b93a771ee519963e8b62cd41f54613265107428f745a3d6a28a8108f5197433881dddee204eb44c103779fbdd5626e55ddd4699629333dc972067b8e9316668b0998988b2cdd3450de106f72789b4b9133a51653c9f89375c4c4593357ba68a8f04cba55e265511333f7baac132b51514c845de56b3f7bbfd971d)
(br 152
(k 8 5 13 0x2e42ccfe24e8daccb93788dacc7bb2cb93bc2c9b13e274b9ac92f0b981a1c1de966589995bde1654c496a6ef1663fc7dcfc835c8488ff289dd973589842e4ab31f6b92ce7b88d3de674d1667d82da8cb39590b17285a4b4b14659cbe9e2e5ef298dbf40cb9abdcd22574b0cb57bde52234773a48d922ab883122c581bdc8589d2e4c581cd4518af7bca69e0a3a79defd999333fd038bc6426a9941a1606b8ba5596f51328da06928af6598a2073908d89333ba5168d5c89932cc51fe3fe36b7208ff2e45ba34a59243fcb981ce465bd4c31d)
(br 72
(k 7 5 10 0x1330b3f5190ee1a474c2e4a1ee8b3b473a8e32810e9465063f47ec4c184d319478ab216132cf3ba0566cb24a0cb9ba268f9c87ba0423e072508f97c5c34d133dd961a665c2c1464a45bdc658951e4948b51cd632c5)
(k 8 5 15 0x14622e2e8d85cc1c818ff74d263a4bd1d04fa1e2efd9488e9fb4919e5bcd44588b3588bd2dfa474c5044955eeb50c54586b5ad2e064bc46a969aa0e374d8c87da8c8b96620f4d237555c90714b41adc8bb2dea13395bdd1b13f177eca47489ac2e9a4ac51ca5fa41c8990797ca64e51d2f4a425697a6a417fad4a6bb6364d50709f13eb77ea8c6994f45ba66618b4d06f99cd5ef1909f4be2e266ed8384fa1e163d44adee8ba36fd9484f89f359044d6267bb2ca68f72271b9a89ac4c91bde56218cc96c241c5995d5cc4c20f3f2972b5cc9441ca5cad731d1330c73f7f8ab359071fe8394885ad4ac89f9ae971d5b8d365bd416b2f25e99c2c93c4dde2528ebdc468a397862d351d7bbfc928cf768f78ec4e5624a495462e5ef1d81c66a281)))))
(br 118
(br 92
(br 138
(k 8 5 14 0x12b85ba44588b24c8113933e36873492948c0d6ef998e98b90795a2caf4f891256e91429581a6cb479ac4d1a095a7cfa13e8146a2c74c6e162cc4d53ea32566746caf9788b1272f0e93e85aa2c4594729388911c88b0faa33a5029f0929ac83a1d2e21c4fad516409a4488e940a367f61139045c6d0e3aca114248d86268d14657849c4d6e24c0e65189a3516ad9a81166b40a343e88da1d1a492361f5461f451beecf390de5b92945ab5de10616a67559662b4822ac8d15648a5c58d6e8b35c4c4f89f56840a7cfaa32725689f3e8ad1075a99d2e234b516ea38d856c4c56bed0745a1e7f41)
(k 8 5 12 0x49c4c28e5e4be9307093abe262271b7fcd441d1607145cad563fc28e5e1172b7bc1d3eb51168d895d44da22c10738a8e7e4590707145cadee9f29220438caea227289a0aad6b1d08d5586d11a5ba0c8a25f1b8587faac8d8ff558f722d3ea89c422441c6dfe44c7ba3e161ee8b6790b49c85bdd3e815ac64506c203bd2d26cf95855cfc49ab4b0c5df644c1c5ee1c54628c8ebdd1610e8b28d6e2749149cfc3dd3e3dd1644c38bdd2627d472b838f7236758e947d16b70aa8d92b7baac10351999513a64e0da454cd277ba7e1725))
(k 8 5 12 0x11d23a8fa8c28b150831913f1851f1d7f8950818ca428f85aac8a88311e5d36820d426d90885d443ec99a8b0bc1c8426dfe4ad218595ce21cc298de8f1d62435385a0c10647a2dfe3d47aa847aa3e1657090c55f6a740a7c4dd1e23c4191e11a47d063b2708f50c55d226a9d08b4ec7c9aa4e8f909170f550ca411b151431d7acfc26e718ea2b59232468935267ea37fadc4fc998e8810898dc74226371f0e21050319046d131940cadfe27c8aa060e24220656fb14b4765629623e2a25dee818cbfc455024fc1d1612b3887d23646cac661c48c885959f4b6a32321de2a08d8a9f4c22571d22a1a6322dd84e28b1164a547075b83ba043b93a24c7729624e6e6b40cac124a8a64819a9192832115a7f9bc6d66cf))
(br 76
(br 142
(k 8 5 13 0x11b2370b11a988a0d15076982bcee1168f39d047fcc4cab708ba090a9b84c69f333de167fb2c3291e2eb1b5b99615ba5946ff32e62f526e53c650faf59f81cd1e23c20e86b8cfe8a657489f832bfd36a307f8ff4194f47cfeeef75a92711f3f2cc47ad59e2bca8c9c2ce6af70ca97865698652cc96c4d1615647ddcb37bd4c4288b08fa79cc23ce2af24f3f328479664313f32abe5e4fc8fa7eeb89d145a9a60ff3f7bbfd960ca26ca7994e75124ea78ce226eb4588769d1404538d44832d24e4be371714e4788f8d91b51c0c8d82e8e2775582ad3ea37f847aac7fa5e9b2a229ef7b5889d45ff5309b3ae5e77156a4937919511f49ba6dfe3fd26a3bb9131d687a1cfd8b01)
(br 148
(k 6 5 9 0xfa496824bc2b50e3bd2e62b308b13132bdd670b11642c55c5d49a08ab051ceedaff42e62c520e13e834090729f0b20ea35b90b1d7172164fcaf1fe8b8b87fcfd0b98a5596f5)
(br 154
(k 8 5 15 0x5ad0421642d9eb332a444de4e8190b4dcc41de262a621e6ef7065a5a3e8b8588742ca78d88da274106b1cd5a15e771cca332cc56efd0d3b386519c23d315bb4dd227467d465e4dc41ba52f12f25e2adeecb388ff2ad2a3dd060e64eb2c558b54bc55bdd967115683298811566f1fa73098d4cb57ba0c255d254cb52bdee8b32d3c5b88b27c1a49f7b8a8d565eab629de3e40c4aa2c57893abc99a2dd2cb0ab2d52a2daab74b4e2e12f5ab2c1d68b28d8a153459c59623c24c97409163ac2764e730e2af2e2692451ecbb0994599273ac9688f2746e33e8aaf659de270108f85901518eb14593a4b0b10b98a5596f5)
(k 7 5 11 0x12b7b823d2b5b9ce4e2d6370b04288f2ed156b032363145ba6e8da14629866214649d671b22639e9e22ccb83c5c5b8c5758b78f8ff0cab78d8cf8185bc6d030cb97c5e9f31a291b02e96eab8f8b698aff16ab789cfe5b0107d1733e99546858a3236ef89840e872544c44d0a438fa408df1b5992713e55bdc4193f458ef51845aae571313a4ad1327d17171463f92b29e8e26c26cfb49409317fc6d8afd))))
(br 70
(br 91
(k 8 5 13 0x15b154a4a71fe429fa1a6b929c0d73f988ad2e69283a2e2b410fa39a848390727ef56998444835c0487538949297ea034508b2931b206324067e95c54fa253072370120222c80907a09f67e4a6571569a8c19f3311719286ff08bce4ab019a9310a2205730b133267174fc98c2d571d8aba49f9024fd7210315948859de23763205fa80d14478af4194628ddf1510612b39abd966f1de3fe6a2bc7fa3f3512683cfe2a46c42c55023ac75cd4276021ff317ea2b3f65a2e822823acfd40d148c9fb3515e758af93b2e2f13)
(k 8 5 13 0x7fb3e82409940ff338f72bd055650502851f64088d88b89cc4ca28a12f454099652fd077d042755f1789822d02ab4282751b85cbc8dc4e6b190724591313e19e4f94d16e940822a048750869089bedfa44c875697d29c14d268b74946620963a5264e445ab5fe518e9131fb310cea19489734c46d224d6330b24e7786b9f88115d1667c4c4f9311fed3236fb0777fa2d5687a0c547f8ff0e6550489cd2ef7678e91194e91327e509fa951199abde52cf202285137d84d5fb130c29501cc566ae98baad5ecb))
(br 64
(br 142
(br 91
(k 8 5 11 0x8a93f83a8c89c6ca88e98a915494908fa5069ee93288390790c550a8b08f499459f822f5399a2c45845ae2a49f68a7fcfdd209994f0193d44538fe30a668b08b4a60e0feb507f4cd175380cfe42cb1078a83d62aff08b7aa0f3fa591f23649cfc94c1c2d4ba1ac9326f339fbfd461515a9333b88f1c4cb010de15b9fad51f079084fcb93ec542ba3e1dd1e2bf3f0ee8f8a94f41cda55266379264dc80a6b4f47995d2d3)
(k 8 5 11 0xa8a141754ec50e20e2f5a989dbd52b5188f1432b2e837a3c90a025d5381cd425d08539d4ca3219455444fdd3150e26d099a2c4968228e56f78cad57207d3bb4c26da72f1161165d4788b26d0a26c8b80bdd8a9f1217a93f358ca4948fbdc44ea22526f7b8899f92144ca7a32f72427b9551eb565811ee999a2d1b1168f91947b4c4288599a2aff27e11f0b428227414a56a92cae32f75c91f23246dfe3ac8dc5c91a873f80d2c8da664fc5aa2f1b80cbc22a8b4fdd6406371314942ca8c947fad74d9585a8a7ad6ef3f80bdd8aab))
(br 154
(br 91
(k 7 5 13 0x22f3f1179fb4c459ce1e88b2a84fc64bab502ea2e3e73994504e78fba4083226eb1fa2845b3ccaa3032a97413d6361742e923174ca4fa8e2aff0f58d88b2e546fd115698d31fccfa5873c0423da634ce723e8a195731990869a3c2676ba1a2c8a890b4d726d74c2c4e9273f64a1cceb8b847b2d6a2bf3f10bb8ae51713)
(k 8 5 14 0x53b1425f190cb0b47893c2d171bc14119e7e47d1602b5659212261a6b54791b9288f459ff1911674c5446e56448cafd5c84585c976677111f2570b6987127f1345c548988bcceea1a68f8a89fc4d1634c89a2eda3ac23e331313a1748adbdd72fa2c058aab0eb9f81ce33212a8399461c45195517191164191550b4d6a2b2fb0ee7db4c8a842cbb1569cbc1370316aff8cbdd8a9f25e73885ba51625e46d4b1966f85c9453a7439cfd5389b0fd53a1691928a9d7c4560646dfaa995c81b9c3dc94974af0b45995664cc0d73b51c6c92bdc14e2122845a08a70e28f4f8f7505fe4847bd3c90d16168b23e22c7dd4e4223e9390439d4e0a790a2cca5d1164bec2226e74bebe4fcae71a2c042e832cfc4ee8b1b518738b9229c42092b406c25d45c556acf))
(br 122
(k 5 5 6 0x38a1ca32ac4f90bbe883a8e9ab7059c9d5613f5bc1e42cb)
(k 8 5 14 0x2171b14995bdc46e5ec52263bcff20ea3a6d148ba663be368394b0de558a0b3e272b7bc942a842c7d20841e7ea320e7dc84ab613890b4bc33ca38dbbc62a5f3f9284fa2639c9f51a2c28d3e73adc4916a62df462845b150e1f54671168ac92f5caac5988b5cb3c46d3f628b367c9408745d6434d0e9f6288586b27e9397d842d6172127e13c49a5683c85169f5c890a2c2e642b5116b3679c434d6a1c4650e20866b3ea7d72a32287da7c2429fc1c4fcaec2b720e1f6a1cfc99a0f214592152c486970b5b88b59b3c39d0b1ff2f28b4112b6990b44d17715587f0ee7db4c2570b69cbd3ec52ec5428c4b946b9b8842cfacf146b713f42c85a7ca30f74fd3e27cda4510b7b996c2b992828e369fd2c9782b99546b307d28ec2b98a84f8fb52e9f1746c39cbd8afd))))
(k 8 5 13 0x4943150e16c67478ad4bd1349c5c5b9ee62a2c44cf75587ba7d7249492c4c899056e6d156314acaaea66788b4bc8d820d72b745c4cf722e26d162ddeb59388ab0ff4f956c508b89adc27eb77fb3c82851fe227155b8b73145b8cf7fc54678a9aaccf898c57b9450b410ff6588b12f3783dcde8f9b8f759dfe9f22e1bc85b391326af72269fa1516ab62823cfb3f45d6f01116558af23c45c94abcb5b3aad9610a8b05aa2ce29f5c82d4e22569da4c37883a15268b5cc559e4ac45c1c5684ae675538ca445e52f5085329355362e99c056f21)))))))))
(br 122
(br 100
(br 88
(k 8 5 12 0x3ec266a53ae2f6120675c6442c543bd3fb08778eb8ddd66227e838a91b1d7191950b7d20e14e8f8b8838d84b964ef47c2d647079485aa0ca78c949236479662b4d2662168a4fd337f83992e8f093c1ea2859288f1d619d2e711d68d22a758eb47966858cbb44288dc0d6628b170ff03758338a77789b38826e4f2383d365242ca8c1c42d1e59847c5df212b52e9b5183c9c948919f8634a494cfe8a1cca1d8ea30312359c6e4a7d0246a3298384d0b2752a25d6621271725cb28d0b223493a0f4d9883fe363f8c33ac5ec2952485329c3ad44ed0f9398f941d1e7d92846c861dd2e9509fa5c8a25c9ab511e29c83a3c867d27e15cff838b52884ad1e7d7c8952d52f4b20e13616d1e7d7c84b9fcbce32d)
(br 81
(br 70
(k 7 5 11 0x5712e95102831d67c92946e7e254a79587d99c6b29e2e12ee112e25e029512ea727cbc3e54e21d423e4a1c88974ac7c8b9168d84b964654a8591948112aa525640a5eea7f10620cce202835288fa54a71ad2eff107708c2404eb1c280c54455c240cac1fc614054a75c5d6a8f)
(k 8 5 13 0xa6ab216aa5a5bfc2d5ff3f075545ff1710152dfe59d4c8091f438950330d74b7fa944adfe973fb0c5460e30c2ae6a9fa1c5aa3e032f11e7f861bfc8f838928a89a4f98b986a514e45d8695a58773143fcc33ba943898649880b0d2a75978f4205864fc95a5dfe52c4be7e524b52929596bfc4550e8f0e213f439c447a056a0e19fb0c9f92d59cbceb2983bb412e7f398690d27f12f76a5dfe09583bfc45a6e186464ad1b52d427f2b88a9cc399fc838697ca3d2646c39cdce11f645d0720e57709d445d1b709a44b4e63ae364549fa5dfe7143ab43292f429457091f1c31b958e13fd6520256cbc50b0e7e21c30ca421e5e855992d4b84c86947b1434869b89943f85997b8447cd226a22e2e694791727f3532c054afd))
(br 74
(br 141
(k 6 5 8 0x404a515a404ad36a9c3867e2147112d38a9cda1b54ac311730e024ac4ae2a6d3adda25f2706748a02a50e2808ea0de670ae8f509b65aab0ada5885618215426f097a665b01a9837cbc42d2e4eb3)
(br 150
(k 7 5 11 0x42c25e7f071fe34d5a4cc53986d33684598669bfc455a68f0cb455ff3f38cc41b5561cc45bfc1b652ab3888ab4d1ea1216217273888ba872923d422950720e24aef9cc2ec20977fc1c398fe22d1e23ddf0b9887341c9f9c4538b5455568f80d2c8593f839791c4858ab59d852224f171ff3f0da8f5088f0e649d56388b547a5c4c91e9fa2e032f)
(k 8 5 12 0x8d2168bbe429529858ff23e0ed31561bcc32468d8388f1de771df2985a5ca28a5c960e1bc7f23ca1156a2c7d2985865a624a6668b11e59cfe2eeb14a45c8b8fe630ce45c7f31cdce630d1f7f87d21645e6e0efa6a3647671de2cc52bfc619ff3f8bd2e53032523ee2e1313b556d30b51f298d7c3b5566f69a3e1629cef0ab1568f85b4c4a62f3fa59291f22ac4f69c2c9fc5e5f270ff3783baadd611a6f06f55c9ce648c81d644a64f2f20775338ed15a8d29e7cbed164a45a986ff0734be523b5562352920e534dae12851f2b18646be5a62965708d4b8a161bfc65a3e7f15)))
(br 67
(br 151
(k 7 5 10 0xab2031522a52be4136813fe2b3f0da7c8c3166455174b09b1c62b3f3091a972a67d896c960e28446cfe2ad31164de2e4fc47d2e0e4652511a8b4fe02eb1f68a9d64b491cccfb52838aa72d0c552bf5561f49fc558613c22c9f151a66d5384d14e968abc0445d56677ed4d671b)
(k 8 5 12 0x3ac7f9f44096b45bf43fe5a3e64640d514b43eb4e4b070e20a796be66630d2322e06262f975c5c81931349170db03618a17c9331ff2d0ff968e15ac8c7c986fb9fc54568e17e8fd1672da9896d84759f75125a569f7313492d07d7eacc36a2e3f4c21433f7dc55871b075a3e4a3ec5287fa7853a2c46a5ddf0312e2dc45a9e06ff8c90729e15a46a2dff03123a7be430e0611ab77fcfe2a1fe3f8b31fe5b9fc0c2ce7eeb094bfc929159494a7f81827a04ff9fa2e2e22c8311e3e9848d1fe34856a2e692362a3bc349cc7d91a8336a9c4588323caeab1428b8839f89936b0c2033f0d2ef458570fa613face374b))
(k 7 5 11 0x22f4d45456be4479f62347fd2e2b3f1f24a49323e0e48e3242d07968f927e7ca362ad3166464fa4693f2469b22a27e81a5accee26469bb48ba2a46b2d1eeb11e3855a196ad09933aacee3fc6989fb2c968f46a5c3f6023ec59a647790a1fa94404d3a99f66f4d92d11733bf4fb5586f1a7533ec80a627daad1e45d2316753246fb2354f1b)))))
(br 105
(br 144
(br 97
(k 7 5 10 0x40d070e628c863e54e40ebe9f2621bc2d4fa1347137a048e9329d83cbc519129889d8189d13ae14a60f1f0fb4082d63a8108b5b9f69d83cfc35852851459ae664fca59ad6e2d440912a5050bb4ee9508cd25da4de3a7d51841df69d27eed1024fe0e1dc4da8d2f1d3889d07394a7e1f48352cb4368838ead532ff)
(k 8 5 13 0x1f3251f6204fa9f07d12996a560e9911d1f62a032d4e668383a948e8e14f892c0c4fc1bd173394a3b074cab48fa4e47432be6025688f1f2893e89b84f91f277c893c7450e4ef94ec0411ef92b71d32a5a47d170726a4de3a47e5a23ea545bfeba27ee11274ea0ea525a41d3a28b07207533ebe64a14b56d06a52771526f3f76adc41d1e028a2e5f0796881c8c3ec543690e21d4611e22d5a1b4fb535bc1dc24544664651c31c7e2a2b62badd12ff7689f0b79bbfc0a738a7d023fc4c9b50f232527fc5413f43d6d6e2526b10e28c6d5bd6d33078e8830817fbb52d12d3e83fd6ea3419a43bc92a1cfa1bc1be3eff4d95626eff0d67fa530747cbc1fe833488f3ecda3fcfa23c408e936a0c7d8da7c208ca3e8414cc754ab5))
(br 116
(k 7 5 11 0x24c970a55aa3ca8abc2969a8ea63271da47542a2c548ea4a046ab6629908f52c964e262992a3336592f0ed4489f52c6d873509d9888aa3e9a098a648b9fd4cc38ec1c24a9d1196186d2d51f4d5285691ab710246b0e6b03)
(br 81
(k 8 5 13 0x812243391da8a950109f8aa0f2b11d06b40c547f98d4a26f1d40418cfa4190121c553e12c7f98c4c9c4809019d907455f63b51d07d8a8831f4eb8ea06b6430ed419125743cfc3a9157c87cc74b55587d1fe46cff80c753229a2663b310997fa0e26afb1ea454ac516a76847602651018ea2a813e92511a2347d40c053e475078f8ed106a50a58e835a0c2b8ed35a26360ae8307d8e8809f4ca48d1a6b8acfdfeb725e8a838a531f8392f4048f91d999310cea58dbfe6a7c88911a4ce6e4bc74928ff96c1c8e8894691b709293fd420ee7d2924d40c567ec3)
(br 74
(k 7 5 10 0x1fe94a3494a16990ca5289d918a706347a94ab8a89d0a5266632d25a494c695cbe16af08f4388087fa1cda9b4c90112936cad56b520e2950b06d3bc7c9694b1b278559b5fe3e425643c556a32b8443a850a216ed0def91f24e8da76ca4e2c3)
(k 8 5 13 0x85a7e9907c9848b4783e93347935364c498c743e51f0b197074c9532169955b1442d4a08f83b8470a653653956b51191170b9a8891128b1c4de53b0c528a58e89f50e2a13eed0c2a58ca0212c7d246a1c754b818992368a91592b843862a2663b5922a1c436a071d1f6184e315aca7e7e0e3290e31d042cde6b0b03ecfe3a145f31523a1f2713093f3e5f72f12f8e88b9a8714048b7caac778ab0c23ea3e72a52460a29d14b2d8d8b50d6389073fca3314063a996291524af91f2714fc4ea524a51b4544ec0c44a5a7c91b81cdd3e1c481c75159fd642848985840c1e7f2f618f910716aab27a3c8d821ad606ff0966188ebfd2623b071da1f45645bfcd73f08ac8df209f0b41c92c0d1e4744551d5ac0dfe3fc8d915358694542d54d36c75fe8306b479530853586b36c75fe719fd656e87)))))
(br 97
(br 159
(k 8 5 14 0x22c4b8e94fc0c458e98e88ea8e42ff04fbe4e21078fca43a9371132b99bfd4641c588712c5da9d13207f4da8e2a2567f2564849f9bcce3aff4bcb4418b72b88ba184aa4a3863a49458c74b71b09570ca4a688d22ee194cde06038a249525c9650cb67f256a1a2c0b1949fe9e8316236a3a12b51c76433713750865897a1ca5624dcaccae432d7fad44b64226a12a7f94a94112254d76f96bfc7ea062e3e44a88d3f5032907f4abfe2a3b42da810faffadc843f87f106674084a90dff154b81da8943852994ef5b044cbc1d88d27a1eb6671fa254b14e8952056a04a9262ab112a449474b468b118aa3329fe36fb)
(br 141
(k 8 5 12 0x3fc4be922548b219bc92a564ae2e25755051c74caa522f29a7880ce495ca5fe7f25e52c9f5262e4bd2180858a0d2114b2b7f889254e922c979d26710144a8d421bc4abfca7a5715080cbcceb31fe406aa891fe4852a25616e3e7751a95572d146235622c4589da43958810284aea37fbb5123b4e92c4769631f1572f598534b3a7c9458a5b490b1a4a34279462ccde42cceab1d226aa3bfe428352c643394227c951da27d1ae945c90a1670c043844aa8e8da6c0d1219c11a8940dd26f1469f1d22c4fa4050616247546655a9fd4b3709acbdfa1ff211c331448951634714623563178a86724a469313287fc852a24aa3589fd4afb)
(br 129
(k 7 5 10 0x9524a2547fa8e527d0953fe529d074cd5128d13e1663288d409fc47656ff1d24051b3745ad428d02588ff2963a47437acc51c548e8a3949d5420b17fc74749fe28e523fe3a7d2752e14eb11162027f3a49b937a79fe673ea941fe675189b9fe6774a24519d258a5d1b19)
(br 153
(k 8 5 11 0x858858a9bc95bfc3b60e4865241d0114b217f8749bc2549d7c9c5421d2ff14b2f1214a9f2990957c9c5572d07d749da42c671d2b552837a5442eae4aa85f3371298a833c04909d35752c644488a8a8a054b1d41c9b85b4dcceff5a822ef99bc7c14f2d08d96cdd12ff50876a849509f4086b1ddfe890d21a5214065a33a9408952c7e5af955a8c2744acde56217374f92d4549d13b0709f4ea9b3597851aac3f66a485f23a5328b28b2b8f92b0a6cae3b3713e8e88ecc44a537079094d4842c54e9b850a8c8b1d95cb5fe97)
(k 8 5 12 0x4ac9a91595a6e7f0de4666a4d51d465fa25a40c06424ae2b2f0ed749215888b1de3a4ac8b4cbfc3fe3a7d897bb6324ed2b276fb8a883cac97bec8e84bc7df24066a6512b8aaac8c8978f93720f1f90bfe5a1fa4a62b2b08996896a9496c556a2548946c5c559291572d4b81ad56775282960351052aacee8b94f2d1fcbc9086b1dc2322c62f2d4687d5a9fd4a29d3715129c52c765b2b4b85265b178abfe96a3)))))
(br 98
(k 8 5 11 0x19c276c2991f26f1022b51d4cad48a8992054a48cb51297ca64918815a9331b39aac7d8b54c8f95385a8817d87dcd5071b038a05428b4f8a509d50be43ecce22dde22ca5913178e87fc5c91bee6a12d8b99d4b1b071459530e28b7c8b508f26a14918b5279c62eeb55a1c3a9f25a9013ac21ca1ac916759d44cd16f9558389f2651d6ab23ab54c845a4426e1de532f32bec32845bbcd23f47e9a426a4f968fd4b4ce9980aad4aa3)
(br 88
(k 8 5 12 0xaf0ce812152d12314a9f81a748390713b213f8479f48aa7e4b5788a827e0e9d909fc23d4a2428113f2d3e8918812dc94919c48c92d3aaf41bec246f922e9d57aac9093f8a84dc1c47c5448d365451f29a6841e4e75d440ca7f4d9293fd1f3f8e87f96ad44791520e74944fe19c7f0fea706b8a8a70cea58ca3e0612d8ba2afb16e3ed4b190ab8b91945df649c9398e0f2357827f6194a3c454ff2315147c65d68d)
(k 8 5 14 0x1fe39a3442d3f4ea5c41c24b014ecb53249556b308d4b881075a3cab80c753213f3ea5c7da028b52ad4116818e813a8157bec384814ea5d3e1334b49d91c1c1bd5e0de399f44b4dead83bec45899c1e5a2cc94c1cff8ead53211d4bad44c832a5a998e9fe45df69d558972d4758ab4b90c4a41332983cb5194b92d0cb1d22ef95591d10c8b5accd4a2a6a53ec20e13e469d4c8498fb232694fa755a9712eab0698e91d5583fab43f89bcfcdb1d4c87d09491e8b97cb44b9171d52ad4d72109490732abc3f8b396ad53212196ca485890cb47e99652fb5283e65a25f2785a5c9a8979bc98a665a2572d1f2fb8a90b1f323067418f91f271378714ccb62eaf55883abc8ba4694894c5c2b9572357b851a9504ecc48a86d22e518c8ff093a671728a366224e81c65034d52885a5d2d119819278595e8d9a9193fe3ae9))))))
(br 118
(br 92
(br 140
(br 123
(k 7 5 10 0x1064bb0c388cf4088b2532fa5ad48e8719492528843a845a8b5979c6967514a24d0b0de4e9234f88e93a9367c954228c7fa6e3acde8b5a94b13acf2160fa5d1aa7c0e28b4fad423ca340a952e21627e4a750a5bfe465050ba6ad40ce4540a95572b)
(br 81
(k 8 5 12 0xb712e9f09f77840a8657152b44b84d8a9151129795843ca47590e5d2828907f99ec630e3616c674585b19c6ba8a05561d68f46c1add68b0eb8d8eb10c6ba88711d66b0697595516814fad455895a5f4b23e41889d2f3341458a384d2b6833525eefb187793efb41e6613f2341d4d04319ddf639384fbec5049f7fa0e367504f933bad2495d341067fa2e2e5d53395ce421e661df330ce1f73347956c608b150ef7dccc47aac4e5338ba0d1623cab266ef8dd844ce2e20dff514093309f419564f3bc475122051e5355649c408fa674bcae22a5)
(k 8 5 14 0x9f3bc529de09f7d9c59e234ad1663fd9f358da2c42cff9a90b2951577a5c2370b4f9662664953a9716a33cb39ac6d8601d55efb99cd43ee6693c952614e6191b22d0219e75cd47e8a756c55228d1024791619e8b7dad40d41f62a454589d498b5a889d045cd62a8d07d459868248a5cd62945a85a9c5f6cf20e275fa09a529638aa2cb49697dcd666971663385ab3c67b0cb39ac6d0f2f24a5787d2b44792f45bac23d0242cb3a0882af8a833aac5284691f112b495a96ca2ad2baa8972567392d4452895a854192a74275f61d43a96d56af9387fa2c8f1156199ea1137538da8d1feab0b508d52a2e762cc49f0b15a0bbc67a5e20ca3d04cf7fcd63713)))
(br 125
(br 146
(k 7 5 9 0x13313767c6c4f91557c5c4ba5e30c8ad548aa848ad06273f19e12357a4e2e49d0b15e889418acfd2ead27e4448dd048a8cf45a852a27c88a5d4111ea151cac51851ccc51c9d422be2e2a225e9f99da449893b4d04708874fa867f07)
(k 8 5 12 0x4ad54ad8a14ad2408d45cfe2f39057c8e26146a5123a4c9e2e11367cd41465b958954bd9f6d19e56d56372927e12b3f95894a82a3282505472b9996526e8b841d048d9fd1467db44395a33e562bc41844a0d0f410db2b9fd5637110998a395bf6920ea33cd2b50ea12f293ea8499845ab6534b27e15b1b0ad46bbe531308da7c1ad1b4f86b61a056a50a8ec245c94aab3f1079c8adaaa544cd295a88dcacaf9073faaa8e2228c8d14623516ad29e28c8db0d2410313468af28e9e48c99a349193349c93494489309faaa528b56bbc83a2609f51d3e921474faa88d2844ace4234d6adbc92313344d54468a13ed8491883aac4446eab390ea28cd2ad43cfe8315))
(br 145
(k 7 5 13 0x1672b16aa0895b3ea31d19ea589325e562cc979fc94505ee8d8f7a48568eb415263a028693139fa5c52c55cfe2614d55d0455a8692a38abfc2d657070899bc9f5a9133a51a22674c9c55c6dde236295464b8e94fad47491357a340eb412268d07574a7ec207546e3a3ad3f5512628d3e4ad047490e8d3b8a313e4689512a8da0d8512ab9f87484fad5473f0b59fbae5711)
(br 90
(k 8 5 11 0x67cac4594d22f3722e46e9b4b26f6d95bfc979271174d7b927516270701d5c28b7b9412a2226832b146ad05d7b81c516f7a5c1eda2a238caca8ab4959513895b0baac7443929b084be0f614b92b8d8e912b4f9c483b849ca2613f2b1d20e3399fcbe0f61458672362b627350758d95650d13458ad46e16ef25e20c6925c6703aa1d668b83cfe8315045cee362ae4e49c2ad0e4755b1f0b33a87528ba47790799d867e11675a3425516731d429ac28924e9f8ab5188d7494451a06562b4a7ab6224ad8dcfc8d836c6d2b2b12a0daef28295c4c958d8a1c7def6124e1071b9f95a49cb30c345a4f4d95ba66f11)
(k 8 5 11 0x12904ba1cf785c9427e8bc952a1d70b29d3c19f5545e5246c499d63a16693a670b92cac8891394a4a4a4da09f88c6c44e7ef73a889bf489c451a3dc46e2f253fc46ca5a68f79fc469e1ef1f12b3514a70c744a91b8b846d1a47d1babd567f114491d23b0b2371111d85a227524a4fd1b88a547b966a12668d9c24447ec6c8ebdeb60ea94c743a9d24e52b119fa36561171112b899118fbdc2e9274ad3f88a249294f85889c9622eb1163387312289898933ac899de8951c549f8ea3dc7bcfe2244d2e223137584d6c3138aa342ce264acb312b4bc2e4a4acb311a8911291888899de898aa5682ab)))))
(br 140
(br 103
(br 90
(k 7 5 10 0x46d0e25c8ea1d42c310e444a0a22878dacc95a0e2849592b7b9c652284968a790cec1432d3f88912e717bcadfe256ad0439c5fe10ead34db43bd02a58da8c1c438cec52a5c938a58d96d468f0ef408f78891d50823e66595fe3ec7fcac205f721b6954778ff9085b46d66692227fc74e28b)
(k 8 5 12 0x28456bfc5386f3dd5a9108d0de93a588b7f91b30df6551ee3dd0246c8dacdde444fb958489ccf70a13e8a148c6c2a2871f592555689330c97226fd41c3492b3e91b61bed3b251221a44ad42918d8690ff5095a914692b1414894150966ef3ec54958919aa0e0a5accfac97e8c37d845bf439cd66e26690becfd090b24a1498f71f5863dd67134e92d2469dc54204716192d14244d873551d2c89bddfe3ec2856652d47134547dc9428d6e244a159bbc7dc84469923fc38bec3887130e96a08af14325b0c4d23358d9d424445946c346828d33409f52ea5))
(br 97
(k 8 5 13 0x2442d5471112b908a720e36b5bfc748b5509334883fd6a832167ea4426f0b929f69a970234978a242c851255b68142ff4288d9d48da16824d226236520ea4329efb8dcad221a6535424312f2925e89c84fb1541c3f65e0b589cdc1d5069d53c22d2e2151155c7c54c33a853b2f7b8749fc909357bc7c53a6f2f8dacc236812cc033a2d03774689d26e81698a325e7f99c519852e7d0e99b92f3fe26899581851f55a370b11b97bec157492931344897a6ed311540a5cfa156f728f1b10b4b41bfe42a5)
(br 100
(k 8 5 12 0x42c26af7c0acc28d667f9a43ad1b0f7a9aad669111b598b716725488b320e1ee575596691c891b0ef1aa3c41d1e2ad676d58a143acb30b343a6c859d68b2a87fa8ca707375a6c7b9460d636b30c69b9373992b7fa5cd2b51352822ce5e2ac5595d0e51c9475a344bd1e2350e23c7fb4c9ac6d4616741247357ba1522a12a2236820ae851fe49986421ff2f1138dacd07c091b2cc7fa5c21c4295e37511fe23e3677907b6d04226754b96648f0225c9330c84d2ad0717b90242c2831b7eacdde13a971ee4be26b39587bc1c42dd659d950a29a29d0b57a5c3f5163f529579532430b8dacc8b91725f2185bae4a7d)
(k 7 5 10 0x5b07bbfd0a9b242b6c5446e163dc7bab622eb1d65453e1d71b10623aeba8a7d4e3ac7fa1d36b10eb388e9428eb478ff5b512ab1064451e12f51a0485c4512a51222c5217588f12153d1e7d8a874a4443ac42c48f9288f41c854a2ac44a3e1cd1f58847a95d32b8894b0fb210fa16244a0e42a50d22973b90c55feb7))))
(br 146
(br 100
(k 8 5 14 0x14b39ab4a5a7e7db08ab0773e95a9770d244e93f59859cfc59cacfa2744b9cd5b4115e51828e961f502e197c5c244ab508a0a850a27f4156c541f5662b451b0e5205321522568a7bbc89cfcfab327e23d5acfa0c6c8d8c3142852b45167e4fe5627f415690e2a0e690c6c45a5eaf67bec50870a850a4855a4ac22c8590a36ad2181227f3ea9e1bcab2c5214d89556c6d66204559c49d0e21c48f24656274ab3ba5490a2a2551e4853aad044c8fb4cef21061514e72bad9f52e25cb308fa497447c504fb613b89752c5791f4156c4c2ad429511f3b8699041f4834556850a2f13a5c85d70b1154087d89da5abc4ebae2e1468f267290e626cfa3ae52554b4999d612b39272a0dbe4e9d9584a859a9a3c41a9e3ae82256729d12f758e17dca67f07)
(k 8 5 13 0x276759f4558559c47d8a8a09f5d677059a0ab41d6734f94114ae9478ab26e295d28f9fcac28a365583ec851e09f5691f2175895a3c90921479f54b0b11b25b0759b3c24f1120f459589514e959c53a25e774ac95a8c8391541ce69b9074ec9c4854a5552b4dd9f1b20e12b074e8971134e9fd073f7d89699c4b63e972224ac9196acc37a2a097a0c2cea4ad4ae909a9119fa1ce22cc2e92297a0889a44710a590c7c4ad233f96a55561567709d4bd2b2b09595a94528e949e562ae7f111562367d09555cb6561f4fb9fc55a626d274ac12a6f95a743ba571325e47e362271f7bacc46df6cf24234c6791b93bee571504ec9e57071f611b67bee2a3ee2613afb83cfd42c3))
(br 116
(br 105
(k 7 5 12 0x2561f54a2d44a92f411454192a28b81ad9454b8b552c7e4214a5aaac14b4f5588116a71a2d562b0b1560e2ab8f890a9452a2e9fa266e1619fa3c4488f52cde562831f23e0c6a59bcac388aba1855d0d1213f1f0d72bad91b14b2b0854fa266f3f6184391f1516e891de2251e5513f157438a81bd8655c7c8f14347caeef186a1cfd13451121ac6f26d56242ef1133747a956b11)
(k 8 5 13 0x44ceaa31378d89d83acc09b7ba5cb31ff3f3a93f0f789acd0a5244ad12ff12e3fc6f15c4e420de4ad66850aa9588895bfc449ff130a2c852b55889d1495ace371122612e25c4a9fc5b137f91b8ad2d6a2cc09fbdca67521682890a58cfb6cd47bd2493a363feeb41428f71ff4f2668dcaceaa11354488b33c99a7f2b7fc8420c899f8a59592b3982253f3f4ad57119b825e571141c2d6424ae231b04fd492d9d68203ad2d2f1309795a273f90bfc116978f89712e4f9f83bcfc4863a977f895a7c4ce873f88aae5ac3))
(br 86
(k 8 5 12 0x4763683acc1ef2b3f907438469ad1e48490cadfe1de5b48c4a4ff4b12b2571d88d56361ee8708788c6d66093c4e967595444d464d6ab1b39ad43ad322144463644656eb4f90b10b358ff8ac7d6ed312e1671b059c6ec313a0857c4ca5b3c8fa48fd4d4b355426a5759c5c49cf791899caeab071663eca4a8e4e2a3375a44b95e37d545459e9aa35ef1394828636a4d062a2968f92eff1d63e8eb9a95f12a7fd94ae254918a79b9f73534c4c959d659c2c2b9132274b12a75a2a8f858439171314145a3f157fd2642c9)
(br 80
(k 8 5 12 0x6187fd2eb68bcd4468919d62641c44dee25b1355b2496883bde26c34a9132261d4fb83b856b291f61dc8589895b28cf5a867b0c67a172b0cf47ad43fe2615d9e852089521442adc1659fbfe26c33ec842e9a630c6989fcdd86ff3e82cd0af707e974ea147270b333d86f7429366a5ac744aa520d342b0dfe1fac31fb291a61a68561bfe3a2dc9392728df6c326614645c4ca3a5290bee7e28cd35bbfcfb150c3186a7b083eb3e563ad2d0cf89a672b8389fc1c5a8b5c09c63a21c55855a8e571323b4125a957e857ca43262683cfc67bbc30cb73e9494a52a2530751cae2b55)
(k 7 5 12 0x11511595c2c5656acf1212431f1ee2965a0de8b23e9fd04a0cb6431323e22c853795928ec31555838cb483963150972ae260714bdec4ba2e5b217f8e10b589c848396a7194b0c4b6264b60e2cc93c4c45e6693c1dc213b7fac62a454b29323a8973ad1713246999159f8a323cabb9bec699f685a6c9481573f45d946788bb2bfe2611eab85cae42c9)))))))
(br 126
(br 100
(br 123
(k 7 5 11 0x13559a1447d2d27f6126a4fe832b89a375512b23646e67559691b949132226908fc4d2e2268b59b866aad08f88889a3d115288f94195c4c14aa6aae3f117cb1447c5055632c467e2952713f296c313097215c230c9b9954b1f9ac041f50a1f4458cb5358aa512e1f50a52ace5719)
(br 81
(k 8 5 12 0x41c04359f6771432b09b618c3a4850cac47c64862656667c6c495421dcb30cacf80a328b2020cacf8ca348b85588683b888b2731320e2222e30e8a2ae6a6580a944de6a5048f9284564a933ec861f2734947f8b3709d65a0af2921cac91ef9038906522334b7fc551607545a1c2390c43acc4688d53b3e36ad2220ff48b0c9fcbcce47c7f9dc514ba4a6723ed393b95b3f2664a67e30e232b2192b1ac831063b994464d28f1193488cd4d064662711035cbc47d5334cfcee4948b29b174788f8fec332c054a26d1310f1f22e2951e1264199d1f23f6111f2b55cfc494979139fcacaaa7f1f55850c7c50a571312b8bc95119ba2df2c5)
(br 137
(k 8 5 13 0x1350a1a083ea06c3254ebe492a321274113d5acf1866793f28280a0ca09425064b61328cf053e1566ef8c92b33ce71b2560dec3528ef29c4955b1f59852c048f8c34e54a14aab47b14808a592d84598ab528469948550852d864a772363e68e388ab23d4214aab62cac2de82234cb7c88fc6d66ad9fa2c67856d05de295fe26b4515a8f14eef14eff458ef15b2b1df190f9a08a177c953a29439ab4494e6cf2024955a679257ca764e156752844ec9430cfa50cac4d5962764aad9fa5c80850c952e4659e0de8b24aa124b415693928295c5420682f96289f84ec8bb09966b01529614644bc048088b19f2f8ca94a08a79c8911568f13f7c94a8b95a32c50973891e4fc59c6d16ad14a8c8a54644bab5168d27852c9467822d1b2b8ac6414a5b2ad1e282812a6f9272a545b14baaf)
(br 151
(k 8 5 11 0x85047abc23d5f2b558f915629e571545b144fd16275151159fa2cee30e9f010c3459414ccb35793f95c944551757880a94a713a9761915032c051ea55589108b8da15671926a202c3529257c9014944a64a26e03159f91f454a0a662b62b2513f4dc043fd010b380cb480a7697194b9192cc5981f8eb0152a6c45d56679cc628cf538a514b01082ad59a2e366b1568b9554944d957018a91533e3215680c567e12556c5416652d2ddf194b8c32cc598a5456024058a9b11f598e6ad0a5678b3214a519e6777c663687)
(k 7 5 11 0x11659d06062cca58d9f47c91f8a8f929e2ae3f15998a545636c516699a2a33cb350415d66e18dab44a69e7f8ad3fe7e49480a9424af945b140e32992a0207f4593b2581d3c3f8f945966ad8b8b314a1259fb0d8a284a52cca74f24a15d66ad8d8a533c15d9e10ab3295df1b11ba78a77f846e2a77a2d662342b68222e66756794b030ad778ad4e88b7fa5e334b)))))
(br 140
(br 82
(k 8 5 12 0x2cc4ba3623440a1516b931455966619011de3152329101618c53bc40ae6531b4584cd164c53ab94b8c557cbc618c38d939197532355e4c4af8ec4c14fa6a04fa205662271109716e0616ca6c0513b8a0425d021f72532a6d862027f08f27d161a62e83101a697195aad8a2574514f4de563eddf330ef7d88f55d8c24c47e57335583fe2f4b11e4fc0d068b1de4ce622ac81a0e5230e9b1b5ca8c5994f47502535124c54d6294d0511ac59995177111d998b330cc572f7)
(k 8 5 12 0x25ec51031eeb36198a7504ea4d2512656b2d2e15a5ba0665678f72073115e23e7fcadeecb226818f725e7ba7566c31264e98624dcecf3a8c5089cad86970e23e87ba5ec3929032269d045c7d56f742acd031d19e2cd062bc8dacd564b8b91668511755b15467bc44288f788a8a116ab4b90a0b725e664cc6d8d84ba2e06878a885455173dd9617251c0c4748ea762614f2d518a381a5d86202948878aae48d896d2c4de8299c6d46b70b7458ff2048ec048da9c0765b29d16149a5d0636b751c0d9e8d))
(br 125
(br 98
(k 7 5 9 0x4aabc508a140c6c3f9554a92d89c441472d14717558ab0a097556a30ca25b455591340d567e89028a7c4f976963bcaacfc9515628895aacbaa388c54226654088710e12f77a8cca919489f8654fc196cf298d89fa72a395da44393f226264fcacbbcab51cb622a5)
(br 92
(k 8 5 13 0x2bc2b516113014ac5452e2a52e7f1705867f3b4b916126652249fb3d5f1314229c8b98c6c4fe2e8d88acfccf19e9f8af22ec24fc2eabe72652768989833e9f0142a042b456c5485cbc9546ca42863626b1b95857c5d1b25e8d91b95cc5124bd2e0ca8913721d564d5131b0855589aa24458ad226ab4743845d1d1a47c4e7ee108ba7ee10c39fa8cca226af0c389cfc9f97551cac9a9031baa8972249f855a26375527e22c44abe624fc2bd56898dc4d1b11097d9c8d55821c9d89a343bd3a4444086d46c4e7e6522a88cad2e2251321c19c67d5c408d27d3589595a34678de23477c4c55cbcce65458892372b09f1ae564ad125112f778ef4b99546a5)
(k 7 5 10 0x6f27e8d08d4bb3c23652122aba08a58ba220caa51414466645e16abacabc9f93a4684ecfd9e2048baac45e1611aa99dd9ea557c4c899134ad3a45d4614a98cb492a269594a13f2f44d2b98a764e44c2ad2a888a12acb09c22566a9d89a5c45e4a1f4a1408279dca155a8e7e25f35087ad832c943291a953fcfc888899b51a1bc328ea469fd2b150a32183ea8c51892953fa949288d4a93f0e6959ab3e36c3)))
(br 115
(br 81
(k 7 5 9 0x1274a66265282810a54893922b4950855c54968ab45c444d94b1b2364751b8fa86622ac4759e8d045c7cee11d469f502a580b0c5586545c8fced4a30c61a2eab07d80a3f3b9f91d23f1114f3113161a9636b9)
(br 74
(k 8 5 11 0x9d2060df294599429c8b8891115f177c92b3e42255f1711544656445128b55888a2d321851113645d1e44488dbd572d52b142ae4e1562ad0a8b8a87f07f70a6ca50e64d84d9feb6cf8d8ab44445c5e022744ebe53b29e969293284c8de8399a2c295163867f1b2372f8f8528b337a2c2acda7313b2ea5c22e7e7f95b0c8fa3647c6f12b8db0dc247d1b2568da3e6f0284ef314ae36c315e468b350c5e6a30cab23e970fa45cceb318650a3652554244bb7d055cad5e2acc38dd9e22b9)
(k 7 5 10 0x40414f1b9884ea5c8aa668b80b0c5a53a9fa3e2be2e0a5a4c5c3394ec38dae42e495a3d5613161a831b398a728255cad5e1c51b4042263a7ca84959128d9318ad0516c51298189704dc6d0b310975593b01619552b456861c6d01a5a3430e7e8b8ad33e368507d45e062ae36a55c85095623ea17c8ab52a2c5587f29c45aae924a452a2d2f8f8a51dc892c24496722e224cd4b3f98c6d8a87)))
(br 85
(br 160
(k 8 5 12 0x6f12b45cdeaf06f4b89fc5cab9bd5f131314451337966f70b34e86f3e451a268d1ee47451c547fc4ee60ff45c4ca395a154249ca3c54adc6c5252e51d49b0c4c9a8bb2523688cac599132565d4bcbc227494bbfc7b9151a50a22c972cc4bcacba6f4ab0c0d2a3329250a377a27732888bcdc9795924e4e28cb1853a6bde23310f72a7278594b42ec3250833383791f317b9171324e08ba5c5c52ce7134993188cadf22bc6f0dea11497b88b5b49f94c32a3e26812562be2e12b399d4de1ee81256227432597517111119ba560e727516262048214c931461bca3110ea54d27075429ccdf1398be512c5)
(br 150
(k 7 5 11 0x11f2224054af70488deaf4ac5c45e167087ba2e957cc940ee4d9661d54b358087c9943aa0c870ba8d508751cc444e28b097809f26f1119f9294452e444889257b9ad4a44525131b9c7df2770d243a4a4fdf20d2f7222cb4ba6c388e63e4de2cca5536932b4ab0c2568b9d62256428a87114490b2374d27222d864ae671d08b8e9df0115e1bd124ac7ba573345cea4ac959ee3745c454ac5)
(k 8 5 11 0x973dc234b3262a5898a54052b8e83de3a652362948d88d8494a368e845a56232b9981967ea506552846a56a5999130695291b619fa2c8e88d88c6e2e22e3de1621729b4a94296532b92ae4494994e92b2640ca88d954a678d89ca0c284cef922252cac888a19589cc44a18ba2546222f923b2b17d8886527e3e959bc7c8f995c9447a564c5f2997b88ea849593324d11519132273147499c45ee6512f2792b3bcde3dc833bd1ea523e4467e47511958a323aa18ba2516c5)))
(k 7 5 11 0x8f937889314454a2028d22292ab4808f992a95ee2748d1354e9412828d56b3ca589b2c0e29592b89a764a089a0cca1278fbdd369d808a2cd47ca56948f94ec2c0b638d25ff131fe80c452ac31ee06f32ab48d09d57ade26039975166513f41917439d42ea344b91f45df246a55864a58a0de56c4c1952e21c21d2a6f59ae45c87ca1c2e9f2f762a7c262cb0ff4146e2651ade6ea1))))))
(br 138
(br 86
(br 100
(k 8 5 14 0x67a555924a28c8b42c8457d4b989190a393cc498a4b03a0dac81895858954ae5e4451b5512f45838a5e8b2355f131250b745c4ca221c699bc3790f210579fc452a44d1146a3c155364bc950dee712e6992a519dd262d52d2bcfe1bc51c95132262cb55908a744e626d0d337a551e28c8ba232d0e33f4391123288d141966f67cc51a42c4aa3c7d94789abc518af42d674f26252e0612ae72348f7dcfc9891a1acbd172908d08790bed4628e5a16a7da6c236928996a11b317da8e7e1bc51a1425cde8f2624c52e8d6988d11f4b683132424868b1908244d2e1be5e2973f133428873a944ae46cc516ff22223292a8d132234522ea4d668226c8ba1c10ea1599366f29c3a8ff9789fbee2640d3525f0ba5a2c95853dff598bcb6631b)
(br 70
(k 7 5 10 0x47a8c8f8e988a7c5194928b3c29d26225a6b715e42d6e33c3e4e7472628c9ac81a16951271f64aabd9f13949310d65140c3792ad37fb2c40d1629e8b9a9a644df622c46d3f3587fa2d6f131fe16d6e87a093f1f6af06f49cec74843c4e32b7488aa8e61a74d91ba622b9)
(k 8 5 14 0x23614516b55c8971fed365a7c908d639c69c851643adc19ea322d6a22c7f916b76984bbfce798851bbcb709350b2c25d317f8e73bd138db3c26aaaa2d3e69ae68241c47d135cd543fd6a2827f86547adda7210c51471b738cb11f3b0cb2e4de9da4cb769cc4d31d0b59f8c5498534a2c524ab54f85ab3d2a1720fac50b992ad53ea305bc6e2e25c5c8b7b0ad67e87ac92b1feb0ad457a7e2bd3efb11e518a08d68f5bb4e4214725236b31f623c8b73a4c1c43ed054665851ca445838c942467d92d9d46116d390d8457cfae95aa7cba24a2372343b3c3be3646c494a328a2d729f0ff67a5c116b55c85ccfc7f972950979f95f2167bece708b4841f636e932d3e20e496828b11f459ac2aa8b5cba56ed33ac446288715f1308750a7c45b2c266937d83eb9d66cf24673ade52f9)))
(br 98
(br 100
(k 8 5 11 0x44556a30ff2367f6194e0d3379dd56951012031ba787fa8e0e53df228c2acee83b0e7e8715e80a0e0af97d3df241e7e446568f1018f91b4447cd048da5f1f141518f997c069e8c87387151c46568b0d347857a445594a8f898a529c3baac294b2cb14e8f4a83fc6c262c345dfe4bd1ea5077418692d51eab519111fe1ae0f1709b136b57f8c3061478e2d355cfd0f2d1860de7324c8dcad4e202d31a66f0a169cad564acb530e2606f3ba54af102a706b8b86b2629f99e529320e4ae3229d178091945c9fc065a14b2b257192be53cc6ba8f979014644fe36c3061cc5a68caad0e6d)
(br 82
(k 7 5 10 0x1011b5030815791146d191162730151994fa186a3146146c332c6c2774f88bfe5afb0af3e89530c4aa6c8893e195865d8d84aa0c8889525a2c9f26d1ee71364e50e4948dcb51d9888f27e9b13644843c6cff3ea8e22d3080a23254783ba8d1624b01147114a851a2e8f10151a2c439a6818e8831028992a671a64aa268f272464ce8736898a2488994a6c64baab)
(br 85
(k 8 5 11 0x1231de465fe80d2cad919809274e4ff94cbc22dde928b54a8b530c44d05471117213eb98c9192e6527c9194048ca1c2330bb0ca4137256984ae36b54ac445098612543944a169be69a6d036c96b32d1a688821d16712288745c21a2cd240469916286021428b8fa1c4791695c4d022243490b40a3c9896a758774591725eef1018dd9c8b40888945f2870ee23c5acfece10d164ad017ca8c5a15f491de89d041c547111de8089fbbe229788f40447a8cca446564311e28d168b9013bbac44e821dea388a24bb1d)
(k 8 5 14 0x45a1c4b54e4a8f9439b440a22505f22271d45847a564ae234d08b80a224c6531d539741b4a78da838d84fe22b50a11f502e73e5164c492a5a4456a6d0ef888ef409f27d0e22527c9c5f67791753e4a5d0459c622103337dcfda61a73b16a8b0da2d4a12151622da6810fb6988b47542f9a587ca2c2be465d07791d8085ccfe0e8145ad4958817f9611172928222ec32508eca5432b7c88b23a7c9850ed3979071fed31a65a8b53e8448e2512c24fcfb83ad4bb110514a5a6f951a7c1cf4d0e7459748d8fb5c8e720cb99fa1c9589acb5f61f4873fc21cfa6969a8e2234c43b9c449441b543297c92523683b9cfb0fa4fe0ed31ce4d6363ed1942d2c27c3e9012ea2d6a405ce50441d0eb929da72f0a78e91d3f85d13fa09cf1d45c4d02c3))))
(br 90
(br 92
(br 70
(k 7 5 12 0x47cac55c0455b843686d9f836aac83b850a12ee14ad2c4092b08b9f8ff4ac1dc245cab119296662566a2962e8b23a19e2f1b1169aa3b3f80cbc41ca0bad1625435cfca09968bb08858ec4c2ad5548e22e9)
(br 142
(k 7 5 12 0x44c8191240e9f5508781933cc9f420ee1b6913aa86f10265808908a5a4c1c7fc4c52c04fb4b02ad471106551d3c22d5689aa8e11113be9f5920f211ff133e8658d644a569723e55a56a3918c31023fcfa9720e80929ada8c80a0631112348853291341c52c04fa8ba5cfc08751a975550511809010c3a0a262695c6c22c41d4a8f9088b23c4454a7d518a0c049788b51c1d0ed3)
(k 8 5 12 0x20477ccc40887618b09a6473f14e25497a3d5621d86d31128c8ff9f88891933a1c4adc2958d890c2ca730c4bd0b4792aab69d344867222e146c39fbec61c1efa45d213fd07a6833a8421a7cea2cc9507fc848fa0ea340b0c256a33a8e9086a39f92148e9a9f88840cbc8f9119f9029712e6f1664b8979d49fd344fe9b4183a1c4590e4ad469f7088724a30c8421df690ca490a366988b256a34fb842064249492a7dc228caab0c518874cd169f88d74859d20c441e42394090720e9f1a70b70d354a7d)))
(br 142
(k 7 5 11 0x4852b14695a271b2564ad138dd5489897b3dce19e85a591310b4bc3889a3e7e21c71485a6136a5994ef121998cf19f4fa5a2c28d4f67cfc43a42d37f89fa429b10a8908b4fd135508142840c84da14a8f2e99556116cf224146432dacfa5a5f4f26e3701)
(br 70
(k 7 5 12 0x358e6cf3eac444d020a3a685b1df2f4591340d868101fc6d4628d0361ac4fb19081b3d111651e1a6a30c3a0a228744861a252a25e8c91183a3c41d1e59222895289fa265914681851bfd2a34d1f07708ff19e8ba7f2f19f1327e34d170baef9cd1428da6e11de65c44fb01222448146226b5581bc9a83b4d1e2c488c6cfae9)
(br 62
(k 8 5 14 0xa392b0c73a162968b09f8ca0e8da8e06535710fb2ea9b1b958fb2967dc967e12489a8c81883a6c644b93f7d96e5353341d472561a046189f25641df6cf3894106951d7c23d0e1a546b70fb40b0c8b8afd9d4690a7ec239c9fc1c958091b12b69a7c8d9d5d3112562068325eefa6897a2c51a7c27df6c3929253fc7d9fe30b2c564811f761478417fb4e4208f1868151a436113e4adce8dba62280a94959172973f9288bc06362224467e8dc944f91b1b50e27c9f88f36a1e970169b848d8cf918a72e91b12b65a3e7625b2b0a593a06cb05845947d067e69d142db03246a39fca423d174a67e47cb6cfe065045069b03a794d0b623e5afb9589f94ad34dc6e4a086d325a8f1369694b4b5871b748a5a661cd49a6a5aa314d206875188d8ff33a9536c313e27e8227ce640d2d2174d8d851d06a57fb4e32b1)
(br 150
(k 7 5 15 0x64d6488a32691112228980a943a87580b84509358c84a874b0d061925299d0eb319258a9c7789592ba7a5e6761a6c50912b710e284e949c589d27341a7e36294ef08770889a0d4b017f9171c27312a388718ca1c89559011134be02a50d380b851e6d0ca7f86489758d652a25c349c4232c938a9c83a5470a850e0835922269202a507580b85161d21494aac483592941566d80b851e5d)
(k 8 5 13 0x12e2c45b9051e325163524225d62116d388845b3d6634c34d0f0711b589051f2512b2530770a848388f58844566ab3aba411eb11c30b9294b16257e233f11ed311e52636859065650458ba422ce61ceb343ca4ff16243a3e0e951863fdde0ab59a0430c9b949fe4e1f72902c52788c9501559fe28491c9652979f81c50e9b06f95a0243a5420c878c94241c834aca427dc213e830ea9b8cbfc204c9ac888ba54a284b0a6b0170a3da63fc7fbbc4665255c9c09f23e57293fe064a42ae4a23e0e7fa5ccf3f12b58895508a5b3d0b928711df2f2c6331b1d2385422da81448a4c6cab20ec913655b852a10264d64a512ae147b4e9a6d))))))
(br 92
(k 8 5 12 0x3ac1be031d13f3e86b0cb4aeaa7d92a5c7493e11174c7c3bcce12eef37c0666156535d2678ba342571112e1869751994fa10e1ad0144cce97065c452a89a2d1afb13106b1a51701468b6cae5249419f1b77c044b84ba04fb21a6c643a483329258c87094519a690b1471112e16e8b25cd625f21445460d64846b4bc46ba65464fa41c74d543a68695c443590a2568f21cdb318e9312570b13f45c95c8e729506b9c9032250770a22870a7a7f1720f1d9885bcfc3bd169332c1ae9b2388ba51ad3)
(br 62
(k 7 5 10 0x95a3c7fb0c809623fd964bc8c3292d4d9662569fba42228d74c6d86e705891747abd964fc51a0480bfc808814064b1b61bec7f98644485a42b71c31b9288f24258c7452e368d74b4c53d022071b3fd62161a6a8d012cc23c8996dce4b4a5c6c8dbbd3346ac59e40c90a5eff069c860e34d0611a418d351a063625f217fd34495139592b2bb75b888358ca58719)
(br 74
(k 8 5 12 0x23c739f60d385aace965986652421dc2ad11859872912e69bfe62c905591f0130c2aebe81a0e1ff212c6922ac3ba2ca5956c380975934d1660fb3b84d419628f3fc4953105b1157aad961fc4441dd2f01559bc3ba2d922568b22269883bec3b91183a2d2eff11652498a4a445172b378eeab04bceeab4bb2c4048dc947fc4492a3622c7dc1dfe5d3b864c6c26d2e0d65d64bfcfea361cb419c8f03bbed1e22317222fb55abd9611efb6485b11173864c05117fa2c1dd2eab055cb52e32516cb0ff0c31b3fa8d868d)
(br 68
(k 7 5 10 0x44446ba498d243fd461d31746a0c0f9234d7336995e45dfe1d28312f2e92d8b9f6771313a63a42c88c74ba6f12d378969be2ed355b2c7f890c64699bd5612f98c6e3a227310fe1fd46651a6978fb89bfc4447fc4d0151845974deab9689f11b3fc4c69956e90ce19c8ba5b01358ff1f71b3fa8d1ac3)
(k 8 5 12 0x6f0af2de53251662ccb0b2e6a58cb42bd6232c648ef58bed1e1022c6073941a344688d8d88cb2cb74788f20c4d91141b0dfe10647abc45c349be5e27f2f3e443a7f2596b24898969dd2e5188345b0d5628d211d44688d64a2c8991364a3c4b55e166998db2f092cfe5f2d649250a38bc6c4688d8ca2d86ab2c91332444d96b70ba939f222c45975179791d51b0ccb0113f20ed36185b88b65c6425645d856ed34788d25626da634d1946b0e362cc8ca229110145d9620cd3618c3166652ec7434d961168361a3556e9))))))))
(br 142
(br 90
(br 128
(br 159
(k 8 5 11 0x8322d2114a29516ab19ea305d2659632c97a2d9e4448b0eacb55a5c698cf458d31171b558cf51833d327114aa31251c51e3fd0e21c264ca4552aadef4f2ea31696242b7698c5242d3a2888a7c5bb4d1e2274152ccb14b4393e52a2d7232c3fa2c6594b45c85ff07033acc4851ecb5288b1fe9725ea314628e9ea52359e2428b0e220642cb5b842cbc38a2223deecb55a24369212221b53e25c677fbdd560d647cddc211e654c9333dd4a9b)
(br 144
(k 6 5 9 0x99089b2d0248d3297132a50ab146c3408a542a246994a48c65295329b1a614a9ba1869d0cff968f752e5f07)
(br 123
(k 7 5 11 0x123246ab186428c33ea04758cf4792d22dfe25ecb559532834b14b55c8cb38cf2cf412ba46a0696eb8c84799421d562acc332a24459fe32c8b47b3e9e264a51d68f25e2952f9689f99875315d621cc591aac4494a31646ff4dcd49d88d44853116634b8854d54a081264e3272b733478a7a1d3b11625d8622c8d6788b4f8812668747d057253c59923112631328f67d063703)
(k 8 5 16 0x46cc31169693c173077394a9f1031131b619fc69a3c2e606968898db3c6291b8bbfc9aa6626d03aa89b22446e6e81264ca4dc48ceb159c246e4a48d1b23699c0e227529e46e4622f1b9b89799a0446d2d9b90330e66a53e95756c969df370eb40c5c92f33a9867a2eaf192830708f6789adc45c8ad4b4f2e823e77031572722e778a5a7ccc4f8a72674f91c6ece2e4919d62e54b1908b5cc1c4498a7f05d528eb2963234ca583a3c16483a4ea5478999b832a9636cf0a591899a962effa5a8c54c8b26ea32ce9611622d8b3575a37130a5a3c40a466718a55a8e4e2acb4b0c1d6818c89b3bceb4384fc8c52bbc2e54b1951d444685d23317528a9c65d68b998e11c25d1c44798a22c83a5d9699968c324633d1e0ba6b0a3a7b3d4aef14a9bc5e372f))))
(br 112
(k 7 5 10 0x25d1141c959119b9b4408f72b84592e839f4ba44cb311394c1eaa24f0b41e4aa124a23f039186f06d47adc47a849f85ba3e4f2583b4c27d8626f115588d28c2352588aae46146871468b5986f0ba45aac43888a3516ad4b89f14b4fa8c6984788337d25ef0b0ce28da625c8f08f51a7c879f96c5b525a5a2234c50642f737a2e0eb9)
(k 8 5 13 0xab41c7b93f2268155a241a70790890a6445adc939a6739b867a8c27d472b043a8d9f138d85b9cc8d44ab442c4fab64228c27e42ad9b861956a78ab08710eaba0d451256bde3e3dc5299f1b2833f19ead898699650c32b5176f9f825c8b3f35c846193f27f21b2a8e56b927e5585689b58cfc9fbde6e40d3f41c819d7591379fbdda624f2b1464cdef031a61947bd04a0c1efa2467ba7d5b3f5cc949ba56398ab448c32945d328a7ccd72102652284deca8b24f510b95291e4ed3767ccece4b434ddf3912b7f83fa6c41a5d0b32899d46ce2b588b73bceb8985991667cdc75ccc17327a089f23cb999c0def19)))
(br 98
(br 124
(k 8 5 13 0x3ac4cd46651d693a7475917222809952b51a273f26211e8726c42996022244e4de6510a404ca4fd33205137d88bdc428771e8429bc519517ba64ca24a4ca8c1369f4fe6ef7888f7496272315e2ac0f602eb43853cad3989b9c45e6645d07a58772672b4c51741c8388f11e6580d2d461574f41e5e0cb0114f998cb8388f988cb4aed228d4a22d31202405074e9bd87531239894f29f7d169a7c9c4fc8e02ab11e4d88f3284ce629b88cddeed308b5388722f374f8874a4d30ba8b88b89cdd8614f698d324d471711e44847a57377bc4d56a1)
(k 8 5 11 0x81a044093f3dd3e5d1462fa997bb4c81b9c9f8a74088f2e89b11e23e7e26c13c8f9fd05eed34c8a310a24a8147c649b15b8f94b979dc4d849a2c2ea46991467b89cef3f55bac8ba4a1869906561975ce4652d2a2b489fbdd3627633251dea191326ea3aa93f50e5a9908b32845a76325d55a944ccf75283fcaa4cd3ef7819371318d9173f061a963713738992569341c98a9441c45cc67e8727e1033f11e9983891ce53b1373511e16492c1d0f3f52bdda649d1b4ac3de4b3f23622e7e0ff999dc4ca4d4630d1b8988711653c8b9b90e2b08ba682cc948b43cfdeea507113f2eb0c3bcba8b518a31873f1871b899134c44dd4a3d28242974519168992d26e52b0e633f7ba255711))
(br 86
(k 8 5 11 0x1fe9326639cc492a84495f20ba9328c74947271470373acc7b8ff9189291789cdc89b85421c229299a9cb42572d8992b7b9d444cea9d1219b84f888a17089bc8e4a4de32654bb2c7b844d5e5b1ee739187bc0c95a833f11ae106b37881a8ae146994899ef194b874a5c74c44445d32740c2073b9f87d2229f8da8dceb907574837bdc458eb21708a70e927ee132a5d1a4fcff099aac8422c9f13e32a4e42e165819699aac1c41eab1126e5253775846a3c4dd326d8888f5242e6434583ba56ed3)
(br 92
(k 8 5 11 0x30c32a46ff1ef070d39f8ff149a79ce23da70b8d8ef4ac91bfe67310c385814c83b4d168132c847b88d2e8c30ca8b27ef74492724e8b88b77c6cf7a7859d2e53437aad1216e672ae9f3320e2373f55c964648474ccc499212ec0c267559f93f174caa37393549443a2c45aeea31472712e22d470311aa8bde330129e49881c964628c93897958cf8db0dce30c90a632b6989bcac47b4c9ba2c2765d69c9c98a162acd71b44c918d309f9bb0c41da68b9fbdd1a24c8b08f8193195ccc958c3338ab45d9d130c39c84fa0c9729e8799bde3311)
(br 128
(k 7 5 10 0x3a4b32462bd13166f78c80ca99909d2af0834ca32f755b2c4d9fe3ddf217483a653a1f44ed347fc44898a6a3546235ee818c9172668b1d249c97ccc8e3a69e22e6e81132224ba9d7392d0ca519332ea2c2365af725a4da5c4593626c831947b93737465fe6710213a67204897b92e01ba26e25d459bd56c3)
(k 8 5 13 0x22eab06f55b0d2515632e6628c195471b096bdcdeab61a4a26f270b7b7d14a1d445193708f85a6e6158ccc166b7518b37ba2c4188391502c30cb7b8cb99899a26a31331568b9abdd86891339ba0625d9e4cc96cdcff40d867d8cc44525624b89d738f70979f9ff2314f29f2b88849d33579ef11928af8b87f9447fa044de671145c65963fc97096226226f01de66ab2661fe7e2573345cdc22d9e4c5379fc6e22e71371170b999111fe88a05ef1961895c8427cfab10fa5155f1108d4acfa45d379892b90899a6e652327d27e8f8894920c4feb6236928f83adc839072674546ef644488c6c41d1b46a3246486813e89f8d7114db0da6e9))))))
(br 98
(br 124
(br 146
(br 85
(k 7 5 11 0x13754e630b2464c6169b1a63de021c469a2f2f1350eea585bdec23d0d37ba84222517b85128450c5c262517bc45a74d1230d3417b869c9c284ce1c652951a675a1ca084dcc4a114281c094af785891a541dd2b278b850d06269d)
(k 8 5 12 0xaf4444bd5e6f15e4045109b45e0228d053a26d072714e9388143842d5b377b8f745c0cef74ea6c51cac4ebed86a124e8388725e40e2e8b4085bdd71741c9fa0f2f4784d9bc45c85a7f2f44d168122244dd622289b2e7e44d5e8f3e881a2c22d0a3ea3d5a14ea59a42aa842830b75a4e49d4e57cbc75a1c4189329ce675c4d3ac910730c938f749ce23dcee3de229f39837c1c22ce23492b88a7d1e21c20693cdd3e731ee3dc9794c3de6234d76163dd0752a3cda44430c3de169f21d043790b97b246488780a822944db260e3244c9937d88a3cfa14110e514f94c4f9dc5790e22c87b09412865627cef1708b618a11372797845b0dee11f011927dcfc29536f743c1d3ad3))
(k 7 5 12 0x26f310c97b8bb4d131a08c350834a15923dc9cd041954b3397a743dcde4f8a310214e8b4ebdd93030a0a0e62187315352a2ce4d8b0d04fb97a760211e9d29a285362651e52cad4fbde6e14327093a84a7b4e634b948a0a74874be3f0b0c90c961cc5ee39cba3ecf756c4408f4fd16eb1315593150855a63411eea1b6cac558c350a253a192f70fb29d924cc9d5b13))
(br 136
(br 150
(br 123
(k 6 5 10 0x13b50d862ad19998a6986ab4669ea514a61809943cc5a69b186cb7f84c94ad311665b251e2648b30d5917b4397d2fac314b251fcc5573f)
(k 8 5 12 0x993bc77a7c7f93e4fd2b4a593071fe47898d3e2e23c9b9967e3fc649fc4e66e2ae9f632327f916a63fc3fd927f6188b8ee834fa947f8694f91226e7f276c30ca8ca0c3be3621dfe27d1ed3529f461932112e723d4a1d438a24458898b845d5e7e49656a55587f1653b9c43be3639a7c1c506ab0c3388ff1fec369c1c1f53e8924a4f91e46c4fa3cfa0d34fa2411337619de657d83b8f4c355a95460e78d95c8da3c5291e294a628d1229652ab0e73f932528299164f558ad9dc529f698a25a6ef20e4dc994c5fe276d3478449d498b4c8b55cfd0f591de246a728c838a352a3c7788f51aae4e30c77a247d9562567f61a963623c8b22ea511e29512ab0ea23d4a2943894a8955a555e12b619fc41e02ff0ad50d928f14a45a56093579d48b44aae7f13))
(k 7 5 11 0x698c37bc6445da67391b2e453d4a65bde328919230cc92d6362d42ac9f161b4cce3ed30ee1dd86c914f197b9b46491224c7b9ce892eab411e9969992172d33254a2bc52a8c3996a295470324e1f487699035ad642d469aa3370c352aacda2d45a869a963337819370b9a0a7c22d860daa547b4c528585a76353cdaab9fbde9a09f51a2627dee7304db4dee1f49924ec91eed383a3d5b25))
(k 8 5 11 0xd30559767e9d20646556a50ee8393f51847a9447c1e964cd3f9788f14125e23cef4d9fbac4a89b32e5ea53e8eb29430e0e951de41e7f2f4eb2453e3697829c6c45cbc4cdff4d528ff13a7fd74a6a2629a9d3fe0ec90614caca1571fa6a967f2d0699ee9f8c857a7d722e4a1172b59f80c2a99de7e6924e49c8ba4f4f9b853deec3a9cc5921168f1195b5562554d5b4b5649b444e3247c3dcdeab4c9131458c8ab89d4c4c8fe26cdf2728a0de95859815144fd16f78f9dd929d758f72731922ec91565d0f74c8fb1ee770a44c996aa3dd251868b9b4186f74c995923aca9a46f725e0d641b0c20e9f397bd36329d0a33a8c37b93a55c55c7c3fcab8fccc41869a7946156a38fb0e9a0d29d2ae723dc8fcfd234ccb54b35)))
(br 146
(br 86
(br 124
(k 8 5 12 0x3e8b385821deeb39ba84fb1167b88b7d92d444222cf2227b9bcfa45a649fa16934b9311ef1111199bec5ba84e62267ba842be16fb94b2c4994645c57e430311190abb3345845adc5bcce7e1bc484fb93d0488921819313be668b21688cb4e603ed368721644ebe8b1179fcde625107311641cfb3f12e75c4d0ea14e8379045393a6904f28a7e1bd168509b12a839ce4e14533758eb16e88ccd1603ec4d16b79f9951ec9)
(k 8 5 14 0x4595e24333398cf1273f0cf32a33335c87f0d644d16b70fe5187f13f7b95e5249c3ad0e3ac87511df2d3984fa8d1ecf091c1d4623d9e0fb8391ea30ea75a2d3eb95a88f086732267b8f71ee931162070b7ba666e3bc95961909ee991ee369de9339b2c678194d2cf4992b2433506b0d65d3e916b54fae52e19ea314622c67a8e6622c2159ea310a3f87f28c9fa2d67219b994938eb45935519173ac77c9e2651c85c9ca38af93a5c67bac49d9f37909cc9f84395c695189514685c9c5792eeb8989927e4bb844b8c27d15e6990a3d9224c5790b38a644fbac4c92764a5c24c734bcdc25d26b90da194d23ad614c8eb4f8993589f2e415d614cb24ba8f06547c8f6488f4fa8c9f93f42c47ad5322761f5d68f4fbdda711))
(br 150
(k 8 5 11 0x4ad62e919e20f459f829e36871562951e466a72f0a508f979f6c24bc529f6cb210aba0cfd922472f4fdc3011861eec3598f7146ef1ee7f5292111693cad9e33c3dd9e691163a4f73fb0c4b82952ac67e20f1709f4b9a6ef13e4ae4e4859f373987bacc458d297202a50f7598712550e5d038b4d0e6d558e92547120f4d294748e21a7072a9c25297420265529c26d24233c4ad9e9f2e89fc4d92484d32272b119256431619f985a69f5283ee56a5256cf589f51f11)
(br 166
(k 8 5 15 0x2965588f288d31f60625c6991f0358ba491a4e13dee49c4dcb967bdd661178cd1527758f727f2baf8d31a61cd1629c8f7487bcfc4fc8d725399834caa8f14122ce65051e9512e43891a1d2a282a334d1eb983847c8413ea547ba43867e196b191a5448e661d3511066199e4e1562ae168f6988f7b88f48474d3d0712b2b9fae4da504cf11e7494348ca0c9ce70319ea322eeb232a188bae6829999c257194dec20c9afcae6633c95ba5d7510a356485ba440c86062573799a2c83a6e47d721c2433ac90c1d1ed3023e83075c89ba045889b32ec68f81bdc91a8223da632c32e6ef713e47ba69e242e195834d928f1a75f1734183858c8c385a62c5928f4dcfcfb11)
(k 8 5 12 0x1d22e5614ae664044393f119fbac3a41a622ab30c61b3c808c347e2283ae66617234a0c678cf89a5e58a041968f20337b19fe4e670d23a54a4ddc24a4e127f115cbdc8ca021c3010e311558a75c858a94759ccb941873038c4536ab1ee41e5e30e7eb94389906188a949f8b988b851ed308b851a7c36b4e7ee111e102c390841e7e8120e3acae8f97b260214ab1748758eb69aca1670b27f0770c0411ea558ba450c9dc1e4e3ec2c46d8c8cf7dcae667b8eb0c38fae4959d64ae0e8f69858d7c5892b25671948cf15c9f5cc8c27d4658bec838b70875292b2ea7d1ed39fc46ba7d))))
(br 128
(br 82
(k 7 5 11 0x7d036c665ecb00fb6197b2632464e123244cd6268ddb44491b46430dee9ca6c22d9259226daab0da0db191170726844632227114860e4d4184fdee9c9371932f1163fb0d324d4d82367e4fdef1144822cbac311688bbc386263dc9f88cfcfaff13288841d1ee75189911e4fd172f1070b27e7bc45961124451341d6d8665)
(k 8 5 12 0x67c4c991162659eff19e598cf16e8946d04679139fb2444889678ab41c55b2dd22833f8987fc4ca0c445994f67cd53227ecb14642d1ecf2cc44e7f4123247d9e46d1959b24838aa186652cd07748a0cfe27112e89712acf0ef08f2ae273fa093f88a251b450e92b685a3d120cf89bfe7e19e75246e913e33c15d9e4fbfcea23c9716e8946cfe2229c33e3253c389669b97bbc23247a5c47c1cbb210978393626c699370747cfd927d0835584790ed39f87d26c174cac34b88b1f44bcc38da6d66e1))
(k 8 5 13 0x9187311ed383d1448dff3529b190ea708439ee573e90725c45adc348f73e90e570974c88722d6e4f9cce219e731ee8d448a32368710efb034b3d472b1328ba8625c9f33df633c9fcce57213dc11ea34b9662dcf71ff3f65828dfe478e75f1669967c4ec223c9b9f427da71710620d0733cea234187379991aa5448b30d352cdc3fda71719e46bbcfaa31de2ac558a59bcae4e30cb311236b3e371329e1168952bde32156890ae5b84dcfd627f11e2266ed312e4dd4353ca1a43074c89f94155a245992ecb3a89f20e995680fec365a5c61acc698d390c1cbb4512b4b8adc1d3e27cea12b32d6f65196974692b13e6d589f5d311))))))))))


end OMA.CellWaveb5700a41

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H1_R9.H1 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=false→c 97=false→c 91=false→c 103=false→c 115=false→c 127=false→c 133=false→c 79=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 xlit11 xlit12 xlit13 xlit14 xlit15 noRed noBlue
    have hn : ¬ OMA.CellWaveb5700a41.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWaveb5700a41.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWaveb5700a41.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWaveb5700a41.AtBit] using hbx) with hq0 | hq1
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit6
    · intro x hx hbx
      rcases OMA.CellWaveb5700a41.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWaveb5700a41.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8 | hq9 | hq10 | hq11 | hq12 | hq13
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
      · dsimp only at hq12
        subst hq12
        exact xlit14
      · dsimp only at hq13
        subst hq13
        exact xlit15
  have comp1 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=true→c 94=false→c 99=false→c 84=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 noRed noBlue
    have hn : ¬ OMA.CellWaveb5700a41.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWaveb5700a41.closedCell1 c hn
    · intro x hx hbx
      rcases OMA.CellWaveb5700a41.r_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWaveb5700a41.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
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
        exact xlit10
    · intro x hx hbx
      rcases OMA.CellWaveb5700a41.b_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWaveb5700a41.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6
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
      · dsimp only at hq6
        subst hq6
        exact xlit9
  exact ⟨comp0, comp1⟩

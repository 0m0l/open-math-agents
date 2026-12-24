import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

-- Credit: @bigdegenenergy
-- The checker adapts Michael Siebert’s merged Green14.W_3_15 certificates.

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
private theorem mask_at {N g j x : Nat} (hN : N ≤ 279)
    (hj : j < 2 ^ g) (hx : x < N) : AtBit j (tiles g (low N)) x :=
  (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hx)

private theorem shr_at {N g k m j x : Nat} (hN : N ≤ 279)
    (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (m >>> k) x) :
    x + k < N ∧ AtBit j m (x + k) :=
  shR1_at hN hj hx hk hm (bit_and.mpr ⟨h, mask_at hN hj hx⟩)

private theorem shl_at {N g k m j x : Nat} (hN : N ≤ 279)
    (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (m <<< k) x) :
    k ≤ x ∧ AtBit j m (x - k) :=
  shL1_at hN hj hx hk hm (bit_and.mpr ⟨h, mask_at hN hj hx⟩)

def force3 (d r : Nat) : Nat :=
  let mid := r >>> d
  let far := r >>> (2 * d)
  (mid &&& far) ||| ((r &&& far) <<< d) ||| ((r &&& mid) <<< (2 * d))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shr_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shr_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shl_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shr_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shl_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shr_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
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
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells below `e` and their mirrors. -/
def maskE (e : Nat) : Nat :=
  Nat.lor (Nat.land (low e) (low 238)) (Nat.land (Nat.shiftLeft (low e) (238 - e)) (low 238))
lemma maskE_lt : maskE e < 2 ^ 560 :=
  Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
    (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : x < e ∨ (238 - e ≤ x ∧ x < 238) := by
  rcases bit_or.mp h with h | h
  · exact Or.inl (bit_low.mp (bit_and.mp h).1)
  · obtain ⟨h1, h2⟩ := bit_and.mp h
    exact Or.inr ⟨(bit_up.mp h1).1, bit_low.mp h2⟩
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  if F = 0 then m else Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, he, hs⟩ := hs
  intro x hx h
  unfold foldM at h
  split at h
  · exact hf x hx h
  · rcases bit_or.mp h with h | h
    · exact hf x hx h
    · obtain ⟨hr, hF⟩ := bit_and.mp h
      have hr' : AtBit j (rev g m) (x + 18) := by
        simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
      have h1 := rev_at hj (by omega) hr'
      rw [show 255 - (x + 18) = 237 - x by omega] at h1
      have hc := hf (237 - x) (by omega) h1
      rcases maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF) with h2 | ⟨h2, _⟩
      · rw [hs x h2]
        exact hc
      · have h3 := hs (237 - x) (by omega)
        rw [show 237 - (237 - x) = x by omega] at h3
        rw [← h3]
        exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s =>
    let next := step e g M s
    if next = s then s else advance e g M n next
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => by
    rw [advance]
    split
    · exact hs
    · exact advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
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
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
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
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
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
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
private def allClash (N g active : Nat) (s : Nat × Nat) : Bool :=
  let clashes := s.1 &&& s.2 &&& tiles g (low N)
  Nat.beq (diffuse 9 clashes &&& active) active

private def duplicate (g active : Nat) : Nat :=
  Nat.lor active (Nat.shiftLeft active (Nat.shiftLeft 560 g))

def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (height + 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (1 <<< g) with
  | false => false
  | true =>
    let active0 := tiles g 1 &&& low (560 * z.size)
    let s0 := advance e g M0 r0 (z.red &&& M0, z.blue &&& M0)
    allClash N g active0 s0 ||
      (let active1 := duplicate g active0
       let M1 := tiles (g + 1) (low N)
       let s1 := advance e (g + 1) M1 r1 (splitLanes g M0 s0)
       allClash N (g + 1) active1 s1 ||
         (let active2 := duplicate (g + 1) active1
          let M2 := tiles (g + 2) (low N)
          let s2 := advance e (g + 2) M2 r2 (splitLanes (g + 1) M1 s1)
          allClash N (g + 2) active2 s2 ||
            (let active3 := duplicate (g + 2) active2
             let M3 := tiles (g + 3) (low N)
             let s3 := advance e (g + 3) M3 r3 (splitLanes (g + 2) M2 s2)
             allClash N (g + 3) active3 s3)))

def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
private theorem clashFalse {N g active j : Nat} {s : Nat × Nat} {c : Nat → Bool}
    (hN : N ≤ 279) (hj : j < 2 ^ g) (hs : StateOk N g j c s)
    (ha : Bit active (560 * j)) (hchk : allClash N g active s = true) : False := by
  let clashes := s.1 &&& s.2 &&& tiles g (low N)
  have heq : diffuse 9 clashes &&& active = active := Nat.beq_eq.mp hchk
  rw [← heq] at ha
  rcases (diffuse_bit 9 clashes (560 * j)).mp (bit_and.mp ha).1 with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hxpow).mp hxm)
  have hct : c x = true := hs.1 x hxN hxr
  have hcf : c x = false := hs.2.1 x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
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
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  let active0 := tiles g 1 &&& low (560 * z.size)
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  rcases Bool.or_eq_true_iff.mp hchk with hc0 | hchk
  · exact clashFalse hN hj0g hs0 ha0 hc0
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  let active1 := duplicate g active0
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1, duplicate]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  rcases Bool.or_eq_true_iff.mp hchk with hc1 | hchk
  · exact clashFalse hN hj1g hs1 ha1 hc1
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  let active2 := duplicate (g + 1) active1
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2, duplicate]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  rcases Bool.or_eq_true_iff.mp hchk with hc2 | hchk
  · exact clashFalse hN hj2g hs2 ha2 hc2
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  let active3 := duplicate (g + 2) active2
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3, duplicate]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  exact clashFalse hN hj3g hs3 ha3 hchk
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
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


lemma k (g h code : Nat) {s : Nat × Nat}
    (hk : reject3 e 238 g 3 2 2 5 h code s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2




private theorem conclude {c : Nat → Bool} {s : Nat × Nat} (hc : ClosedState 0 238 s)
    (hr : (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)) (hb : (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false))
    (fr : ∀ x < 238, s.1.testBit x = true → c x = true)
    (fb : ∀ x < 238, s.2.testBit x = true → c x = false) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  exact hc c hn (by simpa only [Fact, AtBit, Bit, Nat.mul_zero, Nat.zero_add] using fr)
    (by simpa only [Fact, AtBit, Bit, Nat.mul_zero, Nat.zero_add] using fb)

set_option maxHeartbeats 0 in
private theorem cert0 :
  ClosedState 0 238 (0x1002200c000000000000000000000000000, 0x100c5d08b0100420000000000000000000000) ∧
  ClosedState 0 238 (0x1002200c000400000000000000000000000, 0x100c5d08b0100000000000000000000000000) ∧
  ClosedState 0 238 (0x1002200c000020000000000000000000000, 0x100c5d08b0100400000000000000000000000) :=
  ⟨
(br 149
(br 74
(br 98
(br 107
(br 81
(k 4 10 0x4dcb747557455334fc96a94539ccaf)
(br 91
(k 4 8 0x53c3187638942ab94b3718281)
(br 100
(k 2 2 0x4ed15)
(br 69
(k 2 2 0xcea7)
(br 87
(k 3 6 0x13ef146d8329467)
(br 80
(k 2 2 0x29d3f)
(br 56
(k 1 1 0x159)
(br 141
(k 4 9 0x8ea72da9921dd9474891653f)
(br 82
(k 1 1 0x91)
(br 155
(k 5 15 0x1890fe9b55c6f67c8d60ca7205331027b1045951cd9)
(k 5 12 0x5ace515164892053f0495a54778a66306720d31551c871fc554d91229e5ab12344f52d60aae99)))))))))))
(br 102
(k 4 8 0x236b728cb3abc46d4a731325a942814fc9d)
(br 78
(k 2 2 0x1929b)
(br 64
(k 4 7 0x4cc8acb5833c54b4fd1b)
(br 91
(k 3 5 0x41abc7d26c87)
(br 81
(k 2 2 0x29537)
(br 155
(k 3 4 0x4cd1b284cf)
(br 163
(k 0 0 0x0)
(br 103
(k 3 7 0x3394af115cb529d1d)
(br 43
(k 5 17 0x8aaca6ca3ab7a7a489cd7318c6b1ec832658352d1b)
(k 5 13 0x52aae41a1c4329c7f1ac6a4899d8d63fa7e9b4cd4b46c29eb252ad31d)))))))))))
(br 96
(br 78
(k 4 7 0x364f5092b7204892853f)
(br 133
(k 4 9 0xa70f24fa9e12e9b4b5af53324cd2dd3f)
(br 91
(k 5 10 0x758dc54d7092a72c48b4ec4d96259e36a594266cdc46d363e99a9da3e6b)
(br 143
(k 0 0 0x0)
(br 189
(k 4 13 0x35cfe308ea508beab8fa45bc46f25caf)
(br 87
(k 3 4 0x57d1b3c4a7)
(br 102
(k 0 0 0x0)
(br 80
(k 0 0 0x0)
(br 70
(k 1 1 0x25)
(br 100
(k 4 8 0x4ed334553f53d311bc83)
(br 141
(k 2 2 0x25a9b)
(br 90
(k 4 7 0x4749926ef54ec8120d4b)
(br 77
(k 5 15 0x9f266248fe7aa3aa3ac4814543fad2aea769cbc4accc459d5953a244093d9bcb440a76792b33f)
(k 4 10 0x122988fa8e9eaabac54b20c8b))))))))))))))
(br 100
(br 82
(k 2 3 0x6ba6ad9)
(br 77
(k 5 14 0x48ac54742d154f485db48d8fa9b91a458e66c8fecd2726cdbca322b3b03c2ae633f)
(k 5 10 0x5551b47d3d4cd0b2253713aaaa369b99eb711ab1)))
(br 85
(k 5 20 0x10c974c559505b2af47c6b4d4a74fcb552445c2cf1244892c555)
(br 57
(k 3 4 0x1b2af28c9d)
(br 81
(k 0 0 0x0)
(br 107
(k 4 10 0x6358ab29f8fe78a6d0b3648b)
(br 108
(k 4 10 0xf1216a3a36b1224a74c5534dcb5)
(br 133
(k 4 10 0x4ed154cc7920ca1335312dd49)
(k 5 16 0x9d1fc7893e15e3d236974dc9da7e2387d578f631a8ef100f4d995622dd9a5096a3c506cf0ea8d))))))))))
(br 79
(br 155
(br 165
(k 1 1 0x16f)
(br 142
(k 5 14 0x14e6287926cb953d823165b335fc4db3d654ed6b61d6f)
(br 150
(k 5 12 0x1ab4ccacdbc2667b3b61d7f2774f2745ab646cb3ca8a0535)
(br 157
(k 2 2 0x2e36f)
(br 154
(k 0 0 0x0)
(br 158
(br 103
(k 0 0 0x0)
(br 159
(k 4 9 0x7aac4a55d58136589274ab)
(k 5 17 0xb2a4e152916f60bd56b2d4948c125c5728cab2dcb52a26b5bd6b625aea4d649d2b2d91aea5)))
(br 146
(k 4 7 0x2b2d361c9d33cacae53f)
(br 120
(k 3 4 0xaaace556a2d7)
(br 170
(k 4 6 0x3d45a6df5908a3699eb890367)
(k 5 14 0x60bd42734dacada136c199a9e678dab12745b962b90d758b64699ea16ad962a8c60aeb9f))))))))))
(br 103
(br 63
(k 0 0 0x0)
(br 41
(k 1 1 0x131)
(br 83
(k 3 4 0x26da72754b)
(k 5 16 0xb904189232ade999374f5793baf93b4e90221dea2c63a16a2469e87574d94cd723d52f67))))
(br 83
(br 165
(k 0 0 0x0)
(br 145
(k 2 2 0xe787)
(br 157
(k 4 9 0x8aac55d69cb734c9d54587)
(br 195
(k 2 3 0x98ce549)
(k 5 13 0x4cc73182d718ab53d48e8f554d8b1e2d74e48b609ec9d162accc4b71626ca6ab90fe35ce6d3)))))
(br 175
(br 108
(k 5 20 0x1591516ba9e9dade46a168a88158a7eb9265312747f2d477276accf43bb054b)
(br 195
(k 4 12 0x6b96375615bf2776718b6f1e5912ced342c67)
(br 51
(k 3 7 0xb53d4b75bc7f53cb9)
(br 133
(k 3 6 0x15d162b93053f274f1)
(br 63
(k 5 17 0x78899adf97525a70f281555654c4519ed625bb5c5bd849d2ad4b)
(br 59
(k 4 7 0x1e3331e23c53f1ae66c51e3612669d)
(br 78
(k 1 1 0x13b)
(br 85
(k 1 1 0xb1)
(br 107
(br 169
(k 2 3 0x58ccc7b)
(br 158
(k 2 2 0x2d4c5)
(br 178
(k 2 2 0x22aa3)
(br 60
(k 3 4 0xf10898aae48d)
(br 46
(k 2 2 0x2e48b)
(br 64
(k 4 11 0x50aa2c89329a91a2a9a6989cc8b)
(k 5 16 0x2c46656257b14852848d294b526c4c8c5589ccd311d31116b70dac1)))))))
(k 2 2 0x266b9))))))))))
(br 133
(br 158
(k 0 0 0x0)
(br 150
(k 0 0 0x0)
(br 81
(k 2 3 0x7753d1d)
(br 105
(k 1 1 0x13b)
(br 53
(k 2 2 0x2e531)
(br 168
(k 3 4 0x1674d53b1af87)
(br 88
(k 4 8 0xc51e4c3cfcc12cef1574bdadc97)
(k 5 20 0x5351543a3aa0a6b671fc574c4d93056f57439ccc6725c772dcab))))))))
(br 75
(k 1 1 0xd3)
(br 183
(br 158
(k 1 1 0xc1)
(br 51
(k 0 0 0x0)
(br 165
(k 1 1 0xb9)
(br 167
(br 179
(k 4 10 0x13b0f26cd4d9b3c5415453f06c9d)
(k 5 12 0x1bb3149ca2a9faf6aeb1616e661cf363d81ed5eb1a981eeeb874b676d7))
(k 4 11 0x2c294aa359644699e2795d4acae4f54ccab)))))
(br 191
(k 3 5 0x14f1acd94ccc1)
(br 158
(k 1 1 0xc1)
(br 53
(k 4 12 0x62972b0932aa956b5d9eb2d73d53b)
(br 223
(k 1 1 0xd7)
(br 195
(k 4 10 0x2c54b296c534ccbded735ad534ed67)
(br 211
(k 5 12 0xc52c57b0c52a6b74fe66b9af7976ac5cd2c6721d3b)
(br 227
(k 3 5 0x98cfc7f5ad67)
(br 203
(br 199
(k 4 13 0x5896ec49b2ba8e6789565caf6439af4f)
(br 63
(k 4 10 0x1511365a96e43d6591274ab52cf5)
(br 67
(k 1 1 0x13f)
(br 51
(k 0 0 0x0)
(br 165
(k 0 0 0x0)
(br 181
(k 3 7 0xb94e5355952d54d29)
(br 185
(k 0 0 0x0)
(br 189
(k 3 5 0x772dd2362d9f)
(br 145
(k 0 0 0x0)
(k 5 18 0x5369e948a6b162d315c56529f750c54b45760666c4aeab28e25a972b885b20d6e9f95651d659b))))))))))
(br 67
(k 0 0 0x0)
(br 43
(k 1 1 0x14f)
(br 233
(k 1 1 0x18b)
(br 51
(k 1 1 0x159)
(br 165
(k 1 1 0xc1)
(br 81
(k 2 3 0x3b96f33)
(br 23
(k 1 1 0x14f)
(br 13
(k 3 7 0x5d5ae55aa6c7a5b33)
(br 199
(k 1 1 0x77)
(k 5 26 0x5ed670c8894b5d815b6b2bad3cd3534d950666b295e7aa624e97255ac52d1635348d3b5cd6b)))))))))))))))))))))))))
(br 120
(br 85
(k 2 2 0x364b1)
(br 107
(k 3 6 0x172afa7e34a3aa5)
(br 96
(k 2 3 0x62ac54f)
(br 63
(k 0 0 0x0)
(br 41
(k 2 3 0x57a5d47)
(br 83
(k 2 2 0xd2b1)
(br 87
(k 4 10 0x19d1a59e5cd9c99364475bc57)
(br 98
(k 4 13 0x51a1d1b2048d1a53f52d3733d3d15c67)
(k 5 18 0x12e2365ca5a48a724ea9252a6d9e38a6a692343ddc54b28d87)))))))))
(br 138
(br 102
(br 192
(br 60
(k 4 9 0x2044b99eb95a49954cc11fc91)
(br 38
(k 4 8 0x6299e5b1fc6d24436aacd9)
(br 91
(k 4 9 0x14c6926c993048d1fc31a74ab)
(k 5 18 0xab15e973055f11a571ac994d46334c9d0b143a8c7f314b3a6c5599c77136d7))))
(br 159
(k 5 16 0x53d595255f314cea6d71304d9162cf2beaf15e69122f517285cec9d9568d172d7)
(br 175
(k 2 2 0x2dd1b)
(br 87
(k 1 1 0xcf)
(br 85
(k 1 1 0xd9)
(br 143
(k 3 4 0x153182b961d1b)
(br 81
(k 2 3 0x31ae561)
(br 107
(k 1 1 0xb7)
(k 5 18 0x2e6ae25cda2055346c753d48d28e634cadd6912e2b25ca0536b11fc4bb643ca845cb4c7327491)))))))))
(br 88
(br 105
(k 4 6 0xb6b913fa3a3a9b21ca3)
(br 103
(k 5 17 0x5ca6d0e3b8ae1b52f7b4b45ee53695bca795f1b29c9113653b64b0d5c36a74a3a3a7f)
(br 85
(k 3 6 0x1fd1d3d47121cc9)
(br 81
(k 1 1 0x7f)
(k 5 16 0x5bd1f61d470d2a755c9907a911fc53cc4d925c55e3a2da76a795ebd9b2c114e5bbd48fcfc9d)))))
(br 103
(k 5 17 0x2ce6cd6e3e94eb7aae48d64811951b6747f324c5274322695c9924895e9e8fe8ea3687)
(br 105
(k 2 3 0xb4946b7)
(br 100
(k 5 9 0xa7dd47f2349d1ae6156f9d8b99c8a39f8a7ca55346e6b673a7310f2aaa633d)
(br 108
(k 2 2 0x4d4c5)
(br 80
(k 1 1 0x97)
(k 5 14 0x1351495595ec15a46b26c9d3144389cae54646c75a78998fa8e2e646b492e3fa7a29f576093ab7))))))))
(br 141
(br 165
(k 4 8 0x14e7aa638b21caf53cd9)
(br 180
(k 4 13 0x62b054f2aca55d4cf32485274d94c4d7)
(br 102
(k 5 11 0x2bca7adc6caac53d8ad729f1d25cb68e78d4c4f5274528ae91)
(br 108
(k 2 3 0xa3cf4b9)
(k 5 12 0x11d294c947ccf5752d2754f2ea64a5ab2b1a53d8ab12529ecc4588fe3056e46a6a94aeaf5)))))
(br 156
(br 148
(k 5 16 0x66d590a35b98262a6a2e53a6cd3cacb5d5326b4b594c2cdcaecfc67bd435eb33d)
(br 92
(br 122
(k 5 18 0xabe2db32258353d375bd512af892454154c8d61cab28cc1)
(br 152
(k 2 2 0x664a5)
(br 107
(k 3 4 0xd93055d1b2cd)
(k 5 12 0x47ca8b148f8f2afacf352948fd54ababeaad95530a353b64554b7baacaacdbcb7acb37))))
(br 103
(k 3 5 0x26a66a742bdbcf5)
(br 122
(k 2 2 0xcd0da9d)
(br 152
(k 3 5 0x5baac9b1a6a730f7d)
(br 157
(k 2 3 0xa8a751f)
(br 169
(k 1 1 0x13d)
(br 107
(k 5 13 0x16d304992853f157ad2df4116e7f22462d447921d59)
(k 5 11 0x4eb463988d289a657b34d9165559a662aab6f2aa62d64a7)))))))))
(br 159
(br 133
(k 4 8 0xd3b3c94b142b92eb9277873053d25331)
(br 85
(k 2 2 0x19b4f)
(br 87
(k 4 8 0x73252c55bcb7a6d5f18ad74b531)
(k 5 14 0x33455e76cf53c62a8c5199a3d14787276691373113aaebd453d8ad70a551a4458cb45c9aec1))))
(br 155
(k 5 13 0x18ab10f29935ca129439a746bb658329658a9c66aac4da9ecf1331d)
(br 57
(k 3 5 0xa72bca5204ab)
(k 5 13 0x9b06962a945659e2059ab136466b045895c4099a439944ecc41fd9a6caac55ac31d2bcd7))))))))))
(br 154
(br 74
(br 120
(k 5 13 0xa396a2a5ab14a7a7aa4a96af0ef1b15e7914b9cc745b94a9914a67a9cab23abb)
(br 141
(br 122
(k 1 1 0xbb)
(br 142
(k 3 4 0x1734cc66cf515)
(br 50
(k 4 13 0x131365395b47959d4b44ccf4b49d2bcb5)
(br 107
(k 4 7 0x137364a3cf53f27f131dd73)
(br 98
(k 3 4 0x4f56d15e9b19ab7)
(br 90
(k 3 6 0xd933c5729c66abc7b)
(br 83
(k 1 1 0x137)
(br 93
(k 3 6 0x1dcb74cc9121caf)
(br 41
(k 1 1 0x147)
(br 103
(k 4 9 0x4dd7d47364914fc734dc7b)
(k 5 20 0x1314dcb193aa395647afe39a7e4d88fd8ece59e2624d4a4089d50b0e9b92e48b347f)))))))))))
(br 155
(k 5 16 0x3159a27d6ec18b789cb496aeca7d2ca14f4c92446ccc51d3d549)
(br 64
(k 4 10 0xa9b3414d6ac552429c5531194f535ccf)
(br 76
(k 5 18 0xc52d49f1b47928cb712d26d5e33942528a2a3992359267a8fe5198a5bb34cf)
(br 169
(br 91
(k 3 4 0xa11925d98b15)
(br 79
(k 4 10 0x275134549729cab524794c51d)
(k 5 14 0x55cc942c7f4554715c9d13a8ea26bb35c9719427ecd8fa667aa3a969ae3349735c9157aacb5)))
(k 5 15 0x634ed0b29e9d8f6b98ca1b34f55c7c55a3c26d573127ed713664c4c8fd254b3d51d)))))))
(br 153
(br 191
(k 0 0 0x0)
(br 122
(k 0 0 0x0)
(br 75
(k 1 1 0xa3)
(k 5 16 0x40a8c4db644f58ad7524a59e49eb3cbb2ac22a4091ed751a3a1964aa493a5d99e299363394eb9))))
(br 156
(k 5 12 0x44c52c7f226c5a7ca5495946796f152aca72ed5f)
(br 137
(k 3 7 0x5a65aa8cdcb92dd67)
(br 158
(k 2 3 0xbec553f)
(br 175
(k 3 6 0x28d674751529ccf)
(br 107
(k 4 13 0x6c8c2cfecf5b6ad911b32d1fca165d5329d0b)
(br 83
(k 0 0 0x0)
(br 105
(k 2 2 0xa321687)
(br 122
(k 0 0 0x0)
(br 138
(k 5 20 0x13b54c9128d7b57551275bf6ac2f66d6d19d5b5c99e8ed9cb7)
(k 5 15 0x53ecf3b25d2528d972dd372acbb136d92c294ae49b9e31d17331))))))))))))
(br 98
(br 107
(br 153
(k 5 18 0x5845a9824d9a64190a2c542449325ca04a52bc8aed435cb5650ee4aa4ad90cb3d)
(br 73
(k 5 16 0x9128c951a573204d92bd3b5ed1515f615a478c946cca4a5)
(br 137
(k 3 6 0x96cdd2525a895cd5b)
(br 179
(k 2 2 0x29325)
(br 13
(k 2 3 0xb14b525)
(br 203
(k 5 15 0x29b4f4e4954b5296ada357d7b0af912c3552533d5cd63)
(br 146
(k 2 2 0x4ed5b)
(k 5 15 0x12d199c4d6481505514542c653912455f5ed732c24f53244aaa8aa7632ae7232df7535607))))))))
(br 137
(k 5 15 0x2752d1cc4895c96bc49bd4c9e99cb91b49ba057326f5556d252d367)
(br 158
(k 1 1 0xd9)
(br 155
(k 1 1 0x123)
(br 203
(k 4 8 0xbbd3ca7c8d394946752c95)
(br 157
(k 5 17 0x2bc85ad46d1ac813649d304acae443d2c910eea3137330eea5252670a38aa5453d0f23)
(k 5 17 0x53c2cf4f8aca5738750495595554b5330d999902b2aaa35afe2bac7775cd3952d25)))))))
(br 105
(br 81
(k 1 1 0xf5)
(br 133
(k 2 2 0x30ea5)
(br 165
(k 0 0 0x0)
(br 122
(k 4 8 0x4c4872bcc1494912741566f3d)
(br 93
(k 2 3 0x13756491)
(br 87
(k 4 14 0x4ec87195751f4895bc9154cf165c934f4d7)
(k 5 21 0xa4a7ac199aea4690aaa932968b550b5c7d294cf13d251629127454d3d58a6f312a287)))))))
(br 107
(k 5 10 0x1154952d21c59d5115f5f2e583332aca3129a89c513)
(br 70
(k 4 9 0x52cd95eca357d25294f517713)
(br 93
(k 5 9 0x2663666e52cc46cc952d4a4a790e455eaa5a27511730b)
(br 175
(k 4 7 0x1332624c66e92a6d8742d23)
(br 87
(k 4 8 0x4ccb94eca8a52cf4552d48d87)
(br 85
(k 2 3 0x872553d)
(br 122
(k 4 8 0x13689a469894a9ca2acf)
(br 82
(k 3 6 0x4d93b5a922bba6ecf)
(br 155
(k 1 1 0x113)
(br 59
(k 2 3 0x4dac551)
(br 96
(k 2 3 0x9b44d31)
(br 103
(k 5 15 0x9996126c9d4953394ae4954f5394b5230b94bcc485a4452d7267)
(k 4 15 0xc3d3d31245415dd7119d5d53539494894cd23))))))))))))))))),
(br 120
(br 137
(k 5 13 0x2cc468a52858b3727eaf5746c9dc57d9ca8a7c366aeb3c2c3ba3ea32a285a5c5c95e5a8dab7)
(br 142
(br 180
(k 3 3 0x5444aa64a5)
(br 154
(k 3 5 0x994f4532ac95)
(br 91
(k 3 3 0x1e4bb14aa7)
(k 5 13 0x4aeaeb95657928299c7d3d53c55857ab9c447cdc455a7712f29508ad05724cb1233946498fa8d))))
(br 92
(br 141
(k 0 0 0x0)
(br 154
(k 4 9 0x18758cb72ad3347ca719c53)
(br 165
(k 2 2 0x27d4f)
(br 41
(k 5 16 0x284a7a66b11c4c558d6d42c9f294472dd2319d3715755)
(k 5 13 0x48c699519dcac99a6e23abe85a9a918790bea3a3ace2775d5356e544cf4f0ea4ce9a65)))))
(br 76
(k 5 11 0x11b6d13b9aaf2a54f43ca443ec546cd64b11aca7)
(br 87
(br 83
(k 0 0 0x0)
(br 91
(k 3 4 0x46c7928c83)
(br 105
(k 2 2 0x2932b)
(br 75
(k 2 2 0x2352b)
(br 141
(k 3 3 0x47c3bd9d2d)
(br 145
(k 3 3 0x5249dd5d3d)
(k 5 13 0x12b47c505899a8b3c558395d3d6d0ababd454b2a649cb413d5258b4f5442958d4b3b8ceafac377)))))))
(k 4 10 0x1751463c91ed95a5492174b4cc9fc7d67))))))
(br 138
(br 88
(br 122
(k 5 11 0x28c55d5cc12de911466311a892d5314ccada6569)
(br 107
(br 98
(k 3 3 0x29c99a7d1b)
(br 141
(k 2 3 0x14f51cab)
(br 105
(k 5 15 0x4ad7b13c570ed1d4b47d57cb55a47727c9328f33)
(br 39
(k 2 2 0x15126761)
(br 13
(k 4 7 0x244b55a50b17240af74936559)
(br 57
(k 4 8 0x57d87545232253f5653d)
(k 5 12 0xaf25c4baad2d1729f1dc3ba928f2bf3f564579c44788d55a4c478894993f7b)))))))
(br 92
(br 105
(k 5 17 0x53256c3d645b284711d48d17c730ec7d1ec8b4c499abd1d)
(k 5 9 0x53ca395c892bca8ab6970afa7aacaba171d156a70fb31))
(br 163
(k 0 0 0x0)
(br 75
(k 1 1 0xd3)
(k 5 14 0xef1d0d9204ef5327e8f1b31b15e8dd9c8e94f8dd8c6329c579b25991f3b0fb0b0ef310fad3))))))
(br 158
(br 141
(k 4 8 0x53cc0922d7624c4bd45d15e9ab651d)
(br 142
(k 4 6 0x52435aac9912e8f2dcd7)
(br 85
(k 4 9 0x2926bd3d593d4c13245bcc44c69f0b)
(br 81
(k 1 1 0x16f)
(br 74
(k 3 6 0x57cf55bcc52dd31)
(k 5 17 0x4fc4d6628f47d6f12ef51ea6b2cc47a9c96d3d6751cb726a699b2d709ab5c7947925571eac1))))))
(br 81
(br 59
(k 3 4 0x1231d2bcf5)
(br 71
(k 2 3 0xab25ca7)
(br 74
(k 1 1 0xf5)
(br 87
(k 3 5 0x2ac8d14e7924499)
(k 5 16 0x42d5b2b69f565493653fa79997a8b79590b4b94eb95c45ca571d16156c824f9ea91)))))
(br 122
(br 72
(k 0 0 0x0)
(br 85
(k 0 0 0x0)
(br 186
(k 4 13 0x56450ae4a762431184c15456955d6746cb7)
(k 5 15 0xa896f69a3aaaa92c1902795f56118caca64c12dd1b))))
(br 152
(k 5 26 0x5b14e50aae1991e6b95eb98ee2089e358b20cb624c98239ad26c95759237351742aa450b)
(br 172
(br 85
(k 0 0 0x0)
(br 98
(k 1 1 0x73)
(br 160
(k 0 0 0x0)
(k 5 12 0xa4d852b4b53b5f435c92ae49fcecf295dbc6996e3a97653d4c6997434cb73c9ac92a444ad731d))))
(br 157
(k 3 7 0x4798238abd912dc91)
(k 5 15 0x122a4a3f1d1226ba3a67976aba8e5093f4f60c4766aab42c5053f2469e6ba16a4ddc6ba3a8f))))))))
(br 141
(br 108
(br 88
(k 3 3 0x8b2268d14f2b)
(br 92
(k 2 2 0x35d4d)
(br 56
(k 3 4 0x44cd74c547)
(br 152
(k 2 3 0xa9c7d5b)
(br 165
(k 2 2 0x54d2b)
(br 60
(k 2 2 0x154a7)
(k 5 17 0x24c2c89ed3ca518d3724cbb2cd8a2be7eafa551358489d44898aa5794e5a91352cd4539566b)))))))
(br 98
(k 2 3 0x96b5d13)
(br 70
(k 5 26 0x4d4d72dd4747d232e6a349615a55544509465215811b55d1d51325435b2499224a7)
(br 92
(k 1 1 0x135)
(br 100
(k 2 2 0x44cd7)
(br 137
(k 2 2 0x26535)
(br 74
(k 4 11 0x4f4894b4a51f4d71835f16c712c491)
(k 5 16 0x13d1771d30577575691eaaf1eb532baa51234f504699749ecc45bb5c9ecb4488f54756ab1))))))))
(br 150
(br 107
(br 85
(k 3 5 0x95a6242c2d35)
(k 5 11 0x18a8983f85d4c7912f5129c2c52f4711ed32dc588b162a265a9b23666a1cd822dcf337))
(br 163
(k 1 1 0x99)
(br 71
(k 4 7 0x1539bb64ac96242db2cbcfcaf132d3)
(br 155
(k 5 12 0x44c6289989d4d2b34cb14ccc10c599c749ecfcab29f31)
(k 5 10 0x7d156b714a8eb1460b4cabcd455c8c52c2c8ecc45795640cfcab84fd470b54535408c15b95f13)))))
(br 159
(br 108
(br 133
(k 4 9 0x12f315bc47aecb0cac9319c98aad33)
(br 82
(k 4 15 0xab27d9159c454ed595dd6f2055d2e56128c79)
(br 98
(k 3 5 0x122b92bc5cb5c81)
(br 172
(k 0 0 0x0)
(br 62
(k 5 16 0x975caa64f9239ba5644a9a32d454b494a8b5c9558d31)
(br 73
(k 3 5 0x13735c8f48cab)
(br 152
(k 3 4 0x52d3d44c95)
(k 5 12 0x14f2a2d751cbb28c9711e28d725110a2514b46a26910978997d172518f9aea5cd59512a67))))))))
(br 152
(k 1 1 0x153)
(br 146
(k 5 14 0x49853bba6e5aa8e6b8b9122f55a595588bbb5d8a42d44c958c69cecab)
(br 96
(k 4 9 0x5dda691a9f3713f132bc46d4d0b)
(br 66
(k 4 7 0xb92349ec2cc518ad725555)
(br 145
(k 3 7 0x5cb1495294f557555)
(br 143
(k 5 14 0x10b2a67a9925ca9eacd447ab4c59ea369314ab1b4399724a91a62abca5)
(k 4 13 0xdd8d35a97262aaabbb0e33deb5113c8f54d35))))))))
(br 108
(br 152
(k 2 2 0x1752c35d)
(br 145
(k 2 2 0x544ab)
(br 133
(k 2 2 0x35d25)
(br 70
(k 4 10 0x23c932eca727cc512bb6a548528d4b)
(k 5 9 0x54c6291f9acec316ee47b369baaf4f18a929264966ad71aeb1)))))
(br 154
(k 3 7 0x3baa64ba8e6ba4495)
(br 96
(k 5 15 0x14e736ba76ac97657a3e69d4c654c5952b2ab126f5)
(br 74
(k 1 1 0x11d)
(br 66
(k 3 6 0x13748972a58f351)
(br 90
(k 5 11 0x1532c32b27749224b10e6d72ac9729c616a63ea930b1aeb7)
(br 122
(k 3 5 0x11f5a51d4ad49)
(k 5 15 0x4ac3a96385a3b2524a3524a64a34710d6c513e5524b2324a5d23aa318b4f28f3b18b49))))))))))))),
(br 102
(br 159
(br 85
(k 4 9 0x19c975651f1a53515d632be8d)
(br 75
(k 5 23 0x2a232a4cb555d6951d61274d94952d4ad314548f54cb9564af11d632a29b)
(br 163
(k 3 6 0x2c676a9d8433ddd1b)
(br 155
(br 77
(k 4 8 0x25447a4d9713a773048123553)
(br 152
(k 0 0 0x0)
(k 5 17 0x297134999e45b146f23ca318a8d304489b2a4ab6acd445291ca8a84b908b2b91a23ac49aac75f)))
(br 35
(k 2 2 0x102cf)
(br 169
(k 3 6 0x5455761c9b2955b)
(br 92
(k 2 3 0x15723481)
(br 71
(k 1 1 0x8d)
(br 88
(k 4 8 0x55d26274fa389dd2d5649b)
(br 96
(k 1 1 0x11b)
(br 70
(k 4 8 0x46d26772ae9d1247528d7d)
(br 80
(k 3 3 0x274499a559)
(k 5 15 0x2448aa7695a3ead8de4295e1a4a08d29eb653b6715e571352453b5728c23e9134a56a52829b)))))))))))))
(br 141
(br 108
(k 5 16 0x9b27a3494a67a3e0fe8251cb21bd56b99373bcd53153d532c577)
(br 90
(k 4 14 0xa488e3aa449b23d2b2951f5dd5325cab136b9)
(br 72
(k 5 17 0x47847631c59f2c45756d2b57cd3d3d5329e770ea975dcb3c4c12692bcaa65cb1a9b)
(br 155
(k 0 0 0x0)
(br 167
(k 1 1 0x149)
(k 5 15 0x2e4629b4ab294a107d36ac49d24d895dca9de419e6d4ad8754ef67aa3ad8a62ada3e5794b49))))))
(br 138
(br 149
(br 78
(k 3 4 0x5a4b12048d)
(k 5 17 0x4dae45b8b94b946b111caf1dc4d99d2d1721d1845cb1569156d91567f16e37172cf))
(br 176
(k 1 1 0x157)
(br 145
(k 2 3 0xa323caf)
(k 5 17 0xea58ae42c56e47d1a9a83ec7d3a9c9b25ad8a57937532aecf0cf8f8f66723e9357c98e2d2d))))
(br 143
(k 4 10 0x5bcacab244d92fa9dac4934dc58a3ca5)
(br 137
(k 5 13 0x1574dc60cb5bf6ac8156c9333c25e6a92b657759d5f)
(br 154
(k 5 21 0x9d5cd5d52c9bd3c9751da726f5326e8157d675257d2ac8d2dc95ae5254c53d)
(br 108
(br 73
(k 0 0 0x0)
(k 5 18 0x9592bb69512bcb5312bd5b5dd23058cad5796b26b1a46b8aeeada634f4ed4b2a2cf5eca9d7d67))
(br 73
(k 1 1 0x11d)
(br 78
(k 4 8 0x18a58ce5255e495ae4a31ea91)
(br 85
(k 1 1 0x149)
(br 176
(k 1 1 0x81)
(br 157
(k 3 6 0x2e57d55d674f52b)
(k 5 11 0x6249748d670cf172b725c7f4f6732b0b596aaf472944b5239ba4ab3aba9599e6516281)))))))))))))
(br 103
(br 154
(br 108
(k 5 13 0xa52529929c914ec5d1c49da7c4d9ed892d438abcb9)
(br 160
(k 3 4 0x2bc8ea544aa4549)
(br 196
(k 5 11 0x11526c810f6f13d5134a4b916a50a364e6261eece44e5a40a2a1fd3b789e4476373d)
(k 5 14 0x27c576cb1355d1d5cd3151c952453d4549c96a5c8f68e95f1b0a58e937476765ca8ef1))))
(br 149
(br 92
(k 4 13 0x3c9a44549d3c551364f29b52d712d45d31491)
(br 155
(k 3 3 0x544a7c6d47)
(k 5 17 0x94ac53b15cb522a914e494abca7c6d7d272f50ce5d16e952a24dbc44ab148daaf1d276a7)))
(br 150
(k 1 1 0xaf)
(br 91
(k 5 11 0x2c315555294dca152ca51724dbc42154a490f237)
(br 174
(k 4 10 0x16b510d3131fc951376d5ec5755ca7)
(br 74
(k 4 8 0x4eb14f52d4d929c9fbc49b)
(br 83
(k 0 0 0x0)
(br 51
(k 2 2 0x4f22a71)
(br 159
(k 5 11 0x2a22458a26e7b37495313d53b15e9b81ea6e2644cc644d4a29a767a8ba7726347)
(k 4 6 0x147564488fe4c66e8dac4588ff4b))))))))))
(br 154
(br 80
(k 0 0 0x0)
(br 60
(k 3 3 0x4c489ae499)
(br 81
(k 5 15 0x4dd4b61caf9d91a5ccee5393b5b93b2752a3f83f8e93d89b1481)
(br 91
(k 1 1 0xb9)
(br 85
(k 0 0 0x0)
(br 76
(k 5 15 0x8da5a4f8b92bc4d875cd5751ca7102953d5312bc97)
(br 92
(k 2 2 0x26ec5)
(br 70
(k 1 1 0xf1)
(br 122
(k 0 0 0x0)
(br 152
(k 1 1 0x11b)
(br 142
(k 1 1 0x139)
(k 5 18 0x44c899131fc711d4812458711d4b6c8ba46c194918986ea4cdd4a244aeab8a5538ee3c68ec5))))))))))))
(br 98
(br 149
(k 5 14 0x51d1d545154a53f52c4b22a52ac51b14678a369f8de608ce1bae49eabc7f2529b)
(br 169
(br 87
(k 0 0 0x0)
(br 163
(k 1 1 0x139)
(br 77
(k 4 14 0x12d4748f372e4991f5150bd7759cb74ed1b)
(br 59
(k 3 4 0x2c51b36481)
(k 5 19 0x9eca4899e2652748156d25545154fc8996f1f52d7314d1b27f3b0658ea9c4cd849ba3a92a36b9)))))
(br 74
(k 5 15 0x8dd3c968faadace8f8e24fd4b3709c535cc78d1ca72dd1d)
(br 87
(k 4 10 0x14aabb649130587475772e4a7)
(br 158
(k 5 13 0x46c52b65711fd7b1dcb729d9f59d7351c246371d)
(br 142
(k 3 3 0x7f8926f1b)
(k 5 20 0xa313948e9e9d94e9bace3390229ae4338a69146d4b2ab1326c89ca44dc94ad8cf2d27e77)))))))
(br 81
(k 2 2 0xbb1769b)
(br 56
(k 3 6 0x12e4fae4b52ac99)
(br 77
(br 138
(k 5 9 0xb11473cb04a3c6c9dd24951593d6564b9fc60e0cbb)
(br 91
(k 2 3 0x7aac4f1)
(br 92
(k 4 11 0x6ccdd3b0beb14acf146d831754928e2f)
(k 5 13 0x131226a555c6c93e17a7e7a8b14e92d5d9329d83bc6d264ed3144e52c1060cfd26b5))))
(br 168
(k 5 17 0x9eab2a09499c9470be5b92e4fcadea9d93a89a529b87f789155ca5ac11733f226af)
(br 159
(k 0 0 0x0)
(br 150
(k 0 0 0x0)
(br 141
(k 5 18 0x3d53d52ea63c9b291a52a0b04a4d7cb54dd2b2e4456931d2bca5)
(k 5 15 0x1620b14ee2ab7a99394e8919ba964551a788bb57a5227d72c127313))))))))))))
  ⟩

set_option maxHeartbeats 0 in
private theorem cert1 :
  ClosedState 0 238 (0x202200c000000000000000000000000000, 0x405c5d00b0000000000000000000000000000) ∧
  ClosedState 0 238 (0x42200c100000000000000000000000000, 0xc1d00b0000000000000000000000000000) ∧
  ClosedState 0 238 (0x400202200c000000000000000000000000000, 0x5c5d00b0000000000000000000000000000) :=
  ⟨
(br 120
(br 142
(br 143
(br 158
(k 5 17 0xa32d4d52ed534a4972c4a75a54544ccf34c49b9448af4c1)
(br 152
(k 4 7 0x28d772dd1358d412b353)
(br 88
(k 3 4 0x14121c5eae4a5)
(br 162
(k 5 14 0x2f54f5cd855e52954c54b3c8935430912952523bd64c11cb13)
(br 157
(k 4 12 0xc3d3d6f5a4a558cb4b86d8d5491304cf54c95)
(br 137
(k 1 1 0xd1)
(br 96
(k 0 0 0x0)
(br 148
(k 1 1 0xd1)
(br 193
(k 2 2 0x2f541)
(k 5 15 0x24465cbdd5eb236972546ceb4923352d32b2a2b524e5a95a5da8c2d6a2d51759aaf451a82e5))))))))))
(br 147
(br 150
(k 2 3 0xbd304b1)
(br 94
(k 4 10 0x751f52115535a425bae49526b4f1a34b2c53d)
(br 106
(k 1 1 0xa9)
(k 5 17 0x34434d725a98255cac9dcf4aba7b4f0ea69a7aa28d2a78fe28d4a4f91e398fa48a564294e77))))
(br 171
(br 149
(k 5 11 0x9b17aa727ac12b2b114e6796254ae45753c42a1c28d7a4d96969a9e60a7b3b1895ead27710ed1)
(br 59
(br 137
(k 5 9 0x2f49da4c8325c8926c4a9215daaa428fea2adcb3b5569)
(k 5 17 0x99cd5592ab4b306d353541267b71a33d16e6997ae527b7b266ad2b3532ab452c44da772132f2d))
(br 169
(k 4 9 0xa95e45ea8296d0c9dae5354cc96d6569)
(br 189
(k 2 3 0x9ed2d35)
(br 150
(k 1 1 0xb7)
(br 137
(k 4 12 0x242d1394975a559665853053d54457)
(br 179
(k 5 12 0x4ed515a5591a46095968cf4732c7412caaacd499a149eae260a43a717b4f)
(k 4 8 0x5ecccd5304d114f4b53d3b))))))))
(br 150
(k 0 0 0x0)
(br 75
(k 0 0 0x0)
(br 67
(k 5 17 0x33cd52c4d35445b9dcab2ec7f6658554d7b58d695152b)
(br 162
(k 4 9 0x4849eb95874a5595bcb74d52b)
(br 94
(k 5 12 0x14f152a529e694d452a64571527d313512a6b3c4c52ae44d4e5a5adc2e56f6f)
(k 5 15 0x52c98ccc52d6ea89266a96253d8259f0e53ed2b1cec9ea9c42d4c9dc852b)))))))))
(br 144
(br 94
(br 164
(k 4 11 0x1b9c6a952d55c69d14b75e4b14f56b)
(br 137
(k 5 13 0x2fa9fb64492444fae451a5d435046928649a5ab72e25baa53d)
(br 84
(k 4 8 0x5c47379364b516b352c52d)
(br 92
(br 183
(k 4 9 0x22d2b50c2362d6b5545728a5f)
(br 160
(k 3 6 0x13e479464be6d45)
(k 5 10 0xd914e6ccd49a8cba128650db2a52e2a2e343ab423eae2e5143b8de4b887d93d54b1)))
(br 184
(k 0 0 0x0)
(br 160
(k 0 0 0x0)
(br 180
(k 1 1 0xa5)
(k 5 19 0x23cd24aa7c5324e4a9e434aac772ee51d14bb91ecf2cebb17da2d5c41a05b2a529cb72c53d))))))))
(br 152
(br 158
(k 0 0 0x0)
(br 188
(k 0 0 0x0)
(br 91
(k 1 1 0x11f)
(k 5 21 0x18749c2b2975c85c89eb6d654349e6a548a2d392ad94b46724ca69777712277204a734c1feb38d))))
(br 104
(br 93
(k 2 3 0xa69cb13)
(br 103
(k 3 7 0x5ca94b722c8f19d2d)
(br 73
(k 1 1 0x113)
(br 81
(k 2 2 0x1acb9)
(br 105
(k 5 15 0x112b71ac4d55d2d1dc7d1b4732448f28452aa47f)
(br 70
(k 3 5 0xb92947f364a9)
(br 160
(k 1 1 0xb7)
(br 86
(k 2 2 0x14a75)
(br 63
(k 5 15 0xa11e4a922da761d2d0ef571ec5f5bd2f47c5ba7a94aac8f)
(br 92
(k 4 12 0x7511e1d54b592146c9a461635795b48968513)
(k 5 13 0x2949396e5596d9eaaa3dabab54b427d6f1322c7914aa9)))))))))))
(br 137
(k 4 12 0x772045da948d50c9b19cb54a5274ec97)
(br 90
(k 4 11 0x28aa928444b3c754ed3d254e52c527)
(br 72
(k 4 12 0x9529562a2ced352b48524cab4f527)
(br 93
(k 5 21 0x2951f30ab5936baabea1ac2b9aae2691a309b23969a4aae2295619ad15412c53d)
(br 62
(k 3 5 0x25c45a8cab4d4a7)
(br 148
(k 3 6 0xa2a95554f5a6b7)
(br 64
(k 4 8 0x5359e56cec44d14d94acab)
(br 77
(k 5 15 0xb90c893eb967cfd5f55cad30f2719c932dca728cab)
(br 73
(k 0 0 0x0)
(br 108
(k 5 14 0x5d43ccd48d2a56d5153e2189f57c8926aab28d16abae4671dc95)
(br 85
(k 0 0 0x0)
(br 86
(k 3 4 0x2e4a927c8d)
(br 158
(k 0 0 0x0)
(br 70
(k 3 5 0x5242e5534557535)
(br 84
(k 2 3 0x33eb2a5)
(br 160
(k 2 2 0xbab1)
(k 5 13 0x2952eb129d45254b755c7f1722dc62eb2b95292a8fa5aaa94da28eed30a52e4eb3529b71))))))))))))))))))))
(br 148
(br 137
(k 5 18 0x8fa76a1b44995b4b1554b74f4c510f45354d92df2d25d2723f53)
(br 82
(br 152
(k 3 3 0x9f152bb146d1)
(br 60
(k 2 3 0x12b33cb7)
(br 149
(k 4 11 0x10f45524d165cab2b49729d3319eb5)
(br 88
(k 2 3 0xe549ca9)
(br 114
(k 2 3 0x34da287)
(br 83
(k 0 0 0x0)
(br 93
(k 3 6 0x307494fc6527d55)
(br 86
(k 0 0 0x0)
(br 85
(k 2 2 0xd116b6d)
(k 5 12 0x2049d28c2e96e31546a9264d525c67ad44d8e6518f649d6e3f93a69a5a49b44508a33156e8b))))))))))
(br 149
(k 2 2 0x13b27f67)
(br 77
(br 93
(k 2 3 0xd9aef3f)
(br 103
(k 2 2 0x8b18b3f)
(br 157
(k 5 19 0x13553d414f5551e49920493234ad1dcb14c57725cacade72b26b735543)
(br 106
(k 4 7 0x4d45ab44c52b4932c53f)
(br 147
(br 108
(k 2 3 0x68cd549)
(k 5 15 0x5a9499eaaa5256ed11e49996c7728cb127b811ca97b152d2d65aa9268cfc5aad2628f335))
(k 0 0 0x0))))))
(br 85
(k 4 12 0x5251f29ca32748d4b4a12c45ba2ca4b9485)
(br 86
(k 2 2 0x27cb7)
(br 106
(k 1 1 0xa7)
(br 88
(k 1 1 0x99)
(k 5 15 0x3444fad53d5643fa64a329d3113ad94bd3f0e52a52d2249d4f53e429a6459464694953b148f)))))))))
(br 152
(br 137
(k 5 20 0x6a8bea9a9792e775e877a893633ddd450a96aa1da75049928ab727c5bb05271a2b9)
(br 96
(k 4 14 0x25668a6cb71e47d2f49524d471d54b47c81)
(br 77
(k 5 21 0x689d5b2c88fabaa8b2729c9312ecf255412648154d5d4f4d54b4bb)
(br 158
(k 3 6 0x990d25bab31f4ad2d)
(br 150
(k 2 2 0xbb14b27)
(br 93
(k 4 8 0x29577564b919ca72dd2f)
(br 106
(k 1 1 0x179)
(br 103
(k 4 8 0x25f454ad4d4cd5152d5f)
(br 94
(br 73
(k 1 1 0x13f)
(br 83
(k 4 7 0x2c2568ef271472b25533)
(k 5 11 0x47d2f1469f8ab95a874765d774cc3a8a8b665e9f91e45c9c5c9466c9453695a4a9a74b0eab7)))
(br 174
(k 0 0 0x0)
(br 72
(k 4 8 0x156d925d6d4cd492a545)
(br 86
(k 2 3 0x4ad72d1)
(br 64
(k 1 1 0xa5)
(k 5 12 0x10ed95152f52ca95ccd54910e519a655a3e3094e5ba949515651a56565354c91f21d495b926d1))))))))))))))
(br 94
(k 5 18 0x9f28c4fa94814ecd55358119cb7524a74d54705da4946c09628fa7a72c9cb0cac6cd4541)
(br 96
(k 5 10 0xb709f958b2a6f0a9f943272262c6565b9fd1f51d33)
(br 93
(k 3 6 0xbb9cb1352440b4535)
(br 86
(k 3 4 0xd6a0b44a9)
(br 85
(k 0 0 0x0)
(br 62
(k 5 16 0x3989aa8e4e49d45257354f9456790ac50e31f5c4a15449344ce5264d1)
(br 57
(k 5 19 0x24f5952962a9ab699a8645a5ebba7e8f926c544c97264d1)
(br 103
(k 3 3 0x47c64d36b1)
(br 108
(k 3 3 0x49c62a6aa3)
(br 98
(k 5 11 0xa92b22a4a59aa7a50657272cb3b4fc9394da2ab6a9a7eb7a7c72c4d33)
(k 5 18 0x44d0e51d5d4325ca727d494d54708126a992c4a527d6e53a27274cd454bd3f4acd5)))))))))))))))
(br 108
(k 0 0 0x0)
(br 163
(k 0 0 0x0)
(br 142
(br 144
(br 119
(br 93
(k 1 1 0xb7)
(br 104
(k 5 24 0x9f45ced2d1b47b1e587254cd2d4732ac4d2447f292872773328d5f19c931dc8f)
(br 72
(k 0 0 0x0)
(br 88
(k 4 8 0x102cd1a5492d48f2ac95)
(br 153
(k 2 2 0x4ecb9)
(br 107
(br 102
(k 2 3 0x5baa493)
(br 90
(k 1 1 0xb9)
(k 5 16 0x4793ebaae42a53114d0aa54f55503b42a52aca62399d47726c98a4d35254459435cab4a2cb47f)))
(k 4 8 0x28a5aa057b2e4571cd5f)))))))
(br 147
(br 94
(br 88
(k 1 1 0x81)
(br 154
(k 1 1 0xa9)
(br 37
(k 3 5 0x2dc3054e3c92281)
(k 5 15 0x1f45156eb91d4e562c22552a510ab51cc9514a910e5408f2c126799172a0b453d))))
(br 170
(k 4 8 0x2248514a51936468d65dae4d1)
(br 102
(k 2 3 0x13b294b1)
(br 104
(k 4 10 0x2a55717239652d38b6b092952d256b25535)
(br 59
(k 3 6 0x12928a811cd3d2448f)
(br 158
(k 3 7 0xb0ca4bb4d48f294d7)
(br 176
(k 4 8 0x5b8d7ba9cb3b2ecc151535)
(br 88
(k 2 3 0x12b35cc1)
(br 105
(k 2 2 0x2f269)
(br 72
(k 2 3 0xa0d253b)
(k 5 15 0x2e479254a316a6b4794a442a04b525583495ad3528a5656794976b71d4abaa28d21c5ca92a5)))))))))))
(br 148
(k 0 0 0x0)
(br 104
(br 71
(k 0 0 0x0)
(k 5 17 0x54953a4aaacfb1ec5af7574c455c875599ed9b3eb3cad1316f4b1465bcec4d9dc9f19c4ceae93))
(br 171
(br 59
(k 5 20 0x5e434e8a529463a92e3c9ca0b744ac6c25da6a4292a5e92223a04529cc95b3c57)
(br 92
(br 154
(k 1 1 0x143)
(br 84
(k 4 11 0x7b33c9b2ecc1524ab0ba6b96a850f2a51a4d3)
(br 90
(k 1 1 0xab)
(br 189
(k 4 9 0x1af4928b551d5796d433657735dd4b)
(br 94
(k 5 13 0x4ec39d0d7916f1352d492ab411af33226408f351244a8dacd3112e5)
(k 5 12 0xb104d459638551418656a52b25d0cf95d5444b944d92e279b560aaa4897651c4c39ccdbd))))))
(br 96
(br 84
(k 3 6 0xf689124b152c95)
(br 60
(k 2 2 0x2f585)
(br 91
(k 4 12 0xa4d157b4ad5316c852ac559a45935d3d)
(k 5 16 0x4b4bd24c8d2c4ad335124d35cb52a7972554514ebb1596b96b13))))
(br 103
(k 4 10 0x65d614f5554ad352dcbd21457)
(br 93
(k 3 4 0x17aa926c89)
(br 72
(k 4 9 0x2057a43ac5355149b21457)
(br 60
(k 2 2 0x2f553)
(br 85
(k 4 8 0x2f4bd9622146956581448bd45b5c4d)
(br 43
(k 0 0 0x0)
(br 169
(k 5 10 0x2c4a70652d552d7152d328b594f4a2d248519a9b)
(k 5 14 0xb111a35ca528c9b21d024b56272a24409749a8cd2268a4dab4a2b4c2de56bcad473)))))))))))
(br 172
(k 2 2 0x4c52b)
(br 92
(k 5 11 0x50c5871f3b1bd4d14aa5cc49dccc95dad4115d7d)
(br 88
(k 5 10 0x81175c7ac2a75bc5291e49b5d771533bdf4ab14f6b)
(k 5 13 0x17d28a93182ab23cbb33ca9952bd12b53dac61ccea52f26ba7a449a4a5b1e47292571762057a77)))))))))
(br 104
(br 152
(k 4 11 0xbaccc915ed5158d4b57d3552587)
(br 147
(br 154
(k 5 14 0x172a495a4f8aa2e552969ca2ad9a998ea5ad4541)
(br 114
(k 5 10 0x5c8aab08ab588b535852e2653492049ea5295a674f2522e5a71f)
(br 148
(k 3 3 0x31349292b5)
(br 189
(k 2 2 0x304cd)
(br 71
(k 2 2 0x4b4b5)
(br 194
(k 1 1 0xcd)
(br 211
(k 3 7 0x6aa05655ad792e575)
(k 5 13 0x15351244c15649984b502a3a485f958de52956d52d7752ab41256a4ae48f9024ed72cd))))))))
(br 195
(k 3 6 0x5e5434ed755654b)
(br 175
(k 1 1 0x77)
(br 51
(k 3 5 0x3354921d4b25b51)
(br 179
(k 4 8 0x1412a5652526688eabd3cd52e53b)
(br 165
(k 3 5 0xa9a92bd9ab57)
(br 167
(k 4 7 0x15155ca99dc9569d972af59)
(br 187
(k 4 8 0xcd525132aeacc7c96ced755ed3d)
(br 148
(k 2 2 0x44da7)
(br 71
(k 0 0 0x0)
(br 92
(k 1 1 0x13b)
(br 203
(k 3 6 0xa99798fd5d555ec91)
(br 150
(br 106
(k 3 4 0x4ad3b5d513)
(k 5 16 0x4d92bc58b9d2585535435b533a9a763b8a5396c2306ea54e26566cb572925e549aba27a7))
(k 3 4 0x31eb74ec77)))))))))))))))
(br 154
(k 0 0 0x0)
(br 94
(k 4 8 0x13325b3128b27182b72d4e51f4a5)
(br 148
(br 149
(k 3 4 0xa7b3a76e5)
(br 114
(k 5 17 0x4ed89515b554c932045dc7ca7a8c69cf4a5d448fab2b09472d23f1350c9729eef2ce77a4f33)
(k 5 17 0x12d58d6f4ed715ed675a5534c54344d3317b93ace5aa9eb4aa699ac4cf3053d)))
(br 164
(k 5 12 0x24e40ad64992b27c852d54596aca9e9aaa88f2c1)
(br 119
(k 1 1 0xb1)
(br 96
(k 5 22 0x9511fa2abe4aac6bd93e2dea649aae3969ea1a629e8d3d5e6653e96264ae6ba2626d2b5cd04d5)
(k 1 1 0x12d)))))))))
(br 137
(br 102
(k 1 1 0xb1)
(br 104
(k 3 6 0x2e51f55d2d54d6d)
(br 67
(k 0 0 0x0)
(br 148
(k 1 1 0x13b)
(br 169
(k 1 1 0xc9)
(br 51
(k 2 2 0x47ca1)
(k 5 21 0x204a2a6a8fa869db249b49c71534b92143ba445ca7d6f1fc5ca5c5dab45c91eb12d440a8ac1)))))))
(br 102
(br 77
(k 2 3 0xc917489)
(br 147
(k 4 9 0x1554f54547c8d4ecd3224b1)
(br 68
(k 4 11 0x2b69a41922688b15299361305530d2b9)
(k 5 11 0xa12d35747d3b172d30faa32ee39aab591925d0b75c9574528a28592930b75c95649a5b91))))
(br 147
(br 94
(k 5 13 0x2dc5293e509f4794f44f99c512d4a499291156c12ecb1)
(br 104
(k 5 12 0x1894a55929aa1157611f5552e494a153b14b1f2c335)
(br 154
(k 1 1 0x11f)
(br 80
(k 2 2 0x1734d)
(k 5 12 0x691829f16c8f4f447e52b11765c94ec9252ab1565c90e3eab252a143fa3ea695b55584c496277)))))
(br 96
(k 5 21 0xb9137292b4471ec5ca5c751cc8910aa72eca4aac7d2451f19ca124c8d324bd)
(br 77
(k 5 15 0x8521c692447f57c9729c77276ad24d2d0d2b5284bb)
(br 93
(k 3 3 0x1cc58ae4d1)
(br 90
(k 4 8 0x52b44b15c45cca4ad2acbd)
(br 92
(br 170
(k 4 10 0x8f89694d14d3082b727cb121cd1)
(br 66
(k 0 0 0x0)
(br 100
(k 3 3 0xce9749da8b61)
(br 162
(k 5 13 0x12e1c4faa193e29e6a6056ebd295296155952487)
(k 5 11 0x51cec9f1a6a75dd4323c77adc3495969d24d3c7cab)))))
(k 4 9 0x252d12dc851fc8f2b4a70e6bd))))))))))))),
(br 144
(br 122
(br 108
(br 102
(k 4 11 0x8da6eb123c471cd9117489214a1)
(br 67
(k 4 11 0xbb56d534ed2f2245d33d1f51485)
(br 96
(k 5 18 0x67d427f69d9761c9759c4b62d774ec711572712a9b1ec55acc65)
(br 75
(k 2 3 0x46a4ca5)
(br 171
(k 2 2 0x284b1)
(br 46
(k 2 2 0x284b3)
(br 176
(k 5 9 0x3529473234ab1a4710964586a49acec5877baac421)
(k 5 10 0x3bacc4d8e6bba149bac53b16252a6a3d9664910b27126919c4b38e21fd62ab))))))))
(br 103
(br 162
(k 2 2 0x21491)
(k 5 15 0x2585f236ee2ec794db673719c9bd5c33a949bc8c871631f0be4d90eaba3eb74bc2de52b3))
(br 143
(br 68
(br 170
(k 3 6 0x6d2eed32dd291cd27)
(k 5 19 0x5e95c691ed2f16e4ab04732342856f274fc5bb4ca52a4a0da45da3d1b183534a45ba82b1))
(br 93
(k 4 7 0x24c54aac55c9cbd4d4d32b2b7)
(k 5 10 0x1e43ce9c39ca4bdac447162490619494a55ef4939a459e442c48e5b926a9)))
(br 148
(br 54
(k 2 3 0x712dd11)
(k 5 16 0x27e48ce21c516ceb12b11751127c9f8b754a1458aac5196ea51631b16ed32372f10ab3))
(br 153
(br 147
(k 0 0 0x0)
(br 88
(k 3 5 0x11b4dcc0ec4a0c4449)
(k 5 18 0x9f15b3053e0ff5969c712352349cdca934c39a8c9ba5cab4bc55d5ca53353b)))
(br 151
(k 1 1 0x71)
(br 172
(k 4 13 0xa8e7d8b4fd7755c9b23cab5bd7921cb7)
(br 157
(k 2 2 0x24cb7)
(br 188
(k 2 3 0xaba86bb)
(br 159
(k 3 4 0x9324e5491ebb)
(k 5 17 0xc4cdc4990a4dea6b7a82ce93756cb726d6d575554c5822ea222a646b0937a4aed3524f69)))))))))))
(br 102
(br 86
(k 5 12 0xd31f286b1684a36349b2dd0b0d224ec5c7d43bd8d6e98a92ccd32dd1bd389258b2379)
(br 133
(k 3 6 0x182939b243aacb7)
(br 57
(k 4 9 0x45b64d32251d4c5455651f)
(br 96
(k 4 10 0xab24c55e2d771ed6154d1b34c9b)
(br 105
(k 2 3 0x44c6d45)
(br 153
(k 4 7 0x24caba6eb1444d954d3b)
(k 5 12 0x2a4d962d2724e7f276475dc8f8ab446f649ac436553232a2891129b29224ab254552b7)))))))
(br 142
(br 185
(k 3 6 0x1232742d314bd1b)
(br 94
(k 5 12 0x524cf1c48d2dcac9f53b3130b392690f2935e4b1)
(br 153
(k 3 4 0xa91275946d29)
(br 192
(k 2 2 0x42d3b)
(br 96
(k 1 1 0x91)
(br 72
(k 2 3 0xa2aed6f)
(br 82
(k 3 5 0x9d99f6f24e39c2cad)
(k 5 14 0x14915a9791e8d91a93a6ebb25e93a6eb12936f24e952de26c8794cec3eacca4962cf))))))))
(br 147
(br 67
(k 5 8 0x58b6464b171f65c832c30b27ea5a82b5a872913f3b)
(br 108
(k 5 11 0x2ec52cdc3b47c6528c5716699976a8aacb11e4bd)
(br 148
(k 1 1 0x7f)
(br 133
(k 2 3 0xb0ab331)
(k 5 19 0x4dc7f214ad514a29a53334cb3266bd4bd435848d2e69f4eca5266b1262aa90aa2b029b)))))
(br 91
(k 4 10 0x4dc94a24cf1fc9b604ab5648fd1457)
(br 152
(br 133
(k 3 6 0x1dd1f77176ab27d97)
(br 67
(k 4 10 0x1771f2949727d7926cb14ec8f)
(br 75
(k 3 6 0x276a9ac4b3244c1)
(br 85
(k 3 6 0xbb2ee575e4bd2c49b)
(br 162
(k 3 4 0x2a5235114b79)
(k 5 13 0x6494b3347d234bc9317569cba4f9366097a91aae2b91f9d85dd2559137574ecc147c52af4e737))))))
(br 93
(k 0 0 0x0)
(br 96
(k 1 1 0x143)
(br 72
(k 3 5 0x4ed0b2249aaf475)
(br 155
(k 5 20 0x13627e865488a97aa6a091ad91d4a12b4c92c44fca4574ccab47d51)
(br 94
(k 3 4 0x1cd1b564d3)
(br 85
(k 1 1 0xb3)
(br 43
(k 0 0 0x0)
(k 5 16 0x3c8b0a1d46a9adea2cec6c8feb32b6d316656b3d1b2ee6765ca2d5c6ca77590734fa3e67ab297))))))))))))))
(br 141
(br 136
(k 5 15 0x27b3726f4d524a4aba3c90aafa9a679769e98333293234a46c8e735162d3)
(br 148
(br 96
(k 2 2 0x24c73)
(br 100
(k 2 2 0x1450fb13)
(br 86
(k 2 2 0x1b4b3)
(br 114
(k 2 3 0xbb47cb1)
(br 91
(k 3 5 0x2c48ed248d15d41)
(br 75
(k 3 7 0x8facc73284d333d1d)
(br 103
(k 2 2 0x47513)
(br 105
(k 0 0 0x0)
(br 66
(k 4 9 0x4994aa926452a6c54932398faae9128f91c57)
(br 48
(k 2 3 0xb12acd5)
(br 174
(k 1 1 0x149)
(br 162
(k 5 16 0x35424d551549b1f55249f12468ae5dacc811aa896747323e71)
(k 5 14 0x19552388ba6a9321571a1b2b35858d234da36536f51324989358c4c499cc59b1aa52931d)))))))))))))
(br 164
(br 163
(k 4 10 0x1412c6b153d3d2eccf1fd6935523)
(br 93
(k 4 7 0x15f167352a31d2dd755a4e5)
(br 100
(k 1 1 0x167)
(k 5 15 0x29ec5ab64bacd414f49b4cc8fadc91ac51d0a94d49b175335a57b2254a5156e508e658aa2cf))))
(br 82
(k 0 0 0x0)
(br 103
(k 5 15 0x1131763654159cdcb12b4c92a29aaa55d5a46725cb761d47)
(br 142
(k 2 3 0xf54ccbd)
(br 88
(k 5 18 0x53e6ec694f8f96e9ed04bdc9c4d9fd331376919b4d2f47919a99b94f548c7d)
(br 91
(k 3 5 0xcd3d5234ccc9)
(br 153
(k 4 7 0xf52f6a2ab5c4ad27abb)
(br 105
(k 2 2 0x24cf5)
(br 75
(k 2 2 0x113112f5)
(br 93
(k 5 10 0x48c4c2bb249b54c54bd4791b249d046aa826497a49d565054249cda1f6c28927b23)
(br 100
(k 0 0 0x0)
(br 86
(k 1 1 0x93)
(br 73
(k 4 10 0x15127a9a8d9a0ad24d6c24da462a49ba3acd87)
(br 102
(k 3 7 0xab19d355849b1ac77)
(br 137
(k 2 3 0x9ba649b)
(k 5 17 0x5ec9ca154c7b3548d1891b253d6733d446d5d49922d223faba19deab78fa72aac3d5b2a9))))))))))))))))))
(br 147
(br 148
(br 96
(k 4 9 0x13b44d331dd315152347d1d)
(br 114
(k 4 9 0x2648f8fa1ca2cec44b24b3294ab)
(br 142
(k 1 1 0x167)
(br 133
(k 5 11 0x2c46f2b481316a52dd31266c94f454cec8f9b335)
(br 105
(k 1 1 0xa9)
(br 84
(k 5 14 0x9f6846a9b48f96e9fbd53b2644cb64c91327aac48f9b2a51629b28a8920d33)
(k 5 15 0x2c576215ea4cd4a4f9369a899b3b6447db2612b48932452adc8b)))))))
(br 152
(br 145
(k 2 2 0x51537)
(br 153
(k 0 0 0x0)
(br 133
(k 4 14 0x324c1565a15e5651d4a5634b71fcb15cccd)
(k 5 9 0x4d53726b452ea2eb3fa29caa6a6a2c4d5c59795ae6f1f))))
(br 88
(k 5 14 0x2ac9bac272b1e6992cb71cc8132489b55232947d)
(br 160
(br 106
(k 5 15 0xb3a7659ad71f1536517733205473bc7f574449031326569)
(br 133
(k 5 12 0x2bab4d844f6c2c1544512f5c71039b21455b94a9)
(br 176
(k 1 1 0x99)
(br 142
(k 4 11 0x304acd449b26f335e4cd4f47f23c54b9499)
(br 102
(k 4 8 0xa32acd92ccbdd1d3362c89)
(br 77
(k 0 0 0x0)
(br 153
(k 2 2 0x244ab)
(br 158
(k 4 9 0x1471f4d49aaed6951d432dce5)
(br 67
(k 4 9 0xa293ebb2a4a150c8f39499)
(br 163
(k 1 1 0xab)
(k 5 15 0x1224dd82429ca5495b1f1b24caccd31124dca953555565458fb06bc91aa1aec9f1eb65112b7)))))))))))
(br 133
(k 5 24 0x2ecc11ab1f594611e53b2b4bd214872dd552b2e5364811a47d44ca5334a9475a7)
(br 142
(k 4 11 0xa93d4a2a671f28d6123c991fccd3953b)
(br 63
(k 4 9 0x2b2b29135126b1f51ca5324d5)
(br 106
(k 5 15 0x3049e9465e8cac1abe4da248b2b49f2cd69264a9)
(br 180
(k 3 5 0x4f8ae978d345)
(br 153
(k 2 3 0x9ed4535)
(br 163
(k 3 4 0x15927e97b6535)
(br 178
(k 3 4 0x6c8ae6663f51)
(br 168
(br 79
(k 5 12 0x5cca295d4d5456c85f231b28963c8726ca2bd53b)
(k 5 12 0xaccfc28b2333ab2c288d9b9367acf42b92fa2c4cab9d4549135da3f35))
(k 4 6 0x15c8733434c7d6110313))))))))))))))
(br 153
(br 133
(k 5 13 0x5b983290ef574fcd513667574cd3645499aa54bd47)
(br 77
(br 100
(k 0 0 0x0)
(br 108
(k 0 0 0x0)
(br 164
(k 0 0 0x0)
(br 103
(k 1 1 0x11d)
(k 5 15 0x9b8ab3d63a44652c13955d3353b294ad4bc989a6a88e594b3297a8e9f9aaaead2b12b29127745)))))
(br 142
(br 94
(k 4 11 0x4c9266ad44acd14a8c8c7d4ecb729579)
(br 122
(k 2 2 0x59ca9)
(br 148
(k 1 1 0x13b)
(br 82
(k 1 1 0xb1)
(br 72
(k 3 5 0x304aca7aad19c9f)
(br 204
(k 1 1 0x151)
(k 5 17 0x13b54c23e829bb1e3c9aaa9ae25c662335571f33c72aecacb04558fa5666e6aa77571ca7328269)))))))
(br 148
(k 2 2 0x3d545)
(br 151
(k 4 11 0x8fa4ca3364b1504d533c9f2ed47)
(br 160
(br 106
(k 0 0 0x0)
(br 177
(k 1 1 0xcd)
(br 108
(k 0 0 0x0)
(br 103
(k 1 1 0xf5)
(br 88
(k 3 4 0x395514ecd3)
(k 5 22 0x930935b9de1baa6548c6358f617d46698d29a91e398c5b355a2adea5dc7c44cec9f122bd))))))
(br 154
(k 3 3 0x514cd2a6f5)
(br 108
(k 2 2 0x1eb51)
(br 82
(k 4 9 0xb7444bd224ab5753d16f4528acf)
(br 103
(k 3 4 0x24646a4543)
(br 68
(k 4 15 0x4b94655a8e6497b451cc69284b14f4913949f)
(br 157
(k 3 4 0x48d5727d31)
(br 88
(k 4 10 0x9190264ad26a9764f89f558f331)
(br 136
(k 2 2 0x2dcd3)
(k 5 11 0x1fc98a4c974f4753048faacc909148e622b59aa9aee69d445c66246a7c9b8ab1968abb902b7)))))))))))))))
(br 159
(br 137
(br 152
(k 5 15 0x15139a6ebb15c973546d152cf20c991de9bc7c47ea33526a6acf43999b0b)
(br 136
(k 1 1 0x135)
(br 106
(k 2 2 0x1531f)
(br 158
(k 3 7 0x57d77a8cdd534bc83)
(br 133
(k 1 1 0x153)
(br 88
(k 1 1 0x81)
(br 166
(k 2 3 0x1414bd6f)
(br 172
(k 3 4 0x5055328abacdc9b)
(br 162
(k 5 9 0x1350970aab36c95264840aeca943899398c0d7e6f51)
(k 5 15 0x8fd4c9b63ca527d9924c892a36130f2355d8d5956f))))))))))
(br 77
(k 2 3 0x874ed11)
(br 133
(k 5 21 0xa5162cd6156d3955d3056534cbb584d95345dcd498d253d50466d9d574bc9f)
(br 151
(k 1 1 0x149)
(br 152
(k 5 18 0x87498e65daa63a9516a8d57a99f1f0eb351df3d4ec12f1f66b4c9bca447d62a527d43)
(br 143
(br 93
(k 2 2 0x5d4d3)
(br 103
(k 1 1 0x135)
(br 54
(k 4 8 0x2b4bd2c4c94453d4a549)
(br 82
(k 4 8 0x324ad2f4754d55336511)
(k 5 23 0x14fa0aaeb1aee50afa9aa6ea98ea4391a88b34ab276b319ad91eab12f4c928b2928b49)))))
(k 5 21 0x1222cd529ad14ad32446ac46ccec54b12a69aaabacb5d1c5115d4e55a4c156cef3355134d41)))))))
(br 157
(k 3 5 0x34cb32cab751d3d)
(br 155
(k 4 7 0x294b72ac9f5649b13f13)
(br 163
(k 4 10 0x224cd2dd5334d652ad5926cbb)
(br 91
(k 4 8 0x4a5414d5313349b52d43)
(br 102
(k 2 2 0x1352ceb3)
(br 171
(k 3 3 0x21c9b176c9)
(k 5 20 0x9b252979564dac2b9a86a4b02acd9c8fa954129f3125f2315c7f12660a5ca1cf42ee3b77)))))))))))),
(br 152
(k 0 0 0x0)
(br 108
(k 0 0 0x0)
(br 114
(br 142
(k 1 1 0x145)
(br 150
(k 1 1 0x12f)
(br 105
(k 5 16 0x49e928f8a23eadeaf90aa29275e96ab958d4724ca9)
(br 148
(k 2 2 0x2e49b)
(br 93
(k 5 13 0x4cc50692285454d4811d49f5c93b2724ca0a931f60487)
(br 147
(k 5 18 0x64af429cb15eae4ad1dc9b3144dadc2c6927f0ce9f274b5192a1136a944c8716ecd)
(br 84
(k 2 2 0x504a7)
(br 79
(k 1 1 0xb9)
(br 77
(k 4 11 0x55b35472bf492b4a2b155d5458144cb5)
(br 153
(k 2 2 0x58ca7)
(br 174
(k 0 0 0x0)
(br 98
(k 1 1 0xb9)
(br 90
(k 0 0 0x0)
(br 91
(k 1 1 0x121)
(br 102
(k 3 6 0x49992a3226a158d47)
(k 5 28 0x204c957ca314589274911d5412ac792c54d4d4a1538de89ae46758c7751c64a4d5923487))))))))))))))))
(k 0 0 0x0))))
  ⟩

private theorem certificate :
  ClosedState 0 238 (0x1002200c000000000000000000000000000, 0x100c5d08b0100400000000000000000000000) ∧
  ClosedState 0 238 (0x202200c000000000000000000000000000, 0x5c5d00b0000000000000000000000000000) ∧
  ClosedState 0 238 (0x42200c100000000000000000000000000, 0xc1d00b0000000000000000000000000000) ∧
  ClosedState 0 238 (0x1002200c000400000000000000000000000, 0x100c5d08b0100000000000000000000000000) := by
  rcases cert0 with ⟨s1, s5, s0⟩
  rcases cert1 with ⟨s3, s4, s2⟩
  exact ⟨
(br 89
s0
s1),
(br 146
s2
s3),
s4,
s5
  ⟩
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro c hr hb s hm fr fb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact conclude certificate.1 hr hb fr fb
  · exact conclude certificate.2.1 hr hb fr fb
  · exact conclude certificate.2.2.1 hr hb fr fb
  · exact conclude certificate.2.2.2 hr hb fr fb

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3.result

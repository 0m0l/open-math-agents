import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

-- Credit: @bigdegenenergy
-- The checker adapts Michael Siebert’s merged Green14.W_3_15 certificates.

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3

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
  ClosedState 0 238 (0x204002000c010000000000000000000000000, 0x174d20b0480082000002002000000000000) ∧
  ClosedState 0 238 (0x200402000c010000000000000000000000000, 0x134d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x200002000c010000000000000000000000000, 0x4574d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x302080c010000000000000000000000000, 0x44d20f0588000000000000000000000000) ∧
  ClosedState 0 238 (0x302004c010000000000000000000000000, 0x44d20b0588000000000000000000000000) :=
  ⟨
(br 73
(br 63
(k 5 17 0x1470872529f55cc59aa92d72ec51d771d49490a2c5468aa993a3a90f032449915ac1206cd19ae5)
(br 102
(k 5 13 0x28c4494f035149d0e2a10e28f5ec29caf9aab456b5c810aa9515ec1)
(br 98
(br 94
(k 4 10 0x484ee0e29f1ddae4caa64394e7327b1b)
(br 76
(k 0 0 0x0)
(br 83
(k 3 6 0x35d752bc8149503)
(br 59
(k 1 1 0xd7)
(br 129
(k 3 4 0xd709bd3ebeaf)
(br 74
(k 2 2 0xbb17687)
(k 5 16 0xafcfdae505371cd229f17d5355c42a1ca113ebb51c44d0ee5282489429d46c5093e81)))))))
(br 94
(br 148
(br 141
(k 1 1 0x8b)
(br 117
(k 1 1 0x17f)
(br 189
(k 1 1 0x73)
(br 192
(k 5 9 0x8f56a6a4491340a8f4313e35cf715e8929ce644d02d4dfc77)
(k 5 12 0xd71ae7118290a6692a8ead21c1c7761dadea790e40a82a3d14d11afa9)))))
(br 160
(br 64
(k 3 5 0x234689c49135cad)
(br 22
(k 5 13 0xe7abca18555d93eb79ee6894e7315f1b286d713e91146eb1221d)
(k 5 13 0x8d8ec8d0aa4695a4f8af339373b913d3945ab94e730e650a445ee8ad7176eb)))
(br 108
(k 4 8 0x1834554ca72043946d65)
(br 71
(k 3 7 0x90d4d1b3448751513)
(br 161
(k 3 5 0x4855952439a34d7)
(br 155
(k 4 8 0x4f59d545655e440983494951b)
(k 5 11 0x75a3471495472eb1b15ace8723892160932928768dd1446acb6f)))))))
(br 87
(br 114
(k 4 8 0x5bc5507147a5299d4c9127467)
(br 71
(k 0 0 0x0)
(br 78
(k 1 1 0x9f)
(br 43
(k 5 17 0x1030e292916ad46c5f038d46beab81e39a3627aa65390e908be45a2499206d1)
(br 28
(k 4 9 0xca1c5ae6092258a7c3ab4443c6c5f)
(br 22
(k 5 16 0x6b9c4d13055703d2121c75264791b4b12244f9063dc5f6890e4c994a7)
(br 14
(k 4 6 0x1c47bb445f1ac45a9d25)
(br 50
(k 5 18 0x15f344252928b290ade55569a233aa69f17d570a28b206a71ae750a745a1c99)
(k 5 14 0xe2d70aa6bcd56f17d5746c0f19c9921cd154ca7)))))))))
(br 76
(k 0 0 0x0)
(br 83
(k 4 12 0x28a2b5af352256f46c8f4f52927c8da44c1)
(br 86
(br 104
(k 1 1 0x6d)
(br 107
(k 5 12 0x484955d53723c369b2428d24e551504e647a429f19c43a744fb2d8b)
(br 79
(k 5 18 0x2722525560553594a14e5339a8774690a479b2730e58740d47)
(k 5 17 0x87274954fe8a40ce665a523aaa68d903350a346c813dd379ad0c6923c8d))))
(br 79
(k 5 11 0x1468e9ca689c49d4d428aed532be4d5ae162d794a3a44e76731aeeb)
(br 107
(k 1 1 0xb1)
(br 96
(k 3 5 0x143215dc4c9d)
(k 5 17 0x1133ac5093906d5d9ca875b4cb2db2958ab2a29c5210735d9ca8d1d73b40c236269d1d691))))))))))))
(br 67
(br 98
(br 117
(k 3 5 0x2368b23eaf2ec81)
(br 114
(br 141
(k 1 1 0x8b)
(br 64
(k 1 1 0x9f)
(br 78
(k 3 4 0x2bcbb55c8d)
(br 101
(k 1 1 0x147)
(br 81
(k 5 15 0x2ea9c8f3474fd891cc9147d5d1eeaf44c551dd57)
(k 5 17 0xa122483142af184711e46d1fcb147d3b55c992544fa458b))))))
(br 141
(k 2 2 0x4f4cb)
(br 88
(k 3 6 0x28c6d1c481254cb)
(br 101
(k 5 15 0x2eb212bc2525212757976650ed394968a50a8e9f252512435962cbd)
(br 74
(k 2 2 0xeea7)
(br 205
(br 40
(k 4 13 0x1ee5c902349b2a39423f8d69f29ca8aed1d)
(br 64
(k 3 3 0x9f23aa714ebd)
(br 65
(k 3 5 0xa72ec2ea72af15c9d)
(br 162
(k 5 11 0x2eea3a7cd71aca71dc5c9764fa7f5913e55d7af70c2e90612849f2450a9c9d321)
(br 78
(k 2 2 0x2769f)
(br 197
(k 4 8 0x12153c890b946cac771a453d4cd7)
(k 5 12 0x2f4791279089f509d2899ae538b9a0ca4ad984911218e8ee51e9f53)))))))
(k 5 14 0x2bca14ac4faf4d71fd8b4a44fa3a95a8c61142a7264215165dae49d))))))))
(br 70
(br 92
(br 88
(k 4 9 0xa117c6514c8f35c73164af)
(br 218
(k 1 1 0xbb)
(br 79
(k 4 8 0x57a447b9126d274671c457aeca1)
(k 5 19 0x14e8b3a4592424953c89214731c4990da83082ad2746735c8f0ce38a4256b1c4594e5e8cea1))))
(br 117
(k 5 15 0x2b4639cc911e463d1c65aeca34a451a3c6cc6c991229d30eaf1224ec7c8da06b1)
(br 172
(br 72
(k 2 2 0x176c7)
(br 99
(k 4 12 0x364124d9419765519c4cb953b22c7f334d7)
(br 88
(k 4 8 0x61643291acd733451b946c95ebb)
(br 83
(k 2 2 0x2848f)
(br 80
(k 4 10 0x15e399546b19641c4ce5334d728c95)
(br 32
(k 4 7 0x1454a41fd5a9f264e535ccb)
(k 5 12 0x10323c45c8490ab43caf4cb1b2491d47f15a5739456a926c8fe4ca566bae24597b29)))))))
(br 161
(br 88
(k 2 2 0x2b495)
(br 99
(k 4 12 0x27ea32b4a108d3b3349d35c5f1fc8b)
(br 141
(k 2 2 0x54c95)
(br 78
(k 1 1 0x9f)
(br 74
(k 2 2 0x1ccbb)
(br 148
(k 5 14 0xa2cd55115b4fabe2b6da5d9815ec84bbd2456cfcc3cac7f51c4fb5c6d)
(k 5 15 0x1cc832f45ea849ca428f073459b23897a519ae6583a538b20851ea09d2ad)))))))
(br 88
(k 3 3 0x2bccd2a6e5)
(br 83
(k 3 4 0xa88659ad14d7)
(br 93
(k 4 7 0x13513e4f4e2459068d93a67)
(k 5 17 0x57a84831d47f1b45ea24569945f35c9517acb15f1b15e32d3e6717a569468f2be2b4ce51b1c9d))))))))
(br 56
(br 168
(br 142
(k 5 15 0xbdceb06aad057546d6d4e53b2a73d15f431ee8de2cccaa6e527b2b)
(br 102
(k 3 4 0x282a30a16395caf)
(br 92
(k 5 17 0x28d8e448ca395023987e359765754cb128aaf1769f2a6ad0ca9913ebd)
(br 178
(k 0 0 0x0)
(br 88
(k 3 4 0x35a606a62d2b335)
(br 86
(k 4 7 0x112639533f97a3aa3655)
(k 5 12 0x4f99650506bb112514aa458eab690a51522af05557a8457c6c2257a50b1cd7)))))))
(br 147
(br 117
(k 3 4 0x2eca334529)
(br 104
(k 4 11 0x8995e458ea63b07412c4514f557)
(br 161
(k 3 4 0x4a4bb4ec8b)
(br 158
(k 1 1 0xe9)
(k 5 18 0x4f8aaaed7a3f8c27299a9daaf411eea11ee4fd74acdb4acd6c5dba44d652b110a57942512bad9)))))
(br 154
(br 116
(k 3 6 0xc7226bb474994f4eb)
(br 158
(k 2 2 0x46cf7)
(br 141
(k 1 1 0x13f)
(br 148
(k 5 14 0x89924bd2ecaf2643b9b4614fc5eae479306d92269dce4eb)
(br 172
(k 4 9 0xc8b1cf7322bb5b4c8e64cb5c4b1)
(k 5 11 0x519ee4fd0435abc7f32c898f78e95e95aecccac439b64a0aa6eb))))))
(br 160
(k 3 6 0x1ef75575574a539)
(br 104
(k 3 7 0x13944d1d54d3d57593)
(k 5 23 0x31c2e50a66a3a47932308f29c92a489765895e65a766cd0c6caf45ea56b6d746cdc45cc0ce5))))))
(br 63
(br 99
(k 3 4 0x47ca129ebb0aad7)
(br 141
(k 2 2 0x39503)
(br 92
(br 79
(k 3 4 0x40c652b529)
(br 83
(k 3 4 0x812928b484a1)
(br 169
(k 0 0 0x0)
(br 52
(k 0 0 0x0)
(br 53
(k 0 0 0x0)
(br 88
(k 1 1 0x103)
(br 72
(k 0 0 0x0)
(k 5 19 0x496a34761d574d52750d39283a7515290f7519cb2108540b5c81ab455dae730b29d16c50a068b))))))))
(br 102
(k 1 1 0x145)
(k 5 21 0x243291d4f751d571a4992848515b2b4751f52495244488a74aaeca2a7475903531030323ae5)))))
(br 147
(br 35
(br 141
(k 3 3 0x2829513ae5)
(br 117
(k 2 3 0x1214d4bd)
(br 197
(k 3 3 0xa71a2510a321)
(br 148
(k 5 14 0x9936475274a707990d0d133dc56ba4611728128741102909ca5ed646c8da57a92b1)
(br 88
(k 0 0 0x0)
(br 40
(k 4 8 0x832e4a2b445392abb2929d28ba7394cb)
(br 101
(k 3 4 0x1a25d97b43)
(br 211
(k 2 2 0x242a3)
(k 5 12 0xa71a24497a908d256683450ee2157a57aec47a762995a34906515126c9029f394519433a68a9d)))))))))
(br 88
(k 3 5 0xafd64e9254d1)
(br 99
(k 5 9 0xa32b5291853b1d69d15abd3644185751a922f916a1)
(br 114
(k 0 0 0x0)
(br 141
(k 1 1 0x14f)
(br 64
(k 2 2 0x544bd)
(br 78
(k 4 7 0x26aa4996d11eebb5d4e9)
(k 5 17 0x5795c4749f20e425e8d2ccb1630a92a71d456a242be52cb15a95244489d21752abb))))))))
(br 141
(k 3 3 0x58d1d2a377)
(br 94
(k 5 14 0x242a98f28fab469544a0a42214acd12ec6128481)
(br 186
(k 4 7 0x2a2ad963532a69d32d99)
(br 99
(k 4 9 0xd720ccd3ad3b47c6d47549)
(br 64
(k 4 11 0xe940c9f14d3b28d21334d728529)
(br 116
(k 2 2 0x2b529)
(br 167
(k 3 4 0x12956c89d151d)
(br 148
(k 4 13 0x2862bebebcab48335cbb32cd12753f524a1)
(br 156
(k 5 16 0x68d14952ed131e457a845f2aeb128b993acd71d53f33551)
(k 5 21 0x9094344d6b54d89365515b4692868a486b2bcae28f91fa0ab468aed2b66549)))))))))))))))
(br 148
(br 117
(br 87
(k 1 1 0x71)
(br 59
(k 4 14 0x177273a5135ed971ad334ed5358d6f35d39)
(k 5 19 0x8d154cebb11e731fc8b20c9965d335bc6b177471d250ae4a3ac438ac6d71b33918f25)))
(br 107
(br 94
(k 1 1 0x89)
(br 92
(k 2 2 0x8115e83)
(br 161
(k 3 6 0x4fca132d355253b)
(br 162
(k 4 8 0x15aa0a8c8129cc1055bbadaa8c8513)
(k 5 14 0x1cc3995446b6549274c7314af15aa728463a0cb5996c10a29f88350ce489abf25)))))
(br 63
(k 2 2 0x53cf7)
(br 92
(br 78
(k 2 2 0x494bb)
(br 80
(k 3 5 0x14f514994ccc7)
(br 93
(k 1 1 0x6b)
(br 99
(k 2 2 0x29cbd)
(br 162
(k 4 8 0x1210e25251a55243352723d15c36b1533)
(k 5 14 0x56c84af51ce5524c5265251c53913722d275789a92a8e5e8e647902a31eea3a0d33))))))
(br 83
(k 0 0 0x0)
(br 163
(k 0 0 0x0)
(br 99
(k 0 0 0x0)
(br 98
(k 4 11 0x4ce6e53d6d5764eaf274e9265254e481)
(br 70
(k 5 9 0x9d284ad15e225965726ed911f3b1ac8984b44aec1ace6bd)
(br 35
(k 4 9 0x8b1ac775643bade5761d3949483)
(br 146
(k 1 1 0x177)
(br 28
(k 3 4 0x389122153aaf)
(br 14
(k 3 4 0x4d4651c49d)
(br 21
(k 3 5 0xb12a9cd3711657)
(br 7
(k 4 13 0xdaaf458ca3c946479b24e9cd4f22483)
(br 157
(k 4 7 0x2bc4dce671215272248f)
(br 59
(k 4 7 0x2f4544832249d0ced6af)
(br 71
(k 0 0 0x0)
(br 101
(k 2 3 0x1c4af27)
(br 51
(k 1 1 0x73)
(br 27
(k 0 0 0x0)
(k 5 11 0x388af56a56a490af727438a24d91423c93ab2a926c9324495c1c52b3593aa4ab699aca6c97a83))))))))))))))))))))))
(br 94
(br 108
(k 3 4 0x4953735ceb)
(br 83
(k 4 12 0x24e39ade3ba57212553d314bb524c7)
(br 68
(k 5 13 0x4a9c4832857f4945dbac792bc49e4292883a0ae45cb4492b14cb)
(br 99
(k 2 3 0x11d44ceb)
(br 169
(k 4 8 0xf75dc4d471543babc17ae4eb)
(br 104
(k 3 7 0xa895e90a92bb154b9)
(br 147
(k 4 10 0x484eeba91ea19439e9cd472e4ad)
(k 5 15 0x1dc3bb14898ba4c8c12e51a4295a3b89227b139a8c52e4e2f71434712189a3c41b5ceb))))))))
(br 76
(br 98
(k 3 4 0x488657294eb9)
(k 5 17 0x3987335996af51c3dce93ad474591e689069a94251ae4519d67f0fec712a50b6446b04a7))
(br 184
(br 169
(k 4 8 0x2bd4f227372b4a731d472beeb)
(br 183
(br 83
(k 0 0 0x0)
(k 5 21 0x13b20d591ee0ee3599437365330a25753cd19bab23382d4eabc810e28f31c63baca8d1ca8dec7f))
(br 155
(br 51
(k 4 9 0x9dabd474ccf7494a71fc8b)
(k 5 12 0xa48a190a4a7489d9ad8a9c94462e148f07e8d1827f15e154a26b91e144e23f8bb4894e73))
(br 71
(k 0 0 0x0)
(br 162
(k 5 18 0x4cd5ed7276a322c7baec45a446729cc49fcd131cc2d1d6d0adafbad3518e9cafe9ac4c22ca34f)
(k 1 1 0xbb))))))
(br 157
(br 99
(k 2 3 0xb7a2ca7)
(br 117
(k 2 3 0x46d1d27)
(br 162
(br 87
(k 5 12 0x22c298d69acdc9d19c459cc8d226399729286e93aaa4eb14d94fd33)
(k 5 16 0x1130692394e99a263149b8fc8f7bae47732c2d0e648a82819a31d11a9d214d904eab4d6d70e2c1))
(br 107
(k 3 5 0x8d1c52736543)
(br 137
(k 4 7 0xb91c4a8cdc9d504d128735)
(br 71
(k 2 2 0x116b9)
(br 53
(k 5 11 0x2b64854e68a66a3ae45cc953d32c772423051a4858a38935a89b337)
(br 59
(k 3 6 0x15ea31a53920559)
(k 5 17 0x1372e41722d5bc5e49c7e468ce5398a9f8e6a3949c69b28b1222e546509b28114e5b)))))))))
(br 31
(br 93
(k 4 8 0xb94945ca72a394ea11d6c7364af)
(br 99
(k 2 2 0x22ca3)
(br 96
(k 3 6 0x2bca75ad3919473)
(br 83
(k 2 2 0x4acad)
(br 117
(k 4 8 0x525351ccaf49cd95bd33)
(br 64
(k 3 7 0x1131fc911dc85364d7)
(br 87
(k 4 8 0x11c532b327106d74cc1b58a329ac9bb6467)
(k 5 17 0x9c93958d16a39aec994541a4ab2a4e3dd4268ae47721450c4cd9))))))))
(br 144
(k 5 17 0x7babd495648135cd8c9cbad44c736457a842ac4c50bac8f54c48dbc50aeac5)
(br 108
(k 3 3 0x35c9ba8525)
(br 104
(k 1 1 0x135)
(br 147
(k 2 2 0x1731d345)
(br 137
(k 0 0 0x0)
(br 142
(k 3 4 0x524af54485)
(k 5 11 0x479c47f54c9acdd6f272a2ab24092b50b0a56a9eb906d5c9825395a3bba454f12c5))))))))))))))),
(br 144
(br 138
(br 92
(k 2 3 0x28ca743)
(br 98
(k 5 16 0x14908918d37898af6b95f3997a5d0b7acabedcb3249b4248a9240a8b4f1132716dc4b3b714a55d)
(br 96
(k 4 10 0x15ec4adc952851315f411fcc4ae2cd28291)
(br 102
(k 4 11 0x36493abd2b5cc812ad030d493254a1)
(br 72
(k 3 7 0x5ccbb271ad5d51513)
(br 80
(k 5 20 0xacabd135b47528cbb24c7b54ca4adc394ad334dc7f5c55d50545)
(br 94
(k 3 3 0x5c43cd6541)
(br 46
(br 57
(k 2 3 0x8735cab)
(br 64
(k 1 1 0xb7)
(br 60
(k 2 3 0x1293448f)
(k 5 20 0x9f5ba245f40ccb15ea323d731ac4918493b656d18c43a9cac9d493a545b92ad712a225ae7f))))
(k 4 8 0x11a872dc3651a958955db2253dd4d7)))))))))
(br 153
(br 102
(k 3 5 0x26b04a51d4296c31d)
(br 160
(k 2 2 0x1571d)
(br 92
(k 3 6 0xbb2eac529d7747531)
(br 80
(k 4 15 0x6294eb6926a98ea5bd351b6b5315dd3f30529)
(br 58
(k 4 7 0x18a7b29e9324f311cab715e5b94f2924eab)
(br 152
(k 1 1 0xd9)
(br 186
(k 4 6 0x634956844f96e54b14d9326e5)
(br 201
(k 5 15 0x4fd357747557555270629e69a8daaab99b2bb8db992ad5d2aa94b0462dc4e5)
(k 5 14 0x2bca6a55854fd775b5495852902a952b8a3ba9aa8cca50f25b56124952c50a524b9491)))))))))
(br 148
(br 108
(k 5 16 0x1a5a6954251f4450d4754ad5d35c5d4dcc119581)
(br 96
(k 2 2 0x394af)
(br 170
(k 2 2 0x5ed6f)
(br 58
(k 3 7 0x14d2f4772855957493)
(br 94
(k 2 2 0x2359f)
(br 80
(k 3 4 0xc3615254d)
(br 137
(k 2 2 0x4dccb)
(br 101
(k 2 2 0x394c5)
(k 5 13 0x5b55ec50af778af62d35b50afa6b9445a4ca4e3c62b5c5287762e4c62926b70bb8518a49)))))))))
(br 96
(k 4 9 0x57c4c2dc7fa28c6bb474d7334e5)
(br 173
(br 108
(k 5 13 0x43aff45254752854f4bd310afa2c9c55b5ccd28b55)
(br 102
(k 0 0 0x0)
(br 98
(br 91
(k 4 5 0x35d6b142af142b928313)
(br 107
(k 2 2 0x5854d)
(br 196
(k 4 13 0x44c448ee9babd5d1255940d495cd075852f)
(br 58
(k 4 9 0x24e9ba86af28287284a529d5d)
(br 73
(k 2 2 0x11775)
(br 166
(k 5 12 0x15f4149d6b46c57b957128644aaeb91734fa9e491cb2f1e513)
(k 4 9 0x1452b2a14bcb988449294a2d855d10f41)))))))
(k 5 9 0x1d43aadc5d5135711a611fccb18d9389252af472892a10c2a9))))
(k 4 10 0xa28a749abd0731d371534f152cd19a6326e9f))))))
(br 148
(br 96
(k 0 0 0x0)
(br 78
(k 4 12 0xa12dca91e46b4948724f5d5056f1726bc553f)
(br 137
(k 4 13 0x14305550c55615c49326f6f555534954d4c541)
(br 152
(k 1 1 0x99)
(br 92
(k 4 9 0x5ea4eaea924c8baa6a6783)
(br 82
(k 2 2 0x58541)
(br 114
(k 2 2 0x19759)
(br 62
(k 1 1 0xd9)
(br 84
(k 4 10 0x2bb27174d14cc651e5415b525)
(br 182
(k 1 1 0x19d)
(br 42
(k 4 7 0x89504932845662aa0ac2af57525)
(k 5 17 0x3641332735c8d1b56f1ac79575b2c0947b8d64d1504611b333))))))))))))
(br 104
(k 5 21 0x9aac6b793557a8715574e55b48d40ca946ca54cd1d4c47917799a4ed2cbc5065f4727f59)
(br 152
(br 137
(k 5 17 0xbd5d96e3d8c64c8bb3ac9c533bd4154d7757d375bc93)
(br 149
(k 2 2 0x26ad9)
(br 172
(k 3 5 0x1732c38d53caeaece5)
(br 102
(br 153
(k 5 14 0x54849d7e9e93aae3bd5f651d597474e4975274754775a63a4e4cd8477b648ea9d41)
(k 5 13 0x56eca3f8d6498abb8946a394ed95bce51b254a9f03))
(br 108
(k 5 18 0x9f5cc27e4ec6ae249ade81891b5aba6b8af3c8ca5384fc9d7627cbb3bcbd330a1b2a66a3)
(br 186
(br 176
(k 2 3 0x10346d35)
(br 151
(k 3 6 0x2ece5514ef40c93)
(k 5 11 0x15295176e5126c115fa7b375d1ca752ca5dd772729c6a5768ea1ca7c0c56d771b)))
(k 2 3 0xadb955d)))))))
(br 160
(br 137
(k 5 16 0x819fae655d32c4ad61dec62bcba2bd822de4a53e87153bd2f584a9)
(br 102
(br 149
(k 0 0 0x0)
(br 167
(k 3 3 0x10f4313335)
(br 80
(k 2 3 0xa921c89)
(br 185
(k 4 6 0x4fcb750cef2875713b03)
(k 5 17 0x206c72555b2e49921caf2a4ab1045315e60916ab9ca43adc9d4d54309344889d4a6b15)))))
(br 142
(k 3 3 0x15f33266c5)
(br 96
(k 3 3 0x29c24daf33)
(br 138
(k 5 17 0x53ca1abc4953f2bd222be6a5bb3218853248ee2e713591464f173912865d0c5acb5c95)
(br 167
(k 3 5 0x56c8db14d740d3f)
(br 162
(br 173
(k 2 2 0x39559)
(br 172
(k 2 2 0xb915365)
(br 93
(k 4 7 0x13f528e699cbc99abd81)
(br 114
(k 2 2 0x25ea3)
(k 5 18 0x51c29666a3a4aa6a6e77956aa9475396ec4b325953f46ca726691495576b8bd5c8c536ad72f)))))
(k 3 4 0x28e9d4ccbb))))))))
(br 164
(br 102
(br 108
(k 5 9 0x49559091b0cd57126a9928a5d05550c543caaa3193a4a93355d9454865b0a4a81)
(br 67
(k 2 3 0x92c5489)
(br 175
(k 4 10 0x18249c55256a5354752f41d61)
(br 153
(k 5 11 0x60d7124e54927b6a7e81b044ea4ea10a760bbc911ae4996e5794253cd49aae715)
(k 5 15 0x31932a76c5455cd4f16e8124559475356449be04a7ae771)))))
(br 151
(br 108
(k 5 12 0xa115650d1435eeaa2a4450cd55509950b04595751f465b0ab657af281a1c99c9464daf71)
(k 5 14 0x494915656d27ee528ec147454d140bb456092a5298a515ca3064e54879b094dae94592a6b33))
(br 96
(k 3 3 0x5ed072cb27)
(br 74
(k 5 18 0x14f1425dd763f91a6294e54acac8c9d892dc50959a6a044d64eb2a8f0720f7126453a951d)
(br 131
(k 3 5 0x3955915f0346d35)
(br 81
(br 142
(k 0 0 0x0)
(br 176
(k 5 9 0x27c6cc9c6ce24a3d655d0cb3f5ac5495f032baa5)
(br 184
(k 4 6 0xb92b6e51256bb131557d43)
(br 72
(k 5 8 0x14cbad3cb90d69f264274933da4a77267a11813da8689)
(k 4 10 0x1150f65793327495332cab927c5bb5ca5)))))
(br 114
(k 2 2 0x6a4a1)
(br 84
(k 4 11 0x2fc9db26b94e4994a875746b2c33f)
(k 5 12 0x995846cd6d470a1dd70315535251276ce84badc4a528a9ac0c2864b5d)))))))))
(br 184
(k 3 4 0x1150b5d3e2b35)
(br 80
(k 5 17 0x22ab6a392ac2d150753d2b5bccd54c54c0d151d4c0ab62667e8aa9a95a073515e66b4325)
(br 146
(k 3 6 0x11515ed71f51341c89)
(br 138
(k 4 14 0x13e912bdc52ab893894e2ea8b811d44951c99)
(br 102
(k 2 3 0x20ec335)
(br 208
(k 4 12 0xafa2b32deb5a36abb271d57522d2b)
(br 58
(k 2 3 0x4feeb61)
(br 200
(k 5 12 0xa2b14b29575bd799f9dd032545794c57a2d5d4ad07)
(br 154
(k 5 14 0x11335d27514b2b264f956538d7a7887938c5234d71168ac1d84bc94d034ad5b)
(br 216
(k 0 0 0x0)
(br 224
(k 0 0 0x0)
(br 129
(k 1 1 0xc5)
(br 98
(k 3 4 0x13fa2c9c8b)
(k 5 15 0x2c31335d4f091a292b6f51c5e4af4dd576654757d73a2843d1443924ce3cac6adabb27)))))))))))))))))))),
(br 91
(br 87
(k 0 0 0x0)
(br 107
(k 0 0 0x0)
(br 149
(k 0 0 0x0)
(br 102
(k 2 2 0x4ccb1)
(br 174
(k 0 0 0x0)
(br 84
(k 0 0 0x0)
(br 104
(k 0 0 0x0)
(br 147
(k 5 18 0x48448576a3a6662af4a0dccab17ab9243394c55729c9d594854ed49)
(br 137
(br 146
(k 2 2 0x4e4a3)
(k 5 14 0x518eb5e9424dc4a9e4a13e8bb3498321253391465093256ae424e43315951f2c4629ee9d))
(k 1 1 0xab))))))))))
(br 116
(br 143
(br 158
(k 0 0 0x0)
(br 131
(k 0 0 0x0)
(br 149
(k 0 0 0x0)
(br 167
(k 0 0 0x0)
(br 86
(k 1 1 0xc7)
(br 102
(k 2 2 0x18265)
(br 92
(k 2 2 0x4d4bb)
(k 5 18 0x859292262bad3b5b5354e5811e458b9489b0458942bb26b311621c5767729c316725ea52a5))))))))
(br 158
(br 157
(k 0 0 0x0)
(br 154
(k 2 2 0x46d21)
(br 149
(k 0 0 0x0)
(br 172
(k 0 0 0x0)
(br 79
(k 1 1 0x143)
(br 67
(k 4 10 0x8b3acc7334772f4e52c472cc527)
(k 5 18 0x12719a7ba4a5da624c962508e250d7ab298e3bdd63ac53d165229d1a4958a2964f1b)))))))
(br 144
(br 129
(br 117
(k 2 2 0x26ec5)
(br 102
(k 2 2 0x54535)
(br 152
(k 4 10 0x4d4c721c6d215752f4ad514b9)
(k 5 16 0x29414a9f29d8a30a468a468faf71375555162cd44fd3c9dcccc132cc7))))
(br 85
(k 5 18 0x77893988beb7aa31b252b962d3318f4f126eb26acd236a0d24cb55d6d4ed4d)
(br 153
(k 4 10 0xa118eb9334bb55ccb24d314eceb)
(br 83
(k 5 13 0xbd18b45534c1244515eea155d6f32c932c3313353b)
(br 101
(k 4 11 0x2ec5da53371dd4d304a155d8756c7f)
(br 141
(k 3 6 0x2e4934c4cd3ac7b)
(br 73
(k 5 16 0x8b1f4ad1545ea9489b146918a8728ac1244eb226ab942bb4c4ef1fccd)
(br 170
(k 4 10 0xbd584bb53cad224c717b071fd49)
(br 99
(k 3 4 0x632353517b07)
(br 98
(k 5 16 0x2e64394a19546bd20c953ac9117ab955c571dc7f20549)
(br 68
(k 3 7 0x145305855cc7f55cbb)
(k 5 16 0x176bd2e5494eca12b48d3bc8b13b1ef354c4d6a7a8a7594a9390a2b88ea4a7c5e9eca6aae7f))))))))))))
(br 85
(k 5 21 0x5441d6a1a2a626590223d7b2929c912c5352ec98b9494ae4f75653b4ad07256cd)
(br 102
(k 3 4 0x18f33544a3)
(br 154
(k 5 19 0x151087929735898a654cca727e7755d3749d611b52b53cad277071caf722745)
(br 131
(k 1 1 0x153)
(br 147
(k 4 6 0x3bd55143bda9e9dd1549)
(br 98
(k 5 21 0x516065465694902a4a76d4ae64ceeea097665c944a5128753d613dd471731b24aa7)
(br 182
(k 3 6 0x4ecbd24ca332cbb)
(br 166
(k 4 8 0x17a60c4d754e5472ec7f)
(br 146
(k 5 19 0x2ec4fa6e98a364993aa4a8a638a35e8bd75a67512668d3bc98a9c8997651a6e53ca472d1d2b)
(br 149
(k 0 0 0x0)
(br 156
(k 3 6 0x1df6532d474fceb)
(k 5 13 0x2f428a9d5c8ea53a26c7234a32865d94fa8996e52a239686b18f246982adac2a79d6bba6e9f)))))))))))))))
(br 148
(br 149
(k 0 0 0x0)
(br 163
(k 0 0 0x0)
(br 152
(k 0 0 0x0)
(br 174
(k 0 0 0x0)
(br 143
(k 1 1 0x145)
(br 178
(k 0 0 0x0)
(br 164
(k 0 0 0x0)
(br 141
(k 1 1 0x121)
(br 119
(k 4 9 0xf74ed4553d77545534e527)
(k 5 14 0x43aeebdabe7be758f17b2758ccee049bce54d1ee810a523ca324c8754e42e5902cb))))))))))
(br 146
(br 137
(k 5 18 0x8715131543b8a76c1ab6aaadf39535594f52f57c5c6735727d77)
(br 152
(k 3 5 0x8fc0caf564bb)
(br 141
(k 3 4 0x4ccc524cbb)
(br 93
(k 0 0 0x0)
(br 158
(k 1 1 0xcd)
(br 143
(k 4 13 0x19770d33285ad1e4b158d3f23c934e4c7)
(k 5 18 0x31513595cc67234a94fc18d729dc1c771f5450b181d24cb31c516924fe769d18b4120693)))))))
(br 153
(k 5 15 0x9384dd3eb1ac87b628b95d8af075dd3d156cd2e66324d3b0ff31)
(br 131
(br 73
(k 0 0 0x0)
(br 123
(k 4 12 0x2e48120ca3285575dd1b54d354f56f)
(k 5 13 0x1372bd532ad1b18ea8ae4a1b356f26a3158b54d374af3ac6adeaab02a4d649e972a5)))
(br 98
(br 59
(k 0 0 0x0)
(br 63
(k 0 0 0x0)
(br 158
(k 3 7 0x15363c876ad3b52541)
(br 149
(k 0 0 0x0)
(br 137
(br 155
(k 2 2 0x2254f)
(br 169
(k 2 3 0x4fbdd51)
(k 5 21 0x2e6a7abcbd0c78705ea2c811ed3e518c643942c3a9e5dae45725493ac48532d7724c5dd1757)))
(k 0 0 0x0))))))
(br 183
(br 160
(k 0 0 0x0)
(br 63
(k 0 0 0x0)
(br 99
(k 0 0 0x0)
(br 158
(k 3 4 0x13ef72bc77)
(br 93
(k 4 9 0xa6a8aa7a35514acab4c4b9)
(k 5 14 0x89566aac4ada15e4c51ea9c4c812269155cbda68635ca56f732cab))))))
(br 93
(k 5 18 0x4f839d15a715d1a3590227f33135dd3131d3718c8dcf4ab1fcb9)
(br 99
(k 0 0 0x0)
(br 101
(k 0 0 0x0)
(br 85
(k 2 2 0x112f7)
(br 63
(k 0 0 0x0)
(br 123
(br 137
(br 96
(k 3 4 0x4dc931f573)
(br 196
(k 3 7 0x15349c632153b2049f)
(k 5 21 0x62d16b9235436648123c954fd575b4a10894fae69faaf450f6a311a934f5774d49eae7532a685)))
(k 0 0 0x0))
(k 3 4 0x55d4d5d549))))))))))))))),
(br 93
(br 123
(br 144
(k 3 4 0x284ab4fd2b)
(br 72
(k 3 7 0x50cac834fd554c513)
(br 142
(k 2 2 0x12b17b61)
(br 185
(k 2 2 0x1dd2f)
(br 170
(k 0 0 0x0)
(k 5 17 0x14f28a191a1ad745b2b564a702cf965bdcad8f2573d075b2cc45ed072f145a1e34a2a4cb2a5313))))))
(br 91
(br 94
(k 4 9 0x9f2a4a71a51d43d3d2ac95)
(k 5 9 0x254b4e0c4da0420537212534514f1f1a494e54218ae27aa62f8de09526ab))
(br 83
(k 5 14 0x11d18c1cd7a419233d60c1bd2d592872f09f97a8431a6c9e92c59e872112b4f6c65cb2697a431f)
(br 85
(k 4 8 0xa897d634744acf52f20577)
(br 77
(k 5 18 0x145b98c9cbd3f686263b8c64799d4b20d63475834c52b54d11)
(br 92
(k 0 0 0x0)
(br 79
(k 4 12 0x51ca1365110bd5324c5714d2b53c77)
(br 71
(k 3 4 0x2752915ca1)
(br 63
(k 2 2 0x51d29)
(br 59
(k 5 10 0x9d25e9e93ca28e7211065d1e454a5449af44998c3987194aca2ea8aa5)
(k 5 20 0x4845d4f4951e48367d135c58358c899bc19e8e9d54c20e8e4712cb8ddc4e942270b6a90ce37)))))))))))
(br 85
(br 123
(br 142
(k 5 15 0x1554f42168aaca824fa9e3594e594d2a3cad212e6a9a423faf69328f7f2c329)
(br 163
(k 0 0 0x0)
(br 159
(k 2 2 0x5fd53)
(br 65
(k 2 2 0x15304763)
(k 5 20 0xb1d5d531fd874f52f39afe5094a319332b276932775b2a6bfa5f312574f23c4aea729)))))
(br 144
(br 91
(k 3 3 0x4a55529e93)
(br 107
(k 3 5 0x24d732aad928511)
(br 35
(k 2 2 0xaf43)
(br 193
(k 2 3 0x4197c43)
(k 5 17 0xfe29e567310c8b67c5347d3b18cc88932854f432ae83107b3116d3e8c4994f7b13d2fd3c9f)))))
(br 151
(k 5 13 0x933269f887432554755c915cc4a93e4e89e3596ea3b4641a7e371fc4a952a5)
(br 146
(k 4 7 0x30561544a524c2eaca498fe6330b11)
(br 148
(k 1 1 0xa7)
(br 136
(k 5 10 0x1b46b13d22c6b95ab68f93a9fa545ba7ab48ff31)
(br 152
(k 4 14 0x143a2b16be8ae9fac32b2dd5513d7f64d53)
(br 176
(k 2 2 0x47563)
(br 191
(k 2 2 0xa125751)
(br 172
(k 4 9 0x9da56af451d47f3048fd0575)
(br 159
(k 1 1 0x11f)
(br 163
(k 3 3 0x4f5432a6256872b)
(k 5 20 0x9517a143b789b3a8fa8e94e308db752a581275ae5b9432b5dd5b2574f1065b94f1f)))))))))))))
(br 91
(br 94
(k 4 7 0x7735c9290a811e4491a4b9)
(br 148
(br 143
(k 3 6 0x1ec9329d414f483)
(br 92
(k 2 2 0x5325743)
(k 5 13 0x20c4dd3d315058f27b5324b132a4a2a0440a8a9294e62cec8996f88b5c3e90b4318b81)))
(br 92
(k 3 6 0x1134ac9b4c52f0a27b)
(br 162
(k 4 8 0x3042853a4dcecb2a0c6095c3be5d6b)
(k 5 14 0x15a9ea233b24b2f127435043f27a990954e971aa932baa4b3113b2b05b92a0c41c849290b1d)))))
(br 83
(br 73
(k 5 17 0x104670ca911ac3f2549b1ec992f47915a7baa454a0439a8f7b0f35323ccd)
(br 94
(k 5 15 0xb1aa49923c632b51d5cd5307b54cf4f7254a52e479)
(br 161
(k 4 12 0x2c250a522daaea3a7ecca2d2b2b457)
(br 84
(k 3 5 0x92c7ca14a49f)
(br 80
(k 4 9 0x2428302ca52542f0e6c51dc99)
(br 92
(k 2 2 0x47d11)
(br 61
(k 3 5 0x888d27320d1f)
(br 43
(k 3 6 0x12c8b1ccd764d73)
(k 5 12 0x6931a424ab04948c71f1dc88a7c2551627d3ac52a79318245dcc20e8a94a763f)))))))))
(br 92
(k 3 6 0xa1222d72f51f55d47)
(br 71
(br 143
(k 0 0 0x0)
(br 159
(k 0 0 0x0)
(br 187
(k 0 0 0x0)
(br 171
(k 1 1 0x121)
(br 135
(k 1 1 0x9b)
(br 59
(k 1 1 0x9b)
(k 5 14 0xd95ea2226e8e56b5ca519c47142b0bdd7313f211eea9a26aaa4a9eabeb1afe3e9373b29797)))))))
(br 94
(k 4 9 0x3dc42931a2892d728454b0449a44a299d47)
(br 98
(k 3 4 0x24495276889949d)
(br 82
(k 3 3 0x3649d1273b)
(br 78
(k 4 6 0x39ab425536b2893548aed7)
(br 50
(k 5 11 0x9f28ad94a5433dd3b47c8310613f452542d47c994ed26a911c57)
(br 65
(k 2 2 0xd9182d7)
(k 5 15 0x59c39a26d71366b2a5570cc755cd470e75310c1447308554a224ad053e930274da8e631527b))))))))))))),
(br 91
(br 92
(br 143
(k 3 3 0x1aca725ea3)
(k 5 11 0x26ca11ec95a154f2e2a7a56a28fe93a468b1163c8fa42af451942ab1291aecaaa8f283))
(br 102
(k 5 13 0x184559329324a850fa9d5ac4d282691024e9d491a4b7113a3a8ae7710651c7d21)
(br 81
(k 3 3 0x12b4743167729)
(br 52
(k 4 7 0xbd0bd092a15db024daac71)
(br 85
(k 5 17 0x20e424eaae1b87e3f9367d2149913d554f43ea544313693)
(br 65
(k 4 12 0xfe97a3f292a46b1dd414f49528557)
(k 5 12 0x1dca9a6ca1253234f43ea74992524324a3fa423897642a86274f2205364aa7a93)))))))
(br 83
(br 176
(br 73
(k 5 13 0x19556cea4553234792048f08151af4409063caca47aa4a50e6cd)
(br 101
(k 4 7 0x4f4a3484909438ea4e9155c94cbca5)
(br 171
(k 4 10 0x16327b654fd214eca0e4c25d0d7354cab)
(br 102
(k 3 3 0x730daa123b65)
(br 60
(k 4 8 0x2f51d184835949b1fc91)
(br 25
(k 5 11 0x12f0bd90cfc398a3b28feaaca439c951d43d4711c41ac727)
(br 146
(k 3 5 0x13d2853b28c83)
(br 80
(k 4 10 0x1aca32658123ca552c9f27aacc850f)
(k 5 9 0xea35af490855132735ea8c55a8f730d62f54687aca7749c31a7a48b2695ae6a98e64f)))))))))
(br 146
(br 148
(k 3 5 0x144bc9722ca053d)
(br 184
(k 4 7 0x26ca1ae591274774ec8f)
(k 5 18 0x22ca120d3d47ccb27c932a49d5548f1020b0c265142412f24e9dc9b156316f295a765c94291)))
(br 186
(br 92
(k 3 3 0x1e4545473b)
(k 5 16 0x12123a4ecbd95abab2a96b891fa951dc10e69595665a97911231507f2ee8a1acbc48de527))
(br 73
(k 2 2 0x14659)
(br 77
(k 3 6 0x50d57274812ac83)
(br 59
(k 3 4 0xa951d1529)
(br 81
(k 4 7 0x2e44bd7299173291024ad7248974a92facd)
(br 161
(k 5 10 0x172bd32d7928465a645ce7465c5441a772f132458ff29)
(br 49
(k 2 3 0x12b50521)
(k 5 17 0xae87b4855d9789a949069f941a9996730cb5b19613554a2a4297ae2ce9565ed5c4ac978325223))))))))))
(br 147
(br 93
(k 5 11 0x4a52b504559fc3f88390e0d3f27f2351d6327495)
(br 77
(k 4 9 0x2aca7c845b43c7755d13314b9)
(br 137
(k 1 1 0x129)
(br 58
(k 4 11 0x2549fcbc9d584b952ccd1e5211dcc5)
(k 5 11 0x32c4fd8c4aa3c3fa7ab1a8e9da7e6692aab0a15592a65a94bd)))))
(br 59
(br 98
(k 5 10 0x1c49d8933992191a3e196e628eae24cfa2ed37451769d)
(br 171
(k 5 18 0x13b49a4a28a2a8ea42ac8ae3eb2c5e8f68f22ca111e9b17aa51fc75)
(br 82
(k 4 7 0xbb17a95922309cc8f1529d)
(br 77
(k 3 4 0x9d4a44fced73)
(br 179
(k 5 10 0xa911354942932547507d2753e275264185d34aec90a2c3992a549454893aa32e775)
(k 5 12 0x50a3cc98daa5a2690a4c7b4a47d3348ea429e9064e92a47ab294a8c5867a8b))))))
(br 101
(k 4 8 0x1769f24c2f14c8f28cab)
(br 51
(k 5 15 0x9b1a52125481284732f45ccbd1424192a93b38ae26cca42b025153abb24a8f2ac3369f230cb1f)
(br 84
(k 0 0 0x0)
(br 179
(k 2 2 0x14543)
(br 77
(k 2 2 0x4952b)
(br 185
(k 0 0 0x0)
(br 93
(k 4 9 0xa32552f5554b29ea117b3d4951f)
(br 98
(k 4 8 0x51c2f94fa3aaa94a3e9da56b9)
(br 79
(k 2 2 0x11cbd)
(br 85
(br 57
(k 0 0 0x0)
(br 157
(k 1 1 0x5f)
(br 35
(k 4 9 0x11e28cbf472746f0fc6925483)
(br 217
(k 1 1 0x37)
(k 5 18 0x934bd614f52b4a5211ecb09d4694945d27a6b1428f214a98dc5ed0a2f9fc1ac8f489163090abd)))))
(k 5 13 0xb923e4956147cea3585cd86262853a2e54a57564931cd29)))))))))))))))
  ⟩

set_option maxHeartbeats 0 in
private theorem cert1 :
  ClosedState 0 238 (0x1002080c010000000000000000000000000, 0x24d20b0480080000000000000000000000) ∧
  ClosedState 0 238 (0x302000c018000000000000000000000000, 0x44d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x204002000c010080000000000000000000000, 0x174d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x2000c010480000000000000000000000, 0x800020120124d20b0480000000000000000000000000) :=
  ⟨
(br 85
(br 129
(br 142
(k 5 20 0xa8a4244a36b7b0ab395e98a4a38ac58d5d555294c75944ac2485)
(br 152
(k 5 17 0x42453e8ecfaf2178d6b0a6e63887538764dca253d06d915d145b23e9229c90ed88772b344e9)
(br 87
(k 1 1 0x14f)
(br 92
(k 3 4 0x29f5121509)
(br 88
(k 4 9 0x29ab092f9a9b2eb46ca74ad25)
(br 116
(k 0 0 0x0)
(br 108
(br 65
(k 2 2 0x51ceb)
(br 178
(k 2 3 0x849132f)
(br 117
(k 3 5 0x92a25235bd21)
(k 5 21 0x29ede44a1a4fa55395e5355ac8754d234fc9d2132f59c978a7b7a942965e9126e3f98f4f21347))))
(k 1 1 0x12f))))))))
(br 132
(br 144
(br 79
(k 0 0 0x0)
(br 157
(k 5 21 0x39d055b5852566d1d60d3f53d5155c8f1f4b92852f2152947d37)
(k 5 16 0x4fc8daf642942a6ab69faae9bd056b26e5d91e934a51f2532f27b1d)))
(br 151
(br 107
(k 2 2 0x36485)
(br 73
(k 3 3 0x29c5f0fe87)
(k 5 16 0x2ec2ed6921f06830dc7355d851473fc7c43e4da34dcd928f732e66ca828f8739e876a3b06a7)))
(br 158
(br 117
(k 3 5 0x31c41d1d1b26cd7)
(br 67
(k 4 9 0x93475251fc9d51c8dd3ca9c7d2b)
(br 39
(k 5 13 0x23a49a56948f75f1266f15f53944d708f24d311448b55d1f4a95d472743b)
(br 163
(k 2 2 0x25563)
(br 73
(k 2 3 0x8f29cd7)
(br 74
(br 183
(k 5 13 0x31d4f531b2afdcca9e0c35cfc835356b47d4f14f3b28337)
(k 5 14 0x2be8e8de2f9164aee641a7eb5a763663eda894d1))
(k 4 11 0xd710631a3cc7104711fc9b3443697aa72c69d)))))))
(k 5 13 0xb1cdd3b1b2a8a6e2ecd94dc6d216aab2a72b1cac9356ca3a8331))))
(br 144
(br 143
(k 1 1 0x13b)
(br 93
(k 4 9 0x1514a55b1cd3f2e5373ad73)
(br 142
(k 4 9 0x4ed235447f4d495d5caaa6ab120c85)
(br 83
(k 5 13 0x4ec934fd2f1fcc11f56b4a51b20cb927a94aa24f9625b5af23)
(br 65
(k 3 4 0x3ad2f14fc1b5d57)
(br 99
(k 2 3 0x4edb323)
(br 171
(k 3 6 0xd99da4d2b5acb9)
(br 57
(k 4 10 0x12a45b5c6b4ec9f304911fcb9)
(k 5 16 0x48c30aaa92723a7cdc57ab65093ea69b235b2a52a529f843a14b12452625516b7b5c5895f67)))))))))
(br 141
(br 142
(k 3 4 0x1372a2a755485)
(br 92
(k 3 6 0x4d51f4c46d4a4bb)
(br 151
(k 5 14 0xeb1b2d729cbb4a5851f4a5129439af5d47c4ed44c160d73)
(br 96
(k 2 2 0xab31)
(br 117
(k 5 13 0x15343e054953cb9b1e19b26b595ed758c29d6d831534a9636f2ce63d7d1f)
(br 116
(k 2 2 0x544a7)
(br 179
(k 3 4 0xa7a9abe69)
(k 5 12 0x27b3114e4f4512a76f6bb3624d62d927b5d13d9892a9d2df8327a58a6e53d44a89b35f))))))))
(br 156
(br 108
(br 182
(k 3 3 0x277310772b)
(br 74
(k 5 20 0x13b95a7acbb0e43906a3ae77528f234dd916c51f303854d5671232f30293)
(k 5 17 0x35d3b3ac8348c5d6155d264752254d595914c497c353d)))
(br 88
(br 73
(k 2 2 0x5543f)
(br 33
(k 2 3 0x9d18d23)
(br 96
(k 2 2 0x55c75)
(br 178
(k 0 0 0x0)
(br 25
(k 1 1 0x53)
(br 41
(k 5 14 0x4aa44d721c6d13a3695491a2c7527a69645290fc6babd57)
(k 4 8 0x554488694a937aa9ae32a526323b35)))))))
(br 151
(k 4 11 0x11d545234c48ecf51f35ceb1d6c14ed29)
(br 200
(k 2 2 0x950eb3d)
(br 93
(k 4 10 0x23b3d1f4b929d7324d294d52b)
(k 5 15 0x155989ae43a8e9b9d6a78af4763f3d1553513b4dcd72e541556c6a9d9c8fa7a9327b29))))))
(br 108
(br 151
(k 2 3 0x9da4d31)
(br 158
(k 5 16 0x29ed758c6b21ca52bc8f29c9b0cd35494c2cad1f11731)
(k 5 17 0x47d2b4d50d595374a5312bc5753d9327675c8c5391f531625d2eab3a628fa1c4c52a83)))
(br 107
(k 1 1 0xeb)
(br 73
(k 4 8 0x914394e9b92b512146d)
(br 180
(k 3 5 0x11f18ceb59d63)
(br 88
(k 3 6 0x28f2354d3721d57)
(k 5 13 0x438c0c8d3aabab6a7bad3b27b732e4bb09260cc4214d23795e60a6ea7ab763)))))))))))
(br 79
(br 132
(br 137
(k 4 6 0x4a5312729d18b3d26294aed2f)
(br 144
(k 4 6 0x2ec5143d3b29c4757303)
(br 73
(br 135
(k 4 11 0x5dc756756d6157551275294949b)
(k 5 16 0x12a9d1514f65e54e3a57cdca714e8f0bb97aa6caa6eb6a9a36acaaa98ab79423fa7329))
(br 93
(k 5 14 0x29d7a3193aa7929a3d4cb95348f0eb2bea74b19c4a8e68e8914ac7f51d6b275295be7b3726e6b)
(br 65
(k 3 4 0x39cbcb1d1c8f)
(br 77
(k 2 3 0x4aa52a7)
(br 177
(k 4 10 0x13d3156b14c792551d2f462ae553)
(br 69
(k 1 1 0x177)
(br 61
(br 201
(k 4 10 0xe73d1af2f4a50f59c6b52cadcddab)
(k 5 11 0x14f292e4b3a8e33ad647a76bbd2c9ecdc9e895a9e762f61e9b8ce73182ad9729ba3a4f58b2f))
(k 3 5 0x25ed76c90f53))))))))))
(br 129
(br 108
(k 4 10 0x1472a6eb2246735c5ecdca74849b2630d)
(br 66
(k 1 1 0x121)
(br 96
(k 2 2 0x13b47)
(br 94
(k 1 1 0x6b)
(br 82
(k 1 1 0x9d)
(br 60
(k 3 6 0x9c9534dc5d476a2b1)
(br 134
(k 2 2 0x272c5)
(br 87
(k 4 9 0x23a4846daab148744d4d26565)
(br 92
(k 5 13 0x11d488da898a2c556d5d18aa3aea4e937adcd46b9cc8918b6528e9b)
(k 4 9 0x1541edd643a6e9ca629d28467))))))))))
(br 135
(br 152
(k 5 15 0x24c8f215252949bd1ca115c531ccbd2ecb94e529)
(br 144
(k 2 2 0x4ed73)
(br 146
(k 2 3 0xa5bacc1)
(br 96
(k 1 1 0x63)
(k 5 14 0x13a9ba569dd4d9358c4e8e6912b6b9594a517653a8e4dace9cd745ea1418c7314cc559ea6d9)))))
(br 163
(k 4 7 0x58a5e50a764be6b392a72b)
(br 169
(k 5 11 0x29e7593798942b3a521b2a79d8558e8eb47647391d635d2713)
(br 165
(k 5 18 0x1deb75f15d974349d1fcbb3653161ca74ad374bd3922763)
(br 117
(k 4 10 0xb1122b914f1dd3991a5e898cf292ec9d)
(br 177
(k 3 4 0xa8cdd6718b23)
(br 65
(k 4 14 0x29ec9b4642916b5af6b7ace97b5d1d2f48f)
(br 93
(k 1 1 0x177)
(br 77
(k 3 4 0x1734a52b27313)
(br 108
(k 4 12 0xd70d794a7286a4b232748f245a35cd31)
(br 174
(k 5 13 0x5cc6b921a8a4a4aa8264e7697a1abd93ab7c8d31)
(br 78
(k 1 1 0x113)
(br 180
(k 4 9 0x8e90a5797a9311e9cc4ca75952b)
(br 73
(k 5 12 0x9ba44252b1328d7226532b8ce1cceeb9c8494a14a72f48f)
(br 189
(k 2 2 0x22723)
(br 63
(k 4 7 0x1ec62a534f1cc8530531)
(br 96
(k 2 2 0x4a4a7)
(br 66
(k 2 2 0x31457)
(br 69
(k 5 14 0xaa94f628cea4b0ea0a9a89c8d7329cd724698ce45ca264d65247921a89232e5633b)
(k 3 7 0x358cec506d734a4a7))))))))))))))))))))))
(br 145
(br 96
(k 5 17 0x4f44dcaac855e51e723fa06639ecbd4953f14e8307757bac53a752f44ca1)
(br 49
(br 117
(k 1 1 0x9d)
(br 108
(k 5 15 0x1212c498c6c7527ebd2143da550d1167318e9914e9d17a93236c54dd13)
(br 94
(k 0 0 0x0)
(br 207
(k 1 1 0x129)
(br 73
(k 1 1 0xc5)
(br 82
(k 4 15 0x4f4f72140d652551b1fd3120d4f2151335d1f)
(k 5 16 0xc72aa90a6231e768b5952553c63b5c9918e90a0c63a3c9521448a7513)))))))
(br 117
(br 74
(k 0 0 0x0)
(br 163
(k 0 0 0x0)
(br 92
(k 2 2 0x252c7)
(br 94
(k 1 1 0x73)
(br 143
(k 3 6 0x2ee42aab295bc7b)
(br 63
(k 0 0 0x0)
(br 203
(k 0 0 0x0)
(br 151
(k 0 0 0x0)
(br 183
(k 1 1 0xb1)
(k 5 15 0x578b115e49ca75624fa6870dc4706b4395c6754d3953c5753f4e565264a194a4a3990ad738677))))))))))
(br 99
(k 5 25 0x242b78e62946636aa681a62a71b3474dd4f2149121c8358d1b274e94fc3da36bd44c74c7ca1)
(br 83
(br 78
(k 2 2 0x2bcb9)
(br 107
(k 4 12 0x13d253211cd392550d2e50346d2f58c91)
(k 5 12 0x1392729dc843d9fca8d4cd92e329434c696331276bd15b90aa2b921b63)))
(br 129
(k 3 3 0x2a25466f21)
(br 159
(k 5 15 0x48513574851ae914e49d04f9bd3c90aaaa8a4aae90a435224ea73ab2e490ced1f1dd63)
(br 137
(k 2 3 0x13953d3b)
(br 143
(k 0 0 0x0)
(br 59
(k 4 10 0x554851e483244c53649d58c73)
(br 88
(k 5 11 0xa69126e8b4a4a1272930faa6aaa8e9aea55949ea7490b6525)
(br 78
(k 1 1 0x11b)
(br 72
(k 3 7 0x873646d43525574bd)
(br 195
(k 4 14 0x9ba7247c85255d5832930d2e51d54d634c56f)
(k 5 15 0x69c49526d715c8720d931123e972afa92c6a7262c6d7b4c51d58c9cd44a6a7a85)))))))))))))))
(br 99
(br 93
(k 0 0 0x0)
(br 65
(k 0 0 0x0)
(br 157
(br 55
(k 0 0 0x0)
(br 137
(k 0 0 0x0)
(br 143
(k 0 0 0x0)
(br 80
(k 0 0 0x0)
(br 177
(k 0 0 0x0)
(k 5 17 0x54c94a433d4c51d2e4e69ca9c17a74eb253834fdab1ad47053c8495297313a4f65c8968e9d703))))))
(k 0 0 0x0))))
(br 87
(br 177
(k 0 0 0x0)
(br 143
(k 4 11 0x12144ced1b4e45355d4b10e49c4ca99dd2b)
(br 93
(k 2 2 0x4dd3d)
(br 73
(br 144
(k 4 13 0x85574c529c734754d495914fd574e410f068f)
(br 116
(k 1 1 0x9d)
(br 129
(k 1 1 0xc5)
(br 155
(k 3 6 0x54d29475391b4b1)
(br 193
(k 2 3 0x1093ad3b)
(br 51
(k 1 1 0x9d)
(br 169
(br 171
(k 4 9 0x84c4d672149113c9d4d457)
(k 5 14 0xb390aa8a3a2dc6d3f2ce4e53f9da3aa727b7b236588be2ba4a913ad870e7130afcfd3989aeed7))
(k 2 2 0x1af13))))))))
(k 5 15 0xb9044b157298a4a4793a9e845c4db24dce644e5226d03539ec81bac298629aeb64b)))))
(br 137
(k 5 22 0xa993f1624e922933ba1a476721b972a5a36bb11c67484c118c8b5ad6721d3b)
(br 177
(k 4 12 0x2564dae55314c8f20c674351b3acbd)
(br 93
(br 83
(k 0 0 0x0)
(br 35
(k 0 0 0x0)
(br 27
(k 1 1 0x153)
(br 51
(k 4 10 0x212a3a629ca7e8fb66d1a4d73)
(br 73
(br 141
(k 1 1 0x51)
(br 143
(k 1 1 0x5f)
(br 185
(k 2 2 0x11d28f09)
(br 144
(k 1 1 0x109)
(br 193
(k 4 14 0x9baaa92acb09214e91229d23c89434b155c9b)
(k 5 11 0x212979d75320c58ce48f344a105fa9cfc4e95155d0f26f1d3aea677))))))
(k 4 13 0x2af5341e2d1b09d9f2c4b94dd7326ceb))))))
(br 55
(k 2 2 0x1fc93)
(br 92
(k 5 15 0x1b5479da36b2aa6a72b72f087a3a7458a3c1ccf72947ceb21453)
(br 83
(br 96
(k 5 20 0x97a625091281a52734954b1b29d1acb123d2143d47242832430d47d1b)
(br 78
(k 3 5 0x2543ea1c4f3a491)
(br 69
(k 2 2 0x4ec73)
(br 63
(k 2 2 0x10f2f)
(br 77
(k 0 0 0x0)
(br 163
(k 3 6 0xb6935cd4b1ed03)
(br 73
(k 5 11 0x19d0918c894c45ea36794a48f43d1f08f39a0690a723ba3e62a3b3b)
(k 5 27 0x13d399ec5147d4b5e8c6aaa6a468ae44a624c6063e92353434f290a729fa3647b64c5))))))))
(k 4 9 0xc11fc912148b46d0d20c73)))))))))))),
(br 81
(br 128
(k 5 17 0x1270eaa127d13485315c4ab18cb2a7ed96046c8a6ada8a98956a1d546cd1d0f2ba55c7c95c7529)
(br 40
(br 108
(k 3 6 0x23c9b274994acab)
(br 78
(k 3 6 0x2849548c8b1e51f)
(br 104
(k 3 3 0x1366b0d6b9)
(br 93
(k 4 10 0x4ac98a8ebd44513143435851f60c65)
(br 83
(k 5 17 0x4da22952a4b92448f204634944d56d430e6a291e4aaf42aa849399b1f0c627)
(br 76
(k 0 0 0x0)
(br 71
(k 3 3 0x2a49b0eebd)
(br 59
(k 4 12 0x6f26d594a52722c50adc6317d231cca5)
(br 94
(k 4 8 0x183284174fca52439d19495)
(k 5 16 0x2c29dae2308f22d93eb90ea8b2229125448aa45cc7c8f994a512b1d52aab))))))))))
(br 84
(k 5 21 0x9d9dca0a34792044d0ee6147c2d4a466a648f23e912ac26cd692a52a15ed232ecbd27ca5)
(br 172
(br 82
(k 2 2 0x47cab)
(br 91
(k 4 9 0x2eb3b1c46d15c990b67547cab)
(br 77
(k 3 5 0x1dc46aeca7254a1)
(br 104
(k 2 2 0x254e5)
(br 93
(k 3 7 0x772454747c6327c8f)
(br 72
(k 4 13 0x365250dca714d1d5d56118c990ae7723c4d)
(br 144
(k 4 9 0x6cc8c9f104774a4754751f)
(k 5 14 0x204399ac669d4230dc411ec24a34792645097c8f0e6a7063538de77))))))))
(br 59
(k 0 0 0x0)
(br 143
(k 2 2 0xa522657)
(br 147
(k 0 0 0x0)
(br 161
(br 108
(k 5 9 0x121a2d7caaddd672cf474a4b3a429b2c62ba264793f3f)
(br 78
(k 2 2 0x2449b)
(br 83
(k 4 8 0x4ec99132409cc8d334914ac9b)
(br 145
(k 2 3 0x3a97c47)
(br 157
(k 4 10 0x899aca2a7d1550531494688eb5f134b393729)
(br 77
(k 0 0 0x0)
(br 79
(k 2 2 0xb921e73)
(br 35
(k 3 3 0x44c8f09295)
(br 93
(k 2 3 0x2991ea1)
(br 192
(k 2 3 0xad5548f)
(k 5 13 0xe76506257ce694af42f9845e935b315615d7a230d61b102206525d0dc92c4c3a8abc4d7a5b)))))))))))
(k 5 19 0x17127635ac292895d7d4ea8a531156d452745bd044acfc9fc8c88b444aa849ea3c88c4ca8a8b0f)))))))))
(br 137
(br 71
(br 197
(k 0 0 0x0)
(br 93
(k 0 0 0x0)
(br 84
(k 0 0 0x0)
(br 79
(k 0 0 0x0)
(br 53
(k 1 1 0x6d)
(br 74
(k 0 0 0x0)
(br 39
(k 0 0 0x0)
(br 46
(k 4 15 0x8fa4a93a42728fa4da2d770bc5324439134b9)
(k 5 12 0x14a4e972808b64d9428b2ae90a8a93aca92b643913461)))))))))
(br 43
(br 79
(k 1 1 0x99)
(br 69
(br 186
(k 5 19 0x68a4e489765ca2228af6b2a4aa2adfb51f4674c463394ef)
(k 5 13 0x9ed5c4963f4563d7f5dd2128b6f49c1dcb94ccfc90a7f4317a90a84a0a2b29))
(k 0 0 0x0)))
(br 79
(k 3 7 0xc5cfd434a5254046d)
(br 197
(k 0 0 0x0)
(br 93
(k 4 6 0x5d450c7d834a56f2ab27)
(br 78
(k 3 5 0xad15a4dadc3b86c63)
(br 59
(k 5 20 0x11a3e8754cb42b719d1f16d3f132d91bc6d14ca11cc63294bd244a9)
(br 108
(k 4 9 0xa5459154cab46d204912f495)
(k 5 19 0x8e5696e4cced314fd2349c4cc7c45a54a51726f07d35856a12a41d516731326d23f0116ebd)))))))))
(br 145
(br 143
(k 4 11 0x45b35634fd315acbb4a466c94a0e0c37)
(br 102
(k 5 16 0x1eca157c282afa55b24e8a5348a550a4e3ea7eab27e4c55a4b09d53ae45694e632a4b7)
(br 136
(k 4 8 0x337475852557c794c53f)
(br 159
(k 3 3 0x50ccec856b)
(br 163
(k 3 7 0x12b2f4a12b4d1584d7)
(k 5 13 0x1575ac6bd0cd127436475bb89123ca16bb66c5c84a1aeca2ca495a43311cb274944aa8679))))))
(br 57
(br 185
(br 43
(br 61
(k 0 0 0x0)
(br 102
(k 2 3 0x8d6cd0f)
(br 135
(k 2 2 0xd68b)
(br 39
(k 1 1 0xab)
(br 93
(k 1 1 0x143)
(br 63
(k 0 0 0x0)
(br 119
(k 3 4 0x1b309ecafae17)
(k 5 15 0x4f4acd05430ea93a8668b1698a2a92a8a294d11e5a75152abbd7d6b56c496af53))))))))
(br 172
(k 5 17 0x13d0deaba8a3fad626ace2ad765687b53cac9d98c93a7b252af535dc95acaabb0f4313677)
(br 144
(br 161
(k 4 10 0x57eee3f9a2c3aad55504b7e3c6f)
(k 5 13 0x9ec9d452836f13d342a7ae9b24968a23ea235cec93dad552775b06bafd5c4ae1e9ea8298aaf53))
(br 147
(k 2 3 0x1014f59b)
(br 171
(k 4 11 0x15f55cada759d775556b5c5412d745)
(br 74
(k 5 12 0xb793dd3cace545455d156b0ab95b3455d0d7759d5b)
(k 5 12 0x2224ee4a5dab6a2aa2b3af75f43c13ccd558de13cac6b)))))))
(br 177
(br 102
(k 5 19 0x13b4947d1fc14a49604a1494e51debe5389ed3acf2b3aeb3a7e8ed0c6f1567b0f70f234b9)
(br 136
(k 3 4 0x95c2aa73d)
(br 108
(k 4 13 0x2af455fd795b5432576756d614c50f4a525)
(br 59
(k 1 1 0x13d)
(br 148
(k 2 2 0x7927a6b)
(br 152
(k 1 1 0x13d)
(br 158
(k 5 13 0x4ed2b2cb854944aebe9f1fcbb27637286672d33f15b2740555)
(k 5 17 0x5da84754fd271fc615b57959d01134d15855b55525))))))))
(br 147
(k 0 0 0x0)
(br 161
(br 108
(br 171
(k 4 12 0x15e42a2a2b5f63cb2c9567134795dc8f)
(br 102
(k 4 9 0x9295acca56acaeeb0d7cef)
(k 5 16 0x1255bc2853155418ab525584bd4049d994bbaf95f2b991bbc8422c81244995856d59712b8c3d15)))
(br 45
(k 2 2 0x4fcbd)
(br 38
(k 3 3 0x26c9d99b5f)
(br 102
(k 3 4 0x14e95a4aa1)
(br 172
(k 5 16 0x2bea161d5118c751bd5715cbb1e58f5dd294951d)
(br 94
(k 5 15 0xd615a2c2b92955aa240a1e4fa7f210f3650c76717735a34b589152a549923c90a56bb)
(br 93
(k 1 1 0x5d)
(br 60
(k 2 2 0x29c8b)
(br 179
(k 2 3 0x4fcf53b)
(k 5 15 0xb2cad2922b812428eac29588613a1e13f3d5095fbb86613d34c857147525556ae3bc7e378c73b))))))))))
(br 135
(k 5 16 0x9ec456f485296c56d494b923d5b2cb45475592ed01)
(br 128
(k 1 1 0x157)
(br 93
(k 3 5 0x1dd59365672538f)
(br 159
(k 2 2 0x4f521)
(br 152
(k 3 4 0x15f1b3216b53d)
(br 148
(k 2 2 0x4f521)
(br 160
(k 2 2 0x1df2b)
(br 63
(k 3 5 0x13d5656f27cd9)
(br 171
(k 5 11 0x1e55915f929a159e4212b888c26091f856367b3b07b95c7457)
(k 4 8 0x155242a2c94c3cf51d1b2ef5657b))))))))))))))
(br 49
(br 177
(br 108
(k 5 15 0xbb19992a82b8a7e388fa4c8da468ee87a22cd19b1f)
(br 172
(k 3 3 0x1454f49d8f677)
(k 5 14 0x339de54aba4770b3d4055519b314fc6bca488a7ac1a3ab3a1e7717b2708b66aff1f)))
(br 147
(k 0 0 0x0)
(br 193
(k 5 14 0x16d3b594bd474771ed1113b88c7d15143485163f8eee1a3e8acf49f2ed7b)
(br 189
(k 4 7 0x3644967abb4fd6144575)
(br 79
(k 4 7 0x13d1172135c9eab2c3a1e4d9b27b)
(br 172
(k 4 6 0x87b0e9fa8f3b23ec8922d9)
(br 93
(k 4 7 0x9e97d8b14390a449d26c4f)
(br 161
(br 108
(k 4 10 0x2ab21294811f4912649d49529)
(k 5 17 0x4842e88b908fab3aca409213c9529f932bd26ccd13d4daca87a7e479a44d2747f))
(k 5 8 0xb721594b7982c3c94c29dedb9af3d43c9ed1c9288b2ad8f13a8e2bad71f)))))))))
(br 144
(br 159
(k 0 0 0x0)
(br 147
(k 0 0 0x0)
(br 79
(k 1 1 0x143)
(br 61
(k 2 3 0x20c7c9b)
(br 25
(k 4 7 0x284ab2eca1a6dbd4ed1f)
(br 143
(k 1 1 0x18b)
(br 33
(br 37
(k 0 0 0x0)
(br 211
(k 0 0 0x0)
(br 93
(k 1 1 0x9b)
(br 197
(k 0 0 0x0)
(br 149
(k 4 7 0x952b95f55a768b26c77)
(br 35
(k 4 13 0xad2e46bc896e37a2c55a6c811fd111dc8f)
(k 5 15 0x9d8ea6c8fa469723f8ce548ab4da1e1f57a47d0c1d5561b)))))))
(k 4 10 0x1570ae1f557431fc6b16e9b1dd1123d5b))))))))
(br 147
(k 0 0 0x0)
(br 41
(br 148
(k 2 2 0x2873d)
(br 60
(k 4 8 0x5747723ce560d2513a1b9aeb18d64da233d)
(br 142
(k 2 2 0x102bd)
(br 94
(k 2 2 0x1310d73d)
(br 53
(k 2 2 0x254a1)
(br 146
(k 2 2 0x50d3d)
(k 5 12 0x51ede4f8ee256ae87975a28cd8897f4463f2b087d4e568f91f444cd5dd561fcf43b8ba4452b5f)))))))
(k 5 18 0x953041fc7d152955153f1426f958ce5d64aab1432923c92a52b71371d0d24d9e49eaecbd27a57))))))))),
(br 117
(br 94
(br 93
(k 4 11 0x1756745b4953d25467215211e4af)
(br 99
(k 2 2 0x1128b)
(br 141
(k 2 2 0x24c89)
(k 5 15 0x1212548d2649f2852b4cc771ac7914681146c5089908a36294299956b929e1c6be4c98aaf))))
(br 99
(br 86
(k 3 4 0x21c7f28485)
(br 92
(k 2 2 0x3349d)
(k 5 15 0x852769f50461234751dc7492ab6aea66892328a29d5443f2644d1765b2a2156ea4ea362990ea1)))
(br 147
(k 4 12 0x1967a2c69e9dc84ab22d6555cad46d47)
(br 144
(br 59
(k 3 5 0xc0cdca7ca4b5a0487)
(br 183
(k 5 11 0x15a8b5649f15e949415cab255cec4692ac5276af8c6bdb464fa4c56516815447f)
(br 169
(k 2 3 0x15122c81)
(br 74
(k 5 12 0x11d312ab575594cd4f2347521d355c49eabeb593eacaa299a9f3b)
(br 80
(k 2 2 0x4a481)
(br 86
(k 3 3 0x51424e6f3b)
(k 5 11 0x24926c52acae8a4a2ebea898757a9e2165646a2467652216929eaba29e895ed2b65d51a2a7c5f)))))))
(br 160
(k 0 0 0x0)
(br 156
(k 5 19 0x22d3754d332ed9721cd71fd3d254691dc9351424a84ab46d47)
(br 80
(k 3 3 0x4dc5cba529)
(br 157
(k 5 10 0x1372569553c94d1c95d5d3369c949636f12aab93e5590b592575d)
(br 66
(k 1 1 0x8b)
(br 59
(k 4 7 0xa9d24a2903511847157529)
(k 5 16 0x27c95224a3185591d4ab2655d135290abcad175116cad23627e9e93)))))))))))
(br 107
(br 94
(k 5 19 0x50455c85971253553d3d4ac8d1b4a744c77284b91e52927caf)
(br 65
(k 4 12 0x28e926090a1955e9f2556546d5762d47)
(br 154
(k 4 9 0x4e4cd12b41102ab5244e90329156b92bd1b)
(br 141
(k 0 0 0x0)
(br 59
(k 2 2 0x15f10321)
(br 197
(k 2 3 0x9da8cab)
(br 92
(k 2 3 0x2bd469f)
(br 164
(k 5 12 0x4dc4aaad4f13f3d284c4b56aeb7e28d4eaf895aba8ea1ab32b14329)
(br 178
(k 1 1 0xa3)
(br 204
(k 3 6 0x242a1ab293abd5d)
(k 5 14 0x28e9f02b66e574f8cad190e319564acc9d7d4f56d274e5339d93b5fd02bd8cbcaeaf21)))))))))))
(br 102
(br 87
(k 5 13 0x24cad30471264790b14d76a46cad4115b534cd1b2ac9d)
(br 38
(k 3 4 0xc72aea31f)
(br 143
(br 96
(k 2 2 0x11749)
(br 88
(k 2 2 0x2732b)
(k 5 12 0x13d0a32dd3c63ab48929c9d1a463aac544ad74a8ebf94e4ecaca09ca92912a4a4ca08a339)))
(br 99
(k 2 3 0x9ca74ad)
(br 73
(k 5 13 0x20438953a7b94b12b472ce4a7224bd8a74dd5f2ad16a99139e953a7b322ad82b79cb21)
(k 5 14 0x1573b53c7f396424ad3a409a42254eb126490ab495a8c83))))))
(br 92
(br 86
(br 78
(k 0 0 0x0)
(br 88
(k 1 1 0x121)
(br 116
(k 1 1 0x12b)
(br 104
(k 2 2 0xf2f7)
(br 64
(k 4 8 0x24253af4751fd1f31c9f)
(br 123
(k 5 16 0xae538d23a97a08329a18f321575652de9dcac6151c7f47c71)
(br 63
(k 0 0 0x0)
(br 66
(k 1 1 0x8d)
(br 85
(k 0 0 0x0)
(k 5 19 0x5124229d5116d4755c875e8ca4ec65a0a262b8e2309328b31c579321d8c63698e439d4692831f))))))))))
(br 104
(br 85
(k 4 8 0x195215057b54cbd1a481)
(br 52
(k 0 0 0x0)
(br 58
(k 1 1 0x8b)
(br 79
(k 4 10 0x1390714ad351ed46908cec3a8aaf)
(br 61
(k 1 1 0x3b)
(br 94
(k 3 4 0x19d519ac89)
(k 5 13 0x8b28a2872753c38ac516216568ea6a216422153b1353526443c847660d8ea314713)))))))
(br 149
(br 88
(k 3 4 0x45c843da74a3)
(br 142
(k 4 12 0x7ba15632bc7929cc727c9dba58926471)
(br 196
(k 4 11 0xf2e95d52512539274e52a2852bd6d)
(br 154
(k 4 7 0x2a3394dd4f4a48136ae9)
(br 157
(k 4 9 0x5b68aaba736531c692df2113a8d)
(k 5 10 0x1474f26e47e9e53e8e3a6eaaba4a9cd94188a2d24e9c0aa21468590a724e4818f91f55d5f59))))))
(br 85
(k 5 17 0x214e54dc5f14d2547c6b2428129cbd4e4e94d442a645ee5ca1)
(br 144
(k 5 17 0x891d33b21c752f435205575744921413f3b1d70aa790abd90e40b2e22d7a3f942639d2a330aa7)
(br 41
(k 5 11 0xa322c50a7c22e76651ca50abd391e43da357b27489)
(br 32
(k 5 10 0x4d471142c70ca8164453dcab126b392f4791329ca9289)
(br 50
(k 5 13 0xa31ca57aae8faa663d45133dc4fac4c2e5c51a24a7)
(k 5 11 0x132c723f1354c4c946891caaf1d244a7c6b29ca126ab1)))))))))
(br 87
(br 86
(br 94
(k 0 0 0x0)
(br 141
(k 0 0 0x0)
(k 5 15 0x157514075128f2f745a4a9ea829b88e89526652744fccc22d3e448ea4c9064eab227a56509b477)))
(br 78
(k 2 2 0x214e5)
(br 94
(k 3 4 0x1262fa24a3)
(br 141
(k 2 2 0x2c553)
(br 162
(br 80
(k 5 15 0x4844f954614e5594f469305251c45d4d48d21c83)
(br 154
(k 1 1 0x55)
(br 70
(k 2 3 0x8b31489)
(br 59
(k 4 10 0x1292b8daa08e29c8c268a8c99)
(br 66
(k 4 9 0x328d68b19c870d6c524c991125f)
(k 5 19 0xc24849f36a245b19d251a4c11ec5f20cab1c53321c68d4d5d15134430c852526512ae9832b))))))
(br 59
(k 4 11 0x892a9449f20c87234995b493d651d)
(br 98
(k 4 11 0xbc65242851a5592c55713732b94a147d53)
(br 80
(k 1 1 0x12b)
(br 114
(k 2 2 0x20c8d)
(br 154
(k 1 1 0xb1)
(br 85
(k 5 19 0x1212b32b5053d256f74a5164c8be264d6892ec8724c909d447517a3313534ccc1)
(br 65
(k 2 2 0x24f21)
(k 5 18 0x2640a694abaa31ed162525535860c852949929a98ea4c94f208651d4d2486b2438be891268d)))))))))))))
(br 78
(k 4 10 0x9d9cab8b1d2b47c935253924f35)
(br 142
(br 88
(k 2 2 0x4851b)
(br 81
(k 4 12 0x292893dc7f29cc54844caf4a1a34e51e485)
(br 76
(k 4 7 0x2b445b14713448929c7f)
(br 99
(k 3 5 0x4a9a2ab1dc61)
(br 114
(k 1 1 0x153)
(br 141
(k 2 2 0xf715b3d)
(br 60
(k 0 0 0x0)
(br 48
(k 1 1 0x85)
(k 5 11 0x2ad2a64442d2503211039908590924568814aa7a95957350ad40af42ee6a712a6526578b176d1)))))))))
(br 149
(k 0 0 0x0)
(br 157
(k 4 10 0x13d44c5095ac71e45194e491a49324e812c4ab)
(br 141
(k 2 2 0x29d4f)
(br 85
(k 3 4 0x2f4e5344449434f)
(br 114
(k 0 0 0x0)
(br 104
(k 4 8 0x104a9976331847b1a494ac479)
(br 64
(k 4 10 0x4c94713126ad282c71a547574a0d24b1)
(k 5 14 0x29c22d465db1c9328a908fe5da524494653a92650925094e7b18e691e4b1))))))))))))))),
(br 187
(br 123
(br 164
(k 2 2 0x5cd3d)
(br 116
(k 0 0 0x0)
(br 137
(k 3 6 0x2247d52cc1454b9)
(k 5 23 0x14e5144495357c85263486677c6c6b58d4b0bd5955c5f47d4723f0925e5349c4f643332e4a3))))
(br 98
(br 134
(k 0 0 0x0)
(br 64
(k 2 2 0x2c299)
(br 56
(k 2 2 0x454e5)
(k 5 13 0x8d912215732125444cdd59243494945ca64e9089a64a730945429d29289972d048494646e4361))))
(br 134
(k 4 12 0x952676569527565554d4555250951579)
(br 93
(br 117
(k 3 5 0x8949d0f254a3)
(br 137
(k 1 1 0x121)
(br 81
(k 2 2 0x424d1)
(br 153
(k 2 3 0xaf2549f)
(br 135
(k 3 4 0x27cc72051b)
(br 79
(k 3 5 0x951f4895452f)
(k 5 17 0x19424e36ab58ca92129e9a3651dc9ea553555c44c9c7794c84cdca9c7c4a8c443c548da2aa7)))))))
(br 73
(br 79
(k 5 25 0x8b2bd25535593a56529d493054759cef5854b4bd093447d394a928d513ad0f)
(br 117
(k 4 15 0x9995e3ecdc77585512ac6546cc128ca9424ef)
(br 24
(k 3 5 0x823cc5444abd1b)
(br 50
(k 3 3 0x3949eacb1b)
(br 132
(k 3 5 0x14f4dcc148481)
(br 83
(k 1 1 0x89)
(k 5 11 0x15657ccc55c5464ce52be3e871438a94640cdc43a371317c43d1390a5ec5ac2a39dea9a92d7)))))))
(br 81
(k 0 0 0x0)
(br 143
(k 2 3 0x892bd13)
(br 153
(k 2 3 0x5598e89)
(br 137
(k 1 1 0x137)
(br 185
(k 1 1 0x127)
(br 135
(k 1 1 0x153)
(br 151
(k 0 0 0x0)
(br 201
(k 1 1 0x153)
(br 25
(k 2 3 0x9f2e465)
(br 48
(k 4 7 0x49c50636a714ca93a509)
(k 5 16 0x20c6b9063e90e549654c636a71159ba1260aa2639a2a4a4277aae6b14c3153c448a78da1353))))))))))))))))
(br 181
(br 123
(br 92
(k 5 15 0x21c42546a7ade854bd631e4ad19c7d2248d27d53)
(br 81
(k 1 1 0x10d)
(br 87
(k 4 12 0x771327a35a5e56c6d1f10cc558d274ac9f)
(k 5 17 0x4393e25aae8aa3e18e127b2edaf5cc9597ca9cbc43a5e86e4c18d0e432372727b13))))
(br 134
(k 3 4 0x5053130521)
(br 98
(k 5 17 0x5ca8c7729c8927c9524d13564308a34ad0a72d04848b44914689994e90652e68a4aa37211ca81)
(br 137
(k 4 13 0x42a051b5846520cb91ec9f31ca34bca9)
(br 93
(br 81
(k 4 8 0x43d094ad1f31d6f58537)
(k 5 13 0x2ad4712687224633ad1f1dc848faa9049aad0e208f23bc550f1269f16343a2aa7))
(br 83
(k 3 6 0xd721c56c3d152e4ab)
(k 5 12 0x21d4301dc55264fabceb236c722b0f39457956a9a124c92a8fb04a915ea3)))))))
(br 151
(br 104
(k 4 12 0x28c9f4f499555352251b44d471e533)
(br 137
(k 1 1 0x11f)
(br 153
(k 2 2 0x18b21)
(br 143
(k 2 2 0xb92a681)
(br 170
(k 2 3 0x1514c521)
(br 93
(br 81
(k 2 3 0x55a1a87)
(br 117
(k 1 1 0xab)
(br 135
(k 0 0 0x0)
(br 161
(k 3 5 0x4f443d45474c46d)
(k 5 17 0x15cfa484a6448ce3ba4c832045f3268713e8d0f29506b41aa490a9c419a527)))))
(br 135
(k 2 3 0xa3314c1)
(br 152
(k 0 0 0x0)
(br 116
(k 0 0 0x0)
(br 56
(k 0 0 0x0)
(br 158
(k 2 3 0xc131543)
(k 5 15 0x1215452524d3518b651b486d14e52a4895242150949c6ca89258492162956a714949906c1))))))))))))
(br 169
(br 93
(br 117
(k 2 3 0xab27ca9)
(br 87
(k 5 11 0x8d1ef1b435334dc4195677a2499a7c77126c51268f90cd1)
(k 5 13 0x27ca72ad313a5213dd330864c6670d2c64a97c3ec4ca1c542194e7793334b5e25a271b)))
(br 73
(br 87
(k 4 8 0x48490a631b4dd331ef0d35c1e642c5)
(br 107
(k 3 4 0x12124333424c5)
(k 5 18 0x59568fa418ee299ca30912870faab0a62fbac494fac1236a70993e90e790fa9f1830d14ea9)))
(br 117
(k 3 6 0x2acc12a49f4cc7b)
(br 84
(k 5 18 0x116306ca7ba622fa9d371347727d4f14cc74347bcccab2bd13)
(br 99
(k 1 1 0x115)
(br 123
(k 5 16 0x4854f585415145b51c4318c74c4cc14cc22d56319eca3a7c99a9c5f)
(br 132
(k 5 15 0x12b3150f4953747c39134612b443d4e8f902b28ee86a2a4314cd1304af)
(br 114
(k 2 3 0x3ea9cb9)
(br 85
(k 2 2 0x22495)
(k 5 21 0x13d121878d286a8e2aa2d3358d1f17d4f44c87214831331527c5390ab918aaf1452424ac5516ad))))))))))
(br 116
(k 0 0 0x0)
(br 104
(k 4 11 0x177091767d50535525312e47b22533)
(br 132
(br 123
(k 1 1 0x12b)
(br 73
(k 1 1 0x10d)
(k 5 19 0x53146ab176a7f2cc56cceb52c9e9326b90a8f92a29a2aa7a56568fa2f9067598a631467b1d6c1)))
(br 134
(k 2 2 0x18331)
(br 185
(k 1 1 0xb9)
(k 5 16 0x15150475cf441aa5590c7614c52b0958dab298d0c35e36c152c566930f236930f698ecd4526333))))))))))
  ⟩

set_option maxHeartbeats 0 in
private theorem cert2 :
  ClosedState 0 238 (0x240002000c010000000000000000000000000, 0x574d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x302000c010000000000000000000000000, 0x10044d28f0588000000000000000000000000) ∧
  ClosedState 0 238 (0x100302000c010000000000000000000000000, 0x44d28f0588000000000000000000000000) ∧
  ClosedState 0 238 (0x204002000c010002000000000000000000000, 0x174d20b0480080000000002000000000000) ∧
  ClosedState 0 238 (0x302000c110000000000000000000000000, 0x44d20b0488000000000000000000000000) :=
  ⟨
(br 129
(br 123
(br 85
(br 84
(k 5 13 0x584ab8836509a651077907d20f772bc5920e8747cd64c555504e2609261f4c35112ab1)
(br 96
(k 1 1 0x91)
(br 114
(k 5 15 0xa2bbc9de14b919dad2947f5fc952bf732a29ad05972930726339)
(br 156
(k 3 4 0x14920f3b54531)
(br 175
(k 5 17 0x277495656d2c56f5fd79594895cd471df2f295971c533)
(br 66
(br 131
(k 0 0 0x0)
(br 49
(k 3 5 0x4fa24a53351f)
(br 102
(k 1 1 0x8b)
(br 186
(k 5 17 0x9daaacfae6bdb0eb1aca45aaf2b51d5965d334c57f)
(k 5 16 0x3be56cbaf2c6dac8347d334c5ad092438e3555948b112a5242ad)))))
(br 186
(k 3 7 0x30c852f1c54755531)
(br 178
(k 2 2 0x1b465)
(br 82
(k 1 1 0x12b)
(br 54
(k 4 8 0xef12ba2a3ec6d04a2d2477cc56d)
(br 198
(k 3 5 0x1414856d2c531)
(br 74
(k 2 2 0xef0fa71)
(k 5 19 0xef06a07d9ad85595349a9fd556c6a29162477a64ad0aacd1de4568448a827134b6d0fab1)))))))))))))
(br 79
(br 36
(k 5 13 0xb12a4c52946d1e4204a92a8831f4ad1950a3693158b1b212e4c139539)
(br 92
(k 4 11 0x54692a0a8c38a2d33555315d4a5292e5)
(br 156
(k 2 3 0xa8a6273)
(br 114
(k 1 1 0x145)
(k 5 20 0x2950aaf9029794e489164857aa6afe56a8f451e45ae92aad4c90cc456e4c55521b0aa4ba952c1)))))
(br 87
(br 92
(k 2 2 0x22ca3)
(br 143
(k 1 1 0x181)
(br 149
(k 1 1 0x16f)
(br 131
(k 2 2 0x27353)
(br 185
(k 1 1 0x8b)
(br 86
(k 4 8 0x4c55f4ed79224a34e4a9)
(k 5 12 0x1bb5fc58d3ba289335ebec38994e6fe54d2497dbd6d177a9cc4144e677)))))))
(br 61
(k 5 14 0xb128c7d3148b4ed5f25644af42a54e81244549469319ad715cc1)
(br 37
(k 0 0 0x0)
(br 141
(k 4 9 0xb7ac77769d390fd735ad49)
(br 169
(k 4 6 0x244d4a1c4097439b3443ae4c1)
(br 107
(k 5 19 0xa702c64351635451c541b097a62a04a5103991477515d392be62a725e9de468dab9334c1)
(br 156
(k 4 7 0x2e487276a758cc12a493)
(br 96
(k 0 0 0x0)
(br 102
(k 1 1 0x151)
(br 114
(k 2 3 0x43ae531)
(br 69
(k 4 9 0x1452cac5951abafea75cc5751d5f)
(k 5 11 0x912e45c9554ed6f62c95314a553c85750b9a0a926291f29d213195b45))))))))))))))
(br 143
(br 114
(k 4 8 0xaf26a5458a58ae49515ecd32ca5)
(br 96
(k 2 2 0x1ecab)
(br 66
(k 4 8 0x4499a5adad3faaa5af2b5115eef122c5)
(br 102
(k 5 13 0x4d449cc4ca86b1fca741d56aa941b783faad8e1fe9aa2d4463bbca2972af)
(br 54
(k 3 3 0x2a454d14b1)
(br 99
(k 3 5 0x224ab28c51a9c61)
(br 84
(k 4 6 0xbd2a2812a22c65e5446768aac7928aaf)
(k 5 13 0xd109549483cd49cbbd5646972515022ad593f96dc1949629814d56291))))))))
(br 98
(br 114
(k 2 2 0x10729f47)
(br 153
(k 3 4 0x54d0321242b9)
(br 168
(k 5 17 0x5dc55d223cac6a72bc3cb5d4724297aaeb9254b0ac5070b9a7e5cb0d4c90c6ca6d644aadb39)
(k 5 16 0x4ee72c88eebba9eacaaf49154732738d214815bd21))))
(br 153
(br 85
(k 3 6 0xfe75d1d3531caf)
(br 146
(k 2 3 0xd75dd5f)
(br 156
(k 1 1 0x73)
(k 5 13 0x28d532aa55d5ab9931b0a5ea729eaf19ab93949897257aa2a09cab128254d26892eb4515ed1))))
(br 144
(k 4 13 0xd50253a625c8e62495a4aab2a995735)
(br 162
(k 2 2 0x12b2aacd)
(br 96
(k 3 4 0x9295627d2ab1)
(br 88
(br 156
(k 5 13 0xa38ad83aae8dab2c6aea9789198d4455bbc459b4a3a36a9)
(br 104
(k 1 1 0x87)
(br 141
(k 2 3 0xa4d4531)
(br 168
(br 60
(k 4 8 0x316b2d256f1c4ad53575)
(br 169
(k 3 5 0x1975055f3354d)
(k 5 13 0x594954d4eb55d4760c536824adbd9957c0fbd56353b4bec2b2952c5a8e7292b49)))
(k 2 2 0x3355f)))))
(k 5 11 0x1463db1c874e52f2727791a95152810feab2e4a5)))))))))
(br 131
(br 123
(br 144
(br 156
(k 1 1 0x14d)
(br 185
(k 1 1 0x157)
(br 175
(k 3 3 0x1372c3512a73d)
(k 5 10 0x5046055ec9d4c546c2c1aab5717a57cdc546ae28cc65f2574d33eabaeeb0d2527))))
(br 149
(k 5 14 0x7f3153d4ec95305352a4abd4da762d614dc586a24fb3ec5a6f81)
(br 94
(k 3 3 0x524c124f41)
(br 116
(k 4 14 0x139634a72ad3b5d44fa448121581334c158553)
(br 164
(k 5 12 0x11b504a9e4cab11b72c9c9c9cb3527ca3aab512bf3b1395499b610cd5492a60a049393eb9)
(k 4 9 0x4d472e8cc154457a3f532736130a9f5557b))))))
(br 73
(br 143
(k 0 0 0x0)
(br 157
(k 1 1 0x161)
(br 168
(br 98
(k 3 7 0xa94f4bb28caf39565)
(k 5 11 0x2c43190ebb1028da44d72bc90d34e5264aaaca9290a72a9e35946ab33f47))
(k 5 9 0x9ed85372ac6363662a8f5324257dbc9cd949bd5cc1))))
(br 144
(br 102
(k 2 2 0xa714eaf)
(br 101
(k 4 7 0x316ab584c3cdd1b55d39)
(br 98
(k 2 2 0xbd27a7b)
(br 88
(k 3 5 0x13d2bc95aaca49a463)
(k 5 18 0x151063d4732d39825ca6a9caeac0a6e1ad7a4f636b9aec55abc7b13d5d95f6f)))))
(br 149
(k 0 0 0x0)
(br 104
(k 4 10 0xa3272b147c916548fe14a3a95552a33526b27)
(br 94
(k 2 2 0x18ae5)
(br 98
(k 3 5 0x8fcd58546d53)
(br 141
(k 4 11 0x27a9390aafa6b495445b5cc5db62c6b2caf)
(br 88
(k 5 16 0x15126a478d2d388fa3a9ab79519d92a8fb1613ee59b95b391ca34ae481)
(k 5 14 0x17739135b0a3eb1cf49ce9d37102c162d472728fa7ae55bc9c9575728f53))))))))))
(br 149
(k 0 0 0x0)
(br 141
(br 123
(br 94
(br 164
(br 194
(k 2 2 0x27b45)
(k 5 12 0x18a3e91e53d14b0c84a951c9eb049795525556533945b91a33a9a4c8b7368f24a922629ca89))
(k 5 20 0x1535442a65d66ac6e058fbb96157b164f5aece977c3a8abf83f9b981afa5f2128aef27a44b9565))
(br 199
(k 5 12 0x6542bebf3151d8308f57d2499d3499394631fcd7)
(br 87
(br 178
(k 3 3 0x4e549266a9)
(br 68
(k 4 10 0xafbbd6f4bd330efafad6528be97ac662cdd55)
(br 185
(k 4 9 0x27a2fc853358d4949d2f116b7)
(br 54
(k 2 2 0x2f2c27d)
(br 84
(k 4 8 0x13d0c0d46c258954c535cad)
(k 5 14 0x1811264c9163170abc95aef0a3274bd6b2436f1df3d1854f642592c733))))))
(br 107
(k 1 1 0x85)
(br 144
(k 5 12 0x57c3be5ec6d2497d4d7f6cd7716f3d317374cd6f)
(br 164
(br 68
(k 3 5 0x559ca48bbca7)
(br 93
(k 2 2 0x2a493)
(k 5 11 0x1395146088f48b945ba54c5156489fc55ac466a7aa72a6b596c5398229d27612bed3ac735)))
(k 4 7 0x2aa586a65ccb0bbe62a3a6e7066a93)))))))
(br 98
(br 114
(k 2 2 0x32cb1)
(br 154
(k 3 3 0x139514a2a4b51)
(br 119
(k 5 8 0x29c5367aaf1a4b9cccb7af42dcd7256424ca1454a7365)
(br 156
(k 4 9 0x49cf53351cd7594af2dd25)
(br 116
(k 2 2 0x2428b)
(br 88
(k 3 4 0x2a3492a565)
(k 5 14 0x1cd5e6593d53af4a559490a55475e44de424dd2551e7aa914f9129248a2c9eaa341)))))))
(br 93
(br 158
(br 147
(k 3 5 0x2a539304d199ce5)
(k 5 19 0xb7515495954729c734cd633049cb1c5ed44af344b9b12e55bca49cb2f0b7a4cdc72a5f35))
(br 116
(k 3 3 0x524a9b9535)
(br 99
(k 2 3 0x9ba9321)
(k 5 11 0x63ca4d4d25294e54dda329268d1c546936517aa4acb851a263e4236a4a72a8aa1a6f35))))
(br 88
(br 153
(k 4 9 0x4dcef2dc77dcd6518d473958f)
(br 91
(k 4 8 0xe566a4ca92f3a74d4a6982a4a8e68d44af)
(br 114
(k 2 2 0xfe93)
(br 163
(k 3 7 0x165245255358d5d495)
(br 104
(k 0 0 0x0)
(br 183
(k 2 2 0x24293)
(br 178
(k 5 16 0x57d3754c57aac7322d4d204952926d53c794c58d3a4c1)
(k 5 15 0x1942bddecbd452735c5b53d4d24269126a52e68114a57e42cb1532517390aa260a9295))))))))
(br 114
(k 1 1 0x121)
(br 163
(k 4 10 0x2a37ba4a822f58ea73a48563cd1)
(br 101
(k 2 2 0x10e8b)
(br 63
(k 2 2 0x24aa7)
(br 83
(k 5 11 0x2bd5f1835320490af48b31d27674c0d24909852a692afa9aa1adf37)
(k 4 11 0x5bd4f54d73294913057716f214d58f))))))))))
(br 73
(br 114
(k 5 14 0x2af213a53911f1f1a28128a6727c9cb0631ad6409524f9329a89f9db16486be4e546f7)
(br 104
(k 4 5 0x4e45bc849e9b4ef23ea9)
(br 144
(br 175
(k 5 16 0x87057bbe8af763cd761ccb11381102b12635750c224a2cedef372a28f26ecd085a2aaea99d2c5)
(br 98
(k 3 7 0x1575656d5dd8b54d6f)
(br 119
(k 2 2 0x28af7)
(k 5 11 0x9aac447aae9ba7655ea22c69af7145abd3c7baa29bdbc5ed0c63c9f2dc8b7ba9e5da8aa9))))
(k 5 17 0x28c3bc7728c9f2a53b7bd044d4c5652c4c54f47baae989469da8697a9e62d448fa8b392af37))))
(br 123
(br 157
(br 171
(k 2 2 0x24385)
(br 155
(k 3 7 0x1453156d5955553531)
(br 154
(k 2 3 0x15f55539)
(k 5 16 0x2da62ec251aa2629536f21d8768cb706bb465bd1721a2b1eb6af35f594afd554130b1f))))
(br 154
(k 3 6 0xa8c84c7d7d6558d39)
(br 61
(k 5 10 0xe54e454a6ece88746c84d75945e95f57bbc3bd5f1f242b7)
(br 171
(k 5 13 0x21d2162551584548eeb0d65393953135ca35bd37)
(br 156
(k 2 2 0x4dcb7)
(br 177
(k 1 1 0x145)
(br 181
(k 2 2 0x26f21)
(br 143
(k 1 1 0x87)
(br 178
(k 0 0 0x0)
(k 5 15 0x9edd54d505770dccf6a7735e49b98abda9a9ed6561242e9282b74c4a2bbccd372ce9532a55f51))))))))))
(br 178
(k 5 12 0x2a22258eab93e9baeee518a9baa4812149cd8531)
(br 171
(k 5 18 0x1531ed52588ae2ed464c95ab794568a3f516357961468aa2a2a42e53ad8f)
(br 94
(k 5 16 0x28c9b881afb0e63aec9bdbc5d90d793451f2b4e94c5634bcef)
(br 143
(k 4 9 0x1852dcaccd541304a2d455553d53)
(k 5 17 0x62af7216ad6f28b3b6052f15eef345795055958c90857a79ca6baf6c0a5ebbadf5125e65ce4c7))))))))))),
(br 149
(br 94
(br 123
(br 81
(k 5 17 0x4f923431ed8b1957d14e512ac3522cb7204a088ba290a1aadab9294529dca9)
(br 33
(k 2 2 0x116ab)
(br 161
(k 5 18 0xa730ad9a525690a2b9ae60b3eb1a7c5d8c6238bea7a5e56952530cc4b365572dd23)
(br 158
(k 3 5 0x28a7354cb1aacb7)
(br 91
(k 3 3 0x2e52314f45)
(br 185
(k 3 4 0xab11655a46a7)
(br 69
(k 3 4 0x2769f09fb3a9cbb)
(br 43
(k 2 2 0x64c9f)
(br 47
(k 1 1 0x153)
(br 35
(k 2 2 0x176a7)
(br 85
(k 3 3 0x27c4f9cc85)
(k 5 21 0x1535849964d2f4ecad1b44d48c91364e694a7c31ac6368f2a70ca6b13e4b2a45da04b9))))))))))))
(br 81
(br 84
(k 1 1 0x91)
(br 59
(k 2 2 0x10273)
(br 82
(k 2 3 0x91d1d57)
(br 72
(k 3 6 0x2874749d8359c81)
(k 5 14 0xc63da9c5397c531072f08362d3c289cc9daac9491c5389550ce6af95c91a874727d27)))))
(br 92
(k 1 1 0x91)
(br 151
(k 5 10 0xa1956a7246832467755c54b5ca2956b73063b9572922279)
(br 176
(k 3 4 0x514572ac73)
(br 64
(k 1 1 0xd9)
(br 91
(k 2 3 0x55cf46b)
(br 53
(k 4 8 0x10a6b95f45a873d28f235bc79)
(br 148
(k 2 2 0xbb222a7)
(br 79
(k 5 12 0x12a3b9cc5351c53aad2718a831e5235bca3aced9)
(br 60
(k 2 2 0x27aa7)
(br 183
(k 2 2 0xab1565f)
(br 190
(k 2 2 0x2a4bb)
(br 59
(k 2 2 0x730e695)
(br 158
(k 5 16 0x45a9c834454162c53a8298ad6ba93256b164187360a5485073a1aed472a527)
(k 4 9 0x14eaba4e42922419cc2edb23a8a745aaca1))))))))))))))))
(br 84
(br 81
(br 91
(k 0 0 0x0)
(br 80
(k 0 0 0x0)
(br 123
(k 1 1 0x5f)
(br 85
(k 0 0 0x0)
(br 147
(k 0 0 0x0)
(k 5 18 0x378f64295a988ab455ec8d097cec6f14c7f564ee56906268b68148ca52ce48c7cb2b349da7d47))))))
(br 161
(k 4 8 0x55ca73dc9b20ca7abe9f93e48a5eab1430f)
(br 59
(k 5 20 0x11f55d0f04c2b16d935cd534a46b25491a1e508debb14e489ec2d8cc4313e5322cd72a6b7)
(br 107
(k 2 3 0xcd18d23)
(br 83
(k 5 10 0xca992ec9f17c6926d5f4ec1e4d24aaea7b90663)
(br 77
(k 0 0 0x0)
(br 143
(k 4 10 0x25eab244a5314431953b18d29)
(k 5 11 0x8508645a76f717c3fadc55c8c4d16c94a84938f7255424ea1ebb))))))))
(br 69
(br 123
(br 145
(k 0 0 0x0)
(br 91
(k 2 3 0xa321469)
(br 93
(k 3 3 0x58448a8aa1)
(br 59
(k 0 0 0x0)
(br 185
(k 4 10 0x2aeb2aad474ed67315af14c5f)
(br 52
(k 3 6 0x4f55717cd714d43)
(k 5 17 0x56b5c39d9c634fca312c4fdd57f215571ae11a76ab49d4f24e7f2865f0632ae76a7)))))))
(br 92
(br 107
(k 1 1 0xb7)
(br 80
(k 1 1 0xcd)
(br 66
(k 2 2 0x2dcab)
(br 147
(k 1 1 0x11f)
(br 17
(k 2 2 0x28c79)
(k 5 12 0x2e22533b5b96c518fe4e94f1115c88ecc2dd1487abf8313b5bb661e8a63f876bd8e64f8ae6b))))))
(br 102
(br 57
(k 2 2 0xad15ad9)
(br 108
(k 3 6 0x9535c5595d971dd67)
(k 5 13 0x1a4a129d3b1ac9d21442942ad14a770ee5399431a6c5b8fe4eb0451a765b)))
(br 64
(k 5 16 0x16e41a3e6b8e23e94f591fd452449d364c12aca1)
(br 81
(k 4 8 0x3ba8a472ae5749ca74a4b7)
(br 145
(k 4 7 0x1b2ab60c4b1949d2c6a7)
(br 74
(br 91
(k 2 3 0x9394c9b)
(br 147
(k 0 0 0x0)
(br 83
(k 4 11 0x889cd570c5932845707eab4fc9dd0c77)
(k 5 18 0x37831953a3dd4bb6ca3e9faac2fd5ca9cf49d1acc53047f0de9b59c77))))
(br 184
(k 1 1 0x73)
(br 54
(k 4 12 0x1291cd99575271dc6528a6b314b72747d)
(k 5 16 0x35c51d1147c6f1fc5f1dd5735a4e1e5ae1642cab4ba164795d9295b8a735d573d))))))))))
(br 74
(br 162
(br 76
(k 4 8 0x15cd918cb75acad314a5)
(br 181
(k 2 3 0x3ddb263)
(br 82
(k 4 11 0x244bb1f4ad59c9f1dc48a9c7f31463)
(br 143
(k 2 3 0xbb2ad63)
(br 80
(k 4 9 0x4fcbeab29cd759cc5304b7)
(k 5 14 0x97aeaab2cf571dcc11fcc529cb72764eeaf550a35b98a569676ca1e60e5ca7aab831565ba86bb))))))
(br 169
(br 108
(k 3 5 0x2ba575ef414c557)
(br 135
(k 1 1 0x151)
(br 93
(k 2 3 0x16547d11)
(br 45
(k 2 3 0x19f1d4a7)
(br 33
(k 2 2 0x13aab)
(br 63
(k 2 2 0x16e7b)
(br 98
(k 1 1 0x9d)
(br 43
(k 4 8 0x24593284f751c772dd1f)
(k 5 12 0x833dca547ca71222aeaeb3906a3c441d556538e26d30452a84770dead16e2b)))))))))
(br 204
(k 5 13 0x2dc55c9288873b7a46aa9555bcc6a7a86ab2ab672231d14315)
(br 142
(k 3 4 0x5bc35c4488a9d1f)
(br 183
(br 152
(k 4 10 0x50eba5950a5b9428faacc12eca5)
(k 5 15 0x5110a2ee22a7a2a8fa76aba7eab294c53045dadca8967a09ef5532eaa9af59))
(br 62
(k 2 3 0x12f12557)
(br 128
(k 3 4 0x97aeb65262d9)
(k 5 19 0x1551414fd3b27485c2a7a4899b28903a91a51f64420ae240d645d9c45bb36a11518aec4594a331))))))))
(br 136
(k 4 9 0x28d8559d6329c94cf5531f56f)
(br 108
(k 5 18 0x1aeb3ab541204a2a84911427b26d251572f2cea31f4a5122c52c6bb147151ef27)
(br 81
(k 3 4 0x51c4ca1452b1491)
(br 60
(k 4 10 0x1770f5c46b29c6d1fc912e483)
(br 151
(k 5 14 0x85276f714cbb1dc411ac246854eecabd94e8784f3f8d6c78aa60a8491)
(br 157
(k 4 9 0xfa9d2348124434dc45b50d0f)
(k 5 14 0x16510694ad2285322055da28d7cfbdc69252771826b2a75f5c45298c91)))))))))))
(br 159
(br 94
(br 138
(k 4 10 0xa2cf4ab4a5472e5570e6f749d23)
(br 145
(k 5 14 0x44c53aaf77a1ac6c5d154147c27e267749d474454f)
(br 147
(k 3 3 0x574ab32b61)
(br 143
(k 4 4 0x58cab44cb48ab88ad73d)
(br 163
(k 0 0 0x0)
(br 123
(k 5 15 0x19da7ab6abac34514ab08d2a8cf494dc491625414ed95254c5)
(br 98
(k 2 2 0x12f1435d)
(br 202
(k 1 1 0x111)
(br 137
(k 4 13 0x40aaeada76b1a7a45a222baeea991e77)
(k 5 17 0x49cbece3691e2b95657452d154e4f4f229ea66c83994f9358ca950d465769652cfa5cca557))))))))))
(br 64
(br 143
(k 2 2 0x14f57)
(br 79
(k 5 11 0x4552f48d29252cb53d270eed9176a31eeb9161a2a2a4da9e596464564e5feaa73)
(k 3 5 0xf728b2944d312ab27)))
(br 79
(br 147
(k 5 12 0x28d639ed855d147292caab2ab230db152e497cec95)
(br 179
(k 5 15 0x1b3955156525571275156cd4f1473b2e41dd5b1355547)
(br 167
(k 0 0 0x0)
(br 195
(k 3 4 0x1294ec49e4d23)
(br 137
(k 2 2 0x12327b61)
(k 5 18 0x1657b8f25190b296cd8b624ad364cb3631122b511ef3b51c3de532f07744547aab6723))))))
(br 83
(k 4 10 0x49995571544b0d3454bd2355431abac5)
(br 81
(k 5 11 0x18755e8a7747c5da941dd4a930ee93b1447a3ea2d545289ccd)
(k 5 10 0x24c939454ea46cb0db814ed1f14b2928a9b0ef57))))))
(br 169
(br 123
(br 173
(k 1 1 0x165)
(br 85
(k 4 13 0x13d2a5a75bdb15459345491365576257f)
(br 142
(k 4 10 0x2af7332c432dc73154b920523)
(k 5 18 0x1653646090ab1af6d3afe6c8eec9adb2924491d054b51ca7a8ab9c556115b3d))))
(br 137
(k 5 13 0x15723eb71244722c8f1dca2a7c5b9d45b13e911225baecd9)
(br 145
(k 2 3 0x1512dd5d)
(br 158
(br 142
(k 4 8 0x2b43ca4cb73046131460904a9)
(k 5 13 0x52c9124c92d1492d754f55d1551ca8a23310c594aa488a6220ad65b98232cd31f22a6163e95))
(k 4 7 0x8aa54b2c945d51d832eb45)))))
(br 148
(br 145
(k 1 1 0x183)
(br 81
(k 4 14 0xaaada3e539eeb0e4cb760d4b53ca958d27)
(k 5 16 0x1565bcbd9f06bb5b5d8b0fb830e73b1af6147c97c9c62d3c630fa398a5d7cd7632945867af7)))
(br 147
(k 4 6 0x2553d3dc92df4790f2a9)
(br 123
(k 4 11 0x504a094b614559759d4b2b54f4ed3d)
(br 60
(k 3 4 0xa5a3cb0c953d)
(br 165
(k 4 7 0x1314f89fc8d156553d11)
(br 179
(k 2 2 0x1cc81)
(br 81
(k 5 13 0x8f09d9dce640d143f1ec45aacb098c9f08150d234760cb7)
(br 162
(k 5 13 0x2e6a1a462549151c8d11a652157652cbc8fa3c8150515)
(k 5 10 0x24a52a8636662ab2ae8f2233d2c70f2638b2df1f)))))))))))),
(br 162
(br 94
(br 108
(k 5 19 0x3045cd3bc4b1651aea62b2a60882b3d8460e448d156692527d0eebb12a2914731)
(br 152
(k 3 7 0x5bdad2f57cd748d71)
(br 98
(br 84
(k 0 0 0x0)
(br 148
(k 1 1 0x85)
(br 160
(k 1 1 0xa1)
(br 46
(k 4 13 0x51e253b4f46555d9f4946d6557529485)
(br 184
(k 1 1 0xa3)
(br 146
(k 1 1 0x173)
(br 186
(k 1 1 0xa3)
(k 5 15 0x20e253b5cca523493654b728477084c49945d90a3139d3988bb996e529735081b9dd841cc93b1))))))))
(br 148
(k 5 14 0x143286b5952156539cd5a5d8f7428b9328adae9ae5ad5d60e751f2953d)
(br 208
(br 20
(k 4 11 0xa32aca92348f27d8d2ec4529c95)
(k 5 14 0x11a4887324d2b912a4ab294851942152ba8b2ea7ae456c7cbb0ab30a04bdb535d))
(br 92
(k 4 8 0xab2053f5ac42adca350c559255394661)
(br 143
(k 2 3 0x50d458d)
(br 158
(k 5 14 0x24a9daeb892aed776450905612af2b59d3f0adced27a91976b14bafa9eb5b531d)
(br 146
(k 1 1 0x12b)
(br 218
(k 3 6 0x63194b7c4d6d5c485)
(br 18
(k 5 11 0xb3a2ca91eeab184a8a9cb5cac558ca95dcc9f95a8f2ecb7)
(br 182
(k 5 18 0x15a611948d1f575584b5e246d1248f2ec69244284c2451429530485)
(br 168
(br 107
(k 1 1 0x191)
(br 86
(k 2 2 0x584a1)
(k 5 12 0x204737bb0e57eaeb3989cad84950e6a1142284aa3290ad497457c83b0942b5ae2ba88a61)))
(k 3 5 0xad6751d5057d))))))))))))))
(br 157
(br 59
(k 5 15 0x146cb0ba9b5cd535dc9f3dc40a96a71f42153e7318a4890aa50ca8b4a4b7)
(br 98
(k 5 17 0x4fca50c4671723f25439a847bb651f4955732cb8c4c852dc97ca4a9)
(br 91
(k 2 2 0x25f29)
(br 171
(k 4 8 0x1169faa6ad29c95a7eab304a9)
(br 101
(k 3 7 0xa72956728d3f2a49f)
(br 84
(k 4 8 0x11e2e9363ea9c85294ab)
(br 81
(k 3 5 0x3524d8729c9b)
(br 92
(k 2 3 0x45a9ca1)
(br 35
(k 2 2 0x29cab)
(br 108
(k 2 2 0x7d2eb67)
(br 66
(k 2 2 0x2b4ab)
(k 5 16 0x28439942368de469ee40b051f14e695447d2946113e9112619ce622d82218de4f8d62fa3eab))))))))))))
(br 148
(k 5 19 0x185056a7ece559979d1767d1b433a2c56b5c50a95b11ee6b902c10b377282a929cb72e51f)
(br 79
(k 5 11 0x10f0732ecad60f722ed0235ca12ed2f4fc9b55b65134f4b7)
(br 85
(br 64
(k 4 9 0xf71b2d7544bb47ca740480adc91a831d)
(br 101
(k 2 2 0x7323f7b)
(br 108
(k 5 9 0x14b572ae296468fa7e8b0d7458fef71ae675f49b)
(br 49
(k 2 2 0x29cd7)
(br 128
(k 2 2 0x5551f)
(br 80
(k 5 11 0x14f9fd5c9b0ab73254aff1447d6424e54309b457e7aa5)
(k 5 14 0x13d35eae45a625ca14a72468fa4c53aecdaa944990a6127a6d2aa52a7f8d)))))))
(br 91
(k 0 0 0x0)
(br 206
(k 1 1 0xcb)
(br 143
(k 3 7 0x54977712b4a52e541)
(br 108
(k 4 6 0x630c69b0c6a353c4094557)
(br 84
(k 4 9 0x12f55ccb29e6590a3d9364583f50aaf5f)
(br 81
(k 1 1 0x51)
(k 5 15 0xb78a2bd98a1dd775f5dc50e55873dd57142b9176a5116abe0c18c81458fe2058218d965d972a7))))))))))))
(br 146
(br 79
(br 137
(k 3 7 0x13d314b954527674b7)
(k 5 24 0x131c7b5d8baf97662b8ecee257d26d11564a1caca9acf3b276ab2868360ca3307274bcb7222b9))
(br 92
(k 3 6 0xa739a273b50ca3)
(br 151
(k 3 7 0x4d1cd7364d9729543)
(br 172
(k 2 3 0x3a9b33b)
(br 161
(k 4 11 0x5758f5396eb7d4d676655155557)
(br 184
(k 3 5 0x16157d2b554c5)
(br 149
(k 2 2 0x54d3d)
(br 170
(k 0 0 0x0)
(br 136
(k 4 11 0x1572ec4eea68f8ee4693651a9d6735cb7)
(br 183
(k 2 3 0x13b57ccb)
(br 165
(k 3 6 0x5cd57205614ecc5)
(k 5 12 0x49c93aeb6161d7b2cebeabf5d2bf312c3511535f713ad0d7a9c4c9ee54549139d9b357))))))))))))
(br 142
(br 64
(k 5 11 0x8552cb90b942e153b0e6aac05b520295253a5634bd)
(br 85
(br 148
(k 2 3 0x2aa9555)
(br 48
(k 5 16 0x20c8f1b445615552b5611173d26c459946b15445e350114aa9)
(br 198
(k 1 1 0x13d)
(br 82
(k 3 3 0x4ac66ab455)
(br 94
(k 4 13 0x214ba952650f5bd1b4bb715a16d5a529c55)
(k 5 11 0x4f91eaf9554aa764edee5dd44cf9579d9576b8a95cf0e5d86b50eee55e9f3d2af2728655))))))
(br 158
(k 5 19 0x26c5da9c39926ad1762d4ac51406ea5bd4c95d54a31ad834a43f614a9b1589)
(br 165
(k 4 8 0x23d0150c955f55154d55)
(br 128
(k 3 5 0x9d94ac2aab61)
(br 168
(k 4 9 0x54ca188523d7a21706c48851fdd4d695529)
(br 74
(k 0 0 0x0)
(br 170
(k 2 2 0x4a573)
(br 71
(k 0 0 0x0)
(k 5 15 0x94b03431b47748ca1b1b536957d0bdabdb57549cb6ad2a995352b2a2e6aeaf975c6d04a9d64a9))))))))))
(br 92
(k 4 14 0x11f57c9b2b4b7d5d3f49c7d4a54b50c4d4c481)
(br 158
(br 84
(k 5 15 0xa55f53f32c42d551f284938a5556be7b961bba768f2af6b4a46ba52b5e14a71061ad569559cc5)
(br 148
(k 4 10 0x294a344d4314b612227318a6b554c2ab4d7)
(br 194
(k 4 9 0x254ab93e9fa86a73dcb730575)
(br 128
(k 4 11 0xd7b9d7d8332c45cec6d55460a54a9ddd6b)
(br 98
(k 3 4 0x2ec9b29d11)
(br 170
(k 4 7 0xab07349d4d6b27d83287c7)
(br 176
(k 4 6 0x143146ab1577517aa1a3ca1dac8794b11)
(br 51
(k 2 2 0x18b2fb75)
(br 169
(br 40
(k 3 5 0xb995dd49114add531)
(k 5 15 0x6554315d5b68656a54b744411695398ee4693e3f9222b4b2428cb5288f5d96e2b4953dd5775))
(k 3 3 0x635432afa9))))))))))
(br 170
(br 165
(k 2 2 0x23d29)
(br 136
(k 4 12 0x2a6b7aac7728d7d58571234b74a4bb)
(br 152
(k 4 12 0x9f95695d449b6d501365a72957127f53)
(br 143
(k 2 3 0xa9a2741)
(br 149
(k 5 13 0x1af4355c911596ca14a8cfcbb49c8129cb72a57d)
(br 185
(k 3 4 0x141655712a75f)
(br 59
(k 3 5 0x48d272a77558557)
(br 147
(k 3 3 0x2ad412ff29)
(br 77
(k 2 2 0x50557)
(k 5 13 0x27f59039ab4a9544c5244d7a1dc491ab34f1ef292dca88ad6598a2ecabaadb255efa3665341))))))))))
(br 152
(k 5 13 0x17d559814289a5472a80ad77552d531eea512481)
(br 98
(k 5 15 0x62557b0a3e35e9eac90a5bd4d4b0e72f505715d4a9)
(br 165
(k 2 3 0x52ca561)
(br 148
(k 4 7 0x28c5865ea51cd2340553)
(br 151
(k 3 4 0x214a536495)
(br 176
(k 5 16 0x519433dc77baaa280975c28825bced232a6832056749d6b)
(br 85
(k 5 16 0x5bc255af436cd8b47d772a74f5f5272868fa9e51b52bb8a7a88ce4fb3a54db293b025bced01)
(br 147
(k 0 0 0x0)
(br 64
(k 0 0 0x0)
(br 197
(k 4 8 0x9f202a7a3ed2aee6bd4d23)
(br 128
(k 2 2 0x4ec8f)
(k 5 13 0x2764796ebb8caafd4d4f59d1f08fc889f2ec56a3eea51952509a552859428d7c296f431af9d)))))))))))))))))),
(br 56
(br 168
(br 148
(k 5 20 0x5e9a245a569ba726b92630a8c5ea86eb16b95a6e9abdd7b1d67f2b2c746c9949475ba4c1)
(br 94
(k 5 14 0x5d4612bc836c4a32b4eb345253052b124ba98292a8b3d)
(br 104
(k 5 13 0x244c4932dacf4732c44913721f06568ea4a95465d1c3aa4d2731c67)
(br 142
(k 5 15 0xaba1d9557cbdd1cd749d3b68c8b4f48fd4d6d50d2b)
(br 92
(k 3 6 0x4d459194cd2b539)
(br 149
(k 3 3 0xd712acd30365)
(br 116
(k 3 4 0x9f334a7c0c89)
(br 129
(k 5 8 0x2374f335734956d141c0996b9ada48d547599ab6aab1f)
(k 5 14 0x31c31e82cd1648149c63a3f77594b110a50a7c66a2d5326aaf26aeb)))))))))
(br 104
(k 5 9 0x21c3179143ac4573072731c6704948a729da3e5ea8b3d)
(br 147
(k 5 11 0x284af2f4a7947a1d044abaca1a6b3d0a363a526692aaba6e8db649494c9a9d665)
(br 154
(br 116
(k 3 6 0x14f2c72b3dd374f529)
(br 158
(k 3 4 0xf71d73731d3b)
(k 5 15 0x12b18f3f2bcb95d463e64d72c44ad4cafc6c5313e6b97a63ca4bcae294b643368260e9f37256f7)))
(br 129
(k 2 2 0x49539)
(br 184
(k 0 0 0x0)
(br 161
(br 116
(k 3 4 0x13f19b2b4eccb)
(br 102
(k 4 7 0x1b258d645092657a768e96339)
(k 5 12 0x11691c0a4a568b94e543590892557a65d0446d7a95a7f3d3045c9d657ac51d)))
(k 1 1 0xc7))))))))
(br 63
(br 117
(br 71
(k 1 1 0x137)
(br 69
(k 2 2 0x284c7)
(br 158
(k 3 5 0x11f3648524ca1)
(br 54
(k 4 10 0x12121d2727d1f31c472744c97d1b)
(br 92
(k 3 4 0x2c68146c83)
(br 141
(k 1 1 0xa1)
(br 47
(k 3 3 0x47c43c0ca1)
(k 5 11 0x18e8118ea1484588a327d214494293d445699c409cc9330eb18ceaaa4a8ea3ecb99a83))))))))
(br 102
(br 69
(k 4 9 0xa7d55514d5272846524c69)
(br 170
(k 3 7 0xc7204e52c54149d1f)
(br 71
(k 3 3 0x3954f12665)
(br 83
(k 3 5 0xa140c9d21d63)
(br 92
(k 4 8 0x81a6426a448350c2b8daa149c69)
(br 65
(k 4 9 0xa108a8eb1cc11647524c63a7499)
(k 5 13 0xc70ce5f1749911c6b28c7524c395326d0be56a0463a3a3aa3e239b231cbf3d10265)))))))
(br 92
(br 143
(k 2 3 0x1594ad25)
(br 80
(k 3 6 0x873dc7510a2f22d27)
(k 5 14 0x16524b4922c9f0a3265025453e3692b9aa4a45aab032a292a24459629aab434d0d27)))
(br 114
(k 5 13 0x20c39d4443b2ca32049922c4dd23270aaa12ec8f4e529)
(br 71
(k 0 0 0x0)
(br 64
(k 4 12 0x51c746d1d49d3049921493ab4a149493)
(br 69
(k 5 15 0x19449d514e692228b2a1a6a5196236932569271d)
(k 5 17 0x44a7c429498e8d699996546069111440d2249164ad2846d2747549493))))))))
(br 146
(k 0 0 0x0)
(br 147
(br 35
(br 117
(k 4 7 0x4d48b18ebd2f6bb274bdb64b1)
(br 161
(k 5 12 0x4fcacabb83116a756d4739494e5cc4a3b3d1a31b252908ae349a28e9cac70bb49)
(br 158
(k 4 10 0x14d59484af34489364a321cb1)
(br 104
(k 3 6 0x2bd3b5049952557)
(br 51
(k 2 3 0x16b10d75)
(k 5 14 0xbaa14baa7ea2d65472042f7622ba6658ab4cb65cb5d04d926eac959d3962c7d5ce19951b))))))
(br 155
(k 4 9 0xe51954314c5699c6ce5c33b44cd266eb)
(br 167
(k 5 16 0x2826c95ca0d24c13353f2c4ace5ccb14cc1a3aad252a2cd458d6cbad1d33)
(br 104
(k 1 1 0x5f)
(br 203
(k 3 4 0x2b33f5d535)
(br 117
(k 3 3 0x17c99d2535)
(br 50
(k 3 6 0x20c816c4d722485)
(k 5 14 0x14e205432d729574952885daca242128635124c1087a198e50e7e9aab2ad10667))))))))
(br 104
(k 2 3 0xa32e4af)
(br 86
(k 5 11 0x831424aa1ceb2c47bc6d37206499d45eca49fa2cb9)
(br 116
(k 3 6 0xb12842fae51d29ccb)
(br 6
(k 0 0 0x0)
(br 64
(k 0 0 0x0)
(br 148
(k 1 1 0xe5)
(br 144
(k 2 2 0x1391264d)
(br 156
(k 4 8 0x14d512c4acd4cf746ca2c7d3f)
(k 5 13 0x269425322c656455165d85151a4cac754fc41942d4a3ec29ee53ab653e9341))))))))))))),
(br 142
(br 92
(k 2 3 0x13b51d4b)
(br 169
(k 5 17 0x8faa2908b7abcf52318c795858357d3b59d4b1767720529)
(br 158
(k 4 10 0x54aacad156a52551159d6b50d61)
(k 5 11 0x94cec5eadd2316eab155a1cad2715551d1caa9e51509dcaede95))))
(br 138
(br 52
(k 5 13 0x2a73d3dc9eda4b8d74a12637d5958359d1320523)
(br 91
(k 4 9 0x51a6d711fcbd2ac934f495)
(br 92
(k 4 10 0x94a8cbd27cad26cab4449dd5d27)
(br 148
(k 5 13 0x3dcbd4fd7156c7f1dd7b67d831693997f51851cfed767444ab)
(k 5 13 0x48bdcad55cab1ef4726c7bd9d830737bc4ca195339cf4509472314327)))))
(br 92
(k 5 17 0x4edeead976b6a7f29147312ab4b13442cbcab47d1348490d5cbd)
(br 158
(br 91
(k 3 4 0xd24a952ab)
(br 85
(k 5 9 0x14749ccb157529231f0e6e51ca1d64f212ea6728f112c729)
(br 84
(k 4 7 0x2749393b5f28d830fd29)
(br 114
(k 2 2 0x4a49d)
(br 78
(k 4 9 0xa32aab29cc914bc39e151f444a5)
(br 43
(k 5 11 0xbb444911445f47cb0b1a95af43faa6ab93e47b2c4f9a493e0c75)
(br 74
(k 2 2 0xbd1eebb)
(k 5 12 0x46ca53b2f4674457555c4d86351a3d2f0f742a4e978d69f0c29cc8f7ba8e3b8ce3aa0249))))))))
(br 170
(k 5 16 0x4aa97650eea5b12a392293ced211369dd0ca1a6265dac90e044999773257752631f55c5596f11)
(br 182
(k 3 4 0x50d114c529)
(br 186
(k 4 12 0x2143aced314bd791c5655c51352d4725f11)
(br 74
(k 5 13 0xc6aad315e452e42dab621a8ba38ae3512049d56599)
(br 114
(k 4 14 0x129226a928c9b1cc8f28491294ab49d8955d47)
(br 85
(k 2 2 0x29557)
(br 91
(k 3 4 0x1ee9194729)
(br 163
(k 0 0 0x0)
(br 136
(k 1 1 0x185)
(br 84
(k 3 5 0x654c4a524557)
(k 5 16 0x2ed0aa5a769397a216cb294ad531e4529772150c5c52f5ac714ae52f755c5da4275)))))))))))))))
  ⟩

set_option maxHeartbeats 0 in
private theorem cert3 :
  ClosedState 0 238 (0x2000c010080000000000000000000000, 0x800020120124d20b0480400000000000000000000000) ∧
  ClosedState 0 238 (0x204002000c010000000000002000000000000, 0x174d20b0480080000000000000000000000) ∧
  ClosedState 0 238 (0x8000000000002000c010080000000000000000000000, 0x20120124d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x204002000c010000000002000000000000000, 0x174d20b0480082000000002000000000000) ∧
  ClosedState 0 238 (0x200000002000c010080000000000000000000000, 0x120124d20b0480000000000000000000000000) :=
  ⟨
(br 85
(br 143
(br 153
(k 3 4 0x2552f4e4cd)
(br 147
(k 2 2 0xa926b01)
(br 156
(k 3 5 0x11558d4d4bd41)
(br 138
(k 4 9 0x95a2c43a56449a221f4e9511245abcb5eccc7)
(k 5 19 0x54c51569404a71fd55a9953958f75193db1c24a9cdd3149434b1c45b056752535)))))
(br 87
(br 119
(k 3 3 0x4ac449271b)
(br 151
(k 4 7 0x26c32a24552e525214e5)
(br 147
(k 2 2 0x8b2e6f7)
(br 171
(k 4 6 0x1318ad4cb9c357710ea9)
(k 5 12 0x4861a534a7c55a289495351a2992156b39408929a2c99a98d151cac7b92b53d06a9)))))
(br 73
(br 151
(br 171
(k 4 8 0x4ddcc348928d673ad35)
(k 5 11 0xcd4248539480c84dc9a286db4809a27297b8dd244184f3ae02b6a676711242bbc4aa9ce9))
(br 171
(k 4 13 0x26f2e42d4c873aca353d7b22d09544ef)
(br 119
(k 2 2 0xa729ef7)
(br 69
(k 4 15 0x36a2b3764d432b54f394d12ed51424875ccf7)
(br 29
(k 1 1 0x149)
(br 141
(br 155
(k 0 0 0x0)
(br 153
(k 1 1 0x173)
(k 5 15 0x273474d5691fcf7485b324229cda92a6aa89ee3fbb642b675326c27e4ca4bac5cd53a7a8f77)))
(k 5 11 0x1130d2a4d12cae52147bc8460953495ac99d4d09)))))))
(br 153
(k 3 5 0x12b2a4433951b)
(br 81
(k 3 6 0x5521d2f1fc90bdcbb)
(br 66
(br 171
(k 3 4 0x8b7b97683)
(br 93
(k 3 4 0x16121c449f4eb)
(br 33
(k 3 5 0x4868749394ef)
(br 151
(k 1 1 0x9b)
(br 155
(k 3 7 0x1454554349ce53bd09)
(br 169
(k 5 14 0x2f6a8b2ebbade98c6cf72a43fb94ef29f2121d25)
(k 5 11 0x28e28ac7b1c044aaa5215cc87394ef2d62a6eef7)))))))
(k 5 16 0x7592aa78ca958d63f99a2250f153dc3fc04459d6c1112b91129b20215576a9)))))))
(br 166
(br 187
(br 49
(br 144
(k 3 7 0x14952d514cd6f2e545)
(br 99
(k 1 1 0x101)
(br 164
(k 1 1 0xe5)
(br 104
(k 1 1 0x109)
(br 128
(k 1 1 0xc1)
(br 132
(k 3 5 0x814dcbb27cc1)
(k 5 14 0x10db9a4cb94dd673ad7b3a4a2a1b6523f5327ca3141a998aac95abdace4fa8a85)))))))
(br 31
(br 73
(br 104
(k 1 1 0x65)
(k 5 17 0x14b53c43561b9ccceb28c84d948dbbc92d1487e8c99d0ca8a9f1328a89d5c9ed9d1f52498a9337))
(br 181
(k 3 4 0x434a4c3c98c4d1f)
(k 5 15 0x7b99b63c66b1abcc7266a343d131dca729e99d5c89aaf731de72c7ccdae749)))
(br 67
(br 99
(k 2 2 0x1dc85)
(br 137
(k 2 2 0x13d12685)
(k 5 16 0x1613447b62d4b55d4949d0d395632e651c3c45bbc409731f27b5314ea0a4224d5e3da02a3ac71b)))
(br 61
(k 0 0 0x0)
(br 132
(k 4 11 0xad26525177212e49f5941694ee520285344c7)
(br 134
(k 4 7 0x121049d145b015240905ac5)
(k 5 14 0x121242af51d6549ca355d1f5248f91b265ca6291b9090a5dc3d0109952602c720246e43451cad1)))))))
(br 151
(br 61
(k 3 4 0x2bd5344c85)
(br 66
(k 5 21 0x1094057951d3d5951f2bc8d2555546c992128fbbcc11dc9f20d3344d2b)
(br 96
(k 4 8 0x1751334524aaf595551dd1f12ae5)
(br 67
(k 5 16 0x40a4c49b94d11250d1dd2b2e4eb20ccd21aaf21a3ca126691a95a3ec9972a33bd13)
(br 114
(k 4 8 0x29c99525514c4b146d0f)
(br 104
(k 1 1 0x2d)
(br 79
(k 2 2 0x42539)
(k 5 17 0x19b555d5453153943cb9c252544d372e56547c1e4595245a90bbc133013ca4a62acb0d062af))))))))
(br 169
(br 49
(br 164
(k 5 20 0x265cb1b2149b5549ed95254c49f344b931d6d435434dd2b4051f)
(k 5 18 0x51636909af734249ca430f4cd011cb65236d11269f1833711fa2cac8fae45db1c90a030d266eb))
(br 22
(br 98
(k 2 2 0xe50aabb)
(br 73
(k 5 13 0x8d92132dcd5743c812af334955126f011df1f2aad124b45)
(k 5 11 0x2671f106af2c4a4a6c4daec90c4c22e0263a1a849dc9292a7d28b430eeeb)))
(br 87
(k 3 4 0x24c994351b)
(br 76
(k 4 10 0xa4c04a71071f24c65514c53441e50ae5)
(k 5 14 0x932eca72547714ecd1250d292c72e489c7d091a23cab4809723fa3e959ee639ca85)))))
(br 163
(br 153
(k 3 4 0x850870d46c7b)
(br 134
(k 3 3 0x4dc80d2557)
(k 5 16 0xef2051f52cf751487ded3d2f72759c8331c50ca772c6c849cad128b01149429ee72a3f2b)))
(br 49
(k 5 15 0xa4d8d4305f8da4d6152d6f28b0f21ec72933749c63c7cb2a3eb92ca306030d292eb)
(br 149
(k 4 8 0xc74353747c9580a8d1b)
(br 67
(k 5 12 0xb38ed2747cc7405131cad11ef0d2364d8f6b18d6538865ca1a63a26ef)
(br 22
(k 5 12 0x4051b2377358c51c7c8321a47d8e60c4c9cd148fc9c49d0ca2a02aaabc72a1ac5)
(br 99
(k 3 4 0x1011471f1ec83)
(br 104
(k 3 3 0xfd1f24301)
(br 143
(k 1 1 0x83)
(k 5 14 0x26e62bbc55ea2b1a9ea4c3c57bdd271ef0d4049c8af90b02a8ac6a5afe40a6287aae3ba6f13))))))))))))
(br 76
(br 202
(br 187
(br 73
(k 5 16 0x50460cc5494dd0128ceb43c3c952b2ccca098235152853150945451a963e92ad1141999a2e5)
(k 5 8 0x404448636294980a14aba0333146459829b9731f0958f8674da9c199eeaf))
(br 181
(br 116
(k 2 2 0x584e5)
(br 123
(k 3 7 0x95c050d305134d509)
(br 137
(k 2 2 0x4d4d1)
(br 102
(k 4 8 0x5248923e41a86c8a4eb091281)
(br 158
(k 4 7 0x8540432a6c83202c735cc5)
(k 5 16 0x15f0129c9b9dd6124d552ab1f67c54cd591202d15a54b2ce51e6f4923731))))))
(br 169
(br 73
(k 5 16 0x1d555452033502775544a2dbd1f12a9abbca0982351528531509345151eee5)
(k 5 10 0x314f7454a721cb92021d982318fb1f18266a869b116eb1eeaf))
(br 117
(k 2 3 0x10124d15)
(br 153
(k 4 7 0x2e4215364358d2720c7d)
(br 171
(k 3 5 0x14368c87a4cc723f63)
(br 143
(k 2 2 0x4550f)
(br 217
(k 1 1 0x12b)
(br 65
(k 3 7 0x11b31d35344812e50d)
(k 5 14 0x1435ccf71f487434c116c4f526a1a2a9ac3c4aea34935ca1c9cb791542c6c809ef63))))))))))
(br 220
(br 187
(br 81
(k 2 3 0x80b1ce5)
(br 87
(k 4 10 0x21a32a3677a4c23094b9124eb)
(k 5 17 0x9bd253129cf75cd5343d0d345574bc8690b3322b131831f2923dcc198aa280a2a68a4c4058eeb)))
(br 104
(k 3 5 0x80c351b2e489)
(br 151
(k 5 14 0xf729d015448517349a6657a1289a0295c6c86b149cc7ca49095261b4510ab910ee5)
(br 169
(br 143
(k 4 10 0x60a0d13404e9195372bd4518293)
(br 73
(k 5 10 0xc12931b2670121a99a2b3110b450faaf21f73346ad44c4e66633662ef)
(k 5 19 0x5948d9ae80a8e83435354e50f4dccbc4c6290cabccc42dcceb10a306029b1dea7202711eeaf)))
(br 117
(k 3 4 0x3050155d73)
(br 153
(k 3 5 0x3bdae9326cb9)
(br 65
(k 4 12 0x63a5701304714c53927cef4d50d1831f)
(k 5 12 0x21a6346c4ad0c86dcc51eccb9c243f9f48fae4c135c42889639729b))))))))
(br 169
(br 87
(k 1 1 0xf7)
(br 123
(k 2 2 0x1f4b9)
(br 137
(k 3 4 0x3ad3926d31)
(k 5 13 0x28f655b50a634cc5b10ab2b14ef19aa7157998ff3743c55d3784a9e9aa2a87a664f6d71f))))
(br 87
(k 3 4 0x26cf722c89)
(br 181
(k 5 13 0x10149c93a148494742cad0f10141c6c95ecc93dcc9cc4c8487f5cc7c8f96c4dbacf7)
(br 13
(k 4 12 0xa4a14c71ca9b4349f55cef4acd74cceb)
(br 163
(k 5 12 0x256b194e6b9a2a32f6b9a1286a1e26cb660a36586c663146eb1df33)
(k 5 10 0xb9c7d1313651ccc3146c8d9525258e58dde89a14b98639996cb19cbb31deeb))))))))
(br 151
(k 0 0 0x0)
(br 211
(br 87
(k 2 2 0x434a3)
(br 134
(k 4 12 0x11328e62a82389a2a7a02958d693a2669)
(br 143
(k 5 11 0x2e509404d13bc4aa0484a0d1322651a3480b1c8086363a26a9)
(br 137
(k 3 3 0x1012ca496a685)
(br 41
(k 3 6 0x49d4743cad1fca3)
(br 135
(k 4 8 0x8540d2471237213443dac557)
(br 187
(k 4 12 0x1491eea34853152cd765cef59ca753d53)
(br 65
(k 4 9 0x136abd24f764cad28c34c9d09)
(br 33
(k 4 10 0x1478dd8d2154d93345573bcc7)
(br 17
(k 4 11 0x1010852a4c749584d11dc31b1c42ae50918f57)
(k 5 10 0x55c8551d094e53113953d27349534c549428b98494663127a4acea9c547b97793)))))))))))
(br 87
(k 5 20 0x14f0da6542515394d11d846bf8d629a4d8755d1f4ad270928d2e48f96289a86a3)
(br 187
(br 59
(k 4 9 0xc753c409e5651268b2c2e50aa894250d)
(br 134
(k 3 3 0x50ca3c6d13)
(br 141
(k 3 5 0x1011cb65126ef4d4a7)
(br 147
(k 4 9 0x5894e6320c8955cad136a32e71f)
(k 5 12 0x1614d54f23f452e4890bb25263654f498aaec713da298ea09127ba034910b43)))))
(br 181
(br 158
(k 4 9 0x10b652034945449c4d57344849dd1f)
(br 137
(k 2 2 0x24d1f)
(br 81
(k 3 5 0x869dc72a143bb1d1f)
(br 171
(k 4 9 0x12b2a4c743cb949c7f214eb)
(k 5 10 0x31cad0f22a63c7c2a656879d2cd2574550cb2c245ce629ac8431a3727)))))
(br 59
(k 4 7 0x4348aa052b3471f176c755485)
(br 81
(k 3 5 0x8919b72ae48fb1d0d)
(br 169
(br 86
(k 3 5 0x1a3152e71b31c85)
(br 92
(k 4 10 0x22aa7425553459744d513dd1f)
(br 143
(k 1 1 0xa7)
(br 149
(k 3 6 0x4aa1492a0cf729d0d)
(br 99
(k 2 3 0x34c6d13)
(br 36
(k 1 1 0x121)
(br 66
(k 4 8 0x1267298a9b10cef1fcf7)
(k 5 10 0x1169b0f72e74f8daca9312757127451262a6270d26a48447a49ee2e9d298a9c8dacb55))))))))
(br 149
(k 4 12 0x2151555c7b31cf752ce55456943545)
(k 5 14 0x4d92a549a25698c535150d2ca9ea4c3d98e831075722b3118e2b68b1f))))))))))))),
(br 147
(br 117
(br 157
(k 3 4 0x28d4355547)
(br 144
(k 4 9 0x1a455a14baaf4cd1d4ad2c4aab6533)
(k 5 14 0x149226bd23ccd3a4a31d43ba5428e92d10d15dcd4a397acb07f9aab465ac4d9)))
(br 161
(br 157
(k 4 14 0x2b53f45334d72ad292eec768ccb4f4e563d47)
(br 102
(k 2 2 0x146d9)
(br 108
(k 0 0 0x0)
(br 168
(k 5 10 0x35ccb2f4aaa5321264b98aadcc7f304b1b2d24ac96da4c74ae94968d1c2f572e5)
(br 101
(k 3 6 0x2828746dbf39513)
(br 167
(k 1 1 0x121)
(br 158
(k 2 2 0x6e559)
(br 104
(k 4 8 0xa32f4bb2b4ab44cb12bb21)
(k 5 12 0x85a4ae49135ca72b4994a597242254a353982899227ba925daf45250a65)))))))))
(br 158
(k 3 3 0x514a29cb6b)
(br 172
(br 85
(k 3 5 0x2243358f7536495)
(br 148
(k 4 9 0x4ed49604c136477292e954513)
(k 5 14 0x10ab58c75e9d266e65136d53b364cb2b42f6aa9da925db4e63a6aa88c131ca6b5d145268a77)))
(br 137
(k 4 9 0x9aaf6b9a7eb1e5cd90eabd0a383)
(br 205
(br 102
(k 2 2 0x18ed9)
(br 167
(k 5 14 0x2db215148b31c9d2e5475954911783264a8ba51b)
(br 181
(k 5 19 0x877b94e44aeabd1d5b94fcb16456d2659526f29364e95cd51)
(br 104
(k 2 3 0x5c94467)
(k 5 11 0xad5542257af760ce92c4a2a6e9dc8490ca4a8aab652436d2eab1874b1c3b14f45b98e98d96349)))))
(br 102
(k 2 3 0xad53d33)
(br 144
(k 4 9 0x21c33b2d334dd3b17ab93642e6ff4929389)
(br 107
(k 3 7 0x14931c6d57481504bd)
(k 5 11 0x5044fd225e88963d2474b945e8e933ae4d92a2b1122d10a27b9622f5729ba3729))))))))))
(br 98
(br 83
(br 59
(k 2 3 0x3990291)
(br 172
(k 3 5 0x1292451d48541)
(br 177
(k 4 8 0x1734ad855c45ee44d94a4e9)
(k 5 15 0x11b0a33cae454676126be74aa68dae29123a99274a99b44ae3a8111b4edae951aebd0925ca535d))))
(br 78
(k 4 9 0x40c9524ccb5c48144c9f20691)
(br 64
(k 0 0 0x0)
(br 141
(k 1 1 0xb1)
(br 93
(k 5 9 0xb93dcbd4a477282eb5c4a39ee6ca7e8fa4a4a97287)
(br 101
(k 3 6 0x12281ac54521499)
(br 74
(k 3 5 0x15493266a320c8b)
(br 73
(k 4 9 0x26e48ac4851a49954c9bc7545)
(br 65
(k 1 1 0x7f)
(br 88
(k 4 11 0xa34ed8b0b7290ef37173530c4389a51f3ac8d)
(br 184
(k 1 1 0x9f)
(br 57
(k 4 7 0x1133ac2fae4571468722cd7)
(br 92
(br 107
(k 3 5 0xf716c6921479)
(br 117
(k 2 3 0xa39ec7f)
(br 155
(k 4 8 0x9f26b0350c691e4851fd1f)
(k 5 10 0x51c9dbdc6910e8181ad453947e8e9a86b958853fa8c4f95d438fea7b0f21))))
(k 0 0 0x0))))))))))))))
(br 154
(br 155
(br 117
(br 161
(k 1 1 0x121)
(br 141
(k 1 1 0xc7)
(k 5 12 0x25456b2ccba3cd12f4a897a7732eb92ea8197ad70569dcd7bbabeb19acc747c53ea25c9a2bb)))
(br 107
(k 5 14 0x10315aa2886bc8e29f975a0aa2a331cb92f451d2491)
(br 148
(k 2 2 0x2e551)
(k 5 13 0x1412c71312658ada73574b1c753b3035f1729eaeb49242e93644af12616eb511ee1c52371))))
(br 123
(k 5 15 0xa9c74bd57d3f2933b2ac9d4a5434f455b355d35d1b)
(br 141
(k 3 4 0x4756333577)
(br 143
(k 5 10 0x2e4a2a8c5c99a4ee563ba7aa70bb5ce5c65c4cbbbacb59659cb326669e99aa6c7)
(br 156
(k 4 7 0x32d3b5252b3acd3c4d29)
(br 159
(k 5 18 0x15f5955d58d6d5e4a0a4d7128759286b9544e92db294ec15daf4f29f33252899dcbb)
(br 196
(k 0 0 0x0)
(br 191
(k 4 8 0x65c4fb5c4852956a9ca7ddcbdc4cb1b2cbb)
(br 161
(k 4 11 0x53ea6a4dd457ccb3656b5e5594ef0f455757b)
(br 83
(k 2 3 0x1735d52b)
(br 206
(k 5 15 0x28a519d2728f24e9169dd3d635ecbac4d2b29e94e1c506eb77)
(br 211
(k 4 12 0x13b1211fcbb3658e4a92665957752ef452ef29)
(k 5 14 0x65dd4bb544e965c40d49b5975bbac6c3e653b44db514fa8a77452bf2b0c7a7ca43895ad7)))))))))))))
(br 161
(br 123
(br 102
(k 0 0 0x0)
(br 93
(k 2 2 0x10285)
(br 96
(k 2 2 0x27573)
(br 65
(k 0 0 0x0)
(br 83
(k 4 12 0x2f495a7c735dc81126871749d244e92653d)
(br 78
(k 2 2 0x1a2b9)
(k 5 17 0x2e445b4423d722fa7a95a762f53e16d124991aa3126b117b871fc2573b4fb5c89a766917a95)))))))
(br 155
(br 116
(k 2 2 0x65d65)
(br 137
(k 4 8 0x65a25792e4bd344a8b9553)
(br 104
(k 4 6 0xcb60d295947511e4f9273b)
(br 117
(k 4 8 0x121116a354d476ecbb65cc7)
(k 5 10 0xa315f90b5d812eec2dd48b17245962659264892b3b1ca4ee431d23b97)))))
(br 163
(br 104
(k 4 7 0x5249154c5eae51b19cc7)
(br 156
(k 2 2 0x3653b)
(br 114
(k 4 8 0x1492f4bb10a3733433a4c94ceccb)
(br 102
(k 3 4 0x3653b24d6f)
(br 157
(k 2 3 0xa8ab329)
(br 116
(k 1 1 0xc7)
(br 142
(k 4 9 0x63d051b53d6d57d655bcb1)
(k 5 14 0x15d4acb9a56baae4ad2451b5bc95d4cc1172b11ae95282a8acb4f1af3d))))))))
(br 159
(br 137
(k 3 4 0xb11aca2a4d6f)
(k 5 14 0x2c490962183596ca72d746c6ba45535bc6b2ec539d2b917295a36b697624ccb49236cb))
(br 102
(k 5 14 0x9db1d970ad4ac9353c87c38a7cbaf651c85510c190b5ca4b945b)
(br 137
(k 4 8 0x2445763d3c6b5ecd915acb)
(br 67
(k 4 9 0x13b30e24daea9d3ca4c6c5197c63a76eb4957b)
(br 104
(k 1 1 0x165)
(br 117
(k 5 20 0x5bcbb2447515c791ac951fc9928cb14acd92751b5ed4932d53)
(k 5 17 0x2ea4a642d75249d395535bc2435f5ea724ea8274aa23f97622e92588b653ecab946d7b))))))))))
(br 70
(br 175
(br 93
(k 3 4 0x214a4ae491106eb)
(br 96
(k 4 11 0x49af47f1d56f22c993349d2c513)
(br 88
(k 3 3 0x204e5126a7)
(br 73
(k 3 3 0x23c4fab4a7)
(br 81
(k 4 9 0x21cd7564f7274c7334911b2a7)
(br 78
(k 0 0 0x0)
(br 61
(k 2 2 0x35cb9)
(br 57
(k 1 1 0x8b)
(br 107
(k 2 2 0x13e83)
(br 71
(k 2 2 0x334a7)
(br 102
(k 2 2 0xc70fed9)
(k 5 17 0xfe4dd4ea7a2ce521490b1c772549918e811845e8ea428e2a78ee4ca445ebac56dc4d91ef13))))))))))))
(br 168
(br 117
(k 4 8 0x4dca7dd44ace4e92c51b2e2cb17674a6f21)
(br 51
(k 5 12 0xcd112b927c7321c539ec53b5c48b2c9315ac1274bb)
(br 172
(k 5 11 0x257472e31f484c1aeeb1c4c51aeb3f0af3d10e53922831726bd3c609729913d47ed71d)
(br 93
(k 0 0 0x0)
(br 142
(k 4 7 0x53c9da9f6f51d3947c87)
(br 101
(k 2 3 0x1852c521)
(k 5 8 0xbd31ca3116638a38988b1fca735d3e251032ea92dbd4ecd28a35d5a8d93a5894e28d9a93)))))))
(br 156
(k 5 8 0x44c5db1cb7cac4ad545db9460d145667f2117349)
(br 183
(k 4 15 0xb94dd474f5451c581594a76251d5e499334c1)
(k 5 12 0x19c485735914eb128c931c44cca490996499d25191d565d6439ae38ab458b0494a92bb)))))
(br 83
(k 5 19 0x2567bb0e39a6e669ae9e9d240e9265abf5131d291a4afc8477242d9)
(br 63
(br 93
(k 4 7 0x2a34932c933651f2bea292aa3)
(br 101
(k 3 3 0x236d7162eb)
(br 168
(br 99
(k 4 12 0x41b34874848b23d3d13e5b214d730477)
(br 96
(k 1 1 0xd7)
(br 102
(k 3 5 0x103206ab23c5b15693)
(br 114
(k 4 6 0x21d1f1998ebdd371dc95)
(k 5 15 0xeb4844dd0a289224e8ea56a3653c5f0b3371cd5627d2627c891aca316d630323c589dc589ae95)))))
(br 79
(k 3 5 0x14f20cd73acc1)
(k 5 17 0x14731c35ae47323cad106933dc8717266a8c954a48518ed91dc6692958b5c66926c1)))))
(br 88
(k 4 7 0xaea8cd10c28b394c1156cd)
(br 81
(k 5 19 0xd71592b23cadf652ba3e9d88a4f8d15e8f6b9144eb17a93126cd14166ab45d572bb2ea396731d)
(br 102
(k 3 3 0x19c5c95ac7)
(br 76
(k 3 3 0x18eb918eab)
(br 85
(k 4 10 0x5eaba91122d71d2eb122c72b53d344c1)
(k 5 18 0x5d448a252520cbb19444b1c794e4eb2b52946c8195ab9204752a656a54e9))))))))))))),
(br 94
(br 123
(br 158
(k 1 1 0x109)
(br 132
(k 2 3 0x12158541)
(br 116
(k 1 1 0x145)
(br 151
(k 4 10 0xd677d249f1a45311b90abd272e4a3)
(br 163
(k 1 1 0x133)
(br 164
(k 4 9 0x8dc9c2f5345368d5743553)
(k 5 17 0xaca4f2124c79304a9394ad58cef1f4456273555c53c958d981a2acabcad272ccd4b1830d)))))))
(br 98
(br 116
(k 1 1 0x121)
(br 64
(k 2 2 0x48485)
(br 134
(k 1 1 0x121)
(br 87
(k 4 13 0x14528b135e56f59559124b9524a31271539509)
(k 5 13 0xe525672a6e61524c3a8b2154c42a4cbb254209ae9f172712929094b486831b)))))
(br 134
(k 4 10 0x44ccc53d957949c873455952509)
(br 93
(br 117
(k 3 4 0x2bcc7224ab)
(br 163
(k 3 4 0x10d6349c93)
(br 79
(k 3 4 0x15f371f465)
(br 84
(k 3 5 0x29e20d167d1a53d)
(br 137
(k 4 8 0x1f4891246f1a44b20495)
(k 5 15 0x12b095cd6f2255124c4991a871f46552c84a424850e578db1b22aa314e8dc3c4495f33))))))
(br 132
(k 5 16 0x13e9e956498eea7594a2d857327ac114e95e054f0c56b34521)
(br 84
(k 2 3 0x3ae3733)
(br 138
(br 92
(k 3 7 0x50d4f213453131ca3)
(br 99
(k 1 1 0x8b)
(br 36
(k 1 1 0xd7)
(br 96
(k 3 4 0x484d72ad1b)
(br 83
(k 4 8 0x54d634cd3d5d4692ad37)
(k 5 13 0x126ab1271b2429507a8d893559ad59113511048db4457cc4a4aa2989e456a04a3))))))
(k 5 16 0x46cc694e4bd8289aae349ae4faca2be8a728e98798e5197333))))))))
(br 87
(br 85
(br 119
(k 2 2 0x106f7)
(br 138
(k 5 17 0x12b11695b4444ccc8749cbb405534c4f733495a14e5136c146d35)
(k 5 16 0xf712686a248d9b5274f490ccca3264cd08b090a941a1480cac9b242b90cae5)))
(br 61
(k 0 0 0x0)
(br 67
(br 149
(k 0 0 0x0)
(k 5 25 0xa88c23888936932b2a869ea2a729a258a021b9d693124a2aa48d2e414d26a321a431dc8daed27))
(br 76
(k 5 16 0x26c4d90a95a2a7293e37ccc8690c7728c45bdc429a295a2495a1a728ec491eeb9)
(br 31
(br 43
(br 149
(k 0 0 0x0)
(br 92
(k 0 0 0x0)
(br 13
(k 0 0 0x0)
(br 147
(k 0 0 0x0)
(br 81
(k 3 5 0xc544d333dce5)
(br 93
(k 1 1 0x65)
(br 86
(k 2 3 0x9ba4c8b)
(k 5 16 0x18246cc535d4b61cc118285908ef38860ccd31404fa436924dd6235d879a9ca515a293))))))))
(br 81
(k 4 7 0x1370d69f1a2791bc8b4ac8d)
(br 73
(br 69
(k 1 1 0x3b)
(br 141
(k 4 6 0x194369df45106a930515)
(k 5 19 0xd10655570262c35a33959d5943b53d492ed4b4256b5cc86933778d69bc4c306678f)))
(k 5 19 0xec40559216664ccef0f82613952278769586b9b8ce4b1736b2ed1b3ac8b))))
(k 4 13 0x137194ef4aca3525552e477b34794950921ae5))))))
(br 73
(br 178
(br 85
(k 5 13 0x131136a7aab1b5445dd24e934486c0472a2c4abac42bbc869df09)
(br 50
(k 5 16 0xcd54a663f9771b4051335c9b27335147152934d14577a1c4955262c34d1)
(br 13
(k 5 16 0x155439b4852362a4851e50d15a6d43a12810766b31eeb08c3ca6c672c28d9848d9124b23737)
(br 64
(k 5 16 0x4bc1fd5ca750cc5404429cb4521f255b47b182e94dca89cb331cb1522ad11cb09)
(br 104
(k 1 1 0x10d)
(br 114
(k 2 2 0x46c3b)
(k 5 17 0x7d1ae3dd35514b1454e94059aa8a7277a124ddd6572a49b11256a4a628faa89467790a87)))))))
(br 185
(br 85
(k 5 13 0x21ac1545012ec8daa44db443b23753394bdc248b236ef)
(br 134
(br 163
(k 1 1 0xd7)
(br 98
(k 1 1 0x9b)
(k 5 16 0x35c339ee196428942432c058b0ec97a1c89d4c99d0c4cc6cd1182459f40b4cd3ca6cc6a9f0f)))
(br 64
(br 132
(k 2 2 0x4bd4f)
(br 104
(k 0 0 0x0)
(br 128
(k 4 8 0x4d53346d7951d496349f)
(br 163
(k 0 0 0x0)
(br 151
(k 2 2 0x4cc87)
(k 5 17 0x13329e549337794e43c6d8b263532a69f14190bdc4ddbc99ba4a2d250f28b252a7572cf43))))))
(br 132
(k 3 3 0x54490cbd25)
(br 153
(k 5 13 0x29c9085ea294e518fe3b9325499432b444db94d7)
(br 163
(k 0 0 0x0)
(br 183
(k 1 1 0x11b)
(br 161
(k 1 1 0x11b)
(br 171
(k 2 2 0x3ad0f)
(br 128
(k 4 9 0x486372f5e49f505354f4eb)
(k 5 22 0x1511351d8bb5457919d355147d264612a4411e4894385e668d64d935629d71b25f3d)))))))))))
(br 135
(k 4 11 0x1395452f51ca5a8db325f1364d3d46d33)
(br 164
(br 165
(k 2 2 0x54553)
(br 81
(k 2 3 0x10d3ad43)
(br 163
(k 0 0 0x0)
(br 158
(k 4 8 0x305ab61ce5545393bcf7)
(br 181
(k 3 6 0x1935bc77d44eb43579)
(br 134
(k 4 9 0x1015153750d21554c53956f)
(br 183
(k 4 10 0x323435353958525564bb4bcf7)
(br 168
(k 3 3 0x51475c6d7b)
(k 5 15 0x121242a9a368aaae4dda38d3bce54c5352d379495391931f63666a62a2aaebbb46f7)))))))))
(br 67
(k 4 15 0x12f4f4e54d515405ab5aceb64d4322d4b51cab)
(br 85
(k 4 10 0x9b2677735d431fd6b2ed473acef)
(br 156
(k 3 6 0x434e54d545424eb)
(br 31
(k 5 16 0x31e7790a3f95268aa3331de45cdd8b4544db9535266573dceb)
(k 5 11 0x4240c6833305af74f460a24a9c5486c842aa814cd154722743)))))))))
(br 137
(k 5 16 0x21ea67ba660d952259de1ded65cd5d1b4346359d35)
(br 66
(br 171
(k 5 16 0x1152ed012e44b21c8b4cd4326f2b086ef176c7133531ec908fe7298e758fa549de97aacf7)
(br 185
(k 4 8 0x2364868687d24a4ae428e5680c241dbdd33)
(br 153
(k 1 1 0x115)
(br 135
(k 4 7 0x14b2d6a322b432e51b58c7b)
(br 98
(k 5 25 0xb990946a7ac2cfb22aca8a50e02a5aca7ba5ea3a4a9ed259349d63264e53bd09)
(br 147
(k 5 16 0x22b4929f1b4f4a32b42f15c8dd1c95c2495ecc4359d2168d6b)
(br 123
(k 4 12 0x153515a36044321c4398cad5ad4b51d63)
(br 33
(k 4 9 0x51c56424dd534952c3bd4cef2cb2f)
(br 151
(k 2 3 0x9ea0d53)
(br 132
(k 3 5 0xa1aed454053d)
(br 158
(k 2 2 0x18315)
(br 81
(k 3 5 0x1494dc211c541)
(br 201
(k 1 1 0x115)
(br 155
(k 5 14 0xc2ac32135cb92a4e5a1acab4af6b1d245268767)
(k 5 12 0x1011361d72195d256706b21e56a7ac63fb343ae374722b412934b51525)))))))))))))))
(br 59
(br 134
(k 5 15 0x5399ae684c046b22db31f4635ac7b28c99d9487)
(k 5 10 0x2a55308131c8ba9c0440a8b1521e93d8c3d93625ccc8ac24a9a9a28e1337))
(br 49
(br 169
(k 4 8 0x8dd956f50ca5cad254f537)
(k 5 13 0x4c52b5cc74c84a1ce5695ed4f52d273dd3d23643939758eb80a1e4f98ea28c75c9a363))
(br 181
(k 4 13 0xa2d0d3953d4b21d9346d0f4ad733dd3d)
(br 104
(k 3 3 0x40443c5545)
(br 31
(k 5 17 0x2c2b1a8a9ca9e939deab2872b314b15953d1e54b5ccf7)
(br 93
(k 5 19 0x404e545457194791ac6f2347f22cc1314559f4b127c9b12d0f)
(k 5 15 0xf729a58d2bc0a5e2a4f2832df7324295aa65493ea5a5ea2a1e62a1a4ac9f80acb4322a4b)))))))))))),
(br 98
(br 87
(br 43
(k 5 15 0x2be9498995a2c4f1dc45d742b49c1b1ac512562e7128eb9443b651b)
(br 141
(k 0 0 0x0)
(br 147
(k 4 8 0x2669f674a74f49d22d75)
(br 59
(k 1 1 0x51)
(br 123
(k 3 6 0x27a35214714e559)
(br 114
(k 3 7 0x1372755324c7344d1f)
(k 5 14 0x1af5f0ad53276b8a8245a5229d7a89a7b3713e7305ee1d728726f1f14ecd8a745d5c28a529d)))))))
(br 117
(k 4 12 0x22cb91cc8324c2b8ff0335c9d46c7720495)
(br 137
(k 4 10 0x17b3735cf755c5747cd917ccb)
(br 73
(k 2 2 0xd7122b1)
(br 101
(k 2 3 0x6ba9cb1)
(br 183
(k 5 17 0x484e52f8da4ed250dd395cd2b5dc732853e1fc6553ae4771a5713dcb1)
(br 83
(k 5 11 0x8735c2e6922e64251e522663a6ccac81a525e9b28ea83971596bcf52713a77)
(br 78
(k 1 1 0x9f)
(k 5 14 0x17b3748a7c999033f9032069f47c452f5462068b504b11ad2763c7f2f94295ae427d725eb5d1b)))))))))
(br 147
(br 144
(br 158
(k 0 0 0x0)
(k 5 15 0x5c9126ca8d8932c8f19a6c90e3c8eea7254a7922c1336a1336b114e4f8ceaf18e8d1726397aeb))
(br 116
(k 2 3 0xa7ae4b1)
(br 154
(k 5 17 0xbda4dcd1329f454dd97205b5574b9e25b117aeb29ed92b33d46c5797a5c96329)
(br 117
(k 2 2 0x2f4a3)
(k 5 12 0x5d572578895e9ee58d24b5ca4c1aea245ee898bfd25732e575546b3a90c7acb65972373d)))))
(br 94
(br 83
(k 3 3 0x1331d11ab9)
(br 101
(k 2 2 0x23c93)
(br 108
(k 2 2 0x8d2e271)
(br 99
(k 1 1 0x89)
(br 35
(k 0 0 0x0)
(br 203
(k 3 4 0x1ac9f2e489)
(k 5 19 0x932a28f20d5d014851d469244a31ac3b51c44abe9f1544f924812b251a6ab911aa1)))))))
(br 96
(k 5 11 0xaf4ac3fa7c3fa84992742bdca4092a4e91e8d2b23ab36a70af90c4c22d1a4a8e2cd1b2c7)
(br 154
(br 87
(br 114
(k 3 3 0x234289c529)
(br 21
(k 4 8 0xb15dc9d40cd71a2f73649f)
(br 144
(k 4 10 0x4f48b4e4775148f4a58934557)
(k 5 10 0x1b357c4f9c44fbdd1f0f24cb44a4c0c38c6c235ee6b94595ce44ada357))))
(br 79
(k 5 15 0x8f26e63a66b929c3f0ab45364196b1389b32913a81172911aea10eb58a54899aef708e99)
(br 81
(k 5 14 0xa11024ad571951672ae4538e2c73653d254d11ae7712958a3457e6e93)
(br 80
(k 3 6 0x14eb122ccd26491)
(br 56
(k 2 2 0x22c8f)
(br 76
(k 2 2 0x29e7f)
(br 116
(k 2 2 0x196b1)
(k 5 17 0xa714e31e5675ce5134f4f74dc4dcf7cd8fe47ab275b0a89a7b751ae9353c8134491252cb))))))))
(br 70
(br 114
(k 5 10 0x57ca466d4d4723d1d20450916518fe4ab2f3746cc7)
(br 74
(k 3 4 0x484e9264b1)
(br 101
(k 4 7 0x48445a1d3b264931248f)
(br 107
(k 4 8 0x4eea2a7284af1dcb116281)
(br 99
(k 5 16 0x13b53b345459a4190a47c853d4a4711dd4f1cceb21c9910e91)
(br 71
(k 0 0 0x0)
(br 59
(k 1 1 0xeb)
(br 68
(k 1 1 0xa7)
(br 65
(k 2 2 0x2bc81)
(br 39
(k 1 1 0xaf)
(br 83
(k 5 13 0x5d40dab9acade4859a8b2746724d1b1623de526520499)
(k 4 12 0x2e47b848a84ae4ea2d471fc6b2049319c47))))))))))))
(br 99
(k 5 13 0x892067f244554a4d148433aa2a706d5ca7c951dc852a29d)
(br 101
(k 3 3 0x3948e9fc91)
(br 168
(br 73
(k 4 13 0xb13449920477244852747525521284a7)
(br 71
(k 4 10 0x1c51d335452552129d4935c47)
(br 83
(k 2 3 0xb927d21)
(br 78
(k 1 1 0xb1)
(br 74
(k 0 0 0x0)
(br 66
(k 0 0 0x0)
(br 72
(k 1 1 0xaf)
(br 144
(k 1 1 0xe9)
(br 76
(k 2 2 0xfeb9)
(k 5 13 0x7ba7ccd1fce555c750e2578ee43906688f2509020ab3b4dd2559549286522be8aa313ed7))))))))))
(k 5 23 0x4e5255659506c3f264cd2448ec845d4a4451d557142a324266a045cb94d923a951428523c93)))))))))),
(br 99
(br 96
(k 2 3 0x1154cc43)
(br 177
(k 0 0 0x0)
(br 153
(k 1 1 0x9b)
(br 60
(k 0 0 0x0)
(br 102
(k 4 9 0x9cc55211a5473ac9b50d75)
(k 5 14 0x854d96f51b468995175c54215367490e8f8619e8da3e84375a9693eacc3aa35314747))))))
(br 85
(br 128
(br 154
(k 3 3 0x1f49ea54ad)
(br 170
(k 0 0 0x0)
(br 138
(k 5 11 0x35ca726cb3b02952d2216427498c992bc4d242d130533)
(br 104
(k 2 2 0x12461)
(br 38
(k 0 0 0x0)
(br 84
(k 4 9 0xf74cca32056153c8b54c93)
(k 5 12 0x127a298c610931acd290d0a99902568a72b59b21112a3256c1312af)))))))
(br 83
(k 5 13 0x13d254095724aa12439364cc54439ca3db342f62b55183335ac4d)
(br 153
(k 2 3 0x1414c539)
(br 138
(br 114
(k 3 7 0x15318c9b344af304bd)
(br 154
(k 3 5 0x49a2cad344af)
(br 104
(k 5 19 0x14324c4f51abc993128b18d3151d531a48726cbd204952b509)
(br 149
(k 4 10 0x21deec9a8d53304c9d0d3151c4d)
(br 177
(k 0 0 0x0)
(k 5 19 0x13d3dc35d9ca3049a2d3119c56ce54fa1889518d65c95e2257aa88875adee22f2721134a4d551f))))))
(k 4 11 0xa99461c521498814852af73449b494e550d47)))))
(br 92
(br 81
(br 143
(k 2 2 0x1672cf9d)
(br 135
(k 3 4 0xc52c4d104a85)
(br 163
(k 3 6 0x16f262bd22585214d1)
(br 153
(k 1 1 0x25)
(br 83
(k 3 4 0x22a6b0fd31)
(k 5 12 0xa8bdc7b889264875790a3449a0d64fdbc996296f34513a28f75ec54218c5359ee251ee1d90309))))))
(br 137
(k 4 11 0x4f932a7bdc694cc77a6c99b44d5af4c2d4d1f)
(br 135
(k 4 10 0x14ea8d0cb135d452651f5ac53)
(br 104
(k 1 1 0xb1)
(br 61
(k 4 8 0x14e3391a9993715214af)
(br 170
(k 3 5 0x1152f5353dd33)
(br 153
(k 0 0 0x0)
(br 38
(k 1 1 0x115)
(br 123
(k 1 1 0x63)
(br 143
(k 1 1 0x145)
(k 5 13 0x1128b3952b8a8ada39324fa8b4316f31a2f6434322434ac47d19cb2dcd16b5890b150a630c751)))))))))))
(br 64
(br 176
(br 98
(k 2 2 0x10f20321)
(br 114
(k 2 2 0x51d33)
(br 68
(k 2 2 0x3bd21)
(br 104
(k 0 0 0x0)
(br 153
(k 3 3 0x40490c4cc1)
(k 5 13 0x2023ebdd4752d0f29243a26abb025e9deaad4422e0253d8cc114590aaab286a5ec2525))))))
(br 162
(br 104
(k 2 2 0x39501)
(br 98
(k 4 8 0x1f49b51ca71ed333ac93)
(br 132
(k 3 3 0x184c2c0515)
(br 123
(k 3 4 0x28cad394cd)
(br 137
(k 0 0 0x0)
(br 170
(k 2 2 0x1d315)
(br 153
(k 1 1 0x115)
(k 5 16 0x19cc393731aa2546d638a83154bca1aa68090a54982eb3bc80c9c54edf0f49431c7ce51d347))))))))
(br 153
(k 2 2 0x33515)
(br 169
(br 61
(k 4 8 0x29c9526d013dcd127c93)
(br 143
(k 3 7 0x449170f4bd351b525)
(br 137
(k 4 7 0x544a6bdc77345010bd87)
(k 5 16 0x1167499b15305914bc21d698ab6aa0a9a9a9cb212a48abdd4b544a8a030922b5522ad1))))
(k 5 15 0x1d76735c7d47c95b344dc9cc139480c252f2134b1cac522b13182989156069321)))))
(br 162
(br 114
(k 2 2 0x484d1)
(br 137
(k 5 21 0xb9a7af7625795a46d4e561504cd1de518d3851c47726442a54a0ac2bd2a49b185a0a033323ed1)
(br 84
(k 4 12 0x4f5d6498faa9c04614cd41344a8c8539)
(br 94
(k 0 0 0x0)
(br 104
(k 3 5 0x1ad5e99c5547)
(br 154
(k 4 7 0x28701525395855122a61)
(k 5 16 0x3de930110c931b50f4e44f916539811a4854f56b584776f4c677aea404a37b8b7a2cc3214cc71)))))))
(br 147
(k 2 2 0x11f0aaa3)
(br 143
(k 3 4 0x3447d44d4b)
(br 165
(k 3 4 0x51d134c4b1)
(br 84
(k 4 11 0x4ac854744d651c54149575394cd)
(br 73
(k 5 16 0x1ae56c8477344b0c3c692154726c9090c7d334eb2f4ef)
(br 137
(k 3 4 0x2af212f54d)
(br 169
(k 1 1 0x63)
(br 102
(k 2 2 0x28cef)
(k 5 18 0xbd50cb793e58932b18e274a6a56a620eea350e0253a9e68c545a51687b1434d1c688c6e5))))))))))))))
  ⟩

private theorem certificate :
  ClosedState 0 238 (0x200002000c010000000000000000000000000, 0x134d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x302000c010000000000000000000000000, 0x44d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x2000c010080000000000000000000000, 0x120124d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x1002080c010000000000000000000000000, 0x24d20b0480080000000000000000000000) := by
  rcases cert0 with ⟨s5, s0, s7, s11, s10⟩
  rcases cert1 with ⟨s18, s8, s1, s16⟩
  rcases cert2 with ⟨s6, s13, s12, s3, s9⟩
  rcases cert3 with ⟨s17, s2, s15, s4, s14⟩
  exact ⟨
(br 134
s0
(br 138
(br 91
s1
(br 49
s2
(br 85
s3
(br 61
s4
s5))))
(br 142
s6
s7))),
(br 99
s8
(br 104
s9
(br 114
s10
(br 119
s11
(br 144
s12
s13))))),
(br 157
s14
(br 175
s15
(br 94
s16
s17))),
s18
  ⟩
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro c hr hb s hm fr fb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact conclude certificate.1 hr hb fr fb
  · exact conclude certificate.2.1 hr hb fr fb
  · exact conclude certificate.2.2.1 hr hb fr fb
  · exact conclude certificate.2.2.2 hr hb fr fb

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3.result

import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

-- Credit: @bigdegenenergy
-- The checker adapts Michael Siebert’s merged Green14.W_3_15 certificates.

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4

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
  ClosedState 0 238 (0x42200d000000000000000000000000000, 0xc1d00b0100000000000000000000000000) ∧
  ClosedState 0 238 (0x4002200c010000000000000000000000000, 0x1c5d10b1000000000000000000000000000) ∧
  ClosedState 0 238 (0x4002200d000400000000000000000000000, 0x1c5d00b0000000000000000000000000000) ∧
  ClosedState 0 238 (0x101002280c000000000000000000000000000, 0xc5d00b0000000000000000000000000000) :=
  ⟨
(br 144
(br 122
(br 107
(k 5 20 0x28460906448fa5390b51514af1948f46c950b12bca7609068ddbcafa8c872ad294d4a5)
(br 103
(k 5 11 0x58a2c9b16240a7c8318958a5445b344dacc58a9c94a3e6694aaf0e345)
(br 102
(br 66
(k 0 0 0x0)
(br 68
(k 0 0 0x0)
(br 46
(k 1 1 0xb3)
(br 57
(k 3 4 0x2848323c93)
(br 200
(k 1 1 0xab)
(br 176
(k 4 12 0x27e91a869d92eb11475f27fa720c6d4e4af)
(k 5 13 0x13949c971f4775155323c58a829d8eea28ea3e91d2324737162870a4ce55e8d)))))))
(br 96
(br 143
(k 2 3 0x93a0495)
(br 89
(k 1 1 0x127)
(br 173
(k 4 8 0x7f17653aae97b16b5a7673)
(br 176
(k 2 2 0x2c4a1)
(br 74
(k 4 9 0x2ec9badeab8ab432bd5346c7b)
(br 88
(k 0 0 0x0)
(br 80
(k 2 2 0x9f17673)
(br 87
(k 1 1 0x9f)
(k 5 16 0xaaa7c4f9fc9baf233a4e4baae9ca765da6d3f0ea6322c459764dd0cababe9faa68da0c45aa277)))))))))
(br 88
(k 4 8 0x7b2926cab46c8f116732a695)
(br 43
(k 1 1 0xaf)
(br 160
(k 3 3 0x4d48d15693)
(br 73
(k 4 7 0x8d27cb6a84511142099583)
(br 89
(k 3 6 0x194955148f28433)
(br 34
(k 4 8 0x13ea91f46326c6523473)
(k 5 12 0x1a552ab07f54936449422bb394a895108594fa9439aae32aa25094452916750ab22d1a3493e87)))))))))))
(br 107
(br 100
(br 87
(k 3 4 0x295295256f)
(br 59
(k 3 7 0xb0ac55342d23294bd)
(br 81
(k 1 1 0x95)
(br 88
(k 3 4 0x2927f1e4ab)
(k 5 13 0x85a4e4a912ab18c8a9e4b9a1434a4ec11164290e949425291e9b1839713655e142054e7f)))))
(br 82
(k 5 15 0x1164994f61224ab28caf0abc1c9d1b0ab5b615291fc9b)
(br 102
(k 4 7 0x28c58a6d271f50b21489)
(br 81
(k 0 0 0x0)
(br 80
(k 4 8 0x9f89b94a7c7b1dc9546d6d)
(br 69
(k 4 13 0x4dc711033565d854a4872ad1b42c7726c7f)
(br 68
(k 5 23 0x389569384a358569b94e428732bc8eada36a49513c92ebd26e5ce86951f50b1549b21c7f)
(br 85
(k 1 1 0x97)
(br 67
(k 0 0 0x0)
(br 66
(k 1 1 0x9b)
(br 59
(k 3 6 0x2da34ab2a2b04af)
(br 87
(k 3 3 0x126bd0ca8f)
(br 71
(k 1 1 0x127)
(k 5 20 0x44454d2a2866d535514fd3b16d02ad8ae8da8a2e9065eb04751366517a418fa97102938ea53))))))))))))))
(br 102
(br 68
(k 3 6 0x8f54a4e8dabc77)
(br 89
(br 141
(k 3 4 0x2c5772a49b)
(k 5 14 0x9b0ee33a5ea54fc54ddc7d21455a84572c24da5c4dea29cac45094a58c9c2a4caaf))
(br 147
(k 4 8 0x2822ad623f973648ee2be8aa90cf61)
(br 64
(k 5 13 0x2a4abbd862c889b214e76d1525d48c4fd5359152a546d45)
(br 87
(k 5 9 0x23c32aac2a6ef1b57d4510f614bc47e8a55d5c4ba669b)
(k 4 8 0x1f45890aab192a2aa4971373b56458a766d))))))
(br 147
(br 100
(k 5 14 0x875da043faaca947ca51674fd563e8af870a943a9cbd1e4c108f4955255962b0912af13737)
(br 155
(k 4 11 0xc3a7e86814ecb14d43fa94a94fcbd)
(br 148
(k 5 8 0x2f69b0814d94ab0aec5d99450d234f90b971771f)
(br 94
(k 5 16 0x5845151f44a7e5cd2a4f946598a2a251e5864a23f453ba66af2c2812aa7d15f97)
(br 143
(k 4 8 0xc12e7454d57d4ec7d65c77)
(br 89
(k 3 4 0x2948f2acb1)
(br 84
(k 3 5 0x92de50b20551)
(br 71
(k 1 1 0x7f)
(br 146
(k 1 1 0xa5)
(br 80
(k 1 1 0xbb)
(br 88
(k 2 2 0x286ab)
(k 5 25 0x306aa4489e468bad392aa28a2208622187633a044d9e587103511826928c7d266cb8faaf21d8b))))))))))))
(br 203
(k 0 0 0x0)
(br 194
(k 5 15 0xc12550b4cd5b15c8747d3f5bc9723c54a8c64abcb3)
(br 67
(br 77
(k 3 7 0x5dcfccf2ad1b56525)
(k 5 19 0x11b1f42c712151556d5128c81236a9b99514f88f2988bb09612bd9e9dd14b1))
(br 157
(br 89
(k 3 4 0x47caf26ca9)
(br 79
(k 2 2 0x4a49b)
(br 81
(k 2 2 0x16114ec9)
(br 82
(k 4 11 0x1122f335b0af53f55cb114c9b42c97)
(br 155
(k 0 0 0x0)
(br 171
(k 0 0 0x0)
(k 5 17 0xaf873a490a5091e9a9129297ab791aa756d1f11e6490a60b6ec9dcc54cfc2cebd578c64091667)))))))
(br 82
(br 75
(k 2 2 0x13ebd)
(br 171
(k 4 7 0x11f20cab26d0b192a726ebd)
(br 155
(k 4 8 0x605352a55b47c7726cb3)
(br 103
(k 3 3 0x584b3cfd1f)
(br 89
(k 2 3 0xa95dc9b)
(k 5 16 0x292af97a8685b3e4d63f6728c9f57cb094e584ef7717354e1cb092cb3ac2731295daf29b))))))
(br 103
(k 3 4 0x4f92abd23ea9)
(br 143
(k 3 6 0x5052f2ad35254c9)
(k 5 15 0x8924c49a6d61136c997a969ad9c4fc8c4715c9792f5ea9ca4a5caa8c997a8757))))))))))))
(br 94
(br 107
(br 169
(k 4 13 0xa7292a2cbcb127f2523d435650b27c974ed37)
(br 75
(k 2 2 0x12529345)
(br 159
(br 88
(k 2 2 0x304af)
(br 76
(k 0 0 0x0)
(br 64
(k 2 2 0x20c91)
(k 5 15 0x1614952328f451dc55a7c8b1273726f5b11f6f093cd5494455621ab6a28d2a38ee628c71b13ea5))))
(br 136
(k 1 1 0x11b)
(br 146
(k 3 3 0x10a1052327)
(br 133
(k 5 16 0x49d471e47d5bc651dc994ecb12954b44d2f54489)
(br 73
(k 2 2 0x15723)
(br 69
(k 1 1 0x11b)
(br 137
(k 1 1 0x145)
(k 5 16 0x9f91d14992c4a50af8aaac8f5f56f3373726b5152c24692a08ee9395f1b2cf3b29646d4f2f))))))))))
(br 137
(br 159
(br 82
(k 1 1 0x69)
(br 50
(k 5 15 0x15f5159c6924cbb254b32a4a8c94974dd355b541)
(br 160
(k 4 8 0xb0c44b349c48d64891a457ab735)
(br 87
(k 3 3 0x166572a28f)
(k 5 16 0x49c970ae97a16a9a3667a22469dc1d29e2f0ee9ea2ab114c891594896249906a911e69)))))
(br 75
(k 1 1 0x135)
(br 136
(k 1 1 0x153)
(br 82
(k 0 0 0x0)
(br 62
(k 1 1 0x13b)
(br 141
(k 4 9 0xe6a8a5f275848953d8724b67)
(k 5 16 0x1dc4d5225d8b34aa5e5468aa19523494529eb0cd55e44c9ccf5c56f26b53)))))))
(br 87
(br 136
(k 5 24 0x16d6cd8333da55a515bb9dd5f1cd5d5bd3b52d874d439a5d5955d6149523112ab)
(br 146
(k 4 13 0x46d3f574acddca7315434bd7d5bc9752553)
(br 141
(br 138
(k 3 6 0x283611f5a91c567)
(k 5 15 0x4f4236aa97aca8fd154f2c454ad69ad24a4a9c8fa93532936313d93d042ea8238e9ca8a9f97))
(br 50
(k 4 10 0x27a26589a2d446114ec10e36958493d04a5)
(br 147
(k 5 9 0xb0935a7d14c12c4b095741122586a37d22a918ce3b8b641892892838b)
(k 5 12 0x2ae8a3991a29d519a98b1f29f4352c4ce2a9aceca89572314f61))))))
(br 136
(k 1 1 0x153)
(br 169
(k 3 4 0x6454342d81)
(br 147
(br 50
(k 0 0 0x0)
(br 23
(k 0 0 0x0)
(br 14
(k 0 0 0x0)
(br 83
(k 1 1 0x177)
(br 72
(br 81
(k 2 2 0x58545)
(k 5 13 0x2c682a8a6eb31ac6f1668f2a4730c1a29259ba7c1be7e506f6598d653ece4faac5590689))
(k 0 0 0x0))))))
(k 4 7 0x48d3326b1f3149f42d25)))))))
(br 89
(br 159
(br 75
(k 4 13 0x2a4a0c95354f49b5647d20d154a4af2649f)
(br 147
(br 85
(k 4 11 0x26c19506cd23cb16c443254a7aa437a64a5)
(br 102
(k 3 7 0x9ca82b15653545545)
(br 82
(k 2 2 0x49539)
(br 143
(k 1 1 0xc5)
(k 5 15 0xee914d462ab2929474714640aec8f514204bb4564692a8a17906b291e4da7c4dca443236af)))))
(br 155
(br 79
(k 0 0 0x0)
(k 5 14 0x8dd451f5244cb156528a7d56c4e626a2a829aaa6adac6cd1223154a58aec62b04cba6c4dc9529))
(br 43
(k 2 2 0x31535)
(br 59
(br 98
(k 2 2 0x56d29)
(k 5 15 0x9d4d551162bbc6cadaa4bbdf48f54d290d22cecd67d14ada2691a3ea50e20daeeaf27c38b0499))
(br 96
(k 2 3 0x33cbd23)
(br 56
(k 4 14 0x6799a299026753c8f26d770ceab27d53264b1)
(br 88
(k 1 1 0xa9)
(br 79
(k 0 0 0x0)
(br 169
(k 0 0 0x0)
(br 51
(br 151
(k 4 13 0x1028da7a94d9d451026f2ad5b265234ed77)
(k 5 10 0x4cd442648162a46a29a4bb33d3524a5599e5162741))
(k 1 1 0x12f))))))))))))
(br 154
(br 75
(k 1 1 0x125)
(br 76
(k 3 5 0xa8a451b29539)
(br 103
(k 3 6 0x1536251f4bc4dc6d37)
(br 83
(k 3 6 0x127048a7e4e8db14f5)
(br 102
(br 169
(k 1 1 0x77)
(br 43
(k 5 19 0x4ed3d5f52c8b4dc6f1eda3554511d479205132bd3b66c77)
(k 5 10 0x9ba3c6d3b05162739b3a9692cbd3748c52a468aa3e28ab327)))
(k 5 12 0x19c499024a5472958b6715c89cdd2325f271276295e52a8a9f142a3c54ab))))))
(br 147
(k 0 0 0x0)
(br 174
(k 4 8 0x4ec91b35155054b4bd1f26f13)
(br 141
(br 83
(k 1 1 0xc5)
(br 43
(k 1 1 0x147)
(br 96
(k 1 1 0x51)
(br 76
(k 0 0 0x0)
(br 137
(k 2 2 0xf767)
(br 87
(k 1 1 0x77)
(k 5 16 0x11c770bc51a4877b38ce3fa6c9d2544e537495553d451204855169294aa43faed771c4a7adac5)))))))
(k 5 14 0x1375148f4a454a2a4dd515b54531f2f5ed6f2055f5dd2589d4d1f))))))
(br 88
(br 136
(k 1 1 0x13b)
(br 74
(k 5 17 0x8dadea3a66a4cfd0b4553d5355347cf535c994ecc1)
(br 96
(k 0 0 0x0)
(br 107
(k 0 0 0x0)
(br 138
(k 0 0 0x0)
(br 83
(k 1 1 0x13b)
(br 80
(k 1 1 0x16d)
(br 84
(br 122
(k 3 4 0x13f08f26e4abb)
(br 93
(k 4 9 0x226a089b3695694a66baa933f)
(br 79
(k 0 0 0x0)
(br 148
(k 2 3 0x57cfd27)
(br 160
(k 3 6 0x11f33c8dd1d2744c59)
(k 5 11 0x4ec44d9e4e91351ce4ab15146d9b33147325774dd7344e4b535b42be934f27327))))))
(k 2 2 0x2dabb)))))))))
(br 154
(br 84
(br 160
(k 4 8 0x4dd1b19b2705157d1493d3c579045d96549)
(br 100
(br 72
(k 4 9 0x1532275b51d2747cce9c46942d25)
(br 82
(k 0 0 0x0)
(br 67
(k 4 7 0x2729d2546d1dc9ccbd27)
(br 52
(k 1 1 0x81)
(k 5 17 0x19a712bd372a35329c292649d2b26d137290cb492a259102611049522666a769b92a9394ea1)))))
(br 102
(k 4 12 0x6933ca52a2ab42c8d524a9a36a14dc91204a3)
(br 64
(k 5 15 0x2532544ccf46cab2675153cf5685455c4991c549)
(k 5 14 0x18a5115693a76a78ba4393aa11a47a984499c453a6462a94309395092299a6e47a362ed4acf)))))
(br 102
(k 0 0 0x0)
(br 76
(k 2 3 0x27daec5)
(br 85
(k 5 20 0xcad71d47f1848d1c4a14f527685295444aabc5093ef550429d844aa049d2229b)
(br 100
(k 4 7 0x1ed2f1775342d4f1c545)
(br 78
(k 5 17 0x9505152a222555e4694251857a7d2685a3e4da26c53d54546c8b)
(br 162
(k 2 2 0x47ccf)
(br 103
(k 3 4 0x26ef553ca7)
(br 141
(k 3 6 0x11526ea4a952735d41)
(br 73
(k 4 10 0x584bb21c9751d574bd1329d37)
(br 71
(k 2 3 0x92a2b27)
(br 50
(k 0 0 0x0)
(br 69
(k 3 7 0x8aced373d4af47d13)
(k 5 13 0xbb13f2529baec4dd7657176874564e4fdaea98999764ba77295789ca85ea4dd2a9f))))))))))))))
(br 159
(br 82
(k 5 16 0xa2a724f8d2a947c8d49d3d42c40d65290914fb1448b3457c44a1)
(br 103
(k 5 15 0x2eeafa2ace46e9227e724bab253e522be82a90af25c9ba2a6e9ca5f5724b473d483)
(br 81
(k 5 20 0x9ba16c94552923499156955048b4f49d5844a552c53d45735c4eabc57c4497)
(br 107
(k 4 8 0x1294dc9d26d5b20460a4a88a4cab)
(br 122
(k 3 5 0x1512348124a66a8541)
(br 73
(k 5 22 0x4a552af4945f5653723c5918c8b19a870a9b3aec89a04439dc89a5491d5d470cb3b15ca0a5cc1)
(br 157
(k 3 5 0x26c43aa46351d57)
(br 69
(k 5 17 0x3268abb5bd375050b14c9d2ac85a6ecd15c972551151cc1)
(br 137
(k 4 12 0xa11c49d64b2e9b2048342c9723541)
(br 102
(k 4 13 0x9b11e30ab248b2457a1c631ac812348931497)
(br 62
(k 5 16 0x9f40a6ea9a363291ac52854755d49272c9040aed92358be4693ab0d1457a5497)
(br 100
(k 3 4 0x53d1f12997c9d0b)
(br 77
(k 4 9 0x93aeca94953746cab2349d)
(k 5 16 0x23cc5246194a1a7d3d4946753e32c8d763193a4189f85a8f2755c9925c5f))))))))))))))
(br 133
(k 1 1 0x13b)
(br 160
(k 1 1 0x13b)
(br 122
(k 5 19 0xa594b3921d771147b55d4f59559265434ed2f4a53348c81)
(br 157
(k 1 1 0x125)
(br 82
(k 4 15 0x4bd92a191a4baae9b976b9d155926c9f49529)
(k 5 20 0x1450f66686e31aee468cd3291e4d90a91064c6d9aa150c32c9491cdc8da04a7d64c527d29)))))))))))),
(br 114
(br 87
(br 148
(k 5 16 0x4ac51c8d2758d910ab135649d2268516333494c14853116260aa64491a99cfc99)
(br 152
(k 4 13 0x5c9064dadc7323ca769d351dd2719c93)
(br 144
(k 4 11 0x26d6f5c4876244daad3554c47a3477172b7)
(br 137
(k 2 2 0x1dc87)
(br 164
(k 4 10 0xc52f4734d4ab2dc8d23cabc9d33)
(br 174
(k 2 2 0x9d2b6b9)
(br 31
(k 4 6 0x2249aa46a0b32b926727)
(k 5 16 0x4e44894e56d469f956551629d19c771125d29f2723c66cf45ca4e338ef731568714f69))))))))
(br 102
(br 59
(k 2 2 0x136b7)
(br 52
(k 5 15 0x52490a85391e4953051b1d48d1569d47d3b1c455ae489)
(br 169
(k 4 6 0x26d3b1367f2727523c89)
(br 45
(k 3 4 0x264a326c8f)
(br 91
(k 3 7 0x98a748146d2b20cb9)
(k 5 13 0x284b92163faac5c9577759c9b2ca8599c4eadf1f11c4cc9c5ccec50b051b))))))
(br 92
(br 85
(k 5 15 0x4ac2aa8e8911f4f194690cc612ec6b19ca721c35a6c4091eb1)
(br 41
(k 5 22 0x1211ac8534a8e05886918ae368be8b22458a84bd0cf131cd5b1ec832448f)
(br 173
(k 5 18 0x9d838a8c764eaca9a8d250a1c8357d5323c5550d0b29eb7112a7)
(br 72
(k 0 0 0x0)
(br 137
(k 3 5 0x484a3216a14ec57)
(br 172
(k 5 16 0x1044293b214d250a6c4d9cd2b1b4831ec50a3cbd264a728c89)
(k 5 15 0xa711f538f46929ea1214990b148676a4a663694e5e9325088742906b723e90a8cbaa4331)))))))
(br 183
(k 4 15 0x428d23da7b3b1b47f485491cc8f4fd1f2f4a3)
(br 137
(k 3 3 0x2435327329)
(br 81
(k 2 2 0x1029b)
(br 169
(k 5 14 0x16f33142814a49d4fd1b1215b93a348de949169f90eadcec7347cbd)
(br 72
(br 157
(k 0 0 0x0)
(br 59
(k 0 0 0x0)
(br 78
(k 1 1 0xab)
(br 71
(k 4 10 0xa790aac952c4875647118d1f)
(br 64
(k 1 1 0x11b)
(br 88
(k 1 1 0x127)
(br 98
(k 0 0 0x0)
(br 96
(k 4 13 0x539125d1ac9353c9918d1f284411e495)
(k 5 15 0x2145397d44974411c46b53c87254932651f12aa123479)))))))))
(br 83
(k 4 12 0x11f51d8519d0b50d334ed2924c4ee52409dcbd)
(br 94
(k 0 0 0x0)
(br 157
(k 3 4 0x98ca4c125327)
(k 5 14 0x51c2acfe4da42ab8a1be8a1ac941a18b72724ea4ca44d9275d92a771631f23693))))))))))))
(br 94
(br 144
(br 92
(k 5 17 0x2346b16949d49a08adac8f633a4a5dcf2a75f49124e85aaca126a93a8c46b3c5b9472b)
(br 149
(k 4 10 0x29c5720d6b33d23234a32bd53)
(br 203
(k 4 9 0x5529c6748ca32dcd742d27)
(br 185
(k 5 15 0x5daad6747d3f48c8f2b4a32bc858e4559556f44c8d)
(br 64
(k 2 3 0x6923d53)
(br 59
(k 2 2 0xaf15ead)
(br 137
(k 2 2 0x7311327)
(br 169
(k 1 1 0x8f)
(br 183
(k 2 2 0x35d0b)
(k 5 16 0xc4a7a2353b4cd311555f2729c532dcc0943a0926b8a6a57ab699ab25b8f291a7631a7ed7))))))))))
(br 160
(br 137
(k 5 11 0x13554caf47c264ad2256eb92b32724e8f0771b07557b5cabace9326b43)
(br 169
(k 2 3 0x2be633d)
(br 59
(k 1 1 0xaf)
(br 74
(k 4 8 0x5148914ca726442ab44928ac1)
(k 5 21 0x2eab96253f1cd4319d334eca7c9d4962d5d29c0af595cab45d14c8927a9fdbc2ec6c35aded7)))))
(br 169
(k 5 15 0xd8959678ea4ab36998c6a7cc4a1d1d83226b915f7515f67262b7)
(br 137
(k 2 2 0x13d24f45)
(br 141
(k 3 5 0x1a41266b3d5dcb9)
(k 5 12 0x74534894e1795a1238b30692b295eab0754ad0b51ae4858730a348aac39abd31a497345))))))
(br 144
(br 69
(br 147
(br 148
(k 3 3 0x524c0abd3b)
(br 92
(k 5 18 0x1594ec2eee629aaea195eae8e6cb857e655a4d94341283232b2b12fb452828d2eb35)
(br 88
(k 1 1 0x123)
(br 58
(k 1 1 0x12b)
(br 51
(k 4 9 0x2ee7a32aac8d1dd3b26cb7)
(k 5 13 0x1734d4b3abe566e657a3e4fe7642efa566825655a2b66a46d144eca38b))))))
(br 143
(k 5 10 0x17b44c5595f5362d2b0b757ceca29265594248d4457a265ca343c9fc8f)
(br 80
(k 5 11 0xaf252a324ca72ed6f216ab48c5daa653a347f2be8f)
(br 73
(k 4 7 0xbb0feab4ec8113fa2ab446e2d29)
(br 171
(br 145
(k 3 4 0xcd11aaf4d513)
(br 85
(k 2 2 0x256d7)
(br 59
(k 3 5 0x2b273263351fc8d)
(br 164
(k 2 2 0xb910b0b)
(br 64
(k 3 4 0xc1112ad13653912b9)
(br 43
(k 1 1 0xaf)
(br 183
(k 2 2 0x1452a6a7)
(br 63
(k 0 0 0x0)
(br 107
(k 3 4 0x2e5434fc69)
(k 5 10 0x4c4a2c4d2b4d4429470b0212e7025dd593ca7e2de264af364c4b7530734d9768996e51))))))))))
(br 183
(k 4 12 0x48c9fb12a9aef3b1fd411af0b44d2916d67)
(br 189
(k 1 1 0x123)
(br 179
(k 4 10 0x10b54d139dd7cbb2ac94d259315f73)
(k 5 14 0x187276ad226c7e14c3ead3d1732b5cc39cfcab19d291768765c8595ed7)))))))))
(br 87
(k 0 0 0x0)
(br 148
(k 5 18 0x30489dd8b79daa69b10467735855bc9356d2b0fed72e495ab513)
(br 64
(br 96
(k 5 9 0x55cd749cad11257e769995398a6ccd1269390aab19b1f17713)
(br 159
(k 5 13 0x1272a654cee9b50d3510aad23457156a2b5c92aee42d5a2a9565891aa31466b95693156671376f)
(br 168
(br 164
(k 1 1 0x125)
(br 157
(k 4 10 0x632af1354d2b49d4347d6d2459d)
(k 5 13 0xada5620ea71f2daaaa8ac8935cea835712295e14a0dbc5099c2ba4c24e8b2312743)))
(k 5 14 0x1e49da6c3ceacbb28d71225415f54524ca1153c3dbcab))))
(br 60
(k 1 1 0x9b)
(br 71
(k 3 4 0x5698c31c9c7f)
(k 5 11 0x519766694e29d826b8675053547d6f4512b9fa1693aac4996e9a942a9ade4698289a7775)))))))
(br 149
(br 74
(br 81
(k 4 9 0x14238d948d205492444ec2c79)
(br 86
(k 3 4 0x851dc66d151b)
(br 103
(k 3 6 0xcd13b4f51b5bab331)
(br 152
(k 5 7 0x10b157652ea668f3352733b0b7668d25890b532a759)
(k 5 12 0x14f317475bc81305235650b1373b54cac9656093ab3d145256ecd)))))
(br 148
(br 87
(k 4 12 0x224b11ed5350c9b46d315a4cf21ca7)
(k 5 10 0xa3942b9146d710b3b10f3f27635485ac8fe53b06791367730450a1639af69896e3f8eeb1))
(br 152
(br 172
(k 4 9 0x5f49fcec6ad1d3562c7f54d5717279)
(br 169
(k 4 10 0x15ea7eb5bb6c55d5554529cd5)
(k 5 12 0x4d4cd18b9daaeafe6c28e7ed516347337450af66d0cab9e4b8cf51b)))
(br 159
(k 5 14 0x5ee4e24e653b514af5bd671dca3b3ca3b5cc2df51b)
(br 80
(k 2 2 0x17310349)
(br 164
(k 5 8 0x732a6812cab946c5956e53a36b128a516a2a314e21546d52b247eaa2255eab)
(k 5 15 0x2b22e4ab589aea7adaa2e15350f2399aa4d9569123e632cf993048f8f37129f1b)))))))
(br 152
(br 172
(k 2 2 0x53d3f)
(k 5 13 0x26c4ea369eadd495d48f126a72849ea86a7a92a2aa64daeaab0e2911366f68aa311338aeabb))
(br 93
(k 3 4 0x4e5411ad89)
(br 172
(k 4 10 0xcd28cb75d48fa92ab4e4512a69128571)
(k 5 11 0x264348e25059a4eadc2853a518e63c89b48a7f3923cb591e50a7229aac11f35d1526ad)))))))),
(br 107
(br 85
(br 144
(k 4 7 0x49d355050b25c9aa2d2b)
(br 133
(k 2 3 0x4add567)
(br 56
(k 3 4 0x12b2351d31)
(br 154
(k 3 4 0xad05dbecf481)
(br 69
(k 0 0 0x0)
(br 70
(k 4 9 0x53c8949c48cf54559cad2152b)
(k 5 11 0x245334acc091b2fb27a0ae250662506c33d0752eabc91a7a1795a49ac4a4ad497)))))))
(br 87
(br 157
(k 3 4 0x22d5b5bc93)
(br 183
(k 3 6 0x28a5d56525484c5)
(br 69
(k 3 3 0x27eb927f1b)
(br 145
(k 4 12 0x514c15852b1d5252444ac6c792c43bc853f)
(k 5 15 0x5f5647512a8dab2588f649a869fd04a0a3c1ee8249d847924e99c849a95ab912b2b)))))
(br 79
(k 5 11 0x27aa0a6290d1445dd45a9173f4b4859e4908729aae417616b1)
(br 167
(k 0 0 0x0)
(br 86
(k 4 7 0x23c47d04a391ab92c4a2a4c692831b)
(br 59
(k 1 1 0x81)
(br 72
(k 1 1 0x93)
(br 144
(k 4 11 0x31a4693b5aa72c56f55d3f1c50b)
(br 41
(k 2 2 0x4d50b)
(br 137
(k 1 1 0x135)
(br 92
(k 4 12 0x1313ca9d235f4714d5412148323c89)
(k 5 13 0x584b1077c6d259eab24996950512b095958aea9893d5051ea7))))))))))))
(br 137
(br 103
(k 4 8 0x2c696a6273172972cc9ad651b)
(br 147
(br 133
(k 2 3 0x9551521)
(br 120
(k 3 4 0x27f411aca3)
(br 81
(k 3 3 0x514af28ab9)
(k 5 20 0x184e6c09129fabc7130456cc46323e832c496ab2b32832150c59a047d26ab948c6b))))
(br 98
(k 1 1 0xaf)
(br 161
(k 3 6 0x5757a5a409e357)
(br 59
(k 5 14 0xb0d9c47d4d1b4c456a475717c42d76f126477a627d11e6926a8d9deaf27e972ceb3)
(k 5 14 0xef21655d314fdde479e2408ef598af9ea5c892ec90d7d4f))))))
(br 87
(br 147
(br 154
(k 5 12 0x4f5214ac519494a983b3a7690a7a53bc490ae446ab51b33a56a423d91a4c891b0a6345)
(br 141
(k 1 1 0x149)
(br 100
(k 3 5 0x914c4792b53b)
(br 92
(k 3 5 0x484a70f2a32c48f)
(br 71
(k 4 10 0x4853350d4f57d49584ab3bd8f)
(br 88
(k 1 1 0xa7)
(br 60
(k 0 0 0x0)
(br 176
(k 3 4 0xa3071519e345)
(br 81
(k 4 8 0xab514732831f4ad3f65ca7)
(k 5 11 0x48c46c844881d608ea3895a9515ca0a92f112a55e24a2d94a09e2496433b))))))))))
(br 75
(k 4 9 0x99a55252c4a0cc52b22d211633b)
(br 83
(k 5 12 0x4f4c528ab0a3462a4258d642e682ef282a9a7664aeeb29264c96254e67312cf1b)
(br 171
(br 119
(k 3 6 0x156952c4a324cb9)
(k 5 16 0x1890ee12c8d2a65739a7e969273553c28c573b4cc48ae4b11274326695aac4d6621ce775f))
(br 92
(k 0 0 0x0)
(br 71
(k 1 1 0x5d)
(br 152
(k 1 1 0x159)
(br 157
(k 4 10 0x53d1f5053f58c894ccb316c7b)
(k 5 14 0xf14848fd040e7411c52a265463ca7e4896246cb1b0b0e908afa6b4f4ade277)))))))))
(br 92
(br 88
(k 5 10 0x12b46d3b28e8d29f0b2cc51c9c56a56a727c22d4f23)
(br 167
(k 4 7 0xbcab146ad27c672248d)
(br 41
(k 2 3 0xab27cb3)
(br 85
(k 4 10 0x13525ca358c15d23518e6a1b0f2746c671472b)
(br 89
(k 3 4 0x48527256cea8c4f)
(br 103
(k 3 3 0x3ca9c568f297)
(br 81
(k 5 13 0x2b6411cd275d4751e59d2147d4c53b0e2ce8de4f8eaad)
(k 5 17 0x29cf2ad24e8915aef47d1b2b2854fc48512670a73cddc62d5d4715a8d244a393e971e2516432b))))))))
(br 162
(k 5 17 0x4fd3ec391327584ad13f46e4e56a7a2fac2ab4953b24ccf2ceaca8c93d5c9758c8b)
(br 141
(k 5 15 0x4f4b4d1d5b57c751dccf53d7154c9322d915d567)
(br 183
(k 0 0 0x0)
(br 157
(k 4 8 0xb327d2754c93cf489204c1)
(br 81
(k 5 13 0x8f09fd858b0ed751d4aa4992eab1cc8b04c9e66af1)
(br 64
(k 3 3 0x304f112aab)
(br 179
(k 4 10 0x6730478b173d264b12cd871570b58479)
(br 89
(k 5 12 0x4d43c87758982254ce4f9595d8fb273152354c93)
(br 86
(k 4 8 0x27a19b36abcc4932ac97)
(br 76
(k 1 1 0x127)
(br 79
(k 4 10 0x58a5627f939ea1660c9d531577724c8b)
(k 5 16 0x9ed1cb11cc7d104312891e2951ce7a628fac38ab2251e208f32711e771de9733c93)))))))))))))))),
(br 107
(br 100
(br 137
(k 4 8 0x29512af16e932155742c95)
(br 133
(k 2 2 0x5bd29)
(k 5 12 0x1565bcdc6ca3cb92bab3ca4735eca6c8c4f55f3f15e53c6cb79939daae9b891558fe42a7f5b)))
(br 73
(k 1 1 0x137)
(br 91
(k 5 20 0x4549bab29ca4a4aa2abdac4a542d774a567136b0a533b56c94a7b232af1326f1b20c94a16ab)
(br 133
(k 5 21 0xa527eeb3b2b3151cd551234121c52d6c8f4a4952d483575254b5354f49b)
(br 82
(k 5 19 0x53ab6d910c61214665732b25477224a126cab20d1d2bc7f4f491)
(br 67
(k 2 2 0xb127eb9)
(br 138
(k 5 16 0x3aab2c1ae51d5c5774a47f4955b4f458b4d3550567)
(br 80
(k 1 1 0xb1)
(br 158
(k 3 5 0x27c0ed1b58a52c1)
(k 5 16 0xb0b64831fc9b09f58b0458a24565376caac95ca455a1458a552d4753524525))))))))))
(br 85
(br 100
(k 0 0 0x0)
(br 92
(br 154
(k 0 0 0x0)
(br 66
(k 0 0 0x0)
(br 82
(k 1 1 0x159)
(k 5 20 0x22a2823ac55376c8b1ba9a24aebaa49423e8ba55e9a8ed643aa449ba3657aec8d13e85ad465))))
(k 1 1 0x87)))
(br 142
(k 5 14 0x173572bcbb57c7f2551b3665dcdd6744d23454b3)
(br 93
(k 5 12 0x1415b9b31355cb0c2d6f049c6cb9899cc5bca48f29d37)
(br 105
(k 5 21 0x23e449a2528c2b14dd25544914b5354548f4f49f24c5cad47f46cc1)
(br 155
(k 4 11 0x13ed92848f94ad11b32d324914d4931fd25)
(br 64
(k 5 15 0x2c46ccac83524b7455254b5351833b254a1244931831b)
(br 137
(br 89
(k 1 1 0x9f)
(br 79
(k 3 3 0x34460ca48f)
(br 71
(k 2 2 0x296c9)
(br 81
(k 2 3 0x52ae4b7)
(br 92
(k 4 9 0xa6b455b574d92d473244c1)
(k 5 17 0x97585354b54148d3b52d3d2d420e52195269ea46b716e57192732a35f15e9b5bd57))))))
(br 141
(k 0 0 0x0)
(br 172
(k 5 18 0x25c8752ca514b3b30b5d6c89c9e56e488449d5822cd6ab927e9d9cd2d1b29da3c9325525)
(br 171
(k 2 2 0x29d0b)
(br 71
(k 5 21 0xa75bd5ea886e238ce42b2453ac45325d2d26c77254b53453f27cb3)
(br 77
(k 3 5 0x60a5696a4b6f)
(br 72
(k 0 0 0x0)
(br 91
(k 4 15 0xc14a5613452d4f55b52ca124d25254a52d55f)
(k 5 15 0x5cac258a7f5b524b54ad2d4953d172d12549314a2bd3594aa242a4a4a982c9))))))))))))))))
  ⟩

set_option maxHeartbeats 0 in
private theorem cert1 :
  ClosedState 0 238 (0x101002200c000000000000000000000000000, 0x80c5d08b0000000000000000000000000000) ∧
  ClosedState 0 238 (0x4002200d000000000000000000000000000, 0x1c5d00b0000400000000000000000000000) ∧
  ClosedState 0 238 (0x181002200c000000000000000000000000000, 0xc5d08b0000000000000000000000000000) :=
  ⟨
(br 155
(br 105
(br 168
(br 102
(k 1 1 0xb9)
(br 92
(k 3 4 0x224812f4b5)
(k 5 15 0x29cd72aab14948f26c8d4ec7a97a4da7696ad496a053516b292b2305eab6adc5eb3c5e93ebb)))
(br 148
(br 96
(k 2 2 0x35cb9)
(br 93
(k 1 1 0x189)
(k 5 17 0x5aa8489524cf6056d1dc9b5548b14af130ab91aeb154c347167a96ee6a66529429d9e3591632d)))
(br 64
(k 5 16 0x162694ec792f57d284474d32d16abb635414d499962b9554aaa2549)
(br 102
(k 2 2 0x4f533)
(br 92
(k 2 2 0x1a35b)
(br 93
(k 4 6 0x1ac398d65ebd43ba7e5ec6ca5)
(br 104
(k 4 8 0xf51eb39565792258956d35)
(br 122
(k 5 18 0x5accc971fc9b194c1182a716469124539cc24a95832348b2dd1b)
(br 59
(k 2 2 0x19f1d)
(br 158
(k 5 13 0x54c4fab6ab8c73b14f1d4fcbbccc58a2cabab6cf5b45bce46d)
(k 4 11 0xd2564f2b4a7248912a4a4b334d555)))))))))))
(br 154
(br 142
(k 0 0 0x0)
(br 102
(k 4 8 0x2f36d2cd3b24cf55a4b7)
(br 107
(k 4 6 0x1fc5ecf49dca5133d491)
(br 83
(k 4 11 0x413d4f11a5533249b1f5412ec3670ab9)
(br 100
(k 3 5 0x4f576a897273)
(br 122
(k 3 6 0x4a9e5292045519eb9)
(k 5 19 0x52a7eab8aea08e64fa96adb65295447d3c46cada5eae4b7244ab0afde58756d3e27d72cf)))))))
(br 91
(br 103
(br 90
(k 1 1 0xcd)
(br 156
(k 3 6 0x26c8b46d4b61d5b)
(k 5 20 0xac8d12947761d2956d4b9db2e7a89ba88bb2f97289113131929308b7ac8c7f246cd246b3)))
(br 148
(k 5 14 0x1a11536d5aeacd54f14ec8d4f4a4e2468bd5332ecc9)
(br 157
(k 3 6 0x7a8c12ccca78972b1)
(br 173
(k 4 7 0x1332b3511a4bb2946bb34b9)
(br 47
(k 5 15 0x29ea258bd4b348c5ddb4a51f4a9b5d59334b9204476db33)
(br 122
(k 4 10 0x35c9ea2655b044db449e92cbaa85694e4b9)
(br 146
(k 4 7 0x13e35eb2b7a966497751)
(br 172
(k 4 9 0xd7304a1224b9544d144ccd)
(br 92
(k 2 2 0x334d7)
(br 93
(k 3 3 0x3247d2a733)
(br 83
(k 5 13 0x60a3a3ead29c902474bd99b5d9718234db4a127ac91aea5)
(k 5 11 0x1f44b22cd11a40fb1dbaccc8daaaa9a2640aa29b102cd1513367a85116a51632d))))))))))))
(br 168
(br 77
(br 100
(k 2 2 0x4f555)
(br 102
(k 1 1 0x1bd)
(br 107
(k 2 2 0x1f4b1)
(br 90
(k 3 5 0x1133d4a322525)
(br 146
(k 2 3 0x67976b9)
(k 5 16 0x2e4513659e9f1548124cb319c7d564ab2149d84f9725097451102937a95646b0462e772d))))))
(br 146
(k 5 14 0x5dccd1dc3cbd4a7234892acb317abb19ea5a56a9946559ae33d12589776c96653ae4c9)
(br 102
(k 2 2 0xcf16b2d)
(br 172
(k 4 14 0x7d899fd7728cab35d3b364912ccbd2e4b5)
(br 107
(k 4 10 0xb6a7cf54ed7723ca32e4ab162bd)
(k 5 16 0xf50fe6096a5ea25551eb292356d4b4b32527d11b4907db6b64c92aa5e956609926c946598ceb9))))))
(br 150
(k 4 8 0x15319f3b4f5332acd7474cd)
(br 175
(br 63
(br 141
(k 0 0 0x0)
(br 146
(k 0 0 0x0)
(br 102
(k 2 2 0x54cc1)
(br 100
(k 0 0 0x0)
(br 89
(k 1 1 0x113)
(br 108
(k 4 10 0x1273d27ca72adab56ccf5652b)
(br 173
(k 4 9 0x68aaa5d8d640bd47933ca5)
(br 170
(k 1 1 0x175)
(br 107
(k 1 1 0x81)
(br 69
(k 1 1 0x11d)
(k 5 14 0xe62a69f9e91a55ad62eda2c11594f9a24786b5dac2b4af39f2828116313182792945daeacf)))))))))))
(br 173
(k 2 3 0xf51e53b)
(br 146
(k 4 12 0x33ede9eaa65a93f3b4ccd72f4bb102f5)
(br 141
(k 3 5 0xbcada9ccccd9)
(br 64
(k 4 12 0x896353b1c553585495e5554fcabb64b5)
(br 153
(k 5 13 0x9b60a7a9f324a32eccd126d133cbd1aed90f271)
(br 158
(br 122
(k 4 13 0xc12729f1b477154a32945db44cf334bd1c53f)
(br 102
(k 2 2 0x14ab1)
(br 56
(k 3 4 0x33cd9244bd)
(br 107
(k 1 1 0xc1)
(k 5 12 0x29d829b5c4bd54c2ec8d30492ba96a3188d23d63132a62d676cc982b6957b5182624cf4dc7539)))))
(k 3 6 0x4743cbd59e60aa69b))))))))
(br 195
(k 1 1 0xf5)
(br 108
(k 5 14 0x15554c46d5d4b584aa9fc714cd9946cd756ccd11b85)
(br 170
(k 3 4 0x6b89b60ca55b)
(br 56
(k 2 3 0x6b99ef5)
(br 148
(k 4 8 0xc10f535d9f6056945ab7ab)
(br 173
(k 2 2 0x334f5)
(br 141
(k 2 3 0x16152d69)
(br 51
(k 4 8 0xb953ad6b48ff4952d59)
(k 5 13 0x24ccf09ddbd36cfaa626e66899ae5edd4c914eac8724f5ea428ea5ca96c127aba89b22cd6bb)))))))))))))))
(br 159
(br 122
(br 93
(k 4 9 0x664ef1b5bd291cd7b4d523)
(br 154
(k 3 5 0x99aae3cb3d29)
(br 148
(k 4 12 0xa4949a8912a5b0e52966adb3c8d35cd1)
(br 169
(k 3 3 0xaf1aeb127a9b)
(br 158
(k 2 2 0x1131631b)
(br 141
(k 1 1 0xb1)
(br 105
(k 3 6 0x815dc732c33b344c1)
(br 92
(k 5 15 0x102cf344692949f304750ec26ea2ada1cbd234250838a936672af5f)
(k 4 7 0x234b491a59a3c33d1e9b344c1)))))))))
(br 137
(br 107
(k 4 6 0x54c635bcc15dcb0ae6b1)
(br 133
(br 120
(k 2 2 0x36557)
(k 5 24 0x27d2e5191246aaa5357a669a2b924cc9304b12ecaad5cac9026d57c774b44fd4c672aa8f2af3d))
(br 183
(k 3 6 0x9b4092a6897a97)
(br 120
(k 2 2 0x176d9)
(br 88
(k 4 7 0x15b0aa5a8bd92d446d4f52d)
(br 169
(k 3 5 0x535555e5873633d)
(k 5 13 0x6c8b95066acf55c6ca6c9a9a54d23421d728da6abb11a4fa9aafa3d2d09146abf3d)))))))
(br 158
(k 2 2 0x3c4d3)
(br 170
(k 5 21 0x34d0b2ed4167425c52cad724991e579564b54d4b30f795ccd9d6d692cd2346c8dd448d4d557)
(br 157
(br 146
(k 5 10 0x2e4cf50577136b11938915b78b4c235e3152ef5319b6f)
(br 166
(k 5 16 0x292baae25ab0e60c2d5735d515cc933649554d35)
(br 150
(k 3 6 0x1892a70b35d775cd6f)
(br 173
(k 5 12 0x15104fae4c98ae1466d4cf1295735842f572599a357094a6a57abe3bc554678926b7aa6d7)
(br 176
(k 0 0 0x0)
(br 169
(k 0 0 0x0)
(br 104
(k 0 0 0x0)
(k 5 20 0x14930ea4ab2bcca4b3e9c4fdd523645b52cf7d11a8f293735056926b5f0d725692f152ca8d5ca5))))))))
(br 154
(k 0 0 0x0)
(br 70
(k 0 0 0x0)
(br 146
(k 2 2 0x17a71)
(br 172
(br 145
(k 0 0 0x0)
(br 150
(k 2 2 0x5855b)
(br 169
(k 0 0 0x0)
(br 173
(k 2 2 0x19b0b)
(br 165
(k 0 0 0x0)
(br 181
(k 3 5 0x536cf0b55d87)
(br 188
(k 0 0 0x0)
(br 206
(k 1 1 0x151)
(br 180
(k 0 0 0x0)
(br 195
(k 0 0 0x0)
(br 89
(k 0 0 0x0)
(br 56
(k 2 2 0x1aecd)
(br 149
(k 5 14 0x1370b5bd7569d972542ae16d6a1cbd0b9b3aaed312ad71a69f62541)
(k 4 8 0x1566b92b332bc45666d36255f))))))))))))))
(k 1 1 0xd3))))))))))
(br 148
(k 0 0 0x0)
(br 171
(br 120
(br 107
(k 4 9 0x4ccf2aaa268aaeab72bcd3)
(br 137
(k 4 6 0xa54b44ecf2bd0f2b726d39)
(br 93
(k 2 3 0x795d52d)
(br 64
(k 2 2 0x2d55b)
(br 170
(k 1 1 0x179)
(br 164
(k 0 0 0x0)
(k 5 21 0x4db3c8e97b3d17b5b564d31b28590aa690e23af63696acbb0ab9a725b912a0a669a936b92b723)))))))
(br 92
(br 62
(br 154
(k 2 3 0x85ced33)
(br 170
(k 3 5 0x15142d5b5bd83)
(br 90
(k 1 1 0xa5)
(br 105
(k 1 1 0xa5)
(k 5 21 0xd74ed5d6b54d19285605674cd97217733444ae2b611c4d92ec85a2b5b44c45a945bd2c22e2b39)))))
(br 172
(br 102
(k 4 8 0x1514cd0b59c6d2168b34561)
(k 5 14 0x5f485abeb9b0f49505231d44ae66a0d2cd94ecb5a67512171325739))
(br 137
(k 3 7 0x28e173b2dc2550551)
(br 29
(br 165
(k 1 1 0xb7)
(k 5 18 0x14e4ad16669a30b19e71257532576f2568711d23256b72a2a4d6cb31ae9dd0469ce4b6cd555))
(br 64
(k 0 0 0x0)
(br 89
(k 2 2 0x4ed2b)
(br 39
(k 4 8 0x2163a9a25da829aa2c91)
(br 173
(k 2 2 0x2df3b)
(br 154
(k 0 0 0x0)
(br 183
(k 5 13 0x574d15256d294712f4b516ef5293b71339598227260cac52b44b532b060f247551a2cd)
(k 3 6 0xb0cad414cd8b27355)))))))))))
(br 85
(br 133
(k 5 14 0x1832b3444ad4b6d61c8b5458114995cf5552ed4156d35)
(br 154
(k 0 0 0x0)
(br 172
(k 4 11 0xbadbccdadb3324dab60d79544bb50523)
(br 108
(k 3 3 0x33426d5f33)
(br 100
(k 1 1 0xd7)
(br 107
(k 1 1 0xb7)
(br 93
(k 2 2 0x8b0e2af)
(br 104
(k 2 2 0x16333)
(br 91
(k 1 1 0xc1)
(k 5 15 0x54c9cb05332922936b46a5a29d36a096fbda731d16696a7a5797a66db44de04a524d2313687))))))))))
(br 145
(k 2 3 0x13b4b533)
(br 64
(br 170
(k 0 0 0x0)
(br 154
(k 0 0 0x0)
(br 160
(k 0 0 0x0)
(br 166
(k 2 2 0x322b5)
(br 138
(k 4 8 0xbd604d733c935acbb29387)
(br 164
(k 2 3 0x11d54489)
(k 5 20 0x25a6ad5b2457d214bd695712561659b2ac39824b6f33b3d4bb227512a68e9eac2a76bc97733)))))))
(br 154
(k 0 0 0x0)
(br 104
(k 2 2 0x44cc9)
(k 5 17 0x17a95a9cd95653b29487276af12a9b0af13136f51c47f162cd10e4da3ab093945aeca8a7ad3))))))))
(br 107
(br 137
(k 4 5 0x2df3d3642e6770b16b35)
(br 170
(k 5 15 0x3245cd05393d5531fd8723cf15dd9356d355853d)
(br 149
(br 120
(k 0 0 0x0)
(br 203
(k 4 14 0x432d4c929ca52dd4d4e4a36ac21ccc9561d23)
(k 5 15 0x5345ad85675cd8b2bb536144ad04a0c945cd255116e5bcb75cceca9cf455b02f5102a8b0315)))
(br 164
(k 4 7 0xa5545033b4f4b91a68f)
(br 69
(k 4 9 0xbd4f4d94d53959cc154587)
(br 145
(k 3 4 0x5893978add51)
(br 158
(k 4 4 0x5ec47dbc5e9a7610f2f1)
(br 154
(k 4 9 0x4ecca3dd6cf55cd7b47541)
(br 160
(k 4 7 0x285252a7814755d18d6d)
(br 108
(k 4 12 0x2aca3254a56056d5753b305734e49b)
(br 74
(k 1 1 0x153)
(br 156
(k 0 0 0x0)
(br 179
(k 5 18 0x616ef51225a969d993c57d6053b2c359625735b51d5754d)
(br 138
(k 2 3 0x5c9373b)
(br 185
(k 0 0 0x0)
(br 182
(k 1 1 0xb1)
(br 142
(k 0 0 0x0)
(br 188
(k 5 17 0xa9b46c7b6e3bb2ac5b56c3af6c0ab2c4c942e57b23dab295811a64a8167c89)
(k 5 9 0x14f3319f156661e50278c94c924b8930a9d9935d)))))))))))))))))))
(br 91
(br 137
(k 4 6 0x16729b5b4d41f6b6bb3c53d)
(br 157
(k 5 16 0x66d85a95b535475734ac60d4c9aa2aaea3a1ba56cf524f52b6a5173514f4d1)
(br 120
(k 0 0 0x0)
(br 158
(k 2 2 0x344cd)
(br 187
(k 2 3 0x66ccd25)
(br 207
(k 2 3 0x8eabd23)
(k 5 16 0xcf5054971d6146c93136ab6cd792ed4b48c66d6d3511d102a0aa7673444b4940b65e56d3ab733)))))))
(br 83
(br 122
(k 5 14 0x3048113b40b4c99adf532aaab2eca99dcaf136952671b2ccbd1125c9569ca3440a7723)
(br 145
(k 4 9 0x27d776055b5b5555651b12273)
(br 203
(k 5 17 0x535412cd9361c7f2bc8f54c5ec6d4b5dd353133d585252975b)
(br 142
(k 5 16 0x13d27aa0c2c5ea54a8d24ab4e56f1fd3526c67cccb5b04c3c6c8daec95a7b55)
(br 141
(k 0 0 0x0)
(br 63
(k 0 0 0x0)
(br 85
(k 1 1 0x10b)
(br 172
(k 5 20 0x67d4b545332ed8756cd91155ca9abea4aa8ae2c39768123cf15a4c12bc952ccbd5556f)
(br 96
(k 1 1 0x16b)
(br 74
(k 2 2 0x2de8f)
(br 77
(k 2 2 0x54c8b)
(br 72
(k 2 2 0xc92a6d3)
(br 87
(k 3 3 0x24cb92e28b)
(k 5 15 0x18b34c9f5cd614d43ed4cb315b5caf53d1a68f162a997ad9216615723b91ac924c56d736f))))))))))))))
(br 59
(br 172
(k 2 2 0x1612c333)
(br 195
(k 2 2 0x1392a33b)
(br 141
(k 3 5 0x4d4d91b2cd3d549)
(br 122
(k 3 5 0xbca05534ac89)
(br 102
(k 3 4 0x58b4ca9accc1)
(br 149
(k 2 2 0x3053b)
(br 153
(k 4 8 0x4e51d2bd5d65cc936481)
(k 5 13 0x1613c5672970b27b2534c9b4d47d4e452515225e29c9a264a16a8982c991542ea73b))))))))
(br 141
(k 1 1 0xd9)
(br 137
(k 1 1 0xcf)
(br 133
(k 3 4 0xc114a67af4cd)
(br 165
(k 2 2 0x1e333)
(k 5 20 0x3c49b2cc8b3458924d73575615254d4755522b2b173512573d11d49aac2e6764ed36d92c2cd))))))))))))),
(br 119
(br 88
(br 102
(br 169
(k 3 6 0x23c972cd4321d47)
(br 133
(k 2 2 0x47146b9)
(br 141
(k 2 2 0x127282d7)
(br 87
(k 2 3 0x16148c59)
(br 60
(k 2 3 0x5aa3cb9)
(br 64
(k 4 10 0x3a92ea7d0450afb592e47d2b27117543)
(k 5 10 0x7b122b9485231b423dae3f8ae91dbc8b28e91acc5928f71)))))))
(br 90
(k 1 1 0xbb)
(br 73
(k 4 10 0x4952927d392ad434cd672bd47)
(br 96
(br 72
(k 4 11 0x49c752553954d7d5c4812873144cd7)
(k 5 18 0xacd8426e92a1876db8ae49e663095e2bd3226d3e4b8af45ca457d4ccd95994cc42b652b315eab))
(br 163
(br 147
(k 4 9 0x1e49fb0eb930aa4932c5a9f63177431f53d)
(br 77
(k 1 1 0xb9)
(k 5 16 0x10e3291ea34c54f1728b1fc29c56a1d391949147cbb5c91e85a4a2e6623faac14c6591acd3d)))
(br 184
(k 2 2 0xaf59)
(br 169
(k 5 11 0x12b4cd3144c790f75718c4c5133b93eb3aec4baccaca9c2bcee5d)
(br 89
(k 4 14 0x4fe4f5966d5b5bd5f29d1f46c53c8d3d1747d)
(br 133
(k 4 9 0x13e5667eb94c49fa26a0aae95a674f35c5d)
(br 152
(k 4 7 0x1749cac359254d74ad21)
(br 46
(k 2 2 0x7712327)
(br 181
(k 5 11 0x4fcb91472347c974ac4d8724792a3babc50cbb1f59994922a08928144d3d)
(br 87
(k 5 15 0x48c43a8525264714f49b234a746c94a82beb5c7723e8f19495)
(br 141
(k 1 1 0x123)
(br 85
(k 5 15 0x2ec8b28d57284a72551f0a391ab46525c91cac9b1fd3d)
(k 5 10 0xab232b2811e5464ce5214d1615d76b925216393d65a157d769b))))))))))))))))
(br 102
(br 92
(k 0 0 0x0)
(br 64
(k 5 20 0x5054f5251f5653323c532252b1dd2742d7746d5321cd726c8d)
(br 89
(k 0 0 0x0)
(br 98
(k 0 0 0x0)
(br 81
(k 1 1 0x8f)
(br 163
(k 0 0 0x0)
(br 87
(br 145
(k 1 1 0x11b)
(br 67
(k 4 10 0x46d3561d2120c7b1954351527)
(k 5 20 0x1572cf1f2248322c7b485615bd4f50d134ad3f2828d0ec4c8ee9aa3d2724f1b1276b)))
(k 0 0 0x0))))))))
(br 76
(br 71
(k 0 0 0x0)
(br 86
(k 0 0 0x0)
(br 81
(k 0 0 0x0)
(br 74
(k 3 7 0xaf48d474d4872d4ab)
(br 178
(k 0 0 0x0)
(k 5 20 0x12954c81093ace525a9364f94e48abe85959a091391959358dea39562d4acd267a5273244d02c1))))))
(br 96
(br 178
(k 0 0 0x0)
(br 137
(k 0 0 0x0)
(br 163
(k 0 0 0x0)
(br 152
(k 0 0 0x0)
(br 74
(k 1 1 0x127)
(br 107
(k 4 8 0x1613a973595f48d5146b)
(br 72
(k 0 0 0x0)
(br 62
(k 0 0 0x0)
(br 167
(k 2 2 0x1369f)
(br 177
(k 0 0 0x0)
(br 60
(k 1 1 0x159)
(k 5 17 0x8d172815cd5b4b5231736f5c55f4ac5ae82b7ab2486869ca5aad92eb8a3695a46afaac4bc2d53))))))))))))
(br 85
(br 74
(k 0 0 0x0)
(br 89
(k 0 0 0x0)
(br 158
(k 0 0 0x0)
(br 46
(k 1 1 0x91)
(br 90
(k 2 3 0x21ceab9)
(br 87
(k 3 6 0x12917291a352525c93)
(br 150
(k 0 0 0x0)
(br 141
(k 0 0 0x0)
(br 92
(br 42
(k 3 5 0x15920440a52a31a46d)
(k 5 13 0x22c368ad485654c456d651693a1d2b12e6b2ea569364b87c3a99b10e6aa309e31))
(k 0 0 0x0))))))))))
(br 90
(k 4 13 0x24e755245d2553d35d134fcaf5c51b13ec5)
(br 67
(k 5 20 0x205234953954c8f1732725c954f4a34c52d13eaf46d1347d3f51c9b)
(br 58
(k 5 19 0x20495a4f3548c6f10244d05729f13e8d4fc774e51b2555751d5325d13)
(br 152
(k 0 0 0x0)
(br 86
(k 2 2 0x55c9f)
(br 74
(k 2 2 0x204a1)
(br 158
(k 0 0 0x0)
(br 98
(k 4 8 0x33c4c49b5c7946d5349cb9)
(k 5 16 0x409ae289129f4944a5722868249d669fc844f2bd751749128d7159513))))))))))))))
(br 89
(br 88
(br 103
(k 3 6 0x4092ba3aaeaf9169b)
(br 147
(br 149
(k 3 3 0x564b2ae51b)
(br 102
(k 4 8 0x16111f3f2447d46d674ed7d)
(k 5 16 0x24a38982b292a9b46ca4a3c94c8ca0c4c206b2911eaab3c460c853b0794793f48946b9)))
(k 5 21 0x12b0ab305415f5254b5290f24088eb954c37a38bed1ebe3e9a75da364993e9b2cea39c48d95ca7)))
(br 148
(k 5 22 0x136c14f9ea3db3692926899e5535b489b3cc529d89504ab24f2114ea325d47)
(br 178
(k 5 12 0x3ac4c478795cd64a31f4ab156cd2624c9a5493047f13341)
(br 154
(br 85
(k 4 7 0x1026247e12b349f4f499)
(br 76
(k 4 12 0x13b0f7ab66c5f1a54153c9749ca728d13)
(k 5 19 0xa39034148cb566c710afa091c9f0535cc9cb39dc5d54c33d035724e69236ad122c512697172a7)))
(br 85
(k 5 17 0x93b34972d59b27cc11fd5d54d714c52b5b44f4f471)
(br 75
(k 0 0 0x0)
(br 169
(k 3 3 0x33c46d3699)
(br 58
(k 4 11 0x4f8d24797666a42ab8e33f2e52b)
(br 205
(k 3 4 0x90d044cb151b)
(k 5 14 0x1273346295e9948440a6cb91fc89b3c44d8a9895e7a9474d99a3899e3fa424797359))))))))))
(br 144
(br 64
(br 96
(br 143
(k 1 1 0xc9)
(br 137
(k 2 2 0x2ed41)
(br 93
(k 4 8 0x27d5348c7d24c9542cab)
(br 100
(k 4 9 0x91a9d534ed912353f164ab)
(br 70
(k 4 15 0x14355c7f56d6154d711dc9524c974cd2b4ecb1)
(br 92
(k 4 10 0x27e832718c7d55c8522c972869b)
(k 5 13 0x50d5f26d455b4974ec9dd4c538ff29252b5137711370b045ac5367d)))))))
(br 159
(br 146
(k 2 2 0x2fb41)
(br 92
(k 5 16 0x10e42d9b5dce231aa64da4e57e566de2761555490ea851374136220e4e8d)
(br 107
(k 3 3 0x25c64a6d35)
(k 5 13 0x2c485c9d53234cf1362ed0f1316341312c91568506a4f9f45dca442cec3348b504b549d62f5))))
(br 100
(k 3 4 0x26ccd112d730f27)
(br 160
(k 2 3 0x1ab50d1f)
(br 102
(k 2 2 0x33d57)
(br 143
(k 1 1 0x135)
(br 51
(k 4 8 0x177c3c9c892352b5bc8b)
(k 5 14 0x26aab97726b879395745d853b2be7115745e24c3c945caac8921467ad495))))))))
(br 69
(br 100
(br 143
(k 2 2 0x26b45)
(br 85
(k 4 12 0x8595faab5cbb12d8b4a55329c872bd23)
(k 5 13 0x3b936af33c672544693557a9c85252a115f32ab244a8c2bdae8f0ee43a7e94ac4478e69494ebb)))
(br 143
(k 2 3 0x6166a8d)
(br 175
(k 5 17 0x2bd233b9469ca869593e9d9565c8b967ac49ea27350b15ca9c53b04d7)
(br 154
(k 4 9 0x27c506aeb935c952ec9da8466976becc513)
(k 5 10 0x1132564a616aba823fa275919a6f2266b94e930b1ac8fea293f23)))))
(br 79
(br 147
(k 5 13 0x1fd830755c9832330615293b72525d3c5450b991abaafa346093b949bc3aaab9d2b335)
(br 107
(k 5 19 0x2991295ae4a1ab7294ecf16256f24d4526b7d5c4afd04511746f1fc9b)
(br 83
(k 1 1 0xf5)
(br 88
(k 2 3 0x572e487)
(br 179
(k 5 12 0xcf2926a4ae7e17ae64495a51cec5ca5c77172bb0e6f5)
(k 4 7 0x3b91f3f2ac5649192f3528e7eb90eebb))))))
(br 120
(k 2 2 0x126b1)
(br 96
(k 4 7 0x2355942d1f14f451bc93)
(br 90
(k 1 1 0xaf)
(br 102
(k 4 6 0xaf0ab9ace59d192ad15ecf)
(br 162
(k 3 4 0xc91c4a315ebb)
(br 107
(k 3 5 0x13f4d49b2c479)
(br 93
(k 5 14 0x266af6646723d1f24d3f42d231374129c57c9cc9)
(k 4 15 0x6495e95a4689a3e3d942cf19d3f24ca349cab)))))))))))
(br 149
(br 81
(br 150
(k 1 1 0xab)
(br 90
(k 1 1 0x13f)
(br 159
(k 4 6 0x2ac6bca52720497116b9)
(k 5 16 0x42d5658a2c7918c9cca4f1216b927c58c9c4f92ac5116a725c949dc4599281))))
(br 74
(br 120
(k 2 3 0x135314b5)
(br 100
(k 5 15 0x1755bc5c6ca85d14a12047f2347914ec146ca2b14b7ac411c3313d474d95753136cf)
(k 5 21 0xc509b409145d1d5311a50b594571948b25c912b457b3c42d5920582b135c67b345aaaca299a8d)))
(br 154
(k 5 9 0x11b5648db344faac4f932c526246ae42e93e812d529)
(br 70
(k 5 16 0x5152946c971bd6b51c94a9cab2b494a7234ad6a2ae4a2b04a3a536117266a0458bc527)
(br 85
(k 4 14 0x3fb344d19ca72bc9f4a4d72d481162b926d27)
(br 102
(k 3 4 0x2b2b8a5cd7)
(br 158
(k 5 15 0x55d1f4fd673d56b48d475852735cb533c4fd14f1)
(br 98
(k 0 0 0x0)
(br 147
(k 1 1 0xb9)
(br 148
(k 5 19 0x4fc50e8e9c93eb15147735caf1749fa0c731ed9f60c5c89f5895f4f13641ad4539aec92866b)
(br 100
(k 2 2 0x15eb1)
(br 88
(br 90
(k 1 1 0x9b)
(k 5 22 0x1e33b4c539174651cc7b48d53675710e6c146c8dbd44753c571dcab9fc4d8ee399830b1e2d7))
(k 1 1 0x81)))))))))))))
(br 154
(br 76
(br 72
(k 0 0 0x0)
(br 98
(k 2 2 0x27a9f)
(br 64
(k 1 1 0x9f)
(br 83
(k 3 6 0xaf4db3c6925ca3)
(k 5 19 0x59c67a9ea38ca14b52a9a92208ab55e62509e24fa54a318c2b536c911b4ac9c97)))))
(br 85
(br 64
(k 2 2 0x33471)
(br 46
(k 1 1 0xad)
(br 40
(k 4 9 0x51ae49b244af2d46f29c69)
(br 156
(k 4 9 0xaac926ca7b35292d5612e461)
(k 5 16 0x489273aa9e4f95eac95938a55492848d3c5614a4b515a22c9b2bd0eb9)))))
(br 79
(br 158
(k 2 3 0x14950561)
(br 179
(br 93
(k 2 3 0x10b25527)
(br 81
(k 1 1 0xb9)
(k 5 20 0x57d0b050b02a0a1e16b892257b065864e9985e6b9274f02f67bc42ed247756c244b52bd0ec5)))
(br 70
(k 1 1 0xa3)
(br 81
(k 4 11 0x20d5ebaa72a49163ca8a4bae4c5)
(br 172
(br 74
(k 1 1 0x81)
(br 175
(k 0 0 0x0)
(br 93
(k 4 11 0x3c9d59322c911dca75145d31453)
(br 83
(k 0 0 0x0)
(br 98
(k 1 1 0x81)
(k 5 20 0x6910b49cb59f83c94156922b930eaf4b5754e69e4c4d6b8a8aa493fad8fe8710297116d717477))))))
(k 0 0 0x0))))))
(br 90
(k 1 1 0x71)
(br 120
(k 2 2 0x11aaf)
(br 64
(k 2 2 0x226bb)
(br 87
(k 2 2 0x46d45)
(br 80
(k 2 2 0x11abb)
(k 5 19 0x50d591c4872ec4c55f20d369d946cc8adc4931ac91ec95f5494e4450a7a0ae238b145d1ec8d)))))))))
(br 158
(k 2 2 0x2c553)
(br 70
(k 2 2 0xa32ea95)
(br 88
(br 76
(k 1 1 0xc1)
(br 107
(k 2 2 0x174ab)
(br 75
(k 1 1 0xb9)
(k 5 15 0x2045788185a1c572d49317453ec21f69214d5e42ce24ab12928ba5a94678c9c43dd49392ac1))))
(br 179
(br 146
(k 1 1 0x129)
(br 156
(k 0 0 0x0)
(k 5 13 0x5597260d05431e53b2762e4bb2be4e2169dd3d5b24f9d264d7438b91a58a25cde26e672927693)))
(br 172
(br 24
(k 2 2 0x17279)
(k 5 16 0xc50a30f2bb93a1662ca42b45c95b27175712657724ec55d53956cd7a7a1cb093260d0497))
(k 0 0 0x0))))))))))),
(br 122
(br 105
(br 87
(k 2 2 0x24587)
(br 104
(k 4 9 0xb727abd2e4a52e6b5574bb2bb1b14353)
(br 82
(k 3 3 0x25cb72a6bd)
(br 90
(k 3 7 0x1694e5291a4912e4a7)
(br 93
(k 1 1 0xbd)
(br 57
(k 2 3 0x3d91aa1)
(br 47
(k 5 12 0x27f9966c59da364d83555575ecdd5d1032954d1b)
(br 17
(k 1 1 0xc1)
(k 5 15 0x18b4dc8f66d7d1f58946c8d28c50a369b88956526bd0f72954c949574ed9f5cadc5b85d30502cd)))))))))
(br 148
(k 3 4 0x38d4467d5535)
(br 68
(br 91
(k 5 13 0x5cade1bb2ec1182d120cab2ec87182af102a9c6ccf)
(k 4 11 0x9b92e53942bd21ca33048d8b55e90eb115463))
(br 91
(k 5 13 0x49b04469772beb695aa6b89519da6ab92731b14258cdc34ad53d)
(br 96
(k 1 1 0x79)
(br 172
(k 3 6 0xadae6825a9c53f)
(br 52
(k 2 2 0x12735)
(br 63
(k 0 0 0x0)
(br 156
(k 3 5 0x49b34bb33d37)
(k 5 16 0x9aa2a5dd375bea2518f625cabcd96f23562aeb62598c6b90bd38aa6539676917abb126d1))))))))))
(br 137
(br 133
(k 5 10 0x12911651ae4a0aed6f4fc8f2a73d27a6cbc4949a2cf)
(br 68
(k 5 19 0x1414e4bb2d4b12548f244a14ec48cf42e56e2c57aaf102693274d1ec5ea347f28cd1)
(br 91
(k 5 14 0x531dcb156454e365190eaca7ad12049ccdcada9aa896abb9169ee4c9cceca9d5cf1162b9)
(br 103
(k 2 2 0x2cf35)
(br 154
(k 4 11 0x46cd12f5372d5531fc57a8cb95ccbb)
(k 5 12 0x655591fcc9334b927664aae9bb6aa997a3647fbab2aaadb4d1))))))
(br 102
(br 104
(k 3 4 0x46d372e4ab)
(br 92
(k 4 11 0xaca932b5050b2154d495374d4cf)
(br 100
(k 3 5 0x13b42c835dc8f)
(br 182
(k 5 18 0x11b15632a563aaeeb4a92af33c7f116b12055922aaca66a0a6f5142c58b4cb710a54e2ac1)
(k 5 14 0x18529477255251fc55c2c40b4d352df3d292aca7eabb0699ad6a9982cb9b3374e51b)))))
(br 63
(k 0 0 0x0)
(br 157
(br 155
(k 3 6 0x6153d5254130551)
(br 104
(k 3 4 0xd34d45aadcc1)
(br 158
(k 3 5 0x57dbcb73c567)
(br 154
(k 2 2 0xf114eb9)
(br 146
(k 4 11 0x2f5125aae4873c485a04af614699dcb3)
(br 87
(k 4 8 0xa9b4c69aa32b69c952dd8516b29)
(br 194
(k 0 0 0x0)
(br 59
(k 1 1 0x129)
(br 148
(k 1 1 0x167)
(br 168
(k 3 7 0x8961cc15b4b3574b5)
(k 5 14 0x2951534e564d2a9ade489824a869a5de32b19e5323c5354e4b96e7892a890b985a1d89)))))))))))
(br 89
(k 1 1 0xb7)
(br 168
(k 4 10 0x495374cd0b6357d5b54d57573)
(br 94
(k 4 11 0xd31139d16f971c4a155d715cd6d2aca7)
(k 5 13 0x674a4b441b50b6888b4acb767d3740975b995f550ab95c5495d74a0db525)))))))))
  ⟩

private theorem certificate :
  ClosedState 0 238 (0x101002200c000000000000000000000000000, 0xc5d00b0000000000000000000000000000) ∧
  ClosedState 0 238 (0x4002200d000000000000000000000000000, 0x1c5d00b0000000000000000000000000000) ∧
  ClosedState 0 238 (0x42200d000000000000000000000000000, 0xc1d00b0100000000000000000000000000) ∧
  ClosedState 0 238 (0x4002200c010000000000000000000000000, 0x1c5d10b1000000000000000000000000000) := by
  rcases cert0 with ⟨s5, s6, s3, s0⟩
  rcases cert1 with ⟨s2, s4, s1⟩
  exact ⟨
(br 119
s0
(br 143
s1
s2)),
(br 94
s3
s4),
s5,
s6
  ⟩
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro c hr hb s hm fr fb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact conclude certificate.1 hr hb fr fb
  · exact conclude certificate.2.1 hr hb fr fb
  · exact conclude certificate.2.2.1 hr hb fr fb
  · exact conclude certificate.2.2.2 hr hb fr fb

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4.result

import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

-- Credit: @bigdegenenergy
-- The checker adapts Michael Siebert’s merged Green14.W_3_15 certificates.

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4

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
  ClosedState 0 238 (0x1000002000c010002000000000000000000000, 0x20000020124d20b0480080000000000000000000000) ∧
  ClosedState 0 238 (0x201000002000c010000000000000000000000000, 0x820124d20b0480082080000000000000000000) ∧
  ClosedState 0 238 (0x201000002000c010000080000000000000000000, 0x820124d20b0480082000000000000000000000) ∧
  ClosedState 0 238 (0x9000002000c010000002000000000000000000, 0x20124d20b0480082000000000000000000000) :=
  ⟨
(br 151
(br 132
(br 161
(br 157
(k 3 4 0x13aa74dd27)
(br 119
(k 5 14 0x12510d6cd946d61453474e551443af46ba0c6b8a29326e6cbad21)
(br 94
(k 3 4 0xa936454a1ca7)
(br 149
(k 2 3 0xa926caf)
(br 114
(k 2 2 0x59527)
(k 5 14 0x13f30b6549cc9c34bba149f9d5872ca2cb64b2b453727e56a94a79af7121a56a7aacc9547))))))
(br 57
(k 5 16 0x332a089e53a4d21214af394bd4ac9f20d271fccb)
(br 149
(k 5 13 0x8547cad2bcb28af51a0cef2f4a735d371533b3649b)
(br 141
(k 4 7 0x3bc14f77e4d0e9335d47)
(br 81
(k 5 9 0x145294a78cb32aa4659fca6cf49fab45450e2964e51e7ec2a6ed117256b0a5ee6e6bc84e5)
(br 147
(k 2 2 0x404af)
(br 157
(k 3 4 0x9e53e4d3f)
(br 33
(k 4 8 0x1470e27ba4d3f29c7f14c9b)
(br 93
(k 3 5 0x61c67507833dca7)
(br 201
(k 4 9 0xb2dec1c6f65dc1f779ae4d94e9317a9f126eb)
(k 5 16 0x21c43a3e4daca4f498ef5395e4f877a4d657ba6e65ded6f1962cb7b49dac9289f8f)))))))))))
(br 143
(k 3 4 0xa98d8ff83)
(br 146
(k 2 2 0x50d1d)
(br 134
(br 80
(k 2 2 0x365a5)
(br 108
(k 2 3 0x994c475)
(br 94
(k 2 3 0x13348455)
(br 114
(k 4 9 0x5494344a6251abc932627f3bd2b)
(k 5 13 0x15e611b9578ca2f9363f8cb576ca2973aa91d493927579529d196b2b044758349)))))
(br 108
(k 0 0 0x0)
(br 81
(k 2 2 0x12124327)
(br 144
(br 94
(k 0 0 0x0)
(br 174
(k 1 1 0x133)
(br 114
(k 1 1 0xef)
(br 82
(k 2 3 0x65c6ce9)
(k 5 14 0x2b69f12b80a7eac942a92ab272aaa2b2cd11964995426d3b40ba474952ef24e54e3c75)))))
(br 116
(k 4 11 0x26dd6933dccb4e53f4cd3b27d43)
(br 156
(k 1 1 0x13d)
(k 5 18 0xa4aa4608ef7b94e176ef1aea93043b3ada35bd2614f67938f73991b65927a1a7646e671d4fd5d))))))))))
(br 175
(br 153
(br 157
(k 4 10 0x183395fd613dca9135b0c85512f4e5)
(br 134
(br 146
(k 0 0 0x0)
(br 80
(k 3 6 0x15521304a95049f)
(br 156
(k 3 6 0x49c7b24d6353d1d)
(k 5 17 0x93728fe5eb029a91238bdcd28aad9574b926c53e9b214540e927aaa2ac107590a6343))))
(br 146
(k 3 6 0x39531515352a4cb)
(br 147
(k 2 3 0x8099721)
(br 168
(k 2 3 0x57ba4b1)
(br 80
(k 4 11 0x2bc4fac4e92ff654054d2948aaf561344a9)
(br 94
(k 4 10 0x475935f4d9236e51eea94c4d7564a3)
(br 114
(k 5 14 0x2bd1b24ca551d35514a73dca956457ac52114acb)
(br 99
(k 4 8 0x474eb2a535564d729501)
(br 116
(k 0 0 0x0)
(br 58
(k 1 1 0x121)
(br 81
(k 1 1 0x49)
(k 5 16 0x2430163c9d4e49a9824e9b239b1eac8e23fa62cb4fd4513242927155948a93a8dab2c7a8ed1)))))))))))))
(br 161
(br 131
(br 157
(k 2 2 0x61d1d)
(br 156
(k 3 5 0x909529e962a1)
(k 5 14 0x17b095949fba51b2134f2a4b2c35671423f91542ae484b5caca4c50ac424acf1d)))
(br 141
(br 152
(k 4 11 0xc3a154f5bcbd2bccb5a4a9424d9)
(br 132
(k 2 3 0xc0a9f77)
(br 87
(k 3 6 0x13f23b67454d14acb1)
(br 108
(k 0 0 0x0)
(br 101
(k 1 1 0x11d)
(br 88
(k 2 2 0x1ca93)
(br 53
(k 3 6 0xe95154910f674e4a1)
(br 160
(k 2 2 0x11d0eb21)
(br 80
(k 2 2 0x26ceb)
(k 5 15 0x2258e4854e4754abd4549b2cab951c5eace90a1c754959d63ca2921439d2b2ade9fa8eb1a4b49))))))))))
(br 88
(br 101
(k 0 0 0x0)
(br 114
(k 0 0 0x0)
(br 84
(k 0 0 0x0)
(br 119
(k 0 0 0x0)
(br 146
(k 0 0 0x0)
(br 116
(k 0 0 0x0)
(br 170
(k 2 2 0x4ad35)
(br 155
(k 4 11 0x8b345393053f274d94c55958d4d)
(k 5 17 0x2bc9d304d151ca722c4ee144dd9438bacb1c747f4fc634f54d23a93)))))))))
(br 149
(br 116
(k 2 3 0x11531d47)
(br 172
(k 4 8 0xc74748ad9c6cd8cd710b4740457)
(br 177
(k 4 8 0x27d65474af6d54d4e4e5)
(k 5 15 0xd72e62a5da7ca5494e54f4496d2aaa2b0927b3f4c43f97b1d4044f6d365))))
(br 134
(k 2 2 0x48559)
(br 128
(k 3 5 0x15a3a68b215053f)
(br 159
(k 3 6 0x1ae9f5dd313ad59)
(br 156
(k 5 15 0xe949ab24398e59d5ec7c5535364a95c4cb3bd3d)
(br 116
(k 3 3 0x65c57a6d4f)
(br 177
(k 1 1 0x115)
(br 43
(k 3 4 0x28c7f4d4eb)
(br 178
(k 1 1 0x137)
(br 158
(k 2 2 0x12134345)
(br 172
(k 3 5 0x298af43cec9da8d4f)
(k 5 15 0x3069dc548ed14c08c890b1522ba13467629ee2be945b6a9eb4a6aaaa9b21)))))))))))))))
(br 177
(br 158
(k 4 13 0x535855951d515715753917b25525352c4e9)
(br 81
(br 116
(k 1 1 0x12b)
(br 166
(k 2 2 0x1ef0d)
(br 157
(k 3 6 0x2df6b4ad7f49535)
(k 5 13 0x564accdc86ce5454949ae143fb9493c74aca2a58cac9ba57b15bceb1d6689625464ea9))))
(br 88
(k 4 15 0x509731535caf305833dca932d4d3a4e53ad01)
(br 116
(k 4 11 0xa8c6c65a6e9db953922d35284bd2bd3f)
(br 49
(k 3 3 0x27472a249f)
(k 5 20 0x4e44e53eb2afea6a82a8892454fe54a3af7515471b33b1557ba6f091526bcac7bc049dc951b))))))
(br 193
(br 65
(br 141
(k 5 11 0x5dca29de873647f28e9b23a90bac8ec9c8e9ac72bdd09)
(br 128
(k 3 5 0x1454d4e953521)
(br 116
(k 2 2 0x2571d)
(br 123
(k 2 2 0x16124307)
(br 53
(k 4 10 0x18f2b35c839df7b3652164d5b1fd45)
(br 147
(k 5 11 0x3573528c4ea948550545394cdc5444a42a2c753d)
(br 162
(k 0 0 0x0)
(br 187
(k 0 0 0x0)
(br 173
(k 1 1 0x19f)
(br 107
(k 0 0 0x0)
(br 117
(k 1 1 0x13d)
(k 5 18 0x17657cad674844576c9f12c8b6ad8b5bc9b10983b965cdeca49966cacac395f4f20ea79ed93))))))))))))
(br 128
(k 2 2 0xd126f21)
(br 134
(k 5 10 0x1212126c9ae4797257a8c43a2a6b116ae88683bdc4ad4663)
(br 114
(k 4 10 0x21d0926d8b564b953caf4ad27)
(br 149
(k 4 7 0x51c84a1d074756f26ab7b5ca9)
(br 119
(k 3 6 0x4dd253ad4551ce9)
(br 116
(k 2 2 0x10726e93)
(k 5 15 0x4849b5ec873ad45090dee0e579279c9b25253aa29522094a2bb2784a8ca4c9475a131b))))))))
(br 233
(br 77
(k 1 1 0x13b)
(br 217
(k 2 2 0x21cd7)
(br 141
(k 3 5 0x19f3dd352bd07)
(br 128
(k 1 1 0x135)
(br 65
(k 3 5 0x4f64e8ea8d0d)
(br 119
(k 1 1 0x121)
(br 157
(k 1 1 0x8b)
(br 162
(k 0 0 0x0)
(k 5 13 0x93a9f7b4e55b2c451cf48398ce909f38a1a4955154a7a83935638a374915938d731a573723b47)))))))))
(br 81
(br 209
(br 142
(k 3 5 0x21e5685153371533b)
(k 5 11 0x1fe57094ecf71ae9daee689d7153a43dc848acd4bbaca7587f849d254c1c6c9aeb1))
(br 142
(k 4 6 0x425512a32113f3b394c7)
(br 114
(k 1 1 0x109)
(br 84
(k 3 6 0x215554d54529525)
(br 116
(k 2 2 0x454eb)
(br 158
(k 0 0 0x0)
(br 63
(k 3 5 0x1171532d252d687)
(k 5 11 0x14f4dc3367bad9215147b913154faeea09d7271a2b1494bfa9a75a6e21e0e90a8a9294b35))))))))
(br 131
(k 1 1 0x109)
(br 134
(k 1 1 0x121)
(br 138
(k 4 6 0x1ca9ac6d5b4ec58a6b6b)
(br 146
(k 1 1 0x11b)
(br 88
(k 3 5 0x475ca9a9b31b)
(br 116
(k 3 6 0x2369b3ac713bd37)
(k 5 11 0xfef730e6baef21056bde133b136b3cfc43b453524277a6a9fb94586773d23b59)))))))))))))
(br 181
(br 161
(br 131
(br 168
(k 4 11 0x85103213ad712a5274fcc75350922ae9)
(br 134
(k 3 4 0x14959484c549d)
(k 5 13 0x11d52c8442d55650c19095f1521d351d6e91024557a579d684cfcb3a7e934ec8aaca5897369)))
(br 88
(k 5 13 0x2aa7ca3cac8122b3f29cc115f510578aa3b273a4e52a4ef)
(br 132
(br 155
(k 3 3 0x5ed212771d)
(k 5 18 0x5da82ad8aacf55b45443c3551b29ca1b377909554553f271971d0aed71df6f0873b1ac9327b47))
(br 157
(k 5 13 0xb7c555156567515272032158490cf52b18e6ba7a43d3cef)
(br 158
(k 1 1 0xcb)
(br 116
(k 4 8 0x4554732cbd3bd413ad3f)
(br 144
(k 5 13 0x454a12e4a529e43c745e95c4dd24932bca7b64869ac57cacef)
(br 114
(k 1 1 0xbd)
(br 96
(k 0 0 0x0)
(br 134
(k 4 13 0x2d28715d4160c991ad371f4a54e450ae51d)
(br 84
(k 0 0 0x0)
(br 119
(k 0 0 0x0)
(br 155
(k 2 3 0x13f58d59)
(br 53
(k 1 1 0x13f)
(br 32
(k 0 0 0x0)
(br 108
(k 1 1 0x13f)
(k 5 15 0x13f0e32b439024adae5c9362870a566929aa831508793972b195e98926a4ab29fb44eb13f39)))))))))))))))))
(br 177
(br 49
(br 134
(k 1 1 0xd9)
(br 108
(k 2 2 0xf727aa3)
(br 88
(k 1 1 0x11f)
(br 79
(k 2 3 0x5ec24cb)
(br 142
(k 3 7 0xa9294a73a56d49c9b)
(k 5 10 0x454749ecd72a23dc24938f71b1466f26c63d1c988f646e033d1097ba023ae2b41))))))
(br 141
(k 2 3 0x12b53d47)
(br 116
(k 1 1 0x135)
(br 88
(k 4 10 0x6d146af475615254d304d92a51f)
(br 81
(br 158
(k 3 7 0x1ad52a6a8a8e9cb09)
(br 143
(k 4 12 0x8ec25314dd71535475dd494fd3526b27)
(br 168
(k 3 3 0x4ecaccad31)
(br 142
(k 2 2 0x32d27)
(k 5 17 0x27c56cd5656459f344a3e0c50b1d6d524a7cac68a1aa924f7710954a2b4122b3b212e515f01)))))
(k 5 13 0x39a7e95a8e9b9ef09525351ee95a9ea3a6eb69a24dc54939277bc3449e7b832131f))))))
(br 57
(br 131
(k 0 0 0x0)
(br 77
(k 0 0 0x0)
(br 141
(k 1 1 0x135)
(br 81
(br 142
(k 3 7 0x12b49c7f3954932c93)
(br 134
(k 2 2 0x4d53f)
(k 5 15 0x959c45e89d938be6b9124258f930e293cdc7f4f49ba4e6394ad118ee939493c046ba6e63)))
(k 1 1 0x135)))))
(br 81
(br 201
(br 142
(k 5 19 0xff213ac931ad9f5bd7768d8559c90c0465aa53135d4924f0d394c7)
(br 132
(k 5 18 0x60c7161c2f17cd76ad515dc6b2ec9329ef75eda365c544e24e906c3cac5de4f37)
(br 114
(k 0 0 0x0)
(br 116
(k 1 1 0x151)
(br 117
(k 1 1 0x127)
(br 128
(k 2 2 0x49d31)
(br 84
(k 1 1 0x93)
(br 138
(br 155
(k 3 5 0x1695055552521)
(br 99
(k 2 2 0x27727)
(k 5 15 0x2b53eaa902cb9a3271727f5dc4ea62a09b2aab7ec5b1ecb95d4943493b5c8695af71ae4d5ef2b)))
(k 0 0 0x0)))))))))
(br 138
(k 5 16 0x1354744ed475064e56b567baf6b7a3b835249aa834f08735ce32b24e7f34675adb37)
(k 5 15 0x1ef831519598e9b95d9384754aa915cb93ac54bdcd74df4709394e91ca93a7f0d34668e1b35)))
(br 88
(k 3 5 0xa934431b9490cfd01)
(br 116
(k 5 14 0x51c93514f753d3b32d3747caf236bd39441bbd3f)
(br 49
(k 5 12 0x12b17a5d3654732c2ec7cd71de93a6b1b0d7374ec9dbddbf)
(br 172
(k 5 20 0x27aaad9d5b20f35c192bd9aded19de4ae9e35a3e8366d771df372ef3f326f71ef3b)
(br 179
(br 157
(k 0 0 0x0)
(br 123
(k 1 1 0x11b)
(br 128
(k 3 5 0x90c9d3f4d47f)
(br 143
(k 0 0 0x0)
(k 5 12 0x165505474fd3766d7768cd70a7cad3930b3d27cef32f069bc7424e430d24e8a8d6d1a8e9fa6ee5)))))
(br 147
(k 3 6 0x485474751543535)
(br 79
(k 1 1 0x147)
(br 158
(k 5 11 0x47565394a763c9fa1d3b0831d68eada9e9ba778317b54c1c49a57012ef35)
(k 5 16 0x3df261eeef9d8cec79ae282878d94e83a3ea3a4c37cac5d23ec729e7b)))))))))))))
(br 163
(br 153
(br 108
(k 2 2 0x28d15)
(k 5 20 0x27ccb1f4a546ca93ad45545273049331d0d474e52148d94265ba4a1952bd141474bd869d2f7))
(br 161
(br 134
(k 4 15 0x6cc9d1524ccb3954158c6b4dd253056741d39)
(br 128
(k 1 1 0x127)
(br 131
(k 4 7 0x214bd2a5392c48dcd4e9)
(br 155
(k 4 11 0x13559c5f1f489294e926ceb56539)
(br 157
(k 5 15 0xb127d395c4ef4d458d8cc1394e9146eb10f69307271624d9a277952939275931f3d)
(br 101
(k 2 2 0x1fcd9)
(br 73
(k 1 1 0x167)
(br 156
(k 1 1 0x11b)
(br 81
(k 4 10 0x52527294a95c4e53653558ceb)
(k 5 14 0xbd23a98ba4d729474bac5cda4a8d64a9424c0cf477c9c5eb949e962d9))))))))))
(br 119
(k 4 14 0x4ad614d5675157f56ceb394b13a5494ed1f)
(br 77
(k 5 14 0x163284d1394a943450c047529c8da4c6b142b1212d92c73b)
(br 116
(k 2 2 0x31d35)
(br 193
(br 81
(br 128
(k 2 2 0x5a509)
(br 132
(k 4 10 0x9dcacd10ff1f2e5272f4eb434e5)
(k 5 14 0x11d214eb4ed514ac5c8b99c90a6c97ab698eaca4f15495453951f)))
(br 65
(br 46
(k 1 1 0x127)
(k 5 14 0x294d74955b5654f17cb93ac7bc752b29f0723a6394254567294eb27d014ea0e499968727b1f))
(k 5 14 0x5844962a931ee58c04b3c1c8ac9cd917a5493c52b9449c245ca7c6cc342eb1d2b)))
(br 88
(k 3 7 0x68e2aa32e51f1f501)
(br 73
(k 1 1 0x87)
(br 179
(k 5 8 0x2944497283a8c51a7c8aa028720e40636831af41)
(br 160
(k 3 3 0x1494f49ea4aa9)
(br 43
(k 3 3 0x1ed351cb1d)
(br 154
(k 3 4 0x21a9ca2b63)
(br 79
(k 3 6 0xd72e51d2a36343527)
(k 5 8 0x7f272a8a12a94fc8491d58ea280a7f592c6b0cf44e6b2569a29fa7a2e5cb27))))))))))))))
(br 128
(k 5 13 0x2daa91d5654fca186b8ed14485524d942749333528aad27456b0493c25312135d)
(br 153
(k 4 12 0x27f07083cd62ab13dca9545615fce94951d)
(br 132
(br 61
(k 3 4 0xd11ee68a7b63)
(br 81
(k 4 8 0xa0b6454a42f756c38a4c549ac35a7c9d)
(k 5 13 0xef13283aaa8e921aca4aa2a6e8ad0c9ed8d390da909b29ea2a83a8a4fe4ef7)))
(br 119
(k 0 0 0x0)
(br 146
(k 0 0 0x0)
(br 191
(k 0 0 0x0)
(br 138
(br 177
(k 4 14 0x13e53d0d69514673ad8321d595459349cf7)
(br 161
(br 73
(k 3 5 0x4c54939439a6c63)
(br 167
(k 1 1 0xd7)
(br 149
(k 1 1 0x187)
(k 5 16 0x6f1593069bb3933272cf0727caaa0f772936f0875b09b4766e2f4c483ba44dce66b1c44ea6f35))))
(k 5 19 0x85519c4439267ba82b298eaaa56b3ce5454c51d2cf2724f771ca63ba56f29c9b)))
(k 2 2 0x474c1)))))))))))),
(br 61
(br 81
(br 107
(k 4 12 0x1b3211b490e1513575494d49b41c77136c7)
(br 162
(br 147
(k 2 3 0x4db1d3d)
(br 123
(k 3 3 0x22ce9202d1)
(br 128
(k 2 2 0x212a9)
(br 137
(k 3 7 0xd926c934cd6f43d35)
(k 5 14 0x56d3559c95ac7472a31d15f6d52d4918387c8490acee54f462c7c84c9462936e9)))))
(br 173
(br 84
(k 3 4 0x8714e77544c7)
(br 128
(k 1 1 0x89)
(br 70
(k 4 8 0x394bd224651ccc7204d1)
(br 104
(k 2 2 0x16271)
(br 131
(k 3 4 0x4ec5463c24b1)
(k 5 14 0x4d42e51657e728fa66c51cc9cd9ca55b43950e4e8de409731331c9ec9c3894b0f))))))
(br 184
(br 84
(k 3 4 0x133013ac87)
(br 128
(k 1 1 0x121)
(br 88
(k 4 8 0x6313d2b22cb94947707a81)
(br 182
(k 3 3 0x264e926abd)
(br 94
(k 4 11 0x284873dd4747c6129c53c3c62c245cc1cd9)
(k 5 11 0x4853527a2e58ae51ca8d26c629dd0f41c57b4481136c7))))))
(br 153
(k 0 0 0x0)
(br 195
(k 5 14 0xa94251359d6d04e52c8484d7454e4c9cd55274f4575275dd3d13acea49d30711374cd474a6325)
(k 5 13 0x4548abad0f1629b1369d2a3272952541c54bdc158e9afb6693a02af13687cc4328a96893713)))))))
(br 101
(br 147
(k 3 5 0x404aec252145507)
(br 154
(k 4 11 0x80c3c7bc853939452a8ae9116bd494d741cd9)
(br 98
(k 5 18 0x574afc856b2c4af3a49d2bf13495494e49cc7c90db489d44d751c90c5507)
(br 114
(k 3 4 0xa91535115e9d2a2a7)
(br 138
(k 2 2 0x234d1)
(br 116
(k 1 1 0x121)
(k 5 14 0x5ec755d4e5074248134499a1e2c6425a521554855163a6c92153871499377590f9c95583aa525)))))))
(br 99
(br 84
(k 2 3 0x9098d1f)
(br 78
(k 3 5 0x4f487a2a43ba54b)
(br 138
(k 3 3 0x30474a4353)
(br 153
(k 1 1 0x10f)
(br 68
(k 4 8 0xa726c8b3ac7149c46c8525)
(k 5 17 0x46a0e479de9a8a59ea9c6ca6c8e921849843bc7c52a644f521849d44f12726e1e9aba46b21487))))))
(br 87
(br 137
(br 108
(k 3 6 0x30e873dd392a4d7)
(br 107
(k 2 3 0x1354e515)
(br 119
(k 5 11 0x15174983330539ca67691ee8ec8456f4f4534f1f10e49873afdfc84dad25)
(br 155
(k 4 10 0x5456f1bd3164d1561d095ad4b)
(br 152
(k 2 2 0x54535)
(br 143
(k 2 3 0x13d9c87)
(k 5 18 0x36f671bc9b3146709d52d451cd337b9611fb0e629363391eadd7c9ac942a4aa870d77f1ef6f)))))))
(br 114
(k 5 15 0x10959ce94cd4b4852714d832a7631dc6b2a7373dd1f)
(br 153
(k 2 2 0x1211a315)
(br 147
(k 0 0 0x0)
(br 128
(k 2 2 0x3dd21)
(br 116
(k 2 2 0x26315)
(br 177
(k 3 7 0x83a8a7b9cc9b2a51f)
(br 143
(k 4 9 0xbfa4b530ad6d4d5215ad39)
(br 169
(br 176
(k 4 12 0x14ca956d594e5512a34b3acb118b215b535)
(br 144
(k 3 7 0x17f57d914f56d2a535)
(k 5 15 0x4247bab27352cd126ca928a9328b511833d3acb15b5350e65398a1cd7a29b063b93715)))
(k 5 15 0x47c24bd2c5494d447dac9b5fd250cb670ca47a9c3735d07))))))))))
(br 137
(k 0 0 0x0)
(br 66
(k 0 0 0x0)
(br 83
(br 131
(k 2 2 0x11d152bd)
(br 146
(k 4 10 0x84d7d53162c52a51f474e94d533)
(br 181
(k 4 11 0x10147d513a4930c6e54e460c545b484d9)
(br 138
(k 3 7 0x8b24cbd4cc9b364c1)
(br 143
(k 4 13 0x42539174f72c5212579d3a5272e53d64cc1)
(br 156
(k 4 9 0x14543d4b2c533484e958ce5)
(br 116
(k 3 3 0x2c4bd21ec1)
(br 153
(k 1 1 0x101)
(br 46
(k 2 3 0x8e9dec1)
(k 5 11 0x11d35d8751593305652e22a53260b3aa28873595d9087ba4d6f9ec243c9ee72a7484a4e3dd5301))))))))))
(k 1 1 0x121))))))))
(br 73
(br 101
(br 114
(k 4 8 0x17a52a8e43a8cc12a49d)
(br 116
(k 3 5 0x17b512745ebdd35)
(br 78
(k 4 10 0x3dd092b4d7304a32c52545487)
(br 98
(k 5 14 0x1074253d50d134e53521d25454732132115285212d9)
(br 128
(k 4 10 0xe6ad264b49c443a1445b055d3ad0f28709)
(br 154
(k 1 1 0xd1)
(br 159
(k 2 2 0x424a9)
(k 5 14 0xf723ad13ac7929cb1212a343cd922a46915425ef2111a389a37121242642a91535d21e35e2b49))))))))
(br 87
(br 50
(br 138
(k 5 14 0x3528911aad3448f14ec55ad252433f1d2674dcd741c9b)
(br 128
(k 4 7 0x34468aa53113b352c35d26d3f)
(br 107
(k 2 2 0x59539)
(br 116
(k 5 13 0x4d525595514f55d52c33d15771caa2bdd3722ceb)
(br 131
(k 1 1 0xbd)
(br 88
(k 2 2 0x3bd33)
(br 155
(k 2 3 0x42c2467)
(br 51
(k 4 10 0x11d2dec9a9709525354fca71bd77)
(br 146
(k 1 1 0x135)
(br 191
(k 1 1 0x8f)
(br 143
(k 2 2 0x872ef09)
(br 159
(k 2 2 0x52d67)
(br 161
(k 4 8 0x21321212c2af3455c5494d4e5)
(k 5 11 0x272426c2475ca424d1394e2f72d6c51617bddd352728d26c9ca3aa7))))))))))))))
(br 78
(k 5 17 0x2827b94527947095b48d5247baff1f282e54d4e92c474c950735d15)
(br 128
(k 3 5 0x26a469367314f8f)
(br 88
(k 4 7 0x3a44398a299ae83c54ef)
(br 138
(k 5 10 0x286bd235351ee3dea68f14cc541c8eaced10673991a9b)
(br 131
(k 2 3 0xd13a4a9)
(br 107
(k 0 0 0x0)
(br 155
(k 5 17 0x1ccef5fc5526ca95dcc54943999d654d51f3ad4b0dce9)
(br 51
(k 4 10 0x1d209d9c6f5dd3f1b51f2a487)
(k 5 14 0x59d8708f77a3aa488f11eef5e8ef2a8ef4599b9a952f71ef1f18aa711d44a8246b949b))))))))))
(br 78
(k 4 12 0x404ad2845543c9954d253bca9304e9)
(br 96
(k 4 9 0x121136d71d44d9f5133ac71234e5)
(br 108
(k 4 10 0xa088190c247d3ac9b2a423e13532c4d7)
(br 77
(k 4 13 0x2a453c752541d39424e53a5134548934473)
(br 119
(k 5 18 0x23a87284894fc790fd934948d2c5533a4994cc7d23cd7)
(br 114
(k 5 17 0x39c3d938e866d9a82a9a1c8d50c329023b9ef134c4a1c24d11f4a9)
(br 71
(k 5 12 0x8727e4694a759ae50d352b6023b915589d24e4712b5093de3aa31af53)
(br 66
(k 5 15 0x2994154a1d4951d373dc45234eb294d113c891525f)
(br 104
(k 4 10 0xa926535454549c4a1224732866d2128d)
(br 60
(br 62
(k 0 0 0x0)
(br 68
(k 0 0 0x0)
(k 5 14 0xa71954f4e50913c53d94532429fa72848e674a2a774d40a665519396b89e37a2c43d4c8d15271)))
(br 154
(k 4 10 0x548fab1544e914e8d2bb6549507226bd)
(br 161
(k 5 8 0x6513d2b46590a2d4741c4545f90a9e2a490af54743a0ea3)
(k 5 16 0x11d2b4b2d85551c5072f5393a525147152c31327e90a9428d7a90a72a995b091f46295a368e273)))))))))))))))
(br 142
(br 107
(k 4 12 0x2425b43d933dc7b9dcbd117533bd1331c6b)
(br 41
(k 5 15 0x183ce9627ba8ca3d0ccb4e495d14729cc7bc84afc4c579ef53116ef15e6b)
(br 162
(br 146
(k 0 0 0x0)
(br 123
(k 1 1 0x15f)
(br 68
(k 3 5 0x62a8ccb2bd1f)
(k 5 13 0x93a82a728f6324301147672ff932be4daa257d4d3910953aca959a2b1aa34323f133bcc7))))
(br 99
(k 1 1 0x9b)
(br 119
(k 1 1 0x113)
(br 104
(k 1 1 0xa3)
(br 101
(k 2 3 0x10949d43)
(br 117
(k 3 6 0x86318f5391cd53)
(br 137
(k 2 2 0x2423d)
(br 81
(k 5 11 0x101187909474f5ca3d28f094c51f41cad1634870f2b1511ea0ef7)
(k 4 7 0x22ec6a74e52507324343458f48f)))))))))))
(br 88
(br 107
(k 4 10 0xd72143d51365394950744ccb)
(br 131
(k 3 3 0x32ca71a2af)
(br 101
(k 4 9 0x44c53c55475251f31471494e9)
(br 81
(br 84
(k 1 1 0x49)
(br 108
(k 0 0 0x0)
(br 128
(k 2 2 0xf48b)
(k 5 13 0xa759d3f49d473dc5c8cfce5ca4e9d69386d6894216d023964a26ae543d2b26d27344ef151cb1f))))
(k 4 13 0x49c45abca547d0f3bd2544ca923c9b3649d)))))
(br 70
(br 107
(k 4 8 0x29ca344ca93bd5341ccb)
(br 41
(br 53
(k 0 0 0x0)
(br 92
(k 0 0 0x0)
(br 119
(k 1 1 0x8b)
(br 84
(k 1 1 0x9d)
(k 5 18 0x48547095a8ceaad1f4a515eeb314cb15a63224acb949d23e7711665a0287a0e21d4c9b23cd1)))))
(br 162
(br 138
(k 4 10 0x15aa308eaf29c459dc89b2d412746399ceb)
(br 101
(k 1 1 0xad)
(br 99
(k 1 1 0x109)
(k 5 18 0x369323890a548ee4da2ca194ea30ca612247bb944da74459acb90c5238d67311257a7aeb14325))))
(br 101
(k 3 5 0x28c5edc4d139507)
(br 173
(br 53
(k 5 17 0xc71dd0f2a53d5753f3456341c89215013946523c73)
(br 59
(k 1 1 0x113)
(br 119
(k 1 1 0x113)
(k 5 18 0x53ab5271951358c8947d4f41d47574e543cd14fcc71ca2494e549422a51e3993a4498e405a2a3))))
(br 57
(k 3 5 0x22c3b946479d627)
(br 161
(k 4 12 0x58c26c4dd1cf728d0113e1cef3ad2767507)
(br 117
(k 3 4 0x11e6397b71)
(br 128
(k 2 2 0x2bb71)
(k 5 14 0x115284a92f44d94e54863c54c52249d2130f519ee31cd68f89c6c91f13c4c4dc1c56445c4c4eaf))))))))))
(br 160
(br 114
(k 4 9 0x1094f4e959d833bc673dd27)
(br 116
(k 2 3 0x1133bd01)
(br 146
(k 1 1 0x143)
(br 77
(k 4 10 0x425513bc6731c0f50d1541d13)
(br 119
(k 3 4 0x1eeaf314a7)
(br 147
(k 2 3 0xa1e7545)
(br 182
(k 1 1 0xeb)
(k 5 13 0x15b4554b18b2113aa944d4f60ca2845c5686f72baa8a92689ae52c1c83a7abbbac5498b1f28701))))))))
(k 5 16 0x242af2e50926a63314a92db6723c8aa6cef2030f41c45b1c54b5ceb))))))),
(br 132
(br 161
(br 73
(br 131
(k 0 0 0x0)
(br 104
(k 2 2 0x4f545)
(br 81
(k 0 0 0x0)
(br 27
(k 1 1 0x115)
(k 5 12 0x3bc514ca3057af7454398ca3e87e54a9dab085778a63185e5491e5296c4dd3d4715e89902e5)))))
(br 83
(k 5 17 0x24a8b275873049295a0da72479028ea0e32982c38b64c93a7332ce5)
(br 123
(k 5 13 0x25651b0ebbabe22d7b4510f152a4d954c68a74c1)
(br 137
(k 3 5 0x33f6731c35cdd4f)
(br 144
(k 2 2 0x11d24ed9)
(k 5 10 0x18e77b64938c76ca8c5e98c518d6b8d1c4ea8b0118f6f0e6b1a4e9baa651996b79cac5))))))
(br 119
(br 147
(k 0 0 0x0)
(br 117
(k 2 2 0x24293)
(br 96
(k 2 2 0x29c9b)
(br 181
(k 4 7 0x13d59d7756c2d93a930ad47)
(k 5 13 0x2c38d365214753d21f5b12b7bd1419e277f4dc7ba56d3a6e8ea7aada8b9351c49a2725)))))
(br 147
(k 5 13 0x51b0660ece53d6c9b52c63146f71a25327ac122b9318b21)
(br 84
(br 99
(k 0 0 0x0)
(br 123
(k 2 2 0x21521)
(br 83
(k 2 3 0x931f521)
(br 81
(k 4 13 0x653154170d1358d834acad4046b544eb)
(k 5 10 0xd6874849b24c87cdca8c1c87c4cd5d9c49ace9fa5747)))))
(br 175
(br 123
(k 3 4 0x2a6bd4853f)
(br 163
(k 3 6 0x1634add33055d2c79b)
(br 98
(k 4 9 0xa724c9d4fca7d2d3d126e548513)
(k 5 16 0x1674dd3d44cc2c84c73952b1276f126c10773990e68af49f9476308d49c049d2e4b18e61e526a7))))
(br 96
(k 0 0 0x0)
(br 137
(k 2 2 0x2a2c5)
(br 169
(k 4 11 0x90cf4aeaaa92a7b594049d52c9fd1567126f7)
(k 5 10 0x51294ac9c4eb15162d8d011b2f72a2a70ad838a15458a9315e5c98a9b)))))))))
(br 138
(br 161
(br 41
(br 96
(k 1 1 0x5d)
(br 77
(k 3 6 0xba8b35c8751d27)
(br 67
(k 2 2 0x6b0aaf7)
(br 108
(k 1 1 0xaf)
(br 66
(k 1 1 0x73)
(k 5 12 0x893dc730b92d8e6509548f08b36a4c5cb942255a689427285d468ceaf1245c8e693b14579129d))))))
(br 137
(k 5 13 0x3dcc2cd46bcdd6f54444af4c73946bb04ddb0a9b0d6d12df5b1274f)
(br 80
(k 5 16 0xf726cb956d070e6c151cc729d27224d1214cb35ceb)
(br 49
(br 96
(k 0 0 0x0)
(br 114
(k 2 2 0x26485)
(k 5 13 0x364458ca24cf2d71cc6bbac2c4a745ae49087af71aec717a8526a9d16f9089d7bd14df90ed1)))
(br 96
(k 4 9 0xa7364c72248f2b4cb2f4d7)
(br 117
(k 3 3 0x224b7ac4d9)
(br 101
(k 2 2 0x51c87)
(br 107
(k 3 4 0x15a9321cbd)
(br 73
(k 4 7 0x1b5a52b44db14bd344a7)
(br 83
(k 1 1 0x9b)
(br 77
(k 1 1 0x6b)
(br 142
(k 3 6 0x711ea4e72ac6a3)
(k 5 14 0xaf0b9344d643843ac4e6a99c443b64852746c88f27234938d6c5149938e28f)))))))))))))
(br 131
(br 81
(br 184
(k 3 5 0xa8b5c3d8ba4cabcd9)
(br 70
(k 1 1 0xd9)
(k 5 15 0x49c5896dc0cd4af5754115e42e149abad1d2a2b912757d242c6b65315ac72f4a88eb93a3ad1)))
(k 5 13 0x13f0e6d9163333453515a9d21457a3a9f936ceb5693a8e6ba1c49bdc75ba4c7))
(br 147
(k 5 15 0x42a24b13156d276b67ba8c67147331a3490eeeb2429b2d737)
(br 117
(k 4 6 0x1392c6c1b5c4ad634731d25)
(br 154
(br 87
(k 5 18 0x484ca3b90e3cab4d139458a6cd93a4cb314364e674a346ca849c91ab92729d1b299)
(br 99
(k 2 2 0x364a7)
(br 78
(k 4 9 0x4cc1255a659025529cc5234b9)
(br 92
(k 3 4 0x4398aa314ea1)
(br 94
(k 3 7 0xa321d8754d2b344a7)
(k 5 18 0x40a8c2a97f4fc671e48f36ab55315b3b9961c89a872353339445b646ca6c4da9c45a6549146c5))))))
(br 98
(br 146
(k 2 3 0xb1504b9)
(br 66
(k 3 7 0x49abd333648151d51)
(br 108
(k 0 0 0x0)
(br 78
(k 1 1 0x81)
(br 76
(k 1 1 0x151)
(br 94
(k 0 0 0x0)
(br 36
(k 0 0 0x0)
(br 64
(k 0 0 0x0)
(k 5 16 0x1211945c926acaaa3babaa3a822e562399a52e70ae55b4a711a564b958aba2c6da53a826d116a1)))))))))
(br 92
(k 5 13 0x65081226a2195ca196da929427129c6d4cc45a349d)
(br 87
(k 5 13 0x7119d3354cd14dc871dc7b91a1585e3b9cc7b937449ac4db649d13725)
(br 107
(k 5 10 0x5a4bd4cc6d2672131c9d0aa46a7236a929093a92a8d13)
(k 5 13 0x9314e3b8ad499399992b92889638556c97f42a6c72a8cbfaf41c562a397a539b242a1c9d))))))))))
(br 108
(k 0 0 0x0)
(br 146
(k 5 16 0x99867779ae62a6abbc4ce958d8729d3751d5d3ad3f)
(br 128
(br 78
(k 3 5 0x13343cc52a55d)
(br 135
(k 3 4 0x16b4d460e1d53)
(br 144
(br 82
(k 3 5 0x2142acd4a93148f)
(br 174
(k 4 10 0x66e6b611ae4394eceb26c54dd5f54c5b6d6c1)
(br 96
(k 3 7 0xaf26ceb29cd765527)
(br 60
(k 3 3 0x2051d2e2ad)
(br 159
(k 3 4 0xdb3535caf)
(k 5 13 0xaaaf2c527474d726c8965449a4e22def4529cb0a3ac518a4755e42b0e22caf568c0d4deea9))))))
(k 3 4 0x23aa4d152b))))
(br 161
(br 147
(k 0 0 0x0)
(br 117
(k 0 0 0x0)
(br 177
(k 0 0 0x0)
(br 195
(k 0 0 0x0)
(br 83
(k 0 0 0x0)
(br 163
(k 0 0 0x0)
(br 180
(k 1 1 0x13d)
(br 99
(k 2 2 0x22689)
(k 5 18 0x30450a2cce2d962519ee35e54e42f7a2a62bb8a3516a248535517264dc8ead90e2436f6bc4c9d)))))))))
(br 153
(k 5 22 0x2ef1359cc55156531d8f51d3154d3f5c5495555d56c9d29d2741d35)
(br 147
(k 4 7 0x2928ed8c52cfcef4d521)
(br 159
(k 0 0 0x0)
(br 191
(k 5 18 0x595ca4e4d762c4d5518a43a974561c1176f0dda354ca352ece515ae9bb26c3a4c9d58d4729ceb)
(br 123
(k 5 14 0x52447642a897a3bd61729215191d38951485523966a4e9a3131ca546729094e4eb27532a363)
(br 135
(br 154
(k 0 0 0x0)
(br 131
(k 2 2 0x3055d)
(br 156
(k 3 5 0xa73451331d2b)
(br 83
(k 4 8 0x2c31d2c2e964c54a4cc1274b9)
(k 5 12 0x1371778eb9449ba449b0458e6f5b33ba7126ad8cec1ab3875144eac2870a34dc93729df47136c7)))))
(br 117
(k 0 0 0x0)
(br 83
(k 0 0 0x0)
(br 163
(k 0 0 0x0)
(br 177
(k 0 0 0x0)
(br 78
(k 0 0 0x0)
(br 73
(k 4 11 0x51857e3a6790977a88efa2c4d83242d764d87)
(k 5 13 0x5bce521d933a4c735d6d16777ce55d2bf4509b9ac6bce6264df0644d46b0b1587))))))))))))))))))),
(br 134
(br 132
(br 178
(br 180
(k 3 4 0x344ef1fc9b)
(br 63
(k 1 1 0x16f)
(br 135
(k 4 8 0x1a7494c135d675b5312c36f)
(k 5 12 0x1b4a30a6e533ec553d5d26cef1323693ad92e32517a2d946a0a9f8d102c1))))
(br 77
(k 4 11 0x6cc948726475614d12a48129ca5)
(br 119
(k 2 2 0x1b2a7)
(k 5 11 0xa91415eb149296c62c3c469b42955365880a42cb1b49d629dc57952e5152d110e7f1321dce2d9))))
(br 107
(br 96
(k 3 3 0x234a724aa9)
(br 174
(k 4 8 0x2bcb6acaa9565252748115331)
(k 5 12 0x2bcb6b1ea497a2f74aa92dad91366cea50f23a9894a99d946c9d4aca1f25)))
(br 159
(k 2 3 0x65394a5)
(br 152
(k 2 3 0x10f26d13)
(br 174
(k 3 4 0x4cd93364c1)
(br 119
(k 2 2 0x4cd21)
(br 163
(k 2 2 0x29549)
(br 64
(k 3 4 0xe510e6cc4cf7)
(br 83
(k 3 4 0x404cfc84c10e69b)
(k 5 12 0x484d2ed5392c25544fa6ca3a78ee92942d943c9d09c95499d3d4baa9eeb2b0453c87cf98ae5))))))))))
(br 132
(br 114
(k 5 12 0x2eccb14c9950c5eb14a90d66751c52b4454a9c4e8d668a621c5525eca6af)
(br 64
(br 84
(k 5 11 0xaa870bcf72ba8795a2ab5c9fb2c369ae5f474852ca3f90a9b28b21)
(k 5 15 0x8d35d8520c4ed1fa2ab44fbbc60a6e9b264a1176c2954b29d5251eca7146bd))
(br 119
(br 143
(k 3 4 0x3ac9d15d1b)
(k 5 18 0xbd2426889e5ea26bb4ed1b1769d4e49daa44e87952d9c1dd769b264899eead21c5eb5c314f2a7))
(br 98
(k 5 11 0x13e5ed753d09db0a84b0c849fec4a3ce49fa6450c9432aa31d)
(br 168
(br 58
(k 1 1 0x125)
(br 104
(k 4 9 0x1fc8d2a4549dd3746d47284bd)
(k 5 12 0x1212cb3f584a2c74329dd3907132c947328a575349290a90a8a508ee4e9364f8e28d28a7f)))
(br 182
(br 58
(k 0 0 0x0)
(br 194
(k 3 3 0x63cbd33f65)
(br 218
(k 1 1 0x121)
(br 142
(k 0 0 0x0)
(br 159
(k 4 7 0x50d3d26d8f694ceb4521)
(k 5 25 0x47e42bd1dd471b50159571a2aba595823c9529ea356926539584712747f26c90acad1))))))
(br 189
(br 143
(k 3 6 0x5f0be8db44992b525)
(br 101
(k 4 11 0x494eea92753f0dd4315d1b1cca7)
(br 194
(k 3 5 0x5ed75534847f)
(k 5 12 0x5149fd954f294b2b45531c49fe3cb2a6c5ea82b8a4aae936d91fc2a74a53f3b21))))
(br 84
(k 5 16 0x28ad163c75d4c554f45f2844da149db0aaecfd0f2bb2115b1d51c90aa71b2c23894325)
(br 194
(k 3 4 0xc109f9da869b)
(br 77
(k 4 9 0x13b29d4735d3721d1b1dc65)
(br 144
(k 3 3 0x2345c68745)
(k 5 14 0x608651cd455e8f22c95da0a028d93a8d10e57b443451aa50ca2b5a2304af468e63b8f6a0a3671))))))))))))
(br 128
(br 144
(br 84
(k 4 12 0x167c7a051b56d0f2857d0d4ad29545)
(k 5 16 0x26e3b94253982529d66ba7c6090a9b293551827f46c759aecb47c3095ed1))
(k 4 12 0x8fa92a93049f2671328b6d1538d50cc543c79))
(br 159
(k 0 0 0x0)
(br 104
(k 3 4 0x3ad1b28d21)
(br 161
(k 1 1 0xe5)
(br 107
(k 3 3 0x43d5329321)
(br 119
(k 5 15 0x1ccce36c4cd94ed311f45714af73ad3751c871caa7)
(br 182
(k 5 16 0xd2861727498ea62a2a7b0f5a4d9575393dcaf2751f)
(br 84
(k 5 17 0xa8a4223692d44c528da557caf3dcc2c8692315ca396264854a43c9b2a71b38c749d)
(br 63
(k 3 6 0x1ca4f93656acb1d)
(br 77
(k 2 2 0x9f13ee9)
(br 79
(k 4 7 0x31513274e51caa52bcf7)
(br 114
(k 5 14 0xc54e59f2345e9dd1b13a7d484a54c5470fa5894b0f3dca7)
(k 5 20 0x3dc43c848d4f4ad3ad134c5472663687942295965394951af5393649d)))))))))))))))
  ⟩

set_option maxHeartbeats 0 in
private theorem cert1 :
  ClosedState 0 238 (0x2000c010000080000000000000000000, 0x800000120124d20b0480082000000000000000000000) ∧
  ClosedState 0 238 (0x2000c010000000000000000000000000, 0x20920124d20b0480082080000000000000000000) ∧
  ClosedState 0 238 (0x1000002000c010000080000000000000000000, 0x800020820124d20b0480082000000000000000000000) ∧
  ClosedState 0 238 (0x200001000002000c010002000000000000000000000, 0x20124d20b0480080000000000000000000000) :=
  ⟨
(br 157
(br 98
(br 82
(k 5 10 0x10950454c85331ee42484c84e62aa8ea49529122639ce4b9)
(br 181
(br 162
(br 61
(k 5 12 0x54a065199463244359aeb91cd270e551a069ea73470a932a4ca7)
(br 123
(k 3 6 0x2bcb921c7755527)
(k 5 10 0x1632430344d39454898e6819deaf0bd31953872e465927090e2a8a4293a82e5)))
(br 50
(k 5 11 0x3dcb2c3c87c849bc053914643c54519267ba8eb195234c24a39ee51a1428d7303172d7)
(br 84
(k 0 0 0x0)
(br 83
(k 1 1 0x73)
(br 73
(k 2 3 0xbd2bd51)
(br 101
(k 0 0 0x0)
(br 163
(k 3 7 0x10926cd71a50115485)
(k 5 14 0xaf1a50919c42af45b60d4b40d514e439936b943cb08873dd72c59de81a7a91))))))))
(br 170
(k 5 10 0x16120693a2b452d28aa448a9245eba44ac245cccd35)
(br 81
(br 36
(k 5 9 0x1811ccb122c6bae49b8716ba9f13254a29dc399166b9523ba868392a6b)
(br 38
(k 4 9 0x1134ac5d1646f1ec48a27371dd81)
(br 114
(k 5 17 0x4dc7159d2f53c5cd1d071dc95214839453526f4321d332a493)
(br 29
(k 5 11 0x44d075052b404a2a15150c6730ca3742451702a897249a4e54a5e9992b21)
(br 66
(k 4 7 0x28aa90caaf2547722533)
(k 5 10 0x14940d15255012daa695481ce430e65a2972228b24acd44ac24548918aa02a8a668492b21))))))
(br 49
(br 88
(k 3 6 0x652e4a954495152f7)
(br 128
(k 2 2 0x28aa9)
(br 94
(k 5 12 0x145bb9779ba2aa3a2c51282b91729141c489eea394e359527b1aecb)
(br 66
(k 1 1 0xf7)
(br 155
(k 4 9 0x149505213a4d7255133bcb9)
(br 131
(k 0 0 0x0)
(k 5 15 0xf729c5b19d8132c93122735450f25487aa4d5c4c154e65bd72bfa9e2e68ee5386605ca9092b09)))))))
(br 50
(br 132
(k 0 0 0x0)
(br 38
(k 5 18 0x28289a438119ca74bce94e51535cf72f499abc872267b122b9226cb)
(br 83
(k 1 1 0x33)
(br 57
(k 4 11 0xd6af54d492656149c89af4b91dd07)
(br 155
(k 4 8 0x44d015054951d273bd63)
(k 5 19 0x2bdee43a5e5e962bbada2bc915ca8687a9e9ec4d6322703172a3a6c2be0761226cb))))))
(br 101
(k 1 1 0x113)
(br 155
(k 4 9 0x1127bc4c89a4d633bd0926ab92264d)
(br 73
(k 4 8 0x548a953a048561d092bcbd)
(br 129
(k 3 3 0x5151329281)
(br 27
(k 2 2 0xbd28a81)
(k 5 22 0x3dc7ba2c14dee9ea4a54a0297a563bdcd0753d27424a9d8439d8d4343c5ca6d4729c2e62733))))))))))))
(br 88
(br 84
(k 5 19 0xf707bce4af154ca1fcd52f4948722d03554e50aa728ba92aaa43a428131a47a9490c04c12726d)
(br 71
(k 5 13 0x9112265094a52b47d2547ba2a6932c93136c11c4d1)
(br 92
(br 77
(k 4 9 0x40d0744c7322c77aa2aaa6a8a916a721cad)
(k 5 11 0x871ca44d1656aaaef2952507931cd422e6a7d0fa51c9c9b94e11c8754d372be2b43))
(br 119
(k 3 4 0x21e89aa681)
(br 114
(k 5 13 0xaf22ca3224b795e609262da6640d4e458ee4394a9b28727)
(br 36
(k 5 8 0x1351022b53715494a519440a54a8a72155374a9152964291)
(br 72
(k 5 15 0x26a631358a95381a6ca516b585364de8643a9a52a6644a5e7bc85254e450e6f27)
(br 81
(k 4 12 0x1dc732058b51d6f4bd034cd3954527)
(br 50
(k 2 3 0x358fc87)
(br 29
(k 3 7 0x1215a4eb4cc4718cc1)
(br 57
(k 5 21 0x12129d6340cf74e551344251f5254d4a55848729e8b41d0f22a6d2c699c9ceb)
(k 3 5 0x1543dd1693c5495))))))))))))
(br 83
(br 101
(k 5 10 0x1229312b6310954a428f4542b20454ccc31b0423)
(br 128
(k 5 13 0x9b49c6922c8909b60ab58520503235354cca2916a9a5e54e6eaa902119266090ea9)
(br 73
(k 5 13 0x630e69ba6c89234b99126915ad72f43b2947d0ca911ae8f)
(br 84
(k 5 13 0x914cd3150ca4a621eea34b3dca0d9c874bca1a633728b2111ec109a81)
(br 119
(k 4 11 0x3dd6581ae6a18f6b94f4bd54d33)
(br 69
(br 161
(k 4 8 0x16722b2109d034e5513a50f)
(k 5 15 0x544b2b02aacd4a54f411e1ec723d09204c13632717a1a4aa409cc892a639a06878fa9b))
(br 54
(k 1 1 0x63)
(br 94
(k 1 1 0xc1)
(br 70
(k 3 7 0xc74553d2b4871dce5)
(br 77
(br 59
(k 2 2 0x102c1)
(br 86
(k 3 4 0x4ccc120499)
(k 5 18 0x173034ad074f56154c554d4a54dc7b1a41ccd281903a3b1c608cc39a048728e34a127d)))
(k 2 2 0xe5212c1)))))))))))
(br 84
(br 99
(k 0 0 0x0)
(br 73
(br 161
(k 2 2 0x11f45)
(br 162
(k 3 4 0x26b1348537)
(br 114
(k 0 0 0x0)
(br 146
(k 0 0 0x0)
(br 156
(k 1 1 0x133)
(br 154
(k 4 8 0x3dd37404eb2450743ca5)
(br 42
(k 2 2 0x10a65)
(k 5 13 0x1650817b88fc4a1447b45031ee87a6eef2675514a4d8ca35a8e38a1e81aaa6893777a0e45))))))))
(k 5 12 0x81cd45466b1343d7d2a34558ca3d0ca8ccc4dccb7539525)))
(br 68
(br 128
(k 4 13 0x2bd2b304a5625a363d6770457d2503614d1)
(br 147
(k 2 2 0x31c7d)
(br 153
(k 3 3 0x4e449aa751)
(br 77
(k 2 2 0x28e6b)
(br 99
(k 4 8 0x187116eb204d1394c154c7b)
(br 96
(k 2 2 0x23cf7)
(br 70
(k 3 4 0x454ef1e4b9)
(br 42
(k 2 3 0x438d665)
(k 5 15 0x652f42f503a29731358ddef711ca34f4ad087a3a0f4317232a9ab2a8ea5ad2b0a7b3730281)))))))))
(br 99
(k 0 0 0x0)
(br 147
(k 0 0 0x0)
(br 92
(k 3 6 0x1df515b4ad1c4e5)
(br 86
(br 28
(k 4 8 0x212bd4d4d1124af1e4c1)
(br 119
(k 2 2 0x3dd21)
(br 71
(k 3 6 0x28633a6a7b9a293)
(br 155
(k 5 11 0x5a56f52c8ad4cf716359cda6b1eec162d093452b)
(br 60
(k 0 0 0x0)
(br 38
(k 3 7 0x42a05352644921d89)
(k 5 9 0x7b9474d52687d1432a6a4d4e753095455823692142db40ca93a2894a292743)))))))
(br 64
(k 0 0 0x0)
(br 36
(k 4 10 0x51af43e9c51526a9511d43344cb25e9b)
(br 128
(k 2 2 0x11aaf)
(br 94
(k 5 12 0x5152126a749513bce949a9283a06f714189a4284a1e83a6e989512ad4c3dd2a24d1e83c5543)
(k 5 20 0x1c66e1daa26b8fa931347721c1c4410bc590dc771acef544a33dd263dcfa439227323c9925547))))))))))))))
(br 151
(br 94
(br 153
(k 2 2 0x1130d)
(br 137
(k 1 1 0x151)
(br 123
(k 5 13 0x14d2575129aa5e4d792253d327372e4e5305493a471)
(br 129
(k 3 5 0x42b15214c4c1)
(br 68
(k 1 1 0x10d)
(br 92
(k 2 2 0xe291)
(br 135
(k 3 5 0x19751d3d4dc65ea2c5)
(k 5 20 0x323515e4a5a444154ca5e3dab0e6518dabc882b4d94eb2b53d4dc71344e94c5495cd27))))))))
(br 166
(br 129
(k 5 12 0xf718a4951c7bd84a1ccd39514c998b01494315035112124d5513)
(br 132
(k 4 11 0x2cb4b48493b2d25394ef43d3d4dca7)
(br 92
(k 2 2 0x21aaf)
(br 134
(k 4 9 0xc12bce5122c532d455e487ce525)
(k 5 15 0x19695c056f244e52c2c54dca2abd3944c72b449b9ee9cd2472c9cef)))))
(br 73
(k 0 0 0x0)
(br 92
(k 5 12 0x5450919c733dcc510e9b18aaf162a398aa31ca691ef332a2bb)
(br 76
(br 87
(k 4 10 0x1333acd7454dd0928c8515cf7)
(br 66
(k 2 2 0x102c5)
(br 155
(k 1 1 0x113)
(k 5 12 0x48c0c73197493956b3451328c525314f4ca68a26aa8a344cd1a28fe12851d856b5543121d8aa9))))
(br 128
(br 179
(k 3 4 0x24e84e0d13)
(br 57
(k 2 2 0x12527)
(k 5 13 0x13510aa93146b20d272ec58a8d130ca5da26a994a448f2315025388554962224bb2a4b144efb83)))
(br 123
(k 4 9 0x40a1b7d093092ec849cd4954593)
(k 5 14 0xc5165547065495a689030943ca8c4c65c0cb0cf4629cc48606b1))))))))
(br 169
(br 94
(br 98
(br 56
(k 4 10 0x89a44cec54a949561395031250f)
(br 116
(k 1 1 0x121)
(k 5 12 0xa2f7226959217bdcd6921f49266ef4554712287a6486a1ec09ae65a06a2aca9ba430910f25)))
(br 123
(br 131
(k 1 1 0x89)
(br 129
(k 2 2 0x48533)
(k 5 21 0x2829ba4d855658758d7b3a54b5a5455bd4951d934348acac4adde3d927092265da12a928333)))
(br 116
(k 2 2 0x27b0f)
(br 93
(k 5 19 0x245510f347494b0904e54d44f2a475b0431a1c711094ad0492dcd0d2831326f312a33326321)
(br 119
(k 1 1 0xa7)
(k 5 11 0x131a1c54a3a575152ca0a633326e9990da7c84a8c4ca0a1c95a4aa0aa24a8ca86a6e999a289))))))
(br 166
(br 101
(k 2 3 0x13344d07)
(br 66
(k 5 11 0x13140d2b41d733dcc5524b995a46a56af29298bbc99)
(br 129
(k 4 8 0x21d3321ea71ded7242f721f0731d09)
(br 132
(k 1 1 0xaf)
(br 128
(k 1 1 0x149)
(br 153
(k 2 2 0xab0d)
(br 134
(k 2 2 0xef15ec5)
(k 5 20 0x7baa2bb9d6b0a86a0c4cad3048985cc4d5f2120477cc52552cc74dd491739eaa277c3d2b))))))))
(br 87
(k 3 3 0x11326422d32f7)
(br 76
(br 96
(k 5 18 0xbda626b8f6b6a6e95a9d3d15ccb153431fcf7234eb21513)
(br 66
(k 2 2 0x44cf7)
(br 68
(k 1 1 0xa7)
(br 86
(k 4 12 0x29cd74c52b4dd593a5134f50915cf7)
(k 5 19 0x2a54e48a1e77a12188ee45a2a4398aa79155c9ef0344c4f552cb14e57)))))
(br 153
(k 5 16 0x7fa798a7b92687aa3034959f604ef58ceb20cbb)
(br 101
(k 5 15 0x26f0d3a54f224b12ed0123c815154b5449bc4c12e6f07)
(br 155
(k 5 15 0x9cada9aa865da974913952e9293125254252143d9f126ad)
(br 137
(k 4 6 0x2df77206870f643d3cbb0c70f)
(br 73
(k 2 2 0x21b0f)
(br 66
(k 5 13 0x5dc959cd470e6c514ce520d071eead31c7bc0cb2a06408f287aa4c1)
(br 67
(k 5 18 0x1ec8ac3c3d9472734f87a4239906aa951a1a4a98c0c63cf52b2870120e81bdcc5256770eebb)
(k 5 18 0xb1c1cd720e81a6d9f2b4ef28b0f4f45731d0150c34a0ca1d948f2eceb))))))))))))
(br 94
(br 116
(k 0 0 0x0)
(br 117
(k 2 3 0x87aed15)
(br 132
(br 104
(k 2 3 0x2491ebb)
(k 5 17 0x18b4319d62a569398d815953d2b31523c51bdca8c0cad30440e8260a9c429828326e93))
(br 104
(k 3 7 0x15121d61515671950d)
(br 131
(k 2 2 0xa926f15)
(br 129
(k 3 6 0x1413dca0b1d0d43cc5)
(k 5 13 0x31c43ec73754453c9ca4a62b920ca4cac3cccd6124f0d2825262af710d7baa345)))))))
(br 166
(br 92
(k 1 1 0xe5)
(br 132
(k 1 1 0xbb)
(br 128
(k 2 3 0x9995ac1)
(br 66
(k 1 1 0xc1)
(br 116
(k 3 6 0x1df0f3044920cc7)
(br 104
(k 1 1 0x151)
(br 168
(k 2 2 0x20681)
(k 5 17 0x1034c4588e5235823ea4e3167243a062c4c1b08a7638c1a2c3ceb21f07116492dba9131305cb25))))))))
(br 117
(k 5 10 0x425154f49119652a15491834f4ca5290aa9306bb2c493)
(br 76
(br 66
(k 2 3 0xc73dcc1)
(br 38
(k 4 8 0x194f71ec369e5091471530567)
(br 45
(k 5 11 0x109137072e4912630f21a5cd0c81ccd49206a323d27)
(br 24
(k 2 3 0xa926cf7)
(br 65
(k 4 11 0x1031fcc14548728cc73454923cb9)
(br 81
(k 2 2 0xf7196d7)
(br 86
(k 3 4 0x32ca72e4f7)
(br 96
(k 4 10 0xd707b2a54f034548f22c8d4f4f7)
(k 5 15 0x58c53a4429d0941e965c8637298a0fed62e51231e2a41d2a1edee2a597030f6ac8a76598f49)))))))))
(br 101
(k 5 24 0x87644513058d86906a19a258916a7a6a47ce5035ed51515010d79bc54a1a049cc3d33)
(br 19
(k 5 14 0x28c7287f83a567b8ca42a8a5488986885808e551502a1c0cbb)
(br 5
(br 93
(k 0 0 0x0)
(br 49
(br 99
(k 0 0 0x0)
(br 81
(k 4 9 0x95c0d3958d2724d3743565)
(br 178
(k 1 1 0x85)
(k 5 12 0x49f070d194ad2c47909b35e06b912737202498f78191e8b2068511554485a4a8a939821d89381))))
(k 1 1 0x85)))
(br 67
(br 66
(k 3 4 0x31ca92b507)
(br 147
(k 3 4 0x4553939525)
(br 161
(k 2 3 0x4496303)
(k 5 17 0x8343cc74aca08913970a95aa2caa122e4fa339524e5ee41c8322d0f4c5021ee8a1260263c0cbb))))
(br 147
(k 2 2 0x1ec85)
(br 135
(k 1 1 0xb1)
(br 177
(k 4 10 0x4e48b124a351535494c74cd7d)
(br 61
(k 5 18 0x1ae249079c9822a602bb89b63a9228c63ae6a235d1703215674f5250b68323d37)
(k 5 12 0xb0a935120649b16d4a96868930720f6749499a1a92a57732868b)))))))))))))))),
(br 163
(br 73
(br 101
(br 104
(k 4 9 0x24433aa6569329991e1baa4e5)
(br 114
(k 5 13 0x2faa53365d6b23cbb0dc4797aa52545ea1c7f14a1fe1aa3)
(br 66
(k 4 7 0x11b2ae2461e52a9699a8aa9)
(br 138
(k 4 8 0x2b45897a2c4ab35314a330491)
(br 72
(k 5 18 0x46c7f183548fe58a8af743d1f4cd3719c7ba2d5f53cc1146bd28a87102eb)
(br 67
(k 0 0 0x0)
(k 5 16 0x57e66a8a3e62a1e41ca2c366a8d8cea922c54a5447ad25161a1da94609ee92aa2a29d2bd5347d)))))))
(br 93
(br 81
(k 5 14 0x7f2242713d4d234532f4a50fe8ab0e2f68a99aa2c52043fa54b9bac8f)
(br 88
(k 5 12 0x12b491d6d11362db957323d570af3347c8d88db96cf4d26a83c3cef)
(br 153
(k 4 10 0xbd05ac0a2a349024799d573ad4d)
(br 143
(k 1 1 0xa5)
(br 67
(k 5 12 0x2541047671184395368122438a454d20ebd1220ece242936a534531)
(br 94
(k 3 4 0x28ae923c95)
(br 169
(k 0 0 0x0)
(br 123
(k 1 1 0xa5)
(k 5 19 0x5357b5454921f733bd5729a5704dc1d4f5ed0d5dc8f16c6d55d59a4a9684a8a87907b99d783)))))))))
(br 94
(br 82
(k 3 6 0x3950934531244d7)
(br 123
(k 0 0 0x0)
(br 116
(k 1 1 0xa3)
(br 141
(k 3 7 0xcec34894cd03254c1)
(k 5 15 0x424e5544814548f43c5510ead25486c0c40e8aa9a1a4aa9c7d28ad714e928fb33)))))
(br 96
(k 5 16 0x8926c81b5d454dc850e46b9554f22c710894d952149168fa9b8089b408e2a79ef0d1fc57234ad)
(br 83
(br 68
(k 3 7 0x9b40c8d4dd0d244ef)
(br 119
(k 3 5 0x26d0d2c49aa0491)
(br 134
(k 5 11 0x3426508b9ca82c509acd1036525466a1301535912bf31)
(br 178
(k 5 11 0x5150335c8dd258b12b773944c97c54d4c549512b507494658d90940a068729395)
(br 166
(k 2 2 0x27303)
(br 114
(k 4 9 0x15f21c6d22ca5162571f49113681)
(k 5 14 0x46c0bf1ba4a06d9aa48b62cd74c5372065726a6ba0eb7ac2a9b669b8814db161b20791)))))))
(br 141
(k 0 0 0x0)
(br 155
(k 4 12 0x11509951d0d5352d1f60d3334509534ef)
(br 169
(k 2 2 0x13333)
(br 143
(k 2 2 0x2b4c5)
(br 81
(br 166
(k 4 14 0x43d514cd033ac5525501314d75150959d0d)
(br 86
(k 3 4 0x133203453dd07)
(br 162
(k 2 2 0x2a503)
(br 76
(k 2 2 0x1aec5)
(br 135
(k 4 7 0x11f393ac58c95314f533)
(k 5 13 0x3144252554aa29ea2b073448915c44ac42c60e928da3caf666a2a8492a68a1a8f))))))
(k 4 9 0x10f034e5152554511f3316754c34ef)))))))))))
(br 129
(br 152
(k 5 13 0x18e45df49594f6134f0132b532eb43286b0b2bb918f4d17263c342fbdc87af4cb)
(br 101
(k 4 9 0x17a58a1ab0a93351629140485)
(br 128
(k 5 15 0x31240861624a32255163a1a2a6da31d519a8a78acad5325653d0c54ac4d7)
(br 104
(k 5 23 0xc72be5ae8633b0aac8ba3eae45f265533bc832348aa6c9547c58a946b1a4a9434bd)
(br 99
(k 4 10 0x115294a31134326ca92f4814d561)
(br 143
(k 4 12 0x2b444aa29a90a3895a338fab928a812a553)
(br 134
(k 4 12 0x26aa2a1f79684956456514eb91c4b2cac89)
(br 162
(k 4 13 0x2a2b297a28a6a3e85554b3ea79d72b43cf7)
(br 141
(k 5 14 0x506d2313079cb86a18a9bda9c4da24830baa829b2db3485152d3af658912bba4458e34f7)
(br 135
(k 5 16 0x33f392648d56491394a50c8acf4950c5d564815c94aa759489254852f4a9)
(br 156
(k 4 9 0xd393641c1c36afaa89eeb594aa33bc8b)
(k 5 13 0x524cd3954b14f091ae2caa71fc891634995a86429eeb958c33a9284c5411d4f53))))))))))))
(br 81
(br 107
(k 2 2 0x2148b)
(br 101
(k 2 3 0x9cc3515)
(br 134
(k 3 6 0x41d4543d2734531)
(br 63
(k 4 8 0xecc542b94a2b454950c8b)
(br 131
(k 2 2 0x58535)
(br 176
(k 5 19 0x4f432b152549ca733495b94d123c3d3a4b1615012a349225314e535)
(br 128
(k 2 2 0x2a4c7)
(k 5 13 0x395354c57d22b491cac72823157a589132b139a2952988a6639a2455127585caf58ab59631f))))))))
(br 65
(br 101
(k 1 1 0xbb)
(br 107
(k 3 4 0x17a47aa4c7)
(br 41
(k 0 0 0x0)
(br 161
(k 3 4 0x2ec9b29ccd)
(br 131
(k 3 4 0x29cbd4551f)
(br 164
(k 5 15 0x31cef3dd53224d147d2b2e44dc54cd26551294bd)
(k 5 18 0xa7125315353ac7153d3954a0268a4f45264953dca5236c1a6a86aca74a628aaae9c97268aec9b)))))))
(br 49
(br 169
(br 131
(k 4 10 0x7b47c86b2cbd4ad433dc853acd7)
(br 101
(k 5 15 0x2fa7a5e912748f6ac9d6910c58db94d12b50121531)
(br 107
(k 3 4 0x18f17b4931d73)
(br 117
(k 3 4 0x28abb4acb1)
(br 66
(k 5 16 0xa2cad0f3bc7b23c914c47f3dd1f2f499176a5404ad)
(br 77
(k 1 1 0xbb)
(br 71
(k 1 1 0x91)
(br 41
(k 1 1 0xbd)
(br 99
(k 1 1 0xb9)
(k 5 14 0x11f1d292ac2a1aea8d92a2f54abb2b4988a74c5095ea0286a2d390694e4a9395512ed4e8fd2499))))))))))
(br 101
(k 5 18 0x1ca4ad8d150e54e5a353aa25061a80c6c0ecfe993acd12145ea949cab48f1cb4522b1f1cb73)
(br 107
(k 3 4 0x5ea9c7f1629b)
(br 66
(k 5 19 0xa0a629b4aca5244bd1527d314955cd4547cf73bc9923cad29301)
(br 61
(k 4 8 0x10d539724d9ca489a45954e449ee8a922bd)
(br 71
(k 0 0 0x0)
(br 77
(k 1 1 0x67)
(k 5 14 0x915ea8a3faec639a495455012e4b12648fab42f541b1a7256a624d572959de86a024ca92a7))))))))
(br 94
(k 5 19 0x11521d0cb9214a514f0923c7147cc53dd6934491395451eccb)
(br 143
(k 1 1 0xcb)
(br 101
(k 1 1 0xad)
(br 83
(k 1 1 0xcd)
(br 177
(k 3 4 0x1016391743)
(k 5 21 0x176c73447f49465404f73156b1ed0d5cccd395692448f0c729b5cb9054b1c95aee8685)))))))))))
(br 101
(br 84
(br 117
(k 3 6 0x4f5574dd3323c37)
(br 82
(k 4 7 0x4f447bdd0147d074cc37)
(br 76
(k 3 3 0x3dc215ae7f)
(br 137
(k 4 11 0x10120465244bb13c8f495773951b)
(k 5 15 0x1af332b4c55453d53d0729f1b0bf7750d0147c424c695236b1)))))
(br 114
(k 3 4 0x9129d43122c5)
(br 86
(br 104
(k 2 2 0xfe6d)
(br 132
(k 1 1 0x101)
(br 128
(k 2 2 0x5d535)
(br 131
(k 2 3 0x8abad1f)
(k 5 13 0x4f47f071abc54909159a8feac932a593598bdd254cd1f22a9a9eea6a3e99a72af8ff3726281)))))
(br 66
(k 1 1 0x8d)
(br 104
(k 2 3 0x4de42b1)
(br 76
(k 2 2 0x2f4c1)
(br 96
(k 4 9 0x1434552a23eea8697b2151471)
(br 82
(k 4 8 0x610eec54c499ce4489c48d23c95)
(k 5 18 0x3a53908b254c6ca9d2a8a9aa2a2a488534dd8a29cf65ec85251c5091170d)))))))))
(br 93
(br 77
(br 141
(k 3 3 0x204712bee5)
(k 5 11 0x17529a1c502849a2868c12275142706434aa7739440951a2a12868fea1a1c54a12ef))
(br 67
(br 59
(k 3 5 0x409c4a931521)
(k 5 16 0x5ea6a4886a869022a8c63f962528821d152a1a1e1966a5ea3e4788f579c42bce252a242bce2d1))
(br 94
(k 5 12 0x1cc9ea6af743d3330f3728a1e9dc8114a62aa444b043bc2fb26f757a1e3ba3c95)
(br 49
(k 5 11 0x12121b0f4c5735451b33ea7aeef750c9bccc3eb051f)
(br 66
(k 2 2 0x3bca9)
(br 40
(k 5 11 0xe2b12427d08bafa94892be478be9514ac5304811a247aa4344e248a1a4095237)
(k 3 5 0xaf34495394c5)))))))
(br 87
(br 143
(k 5 15 0x1417b8f2a7c24d14d45ec545522ae94cd49267032ef072f731)
(br 94
(br 67
(k 5 12 0x2b642539d640e0e1ec6d2561c869eea7a37134c4d1)
(br 98
(k 3 6 0x912268da6f211c4e9)
(br 138
(k 3 4 0x551c4b3c6d07)
(br 161
(k 1 1 0x11b)
(br 131
(k 1 1 0xf7)
(br 116
(k 2 2 0x11b21)
(br 56
(k 1 1 0xf7)
(k 5 15 0x2a5352429accd79594d156531494d9a9f3d1337ba7aef55c77cdc42a4aa8a8b090ad9095313))))))))
(br 76
(k 5 17 0xa922699cd53d21d0746d0930454d1454a14a5226e550c8b344898718190a60a6653a6f15)
(br 131
(k 3 5 0x1daa46d39537)
(br 134
(k 4 12 0x91272908e24da869ba4a9a98a2d2a4d1)
(br 155
(k 3 6 0x1ee8a9456952d33)
(br 71
(k 5 12 0x1334f58753ca293543bdd2123428c548ab44d74249b)
(br 141
(br 104
(k 0 0 0x0)
(br 84
(k 4 7 0x4cc7ba1cb13158317c9b)
(k 5 13 0x9eef2929ea1d431bd4390356aaa99a7b3507a43a9ca8d3462c84c12349b)))
(br 132
(k 0 0 0x0)
(br 165
(k 1 1 0x113)
(br 137
(k 5 10 0xc50aa628e6872c49a951a287390922f71a27286c370e6a6b5ca9)
(k 4 11 0x267030b1a690e458b67334468e0ca94f557))))))))))))
(br 98
(k 5 19 0xf246d5286a668fa6e2a50280a9a92962749162a88b90a9c5321471)
(br 83
(br 70
(k 4 12 0x12cad1dc812947d26c570d49122c7b)
(br 72
(k 4 7 0x1364ccfa8f9162b8dac1)
(br 119
(k 5 12 0x21c7b2369918c39a82ad40d1f23e8dc2440b944c9ae438e6790f34d0aabd)
(br 84
(br 94
(k 2 2 0x552cb33)
(br 67
(k 4 13 0x4ca55011eead5444d22c611e48111f251dc55)
(k 5 12 0xd73289986a0e631ec4c902478465146c4c9163d97c32a1eaca7a58a42928aa66921568f69b)))
(br 77
(k 5 23 0x90c6d07af8f6ab8363ba6e1cc5ac19328184a349572da1e1f4c21e501266cd8695ac119487)
(br 86
(k 5 20 0x1099a73236b3a4aaca829caca34873a8a2a41a62bba0210699d7e6a4266e83a3e6326a39)
(k 5 13 0xbd30537182394350355d073dd1f4cc5e9ec3e98351)))))))
(k 5 15 0x8086f15a58a4b5f998b143a9703435374f4a6c1c6695260a8a8690ab6c3c3ca9509))))))),
(br 169
(br 178
(br 137
(br 117
(k 1 1 0xd7)
(br 107
(k 3 3 0x4d454d14c7)
(br 173
(k 0 0 0x0)
(br 119
(k 4 12 0x2dda47b9b58f5fd7b11c571dd2553d0f)
(k 5 17 0xf726f6958d4b5ec4718c5a66f3126cc5495350277b88e4db5f6753c8710a98b1c9ba8b0f)))))
(br 135
(k 5 10 0x7918f4510277c25332c452ab492b649ca8a99d453520eeb)
(br 119
(k 4 12 0x2fef729d254754324ce52c4e959d33)
(br 128
(k 2 3 0xf74fceb)
(br 116
(k 4 8 0x20f2b4dcc5394f752d45)
(br 114
(k 1 1 0x137)
(br 158
(k 4 9 0x13f50cb1344a94d54b4dd45)
(br 165
(k 1 1 0x87)
(br 88
(k 5 16 0x474ad4e4f71f4d74c55d5bcb3a727bcdc3fb45254fca5314a9)
(br 146
(k 3 6 0x4550d4d5434253f)
(br 153
(k 1 1 0xf7)
(br 159
(k 4 7 0x43abd45644d730eb6c24eb)
(k 5 13 0x1b3075a57b1ef372130d4c45ddbcb6a2ab1d14eb3154f20ec39ee87)))))))))))))
(br 164
(br 135
(br 108
(k 0 0 0x0)
(br 153
(k 0 0 0x0)
(br 92
(k 1 1 0xa1)
(br 41
(k 3 5 0x1475454d29a8123a87)
(br 131
(k 2 3 0xbd24d21)
(br 166
(k 1 1 0x121)
(br 167
(k 4 12 0x8ab4b6b28ee52950d56d814f535514ef)
(k 5 10 0x4745ed1c731d69ba4c9bbbc72a957156c77a6b451d72b))))))))
(br 119
(k 0 0 0x0)
(br 146
(k 2 2 0x2a307)
(br 162
(k 2 3 0x874f54b)
(br 165
(k 2 2 0x4cd0d)
(br 158
(k 0 0 0x0)
(br 128
(k 4 8 0xc1bda1aa6ada7ba5721)
(k 5 11 0x95a6eb784cb5cb199db4e5060c56437b2673522a066812be0e6bd0c6bd44959d331))))))))
(br 128
(br 206
(k 4 12 0x226f7294c54fceb51d0f1e49d4758f)
(k 5 18 0x9f95b61d6952cd75ed334dd0990a6a98a1aa392162e051d26b0f))
(br 192
(br 108
(br 162
(k 0 0 0x0)
(br 82
(k 4 7 0x5753d4c4bd5c4c510f61)
(k 5 16 0x861256a732122a8553429cd4c121ad717a9abdc90c3c2be2aeb15ab107162a9a289833d26b31)))
(br 101
(k 5 19 0xa50af35d632766ec53acb12db3f234875453551490a9f1310f4322b473a4e5)
(br 94
(br 96
(k 4 14 0x2154531d474fd2b4cd0743d093950d29cd7)
(br 107
(k 4 6 0x12689aa46d4d486a7b09)
(br 123
(k 4 10 0x1df452a5334350721cb929509)
(br 41
(k 5 13 0x18b1343d074853d242a6a8a9e9cb5d22483ba449ab487bbc74cc533)
(k 5 19 0xcfa1a75a8e77a66a88e35b39490973152133d1e54b28ae947431e8b1321a4de2a72a5699d0531)))))
(br 114
(k 4 9 0x11511b214253d16c3dcb6a7a7ac9bbc9b5753f)
(br 162
(k 5 18 0x2846088726af75798e758c187aee53c5430626ef1ef475348aa753d475334fca9)
(br 96
(k 3 4 0x1431544cd7)
(br 116
(k 4 9 0x16d4853724ca55349d44d0f)
(br 107
(k 3 4 0x10d44c62c8535)
(br 142
(k 3 3 0xf730f2120ec5)
(br 80
(br 84
(k 2 2 0x266c5)
(br 154
(k 4 11 0x27256a262487f46936b4c54991f4a5)
(br 166
(k 1 1 0x131)
(k 5 11 0x21ec2235ef0926449ab5132db9d5c5510e289843abcb91728d2a8f79886d758f7848b94ccff15))))
(br 168
(k 0 0 0x0)
(br 69
(k 4 10 0x1156746d10f0d5ed5b4fc8326ceb)
(k 5 11 0x59c9352d354c486e4c4d89ceb2b2c9ccc59d933af0f2b2cf13)))))))))))))
(br 116
(k 5 13 0x2b68a3dd0abd26b2150d3f15f072bb39274aec549bb2c9b)
(br 199
(br 63
(k 5 16 0x27b0f484b13dd4f24d434d4834c5152e51d4cce5)
(br 135
(k 3 5 0x475092ef8756d13)
(br 159
(k 5 15 0x4353d21486c85354548ad4452bacf74c48b494b13954b)
(br 131
(k 5 9 0x2bc5ee86a7a7ad92c747213390b6cb172cb9d64daf6a89ef33)
(br 153
(k 2 2 0x3bcf7)
(br 101
(k 0 0 0x0)
(br 173
(k 2 3 0xbbd3d39)
(br 161
(k 2 2 0x4ad47)
(br 163
(k 4 10 0x5b57f614c54f5356759909d15)
(br 138
(k 3 3 0x4e495cd541)
(br 114
(k 2 2 0x26cc1)
(k 5 22 0x9c87bd9d2b21d4f21593b4b0e53a7a6cbbd632d36d4d48ed455d5ecc730eb7a6b2121377))))))))))))
(br 153
(k 2 2 0x43521)
(br 135
(k 5 14 0x874848e91652a9a869ca4e9824de75614e4c8cf4b1)
(br 114
(k 5 18 0x90af531514c73dca751d252253f20cd126c93574ef2270d)
(br 137
(k 5 16 0x4dca0a6e75a2a98a964dea2bd1eea1294a7b149d4d4c74950d)
(br 142
(k 3 3 0x286bd28707)
(br 108
(br 146
(k 4 11 0x1092953528541515395853f4f4b1)
(br 168
(k 0 0 0x0)
(br 82
(k 2 2 0x14d092ad)
(br 162
(k 2 2 0x484f7)
(br 107
(k 2 2 0xc52db21)
(br 165
(k 0 0 0x0)
(br 152
(k 1 1 0x115)
(k 5 16 0x554608aad0e42b096224dd7b92a442bbccea729f8a24293238a8ea693a40a82b1a7ac522b35))))))))
(k 3 4 0xf712ba7a6315)))))))))))))
(br 153
(br 108
(k 4 13 0xa32c48522b2743c3cd2cf71ecc52947d514eb)
(br 162
(k 1 1 0x11d)
(br 131
(k 4 13 0xb12f4bb2a4c13dd25295512147d63ceb)
(k 5 13 0x9a9d658e1acb1aebd24b1d394435970154465ae30f13685162b1982a121af7))))
(br 161
(br 128
(k 0 0 0x0)
(br 101
(k 2 2 0x22b0d)
(br 156
(k 1 1 0x135)
(br 142
(k 4 10 0x21caad650d4f48abace92c5075f525)
(br 114
(k 3 5 0x9b53ca54950d)
(br 116
(k 2 2 0x49ca1)
(br 146
(k 2 2 0x15129315)
(k 5 16 0x1b2a8d54bd302b69368495a6ca622b6b21e58249c545262aa115a38982b114b4d1433d2c735))))))))
(br 193
(br 65
(br 73
(k 1 1 0x15b)
(br 101
(k 1 1 0x115)
(br 128
(k 0 0 0x0)
(br 116
(k 1 1 0x115)
(br 142
(k 3 4 0x95c550d1ef07)
(br 66
(k 3 7 0x115284f7544c531c7d)
(k 5 17 0x14f59cf7554d14d53d5acb5d6d4d4e495c1c35db284a0f0d30293e3c8abac4d93d75c949594349)))))))
(br 81
(br 92
(k 1 1 0xe5)
(br 132
(k 1 1 0xad)
(br 128
(k 1 1 0x145)
(br 114
(k 1 1 0xa5)
(k 5 15 0x51474d724ceb5854d4e419d8a9548575a966cb2c95aa48ec946b9b30d22b3723aa29b2a517ae9)))))
(br 149
(k 0 0 0x0)
(br 147
(k 2 3 0x10d4554f)
(br 92
(k 0 0 0x0)
(br 162
(k 2 2 0x3bd6b)
(br 164
(k 3 3 0x4755122b37)
(br 199
(k 4 9 0x58cc15c59d56d3917b07504d7)
(k 5 12 0x32c7588388d271d163151d709284f71d6d91627ba7a6394aa5a3a80b5c849d69b1b23661e87)))))))))
(br 73
(k 2 2 0x1b2d7)
(br 80
(k 2 3 0x92e6d0d)
(br 177
(br 49
(br 162
(k 0 0 0x0)
(br 131
(k 4 10 0x454c5545493451d434e9214b9)
(k 5 16 0x10f3655d395511cb092c4c51b2b5cdc2f61aa6bdd3f4545297ae926ab0bac47509879d7251b339)))
(br 41
(k 4 12 0xe91d23a4fea31ca9d4d53d1ad4b4dcb12ecf7)
(br 164
(k 4 6 0x24e5ec3ccdc1c5e9967b106d9)
(br 135
(k 2 2 0x1d6cb)
(br 61
(k 5 17 0x36498a2a92af4eb5151d22c7f214c70ccb1304d139537)
(br 69
(k 0 0 0x0)
(br 142
(k 1 1 0x17d)
(k 5 13 0x10d41c35c367b81fc3665924e551a8a41d319f8c5514c74d4679b0673722a75a8a639cb5120f25))))))))
(br 92
(k 1 1 0xd1)
(br 107
(k 5 16 0x7f56b648f20ca54754941c652250152c7b152c523ab1)
(k 5 11 0x3a5012931d2730d5ec68c2423cacd92f70745537)))))))))),
(br 132
(br 123
(br 84
(k 2 3 0x13b21521)
(br 144
(k 0 0 0x0)
(br 69
(k 3 7 0x1451b4935ed4d2f50d)
(br 134
(k 2 2 0x1552ca7f)
(br 119
(br 93
(k 2 2 0x15f45)
(br 155
(k 3 3 0x47c31a9539)
(br 189
(k 3 5 0x16b5854f14d93)
(k 5 16 0x256732d221e5ecfd3c95d456b4e4a290d7f5dc2767364e56b4ad76f4fd4710f1f0e67f2762b))))
(k 2 2 0x5147f))))))
(br 144
(k 5 14 0x41c7f284c12b55d21c9b27ac8d14a931e8dd549bc7caadb4a2b1f51)
(br 151
(br 65
(k 4 7 0x61c53a4cbb2bccb21547)
(br 143
(k 2 2 0x15287)
(k 5 14 0x9b29ca9344536dd430816e5657792586b64536cad7126af10e49af4cb30f372b65386f3b)))
(br 155
(k 2 2 0x58d39)
(br 168
(k 2 2 0x10724b1f)
(br 143
(k 3 5 0xaf1fc54ab2a68fe87)
(br 158
(k 5 14 0x46c8db649f3bc9b14a85554cb2bc5ea86778339faaa65a1d6d57c43a9eb098f3b17b07)
(k 4 8 0x2a47f4acaf3bcbb32cd9))))))))
(br 119
(br 157
(k 0 0 0x0)
(br 108
(k 2 2 0x1372f)
(br 155
(k 0 0 0x0)
(br 159
(k 2 2 0x3a51f)
(br 163
(k 0 0 0x0)
(br 107
(k 1 1 0x11b)
(br 143
(k 2 2 0x28345)
(br 142
(k 5 16 0x15e2bcbb57d261248742acf1b085bdd256f08543d44eb2cb3915f2b28b4329cc7)
(br 172
(k 0 0 0x0)
(br 156
(k 1 1 0xeb)
(k 5 22 0x2f5eea8a92b2b1ec39363dd3a23d829e9d63ad8e588fe3de5eb4ade1eec2a874531ece539531b)))))))))))
(br 128
(br 143
(k 2 3 0x12147535)
(br 154
(k 1 1 0x13b)
(br 134
(k 1 1 0x165)
(br 144
(k 4 13 0xad276214a1c0a566bb3a97a7e659eebdd1475)
(k 5 21 0x4d8e950ad297962539ee6b8855499640b1a68c6ca4a4d37237333038f0ebafd756d28b3b)))))
(br 143
(k 1 1 0x11b)
(br 134
(br 138
(k 2 3 0x9d484f7)
(br 92
(k 1 1 0xa1)
(br 63
(k 2 2 0x4c4cb)
(br 152
(k 3 6 0x4fccca154bdd2f)
(k 5 14 0xe51eed94bc22d676ba72ac88190967439352f9ca92942a9102556431d0af32e3a97a7f43)))))
(br 84
(br 154
(k 0 0 0x0)
(br 108
(k 0 0 0x0)
(br 78
(k 0 0 0x0)
(br 80
(k 0 0 0x0)
(br 157
(k 0 0 0x0)
(k 5 17 0x9084ac299f55e3fbdc5f51c5889313d1e3fa1cd12ca9b15ecb08f41d5e4391c58b5cc78dc758f))))))
(br 138
(br 77
(k 5 10 0x3a410e76c70933fa1ca7236d90feb12769d14958b4483926749caaf)
(br 87
(k 4 12 0x75a563de8a710dcd9274932f533484e5)
(br 101
(k 1 1 0x7f)
(k 5 13 0x28483e3ca18a4c84fe4f9a2b90e33b24c5c9d6bd1725ea4243a7e72a924c9ee6393b3529ed9))))
(br 108
(k 0 0 0x0)
(br 157
(k 1 1 0x11d)
(br 146
(k 5 19 0x31c7f8dd24c15a55d4dd334e53f2c4cb50c8ed9474e3d355652f)
(br 78
(k 1 1 0xeb)
(br 168
(k 5 15 0x71182e926cb1484439fd07614754d58f27d39344e5)
(br 154
(k 2 2 0x48507)
(br 101
(k 3 6 0xfa318e26895f1b)
(br 87
(k 1 1 0x11b)
(k 5 20 0x7bc84a48a4a0e478be9fc84eb51c49b1ea3cf4d70cd694e4b121e8641c63a87494d8e31b236a1))))))))))))))))
  ⟩

set_option maxHeartbeats 0 in
private theorem cert2 :
  ClosedState 0 238 (0x9000002000c010000000000000000000000000, 0x20124d20b0480082002000000000000000000) ∧
  ClosedState 0 238 (0x8000000000002000c010000080000000000000000000, 0x120124d20b0480082000000000000000000000) ∧
  ClosedState 0 238 (0x1000002000c010000000000000000000000000, 0x20820124d20b0480082080000000000000000000) :=
  ⟨
(br 55
(br 81
(br 132
(br 137
(k 4 7 0x15301315272f4a2aecd9)
(br 193
(br 117
(k 3 6 0x4cb14b90fed12a49b)
(br 79
(k 4 12 0xc78d6af51ca920ccb2ec7f2bb6536481)
(k 5 11 0x1212f4e524e869023154a512422b50ea92ca9b1365497a6b2ee2f64e9bcec9d9cab90f759e5743)))
(br 163
(k 1 1 0x127)
(br 114
(k 4 7 0x11abb1aca19c4a92747f)
(br 98
(k 4 7 0xbd485271dc4cc34c9a1c67d4a7590ea9)
(br 146
(k 2 3 0x1672f577)
(br 155
(k 1 1 0xcb)
(br 157
(k 2 3 0x11f4ad67)
(br 194
(k 2 2 0xf7326a9)
(br 205
(k 3 3 0x2a54528abd)
(k 5 12 0x127ada879362cf757c9f3263db453f4ac6c8a9a295d59cf71fc4d8bcb92a539b29b18f9976b)))))))))))
(br 143
(k 2 2 0x11d202a9)
(br 159
(k 4 11 0x4c4869b2c9c9c855dd333ad454ed25)
(br 168
(k 4 10 0x44cd14ed5d4dd2b484d93dd27)
(br 134
(k 5 10 0x664aeabd1d26ee52cad951c3bbdcb92732b1b331)
(k 5 18 0x28a4f98a4da1e4ec053328a811e4bd44d252a4afb9539574d9))))))
(br 93
(br 137
(br 108
(k 2 2 0xef2730d)
(br 147
(k 4 6 0xd12cb0d212bd545451cae9)
(br 119
(k 4 15 0x850cd71435694e51f12d4356d5363c572f49f)
(k 5 12 0x29a7c4e6d287cdc57d149ba6c27dcb332ca8346c8f84b1d99c468c554936872ce4e50f8f))))
(br 135
(k 2 2 0x17732737)
(br 33
(br 141
(k 2 2 0x21d27)
(br 155
(k 1 1 0x153)
(br 57
(k 2 3 0x16749cef)
(k 5 14 0x101434b3a7eb7b3743106f72879312c5347c2bc7ba1c5384a9280a7f533acd928a36962659b347))))
(br 143
(k 3 6 0x5782fbdd070959d1b)
(br 108
(k 3 3 0x28f2710f09)
(br 65
(br 153
(k 4 8 0x85475452f58523765564eb)
(br 141
(k 4 12 0x5e8da1b90aa38ff6717cef293274c4cb)
(br 201
(k 4 13 0x27b6721eca358af093dc6d1fd2163d49)
(br 164
(k 4 10 0x10d1d71d03bdee1aa2a7f2751d2554553)
(br 169
(k 3 4 0x4749b42567)
(k 5 15 0x2845ad42bd2bcf70ef4ad674e56d2e6ca8e89b2bd273be8a9090dc78fe1ddd783306cb))))))
(br 67
(k 0 0 0x0)
(br 141
(k 1 1 0x153)
(br 153
(k 4 9 0x147066436c29caa327565253ad45)
(br 77
(k 1 1 0x127)
(br 101
(k 2 2 0x51d09)
(br 25
(k 3 4 0x15246aceaf)
(br 161
(k 5 11 0x47454ce67593a9585357c252151d490a13f9a301)
(k 5 10 0x485514fd4559c9d08d5786e75a423f98ab3a8f09))))))))))))))
(br 67
(br 163
(k 0 0 0x0)
(br 107
(k 0 0 0x0)
(br 63
(k 0 0 0x0)
(br 135
(k 0 0 0x0)
(br 117
(k 1 1 0xaf)
(k 5 18 0x3bc9c86c9a7e35aee8f9ee1097ba0ea62a636394e62dabc152af46ece729debbc4c7936485))))))
(br 63
(k 4 11 0x3de1287a1a588d66c9969f46d1f)
(br 87
(br 137
(k 5 11 0xe50ad41d9c4f9accb54c1aed33724e998dad726e9b2a6d91b2eb)
(br 153
(br 146
(k 0 0 0x0)
(br 116
(k 0 0 0x0)
(br 157
(k 0 0 0x0)
(br 141
(k 1 1 0x13f)
(br 162
(k 0 0 0x0)
(br 86
(k 0 0 0x0)
(k 5 19 0x14d29aa48a4d9d5f5964e59682a1c34d5e14852d31d544a4b94aea3b5323abd112b94fd59242eb)))))))
(br 77
(k 0 0 0x0)
(br 169
(br 117
(k 1 1 0x53)
(k 5 16 0x137468d1a8c24a2aa489154b10d7869969caf6c5087671b29bc7c84b94e92631d11d7bc6d3f))
(br 101
(k 4 8 0x50c770ec57265371cd3f)
(br 76
(k 0 0 0x0)
(br 217
(k 4 12 0x7ba027491f27a0c734fc5b1ad3b3651b)
(br 155
(k 0 0 0x0)
(br 53
(k 2 3 0x1934251b)
(br 45
(k 0 0 0x0)
(br 108
(k 0 0 0x0)
(br 141
(k 0 0 0x0)
(br 142
(k 3 7 0xa52a47b27c572c531)
(k 5 10 0x84a02293839396f50dee989d674a0c4353141b5c56d77419622b847d0620e57837ba7653))))))))))))))
(br 143
(k 0 0 0x0)
(br 137
(k 5 16 0x7d3150d16c6b26ca518acb2e4d71d5012c4a11333b97aa9a6e9c9de6bcecd9)
(br 33
(k 0 0 0x0)
(br 141
(k 1 1 0xa1)
(br 135
(k 5 9 0x29333234891ecb10e6359624ea124cca65c9d69f)
(br 65
(k 4 6 0x9f3dc868cb80aa4b913e9d10abd)
(k 5 11 0x10d1b30910d999ee449b24e93b1cc9b4cea62f5d65ca7c1ce027b9124289b35cbd29972589d71d))))))))))))
(br 79
(br 137
(br 128
(k 5 12 0x9d1b4554ecad5351d554850ce93912b2d1484e34c1)
(br 88
(k 3 5 0xaf8eb9472ba4a1)
(br 98
(k 5 12 0x5445ebbd5329f3b0f6cb0e9a794fd4af235994225cb850e30d4f4a8a0442a849b)
(br 107
(k 2 3 0x65c34bd)
(br 68
(k 4 11 0x7715ed13bcad284bd1cb2563d0d1a2b2c9d37)
(br 116
(k 3 6 0x1312b5391ac8d24eef)
(br 157
(k 3 4 0x2ef934cca3)
(br 155
(k 3 4 0x24b2d6517b0f)
(br 87
(k 3 6 0xd1137b54c4ad5ad53)
(br 80
(k 4 11 0xef4357163d3366c551b553304bd)
(k 5 12 0x3947298366d965ca4e2f49d21cef394b926da29290fa9aec59d770d)))))))))))
(br 116
(k 5 16 0xa720d53a4a7665aca5167e2158b012752557539544e5)
(br 132
(br 81
(br 84
(k 3 4 0x32cc518ad7276a5)
(br 101
(k 5 13 0xbd0bb2650ea1b1493abc2f1ac7f4dceb18ad70d73b)
(br 63
(k 2 2 0x48485)
(br 93
(k 4 15 0x60cee178d61989e9c93ac5494531e48166cb9)
(br 86
(k 3 7 0x38b644d20d252f49d)
(k 5 16 0x316ba98a861b2e4d73dc5755e75932d1b365ea862a95d4740462b64469ac7b8bd62a0c81))))))
(br 157
(k 5 12 0x29cad94e4eb06a58712a5eea1d4ceb1366b49ccb)
(br 101
(k 5 12 0x3fa0c418bac50d72f4d1c18ee3f9ad37364bb29d53)
(br 117
(k 2 3 0x8728483)
(br 65
(k 5 16 0x314628d68086e2d94a7b9de508ae494fe3154e2a57a40d9521)
(br 94
(k 4 7 0x2343e9426090a731ac99)
(br 209
(k 2 2 0xc5182d9)
(br 53
(k 4 9 0x26e8a9f93ab0a7a92b64b393765)
(br 59
(k 5 19 0x16731656ccb064e8ca53aecad2a4af21d9f08529bdc230ccd71ee7b)
(br 213
(k 2 3 0x52b6565)
(br 161
(k 5 11 0x127082b28ef14e4ebb35ca751c9d1b2872ca5095e330e6f7)
(k 5 18 0x1764d93a60972578e23290a2985e56a9e73136d71373751c9b9def7))))))))))))
(br 146
(k 5 13 0x13f1498eaca659830f2a331293452bed93bd433ad3b)
(br 114
(br 94
(k 1 1 0x89)
(br 66
(k 0 0 0x0)
(br 157
(k 1 1 0x133)
(br 81
(k 3 6 0xcb18aaf234a95ed51)
(k 5 15 0x2864197d6d55d578c53991dc9967a490e34572106afa7a62ac8c559c7be4ea632e1f0d)))))
(br 162
(br 108
(k 0 0 0x0)
(br 156
(k 0 0 0x0)
(br 153
(k 0 0 0x0)
(br 94
(k 0 0 0x0)
(br 78
(k 1 1 0xad)
(br 144
(k 5 13 0x50cc12e5512bc571fcbb53d551823dce654b065797252983d8901519deaed254d)
(k 3 5 0x40495abcef3dd3f)))))))
(br 170
(br 168
(k 0 0 0x0)
(br 157
(k 0 0 0x0)
(br 98
(k 1 1 0x121)
(br 201
(k 3 6 0xc108190c041d574bd)
(br 66
(k 0 0 0x0)
(br 144
(k 5 10 0xa920492551b2658fe2bd825d972449a9a4c3446952bd)
(k 4 12 0x15d32d77475493649cd4ca6ea486a956950ceb)))))))
(br 108
(k 3 4 0xa1a42af1473f)
(br 168
(k 1 1 0x149)
(br 156
(k 4 10 0x17dd2c34d115321284549b4c14f565)
(br 78
(k 4 14 0x4c493b4481ae93287c34ad304b93ad3b2153d)
(br 96
(k 3 3 0x2571d2d30d)
(br 174
(k 4 9 0x5655e5d94e46a1ea4aa4a1)
(br 158
(k 1 1 0x11d)
(br 135
(k 2 2 0x2ca79)
(br 66
(k 4 11 0x18718790c753751d31344f74fc8ed253b)
(k 5 14 0x3143173ea494640b6a5e99614e3fda4beb14126c385154a154c3599264ad17b4d)))))))))))))))))
(br 67
(br 81
(br 128
(br 98
(k 1 1 0x109)
(br 84
(k 2 3 0x16751449)
(br 88
(k 0 0 0x0)
(br 180
(k 3 3 0x26c9fc9d21)
(k 5 14 0xa2c842b51fa29435db4490a2687ab6d5a56c9a3ea4a8e59585b6d9c6895f3f2438d)))))
(br 161
(br 104
(k 5 16 0x95d95851eea551d7d59d552a4a15253b224b147513)
(k 5 12 0x32c5ca4ebd4f4a5594b3aa45e9b2aa93f296430d0771323b3b27490b1e4ea929da266d))
(br 149
(br 164
(k 0 0 0x0)
(br 168
(k 5 13 0x1092122ee3ee52859b3acb10e246abc31612bd5355517b25212a9)
(br 157
(k 1 1 0xa7)
(br 201
(k 5 14 0x65ca761da5224b166cf72747b2bc9eaba7baca9faaaa693a75db462b947f)
(k 5 7 0x4348f8c55e9530919d8494e86e6c62acaa11d6af)))))
(br 132
(br 84
(k 4 7 0x2051f226bd344f7394a5)
(br 137
(k 3 3 0x26cc521abb)
(br 117
(k 2 2 0x142bd)
(br 193
(k 4 9 0x1fcc5077729425c8d1578a531642512b4bd)
(k 5 9 0x5648fd15254345eab2c515962a8e9e91a68b945858a9e87f6894472a426891f3f97b85)))))
(br 143
(k 1 1 0x139)
(br 117
(k 1 1 0x149)
(br 146
(k 2 3 0x16543513)
(br 193
(k 4 13 0x2bab6c348532d3b21b274e4f72bcd954545)
(br 157
(k 2 2 0x394f7)
(br 189
(k 4 12 0x9ca927b8f7909b257c34e55448551593)
(k 5 11 0x57a92b2aba3dd136c9cb0d5155122644ece7b95f1d24253a7e7bab793)))))))))))
(br 137
(k 5 18 0x29452a62a8b94d943486a6541404b120447e6240a74a12b47294a468e2d12729b3bcd7)
(br 135
(k 4 8 0x1728693a3da766b9cce5)
(br 57
(k 5 12 0x38af44cb95432c45e9ca4eaec539766d1764ea12810feef08590c04eb1b2d7)
(br 107
(k 4 10 0x153012f50d1dcd91b47b1accb)
(br 41
(k 5 18 0x837b890d7e1a628ae658f78faf6af15f1b2372756c57ddceb50c6b51c7f)
(br 63
(k 0 0 0x0)
(br 77
(k 4 7 0x4ec3450a3b89e8d866bb)
(br 25
(br 108
(k 0 0 0x0)
(br 66
(k 0 0 0x0)
(k 5 12 0x4055e77927658afa18251dcc19261a39525424bb514bd549538d857aa677a74bd2b4da833ac5b)))
(br 157
(k 0 0 0x0)
(br 65
(br 128
(k 4 7 0x10d14a5090321242a4aa56518b1f)
(br 117
(k 1 1 0xbb)
(br 116
(k 2 2 0x19c9d)
(br 143
(k 4 10 0x4c5ca2e57a778d6316430947454e8ccb)
(br 201
(k 4 14 0x212bd2a489274772b5253bd215258f264a1)
(br 209
(k 2 2 0x11d1cb09)
(br 78
(k 4 13 0x9ca8698ac28d91240d94cb52525264ad)
(br 101
(k 3 4 0x54c4f26543)
(br 80
(k 2 2 0xa92cb09)
(br 76
(k 1 1 0x149)
(br 86
(k 1 1 0x11b)
(br 93
(k 5 9 0xbd2a46d124b5a7e98abd531c43894354a9454d7b1b)
(br 82
(k 3 6 0x3dc891e54715cb9)
(k 5 18 0x18317a548d662a92a18c7d555d2e47539509595255c54153d311061a688e2af))))))))))))))
(k 4 11 0x4265675a429ea926c9ee449a2bb))))))))))))
(br 119
(k 5 14 0x13a0ba4cc2582549363666652972a72c48514d13)
(br 87
(br 169
(br 114
(k 2 2 0x4c455)
(br 116
(k 1 1 0x11b)
(br 168
(k 4 8 0x3dd67155855247bb447bc6d33)
(k 5 17 0x1c446a1254a92628a56b9725ec3441e7caec7cd12c484c4ca2cc42ac751b))))
(br 137
(k 5 13 0x59ca88e26b15cc3967a8a4ea7ade75edc93b649bb5c44af59f2029b9512a8ae98b451b)
(br 57
(k 3 6 0x8693372d9d2b26d1b)
(br 141
(k 4 8 0x2be8e9a2adcccf749d2b)
(br 143
(k 3 3 0xa917ac52a2e5)
(br 134
(br 152
(k 0 0 0x0)
(br 149
(k 4 6 0x23b8326eaca9f0936453)
(br 53
(k 1 1 0x133)
(k 5 17 0x18d52cc55658724e909336294e285ee9b9aec3ade49e9684ab35d2bb932ce3eab2d91b35f327b7))))
(br 153
(k 2 2 0x242a9)
(k 5 15 0xe52a20e3096293693a8d2132cd952463612a93a4c19972511d0ed3141a1272b2f8f21253))))))))
(br 169
(k 5 14 0xa12588139a66529ca5e8735b676365aea714c8534513)
(br 101
(k 3 3 0x23a405527d)
(br 81
(br 107
(k 0 0 0x0)
(br 39
(k 3 6 0x549a30939439af4b1)
(br 114
(k 3 4 0xfeb9294a7)
(br 168
(k 4 10 0xc55c8a92f8ef092c45eb453352513)
(br 78
(k 1 1 0x10d)
(br 123
(k 1 1 0x77)
(br 128
(k 4 7 0x69484db5ab44d33524d1)
(k 5 18 0x10d0836291a7594a428ee4d8fe26ca5548bd868c56cc2533224b144cd1))))))))
(k 5 23 0x5e8a548452c34ee9ea6236942849ae5ca56a744c7914c7347cd91fc853444f))))))))),
(br 157
(br 99
(k 5 20 0x1d24c4a52449535ce59e98228aa240a9d4706953ccd933ac851370304ca3)
(br 83
(br 72
(k 5 12 0x4f44dc1c3983f459d2c53dc8f1622c4caaa91f1511647b2c458acb92134b2ef33)
(br 153
(k 2 2 0x24301)
(br 101
(k 4 10 0x181a285147aaa589ca40a2c84b0423)
(br 94
(k 5 16 0xc5234e53bc554c547126a949ca9d85372a6f708c6bc5431ae507)
(k 5 15 0x49a6c4796229526438f2aa9028b0fc4d09277202a2ad2a5ac636952aaa4a879ca84b045888cb9)))))
(br 73
(br 162
(br 163
(k 3 4 0x40cd14d537)
(br 107
(k 5 17 0x5058b64ceb5bd4361d39495654f49ec0537295493048f)
(br 84
(k 4 7 0x11f012049bb15513ad39)
(br 64
(k 4 8 0x305011f4e50f4913148b)
(br 71
(k 2 2 0x45477)
(br 96
(k 2 2 0xe2ad)
(k 5 15 0x92af4af254ad2146d0897baca998f780aa2c3aee61d8a318a53b994d11ee3b9d24a98ae515a37)))))))
(br 71
(k 4 11 0xe2ccd7543ceb2c5374e4588bd60c5475c2507)
(br 50
(br 104
(k 2 2 0x4cd01)
(br 131
(k 3 5 0x9bac4bd29539)
(br 163
(k 1 1 0x137)
(br 59
(k 4 8 0x122929d2b12b4bd4e4a5)
(br 60
(k 3 4 0x15e732f481)
(br 82
(k 1 1 0xd7)
(k 5 13 0xaf206729167795e9cbdc6715ec52c27baa4449626292a84a4a9c86d548f7728b44595a6326ebd)))))))
(br 163
(k 3 7 0x956454b344ad3a515)
(br 51
(k 4 8 0xe6ad3acaf3941f2f4a9)
(br 131
(k 3 3 0x153152316a281)
(br 195
(k 2 2 0x2056f)
(br 135
(k 1 1 0x81)
(br 117
(k 0 0 0x0)
(br 57
(k 5 12 0x7bcdcb12bca9af5490d15e9165789551a6715212ef0eee50ef5115b390c13b94703)
(k 4 6 0x1332c44dab499963151cac52427d)))))))))))
(br 98
(br 53
(k 5 13 0xe650d466591699a445c97b552c50116ba2a66a91628128a399545ca6f13)
(br 169
(k 5 11 0x2c29bbdc54bbd07204b910ab09535505f1343ccb)
(br 153
(k 2 3 0x1014e525)
(br 101
(k 1 1 0x65)
(br 77
(k 3 4 0x50c7340d13)
(br 61
(br 81
(k 4 8 0x48491545c74e5ab2e42145e39952a0a736f)
(k 5 11 0x90924b08af7ba024a94a9ad148128e7baa489a0eb1a9e448ee31a4573))
(k 5 11 0x45b5c774acb592f584e69ca0ef70917bae49b9721b43c81973471ee81)))))))
(br 88
(br 101
(k 2 3 0x36d8537)
(br 117
(k 2 2 0x23d53)
(br 163
(k 3 5 0x81191a4c0d8b12337)
(br 71
(k 2 2 0x544c1)
(br 92
(k 4 10 0x206ef5453543d431ac57b5c72a1d07)
(k 5 14 0x1f4a91371ccee80b0e1ddae93a0e9b21c20522f70654dabc2b5ee8b15140922a3))))))
(br 84
(k 5 16 0xa2c0cf76ad634cc8741cef4aca34d5395d52528737)
(br 71
(k 4 9 0x5e94a5caa6891cd353bccb)
(br 128
(k 5 14 0x196758c699a06ad0a699a244d2552b204c154ca5)
(br 169
(k 1 1 0xef)
(br 96
(k 1 1 0x89)
(k 5 10 0x6b24251d46468f64dae4eb4cc851154e5162e52240c34c4d128489a8383291ac29ac8149d46f7)))))))))))
(br 94
(br 98
(br 56
(k 4 8 0x1412a31349d1540c4943ce5)
(br 116
(k 2 2 0x514af)
(br 50
(k 5 20 0x54490d85076156d595355e5690f48b504e52e54d43461e42459254921231149908824694a35)
(br 114
(k 4 8 0x212735253310aa328b4144c31)
(br 92
(k 4 9 0xce93a44890c43d504832aa8b)
(br 36
(br 44
(k 0 0 0x0)
(br 84
(k 0 0 0x0)
(br 24
(k 1 1 0x63)
(br 8
(k 3 4 0x730e66f29c69)
(br 168
(k 1 1 0x153)
(br 188
(k 0 0 0x0)
(k 5 19 0x3789a9ba44470f42918948e049929414a5437da4692140108554c7d90a4a8792a510e7a929d15)))))))
(br 84
(k 2 3 0x161264a7)
(k 5 12 0xa2d443987bc861a87a4443522088522cacac08efa8891a0c241f52243e9a929045fce715))))))))
(br 123
(br 56
(k 4 11 0x11340d4b455274d4a9595514f52f)
(br 92
(k 2 2 0x8b30a8d)
(br 84
(k 2 2 0x26e65)
(br 134
(k 3 4 0x2f277d9d65)
(k 5 22 0x26eef39565225151453528c9301d4922a44a128b5449ac0cc127b2f51ca9ccd0752ca8a6727)))))
(br 134
(k 4 8 0x59667316348931b2152509)
(br 73
(k 5 14 0x4946bd150f0aa99d4c6761cb3c248b21ea715389c5439c0d070572ed169291e83cdca7a6f47)
(br 129
(k 1 1 0x121)
(br 131
(k 4 9 0x182c72cf155857322b5328c9bd1cb9)
(br 61
(k 5 18 0x9e94a3e9d24a98d834bd611dd732242162a8322b3314cef28d13)
(br 93
(br 169
(k 4 9 0x1434bd4b4c4546ef134acc74dd33)
(br 49
(k 4 8 0xa1cdd0f4cd6151c63bad2b)
(br 183
(k 2 2 0x43d13)
(br 1
(k 5 15 0x6885328c8b9b94f834d5614c48f11a4b1cc3284d4566e5266a55147270e6ef)
(k 5 12 0x455094ad2722aa35cd4322b0f11eb2b1f3311325e2cb590f51b1d47)))))
(k 5 15 0xb5ddaf4bd374cc578a70f32743d132624b64c5521d2b45951758e71528ccb)))))))))
(br 129
(br 128
(br 99
(k 4 10 0x53d61554448d72b51543074a515d59)
(br 149
(k 2 2 0x4250d)
(br 69
(k 2 2 0x2a735)
(br 160
(k 3 4 0x13328b5115284a8ef7)
(br 154
(k 4 7 0x14554d44569fca507479)
(br 161
(k 2 2 0x937d)
(br 163
(k 2 2 0x304a9)
(br 164
(k 1 1 0x151)
(br 137
(k 3 6 0x812a2a94851554c87)
(k 5 10 0x155194429615495384982a6945aaa2a490927ba1cb0b02b5aaa2a5ee579824aa2b51))))))))))
(br 99
(k 2 2 0x10f256ad)
(br 123
(br 69
(k 0 0 0x0)
(br 131
(k 1 1 0x10d)
(br 163
(k 0 0 0x0)
(br 156
(k 2 2 0x25f0d)
(k 5 14 0x2ab2f2aa554b96bd73a895386ccd1525f4516257d24778754b29aa8ade49a924cec34109309)))))
(br 132
(k 4 10 0x914554d5152525751485414bcc1)
(br 98
(k 5 10 0x775150d10286b5c4895c999227328b1522b072a257ae44e68ee5)
(br 134
(k 2 2 0x2a4af)
(br 162
(k 3 3 0x1af1522b51)
(br 164
(k 5 18 0x22ab0a4ab959581554955055921521394a52a4c154d2f)
(br 163
(k 5 10 0x1435cac5815556f4acc124c3295a60952aa92751)
(br 178
(k 2 2 0x4cd2f)
(br 138
(k 4 12 0x15cf39954c8130555173411ad6f4cd2b)
(k 5 17 0x304a99256ba83331272f4ad4343c8b1ace51ca872244d94ab961c6724307))))))))))))
(br 101
(br 49
(k 5 8 0x19462c4d0f28b2718b4711347c0493a13070872a68f0d)
(br 65
(k 4 11 0x1ae6b18a7f14a9315347224854f48f22d07)
(br 67
(k 4 8 0x1cac528ebb4f48f2b448ac4a7)
(br 71
(k 4 9 0x24c539a48b244a52c4a353527)
(br 76
(k 2 3 0x4ce0313)
(br 40
(k 5 16 0x2a33351c395d4e54e57942499cdc72a4284b1484a0f3d26e891aea7226b110b01)
(br 169
(k 2 3 0x653450d)
(br 31
(br 137
(k 4 9 0x3bd445db953d2b5013049095cd7)
(k 5 11 0x650af80b5c4a99ca72032714e435470921b07147371d6b5d8c90a6e6b90951a1b43))
(k 4 8 0x89544bb26721404b14f4d1)))))))))
(br 164
(br 73
(br 71
(k 4 8 0xa90aebb63d412950d29d01)
(br 134
(k 2 3 0x10751d01)
(br 40
(k 5 20 0xbb976bca7260a2aa1c3caf3ac8b15329e1f6762c60c048acdc5f66ed73dc9bc1c39dbc9ca1f47)
(k 5 13 0x10f14f4535cf74056f0c5455164550a60ade9ccdd25544878d18ad1c87d2c59e8a72a72a9a6f2f))))
(br 52
(br 146
(k 3 5 0xa3c3472a5ea18e70f)
(br 177
(k 4 13 0x17f5356b50d2b64d072eceb5153920cf7)
(br 65
(k 4 8 0x167435433953941ca9bdd15)
(br 61
(k 4 11 0x539cd374598c530750f0c6f71ad47)
(br 117
(k 3 6 0x4ac7349d2f2bd01)
(k 5 14 0xb7a2e6e68c54f752d3d14f7304f470d7a1afb2b0e72f183271434dad2a59ef07))))))
(br 87
(k 5 15 0x1733072b52d2f5953d2c44594d41c05632ed6b1cc95d4c8ad4525)
(br 92
(k 0 0 0x0)
(br 81
(k 5 20 0x18a8698ea1a569ba8e3162a9123c95177072247f1ecb110ad722c3ba94eb)
(br 88
(k 3 5 0x28d4c8f4dd01)
(br 65
(k 3 5 0x25e7728701454c1)
(br 93
(k 5 19 0x30e54ea245ade53b4660c3c8f50d834ac97c04c751c8aa8b370ef271ef0724b63)
(k 5 15 0x3dca70651cd4e4091e44a8e9b64ceb257150e74312762982868ae8a8d65331c8b)))))))))
(br 76
(k 5 14 0x3d9c6261ad16779364553523546af51cc520c631fca7)
(br 87
(br 40
(br 119
(k 3 6 0x121425774e537226f7)
(br 149
(k 3 6 0x36ae4c0cdd332a4eb)
(br 132
(k 2 3 0x18f54d37)
(br 84
(k 0 0 0x0)
(br 98
(k 3 5 0x584b3ae72154d25)
(br 199
(k 3 3 0x2271515b27)
(br 162
(k 5 19 0x4da4eb9adec488e5d8fa1caa3214f48954d6530471344e5)
(k 4 8 0x3045c9af15404909ca4866b3752d2f10727))))))))
(br 31
(br 134
(br 146
(k 1 1 0xc5)
(br 104
(k 2 2 0x1ac93)
(br 14
(k 4 6 0x99c0460af339245090f6c5)
(br 73
(k 4 11 0x65244c12347326d433145719d37)
(k 5 8 0x12c41a24488837b92443a8c35a2c1ee6e0d9076f11ac111657)))))
(br 119
(k 3 6 0x2833358d6f4ad37)
(br 149
(k 4 10 0x61d4b49d3d4ccbb5bd613ad01)
(br 104
(k 4 7 0xb144d0124c45cdc93e3ca9)
(br 84
(k 2 2 0x4d58f)
(br 128
(k 4 12 0xa5a67210f69a926388f28a9cd096ad9d5958f)
(k 5 12 0x24ca2a86a7a673522b852272163c5cd2cacc9d2f25f09)))))))
(br 155
(k 1 1 0x145)
(br 149
(k 4 9 0x98c550128c833ad3d4cd6f)
(br 107
(k 1 1 0x173)
(k 5 11 0xb19464bf0635962870979ad0e589762bc4c7bdbc9390d25cccb3a4c9e8f71eceb61d0ebba1353))))))
(br 92
(k 0 0 0x0)
(br 178
(br 66
(k 5 15 0x1012621fac2a68c62ba4e9bcac98bbc9ea6287b948accc5d9ca9ba0e93182f7212c5)
(br 96
(k 1 1 0x95)
(br 134
(k 3 6 0x153094c4892554d)
(k 5 14 0x8acd48ad4c9cab4814256f3bd452625891ee51caa529c84b146894a9c9166b92f849d672a6ea9))))
(br 49
(k 5 17 0x1673dd5126c7930454666879cc8b62d6f1ee92a725d877e5d4c56976671828f26743266a751d07)
(br 40
(br 134
(k 3 4 0x3dc8b394c1)
(br 151
(k 2 2 0x4f4f7)
(br 131
(k 1 1 0x14f)
(k 5 19 0x3bc3eced5af74f4c48b495975bd4351ca7162d73dca8a6277a72b7a4a32a1f33152d126701))))
(br 71
(k 2 3 0x39b94c1)
(br 138
(k 2 3 0x13950d33)
(br 131
(k 2 2 0x54547)
(k 5 14 0x18364ca2945a6ccca2cbd6f50cb0d1ca7027b0bdd8b099d447f011ca3c8cb5307f391331f98b0d))))))))))))))),
(br 163
(br 73
(br 101
(br 114
(k 3 7 0x10f5147d4fd1530531)
(br 116
(k 1 1 0x143)
(br 161
(k 1 1 0xd7)
(br 67
(k 2 3 0x51c550d)
(k 5 21 0x5846ae1b075dd7b22d3f4c50f17d4f47d1b2c4ae983015445e9f48eb448ed14a98f2eb1a315)))))
(br 93
(br 153
(k 3 3 0x3a474d14eb)
(br 117
(k 3 3 0x10f3bc87a7f09)
(br 81
(k 4 7 0x294e54fd4317cd121307)
(k 5 16 0x45446e3a8750d0d21ebd1b53933b4514a77ba4d94c4f72744da8460a729fa6a72a2ab1))))
(br 117
(k 3 5 0x87a0e5f35c9d)
(br 162
(k 5 24 0x27292a7a988d6b69de9aaa6bf9d28d9831f28515306a7c3c7d26cd74fd33364f7)
(br 81
(k 5 18 0x21c47dcb1d405373445ec3531365354554314384a93073dc529ee8a8dd3f0ff332922a5b2d7)
(br 123
(k 0 0 0x0)
(br 116
(k 0 0 0x0)
(br 167
(k 0 0 0x0)
(br 132
(k 4 7 0x31456aa4c135c56a6c50ce4d1)
(k 5 15 0x1364feb283a2aa72b49d2853d11da4ac53129539099a9e1ad92731f))))))))))
(br 81
(br 108
(k 4 8 0x4c4bd2eec72631547d4150cb1)
(br 193
(br 101
(k 2 3 0x83b44e5)
(br 134
(k 3 7 0x42543c7a92a5a4ebd)
(br 88
(k 2 3 0xd147501)
(br 94
(k 5 15 0x11520f4130f1d5154b28b5923b2747cb5c3c75256a718ea9152e51153d863a7ddce9)
(k 5 18 0x15a40912c3ad6aa9a263a6a749731f50d252731515193d24a4a3f07212e5)))))
(br 177
(br 142
(k 4 5 0x31d4932ca4a3ec2b950d)
(br 160
(k 4 9 0x65c5581514e931ce540549)
(br 101
(k 2 2 0x43515)
(k 5 16 0x424b3b0229b593dd15c7e6cd74fd4509dcdc9d3920284c7d430893d87b2ea6b7711b6b1cab1))))
(br 217
(k 4 12 0x3a5592a42ec05253dccb41cd71970d50d41)
(br 101
(k 2 2 0x47d15)
(br 164
(k 3 3 0x394d1d4486a4b15)
(br 131
(k 4 6 0x50cb13a4849ec95c74d7)
(k 5 12 0x3f8d1bb8c78ec7ce53dd0d2121050d5496b87b0abd152b135c2157b4317b15))))))))
(br 161
(br 101
(k 1 1 0xbd)
(br 147
(k 3 6 0x15d49234b13bcd1)
(br 156
(k 0 0 0x0)
(k 5 17 0x2e4d9c0c5525224b1404d1434853a51d23692a3aa89418a9d2bd2128ea1b63236959b34917af7))))
(br 169
(br 108
(k 5 19 0xef4348553d552945351535614a94c4eb46cf74e5152c4cb)
(br 49
(br 107
(k 1 1 0xcb)
(br 131
(k 1 1 0xcb)
(br 156
(k 0 0 0x0)
(br 101
(k 3 4 0x344c54353f)
(br 77
(k 1 1 0xc7)
(br 71
(k 2 2 0x2f4a7)
(br 38
(k 2 2 0x14f1f)
(br 117
(k 1 1 0xbd)
(br 94
(k 5 16 0xbb4d5152e4c5234d11c4993a4f72248510aa531c53)
(k 5 20 0x84ab59d53c89275493dcb13a472c3d014d423454ef3450d31c8490ab9))))))))))
(br 101
(k 3 4 0x236533acbb)
(br 93
(k 1 1 0x11f)
(br 88
(k 0 0 0x0)
(k 5 16 0x6b8da3da72869eea9524e54550f2147f0335253627506a59018f9124557ac715262bac54a928b))))))
(br 101
(k 4 7 0x40485434e5365070fe4193abb)
(br 88
(k 0 0 0x0)
(br 107
(k 3 6 0x1b250a02834352b)
(br 77
(k 5 12 0x141365071272a5b2a2d8cace6c5d8fc419347f1728516d1d)
(br 142
(k 5 15 0x454a723d393450d63c7960549116419255da72629d63face8a95aa287e83d8c85)
(br 177
(br 117
(k 3 6 0x115364e922ca1176bd)
(br 108
(k 4 8 0x8d49c5e9ed352a5393dca5)
(br 66
(k 2 3 0x11542453)
(k 5 11 0x20cd122cbb21224a1ea28bb63af463a1a8aa82a109d74a0254a1a8a942839774914253))))
(k 5 15 0x2ecc72245323cad3dd393a5492750145477a2a5da1ad911a53a2a8391e4ad723d94aa1)))))))))))
(br 101
(br 117
(k 5 15 0x42413a42c7aee5886e8d93aa9212d14cc5ec55351af01236e9)
(br 107
(br 108
(k 4 14 0x8d7b9823cc35215454f4f487294ad2c543)
(k 5 16 0x17a908e64d54a53c353d2b4875454322d45045bdd5190a624eadf132270924307))
(br 63
(k 4 6 0x8fc2442a3b2139460ac4a9)
(br 131
(k 1 1 0x11d)
(br 153
(k 2 2 0x14b1d)
(br 152
(k 3 5 0x47cd94351d1a2f7)
(br 84
(k 2 2 0x36537)
(br 56
(k 3 4 0x5ec4cd914ad1)
(br 108
(k 3 3 0x4250d14ac5)
(br 154
(k 2 2 0xf313)
(br 144
(k 5 17 0x115214e53448f304a11628d002811dd5d11aad15b1f10e60a9d3f11e528fb3728b09)
(k 3 3 0x6889453a028d))))))))))))
(br 93
(br 123
(br 45
(k 4 9 0x11f103213051521c40c24854fca5)
(br 82
(k 2 3 0x1090dd21)
(br 84
(k 2 2 0xaf2ab21)
(br 144
(k 3 7 0x13d18ca14dc8742481)
(br 159
(k 0 0 0x0)
(br 88
(k 2 2 0xa6ef)
(k 5 14 0x8fb950d4748da2a8ea023b9022bc8d89a62112af778e972d1444c53368ef84a7444a1c63)))))))
(br 141
(k 5 11 0x2fd3d6731427a2a74d95514d426f0ee51cc6ca42651ca89)
(br 155
(br 132
(k 4 10 0x15b42e051f1c486c4cc14546cc9539)
(br 59
(k 5 8 0x3ac77a6c74c845eb651f2428ac74628c58eaa46c93a868e2a5)
(br 116
(k 2 2 0x21ebd)
(br 128
(k 2 2 0x2a521)
(k 5 12 0xaf103153644d9cc7f1a2899f4acbbca7cc426257299de5496238a94879398a9deeb47d3d)))))
(br 159
(k 2 2 0x4cd09)
(br 43
(k 4 8 0x44ca14cc85121276ee72a72a52bd43)
(br 161
(k 2 2 0x23b87)
(br 153
(k 2 2 0x4c51d)
(br 119
(k 3 3 0x544b128313)
(br 152
(k 2 2 0x22b87)
(br 174
(k 3 6 0x13d47c8fd3d0d2c4af)
(br 137
(k 4 8 0x1031f0772aaf443d94af16184b6486ce53d)
(k 5 11 0x3bbad452750947c4761a9a9d6749ca5521272a1aa510e40a7286a2a6cabe4de9c9ce1caf))))))))))))
(br 137
(br 59
(k 0 0 0x0)
(br 187
(k 0 0 0x0)
(br 135
(k 0 0 0x0)
(br 80
(k 0 0 0x0)
(br 87
(br 77
(k 0 0 0x0)
(br 146
(k 4 8 0x1675fc86b5c855ec575bceb)
(br 107
(k 4 6 0xbd11aad21ad917b314d4a8a8a5163aef)
(br 98
(k 4 7 0xea870ae894f59f3647b)
(br 70
(k 4 13 0x17c892b46d08c2f3ac3eb649d2a4ef20c8f)
(br 69
(k 4 7 0x1547d0533450e711bc89135d38ae5f)
(br 123
(k 5 13 0x4e42d8e916ce538d458f22b352cf0d2cf430aa779d4436ced915b212a2868bea9)
(k 5 14 0x214e53bd450836dcafd2d0e4c9823d9a2178b76715c2b97c75))))))))
(k 0 0 0x0))))))
(br 87
(br 114
(k 3 6 0x86cc54521b1d42487)
(br 134
(br 67
(k 0 0 0x0)
(br 159
(k 1 1 0x121)
(br 119
(k 3 5 0x3dc4ed853150d09)
(k 5 15 0x2a5391ae60c8515264b09c5251af3526c8eb02aaa6b4b297312635920f090f783adf431eed1))))
(br 159
(k 5 13 0x9ea1d212371552d1f2967d5349ebbc83b5d254ccb1)
(br 107
(k 3 3 0x484b29df09)
(br 138
(k 5 18 0xa1aa2a2a6a3a9d684af5250d129dee909d68b2427911ab14c4e9564b6ccc8db149b)
(br 154
(k 2 2 0x51539)
(br 116
(k 5 17 0xf7485654c479494eb5c4c141d3928a9d52ca717ab694eaca3a8d4dc9b)
(br 143
(k 5 17 0x8eaa2ce982bdadabf94a3abdc1961256a9d37213071545eb14a2a74b1)
(br 104
(k 2 2 0x4dd21)
(br 153
(k 2 2 0x63d21)
(br 123
(k 4 12 0x484c12cea94248edb54b64c5b1d4d954543)
(br 164
(k 1 1 0x145)
(br 88
(k 2 2 0x2cf07)
(br 155
(k 3 4 0x5e8ad90a7309)
(k 5 16 0xad084d9c8b574552cea9153213ad0e47484d3d393acc14c59d3c86eb78c14860f1b5654b)))))))))))))))
(br 66
(k 0 0 0x0)
(br 116
(k 2 3 0xa2b049b)
(br 96
(k 5 12 0x2c44d9e42ab5d314554f1d5450e64ea1a41152f73ad1f)
(br 86
(k 4 11 0x11b2126ca147cd94d5014544ebbcd1)
(br 56
(k 2 2 0x202b1)
(br 78
(k 2 2 0x59d09)
(br 41
(k 1 1 0xc5)
(br 63
(k 1 1 0xb1)
(br 83
(br 162
(k 2 3 0x89264f7)
(br 88
(k 2 2 0x3648b)
(br 152
(k 3 4 0x3bd3326d1f)
(k 5 17 0x32aa48f31515394551ec9ba2c459cc39a84752668d22445a127d1655491a448e69b116a5))))
(k 3 7 0x529e4ef23cb128455)))))))))))))))
  ⟩

set_option maxHeartbeats 0 in
private theorem cert3 :
  ClosedState 0 238 (0x8000002000c010000000000000000000000000, 0x120124d20b0480082080000000000000000000) ∧
  ClosedState 0 238 (0x200000002000c010000000000000000000000000, 0x920124d20b0480082080000000000000000000) ∧
  ClosedState 0 238 (0x8000001000002000c010000080000000000000000000, 0x20820124d20b0480082000000000000000000000) :=
  ⟨
(br 67
(br 134
(br 123
(br 102
(k 4 7 0x2bc4892652ae66b8a6a9)
(br 190
(k 5 13 0x55488da72d84815d52b0c548c2555273312130111321)
(br 212
(k 5 18 0xb48baa924e316c309224314892fa066b94e358d26592a5785ef074f418e6a992677abf21)
(k 5 19 0x51954ee528e23e92aa9306c54c54b12c6b1768354c532c2933bd27))))
(br 114
(k 4 8 0x9314d2b44cd11dd03122cb)
(br 87
(k 5 13 0x8499a46921368a724cd1294715488da69330154d3924525)
(br 92
(k 1 1 0xcd)
(br 101
(k 3 5 0x244ee40b14bd)
(br 129
(k 5 18 0x20c309358090290a9a4caca1a8fe52a12928caa71cc6724489)
(br 52
(k 3 6 0x908a9a0d4ea1a26a9)
(br 144
(k 4 9 0x2e7612eabb0f2468d451a6ca49747f33449)
(br 102
(k 2 2 0x23701)
(k 5 16 0x84892c25975d5271b5352db3950cefa3d8454cc4d1152abc0424ea98097aa9a628992277))))))))))
(br 141
(br 107
(k 2 2 0x10b53)
(br 93
(br 83
(k 3 5 0x54ccb08d8309243)
(br 149
(k 3 3 0x17c41d9d4f)
(br 154
(k 3 6 0x254cb4c4bd484e5)
(k 5 11 0x24c24c9f5360c4309c728bd2bc6d2bea9499532bd06938934dd9c499525f2a313))))
(br 137
(k 2 3 0xc5404e5)
(br 163
(k 5 14 0x7f53e0d55315532721daa454a0c54a4453d3453af45353c85)
(br 83
(br 101
(k 2 2 0x1fc91)
(br 129
(k 5 13 0x405a75dd79534735455324ca8d9d652a680a0cbd)
(k 4 10 0x1490ef6683b54a4ccddcda34ac549ec7f1269b)))
(k 5 14 0x2f459c915e9ee2b4c5126f75499620c8eaf2545f394ef49c9b))))))
(br 77
(br 158
(k 1 1 0x12b)
(br 64
(br 102
(k 1 1 0xb1)
(k 5 17 0x2cb612b44071641af6b392a58a864853ba9a26779a229e075118ba7146b28935da4b09176b9))
(k 2 2 0x35cbb)))
(br 92
(br 107
(k 0 0 0x0)
(br 119
(k 1 1 0x73)
(br 104
(k 3 7 0x9da3e3e9065ed448d)
(br 93
(k 1 1 0x81)
(br 144
(k 3 3 0x28cb126b03)
(br 64
(k 4 9 0x29e8e1cb037b962aaa8d132246b)
(k 5 13 0x112a714d1f2925791256a722f612394f7424914ecbd369038fa4ea314e6b0e5629128323f13)))))))
(br 162
(br 137
(k 4 13 0x15ed140c951b4bd2b4853a457c04d73bca9)
(br 84
(k 4 9 0x40420a9c9914cad35c8519cc5)
(br 98
(k 5 27 0xcba9caf01cd43b0a42c2882a9c24595e5496454d494e9308d244926488e2bd2545dc0555204ef)
(br 119
(k 0 0 0x0)
(br 83
(k 4 12 0x81a42929122ba869e88d80abd551fc46a02bb)
(br 135
(k 1 1 0xa3)
(br 147
(k 2 2 0x59cbb)
(br 93
(k 3 4 0x2448d2f495)
(br 107
(k 1 1 0xad)
(br 161
(k 3 4 0x135819b495)
(k 5 14 0x1012d655419577555eeb3dad5e8fc0d3d25480a6ad1212359269aaf43455e7297aa5)))))))))))
(br 137
(k 4 11 0x139244ef344d7264ad4051f2a42b6a2a3)
(br 87
(k 2 2 0x10318b21)
(br 107
(k 4 14 0x42a8d2b59499224ad43cbd314efb099681)
(br 169
(k 5 11 0x42a0458902bb34484a449ab9539334ef0e665927032064c95a42a86a9)
(br 98
(k 2 2 0x50ccb)
(br 123
(k 5 15 0x9a9b4aaa926595a9da97bd5958d2128510abb5cd69394cd)
(k 5 15 0xa895a36aca42a8ea32eccd19c9942484af4ef17624e02bd90a3f8a656962a9))))))))))))
(br 55
(br 87
(br 94
(br 129
(k 4 10 0x194891c4833453146cad4cd1f)
(br 143
(k 3 4 0x2e5694cd37)
(br 152
(k 0 0 0x0)
(br 104
(k 0 0 0x0)
(br 56
(k 0 0 0x0)
(br 137
(k 0 0 0x0)
(br 153
(k 1 1 0xc5)
(k 5 19 0x5956f518a3a890949a9a14b15352a4990b990aa28d0be5529b492b45d9271b1eec124a56a24e9))))))))
(br 141
(k 5 18 0x4dc9b19d1320cbb17c404bb24451339129e8e6a9a56238d658d9c54b5d0353527)
(br 76
(k 5 12 0x18442a24ad4dd310ca6b1529b28c54a4c8f912d11ccb9)
(br 134
(k 5 11 0x5cc7ba9a2a6ca3f405b5112771126d2bed167d31)
(br 92
(k 2 2 0x112e5)
(br 57
(k 2 3 0x14540d37)
(k 5 12 0x144234ee5289dc8449c0d5240e6a959121273b688574dcf749cb14c5ca312e526e9a6518a1b)))))))
(br 93
(br 94
(br 104
(k 1 1 0x91)
(br 137
(k 0 0 0x0)
(br 68
(k 1 1 0x121)
(br 141
(k 1 1 0x93)
(br 62
(k 2 2 0x10aa5)
(k 5 16 0x133122833946b2a4e94f48530452a1a65544714c4424ee99a1e3898a8118b370716291b53))))))
(br 81
(k 5 13 0x2275f4344d9e50934452b94b947c168cd6b3dd2b)
(br 143
(k 0 0 0x0)
(br 65
(k 5 16 0x5243b8a94089e28e0c3b6cca4dac549369354c3b8b47315c7bc3452b2cb9)
(br 101
(k 3 4 0x571527751c81)
(br 66
(k 2 2 0x14a93)
(br 211
(k 1 1 0x149)
(br 63
(k 2 2 0xe693)
(br 45
(k 0 0 0x0)
(br 84
(k 3 5 0x3dcca9349d13)
(br 92
(k 0 0 0x0)
(br 114
(k 1 1 0xa5)
(k 5 21 0x12684a72a4a7a8da8e7b8cea8a86938d295d34732c5351b43494a86aca1de1236bbc58a12d1)))))))))))))
(br 92
(k 4 15 0xc5214832b4691b4d11fd1f3dc3b54cef23489)
(br 141
(k 4 8 0x29a9357cbd4acef49d03)
(br 81
(br 88
(k 4 7 0x1cccd49c9dd44e53dc57)
(br 143
(k 4 13 0x54c04e52459144c79544cd204bd4c4ad)
(br 64
(k 2 3 0xf726c91)
(br 86
(k 3 4 0xf72429dc0473)
(br 157
(k 4 9 0x770ef014f53363c2740d31152f7)
(br 128
(k 2 2 0x9b28aa5)
(br 104
(k 0 0 0x0)
(br 152
(k 0 0 0x0)
(br 155
(k 2 2 0x50c9b)
(br 73
(k 3 6 0x40d6744d773ac73)
(br 153
(k 1 1 0x10d)
(br 98
(k 5 16 0x51ec3092c3575dd274d5495bd216ad4d139515474ae1aa4abebe90a9eaa2aaa4ef739513)
(k 2 3 0xb0b430d)))))))))))))
(br 63
(k 0 0 0x0)
(br 88
(k 3 4 0x1227b8ae93)
(br 143
(k 0 0 0x0)
(br 82
(k 4 11 0x1ae550caf7224e519c4915cad33479)
(k 5 20 0xcb1014dcf719d261ee908fa46b5d316846bc047b136c54acd18689235e7631502a91967315c89))))))))))
(br 73
(br 94
(br 119
(k 3 3 0x1b4a70ee91)
(br 98
(k 5 12 0x1af2129c32aa4146a2a3a8c4124490cdc90c3472a0453ba471)
(br 143
(k 3 3 0x424a2d4d03)
(br 70
(k 5 17 0x27a534854ddee99abccb44c2bb047112281242eb1ccd714ea3344e9)
(br 104
(k 0 0 0x0)
(br 68
(k 0 0 0x0)
(br 56
(k 2 2 0x2a53d)
(k 5 11 0x13d2365499684bdc21f513b92a9eaec54cccb2af299c3429ea21a95a5712154a674324273))))))))
(br 157
(br 107
(k 3 5 0xa8a04f72bd13)
(br 51
(k 3 6 0xcd202af2a4ef07c81)
(k 5 11 0x44cee53aa4539cc514e6a363c39bbc3894650d4e6895a245de62a041e537ec903aa94a9b0e6af)))
(br 166
(br 87
(k 4 12 0x53a34c56d5312b4d750c994dd1b18a59)
(br 86
(k 4 10 0x42a0428e06cbd14d135d1b4dc53bbc99)
(br 76
(k 4 11 0x103304cd425313dd3735cd13bd0d)
(br 77
(k 5 12 0x3baeca899d011015dc844c61a80a7aa890a8db04c540c868b14098a77a9cd1)
(br 119
(k 4 13 0x1212c4d154503425133ac7f3147b214d7)
(br 104
(k 2 2 0x242b1)
(br 83
(k 5 15 0x24432891434eeaa94ac542543164894f4d7254c10aecd)
(k 5 12 0x15f52a8661d8a40aa2bb0e548ac4cd242c118ad716303))))))))
(br 175
(br 129
(br 77
(k 0 0 0x0)
(br 119
(k 0 0 0x0)
(br 169
(k 1 1 0x51)
(br 64
(k 1 1 0x91)
(k 5 19 0x328a908d1f9521ba423ed3dee92abc7f0bc7707ec561c62d5c3b95e62a026087d8d9445795cb1)))))
(br 40
(br 119
(k 5 12 0xcd2a54f494ad24b7355c58a6ceb2631335c59533b0a72c8a630d)
(br 104
(k 2 2 0xa91361d)
(br 169
(k 5 13 0x18a772ea428a629d3386aa490ab4609c454ac46095c549fc90952bb112e5152af)
(br 59
(br 57
(k 4 9 0xc14dd9335d1343cb12ecad)
(br 209
(k 3 3 0x20453c3d13)
(k 5 14 0x3762d5707c3b64c53dcc576dca8d3ccb44c266a9868a9a298ad7165a2a922b9cabb)))
(br 171
(k 1 1 0xa7)
(k 5 13 0x2eca9204868cb90a029e8814369252a9c710ce7f2ceaf0a36b95e5718a5da7ae503a72aa2f7))))))
(br 171
(br 93
(k 0 0 0x0)
(br 146
(k 1 1 0x77)
(br 87
(k 1 1 0x4f)
(br 63
(k 1 1 0x9b)
(br 31
(k 3 5 0x10144d0d15d0f)
(k 5 16 0x5450f4dcf74c4cd1c4d121a5292275a1289a629ba1e3350fcda6a729a229ddea90e6ad))))))
(br 101
(k 5 17 0x6b93289a02349d6a9102bb54c1fbdd373051b15c87a02ad0aeb1096a7)
(br 119
(k 4 11 0x98aeea7425373ac73122991d6d715d13)
(br 93
(k 3 3 0x26ca4ae677)
(br 29
(k 5 14 0xc534501304ad152538ae3f11b54abc5507e7107e8995f736dc57d4c529fcf7)
(br 31
(br 123
(k 0 0 0x0)
(k 5 14 0x1491ccb289c94f733a666266a7345351fceb35c271ce0367226570cb3d165b3a86b7a1290a4b37))
(k 4 10 0xe52e6c520284a36869ee999ca13d5ea9136d1)))))))))
(br 119
(k 4 9 0x35ccd3148514e731fd3734531)
(br 63
(k 2 3 0xad2949b)
(br 57
(k 2 2 0xad236c5)
(br 43
(k 3 4 0x4dd0d2bcd1)
(br 82
(k 4 7 0x1dca726c9540d092a701)
(br 86
(k 2 2 0x19481)
(br 81
(k 4 11 0xd70ee7ba6e65335472040f50c9a99ab5a9d31)
(br 64
(k 4 7 0x2121e6a26090a7299aa9)
(br 96
(k 2 2 0x1530d)
(br 98
(k 3 5 0x10d14e3c994710cad7)
(br 107
(k 3 7 0x1454d479255554c485)
(k 5 17 0x99b2c8da1aa2aaaa7334855e55268d8457c7c57a1301645312375115e1f))))))))))))))))
(br 87
(br 94
(br 104
(k 0 0 0x0)
(br 152
(k 0 0 0x0)
(br 56
(k 0 0 0x0)
(br 137
(k 0 0 0x0)
(br 143
(k 1 1 0x151)
(br 153
(k 3 6 0x1ef213052723551)
(br 96
(k 0 0 0x0)
(k 5 11 0x149424531ac29a44852e4830d6515ee86a923994e24484a8d0d5cc839094ac512162a1a72a24e9))))))))
(br 157
(k 5 17 0x3954698a3e5889a449363ca66650cb135b439d4d272e4d1)
(br 104
(k 4 8 0x994e509394b92454d136b1)
(br 92
(k 2 2 0x14d14ec5)
(br 57
(k 3 5 0xa53146726ca7)
(br 114
(k 4 11 0xc54dd53265514f51f5accba1a4c99462c4cb1)
(br 50
(k 5 15 0x2bf091e5212061e53289aa4835352513285152a54f51f152c510354ac489)
(k 5 11 0x9911a4d9dd3d47cb1544c524e9baa69e8ee57d4e7ba3e58aa54d))))))))
(br 94
(br 68
(k 0 0 0x0)
(br 107
(k 0 0 0x0)
(br 104
(k 0 0 0x0)
(br 137
(k 0 0 0x0)
(br 51
(k 1 1 0xef)
(br 101
(k 2 2 0x3a495)
(br 98
(br 141
(k 0 0 0x0)
(br 116
(k 0 0 0x0)
(br 64
(k 0 0 0x0)
(br 56
(k 0 0 0x0)
(br 169
(k 0 0 0x0)
(br 164
(k 0 0 0x0)
(br 92
(k 4 13 0x10d29c73615591f48d294834acef14d33)
(k 5 12 0x14ef747d3d13e12a339495d4453145295464889e72c0d33))))))))
(k 4 11 0x1510fac10e6a31a4eb21491134611c4b9))))))))
(br 83
(br 101
(k 3 3 0x2a41f60333)
(br 143
(k 3 4 0x2e537424c1)
(br 129
(br 92
(k 2 2 0x28ccd)
(k 5 14 0x20536a95b43ca12c52948de7c891ccef1b4b1034aa56b409473b276399cacb9ee44a9a8494b45))
(k 5 21 0x2661a98a6e40aa54d13451ac57335d0f46cb91a5092949d9e45490234a36c11de289cc7f))))
(br 101
(k 0 0 0x0)
(br 96
(k 0 0 0x0)
(br 51
(k 0 0 0x0)
(br 81
(br 92
(k 3 6 0xbee52c53b49d0d)
(br 107
(k 1 1 0xb1)
(br 88
(k 4 14 0x2269b1e54749cf7344eb47ca516c733145f)
(k 5 16 0x990289948357cee2da4e23821277529951f3ad1339491628993faa44f0ee9295c81d3473))))
(k 0 0 0x0))))))))))),
(br 99
(br 55
(k 0 0 0x0)
(br 117
(k 0 0 0x0)
(br 53
(br 86
(k 0 0 0x0)
(br 69
(k 0 0 0x0)
(br 57
(k 0 0 0x0)
(br 161
(k 0 0 0x0)
(br 137
(k 0 0 0x0)
(br 37
(k 1 1 0x115)
(br 177
(k 4 9 0x53c7d093452b57d3540cef)
(br 201
(k 0 0 0x0)
(br 143
(k 1 1 0x109)
(br 81
(k 5 18 0x549090f3390ed6f1760623a9c5f134d734453ae53d39491214bd)
(br 71
(k 0 0 0x0)
(br 104
(k 0 0 0x0)
(br 193
(k 3 5 0xd25da3a7aa7)
(k 5 26 0x33606b3a8260a6c4118c812e48d1dd21584e952c81c3c4ac24b2af5075390a4890e7b22b3d))))))))))))))
(br 57
(k 5 15 0x1034c477c2444c54959368491655136815390e7b21e1127b8a90a8989652ae43f305430bcad)
(br 137
(k 0 0 0x0)
(br 161
(k 0 0 0x0)
(br 61
(br 83
(br 153
(k 3 6 0x4c56147d254f521)
(br 143
(k 3 7 0x7d295314acef254c1)
(br 131
(k 2 2 0x4f541)
(br 169
(k 3 3 0x4c49893715)
(br 175
(k 2 2 0x55563)
(br 68
(k 3 3 0x49c90d453d)
(br 119
(k 2 2 0x33531)
(br 147
(k 2 2 0x12b1833d)
(br 177
(k 3 6 0x9ec3d674ad3914b03)
(k 5 18 0x45463d75514a53368e989619ca829088e51d759ab0a3b94987c0c87cf537))))))))))
(k 3 4 0x13251c54a5))
(k 1 1 0x67))))))))
(br 61
(br 101
(br 87
(k 5 12 0xa90e523dee54c4d8f0cb830e76314f49266d10a92ad4c53)
(br 66
(k 1 1 0x81)
(br 67
(k 2 3 0x44d7a8b)
(br 76
(k 5 14 0x47cc54055134473424e5454953048906354a9cd7)
(br 82
(k 5 12 0x22630a2d6341ca9c2454c04242a949d148921254922c50aaa71eee5)
(br 69
(br 84
(k 4 11 0x8f272a743cb13444094c40944eb51c3f1d693)
(k 5 13 0x1473dd534550107d84b14eb35d5511f132c249a44d11cac1))
(k 5 9 0x9514ec111e58dd64a892a3e2624e1e24ca9a3e12a935c4496273)))))))
(br 84
(br 73
(k 5 12 0x2be23d4e9b995cf53c3711f0719c47bdc9ba6c81)
(br 155
(br 119
(k 0 0 0x0)
(br 41
(k 1 1 0x12b)
(k 5 14 0xc5515654c4939a27bc04b111f154f73187ea39a75956d55c5d54d354c50fb199aa72574f1eeaf)))
(br 128
(k 5 13 0xc1d5cee938bf452c4f70811a606206a69991f7b99aa73048722699abd4f)
(br 123
(k 4 7 0x8d3ea9c8f2bc9514707)
(br 167
(k 1 1 0x8f)
(k 5 12 0x54d0f0a3409629090f9e91e40d6599a0ea7051a42a0d14ca83a2657a92c52a63114532a0739))))))
(br 87
(br 104
(k 4 11 0x11247d453d4249b4dd011cc38c1c93)
(br 114
(br 155
(k 4 8 0x4c451954a51acb0d150949cef)
(br 131
(k 1 1 0x11f)
(br 176
(k 5 15 0x1451c4b121491234484e75326c672953d315091dd27)
(k 5 18 0x54c5451298962628875192229c4d2b2be9b0dca71dd2714f09294515ee99939898ef03))))
(br 119
(br 155
(k 0 0 0x0)
(br 88
(k 2 2 0x24313)
(k 5 14 0x62c4ca9a4253e064866648487898a64d9cc9114e425ee5e9229aa3d272e4a291f1f0733168b49)))
(br 77
(k 0 0 0x0)
(br 59
(k 3 6 0x147133153314d03)
(br 71
(k 1 1 0x153)
(br 54
(k 4 9 0x511c458ae537076732146b14c91)
(br 39
(k 0 0 0x0)
(br 44
(k 4 6 0x4ca2c84a421fb147111655)
(br 70
(k 5 12 0x14f24cc12645c9128a8f248a6e608e6bd0c43994cd7)
(k 5 11 0x448892e57a2f522c512149d1698926838ce539cc40c735e8bd5383f44a0e4895439)))))))))))
(br 71
(k 4 8 0x8499a5ca6646a0ea714ec1)
(br 162
(br 96
(k 1 1 0x127)
(br 119
(k 4 12 0x10e62c0d0f44c954f53347c9124cbd)
(br 102
(k 1 1 0x115)
(br 147
(k 3 6 0x2e4bd2950f5d4e5)
(br 66
(k 4 13 0x5ca426b9222c8ce3baa6809024a926c5)
(br 168
(k 4 10 0x23f1540d0f55c539732122b0151c5ec24d1)
(br 77
(k 2 2 0x206c5)
(br 107
(k 3 5 0x28cc2c52e575)
(br 76
(k 5 13 0x17a7591248a02a3146a534484a2645a92d8b223e8ce36a2a469a2b9)
(br 64
(k 2 3 0x84a9cc5)
(br 72
(k 2 2 0x314f7)
(br 54
(k 2 2 0x234a3)
(br 92
(k 3 4 0x314a323521)
(br 138
(k 2 2 0x14ebd)
(k 5 15 0x90994a71ad4724ce51a4529f495109518d6448ee188aa8d12130cd4713440e6bd519a337)))))))))))))))
(br 67
(k 5 27 0xcd58aa3474554e6b8ce3e94a5e9034c8e24292268912b93dd3d40461d72c514d1314e9b1ad1f)
(br 69
(br 96
(k 0 0 0x0)
(br 59
(k 1 1 0x95)
(br 55
(k 1 1 0xb9)
(br 137
(k 0 0 0x0)
(br 39
(k 0 0 0x0)
(br 76
(k 1 1 0xd7)
(br 73
(k 2 3 0xa9946bd)
(br 72
(k 0 0 0x0)
(br 64
(k 4 11 0x2068aaf4693ac90c243116c85334d1)
(br 51
(k 2 2 0x2e4a5)
(br 88
(k 3 3 0x29c5c91303)
(k 5 14 0xc535c212735e91287a8e61c7e778b6263473dcc54952b81903225093345551a9c53c04d1))))))))))))
(br 169
(k 5 19 0x306a2a769d5f1b4714d4a5344473bcb913cc52f4852446f)
(br 82
(k 4 11 0xd72e50340493214671dcef26ccd)
(br 94
(k 5 17 0x1722a2b940d8aa313c7714e933bc533ac691f467224d726ec1)
(br 72
(k 2 3 0x5cb1495)
(br 66
(k 2 2 0x76a3)
(br 98
(k 3 3 0x40c39572a7)
(k 5 10 0xe55384da9d82813bc204519e48953ae43993551a029926e53840a9d82278ce37a4c49b4495))))))))))))))
(br 73
(br 64
(br 101
(br 132
(k 2 2 0x242a9)
(k 5 11 0x149292b125442a8a3a66a5398b2134490b94a89cb072a2a3d0c117455aca31ef61909a301))
(br 56
(k 5 23 0x6690ac8a828a912a32543f59c8f344e92f56f4dce554cc517c673bcc1)
(br 69
(k 4 9 0x630e63490e2f8a3329123e922a7)
(br 162
(k 4 7 0xad21446a6aa3314a951d65)
(br 96
(k 4 8 0x1038a8a75895a47a6c90aa48d)
(br 132
(k 3 7 0x18f40d530f49b59525)
(br 77
(k 4 12 0x2147aa9454c563d9110aad4dc891cc91)
(br 98
(k 0 0 0x0)
(br 169
(k 1 1 0xad)
(br 114
(k 2 3 0x81a82a7)
(k 5 22 0xd10ad2a3bd616c2a1b0ea7225a56358b5bd65255252151533444a2a7ba3c53a3454bbc67)))))))))))
(br 77
(br 104
(k 0 0 0x0)
(br 155
(k 3 3 0xe695242a9)
(br 162
(k 5 13 0x2bc57a9d1540495294b3aa4549dc328e70f21d4715e91292c1)
(k 5 18 0x8395a808ad4a90f3b856a9d6215b5355c77406c21f9ccc5214a51bca919d4721c87a6680a2ad7))))
(br 50
(br 162
(br 104
(k 4 11 0x21d09244af51d615d448d5d3339537)
(br 94
(k 5 16 0x10f9098b3d59d854d484bbd47243034953347c7112189a6681d0549)
(br 101
(k 5 13 0x4245698b215951f3dd47454e91ef01152851ca4554f4924295)
(br 68
(k 5 14 0x3a5411ee81c85492950f45462a2c994049c9c48f18c95)
(br 156
(k 4 10 0x29c912bf215050f55c90d0d252931f2c347)
(br 114
(k 3 4 0x1bd18c62a64a9)
(br 107
(k 3 4 0x61535314a9)
(br 98
(k 2 3 0x57bbca3)
(br 24
(k 2 3 0xfdeeaf)
(br 84
(k 1 1 0x1b)
(br 56
(k 0 0 0x0)
(br 178
(k 0 0 0x0)
(k 5 17 0x8d15e3b88d538fa3bd4af7146410ad9a944915249914a66a544587457a06391df431ee1b37a63)))))))))))))
(br 129
(k 4 12 0x1c4ef242a72444ad0d012c4c52148d1bc5f)
(br 155
(br 119
(k 0 0 0x0)
(br 102
(k 0 0 0x0)
(br 104
(k 2 2 0x45521)
(br 84
(k 3 4 0x42442a03210db35)
(k 5 21 0x11a554054718516afab54b0af90a9ca51e4715a50931484af49095e8522b49244b1)))))
(br 98
(k 2 2 0x991cacb)
(br 88
(k 4 11 0x1eea959ca715eef454551b491254e5)
(br 114
(k 3 4 0x3dc85254cb)
(br 81
(k 4 10 0x404f725515344871e4af42477)
(br 72
(k 0 0 0x0)
(br 197
(k 2 2 0x8b14ea9)
(br 104
(k 2 3 0xaf2548f)
(br 74
(k 2 2 0x2b4a7)
(br 69
(k 4 11 0x635448d1a4bd43d092247926471)
(k 5 18 0x4cc46a6613e028f9d2be90e7ba8e66a9207a86b78a73187bc24a726ad777a3d15)))))))))))))
(br 71
(br 81
(k 4 10 0x9aa925286263292908a63b91256bdc4f1e4af)
(br 59
(k 1 1 0xa5)
(br 104
(k 2 3 0x54a1d37)
(br 56
(k 4 11 0x4557a54a7287a0284a6e83d4cef)
(k 5 9 0x2a6af32ca54d418d4e952c458883ce54e215ee52867658dea92ae53a6e424534d5eeef)))))
(br 162
(br 104
(k 3 3 0x3bccb1ca77)
(br 119
(k 4 9 0x29d3355c5f4dc57a0689bdc6f1dc91)
(br 70
(k 4 9 0x6f1b491524e528c5f314af)
(br 123
(k 3 3 0x772b42f66a71)
(k 5 18 0x16f90a12a728d7526b5133439504914cc24546c5116c1266af17a7121ee50ce55d4f03)))))
(br 183
(k 4 9 0x15f1eeef3146f327371dd61344a3)
(br 119
(k 3 6 0x2a6898b6af43d21)
(br 129
(k 5 17 0x286bcb1aa88f2468faaf8be428e2a791283954d12af31)
(br 104
(k 3 6 0xee8b584794cca3)
(br 81
(k 4 7 0xbd0baa5642a4c544ac24af)
(br 56
(k 4 10 0x21d8d3ac91584c143d572f442982b08cead)
(br 70
(k 4 9 0xb115b532bdb54d4a55850715ee5)
(br 96
(k 1 1 0x19f)
(br 176
(k 3 5 0xaf315512c4ad)
(br 197
(k 1 1 0xb1)
(k 5 24 0x9e99aa8a2c031c54b28b0c5011457d19c991855a5e8fb354cd091e49121490b1453b943904eaf))))))))))))))))
(br 117
(k 5 19 0x811acaf134a923c213473351523cca358920f8c65490261146d76ac43102b154c73)
(br 143
(k 5 18 0xcb31412aa7397025295292a7270ec6aa8a3479a2448cb358659478789d1451ae4ef)
(br 92
(br 62
(k 0 0 0x0)
(br 51
(k 0 0 0x0)
(br 81
(br 123
(k 4 6 0x1166168e6bb153130f27)
(br 129
(k 4 11 0xf272a124dd1d25294851cc449c4af)
(k 5 10 0x5ea9d874c48388153915c2a73470b6b121e89a6240a428a94cd1224d7)))
(br 71
(k 0 0 0x0)
(br 68
(k 0 0 0x0)
(br 104
(k 0 0 0x0)
(br 83
(k 5 18 0xa2a395551d273bcf74955a408c21cb034947e8b1343ca94912aaaf3149ad456b)
(k 4 14 0x37ba86218f28b1ccad2c44d5ac6329547))))))))
(br 87
(br 84
(k 0 0 0x0)
(br 213
(k 0 0 0x0)
(br 162
(br 71
(k 0 0 0x0)
(br 33
(k 2 2 0x2aaa7)
(br 13
(k 1 1 0x101)
(k 5 15 0x659cd274043de065eb06149dc5395aa18a2aa8d24c9223887352a2caaa26ef344489326b1967d))))
(k 5 15 0x1cacb0aaa710d0349cef3441b2445b405831aca3))))
(br 162
(br 68
(k 2 3 0xad3349b)
(br 98
(k 5 14 0x25245962d932a714c458735eaaaa312240c5451b5c2aa1429cca9b1471328ea9)
(br 83
(br 72
(k 0 0 0x0)
(br 71
(k 0 0 0x0)
(br 102
(k 0 0 0x0)
(br 82
(k 1 1 0x147)
(k 5 22 0x6917a73051c9d436f55a81ac2a48fa4cac6a0aea469b43e9849b4e4ef2ab090d2a917a9e9eee5)))))
(k 4 9 0x809ae8197a6b1cca33bca5))))
(br 71
(k 4 8 0x24a6897aa33bc952146b)
(br 64
(br 138
(k 1 1 0x9b)
(br 83
(k 5 19 0xf77297ab3a86a0c0cd749d011ef2155525315871a472b2c952c272a4b09)
(k 4 11 0x5189b54d8458b948549491314ad1ac95)))
(br 119
(k 0 0 0x0)
(br 66
(k 0 0 0x0)
(br 13
(k 0 0 0x0)
(br 68
(k 0 0 0x0)
(k 5 22 0x15abca9d09544aa4ca2c5dd4ea1a02d7acecfa1e218f22d89a34a0668a9e838ee6304a8d33471))))))))))))))),
(br 108
(br 132
(br 162
(k 0 0 0x0)
(br 81
(k 5 16 0x31c90a1515495411fca5434bb10451274992f49ecc481)
(br 138
(k 3 4 0x20d5324d31)
(br 65
(k 5 11 0x30a4f50c6b1747920ea520f252aa62a1c93bdc93)
(br 147
(k 2 2 0x18ca5)
(br 123
(k 3 4 0x8b9ba4c73)
(br 67
(k 3 3 0x51c39d0d4b)
(br 165
(k 4 8 0x29c3ecac95a953f50ceb2bcd7)
(br 146
(k 1 1 0x81)
(br 98
(k 3 3 0x264bd10b21)
(k 5 14 0x15a7954c90a62468e2b0a8e9bcf50d0a52b6853cd546954aa3c3c42982b0d94412426b)))))))))))
(br 82
(k 0 0 0x0)
(br 158
(k 0 0 0x0)
(br 62
(k 3 5 0x99c94bd48527)
(br 135
(k 3 3 0x24b1522b27)
(br 146
(k 3 4 0xac962d726731)
(br 162
(k 2 2 0x28d33)
(br 152
(k 4 12 0x162a1c556154d554dd4d5456552cf7)
(br 66
(k 2 2 0x14928255)
(br 170
(k 4 8 0x2bc57a4222932a08b175c5535)
(br 212
(k 3 3 0x564a1242af)
(br 178
(k 3 4 0x3825072249ec381)
(br 166
(k 1 1 0x15d)
(br 131
(k 4 8 0x338bb9f8d73acf260c5456a429b3dd51)
(br 174
(k 2 2 0x114c5)
(br 182
(k 4 11 0x1a8de6937150a4f761456a1c4cbad41)
(br 22
(k 4 7 0x2b24ce9f0d4aceb484ad)
(br 117
(k 2 2 0x53d2b)
(br 77
(k 3 5 0x21d1b15064c5)
(k 5 11 0x10d1832119d1062a58666485819a98556aa2d721cb596290981b095b271ae5664f8d))))))))))))))))))))
(br 164
(br 135
(br 147
(k 3 4 0x3050768d61)
(br 163
(k 4 10 0xa89a36329f313049b284b956c93)
(k 5 20 0xa8a42b78e79f2045361c7f20eeb56ca5d646b5b55d2974514ec3cc4bbd8c90a2a53a032b2a6b9)))
(br 162
(k 1 1 0x81)
(br 146
(k 2 3 0x8ecacc7)
(br 114
(k 4 9 0xb5d8c5ed0ccb52c90a0c934fcc7)
(br 138
(br 131
(k 4 6 0x54463c9c60b5ceb2e4bd)
(br 179
(k 1 1 0xd7)
(br 159
(k 3 4 0x5aca358c8b)
(k 5 11 0x1dc9babc60b5c9915ef726ee92f7590a374ae4ac9d257926a9b267b9a33126a31bac28eb727))))
(k 5 12 0x24293d5493c3490cdc83a1b5d2bb3f19440643851274354d90aa295b148ed9535))))))
(br 178
(br 73
(br 117
(k 2 2 0x26b13)
(br 137
(br 191
(k 2 3 0x16754545)
(br 138
(k 4 8 0x43535394f73a55143d7b)
(k 5 11 0x1673dc7ba96748f772d0c22e1287da4b3c94a5d443bd3ca29cb3326737)))
(br 162
(k 2 2 0x53533)
(br 132
(k 2 3 0x13f52ca3)
(br 128
(k 0 0 0x0)
(k 5 23 0x1b12b4855ec68cfc732749b52cb3d747d294c15840eb954d4e55149499a630f4f487ba49fa1f07))))))
(br 101
(br 131
(k 2 3 0x68a7f09)
(br 155
(k 1 1 0x113)
(br 159
(k 0 0 0x0)
(br 169
(k 2 2 0x424eb)
(br 83
(k 1 1 0x127)
(br 161
(k 4 8 0x13333d9ca33ad3965cd7)
(k 5 18 0xe54cd2543457575093055b4e47f226a3182aeb5c87d8ca5a0ceb2ce8990d99c9c93ab660e9e87)))))))
(br 94
(br 152
(k 3 6 0x1b626bb4f489d4d15)
(br 104
(k 2 3 0x3dddf09)
(br 96
(k 3 6 0xa1aa7091d70743d15)
(br 168
(k 4 12 0x425454d4652b489534b92151d39515)
(k 5 15 0x86a84a0c555d5150f5854d2132522b711e48539487ba51d)))))
(br 87
(br 147
(k 4 7 0x57499c34ad5150147539)
(br 137
(br 117
(k 1 1 0x109)
(br 81
(k 2 3 0xf74dcd7)
(k 5 11 0x266a2e0c7bd4c98a2c9b2a254e8a7b2a74f0e53d9a2426c2a19764d95b4b4dc928da2b6ff15)))
(k 5 14 0x60ccc892669d0a33de6e99c55251473f4f4e94257b26f013ad45)))
(br 66
(br 96
(k 3 4 0x3ad1541d09)
(br 86
(k 3 4 0x8ebdc7f2269d)
(br 99
(k 3 5 0x4551d23b0141c83)
(br 131
(k 3 4 0x27e7b9a2bb)
(br 174
(k 3 5 0x1314dd2543d3d)
(br 104
(k 4 13 0x20627674fd2b395374cd1522489bbc72c3ca5)
(br 128
(k 1 1 0x10f)
(br 159
(k 2 2 0x29527)
(k 5 12 0x43d1345489284c514681152316128a94cb4b0e87bbca5a4e3f9d6a9a6e99a4a879d35b26745)))))))))
(k 5 19 0x44d2531d33224a72e47341c89a131514f0d226c509254cf462a1c9eb045c8d443a9456ac4e9))))))
(br 101
(br 206
(br 161
(k 5 16 0x24b132c49353d551fd3547472d148eb5c8929d3951c83)
(br 137
(k 4 11 0x52d314d4c15456f35ceb1d7532a3372c327)
(k 5 15 0x23a84d3d372bc8749d3f21a4350f62aaa92a72c1a8a4de3a9a9837296274a8d53)))
(br 96
(k 5 13 0x12135d6918c9341c7f1afab2aaa8bad4543c6bc3525)
(br 87
(k 5 16 0x89c35093a52526f2121451d6c675dc874fc6d6b727203451ae546271d2664493a9e9d29290e83)
(br 192
(br 107
(k 5 14 0x6290f0d10250c84b144c992b5515355d20290cd454d1479)
(k 5 11 0x52ae3092135d4d545096eb21262c1ca29ca52c7484a1cb394549cfb13))
(br 162
(k 0 0 0x0)
(br 137
(k 4 12 0x22d7b58c47394874cd9715d272ed0f)
(br 107
(k 4 11 0x2a93a45aa28eaa462c25276149fc9553)
(k 5 12 0x87c750d41ca34fc53e1e9bc248798f84dc57710983bac8ea1cad94727))))))))
(br 94
(br 192
(br 96
(k 3 7 0x89bdd0743d0d424e5)
(br 80
(k 4 8 0x848e244cdab5a0e5dc54e9)
(br 56
(k 5 14 0x25656a9f9d50d796a48acc56d2a2a7ba4a922b075850d)
(br 168
(k 1 1 0x99)
(br 152
(k 3 4 0xe54d51512713)
(k 5 14 0x21aa29d2a68d6ae95b21041a0b3a42c542a8750f2c3352ceef34ac28b2bc932ae90a72a8aa9))))))
(br 206
(br 137
(k 5 13 0x4d5511de9a893a99765562a72d145acee26a86add3c8acdc84a2b27152535770f29e38b14eb)
(br 116
(k 4 9 0x13151ca13dd374ad3f49c83)
(br 114
(k 3 6 0x43c9350d3f4dcc1)
(br 132
(k 4 13 0xa1a8450c546529485544a1b4493305454c479)
(k 5 20 0x474639c4eb5750f5356d2953521f455c56110ad1285314954b262a924eb694a98c3559)))))
(br 96
(k 5 13 0x11522b331b4e95b457b9490c35095a4c710aeb41d0f)
(br 107
(k 4 10 0x4189ad31d494a1a4b15434c1b1c84bad07)
(br 137
(k 2 2 0x52d71)
(k 5 14 0x79484c3c3d4b20f711274327a8e87a418c586912a89878acac87ba4f71d73321298b945184f27))))))
(br 87
(br 199
(br 117
(k 4 10 0x4ad43575393457f53c9b4fd33)
(br 137
(br 173
(k 4 8 0x315af21243533954f5ed33)
(br 67
(k 4 11 0x125274953d53d4320d8314d2130767)
(br 153
(k 3 4 0x8eb045d92567)
(k 5 13 0x12754d15285212d2a0e7435d9d350a6a31ef714954324a6294186a6ab19824d62ad7))))
(k 5 15 0x35c5752ce54753f5ec833dc60a2a92cccc1aa6b7c2441c049fd0c8ea4d5b)))
(br 137
(br 114
(k 4 7 0x515430db374d42ac854d2ce98a6aef)
(br 176
(k 1 1 0x19d)
(br 134
(k 3 4 0x485151c4c1)
(br 96
(k 1 1 0x145)
(br 132
(k 0 0 0x0)
(br 142
(k 3 3 0x1514c4b5a6f21)
(k 5 16 0x1b526aad67d3753cb5d0c9326bad2c42aadb4122b692ff5132f3106d8a9d7532434d1eeef)))))))
(br 132
(k 5 12 0x18350cc1c55274c4c9d7456a954d287a51dee530a7ba9a72a2a9fd4ceb)
(br 114
(k 5 16 0x2b7373bc7726d5d58d8720c933054b4fc1d51551)
(br 162
(k 1 1 0x13f)
(br 96
(k 2 2 0x4550d)
(br 82
(k 4 8 0x1311c49d15b01214e9284eb)
(br 116
(k 2 2 0x2ba53)
(br 66
(k 3 4 0xa6a7f5b30f2b)
(br 128
(k 4 13 0x50e67352758556d8d5ed9329b694c4a5c74eb)
(br 84
(k 1 1 0x121)
(br 138
(br 76
(k 1 1 0x131)
(br 78
(k 1 1 0x55)
(br 181
(k 3 4 0x4ad213dd37)
(k 5 14 0x1c6cea0a6250916a8b5c35d5958e72a89ee98dc4959479d15b5b267932622b6733f2b727))))
(k 4 14 0x15390a8643b155958d3f475273dd5d1c531)))))))))))))
(br 116
(k 4 8 0x41a8ab93aca2c4c872954d)
(br 66
(k 4 7 0x5dc8462a1d33226f71217bc54c1)
(br 96
(k 1 1 0x115)
(br 166
(k 1 1 0x87)
(br 82
(k 1 1 0x15d)
(br 176
(k 1 1 0x109)
(br 76
(k 1 1 0x109)
(br 128
(k 3 5 0x10944d0d2c521)
(br 86
(k 4 8 0x1af35514250d5132a487a12449528b)
(br 162
(k 2 2 0x44d33)
(br 194
(k 0 0 0x0)
(br 138
(k 5 13 0x12143c458ce6d08b58a1e43936714c5333ad27424cbc4cc7)
(k 4 15 0x1758ab1a6299aba898e30d224f72c4c72ed8d)))))))))))))))))))
  ⟩

private theorem certificate :
  ClosedState 0 238 (0x2000c010000000000000000000000000, 0x120124d20b0480082000000000000000000000) ∧
  ClosedState 0 238 (0x1000002000c010000000000000000000000000, 0x20124d20b0480082000000000000000000000) ∧
  ClosedState 0 238 (0x1000002000c010002000000000000000000000, 0x20124d20b0480080000000000000000000000) := by
  rcases cert0 with ⟨s13, s8, s7, s5⟩
  rcases cert1 with ⟨s1, s4, s10, s12⟩
  rcases cert2 with ⟨s6, s0, s11⟩
  rcases cert3 with ⟨s2, s3, s9⟩
  exact ⟨
(br 79
(br 175
s0
s1)
(br 151
s2
(br 157
s3
s4))),
(br 151
(br 73
s5
s6)
(br 157
(br 79
s7
s8)
(br 79
(br 175
s9
s10)
s11))),
(br 169
s12
s13)
  ⟩
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro c hr hb s hm fr fb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact conclude certificate.1 hr hb fr fb
  · exact conclude certificate.2.1 hr hb fr fb
  · exact conclude certificate.2.2 hr hb fr fb

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4.result

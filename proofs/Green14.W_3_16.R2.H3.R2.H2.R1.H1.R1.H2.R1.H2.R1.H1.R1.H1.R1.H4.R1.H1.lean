import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

-- Credit: @bigdegenenergy
-- The checker adapts Michael Siebert’s merged Green14.W_3_15 certificates.

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1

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
  ClosedState 0 238 (0x602000c010000000000000000000000000, 0x4d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x40202000c010000000000000000000000000, 0x10555d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x5002000c010080000000000000000000000, 0x34d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x4202000c010100000000000000000000000, 0x55d20b0cc0000000000000000000000000) :=
  ⟨
(br 144
(br 136
(br 159
(k 4 9 0xa0af459e2761304ab2e4a74a549)
(br 195
(k 1 1 0x14f)
(br 102
(k 3 4 0x31aa9ac28b)
(br 96
(k 4 12 0x12524a5ba56ae8d23eb0ab8a5e55a5289)
(br 165
(k 4 11 0x14f475a5585334947d5c55d5552f)
(br 148
(k 1 1 0x199)
(k 5 16 0x31549615550abb519da55858d4952f5753326624ad7a4dd499b643a92ab4a928eaaa45a2753)))))))
(br 96
(br 148
(k 3 3 0x3942862b49)
(br 94
(k 5 19 0x2862dca7a0dc47d2e331133b8e45a11238d2acdaa2b7528698df5695b51d584899344fb64a9)
(br 85
(br 108
(k 0 0 0x0)
(br 128
(k 1 1 0x45)
(k 5 16 0x24d61574bb194a14ad2f4fd250cb312c2b3a5ea9ae2a087298ab6c6a7e65d148ed5c8ab34a9)))
(br 91
(k 1 1 0x15d)
(br 84
(k 2 2 0x12b5f)
(br 49
(k 4 10 0x35d1d4c5715cd4f44ccd404d9)
(br 93
(k 0 0 0x0)
(br 160
(k 1 1 0x16d)
(br 175
(k 5 17 0x24ca14ad4f312525423f44ca7abaa4afac6af6aba569991ea1aa666dcc49c7463b647292acb)
(k 1 1 0x115))))))))))
(br 146
(br 114
(k 5 17 0x2e6865591f59515551dd1318da122697dc58924f33173410c749122cb)
(br 169
(k 3 6 0x7928b75625494cd41)
(br 69
(k 5 12 0x50a926396e6cd0c6668b272bf310c7411b27522693a62bd2ae2f6263b9ae989df71)
(k 5 14 0xb925e50ca5af99d7155cac9e57d25f3124f2b263330b9e365e5ea0eafd243cd2d41))))
(br 46
(br 196
(br 164
(k 5 11 0x26c52cfc34a2ae51e4d718d7532cd9356bd17af7)
(br 114
(k 1 1 0xa5)
(br 160
(k 4 8 0x1ce2a5091354bdc2f6273f142cd2af1d)
(br 152
(k 2 3 0x39c54cb)
(br 151
(k 3 5 0x32ca29ef572f4d9)
(br 180
(k 1 1 0x175)
(k 5 14 0x18d28657e7f4569cf7287831eebd27f8517b2b27e50eac8adf4a197a3ca2a2f67f751b27525771)))))))
(br 82
(k 0 0 0x0)
(br 186
(k 5 11 0xbd26d734c4565565ed2448853a44be46976b3952cb1562ad523c91a5d946d92d2a4ae445a871d)
(br 114
(k 3 3 0x44c93d24b9)
(br 101
(k 3 4 0x2347f24507)
(br 123
(k 4 11 0x262a0957153646bb14acd14b718ab947477)
(k 5 11 0x509b58d357152d2bd6948a8b956757294749f9726bd24509b3851579f97b45)))))))
(br 92
(k 3 5 0x751f4a723549)
(br 80
(k 4 9 0x44ccd136a55f515395412dd29)
(br 36
(br 114
(k 2 2 0x4cccb)
(br 176
(br 84
(k 5 15 0x22e3a46afa89aaa9135c62bdc9b4c4cd09162a94691465f5364698a9891ed9)
(k 5 12 0x26d4511aa70bd62936aaafa3aa442ae15313342457aa517ab7))
(k 4 8 0x2547917ad9334b728a6c92aa917a62a9531)))
(br 102
(k 4 9 0x36489114a28d4e52dc7529d71)
(br 26
(br 160
(k 0 0 0x0)
(br 164
(k 4 11 0x7735c3baec9faa4d91a5752dcbd5f531)
(br 152
(k 3 5 0x5c57312abd474a5)
(br 148
(k 2 3 0x11d2a4c5)
(br 108
(k 2 3 0xbb57d71)
(br 101
(k 2 3 0x171474d7)
(br 52
(k 1 1 0xa9)
(k 5 12 0x5841f9753a8a9bea2b572c37118c8a8d752d2f4fd2744d5529493df6c2bd13f3a98d5eae39d))))))))
(br 148
(k 3 4 0x13f32caab64e5)
(br 114
(k 3 5 0x4cca5157272dd13)
(br 186
(k 4 13 0x1b4c531c8f1f4469dca72ec69224b72f465)
(br 98
(k 4 9 0x9f17a8b2ec93a8cafa6cd924cafcfcb7)
(br 68
(k 4 8 0xa517aa49b25d923455f4b7)
(k 5 15 0x17b27565836149b17b134750155c8d0a524d1d5f71b5f13f5671b450a96bb64b7)))))))))))))))
(br 123
(br 148
(br 108
(k 5 17 0x2a659e6a95a5ea7a86a5aba2faa4791fc8b4fca1304a3)
(br 92
(k 3 6 0xc2bd60479275b1)
(br 80
(k 2 2 0x674a5)
(br 138
(k 3 4 0x264d73047f)
(k 5 21 0x6c52f06eab1ce664f946a7b3b6922c5b2dcbb0d7b2d74c119660c4d271cb3f1af4926660946bd)))))
(br 104
(k 4 9 0x454cb262bb2f5755655d39555)
(br 164
(br 147
(br 92
(k 2 2 0x1caa1)
(br 91
(k 0 0 0x0)
(br 107
(k 4 10 0x54df4555576717c8b1dc55b2cc141ca7)
(br 96
(k 2 2 0x27d1d)
(br 196
(k 1 1 0xe5)
(br 72
(k 5 13 0x72df545157752c33528a63224b49ca99554ac9750718a44b26838ba72c74acaaac8942afb3b15)
(k 0 0 0x0)))))))
(k 5 27 0xb9aa6b2abec9b1251cc4d759d81394d91f56b1dd5d5154b1cd57225434cd2f41d61))
(br 142
(br 147
(k 0 0 0x0)
(br 172
(k 1 1 0x157)
(k 5 16 0x15262a8aeb96e4f9455e973331834f5bca2d2d812ca65ac2b6a56b7ac6a0cc5550c5a099735)))
(br 170
(k 3 3 0x5151526b27)
(br 92
(k 5 15 0x133314cc8ad1450dac72c1d891e4cd0e550cbc8ac9cce9a55727575)
(br 152
(br 151
(k 2 2 0x53d2b)
(br 101
(k 4 9 0x28e29c9d435c449c4ca329cbb)
(br 59
(k 2 2 0x44d5f)
(br 186
(k 4 11 0x28cab2dcbb29d5d52d2735d1528f73)
(br 73
(k 4 9 0x1612dcd72bec1264a71474f2acd9)
(k 5 17 0xa926a47942a99822868ac992aab16d8929d130eabb295152c2b7))))))
(br 62
(k 0 0 0x0)
(br 147
(k 1 1 0x145)
(br 151
(k 2 2 0x2f4d7)
(k 5 19 0x257452ed6552d8d5e8da65ab2abd046bb04e526b7529f152dc4494e4ae6aa5a2acd28b5d)))))))))))
(br 138
(br 137
(br 171
(k 5 13 0x1634ccbd50d6917a4ec9499cfd5f1264ea87455bc5135d27)
(k 5 13 0x7517ad95c42ee6aaca62a9a872949449d475f28ac117663ac69fd0493b5cb4a62b7))
(br 102
(br 59
(k 1 1 0xb7)
(br 91
(k 3 3 0x54ca1d5d59)
(br 73
(k 4 8 0x6750d3c4126c6bd9c89262a7)
(k 5 20 0x4c43f98115f63cc463a854f49cabdc525625b214e8232a0eab09b48b5cb2a745b224a7156c1))))
(br 160
(k 5 16 0x262a1a4653d7a9988bc19ca4eb1265926a32b2c1a4725174c12c6d7)
(br 104
(k 2 2 0x9113727)
(br 96
(k 3 6 0x4cd434acbd36545)
(br 92
(k 4 9 0x50e05315d4acd25891a4acc9449)
(br 148
(k 2 2 0x262a3)
(br 162
(k 2 3 0xb3ab2a3)
(br 192
(k 3 4 0x2fa4dab2a3)
(br 80
(k 3 4 0x14927eb193331)
(br 193
(k 3 5 0x4ce92a194691)
(br 186
(br 48
(k 0 0 0x0)
(br 179
(k 1 1 0x135)
(br 152
(br 101
(k 0 0 0x0)
(br 78
(k 1 1 0xb7)
(br 91
(k 2 3 0x26e6695)
(br 60
(k 4 9 0x1252f52729c696256535c99)
(br 54
(k 4 8 0x34635ade288ea4c92691)
(k 5 13 0x2ac48b5c6baf45b1fc772bec70bd2398e39a4ea4926a30aba4a9c9f137251229912b65))))))
(k 3 4 0x52533644a3))))
(k 4 12 0x6552598b124c8f24498a5b92bb8d64bd)))))))))))))
(br 147
(br 128
(br 96
(k 3 4 0x2ad2952495)
(br 148
(k 2 2 0x1975d)
(br 142
(k 2 3 0xa2d5d49)
(br 78
(k 4 8 0x9944d5f1d4cd5a4a1152d9)
(br 58
(k 1 1 0xcd)
(br 101
(k 2 2 0xa913313)
(k 5 14 0xa3264b192f2ed334ab644a9b4a4abe791ae2edb27d13673146a1294b29b2cd0d94cc4ca293357)))))))
(br 104
(k 2 2 0x28ecb)
(br 102
(br 91
(k 0 0 0x0)
(br 142
(k 0 0 0x0)
(k 5 22 0x9d14655a563e8a3d8eb24c498aae7e2c6ab638ab4eb063cb6557184752e48b224a529c5b30469)))
(br 114
(k 4 10 0x244a4cbcc112b59604b91c4a144c81)
(br 108
(br 137
(k 4 10 0xa90865dd6529177871e44da745db1463af4c1)
(br 148
(k 4 9 0x1f4992ac9d2a4a14fd350c554a5e3c93aa3)
(br 96
(k 2 3 0x9b254d7)
(br 94
(k 3 4 0x1312566a91)
(br 192
(k 3 5 0x2acafd645d35d31)
(br 62
(k 2 2 0x9f306bb)
(br 57
(k 3 5 0x4f254bb314a3)
(k 5 14 0x91146c19320ca4ad8c9f4daa52f19c7931a5666275274ac8914a8ba4be62ab0ab989a4b0a62d7))))))))
(br 137
(k 2 3 0x5dd14c1)
(br 81
(br 92
(k 1 1 0x91)
(br 57
(k 1 1 0x51)
(br 78
(k 0 0 0x0)
(br 54
(k 0 0 0x0)
(br 80
(k 4 9 0xa94c55d4a589264951d443)
(k 5 12 0x19d1fca5254913b95fae91255d24aeca4a290247aca538ea3ca52bd))))))
(br 148
(k 3 4 0x28454983692b2cb)
(br 172
(k 3 6 0x2c345605631e531)
(br 176
(k 4 10 0x2929aa8e9fcbd555142f8ea5094b2358d1d)
(br 192
(k 0 0 0x0)
(br 80
(k 3 4 0x9548c4dd14a5)
(k 5 14 0x12f2fa2472f988a9274792dcbb60c813155d2252a25e69254912251d60d245497935d82bd)))))))))))))
(br 148
(br 92
(k 0 0 0x0)
(br 172
(k 1 1 0x9b)
(br 131
(k 0 0 0x0)
(br 114
(k 4 11 0x528fa5596e4da7ea0aba63a9333)
(br 142
(k 2 2 0x58cc1)
(br 81
(k 2 3 0xb1c4d3f)
(br 108
(k 4 11 0x15297ccc732ecb3b049f9748b61c89b1c79)
(k 5 14 0xa5262cc9562a913608d744cd666513778bab1a7f335b47316d1f66636976bda86898ff2f))))))))
(br 146
(br 172
(k 1 1 0x89)
(br 137
(k 1 1 0x145)
(br 151
(k 3 4 0x795147515741)
(br 160
(k 1 1 0x157)
(br 164
(k 2 3 0x13551d1d)
(br 193
(k 0 0 0x0)
(br 165
(k 4 12 0xafcc4d92eebd55557594cd50c5f4d563)
(br 170
(k 0 0 0x0)
(br 154
(k 1 1 0xcd)
(br 149
(k 1 1 0xcd)
(br 171
(k 3 5 0x6693a60abac7)
(k 5 21 0x15331d67514245312ac5b574692859aa18916cae6658c7b38ea5eb3244d1cef41d5b))))))))))))
(br 114
(br 137
(k 0 0 0x0)
(br 165
(k 0 0 0x0)
(br 104
(k 1 1 0x133)
(br 92
(k 4 8 0x28a66a7ea1922a4b02a1)
(k 5 20 0x474c58e6a2ac6cd3149d595071a66650a9e97a7e594c15cd07624c5958eaa4d0479)))))
(br 159
(br 164
(k 2 2 0x514c1)
(br 92
(k 4 7 0x31c95d154f224bd34507)
(br 137
(br 58
(k 2 3 0x4d97b31)
(k 5 14 0x13f45344a50a3ab94a77b1ac08c741445310ca52946c7152c52ec445b231d853154f54982bd))
(br 94
(k 5 24 0x12a95aa6ada86b6896399a2a7aae83a8291304a7184892a4c55955559d23)
(br 102
(br 154
(k 2 3 0x16331d23)
(k 5 13 0x156a715211c7d17c4e87ea755a9f2b28f5730455a4c95cbc55e82328eabba86a7a232312755))
(k 5 18 0x954acab15660adab093e3ba8a57576a1b02a5ab29b4d455cbca925698a6ab48eaa59113ca954f))))))
(br 164
(k 5 16 0x1313669e83aae95555352957d58cb49b32f59d4b514b9)
(br 136
(br 98
(k 0 0 0x0)
(br 142
(k 5 20 0x6083ca029555d6150465539462ab34a5635996048d2e4912f489)
(br 82
(k 3 4 0x9d163d2cc535)
(br 194
(k 2 3 0x79364c1)
(br 92
(k 2 3 0x9a8fb75)
(br 174
(k 4 6 0x274e4dd498d9429ebe793652f)
(br 96
(k 5 17 0x5d54b276625e9b2d8912cca9e9560d0755d6744d2f)
(br 51
(k 1 1 0x14f)
(br 204
(k 2 2 0x29ebb)
(br 78
(k 4 11 0x362c096ea9cc58d247410ef2f44c5bd3cbb)
(br 160
(k 0 0 0x0)
(br 198
(k 0 0 0x0)
(br 33
(k 3 5 0x58c57d9b3144d57)
(k 5 12 0x5507919b69989135dc3ccc69e918d797a0e336be2ec3366347b1901abaa775))))))))))))))
(br 154
(k 4 9 0x11d4054b4bcd9196ba9de6c875a7c4d2334479)
(br 151
(k 4 12 0x28a60d054f334d1365ab48cb95f575)
(br 131
(k 0 0 0x0)
(br 145
(k 5 17 0x5d495284b92959f6455d4747719b4f54d4160d5734555)
(br 108
(k 4 7 0x2bea39656bafaa5aef31)
(br 104
(k 1 1 0x11d)
(br 174
(k 2 2 0x28531)
(br 101
(k 4 8 0x57ca28c1596cea954d471e575)
(br 80
(k 3 4 0x11330495d149d)
(br 149
(k 1 1 0xbd)
(br 162
(k 4 12 0x183412accd2757154d7750ca359531)
(k 5 10 0x227410ab3363acca4cbaaf44c63a53d7a55b02c28d280ac2c1)))))))))))))))))))))),
(br 114
(br 116
(br 135
(k 5 11 0x1535bc9dd15252772928b1f276b91468513b3987393a4a516522158349182cb182bd)
(br 123
(br 101
(k 5 16 0x4f4c15246128cc52f44494a7d2ed351c5132052928b4114b27)
(br 171
(br 94
(k 3 4 0x14552491ae513)
(br 93
(k 2 2 0x2acb9)
(br 59
(k 0 0 0x0)
(br 52
(k 4 10 0x23ccd2e56b1e51360d3b22ca5)
(k 5 18 0xa353d3b58d412548d2644b17cc529cb12dd132949d96c95a46a29625396eb9)))))
(br 147
(k 4 7 0x30549244b11dc42ae53b)
(br 192
(k 5 15 0xb0aeaafd156530481565232c54128b2928acd44d63)
(br 66
(k 4 14 0x4ec7d23d29594bd314b95bd492eda528d63)
(br 88
(k 1 1 0x13b)
(k 5 13 0x13b25222e76b952cc12823fccd3d14ecd1471317aa5099aad26a498a5ca449e949609a45e97677)))))))
(br 88
(k 3 6 0xa749cb09dd295251f)
(br 147
(k 5 18 0x16147d491c5411948523ccb23495276b72649f244a2a944d97618682b929323)
(br 162
(br 59
(k 3 6 0x26c7f294cd1f491)
(br 96
(k 5 18 0x12b2247f5a5292051323c9f074394f471276911cd4133495)
(br 160
(k 4 7 0x2f25e8e2616044cb1529)
(br 56
(k 1 1 0xbd)
(br 148
(k 1 1 0x143)
(br 91
(k 3 3 0x19b812c2bb)
(br 216
(k 3 4 0x16126a92a3ea7)
(br 171
(k 4 12 0x45e04bb44ccd314954ec48a9c9b28cb9)
(k 5 12 0x67302a727cafac2cb156ef2c2bb16cb91226915f53af45868f4f1231f)))))))))
(k 5 12 0xc529cb72ce4d967a78933193da98a39da56ab182bd1363069ed2ca41de9e7317a42a82b9))))))
(br 148
(br 119
(k 4 8 0x2c5492672b43d3d2d74547d43)
(br 64
(br 147
(k 2 2 0x4cc9b)
(br 143
(k 1 1 0x7d)
(k 5 14 0x13395a267d0b0ccdee58b3ab9277410fb252274522695daca7a8b4328a5f28a3ba6c9d8fb0f)))
(br 161
(k 3 6 0x59ebf332c255544b7)
(br 77
(k 3 4 0x26693ced49)
(br 162
(k 3 4 0x16b53d3d18f13)
(br 137
(k 2 3 0x99b053d)
(br 158
(k 0 0 0x0)
(br 146
(k 2 2 0x2b333)
(k 5 15 0x831ee152f72a8ee7d344a32c4a59ad69504a887935ae435c7c53d4ba4dac5be76b2a3f2b)))))))))
(br 164
(br 123
(br 66
(k 5 16 0x24424f511cd2219ace45aad6b12755b2c792ecb7156a3aae7d1273b11f4b)
(br 181
(k 4 12 0x9ed454f27d472c55f5044fe4cb759d4b)
(br 93
(k 4 8 0x4acb92a5354f4a32c541)
(br 92
(k 3 6 0xa7d15575447910727)
(br 60
(k 1 1 0x8f)
(br 85
(k 5 9 0xc235ad25459634a4408d2357122aba4cb193b3eaaeaf92aa7a4f45)
(k 5 14 0xb0aa4489cc8b28ac548c931a45154ebd11eb15bca2a8c9395cb7)))))))
(br 88
(k 3 4 0x11d272acb7)
(br 160
(k 2 2 0x20c95)
(br 60
(k 4 9 0x49d224db04d15bc651ccb9)
(br 104
(k 3 4 0x31d2b272766b)
(br 74
(k 4 10 0x48d2b59d4721447c9cb7156bb4eca5)
(br 135
(k 4 9 0x14b1352e46b48a4e9dd149e9fcc1)
(br 172
(k 4 11 0x55c8f5ac9354d4f48d4758495a8d4b)
(k 5 17 0x29eae558ee4f91f63a4445d9c549a49eb04b71264ee9651a6c9e9cc51aec7d0baa524727)))))))))
(br 92
(k 5 21 0xbd095472c49d8ed91615356756152c52a4eaca8ea7d14a2c951f44c511f5431573343d65)
(br 135
(k 2 2 0x2c4b7)
(br 62
(k 2 2 0x2a695)
(br 137
(k 0 0 0x0)
(br 160
(br 143
(k 3 3 0x12b4528acd)
(br 94
(k 4 13 0x8f4cd5362d27514610e6c531cb72ec83a0ca7)
(br 82
(k 4 12 0x83a869d8a799a56a292aab196bb2a6b152cc7)
(br 102
(k 5 13 0xf7abaad275453b28ca1a4a95eb4771038f5acc71ef81)
(br 192
(k 4 8 0x54d3d62d6f28d431799398e51ad2a1aad45)
(br 157
(k 3 3 0x4cce1a9e63)
(br 57
(k 3 4 0x13332cf72bf27)
(br 49
(k 3 5 0x1275153352cc7)
(k 5 15 0xab0c293bdc119ac4b22ca2a7d4b31cc5156a72c4a7a4c31d4749507ab88393a864fb229b1565f)))))))))
(k 3 4 0x32d2754cc7)))))))))
(br 123
(br 102
(k 5 9 0x1413bc15b4577cecb92144296f2b10653a56a90e677)
(br 96
(br 84
(k 4 10 0x8525636ad2a594eab8aa249f481)
(br 107
(k 4 12 0x398a7a9a56bd17aad15c95a05591fd3120cb1)
(k 5 15 0x4ec14e47a4693d169294a7aa088f4f8914a89f8995abd0a717b49a2a7a49962aca6269)))
(br 60
(k 4 10 0x2a2568d23994a65314852e535)
(br 54
(br 88
(k 1 1 0x65)
(br 200
(k 1 1 0x95)
(br 94
(k 4 8 0x11a9ea45292b4e90d455)
(k 5 16 0x28f3d42a8299d152709ed2553b0ceccb1556552c44926950e2a2cd495cc529))))
(br 84
(br 152
(k 4 10 0x244934cd7f29ecb0fb2952ca55cd49)
(br 82
(k 2 3 0x3fd1c8f)
(br 148
(k 3 5 0x5543e994b1504a3)
(br 137
(k 0 0 0x0)
(br 172
(k 1 1 0x85)
(br 52
(k 4 10 0x2c2ab53d4b62d535bc45594c5)
(br 153
(k 2 2 0x27b69)
(k 5 15 0xd70bea447d48d3d55b16a9acb51153a8a6ba530a55acac0e34ad102c6935a8d849d8a8a455775))))))))
(br 148
(k 3 4 0x524ef2049f)
(br 72
(br 186
(k 5 13 0x504bd264b11f599584a2cd495d4c5eaae58b324991e9abbd593a4b9)
(br 152
(k 2 2 0x22cef)
(br 172
(k 3 5 0x1de8a8132c85)
(br 198
(k 4 12 0x9eaf6924f6a2cb94ab594974a274541d69)
(br 176
(br 82
(k 1 1 0x135)
(br 170
(k 1 1 0x85)
(br 119
(k 4 11 0xb79265c98b493a4674cd9b29cb1)
(br 169
(k 1 1 0x1d5)
(br 192
(k 5 15 0x2f52b6c59b5bd6355c7728aa726b690c5a2b8abeb6a812c5bd4cd4b)
(k 5 15 0x6f45253eafaeeabb2e5d9495592bb39496594e9ea274513ee9))))))
(br 88
(k 0 0 0x0)
(br 116
(k 2 2 0x4ad35)
(k 5 14 0x3bad72b2a33507da28aa44a96ab94a55af42957a9ea76c52e77f0a4a16a2b92a39113f07))))))))
(br 172
(k 1 1 0x151)
(br 40
(k 3 7 0x61544712649528ca5)
(br 62
(k 2 2 0x1df49)
(k 5 15 0xc291e4c94a156bd53d9d2dca332d57584e235ca549d04316828104a77927492925694a67)))))))))))
(br 135
(br 116
(k 4 13 0xccb065eb0a6692aa9933454c5292c4c1)
(br 102
(k 2 3 0x13b47c93)
(br 186
(k 4 13 0x5db453555c6d2946921559594cb24d45)
(br 81
(br 82
(k 2 2 0x35749)
(br 33
(k 0 0 0x0)
(br 104
(k 2 3 0x652f529)
(br 94
(k 2 2 0x524b9)
(k 5 19 0xb91615497268ebeb396eab976b5932e1a523f8e63ca86c9d24458b0a8767a8b0e54662c7)))))
(br 162
(k 4 7 0x57c6b27b3b2ae9550c65a3ea797aa9ca587)
(br 148
(k 4 12 0x27a85a4aa4bd3bc496a26531498a94b934473)
(br 92
(k 0 0 0x0)
(br 96
(k 5 13 0x31a4a2c6a9a8aaec98af4954c98af52750ca4e0533)
(br 172
(k 2 3 0x5bea2a9)
(k 5 11 0x31ccca4cb1d4d8760d3308f24535112b0b1ca4b5e96254e653f065867a4c4a4a464b51))))))))))
(br 153
(br 96
(k 5 12 0x4a53b122bd55d13262932c4cd282a9a554508f234952b57ae915acb)
(br 148
(k 4 10 0x2a253ec2338aa92996a1951a2a4ea9)
(br 102
(k 5 12 0xc7277635458f5ec54a4ca8d4c44ea2639229512279594ba93b63cc4a8aaf2b)
(br 116
(k 2 2 0x3bc95)
(br 204
(k 4 9 0x1b10cea8aa457e2651953451e5254ad65)
(br 152
(k 4 7 0xff515642f68f5313d5ecaca8ddd6f)
(br 149
(k 2 2 0x2e741)
(br 169
(k 3 6 0x2a545495615a479)
(k 5 12 0x1751df612c2639134d6d2a92a2c2a86852e56f0a8af36751d6f52d2732eeb45085549b42552279)))))))))
(br 102
(k 4 9 0x2b2a78cf4110b2b12bc1c7d7359523)
(br 116
(k 4 10 0xc5524c11172323c6758c794a535)
(br 148
(k 4 12 0xab495acb91cd594f4c52957b5a545)
(br 81
(br 60
(k 1 1 0xa5)
(br 104
(k 3 4 0x2a4c72247f)
(br 186
(k 3 5 0x53ced672f4cb)
(br 195
(k 0 0 0x0)
(br 164
(k 5 17 0x15576ac97a9ea44c510cb91b47f504b151d6913631caa1548ba29323f88662aa4a5)
(k 4 7 0x8b54455d8f591cccb294b9))))))
(br 104
(k 3 4 0x20c15716910cb61)
(br 65
(k 4 8 0x5d3044ad2b45585754d4ac9e4b9)
(br 162
(k 2 2 0x13b12b49)
(br 92
(k 0 0 0x0)
(k 5 13 0x1613046597a639732c54b1527d18e95566922c25458eb298b49c69491cf02306ea52d8c586a323))))))))))))),
(br 104
(br 48
(k 5 13 0x4748e86d5590635a525097a8d936af1fcc713685)
(br 92
(br 152
(k 2 3 0x339e475)
(br 40
(k 1 1 0x75)
(br 88
(k 4 11 0x1123fa8d3b0ca7b1a49b1d51d21d1b)
(k 5 15 0x276bbab6af82a81f6fbaa46c190a4ac769aa8c9b1d4671b54ec67475123a879cf93721))))
(br 148
(k 3 4 0x5a2adb531)
(br 157
(k 5 13 0x428a32ad5e9e926474da8940455a7a439d4494d47913eb1)
(br 66
(k 2 2 0x26337)
(br 77
(k 4 11 0x1311252160d3d24c99284a32bcb1)
(br 141
(k 1 1 0x167)
(k 5 20 0xa25532aba35a7aa990e50835abb5f1e4da9aabcc725695156bd0f36d10e9926f310eab118e49))))))))
(br 99
(br 117
(br 145
(k 4 9 0xa896d4aa749f2645da842fae45593f21156cd)
(br 141
(k 3 3 0x65c4313a63)
(br 195
(k 0 0 0x0)
(br 168
(k 1 1 0x12b)
(br 69
(k 1 1 0x16f)
(br 33
(k 4 8 0x65d3aafccc92e65292ed55)
(br 157
(k 1 1 0x175)
(br 189
(k 0 0 0x0)
(br 153
(br 144
(k 1 1 0x85)
(k 5 15 0x9a9894f2e4ca744eaed5f0666713b8113b6713a5e88cc8ca53d0d5a6d3a44a7a3897a4f90a63))
(k 2 2 0x2ea9d))))))))))
(br 93
(k 3 4 0x552671d08555c8d83)
(br 142
(k 5 12 0x51ca990e60c042548c3b2ce67334571358090e6b13eb9)
(br 128
(k 4 14 0x30e499884d34a747f20c85284c160c9f26489)
(br 63
(k 3 6 0x29ee9334a1254ab)
(br 51
(k 4 8 0x4de5c8b1138115729554aea1c83)
(br 67
(k 3 4 0x1d445ae48fa746b)
(br 18
(k 4 9 0xcd284851a52127cc12ac95)
(br 102
(k 5 20 0x998c6a0b063781e34a46a49469d134b90c68b6147120c6d2648d)
(k 5 14 0x509b445a748d214217025c8ee4189d98a7a275d2b6a369b146611465c9ac4a9d269))))))))))
(br 94
(br 152
(k 4 11 0x4f5693055327c991e5372bf1b1dd29)
(br 92
(k 5 20 0x5746743d371eceb4f89e43c85631444917c711e43aa56a3264a11aea7)
(br 148
(k 2 2 0x236af)
(br 117
(k 4 10 0x21c6b234792649f28c49284bb)
(br 157
(k 2 3 0x8521c95)
(br 169
(k 3 7 0x21c958db36b7c7537)
(br 47
(k 1 1 0x123)
(br 145
(k 4 10 0x4ad6f4dd715759b5dc8d27c41)
(k 5 13 0xb1c755743d6f5752b4858330650b5c43aac2be3635d573315ea3)))))))))
(br 144
(br 174
(br 74
(k 1 1 0x75)
(br 190
(k 3 4 0x4cd534951f)
(br 153
(k 2 2 0x2bf29)
(k 5 17 0x60e574f13621f772359b26c44d4d7254d563bb133b2773526a4f956d74f54132b572771f))))
(br 218
(br 80
(k 1 1 0xb9)
(br 102
(k 2 2 0x604e9)
(br 66
(k 5 13 0xf3950a44917cc526c51ae44aaad6d156eb4a477)
(br 59
(k 1 1 0x129)
(br 98
(k 4 12 0x27e6ed74ecbb1728b21d29475355b449)
(br 48
(k 0 0 0x0)
(br 88
(k 3 5 0xb926d5329c95)
(k 5 15 0x2ac933a4eb08b6b906a99363387b5195e1ea5243972892ec4956d1a66e0857279))))))))
(br 59
(k 3 4 0x194934a4cd)
(br 92
(k 5 18 0xc62b6a8d7f968788994a7ccd2347521c852849b53cab60d53)
(br 117
(k 4 9 0x2575f54c79234a14cccaa7d0f)
(br 102
(k 2 2 0x22c63)
(br 107
(k 5 14 0xc78967c084795471227f3e57e9e6049222d5618edaa4aab372841573f29)
(k 5 16 0xafcaa3a3f94e28d2a1ad166520c3b17c872846915c918bb45a3e50a66ab))))))))
(br 73
(br 148
(k 2 2 0x3ad85)
(br 59
(k 3 6 0x794aa749b22cd7)
(br 74
(k 5 12 0x3fcdca395313f374e702eccec75aeca9c7d5b04ed3d1fc0ccc275335769e792f69ca7b1b)
(k 2 2 0x18d3b))))
(br 65
(k 5 16 0xeacd0855594e508bb224e955ca32e5362f95e4391d334af3693f2b236d72572925677)
(br 141
(br 145
(k 0 0 0x0)
(br 187
(k 1 1 0x31)
(br 74
(br 152
(k 3 7 0x635d4d719d9f4dd3d)
(k 5 9 0x257352ec6467a3ac9cd3d7b60e566326b3747c6692b9aaa2aea82ada935f))
(k 2 2 0x306eb))))
(br 149
(br 79
(br 77
(k 2 2 0x2e529)
(br 158
(k 2 2 0x5eceb)
(br 74
(k 2 3 0x34cdd53)
(br 169
(k 2 2 0xe91d663)
(br 153
(k 3 4 0x89af98ca3)
(br 179
(k 0 0 0x0)
(br 87
(k 3 3 0x2e5291d337)
(br 116
(k 4 10 0x13b235a50f64cbb475314dca3)
(k 5 15 0x2c691ae51d2749bae24ca620794e4da9aaf75f2849929c8d43d725ddd49bac7ad)))))))))
(br 59
(k 5 14 0x54d3b0634edd69bb2a43831d4d9a4c95e9d0c61dd7c75ca40853a44946609328e9af3326251)
(br 74
(br 67
(k 4 9 0x75a3aa8ad2878fe4294353)
(br 77
(k 5 14 0xc61f89d42ccca7266335540f2a6eb14e8b1314ed3b471d6bb28c5b)
(br 93
(k 0 0 0x0)
(br 60
(k 3 4 0x28d0114c9d)
(k 5 15 0xd237066634dc74cc45b284a75548547445b5c125011d49d9b942a326466a66518ea4490aab)))))
(br 145
(k 5 16 0x4dcab2349951d531fd7b274693a4eb1d251ae53d13acd146a7)
(br 83
(k 2 2 0x43ca3)
(br 85
(k 4 12 0xa31478358d3d404332ec692748733535)
(br 76
(k 2 2 0x4c547)
(br 163
(k 3 4 0x891635368d7b)
(br 25
(k 2 2 0x26cb9)
(k 5 15 0x3d8b64290e46936ceae28fa8c188d29d2ec4e8bb15c7f16cc7531d6daac657ede5dca418d3b31))))))))))
(br 143
(k 2 2 0x4ed53)
(br 77
(k 5 18 0x5dccd314ec319dc611c47928499234af22cd728c1dd462761e66ad3372e529)
(br 135
(k 5 18 0x15366b52c0aa233a55974cc716148b474c52c6d728451ae529)
(br 158
(k 4 6 0x2669d4dc4aa8c759dc669d6579768b)
(br 203
(k 5 12 0xeb2665d9d69f09d99aae62932b3a62579429497353)
(br 69
(k 2 2 0x14f18a9f)
(k 5 11 0xee6b8feadd3c29f672c6665da629f132578f65599b3719a758ff8321c4fa6e5595e5097353))))))))))))))),
(br 94
(br 83
(k 5 11 0xf74847b845d1531494c7908d2ad1ec27aac4854707)
(br 99
(k 5 15 0x1b4a149c5f184911a49f0ad45b0a479ca50922d08bea32244f41c7b28299)
(br 161
(br 47
(k 4 10 0xc69fa62d9a8c6b2ac895cc79)
(br 131
(k 3 4 0x484c5524f7)
(br 79
(k 5 17 0x90a268b25673276c55149de1d31475631ee791a4ab17f2452b7b95d4f20c7b912b7)
(br 57
(k 0 0 0x0)
(br 85
(k 0 0 0x0)
(br 72
(k 1 1 0x47)
(k 5 16 0x1025bacea31a33b4ac4b1163f184c51a4892265191a42a7e991635b8c54fe2644a0c7b98ca1)))))))
(br 91
(br 80
(k 1 1 0x12b)
(br 70
(k 1 1 0x185)
(br 86
(k 4 8 0x116f71e53551d311d533)
(k 5 12 0x1468b1072b17c7b1eea9956d114685146a7a7c8908512aa698c4c458ec3c94721))))
(br 79
(k 5 13 0x59c56c85294ad4549d2528a898a2a4a9e41e6c474453116351a62a9a663d90662a9f4714707)
(br 29
(k 5 16 0x282beacabdad2c4a5288a4a98a8a9590699acf6f)
(br 76
(k 2 2 0x41cd1)
(br 147
(k 3 5 0xf72b47944cc5)
(br 137
(k 1 1 0x57)
(br 60
(k 0 0 0x0)
(br 86
(k 1 1 0xa3)
(br 205
(k 4 8 0x33a632ad311a48123489)
(k 5 13 0x9da4294a229aa4a98a66418be8f10a2b8a7c1cea4c656485023da8c1e95767)))))))))))))
(br 136
(br 99
(k 4 11 0x11d545354ad3161c691fd734cd53)
(br 29
(k 5 12 0x55923072dc851b45ba2ca12de9d2649da9ca39765596e53a66e9)
(br 142
(br 66
(k 0 0 0x0)
(br 98
(k 0 0 0x0)
(k 5 15 0x1fda2a8d1d2155ca723cb72ed832ac990d1b7a2c58e92a392b98979c3aca99b32a08c2a2e6a6d)))
(br 194
(br 66
(k 1 1 0xe9)
(br 116
(k 4 12 0xa726cbb51c994fc7b234834cc4f9fd6d)
(br 93
(k 3 4 0x47c1c8b11747)
(br 83
(k 2 3 0x958949f)
(br 131
(k 3 4 0x2a67f1d4c5)
(k 5 15 0x9f2aad14ad46b72a699890a7cab28475162d123c99128a239845a8cafa7cf29fae74f))))))
(br 83
(k 0 0 0x0)
(br 131
(k 4 10 0x13b284a294ada92a8290aa2a3)
(br 144
(k 3 6 0x1419ded54967d73)
(br 154
(k 3 4 0x29e9da8d29)
(br 18
(k 4 12 0x1472f2c0aca3aafaa9a82a8a7e2dd634f1a33b)
(k 5 14 0x4ea76c9a8d99245875457348d534fc3c8d14e922459423a89f749449d96e94a56b1))))))))))
(br 80
(br 114
(br 146
(k 3 5 0x62aec1ceb2d39d53b)
(br 56
(k 4 5 0x26b4116f3a8a3512573b)
(br 154
(k 4 11 0x333910eb215e59d525813149d31d41)
(br 206
(k 1 1 0x13f)
(br 168
(k 4 10 0x14f4fc9fd1d3b58c9952429c4cb6c9d41)
(br 137
(k 0 0 0x0)
(br 160
(k 4 9 0xa1c85234fd332d290ec5471acb1)
(k 5 16 0x851d44536333635472433f1453b1562110a3549c495946295936a657d))))))))
(br 76
(k 3 3 0x146f7116c7)
(br 116
(k 5 16 0x107a4c8436cad654d44fcec6154440a1442a6c40adc4fa9cab1d49d)
(br 154
(k 1 1 0xb1)
(br 79
(k 3 3 0x4942ac853f)
(br 56
(k 3 4 0x24f2b2dd07)
(br 88
(k 1 1 0x8b)
(br 54
(k 3 4 0x1468158cc7)
(br 167
(k 2 3 0x752dcab)
(k 5 13 0x22c45a8c495ac90aecb9a3ca72dc21546a9a6691b1c9090490c4c95cfc63b2251894c96569b))))))))))
(br 66
(br 99
(br 29
(k 0 0 0x0)
(br 78
(k 2 2 0x28313)
(br 76
(k 3 7 0xd10c4335cc814c475)
(br 81
(k 5 12 0xaccec6367472d957b09490b45312772b1ca4484b49143cea269dab33f)
(k 4 9 0x63448669fa6c485365b9ad4948cbb)))))
(br 91
(br 29
(k 1 1 0xf7)
(br 114
(k 4 6 0x2b2a319441a6c4daac9d)
(br 85
(k 2 2 0x2428b)
(br 78
(k 0 0 0x0)
(br 86
(k 1 1 0x81)
(br 54
(k 4 12 0xd12047110d59116990dc6913d531ec8d)
(k 5 17 0x49ca1cac0eb571bc575ad551fc5f20d5348e8721243312574911612ca44ed1759)))))))
(br 104
(k 5 15 0x471ac31a3d2b1328354c8b0952717c750ec691ec9b)
(br 18
(k 2 2 0x2b4a3)
(br 29
(k 5 13 0x4ec8b50cbb1572113355c1c891ac9944c7917c9d)
(br 85
(k 5 13 0x41cf72ce9faa6398a78dc92d1c73acae693a52245254a6925667630b9447a868b)
(br 78
(k 0 0 0x0)
(k 5 16 0x9d8a7a0642c095a448729d6ae50eca2aeb2a053b22e56a312c690fe7b23440a64595764a4969b))))))))
(br 104
(br 78
(k 0 0 0x0)
(br 157
(k 5 15 0x1ad46298d25b2c42d9163591e3ca7c9b1d426546c398ea78be3d936998d2264ea28c9a44adcab)
(k 0 0 0x0)))
(br 178
(br 114
(k 4 10 0x505512ec7f08449624e91e49d)
(k 5 13 0x1e499a04b626a92469311a5411cc94c4d8713563116f72acdb3b1d29d))
(br 148
(k 5 11 0xa329e9f94f50d464c54eb3dfc51c9c72a9261e56f71470751525)
(br 85
(k 2 2 0x52475)
(br 52
(br 86
(k 0 0 0x0)
(br 99
(k 1 1 0x121)
(br 58
(k 1 1 0xb7)
(br 171
(k 3 6 0x90cec6d4d45dba471)
(br 56
(k 1 1 0x53)
(br 36
(k 2 3 0xe94d521)
(k 5 10 0x4098c9d86343d3b275d2a09275156344d3192a7c89886998f62f89a44adc9f8318da8b0d676a7)))))))
(br 72
(k 4 6 0x59d2729ca1a8c23d3d07)
(br 41
(k 5 17 0x4703f0ca56e0545555162f8f6b749d331cc4d41d131bc8f)
(br 91
(k 5 16 0x5f54555440cad8b04c2331c5f2b4aaa6c4d2347b54d33)
(br 195
(k 4 8 0x6d31c9f1ec5f1ad1313e73)
(br 60
(k 1 1 0xa3)
(br 48
(k 3 6 0x28a6331c4b1ece5)
(br 61
(k 2 3 0x44a8ca7)
(br 49
(k 3 6 0x1435bf3a478f455)
(k 5 17 0x27d6d2b1d5532344c53e46a42c7125451465553d0717c4b28a9b0a28f116a7))))))))))))))))))
  ⟩

set_option maxHeartbeats 0 in
private theorem cert1 :
  ClosedState 0 238 (0x140202000c010000000000000000000000000, 0x555d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x202000c010000000000000000000000000, 0x4555d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x200000000000002000c010002000000000000000000000, 0x800800120124d20b0480080000000000000000000000) ∧
  ClosedState 0 238 (0x1202000c010000000000000000000000000, 0x455d20b0480000000000000000000000000) :=
  ⟨
(br 94
(br 107
(br 98
(k 4 9 0x3ea9e4a94a7ba2c8927c85)
(br 96
(k 5 14 0xd69313e8b20ccb11236ada451f4a88da98a7aa718ea91542aa04b713529)
(br 66
(br 82
(k 1 1 0xf7)
(br 84
(k 2 3 0x4fa3cc7)
(k 5 12 0x7e56a2433951189ac791269f256479164faa656bdc2895423d578d2041b94156984449ee39)))
(br 74
(k 0 0 0x0)
(br 26
(k 3 7 0x40d54a55458d31c8f)
(br 84
(k 4 10 0x94a8a551615699456dd5c14c54920ca5)
(br 154
(k 2 3 0x2b67a65)
(br 196
(k 4 13 0xa7a8240abea4d149f0f48323c5563551)
(br 69
(br 148
(k 3 6 0x2c2a1ab481195a5)
(k 5 20 0x56a259d5a56d6547720d311a4811f57544c56a94ba95a5523c9f63411381a28aa6d))
(k 1 1 0x79))))))))))
(br 92
(br 123
(k 5 14 0xa7a7628cc289a4e91a2c40d04559cc8d3667913e46aaaa0a4423d5651a14214fb33)
(br 60
(k 5 16 0x1ac6394e18c7a52a625b90a449222253f870a67b23c831a549)
(k 5 13 0xab10aa327c914d4a516ee51f50f09f27146c51570708234a0e949124faa2998815191aa7)))
(br 82
(br 152
(k 1 1 0xa9)
(br 71
(k 1 1 0x89)
(br 50
(k 5 18 0x5395b8714ccb31d412ac6927c832ecb0aa5493a4d125489)
(k 5 13 0x18d3e92b7303a852445692a33a2453b14792a4550ad42ca42527928d5ac7))))
(br 52
(br 86
(k 0 0 0x0)
(br 84
(k 0 0 0x0)
(br 83
(k 2 2 0xc6c1)
(k 5 19 0x60a4431345d0ae60ea7a20cc28512281113b5102b7182450d4654c4554d4489cc7b8f295))))
(br 86
(k 3 4 0x35a7c35b1ccb)
(br 98
(br 137
(k 2 2 0x13ee9)
(br 81
(k 1 1 0x49)
(br 74
(k 1 1 0x73)
(br 30
(k 0 0 0x0)
(br 79
(k 4 13 0x4a40f7457ba664994ea18ce2aa52419cc31)
(k 5 17 0x161a2a2d892dc831e54f4cd6f54ccb2149124c5d94c89))))))
(br 68
(br 74
(k 1 1 0xab)
(br 116
(k 4 9 0x1431caab1ac850f29f4f5415a555)
(br 91
(k 3 3 0x29c128d6ab)
(br 170
(k 2 2 0x27ca7)
(br 53
(k 2 2 0x22cc7)
(br 64
(k 1 1 0xa7)
(br 60
(k 1 1 0xe5)
(k 5 14 0x9310f3e89631d3e2f8fd5320c63c4c7302ba7d22478194c647a26a78a22ba66f72349f13cfb73))))))))
(br 62
(br 84
(k 4 8 0x558cb515d4853dc60ca535)
(br 28
(k 4 9 0x2147923c95184309952931cb7)
(br 74
(k 2 2 0xc10229f)
(br 66
(k 4 12 0x2450717c773a42931c611ac24d56b723d31)
(br 170
(k 4 9 0x15751186c2a4a6283955a1)
(br 148
(k 4 8 0x18114e2ad27615a49f1e4b4e956d)
(br 208
(k 2 2 0x3a545)
(br 96
(k 2 2 0x16116f51)
(br 116
(k 2 2 0x49c4d)
(k 5 16 0x5157528a558a725699a6a4fb5a89922f723d311226b0d6c71e6a214c3ddcaab1b4451e49b61))))))))))
(br 83
(k 0 0 0x0)
(br 91
(k 0 0 0x0)
(br 148
(k 2 2 0x204c7)
(br 84
(k 3 3 0x1dc8303a85)
(k 5 13 0x5720465bdc2b88f31aab1dcd6a9a7a2ad762a2f74f87b9acce988c10ceab4988513d4a9ad8e91)))))))))))))
(br 157
(br 161
(br 101
(k 3 4 0x51d7d5713ed7)
(br 73
(br 171
(k 5 11 0x14f2ee73545b763c6b99b6f30ea8d4c2268a28d56a99a2650895b8c477a3c6f)
(br 119
(k 4 9 0x16e53aea8b16ee553c732df5116f0f)
(br 148
(k 4 8 0x13e39d7cc1394a32dd51)
(k 5 17 0x35c29d899ea829894640967d58abb7d7c5f2be311af4f226b7544d121e8f))))
(br 52
(br 88
(k 2 3 0x1614d4a7)
(br 164
(k 0 0 0x0)
(br 167
(k 2 2 0x44c73)
(br 158
(k 5 11 0xabcf92a87b6ed5d7ce561c224a7459823cadb5726353)
(k 5 11 0x55c60aea2b6be584c1e4874df682a9a24da935354c56d)))))
(br 85
(k 3 6 0x18e3796e479de89)
(br 53
(k 5 23 0x13651a92b0922688e62891a408ce47896892a3913bd5f134632a4b129c9f)
(k 5 14 0x6ba15573048118a54a6c44adc4dae4429348f11e4fac4c491263a8c43cc6a70636394e73))))))
(br 191
(br 147
(k 2 2 0x1572e749)
(br 101
(k 4 11 0x15163c63524e561c9128c7354ca7)
(br 73
(k 5 11 0x7b53cdba7c559ae66adca32eea72538730e7344c94a936722757)
(br 81
(k 3 3 0xc729cb090a51)
(br 85
(k 4 7 0x55ca7dcd334c5514d4b1)
(br 83
(k 3 4 0x1730a987d4d57)
(k 5 9 0x61c5696e894c46286f56a9e53d6f1314a8f19a4891e3da5260ac4afaae95a926b11363aa673)))))))
(br 176
(br 114
(br 137
(k 2 3 0xcb28cb1)
(br 162
(k 4 7 0x3074955d7709f3d2dd51)
(br 59
(k 1 1 0x53)
(br 99
(k 2 3 0x8929533)
(k 5 16 0x539565cccf4914d3349d5709153cf455adccd0ce9ea9494cac52a8c5190ab916e95996538ce81)))))
(br 98
(k 3 6 0x9f146b9aa68b514cb)
(br 154
(k 5 14 0xb9cf455dd4b92048d2a34f2ebd52a2670919e9b4a7c4ca8b34349e545)
(br 88
(k 1 1 0xf7)
(br 168
(br 104
(k 0 0 0x0)
(br 148
(k 0 0 0x0)
(br 102
(k 0 0 0x0)
(br 218
(k 1 1 0x8f)
(br 60
(k 1 1 0x8f)
(br 42
(k 1 1 0x157)
(k 5 17 0x515531563dd525c8faa595ab6aae24c6a2b6a6b793ec7a9e8f053479345d56d6554f2451ec1)))))))
(br 96
(k 4 11 0x13318ea94ad312b4395cd531273d27a54dd4a7)
(br 148
(k 4 12 0x1eec0e15331ad3d52ca754db51e5bd)
(br 202
(k 5 16 0x890ab2a68a68a92a58f2a998e66cf5ab53d3161455)
(br 158
(k 5 16 0x5cc5483913e7baa4cb7515b0f6bd911e5ab5254b5a4cd31cd1)
(k 5 15 0x31d0a5490256eaf0b131eea35cc394cd5331a42dd479))))))))))
(br 148
(k 0 0 0x0)
(br 164
(k 2 2 0x2ad45)
(br 152
(k 4 9 0x2da54557752e4c729d3552d53)
(br 167
(k 4 11 0x127539e865d4dee5b8b7b796fa8dd55731535)
(br 154
(k 4 12 0x1575b4816c4c5674b9515515a5731a7aba9789)
(br 137
(br 183
(k 3 6 0x189685512c5692eb6d)
(br 182
(k 3 7 0xb9902a5d4d673a4c5)
(br 187
(k 4 9 0x9b2c4c53a59157d8b28d67)
(br 92
(k 3 5 0x639375723ca3)
(k 5 17 0x30f67d0b36c9b13455a4d58c7baad2cd8cec9d04abe2c8f5449f13dc2ad35f2bf7328b912a6e9)))))
(br 165
(k 3 5 0xab994c727d53)
(br 168
(k 4 12 0x9b56ae645a3d8928c91394733352b)
(br 158
(br 99
(k 4 8 0x1823cd5d8722d45624a3)
(br 180
(k 2 2 0x1de93)
(k 5 16 0x2ae24ee6c896f8959da11e4d1605413478b28b832af332af6d1737b973879d2afa822b72353)))
(k 4 9 0x5d4a9dbd276ad83615895b55f)))))))))))))
(br 101
(br 85
(br 107
(k 5 15 0x4cdee1eea252a144d4a5612b4a72c4612042aa7c73)
(br 131
(k 2 2 0x1233534f)
(br 79
(k 4 10 0x17305894d3d1a567939073354d43)
(k 5 14 0x15f27c9ca786120e4e6718d830e74354ca995c48a4ed3a9c999bc5f48da3))))
(br 171
(k 2 2 0x2048f)
(br 82
(k 2 3 0x673dce5)
(br 57
(k 5 12 0x62d7c8923460a4c8310aad2c46d23c246e6a9a869991e58a54d1)
(br 31
(k 5 10 0x29ca2d7c5492940a4c4a94ead0c140aec0c513a2a525d94560891728d29f10257)
(br 162
(k 4 6 0xbb2cf29244f748c4194727)
(k 5 14 0x53c11ea9aa6f6d5a6618d76348634a8f758d7c3e9ca42a7b29126ad2bea3)))))))
(br 164
(br 85
(br 170
(k 5 16 0x1728557d6717c9162c9b2bf2712ba8934a510b29255694c4b1)
(br 52
(br 88
(k 2 2 0x394c1)
(br 213
(k 4 8 0x12724f5757d7b5a56f58531)
(br 161
(k 1 1 0xc1)
(k 5 16 0x14f4ad5f5656927a17e47832efb12cf7f5bc30d4d9d584a9b0454f4283a460e8aab0a24afa4d31))))
(br 74
(k 4 8 0x1121f576851238d26cd1294b1)
(br 123
(k 4 10 0x157c2a14e55dc9ec9d6f59c22e4f4f29ee9)
(br 116
(k 4 8 0x1f48562d4f2dc9f2052b)
(br 82
(k 4 9 0xb9b952929c676f54566531)
(br 38
(k 4 9 0x39656a78ce93a466bafa85)
(br 24
(k 5 17 0xe524d4531c6722ca31045f1546d112d74c442a045450a914f4b1)
(br 31
(k 4 9 0x2e49317649946c1a9ee52a272c8c5ca2cb1)
(br 88
(k 0 0 0x0)
(br 96
(k 5 8 0x1ac489744987dabd14a1e145f0fa24d36734c441)
(br 68
(k 4 8 0xa189e854ac93ca5410cb3d0e542a7b85)
(k 5 14 0x95aa2e54c53d1ca4994e4f9766898e9899c811cb291cb956148b)))))))))))))
(br 92
(k 4 10 0x1363f8f751a15514c442ba47935c2d)
(br 52
(k 5 15 0x3991e72aeebe7bcf4d728aa96ad6f286c7204b0ac4b7)
(br 82
(k 5 15 0x2c2630c6e907d749ae51aaa3398e62944a28c44d2e65b0fe852a531)
(br 148
(k 5 14 0xcaa708540a6cb73dd8b53c4fcac4de0c4dbbd2728c54c9b409dcd7)
(br 175
(br 88
(k 2 3 0xd74c477)
(br 31
(k 5 10 0x1029550d55314639fc2ec72916399de4eb5aaaa1d14d7)
(br 84
(k 5 15 0x22d1e9390345554616aca88c6c712a7d1262d13585314f7)
(br 22
(k 0 0 0x0)
(br 107
(k 1 1 0x131)
(br 81
(k 3 6 0xbb1ee729169e8fe51)
(k 5 11 0x31b05434ad271fcc72a227e56a1a822458a9e8630a2a2a153624e9b29d8277a62bb)))))))
(k 5 13 0x514c531c729067ba822b8a948aa647a14b1122c1246d72cf43)))))))
(br 148
(k 0 0 0x0)
(br 92
(k 4 10 0x1411517291627a823dc4a5849aab3154b)
(br 171
(br 98
(k 3 3 0x2aa8107f45)
(br 154
(k 2 2 0x53d23)
(br 88
(k 4 13 0x8f2aaa7af645a7aa5a82335823992a52a4cb7)
(br 85
(br 123
(k 5 13 0x514d75a4a760c8f2dd5957d7750442946488fe7291ebbccd4f)
(br 153
(k 5 13 0x1761cea285225531a4a7604d124ea796eb394e349a2e523c47a54a5)
(br 167
(k 3 4 0x4f52762d2b)
(br 161
(k 5 10 0x850bad71545dac268aab5111269126c118e6bcac2fb94729a29b)
(k 4 9 0x63c8cef26d8b159449372b27b53126e528383)))))
(br 158
(k 4 8 0x143116932a442b047907ee53dc29d5b53)
(k 5 21 0x49d0c5f5455dd0723eaa556e6d788195afe49a2668adec5d44a19a444d4ca1d2ca8d056d))))))
(br 165
(k 0 0 0x0)
(br 135
(k 2 2 0xa7332d7)
(br 131
(k 2 3 0xafd0535)
(br 183
(k 4 10 0xab655614cc7744cc561d451ef23)
(br 153
(k 4 11 0xbad45433bc55a3d35505132a38b2dd4f)
(br 154
(k 2 2 0x2a74f)
(br 160
(k 1 1 0x153)
(br 175
(k 5 17 0xf72b732c4ad674cf5812ec7f1dca8b3e2a33d50f27232a6cd26cb5d3c9edecbbb2767)
(k 3 6 0xb7c3d3d615f4f7)))))))))))))))),
(br 107
(k 0 0 0x0)
(br 116
(br 144
(br 92
(br 154
(br 52
(k 1 1 0xbb)
(k 5 14 0x136752f439922ab13ec51295bcecc2a9ca3051af4832958a48976559429489b4317b072a71f))
(br 143
(k 3 4 0xbba2a0d13)
(br 52
(k 1 1 0xe5)
(br 80
(k 5 14 0x5445586f5d91e5453e2056e3fac24dd14a51347529d07)
(br 62
(k 3 5 0x17d7a53aaca5)
(br 38
(k 3 4 0xb9a1446d049f)
(br 66
(k 5 17 0x15fa2a9e5d8fe45896559caf749c3b1ee5d9468f234a526d07)
(br 194
(k 1 1 0x151)
(br 94
(k 5 18 0x15506b518ab4947b1ac790dede1e53eb71465f1568f0943a8eca50ea8d49d071165155aa7)
(k 3 5 0x1452947923d29))))))))))
(br 102
(br 91
(k 5 12 0x12a44a4caa9d4691f4a76049b226a2cec459dc8d)
(br 64
(k 3 4 0x1450ceab54d35)
(br 85
(k 5 13 0x39142b0a9c4d1ac750e60da7e268fa545422ea4623a9e42b9507)
(k 4 8 0x1a44ed4e9327ec15bc8547ca1))))
(br 137
(br 162
(br 91
(k 2 2 0x4a49b)
(br 148
(k 3 6 0x13b14656bdcbb2951f)
(br 168
(k 5 19 0x1123291e988c22a8be65a86bd0e73b2458755d1f17aa31829b1bc4ece6ad)
(k 5 16 0xe6bd55d852551f2856107e2154265a2493a6c631133b31aa517a8f112ad13ec1))))
(br 96
(k 0 0 0x0)
(br 72
(k 3 6 0x8147ca1143834ed25)
(br 148
(k 4 9 0x14abd29e3bb0b6d2b49b2a33b47d81)
(br 91
(k 1 1 0x153)
(k 5 17 0x4c6a3352245517ccb214262bd1d4ee44aed2555c4f9a427ce656a9447a6c2ed1e9a99c3ec9cc5))))))
(br 82
(br 152
(k 4 7 0x49c9d996f729c551564d12279)
(br 72
(k 5 14 0x9daac4ecd21fd422acea2da2ccb1563a94e9541ca29dc39a7cb99ee1275f77aec5dc9c8f)
(br 71
(k 5 15 0xad27cab41c568ad28bdca09d43a924a125455bbccb29c7f4d421)
(br 50
(k 2 2 0xa32c327)
(br 98
(k 2 2 0x4a527)
(br 85
(k 5 12 0x2848532d1f1ca77cec5f26c5d89a3a99c428aabd13da289a53924a2a5507)
(k 5 9 0x22e4e8fa772911249ca394a4a5d873a2af49528a4ee52e5)))))))
(br 160
(k 3 6 0x1295bcab5553514745)
(br 85
(k 5 16 0x149126a71366053f1f54e4494626ced07284cb2f51f3035715cb7)
(br 94
(k 0 0 0x0)
(br 157
(br 71
(k 2 2 0x1d49b)
(k 5 21 0x182a705b96c9562b16afaa2baa66519296095739a4e244ee1ccd228d5a428c150a7e9b14ecb))
(k 5 14 0x13d28a26d3393a6a8fae2bb2627328aa126b2924e4fa8c07e4eb7252c5262ad)))))))))
(br 74
(k 0 0 0x0)
(br 154
(k 5 14 0x99a8a2c2bd8991a588bb509255167649d229f94ae52a6cd50531)
(br 148
(br 114
(br 101
(k 2 3 0xf72955d)
(br 92
(k 5 23 0x2641e5eea31847518b4916e572c47d2944d2ac8f20c99a15251fc9d2ec9b17aa72932724f1f)
(br 143
(k 2 2 0x176a5)
(br 64
(k 4 8 0x24c5896e3074b3b2f53f57527)
(br 53
(k 4 9 0x177126a71fc4d2ac852f52f13ef7)
(br 94
(k 3 7 0x52a4e71304a72dcab)
(k 5 12 0x1955ba7aacb0e53a7f3b22745276f7277270a79db323f8f242acaa2956a5)))))))
(br 92
(k 5 16 0x14328cbd4c5ee9791e8fae24d94e5bd149f1e525)
(br 147
(k 3 7 0x16360d554cd5148d13)
(br 94
(k 4 11 0x27d334295687aee9fa625396f45)
(br 137
(k 3 6 0x9dd1525594b2d451f)
(k 5 13 0x27450ecebbcfca328b2b2dc42b049fd445b98253ccd0728a50d423ca6665bdc6d))))))
(br 85
(k 5 16 0xcd284631cd6519c99cec44a4c8b29ccb47ca2af4ef4c4a5)
(br 114
(br 94
(k 2 3 0xb727ca1)
(br 160
(k 3 5 0xbb452769d1cc75)
(k 5 12 0x1272c45ccec99c4ca73437d644c154c3998a5c96f4516ecd2aa66945898a15ca3e65a1e2469371)))
(k 5 16 0xa79d942ab8bb4ea6c4cc511e5dea51d55109d5bb3498a2d130faa2c9c8f13eb91829594abd)))))))
(br 76
(k 0 0 0x0)
(br 144
(br 146
(br 137
(br 88
(k 3 4 0x24f6154cb9)
(k 5 11 0x12750c93d645e8c7abccca2cf463d4c62cd4a9c7c4f9733b24e5db06671469393ecb))
(br 71
(k 5 17 0x32c9b196815c4bd107455247328d0f4f49350cab9ad1f624ef)
(br 102
(k 5 12 0xc114e638a155d64692e48526727266634ec9dc7cb7)
(br 203
(k 5 13 0x28ab91a5a71729f2c55f1365cd72a15c45ea4e9eddd1f24ccb)
(br 214
(k 5 16 0x1412a3332254b2ecb74f499a6d6f2c4a350d5310aa124d1f)
(br 85
(k 4 9 0x49c42d549dd64b11a4b9aec42a8441b2c93)
(br 170
(k 4 6 0x1614acb72c49b0b95ea6727)
(br 162
(k 3 7 0x5c98c7732cb724ca1)
(br 169
(k 3 5 0x55e76b957ca1)
(br 38
(k 4 7 0xa7638835da6c692f541)
(br 60
(k 5 14 0xb95c4bd24c734acabd6d5f2ec5cd2493e24accd4acd0d3d)
(k 5 9 0x173292b91025cccc2ed3b9398c285734332c4ed1f31f645ca8c93))))))))))))
(br 154
(br 158
(k 4 10 0x4798e528ff430f747a4ca1aad2953d27)
(br 88
(k 5 17 0xa11465868666a66d3cec511a43dd759da4c99c4c49a3d8924f070a79dd4c83aac49d551f)
(br 102
(k 3 5 0xb88d44924d1f)
(br 82
(k 3 7 0x1294ed45084615cd75)
(br 196
(k 3 4 0x912264198a49)
(br 16
(k 5 14 0x1456554f2dd594a56d2e421f619d93b518b9aaa82c895b94a3e65926d8a26c5)
(br 148
(k 2 2 0x1130fab9)
(br 85
(k 3 3 0x1069117ab9)
(br 184
(k 4 9 0xb9b1545b08799daaa8fae513)
(br 49
(k 3 5 0x4ec6294ebd24d1f)
(k 5 13 0x9118a2457ab929e061a7a8abd5c9363875b4fcf753e7620ca226d3b3b81aa6751899134999761)))))))))))
(br 158
(br 147
(k 4 8 0x22691a453b294cd41d33)
(br 96
(k 5 13 0xcd0ab668a466dc4c753c8f09f26cc714c4c31eb463af5411d529)
(br 53
(k 4 11 0x44c5b95658a0e9fa269b2276b48c5ea3d29)
(br 119
(k 5 9 0x5d48986152d1529226a2d84586764947c852c2cd)
(br 148
(k 0 0 0x0)
(br 137
(k 4 7 0xaf9cc39af4cd29448a3cb1)
(br 71
(k 0 0 0x0)
(br 66
(k 3 5 0x2dc24d415594acd)
(k 5 8 0x124952253b2fa9330aa18c4d3eea0d5263fa94b9dc4b894a18fc3344a51e67650c589a4ba9b)))))))))
(br 162
(br 148
(k 4 12 0x5c97a5d084930d51f1247749ca51736b)
(br 98
(k 4 10 0x912f51f136a128c932dc24ae44dd0435)
(br 68
(br 92
(k 4 14 0x558e49b1547f1cc8b2ec8f28d1f2942ad641d)
(br 102
(k 2 2 0x5d0e6c1)
(br 94
(k 4 11 0x14a9f14a3690649a441faac411ac8129ca1)
(k 5 11 0x1830635ad829b28ca4a9452aec51945131811094aca906a8d8489ac371))))
(br 82
(k 3 6 0x16132cbd57c65aac41)
(br 92
(k 4 7 0x2a2545415e975611a51f)
(br 176
(k 4 13 0x2f6765464edaaee544cab8e25c52352f33559)
(br 46
(k 4 12 0x1a4b72ac55b2d1f28d13322bd3344156459)
(br 102
(k 2 2 0xe4ab)
(br 208
(k 2 2 0x44d49)
(br 16
(k 2 2 0x175226c1)
(br 48
(k 2 2 0x284bd)
(k 5 16 0x5e8bd899465b92a49195492344f8fe53af6458ae6596e5d91e55893a84ab3e8cac116481))))))))))))
(br 186
(k 4 7 0x2d6afc9d5944d7117a6b)
(br 176
(k 5 8 0x2bea9ccc948bd215034f4fc49d97592ae6b2aeef)
(br 184
(k 5 17 0xcebd31d732347d2dccd29e9f32c952c4a741c7726d59)
(k 5 13 0x15917ab91132257a50d562e6b24a94f3e9222f45ce82ab764c513e4dca64e359de8528255ebecd))))))))
(br 102
(k 5 15 0x14514553aa4711cc812e4c128ab76b4b11a44d2aca1)
(br 135
(k 3 6 0x1592e699c9d1f32c93)
(br 88
(k 5 20 0x349723f91e2b2ab22cc5584b79391a5194e94aae49d24770e741545132851f)
(br 147
(k 5 17 0xac8d2ccac24e906ae8e2a2cf4c1544a11f45249e2ecbc10a79a4ae513)
(br 171
(k 5 15 0x5c9415e91b45293592a4931f49d1e53d4d4751453b)
(br 143
(k 3 4 0x29d4950585)
(br 168
(k 2 2 0x28549)
(br 101
(k 1 1 0x167)
(br 80
(k 1 1 0x149)
(k 5 14 0x524b8972d98c2a28919e8e297ced91077b8c4c7792fb9d0440d742a6765396e5ea8e97a82c1)))))))))))))),
(br 128
(br 84
(br 154
(k 4 7 0xf75142bc7db0c852707aa2d8ca5)
(br 182
(k 4 8 0x2428549ca9dd426eca35a76beac35129f55)
(br 73
(k 4 8 0x21c32bdd8329f0326f432a31f4bcc1)
(br 88
(k 2 2 0x12723e95)
(br 123
(k 5 16 0x95a557549d375554f4f553264a31327f2944faecd70fe8f)
(br 81
(k 3 5 0x15158d0335ccb)
(br 169
(k 3 4 0x10f734c51b)
(k 5 13 0x13720d1b5cd2740c35a072f10a35a1c41aeca7d8c4db3481a5663a82b1a9e93a5481ac71f))))))))
(br 77
(k 5 10 0x1fcb14d4ad1949549c4f94963a144d66e9310aaf)
(br 63
(br 154
(k 5 18 0x2eab19a263ace3ea1c935145f20c8f114993ad95544a5)
(k 5 12 0x2132131ccd614a198349212d124f1f24c32c34519ee5393258c0c9398ea5))
(br 49
(k 5 11 0x2244f88195a154947c34b4490a4ccb2930d1ee63c0c36a4335)
(br 99
(k 2 2 0x2151b)
(br 96
(k 2 2 0x13f27)
(br 154
(k 3 4 0x6d13e7148503)
(br 169
(k 2 3 0xcb47d03)
(br 164
(k 0 0 0x0)
(br 134
(k 1 1 0x127)
(br 129
(k 4 7 0x50cf71850969c6d2a33b)
(br 73
(k 0 0 0x0)
(br 21
(k 0 0 0x0)
(br 149
(k 5 13 0x11b15e2151f43a13274dc3712a34a3ef729493984a71eecd12b21)
(k 4 11 0x4fc844368d655cd63614cd47c73)))))))))))))))
(br 123
(br 129
(br 119
(br 83
(k 3 5 0x25e7f59cad2ab77)
(br 86
(k 2 2 0x2942f)
(br 167
(k 4 7 0x64c529f425a2417ddc9318c95)
(br 74
(k 4 8 0xa943cad672947d24d73)
(br 84
(k 2 2 0x15525749)
(br 32
(k 3 3 0x10931a9121393)
(br 35
(k 3 5 0xe54d443194af)
(k 5 19 0x1a43586b4fcad795cd6d4d53905748cbd7f1fc35d5d671c44bcfb5554d0d12284c7cb7acf1b))))))))
(br 168
(br 84
(k 4 9 0x4bca492a2ccac3ec251b4ec32ce4c1)
(br 143
(k 3 6 0x1354e4a7654319fd4d)
(br 167
(k 4 9 0x952827115a810fe2f41c38ddd7346c63)
(k 5 17 0x666ae9a9fc1de2d971c4634e49cced41242a0ddc4fdfc90d9d6f10f1b25f53))))
(br 68
(k 0 0 0x0)
(br 132
(k 2 2 0x30461)
(br 56
(k 2 3 0x1155b52f)
(k 5 15 0x2c53b6255556495a44813344c91f55c419ccd466e44c10a74ae6a1952b41163210aabcab4b9))))))
(br 81
(br 84
(k 3 6 0x27ca51ec7f59c87)
(br 114
(k 1 1 0x13b)
(br 154
(k 4 13 0x115524e94e4af485611fcb12946127cad)
(k 5 15 0x5053d2247f5445ea7d393367117b0d4eca8a7aaba9e8fa77676156f24d49))))
(br 193
(k 5 22 0x10906091ca919c7f29c69334911eccbb1af683ae62bace6ba9e634bc9f)
(br 73
(br 49
(k 3 5 0x39ced1b35d37)
(k 5 14 0x2f454935869538d8cf932a767077071fd391bf9bf2cb6acf732a28ac7c3fa734d3273b))
(br 143
(k 4 9 0x4d47f54ca9bbca969c5741d73)
(br 87
(k 1 1 0x71)
(br 101
(k 4 8 0x4ed23352c7272a59321d2f)
(br 171
(k 2 2 0x4d50d)
(br 84
(k 3 3 0x2f4bbd253b)
(br 169
(k 4 9 0x48cd5095ed2110a7f4e53729eef)
(k 5 20 0x27e4ebd52449c7f5057f1ad455b4a75256f958a8af53b9aa9ec290977b1a4ae1abdd8d2f)))))))))))
(br 134
(k 0 0 0x0)
(br 138
(br 147
(br 132
(k 2 2 0x2873d)
(br 177
(k 2 2 0x5057b)
(br 201
(k 3 4 0xb11967f4ad3b)
(br 172
(k 2 2 0x60d45)
(br 180
(k 1 1 0x12b)
(br 189
(k 2 2 0x2874f)
(br 154
(k 2 2 0x144eb)
(br 117
(k 3 5 0x2cabd47d57286c7)
(br 99
(k 2 2 0x54521)
(br 188
(k 2 2 0x2a343)
(br 171
(k 1 1 0x121)
(br 178
(k 1 1 0xa3)
(br 167
(k 3 3 0x15c2faed1f)
(k 5 13 0x544a233dcc2f7129d8d1cc962538fe659ca9bd0d1f05dd44a346ccd19d6dce94e3fa3e83))))))))))))))
(br 154
(br 141
(k 2 3 0xa9ba551)
(br 87
(k 4 9 0x8314668ac4e548448c0ce933499)
(br 114
(k 4 8 0xa71fc6d2c4bb31c9ba04bd)
(br 51
(k 4 8 0x53efb3d4841f2929cac7a51268710743926bb)
(br 161
(k 3 6 0x26e66acea4a7655)
(br 42
(k 5 10 0x15115b1f28399524abd14a8a929c93e4da82a7a7763102525625692737)
(k 5 12 0xbb24d774ec49c1ca735c870626128c55d0f630df37)))))))
(br 161
(br 67
(k 4 7 0x1fc65733674ed4558d87)
(br 155
(k 4 13 0xbd72d3b60cad2eb67304d72bccd2c6714249b)
(br 162
(k 0 0 0x0)
(br 177
(k 0 0 0x0)
(k 5 18 0x9e97b071c4a498e2f9d284a7aac97a37b7f2b28c57b34a4b5d314e46ba933b2a2a0a769caa767)))))
(br 56
(k 5 21 0x29e40ca790f2babb075119cabd15673a541665391b4632cf1b27d3b27b0735d37)
(br 94
(k 0 0 0x0)
(br 157
(k 1 1 0x163)
(br 211
(k 2 2 0x2577b)
(br 168
(k 5 13 0x26cd115b3d6648fce49541d6360c9f395210873fae681b06b18ab9fe9e21e3e1fcc66b95f2b)
(k 4 7 0x29e27b6d9bd24bdd957310f57)))))))))
(br 143
(br 132
(k 5 10 0x7f24ea3141be9a2df895a89833d0ab97f7e93a6e428ff5925663b353b)
(br 147
(k 0 0 0x0)
(br 96
(k 1 1 0x103)
(br 171
(k 4 10 0x2a6beb2a9ea9ab290aaad44af)
(k 5 12 0x58cb2a6b514398e3bd4e61cdb030fe8395e529264792a7594ecd4ed37)))))
(br 83
(k 5 18 0xef2629ca6a40e5eb1aae3be764da56a28ef49d4527334245358d99a69292c72ec9e982bd)
(br 157
(k 4 12 0x83a5e9eaae40f169c982519ae93adf51)
(br 147
(k 5 20 0xbecf47325537534a8c2481c09de346cabb0bda8d8d930a384dcd390675da129cc6c7f55ccb)
(br 161
(k 5 17 0x30eb399a519af2b0bb83cf4ef5e5315145dcbd6531d634e537)
(br 77
(k 4 11 0x57ae698a9e9caae97a6f5358c87)
(br 73
(k 5 11 0xef59c1318d6f1352ee366695ca9a6f0740c6755cd7)
(br 155
(k 1 1 0x109)
(br 171
(k 5 16 0x14f81b2a989d677a82a69ae6397a42a8a9ed4509)
(br 151
(k 5 17 0x3e8e254946b13450e4495a42a7b512f4830ab095bcd7)
(k 5 14 0x12154656a6afe4490b071cb035dca358c81ac695d3ccb))))))))))))))),
(br 135
(br 142
(br 152
(k 1 1 0xc1)
(br 102
(k 1 1 0x13d)
(br 153
(k 2 3 0xb0d453d)
(k 5 20 0x35ca755d4b1e6a6b7dccb728c6b8e6b958c5519c9dda428e42c751d2527a2551ec127b1f))))
(br 146
(k 5 14 0x17335cbd2f6c728c734ad5754d3d1aecd13ab954521)
(br 154
(br 102
(k 5 18 0x99aa68f932528fe9d14aa318c591b4734bc77285212c4b9)
(br 152
(k 3 4 0xb1b653d16e93)
(br 151
(k 0 0 0x0)
(br 143
(k 1 1 0xd9)
(br 164
(k 2 2 0x29f2b)
(br 153
(k 1 1 0x12b)
(br 163
(k 0 0 0x0)
(br 165
(k 1 1 0xd9)
(k 5 15 0x5d4b75ad673152916eb955ca7a8d63264a8a9f2b2ba63b324a8ae4cac6949aea52a369136d9)))))))))
(br 92
(k 0 0 0x0)
(br 98
(k 1 1 0x129)
(br 102
(k 3 4 0x98b1c33cf493)
(br 178
(k 5 16 0xa7cac6d4bd8d605695255b5848f34547364d71aec7)
(br 152
(k 5 12 0xa35ba749152c8f344bd0914f6eab0b02b4b1cd730547)
(br 66
(k 3 4 0x13d27ca32529b)
(br 96
(k 2 2 0x25493)
(br 108
(k 3 3 0x53c8fa8f3b)
(k 5 24 0x13d0c719d4b56d4f5256114eb132ca36ad5118e9b2de4236ac73b16e9d47d474cd2f2bac297729))))))))))))
(br 144
(br 142
(br 85
(br 154
(k 2 2 0x55d4f)
(br 82
(k 4 8 0x2d2d0ac2aaa2c9ee34b3d2533)
(br 170
(k 4 8 0xef4f49b54c9edcd6961c67)
(br 50
(k 4 12 0x23c4f512b4b1a838d62e682a8a14b134549)
(k 5 10 0x31d3b19aa8b5cc0adc9e99c95c1c5cd2422d1224e7ac38aab3936669a295)))))
(br 96
(k 4 7 0x9f2be4787b639365da54b7)
(br 99
(k 5 10 0x26cc2a7a29e929512b074d55531aa52a299a269d8d667226ef)
(br 51
(k 2 2 0x14ebd)
(br 119
(k 3 5 0x2de76b948d83)
(br 196
(k 2 2 0xd6bd)
(br 218
(k 4 8 0x2f555224c51f448a945c9e455)
(br 42
(k 3 3 0x27c5ea9cc5)
(br 185
(k 5 14 0xbd1e4bb98d33151afa669e8c54b12b3b4d43c9174f0735eaeccb29eb72ae430f307)
(k 3 7 0x4d5164a9ad5553d53))))))))))
(br 137
(br 146
(k 5 12 0x14abb32c3ea6cb756cb128cbadbcb8a7733173350d74cebe9f)
(br 171
(k 3 6 0x24ca154d6f504b9)
(br 183
(k 2 2 0x31c91)
(br 107
(k 4 9 0x9e9169f2dd412e5354eccb)
(br 175
(k 4 9 0x5ecf4674cc9f504c5304b9)
(br 179
(k 4 8 0x2e53f56d3b26b4b26b534ccc1)
(br 92
(k 3 5 0x2eab728c9b30b3f)
(k 5 14 0x14b54d735ac47933639615188f33ab64f6528fddccb17a9f314c111eb11354da7a2b99ab7))))))))
(br 107
(br 146
(k 5 15 0x161267571534ce775d56d494d5073bc55cbd415447320d55)
(br 154
(k 4 6 0x54d3d504a992999d3cbacbd55)
(br 98
(k 2 2 0x2a76d)
(br 151
(k 5 13 0x5541ceaa49b32998f2914ec48a94cd30442ddd85)
(br 170
(k 3 4 0x5dd5153d41)
(br 92
(k 0 0 0x0)
(br 148
(k 3 4 0x1e53b4ccd9)
(br 149
(k 4 6 0x1532db751e4a7c8d513873b)
(br 153
(k 5 15 0x1a5505223c9b23faa64fdd4a12baa7d44b12a2552dc63aa6c1)
(k 5 10 0x8f5b5675dd5341c7353c9daa23c982bb92354d1f3d1239eb0245adeb3a0ec7))))))))))
(br 157
(br 146
(br 91
(k 1 1 0x187)
(br 96
(k 1 1 0x79)
(br 59
(k 2 3 0x852f4c7)
(k 5 23 0xd59e45cdd5c3142b091e348a64fab63e96262972c1aee659265195d53ae6a4a94c3c7d2f156ef))))
(br 154
(k 5 14 0xa72a6772f4b71b5b55f453922b947c5cb1445ca4d9266cd2eac7)
(br 92
(k 0 0 0x0)
(br 98
(k 1 1 0x129)
(br 169
(k 3 6 0x19653dd4c14fcb7)
(br 102
(k 3 6 0xa714ec72dd333053f)
(br 153
(k 3 6 0x13d4a551156954fcc7)
(k 5 19 0xb70c723eba2bb3d14b495fd61675694bd5b61d4f2deeaa5aa3730a528a8c295472914b83))))))))
(br 146
(k 0 0 0x0)
(br 71
(k 0 0 0x0)
(br 77
(k 2 3 0x55b34c7)
(br 192
(k 5 14 0x1354a54b24ca348c45d7453cf5335d53f6cd8b17777)
(br 99
(k 1 1 0x67)
(br 59
(k 0 0 0x0)
(br 187
(k 2 2 0x29ca3)
(br 85
(br 51
(k 2 2 0x29f3d)
(k 5 22 0xb9aa6b3a5244ade9f88e7799b4f24c852553d5746f066a2eaeba9deaaa94c119ab719b9f116a7))
(k 5 16 0x1fc894f8835dd3d6f254cb62ca728c5124d3d57467)))))))))))))
(br 104
(k 3 5 0x28d4a4fcecc7)
(br 159
(br 92
(k 4 12 0x226a9d454f41d3351d635bd8d4c585)
(br 102
(k 5 17 0x2bb23b19c798b1c7d56d075454f44d2f262c289e2baa2254c753a7aa7cac97a4c772c4c1)
(br 178
(k 5 13 0x32ea754d6161d3d5dc33932a4ad2a98e6c73051311f5553d51)
(br 137
(k 5 13 0x1b27709b5294234b1d3d274cb27d6713eb1314c1)
(br 145
(k 0 0 0x0)
(br 167
(k 2 2 0x54d3b)
(br 158
(k 3 6 0x26663b0eb0a8e67)
(br 174
(br 194
(k 2 2 0x5d4c1)
(br 187
(k 2 3 0x305df31)
(k 5 12 0x2958f316b4586774b59c98ba499cbc2629d95ac2bc97b495444bf4b29262b0b2e97a6735)))
(k 5 15 0x262504c9cc546a98ce4c5264c4d251d06d914b292aa7d52473093aad4533)))))))))
(br 99
(br 137
(k 1 1 0xb7)
(br 158
(k 3 5 0x244c104acd47531)
(br 152
(k 3 5 0x574aeb35256b549)
(br 164
(k 1 1 0x125)
(br 51
(k 1 1 0x14b)
(br 165
(k 1 1 0x16f)
(k 5 13 0x5cc94baac6b9ace91aee9d82153a5117279294b1dbd1d9296fa0b356d0b9838ec6681ba5556d7)))))))
(br 92
(k 4 13 0x12f2f52b44d5335c5ec756d29f651d485614cd)
(br 102
(k 5 15 0x13aaba8f2b4f5851e4774746ea9e5c5586caace66329513)
(br 137
(k 2 2 0x4a49d)
(br 148
(k 2 2 0x35cbd)
(br 71
(k 5 13 0x2de6ca9651a6a4c63abd275071ae771a44aa949b)
(k 5 15 0x494954ac2544fcd5ae3657a49541cb94a218da5d94660aac9d27a74a96bb9af310c1255571d)))))))))))
  ⟩

set_option maxHeartbeats 0 in
private theorem cert2 :
  ClosedState 0 238 (0x1002000c010080000000000000000000000, 0x434d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x2000c010002000000000000000000000, 0x20800800120124d20b0480080000000000000000000000) ∧
  ClosedState 0 238 (0x8000000000002000c010002000000000000000000000, 0x800120124d20b0480080000000000000000000000) ∧
  ClosedState 0 238 (0x1102000c010080000000000000000000000, 0x24d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x4202000c050000000000000000000000000, 0x55d20b0c80000000000000000000000000) :=
  ⟨
(br 144
(br 98
(br 48
(k 3 6 0x1ae51a2cb1284ef)
(br 77
(k 2 2 0x13ed7)
(br 93
(k 4 11 0x2251b4bc8528c9529ca10c43d0af1d)
(br 92
(k 5 22 0xa7a85255346f1947547d515b46b54c63082318d76f28c50cec1dc4c43ac44599caaa9c4f9f51d)
(br 142
(k 2 2 0x26eaf)
(br 157
(k 5 15 0xfa51a5eda9436d252415058954d73155514954d)
(br 67
(k 4 5 0x44ca72841dea7a4cdaaf)
(br 134
(k 4 14 0x468de3b8f6418ea50946286daaf1fc6325451)
(br 146
(k 0 0 0x0)
(br 166
(k 3 6 0x63292849527d13)
(br 170
(k 5 16 0x852c257d2947d2b4bd8154d3d5048d4295c2b8b43e905732266b94f1b)
(k 5 13 0x2ae585de19c419e9b457c8d895052f54d7329f1b54455))))))))))))
(br 143
(br 146
(k 1 1 0x113)
(br 92
(k 2 2 0x284a3)
(br 99
(k 1 1 0xcd)
(br 151
(k 2 2 0xfb55)
(br 85
(k 4 7 0x2f55529c633bc9523781)
(br 102
(k 3 4 0x4d43765c63)
(k 5 18 0x21caf5256f55d33089ca4e9544631d4771a495498af439435328ca9cdc94cec57924a7)))))))
(br 148
(br 157
(k 5 13 0x2344f9f44dae4bd4f4a1124c3a9cc72acc12252f)
(br 92
(br 170
(k 5 14 0x552a6214539b65f5d6552367c91cdcef3071b26f353071313e2514e35)
(k 5 12 0x2c51354c2c6a668a266d4ad4920d234bd0d2ee89))
(br 192
(k 5 20 0x1549a85757a58ad34f52d4d4e4fa4dab68d95686a4c9aaec3ce54a748c89)
(br 22
(k 4 10 0x44954bd0d43d0946526a7d284c1)
(br 154
(br 32
(k 3 7 0xae8ca369568da4d95)
(k 5 17 0x6529c22c655894e5d8fe43893879ae8d9a255a724d87f509f43c8553e94e8d))
(br 158
(k 0 0 0x0)
(br 134
(k 4 11 0x24ca735c6d3e98e518fe5565549)
(br 107
(k 5 14 0x26e4fa929ca9a249f4250d49b1fc3aac4a326f95)
(br 83
(k 0 0 0x0)
(br 202
(k 3 4 0x16f133c2a6f77)
(br 50
(k 1 1 0x7d)
(k 5 18 0x155177156438bd8da96c9a474f2a7131fc45ac52baa94fa68852c4351b53e214927d2aba51629b))))))))))))
(br 92
(k 5 14 0x1de22eaa9299a26d234fac4832f4852aca10ec6710a6d)
(br 134
(k 4 7 0x636ea89554469e499c94cd)
(br 153
(br 99
(k 2 2 0x2eaeb)
(br 146
(k 0 0 0x0)
(br 79
(k 2 3 0x1ae7a65)
(br 83
(k 3 7 0x28e6ed7334ab1dd3b)
(br 59
(k 1 1 0xcd)
(br 154
(k 3 4 0x13d3455719b4f)
(br 88
(k 2 2 0x9b2bf1b)
(br 202
(k 4 7 0x59ca313d9b95f8d9825da552b)
(k 5 13 0x6b20c6baad7a1d54251dd4eb3347f26c4d9761271b54556951d649)))))))))
(br 102
(k 2 3 0x58cdcab)
(br 85
(k 4 7 0x2bceb1d642a553b2bed74949b)
(br 157
(k 2 2 0xd2b1)
(br 83
(k 4 9 0x46c24d534aa5ed721cadcd4349d525)
(br 50
(k 2 3 0x13727cd1)
(br 141
(k 5 10 0x5da54af29e226a2958922ed427d2268312ad727a9b27ac7)
(k 5 23 0x1130554610b55328d62b6ae25091a5ed453d2b8af0fab1ba857248da5550a0ad3692a3b370f2eb)))))))))))))
(br 102
(br 135
(br 88
(k 0 0 0x0)
(br 143
(k 4 8 0x9d54d2b58e6a63a6e95)
(br 92
(k 1 1 0x1b3)
(br 59
(k 4 10 0xa34aaa6ada5e929269d4dc4d)
(br 54
(k 1 1 0xa7)
(br 154
(k 4 11 0x29d6153c934dc592672b184712644d)
(br 73
(k 0 0 0x0)
(br 146
(k 0 0 0x0)
(br 142
(k 0 0 0x0)
(br 174
(k 5 15 0x13b2b5851b54c671c48098e9b21cbaa9d2f1fd5b51c8d)
(k 5 15 0x4046761429a9d46d379594da9ab6a3a547f1c47d2642da9d2f)))))))))))
(br 99
(br 76
(k 1 1 0x83)
(br 63
(k 3 5 0x42ae4711dc8d)
(br 70
(k 1 1 0x9b)
(br 92
(k 4 9 0x314345915d491bd3547d47)
(br 143
(k 3 4 0xd69d1dd33)
(br 65
(k 1 1 0xab)
(br 153
(br 59
(k 2 2 0x254eb)
(br 48
(k 3 4 0x144eb40485)
(br 54
(k 0 0 0x0)
(br 52
(k 4 8 0x3ad7761523474234ed13)
(br 31
(k 0 0 0x0)
(br 56
(k 0 0 0x0)
(br 78
(k 5 14 0x5dc2a94d32a9227a55253da8244cae9c8c49da4635aee89896a988a92a9231a14590f26f)
(k 2 2 0x1e485))))))))
(k 4 9 0x12352d474ec4de7a9da568ea6ca349471))))))))
(br 128
(br 117
(k 3 5 0x2743fccc5358477)
(br 88
(k 0 0 0x0)
(br 70
(k 0 0 0x0)
(br 69
(k 0 0 0x0)
(br 178
(k 0 0 0x0)
(br 153
(br 74
(k 5 23 0x4eaba3fa1abdcac7956d675a4a347c3dcc42ad36a7c748eddd3d0f7a50f75135d13257494bd3b)
(k 0 0 0x0))
(k 1 1 0x10d)))))))
(br 134
(br 92
(k 0 0 0x0)
(br 146
(k 0 0 0x0)
(br 69
(k 1 1 0x63)
(br 153
(br 194
(k 1 1 0x75)
(br 38
(k 2 2 0x13277)
(br 74
(br 18
(k 4 8 0x5946b4aca728c831fcc1)
(br 96
(k 1 1 0x9d)
(br 63
(k 2 2 0x1e51d)
(br 54
(k 2 2 0x1e4a7)
(br 45
(k 3 7 0xbaa6c834ac776047d)
(br 60
(k 4 8 0x26c2753693136498eaa71bc7726483)
(k 5 17 0x1f4d23ba74958c5474dc39725a55a55d5bc4ecc5491354ea2697ce51d)))))))
(k 3 4 0x9b209269d))))
(k 1 1 0x11b)))))
(br 146
(k 0 0 0x0)
(br 59
(k 3 6 0x13913b335f56f13561)
(br 88
(k 3 5 0x51a7aa3cd54b)
(br 92
(k 0 0 0x0)
(br 117
(k 5 17 0x958473a46f4c48599a764ce96a0933a48633eaa226949189332ca469d)
(br 66
(k 5 14 0x359469d2664da7a9da828e98c710ed8548c831b475)
(br 74
(br 63
(k 0 0 0x0)
(br 155
(k 2 2 0x1e535)
(br 153
(k 5 15 0x29c18d3655a829887d2f2513d8de24e929eade9d14e2a8de6d20cc1256a3)
(k 4 8 0x799c8f64d8b641cad47))))
(k 2 2 0x2371f))))))))))))
(br 96
(br 156
(br 99
(k 2 2 0x12a9b)
(br 142
(k 0 0 0x0)
(br 134
(k 4 9 0x1754c51b4ac69695852bd29)
(br 164
(k 3 4 0x53ceb4ccd7)
(k 5 10 0x3ad3b13b4a8ab57bbc77b5c9f0ea690ca95aea4f8ea3bd3a89a6f311d695a6e8996d9495655)))))
(br 135
(k 5 13 0x94a7a4f4d72e73b52d319593d928955e98c2ba4c4fccc9db1c6ba371d)
(br 186
(br 85
(k 0 0 0x0)
(br 87
(k 1 1 0x10d)
(br 88
(k 3 5 0x77bac8b35d1d)
(br 151
(k 3 4 0x3bd134ad31)
(br 107
(k 4 11 0x404aab6a7a9559d514ad2544c75)
(br 153
(br 94
(k 1 1 0x137)
(br 157
(k 1 1 0x113)
(br 137
(k 4 9 0x1364fd352a36ace34c3541)
(k 5 12 0x2544a86363bac9884ea56564f8a724d671dd37235533c8a698e5d90a9527e3a9b0d6869a475))))
(k 3 6 0x98cf44ecac7947493)))))))
(br 141
(br 134
(k 4 7 0x15d4c5812aaa0a96a9c4c5ecbd85)
(br 119
(k 5 9 0x4c4eb10695a6eadb5c98c4c899a49eac7951622567b23)
(k 5 11 0x2547d52d314bc759064ae62a4d542f50a2ac744ad4ed7266b128e59d2357dd6c718f13)))
(br 137
(k 5 21 0x505692bd6d868dac6a5297b0a42a773322c752f5536953d3bd55)
(br 142
(k 3 3 0x4dca6c34c7)
(br 87
(k 4 8 0x4bd4b4346547d012c555)
(br 168
(k 4 11 0x16599bacd735a5eca51f48c4eac53d4dcab)
(br 171
(k 5 15 0x75a76c1b1cef47d2322cbd1d7534353721ad72ad55)
(br 157
(k 4 9 0x6b18f3329cb14bd2b22cafa6c93)
(k 5 9 0x12b2bb532969e93d4366212b4dd2e4a6b8bd979254dd63332564ae5355)))))))))))
(br 78
(br 174
(br 117
(br 145
(k 4 10 0x5bd2f51c772ec8728d2555c9f)
(br 69
(k 5 16 0x4d52b6ad5b5457321d3b24c77494a9ba495a8c9f31d57)
(br 81
(k 4 8 0x4ed7751d254bcb913b95ca581)
(br 73
(k 4 10 0x3bc9aa631b28549504e94ec3ea7650cbd4b)
(br 185
(k 3 5 0x257330a73143d1b)
(br 151
(k 2 3 0x99a7753)
(br 141
(k 4 6 0x31c58d9d350d33d3bd41)
(br 193
(k 5 17 0x4cc604872c55f5054712a23318fe55ab6aad4c94cecb929695b1d25)
(br 146
(k 3 6 0x9f4cce93bc74d4d3d)
(br 170
(k 1 1 0x163)
(br 149
(br 157
(k 0 0 0x0)
(br 163
(k 4 9 0xc73352499ba5671d5294f487)
(br 79
(k 3 4 0xbd531ac85)
(k 5 14 0x18c58a7ab7ae2748fe9490f53157a9bbc35a961194b3ba83a7053afecc54d2a63e6d67))))
(k 4 6 0x2cb531754f58ea9ccd47))))))))))))
(br 74
(k 5 14 0x8dc3c9da732b43466d65505d92eebea493bbbace9accd475452f)
(br 146
(k 3 4 0x7798a6b33)
(br 135
(k 4 8 0x28e215726c6cac70c6ef2629f24d2f)
(br 154
(k 5 13 0x29f332c53d4c48747d1b2a649a2ca31dca1172c7)
(br 157
(k 4 11 0x55c9598e7527c6553493654856054b)
(br 66
(k 2 2 0x2cac7)
(br 153
(k 4 7 0x262c7235511f41ed8e4991a3e9d549)
(k 5 15 0x13124cb91fc6351d1f1271b077abd5798b3f2315ea32629f27277d8d5152c40662c7)))))))))
(br 87
(br 157
(k 3 5 0x44c9ca569ea629f)
(k 5 15 0x1911ae5e4dca9aab4f94a929ece477bac778efa7c6caf9df630eb3147c989472b2677725723))
(br 156
(br 158
(k 2 2 0x5c513)
(br 178
(k 3 4 0x12f4c497cd52b)
(br 152
(k 3 4 0x1492270d0b14da5695)
(br 167
(br 74
(k 2 2 0x2933b)
(br 149
(k 4 7 0x2c68da664d98eb92a6ef)
(k 5 12 0x11321c27c9397a52509df355249aa6c94b1c7798ab9ade63a37552771f)))
(k 5 19 0x4ec9f21b9743d6f227334dd1b4a54d6055f51d231973be27532ab4958c66e26c70a29a8fb2b)))))
(br 157
(k 3 6 0x5552344cef4bd2b)
(br 182
(k 4 11 0xbda9aa0acaeb48cb9314a74a50f)
(br 158
(k 0 0 0x0)
(br 117
(br 92
(k 5 10 0x3153426b7129e7f63ccca3a475526ab11628b28475)
(br 62
(k 5 12 0x2553525e9f51c4d6a69993499c4d552ac77a4d2326b1b1268b)
(k 4 8 0xaac4cbbd1ca0c6d0f28495d3523)))
(k 4 10 0x11b31cb1ae49aa7d2318f53495494ad0f))))))))
(br 154
(br 99
(k 1 1 0x75)
(br 74
(k 0 0 0x0)
(k 5 14 0x3eac51f4ec6529c4f89f7794eb911a772771d13e451de58c6c49a3ed117253e530d0fe949d699)))
(br 99
(k 4 7 0xb2a246927c4c5130946d48d7695)
(br 148
(k 5 14 0x3c459de51594931dc9f3ad712ca251f54d4f581)
(br 134
(k 4 8 0x4cc35e665da547d1358d28f85)
(br 79
(k 4 15 0x4f66f2b44d1d4bd471545124cef554bb2653b)
(k 5 11 0x8eaaad10ea5453395906b9127531dc952aa58bbc778ef98a6e3ba3aa7136aa95e439d6bb)))))))))),
(br 151
(br 128
(br 154
(k 5 13 0x9b579323897d54cd755527a8aa44aa07752c4e90d436ab4a5)
(br 84
(br 107
(k 3 5 0x4f14a6521cb109f97)
(br 61
(k 4 10 0x40d8927b672772728ca4cac530d68354d37)
(br 6
(k 4 8 0xa5167a8a5640d0b652db55287371629b)
(br 170
(k 2 2 0x2bc85)
(br 82
(k 3 7 0x1491954550c6749d53)
(br 182
(k 2 3 0xa8d9575)
(br 194
(k 3 4 0x2f74f524cb)
(br 27
(k 4 9 0x12b266f7544c113c4fabccb24d3b)
(k 5 12 0x1332ca3e9a28199d3b21d531094acac4989b43a77a50a651cdc439655dade66a769ea92f7)))))))))
(br 82
(k 2 2 0x1c527)
(br 102
(k 3 5 0x15125527434b1)
(br 132
(k 4 11 0xcba553b0856d1b5272b499484d1)
(k 5 14 0x136baa15031c4612050d344429956561440f2e40885308da2f7219395538d1427cd1a2a42bb))))))
(br 129
(br 88
(br 144
(k 0 0 0x0)
(br 164
(k 0 0 0x0)
(br 143
(k 1 1 0x197)
(br 168
(k 5 18 0x395355dd6f6e5673054349454dd52b2b47124c8960c950cad1)
(k 4 13 0xa799abb912b9936b7ace95a4aa19a397)))))
(br 83
(k 5 19 0x6154498a562095a4d2254948466d552559d6f47ca517d3b50c90a6cc1)
(br 68
(k 4 11 0x14f42a922463eb3a4aaa9835126d43)
(br 123
(br 84
(k 5 15 0x2955107160e9e32aee578419c9344390c935253b107552ae9504743aee9d9966b)
(br 82
(k 1 1 0x121)
(br 178
(k 3 6 0x394950dca34ecc1)
(k 5 13 0xe5212909849aa9e24d5a24cca60cce5de664f95ea9a76b7d44aa90aa292a71))))
(k 5 10 0xa934442526c88a2b46a25466a086875787160c7c3463e47ccecfa764d9ac5693637)))))
(br 143
(k 4 10 0x15d536454f4ad6f5a56d4e551)
(br 157
(k 3 5 0x49a4ea1a42a5)
(br 134
(br 104
(k 0 0 0x0)
(br 94
(k 1 1 0x71)
(br 178
(k 4 14 0x54e62a9255913054326c6149d452c30955489)
(k 5 12 0x1524d9df392aab39de61564aaaf3491de891125da6a4da9d2b1973114b09))))
(br 79
(k 2 3 0x57cf4f7)
(br 171
(k 4 11 0x4f46e60b07972947126d2728d21)
(br 101
(k 5 13 0x5449e8a9c6deea49122a562389a24f49d430eca3)
(br 153
(k 2 2 0x2e64f)
(br 161
(k 2 3 0x49ea2bb)
(br 81
(k 2 2 0x54527)
(br 83
(k 4 7 0x29477936932f4c11fd27)
(br 65
(k 5 10 0x16552493d9c579551de932caaf7bada6893753155b2e8ca4acf6f)
(br 168
(k 4 8 0x5945daa62a4bba4dee68c6da34f527)
(br 147
(k 0 0 0x0)
(br 77
(k 1 1 0x137)
(k 5 20 0x1391ee1ee39976aa9d6a2bbea6bba131b304af0f729aa4d11eea9cdc9ad9c77c847bdbc7bacb6d)))))))))))))))))
(br 157
(br 128
(br 166
(k 1 1 0x9b)
(br 123
(k 4 11 0x30ab2a8a5466a4495aaad8453c0c9a9c495)
(br 129
(k 0 0 0x0)
(br 143
(k 3 4 0x9adfc44d24d1)
(br 116
(k 1 1 0x143)
(br 53
(k 1 1 0x109)
(br 83
(k 4 9 0x609a53521ccb4cd5126ccd)
(br 153
(k 2 2 0x49d35)
(br 183
(k 3 6 0x1134353d2b54cb1)
(br 79
(k 0 0 0x0)
(br 167
(k 1 1 0x169)
(br 191
(k 5 16 0x525ab5b4d761535485730bd0954d872d2a2b0e60b02dfaa617d9d515dd31)
(k 5 15 0x307061c58564d69305635b5a74d6c2c390d5126c60e86a9ac65190aa8996a9)))))))))))))
(br 138
(br 71
(br 67
(k 2 2 0x24c9b)
(k 5 17 0xf719c8124cbd54461214c1135499c50922541293270c62bc8ed11a29b1167ba66aba4f21))
(br 104
(br 99
(k 2 2 0x47d43)
(br 77
(k 1 1 0xaf)
(br 147
(k 4 7 0x60c9babd091cc9127d1f)
(k 5 14 0x1071aba195383a9e9b93e959c52105543a6f351679cac71f5bc498dd33))))
(br 192
(br 147
(k 5 14 0x59c4492153d0cf759569424b28ec4254e67112eb6ad634cd1f)
(br 143
(k 2 2 0x28b35)
(br 68
(k 5 16 0x38d0c55304e54adb9695a92c789524e95a455e87394ccf7)
(br 154
(k 4 10 0x1513dcabce4a9d24a70f6c718fa9204a8a2d33)
(br 101
(k 1 1 0x71)
(br 123
(k 1 1 0x107)
(k 5 12 0xa710781a4d21524a198c55d276d6ac499aba1d9c53aa263dbc909166397a958a0d0c8b53cdd33)))))))
(br 88
(k 4 12 0x50c9b4e5334854f5bd8b5453755d27)
(br 154
(k 2 2 0x48531)
(k 5 15 0x53d2721207e8253f2293a3e99d556d0a766b04a1ba439a82e520f392db3148468d67aaa92f7))))))
(br 79
(br 104
(k 0 0 0x0)
(br 153
(k 0 0 0x0)
(br 167
(k 0 0 0x0)
(br 168
(k 4 10 0x29c4af0303206a99de7594eb7ac52123d7f)
(br 68
(k 3 6 0x28b4941d6523c9b)
(br 71
(k 2 3 0x8494f3d)
(br 123
(k 5 17 0xa740cad534ef4ad314dd6f1236312b21305555153d1de35c2485)
(k 4 12 0x21291264ad21c712a485134535cca3))))))))
(br 132
(br 123
(br 147
(k 3 5 0x16329d3953577)
(br 168
(k 4 8 0x3bc819032b2f447a8c51a4d4f15321)
(k 5 15 0x61122214af39926aa8914a952556061526155da5a985d40a72ef1549e9c4515df65)))
(k 4 14 0x255212f48777a9cd1154a31c4a953c9ec9d03))
(br 158
(k 2 2 0x49d53)
(br 211
(k 5 24 0x28c778a2e0692bcacac3aae9c939988ce269315295a2a6a79aa0f034dd1f23d553453326d27)
(br 71
(k 2 3 0xad18d77)
(br 187
(br 143
(k 0 0 0x0)
(br 147
(k 0 0 0x0)
(br 162
(k 4 9 0x2ad24712b5252a54326cd1)
(k 5 16 0xa795231a6a4869292a0eaa98303266b1b0ab39d260d949b50c15af781ade63a9ea0d4483b4537))))
(br 153
(k 1 1 0x6f)
(br 104
(k 3 4 0x1833960f51)
(br 143
(k 2 2 0x1391277d)
(br 123
(k 5 12 0x1af2db672e54f26a2a739ab90eaaa8255ea30728289056a715798a925386fb3adeef26f27)
(k 3 3 0x40cc1d5d6f)))))))))))))
(br 119
(br 155
(k 4 14 0xb09579ea72f7525655dceb4956750ce9224b1)
(br 161
(k 3 5 0x1672ecc740d57)
(br 167
(k 5 15 0x8dabd3d2ed735dca4cc5674350317cc71773927d35)
(br 134
(k 1 1 0x131)
(br 114
(k 4 14 0xa497a5897647a4a2f9364993d43c6cc755caf)
(br 116
(k 1 1 0x85)
(br 149
(k 5 17 0x14b5727c4d5959321ca72eca0c7cd153535524b14c489)
(k 5 10 0x92c248fc0d674e453aecd72369ca06f713da0a9258a63572aa98a3f35))))))))
(br 154
(br 211
(br 141
(k 4 9 0x1fd2b485314f47bd25032ed33)
(br 185
(k 2 2 0x49557)
(k 5 11 0xf741d314ad37149ab8d18f937baa669cc5453e670d2eab0a4a72a429caec7bcf48aa4301)))
(br 61
(br 128
(k 1 1 0x121)
(br 94
(k 4 8 0x90bdc912bca915e6f4949f)
(br 123
(k 5 9 0x2a437c0c244aaaf15c83c7c48b2c3793e8111e7f196d7)
(k 4 9 0x237075fd7755c81ccc81c7c99b2c8aaeb37))))
(br 128
(k 3 6 0x264f732d1f544a9)
(br 168
(k 4 7 0x31c32aa4e54ac9f34495)
(br 138
(br 94
(k 2 2 0x25575)
(br 93
(k 3 5 0x3a53959c369c51f)
(br 104
(k 1 1 0x95)
(br 144
(k 2 2 0x13d2d337)
(k 5 10 0x1311c4668fe4c5ee99282a4ac46055a551339d2d2e914383a9f390e2baa72266828d94346e63b1)))))
(br 143
(k 3 6 0x53d07494d13a53d)
(br 161
(k 1 1 0x11b)
(br 155
(k 2 2 0x2af07)
(k 5 17 0x1c50de59e72a0a62bb90e5a59a1868a5e95a7160660e42f753c9f0deb290dbb98f3321b57)))))))))
(br 161
(br 128
(k 4 9 0x9329d9d6056f544c752503)
(br 138
(br 141
(k 3 6 0x75903d9aef074c52b)
(br 67
(k 4 7 0x57cad4f306bdaa30715f3120eeb27b77)
(k 5 12 0x525552bca7adf392f4bb1b5b395aaacdc81a6e811d25dcc53d4ac24d365d94e5e9163fa5757)))
(k 5 17 0x236e55892aaa902a4c1cbd31c855154f10ebb4949ecad37)))
(br 168
(br 79
(k 3 6 0x2a49b1fccb52503)
(br 77
(k 4 7 0x40c8523cd114f335cd01)
(br 43
(k 5 16 0x5bd3d585254e50747c92c0ceb0ab331268b31d492672139447e2a92a366b94f31)
(br 83
(k 1 1 0x11f)
(br 99
(k 2 2 0x454bb)
(br 107
(k 3 4 0x4aca949493)
(br 166
(k 2 3 0x81c7d2b)
(br 63
(k 4 13 0x2ae6f5fd3340443c7c8b2ec8f5bc933ad87)
(br 187
(k 5 15 0x11287425835d56f3ac21e3f3d18d010dd214cc99903babdce5)
(k 5 12 0x3dc7b9450e69140c8dc95314e50e759c439ccc44a642a5eec1))))))))))
(br 141
(k 5 18 0x9ea9ebba8a99aca53e62a92245f495391fc7bc1d1531c34a9c57)
(br 131
(k 3 5 0xa9485394f515)
(br 129
(k 4 10 0xaa93ef72831f4954d224574e4a7)
(k 5 17 0x4f65692ac6b4acaa496240a62a926f015153905554aaf332b49b90a57a5715)))))))))),
(br 128
(br 84
(br 101
(k 4 9 0x35ca0a4c6910aa513c35abc9da3c4fc9cb1)
(br 154
(k 4 9 0x12128a389940d0f738e75315d49ea64a5)
(br 66
(br 69
(k 3 7 0x12d24f735d3b40ceb)
(br 93
(k 3 5 0x7d0e29523c812ca49)
(k 5 15 0x6923c90b5ca4a0d4127c41c0c711f443a6c494ad272a2c70fa849034d9265291e7f)))
(br 96
(k 1 1 0x7d)
(br 82
(k 5 9 0x1c45d40c49a067f25449aec7b8e2af1ee9913331)
(br 186
(k 4 7 0x515214c53d099818e2950faaf03f55)
(br 196
(k 3 5 0x13131d3d07a66a552b)
(br 102
(k 3 5 0x1c52b1947bc0c5d)
(br 18
(k 3 4 0x254af0715799499)
(k 5 13 0x31c7b86b4387149a542e8b14a9a44d0e23eabda515e3591e45b02589ee81a121b52ab4a4265))))))))))
(br 49
(br 154
(k 4 12 0xe2819b5451acbb26d51204991f4a5)
(br 129
(k 4 11 0x544f733509267432545762cb146d2b)
(br 104
(k 3 5 0x2b4759b5091ac49)
(br 101
(k 1 1 0x81)
(br 157
(k 4 13 0x16f54d375cd8d28b6749cf73ad691ad3312b63)
(k 5 11 0x13749cf7435094849baa654d362164e486a222ec624f2bb98f7498c186d24a88ff33))))))
(br 73
(br 96
(k 1 1 0x8b)
(k 5 12 0x1fc85434bda6c9a9b44dd449bc248693652916cd09b3f92f909a29ea769a91230a1c4db5ca7))
(br 101
(k 4 10 0xd140c991844fa148f29c81434a5)
(br 56
(k 5 13 0x50c27def0359c8b1830d1a42250a6696595a5460607533833b2948195ed10ff35)
(br 87
(k 3 3 0x4cc429ae9b)
(br 154
(k 2 2 0x13b0db03)
(br 129
(k 5 12 0x14a438ce9b3dd675143f86d99c842c4fe5292b2f19ac3aeea0a2a909162b3053b)
(k 5 11 0x25f27304a19fd091cc526864585718e7f3dc432392750ce6486761ee7fa9927b9a1533)))))))))
(br 123
(br 147
(br 153
(k 1 1 0x19b)
(br 177
(k 2 3 0x85524ad)
(br 101
(k 2 3 0x10d5ed1b)
(k 5 12 0x28c8a83b5194983a7b2146c44c34869f53514ee52a4bd844a9e46e0f83a4b6656aaac5a7a83))))
(br 119
(br 141
(k 5 13 0xa792fa8a1c97d55672bca8d04a7ce497c348b3033115f372a6a7)
(br 152
(k 0 0 0x0)
(br 168
(k 5 15 0x14509a9c8e6b18c74f6048b5cc84d54bb59d414f553)
(br 88
(k 2 2 0x15727739)
(br 192
(k 3 6 0x44cdd85585732c349)
(br 69
(k 3 7 0x13b5553965cbb20d83)
(k 5 13 0x17912224c499eacb09282a90faaf242891cb491230d0b9b0a8337276c9a9f672e6bb)))))))
(br 132
(k 5 12 0x544909532f5b54d4e4b2c353718c9dcf5150d6bd)
(br 84
(br 158
(k 1 1 0x153)
(br 101
(k 5 12 0x4107f32a9e914dd552a61d8c69bb0a51a9e5331aa51070713333b5d3b)
(br 107
(k 4 8 0x181bcc352f2555159485)
(br 131
(k 3 3 0x9bd3ca0b1b3b)
(br 155
(k 1 1 0x7d)
(br 157
(k 3 5 0x53c178ca7d20589)
(br 88
(k 2 2 0x2aa7d)
(br 74
(k 2 2 0x2a225)
(br 134
(k 4 10 0xe231acd4852635b2e4d5cc8b28260a4261)
(k 5 11 0x4c45797932832c0cbba7865c690e8355c97dcc729049ca6365))))))))))
(br 94
(k 4 11 0x4dd33a0cd521283031b431b94c15250d)
(br 56
(k 5 11 0x10d273035953d1fd152073b12ae923699a773130485)
(br 87
(k 3 5 0x3693e9132cb1)
(br 63
(br 67
(k 4 8 0x11b12235c0c7d27ca522c93)
(br 101
(k 2 3 0x8da4503)
(br 73
(k 4 7 0x53c56a3699a0d5720473)
(k 5 11 0x294a7903399b47d2936520f3d22d51206b1d5c8193e52ae645a7a83946b194f8b))))
(br 101
(k 4 8 0x2366321ca5434ad5953d)
(br 93
(k 2 2 0x58c93)
(br 81
(k 2 3 0xb090f03)
(k 5 13 0x6303f3286531aae4ed3720e0e544952985524a445052a40b34bca94368fa991273d0c2ad))))))))))))
(br 134
(br 129
(k 1 1 0x67)
(k 5 17 0x50c6358166d054f5d54d5554512657ce472cc465aae97c944e59a6915e8925466a9f652cebd))
(br 119
(br 155
(k 0 0 0x0)
(br 107
(k 0 0 0x0)
(br 178
(k 2 3 0x13d46d03)
(k 5 12 0x40d2f1cd094f48553c549165da069327b6f55c3994f49cec9d91eb1a825ea5eaaa72ab97743))))
(br 138
(br 63
(br 129
(k 5 11 0x54543292c74254526b972fb391cac9af6b4a8aa8d9c26d631b237550cf33)
(br 69
(k 4 11 0x8324d2b49d75124c11c4992b4a3)
(br 168
(k 5 17 0xaccacc754d6741c2b6573d2c4cd425453ad414d53946cd1)
(k 5 13 0x18cc4c9e936710c8728c7303a932ced1126ad0479065cd24d299b3464eae49))))
(br 77
(br 102
(k 5 18 0x1cc911c5031bd372c44735c7b23c8141d274acc721caf)
(br 83
(k 4 11 0x952057b4251b4cc8324d5554487)
(br 36
(k 1 1 0x103)
(br 88
(k 4 9 0xd1448c249abc5792672a0e9112b032b487)
(br 87
(k 4 13 0x72cdc9354d315655135ce919c714d503)
(br 57
(k 4 14 0x1450a9ca1238893489833b35c6127d5917527)
(br 66
(k 5 11 0x2073b0e5498d69ed9c872052723c9d91263d449f)
(k 4 13 0x1a51b4492a91544d749c432b4909830319c87))))))))
(br 56
(br 116
(k 2 3 0x95aec93)
(br 102
(k 3 6 0x15b3535d0749d2b)
(br 132
(k 2 2 0x24d03)
(br 149
(k 3 7 0xbb544894cd0349d3b)
(br 172
(k 2 2 0x55d35)
(br 147
(k 2 3 0x9dcd489)
(br 168
(k 3 4 0x59d4f4f553)
(br 158
(k 2 2 0x4cd35)
(br 152
(k 1 1 0x175)
(br 96
(k 0 0 0x0)
(br 170
(k 0 0 0x0)
(br 180
(k 1 1 0x141)
(k 5 13 0x22c4ed0f6735d574dc4910e35d4624a3654e774108b40c572733558d6f23d3335d57a1a6eb1)))))))))))))
(br 49
(br 154
(k 5 14 0x24d331cc4ca9c49b34a349c9cb5cb288b9d93e41ab4c714ebb20f032e451972bd)
(br 88
(k 5 14 0x1393051b334eb2e4d15945713e748bb4940c6f35d51)
(br 102
(k 3 6 0xd714ee531d2715d51)
(br 129
(k 1 1 0x89)
(br 107
(k 5 14 0x60c4aa0e9593e8484aa0aca3ad7b434ccc71746b)
(k 5 16 0x2f42ee4e5ea1413e4e552b4b7cec2b9848f1ac6712b091cc93ae49da125ca9c489d293))))))
(br 129
(k 2 2 0x8312707)
(br 157
(k 4 14 0x12750c9928c8918e6b24cd1505552e48523d33)
(br 102
(k 4 9 0x2b526459724c92247cd4b1)
(br 69
(k 4 10 0xbb29c2466a41a42550aaa314eb117b975bc93)
(br 21
(k 3 6 0x17d2aa98a669ba8655)
(br 36
(k 3 4 0x2ae5e94f27)
(br 161
(k 2 2 0x10f67)
(k 5 22 0x17d0bd23695aed354dd3d23d570a2532af7d58c672bf06b994e58c9d530aa429cc9ba4c5064f33))))))))))))
(br 129
(br 99
(k 0 0 0x0)
(k 5 19 0xfe4ed9a75a1d574bc4895d33a88da6092b4cd4972ade07cc64e6ca21d076895190ac490ac267))
(br 131
(k 5 12 0x2e68550d1b2f4934ec65a7a60a42728a9ac6e663a873912b5d95a8db66669969d8e658ae727)
(br 183
(k 4 12 0x4989b9da9ca9215571c4af35d494dc9caa733)
(br 73
(br 107
(k 0 0 0x0)
(br 171
(k 1 1 0x121)
(br 157
(k 1 1 0x143)
(k 5 14 0x10e4a8fe1b44dd9d37998b1548875dc6c3b0a8c85658d8ae659caa4933a998da322d8725f3d))))
(br 63
(k 3 5 0x1332928528cb2cf557)
(k 5 19 0x46cbd5952141927b9ac6519279eaec53d0d3715e63cccb18a799a2423e873b55c48b2c9b10eb1))))))))))),
(br 99
(br 93
(br 81
(k 0 0 0x0)
(br 49
(k 0 0 0x0)
(k 5 13 0x7520d23106ab1ac611dc94c4c1fc554aa52a1227252de89877aaa744f5312751f1452b1513ebd)))
(br 117
(k 4 8 0x13d44d77475214ec4eca523)
(br 137
(k 1 1 0xef)
(br 81
(k 3 6 0x59c3dcac573a91b15)
(k 5 17 0xcd2469547c26d3a50a765e93e469323bb8e1dcf43a99a8313d4e9e451c8343ca43a9ad21)))))
(br 119
(br 137
(br 92
(k 1 1 0x11f)
(br 144
(k 1 1 0x9f)
(k 5 14 0x273291af2f505671271f2ab8d4ec97d5d75272949429daae5db1424cc536a763b29b6925325)))
(br 92
(k 1 1 0x63)
(br 73
(br 29
(k 3 4 0x4f4ab4bd21)
(br 179
(k 3 4 0x1b5294e525)
(br 186
(k 4 7 0x26e55aec9eabca721d3b)
(k 5 10 0x43c6d10a9513d758da9d25e214daab09da7a1c8ea5e92a8e8fdcc97a365b18a469432125f3b))))
(br 185
(k 4 8 0xf22769f5322c3190d61176bbabec6c6d21)
(br 98
(k 4 8 0x45aa64a98caf55c1acdab4aae43a0d21)
(br 144
(k 1 1 0x129)
(br 65
(k 2 2 0x2546d)
(br 141
(k 3 4 0x2755f2ed77)
(br 169
(k 5 12 0x1369d2763429d9ea966313b2f614aab0b37265751763197a608e250932aa90aba94eab)
(k 3 4 0x275693ad37))))))))))
(br 104
(br 92
(k 1 1 0x115)
(br 70
(k 1 1 0x165)
(br 63
(k 4 11 0x8a9a479475655548b27ca321537)
(k 5 12 0x1750751a576a11563aa1e509469526c27a9516d0f2f5763eaca2f652519241253755))))
(br 94
(br 149
(br 98
(k 4 8 0x5714692a82b9246af2ec951071b)
(k 5 12 0x4549527c3e90ea727a855cc55a8d292a655c942ad768ac8c4a4eab914e8a9731f))
(br 59
(k 4 8 0x26ea9aba574556729d23)
(br 138
(k 4 6 0x4f51f5d453ebb3b48d37)
(br 92
(k 2 2 0x28d21)
(br 83
(k 4 6 0xd710e484fa415cc3ab04a3)
(br 185
(k 3 7 0x1573d5da552531453)
(br 143
(k 3 3 0x4f4af2baab)
(br 85
(k 3 3 0xfa28d2abb)
(k 5 17 0x1374a55125e9da829b95e3ea46a8d4d7129f671299ed848dc75312eb5d2525308220e7b25)))))))))
(br 144
(br 92
(k 3 5 0x47c4fb14a15d485)
(br 148
(k 4 8 0x2468d15ca13151b4bcab)
(k 5 11 0x29c20a7a9514e51cdcc489ea8637772bb2f4ec146bb4a94e50aac539dc9ba37232be9f)))
(br 79
(k 5 11 0xa306375a744a94d3b64d2309d51ae47594767132a994f2f18a83)
(br 117
(k 5 18 0x264438bb318d68dae692a748d48c711f4af2857d28d612e529)
(br 81
(k 5 17 0xa72ac5c9fd2f0958aa7ab8a5e3695f3726ca0a3aa5a7a97a7631b1442d844aa74774a4bb2848d)
(br 65
(k 4 9 0x9516cb955d2f12a7f12ac529c77)
(br 59
(k 4 9 0x43a62952848d4a4af2649b)
(br 54
(k 5 13 0x16913d4a8954ea2b532df573152f51c3d9ad9713b231234aa7b7b)
(br 145
(k 3 5 0x5d93a439ae95)
(k 5 15 0x69539326327a18d692152a504b2b3a7431d1c4d96c4eca4b92ad2f0f35712b7b))))))))))))),
(br 99
(br 108
(br 68
(k 1 1 0x153)
(br 70
(k 0 0 0x0)
(br 61
(k 1 1 0x8b)
(br 136
(k 1 1 0x13f)
(br 144
(k 4 9 0x1161652a999462ea8a34942ad)
(br 180
(k 0 0 0x0)
(br 64
(k 1 1 0x13f)
(br 63
(k 1 1 0x175)
(br 59
(k 2 2 0x4c525)
(k 5 14 0x48aac4da647341d85114591225553141d45b8ad68984224a8220a5422d56a10ab98942a3))))))))))
(br 86
(br 52
(k 1 1 0x95)
(br 85
(k 1 1 0x7f)
(k 5 12 0x16f3b0ee508a3448feb9c849d9429913f9dae63f8e62bcc4a70a6508e62d92c409344d91663)))
(br 136
(k 5 18 0x1854fd4718d914cca8d9498aa3712a369504a9de4a89079dd9ca8db5234f4a38ec9199d25)
(br 157
(k 5 13 0x49ca9cc581283331342da4b2144d3f1a49d256ab28225a8507)
(k 4 12 0x282ab4c47b14f252dc7562463265750e2b9)))))
(br 108
(k 5 19 0x14750d8b9588b90b2e26b3ebbace40a76b1936254ce494de93aa6ab)
(br 114
(br 59
(k 1 1 0xb7)
(br 52
(k 4 10 0x95aca7ae92ea4ea4a31882b5d0471224b1)
(br 78
(k 3 3 0x28448d4541)
(br 80
(k 5 20 0x153565255957d5c4956756b1c48926541156c122c55a9e9312555a6cb123513)
(br 185
(k 4 12 0x19c2d81d558ca4687ea71248155d6f1fcb9)
(br 38
(k 4 14 0xa9a4c671fc835bd554d5991c5652e449adc79)
(k 5 13 0x11a4a855a7f3b4db22388c1b2946932c4b2a82b922453956c097321)))))))
(br 91
(br 78
(k 4 13 0x48d3344d4328c8124c3ad04992e44d224e9)
(br 136
(k 3 7 0x9b4f5712644d1dc8d)
(br 38
(k 0 0 0x0)
(br 92
(k 4 10 0xa32da425594e4ca8221a268b)
(k 5 12 0x3b92681263535049d99424c81458b6b59513f88634b32608cf21)))))
(br 59
(k 4 8 0x2554639ae65093228d36ad)
(br 54
(br 80
(k 4 7 0xa72544094e839ee93b2eab)
(k 5 12 0x48c443fa4c7126420f11485564c82ba4d463fa544d24256ade2f96c559215cac481))
(br 64
(k 4 10 0x1215086749a563f98126b2eaaaac5b)
(br 80
(k 5 16 0x485569a9265c91a41d464496256cfd131fc4d26d6b)
(br 74
(br 81
(k 2 2 0x93126ab)
(br 183
(k 1 1 0x13f)
(br 149
(k 5 14 0x121c2b62b4aca9aaaaa1ab254e624447e44a9d45)
(k 5 19 0xd8d4e22a8b32aca8a4fe42a7a862433f4993b338a9c475a2233f10aaaab0e65b0e63ab047f))))
(br 78
(k 1 1 0x9b)
(br 154
(k 3 6 0x55cac6728e5749d3f)
(k 5 16 0x13111130e6353c8453d1d971e5133dd271214454edbaea2b88e4c8de4d8ce55a8e98a4f3f))))))))))))
  ⟩

set_option maxHeartbeats 0 in
private theorem cert3 :
  ClosedState 0 238 (0x4202000c010000000000000000000000000, 0x55d20b0cc0100000000000000000000000) ∧
  ClosedState 0 238 (0x8000000002000c010002000000000000000000000, 0x120124d20b0480080000000000000000000000) ∧
  ClosedState 0 238 (0x212000c010000000000000000000000000, 0x54d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x4202000c810000000000000000000000000, 0x55d20b0480000000000000000000000000) :=
  ⟨
(br 72
(br 137
(br 51
(k 2 2 0x26cc7)
(br 94
(k 5 13 0x17743337b11ec835bc9332c9aa9ea313e990ee81344d9)
(br 76
(k 0 0 0x0)
(br 147
(k 2 3 0x5dd64c7)
(br 43
(k 4 7 0x1449f31c9d5bc9ab1463)
(br 96
(k 3 3 0x136a1242bb)
(br 98
(k 2 2 0x2ece9)
(br 35
(k 4 9 0x75639a2bb2a6cb4ec815bc9d)
(k 5 13 0x3dc929d242942af9ef21274a2cd447b94d8b1cd11764994254d3651877b7a7675)))))))))
(br 147
(br 190
(br 116
(k 3 4 0x4d4a34ace5)
(br 108
(k 2 2 0x50559)
(br 162
(k 3 5 0x67242a356460c9533)
(br 85
(k 5 10 0xe5a0d64bd4d43b2429ea8eafc9467283332eb31)
(k 5 14 0x18d4ec712abb32cbd117b12765e98aa0a8d8358c8319c33bdcb1)))))
(br 177
(k 2 2 0x1a267)
(br 81
(k 5 17 0x154bb28b1c7323c5ed14d13a541041945763a9a2a08ca3991f510eaa7314acbdcb127479)
(br 88
(k 0 0 0x0)
(br 78
(k 3 3 0x514ab26af7)
(br 197
(k 5 14 0xcb0ce41a7aab362cda8ea7afebb8f274aaf334fc28b1c53c8c4f4cea1)
(br 153
(k 2 2 0x2ed45)
(br 225
(k 4 7 0x53d14a2c853f27ef739479)
(br 162
(br 146
(k 3 4 0x3a44129c5d)
(br 171
(k 4 8 0x5252115647942c0ab35136541)
(k 5 20 0xbd4fed647b26449cd83194815245332cc717a6326c832d6a74ecab)))
(k 2 2 0x2479b))))))))))
(br 142
(br 85
(br 131
(k 5 17 0xa320d6d5a56f565475ed4119c95d9d214d53d2769353c54d0a498aa5e87351b569a8ce9e97743)
(br 83
(k 5 11 0x22d3527c34b1d593a488c84e53dc44a46909eecb31693)
(br 43
(k 5 13 0x14f31d47177abdf48b0c7ba8694aeae5f14f51a8e9991e608d674a7a49c44a399c47a8ef7)
(br 123
(k 5 15 0x2769a92a6f51d974f46722c47d3c930e67f2af232ea9f2eabd)
(br 73
(k 2 2 0x59c6b)
(br 101
(k 3 4 0x17da18cf47)
(br 187
(k 4 9 0xa1cf4672c5733459723d4f)
(br 167
(k 3 5 0x11cb78ce90aaf11)
(br 163
(k 5 12 0x2f5494acc74d53b5ccb1e6cb1937430c66772ca1a566891723)
(k 5 12 0x2ce1cd5f1126fab9169d95951b1c63b447120c8f))))))))))
(br 81
(k 5 12 0x2fb1c41d8e3dd1e9e926bd2237d17ac511ee5132a71e4b1)
(br 183
(k 4 13 0x8b54c32bdcc73147bd147f24c9926d0755c83)
(br 76
(k 2 3 0x9b514f7)
(br 94
(k 2 3 0x14f51467)
(br 193
(k 4 7 0x9b2ce27ebf4932c674453b)
(br 101
(k 2 2 0x2c4e5)
(br 71
(k 4 11 0xb10b15d9ee2b944e519d2320c5898cd1)
(br 99
(k 4 11 0x2ed8b51559215515249dd4cc148c7b)
(k 5 10 0x24a9cbb26240af2889454756429e4249a6b45051a995cd1))))))))))
(br 145
(k 0 0 0x0)
(br 152
(br 123
(k 5 15 0x2a6a1a6b3b51c36df485514834fc2aca74a93f2b07753a4ca1a845db2cd1)
(br 99
(br 183
(k 4 8 0xab28d492f4c4ab22aeea3f8be951dcd1)
(k 5 15 0xc68a30a2a12aefa4ca829dd0d7b067a726a4aec4b9d6451a665eeb38b2869ad1c9999fafb6353))
(br 59
(k 4 14 0x51af4653a5599fa6a87a764e9a24cddc9f)
(br 162
(k 4 10 0xa712b53dcccb53d77365414d4bd)
(br 51
(k 5 10 0x16f13f346fa27e7a748659093f3996f50c935669e34716ab)
(br 71
(k 4 7 0x50d5328e346de9091ce9565b1)
(br 94
(k 3 7 0x2fdd4d1284cb26479)
(br 104
(k 4 8 0x14355dd4991e493284a3)
(br 183
(k 2 3 0x239632b)
(br 64
(k 4 11 0xab24b472ed771d4991449328c852569d)
(br 197
(k 3 6 0x2ad4743d4f5dc6f)
(br 69
(k 4 10 0x2ac4d93a32a9d4369c572a7bb1aca3)
(k 5 14 0xa1cd42acc626c35ab29f43ce66594641a9cbed3c9315c53ddc6593fa992721)))))))))))))
(br 81
(k 1 1 0xb1)
(br 98
(k 4 8 0x9f063539cc811e56f28453)
(br 41
(k 2 2 0x14715707)
(br 80
(k 3 6 0xc708f90aad351d4d1)
(br 183
(k 5 16 0x48499962a7aa6269126c93a68d2437cad2516c8b24c77)
(br 85
(br 73
(k 2 2 0x9a67)
(br 108
(k 2 2 0x254c7)
(br 131
(k 3 6 0x266c74445f19c8f)
(br 169
(k 3 3 0x18c238a273)
(k 5 17 0x17322333505253944aa8f8b555570ccabd144d23c8113e850e74313f554e61192131a8e2fb1cd1)))))
(k 5 13 0x3318cacac439f1c6518f9b18e1cd634318e9d1ec6f14e933448f))))))))))))
(br 77
(br 137
(br 99
(br 148
(k 1 1 0x17f)
(br 79
(k 2 2 0x18cad)
(br 142
(k 4 11 0x44c8541654734ccad69d6f14583)
(br 49
(k 3 7 0x608ea39cfd6527489)
(k 5 12 0x605594fcbb851df667212eb35514486764e9b3a1096992eb512a7315bcaaab327)))))
(br 183
(k 4 11 0x28c753649555c51ac58754c9d314c1)
(br 108
(k 2 3 0x45aec95)
(br 81
(k 3 4 0x12916e93c84e5)
(br 78
(k 2 2 0x4a4d1)
(k 5 15 0xa2a7e769faa6939761033b305754cd3f6555f1ceae27d33b9c845d957a9b442557735252e5))))))
(br 142
(br 136
(k 5 14 0xb78ce9f26653b1ce928cb71e48f0a260aecc5234b11534f9a293)
(br 157
(br 104
(k 4 6 0x51ca1ca43bb1d27224ab)
(br 144
(k 5 14 0x3ca9d2959c5bd3d331dc4f6a6b7ad2b3aa2a7a837516fc328b2718f572ae63a3c94962d59caa3)
(br 88
(k 4 10 0x30b41525315a55523c774d4a991e55dca8b)
(br 148
(k 2 2 0x266e9)
(k 5 17 0x72b0341292a3144ad4ac813021ba56b7927671c460ba5512eb313033529298934409e48f)))))
(br 104
(k 3 3 0x2ae7712a93)
(br 164
(br 73
(k 3 4 0x12143c40ca535)
(br 163
(k 3 4 0x85286c754535)
(br 59
(k 4 9 0x51151a2a547f31c9399d6f23cb1)
(br 81
(k 0 0 0x0)
(k 5 17 0x14556625d32713f071ad53314a9adcb14c460a9ca1c3c55a65350bb49cb74f50a53b1c94a4e5b)))))
(br 154
(k 2 2 0x26583)
(br 148
(k 3 3 0x4aca8b9585)
(br 152
(k 2 2 0x48553)
(br 76
(k 3 4 0x27a99d049f)
(k 5 14 0x1530d24aaa24faacc72665d8c718f5f6558349d4f10481ab94645c845b051abaca77)))))))))
(br 147
(br 81
(k 5 17 0xa29165514229cb72c4651fc63ca473a886f9f944d1b64d12b3754cc7958c9d)
(br 172
(br 177
(k 3 4 0x4a53f52535)
(br 159
(k 0 0 0x0)
(br 60
(k 1 1 0x16b)
(k 5 14 0x90a633331490e6420b653552499a42a8b46c1d1472acaa4a6ab5b4645a0c90a3c4cba4b126729))))
(br 99
(k 4 9 0x20a669dc85355953f4a49d)
(br 88
(k 2 2 0xab33729)
(br 158
(k 2 2 0x4fcab)
(br 60
(k 2 2 0x484e5)
(br 177
(k 1 1 0x67)
(k 5 16 0x4cc813458722f06c98e647860aad35314bbb9c844ab953f2749089528dd45cd892ae83a2afae9))))))))
(br 157
(br 99
(br 81
(k 5 15 0x891447b41d5f13498d55811cc8f4fc63306ad26a72a7f5924b45)
(br 158
(k 5 12 0x42ab2e54c5332be6712a8b0d69d43c69d5f3589ea9911484ba4ab04abadd47)
(br 91
(k 0 0 0x0)
(br 96
(k 5 15 0x90a7c7122d73605831ed5318c55a250712aa71849d)
(br 80
(k 2 3 0x55a7c4b)
(br 85
(br 49
(k 0 0 0x0)
(br 53
(k 4 10 0x15a42dd481544e518499a74b9d6583)
(k 5 13 0x159395474a53f5444fd2a6760c39dcc5f09539d0c612669d)))
(k 4 8 0x10f1135f0f6950d294ab4430c6d92149d)))))))
(br 91
(br 85
(k 2 3 0x181554d1)
(br 163
(k 1 1 0x145)
(br 162
(k 1 1 0x181)
(br 104
(k 2 2 0x26281)
(br 170
(k 1 1 0x157)
(br 171
(k 2 2 0x22c9d)
(br 38
(k 1 1 0x13d)
(br 33
(k 2 3 0x1534a437)
(br 179
(k 2 2 0x9d10329)
(k 5 11 0x4e9e4408e5bba8224f0e61e86aca4b292a60a6c54cc851de529e9324929e95e2c94a677d))))))))))
(br 104
(k 2 2 0x2aca3)
(br 98
(k 4 14 0x275294448119c99394895bc932849f36485)
(br 59
(k 4 12 0x2b5592546961d7354ce519c9d24c9f)
(br 81
(k 2 3 0xe55148f)
(br 83
(k 5 12 0x8934902c127439c4431cd42429f4c49d60b4ea3a8a9accc94b941cd2a93)
(br 69
(k 2 3 0x9f99cb1)
(br 108
(k 3 6 0xe679254b15dd57)
(k 5 17 0x214a14a4b127556e513e4e9248f13f4512b3516d0f10a60a562d8dc4c582ad1124ac8479))))))))))
(br 148
(k 4 7 0x2dc74c448531cd95dcd1)
(br 99
(k 5 10 0x15f2ad3554428db242dd5530ab27db23b8adc8c8490b22a110fd8c4428e873d)
(br 91
(k 4 6 0x264a4dc4a12ac50c84d1)
(br 183
(k 4 7 0x5149f54c33aad9757521)
(k 5 11 0x1594ad8b24d5d28ca9cd474d14c5a8a4fa86a9926a72a65cd4f211562aeeed1)))))))))
(br 99
(k 5 13 0x11a509a2367425da2c951126885756a8d29112990df6717a6315a9f)
(br 101
(br 61
(k 2 2 0x344bd)
(k 5 12 0x12622652d151458a3c50b94c526447b043dd464aa6256a7e28c8f145533baf42ba8a6711f27))
(br 51
(k 5 19 0x13b1822355ad0a853e4c8c6b2d15354cd691214fca587395773441ba74d9)
(br 162
(br 171
(k 4 12 0x15f48d65495533a49d29f714ed2726559)
(k 5 21 0x59c5ae424855b59573cfa8298a6ab193a939d2a7bdc89314d926abb2bf250bd909d33f26b87))
(br 171
(k 4 8 0x7590a3a4ea66bb26527)
(br 147
(k 4 11 0xce9d2c4aead892a5ecd43b3953f)
(br 35
(k 2 2 0x15cbb)
(br 148
(k 5 13 0x604a12766d594a88a6b8aaab1912a7b1ea3146774cc9ab6525)
(br 93
(k 4 9 0xb12f4a197a9ea4a1fa84d928d33)
(k 5 16 0xa35dcbd2425090a62aca10b213057a51a9e9ab164cad228d3af736587)))))))))))),
(br 129
(br 119
(br 66
(k 5 15 0x2c2a09951f20cad262935a56312645ac69dd3c893ad6726cc7)
(br 99
(k 1 1 0x89)
(br 123
(k 5 16 0x51551254a8d944d224b1276e5295352c3311136f1c743d049dd5c98aa6b9acf3929363)
(br 84
(k 5 10 0x489bc7f42561264835545f0492452b58906c4aeab094a87)
(br 35
(k 5 15 0x256b095a30a7239676a7245cb6cd4f10f1f09c5f212eb)
(br 27
(k 5 12 0x1cb7725eb14ec729fd455d41f10c86c24bdcacad)
(br 19
(k 1 1 0xe5)
(br 72
(k 5 18 0x5042c48953d41bb8f6e51173962445c7cd123f552945054f450ae710d63125f0923e99)
(k 4 10 0x1372f22d4f55ceb4d53b1ca95276b1)))))))))
(br 84
(br 153
(k 4 8 0x95544abb943786f9da8295bdc6724cc7)
(br 101
(k 4 10 0x6ef74bd3127c5886e97a0e4719c1f404a5)
(br 123
(br 79
(k 2 2 0x58c83)
(br 35
(k 5 12 0x467d12a8720c349346772c6110c4389c48d8cc1)
(k 5 12 0x1554a8951f57b9aa130758c4e4da6694a80aa2a0d9d3110f2f17b43cad7f)))
(br 99
(k 4 12 0x872149b1354f184c14ec4db353156539)
(br 131
(br 132
(k 0 0 0x0)
(br 154
(k 4 11 0x1f67231ac4e51857919c9928c83)
(k 5 19 0x4a9a2b1584810928fac230a1ca31c49917c9f19cc11348524c8329555)))
(br 48
(k 4 5 0xbf5719c33c043e96287)
(br 88
(k 5 16 0x12b0fad11942ea6d6128c11d0e7291f3da9e4985e8d8e51d8933594631954729fc4da7cc1)
(br 27
(k 3 6 0x2575158d3b30535)
(br 102
(k 4 7 0x11c9b2766755d6119427)
(k 5 14 0x1349792f4d68a46ece60c0468e3426d645a57b438feab9d61af064fa72aca775126a2710ea3))))))))))
(br 77
(br 72
(k 5 15 0x162c0b2e84a9c4ac1d3b2af5527c6334466b1c7119d67)
(br 96
(k 3 5 0x58d5c49214c7)
(br 171
(k 5 13 0x3fb34a522539086b15d4d119ac714f2f4ecaaa5577)
(br 153
(k 1 1 0x1a5)
(br 114
(k 4 14 0x29c9918c93515354e46119d8d4ec7d29495)
(k 5 14 0x8acd0ff01255351553b03e3fa9c3fd9c429725292b2f25e890c6988fe9319ab121339))))))
(br 128
(br 96
(k 1 1 0x143)
(br 154
(k 1 1 0x87)
(br 132
(k 5 13 0x95afb5131d532d30d46d4d5843aea23fcbd552831f10b6d)
(br 62
(k 0 0 0x0)
(br 182
(k 1 1 0x87)
(br 82
(k 1 1 0x87)
(br 117
(k 4 8 0xa1aa2ad0d2890bc9db44589045f)
(br 153
(k 1 1 0xf7)
(br 189
(k 1 1 0x15f)
(br 52
(k 3 7 0xa724d1f254c74ed31)
(k 5 15 0x87514d170d9f57d63104a8abe459a2309064493222882b18be7f2566319b3b)))))))))))
(br 154
(br 102
(br 131
(k 2 2 0x2a361)
(k 5 14 0x69f02c8a76a29438da664c515b49eead2d2a0cacb0d2498a56b08c648a93510a5459222f))
(br 151
(k 5 12 0x652f6c2915d5552a6beaf2bacc4ad6a54529565)
(br 56
(k 4 7 0x1324890f152544891be3bdc93)
(br 152
(k 3 4 0x64563264589cb75)
(br 186
(k 3 4 0x2b47d29551)
(br 99
(k 0 0 0x0)
(br 86
(k 2 2 0x23f41)
(br 76
(k 2 2 0x1f47f)
(br 49
(k 5 20 0x8b194db3919ca31853351579595d917c1f0d4e520551624a5)
(k 5 13 0x8106d28e725e8be45aaa52b12418bfce5ee91083c548b9ca5695))))))))))
(br 175
(br 117
(k 4 11 0x112a4a82aab8e5b60e99c54c133509)
(br 153
(k 1 1 0x7f)
(br 177
(k 3 7 0x1395358560d593350d)
(br 131
(k 4 9 0x711723e94f3fb2e4894b3922aa8cad6f)
(k 5 18 0x3fb945d68629e9d89d735eeceabb06a2aaaac94950e5660943a08b924c692553b8487f66c54f7)))))
(br 153
(k 4 10 0x1d64e69ea892343305bf4ecf727757)
(br 151
(k 5 17 0x1024a93e44a72608be515a2a19ca58d44218dc56a9d9f3aca5)
(br 168
(br 132
(k 4 9 0x8123e7f3ac95ced430fee5102a72f553)
(br 210
(k 5 17 0x21c40bad592f4aa5c933152aee546cc1157a4b3455e57552ca85292f75153b)
(br 83
(k 5 17 0x43ac567635652f5b35d555514c73041f5dc954eccd)
(br 138
(br 157
(k 2 2 0x1c5a3)
(br 42
(k 5 20 0x1532eaacb12caa8244aaad1a92ccb22b3ade0fd0d2b2fa6895a44acf1f1231b31d45)
(k 5 10 0x5d5312374f2373950463307636cc38ddc1c50eeb)))
(k 5 13 0x915150f2b6cceb58cc150c634e421e56e528b3b)))))
(br 149
(k 4 7 0x2aebe8bf1559ca4a253b)
(br 152
(k 4 6 0x139273575bd91344346fab7ac375)
(k 5 12 0x2552222c690e29da1c915245f8ace429f159c9ca52a8367214c122acd))))))))))))
(br 73
(br 119
(k 4 11 0x42443c7c9b2a4f7116d721ae550ca72c53b)
(br 169
(br 151
(k 4 7 0x3ac5f0ec869af9129c60a6d43)
(br 143
(k 1 1 0x151)
(br 153
(k 2 2 0x3717ad7)
(br 168
(k 2 2 0x41d35)
(k 5 15 0xda66c6d1521cd726c21a5f2f49b8dae668a448dbac9ada4b2c24596870726b6d07f21d5d45)))))
(br 179
(br 153
(k 4 12 0x10d4e5812b4c5a6ccb10ad74ecbd344bb26aeb)
(br 123
(k 3 6 0xdd7b5451b28c7f)
(br 162
(k 3 4 0x11543465c6d6f)
(br 128
(k 2 2 0x2871b)
(br 117
(k 3 4 0x2f44f071131b)
(br 185
(k 3 5 0x68a1ac6a6b39)
(br 180
(k 4 9 0x1154e55141d9d6cd2f47d3b)
(br 81
(k 3 3 0x4543fb9551)
(br 143
(k 0 0 0x0)
(br 157
(k 1 1 0x115)
(br 131
(k 4 9 0x68a9231b39504d153cda5ed0d25)
(k 5 15 0x1432c254b8ea789cd0e6a5eaee13dd22a5a31b564a4d045de37512f7b3287a3))))))))))))
(br 189
(br 143
(k 3 6 0xab91545cd4a72a4c1)
(br 117
(k 1 1 0x115)
(br 153
(k 4 7 0x2cb51494b994ecd2eed129ebd15b81)
(br 185
(k 1 1 0x109)
(br 217
(k 2 2 0x19783)
(k 5 14 0x4549b10d9baa24d962952a48db446bbdc8dc244354f31b2c5e54d52686e555cd191bbba872f))))))
(br 77
(k 2 2 0x4cd0d)
(br 63
(k 4 7 0x2a467f46869ee8da6663)
(br 134
(k 4 9 0x4dd3353c875d52f55db71ef1b)
(br 132
(k 0 0 0x0)
(br 153
(k 0 0 0x0)
(br 154
(k 5 12 0x31ced16b5a871514ee5584a8aa4b29ef1b4bd07)
(k 5 18 0x1cb431f5a3294d721d2f47cf712307404a8da44f3ad5751471)))))))))))
(br 101
(br 153
(k 5 12 0x3941db5ca7214c11fc912034f49c9f0919ac547b9cb3b)
(br 123
(k 5 15 0x9c4d6364486f83922338fe54546b998c8aa0eb98ecbbcbca9a1c454c680cecbeac727)
(br 114
(k 5 16 0x1274d499127318d64a902ac86686a0eb3aa297a7643a9c7d)
(br 134
(k 1 1 0xa9)
(k 5 15 0x14551c551f1060a3bd954a9588e29129c54b5ca5286ac8faafa4e8926a2a5a3012f48fa14c1)))))
(br 94
(br 119
(k 4 13 0x2a2bb184851b4e921ca9bdceb3948959d3b)
(br 84
(k 5 19 0x8f109604c1418fa7bad2ab8e24be36a4aeceb4eca4c1ca8c7d3335d31)
(br 56
(k 5 15 0x344938bb8faa69ba7695a66b4ab31541d0d3049acc4e9)
(br 96
(k 3 3 0x4cc74a5f43)
(br 162
(k 3 4 0xd111f9ad04e9)
(br 116
(k 0 0 0x0)
(br 152
(k 2 2 0x18c85)
(br 123
(k 3 5 0x28d275650d21b09)
(k 5 14 0x9150cacd244f14f672566b43448d4c48ccc3462b3510ee51772f11542506929ca47a8c5466b1f)))))))))
(br 66
(br 119
(k 3 7 0x4ac7cf71ac8750d3b)
(br 143
(k 4 11 0x10968d735dc80ced855ed6359ceb24f49)
(br 114
(k 5 9 0xa7a8c929313fd8c8d8918ad0c3fd5c84a36a92fa9b22b332873b)
(br 153
(k 3 5 0xb3d95275053b)
(br 123
(k 5 16 0x4049da4e2a2a32ed991f5838499a6095227d072b2cb636149dd7d67)
(br 171
(k 3 3 0x4aca4c9ca9)
(br 157
(k 3 3 0x31c31d472b)
(br 185
(k 4 12 0x2a70165c8f53cbb59d254bceb58d07)
(br 132
(k 1 1 0x153)
(br 162
(k 1 1 0x163)
(br 102
(k 2 2 0x136c7)
(br 117
(k 4 8 0x27b154c52541d2f28cbb)
(br 131
(k 1 1 0x115)
(k 5 16 0x2569260a5e43b1a44c6d313a4a354c9124e3893660a62be9d28daea31d06b3a7a9b91ba9ac715))))))))))))))
(br 153
(k 1 1 0x135)
(br 143
(br 119
(k 2 2 0x5ed53)
(k 5 15 0x1494d4544b92554693aae28d1641983639825444d95c5451c1c5183f54c2469d019aa4b53))
(br 132
(k 0 0 0x0)
(br 162
(k 0 0 0x0)
(br 161
(br 147
(k 3 5 0xe54550d4bd75)
(br 151
(k 0 0 0x0)
(br 171
(k 2 2 0x52539)
(br 185
(k 2 3 0xb7ced63)
(k 5 14 0x1155852b22a959d21feceb093927715838e558d5269515608a51fd9aacd244567375434a498301)))))
(br 156
(br 160
(k 0 0 0x0)
(k 5 15 0x11b1fc8f27ca72c27ba0c54d4d6d191163613354f4ee9220e0f351c411907275cd573bc5399b0d))
(br 186
(k 0 0 0x0)
(br 164
(br 185
(k 2 2 0x20f53)
(br 209
(k 4 11 0x3a43fb04cd60557434a526ae5182f72a525)
(k 5 13 0x434e526cb39631d31b5a4b941c54ef2a5250f7b18cd8ab053b55c46cbab0a4a41eaf53)))
(k 1 1 0x101)))))))))))))),
(br 144
(br 107
(br 96
(k 5 16 0x5142a68b3b28ab7aae4285a50a269531d2f1523f1425128729157539d499adcb1)
(br 88
(k 1 1 0x175)
(br 98
(k 4 9 0x45aa49f2845728aa523aa49424a974b8dd473)
(br 91
(k 4 10 0xd2ab16ca71dc9f2aaa91e49aca4a1)
(br 60
(k 2 3 0xa94a575)
(br 204
(k 4 12 0x8a6063a85295894d45592557585714a455)
(br 85
(br 151
(k 2 2 0x26b75)
(br 168
(k 4 7 0x4fccd6711f2754d4310a95)
(k 5 12 0x57d815cd7b15551535216868b1432754d9d4cc5491693a6b75117bd)))
(k 5 12 0x1490cb4794e26c9327ca719cc655c7e524a55165250c8f4d533525274bd57ba88563aa475))))))))
(br 102
(br 170
(k 4 8 0x1dc5d54cab2149fd645b9d2932e2d9)
(br 96
(k 4 8 0xea1cd2699906a747d2728ab7)
(br 142
(k 4 7 0x57c5151661d56a8cec55116c7)
(br 196
(k 4 9 0x52cecc7d2aa33d5b4ace1481)
(br 159
(k 5 16 0x14353d3b5851328e8a46dc59547c85674b11d5ad)
(br 42
(k 0 0 0x0)
(br 66
(k 1 1 0xb7)
(br 184
(k 4 11 0x31a7655f0eb99b2d888bb091a285132ed1475)
(k 5 11 0x6145b8b732aa22b58f452862853b54516bfa5ea7aac55b0a756b45492aa7a663aada52a7b95)))))))))
(br 82
(br 159
(k 4 6 0x1891b33524f5f4a4625b33b1d355)
(br 186
(k 5 12 0x49cbed7d575656d1b33524e7528a8524e566bf552be792af1d10faf956cb)
(br 116
(k 4 8 0xad10a9f254bb315356f455)
(br 154
(k 5 12 0x3f8f220d16ab88b9dab4c50eb33276a908456e2425)
(br 108
(k 4 7 0x664ac8f38723db16253b)
(k 5 15 0x4109da8d5a0eaa34293e5d98a214a2ab46947d492ea628b2c45263aa99e463d549518e4a516a9))))))
(br 77
(br 171
(k 5 12 0x5164e49cee638eb5f2a54f28cb72a77128a61cc55150253a56c09a24d67e608e73b)
(br 147
(br 186
(k 1 1 0xab)
(br 170
(k 2 2 0x1611d373)
(br 137
(k 2 2 0x4a4d9)
(br 153
(k 2 2 0x4bcc5)
(br 65
(k 4 9 0x1295ac634fc951cc752ad2f)
(k 5 14 0xa4b152f0bbb9a9ecbb86d1b0647a529fd14ab2763aabe6327655a7a95))))))
(br 151
(k 3 3 0x2dc5594f31)
(br 108
(k 4 12 0xaeafac4ac2b6a96c2931a2a6a87b1c89)
(br 99
(k 2 2 0x23b49)
(br 80
(k 2 2 0x5acb7)
(br 203
(k 1 1 0x15f)
(br 159
(k 4 11 0x9db12aca866891255a26aaa7b77)
(br 185
(k 4 10 0x1134ed452ad7d62d1d585331575f)
(k 5 17 0x9daa620413a2c9f345816269e4192621556b5add5f1899da3a7729f1355575))))))))))
(br 174
(k 0 0 0x0)
(br 58
(k 1 1 0xa3)
(br 98
(k 4 8 0xbb27e7d2a47729d531164f96e9f94251e1d75)
(br 137
(br 99
(k 4 8 0x157b8aaa4a93e428c673)
(br 91
(k 2 2 0x12923f3b)
(k 5 14 0x182939cc6892aa317c695d5553651f55c50a6a3e96251a52bb2a4588a9345873e955aba52cb)))
(k 5 14 0x15154ca8cad332ab8728b3b29f350e679156c11577508f9d9569331c29c832887f5730f29)))))))))
(br 135
(br 104
(k 4 10 0x5a5292c4a52ed752dd1f44559)
(br 154
(br 108
(k 3 5 0x49d591e4a9ab4bb)
(k 5 15 0xc5515529b24f511cd75152d707593a544dc442953b2f47d592a252e8b311526d))
(br 82
(k 4 7 0x277452cb4915a54ca51f444d9)
(br 148
(k 4 7 0x97cad2735ca2b1c7514b548e6b6ad2c5)
(br 98
(k 0 0 0x0)
(br 143
(k 1 1 0x145)
(br 107
(k 2 2 0x15327)
(br 151
(k 2 3 0x3365745)
(br 149
(k 5 14 0x149222a4cccacb349f13b431374f6153b54c6690aacaae4cd144e98e5713e589767327681)
(k 4 10 0xcd1754c4d93358ebdc9c9350d53))))))))))
(br 147
(br 99
(br 137
(k 4 6 0x4fc6ccd49aaa4c12ed29)
(br 81
(br 80
(k 1 1 0x9b)
(br 148
(k 1 1 0x165)
(br 57
(k 1 1 0x99)
(k 5 11 0x26cd90ea854d49a93e4ea94514c4255b24f93a4494e991b244aac52a8b1f14529706545571d))))
(br 142
(k 3 3 0xcd0e7330c749)
(br 148
(k 2 2 0x5ad7f)
(br 102
(k 4 12 0x13755515754f452d948922ca71375747cb7)
(k 5 10 0x2b46329cb70a999d5ca135cb1916ab0aa364f2a52aaa28bb2b4e66c8fa52a7e5d))))))
(br 104
(k 4 11 0x10b5d254a5185511cc6d1e51d2a313)
(br 149
(br 162
(k 5 20 0x137653350a4e9416ce0c8e9f466ecd474fc7313f934cca147c22d2b73132e9147571473b)
(br 82
(k 2 3 0x66dd51d)
(br 79
(k 2 2 0x304d9)
(k 5 11 0x11f4ed494c58119b51304d91414aaea4298a45975b08b0ef66b5d26a4a956b2cf43653a73))))
(br 102
(k 2 2 0x106ab)
(br 107
(k 5 14 0x254a4ac553331ec2a5314a65e831fc54a2c9997494b047944c478a94a8f260b6473)
(br 142
(k 4 9 0x14fa288328e92a9295732a3334a473)
(br 96
(k 4 9 0x13f4ccd95ec591b4951d567)
(br 77
(br 168
(k 4 9 0x62c9faeca71d49faac79574a497655b64b7)
(k 5 12 0x2b53ad88b64fcd58b185694a4576929f933a29b268c94d8d7522c8f5193e4a626a92ba79))
(br 174
(k 0 0 0x0)
(br 108
(k 4 13 0x28a89ae6349619a93a56aa49f544811cc79)
(k 5 17 0x5152925254a755727e0ca89a82afd14a4cf53f47d3b55c995494e56a9432d57a29b479)))))))))))
(br 104
(k 3 6 0x11323a9da52a957559)
(br 159
(br 137
(br 171
(k 3 5 0xc75151f54d11)
(br 43
(k 4 8 0x3347d23c934bcc53055f)
(k 5 12 0xa32045c4a156a3e26552c71827d0a2bb25e732ce4d55a58952889829f0a354b341457647)))
(br 102
(br 170
(k 0 0 0x0)
(br 73
(k 0 0 0x0)
(k 5 14 0x52c445fe3eab0375594e1cc832faae3b87312b334da9e29cc64468e156a32bcaca2cec28e572f)))
(br 57
(k 4 9 0x31ca2a557753d57295554d567)
(br 167
(k 2 3 0x8f9dd67)
(br 136
(k 5 12 0x15d4d41572b4e98e95314a530b691b3652567d0c76cd5551)
(br 151
(k 4 8 0x126a759d4755d554d543)
(br 96
(k 2 2 0x27aa7)
(k 5 15 0x14b1b2a3a6653a96588f2c4a943a536aca964ae7ac5996bba8e9dcc4c2c7d5513a4f6533528b51))))))))
(br 151
(k 4 7 0x2a454d153b294cd4f511)
(br 137
(k 4 12 0x5dd452a51d504d74c4c14a56f57d3d)
(br 148
(k 3 7 0xa4afea93056931d11)
(br 154
(k 4 9 0x55cab5c53b524a15751128ed9)
(br 170
(k 0 0 0x0)
(br 157
(k 0 0 0x0)
(br 162
(k 1 1 0xd9)
(br 164
(k 0 0 0x0)
(br 98
(k 0 0 0x0)
(br 107
(k 2 3 0xa12acd9)
(br 142
(k 4 11 0x6096e5d9462a59ac719aab27d7324ccb)
(k 5 14 0xbaa6c4a9b229c53b1c4aaacb1adc3fdb4a92634f2059b2b27b67055ade627d29547))))))))))))))))),
(br 99
(br 137
(k 3 5 0xba8da9e9bd27)
(br 153
(br 92
(k 0 0 0x0)
(k 5 19 0xaba6c559546d1c48d2b55513d56a143593d2915ad906555a549d13a770ba8f13acd19aa113ebd))
(br 193
(br 189
(k 0 0 0x0)
(br 53
(k 0 0 0x0)
(br 74
(k 4 12 0xde8e8ff4326c7b4d527304a127d6b)
(k 5 17 0x22c9b284a186345b348f04493e48a922d8fe479424d9832148e862ad9a3d9744f))))
(br 161
(br 148
(k 2 2 0x1691825d)
(br 102
(k 4 6 0x8b2aa676caac39a9cb9)
(br 144
(br 168
(k 0 0 0x0)
(br 25
(k 3 3 0x2acaba2c6f)
(br 145
(k 0 0 0x0)
(br 96
(k 2 2 0x18c9b)
(br 57
(k 5 12 0x15c6ca92508ceb98ff5f1bcb941c6c942ab30f57)
(k 5 10 0x29222cbdaf8fe4298c2f7765341d571124a94e4d942ab))))))
(k 4 8 0xa491da0a62954952314c63))))
(br 157
(k 0 0 0x0)
(br 148
(k 0 0 0x0)
(br 163
(k 1 1 0x95)
(br 209
(k 0 0 0x0)
(br 217
(k 2 2 0x50531)
(br 49
(k 2 2 0x19b23)
(br 179
(k 3 4 0x304675dd45)
(br 135
(k 1 1 0x7b)
(br 183
(k 1 1 0x107)
(br 51
(k 1 1 0xab)
(br 205
(k 4 8 0x17155d5d8757d7741d6b)
(br 29
(k 2 2 0x2ac33)
(br 78
(k 0 0 0x0)
(br 41
(k 3 5 0x12b48e425667a73)
(k 5 12 0xc5d5d6b41c91d7c9523aa2844d454924495289540d07c3aa46c124e61eaa8b1421bd163593643)))))))))))))))))))
(br 94
(br 137
(k 4 11 0xb915a15b437ba4699a7a93c84812dd57)
(br 92
(k 5 22 0x15a53aaecead2a491e98afa92d0d234cc85122ab2844f0a739ac691bdca1cd47b61451)
(br 60
(k 4 8 0x47a7c6762c811169329d3d)
(br 123
(br 86
(k 4 11 0x313434a490a4d2751d6348c1b1a485)
(k 5 10 0xab2769348c4ae8a9f29c49a2c55a04b9df491ca427c95a9e8b43))
(br 148
(k 5 18 0xced152b4d549555715a55d1acd96f475545a941c60c7511)
(br 144
(br 85
(k 5 14 0x55e865091e8b1ac930ab3348d8b0ce4f10b99292c8a62539b2509129511e516469da8751)
(k 5 14 0x4f8c2928da50d1427a1475116810ee50a44a2e2c49adc27d25505164296e65a66ad10775))
(br 39
(k 3 3 0xa25467aab)
(br 64
(k 1 1 0x141)
(br 71
(k 3 6 0x16f2b53529cc12bb45)
(k 5 14 0x912829f2565bd3d59d1d526aa26a6a3649329c6d1ad3112b353188bc086ca57324f68aab27ac1))))))))))
(br 144
(br 85
(br 148
(k 2 2 0x61d11)
(br 168
(k 4 12 0x12b20442c8d3522d114c52524d3b1234315acd)
(br 186
(k 5 18 0x22d125d575310cc931ac67116752864aaab7d49442ab52311f8b0c64eefaf713eb10aab9)
(br 153
(k 0 0 0x0)
(br 136
(k 0 0 0x0)
(br 145
(k 0 0 0x0)
(br 79
(k 3 6 0xd923d992852710af7)
(br 66
(k 4 8 0x50c15516951ad573dd2724f07)
(k 5 12 0x3dc625576ca92939ee8b4944d284cb24aaa9624492abd89a8391e93)))))))))
(br 58
(k 3 4 0x3650329276b9)
(br 92
(k 5 13 0x5d44ce2222e7640a7cafc944fab4cd13eb155c22e76b728485)
(br 148
(k 5 13 0x13b3648b3144754f29c9dbdd0f49d16aa8fead14ecb266772769998311)
(br 64
(k 4 8 0xa715a9b276b7244d9284c50bab1)
(br 91
(k 1 1 0x9b)
(br 98
(k 0 0 0x0)
(br 197
(k 2 2 0x1968f)
(br 88
(k 3 5 0x489366c9429f)
(k 5 15 0x23c654ec2ae93365835c4a12268a4ec85224794fa6a34ab429d3ecb08b27e8a6d13e77))))))))))
(br 164
(br 148
(k 4 9 0x589372b2ac9d1b49344567)
(br 71
(k 0 0 0x0)
(k 5 24 0xbaab2215b23485e9989ac0a4a445624693a3f8ee5094eb58b16098a5156e9e8f2116f72c5732b)))
(br 197
(k 3 5 0x1334f4b756545)
(br 92
(k 5 13 0x949069f13151d335955595c451323d575048519aab)
(br 148
(k 5 13 0x143262a28b19a87b9ce8691a7c8323c9332cab1694fa7513)
(br 136
(k 5 17 0x28f2b4eeea419162573b51ec6ab314b724c45cf4673047948c77)
(br 172
(k 4 11 0x1ee5d5432c5b23b96f2b19c7954541)
(br 183
(k 3 7 0x70e769555d8359cf7)
(br 149
(k 4 10 0x4ed9a7b933bacc47b55d2361599)
(k 5 12 0x2b420471334ad41e82ab1453b14333627e8747be9ee8795a89a4e3aaff31))))))))))))
  ⟩

private theorem certificate :
  ClosedState 0 238 (0x202000c010000000000000000000000000, 0x54d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x2000c010002000000000000000000000, 0x120124d20b0480080000000000000000000000) ∧
  ClosedState 0 238 (0x1002000c010080000000000000000000000, 0x24d20b0480000000000000000000000000) ∧
  ClosedState 0 238 (0x602000c010000000000000000000000000, 0x4d20b0480000000000000000000000000) := by
  rcases cert0 with ⟨s16, s7, s14, s3⟩
  rcases cert1 with ⟨s6, s8, s11, s5⟩
  rcases cert2 with ⟨s15, s12, s10, s13, s2⟩
  rcases cert3 with ⟨s4, s9, s0, s1⟩
  exact ⟨
(br 128
s0
(br 138
(br 107
s1
(br 102
s2
(br 92
s3
s4)))
(br 136
s5
(br 142
(br 144
s6
s7)
s8)))),
(br 163
s9
(br 175
s10
(br 181
s11
s12))),
(br 132
s13
(br 138
s14
s15)),
s16
  ⟩
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro c hr hb s hm fr fb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact conclude certificate.1 hr hb fr fb
  · exact conclude certificate.2.1 hr hb fr fb
  · exact conclude certificate.2.2.1 hr hb fr fb
  · exact conclude certificate.2.2.2 hr hb fr fb

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1.result

import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H1_R9

/-! Lane-parallel branching certificate for a deep `Green14.W(3,15)` cell-cube leaf.
The checker framework is adapted from the merged `Green14` lane-parallel certificate by
Michael Siebert; the branching certificate and bridge for this reduction leaf are generated
from a complete finite propagation tree. -/

namespace OMA.CellHier6a4157f8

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


def rootR : Nat := 0xa000100000000000000000000000000
def rootB : Nat := 0x22a262220000000000000000000000

lemma r_bits : ∀ x : Fin 216, Bit rootR x.val → x.val = 104 ∨ x.val = 123 ∨ x.val = 121 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 216, Bit rootB x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 117 ∨ x.val = 105 ∨ x.val = 93 ∨ x.val = 111 ∨ x.val = 97 ∨ x.val = 109 ∨ x.val = 101 ∨ x.val = 89 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell : ClosedState 216 (rootR, rootB) :=
(br 95
(br 77
(br 78
(br 82
(br 124
(k 8 5 13 0x5748486ecfeba930f149cc4204fe6b8d74693b6ece46289db54e751a1e316324c5bb3d0c24ee361d43a60689ac43a986ba06f81a8c41903afb76721465ac0c5ab9e1253c40e62a18932064993e7f172368995b169a7a87399588dc0c9327cede3251e21aaf12da224649ca0c3f8c2f14993f29c1fe732b73cd428e06164848fa0df2344c0daa11e3e985ce20295c0cd7062947a78712599e56e746871051a04e62055f30b9c9b95f918834c62f036e8e93751122e9592b30b9c23cb238af44086bb14dd3081fd267524c0e3345047cae1a27243656a303e96c9e959c5ba103a1c2daa05ec0e872514326848d47388bddc4892ed0e4ad58483e984812161e35b8b94549b56622070b2561864b0d1014491f07f49abf2538af5af2d)
(br 115
(k 8 5 12 0x10d21b1f26e1bb4d44673191113c67e28e81c34bd9cc94564e58c9434e48ddec9cc5c2327395d1e1a21475256a388da6c960211e468a742c36234512b9292b4b5e228a2367278c949694d9287f1bdd3218186b0f19a8a2cd6571f808b91013fd6496a3c22436a3eb32111a3c5132511f788478df0310b2d1d28d90d9442862cae7217c16cba519be066186cec566324ede251c5d10b6510b45868378893f9741e3252899d8a18a7f0fe1ccde5505f1fe721472325af137a062f1308144c466b33d22e2031778cd57a14e38c849182366a6b8bc04a1c4daa2434d44c10a5f9ac5e1a4fc3f8ce224812d83f9b57a246e94983a4db0b2ca5397b4337c0e4b09)
(br 106
(k 8 5 12 0x175130e285a272122644e76631253a49e4ae021259d90ae91d2f1858ed1db5d3c4248b33989a4c45e723a6424fc90bb44e512f18993b08d22f5f9c8a378a26031f0a7cee72018c8e8ae91174088d9e24b0b6ff44ce64a11b4189da869ee24e2e990890bc491a0278c949b8f146cbb3b94c0c4e503449039482764b05b25a8e26206722273b94a25e32d25678851146590d64d46848e6b2b44d9e1e32508595943898789fe4b65092d549244cb3314982cc049ba2e4ae474508151896204a33788114d7fd0cc52687149c960616c5661645e6b552864d0b6c50f19881fe768962c4c629432873f28685e0ca193b4dd4385cacb6037d0e567149c965b09)
(br 133
(k 8 5 13 0x1e27544c78b7474a12632566e8b9768ed214f1748dd1ba485db2b212465d290a1474bc409c4c632e92d8e9789fc90a4a46499a15ba4cc6d7693eca931e235c76bc6721d222e6d76ce64a1d2f144c86b5e42496120d738a3c6b9fc28f3947a260db396b94484a26818caf450d2992a1a4c44966690d9ddb11119748989399bb5e1a44488cc52176919485ba1bd3b11a23519748a376ce46ec841266fa1c264b0312978842c362621424e9b199884e4a981c942a6432b0851464297e320ce5b44cc442946a1c4dda24b592725664b2b0da99bb5af2d)
(k 8 5 12 0x24a28ce4519cb1106f86859768e522e4b2626fa1ca49f86709e6f86894c85197286ec0451c346bc650906f8691972ca6061132fcdc81ca5190a389a1a8988934288519984d378710ba3d2f83a5dac108c9b4b220dd25d27a4c288184d6372784190d3a4e64f679333fc1bbb4b94241c43396666e931a141fcba09e5d3187298c31a5c398869ae4f419743e887b94c6672680bb0d8c9b480d7c8b9728c881729257498c3956a2e5ba3749ba53258c85d172dd1ba3a64b1931c0cae881aa9da24ae95a8ed8cc443882ecee1a4a492c65ba24a8ba231976cb4b6184591fc7d0e5278afb94e63f97413b2c9172d8de662f8728e45f1ca6d3f9c526b1)))))
(br 94
(br 124
(k 8 5 14 0x4248f88962846c8e12465aefd2323f48dbc68235e730d0fe6a9ae1fd1978a133d112143392731b216d74897228623e7eb511a910da25747508399b646d7206308448ff03af87f0aecdeb291c0cdae784c942474392917254a6923256a812e453684bc0ca7250714aac5af2d2264e4e98686bc365a0d7ad9bc9325a49ced110e762c4c40d731b09e9bdcf17928a30fe8ba3697287591d222686dc43a61a1d30d44e8f6f3986739c27a59469d2a39c91b819bc40d1e46d414b4e293958d73a4fd2e21bd121bce7431ae74d7c448a346b164624491c0ce925691b5e3345)
(br 132
(k 8 5 13 0x46ab258cb442962085accb67a28f3316596d3e1b6d25a5361a85a9c3085cca34093b2474dcd9b4518a36290a614687f0c2810fe0d4c26d5888985c945890b2c53790881256cf8c90307f58d1c40a5c204fe0c32b3787f28e7358b3e4a53437cd42725192d9451c8192ac646d71d24ee4a16b2d1023994d818730b7cdeb30336c942162e18473214af35449350c72514313678398a340cd489a86184a29cc359378cc0e4a6d91b9c90a463f4469465ecc5adcd453e6b172769a9359bc860248c2249ca36461cc4498c156f224489ac9be5ac589846c8c37a420db6d0a239b14a1cee47451e2574224d6c591cd4359ae5c485248be48c37b3ca7628891ae974acb6560da7f19e11b0336a449691a1ac8d818e953a246b8a297ba19ae51b48e91d2a346891c0c4a9274396a064ad5)
(k 8 5 12 0x205238cac42f99e4343aa720ea8f2068b25588436772119e539551ae9095c8dfa47c5980828cac9cc051207a5ac6c3683da2ce4a2c85d2d521a808fd434922168fbf50d20646c05121bc1459cc0e46206752052e25b0d42d9f25748ed12624b01469b40ce413a90297256768a294595c950d58b3e32d719e28c8d368cf2486d11a234dac5809e24ad237390d48490a441b547405ab3912e2865621b017389fbf5ab59448f12b24d496c9542ed8cc4c47a3e47e421148508f3791b39b3e1a42c3881b4cf9c9c64a33cea8f27243c2ea5545a0a25dab9)))
(br 88
(br 152
(k 8 5 12 0xed079769d3253e5191aaa6bf4a0879505da12f41729390f2ed07d2bbfc1f4ae8f6ec0c6e83a64abec25aa21b031d2551d2d5ac84798c8990b95874c96064b1d24a985db2d06714c5f769032ae12e2fba6aa3d19e7972c447686324a18ccf3972891bf5296aa842e5da0fea08d41a8fe17d72ed0e67c9336ea3c59cbee992892974b6a4703046ce45c9cc2cbf4ba5f0f2dd72874c2c36c240f4be6ece41fa5f729cdaa93)
(br 132
(k 7 5 9 0x11a6d06d18c8d74a5c7c87c9fcaa0da3191ae94bc94739ae25e06266791a8739cc970e73c8d6ca11a975ac34fd1d24e5031a83ea4c6bce44a66e3a65b032584f39c24cfd39da6460c61fc96d0c97034b8479e4812263f91339b9d9ed5)
(br 162
(k 8 5 12 0x47a5c74bb4769aa811021c4769fc86886ba6be8ca052e204155fb230ff388f2355029726c7c1f24699e1a91886cacb18e7231ba6aa0626e722647d0dae8ed3a428851928e92f91e739188f1fe23e76791193c88f38ae5ba1f4898fd9c9c4e97ca4c9288fc0440c34495da0ce8374c8cda103013a41731f3a64aed1d240959a6c3474a1b194b89cc3447c648da428c891cad4192ae5ba08f92b75f30308f8687922f6933c7fc4dca05b5ca5dda40cbdb3dd311)
(br 92
(k 6 5 8 0x11f2124325090c8dce4843991938a4c90c0e4add037523819273992bb40eadd0f2978689710699c348fbf67225e5211e4ab9c226716ea4e42e5)
(k 8 5 13 0x12d445290ea18c768ae7f33c343a86d3fa84499023b433b94d52c88125e3e3b4d550850b947eb546a9cb2924aa922e50c648359139738ed354b2354ed1aa76d063e355425505b4a84a96c7ca4cfe0a19cbf5aa1cedd3e53f1f250cacce7d159958ed1ca3b63e4794374c960622ee939488bf43a5aa16dda465fa551aa143217689cc95217288fc5dfb592b872cac6a8e5102a19589cc9511102a18b95ed23947693906d72d664b031217684bce5fa0ce8d2b28192a843e8a22f8ed3f42d5d2729fa5d27a4e460f249502e510d394b6a16791917c51e73170869f51e4f125869258cc0dbaff05649f238191f40c9774923404979684e65a4bc0d0b12325c05aa4850b768b50ea9733c3a9f61ad7)))))
(br 106
(br 73
(k 6 5 9 0x2021f5f31324210137a361303212609137c82cbe45d48bc43f50b989031f2859fe42e625b9b885cc4cf26278be64a3e47cb047cce44fca660bc626a1)
(k 8 5 14 0x24292c2c42c4c03990a579fc7e02076a18589cc04f92da7c8f92692c808f9509be0640c3f67242a9c4846333a85fe224f91179cd148f89131602e70a32c8a394a143f672948319cdf2a1898519644a5da48c28a72897e8fd0c6737ca866218c6f2466b0d69712b91a8c0d7238185929c9ae701acb231cacba53a16128d2061f3170c735899130d68988bbc6172d216620e7231d32512b3991367a148ba8a4cd232547cc2e4b031314d4e63a4c62172535cb61244c80c7c789097390b17074c9613033f8368957cc7c2c8d619f35739230d72581c241e2f98986b96cc4de24b133e48524645d3508350ce72384b9d4e08989cc4272ff74939ac8f11ff3998c94859173c6263c442e724ade2a398be54281))
(k 8 5 14 0x464dd21a6e8ada26224e5f2550e61ce2e910da6e89599ca37cd142d488cfc48be61a46481be5bab91d29291740c81cfc8bbe61b091f2508175e2b58488c91946b743752211f0d11edd2dbe57240d132072511a5f0fd9885147c8cc124a174be4a4a293314181d14d7256e9821e299a16504eadd0469ccfd2f974c198ae5da931da10678c95f23b4f95081cc8b0d1f2e90f99aa4a6f092bb4e52dc44445134d4ae3761685226e708ca633578898c45ca76818d0ac53b44666273b966e31442bb49ab96262872b25d0914628de26f09ca8e567f8f942e628498e4aa140945085a2c44dd0e6ed0fe44dcea91ce10a0ff3147c45ca0c6972624ce568576a84ea2268495c3a45998a1263212e711e2784f7683c93cff3f50a435ceb921239662184da1cb2b1d2629da6137a851acf)))))
(br 84
(br 82
(br 150
(br 134
(k 7 5 12 0x55d0935c4d6a31304e5ca83959290d2739fe273b1254eeca0c6854f93f23d6251c9d90b296e813f139dd648093305445cf2113fab86e9064927e6f25642b3c561fc9290add3d90910ad704f249a53e0e581df5624ac849fc46e624910398d44818d240d333b73cdc28cde08598cdc42b5efb0b)
(k 8 5 13 0x253190e72c5cb114144ad31262dd3487d214419a53e13e51ce22e9341fc8a695884151990a7d030c58c90590cadce1ba7b22e44d2141656e71ca20cd29f8d91f3b5092371309f89835b76033b949cc42616256630ce9f428405ba7b1117292b20695cedda4653b202996e914d227cdd10145cfee14244860220a7395cedce8f125829122026bb28629ec62a2e27f139ba424cc4c4c589cfc37c0c988989ce4b1715d94d21a53e14d989fc2874d4ecff131013f82499c5d44c141fcd246d9ec57393b44ca1828d075995df616f1))
(br 134
(br 115
(k 7 5 11 0x1212c73120a2e4da5ad442e6627507b30a8c20e620eaf1414da185461ba9f0c32b909cc1d4ce46d21424479066ecc4df0314d11e339b6564de1207d3acdc51a427b22e5e5518dd5c62a422e4db2b98c6419f2b9a86d20a404f66920a9b9864208539d64a3d344de9b394d51789947848f127f37067248519b4a28329a51e5618485be885a8b76627f)
(k 8 5 15 0x22444a7c35d6a27e33112521fd320e6dd3d9054a482ccc829fc4aeca1cd3f37146124fa15d92bc4b13f85ab741fe6ee53dd34564dc5c9bb311332867b78a13251ae57532424395ba7399ca6c626e7f20ca6bc423d5978b5c4f84f09e6b16a613db764255c3c6267d26e7b04b368722267dab9374045ac4cf7638f8899f47b0b58d95d106e5ab8b50832d53ee59b90516ad7908ae226908933836974fe26267318b51b4de0ba7f0da670da4786d4b98d621216e9f483095cfc565de9e7f07db198c3e8dd092e51acfe1f4399fec6859bcd3030da0d4ce28cd62af6305cc85e243c7f6ed959e1466d0da89b3e164ad012247f11219cea1e3134dcfee52262242e85d249fc57113d88c9bae50e7110e6889442d4f1b1c4d3e85))
(br 110
(k 7 5 13 0x416620f4f13965212b059096a7b13739442d9ef194861909f43e87d4782372124b2982924f69710f2033347833e52f141492730894f85d19c2e8898cf2972a24788497f9acf605d18c41652e53da24495e28d8cf809ae768508f808989cc30ae44ae631b8c84c6a31311f012569b93798c1642e711e494318df219d86f7f846d0b2ed44349ac349ca484999a60a6123631ac66303)
(k 8 5 12 0x1a474c7c95a33050e78c91f39de21e29ba27192260d24fc4e3e889294dc8892b73c4e335d728830954ae76466da690f198921426bae7829f439e0239de21d46947c3f963030d210985b850a5d23e236f13a4dac59291316a7489bad66711728b9151309a446e762335798a124251b242f13e8f1207092a28f9e33136b9e0b4d2325c8ff1c43ea7e3e4951324b3322e7f0e692a1e4866e4647fc843fe432599c7c929674ae521cc92a3c4951e3d12b94c1489895c2c67d96c22867b92bc6433b3481b4d32512137bfc948789a642749391e32192cee062767b2269f23282ca44f87f9ba3c2a3258290f8cbfc4ccd619f3b27689d364223f05949512074d92bc50aed))))
(br 88
(br 110
(k 7 5 11 0x38446e4731246708e598c3c8da1a4356b250fa3fc7296b0d3d91e13192c34ff1c48f4b88319e419b4e73b119a18493961a23dc23943e92b3fc1662e71ca3964619c1f4da20c714b83e984e53995dff03)
(k 8 5 12 0x12946c84c448d9fefd11f21238636236692ed364a485fa35c80b843d87b27cce222890fe1ecfae12bc6c4b9ce8f96847c0c73d1c4ba2711047c0c42512e725834a5d1388d361ab50a6c04da1fc6d0cf47c265a20c174888792ecdcfecf2261a4b5d207f67c348d92d8285d0da690fe44e8e226235786cc5cec508d9a41e4d33188873236c538446d2b319691f28225b138889527c919672669f88c6c8fbfe62697e89bd0423e6ecf22444ad440d2e03bb185914e6e7b349d61ae506d21e43c7d2b8e2891ae970e527ce61b492c8606ff12f0d2689523d0d0f63687d47919494a88b6a6525a4c15ff230d70f6ff4aa5cd2ed))
(br 76
(k 8 5 13 0x404ff1b427e6b67b5c33e821b44ae82d72b8889d5fe3c60a9509f8d8999418dc448c89f8d898c6c3f8df3788b3dfa0573fcdc4d6368300eb419b9fcd24049b9fd0acf8692d748444fe4459f2d1111fe622573767c35cec51258996913e216664f7f8c54787895c3490a12cceff6087f0d644c4b6272b3d93e852264dd133f93b4a4f13fc9e6967bb4256ba488da41494a56d24959e1db2526295969254144aa0b318192925305738ff0c611c6b6786793e4633dfe491fe1c32d1c27f7686b262769fd9e4348287897653315195d0add)
(br 79
(k 8 5 14 0xfa3d33912e52624063618d123f4425d27b5a886833a2662851fe16b3b899f43e87d4487d0facf399d427f313e8d61ccea6088d9f473679a5ca19e8dcc49985398c354d092434fd33a24464b5899f43e94d448550f67d399d4479ca33cfa30424b9cce2caa6c3426cb4899424c467c6daefd399a58b1111b1ae5a0d625b319b9f5ca1f442c04399d5fa444134fa7eb9512215016eb844dcce1fa3ea1a891fa869d43ea1aff4283e8c186bfc3e8673acc4d24ec48cad0933c3e8ea849094499dce39c43dca4a646252e57fa15bb050a1448731d48962839c447f8f6829a489a84fa55c4f139495fae510d67b5c4499e1eccf20937434ab133850aed)
(k 7 5 11 0xa121a85041a8b7451a56e74240dd406ae4f42bfc1fd8a7487f98a1fd359493c89b9c4a51ba681ca543b9b899c95fe26e6326f3f899a5cb1121a9287d50892a1a9093d0a4b45261e850fea110a14fa8d052d95cee26ed07f628466ba7d24a1fc3fcce6f0d7283dc4c3590b311193e8d21fd0ad77e92b14242cc41ce62e78280e297a098c1748599cadda75)))))
(br 90
(br 120
(br 94
(k 7 5 9 0x11b47cdd20a868ec86ba4f92428f9ba4f49ecd5d210a9711e1c66a4ad3e1f4d2dd8cbfcaea4213d8cc8686165acc85aa2447d076519fc8da1451a8af986c4c8685d12a489ec7d202a39a825e7b358c94922e9ab565709)
(br 82
(br 148
(k 7 5 10 0xa11a4d50d7509454fe065463e354f944cb79dc9485a2e8993f8286ac0d7f2169fa32830ba7ccdc47dcb13ae9f489913226d50ba1ac9b654991b06bddcbb2542c95a4ad581d348d9438988505d3496ca1c4d2607b929842427b448c2850ba428176570b44cb644c4f4b9a676dd)
(k 8 5 12 0x4fd171779dc1473be42767b4495727ce7a8d36564ec448e75c8e749c163f0d034a260a435650e23750ab9ac8749730d21b13594216dd959330fe6b8e61a89a269b210dda28dd9990d859377c8dd40c2369340dbb37a6c6435e1a13f1ab4581b762e2e4279373dbe4575457cc341edf2dd9d9434251324274a124146e9ecd544cec449090db432cf3bb286b8d7652e8369fc896ac0c339092688f3a5092e8849753e11eb92a226c24dae7a6c94496763a509739172372b1d27cc7d193e823cb71911b4484acb70b43cd33b6e91b0d2e71ae3a9136903f934d244a8c305f22329f6b9861b35))
(k 7 5 12 0x84a243e87d2ebe4495f2416127f08dc0c4b9a69a1a5ba37626245098280e7a6c9513137cadc1f69a1f5ba24c6b9214969a6921267093284852eb060a11f2514526a5b3ac347d2260ea5b9db75f29f089425ce243135091b1379ec7c42c050903fa86ba8dc4eb20a33ec266a2249ec7c74a1425e7aa17f8c1374898dd359f53e4846e834c6d125b24b0923eae8a127c7f8dc4d26d5)))
(br 129
(br 106
(br 132
(k 7 5 10 0x1212770107d9f8bd908ab871b2db68a276a50932367f2396cac3e8afcecd62e52d0a6a25272923c3434835975261b491ac4f212e49a0c175d2536527f528368dea528a4053bafc8c48cf21746d82a4d1a23423e5a528a68e9afc8cff468a191e6d2466b5edfca19fe4995957e1650c259fe6d1fe8da691d1325)
(k 8 5 12 0xaf95d2ec949587f1068992be492a8b0121a4dd2524a6b1fe17290fe3a6be4a65b210964acc6202851064050d31a254a060cfe0a42d2135a145051f86a42449ba79101202a5b48891d5ba079609416edeca09413764291868a53768a5b49ae460886a243aa5c1f4da46d12bd25901095da40da692ba3653051019d8e92bd7e464b4869f4892428092d86ddc35a421632125b29868898098d4a23e86a0291a249293d86a02a524692a34ded708da252392846da5450ea47d6944c14a684b9d4b1ae8b98fa4b0da088fae45c933b4c349e89e8e2973aba642ff))
(br 82
(k 8 5 13 0x44c845145d9b90b9ec649db9c888838cb94908750fa58bfe32dd27a1f58224311ac8753fd09a6853e23331099585cc16433b1729ea77590a79e9212f319958afc86674dbdc34449636b87f9c4434dd99a3d621732107f9dd7c436125c9b5ce1bc4993c51c341d42fa4d0a43506490be435bab93483a6771b232ff202b910b8c93b162ff74d7473c24bb2523228c51c445660a852124662249868b74650947cb420c44dc64a0b63f8dee725a16e4a749b51e0db25047a247592b7572f911e5394d7f8b13e68a11aff4661a0b64f6ae9990520a5b25e86ff0c1446873b72827eb1419257725a4784ecc24ba35fe63216808830833491b252e84f969bdaf29)
(k 8 5 11 0xf93744fd4382c241ae464a4e947a1a8d13f4048f435ce25c4cd2f110d214d2e8d22294838ca482c8c9e07194a3438a76754bb95feb7091c0436c95ce1cf4d8686f22257080c451237a3c88888c05130d6b823cea9710946a2429d2e224971454b897449a45d92ba44b83692e7534b75febd24a8093f23e1a23c2772d2b9011c51e8988841c151923c47a5e461066d10689232dd11e14523e4b196e96c6e85ba0cda4845b1ca6ea3cea374e2977f87f20ad728a08da2c8c9792bfc1f25d3c89738a3c46c3612b1)))
(br 75
(br 106
(k 8 5 15 0x2e41f24d92a34928c62b26947c2d2b1027a349a6ba489f869524c763948a2a5a6344c8dae23c2e6031f0ea5cc85ff0512917afd6b8449d2bd29a3a4f71f7fc6c428850da9686b1b68f2907d2d942f925609b934da4b3d9a54a106e923f2903d9a48925b259592c809623a846cd512636b93b4845cc7c48676999334851fbd98c404a0ae63e112c14dc5657b6911fa0d36a23a4b93f6432b7fc348f8bd2421a9432526a494e53f54591c7c4b5f22e60381708bd0a8a428d31ae42f4b68d820cb751868bd24a2f67a7590ba5ff172862251a4a446c9451cde1a234958519ee1b3b4294311a58d13250246d30d1f6421fc489ee4b370632154e072405226b117b193331a251b235e93748c5891a4953b3d8a1c96473f45c112fd1237e9379a95d1a2345bb7cae5b09)
(br 94
(k 8 5 12 0x28f0544c80a4b1707b03ed15f3136e8889ec84c9484c05ae2bc34369fa1fc319d5c2224124c6751126d06d2427c9178c9d5c24643d87558d1dae2992812e7e4ccc7470f62c4c624b638fa362c6751b51b8bb86020fa928752c632e16ea3c748e93e88d1d269448752343a933434be4cc6e8ea5b2ba146e901908da8f8b8426ea3699c21632dd0449a409289259b54792ba65615c90a141d2691d26142d944450938447e42e999a34c6ff)
(br 88
(k 7 5 9 0x35d170919a496a8652496125711f1a4f647cd7908dd284469fb1f9584491f70bf4dd8bbfc15c1e98ce21c2fd50a3c728ff2a284a94f64a48911e4954a5b9687fb5c7fa26e58f874b954215caaca447a24e9089249378cb5e230d)
(k 8 5 12 0x1170e99693b92a372307127c4488ae4444aac84fd318578bbfc4b47ec7e2e2e4e9318749c49ba032d46c4b5d28f14eb9888e92229098c8dc5c84bf5fe850832022ca1442d05c2212897c91f13b3ec450922e385f31b1137cc341f63e2148b9f45069a8988bfcd246c47dfee94692528a9dca44963e88ba434b7513059232a13191146c4650a514498bbfcd24947d0d2dd292fda0b84eab720a6e8dd2228520e1a376ca20d722525096427a6613e3261256134e26e8e90e305376d28d86eca48dc44419296e91174dde1a4904792a3cf610a216326109e13c70c04b204731c64c28f2e51a11e50c94e92529292596b75f2a5))))
(br 66
(br 106
(k 8 5 13 0x35e7aa511b14ea59ebfc1c2792685f9188dc4cff24c89a8d125648d912d709f8dc4e5a0d3130f35911b44dbab990bf448e5aa0869182b9909291f4919833dae8a3112b91f448e927f81a526c15ccf63f052ba3c83ca343ca8a4d5c27b112a55194506d3051b5d3f57222f1b2a28ba3c8db5e7b011014491b898a6c6d267f9593a529529214fc34a27294693f25a1a45f3f8dd4b4d6a55181bb332669135890aa329348691418db744a6ba44c8ec12da4c28f51948949a642a55cc3413486921809639485f1e49b47415264ad4d2564a60323359052566b338436577121a44e9b295c88094b21035cb54a9fcac1b4574487b6bc8c45c89cfc5d3d9012026b5290522e6b91e054709)
(br 92
(k 6 5 8 0xd30d37429261484478d650cb7196eb84404da7e86d73a3480a164850b28aa883b2424fabc65ba2032b082a1a5f958cdcea5)
(br 134
(k 7 5 12 0x2f5292568da248bc243a93ed71ce1ec9f6bcfc315aec10a35eb742a28d10fbbc94468859124f1fe761248988a0e8e20c8ca3441a5b0b27c3083a9a4611d84193c927b6b9191ff291292491985a8dba2244968ee90da44c4c35c25cea5)
(br 127
(k 7 5 12 0x13e5f06bcd69a534fd416427b1060f6d727a9aba6ba1127b2422431995a4e8e1128382e4c6e9d23843a50992a9494b768e82ccc908ae0a53d8af5117aa6a0b219593d375054f891a57211233753e53bd9114a4e9060ba51a88d1d059985e88da0cac1ee3217aabc8dd29f8d99c4158246c8c9198dc9505075749a54a40434c6470c6dba5b)
(k 8 5 13 0x2dc9458e46a6869968696e851ac6a690196c8c80b768e21f3f0d250c8c8ca032d0d63aa02ddaeb847e91791895985ba4ac3f511a6af434a7dae1416ecac16f4195d744992d52895addba27c386334d14addae96c931b2362f68a415216b8790f2c5848bd2dc80a4c11b252324a65b0170846dbe132336893080c44c639e12bd449112524ae132d2330503193f2d8c89f39e0a1fe13371ae0a33693f19708a2cf442d334febb29225d24ce1325035a372d2c83aa7dae425cf0152828c5b986323cb85ba8f)))))
(br 174
(br 39
(br 92
(k 5 5 7 0xd5444950d5374f29322224d06a51053e486a0b210db2934893445c28d)
(br 106
(k 7 5 10 0x29452cf44356211e6d52cb4948e944c94a270d258386532146894c3505375133e8dd1f3250c186bfc7c90d4967a43603133ca4c749f2415213eaf46b87b3e8f91594ee572107f498f93c8f946c961654525092c8526ff0fe3e87d3dcee1a4952124247e933d10d36ca490a9c1ee1a9b9fe2669)
(k 8 5 12 0x2340d323828f6b10d6969334ee1e11b2d2c63a4ba93858499ee22e1111929ba2941c54a1238cc150136af5ae4dc92c2c24ae909f9bc66c6bd1190fa4de5b298596c2dc45c28f242242d78281ecd27d1291a5828d2942360a7294ab18f83ea7c2353ec126611ae18ca9472a4ab1888e92348c892c65bab15e90546499ddc8c91f99cdc88a3274c843e96c4783ec65ba749b42e9112cb19708e5918e5608fd24a49563196e9e526ff14d269f24944469ad7589131f29f276137a69edaeb13e8b1b0460ba4a6879608d2d74682c5fe930b6d722644d2d2d88f394e9498b144e227d2224cc88c65ae232e949a34158fe4ec36a4cf61261adba4ae267d249a54b0d)))
(k 8 5 12 0x3dc149f07b6b9117489dc3c3ec468ee10dd958751f53e27cc16b8294ce494dd9482c58b13a6cac3e5061f2899f4ce9f24c6c6e8b10da0de6d2da95ae0b18dcac8592346e22e727e9ba36296565b70a3c948936e88d252dd09f3dbe5ce13e7d16227cfb292484f9ecc16b93f28c6eca427e4a495baf903fc95f236c4c51e5211199ca64ad752c342c5ae1f460962793484698c1f5c29f0e1318a5909a6223a57a27c7d11e23cfa126e18ca9443652287658cb74b6ff11f4a8794982d9f273a3d4ab9))
(k 8 5 14 0x10f2232354428d1b2d374d7051c447c9bb0f70d1c6e8a51faa114b116b91114aa310bb1a4c888f2174793596dc28f15f529ba0b12a84528f215097b2b2462aa7c5624b2112134cf45e91f0fabd9e8bd4441a5cb21496765509395d1c7e9ba4645eba45eb74aa1ba93a381268d92a945eb74277b278b6ff1c27c84648f6eb843abe5260e736a3c24af96ea254ab90a526abd17a8d25a729296eac4899254b47ecd5c2f9958295ff35047a6ae17ccdc1466a7c94c478fd608911e5f25b4fc6c46d26237110f244d1ac10315518dc4dcef94f94d35c4fcec259113d9fe35c9f47588e91ce15e7e890f6dd06fa294573be57a1468d1ba7d1f24fc9f92c63448493e93f518f91f27d6085189e4913e2b3dd7c6083dceec618292ca5ae0f73f739b54b0d))))))
(br 96
(br 106
(br 129
(k 8 5 12 0x13d082d667b2304ee9a578092982a3447e7a86a044ae46435030920a2d29ccde1a1f4f91265052918d1b056ba843fd0a4046ec147fc3512434485fe6b08e3fe1a3fc21aff90a5cd663212243052430d7f9297695d1a13d8fd05092828dc35024f4829a446a441ad221231b80834c3642790d6404953c890b74a0a120699095e770d4296c84a360f99ec163e0ae5d10b0910a949161a404215230d21b09909cd26b921286a7a102435214293c42a5c4092148eee4b1bcd61bc485092c872a3ef13e91a4f08a42484909949b446c849e8521211a9e9ae028f8a18691b909cd26a5)
(br 80
(k 7 5 11 0x2524a4979bc34b6a161e33d4844b88942cde0a0855649f9bc163ed720a4164226e25e42fd8f84b88fa26733786bfc42dda505fa42c3c6170512efd2168d842a650b95c34be3f4769fb1f2728d897949391dc366f3114998848a7cb62428d1f6ba26a7cbf43e87ed75272191898a530d02626776a64ae264ff214293d26e3166af925226a5b628c54a5479bc367207d13f1b9eca5e313)
(br 143
(k 8 5 13 0x8124c7ed9c4a90d40c5c4151212a4a489989cc82a45264c47893182a250ae5242788f13f50598cf4a09177881b60a891ad0222486a0a810de8d0a740a5c898fa7687d4cbc4d221a574ac436771326a8c80840677292883584f1acdb2913736be51a253133b5e2a527a4c53e09893d1a5167b05139a7c36ce262bd9395148686946c85264f0f24150d21b0139a7e767c90521b3914d86a0b213e6863e42428da6c044286d949fe596764ee6e2654f0b610a67267772e846c86f6ffa0c36a2126792628b8898289592b49cc6467309a4aa5dfab9)
(br 66
(k 8 5 13 0x3c491c1482c3486890c36821fde31320a1273186886a43310fe7b2cb9486886ca5212f84c9ca94c4c469559ec04898ff6793746c3495a1a0e2932464ce566b46c26ae3c4aace478a649baaa3b5e32921a556569884d069809ad1b099da9449891a433102ed765242e62266432b82820a4d46cae1220b2b0acdee424f6a21b51b9dd56024cc16e66246a32b11a136a3210b614131a9f299984f08a7310509e8d1b6525748951504a8a64a52ca3c9ba5355d82845a0a4e433b2362965644c9486ea83318d879226129a6424f1299087316eda17531a89511b882acb2920b3107aa3d44bf2b4984c6f71322644e7e3b45cae19f2b45c416568bdec486831331d5e1ab9)
(k 8 5 13 0xa56794e6d14a7f01e98cda0da8129c46a949e144fe22626290c351ab92b9cc1fe27c8431a8d1a40446c2428d1b0d52a5c8987f3d87f3b47d4c898c6c94929316631352bc42361a27b018d895908fe204848ed89a1aa536848cde5d1f43e90d2ec6c40636909e443486cc6d2728aa9654a6d06f8688d974f25554a5b1fe724ad371014c6364c62646c3b663133fa95e20e33d105919318d9bc988e53790d1fa5061a486732b489b44249e2048e11c811fa8998a54809018d8694690105936c4e464043ec4de2a52569892b908909237ecae12404aaa664c6932b8d93b0769667731898692942047a3c929504b65d2422944c6428d95d9415cba1e4921e42b96c8d488912cf1b99834a36433b86ae4e693)))))
(br 82
(br 118
(k 8 5 13 0x28a1333713e46ae63f3113b3d8935c9457488598b2b13e4dd1b1f9c899899abae45c8992e676f10d25cc5c5089978c4e630d08bc7cd240e6e2644ccdd0221699868a713e27eaa8121e8d5cc44b1a1a204f1b39339580e69398bc62e127430f1a6905a1cc455d4398cee0626e98c34bdc4c89c451f1058684c5e37b8991388a3e0ecf19dddcf64ad31133869034ace76d1334b86b368ceb90da18e1f1306781a1e89898d9c99cad03c4cdd1a514389065b2666709e434b643dd2854fca4368d244e6e1267b10d19d1a19d0a3b7f86d234b496481ba41ae524a4da47c499fe0a4143fa841fd42414b4a84f7299b9a4e721)
(br 114
(k 8 5 11 0x444a6c844c430c15730d21a0c2b982cf443de240e56555055c89329af189ca44dd0d5094d2630d78d949d8a13c626284ff14230c450d9c90d748434da9310d428a72290d9b984aea7a28e23138c889bc489c64898bbbfeaa2275778d341a6264ed1f82842c4e333d1269b8858cc36527b15588a0a10a89c6450a0a143138c9367a20c89a0434a268586a7c08fcd472ff435d212661204b6c3488c4e32464446ba414e97fdfc3fe6627f0d878a1c348567cdc434da0d30d6786d49c4e528d)
(k 8 5 14 0x4648087d78cd42163212b3f92e7b20cab91fa28429fd3241a067a214509e24f50a11b9ea6478ca676465295dc42d349bcf63e7b1292530340c2c4de3e0df29819e2f93692908536d8c428ceff46c144ee42222c513f3340c33d0b7d0fe93b683fa428da0a3b07b4ca36f18090b0f182aca416169921612f111991f40d4723e81d34a2c44931910240e0a24c8c9fc40e6661ae93147c9f94726947b79848fce430c0cdb2902da4e562767b8fbe66f0d094ced2646c9dca69e10a7f236934183da4c369e26923294a154e47d1b2368fcd58ae9)))
(br 118
(br 92
(k 5 5 8 0x39426e4dcd3413f63e13f37888388d30313195945269317e9cc88a3e34a5e0a8d)
(br 152
(k 8 5 11 0x1135096ee51e2206789a56e40c5b93f331fd42272418fe572049c84195c818195532c50f14c8995b83c526e5509f4819262243091f819a4ce09e4b9a486a53032b8891ca514fd24286c0c8a9324269398dd4a490913948958ed13869a5464a486894cac94a6e5733c0c62a6e43417e065744a527350a340b2813f86903d36a0434bc41a4590d23d369cd261cc88914868e7214f91141448499828996ec349c91f8289990bfc40e0a23ea29a68329089a0a5223e9f42d3222e89ca4d2f15b8ff3c43c532266f11cd3f371292571345c46c0eae4dd2b9990d10d4ccde425f1214492b0e544929524c218ccd214f8ed4285)
(k 8 5 11 0x7d20a21add3e90d40d8a8921a1b6561fa738b8fd1fb498f825dca6925639a4e428d2424a45b3761a283498fa14349034c8499cc36b950aa723e4de1a1339597c7ea1f379a8970db051492d82da666e859481a4e68d1f4a8a923e90547eb28590a84264b73e92126f11112958738f92b47d4669468a0a431f24ca112647d461ed427d9a8a114293093509f426a8950a35ca13e13f1fa0c3413e73a2c458a19f4116e91c44544da3c53243d3e1e247e834511fb1c3d6e43d3550ca44b92b8691f7f824e569ad04e61554e1327d11ae51125663f3550c850b13)))
(br 110
(k 8 5 13 0x2530d0979a90d72a344a90b9a8810d2486526d10d07e93cba10cc5ca734688d119469ce0a93034ae61a0d63686b38ae6321acb945c8688c9b6623b26240439c34d21cc38c65724f22e87a16898b9113a2d5e3245c2ecc61a819487fcc48911b9d93121e506364f29f2babae60a850e620440cc47e92221ae541495aca989219dae4e68d49840c65052528986946c343c886ca4d20d32953cc50a9f20a03e9b44ee625b5ba5436c15262ba3fe3612246bfe3206d49c652398c16063fc4c60a9ea048d9fe8685b0b6f123427ef198cf65216c209033182adc1ac85ace4d9e84acd76586889d1498d74aec365221b1b24616e56256b7338671ae7b190ce232571a4b7292533182ae50a99)
(k 8 5 13 0x46c344ac4447e1a7890d1064a95d4451b0581a642663619c67a4440caea39b840c8cd766e8d2361cc919bcd48d9054244f932590da4f8ee6f3d62844cdc11b2b9ce6f050e64cb15faa11f223e2353e692166ae9039a5439a1e854f83993e8910d27f13509f486a14d210693224498f61e22e4e71f4fa5419d1221b195b830cc481c6419d23415ca145093e698290d08944cfb1121a8888290536d342e91b8c842ca48c9b60a53c46d0a236852ec15733d11f40c4a66285538a7cf499ca4a69b5730da0adc2e60a8883c4b616c8582cc48cc4c1ce0a4d9e8948a798a268586a7d0244c4c6530d21aa122621499ce5fe4d490ba47e8558ccc48c92188c4ce69f1212724d0ce952424d5fb498f94941482c86564cd2b86890a22690797ea220e642ff1fa446324658b1b2330d111aea932998add1ae5)))))
(br 81
(br 94
(br 120
(k 7 5 11 0x47c6ec3495a1a435ce0d72b3da643688fb9c7a23eed4c9a486ba4186720c30d96be4414de0daa54786106131890a566b2bb750ab910305b9acce3218418502a529b2d1aa0f701adcce2e10b0b102b4a5a9ab56570913b2390a10b30cb5024340f64a90a619dc846e8dda0842b169b2dbd86113230a145084ca161aed35448919529f2c59587f1aa4e54a8112d95a5e2f13)
(br 132
(k 8 5 12 0x45d0b24b2327e4b8a3b151a4ac0ff4762c95f210a570f9a390ac547823e4a8d24a23d0b0b40cdc91846c8e7223c34848c8e72c59292518b392464ba44858cd144642950b65a288d21442a9c30c961ae90e992925919235c91711340a6f2d22e4b646551352cf2591d74e619e48e8b3522e45ebe36a94b3a7f259c89dc949fa76f90fe26f2121b253088c93b92d141bcc33736a945153792c8e0614a91c65130c248c945292582ae4899173d99e173179fc3448d4e40cfe21a7b202cf2bcdd0ae708183b1f26f34a3444d1a82a2e9687311c74a9e46812a840cde48d032ca341ad0592a02813692d2024043f6432b35a5c91a1a1b491d464a808929259bc8d8b034882b9050513786c049a91a4ae5a2352d91b150ad5)
(k 8 5 12 0x11f40447bb42168f76ba43b63f130c20d647c6476ba54ae12e43761a4064a1be421bc36a068a1b440b74c228b3905f80891a1ac539b541f37186b76264d46ec6c4ac5c8dcb48091725e4a494c2f901ee567362c65c2910cf3e46d2443691f2a9ec2a9fc244b296848b1646736a88f5c8f924a8d0b94a9846a86b30a45c2fd086c0532404993a642435011ba6106e9861a80b9c86c2e7235426b016a941265db1f0a0cd496bf5aac525a53496b54dd314a0a7e3147d679ce599c8769ec40cfc3b4f63fb75330d8988b91e0f72d62c048988db162255489cb48bb5496c6e0259046e4a6b23dfa45c8dcb60269056e8e9198c62c4462a471b92ba462896a46c58d923a2c65c228add3f46ec64829056a848e07196ecf407b51919037392522efd70c042025f10b43656dd5ba9c829211030d6e9857285)))
(br 82
(br 120
(br 157
(k 7 5 11 0x2650d2382262685cb4b64147cc34448fa1f46d7492c18b7742c8e2f8f4d22028991c89b54a79124baf67b0d6e94298c90892ae6fa20298c6c98a6f21262a6a43251c91b26321ab862c9444c35d3030fe1fcd2414ed0dd85df6520f69687b90db4428fe1a4e91fcbf0bbb896b542150d36840a16fb0b67886929729a4349028484cbb4db0b08130be4df2b)
(k 8 5 11 0x8c976664dd2989862d3537216848849eef73396898dec67202d521ae908925ef67b8f98c8594f988f94a63e17c90a52d529f0b1daa6a16b799890ab62fdb4ab98c6f9bc0c358c66a9133d842e9f392333314d729db318184366a39525436634f7394524ad51ec739f30d8f9450f68fccc4c57739cd51c8f74f0f611d6e06f2da04a6c26fa262bb9a4d52fd5e5b1703b4be636a90545cf629b291f20ff31859312fddc3145fbb98c86a5229b4f3e6626f8192948480b54f98f88b849a6a145366269112898c54254d8ba6ad52a2425312fc2c45e8a9a86f9bbe65b2b))
(br 66
(br 61
(k 8 5 12 0x552566b0b209cc69721a3b44d409550691e89a81808125332b6e8768ed464738990d486026e9546a974fe21a435aa8d90d92a032d0e780c141ac949765631b75124721a8488d8d5adcb62e10999cac18477170d225b3144919232969ba57e270da8a12114466264c9fcafaee899091eae4b513059e6689399132ab0104d96c25aa1844fdab2d4144c8ed43d12dd86d1c1bb4544a3644d096a87f27f2d86d7e765f)
(k 8 5 13 0x8690d44ba472a161da691ac3497eae10d8cbb41a48135a344b5bb0b95adc25b0d6a9d24248481a61ad52fcdc1af3986841b56135525240b74354bf570d534835b54ed4c885c346ac86b20dad52341ad0b13a06720d64d84cb656cf21a1326b6a90d0d24b512d5238869da5f21a4dc9bd5e322635794a350b06ba7a429b95996b542e53710d26cb5ab091012048e11dae404d64b44648f0b269b45c92d6a86a91cd699958aab54126527110286c946a90ba3a25d263))
(br 114
(k 8 5 11 0x44c23c343d86f95c1486889d3486b54d32d1d24ae3236c7c4367e20e2ee722e4a51711786a66893d846a25d31108d89921828d586844e9a2533b6a9a65a134b923245cd27f8f91909d8be3d3fca42533b3d936229710d46a3223e4dc4944e3244e1a7b88886cb4b621b3f0728dc5dcf390e2092693e82cce51a253051724ee5b0da88dd0e240ae63226e43537a89172f9a486937349d2948e737cecfe45c3a50d3fa0c3387274d7c2f86725ad52768d9998d1303)
(k 8 5 13 0x235291ae46c04748e947e520fe694790308f934fe4ccb5aaed0613563e8189f9cd03185ce3549996869468e71730b11b4ad065cd36330d13247d0d348929253f9a66226f037397713bbb9a5af0521a2af030d645ce681c35ce22e81b9c4b837925a29cdce20259226068d040d024dcd30d268898c63590d9a9cc95c0d120ff0362cb5aa44446d148f157818332267b86b9cc21643fa5c87ba453490a5c12c8f2c9025b6acb448e7e0ff3f2023fc5c8bc3672e7090c36ae29a4861b5704de466f62cadaa3546a9ac495aac574c0cdb09))))
(br 106
(br 64
(k 8 5 11 0x4bae489cd489913a6b8414359898975c829e7ae798c34206f9207059e91f08d8fdbc6ec0e0227af9095a69039ec045c88553c36729105b8185c92b91cc60a113250f71314e25e82416624c453a5c4bd06a2b986b945ee3e4f61a14f0d8b8850a795c347cc5ea20a7869da858583696d0b7087913d42821616cf225430d89cb4929329a8ed206f98f8504b77b4aca8c5c4b62f0b98876913311421134998cb49884496e5b1714d4ec42912a196c2e26f10fa236ba4c65a5454d1ce81c357309)
(br 70
(k 7 5 11 0x4d4f6fd1ca1e6771323e4c61ae722610d2ca447d1ea84448897382b8f34d19f2134884882cb69a69628729ec225ca63509cc4ac42656d7117243233b4db3110995cec3b476b96631f34a5c44e5618dae4b450c4dfa07ba29649b99e6984889ca4988e1808692630d84b14ba0998683685f34cb617310c5243311b53212131a667650c4dda850912b84895e6e3e4809ae3c86f0de1bcda48c950562c8e1303)
(br 76
(k 8 5 10 0x1f42d9e448e2e50486cb4b621b21739b41f5223f4633c91b16c4c6a243602e7368f44889f9b435922404db236bc0c7ca2e1da696b869988dd0ff3112b1fe626f2264ec16e5b0b98bb4da40c9586b4852b85a2f31113133ebc48b92d89886c4d9e45c96a77139f90d3f4f1988a8a6b01121899310c650c4e5afd0aecadae4ae63051ba4b60a29c709adfa159189187d1b6563149191c5531c4c2f90d25b0b368158953695e2e1a4948c54a45e511541429497cae3d31cc5da85)
(k 8 5 12 0x42478a4417886a2647124b242484a2616455969133b63efd05d2cc347616496c8d22850c524689a28426528925a1e4c60fd98a24bb350f247c7ec05051fa96c251323157898a23cbb50a1e47292d429e28906d988fb097384d3b47699c239bc4148e53a1476845ced3692d4e970854489a48498c2ddaf134a54968858591726b1b7e81752247d2342c15ae1379c93b4dde2911f42488697c8a3f537129859378697cba42dda85988f11e2791e21ccf14897419d127d04e4c47ed6d1233c98a248e1fa891fb23262789fa5d2b8fe76a1626a1))))
(br 70
(k 8 5 12 0x2447695482836c15230322e1b61a27e8db5e0a174916e90d67913374908dd989b498ca5da851137683da26223741ed1b23a25ce1bc3191c0c23923b9d9e1250929be6e5573c24224d247c9ae5408769a46b870cdc6bc6cd2fd112242699888ba263ee5081cc5ce7ec24ae9508570842c844c50b0d7685bc3485885223039bc2486bb442809a6384a159ed7828893b444c9488c6c9aa224e59f371124466ee11193b59e4dc88b9c56e233944c4dcaa11ca0f69ec24e52320826d349bc214f71170884b84b73b43d885a6c468a4048ca034d10142d048c84d4af2b849ca202851091d8e65090b2b70cdd1e244cf10ae9045e46859c885c5e5ae1113246e18c84588888c5e82e58d89113542b3c98bb4114a69b421682cf98b961ac5)
(br 76
(k 8 5 13 0xed0dd3161a7918a5cbf421ae76e8dd4a84895ca11db0b628f46b9da3746ec344aa04f2151988409b60add48c0c486620af216b8e110b9695c4acf64ad9e31c358a4c491c5cb911f9aa224c636d77e931263290c6b1a168176898c4ca0a270d216414fa252a096c94c2e621027b2733b4b61b2b02da44d620b3d21aed98c0c5c88a124249fa206564710882a1ab94487ed9c4a5730d2169590b145db312b98dba851039887ccac988d2896b8a2905859b489a14cf10b1a4448f61fc7b2b92b2774f859b52a2265f07fbb91c1e88e5b0c644c5f18d17289ec40c7b18c8e4e4a30b03d368832c7212570b3495d0b3176898a54a09194ac0c86840c36264a4ed98a15baf1)
(br 91
(k 8 5 13 0x48498c3485bc50aed10221492c35da4adc2e508194d86a05ca223555949592e25c8cb849a20a8c8d34120b2b05f2ea9e52e50617e9131fa5d70839e1b2940b750ab91723e5e239c3c5da69449050fd5cb850a19ee5375020dd30a04fa0c2dd1ca415117e8e576ae488842cadba72c6c84831a9c429da5772ca427b29728856e91340c8bc2c90a2645e166976bc66221453bc442cfce526225c448852428934cc5e2282895cbb63e950d2214a69a512202399f2e18d844bb61a4b4858790b646616694a847e077744cc5053e5e2c5)
(k 7 5 10 0x252851a421636d712d3c5cef91fa4c44487d899a5cb110da4c50a43de2ed09108e319cc76bc4d24348990d95bb50ac520a3c636445ca3a489889a16430d25210b2195bc5daa110a215e21f40fb113b4f7137288c8d2e527e1128cb9478bb4d23b4729296e8f17691d0b310f182b5d2a81)))))))
(br 75
(br 114
(br 88
(br 129
(k 6 5 9 0xed2233b1ba255db3120a869d26a8d54a8eb4502ba3e627f11a7f9311fea2891a8345bdc7dda07144d2496ca60a1e4988b917279a299c7f87927eb79894e1a6d)
(k 8 5 13 0x44dda0f7136ec843886a94338c86570502db76563d8a09e43ca527b0ff3d9d64a0db056ac3444c8e4c61a225fa113316a9d24a446cd5a4cc52a262d55290d262ed16e89a040ceed2de629527243652a52dcb42b89e14b0d0f2ed90886abea53f93f24245e4aed0ed0f74d3cc4ca49252252b2d368752267fc849b889a6cc5fa1da319c438a0420a86a05721b4e2a5044c865a272811fe4e4e289768b7113177ea541c5aa752d90543476a0a891e4908ed0b9225db6182846a961b3b1293da7e15c9ca1a949ee2f131292bb4948c868b6525212ad06563f5418bbfc9b1f07b899254e6624c539086cc56e637e89c9d30d4854a0ce134f7211fa1ee43171252565958cf7372267e898cb62f1b02d909129882d5067274c34daa126220e263f43d9fe1a20c81272ed07b50c354a0e2891fa694a8a522eff23f0f3f51b11))
(br 82
(k 8 5 14 0x91a3f310fe20731429d30d098c34ff11088c34f19895947d11a2c6420b3f5ca2616e2221b434fe063c49f8e32b9dca445de229af189878a2685287118c89dc4e532d0714448a2227310a35ae45f2d8e9b1c844a41fc3fca5ba853a61a1cc479fe221ba5ca1440d06478855cd4632227312869ac646eca43fa9b2d788e91d24797319086a166e564e99f96d05c93d0b0d9dbc643650c23c4e63fc8cc4d421192684ca727e3c48f1cecb178782050a50c646ea264dcafc4c3c627299d9a4e93f88cce4284e644d0db2cb489a1a414e18c9d24acb1bc53f94c7c2050a44d0d9c8f12aa408b28594cecda7b0693988509e8f209170d24288574dd61e4a446e32435d285031a14c26936a345097233cd227729818694849ba844a4d298cb61ad5)
(k 8 5 12 0x10ad50489d481988811c876a2329222811ba47ddaf121e8d902e128243d1f768fd88875243651bb4394bfcd20c3292049090329bfd1ab7256708ff1f622214748e18c9d41e2869d4be69b28851f4349aca89d24ae3622f1bb18ed1da5f909d68216c7692182cac1d64b3105dddb2b3dc4d9e20b494c416d319098c48876c850d3c90d3b4fd319ec45ce13fa05aaa102d95e068291f283032161a2148108fbf5c243c83769a56eb9)))
(br 82
(k 8 5 14 0x4a53f4ec4ccc74d0bd24298c7eb24cd03a686ea9a638b9031db1f9486121492ca677630c69687fc0e8a40c63999293a67e227299d97c8c833d0a33d1ed7868514638ba9b33119a6cdc89a3e9899e495733b768751fc8b9062069688f9bd36322273b9492445eb22664f18e322273b94a15bb65117b28d71ac5e9571e37490bb41a61a76c7c8493b40af43590d24a86d21d2bd1da9d849b291723ee91296e926c6692583b63f191ff2913327a7635ef6630ac93b94c854dbbcac9493986cfc5e94d23f6376c5cc27b2729683ea3e061ed5f9d83dc952d125969258fc35aef925a1ac8d9427bb48a71fc81ddc9692d84c5c8f9033f896c262e8125896cac96c259ed5)
(k 7 5 12 0x13142898a1666121242d74ec9a7b95a8424a69508856e82145ba0a04f91064c66a3a93b2264651799cc499a4243c98c0e831f34bb52ab70d2134c64c48509e9a6631f3d890917769d47f8d296917768fa8150b548f891908755089111f8c91f9094e8512b2d84f63e2154d95bb643773489ba048d87d1d642a16a82dcd48510a4b502d584886a14a688fadd0aed8989127a7f8ff31a1572bd)))
(k 8 5 12 0x232e11fe8d12b4692311b4d4fc6c6e91a234708e18c8cf46a7e364f0cf1d23da851a2848c9ec89708293317ea84464ba4a8936eae60a20ab92621a5fa1a51a3ea85aa37433cd270adc8c8796aae48c8f6a08a0d25191fb377088d075898bf216aa86de7308ca358a5244d50d98c644c6323fe52955b8892928cb8419d123d8e93ab54749238ca35420dd95c1486a321192ecc50d82adc868fd4348982b5572851315b86ea7c36a1a27d4d7fadd022dc34a8427d12b9828a16abc420a8520a8910add5c8a1468464b643573292522329598c14414b9919631754d4348690d8c94d2ec148da9a8d9897d6e22447d121033b86ae5ab03)))))))
(br 61
(br 84
(br 82
(br 157
(br 134
(k 7 5 10 0x639dc63b144798425e262c506e509225d6a25c9091f370654bad5620b54864a9730b7426e6172b043767207785ce64a28c215bb6311225ea7379486e9e2479a42a897369dc369bc429461ade29990bb41b51e7282ea250a0a68db2b80a3dce7f)
(k 8 5 12 0x2368508f80b9c1851a0926b42846a15d32512d809110db2574b1420c30a7e56234f115d5352a9bc849bcc63f0523e879fe47c39cde5244c954b444889519f43e87d4192eff12a254fa1f489469ce221069886b949f425494a26272d78b9411262bc65a47c4163e4e61e3fa3c9c93796b1e220a3418349c55339c1cae93f1de0a9bc7c25e5b13949435b441a1463a0a7890b0b2564466ee90f13884b9dcf1286a6c152b1f11a235fe1fc2aa1428d127778c4e4218f112173905a627779fbc49b84b3b93720aff286f136c864aed14620218c9220f295aa5cd23fc76c95010ed9292180d9c94a020ca518a32a89e3990c7cee20c929cb290714ba6e4dddb212d41377fc3c9e775892941441636e7014bc51e7720a4dcca0bb290ba7778a8c739cd122d5071ce730eea311b2d4d63e894c148f2b6653ba5cc2dd))
(br 137
(k 7 5 11 0x8db9d250494fa6ac511b968893e8b53a83a9f41d52a43cfa738c8949f44a92944cb5e2e5112092b12027f11b44a14789de5a1948cc6dce4d4f10893b9531dd2f1b8fb743e87f90a5227f258f83fd2e2225c44a14448c5ae92ef196bb48f91f3f88889f8fa5cfa45d113150620c2e9da8942848a7cc10da85bb4ee106c50486634d4d53e751fdcf0d)
(k 8 5 14 0x464e92232508f5892d214fedd14f394d24dc3bb744dd2b6ec163e25af13747884dd8f198592131e57050fe8d86ed8e430d73872914c718e74d3e224b07f738e7329051cf0d4490d0eb1111e86c6c8f844b96235b1d9051ce39ec6e54aa4a19486b9c42ca4415ce6110d24832cde3eb16e9cc4464a25b1b6e888a3dda21e8f202e70ed9691f7383aa0c3f98eed88d3c960aa4065a89256e71121d4894a82490b3720e92d2ddb1139b84429377489bc150d73c243b50d2c4ee40482b7498bc51239444b748cc350621b210dd3b46e94f76956b72510d908769b5211ba94a9b1b9293c728b1314e6691221ba912186ea44d209c925ca545e2890b27742a7c394a6bb4ea0c2dd3b64a3746d8d94d14d769d55123676c94d2978f88516a8f20a575ca7d08343dca1855d92a3420c9274c3622ff)))
(br 112
(br 118
(k 8 5 10 0x91c5c39a6a9ca571f052dfe979ac4c3a93729a7ec7d2a0c79d9d43fe3e26f1f89a54ee1fd13256c709f9abfd0b21042cec9cc7e1e2af5d12a1cd0a1cd1b3b8389512d5089a8ef619da5e272909625d4b3993e1cc909321fe0e95478730d2114e7076389f53c2ba5a31c9faa9544fa2623676979bc4490895188952852e48c3fe424466e44e160da979d9dc9623c6eac4478733a92a9706ea65fe6b3488958d3b10b8791142c4ee23219ba3c3b93326f218fa76ff1434695113774cb50a23d0b10b9d9fe8d3bb1cab25)
(br 110
(k 6 5 8 0x612c43092358c7c4693542d2a24a6b184ca77214428951fe859b84a91b42ce43496a1a50b5d94851b265a44c774ac0ee6b328cc898b58fcee6b01)
(k 8 5 12 0x101889634f26e16309958854de033b14d297374b89f536371312e23cba4f8ff0c26394d7f92c8546c9480877258771cc7d40453c639dc97553a89bc8c3a9238fbfc3aa44328eaa19287d0ff3aa84536360c2977f897589a56a11198b1ca6c6c0899acc54d8dc4c3a9122260256cc713e63a9e621d422547258d9cc929251069f14e739893158898a7d12ff42889404175121ff1f292aac44ea3e9dca12360724b0ca693aa647f88f272ff8fac52afd04f162698f891c954b45c9292ba483acd63f1b3988da842361f252371f7f94926a1de7297046a148aa6cc4286622865737050d2e6214998a7e6a4c69b1b89826e75898299d4e6fd03ac4e6e7d096479fe224e64ec77112479ce9a4b4fd24b6d1431313153525adbfc9494d4b6a73b9ba343e91f27e7d308832347f89fa5e26fd3a83fa347d1471394b2622e5)))
(br 127
(br 118
(k 8 5 12 0x48d62a708264a84878491552e8f905119a5905adcddba29230aa2a5a5e263741ae96325ca834282b86115e2697509f4092b18f8534fafd1697ea666a1b463cec9bc7e1a20b7718e9f0e589a7647b3e525448f95dabcdd3529263cac3a87d4a937628a6d4d0a0957ea5d434b8c850cdd351429ac4c3a9133e8b14ac7c09912a7521d4e3e50cac534cf4b824c14c74c88f2c448e0a993e8cf428b116291cdc89b3d2b3b9084bb3ca0a9a42895508cf7e8678a1909b6b349077a484fd054d90c7c628cf50cac588da5a46d90cee4a69)
(k 8 5 11 0xb108ca64fa1b64ac509f7e888c3c21662fd4a8fd2843bc448f15d416b69f11e23e1e282566735b7eb24fa1fa86c142b88541b2482992954885aa0a9f1338288f11198a7c09e974fad6ba7d2221931f4ae922269f26eb198a4afd122479311928889194a5e264ee4a25c988c9a69e5070d34b944b821ac53e030a5e0b3b64882a6415182c7cd62330530b25221fa9f13e7d192914286b119879199b8cf1230142d248d882a649b8e5a0a62c910da08fd98ac49227cb107158c6e4b1f13580894d2cc9868b14de0a2b733928828e586b244aa0a72ac4e61ac649841b60a7296ab127cecd2dd))
(k 8 5 12 0x756791b0d1ce0ae2161b294c83ba5d921dd62dd1e2868731fb371122254646dfa458884fa523f66e4b43abf48b11678774a445d46e7468fd0ae1cdfa9764b944a87ec450a21acf5189f282a3092519dcaa3c43081c9844915d921cb0d67a84535e2774bbb43c58a324b5868990c2c910a1dd1a18593636e90d23221ae794a344a65a4d495a37197e92d7892986b25ca910854356213b10a7396ac58a1133ecec48c34a6c15cf09))))
(br 82
(br 120
(br 157
(br 98
(k 7 5 9 0x43483109479454482d9f30d25b091ce9f92b1c968e21d26924844cb63f9c45859241884cb525369a52a1dcbd2261dcda2031b263136bcb42724d3686d98c3522434b89932d07d0fb2d308ed4b47a69109309dd12a3)
(br 133
(k 7 5 13 0x46c8689ad0d0d7494d44c848288da861ac9f279a5bb2929a829da4e495ba61ac12ee3b4214b6d54a6564de1ac712d3b6564b52941caea522065b130ed184be272ed389094e55d1bb2923cac14daec4e5a354aec4e4237653793e92d4a44ac1c6ecaeaa25253656d5748615b49096536d349b913bbcb50510a25699498934a4c2dd14789bb66248444d320d67f609b61aa3)
(br 63
(k 7 5 10 0x11b1058dd34bd26e35d3189bb48088935c2f6be9789cb48fa26224f9959011829c99489256eda992b1131314d44cddcb0d23646e5a28c84ba57a4ad4d10b25183012a655ce7256a3b891b1132bb6cde1b352262f50d31ebe4ac89d4d57bb882da441d2ae50f93249b532123961ac73990f20a25e4287a5473c4c8f8749db1fb4c96f743)
(k 8 5 12 0x269a4aa970a11a52e2046925a809023d51a145a85ab752e17a86a7eae154854c8879cc4a8bd4b96d427510a1aa730d7434521144d4b50d18839d6cb685518e528d6a890978f92117b1f0c195c366e25ad78090d928a30773aa5dba611ae8d86ec1e1e2d428e0edd9295b1824ad46930f9308f92a89cc045539522515464a56add2f63e0e69307749b042247f9af630c25b47ad483a1e42526c70774992520a92b5cc24269a4ad5319294b94fa4250712713968bdc4d0f6ea5e8671))))
(br 133
(k 7 5 10 0x3b4a193f50ec64dcc12fa4c535aa8293728e1ae706995a2e31434a9d8e0ed42a9d771539babe2648909976c64adc5eeea32fcb473898a32e7a68488c54ac8ccdd47355e8b7924489465f96c249c90d09f9bcc494ad6ca0d32124228e9a28cff0d738ed07f98a0462953a6cac6294d4089faf885a9cde5b13)
(br 98
(k 7 5 11 0x42489047c66a269233531dc8b92b86b9c0ef0d409192331f4a942c12128ca2e45e2644d0929b1911351083a6a132512a0cc41d46624960a5b9594d46444836d44d35313ed58d8915e8649f2711f28b8c9269251f28b90cda6917a368693b92538a44828868fe6a414ed9891789a263ea3)
(br 140
(k 8 5 12 0x9a894d761e0e795d752d26296ca626e504896d019aaf41fcb29d50a18f2b739654ae124d4498c224c732b20c96896cadf20851f9d66b376bc3405abe52745ab89bca65a2f52d22f4ba18754d454e361f32d21f1f1ca5c359262665218cc2a398846d22a2c7caba3e24e6ab57fb74869294ddba07d9bb76ae969134d57a26abd0d65e84b8ff1396b76b60ef5717a96d4c9ba5ad7226e78d937146102a323898a8d26dd13e80cb4bd182e795d342f68e4b55d3fd4d4cea61398fbfc96c4eb64c46b8abcc6272b518a712b8697c9bb5cff0c24ddae7f8ffb2a4c6bcb58eed)
(br 154
(k 8 5 11 0x4cd2d41d2514296c5c308265fedd2d88920a1f30596b5d463a4d75ac7c96886c5d8220228652ff5ad2c2f54223cc2185821296ebfc47e1ad75a86ec7c8f889326134f26e4de5a2563ed751cac9baca184b53041c925489295ab763e39c739f52d848184a32d63e7d08dd44f982cb5ae711ce4dc5d8690f21a936e91756d2b12d8b9175e92b869cc968bd7492d2f5474f8481471f23f1b3e60b2d1268d9378fc35ae7f)
(k 8 5 13 0x4ad390ed3762e226e5376ca3763f2923e2d4ed6bc84374b58f91373c9409382b5d134b90963cb48698229e6b8d90f23f05ad9071ce39cdd3e48a39e9aa7c365649492d6d2b8492b20a09b054ac9796c7c54e0b1b1532a6a6b065647c8fb06370d6b894a62dd12673a72226622269a394a114628dce8942c348f898b9e9b251320a142d4e52b2bb4958d7389294495f1db174bcb62620f2d21a8bb9c878a18b886b1e961cea722edd959cc8690d60d3c5e873b1c8292b8694d39e4b6925a73984e62f4e74b497092524b64225636cb449c7e0ad72625a892c7d2e45ce7252b5a5c4e867f))))))
(br 90
(br 140
(k 8 5 13 0x4dd2b17a8f27a2062206b63a4c96a3cc242c40cb4248239264b4d0a724b750a50d3711e40502bd12b6395b8897a2535d5bc38a1e959ac40893369865b4f2594d4f4888a70a7969250ac717a29c494287d16c6e8928530a04bee11014795723e6d09f216228326f0b29a4dcdb2b8286d44442d074790b8daf64a4d4bd11f3723612f1b88a0e1a20c1b51e4f4479849250c2c25e37012b29a91b88c365ad7252a68e54f89327ef21d5ae252e1508729ae3ec4453af494aa64f870a5c9f2c4fb2d08513d23a5d4e17cfea140c4c9a91f3683ac45069588338470a843a68b119285a66f11256d78688307620e560ed1baba4c49c7dbaff)
(br 132
(k 8 5 11 0x23c3f91373913226e7a29371269dc4e9ad50bd1fd0223dce0928392d136acb450e5a0da931fd1a27d0241d1f2508f3f86d3a46b24a44cfee746c344091e88891226e713b80d1448d1373a774d6a889112e71020fee747af444dce94847ba5134d14227dce44436b9d1f3d928f43f87f8094d4b496c05c22342069ae17f8aacb4535012c93b26a35aa1466b0ce11502135205cf3da59fc3585f2c8e740a361a8511a23446c45fe234928259fe1a2151b3b25625686cd425d0e772d6a82064abd3fc194ff1322e445fe89d6c9492d8089fcb62611a5511e509b4509ac6511a7192cedc297)
(br 148
(br 165
(k 7 5 14 0x8d35d3b050c4c1aca11bc8d9da2725ae90b24b3b6ea5af922613b8dd148da148dcb5c3012862164974925514a2942e970c449d8b49a4c14186ba76a19b4fe444abcec546767f35d1a4448135c2345dcda6192cee170d)
(k 8 5 13 0x3fca11ff1f2a6236231b22696a9a28ae10d68d1c2285ae8f3691f1c48fb84709af0b8392d4ac2da0c44e5a1f62283825ad7828d788cee86710d549a228d1137ca024b6222a6d78db852e5442267701145808c1182ff74a343748e89c2c92a224048122280cee8ae142dbc898e59d842cec89c7d826b90d46c8fa5b1325638838c1d2bb6874be5079b8e589cecfe4951f106d712da9c4c47e0b2b05b41a6625c74a148124241e6e6146825cea4f08f8292599984e24ccbd8df073fcee6a44d571f296c6c41d0f748b3a4650c1c508ff137ccec898e28d9d31170830a224b511259fc8893796b5c9b95396c4c384dd0e24937883b5d3e1bc929ba29cd2471d23a9fc3761b134287f44c499bc27a832da269f27cee175d))
(br 124
(k 8 5 13 0x41c8d9ce8fb74858e7a2c944950121f37a7cb44689795a2248d1f083cde4695db446d1f6aa34a584fc6c9bcad2e4ae8b0d2368591b5a4d28f891d2cbadd9a92b26e1a61a1b5073f91b2d849b74368b6830b65f2792b20f792365b0a387a37374bb55119693517ae123450cfe28dc21b45d112479844acc252dd25f46cdc2bf433f847c1ca37096c5889f08934dbc2c6ba1aed31b3087f0d283a5c2e4b3b1ce888dd1261432311b0c745309f6768fb566a4fc971cea18e750d2c86830b567e8dd74a1d164b13)
(k 8 5 11 0x44d05276284da286e735c9f84f6ecee170d10263a1a27cd785c4473847c14e242ca6b1cd221b0bac829cc73fd647fc150a434c752c21ad51fd0a54e973513b49473a3697698092d0bf4d3fc63ced5926a1247d89a1b4b39c17e6a4787f42d0ad788a246b88f8389347dca1a47f0d2931fe236ca9729a4d21e43c9bc7d2e42cf5aa4f43549e4b08f5eb5c26f4bb488590cec8f8715ec3c46e3e0ec6d11247eb68d90bfe4a20e8fb5c4f458a34479feba3542687d34cd5215650b3b8689726e8f11f0e246d35fee50975e8975151e1359bcf444a341128527cedff2526a12142c2dae574479fc9287fa2a42859dc3622e9)))))
(br 96
(br 134
(k 8 5 12 0xa1c2453cd49994d9bc6435e321437fcdd1a50d3750ca46294776a9a42423613358b8d78c9372133526e6bc6653570a14a6262531972c4442919728c526a4e51b1f396261071926e44d37a8c7c4dc59e6f3d8c89bce58b116bc6c394a71fe3220c419333097d1a233210da46642a712ec4cdd4226b05234949af191ca3f9371ca13cd63906b36be51a932424854e8482da6ec589a86ae315018fcac1db37499194286d0c2852528d6b8aea43132722350a4e463a367ad788c2c2a8c742873538a135cc218449a843093d429db05858809293954f0522695889d7dae650e9268399aa4d428e972826ba49cb94daa13f91b0e64ccdc4c6262466ea11f3056293942c9ba86e51064e4ee6d18e284fe1dcaa20c773690b0d63b9b436cac3e83f51c7daef9121808778988129a919bc244a522204a3418a32567f9bba51b3b)
(k 8 5 13 0x3a42062231ce9519f451a34234959cc95cde2647c9cc44c76b8f9425d33d22644c52e770b9e90f21e508a13e87724d1a1467d2728d8fc4e6a1946d04d3584d2173749a3432969a68931267d3151b13848c52ab3d0c22421966a6b3161244c4998a8dced1f7ca3602d50369fd4223f131ac12b38a4dfee9468a11fc8d888c711f4098f3d0613991a0925baec44206525748dcf49593d40cd5ce1248d0a32dd7623138cb942343fadf3d8f8999082666b63c2e124ac6389ea9ce68598863cc41ae761b63f2913730a7b197288310b23f190ff3d4991107163a4d1a6126ea99190ca8fbe51a971021033d4c8368ec95a22c720632856bc148592110b13185a664294cee0a1fe10b0f9dc85d24a42567f53cec29d379d93182b163e28737216990c512e659b8516d2814cc4428ea123676a1ca626ed))
(br 114
(br 140
(k 8 5 12 0x2234b09186a4c4989353b1c20a8bd6e3e56dcf630694288da14921752d1841a6421d47f9b9292490285488768c3110ff3915b358fe484add8d4e856397c838538a730b1e2227e3631d1f050a16ca36c365625b4713f050ea76c46b67309ea463e7392910a810e72153ec72227395b14f4b4282da1442a4503772f89328c49a864a55b51ccc446963b6864b499c46b70f0ed25e221db1f0fa51c46b70739b840fea3ca50a4a522071959b450cda9ccb51112b49a8c3f896a568691091b486d9586d8da84e627288a5c50a1e88a9c39d2aa1911509fd0313)
(br 137
(k 7 5 11 0x9f21b2b06388a1a4460e892535d0fe4b46aa1a7f06acc65ae144a1439d128f8951fdc246c7f26f2925a40a26221fe1b390d23f8e12343089f51ce743286de1fe1a9106d2aa520e33b276e10fe126a7a68a12473b47e72252dd38c845091b0d1424ec46d160f113992d07f10b759db84284ff0d1693487f50c450297)
(br 112
(k 6 5 10 0x47d0f0c908d2c992978f86d87849a9ac901ac8fa69859244a360f210c22845d142491da4688d51a24a9a9a4788d63b260f11)
(k 8 5 14 0x8520e73151498a76388292249c7c416a2e7b18911263b50aa32f82f8a158b24e90e72a8e72871163a24e68d11131eb6105adc7c8db9ec60a150d4e6ecac5962e47e0a0ae235b3995b16986a6b2b2f9fc4e4486565512d83b1c82a44e62230720e08f074ac6ea24e6a30949ce0a9110583a5c6e9062de29c714b9ccc7828a312e7331e22639a80e71f3a6430f0a307349dbc9712a5d2165305073878550550762a97d1273518c90a796ce58f110a39c8c707351a262226f2950ddb0d468192d510ae990c3c4de3e0e71f9091f94c1463881ad88fa9c4b5035b107a9cde6a1cc9c962c7a1c444e51a9588d1128515f64a5d4e0c94b9344ba8411198d7f02899bc34ff3b09782897888dd31c4ec6e9552e4f4dd489c66a4ed8d2230f21a436761563e6d13b4989ca8aa786b1c64a451aff))))
(br 99
(br 66
(k 8 5 11 0x9185f8ca76465cf0511a4de322351973c3441d3b2171114e4deae4c4576624ddaf0b88c65da08dc45376b9cf1926e6b9224dc4453b76a9cb28d86ce418d3b0fae78290b2348da6e17dcf19868a707f9da17051262b7574cc65db2107f44a0a2c485a9f3713785a9daa495192221f6a229e32730fe41e3228c2b68951dde165f7687f0fe9aa243fc149893e2349f53844cc66ed50fe2227fa1888cdd25089495465f85bb67606b42c9f2521ce32a7a189be2c92cec92c4662ed70886a2444a8c147071333182d6c589112630d44cdc8c933250fe86c05af2d)
(k 8 5 13 0x16546a16234629a4576166291aa311a2361a7f9d89ba4a4946ba6846c940ff3b46c1eba93222c57089dc2c4dc11b3b50ebb2585d7c53673337380d6e746883a3cff5d25a1431035b9d88f34cb5aa4cdce732a88d0e24ae1765126948c523656a68c5204ada6e6292e4a26e8f2361b3b10212ca7a8673ae846d0cad9312b6a39dc2c58b16732d11a24b3b14d5767723498a1c965a11f2d62b841c41ac9661929374cc0619dd76172582a1ae736c2484a0282846b5e1a2343690946b56ca20e934f41dc9292536d35ab09243051219b91a125a298464ce5af0d9d824b096a925829b41fc726287382a34484c2233393684ecd71b2772ba2c35ce234771013586b9da4c92901628f492a122130b6288d1dc404d69da4c3569e6b8d74f8a7c36771b27ce495a1a22424b3b86881839fdaa7090d13b86a32e7629ce5a91))
(br 132
(k 8 5 11 0xaeb144657ae922644e4211ac592862c96733b1195e8c518b5d70cac3847f1ad7a8111921616194465c27d126e95e85e9119e92dae93d2f511749cd8b374a44657a494329fc44a36761fdcf0d151649c224b558584aa6f352bae115590a263849ba365685ab93911a3ec4c42a4a45e270b738c506132c947d0e126eaac2cdb4d266324fe4dd8b0d059a292212a4b164da0ff3f739134ac2cd547f42a367644c44e7f3b11708942d565644d370d32b86cd421656e111a2526d05f449133f986721135542c2c1b4448fe619c84acec136766939b165ad5)
(br 66
(k 8 5 13 0xc9202e1159869c249895b5cc935c64114fe3b476c4616414769ab0b0ed85c451208a9921a890c63751340c2d1108988b86b222639c4501648ed37446a6f6f1da9a90d85c4c76901aab865211398a56dd12b239cc898d6811ba4dc496bc36332d0d61238cb5e0a0769687f89c65ba1bb2b2246e90537676376270b1da4dc836bc64448e9468ed106d78c8ee1a08a470211da6e914e73f8ed70a24e61fce13b4769c24acdd9dc2c4692d4ee170d0fe2366b011923e9263fc4dab21073c4dba11c374fe89399012026b0d64650b2167792bb50242c85bb46ba6e385236e8e1226ab016a898984472228ba3489a2e7f1ae35c94a24fe4b66a29ad78ccac9686acb4fe39cd724a35d06e946cec354be355253b67689c2e1b39)
(k 8 5 13 0x30c2c3b5058f9cf6324a4a9cc6a8bd07dadcb4e6e12521331f24eba11f24c6e3270b5c808d54a5da0b28d08d30c2e1b131aa868c91ac829d271ae864984a29649fb9d1a3b473a34768e786ce61643c89bb5c33b086b14926a92b38616354c544870c64f9388829c446c3446a02d5908c51c46a90508d92c36775fa287125a386570720286a32232e196b14468e9708938c9193860e4050d46470cb58b813981ba47399c435dc21cce26108fc6dae2f5c20eee16a9ad2e404204d6e114d969d2464e939b141c2618c870c048fc1ce6dd11a39e160d649b844f446986630b7c8c50d6dd13b73a3602d512d9d89339cc5a288dced371aac91268d6b8e715396a56d78cc367291))))))))
(br 72
(br 80
(br 112
(k 7 5 9 0x25a7cc6c84a36c525625444a1636fd09726e5261627b0b35ce5f20d7171f31b0f98dc4dfad524a7e8491fad59e91b428bd49489bf424e6f2d0938487522e577fa273d4bad450489cd5921ab35192974fe9225c4b90f8d9ce32e5)
(k 8 5 11 0x1e32516b0d16a07f9baf64a1e30b1fc39a360a2d61b0913ee90bd5a8bd324f1628bd10b0b16a2167a5e9fc5186d304e642495c6c9f78b1451a360a0e6ff3e44b8c2bd03b8db25fad70738c92b25c4493142896c64fd95c6c7ea630d6481cc3ba5dfac9235fee518a10b374685acb60e20ab58584985d64c7c98c2ca092e26b49608175133598c6dfa2344a89c96c979b92b08998c6c4ba36c1a4bf5fe1928d1314b6164c58af113d9c90b46846a8f3d609255abe44a5460c2a3858fe42c3051aa32b82166260864a3672a362c34234e6235ca1856a1cb4926291b153e484b792b24381339cc6482ed051285147308ae21737a48a0d6d8b3951bf626d5))
(br 90
(br 75
(k 8 5 11 0x7e917a1ab63f65622e92d255bb1b544692d38cec0fe46ca5024641f632bd17a9da3e3f66ef96ec4c78822cb5aa23c848e21c4c21c50927a691cb566a23c0d64f46b564611a6112a7f40b5c2342d9d4fa37472a128d9d88cbc429a7174b563eff0837f8810fa89a4e9248cafc949a925a1c5c9290941e46d70c3135e8d70613ec4e5a1f45726a1ae4b1711f6aa4642502d72323fc4c8c9ba3a64a1ba713abfeb64b47fc7c2041f50313a4a7c0d725a49ff178d859234236530108f8fad59a887cde5a41c8d92be43f87135c2676e1)
(k 8 5 13 0x7d35c3e88cb5e0a4042272d8cd35c2c521e16e361f47ca06264d4811033f6bd247087d8992333dae0d56eb9c37af4aa38485885c950770cec8690b5eb5cd61f4931ac3eb1502126628d47c8d78c85d20492b5612cf0d50818494d8cb85273d1d243667291e8c720440ddc83a0242d0792cec3565a5257ad705b38c4c49bfcc34b2364a896b858a85069358697f94d6b8d72f45e9c6324ac86c4e1609f0d3fc349fe84c158af1))
(br 81
(br 98
(k 8 5 13 0x469ab2d9a883c6592d723209f8ca031b96b844684165b1b0fd96c4daa2032d7092d232e15e90d21b3b6489db2480b5423482b565a435190d22964b5c8c9018db86de7311b708436571b6486d212956a95b4ec9190d64b5e3e43448e36e10da4346bcb47ad52124ee1ac93b87d11a39c24918e6226d52471b256021ce32e15ece4165325e90d2132d6a87ec4ca4a322708dd263244d090acde460d224b54235ab090c22a8d6e1378969cb131cc6a91909a36c6daefd26e4ac24c4dab0964a144959e44c1dc37c4e9a6d149849f5aa41c356631323e84a264d10644c6f29b2b1de766d06b9d81b5af4d26c359244d7af1)
(br 112
(k 7 5 10 0x4251912d309f47ca02215026b17a4b85f25a5929ad74287d0fa970fb2b0bd228894292b1b39bf428b194850a4ec5157a552569da1442a04d612a73204fadd10725b1925d92e50b24b8d73e86e9f4c22151223521214496123752585af4d6d5)
(k 8 5 12 0x26a71234c2bd086af4ee2f45ea5c3247cd157a612a8e7192894a864bf44c9e21355140c2c7e90b5e95486a350add19e9a89592f29468932343f50a78c7c46c3592e521a27293184fa48440a4285153536e260ce421b6f9cbe44b5121b47d1cbc61624d010fa498691f512731263242acb5121068987a144b43bc7d92617eb543c60a21a852164710d8ba357a748c917a3e8bd1a4951131323a145369e44872f120a649012392b12a734b8bd12b2d10d96b2672fd0fa256c99c89760a35ab090f133c4ca360a18e6b44c8492d8690da8cac0ed92856a8c910b2b0d642c344f91a4c839a15931b085a0a5a4b42b97489b263e4dc9b8414fa9390d244aa9b2d09582c7e5620a9ba1482c7c449372f88d326a32d282968adcb4bf6f8db55fad7)))
(k 0 0 0 0x0))))
(br 112
(br 90
(br 75
(k 8 5 13 0x1d474a342c52a35d025b12a0b244d4f0118502bd24292a4623c24cd661057499651a4a89fcec2b69dc953d849018caf430aa61851b111534fe772d4092c38942222d7149898d792d2c48d7a6ecec1d4934453e8bc6c6eca4ca1173191713a8427a4c425ae3e5099dc8daa374bd0da9e97a7f0da4b4dd9486d9ea4c31906614088ba4ce5354fd08dc7e32dd7f9a4a49f24f6124247cc4d49948810c2479fedd396323fc27f37509373ac4e2247c4b1353fdd2525fa3a62244cff8c9841d2ff2f6423fe321ae8f13eff889d6b60e31f2224644ac7dfe1519ad7ca69f31f1d47ca4e269f45e3644c149899a5cb112270910f6e843dbad59abe6764ec3891130b5c4a4ca53511409212969fcdd1b49c4e5a7d)
(br 66
(k 7 5 12 0xa3142fd0fd89a334d226dd12a2d89ba9d8e444405aaa31ba5b9d8e926a7fc66b75d0b24992d11795b5546509ac49917519490f31124a27cb196c669a48c936ec6c0b27f256675393e810bd2054e10c91ac5262f48da7efd1263ab753e314176aad506b4b65281519a46e848e6f137e852626fd1ff1118e7fc66ba3f509284d646424b744992b5194914934c4430a5b194fd36367d)
(br 48
(k 8 5 14 0x10745d2320440b9c0fd8a27a4ecfe1fb1dd31123288a4a3fc6a9fe6731e4655246409ce29a62a0426b1e225f09a9d892be6464093f44dce46cd712d358fa818893b0db2320480a26e72364189f9ac7d40c46dea30690d3113fc349f2fd3c8ff017d4669a6c44fa1ce7d478888a6c46264448891396d34d27d40a7c06b46ced8e2046b5186523232a3c7e88ca0d2d7492d3f424683c649e3fcba3fc530ec951e8d588810de8318e13d026b348405aa3f5f28c8f935851c647f74a344fa04be3fc9495c3765296a3642cf924307237131f244c874b4f94c10e2620440c2c9e1445b28cbe69047be65a1f32d4f88151c64fa93)
(k 8 5 11 0x691fe2564192524b29a792e16931fe4b4e5a687fc65139a83ea4c9bb5e161f489cb4204d67e8b14048196da420cc589cf656254811623a9a496a4272a7a799d8d709b3b035934d23ea4c4191e3e9d6229f02f8dd464fa5b1fd261028d1ce62881469fd4e0c538a548106b4099d3e0ca3ea543e427a81239a4aea365f2d87ecd4d517cfe93508bd0464b283368fa1f4418d325123aac66ba9306b9a52a1ac35c44ff12a691063fd1e553c8fa1a4c50d62f8fa9340a7c9f4b))))
(br 81
(br 66
(br 118
(k 7 5 10 0x22421f3526ae58c873143134465a43c26c468a812724492585874c961e43c35e930709941c46464450b0c585cac4ad3b48498c2d332596891d252b256264d73bc8429a98d4e1648d5721e73adce4ada9ea6cb632c71218985f192952867729)
(k 8 5 13 0x26e899646946c8ca5a4b66e8dc049692b5e87d0f2958491706bd366f1b095a6c8c3c97b0980b544a88126e8dc454217cae88164a56521431144b948d8799186a9ac88c6e6a080cee468d0e6bd9288d8e68d13998a7663846d3637117289f4d427cc9aed149f81acf33591b561231d1b2162b6b6ade1f8dc446ac8c5093e4449dc2d8e48daa6f0899b86d113af8ec80cae36c996b148093196864a632da2935246a9c4c919238bd165611288a5448d1298a658e06b8bc043ea6248e1e2628950c4c2266250c2c358c250489d352629a98c4e6a2729fcb6472b6a91321625b356a839b2542890a0a26925e85f135934d2829b8a192c8c44cc636fd0814c85f30a525644a937aac8d2d808264c92fd2444c8990b49a465f4cb54649cdfadd))
(br 114
(k 7 5 10 0x89226e7059258be93081359340a2730b24d46b14b29138d9ce1f4a289f89c6e222272907d89c843e8d2908ed3cc4676237110c989843e27297688d3b6233b4b91312113b92bb60e4648c9f6269318a18a898c51e4e65f8d862c1e77119ca544a8d5468493e86d3546a9f52e4449191795b544a8fd36911222c51028946cdc4448998a2e262fd95c6ce6a1)
(k 8 5 10 0x494dd08dba51a204aabd246374286770b45df2d50c7768992363223602c5088d15da6a8dd1aeed4a888954d52557a3b4990d64cc942273b76a544cb54db211429a8554a895a2874c942aa54748ee4ad15024b43ea5c309173584e6566ba2a346b83ca4cda956a92311a09d92e468d6ace43693d2a8a2c8d1a17b351421557b231421933f286768dae9cd8b091254692e24a8d12688a558e2f49aa1e8da841e4898897a1a4a1142bd958349113ca4c1e622898da54e610b4989ecc65a25ad74ba64139aa984b245c9193491c04d64aaf48ba9e89a85aafd)))
(br 99
(k 8 5 13 0x49072b151a611326925a499113f4c5309e418b092621948e93093769fa1e476b9677114a9cc20e794e439c8441cf2526429ccc5da263491e4697e84d4044648ca234b9891958e4213b85d2e5aed25a88876c2d1198bf532464a5cdc8c89bbb64b0b1cc46b94263119b9372233b85cb58a851199c90929a909ca769a67624b4d036c8c7a1b4f35d484ed098c6daa356cafd0e659c698d93b0972183b952626f230ee90b542770726f0b988316af318c88cc2c539de42ed1379d91b0897f9de42e512b2631babbf50a272234aaed1fa425253c9251fa9936b549190129cf2c52361ce1ee5090a9e4610bae89dc2e62a711772a7dda3f4e549a165ab1)
(k 7 5 10 0x1fc8fc3dda7ea5448e0e0553bbfc2265925a4d1a48c24e365265313968526b70f26f1326e44e7641e72276ff34c95da26e9c91b89cb49fa731f7eac43247f13f0f0ca3ca55da32427e6e797e89bc4c9fb2464c64da09ad25fa751da4ddfa791264de7e5264a6d3487e9d4879350eec97ec4cfaa1))))
(br 107
(br 90
(br 75
(k 8 5 11 0x3f41195ea04fe2f45946d145887f4088f2051146c24162e9163198f89514c4acd4235d2235ab232322567f84a057a081a9a7c46ba44b56223d1a4f50309889547f93d284ea408a14b59e1c438ba5096a8e94243a94240c657a2924f1d28caf454cfd8d8ca185029f889f4678816aa5a25a8899482a4a212bd17b0da8a04fe434651027109618502bd20e41de22052d0d67f86851cac7f84b566a1f4a13c423705919138892d3fd11679235e92449511679054356226eb15ea06320c2ff26f111fe46e22cf096bd0ea46e6e4ae12535094d51fa4b55fa69)
(k 8 5 12 0x23442c144b50b0912d84a3ca110246446cf2fd3150a13527a145e9c41d4818cb168a222952047916262a16124d44abc420632610ea2549a2228f5e826c44bd309e4aa2226107eb1e22791fe78a5467891c1430bfcc64343f6371162a1416d8a13c559e8614445509dd65e2c513e1a8134862911219a48f06927a0458923309111ab230d59aa235d0c7052782698c46e22c521a14fa9f10208d9dc3652234a182831a262221240cad0a46c9e8859acac8c8c60fb354665681788492542e9fa851fa194fa434fd236c542c4415632814f8832348091a2b31f4b5fb6f2123fbc44b61a8092b84843676a89a4fe468a6cad1b25a8fa365d7ea15aaa3))
(br 81
(br 98
(br 66
(k 7 5 12 0x1091398692d91a648092d8692b84895d04a0c04f12568d895c4c98c6e82fd1554dd3595c24ba5350991b540f24cce64a03cb5682fd13ef18991f4ac67bc61a26632ed0fd48e6e26e99564a092363ce67633c992344f93233cc2fd19e54d374c91b398dc44135849e331898731de46202d51a63e35496a3ef19d889bc419626fd1fa8c8469ce6a91c26560d34d4c434a623b14d7ecae36c9)
(k 8 5 12 0x34c34cf8892b0552b9aa4fc7dfa0a188bf65a891092125f50888b04a1b7a341fb136a846a4ab7d16224d53f27c4abf63e1aa649e41b59248dab092263f59247d136aa24446128d96834b54c911160a349f8d89f3f4848269a5aa649512a2c94491b2d0aec15821da957e846c2592a1959cc193099184c5faa1898ed1234d602c112afd8f88d24737889014342352380a2286b06763550d1096a992951aa86c7c7ea123f5aaa1958469930d23e47e1a27c8d26622c18dce44ad1b034cae261e4698db548f91b60cd44e60e89bb49689d9a63651444e624125a698fb252a25a69142326623265b1325a3e869769136a81e9a5931f1425347d4f92d6a81947a6964c6d12f1))
(br 126
(k 8 5 12 0x32414321a0a5ad5034a15924b49a8579bc044c8134aa9964c15ab1f13215464d442268f9959293212a14689713e73212c74a91312e9904698626a12122a73789d24849318989ca661b2d0a2b260b1f6a8893b41479fd24bed507d4c626a126221b4124305135a8cc52610563c85da9924289a1244c516db419fa9ac942cac398369a4774c85d2267d0bb315089f112284d2d51113ca5d2a264c90c7a29331106144662a146896a6444844cc5425d19e15c4497d3250c44678e609c9733caa34b250b1b)
(k 8 5 12 0x4f8f9425821923ec842472b9bc250a2127f034a12891fd0b2d19e7d788c10faa12142a90a9946c143061a404224c33b09bcee028589842a561227b494341b583011323265a266035b46c3061a8d8349750914180a128589cd4fe4344dc95a4e6a24e021f22ac8c2b73fa8c7e0a2569386b048084cc165a850ae1ad516491342c251ad512b20e3c626a14288690544e5a854692323f0521b390d5266b61214cb1e0b2d04f9f450a4a98a163e868a1254348929432b39a160ef19a83c4fa4c50a9924278a8632ed)))
(k 8 5 12 0x1fc1261860f2d3fb542164220e899a4fe8cbb442c85c35aa13d8a13242c6949b564242c859b496823c8eba4b616d518a9f088b14e62476718a42c7349c94da95848d5149858b2cc44c9f63242e22ed2561268d9d84fc6e230d0938590b86919222415270b76c84314ee05b85bb4124694a9434eca9c6d3ec588841a4d1b2d42b1c3989226a3f87f85be5aa26e24c852d8853f8db3d0d51ccfe8d828970849cd2a9f28247e6a12e7d908526567327c3fe369798b55fac1)))
(br 127
(br 90
(k 7 5 11 0x7e9196ea4c7ea84464e9308e942849ba69a215ba9f1024248cd9656126811d2444f18c9d53e2350d046cae77096aa5c22430b7419e3e50b554e162dd26a2845f309093750a3749efd4989093788a1a13d1192d6438ca488888b1636e91e223f195891920652dd4f829a84509d4435421d2a153b54828f194a121bb2509f3ec163e1f6223566a7123e20e22435621f48dc7dbb1922247dba47d096abf52e69)
(br 96
(k 7 5 11 0xfd1fa6e888b150a9f0fd4488914944bf52642b5419d3b6a8d51496a9cdfa3b50a43419e6a292d53b43b8778fa22754bbf49d90ac54c9a4132fd4b81b4c2930ea6a8d53c532670ea137486923ebb452e6ed57ea5cd214972cac486568d18a214c5768a4a5c0eb119893544e36e57ea7c18a5b86853cc42251398d25fa131a4bf48d90b54e6a1)
(k 8 5 12 0xed1b41c5aa9512b12a494da692427d8ca8423edd07136890c7d118ba3413e798f89f88bf426292c7c3ac45fa69588691aa1d4d2ed1920ea79988533244f836d444227e4b493488db24fafd50b941fa47262175fa62a15114a87ea4212662d26321fa471fa6d18a856aa549891122321429e29934884cec7ea14848c5958991f4ee1b47e9f41ca47a197759c72a92472cf21959cd2614c9dd6cc90fb2142c8c095aba15da2149912b4ee1a9f628428858cbb453b251a46d117ecc562c7)))
(br 132
(br 62
(k 8 5 13 0x4684ed033526a8c47842d264de1a4d5e88529a46c3562b5047c456a0e71108bcd5e248c2f9b91abd51b145084ac143589f1ac9a2342166a46c4cc2bd5188910b2d1022065b130858991b0d5ab9c10b499b5620ce9f1fa0e28d9da5d6a11b2326a9d88d90cdc46c348688d27678ad49c9e295499231e30b1028d1051f337469844ab157a2d49517a4a85e97c5e89523cee0b0b044d256afd07391b150b2b182224ca5a877085aecdc4c4c173abe9bd36162d5fa0e7609cc7397a6146846af4329e28562c4d46d5)
(k 8 5 12 0x51a360a44c86d4492a4689cd57b3b1022148d09f5164a95c64234aa11a6511a5530cd54627c27d7a17b3746a8d8ae905ea543f43f48e369a52ac7131415fa59d3b738fd4490ac15387e87f9da4c3f52a2a2fd4992d621fa9524a448892db14235d21e48d62af47492d13e15d932362a14ad93f1030d89886c4d920e9ada36a219287d3c9292d1d2bd1d28d91d6c4b53fa790d27e8d98c4e6a27c32464d76b7230891c93164834cb44ab267e2553f1362cec4b429d02bd10a255928d9a853a1480a5442931a4a25fa1a4789343ca341c8d2890ae16cde255928562cad46d5))
(br 90
(k 7 5 11 0xda3548cbc4fd2d82396c611fad558a4c5e8f93f5aa39c23f357c906d533888b9c0d32185889525fad542849af453526d578a8c2c50218a812788dc44d51aa3e54d28e3693216222e562a04c23151b429291f30d12672c64c578a7c409494662212d44502cf9489312d9493b7cb3c3aaf5ba97)
(k 8 5 14 0x394fd1ca6d081236c91e2ed2364fc77649654b53f0cb4b76bf542970789f2615e84cbf45e9541269960cd418242de32949a5448d1242e525ea15ba24c0ca504e6892666ac13f451d1994a1a851324a89925632f1768934d43f52a5089b9fa950c6a1678a1142fd44c441fb2d143196793f4ed26ed1424a459499111114a692c12922051150ce5128d728ed139448a130b0450b944c8997686124df221a894e5ca8d0dd25261908e73e6722849ea7695a4c90a9e9b8c1a6ce5e30b10aa08894e61e27a93224617c92327242a2449a726150bf5aa1da4fe22092893b53ee523e3e5fad5131768896a8ed232855ebc58aa3)))))))))
(br 81
(br 133
(br 137
(br 120
(k 7 5 11 0x485ba851ba76cc48685ecb5ba1321dc7a9d1b496a842649ea06624712d37b15aa9121a5e8b5484255332d2324ee422065abd6e82f6434708196a54c57693b2ba934a4948958fe931129da069b391da4994d2f5bb216a9f44ee6206d98b9c4c6433b6a84ee6321769654e49592baec861a4342326941b14489779c9539595f9d89f099b6cec576db539bcc46e81dcc73b6a8771da5e924fa86a065aa5)
(br 66
(k 8 5 12 0x3f4ed1db3d173091fa27e94cde12d50fe3b89f418a52f47eb1c4668e839214a44ec65bb2b15e2c225fa6a86a9f5daa1088cb5c24b49a86f96c25aac5111969252e5fa484123539bcb4fd6e93726f4d292a694b2d2a6564939684ccdd42fd6a8a514a8114ad576cc44d4d54c93f242dd09d4c8996acc45e9296a8bd252996e86cfe2f42433b5ab54d22f541545da126314da44b544b6e2dd4889913b49b546a9b4a8ae2dd5c8a887716c989aadd90d7ca8840d4446ce4ff3710657d2b98902354bd0d931112d534cb54b0d)
(k 8 5 13 0x948ed8c8ed50873ca61b5110d3767614ac7122d52a8bd08934a4444a945e93b739358c9f441cfaa1a3c849d865a88a529a3b6921c3594a67620c768e66a7d40cb4525fa20c4b5aa8d62862b848c8c5709ab2b1aa4451a0e15a9aa939592d5e964fa3e4ed27e32cacc51f23bc346ea561dac1067354fa204ee9d988969f58a3d063239192f8f9464ee1dc9f409194448ccad1a5952d745294233c911232513aa586925262444b94abf4235422364a1b448a965ac570931284fd16f7c94298d247caf428e9bd366214a5ed1c3687a9186b9c316624c5fa1bc49cc4ada1a81308629b5c25dd0d52cb5ab3908d08d3f922a58684c64afd708b9122264a53fc34649322454a776e8a512586ae5daa9)))
(br 112
(br 66
(k 8 5 11 0x98c849485c8ed6ed2662266dd8c84a5bb4918f07929ac958ed132fd5966249435a4d123b41bcd641c954a06f52c6423e4afd6e894c94ed0d584925445fa891da0b923e93257eb746f4f1ba4ae5a2844494ae911294c264a4852d204958296b72d92b1ddb3b063a35090d6bd928b96e88ce2c9286b95a0e46663397681135590cac50849ae5bb250ed638896a8dd5ca23317e89db1c3158f19262448a50fb31768894e5096acac4adaa4658e1ab099dcde5a5f)
(k 8 5 13 0xb4a32dd4942f4769bb49958dd3b67e1bb259dc84093aadde563e5494de4afd06295c928a595b54be4acad98b259dcb4425aa1219ea4a37656d51379286d96b151a27cd513e8f13e1296ab75267d1268384ecc6f90836a9b4968d0929a54e8888d9ad114b496b7632815a86ec649498e1db2b479ab2122225731a4bf5094a88f3544b42533b35c95f244424b2b47a4e32b517a3545eb16570952d74639da23c48c1d7a11ef918eed1f218f3192bf52a1da99234469b44689bc95f30920e916284b6563f6626d0186772d92a6e037a35425e87d4997c96cee56f96a8d53b46a9191aae908d63b14da0bdad9377cc945e8d596cacc309092b54d625b196288f08d9288f8cb14c29152ce4285fa2432b768fd6e86ecec6ea643b622444968d14f1d33b3ba964aa9))
(br 92
(k 8 5 14 0x2532b1395dc9c9272b76894d350520641a3dbb19169819199989cb5652464376333314a40dab392722955329419291fa8527e5053f2bc0c52af6570d0e7a692921b5120686ce54a1068f1fa4490341c35bb2514a20a52d3e4a2f49cbf45ec95ab0915194a0e4f4a8b7429481c15bb219587711254a0c5569e6b26e2ab396a97c53d032a6a235673290b54494a2f4a56e8a52b35f6ac84153293b494b56a23254d35642356732b869210a581c2490881b9e120bd6eda417add90903a7a0f0529f41cea3c1526d2761214aed9cd543546ab746ecae430d92ceca6925528fa8683097749a945b8e752aa420ac9499254c8bbbc4566429d52c0c408f13f53220b216493b40d3727b2b52a15ba20ac10296074f4aeaa14b118cce452a2e8cbc5da21b3b00aa6ba7a461ae712535a569320a848897ea15ab31)
(br 132
(k 8 5 12 0x8d296073726e274950ef3752af446937429375e9390619db1c9885ed76773752c94a3842a228d11181881a7481c464a3c66aa56285766f35040c6442cde6a4e64aa55eba4a48859092d0c582c0c2f66a2065af11262f67618a6d22482a5acf35a1433e7620c8545e5aa52722950a9b8bd2bb3b788937e93f5749fc860a7d958e71dc96cac24e6619f33a7874a4c3a53a819d8899bc0c2526d3293b316561dd37063d75ce1dd5d96d6c96cae7202fa369f330478ef5d0963bb9ece20ce704b73a3e9f3b18a3a6ba0897488d62da69f3781a964ad5)
(br 152
(br 110
(k 7 5 10 0x13f7ccb4464724964215b9dcdc8cc853b030618686f0ca7f07261738431ac3f8379852982994eea9040922244d646d2930cecee54ca6a573b081a68cf4cd74102392ddde061193e8ff37132949ac4c8ff2b49bc43b6764660613e5f9b89310540984548de235026b4885d0c278a524e9f494cf4242f19d8c996b565685)
(k 8 5 12 0x2a240a0ca8cdc4de0725091309129286b2249e9133b41c34466724466a13781ce64ae918212325183373089ca34ac8fe2b3379dcb50a01ea74ee8bc94275068574895892ceeb64ecee4dd27397c85b6533b13a94d349091796cade2d528e9088d4ed1140c31a14d62ab3b08978c0e5625a1ae066d3046aa34969e2890da4e9aa789d285ad88ccb4ad9dc4861b030fe4653a4161a6aa142dcd24ad5b2f84488f266b32b818b6c8676f1418d50ca1fc5f40d3b95bc52a45c40c0c851d224c859ca364aed))
(k 8 5 13 0x1bc774d5f31b4a4af929a790fad9214a6061f3354a66ee903590a24c6b78b7653072524a478c86ce07d378fe4b2232d0b5ae953299b8274893bc84ed6e8cf129a79b494a5ad51da485aadd358894e440cd6c1206c922283cb4555d2b7937544d58194f9c953290d6123591ba85112a9af89d535e32141c34ae8c720442b553da88dd96876dbca7ade839c8a8cdc3c59e3c467a0cd6d510a7c92add948ac863aa6f23561b2d0dd378fe1ab2d2bb673586ed768ef1089788c1ac9795490d6ec16432b1377ca224dc748ba1adf355949113e4889297c9113e51e225d303b48478c223c11f6936985aaf9968ed132266570d206e9908ed3a4749b552354aaa56f92565dc81aabb45de9e1ab031ab5b73ba67325))))))
(br 157
(br 112
(br 132
(k 8 5 13 0x9bc05290a547aa4972523a53e4b9014a553250919b491a5e4a256a540495840a95cf351d3259b9374ad2525692ce68abd17a17b254b53e27c9692d0fabdae92d1a48c5e8bd46c943257a2f51b39a2891c945e93f2d14a48d255e9232f51a0f2bd236734524a9692343ebb3724a968a525a8dae8a523446ce68a610da43c4686b5ec8eba41c9f9ba151e0fa4e65a9f12d12d34d74e64b6728d63b14428b50ad9cd7a3682357b6735d360222496b14b3a7259d2e6b18a23c5f57ac5ad9672bb37418910ef5b0ee18d7a23448af4d36735c8e4a0c2bd27e9ca434d2525b24a2265ac5898316b6b28d72d0a2cdc3168aa3af45e9062d66125a56460b2930fa8552d74234a528abd9182958b2d2dce656d5)
(br 144
(k 6 5 9 0x854e42491a2948d448d510b2d499f44b9aeed11a27c8d4488d76852ba66e396630f17a5a852af66e26e4f8bd469ccb91dad78984694ac74de4b11)
(k 8 5 15 0x26a529ad5204a49a19a168214e38a151b390b917293a08bece54546b964a10a52aa61e07d7284b54ca626ed0d5132dd9b86b9c54d02268b256ec1c26edd9a8773a65b0f4884a68b250e92f66f0f26a62c4c1ab353e84fcde1f6f12906b9fc960e4d52589a5d6af91299ca6a4e44fa7e2528da2ad42e672bd92848e72d502169b236ab1626152236725166e4de832524650453e834d26f454888520c7ca466b5ab544a89e9adaa09ea44ef674de8add26e27dae132a562cb6370111a24a975e8bd17a9f11a98bb4273539884cd4c4c5d29f4491313998b1c89d4dda13ea5202975ecb50a14b4d5489710ac52ce3a67e2f453a368b250a9528a74bcb56a14a26a2463bb427ce67d12a0a94f9ccfa391310a5ae8a59c96e275710212e4b10ac746a9dcb11)))
(br 82
(br 98
(br 120
(k 7 5 11 0x10d3b4768224d27f3b61b2b21a2ce8993f0d9884ec343b93f379ac6c13a730e69f958d51f2bd1051166a3b6626925882a3c4a9f49ba029d3b50d2dc7c29a989a480a7cd58d844906d51061c5129f2f49895938876cc69a4c5aa6989cb4748e93b881c24848ee36a4496a2629b1b81a25aa13b034adf2254f91aa89036b56367727c419f2390d61b5aa911063b43d4490922cac84ba4d325)
(k 8 5 12 0x9cc8c5493b2522629b538d864df51e27d3b2d2062449960c14ae888cb41dd826925a8d818c91319baa72d13796a7d521932d9cc348183bc8e721dc9cc7c3fcad82f911a4b44b69a6954bb49a8c98882a66f358488d4444e53e244a922281a366f0992ba49c846c948fa2681ce5f213325206aace6022341de729bc0487c35220d3132ce8f8839191f9ac049c9039bc358207398c365a1926924a7724a2467724a2568f2d92b649a6ba731060c66d4a892a03233bce49b8afcdd2d9197b33c4e86d46ba41a5063b89d3591a9192c0e12d5))
(br 84
(br 53
(k 7 5 12 0x10add3b52112198cb44a5ca5552d76c4420c9108531841a44cf1fd5e1a2e45c931b69f495cb45cc35ca0aadde53071211cc944ca1b5713f94a424b565a8cadda6912b96a026e8ed41d3140476c94dd9486ea024854d92c0e3612b92bb58e31c81b3c3f0e95b8de40dba1932d376035724b0919e4a50a6d86a344b6022444b4909847e244ef57868888e70d7491f0d25ccc50d728909ddba9f)
(k 8 5 12 0x1063f0831f9551a0fc3488da8bb4c2731ae2551a41c8d27d126316e1a547319fc113a993ecf3989f0aa5d1ce4353e613b886b9ce921a234d22275339b3cff1b2223b476c852d1da74c449a0511761b2b05539a243f8419598423dba194e63b4dd3ea22222731d2154e683448fc444e6194de256749ccfe1cc7f419351a2246d18f1308d20a86a44c26f11b32a0c89a1a1b5d27f738489cc0ed63cad1a478fa6106d98a1a226493e90347876b5c249f476a3c721061c4e76507d4c5e281a1245959fcd24b))
(br 91
(k 8 5 12 0x47cb92d4898bd9297309131928b927a9f8fc14889119c92b94873c1572e512e1ac890c28142929252611ce898291f1314f88d94c15cadd25a5c92547c8fc8488ae440eaa96889cb44187181d56ef29348890da076c132ca51aed111494445ca76891929ce8a5b481c9652e912d348398ed1a1828139c738da8d1822f83f1d281055909a51a7306d2282497cd22e49f1ca693e8590e66946a5c5c8594684b68abd73846b94e711a5d1cf2d34a14d6084909a6d552db29a48486974a344f4d24cb9cfe1ce39d22730e75a8e748c0c375da4f86b73a15130d0fe2e45cc7cd647d314493144c44c36429691f0855cc34869211c4fe0e512184b620e86d4cd6ed17a4861a4364ae934889848c6c44cc61b53112adc0dce16c389cc4952d21280c34d237432cb5026b06135a253ef1)
(br 154
(br 120
(k 7 5 10 0xaf90a40c1c83a42414e92f63f5b07d12180d5cbd3082f5926920274b550a6b2121ba9f414139beb75ab018f8851a4848613493144a7c9ba12f986cac5e9ba46c5ec7e0a27c309141a6529cc960e47c83a0e1e13b25849c4878de3b842b240e6a6452bed50d2f93187723e3e553868ee3643c6aba4bd0767391b39c725ed4c9643486be6567f)
(br 48
(k 8 5 11 0x4a40eec16392d1f224ab594d760f052562451e2024fa250a4b4648637cd7ede24b07092c1cd631a7c41d01abbe6730d137848bd1535ecce0211b928898fcce0a125359573f9061ae7252968c11927f4943fc4e7243cafc4c234b53e86507ab53f905f20b26b2da7f2b627c92a3f551232335cce022266507d95dd4485238090d2764b3384b5443ce7a289d1bc272e78fccc4ec1e023260a10d49a3451527071398989383a7495ad5f2dd)
(br 66
(k 7 5 9 0x4e647011cb052729889bba60f0d21a5a8836ac243f93744cbe918c92235d98c6c4785910995b553a56c265aa4fcace9448e91ca74d94449a482a1247e26e73896c7496d3a6224a4d723444b9e0a1d2535ab392ca1d32b46a0d25868c921a6921ae723e24646d58092323491b9c869238088395b56126b)
(k 8 5 13 0x39472d94a2a229892247d1172a248690d4453a4851172b244446a9fc6ea226ad153a21a8fb5582f921a5e891c05ab0924a7483f8e5aa071a28816abe44adab094e874c45ca12395c24e51cf0560d7492886cfe264ac449f4e90893e98eea0e534ca447888d161ac9222e90e91cb654f9c5076f01ce567d4684f8659596ce20dd2d9c59e0be318633497a0d281396564b3f90124434ad45aa3c468715ab748399e4a53ee50911232d869238090114734cac9184b54d697101425ce12247c3bc8d3b133a42469a245554e85351a4ec8e270113a276b62764a8988395c25aa544a2a4c8911f8984b0c65b83a74514e646945234634ec05ba4fd1172858cfe810fe749ce891ce5152691304468f96b87f73a761b39))))
(br 70
(br 168
(k 8 5 12 0xe90dd7cc1c76a631323e515bb014244c5137c864a429cb5423e06dd808731ae5f82c6c388fa1c51e44c5f6390143daa154389b439d821f2c1b6984ca0d5329cc4e5ba47daa414e2614883e9cc48652ed1aa6ebe48f9456ec0509958246430326f0939443e42ed7492c42a7a426562132b90887b5447ce77cc144adab090e520684b552321ad90f21f2110f6abe43e52983c16da3e44a5cb0525648c85ba11f39df3050c942b74326364ae3e4acc990b56026b12d1cb370e6dd83839cdc3f87f49994da27d061d2730d2309125f8d8551b42fa26610de3f86e985478387f4189320cdb2b1aa3552691083b68919bba49643ce91d26909690ca4398d2f92527c895c86ca8311239e127cc04728f948b74d70d)
(k 8 5 11 0x12d24b314e43b627210aa3b4da0e26f4e9131538991c44d265f206769bcc26528a72861828972068386a44435099284ecf64254c90a4b0d9cba486886b3ce649488cc44e9130d1039bba4be0cb0d41511081a75baf9206e925c6c356424452320b6d376623e5091da31e5b11838ed41441522dd8f9212429109d8d848d9e428309cd1522dd86824c9f6ac24379129d272275f36d08193ad584884a073d14535e069d7ca448693f42890b5486a374f81ba64a6b))
(k 8 5 12 0x48481b3c1e26967d4cf9018cd2ed83a5a43d03084b56b731207014ae422026f8f9ac98836b546f809013e49e9374f602d51cf051dc6c4c5e2379ce3567e4dd21818f11db2921ed5252b29f24a67f47226e71c878bb57a1e31f484909458fcfc90c0dd20de730df533e6564b25a0f134b3ea651df23e42259e811062f90335d9e698d94f18c2e82f89c8a37a0c3191f6a91f73c04d653494a433f12934913031cebd16a47de2e925a1bea625a78de5377ccac970d))))))
(br 92
(k 8 5 12 0x11f0c6890dabd0c124cb648440d230d64886a5248c979ea144f6564f92313e97359f60ae50bd78835a0489112e71824c9f478af4515294c9655ea161a12e07a9f499f40d6898fb042573dad8e790a160add0f11e2496be794a8a0c7c4abc51243492bc492a545162224c4bc7dca7d229250d6c110392941207293eb94d2ed09510a1ba85a091b739760a0798fa5488903929143e929107254a9a5da1120d67d5a8896ec153ea9)
(br 107
(br 70
(br 37
(k 7 5 10 0x12574a748292b8685f25c8685582b0476aa486a749a18a54cdcd299081c053a1531376896b14971458f8c53a65b5f86b244e9da196022d61a25a69182828c186c0d8a1038dc0447d31a696b05141a68b59bc36a2d5)
(k 8 5 13 0x8186962be42a6522a49c9532583bb42056a6090a1fd8b0508549854b3c54b24fe33c3c8da2a4d241cc72547c3441862c0474c343261a32464c36067f678324d2cf2fc6c24af91520c76293b3918ea992bb60e24692d048fcd49294132636c52062470392848cf6a2123358fb56025144bcb454bb48d96a31d0ac58892b12e535aab50932f91f09b29ae834c0449b552e4c606c128a0c29f388f9a6a460a4e4b7aab5127224ea3291419ca231b1322d48a214934e89164cb48d939546522242a622326072946eda8325a324aa324d25446adb682275230113a47e8a2d6aa2765a2d54d6a8810ed4ca149336c961a6b))
(k 8 5 13 0x21532ed16a080b3d330390826a043e92e3e19e4b05ac059e818db549c898903530faf97892d1f242a641f32d1d88d974b61a496cacc69f828429a47890a3c4d299113af9136788510a690d24b4cd4dda0e988830cae0a1f491a14c69f5a85a89bcad830d09bcacc22732b42c4c30460ce61a1f296db6267f6acd40d2615a86d1e2850f143656214d66976aa40593ba760224410b392ea261a11f9a9354abc4434ee9d7c8892d491236224baf182843512c112b390fa1f4d2a921a4d4d28588854a062f8868d32b21b033f92c929f2305aa414918cf96c063625a8519e8da0c678c996c0482a5725869ad32c5))
(br 132
(br 106
(k 8 5 12 0x98c3459c4fa757a40c3e6069d48c942d64215b90c0490c349b847c86024dd298692c5e93786cad1b5112548eb62f6265d460d9c989834f9589f92cfe0ec4baf4e90c1638aba1ac14f9ac5eace48cc14e84a97ca3a5d932b4686b2564acd69710d60ce5224345e9371fc3fa0cc22449faf4e7130979b8608fcc72b25644eb65b25659e922472b2684fa35066b3ecd49284a92d5f9181e52b233e9250e72319e1ae4685137919251ad9e913483ba0c304ba952144c4b635a44959f53e0c12e8c673246429010d325b192b2453a40c244db2b18d926b12559c36b24e62a2734e459e4a9592b3ebe57a48cb3cdc4de46c98192d1ac5)
(k 7 5 9 0x42cdd8a8d11a11e7d13e8d62c449693f27d9e5449bcd64627c9ba344f9374697cfabd19e7c87f9a854c4c27e270d5a88d4dc20d6e46a460a0852359f2114f3596e9a8819acb748c945b9379ac8d7ae7))
(k 8 5 13 0x428dd9ca34b711a3897c3c5aa5ba0c4693128464b147e5b9cc5485f468c90cf27ce654a35ca0be732a7390c927ce6c56ac6c5b935514f93544bb967e1e2dd12e54b96621517c8c13e434a0ce620c739ab4d9c8e54ba3472aa61a13186b24788809e26939b558a4b0974c9ca3c49898227e724ad358089f78b558a5b0f906d3198f0d09ba3656264da7882f8c693061a2a35f2dd1262251ae528a2052e315e2548bda98652045498af1348c11329710349183292a51aed17a2f4fe252ed0fe41be4c23e50d9c8f12f58ad5258ed35496cac6eaf45a9c4378ed4cb14b67d))))))
(br 149
(br 112
(br 66
(br 53
(k 7 5 9 0x1410ae9925b4d28331167a692d39b74545324e4554d5969ce471718aa08a7cb69a6e89cc8e2e2941cd39b2b7452cb633010b3bb6522f44e5459188d2732951682ed92826b9643070d248d1a2468d9ca5208396a945a92116a6d5e94796c8dab09)
(k 8 5 15 0x4e63212626f6534c94a08c5809658cd34da11e748636bd24524bac50aaa9462aa3238483cce69ad522628498b1632e54689cc04919079bc2412b398087305f9bcd612d5101479d20a27362c957a143291454951a51d29a0c1dda2123251e50a241cc6d5ec8c8dcc5fa29cc70c2d51433121280873409453562e35489a067e152fd989b43149898b1b5b8848c6c54fa248da6253519808831135584a965a0617ecc5ba3b226424e529afd226ed07ec6e6a9fdbd121ae41a7c53626aa90996b554a4dc5e9db41226aaa060e2428cc4c50692fd25a8ca2f399884c8617ecc5ba5b))
(br 94
(k 8 5 12 0xdd125a2a430711a3e4fb131fa4860e3162624b450a2a349591b56135d0c518a618991e3f57218a7492244d452c92ca79ac8b91726ead92b238487cb16267921248509309f5aa11345e4a8d089c8cdad540ce444cbe294d5908a514a96b14929679ca26f90d62926b3147a5355b24b193689b94ac596c052205cc9448b54db23145969679ca2654636f97e86a9259bbe44de6a7ca94359257c8f99b89524a8d06b3151b39a2846a435d6ac8e1273)
(br 80
(k 7 5 10 0xfafd11a48e32e50f92db54469f22468d7288d45dfa09348be43ea2efd6a8f48d89564844bf449652ed46aa426e8d4a87ea55da2471924611ac911b37899318dbf5ca2dc929220a337246128d628a08958d8f94096daa73)
(k 8 5 12 0x44b1448e26b518a5ad74226e5468832329121289629cc3b51e5aaa431532264408a562a447a08962a444788f40ad4449091ae6d4788f4cd02a53082258a91112628c5808d584844a0df2a53996c76a5a1db214b4fa1255ab74ed8393505f3ed1c7ca6b1b7e8768dd535fa952124fa9448e4a7e925838fd89ad47e8fd8992329612d5ae88d1ba535357ea5476a945952a1da44d03232a34d4a44a6262b46b943e481103310fd2829896df27d8989bbe43cc8c3ea9612d59c8134be8d089b54fab90f922f55375fa3f444b546bc94da5545f728ed24709ab8ed4242fb96ca951da4246d6a8e54dc90a1333092944f98c9b6ca424479096a9f26d96a94e693))))
(br 107
(br 126
(k 8 5 13 0x26e3e49c9f3372e9394e9da3b0979b8a89363e4b23e2374da49ac7c8976a86ad263e1191fdf23b509130c69742b24215aa2734d7c9312d63e6df2d2631f9a91f04496e82224b982cfc96a3f3176a7c4d49283292d6aa252e69258768456a925549a4908b99894921a989b45ca24ae8535a6444d0a09146ce48ca148cbb69a51d0d09d2928d4368a51e13694c66a25c64d1c9cad73726664898a15330d13142c668227f371729bc644a91aa1084a5e7f25828c11336d28eb92629ac249088989a843e89fce69a0967d2ca855be422436f4dc326db3f13f469514ccb61a5f6a8971136ac348690d9cd3444d1a6a91326a9d21ad53985cb552f47089348c68296b0be82dbce61aa32a1aa0dce722dad54bcddf293)
(br 98
(k 8 5 12 0x14248e063b0eda49f20d31b0d30d929ac10b4127225cde1a3060a40c3926a671ac81a75f226f032a28584b54515f21130344e1a2848ca143590a96c8c9c90a2159f3584b24448897690924b0511254bb4d21f42460aa48f94a9ce3e424868cf4c52384b54988892dbb50a9f086aa503182434d2819fc964342750591c0c86a14d6991aa1fd2586a46262f1829051f2958f88ccdc3f91351de23c4325e305b687d44e324907f44e1a1c4d52268978d443491a1e2693fc965aa5)
(br 140
(k 8 5 13 0x1028fd04f907f4981f5f2939bcd44ca14a39355350a09fabd342dbe446b1c7ca74fa2149692d679fc3e65a216ca3e4b66d12d679f22747ca9a6d16eca7d9b8991326d14d4baa435a04a6a1572a529a8690d46886a3f3548c814f8a2ba44291f214d22149d10b374693f0d52ad44c87f608388fec1949252848f90aa524a9f5a89314d81be42b8614289bc0e4ab512650893388932baa19bb04638619bc251b0509d5294d42939205725244c94a858293508d50d1c9894752d5e26ed)
(br 154
(k 8 5 12 0x3c42cf23948276835992bb49c9414b5db1329226542494529feb21835715711b1ba4a144fc7e8a1329f1413f91a9197c24682a1246f996c149886ad56729b9512262366f4510a274fe13b394144e8ed1a21452b048d1fe6f5749a3e10a992a49d2deab8d5398b5274ff69141a3aaf07122133574e8f12744e9e3579bbe65b0d0a3aaef94995725b3926283a151a2ae9f2ae92a360a2341c50a9f5a83e8c1398f9276723252e930be2af2335a143e52a4dc46be5822545aa265a2d56726e326ae5f4298dab09)
(k 7 5 11 0x60ca4aaa5b4710a4b4d35301da26f14dd26f910d1e24a61a6952ad4a38f12661a26496a9626ed2123e481a4b096a8a2c95137687ca832d53496c4c96a9b2510324c51df240e524a6caa51d8a52d4973786a34849091d2a5928215259691f0c635a144dea26da687f24a98a351f94a961a23f290c796c945090a25c4c4954142c35daa9)))))
(br 132
(k 8 5 13 0x27b252330d12549a7c2158a40820e9ecdd0b5752cd4314a2c64436336534937468a58b839c96461cca796c25ce61cd3f379aaf49b93794891c0e8a25337a7921325233981ad92970fa324e63e43e4e69d9c9374ba4ca8a924e59e48d374baf439a621a54a0e72305f919a4d68529e26e85ab83c435992852fd3e5a3c5371499bc4cfa0bd4e8c1aa8a596d3ce6639a84aa7caa8d64fa5c1f291ce409b2335a5cf212a1ac7297414a38489a4db2339af498a460c27d13791ce44fd221a5121b5493ea5cbe1f46b05c9168f0d1374aa6b397ca4c1b48939923b382dcfc8286b91af464931ada9e4493f324e72d2aa3ea7e98d24be5249acdc39c8ea2857e837bc49a9cc9aa94528a5929a478889bc491a6b393e882be41453a1b6732339af40912343595eee7391c0c1be2644cfa22436992224d72339a158ad5)
(br 137
(br 62
(k 7 5 11 0x9a849264a8a05da3c44b9e2ed0973c5da6920e2ddba53dda8d03fcdd2e294652629d9cbe44dd397c94926f397eb55261028d0e6f9073a88c2264ff0d1f2d510d90bb4969f25a8f93b6323e49162bc57a4b25a2049d8c9fa2f45ebc58a06d1e221498c55ebb6821269aa942063225e82315e2ed078bb632265faa1348c509cd049ca6e997ea85aa1fa6d55cbd2721319ca4dfa62b55f25b)
(k 8 5 12 0x49b24992a45e9262f4968d1fa2728d498c91fa5b42cc44686f10216c38a4eca570c57890db29191faa131462c348e690731f83297c8549886a4c968d64b9421b4f9c9392589cd34f9273312722da85fa304338df39273013f444bc58ad50dd5b9fa16eb2b74d5428b716e931f2bd86ae41fc30b74eda889f8e50fef1abd452654463b9410b5154bc412aed8bc665a1066f0dda8cdc27d52f10dd4689d9aa4c1fccabd0d527c2750b5398841a7cd59acb61a27292bc42241134d989a5e2ed2f58aa5))
(br 92
(br 167
(k 7 5 10 0xbda98854e6aa21439672429b6830d094a15ca236e530485a0c143760a10594929769a54aa90c18284ec35924a4868715b50d499a54a071999a44e49d49cc5da1e48520642cc4429c48316e3e9655e8bd0e23ec7e0b5316a1f4da5160a325390e22653a5781d05bb191050fa44a548caca93768ed4c886d9454dba9cc7c8c8a9c7dba856497a0bd86a2f391058fcc5aafd)
(k 8 5 13 0x14748c8197a42c346090d7690520b29729cc3060a1418fc15ca504306f729495db7707d8284ec8d920fa1c52669528b39f4a086154e0b1f13210a1c52630a078b3e9032f44990ab78697cad86140ece17c4295452325223c41c5269d7c9cdbb190f98687c9f464b96321cb19bb8356ab17a4967119a6adc5b939768ed24daa738f923414d55ebf43b60a29454592e581852b750a27464c0c8513a0994ed043e89942c15bb773188520a8fbb44a9294290d10b193488ca16a6e510a253192064a50b0572855606c11cb05465db775b842adc534d2448856ea9552534932a69916e7c8534fab7768936a9cc266a6226428dd25fb31))
(k 8 5 12 0x639e296c148c9da4660b031da1cb19868b711ae5829572ae82c64a38fe3963239476c36cb514995341486d9486b565a5dca69244169a8d16e2151aed81db40b794c661a29f0d82883a32ed18ad51da3555162834b956e5b21a548b7b681fc8a6ac36a28ca165a4652343486ca48ca462334d78882c6653772ae21ae5a68a2c6486d448cadc60db6528d3e606830690d23fadc94c65ca4e4b711f90c65da950234c25f1ca23523514985963294d5c4c8b21dd1c354fb4f119a8891b2a52734288ca424fa144668a4cc7e0a21aa921a20557a893b1948c91be606dd))))))
(br 141
(br 112
(br 110
(k 6 5 8 0x4053129f2d262504fee72322e74939ef22a48515242d5c46bf6623b14a498810a29ca4e620dea50912165a810ae892d8a49bd5f1022b89339cbdb39ccd677)
(k 8 5 13 0x1aea51377ca7c35d4a0faf94fdbc35e3291a1427dae27e269722680aa411aa98b8d74dd3f25098ca63226aa50c9aea9f298889aa228908dada842a5122a6af3189b944c6262632d14f96c95d225b3725b251425ac4df227ab510a2d54135d2602d511a27c8d728771016ac8d224444493146901529aa232a52d53f2d30888a34b727a88844a34a596d6c771358c9ca9f3989692da6c44445174688d46492a5b0135c8c2352d8c8e99ccc50ac51251aa42ce6022144b6026d3992d39c0d662d6ce6316269f52850603170c2889254b60273143134b823cda5ac9492a024066f2d7caf44f926264961325b096d705b07da0cd6b6a1448285227d7c847acf3710b2d09f9b88f96a5c5056a6ac8e022f5171ae13246a8513412a224c2a6c6a1a0c8c23512f99289f35c18e939baa61b450a544bb54736d2924d5529ed0662fd))
(br 107
(br 70
(k 8 5 12 0x1927313a10341e254a6717c434fd3689ba9f036a95c608e62fa7c649055096f1c54529b4f2830d29228a718cc1606cf048caf038090d8890327c86a22a38fca3863d1c7e85028a9136c0c7e4fd9cbe27c9893e6389f8f9a46490146505528c920aa563a146aa1a5260a414b6a634d1aac91f882a046ab24af03a88c713f2d47c2334d6794d15341282e929a4cc16b703929ac2b87ea0b1fa88be123b38792fc458e0cac51d26ac943560286a0b5121a8290d64886983516a95e064b)
(br 79
(k 7 5 10 0x4a519529522032307130a950a3a4105adc954a918f9dc8882258b5b8f84ec6444b16ae5b0fd6a9552466588808952b165af11012d65a4461aa9ab8a8a245483f48a963e6b23e082cd64aa513d608d514ac5a8d5cee274488858cb14be44492c1488aae20e0b1914a296024b4929760a4b48588b144196788bf4b77b)
(k 8 5 12 0x10526a46450cd60acf1356289acc4cf1fa9d1119a8cf96860c4662c52b8fd4d47ea547e9056086998b14969912d628cf19f310a6d44d647119609fc40e5a2448978b161a33c536333d4c48f8a91fcd44d6324c53578b149a88fcd48fcf6a30521a4363240c38bc58a4342a50b215344150d404d6cf26251eda4ba8cb4d2a50a109d8cc0d9e4c47ea744c50a494eec526a10164a158acf18a316226389d8192d3341129206062b86794b032583bc366a244928839cc049291396bc4272658190d20b0335a658a33c4c65a3ba5dfad5)))
(br 137
(k 8 5 12 0x8fbe44957b0d1929886f7388510a41a34762648caf4eedd09f214a912c54ca51a10a8fa343789cc764b944f90a272618689cc7df21747c986be1428d1267727c3099e265ba27d128511f4fdbdfa09680a344289c2667280b1c9f62b546e95227c88cf5fa223371bab72a61a192e51024e8933bb747cb5662b90d2409114c87cb9c435ce612a58e244d51ba6a8d54498a991dc7c9324dcc56ab1cb67d072a44ce1f2bd3f8209397899c5b4f85ecd4a93b93d44472b1c67893ab8c73896cfa4e4f11ce7c8614b55713af91190ff57a6bc6a6dd13a4d61ee59889916af90692269ae71539ccd4969221fc2734d78a24764fadc3686d0da611d836ce49720d228d08d3f89ad44e53483f9b4c725aa61a3c43c4e69f09f78cb58aa5)
(br 92
(k 8 5 13 0x12320b6312364a0a55d4ae50e73e4d61cf638f8429acc919230a047ca94aa102730bd47ea62945f8192c309bc1f30335a4ce2dd039c7e0a86852c34528aca7e0b3d29a9283ed7633297287ca1b536eadc8c992264f96e9016abf48193d4a63e4cc47e33296e92916e3950a548549de1a264c924e06dda08a4cf5ab4f0c21ac8e06b36b249d21f2972840b244a5322066b64a147c8f954cd6a51023e54a556e88ca9a435921270394b94a9b756e0c221a89728e76ea95524444c926f924647d3e534f949b55fb31)
(k 8 5 13 0x1190fef10dd0ff3718e6b4d61a8529b2d09f429d31108cb7529aba6e375f303025c351240d3a27d239b886b9d0311140eda5f2672515281b751f358a6919a98a2b75f3031cb11ad88682758a3f7c967739dc628e5868446b63f2225f35a7c5346ebe6b6137a6c3446b76af03c59cc928dd45c4fc7e1e534f11e28ca6e2a5ba850c29bb9e1b6310d54a32445d26e854d3486a4446606dd094d75ca92ba51a3145451a62c35ab4f)))))
(br 112
(k 8 5 12 0xbd17add1425ed046ea225ec846e9aa234a107ed869341928811aae998848a94810a5398734bd143e454a251a2454ac713190b565a1bb3114231eca8889f2dc77a0c967f0f1071aa83cd64a14ad541e42202b9172a29cca792d14abd17a6ea068a0e748a958f358c8bd13ea523452889968a711abda2a048c8b52f64ab988ccc7ea5a202495428d44848af52d528d50ae730bd2b93549497634b931495192632d58c508998089974a244694a4c5726a85714552a022964b81bb97c354ae2dc80a2702734289ac045289f445720897ea34a563c9553170e7318a0d8e2e35c848966ba0443df27714a5e85ec951ec0c5e8a494f91da5ac44e71414b9251fb0142af5722432d4943b8e7122bdb38a4846d357b6780c2492a020bdb1c9501c0c5dab23)
(br 107
(k 8 5 12 0x9ad1482c841a51a4453e27488a94b72518a11a62c445ad064b031da355354c86ac0d4a2041e2a93a606a510796a7d359285cd043251a31462c951f2d88ccc889035a888a958a206c54e8a53b57241c9293e29b0581a347c8326068d848f90cb0388b168a10a8108098d0a13b2581925131abd460a8d24a06498d0b31207254692d1330382b15ab230f14454a445da20ad51db45272f9468f1283010a5268f94685364a8d80b545a94a25840d149884fcc646d546c16a21ab0114a3e8449334546c14265aa41d3b2512d7889d58daaf99a8c9192910851f2d53183948a65fb1f)
(br 132
(k 7 5 10 0x1a606a511a1039ec454ac52221178c9ce5a9281ce469f0c58bbc66abd0a2a34bd998bd8b8465355ec5c8cc8c96e71ce4e834cb58a28a1228509d78a245ea5e6b171fa11afd9c8bd17a7317aab8e7510732157a5f9ac8e02103121afa951a11a892a281828bd9accc17a9f0c66913b034683e6eebd0bd4ed745153b0362c8e4ad5)
(k 8 5 12 0x1fcf11d23945ba15061cb2d2f83b9cdbb0f0c7468f1969ce26af10a9a8846a4499a2b763f051236ea4a0df1f45c728d2a924a45c82c86a639463c169a8da88a2a4627b4f8b8f109146a74bee50b490a8d07ef939b76322463c62ee962c0c2745fa284ebb4ca3144eb94a974c446082f4a576c44739ab398f8fd0b7a08992dd124e4bd52c7e4a44491c150111f87a223962f251231ab398f8bd3e64afd0919f4b71024eb24a57284c93f230c940ce73314d9c9031ce831f6e9050714891f1f2409ce06dd5ec668a0a54fb942154a2753edd222ed0f240cfa408e54298c888829f44fb754aa927e2147390b056e88513e40c15ca0fb1176adc4491f889114282fa5c47daa854cbf662b9))))))))
(br 73
(br 133
(br 90
(br 137
(k 8 5 13 0x374d50a542d1c23296a6a2396ede4f5252127ca4494a7a9293f96b86968125a4b58e29daa3e463c654b5d08552852c85aa123219ebc44092920440b54b6354fe3547ea44c278a84969292e49d6e909485aa13b6318e485aa851358cd2e8e26b511bb2d2526aa7a5446ac266a384dd96d2d0225a40b844093a4ad7994b74509f2d5ae9194ec4ee42d52433d789f4a396e11b4d1fd4a52c565291067f52a1494b05ba2d3250a1b48831f6ba2965b290913485cd6475428a5aec85ab0d)
(br 112
(k 8 5 12 0x3ecb44ac958e3a52d9497425b19528790f2dd0fea525a3c7c852ba6423e4b11626994b54969374b63209612eba41d025d2127cb543f9193c93b5c86d1fd4a8f9292d2ba2775d7cc94929698cb765227a94b746e8a1a454a4448150c94948a114b0992b547b4b24214ad52934d14d2ec65ba1438ca3d51095a0cba3e5aa374f907f1e5f2b12586b1f24ad118ca3d4b5d929430968f08f92b75fa12b11e4692bacc95f33b96984376521ad4392811f194264aa514d8cb769e17223cfe4a60f2514b2d3767685)
(k 8 5 13 0x24b29242f126a21a831f49246d2d4968ef90d211321788b4c95f22143c50a69948690aa974d2f106f2ebe4b6dd09eca5216a89ed441a537446bb29484a5abe4f4722bb2946e6e5b20e9b9fe1a17485091358b61748f25c0c4191e23d0a7f92ba41f632478a8c35057383ea95aa46c52a2282b9ca5892be54ad51b894a4af91292e90aa51f25296c948c190a960d32124af952b5676b911ea786d11e428215726b81d3d4a29f6d0c110b2d9dc847c8b90da48a354a40cf910659e8e0d36717246c0cd6a5a5c95aa244c107f9b8a76a94711f3508d6ac0c8592a95d309)))
(br 78
(br 82
(br 63
(k 8 5 12 0x12da1c94f110d11e4861b5d4cbb49c9398da2226f5d3565250c5361af1909732d3554864ae90492161a16c7485b2864b909370ea5b08386976335f0ba839beba273250c79cbe43b85f42c368ed7042cb4f1049a6ce61a3e5191dad71f24b6529cc36ba2333908d92846c961b4ba3c4c1c48988d92d1dab090ee3292b4286f8186d46424982e90a217f161dc4b36a65da44c7c9e36d13b789f248cdc3e91a78ba5aa4fc89cb4428f108b97de3594cc0dbb31)
(k 8 5 14 0x12b24a89889bc6634b1256ac2476cb43b460d9696104eb6913b4188f35ccc819032594740ec60c2d584892b545cb7478ba6761ab3189c8411f2584a62436324358237436a0d2220c988778c8ee660992f9f4374fa510a1c0eee1de123c44965a749e2d53767689a0e42391da21a90a2237c0c909aac1125368e990bb67629add182d51aa9088f36bb6623a53712325848510c1869b41da46268d1194b4650afce4ee0b2488dcde8d6b9130ee12e07251318988d928a3a3440cee919b8929dc7196be5aa4852d05c9ae4a88a433b1725b676464b946cc5dac70fa0da414ac6aa4ae90414c93e3b51e659882e91f3d11e5c994374b21753e328484e72b30386a64be751c8ed1da3b63246d0a4ac6f46c37a4607211d20e992ceddb392224e5da8988c92c9d86b2535da5ab2f96bcb496c2448a0e37476c865674a1289bc4e25b))
(k 8 5 10 0x1312fb547c8ee3b6824c52b6a8ed0c19887896e56d550c4c1f3250789fc3c8fe5b6ac4d42911220ea917c903256819fc6a92b3f97c4352b3fc1c4b50992be5621f4988f93ebf47c8914c60614c839f4567f107488417486a8f47cc0cfe1f4c1273317e96d42d70f92063051b0d1f25ebf5ae1fa8d13f2993378c1cc17688ca6460a44928c942c84fd1310998cbc490d54ea283033f64a1fac91fa994296dbab9))
(br 96
(k 8 5 13 0x42c343b495b5626a11fa6a8dd29627a86ce542d589a441f52a1fc8d8289ca9729242fd07fa8a43056ab5c4a94e24246c14414ead548895b748289dc164221b1b485aaa742ae431c9eae6324a49ba3351484b96b84ae6a8d07f4692b9ebe427713a6bc5aa4452176898bc4789f481a444ed132568cb5cfa0d53e91a4f276f141d741e299356622324acfe26b199c9479097c82a33516ba264f45ca2620e6e8d24276c14f19da1429d326a9370518ca1499a96af883234df036ba2612941c1494894e56726107f509295460b3d1294ddd27c92944e728d9d9b61aa5)
(k 8 5 12 0x78b55071fab10752544a942d77e9194b43f5722c5ae897687cb844b5f2d712d83ac5aa791aa356125089512a495da1f498bf5aab170826662fd10d6a80ef3998b5612b16b9b4358d5092cedda7eb841a4b625488a26620566314325a3baf9fe0ed7589050d77ea2572851ae0969b612c91e21af373c4176772d7c8d6a16aa4444daa1850904ac85db3b2724c89dd35ab137887703ba9d324b2533b0993f92d6ac4c2624ee9b1313b1c51e40c7135c95ab0936882b5c4ac3fcde067112d89871468ee194713fb54385131c4ee4b0752128c86f8192d6bc94ba1e32d1b440daf05389ad224fc35a44465dae105de5b3d2349bbc5aa14e991e24f65b5924a4965b3976cec1bd12358a8c653d27b211254ddda5bd3786ce6560df051ad22d70fe4e48d1132d6b88d276f16ac4d0aa5))))
(br 141
(br 112
(k 8 5 12 0x121142f90d7010a8cc442cb5620da6b48d42fd08f06942cc5624e436c8d422268511b110a189c654a28489a32a5488fd46488c7c142285fb5f4fc4d2ee5101495f21f4832186acdc3eb1cda1257ca84fe244812567d232495f2a12d874c951914d176567eb747e8e92f8fd22f2d3ebe42f91f8985ec06769f08d3587c9f47f6a9014948c9ce0b7257c9b51ea5308b924a1f53e58c644962e11a570faa563c8c6ab750a0a6ff10a408833a96c2f9ac58e4a486ce1d32542c5d2eb5)
(br 82
(br 140
(k 7 5 11 0x4f1a50a8d1c4429820e29d256c1999cc7386125876144f92d4e535d8c29b394696a72d3c429352af3d2076327c07f4297d3a94a35ca4d478a5c7c881a151a9d6ecc42f64a20c9116ab16ebfc0e27c9e29d10ab50854ecc5ba39c5b13e491d4abcc49ea229aa85cb13)
(k 8 5 15 0x3947cc1425cc17489d1e3216abfc4f8f9638f92663f131f229e4f47c9866f0d10d60c05aa40c35525639830d988f916b0d0f95ab76262d49bb54869aa55d117ccc48689cc35aa2d486b053b7cc4e6a7f1456a821b5d203456a8dd82cec4cc6b8f8e992bfe4223ee5276e988892ba5111ab0106f1753a6089d13ac1206dd9dc36723a4225aa8b863b9e9b0d0e972c4662494aecec42982325cb2113b86c0427dcb11898e91bb0522213ac113b1f9cc34888449f34586cc447cdd4860a888b5244c174bfc4c69aa396d4c4a1889454449693a41ce61a0c2b525df3139a91306926f3b86b543e6260f99dc349da43016a8ff74ad4484535733d8089acc4908f99bcec9bba61a82b06a28d))
(br 92
(k 7 5 12 0x39d82dd094b0489a15cee52d41623aa75ba5049d0fa89a7dca7104c92b102e782b758227c3a9057380d73d82c7c954fb0482921215629772adc2145359e9d868b50489ace6c182860864a1440d1f258ca75ba2428fc049dc349089dc7e0a0f35d86d7c4293e1ad2eb56aa344e962494b57c899c7ca388598ac5ca18251e5689c84a49fe2f92313eb5a8cf44b96917c2353f5160cc5aafd)
(br 127
(k 8 5 11 0x1ca3c5216a97aa7067a747d5e8b52c5bb1922e45d696088c9a56a2571958892c5c8bd3d1f0a4d3e0b2b123b38978fa7c6eac5cab722613190a858227d2b1d235531509ad3a142e5044c85cac10e589889a5c96b53e8d5142e5039c8542c123e2dc534b9aa484c174ad4d211f3a5829f1d2495caa10e95393a4b14e33c39b946798305509ad228d2560fb1f14d44c153e1a43e8a19889788a241356e284d223d12244509a683494692b48d3116a91a62695885b93a9914e8d0b5a0ac5ba1433517a09135a9ca1a4cac4d582304afa5e931f2a25355f8f8735456227c4c9134b13e9750cc5aafd)
(k 7 5 12 0x2de1ab51621cf290baf95ab74304b52ba4e94913f5d5abe66a0c227df2b51419a94b50662a17eb546393e222243356acc542e5043696f93c56a3e442c35ba143190e29f1422d4968d728a152c67ade374c10c1509fe1a0fa4ea8413a8fce54229c968d1c5f33513e4289ed244b53f4d2564bb782dcac33e5a286629fa5bf5aa91)))))
(br 149
(br 78
(br 126
(k 7 5 11 0x1471aaa14c4508a14ba621aab5259f40ba591f4919c93225c49562dd8cbfc3e89aad5f21f4850e61ce6a632fc2435891a685f4b8c1119425f3474c48c8f91f3099a96d42d71624c5da608ed4b8651f437a344b9c41f4469ac9e3998cbe1c444e46ed0854baf64a194929c44b895a6b5df2b9)
(br 140
(k 8 5 15 0xa11235ec242056a84885266267d0ea60a663a6d20fb13678c210a5f11f25588dd44df2a503aa64264ae51dce856e81250a570756eb9dca2c5134cdda14a67a3c39cb2a5e8e6b928a2b75f2b90e97c8a52840ea99214f133dba29697769ca7d89892ac612434769f2cf6b9fc2e50a296264c4b9172849cc15cfed74780a325849dad70ba91508c11ba4c46f2e90ab92f85c87f52a0c43506c110616ab97c88352a3c9624aa12470935c489ae144be3a4d77c836bfcf94249192a943e5ce0ffa3a15ba768a53e43fdba851da5d92ae4d68d14a9686794aff74892bfc2c42d9228fa7dfea51139c8a5a28ff12c296067f9ae4ab96e8c74843aa4a3ec4dda0a573ae5ca71)
(br 154
(k 7 5 11 0x608e73fc342d4509fe1a7d0c15089f1bb0d3e9330d691468e2ff24a1fe2678a1ad7094892cce72d7469ce4f48d39c47e8a9cb56021c4e723ed578a9483838a1b456ea62125a5a34264ff0d6b8970fab516a73d2c1c6b2a5a9f3989be42147f5e81cc968f12252d6a1cc4baf4d7929ac4b96a1ac7d0e6595298c13425b051a78913969c5ab09)
(k 8 5 11 0x495091da4264ad70f986847c364a434f9376623b5256b8f911f258492ca29ba356121830d0f992c25222767c8dc42b747c9331342ea44e984c954a1457cc3460b74608baed5c89135c355f240e761cdba11f0d35e4aa524a1f22eb9e1a76ae4295aa5c8e909152b564b0925a343b5ba78a5a25b21818a2c94515da90c1c92a43035c82dbe478852be65a90b542ab393c652ed1f247c74c85ab036b88bbb43a57aa2c95fe12c52d2da78f12d8972527e1b4a5b48a50da7325ac61271))))
(br 90
(br 112
(k 7 5 12 0x119232431fe41d1f2112d0badd8c9454d60e5b13792a423f6261b47fa943fe4add8c89bc95211fb131621625d52858c95bb1930d7492a2617aff8c9132262bae98c9740da618ca3c44c9e0da4b5064f06d2797c739027f2e852c651e4b9b88f3a44f5423d22624ab1376335d020df2a5a79ac6e9073e542812dd2c748e93485344f7fa3c90ae54a23c4fd345b40883ccc83d3490909969ce405096aa94d685)
(br 92
(k 6 5 9 0x1ac44e974d2e90add21a3e69e0a542c36a206b4bc150d21233c3ea5e7721129536960d2a5428999ad2f516aa341ff050893086b42a9c4294984a5daafd)
(k 8 5 13 0x1051e30d0589e242c3503749fc3e8da354748e926ea2be5830d15874c86068d0d5a59e225cb61424bbe44ba0cf18687f464608c1468859ac354a0d5a59744b96f21119529f20a12ec65025b3ec4c4f847cd67a27a9f5e9695892531c25e6b37468891027d12f6912e44e96a892913b42d46428d12e2a30d4682fa5cfafd6ac243a8d5428851d32921a849d26d4688d29a929b442b763215c2f9068d2dc5353382bf522214575d2a6842c2490b942154ae9a8a34528a5468856ec6474a42b71ba242d582bf4d24346a9b44ddbab1046a05821d48d5ba5c408b7418f111a5ba0d4e911622dcb1909f4962848527a214d2225096aa94a69f44b8fa12f29484d20bd4bd35d213334ca5016eadc1d52e2943ea5e9a2150d102950b7369f5bb191622129710999b05aa0fb196ebf4b6ff)))
(br 96
(br 82
(k 8 5 12 0x1213b44dd31508f17cc344851f8091372917263131d321768b91ff212524fd65a6d2c899134ed433786a347c93b7887cc152a484368fe95242831051bcf95c9ad1a41cf142490b947f85cc7cd690bb427d3d948973fc769ce464ecb990c14e34301ce8a8d273137c88fa36023c463a6e8d849ca4246b9453fe3e8d8287313e6aa149b9ae0fb457c9fc349d2114d6a2a361b3513e26f034682151ab973935574389139489ac4d8e8d728ff106e51724de6636b5c24435b5d1a9f0f126e6d6bbe61b19)
(k 8 5 12 0xfd4681ad1a7503b76a14d2ff1fa9106e9a5fe9926a7e8e5090add0aed12a9f023a2509388a4a25fad504b4486b428998dab7132fd6e8429c441512fd6a9a5fe1377eb74829cee527a2126b2834b25dfad548a9c28247e6a957e83e5fa3e4fed706d15d8ccddae8d8283f4c2242b73f4d2073a09d4fa4851aff768ed0fa3f521414d20ed39c851aff7288696c44c9190a349092112f37869216b94b1cc9fa6a5b89bf5aaa115d82a12414ea09182b76323b490a022452186b546e8a6d5c9182c64768970ba1e54927a45aa2669718ea19ce0a6b4684ce7ad50e6ed1bb1953817d3139a3442a8a1292da661a4849f12e8d133485ce1ce5b4ca160add10a12253d0b0573b942d9ca868a0a360aed5b839a9c7d1050f2d54fa544887125499c14e6135232670535a35fab9))
(br 99
(br 82
(br 63
(k 7 5 11 0xed2128d1ce809a472a128b9ce39dc2594e7234e58c9b411cc239d0134a1422eed479056b9c43b489b9de244ce10fa35dda39e0a611333d428b11c53b14298c4dca5b1ae4c93b12478a64fa1cef13951e3c483b9473c14e24b)
(k 8 5 12 0x494910c2738ed1da6113189b96a28522e25af11cb07908f11b6121076abc4ed12d92c24d628af120ae5096494d6911e235d92414fa859a92139c89b949086b1b5feed8c9c45888ba32732329f7690728a42c043686d96c25aae11aa82903838928e5414ba8f09a1860e714282cca4ed42484b844144ad34ba20b250bad747c64da2150524b09092c1dda23e12e1107728b9768ed394728309953f07109479b61b51142244e51437710b3199871212384ba8f36c64e62ef071b496484e1276e510992892c1cba232e5414e29110590883ca473ae61a4164a5355120a769516bd5e32852324664a0e58c92584da48b9518c825b561237389b4d68d))
(k 8 5 13 0xa172a342c5da729e408e731fa39b9562850769fa72ac4e64b0b1849da7286b9a872d4472a84fe16228b5c829dab91ab09469211630908d92bb412ca0a9e42e570c1c89a122c5ca35cb94d5da1fe58b945c8d6794690116309242ed16220e41d0ab190b95c25245890632692b91091316bb554226257589cc2e54e1c4691cc9896d62857ea240defd39835a1a1ace2d54880d742b84c92b8fe6905d4687e254729c4fe732326a90525a9bb5612385ca4347d2124c5c32d7e92c9f93170898d45fa4c498b849e5b5890539445dc2246e19b872a349964bf5426d))
(k 8 5 13 0xe2a50dd3e54a0dd7c8d70e73b3fc6b33daaa538d0c6b8a114a852d8a5214fe2446a93e114d73599ea538cd40b92da95ba535da06ec7d4a714f836a94529c5f3190fd10517cfa2921596d2134adc0b6909956e1d26d3883690ab710a7134ac5fe4842c5fe1b45896ce67105f4851a40cff38b554a415252dd1906ea9b3b828855b838a96332110a58bf57241c449bae7354839071ace244daac91050731d9a5fe40daaa1206829057f83763ef19a8d543486ba42a34d1fe9daa30386ca51a70929069169416064941c349d8961751373bc4fe2cea89b52912989bc41feb21ce530d8ca9522e5)))))
(br 157
(br 45
(br 112
(k 6 5 9 0x41c898890fa23cdaa584b54529624b64283852a7e22e517223cb97c89784897909071374857a96a7e223e5091ba4bc844088142907ae89f4252f430e59292ea1898dd0fa972a288dbe3eb5)
(br 91
(k 6 5 11 0x1bb1f24a5263e4951f58b9486890b96924a91f4c88521a6e9a53ec114d33e4a749296e8e906994b74fab511f13f2572a4441d6b0917a4950a1574289f13f418fa42dd6084b8f148c1442ac5cab9)
(br 63
(k 7 5 11 0x3a492c1c60c4425de260c15090ed3958231c21b4b98cd5ab130d74b8e5a8ac46a8fa24b034347d3a612b526e40e4226f0d8f89bb3c81c85063b45b5e2e50d794929436964b54d78ddc86a12b13e626395094143560e831ca7c85a6134b6ac4e6a0f98893189b1c7c8e5b689b9be521bc74d7e421bc888f116ab127a84b56d35f92c0e86a5)
(k 8 5 13 0x9735c608c1182ff426861cac71aa9d0977fb0626a11124288489d89b54fab50fa304977f83958f0709d4184f42a5d3e30483a1486a1343034c961286a0c3fcfa426ba2134b98c4daa25c86b040badd89ad43e8d5515ba9d7ca944a5257697a24add7c82eb5482b947c92182b742460ebd4f82e53e81b747c8e589b1c6e86910590ae5ca97588ed3943c5ca3952f131fe4453a445054fc7c748b1888dd7c9139ca1244d3906d32c258e14d27513b4b546e9034ebe5e3251ca3953e7c89d4264a3c4639094fd76272d12e44c2452f036a8c70ca975890525a41c4d3f215286bc1c485ca20f053a44053add20e3fe3e89b953e47c4eb75f213b0925b211cb1f1ba182f9426bb136aa966a71))))
(br 53
(br 112
(k 6 5 8 0x52c4459e662844950a4fa9622122849432583b1c49492a36524951f8093d848a5a8b2513d92c244b8b920ec74692d4fc469a49496c4642b5)
(br 91
(k 5 5 7 0x72a7c21a4fb38dd2428d4fb045ac245e90a7290d47c729240e6758290572c8582b9)
(br 70
(k 8 5 15 0x8292925239d0e1a41c854ba941ba97262909ce0a20323202406671f2a2a0c85aa0e535693215082a34b99c341db291357cb560e419720dad580c8c80c7c7fa023b60b2152b0474a126b83e60284b552221325509210dc26896711822590327cba91144165fe970c23b5820c28fdc48491f27b2180b24636a85939443464c063f453066a1da40d232521a90a0640df2dda193d4a4450929e174c18fc352109e911032461a76d0d729d0853254e13aed5c876c0c4160f351ae29d4b2d88842972a5172c1182e990884922a11dab909d308f948a0a2430d173af8891fe71aac25aa2e5daa592b1c2e82760ef92430d243016a88fc34429a46aa87037494912153c3490c044496713a296870325d23250a1c0e4a113258687d29e296870310a696a98ee9848a6c9481c851f24280a4a8fa5d72b5)
(k 7 5 10 0x14914218ea134bfcd7080b55120616a9f24f4e90d0ea994b87d20272b550aa5097538c18482f521829cc2129f4e84ca752e3b58f255c8a727c23a5c40ced92b1d4a12e3b58284a9c4160e47c514e882c7c5160888c7c5389f7fc844fa452e3943e5af2563a966a71))))
(br 90
(k 8 5 11 0xf90693a61221286d2e26d50ff588892446e9f52eb70488fd4e2066d24244df27d529134250d12186d458e40c36c149091c31a0690c3494937909f52e4a490a1b2512986a9463894c3697137289106d52d7420d4ac10d5529a460a12c774a34869213e87d2c5d21aa7d8987d0d5210d53e9743e4c28f529fc9290711e9ec961289a2211f2529625e4709b184bc244ba236724a89a1288b1e6e11f110d527c4e42e1)
(br 78
(k 7 5 11 0x1947110d9c8c21c498ba64ad71ba0e32576ae43a5da394e91cb112e8c738a942964a33e2623c6a9f490b5c3694f57eda9b8419b4989764aa5819071d2868ca5151e730a52135d278c14bdec2962235ca514a849b4528a584a464a2e43552ea590c0d1a1e2396227712233e43031090d592a42a5819fce343147838e548894c3509b287f123a2b75f21dc7f0e678859a39c480a4a1f50189db5ab35)
(k 8 5 12 0xb9017cfa1039ba267d36a64fea50e13691a2e470ac429cdaa56ab945b84f1c470b5486a342268fbc4e2252712530d468f103f46c35aaa572a444a8e10736abe5221ca86a44da1ca7c9e44de4a1ca7938883b95c25122644cd746874c24ed395c26d5887f0e51da72a341ca8dafb860f2321b2121a7092257cff731ca1ddc2488869e34b3f84d48a38b948384c4db4770b54e71352b1c9086d6e84a9cc0e6dd34adc1b4ed3b98e715389087d899ccb1898bc6263a63e909fcaa91f78a0a71101919019092120231e0ad725290c36da434388718fc8c86b95222430d74a354ac1)))))
(br 53
(br 90
(k 7 5 11 0x14d434d50c152842a94f96ec644644ec962e446674f02151b17869332764a2d8a790d27e32a516f1124a535350d3174949786a35d21fa4d6c7231291229d2522953a4b25d1b256ac2426a94c5c4692f23a49634cc4d6324fd7792c1e9a1f223ce752c5c2490a5c97cb6e1)
(br 78
(k 8 5 13 0x28a53dcab90ed31dfe9f1ba5cbe40b2ff3e449612d552cd4445097486e9e2f944427d2309928d70d5928d57fa12a59a891b5c608bd48ae4848bd48dae3c53548dfea5052b7572f98c9c46b8d5489095087fa232321a2466b291ae48b24768ed6bc648490d53e2e3a4ed8884f325099a9034246f35e325f2228b931425aa6ebe474881be4e96b933464653a45141849f036aa4613255281dc648cbb420d198b85d1ae851ba7599c342f62e1f3176383897cdd488ed4a476c44288a70d20686c2667255ca34465fe6b925508d717c48d7b2522e3b64a8d11792be572fd)
(k 7 5 11 0x1732524b07085819fe45dfb0d11a7097319045d07389ccd57090d48dfe22f0d0fd91c65729722e489f241d4e222e53f4ff50829b5146ccc83846ccd2d42c442e51a80c5c4a446c441b69f1726b077287fd446d12da8a15db190e235cda2e4e74290d48c954ac709146850c508d7529151a2156f0d998d71cb1126a46c24fd9186b8b7333f446852a469f5cb949489f918991229f7fb7632c1)))
(br 137
(br 152
(k 7 5 10 0x1fe142fd48b941b5fa1257e8fd1b5cab121a544faa542852bc53538450bf5aac70957e83ebb413eff76b947e8ed434fd3fb554221a435aa43529789fd1952b04769ca9a87d3e43b5aaa110d356beb13f911132f9157a68abd366eb1285fa9d)
(br 154
(k 7 5 11 0x25c608e56383eb941863235612355f29d1cec1ae86086e8fce29f07e4ca22f94ba94328752254a3f473be4b239c3550994be4a8891465f3793e83e8fe8186ad45a93a274b5409321ca7687d1ca734bd2582304b53f492a535d0e192a05aaa1)
(k 8 5 11 0x1826ea7c76c443856a1dad74f951588a1b75f34d14a35c6ba5dfa16b1114ad77081fa9f4eb5c2f4b12652f0d2f872ac47898e3c50d8ba941f48ca958e86ad6a241ca52d44ba64224e6d550cb48b8b12850220425d3ea503e9e29d6ebe4e21824fb74ed21a6e8a5769fea214a25c5ad5df245c2d6aef93eb7427d3aed0975293ee58c82454a409174b8fae50d57c8b7d34811ba97a18d550ad5c32918e21434a5d6a18f5d25d4a2d48918e71109af863a96235d1fa2e5c2445ca971a8dd3b44ba0c588ed5749752d44a09cafd8681022f6ba714fa744e8f95892d52b1dae18ee10c770d745e9c28118e990b570b554325)))
(k 8 5 13 0x59533212a890935e667f0e55c8b2b7421582b999adc58943529da4dcb916eff868ed0b574c244dd6ae196c44848d716b093f8914256e13b092c6534d7426a27f9b929252b91fad714f5a90d35c86ca4fd0cf6bcd53b0905cadece17239d3552a769f11999351cab926b09109263419f8a1bbb84294fe708e14f8e10e14fcd666d783c943944ebb662b182958eed6b841d9c529ba17331262ddb393e7314a5a874a945cca4b558d3c3f494ac41e3354a4e29f4e8a53f582d7998b906ea15fe9710d6b8dd304216625f0be977fa7c29ad71753a3843f5baff5aac42e4d781be66f191772061a3b4768609695ab761ab70f1768b39e29d3041f6860ba3ea06aeb56ec665229e8125e6a434528b14b56a5257ae9848811ba3745abe50210add24ae54bd0c769ba9683756b29096c792dcdc317)))))))
(br 82
(br 133
(br 90
(k 8 5 12 0x374371ba86bc47889eca494c3525a59fc4ae1226b09484c6257296ea0a1d329173211d309929330c65b0b9aca534b86a146b889c650233cd63551320ad71056bdf447b86ba4ecd75486ac2418dab0d21b1310519f598690d8cb5d0b2d2527493a09dba6975d1d3379e88cca53d0cad79688dd74469523a50a4b48ad786c441fe4a495d22333d1f3250d309a783c6424f04b248fe4784f23df3250aaa966b94c347888dc95f2dd27a2ab294844796c94a6f4b86834be51b2cb550552795d9bd2e4ae99d85c95d94848d0d378cc1496922379212972913b949bd82232b3ccc6f479192424669a486b24f2450b0d06357c4a676237699b9be1a1ac6aa6f5f11a5a5436aa7a6f92ba5af03)
(br 78
(br 150
(k 8 5 13 0x1aa9287f818d5788f108f92bb6fa5b1324ad9e264ed818d51326a98d0a1743f8de9906776c0c37a17165f07c96c2872b2da072528e16581d56565f6ac244feb22155b2b27cc0dba10a6b2429b9092bb21a1c0daa1c44c53277215da4fd352c278d9457435c0c3bbe64ad5103959434ac9bc0e4aed3f85ed4364c349594308181a446299f2b849312be637cb546a8f1ad85be57593e606dd2620e265af8328e35f25bb4b73b27a1527f9d878a14c53b4469fe7e3b4911da44454e350a3ea1a7fa58f1374494ee6ed0c4c8cec51ba3e885139aeb9e1a7f1256ec64194d54c95d45cc64f969a1bb4b71326e2589997481a64722de194919c9749b8ee991350ff5927a16761635992921096264ee657694727c27cb64f0246064992b55f2d7)
(br 129
(k 8 5 13 0x86ca486a133d06737cc43b64a3176d13992a5377868f91779cc35ae09976ce4265ba76bc66227325848132dd3b662f1426f67f1ba678d58489c9096a909b3c9676194869197893c92cec62a2e2659f31046c95ab092f853edb396bccc35d3b929257c894db464d661a37498c35e249492b561291109a19313f846e9a3b62f312f864ba42a5ba4c5da2161af127a3a64a1925b2bb4386d7e761338c933aac35af21)
(k 8 5 13 0x3b4c512176b5c6b92176ba4769d224ad53b464c36723b4e92370d7886bc350f1da0caed86bc6429901fd1b257c8c91af3386807a5b07a7f92b56123550d78974769334f539868cf37499c35e243c76b747694d868996abc6421dca6b3e128521a4f44ac95b5673253c47885b06f3c4a94cb264246e730d9d90d2867885b86c86264843ec4c1fcb69cc9612e709ea73138696f2430d74899cc498c4c99e2ddb11)))
(k 8 5 13 0x4450f13b74c944ede32d20640e762e4589734f8cc1482a4a4ecd22a7210c596c4de24444f5cbb481919078d44b198c0e9e13178cb6261ad2b0d6f10ee399db7419cd225ad74ec72263471123b657131333b90837a0e2364ad71ae545ce4fc268928596c4c0d68d264733b3f8d724b1316573adc378c65ca14da11ee7162245ce1ce6d5cd3c24b594288d23c48a1606d708d0de18cdad7428e71ce8f018ca28d36a14ff3bbec347ca228d9111e2e79a8e719e73cd41fe76a6bc43fa7a81be5aa0236a7314093d5cc64428a1ca53725290cc606d78292115d486271176836a344fbc41134a4d53fd2d1a0b990b5e0a1fc6d78a141fe369987cce66e5752176c448c919af8d798878a16764c435656852f833dae67263211d28c851252319c9b51a1d235e32812966bca4278de133394658a5f48c0e1ac1)))
(br 157
(br 45
(br 78
(k 8 5 12 0x8a4b12149606898ed1f2213252ec0c975f0452ab9c4ac7e0e774bc4ee0ef094f89f16ae944eca711aa3e6be424c97392121ae710f7888984b559e1f29907f4293ee50824291e44c3d202852c9133eb54c62245935c41de21de0244c6b1f612d520284b9c9688dd15baf938cd4273011e30d95873bc42aa4cb56730121a44e6af98d8e93e4405131ece42ef55678ee1aa3d74c2444daa312aeb3c389de122255d2071b748714adf2f19284c8717884cc4e02e722619f1319f2b84b565a09f44c9622c5)
(k 8 5 13 0x4349592c2126986b3c3fd0c33c85868cf1f5aa1c5bb350486b2948e4d227c59e62690d23fd0b716eadc588b14456e2c4908d2d52e50a2c44f9ac7d20ee1388b7112592423847e6b0f190ba420b512e8e95bc3522e511b20e4f4acd61747890909667bc6527d3f9134844fc45ca46c2569f3591b6b92b26cf45b9b60a424f10f9739e32b0d240cfa4c505369119ec6d8a11395835ca482c84729728650e42d57680ec7897cd6065aa9e2694fadc329e21d894db442a6467995aa31eaf92df27f13235522c586b040ea9f1ba74ac56e444588ea971d2888755ca15c2384899133549f8696727df335044c46b23861226ed5445f32d09f808e9888d7899572a27f0856eade1b290b174929424e927ad5222f99a8b13e45c8e99ea7dc325a58b91d23565a50ce1a6c24848fa4b4f16bc4c6ba0678880ca50996c86cab5))
(br 63
(br 141
(k 7 5 12 0x738853e4766f113af92c4c6be4c69e2635f10d1f26dafc4c252912a4d34f2585bc0423d930d26231442c36262a53116f0da789c77530134e6690af8e9788d53e54da5a253a5d1f2182696aa647c8763a462d1daa71259dc1d24b4b57cd7e6e2755f0854688d729be9f03)
(br 53
(k 8 5 11 0x4f498c1c41ce2691cb2d0729a68a7c870c06a6132a90ed37a143948a3b6966916e2e90a34a365311222809ae4f47387839c4d39c165650d3d414356035f81c844a6222dc235db079f89ea52739584eb146ad3c50e52315ab7708d2d5ab5f81c94244ba355322347cba44cb26221ca1225d3994381a75ce54ce5105909e2c12d4608ec768aa7296a45028add1aa93481a4be2e904224c613244c86fa5513a78894aa51a244d5a593431952275ce6a924425e25a8f14b4e72d51239c4e99ef14c9150b0d)
(br 37
(k 8 5 13 0x415da9739c4dcee435ce9d173909d27c889a75cef11133b874cd67ed504c6bf133b84b9cf0d53e560b2bc68e749a43f7b1294e89a9ab0d1aa1e271355ae0ec549835f132ed3561b133b84fd524923c4a4a3cd56ad5152968b5928891c8b57492d43522f134d2c0aa244bb7786953898749c41c45dbbcac9a3945491460a273f12e2355217497212a922cacd24845d0e938c3cee7316e18ad526e4debee984872d0c5488d3953b6d1319b8b594ba6222645b577256c52be35e9f7b2e9329d1320fa4698c6dbeaa447ad4124aa494c913418af12497cd21cb31414ba918686aa446a89137d6c2490d398714ed7e4303)
(k 7 5 9 0xf104d0da513a51b0d1e218242a361a691e23a50d738729450a304748455961a8531dec629c29f884ba4a385198c349886986b04de43486b041561ae50aa74cc56e732124c476ba64225a72aa4b523c2a6ca9e8aaa5b6572a161b03))))
(br 75
(k 7 5 11 0xe51f3111c2349dc6b8a986838aa53a9f1aa3553a4dc9ba229d0d534ad696485111a42d51132895bb481b750f34ac5521214948a2d4ea690d26e96a256737284961a90bb4dab15b84c9ddc24b09e5489f3e622256435332d13512b4f5332d31b550a10f6e9cc3945a666f1212a5ad4c73513227cb51584e40d0f0929f17aa41e92b256491788512978921115da492fadcd26b)
(br 57
(br 84
(k 7 5 11 0x1a46098ae70b190a7c8688d369223a486cc446ac432a0a7590adc4488d18a4d27c6ea021b64a274c59bc8c7e244348b124922dd09d6ea1a62c4c37862a1a918fcee183214fcdc771b103288c127836a4224269958fd6e274c1080a1a4d6e9a53e6b24a7691b82880cb4e541447b7435c35221de1e0d32b20624ab1348695b90538b7492a265444692a6995881a35d2ed0ea4787776982224c115c36424b)
(k 8 5 13 0x14eb73a45bc34828b7235d22de1a4b04f469c26b0a22049a244ba429394448586891a4b091748523c47c366a1544897428a3c4444b2790921290c35ce6ba1828ae93b89f35d0c3b969358fa23521728776ecd4e23e438c4c9c91f0d192848f9424a2c464ae91398090f0b20b301a2c6cee40448c942464a2723f80c6e06d562a743b877a19da46c6b39435c153e414908e972a7d6e12176ba47c9ca7693127e121b60a2bf018da222140fc9e91909ad1a13a1a656d54144d5f234c4c828a6966031b4458a25690a7c27daac50c528945484d226ec52423ba74429acda0d77d48a361ac1))
(k 8 5 13 0xe24b253430e21f24851b73838c0d221c4e90de38ae50a6b46b04112242d5358891d24889a6ba1a36061628d3844d67a444868636ac2416602b90d5388b329469ad0ab50ee2d6064e5211742ec347691140e4a40e42e913380889d15ba445ca2431120725748853061b1b2060edbe8fd821db113fce21c41665a37429ac84a0e0b260c34b521a910b274a632110d485ce6b81d0d1a174651ae9c848a1e77a592c42a221748f7c8c93e4879933986c6c24b09435ce429ac4298c8888dd146e5a87cc4c12c7d11a6b6ac26ca719aa744f905435ce274b121a589dc90962e72593352c38934a5982268b52444eccd2b091a59bc6342a34d61214eb0435c911226f35a1426888c84711ca7542a7c388713288536ac478a0a86b9e36a9)))))
(br 141
(br 150
(k 8 5 11 0x3542c5ca970f96aa746a9121aae54b862b553a2a31721a43dcb5926f4d08972c45527329a6a94d1f2d54e91121a851126ed4d534f1298c8855a89ec6480901588e53faa4e61538cad480962a9a7b84275ba55e4213b192c889889531ce850dd5aac454dba9d3e8a9152e512f35868e72a66a8fc6aa7c4faa58b1309d388274e277a384e94d42d3c3baa3570da4e90d274ef471f913435aa25c1c49db6d1c2a43599c92ab897a38fc4d61a465035a90d549bea60e158ad43160286a748686b5aaa53ed7)
(br 136
(k 7 5 11 0x7fba5392a46bb0426a27a9f24c643153e1fd1ac16bc142755213aa9468891f4afa766e1d454a7c94a34164de2a53e9d14e263292751b4f8c88d162234b29d15327cea7d89b9426e8d02e97d1b310a746d3c468e71f28d3fc4d3a234c50de7f39582075b494599a6ad726e9ac4d6a1595a858d3492d70ef13113ab94d99cc5530d)
(br 115
(k 7 5 11 0x70a248ca62c108540e329d21a1c6324151960872b042a34d6e95731455e9a9ad44546a69bdf61aa9989c2731354481f49ec666ae507f7cb15823e43f93972c647c9399ac347c90d29b2578b153a16331394376333518a0a34d2a3353fc355313)
(k 8 5 12 0x3fc9d0ff9abc4546425567b01113a689ebfc9ec4e4253c9ec4e32e522644e422747faa454adc9e9ae021ff670ff35a363215243d3a3949d3fea719054a769af198b742c69e465fe1234f983196bc149089d5466a51d336e9510f15ba334f0a2c651a4dca8cd552d716e5451a54c4e9a5648c86eb956e2744ec651a27c89b95534d0756bcd6630d09d4696e2dc1f2718ca74e62735f0c182c6482aa69e2749708cd351a234b516b29a2846c3424a9d62b567208a4353aa8a344693ac59e8fc3fa0a6a8d507f8ca4a546730d23305469bdae2328d16e3951b290275228d8c9ca495ab3920a1d29d469216acf5fe15992ba459ea62451a1fca8a34df0d29a3e5230de0b28546d353a43446921588b11ff57a8d3552dd078ade1a11b298cb966303))))
(br 149
(br 150
(k 8 5 12 0xa69fce751232b70733f96e8c97c429aa1f35128e76c65e2971037690d7c98a1f299214ed8ca744351a232457285bb94d62748693b1908a6ba7821b21739248292186adc34a6496a91e22dd2e5a8971da7f549ce1fc852742a2dd78aa44e8b742854d444ea066b0d0769c552c51d8f11e27d4341daf11da9d98c645461b3514d92b14b7130b65942d49747a19335548996c0c65f42ad467a5e6b0906b5742026b84a156a42484cdd52e1)
(br 115
(k 7 5 10 0x102205bb194148c919a895144a270d1ca4660a39462a43059884d6324d4fae526a4d5f278b1626c120624a7cd161a3949cc34819ca264852361b458c840b949c9f3352730d272c589a746e9572a65368f21828214ff470b146a8e2b869c20eb31262b284eae4db0da78dd3145bc362644c2747d38b74a8922e514d306430511390834925133f87f47c3496a9)
(br 129
(k 8 5 13 0x16e8cb9417e32b524217cf98ca747cd3c7c854bc4234f16ec648c8b70b772916ee464a90a96ea0ae5588852a4a8a9682b951b0da682751ae518216e7310a60ae482ac45b8be53a35cb0d9488d1724e97c55cde3956e7391cc42353a2a28d09d62c8dab09092d45521ab211bb195a862a742cf65a8aa4d62dc8cd2c86aab4303a96ca972d9416a54c35cab1076d45523a56a1da9d1da3b6a2a935a3652232b5152e50dd5a8a972d9419d523a56a1229ca428ca74478369949133aa4d68d27290b569aff)
(k 7 5 10 0x226f10d70115546aba13b7d33e6b090d53c53d1f626e52260a998c4de28082dcfe19d3b3140632dd0895c8b972c1426a8d3561213add9884eb744e845349aab90d2274276ca4598b969e51c6ea3437aa45aade2626b0916e274ff311ca2745ca6633770695496e7320aa58452e4d211b556ad3cd62749f226631fc72adcb70d))))
(br 165
(br 53
(br 150
(k 7 5 11 0xe180c8c3968b171334fd0c8ba02b997c7688d88a1a3b632232917290d54891a4b433161242494aa71148c3564b1770ddc43446c4472c0e6615227a94ad632e18bd3c7c93e1f28d2a64a203532029f8c8a92d49f1254e88d549294fcce1ad7)
(k 8 5 12 0x1099ac040c7318793150e1b29123378d7a98e531c645aa9e2530d153011bb192ddfe10d21b0f46b56131727a35602213338c818b556aa7b011ca3769a16add0972468ae534c644f5aa4c4b56ebe6462ce1be7f0d1da11a84ddcff86d0c27a692366235e1b1994876a123f884a523f488a18911351b096a8c508d9188cb5c9b457ca746a83489fd351ae984a9e4f4a6a528d6bad4114965c8988a8c35af4d1af2946aa64b031f284a1a435524fd6a084d3d1ab57089f08598a3448c314e69f0fe8d98b044a5c2a976933182549a44e876adca94d4e69f13a2a4e61b89d87a34988549cd3e252b546b840eb35a181a454cce2f4386bfdcb11))
(k 8 5 13 0x6e83fb86272916e70c5c27298a7d3a08a9d72c643a8aca753e3f9174d47fc64c6162e55bc341d45aac56e4f501203298b87ca740feb5348752d5630d262dd2621d4d2e58c82bf0945c9635ce245d8a091a2be6329d252a7878963190b18cca5aeb592c0c13ec513e8cbb44f89f9a8e2e54e86518a89a7c3b50d4fb95823a4478714e8fae516eb4929465cb0d5ac444351316f452324351291728e10b170d3c8c8fa1fe1b132528689f43632d75a8ed1624f97c88884b558a45c9cac633251aa435196bbe53b2d))
(br 150
(k 6 5 10 0x119069479aa40d1778a5c6a90f6e8733b6329d1177888cbc5caa914327c62a861cd3f256ac248b92225c6aa156a21552e109f83883c85119985493a9f1f26ac0e46d7)
(k 8 5 14 0x849fe41523351359fd1c7f8c7230de394c7191fe8c9311318cbfdba26aff4242366b016ac5c4146093a5f8c84fc2646424e51094ebc62ee713d8086ebe662048a768add2aea2b94374e6244dd2342e582e782cce3209d1ce8b190d58087fb7633392023fe333d1821f2dd165a2b96322758a3750529a6954cc6462d43fd1aa916a3b553170dd8c8ed1bab954c8c2a4416623f39d0c11b318293950d451ff3d6aa46423b445e86d52729084889b338481f3458b9cc8bbfe861f34514591c258a3fc7fb16329d286a79aeb51fe286ff768908cab90434785133bfd1aa992c0c4c4e67f82d8ed39d144051a76ae5822e48d105839074666a27c44a364b4d04ba9ce992cf56a2628cbfc49572395fe8d266b0972ed5488cbb427ce792c2440e8a2d9197688b975cb310469364a72bfd3b11)))))))
(br 78
(br 107
(k 8 5 12 0x101192c527e26b25a58b12d858c8616ed139858afa430b5881949699031e6a654cb05530d13e2c6322468d1bcd61928d2c4468c1869aa6f0fd4690d58a7e3640480b542261608d1fac64aed0774c8c146885a65720ed85a34a958c36768510b7688d64932213355a825c92c36bf130ed898f98c96c2d6331b17b6a8c941d311070da83976b325868999374fcc4469b5da51df30b58cb47891948c25dd22050b848ac92ee92170920c9562132a96288d1030b12e7f88cbfd729911b46827a64ea42c8d12e9954b2441c36aa6760ea54cc6365643268296a66cf85ac61a216810da8092342e128d21285ac5ab03)
(br 92
(k 8 5 13 0x40d4713205fa796cea7cc6446aa42644cc0d92235533b11a26488937aea35f31b12167a7e33c90ac51109967b24b70b216262f92c842cea998688d08d86a3242d1994a6489a420ae5b09e6b8cb250a216264923ac4c4688daebe485a8eb8a3215419e8e8da2c35ce1fe7ca343fe1a245233fe327ca64a29192630b233233fe4ab10758682350b458cb2606dd123738850ba5b085959bc35bf59215598bf562e514389a4a234468f14cc9454ca61a0fd89a7c4652eb124aa59ac549334dd1b3b2663f5331fa9c96e6f0b8889924ab12a4358c10ef39369390c1869dd8e4a444c441f90d3bce68a8d24a17cf10ae5b99c2e06ed)
(k 8 5 12 0x2164ed0b98b5431636e71aab522210a9d8eac90963b622995487f3e4878952334573b7464b5417d0a2041fe77312dbb5627d0e6678a392c174fe2168e2d48151cfb0d589351627f21433d6264c0dce11b030819d9cea708192cfd2624c62640c2d627d06b4f83bcd50225c3692c40c967f02fcb656fd589cdab0910f6a8d54f8e92a5623a4869ba5492d1a1cd2233c6b1923f5631b06eb25521533116d633b1924c86796d627d42842aa48483a4da4b469211b55237632b12327d08d6e8d52356a918184fbf458953252247eb3c4f8fd5890f22553310cf27e267d0754b8cf9d8cf2248d2a5ca224cf628cf19ec53eba622ff)))
(br 84
(br 70
(k 8 5 13 0x60c142dce6dd10b8890d18286c1486a0b0b73d3c86a0a6390d16e2460add3b4e73b0c18289174c241cb113b51219276c2dba24b23394dd06d2658e47bb676264889ca36912265bb3b2593b20e7f25625a6f43d1198bf44291e1bdfadd1078890a2169624b07958e908f92c1c74a0e44c4676ed39b841fa651fa6eae6161fadd0897e922e5988ed1ca445dac113b73b74fa0b773872c45827d112b931e1b131090d25365ae12256a1730b216892163483f1a50d429b5da4948693f4b22692c2c07d4c4eb116086744c6dfad7103415ca31c1a4999092c819adda7e86921303414fd08f4a9512773792bb42c5fa82cc4da14d8dc4503090bb606b744899c944c9dc21aa71d9333947ea2e3f632c920210cd27e88cb25234d35a149990d64919a6c0dbaff)
(br 76
(k 7 5 12 0x10b86b5d82c504cc8dcdc3ea5622c16bbf43c5823c43aa5c962546b1033ea5dfe3146b21a1d48535c1c2226b3aa5dae24b1113b3aa5dc2ed0ed4ec9648935082c3e7681a5c952148188640c967d0851a4d6917f8e710a2460292bfc5889580c6dc2dd)
(br 88
(k 7 5 10 0x850fd709d41fb311da8f708571b44ab75fe690b71f5c26b839662e135d2e085348faff08962b5d3e3f4dd033a3dba6910a729ba1fa951ba8f34b8436b5c771b22611e693b5c2445253144460e62c342184960e8586bb5af0b1c20ed426060dd98bfcd24edc2b74b8dd3847d4a827a541db03206445fa694aa5c81865494e770b751e4b)
(br 100
(k 7 5 10 0x8f1313f92e25dfe2151ee11fa22e40636e110aff6e842b844abfdda45d1b21a48bfdca6922610b435aec5988215ae35d2aed226e58387f0c24edfe8f226414828e6a23f46d30a45ba6f0fa10d819caff222e10fa6b9c52e75)
(k 8 5 14 0x7eb9407172a5dfe5c81c52e5cb9652750955c89512eff3ac1425488c352e4a425cfa42d2b1109736c0d721f4908a0c86570312a21a92a273b4b9a5feed125349ca49474a25da405ba12e41e963ad4c37483bb51e8508bcb53b52dba3fd2d12596d2c3b4dd31ced2e693587ecc43fa3c449ac7e8b2bf4ed369ba6939e560d2972264487598885a0bf44bb942250a1a602dd8db84435ca0aad72e435d2e7d026f1b43582c506b4bad5ae0e2ff729a6224ac2370d728891f5bb3b4241ddbaff8281ae5a9711241cfae5044cd31b4bbf4858859586b80b75c211370a146b89712599b5e226b1121fa4389c2dda9f)))))
(br 90
(br 79
(k 8 5 12 0xd7609848d862b3e4a4250533e7a304f10b7408f61a13594c347fbc5ba5b0389acfa44c839adba1feb786a5c708e96b8d71095b9ad2e11e613748126ad72dcb46ba76266d7858589049dae4e12d870cec70a270b1727096e963fc628a1a772d85885ca4565fb1b608e92c43e974859a4174820951c974d25baeb5c1a64a3eb84c23a4268b786cec848e26b1c23a5fe898e912d38c64a6b8438bf5af1b4bc444b9ba3a4972270b3e8cf4d4ff182388869a58b3b1090711a613253066e222cf0d2c186c2c1851a16cfd4b88d11a4120a869a5831b6b88d1fa4b430d3636970b67fb75c285)
(k 8 5 11 0xb6465fe7d07e9a50ae12be84885c1e0a0e134ca485c264ad716219d6e259721f2e10e9309e2428ff81add22354215aa9101ae46379b50ab92227cb851aa704661a464fa5b7f84d6765b2466b6b8690fa96913394d71fe44e5b2b8c96c8b8a71852d9a8614b5c2d54083a9031308896d020e5a5895dbe772913b869d31134bfc232ff0be6ba59131ff178d86ec048485b2b86b3498e76e15b895c34dd1c4fd089c6e5a2265b0b64f9db846a9c2103254352d222434fe70cecb60e3038db5d6297))
(br 96
(k 7 5 10 0x9746c76c84a5c2c9111a39c4c60a31a15ba2565b0fa9776ae46290a1fad71fb1b11a394dd34cec6a92a226756e91a3cb9c46dfa1fa6b4690b235db115ca7c27d0a18ab71ca0ee4b18a816ac4d221cc768e6750917281d60ae76e8dd42adc7693b10b0b6ea64424d67e88585b5572a7)
(br 99
(k 8 5 13 0x39c8287172cec39dca769e4435120369bc776ab252210d315224b4c83f5926d0f92649642b8442ae435444cdf1b7c8c92723492cda9146a9c4344ecfaed03b52325a658a18b0d385ab2d3c86d0bea685d36a547098a1b52a5b123969d20892d8fa1b4a734b142265ae16acae1218a9511b1118a4a9a4b905b98876cc51b90b85ca424235ca1b5aae125a0ce44a56628dc45fa07695c4f9ce62e112ab908d6b8da44490b84b9449231053f4fa7092318b116ba7c571b11b7e834c34fd88845768da069768731a5fb31131708fd5ca643b5c24447ebfc7fdc4d29f4496d0ab1)
(k 7 5 13 0x829ce6d1c20d51ae1ae740d926f0735b835c35ce6ea0440d928390d6ea341aac92267fa654e2e42e67644c42ae5ba995b836886cedaa812369d9fe0d62050d2dced729f1ba2467521a6d13b9084296dda10d94a365b219a56e46dfa3fc928869b60613b8dc350ab73f57206589cb444e5b1b10f968857683a9c4b33b70ac5ca97)))))))))))
(br 107
(br 90
(br 77
(br 82
(br 134
(br 150
(k 7 5 10 0x9da7c9da8e45163110a358aa2d527e11f11107594286f0de47c46068913b8d885a391e0b195d65aa80827c575788aa4117594288b88c640e2612d8a745a060b6d55ae7e25f0b13e3d8e225ed54d67f3b4189f4fc6a96254d3e6729)
(k 8 5 12 0x4a54d2f511152354a936c6c4851207f6ac84d20de6ac84b4a9b2981899a257a2242b3693495f449ecb142e234723e56d3f2bb371374f8ae424841ec8f90c0d124443f87fb19a43891e5b2163e9842771fa8a5ca3a17031674ba068394c149a89d9ece210b2f54874cd4428727b0e99aa068d448712774d22440e9b252361bc8d27e7611a9f1132f8fcd4d2f10439255f11b249c54e13f45304a288b13e47e5e758dd366e47c8dcd420678a9e9a3c66b2b2233329a0922593d42a9d1617b4d11f53cf4eb2fbd84b8eb032f423e062a4a2c44b125e7531cdc5495d348379ec698187f42a0e8f19))
(br 146
(k 8 5 16 0x40cbb0b1d24b60a9f06743846c048db843a9b32f2584697b014b86113c671d227d7a6b918d92065e9d4613786b1845e9d4359d28dba84ba5e4a50391ba4969032072946842a7d7b019988520624703256e18c9846c830a848db660a466221be067b08db866f0b1378592920225e52242619bb660b2f36a3c23e88d745460a8889dc468e9720aa1c0e5244480c8d524444f96951d2197af4a188dcf45349f432ec0e32ff06b8190380b548183daf491c0e326c90b3645886f95887b1c0c06fafc648fb66072374a749d87f6a9052320fe693ac0c4bc9e3d87b81b669a464819a4614680de5ba6c0d193653a09f9ec284cf2f82b649db0881d344e89d0d74d81ba446c34d0e071920a5085760b3f8f89bd55432374d81ca4baf1)
(k 8 5 14 0x44411e9f48db30109f3666e808ffaf84bc6e671923e0714ec0c4e895d3606f19089ec0c379298fa2602d521622c47d2f2b9787d4f88527b3544419cfa14f6136c849dcac51446cd44fe473d42c043d83dc860689246485b21c48b8f8832a2444e2419252e50e072916742822d0e85469215885b25620e464f13d91a153e20c242d9a6a5c574c285075388a1a16a24997c65fe07d4fc0427a029b87117b0197c644850b1c6524bc3f9c6323647b1216ccfe026d4783ea7c8910142b641c8853094d0c27b3687b4493f27d1f34c84235823885250c918e36d404bb2978c14458c24290b14e8b162a18192916d9fa3e0a06b29d169f0a19ba3e220e2889f438af488881ca6da12f2f5eccc8c9b24a4279853f9786ca5d033d9b481a322528938a76032d)))
(br 106
(br 145
(k 8 5 13 0x9712ea72772509ebfd5f3d8975145144bd66bf1f9291f2bf25149486be7b78c0c2c4ae4fa5e5389fc0c9f83689f3f44d242c4a10f6588b12d93c9f9fca6da8f8818ac9bc58aa24f34d248f850bc53e40ca3cec4ba467f2992c149789f12f652d90329c5451a516b6539b428a7597840d1a759fd244f8492525151a97819467b9592b11b3f2a45386b0ea9146af47f87513a8d1464fcb6574795f07bafa34df0392c244a489112972535d4683ea342251a972684b93f92c249f9094d4c64d53f93a257a57444a13350f21ac3da26933d4288f1bc27a6fafc960701)
(br 75
(k 8 5 12 0x95a3c415019092b86cfc4486958cbc2994229211cdb033f9211a49e2028f4bc428e92f4fe6d06b92826c35253f9a4974723e4fc31a260246ca0af4a0c7c3f8f63a51a257414a497d66d2277299fcb61a07f348f631af49593f23d172d84cd49e8b4db6821d28d12ba8cf63e12b44c15018d8a91372a41ed3ae98fa037f0ea1d606434a15490d749372c49da9c1d6070d34da48188b53cf6422a3052061d48d51e82e921a434ea43562a908d348753187f82943236070992bfc80889869214943a906122032f4368229d250a79586b2464a69056e932f8d93d93a260a1fe0f7052dafd26c6d422bf05127287254585b95c242255151cdaaf85b2b31b1132badc365a5a44f6b325213272364f43a9c3379089107548d7e4aff818893a4a495b9589ea8606c120a2463643452513059588d11a4d81d363e6f)
(k 8 5 14 0x242ff26e0ba8334901243375e9fc808713fcb617a8092517b21239febe42442c144157b5910392a42ff9b95c7f8429e3012384d206ff4192d4343a83863f6b949749290aff9ba1c4dcd21fde21e33d12c9ea12ff428494ff37094cdcff471064dcfeff09a4e92b0d69ea7494859242699e9fe4a6f818a31ff2b10392d7c81a0e7e7b21240ca4952fd3c52f20aff20b0b958959526f206a4c163e4a484a3494a0c82a9c2d294cf5224a68f378688196c819bc3f8f1202958a196c0cdf1b11a3f88d7f90337c7eb611c5ecd44ae6e4b0e2206ff9b841ab30394c351f9fa2446e4e7888513e09a49379ac3c4de85a260a25303216122762f60b210de0f2854fa071b808fd2765766a948aecd5e3011fe49c6b09a695044fcfe53cf6b214f3d94c163e07d949a47f884cad2925225a7a8937c0c84a161ac1)))
(br 94
(br 145
(k 8 5 11 0x80a2442a7c4052e23420284c952e7b2791940492a572f1092132d81d7cde9d10a08980ced3f909192128c9b68a3648913f80a32859e8954643394f0511a236035d133979192129d46a5e6a06f574da163194b9228d0ce4b869538a8ba4c28592bfc588a4c24444fa44c166e4448ccd48c91958913053884f96225e6b190d61ae6b090f625c93c6c216930525e99cd4c681a260212e81a22e910a1372098c99964ea25cf64bc42b84a29ac81a029d36c643d9633a8971ad0a0de8d81c264a8f)
(br 75
(k 8 5 11 0x45a9a1f48c912fd0c14491701979bc10b2526b1f0851ee6b2f27896888d163f4112b3e8a2d7d132f37c34338fe2127f2bf353d870917010ab0d03dcb6075f2128090111a2b72b97c264a6d37a740ea631b43aa23698ca5e02599c2498c8275075379b43a884d1c962c622299292527e15b819ac4488924ab13a98e8e4b113111252365e8188922c3a8fd449172fb49be028f162163099281a64ab19090d21a84889909a480881c961288a34de2222251e8d2e63a90936cbcc610a425126d07d6c9126f2c4226221130147a341136990909249a60a1a4750ea6f20622c45dae6f5f1434bd47929b632ff)
(k 8 5 12 0x8090184a74485257fc14829217f88d88cdc0ea857f92126f2509bc9e129d3f92c9b81d637374291911f4e9bc213372b88f89dafc94de7f8183fc3484a57379f9ec05780c3481bfc8e038ac4ae7f2228692240e028f2d88f2ce4f1211b51f0304798c9792b2b4285723e065b093c6e6a8487d889032234786d349088d9a8848a6b10a68d889112c34110382ac496223033dcfe6e0fd18e5f1b22218e5f2d1118290525b114692d4851f1119687190d7e8303141889fa2568d23f5f11e84cb6074d37a24a088d978854f81766e8549cfe17537c9caca0284a33354e888cd48f88fa34b6a166a40c80a16430526e97a0642c65fe51c1134107d909d33b37c0c538e99d9191d33da8a161ac1)))
(br 88
(br 134
(k 7 5 10 0x96d6423e221fd062dc0c8f87f23e061a51107f3166e1fe8e4dc8f88c0cf74d094cdd0e0d27fa392d1067fc0d5182820e5a82c0d1222220e5220cb1cdcd2611059b907033dcfc818754780e32b9fc0e8e0e23d95195c7c90a4a1c559279592dc0c1c4b9ca52581cfdfe1ec909533f25a2a51faf9248ca3e2297)
(k 8 5 11 0xff1ff1126e20d3711f1181883223379f9ec888acc0447c449e27e47dfe6d548ff23e425fe8711a40636524f68f81c8c1d48fa22497f8e90b68f4691f08712eb30309fc8e070113f49cda50c253a970871fe7e1fe36256339d49d961a2c8c8092588cfdfe1fe9a24b110b64f12e314b68f094c25258187919cd90ce6c9b48c9b297aebfd1a12788d352315d8890147c9f91ca44467e08338c8c673d89f9c606ff14d224b68f3ec143f93e49c809d26d09e894ee7e27c0a181a24fe4f95e3611f94c042527f93c248190940c9e19ca3231b230847e464f1fe067b1d223f238094d2577d4952f0f6389fe12974e8a124a5ce7f03092d26467b109389230fa5b80a241b27b46a5d1f2d))
(br 79
(k 8 5 13 0x21442c241c4d20d33d18d0b051521850147c44415fe444236da4f4eb019384292956c141760a5b60284a35e25b18a0fa613481f4c269788059b1bc6466142847d8aff7088310691d7420e1a8588834869789bcfe7b042bc66a7e81a4df638683c61236603351fefd0918f9412bb299dc34b62443ca3430a1a123290ae7893da8d663e690158f2ff46b6490869a88f617506466c6850de1598f95cf112930bfcd20d33b2e9fc1a4a895dfe56456543194a43fdb28d0710e2ffac9a6ba106a1424348a11428fcd4bb297896e0a1b2348931b1fa0931f2529a984de465359bbfc62c3622c1)
(k 7 5 10 0x23c1532588cdc818496334dae903419ec2795a7f894cb5528191f11f4b552aecbcda11f112149fc0cf723222445fa47cfd30903106a14ea5c8491b96847cb60623f514b48c92d88d748ca5b032222535d4de4a2470110b090e947c465b3f3692904ddfe4f88894cb6064d12313dfe853d9114fcfd06d8092504192c04e240cea11192ba44464b1930a3c2da752e8d))))))
(br 81
(br 79
(br 136
(k 8 5 12 0x25a91c9ce931449c2365b07748c5329844297210d629a682fd0a99692d2832583854a1b2d999454cc4bcd63e2a4c591870a5c96a4648dd21952e950a53284696c93c8dd26121a4b9014f682fd9d9ac9b893974b924e5b24e49c3fa966f6bb290d24e9dcddfa8b26e8690512d316468527a4dc1f4932796a5d2a17c919f48109bc661a65070cf49291ba4c2121accdc49e6ec108141a5c1a5821027d12e22c4297e6e6967d05fb1b0c5348c50c28342871464c502fcb50625a8562841c64e1aec6c924642ebf4aea330710ac532869425192b48cc340c2832abf41947e6c8e10d2fd309f5027b)
(br 145
(k 7 5 11 0x11a0ca6b12946d14a208d349ad53253a45293a495aa252d51418f94947e8b2578c4c3e9296a9511ee7a2a41ecf14ec7c2754ad99292713aa50a9b68a958c6c52ca65b011e2409aa354f1314f60d240cd43eb5442b64588a96acb657090813593b428691f435849309c51907d0873e9a5e2c53d81f5e3573144668b1f9588311941a14184fa3c50a05b38a151f2b071232853e8711e2c5419ec6f05)
(br 82
(k 7 5 12 0x8d3a41f4c2185e30d2a2184b99087b07d78d5d3d94c1429a2fc6d13868f10931982882c85192323fc6d0606178c3430c1431aa420cfee99da14439021730506935a5c2f9163a5193dcdcfb1f0fe4e919276021fc46d073d0d646d068d10a3d93d466567d82b640ba41e325b3890d20a4a61a32a5c32847a2cc625cbe25cf7373e8851293664e4286b54c041ee37050fe8c9194289aa526b54c35072d)
(k 8 5 12 0x3548c90945ca46aa9a1c6525b1fa6ab04202cf9283fa14c12a42361f626cf4293f8fbf5aa22c8c92b939e4788d9679f44181f6572767a160b590714b88d1aa4113ae13087b4dc6aa5c254f61e28d3896e3e1c44bb84184fad508db3daa0fe7d1860a5d4285546493c244241c4612aa5420cf6852ec15b212d84ca50d21a0b73b25e0ef104b632978db84438c51e27b4a8714281d9c478b14fa4ac60c6c3e98283bc4bb0534cd4208554a86b5c8308419854189bf412f5992c142c4b61fcc21fde30d0d63d83d9c6b24bc7cd225c23d1a2c4e25b1ed0a22c7f24e3fcf4418678ecd28d071359f4788fe49c7f9e8f14ec95b281))))
(br 82
(br 150
(k 8 5 11 0x5f21488a329726e4de3221c6cd8454c46026526a25d35949118c84392422e226508558a6b2b54c34869b2534718ca741530d34a7e1c28522c3651b3f2f83499480a1a8d4659e07181a74d5034c355357081a2cd240c7e653fa0c54903276a994893ca60a1c438a76022c47b08dac5529399622891258088cac4d51f846c1c38a5244c0425f1b80c64b6405256c8854dc828a986cfc1c46a9ad528cc0c460639396c464b6b10c23551981c3410693ced631132854c343688586c66568f)
(br 134
(k 8 5 12 0x44a4b110e912f299d9291aa78a263e13f94a5cf111274882c84892566aba6768507e948973c5d23c5131f3fd44496be57e6e1d23dc4495c7d2e25f373a41fd3f74d450a26e3fd643fab32b08974892abe7f34cec748add7cb89173744c7de33508f0d240c967f4187f034d466a8d135809132f78823cca2c4329a6bb215443f88f1fd0a1fe072b12181a5e07e44483469fc40d1146a3c771b11e678d53f87f34a2e6ea907f26f1125f1f05f9bc0e3617c445067f10643a347b10b2f458b11fc97c7c183294688f58c0e5719)
(k 8 5 14 0x47c8fc4c5488f2748fa7a7f7492310a8329af189c845b6520f144c7e6a11b9ba467b07f8d87b91c0e7b0120e2c5b23a4588a6bc51aa929a58c66060fe35a36223c470cf46b10a439749d5c858ba47b2261fdd26907f2e9623db6417e7e23517110d548e022a527888939948717c8d9fef62323f21c1a51a5f1626a9fcbb0341c9420e360691d9fe7653d378183fc9417506119a6a3d1a0a6cee4e8c974fad911a11a5f22e330311941a3e11e6d81846b641b4bf0345e0c723c4216a278a344f47d4091b12f918949f63e6378cd44288140d1719ab83ea5c5f11a4b841a5c7e3fa0423f293e9030c2d90e289468fef13d90725e8f8d956636f10fa4951a2e4b190c9c2048f36c665705)))
(br 106
(br 145
(k 7 5 10 0x1132561f67e10b0947b8433e12a907d80a120b942c064e4ac42c05c28111e4f52da8ace23e8097c3a6bf2581840e02cf8d878c4c81a7e1f63f0123e20e7f059d867c4d051122a4852b8a797842cd55167c26568d11a404828a72065f2a9032a3052a3013ea363e7b)
(br 61
(k 7 5 10 0x41c4c70a5a15e56851c30308584a364b443a162624a5d10a8121a42cd51a10b2d01a50a7da4c6dfacf24a3c62633d032071b9b8a10fd34c6d2e7f105a490d64856a9a2267e6912f0124a868aa1f51a81a893f2144fd930d064a26b61f52f019a834b2460a7f59089348fa8507d4086964a5dfb1f)
(br 64
(k 7 5 10 0x26f1f067c9e9233e831307f4b87d67a2612f1f9ac045ca5625c53bc4468871ac973ed063f0525633e270914e12f1f212859a88d40c5ca16830d23e11f27818789a493c259e435030ca4188f9596d2f25)
(k 8 5 12 0x3c8e936c34678b94b8cf89a1412f3f7e96c7087d67a2c4ba2625e1224af144c3686d4288f64c342259f095488f4ddc215260cdc31a3e977ecac808e189833cf2214da1b48212e8334aa61a226e12d854a0c5b0fecf07f20e0621a8912744b24c6978d8968854788f64c3464a5b090c98289d28e53cb6132738656b11094a58246d250fa406273b26e4b64f29679051e3132530d12e7e9258489786cb4868cf41a149587f33e365052986c0e8e1fa869fcf1095c259e852924ac2159f138493f2a495909ada7e9786cb49f9012b8bb1f9a90d226832020b72b9f9494064e405e22bf1f436068910d113458d88d90d8f98cd63f4506db0d0d70995a5d928d))))
(br 88
(br 134
(k 8 5 12 0xfb6d414428854b929829a482854c844b9532934cec26e8da3ece10947b1492405214a6770328a2a64267a9a316824853f534d20c6c50daa91529712b42b3c5f6773f968c525c229fc629253fa334d24a25e5623d2950676cf2573f81d64628891ecd212e5f51425cbe698f97d09744906cf1067f81871282c50714860621d2134aa676c91923ca1210a94cec25eb21f6531fa884ac6796d1f0323f518ca043e9214fca0b3c44a7e67d7d5219f59113456285f19240d12c52d89728ac518a4652f4d0c5be93b81b3e361d27d08d6486996b1467c64f711)
(k 8 5 12 0x1278389fca44de4e8f74c4490871152c52c233e6f278884455264a3d0b0113f89864a14948db031c2978096c4458a1c3034e862c4470c06767b080a3d0a216463a5114052e07f89c442692e23e7701c782fa2480a260fcf633c4e97a9870a2220c314f28f2494f9dc048cba6071b0e92a34d8c89708567cdc53c8e132b020e128d409034e85d08393ab29491154c042526d2362227626e99d8e908fd6cc70128227529a287f1049dac92374c0e362464fe26e90679274ed666e40ca994c265725123496a21072724e1551a3ea045b4929551a21442c1cfa8f9d90325c3d88f81c8c33d1f939518cd1426e9733889a6925969a4429038c86110640e828f409f6363142052e67119a2d344790993cb444925212854781c5b28f1c8314b642a3e462132540a348c91991927409f65705))
(br 100
(br 61
(k 8 5 11 0x11110b092222760246d0a425e3351195467aa28ad4d45515a81ca4ae42447e7a1fd0a11f62cf4926978834c7c30cd48190640d5b1940c1478a6a17c9a8814b95444833a25e22052e698f857092690b74525e222369584ed36b3191122762da368ac581c343293f8f89f97d0621c4e97cb64ec88a3f3fae91f4b887424419c31b0fe8142bf40fee21e4af92984a36064648c9a497b850d2485b10d62a32254959168d8480f24d2fa35c303045cbcbe852b82f96c629078c89185faf9e61227e5f70c0d3b2d)
(k 8 5 12 0xb940d2f0789a58a18dfa5b054c36820715495d0a1e2cf2064292da089bb3cd3231d9030c6426a2571122f9a482aa21c25f348e1979b4b72b10a67a2c25d4e1173d8c84b27a570972267a4659e69a992711695c665e1e24bc7c83907106cf81c661a4ac8987f0fe8933cd33b24e4bc7dfa8122284848de267c0488c266a16c53e2240ce180c6c4ee7e12e88b850942888984749019d98c84cacb68f0b63a4c22134d3a6069d9691b2570911e2da041a682cf1022268134a25fa14e2dcac25e5646e2367226978571a5458f9458d90321225e6aa0cb6565f25610621ce30367a2c889113f682186da0c538d0425c7e25e8311a2825e7a3c52d4498b4134cee1a8d))
(br 112
(k 7 5 8 0x12342447c448d9019d87b26e810c64edd28f88c94889110f6814bbf43a474a152e1ecba2367b1372369774a3e222748dcbc40e024ae1288a3e472d1238189f96d1640ca39292127b9bcfd071529fc8e5687)
(br 64
(k 7 5 11 0x8d40e8af11194683dcf6b30126a235161e3353d8275b33595c244592711b2328a8524f1180850c6c81a2e321068b20640e367b5064a42484a8497a4646b645041f542d99b94192c9c6c81c54d3eb66924a4d992c66570524a08d94ceea225d412166a4a4830979bc46330d12a4068221a49627419d87b127a0cec42a2e22fd)
(k 8 5 11 0x1fb412e69ba2c97a6e3c41f5424f50b3512e21a6981c66570512e24ac5788973c66a3f421c77592362165a3c5b33507d7885f24ab26925815e6f1b24a4248dd4e6af12e84fc3b2761dd04d30d4dc22e6e1a5034bc6e227b0d6495e27e94d496523644b9b2f18294115a304849c60ad99a91b4ac8da4af11e22332b9b88dbc5162bf034ae4b6b23625b094e854c24d978cd41860a4acf13e84ee4af13489acae13292e8424c650606f10a99289abc42d8fb2980cec10b6d8092d4652581c6c4293a9493f09bc94b642a3e0a4649da072524b0578cae468d))))))))
(br 69
(br 103
(br 75
(k 8 5 14 0x6d0a96ac946ac046a85ec9e57051212ef258192d2922265b6949c81a5aa4c960a2e49d9adfa0fd6a8895e85e9f51a5314a46927818a52350a2257a6b80c6c2365a5e832a04478e2d51a48d12d2f64e6b0ea1bd721aa750ca27a05074b92896aa45e92d6a8d52e60b2712d6a8e22f440a864b3595c24818fa2965a1062366f2d083368b94691b81c169a10536cbc32af481952750f62aa04968f6692364a1a4bd7e88d2ca516530509d40850e968d102979f60ad938c64409123e8d611229496560fa47cdee61b485064c6e027d1aa80a248ca0e5a4ad3f1537d818851514a5aa7d0c980937a885cb542257a34b2642fd1aa34aa45c8d54a48db24d2236c9979c6770d0ff27e6649c9bc6f1e1c4b90d20cafd38d047b9d87546c7ea7c8d8957e9eefa1d4b9c6c0204a71b3ebf4e29f2367b093c6dfa929a69311)
(k 8 5 12 0xc63d20a84a1454b64159aec06364a45ed66327d0913a9052f4fb351b28d88d828f186a94869274250112b84c942744b4d71b5ec649285d8288780a942e8fe1b271278710e2d935cd6963302ea4485202429e46ca051e174810a542c1415e0af1508d95c8f13143564a94dac3150a17446c15b28126e5245e8d94ed2e5617b4b3590962cd4e25b1aa11f0b8288511a42b64105b2711aaa19a8d50d9214b30108527c143490b0d528fd4348c82ec667aa126e9482a974f192b6502831723f4348e2b9a142e5197ec9cb61334a4fa710f286a14349fb2741905484314fd8de44349256cd0c1a42a8d2397e9095ec9c25a7d8daa66f11))
(br 79
(br 82
(k 8 5 14 0x44d010ffb4c6444cf19090ad508f4f57a17b191275e85096c9da5c4c3650636432a86d30b7484ec7c9a8859eb64bd80927364205b29d10a8d78c949490a216262a4548a99dc941f4b27b1b20b7299388f549748580cb43f8f1538fa2f4788ea3e98d1e2f44193d4793c1d6322845ec651f271253488d6cbc4ba23c479069eb6453a350b050319f4f618cbd4788309ea742c342872710a47cce4a26b1b0499ecce1a0dea19ee0a1fc23e8a4f5b249e172514e1d51f0d1b25667b6514d44ebe7b9b885106490924697cc724e3fa842488f70aa65b11)
(br 131
(k 8 5 14 0x1414a4354f1a5c94366121064b4d1094a4419384a523011aaf11a96c9493b9293b49e5a24e38470973019dc945e9416acb6be24b278f8791aa0ff2182d4c0592d9b25512d958f25f569068d20a415b2b9be9bc428f16c846bc4a210a8d809256a88d24ac51721fe537d828712e4692161a810bd488fa1a5026291f17b094e83c4fa6917a569d42f6129d4b8ad2047d0fa7f17a1f4a675274349d329288710a5c24e2ad0e247d5a6f13a831aa4095a9717a7887496d5a5146cd42068a080dae8b3392a1a2c3272334542c5167e2f47b9dc94999259dc36821033549c4943a8ff5d3dcee0a4954324e5498e24e7d9497480a1abd21a63a3449cbe6387b869a65b11)
(k 8 5 15 0x1e337204315226f0915e83ed24c52786cc150a2141f60ad9788d49297a495b218cc542862a141f60ad978cf4378569d4d91b217502c542c441b2811b2c503498b13509355e8f6961c24de22c5428ad4d447c4f5032b82b15e33f05f104e223482c7c9a6c838c7c70a7482b657250871384214d93897c268869fa829c63e3853a415b2b9a68fd134d5071349f47ea0a2f612750bd84a741fa393e89d2ccf4354fa8d2121c4d63c4d23a929226e19e8f112d93925b5c242f53b130712b51b0d1ccfc348ad3a8699e8a49c4468fd4163e4d364a137da66a10b3d1c2384be5ea742148d0ea7182b65fe2149d13a46b650219432ab42374d3e826d0572710fa4957240b642184d3590d2328490afd4187d11999ab4ca36485409d62297)))
(br 99
(k 5 5 6 0x12f294a111390a1a41c3ea9542f114e44843a867e3560e29c358dee10d63fc6b4498d4a85)
(br 82
(br 166
(k 7 5 11 0x8305f24af4852326a89dc2ca5c4c4790e3dc0e4ae907b23606f103da5c858f903788971b25cc945cc7e42102871fe25c851724d2fc7c3d93d2fc0c20d1a21c42a043da3cda0daff1a4bad98cc140a28d7f8632be7b26e9aabe96a34be2e424a05c31107b4b897888671118c91f46a5cf134899a32975e88f11f0b8180d6872491f2cc64439518ca350b0d)
(k 8 5 13 0x3fc74c6450b548c89d35626236061b4bd11f038588d2f497b66024a44bdb29d0f681a35e325044af4224f70380cb44857a1732f21c3d91f0b92841c0c3665e8f2ec14858698295f24b0b5e8af9fc8f96c441fe47ccd7a11e978885ecbeae4bc1a5e27b8f88321d0b81c343c64244c6aa3620d1f0b089cf57a8892b2972fc785f81c6440c6c91fa1a7652f19293b44495a4a8592f8caf447d0e10b33d765e8d097a0c9e3252e4bd0b1068d42cf60a494852170523223dc311968f122221ea28d10681827a0d0b0b25225cd28197a25e2220425964a8a228d42c661b77))
(k 8 5 13 0x12d389a4435fe4341e8bf1f0e23388d2fbfcd2c911220412656ff3383a90940cbd1e102384d2ff2582aa3cf6bd0ea24a3fe5709408ff509054346b2563260a8693c448e22f4ce2433b2fbfcd2d5102205fe2342e6922f82997dfe6964886a0490bfdaa0be1b5fe6903f63284cbd1e0cb2f34884b54be815e88508dbfccec90435025f9d9217f90511b0d42b541aa810ca4ac86cecbe697faf49607ed243f87a4b34b24849096a832cdc7e8813fcce9734886a04525fa4ee1a6910249daa4b6170925af5124b5192330907f924c64bd8a3fc663fd2e692be237112bf0d2587ed24d240c5f23c2fcbe12bd0979d88f25d7a42b5449442aeb1910aad12b81b1696194694bb84f74d)))))
(br 65
(br 79
(br 136
(br 141
(k 7 5 12 0x1190c50752c45898ca49b2c5348fd384f34d429ec7ea024dc7ed66de11b4521a69428fd93b044d47fcf48ccb429e324dd3574c350a43552384f6a523229a9bc64fa294749a49aa323a47b9b9943d87b3087b329f65a514a925a27a2fcdeb3198685509a3d9a45c949564d2c112a1f47f9e8a90f67d3ad35fa97)
(k 8 5 13 0x13544c62c8c3164620f35968b986ccc90a1a4b46ca149bb848609b3d4349a9373282e9851f2d2d9ec7ea4a63a1a3f47e97486314fd0e21c64a25cc186d7e660e190bfc0fd829a50ac725a3650a4b5c25253d21b2d7e90cf64d43498a8549c528a53f9c218b332ecf4748589ed8e1c27b1c6522956f07b3494b3514b272ecb4205824052d28a94b04c28d25a62874cd4c530c349ea5a4861a0813d8cb59384f240572fd2dcec8ca7a21452c9caecf499a364a49dfa04142c85338688524e57e1b070a12ba7d9487d1a61acf2523851e2152586a965b0b))
(br 150
(k 8 5 12 0x4fc6a9fa52e0acf07f0a930b548d839bc277298385b10a610ba4287d0e4c2cf46884c1c155fa1ae131319e42c341530d4bc6daa2268d91b3e88c9853a977084ee522361b0714d3e86b32a0a9734cd41aa46c96264a4cf0fab18088d2a43159e0be5b46d2e1208f3d9c40d3492fa34154e26c90b0111b62842c251b2582c8c4e89721636216164d449ce329364858084690a8f828d511a714642c4654b88c924f6691012c552564b18ca161aa5)
(br 108
(k 8 5 13 0x2f8814243d9a6333524e1c48d1273187f96d1b3d9188d0fe93cf6360e21fd0b3ec8449e172983885102429370f743a69743f8a52e430a054114aff2da344f6461c523359f40bacf296db0b137b6a4e296de28291cf60248c3fa463dd34fb1b8cc14528cf0b67b0b63d85b62a043f8acc6d0aa518a17cb910cf219eb90e2629a4679042c4c6a52d8ff4d2e8b92125643d87b2daf7099aa040bacf1ec1759f0b84ac41660249e1640a953b25)
(br 80
(k 6 5 10 0x41c89ca43d91b1ec428612edb633052123fd4a708a514ac114b25829056a882b0482834c158a184e910b098590c20884b3caa414d2426665b2e885226d53ecf4409aa354848d5899ee7e4d582fd)
(k 8 5 12 0x14b0b9e91a535132a5e325127949514a64646c2d94a16c7fa697452a364b0516f9b89790840c14506273f33e4afd282295d24d6521d2f1252252c19a9847614a9aba41ecc21fd2f293e8408f23f4973e9ec678cf3f8631fc5c96d2e71ac8ff172a554c3410584a36463f43a85d82a341fd4b3d8c93d24618a70d75058cd2cf6464379195651352c36160f1accf4808a8c16324651b2326a316b23548d05d9ed6482414d2c126a8987f44e1a1fd1a1245de0a693a46ad667aa58d93d29a67bf50d0fa7f87191c147e8fd928c508705076a5869a44949091b0d52aa49e885cf64a3fc8dcd4469514867aa586ba676089b3dfad52370518241e0a6f0d54b86920f19828f10c297306373520a80882a36964141f4c262cf4f612f25e323891b058dc8e9285)))))
(br 83
(br 82
(k 8 5 12 0x276858f189c842367b011b246c91a15119e8d926f031276ca066b26e97842d451a23c2e9d69a1728d1432f9ec6c5094f81c2e330512f909279d8465059ea844785d1a4fed9090c15726c93ef642cf125c2e50a444d5359118593ece0ba8d26e7b29e2366e4a6031b05937c9c1c4874329e3fc2e0725222ad9aa2031b1aa3d9018da5c82a164fbd87f0a170c64445b242c06a6464286336f044c460246e334f81cb43f9191fe5a7890b13da988f8ca5e221652d42c4b6327f8de7116f9a90b90a5a092458c8ec3888d2c8d624296cbca59be164f429330de29e6f9ea5b1b08ca4b59a7c2e070d)
(k 8 5 10 0x10324633a34972261128d9d89729e4fb38890f697268ff1ec388613da241fcc69734842c7b44d3ca6a1aff81b244bcff4b897a5e9a206ff0ce7b468495029718f4d1fe19cf644a360a212650c72593c3292e7f06125cf68f9686313c81bfc259fc9684b54a5c3f90a21e061126912e8f88d361ab10649fb0d4b84498e4311b31a5dfe224973f9232a4368fe979685d1c24b44f448e15fe464b25a8d069379ed0a1ff131257f89d78a0a3fdfb1b1fa60c2d42d5))
(k 7 5 10 0x13b06b37c1c16ca9468856489d6a9b427562314e11c281a74b67b1099792d8990307d88cd4e2227112272d09d9692d8893dfa4bc4bc389a67e5b40cd624a7112d7ec4c3592d7e89187d6cd9c9e81c240e23db649e2c480c953381c66963546a8d59ea5b0102e50a96b25fb131433687f23e5a0ff2049f417ec443a953252d59a8649d424b412da044397207d969ed924f7ec367697)))
(br 75
(br 103
(k 8 5 14 0x25e6b26e2053f97d6c2f51a3c4a4d2e6b2b1e27f84de6b2f84a0606c98e5e81a3e0212d47c067607182d0e572120a326020fa565925265b059a86916d31d25fb1b09a9965a1028d17a4b53a40cd6121933b1932d12a2b12540d25fb13020592fd3487d5ea064d43553b928c9898fb5f11a6d96c349ba5a26f25408554782a95b253887fc4ca493f3b13f1b9a87fc4c329933b0fa9bcb4349374fc6dfb1113a0d6969b4fa0fa814fa062f52d24482922a122240a7ca987535c0e364b43fcd2a112f5e8bd9692d8687fc94a18fa6c9c60a6d03e9c51e0fa71409251c48184d24468d99abc65719)
(br 79
(k 8 5 13 0x3fc83ca5090813f8ff20633050bd8cc34404de206be20281a4bf47e9b24ea0a4048cd7d4b2d20a96869568a5495011030513a3e9c6861c52d49494c05c246c2367d249030517b0d29a2854b2d8c919524206323fcd3697e8d43486525a63292fd5086a9b271292fd1024660ee13e9847e9b21acff4a87fbf480b84fa0fa614e886cd4e107f86ba5aa284309b27d40cf456e1a12a6b0aa1458cc1489bf4fb498d838c34ca23630bf49b8d26c9f50311)
(k 8 5 14 0x690d2d510d78a9464a024be5a25ab18dc648f91f96b846a9622363525a651624d888d51951b11b91cbc7f23c20ab19b91b1fd92815e90d4846aced1b11b40905435632f1021faa16abfc195027f3484963f051358fc34435055e9056c93d48e23450da364cb2108f88824b261b2d20a4bc329febe1fc3fac4db3b2323fc923fc32c7c8d1fe4f52d4bcd71936846cd5e31b5298c9b892d0ca1bc5fe2b22f4872520b2d050cb6a7193863f031233c50d1fc7fc668a07f5892d6c97b8f848b113ac91fe848a1bfd930321225f0936830902fd11e40c2692bd2a818503491fe3f909a4ac44252a277053f502c90f17fb54d2102284a5a8aa6dee3223f2923e3490b19869b4a19059788d4363e4150321a40e8b1f35bc54b2b)))
(br 79
(br 120
(k 7 5 12 0x15452c3424b09508810a1ac9747d348254d33d1f5b2c51226c89d0fa8fc354b1914218a85286da4e81bd4e3e9a43ea161a12584a144eb659e53450c64a48de364a21421fd231bacc146cc0420543091b29d10a14f1f4ed030d081919420c305429f67b35)
(br 66
(k 7 5 11 0xc50cfa4b544b5c21f4a6cd470c469205d4469b1962b1c62a36409056a882b5452c6e5a103497e93d053348cb110f2815687f9033d18e328e12f8b1314d3114a96c40483985c212a911a4fe434e10694091f205b311629bc328616383ec6c6acd6924b50925a8dc458b23)
(br 48
(k 8 5 12 0x2b51115a692be609bc206be204439374ad9f1911e40b658a31c4ad3f9ba3c7e85f56a06925b102524a4a0f431422951f050d241d4b2d1035f2d84be0e8f1b252a0e3145b3f60a813783e9428707d40d7c2c4c18cb1416d3f478de0be5b40d266e18e479c41b2713ec648da5a1a4d93eb142f4aa204653ec0447a331191d74524a499f2d89831c4788f839c64749828bd236d980834922102cfacd2467bf414a8f205b30112285ba64a2162f66ae9868fd11e3147f7fc142047fc8c0fa62a06473d828206473d9ab6483886c1d4b2d8c8b487d85a1a871d2574814fc38c8e0a48c9fa468f96d26534b)
(k 8 5 12 0x5290788d0c41d1f3b14b2b17a528953167a0d2c70b66ca06226f0d23e8694a8d50b68f1bc0ff3d2da06920df2d62cdc58a32628c59e87d464c54f60231c4796d1988c8c838fe62886ba447c657a2948c98b236c874c94a4c645e8552964ad9b48c51fad517a1f5ab352059e1d47d2169506ab066a1f4d94092991d24918478fb056cb167a48c918fa811aa464fd8d8cf1d23fc8184cf462bf4b6354ad212fd3fa844acfe13b2513b0d0b147c646a4241fe1223e335967af427b3584838a3c9513b409fe0a0e28f19e9d2b24f6128192b647b4b))))
(br 83
(br 145
(k 7 5 11 0x16261042c26572f206379ab1f08f3085ea068f2844391126f0328abd47c96326d11e23f0323d9223d62c520a4ad03649356abc42160a234f1162c5818889bebe11a8597b1c20b2b5e8c7111494c746d24c218e95b850a12a630633092b89a35e267)
(br 82
(k 7 5 11 0x97cb4aba5e95c644688db7859226061750b8713a44e02234c78292f0639651b054b6334b086285112370111a63c14bb37046cd63231e4a1b33b0c79288d8cd2c3f846c458e6f3088c8ecc742d7c438ca47821cfe6386ccac3fe9695c6486852390311e2c974de6d2425088d203358f94323e8d8284398481a7481a364a092872569b9512b2136d26110a8d9ac7c9bc0e1af1)
(k 8 5 13 0x1e30d95d2c8892f649e3371091fa486134995a06234389fa6390d789a59208fbc656336a9bc958617e90d21a1fb2b84df50213afdac91f2363f6766f10a3fcde2209d9599c348ca4e9844252a859a87f1e284a7494a3eaf88fa75e2890c73fa15aac104de335321b2b5e8b16c88f105959c2ff0f23146d224d26f0c9378c52c462962709e4863fc868ca871bcff37818959193858f2f2326abfc1384091970cbd8f5f25e3387e9a4889024460ab110ed508188a32e10ffa58ff42e070923cdc2128db647ea257a6a9bd0a50c46b55e34d)))
(k 7 5 10 0x1fcd50a5588ff05080b846a9c53a255620ff0752d7494a124350985837c252341d3a464c541d237082da4695588309bc78a0e3c6865b28e78dfc78a249b86112930bc429af192d0cb71952c0c0b743819494255a10b92d743093b464930323280c1d4b11))))))))
(br 75
(br 94
(br 77
(br 78
(k 8 5 12 0x7ec6c1027b1be4b0924a139af8a17cc96062253d272295b3351f20f6a56cc960214380c842556d95d1495cd44bc97be4a24682d8e623cf651589694d5432584c8c47a3e4959e0b2f9528e1113010ab0d1aa3ba075f0d524af98186aa9c4684550c96121f2a5809b4de2026d2063f612a1206212350f927a94da4850d0970920984f72d07f214b23e67a4d47ca949a07b3687bbda047c885468f93f8469b4de595387ed541eef735808b13fc19e5e7b33c2c5fe458b10f6cf20d7c958de19d6216345295f20a53f68f1b19f2b11f233d8fd0ef2124213d4a3ddec33e432b979b4a387558903af8566128f67cce4b19)
(k 8 5 13 0x213351aafd1451132b84873808214898088122612a76ac8c216424dc86d15f251d3d8487f94a489132121214a693fcdc4290244a9c52c06ea48452c04809f24847ca56071fafc144291a2026f1ec809f4924d482a4428a34e61fa4be66a740c640d2255f2892321351a2572d7cab4de2b59e1118cab4819fc06188a5562cf1031fcf62544451aad37c7e8a058d7e4b1105192c24a48c1254a48631f52b638fc142c64a11a6f53c645289142cdd0204b3a9624bd4b190820db2f5291956911282445621d437cbc97a94b19bc64532505982858e33659bc051e17b97846ab6133510a40d2ba292f9ba420da8f86d0c13b9be432f5292147d63051435392114f519b845cf6ee0a3490d240a9d1a4f4a752420453a36566f9787558c65fed9))
(br 69
(k 8 5 10 0x813f40be67468fd7c88f3d87ec6d090fd5cc359ec90a12d8cf36836a9d1a08f3da9c1ca7dfa10a6f11a47cf6a770cb406736bfd1a0ea517c88f3d8a11f2468fd0497ebe4cab96784be4a654fc645352a23d11528a4a8f09445137e8a713e732751a13ecf26e2225f2e53efd0ff4f84fc7e228d829211b4414da6325e52c95cb66e2353b691024ac35bfcda1448d1ec6942d343284ccd28f52b3c2f8ff3e8a55ca7e32d9)
(br 61
(k 8 5 14 0x1211961288cd4424c242622fd024832cdceb090ca29dab019ac8c958a54463e4ad9e1231f222fd11a0f34532ab66e4243e6be4d4a88fbf42b321959fd4e254a50fea780c14a48655088da44a11117e8590aa79569cc2a8cf4c9953e2571f21a4063721256fd159959fd4f191139688d9184fc8e9647c7e8fa4d52a9f959254642272b8c88d414a4c668aa7409114648892582a32b11219588ca426397a9d1ed919229411e99326027c95464a8f0996855102324ab0114f0d25a83c266a21a25e6d8491f81a9d1a44c47e06a77084a9543ca3ea711f96b2420a85fa384809625511b1da8dc4cee50b3c12da9c7e060f9a1c7c7ecbc8f85512f849051a6d95a9e329d)
(k 8 5 11 0x1130758c8569cc43898890368d1fca69f12511b1312f5ca07192959e2e42db043e913465f22e64a533846aa0a0eaad8cbf53e6b0d57f92d15a3c9fd9e14d1340c11a41378e123446904752fa7cb609f80b54808fd53c1480a0a235055cb645c9f296a74d73b0c62b4fe3f426b19247054690560bfd4e08244a347f25a0b9398fd1a5f082364fa284fe2943e9046a95b4923b3cb60d590c15351094153e4b453c15b24ea344f853c15fe29e1a10546bfdb24e846b65731929a1e58217c46439c251aad20ab94fbf4d72b))))
(br 92
(br 126
(k 8 5 12 0x11b1124e8d899a2c88a7c97a569376849d448d7c822d1b11222f9a2994978a5d259e13a937cc94275f28523e24d0a04cc851b9d84cc84a6a722249ca9eb30d8fb548c91923e6b48835c6418c99424be93212d595a1546c91114a88ca427112b4fa352611f45a564a93b2928b46a7db20c71f042a4e4a14e630916a96c1f426a15322453e6b8fcec6a831c7d322226b4fc6c24cfa2368ca1422502d509a3e87d1c4632fa4c569da40a7e9223f3123e8c893909f4358c924cbe854ccad4705)
(br 130
(k 8 5 11 0xa5116ad0ed116ad5384cc7c3b4e27d28aad4f89089f8fab58227c4953e18c9ea7e3e6b0992228fa7cd71b03f9f8f18f8a9c7c4092135ced3f2b51824b0795bb4710954f8854ad4a6b6cc9c23eb1496420b156c8509958a32ab0d13e40c839c526ad6094b10a76a5610b4b23a95b3190f905f3e65647e761ac7ccae8a9f6081c4a69f08694d3e2762d0e5e26b4889f09f3584293f199597c428c19490788cedb221453814595c66f69f3881a496a742b65168d)
(br 106
(k 5 5 9 0x10704f96d1b0111b0912584aa420eed54a0c13f1b386021272b84a8c4265640636c9)
(br 118
(k 8 5 13 0x146a915ad952927a2c4c28d4595c1c384a0851d24d94aea2a98984696e0f2524e24b4124a9c88d506766b46d531114547d3a47e1ac9097cac1b2a945a7e0e5042827149a7c2949d498a322d3ea90b6245268d89827e3e49c9438853d7e3e4ec9da95268d86bc43c63e4ac8319e8b6ca224ac95ab41c4b69d08a1b51a24c49a35e3494443ba5622d2b328831ac4fa2d2b4eb664a146a90436972f99a7499851c6e73110a9518aabc4a945c7c3fcee4cd132677b11aad26697a3d161f46d15a650fa9315ab2a4b1395b654b19)
(k 7 5 10 0x11111a23563091c2a314a3653e25e4fcad4627c84a061953e6b1fe1953e8b1f32b49c646c8930da8b08d4fcf4127334fa75f2f11268f89d08552b3c9591f539b4429419d8a3cac4296ea29378806d80cee9aa55491128246a3e9d095a8d628509f499334bc9f266a588541a9d1633d1f0a760963118d842a9c4292946c0c5163ea31338f87d678692344e90e71b489d215329395a96330d)))))
(br 96
(br 106
(k 8 5 13 0x27c7b9a89b37bf44cd1a24294d3433e373d349325387b07b4d9f40b7036793e0d69f8fa354611a4ec044689d9ac1df229c4d90346a8e13230b64ed3a2a44d54546a8c4ae92a6c9e122033314628cfa08d51c066b5d4f63e2351f0a5468f694851d1b5d29e7b018dbc42633b08198c7dfa23f452428fbf52a17c2fc0c918a397e5612c2ac04d73b28a7ca069523e9b4688123e7f1fe8f9370d24203289f314cc86761f2485332b8fbf54f05)
(br 130
(k 8 5 13 0x3f47ea04205fa9f0c624d3e2071ba889f0be930ab019d91133d2a4da34a70953983fd113992b433f83b9943a84668b5fa1c7ce248c236b611a6583c45461e32b0bf3726e1ce568f9291074de52499d9c5261ec484f6ff0e60d67338a4c4a886d7ce30309f9b92b1167ab426c5163e7b0f6992361ecb683409190717cbc40874f89f9dd14e20caf91a4fea3078c7ce20e2444ff43329ec0f634ca5fe08fd14e32978a6d5a46c9313249c7c8d96f9491b88883d441473b35a7ef91324fdf27f8fcd44ac8d9dd4652c4ccad2627d0341c649783fa0e520ee9fc7df29b868770ef1f1e30314628d366913681c64809264ae1a4660612a95a8c51a6e3ef90a33288183b651aa5)
(k 8 5 12 0x9929cad12b749521372b09b9584fd7e3f397c82a4f9a88cf1476f9c8a94e6373b0ee4ad2628c7d0fea73d92f4dd011f295a9d371f9aa944c9035387f88549849a7e6e8d5694d40c9bc4447e072b06b4f8711f2590fb3729e56930fa25e3c656933891b23e49cad4e7b1fe40c818ff26711a391f1fdf24d9b87f0a28107f7ca154e9b0fe8184f53f1b88a0d4b19075194194f7115693247c4f95b1115a1b227e22a3469111069faa99424c3dc44a96788321c46e22ad4f9d632fd)))
(br 88
(k 8 5 15 0x2327b11e9b026db31196be4479193d89d4d9370a6d2e327b0732291a3d89d95a6e5b091218092b26c4ad3613723be83f8ee9b24e26cda9d92cb612d520626daa2327126c91b555a4acad08133a36122351b1011aa4d3683696e7e9b0d5848849b64f2b9683fd3669136a52da1ee5623c36cad4b2d1234d8770ce0ea1dedb49a29c6328d6cc144d8959ec83137118c88510aad04ec95cdea26d4d8890895ec9a6d54b54545360891dd7b269b5524955a2a49b4e846aaa1368d92a74734744446a3215337479062332b07f09ad536aa49d4da965b0d0838c8529da42424cdb0d6a92d52256a9040c4d0aed24e0ee24e567f90896cae1220d4a49c810631c6568f42c1414f1f82a1210596c6c14f2182a132b9390925620c41a9cdb0d54b5546c9)
(k 8 5 12 0xfd40c4165650e06f11fe8b0733a837c35aa11a8b105a1882d0e5f2b78a4c8684edfaf94e90d0ea40cab1904f9b84293c278c27789bf4f6cf11f4fcfe04aba65b034690d2359e415072def135481a9e7619f038d8308fd368f20be679b50e3983cbe40aa739fa344dc53c347e1359e693f92c33d0a3688f3992f33ce25b0fe3f4d54bd1a2148d678731648533d266b958256067f13fad886bf65640d1b679ccf6a3)))))
(br 81
(br 100
(br 126
(k 8 5 11 0x11e26e7b328733693af925e4de56628851168767aa44150244ebe4ae6e44c95cdcf644c23edf2b027503612d8574ec466932b9bc9c3f98e226c72d884a2c3293a7b2264b6132b9ba15f24bc8d9c48dc6421e7f132364fcf73767ab4408812225732847a048f9326b4284291f40985aa099a2c7c404be20b2f49a148991b12b9cc36764fd0d12b2bf3b86ce63ed5449052264264e11248cf63ed511949a748893726e9397e324ed222130525f192124be333795a15f2b9)
(br 98
(br 150
(k 8 5 13 0x1070d33344c4c50740ea32308fa1ee633c67c9d0616c444968399821d5a5f8988921a3495aa533ed68b0cf7888f828b150434aa622354cf8981b662b127221c54d059f1386cec23d032d8459115391250486c451f4f1e31f9892f9181fd526311e915283598c8b11643563411e29167c6c29d3f3f8124ae6b67843b3c8f0cf43886a127147ac4b64345893aa521b3f21a435124654a8f0c23691b8289ac250a41456c348ca0b0934b3e6e2850520b1f2124ea8a78b3e472b15f3f878c163e1cc78a344651f81a769a095789014ec7e464c439c0434c340f24d1b50e1c4368e27346c24449236a9114063685589310e70d1236a88d246d5818a108a3ca34e70903ccc61a18448daa7984a74889350be7384a1444c3ba563f8f91b08b4ec7cbe11f2690b373fbc55a7b)
(k 7 5 10 0x7ca029d1da40c81c651153ce48091b76aa48393b89a6a13b1f808369a4910439e662ad82bc440d4e19f1348cf646488841cc63289ded1633c711fc4c60b032622a3379a89d24f379ea8657092be10ecfa088f21de23b858cc48da96220f1988f67f272cf091a28a79ca661fe6f190e227254854ce67f373fcae0650446ce29e8a9a0bc48c895c66064889da95e345045cdc77548f953ce63f0d))
(br 106
(k 7 5 12 0x10520b313e63e4251e44c0a736cc60a84cad621dc3b901978fc768ad5282da15625f2ac9c7c8a290e94c7d13788550c20c32d3c97c2275f309ee128d0a2a626d82a129391f46c8dc9c8182a95d1647cf75f21a4150d9d9058d9093c42372d486a303adcdd5a7f23e899da2566d8483fa0c47cac959262c53757e77312262532d1b51e1951b41a961aa9)
(k 8 5 12 0x13720c47a34b9121af90925ea78c8cf15488888cdd9e4249da6c668a4b4438fe9d11a4ae52a99aab456a6a2b456c847cd1456a0e4ed745c87f588b94e9230311e2765e46c418fe9d58ce6322368f11e328478fe838da56b154a9426b1f0ad19ea991cae528c891b84b108b0ad4596e4e549239ac7c9092911b4591b3e263c48fd1456cd61aed14a3e48fcae7a768a58c931262939352d1279d9064b50aa55888b2365c9371f937236b98fa142165e24d9f092b63c50e18e34a149589352bc497a33092f84a4db2b679c44acae22d261a446e56570d22bd465a2d68b21a14af91ede33baf886ced1b03c65b1fa8d6c6787ca166a2433f294909f25714296b3e4f2b9b9fd5b05))))
(br 130
(br 92
(k 7 5 10 0x14576a64304be1fa943e923768ad38a7c3b4459c53e13e6513f2b1c54a5b11e4ec60a05aa2769596d6248c2eb549192aed0ba48e7a2227d76954569c53e79116364ed528ed1b27d4f852a7ce2832568392b1169f56852a7c2c4c111e4fb654b1b41c641029391b4ed2a5b0424a25b4acdd3e212896a822cee2250a9911b0c33b32a7d06fd)
(br 96
(br 70
(k 8 5 11 0x818f91aa52d453f1f13e2630326a9fa8c8c40c5b0f99fa07378f91f919ec438d591843a960627e572468ca859e9b0a59b8cf13d4dd4a5f81883404a9c9c67841a94bf036c935244679231950c6c1e31f4391f11faf9aa5b25f370da832f9271531dcdc49e9a833f87123e40430a066b23246365064352335c6c838ca5041c4be9323e20e464a636697896d3f3b10e33ce25143c98c24cbe715352a1263090d9da7c4f89f3889f4a8f1294bf732d89527ea10d287145788f19da7e463c503246d928a91cec3c59e3c4933fa848d93d84836932a18c97e6f2b)
(k 8 5 12 0x14552c344393ead15a62c0c2b5458f903112699b8ad15a9f91cec4392a2129506d6a89d9753e89628a533d365b1221fc47e1b5f10d18d373748d3240ccf2764fc9c499314c9b48f87ca052298bf52a10f03043c8ce21a4fe9f5685b23e9191f48c9f449344d98a4f64f012023691f7e8fd48a5448840e83594491f10f034dcddaa790da4389b9ed2a49c49e6f292071b5685f11f236519b89b93bf43f662954c84d91b10e4da4f1fae97446cf64847b2e92149bf5aaa12064450e21a6521a5d4f87b1fc3da7c874c90313788a043fa649e9fa9f4a91b27c7f13694a46f1246a1137036a88db6483cec4353e3e4a79fceef121a67c0d4a83))
(k 8 5 13 0x4b50a24af9788f130a342f93724a810c323a8b54144f13889197c789ac7e884c44be529851a9f103206cf19e8da48919cc9188d48e92cf3c89f7e88d12d93cdc4390321e4a24e91cb51ad52229f8489ea8ef903e9451e47cbf2311b3f937244244ef238f9ec3e63e8729438859212459c4b69f78850a125d0f7231b224495a4efd98881c7e469953b1452a0636498a06ad286562323e65a8520e5291b8ca3c4aede4b523247519f97d1a12b43c0c81a46510a2cacfb0924e49d372d1364064ed5040cad1b3f92b4d8216472d6aa8429536830b652848e8b03142154fa818489b8be40c9ba04e3190f9294b6204579b93791cadb28d67867c6c2aa0eed21a31dda4ecc791cc49184fc8cd50e681cde4a1fc46a3c1ee4ad54d88ccdc6793726e8f27ebb2395c258ab1)))
(br 120
(br 98
(k 8 5 12 0x50c648ca1c4650d2ea824266a8d11686aa422440676699a91f1099ea545bcd28d21a366d649646ad7c87d2a5da9f0244bf23929253d82363f2311a8f89cd766ac180898cb495a5a9f0c68088f4d8cf9592d40442cad3e2b4f723123568cf28e28acb239687b81c961222ced1ec4ee6e2467b2a4c71f27a0e68d5688342a7e26d50224f75b8fa320f67111245c4c4486d4388745dcc8e3b4aea762760335101478713b88756cb6461b3352265663640d139d95d458a6c655b2d0459127b818c134c366e21b0321a69091819f26cab51a4347c8f986cec5766a0f643cd61b1f08f4891f9192b44d256c8717cab4b612525c0c6508a6aa3c9a83bcec8f86cbc86896c34a29f2264d53944e1a21acf81b0506a5)
(k 8 5 13 0x958899dcbc35a7c359128d04fc94d64ac9291f3b86bb42472b8486b89b546c90a1b20854f9c4b72b5286c8d69f54892be40be8583bb429f038c8a896df2465b2a5030a3e0689b551aad11a0993bcd4ad3280a3192dcac4e48367c0c9c9533b25e1452dcae764dc9daa3398fbe427cd6499062569313216d379dc7e8a2649d91f9cbe53b355291f20640ea29483fa641da340b68d67c0c4e8f64f9de7a04fc8ebb358fc045494d4ae4f13103919233d9034d85251b3595c25aac113a10e309c54a2644e92b9789d11e4f912a941a961a15145aa420c41aa53f1314b0d1079291347c4fa26652271b14d44cb72b52c65dab9))
(br 80
(k 8 5 12 0x4de5af90f610a93d665640e53093548491b8c88f1c3136a91b2b5fac70653188d9ed2a12748e6b132563d87f1ed470be3d97636fd6ab048491b41c3d932fd768b1116831624e516c7206678cf89c6e22033e57279ac4c46cba174a3c4daafd10a6789395af913a9292543b84b12ec241edfa4f48d89b93bf58207b84ab5c21ec9f8f72d5893912d32c259f119b92d1f2a72567c89d4dc479cd5a87022c6cf6262fd60a64849da4ad1141e5ab1162275f22a5dacf8c9131c319183110997c8ad33e133513f8489910a67ab42073784ac6b254c949796233c89cfe232d2228dbb40bf137cb5646c5)
(br 70
(br 140
(k 8 5 11 0x52895a96070d13e4bc2b4b73148c7685b15aa6cde1aa59592f222768a99acc52310d4787d5490d56a9636c71061948d911a2cdd5a095cdd265149b7c98441aa420d9e4c4bf03528b7a4f4113f110816c8a2a7e22657eb04a69077692325b312463e6568f4290325685848e14243fa26117114fb642d663d36be22735227112d93124e2067b48a9484b3e6f2d568e112d7683f88cc4f912b3665e2763f2353881be44dd3e515f31114a8189b888b7c6c67c0d070d13913e5b888808c72f98441a569f6ccd582c5)
(k 8 5 12 0x5887b8483e53f13152978f7096a84795a54c94af91b54c45dac70499069f8993f40c137358f99c276a89ae3e9f8089f40e12c12728989a89fce5ab1f11f60a7c21676928d9a2c1c2764b037c813f1f60d744ec948f88fcd582d520610a33e06b1969674b467c0e4b1b8084c91f53ce4a2b048f9414fb6622163034041f65667cd47088f495621cc2f9ed8f2d06149cb65392b428308914dc67a3e4aad81b5612c5))
(k 7 5 10 0x4c84b52b1417d4a3b4a54fae43e562529822c59e9b1823f93113a9282fa3d0aed05f97847d3d2f9892f91b156217260bf45cbb44b662919522229960b153e13e9c952d925e4bc9fabc3481b04194fe045bb9a4b147847aa65e0c132c9c434caa94fb154b1b))))))
(br 77
(br 96
(br 130
(br 82
(k 8 5 14 0x3646110220487308a1a0521269b32f159409198184649a816cc2c21de2364869599b93502f90809bcd226e2b6ca344448ca7f03268816ca0c2c8a1a35fe4084391924d1aff204c223f290de8109346bfe0621c8d1a447e52f97896c7887cbc5063c446943190511a46d232a17fb6449902515e2f92da1440e5208536c7df24dc30a1c4fe0683249034bc3da5e6f0df0d1519485b5161b1f78830a1c429a424e06509ec508931b6521b4d2544319423b6ca35fe6718a4a4da8585d236bd4353e1c46d0db5926e465ff432783661623ead7ca064e3fd420f942c350609bbe652ad0b616e3f0d0ba2033b94c6de27f)
(br 86
(k 7 5 10 0x4648dc9c49cfea107c906560e29e8d6912ca7c9b606514466ca3f5f337939bc85a3612648a3646284f912195e4d0a126959bc3e6569517a1bce62372b3fcde4ecf0790694696c7a1f2b291faccddfa1268d0a279a28954447ea34a11597e9427f145af9e64e284791274512624cba7f0fe4a8959891b0e3519488156495a4e8a5b788794847f48c426ae1c61a8d919a28408e359212937896d0a9f)
(k 8 5 11 0x1a46ca548f8d53fc9c2e901488a0a8b274a9cc3581a6023fce25b428712447fa4623ed91331948d4448d26f939a34a091b9e88dd063e233032242463e908899388d7f99c1192ba7c9fb564e7f0611fcda2127f13e911749a1f27f2a9ce6ea104d3f8fd04d3987349d15f23e440b6493a441a4e69962893be449df24d14f1231f39a4daa24e7f0ba1b5f273039d15f2950736aa068907f9da057a13d6ca063f4d939b142046d9e9271f2737ea5446c733f52a9f3c82443653e2e9cd32c512613c4bc2ea7e373d42b5506a7)))
(br 120
(k 7 5 11 0x84be44699e29d0152cd429e0208553c063624e6f21427d0695aa612d5042b154e4255a18b3925699813f734dcc25ba2cec4dc6f678e9469398d8546569340e334d11ba89334ac95cc52626e5b09f41a6f1b9d9370aaa2830926c64ee366f13aafa024666e5b8fcd54b0d)
(k 8 5 12 0xe6ff13e4decf090d99b9f28891113af952b140895767b1b809350d61ace72b84869206f952b547ca2217b099a9110fed52221572e91a730b6cf0e6bd84cd43f88493a8d27e7f5e8174d3112658a1fc8daa5aafd9ba847e87f21486c0c1750a9f11b7e87986aa58a206f91b33506793f334984fc6c3f8854fcce222052924c8d9ee070d528f92943e55a3e4a59b89d419375ecd44cbf5424d47c942c5071869094dd8a9f1220fd7c9cd3e3e47142839a7d6713aa19aaf47c8f99b8f91fe679a894d44f909e27d0a81a0c8fa0647df33786a951b19)))
(br 94
(k 8 5 12 0x48be424481c6e730108f19e4a0daff13d4f09212969451039b88f146461ec3b9cc4096d9f0992838be41ec6e13cdb2353c648493533842d12fd3e49ea5a3f66b092071f081ce52d3f58a9ac666e48cfd04b60723acba44790b48be44ce7224cafcbd479684ad62978379866acf25e1617e9be8ef99b9471025191c264aa1276515f2256f94f89f3e54a224408c281a95163e423d457cc9d2233c6794e8b1f253a14244de4d49aab49d0e28b67c6441499678733e55a0934f9cc4050933e6a126a782bfd0a1f24bc9ea74ec8d1ad9)
(k 8 5 13 0x8dc9c4ac141fe4e42daa86a74a921a19cd57886f1063c428af9928931937a96062341ecf978b550a3e4e13548183dcb612f156878be47b0fd1fa7382a6440dfe1a43d9b5e21b50620d161ed3aa52223d82149aa127350cdcf17c84ddf2a14c9193c40f725789fd4aad6c8ed1b43f8979246ca749e40d1b7f9110feff4ca94464125349fe770d6788340c9a93f33e4a0ee9f91c25aa1ab0320608b34d36023650392c643f8774fa5f0d0d21a47fb54ce8352bc407598bf41fe36ed448ff0ad8ca22ed678cf206f111b20e62fd6aa8552c5)))
(br 99
(br 65
(br 84
(k 7 5 10 0x23cc511ed509fa1af13f8ff21a38b254e6d10d78b042242364b0776824e0f252969da4a27e5b136a8c113eed8c81da6928a3c4294b499b5926b25e225fe0998ccbc64a46ff258c132464820bf542d53787e86f649b51e444284aa891aa4461a18a697eb053f1b)
(k 8 5 12 0x44d09469a42151a1e442a34b39358da76627b08d2593e4bc7b44eb641676f91057f896c044fbfe3627c433dc8c1ed8a21b034e86ca742764635905444429a636c54f89310d4ca1489bc40c3357ea85aac10f94c9da2246d112fd4151a26448cfd6c9cc918a5cc5fa9511278844d2c9287d8ca2c3e9131b6cbb53e24b07107435da10b2146dfac91b2214648937cbf413f256cbb696206991b2304d937a3476a7e37194eae4405aa27c13f6791bb63225f1986846a4c46c8c8cb660a3b446b24928819e65a2151b051da12f83a360a1f26cc164a10a8d86898a348525a6c85f27d0aed4144f88551d3196b16334b3d91135427e8588bb50d2422a2f9296d946881cc58b059d836cbc468f6ff09d3d90513a7b97a3c628c5828d924a18cbe852629cb144b61a9d8ca7e36b1))
(br 69
(br 86
(br 120
(k 7 5 11 0x44c7c896b560e6f0d54ac529de0e1de1a28492cfe261dd071f22973f6ac4e867f276a69495ac244e33b3583dd252da89434b6123e44a54a4a496a96a34b14a7f8ded5899714b4958f996d461a8d050b55f229aa56c92d07796b561256452cb61a205250a5c952d50b544b5b2a589b1441c83b65da4ccacd2df22853244c16d0f432668993350c10e53cbe96ff76b644ce4a214a78689f89cb54b19)
(k 8 5 12 0x10a7910a2f8d9a5c1c4292f7ebe425ac518a733ba64359221319b8379845142bb5b2a5109444445fa99356625292544c46a2289bf5097c892c1c97be40c5a5be5fa990d992a96324d483c443fbe43c925222c539a640e70b7cb5442a965aa1242485421dc3f51a42c83cad8aa13991b4642887ca7d42fd05f4686b378b620e7739cb6962347b41c46be4a542c141ed3a294c22233f1cc465fa1fb1944e5b4b3b87314a6150898c645292d858e305226275137cbf50ac9))
(k 7 5 11 0x14d8ca9489b64791fa42c89cdd4a0fe0e65d7ccdd3ea108ca235f3f86ccdca517d3e8d1da0ca934e8d952883a229f1fa653889d4c87ca74fd4290b24c9c89cc2e42a50934ebb4484930de4ddf2854ebf59221442a342a93b8690708f6ca9632ed788f907d83837a4c6c9e3072229946a7c0df5785883bb50b01acd31946a15b278a960ab9))
(br 73
(br 130
(k 8 5 13 0x485fa42490cc616950a58f942cbe160e70b50b542427c87c9c47786cd40e32f7cc644bcce3690d308a591e7a4852b0b3790b0ff192560db1985cf5422171915d8ccac369c48590b445b29546a9427ca5928f129c910f198a167620e52b647c8f90d69f46b042154a3052546cae3223442be5fa3046092b399253f41f31946b06969f242364269332137a9616b909ba964220f4b9283dbb49187d908d952cae323648487f3e4fa790d9a58fe6d1252e65e3e5079d88f98876a0f2164a161642c88a3c16d1e850d90e2859d90911e712161621449646ff07b30a3f163b14228f258492f85cad1ab1)
(br 126
(k 5 5 8 0x305250caf918292cac4bdf244d3754b2427ce66a8c91aac1067469aa3546d9b8d560c2d52a1)
(br 106
(k 7 5 13 0x13544c94838a366a4ee2653bc48989ac4d0b7ca8411f0910d988ed4351f0b2164343b52b0b909fd92b11371b61a24af127e3c9fe2627ec906d7887586da40ba4dd2b25528a16084d0dac93986d2ba34848494daff23de223d924b95837c1c95c844f892d2cdf1320e29e1a479130930d37b24d62121374784937a94898a73786f23e6f3186b2616a9)
(k 8 5 12 0x1372e45cbe4468773f9014786d2028f5490b5cb244ccd64cc6d9583dcdc26337a6871306530b252a6caea23045c847d1d3585a15f20773f91e9d11ab9216226719d8809bc8586f95cdd1ea96492b2568d04fcdc7ccbe32544a8a773595b04468ca25eb911e4b9589f4bc470922350a6f35aa5e2a514b4c52b9289fcee2229d350919c88f54a945c94e41c98ac50a152b11c49194e8552d44445024cc549734b8384b6566b52c963220e9d085486161fd2186ac49188f0ea712560ea9648a50a592c34528a595c64494a595837a3c38ae4294de8c9ae0e266a514b2511b2b0a525921242a0c94d73b86aa5e2ed))))
(br 83
(k 8 5 12 0xc31136452a3c1b4d21a4d5848919cc62a95b29511121b03608716c90b36a6425a7f4f88c8f93fa7c3f90b4aa6582850fd4a87f5688510b490349fd5a4b58a8f5892d0e2d91233e65a4adb27310b2172d5693d36491cb58b030ed859fa854c9e42b5b23b4959fc86b150a12b94a466cab532215aa15b9ba47032423fe46d918a909432072b8c895c0c429ae1a6f52bc47e8739692a10b96a644cc360624661042cf32d81a649588842e0a7922425b0b84a5562c902fa747fbc4669b84669ef11927923209d5298452a763d26b14de0a2c51e30591856a13031fa618891120a0df1b06da693a1848137cad4b1920a2330597909078a9632ed18a2cf2b8cc15ff236c90a8d)
(k 8 5 12 0x3fa6484c8c308529b45be925bc5f96a458a3f51a1d43f9a496903484fe2132d6292118a526972d85b54f30512113786bf6761e43986a9e6962d9fc3e8fe1fc9e9d969231cca496f9b98622c9051cf34b14b6a96e4a20721a1879184a6c3448c528ee0696c94246d584d0d1a0b6d913b7ca124b50991b558a12229b432532b81925245b2a58cbc4628694461a7683f98b09123629091a5530d34b85cb55a0e32b13a6cd2c1c686315092760688cdc389da888a516db24651184c1425a5b3c93b2346820b2da49e411a5b96a7592b11224052a4445be22610534b4fe85568d50fd88837cb4fead3c90d27a628c514b196c82c9f2c50c24b4b67f42ab5e29f)))))
(br 79
(br 96
(br 65
(k 8 5 11 0x1b252c6478a34809017883093c52b66329d11b39885cdd1b8c8f93653a44446cff1952cf411b3509d9ac1c2154b010d7099182d85b4ecd454c2450a6254c4c296031b78b545c88d9e27f5285b24e29632d91aa529fc1fd4a4d9e83ac6c8d91b2fb64194fea546c141a4fea084c9d3350e99aa946288d9a933152b7cd54b3b8d8c511ab925242a960a46c7c953350a27ca94428abcdd4a10a98a96660fe850f10e2852d84316cfea5a5a4c528a915242a966610a54b14428bea58dc46330d08d9ce226a81a636c53555248485c9e0a2047ca74415268d1425493a46c6e32fd)
(br 61
(k 8 5 11 0x12b5d0c5408a5126ad57e966121a10c4f5ea4436432af5325685531491a3ef94a9cc8094e29e163651f26414e3f5f23e30be4fe8507f11139bf52a254489c4216421fe3e8cd7c90a468889e9cd4e995e921222388ff5f569e40ca3fbe50a0c2730ea7f5e84a9cc1fd1156a36c50859b87faeb567a0bd3f8d904d3faf4e75d1aa3e47c90f3756a160a3fc8dcf51111f1ab3153984a5911568918dc64488c53fc4a89549cf48dc44e60651a66abd1197f9f288b14d530cddfaa120a1012da94226772db553a42449a361fd8b0556842b1424c7f7cab43f84920224cc27f3786297c772da961af1)
(br 130
(k 8 5 13 0x2a28d1f2508b92990720e5338c8c9b95a17c9792f839c5731903cae6320f3191f248a364605ec9cf2711199383acd53191a34e66b091a347e97a3fd1f14cfe610714494a21af956a141e51a1ff1f3fbc4b73b08512a793183f52a50885286de63172710be17c8a28a246db23388f91faad9ba34e63c41352a6f11a15a415090d78cdcfe234789c523358509125d11ab923205f39a3572412962e4a62354b9ac1c4abc4b72b14a0de7f569071fca54684a9cc485fa792522632715737cace68d5c88d10a4a6a26f2ae236534b869272144a8a0bf5421c495469cc9388d428ad2547ea844acbe8d39cd42855a2563bc99fe6f0b)
(k 7 5 12 0x9109539c2439a6a51535898950e2530612da89d2cb66b8087c87c8e2359cd725b1f29a87ca546b39cae12d503fd2c9d1ccea4c4b9212a29732b17a0baad2d8ff4b868399adfb19059256127f88ca6b2b26b0b22298a544d66e2dbfdfa0b616e6b130b6fd6aa8442449398d60b6cd5f28d2267f2d856a141fcde15a6f10a232ad1d9c46b2da961af1))))
(br 84
(k 7 5 11 0xcf76849c25aa1d4489fb2522c839110fa34b644ce230d52a0e3204588b49d354b0d034d34715288929aa586891d24792928323e9111641b664aed78ae442896bb4294d327378cf24b07113789fad50de33e6f11508f11aa9d1aa1dced78a24496024b6264b477869110fad98ca9506c5)
(br 108
(br 98
(k 7 5 11 0x3fc39a444653a3e55af1102184de3e4fd428612155aa114a1cc96bc4de41456c1c4657a13188984f15697c56a951a294870732ecdc9a8733c5f2ad50a2c132733590a3d8f149c4ec8df21747f1192731b2ea2d4a83)
(k 8 5 14 0x528f67d41c1428b074446788b52852bfc6b46c52c2c33cea5754a38a2d0719071419495065608d0fa8f45a944992f45c1e32f176892b3dfa4ac3a9c452ce242d2b256a59c4e68d216216833e86142d4a20c41cde22506751da788ed24e3244449a460e8d38a2e0ab90e61cce20825b428fe47c91cac2da471b1da8f3d88ca4b4b0ba3091b4950a5b256123196791f24df3374587f1f22c9c46b24e3887fc050a3fcec919f246493be66f2b0fe48ce61cd1e7b1724788f7c88f83a2cde1c44251e8520f111057f97250c42c1442a0b2b39c8c1ccd6214a20e66b26a82cad9e28b0583c6438a0e3e50782a2d1abd))
(k 8 5 12 0x1132732549ae4123077c85c8e66b8088f0b65ccac47925289ae12bd10a29c858710f2850cf999cd1e935e9451c5073fca290738c7c123999cd1e0e2a50d725768839c445a961a33c92be5fa935c83d9f2c50be529fa3e45d19e61b290d85ae507191161ecfe16c0e240cecb61025b3dbe55a0aac3489c94e31f27616e9a505137681d4b6cf24af9133868ed49656a58c81ae972514b4ee4a5287ca9a45a96330d46a4d72f1))))
(br 83
(br 96
(br 65
(k 7 5 12 0x97a067ea7410b9ba1b0520640cf685c64de18cfec513a1f3199e8852443da328d8814a44293e166d08185d7c50922428633390b122464da433793b27cbc789fe0a129859f2911f26d090c2d0b2f10a7f23649951266f942824e174d81c648d8fe24e5ef186a9410d27a650a2166f4984f6031b44c937888dbf4919fb0544d42d5)
(k 8 5 13 0xdb03073afaf40fe857cb5484abe3f5aa890e6368730fe0e67f5e8db5310b4291f39cf6563646d81a644468a0e74544903051338fd1fcaa810d95e8ff4adfa734c9e41b60a4444de62957e93d0c29ec154a09539c841cd2a4ec244de22fd0c2222892129539c157a17a90c144d53130bf5aaa10da4d61a11f3f91f2872936c149ba061fc3fa64df0d5291f44c8fa742763e6d6abc44289e9b4f60da3dc2cce1fad50f97e9ec7e8633692b264ea18ebf0b39839a540fd959bce6bd3c8a53542a5aa3d9b4797886d1e2a52567fbf41ed0b829febd127399373d87b0f6fd1fa908909bce70585b554293))
(br 108
(k 8 5 13 0x24645a3482ac444c2363719056cbc9b95a8d11e838ca2dda2342a93b46a0c534438690698cdee9a8546a2e0aa52061027147e561faf911f4668a48c919ce427b42871212f91fa3e4fe7b0939ba2cf248c1bc3e68b234e91110b193f9ec7ca2d1abd1fe48c414ff3b7c839c8d053d88b232276123e5168d5e82f911409431920625719a5c148989aa348a4388d46e9af1067067929bde29d1fe35849636f10ff4d637194e852e4e3c6266b20640c637fc6cfe8320a2766a23681a8b4d0819ba371126af10f1a694f9b9113d8bb05469050ba8726a8286744df3375088f41a2d4ac5)
(br 84
(k 6 5 10 0x2c43c41a51f0d629514edaac903ac24478df0d6aa4c2e5aa3c481a622653b336282e4d690bb52612f84b545888c962c52e5da1ff13127096aa0cdb231e289)
(k 8 5 13 0x14d3da1703037be53209237c654a236a542e062146490a8745ae44c827a65f21197c8ed422349d83fccf192323fd928d8da9449cfe49452c66166f818850852866e874590d14a7f272c923264a7214b2b378ff36bc408d22e5ae18c9e2851091fe7cc64fe0ff3948cf925e8987f9a846cc65b093f5923e44ecf998bf5aaa10c9a28c9a68c94588b0e61f9192471f96b24da232ff0ca6488c8c978a05ff370a59294d8c84264a8ccddfe15478a562ea963e6f3fc0cf6c503fa94f9648810da388be6f0f2f92be0e66f7ca844d519a787ec665e23cae87f1f12b0ff031f847a2e5e339b8a50aa8491b8fcac2a91b032125292d15606671c21fa5fa69f27337b24285c21b51a314c939c8cf6bd))))
(k 8 5 14 0x135123192944688d42883bb48556ae4869f244c777e819df2147289f32512299a7335848a3c953524a3d9136aa44fea15e90d1e2f911910af964bf427eed3f49f90d81cec7686f0e275071528eaed2bb258ccacb6434f106f38c65168d5ca747e8712567b1378ca4e10ab995be41cc7e9d63205f359197e8fe207192dd2c5c9072f83acdd073fcae0a8d5683796c4cc6d46c649582dca66a26e378b9469519acae1af11e2464b90ffa8836c0e325b036c64bf2b46c154a4249d1f2d52323d82d9b449e4295232939e33795c1542c1099c264a14b13227257687ed34a6cac8b8c846a944585291aff8c84ae6f3386bb5e24ad6d424256a578c34fd60847a1a692526b22626b3786cad92a9))))))))
(br 99
(br 137
(br 69
(br 82
(br 120
(k 7 5 13 0xfe7fcec73b14486761fe1662d3443e8615b3b948739f485aca0c235d443ed15cead4a632e50c528e0ff4f9d8c52f8ee877c8931dc3fcec43b15aa24c5ba3244b9e9b252624c6ca53ca6c85319d80b7a68fcd3671fc9dc3ca688d95d3c3f862d147f5697c3fa167773c3429e696a88711962b9c324d94694d629bc6ccfc94929315aa314d99f9fc9898a212949ad429f568e70d2a69956f2d)
(k 8 5 13 0x2231914e143294842c8925084953cb6328509d888a3a7a4fe5a8789aa7b192ec2542c521225b095681fe72c53e542212ad648a127b011c24349241e42855ab5434869468ad5085f2349326aa13093511a694289927d379c89ccdcb519214f290ff3936a344fc2e1a2727f16a4b43497d429f16aff10a2d498b26961429f9ba9e2216a20ead46d3c5388d50c3c88972444b506b56a860e9f8cb9488898c641fe2307568690a706f8cdbd5a610a791be40db2d55ca7a7a4711629192b27cb143f8618cb9542d912da69019587cab4821b2ad628734e456a44b39f2315226f878ad0fc4eb153e3f8852b44eb14398613289d0ad7c98b0da58c59cc3c849f22b6a22c5c20da42ab63212da5ab58b4f2f8879b4469192f8872328d87ab4eee7))
(br 90
(k 8 5 11 0x404508b95390122323173259f9b4539622c4539a5d273a248089ab9492a6aa18c935494b988c1c4466a122a19291113ea141846c3c50c645c87f0d54ed15232524a27d453e97214d6ad15232935be44e848be4889f2e14f90d1c2fd5891944456be44f5c36921a73a451a5f0a11426b7c9011419abe4fa10d589534f9f43e632574952b58a142f935a1dd2484870875093d4f9f5aa4b5250a12f90f2225f53c8c13e7d9a92329f1992c1c27c53d366a1068d29e4a12c4fca7257ebe5c28521a1cf4d21c24d3ee594844c359214143c95f214934a9c21e4a90a849fc2daaf1)
(br 106
(k 8 5 11 0x91c24c278a3448df296a141f89d4093ea10c5a28c5868b0c8d317e8fd16150e46e19690d10d4cbfc6290da0cb4f2214a3c8c90cc50b21a4365ac57390b13ae910a216630d1fe43c813fe724e43990b314489f15742921ae89d9c97e46fd509294b50b2724dc3ea0e9e0a13ec8e1e4e521243237fbf592b12024365a394fa32484885c2662e709f23642a1074a851a91308425924b47cc3e1a7121e8d1d24365a42dcaa13987d07e0ee9137c1c53be4244ff4b4ee711424fdf20baf93e8f9439fc1232d14220e9196cde7f0b087929254c5ce1ce48d0291074cc4be8796b15e2ad)
(br 98
(k 8 5 12 0x4fc21442cb5c30f07c9c506990f11e28d3583edfc8941a7c184e90fa91b9c7493173a04404e6991224b5d3079a891a34234be878884681ca7de2103311d31935a1c6c9314d5ce7d7cab43f87e09ac1c7146a444193b13b3587b853ea7282538fd434386828509970872c8ecb2d2124b5c319418e514e384e52fa1429cda1cb111d270a14bf2d46887c8c1092ea364a96b8542224e51fc74925a78a7c45ca1cc40a14a9c3d4f9697dceb1)
(k 8 5 13 0xfe9908750ac43b94b7ca623c4f948b9c929ce3e49a8a5cd4b78788507fa8a4af17cb9d5b0d12a4942652ab17f9252741353ec8c4ecc676950874a9255c8951f498bfd6217c9f53a161e2e5921094a87726221e47393e50b25508ff15a26506b714e274954c429c7d4292b0f4192310627eff91d14399312fa551a1fe7d4643e442d050f2550ac5b2fd21e464693c5320d2ff21f3121f23648f124d3e4d5230a59353cd1473a2319468b91f49d0a1204fa0e2814e97e462051183a7c2851a4e93583a655a39c569ce435fe52c87384a393b4b4428da3a9e6b2fd87cc487c1c98a427488d4844a97b2b33b2b24b043b667298d5cee4c4a12fbf5fe09921542fd4fc8d62e5)))))
(br 73
(br 90
(k 8 5 14 0x27dc25b05c96d3e4b67f0b05096d3e4943ecb67f4b12319f5921ab3d3421d823559f5d19e81bd87f2ba50b847e87d0fa4fae88d78a04b611c1fc7eb3ef64b1823f85d70891bf44f8709647d27d74f14096e76182e90da60c343fdd2252c186d7433e6f4704f678e951cfe4b0e98c8f9708cf21cb90dae1ae83e942cf1c250a7d025ba586a93ec10fd285c2284de4ec8ca6aa893b42cdc1f44f4b4fbe636831195293e2949283f749824b7fa9c49496aa44b6228cd354a2e4fd5148c94a277c911283250a52e9256acd4928a0b84b642cee0e234348a542b867e244a59f48688111a412362e696919293b1ce6112239c8d3ed2e6af90637293548b044fc3e384e721af13a8d53ea953e3f431a7c4888952a341827d0fa8d9aa027e8a59f4a110ea9a094b14a8d3f450aa65ad5060a869659c72a12a546b9d9e6b)
(k 8 5 12 0x2a45c83bae59ee713a788548a9a3b3ceea516e4c47f58855dff311067d19e1f507194683fc2458a544aa1c4a9f542152ff2632509d3284d662a99b82dbfe46a10a99fb25c2fd13e1229f5384fc644d49f26a778ca3427e3227c3ba3652f111946895c64da4f850c6ceee752870a7c8390d9fb24528834fb9c64921037d36430b4654af15c83ba3452a4673a7c528e6739fd62e514a27c46a95ce1aca70ff0b7889ca473d0fef127685830c6d239abe49aa170d10e3fe46fd508fd39c7ebfc529ce7f58874bfcc926e609210da3fcfceef1037cfd4f10e494da60d2d061e2ff1e2a725cac4dc1d4a13b9be7f0b12d488892961a385fb1b13e2450d6799211a9f789ad52d5))
(br 81
(br 120
(k 7 5 10 0x25b3b21c8ca64c9106b702350e5b9d90d21a62cee6ea51921cb2d133259d8d91256ccec772766c8d5928d91cb3b948d516f0d11ac5969ad4a6f1aa3953d1cf0d233210a56ac968e0ee90a9494b94d50a535662c59dc3c2151a08d2158aad2d8d510d2b51a23443ab58a5b41840a9462842d4b3b729a44687d0f946a95679db9cd69f)
(br 115
(k 7 5 10 0x3a4e5434a79bc86982cf043a359e1828d26ee14f96c86889395c219cfa3e4de1d25b4fc6c30472b842e53227486a14a95894b1b879dc1f28d4884f89146ab61a0facf0de4fae4488734f89d93e7346b05ca2450b1022770946a16c16a93b28e0f9b6cc6770f11a42b3c2b43ed751a234919c891429042de8e2de76679b54a6b)
(br 135
(k 8 5 13 0xe5023662fd709ca850e10c19cb54729ab2111a6ac968e314235521fae15bd9682a118a6a8c516efd70cb41c2d59489a854d05fae107d67a62e5a4862ba452b847e9925ba622b47e9ad9e2454a85112748c53e8fd708e152aa65b1b11a1f254a161a3e429d3739cb425535508468fa954d662fd708b112946cd496b845898b0d2462c57798bf4294699a891262a7709293161a0b198a9dfa857289121a610a77c886a84a7a3672c112dadabaa093110eada44a59c89cb04857c8ad9cc9888329ce66984b140f227d072d58b846487d3250a21d4221cee21c3e90f87419823254efd13e3b88729c9615c9f11aa535aa5ab3b)
(k 8 5 14 0x4cb046f1ca41e5a306de9f1ca7c872b6656cf0be21c74a7c4dd9e3946ad5c6a96d96b02e95697cb60ada8ba41f5aa378692122c4d9162997e9f46a88592ba4bf3f1d2152d5849b20ad2f8fae91b29cc24b6cf9585ba0c52cac3e8889b3392154b1b0e1628ad0fb1b1ca3646ccad8a6b529bc4ae6e0e962ab4b64b4e146d061cca9444d69f2162b46974842d5b3511ba0bf5b2cf8ca345b8fd26a996083f56e830b70796830a1e6e0e135adc589215ba0c222c185cdc95c8e7e16e6b0853589bc2d5a1ad533f378629aa6126e18aad2da14314c2831d2729f2152e9272f96aa444b66a7293920d236a9f59ea11237e8858fd1fa8543b944dd0e85b5562216d5569451c2fd16e9b9cc8d8955bce4728a1225fa85a781de1a0d554cb4d6a52161c2b94e90d0ad429532d35cfcde4d48890e508fd41b959ec9))))
(br 79
(k 8 5 14 0x1f43ea14185620735bc34b7cd51a6917f628e6e7084b1512e10fa234e61cdce1f460bf542d50f93fc7090d5cc46ae26ab516a8d16226ab57cb866f1b1c221c83b851b8c8ad14e732a490a3654a824a696b51caf12822a4fd15ae51f31b8cc442dde225472ab4e654cb4d22a435552e10497086ac1cfa7f072c1cfa2b44455ae520e60b54e72121d42182c50e172ae43e4b98dab5ce6b096a158a21c84b14e16a862c3c87385ca33c50a1c4289d912d52466950b94e17e88d11ac513b67b547893b18a4edca7318af19ba1d5a234154923f425a6962d2ca63f4f11f33b182285ab4b9ba1c46853215f2e15a8ff16b1113a1adca2774386b9d725b)
(k 8 5 12 0x2c4d911943df23fc4ea84285221e2f934a35aa3e4ff649ac43e5a384ee1aaff64856877145fec94e84ebfc74c1c78a1ef91223fb05321c4b7ba4f918a6d0ff1710a3549d8d51b2fda5c8cdaff4692c7e98214b2fab5223c44c5b2fd25ac54c84b46974ad4849e29294f96b14fd4a8428e95a9fa3a55a951922269e21b4f3f885365fea921a649fe3659e08d7ea24c133e9ea1073968fd4b43f662857088d6c9ce4b95844b64468d22630f7e8e756a5470830a1e6a2361a21ee17e8fd3847e8fd70cec86232ff1fac905f3f51a7f3986288d3e5fa870fa64ba47c896cc49ebe58a4c4f97eb8696a135862be42261e5084c50a894a96a0f987ce487cb58ae107d2a43e87d4c915fa0f987a64a162b6636b7)))))
(br 83
(br 82
(br 69
(k 8 5 15 0x21e3960b29070a465b19072c44d92fa5e444d97f841ddad98786d0e120f3b2c972771ece448e123fd2642494a32e58884860f0f08cc44b30524646d234169a53c2ecee6ec56c98435494bb60e888e506b83b660a27c6b8792b27c87d3c90a221b5430db056cbfe328513b27cff49886be50b2221f24ecb235c951a0ba5911929f532c99c404b26b96b850ab512334a020e73b09196839cb4da7724e1a7086111a85a32772769372b244ee0a3fc8890ae521226a5d6cb151a384729114258b391aa385ca23c82a126ca7d8a73107728d5989c28596885b8485042e33097087c92b84cddb2c59e90b2149c96a4bd0b3b242ff08524298b241846d6492f9bce562e586a844f9fe1f28d4354253c7c9348c91934b141a58b0996882a3448d256293726e8d76856c961f31121534a6d0e3282bfdb2f1)
(br 73
(k 8 5 11 0x710d68d9f31921248494b96770b0857f8485ca7385ae48c9312e61646438cadfe27ccaf11c223e163690d25646cef19082c853127ce70b60a848686d216e558b241ac35a3c9bbe50985894a970b465ca2328507b40ceb3d07b0b26b42cb5c2b50d606d3d8d72f4790b4f86b0f61ec3d91e5e8fa792b2563f098a9f2b1ad0a8f2586d04d174f64bcd6b508543442a3c4791e5e4b9d894a4b051421ae2e3b63719091388b586a774316a1e21c4da7b9190d13b48e42464369769ab537cadfe8d)
(k 8 5 13 0x12b206414cb0435898a66168ca148c92b4cb944be324ae42d90e63b86911f0b089a59fc91bfe06264c56c8d90fe36a642661a81b041b51e1a52ac50ef0918a958c56cbfcdef107f964f13689d1ca6d21243d1972986222246d2740818ca758ae18188ba624b6366b102274be272ed87d6c8789d15aed7fd0c4449d9892313b0f9dc1c06d7fc658a4648289d1b632ffa5836bfe472b6c92d1b26112d2f9438786cd0dfe591f2185b2b142a3411a61848f11e26d9688591f0907f277071fe1fe774388b9562c91e208d9481ae535d11b0d7cced0a121a1a0f3b7288cc1c47c944e89d99c0c1f3254688123294a025996a15c2b5)))
(br 112
(br 90
(k 8 5 13 0x3fe56930be4445f42a2c2592b24a496233b468a105917d1a854590b2166f21248519728858968f92a352707037a369e26f2d247071aa84c96760a2a360f2527647c2d263f48cd349dc2d16f914f8b88cd35fe23c2ea4c9ba464652583a340c28d92a46a9888ff1020b34d266f93593b485aa8d0d62c9f2fd26e959372234da7cb50a09a2a64a8d04d46862d167654c8c4ae5b032a84693446cec484444a290c951a525fa44495c84444c540cde5a8512b48c5251ac996c0cbe1aa356473d22ea4bf44ed5222cfd42cb4d27b)
(br 98
(k 7 5 10 0xde91cb47c827481a3e9e2069d7f9ecf98ca0c4e89cc2c27d0a4ec444ec8e5aa121288a5a10a45c44f92764951707878ed42c87a2c379398585f45c1cf907f0fd3a0de9d3b8adce488d3d0a25a42d6c4469f3325b372f9ee3225a6f4ac10a4b53a5125a0c878be8b1114e8614bcff4287921296a229dd7c49612ff2f9ee468d)
(k 8 5 13 0x29ea326e22d128313e8b84ca8e16a1142950ff2f8a1282215027fcc61e2a454871969ec8b91a3488c042f9fe2aaff4b42a5fe83848891523aa4c9d6492310b429528950cac1ed0a132a92744f9628503da165a1113dc96461254fc460e798783dc9492a530710a274852f8912628583c649da5e0ba42a0dfe10aff20e3fd633b2582a9e4485fe3a4772fa14ae89dc45252aaa4f61d474a15172346881a7445e4643e0ea964bb44659249919429170853d87ebfe623b60f0f58b9410b3196885bf5423fc11e838492c478929dc84d25fe7b1fa469231121dcf6e996c3c7ea8552d5)))
(br 92
(k 8 5 11 0x1238cac4468830419b50a8d58bf41072b27649c1d1b050d64145061a4360a99085a2642c99d9071fa8310782ac50a4147ea0ab16c87e8859d61ac910b64bc44356a232854cb0482882c2c9da0e1b0749b947888f5883590d9d9dd036491b40c3f4e6690f134a06c90e636ac43049d6ca7d062747903aab4e7110399e55ab10753bb25162447fbc4246c141e0aa91826490522ef198c2d2609d288a29c4da4b1056ca06ff0a9288713682aa2448ce26d7fcec23cf20ba794490b0f248cee0e932567e8879d672119a1bfde21b2f11391b26d7f92b2f99e6217c19cbf3121f3b83a2d1aed)
(br 127
(br 52
(k 8 5 14 0x9f10a8d1523a5da4692c355922068d318c90c92ea34966d09db556a8929a4486ac34b560a8611b3b0894291afd10623a7a46bb40de485fac1829e248490bf438c2646d595a4ca688515a20d63197e84ac1442a0c95a658a2644c9e2c5748a910ad918b231067ec848ba42f112154912c9242e909ec0e562a4999d860a661e64c347893d429433154da4829a7a85152930da78a55b3197681bd532b3c41d65618b0545d21789934910d548854c8a9225933b6a888a7c3269a40eb70d10a2132b24286aa526d55a9ec465da143091b3197e8ed1216a9fc90bf6623548327674c8d6a8b)
(k 8 5 12 0x2c4d53261f315ac5e4c998884b564b3b2463044643b6332358a2c9888558872a64d578872c45927ba58c90e984c8e77430d63144ca7aed0ed4c9bc2c5fa3b55248cd5246394d52ec860a1aa81c85e2851e2095829053ca7e32d93dd6c9e83f6621fc86aa4bb0518a315aa81bc50a0c591cec82a641660ab16c87e87ec8e429f509191fa768a1bb4d5788fd50c8c12182dbdfa20ad5549bd272b0964346f428d5649122d516286ed21a7892b91b54869da5aa242d61a434e28cb052691))
(k 7 5 11 0x18b1104fc8d8a50ac42860a3e469568952858a07b929e47ea5562d908f648d6859f223d1610d4590f4ab26763b89f32453e566f49b5431516315b2648813c485aa4418c93981b5068d54cec378a7a35162361623446993399d9dc1cc9b8df4f9588904b54cdc175524f11a9f9d84c64b2f85a4daa91)))))
(br 131
(br 112
(k 8 5 12 0x212a1142b71421cd0f07b47a1f0954b544788d878a324c3eadd928885086b13e931423153f5da59f44f96549885a4d3ab98cb9445a5e2a5114bd1e0b12a51e850852a4555528d9dca4478e55b95549420e52296727b54c461e2dc26b3b87aa59208322caea4d729d07945883988988d74b5ba1427d0b49827d0649d2d6ee58cbb40c5a5a54be4d44ee6a853e93b27c2aa022025f4f857633255298446aa490c0d1e48c88b94889432524a49492cbe9628492d2d6f4f09f48e6a26aa9849ca214d5212a992ced060e58ca4aa114f9aa46534b992c444f8294d729405216a87b13e1ad4b4d13e8d92a151608347c8c4dc972111e58e424cd3542e32e5172418a535895984b9162a54789d82dd750b88a3c4b3693b55427d066b0d65069e0b6b99d8968f46c9526b5)
(br 92
(br 118
(k 8 5 12 0x78c94a924a2764ee735f98c2c4156e2a51f2b0cf4c8c117d3e11af116f3128698a4ad99584e858b646d2751a54a3c8284ac3c6cc165219e54bc64ab79da0c13d4f4188309e0f35147a3478a46275065b9d8e516e46a62730cfb88792dc4ea651f3b959252e28f1b227d3fc68c94ecc616931e2127334ac82895c146cbc4e2735b850db2444cf3b9cc4464a21af1a897d1a13a4ad6ecf27278a3c6ca160cf464cf390ad6cbc51a5f137468255234d8c88d959050d98cbc616739884cb3c468d92365286c3ca58b7728b7252479cdb30524628c9386893126b792bc6768b)
(k 7 5 11 0x4445bbc446622465623c4a998a0c4ec832164acdea547858a2d0b2a44ac85a4cdea53e89329e9da0c1c51613e71419f495a9e4467616e7353d3b41a3d1b05276909258580eb05256b1989230ea17d62839da14484909f60ad912182890c14fa4cc47cad3b86a4d6e27cc91929d09f91852d465e9342c13e7d13e6113ed9828b516b5752a2e32e5))
(br 132
(k 8 5 12 0x1268d5a849ad481ab4a69ce1ab11519ba3212d27d5a11934cb5115ba358a2473b0faa95acd4889192450646448add421f2a115d52cb58ad9046b3d5a1fc1ce76b10d6a934854bc49ba4291c0ca18a987943a68a915a739acb49aa072b0545530f1f8a93c59f3b3d82051a734f85283ca34e624652cb4244f61eca6a454b3b789dc3cac4b5458f10614793b3fac478835a941132552bc51ab5081c8e562c4b1a461228d246c93b9067b12d679066b9daa526d5)
(br 157
(br 146
(k 6 5 9 0x2a4948a99ca342256e4a552f12527c94207f499035c51af95a8204f6c511a94ad43b86b1dd312ab2949aa5e2d512d4f87b4a552146b70f60caa335aa5e220b0b24d42d9)
(br 150
(k 8 5 12 0x365f276c3c369163dc3476c443261a3b6223b1e2444a79ee6e42c8d6a9c4769056c923789232530510fa1a16ed11a415b31139a5443491bc51628dca272ed1465086d11a8ba59119cb95621bca320a4451a13f78a1a936a9ed527709d3783796ae54f8952b48911246ac488962ed11a2567218a4ac8de2d9519351456c88d589cc286162c51a8521af1088b658a3c4fe365395896b6d1b236485a8562954597c37854a445493e2a5467b8786f1470f2e655d3f11ed586851b261e22443d4f46b66225f1929c89f24daa71b685b4144c60b0f1b21da8d54c452a6b)
(k 7 5 11 0x8288d24c9cd9d734fc4bc97a8cdf5b789452af519bcac57c2f85f46a7e6a2dc24d1a7721eed888309ecf91b29f11651c3c7c88b879dc8f82c8c2c51a43cfa9b8c10dea94a84594f4790f35db43b85d5a9f4a1a1f4515a3051a27c8b5aa6ef90a922e1e2a4508915ad466f0d6a8254f6a91532f05bd561ef116e2b41dadce22dca94a87b50c54854b552643d17519ba35db29)))
(k 8 5 12 0x4953725a12af16c9ac5ba461cb2125b234acac46425f6378c94d648c4b958399bc478d53648eb120ac185a4c8886b1e2c59686127e4aa4af16c86b27e5f0bf2b518e51b210b2d40bc53e2729d12f9cb943b52ad90436968d72b256249423d9229f2d78b55527b25a15b197283e64a7324a2149633ce67713f9c9ca44488bb5b2035965cb193e45343dc45ca48ddad95697d1a4ac4b4d992ab5420d7250b6134be3e4d662cb4ac84ac65da534c592b644a8f96cadde28b)))))
(br 149
(br 65
(br 112
(k 7 5 12 0x96ad4ed14f3fd5229e53e9296bf56b1b1da206ff5ac64132fd5b9017385b8b78dbf462c25420a32dd931ba6a24274a3ac65a80858d75450fd549a45889d2c51b2d152a18485aa7ad53b5618182850347a1e5e394b11aaa9152498a924ecf3b1096a96f031fa2a51a72a85ff2316e908c58c8b71512de42ed819fb31)
(br 92
(k 8 5 12 0x2dcf10c9789524ec226429ca34266831914746aa53b0d1623fc7f85ba3d4f98c65fad916e162c9193191921b5ceb7868b11193fd3b42842a2526c97eb94498a8c0c729392451a3956f0d3f59211a5488d2a6070d788ff09d7fb3c53e622743689d67a55fed98cbb424dfa2533b54893728ed2345193e7d6c8ff23c235b2b70b14650a1464f9f5b2fd1324f8912151a2347fc0c9086772a156e162857ecc4be046bb5529308d2631973895235b29f132364a7b9cde11a814fadd821222b582e71da4688d58b646cadd9f05)
(br 132
(k 8 5 13 0xcf568569235b9a58a2a56a8d2322855a4b58a047cb607475a8b54349f99f2d4c6cab1048d8273246b70ff91bf51a948494eafd5889f246488819237ea841fd4206e1ddbd3e48b051ab70464fb5d1cdfa16e499f428aff91bf51ab182b647896a3156218a4e5fab139839bf43c4be07d2f8e6fd58a8c15d91b151e39ab41b47b47aa46781cd52b1478b145cb4d21526f4bc414b162b3c6783eb3c91939609bd8a29e6f54a8e0627cfd04c4da9c92c9186d82985fab111a26f0d13740cf68d4881b60a6143aa526d5)
(br 84
(k 7 5 9 0x914698b2507da094158a330d13916e25563197eb6412a69499922241b69a9378846a440d948a4e336791bb42254246ca0c3526d504991cc210d1a2143eb64768d58690da38ed26b0d48a4cf61650d24498a1c0fb4d6cadcdb05)
(k 8 5 11 0x4848520b0d06cd9cf60d97691b19098c65b2fd2fa7c1cafd2362e0e550c359209dc8c4ee467d9094b10b2198bf60a21a9d18a2353149bb4a8aaa5453955662514339db31262857e94533e0ad98cac40b1b3c8d0d9d87ea840d367869ed3e069679fc3d8cf488d28d11934912fd49ad433d261230322ea0a328564846c847e94548a14499b421642cf828ad232ed18a4359228436c0e329113b40cda44ad5d2067a659211aad2660a850439b5629305b7ea360594933139b261a2934b46d21122850c986a42299213f9ce0aa1728e50faadbf433d5a175fa2346d62c645891a3f42aa344698a7d288a1368464faa167c15b2b7)))))
(br 132
(k 8 5 11 0x15a5a8d2508b549a348684ec354240c93123819267d5aac42461065a8d49923123369ee061cc4ed527b4bc5ad2414325549b5fa4b4b512d2dce6a162b842de6a2627307f464c212faccdd8aa55086d172cf27a628daa582b641e5391927358862985050dac918a64ac46486b4a830c8cf6a901ccf6c9589172d349474bc62a1691843d4491cb552f1097a1d4f67c1442d6a13a6d24af15299e096aa4c5a3cee467b818919cccf1921be0a6d15146bc443ccc4dd3364ac43c470937549b54a19ea9438cf11af13ead526d5)
(br 112
(k 7 5 10 0x14a932d42554ae73b45a8b93166239c990e75cce44e8a3315632d52c641cd4a3da2e6a92312f2a5ce7b25ab4a4648e921cea52328736a4d6b0129a918a92326d3d85096e1ee9f196283d87b5ac85aa264a976c0c4c9522748ba424ea1449adc48e6a1b50aa96482a527495a8368732dc8c4c96a24a8954c2c98c6d42fd)
(k 8 5 12 0x40c3fb9c73b64919b2b106f8ca46a328e4b4d9a590d20a51de27b73878c8c8688582a2d9e16f0d25b059fdb4969da1e2ed81896a448cb94f112da68f6a982a5424ab515996871a6aa5e23552910e22ee6ed8589c95b10a54dce5a4866ed524219f259c939262629214e5532f3db9c3a9393091a56e5e32444ad5162a5daf186846cb4485532f18a484f14ca5242c90d4c216528d54bb44fe5209b9cf6d1caa4b790b660b3b1623c6763b4a50ed4f882c2d4af16c8d9246b11b26f1da276712166c9bd4af10fd9db25462342a43a9329d6788523443cc413d3a9952c3439cf1528e7a796ee51318c889275920a586ceca921a2966221aa59da35e2ed0b77289da3448e52ed262e70e743846b646c93354b9e9f1927e98c2d4a2a452437b644ce32e754d3d9f05276325323249944bf526b9))))
(br 71
(br 161
(br 82
(br 61
(k 8 5 13 0x4bc96a22ed39439eb60595493a36a340b2c9548a50f0d1e23c5da72a544365a76821e22d97386c9846ca546caa5e325093445527390b4456a0d6b512d5ac46020b649925091d764b1130a06b58cb8421ea996a066c90f42dce10b43b9c818b24b4e786aa473926075b7a1c3a87543d6e06b5368b148d8a2075b20701216e778c245482b4b6c584885c25ce4b4a793db78596a92954c25115a8265aa1cf6da6dbc0c29326f03b783aab5cf097886491b3743ced152909090c2b592b9c90846dbcad8aedbdf32f928a976bc61b3b)
(k 7 5 10 0x1178c9114044b5f31936ad4789ca3944965ef186ae43864a0e192ad6222d4658c878ae61a6b0ed355e22d6222d43585b97bc6124dced3c61b3b0e539919425ce4343961ab97890d21ab9036c25aa70c956a39c70ad439cf15c8ed24296cbe770db68e725446436c956a5b32c2c2032d7892525f01a58c91420e12ecb4d9488fce644448c24b50eef126e494b976c36768b))
(br 92
(k 7 5 11 0xf9070a1d3a6d12a274da445f227464be61b3b08cbb5b233e0611776b65033988c911649415bcc44ebe4cfa5867c0c4893a33ddb0d9d9ac7e8fd888fd0e598c35123f443ad5f2384e50f93262efd1527cc34d63c4b509978c36762d43b6630d1255abe616930f16c88510b191db1121e78b64e63c43c4914cc36768b)
(br 112
(k 8 5 12 0x1091b44fa2c36b949fbb43f62e43d091faf9418ed3e6160989ce1f4145849c242365b0f3dac4458da1268d12635a16617c89f0e7446ba8713e613dad48ba1e4487ecc6161fb09444919da88c3c21e22b53daa42c58a1ed9244488aa40f725549b44ebe4589060c25b09588d2cf7235ac043954227a6d14236916c5a583da352d12d25a9d3dbb56225a458819ac968da3592585a4d0ef925e4b69e13b114388727c933092d819ed6b19)
(k 7 5 11 0x4688d3da1c0f13da1e4ab506d568b5192245f2ad3588710e78ad4185924d454b250ead3dc34469421193da0d6244427e6e21dcef926a11158c961e739ed5ad90874060621c3ba2c9d8399dd166d22e91881a5b5b21e235073b8683bbc5031e281a1c819ce4a7b5688b0b549a241e65a21d2d5a93b4b5927b5888707ba6c0c788b543a4c499124d443c0c44b9c4869a26a64cc61f3b3dc3552d5))))
(br 112
(k 8 5 12 0x2a4c515288c942c50a12d522c5ca10b2d3958b1b1ca43d6f92850a82b111a449b496b144b58b19adc2c1b436c44508f95ac0e762850115264bb440d2552829476a3d3df2b58d854a8408db8d74439b5f2b50da62d7f968a576c6616931195c843ad458c3df21454d61288c8c96be47ca1227d6a5b0aec8e13259d8768fd9287397d6254cc45898a3f45093e8508d4e963035abe63683125969192329d418749063bbb45261281c8c3c9492172d76c651a24d110fe49a0456d3b859ce42d275d1498da1642dce24b3b24a46e9a4954b4b8898410723485aa23246df29d2965b035a87f2c44ee4612b3b90b5487bb48d91146dfb011120dab549852c7e6d276ed88c95527b)
(br 92
(k 7 5 11 0xa533c235da7ecc54f0f220aa5738e53f592a31fa2751a3e69e8314a768ed7e852aa4528f1a8bb61b3b2127682d5069386824e5f2513e2d5262d44fa7c6c76cedfa2953124c5292641d3c6c84eb3d274b8c96c8894d4c5b216252b669e26252b6696076c6505418e6d97ea2c6c9ca43d6f92882a131914a36c96b64583c61b733e45a89d2996d270b)
(br 132
(k 8 5 10 0x29a34ac454a66d5125468875a8aca1d4f6ac0c4e85a90d46a1d522d4a9294fee702ea856a2c43552222323748ed8a8b0916a841b549a9ed8a7e852d442b4a934894d460618b031513daa522d58688694d91b5419e8311a9ee26225750f48daac508d5a8c51aaa956cd5d33b12610e7b5a87b24416f1da94f7035689d4cc39858a8546ad6c9030c5b79033b1ce2d4c59da944b58a5bc1854a62d6cf65bd26876a8872ba24d1a234a48f6a8d35521528756c1433d1a14b3556b66330b)
(k 8 5 11 0x184d924636c64c518a465e2495b30b08ca16f106c9846cb14de911da2c2c8c93488ca34c210ee70f162cb6b67b08b868a6c6d1a09db3e2e160613dbb43dd6e321170d1ca8d1463e55d4350f0b139215da6cc648262ac449905364e6436362430523653c9fadc340d273d6e1ad53daa47898a2d4789b2c504f975462436d76aa60a0a946bb62236511040969309b56a2d2a16cbe4ed8583fc2c9492996929a8ad4355263541fdab5b3daa4488738fe7b54a644c93a39d52c51f29090b242a976bc61b3b)))))
(br 112
(k 7 5 8 0x9697c879faa9147878c52243963331a7c6c5498a18a6f92cec3f6765a8fd2e492ad428552142f95ad3e363f47ea32b113b10a50c6d6af93fa4c87a2243e7610a88ad4549da16b11a5a1c3561f3b3d8b50f95a8ac4b5f292cee369f)
(k 8 5 12 0x3c487aa4a7c0c21d9ee71ce4d4568d554b9d0e9f1ce354f62a4e61fccf25240d8ad52d43faa52250ca926a489353e4cf94ab4609031464f9ee5240c2a61e4fade7b438a30f6a948b561a2d4ad2465a95267c4440d255a827d0f258695d10388cb58ab124227e461fd0f5892540d6a27d0f0f69154b55d33b19e263114f8a919e9315249c344f8ed46876c15fa1ce9f162fd1da8d8696e762232519f19222445057e9110cf5893ed98ccc4588cf6cd3c46876c15fa4c433d1aed86ced16234a3c3c7ca1a1f51a365fa1dad921b1198a7c2c4c9429b2214d95183653a6f49d3c7ca622343e60a6faf93e2c4c90c176a344f9daa986cee36b9)))))))
(br 103
(br 77
(br 92
(br 134
(br 84
(k 7 5 11 0x1113ac149712524a77789b44bd4b0f0439c44cd1e695284849f39a952617450e5ea542b7490898937909bd26090a526f2e90a2366f39a4c484e24cc23c84d224c90a52771ccba1a4439213991d0a25cdb3b6eb5413f133a8506272114a36a3c3ca14d214a8f8c89788795a952ee7)
(k 8 5 12 0x8d2360c28595a94546562348f3bbb40873884d12d0a4069b2b52b9c4692b2dc48496611ac1854a7742af4a088d3ba2211a770770db2b9dbc54a3c48d9cc1266952c460a236730be908ff4c6ae856ab04309fe52894cbd412f61e505250e22668b3aaf43b9330ea92cc51a93788fd28a7ed6439857156b28f053468f93a93110bac97c9587327d0d4a2861d6b2a5aba14378e626f214cd1e0b6a50412f89e8d0c2f942a4dba175192b45689085ea965e5578d945283bcdc47cae3646529569841749bc6cc60a2c96274f12549cdc43e8e51446d0cab673ba7e73121a28259de1e17a850bda19de261f3452423e6335914d23e8b4395a5dce9d))
(br 130
(br 84
(k 7 5 11 0x47acf191113792f25252998a54b8753543aa2269232d921516ff1ce1cf216ecc448895355fa39d5a49c15afd3c9491b2a547c65da10a8b1168f10a489cf270e790cc5bb3711b08ea56e9413c91b59c175cf3f3788510b52b75174f0175ab37364de10add458ad3652f2b)
(br 108
(k 8 5 12 0x5ea02590ed3a880925267193ba952e1cc8c9ba75119374c2a545a3c59ce64fc93847ccce767488107259988fa4937ae9cc92bc5174f11a0b746a9f192cf273992512339c9d2210ea50c2751da4a9e4830278d71938a3490a4af14584490247af42c4e7408dd17b21304d2a5060c860248cff49e328d4bd0c4682dc41c669a8d08d3896c4989ea191ef1488769d437a949511a50ce24f17a468bd47bc5160d6892049510625ec125e8f40a9439e86306028d4bcac15cee4a6164a493c851e46c8da3d2648490d7448c9e86085cceceaed3c9f8dd39ecea7a4cae93f93d0e4a48c909ce484bda6f274baf48d8c0bfd271174390a36021cea5025a02692f8ff2b84092747d65ce16493a86919a42d9226b4baf41025b738b396d2615ce753e86dd0453591e16f1b2788f80873d9c53cae8b2424fa1a365685)
(k 5 5 8 0x2f4928a5030d650abd46e56e72420f32705b2fa16561cc2364f95a16ae48ddac1)))
(br 110
(k 8 5 12 0x14b19085ac8f9232bda1c3c2784f8c8a51ccf97390f494fd3e50a0ea9314a7e87524df2859884c5f2fd26673c6425290d64ee73c2d1e9d0ee4cd262574d49421f333890f92bb49287373c654a44c90a62fd6aaa40a5aacae169282356e44d5aa50752dc54545359c6ce87c95da13a8dc95fa4a44e6460da8195848a04388b7278914f9cca7a2e86133b3c2d1f251312868b7f859ce74f28713929d410669a1839d0c50cd68b5b93348449cd2ff47a9632d9)
(k 8 5 13 0x510da1dc53c518c9b4e68f8485543ba3cb70956a7480a2248909958a54461e214912022875d4fe22977389120cb388f58818513a19dd2b52a5e3242458c4484c3c4bd1e93a263494121252a3d0319122a78512ce49d3713f3b39a3e12e75eb644bd7a4956217b134689517b258784ec444e8915ec9443e2260a5632fd09d282a49ce2644495852ca4a091b25b392b98c4d2e788a9164889b2458a9a4d0c12ad9b38549474bd9e4b13878a6af45e88d1fb1198856c944baf51147a7448893254f2227114baa411a914188d1d4f22a52e1164ac8b46a944ac95cc516755b88d12e22cea6b3883aa2c7ea3422d2b4454a9747b6632ed16d848959ae0207735c050a2120ae919dc4ce64041dc919d97a2f657094b9ced5))))
(br 94
(br 75
(br 137
(k 7 5 11 0x13728a90881769447492186d6c5150291dec4250210b2d8690d24af96ecfc9a921748ed1d285425020f96ea161b2b2429a89aa8422490ba68a5266b4176b041666a082e9a28630692355b453b92d4644d5d23a64b630d2b394a58cdd0248c242ad9aa34dd28a90943bd8546caed11b3595c65fed908d4664a968e93d8869dd4a0ed43cf72510973cd5429d)
(k 8 5 13 0x1112730d0e790a4a28b2509596ba62249422d1e0d988c94dd5eecf45242f18cc9c91a3244492a4f19a690d07787c944aa4b194ebfc868856e92f6c88b2aafd24a8d91222df2287216cc141f32d405b31118230476d351b3191719938d922c80a4a40642868a12b63269039c65b28d00ea8b47c65b2b115aa491286b55fe464b383aa5e298c88b10a8d80a3c809f428d273e88b13b6792a1ad584cdc28c6ea5a85788dd9c9470d992c647ca8e364c18c96128f0110a405616cbc442b56430593890bc41ab592d8789b33f9181827f50d64891625bb66430526e4ec344893a0915b8ed56b64d220a9ab646cab51a23c82b6563197f846cd41d66b191590927d26c1452cb42889d9192748e5ae924a0a28d5942751b25b6835a8e6a123357887d49492c9e0a24f2596b56132b))
(br 120
(k 8 5 12 0x2572126f0f404458693a6564dc5c68a9b8df2b608811026f4ec34023d3e736ccb66e4847c83fa95b226ab5b65472d9588b25a9f25b4f18b2b28653e5f198092109f3889142a9e48686d92422b2a37c959093aa93752a144f9fc235739b85fa7a8db32b82c9c6aa7a10a8d4d4356472b8284ecae422449e9379aa840de3fd354a691ba3169a43ca126e28d966a8d8cbfc9a885306920a3b1cd6022b22765b5f0a397b9e3205b1bd16a502ba2e028514d9aa1a9d045a8e6a93b566e28d2314749037cb460cd435869a288d2f85b17cb39bc8f2351b565709)
(br 78
(k 8 5 14 0x4951b1b244dd21b48f0816a9be132326a2132574c64a29458ca5a10f4b6132574ac40f64a14b2593a1e167ac93924f4540941247451fe32102a53791b2524a1fe561bd472d898514b3a8e4b137c85f05f316732d0e690a7228e2ace437c851a3a45666e3a4ef1b0a33a4c28196c4e1a07b251471923251428d028d1be4a28a3551b2527690cb626e923249c5195c42ce66d9288b07b670ba939272b8468de919ccdb199ba3c92830a2e6e1034528f2110a9d842cd5032d89c3612e724a6a8174f6c589892b9e12494d51463a4a3204ab1303ad964a26f254d5cf091583aba41f2913da8c2732574bfc0f63d1d64a0ae85c94156b33573c24c2464769cf2b1f2848c58ccdc3e4de6a881518d53fc4c3a921464288b26d20490906b20c31b11b8cbb52213f519614dd16e784c964ea1)
(br 108
(br 110
(k 7 5 12 0x404a09553e63685899a7f371023ecac3e81c4fb37af8da7f28a4789fa3d4691091946913e66e5452b8da160b27276465021dc81bc857e8b192769fcb4fa27e7f23273a1c4c2366a2ab3d8d8468a2a350ab74d60a24e536566907128ac41a4e691071a188d0da289c4e6234b19ca2e32ff)
(k 8 5 12 0x1373fc409ff5d27e27ea39b87f12240a8e572707fc0425477398dafd8987fcd43ed161223696943245099ac4e1e26741073459d4519169508b4acb43fe723a452491adbfc408eb0939cd63210b2b093428c18ccdc1c4958c92b8d88f2c49f86f3e656a39bc9ca18712868b8c842c8c8b95962ff82a3492a0250492c2c3f8a3cac9f244e227f375187d4854515995c6d0b059394508510a5192839c64fa29452c944fc9c13e5f28a028547cde12294a1cd47491914a9dc96cf450a3529439a838c9442935aec268a8112bac87728e5a51c5710b2b10a779ac6e26e7))
(k 8 5 12 0x4350121b2110d4cb7482a024063239c8289980b750a4648d7e86e9194b60b739587ca330507d8cc04506028284ae0a918cb74555ba7e8fd859211faa28a1acbe60ad59bc9c134de284fe3a545202d5469797e87cb9c4a8f98d9670e67da2b744acc5808c52864e3f4e71457cb74e6d5489233542730d40502e721a43486cad3215186ce5f2dd42c4c868552151a2441f4d32b24e037b164e6d928634ac958c65f13940873349be468d6a92510b2f042cdb256ac9c0c24b50b3549c1ce8a1cdaa6f31c4c3d8a1368495426d27e2b9396712580cfce61f43ea04496730d3082908b21a2c95e6a44c8f46c050b3773c24449276a9134247fc648cc34849095192b20a13c899ccd69f91b551a2473526a414ff93bb451cff8690593b5542c1)))))
(br 96
(br 130
(k 8 5 11 0x24c0e68d52b65291b301135223278085364ea58cbfc444f141895515218ccc47f888c9e022822528d4994327028a34eed98cd3c081569e53e5082853e4bcda3fca146a95b20ff52b66024652914a1bdaaa92322bb574654a55ca096db2c844bb9498b5552ff86cdc354b68487896cb7424548a91526f16e8d7f85b952ff769ab6549850642ff24eabbc454923788f19384bc84a927ea0dcdfee50f12a446c9d46d55086d0a54a8a39b86b4f41b4d68d84a04368919b4509225b0d6974680ac6b368a12d92e8d52bfdb32b)
(br 106
(k 7 5 10 0x42c9e854a9321769357cc4c1dc97948949fca30a3a0a433b8993304ca149752c85fe0774ca14948d2970853faa43e834aa4ba46cdea398c345764e26b4d28c2166a519354bcae12129b69dca327a1472176a86272309a8a35ce6329858a31522a50b358494d28c52c6e02f1)
(br 118
(k 8 5 12 0x26a3664e888912749dcd4e529643132524a6ba113294292908994a144855195862d049f89aa4fe0f7134c4a54bc34888a918aa127c529494ee8a5249da95fe3653a4c4a29473b7e89dd746d24ee51b2a4947352a29dd16528d89c8c13a772762a2852954216e42ff8694915ad91419dc3420c9d1fca21e48d27c4ea96de2743bced494b93554c846c9512b4318a5b39450a4ec1de76854186cd9c295b263102774b93b274a387b3e93f35295432989c3c2732b09f9b8a1142972af6d95cc61af1)
(k 8 5 13 0x425192368c8f142cd4419298784091a78a153a20c4ba84546770f25628a9acae76f152c349aa362543fc5bd066a8d8981fe8d56cd61e2544dece5ba3632d92268888d14a226422caa929663118682626ccd46c945a4ca42b66afd46c4d1191846d1a2eb3b94c3427c44a345b51ad91526cbf66a21a9726a86a3653138780e67956a0ca50b60f60f4a54fa0c3ea5e22811b212f2b5ba6a94a344f462a3424c39ab51ad99a81ed431b13f45888731d21ccfb5d25c4991b514184bea8d75b28d94c4c234aeb6652234d97e8991034115a50a7e23278c90b50c576172b11a85c644e6562a434cad4198c35e2e5))))
(br 88
(br 108
(br 130
(k 7 5 10 0x47cdd250fa4965b2b0519f66e081a2a527d95a342796190a8207327a53432cf378c84a89fa8d4b3746e4a4b5451420fe573ec6c4dca19c51a3ea3e572724624f432ce888479dc5b2d6a19522aa2ce3378c8dd15d3ed8428697468a1a34469f6ba1f4a28fb196e9c656ff)
(br 110
(k 7 5 9 0x49c98c3c3d83ac953a94c4c5b84fa57259387b8794328f3107fa3893d66562864b286813dc9626f911b9694146e4a2bb252dc919fe3fe6f0f1527cc6e624eca1a762dca2bfc8f310fe4a9411f2b3ce68a7d89bf41534d52a1e2bb457e8954dc13e9a48e83679383fdec1d4b72b93923cc43c8ee0b6571dece2cb39959f6261f445d9c9512b45838a2e460e647ce68220c7194d15ff19)
(k 8 5 12 0x4f3991c388fe9593f4ae4ee725228c529fe4ea10ae3d8a123c84db4879ee7e4442965b090e7133b847a530995a5c8d898c3d3a43c49e172b0a32651a92894a5e5b13908ff15a4ecc4790e650c9d9383fd0e26e70aac9c1dd5b459192796896c9e4a2753b49e6e48c91d142b68a989e42564a9dcb6269788b944ea1213b4108f4ec252e39412aff3fa0c3d9468d1ca92840cb43b9ce864ec3aa768398a5e261474188f4b8771434ddfe8b469d44581cd4da19a5314b88b46a5489943939414245368727222a0c4e8a12e952629d12713a4bd14ea2b6974ac4493a26819b80e28b9193122e828d116837fd9e32fd)))
(br 78
(br 115
(k 7 5 11 0x3a46e82fa56619c9d30d1d239623270871467d0a36e87586d0492a8a285aae9318a2c6c434e7250e9929ab2d11a3961a43682494d5749b4515f2a0894c34a2c9486cb5d33b0e52c9255087186818d2e71b686ea1a71a0c84ee2348315a8724e868613e95c749458692d5155a9724e28454c366e7f95c4c508a549445cdc96a4a2852d74c4e1a09dcb5d3130972b814a7f2d74c95ab09)
(k 8 5 13 0x23425254cde1a4c44ba3626e509891b137288d74c8c16e36928f921f219b87d898f90a5ac8f7130ea2a54b2f86b7443df24348f928949251952925748398db090f2dd6a90d0790f27d1eca3ab41ee1b4f9890d89b748488f6eb54ef2d21a25b0d4b9250f3130e920c79a1c3dcb1112e2cb198492d21f09929391d4226612064af96e9134b5aa227252268690d88ce48993946e1a4ae4248c89a1ee992d6493a1a21e9749e2243486d1c86a87111fedd223239ccc5caa1))
(br 84
(br 110
(k 8 5 14 0x46c52c2c6a8d552c3452c9451e6f0f08b8093f7ec9c52a1e4364b1309fc944791b2ec8446cff4a8ff48c5d6acc5fa11ca5808e508e21cdad509723ce6a586cec1f60a1e65a1ab057f81f48d9164b8e69598bf50114a354f297c36763fc9d8a598944435fe0ba174fe4b988ff3ccdc4c65a4b63247a789892f0d1e44a82a9ed2f3b899dc8092b909011aa4791b52c164e1fc8c8d4878a3809f41fc3bd1c3f975aa4854b0d89839a364852b191aa174535ca6952c343e88f52c1662e7)
(k 7 5 12 0x12d98c35050eed50879d434a220ee7b3abf43d94b2d728fd1318286d4ae122533709aa586cb44b61a2126d06d96c366e776aa5c808a51f43e9cd2911995c6e0a4b50572822e4f0512d89c25aa4c44ac95cdd1b25c1de2747368486129892b94d1c95957849e4bad502ecacfe51c44e1e7998b14388da3b8519b49c8bb13242713f81c4db3744ce6405134ba961ae7))
(br 81
(k 8 5 13 0x27ec525c52c349f821c3fba48da272136a961a49c94c24938a590856a332727e7384cde0ae7093c145085661b25899b64224b417eb748292d1cf13869010690d32d86c4cf20e61ec368f73f12593cad2f2d044ce7312e95a414fa20c7d11329e7396ce4414fa74c9c9736886d5cf2e78488989734cb5fad52564ac9f9cc1a656978684fe5b3723611b3ca530d9bd743da7e0f2a3c36569712b11aa139e1a1172d88ce66218c3fcfc435ba59dce444d513f96a420da81868f5433912b86a4a3a6524a53f125435432bac9294fc919032b96a5e26e5)
(k 8 5 12 0x12b444738949a5ba1ba469766f0d24a39c90a8450b552d8592b828a13a6232726e0a594c35ba1299bc3c34a52dd24a235d3493b9291fb0f8882b94cdd137206730d50bfc29ea0c3676436561d5ba0ba3f6bb0f25a74c4418452ca6ba376730d41895a9486b554210d4a4a65921ee9469051ce47c347391add3ccc41fc7f9b43687191ba62224331056c464aff878909d30f86896d6496c3c3686d2b6b294c444b6363fc711fe7b87b74948528f2ad1aa14a4dacc6e622b53908b509ab21287297fc366e24273890b9daa48d2196c14388909a5aa4a450474d45393f93790a85fe39c39ece831ce9cb76630d958e7242a10772563b9b4f603d9b4aea10e67956d644a4e7319230f68115a733bd0cb792b1cd5a1032b0c2773dcb62697)))))
(br 91
(br 108
(k 8 5 13 0x9abfc1fe46a149f0f21ee508522e1eed2363e895c6c1e30b3acc51624b0b21eff12995873202ff46c879db2927c4c46df246c43c2d1643c2b85f8d8e71323678c2c9f3142b742571b0852429782bfdca1f2246ff82cac95a0a46e26a30f987a26976e88984b91b42c4e826311b8984860a8516f23e82977fcaddaa10717f9da3e413d1b230e576c664e44d193987ea3446e562471327b7489c3d0a227673fc4962289cfc8c8dd232ed7f8dd1cb1994cad2ead081080a3e56ad8c83990325405139691343c124a3959171941820657192531304f7691b0e72180a1490a2dba46543788e50e639646394ed8c880a3e5a970972ce73899674ac98a2e32dd20287bc6ca46c46d171912742827bc61e22e334321240436916ff8c91914336a160b2b28a25e321cddb134692b13144c9e95a146e9318ca2e16a5)
(k 8 5 12 0x8c90a10f9d9a54a4950d50b74418529a5e23c5118688d850d064e632522332186cac4a63208550d04a7cae5b137687d2944c6823c61622c85a961a2528125a21e1a998992925af910b35a64989318d9452961a4921a42df28195a1485a5610b0d4a41e61aed988495db211f28d921948ed0f931c6c41acb0da0a1626a16ea8c3761a0ae630f1a0c6e6224b0b0c7194884cd044961a4d6328d2361be1a42caca4b0d78846c6ca0a670d969a47e8fd42e4a1f498cb61a852162560b1145887a0b3f10b416ce4f0f25290b0f30d12986a172d2324c8953cc44d243c43d1b2510687c350a8b0a1888811d286a868222d1a0ffa0c3c5061f0d1fe49e4249c45a1b3b36c44d297a1894c2c09e690d27fa65ba2142832d42cc5461a49d9daa0a842b54b2d4bc343c926464a329256a5d4242c127217fd24a4a632942c1656e5))
(k 8 5 12 0x3f493839c4e6b190284d31121ee9105969052864ed59f8ed0d584811b0982b565b271da91a1656a3073b9632263191650921649dce4b4515ca39e5a8374a062239df23e5096aa74929da96885c3d1612587a1aed25a85b54d2257373fc959092550ed5045c95aa7782896c2486bb476c3c829aa4c9dc2272d24644e5b190859dc35da212425e32d6a9a4f211b13f373f91b9683da8c1d66e7f869a44cc8ca6f519587fc641bdfe415e3252362b53e44517379389dd44466a2ff12b9bc3486a8e26ed22642de203fcc65aad8293110b3786f0de7f89cb40ff398981bc969a4ff4310b37d76633786b55424042665a4d4a30d05052b05958e515d9bc1632445351119bc16032710f8c9198284b4e73746e221cc6f0a09d439d5e367f06f02bd5e367f9b9361b3106f3193e43412d86a9657373fc4dcea9))))))
(br 137
(br 81
(br 65
(br 149
(k 7 5 10 0x4ec9c7c9aa6d0a19390ac928a0fa8514ad96e87d408264a56ea161ab70a16a87c93552b664e3e4d911ad542ad4234c905bb74fb41428c116a9c939273413ec35091db19509370809f682dd139529da9bc65b22c472ad45a8fa424ed4ea844eb1452842addbb0d0ed62b565b4f)
(br 133
(k 7 5 10 0x62c6456b2458992505ba2dcaf29262909379688539e8239c9bce464c85d30d0c14a8fd5a88cb95d23748ca5ae548a0424458b9e722d6422d4fd4249196b544c496cdd02324dd10b413a61a242dd1429d9232d6acfc738b11bab53e86ea1a43519748811032d1796c5a9023290d4a9f)
(k 8 5 13 0x294988d596b143665ab712d6aad40daa55b87d1d2a5868b51d2b740cfc739393b45061b2da7839dfc2d476992b796d3e7e3b16a9f2623146cad65a488ae4fc354fab19c8b54f9ec314c118a5050a1a54ab739898bf4399d2b74092d14a7f6a8571822056afd14a5aa62c52d85bb747486ebf6622d68a810852d48a748992d487a0c3410eb57e98ad59f8c132460cd4fd25ac51da529fca7862a3702b70fa2b88d3f984728d97e98a39d823656f390fe10e39672fd21ab71aa2dd0986c969f3f1d8b126a62ba41856221442ca56a7d1829c898a34c52da953f3b)))
(br 53
(br 82
(k 8 5 13 0xfa650fa9f0909a5db0f1b26089f12174c6d7b190ed0ed60ca44fc3e76252ed26a76c65b28d08d91886aa5cab517a869cac916a2d45ba1620656859d92311a769f44a616b56c90d0fb191229f21b0b5eb744688d2da1642c8d4489f5e88dcac46cfd6e0fa4689942dbab7988b5112dd8698b2d127969236090925284cec3f90d96a256ad504d4818c87d6ab04b50895a9273048caf4fe3ba98912d4608b53e9053ee7)
(br 72
(k 7 5 11 0xfd3b5926a81da578d90943c84cb5aa8d56b148c894c8c8c93ee706ccd48cca51a977288d6292725c4ca4f292770f7682bced0f24ea12122352780b9daac10ddb398a27c6ea436712a6291e762346e90173a540c3354ed2a1fa95a29bd0212d233214aa84649278cb1636315213f434842cacde4fc24a128a0b73548602dd09f30893a433580b9daabd)
(k 8 5 14 0x46b9daac12325152311a975e992ad027e468d6ab14235fa12ea926a86a844b656868a1329a44fce63f4ca8d7687925443552a13644350b4c8a17ca15ba22291bf44ba1e21a4eccaa19abb44688d2d88d4b89aa8497878ed277299187b103350c71173b958209f9db944993e36be47393e1b4fd7c895be4931b126515ce39cd239d1b0d12d6c891b64e73390b4f90b1424f8fd85d046ecae4e815a88d0f94c872cb51a5ac6d8a3744bcb5230e7848b797e5b3b0dd48cc2811da465ba2d425c852dba4c5968b727ca6a5d119ac6c5a89f9c83e56add9590942c3a51b5f10a9996c357a09ca861e0f73949c19d1b0973b046e92360857e8a5f13e7327293b9e12bd0afbe66a9492b1357c9fa48cfd808691e98d0a59ca2929a0be4a4bf47390b0993ad5aa7d)))
(br 80
(k 8 5 10 0x7b1ca37442bb6523749cb9460bb53a30464b946096a6116e5aa161a24eb50f94366ec16acac428b50b73fc35ba2c458a15ca3050f182215f25d16a6f6ad4c568c11aabd9583b5aa2f47cb566e314798dc9c628bd3cce47618abd1aa3557b39214f6911276a85e9da24c646a8bd379548d9588c8b11c86146cdc2c50a633d8d526b371aa305db1b13a6a86a96a932de36394d52dcb19c8f426b37969da12a6936984767d)
(k 8 5 13 0x30427c8498b2d6aac44f8f6bd12b5b839a7cb12d8c149872962631db2b6c895cb49d28a2466ad95e8b127c9d9826915a850de1edaabd878bd17b371620d53eaf526610bd4f87d2c6565b91a34448993e895cc459c4ddf32ba29f5b2434950853789592b52b64767d5b90d1196c93b3e44b61719277453987f3e5aa4b61a7d5eb74938918d90d49c444e642a9446ebe91add1210aed1d2bd4a81cd1a43896ba50b5313a3a50a1d3272154b2b56b243690a62842c354a36416d627ca74a4b54889b2126471265b0cc6c3e5265e9294b5b24d46d6a9841fdf2434f9249b22374949c7f0b646c93d0692fd6aa14fab5))))
(br 73
(br 90
(br 53
(k 8 5 14 0x3e96c424c995836be4c93e8c94894a1ca6ed9ca491ca493c5b34d2c3951a3e4e54f839d5a648da27d22244cf4b0e727d1a5b94a0456816df28d739fa09f4ac27e4b673e69719276fd6eae45454f1b494b946e93efd2dc3410d52a34509722354a670dd23a5e5608d2d97d3f1b167106b3a7e962ce49cbf2b1ce06194d147c9a6961cf67069b3d2e564f084a764fb394d2125154b94cd656a52ce7cac62e45f2d8ce9f4685f7e83f572494d34b19d52d5)
(br 65
(k 8 5 11 0x2786aa1b2d0fa8d3ddec2bad5968e5a889f0ad279f4afaba72c351a25aaf97c3fcfc9f7e96c5c8a55094f085a7cb61a1bb290dd869fc1ca6a984fa14b2d86a34861aa4d5ba631b28d14a729aa1aa8d25ece7d21293849df29d3f8e58ca84529f24684bb766b0d2dcac408a18489f8f67d888a1142870f69d928d90ba27e5b2909f2ea942b5021f4a594c043ebf4928911f53a1a4428ba7d9483ec6572f96e82366a08d1027b3ecd68b191fe4f8969f4f71109694a5911a27ea27d8cca5ca142811423e96c15a3ea84b67f07f1a4b24a45b15d94be41d49f093ea3496bf5ab4b)
(k 7 5 14 0x234b73b0a10fe7d2dcac2788ca35224484a6967b2ee0bb498d82dcdb1926af9426972b29235473d351a9f101466baa48d5276560c2434fde45b88d3d88604a5aaad27a34b7673e86d15a7f0fa2b4fe5b1ca3f9ecb08f9354729aa3d8d8729fcb7270fa5b8495f2653f985422b49f129969214b5aa8d1fa16e2dd5a4f36d743f93e4489acac8d56a161a5f)))
(br 84
(k 7 5 12 0x2e44387b0e752c6d821fa48498bf5aadd2227e8235413ab9e1b1b5c9dc3f6628d9194251a28492a5c3fd2ed90d93296739b74d21ca8d09ac84e53f51aff2420fd27cef219d942d51cb19608ed10ead648a50916a9257684fb55fa8d1fa2948d76c64769fa252a0c95b24a4a0c344c4eefd9db75726b)
(br 96
(k 8 5 13 0x2350d24213b48c85da1fca586cd493a427c8309fe1ad50b9358fd0bd7ecd68213f3539476b554209e830ed5c85099d065b1357e891142ff10a1cdb3452e459ed290a95da1ff21073a4ca40e73b90a95ca1cc1ce76b906d3ba9476a85aa6b46c8c2b51a1cc52b65d250456a55fa2046c94906ba4a46528d2364d51aa572c6421c910c28dcd5028883b92128f1913e6b24c6d4a1433d06b4682fa354b010a546c25aae7)
(k 8 5 14 0x768ff21440a0c7e846c9e6534846c9e408e7457c9f5ba1ac3ec6c48a341f5f2dd5082cf212794b95ca44ae3228b296e94b2441fb23429ad1aff46d5a1f43e4fadd1fe1ecee1f2916e88ca4446cee7346ab4a55e8928359c5da97222e728a7ea524a494a5dda8d0569a6320eeed4688d42a9572d91da0d55097c28522529dd7a4ec466560fd7c92e964341f52b76c9c38c643e8f927e76fd2da0c7e890c347cbf43e4fb198d9dd729d))))
(br 65
(br 91
(k 7 5 11 0x10d14b94bb454e521ad2e25d4a254b39fa979d8f92950a10b0d50ad44467e2e6560f948ab43fc87d4cd6997e87ebfc7fa1440a8495880a64d6976e8990fa4c84b9f5426b1720a7a8632ff25e972b7687d3fc3e8d6975a8405ba0e7217689724a25dda451233983b9dc84d2374398ff4b1db3f469ac37497918ed8c8979693525e972b14b2e6322d65a0ff4b6ec2d4ad9)
(br 79
(k 7 5 10 0xfe7d1021fcfa2167f1ba3764e8c96d4ab11ba7e8e71cf112dae43b473b55722143946b9dc3c4286aa14b639446cc472c2ce6e709d1cdce2227372c654ac1085529aa3543d9aa5c9846aa1486355270716aa1488ae4b6b50f6223191ba232e921cb6b1222b94e816d2e3a51939a1c86ae5821a43d92e8114242b7442b546288124edd355422230d5c96d6a53)
(k 8 5 13 0x3aa16ce1bab93bbf47c8fd3e5823f452b7434bb57226aa525a375f27d10231a856a0a32526250a5add08531b94504ff98bf56221b372c4b5075295823e56b3507d648871316e90e9d5c82c9a4871f24f5a962fd9d96c6087eced7214ab95a8b931839d4ac10ed0c6d952ae421a374c66952ad6ce6b09d8c8ee1dc3ebf59212ac95ec328ee6958848d2c9bcb44dc4ed03293e87c9033b0fad9bd93d6a7b0ad073395fab13b8b9958438815acd44387d21d5a11472a056a58bf45a90d5c85a9c4fa3fc2e562811f820542b50b523c650f2b2d90d1921027eced6a7d0fa1f59221d6214287016a049e7d5a96cf653)))
(k 8 5 11 0xb6434dd58848b9d7a9d17a3589d0919aaf5ce1da9150b04508dd09162a84d6142c13baa41a49e43d0e28450a4410b2d7e8fd292e7279f40b7378882065a16e6f118c84b66f1124af973b14be3e490b54244877c884d2daae70918d8a91ce916a97421dcf111ce2526928a52e16e7308e748a04d6b50ff0aeed1b288c6443a22e70e50faed50aa582364915e87d1ce4f9231b0a3a54a17c92b2593f88854cac54ca45e9b4fa655a856b04569ba485ca2b5fa3f464b94dd3aac43b5527e88d0e5768ed7eaa5821548d5e9f4608815ea44ee97))))
(br 131
(br 92
(br 73
(k 8 5 13 0x795a931494b39c4be9f18223d3a27923354ed10a2356a283194ec96061da5ac9d3e830ee19329398609a56e24af10c134adc29260a02d509127606ed919672629d9289d2d45ac961a8d2dcec11a2468d2fab52217c795a876a1c234d5479bd5213a83278672dc963b531434528a5828ed4e847b556b271ba60adcb72b1aa10d8ca74e205942a944287d0d291a95aab52624ed1986a751a1f41e50e212d5276ed37646a91da3b51a133192345491b3b6ea7449daa21c938b32354ad4a621a276ed0df0d46a746e8dd2360a425216a905242d51aa6f86aa4ee8b)
(k 7 5 11 0x35495bb488c3486a224c4928a58cb74465599892795bb5b29d1276c9253c4414fb278583564b3b14a80a228f2230d2dad4234829cd4a11976a448293b4ad0aa56cadc4a5525e97b2a6221c4bd24a246389f48f8cb743751e4448d10e21e97193ec144189c9f51a2948d98bb5b243cdd0696ea3c6ea0a0dedd47919235054ac6f13b789ba414f12f6fa8f52b656e8b))
(br 132
(k 8 5 12 0x2942854ab710a4e8854689d50ac45884dc8551a366ac508d9a862bc49390a47945315e25f1e242c343090d508c57881951a6111946b166f3551845c6451cd54abd2325089da56835b97a2b44f9ac8c93e8f08b4ea8427d1e2968ca3d3a2422dece832064fa3e9aa55a919284b7019696ad46af48c8935b84de969f4ae4eb596b642f5162f45497a7909da15828387835b040f735478fabd78896af442a944de4e429f41f6762150e215027b10e42a0d6a0779d8a52aa1c4493ecd5e2c10834f91620c52d0324a52cd24f569ac19d122251e4ec90c04479132535a942f85d1ba1a08b9b895ab4b735939f51a10e8f1124886f52d0e1a6926b54ad526d5)
(br 82
(br 157
(br 81
(k 8 5 10 0xca878459a56e16edd92bb44f82f64a2a65ad95a84eb95931112d5a8b14dc42a5b296ec0435916162854b5065a92b216262b141b95922d44bd6a8508535aa44ad6e5ece5bb0d2029283b48c86ad5120ec72b043165abd4a89ac352926a94ad4868c51b30b96af4fa1a45490b9484fc95b2b5123968c586af51e42c3b1db313a42364b0d0719492580ad48690d21b3134b05064d4316ae418c51b6e70d11a5b885a14b76eca45b90d13f5d5ecb422c535168d5b8d928b295ac94d6f1)
(k 8 5 11 0x10b0fed91b21424ecd5016a89cc3cf186b04808a178832901b296dba1f46b0d28096c789fdb2b5129768f18690311f2b429010da72bc4819014088d395e24d48847c44788696eca56a3642228f6cad50f2521437743606f13f83750f94d4c3950d78c0ce6b706ca8480b75623657a23c9285f23e22d925a8888f13a5f0dd6aa4a6b7885490ad586ca56a43486d4c731ba2256b0b1b23650f39a3485885c956a1a485af5ba8f10b949112570d728f11dab8a3c2c64a59e461be16736ca0d6e8b086bc4d95e90d0d54051b231330b650d1b451456abb652235370d246a6a8386bc5824d4a937423d5223c3fcd653250894b51a3564b010a94fc44818833499215d9bca51a3548f54c356a93))
(br 152
(k 7 5 11 0x23220b19439111fcd6c12a63f94d3c41e34d81a3476d4cb6b70abbc4d522226af1416325b60a4c4d505608f116f731625bc8d461216ab0491a8d2a12751ac4819ca1329ac35e23c52982b049188582add072b1b2435823656e365470b0de1fc40cfea305f41a346ca856236488a542169578a3c81876c9cde1cc408e978a9e2b72894c64f1216736ca0d6e8b)
(k 8 5 11 0x788b5a2882c648c91960bc51a495aa6b1e223d6a3043ead4d69f04faa2d95a8a6c16432b0de1bb532d878c952d5cc1e32514d92c15b2105ac8e99adbd732fcde56a3206285625e85099d6a202bd28480ad65e11edd18af113e9d14695ac42a96d404dd9496d11edd8cad4be1cab70de37616bd080ca5aa484a90d319143296ead4d68b13e468dd4a6ca394e95883f3a56e0b58ca7c8ca4aa12324e8a2c656b2d0b75893a5a9831114d78873a2aa60e7452d53e4b448d9d532cea988f0ea34db53eb52db669636478b7428ea616e58a3e9b051b241562545675ac965616a5b1825aa7c3253772c448894d16f296e937928f12a2aeaab2915394cde0ad91ca16a94b660a78cb61683)))
(k 8 5 12 0x5096a9f0e91d827d9c973b1e22256a1fc5ba1d4220b3790cac2589f49476859730c1142bd37a74608a15ecde56a320a1daa14e87d18aa111a1f5aa935aa2c508392856a0fc8ca6a46646b55e8a95b822dda3b55ac52764eee64950b20ad92caf5468f1425e817ad5a59492bef94a4b7350c596a0496a921e2bd6e8bd1baa16ac8d6a07346d14788a16aaf4175e21053e47cc049ead1e219c508766f92aa5aab5498992b4829dac11da364b210a5b42d023746ea35e2bd519ac395051daa36087f1e26913a8d5a8b5257051e250c7d23278cb5324d495c148cd4d5ae5050d2de28cbb56e83))))
(br 149
(br 65
(br 92
(k 8 5 12 0x424ba9f42d4a2d442c055ad921285842c250b5ab5497a822d43654af1858a0a5c6c947a2a745284bca44ba95b22b452c9d6a6b08738871498b516a2dc5d52b650ba69f632dd05ba5c235269d13a1f4a39a52ea56cbb47692711ae713e16d1a76a9427c9735a1676ab5822072142d6a24e13c2c96cbe8d1164050a85adc1f50ab118284a162542e85d3e8b0925a68d65d2dad64e9f0a55b86ec6452addfe1db6723c5b9f47689f3896e6b93a5db305076a963240c93276f1096e711636a350b14a174491da5b13e17d1aa54982592e077478187525ca7d04f92dd15cf194e819e86a511a53e0705355824ec9f24c4289d9037fa4d1a85b556b0d)
(br 132
(k 8 5 11 0x434c513d60843a76c15688562cd42cb2d6292d0c31986850c353ab126a7ca524b4654a562277370b147a747c89aa5c4deb22049fb0c9d4b2d5a81f442bfd42b72c412f454a4a3cf42064f2d3ead49291e11a51e97279e82fa344b9953d6082da3c42bfc94c2d6e0855b9426d2527d24b2d58a960ad9053e0b0351881b14975881f52f3509310b3b9abc462890c1606a3608495e2932da1466986a144b9251ac96a1ab3a5c16c9d3fde28d498a325a970e2ab88996c350b350fa9690578c2d6ad5)
(br 127
(k 8 5 12 0x23c5b46852b66430509daa2693f8ad3551b0d0d21ecfa1f54d2e856a042ea95bb1921a8c89a8a12b643050d22fe45c0ce214a7fa89519ac3452a062947d415b3195a8ad2ee2d6a30d202a50dd15d4a56aa8c34d2529c40a5a1ad5ba0ad52b75b31958a5c14a8b27e5251a91064a829150856a469321828bbc0cb9899bb96c6e8a5132c981a2e1a24c5092e14a4fe870394c3411a9382c84bfa32dd5a8a110152a34b114d2c60b210ed414691165360aa52e82d83b5696503b34d354aed48c65b2b7)
(br 82
(k 8 5 12 0xf115918210eb756ca5ca13ab16ec64818d5748d578c2c2dd298190a2dc90ac42c56e81728469da25dce8160846c8de3051576e9627884152d42ac421c8b818874b9294152d42addca4e5192732d4e85bb944cbc42051b1960c341c52e304eda88ed5b89d0e792ba41a5aa6e93e1b34d908951473560bc616324e510a3743fa5dca273551932d10364c2d3ab1097ac90b1161a50a4bb95bab712e2649aba44ccc5e2c11aa376522a2f11aa78a241a6a26eca48e2527164ad61b3b1da375e23c460b9c518b1478b14ab660a24ae918239c9fb6643051551126cd364260bc61612edd0b1518c178d345965a3664b011b2234b116aa109760b9c929454de9ad9408b50adacb94a389f0fab12de9ad947c163327)
(k 6 5 9 0x64b745bbb4a086ead472ade8a788dd1baf980c64608e54b47ca056f0b1021b28f5b847adca15a8c50e55ba3c7c8e78ca055b05)))))
(br 81
(k 8 5 11 0x4dc6f2b4485e23245365af18588dbc602203210d248592ed1537ca16d98292509799c14ed8caf4534d57883665af18593580919232bd1199b94742c90a4ab578b660a1ca6cac440d8a95988ed1db2d0a96a97af103665b3778c2c2a56a628bd3a5e30d9da943e94a31496a330d5891926af11357884f90b9abc4be7d5e8214fb0512727a5982893c152d52ad43e8a4c9e5a40c93a5e325149729226a5664f372fa160abd6c81ae5a6d0d30510382ab43e92eb118a42c428453c84537b15e2203274b862a344bcd44ecc5a2bc5053eaf415192aa4a3c9ee624e54a4c4088d4f90d25a166e4dc9293af11038086b549272c9b54a3c44b9e33542d273ead5ab09)
(br 73
(k 8 5 13 0x1422b6125b15a52af4848f15296e3c41651b055ca144ec9f3257a0f173c64739da4bc3891aed11a3b4f938c96325b5ca745b86a9bc7389db56427921a3c9233599d72a90a96a89ba346cc05191aa9d3e83c8d61b476a91f28285b0592da35aa7d84881bc44864f050fe9ac341b49f829cb1908da2a322a519368a92588d0da54b9cfe12193c1478a530d06d6cc240db05a6c64b7370e74a4d58181b4fee73fe0a40ce78689f13a99835aa4dad584c946a9fe2a4d5152671ce7fc58e73544de4a496a28d2f50d7888d39c2cb54db015287c9096a8811f60a5b13a82c6414b93bc4ce212d51f305109928e73c61b51464b68d086b54f21cf052350d33aa572b5)
(k 8 5 12 0x3b4bd1ceb50e554adc5a8b518af15e96e2c4bd16225e0ad916249c8525d6ad53ec244852a435620713aad4fa19248caea921ab11b24ca448c872aa592695bbfc255012d44eac6322545abfc58c9cc62d55217c6c96ca121a788f16caf416e76c52322a67639c739ac8c97e4eb54f8e51ff192772d2c480ad48696a2d6177d5ba9409f42d4a9d5a8b725c4f919232ff4baf60a0e21b48181ad5aa4bc4661a81a7434aa42de0a052ce52eff8cb65dab90d23948cab562254d91aa50a456a2f4b521c5897a3143c66abd6acdc20a1fd7a40b66321e2d50fb359d856ac46c922b57fa5e127b))))
(br 71
(br 155
(br 92
(k 7 5 10 0xb11aaff0e64ec738e3250f186a94204a0c05b2b52da7c375522a4638d8831ce1f2dd7e8832369f8ca741197fa0cc61e53eb52da4c436768893b6a8b14edb244488911389533ba08a8a430d15349444909431634b8cb65fe223431ba552861b3437f89d2ac648c9193653afd5e8d92f4710c2fd0f273223271b27890d6eced3e8b)
(br 132
(k 8 5 13 0x7b096a342766993b5546036a8de2d554b142165b1aa28a8374a2dce4352d3552e31434b543c8fd4ba2d5220b0b127021a953f058599442edad513e9390d0d5739f51613b2585ba5461942168d8cc148c92e7fbf5b2b114a27c9114a4ccf14fa2c7894a934e8a54ec8590a464f218d2e8b6c82bc9c739fa9f1e2a78e70f27487dae8ee4e1f4f19da2c4644fc96b70b51af456c9131856d0ea31e27b4f81fc76a545822d0abd1162f6473514614d17278088b8689715227e76931221227f9388d0f69d2776778b9c4baf44b92724ee756822e467d12f255e851cec8b04fa46772312e2150f217ec047f897ad81175190bfe770d6a84be3226b1910e653fd0627e765b10e10e8551c2c3e87142a2db2b5)
(k 8 5 12 0x57232509ceb50f94656abd20c216d562862c153b055315160ae794fc6d0b5ea8c2d6220b16cc14142b174c45062f4e716a27e0a17a5aa7e225f45873a228b116223351ce50af47291978ad53e3b8d883254828c574a8e1622219246d6e1643488ba5161d28cc4488a2c7492d4e9b30b41ac45491151b16623746c92978c2c216bd5a9da13ac974c442f5213c54642c4468a9092178af53a27c3fa2d6a1d23b0fe932425a8c56aa2d530d9da948c8254d277037552445fa7734ac488ad4f64646cb7454c34889b210a7934bf46ca223554ab521a888b106931b66320aa3f4eca6bd4589da7459e329dad526ff)))
(k 8 5 13 0x5acec5a8dd5e871828a95ba2c2d45ba5e063646cadc3660a8886cc0e76b535840d6b0d07313f6eaddb331858bd13eb50d95e841c051108381c356b3b4990323280cbc365621e30b0d985df56f310d578a168886abc454b75118085a8f190c0c4bcbe1b3b45a944b95224abd152b3d2516366224cc25d522a43d916975897add0f652ad43249db755222dca22c9db756b298685a858ad57a76a2c28458af517238cbfc242b781818d4add22281ad413e25d4127e2327a59119db64d620a6e93ed91ce375051ba7ea7db273858495faa913eb516a3b92339ced264148692181ad43793aed1215490d4144a61aff4293b2042d632ff8197add0a5858f25a9053fc9f418bd3750510182c445e8fd989ff194bb6516b9))
(br 92
(k 7 5 10 0x3b926fd2221fad91da5ac464a25c3b5b3318c8b13b4589da21ab56abf46aa1a930d51aafd2c89d2d4fd86a7e765b0fd6c8fd464fa1da869c4589da3ea1afd9d8d91ab3b4fa2c4353a2974d0b50e29d2cc95b30b)
(br 82
(k 8 5 13 0x4646a8d5808e58cad459c96c264e2b632b12324651a6a91960a4c5098a2744e911275831998872896c45056cac450ad64e9f16218b0949ece25c8d14272c9c3b61e4d6022529ac3e1ac11aa35493d54a14fa2227c8d356022528d1217f85ad586ad449ea63c41d3899aa22c12753ec52dcec728e59392e28c2fa34c59d8d524e9f11a50a2225e8d1aa889f6023561b3b5aa2c9485aced39868d94b42c4e66ca5b318c9274367e2748524e7f21a434deb5458435d24c53a43527728e510a93c15b2b125243d050989cca6b660b098c93b86b04213259d8a193ad53f0b)
(k 8 5 12 0x62ab482ad473a223f4c516734b5676314d520a62a7e164650b43443c1451b24469aa28d1113ad54fb155a43486b9cd520a2147d7eb643550e1d2ad07eab4b6876ca5c41422e4ad93a443b561627ca8c34fd25ac513e48c91a14fad59da8d6249441632a104b9274fd360a809f4aa89f52c0fb3b91a16024b4485fa3d95142cee1ad55ac243f4f6464a5cfc86857e1b3b0b624a7145c45ca1ca771ca7ea2db27306abf47e9ecee1c516394fd6c9a56208ba1c4422e770d0fa8cb6490886a2cd241490c3542d55a85b2228cd2d26ff))))))))
(br 77
(br 75
(br 143
(br 92
(k 8 5 14 0x1b54a48b64486022153f2bb2321f116caf45e8bd505e30d0bd2564668a8d163256cbf452895246322449513b22d4a10f254a9a4123458ba34c485b123030d643a564b4178bb49ea7e1e48533903a190f21ee11e2edbd8f10ed9592319b290d7392948d0f5883895c39204768e71cf2586ac470a14588871253499dda95a0b941ca45d145f3883651a8b37860bb49889510b3194921a1b94528a4cec9dca51ad9959015646cd0c2b562242d946d25fe16441204235e22248d6c9bd7a07976a541bc5b6087f8f1204be791bdb28d15b6ca42bda0878b9cfd06730bb473a9494a4239de2ad0452826f448d940af6c211242a55f20f29506c914e6bd08a3b52a0924846a612257a6f1ca3f4bd6ca040b238cf41e495c04be4d6ca352305)
(br 120
(k 8 5 13 0xff1d60ab516a0e2694881e52a75a0b942453120ae54a94b2d0e7898f9529492052d295ca0aed05feb5048b9cea950e27fa960a6d0a589c348283ac14829d2a5738917cab44b602989519a91354682b58d910d80a467612b412621a626e922620345568ad8293144dd2256826f4589112a80ca482a5b411417292d82cc482929a1922ff8193121a692822b66115ba2a45fee58ba344a9224a44aa2c214a52ba8ca55fe25523653488f52415ce240e9245e26ff2451a07140cd24c4912d29885b239214592d0ffadd2606692ba5682ed1174691720267428e720ad9409050e78089fc064f35b188bbfc40c429a48d7fd6c9d8a510a696cc04a1917ad8a0cb67f130d21a51a232694281aa44a29233d3aa5642bd)
(br 134
(k 6 5 10 0x6d13973af4544be9282b65f7495bb49d5ca224e5828ed8cbfc368b54a61e2d65a22dda2ceb522dcf13)
(br 127
(k 7 5 11 0x89ba422e223a64a1b35b47b945884896d1a28a515a9258088b13970c5dfb232420a59ccadda0b195b65fa364fd2b6ed48c6444846d06062354126842914e2071a1ca4244469f4aa79728635242d6b2535225f404ad8fa21c71818506ef5b17b03294be2675b40d228d2c5b305)
(br 162
(k 8 5 14 0x8f1cf0116248858a3dd23846cd04b4a7f2980880923291c2a08ad236024b5d28f92ad4556324fc9d9d28b8786c88b73a04e906c9f6bb411d2576836188b949d891318a193b9fca56a2927112d2ba551906d389642452b9389594956e7f2d2f896ca48c8f2814ab9c1665225a8cd6c96d24e640935ca11995922234afcb603276cc14968409360a4e562234ad2c5b24151924682b64e148bf44942d91f174692923d2b5288b878ad5249483051331524e64d182529c60aed089749037090520690a93276c88911a44cb48ca0a70a44e653473a9482b05024452523239e4b27268e9304465c31b4a96705612246cb4bf5b1db1b2227ea0626bd)
(k 8 5 13 0x73af449602968529b60b2725a2b52d92cc45887c9b241622296037128258c0e4e0fa5340dc2b5282829058187970815d5b2d036d6e832598b9444d6a2821417cad52b278282f4c28524a4667a7e9d47e9419ea2d037092b40c98a064c4fd4488c97a694290323495a07414895c89b05da223391c2446634912d4d6632b29a20ae7a4a448c90222d037082c51711466634172c6c44df2384571038090193a2640481ab2e19fcb56a50d4115a914c450c9193b660a2864f52d74a820eb05488e9232819a4534ea9129a814a88cc4693270fa2b93f12a7da491792cc4408ea40cae43c40cae9dad4b1a090348b85ca4ad3b256306928d08b0fb059dd05db29))))))
(br 137
(k 8 5 11 0x81365170a11bad99881b2dd5cc9e8367090d16ce0af2146c9e145486ca1bb21a0d9d173b0bd6e8fd3a46ccb49887d8087d7cb75022bad91b2fd1b2364dedd5c92b0b15acb45e8b59d85ed9c9e2847517a5714630672112a3accecbedd8688b8756c88729a6115c9f7305f242bda0d6c1a54a203215e8dd29496af5b33b78cfc5dcbbbc45e51d7f27c3c9590f1ba3c6f73f043e1a6cdee7f7306d24af11ba7eb6470dce7e444a09254367e27c86bf3b2391757ca48fd6c849512dd1bad915cfc2864678931405736e81c5ba631b21c5bb3fafcecbeff)
(br 149
(br 127
(k 8 5 11 0x4650d10346bb44290222486af4202612da14d20fa8b8fd44ded1add2b6504919282fa0c86c954217c36a342fc657a0573ec042f6d30d465bab51039492117c8f5887ec5e4645c2524a6b33f348b150c35ba15c2c8f26d0712b94946a44bf8712c8a55c96c2e6421e41b6b25fbd8b948a148d93fa4a860ae5129a285097e7e17a9abf42353593c161248c284ea1b475a08ed5893f0a69728197eab7b46c1642162750fa36a3476a022907576a8a910fa4d5d21db414d4bf6f05ea460a0525b09adbcb6476ed0e32d9)
(k 8 5 14 0x41480c642b60a416868bb945360a4b62e2b3051faac8bd82da41c48195db34d3e6324145060319105a6b95720db0517a96c5ec3272322430510540e8eb0cb5177291912182905a1a2ee55ccc4234b19688d919454d4b0cb459cb62c496a34e20be5b1c5f3056cc2423446c8e1249dca163253e47e9695064e1c438cd613196cdbc1b2b10b194955101469bdb2b90bd2f87925a458b1b0b651e9488d39c5294915d2946b6410b456caf573218285cab4fd1fa11a58ad499a951f2d02f95e522c49094394a357228b2108d5a8a4ad6d27147c144b646e9848058a0cf331162b98288d2949c93998ac65ae517a3e662284da0db671132d278692ca10a69ac97ab90e61a6b214ab196cc4bedd08d262757281e440ac6b2b91772d88590cc4b52fb9e1b3f))
(br 127
(k 7 5 12 0x1b30510530c4488905394dda098c8c90558c0c2d4bd92878c96f6495c2405190c146a33056c8868a09d4b112234a364a2796c8892986878a354192d35ca4ec7890e3961b2520210a5b508809e28d4957b17016d1abd8bc65ba470719288cc15b22b481a342c61f1121e5c8e30d728b11c450a4a0d25aaf6031725272c34938f18bc65ba8f)
(br 135
(k 7 5 10 0x9a9f2d90dd119489d2e5408e509170911245cb250bd8c93572b751f450e9849050da568852451ae526a45df2dd98bc4828b127a2e17b1714198b963239c73b94505165049ed992ae46e8851babd45c6e8dd4493c8e39ce52c4a3a12395722f747415bb211ce728853c9c51f0d)
(k 8 5 14 0x109414dd1ca748e596a0a6e872c14dd94a0449e0272893c15bab922e23525828bd84bc4448dd40ecf0d2124446ec142d61224b0974c8d031ca425e2394dd8b90d2132581d7ece6f24e8190945dc22531172894c142b311a2c9db220705425177887ca12f10c62f516ad85c15d6a444f92792241452b94e194846ad5e2711b239d115e84f24e90af60a0d2ad72ae63209194c0c5162ee13c41f37b93b66024c482c9c589e20fb45050984b6f17cc5dba08b92c2411936c95b272c44384e5a285b22e1217a8b8c88b3c60323b790945c88b944465a49e0ad925a24f2d415b3012b28bc3493931868f90c25aa1aa11011d5e2bd8bb767e8f))))))
(br 90
(br 120
(br 124
(k 6 5 7 0x1ac6127e14317a7c949297b1f14d06f2dd0e4b0914594a1a22444b743669e1a67e870449bc9f73d364b13)
(br 82
(k 7 5 11 0x39e87212531f053c0e52038a9d1b298fa32e52765e8d91b2bd8086caf6320e22e93412173b650a45af63f35044d341ac9fa2ca62627c45a86698cb74419ce106e91164251ee70d211ee9739769a21f4320ca1929508ec286269f6e88190322476690a7848899ac8974b9d1b251438ba665364a39c690e9729d45191a899d9211ce45d36270d)
(k 8 5 14 0x84b9c15b4530873d167b2327a50e133f3948c8a150c509171334b74368a1c2448828d361289739432b602869230dad918256c9e3f051820e7809834347c8fc164643428b1390b642b271143939439e9a50b196eaf450dd240e3e4f440dd3257f8bd3662650d0d3a61210e364e2348428e29f45ccf1f09339e4b13082a32ff20b0913b365fe84a2e865163e075348d725899b44148bbfc1ff3574c2427f0974a2e8620b458f849843cee5325899464643519232898aa44c868bd84cfcd6e96083b5148b9b444c6c8d91a4be3b4ce7e24e2e6722686a06499056c93d128d)))
(br 134
(k 7 5 10 0x74c44358be6908ca96221ba79101609ba5b49bfc3592624dbb131f2878890c54a4f9ae811e1ea324c4c9f90f89c25ce8504497e7e39d1e50c9114e304ab41052a0e520fa5b252c1a0b95fe5349fac452b9e1303)
(br 127
(br 110
(k 6 5 9 0x27c42c94f2e12824783ec4e6a1d43a8a5a2a165301052b66562465ba1a2650c9a951a1dbc2d8589f6ded93088f286bd938a5504a0a3cab86d2461a452d92dd0d0b19)
(br 45
(k 8 5 11 0x12524292c147ea2248494c7c8f9015e8c518b010afd768b1f46b660a2f43151a1c41c50abd9ab6632c11039583aa0c469065f0909b4bf1f0ea0a2851f51b016c93d08d9e97c70c941a4ea38446d7cc3358ca944267e40e7a4fcb1396ba494e52a9298289ec848c94508d3ec860b5b18b016c90124b0917a7089ab15b31920224e80dfeba72c16864f4fd364465016cd744cd5b11b016ca144a60a0aae992c0e3f23)
(k 8 5 12 0x95a835d125a793b4ace52f8ac92a7e21c44c9687031418994f29f3331899d34aea33132826323d7c11e4fd0f25999294644ceb611f3338c969e14a42a1e270f092d9e760da5f6c83eb6462a16269993b1263e893929ca6d10531b16072310f27aa29514f5458fc8c5621ea548c959234fcd636484909e42c54b0f0899f6cf2311a1f46ca330f5282f97ae1182a691f99b664661ae85954aa10c2d950d239392321e4051f9188cd358a29f1b2870111a41a472b11a4f48d91c7e0ad94299c819257488510a21603056c8e9206e508d6cc1440ce192cfcda214d90ce1b5b28d2061b5ca40e4ab109e464e5249a54a075a0b65128b)))
(br 71
(br 39
(k 7 5 11 0xda43dc35d2ee14a7ccaee691c9c42492be4b6386470320a36602365057c9090f995c0c7486d52925222e97c96ee61b4712928b15a72c94425052d88cb844952659236072b9183886192a161e1ad1922f010f942c3dbb4520237503b7884c9485b76e638425b016e8dd2326e9b6de5b9181b613731013e90a1c5490e1b49b60723959090d9368dd2174911993a126d2ddcc8486ed151942c3e9f29)
(br 69
(k 7 5 9 0xb114b1914ae537429f11a2b9cbd1ce888b12466eb9c39d12bda48f444a02849016e888b84445c3298c8752121d5c27127f01202dda2a141c4de404c639509213671c272dbe4616c849bc70c8e7e1f3011c33fa187c9bc72b863f03)
(k 8 5 11 0x11a366832521244474c251a234e58288fc44585b305386837312d4961223527748e91e44468a8518a8fc0dc22133f15b1f2f839e06e1232236570936c8c47e861f5620d7290f24b428428fb29135b79358f8aecb69f1b30824b3f6ccac6c835d164a858488d091309f43a4c26d0739b65647c73cae925f29e1ce79b08bd2228da2c9494a8aa794f46c29f114690a5f6cc064ef9117428fa1f28d1f68a08535c048c9c5239986c9099ecac8ca56464e221cb0d8e4b271f239e0a1c3190e192be4969299dc16566136a945ea1628b278091717a50653278c8fd03890b298dc042162e22e5f93c669edd)))
(k 8 5 12 0x12740c91891c94ddb393c858e91d2f9374749bb6793a7c6e9238488182fc0e0b099fcac0e2dd95a223e48cb761e17d0f8496b2224460222d6b8c9bc6e97e4f4f1d213ba09229529a74c44245f30173836ab496880cb55a8540dc31f08b11695e4c6e97e9e4144aa22e710346b045365a4b4c2494309229573be63e1ba83096bf63e4f9f431a575d10f6e82fd3c288fd2dc7df28515f8fc0dc21278b81f64ef9378630be851f22fc9e334f14270808382b65f327378830857cb853f2b1423e883294f9338374fd3e61e4fd750a3754d0dd7c82f5baf9af9bc9f93c4c1b285898a51355ea5a29e9a57d4d1f244cb4c2d90a588822682952be48d25f2e7939190819f4c2f970c7c931b)))))
(br 96
(br 110
(br 66
(k 8 5 13 0xf112378a53012464c652263215cc148b917486bf0d0835c8b98588308349cc61a3c44cc3626237314cc39a0c868868c243486c5e37739896e9e5f14243494a1b2189913232812324161689ca489bc41a52672c36629f24617c4e4e24f23699a264720a2e6324650543c8cda202989014c49f1b203132564c5418d9274c42628da6c8ce7196c894c14789455954f46e2e82cc44681862f4394c0435a2e1ac9faaf7394c3422e8da1840ae440cc45222f4f2ec64b6ff08d9488bca572252ff8c876c845ea530d8990d1653486953bc51329ec0c16630f)
(k 8 5 14 0x135394729f4729b43c4d6252e53096c3961a13c86d0c27d3c86b951a7321a8babe4d6461cc859391ce1b3112b1306d8689c96c46902611ce634f2f84ae46730b9434f248ce62470595cc5130789e662954f826439c4dfa19c8736c8c8b919416464648d91b9488ccc4c373a788d22e86b948085d8ca542468daec16565b7fa4c3f4763fc5f27d121130d2290d1fe1ce1a4ae6a8d728989cc859fe46e572782a847fa36133107275cd0e324651b06b82ae45ce368cbfe562464f1db43143af9292a2fd15f7fc04ab35899133f4938ff49cab35236879417fb966248519233292321ff2b93c14da2023fe563fe268d12b8d9fe21f1994b94fad902362f358082ace61a204388528d8c90d2721a446b64e7350be958993508d82a272323629f1b829be4ebd))
(br 120
(k 7 5 11 0x13d4642468d47e6ac511a20c4d63e6b52c342168112a8da184c4ba9a8b94ccf4a7a6a8d8c93b11729e5d5cccc8ba0a236833186941246ff0991e5ff05049cc65226481d0442a7e0b3d082a16822968a14342ae6770d8fb942e442cc69e02fa869e4fcc62e0a15284fa0c50c3d0b29898988891728da0c0c37a1e26b310a0cf51ab92da7c45c45ef7454ed724ee270d0b687ca63eed)
(br 130
(br 118
(k 7 5 9 0x14f2764c68721043c9e8da7ca44695d1b4e611ab912785943469ccde07342cc5275fd3e0c227cb93c85f1216cd6c99a36b94696dff2b1fe87815d412dbfc2b227d325b7fcc6b621e9f0e66f5382625b81849e8298a075f39a35731f)
(br 114
(k 7 5 11 0x10d47ca6942ff102379061bd3250c9c6c90d2850e3650610686a053ea50935c849d3c49a7e3205b4f9be3e95236099bfe624d21613e938dcf4ba126b905b49933267191338ccc4ba4d86895c6d0d5085cc2c8593f1913e13e5d49c35068524e27c2f9b32b28250493a449b1f3993b1458ca4e364ad1f9484c52991a7c2468298c0c989325b449c85b2256532b7f90f50c3ca4e1a8d)
(k 8 5 12 0xff099a35729388d49dff43085a36524a64f4f17a3153f09f5c92349dff4346c0420ece485094292127a41d9e4e0d68d28620c81ac883abc2527bf841c8c41ca45286b46ae67e04b5288146a0c5551a628c5c39be9e2ba53b14a120240480ddc90903488406bb1962dccb626480b16468d7fcac0f2ff628369bc42a7d4a2032708993d157a4a446e032712b57499c0cb628a5f10a9199c9a5549138839b142bb3591a7e02ff0e221e4e1c44581899cad032d84527c5720657e83950ae9139ae51b1f)))
(k 8 5 13 0x1091138887fc2416cd627ce7019ab147f909959118f9011ff139abf44ae1262ba422eff9580f295408e7451fefd8fb94848ff132c57e9217487ebfdcaa11036280e68d5094ea5869091c427c81a36364ac2793e409451b15791a360e63ba687928a51206baff9ab14fd6c90b10b256d9a79bc2630da1a7c29636a11b221e2229efd23f118d94f94862c4431622810c5af92b40e829ac6c81ca445c9fadc36628d72c64949358c8b98f8284a752c344d58ad9252868a58fbb6721139a9137fb145084d63694cc6322e498a3441ca61ae50ff0d641943298983c91b7911746ce411affa7a272986bb50b0f))))
(br 81
(br 143
(k 8 5 14 0x6d1ca951da9105f206e598d043ebe4396622e472cc4f9458c53967e2148118a40ddb2712ab9829e472a0a415030764e4da4ad4ae5918a5878892941bd4ae5408ed2563960653cc4202d993c147cc3e360df2712287bb4294850a4d5e470398b965243c2f67f1386a341622831940d1a504dae51118cbb662415f23b6523b61aa1232409272e5f21460256c44c8444a44bd2768b06ca944aca452ae4df3f828bd10aa5868409230d1729ccc4a572b9c629da3b572414bd0a282fa54e32d5ec4e4622e874d42825f46b944688b29cda22dcf0506916e068b84ca34c52142768590a44a089dd046f45c16beed98849d2b0510593af49aa0a415135eb65f217c6f3e43a516e720a4a505a29171298181d9a62f31ab93574a354af1)
(br 135
(k 6 5 9 0x4ec91c5c8d8e9282853c47293b78a949697addbb852c5c859ba3a47eb7492b14e73f37d3c7e8e1628e74494a2f5ba0dd46d5ca0852bb51b3b0ae46af46f458bd17add0bd6eae45e8bd6ec367f13)
(br 55
(k 8 5 14 0x12345c116d92e445c6e323b50d50850c84205f245b65ba3742f491a6b1445dda374f95ea546c8f95ea95e31312984872c35424a50d6e86e9cc509fa728b96c97e0a2845e87cd9cb96cb76273f1ce8290d62839c34f10e63c5172ca344157245de2951ca7690d1da8d1fa629cb1128632395ce39e0a3148d98c8d94317789b6620c595b64364c2394d940a342532b85c143a50b4090d45b9c144d644c695e8c62f62ef152873a56a717a39e621e2ed509844c5162f48994d5063694a34114e6282859cd027d95b65bb4f)
(k 8 5 11 0x216430520a23613231318293142dbb2912a21506989234c50b6eae42c5ca2c60a0a544a15bb0d12d4c4a52f5ba08942b761b1308b9cb0d4690d1258dcc5420d246d3452c4ca094d2373146c5de20ed1b056e62a1868a083b46cc5e3172d820af19386911198a84a0b7636376766321a21b31509411311da344686914284a36625b78c5ebe3946cc148990d4a616dd2369492d4a51b988235b3052c9054a5420e585a84a08e550ce4216dd44a161b2b10d7288d399471cb318c8236e6ed78c5d074f))))
(br 108
(br 66
(br 110
(k 8 5 13 0x39c65fe3c4f987cc411eb917b4a53e9fc9e0a1164fa7f318583e5e3318793f43cb3949a2a1e29487a2c2ceb908aa5b596c53197fd0c9e8ff458f105293cd2535e32913f78c3c7684cd05fa43d4121e2b5269c9553693df31b989411f2a0bf44c4b9369170b17b0f928af89302ddce9b3146c6c478b998c2c2bb3194885a1f432833147846a831b7fa2e334f0e6508492e4da465ce121aad144c6530b2462e6528593e7e4c4f920446663294f92925345202405054690594a831b2e22942e4e28d94a820e629e27ae4a52dd0c4694352cc453197fcac5064a5c8470e234a168b7892b04f78cfcbe3b424247788fabd0b924292d0c7ccc5e23e6364ee524f8788c8ed989cc94827c64a19e329b29c49d9319f82348f232869fa773145a1dff13)
(br 120
(k 7 5 11 0x614fa9447d2781be409f989454048d84f4fcc4be8d9a9251038fcc4ad8ad92c4df2c51fe8991f0c58ca3e5111f939012da966abd050e4291af4a194f50d4a8d808a89722467e7ca344fe4e9e8f92073d46af63f050a12832589a9a06946d149c94393c6447e064fc94929259d925a2c4d4a29c0d31ba6a429ac64565418fc0ca7c2c5967643846a835f8fc4e62ed)
(br 130
(k 8 5 13 0x2351f08d3e69e14f3d53481be63f2712b47e062128d919097c84f90b95c9453a3442c750cce68352ca47ca028f91f2049e94484be4e75e83ebe493a022f47d1215e97e561037b8fb9c3091f2026b40a354b451550ea80c7d1a2f5120815eb9c3586b40a354ab90fd4c8b927c4ca45060ed52a465b106295db21123a4c7c52c65424244f44cddd3f9588710f292663e59d2647c5cc6602265093688cc245085b286aa4a63e80deca32324648e1206d28d56420513397e3e1cca1e563213f88984810e65180a951aff)
(k 8 5 14 0x47c5112b7fc2488a128d891145097fb1488b943fc3e50745958b93fe260db113fc27e2244ca3458fbf481a36394fd7fa84538fd0f2694a66211146bf5724247ccd426b317f8b1d047ccd636fd0ff09f2952bb6264c498ca453a82b90ed449e4898ed94a864b0f0f99588f459091f23e68249c89a134528c957a53489cd453a27110ad2349f8a6c94a323889112233144df3456293129495c2c14f1b98c45cae7018b3595c253e1a484a26510879ab145ebf5fe076510beff10627c8d827d9d037f8458a727d9d0334cf51b1111f948ad88846c449eca4dae52567f84fa0ca386d1e5728d88bf416d264193526aff4a4b29b542ed9888dd7c2f88f7394211e6b14e515ec9423453c464e26b1b14346ca662e509f9891a42d422351e1069f2628d9484196d4d7fbb54b19))))
(br 72
(k 8 5 14 0xa11421c54d29ab98f9197287fa84184e63cc7dfa8d08fa264d969057e8404b71f09f1346b1413c39656739a87893d32ad22658d8a1722b54d1fe1352ba28cd1a738faf43c4419e2ed56842c5b78bb4ea4249abc4e51351d5e24d4e58cbb4506320e57fd0489a4f3591bf51b3111e23f032b49faf64a42c7e913788ff1fe89a5af191af58a04ae3727a0bf4ed0a0bb456ca66319729194ac50dfe95a3e8d129959fe788ff47c78c964f3f829b47e80db253c50f3c9d5da2e423e4b090b948e4f055ea241f51f4ca120a19aa0b1b7e8a7c148f24a0df4f47e0a496271b226f15e9272065085778c955af9)
(br 110
(k 8 5 11 0x41485a0ab92173106f308b982cfc59e7e203392ce838d89caf632ff23211f0b43e7623d3f2425c88d0d2a514aa778c3e620fb0143c30856cd5050b6a514c65ff430f19492914f319293124a98901389019cd1480887a3ce63e43ca3de2698d83c6622373109f253c9a616069528755e90ba0a3ca09294d61e4d617310fa8d9358792b25735173050ea34a9452ff8cd3c4697223525295e20fabd17a2f64a07346c854a4f878a52469fd9c486be282f19fcc4de4a5412c45ecd44d50e752320c28d43a95ff13)
(br 82
(k 8 5 11 0x27f2b42cf909f8c8e903a9246e416569f3986f81a0c2891347c8fc8cde47d0224b1f23e899be361b45112b47e770147b9c4fa264ac8fc05138d86f4044053e8fc868a111a6a9c8dc050923713409130da89c648ca57055c90f232ed23295c15fe8d2021a64a25b338c8f91f2ad20c4661e43dfe8da19011da25a5b739f2314e946df45151a969291b4a792ab63e1f2ad29e4a63e9fcb485a5a43c83a1bb626f1)
(k 8 5 14 0x40c4fd148cc2478a9a4cbfc3fe26415321cd72fd0733a90313e2e6567592ab41034260ab9089955099a8fd82bfc2e4ff958ff898a6bf481c163f454690946dce4149aa0a710d220aff46d0c3887156c4de2bd08d11b393c6261e26918b138f872c7d09243133791311ae516246c15fe226ff1ce5ec94495e2c51fe7888f3fe07059f86f24a62a730f1ca162e58db9c7e887bfdca62a344c892a65da62bc6626d03c50f859e572236e75e846d071110585c2478a171362a2414381c955a20c268f2992364d5e28d62873d3c7e98a0de47c0e0b2b8494524aad24abd1ce8d92578b1626f9)))))
(br 72
(br 47
(k 8 5 13 0xe117286b9c85a1a435298fbc4216423fd428684aca63f052061ce8f5c8285458ba345091b057f8f104d4fc153b1420ed1a23429b254a51aad07938c14e613440a344ede3293f42691b052dbfc8cb863f231fa21a41c641d4b656bc6520f31b085868398692dd3d0719045cd25b0d28bc369e22e4f90a5b141214b7038fbc5da1271f075a4842c3433c7d734d0de24ca1958852853e0bb2b73c844f8e724d022e4fd1ce953a96e0a3147ea3653e1b193a41ce524a445ca7a7c3632850ad8ca52233638d9057fc9c7392526b2115b058f8ada1b3f12d2d93c3494224aed2330d2dc5e9ef1095d35fe3fc4a4e6415db6320b4d8fc0d1b31)
(k 8 5 11 0xe9050c3e4aff41440dc245ca4c15ff2b282236524a48d82919709295cc7c3c4790b9869d447de218b25435fe8da08a11cf2170887a1ae723443e9e42c7f90fa79a5d28fbc65252521434266422563f2782cfc2091e104ce279230b976c64ff0ad8c85b94c164e20ae70828e79496e1b3f0b4a530d82bfc23479828a147892a8450c14df1f818349bc11e4a8d0693c91a4f0822b65212aa4c7e0a3fc8c91b868612362f4f252466b65cc7dda5b0753c9250d29576c8439c69a78a2d048d3a5fe3fc969cf4f47d35e331))
(k 8 5 13 0x254de8d0468f2ff4a8524b6ff58c150f23e2531fc991ee710f416be9d856ca41e52b05a792d53446c8686f1222478e910af1879057f90510382bfe561252551b3908d81ca4a490ef111173b84788b12360aff1e2b98fc8c858ff27c0d28586c3c8790b4fc65064cc8196c41a1440e0a8fc8c29e3f0f223392221ce1ee914516d0210f4f03930ab663194690d06986cb43a67629c614690d34d0c2d8614686f34c7de22171911f2b14f1f73a944361e9588d87986ac69e294217434c94a7514f8587fae50b23ca4408f23090b0a5266530d20b0fa1dc44ca544785cbf64e2530f4b663194289524e8f21b2b738a0bf49a93b13de30f1621e51f2508f278eb190797f83c9cd630d10d7fcac276b98584d643238787896c6f073485627986d0cd2dd)))))))
(br 65
(br 127
(br 149
(br 108
(k 8 5 13 0x10a8d14b01394316825884d6b6a922d1a11a50cd458c24b61528da6bf4809cab50b4a34a6a454a0daa910ab17e94f2442d85bb9a6a850a13eaaa6d172484484bf5b8993516d2297162898329cc5b488a9214b2a469aa576c64a08ba28a19a7e2e15a8d8991709944e62aa8d3350a19a8b2a6aa18b96c54d35fa2642355191cd44f41ccbb17a6a96024e439d1446cd454916514fa7116242a6a22d431f56a2349c939a7a4e2a285b9d354a5d8cb742c5ca1430946884a35123942ab76c237491a42a12e98a2349f0592254e85112a925d722c45a88d314a236c8c5063628299284badd16a485320992fdbc409322651f779fa5cfa25c4669b410c51433d36a35220514296d4d29aa7075144b65f2424b87525c2ea14b77f2424d490a14aeca4ba2428c9769a8d121b0ac54b05)
(br 90
(k 8 5 11 0x3a485091c15ca6d121829252c5d2970692c52edd0539fe96414a0c86362143a67e6d09fac5d29720a3961a1a4479fe7aa52b294b74b6294dd14a6ed2c728e136884cf54a0ea3eba52e6e96ecaa124e434dd4b89721add29e7f10d6ea151611b23094a5e830d143050e594b74b73b0b107658a943694a504aa8d928971934112eb114a48a361a1635920a2c42a6e6bba5e1b4108121aa94b869368a95289fa5c2c4b6a5a1ca5ca395c303)
(k 8 5 12 0x2b4da529051622660b492ea14a290d15b051632336858c154b0320623434b25422843498646284868c253b245091b0536881c154a9122e0db0d0aa1a4da45d0afd648c9484435ba3f4ad02da860b21b295c1d47f8688696cae4fc40e1b6907d648c92bbf543411fa0db0d81850c5c368fd50c35ba193450b72182ac6c2214a0c141327fa08611fac93487d19234a54ae5b48a5c7e9ca22686890a552eed0285393ebf52ee5648a12942b52e3b54214b0d81ba6320aa7ea24a5141ac849d069a46449d05fa9114a29522e58283f6965fe668d83f9a61a930c97e8c98d8a0b261aa11420da93286d21654283ea167f3b192a17ec4dbaa9)))
(br 137
(k 8 5 14 0x46d4224b3f9db7446d429f845cfe76ed21a25c5090b31325237e878a248da4c22529a59258da841b4a52148da8642948976492927f2578cedda22e8d0d222f2946d2c469128b15198c6c8da4c428951fb35a59254d636a11298690d1db25368ed2630d8782366b2310f2508d58cc5fb3b6eaa421a4a2cedd948a51264ecfa50b76360e2dd1e2e913d5284b70a143e929495d31145ad43a531a98e91fa21dbb319f890a6253c7648ced1fb578b9cc1bb312623b39cec889119a8469c44683b9a83b5481dcd54b196e85083b2a4d33522e234e3297687d222c514254a343a92e877ed2cd60f12d5124d5316e8ed1db3d2233527b215293d1433553c7753076a9ea60fd3b51252d4cce638d8710f1988f19dc8446bf49a9324e53b528ad38b7516d9)
(br 83
(k 8 5 11 0x769b4b0b74465ba1f83494b17428e645cfed9052ad42d54ae588823469a6a0b236c8235cb0d81a2c59ce60da43dba59cb7a7db2733585aa4f4d20aafcc43261add0d21d2695a9056cc8d173b11a45d4a435194581168d72cc406958aa4b586b74266a96e821269a6a2d6b259d87e98ad91b2f132476a24728245db1920a4e462cc6334d6ca941fa42ae44ce4a6954880ced6a464a29db31073a082ea951a4a4459193c54b3134d35b2dd8dd3cb390f414429b23a56a89909051da1db17469b40d28d2323b62e454290d286c2dd0ed13172c45d223476854d2e6add20a1a50b2302371f4b8b9231db1742a9632d93586e96a3147ea0a3b448b16626d0d226a6946b7476a6a1db394d69a5152118a40d1b4d98a95b31909f7294281c96375b)
(k 7 5 12 0x45c8bb943682a86d649cd4239622a9099b760243e32d920a14ad913f0516a13eb92945293e5d6cb763205aac652e586882a32284e586aa429452b142962e4f8852eb7632d935d2cb9a9e24488b64374b6b5b3cec27e0a1521a5b2dd8c83ab961a53c2c4f1528b56e82964eb591d9e768b))))
(br 137
(br 90
(br 120
(k 6 5 8 0x24a37652d919c94925a78c99fcec286524867f0b192911574293b2526c851d5d0a6ba28dd1f2d91d2a1cee4a1a442d3411a899dc961aa5)
(k 8 5 12 0x52b6421ea5aeba421c2953f437089706b4b9c29f74cb40fe69a69253654a1c26912734a7cd61546f1162c5475310a215f30f12e45a764985d24d0a9f3eb74185fa53d265289f43d2e0de8794a6b10f4b85d42897499f5ba4b4a56c8f90879acd27ca94444d27c90f52b64458a11ba629925fa78718787cbf49697d3ee124c6c7c893358a73792d1faf9096d4cc24b9a61e1f26906945c9c7c9266125d3e1164bac43e92e61232fd2833b0974fa4c42e4a1ad0b7ea85ba14a6b142368a33e851c9d4a6f0c21c52f0f6ca0427d422852228487922892955217c2f9169f0d2a591621c8b2c65a654b827d52b1093588a125ca597ea62054729042ca6aef90d6879528725212e55e97299d925508a32524942a95bb0d))
(br 108
(br 82
(k 8 5 11 0x9fbc44592e264e622d0f5c8f9789ac85a3622f2778a84465163e61e23287a2846696a79fd0f8d88727e56cb5e2c517242e522a43a96443a528ddb52b9a89fd1421e9e40cd6021174f12b9a86b22e8a8113585ca4989619290f9ac6df20fea143c22e5a22c43c95f33f78b743744b6371922854c6e4237490c6cfe4ad29252f11519590ba18b954e7b1914b8b850916572da7819445a5e5a4ec2c27f96c2c1ca2e42f19f92d27e870f19da364ece945c861eed)
(k 8 5 12 0x10f4fc1d52e3c49fa5d0e445726b10e8d843be5e2a110e8d8b15c8b1058cc4f987c6c58ae50a2849f923256c18cd147c8fa1831926b0fbcc6c4fd1988ae51afd0fa0dab92a74f8c8948eca0a5a8928a9689da826b0e28b92cfde248474ca44967e3e9726b14260c6c3e92525b3f38a428b87bb4358977884a66a92a869e3c44ee7e4d6a66b87894a14949025885192c6f03f9cc8a854cd14fa08b4bc944683ebb5466f5cb744889acb61e21c3e94e81a2860a343e61e991129aa463610ea73e5e2c5))
(br 120
(k 8 5 11 0x1169f12e22d224b4909170f29a9da7d4b0d31425a971ce39e4aa58692d62ba45486953c4ccfe761529585851a1e8512e935c90127d0f13f2d2622033f359fc4588b9f90f9da5c4b6a61ad2e53d0b27d465347f0fe879ac1d93ea3aba14214d6a152b74518be2861e30424a24a84dea99f8935c90b25a2144a9fd52891430f08990a5a0ff2d4a88b9292f3f4893142c98a529116592a524a6a2692625386b232c518a9f0c5accfcd32d25210a6b4ba854aed)
(br 84
(k 8 5 12 0x43c4b495192853e90b0d6855292b0fb3b1464acff4f80b7454656294dd3f838cec8b87853d2d3e4b52b0e295d3c10748cd6770f2bbb410b0f7e887ca4a512642bf5ba3f53b24ddab90a132425c26b3144a148b0f7e8a512d52d3c304fa538a1a79fc52a5a9f26a4d4fa14a7d968c12432550c3dda1679da2c469571f447a0a1431a843e92550d3c2a6854d4fa214a1a79fc3b4fa3b54a2864a1966b0f6ec6c8787f19243cea977389a86d4292521d430f76887a34969ce6509da34ab25094c2ced4c887ca572856e8893b46939c4853f53ca7a15ba739fc45afe43c3d4b0d)
(br 96
(k 7 5 10 0x13b94c349590f095be51b451431b9ab9c1f6524b92150838ca4a4a772142bb42661a4094d21a436530ba7894894c2d33570998db9cfe1a4e73b44caa7298789ac3450d3c50c3d0e39c850e732a7d72dd)
(k 8 5 13 0x9c9d2276e910f58c84da48823a9f2d2450ae713e4d61e14d8ccc4a5968448db2d445d2c51426484f9161e43d7228227c8b0f4abf44b8953f5422448dc8429f1bacd050a0a6c9e225cbf6324a474c84256429fa840fa457e87d11222e1b8590a161e264a521e9e83b9fcec4f8c564cac29cfe2f93e28487a440ed8a959cc50c9d124b89129e48a154b1b23614a8b9d93ba7ca65aed09506b4fa64fa0b145c3c929c29f2be85925869b64208995bf443c94409c2955083c9f2a110f2291b1150b1293f616733fa6496a623785095e9e55e1e28652e11ce7c85f2244fa172d2b68583b8dd5c53d199c93f53ea32b3988913e85cb42f876248f9264fe13f214e513571572489f42e5b2b86a9421a386435787ae50add))))))
(br 149
(br 92
(br 108
(k 7 5 11 0x3944fbf4295cae729a948aeca5ca0a6a5d1e857e854d3c7285569f3985cc5db192327e8a6c64fd2f92124294c2e7e24e85c95193f53edd12e214975288d08d90c9d0312e81aa85e4baa3085a5a969e1472714610b94b74a52c8a3294fb4f3792101392e6bb3c9c9394a468a51465d3586b18439a2c973ea053e2044f97c1d4632fa94428b152a5d1f05)
(k 8 5 14 0x41606ed21ab8861a78dedd0a51128d14b5d15a2254b0d73903465da49d070894287373d3c21ae7a8a7dbaa90ce16c8dcf54a10267468fd02da650b0d11a59d2712929c7539dfc93a433f53dce17c86d3d0b056e8932070576b04648c920aa520ac107586b750a0c1489cdce2146920ae70d2465cea510a1db194155a910b142a8cbe14190c1c2ab2790a530b081c2e522c6425047396321aaa630507d4b8b1428572530b8184ba4c34a15ba2441d53303648732069173c344c94632467428489cdce6f9f91953c649238cd449324e1b4a72c486d44e60da73a7b9c7392728a5154b6f8c891dbc2467e8727f2782c0d1ee5))
(br 112
(k 8 5 11 0x6e859d0add050cb50afd8d9034f10a7684c89594a15ba9f1072326d0fea512981891c0ede8b47a9ee51da7e9253694a394ed2a245e02dd948fd14a6edbc6e9257ed3e36a90409acb11426d02ea144265a5b58a942c4be51487206213272d97df22144f43eac65b0924f0352dfd1e205072361a4a16e86ea8446602206132d52c9c8d92d109b0c9c968816edbcb65f4f8216032d11b96a12b1050cb63620442903192cf1b80b74308ad236fd1ba4251b7ea842da8a15a46d268f1628da86d32d938fd0ad2dcb5451516eca4a8a52aba5b1b42be69eb5)
(br 132
(k 8 5 11 0x81c94818a18cc3410f198690d2065a16b450b560c3421aa55aa3edf35097478b5a28a912d9fad61ab118a588c55292382860b14b118aa51820ea5f52c16de4d452c169e06b60c144ba9e27a5f2da94468a78e3053ead425d3e7ed4d021f43e55a628f925d6a42c3fb141f52eb552cb4529fa2fea54c66b1914225d6a2167f528a508d52c868b05478b51f24ba7a2c50b4f54a4fd4f11e4b1464f885479025f0a53057f4fa9e13f2142cbe7346c1652d9)
(br 82
(br 147
(k 7 5 11 0x11739c2fe9f6c90e14f7cb662edd2064c9b3050e5364594b63669a5fa78d94fc647c851df2d98b94d29a9f8c85a8c17397c366029fa9a047c953404e53b65a24a72c2dce1f30114d6c9cb458c8d91ce6cc647292152db36182a3c415b22d4d9478d920ab4a3ede414f91ba5b57996a0282b669f1b)
(k 8 5 13 0x5b1ce82a067345c435ca39e0aa925a40e32d904542ece0e754c346095305bb8e736447a144665a28482b9d8212186b9c1628586cb5522530b6c9cefe9f0a2c16424a43f9baa90dd94b961a3941528f86c0cdd28a3961b2d43cfc3b454b76161245b56472a84049729f2a5d5d0add2b2394a96ecb42248f54b9e1a232e51cec125a29b0d72929435828525a4b5cea982d3c968375db3f83876c8529858d907391a8f90d14aa95a164812f8e53650323f122a4d94f890b9442b65621cb3f2ab0385ca60a4e4be9233f13e23869a7aa4a2894cfe06739214a5cb0511228c1a52f3f7289f2156a1da890d29f54b74a788910ab512134aa5ba2723497c2a5392685f8593958cfc54a722c426d967e7f72cb61b3b))
(k 7 5 11 0x45c3962ec939c3e44c97e9f192067386cd3e3305146569820a9b94d9a796cbe810c1262ed1f230632142c10fa50be60ad9a7c6c5095a3b48cc1434a843ea8ab7c1dca1025b5a88cb945abe44fdfac91fa365330527642890c16066cbb44fc3f59282985ca0fae52b5b2255da5b4b8ad10729dcac914e0a92298464a9e5a8cbb4858e7309523151b6cc14da8f)))))
(br 131
(br 157
(br 134
(k 6 5 9 0x25ca714eb11530f3742a5e24e4a76ec9443d1a1cdd20d2a909734ad5bb2942418fb6c0de221451d05ba08d60c150f053a15822944754b7652b9)
(k 8 5 12 0x5ac45091221bab9a0836563611b2b988c1482a1222cde39498c15723945893e3648b5cc161f2304fd9572528549453e89aa4442aa5c255471117772354b0f7682155248d436cc1410aa976b8434a468585a8f185b64722a4b5364ca2d54ea56eca42d4e5b08b0ba6123642da5f6cc4439622848539cd3f6cd1481903348ed6e9554fdb329050a52adc2e7e0a3359953ef152cb46e8dd09f4060a6ea95b213ea537493b856a0dd6ca943753ee1109568dd206d9529cc809bb671ba294dd10952a7d6a8fa2885a94ad15ae13b4769c2dd94814aed6cc14364de27c51976821b4a7b651edd5c876a444cae45c8b9528d96e96a6917214aa9328a91cb31285228d0dd2a57341076a8c76a354a5cd3c528715aa7de325))
(br 133
(k 7 5 11 0xb52425342867f2d78b9478bb4988a1a59311d93145c14244488b59f9fc5aa7d421e294a4a9f4e41bb21aa92982cfdb22846c8f12f74bb0cfe5a1e260bb446427c4fdb632f176b6662a52529287d9392524b277284860a306cb3f1529f49a222a6ed15376b9452cc429662f10a0a3e4a4ce525052904fd051f2593b744ce4a0df3f948236829f13e8f1da7d93c15b2b9)
(br 165
(k 8 5 12 0x13f233530e95a9821f2b5969531d29f6cd149695327db254ca6c94fef1043b0474aa6221529f969531d29f0e988a4a8f29a76bc5b33109f4789f09fa6902b59290d74c24879251855249c9f0c2815ab846ca1223c5ac265a36484cb69e4b496ad484847b962208fa29e2a5968fe4e23c25b3323292b653e73119528e9b08a54fde211eb51d25e4b54091e3f2e62327a6821ae92456b0909f6ca12222a0a1b25a791193ae42662240c6927e321628540c815ab84e28b0529a4529d2afa7c34874a7e8a43a5c0e18c9a48d11ea130a45ca2068d13139a7c6e90f2360854cbe6125ae9122a99e2194509fdf2445d2a542449d3e53d1ee15a88cb942833f78bb4478f150c14466a61fc8f1f2465d29fa28a7c640d28f9fc95e22327f23274a7c92a3ca69daf198a945351e23c47ad64b091258894a17d274fae5b25b)
(k 7 5 9 0x1091fc14b0999c3c8288f928e5888a94265a49472c4482834a3e4ad91e284cb4974f0a96e972184fa162a5173058883949916a729a5223954b4396c9c5a86ec8492d851e29c48c977289f2046d5ac468b5b))))
(br 83
(br 167
(k 8 5 12 0xed449823f5057cc6d0b15a304a9cec7c87187a2db3091da4b54549487a2df211987a2dbae124e262869b491202d98d8c6324729e255d0d2af0b6ea146e8d6d98b91908d78c5c769ca42e2e730d28b3e48291722e7354834a1482b6516dd478ed0a947b7430460ca6770d1521ca6f28c7342931495b3171f26c875366620d33b868f9216dd47a2e1eb90ce105236370da691985885ca42528d8da1719488948ff0d1052727f85bb485b9d823743867aa11c31112745e968dcb40b2dd42c04939f243c9dc2dbb251e30d5a887cec3fc6c1145acb496c06363b0e54d50a1fce63e64a10a3fa3525a59012034d8dc5c349110ff1ba6a2db2a5)
(k 8 5 12 0x8b92343c3fc5d0a22e2a63b37a1e738db64399174fa1ec12422235398945206b59290f09f87b0474ad61b3b10d27c42c3ce61fa4cece86b048ba1e1bcc17ca14d60ec398738ba3c6ca7c6e8e53646ca1e2f0f98905153210fd1a5bb0d1034793f259dae48785ca144650a13e6140ad42630f6eaa4d6e120a14a6e8a537642738790f11e87a1427e6687b048b89f6089f13e7398ae46e96ae106ec3d6721e0cadd5492760a7ce73b08757e2e212424ff570ff274fd2cd63749f304304e70929610598a12a939c3e161cc81852b9623271ba1748198ce53654a29486b74d36f14aaf9fc429c23742950ae51ba2b4b91056ea9646d9399053b482b7488b944454ab593a7c41436502e91311a6430d9dc3d1743))
(br 72
(k 7 5 9 0x212d921e27f2721a87cecb6970ad2e9023e434ab48b20a769f30b1ca569162b50985c64c238434a16a1629b476887cecba42c93bc44261719368f92330b328630d232ab4a6a326d628f921f3b0d28b0ed1e3098c93b86c2cfea5)
(k 8 5 12 0xda21d5a80b641848b5486d3b485b744bc15b222220add9daa43750f9da5c568976c90d374ed0fa3751b05548e6da093243056e89376aa4818dd5490f297274bb941f52e27c8c9daa929693845d3e33056eb6682b915a3692922f0f1035686da0c652e1db0f1b501202dd5485064e1f6025044b92a5c43e5a8094592be48085b21f4b8cb756ae11270e6e75488cc9ca15a91945c8c92187a2c8b9058c88b9fc8b916f12a6630b6c8850d94470e9fcc41532587b84828a91b2b58182a53f0d87cec27d0a20a85928d95ac2c4ecd64ec8293b3fc0c3f8d2e7548a120281b856a51413eed3a8b936c948bc044b8f90daf192a02ad6c8e6da49c87cece711640c868e76ec2d6224e9d9a4d6a903ac448cc0dc2b51019d88b3b44588b76c6410e7cbc61e22e16dd98b64caa5)))))))
(br 69
(br 71
(br 82
(br 110
(k 7 5 10 0x1a6e2f1216216e5569c2216f19d875112b55e8a7c643fe3290c3d0b6cd0c80a46908972d57a2a4977f81a57a2c5fe97a18e512ed90ff6c96d3224649e7e3fe769f0b6f978c7c5e8b5276d9928a90698cb6492a3f450a98fb84588f134ceee21a4b53964707)
(k 8 5 13 0x2e616e52767c87caf60ed912d3fcd2484ff1233fe3eb10ff34a55ca3fd210ff76c65050693a895ac49687558d34e625ab19dc947cc05b2971197287310139a9ee11cb2721a28b0506ba6c05b33b8f90d2028d880ced5ad921a909c248470c652ae595b9c858ca1a42dc9c4ecd2405b21a5d25e8e52d8ec938a7729ae0e48cf90e7a78e99d9fe1ad5a5b1299f945404b99d825676e736c863e42483c65213e43952a4ec729b3195cc2e86f1212259ca40e5a4ac4365a95d3c31bfc959076c836c35d33bbe8909745ec1dc20e7a6d3c739d33b3fc20e95c24961cf090ff3a90b36ba67b7d0ff2e83aaf60e213273e4dae19292d0f19dc844ae7640c81975b37d1192d8bd83b8602b5))
(br 110
(k 8 5 12 0x1daa92f44f8b138b64225522d6760f3195e9196c8e52a4324ae978f9f4879491c50d1524d5b319a18a90fd64a5e3e690992f68629c20b4312e697f87d2147f897a49a6831f7286954890c1c2c4858daed2ac9448562e514514f195ea141214ee0e533e88142c143c8de10b92bb4989ff19569d5b2b90ff4b8e70a6972022552f1b0f95ec1e4e25c4653e4bc9cfa0b110b0f8cd0c3a87542c1c9650c878697e87f1fa851fa6980c7c908ed42c1d52e1)
(br 92
(k 7 5 11 0xd2a0c7c43dfa12541e1f1114d41d2a6976aa43f4ff42883c6484af42225b8fbf492bb61e04f9d64aed78876a7c429bc5387d14f3b76c1c3ea5e0ad910253881caca69057fc7e4612a610ea85364869c2495da0ea588b143486850fad9829e43a93247ddaf1838b11fe184db032561f482cace67fb643ea621633139905939310fa730fa36c9e8210d369b3437fc7d2ee5)
(br 112
(k 8 5 11 0x1071074aa5e1e64bb46492efd1fa568e758839b9c349d488ab4da24aed8391115b19162232a0c9cff4a8690fb413fe871f0ed2b6320da6939c1d2ee5152446762f529484961074292df22c4808fd4a95c56a4f491627d10f12b84a14964b492ac496a4b092064a9013f4fb1f93be44f87c8bda0a224b9291116dcb07288f92f4918c988c043a8fb190e25890140cea1d5fe3ec7c928751f4bd93c1d2e1f43aa5cdab5)
(k 8 5 11 0xad0a944ad41cf0556a46056bc5da408ed4c96c369a60ee516a15aa906d16271162950955ecacfab57489f39c4b98a7109796c043e487a244b3c8569bcc241606910f91f23160f0f3c9ce0eaad4b9cdb30916a4ac5ac0c1c47d82c7dca078ab5225704abc53269368ed20a87b6448ad5120ea6cac4404ae7d2326c8c9729a44060a444d90e27d222869a5cb430755888095cfa1d4729e28ca54332321da7ea55523f34c7d2eff)))))
(br 83
(br 127
(k 8 5 12 0x394c929464b746c8d96e8f12054a8d1b2788695a8d946420ad946bc44847f8fa863c626b55291924e2d63f4d6e8cc7897a1a56a444d94648c92989bc444d192c9d240e1ab5528b52ce5de932b435ba2d46cb747296a465bab1222429e23b4f16c82d5cb1123243b654a4ac4adb31910e4a5cb0d6ea348f4b08cb651a1fa215ca234fd6ccee62234690d30d50dbb0f20a7e8fd1fa43a144a846d35fb1f21e43de247dfa696e81a67a5908cd34b24f63edd24ae95a8349c474846ba4d20c26952d945a8a5588a1972489c4528a5514d685202959498fd351b0522649834a148746bf43482f67a9f11a2360ab92323c4829e233d151aa5236295458c9a69a0da3c6036f080ceedf1f43b75b323)
(br 135
(k 8 5 11 0xd92d48d42c8681ce7a9f8fc8446885908dd11af127650de3216ccc45a9196c8889ce6ccc4f9a790d24ad983c24494f21ad4b15aa9394839ca7394817b358cc1c2f60f1128c83b9502e120e144bd8f8998dd14198b66864f438374888dd94a35b22c4d972886ca4a4cc6ae4fa786920b431bb1f1ca4a5da09e7927c769528d82c1c94885728bd214696ec3676b91d2212b5948fd5c925788ad27ad9398f143458992c510efd9894b1b2c524a3a65ab5172bd2524952d3c8912e51aed8384a5da8d0ed7891b2124a96a46b55290d3f51b25210e859aad446e6a7eb65f313)
(k 8 5 12 0x78c250d1b286ca4708e132993110d66c8dd1bb499490717b2778909868ec8494f998394dda9c1c1c60e5ebc64e062b8502b51b25354af189d7c3e5220ca78c854ae70d952a122d6261c25eb74528f13997a06552ad62327bf9211216eccc4696a294734297b270f1428e11c2a55ac4ebe4ece10486be78a956b13739053f44860add0b96e8ad2145eae4f2172dd2346e8dd3c846c24b9af98b6f9db64749132be89df54ab591a7c29513788d91ca898fd7214a19d732744c384a63c5f271bd85a8a516af943a042360a39592b90b9469134154a7cbc4789c20dd31d0d723247cbc6275f23846b64529c281ad48894aa091346d141f252d7e26f106913b82a35b220b3b6eae44ecb55293b1056ea76d95c8b508d82ae4e29f91878ad4409b49c8b586be4415118d8b58686cc4c36a1a80cee42a509cb755272b85cf1f)))
(br 53
(br 137
(br 90
(k 8 5 14 0xd227ceadd0d97c8a925c7cc3c549fdba1a47c8fc4d5f30f27c931b013cd29f4b92912ec97c84ad1f4bd14519114b9a4651521b67e13f4b7c8edd20d2bd17aa36ec34518f925227a4edd4fa041baf14a846846ba4869e35334c7c9f8375e2958f9bd2e3742364a86bc55287276a6a4a13e6913ead968a304f34a7c1cf2b4fd4d024f44f8d24646924a5c2f47e9a69af98db843760e0d3218d87389f4b0bd709cf274094512dafa16444ea698692d43c25b4ba983fd35ce7cd7c3e51149d03070f986bc512a5)
(br 108
(k 8 5 12 0x48cc517a484289bdbab90dd1e2215bb453490e9908d8383e9d52e1f45ca35fa0991bd0aed1728d6eaa43b4717f8e715213ca28d1da38a5cfa3c4195ba4f5e2f912e398f914532bb5e225c4a535bfa6225e3edd7fa350e1babd42c3b49ea6294b76ca24242a5e8a8d5cab425b016e9353c5f24d45cbb49aa8a78b151a3c5351e22cb14445724467eed1e23c64a1fc7d6ebe50e3fcb9246f12ba2e67a25d23bbb74788dd3eb9c9a8328f130ab5da8d909351e21daf196cfe16a5)
(br 84
(k 8 5 11 0x52c343243a8b921f1f34a5dfae108787892c3de2172f14487f91f3fc929510e930d23ea3e47dfe5cbf44387d20e8fa54d30f4b8909a4428b987a5a8d0d242bc54aed0ca1964a1e28d528511197e88d5c99495498b93fc3e8ff54dc24c8732a67d6495d0b0c92b90e3fd0f5ca350a27f010fd2530fb2a1487a46a510f253215287ecec90921a1a831f92ae47f83b378493f432c3c7e90f1faa0c7c766f252ffb5a54d2dd)
(k 8 5 11 0x2b5fe730853e55a8703699447d0f43a15321b442bfc4d46830c857a4c4951272576ae4428e92150e0d2b91b69a2871f39c36c6c348852466939ed73b90a946e81bd0b411f2bd8d89531446cde85348dd1f29187f27dcebd0f987b14fa192fd1920df3178bb4499215e8bd2a8bd92945099a2c8c32c3c266526f42b757221ae721a435cf090f95ea1e468de851f242891d145ed1ca3c6c1ca4674cee422342e4de6939e9a21ae785bc54aa3))))
(br 131
(k 8 5 13 0x39474ad43e56a728e62d65218a859a5e32d16a78af49684f9e32d72ab442c8747de23c4535e2d992cc480901202dd09f6c9ce8a3a41cd1aed085548ad6c8ed348a94153e85b765215244b761a2f49496c548c56c9d28d0874ac2c6e92a48c235b2c542c566978cec888f15e87317af196a1a2d4734a439a53256cc244b8dd394628852132b2f6a6b54084abb41bd0a2548723f0154b74518a92152713f3b6ead652e1)
(br 92
(k 8 5 12 0x3e4bd10f413fc2360a8c8ff27f05b0bb49ca4e4ed317882bd44ed20a20b5937c9dbaa310f7e8a09bc4a9fe7ea5c4a8ff78d85da41442bf44694b1907e934ed4689712f0d3f4d2436eaa45e92908d95f2f69aa58cbfdba25c4385b2144bd14868d29a8caf5fa4444bcc4872224a4a587cec4b84bc654aff768374f24bcac7e97b3b2325bd2eff1ba374973e8a323d04246a925dfe25c52cedda3f47ececa5a2a360ad9094a65ba5852e2642645182c8c215327fa5eca2a499132dd0dea51323b476bf4ca7fa5cd2105a690593894c3d059d9947894382a46ff4f8f10f14c9b41333b09f1be7773868439326f82b74349b21f53e10a6d4ca5e82e5)
(k 8 5 12 0xdd0dd3eaa441469448fd0e2dd5688d41532145788b7d14876eab42651a9572905464870c24692a7d1336e9a553230756c9012b8dd2f4d217b053ea5c4a89991838ab473a552e3241da7ea54d297202504738d84a95f9ac04fd7fb75524ecf9097254d22226954d244992e6d03761f219d95c4053e8115214f26b2b56c9df22547c97afd4bc6d6ae11525aa7a21ae72d473cce9a4a4f93fc7c97ad9568f90c2bd29ae73843fd2d6c854cb5c27d073c94ff6cab60213f713fce121a9c8e799e2c9d92325dfe10a365fe3fcfe5d1b2f9be8a9709f430873cac25e52ff728516033b29a464b24fbfdb2ad6e8e70697fb94328ff34aa4569d24857a184697fbc52aa5))))
(k 7 5 10 0xe13649f05aaa522375c28907f1ba814356a49c38c3ce1040a261f134b8e5069a9880a5e5225c24dba8189ad53e4144152eed16a0ca6970b750d549f476834b85ba384879a4488dd709956a10f34cfd09245e2950876c811b2554bb5e20d2a9226414fad96e8bd394395056c8a1bb622a9878869c4469ba24e0aa90fa0e28d7687d6eb6424e753b4ca0d2653eb953eb9))))
(br 81
(br 83
(k 8 5 13 0x1da7894f378858792c304315e273c7c39e764eebe3c4a7bb60e3f5f26f039bb50d0c176c6ea70f2589197c3c4fd2561cd9242de2ed062b665705259be4e911923262623498b9e1a39cd60bd8bd3e1630657091324946ec1e76958ed256dd94873837af43f52d4ad6af9349ad02e11e26490243d6281839a45ce204204de224409ac1be0b1b8f98c14593a044089935c8e3f2b282728e558889739b5ba126815e86b17af11178782ec14be790e578883b96566f21e46c2be5d2fc7d0f1d8f95346b096a786b385526f95b750ab9)
(br 53
(br 143
(br 92
(br 110
(k 8 5 10 0xed13e7c8fd39427dfa175cb0549882bf412e524ac82d0676e54c9f41fa27dda65929411cf2782892a0ad95284153e6520a4154ad9a2a249d92648c3694a8914a9f3984fc144ae0ac10fa13f052dbf64e8127632531ad9318c93d276bd5293b24ea28fc6cd650221a82d041ccb75b9f9051927895ca89e2f91238983eb9cf98d90543676bd0add15e22df3b0819d9b61a5141751336c36a741318c943425ee286d0408a6f48e0a1bc4fe0b232e95c93be65685)
(k 7 5 11 0x78ceca6cfe8252c141b4f27883e61a4ee03512a63b42af44ad3e415fa0e752a143e88cbf5051237ed450a975eb649d860c343e8306833b86ca5324ad4a0da81034cedfa856492b12e851321f52e1f67f4107d2667ee71233ea622b6738d895196769f82b9445c6d2824f8fd5e8d2974a887bf487bc44fa951203c9a5419f8a51fb134fc3c4b9279f86f236974fc14faed))
(k 8 5 12 0x27c4464687a3425436ad6ba1bb013f68a8106da083686dafd065a9a9353f6730d1fa768ed2f4991fa9f6e8ed948c116add3f50213f515db0f0993697add0dd9088d27d6ae786cecaf8dd2f8c111a949f2dd878f906942d6dce2d487bb45e8549968229ab54d5f2dd1357c8bd86b9cc61f2bd1f2b521eed4fc6c82882a050d157889da2660b31ad84fd152d132e78093b252ed48c1b61ae721a17a9776cb62627ed91324b8975aaf411438be52f2b105a2c8c91a1a8d9451335b21f1b98d5dba091d160ad9065afa46435d2b513b32a4643493be50add10d74b9c8b93b4f9391db31ab90d74bc5122a4769bb3b17a27cfa415ce395ba182549fc8932c6c829ca8127248c91a6b573a6624d44d6635722640af6361ba9f3a440502bd9dbc52aa5))
(br 131
(k 8 5 12 0x234ed11a36422a1532dd10f6e854e1f3b76ca45a86f27dba8108d102869f5d221abd25ad995c24468d96e9251b2dd4b5022f491cb5e2204415234f8dd4165237448d3e7d40b643f8d94f8849f26f24e9f4094786cb6561be161b2879fc42495b651a9f037cad1a2d46cc146cb753e376a681216829d220a87a35da43d0b1b29f6eca42360a1c61e6ec34b39272534f11b0fa988110d749a480912d924ebd4fbc676a512e6e82ab4132552ed0859f93edd050aa49fa15ba5acae521ca4a49ac05bb2b07f34af502e1)
(br 82
(k 8 5 13 0x2e4485db0f1b21358dd7d7b190ca46c4f8a927ce627ccaed434fb2d2461b3114065a8690d246d944ad448e2221442c3c2161e958cb2d7688cbb48db15b28d12e1f26f0c70f11a409721bd5f86cfd0a2147f2348dbe41f5f25ccfdb2dd06e8abcb52186c3c9d8eea625cb5202609053ee728a24ae710b0f0e786d3e7246c21512e7246d998890d4c429bc948e70dea992d3ca9c3c59e1a2a42fc34d25ea7e7622e9708520469a991a6f1ce3169b4f0de25d7a1135f28b7f73a7e5af1)
(k 8 5 14 0x852f444891b651ac51ba5e96a1da4b5ba1bb0f54a142565e9164a10f9abf49a9354ae82ed4293d12e455aa844fa9e53e1e3f502950b51132d87b163643c879428510a4fb7440ad652e109908abd4b87f21eed469ce0de4fa1eed9487e9dac10fd7c9bc2d4ed4fa5c3e57ae7096b14fd70921142c176c3e361b2fd0f94f87ca7e4eb54083e44f9a4654bad45494212f3f42bb42be9f4b894be44fa5d6ae7868a9a1ae7132409bc2f51a2147f4c9022648d2563fa5c509be1b3f2a62355b9fc3c2056a548a921ab5208bd4ca7dba7d12a17add429f28ba9e256fd12a42b241f5b22a49942b767e3747ea547e9ba850fd4a8dd42cfe1e1231f2e732b74375093eaf43ca467397b251fa1f50f112f176a553eb9))))
(k 8 5 13 0x712e4c225b3f428ed43dcc428fa4952dad8648c2b918ee66f0dd5ca062bf251675cc7eb6970dd9f93e13f234150d11a3a52af13848f8fa494c2b9ad836a4436a14951f43c4dd4250a9f21a435922e487789a41c92a1a4849cd0d3ea34765b14a8489f424899185350ae13b49d93e6cc146c96a25e7e48dc2dd948b122509868e51da47c58c35cac90f9429213e8f9163218f91f113690978fa1c306a2b38b128a429b67f3b86b74247778f91f079216826f0852de97228738684a9e53e5b26c15732b1e21841f5bad95cc2c1da7d6e8b51be9e3a44b94a0de8525cfadd868971bc76d3c54e5a49449c84348e9a9cb5235f7889fc8c25e1a4b958f118b3f8586f0914aa5c318df4f07f194a99b2910dd429f4c75f2a654e9e1f4429e2308308a114af144cb69f53af8ee3713)))
(br 137
(br 90
(k 6 5 10 0x1fc125827086092d223fd0ea70fa3fce939d5a3f8f127c4347cb85ce7f8d821cdb0d1ba7ea1a434daff07fa5e973b07d7fa9f1b2597c0fa78cfc4a485b9c973ea7e9627c4f89f4bb86366b)
(k 8 5 15 0x4f8fedd13e3c5237fa9c4fdba0b946a2452d727fb749e1fefd12b7e852dfaff2785cbf53edd919ac7c87f7389f9ce7f508034aa66a6b7fc8c11b357fa85fa03597dff2329cf15e84d4877f97c78cfc83894d2cff5094521450875548a942cfde247768259f43fe6212946bfcd6ad0ed5c87691c3286946cd5fea90fa494439d50b509ce7f6eb6476823bb412cfa4f8e746c80b64792a4d6dd4287ec8c2f646a139c47ca13e83ed74810ff1b0fda093eff3ab766a3f4409e28587e8fe993eb752ac106e9c2439621fadd0876eb64fa1baff236f15697c96434f1064ae6964f2371f256145256d904f3ebf48a1f4ea70b74b28b99fbb6822b47895b2114b8c9bad92364f4ed10b51a5bf4d21fab91d27e88b97db2ad46bfc3c5da46c969157a1c33b58c8fc6e422371f0eac17ea7cd697))
(br 131
(k 8 5 12 0x15b1f7887d2992c4f83aa85e2085bc66249606ad1d86cc14b59589904fb94ed78a84a65b1112c4fa23d7a29e1a4a449d1f4940480ada87162949425e8a11037ca3d6b256cc246e8ed2d248e56dd9488cd15ca37491cd48489649e56162951fe97252a23753e26add7c92313e5b0ad2dcac58a9f4b47d14a08b62aa5b95969246574b72b6eca56ae10530c71f4b9053948fb7410e7d1ba72c7cbe979593f8583c66213178cfd223b1ba6ca3f2b1e21a5ba8f0692f853e165f0692fa5dca1d44291f788534adba5f60a64958812984a87c9cd1a5f608e521a71102434ea2f4825f48a7cb6b9)
(br 83
(k 8 5 15 0x22edd256e708d9891946d176ea3c469059d891a36570905f6e878cc452e2e95b748e45c1ba7335cae46ff11a78884c15ce3f4b12345ca1ae710d415fe739b66210e2b4e72b1b282887369ae461631b1624d4a1a570522d2c4adb2ed12b1ad0a368256963c9b562870d648e36256fd10a67a59a41a50a0d98ca165276873a243f5213ca347f867253192ea160ab92520b97ecae2ee16eaa42568cb750a10a790fd91873a5a1e620a15e9bb234f8ed0673a835ca50d42b74d217aa184885cf41e67ae720aed2321147382a42dd1ce6c88fc6d0b216796ea1572c11ca648e5324e63fc648a17fd3c6088d305cb1f8d895a3417d924acf94691c8fb9c963949f85a44918e72169f2567c845d0ad9a7a1e120d223e259a4bf1b1823769624636677f8dd1bb3b1ce39d3e081215f3494792133cadc2b5)
(br 71
(k 8 5 12 0x3742860a39ceb091ce449057c8bd232ff6e8ff2e458c1444b9e568511f7e8f10b93f51a3f03f51a739593cd63b4848738d639c15728d44873c2464925919cee136891cec48e76282e785ae4e124639e371f6eaa4208fd375621cb2311f46d4b6e96cfa1621746d7cc95014ac8090d7385b52c968b12fbe4e9959f6120db112470912d0db457c87fc5dbb191bb3b0b1918e73e6371f1622c6922c4b642472c0c6b15a5b288572967f1023e94b428fe15a7f162851273f4be8115a7d2dd25f216ce70a12f8874264af936cadc2b5)
(k 8 5 11 0x696e85b2a32350cac3946991a7c438d206946a7c6ecae46a913e1b5ba02d769d4bd50882cac76a62568ad348fa9fb0a5c4f87e95a9f8d8348fd1a5baff1ba9f5492b0b627ca2c06772920224e49c794f96df22023ea7d2f1b5ab842f48d82917428892353e21473ab4414fa9f7289182dc15ce2152f2b1fa20a6616c978d92325e76485231057399c415ca415ba7696cea09dc15ca5b4aa7d820e63f26613e70b748d7ec8cb0a5d52b9)))))))))))))

end OMA.CellHier6a4157f8

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H1_R9.H3 := by
  intro c lit0 lit1 lit2 lit3 lit4 lit5 lit6 lit7 lit8 lit9 lit10 lit11 lit12 noRed noBlue
  have hn : ¬ OMA.CellHier6a4157f8.Goal 216 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    | false =>
      exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
  apply OMA.CellHier6a4157f8.closedCell c hn
  · intro x hx hbx
    rcases OMA.CellHier6a4157f8.r_bits ⟨x, hx⟩ (by simpa [OMA.CellHier6a4157f8.AtBit] using hbx) with hq0 | hq1 | hq2
    · dsimp only at hq0
      subst hq0
      exact lit2
    · dsimp only at hq1
      subst hq1
      exact lit7
    · dsimp only at hq2
      subst hq2
      exact lit12
  · intro x hx hbx
    rcases OMA.CellHier6a4157f8.b_bits ⟨x, hx⟩ (by simpa [OMA.CellHier6a4157f8.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8 | hq9
    · dsimp only at hq0
      subst hq0
      exact lit0
    · dsimp only at hq1
      subst hq1
      exact lit1
    · dsimp only at hq2
      subst hq2
      exact lit3
    · dsimp only at hq3
      subst hq3
      exact lit4
    · dsimp only at hq4
      subst hq4
      exact lit5
    · dsimp only at hq5
      subst hq5
      exact lit6
    · dsimp only at hq6
      subst hq6
      exact lit8
    · dsimp only at hq7
      subst hq7
      exact lit9
    · dsimp only at hq8
      subst hq8
      exact lit10
    · dsimp only at hq9
      subst hq9
      exact lit11
